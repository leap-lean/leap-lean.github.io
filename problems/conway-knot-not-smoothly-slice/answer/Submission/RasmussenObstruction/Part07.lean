import ChallengeDeps
import Mathlib
import Submission.RasmussenObstruction.Part06

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cyclic_shift_tail_alignment_in_ball : (∀ (F G H : List (List R3)),
      SameLinkShape G F → SameLinkShape H F → linkDiffCount G H = 0 → G = H) ∧
    (∀ (F G H : List (List R3)) (r : ℝ), 0 < r →
      (∀ L : List (List R3), InLinkBall F r L → IsEmbeddedPolygonalLink L) →
      InLinkBall F r G → InLinkBall F r H →
      IsRegularPolygonalLink G → IsRegularPolygonalLink H →
      0 < linkDiffCount G H →
      ∃ (F_rot G_rot H_rot : List (List R3))
        (h_len : G_rot.length = H_rot.length)
        (i : Fin G_rot.length)
        (R_G R_H : List R3)
        (U_G V_G W_G U_H V_H W_H : R3),
        (∀ L : List (List R3), InLinkBall F_rot r L → IsEmbeddedPolygonalLink L) ∧
        InLinkBall F_rot r G_rot ∧
        InLinkBall F_rot r H_rot ∧
        IsRegularPolygonalLink G_rot ∧
        IsRegularPolygonalLink H_rot ∧
        Relation.ReflTransGen RegularLinkStep G G_rot ∧
        Relation.ReflTransGen RegularLinkStep H H_rot ∧
        R_G.length = R_H.length ∧
        G_rot[i.val]'i.isLt = R_G ++ [U_G, V_G, W_G] ∧
        H_rot[i.val]'(h_len ▸ i.isLt) = R_H ++ [U_H, V_H, W_H] ∧
        (∀ V_star : R3,
          linkDiffCount
            (G_rot.set i.val (R_G ++ [U_G, V_star, W_G]))
            (H_rot.set i.val (R_H ++ [U_H, V_star, W_H])) + 1 =
            linkDiffCount G H)) :=
by
  have getD_nil_eq : ∀ (L : List (List R3)) (c : ℕ) (hc : c < L.length),
      L.getD c [] = L[c]'hc := by
    intro L c hc
    simp [List.getD, List.getElem?_eq_getElem hc]

  have getD_nil_of_le : ∀ (L : List (List R3)) (c : ℕ) (hc : L.length ≤ c),
      L.getD c [] = [] := by
    intro L c hc
    simp [List.getD, List.getElem?_eq_none hc]

  have getElem_eq_getD_zero : ∀ (P : List R3) (k : ℕ) (hk : k < P.length),
      P[k]'hk = P.getD k 0 := by
    intro P k hk
    simp [List.getD, List.getElem?_eq_getElem hk]

  have getD_cyclicShift_mod : ∀ (v : R3) (vs : List R3) (m : ℕ),
      (vs ++ [v]).getD (m % (vs.length + 1)) 0 =
        (v :: vs).getD ((m + 1) % (vs.length + 1)) 0 := by
    intro v vs m
    set n := vs.length + 1
    have h1 : m % n < (vs ++ [v]).length := by
      simp only [List.length_append, List.length_singleton]
      exact Nat.mod_lt m (Nat.succ_pos vs.length)
    have h2 : (m + 1) % n < (v :: vs).length :=
      Nat.mod_lt (m + 1) (Nat.succ_pos vs.length)
    rw [← getElem_eq_getD_zero _ _ h1, ← getElem_eq_getD_zero _ _ h2]
    by_cases hr : m % n < vs.length
    · have hmod1 : (m + 1) % n = m % n + 1 := by
        rw [← Nat.mod_add_mod m n 1, Nat.mod_eq_of_lt (by omega : m % n + 1 < n)]
      simp only [List.getElem_append_left hr, hmod1, List.getElem_cons_succ]
    · have hr_eq : m % n = vs.length := by
        have := Nat.mod_lt m (show 0 < n by omega)
        omega
      have hmod1 : (m + 1) % n = 0 := by
        rw [← Nat.mod_add_mod m n 1, hr_eq]
        exact Nat.mod_self n
      simp only [hr_eq, List.getElem_append_right (le_refl vs.length), Nat.sub_self,
        List.getElem_cons_zero, hmod1]

  have plCurve_Ico_eq : ∀ (V : List R3) (h : V.length ≠ 0) (t : ℝ),
      t ∈ Set.Ico (0 : ℝ) (V.length : ℝ) →
      plCurve V t =
        (1 - (t - ((Int.floor t).toNat : ℝ))) •
          V.getD ((Int.floor t).toNat % V.length) 0 +
        (t - ((Int.floor t).toNat : ℝ)) •
          V.getD (((Int.floor t).toNat + 1) % V.length) 0 := by
    intro V h t ht
    have hn_pos : (0 : ℝ) < (V.length : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    have hfl : Int.floor (t / (V.length : ℝ)) = 0 := by
      rw [Int.floor_eq_zero_iff]
      exact ⟨div_nonneg ht.1 hn_pos.le, (div_lt_one hn_pos).mpr ht.2⟩
    unfold plCurve
    rw [dif_neg h]
    dsimp only
    have hs : t - (V.length : ℝ) * (Int.floor (t / (V.length : ℝ)) : ℝ) = t := by
      rw [hfl]
      simp
    simp only [hs, getElem_eq_getD_zero]

  let shiftParam : ℕ → ℝ → ℝ := fun n s =>
    if s + 1 < (n : ℝ) then s + 1 else s + 1 - (n : ℝ)
  let unshiftParam : ℕ → ℝ → ℝ := fun n t =>
    if 1 ≤ t then t - 1 else t - 1 + (n : ℝ)

  have shiftParam_mem : ∀ {n : ℕ}, 1 ≤ n → ∀ {s : ℝ},
      s ∈ Set.Ico (0 : ℝ) (n : ℝ) → shiftParam n s ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
    intro n hn s ⟨hs0, hsn⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [shiftParam]
    split_ifs with hlt <;> exact ⟨by linarith, by linarith⟩

  have unshiftParam_mem : ∀ {n : ℕ}, 1 ≤ n → ∀ {t : ℝ},
      t ∈ Set.Ico (0 : ℝ) (n : ℝ) → unshiftParam n t ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
    intro n hn t ⟨ht0, htn⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [unshiftParam]
    split_ifs with hle <;> exact ⟨by linarith, by linarith⟩

  have unshift_shift : ∀ {n : ℕ}, 1 ≤ n → ∀ {s : ℝ},
      s ∈ Set.Ico (0 : ℝ) (n : ℝ) → unshiftParam n (shiftParam n s) = s := by
    intro n hn s ⟨hs0, hsn⟩
    dsimp only [shiftParam, unshiftParam]
    split_ifs <;> linarith

  have shift_unshift : ∀ {n : ℕ}, 1 ≤ n → ∀ {t : ℝ},
      t ∈ Set.Ico (0 : ℝ) (n : ℝ) → shiftParam n (unshiftParam n t) = t := by
    intro n hn t ⟨ht0, htn⟩
    dsimp only [shiftParam, unshiftParam]
    split_ifs <;> linarith

  have shiftParam_nat : ∀ {n : ℕ} (k : ℕ), k < n →
      shiftParam n (k : ℝ) = (((k + 1) % n : ℕ) : ℝ) := by
    intro n k hk
    dsimp only [shiftParam]
    by_cases hk1 : k + 1 < n
    · have hk1_r : (k : ℝ) + 1 < (n : ℝ) := by exact_mod_cast hk1
      rw [if_pos hk1_r, Nat.mod_eq_of_lt hk1]
      push_cast
      ring
    · have hkeq : k + 1 = n := by omega
      have hnot : ¬ ((k : ℝ) + 1 < (n : ℝ)) := by
        have : (k : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hkeq
        linarith
      rw [if_neg hnot, hkeq, Nat.mod_self]
      have : (k : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hkeq
      simp [this]

  have shiftParam_Ioo : ∀ {n : ℕ} (k : ℕ), k < n → ∀ {s : ℝ},
      s ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1) →
      shiftParam n s ∈
        Set.Ioo (((k + 1) % n : ℕ) : ℝ) ((((k + 1) % n : ℕ) : ℝ) + 1) := by
    intro n k hk s ⟨hlo, hhi⟩
    dsimp only [shiftParam]
    by_cases hk1 : k + 1 < n
    · have hk2 : (k : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (by omega : k + 2 ≤ n)
      rw [if_pos (by linarith), Nat.mod_eq_of_lt hk1]
      push_cast
      exact ⟨by linarith, by linarith⟩
    · have hkeq : k + 1 = n := by omega
      have hkeq_r : (k : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hkeq
      rw [if_neg (by linarith), hkeq, Nat.mod_self]
      push_cast
      exact ⟨by linarith, by linarith⟩

  have plCurve_cyclicShift_Ico : ∀ (v : R3) (vs : List R3) (s : ℝ),
      s ∈ Set.Ico (0 : ℝ) ((vs.length + 1 : ℕ) : ℝ) →
      plCurve (vs ++ [v]) s = plCurve (v :: vs) (shiftParam (vs.length + 1) s) := by
    intro v vs s hs
    set n := vs.length + 1
    have hlen₂ : (vs ++ [v]).length = n := by simp [n]
    have hlen₁ : (v :: vs).length = n := by simp [n]
    have hn_ne₂ : (vs ++ [v]).length ≠ 0 := by omega
    have hn_ne₁ : (v :: vs).length ≠ 0 := by omega
    have hs_mem₂ : s ∈ Set.Ico (0 : ℝ) ((vs ++ [v]).length : ℝ) := by simpa [hlen₂] using hs
    have hsh_mem : shiftParam n s ∈ Set.Ico (0 : ℝ) (n : ℝ) := shiftParam_mem (by omega) hs
    have hsh_mem₁ : shiftParam n s ∈ Set.Ico (0 : ℝ) ((v :: vs).length : ℝ) := by
      simpa [hlen₁] using hsh_mem
    rw [plCurve_Ico_eq (vs ++ [v]) hn_ne₂ s hs_mem₂,
        plCurve_Ico_eq (v :: vs) hn_ne₁ (shiftParam n s) hsh_mem₁]
    have hz_nonneg : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs.1
    have hz_lt : Int.floor s < (n : ℤ) := by
      rw [Int.floor_lt]
      simpa using hs.2
    set k : ℕ := (Int.floor s).toNat
    have hk_cast_z : (k : ℤ) = Int.floor s := Int.toNat_of_nonneg hz_nonneg
    have hk_lt : k < n := by omega
    have hk_le_s : (k : ℝ) ≤ s := by
      have := Int.floor_le s
      exact_mod_cast (hk_cast_z.symm ▸ this)
    have hs_lt_k1 : s < (k : ℝ) + 1 := by
      have := Int.lt_floor_add_one s
      exact_mod_cast (hk_cast_z.symm ▸ this)
    dsimp only [shiftParam]
    by_cases hlt : s + 1 < (n : ℝ)
    · rw [if_pos hlt]
      have hfl1 : (Int.floor (s + 1)).toNat = k + 1 := by
        rw [Int.floor_add_one, ← hk_cast_z]
        omega
      have hα : s + 1 - (((Int.floor (s + 1)).toNat : ℕ) : ℝ) = s - (k : ℝ) := by
        rw [hfl1]
        push_cast
        ring
      have hv0 : (vs ++ [v]).getD (k % (vs ++ [v]).length) 0 =
          (v :: vs).getD ((Int.floor (s + 1)).toNat % (v :: vs).length) 0 := by
        rw [hlen₂, hlen₁, hfl1]
        exact getD_cyclicShift_mod v vs k
      have hv1 : (vs ++ [v]).getD ((k + 1) % (vs ++ [v]).length) 0 =
          (v :: vs).getD (((Int.floor (s + 1)).toNat + 1) % (v :: vs).length) 0 := by
        rw [hlen₂, hlen₁, hfl1]
        exact getD_cyclicShift_mod v vs (k + 1)
      rw [hα, hv0, hv1]
    · rw [if_neg hlt]
      have hkeq : k + 1 = n := by
        by_contra hne
        have hk2 : (k : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (by omega : k + 2 ≤ n)
        linarith
      have hkeq_r : (k : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hkeq
      have hfl0 : Int.floor (s + 1 - (n : ℝ)) = 0 := by
        rw [Int.floor_eq_zero_iff]
        exact ⟨by linarith, by linarith⟩
      have hnat0 : (Int.floor (s + 1 - (n : ℝ))).toNat = 0 := by simp [hfl0]
      have hα : s + 1 - (n : ℝ) - (((Int.floor (s + 1 - (n : ℝ))).toNat : ℕ) : ℝ) = s - (k : ℝ) := by
        rw [hnat0]
        simp only [Nat.cast_zero, sub_zero]
        linarith
      have hv0 : (vs ++ [v]).getD (k % (vs ++ [v]).length) 0 =
          (v :: vs).getD ((Int.floor (s + 1 - (n : ℝ))).toNat % (v :: vs).length) 0 := by
        rw [hlen₂, hlen₁, hnat0, ← hkeq]
        have h := getD_cyclicShift_mod v vs k
        simpa only [n, hkeq, Nat.mod_self, Nat.zero_mod] using h
      have hv1 : (vs ++ [v]).getD ((k + 1) % (vs ++ [v]).length) 0 =
          (v :: vs).getD (((Int.floor (s + 1 - (n : ℝ))).toNat + 1) % (v :: vs).length) 0 := by
        rw [hlen₂, hlen₁, hnat0, hkeq, Nat.mod_self]
        simpa only [n, Nat.zero_mod, Nat.zero_add] using getD_cyclicShift_mod v vs 0
      rw [hα, hv0, hv1]

  have isEmbeddedPolygonalLink_of_cyclicShift : ∀ {A B : List (List R3)}
      (hEmbA : IsEmbeddedPolygonalLink A)
      (hlen : A.length = B.length)
      (i : Fin A.length)
      (hOther : ∀ j : Fin A.length, j ≠ i → A[j.val]'j.isLt = B[j.val]'(hlen ▸ j.isLt))
      (hShift : CyclicShiftStep (A[i.val]'i.isLt) (B[i.val]'(hlen ▸ i.isLt))),
      IsEmbeddedPolygonalLink B := by
    intro A B ⟨hLen1, hSimpleA, hDisjA⟩ hlen i hOther ⟨v, vs, hAi, hBi⟩
    set n := vs.length + 1
    have hn1 : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le _)
    have hlen_comp : ∀ j : Fin B.length,
        (B[j.val]'j.isLt).length = (A[j.val]'(hlen.symm ▸ j.isLt)).length := by
      intro j
      by_cases hj : j.val = i.val
      · have hA_eq : A[j.val]'(hlen.symm ▸ j.isLt) = v :: vs := by simpa [hj] using hAi
        have hB_eq : B[j.val]'j.isLt = vs ++ [v] := by simpa [hj] using hBi
        simp [hA_eq, hB_eq]
      · have hne : (⟨j.val, hlen.symm ▸ j.isLt⟩ : Fin A.length) ≠ i :=
          fun heq => hj (congrArg Fin.val heq)
        rw [hOther _ hne]
    have hlen_n_A : (A[i.val]'i.isLt).length = n := by simp [hAi, n]
    have hlen_n_B : (B[i.val]'(hlen ▸ i.isLt)).length = n := by simp [hBi, n]
    let Φ : Fin B.length → ℝ → ℝ := fun j s =>
      if j.val = i.val then shiftParam n s else s
    let Φ_inv : Fin A.length → ℝ → ℝ := fun j t =>
      if j.val = i.val then unshiftParam n t else t
    have hΦ_mem : ∀ (j : Fin B.length) {s : ℝ},
        s ∈ Set.Ico (0 : ℝ) ((B[j.val]'j.isLt).length : ℝ) →
        Φ j s ∈ Set.Ico (0 : ℝ) ((A[j.val]'(hlen.symm ▸ j.isLt)).length : ℝ) := by
      intro j s hs
      dsimp only [Φ]
      split_ifs with hj
      · have hs' : s ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
          have hB_eq : (B[j.val]'j.isLt).length = n := by simpa [hj] using hlen_n_B
          simpa [hB_eq] using hs
        have hA_eq : (A[j.val]'(hlen.symm ▸ j.isLt)).length = n := by simpa [hj] using hlen_n_A
        simpa [hA_eq] using shiftParam_mem hn1 hs'
      · simpa [hlen_comp j] using hs
    have hΦ_inv_mem : ∀ (j : Fin A.length) {t : ℝ},
        t ∈ Set.Ico (0 : ℝ) ((A[j.val]'j.isLt).length : ℝ) →
        Φ_inv j t ∈ Set.Ico (0 : ℝ) ((B[j.val]'(hlen ▸ j.isLt)).length : ℝ) := by
      intro j t ht
      dsimp only [Φ_inv]
      split_ifs with hj
      · have ht' : t ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
          have hA_eq : (A[j.val]'j.isLt).length = n := by simpa [hj] using hlen_n_A
          simpa [hA_eq] using ht
        have hB_eq : (B[j.val]'(hlen ▸ j.isLt)).length = n := by simpa [hj] using hlen_n_B
        simpa [hB_eq] using unshiftParam_mem hn1 ht'
      · have hne : j ≠ i := fun heq => hj (congrArg Fin.val heq)
        simpa [← hOther j hne] using ht
    have hΦ_left : ∀ (j : Fin B.length) {s : ℝ},
        s ∈ Set.Ico (0 : ℝ) ((B[j.val]'j.isLt).length : ℝ) →
        Φ_inv ⟨j.val, hlen.symm ▸ j.isLt⟩ (Φ j s) = s := by
      intro j s hs
      dsimp only [Φ, Φ_inv]
      split_ifs with hj
      · have hs' : s ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
          have hB_eq : (B[j.val]'j.isLt).length = n := by simpa [hj] using hlen_n_B
          simpa [hB_eq] using hs
        exact unshift_shift hn1 hs'
      · rfl
    have hΦ_curve : ∀ (j : Fin B.length) {s : ℝ},
        s ∈ Set.Ico (0 : ℝ) ((B[j.val]'j.isLt).length : ℝ) →
        plCurve (B[j.val]'j.isLt) s =
          plCurve (A[j.val]'(hlen.symm ▸ j.isLt)) (Φ j s) := by
      intro j s hs
      dsimp only [Φ]
      split_ifs with hj
      · have hA_eq : A[j.val]'(hlen.symm ▸ j.isLt) = v :: vs := by simpa [hj] using hAi
        have hB_eq : B[j.val]'j.isLt = vs ++ [v] := by simpa [hj] using hBi
        have hs' : s ∈ Set.Ico (0 : ℝ) ((vs.length + 1 : ℕ) : ℝ) := by simpa [hB_eq, n] using hs
        rw [hB_eq, hA_eq]
        exact plCurve_cyclicShift_Ico v vs s hs'
      · have hne : (⟨j.val, hlen.symm ▸ j.isLt⟩ : Fin A.length) ≠ i :=
          fun heq => hj (congrArg Fin.val heq)
        rw [hOther _ hne]
    have hΦ_img : ∀ (j : Fin B.length),
        plPolyImage (B[j.val]'j.isLt) = plPolyImage (A[j.val]'(hlen.symm ▸ j.isLt)) := by
      intro j
      ext x
      simp only [plPolyImage, Set.mem_image]
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨Φ j s, hΦ_mem j hs, (hΦ_curve j hs).symm⟩
      · rintro ⟨t, ht, rfl⟩
        let jA : Fin A.length := ⟨j.val, hlen.symm ▸ j.isLt⟩
        let s := Φ_inv jA t
        have hs : s ∈ Set.Ico (0 : ℝ) ((B[j.val]'j.isLt).length : ℝ) := hΦ_inv_mem jA ht
        refine ⟨s, hs, ?_⟩
        rw [hΦ_curve j hs]
        have h_inv_r : Φ j s = t := by
          dsimp only [Φ, s, Φ_inv, jA]
          split_ifs with hj
          · have ht' : t ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
              have hA_eq : (A[j.val]'(hlen.symm ▸ j.isLt)).length = n := by simpa [hj] using hlen_n_A
              simpa [hA_eq] using ht
            exact shift_unshift hn1 ht'
          · rfl
        rw [h_inv_r]
    refine ⟨hlen ▸ hLen1, ?_, ?_⟩
    · intro P hP
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hP
      let j : Fin B.length := ⟨m, hm⟩
      have hSA := hSimpleA (A[m]'(hlen.symm ▸ hm)) (List.getElem_mem _)
      refine ⟨(hlen_comp j).symm ▸ hSA.1, ?_⟩
      intro s hs t ht heq
      rw [hΦ_curve j hs, hΦ_curve j ht] at heq
      have hΦ_eq := hSA.2 (Φ j s) (hΦ_mem j hs) (Φ j t) (hΦ_mem j ht) heq
      have hinv := congrArg (Φ_inv ⟨j.val, hlen.symm ▸ j.isLt⟩) hΦ_eq
      rwa [hΦ_left j hs, hΦ_left j ht] at hinv
    · intro j₁ j₂ hjne
      rw [hΦ_img j₁, hΦ_img j₂]
      exact hDisjA ⟨j₁.val, hlen.symm ▸ j₁.isLt⟩ ⟨j₂.val, hlen.symm ▸ j₂.isLt⟩
        (fun heq => by
          have hv := congrArg Fin.val heq
          exact hjne (Fin.ext hv))

  have isRegularPolygonalLink_of_cyclicShift : ∀ {A B : List (List R3)}
      (hRegA : IsRegularPolygonalLink A)
      (hlen : A.length = B.length)
      (i : Fin A.length)
      (hOther : ∀ j : Fin A.length, j ≠ i → A[j.val]'j.isLt = B[j.val]'(hlen ▸ j.isLt))
      (hShift : CyclicShiftStep (A[i.val]'i.isLt) (B[i.val]'(hlen ▸ i.isLt))),
      IsRegularPolygonalLink B := by
    intro A B hRegA hlen i hOther hShift
    have hEmbB : IsEmbeddedPolygonalLink B :=
      isEmbeddedPolygonalLink_of_cyclicShift hRegA.1 hlen i hOther hShift
    rcases hShift with ⟨v, vs, hAi, hBi⟩
    set n := vs.length + 1
    have hn1 : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le _)
    have hlen_comp : ∀ j : Fin B.length,
        (B[j.val]'j.isLt).length = (A[j.val]'(hlen.symm ▸ j.isLt)).length := by
      intro j
      by_cases hj : j.val = i.val
      · have hA_eq : A[j.val]'(hlen.symm ▸ j.isLt) = v :: vs := by simpa [hj] using hAi
        have hB_eq : B[j.val]'j.isLt = vs ++ [v] := by simpa [hj] using hBi
        simp [hA_eq, hB_eq]
      · have hne : (⟨j.val, hlen.symm ▸ j.isLt⟩ : Fin A.length) ≠ i :=
          fun heq => hj (congrArg Fin.val heq)
        rw [hOther _ hne]
    have hlen_n_A : (A[i.val]'i.isLt).length = n := by simp [hAi, n]
    have hlen_n_B : (B[i.val]'(hlen ▸ i.isLt)).length = n := by simp [hBi, n]
    let Φ : Fin B.length → ℝ → ℝ := fun j s =>
      if j.val = i.val then shiftParam n s else s
    let Φ_inv : Fin A.length → ℝ → ℝ := fun j t =>
      if j.val = i.val then unshiftParam n t else t
    have hΦ_mem : ∀ (j : Fin B.length) {s : ℝ},
        s ∈ Set.Ico (0 : ℝ) ((B[j.val]'j.isLt).length : ℝ) →
        Φ j s ∈ Set.Ico (0 : ℝ) ((A[j.val]'(hlen.symm ▸ j.isLt)).length : ℝ) := by
      intro j s hs
      dsimp only [Φ]
      split_ifs with hj
      · have hs' : s ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
          have hB_eq : (B[j.val]'j.isLt).length = n := by simpa [hj] using hlen_n_B
          simpa [hB_eq] using hs
        have hA_eq : (A[j.val]'(hlen.symm ▸ j.isLt)).length = n := by simpa [hj] using hlen_n_A
        simpa [hA_eq] using shiftParam_mem hn1 hs'
      · simpa [hlen_comp j] using hs
    have hΦ_left : ∀ (j : Fin B.length) {s : ℝ},
        s ∈ Set.Ico (0 : ℝ) ((B[j.val]'j.isLt).length : ℝ) →
        Φ_inv ⟨j.val, hlen.symm ▸ j.isLt⟩ (Φ j s) = s := by
      intro j s hs
      dsimp only [Φ, Φ_inv]
      split_ifs with hj
      · have hs' : s ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
          have hB_eq : (B[j.val]'j.isLt).length = n := by simpa [hj] using hlen_n_B
          simpa [hB_eq] using hs
        exact unshift_shift hn1 hs'
      · rfl
    have hΦ_curve : ∀ (j : Fin B.length) {s : ℝ},
        s ∈ Set.Ico (0 : ℝ) ((B[j.val]'j.isLt).length : ℝ) →
        plCurve (B[j.val]'j.isLt) s =
          plCurve (A[j.val]'(hlen.symm ▸ j.isLt)) (Φ j s) := by
      intro j s hs
      dsimp only [Φ]
      split_ifs with hj
      · have hA_eq : A[j.val]'(hlen.symm ▸ j.isLt) = v :: vs := by simpa [hj] using hAi
        have hB_eq : B[j.val]'j.isLt = vs ++ [v] := by simpa [hj] using hBi
        have hs' : s ∈ Set.Ico (0 : ℝ) ((vs.length + 1 : ℕ) : ℝ) := by simpa [hB_eq, n] using hs
        rw [hB_eq, hA_eq]
        exact plCurve_cyclicShift_Ico v vs s hs'
      · have hne : (⟨j.val, hlen.symm ▸ j.isLt⟩ : Fin A.length) ≠ i :=
          fun heq => hj (congrArg Fin.val heq)
        rw [hOther _ hne]
    let κ : ∀ (j : Fin B.length), Fin (B[j.val]'j.isLt).length →
        Fin (A[j.val]'(hlen.symm ▸ j.isLt)).length := fun j k =>
      if hj : j.val = i.val then
        ⟨(k.val + 1) % (A[j.val]'(hlen.symm ▸ j.isLt)).length,
          Nat.mod_lt _ (by rw [← hlen_comp j]; exact Nat.zero_lt_of_lt k.isLt)⟩
      else
        ⟨k.val, hlen_comp j ▸ k.isLt⟩
    have hκ_vert : ∀ (j : Fin B.length) (k : Fin (B[j.val]'j.isLt).length),
        (B[j.val]'j.isLt)[k.val]'k.isLt =
          (A[j.val]'(hlen.symm ▸ j.isLt))[(κ j k).val]'(κ j k).isLt := by
      intro j k
      rw [getElem_eq_getD_zero, getElem_eq_getD_zero]
      let kv : ℕ := k.val
      dsimp only [κ]
      split_ifs with hj
      · change (B[j.val]'j.isLt).getD kv 0 =
          (A[j.val]'(hlen.symm ▸ j.isLt)).getD ((kv + 1) % (A[j.val]'(hlen.symm ▸ j.isLt)).length) 0
        have hA_eq : A[j.val]'(hlen.symm ▸ j.isLt) = v :: vs := by simpa [hj] using hAi
        have hB_eq : B[j.val]'j.isLt = vs ++ [v] := by simpa [hj] using hBi
        have hk_lt_n : kv < n := by simpa [kv, hB_eq, n] using k.isLt
        have hmod : kv % n = kv := Nat.mod_eq_of_lt hk_lt_n
        rw [hB_eq, hA_eq]
        simpa only [List.length_cons, n, hmod] using getD_cyclicShift_mod v vs kv
      · change (B[j.val]'j.isLt).getD kv 0 = (A[j.val]'(hlen.symm ▸ j.isLt)).getD kv 0
        have hne : (⟨j.val, hlen.symm ▸ j.isLt⟩ : Fin A.length) ≠ i :=
          fun heq => hj (congrArg Fin.val heq)
        rw [hOther _ hne]
    have hκ_next : ∀ (j : Fin B.length) (k : Fin (B[j.val]'j.isLt).length),
        (B[j.val]'j.isLt)[(k.val + 1) % (B[j.val]'j.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
          (A[j.val]'(hlen.symm ▸ j.isLt))[((κ j k).val + 1) % (A[j.val]'(hlen.symm ▸ j.isLt)).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt (κ j k).isLt)) := by
      intro j k
      rw [getElem_eq_getD_zero, getElem_eq_getD_zero]
      let kv : ℕ := k.val
      dsimp only [κ]
      split_ifs with hj
      · change (B[j.val]'j.isLt).getD ((kv + 1) % (B[j.val]'j.isLt).length) 0 =
          (A[j.val]'(hlen.symm ▸ j.isLt)).getD
            (((kv + 1) % (A[j.val]'(hlen.symm ▸ j.isLt)).length + 1) %
              (A[j.val]'(hlen.symm ▸ j.isLt)).length) 0
        have hA_eq : A[j.val]'(hlen.symm ▸ j.isLt) = v :: vs := by simpa [hj] using hAi
        have hB_eq : B[j.val]'j.isLt = vs ++ [v] := by simpa [hj] using hBi
        have hmod2 : ((kv + 1) % n + 1) % n = (kv + 1 + 1) % n := Nat.mod_add_mod (kv + 1) n 1
        rw [hB_eq, hA_eq]
        have hlen_app : (vs ++ [v]).length = n := by simp [n]
        have hlen_cons : (v :: vs).length = n := by simp [n]
        rw [hlen_app, hlen_cons, hmod2]
        exact getD_cyclicShift_mod v vs (kv + 1)
      · change (B[j.val]'j.isLt).getD ((kv + 1) % (B[j.val]'j.isLt).length) 0 =
          (A[j.val]'(hlen.symm ▸ j.isLt)).getD ((kv + 1) % (A[j.val]'(hlen.symm ▸ j.isLt)).length) 0
        have hne : (⟨j.val, hlen.symm ▸ j.isLt⟩ : Fin A.length) ≠ i :=
          fun heq => hj (congrArg Fin.val heq)
        rw [hOther _ hne]
    have hκ_param : ∀ (j : Fin B.length) (k : Fin (B[j.val]'j.isLt).length),
        ((κ j k).val : ℝ) = Φ j (k.val : ℝ) := by
      intro j k
      dsimp only [κ, Φ]
      split_ifs with hj
      · have hA_len : (A[j.val]'(hlen.symm ▸ j.isLt)).length = n := by simpa [hj] using hlen_n_A
        have hB_len : (B[j.val]'j.isLt).length = n := by simpa [hj] using hlen_n_B
        have hk_n : k.val < n := hB_len ▸ k.isLt
        simpa [hA_len] using (shiftParam_nat k.val hk_n).symm
      · rfl
    have hκ_Ioo : ∀ (j : Fin B.length) (k : Fin (B[j.val]'j.isLt).length) {s : ℝ},
        s ∈ Set.Ioo (k.val : ℝ) ((k.val : ℝ) + 1) →
        Φ j s ∈ Set.Ioo (((κ j k).val : ℝ)) (((κ j k).val : ℝ) + 1) := by
      intro j k s hs
      dsimp only [κ, Φ]
      split_ifs with hj
      · have hA_len : (A[j.val]'(hlen.symm ▸ j.isLt)).length = n := by simpa [hj] using hlen_n_A
        have hB_len : (B[j.val]'j.isLt).length = n := by simpa [hj] using hlen_n_B
        have hk_n : k.val < n := hB_len ▸ k.isLt
        simpa [hA_len] using shiftParam_Ioo k.val hk_n hs
      · exact hs
    rcases hRegA with ⟨_, hNonVertA, hVertAvoidA, hTransA⟩
    refine ⟨hEmbB, ?_, ?_, ?_⟩
    · intro P hP k
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hP
      let j : Fin B.length := ⟨m, hm⟩
      rw [hκ_vert j k, hκ_next j k]
      exact hNonVertA (A[m]'(hlen.symm ▸ hm)) (List.getElem_mem _) (κ j k)
    · intro a k b s hs hxy
      rw [hκ_vert a k, hΦ_curve b hs] at hxy
      obtain ⟨habA, hs_eq⟩ := hVertAvoidA
        ⟨a.val, hlen.symm ▸ a.isLt⟩ (κ a k)
        ⟨b.val, hlen.symm ▸ b.isLt⟩ (Φ b s) (hΦ_mem b hs) hxy
      have hab : a = b := by
        have hv := congrArg Fin.val habA
        exact Fin.ext hv
      subst hab
      rw [hκ_param a k] at hs_eq
      have hk_mem : (k.val : ℝ) ∈ Set.Ico (0 : ℝ) ((B[a.val]'a.isLt).length : ℝ) :=
        ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr k.isLt⟩
      have hinv := congrArg (Φ_inv ⟨a.val, hlen.symm ▸ a.isLt⟩) hs_eq.symm
      rw [hΦ_left a hs, hΦ_left a hk_mem] at hinv
      exact ⟨rfl, hinv.symm⟩
    · intro i₁ i₂ k₁ k₂ s₁ hs₁ s₂ hs₂ hne hxy
      have hs₁_Ico : s₁ ∈ Set.Ico (0 : ℝ) ((B[i₁.val]'i₁.isLt).length : ℝ) := by
        have hk₁_r : (k₁.val : ℝ) + 1 ≤ ((B[i₁.val]'i₁.isLt).length : ℝ) := by
          exact_mod_cast k₁.isLt
        exact ⟨le_trans (Nat.cast_nonneg _) hs₁.1.le, lt_of_lt_of_le hs₁.2 hk₁_r⟩
      have hs₂_Ico : s₂ ∈ Set.Ico (0 : ℝ) ((B[i₂.val]'i₂.isLt).length : ℝ) := by
        have hk₂_r : (k₂.val : ℝ) + 1 ≤ ((B[i₂.val]'i₂.isLt).length : ℝ) := by
          exact_mod_cast k₂.isLt
        exact ⟨le_trans (Nat.cast_nonneg _) hs₂.1.le, lt_of_lt_of_le hs₂.2 hk₂_r⟩
      have hne' : (i₁.val, Φ i₁ s₁) ≠ (i₂.val, Φ i₂ s₂) := by
        intro heq
        apply hne
        have hi_eq : i₁ = i₂ := Fin.ext (Prod.mk.inj heq).1
        subst hi_eq
        have hinv := congrArg (Φ_inv ⟨i₁.val, hlen.symm ▸ i₁.isLt⟩) (Prod.mk.inj heq).2
        rw [hΦ_left i₁ hs₁_Ico, hΦ_left i₁ hs₂_Ico] at hinv
        exact Prod.ext rfl hinv
      rw [hΦ_curve i₁ hs₁_Ico, hΦ_curve i₂ hs₂_Ico] at hxy
      obtain ⟨hdet, h3⟩ := hTransA
        ⟨i₁.val, hlen.symm ▸ i₁.isLt⟩ ⟨i₂.val, hlen.symm ▸ i₂.isLt⟩
        (κ i₁ k₁) (κ i₂ k₂)
        (Φ i₁ s₁) (hκ_Ioo i₁ k₁ hs₁)
        (Φ i₂ s₂) (hκ_Ioo i₂ k₂ hs₂)
        hne' hxy
      refine ⟨?_, ?_⟩
      · simpa only [hκ_vert i₁ k₁, hκ_next i₁ k₁, hκ_vert i₂ k₂, hκ_next i₂ k₂] using hdet
      · intro i₃ s₃ hs₃ hxy₃
        rw [hΦ_curve i₃ hs₃, hΦ_curve i₁ hs₁_Ico] at hxy₃
        rcases h3 ⟨i₃.val, hlen.symm ▸ i₃.isLt⟩ (Φ i₃ s₃) (hΦ_mem i₃ hs₃) hxy₃ with
          ⟨hi_eq, hs_eq⟩ | ⟨hi_eq, hs_eq⟩
        · left
          have hi₃₁ : i₃ = i₁ := by
            have hv := congrArg Fin.val hi_eq
            exact Fin.ext hv
          subst hi₃₁
          have hinv := congrArg (Φ_inv ⟨i₃.val, hlen.symm ▸ i₃.isLt⟩) hs_eq
          rw [hΦ_left i₃ hs₃, hΦ_left i₃ hs₁_Ico] at hinv
          exact ⟨rfl, hinv⟩
        · right
          have hi₃₂ : i₃ = i₂ := by
            have hv := congrArg Fin.val hi_eq
            exact Fin.ext hv
          subst hi₃₂
          have hinv := congrArg (Φ_inv ⟨i₃.val, hlen.symm ▸ i₃.isLt⟩) hs_eq
          rw [hΦ_left i₃ hs₃, hΦ_left i₃ hs₂_Ico] at hinv
          exact ⟨rfl, hinv⟩

  have inLinkBall_rot1_fwd : ∀ (F G : List (List R3)) (r : ℝ) (c : ℕ),
      InLinkBall F r G →
      InLinkBall (F.set c ((F.getD c []).rotate 1)) r (G.set c ((G.getD c []).rotate 1)) := by
    intro F G r c ⟨⟨hLenGF, hCompGF⟩, hDistGF⟩
    set F' := F.set c ((F.getD c []).rotate 1)
    set G' := G.set c ((G.getD c []).rotate 1)
    have hF'_len : F'.length = F.length := List.length_set
    have hG'_len : G'.length = G.length := List.length_set
    refine ⟨⟨by rw [hG'_len, hLenGF, hF'_len], ?_⟩, ?_⟩
    · intro c'
      by_cases hc' : c' < F.length
      · have hc'G : c' < G.length := by omega
        have hc'F' : c' < F'.length := by omega
        have hc'G' : c' < G'.length := by omega
        rw [getD_nil_eq G' c' hc'G', getD_nil_eq F' c' hc'F']
        by_cases hcc : c' = c
        · subst hcc
          simp only [G', F', List.getElem_set_self, List.length_rotate]
          exact hCompGF c'
        · have hne : c ≠ c' := Ne.symm hcc
          have hG'_ne : G'[c']'hc'G' = G[c']'hc'G := by simp [G', hne]
          have hF'_ne : F'[c']'hc'F' = F[c']'hc' := by simp [F', hne]
          rw [hG'_ne, hF'_ne, ← getD_nil_eq G c' hc'G, ← getD_nil_eq F c' hc']
          exact hCompGF c'
      · have hleF' : F'.length ≤ c' := by omega
        have hleG' : G'.length ≤ c' := by omega
        rw [getD_nil_of_le G' c' hleG', getD_nil_of_le F' c' hleF']
    · intro c' hc'F' k hk
      have hc'F : c' < F.length := by omega
      have hc'G : c' < G.length := by omega
      have hc'G' : c' < G'.length := by omega
      by_cases hcc : c' = c
      · subst hcc
        have hF'_c : F'.getD c' [] = (F.getD c' []).rotate 1 := by
          rw [getD_nil_eq F' c' hc'F']
          simp [F']
        have hG'_c : G'.getD c' [] = (G.getD c' []).rotate 1 := by
          rw [getD_nil_eq G' c' hc'G']
          simp [G']
        rw [hF'_c] at hk ⊢
        rw [hG'_c]
        have hkF : k < (F.getD c' []).length := by simpa [List.length_rotate] using hk
        have hlen_c : (G.getD c' []).length = (F.getD c' []).length := hCompGF c'
        have hkG_rot : k < ((G.getD c' []).rotate 1).length := by
          rw [List.length_rotate, hlen_c]
          exact hkF
        have hposF : 0 < (F.getD c' []).length := Nat.zero_lt_of_lt hkF
        have hmodF : (k + 1) % (F.getD c' []).length < (F.getD c' []).length :=
          Nat.mod_lt _ hposF
        have hmodG : (k + 1) % (G.getD c' []).length < (G.getD c' []).length := by
          rw [hlen_c]; exact hmodF
        rw [← getElem_eq_getD_zero _ k hk, ← getElem_eq_getD_zero _ k hkG_rot,
            List.getElem_rotate, List.getElem_rotate,
            getElem_eq_getD_zero _ _ hmodG, getElem_eq_getD_zero _ _ hmodF, hlen_c]
        exact hDistGF c' hc'F ((k + 1) % (F.getD c' []).length) hmodF
      · have hne : c ≠ c' := Ne.symm hcc
        have hF'_ne : F'.getD c' [] = F.getD c' [] := by
          rw [getD_nil_eq F' c' hc'F', getD_nil_eq F c' hc'F]
          simp [F', hne]
        have hG'_ne : G'.getD c' [] = G.getD c' [] := by
          rw [getD_nil_eq G' c' hc'G', getD_nil_eq G c' hc'G]
          simp [G', hne]
        rw [hF'_ne] at hk ⊢
        rw [hG'_ne]
        exact hDistGF c' hc'F k hk

  have inLinkBall_rot1_bwd_emb : ∀ (F : List (List R3)) (r : ℝ) (c : ℕ),
      c < F.length →
      1 ≤ (F.getD c []).length →
      (∀ L : List (List R3), InLinkBall F r L → IsEmbeddedPolygonalLink L) →
      ∀ L : List (List R3),
        InLinkBall (F.set c ((F.getD c []).rotate 1)) r L →
        IsEmbeddedPolygonalLink L := by
    intro F r c hc hn1 hBall L hL_in
    set F₁ := F.set c ((F.getD c []).rotate 1)
    rcases hL_in with ⟨⟨hLenL, hCompL⟩, hDistL⟩
    have hF₁_len : F₁.length = F.length := List.length_set
    have hcF₁ : c < F₁.length := by omega
    have hcL : c < L.length := by omega
    have hFc_len : 1 ≤ (F[c]'hc).length := by rwa [← getD_nil_eq F c hc]
    cases hFc : F[c]'hc with
    | nil => simp [hFc] at hFc_len
    | cons v vs =>
      have hF₁_c : F₁.getD c [] = vs ++ [v] := by
        rw [getD_nil_eq F₁ c hcF₁]
        simp only [F₁, List.getElem_set_self]
        rw [getD_nil_eq F c hc, hFc, List.rotate_cons_succ, List.rotate_zero]
      have hLc_len : (L[c]'hcL).length = vs.length + 1 := by
        have h1 := hCompL c
        rw [getD_nil_eq L c hcL, hF₁_c] at h1
        simpa using h1
      have hLc_ne : L[c]'hcL ≠ [] := List.ne_nil_of_length_pos (by omega)
      let ws : List R3 := (L[c]'hcL).dropLast
      let w : R3 := (L[c]'hcL).getLast hLc_ne
      have hLc_eq : ws ++ [w] = L[c]'hcL := List.dropLast_append_getLast hLc_ne
      have hws_len : ws.length = vs.length := by
        have h := congrArg List.length hLc_eq
        simp only [List.length_append, List.length_singleton, hLc_len] at h
        omega
      let L_prev : List (List R3) := L.set c (w :: ws)
      have hLprev_len : L_prev.length = L.length := List.length_set
      have hcLprev : c < L_prev.length := by omega
      have hBall_prev : InLinkBall F r L_prev := by
        refine ⟨⟨by omega, ?_⟩, ?_⟩
        · intro c'
          by_cases hc' : c' < F.length
          · have hc'L : c' < L.length := by omega
            have hc'Lprev : c' < L_prev.length := by omega
            have hc'F₁ : c' < F₁.length := by omega
            rw [getD_nil_eq L_prev c' hc'Lprev, getD_nil_eq F c' hc']
            by_cases hcc : c' = c
            · subst hcc
              simp [L_prev, hFc, hws_len]
            · have hne : c ≠ c' := Ne.symm hcc
              have hLp_ne : L_prev[c']'hc'Lprev = L[c']'hc'L := by simp [L_prev, hne]
              have hF₁_ne : F₁[c']'hc'F₁ = F[c']'hc' := by simp [F₁, hne]
              rw [hLp_ne, ← hF₁_ne, ← getD_nil_eq L c' hc'L, ← getD_nil_eq F₁ c' hc'F₁]
              exact hCompL c'
          · rw [getD_nil_of_le L_prev c' (by omega), getD_nil_of_le F c' (by omega)]
        · intro c' hc'F k hk
          have hc'F₁ : c' < F₁.length := by omega
          have hc'L : c' < L.length := by omega
          have hc'Lprev : c' < L_prev.length := by omega
          by_cases hcc : c' = c
          · subst hcc
            have hLp_c : L_prev.getD c' [] = w :: ws := by
              rw [getD_nil_eq L_prev c' hc'Lprev]
              simp [L_prev]
            have hF_c : F.getD c' [] = v :: vs := by
              rw [getD_nil_eq F c' hc'F, hFc]
            have hL_c : L.getD c' [] = ws ++ [w] := by
              rw [getD_nil_eq L c' hc'L, ← hLc_eq]
            rw [hF_c] at hk ⊢
            rw [hLp_c]
            cases k with
            | zero =>
              have hm_lt : vs.length < (F₁.getD c' []).length := by
                rw [hF₁_c]; simp
              have h_dist := hDistL c' hc'F₁ vs.length hm_lt
              rw [hL_c, hF₁_c] at h_dist
              have hw_end : (ws ++ [w]).getD vs.length 0 = w := by
                have hlt : vs.length < (ws ++ [w]).length := by simp [hws_len]
                rw [← getElem_eq_getD_zero _ _ hlt,
                    List.getElem_append_right (by omega)]
                simp [hws_len]
              have hv_end : (vs ++ [v]).getD vs.length 0 = v := by
                have hlt : vs.length < (vs ++ [v]).length := by simp
                rw [← getElem_eq_getD_zero _ _ hlt,
                    List.getElem_append_right (le_refl _)]
                simp
              rw [hw_end, hv_end] at h_dist
              simpa [List.getD] using h_dist
            | succ j =>
              have hj_lt : j < vs.length := by
                simp only [List.length_cons] at hk
                omega
              have hj_F₁ : j < (F₁.getD c' []).length := by
                rw [hF₁_c]; simp; omega
              have h_dist := hDistL c' hc'F₁ j hj_F₁
              rw [hL_c, hF₁_c] at h_dist
              have hw_j : (ws ++ [w]).getD j 0 = ws.getD j 0 := by
                have hlt1 : j < (ws ++ [w]).length := by simp [hws_len]; omega
                have hlt2 : j < ws.length := by omega
                rw [← getElem_eq_getD_zero _ _ hlt1, ← getElem_eq_getD_zero _ _ hlt2,
                    List.getElem_append_left hlt2]
              have hv_j : (vs ++ [v]).getD j 0 = vs.getD j 0 := by
                have hlt1 : j < (vs ++ [v]).length := by simp; omega
                rw [← getElem_eq_getD_zero _ _ hlt1, ← getElem_eq_getD_zero _ _ hj_lt,
                    List.getElem_append_left hj_lt]
              rw [hw_j, hv_j] at h_dist
              simpa [List.getD] using h_dist
          · have hne : c ≠ c' := Ne.symm hcc
            have hLp_ne : L_prev.getD c' [] = L.getD c' [] := by
              rw [getD_nil_eq L_prev c' hc'Lprev, getD_nil_eq L c' hc'L]
              simp [L_prev, hne]
            have hF₁_ne : F₁.getD c' [] = F.getD c' [] := by
              rw [getD_nil_eq F₁ c' hc'F₁, getD_nil_eq F c' hc'F]
              simp [F₁, hne]
            rw [hLp_ne, ← hF₁_ne]
            exact hDistL c' hc'F₁ k (by rwa [hF₁_ne])
      let i_prev : Fin L_prev.length := ⟨c, hcLprev⟩
      have hOther_prev : ∀ j : Fin L_prev.length, j ≠ i_prev →
          L_prev[j.val]'j.isLt = L[j.val]'(hLprev_len ▸ j.isLt) := by
        intro j hj
        have hne : c ≠ j.val := fun heq => hj (Fin.ext heq.symm)
        simp [L_prev, hne]
      have hShift_prev : CyclicShiftStep
          (L_prev[i_prev.val]'i_prev.isLt) (L[i_prev.val]'(hLprev_len ▸ i_prev.isLt)) :=
        ⟨w, ws, by simp [L_prev, i_prev], hLc_eq.symm⟩
      exact isEmbeddedPolygonalLink_of_cyclicShift
        (hBall L_prev hBall_prev) hLprev_len i_prev hOther_prev hShift_prev

  let neqBool : R3 → R3 → Bool := fun x y =>
    @decide (x ≠ y) (Classical.propDecidable _)
  let diffBit : R3 → R3 → ℕ := fun x y =>
    if neqBool x y then 1 else 0

  have polyDiffCount_snoc : ∀ (A B : List R3), A.length = B.length → ∀ (x y : R3),
      polyDiffCount (A ++ [x]) (B ++ [y]) = polyDiffCount A B + diffBit x y := by
    intro A B hAB x y
    change ((List.range (A ++ [x]).length).filter (fun k =>
        neqBool ((A ++ [x]).getD k 0) ((B ++ [y]).getD k 0))).length =
      ((List.range A.length).filter (fun k => neqBool (A.getD k 0) (B.getD k 0))).length +
        diffBit x y
    rw [List.length_append, List.length_singleton, List.range_succ,
        List.filter_append, List.length_append]
    have h_pre : ((List.range A.length).filter (fun k =>
          neqBool ((A ++ [x]).getD k 0) ((B ++ [y]).getD k 0))).length =
        ((List.range A.length).filter (fun k => neqBool (A.getD k 0) (B.getD k 0))).length := by
      apply congrArg List.length
      apply List.filter_congr
      intro k hk
      have hkA : k < A.length := List.mem_range.mp hk
      have hkB : k < B.length := hAB ▸ hkA
      have h1 : (A ++ [x]).getD k 0 = A.getD k 0 := by
        have hkAx : k < (A ++ [x]).length := by simp; omega
        rw [← getElem_eq_getD_zero _ _ hkAx, ← getElem_eq_getD_zero _ _ hkA,
            List.getElem_append_left hkA]
      have h2 : (B ++ [y]).getD k 0 = B.getD k 0 := by
        have hkBy : k < (B ++ [y]).length := by simp; omega
        rw [← getElem_eq_getD_zero _ _ hkBy, ← getElem_eq_getD_zero _ _ hkB,
            List.getElem_append_left hkB]
      exact congrArg₂ neqBool h1 h2
    have h_end : ([A.length].filter (fun k =>
          neqBool ((A ++ [x]).getD k 0) ((B ++ [y]).getD k 0))).length = diffBit x y := by
      have hx : (A ++ [x]).getD A.length 0 = x := by
        have hlt : A.length < (A ++ [x]).length := by simp
        rw [← getElem_eq_getD_zero _ _ hlt, List.getElem_append_right (le_refl _)]
        simp
      have hy : (B ++ [y]).getD A.length 0 = y := by
        have hlt : A.length < (B ++ [y]).length := by simp [hAB]
        rw [← getElem_eq_getD_zero _ _ hlt, List.getElem_append_right (by omega)]
        simp [hAB]
      have hpred : neqBool ((A ++ [x]).getD A.length 0) ((B ++ [y]).getD A.length 0) =
          neqBool x y := congrArg₂ neqBool hx hy
      rw [List.filter_cons, List.filter_nil, hpred]
      dsimp only [diffBit]
      cases neqBool x y <;> rfl
    rw [h_pre, h_end]

  have polyDiffCount_cons : ∀ (x y : R3) (A B : List R3),
      polyDiffCount (x :: A) (y :: B) = diffBit x y + polyDiffCount A B := by
    intro x y A B
    change ((List.range (x :: A).length).filter (fun k =>
        neqBool ((x :: A).getD k 0) ((y :: B).getD k 0))).length =
      diffBit x y +
        ((List.range A.length).filter (fun k => neqBool (A.getD k 0) (B.getD k 0))).length
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons]
    have h0 : neqBool ((x :: A).getD 0 0) ((y :: B).getD 0 0) = neqBool x y := by
      simp [List.getD]
    have h_tail : (((List.range A.length).map Nat.succ).filter (fun k =>
          neqBool ((x :: A).getD k 0) ((y :: B).getD k 0))).length =
        ((List.range A.length).filter (fun k => neqBool (A.getD k 0) (B.getD k 0))).length := by
      rw [List.filter_map, List.length_map]
      apply congrArg List.length
      apply List.filter_congr
      intro k _
      simp [Function.comp, List.getD]
    rw [h0]
    dsimp only [diffBit]
    cases neqBool x y
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      exact h_tail
    · simp only [↓reduceIte, List.length_cons, h_tail]
      omega

  have polyDiffCount_rotate1 : ∀ (P Q : List R3), P.length = Q.length →
      polyDiffCount (P.rotate 1) (Q.rotate 1) = polyDiffCount P Q := by
    intro P Q hPQ
    cases P with
    | nil =>
      cases Q with
      | nil => rfl
      | cons _ _ => simp at hPQ
    | cons v₁ vs₁ =>
      cases Q with
      | nil => simp at hPQ
      | cons v₂ vs₂ =>
        have hvs : vs₁.length = vs₂.length := by simpa using hPQ
        simp only [List.rotate_cons_succ, List.rotate_zero]
        rw [polyDiffCount_snoc vs₁ vs₂ hvs v₁ v₂, polyDiffCount_cons v₁ v₂ vs₁ vs₂, Nat.add_comm]

  have linkDiffCount_rot1 : ∀ (G H : List (List R3)) (c : ℕ),
      SameLinkShape G H →
      linkDiffCount (G.set c ((G.getD c []).rotate 1)) (H.set c ((H.getD c []).rotate 1)) =
        linkDiffCount G H := by
    intro G H c ⟨hLenGH, hCompGH⟩
    let G' := G.set c ((G.getD c []).rotate 1)
    let H' := H.set c ((H.getD c []).rotate 1)
    unfold linkDiffCount
    have hG'_len : G'.length = G.length := List.length_set
    have hH'_len : H'.length = H.length := List.length_set
    rw [hG'_len]
    apply congrArg List.sum
    apply List.map_congr_left
    intro c' hc'
    have hc'G : c' < G.length := List.mem_range.mp hc'
    have hc'H : c' < H.length := hLenGH ▸ hc'G
    have hc'G' : c' < G'.length := by omega
    have hc'H' : c' < H'.length := by omega
    by_cases hcc : c' = c
    · subst hcc
      have hG'_c : G'.getD c' [] = (G.getD c' []).rotate 1 := by
        rw [getD_nil_eq G' c' hc'G']; simp [G']
      have hH'_c : H'.getD c' [] = (H.getD c' []).rotate 1 := by
        rw [getD_nil_eq H' c' hc'H']; simp [H']
      rw [hG'_c, hH'_c]
      exact polyDiffCount_rotate1 _ _ (hCompGH c')
    · have hne : c ≠ c' := Ne.symm hcc
      have hG'_ne : G'.getD c' [] = G.getD c' [] := by
        rw [getD_nil_eq G' c' hc'G', getD_nil_eq G c' hc'G]; simp [G', hne]
      have hH'_ne : H'.getD c' [] = H.getD c' [] := by
        rw [getD_nil_eq H' c' hc'H', getD_nil_eq H c' hc'H]; simp [H', hne]
      rw [hG'_ne, hH'_ne]

  have eq_of_linkDiffCount_eq_zero : ∀ (F G H : List (List R3)),
      SameLinkShape G F → SameLinkShape H F → linkDiffCount G H = 0 → G = H := by
    intro F G H ⟨hLenGF, hCompGF⟩ ⟨hLenHF, hCompHF⟩ hZero
    have hLenGH : G.length = H.length := hLenGF.trans hLenHF.symm
    have hCompGH : ∀ c, (G.getD c []).length = (H.getD c []).length :=
      fun c => (hCompGF c).trans (hCompHF c).symm
    unfold linkDiffCount at hZero
    rw [List.sum_eq_zero_iff] at hZero
    apply List.ext_getElem hLenGH
    intro c hcG hcH
    have hc_mem : polyDiffCount (G.getD c []) (H.getD c []) ∈
        (List.range G.length).map (fun c' => polyDiffCount (G.getD c' []) (H.getD c' [])) :=
      List.mem_map_of_mem (List.mem_range.mpr hcG)
    have hPolyZero : polyDiffCount (G.getD c []) (H.getD c []) = 0 := hZero _ hc_mem
    unfold polyDiffCount at hPolyZero
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at hPolyZero
    have hLen_c : (G[c]'hcG).length = (H[c]'hcH).length := by
      have h := hCompGH c
      rwa [getD_nil_eq G c hcG, getD_nil_eq H c hcH] at h
    apply List.ext_getElem hLen_c
    intro k hkG hkH
    have hk_range : k ∈ List.range (G.getD c []).length := by
      rw [List.mem_range, getD_nil_eq G c hcG]
      exact hkG
    have hnot := hPolyZero k hk_range
    rw [getD_nil_eq G c hcG, getD_nil_eq H c hcH,
        ← getElem_eq_getD_zero _ k hkG, ← getElem_eq_getD_zero _ k hkH] at hnot
    by_contra hne_k
    exact hnot (@decide_eq_true _ (Classical.propDecidable _) hne_k)

  have exists_diff_of_linkDiffCount_pos : ∀ (G H : List (List R3)),
      0 < linkDiffCount G H →
      ∃ c < G.length, ∃ k < (G.getD c []).length,
        (G.getD c []).getD k 0 ≠ (H.getD c []).getD k 0 := by
    intro G H hPos
    by_contra hAllEq
    push_neg at hAllEq
    have hZero : linkDiffCount G H = 0 := by
      unfold linkDiffCount
      apply List.sum_eq_zero
      intro x hx
      rcases List.mem_map.mp hx with ⟨c, hc_range, rfl⟩
      have hcG : c < G.length := List.mem_range.mp hc_range
      unfold polyDiffCount
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro k hk_range
      have hkG : k < (G.getD c []).length := List.mem_range.mp hk_range
      have heq := hAllEq c hcG k hkG
      intro htrue
      exact absurd heq ((@decide_eq_true_eq _ (Classical.propDecidable _)).mp htrue)
    omega

  have list_sum_range_eq_finset : ∀ (m : ℕ) (f : ℕ → ℕ),
      ((List.range m).map f).sum = ∑ c ∈ Finset.range m, f c := by
    intro m f
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
      simp

  have split_tail3 : ∀ (P : List R3) (h3 : 3 ≤ P.length),
      P = P.take (P.length - 3) ++
        [P[P.length - 3]'(by omega), P[P.length - 2]'(by omega), P[P.length - 1]'(by omega)] := by
    intro P h3
    set n := P.length
    have hlen_rhs : (P.take (n - 3) ++
        [P[n - 3]'(by omega), P[n - 2]'(by omega), P[n - 1]'(by omega)]).length = n := by
      simp only [List.length_append, List.length_take, List.length_cons, List.length_nil]
      omega
    apply List.ext_getElem hlen_rhs.symm
    intro m hm₁ hm₂
    by_cases hm : m < (P.take (n - 3)).length
    · rw [List.getElem_append_left hm, List.getElem_take]
    · rw [List.getElem_append_right (Nat.le_of_not_lt hm)]
      have htake_len : (P.take (n - 3)).length = n - 3 := by
        rw [List.length_take]; omega
      have hd_cases : m - (P.take (n - 3)).length = 0 ∨
          m - (P.take (n - 3)).length = 1 ∨
          m - (P.take (n - 3)).length = 2 := by omega
      rcases hd_cases with hd | hd | hd
      · simp only [hd, List.getElem_cons_zero]
        congr 1; omega
      · simp only [hd, List.getElem_cons_succ, List.getElem_cons_zero]
        congr 1; omega
      · simp only [hd, List.getElem_cons_succ, List.getElem_cons_zero]
        congr 1; omega

  have tail_drop : ∀ (G H : List (List R3)) (h_len : G.length = H.length) (i : Fin G.length),
      SameLinkShape G H →
      3 ≤ (G[i.val]'i.isLt).length →
      (G[i.val]'i.isLt).getD ((G[i.val]'i.isLt).length - 2) 0 ≠
        (H[i.val]'(h_len ▸ i.isLt)).getD ((G[i.val]'i.isLt).length - 2) 0 →
      ∃ (R_G R_H : List R3) (U_G V_G W_G U_H V_H W_H : R3),
        R_G.length = R_H.length ∧
        G[i.val]'i.isLt = R_G ++ [U_G, V_G, W_G] ∧
        H[i.val]'(h_len ▸ i.isLt) = R_H ++ [U_H, V_H, W_H] ∧
        (∀ V_star : R3,
          linkDiffCount
            (G.set i.val (R_G ++ [U_G, V_star, W_G]))
            (H.set i.val (R_H ++ [U_H, V_star, W_H])) + 1 =
            linkDiffCount G H) := by
    intro G H h_len i ⟨_, hCompGH⟩ h3 hNeq
    let P := G[i.val]'i.isLt
    let Q := H[i.val]'(h_len ▸ i.isLt)
    have hiH : i.val < H.length := h_len ▸ i.isLt
    have hPQ_len : P.length = Q.length := by
      have h := hCompGH i.val
      rwa [getD_nil_eq G i.val i.isLt, getD_nil_eq H i.val hiH] at h
    have hQ3 : 3 ≤ Q.length := hPQ_len ▸ h3
    let R_G := P.take (P.length - 3)
    let U_G := P[P.length - 3]'(by omega)
    let V_G := P[P.length - 2]'(by omega)
    let W_G := P[P.length - 1]'(by omega)
    let R_H := Q.take (Q.length - 3)
    let U_H := Q[Q.length - 3]'(by omega)
    let V_H := Q[Q.length - 2]'(by omega)
    let W_H := Q[Q.length - 1]'(by omega)
    have hR_len : R_G.length = R_H.length := by
      simp only [R_G, R_H, List.length_take, hPQ_len]
    have hP_split : P = R_G ++ [U_G, V_G, W_G] := split_tail3 P h3
    have hQ_split : Q = R_H ++ [U_H, V_H, W_H] := split_tail3 Q hQ3
    have hVG_ne_VH : V_G ≠ V_H := by
      have hVG_eq : V_G = P.getD (P.length - 2) 0 :=
        getElem_eq_getD_zero P (P.length - 2) (by omega)
      have hVH_eq : V_H = Q.getD (P.length - 2) 0 := by
        dsimp only [V_H]
        have hidx : Q.length - 2 = P.length - 2 := by omega
        simp only [hidx]
        exact getElem_eq_getD_zero Q (P.length - 2) (by omega)
      rw [hVG_eq, hVH_eq]
      exact hNeq
    refine ⟨R_G, R_H, U_G, V_G, W_G, U_H, V_H, W_H, hR_len, hP_split, hQ_split, ?_⟩
    intro V_star
    have h_poly_drop :
        polyDiffCount (R_G ++ [U_G, V_star, W_G]) (R_H ++ [U_H, V_star, W_H]) + 1 =
          polyDiffCount P Q := by
      have h_assoc1 : ∀ (R : List R3) (u x w : R3),
          R ++ [u, x, w] = ((R ++ [u]) ++ [x]) ++ [w] := by
        intro R u x w; simp [List.append_assoc]
      have hRU_len : (R_G ++ [U_G]).length = (R_H ++ [U_H]).length := by simp [hR_len]
      have hRUV_len1 : ((R_G ++ [U_G]) ++ [V_star]).length =
          ((R_H ++ [U_H]) ++ [V_star]).length := by simp [hR_len]
      have hRUV_len2 : ((R_G ++ [U_G]) ++ [V_G]).length =
          ((R_H ++ [U_H]) ++ [V_H]).length := by simp [hR_len]
      rw [hP_split, hQ_split, h_assoc1 R_G U_G V_star W_G, h_assoc1 R_H U_H V_star W_H,
          h_assoc1 R_G U_G V_G W_G, h_assoc1 R_H U_H V_H W_H,
          polyDiffCount_snoc _ _ hRUV_len1, polyDiffCount_snoc _ _ hRU_len,
          polyDiffCount_snoc _ _ hRUV_len2, polyDiffCount_snoc _ _ hRU_len]
      have hbit_eq : diffBit V_star V_star = 0 := by
        dsimp only [diffBit, neqBool]
        simp
      have hbit_ne : diffBit V_G V_H = 1 := by
        dsimp only [diffBit, neqBool]
        exact if_pos (@decide_eq_true _ (Classical.propDecidable _) hVG_ne_VH)
      rw [hbit_eq, hbit_ne]
      omega
    let G_new := G.set i.val (R_G ++ [U_G, V_star, W_G])
    let H_new := H.set i.val (R_H ++ [U_H, V_star, W_H])
    change linkDiffCount G_new H_new + 1 = linkDiffCount G H
    unfold linkDiffCount
    have hGn_len : G_new.length = G.length := List.length_set
    have hHn_len : H_new.length = H.length := List.length_set
    rw [hGn_len, list_sum_range_eq_finset, list_sum_range_eq_finset]
    have hi_mem : i.val ∈ Finset.range G.length := Finset.mem_range.mpr i.isLt
    rw [← Finset.add_sum_erase _ _ hi_mem,
        ← Finset.add_sum_erase (Finset.range G.length)
          (fun c => polyDiffCount (G.getD c []) (H.getD c [])) hi_mem]
    have h_at_i_new : polyDiffCount (G_new.getD i.val []) (H_new.getD i.val []) =
        polyDiffCount (R_G ++ [U_G, V_star, W_G]) (R_H ++ [U_H, V_star, W_H]) := by
      have hiGn : i.val < G_new.length := by omega
      have hiHn : i.val < H_new.length := by omega
      rw [getD_nil_eq G_new i.val hiGn, getD_nil_eq H_new i.val hiHn]
      simp [G_new, H_new]
    have h_at_i_old : polyDiffCount (G.getD i.val []) (H.getD i.val []) =
        polyDiffCount P Q := by
      rw [getD_nil_eq G i.val i.isLt, getD_nil_eq H i.val hiH]
    have h_rest :
        ∑ c ∈ (Finset.range G.length).erase i.val,
          polyDiffCount (G_new.getD c []) (H_new.getD c []) =
        ∑ c ∈ (Finset.range G.length).erase i.val,
          polyDiffCount (G.getD c []) (H.getD c []) := by
      apply Finset.sum_congr rfl
      intro c hc_er
      have hne : i.val ≠ c := (Finset.ne_of_mem_erase hc_er).symm
      have hcG : c < G.length := Finset.mem_range.mp (Finset.mem_of_mem_erase hc_er)
      have hcH : c < H.length := h_len ▸ hcG
      have hcGn : c < G_new.length := by omega
      have hcHn : c < H_new.length := by omega
      have hGn_c : G_new.getD c [] = G.getD c [] := by
        rw [getD_nil_eq G_new c hcGn, getD_nil_eq G c hcG]; simp [G_new, hne]
      have hHn_c : H_new.getD c [] = H.getD c [] := by
        rw [getD_nil_eq H_new c hcHn, getD_nil_eq H c hcH]; simp [H_new, hne]
      rw [hGn_c, hHn_c]
    rw [h_at_i_new, h_at_i_old, h_rest]
    omega

  refine ⟨eq_of_linkDiffCount_eq_zero, ?_⟩
  intro F G H r hr hBall hG hH hRegG hRegH hd_pos
  obtain ⟨c, hcG, k, hkG, hNeq_ck⟩ := exists_diff_of_linkDiffCount_pos G H hd_pos
  have hcF : c < F.length := hG.1.1 ▸ hcG
  have hcH : c < H.length := hH.1.1.symm ▸ hcF
  set n := (G.getD c []).length
  have hn_F : (F.getD c []).length = n := (hG.1.2 c).symm
  have hn_H : (H.getD c []).length = n := (hH.1.2 c).trans hn_F
  have hn3 : 3 ≤ n := by
    have hSimple := hRegG.1.2.1 (G[c]'hcG) (List.getElem_mem hcG)
    have hlen_Gc : (G[c]'hcG).length = n := by rw [← getD_nil_eq G c hcG]
    exact hlen_Gc ▸ hSimple.1

  have reg_rot1_step : ∀ (M : List (List R3)),
      c < M.length →
      1 ≤ (M.getD c []).length →
      IsRegularPolygonalLink M →
      let M' := M.set c ((M.getD c []).rotate 1)
      IsRegularPolygonalLink M' ∧ RegularLinkStep M M' := by
    intro M hcM hn1M hRegM
    let M' := M.set c ((M.getD c []).rotate 1)
    have hMc_len : 1 ≤ (M[c]'hcM).length := by rwa [← getD_nil_eq M c hcM]
    cases hMc : M[c]'hcM with
    | nil => simp [hMc] at hMc_len
    | cons v vs =>
      have hlenM : M.length = M'.length := List.length_set.symm
      let iM : Fin M.length := ⟨c, hcM⟩
      have hOtherM : ∀ j : Fin M.length, j ≠ iM →
          M[j.val]'j.isLt = M'[j.val]'(hlenM ▸ j.isLt) := by
        intro j hj
        have hne : c ≠ j.val := fun heq => hj (Fin.ext heq.symm)
        simp [M', hne]
      have hShiftM : CyclicShiftStep
          (M[iM.val]'iM.isLt) (M'[iM.val]'(hlenM ▸ iM.isLt)) := by
        refine ⟨v, vs, hMc, ?_⟩
        simp only [M', iM, List.getElem_set_self]
        rw [getD_nil_eq M c hcM, hMc, List.rotate_cons_succ, List.rotate_zero]
      have hRegM' : IsRegularPolygonalLink M' :=
        isRegularPolygonalLink_of_cyclicShift hRegM hlenM iM hOtherM hShiftM
      have hAtom : AtomicRegularStep M M' :=
        AtomicRegularStep.cyclicShift hRegM hRegM' hlenM iM hOtherM hShiftM
      exact ⟨hRegM', Or.inl (Or.inl hAtom)⟩

  let rotLink : List (List R3) → ℕ → List (List R3) :=
    fun L s => L.set c ((L.getD c []).rotate s)

  have rotLink_zero : ∀ (L : List (List R3)), c < L.length → rotLink L 0 = L := by
    intro L hcL
    dsimp only [rotLink]
    rw [List.rotate_zero, getD_nil_eq L c hcL, List.set_getElem_self]

  have rotLink_succ : ∀ (L : List (List R3)) (s : ℕ), c < L.length →
      (rotLink L s).set c (((rotLink L s).getD c []).rotate 1) = rotLink L (s + 1) := by
    intro L s hcL
    have hcLs : c < (rotLink L s).length := by simp [rotLink, hcL]
    have hget : (rotLink L s).getD c [] = (L.getD c []).rotate s := by
      rw [getD_nil_eq (rotLink L s) c hcLs]
      simp [rotLink]
    rw [hget]
    dsimp only [rotLink]
    rw [List.set_set, List.rotate_rotate]

  have iter_rot : ∀ s : ℕ,
      (∀ L : List (List R3), InLinkBall (rotLink F s) r L → IsEmbeddedPolygonalLink L) ∧
      InLinkBall (rotLink F s) r (rotLink G s) ∧
      InLinkBall (rotLink F s) r (rotLink H s) ∧
      IsRegularPolygonalLink (rotLink G s) ∧
      IsRegularPolygonalLink (rotLink H s) ∧
      Relation.ReflTransGen RegularLinkStep G (rotLink G s) ∧
      Relation.ReflTransGen RegularLinkStep H (rotLink H s) ∧
      linkDiffCount (rotLink G s) (rotLink H s) = linkDiffCount G H := by
    intro s
    induction s with
    | zero =>
      rw [rotLink_zero F hcF, rotLink_zero G hcG, rotLink_zero H hcH]
      exact ⟨hBall, hG, hH, hRegG, hRegH,
        Relation.ReflTransGen.refl, Relation.ReflTransGen.refl, rfl⟩
    | succ s ih =>
      rcases ih with ⟨hBall_s, hGs, hHs, hRegGs, hRegHs, hChGs, hChHs, hDiffs⟩
      have hcFs : c < (rotLink F s).length := by simp [rotLink, hcF]
      have hcGs : c < (rotLink G s).length := by simp [rotLink, hcG]
      have hcHs : c < (rotLink H s).length := by simp [rotLink, hcH]
      have hn1Fs : 1 ≤ ((rotLink F s).getD c []).length := by
        rw [getD_nil_eq _ c hcFs]
        simp only [rotLink, List.getElem_set_self, List.length_rotate, hn_F]
        omega
      have hn1Gs : 1 ≤ ((rotLink G s).getD c []).length := by
        rw [getD_nil_eq _ c hcGs]
        simp only [rotLink, List.getElem_set_self, List.length_rotate]
        omega
      have hn1Hs : 1 ≤ ((rotLink H s).getD c []).length := by
        rw [getD_nil_eq _ c hcHs]
        simp only [rotLink, List.getElem_set_self, List.length_rotate, hn_H]
        omega
      have hBall_s1 : ∀ L, InLinkBall (rotLink F (s + 1)) r L → IsEmbeddedPolygonalLink L := by
        rw [← rotLink_succ F s hcF]
        exact inLinkBall_rot1_bwd_emb (rotLink F s) r c hcFs hn1Fs hBall_s
      have hGs1 : InLinkBall (rotLink F (s + 1)) r (rotLink G (s + 1)) := by
        rw [← rotLink_succ F s hcF, ← rotLink_succ G s hcG]
        exact inLinkBall_rot1_fwd (rotLink F s) (rotLink G s) r c hGs
      have hHs1 : InLinkBall (rotLink F (s + 1)) r (rotLink H (s + 1)) := by
        rw [← rotLink_succ F s hcF, ← rotLink_succ H s hcH]
        exact inLinkBall_rot1_fwd (rotLink F s) (rotLink H s) r c hHs
      obtain ⟨hRegGs1_raw, hStepG_raw⟩ := reg_rot1_step (rotLink G s) hcGs hn1Gs hRegGs
      rw [rotLink_succ G s hcG] at hRegGs1_raw hStepG_raw
      obtain ⟨hRegHs1_raw, hStepH_raw⟩ := reg_rot1_step (rotLink H s) hcHs hn1Hs hRegHs
      rw [rotLink_succ H s hcH] at hRegHs1_raw hStepH_raw
      have hShapeGH_s : SameLinkShape (rotLink G s) (rotLink H s) :=
        ⟨hGs.1.1.trans hHs.1.1.symm, fun c' => (hGs.1.2 c').trans (hHs.1.2 c').symm⟩
      have hDiff_s1 : linkDiffCount (rotLink G (s + 1)) (rotLink H (s + 1)) =
          linkDiffCount G H := by
        rw [← rotLink_succ G s hcG, ← rotLink_succ H s hcH,
            linkDiffCount_rot1 _ _ c hShapeGH_s, hDiffs]
      exact ⟨hBall_s1, hGs1, hHs1, hRegGs1_raw, hRegHs1_raw,
        Relation.ReflTransGen.tail hChGs hStepG_raw,
        Relation.ReflTransGen.tail hChHs hStepH_raw,
        hDiff_s1⟩

  let s_align := k + 2
  obtain ⟨hBall_rot, hG_rot, hH_rot, hRegG_rot, hRegH_rot, hChG, hChH, hDiff_rot⟩ :=
    iter_rot s_align
  let F_rot := rotLink F s_align
  let G_rot := rotLink G s_align
  let H_rot := rotLink H s_align
  have h_len : G_rot.length = H_rot.length := hG_rot.1.1.trans hH_rot.1.1.symm
  have hcG_rot : c < G_rot.length := by simp [G_rot, rotLink, hcG]
  let i : Fin G_rot.length := ⟨c, hcG_rot⟩
  have hShapeGH_rot : SameLinkShape G_rot H_rot :=
    ⟨h_len, fun c' => (hG_rot.1.2 c').trans (hH_rot.1.2 c').symm⟩
  have hGrot_i : G_rot[i.val]'i.isLt = (G.getD c []).rotate s_align := by
    simp [G_rot, rotLink, i]
  have hHrot_i : H_rot[i.val]'(h_len ▸ i.isLt) = (H.getD c []).rotate s_align := by
    simp [H_rot, rotLink, i]
  have hGrot_i_len : (G_rot[i.val]'i.isLt).length = n := by
    rw [hGrot_i, List.length_rotate]
  have h3_rot : 3 ≤ (G_rot[i.val]'i.isLt).length := hGrot_i_len ▸ hn3
  have h_mod_align : ((n - 2) + s_align) % n = k := by
    have h_add : (n - 2) + s_align = n + k := by dsimp [s_align]; omega
    rw [h_add, Nat.add_mod_left, Nat.mod_eq_of_lt hkG]
  have hGrot_val : (G_rot[i.val]'i.isLt).getD ((G_rot[i.val]'i.isLt).length - 2) 0 =
      (G.getD c []).getD k 0 := by
    rw [hGrot_i_len, hGrot_i]
    have hlt_rot : n - 2 < ((G.getD c []).rotate s_align).length := by
      rw [List.length_rotate]; omega
    rw [← getElem_eq_getD_zero _ (n - 2) hlt_rot, List.getElem_rotate]
    have hlt_mod : ((n - 2) + s_align) % (G.getD c []).length < (G.getD c []).length :=
      Nat.mod_lt _ (by omega)
    rw [getElem_eq_getD_zero _ _ hlt_mod]
    simp only [n, h_mod_align]
  have hHrot_val : (H_rot[i.val]'(h_len ▸ i.isLt)).getD ((G_rot[i.val]'i.isLt).length - 2) 0 =
      (H.getD c []).getD k 0 := by
    rw [hGrot_i_len, hHrot_i]
    have hlt_rot : n - 2 < ((H.getD c []).rotate s_align).length := by
      rw [List.length_rotate, hn_H]; omega
    rw [← getElem_eq_getD_zero _ (n - 2) hlt_rot, List.getElem_rotate]
    have hlt_mod : ((n - 2) + s_align) % (H.getD c []).length < (H.getD c []).length :=
      Nat.mod_lt _ (by omega)
    rw [getElem_eq_getD_zero _ _ hlt_mod]
    simp only [hn_H, h_mod_align]
  have hNeq_rot : (G_rot[i.val]'i.isLt).getD ((G_rot[i.val]'i.isLt).length - 2) 0 ≠
      (H_rot[i.val]'(h_len ▸ i.isLt)).getD ((G_rot[i.val]'i.isLt).length - 2) 0 := by
    rw [hGrot_val, hHrot_val]
    exact hNeq_ck
  obtain ⟨R_G, R_H, U_G, V_G, W_G, U_H, V_H, W_H, hR_len, hGi_split, hHi_split, hDrop⟩ :=
    tail_drop G_rot H_rot h_len i hShapeGH_rot h3_rot hNeq_rot
  refine ⟨F_rot, G_rot, H_rot, h_len, i, R_G, R_H, U_G, V_G, W_G, U_H, V_H, W_H,
    hBall_rot, hG_rot, hH_rot, hRegG_rot, hRegH_rot, hChG, hChH,
    hR_len, hGi_split, hHi_split, ?_⟩
  intro V_star
  rw [hDrop V_star, hDiff_rot]


theorem ball_regular_links_isotopic_by_hops : ∀ (F : List (List R3)) (r : ℝ), 0 < r →
      (∀ L : List (List R3), InLinkBall F r L → IsEmbeddedPolygonalLink L) →
      ∀ G H : List (List R3),
        InLinkBall F r G → InLinkBall F r H →
        IsRegularPolygonalLink G → IsRegularPolygonalLink H →
        Relation.ReflTransGen RegularLinkStep G H :=
by
  have reg_step_symm : ∀ {X Y : List (List R3)},
      RegularLinkStep X Y → RegularLinkStep Y X := by
    intro X Y h
    rcases h with hSym | hFwd | hBwd
    · exact Or.inl hSym.symm
    · exact Or.inr (Or.inr hFwd)
    · exact Or.inr (Or.inl hBwd)

  have reg_chain_symm : ∀ {X Y : List (List R3)},
      Relation.ReflTransGen RegularLinkStep X Y →
      Relation.ReflTransGen RegularLinkStep Y X := by
    intro X Y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
        exact Relation.ReflTransGen.trans
          (Relation.ReflTransGen.single (reg_step_symm hbc)) ih

  have hSeg_weak : ∀ V : List R3, 3 ≤ V.length →
      plPolyImage V = plEdgeUnion V ∧ (IsSimplePoly V → SegmentSimple V) :=
    fun V hV =>
      ⟨(pl_segment_simple_and_tail_tri_embedded.1 V hV).1,
       (pl_segment_simple_and_tail_tri_embedded.1 V hV).2.mp⟩

  have hop_to_pivot : ∀ (F_rot L_rot : List (List R3)) (r : ℝ),
      (∀ L : List (List R3), InLinkBall F_rot r L → IsEmbeddedPolygonalLink L) →
      IsRegularPolygonalLink L_rot →
      ∀ (i : Fin L_rot.length) (R : List R3) (U V₁ W V_star : R3),
        L_rot[i.val]'i.isLt = R ++ [U, V₁, W] →
        InLinkBall F_rot r (L_rot.set i.val (R ++ [U, V_star, W])) →
        plPolyImage (L_rot[i.val]'i.isLt) ∩ convexHull ℝ ({V₁, V_star, W} : Set R3) =
          segment ℝ V₁ W →
        (∀ j : Fin L_rot.length, j ≠ i →
          Disjoint (plPolyImage (L_rot[j.val]'j.isLt)) (convexHull ℝ ({V₁, V_star, W} : Set R3))) →
        plPolyImage (R ++ [U, V_star, W]) ∩ convexHull ℝ ({U, V₁, V_star} : Set R3) =
          segment ℝ U V_star →
        (∀ j : Fin L_rot.length, j ≠ i →
          Disjoint (plPolyImage (L_rot[j.val]'j.isLt)) (convexHull ℝ ({U, V₁, V_star} : Set R3))) →
        det2XY V₁ V_star W ≠ 0 →
        det2XY U V₁ V_star ≠ 0 →
        (IsEmbeddedPolygonalLink (L_rot.set i.val (R ++ [U, V₁, V_star, W])) →
          IsRegularPolygonalLink (L_rot.set i.val (R ++ [U, V₁, V_star, W]))) →
        (IsEmbeddedPolygonalLink (L_rot.set i.val (R ++ [U, V_star, W])) →
          IsRegularPolygonalLink (L_rot.set i.val (R ++ [U, V_star, W]))) →
        IsRegularPolygonalLink (L_rot.set i.val (R ++ [U, V_star, W])) ∧
          Relation.ReflTransGen RegularLinkStep L_rot (L_rot.set i.val (R ++ [U, V_star, W])) := by
    intro F_rot L_rot r hBall_rot hReg_L i R U V₁ W V_star hLi
      hM₂_ball hClr1_self hClr1_other hClr2_self hClr2_other
      hDet1 hDet2 hReg_M₁_imp hReg_M₂_imp
    let M₁ : List (List R3) := L_rot.set i.val (R ++ [U, V₁, V_star, W])
    let M₂ : List (List R3) := L_rot.set i.val (R ++ [U, V_star, W])
    have hReg_M₂ : IsRegularPolygonalLink M₂ := hReg_M₂_imp (hBall_rot M₂ hM₂_ball)
    have hLi_assoc : L_rot[i.val]'i.isLt = (R ++ [U]) ++ [V₁, W] := by
      simpa [List.append_assoc] using hLi
    have hEmb_M₁_raw := pl_segment_simple_and_tail_tri_embedded.2
      L_rot i (R ++ [U]) V₁ V_star W hReg_L.1 (by simp) hLi_assoc
      hDet1 hClr1_self hClr1_other
    have hEmb_M₁ : IsEmbeddedPolygonalLink M₁ := by
      simpa [M₁, List.append_assoc] using hEmb_M₁_raw
    have hReg_M₁ : IsRegularPolygonalLink M₁ := hReg_M₁_imp hEmb_M₁
    have hlen1 : L_rot.length = M₁.length := List.length_set.symm
    have hExp1 : RegularTriangleExpand L_rot M₁ := by
      refine ⟨hReg_L, hReg_M₁, hlen1, i, ?_, R ++ [U], V₁, V_star, W, [],
        ?_, ?_, hDet1, hClr1_self, hClr1_other⟩
      · intro j hj
        have hne : i.val ≠ j.val := fun heq => hj (Fin.ext heq.symm)
        simp [M₁, hne]
      · simpa [List.append_assoc] using hLi
      · simp [M₁, List.append_assoc]
    have hlen2 : M₂.length = M₁.length := by simp [M₂, M₁]
    let i₂ : Fin M₂.length := ⟨i.val, by simp [M₂, i.isLt]⟩
    have hM₂_i : M₂[i₂.val]'i₂.isLt = R ++ [U, V_star, W] := by simp [M₂, i₂]
    have hExp2 : RegularTriangleExpand M₂ M₁ := by
      refine ⟨hReg_M₂, hReg_M₁, hlen2, i₂, ?_, R, U, V₁, V_star, [W],
        ?_, ?_, hDet2, ?_, ?_⟩
      · intro j hj
        have hne : i.val ≠ j.val := fun heq => hj (Fin.ext heq.symm)
        simp [M₂, M₁, hne]
      · simp [M₂, i₂, List.append_assoc]
      · simp [M₁, i₂, List.append_assoc]
      · rw [hM₂_i]
        exact hClr2_self
      · intro j hj
        have hne : i.val ≠ j.val := fun heq => hj (Fin.ext heq.symm)
        have hj_lt : j.val < L_rot.length := by simpa [M₂] using j.isLt
        have hj_eq : M₂[j.val]'j.isLt = L_rot[j.val]'hj_lt := by simp [M₂, hne]
        rw [hj_eq]
        exact hClr2_other ⟨j.val, hj_lt⟩ (fun heq => by
          have hv : j.val = i.val := congrArg Fin.val heq
          exact hj (Fin.ext hv))
    exact ⟨hReg_M₂, Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single (Or.inr (Or.inl hExp1)))
      (Relation.ReflTransGen.single (Or.inr (Or.inr hExp2)))⟩

  have main_ind : ∀ (d : ℕ) (r : ℝ), 0 < r →
      ∀ (F G H : List (List R3)),
        (∀ L : List (List R3), InLinkBall F r L → IsEmbeddedPolygonalLink L) →
        InLinkBall F r G → InLinkBall F r H →
        IsRegularPolygonalLink G → IsRegularPolygonalLink H →
        linkDiffCount G H = d →
        Relation.ReflTransGen RegularLinkStep G H := by
    intro d
    induction d with
    | zero =>
        intro r _ F G H _ hG hH _ _ hd
        have hEq := cyclic_shift_tail_alignment_in_ball.1 F G H hG.1 hH.1 hd
        subst hEq
        exact Relation.ReflTransGen.refl
    | succ d ih =>
        intro r hr F G H hBall hG hH hRegG hRegH hd
        have hd_pos : 0 < linkDiffCount G H := by omega
        obtain ⟨F_rot, G_rot, H_rot, h_len, i, R_G, R_H,
          U_G, V_G, W_G, U_H, V_H, W_H,
          hBall_rot, hG_rot, hH_rot, hRegG_rot, hRegH_rot,
          hChG, hChH, hR_len, hGi_rot, hHi_rot, hDiffDrop⟩ :=
          cyclic_shift_tail_alignment_in_ball.2 F G H r hr hBall hG hH hRegG hRegH hd_pos
        let i_H : Fin H_rot.length := ⟨i.val, h_len ▸ i.isLt⟩
        obtain ⟨planes_G, hPlanes_G_nz, hPlanes_G_spec⟩ :=
          gp_point_picker_and_foliated_tri_clearance.2 hSeg_weak
            F_rot G_rot r hr hBall_rot hG_rot i R_G U_G V_G W_G hGi_rot
        obtain ⟨planes_H, hPlanes_H_nz, hPlanes_H_spec⟩ :=
          gp_point_picker_and_foliated_tri_clearance.2 hSeg_weak
            F_rot H_rot r hr hBall_rot hH_rot i_H R_H U_H V_H W_H hHi_rot
        obtain ⟨lines_G, hLines_G_nz, hLines_G_spec⟩ :=
          tail_insert_and_replace_regularity_lines G_rot hRegG_rot i R_G U_G V_G W_G hGi_rot
        obtain ⟨lines_H, hLines_H_nz, hLines_H_spec⟩ :=
          tail_insert_and_replace_regularity_lines H_rot hRegH_rot i_H R_H U_H V_H W_H hHi_rot
        let v₀ : R3 := (F_rot.getD i.val []).getD (R_G.length + 1) 0
        have hLines_all : ∀ l ∈ lines_G ++ lines_H, l.1 ≠ (0, 0) := by
          intro l hl
          rcases List.mem_append.mp hl with hlG | hlH
          · exact hLines_G_nz l hlG
          · exact hLines_H_nz l hlH
        have hPlanes_all : ∀ P ∈ planes_G ++ planes_H, P.1 ≠ 0 := by
          intro P hP
          rcases List.mem_append.mp hP with hPG | hPH
          · exact hPlanes_G_nz P hPG
          · exact hPlanes_H_nz P hPH
        obtain ⟨V_star, hV_ball_G, hV_lines, hV_planes⟩ :=
          gp_point_picker_and_foliated_tri_clearance.1 v₀ r hr
            (lines_G ++ lines_H) (planes_G ++ planes_H) hLines_all hPlanes_all
        have hV_lines_G : ∀ l ∈ lines_G, dot2D l.1 (projXY V_star) ≠ l.2 :=
          fun l hl => hV_lines l (List.mem_append_left _ hl)
        have hV_lines_H : ∀ l ∈ lines_H, dot2D l.1 (projXY V_star) ≠ l.2 :=
          fun l hl => hV_lines l (List.mem_append_right _ hl)
        have hV_planes_G : ∀ P ∈ planes_G, inner ℝ P.1 V_star ≠ P.2 :=
          fun P hP => hV_planes P (List.mem_append_left _ hP)
        have hV_planes_H : ∀ P ∈ planes_H, inner ℝ P.1 V_star ≠ P.2 :=
          fun P hP => hV_planes P (List.mem_append_right _ hP)
        have hV_ball_H : ‖V_star - (F_rot.getD i_H.val []).getD (R_H.length + 1) 0‖ < r := by
          dsimp only [i_H]
          rw [← hR_len]
          exact hV_ball_G
        obtain ⟨hG'_ball, hClrG1_self, hClrG1_other, hClrG2_self, hClrG2_other⟩ :=
          hPlanes_G_spec V_star hV_ball_G hV_planes_G
        obtain ⟨hH'_ball, hClrH1_self, hClrH1_other, hClrH2_self, hClrH2_other⟩ :=
          hPlanes_H_spec V_star hV_ball_H hV_planes_H
        obtain ⟨hDetG1, hDetG2, hRegG_M₁, hRegG_M₂⟩ := hLines_G_spec V_star hV_lines_G
        obtain ⟨hDetH1, hDetH2, hRegH_M₁, hRegH_M₂⟩ := hLines_H_spec V_star hV_lines_H
        obtain ⟨hRegG'_rot, hHopG⟩ := hop_to_pivot F_rot G_rot r hBall_rot hRegG_rot
          i R_G U_G V_G W_G V_star hGi_rot
          hG'_ball hClrG1_self hClrG1_other hClrG2_self hClrG2_other
          hDetG1 hDetG2 hRegG_M₁ hRegG_M₂
        obtain ⟨hRegH'_rot, hHopH⟩ := hop_to_pivot F_rot H_rot r hBall_rot hRegH_rot
          i_H R_H U_H V_H W_H V_star hHi_rot
          hH'_ball hClrH1_self hClrH1_other hClrH2_self hClrH2_other
          hDetH1 hDetH2 hRegH_M₁ hRegH_M₂
        have hd_next : linkDiffCount
            (G_rot.set i.val (R_G ++ [U_G, V_star, W_G]))
            (H_rot.set i_H.val (R_H ++ [U_H, V_star, W_H])) = d := by
          have h1 := hDiffDrop V_star
          dsimp only [i_H]
          omega
        have hMid := ih r hr F_rot
          (G_rot.set i.val (R_G ++ [U_G, V_star, W_G]))
          (H_rot.set i_H.val (R_H ++ [U_H, V_star, W_H]))
          hBall_rot hG'_ball hH'_ball hRegG'_rot hRegH'_rot hd_next
        exact Relation.ReflTransGen.trans hChG
          (Relation.ReflTransGen.trans hHopG
            (Relation.ReflTransGen.trans hMid
              (Relation.ReflTransGen.trans (reg_chain_symm hHopH) (reg_chain_symm hChH))))

  intro F r hr hBall G H hG hH hRegG hRegH
  exact main_ind (linkDiffCount G H) r hr F G H hBall hG hH hRegG hRegH rfl


theorem cyclic_shift_multi_rotation : ∀ (polys : List (List R3)) (rot : Fin polys.length → ℕ),
    IsRegularPolygonalLink polys →
    IsRegularPolygonalLink (rotLink polys rot) ∧
    (∀ c : Fin polys.length,
      plPolyImage ((rotLink polys rot)[c.val]'(by simp [rotLink])) =
        plPolyImage (polys[c.val]'c.isLt)) ∧
    Relation.ReflTransGen SymAtomicRegularStep polys (rotLink polys rot) :=
by
  have getElem_eq_getD_zero : ∀ (P : List R3) (k : ℕ) (hk : k < P.length),
      P[k]'hk = P.getD k 0 := by
    intro P k hk
    simp [List.getD, List.getElem?_eq_getElem hk]

  have getD_cyclicShift_mod : ∀ (v : R3) (vs : List R3) (m : ℕ),
      (vs ++ [v]).getD (m % (vs.length + 1)) 0 =
        (v :: vs).getD ((m + 1) % (vs.length + 1)) 0 := by
    intro v vs m
    set n := vs.length + 1
    have h1 : m % n < (vs ++ [v]).length := by
      simp only [List.length_append, List.length_singleton]
      exact Nat.mod_lt m (Nat.succ_pos vs.length)
    have h2 : (m + 1) % n < (v :: vs).length :=
      Nat.mod_lt (m + 1) (Nat.succ_pos vs.length)
    rw [← getElem_eq_getD_zero _ _ h1, ← getElem_eq_getD_zero _ _ h2]
    by_cases hr : m % n < vs.length
    · have hmod1 : (m + 1) % n = m % n + 1 := by
        rw [← Nat.mod_add_mod m n 1, Nat.mod_eq_of_lt (by omega : m % n + 1 < n)]
      simp only [List.getElem_append_left hr, hmod1, List.getElem_cons_succ]
    · have hr_eq : m % n = vs.length := by
        have := Nat.mod_lt m (show 0 < n by omega)
        omega
      have hmod1 : (m + 1) % n = 0 := by
        rw [← Nat.mod_add_mod m n 1, hr_eq]
        exact Nat.mod_self n
      simp only [hr_eq, List.getElem_append_right (le_refl vs.length), Nat.sub_self,
        List.getElem_cons_zero, hmod1]

  have plCurve_Ico_eq : ∀ (V : List R3) (h : V.length ≠ 0) (t : ℝ),
      t ∈ Set.Ico (0 : ℝ) (V.length : ℝ) →
      plCurve V t =
        (1 - (t - ((Int.floor t).toNat : ℝ))) •
          V.getD ((Int.floor t).toNat % V.length) 0 +
        (t - ((Int.floor t).toNat : ℝ)) •
          V.getD (((Int.floor t).toNat + 1) % V.length) 0 := by
    intro V h t ht
    have hn_pos : (0 : ℝ) < (V.length : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    have hfl : Int.floor (t / (V.length : ℝ)) = 0 := by
      rw [Int.floor_eq_zero_iff]
      exact ⟨div_nonneg ht.1 hn_pos.le, (div_lt_one hn_pos).mpr ht.2⟩
    unfold plCurve
    rw [dif_neg h]
    dsimp only
    have hs : t - (V.length : ℝ) * (Int.floor (t / (V.length : ℝ)) : ℝ) = t := by
      rw [hfl]
      simp
    simp only [hs, getElem_eq_getD_zero]

  let shiftParam : ℕ → ℝ → ℝ := fun n s =>
    if s + 1 < (n : ℝ) then s + 1 else s + 1 - (n : ℝ)
  let unshiftParam : ℕ → ℝ → ℝ := fun n t =>
    if 1 ≤ t then t - 1 else t - 1 + (n : ℝ)

  have shiftParam_mem : ∀ {n : ℕ}, 1 ≤ n → ∀ {s : ℝ},
      s ∈ Set.Ico (0 : ℝ) (n : ℝ) → shiftParam n s ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
    intro n hn s ⟨hs0, hsn⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [shiftParam]
    split_ifs with hlt <;> exact ⟨by linarith, by linarith⟩

  have unshiftParam_mem : ∀ {n : ℕ}, 1 ≤ n → ∀ {t : ℝ},
      t ∈ Set.Ico (0 : ℝ) (n : ℝ) → unshiftParam n t ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
    intro n hn t ⟨ht0, htn⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [unshiftParam]
    split_ifs with hle <;> exact ⟨by linarith, by linarith⟩

  have unshift_shift : ∀ {n : ℕ}, 1 ≤ n → ∀ {s : ℝ},
      s ∈ Set.Ico (0 : ℝ) (n : ℝ) → unshiftParam n (shiftParam n s) = s := by
    intro n hn s ⟨hs0, hsn⟩
    dsimp only [shiftParam, unshiftParam]
    split_ifs <;> linarith

  have shift_unshift : ∀ {n : ℕ}, 1 ≤ n → ∀ {t : ℝ},
      t ∈ Set.Ico (0 : ℝ) (n : ℝ) → shiftParam n (unshiftParam n t) = t := by
    intro n hn t ⟨ht0, htn⟩
    dsimp only [shiftParam, unshiftParam]
    split_ifs <;> linarith

  have shiftParam_nat : ∀ {n : ℕ} (k : ℕ), k < n →
      shiftParam n (k : ℝ) = (((k + 1) % n : ℕ) : ℝ) := by
    intro n k hk
    dsimp only [shiftParam]
    by_cases hk1 : k + 1 < n
    · have hk1_r : (k : ℝ) + 1 < (n : ℝ) := by exact_mod_cast hk1
      rw [if_pos hk1_r, Nat.mod_eq_of_lt hk1]
      push_cast
      ring
    · have hkeq : k + 1 = n := by omega
      have hnot : ¬ ((k : ℝ) + 1 < (n : ℝ)) := by
        have : (k : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hkeq
        linarith
      rw [if_neg hnot, hkeq, Nat.mod_self]
      have : (k : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hkeq
      simp [this]

  have shiftParam_Ioo : ∀ {n : ℕ} (k : ℕ), k < n → ∀ {s : ℝ},
      s ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1) →
      shiftParam n s ∈
        Set.Ioo (((k + 1) % n : ℕ) : ℝ) ((((k + 1) % n : ℕ) : ℝ) + 1) := by
    intro n k hk s ⟨hlo, hhi⟩
    dsimp only [shiftParam]
    by_cases hk1 : k + 1 < n
    · have hk2 : (k : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (by omega : k + 2 ≤ n)
      rw [if_pos (by linarith), Nat.mod_eq_of_lt hk1]
      push_cast
      exact ⟨by linarith, by linarith⟩
    · have hkeq : k + 1 = n := by omega
      have hkeq_r : (k : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hkeq
      rw [if_neg (by linarith), hkeq, Nat.mod_self]
      push_cast
      exact ⟨by linarith, by linarith⟩

  have plCurve_cyclicShift_Ico : ∀ (v : R3) (vs : List R3) (s : ℝ),
      s ∈ Set.Ico (0 : ℝ) ((vs.length + 1 : ℕ) : ℝ) →
      plCurve (vs ++ [v]) s = plCurve (v :: vs) (shiftParam (vs.length + 1) s) := by
    intro v vs s hs
    set n := vs.length + 1
    have hlen₂ : (vs ++ [v]).length = n := by simp [n]
    have hlen₁ : (v :: vs).length = n := by simp [n]
    have hn_ne₂ : (vs ++ [v]).length ≠ 0 := by omega
    have hn_ne₁ : (v :: vs).length ≠ 0 := by omega
    have hs_mem₂ : s ∈ Set.Ico (0 : ℝ) ((vs ++ [v]).length : ℝ) := by simpa [hlen₂] using hs
    have hsh_mem : shiftParam n s ∈ Set.Ico (0 : ℝ) (n : ℝ) := shiftParam_mem (by omega) hs
    have hsh_mem₁ : shiftParam n s ∈ Set.Ico (0 : ℝ) ((v :: vs).length : ℝ) := by
      simpa [hlen₁] using hsh_mem
    rw [plCurve_Ico_eq (vs ++ [v]) hn_ne₂ s hs_mem₂,
        plCurve_Ico_eq (v :: vs) hn_ne₁ (shiftParam n s) hsh_mem₁]
    have hz_nonneg : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs.1
    have hz_lt : Int.floor s < (n : ℤ) := by
      rw [Int.floor_lt]
      simpa using hs.2
    set k : ℕ := (Int.floor s).toNat
    have hk_cast_z : (k : ℤ) = Int.floor s := Int.toNat_of_nonneg hz_nonneg
    have hk_lt : k < n := by omega
    have hk_le_s : (k : ℝ) ≤ s := by
      have := Int.floor_le s
      exact_mod_cast (hk_cast_z.symm ▸ this)
    have hs_lt_k1 : s < (k : ℝ) + 1 := by
      have := Int.lt_floor_add_one s
      exact_mod_cast (hk_cast_z.symm ▸ this)
    dsimp only [shiftParam]
    by_cases hlt : s + 1 < (n : ℝ)
    · rw [if_pos hlt]
      have hfl1 : (Int.floor (s + 1)).toNat = k + 1 := by
        rw [Int.floor_add_one, ← hk_cast_z]
        omega
      have hα : s + 1 - (((Int.floor (s + 1)).toNat : ℕ) : ℝ) = s - (k : ℝ) := by
        rw [hfl1]
        push_cast
        ring
      have hv0 : (vs ++ [v]).getD (k % (vs ++ [v]).length) 0 =
          (v :: vs).getD ((Int.floor (s + 1)).toNat % (v :: vs).length) 0 := by
        rw [hlen₂, hlen₁, hfl1]
        exact getD_cyclicShift_mod v vs k
      have hv1 : (vs ++ [v]).getD ((k + 1) % (vs ++ [v]).length) 0 =
          (v :: vs).getD (((Int.floor (s + 1)).toNat + 1) % (v :: vs).length) 0 := by
        rw [hlen₂, hlen₁, hfl1]
        exact getD_cyclicShift_mod v vs (k + 1)
      rw [hα, hv0, hv1]
    · rw [if_neg hlt]
      have hkeq : k + 1 = n := by
        by_contra hne
        have hk2 : (k : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (by omega : k + 2 ≤ n)
        linarith
      have hkeq_r : (k : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hkeq
      have hfl0 : Int.floor (s + 1 - (n : ℝ)) = 0 := by
        rw [Int.floor_eq_zero_iff]
        exact ⟨by linarith, by linarith⟩
      have hnat0 : (Int.floor (s + 1 - (n : ℝ))).toNat = 0 := by simp [hfl0]
      have hα : s + 1 - (n : ℝ) - (((Int.floor (s + 1 - (n : ℝ))).toNat : ℕ) : ℝ) = s - (k : ℝ) := by
        rw [hnat0]
        simp only [Nat.cast_zero, sub_zero]
        linarith
      have hv0 : (vs ++ [v]).getD (k % (vs ++ [v]).length) 0 =
          (v :: vs).getD ((Int.floor (s + 1 - (n : ℝ))).toNat % (v :: vs).length) 0 := by
        rw [hlen₂, hlen₁, hnat0, ← hkeq]
        have h := getD_cyclicShift_mod v vs k
        simpa only [n, hkeq, Nat.mod_self, Nat.zero_mod] using h
      have hv1 : (vs ++ [v]).getD ((k + 1) % (vs ++ [v]).length) 0 =
          (v :: vs).getD (((Int.floor (s + 1 - (n : ℝ))).toNat + 1) % (v :: vs).length) 0 := by
        rw [hlen₂, hlen₁, hnat0, hkeq, Nat.mod_self]
        simpa only [n, Nat.zero_mod, Nat.zero_add] using getD_cyclicShift_mod v vs 0
      rw [hα, hv0, hv1]

  have plPolyImage_cyclicShift : ∀ (v : R3) (vs : List R3),
      plPolyImage (vs ++ [v]) = plPolyImage (v :: vs) := by
    intro v vs
    set n := vs.length + 1
    have hn1 : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le _)
    have hlen₂ : (vs ++ [v]).length = n := by simp [n]
    have hlen₁ : (v :: vs).length = n := by simp [n]
    ext x
    simp only [plPolyImage, Set.mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hs' : s ∈ Set.Ico (0 : ℝ) (n : ℝ) := by simpa [hlen₂] using hs
      refine ⟨shiftParam n s, ?_, (plCurve_cyclicShift_Ico v vs s hs').symm⟩
      simpa [hlen₁] using shiftParam_mem hn1 hs'
    · rintro ⟨t, ht, rfl⟩
      have ht' : t ∈ Set.Ico (0 : ℝ) (n : ℝ) := by simpa [hlen₁] using ht
      let s := unshiftParam n t
      have hs' : s ∈ Set.Ico (0 : ℝ) (n : ℝ) := unshiftParam_mem hn1 ht'
      refine ⟨s, by simpa [hlen₂] using hs', ?_⟩
      rw [plCurve_cyclicShift_Ico v vs s hs', shift_unshift hn1 ht']

  have isRegularPolygonalLink_of_cyclicShift : ∀ {A B : List (List R3)}
      (hRegA : IsRegularPolygonalLink A)
      (hlen : A.length = B.length)
      (i : Fin A.length)
      (hOther : ∀ j : Fin A.length, j ≠ i → A[j.val]'j.isLt = B[j.val]'(hlen ▸ j.isLt))
      (hShift : CyclicShiftStep (A[i.val]'i.isLt) (B[i.val]'(hlen ▸ i.isLt))),
      IsRegularPolygonalLink B := by
    intro A B hRegA hlen i hOther ⟨v, vs, hAi, hBi⟩
    set n := vs.length + 1
    have hn1 : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le _)
    have hlen_comp : ∀ j : Fin B.length,
        (B[j.val]'j.isLt).length = (A[j.val]'(hlen.symm ▸ j.isLt)).length := by
      intro j
      by_cases hj : j.val = i.val
      · have hA_eq : A[j.val]'(hlen.symm ▸ j.isLt) = v :: vs := by simpa [hj] using hAi
        have hB_eq : B[j.val]'j.isLt = vs ++ [v] := by simpa [hj] using hBi
        simp [hA_eq, hB_eq]
      · have hne : (⟨j.val, hlen.symm ▸ j.isLt⟩ : Fin A.length) ≠ i := fun heq => hj (congrArg Fin.val heq)
        rw [hOther _ hne]
    have hlen_n_A : (A[i.val]'i.isLt).length = n := by simp [hAi, n]
    have hlen_n_B : (B[i.val]'(hlen ▸ i.isLt)).length = n := by simp [hBi, n]
    let Φ : Fin B.length → ℝ → ℝ := fun j s =>
      if j.val = i.val then shiftParam n s else s
    let Φ_inv : Fin A.length → ℝ → ℝ := fun j t =>
      if j.val = i.val then unshiftParam n t else t
    have hΦ_mem : ∀ (j : Fin B.length) {s : ℝ},
        s ∈ Set.Ico (0 : ℝ) ((B[j.val]'j.isLt).length : ℝ) →
        Φ j s ∈ Set.Ico (0 : ℝ) ((A[j.val]'(hlen.symm ▸ j.isLt)).length : ℝ) := by
      intro j s hs
      dsimp only [Φ]
      split_ifs with hj
      · have hs' : s ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
          have hB_eq : (B[j.val]'j.isLt).length = n := by simpa [hj] using hlen_n_B
          simpa [hB_eq] using hs
        have hA_eq : (A[j.val]'(hlen.symm ▸ j.isLt)).length = n := by simpa [hj] using hlen_n_A
        simpa [hA_eq] using shiftParam_mem hn1 hs'
      · simpa [hlen_comp j] using hs
    have hΦ_left : ∀ (j : Fin B.length) {s : ℝ},
        s ∈ Set.Ico (0 : ℝ) ((B[j.val]'j.isLt).length : ℝ) →
        Φ_inv ⟨j.val, hlen.symm ▸ j.isLt⟩ (Φ j s) = s := by
      intro j s hs
      dsimp only [Φ, Φ_inv]
      split_ifs with hj
      · have hs' : s ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
          have hB_eq : (B[j.val]'j.isLt).length = n := by simpa [hj] using hlen_n_B
          simpa [hB_eq] using hs
        exact unshift_shift hn1 hs'
      · rfl
    have hΦ_curve : ∀ (j : Fin B.length) {s : ℝ},
        s ∈ Set.Ico (0 : ℝ) ((B[j.val]'j.isLt).length : ℝ) →
        plCurve (B[j.val]'j.isLt) s =
          plCurve (A[j.val]'(hlen.symm ▸ j.isLt)) (Φ j s) := by
      intro j s hs
      dsimp only [Φ]
      split_ifs with hj
      · have hA_eq : A[j.val]'(hlen.symm ▸ j.isLt) = v :: vs := by simpa [hj] using hAi
        have hB_eq : B[j.val]'j.isLt = vs ++ [v] := by simpa [hj] using hBi
        have hs' : s ∈ Set.Ico (0 : ℝ) ((vs.length + 1 : ℕ) : ℝ) := by simpa [hB_eq, n] using hs
        rw [hB_eq, hA_eq]
        exact plCurve_cyclicShift_Ico v vs s hs'
      · have hne : (⟨j.val, hlen.symm ▸ j.isLt⟩ : Fin A.length) ≠ i := fun heq => hj (congrArg Fin.val heq)
        rw [hOther _ hne]
    have hΦ_img : ∀ (j : Fin B.length),
        plPolyImage (B[j.val]'j.isLt) = plPolyImage (A[j.val]'(hlen.symm ▸ j.isLt)) := by
      intro j
      by_cases hj : j.val = i.val
      · have hA_eq : A[j.val]'(hlen.symm ▸ j.isLt) = v :: vs := by simpa [hj] using hAi
        have hB_eq : B[j.val]'j.isLt = vs ++ [v] := by simpa [hj] using hBi
        rw [hB_eq, hA_eq]
        exact plPolyImage_cyclicShift v vs
      · have hne : (⟨j.val, hlen.symm ▸ j.isLt⟩ : Fin A.length) ≠ i := fun heq => hj (congrArg Fin.val heq)
        rw [hOther _ hne]
    let κ : ∀ (j : Fin B.length), Fin (B[j.val]'j.isLt).length →
        Fin (A[j.val]'(hlen.symm ▸ j.isLt)).length := fun j k =>
      if hj : j.val = i.val then
        ⟨(k.val + 1) % (A[j.val]'(hlen.symm ▸ j.isLt)).length,
          Nat.mod_lt _ (by rw [← hlen_comp j]; exact Nat.zero_lt_of_lt k.isLt)⟩
      else
        ⟨k.val, hlen_comp j ▸ k.isLt⟩
    have hκ_vert : ∀ (j : Fin B.length) (k : Fin (B[j.val]'j.isLt).length),
        (B[j.val]'j.isLt)[k.val]'k.isLt =
          (A[j.val]'(hlen.symm ▸ j.isLt))[(κ j k).val]'(κ j k).isLt := by
      intro j k
      rw [getElem_eq_getD_zero, getElem_eq_getD_zero]
      let kv : ℕ := k.val
      dsimp only [κ]
      split_ifs with hj
      · change (B[j.val]'j.isLt).getD kv 0 =
          (A[j.val]'(hlen.symm ▸ j.isLt)).getD ((kv + 1) % (A[j.val]'(hlen.symm ▸ j.isLt)).length) 0
        have hA_eq : A[j.val]'(hlen.symm ▸ j.isLt) = v :: vs := by simpa [hj] using hAi
        have hB_eq : B[j.val]'j.isLt = vs ++ [v] := by simpa [hj] using hBi
        have hk_lt_n : kv < n := by simpa [kv, hB_eq, n] using k.isLt
        have hmod : kv % n = kv := Nat.mod_eq_of_lt hk_lt_n
        rw [hB_eq, hA_eq]
        simpa only [List.length_cons, n, hmod] using getD_cyclicShift_mod v vs kv
      · change (B[j.val]'j.isLt).getD kv 0 = (A[j.val]'(hlen.symm ▸ j.isLt)).getD kv 0
        have hne : (⟨j.val, hlen.symm ▸ j.isLt⟩ : Fin A.length) ≠ i := fun heq => hj (congrArg Fin.val heq)
        rw [hOther _ hne]
    have hκ_next : ∀ (j : Fin B.length) (k : Fin (B[j.val]'j.isLt).length),
        (B[j.val]'j.isLt)[(k.val + 1) % (B[j.val]'j.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
          (A[j.val]'(hlen.symm ▸ j.isLt))[((κ j k).val + 1) % (A[j.val]'(hlen.symm ▸ j.isLt)).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt (κ j k).isLt)) := by
      intro j k
      rw [getElem_eq_getD_zero, getElem_eq_getD_zero]
      let kv : ℕ := k.val
      dsimp only [κ]
      split_ifs with hj
      · change (B[j.val]'j.isLt).getD ((kv + 1) % (B[j.val]'j.isLt).length) 0 =
          (A[j.val]'(hlen.symm ▸ j.isLt)).getD
            (((kv + 1) % (A[j.val]'(hlen.symm ▸ j.isLt)).length + 1) %
              (A[j.val]'(hlen.symm ▸ j.isLt)).length) 0
        have hA_eq : A[j.val]'(hlen.symm ▸ j.isLt) = v :: vs := by simpa [hj] using hAi
        have hB_eq : B[j.val]'j.isLt = vs ++ [v] := by simpa [hj] using hBi
        have hmod2 : ((kv + 1) % n + 1) % n = (kv + 1 + 1) % n := Nat.mod_add_mod (kv + 1) n 1
        rw [hB_eq, hA_eq]
        have hlen_app : (vs ++ [v]).length = n := by simp [n]
        have hlen_cons : (v :: vs).length = n := by simp [n]
        rw [hlen_app, hlen_cons, hmod2]
        exact getD_cyclicShift_mod v vs (kv + 1)
      · change (B[j.val]'j.isLt).getD ((kv + 1) % (B[j.val]'j.isLt).length) 0 =
          (A[j.val]'(hlen.symm ▸ j.isLt)).getD ((kv + 1) % (A[j.val]'(hlen.symm ▸ j.isLt)).length) 0
        have hne : (⟨j.val, hlen.symm ▸ j.isLt⟩ : Fin A.length) ≠ i := fun heq => hj (congrArg Fin.val heq)
        rw [hOther _ hne]
    have hκ_param : ∀ (j : Fin B.length) (k : Fin (B[j.val]'j.isLt).length),
        ((κ j k).val : ℝ) = Φ j (k.val : ℝ) := by
      intro j k
      dsimp only [κ, Φ]
      split_ifs with hj
      · have hA_len : (A[j.val]'(hlen.symm ▸ j.isLt)).length = n := by simpa [hj] using hlen_n_A
        have hB_len : (B[j.val]'j.isLt).length = n := by simpa [hj] using hlen_n_B
        have hk_n : k.val < n := hB_len ▸ k.isLt
        simpa [hA_len] using (shiftParam_nat k.val hk_n).symm
      · rfl
    have hκ_Ioo : ∀ (j : Fin B.length) (k : Fin (B[j.val]'j.isLt).length) {s : ℝ},
        s ∈ Set.Ioo (k.val : ℝ) ((k.val : ℝ) + 1) →
        Φ j s ∈ Set.Ioo (((κ j k).val : ℝ)) (((κ j k).val : ℝ) + 1) := by
      intro j k s hs
      dsimp only [κ, Φ]
      split_ifs with hj
      · have hA_len : (A[j.val]'(hlen.symm ▸ j.isLt)).length = n := by simpa [hj] using hlen_n_A
        have hB_len : (B[j.val]'j.isLt).length = n := by simpa [hj] using hlen_n_B
        have hk_n : k.val < n := hB_len ▸ k.isLt
        simpa [hA_len] using shiftParam_Ioo k.val hk_n hs
      · exact hs
    rcases hRegA with ⟨⟨hLen1, hSimpleA, hDisjA⟩, hNonVertA, hVertAvoidA, hTransA⟩
    refine ⟨⟨hlen ▸ hLen1, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro P hP
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hP
      let j : Fin B.length := ⟨m, hm⟩
      have hSA := hSimpleA (A[m]'(hlen.symm ▸ hm)) (List.getElem_mem _)
      refine ⟨(hlen_comp j).symm ▸ hSA.1, ?_⟩
      intro s hs t ht heq
      rw [hΦ_curve j hs, hΦ_curve j ht] at heq
      have hΦ_eq := hSA.2 (Φ j s) (hΦ_mem j hs) (Φ j t) (hΦ_mem j ht) heq
      have hinv := congrArg (Φ_inv ⟨j.val, hlen.symm ▸ j.isLt⟩) hΦ_eq
      rwa [hΦ_left j hs, hΦ_left j ht] at hinv
    · intro j₁ j₂ hjne
      rw [hΦ_img j₁, hΦ_img j₂]
      exact hDisjA ⟨j₁.val, hlen.symm ▸ j₁.isLt⟩ ⟨j₂.val, hlen.symm ▸ j₂.isLt⟩
        (fun heq => by
          have hv := congrArg Fin.val heq
          exact hjne (Fin.ext hv))
    · intro P hP k
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hP
      let j : Fin B.length := ⟨m, hm⟩
      rw [hκ_vert j k, hκ_next j k]
      exact hNonVertA (A[m]'(hlen.symm ▸ hm)) (List.getElem_mem _) (κ j k)
    · intro a k b s hs hxy
      rw [hκ_vert a k, hΦ_curve b hs] at hxy
      obtain ⟨habA, hs_eq⟩ := hVertAvoidA
        ⟨a.val, hlen.symm ▸ a.isLt⟩ (κ a k)
        ⟨b.val, hlen.symm ▸ b.isLt⟩ (Φ b s) (hΦ_mem b hs) hxy
      have hab : a = b := by
        have hv := congrArg Fin.val habA
        exact Fin.ext hv
      subst hab
      rw [hκ_param a k] at hs_eq
      have hk_mem : (k.val : ℝ) ∈ Set.Ico (0 : ℝ) ((B[a.val]'a.isLt).length : ℝ) :=
        ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr k.isLt⟩
      have hinv := congrArg (Φ_inv ⟨a.val, hlen.symm ▸ a.isLt⟩) hs_eq.symm
      rw [hΦ_left a hs, hΦ_left a hk_mem] at hinv
      exact ⟨rfl, hinv.symm⟩
    · intro i₁ i₂ k₁ k₂ s₁ hs₁ s₂ hs₂ hne hxy
      have hs₁_Ico : s₁ ∈ Set.Ico (0 : ℝ) ((B[i₁.val]'i₁.isLt).length : ℝ) := by
        have hk₁_r : (k₁.val : ℝ) + 1 ≤ ((B[i₁.val]'i₁.isLt).length : ℝ) := by
          exact_mod_cast k₁.isLt
        exact ⟨le_trans (Nat.cast_nonneg _) hs₁.1.le, lt_of_lt_of_le hs₁.2 hk₁_r⟩
      have hs₂_Ico : s₂ ∈ Set.Ico (0 : ℝ) ((B[i₂.val]'i₂.isLt).length : ℝ) := by
        have hk₂_r : (k₂.val : ℝ) + 1 ≤ ((B[i₂.val]'i₂.isLt).length : ℝ) := by
          exact_mod_cast k₂.isLt
        exact ⟨le_trans (Nat.cast_nonneg _) hs₂.1.le, lt_of_lt_of_le hs₂.2 hk₂_r⟩
      have hne' : (i₁.val, Φ i₁ s₁) ≠ (i₂.val, Φ i₂ s₂) := by
        intro heq
        apply hne
        have hi_eq : i₁ = i₂ := Fin.ext (Prod.mk.inj heq).1
        subst hi_eq
        have hinv := congrArg (Φ_inv ⟨i₁.val, hlen.symm ▸ i₁.isLt⟩) (Prod.mk.inj heq).2
        rw [hΦ_left i₁ hs₁_Ico, hΦ_left i₁ hs₂_Ico] at hinv
        exact Prod.ext rfl hinv
      rw [hΦ_curve i₁ hs₁_Ico, hΦ_curve i₂ hs₂_Ico] at hxy
      obtain ⟨hdet, h3⟩ := hTransA
        ⟨i₁.val, hlen.symm ▸ i₁.isLt⟩ ⟨i₂.val, hlen.symm ▸ i₂.isLt⟩
        (κ i₁ k₁) (κ i₂ k₂)
        (Φ i₁ s₁) (hκ_Ioo i₁ k₁ hs₁)
        (Φ i₂ s₂) (hκ_Ioo i₂ k₂ hs₂)
        hne' hxy
      refine ⟨?_, ?_⟩
      · simpa only [hκ_vert i₁ k₁, hκ_next i₁ k₁, hκ_vert i₂ k₂, hκ_next i₂ k₂] using hdet
      · intro i₃ s₃ hs₃ hxy₃
        rw [hΦ_curve i₃ hs₃, hΦ_curve i₁ hs₁_Ico] at hxy₃
        rcases h3 ⟨i₃.val, hlen.symm ▸ i₃.isLt⟩ (Φ i₃ s₃) (hΦ_mem i₃ hs₃) hxy₃ with
          ⟨hi_eq, hs_eq⟩ | ⟨hi_eq, hs_eq⟩
        · left
          have hi₃₁ : i₃ = i₁ := by
            have hv := congrArg Fin.val hi_eq
            exact Fin.ext hv
          subst hi₃₁
          have hinv := congrArg (Φ_inv ⟨i₃.val, hlen.symm ▸ i₃.isLt⟩) hs_eq
          rw [hΦ_left i₃ hs₃, hΦ_left i₃ hs₁_Ico] at hinv
          exact ⟨rfl, hinv⟩
        · right
          have hi₃₂ : i₃ = i₂ := by
            have hv := congrArg Fin.val hi_eq
            exact Fin.ext hv
          subst hi₃₂
          have hinv := congrArg (Φ_inv ⟨i₃.val, hlen.symm ▸ i₃.isLt⟩) hs_eq
          rw [hΦ_left i₃ hs₃, hΦ_left i₃ hs₂_Ico] at hinv
          exact ⟨rfl, hinv⟩

  have single_cyclicShift_set : ∀ (L : List (List R3)) (c : Fin L.length) (v : R3) (vs : List R3),
      IsRegularPolygonalLink L →
      L[c.val]'c.isLt = v :: vs →
      IsRegularPolygonalLink (L.set c.val (vs ++ [v])) ∧
      SymAtomicRegularStep L (L.set c.val (vs ++ [v])) := by
    intro L c v vs hReg hLc
    let L' := L.set c.val (vs ++ [v])
    have hlen : L.length = L'.length := List.length_set.symm
    have hOther : ∀ j : Fin L.length, j ≠ c →
        L[j.val]'j.isLt = L'[j.val]'(hlen ▸ j.isLt) := by
      intro j hj
      have hne : c.val ≠ j.val := fun heq => hj (Fin.ext heq.symm)
      simp [L', List.getElem_set_ne hne]
    have hShift : CyclicShiftStep (L[c.val]'c.isLt) (L'[c.val]'(hlen ▸ c.isLt)) :=
      ⟨v, vs, hLc, by simp [L']⟩
    have hReg' : IsRegularPolygonalLink L' :=
      isRegularPolygonalLink_of_cyclicShift hReg hlen c hOther hShift
    exact ⟨hReg', Or.inl (AtomicRegularStep.cyclicShift hReg hReg' hlen c hOther hShift)⟩

  have plPolyImage_append_comm : ∀ (U V : List R3),
      plPolyImage (V ++ U) = plPolyImage (U ++ V) := by
    intro U
    induction U with
    | nil =>
        intro V
        simp
    | cons v us ih =>
        intro V
        have h1 : V ++ (v :: us) = (V ++ [v]) ++ us := by simp [List.append_assoc]
        have h2 : us ++ (V ++ [v]) = (us ++ V) ++ [v] := by simp [List.append_assoc]
        have h3 : v :: (us ++ V) = (v :: us) ++ V := rfl
        rw [h1, ih (V ++ [v]), h2, plPolyImage_cyclicShift v (us ++ V), h3]

  have plPolyImage_rotPoly : ∀ (P : List R3) (k : ℕ),
      plPolyImage (rotPoly P k) = plPolyImage P := by
    intro P k
    unfold rotPoly
    rw [plPolyImage_append_comm (P.take k) (P.drop k), List.take_append_drop]

  have block_swap_regular_and_steps :
      ∀ (U : List R3) (L : List (List R3)) (c : Fin L.length) (V : List R3),
        IsRegularPolygonalLink L →
        L[c.val]'c.isLt = U ++ V →
        IsRegularPolygonalLink (L.set c.val (V ++ U)) ∧
        Relation.ReflTransGen SymAtomicRegularStep L (L.set c.val (V ++ U)) := by
    intro U
    induction U with
    | nil =>
        intro L c V hReg hLc
        have hset : L.set c.val (V ++ []) = L := by
          rw [List.append_nil, show V = L[c.val]'c.isLt by simpa using hLc.symm]
          exact List.set_getElem_self c.isLt
        rw [hset]
        exact ⟨hReg, Relation.ReflTransGen.refl⟩
    | cons v us ih =>
        intro L c V hReg hLc
        have hLc' : L[c.val]'c.isLt = v :: (us ++ V) := by
          simpa [List.cons_append] using hLc
        obtain ⟨hReg₁, hStep₁⟩ := single_cyclicShift_set L c v (us ++ V) hReg hLc'
        let L₁ := L.set c.val ((us ++ V) ++ [v])
        let c₁ : Fin L₁.length := ⟨c.val, by simp [L₁, c.isLt]⟩
        have hL₁c : L₁[c₁.val]'c₁.isLt = us ++ (V ++ [v]) := by
          simp [L₁, c₁, List.append_assoc]
        obtain ⟨hReg₂, hCh₂⟩ := ih L₁ c₁ (V ++ [v]) hReg₁ hL₁c
        have hset₂ : L₁.set c₁.val ((V ++ [v]) ++ us) = L.set c.val (V ++ (v :: us)) := by
          dsimp only [L₁, c₁]
          rw [List.set_set]
          simp [List.append_assoc]
        rw [hset₂] at hReg₂ hCh₂
        exact ⟨hReg₂, Relation.ReflTransGen.head hStep₁ hCh₂⟩

  have single_rotPoly_step : ∀ (L : List (List R3)) (c : Fin L.length) (k : ℕ),
      IsRegularPolygonalLink L →
      IsRegularPolygonalLink (L.set c.val (rotPoly (L[c.val]'c.isLt) k)) ∧
      Relation.ReflTransGen SymAtomicRegularStep L (L.set c.val (rotPoly (L[c.val]'c.isLt) k)) := by
    intro L c k hReg
    let P := L[c.val]'c.isLt
    have hP : L[c.val]'c.isLt = P.take k ++ P.drop k := (List.take_append_drop k P).symm
    exact block_swap_regular_and_steps (P.take k) L c (P.drop k) hReg hP

  intro polys rot hReg
  let partialRot : ℕ → List (List R3) := fun m =>
    List.ofFn (fun c : Fin polys.length =>
      if c.val < m then rotPoly (polys[c.val]'c.isLt) (rot c) else polys[c.val]'c.isLt)

  have partialRot_step : ∀ m : ℕ, m ≤ polys.length →
      IsRegularPolygonalLink (partialRot m) ∧
      Relation.ReflTransGen SymAtomicRegularStep polys (partialRot m) := by
    intro m
    induction m with
    | zero =>
        intro _
        have h0 : partialRot 0 = polys := by
          apply List.ext_getElem (by simp [partialRot])
          intro j hj₁ hj₂
          simp [partialRot]
        rw [h0]
        exact ⟨hReg, Relation.ReflTransGen.refl⟩
    | succ m ih =>
        intro hm1
        have hm_lt : m < polys.length := Nat.lt_of_succ_le hm1
        have hm_le : m ≤ polys.length := Nat.le_of_lt hm_lt
        obtain ⟨hReg_m, hCh_m⟩ := ih hm_le
        let cm : Fin (partialRot m).length := ⟨m, by simp [partialRot, hm_lt]⟩
        let cm0 : Fin polys.length := ⟨m, hm_lt⟩
        obtain ⟨hReg_next, hCh_next⟩ :=
          single_rotPoly_step (partialRot m) cm (rot cm0) hReg_m
        have h_eq : (partialRot m).set cm.val (rotPoly ((partialRot m)[cm.val]'cm.isLt) (rot cm0)) =
            partialRot (m + 1) := by
          apply List.ext_getElem (by simp [partialRot])
          intro j hj₁ hj₂
          by_cases hjm : j = m
          · subst hjm
            simp [partialRot, cm, cm0]
          · have hmj : cm.val ≠ j := Ne.symm hjm
            rw [List.getElem_set_ne hmj]
            simp only [partialRot, List.getElem_ofFn]
            have hiff : (j < m + 1) ↔ (j < m) := by omega
            simp [hiff]
        rw [h_eq] at hReg_next hCh_next
        exact ⟨hReg_next, Relation.ReflTransGen.trans hCh_m hCh_next⟩

  have h_end : partialRot polys.length = rotLink polys rot := by
    apply List.ext_getElem (by simp [partialRot, rotLink])
    intro j hj₁ hj₂
    have hj : j < polys.length := by simpa [rotLink] using hj₂
    simp [partialRot, rotLink, hj]

  obtain ⟨hReg_end, hCh_end⟩ := partialRot_step polys.length le_rfl
  rw [h_end] at hReg_end hCh_end
  refine ⟨hReg_end, ?_, hCh_end⟩
  intro c
  have hget : (rotLink polys rot)[c.val]'(by simp [rotLink]) =
      rotPoly (polys[c.val]'c.isLt) (rot c) := by
    simp [rotLink]
  rw [hget]
  exact plPolyImage_rotPoly (polys[c.val]'c.isLt) (rot c)


theorem collinear_midpoints_unblocked_edge : ∀ (L₁ L₂ : List (List R3)) (hlen : L₁.length = L₂.length) (i : Fin L₁.length),
      IsRegularPolygonalLink L₁ →
      IsRegularPolygonalLink L₂ →
      (∀ j : Fin L₁.length, j ≠ i → L₁[j.val]'j.isLt = L₂[j.val]'(hlen ▸ j.isLt)) →
      (∃ c₀ : Fin L₁.length, c₀ ≠ i ∧ AllMidpointsCollinear (L₁[c₀.val]'c₀.isLt)) →
      ∃ (c_star : Fin L₁.length)
        (rot₁ : Fin L₁.length → ℕ)
        (rot₂ : Fin L₂.length → ℕ)
        (W_prev U_s V_s : R3) (P_suf : List R3),
        c_star ≠ i ∧
        AllMidpointsCollinear (L₁[c_star.val]'c_star.isLt) ∧
        1 ≤ P_suf.length ∧
        rotPoly (L₁[c_star.val]'c_star.isLt) (rot₁ c_star) = [W_prev, U_s, V_s] ++ P_suf ∧
        rot₂ ⟨c_star.val, hlen ▸ c_star.isLt⟩ = rot₁ c_star ∧
        (∀ c : Fin L₁.length, c ≠ c_star →
          rot₁ c ≤ (L₁[c.val]'c.isLt).length ∧
          polyEdgeMid2D (rotPoly (L₁[c.val]'c.isLt) (rot₁ c)) 0 ∉
            segment ℝ (projXY U_s) (projXY V_s)) ∧
        (∀ c : Fin L₂.length, c.val ≠ c_star.val →
          rot₂ c ≤ (L₂[c.val]'c.isLt).length ∧
          polyEdgeMid2D (rotPoly (L₂[c.val]'c.isLt) (rot₂ c)) 0 ∉
            segment ℝ (projXY U_s) (projXY V_s)) :=
by
  have getD_zero_eq : ∀ (P : List R3) (k : ℕ) (hk : k < P.length),
      P.getD k 0 = P[k]'hk := by
    intro P k hk
    simp [List.getD, List.getElem?_eq_getElem hk]

  have getD_nil_eq : ∀ (L : List (List R3)) (c : ℕ) (hc : c < L.length),
      L.getD c [] = L[c]'hc := by
    intro L c hc
    simp [List.getD, List.getElem?_eq_getElem hc]

  have rotPoly_length : ∀ (P : List R3) (k : ℕ), k ≤ P.length →
      (rotPoly P k).length = P.length := by
    intro P k hk
    unfold rotPoly
    simp only [List.length_append, List.length_drop, List.length_take]
    omega

  have rotPoly_getElem_mod : ∀ (P : List R3) (k j : ℕ)
      (hk : k < P.length) (hj : j < P.length),
      (rotPoly P k)[j]'(by rw [rotPoly_length P k (le_of_lt hk)]; exact hj) =
        P[(k + j) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk)) := by
    intro P k j hk hj
    unfold rotPoly
    by_cases hlt : j < (P.drop k).length
    · rw [List.getElem_append_left hlt, List.getElem_drop]
      have hkj : k + j < P.length := by
        simp only [List.length_drop] at hlt
        omega
      congr 1
      exact (Nat.mod_eq_of_lt hkj).symm
    · have hle : (P.drop k).length ≤ j := Nat.le_of_not_lt hlt
      rw [List.getElem_append_right hle, List.getElem_take]
      have hd : (P.drop k).length = P.length - k := List.length_drop
      have hmod : (k + j) % P.length = j - (P.drop k).length := by
        rw [hd]
        have heq : k + j = (j - (P.length - k)) + P.length := by omega
        have hlt2 : j - (P.length - k) < P.length := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
      congr 1
      exact hmod.symm

  have rotPoly_mid2d : ∀ (P : List R3) (r : ℕ), 3 ≤ P.length → r < P.length →
      r ≤ P.length ∧ polyEdgeMid2D (rotPoly P r) 0 = polyEdgeMid2D P r := by
    intro P r h3 hr
    refine ⟨le_of_lt hr, ?_⟩
    set Q := rotPoly P r
    have hQlen : Q.length = P.length := rotPoly_length P r (le_of_lt hr)
    have hQ0 : 0 < Q.length := by omega
    have hQ1 : 1 < Q.length := by omega
    have hmodQ : (0 + 1) % Q.length = 1 := Nat.mod_eq_of_lt hQ1
    have hP0 : 0 < P.length := by omega
    have hP1 : 1 < P.length := by omega
    have hPr1 : (r + 1) % P.length < P.length := Nat.mod_lt _ hP0
    have hg0 : Q.getD 0 0 = P.getD r 0 := by
      rw [getD_zero_eq Q 0 hQ0, getD_zero_eq P r hr]
      have h := rotPoly_getElem_mod P r 0 hr hP0
      have hr0 : (r + 0) % P.length = r := by
        rw [Nat.add_zero]
        exact Nat.mod_eq_of_lt hr
      exact h.trans (by congr 1)
    have hg1 : Q.getD ((0 + 1) % Q.length) 0 = P.getD ((r + 1) % P.length) 0 := by
      rw [hmodQ, getD_zero_eq Q 1 hQ1, getD_zero_eq P ((r + 1) % P.length) hPr1]
      exact rotPoly_getElem_mod P r 1 hr hP1
    unfold polyEdgeMid2D
    dsimp only
    rw [hg0, hg1]

  have cstar_unpack : ∀ (P : List R3) (r_star : ℕ), 4 ≤ P.length → r_star < P.length →
      ∃ (W_prev U_s V_s : R3) (P_suf : List R3),
        1 ≤ P_suf.length ∧
        rotPoly P ((r_star + P.length - 1) % P.length) = [W_prev, U_s, V_s] ++ P_suf ∧
        U_s = P.getD r_star 0 ∧
        V_s = P.getD ((r_star + 1) % P.length) 0 := by
    intro P r_star h4 hr
    set n := P.length
    have hn_pos : 0 < n := by omega
    set s_star := (r_star + n - 1) % n
    have hs : s_star < n := Nat.mod_lt _ hn_pos
    have hQlen : (rotPoly P s_star).length = n := rotPoly_length P s_star (le_of_lt hs)
    rcases hQ : rotPoly P s_star with _ | ⟨W_prev, _ | ⟨U_s, _ | ⟨V_s, P_suf⟩⟩⟩
    · rw [hQ] at hQlen; simp at hQlen; omega
    · rw [hQ] at hQlen; simp at hQlen; omega
    · rw [hQ] at hQlen; simp at hQlen; omega
    · have hPsuf : 1 ≤ P_suf.length := by
        rw [hQ] at hQlen
        simp at hQlen
        omega
      have h1_lt : 1 < n := by omega
      have h2_lt : 2 < n := by omega
      have hU_eq : U_s = (rotPoly P s_star)[1]'(by rw [hQlen]; exact h1_lt) := by
        simp [hQ]
      have hV_eq : V_s = (rotPoly P s_star)[2]'(by rw [hQlen]; exact h2_lt) := by
        simp [hQ]
      have hm1 : (s_star + 1) % n = r_star := by
        dsimp only [s_star]
        rw [Nat.mod_add_mod]
        have heq : r_star + n - 1 + 1 = r_star + n := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
      have hm2 : (s_star + 2) % n = (r_star + 1) % n := by
        dsimp only [s_star]
        rw [Nat.mod_add_mod]
        have heq : r_star + n - 1 + 2 = (r_star + 1) + n := by omega
        rw [heq, Nat.add_mod_right]
      have hU_getD : U_s = P.getD r_star 0 := by
        rw [hU_eq, rotPoly_getElem_mod P s_star 1 hs h1_lt, getD_zero_eq P r_star hr]
        congr 1
      have hV_getD : V_s = P.getD ((r_star + 1) % n) 0 := by
        have hr1 : (r_star + 1) % n < n := Nat.mod_lt _ hn_pos
        rw [hV_eq, rotPoly_getElem_mod P s_star 2 hs h2_lt, getD_zero_eq P ((r_star + 1) % n) hr1]
        congr 1
      exact ⟨W_prev, U_s, V_s, P_suf, hPsuf, rfl, hU_getD, hV_getD⟩

  have not_collinear_off_seg : ∀ (P : List R3) (u v : ℝ × ℝ),
      ¬ AllMidpointsCollinear P → u ≠ v →
      ∃ r < P.length, polyEdgeMid2D P r ∉ segment ℝ u v := by
    intro P u v hNotCol huv
    by_contra h_all
    apply hNotCol
    refine ⟨u, v, huv, ?_⟩
    intro k hk
    have hmem : polyEdgeMid2D P k ∈ segment ℝ u v := by
      by_contra hk_nmem
      exact h_all ⟨k, hk, hk_nmem⟩
    rw [segment_eq_image] at hmem
    rcases hmem with ⟨α, _, hα⟩
    dsimp only at hα
    change det2D (v - u) (polyEdgeMid2D P k - u) = 0
    rw [← hα]
    unfold det2D
    dsimp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

  have projXY_plCurve_seg : ∀ (P : List R3) (hP_ne : P.length ≠ 0)
      (k : ℕ) (hk : k < P.length) (α : ℝ),
      α ∈ Set.Ico (0 : ℝ) 1 →
      (k : ℝ) + α ∈ Set.Ico (0 : ℝ) (P.length : ℝ) ∧
      projXY (plCurve P ((k : ℝ) + α)) =
        (1 - α) • projXY (P[k]'hk) +
        α • projXY (P[(k + 1) % P.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hP_ne))) := by
    intro P hP_ne k hk α ⟨hα0, hα1⟩
    have hk_le : (k : ℝ) + 1 ≤ (P.length : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hk)
    have ht_mem : (k : ℝ) + α ∈ Set.Ico (0 : ℝ) (P.length : ℝ) :=
      ⟨by positivity, by linarith⟩
    refine ⟨ht_mem, ?_⟩
    have hn_pos : (0 : ℝ) < (P.length : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hP_ne)
    have hfl_div : Int.floor (((k : ℝ) + α) / (P.length : ℝ)) = 0 := by
      rw [Int.floor_eq_zero_iff]
      exact ⟨div_nonneg ht_mem.1 hn_pos.le, (div_lt_one hn_pos).mpr ht_mem.2⟩
    unfold plCurve
    simp only [hP_ne, ↓reduceDIte]
    have hs_eq : ((k : ℝ) + α) - (P.length : ℝ) * (Int.floor (((k : ℝ) + α) / (P.length : ℝ)) : ℝ) =
        (k : ℝ) + α := by
      rw [hfl_div]
      simp
    have hfl_s : Int.floor ((k : ℝ) + α) = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hnat : (Int.floor (((k : ℝ) + α) - (P.length : ℝ) *
        (Int.floor (((k : ℝ) + α) / (P.length : ℝ)) : ℝ))).toNat = k := by
      rw [hs_eq, hfl_s]
      exact Int.toNat_natCast k
    simp only [hnat]
    have hsub : ((k : ℝ) + α) - (P.length : ℝ) *
        (Int.floor (((k : ℝ) + α) / (P.length : ℝ)) : ℝ) - (k : ℝ) = α := by
      rw [hs_eq]
      ring
    have hmod0 : k % P.length = k := Nat.mod_eq_of_lt hk
    have hv0 : P[k % P.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hP_ne)) = P[k]'hk := by
      congr 1
    rw [hsub, hv0]
    ext <;> simp [projXY]

  have reg_mid01_and_four_le : ∀ (L : List (List R3)), IsRegularPolygonalLink L →
      ∀ (c : Fin L.length),
        let P := L[c.val]'c.isLt
        3 ≤ P.length ∧
        polyEdgeMid2D P 0 ≠ polyEdgeMid2D P 1 ∧
        (AllMidpointsCollinear P → 4 ≤ P.length) := by
    intro L hReg c
    dsimp only
    set P := L[c.val]'c.isLt
    have h3 : 3 ≤ P.length := (hReg.1.2.1 P (List.getElem_mem c.isLt)).1
    have hP_ne : P.length ≠ 0 := by omega
    have hP_pos : 0 < P.length := by omega

    have vert_mem_edge_seg_iff : ∀ (k₁ : ℕ) (hk₁ : k₁ < P.length) (k₂ : ℕ) (hk₂ : k₂ < P.length),
        projXY (P[k₁]'hk₁) ∈
          segment ℝ (projXY (P[k₂]'hk₂))
            (projXY (P[(k₂ + 1) % P.length]'(Nat.mod_lt _ hP_pos))) →
        k₁ = k₂ ∨ k₁ = (k₂ + 1) % P.length := by
      intro k₁ hk₁ k₂ hk₂ hmem
      rw [segment_eq_image] at hmem
      rcases hmem with ⟨α, ⟨hα0, hα1⟩, hα_eq⟩
      dsimp only at hα_eq
      rcases lt_or_eq_of_le hα1 with hα_lt | rfl
      · left
        obtain ⟨hs_mem, hxy_seg⟩ := projXY_plCurve_seg P hP_ne k₂ hk₂ α ⟨hα0, hα_lt⟩
        have hxy : projXY (P[k₁]'hk₁) = projXY (plCurve P ((k₂ : ℝ) + α)) :=
          hα_eq.symm.trans hxy_seg.symm
        have hs_eq := (hReg.2.2.1 c ⟨k₁, hk₁⟩ c ((k₂ : ℝ) + α) hs_mem hxy).2
        dsimp only at hs_eq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
          linarith
        · have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt)
          linarith
      · right
        set m := (k₂ + 1) % P.length
        have hm : m < P.length := Nat.mod_lt _ hP_pos
        obtain ⟨hs_mem, hxy_seg⟩ := projXY_plCurve_seg P hP_ne m hm 0 ⟨le_rfl, zero_lt_one⟩
        simp only [add_zero, sub_zero, sub_self, one_smul, zero_smul, zero_add] at hs_mem hxy_seg hα_eq
        have hxy : projXY (P[k₁]'hk₁) = projXY (plCurve P (m : ℝ)) :=
          hα_eq.symm.trans hxy_seg.symm
        have hs_eq := (hReg.2.2.1 c ⟨k₁, hk₁⟩ c (m : ℝ) hs_mem hxy).2
        dsimp only at hs_eq
        exact (Nat.cast_inj.mp hs_eq).symm

    refine ⟨h3, ?_, ?_⟩
    · intro hm_eq
      have h0 : 0 < P.length := by omega
      have h1 : 1 < P.length := by omega
      have h2 : 2 < P.length := by omega
      have hm01 : (0 + 1) % P.length = 1 := Nat.mod_eq_of_lt h1
      have hm12 : (1 + 1) % P.length = 2 := Nat.mod_eq_of_lt h2
      unfold polyEdgeMid2D at hm_eq
      dsimp only at hm_eq
      rw [hm01, hm12, getD_zero_eq P 0 h0, getD_zero_eq P 1 h1, getD_zero_eq P 2 h2] at hm_eq
      have hq_eq : projXY (P[2]'h2) = projXY (P[0]'h0) := by
        rw [Prod.ext_iff] at hm_eq ⊢
        exact ⟨by linarith [hm_eq.1], by linarith [hm_eq.2]⟩
      have hseg : projXY (P[2]'h2) ∈
          segment ℝ (projXY (P[0]'h0)) (projXY (P[(0 + 1) % P.length]'(Nat.mod_lt _ hP_pos))) := by
        rw [hq_eq]
        exact left_mem_segment ℝ _ _
      rcases vert_mem_edge_seg_iff 2 h2 0 h0 hseg with h_bad | h_bad
      · omega
      · rw [hm01] at h_bad; omega
    · intro hCol
      by_contra h_not4
      have hn3 : P.length = 3 := by omega
      have h0 : 0 < P.length := by omega
      have h1 : 1 < P.length := by omega
      have h2 : 2 < P.length := by omega
      have hm0 : (0 + 1) % P.length = 1 := Nat.mod_eq_of_lt h1
      have hm1 : (1 + 1) % P.length = 2 := Nat.mod_eq_of_lt h2
      have hm2 : (2 + 1) % P.length = 0 := by rw [hn3]
      set q₀ := projXY (P[0]'h0)
      set q₁ := projXY (P[1]'h1)
      set q₂ := projXY (P[2]'h2)
      rcases hCol with ⟨u, v, huv, hcol⟩
      set d := v - u
      have hd_ne : d.1 ≠ 0 ∨ d.2 ≠ 0 := by
        by_cases hd1 : d.1 = 0
        · right
          intro hd2
          apply huv
          ext
          · dsimp [d] at hd1; linarith
          · dsimp [d] at hd2; linarith
        · exact Or.inl hd1
      have e₀ := hcol 0 h0
      have e₁ := hcol 1 h1
      have e₂ := hcol 2 h2
      dsimp only at e₀ e₁ e₂
      rw [hm0, getD_zero_eq P 0 h0, getD_zero_eq P 1 h1] at e₀
      rw [hm1, getD_zero_eq P 1 h1, getD_zero_eq P 2 h2] at e₁
      rw [hm2, getD_zero_eq P 2 h2, getD_zero_eq P 0 h0] at e₂
      change det2D d (((q₀.1 + q₁.1) / 2, (q₀.2 + q₁.2) / 2) - u) = 0 at e₀
      change det2D d (((q₁.1 + q₂.1) / 2, (q₁.2 + q₂.2) / 2) - u) = 0 at e₁
      change det2D d (((q₂.1 + q₀.1) / 2, (q₂.2 + q₀.2) / 2) - u) = 0 at e₂
      have hid1 : d.1 * det2D (q₁ - q₀) (q₂ - q₀) = 0 := by
        calc d.1 * det2D (q₁ - q₀) (q₂ - q₀)
            = 2 * (q₁.1 - q₀.1) *
                (det2D d (((q₁.1 + q₂.1) / 2, (q₁.2 + q₂.2) / 2) - u) -
                 det2D d (((q₀.1 + q₁.1) / 2, (q₀.2 + q₁.2) / 2) - u)) -
              2 * (q₂.1 - q₀.1) *
                (det2D d (((q₁.1 + q₂.1) / 2, (q₁.2 + q₂.2) / 2) - u) -
                 det2D d (((q₂.1 + q₀.1) / 2, (q₂.2 + q₀.2) / 2) - u)) := by
              unfold det2D
              dsimp only [Prod.fst_sub, Prod.snd_sub]
              ring
          _ = 0 := by rw [e₀, e₁, e₂]; ring
      have hid2 : d.2 * det2D (q₁ - q₀) (q₂ - q₀) = 0 := by
        calc d.2 * det2D (q₁ - q₀) (q₂ - q₀)
            = 2 * (q₁.2 - q₀.2) *
                (det2D d (((q₁.1 + q₂.1) / 2, (q₁.2 + q₂.2) / 2) - u) -
                 det2D d (((q₀.1 + q₁.1) / 2, (q₀.2 + q₁.2) / 2) - u)) -
              2 * (q₂.2 - q₀.2) *
                (det2D d (((q₁.1 + q₂.1) / 2, (q₁.2 + q₂.2) / 2) - u) -
                 det2D d (((q₂.1 + q₀.1) / 2, (q₂.2 + q₀.2) / 2) - u)) := by
              unfold det2D
              dsimp only [Prod.fst_sub, Prod.snd_sub]
              ring
          _ = 0 := by rw [e₀, e₁, e₂]; ring
      have hdet_q : det2D (q₁ - q₀) (q₂ - q₀) = 0 := by
        rcases hd_ne with hd1 | hd2
        · exact (mul_eq_zero.mp hid1).resolve_left hd1
        · exact (mul_eq_zero.mp hid2).resolve_left hd2
      have hq10_ne : q₁ ≠ q₀ := by
        have hnv := hReg.2.1 P (List.getElem_mem c.isLt) ⟨0, h0⟩
        have hidx : P[(0 + 1) % P.length]'(Nat.mod_lt _ hP_pos) = P[1]'h1 := by
          congr 1
        simpa [q₁, q₀, hidx] using hnv
      set t : ℝ :=
        if q₁.1 - q₀.1 ≠ 0 then (q₂.1 - q₀.1) / (q₁.1 - q₀.1)
        else (q₂.2 - q₀.2) / (q₁.2 - q₀.2)
      have hq₂ : q₂ = (1 - t) • q₀ + t • q₁ := by
        unfold det2D at hdet_q
        dsimp only [Prod.fst_sub, Prod.snd_sub] at hdet_q
        by_cases hx : q₁.1 - q₀.1 ≠ 0
        · have ht_def : t = (q₂.1 - q₀.1) / (q₁.1 - q₀.1) := by simp [t, hx]
          ext
          · dsimp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
            rw [ht_def]
            calc q₂.1 = q₀.1 + (q₂.1 - q₀.1) / (q₁.1 - q₀.1) * (q₁.1 - q₀.1) := by
                  rw [div_mul_cancel₀ _ hx]; ring
              _ = (1 - (q₂.1 - q₀.1) / (q₁.1 - q₀.1)) * q₀.1 +
                    (q₂.1 - q₀.1) / (q₁.1 - q₀.1) * q₁.1 := by ring
          · dsimp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            apply mul_right_cancel₀ hx
            rw [ht_def]
            calc q₂.2 * (q₁.1 - q₀.1)
                = q₀.2 * (q₁.1 - q₀.1) + (q₂.1 - q₀.1) * (q₁.2 - q₀.2) +
                    ((q₁.1 - q₀.1) * (q₂.2 - q₀.2) - (q₁.2 - q₀.2) * (q₂.1 - q₀.1)) := by ring
              _ = q₀.2 * (q₁.1 - q₀.1) +
                    ((q₂.1 - q₀.1) / (q₁.1 - q₀.1) * (q₁.1 - q₀.1)) * (q₁.2 - q₀.2) := by
                  rw [hdet_q, add_zero, div_mul_cancel₀ _ hx]
              _ = ((1 - (q₂.1 - q₀.1) / (q₁.1 - q₀.1)) * q₀.2 +
                    (q₂.1 - q₀.1) / (q₁.1 - q₀.1) * q₁.2) * (q₁.1 - q₀.1) := by ring
        · have hx0 : q₁.1 - q₀.1 = 0 := not_not.mp hx
          have hy : q₁.2 - q₀.2 ≠ 0 := by
            intro hy0
            apply hq10_ne
            ext <;> linarith
          have ht_def : t = (q₂.2 - q₀.2) / (q₁.2 - q₀.2) := by simp [t, hx]
          have hq20_x : q₂.1 - q₀.1 = 0 := by
            rw [hx0, zero_mul, zero_sub, neg_eq_zero] at hdet_q
            exact (mul_eq_zero.mp hdet_q).resolve_left hy
          ext
          · dsimp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
            have hq1x : q₁.1 = q₀.1 := by linarith
            have hq2x : q₂.1 = q₀.1 := by linarith
            rw [hq1x, hq2x]
            ring
          · dsimp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            rw [ht_def]
            calc q₂.2 = q₀.2 + (q₂.2 - q₀.2) / (q₁.2 - q₀.2) * (q₁.2 - q₀.2) := by
                  rw [div_mul_cancel₀ _ hy]; ring
              _ = (1 - (q₂.2 - q₀.2) / (q₁.2 - q₀.2)) * q₀.2 +
                    (q₂.2 - q₀.2) / (q₁.2 - q₀.2) * q₁.2 := by ring
      by_cases ht0 : t < 0
      · set γ : ℝ := 1 / (1 - t)
        have h1t_pos : 0 < 1 - t := by linarith
        have hγ0 : 0 ≤ γ := by dsimp [γ]; positivity
        have hγ1 : γ ≤ 1 := by
          dsimp [γ]
          exact (div_le_one h1t_pos).mpr (by linarith)
        have hseg : projXY (P[0]'h0) ∈
            segment ℝ (projXY (P[1]'h1)) (projXY (P[(1 + 1) % P.length]'(Nat.mod_lt _ hP_pos))) := by
          have hp2 : P[(1 + 1) % P.length]'(Nat.mod_lt _ hP_pos) = P[2]'h2 := by congr 1
          rw [hp2, segment_eq_image]
          refine ⟨γ, ⟨hγ0, hγ1⟩, ?_⟩
          change (1 - γ) • q₁ + γ • q₂ = q₀
          rw [hq₂]
          ext <;>
          · dsimp only [γ, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            field_simp [h1t_pos.ne']
            ring
        rcases vert_mem_edge_seg_iff 0 h0 1 h1 hseg with h_bad | h_bad
        · omega
        · rw [hm1] at h_bad; omega
      · by_cases ht1 : t ≤ 1
        · have ht_ge0 : 0 ≤ t := le_of_not_gt ht0
          have hseg : projXY (P[2]'h2) ∈
              segment ℝ (projXY (P[0]'h0)) (projXY (P[(0 + 1) % P.length]'(Nat.mod_lt _ hP_pos))) := by
            have hp1 : P[(0 + 1) % P.length]'(Nat.mod_lt _ hP_pos) = P[1]'h1 := by congr 1
            rw [hp1, segment_eq_image]
            exact ⟨t, ⟨ht_ge0, ht1⟩, hq₂.symm⟩
          rcases vert_mem_edge_seg_iff 2 h2 0 h0 hseg with h_bad | h_bad
          · omega
          · rw [hm0] at h_bad; omega
        · have ht_gt1 : 1 < t := lt_of_not_ge ht1
          have ht_pos : 0 < t := by linarith
          set β : ℝ := 1 - 1 / t
          have hβ0 : 0 ≤ β := by
            dsimp [β]
            have hle : 1 / t ≤ 1 := (div_le_one ht_pos).mpr (by linarith)
            linarith
          have hβ1 : β ≤ 1 := by
            dsimp [β]
            have hpos : 0 ≤ 1 / t := by positivity
            linarith
          have hseg : projXY (P[1]'h1) ∈
              segment ℝ (projXY (P[2]'h2)) (projXY (P[(2 + 1) % P.length]'(Nat.mod_lt _ hP_pos))) := by
            have hp0 : P[(2 + 1) % P.length]'(Nat.mod_lt _ hP_pos) = P[0]'h0 := by congr 1
            rw [hp0, segment_eq_image]
            refine ⟨β, ⟨hβ0, hβ1⟩, ?_⟩
            change (1 - β) • q₂ + β • q₀ = q₁
            rw [hq₂]
            ext <;>
            · dsimp only [β, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
              field_simp [ht_pos.ne']
              ring
          rcases vert_mem_edge_seg_iff 1 h1 2 h2 hseg with h_bad | h_bad
          · omega
          · rw [hm2] at h_bad; omega

  have unique_edge_of_pair : ∀ (L : List (List R3)), IsRegularPolygonalLink L →
      ∀ (p q : ℝ × ℝ), p ≠ q →
      ∀ (c₁ c₂ : Fin L.length) (r₁ r₂ : ℕ),
        r₁ < (L[c₁.val]'c₁.isLt).length →
        r₂ < (L[c₂.val]'c₂.isLt).length →
        p ∈ polyEdgeSeg2D L c₁.val r₁ →
        q ∈ polyEdgeSeg2D L c₁.val r₁ →
        p ∈ polyEdgeSeg2D L c₂.val r₂ →
        q ∈ polyEdgeSeg2D L c₂.val r₂ →
        c₁ = c₂ ∧ r₁ = r₂ := by
    intro L hReg p q hpq c₁ c₂ r₁ r₂ hr₁ hr₂ hp₁ hq₁ hp₂ hq₂
    set P₁ := L[c₁.val]'c₁.isLt
    set P₂ := L[c₂.val]'c₂.isLt
    have hP₁_ne : P₁.length ≠ 0 := by omega
    have hP₂_ne : P₂.length ≠ 0 := by omega
    have hP₁_pos : 0 < P₁.length := by omega
    have hP₂_pos : 0 < P₂.length := by omega
    have hr₁_next : (r₁ + 1) % P₁.length < P₁.length := Nat.mod_lt _ hP₁_pos
    have hr₂_next : (r₂ + 1) % P₂.length < P₂.length := Nat.mod_lt _ hP₂_pos
    set a₁ := projXY (P₁[r₁]'hr₁)
    set b₁ := projXY (P₁[(r₁ + 1) % P₁.length]'hr₁_next)
    set a₂ := projXY (P₂[r₂]'hr₂)
    set b₂ := projXY (P₂[(r₂ + 1) % P₂.length]'hr₂_next)
    have hseg₁ : polyEdgeSeg2D L c₁.val r₁ = segment ℝ a₁ b₁ := by
      unfold polyEdgeSeg2D
      dsimp only
      rw [getD_nil_eq L c₁.val c₁.isLt]
      change segment ℝ (projXY (P₁.getD r₁ 0)) (projXY (P₁.getD ((r₁ + 1) % P₁.length) 0)) = _
      rw [getD_zero_eq P₁ r₁ hr₁, getD_zero_eq P₁ ((r₁ + 1) % P₁.length) hr₁_next]
    have hseg₂ : polyEdgeSeg2D L c₂.val r₂ = segment ℝ a₂ b₂ := by
      unfold polyEdgeSeg2D
      dsimp only
      rw [getD_nil_eq L c₂.val c₂.isLt]
      change segment ℝ (projXY (P₂.getD r₂ 0)) (projXY (P₂.getD ((r₂ + 1) % P₂.length) 0)) = _
      rw [getD_zero_eq P₂ r₂ hr₂, getD_zero_eq P₂ ((r₂ + 1) % P₂.length) hr₂_next]
    rw [hseg₁, segment_eq_image] at hp₁ hq₁
    rw [hseg₂, segment_eq_image] at hp₂ hq₂
    rcases hp₁ with ⟨α₁, ⟨hα₁_0, hα₁_1⟩, hα₁_eq⟩
    rcases hq₁ with ⟨β₁, ⟨hβ₁_0, hβ₁_1⟩, hβ₁_eq⟩
    rcases hp₂ with ⟨α₂, ⟨hα₂_0, hα₂_1⟩, hα₂_eq⟩
    rcases hq₂ with ⟨β₂, ⟨hβ₂_0, hβ₂_1⟩, hβ₂_eq⟩
    dsimp only at hα₁_eq hβ₁_eq hα₂_eq hβ₂_eq
    have hαβ₁ : α₁ ≠ β₁ := by
      intro heq
      apply hpq
      rw [← hα₁_eq, ← hβ₁_eq, heq]
    have hαβ₂ : α₂ ≠ β₂ := by
      intro heq
      apply hpq
      rw [← hα₂_eq, ← hβ₂_eq, heq]
    set γ₁ : ℝ := (α₁ + β₁) / 2
    set γ₂ : ℝ := (α₂ + β₂) / 2
    have hγ₁_ioo : γ₁ ∈ Set.Ioo (0 : ℝ) 1 := by
      dsimp only [γ₁]
      rcases lt_or_gt_of_ne hαβ₁ with hlt | hgt <;> exact ⟨by linarith, by linarith⟩
    have hγ₂_ioo : γ₂ ∈ Set.Ioo (0 : ℝ) 1 := by
      dsimp only [γ₂]
      rcases lt_or_gt_of_ne hαβ₂ with hlt | hgt <;> exact ⟨by linarith, by linarith⟩
    set s₁ : ℝ := (r₁ : ℝ) + γ₁
    set s₂ : ℝ := (r₂ : ℝ) + γ₂
    have hs₁_ioo : s₁ ∈ Set.Ioo (r₁ : ℝ) ((r₁ : ℝ) + 1) :=
      ⟨by dsimp [s₁]; linarith [hγ₁_ioo.1], by dsimp [s₁]; linarith [hγ₁_ioo.2]⟩
    have hs₂_ioo : s₂ ∈ Set.Ioo (r₂ : ℝ) ((r₂ : ℝ) + 1) :=
      ⟨by dsimp [s₂]; linarith [hγ₂_ioo.1], by dsimp [s₂]; linarith [hγ₂_ioo.2]⟩
    have hpl₁ := (projXY_plCurve_seg P₁ hP₁_ne r₁ hr₁ γ₁ ⟨hγ₁_ioo.1.le, hγ₁_ioo.2⟩).2
    have hpl₂ := (projXY_plCurve_seg P₂ hP₂_ne r₂ hr₂ γ₂ ⟨hγ₂_ioo.1.le, hγ₂_ioo.2⟩).2
    have hxy_eq : projXY (plCurve P₁ s₁) = projXY (plCurve P₂ s₂) := by
      rw [hpl₁, hpl₂]
      have hp₁_fst := congrArg Prod.fst hα₁_eq
      have hp₁_snd := congrArg Prod.snd hα₁_eq
      have hq₁_fst := congrArg Prod.fst hβ₁_eq
      have hq₁_snd := congrArg Prod.snd hβ₁_eq
      have hp₂_fst := congrArg Prod.fst hα₂_eq
      have hp₂_snd := congrArg Prod.snd hα₂_eq
      have hq₂_fst := congrArg Prod.fst hβ₂_eq
      have hq₂_snd := congrArg Prod.snd hβ₂_eq
      dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        at hp₁_fst hp₁_snd hq₁_fst hq₁_snd hp₂_fst hp₂_snd hq₂_fst hq₂_snd
      ext
      · dsimp only [γ₁, γ₂, a₁, b₁, a₂, b₂, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at *
        linarith
      · dsimp only [γ₁, γ₂, a₁, b₁, a₂, b₂, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at *
        linarith
    by_contra h_not_eq
    have hne_pair : (c₁.val, s₁) ≠ (c₂.val, s₂) := by
      intro heq
      have hc_eq : c₁ = c₂ := Fin.ext (Prod.mk.inj heq).1
      have hs_eq : s₁ = s₂ := (Prod.mk.inj heq).2
      have hr_eq : r₁ = r₂ := by
        by_contra hr_ne
        dsimp only [s₁, s₂] at hs_eq
        rcases lt_or_gt_of_ne hr_ne with hlt | hgt
        · have : (r₁ : ℝ) + 1 ≤ (r₂ : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
          linarith [hγ₁_ioo.2, hγ₂_ioo.1]
        · have : (r₂ : ℝ) + 1 ≤ (r₁ : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt)
          linarith [hγ₂_ioo.2, hγ₁_ioo.1]
      exact h_not_eq ⟨hc_eq, hr_eq⟩
    have hdet := (hReg.2.2.2 c₁ c₂ ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ s₁ hs₁_ioo s₂ hs₂_ioo hne_pair hxy_eq).1
    dsimp only at hdet
    change (b₁ - a₁).1 * (b₂ - a₂).2 - (b₁ - a₁).2 * (b₂ - a₂).1 ≠ 0 at hdet
    have hp₁_fst := congrArg Prod.fst hα₁_eq
    have hp₁_snd := congrArg Prod.snd hα₁_eq
    have hq₁_fst := congrArg Prod.fst hβ₁_eq
    have hq₁_snd := congrArg Prod.snd hβ₁_eq
    have hp₂_fst := congrArg Prod.fst hα₂_eq
    have hp₂_snd := congrArg Prod.snd hα₂_eq
    have hq₂_fst := congrArg Prod.fst hβ₂_eq
    have hq₂_snd := congrArg Prod.snd hβ₂_eq
    dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      at hp₁_fst hp₁_snd hq₁_fst hq₁_snd hp₂_fst hp₂_snd hq₂_fst hq₂_snd
    have hdx : (β₁ - α₁) * (b₁.1 - a₁.1) = (β₂ - α₂) * (b₂.1 - a₂.1) := by linarith
    have hdy : (β₁ - α₁) * (b₁.2 - a₁.2) = (β₂ - α₂) * (b₂.2 - a₂.2) := by linarith
    have hmul_zero : (β₁ - α₁) * ((b₁ - a₁).1 * (b₂ - a₂).2 - (b₁ - a₁).2 * (b₂ - a₂).1) = 0 := by
      dsimp only [Prod.fst_sub, Prod.snd_sub]
      calc (β₁ - α₁) * ((b₁.1 - a₁.1) * (b₂.2 - a₂.2) - (b₁.2 - a₁.2) * (b₂.1 - a₂.1))
          = ((β₁ - α₁) * (b₁.1 - a₁.1)) * (b₂.2 - a₂.2) -
            ((β₁ - α₁) * (b₁.2 - a₁.2)) * (b₂.1 - a₂.1) := by ring
        _ = ((β₂ - α₂) * (b₂.1 - a₂.1)) * (b₂.2 - a₂.2) -
            ((β₂ - α₂) * (b₂.2 - a₂.2)) * (b₂.1 - a₂.1) := by rw [hdx, hdy]
        _ = 0 := by ring
    exact mul_ne_zero (sub_ne_zero.mpr hαβ₁.symm) hdet hmul_zero

  intro L₁ L₂ hlen i hReg₁ hReg₂ hOther ⟨c₀, hc₀_ne, hc₀_col⟩
  classical
  let B : Finset (Fin L₁.length) :=
    Finset.univ.filter (fun c : Fin L₁.length =>
      c ≠ i ∧ AllMidpointsCollinear (L₁[c.val]'c.isLt))
  have hc₀_mem : c₀ ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ c₀, hc₀_ne, hc₀_col⟩
  have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr ⟨c₀, hc₀_mem⟩

  let edgesOf : Fin L₁.length → Finset (Fin L₁.length × ℕ) :=
    fun c => (Finset.range (L₁[c.val]'c.isLt).length).image (fun r => (c, r))
  let E_B : Finset (Fin L₁.length × ℕ) := B.biUnion edgesOf

  have hEdges_disj : (B : Set (Fin L₁.length)).PairwiseDisjoint edgesOf := by
    intro c₁ _ c₂ _ hne
    exact Finset.disjoint_left.mpr fun e he₁ he₂ => by
      rcases Finset.mem_image.mp he₁ with ⟨r₁, _, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨r₂, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm

  have hEdges_card : ∀ c : Fin L₁.length, (edgesOf c).card = (L₁[c.val]'c.isLt).length := by
    intro c
    dsimp only [edgesOf]
    have hinj : Function.Injective (fun r : ℕ => (c, r)) := fun x y h => (Prod.mk.inj h).2
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]

  have hEB_lower : 4 * B.card ≤ E_B.card := by
    dsimp only [E_B]
    rw [Finset.card_biUnion hEdges_disj]
    have h4_le : ∑ _c ∈ B, 4 ≤ ∑ c ∈ B, (edgesOf c).card := by
      apply Finset.sum_le_sum
      intro c hc
      rw [hEdges_card c]
      exact (reg_mid01_and_four_le L₁ hReg₁ c).2.2 (Finset.mem_filter.mp hc).2.2
    rw [Finset.sum_const, smul_eq_mul] at h4_le
    omega

  let S : (ℝ × ℝ) → (ℝ × ℝ) → Finset (Fin L₁.length × ℕ) :=
    fun p q => E_B.filter (fun e =>
      p ∈ polyEdgeSeg2D L₁ e.1.val e.2 ∧ q ∈ polyEdgeSeg2D L₁ e.1.val e.2)

  have hS_le_one : ∀ p q : ℝ × ℝ, p ≠ q → (S p q).card ≤ 1 := by
    intro p q hpq
    rw [Finset.card_le_one]
    intro e₁ he₁ e₂ he₂
    obtain ⟨he₁_EB, hp₁, hq₁⟩ := Finset.mem_filter.mp he₁
    obtain ⟨he₂_EB, hp₂, hq₂⟩ := Finset.mem_filter.mp he₂
    rcases Finset.mem_biUnion.mp he₁_EB with ⟨c₁, _, he₁_img⟩
    rcases Finset.mem_image.mp he₁_img with ⟨r₁, hr₁_mem, rfl⟩
    rcases Finset.mem_biUnion.mp he₂_EB with ⟨c₂, _, he₂_img⟩
    rcases Finset.mem_image.mp he₂_img with ⟨r₂, hr₂_mem, rfl⟩
    have hr₁_lt : r₁ < (L₁[c₁.val]'c₁.isLt).length := Finset.mem_range.mp hr₁_mem
    have hr₂_lt : r₂ < (L₁[c₂.val]'c₂.isLt).length := Finset.mem_range.mp hr₂_mem
    obtain ⟨hc_eq, hr_eq⟩ :=
      unique_edge_of_pair L₁ hReg₁ p q hpq c₁ c₂ r₁ r₂ hr₁_lt hr₂_lt hp₁ hq₁ hp₂ hq₂
    exact Prod.ext hc_eq hr_eq

  let blkOfPoly : List R3 → Finset (Fin L₁.length × ℕ) :=
    fun P => S (polyEdgeMid2D P 0) (polyEdgeMid2D P 1)

  have hBlk_L₁ : ∀ c : Fin L₁.length, (blkOfPoly (L₁[c.val]'c.isLt)).card ≤ 1 := by
    intro c
    exact hS_le_one _ _ (reg_mid01_and_four_le L₁ hReg₁ c).2.1

  let i₂ : Fin L₂.length := ⟨i.val, hlen ▸ i.isLt⟩
  have hBlk_L₂_i : (blkOfPoly (L₂[i₂.val]'i₂.isLt)).card ≤ 1 :=
    hS_le_one _ _ (reg_mid01_and_four_le L₂ hReg₂ i₂).2.1

  let E_blk : Finset (Fin L₁.length × ℕ) :=
    (B.biUnion (fun c => blkOfPoly (L₁[c.val]'c.isLt))) ∪
      blkOfPoly (L₁[i.val]'i.isLt) ∪
      blkOfPoly (L₂[i₂.val]'i₂.isLt)

  have hEblk_upper : E_blk.card ≤ B.card + 2 := by
    have h1 : (B.biUnion (fun c => blkOfPoly (L₁[c.val]'c.isLt))).card ≤ B.card := by
      calc (B.biUnion (fun c => blkOfPoly (L₁[c.val]'c.isLt))).card
          ≤ ∑ c ∈ B, (blkOfPoly (L₁[c.val]'c.isLt)).card := Finset.card_biUnion_le
        _ ≤ ∑ _c ∈ B, 1 := Finset.sum_le_sum (fun c _ => hBlk_L₁ c)
        _ = B.card := by simp
    have h2 := Finset.card_union_le
      ((B.biUnion (fun c => blkOfPoly (L₁[c.val]'c.isLt))) ∪ blkOfPoly (L₁[i.val]'i.isLt))
      (blkOfPoly (L₂[i₂.val]'i₂.isLt))
    have h3 := Finset.card_union_le
      (B.biUnion (fun c => blkOfPoly (L₁[c.val]'c.isLt)))
      (blkOfPoly (L₁[i.val]'i.isLt))
    have h4 := hBlk_L₁ i
    have h5 := hBlk_L₂_i
    dsimp only [E_blk]
    omega

  have hNotSub : ¬ (E_B ⊆ E_blk) := by
    intro hsub
    have hle := Finset.card_le_card hsub
    omega

  obtain ⟨⟨c_star, r_star⟩, he_in, he_out⟩ := Finset.not_subset.mp hNotSub
  rcases Finset.mem_biUnion.mp he_in with ⟨c_b, hc_b_mem, he_img⟩
  rcases Finset.mem_image.mp he_img with ⟨r_b, hr_b_mem, he_eq⟩
  have hc_eq : c_b = c_star := (Prod.mk.inj he_eq).1
  have hr_eq : r_b = r_star := (Prod.mk.inj he_eq).2
  subst c_b r_b
  obtain ⟨_, hc_star_ne, hc_star_col⟩ := Finset.mem_filter.mp hc_b_mem
  set P_star := L₁[c_star.val]'c_star.isLt
  have hr_star : r_star < P_star.length := Finset.mem_range.mp hr_b_mem
  have h4_star : 4 ≤ P_star.length :=
    (reg_mid01_and_four_le L₁ hReg₁ c_star).2.2 hc_star_col
  set s_star : ℕ := (r_star + P_star.length - 1) % P_star.length

  obtain ⟨W_prev, U_s, V_s, P_suf, hPsuf_len, hRot_cstar, hUs_eq, hVs_eq⟩ :=
    cstar_unpack P_star r_star h4_star hr_star

  have hSeg_eq : segment ℝ (projXY U_s) (projXY V_s) = polyEdgeSeg2D L₁ c_star.val r_star := by
    unfold polyEdgeSeg2D
    dsimp only
    rw [getD_nil_eq L₁ c_star.val c_star.isLt]
    change _ = segment ℝ (projXY (P_star.getD r_star 0))
      (projXY (P_star.getD ((r_star + 1) % P_star.length) 0))
    rw [← hUs_eq, ← hVs_eq]

  have hUV_ne : projXY U_s ≠ projXY V_s := by
    have hnv := hReg₁.2.1 P_star (List.getElem_mem c_star.isLt) ⟨r_star, hr_star⟩
    have hr_next : (r_star + 1) % P_star.length < P_star.length :=
      Nat.mod_lt _ (by omega)
    rw [hUs_eq, hVs_eq, getD_zero_eq P_star r_star hr_star,
        getD_zero_eq P_star ((r_star + 1) % P_star.length) hr_next]
    exact hnv.symm

  have not_blk_exists : ∀ P : List R3, 3 ≤ P.length →
      (c_star, r_star) ∉ blkOfPoly P →
      ∃ r < P.length, polyEdgeMid2D P r ∉ segment ℝ (projXY U_s) (projXY V_s) := by
    intro P h3P hnot_mem
    by_cases hm0 : polyEdgeMid2D P 0 ∈ segment ℝ (projXY U_s) (projXY V_s)
    · refine ⟨1, by omega, ?_⟩
      intro hm1
      apply hnot_mem
      dsimp only [blkOfPoly, S]
      rw [Finset.mem_filter]
      rw [hSeg_eq] at hm0 hm1
      exact ⟨he_in, hm0, hm1⟩
    · exact ⟨0, by omega, hm0⟩

  have h_ex₁ : ∀ c : Fin L₁.length,
      ∃ r < (L₁[c.val]'c.isLt).length,
        polyEdgeMid2D (L₁[c.val]'c.isLt) r ∉ segment ℝ (projXY U_s) (projXY V_s) := by
    intro c
    have h3c : 3 ≤ (L₁[c.val]'c.isLt).length := (reg_mid01_and_four_le L₁ hReg₁ c).1
    by_cases hci : c = i
    · subst hci
      apply not_blk_exists _ h3c
      intro hmem
      apply he_out
      exact Finset.mem_union_left _ (Finset.mem_union_right _ hmem)
    · by_cases hcol : AllMidpointsCollinear (L₁[c.val]'c.isLt)
      · have hcB : c ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hci, hcol⟩
        apply not_blk_exists _ h3c
        intro hmem
        apply he_out
        exact Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨c, hcB, hmem⟩))
      · exact not_collinear_off_seg (L₁[c.val]'c.isLt) (projXY U_s) (projXY V_s) hcol hUV_ne

  have h_ex₂ : ∀ c : Fin L₂.length,
      ∃ r < (L₂[c.val]'c.isLt).length,
        polyEdgeMid2D (L₂[c.val]'c.isLt) r ∉ segment ℝ (projXY U_s) (projXY V_s) := by
    intro c
    by_cases hci : c.val = i.val
    · have hc_eq : c = i₂ := Fin.ext hci
      subst hc_eq
      have h3i₂ : 3 ≤ (L₂[i₂.val]'i₂.isLt).length := (reg_mid01_and_four_le L₂ hReg₂ i₂).1
      apply not_blk_exists _ h3i₂
      intro hmem
      apply he_out
      exact Finset.mem_union_right _ hmem
    · let c₁ : Fin L₁.length := ⟨c.val, hlen.symm ▸ c.isLt⟩
      have hc₁_ne : c₁ ≠ i := fun heq => hci (congrArg Fin.val heq)
      have hP_eq : L₂[c.val]'c.isLt = L₁[c₁.val]'c₁.isLt := (hOther c₁ hc₁_ne).symm
      rw [hP_eq]
      exact h_ex₁ c₁

  let rot₁ : Fin L₁.length → ℕ :=
    fun c => if c = c_star then s_star else Classical.choose (h_ex₁ c)
  let rot₂ : Fin L₂.length → ℕ :=
    fun c => if c.val = c_star.val then s_star else Classical.choose (h_ex₂ c)

  refine ⟨c_star, rot₁, rot₂, W_prev, U_s, V_s, P_suf,
    hc_star_ne, hc_star_col, hPsuf_len, ?_, ?_, ?_, ?_⟩
  · simp only [rot₁, ↓reduceIte]
    exact hRot_cstar
  · simp only [rot₁, rot₂, ↓reduceIte]
  · intro c hc
    simp only [rot₁, hc, ↓reduceIte]
    obtain ⟨hr_lt, hr_nmem⟩ := Classical.choose_spec (h_ex₁ c)
    have h3c : 3 ≤ (L₁[c.val]'c.isLt).length := (reg_mid01_and_four_le L₁ hReg₁ c).1
    obtain ⟨hr_le, hmid_eq⟩ := rotPoly_mid2d (L₁[c.val]'c.isLt) _ h3c hr_lt
    rw [hmid_eq]
    exact ⟨hr_le, hr_nmem⟩
  · intro c hc
    simp only [rot₂, hc, ↓reduceIte]
    obtain ⟨hr_lt, hr_nmem⟩ := Classical.choose_spec (h_ex₂ c)
    have h3c : 3 ≤ (L₂[c.val]'c.isLt).length := (reg_mid01_and_four_le L₂ hReg₂ c).1
    obtain ⟨hr_le, hmid_eq⟩ := rotPoly_mid2d (L₂[c.val]'c.isLt) _ h3c hr_lt
    rw [hmid_eq]
    exact ⟨hr_le, hr_nmem⟩


theorem tri_sliver_3d_disjoint_and_embedded : ∀ (X : List (List R3)) (c_0 : Fin X.length)
      (W_prev U_s V_s : R3) (P_suf : List R3) (K_avoid : Set R3),
      IsEmbeddedPolygonalLink X →
      1 ≤ P_suf.length →
      projXY W_prev ≠ projXY U_s →
      projXY V_s ≠ projXY (P_suf.getD 0 0) →
      IsCompact K_avoid →
      X[c_0.val]'c_0.isLt = [W_prev, U_s, V_s] ++ P_suf →
      Disjoint (plPolyImage ([W_prev, U_s, V_s] ++ P_suf)) K_avoid →
      ∃ δ_3D : ℝ, 0 < δ_3D ∧
        ∀ (α : ℝ) (E : R3),
          α ∈ Set.Icc (0 : ℝ) 1 →
          ‖E‖ < δ_3D →
          let M_s := (1 - α) • U_s + α • V_s + E
          let P_new := [W_prev, U_s, M_s, V_s] ++ P_suf
          let T3D := convexHull ℝ ({U_s, M_s, V_s} : Set R3)
          let T2D := triHull2D (projXY U_s, projXY M_s, projXY V_s)
          det2XY U_s M_s V_s ≠ 0 →
          segment ℝ (projXY W_prev) (projXY U_s) ∩ T2D = {projXY U_s} →
          segment ℝ (projXY V_s) (projXY (P_suf.getD 0 0)) ∩ T2D = {projXY V_s} →
          plPolyImage (X[c_0.val]'c_0.isLt) ∩ T3D = segment ℝ U_s V_s ∧
          (∀ j : Fin X.length, j ≠ c_0 →
            Disjoint (plPolyImage (X[j.val]'j.isLt)) T3D) ∧
          IsEmbeddedPolygonalLink (X.set c_0.val P_new) ∧
          Disjoint (plPolyImage P_new) K_avoid :=
by
  have getElem_eq_getD_zero : ∀ (V : List R3) (k : ℕ) (hk : k < V.length),
      V[k]'hk = V.getD k 0 := by
    intro V k hk
    simp [List.getD, List.getElem?_eq_getElem hk]

  have plCurve_unit_eval : ∀ (V : List R3) (k : ℕ) (hk : k < V.length) (β : ℝ),
      β ∈ Set.Ico (0 : ℝ) 1 →
      (k : ℝ) + β ∈ Set.Ico (0 : ℝ) (V.length : ℝ) ∧
      plCurve V ((k : ℝ) + β) =
        (1 - β) • V.getD k 0 + β • V.getD ((k + 1) % V.length) 0 := by
    intro V k hk β hβ
    have hlen_ne : V.length ≠ 0 := by omega
    have hk1_le : (k : ℝ) + 1 ≤ (V.length : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hk
    have ht_mem : (k : ℝ) + β ∈ Set.Ico (0 : ℝ) (V.length : ℝ) := by
      refine ⟨?_, ?_⟩
      · have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith [hβ.1]
      · linarith [hβ.2]
    refine ⟨ht_mem, ?_⟩
    have hn_pos : (0 : ℝ) < (V.length : ℝ) := by
      exact_mod_cast Nat.zero_lt_of_lt hk
    have hfl_div : Int.floor (((k : ℝ) + β) / (V.length : ℝ)) = 0 :=
      Int.floor_eq_zero_iff.mpr ⟨div_nonneg ht_mem.1 hn_pos.le, (div_lt_one hn_pos).mpr ht_mem.2⟩
    have hs : ((k : ℝ) + β) - (V.length : ℝ) *
        (Int.floor (((k : ℝ) + β) / (V.length : ℝ)) : ℝ) = (k : ℝ) + β := by
      rw [hfl_div]
      simp
    have hfl_s : Int.floor ((k : ℝ) + β) = (k : ℤ) := by
      rw [Int.floor_natCast_add, Int.floor_eq_zero_iff.mpr hβ, add_zero]
    have htoNat : (Int.floor ((k : ℝ) + β)).toNat = k := by
      rw [hfl_s, Int.toNat_natCast]
    unfold plCurve
    simp only [hlen_ne, ↓reduceDIte]
    simp only [hs, getElem_eq_getD_zero]
    rw [htoNat, Nat.mod_eq_of_lt hk]
    have hsub : (k : ℝ) + β - (k : ℝ) = β := by ring
    rw [hsub]

  have ico_range_decomp : ∀ (a b : ℕ) (t : ℝ),
      t ∈ Set.Ico (a : ℝ) (b : ℝ) →
      ∃ (k : ℕ) (β : ℝ), a ≤ k ∧ k < b ∧ β ∈ Set.Ico (0 : ℝ) 1 ∧ t = (k : ℝ) + β := by
    intro a b t ht
    have ht_nonneg : 0 ≤ t := le_trans (Nat.cast_nonneg a) ht.1
    have hfl_nonneg : 0 ≤ Int.floor t := Int.floor_nonneg.mpr ht_nonneg
    let k : ℕ := (Int.floor t).toNat
    have hk_int : (k : ℤ) = Int.floor t := Int.toNat_of_nonneg hfl_nonneg
    have hk_real : (k : ℝ) = (Int.floor t : ℝ) := by exact_mod_cast hk_int
    have hfl_lt_b : Int.floor t < (b : ℤ) := Int.floor_lt.mpr (by exact_mod_cast ht.2)
    have hk_lt : k < b := by omega
    have hk_le_t : (k : ℝ) ≤ t := by
      rw [hk_real]
      exact Int.floor_le t
    have ht_lt_k1 : t < (k : ℝ) + 1 := by
      rw [hk_real]
      exact Int.lt_floor_add_one t
    have ha_lt_k1_real : (a : ℝ) < ((k + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [ht.1]
    have ha_lt_k1 : a < k + 1 := Nat.cast_lt.mp ha_lt_k1_real
    have ha_le : a ≤ k := by omega
    refine ⟨k, t - (k : ℝ), ha_le, hk_lt, ⟨by linarith, by linarith⟩, by ring⟩

  have plPolyImage_eq_plEdgeUnion : ∀ (V : List R3),
      1 ≤ V.length → plPolyImage V = plEdgeUnion V := by
    intro V _
    apply Set.Subset.antisymm
    · rintro x ⟨t, ht, rfl⟩
      obtain ⟨k, β, _, hk, hβ, rfl⟩ := ico_range_decomp 0 V.length t (by simpa using ht)
      rw [(plCurve_unit_eval V k hk β hβ).2]
      refine Set.mem_iUnion.mpr ⟨⟨k, hk⟩, ?_⟩
      dsimp only
      rw [getElem_eq_getD_zero, getElem_eq_getD_zero, segment_eq_image]
      exact ⟨β, ⟨hβ.1, hβ.2.le⟩, rfl⟩
    · intro x hx
      obtain ⟨i, hx_seg⟩ := Set.mem_iUnion.mp hx
      rw [getElem_eq_getD_zero, getElem_eq_getD_zero, segment_eq_image] at hx_seg
      rcases hx_seg with ⟨β, ⟨hβ0, hβ1⟩, rfl⟩
      rcases lt_or_eq_of_le hβ1 with hβ_lt | rfl
      · obtain ⟨ht_mem, hpl⟩ := plCurve_unit_eval V i.val i.isLt β ⟨hβ0, hβ_lt⟩
        exact ⟨(i.val : ℝ) + β, ht_mem, hpl⟩
      · let k' : ℕ := (i.val + 1) % V.length
        have hk' : k' < V.length := Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
        obtain ⟨ht_mem, hpl⟩ := plCurve_unit_eval V k' hk' 0 ⟨le_rfl, zero_lt_one⟩
        refine ⟨(k' : ℝ) + 0, ht_mem, ?_⟩
        rw [hpl]
        simp [k']

  have isCompact_seg3D : ∀ p q : R3, IsCompact (segment ℝ p q) := by
    intro p q
    rw [← convexHull_pair]
    exact Set.Finite.isCompact_convexHull (𝕜 := ℝ)
      (Set.Finite.insert p (Set.finite_singleton q))

  have isCompact_plEdgeUnion : ∀ V : List R3, IsCompact (plEdgeUnion V) := by
    intro V
    exact isCompact_iUnion (fun i : Fin V.length => isCompact_seg3D _ _)

  have projXY_add : ∀ x y : R3, projXY (x + y) = projXY x + projXY y := by
    intro x y
    ext <;> simp [projXY]

  have projXY_smul : ∀ (r : ℝ) (x : R3), projXY (r • x) = r • projXY x := by
    intro r x
    ext <;> simp [projXY]

  intro X c_0 W_prev U_s V_s P_suf K_avoid
    hEmb hPsuf hWU_ne hVP0_ne hK_comp hXc0 hDisj_old
  classical

  set P_old : List R3 := [W_prev, U_s, V_s] ++ P_suf
  set n : ℕ := P_old.length
  have hn_eq : n = 3 + P_suf.length := by
    simp [n, P_old, Nat.add_comm]
  have hn_ge4 : 4 ≤ n := by omega
  have hP_old_mem : P_old ∈ X := by
    rw [← hXc0]
    exact List.getElem_mem c_0.isLt
  have hSimp_old : IsSimplePoly P_old := hEmb.2.1 P_old hP_old_mem

  have hP_old_0 : P_old.getD 0 0 = W_prev := by
    change (W_prev :: U_s :: V_s :: P_suf).getD 0 0 = W_prev
    simp
  have hP_old_1 : P_old.getD 1 0 = U_s := by
    change (W_prev :: U_s :: V_s :: P_suf).getD (0 + 1) 0 = U_s
    simp
  have hP_old_2 : P_old.getD 2 0 = V_s := by
    change (W_prev :: U_s :: V_s :: P_suf).getD (0 + 1 + 1) 0 = V_s
    simp
  have hP_old_3 : P_old.getD 3 0 = P_suf.getD 0 0 := by
    change (W_prev :: U_s :: V_s :: P_suf).getD (0 + 1 + 1 + 1) 0 = P_suf.getD 0 0
    simp

  have seg_UV_param : ∀ x ∈ segment ℝ U_s V_s,
      ∃ s₂ ∈ Set.Ico (0 : ℝ) (n : ℝ), 1 ≤ s₂ ∧ s₂ ≤ 2 ∧ plCurve P_old s₂ = x := by
    intro x hx
    rw [segment_eq_image] at hx
    rcases hx with ⟨β, ⟨hβ0, hβ1⟩, rfl⟩
    dsimp only
    rcases lt_or_eq_of_le hβ1 with hβ_lt | rfl
    · obtain ⟨hs_mem, hpl⟩ := plCurve_unit_eval P_old 1 (by omega) β ⟨hβ0, hβ_lt⟩
      simp only [Nat.cast_one] at hs_mem hpl
      have hm : (1 + 1) % n = 2 := Nat.mod_eq_of_lt (by omega)
      refine ⟨(1 : ℝ) + β, hs_mem, by linarith, by linarith, ?_⟩
      rw [hpl]
      change (1 - β) • P_old.getD 1 0 + β • P_old.getD ((1 + 1) % n) 0 = _
      rw [hm, hP_old_1, hP_old_2]
    · obtain ⟨hs_mem, hpl⟩ := plCurve_unit_eval P_old 2 (by omega) 0 ⟨le_rfl, zero_lt_one⟩
      simp only [Nat.cast_ofNat] at hs_mem hpl
      refine ⟨(2 : ℝ) + 0, hs_mem, by norm_num, by norm_num, ?_⟩
      rw [hpl, hP_old_2]
      simp

  have hSeg_sub_old : segment ℝ U_s V_s ⊆ plPolyImage P_old := by
    intro x hx
    obtain ⟨s₂, hs₂, _, _, hpl⟩ := seg_UV_param x hx
    exact ⟨s₂, hs₂, hpl⟩

  let otherComp : Fin X.length → Set R3 :=
    fun j => if j = c_0 then ∅ else plPolyImage (X[j.val]'j.isLt)
  let nonincSeg : Fin n → Set R3 :=
    fun k =>
      if 3 ≤ k.val then
        segment ℝ (P_old.getD k.val 0) (P_old.getD ((k.val + 1) % n) 0)
      else ∅
  let K_other : Set R3 := ⋃ j : Fin X.length, otherComp j
  let K_noninc : Set R3 := ⋃ k : Fin n, nonincSeg k
  let K_tot : Set R3 := K_avoid ∪ K_other ∪ K_noninc

  have hK_other_comp : IsCompact K_other := by
    refine isCompact_iUnion (fun j => ?_)
    dsimp only [otherComp]
    split_ifs with hj
    · exact isCompact_empty
    · have hS : IsSimplePoly (X[j.val]'j.isLt) := hEmb.2.1 _ (List.getElem_mem j.isLt)
      have hlen1 : 1 ≤ (X[j.val]'j.isLt).length := by linarith [hS.1]
      rw [plPolyImage_eq_plEdgeUnion _ hlen1]
      exact isCompact_plEdgeUnion _

  have hK_noninc_comp : IsCompact K_noninc := by
    refine isCompact_iUnion (fun k => ?_)
    dsimp only [nonincSeg]
    split_ifs
    · exact isCompact_seg3D _ _
    · exact isCompact_empty

  have hK_tot_comp : IsCompact K_tot :=
    (hK_comp.union hK_other_comp).union hK_noninc_comp

  have hK_tot_ne : K_tot.Nonempty := by
    let k₃ : Fin n := ⟨3, by omega⟩
    refine ⟨P_old.getD 3 0, Or.inr ?_⟩
    refine Set.mem_iUnion.mpr ⟨k₃, ?_⟩
    dsimp only [nonincSeg, k₃]
    simp only [le_refl, ↓reduceIte]
    exact left_mem_segment ℝ _ _

  have hDisj_UV_avoid : Disjoint (segment ℝ U_s V_s) K_avoid :=
    Disjoint.mono_left hSeg_sub_old hDisj_old

  have hDisj_UV_other : Disjoint (segment ℝ U_s V_s) K_other := by
    rw [Set.disjoint_iUnion_right]
    intro j
    dsimp only [otherComp]
    split_ifs with hj
    · exact Set.disjoint_empty _
    · have hd := hEmb.2.2 c_0 j (Ne.symm hj)
      rw [hXc0] at hd
      exact Disjoint.mono_left hSeg_sub_old hd

  have hDisj_UV_noninc : Disjoint (segment ℝ U_s V_s) K_noninc := by
    rw [Set.disjoint_iUnion_right]
    intro k
    dsimp only [nonincSeg]
    split_ifs with hk3
    · rw [Set.disjoint_left]
      intro x hx_uv hx_seg
      obtain ⟨s₂, hs₂, hs₂_lo, hs₂_hi, hpl₂⟩ := seg_UV_param x hx_uv
      rw [segment_eq_image] at hx_seg
      rcases hx_seg with ⟨β₁, ⟨hβ₁0, hβ₁1⟩, hx_eq⟩
      dsimp only at hx_eq
      have hex_s₁ : ∃ s₁ ∈ Set.Ico (0 : ℝ) (n : ℝ),
          (s₁ = 0 ∨ 3 ≤ s₁) ∧ plCurve P_old s₁ = x := by
        rcases lt_or_eq_of_le hβ₁1 with hβ₁_lt | rfl
        · obtain ⟨hs₁_mem, hpl₁⟩ := plCurve_unit_eval P_old k.val k.isLt β₁ ⟨hβ₁0, hβ₁_lt⟩
          have hk3_real : (3 : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast hk3
          refine ⟨(k.val : ℝ) + β₁, hs₁_mem, Or.inr (by linarith), ?_⟩
          rw [hpl₁, hx_eq]
        · let k' : ℕ := (k.val + 1) % n
          have hk' : k' < n := Nat.mod_lt _ (by omega)
          obtain ⟨hs₁_mem, hpl₁⟩ := plCurve_unit_eval P_old k' hk' 0 ⟨le_rfl, zero_lt_one⟩
          refine ⟨(k' : ℝ) + 0, hs₁_mem, ?_, ?_⟩
          · by_cases hlt : k.val + 1 < n
            · have hm : k' = k.val + 1 := Nat.mod_eq_of_lt hlt
              have hk'3 : (3 : ℝ) ≤ (k' : ℝ) := by
                exact_mod_cast (show 3 ≤ k' by omega)
              exact Or.inr (by linarith)
            · have heq_n : k.val + 1 = n := by omega
              have hm : k' = 0 := by
                dsimp [k']
                rw [heq_n, Nat.mod_self]
              left
              simp [hm]
          · rw [hpl₁, ← hx_eq]
            simp [k']
      obtain ⟨s₁, hs₁, hs₁_out, hpl₁⟩ := hex_s₁
      have hs_eq : s₁ = s₂ := hSimp_old.2 s₁ hs₁ s₂ hs₂ (hpl₁.trans hpl₂.symm)
      rcases hs₁_out with hs₁_0 | hs₁_3 <;> linarith
    · exact Set.disjoint_empty _

  have hDisj_tot : Disjoint (segment ℝ U_s V_s) K_tot :=
    (hDisj_UV_avoid.union_right hDisj_UV_other).union_right hDisj_UV_noninc

  let S_prod : Set (R3 × R3) := (segment ℝ U_s V_s) ×ˢ K_tot
  have hS_comp : IsCompact S_prod := (isCompact_seg3D U_s V_s).prod hK_tot_comp
  have hS_ne : S_prod.Nonempty := by
    rcases hK_tot_ne with ⟨y_ne, hy_ne⟩
    exact ⟨(U_s, y_ne), left_mem_segment ℝ U_s V_s, hy_ne⟩
  have hf_cont : ContinuousOn (fun p : R3 × R3 => ‖p.2 - p.1‖) S_prod :=
    ((continuous_snd.sub continuous_fst).norm).continuousOn
  obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hmin⟩ := hS_comp.exists_isMinOn hS_ne hf_cont
  have hyx_ne : y₀ ≠ x₀ := fun heq =>
    Set.disjoint_left.mp hDisj_tot hx₀ (heq ▸ hy₀)
  have hd₀_pos : 0 < ‖y₀ - x₀‖ := norm_sub_pos_iff.mpr hyx_ne

  let δ_3D : ℝ := ‖y₀ - x₀‖ / 2
  have hδ_pos : 0 < δ_3D := by
    dsimp [δ_3D]
    linarith
  have hδ_sep : ∀ x ∈ segment ℝ U_s V_s, ∀ y ∈ K_tot, δ_3D < ‖y - x‖ := by
    intro x hx y hy
    have hle : ‖y₀ - x₀‖ ≤ ‖y - x‖ := isMinOn_iff.mp hmin (x, y) ⟨hx, hy⟩
    dsimp [δ_3D]
    linarith

  refine ⟨δ_3D, hδ_pos, ?_⟩
  intro α E hα hE M_s P_new T3D T2D hDet hPrev hNext

  have hSet_3D : ({U_s, M_s, V_s} : Set R3) = {M_s, U_s, V_s} := by
    ext w
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto

  have hT3D_join : T3D = convexJoin ℝ {M_s} (segment ℝ U_s V_s) := by
    dsimp only [T3D]
    rw [hSet_3D, ← convexJoin_singleton_segment]

  have hT3D_decomp : ∀ z ∈ T3D,
      ∃ (β lam : ℝ), β ∈ Set.Icc (0 : ℝ) 1 ∧ lam ∈ Set.Icc (0 : ℝ) 1 ∧
        z = (1 - lam) • M_s + lam • ((1 - β) • U_s + β • V_s) := by
    intro z hz
    rw [hT3D_join, mem_convexJoin] at hz
    rcases hz with ⟨a, ha, y, hy_seg, hz_seg⟩
    rw [Set.mem_singleton_iff] at ha
    subst ha
    rw [segment_eq_image] at hy_seg hz_seg
    rcases hy_seg with ⟨β, hβ, hy_eq⟩
    rcases hz_seg with ⟨lam, hlam, hz_eq⟩
    dsimp only at hy_eq hz_eq
    exact ⟨β, lam, hβ, hlam, by rw [← hz_eq, ← hy_eq]⟩

  have hT3D_dist : ∀ z ∈ T3D, ∃ x_base ∈ segment ℝ U_s V_s, ‖z - x_base‖ < δ_3D := by
    intro z hz
    obtain ⟨β, lam, ⟨hβ0, hβ1⟩, ⟨hlam0, hlam1⟩, hz_eq⟩ := hT3D_decomp z hz
    let γ : ℝ := (1 - lam) * α + lam * β
    let x_base : R3 := (1 - γ) • U_s + γ • V_s
    have hγ0 : 0 ≤ γ :=
      add_nonneg (mul_nonneg (by linarith) hα.1) (mul_nonneg hlam0 hβ0)
    have hγ1 : γ ≤ 1 := by
      have h1 : (1 - lam) * α ≤ (1 - lam) * 1 :=
        mul_le_mul_of_nonneg_left hα.2 (by linarith)
      have h2 : lam * β ≤ lam * 1 :=
        mul_le_mul_of_nonneg_left hβ1 hlam0
      dsimp [γ]
      linarith
    have hx_mem : x_base ∈ segment ℝ U_s V_s := by
      rw [segment_eq_image]
      exact ⟨γ, ⟨hγ0, hγ1⟩, rfl⟩
    have hdiff : z - x_base = (1 - lam) • E := by
      rw [hz_eq]
      ext idx
      simp only [M_s, x_base, γ, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hnorm : ‖z - x_base‖ < δ_3D := by
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 1 - lam)]
      have hle : (1 - lam) * ‖E‖ ≤ 1 * ‖E‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg E)
      linarith
    exact ⟨x_base, hx_mem, hnorm⟩

  have hDisj_T3D_tot : Disjoint T3D K_tot := by
    rw [Set.disjoint_left]
    intro z hz_T hz_K
    obtain ⟨x_base, hx_base, hlt⟩ := hT3D_dist z hz_T
    have hgt := hδ_sep x_base hx_base z hz_K
    linarith

  have hDisj_T3D_avoid : Disjoint T3D K_avoid :=
    Disjoint.mono_right (fun w hw => Or.inl (Or.inl hw)) hDisj_T3D_tot

  have hC2 : ∀ j : Fin X.length, j ≠ c_0 → Disjoint (plPolyImage (X[j.val]'j.isLt)) T3D := by
    intro j hj
    have hsub : plPolyImage (X[j.val]'j.isLt) ⊆ K_tot := by
      intro w hw
      refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j, ?_⟩))
      dsimp only [otherComp]
      simp only [hj, ↓reduceIte]
      exact hw
    exact (Disjoint.mono_left hsub hDisj_T3D_tot.symm)

  have hDisj_T3D_noninc : ∀ k : Fin n, 3 ≤ k.val →
      Disjoint (segment ℝ (P_old.getD k.val 0) (P_old.getD ((k.val + 1) % n) 0)) T3D := by
    intro k hk3
    have hsub : segment ℝ (P_old.getD k.val 0) (P_old.getD ((k.val + 1) % n) 0) ⊆ K_tot := by
      intro w hw
      refine Or.inr (Set.mem_iUnion.mpr ⟨k, ?_⟩)
      dsimp only [nonincSeg]
      simp only [hk3, ↓reduceIte]
      exact hw
    exact Disjoint.mono_left hsub hDisj_T3D_tot.symm

  have projXY_mem_T2D : ∀ z ∈ T3D, projXY z ∈ T2D := by
    intro z hz
    obtain ⟨β, lam, hβ, hlam, hz_eq⟩ := hT3D_decomp z hz
    have hp_z : projXY z =
        (1 - lam) • projXY M_s + lam • ((1 - β) • projXY U_s + β • projXY V_s) := by
      rw [hz_eq]
      ext <;> simp [projXY] <;> ring
    rw [hp_z]
    have hSet_2D : ({projXY U_s, projXY M_s, projXY V_s} : Set (ℝ × ℝ)) =
        {projXY M_s, projXY U_s, projXY V_s} := by
      ext p
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    dsimp only [T2D, triHull2D]
    rw [hSet_2D, ← convexJoin_singleton_segment, mem_convexJoin]
    refine ⟨projXY M_s, Set.mem_singleton _, (1 - β) • projXY U_s + β • projXY V_s, ?_, ?_⟩
    · rw [segment_eq_image]
      exact ⟨β, hβ, rfl⟩
    · rw [segment_eq_image]
      exact ⟨lam, hlam, rfl⟩

  have corner_prev_3D : ∀ z ∈ segment ℝ W_prev U_s, z ∈ T3D → z = U_s := by
    intro z hz_seg hz_T
    rw [segment_eq_image] at hz_seg
    rcases hz_seg with ⟨t, ⟨_, _⟩, hz_t⟩
    dsimp only at hz_t
    have hp_seg : projXY z ∈ segment ℝ (projXY W_prev) (projXY U_s) := by
      rw [← hz_t, projXY_add, projXY_smul, projXY_smul, segment_eq_image]
      exact ⟨t, ⟨‹0 ≤ t›, ‹t ≤ 1›⟩, rfl⟩
    have hp_inter : projXY z ∈ segment ℝ (projXY W_prev) (projXY U_s) ∩ T2D :=
      ⟨hp_seg, projXY_mem_T2D z hz_T⟩
    rw [hPrev, Set.mem_singleton_iff] at hp_inter
    rw [← hz_t, projXY_add, projXY_smul, projXY_smul] at hp_inter
    have h1 : (1 - t) * ((projXY W_prev).1 - (projXY U_s).1) = 0 := by
      have hf := congrArg Prod.fst hp_inter
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hf
      linarith
    have h2 : (1 - t) * ((projXY W_prev).2 - (projXY U_s).2) = 0 := by
      have hs := congrArg Prod.snd hp_inter
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hs
      linarith
    have ht1 : 1 - t = 0 := by
      by_contra hne
      apply hWU_ne
      ext
      · linarith [(mul_eq_zero.mp h1).resolve_left hne]
      · linarith [(mul_eq_zero.mp h2).resolve_left hne]
    have ht_eq : t = 1 := by linarith
    rw [← hz_t, ht_eq]
    simp

  have corner_next_3D : ∀ z ∈ segment ℝ V_s (P_suf.getD 0 0), z ∈ T3D → z = V_s := by
    intro z hz_seg hz_T
    rw [segment_eq_image] at hz_seg
    rcases hz_seg with ⟨t, ⟨_, _⟩, hz_t⟩
    dsimp only at hz_t
    have hp_seg : projXY z ∈ segment ℝ (projXY V_s) (projXY (P_suf.getD 0 0)) := by
      rw [← hz_t, projXY_add, projXY_smul, projXY_smul, segment_eq_image]
      exact ⟨t, ⟨‹0 ≤ t›, ‹t ≤ 1›⟩, rfl⟩
    have hp_inter : projXY z ∈ segment ℝ (projXY V_s) (projXY (P_suf.getD 0 0)) ∩ T2D :=
      ⟨hp_seg, projXY_mem_T2D z hz_T⟩
    rw [hNext, Set.mem_singleton_iff] at hp_inter
    rw [← hz_t, projXY_add, projXY_smul, projXY_smul] at hp_inter
    have h1 : t * ((projXY (P_suf.getD 0 0)).1 - (projXY V_s).1) = 0 := by
      have hf := congrArg Prod.fst hp_inter
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hf
      linarith
    have h2 : t * ((projXY (P_suf.getD 0 0)).2 - (projXY V_s).2) = 0 := by
      have hs := congrArg Prod.snd hp_inter
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hs
      linarith
    have ht0 : t = 0 := by
      by_contra hne
      apply hVP0_ne
      ext
      · linarith [(mul_eq_zero.mp h1).resolve_left hne]
      · linarith [(mul_eq_zero.mp h2).resolve_left hne]
    rw [← hz_t, ht0]
    simp

  have hC1 : plPolyImage (X[c_0.val]'c_0.isLt) ∩ T3D = segment ℝ U_s V_s := by
    rw [hXc0]
    apply Set.Subset.antisymm
    · rintro z ⟨hz_img, hz_T⟩
      rw [plPolyImage_eq_plEdgeUnion P_old (by omega)] at hz_img
      obtain ⟨k, hz_seg⟩ := Set.mem_iUnion.mp hz_img
      rw [getElem_eq_getD_zero, getElem_eq_getD_zero] at hz_seg
      change z ∈ segment ℝ (P_old.getD k.val 0) (P_old.getD ((k.val + 1) % n) 0) at hz_seg
      by_cases hk0 : k.val = 0
      · have hm : (0 + 1) % n = 1 := Nat.mod_eq_of_lt (by omega)
        rw [hk0, hm, hP_old_0, hP_old_1] at hz_seg
        rw [corner_prev_3D z hz_seg hz_T]
        exact left_mem_segment ℝ U_s V_s
      · by_cases hk1 : k.val = 1
        · have hm : (1 + 1) % n = 2 := Nat.mod_eq_of_lt (by omega)
          rwa [hk1, hm, hP_old_1, hP_old_2] at hz_seg
        · by_cases hk2 : k.val = 2
          · have hm : (2 + 1) % n = 3 := Nat.mod_eq_of_lt (by omega)
            rw [hk2, hm, hP_old_2, hP_old_3] at hz_seg
            rw [corner_next_3D z hz_seg hz_T]
            exact right_mem_segment ℝ U_s V_s
          · have hk3 : 3 ≤ k.val := by omega
            exact False.elim (Set.disjoint_left.mp (hDisj_T3D_noninc k hk3) hz_seg hz_T)
    · refine Set.subset_inter hSeg_sub_old ?_
      exact (convex_convexHull ℝ ({U_s, M_s, V_s} : Set R3)).segment_subset
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))

  have hP_new_len : P_new.length = n + 1 := by
    simp [P_new, n, P_old]
    omega
  have hP_new_0 : P_new.getD 0 0 = W_prev := by
    change (W_prev :: U_s :: M_s :: V_s :: P_suf).getD 0 0 = W_prev
    simp
  have hP_new_1 : P_new.getD 1 0 = U_s := by
    change (W_prev :: U_s :: M_s :: V_s :: P_suf).getD (0 + 1) 0 = U_s
    simp
  have hP_new_2 : P_new.getD 2 0 = M_s := by
    change (W_prev :: U_s :: M_s :: V_s :: P_suf).getD (0 + 1 + 1) 0 = M_s
    simp
  have hP_new_3 : P_new.getD 3 0 = V_s := by
    change (W_prev :: U_s :: M_s :: V_s :: P_suf).getD (0 + 1 + 1 + 1) 0 = V_s
    simp

  have hP_new_shift : ∀ k₀ : ℕ, 2 ≤ k₀ → P_new.getD (k₀ + 1) 0 = P_old.getD k₀ 0 := by
    intro k₀ hk₀
    have hk_eq : k₀ = (k₀ - 2) + 2 := by omega
    rw [hk_eq]
    change (W_prev :: U_s :: M_s :: V_s :: P_suf).getD (((k₀ - 2) + 1 + 1) + 1) 0 =
      (W_prev :: U_s :: V_s :: P_suf).getD ((k₀ - 2) + 1 + 1) 0
    simp

  have hP_new_shift_mod : ∀ k₀ : ℕ, 2 ≤ k₀ → k₀ < n →
      P_new.getD (((k₀ + 1) + 1) % (n + 1)) 0 = P_old.getD ((k₀ + 1) % n) 0 := by
    intro k₀ hk₀ hk₀_lt
    by_cases hlt : k₀ + 1 < n
    · have hm1 : ((k₀ + 1) + 1) % (n + 1) = (k₀ + 1) + 1 := Nat.mod_eq_of_lt (by omega)
      have hm2 : (k₀ + 1) % n = k₀ + 1 := Nat.mod_eq_of_lt hlt
      rw [hm1, hm2]
      exact hP_new_shift (k₀ + 1) (by omega)
    · have heq : k₀ + 1 = n := by omega
      have hm1 : ((k₀ + 1) + 1) % (n + 1) = 0 := by rw [heq, Nat.mod_self]
      have hm2 : (k₀ + 1) % n = 0 := by rw [heq, Nat.mod_self]
      rw [hm1, hm2, hP_new_0, hP_old_0]

  let Φ : ℝ → ℝ := fun t => if t < 1 then t else t - 1

  have ext_curve_spec : ∀ t ∈ Set.Ico (0 : ℝ) ((n + 1 : ℕ) : ℝ),
      (t < 1 ∨ 3 ≤ t) →
      Φ t ∈ Set.Ico (0 : ℝ) (n : ℝ) ∧
      (Φ t < 1 ∨ 2 ≤ Φ t) ∧
      plCurve P_new t = plCurve P_old (Φ t) := by
    intro t ht hbranch
    rcases hbranch with ht_lt1 | ht_ge3
    · have hΦ_eq : Φ t = t := by simp [Φ, ht_lt1]
      rw [hΦ_eq]
      have ht_ico : t ∈ Set.Ico (0 : ℝ) 1 := ⟨ht.1, ht_lt1⟩
      have ht_old : t ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
        refine ⟨ht.1, ?_⟩
        have hn_cast : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
        linarith
      refine ⟨ht_old, Or.inl ht_lt1, ?_⟩
      have h1 := (plCurve_unit_eval P_new 0 (by omega) t ht_ico).2
      have h2 := (plCurve_unit_eval P_old 0 (by omega) t ht_ico).2
      simp only [Nat.cast_zero, zero_add, hP_new_len] at h1 h2
      have hm_new : (0 + 1) % (n + 1) = 1 := Nat.mod_eq_of_lt (by omega)
      have hm_old : (0 + 1) % n = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1, h2, hm_new, hm_old, hP_new_0, hP_new_1, hP_old_0, hP_old_1]
    · have hnot_lt1 : ¬ (t < 1) := by linarith
      have hΦ_eq : Φ t = t - 1 := by simp [Φ, hnot_lt1]
      rw [hΦ_eq]
      obtain ⟨k, θ, hk_ge3, hk_lt, hθ, ht_eq⟩ :=
        ico_range_decomp 3 (n + 1) t ⟨by norm_num; exact ht_ge3, ht.2⟩
      let k₀ : ℕ := k - 1
      have hk₀_ge2 : 2 ≤ k₀ := by omega
      have hk₀_lt : k₀ < n := by omega
      have hk_succ : k = k₀ + 1 := by omega
      have ht1_eq : t - 1 = (k₀ : ℝ) + θ := by
        rw [ht_eq, hk_succ]
        push_cast
        ring
      rw [ht1_eq]
      obtain ⟨hs_old_mem, hpl_old⟩ := plCurve_unit_eval P_old k₀ hk₀_lt θ hθ
      have hpl_new := (plCurve_unit_eval P_new k (by omega) θ hθ).2
      have hk₀_ge2_real : (2 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk₀_ge2
      refine ⟨hs_old_mem, Or.inr (by linarith [hθ.1]), ?_⟩
      rw [ht_eq, hpl_new, hpl_old, hP_new_len, hk_succ,
          hP_new_shift k₀ hk₀_ge2, hP_new_shift_mod k₀ hk₀_ge2 hk₀_lt]

  have ext_Φ_inj : ∀ s t : ℝ,
      (s < 1 ∨ 3 ≤ s) → (t < 1 ∨ 3 ≤ t) → Φ s = Φ t → s = t := by
    intro s t hs ht heq
    dsimp only [Φ] at heq
    split_ifs at heq with hs1 ht1 ht1
    · exact heq
    · rcases ht with ht_lt | ht_ge
      · exact False.elim (ht1 ht_lt)
      · linarith
    · rcases hs with hs_lt | hs_ge
      · exact False.elim (hs1 hs_lt)
      · linarith
    · linarith

  let D : ℝ := det2XY U_s M_s V_s
  let F : R3 → ℝ := fun z =>
    det2D (projXY z - projXY U_s) (projXY V_s - projXY U_s) +
      2 * det2D (projXY M_s - projXY U_s) (projXY z - projXY U_s)

  have hF_aff : ∀ (θ : ℝ) (x y : R3),
      F ((1 - θ) • x + θ • y) = (1 - θ) * F x + θ * F y := by
    intro θ x y
    dsimp only [F, det2D]
    rw [projXY_add, projXY_smul, projXY_smul]
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

  have hF_U : F U_s = 0 := by
    dsimp only [F, det2D]
    simp only [Prod.fst_sub, Prod.snd_sub]
    ring

  have hF_M : F M_s = D := by
    dsimp only [F, D, det2D, det2XY]
    simp only [Prod.fst_sub, Prod.snd_sub]
    ring

  have hF_V : F V_s = 2 * D := by
    dsimp only [F, D, det2D, det2XY]
    simp only [Prod.fst_sub, Prod.snd_sub]
    ring

  have hSeg_UM_sub : segment ℝ U_s M_s ⊆ T3D :=
    (convex_convexHull ℝ ({U_s, M_s, V_s} : Set R3)).segment_subset
      (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))

  have hSeg_MV_sub : segment ℝ M_s V_s ⊆ T3D :=
    (convex_convexHull ℝ ({U_s, M_s, V_s} : Set R3)).segment_subset
      (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))

  have ch_curve_spec : ∀ t ∈ Set.Ico (1 : ℝ) 3,
      plCurve P_new t ∈ T3D ∧ F (plCurve P_new t) = (t - 1) * D := by
    intro t ht
    obtain ⟨k, θ, hk_lo, hk_hi, hθ, rfl⟩ :=
      ico_range_decomp 1 3 t (by simpa using ht)
    have hk_cases : k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl
    · have hpl := (plCurve_unit_eval P_new 1 (by omega) θ hθ).2
      have hm : (1 + 1) % P_new.length = 2 := Nat.mod_eq_of_lt (by omega)
      rw [hm, hP_new_1, hP_new_2] at hpl
      rw [hpl]
      refine ⟨hSeg_UM_sub ?_, ?_⟩
      · rw [segment_eq_image]
        exact ⟨θ, ⟨hθ.1, hθ.2.le⟩, rfl⟩
      · rw [hF_aff, hF_U, hF_M]
        push_cast
        ring
    · have hpl := (plCurve_unit_eval P_new 2 (by omega) θ hθ).2
      have hm : (2 + 1) % P_new.length = 3 := Nat.mod_eq_of_lt (by omega)
      rw [hm, hP_new_2, hP_new_3] at hpl
      rw [hpl]
      refine ⟨hSeg_MV_sub ?_, ?_⟩
      · rw [segment_eq_image]
        exact ⟨θ, ⟨hθ.1, hθ.2.le⟩, rfl⟩
      · rw [hF_aff, hF_M, hF_V]
        push_cast
        ring

  have param_split : ∀ t : ℝ, t ∈ Set.Ico (1 : ℝ) 3 ∨ (t < 1 ∨ 3 ≤ t) := by
    intro t
    by_cases h1 : t < 1
    · exact Or.inr (Or.inl h1)
    · by_cases h3 : t < 3
      · exact Or.inl ⟨by linarith, h3⟩
      · exact Or.inr (Or.inr (by linarith))

  have hSub_new : plPolyImage P_new ⊆ plPolyImage P_old ∪ T3D := by
    rintro z ⟨t, ht, rfl⟩
    have ht' : t ∈ Set.Ico (0 : ℝ) ((n + 1 : ℕ) : ℝ) := by
      simpa [hP_new_len] using ht
    rcases param_split t with ht_ch | ht_ext
    · exact Or.inr (ch_curve_spec t ht_ch).1
    · obtain ⟨hΦ_mem, _, hpl_eq⟩ := ext_curve_spec t ht' ht_ext
      rw [hpl_eq]
      exact Or.inl ⟨Φ t, hΦ_mem, rfl⟩

  have hC4 : Disjoint (plPolyImage P_new) K_avoid :=
    Disjoint.mono_left hSub_new (hDisj_old.union_left hDisj_T3D_avoid)

  have hDisj_Pnew_other : ∀ j : Fin X.length, j ≠ c_0 →
      Disjoint (plPolyImage P_new) (plPolyImage (X[j.val]'j.isLt)) := by
    intro j hj
    have hd_old := hEmb.2.2 c_0 j (Ne.symm hj)
    rw [hXc0] at hd_old
    exact Disjoint.mono_left hSub_new (hd_old.union_left (hC2 j hj).symm)

  have ext_hit_Vs : ∀ s₀ ∈ Set.Ico (0 : ℝ) (n : ℝ),
      (s₀ < 1 ∨ 2 ≤ s₀) → plCurve P_old s₀ ∈ T3D → plCurve P_old s₀ = V_s := by
    intro s₀ hs₀ hs₀_out hmem_T
    have hmem_inter : plCurve P_old s₀ ∈ plPolyImage (X[c_0.val]'c_0.isLt) ∩ T3D := by
      rw [hXc0]
      exact ⟨⟨s₀, hs₀, rfl⟩, hmem_T⟩
    rw [hC1, segment_eq_image] at hmem_inter
    rcases hmem_inter with ⟨β, ⟨hβ0, hβ1⟩, hβ_eq⟩
    dsimp only at hβ_eq
    rcases lt_or_eq_of_le hβ1 with hβ_lt | rfl
    · obtain ⟨hs_uv, hpl_uv⟩ := plCurve_unit_eval P_old 1 (by omega) β ⟨hβ0, hβ_lt⟩
      simp only [Nat.cast_one] at hs_uv hpl_uv
      have hm : (1 + 1) % n = 2 := Nat.mod_eq_of_lt (by omega)
      change plCurve P_old (1 + β) = (1 - β) • P_old.getD 1 0 + β • P_old.getD ((1 + 1) % n) 0 at hpl_uv
      rw [hm, hP_old_1, hP_old_2, hβ_eq] at hpl_uv
      have heq_s : (1 : ℝ) + β = s₀ := hSimp_old.2 ((1 : ℝ) + β) hs_uv s₀ hs₀ hpl_uv
      rcases hs₀_out with hs_lt | hs_ge <;> linarith
    · rw [← hβ_eq]
      simp

  have ch_ne_ext : ∀ s ∈ Set.Ico (1 : ℝ) 3,
      ∀ t ∈ Set.Ico (0 : ℝ) ((n + 1 : ℕ) : ℝ),
      (t < 1 ∨ 3 ≤ t) → plCurve P_new s ≠ plCurve P_new t := by
    intro s hs t ht ht_ext heq
    obtain ⟨hΦ_mem, hΦ_out, hpl_ext⟩ := ext_curve_spec t ht ht_ext
    obtain ⟨hs_T, hs_F⟩ := ch_curve_spec s hs
    have hhit_T : plCurve P_old (Φ t) ∈ T3D := by
      rwa [← hpl_ext, ← heq]
    have hVs : plCurve P_old (Φ t) = V_s := ext_hit_Vs (Φ t) hΦ_mem hΦ_out hhit_T
    have hs_Vs : plCurve P_new s = V_s := by
      rw [heq, hpl_ext, hVs]
    have hF_eq : (s - 1) * D = 2 * D := by
      rw [← hs_F, hs_Vs, hF_V]
    have hmul : (s - 3) * D = 0 := by linarith
    have hs3 : s - 3 = 0 := (mul_eq_zero.mp hmul).resolve_right hDet
    linarith [hs.2]

  have hSimp_new : IsSimplePoly P_new := by
    refine ⟨by omega, ?_⟩
    intro s hs t ht heq
    have hs' : s ∈ Set.Ico (0 : ℝ) ((n + 1 : ℕ) : ℝ) := by simpa [hP_new_len] using hs
    have ht' : t ∈ Set.Ico (0 : ℝ) ((n + 1 : ℕ) : ℝ) := by simpa [hP_new_len] using ht
    rcases param_split s with hs_ch | hs_ext
    · rcases param_split t with ht_ch | ht_ext
      · have hFs := (ch_curve_spec s hs_ch).2
        have hFt := (ch_curve_spec t ht_ch).2
        rw [heq] at hFs
        have hmul : (s - t) * D = 0 := by linarith [hFs.symm.trans hFt]
        have hst : s - t = 0 := (mul_eq_zero.mp hmul).resolve_right hDet
        linarith
      · exact False.elim (ch_ne_ext s hs_ch t ht' ht_ext heq)
    · rcases param_split t with ht_ch | ht_ext
      · exact False.elim (ch_ne_ext t ht_ch s hs' hs_ext heq.symm)
      · obtain ⟨hΦs_mem, _, hpls⟩ := ext_curve_spec s hs' hs_ext
        obtain ⟨hΦt_mem, _, hplt⟩ := ext_curve_spec t ht' ht_ext
        rw [hpls, hplt] at heq
        have hΦ_eq : Φ s = Φ t := hSimp_old.2 (Φ s) hΦs_mem (Φ t) hΦt_mem heq
        exact ext_Φ_inj s t hs_ext ht_ext hΦ_eq

  have hC3 : IsEmbeddedPolygonalLink (X.set c_0.val P_new) := by
    refine ⟨by rw [List.length_set]; exact hEmb.1, ?_, ?_⟩
    · intro P hP
      rw [List.mem_iff_getElem] at hP
      rcases hP with ⟨k, hk, rfl⟩
      by_cases hkc : k = c_0.val
      · subst hkc
        rw [List.getElem_set_self]
        exact hSimp_new
      · rw [List.getElem_set_ne (Ne.symm hkc)]
        exact hEmb.2.1 _ (List.getElem_mem (by simpa using hk))
    · intro j₁ j₂ hj₁₂
      have hj₁_lt : j₁.val < X.length := by simpa using j₁.isLt
      have hj₂_lt : j₂.val < X.length := by simpa using j₂.isLt
      by_cases hj₁c : j₁.val = c_0.val
      · have hj₂c : j₂.val ≠ c_0.val := fun heq =>
          hj₁₂ (Fin.ext (hj₁c.trans heq.symm))
        have hg₁ : (X.set c_0.val P_new)[j₁.val]'j₁.isLt = P_new := by
          simp [hj₁c]
        have hg₂ : (X.set c_0.val P_new)[j₂.val]'j₂.isLt = X[j₂.val]'hj₂_lt := by
          rw [List.getElem_set_ne (Ne.symm hj₂c)]
        rw [hg₁, hg₂]
        exact hDisj_Pnew_other ⟨j₂.val, hj₂_lt⟩ (fun heq => hj₂c (congrArg Fin.val heq))
      · by_cases hj₂c : j₂.val = c_0.val
        · have hg₁ : (X.set c_0.val P_new)[j₁.val]'j₁.isLt = X[j₁.val]'hj₁_lt := by
            rw [List.getElem_set_ne (Ne.symm hj₁c)]
          have hg₂ : (X.set c_0.val P_new)[j₂.val]'j₂.isLt = P_new := by
            simp [hj₂c]
          rw [hg₁, hg₂]
          exact (hDisj_Pnew_other ⟨j₁.val, hj₁_lt⟩ (fun heq => hj₁c (congrArg Fin.val heq))).symm
        · have hg₁ : (X.set c_0.val P_new)[j₁.val]'j₁.isLt = X[j₁.val]'hj₁_lt := by
            rw [List.getElem_set_ne (Ne.symm hj₁c)]
          have hg₂ : (X.set c_0.val P_new)[j₂.val]'j₂.isLt = X[j₂.val]'hj₂_lt := by
            rw [List.getElem_set_ne (Ne.symm hj₂c)]
          rw [hg₁, hg₂]
          exact hEmb.2.2 ⟨j₁.val, hj₁_lt⟩ ⟨j₂.val, hj₂_lt⟩ (fun heq => by
            have hv := congrArg Fin.val heq
            exact hj₁₂ (Fin.ext hv))

  exact ⟨hC1, hC2, hC3, hC4⟩


theorem single_link_ortho_sliver_preserving_and_regular : ∀ (X : List (List R3)) (c_0 : Fin X.length)
      (W_prev U_s V_s : R3) (P_suf : List R3),
      IsRegularPolygonalLink X →
      1 ≤ P_suf.length →
      X[c_0.val]'c_0.isLt = [W_prev, U_s, V_s] ++ P_suf →
      (∀ c : Fin X.length, c ≠ c_0 →
        polyEdgeMid2D (X[c.val]'c.isLt) 0 ∉ segment ℝ (projXY U_s) (projXY V_s)) →
      ∃ badTau : List ℝ,
        ∀ τ ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4), τ ∉ badTau →
          ∃ (σ_max : ℝ) (badSigma : List ℝ),
            0 < σ_max ∧
            ∀ σ ∈ Set.Ioo (0 : ℝ) σ_max, σ ∉ badSigma →
              let M_s := orthoNudgePt U_s V_s τ σ
              let P_new := [W_prev, U_s, M_s, V_s] ++ P_suf
              let T2D := triHull2D (projXY U_s, projXY M_s, projXY V_s)
              let T3D := convexHull ℝ ({U_s, M_s, V_s} : Set R3)
              det2XY U_s M_s V_s ≠ 0 ∧
              segment ℝ (projXY W_prev) (projXY U_s) ∩ T2D = {projXY U_s} ∧
              segment ℝ (projXY V_s) (projXY (P_suf.getD 0 0)) ∩ T2D = {projXY V_s} ∧
              (plPolyImage (X[c_0.val]'c_0.isLt) ∩ T3D = segment ℝ U_s V_s →
                (∀ j : Fin X.length, j ≠ c_0 →
                  Disjoint (plPolyImage (X[j.val]'j.isLt)) T3D) →
                IsEmbeddedPolygonalLink (X.set c_0.val P_new) →
                IsRegularPolygonalLink (X.set c_0.val P_new) ∧
                AtomicRegularStep X (X.set c_0.val P_new)) :=
by
  have getD_nil_eq : ∀ (L : List (List R3)) (c : ℕ) (hc : c < L.length),
      L.getD c [] = L[c]'hc := by
    intro L c hc
    simp [List.getD, List.getElem?_eq_getElem hc]

  have getElem_eq_getD_zero : ∀ (P : List R3) (k : ℕ) (hk : k < P.length),
      P[k]'hk = P.getD k 0 := by
    intro P k hk
    simp [List.getD, List.getElem?_eq_getElem hk]

  have projXY_add : ∀ x y : R3, projXY (x + y) = projXY x + projXY y := by
    intro x y
    ext <;> simp [projXY]

  have projXY_smul : ∀ (r : ℝ) (x : R3), projXY (r • x) = r • projXY x := by
    intro r x
    ext <;> simp [projXY]

  have projXY_mkR3 : ∀ x y z : ℝ, projXY (BraidClosure.mkR3 x y z) = (x, y) := by
    intro x y z
    ext <;> simp [projXY, BraidClosure.mkR3]

  have plCurve_seg : ∀ (P : List R3) (k : ℕ) (hk : k < P.length) (α : ℝ),
      α ∈ Set.Ico (0 : ℝ) 1 →
      (k : ℝ) + α ∈ Set.Ico (0 : ℝ) (P.length : ℝ) ∧
      plCurve P ((k : ℝ) + α) =
        (1 - α) • P.getD k 0 + α • P.getD ((k + 1) % P.length) 0 := by
    intro P k hk α ⟨hα0, hα1⟩
    have hP_ne : P.length ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (P.length : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk1_le : (k : ℝ) + 1 ≤ (P.length : ℝ) := by exact_mod_cast hk
    have hs_mem : (k : ℝ) + α ∈ Set.Ico (0 : ℝ) (P.length : ℝ) :=
      ⟨by linarith [Nat.cast_nonneg (α := ℝ) k], by linarith⟩
    refine ⟨hs_mem, ?_⟩
    have hfl_div : Int.floor (((k : ℝ) + α) / (P.length : ℝ)) = 0 :=
      Int.floor_eq_zero_iff.mpr ⟨div_nonneg hs_mem.1 hn_pos.le, (div_lt_one hn_pos).mpr hs_mem.2⟩
    have hfl_s : Int.floor ((k : ℝ) + α) = (k : ℤ) :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hnat : (Int.floor ((k : ℝ) + α)).toNat = k := by
      rw [hfl_s]
      exact Int.toNat_natCast k
    have hmod : k % P.length = k := Nat.mod_eq_of_lt hk
    unfold plCurve
    rw [dif_neg hP_ne]
    dsimp only
    have hs : (k : ℝ) + α - (P.length : ℝ) * (Int.floor (((k : ℝ) + α) / (P.length : ℝ)) : ℝ) =
        (k : ℝ) + α := by
      rw [hfl_div]
      simp
    simp only [hs, getElem_eq_getD_zero, hnat, hmod]
    have hsub : (k : ℝ) + α - (k : ℝ) = α := by ring
    rw [hsub]

  have plCurve_decomp : ∀ (P : List R3) (s : ℝ),
      s ∈ Set.Ico (0 : ℝ) (P.length : ℝ) →
      ∃ k < P.length, ∃ α ∈ Set.Ico (0 : ℝ) 1,
        s = (k : ℝ) + α ∧
        plCurve P s = (1 - α) • P.getD k 0 + α • P.getD ((k + 1) % P.length) 0 := by
    intro P s hs
    have hz0 : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs.1
    have hzn : Int.floor s < (P.length : ℤ) := Int.floor_lt.mpr hs.2
    set k : ℕ := (Int.floor s).toNat
    have hk_z : (k : ℤ) = Int.floor s := Int.toNat_of_nonneg hz0
    have hk_lt : k < P.length := by omega
    have hk_le : (k : ℝ) ≤ s := by
      have := Int.floor_le s
      exact_mod_cast (hk_z.symm ▸ this)
    have hs_lt : s < (k : ℝ) + 1 := by
      have := Int.lt_floor_add_one s
      exact_mod_cast (hk_z.symm ▸ this)
    set α : ℝ := s - (k : ℝ)
    have hα : α ∈ Set.Ico (0 : ℝ) 1 := ⟨by dsimp [α]; linarith, by dsimp [α]; linarith⟩
    have hs_eq : s = (k : ℝ) + α := by dsimp [α]; ring
    refine ⟨k, hk_lt, α, hα, hs_eq, ?_⟩
    rw [hs_eq]
    exact (plCurve_seg P k hk_lt α hα).2

  have nat_eq_of_add_ico : ∀ {k₁ k₂ : ℕ} {α₁ α₂ : ℝ},
      α₁ ∈ Set.Ico (0 : ℝ) 1 → α₂ ∈ Set.Ico (0 : ℝ) 1 →
      (k₁ : ℝ) + α₁ = (k₂ : ℝ) + α₂ → k₁ = k₂ ∧ α₁ = α₂ := by
    intro k₁ k₂ α₁ α₂ ⟨h10, h11⟩ ⟨h20, h21⟩ heq
    have hk_eq : k₁ = k₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
        linarith
      · have hle : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hgt
        linarith
    subst hk_eq
    exact ⟨rfl, by linarith⟩

  
  have h_sep : ∀ (X : List (List R3)) (c_0 : Fin X.length)
      (W_prev U_s V_s : R3) (P_suf : List R3),
      IsRegularPolygonalLink X →
      1 ≤ P_suf.length →
      X[c_0.val]'c_0.isLt = [W_prev, U_s, V_s] ++ P_suf →
      let u_star := projXY U_s
      let v_star := projXY V_s
      let w_prev := projXY W_prev
      let w_next := projXY (P_suf.getD 0 0)
      w_prev ≠ u_star ∧
      u_star ≠ v_star ∧
      v_star ≠ w_next ∧
      w_prev ∉ segment ℝ u_star v_star ∧
      (∀ β ∈ Set.Ioo (0 : ℝ) 1, (1 - β) • w_prev + β • u_star ≠ v_star) ∧
      w_next ∉ segment ℝ u_star v_star ∧
      (∀ β ∈ Set.Ioo (0 : ℝ) 1, (1 - β) • v_star + β • w_next ≠ u_star) ∧
      (∀ c < X.length, ∀ k < (X.getD c []).length,
        (c, k) ≠ (c_0.val, 1) → (c, k) ≠ (c_0.val, 2) →
        projXY ((X.getD c []).getD k 0) ∉ segment ℝ u_star v_star) ∧
      (∀ c k, IsNonIncBgEdgeIdx X c_0 1 c k →
        let P := X.getD c []
        let a := projXY (P.getD k 0)
        let b := projXY (P.getD ((k + 1) % P.length) 0)
        a ∉ segment ℝ u_star v_star ∧
        b ∉ segment ℝ u_star v_star ∧
        u_star ∉ segment ℝ a b ∧
        v_star ∉ segment ℝ a b) ∧
      (∀ c₁ k₁ c₂ k₂,
        IsNonIncBgEdgeIdx X c_0 1 c₁ k₁ →
        IsNonIncBgEdgeIdx X c_0 1 c₂ k₂ →
        (c₁, k₁) ≠ (c₂, k₂) →
        projXY ((X.getD c₁ []).getD k₁ 0) ≠ projXY ((X.getD c₂ []).getD k₂ 0) ∧
        Disjoint
          (polyEdgeSeg2D X c₁ k₁ ∩ openSegment ℝ u_star v_star)
          (polyEdgeSeg2D X c₂ k₂ ∩ openSegment ℝ u_star v_star)) ∧
      (∀ c < X.length, ∀ k < (X.getD c []).length,
        let P := X.getD c []
        (projXY (P.getD k 0), projXY (P.getD ((k + 1) % P.length) 0)) ∈ linkEdges2D X ∧
        projXY (P.getD ((k + 1) % P.length) 0) - projXY (P.getD k 0) ≠ (0, 0)) := by
    intro X c_0 W_prev U_s V_s P_suf hReg hPsuf_len hX_c0
    dsimp only
    set P_old : List R3 := [W_prev, U_s, V_s] ++ P_suf
    set u_star : ℝ × ℝ := projXY U_s
    set v_star : ℝ × ℝ := projXY V_s
    set w_prev : ℝ × ℝ := projXY W_prev
    set w_next : ℝ × ℝ := projXY (P_suf.getD 0 0)

    have hX_getD_c0 : X.getD c_0.val [] = P_old := by
      rw [getD_nil_eq X c_0.val c_0.isLt, hX_c0]

    have hP_old_len : P_old.length = 3 + P_suf.length := by
      simp [P_old]
      omega
    have hP_old_ge4 : 4 ≤ P_old.length := by omega

    have hComp_len : ∀ c < X.length, 3 ≤ (X.getD c []).length := by
      intro c hc
      rw [getD_nil_eq X c hc]
      exact (hReg.1.2.1 (X[c]'hc) (List.getElem_mem hc)).1

    have hNonVert_getD : ∀ c < X.length, ∀ k < (X.getD c []).length,
        let P := X.getD c []
        projXY (P.getD ((k + 1) % P.length) 0) ≠ projXY (P.getD k 0) := by
      intro c hc k hk
      dsimp only
      rw [getD_nil_eq X c hc] at hk ⊢
      have hnv := hReg.2.1 (X[c]'hc) (List.getElem_mem hc) ⟨k, hk⟩
      simpa only [getElem_eq_getD_zero] using hnv

    have hVertAvoid_getD : ∀ c₁ (hc₁ : c₁ < X.length) k₁ (_ : k₁ < (X.getD c₁ []).length)
        c₂ (hc₂ : c₂ < X.length) s,
        s ∈ Set.Ico (0 : ℝ) ((X.getD c₂ []).length : ℝ) →
        projXY ((X.getD c₁ []).getD k₁ 0) = projXY (plCurve (X.getD c₂ []) s) →
        c₁ = c₂ ∧ s = (k₁ : ℝ) := by
      intro c₁ hc₁ k₁ hk₁ c₂ hc₂ s hs hxy
      rw [getD_nil_eq X c₁ hc₁] at hk₁ hxy
      rw [getD_nil_eq X c₂ hc₂] at hs hxy
      rw [← getElem_eq_getD_zero (X[c₁]'hc₁) k₁ hk₁] at hxy
      obtain ⟨hc_eq, hs_eq⟩ := hReg.2.2.1 ⟨c₁, hc₁⟩ ⟨k₁, hk₁⟩ ⟨c₂, hc₂⟩ s hs hxy
      exact ⟨congrArg Fin.val hc_eq, hs_eq⟩

    have hTrans_getD : ∀ c₁ (hc₁ : c₁ < X.length) c₂ (hc₂ : c₂ < X.length)
        k₁ (_ : k₁ < (X.getD c₁ []).length) k₂ (_ : k₂ < (X.getD c₂ []).length)
        s₁ (_ : s₁ ∈ Set.Ioo (k₁ : ℝ) ((k₁ : ℝ) + 1))
        s₂ (_ : s₂ ∈ Set.Ioo (k₂ : ℝ) ((k₂ : ℝ) + 1)),
        (c₁, s₁) ≠ (c₂, s₂) →
        projXY (plCurve (X.getD c₁ []) s₁) = projXY (plCurve (X.getD c₂ []) s₂) →
        ∀ c₃ (hc₃ : c₃ < X.length) s₃,
          s₃ ∈ Set.Ico (0 : ℝ) ((X.getD c₃ []).length : ℝ) →
          projXY (plCurve (X.getD c₃ []) s₃) = projXY (plCurve (X.getD c₁ []) s₁) →
          (c₃ = c₁ ∧ s₃ = s₁) ∨ (c₃ = c₂ ∧ s₃ = s₂) := by
      intro c₁ hc₁ c₂ hc₂ k₁ hk₁ k₂ hk₂ s₁ hs₁ s₂ hs₂ hne hxy c₃ hc₃ s₃ hs₃ hxy₃
      rw [getD_nil_eq X c₁ hc₁] at hk₁ hxy hxy₃
      rw [getD_nil_eq X c₂ hc₂] at hk₂ hxy
      rw [getD_nil_eq X c₃ hc₃] at hs₃ hxy₃
      have h3 := (hReg.2.2.2 ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ s₁ hs₁ s₂ hs₂ hne hxy).2
        ⟨c₃, hc₃⟩ s₃ hs₃ hxy₃
      rcases h3 with ⟨heq, hs_eq⟩ | ⟨heq, hs_eq⟩
      · exact Or.inl ⟨congrArg Fin.val heq, hs_eq⟩
      · exact Or.inr ⟨congrArg Fin.val heq, hs_eq⟩

    have hP0 : P_old.getD 0 0 = W_prev := rfl
    have hP1 : P_old.getD 1 0 = U_s := rfl
    have hP2 : P_old.getD 2 0 = V_s := rfl
    have hP3 : P_old.getD 3 0 = P_suf.getD 0 0 := rfl

    have hWU_ne : w_prev ≠ u_star := by
      have h := hNonVert_getD c_0.val c_0.isLt 0 (by rw [hX_getD_c0]; omega)
      dsimp only at h
      rw [hX_getD_c0, Nat.mod_eq_of_lt (by omega : 1 < P_old.length), hP0, hP1] at h
      exact h.symm

    have hUV_ne : u_star ≠ v_star := by
      have h := hNonVert_getD c_0.val c_0.isLt 1 (by rw [hX_getD_c0]; omega)
      dsimp only at h
      rw [hX_getD_c0, Nat.mod_eq_of_lt (by omega : 2 < P_old.length), hP1, hP2] at h
      exact h.symm

    have hVN_ne : v_star ≠ w_next := by
      have h := hNonVert_getD c_0.val c_0.isLt 2 (by rw [hX_getD_c0]; omega)
      dsimp only at h
      rw [hX_getD_c0, Nat.mod_eq_of_lt (by omega : 3 < P_old.length), hP2, hP3] at h
      exact h.symm

    have hActive_param : ∀ α ∈ Set.Icc (0 : ℝ) 1,
        (1 : ℝ) + α ∈ Set.Ico (0 : ℝ) ((X.getD c_0.val []).length : ℝ) ∧
        projXY (plCurve (X.getD c_0.val []) ((1 : ℝ) + α)) = (1 - α) • u_star + α • v_star := by
      intro α ⟨hα0, hα1⟩
      rw [hX_getD_c0]
      rcases lt_or_eq_of_le hα1 with hlt | rfl
      · obtain ⟨hmem, heq⟩ := plCurve_seg P_old 1 (by omega) α ⟨hα0, hlt⟩
        refine ⟨by simpa using hmem, ?_⟩
        have hm : (1 + 1) % P_old.length = 2 := Nat.mod_eq_of_lt (by omega)
        have harg : ((1 : ℕ) : ℝ) + α = (1 : ℝ) + α := by norm_num
        rw [← harg, heq, hm, hP1, hP2, projXY_add, projXY_smul, projXY_smul]
      · obtain ⟨hmem, heq⟩ := plCurve_seg P_old 2 (by omega) 0 ⟨le_rfl, zero_lt_one⟩
        have harg : (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) + 0 := by norm_num
        rw [harg]
        refine ⟨hmem, ?_⟩
        rw [heq, hP2]
        simp [v_star]

    have hExt_vert : ∀ c < X.length, ∀ k < (X.getD c []).length,
        (c, k) ≠ (c_0.val, 1) → (c, k) ≠ (c_0.val, 2) →
        projXY ((X.getD c []).getD k 0) ∉ segment ℝ u_star v_star := by
      intro c hc k hk hne1 hne2 hmem
      rw [segment_eq_image] at hmem
      rcases hmem with ⟨α, hα, hα_eq⟩
      dsimp only at hα_eq
      obtain ⟨hs_mem, hs_xy⟩ := hActive_param α hα
      obtain ⟨rfl, hs_eq⟩ := hVertAvoid_getD c hc k hk c_0.val c_0.isLt ((1 : ℝ) + α) hs_mem
        (hα_eq.symm.trans hs_xy.symm)
      have hk1 : 1 ≤ (k : ℝ) := by linarith [hα.1]
      have hk2 : (k : ℝ) ≤ 2 := by linarith [hα.2]
      have hk1_n : 1 ≤ k := by exact_mod_cast hk1
      have hk2_n : k ≤ 2 := by exact_mod_cast hk2
      have hk_cases : k = 1 ∨ k = 2 := by omega
      rcases hk_cases with rfl | rfl
      · exact hne1 rfl
      · exact hne2 rfl

    have hWprev_not_seg : w_prev ∉ segment ℝ u_star v_star := by
      have h := hExt_vert c_0.val c_0.isLt 0 (by rw [hX_getD_c0]; omega)
        (by intro heq; cases heq) (by intro heq; cases heq)
      rw [hX_getD_c0, hP0] at h
      exact h

    have hWnext_not_seg : w_next ∉ segment ℝ u_star v_star := by
      have h := hExt_vert c_0.val c_0.isLt 3 (by rw [hX_getD_c0]; omega)
        (by intro heq; cases heq) (by intro heq; cases heq)
      rw [hX_getD_c0, hP3] at h
      exact h

    have hRay_prev : ∀ β ∈ Set.Ioo (0 : ℝ) 1, (1 - β) • w_prev + β • u_star ≠ v_star := by
      intro β ⟨hβ0, hβ1⟩ heq
      obtain ⟨hmem, hcurve⟩ := plCurve_seg P_old 0 (by omega) β ⟨hβ0.le, hβ1⟩
      have hm : (0 + 1) % P_old.length = 1 := Nat.mod_eq_of_lt (by omega)
      rw [hm, hP0, hP1] at hcurve
      have hxy : projXY ((X.getD c_0.val []).getD 2 0) =
          projXY (plCurve (X.getD c_0.val []) (((0 : ℕ) : ℝ) + β)) := by
        rw [hX_getD_c0, hP2, hcurve, projXY_add, projXY_smul, projXY_smul]
        exact heq.symm
      have hmem' : (((0 : ℕ) : ℝ) + β) ∈ Set.Ico (0 : ℝ) ((X.getD c_0.val []).length : ℝ) := by
        rw [hX_getD_c0]; exact hmem
      have hs_eq := (hVertAvoid_getD c_0.val c_0.isLt 2 (by rw [hX_getD_c0]; omega)
        c_0.val c_0.isLt (((0 : ℕ) : ℝ) + β) hmem' hxy).2
      norm_num at hs_eq
      linarith

    have hRay_next : ∀ β ∈ Set.Ioo (0 : ℝ) 1, (1 - β) • v_star + β • w_next ≠ u_star := by
      intro β ⟨hβ0, hβ1⟩ heq
      obtain ⟨hmem, hcurve⟩ := plCurve_seg P_old 2 (by omega) β ⟨hβ0.le, hβ1⟩
      have hm : (2 + 1) % P_old.length = 3 := Nat.mod_eq_of_lt (by omega)
      rw [hm, hP2, hP3] at hcurve
      have hxy : projXY ((X.getD c_0.val []).getD 1 0) =
          projXY (plCurve (X.getD c_0.val []) (((2 : ℕ) : ℝ) + β)) := by
        rw [hX_getD_c0, hP1, hcurve, projXY_add, projXY_smul, projXY_smul]
        exact heq.symm
      have hmem' : (((2 : ℕ) : ℝ) + β) ∈ Set.Ico (0 : ℝ) ((X.getD c_0.val []).length : ℝ) := by
        rw [hX_getD_c0]; exact hmem
      have hs_eq := (hVertAvoid_getD c_0.val c_0.isLt 1 (by rw [hX_getD_c0]; omega)
        c_0.val c_0.isLt (((2 : ℕ) : ℝ) + β) hmem' hxy).2
      norm_num at hs_eq
      linarith

    have hNonInc_sep : ∀ c k, IsNonIncBgEdgeIdx X c_0 1 c k →
        let P := X.getD c []
        let a := projXY (P.getD k 0)
        let b := projXY (P.getD ((k + 1) % P.length) 0)
        a ∉ segment ℝ u_star v_star ∧
        b ∉ segment ℝ u_star v_star ∧
        u_star ∉ segment ℝ a b ∧
        v_star ∉ segment ℝ a b := by
      intro c k ⟨hc, hk, hne0, hne1, hne2⟩
      dsimp only
      set P := X.getD c []
      have hP_ge3 : 3 ≤ P.length := hComp_len c hc
      have hk_mod_lt : (k + 1) % P.length < P.length := Nat.mod_lt _ (by omega)
      have ha_not : projXY (P.getD k 0) ∉ segment ℝ u_star v_star :=
        hExt_vert c hc k hk hne1 hne2
      have hb_not : projXY (P.getD ((k + 1) % P.length) 0) ∉ segment ℝ u_star v_star := by
        apply hExt_vert c hc ((k + 1) % P.length) hk_mod_lt
        · intro heq
          have hc_eq : c = c_0.val := (Prod.mk.inj heq).1
          have hm_eq : (k + 1) % P.length = 1 := (Prod.mk.inj heq).2
          subst hc_eq
          have hlen_eq : P.length = P_old.length := by dsimp [P]; rw [hX_getD_c0]
          rw [hlen_eq] at hk hm_eq
          have hk3 : 3 ≤ k := by
            by_contra hlt
            have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
            rcases hk_cases with rfl | rfl | rfl
            · exact hne0 rfl
            · exact hne1 rfl
            · exact hne2 rfl
          by_cases hk1 : k + 1 < P_old.length
          · rw [Nat.mod_eq_of_lt hk1] at hm_eq; omega
          · have hkeq : k + 1 = P_old.length := by omega
            rw [hkeq, Nat.mod_self] at hm_eq; omega
        · intro heq
          have hc_eq : c = c_0.val := (Prod.mk.inj heq).1
          have hm_eq : (k + 1) % P.length = 2 := (Prod.mk.inj heq).2
          subst hc_eq
          have hlen_eq : P.length = P_old.length := by dsimp [P]; rw [hX_getD_c0]
          rw [hlen_eq] at hk hm_eq
          have hk3 : 3 ≤ k := by
            by_contra hlt
            have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
            rcases hk_cases with rfl | rfl | rfl
            · exact hne0 rfl
            · exact hne1 rfl
            · exact hne2 rfl
          by_cases hk1 : k + 1 < P_old.length
          · rw [Nat.mod_eq_of_lt hk1] at hm_eq; omega
          · have hkeq : k + 1 = P_old.length := by omega
            rw [hkeq, Nat.mod_self] at hm_eq; omega
      have hu_not : u_star ∉ segment ℝ (projXY (P.getD k 0)) (projXY (P.getD ((k + 1) % P.length) 0)) := by
        intro hmem
        rw [segment_eq_image] at hmem
        rcases hmem with ⟨t, ⟨ht0, ht1⟩, ht_eq⟩
        dsimp only at ht_eq
        rcases eq_or_lt_of_le ht0 with rfl | ht_pos
        · simp at ht_eq
          exact ha_not (ht_eq ▸ left_mem_segment ℝ u_star v_star)
        · rcases eq_or_lt_of_le ht1 with rfl | ht_lt1
          · simp at ht_eq
            exact hb_not (ht_eq ▸ left_mem_segment ℝ u_star v_star)
          · obtain ⟨hs_mem, hs_eq⟩ := plCurve_seg P k hk t ⟨ht_pos.le, ht_lt1⟩
            have hxy : projXY ((X.getD c_0.val []).getD 1 0) = projXY (plCurve P ((k : ℝ) + t)) := by
              rw [hX_getD_c0, hP1, hs_eq, projXY_add, projXY_smul, projXY_smul]
              exact ht_eq.symm
            obtain ⟨_, hparam⟩ := hVertAvoid_getD c_0.val c_0.isLt 1
              (by rw [hX_getD_c0]; omega) c hc ((k : ℝ) + t) hs_mem hxy
            have h1 : (k : ℝ) + t = ((1 : ℕ) : ℝ) + 0 := by simpa using hparam
            have ht_zero := (nat_eq_of_add_ico ⟨ht_pos.le, ht_lt1⟩ ⟨le_rfl, zero_lt_one⟩ h1).2
            linarith
      have hv_not : v_star ∉ segment ℝ (projXY (P.getD k 0)) (projXY (P.getD ((k + 1) % P.length) 0)) := by
        intro hmem
        rw [segment_eq_image] at hmem
        rcases hmem with ⟨t, ⟨ht0, ht1⟩, ht_eq⟩
        dsimp only at ht_eq
        rcases eq_or_lt_of_le ht0 with rfl | ht_pos
        · simp at ht_eq
          exact ha_not (ht_eq ▸ right_mem_segment ℝ u_star v_star)
        · rcases eq_or_lt_of_le ht1 with rfl | ht_lt1
          · simp at ht_eq
            exact hb_not (ht_eq ▸ right_mem_segment ℝ u_star v_star)
          · obtain ⟨hs_mem, hs_eq⟩ := plCurve_seg P k hk t ⟨ht_pos.le, ht_lt1⟩
            have hxy : projXY ((X.getD c_0.val []).getD 2 0) = projXY (plCurve P ((k : ℝ) + t)) := by
              rw [hX_getD_c0, hP2, hs_eq, projXY_add, projXY_smul, projXY_smul]
              exact ht_eq.symm
            obtain ⟨_, hparam⟩ := hVertAvoid_getD c_0.val c_0.isLt 2
              (by rw [hX_getD_c0]; omega) c hc ((k : ℝ) + t) hs_mem hxy
            have h2 : (k : ℝ) + t = ((2 : ℕ) : ℝ) + 0 := by simpa using hparam
            have ht_zero := (nat_eq_of_add_ico ⟨ht_pos.le, ht_lt1⟩ ⟨le_rfl, zero_lt_one⟩ h2).2
            linarith
      exact ⟨ha_not, hb_not, hu_not, hv_not⟩

    refine ⟨hWU_ne, hUV_ne, hVN_ne, hWprev_not_seg, hRay_prev, hWnext_not_seg, hRay_next,
      hExt_vert, hNonInc_sep, ?_, ?_⟩
    · intro c₁ k₁ c₂ k₂ hBg₁ hBg₂ hne
      rcases hBg₁ with ⟨hc₁, hk₁, hne1_0, hne1_1, hne1_2⟩
      rcases hBg₂ with ⟨hc₂, hk₂, hne2_0, hne2_1, hne2_2⟩
      refine ⟨?_, ?_⟩
      · intro heq_v
        obtain ⟨hs2_mem, hs2_eq⟩ := plCurve_seg (X.getD c₂ []) k₂ hk₂ 0 ⟨le_rfl, zero_lt_one⟩
        have hxy : projXY ((X.getD c₁ []).getD k₁ 0) =
            projXY (plCurve (X.getD c₂ []) ((k₂ : ℝ) + 0)) := by
          rw [hs2_eq]
          simpa [projXY_smul] using heq_v
        obtain ⟨hc_eq, hs_eq⟩ := hVertAvoid_getD c₁ hc₁ k₁ hk₁ c₂ hc₂ ((k₂ : ℝ) + 0) hs2_mem hxy
        have hk_eq : k₁ = k₂ := by
          have h' : (k₂ : ℝ) = (k₁ : ℝ) := by linarith
          exact_mod_cast h'.symm
        exact hne (Prod.ext hc_eq hk_eq)
      · rw [Set.disjoint_left]
        rintro q ⟨hq_e1, hq_uv⟩ ⟨hq_e2, _⟩
        obtain ⟨ha1_not, hb1_not, _, _⟩ := hNonInc_sep c₁ k₁ ⟨hc₁, hk₁, hne1_0, hne1_1, hne1_2⟩
        obtain ⟨ha2_not, hb2_not, _, _⟩ := hNonInc_sep c₂ k₂ ⟨hc₂, hk₂, hne2_0, hne2_1, hne2_2⟩
        have hq_seg_uv : q ∈ segment ℝ u_star v_star := openSegment_subset_segment ℝ u_star v_star hq_uv
        rw [openSegment_eq_image] at hq_uv
        rcases hq_uv with ⟨α, ⟨hα0, hα1⟩, hα_eq⟩
        dsimp only at hα_eq
        rw [polyEdgeSeg2D, segment_eq_image] at hq_e1 hq_e2
        rcases hq_e1 with ⟨β₁, ⟨hβ10, hβ11⟩, hβ1_eq⟩
        rcases hq_e2 with ⟨β₂, ⟨hβ20, hβ21⟩, hβ2_eq⟩
        dsimp only at hβ1_eq hβ2_eq
        have hβ1_ioo : β₁ ∈ Set.Ioo (0 : ℝ) 1 := by
          refine ⟨?_, ?_⟩
          · rcases eq_or_lt_of_le hβ10 with rfl | hpos
            · simp at hβ1_eq; exact False.elim (ha1_not (hβ1_eq ▸ hq_seg_uv))
            · exact hpos
          · rcases eq_or_lt_of_le hβ11 with rfl | hlt
            · simp at hβ1_eq; exact False.elim (hb1_not (hβ1_eq ▸ hq_seg_uv))
            · exact hlt
        have hβ2_ioo : β₂ ∈ Set.Ioo (0 : ℝ) 1 := by
          refine ⟨?_, ?_⟩
          · rcases eq_or_lt_of_le hβ20 with rfl | hpos
            · simp at hβ2_eq; exact False.elim (ha2_not (hβ2_eq ▸ hq_seg_uv))
            · exact hpos
          · rcases eq_or_lt_of_le hβ21 with rfl | hlt
            · simp at hβ2_eq; exact False.elim (hb2_not (hβ2_eq ▸ hq_seg_uv))
            · exact hlt
        obtain ⟨_, hact_xy⟩ := hActive_param α ⟨hα0.le, hα1.le⟩
        obtain ⟨hs1_mem, hs1_curve⟩ := plCurve_seg (X.getD c₁ []) k₁ hk₁ β₁ ⟨hβ1_ioo.1.le, hβ1_ioo.2⟩
        obtain ⟨hs2_mem, hs2_curve⟩ := plCurve_seg (X.getD c₂ []) k₂ hk₂ β₂ ⟨hβ2_ioo.1.le, hβ2_ioo.2⟩
        have hxy1 : projXY (plCurve (X.getD c_0.val []) (((1 : ℕ) : ℝ) + α)) =
            projXY (plCurve (X.getD c₁ []) ((k₁ : ℝ) + β₁)) := by
          have h1 : (((1 : ℕ) : ℝ) + α) = (1 : ℝ) + α := by norm_num
          rw [h1, hact_xy, hα_eq, ← hβ1_eq, hs1_curve, projXY_add, projXY_smul, projXY_smul]
        have hxy2 : projXY (plCurve (X.getD c₂ []) ((k₂ : ℝ) + β₂)) =
            projXY (plCurve (X.getD c_0.val []) (((1 : ℕ) : ℝ) + α)) := by
          have h1 : (((1 : ℕ) : ℝ) + α) = (1 : ℝ) + α := by norm_num
          rw [h1, hact_xy, hα_eq, ← hβ2_eq, hs2_curve, projXY_add, projXY_smul, projXY_smul]
        have hne_01 : (c_0.val, ((1 : ℕ) : ℝ) + α) ≠ (c₁, (k₁ : ℝ) + β₁) := by
          intro heq
          have hc_eq : c_0.val = c₁ := (Prod.mk.inj heq).1
          have hs_eq : ((1 : ℕ) : ℝ) + α = (k₁ : ℝ) + β₁ := (Prod.mk.inj heq).2
          have hk_eq := (nat_eq_of_add_ico ⟨hα0.le, hα1⟩ ⟨hβ1_ioo.1.le, hβ1_ioo.2⟩ hs_eq).1
          exact hne1_1 (Prod.ext hc_eq.symm hk_eq.symm)
        have h3 := hTrans_getD c_0.val c_0.isLt c₁ hc₁
          1 (by rw [hX_getD_c0]; omega) k₁ hk₁
          (((1 : ℕ) : ℝ) + α) ⟨by linarith, by linarith⟩
          ((k₁ : ℝ) + β₁) ⟨by linarith [hβ1_ioo.1], by linarith [hβ1_ioo.2]⟩
          hne_01 hxy1 c₂ hc₂ ((k₂ : ℝ) + β₂) hs2_mem hxy2
        rcases h3 with ⟨hc_eq, hs_eq⟩ | ⟨hc_eq, hs_eq⟩
        · have hk_eq := (nat_eq_of_add_ico ⟨hβ2_ioo.1.le, hβ2_ioo.2⟩ ⟨hα0.le, hα1⟩ hs_eq).1
          exact hne2_1 (Prod.ext hc_eq hk_eq)
        · have hk_eq := (nat_eq_of_add_ico ⟨hβ2_ioo.1.le, hβ2_ioo.2⟩ ⟨hβ1_ioo.1.le, hβ1_ioo.2⟩ hs_eq).1
          exact hne (Prod.ext hc_eq.symm hk_eq.symm)
    · intro c hc k hk
      set P := X.getD c []
      refine ⟨?_, ?_⟩
      · unfold linkEdges2D polyEdges2D
        refine List.mem_flatMap.mpr ⟨P, ?_, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩⟩
        dsimp only [P]
        rw [getD_nil_eq X c hc]
        exact List.getElem_mem hc
      · have hnv := hNonVert_getD c hc k hk
        dsimp only at hnv
        intro hsub
        apply hnv
        ext
        · have h1 := congrArg Prod.fst hsub
          dsimp at h1; linarith
        · have h2 := congrArg Prod.snd hsub
          dsimp at h2; linarith

  
  have h_engine : ∀ (U_s V_s : R3) (w_prev w_next : ℝ × ℝ)
      (pts : List (ℝ × ℝ)) (segs : List ((ℝ × ℝ) × (ℝ × ℝ))) (dirs : List (ℝ × ℝ)),
      let u_star := projXY U_s
      let v_star := projXY V_s
      u_star ≠ v_star →
      w_prev ∉ segment ℝ u_star v_star →
      (∀ β ∈ Set.Ioo (0 : ℝ) 1, (1 - β) • w_prev + β • u_star ≠ v_star) →
      w_next ∉ segment ℝ u_star v_star →
      (∀ β ∈ Set.Ioo (0 : ℝ) 1, (1 - β) • v_star + β • w_next ≠ u_star) →
      (∀ q ∈ pts, q ∉ segment ℝ u_star v_star) →
      (∀ e ∈ segs,
        e.1 ∉ segment ℝ u_star v_star ∧
        e.2 ∉ segment ℝ u_star v_star ∧
        u_star ∉ segment ℝ e.1 e.2 ∧
        v_star ∉ segment ℝ e.1 e.2) →
      (∀ e₁ ∈ segs, ∀ e₂ ∈ segs, e₁ ≠ e₂ →
        Disjoint
          (segment ℝ e₁.1 e₁.2 ∩ openSegment ℝ u_star v_star)
          (segment ℝ e₂.1 e₂.2 ∩ openSegment ℝ u_star v_star)) →
      ∃ badTau : List ℝ,
        ∀ τ ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4), τ ∉ badTau →
          ∃ (σ_max : ℝ) (badSigma : List ℝ),
            0 < σ_max ∧
            ∀ σ ∈ Set.Ioo (0 : ℝ) σ_max, σ ∉ badSigma →
              let M_s := orthoNudgePt U_s V_s τ σ
              let m_star := projXY M_s
              let T2D := triHull2D (u_star, m_star, v_star)
              det2XY U_s M_s V_s ≠ 0 ∧
              segment ℝ w_prev u_star ∩ T2D = {u_star} ∧
              segment ℝ v_star w_next ∩ T2D = {v_star} ∧
              (∀ q ∈ pts, q ∉ T2D) ∧
              (∀ e ∈ segs, m_star ∉ segment ℝ e.1 e.2) ∧
              (∀ e ∈ segs, (segment ℝ e.1 e.2 ∩ T2D).Nonempty →
                (segment ℝ e.1 e.2 ∩ openSegment ℝ u_star v_star).Nonempty ∧
                (segment ℝ e.1 e.2 ∩
                  (openSegment ℝ u_star m_star ∪ openSegment ℝ m_star v_star)).Nonempty) ∧
              (∀ e₁ ∈ segs, ∀ e₂ ∈ segs, e₁ ≠ e₂ →
                Disjoint (segment ℝ e₁.1 e₁.2 ∩ T2D) (segment ℝ e₂.1 e₂.2 ∩ T2D)) ∧
              (∀ w ∈ dirs, w ≠ (0, 0) →
                det2D w (m_star - u_star) ≠ 0 ∧ det2D w (v_star - m_star) ≠ 0) := by
    intro U_s V_s w_prev w_next pts segs dirs
    dsimp only
    intro hUV_ne hWprev_not hRay_prev hWnext_not hRay_next hPts_not hSegs_sep hSegs_disj
    set u_star : ℝ × ℝ := projXY U_s
    set v_star : ℝ × ℝ := projXY V_s
    set d : ℝ × ℝ := v_star - u_star
    set L2 : ℝ := d.1 ^ 2 + d.2 ^ 2

    have hL2_pos : 0 < L2 := by
      by_contra hle
      have hd1 : d.1 = 0 := by dsimp [L2] at hle; nlinarith only [hle, sq_nonneg d.1, sq_nonneg d.2]
      have hd2 : d.2 = 0 := by dsimp [L2] at hle; nlinarith only [hle, sq_nonneg d.1, sq_nonneg d.2]
      apply hUV_ne
      ext
      · dsimp [d] at hd1; linarith
      · dsimp [d] at hd2; linarith
    have hL2_ne : L2 ≠ 0 := hL2_pos.ne'

    set n_perp : ℝ × ℝ := (-d.2, d.1)
    let ξ : ℝ × ℝ → ℝ := fun q => ((q.1 - u_star.1) * d.1 + (q.2 - u_star.2) * d.2) / L2
    let η : ℝ × ℝ → ℝ := fun q => det2D d (q - u_star) / L2

    have h_reconstruct : ∀ q : ℝ × ℝ, q = u_star + ξ q • d + η q • n_perp := by
      intro q
      ext <;>
      · dsimp only [ξ, η, det2D, n_perp, Prod.fst_add, Prod.snd_add,
          Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        field_simp [hL2_ne]
        dsimp only [L2]
        ring

    have h_coord_eval : ∀ x y : ℝ,
        ξ (u_star + x • d + y • n_perp) = x ∧ η (u_star + x • d + y • n_perp) = y := by
      intro x y
      constructor <;>
      · dsimp only [ξ, η, det2D, n_perp, Prod.fst_add, Prod.snd_add,
          Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        field_simp [hL2_ne]
        dsimp only [L2]
        ring

    have h_u_coord : ξ u_star = 0 ∧ η u_star = 0 := by
      have hu_eq : u_star + (0 : ℝ) • d + (0 : ℝ) • n_perp = u_star := by
        ext <;> simp
      have h := h_coord_eval 0 0
      rwa [hu_eq] at h

    have h_v_coord : ξ v_star = 1 ∧ η v_star = 0 := by
      have hv_eq : u_star + (1 : ℝ) • d + (0 : ℝ) • n_perp = v_star := by
        ext <;> (dsimp [d, n_perp]; ring)
      have h := h_coord_eval 1 0
      rwa [hv_eq] at h

    have h_affine : ∀ (p q : ℝ × ℝ) (t₁ t₂ : ℝ), t₁ + t₂ = 1 →
        ξ (t₁ • p + t₂ • q) = t₁ * ξ p + t₂ * ξ q ∧
        η (t₁ • p + t₂ • q) = t₁ * η p + t₂ * η q := by
      intro p q t₁ t₂ ht
      have ht₂ : t₂ = 1 - t₁ := by linarith
      subst ht₂
      constructor <;>
      · dsimp only [ξ, η, det2D, Prod.fst_add, Prod.snd_add,
          Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        field_simp [hL2_ne]
        ring

    have h_mem_base_iff : ∀ q : ℝ × ℝ,
        q ∈ segment ℝ u_star v_star ↔ η q = 0 ∧ 0 ≤ ξ q ∧ ξ q ≤ 1 := by
      intro q
      rw [segment_eq_image]
      constructor
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        dsimp only
        obtain ⟨hξ, hη⟩ := h_affine u_star v_star (1 - t) t (by ring)
        rw [hξ, hη, h_u_coord.1, h_u_coord.2, h_v_coord.1, h_v_coord.2]
        exact ⟨by ring, by linarith, by linarith⟩
      · rintro ⟨hη0, hξ0, hξ1⟩
        refine ⟨ξ q, ⟨hξ0, hξ1⟩, ?_⟩
        dsimp only
        conv_rhs => rw [h_reconstruct q]
        rw [hη0]
        ext <;> (dsimp [d]; ring)

    have h_eta0_outside : ∀ {q : ℝ × ℝ}, q ∉ segment ℝ u_star v_star → η q = 0 →
        ξ q < 0 ∨ 1 < ξ q := by
      intro q hnot hη0
      by_contra h_in
      push_neg at h_in
      exact hnot ((h_mem_base_iff q).mpr ⟨hη0, h_in.1, h_in.2⟩)

    let ξ₀ : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ := fun e =>
      (η e.2 * ξ e.1 - η e.1 * ξ e.2) / (η e.2 - η e.1)
    let κ : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ := fun e =>
      (ξ e.2 - ξ e.1) / (η e.2 - η e.1)

    have h_chord_line : ∀ (e : (ℝ × ℝ) × (ℝ × ℝ)), η e.2 - η e.1 ≠ 0 →
        ∀ p ∈ segment ℝ e.1 e.2, ξ p = ξ₀ e + κ e * η p := by
      intro e hdiff p hp
      rw [segment_eq_image] at hp
      rcases hp with ⟨t, _, rfl⟩
      dsimp only at *
      obtain ⟨hξ, hη⟩ := h_affine e.1 e.2 (1 - t) t (by ring)
      rw [hξ, hη]
      dsimp only [ξ₀, κ]
      field_simp [hdiff]
      ring

    have h_chord_pt : ∀ (e : (ℝ × ℝ) × (ℝ × ℝ)),
        ((η e.1 < 0 ∧ 0 < η e.2) ∨ (η e.2 < 0 ∧ 0 < η e.1)) →
        ∀ y : ℝ, 0 ≤ y → y < max (η e.1) (η e.2) →
        u_star + (ξ₀ e + κ e * y) • d + y • n_perp ∈ openSegment ℝ e.1 e.2 := by
      intro e h_opp y hy0 hy_lt
      have hdiff : η e.2 - η e.1 ≠ 0 := by
        rcases h_opp with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;> linarith
      set ty : ℝ := (y - η e.1) / (η e.2 - η e.1)
      have hty_ioo : ty ∈ Set.Ioo (0 : ℝ) 1 := by
        rcases h_opp with ⟨ha, hb⟩ | ⟨hb, ha⟩
        · have hmax : max (η e.1) (η e.2) = η e.2 := max_eq_right (by linarith)
          rw [hmax] at hy_lt
          have hpos_den : 0 < η e.2 - η e.1 := by linarith
          refine ⟨div_pos (by linarith) hpos_den, (div_lt_one hpos_den).mpr (by linarith)⟩
        · have hmax : max (η e.1) (η e.2) = η e.1 := max_eq_left (by linarith)
          rw [hmax] at hy_lt
          have hty_eq : ty = (η e.1 - y) / (η e.1 - η e.2) := by
            dsimp [ty]
            field_simp [hdiff, show η e.1 - η e.2 ≠ 0 by linarith]
            ring
          rw [hty_eq]
          have hpos_den : 0 < η e.1 - η e.2 := by linarith
          refine ⟨div_pos (by linarith) hpos_den, (div_lt_one hpos_den).mpr (by linarith)⟩
      rw [openSegment_eq_image]
      refine ⟨ty, hty_ioo, ?_⟩
      dsimp only
      set py := (1 - ty) • e.1 + ty • e.2
      obtain ⟨hξ_py, hη_py⟩ := h_affine e.1 e.2 (1 - ty) ty (by ring)
      have hη_val : η py = y := by
        dsimp only [py]
        rw [hη_py]
        dsimp only [ty]
        field_simp [hdiff]
        ring
      have hξ_val : ξ py = ξ₀ e + κ e * y := by
        dsimp only [py]
        rw [hξ_py]
        dsimp only [ty, ξ₀, κ]
        field_simp [hdiff]
        ring
      conv_lhs => rw [h_reconstruct py, hξ_val, hη_val]

    let badTau : List ℝ := segs.map (fun e => ξ₀ e - 1 / 2)
    refine ⟨badTau, ?_⟩
    intro τ hτ_ioo hτ_not
    set ξ_M : ℝ := 1 / 2 + τ
    have hξM_lo : 1 / 4 < ξ_M := by dsimp [ξ_M]; linarith [hτ_ioo.1]
    have hξM_hi : ξ_M < 3 / 4 := by dsimp [ξ_M]; linarith [hτ_ioo.2]

    have hξ0_ne_ξM : ∀ e ∈ segs, ξ₀ e ≠ ξ_M := by
      intro e he heq
      apply hτ_not
      dsimp only [badTau]
      refine List.mem_map.mpr ⟨e, he, ?_⟩
      dsimp [ξ_M] at heq
      linarith

    classical
    let posIf : ℝ → ℝ := fun r => if 0 < r then r else 1
    have posIf_pos : ∀ r : ℝ, 0 < posIf r := by
      intro r
      dsimp [posIf]
      split_ifs with h <;> linarith
    have posIf_eq : ∀ {r : ℝ}, 0 < r → posIf r = r := by
      intro r hr
      dsimp [posIf]
      exact if_pos hr

    let posListMin : List ℝ → ℝ := fun L => L.foldr min 1
    have posListMin_pos : ∀ L : List ℝ, (∀ x ∈ L, 0 < x) → 0 < posListMin L := by
      intro L
      induction L with
      | nil => intro _; norm_num [posListMin]
      | cons x xs ih =>
          intro h
          simp only [posListMin, List.foldr_cons]
          exact lt_min (h x List.mem_cons_self) (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

    have posListMin_le : ∀ (L : List ℝ) (x : ℝ), x ∈ L → posListMin L ≤ x := by
      intro L
      induction L with
      | nil => intro _ h; cases h
      | cons y ys ih =>
          intro x hx
          simp only [posListMin, List.foldr_cons]
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact min_le_left _ _
          · exact le_trans (min_le_right _ _) (ih x hmem)

    let b_corners : List ℝ :=
      [η w_prev / (4 * ξ w_prev), η w_next / (4 * (1 - ξ w_next))]
    let b_pts : List ℝ := pts.map η
    let segBounds : ((ℝ × ℝ) × (ℝ × ℝ)) → List ℝ := fun e =>
      [min (η e.1) (η e.2),
       (max (-ξ e.1) (ξ e.1 - 1) * η e.2) / (|ξ e.2 - ξ e.1| + η e.2),
       (max (-ξ e.2) (ξ e.2 - 1) * η e.1) / (|ξ e.1 - ξ e.2| + η e.1),
       max (η e.1) (η e.2),
       (-ξ₀ e) / (|κ e| + 1),
       (ξ₀ e - 1) / (|κ e| + 1),
       min (ξ₀ e) (min (1 - ξ₀ e) |ξ₀ e - ξ_M|) / (|κ e| + 1)]
    let b_segs : List ℝ := segs.flatMap segBounds
    let b_pairs : List ℝ :=
      segs.flatMap (fun e₁ => segs.map (fun e₂ => |ξ₀ e₁ - ξ₀ e₂| / (|κ e₁| + |κ e₂| + 1)))
    let rawBounds : List ℝ := b_corners ++ b_pts ++ b_segs ++ b_pairs
    let bounds : List ℝ := rawBounds.map posIf
    let σ_max : ℝ := posListMin bounds / 2
    let badSigma : List ℝ :=
      dirs.flatMap (fun w =>
        [(-ξ_M * det2D w d) / det2D w n_perp,
         ((1 - ξ_M) * det2D w d) / det2D w n_perp])

    have h_min_pos : 0 < posListMin bounds := by
      apply posListMin_pos
      intro y hy
      rcases List.mem_map.mp hy with ⟨r, _, rfl⟩
      exact posIf_pos r

    have hσ_max_pos : 0 < σ_max := by dsimp [σ_max]; linarith

    refine ⟨σ_max, badSigma, hσ_max_pos, ?_⟩
    intro σ ⟨hσ_pos, hσ_lt⟩ hσ_not

    have sigma_lt_raw : ∀ r ∈ rawBounds, 0 < r → σ < r := by
      intro r hr hr_pos
      have h_mem : posIf r ∈ bounds := List.mem_map.mpr ⟨r, hr, rfl⟩
      have h_le : posListMin bounds ≤ r := by
        simpa [posIf_eq hr_pos] using posListMin_le bounds (posIf r) h_mem
      dsimp [σ_max] at hσ_lt
      linarith

    set M_s : R3 := orthoNudgePt U_s V_s τ σ
    set m_star : ℝ × ℝ := projXY M_s
    set T2D : Set (ℝ × ℝ) := triHull2D (u_star, m_star, v_star)

    have hm_star_eq : m_star = u_star + ξ_M • d + σ • n_perp := by
      dsimp only [m_star, M_s, orthoNudgePt]
      rw [projXY_add, projXY_add, projXY_smul, projXY_smul, projXY_smul, projXY_mkR3]
      ext <;> (dsimp [u_star, v_star, d, n_perp, ξ_M]; ring)

    have hm_coord : ξ m_star = ξ_M ∧ η m_star = σ := by
      rw [hm_star_eq]
      exact h_coord_eval ξ_M σ

    have hDet : det2XY U_s M_s V_s ≠ 0 := by
      have hdet_eq : det2XY U_s M_s V_s = -σ * L2 := by
        unfold det2XY
        change (m_star.1 - u_star.1) * (v_star.2 - u_star.2) -
          (m_star.2 - u_star.2) * (v_star.1 - u_star.1) = -σ * L2
        rw [hm_star_eq]
        dsimp [d, n_perp, L2]
        ring
      rw [hdet_eq]
      have : 0 < σ * L2 := mul_pos hσ_pos hL2_pos
      linarith

    let S_box : Set (ℝ × ℝ) :=
      {q | 0 ≤ η q ∧ η q ≤ σ ∧ 0 ≤ ξ q ∧ ξ q ≤ 1 ∧
        η q ≤ 4 * σ * ξ q ∧ η q ≤ 4 * σ * (1 - ξ q)}

    have hS_convex : Convex ℝ S_box := by
      intro p hp q hq t₁ t₂ ht₁ ht₂ ht
      simp only [S_box, Set.mem_setOf_eq] at hp hq ⊢
      obtain ⟨hξ, hη⟩ := h_affine p q t₁ t₂ ht
      rw [hξ, hη]
      have h_eta_le : t₁ * η p + t₂ * η q ≤ σ := by
        calc t₁ * η p + t₂ * η q ≤ t₁ * σ + t₂ * σ :=
              add_le_add (mul_le_mul_of_nonneg_left hp.2.1 ht₁) (mul_le_mul_of_nonneg_left hq.2.1 ht₂)
          _ = σ := by linear_combination σ * ht
      refine ⟨by nlinarith only [ht₁, ht₂, hp.1, hq.1],
              h_eta_le,
              by nlinarith only [ht₁, ht₂, hp.2.2.1, hq.2.2.1],
              by nlinarith only [ht₁, ht₂, ht, hp.2.2.2.1, hq.2.2.2.1], ?_, ?_⟩
      · nlinarith only [ht₁, ht₂, hp.2.2.2.2.1, hq.2.2.2.2.1]
      · have h1 : 1 - (t₁ * ξ p + t₂ * ξ q) = t₁ * (1 - ξ p) + t₂ * (1 - ξ q) := by linarith
        rw [h1]
        nlinarith only [ht₁, ht₂, hp.2.2.2.2.2, hq.2.2.2.2.2]

    have hT2D_sub_box : T2D ⊆ S_box := by
      apply convexHull_min _ hS_convex
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      simp only [S_box, Set.mem_setOf_eq]
      rcases hx with rfl | rfl | rfl
      · rw [h_u_coord.1, h_u_coord.2]
        exact ⟨le_rfl, hσ_pos.le, le_rfl, zero_le_one, by linarith, by linarith⟩
      · rw [hm_coord.1, hm_coord.2]
        refine ⟨hσ_pos.le, le_rfl, by linarith, by linarith, ?_, ?_⟩
        · nlinarith only [hσ_pos, hξM_lo]
        · nlinarith only [hσ_pos, hξM_hi]
      · rw [h_v_coord.1, h_v_coord.2]
        exact ⟨le_rfl, hσ_pos.le, zero_le_one, le_rfl, by linarith, by linarith⟩

    have hm_in_T2D : m_star ∈ T2D :=
      subset_convexHull ℝ ({u_star, m_star, v_star} : Set (ℝ × ℝ)) (by simp)

    have hPrev : segment ℝ w_prev u_star ∩ T2D = {u_star} := by
      apply Set.Subset.antisymm
      · rintro p ⟨hp_seg, hp_tri⟩
        simp only [Set.mem_singleton_iff]
        have hp_box := hT2D_sub_box hp_tri
        simp only [S_box, Set.mem_setOf_eq] at hp_box
        rw [segment_eq_image] at hp_seg
        rcases hp_seg with ⟨t, ⟨ht0, ht1⟩, rfl⟩
        dsimp only at *
        rcases eq_or_lt_of_le ht1 with rfl | ht_lt1
        · simp
        · exfalso
          have h1t_pos : 0 < 1 - t := by linarith
          obtain ⟨hξ_p, hη_p⟩ := h_affine w_prev u_star (1 - t) t (by ring)
          rw [h_u_coord.1, mul_zero, add_zero] at hξ_p
          rw [h_u_coord.2, mul_zero, add_zero] at hη_p
          have hη_nonneg : 0 ≤ η w_prev := by nlinarith only [hp_box.1, hη_p, h1t_pos]
          rcases eq_or_lt_of_le hη_nonneg with hη_zero | hη_pos
          · rcases h_eta0_outside hWprev_not hη_zero.symm with hξ_neg | hξ_gt1
            · nlinarith only [hp_box.2.2.1, hξ_p, h1t_pos, hξ_neg]
            · set β : ℝ := 1 - 1 / ξ w_prev
              have hdiv_ioo : 1 / ξ w_prev ∈ Set.Ioo (0 : ℝ) 1 :=
                ⟨div_pos zero_lt_one (by linarith), (div_lt_one (by linarith)).mpr hξ_gt1⟩
              have hβ_ioo : β ∈ Set.Ioo (0 : ℝ) 1 :=
                ⟨by dsimp [β]; linarith [hdiv_ioo.2], by dsimp [β]; linarith [hdiv_ioo.1]⟩
              apply hRay_prev β hβ_ioo
              have hw_eq := h_reconstruct w_prev
              rw [← hη_zero, zero_smul, add_zero] at hw_eq
              rw [hw_eq]
              have hmul : (1 - β) * ξ w_prev = 1 := by
                dsimp [β]
                field_simp [(show ξ w_prev ≠ 0 by linarith)]
                ring
              ext
              · dsimp only [d, Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
                linear_combination (v_star.1 - u_star.1) * hmul
              · dsimp only [d, Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
                linear_combination (v_star.2 - u_star.2) * hmul
          · rcases le_or_gt (ξ w_prev) 0 with hξ_le | hξ_pos
            · have h1 : 4 * σ * ξ ((1 - t) • w_prev + t • u_star) ≤ 0 := by
                rw [hξ_p]
                exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
                  (mul_nonpos_of_nonneg_of_nonpos h1t_pos.le hξ_le)
              have h2 : 0 < η ((1 - t) • w_prev + t • u_star) := by
                rw [hη_p]; exact mul_pos h1t_pos hη_pos
              linarith [hp_box.2.2.2.2.1]
            · have hr_mem : η w_prev / (4 * ξ w_prev) ∈ rawBounds := by
                simp [rawBounds, b_corners]
              have hr_pos : 0 < η w_prev / (4 * ξ w_prev) :=
                div_pos hη_pos (by linarith)
              have hσ_lt_r := sigma_lt_raw _ hr_mem hr_pos
              have hmul : σ * (4 * ξ w_prev) < η w_prev :=
                (lt_div_iff₀ (by linarith : 0 < 4 * ξ w_prev)).mp hσ_lt_r
              have h_viol : 4 * σ * ((1 - t) * ξ w_prev) < (1 - t) * η w_prev := by
                nlinarith only [hmul, h1t_pos]
              rw [← hξ_p, ← hη_p] at h_viol
              linarith [hp_box.2.2.2.2.1]
      · intro p hp
        rw [Set.mem_singleton_iff] at hp
        subst hp
        exact ⟨right_mem_segment ℝ w_prev u_star,
          subset_convexHull ℝ ({u_star, m_star, v_star} : Set (ℝ × ℝ)) (by simp)⟩

    have hNext : segment ℝ v_star w_next ∩ T2D = {v_star} := by
      apply Set.Subset.antisymm
      · rintro p ⟨hp_seg, hp_tri⟩
        simp only [Set.mem_singleton_iff]
        have hp_box := hT2D_sub_box hp_tri
        simp only [S_box, Set.mem_setOf_eq] at hp_box
        rw [segment_eq_image] at hp_seg
        rcases hp_seg with ⟨t, ⟨ht0, ht1⟩, rfl⟩
        dsimp only at *
        rcases eq_or_lt_of_le ht0 with rfl | ht_pos
        · simp
        · exfalso
          obtain ⟨hξ_p, hη_p⟩ := h_affine v_star w_next (1 - t) t (by ring)
          rw [h_v_coord.1, mul_one] at hξ_p
          rw [h_v_coord.2, mul_zero, zero_add] at hη_p
          have h1ξ_p : 1 - ξ ((1 - t) • v_star + t • w_next) = t * (1 - ξ w_next) := by
            rw [hξ_p]; ring
          have hη_nonneg : 0 ≤ η w_next := by nlinarith only [hp_box.1, hη_p, ht_pos]
          rcases eq_or_lt_of_le hη_nonneg with hη_zero | hη_pos
          · rcases h_eta0_outside hWnext_not hη_zero.symm with hξ_neg | hξ_gt1
            · set β : ℝ := 1 / (1 - ξ w_next)
              have hβ_ioo : β ∈ Set.Ioo (0 : ℝ) 1 :=
                ⟨div_pos zero_lt_one (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
              apply hRay_next β hβ_ioo
              have hw_eq := h_reconstruct w_next
              rw [← hη_zero, zero_smul, add_zero] at hw_eq
              rw [hw_eq]
              have hmul : β * (1 - ξ w_next) = 1 :=
                div_mul_cancel₀ 1 (by linarith : 1 - ξ w_next ≠ 0)
              ext
              · dsimp only [d, Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
                linear_combination -(v_star.1 - u_star.1) * hmul
              · dsimp only [d, Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
                linear_combination -(v_star.2 - u_star.2) * hmul
            · nlinarith only [hp_box.2.2.2.1, h1ξ_p, ht_pos, hξ_gt1]
          · rcases le_or_gt (1 - ξ w_next) 0 with h1ξ_le | h1ξ_pos
            · have h1 : 4 * σ * (1 - ξ ((1 - t) • v_star + t • w_next)) ≤ 0 := by
                rw [h1ξ_p]
                exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
                  (mul_nonpos_of_nonneg_of_nonpos ht_pos.le h1ξ_le)
              have h2 : 0 < η ((1 - t) • v_star + t • w_next) := by
                rw [hη_p]; exact mul_pos ht_pos hη_pos
              linarith [hp_box.2.2.2.2.2]
            · have hr_mem : η w_next / (4 * (1 - ξ w_next)) ∈ rawBounds := by
                simp [rawBounds, b_corners]
              have hr_pos : 0 < η w_next / (4 * (1 - ξ w_next)) :=
                div_pos hη_pos (by linarith)
              have hσ_lt_r := sigma_lt_raw _ hr_mem hr_pos
              have hmul : σ * (4 * (1 - ξ w_next)) < η w_next :=
                (lt_div_iff₀ (by linarith : 0 < 4 * (1 - ξ w_next))).mp hσ_lt_r
              have h_viol : 4 * σ * (t * (1 - ξ w_next)) < t * η w_next := by
                nlinarith only [hmul, ht_pos]
              rw [← h1ξ_p, ← hη_p] at h_viol
              linarith [hp_box.2.2.2.2.2]
      · intro p hp
        rw [Set.mem_singleton_iff] at hp
        subst hp
        exact ⟨left_mem_segment ℝ v_star w_next,
          subset_convexHull ℝ ({u_star, m_star, v_star} : Set (ℝ × ℝ)) (by simp)⟩

    have hPts_out : ∀ q ∈ pts, q ∉ T2D := by
      intro q hq hq_tri
      have hq_box := hT2D_sub_box hq_tri
      simp only [S_box, Set.mem_setOf_eq] at hq_box
      have hη_ne : η q ≠ 0 := by
        intro h0
        exact hPts_not q hq ((h_mem_base_iff q).mpr ⟨h0, hq_box.2.2.1, hq_box.2.2.2.1⟩)
      have hη_pos : 0 < η q := lt_of_le_of_ne hq_box.1 hη_ne.symm
      have hr_mem : η q ∈ rawBounds := by
        simp only [rawBounds, List.mem_append]
        exact Or.inl (Or.inl (Or.inr (List.mem_map.mpr ⟨q, hq, rfl⟩)))
      have hlt := sigma_lt_raw (η q) hr_mem hη_pos
      linarith [hq_box.2.1]

    have hSeg_dichotomy : ∀ e ∈ segs,
        (segment ℝ e.1 e.2 ∩ S_box = ∅) ∨
        (η e.2 - η e.1 ≠ 0 ∧
         0 < ξ₀ e ∧ ξ₀ e < 1 ∧
         u_star + ξ₀ e • d ∈ segment ℝ e.1 e.2 ∩ openSegment ℝ u_star v_star ∧
         (segment ℝ e.1 e.2 ∩
           (openSegment ℝ u_star m_star ∪ openSegment ℝ m_star v_star)).Nonempty ∧
         m_star ∉ segment ℝ e.1 e.2) := by
      intro e he
      obtain ⟨ha_not, hb_not, hu_not, hv_not⟩ := hSegs_sep e he
      have h_in_bsegs : ∀ r ∈ segBounds e, r ∈ rawBounds := by
        intro r hr
        simp only [rawBounds, List.mem_append]
        exact Or.inl (Or.inr (List.mem_flatMap.mpr ⟨e, he, hr⟩))

      have h_opp_case : ((η e.1 < 0 ∧ 0 < η e.2) ∨ (η e.2 < 0 ∧ 0 < η e.1)) →
          (segment ℝ e.1 e.2 ∩ S_box = ∅) ∨
          (η e.2 - η e.1 ≠ 0 ∧
           0 < ξ₀ e ∧ ξ₀ e < 1 ∧
           u_star + ξ₀ e • d ∈ segment ℝ e.1 e.2 ∩ openSegment ℝ u_star v_star ∧
           (segment ℝ e.1 e.2 ∩
             (openSegment ℝ u_star m_star ∪ openSegment ℝ m_star v_star)).Nonempty ∧
           m_star ∉ segment ℝ e.1 e.2) := by
        intro h_opp
        have hdiff : η e.2 - η e.1 ≠ 0 := by
          rcases h_opp with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;> linarith
        have hmax_pos : 0 < max (η e.1) (η e.2) := by
          rcases h_opp with ⟨_, h2⟩ | ⟨_, h1⟩
          · exact lt_of_lt_of_le h2 (le_max_right _ _)
          · exact lt_of_lt_of_le h1 (le_max_left _ _)
        have hσ_lt_max : σ < max (η e.1) (η e.2) :=
          sigma_lt_raw _ (h_in_bsegs _ (by simp [segBounds])) hmax_pos
        have hq0_open : u_star + ξ₀ e • d ∈ openSegment ℝ e.1 e.2 := by
          simpa using h_chord_pt e h_opp 0 le_rfl hmax_pos
        have hq0_seg : u_star + ξ₀ e • d ∈ segment ℝ e.1 e.2 :=
          openSegment_subset_segment ℝ e.1 e.2 hq0_open
        have hξ0_ne0 : ξ₀ e ≠ 0 := by
          intro h0
          rw [h0, zero_smul, add_zero] at hq0_seg
          exact hu_not hq0_seg
        have hξ0_ne1 : ξ₀ e ≠ 1 := by
          intro h1
          have hv_eq : u_star + (1 : ℝ) • d = v_star := by ext <;> (dsimp [d]; ring)
          rw [h1, hv_eq] at hq0_seg
          exact hv_not hq0_seg
        have hkap_den : 0 < |κ e| + 1 := by linarith [abs_nonneg (κ e)]
        have h_kap_exp : σ * (|κ e| + 1) = |κ e| * σ + σ := by ring
        rcases lt_or_gt_of_ne hξ0_ne0 with hξ0_neg | hξ0_pos
        · left
          have hr_pos : 0 < (-ξ₀ e) / (|κ e| + 1) := div_pos (by linarith) hkap_den
          have hσ_lt_r := sigma_lt_raw _ (h_in_bsegs _ (by simp [segBounds])) hr_pos
          have hmul : σ * (|κ e| + 1) < -ξ₀ e := (lt_div_iff₀ hkap_den).mp hσ_lt_r
          rw [Set.eq_empty_iff_forall_notMem]
          rintro p ⟨hp_seg, hp_box⟩
          simp only [S_box, Set.mem_setOf_eq] at hp_box
          have hξ_p := h_chord_line e hdiff p hp_seg
          have h_prod : κ e * η p ≤ |κ e| * σ := by
            calc κ e * η p ≤ |κ e * η p| := le_abs_self _
              _ = |κ e| * |η p| := abs_mul _ _
              _ = |κ e| * η p := by rw [abs_of_nonneg hp_box.1]
              _ ≤ |κ e| * σ := mul_le_mul_of_nonneg_left hp_box.2.1 (abs_nonneg _)
          linarith [hp_box.2.2.1]
        · rcases lt_or_gt_of_ne hξ0_ne1 with hξ0_lt1 | hξ0_gt1
          · right
            have h_ne_M : ξ₀ e ≠ ξ_M := hξ0_ne_ξM e he
            have habs_M_pos : 0 < |ξ₀ e - ξ_M| := abs_sub_pos.mpr h_ne_M
            set num := min (ξ₀ e) (min (1 - ξ₀ e) |ξ₀ e - ξ_M|)
            have hnum_pos : 0 < num :=
              lt_min hξ0_pos (lt_min (by linarith) habs_M_pos)
            have hr_pos : 0 < num / (|κ e| + 1) := div_pos hnum_pos hkap_den
            have hσ_lt_r := sigma_lt_raw _ (h_in_bsegs _ (by simp [segBounds, num])) hr_pos
            have hmul_num : σ * (|κ e| + 1) < num := (lt_div_iff₀ hkap_den).mp hσ_lt_r
            have hkap_lt_M : |κ e| * σ < |ξ₀ e - ξ_M| := by
              have hle : num ≤ |ξ₀ e - ξ_M| :=
                le_trans (min_le_right _ _) (min_le_right _ _)
              linarith
            have hm_not_seg : m_star ∉ segment ℝ e.1 e.2 := by
              intro hm_seg
              have hξ_m := h_chord_line e hdiff m_star hm_seg
              rw [hm_coord.1, hm_coord.2] at hξ_m
              have hsub : ξ₀ e - ξ_M = -(κ e * σ) := by linarith
              have habs_eq : |ξ₀ e - ξ_M| = |κ e| * σ := by
                rw [hsub, abs_neg, abs_mul, abs_of_pos hσ_pos]
              linarith
            have hq0_uv : u_star + ξ₀ e • d ∈ openSegment ℝ u_star v_star := by
              rw [openSegment_eq_image]
              refine ⟨ξ₀ e, ⟨hξ0_pos, hξ0_lt1⟩, ?_⟩
              ext <;> (dsimp [d]; ring)
            have h_upper : (segment ℝ e.1 e.2 ∩
                (openSegment ℝ u_star m_star ∪ openSegment ℝ m_star v_star)).Nonempty := by
              rcases lt_or_gt_of_ne h_ne_M with hlt_M | hgt_M
              · have habs_eq : |ξ₀ e - ξ_M| = -(ξ₀ e - ξ_M) := abs_of_neg (sub_neg.mpr hlt_M)
                have h_pos_kap : κ e * σ ≤ |κ e| * σ := by
                  calc κ e * σ ≤ |κ e * σ| := le_abs_self _
                    _ = |κ e| * σ := by rw [abs_mul, abs_of_pos hσ_pos]
                have hden_gt : ξ₀ e < ξ_M - κ e * σ := by linarith
                have hden_pos : 0 < ξ_M - κ e * σ := by linarith
                set lam1 : ℝ := ξ₀ e / (ξ_M - κ e * σ)
                have hlam1_ioo : lam1 ∈ Set.Ioo (0 : ℝ) 1 :=
                  ⟨div_pos hξ0_pos hden_pos, (div_lt_one hden_pos).mpr hden_gt⟩
                set y₁ : ℝ := lam1 * σ
                have hy₁_nonneg : 0 ≤ y₁ := mul_nonneg hlam1_ioo.1.le hσ_pos.le
                have hy₁_lt_σ : y₁ < σ := mul_lt_of_lt_one_left hσ_pos hlam1_ioo.2
                have hp₁_e : u_star + (ξ₀ e + κ e * y₁) • d + y₁ • n_perp ∈ segment ℝ e.1 e.2 :=
                  openSegment_subset_segment ℝ e.1 e.2
                    (h_chord_pt e h_opp y₁ hy₁_nonneg (lt_trans hy₁_lt_σ hσ_lt_max))
                have h_lin : ξ₀ e + κ e * y₁ = lam1 * ξ_M := by
                  have hcancel : lam1 * (ξ_M - κ e * σ) = ξ₀ e := div_mul_cancel₀ _ hden_pos.ne'
                  dsimp [y₁]
                  linarith
                refine ⟨u_star + (ξ₀ e + κ e * y₁) • d + y₁ • n_perp, hp₁_e, Or.inl ?_⟩
                rw [openSegment_eq_image]
                refine ⟨lam1, hlam1_ioo, ?_⟩
                dsimp only
                rw [hm_star_eq, h_lin]
                ext <;> (dsimp [y₁]; ring)
              · have habs_eq : |ξ₀ e - ξ_M| = ξ₀ e - ξ_M := abs_of_pos (sub_pos.mpr hgt_M)
                have h_neg_kap : -(κ e * σ) ≤ |κ e| * σ := by
                  calc -(κ e * σ) ≤ |κ e * σ| := neg_le_abs _
                    _ = |κ e| * σ := by rw [abs_mul, abs_of_pos hσ_pos]
                have hden_gt : 1 - ξ₀ e < 1 - ξ_M + κ e * σ := by linarith
                have hden_pos : 0 < 1 - ξ₀ e := by linarith
                have hden2_pos : 0 < 1 - ξ_M + κ e * σ := by linarith
                set lam2 : ℝ := (1 - ξ₀ e) / (1 - ξ_M + κ e * σ)
                have hlam2_ioo : lam2 ∈ Set.Ioo (0 : ℝ) 1 :=
                  ⟨div_pos hden_pos hden2_pos, (div_lt_one hden2_pos).mpr hden_gt⟩
                set y₂ : ℝ := lam2 * σ
                have hy₂_nonneg : 0 ≤ y₂ := mul_nonneg hlam2_ioo.1.le hσ_pos.le
                have hy₂_lt_σ : y₂ < σ := mul_lt_of_lt_one_left hσ_pos hlam2_ioo.2
                have hp₂_e : u_star + (ξ₀ e + κ e * y₂) • d + y₂ • n_perp ∈ segment ℝ e.1 e.2 :=
                  openSegment_subset_segment ℝ e.1 e.2
                    (h_chord_pt e h_opp y₂ hy₂_nonneg (lt_trans hy₂_lt_σ hσ_lt_max))
                have h_lin : ξ₀ e + κ e * y₂ = (1 - (1 - lam2)) * ξ_M + (1 - lam2) := by
                  have hcancel : lam2 * (1 - ξ_M + κ e * σ) = 1 - ξ₀ e :=
                    div_mul_cancel₀ _ hden2_pos.ne'
                  dsimp [y₂]
                  linarith
                refine ⟨u_star + (ξ₀ e + κ e * y₂) • d + y₂ • n_perp, hp₂_e, Or.inr ?_⟩
                rw [openSegment_eq_image]
                refine ⟨1 - lam2, ⟨by linarith [hlam2_ioo.2], by linarith [hlam2_ioo.1]⟩, ?_⟩
                dsimp only
                have hv_eq : v_star = u_star + (1 : ℝ) • d := by ext <;> (dsimp [d]; ring)
                rw [hm_star_eq, hv_eq, h_lin]
                ext <;> (dsimp [y₂]; ring)
            exact ⟨hdiff, hξ0_pos, hξ0_lt1, ⟨hq0_seg, hq0_uv⟩, h_upper, hm_not_seg⟩
          · left
            have hr_pos : 0 < (ξ₀ e - 1) / (|κ e| + 1) := div_pos (by linarith) hkap_den
            have hσ_lt_r := sigma_lt_raw _ (h_in_bsegs _ (by simp [segBounds])) hr_pos
            have hmul : σ * (|κ e| + 1) < ξ₀ e - 1 := (lt_div_iff₀ hkap_den).mp hσ_lt_r
            rw [Set.eq_empty_iff_forall_notMem]
            rintro p ⟨hp_seg, hp_box⟩
            simp only [S_box, Set.mem_setOf_eq] at hp_box
            have hξ_p := h_chord_line e hdiff p hp_seg
            have h_prod : -(κ e * η p) ≤ |κ e| * σ := by
              calc -(κ e * η p) ≤ |κ e * η p| := neg_le_abs _
                _ = |κ e| * |η p| := abs_mul _ _
                _ = |κ e| * η p := by rw [abs_of_nonneg hp_box.1]
                _ ≤ |κ e| * σ := mul_le_mul_of_nonneg_left hp_box.2.1 (abs_nonneg _)
            linarith [hp_box.2.2.2.1]

      rcases lt_trichotomy (η e.1) 0 with ha_neg | ha_zero | ha_pos
      · rcases lt_trichotomy (η e.2) 0 with hb_neg | hb_zero | hb_pos
        · left
          rw [Set.eq_empty_iff_forall_notMem]
          rintro p ⟨hp_seg, hp_box⟩
          simp only [S_box, Set.mem_setOf_eq] at hp_box
          rw [segment_eq_image] at hp_seg
          rcases hp_seg with ⟨t, ⟨ht0, ht1⟩, rfl⟩
          obtain ⟨_, hη_p⟩ := h_affine e.1 e.2 (1 - t) t (by ring)
          dsimp only at *
          rcases eq_or_lt_of_le ht0 with rfl | ht_pos
          · simp only [sub_zero, one_smul, zero_smul, add_zero] at hp_box
            linarith [hp_box.1, ha_neg]
          · nlinarith only [hp_box.1, hη_p, ht1, ht_pos, ha_neg, hb_neg]
        · left
          rw [Set.eq_empty_iff_forall_notMem]
          rintro p ⟨hp_seg, hp_box⟩
          simp only [S_box, Set.mem_setOf_eq] at hp_box
          rw [segment_eq_image] at hp_seg
          rcases hp_seg with ⟨t, ⟨ht0, ht1⟩, rfl⟩
          dsimp only at *
          rcases eq_or_lt_of_le ht1 with rfl | ht_lt1
          · simp only [sub_self, zero_smul, zero_add, one_smul] at hp_box
            rcases h_eta0_outside hb_not hb_zero with h1 | h2 <;> linarith [hp_box.2.2.1, hp_box.2.2.2.1]
          · obtain ⟨_, hη_p⟩ := h_affine e.1 e.2 (1 - t) t (by ring)
            nlinarith only [hp_box.1, hη_p, ht_lt1, ht0, ha_neg, hb_zero]
        · exact h_opp_case (Or.inl ⟨ha_neg, hb_pos⟩)
      · rcases lt_trichotomy (η e.2) 0 with hb_neg | hb_zero | hb_pos
        · left
          rw [Set.eq_empty_iff_forall_notMem]
          rintro p ⟨hp_seg, hp_box⟩
          simp only [S_box, Set.mem_setOf_eq] at hp_box
          rw [segment_eq_image] at hp_seg
          rcases hp_seg with ⟨t, ⟨ht0, ht1⟩, rfl⟩
          dsimp only at *
          rcases eq_or_lt_of_le ht0 with rfl | ht_pos
          · simp only [sub_zero, one_smul, zero_smul, add_zero] at hp_box
            rcases h_eta0_outside ha_not ha_zero with h1 | h2 <;> linarith [hp_box.2.2.1, hp_box.2.2.2.1]
          · obtain ⟨_, hη_p⟩ := h_affine e.1 e.2 (1 - t) t (by ring)
            nlinarith only [hp_box.1, hη_p, ht_pos, ht1, ha_zero, hb_neg]
        · left
          rw [Set.eq_empty_iff_forall_notMem]
          rintro p ⟨hp_seg, hp_box⟩
          simp only [S_box, Set.mem_setOf_eq] at hp_box
          rw [segment_eq_image] at hp_seg
          rcases hp_seg with ⟨t, ⟨ht0, ht1⟩, rfl⟩
          dsimp only at *
          obtain ⟨hξ_p, _⟩ := h_affine e.1 e.2 (1 - t) t (by ring)
          rcases h_eta0_outside ha_not ha_zero with ha_lt0 | ha_gt1 <;>
          rcases h_eta0_outside hb_not hb_zero with hb_lt0 | hb_gt1
          · rcases eq_or_lt_of_le ht0 with rfl | ht_pos
            · simp only [sub_zero, one_smul, zero_smul, add_zero] at hp_box
              linarith [hp_box.2.2.1, ha_lt0]
            · nlinarith only [hp_box.2.2.1, hξ_p, ht1, ht_pos, ha_lt0, hb_lt0]
          · set t₀ : ℝ := (-ξ e.1) / (ξ e.2 - ξ e.1)
            have hden : 0 < ξ e.2 - ξ e.1 := by linarith
            have ht₀_icc : t₀ ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith)⟩
            apply hu_not
            rw [segment_eq_image]
            refine ⟨t₀, ht₀_icc, ?_⟩
            dsimp only
            set q₀ := (1 - t₀) • e.1 + t₀ • e.2
            obtain ⟨hξ_q0, hη_q0⟩ := h_affine e.1 e.2 (1 - t₀) t₀ (by ring)
            have hξ_z : ξ q₀ = 0 := by
              dsimp only [q₀]; rw [hξ_q0]; dsimp only [t₀]; field_simp [hden.ne']; ring
            have hη_z : η q₀ = 0 := by
              dsimp only [q₀]; rw [hη_q0, ha_zero, hb_zero]; ring
            conv_lhs => rw [h_reconstruct q₀, hξ_z, hη_z]
            simp
          · set t₀ : ℝ := ξ e.1 / (ξ e.1 - ξ e.2)
            have hden : 0 < ξ e.1 - ξ e.2 := by linarith
            have ht₀_icc : t₀ ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith)⟩
            apply hu_not
            rw [segment_eq_image]
            refine ⟨t₀, ht₀_icc, ?_⟩
            dsimp only
            set q₀ := (1 - t₀) • e.1 + t₀ • e.2
            obtain ⟨hξ_q0, hη_q0⟩ := h_affine e.1 e.2 (1 - t₀) t₀ (by ring)
            have hξ_z : ξ q₀ = 0 := by
              dsimp only [q₀]; rw [hξ_q0]; dsimp only [t₀]; field_simp [hden.ne']; ring
            have hη_z : η q₀ = 0 := by
              dsimp only [q₀]; rw [hη_q0, ha_zero, hb_zero]; ring
            conv_lhs => rw [h_reconstruct q₀, hξ_z, hη_z]
            simp
          · rcases eq_or_lt_of_le ht0 with rfl | ht_pos
            · simp only [sub_zero, one_smul, zero_smul, add_zero] at hp_box
              linarith [hp_box.2.2.2.1, ha_gt1]
            · nlinarith only [hp_box.2.2.2.1, hξ_p, ht1, ht_pos, ha_gt1, hb_gt1]
        · left
          set d01 : ℝ := max (-ξ e.1) (ξ e.1 - 1)
          have hd01_pos : 0 < d01 := by
            rcases h_eta0_outside ha_not ha_zero with h1 | h2
            · exact lt_of_lt_of_le (by linarith : 0 < -ξ e.1) (le_max_left _ _)
            · exact lt_of_lt_of_le (by linarith : 0 < ξ e.1 - 1) (le_max_right _ _)
          set den : ℝ := |ξ e.2 - ξ e.1| + η e.2
          have hden_pos : 0 < den := by dsimp [den]; linarith [abs_nonneg (ξ e.2 - ξ e.1)]
          have hr_pos : 0 < (d01 * η e.2) / den := div_pos (mul_pos hd01_pos hb_pos) hden_pos
          have hσ_lt_r := sigma_lt_raw _ (h_in_bsegs _ (by simp [segBounds, d01, den])) hr_pos
          have hmul : σ * den < d01 * η e.2 := (lt_div_iff₀ hden_pos).mp hσ_lt_r
          rw [Set.eq_empty_iff_forall_notMem]
          rintro p ⟨hp_seg, hp_box⟩
          simp only [S_box, Set.mem_setOf_eq] at hp_box
          rw [segment_eq_image] at hp_seg
          rcases hp_seg with ⟨t, ⟨ht0, ht1⟩, rfl⟩
          dsimp only at *
          obtain ⟨hξ_p, hη_p⟩ := h_affine e.1 e.2 (1 - t) t (by ring)
          rw [ha_zero, mul_zero, zero_add] at hη_p
          have ht_eta : t * η e.2 ≤ σ := by linarith [hp_box.2.1]
          have hprod1 : (t * η e.2) * |ξ e.2 - ξ e.1| ≤ σ * |ξ e.2 - ξ e.1| :=
            mul_le_mul_of_nonneg_right ht_eta (abs_nonneg _)
          have h_den_exp : σ * den = σ * |ξ e.2 - ξ e.1| + σ * η e.2 := by dsimp [den]; ring
          have h_sig_b : 0 < σ * η e.2 := mul_pos hσ_pos hb_pos
          have hprod2 : (t * |ξ e.2 - ξ e.1|) * η e.2 < d01 * η e.2 := by
            have h_re : (t * |ξ e.2 - ξ e.1|) * η e.2 = (t * η e.2) * |ξ e.2 - ξ e.1| := by ring
            linarith
          have ht_abs : t * |ξ e.2 - ξ e.1| < d01 := by nlinarith only [hprod2, hb_pos]
          have hdiff_p : ξ ((1 - t) • e.1 + t • e.2) - ξ e.1 = t * (ξ e.2 - ξ e.1) := by
            rw [hξ_p]; ring
          have habs_p : |ξ ((1 - t) • e.1 + t • e.2) - ξ e.1| < d01 := by
            rw [hdiff_p, abs_mul, abs_of_nonneg ht0]
            exact ht_abs
          rcases h_eta0_outside ha_not ha_zero with ha_lt0 | ha_gt1
          · have hd01_eq : d01 = -ξ e.1 := max_eq_left (by linarith)
            rw [hd01_eq] at habs_p
            have hle := le_abs_self (ξ ((1 - t) • e.1 + t • e.2) - ξ e.1)
            linarith [hp_box.2.2.1]
          · have hd01_eq : d01 = ξ e.1 - 1 := max_eq_right (by linarith)
            rw [hd01_eq] at habs_p
            have hle := neg_le_abs (ξ ((1 - t) • e.1 + t • e.2) - ξ e.1)
            linarith [hp_box.2.2.2.1]
      · rcases lt_trichotomy (η e.2) 0 with hb_neg | hb_zero | hb_pos
        · exact h_opp_case (Or.inr ⟨hb_neg, ha_pos⟩)
        · left
          set d01 : ℝ := max (-ξ e.2) (ξ e.2 - 1)
          have hd01_pos : 0 < d01 := by
            rcases h_eta0_outside hb_not hb_zero with h1 | h2
            · exact lt_of_lt_of_le (by linarith : 0 < -ξ e.2) (le_max_left _ _)
            · exact lt_of_lt_of_le (by linarith : 0 < ξ e.2 - 1) (le_max_right _ _)
          set den : ℝ := |ξ e.1 - ξ e.2| + η e.1
          have hden_pos : 0 < den := by dsimp [den]; linarith [abs_nonneg (ξ e.1 - ξ e.2)]
          have hr_pos : 0 < (d01 * η e.1) / den := div_pos (mul_pos hd01_pos ha_pos) hden_pos
          have hσ_lt_r := sigma_lt_raw _ (h_in_bsegs _ (by simp [segBounds, d01, den])) hr_pos
          have hmul : σ * den < d01 * η e.1 := (lt_div_iff₀ hden_pos).mp hσ_lt_r
          rw [Set.eq_empty_iff_forall_notMem]
          rintro p ⟨hp_seg, hp_box⟩
          simp only [S_box, Set.mem_setOf_eq] at hp_box
          rw [segment_eq_image] at hp_seg
          rcases hp_seg with ⟨t, ⟨ht0, ht1⟩, rfl⟩
          dsimp only at *
          obtain ⟨hξ_p, hη_p⟩ := h_affine e.1 e.2 (1 - t) t (by ring)
          rw [hb_zero, mul_zero, add_zero] at hη_p
          have hs0 : 0 ≤ 1 - t := by linarith
          have hs_eta : (1 - t) * η e.1 ≤ σ := by linarith [hp_box.2.1]
          have hprod1 : ((1 - t) * η e.1) * |ξ e.1 - ξ e.2| ≤ σ * |ξ e.1 - ξ e.2| :=
            mul_le_mul_of_nonneg_right hs_eta (abs_nonneg _)
          have h_den_exp : σ * den = σ * |ξ e.1 - ξ e.2| + σ * η e.1 := by dsimp [den]; ring
          have h_sig_a : 0 < σ * η e.1 := mul_pos hσ_pos ha_pos
          have hprod2 : ((1 - t) * |ξ e.1 - ξ e.2|) * η e.1 < d01 * η e.1 := by
            have h_re : ((1 - t) * |ξ e.1 - ξ e.2|) * η e.1 = ((1 - t) * η e.1) * |ξ e.1 - ξ e.2| := by ring
            linarith
          have hs_abs : (1 - t) * |ξ e.1 - ξ e.2| < d01 := by nlinarith only [hprod2, ha_pos]
          have hdiff_p : ξ ((1 - t) • e.1 + t • e.2) - ξ e.2 = (1 - t) * (ξ e.1 - ξ e.2) := by
            rw [hξ_p]; ring
          have habs_p : |ξ ((1 - t) • e.1 + t • e.2) - ξ e.2| < d01 := by
            rw [hdiff_p, abs_mul, abs_of_nonneg hs0]
            exact hs_abs
          rcases h_eta0_outside hb_not hb_zero with hb_lt0 | hb_gt1
          · have hd01_eq : d01 = -ξ e.2 := max_eq_left (by linarith)
            rw [hd01_eq] at habs_p
            have hle := le_abs_self (ξ ((1 - t) • e.1 + t • e.2) - ξ e.2)
            linarith [hp_box.2.2.1]
          · have hd01_eq : d01 = ξ e.2 - 1 := max_eq_right (by linarith)
            rw [hd01_eq] at habs_p
            have hle := neg_le_abs (ξ ((1 - t) • e.1 + t • e.2) - ξ e.2)
            linarith [hp_box.2.2.2.1]
        · left
          have hmin_pos : 0 < min (η e.1) (η e.2) := lt_min ha_pos hb_pos
          have hσ_lt_min := sigma_lt_raw _ (h_in_bsegs _ (by simp [segBounds])) hmin_pos
          rw [Set.eq_empty_iff_forall_notMem]
          rintro p ⟨hp_seg, hp_box⟩
          simp only [S_box, Set.mem_setOf_eq] at hp_box
          rw [segment_eq_image] at hp_seg
          rcases hp_seg with ⟨t, ⟨ht0, ht1⟩, rfl⟩
          dsimp only at *
          obtain ⟨_, hη_p⟩ := h_affine e.1 e.2 (1 - t) t (by ring)
          have h1 : min (η e.1) (η e.2) ≤ η e.1 := min_le_left _ _
          have h2 : min (η e.1) (η e.2) ≤ η e.2 := min_le_right _ _
          nlinarith only [hp_box.2.1, hη_p, ht0, ht1, h1, h2, hσ_lt_min]

    refine ⟨hDet, hPrev, hNext, hPts_out, ?_, ?_, ?_, ?_⟩
    · intro e he hm_seg
      rcases hSeg_dichotomy e he with hemp | ⟨_, _, _, _, _, hm_not⟩
      · have hm_in_inter : m_star ∈ segment ℝ e.1 e.2 ∩ S_box :=
          ⟨hm_seg, hT2D_sub_box hm_in_T2D⟩
        rw [hemp] at hm_in_inter
        exact hm_in_inter
      · exact hm_not hm_seg
    · intro e he ⟨p, hp_seg, hp_tri⟩
      rcases hSeg_dichotomy e he with hemp | ⟨_, _, _, hq0, hup, _⟩
      · exfalso
        have hp_in : p ∈ segment ℝ e.1 e.2 ∩ S_box := ⟨hp_seg, hT2D_sub_box hp_tri⟩
        rw [hemp] at hp_in
        exact hp_in
      · exact ⟨⟨_, hq0⟩, hup⟩
    · intro e₁ he₁ e₂ he₂ hne
      rw [Set.disjoint_left]
      rintro p ⟨hp_seg1, hp_tri1⟩ ⟨hp_seg2, _⟩
      have hp_box := hT2D_sub_box hp_tri1
      rcases hSeg_dichotomy e₁ he₁ with hemp1 | ⟨hdiff1, _, _, hq0_1, _, _⟩
      · have hp_in : p ∈ segment ℝ e₁.1 e₁.2 ∩ S_box := ⟨hp_seg1, hp_box⟩
        rw [hemp1] at hp_in; exact hp_in
      rcases hSeg_dichotomy e₂ he₂ with hemp2 | ⟨hdiff2, _, _, hq0_2, _, _⟩
      · have hp_in : p ∈ segment ℝ e₂.1 e₂.2 ∩ S_box := ⟨hp_seg2, hp_box⟩
        rw [hemp2] at hp_in; exact hp_in
      have hξ0_ne : ξ₀ e₁ ≠ ξ₀ e₂ := by
        intro heq
        have h_disj := hSegs_disj e₁ he₁ e₂ he₂ hne
        rw [Set.disjoint_left] at h_disj
        rw [heq] at hq0_1
        exact h_disj hq0_1 hq0_2
      have hden_pos : 0 < |κ e₁| + |κ e₂| + 1 := by
        linarith [abs_nonneg (κ e₁), abs_nonneg (κ e₂)]
      have hr_pos : 0 < |ξ₀ e₁ - ξ₀ e₂| / (|κ e₁| + |κ e₂| + 1) :=
        div_pos (abs_sub_pos.mpr hξ0_ne) hden_pos
      have hr_mem : |ξ₀ e₁ - ξ₀ e₂| / (|κ e₁| + |κ e₂| + 1) ∈ rawBounds := by
        simp only [rawBounds, List.mem_append]
        exact Or.inr (List.mem_flatMap.mpr ⟨e₁, he₁, List.mem_map.mpr ⟨e₂, he₂, rfl⟩⟩)
      have hσ_lt_r := sigma_lt_raw _ hr_mem hr_pos
      have hmul : σ * (|κ e₁| + |κ e₂| + 1) < |ξ₀ e₁ - ξ₀ e₂| :=
        (lt_div_iff₀ hden_pos).mp hσ_lt_r
      simp only [S_box, Set.mem_setOf_eq] at hp_box
      have h1 := h_chord_line e₁ hdiff1 p hp_seg1
      have h2 := h_chord_line e₂ hdiff2 p hp_seg2
      have hdiff_eq : ξ₀ e₁ - ξ₀ e₂ = (κ e₂ - κ e₁) * η p := by linarith
      have habs_eq : |ξ₀ e₁ - ξ₀ e₂| = |κ e₂ - κ e₁| * η p := by
        rw [hdiff_eq, abs_mul, abs_of_nonneg hp_box.1]
      have habs_tri : |κ e₂ - κ e₁| ≤ |κ e₁| + |κ e₂| := by
        have h := abs_sub (κ e₂) (κ e₁)
        linarith
      have hprod_le : |κ e₂ - κ e₁| * η p ≤ (|κ e₁| + |κ e₂|) * σ := by
        calc |κ e₂ - κ e₁| * η p ≤ (|κ e₁| + |κ e₂|) * η p :=
              mul_le_mul_of_nonneg_right habs_tri hp_box.1
          _ ≤ (|κ e₁| + |κ e₂|) * σ :=
              mul_le_mul_of_nonneg_left hp_box.2.1 (by linarith [abs_nonneg (κ e₁), abs_nonneg (κ e₂)])
      have h_exp2 : σ * (|κ e₁| + |κ e₂| + 1) = (|κ e₁| + |κ e₂|) * σ + σ := by ring
      linarith
    · intro w hw hw_ne
      have hw_sq_pos : 0 < w.1 ^ 2 + w.2 ^ 2 := by
        by_contra hle
        have hw1 : w.1 = 0 := by nlinarith only [hle, sq_nonneg w.1, sq_nonneg w.2]
        have hw2 : w.2 = 0 := by nlinarith only [hle, sq_nonneg w.1, sq_nonneg w.2]
        exact hw_ne (Prod.ext hw1 hw2)
      have h_pyth : (det2D w d) ^ 2 + (det2D w n_perp) ^ 2 = (w.1 ^ 2 + w.2 ^ 2) * L2 := by
        dsimp [det2D, n_perp, L2]
        ring
      have h_det_um : det2D w (m_star - u_star) = ξ_M * det2D w d + σ * det2D w n_perp := by
        rw [hm_star_eq]
        dsimp [det2D]
        ring
      have h_det_mv : det2D w (v_star - m_star) = (1 - ξ_M) * det2D w d - σ * det2D w n_perp := by
        rw [hm_star_eq]
        dsimp [det2D, d]
        ring
      by_cases h_wn : det2D w n_perp = 0
      · have h_wd_ne : det2D w d ≠ 0 := by
          intro h_wd
          rw [h_wd, h_wn] at h_pyth
          have hpos_rhs : 0 < (w.1 ^ 2 + w.2 ^ 2) * L2 := mul_pos hw_sq_pos hL2_pos
          linarith
        rw [h_det_um, h_det_mv, h_wn, mul_zero, add_zero, sub_zero]
        exact ⟨mul_ne_zero (by linarith) h_wd_ne, mul_ne_zero (by linarith) h_wd_ne⟩
      · refine ⟨?_, ?_⟩
        · intro h0
          rw [h_det_um] at h0
          apply hσ_not
          dsimp only [badSigma]
          refine List.mem_flatMap.mpr ⟨w, hw, List.mem_cons.mpr (Or.inl ?_)⟩
          exact ((div_eq_iff h_wn).mpr (by linarith)).symm
        · intro h0
          rw [h_det_mv] at h0
          apply hσ_not
          dsimp only [badSigma]
          refine List.mem_flatMap.mpr ⟨w, hw, List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr ?_))⟩
          exact ((div_eq_iff h_wn).mpr (by linarith)).symm

  
  have h_upgrade : ∀ (X : List (List R3)) (c_0 : Fin X.length)
      (W_prev U_s M_s V_s : R3) (P_suf : List R3),
      IsRegularPolygonalLink X →
      1 ≤ P_suf.length →
      X[c_0.val]'c_0.isLt = [W_prev, U_s, V_s] ++ P_suf →
      let P_new := [W_prev, U_s, M_s, V_s] ++ P_suf
      let T2D := triHull2D (projXY U_s, projXY M_s, projXY V_s)
      let T3D := convexHull ℝ ({U_s, M_s, V_s} : Set R3)
      det2XY U_s M_s V_s ≠ 0 →
      segment ℝ (projXY W_prev) (projXY U_s) ∩ T2D = {projXY U_s} →
      segment ℝ (projXY V_s) (projXY (P_suf.getD 0 0)) ∩ T2D = {projXY V_s} →
      (∀ c : Fin X.length, c ≠ c_0 → polyEdgeMid2D (X[c.val]'c.isLt) 0 ∉ T2D) →
      (∀ c < X.length, ∀ k < (X.getD c []).length,
        (c, k) ≠ (c_0.val, 1) → (c, k) ≠ (c_0.val, 2) →
        projXY ((X.getD c []).getD k 0) ∉ T2D) →
      (∀ c k, IsNonIncBgEdgeIdx X c_0 1 c k → projXY M_s ∉ polyEdgeSeg2D X c k) →
      (∀ c k, IsNonIncBgEdgeIdx X c_0 1 c k → (polyEdgeSeg2D X c k ∩ T2D).Nonempty →
        (polyEdgeSeg2D X c k ∩ openSegment ℝ (projXY U_s) (projXY V_s)).Nonempty ∧
        (polyEdgeSeg2D X c k ∩
          (openSegment ℝ (projXY U_s) (projXY M_s) ∪
           openSegment ℝ (projXY M_s) (projXY V_s))).Nonempty) →
      (∀ c₁ k₁ c₂ k₂,
        IsNonIncBgEdgeIdx X c_0 1 c₁ k₁ →
        IsNonIncBgEdgeIdx X c_0 1 c₂ k₂ →
        (c₁, k₁) ≠ (c₂, k₂) →
        Disjoint (polyEdgeSeg2D X c₁ k₁ ∩ T2D) (polyEdgeSeg2D X c₂ k₂ ∩ T2D)) →
      (∀ c < X.length, ∀ k < (X.getD c []).length,
        let P := X.getD c []
        let w := projXY (P.getD ((k + 1) % P.length) 0) - projXY (P.getD k 0)
        det2D w (projXY M_s - projXY U_s) ≠ 0 ∧ det2D w (projXY V_s - projXY M_s) ≠ 0) →
      plPolyImage (X[c_0.val]'c_0.isLt) ∩ T3D = segment ℝ U_s V_s →
      (∀ j : Fin X.length, j ≠ c_0 → Disjoint (plPolyImage (X[j.val]'j.isLt)) T3D) →
      IsEmbeddedPolygonalLink (X.set c_0.val P_new) →
      IsRegularPolygonalLink (X.set c_0.val P_new) ∧
      AtomicRegularStep X (X.set c_0.val P_new) := by
    intro X c_0 W_prev U_s M_s V_s P_suf hReg hPsuf_len hX_c0
    dsimp only
    intro hDet hPrev hNext hMid_T2D hG1 hMs_not_seg hG2 hG3 hDirs hInt3D hDisj3D hEmbY

    set P_old : List R3 := [W_prev, U_s, V_s] ++ P_suf
    set P_new : List R3 := [W_prev, U_s, M_s, V_s] ++ P_suf
    set Y : List (List R3) := X.set c_0.val P_new
    set u_star : ℝ × ℝ := projXY U_s
    set m_star : ℝ × ℝ := projXY M_s
    set v_star : ℝ × ℝ := projXY V_s
    set w_prev : ℝ × ℝ := projXY W_prev
    set w_next : ℝ × ℝ := projXY (P_suf.getD 0 0)
    set T2D : Set (ℝ × ℝ) := triHull2D (u_star, m_star, v_star)

    have hY_len : Y.length = X.length := List.length_set
    have hX_getD_c0 : X.getD c_0.val [] = P_old := by
      rw [getD_nil_eq X c_0.val c_0.isLt, hX_c0]
    have hY_getD_c0 : Y.getD c_0.val [] = P_new := by
      rw [getD_nil_eq Y c_0.val (by rw [hY_len]; exact c_0.isLt)]
      simp [Y]
    have hY_getD_ne : ∀ c < X.length, c ≠ c_0.val → Y.getD c [] = X.getD c [] := by
      intro c hc hne
      rw [getD_nil_eq Y c (by rw [hY_len]; exact hc), getD_nil_eq X c hc]
      simp [Y, List.getElem_set_ne (Ne.symm hne)]

    have hP_old_len : P_old.length = 3 + P_suf.length := by simp [P_old]; omega
    have hP_new_len : P_new.length = 4 + P_suf.length := by simp [P_new]; omega
    have hComp_len_X : ∀ c < X.length, 3 ≤ (X.getD c []).length := by
      intro c hc
      rw [getD_nil_eq X c hc]
      exact (hReg.1.2.1 (X[c]'hc) (List.getElem_mem hc)).1

    have hNonVert_X : ∀ c < X.length, ∀ k < (X.getD c []).length,
        let P := X.getD c []
        projXY (P.getD ((k + 1) % P.length) 0) ≠ projXY (P.getD k 0) := by
      intro c hc k hk
      dsimp only
      rw [getD_nil_eq X c hc] at hk ⊢
      have hnv := hReg.2.1 (X[c]'hc) (List.getElem_mem hc) ⟨k, hk⟩
      simpa only [getElem_eq_getD_zero] using hnv

    have hEdge_inj_X : ∀ c < X.length, ∀ k < (X.getD c []).length, ∀ α₁ α₂ : ℝ,
        let P := X.getD c []
        (1 - α₁) • projXY (P.getD k 0) + α₁ • projXY (P.getD ((k + 1) % P.length) 0) =
          (1 - α₂) • projXY (P.getD k 0) + α₂ • projXY (P.getD ((k + 1) % P.length) 0) →
        α₁ = α₂ := by
      intro c hc k hk α₁ α₂
      dsimp only
      intro heq
      set P := X.getD c []
      set a := projXY (P.getD k 0)
      set b := projXY (P.getD ((k + 1) % P.length) 0)
      have hba : b ≠ a := hNonVert_X c hc k hk
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
      by_contra hne_α
      apply hba
      have hd_ne : α₁ - α₂ ≠ 0 := sub_ne_zero.mpr hne_α
      ext
      · exact sub_eq_zero.mp (mul_left_cancel₀ hd_ne (by linarith))
      · exact sub_eq_zero.mp (mul_left_cancel₀ hd_ne (by linarith))

    have hVertAvoid_X : ∀ c₁ (hc₁ : c₁ < X.length) k₁ (_ : k₁ < (X.getD c₁ []).length)
        c₂ (hc₂ : c₂ < X.length) s,
        s ∈ Set.Ico (0 : ℝ) ((X.getD c₂ []).length : ℝ) →
        projXY ((X.getD c₁ []).getD k₁ 0) = projXY (plCurve (X.getD c₂ []) s) →
        c₁ = c₂ ∧ s = (k₁ : ℝ) := by
      intro c₁ hc₁ k₁ hk₁ c₂ hc₂ s hs hxy
      rw [getD_nil_eq X c₁ hc₁] at hk₁ hxy
      rw [getD_nil_eq X c₂ hc₂] at hs hxy
      rw [← getElem_eq_getD_zero (X[c₁]'hc₁) k₁ hk₁] at hxy
      obtain ⟨hc_eq, hs_eq⟩ := hReg.2.2.1 ⟨c₁, hc₁⟩ ⟨k₁, hk₁⟩ ⟨c₂, hc₂⟩ s hs hxy
      exact ⟨congrArg Fin.val hc_eq, hs_eq⟩

    have hTrans_X : ∀ c₁ (hc₁ : c₁ < X.length) c₂ (hc₂ : c₂ < X.length)
        k₁ (_ : k₁ < (X.getD c₁ []).length) k₂ (_ : k₂ < (X.getD c₂ []).length)
        s₁ (_ : s₁ ∈ Set.Ioo (k₁ : ℝ) ((k₁ : ℝ) + 1))
        s₂ (_ : s₂ ∈ Set.Ioo (k₂ : ℝ) ((k₂ : ℝ) + 1)),
        (c₁, s₁) ≠ (c₂, s₂) →
        projXY (plCurve (X.getD c₁ []) s₁) = projXY (plCurve (X.getD c₂ []) s₂) →
        let P₁ := X.getD c₁ []
        let P₂ := X.getD c₂ []
        let w₁ := projXY (P₁.getD ((k₁ + 1) % P₁.length) 0) - projXY (P₁.getD k₁ 0)
        let w₂ := projXY (P₂.getD ((k₂ + 1) % P₂.length) 0) - projXY (P₂.getD k₂ 0)
        w₁.1 * w₂.2 - w₁.2 * w₂.1 ≠ 0 ∧
        (∀ c₃ (hc₃ : c₃ < X.length) s₃,
          s₃ ∈ Set.Ico (0 : ℝ) ((X.getD c₃ []).length : ℝ) →
          projXY (plCurve (X.getD c₃ []) s₃) = projXY (plCurve P₁ s₁) →
          (c₃ = c₁ ∧ s₃ = s₁) ∨ (c₃ = c₂ ∧ s₃ = s₂)) := by
      intro c₁ hc₁ c₂ hc₂ k₁ hk₁ k₂ hk₂ s₁ hs₁ s₂ hs₂ hne hxy
      dsimp only
      rw [getD_nil_eq X c₁ hc₁] at hk₁ hxy ⊢
      rw [getD_nil_eq X c₂ hc₂] at hk₂ hxy ⊢
      obtain ⟨hdet, h3⟩ := hReg.2.2.2 ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ s₁ hs₁ s₂ hs₂ hne hxy
      refine ⟨by simpa only [getElem_eq_getD_zero] using hdet, ?_⟩
      intro c₃ hc₃ s₃ hs₃ hxy₃
      rw [getD_nil_eq X c₃ hc₃] at hs₃ hxy₃
      rcases h3 ⟨c₃, hc₃⟩ s₃ hs₃ hxy₃ with ⟨heq, hs_eq⟩ | ⟨heq, hs_eq⟩
      · exact Or.inl ⟨congrArg Fin.val heq, hs_eq⟩
      · exact Or.inr ⟨congrArg Fin.val heq, hs_eq⟩

    set d₁ : ℝ × ℝ := m_star - u_star
    set d₂ : ℝ × ℝ := v_star - u_star
    have hDet_d : det2D d₁ d₂ ≠ 0 := hDet

    have coord_unique : ∀ x₁ y₁ x₂ y₂ : ℝ,
        u_star + x₁ • d₁ + y₁ • d₂ = u_star + x₂ • d₁ + y₂ • d₂ →
        x₁ = x₂ ∧ y₁ = y₂ := by
      intro x₁ y₁ x₂ y₂ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
      have hx : (x₁ - x₂) * det2D d₁ d₂ = 0 := by
        dsimp [det2D]; linear_combination d₂.2 * h1 - d₂.1 * h2
      have hy : (y₁ - y₂) * det2D d₁ d₂ = 0 := by
        dsimp [det2D]; linear_combination -d₁.2 * h1 + d₁.1 * h2
      exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hDet_d),
             sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_right hDet_d)⟩

    have hu_b : u_star = u_star + (0 : ℝ) • d₁ + (0 : ℝ) • d₂ := by ext <;> simp
    have hm_b : m_star = u_star + (1 : ℝ) • d₁ + (0 : ℝ) • d₂ := by ext <;> (dsimp [d₁]; ring)
    have hv_b : v_star = u_star + (0 : ℝ) • d₁ + (1 : ℝ) • d₂ := by ext <;> (dsimp [d₂]; ring)
    have hum_b : ∀ α : ℝ, (1 - α) • u_star + α • m_star = u_star + α • d₁ + (0 : ℝ) • d₂ := by
      intro α; ext <;> (dsimp [d₁]; ring)
    have hmv_b : ∀ α : ℝ, (1 - α) • m_star + α • v_star = u_star + (1 - α) • d₁ + α • d₂ := by
      intro α; ext <;> (dsimp [d₁, d₂]; ring)

    have hm_ne_u : m_star ≠ u_star := by
      intro h
      have h01 := (coord_unique 1 0 0 0 (hm_b.symm.trans (h.trans hu_b))).1
      norm_num at h01

    have hv_ne_m : v_star ≠ m_star := by
      intro h
      have h01 := (coord_unique 0 1 1 0 (hv_b.symm.trans (h.trans hm_b))).1
      norm_num at h01

    have hu_in_T2D : u_star ∈ T2D :=
      subset_convexHull ℝ ({u_star, m_star, v_star} : Set (ℝ × ℝ)) (by simp)
    have hm_in_T2D : m_star ∈ T2D :=
      subset_convexHull ℝ ({u_star, m_star, v_star} : Set (ℝ × ℝ)) (by simp)
    have hv_in_T2D : v_star ∈ T2D :=
      subset_convexHull ℝ ({u_star, m_star, v_star} : Set (ℝ × ℝ)) (by simp)
    have hum_in_T2D : ∀ α ∈ Set.Icc (0 : ℝ) 1, (1 - α) • u_star + α • m_star ∈ T2D := by
      intro α hα
      apply (convex_convexHull ℝ ({u_star, m_star, v_star} : Set (ℝ × ℝ))).segment_subset
        hu_in_T2D hm_in_T2D
      rw [segment_eq_image]
      exact ⟨α, hα, rfl⟩
    have hmv_in_T2D : ∀ α ∈ Set.Icc (0 : ℝ) 1, (1 - α) • m_star + α • v_star ∈ T2D := by
      intro α hα
      apply (convex_convexHull ℝ ({u_star, m_star, v_star} : Set (ℝ × ℝ))).segment_subset
        hm_in_T2D hv_in_T2D
      rw [segment_eq_image]
      exact ⟨α, hα, rfl⟩

    let shiftIdx : ℕ → ℕ → ℕ := fun c k => if c = c_0.val ∧ 2 ≤ k then k + 1 else k

    have hPnew_shift : ∀ m : ℕ, 2 ≤ m → P_new.getD (m + 1) 0 = P_old.getD m 0 := by
      intro m hm
      by_cases hm2 : m = 2
      · subst hm2; rfl
      · obtain ⟨r, rfl⟩ : ∃ r, m = r + 3 := ⟨m - 3, by omega⟩
        rfl

    have vert_cases : ∀ c < X.length, ∀ k₂ < (Y.getD c []).length,
        (c = c_0.val ∧ k₂ = 2 ∧ (Y.getD c []).getD k₂ 0 = M_s) ∨
        (∃ k₀ < (X.getD c []).length,
          k₂ = shiftIdx c k₀ ∧ (Y.getD c []).getD k₂ 0 = (X.getD c []).getD k₀ 0) := by
      intro c hc k₂ hk₂
      by_cases hcc : c = c_0.val
      · subst c
        rw [hY_getD_c0] at hk₂
        rw [hY_getD_c0, hX_getD_c0]
        by_cases hk0 : k₂ = 0
        · subst hk0; right; exact ⟨0, by omega, by simp [shiftIdx], rfl⟩
        · by_cases hk1 : k₂ = 1
          · subst hk1; right; exact ⟨1, by omega, by simp [shiftIdx], rfl⟩
          · by_cases hk2_eq : k₂ = 2
            · subst hk2_eq; left; exact ⟨rfl, rfl, rfl⟩
            · right
              refine ⟨k₂ - 1, by omega, by dsimp [shiftIdx]; rw [if_pos ⟨rfl, by omega⟩]; omega, ?_⟩
              have hsub : k₂ = (k₂ - 1) + 1 := by omega
              conv_lhs => rw [hsub]
              exact hPnew_shift (k₂ - 1) (by omega)
      · right
        rw [hY_getD_ne c hc hcc] at hk₂ ⊢
        exact ⟨k₂, hk₂, by simp [shiftIdx, hcc], rfl⟩

    have kept_edge_spec : ∀ c < X.length, ∀ k₀ < (X.getD c []).length,
        (c, k₀) ≠ (c_0.val, 1) →
        let k' := shiftIdx c k₀
        let PY := Y.getD c []
        let PX := X.getD c []
        k' < PY.length ∧
        PY.getD k' 0 = PX.getD k₀ 0 ∧
        PY.getD ((k' + 1) % PY.length) 0 = PX.getD ((k₀ + 1) % PX.length) 0 ∧
        (∀ α ∈ Set.Ico (0 : ℝ) 1,
          plCurve PY ((k' : ℝ) + α) = plCurve PX ((k₀ : ℝ) + α)) := by
      intro c hc k₀ hk₀ hne1
      dsimp only
      by_cases hcc : c = c_0.val
      · subst c
        have hk0_ne1 : k₀ ≠ 1 := fun h => hne1 (Prod.ext rfl h)
        rw [hX_getD_c0] at hk₀
        rw [hY_getD_c0, hX_getD_c0]
        by_cases hk0_z : k₀ = 0
        · subst hk0_z
          have hsh : shiftIdx c_0.val 0 = 0 := by simp [shiftIdx]
          rw [hsh]
          have hmY : (0 + 1) % P_new.length = 1 := Nat.mod_eq_of_lt (by omega)
          have hmX : (0 + 1) % P_old.length = 1 := Nat.mod_eq_of_lt (by omega)
          refine ⟨by omega, rfl, by rw [hmY, hmX]; rfl, ?_⟩
          intro α hα
          rw [(plCurve_seg P_new 0 (by omega) α hα).2,
              (plCurve_seg P_old 0 (by omega) α hα).2, hmY, hmX]
          rfl
        · have hk0_ge2 : 2 ≤ k₀ := by omega
          have hsh : shiftIdx c_0.val k₀ = k₀ + 1 := by simp [shiftIdx, hk0_ge2]
          rw [hsh]
          have hk'_lt : k₀ + 1 < P_new.length := by omega
          have hv1 : P_new.getD (k₀ + 1) 0 = P_old.getD k₀ 0 := hPnew_shift k₀ hk0_ge2
          have hv2 : P_new.getD ((k₀ + 1 + 1) % P_new.length) 0 =
              P_old.getD ((k₀ + 1) % P_old.length) 0 := by
            by_cases hlast : k₀ + 1 < P_old.length
            · rw [Nat.mod_eq_of_lt (by omega : k₀ + 1 + 1 < P_new.length),
                  Nat.mod_eq_of_lt hlast]
              exact hPnew_shift (k₀ + 1) (by omega)
            · have hkeq : k₀ + 1 = P_old.length := by omega
              have hkeqY : P_old.length + 1 = P_new.length := by omega
              rw [hkeq, hkeqY, Nat.mod_self, Nat.mod_self]
              rfl
          refine ⟨hk'_lt, hv1, hv2, ?_⟩
          intro α hα
          rw [(plCurve_seg P_new (k₀ + 1) hk'_lt α hα).2,
              (plCurve_seg P_old k₀ hk₀ α hα).2, hv1, hv2]
      · have hsh : shiftIdx c k₀ = k₀ := by simp [shiftIdx, hcc]
        rw [hsh, hY_getD_ne c hc hcc]
        exact ⟨hk₀, rfl, rfl, fun _ _ => rfl⟩

    have edge_cases : ∀ c < X.length, ∀ k₂ < (Y.getD c []).length,
        (c = c_0.val ∧ k₂ = 1) ∨
        (c = c_0.val ∧ k₂ = 2) ∨
        (∃ k₀ < (X.getD c []).length, (c, k₀) ≠ (c_0.val, 1) ∧ k₂ = shiftIdx c k₀) := by
      intro c hc k₂ hk₂
      by_cases hcc : c = c_0.val
      · subst c
        rw [hY_getD_c0] at hk₂
        rw [hX_getD_c0]
        by_cases hk1 : k₂ = 1
        · exact Or.inl ⟨rfl, hk1⟩
        · by_cases hk2 : k₂ = 2
          · exact Or.inr (Or.inl ⟨rfl, hk2⟩)
          · right; right
            by_cases hk0 : k₂ = 0
            · subst hk0
              refine ⟨0, by omega, ?_, ?_⟩
              · intro h; cases h
              · simp [shiftIdx]
            · refine ⟨k₂ - 1, by omega, ?_, ?_⟩
              · intro h
                have : k₂ - 1 = 1 := (Prod.mk.inj h).2
                omega
              · dsimp [shiftIdx]
                rw [if_pos ⟨rfl, by omega⟩]
                omega
      · right; right
        rw [hY_getD_ne c hc hcc] at hk₂
        exact ⟨k₂, hk₂, fun h => hcc (Prod.mk.inj h).1, by simp [shiftIdx, hcc]⟩

    have new_left_curve : ∀ α ∈ Set.Ico (0 : ℝ) 1,
        projXY (plCurve (Y.getD c_0.val []) (((1 : ℕ) : ℝ) + α)) =
          (1 - α) • u_star + α • m_star := by
      intro α hα
      rw [hY_getD_c0, (plCurve_seg P_new 1 (by omega) α hα).2,
          Nat.mod_eq_of_lt (by omega : 2 < P_new.length)]
      change projXY ((1 - α) • U_s + α • M_s) = (1 - α) • u_star + α • m_star
      rw [projXY_add, projXY_smul, projXY_smul]

    have new_right_curve : ∀ α ∈ Set.Ico (0 : ℝ) 1,
        projXY (plCurve (Y.getD c_0.val []) (((2 : ℕ) : ℝ) + α)) =
          (1 - α) • m_star + α • v_star := by
      intro α hα
      rw [hY_getD_c0, (plCurve_seg P_new 2 (by omega) α hα).2,
          Nat.mod_eq_of_lt (by omega : 3 < P_new.length)]
      change projXY ((1 - α) • M_s + α • V_s) = (1 - α) • m_star + α • v_star
      rw [projXY_add, projXY_smul, projXY_smul]

    have hPrev_seg : polyEdgeSeg2D X c_0.val 0 = segment ℝ w_prev u_star := by
      unfold polyEdgeSeg2D
      dsimp only
      rw [hX_getD_c0, Nat.mod_eq_of_lt (by omega : 1 < P_old.length)]
      rfl

    have hNext_seg : polyEdgeSeg2D X c_0.val 2 = segment ℝ v_star w_next := by
      unfold polyEdgeSeg2D
      dsimp only
      rw [hX_getD_c0, Nat.mod_eq_of_lt (by omega : 3 < P_old.length)]
      rfl

    have kept_hit_T2D_is_noninc : ∀ c < X.length, ∀ k₀ < (X.getD c []).length,
        (c, k₀) ≠ (c_0.val, 1) → ∀ β ∈ Set.Ioo (0 : ℝ) 1,
        projXY (plCurve (X.getD c []) ((k₀ : ℝ) + β)) ∈ T2D →
        IsNonIncBgEdgeIdx X c_0 1 c k₀ := by
      intro c hc k₀ hk₀ hne1 β ⟨hβ0, hβ1⟩ h_in
      obtain ⟨hs_mem, hs_curve⟩ := plCurve_seg (X.getD c []) k₀ hk₀ β ⟨hβ0.le, hβ1⟩
      set pt := projXY (plCurve (X.getD c []) ((k₀ : ℝ) + β))
      have hpt_seg : pt ∈ polyEdgeSeg2D X c k₀ := by
        dsimp only [pt, polyEdgeSeg2D]
        rw [hs_curve, projXY_add, projXY_smul, projXY_smul, segment_eq_image]
        exact ⟨β, ⟨hβ0.le, hβ1.le⟩, rfl⟩
      have hpt_ne_u : pt ≠ u_star := by
        intro heq
        have hxy : projXY ((X.getD c_0.val []).getD 1 0) = pt := by
          rw [hX_getD_c0]; exact heq.symm
        have hs_eq := (hVertAvoid_X c_0.val c_0.isLt 1 (by rw [hX_getD_c0]; omega)
          c hc ((k₀ : ℝ) + β) hs_mem hxy).2
        have h1 : (k₀ : ℝ) + β = ((1 : ℕ) : ℝ) + 0 := by simpa using hs_eq
        have hβ_z := (nat_eq_of_add_ico ⟨hβ0.le, hβ1⟩ ⟨le_rfl, zero_lt_one⟩ h1).2
        linarith
      have hpt_ne_v : pt ≠ v_star := by
        intro heq
        have hxy : projXY ((X.getD c_0.val []).getD 2 0) = pt := by
          rw [hX_getD_c0]; exact heq.symm
        have hs_eq := (hVertAvoid_X c_0.val c_0.isLt 2 (by rw [hX_getD_c0]; omega)
          c hc ((k₀ : ℝ) + β) hs_mem hxy).2
        have h2 : (k₀ : ℝ) + β = ((2 : ℕ) : ℝ) + 0 := by simpa using hs_eq
        have hβ_z := (nat_eq_of_add_ico ⟨hβ0.le, hβ1⟩ ⟨le_rfl, zero_lt_one⟩ h2).2
        linarith
      refine ⟨hc, hk₀, ?_, hne1, ?_⟩
      · intro heq0
        have hc_eq : c = c_0.val := (Prod.mk.inj heq0).1
        have hk_eq : k₀ = 0 := (Prod.mk.inj heq0).2
        subst hc_eq; subst hk_eq
        rw [hPrev_seg] at hpt_seg
        have hmem_inter : pt ∈ segment ℝ w_prev u_star ∩ T2D := ⟨hpt_seg, h_in⟩
        rw [hPrev, Set.mem_singleton_iff] at hmem_inter
        exact hpt_ne_u hmem_inter
      · intro heq2
        have hc_eq : c = c_0.val := (Prod.mk.inj heq2).1
        have hk_eq : k₀ = 2 := (Prod.mk.inj heq2).2
        subst hc_eq; subst hk_eq
        rw [hNext_seg] at hpt_seg
        have hmem_inter : pt ∈ segment ℝ v_star w_next ∩ T2D := ⟨hpt_seg, h_in⟩
        rw [hNext, Set.mem_singleton_iff] at hmem_inter
        exact hpt_ne_v hmem_inter

    have hVertAvoid_Y_nat : ∀ c₁ < X.length, ∀ k₁ < (Y.getD c₁ []).length,
        ∀ c₂ < X.length, ∀ s ∈ Set.Ico (0 : ℝ) ((Y.getD c₂ []).length : ℝ),
        projXY ((Y.getD c₁ []).getD k₁ 0) = projXY (plCurve (Y.getD c₂ []) s) →
        c₁ = c₂ ∧ s = (k₁ : ℝ) := by
      intro c₁ hc₁ k₁ hk₁ c₂ hc₂ s hs hxy
      obtain ⟨ke, hke_lt, α, hα_ico, rfl, h_curve⟩ := plCurve_decomp (Y.getD c₂ []) s hs
      rcases vert_cases c₁ hc₁ k₁ hk₁ with ⟨rfl, rfl, hv_ms⟩ | ⟨kv0, hkv0_lt, hk1_eq, hv_old⟩
      · rw [hv_ms] at hxy
        change m_star = projXY (plCurve (Y.getD c₂ []) ((ke : ℝ) + α)) at hxy
        rcases edge_cases c₂ hc₂ ke hke_lt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨ke0, hke0_lt, hne1, hke_eq⟩
        · rw [new_left_curve α hα_ico] at hxy
          have hα1 := (coord_unique 1 0 α 0 (hm_b.symm.trans (hxy.trans (hum_b α)))).1
          linarith [hα_ico.2]
        · rw [new_right_curve α hα_ico] at hxy
          have hα0 := (coord_unique 1 0 (1 - α) α (hm_b.symm.trans (hxy.trans (hmv_b α)))).2
          exact ⟨rfl, by rw [← hα0]; norm_num⟩
        · obtain ⟨_, _, _, hkept_c⟩ := kept_edge_spec c₂ hc₂ ke0 hke0_lt hne1
          rw [hke_eq, hkept_c α hα_ico,
              (plCurve_seg (X.getD c₂ []) ke0 hke0_lt α hα_ico).2,
              projXY_add, projXY_smul, projXY_smul] at hxy
          have hm_seg : m_star ∈ polyEdgeSeg2D X c₂ ke0 := by
            unfold polyEdgeSeg2D
            rw [segment_eq_image]
            exact ⟨α, ⟨hα_ico.1, hα_ico.2.le⟩, hxy.symm⟩
          by_cases heq0 : (c₂, ke0) = (c_0.val, 0)
          · have hc_eq : c₂ = c_0.val := (Prod.mk.inj heq0).1
            have hk_eq : ke0 = 0 := (Prod.mk.inj heq0).2
            subst hc_eq; subst hk_eq
            rw [hPrev_seg] at hm_seg
            have h_in : m_star ∈ segment ℝ w_prev u_star ∩ T2D := ⟨hm_seg, hm_in_T2D⟩
            rw [hPrev, Set.mem_singleton_iff] at h_in
            exact False.elim (hm_ne_u h_in)
          · by_cases heq2 : (c₂, ke0) = (c_0.val, 2)
            · have hc_eq : c₂ = c_0.val := (Prod.mk.inj heq2).1
              have hk_eq : ke0 = 2 := (Prod.mk.inj heq2).2
              subst hc_eq; subst hk_eq
              rw [hNext_seg] at hm_seg
              have h_in : m_star ∈ segment ℝ v_star w_next ∩ T2D := ⟨hm_seg, hm_in_T2D⟩
              rw [hNext, Set.mem_singleton_iff] at h_in
              exact False.elim (hv_ne_m h_in.symm)
            · exact False.elim (hMs_not_seg c₂ ke0 ⟨hc₂, hke0_lt, heq0, hne1, heq2⟩ hm_seg)
      · rw [hv_old] at hxy
        rcases edge_cases c₂ hc₂ ke hke_lt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨ke0, hke0_lt, hne1, hke_eq⟩
        · rw [new_left_curve α hα_ico] at hxy
          have hv_in : projXY ((X.getD c₁ []).getD kv0 0) ∈ T2D :=
            hxy.symm ▸ hum_in_T2D α ⟨hα_ico.1, hα_ico.2.le⟩
          by_cases h_u1 : (c₁, kv0) = (c_0.val, 1)
          · have hc_eq : c₁ = c_0.val := (Prod.mk.inj h_u1).1
            have hk_eq : kv0 = 1 := (Prod.mk.inj h_u1).2
            subst hc_eq; subst hk_eq
            have hvu : projXY ((X.getD c_0.val []).getD 1 0) = u_star := by rw [hX_getD_c0]; rfl
            rw [hvu] at hxy
            have hα0 := (coord_unique 0 0 α 0 (hu_b.symm.trans (hxy.trans (hum_b α)))).1
            have hk1_val : k₁ = 1 := by simp [hk1_eq, shiftIdx]
            exact ⟨rfl, by rw [hk1_val, ← hα0]; norm_num⟩
          · by_cases h_v2 : (c₁, kv0) = (c_0.val, 2)
            · have hc_eq : c₁ = c_0.val := (Prod.mk.inj h_v2).1
              have hk_eq : kv0 = 2 := (Prod.mk.inj h_v2).2
              subst hc_eq; subst hk_eq
              have hvv : projXY ((X.getD c_0.val []).getD 2 0) = v_star := by rw [hX_getD_c0]; rfl
              rw [hvv] at hxy
              have h01 := (coord_unique 0 1 α 0 (hv_b.symm.trans (hxy.trans (hum_b α)))).2
              norm_num at h01
            · exact False.elim (hG1 c₁ hc₁ kv0 hkv0_lt h_u1 h_v2 hv_in)
        · rw [new_right_curve α hα_ico] at hxy
          have hv_in : projXY ((X.getD c₁ []).getD kv0 0) ∈ T2D :=
            hxy.symm ▸ hmv_in_T2D α ⟨hα_ico.1, hα_ico.2.le⟩
          by_cases h_u1 : (c₁, kv0) = (c_0.val, 1)
          · have hc_eq : c₁ = c_0.val := (Prod.mk.inj h_u1).1
            have hk_eq : kv0 = 1 := (Prod.mk.inj h_u1).2
            subst hc_eq; subst hk_eq
            have hvu : projXY ((X.getD c_0.val []).getD 1 0) = u_star := by rw [hX_getD_c0]; rfl
            rw [hvu] at hxy
            obtain ⟨hc1, hc2⟩ := coord_unique 0 0 (1 - α) α (hu_b.symm.trans (hxy.trans (hmv_b α)))
            linarith
          · by_cases h_v2 : (c₁, kv0) = (c_0.val, 2)
            · have hc_eq : c₁ = c_0.val := (Prod.mk.inj h_v2).1
              have hk_eq : kv0 = 2 := (Prod.mk.inj h_v2).2
              subst hc_eq; subst hk_eq
              have hvv : projXY ((X.getD c_0.val []).getD 2 0) = v_star := by rw [hX_getD_c0]; rfl
              rw [hvv] at hxy
              have hα1 := (coord_unique 0 1 (1 - α) α (hv_b.symm.trans (hxy.trans (hmv_b α)))).2
              linarith [hα_ico.2]
            · exact False.elim (hG1 c₁ hc₁ kv0 hkv0_lt h_u1 h_v2 hv_in)
        · obtain ⟨_, _, _, hkept_c⟩ := kept_edge_spec c₂ hc₂ ke0 hke0_lt hne1
          rw [hke_eq, hkept_c α hα_ico] at hxy
          obtain ⟨hc_eq, hs_eq⟩ := hVertAvoid_X c₁ hc₁ kv0 hkv0_lt c₂ hc₂ ((ke0 : ℝ) + α)
            (plCurve_seg (X.getD c₂ []) ke0 hke0_lt α hα_ico).1 hxy
          subst hc_eq
          have hs_eq' : (ke0 : ℝ) + α = (kv0 : ℝ) + 0 := by simpa using hs_eq
          obtain ⟨rfl, hα_z⟩ := nat_eq_of_add_ico hα_ico ⟨le_rfl, zero_lt_one⟩ hs_eq'
          rw [hke_eq, ← hk1_eq, hα_z, add_zero]
          exact ⟨rfl, rfl⟩

    have new_vs_new_eq : ∀ {k_a k_b : ℕ} {α_a α_b : ℝ},
        (k_a = 1 ∨ k_a = 2) → (k_b = 1 ∨ k_b = 2) →
        α_a ∈ Set.Ioo (0 : ℝ) 1 → α_b ∈ Set.Ioo (0 : ℝ) 1 →
        projXY (plCurve (Y.getD c_0.val []) ((k_a : ℝ) + α_a)) =
          projXY (plCurve (Y.getD c_0.val []) ((k_b : ℝ) + α_b)) →
        k_a = k_b ∧ α_a = α_b := by
      intro k_a k_b α_a α_b hka hkb hαa hαb hxy
      rcases hka with rfl | rfl <;> rcases hkb with rfl | rfl
      · rw [new_left_curve α_a ⟨hαa.1.le, hαa.2⟩, new_left_curve α_b ⟨hαb.1.le, hαb.2⟩] at hxy
        exact ⟨rfl, (coord_unique α_a 0 α_b 0 ((hum_b α_a).symm.trans (hxy.trans (hum_b α_b)))).1⟩
      · rw [new_left_curve α_a ⟨hαa.1.le, hαa.2⟩, new_right_curve α_b ⟨hαb.1.le, hαb.2⟩] at hxy
        have h0 := (coord_unique α_a 0 (1 - α_b) α_b ((hum_b α_a).symm.trans (hxy.trans (hmv_b α_b)))).2
        linarith [hαb.1]
      · rw [new_right_curve α_a ⟨hαa.1.le, hαa.2⟩, new_left_curve α_b ⟨hαb.1.le, hαb.2⟩] at hxy
        have h0 := (coord_unique (1 - α_a) α_a α_b 0 ((hmv_b α_a).symm.trans (hxy.trans (hum_b α_b)))).2
        linarith [hαa.1]
      · rw [new_right_curve α_a ⟨hαa.1.le, hαa.2⟩, new_right_curve α_b ⟨hαb.1.le, hαb.2⟩] at hxy
        exact ⟨rfl, (coord_unique (1 - α_a) α_a (1 - α_b) α_b
          ((hmv_b α_a).symm.trans (hxy.trans (hmv_b α_b)))).2⟩

    have new_vs_kept_core : ∀ (k_N : ℕ) (hkN : k_N = 1 ∨ k_N = 2) (β_N : ℝ)
        (hβN : β_N ∈ Set.Ioo (0 : ℝ) 1)
        (c_K : ℕ) (hcK : c_K < X.length) (k_K0 : ℕ) (hkK0 : k_K0 < (X.getD c_K []).length)
        (hneK1 : (c_K, k_K0) ≠ (c_0.val, 1)) (β_K : ℝ) (hβK : β_K ∈ Set.Ioo (0 : ℝ) 1),
        projXY (plCurve (Y.getD c_0.val []) ((k_N : ℝ) + β_N)) =
          projXY (plCurve (Y.getD c_K []) ((shiftIdx c_K k_K0 : ℝ) + β_K)) →
        let PY_N := Y.getD c_0.val []
        let PY_K := Y.getD c_K []
        let v_N := projXY (PY_N.getD ((k_N + 1) % PY_N.length) 0) - projXY (PY_N.getD k_N 0)
        let v_K := projXY (PY_K.getD ((shiftIdx c_K k_K0 + 1) % PY_K.length) 0) -
                   projXY (PY_K.getD (shiftIdx c_K k_K0) 0)
        det2D v_K v_N ≠ 0 ∧
        (∀ c₃ < X.length, ∀ k₃ < (Y.getD c₃ []).length, ∀ α₃ ∈ Set.Ioo (0 : ℝ) 1,
          projXY (plCurve (Y.getD c₃ []) ((k₃ : ℝ) + α₃)) =
            projXY (plCurve (Y.getD c_0.val []) ((k_N : ℝ) + β_N)) →
          (c₃ = c_0.val ∧ k₃ = k_N ∧ α₃ = β_N) ∨
          (c₃ = c_K ∧ k₃ = shiftIdx c_K k_K0 ∧ α₃ = β_K)) := by
      intro k_N hkN β_N hβN c_K hcK k_K0 hkK0 hneK1 β_K hβK hxy_NK
      dsimp only
      obtain ⟨_, hvK_1, hvK_2, hkept_K⟩ := kept_edge_spec c_K hcK k_K0 hkK0 hneK1
      have hvK_eq : projXY ((Y.getD c_K []).getD ((shiftIdx c_K k_K0 + 1) % (Y.getD c_K []).length) 0) -
          projXY ((Y.getD c_K []).getD (shiftIdx c_K k_K0) 0) =
          projXY ((X.getD c_K []).getD ((k_K0 + 1) % (X.getD c_K []).length) 0) -
          projXY ((X.getD c_K []).getD k_K0 0) := by
        rw [hvK_1, hvK_2]
      obtain ⟨hdir_um, hdir_mv⟩ := hDirs c_K hcK k_K0 hkK0
      have hdet_KN : det2D
          (projXY ((Y.getD c_K []).getD ((shiftIdx c_K k_K0 + 1) % (Y.getD c_K []).length) 0) -
            projXY ((Y.getD c_K []).getD (shiftIdx c_K k_K0) 0))
          (projXY ((Y.getD c_0.val []).getD ((k_N + 1) % (Y.getD c_0.val []).length) 0) -
            projXY ((Y.getD c_0.val []).getD k_N 0)) ≠ 0 := by
        rw [hvK_eq, hY_getD_c0]
        rcases hkN with rfl | rfl
        · rw [Nat.mod_eq_of_lt (by omega : 2 < P_new.length)]
          exact hdir_um
        · rw [Nat.mod_eq_of_lt (by omega : 3 < P_new.length)]
          exact hdir_mv
      refine ⟨hdet_KN, ?_⟩
      intro c₃ hc₃ k₃ hk₃ α₃ hα₃ hxy₃
      have hpt_T2D : projXY (plCurve (Y.getD c_0.val []) ((k_N : ℝ) + β_N)) ∈ T2D := by
        rcases hkN with rfl | rfl
        · rw [new_left_curve β_N ⟨hβN.1.le, hβN.2⟩]
          exact hum_in_T2D β_N ⟨hβN.1.le, hβN.2.le⟩
        · rw [new_right_curve β_N ⟨hβN.1.le, hβN.2⟩]
          exact hmv_in_T2D β_N ⟨hβN.1.le, hβN.2.le⟩
      rcases edge_cases c₃ hc₃ k₃ hk₃ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨k_30, hk30_lt, hne31, hk3_eq⟩
      · obtain ⟨hk_eq, hα_eq⟩ := new_vs_new_eq (Or.inl rfl) hkN hα₃ hβN hxy₃
        exact Or.inl ⟨rfl, hk_eq, hα_eq⟩
      · obtain ⟨hk_eq, hα_eq⟩ := new_vs_new_eq (Or.inr rfl) hkN hα₃ hβN hxy₃
        exact Or.inl ⟨rfl, hk_eq, hα_eq⟩
      · right
        obtain ⟨_, _, _, hkept_3⟩ := kept_edge_spec c₃ hc₃ k_30 hk30_lt hne31
        have hK_curve_eq : projXY (plCurve (X.getD c_K []) ((k_K0 : ℝ) + β_K)) =
            projXY (plCurve (Y.getD c_0.val []) ((k_N : ℝ) + β_N)) := by
          rw [← hkept_K β_K ⟨hβK.1.le, hβK.2⟩, hxy_NK]
        have h3_curve_eq : projXY (plCurve (X.getD c₃ []) ((k_30 : ℝ) + α₃)) =
            projXY (plCurve (Y.getD c_0.val []) ((k_N : ℝ) + β_N)) := by
          rw [← hkept_3 α₃ ⟨hα₃.1.le, hα₃.2⟩, ← hk3_eq, hxy₃]
        have hBg_K : IsNonIncBgEdgeIdx X c_0 1 c_K k_K0 :=
          kept_hit_T2D_is_noninc c_K hcK k_K0 hkK0 hneK1 β_K hβK (hK_curve_eq.symm ▸ hpt_T2D)
        have hBg_3 : IsNonIncBgEdgeIdx X c_0 1 c₃ k_30 :=
          kept_hit_T2D_is_noninc c₃ hc₃ k_30 hk30_lt hne31 α₃ hα₃ (h3_curve_eq.symm ▸ hpt_T2D)
        have hpt_in_K : projXY (plCurve (Y.getD c_0.val []) ((k_N : ℝ) + β_N)) ∈
            polyEdgeSeg2D X c_K k_K0 ∩ T2D := by
          refine ⟨?_, hpt_T2D⟩
          rw [← hK_curve_eq, (plCurve_seg (X.getD c_K []) k_K0 hkK0 β_K ⟨hβK.1.le, hβK.2⟩).2,
              projXY_add, projXY_smul, projXY_smul]
          unfold polyEdgeSeg2D
          rw [segment_eq_image]
          exact ⟨β_K, ⟨hβK.1.le, hβK.2.le⟩, rfl⟩
        have hpt_in_3 : projXY (plCurve (Y.getD c_0.val []) ((k_N : ℝ) + β_N)) ∈
            polyEdgeSeg2D X c₃ k_30 ∩ T2D := by
          refine ⟨?_, hpt_T2D⟩
          rw [← h3_curve_eq, (plCurve_seg (X.getD c₃ []) k_30 hk30_lt α₃ ⟨hα₃.1.le, hα₃.2⟩).2,
              projXY_add, projXY_smul, projXY_smul]
          unfold polyEdgeSeg2D
          rw [segment_eq_image]
          exact ⟨α₃, ⟨hα₃.1.le, hα₃.2.le⟩, rfl⟩
        have heq_pair : (c₃, k_30) = (c_K, k_K0) := by
          by_contra hne_p
          have hdisj := hG3 c₃ k_30 c_K k_K0 hBg_3 hBg_K hne_p
          rw [Set.disjoint_left] at hdisj
          exact hdisj hpt_in_3 hpt_in_K
        have hc_eq : c₃ = c_K := (Prod.mk.inj heq_pair).1
        have hk0_eq : k_30 = k_K0 := (Prod.mk.inj heq_pair).2
        subst hc_eq; subst hk0_eq
        have h_eq_seg :
            (1 - α₃) • projXY ((X.getD c₃ []).getD k_30 0) +
              α₃ • projXY ((X.getD c₃ []).getD ((k_30 + 1) % (X.getD c₃ []).length) 0) =
            (1 - β_K) • projXY ((X.getD c₃ []).getD k_30 0) +
              β_K • projXY ((X.getD c₃ []).getD ((k_30 + 1) % (X.getD c₃ []).length) 0) := by
          have h_both := h3_curve_eq.trans hK_curve_eq.symm
          rwa [(plCurve_seg (X.getD c₃ []) k_30 hkK0 α₃ ⟨hα₃.1.le, hα₃.2⟩).2,
               (plCurve_seg (X.getD c₃ []) k_30 hkK0 β_K ⟨hβK.1.le, hβK.2⟩).2,
               projXY_add, projXY_smul, projXY_smul, projXY_add, projXY_smul, projXY_smul] at h_both
        exact ⟨rfl, hk3_eq, hEdge_inj_X c₃ hcK k_30 hkK0 α₃ β_K h_eq_seg⟩

    have hTrans_Y_nat : ∀ (c₁ : ℕ) (_ : c₁ < X.length) (c₂ : ℕ) (_ : c₂ < X.length)
        (kv₁ : ℕ) (_ : kv₁ < (Y.getD c₁ []).length)
        (kv₂ : ℕ) (_ : kv₂ < (Y.getD c₂ []).length)
        (s₁ : ℝ) (_ : s₁ ∈ Set.Ioo (kv₁ : ℝ) ((kv₁ : ℝ) + 1))
        (s₂ : ℝ) (_ : s₂ ∈ Set.Ioo (kv₂ : ℝ) ((kv₂ : ℝ) + 1)),
        (c₁, s₁) ≠ (c₂, s₂) →
        projXY (plCurve (Y.getD c₁ []) s₁) = projXY (plCurve (Y.getD c₂ []) s₂) →
        let PY₁ := Y.getD c₁ []
        let PY₂ := Y.getD c₂ []
        let u₁ := projXY (PY₁.getD ((kv₁ + 1) % PY₁.length) 0) - projXY (PY₁.getD kv₁ 0)
        let u₂ := projXY (PY₂.getD ((kv₂ + 1) % PY₂.length) 0) - projXY (PY₂.getD kv₂ 0)
        (u₁.1 * u₂.2 - u₁.2 * u₂.1 ≠ 0) ∧
        (∀ c₃ < X.length, ∀ s₃ ∈ Set.Ico (0 : ℝ) ((Y.getD c₃ []).length : ℝ),
          projXY (plCurve (Y.getD c₃ []) s₃) = projXY (plCurve (Y.getD c₁ []) s₁) →
          (c₃ = c₁ ∧ s₃ = s₁) ∨ (c₃ = c₂ ∧ s₃ = s₂)) := by
      intro c₁ hc₁X c₂ hc₂X kv₁ hkv₁Y kv₂ hkv₂Y s₁ hs₁ s₂ hs₂ hne hxy
      dsimp only
      set β₁ : ℝ := s₁ - (kv₁ : ℝ)
      set β₂ : ℝ := s₂ - (kv₂ : ℝ)
      have hβ₁ : β₁ ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨by dsimp [β₁]; linarith [hs₁.1], by dsimp [β₁]; linarith [hs₁.2]⟩
      have hβ₂ : β₂ ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨by dsimp [β₂]; linarith [hs₂.1], by dsimp [β₂]; linarith [hs₂.2]⟩
      have hs₁_eq : s₁ = (kv₁ : ℝ) + β₁ := by dsimp [β₁]; ring
      have hs₂_eq : s₂ = (kv₂ : ℝ) + β₂ := by dsimp [β₂]; ring
      have hs₁_ico : s₁ ∈ Set.Ico (0 : ℝ) ((Y.getD c₁ []).length : ℝ) := by
        rw [hs₁_eq]; exact (plCurve_seg (Y.getD c₁ []) kv₁ hkv₁Y β₁ ⟨hβ₁.1.le, hβ₁.2⟩).1
      have hxyY : projXY (plCurve (Y.getD c₁ []) ((kv₁ : ℝ) + β₁)) =
          projXY (plCurve (Y.getD c₂ []) ((kv₂ : ℝ) + β₂)) := by
        rwa [← hs₁_eq, ← hs₂_eq]

      have third_is_ioo : ∀ (c₃ : ℕ) (_ : c₃ < X.length) (s₃ : ℝ),
          s₃ ∈ Set.Ico (0 : ℝ) ((Y.getD c₃ []).length : ℝ) →
          projXY (plCurve (Y.getD c₃ []) s₃) = projXY (plCurve (Y.getD c₁ []) s₁) →
          ∃ k₃ < (Y.getD c₃ []).length, ∃ α₃ ∈ Set.Ioo (0 : ℝ) 1,
            s₃ = (k₃ : ℝ) + α₃ ∧
            projXY (plCurve (Y.getD c₃ []) ((k₃ : ℝ) + α₃)) =
              projXY (plCurve (Y.getD c₁ []) ((kv₁ : ℝ) + β₁)) := by
        intro c₃ hc₃X s₃ hs₃Y hxy₃
        obtain ⟨k₃, hk₃_lt, α₃, hα₃_ico, hs₃_eq, hcurve₃⟩ := plCurve_decomp (Y.getD c₃ []) s₃ hs₃Y
        have hxy₃Y : projXY (plCurve (Y.getD c₃ []) ((k₃ : ℝ) + α₃)) =
            projXY (plCurve (Y.getD c₁ []) ((kv₁ : ℝ) + β₁)) := by
          rwa [← hs₃_eq, ← hs₁_eq]
        have hα₃_pos : 0 < α₃ := by
          rcases eq_or_lt_of_le hα₃_ico.1 with h0 | hpos
          · exfalso
            rw [← h0] at hcurve₃
            simp only [sub_zero, one_smul, zero_smul, add_zero] at hcurve₃
            have hv_hit : projXY ((Y.getD c₃ []).getD k₃ 0) =
                projXY (plCurve (Y.getD c₁ []) s₁) := by
              rw [← hcurve₃]
              exact hxy₃
            have hs₁_int := (hVertAvoid_Y_nat c₃ hc₃X k₃ hk₃_lt c₁ hc₁X s₁ hs₁_ico hv_hit).2
            rw [hs₁_eq] at hs₁_int
            have hs₁_int' : (kv₁ : ℝ) + β₁ = (k₃ : ℝ) + 0 := by simpa using hs₁_int
            have hβ₁_z := (nat_eq_of_add_ico ⟨hβ₁.1.le, hβ₁.2⟩ ⟨le_rfl, zero_lt_one⟩ hs₁_int').2
            linarith [hβ₁.1]
          · exact hpos
        exact ⟨k₃, hk₃_lt, α₃, ⟨hα₃_pos, hα₃_ico.2⟩, hs₃_eq, hxy₃Y⟩

      have h_edge1_split :
          (c₁ = c_0.val ∧ (kv₁ = 1 ∨ kv₁ = 2)) ∨
          (∃ k_10 < (X.getD c₁ []).length,
            (c₁, k_10) ≠ (c_0.val, 1) ∧ kv₁ = shiftIdx c₁ k_10) := by
        rcases edge_cases c₁ hc₁X kv₁ hkv₁Y with ⟨h1, h2⟩ | ⟨h1, h2⟩ | hK
        · exact Or.inl ⟨h1, Or.inl h2⟩
        · exact Or.inl ⟨h1, Or.inr h2⟩
        · exact Or.inr hK

      have h_edge2_split :
          (c₂ = c_0.val ∧ (kv₂ = 1 ∨ kv₂ = 2)) ∨
          (∃ k_20 < (X.getD c₂ []).length,
            (c₂, k_20) ≠ (c_0.val, 1) ∧ kv₂ = shiftIdx c₂ k_20) := by
        rcases edge_cases c₂ hc₂X kv₂ hkv₂Y with ⟨h1, h2⟩ | ⟨h1, h2⟩ | hK
        · exact Or.inl ⟨h1, Or.inl h2⟩
        · exact Or.inl ⟨h1, Or.inr h2⟩
        · exact Or.inr hK

      rcases h_edge1_split with ⟨hc₁_c0, hkv₁_new⟩ | ⟨k_10, hk10_lt, hne10, hkv₁_sh⟩
      · rcases h_edge2_split with ⟨hc₂_c0, hkv₂_new⟩ | ⟨k_20, hk20_lt, hne20, hkv₂_sh⟩
        · exfalso
          rw [hc₁_c0, hc₂_c0] at hxyY
          obtain ⟨hk_eq, hβ_eq⟩ := new_vs_new_eq hkv₁_new hkv₂_new hβ₁ hβ₂ hxyY
          exact hne (Prod.ext (hc₁_c0.trans hc₂_c0.symm) (by rw [hs₁_eq, hs₂_eq, hk_eq, hβ_eq]))
        · have hxy_NK : projXY (plCurve (Y.getD c_0.val []) ((kv₁ : ℝ) + β₁)) =
              projXY (plCurve (Y.getD c₂ []) ((shiftIdx c₂ k_20 : ℝ) + β₂)) := by
            rwa [← hc₁_c0, ← hkv₂_sh]
          obtain ⟨hdet_KN, huniq_NK⟩ :=
            new_vs_kept_core kv₁ hkv₁_new β₁ hβ₁ c₂ hc₂X k_20 hk20_lt hne20 β₂ hβ₂ hxy_NK
          refine ⟨?_, ?_⟩
          · rw [hc₁_c0, hkv₂_sh]
            intro hdet_z
            apply hdet_KN
            unfold det2D
            linarith
          · intro c₃ hc₃X s₃ hs₃Y hxy₃
            obtain ⟨k₃, hk₃_lt, α₃, hα₃, hs₃_eq, hxy₃Y⟩ := third_is_ioo c₃ hc₃X s₃ hs₃Y hxy₃
            rw [hc₁_c0] at hxy₃Y
            rcases huniq_NK c₃ hc₃X k₃ hk₃_lt α₃ hα₃ hxy₃Y with
              ⟨hc_eq, hk_eq, hα_eq⟩ | ⟨hc_eq, hk_eq, hα_eq⟩
            · exact Or.inl ⟨hc_eq.trans hc₁_c0.symm, by rw [hs₃_eq, hs₁_eq, hk_eq, hα_eq]⟩
            · exact Or.inr ⟨hc_eq, by rw [hs₃_eq, hs₂_eq, hk_eq, ← hkv₂_sh, hα_eq]⟩
      · rcases h_edge2_split with ⟨hc₂_c0, hkv₂_new⟩ | ⟨k_20, hk20_lt, hne20, hkv₂_sh⟩
        · have hxy_NK : projXY (plCurve (Y.getD c_0.val []) ((kv₂ : ℝ) + β₂)) =
              projXY (plCurve (Y.getD c₁ []) ((shiftIdx c₁ k_10 : ℝ) + β₁)) := by
            rw [← hc₂_c0, ← hkv₁_sh]
            exact hxyY.symm
          obtain ⟨hdet_KN, huniq_NK⟩ :=
            new_vs_kept_core kv₂ hkv₂_new β₂ hβ₂ c₁ hc₁X k_10 hk10_lt hne10 β₁ hβ₁ hxy_NK
          refine ⟨?_, ?_⟩
          · rw [hkv₁_sh, hc₂_c0]
            exact hdet_KN
          · intro c₃ hc₃X s₃ hs₃Y hxy₃
            obtain ⟨k₃, hk₃_lt, α₃, hα₃, hs₃_eq, hxy₃Y⟩ := third_is_ioo c₃ hc₃X s₃ hs₃Y hxy₃
            have hxy₃_to_2 : projXY (plCurve (Y.getD c₃ []) ((k₃ : ℝ) + α₃)) =
                projXY (plCurve (Y.getD c_0.val []) ((kv₂ : ℝ) + β₂)) := by
              rw [hxy₃Y, hxyY, hc₂_c0]
            rcases huniq_NK c₃ hc₃X k₃ hk₃_lt α₃ hα₃ hxy₃_to_2 with
              ⟨hc_eq, hk_eq, hα_eq⟩ | ⟨hc_eq, hk_eq, hα_eq⟩
            · exact Or.inr ⟨hc_eq.trans hc₂_c0.symm, by rw [hs₃_eq, hs₂_eq, hk_eq, hα_eq]⟩
            · exact Or.inl ⟨hc_eq, by rw [hs₃_eq, hs₁_eq, hk_eq, ← hkv₁_sh, hα_eq]⟩
        · obtain ⟨_, hv1_1, hv1_2, hkept_1⟩ := kept_edge_spec c₁ hc₁X k_10 hk10_lt hne10
          obtain ⟨_, hv2_1, hv2_2, hkept_2⟩ := kept_edge_spec c₂ hc₂X k_20 hk20_lt hne20
          have hxyX : projXY (plCurve (X.getD c₁ []) ((k_10 : ℝ) + β₁)) =
              projXY (plCurve (X.getD c₂ []) ((k_20 : ℝ) + β₂)) := by
            rw [← hkept_1 β₁ ⟨hβ₁.1.le, hβ₁.2⟩, ← hkept_2 β₂ ⟨hβ₂.1.le, hβ₂.2⟩,
                ← hkv₁_sh, ← hkv₂_sh]
            exact hxyY
          have hneX : (c₁, (k_10 : ℝ) + β₁) ≠ (c₂, (k_20 : ℝ) + β₂) := by
            intro heq
            apply hne
            have hc_eq : c₁ = c₂ := (Prod.mk.inj heq).1
            have hs_eq : (k_10 : ℝ) + β₁ = (k_20 : ℝ) + β₂ := (Prod.mk.inj heq).2
            obtain ⟨hk0_eq, hβ_eq⟩ :=
              nat_eq_of_add_ico ⟨hβ₁.1.le, hβ₁.2⟩ ⟨hβ₂.1.le, hβ₂.2⟩ hs_eq
            have hkY_eq : kv₁ = kv₂ := by rw [hkv₁_sh, hkv₂_sh, hc_eq, hk0_eq]
            exact Prod.ext hc_eq (by rw [hs₁_eq, hs₂_eq, hkY_eq, hβ_eq])
          obtain ⟨hdetX, h3X⟩ := hTrans_X c₁ hc₁X c₂ hc₂X k_10 hk10_lt k_20 hk20_lt
            ((k_10 : ℝ) + β₁) ⟨by linarith [hβ₁.1], by linarith [hβ₁.2]⟩
            ((k_20 : ℝ) + β₂) ⟨by linarith [hβ₂.1], by linarith [hβ₂.2]⟩
            hneX hxyX
          refine ⟨?_, ?_⟩
          · rw [hkv₁_sh, hkv₂_sh, hv1_1, hv1_2, hv2_1, hv2_2]
            exact hdetX
          · intro c₃ hc₃X s₃ hs₃Y hxy₃
            obtain ⟨k₃, hk₃_lt, α₃, hα₃, hs₃_eq, hxy₃Y⟩ := third_is_ioo c₃ hc₃X s₃ hs₃Y hxy₃
            rcases edge_cases c₃ hc₃X k₃ hk₃_lt with
              ⟨hc₃_c0, hk₃_1⟩ | ⟨hc₃_c0, hk₃_2⟩ | ⟨k_30, hk30_lt, hne30, hk₃_sh⟩
            · exfalso
              have hpt_T2D : projXY (plCurve (X.getD c₁ []) ((k_10 : ℝ) + β₁)) ∈ T2D := by
                rw [← hkept_1 β₁ ⟨hβ₁.1.le, hβ₁.2⟩, ← hkv₁_sh, ← hxy₃Y, hc₃_c0, hk₃_1,
                    new_left_curve α₃ ⟨hα₃.1.le, hα₃.2⟩]
                exact hum_in_T2D α₃ ⟨hα₃.1.le, hα₃.2.le⟩
              have hBg_1 := kept_hit_T2D_is_noninc c₁ hc₁X k_10 hk10_lt hne10 β₁ hβ₁ hpt_T2D
              have hBg_2 := kept_hit_T2D_is_noninc c₂ hc₂X k_20 hk20_lt hne20 β₂ hβ₂
                (hxyX ▸ hpt_T2D)
              have hne_pair : (c₁, k_10) ≠ (c₂, k_20) := by
                intro hp
                have hc_eq : c₁ = c₂ := (Prod.mk.inj hp).1
                have hk_eq : k_10 = k_20 := (Prod.mk.inj hp).2
                have h_seg_eq :
                    (1 - β₁) • projXY ((X.getD c₁ []).getD k_10 0) +
                      β₁ • projXY ((X.getD c₁ []).getD ((k_10 + 1) % (X.getD c₁ []).length) 0) =
                    (1 - β₂) • projXY ((X.getD c₁ []).getD k_10 0) +
                      β₂ • projXY ((X.getD c₁ []).getD ((k_10 + 1) % (X.getD c₁ []).length) 0) := by
                  have h' := hxyX
                  rw [← hc_eq, ← hk_eq,
                      (plCurve_seg (X.getD c₁ []) k_10 hk10_lt β₁ ⟨hβ₁.1.le, hβ₁.2⟩).2,
                      (plCurve_seg (X.getD c₁ []) k_10 hk10_lt β₂ ⟨hβ₂.1.le, hβ₂.2⟩).2,
                      projXY_add, projXY_smul, projXY_smul,
                      projXY_add, projXY_smul, projXY_smul] at h'
                  exact h'
                have hβ_eq := hEdge_inj_X c₁ hc₁X k_10 hk10_lt β₁ β₂ h_seg_eq
                exact hneX (Prod.ext hc_eq (by rw [hk_eq, hβ_eq]))
              have hin1 : projXY (plCurve (X.getD c₁ []) ((k_10 : ℝ) + β₁)) ∈
                  polyEdgeSeg2D X c₁ k_10 ∩ T2D := by
                refine ⟨?_, hpt_T2D⟩
                rw [(plCurve_seg (X.getD c₁ []) k_10 hk10_lt β₁ ⟨hβ₁.1.le, hβ₁.2⟩).2,
                    projXY_add, projXY_smul, projXY_smul]
                unfold polyEdgeSeg2D; rw [segment_eq_image]
                exact ⟨β₁, ⟨hβ₁.1.le, hβ₁.2.le⟩, rfl⟩
              have hin2 : projXY (plCurve (X.getD c₁ []) ((k_10 : ℝ) + β₁)) ∈
                  polyEdgeSeg2D X c₂ k_20 ∩ T2D := by
                refine ⟨?_, hpt_T2D⟩
                rw [hxyX, (plCurve_seg (X.getD c₂ []) k_20 hk20_lt β₂ ⟨hβ₂.1.le, hβ₂.2⟩).2,
                    projXY_add, projXY_smul, projXY_smul]
                unfold polyEdgeSeg2D; rw [segment_eq_image]
                exact ⟨β₂, ⟨hβ₂.1.le, hβ₂.2.le⟩, rfl⟩
              have hdisj := hG3 c₁ k_10 c₂ k_20 hBg_1 hBg_2 hne_pair
              rw [Set.disjoint_left] at hdisj
              exact hdisj hin1 hin2
            · exfalso
              have hpt_T2D : projXY (plCurve (X.getD c₁ []) ((k_10 : ℝ) + β₁)) ∈ T2D := by
                rw [← hkept_1 β₁ ⟨hβ₁.1.le, hβ₁.2⟩, ← hkv₁_sh, ← hxy₃Y, hc₃_c0, hk₃_2,
                    new_right_curve α₃ ⟨hα₃.1.le, hα₃.2⟩]
                exact hmv_in_T2D α₃ ⟨hα₃.1.le, hα₃.2.le⟩
              have hBg_1 := kept_hit_T2D_is_noninc c₁ hc₁X k_10 hk10_lt hne10 β₁ hβ₁ hpt_T2D
              have hBg_2 := kept_hit_T2D_is_noninc c₂ hc₂X k_20 hk20_lt hne20 β₂ hβ₂
                (hxyX ▸ hpt_T2D)
              have hne_pair : (c₁, k_10) ≠ (c₂, k_20) := by
                intro hp
                have hc_eq : c₁ = c₂ := (Prod.mk.inj hp).1
                have hk_eq : k_10 = k_20 := (Prod.mk.inj hp).2
                have h_seg_eq :
                    (1 - β₁) • projXY ((X.getD c₁ []).getD k_10 0) +
                      β₁ • projXY ((X.getD c₁ []).getD ((k_10 + 1) % (X.getD c₁ []).length) 0) =
                    (1 - β₂) • projXY ((X.getD c₁ []).getD k_10 0) +
                      β₂ • projXY ((X.getD c₁ []).getD ((k_10 + 1) % (X.getD c₁ []).length) 0) := by
                  have h' := hxyX
                  rw [← hc_eq, ← hk_eq,
                      (plCurve_seg (X.getD c₁ []) k_10 hk10_lt β₁ ⟨hβ₁.1.le, hβ₁.2⟩).2,
                      (plCurve_seg (X.getD c₁ []) k_10 hk10_lt β₂ ⟨hβ₂.1.le, hβ₂.2⟩).2,
                      projXY_add, projXY_smul, projXY_smul,
                      projXY_add, projXY_smul, projXY_smul] at h'
                  exact h'
                have hβ_eq := hEdge_inj_X c₁ hc₁X k_10 hk10_lt β₁ β₂ h_seg_eq
                exact hneX (Prod.ext hc_eq (by rw [hk_eq, hβ_eq]))
              have hin1 : projXY (plCurve (X.getD c₁ []) ((k_10 : ℝ) + β₁)) ∈
                  polyEdgeSeg2D X c₁ k_10 ∩ T2D := by
                refine ⟨?_, hpt_T2D⟩
                rw [(plCurve_seg (X.getD c₁ []) k_10 hk10_lt β₁ ⟨hβ₁.1.le, hβ₁.2⟩).2,
                    projXY_add, projXY_smul, projXY_smul]
                unfold polyEdgeSeg2D; rw [segment_eq_image]
                exact ⟨β₁, ⟨hβ₁.1.le, hβ₁.2.le⟩, rfl⟩
              have hin2 : projXY (plCurve (X.getD c₁ []) ((k_10 : ℝ) + β₁)) ∈
                  polyEdgeSeg2D X c₂ k_20 ∩ T2D := by
                refine ⟨?_, hpt_T2D⟩
                rw [hxyX, (plCurve_seg (X.getD c₂ []) k_20 hk20_lt β₂ ⟨hβ₂.1.le, hβ₂.2⟩).2,
                    projXY_add, projXY_smul, projXY_smul]
                unfold polyEdgeSeg2D; rw [segment_eq_image]
                exact ⟨β₂, ⟨hβ₂.1.le, hβ₂.2.le⟩, rfl⟩
              have hdisj := hG3 c₁ k_10 c₂ k_20 hBg_1 hBg_2 hne_pair
              rw [Set.disjoint_left] at hdisj
              exact hdisj hin1 hin2
            · obtain ⟨_, _, _, hkept_3⟩ := kept_edge_spec c₃ hc₃X k_30 hk30_lt hne30
              have hxy3X : projXY (plCurve (X.getD c₃ []) ((k_30 : ℝ) + α₃)) =
                  projXY (plCurve (X.getD c₁ []) ((k_10 : ℝ) + β₁)) := by
                rw [← hkept_3 α₃ ⟨hα₃.1.le, hα₃.2⟩, ← hk₃_sh, hxy₃Y, hkv₁_sh,
                    hkept_1 β₁ ⟨hβ₁.1.le, hβ₁.2⟩]
              have hs3X_mem := (plCurve_seg (X.getD c₃ []) k_30 hk30_lt α₃ ⟨hα₃.1.le, hα₃.2⟩).1
              rcases h3X c₃ hc₃X ((k_30 : ℝ) + α₃) hs3X_mem hxy3X with
                ⟨hc_eq, hs_eq⟩ | ⟨hc_eq, hs_eq⟩
              · left
                obtain ⟨hk0_eq, hα_eq⟩ :=
                  nat_eq_of_add_ico ⟨hα₃.1.le, hα₃.2⟩ ⟨hβ₁.1.le, hβ₁.2⟩ hs_eq
                exact ⟨hc_eq, by rw [hs₃_eq, hs₁_eq, hk₃_sh, hkv₁_sh, hc_eq, hk0_eq, hα_eq]⟩
              · right
                obtain ⟨hk0_eq, hα_eq⟩ :=
                  nat_eq_of_add_ico ⟨hα₃.1.le, hα₃.2⟩ ⟨hβ₂.1.le, hβ₂.2⟩ hs_eq
                exact ⟨hc_eq, by rw [hs₃_eq, hs₂_eq, hk₃_sh, hkv₂_sh, hc_eq, hk0_eq, hα_eq]⟩

    have hRegY : IsRegularPolygonalLink Y := by
      refine ⟨hEmbY, ?_, ?_, ?_⟩
      · intro P hP k
        obtain ⟨c, hcY, rfl⟩ := List.mem_iff_getElem.mp hP
        have hcX : c < X.length := by rwa [← hY_len]
        have hkY : k.val < (Y.getD c []).length := by rw [getD_nil_eq Y c hcY]; exact k.isLt
        simp only [getElem_eq_getD_zero, ← getD_nil_eq Y c hcY]
        rcases edge_cases c hcX k.val hkY with ⟨rfl, hk_eq⟩ | ⟨rfl, hk_eq⟩ | ⟨k₀, hk₀, hne1, hk_eq⟩
        · rw [hk_eq, hY_getD_c0, Nat.mod_eq_of_lt (by omega : 2 < P_new.length)]
          exact hm_ne_u
        · rw [hk_eq, hY_getD_c0, Nat.mod_eq_of_lt (by omega : 3 < P_new.length)]
          exact hv_ne_m
        · obtain ⟨_, hv1, hv2, _⟩ := kept_edge_spec c hcX k₀ hk₀ hne1
          rw [hk_eq, hv1, hv2]
          exact hNonVert_X c hcX k₀ hk₀
      · intro i k j s hs hxy
        have hiX : i.val < X.length := by rw [← hY_len]; exact i.isLt
        have hjX : j.val < X.length := by rw [← hY_len]; exact j.isLt
        have hkY : k.val < (Y.getD i.val []).length := by
          rw [getD_nil_eq Y i.val i.isLt]; exact k.isLt
        have hsY : s ∈ Set.Ico (0 : ℝ) ((Y.getD j.val []).length : ℝ) := by
          rw [getD_nil_eq Y j.val j.isLt]; exact hs
        have hxyY : projXY ((Y.getD i.val []).getD k.val 0) =
            projXY (plCurve (Y.getD j.val []) s) := by
          rw [getD_nil_eq Y i.val i.isLt, getD_nil_eq Y j.val j.isLt, ← getElem_eq_getD_zero]
          exact hxy
        obtain ⟨hij_val, hs_eq⟩ := hVertAvoid_Y_nat i.val hiX k.val hkY j.val hjX s hsY hxyY
        exact ⟨Fin.ext hij_val, hs_eq⟩
      · intro i₁ i₂ k₁ k₂ s₁ hs₁ s₂ hs₂ hne hxy
        have hi₁X : i₁.val < X.length := by rw [← hY_len]; exact i₁.isLt
        have hi₂X : i₂.val < X.length := by rw [← hY_len]; exact i₂.isLt
        have hk₁Y : k₁.val < (Y.getD i₁.val []).length := by
          rw [getD_nil_eq Y i₁.val i₁.isLt]; exact k₁.isLt
        have hk₂Y : k₂.val < (Y.getD i₂.val []).length := by
          rw [getD_nil_eq Y i₂.val i₂.isLt]; exact k₂.isLt
        have hxyY : projXY (plCurve (Y.getD i₁.val []) s₁) =
            projXY (plCurve (Y.getD i₂.val []) s₂) := by
          rw [getD_nil_eq Y i₁.val i₁.isLt, getD_nil_eq Y i₂.val i₂.isLt]
          exact hxy
        obtain ⟨hdetY, h3Y⟩ :=
          hTrans_Y_nat i₁.val hi₁X i₂.val hi₂X k₁.val hk₁Y k₂.val hk₂Y s₁ hs₁ s₂ hs₂ hne hxyY
        refine ⟨?_, ?_⟩
        · simpa only [getElem_eq_getD_zero, ← getD_nil_eq Y i₁.val i₁.isLt,
            ← getD_nil_eq Y i₂.val i₂.isLt] using hdetY
        · intro i₃ s₃ hs₃ hxy₃
          have hi₃X : i₃.val < X.length := by rw [← hY_len]; exact i₃.isLt
          have hs₃Y : s₃ ∈ Set.Ico (0 : ℝ) ((Y.getD i₃.val []).length : ℝ) := by
            rw [getD_nil_eq Y i₃.val i₃.isLt]; exact hs₃
          have hxy₃Y : projXY (plCurve (Y.getD i₃.val []) s₃) =
              projXY (plCurve (Y.getD i₁.val []) s₁) := by
            rw [getD_nil_eq Y i₃.val i₃.isLt, getD_nil_eq Y i₁.val i₁.isLt]
            exact hxy₃
          rcases h3Y i₃.val hi₃X s₃ hs₃Y hxy₃Y with ⟨hc_eq, hs_eq⟩ | ⟨hc_eq, hs_eq⟩
          · exact Or.inl ⟨Fin.ext hc_eq, hs_eq⟩
          · exact Or.inr ⟨Fin.ext hc_eq, hs_eq⟩

    have hCom : CommonTriRegular X Y c_0 [W_prev] U_s M_s V_s P_suf := by
      refine ⟨hReg, hRegY, by simp, hDet, ⟨hY_len.symm, ?_, hX_c0, ?_⟩, hInt3D, hDisj3D, ?_⟩
      · intro j hj
        have hne_val : c_0.val ≠ j.val := fun heq => hj (Fin.ext heq.symm)
        simp [Y, List.getElem_set_ne hne_val]
      · simp [Y, P_new]
      · intro c
        by_cases hcc : c = c_0
        · subst c
          dsimp only
          rw [hX_c0]
          change ((w_prev.1 + u_star.1) / 2, (w_prev.2 + u_star.2) / 2) ∉ T2D
          intro hmid_in
          have hmid_seg : ((w_prev.1 + u_star.1) / 2, (w_prev.2 + u_star.2) / 2) ∈
              segment ℝ w_prev u_star := by
            rw [segment_eq_image]
            refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
            ext <;> (dsimp; ring)
          have h_in : ((w_prev.1 + u_star.1) / 2, (w_prev.2 + u_star.2) / 2) ∈
              segment ℝ w_prev u_star ∩ T2D := ⟨hmid_seg, hmid_in⟩
          rw [hPrev, Set.mem_singleton_iff] at h_in
          have h1 := congrArg Prod.fst h_in
          have h2 := congrArg Prod.snd h_in
          dsimp only at h1 h2
          have hwu_ne : u_star ≠ w_prev := by
            have h := hNonVert_X c_0.val c_0.isLt 0 (by rw [hX_getD_c0]; omega)
            dsimp only at h
            rw [hX_getD_c0, Nat.mod_eq_of_lt (by omega : 1 < P_old.length)] at h
            exact h
          apply hwu_ne
          ext <;> linarith
        · dsimp only
          have hlen3 : 3 ≤ (X[c.val]'c.isLt).length := by
            rw [← getD_nil_eq X c.val c.isLt]
            exact hComp_len_X c.val c.isLt
          have hm1 : (0 + 1) % (X[c.val]'c.isLt).length = 1 := Nat.mod_eq_of_lt (by omega)
          have hmid_eq : ((((projXY ((X[c.val]'c.isLt).getD 0 0)).1 +
                (projXY ((X[c.val]'c.isLt).getD 1 0)).1) / 2),
              (((projXY ((X[c.val]'c.isLt).getD 0 0)).2 +
                (projXY ((X[c.val]'c.isLt).getD 1 0)).2) / 2)) =
              polyEdgeMid2D (X[c.val]'c.isLt) 0 := by
            unfold polyEdgeMid2D
            rw [hm1]
          rw [hmid_eq]
          exact hMid_T2D c hcc

    have hStep : AtomicRegularStep X Y := by
      refine AtomicRegularStep.preservingTri c_0 [W_prev] U_s M_s V_s P_suf
        hCom ?_ ?_ (Or.inl ⟨hG1, hG2, hG3⟩)
      · simpa only [List.length_singleton, Nat.sub_self, hPrev_seg] using hPrev
      · simpa only [List.length_singleton, hNext_seg] using hNext

    exact ⟨hRegY, hStep⟩

  
  intro X c_0 W_prev U_s V_s P_suf hReg hPsuf_len hX_c0 hMid
  obtain ⟨_, hUV_ne, _, hWprev_not, hRay_prev, hWnext_not, hRay_next,
    hExt_vert, hNonInc_sep, hPair_sep, hEdges_dir⟩ :=
    h_sep X c_0 W_prev U_s V_s P_suf hReg hPsuf_len hX_c0

  let pts_verts : List (ℝ × ℝ) :=
    (List.range X.length).flatMap (fun c =>
      ((List.range (X.getD c []).length).filter (fun k =>
        decide ((c, k) ≠ (c_0.val, 1) ∧ (c, k) ≠ (c_0.val, 2)))).map
        (fun k => projXY ((X.getD c []).getD k 0)))
  let pts_mids : List (ℝ × ℝ) :=
    ((List.finRange X.length).filter (fun c => decide (c ≠ c_0))).map
      (fun c => polyEdgeMid2D (X[c.val]'c.isLt) 0)
  let pts : List (ℝ × ℝ) := pts_verts ++ pts_mids
  let segs : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
    (List.range X.length).flatMap (fun c =>
      ((List.range (X.getD c []).length).filter (fun k =>
        decide ((c, k) ≠ (c_0.val, 0) ∧ (c, k) ≠ (c_0.val, 1) ∧ (c, k) ≠ (c_0.val, 2)))).map
        (fun k =>
          let P := X.getD c []
          (projXY (P.getD k 0), projXY (P.getD ((k + 1) % P.length) 0))))
  let dirs : List (ℝ × ℝ) := (linkEdges2D X).map (fun e => e.2 - e.1)

  have mem_pts_verts : ∀ c < X.length, ∀ k < (X.getD c []).length,
      (c, k) ≠ (c_0.val, 1) → (c, k) ≠ (c_0.val, 2) →
      projXY ((X.getD c []).getD k 0) ∈ pts := by
    intro c hc k hk hne1 hne2
    dsimp only [pts, pts_verts]
    refine List.mem_append.mpr (Or.inl ?_)
    refine List.mem_flatMap.mpr ⟨c, List.mem_range.mpr hc, ?_⟩
    refine List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_range.mpr hk, ?_⟩, rfl⟩
    exact decide_eq_true ⟨hne1, hne2⟩

  have mem_pts_mids : ∀ c : Fin X.length, c ≠ c_0 →
      polyEdgeMid2D (X[c.val]'c.isLt) 0 ∈ pts := by
    intro c hne
    dsimp only [pts, pts_mids]
    refine List.mem_append.mpr (Or.inr ?_)
    refine List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨List.mem_finRange c, decide_eq_true hne⟩, rfl⟩

  have hPts_avoid_base : ∀ q ∈ pts, q ∉ segment ℝ (projXY U_s) (projXY V_s) := by
    intro q hq
    rcases List.mem_append.mp hq with hq_v | hq_m
    · rcases List.mem_flatMap.mp hq_v with ⟨c, hc_r, hk_m⟩
      rcases List.mem_map.mp hk_m with ⟨k, hk_f, rfl⟩
      obtain ⟨hk_r, hdec⟩ := List.mem_filter.mp hk_f
      obtain ⟨hne1, hne2⟩ := of_decide_eq_true hdec
      exact hExt_vert c (List.mem_range.mp hc_r) k (List.mem_range.mp hk_r) hne1 hne2
    · rcases List.mem_map.mp hq_m with ⟨c, hc_f, rfl⟩
      obtain ⟨_, hdec⟩ := List.mem_filter.mp hc_f
      exact hMid c (of_decide_eq_true hdec)

  have mem_segs_of_noninc : ∀ c k, IsNonIncBgEdgeIdx X c_0 1 c k →
      let P := X.getD c []
      (projXY (P.getD k 0), projXY (P.getD ((k + 1) % P.length) 0)) ∈ segs := by
    intro c k ⟨hc, hk, hne0, hne1, hne2⟩
    dsimp only [segs]
    refine List.mem_flatMap.mpr ⟨c, List.mem_range.mpr hc, ?_⟩
    refine List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_range.mpr hk, ?_⟩, rfl⟩
    exact decide_eq_true ⟨hne0, hne1, hne2⟩

  have noninc_of_mem_segs : ∀ e ∈ segs,
      ∃ c k, IsNonIncBgEdgeIdx X c_0 1 c k ∧
        e = (let P := X.getD c []
             (projXY (P.getD k 0), projXY (P.getD ((k + 1) % P.length) 0))) := by
    intro e he
    rcases List.mem_flatMap.mp he with ⟨c, hc_r, hk_m⟩
    rcases List.mem_map.mp hk_m with ⟨k, hk_f, rfl⟩
    obtain ⟨hk_r, hdec⟩ := List.mem_filter.mp hk_f
    obtain ⟨hne0, hne1, hne2⟩ := of_decide_eq_true hdec
    exact ⟨c, k, ⟨List.mem_range.mp hc_r, List.mem_range.mp hk_r, hne0, hne1, hne2⟩, rfl⟩

  have hSegs_sep : ∀ e ∈ segs,
      e.1 ∉ segment ℝ (projXY U_s) (projXY V_s) ∧
      e.2 ∉ segment ℝ (projXY U_s) (projXY V_s) ∧
      projXY U_s ∉ segment ℝ e.1 e.2 ∧
      projXY V_s ∉ segment ℝ e.1 e.2 := by
    intro e he
    obtain ⟨c, k, hBg, rfl⟩ := noninc_of_mem_segs e he
    exact hNonInc_sep c k hBg

  have hSegs_disj : ∀ e₁ ∈ segs, ∀ e₂ ∈ segs, e₁ ≠ e₂ →
      Disjoint
        (segment ℝ e₁.1 e₁.2 ∩ openSegment ℝ (projXY U_s) (projXY V_s))
        (segment ℝ e₂.1 e₂.2 ∩ openSegment ℝ (projXY U_s) (projXY V_s)) := by
    intro e₁ he₁ e₂ he₂ hne_e
    obtain ⟨c₁, k₁, hBg₁, rfl⟩ := noninc_of_mem_segs e₁ he₁
    obtain ⟨c₂, k₂, hBg₂, rfl⟩ := noninc_of_mem_segs e₂ he₂
    have hne_ck : (c₁, k₁) ≠ (c₂, k₂) := by
      intro heq
      have hc_eq : c₁ = c₂ := (Prod.mk.inj heq).1
      have hk_eq : k₁ = k₂ := (Prod.mk.inj heq).2
      subst hc_eq; subst hk_eq
      exact hne_e rfl
    exact (hPair_sep c₁ k₁ c₂ k₂ hBg₁ hBg₂ hne_ck).2

  obtain ⟨badTau, hTau_spec⟩ :=
    h_engine U_s V_s (projXY W_prev) (projXY (P_suf.getD 0 0)) pts segs dirs
      hUV_ne hWprev_not hRay_prev hWnext_not hRay_next hPts_avoid_base hSegs_sep hSegs_disj

  refine ⟨badTau, ?_⟩
  intro τ hτ_ioo hτ_not
  obtain ⟨σ_max, badSigma, hσ_max_pos, hσ_spec⟩ := hTau_spec τ hτ_ioo hτ_not
  refine ⟨σ_max, badSigma, hσ_max_pos, ?_⟩
  intro σ hσ_ioo hσ_not
  obtain ⟨hDet, hPrev, hNext, hPts_T2D, hMs_not_segs, hG2_segs, hG3_segs, hDirs_list⟩ :=
    hσ_spec σ hσ_ioo hσ_not
  refine ⟨hDet, hPrev, hNext, ?_⟩
  intro hInt3D hDisj3D hEmbY
  refine h_upgrade X c_0 W_prev U_s (orthoNudgePt U_s V_s τ σ) V_s P_suf
    hReg hPsuf_len hX_c0 hDet hPrev hNext
    (fun c hne => hPts_T2D _ (mem_pts_mids c hne))
    (fun c hc k hk hne1 hne2 => hPts_T2D _ (mem_pts_verts c hc k hk hne1 hne2))
    (fun c k hBg => hMs_not_segs _ (mem_segs_of_noninc c k hBg))
    (fun c k hBg hne_inter => hG2_segs _ (mem_segs_of_noninc c k hBg) hne_inter)
    ?_ ?_ hInt3D hDisj3D hEmbY
  · intro c₁ k₁ c₂ k₂ hBg₁ hBg₂ hne_ck
    have he₁ := mem_segs_of_noninc c₁ k₁ hBg₁
    have he₂ := mem_segs_of_noninc c₂ k₂ hBg₂
    have hv_ne := (hPair_sep c₁ k₁ c₂ k₂ hBg₁ hBg₂ hne_ck).1
    have he_ne :
        (projXY ((X.getD c₁ []).getD k₁ 0),
          projXY ((X.getD c₁ []).getD ((k₁ + 1) % (X.getD c₁ []).length) 0)) ≠
        (projXY ((X.getD c₂ []).getD k₂ 0),
          projXY ((X.getD c₂ []).getD ((k₂ + 1) % (X.getD c₂ []).length) 0)) :=
      fun heq => hv_ne (Prod.mk.inj heq).1
    exact hG3_segs _ he₁ _ he₂ he_ne
  · intro c hc k hk
    dsimp only
    obtain ⟨hmem_edge, hdiff_ne⟩ := hEdges_dir c hc k hk
    have hmem_dirs :
        projXY ((X.getD c []).getD ((k + 1) % (X.getD c []).length) 0) -
          projXY ((X.getD c []).getD k 0) ∈ dirs :=
      List.mem_map.mpr ⟨_, hmem_edge, rfl⟩
    exact hDirs_list _ hmem_dirs hdiff_ne


theorem ortho_nudge_breaks_midpoint_collinearity : ∀ (W_prev U_s V_s : R3) (P_suf : List R3),
      1 ≤ P_suf.length →
      projXY U_s ≠ projXY V_s →
      projXY (P_suf.getD (P_suf.length - 1) 0) ≠ projXY U_s →
      ∃ (τ_col : ℝ) (σ_col : ℝ → ℝ),
        ∀ (τ σ : ℝ),
          τ ≠ τ_col →
          σ ≠ σ_col τ →
          ¬ AllMidpointsCollinear ([W_prev, U_s, orthoNudgePt U_s V_s τ σ, V_s] ++ P_suf) :=
by
  intro W_prev U_s V_s P_suf hPsuf hUV _hLastU
  set w_prev : ℝ × ℝ := projXY W_prev
  set u_s : ℝ × ℝ := projXY U_s
  set v_s : ℝ × ℝ := projXY V_s
  set d : ℝ × ℝ := v_s - u_s
  set L_sq : ℝ := d.1 ^ 2 + d.2 ^ 2
  have hL_ne : L_sq ≠ 0 := by
    intro hL0
    have hd1_sq : d.1 ^ 2 = 0 := by
      dsimp only [L_sq] at hL0
      nlinarith [sq_nonneg d.1, sq_nonneg d.2]
    have hd2_sq : d.2 ^ 2 = 0 := by
      dsimp only [L_sq] at hL0
      nlinarith [sq_nonneg d.1, sq_nonneg d.2]
    have hd1 : d.1 = 0 := sq_eq_zero_iff.mp hd1_sq
    have hd2 : d.2 = 0 := sq_eq_zero_iff.mp hd2_sq
    apply hUV
    rw [Prod.ext_iff]
    dsimp only [d, Prod.fst_sub, Prod.snd_sub] at hd1 hd2
    exact ⟨by linarith, by linarith⟩
  refine ⟨0, fun _ => det2D d (w_prev - u_s) / L_sq, ?_⟩
  intro τ σ _hτ hσ
  have h_lin : σ * L_sq - det2D d (w_prev - u_s) ≠ 0 := by
    intro heq
    apply hσ
    dsimp only
    exact (eq_div_iff hL_ne).mpr (sub_eq_zero.mp heq)
  set M_s : R3 := orthoNudgePt U_s V_s τ σ
  set m_s : ℝ × ℝ := projXY M_s
  have hm_s1 : m_s.1 = (1 / 2 - τ) * u_s.1 + (1 / 2 + τ) * v_s.1 + σ * (-d.2) := by
    simp [m_s, M_s, orthoNudgePt, projXY, BraidClosure.mkR3, u_s, v_s, d]
  have hm_s2 : m_s.2 = (1 / 2 - τ) * u_s.2 + (1 / 2 + τ) * v_s.2 + σ * d.1 := by
    simp [m_s, M_s, orthoNudgePt, projXY, BraidClosure.mkR3, u_s, v_s, d]
  set P_new : List R3 := [W_prev, U_s, M_s, V_s] ++ P_suf
  have hP_len : P_new.length = P_suf.length + 4 := by
    simp [P_new]
  have h0 : 0 < P_new.length := by omega
  have h1 : 1 < P_new.length := by omega
  have h2 : 2 < P_new.length := by omega
  have h3 : 3 < P_new.length := by omega
  have hm0 : (0 + 1) % P_new.length = 1 := Nat.mod_eq_of_lt h1
  have hm1 : (1 + 1) % P_new.length = 2 := Nat.mod_eq_of_lt h2
  have hm2 : (2 + 1) % P_new.length = 3 := Nat.mod_eq_of_lt h3
  set m₀ : ℝ × ℝ := ((w_prev.1 + u_s.1) / 2, (w_prev.2 + u_s.2) / 2)
  set m₁ : ℝ × ℝ := ((u_s.1 + m_s.1) / 2, (u_s.2 + m_s.2) / 2)
  set m₂ : ℝ × ℝ := ((m_s.1 + v_s.1) / 2, (m_s.2 + v_s.2) / 2)
  have h_det_mid : 4 * det2D (m₂ - m₁) (m₁ - m₀) = σ * L_sq - det2D d (w_prev - u_s) := by
    unfold det2D
    dsimp only [m₀, m₁, m₂, L_sq, Prod.fst_sub, Prod.snd_sub]
    rw [hm_s1, hm_s2]
    dsimp only [d, Prod.fst_sub, Prod.snd_sub]
    ring
  intro hCol
  rcases hCol with ⟨p, q, hpq, hcol⟩
  set w : ℝ × ℝ := q - p
  have hw_ne : w.1 ≠ 0 ∨ w.2 ≠ 0 := by
    by_cases hw1 : w.1 = 0
    · right
      intro hw2
      apply hpq
      rw [Prod.ext_iff]
      dsimp only [w, Prod.fst_sub, Prod.snd_sub] at hw1 hw2
      exact ⟨by linarith, by linarith⟩
    · exact Or.inl hw1
  have e₀ := hcol 0 h0
  have e₁ := hcol 1 h1
  have e₂ := hcol 2 h2
  dsimp only at e₀ e₁ e₂
  rw [hm0] at e₀
  rw [hm1] at e₁
  rw [hm2] at e₂
  have hg0 : P_new.getD 0 0 = W_prev := rfl
  have hg1 : P_new.getD 1 0 = U_s := rfl
  have hg2 : P_new.getD 2 0 = M_s := rfl
  have hg3 : P_new.getD 3 0 = V_s := rfl
  rw [hg0, hg1] at e₀
  rw [hg1, hg2] at e₁
  rw [hg2, hg3] at e₂
  change det2D w (m₀ - p) = 0 at e₀
  change det2D w (m₁ - p) = 0 at e₁
  change det2D w (m₂ - p) = 0 at e₂
  have hid1 : w.1 * det2D (m₂ - m₁) (m₁ - m₀) = 0 := by
    calc w.1 * det2D (m₂ - m₁) (m₁ - m₀)
        = (m₂.1 - m₁.1) * (det2D w (m₁ - p) - det2D w (m₀ - p)) -
          (m₁.1 - m₀.1) * (det2D w (m₂ - p) - det2D w (m₁ - p)) := by
            unfold det2D
            dsimp only [Prod.fst_sub, Prod.snd_sub]
            ring
      _ = 0 := by rw [e₀, e₁, e₂]; ring
  have hid2 : w.2 * det2D (m₂ - m₁) (m₁ - m₀) = 0 := by
    calc w.2 * det2D (m₂ - m₁) (m₁ - m₀)
        = (m₂.2 - m₁.2) * (det2D w (m₁ - p) - det2D w (m₀ - p)) -
          (m₁.2 - m₀.2) * (det2D w (m₂ - p) - det2D w (m₁ - p)) := by
            unfold det2D
            dsimp only [Prod.fst_sub, Prod.snd_sub]
            ring
      _ = 0 := by rw [e₀, e₁, e₂]; ring
  have hdet0 : det2D (m₂ - m₁) (m₁ - m₀) = 0 := by
    rcases hw_ne with hw1 | hw2
    · exact (mul_eq_zero.mp hid1).resolve_left hw1
    · exact (mul_eq_zero.mp hid2).resolve_left hw2
  apply h_lin
  rw [← h_det_mid, hdet0, mul_zero]


theorem simultaneous_preserving_tri_midpoint_nudge : ∀ (X₁ X₂ : List (List R3)) (hlen : X₁.length = X₂.length)
      (c_star : Fin X₁.length) (W_prev U_s V_s : R3) (P_suf : List R3) (K_avoid : Set R3),
      IsRegularPolygonalLink X₁ →
      IsRegularPolygonalLink X₂ →
      1 ≤ P_suf.length →
      IsCompact K_avoid →
      X₁[c_star.val]'c_star.isLt = [W_prev, U_s, V_s] ++ P_suf →
      X₂[c_star.val]'(hlen ▸ c_star.isLt) = [W_prev, U_s, V_s] ++ P_suf →
      Disjoint (plPolyImage ([W_prev, U_s, V_s] ++ P_suf)) K_avoid →
      (∀ c : Fin X₁.length, c ≠ c_star →
        polyEdgeMid2D (X₁[c.val]'c.isLt) 0 ∉ segment ℝ (projXY U_s) (projXY V_s)) →
      (∀ c : Fin X₂.length, c.val ≠ c_star.val →
        polyEdgeMid2D (X₂[c.val]'c.isLt) 0 ∉ segment ℝ (projXY U_s) (projXY V_s)) →
      ∃ M_s : R3,
        let P_new := [W_prev, U_s, M_s, V_s] ++ P_suf
        AtomicRegularStep X₁ (X₁.set c_star.val P_new) ∧
        AtomicRegularStep X₂ (X₂.set c_star.val P_new) ∧
        IsRegularPolygonalLink (X₁.set c_star.val P_new) ∧
        IsRegularPolygonalLink (X₂.set c_star.val P_new) ∧
        ¬ AllMidpointsCollinear P_new ∧
        Disjoint (plPolyImage P_new) K_avoid :=
by
  have getElem_eq_getD_zero : ∀ (P : List R3) (k : ℕ) (hk : k < P.length),
      P[k]'hk = P.getD k 0 := by
    intro P k hk
    simp [List.getD, List.getElem?_eq_getElem hk]

  intro X₁ X₂ hlen c_star W_prev U_s V_s P_suf K_avoid
    hReg₁ hReg₂ hPsuf_len hK_compact hX₁_c hX₂_c hDisj_old hMid₁ hMid₂

  set P_old : List R3 := [W_prev, U_s, V_s] ++ P_suf
  have hP_old_len : P_old.length = 3 + P_suf.length := by
    simp [P_old]
    omega
  have hP_old_ge4 : 4 ≤ P_old.length := by omega
  have hP_ne0 : P_old.length ≠ 0 := by omega
  have hP_mem₁ : P_old ∈ X₁ := by
    rw [← hX₁_c]
    exact List.getElem_mem c_star.isLt

  have hNonVert_getD : ∀ k < P_old.length,
      projXY (P_old.getD k 0) ≠ projXY (P_old.getD ((k + 1) % P_old.length) 0) := by
    intro k hk
    have hnv := hReg₁.2.1 P_old hP_mem₁ ⟨k, hk⟩
    dsimp only at hnv
    rw [getElem_eq_getD_zero, getElem_eq_getD_zero] at hnv
    exact hnv.symm

  have hWU_ne : projXY W_prev ≠ projXY U_s := by
    have h := hNonVert_getD 0 (by omega)
    have hm : (0 + 1) % P_old.length = 1 := Nat.mod_eq_of_lt (by omega)
    rw [hm] at h
    simpa [P_old, List.getD] using h

  have hUV_ne : projXY U_s ≠ projXY V_s := by
    have h := hNonVert_getD 1 (by omega)
    have hm : (1 + 1) % P_old.length = 2 := Nat.mod_eq_of_lt (by omega)
    rw [hm] at h
    simpa [P_old, List.getD] using h

  have hVP0_ne : projXY V_s ≠ projXY (P_suf.getD 0 0) := by
    have h := hNonVert_getD 2 (by omega)
    have hm : (2 + 1) % P_old.length = 0 + 1 + 1 + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hm] at h
    simpa [P_old, List.getD] using h

  have hn_gt1 : (1 : ℝ) < (P_old.length : ℝ) := by
    exact_mod_cast (show 1 < P_old.length by omega)
  have hn_pos : (0 : ℝ) < (P_old.length : ℝ) := by linarith

  have hpl1 : plCurve P_old 1 = U_s := by
    have hfl_div : Int.floor ((1 : ℝ) / (P_old.length : ℝ)) = 0 :=
      Int.floor_eq_zero_iff.mpr ⟨by positivity, (div_lt_one hn_pos).mpr hn_gt1⟩
    unfold plCurve
    rw [dif_neg hP_ne0]
    dsimp only
    have hs : (1 : ℝ) - (P_old.length : ℝ) * (Int.floor ((1 : ℝ) / (P_old.length : ℝ)) : ℝ) = 1 := by
      rw [hfl_div]
      simp
    simp only [hs, getElem_eq_getD_zero]
    have hfl1 : (Int.floor (1 : ℝ)).toNat = 1 := by norm_num
    have hmod1 : 1 % P_old.length = 1 := Nat.mod_eq_of_lt (by omega)
    rw [hfl1, hmod1]
    simp [P_old, List.getD]

  have hLastU_ne : projXY (P_suf.getD (P_suf.length - 1) 0) ≠ projXY U_s := by
    intro heq
    have hk_lt : P_old.length - 1 < (X₁[c_star.val]'c_star.isLt).length := by
      rw [hX₁_c]
      omega
    have hs_mem : (1 : ℝ) ∈ Set.Ico (0 : ℝ) ((X₁[c_star.val]'c_star.isLt).length : ℝ) := by
      rw [hX₁_c]
      exact ⟨by norm_num, hn_gt1⟩
    have hxy : projXY ((X₁[c_star.val]'c_star.isLt)[P_old.length - 1]'hk_lt) =
        projXY (plCurve (X₁[c_star.val]'c_star.isLt) 1) := by
      rw [getElem_eq_getD_zero]
      change projXY ((X₁[c_star.val]'c_star.isLt).getD (P_old.length - 1) 0) =
        projXY (plCurve (X₁[c_star.val]'c_star.isLt) 1)
      rw [hX₁_c]
      change projXY (P_old.getD (P_old.length - 1) 0) = projXY (plCurve P_old 1)
      rw [hpl1]
      have hsub : P_old.length - 1 = (P_suf.length - 1) + 1 + 1 + 1 := by omega
      rw [hsub]
      simpa [P_old, List.getD] using heq
    have hs_eq := (hReg₁.2.2.1 c_star ⟨P_old.length - 1, hk_lt⟩ c_star 1 hs_mem hxy).2
    dsimp only at hs_eq
    have h_nat : 1 = P_old.length - 1 := by exact_mod_cast hs_eq
    omega

  let c_star₂ : Fin X₂.length := ⟨c_star.val, hlen ▸ c_star.isLt⟩
  have hX₂_c' : X₂[c_star₂.val]'c_star₂.isLt = [W_prev, U_s, V_s] ++ P_suf := hX₂_c
  have hMid₂' : ∀ c : Fin X₂.length, c ≠ c_star₂ →
      polyEdgeMid2D (X₂[c.val]'c.isLt) 0 ∉ segment ℝ (projXY U_s) (projXY V_s) := by
    intro c hc
    exact hMid₂ c (fun hv => hc (Fin.ext hv))

  obtain ⟨δ₁, hδ₁_pos, h3D₁⟩ :=
    tri_sliver_3d_disjoint_and_embedded X₁ c_star W_prev U_s V_s P_suf K_avoid
      hReg₁.1 hPsuf_len hWU_ne hVP0_ne hK_compact hX₁_c hDisj_old

  obtain ⟨δ₂, hδ₂_pos, h3D₂⟩ :=
    tri_sliver_3d_disjoint_and_embedded X₂ c_star₂ W_prev U_s V_s P_suf ∅
      hReg₂.1 hPsuf_len hWU_ne hVP0_ne isCompact_empty hX₂_c' (Set.disjoint_empty _)

  obtain ⟨badTau₁, h2D₁⟩ :=
    single_link_ortho_sliver_preserving_and_regular X₁ c_star W_prev U_s V_s P_suf
      hReg₁ hPsuf_len hX₁_c hMid₁

  obtain ⟨badTau₂, h2D₂⟩ :=
    single_link_ortho_sliver_preserving_and_regular X₂ c_star₂ W_prev U_s V_s P_suf
      hReg₂ hPsuf_len hX₂_c' hMid₂'

  obtain ⟨τ_col, σ_col, hNotCol⟩ :=
    ortho_nudge_breaks_midpoint_collinearity W_prev U_s V_s P_suf hPsuf_len hUV_ne hLastU_ne

  have hTau_inf :
      (Set.Ioo (-1 / 4 : ℝ) (1 / 4) \ {x : ℝ | x ∈ τ_col :: (badTau₁ ++ badTau₂)}).Infinite :=
    Set.Infinite.sdiff
      (Set.Ioo_infinite (by norm_num : (-1 / 4 : ℝ) < 1 / 4))
      (List.finite_toSet (τ_col :: (badTau₁ ++ badTau₂)))

  obtain ⟨τ, hτ_ioo, hτ_not_mem⟩ := hTau_inf.nonempty
  simp only [Set.mem_setOf_eq, List.mem_cons, List.mem_append, not_or] at hτ_not_mem
  obtain ⟨hτ_ne_col, hτ_not1, hτ_not2⟩ := hτ_not_mem

  obtain ⟨σ_max₁, badSigma₁, hσ₁_pos, hσ₁_spec⟩ := h2D₁ τ hτ_ioo hτ_not1
  obtain ⟨σ_max₂, badSigma₂, hσ₂_pos, hσ₂_spec⟩ := h2D₂ τ hτ_ioo hτ_not2

  set d := projXY V_s - projXY U_s
  set N_perp : R3 := BraidClosure.mkR3 (-d.2) d.1 0
  set δ_min : ℝ := min δ₁ δ₂
  have hδ_min_pos : 0 < δ_min := lt_min hδ₁_pos hδ₂_pos
  have hN_denom_pos : 0 < ‖N_perp‖ + 1 := by
    have := norm_nonneg N_perp
    linarith
  set σ_3D : ℝ := δ_min / (‖N_perp‖ + 1)
  have hσ_3D_pos : 0 < σ_3D := div_pos hδ_min_pos hN_denom_pos
  set σ_lim : ℝ := min (min σ_max₁ σ_max₂) σ_3D
  have hσ_lim_pos : 0 < σ_lim := lt_min (lt_min hσ₁_pos hσ₂_pos) hσ_3D_pos

  have hSigma_inf :
      (Set.Ioo (0 : ℝ) σ_lim \ {x : ℝ | x ∈ σ_col τ :: (badSigma₁ ++ badSigma₂)}).Infinite :=
    Set.Infinite.sdiff
      (Set.Ioo_infinite hσ_lim_pos)
      (List.finite_toSet (σ_col τ :: (badSigma₁ ++ badSigma₂)))

  obtain ⟨σ, hσ_ioo, hσ_not_mem⟩ := hSigma_inf.nonempty
  simp only [Set.mem_setOf_eq, List.mem_cons, List.mem_append, not_or] at hσ_not_mem
  obtain ⟨hσ_ne_col, hσ_not1, hσ_not2⟩ := hσ_not_mem
  have hσ_pos : 0 < σ := hσ_ioo.1
  have hσ_lt_lim : σ < σ_lim := hσ_ioo.2
  have hσ_lt_min12 : σ < min σ_max₁ σ_max₂ :=
    lt_of_lt_of_le hσ_lt_lim (min_le_left _ _)
  have hσ_lt1 : σ < σ_max₁ := lt_of_lt_of_le hσ_lt_min12 (min_le_left _ _)
  have hσ_lt2 : σ < σ_max₂ := lt_of_lt_of_le hσ_lt_min12 (min_le_right _ _)
  have hσ_lt_3D : σ < σ_3D := lt_of_lt_of_le hσ_lt_lim (min_le_right _ _)

  set M_s : R3 := orthoNudgePt U_s V_s τ σ
  set P_new : List R3 := [W_prev, U_s, M_s, V_s] ++ P_suf

  set α : ℝ := 1 / 2 + τ
  have hα_icc : α ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by dsimp [α]; linarith [hτ_ioo.1], by dsimp [α]; linarith [hτ_ioo.2]⟩
  have h1α : 1 - α = 1 / 2 - τ := by
    dsimp [α]
    ring
  have hMs_eq : (1 - α) • U_s + α • V_s + σ • N_perp = M_s := by
    rw [h1α]
    rfl

  have hE_norm_lt_min : ‖σ • N_perp‖ < δ_min := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hσ_pos]
    have hmul : σ * (‖N_perp‖ + 1) < δ_min := by
      calc σ * (‖N_perp‖ + 1)
          < (δ_min / (‖N_perp‖ + 1)) * (‖N_perp‖ + 1) :=
            mul_lt_mul_of_pos_right hσ_lt_3D hN_denom_pos
        _ = δ_min := div_mul_cancel₀ δ_min hN_denom_pos.ne'
    nlinarith [norm_nonneg N_perp]
  have hE_lt_δ₁ : ‖σ • N_perp‖ < δ₁ := lt_of_lt_of_le hE_norm_lt_min (min_le_left δ₁ δ₂)
  have hE_lt_δ₂ : ‖σ • N_perp‖ < δ₂ := lt_of_lt_of_le hE_norm_lt_min (min_le_right δ₁ δ₂)

  obtain ⟨hDet, hPrev, hNext, hUp₁⟩ := hσ₁_spec σ ⟨hσ_pos, hσ_lt1⟩ hσ_not1
  obtain ⟨_, _, _, hUp₂⟩ := hσ₂_spec σ ⟨hσ_pos, hσ_lt2⟩ hσ_not2

  have h3D₁_inst := h3D₁ α (σ • N_perp) hα_icc hE_lt_δ₁
  dsimp only at h3D₁_inst
  rw [hMs_eq] at h3D₁_inst
  obtain ⟨hInt₁, hDisjComp₁, hEmbY₁, hDisjK⟩ := h3D₁_inst hDet hPrev hNext

  have h3D₂_inst := h3D₂ α (σ • N_perp) hα_icc hE_lt_δ₂
  dsimp only at h3D₂_inst
  rw [hMs_eq] at h3D₂_inst
  obtain ⟨hInt₂, hDisjComp₂, hEmbY₂, _⟩ := h3D₂_inst hDet hPrev hNext

  obtain ⟨hRegY₁, hStep₁⟩ := hUp₁ hInt₁ hDisjComp₁ hEmbY₁
  obtain ⟨hRegY₂, hStep₂⟩ := hUp₂ hInt₂ hDisjComp₂ hEmbY₂
  have hNotCol_Pnew : ¬ AllMidpointsCollinear P_new :=
    hNotCol τ σ hτ_ne_col hσ_ne_col

  exact ⟨M_s, hStep₁, hStep₂, hRegY₁, hRegY₂, hNotCol_Pnew, hDisjK⟩

