import ChallengeDeps
import Mathlib
import Submission.Defs.TraceSibling.Part03
import Submission.TraceSibling.Part34

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem over_strand_vertical_lift_simple (A_col A_col2 C_col2 C_col : R3) (u_mid V_rest : List R3) (z_hi t : ℝ) :
    let overOld : List R3 := [A_col2] ++ u_mid ++ [C_col2]
    let bgChain : List R3 := [C_col] ++ V_rest ++ [A_col]
    let V_src : List R3 := [A_col] ++ overOld ++ [C_col] ++ V_rest
    let V_lift : List R3 :=
      [A_col] ++
        overOld.map (fun v => BraidClosure.mkR3 (v 0) (v 1) ((1 - t) * v 2 + t * z_hi)) ++
        [C_col] ++ V_rest
    t ∈ Set.Icc (0 : ℝ) 1 →
    1 ≤ V_rest.length →
    IsSimplePoly V_src →
    (∀ v ∈ V_src, projZ v < z_hi) →
    projXY A_col ≠ projXY A_col2 →
    projXY C_col2 ≠ projXY C_col →
    IsOpenSimpleChain2D (overOld.map projXY) →
    Disjoint (segment ℝ (projXY A_col) (projXY A_col2))
             (segment ℝ (projXY C_col2) (projXY C_col)) →
    segment ℝ (projXY A_col) (projXY A_col2) ∩
      openChainSet2D (overOld.map projXY) ⊆ {projXY A_col2} →
    segment ℝ (projXY C_col2) (projXY C_col) ∩
      openChainSet2D (overOld.map projXY) ⊆ {projXY C_col2} →
    (∀ (j : ℕ) (hj : j + 1 < bgChain.length),
      let s_bg := segment ℝ (projXY (bgChain[j]'(Nat.lt_of_succ_lt hj)))
                            (projXY (bgChain[j + 1]'hj))
      (j + 2 < bgChain.length →
        Disjoint (segment ℝ (projXY A_col) (projXY A_col2)) s_bg) ∧
      (j + 2 = bgChain.length →
        projXY (bgChain[j]'(Nat.lt_of_succ_lt hj)) ≠ projXY A_col ∧
        segment ℝ (projXY A_col) (projXY A_col2) ∩ s_bg ⊆ {projXY A_col}) ∧
      (j = 0 →
        projXY C_col ≠ projXY (bgChain[j + 1]'hj) ∧
        segment ℝ (projXY C_col2) (projXY C_col) ∩ s_bg ⊆ {projXY C_col}) ∧
      (1 ≤ j →
        Disjoint (segment ℝ (projXY C_col2) (projXY C_col)) s_bg)) →
    (∀ (i : ℕ) (hi : i + 1 < overOld.length)
       (j : ℕ) (hj : j + 1 < bgChain.length)
       (α : ℝ) (_ : α ∈ Set.Icc (0 : ℝ) 1)
       (β : ℝ) (_ : β ∈ Set.Icc (0 : ℝ) 1),
      let p := (1 - α) • (overOld[i]'(Nat.lt_of_succ_lt hi)) + α • (overOld[i + 1]'hi)
      let q := (1 - β) • (bgChain[j]'(Nat.lt_of_succ_lt hj)) + β • (bgChain[j + 1]'hj)
      projXY p = projXY q → projZ q < projZ p) →
    IsSimplePoly V_lift :=
by
  dsimp only
  set overOld : List R3 := [A_col2] ++ u_mid ++ [C_col2]
  set bgChain : List R3 := [C_col] ++ V_rest ++ [A_col]
  set V_src : List R3 := [A_col] ++ overOld ++ [C_col] ++ V_rest
  set liftAt : R3 → R3 := fun v => BraidClosure.mkR3 (v 0) (v 1) ((1 - t) * v 2 + t * z_hi)
  set V_lift : List R3 := [A_col] ++ overOld.map liftAt ++ [C_col] ++ V_rest
  intro ht hVrest_len hSimp_src hZ_lt hNeA hNeC hChainOld
    hDisjCol hInterOldA hInterOldC hColBg hOverZ

  
  have hGetEq : ∀ {α : Type} (M : List α) (a b : ℕ) (ha : a < M.length) (hb : b < M.length),
      a = b → M[a]'ha = M[b]'hb := by
    rintro α M a _ ha _ rfl
    rfl

  
  have hPlCurve_decomp : ∀ (V : List R3) (_ : 3 ≤ V.length) (s : ℝ)
      (hs : s ∈ Set.Ico (0 : ℝ) (V.length : ℝ)),
      let k : ℕ := (Int.floor s).toNat
      let α : ℝ := s - (k : ℝ)
      ∃ (hk : k < V.length),
        α ∈ Set.Ico (0 : ℝ) 1 ∧
        s = (k : ℝ) + α ∧
        plCurve V s =
          (1 - α) • (V[k]'hk) +
            α • (V[(k + 1) % V.length]'(Nat.mod_lt _ (by omega))) := by
    intro V hLen s hs
    dsimp only
    set k : ℕ := (Int.floor s).toNat
    set α : ℝ := s - (k : ℝ)
    have hV_ne : V.length ≠ 0 := by omega
    have hV_pos_R : (0 : ℝ) < (V.length : ℝ) := by
      exact_mod_cast (show 0 < V.length by omega)
    have hfloor_div : Int.floor (s / (V.length : ℝ)) = 0 := by
      rw [Int.floor_eq_iff]
      refine ⟨?_, ?_⟩
      · simp only [Int.cast_zero]
        exact div_nonneg hs.1 (le_of_lt hV_pos_R)
      · simp only [Int.cast_zero, zero_add]
        exact (div_lt_one hV_pos_R).mpr hs.2
    have hfloor_nonneg : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs.1
    have hfloor_lt : Int.floor s < (V.length : ℤ) :=
      Int.floor_lt.mpr (by exact_mod_cast hs.2)
    have hk : k < V.length := by dsimp [k]; omega
    have hk_int : (k : ℤ) = Int.floor s := by dsimp [k]; omega
    have hk_real : (k : ℝ) = ((Int.floor s : ℤ) : ℝ) := by exact_mod_cast hk_int
    have hα_mem : α ∈ Set.Ico (0 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · dsimp [α]; rw [hk_real]; linarith [Int.floor_le s]
      · dsimp [α]; rw [hk_real]; linarith [Int.lt_floor_add_one s]
    have hs_eq : s = (k : ℝ) + α := by dsimp [α]; ring
    refine ⟨hk, hα_mem, hs_eq, ?_⟩
    unfold plCurve
    rw [dif_neg hV_ne]
    dsimp only
    set s' : ℝ := s - (V.length : ℝ) * (Int.floor (s / (V.length : ℝ)) : ℝ)
    have hs'_eq : s' = s := by
      dsimp [s']
      rw [hfloor_div]
      simp
    have hk'_eq : (Int.floor s').toNat = k := by rw [hs'_eq]
    have hα'_eq : s' - (((Int.floor s').toNat : ℕ) : ℝ) = α := by
      rw [hs'_eq]
    have hv0 :
        V[(Int.floor s').toNat % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hV_ne)) =
          V[k]'hk := by
      apply hGetEq
      rw [hk'_eq]
      exact Nat.mod_eq_of_lt hk
    have hv1 :
        V[((Int.floor s').toNat + 1) % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hV_ne)) =
          V[(k + 1) % V.length]'(Nat.mod_lt _ (by omega)) := by
      apply hGetEq
      rw [hk'_eq]
    rw [hα'_eq, hv0, hv1]

  have hPlCurve_eval : ∀ (V : List R3) (_ : 3 ≤ V.length) (k : ℕ) (hk : k < V.length)
      (α : ℝ) (hα : α ∈ Set.Ico (0 : ℝ) 1),
      (k : ℝ) + α ∈ Set.Ico (0 : ℝ) (V.length : ℝ) ∧
      plCurve V ((k : ℝ) + α) =
        (1 - α) • (V[k]'hk) +
          α • (V[(k + 1) % V.length]'(Nat.mod_lt _ (by omega))) := by
    intro V hLen k hk α hα
    have hs_mem : (k : ℝ) + α ∈ Set.Ico (0 : ℝ) (V.length : ℝ) := by
      refine ⟨?_, ?_⟩
      · have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith [hα.1]
      · have hk1 : k + 1 ≤ V.length := hk
        have hk1_R : (k : ℝ) + 1 ≤ (V.length : ℝ) := by exact_mod_cast hk1
        linarith [hα.2]
    obtain ⟨hk', _, _, hval⟩ := hPlCurve_decomp V hLen ((k : ℝ) + α) hs_mem
    have hfloor : Int.floor ((k : ℝ) + α) = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      simp only [Int.cast_natCast]
      exact ⟨by linarith [hα.1], by linarith [hα.2]⟩
    have hk'_eq : (Int.floor ((k : ℝ) + α)).toNat = k := by
      rw [hfloor]
      omega
    have hα'_eq : ((k : ℝ) + α) - (((Int.floor ((k : ℝ) + α)).toNat : ℕ) : ℝ) = α := by
      rw [hk'_eq]
      ring
    refine ⟨hs_mem, ?_⟩
    have hv0 : V[(Int.floor ((k : ℝ) + α)).toNat]'hk' = V[k]'hk := by
      apply hGetEq
      exact hk'_eq
    have hv1 :
        V[((Int.floor ((k : ℝ) + α)).toNat + 1) % V.length]'(Nat.mod_lt _ (by omega)) =
          V[(k + 1) % V.length]'(Nat.mod_lt _ (by omega)) := by
      apply hGetEq
      rw [hk'_eq]
    rw [hval, hα'_eq, hv0, hv1]

  have hNatFracInj : ∀ (a b : ℕ) (x y : ℝ),
      x ∈ Set.Ico (0 : ℝ) 1 → y ∈ Set.Ico (0 : ℝ) 1 →
      (a : ℝ) + x = (b : ℝ) + y → a = b := by
    intro a b x y hx hy heq
    rcases lt_trichotomy a b with hab | hab | hab
    · have hab' : a + 1 ≤ b := hab
      have hle : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab'
      linarith [hx.2, hy.1]
    · exact hab
    · have hab' : b + 1 ≤ a := hab
      have hle : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hab'
      linarith [hy.2, hx.1]

  have hAffineInj : ∀ {u w : R3} {α β : ℝ},
      u ≠ w → (1 - α) • u + α • w = (1 - β) • u + β • w → α = β := by
    intro u w α β hne hEq
    have hsmul : (α - β) • (w - u) = 0 := by
      calc (α - β) • (w - u)
          = ((1 - α) • u + α • w) - ((1 - β) • u + β • w) := by
              simp only [sub_smul, one_smul, smul_sub]
              abel
        _ = 0 := sub_eq_zero.mpr hEq
    have hsub_ne : w - u ≠ 0 := sub_ne_zero.mpr hne.symm
    rcases smul_eq_zero.mp hsmul with h0 | h0
    · linarith
    · exact False.elim (hsub_ne h0)

  
  have hLift_xy : ∀ v : R3, projXY (liftAt v) = projXY v := by
    intro v
    simp [liftAt, BraidClosure.mkR3, projXY]

  have hLift_z : ∀ v : R3, projZ (liftAt v) = (1 - t) * projZ v + t * z_hi := by
    intro v
    simp [liftAt, BraidClosure.mkR3, projZ]

  have hProjXY_comb : ∀ (u w : R3) (α : ℝ),
      projXY ((1 - α) • u + α • w) = (1 - α) • projXY u + α • projXY w := by
    intro u w α
    ext <;> simp [projXY]

  have hProjZ_comb : ∀ (u w : R3) (α : ℝ),
      projZ ((1 - α) • u + α • w) = (1 - α) * projZ u + α * projZ w := by
    intro u w α
    simp [projZ]

  have hProjXY_mem_seg : ∀ {u w X : R3},
      X ∈ segment ℝ u w → projXY X ∈ segment ℝ (projXY u) (projXY w) := by
    intro u w X hX
    rw [segment_eq_image ℝ] at hX ⊢
    rcases hX with ⟨α, hα, rfl⟩
    exact ⟨α, hα, (hProjXY_comb u w α).symm⟩

  have hDisj_of_projXY : ∀ {u₁ w₁ u₂ w₂ : R3},
      Disjoint (segment ℝ (projXY u₁) (projXY w₁)) (segment ℝ (projXY u₂) (projXY w₂)) →
      Disjoint (segment ℝ u₁ w₁) (segment ℝ u₂ w₂) := by
    intro u₁ w₁ u₂ w₂ hDisj
    rw [Set.disjoint_left] at hDisj ⊢
    intro X hX1 hX2
    exact hDisj (hProjXY_mem_seg hX1) (hProjXY_mem_seg hX2)

  have hEq_of_projXY_mem_seg : ∀ {u w X v : R3},
      projXY u ≠ projXY w →
      X ∈ segment ℝ u w →
      v ∈ segment ℝ u w →
      projXY X = projXY v →
      X = v := by
    intro u w X v hNe hX hv hEq
    rw [segment_eq_image ℝ] at hX hv
    rcases hX with ⟨α, _, rfl⟩
    rcases hv with ⟨β, _, rfl⟩
    dsimp only at hEq ⊢
    rw [hProjXY_comb, hProjXY_comb] at hEq
    have hsmul : (α - β) • (projXY w - projXY u) = 0 := by
      ext
      · have h1 := congrArg Prod.fst hEq
        simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, Prod.fst_zero, smul_eq_mul] at h1 ⊢
        calc (α - β) * ((projXY w).1 - (projXY u).1)
            = ((1 - α) * (projXY u).1 + α * (projXY w).1) -
              ((1 - β) * (projXY u).1 + β * (projXY w).1) := by ring
          _ = 0 := sub_eq_zero.mpr h1
      · have h2 := congrArg Prod.snd hEq
        simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, Prod.snd_zero, smul_eq_mul] at h2 ⊢
        calc (α - β) * ((projXY w).2 - (projXY u).2)
            = ((1 - α) * (projXY u).2 + α * (projXY w).2) -
              ((1 - β) * (projXY u).2 + β * (projXY w).2) := by ring
          _ = 0 := sub_eq_zero.mpr h2
    have hsub_ne : projXY w - projXY u ≠ 0 := sub_ne_zero.mpr hNe.symm
    have hαβ : α = β := by
      rcases smul_eq_zero.mp hsmul with h0 | h0
      · linarith
      · exact False.elim (hsub_ne h0)
    rw [hαβ]

  
  let L : ℕ := overOld.length
  let R : ℕ := V_rest.length
  let B : ℕ := bgChain.length
  let N : ℕ := V_src.length
  let C2D : List (ℝ × ℝ) := overOld.map projXY

  have hL_eq : L = u_mid.length + 2 := by simp [L, overOld]
  have hL_ge2 : 2 ≤ L := by omega
  have hR_ge1 : 1 ≤ R := hVrest_len
  have hB_eq : B = R + 2 := by simp [B, bgChain, R]
  have hN_eq : N = 1 + L + 1 + R := by
    simp [N, V_src, L, R]
    omega
  have hN_ge5 : 5 ≤ N := by omega
  have hN_pos : 0 < N := by omega
  have hN_lift : V_lift.length = N := by
    simp [V_lift, N, V_src]
    omega
  have hC2D_len_eq : C2D.length = L := by simp [C2D, L]

  have hOver_0 : overOld[0]'(by omega) = A_col2 := by
    simp [overOld]

  have hOver_last : overOld[L - 1]'(by omega) = C_col2 := by
    have hOver_snoc : overOld = ([A_col2] ++ u_mid) ++ [C_col2] := by
      simp [overOld, List.append_assoc]
    have hge : ([A_col2] ++ u_mid).length ≤ L - 1 := by simp [hL_eq]
    have hlt : L - 1 < (([A_col2] ++ u_mid) ++ [C_col2]).length := by simp [hL_eq]
    calc overOld[L - 1]'(by omega)
        = (([A_col2] ++ u_mid) ++ [C_col2])[L - 1]'hlt := by simp only [hOver_snoc]
      _ = [C_col2][(L - 1) - ([A_col2] ++ u_mid).length]'(by simp [hL_eq]) :=
          List.getElem_append_right hge
      _ = [C_col2][0]'(by simp) := by
          apply hGetEq
          simp only [List.length_append, List.length_singleton, hL_eq]
          omega
      _ = C_col2 := rfl

  have hZ_over : ∀ (i : ℕ) (hi : i < L), projZ (overOld[i]'hi) < z_hi := by
    intro i hi
    have hmem_over : overOld[i]'hi ∈ overOld := List.getElem_mem hi
    have hmem_src : overOld[i]'hi ∈ V_src := by simp [V_src, hmem_over]
    exact hZ_lt _ hmem_src

  have hBg_cons : bgChain = C_col :: (V_rest ++ [A_col]) := by simp [bgChain]
  have hSrc_cons : V_src = A_col :: (overOld ++ (C_col :: V_rest)) := by simp [V_src]
  have hLift_cons : V_lift = A_col :: (overOld.map liftAt ++ (C_col :: V_rest)) := by simp [V_lift]

  have hBg_0 : bgChain[0]'(by omega) = C_col := by
    simp [hBg_cons]

  have hBg_mid : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjR : j ≤ R) (hjB : j < B),
      bgChain[j]'hjB = V_rest[j - 1]'(by omega) := by
    intro j hj1 hjR hjB
    have hlt1 : (j - 1) + 1 < (C_col :: (V_rest ++ [A_col])).length := by
      simp only [List.length_cons, List.length_append, List.length_singleton]
      change (j - 1) + 1 < R + 1 + 1
      omega
    have hlt2 : j - 1 < V_rest.length := by change j - 1 < R; omega
    calc bgChain[j]'hjB
        = (C_col :: (V_rest ++ [A_col]))[(j - 1) + 1]'hlt1 := by
            simp only [hBg_cons]
            apply hGetEq
            omega
      _ = (V_rest ++ [A_col])[j - 1]'(by simp only [List.length_append, List.length_singleton]; change j - 1 < R + 1; omega) := rfl
      _ = V_rest[j - 1]'hlt2 := List.getElem_append_left hlt2

  have hBg_last : bgChain[R + 1]'(by omega) = A_col := by
    have hlt1 : R + 1 < (C_col :: (V_rest ++ [A_col])).length := by simp [R]
    have hge : V_rest.length ≤ R := le_refl R
    calc bgChain[R + 1]'(by omega)
        = (C_col :: (V_rest ++ [A_col]))[R + 1]'hlt1 := by simp only [hBg_cons]
      _ = (V_rest ++ [A_col])[R]'(by simp [R]) := rfl
      _ = [A_col][R - V_rest.length]'(by simp [R]) := List.getElem_append_right hge
      _ = [A_col][0]'(by simp) := by
          apply hGetEq
          exact Nat.sub_self R
      _ = A_col := rfl

  have hSrc_0 : V_src[0]'(by omega) = A_col := by simp [hSrc_cons]
  have hLift_0 : V_lift[0]'(by omega) = A_col := by simp [hLift_cons]

  have hLift_over : ∀ (i : ℕ) (hi : i < L) (hk : 1 + i < V_lift.length),
      V_lift[1 + i]'hk = liftAt (overOld[i]'hi) := by
    intro i hi hk
    have hi_map : i < (overOld.map liftAt).length := by simp [L, hi]
    have hlt1 : i + 1 < (A_col :: (overOld.map liftAt ++ (C_col :: V_rest))).length := by
      simp only [List.length_cons, List.length_append, List.length_map]
      change i + 1 < L + (R + 1) + 1
      omega
    calc V_lift[1 + i]'hk
        = (A_col :: (overOld.map liftAt ++ (C_col :: V_rest)))[i + 1]'hlt1 := by
            simp only [hLift_cons]
            apply hGetEq
            exact Nat.add_comm 1 i
      _ = (overOld.map liftAt ++ (C_col :: V_rest))[i]'(by simp only [List.length_append, List.length_map, List.length_cons]; change i < L + (R + 1); omega) := rfl
      _ = (overOld.map liftAt)[i]'hi_map := List.getElem_append_left hi_map
      _ = liftAt (overOld[i]'hi) := by simp

  have hSrc_C : V_src[L + 1]'(by omega) = C_col := by
    have hlt1 : L + 1 < (A_col :: (overOld ++ (C_col :: V_rest))).length := by simp [L]
    have hge : overOld.length ≤ L := le_refl L
    calc V_src[L + 1]'(by omega)
        = (A_col :: (overOld ++ (C_col :: V_rest)))[L + 1]'hlt1 := by simp only [hSrc_cons]
      _ = (overOld ++ (C_col :: V_rest))[L]'(by simp [L]) := rfl
      _ = (C_col :: V_rest)[L - overOld.length]'(by simp [L]) := List.getElem_append_right hge
      _ = (C_col :: V_rest)[0]'(by simp) := by
          apply hGetEq
          exact Nat.sub_self L
      _ = C_col := rfl

  have hLift_C : V_lift[L + 1]'(by omega) = C_col := by
    have hlt1 : L + 1 < (A_col :: (overOld.map liftAt ++ (C_col :: V_rest))).length := by simp [L]
    have hge : (overOld.map liftAt).length ≤ L := by simp [L]
    calc V_lift[L + 1]'(by omega)
        = (A_col :: (overOld.map liftAt ++ (C_col :: V_rest)))[L + 1]'hlt1 := by simp only [hLift_cons]
      _ = (overOld.map liftAt ++ (C_col :: V_rest))[L]'(by simp [L]) := rfl
      _ = (C_col :: V_rest)[L - (overOld.map liftAt).length]'(by simp [L]) := List.getElem_append_right hge
      _ = (C_col :: V_rest)[0]'(by simp) := by
          apply hGetEq
          simp only [List.length_map]
          exact Nat.sub_self L
      _ = C_col := rfl

  have hSrc_rest : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjR : j ≤ R) (hk : L + 1 + j < N) (hjB : j < B),
      V_src[L + 1 + j]'hk = bgChain[j]'hjB := by
    intro j hj1 hjR hk hjB
    have hlt1 : (L + j) + 1 < (A_col :: (overOld ++ (C_col :: V_rest))).length := by
      simp only [List.length_cons, List.length_append]
      change (L + j) + 1 < L + (R + 1) + 1
      omega
    have hge : overOld.length ≤ L + j := by change L ≤ L + j; omega
    have hj_eq : (L + j) - overOld.length = (j - 1) + 1 := by change (L + j) - L = (j - 1) + 1; omega
    calc V_src[L + 1 + j]'hk
        = (A_col :: (overOld ++ (C_col :: V_rest)))[(L + j) + 1]'hlt1 := by
            simp only [hSrc_cons]
            apply hGetEq
            omega
      _ = (overOld ++ (C_col :: V_rest))[L + j]'(by simp only [List.length_append, List.length_cons]; change L + j < L + (R + 1); omega) := rfl
      _ = (C_col :: V_rest)[(L + j) - overOld.length]'(by simp only [List.length_cons]; change (L + j) - L < R + 1; omega) :=
            List.getElem_append_right hge
      _ = (C_col :: V_rest)[(j - 1) + 1]'(by simp only [List.length_cons]; change (j - 1) + 1 < R + 1; omega) := by
            apply hGetEq
            exact hj_eq
      _ = V_rest[j - 1]'(by change j - 1 < R; omega) := rfl
      _ = bgChain[j]'hjB := (hBg_mid j hj1 hjR hjB).symm

  have hLift_rest : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjR : j ≤ R) (hk : L + 1 + j < V_lift.length) (hjB : j < B),
      V_lift[L + 1 + j]'hk = bgChain[j]'hjB := by
    intro j hj1 hjR hk hjB
    have hlt1 : (L + j) + 1 < (A_col :: (overOld.map liftAt ++ (C_col :: V_rest))).length := by
      simp only [List.length_cons, List.length_append, List.length_map]
      change (L + j) + 1 < L + (R + 1) + 1
      omega
    have hge : (overOld.map liftAt).length ≤ L + j := by simp only [List.length_map]; change L ≤ L + j; omega
    have hj_eq : (L + j) - (overOld.map liftAt).length = (j - 1) + 1 := by
      simp only [List.length_map]
      change (L + j) - L = (j - 1) + 1
      omega
    calc V_lift[L + 1 + j]'hk
        = (A_col :: (overOld.map liftAt ++ (C_col :: V_rest)))[(L + j) + 1]'hlt1 := by
            simp only [hLift_cons]
            apply hGetEq
            omega
      _ = (overOld.map liftAt ++ (C_col :: V_rest))[L + j]'(by simp only [List.length_append, List.length_map, List.length_cons]; change L + j < L + (R + 1); omega) := rfl
      _ = (C_col :: V_rest)[(L + j) - (overOld.map liftAt).length]'(by simp only [List.length_map, List.length_cons]; change (L + j) - L < R + 1; omega) :=
            List.getElem_append_right hge
      _ = (C_col :: V_rest)[(j - 1) + 1]'(by simp only [List.length_cons]; change (j - 1) + 1 < R + 1; omega) := by
            apply hGetEq
            exact hj_eq
      _ = V_rest[j - 1]'(by change j - 1 < R; omega) := rfl
      _ = bgChain[j]'hjB := (hBg_mid j hj1 hjR hjB).symm

  have hBg_align : ∀ (j : ℕ) (hj : j < B),
      ∀ (hmS : (L + 1 + j) % N < N) (hmL : (L + 1 + j) % N < V_lift.length),
      V_src[(L + 1 + j) % N]'hmS = bgChain[j]'hj ∧
      V_lift[(L + 1 + j) % N]'hmL = bgChain[j]'hj := by
    intro j hj hmS hmL
    by_cases hj0 : j = 0
    · subst hj0
      have hmod : (L + 1 + 0) % N = L + 1 := Nat.mod_eq_of_lt (by omega)
      constructor
      · calc V_src[(L + 1 + 0) % N]'hmS
            = V_src[L + 1]'(by omega) := by apply hGetEq; exact hmod
          _ = C_col := hSrc_C
          _ = bgChain[0]'(by omega) := hBg_0.symm
      · calc V_lift[(L + 1 + 0) % N]'hmL
            = V_lift[L + 1]'(by omega) := by apply hGetEq; exact hmod
          _ = C_col := hLift_C
          _ = bgChain[0]'(by omega) := hBg_0.symm
    · by_cases hjR : j ≤ R
      · have hj1 : 1 ≤ j := by omega
        have hmod : (L + 1 + j) % N = L + 1 + j := Nat.mod_eq_of_lt (by omega)
        constructor
        · calc V_src[(L + 1 + j) % N]'hmS
              = V_src[L + 1 + j]'(by omega) := by apply hGetEq; exact hmod
            _ = bgChain[j]'hj := hSrc_rest j hj1 hjR (by omega) hj
        · calc V_lift[(L + 1 + j) % N]'hmL
              = V_lift[L + 1 + j]'(by omega) := by apply hGetEq; exact hmod
            _ = bgChain[j]'hj := hLift_rest j hj1 hjR (by omega) hj
      · have hj_last : j = R + 1 := by omega
        have hsum_N : L + 1 + j = N := by omega
        have hmod : (L + 1 + j) % N = 0 := by rw [hsum_N, Nat.mod_self]
        constructor
        · calc V_src[(L + 1 + j) % N]'hmS
              = V_src[0]'(by omega) := by apply hGetEq; exact hmod
            _ = A_col := hSrc_0
            _ = bgChain[R + 1]'(by omega) := hBg_last.symm
            _ = bgChain[j]'hj := by apply hGetEq; exact hj_last.symm
        · calc V_lift[(L + 1 + j) % N]'hmL
              = V_lift[0]'(by omega) := by apply hGetEq; exact hmod
            _ = A_col := hLift_0
            _ = bgChain[R + 1]'(by omega) := hBg_last.symm
            _ = bgChain[j]'hj := by apply hGetEq; exact hj_last.symm

  
  let E_src : ∀ (k : ℕ), k < N → Set R3 := fun k hk =>
    segment ℝ (V_src[k]'hk) (V_src[(k + 1) % N]'(Nat.mod_lt _ hN_pos))
  let E_lift : ∀ (k : ℕ), k < N → Set R3 := fun k hk =>
    segment ℝ (V_lift[k]'(by rw [hN_lift]; exact hk))
      (V_lift[(k + 1) % N]'(by rw [hN_lift]; exact Nat.mod_lt _ hN_pos))

  
  have hNeq_src : ∀ (k : ℕ) (hk : k < N),
      V_src[k]'hk ≠ V_src[(k + 1) % N]'(Nat.mod_lt _ hN_pos) := by
    intro k hk hEq
    have h0_mem : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_refl 0, zero_lt_one⟩
    obtain ⟨hs1, hpl1⟩ := hPlCurve_eval V_src hSimp_src.1 k hk 0 h0_mem
    obtain ⟨hs2, hpl2⟩ :=
      hPlCurve_eval V_src hSimp_src.1 ((k + 1) % N) (Nat.mod_lt _ hN_pos) 0 h0_mem
    have hpl1' : plCurve V_src ((k : ℝ) + 0) = V_src[k]'hk := by
      rw [hpl1]
      simp
    have hpl2' : plCurve V_src ((((k + 1) % N : ℕ) : ℝ) + 0) =
        V_src[(k + 1) % N]'(Nat.mod_lt _ hN_pos) := by
      rw [hpl2]
      simp
    have hs_eq : (k : ℝ) + 0 = (((k + 1) % N : ℕ) : ℝ) + 0 :=
      hSimp_src.2 _ hs1 _ hs2 (hpl1'.trans (hEq.trans hpl2'.symm))
    have hk_eq : k = (k + 1) % N :=
      hNatFracInj k ((k + 1) % N) 0 0 h0_mem h0_mem hs_eq
    by_cases hk1 : k + 1 < N
    · rw [Nat.mod_eq_of_lt hk1] at hk_eq
      omega
    · have hk_N : k + 1 = N := by omega
      rw [hk_N, Nat.mod_self] at hk_eq
      omega

  have hParam_src : ∀ (k : ℕ) (hk : k < N) (X : R3),
      X ∈ E_src k hk →
      ∃ (m : ℕ) (_ : m < N) (γ : ℝ) (_ : γ ∈ Set.Ico (0 : ℝ) 1),
        (m : ℝ) + γ ∈ Set.Ico (0 : ℝ) (V_src.length : ℝ) ∧
        plCurve V_src ((m : ℝ) + γ) = X ∧
        (m = k ∨ (m = (k + 1) % N ∧ X = V_src[(k + 1) % N]'(Nat.mod_lt _ hN_pos))) := by
    intro k hk X hX
    dsimp only [E_src] at hX
    rw [segment_eq_image ℝ] at hX
    rcases hX with ⟨α, hα, hX_eq⟩
    dsimp only at hX_eq
    by_cases hα1 : α < 1
    · have hα_Ico : α ∈ Set.Ico (0 : ℝ) 1 := ⟨hα.1, hα1⟩
      obtain ⟨hs_mem, hpl⟩ := hPlCurve_eval V_src hSimp_src.1 k hk α hα_Ico
      exact ⟨k, hk, α, hα_Ico, hs_mem, hpl.trans hX_eq, Or.inl rfl⟩
    · have hα_eq1 : α = 1 := by linarith [hα.2]
      have hX_v : X = V_src[(k + 1) % N]'(Nat.mod_lt _ hN_pos) := by
        rw [← hX_eq, hα_eq1]
        simp
      have h0_mem : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_refl 0, zero_lt_one⟩
      obtain ⟨hs_mem, hpl⟩ :=
        hPlCurve_eval V_src hSimp_src.1 ((k + 1) % N) (Nat.mod_lt _ hN_pos) 0 h0_mem
      have hpl' : plCurve V_src ((((k + 1) % N : ℕ) : ℝ) + 0) = X := by
        rw [hpl, hX_v]
        simp
      exact ⟨(k + 1) % N, Nat.mod_lt _ hN_pos, 0, h0_mem, hs_mem, hpl', Or.inr ⟨rfl, hX_v⟩⟩

  have hInter_src : ∀ (m₁ m₂ : ℕ) (hm₁ : m₁ < N) (hm₂ : m₂ < N),
      m₁ ≠ m₂ →
      ∀ (X : R3), X ∈ E_src m₁ hm₁ → X ∈ E_src m₂ hm₂ →
      ((m₁ + 1) % N = m₂ ∧ X = V_src[(m₁ + 1) % N]'(Nat.mod_lt _ hN_pos)) ∨
      ((m₂ + 1) % N = m₁ ∧ X = V_src[(m₂ + 1) % N]'(Nat.mod_lt _ hN_pos)) := by
    intro m₁ m₂ hm₁ hm₂ hne X hX1 hX2
    obtain ⟨a₁, _, γ₁, hγ₁, hs₁, hpl₁, hcase₁⟩ := hParam_src m₁ hm₁ X hX1
    obtain ⟨a₂, _, γ₂, hγ₂, hs₂, hpl₂, hcase₂⟩ := hParam_src m₂ hm₂ X hX2
    have hs_eq : (a₁ : ℝ) + γ₁ = (a₂ : ℝ) + γ₂ :=
      hSimp_src.2 _ hs₁ _ hs₂ (hpl₁.trans hpl₂.symm)
    have ha_eq : a₁ = a₂ := hNatFracInj a₁ a₂ γ₁ γ₂ hγ₁ hγ₂ hs_eq
    rcases hcase₁ with rfl | ⟨ha₁_eq, hX_eq₁⟩
    · rcases hcase₂ with rfl | ⟨ha₂_eq, hX_eq₂⟩
      · exact False.elim (hne ha_eq)
      · exact Or.inr ⟨ha₂_eq.symm.trans ha_eq.symm, hX_eq₂⟩
    · rcases hcase₂ with rfl | ⟨ha₂_eq, _⟩
      · exact Or.inl ⟨ha₁_eq.symm.trans ha_eq, hX_eq₁⟩
      · exfalso
        have hmod_eq : (m₁ + 1) % N = (m₂ + 1) % N :=
          ha₁_eq.symm.trans (ha_eq.trans ha₂_eq)
        by_cases h1 : m₁ + 1 < N <;> by_cases h2 : m₂ + 1 < N
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod_eq
          omega
        · have hm2N : m₂ + 1 = N := by omega
          rw [Nat.mod_eq_of_lt h1, hm2N, Nat.mod_self] at hmod_eq
          omega
        · have hm1N : m₁ + 1 = N := by omega
          rw [hm1N, Nat.mod_self, Nat.mod_eq_of_lt h2] at hmod_eq
          omega
        · omega

  have hLift_1 : V_lift[1]'(by omega) = liftAt A_col2 := by
    calc V_lift[1]'(by omega)
        = V_lift[1 + 0]'(by omega) := by apply hGetEq; rfl
      _ = liftAt (overOld[0]'(by omega)) := hLift_over 0 (by omega) (by omega)
      _ = liftAt A_col2 := congrArg liftAt hOver_0

  have hLift_L : V_lift[L]'(by omega) = liftAt C_col2 := by
    calc V_lift[L]'(by omega)
        = V_lift[1 + (L - 1)]'(by omega) := by apply hGetEq; omega
      _ = liftAt (overOld[L - 1]'(by omega)) := hLift_over (L - 1) (by omega) (by omega)
      _ = liftAt C_col2 := congrArg liftAt hOver_last

  have hE_G1 : ∀ (hk : 0 < N), E_lift 0 hk = segment ℝ A_col (liftAt A_col2) := by
    intro hk
    dsimp only [E_lift]
    have hmod1 : (0 + 1) % N = 1 := Nat.mod_eq_of_lt (by omega)
    have h1 : V_lift[(0 + 1) % N]'(by rw [hN_lift]; exact Nat.mod_lt _ hN_pos) = liftAt A_col2 := by
      calc V_lift[(0 + 1) % N]'(by rw [hN_lift]; exact Nat.mod_lt _ hN_pos)
          = V_lift[1]'(by omega) := by apply hGetEq; exact hmod1
        _ = liftAt A_col2 := hLift_1
    rw [hLift_0, h1]

  have hE_G2 : ∀ (i : ℕ) (hi : i + 1 < L) (hk : 1 + i < N),
      E_lift (1 + i) hk =
        segment ℝ (liftAt (overOld[i]'(Nat.lt_of_succ_lt hi))) (liftAt (overOld[i + 1]'hi)) := by
    intro i hi hk
    dsimp only [E_lift]
    have hmod : (1 + i + 1) % N = 1 + (i + 1) := by
      rw [show 1 + i + 1 = 1 + (i + 1) by omega]
      exact Nat.mod_eq_of_lt (by omega)
    have h0_eq : V_lift[1 + i]'(by rw [hN_lift]; exact hk) =
        liftAt (overOld[i]'(Nat.lt_of_succ_lt hi)) :=
      hLift_over i (Nat.lt_of_succ_lt hi) _
    have h1_eq : V_lift[(1 + i + 1) % N]'(by rw [hN_lift]; exact Nat.mod_lt _ hN_pos) =
        liftAt (overOld[i + 1]'hi) := by
      calc V_lift[(1 + i + 1) % N]'(by rw [hN_lift]; exact Nat.mod_lt _ hN_pos)
          = V_lift[1 + (i + 1)]'(by omega) := by apply hGetEq; exact hmod
        _ = liftAt (overOld[i + 1]'hi) := hLift_over (i + 1) hi (by omega)
    rw [h0_eq, h1_eq]

  have hE_G3 : ∀ (hk : L < N), E_lift L hk = segment ℝ (liftAt C_col2) C_col := by
    intro hk
    dsimp only [E_lift]
    have hmod : (L + 1) % N = L + 1 := Nat.mod_eq_of_lt (by omega)
    have h1_eq : V_lift[(L + 1) % N]'(by rw [hN_lift]; exact Nat.mod_lt _ hN_pos) = C_col := by
      calc V_lift[(L + 1) % N]'(by rw [hN_lift]; exact Nat.mod_lt _ hN_pos)
          = V_lift[L + 1]'(by omega) := by apply hGetEq; exact hmod
        _ = C_col := hLift_C
    rw [hLift_L, h1_eq]

  have hE_G4_bg : ∀ (j : ℕ) (hj : j + 1 < B) (hk : L + 1 + j < N),
      E_lift (L + 1 + j) hk =
        segment ℝ (bgChain[j]'(Nat.lt_of_succ_lt hj)) (bgChain[j + 1]'hj) := by
    intro j hj hk
    dsimp only [E_lift]
    have hmod0 : L + 1 + j = (L + 1 + j) % N := (Nat.mod_eq_of_lt hk).symm
    have hmod1 : (L + 1 + j + 1) % N = (L + 1 + (j + 1)) % N := by
      rw [show L + 1 + j + 1 = L + 1 + (j + 1) by omega]
    have h0_eq : V_lift[L + 1 + j]'(by rw [hN_lift]; exact hk) = bgChain[j]'(Nat.lt_of_succ_lt hj) := by
      calc V_lift[L + 1 + j]'(by rw [hN_lift]; exact hk)
          = V_lift[(L + 1 + j) % N]'(by rw [hN_lift]; exact Nat.mod_lt _ hN_pos) := by
              apply hGetEq; exact hmod0
        _ = bgChain[j]'(Nat.lt_of_succ_lt hj) :=
              (hBg_align j (Nat.lt_of_succ_lt hj) (Nat.mod_lt _ hN_pos) _).2
    have h1_eq : V_lift[(L + 1 + j + 1) % N]'(by rw [hN_lift]; exact Nat.mod_lt _ hN_pos) =
        bgChain[j + 1]'hj := by
      calc V_lift[(L + 1 + j + 1) % N]'(by rw [hN_lift]; exact Nat.mod_lt _ hN_pos)
          = V_lift[(L + 1 + (j + 1)) % N]'(by rw [hN_lift]; exact Nat.mod_lt _ hN_pos) := by
              apply hGetEq; exact hmod1
        _ = bgChain[j + 1]'hj :=
              (hBg_align (j + 1) hj (Nat.mod_lt _ hN_pos) _).2
    rw [h0_eq, h1_eq]

  have hE_G4_src : ∀ (j : ℕ) (hj : j + 1 < B) (hk : L + 1 + j < N),
      E_lift (L + 1 + j) hk = E_src (L + 1 + j) hk := by
    intro j hj hk
    rw [hE_G4_bg j hj hk]
    dsimp only [E_src]
    have hmod0 : L + 1 + j = (L + 1 + j) % N := (Nat.mod_eq_of_lt hk).symm
    have hmod1 : (L + 1 + j + 1) % N = (L + 1 + (j + 1)) % N := by
      rw [show L + 1 + j + 1 = L + 1 + (j + 1) by omega]
    have h0_eq : V_src[L + 1 + j]'hk = bgChain[j]'(Nat.lt_of_succ_lt hj) := by
      calc V_src[L + 1 + j]'hk
          = V_src[(L + 1 + j) % N]'(Nat.mod_lt _ hN_pos) := by apply hGetEq; exact hmod0
        _ = bgChain[j]'(Nat.lt_of_succ_lt hj) :=
              (hBg_align j (Nat.lt_of_succ_lt hj) (Nat.mod_lt _ hN_pos)
                (by rw [hN_lift]; exact Nat.mod_lt _ hN_pos)).1
    have h1_eq : V_src[(L + 1 + j + 1) % N]'(Nat.mod_lt _ hN_pos) = bgChain[j + 1]'hj := by
      calc V_src[(L + 1 + j + 1) % N]'(Nat.mod_lt _ hN_pos)
          = V_src[(L + 1 + (j + 1)) % N]'(Nat.mod_lt _ hN_pos) := by apply hGetEq; exact hmod1
        _ = bgChain[j + 1]'hj :=
              (hBg_align (j + 1) hj (Nat.mod_lt _ hN_pos)
                (by rw [hN_lift]; exact Nat.mod_lt _ hN_pos)).1
    rw [h0_eq, h1_eq]

  have hVert_G4 : ∀ (k : ℕ) (hkL : L + 1 ≤ k) (hkN : k < N),
      V_lift[k]'(by rw [hN_lift]; exact hkN) = V_src[k]'hkN := by
    intro k hkL hkN
    let j : ℕ := k - (L + 1)
    have hjB : j < B := by omega
    have hk_eq : k = (L + 1 + j) % N := by
      rw [show L + 1 + j = k by omega]
      exact (Nat.mod_eq_of_lt hkN).symm
    have hPair := hBg_align j hjB (Nat.mod_lt _ hN_pos)
      (by rw [hN_lift]; exact Nat.mod_lt _ hN_pos)
    calc V_lift[k]'(by rw [hN_lift]; exact hkN)
        = V_lift[(L + 1 + j) % N]'(by rw [hN_lift]; exact Nat.mod_lt _ hN_pos) := by
            apply hGetEq; exact hk_eq
      _ = bgChain[j]'hjB := hPair.2
      _ = V_src[(L + 1 + j) % N]'(Nat.mod_lt _ hN_pos) := hPair.1.symm
      _ = V_src[k]'hkN := by apply hGetEq; exact hk_eq.symm

  have hIdxSplit : ∀ (k : ℕ), k < N →
      k = 0 ∨
      (∃ (i : ℕ) (_ : i + 1 < L), k = 1 + i) ∨
      k = L ∨
      (∃ (j : ℕ) (_ : j + 1 < B), k = L + 1 + j) := by
    intro k hk
    by_cases hk0 : k = 0
    · exact Or.inl hk0
    · by_cases hkL : k < L
      · exact Or.inr (Or.inl ⟨k - 1, by omega, by omega⟩)
      · by_cases hk_eqL : k = L
        · exact Or.inr (Or.inr (Or.inl hk_eqL))
        · exact Or.inr (Or.inr (Or.inr ⟨k - (L + 1), by omega, by omega⟩))

  
  rcases hChainOld with ⟨_, hC2D_ne, hC2D_adj, hC2D_disj⟩

  have hSeg_sub_openChain : ∀ (i : ℕ) (hi : i + 1 < L),
      segment ℝ (projXY (overOld[i]'(Nat.lt_of_succ_lt hi))) (projXY (overOld[i + 1]'hi)) ⊆
        openChainSet2D C2D := by
    intro i hi p hp
    have hiC : i + 1 < C2D.length := by rw [hC2D_len_eq]; exact hi
    have hpC : p ∈ segment ℝ (C2D[i]'(Nat.lt_of_succ_lt hiC)) (C2D[i + 1]'hiC) := by
      simpa [C2D] using hp
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hiC, hpC⟩⟩

  have hStart_not_mem_tail : ∀ (i : ℕ) (hi1 : 1 ≤ i) (hi : i + 1 < L),
      projXY A_col2 ∉
        segment ℝ (projXY (overOld[i]'(Nat.lt_of_succ_lt hi))) (projXY (overOld[i + 1]'hi)) := by
    intro i hi1 hi hp
    have h01C : 0 + 1 < C2D.length := by rw [hC2D_len_eq]; omega
    have hiC : i + 1 < C2D.length := by rw [hC2D_len_eq]; exact hi
    have hC0_eq : C2D[0]'(Nat.lt_of_succ_lt h01C) = projXY A_col2 := by
      simp [C2D, hOver_0]
    have h0_mem : C2D[0]'(Nat.lt_of_succ_lt h01C) ∈
        segment ℝ (C2D[0]'(Nat.lt_of_succ_lt h01C)) (C2D[0 + 1]'h01C) :=
      left_mem_segment ℝ _ _
    have hpC : C2D[0]'(Nat.lt_of_succ_lt h01C) ∈
        segment ℝ (C2D[i]'(Nat.lt_of_succ_lt hiC)) (C2D[i + 1]'hiC) := by
      rw [hC0_eq]
      simpa [C2D] using hp
    by_cases hi_eq1 : i = 1
    · subst hi_eq1
      have h02C : 0 + 2 < C2D.length := hiC
      have hpC' : C2D[0]'(Nat.lt_of_succ_lt h01C) ∈
          segment ℝ (C2D[0 + 1]'h01C) (C2D[0 + 2]'h02C) := hpC
      have hEq01 : C2D[0]'(Nat.lt_of_succ_lt h01C) = C2D[0 + 1]'h01C :=
        Set.mem_singleton_iff.mp (hC2D_adj 0 h02C ⟨h0_mem, hpC'⟩)
      exact hC2D_ne 0 h01C hEq01
    · exact Set.disjoint_left.mp (hC2D_disj 0 i h01C hiC (by omega)) h0_mem hpC

  have hEnd_not_mem_init : ∀ (i : ℕ) (hi2 : i + 2 < L),
      projXY C_col2 ∉
        segment ℝ (projXY (overOld[i]'(by omega))) (projXY (overOld[i + 1]'(by omega))) := by
    intro i hi2 hp
    have hLastC : (L - 2) + 1 < C2D.length := by rw [hC2D_len_eq]; omega
    have hiC : i + 1 < C2D.length := by rw [hC2D_len_eq]; omega
    have hCL_eq : C2D[(L - 2) + 1]'hLastC = projXY C_col2 := by
      have hidx : (L - 2) + 1 = L - 1 := by omega
      calc C2D[(L - 2) + 1]'hLastC
          = C2D[L - 1]'(by rw [hC2D_len_eq]; omega) := by apply hGetEq; exact hidx
        _ = projXY (overOld[L - 1]'(by omega)) := by simp [C2D]
        _ = projXY C_col2 := congrArg projXY hOver_last
    have hL_mem : C2D[(L - 2) + 1]'hLastC ∈
        segment ℝ (C2D[L - 2]'(Nat.lt_of_succ_lt hLastC)) (C2D[(L - 2) + 1]'hLastC) :=
      right_mem_segment ℝ _ _
    have hpC : C2D[(L - 2) + 1]'hLastC ∈
        segment ℝ (C2D[i]'(Nat.lt_of_succ_lt hiC)) (C2D[i + 1]'hiC) := by
      rw [hCL_eq]
      simpa [C2D] using hp
    by_cases hi3 : i + 3 = L
    · have hi2C : i + 2 < C2D.length := by rw [hC2D_len_eq]; exact hi2
      have hC_step1 : C2D[L - 2]'(Nat.lt_of_succ_lt hLastC) = C2D[i + 1]'hiC := by
        apply hGetEq
        omega
      have hC_step2 : C2D[(L - 2) + 1]'hLastC = C2D[i + 2]'hi2C := by
        apply hGetEq
        omega
      have hSegEq :
          segment ℝ (C2D[L - 2]'(Nat.lt_of_succ_lt hLastC)) (C2D[(L - 2) + 1]'hLastC) =
            segment ℝ (C2D[i + 1]'hiC) (C2D[i + 2]'hi2C) := by
        rw [hC_step1, hC_step2]
      have hL_mem' : C2D[(L - 2) + 1]'hLastC ∈
          segment ℝ (C2D[i + 1]'hiC) (C2D[i + 2]'hi2C) := hSegEq ▸ hL_mem
      have hEq1 : C2D[(L - 2) + 1]'hLastC = C2D[i + 1]'hiC :=
        Set.mem_singleton_iff.mp (hC2D_adj i hi2C ⟨hpC, hL_mem'⟩)
      have hEq2 : C2D[L - 2]'(Nat.lt_of_succ_lt hLastC) = C2D[(L - 2) + 1]'hLastC :=
        hC_step1.trans hEq1.symm
      exact hC2D_ne (L - 2) hLastC hEq2
    · exact Set.disjoint_left.mp (hC2D_disj i (L - 2) hiC hLastC (by omega)) hpC hL_mem

  
  have hDisj_G2_G4 : ∀ (i : ℕ) (hi : i + 1 < L) (j : ℕ) (hj : j + 1 < B)
      (hk1 : 1 + i < N) (hk2 : L + 1 + j < N),
      Disjoint (E_lift (1 + i) hk1) (E_lift (L + 1 + j) hk2) := by
    intro i hi j hj hk1 hk2
    rw [Set.disjoint_left]
    intro X hX1 hX2
    rw [hE_G2 i hi hk1, segment_eq_image ℝ] at hX1
    rw [hE_G4_bg j hj hk2, segment_eq_image ℝ] at hX2
    rcases hX1 with ⟨α, hα, hX_α⟩
    rcases hX2 with ⟨β, hβ, hX_β⟩
    dsimp only at hX_α hX_β
    let u₀ : R3 := overOld[i]'(Nat.lt_of_succ_lt hi)
    let u₁ : R3 := overOld[i + 1]'hi
    let w₀ : R3 := bgChain[j]'(Nat.lt_of_succ_lt hj)
    let w₁ : R3 := bgChain[j + 1]'hj
    let p : R3 := (1 - α) • u₀ + α • u₁
    let q : R3 := (1 - β) • w₀ + β • w₁
    have hX_eq_lift : X = (1 - α) • liftAt u₀ + α • liftAt u₁ := hX_α.symm
    have hq_eq_X : q = X := hX_β
    have hXY_eq : projXY p = projXY q := by
      calc projXY p
          = (1 - α) • projXY u₀ + α • projXY u₁ := hProjXY_comb u₀ u₁ α
        _ = (1 - α) • projXY (liftAt u₀) + α • projXY (liftAt u₁) := by
              rw [hLift_xy u₀, hLift_xy u₁]
        _ = projXY ((1 - α) • liftAt u₀ + α • liftAt u₁) := (hProjXY_comb _ _ α).symm
        _ = projXY X := congrArg projXY hX_eq_lift.symm
        _ = projXY q := congrArg projXY hq_eq_X.symm
    have hZ_q_lt_p : projZ q < projZ p := hOverZ i hi j hj α hα β hβ hXY_eq
    have hu₀_z : projZ u₀ < z_hi := hZ_over i (Nat.lt_of_succ_lt hi)
    have hu₁_z : projZ u₁ < z_hi := hZ_over (i + 1) hi
    have hp_z : projZ p = (1 - α) * projZ u₀ + α * projZ u₁ := hProjZ_comb u₀ u₁ α
    have h1 : (1 - α) * projZ u₀ ≤ (1 - α) * z_hi :=
      mul_le_mul_of_nonneg_left (le_of_lt hu₀_z) (by linarith [hα.2])
    have h2 : α * projZ u₁ ≤ α * z_hi :=
      mul_le_mul_of_nonneg_left (le_of_lt hu₁_z) hα.1
    have hsum_zhi : (1 - α) * z_hi + α * z_hi = z_hi := by ring
    have hp_le_zhi : projZ p ≤ z_hi := by linarith
    have hq_z : projZ q = projZ p + t * (z_hi - projZ p) := by
      calc projZ q
          = projZ X := congrArg projZ hq_eq_X
        _ = projZ ((1 - α) • liftAt u₀ + α • liftAt u₁) := congrArg projZ hX_eq_lift
        _ = (1 - α) * projZ (liftAt u₀) + α * projZ (liftAt u₁) := hProjZ_comb _ _ α
        _ = (1 - α) * ((1 - t) * projZ u₀ + t * z_hi) +
              α * ((1 - t) * projZ u₁ + t * z_hi) := by rw [hLift_z u₀, hLift_z u₁]
        _ = (1 - t) * ((1 - α) * projZ u₀ + α * projZ u₁) + t * z_hi := by ring
        _ = (1 - t) * projZ p + t * z_hi := by rw [← hp_z]
        _ = projZ p + t * (z_hi - projZ p) := by ring
    have ht_nonneg : 0 ≤ t * (z_hi - projZ p) :=
      mul_nonneg ht.1 (by linarith)
    linarith

  
  have hPairInterLt : ∀ (k₁ k₂ : ℕ) (hk12 : k₁ < k₂) (hk₂ : k₂ < N) (X : R3),
      X ∈ E_lift k₁ (Nat.lt_trans hk12 hk₂) ∩ E_lift k₂ hk₂ →
      (k₂ = k₁ + 1 ∧ X = V_lift[k₂]'(by rw [hN_lift]; exact hk₂)) ∨
      (k₁ = 0 ∧ k₂ = N - 1 ∧ X = V_lift[0]'(by rw [hN_lift]; exact hN_pos)) := by
    intro k₁ k₂ hk12 hk₂ X ⟨hX1, hX2⟩
    have hk₁ : k₁ < N := Nat.lt_trans hk12 hk₂
    rcases hIdxSplit k₁ hk₁ with rfl | ⟨i₁, hi₁, rfl⟩ | rfl | ⟨j₁, hj₁, rfl⟩
    · 
      rcases hIdxSplit k₂ hk₂ with rfl | ⟨i, hi, rfl⟩ | rfl | ⟨j, hj, rfl⟩
      · omega
      · 
        rw [hE_G1 hk₁] at hX1
        rw [hE_G2 i hi hk₂] at hX2
        have hXY1 : projXY X ∈ segment ℝ (projXY A_col) (projXY A_col2) := by
          have h := hProjXY_mem_seg hX1
          rwa [hLift_xy A_col2] at h
        have hXY2_seg : projXY X ∈
            segment ℝ (projXY (overOld[i]'(Nat.lt_of_succ_lt hi))) (projXY (overOld[i + 1]'hi)) := by
          have h := hProjXY_mem_seg hX2
          rwa [hLift_xy, hLift_xy] at h
        have hXY2_chain : projXY X ∈ openChainSet2D C2D :=
          hSeg_sub_openChain i hi hXY2_seg
        have hXY_eq : projXY X = projXY A_col2 :=
          Set.mem_singleton_iff.mp (hInterOldA ⟨hXY1, hXY2_chain⟩)
        have hNeA_lift : projXY A_col ≠ projXY (liftAt A_col2) := by
          rwa [hLift_xy A_col2]
        have hX_eq : X = liftAt A_col2 :=
          hEq_of_projXY_mem_seg hNeA_lift hX1 (right_mem_segment ℝ _ _)
            (hXY_eq.trans (hLift_xy A_col2).symm)
        by_cases hi0 : i = 0
        · subst hi0
          left
          refine ⟨rfl, ?_⟩
          calc X = liftAt A_col2 := hX_eq
            _ = V_lift[1]'(by omega) := hLift_1.symm
            _ = V_lift[1 + 0]'(by rw [hN_lift]; exact hk₂) := by apply hGetEq; rfl
        · exfalso
          exact hStart_not_mem_tail i (by omega) hi (hXY_eq ▸ hXY2_seg)
      · 
        exfalso
        rw [hE_G1 hk₁] at hX1
        rw [hE_G3 hk₂] at hX2
        have hDisj3D : Disjoint (segment ℝ A_col (liftAt A_col2))
            (segment ℝ (liftAt C_col2) C_col) := by
          apply hDisj_of_projXY
          rwa [hLift_xy A_col2, hLift_xy C_col2]
        exact Set.disjoint_left.mp hDisj3D hX1 hX2
      · 
        rw [hE_G1 hk₁] at hX1
        rw [hE_G4_bg j hj hk₂] at hX2
        by_cases hj2 : j + 2 < B
        · exfalso
          have hDisj2D := (hColBg j hj).1 hj2
          have hDisj3D : Disjoint (segment ℝ A_col (liftAt A_col2))
              (segment ℝ (bgChain[j]'(Nat.lt_of_succ_lt hj)) (bgChain[j + 1]'hj)) := by
            apply hDisj_of_projXY
            rwa [hLift_xy A_col2]
          exact Set.disjoint_left.mp hDisj3D hX1 hX2
        · have hj_eq : j + 2 = B := by omega
          have hXY1 : projXY X ∈ segment ℝ (projXY A_col) (projXY A_col2) := by
            have h := hProjXY_mem_seg hX1
            rwa [hLift_xy A_col2] at h
          have hXY2 : projXY X ∈
              segment ℝ (projXY (bgChain[j]'(Nat.lt_of_succ_lt hj)))
                (projXY (bgChain[j + 1]'hj)) :=
            hProjXY_mem_seg hX2
          have hXY_eq : projXY X = projXY A_col :=
            Set.mem_singleton_iff.mp (((hColBg j hj).2.1 hj_eq).2 ⟨hXY1, hXY2⟩)
          have hNeA_lift : projXY A_col ≠ projXY (liftAt A_col2) := by
            rwa [hLift_xy A_col2]
          have hX_eq : X = A_col :=
            hEq_of_projXY_mem_seg hNeA_lift hX1 (left_mem_segment ℝ _ _) hXY_eq
          right
          exact ⟨rfl, by omega, hX_eq.trans hLift_0.symm⟩
    · 
      rcases hIdxSplit k₂ hk₂ with rfl | ⟨i₂, hi₂, rfl⟩ | rfl | ⟨j, hj, rfl⟩
      · omega
      · 
        have hi12 : i₁ < i₂ := by omega
        rw [hE_G2 i₁ hi₁ hk₁] at hX1
        rw [hE_G2 i₂ hi₂ hk₂] at hX2
        have hi₁C : i₁ + 1 < C2D.length := by rw [hC2D_len_eq]; exact hi₁
        have hi₂C : i₂ + 1 < C2D.length := by rw [hC2D_len_eq]; exact hi₂
        have hXY1 : projXY X ∈ segment ℝ (C2D[i₁]'(Nat.lt_of_succ_lt hi₁C)) (C2D[i₁ + 1]'hi₁C) := by
          have h := hProjXY_mem_seg hX1
          rw [hLift_xy, hLift_xy] at h
          simpa [C2D] using h
        have hXY2 : projXY X ∈ segment ℝ (C2D[i₂]'(Nat.lt_of_succ_lt hi₂C)) (C2D[i₂ + 1]'hi₂C) := by
          have h := hProjXY_mem_seg hX2
          rw [hLift_xy, hLift_xy] at h
          simpa [C2D] using h
        by_cases hstep : i₂ = i₁ + 1
        · subst hstep
          have hi₁2C : i₁ + 2 < C2D.length := hi₂C
          have hXY2' : projXY X ∈ segment ℝ (C2D[i₁ + 1]'hi₁C) (C2D[i₁ + 2]'hi₁2C) := hXY2
          have hXY_eq : projXY X = projXY (overOld[i₁ + 1]'hi₁) := by
            have h := Set.mem_singleton_iff.mp (hC2D_adj i₁ hi₁2C ⟨hXY1, hXY2'⟩)
            simpa [C2D] using h
          have hNe_i1 : projXY (liftAt (overOld[i₁]'(Nat.lt_of_succ_lt hi₁))) ≠
              projXY (liftAt (overOld[i₁ + 1]'hi₁)) := by
            rw [hLift_xy, hLift_xy]
            have hne := hC2D_ne i₁ hi₁C
            simpa [C2D] using hne
          have hX_eq : X = liftAt (overOld[i₁ + 1]'hi₁) :=
            hEq_of_projXY_mem_seg hNe_i1 hX1 (right_mem_segment ℝ _ _)
              (hXY_eq.trans (hLift_xy _).symm)
          left
          refine ⟨by omega, ?_⟩
          have hV : V_lift[1 + (i₁ + 1)]'(by rw [hN_lift]; exact hk₂) =
              liftAt (overOld[i₁ + 1]'hi₁) :=
            hLift_over (i₁ + 1) (Nat.lt_of_succ_lt hi₂) _
          exact hX_eq.trans hV.symm
        · exfalso
          exact Set.disjoint_left.mp (hC2D_disj i₁ i₂ hi₁C hi₂C (by omega)) hXY1 hXY2
      · 
        rw [hE_G2 i₁ hi₁ hk₁] at hX1
        rw [hE_G3 hk₂] at hX2
        have hXY1_seg : projXY X ∈
            segment ℝ (projXY (overOld[i₁]'(Nat.lt_of_succ_lt hi₁))) (projXY (overOld[i₁ + 1]'hi₁)) := by
          have h := hProjXY_mem_seg hX1
          rwa [hLift_xy, hLift_xy] at h
        have hXY1_chain : projXY X ∈ openChainSet2D C2D :=
          hSeg_sub_openChain i₁ hi₁ hXY1_seg
        have hXY2 : projXY X ∈ segment ℝ (projXY C_col2) (projXY C_col) := by
          have h := hProjXY_mem_seg hX2
          rwa [hLift_xy C_col2] at h
        have hXY_eq : projXY X = projXY C_col2 :=
          Set.mem_singleton_iff.mp (hInterOldC ⟨hXY2, hXY1_chain⟩)
        have hNeC_lift : projXY (liftAt C_col2) ≠ projXY C_col := by
          rwa [hLift_xy C_col2]
        have hX_eq : X = liftAt C_col2 :=
          hEq_of_projXY_mem_seg hNeC_lift hX2 (left_mem_segment ℝ _ _)
            (hXY_eq.trans (hLift_xy C_col2).symm)
        by_cases hi1_lt : i₁ + 2 < L
        · exfalso
          exact hEnd_not_mem_init i₁ hi1_lt (hXY_eq ▸ hXY1_seg)
        · left
          refine ⟨by omega, ?_⟩
          exact hX_eq.trans hLift_L.symm
      · 
        exfalso
        exact Set.disjoint_left.mp (hDisj_G2_G4 i₁ hi₁ j hj hk₁ hk₂) hX1 hX2
    · 
      rcases hIdxSplit k₂ hk₂ with rfl | ⟨i₂, hi₂, rfl⟩ | rfl | ⟨j, hj, rfl⟩
      · omega
      · omega
      · omega
      · 
        rw [hE_G3 hk₁] at hX1
        rw [hE_G4_bg j hj hk₂] at hX2
        by_cases hj0 : j = 0
        · subst hj0
          have hXY1 : projXY X ∈ segment ℝ (projXY C_col2) (projXY C_col) := by
            have h := hProjXY_mem_seg hX1
            rwa [hLift_xy C_col2] at h
          have hXY2 : projXY X ∈
              segment ℝ (projXY (bgChain[0]'(Nat.lt_of_succ_lt hj)))
                (projXY (bgChain[0 + 1]'hj)) :=
            hProjXY_mem_seg hX2
          have hXY_eq : projXY X = projXY C_col :=
            Set.mem_singleton_iff.mp (((hColBg 0 hj).2.2.1 rfl).2 ⟨hXY1, hXY2⟩)
          have hNeC_lift : projXY (liftAt C_col2) ≠ projXY C_col := by
            rwa [hLift_xy C_col2]
          have hX_eq : X = C_col :=
            hEq_of_projXY_mem_seg hNeC_lift hX1 (right_mem_segment ℝ _ _) hXY_eq
          left
          refine ⟨by omega, ?_⟩
          calc X = C_col := hX_eq
            _ = V_lift[L + 1]'(by omega) := hLift_C.symm
            _ = V_lift[L + 1 + 0]'(by rw [hN_lift]; exact hk₂) := by apply hGetEq; omega
        · exfalso
          have hDisj2D := (hColBg j hj).2.2.2 (by omega)
          have hDisj3D : Disjoint (segment ℝ (liftAt C_col2) C_col)
              (segment ℝ (bgChain[j]'(Nat.lt_of_succ_lt hj)) (bgChain[j + 1]'hj)) := by
            apply hDisj_of_projXY
            rwa [hLift_xy C_col2]
          exact Set.disjoint_left.mp hDisj3D hX1 hX2
    · 
      rcases hIdxSplit k₂ hk₂ with rfl | ⟨i₂, hi₂, rfl⟩ | rfl | ⟨j₂, hj₂, rfl⟩
      · omega
      · omega
      · omega
      · 
        rw [hE_G4_src j₁ hj₁ hk₁] at hX1
        rw [hE_G4_src j₂ hj₂ hk₂] at hX2
        set m₁ : ℕ := L + 1 + j₁
        set m₂ : ℕ := L + 1 + j₂
        have hm1_ne_m21 : (m₂ + 1) % N ≠ m₁ := by
          by_cases hm2_lt : m₂ + 1 < N
          · rw [Nat.mod_eq_of_lt hm2_lt]
            omega
          · have hm2_eq : m₂ + 1 = N := by omega
            rw [hm2_eq, Nat.mod_self]
            omega
        rcases hInter_src m₁ m₂ hk₁ hk₂ (by omega) X hX1 hX2 with
            ⟨h12, hX_src⟩ | ⟨h21, _⟩
        · have hm1_lt : m₁ + 1 < N := by omega
          have hstep : m₂ = m₁ + 1 := by
            rw [Nat.mod_eq_of_lt hm1_lt] at h12
            exact h12.symm
          have hX_m2 : X = V_src[m₂]'hk₂ := by
            refine hX_src.trans ?_
            apply hGetEq
            exact h12
          left
          exact ⟨hstep, hX_m2.trans (hVert_G4 m₂ (by omega) hk₂).symm⟩
        · exact False.elim (hm1_ne_m21 h21)

  
  have hNeq_lift : ∀ (k : ℕ) (hk : k < N),
      V_lift[k]'(by rw [hN_lift]; exact hk) ≠
        V_lift[(k + 1) % N]'(by rw [hN_lift]; exact Nat.mod_lt _ hN_pos) := by
    intro k hk
    rcases hIdxSplit k hk with h0 | ⟨i, hi, hi_eq⟩ | hL | ⟨j, hj, hj_eq⟩
    · intro hEq
      have hmod1 : (k + 1) % N = 1 := by
        rw [h0]
        exact Nat.mod_eq_of_lt (by omega)
      have hv0 : A_col = V_lift[k]'(by rw [hN_lift]; exact hk) := by
        refine hLift_0.symm.trans ?_
        apply hGetEq
        exact h0.symm
      have hv1 : V_lift[(k + 1) % N]'(by rw [hN_lift]; exact Nat.mod_lt _ hN_pos) =
          liftAt A_col2 := by
        refine (?_ : _ = V_lift[1]'(by omega)).trans hLift_1
        apply hGetEq
        exact hmod1
      have hEq' : A_col = liftAt A_col2 := hv0.trans (hEq.trans hv1)
      have hXY := congrArg projXY hEq'
      rw [hLift_xy] at hXY
      exact hNeA hXY
    · intro hEq
      have hmod : (k + 1) % N = 1 + (i + 1) := by
        rw [hi_eq, show 1 + i + 1 = 1 + (i + 1) by omega]
        exact Nat.mod_eq_of_lt (by omega)
      have hv0 : liftAt (overOld[i]'(Nat.lt_of_succ_lt hi)) =
          V_lift[k]'(by rw [hN_lift]; exact hk) := by
        refine (hLift_over i (Nat.lt_of_succ_lt hi) (by omega)).symm.trans ?_
        apply hGetEq
        exact hi_eq.symm
      have hv1 : V_lift[(k + 1) % N]'(by rw [hN_lift]; exact Nat.mod_lt _ hN_pos) =
          liftAt (overOld[i + 1]'hi) := by
        refine (?_ : _ = V_lift[1 + (i + 1)]'(by omega)).trans
          (hLift_over (i + 1) hi (by omega))
        apply hGetEq
        exact hmod
      have hEq' : liftAt (overOld[i]'(Nat.lt_of_succ_lt hi)) = liftAt (overOld[i + 1]'hi) :=
        hv0.trans (hEq.trans hv1)
      have hXY := congrArg projXY hEq'
      rw [hLift_xy, hLift_xy] at hXY
      have hiC : i + 1 < C2D.length := by rw [hC2D_len_eq]; exact hi
      have hC2D_eq : C2D[i]'(Nat.lt_of_succ_lt hiC) = C2D[i + 1]'hiC := by
        simpa [C2D] using hXY
      exact hC2D_ne i hiC hC2D_eq
    · intro hEq
      have hmod : (k + 1) % N = L + 1 := by
        rw [hL]
        exact Nat.mod_eq_of_lt (by omega)
      have hv0 : liftAt C_col2 = V_lift[k]'(by rw [hN_lift]; exact hk) := by
        refine hLift_L.symm.trans ?_
        apply hGetEq
        exact hL.symm
      have hv1 : V_lift[(k + 1) % N]'(by rw [hN_lift]; exact Nat.mod_lt _ hN_pos) = C_col := by
        refine (?_ : _ = V_lift[L + 1]'(by omega)).trans hLift_C
        apply hGetEq
        exact hmod
      have hEq' : liftAt C_col2 = C_col := hv0.trans (hEq.trans hv1)
      have hXY := congrArg projXY hEq'
      rw [hLift_xy] at hXY
      exact hNeC hXY
    · intro hEq
      have hmod0 : k = (L + 1 + j) % N := by
        rw [hj_eq]
        exact (Nat.mod_eq_of_lt (by omega)).symm
      have hmod1 : (k + 1) % N = (L + 1 + (j + 1)) % N := by
        rw [hj_eq, show L + 1 + j + 1 = L + 1 + (j + 1) by omega]
      have hPair0 := hBg_align j (Nat.lt_of_succ_lt hj) (Nat.mod_lt _ hN_pos)
        (by rw [hN_lift]; exact Nat.mod_lt _ hN_pos)
      have hPair1 := hBg_align (j + 1) hj (Nat.mod_lt _ hN_pos)
        (by rw [hN_lift]; exact Nat.mod_lt _ hN_pos)
      have hSrc_eq : V_src[k]'hk = V_src[(k + 1) % N]'(Nat.mod_lt _ hN_pos) := by
        calc V_src[k]'hk
            = V_src[(L + 1 + j) % N]'(Nat.mod_lt _ hN_pos) := by apply hGetEq; exact hmod0
          _ = bgChain[j]'(Nat.lt_of_succ_lt hj) := hPair0.1
          _ = V_lift[(L + 1 + j) % N]'(by rw [hN_lift]; exact Nat.mod_lt _ hN_pos) :=
                hPair0.2.symm
          _ = V_lift[k]'(by rw [hN_lift]; exact hk) := by apply hGetEq; exact hmod0.symm
          _ = V_lift[(k + 1) % N]'(by rw [hN_lift]; exact Nat.mod_lt _ hN_pos) := hEq
          _ = V_lift[(L + 1 + (j + 1)) % N]'(by rw [hN_lift]; exact Nat.mod_lt _ hN_pos) := by
                apply hGetEq; exact hmod1
          _ = bgChain[j + 1]'hj := hPair1.2
          _ = V_src[(L + 1 + (j + 1)) % N]'(Nat.mod_lt _ hN_pos) := hPair1.1.symm
          _ = V_src[(k + 1) % N]'(Nat.mod_lt _ hN_pos) := by apply hGetEq; exact hmod1.symm
      exact hNeq_src k hk hSrc_eq

  
  have hHalfOpenDisj : ∀ (k₁ k₂ : ℕ) (hk12 : k₁ < k₂) (hk₂ : k₂ < N)
      (α₁ α₂ : ℝ) (hα₁ : α₁ ∈ Set.Ico (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Ico (0 : ℝ) 1),
      (1 - α₁) • (V_lift[k₁]'(by rw [hN_lift]; exact Nat.lt_trans hk12 hk₂)) +
          α₁ • (V_lift[(k₁ + 1) % N]'(by rw [hN_lift]; exact Nat.mod_lt _ hN_pos)) ≠
        (1 - α₂) • (V_lift[k₂]'(by rw [hN_lift]; exact hk₂)) +
          α₂ • (V_lift[(k₂ + 1) % N]'(by rw [hN_lift]; exact Nat.mod_lt _ hN_pos)) := by
    intro k₁ k₂ hk12 hk₂ α₁ α₂ hα₁ hα₂ hEq
    have hk₁ : k₁ < N := Nat.lt_trans hk12 hk₂
    let X : R3 :=
      (1 - α₁) • (V_lift[k₁]'(by rw [hN_lift]; exact hk₁)) +
        α₁ • (V_lift[(k₁ + 1) % N]'(by rw [hN_lift]; exact Nat.mod_lt _ hN_pos))
    have hX1 : X ∈ E_lift k₁ hk₁ := by
      dsimp only [E_lift]
      rw [segment_eq_image ℝ]
      exact ⟨α₁, ⟨hα₁.1, le_of_lt hα₁.2⟩, rfl⟩
    have hX2 : X ∈ E_lift k₂ hk₂ := by
      dsimp only [E_lift]
      rw [segment_eq_image ℝ]
      exact ⟨α₂, ⟨hα₂.1, le_of_lt hα₂.2⟩, hEq.symm⟩
    rcases hPairInterLt k₁ k₂ hk12 hk₂ X ⟨hX1, hX2⟩ with
        ⟨hstep, hX_eq⟩ | ⟨_, hk2_N1, hX_eq⟩
    · have hmod1 : (k₁ + 1) % N = k₂ := by
        rw [← hstep]
        exact Nat.mod_eq_of_lt hk₂
      have hv_eq : V_lift[k₂]'(by rw [hN_lift]; exact hk₂) =
          V_lift[(k₁ + 1) % N]'(by rw [hN_lift]; exact Nat.mod_lt _ hN_pos) := by
        apply hGetEq
        exact hmod1.symm
      have hComb1 :
          (1 - α₁) • (V_lift[k₁]'(by rw [hN_lift]; exact hk₁)) +
              α₁ • (V_lift[(k₁ + 1) % N]'(by rw [hN_lift]; exact Nat.mod_lt _ hN_pos)) =
            (1 - (1 : ℝ)) • (V_lift[k₁]'(by rw [hN_lift]; exact hk₁)) +
              (1 : ℝ) • (V_lift[(k₁ + 1) % N]'(by rw [hN_lift]; exact Nat.mod_lt _ hN_pos)) := by
        calc (1 - α₁) • (V_lift[k₁]'(by rw [hN_lift]; exact hk₁)) +
                α₁ • (V_lift[(k₁ + 1) % N]'(by rw [hN_lift]; exact Nat.mod_lt _ hN_pos))
            = X := rfl
          _ = V_lift[k₂]'(by rw [hN_lift]; exact hk₂) := hX_eq
          _ = V_lift[(k₁ + 1) % N]'(by rw [hN_lift]; exact Nat.mod_lt _ hN_pos) := hv_eq
          _ = (1 - (1 : ℝ)) • (V_lift[k₁]'(by rw [hN_lift]; exact hk₁)) +
                (1 : ℝ) • (V_lift[(k₁ + 1) % N]'(by rw [hN_lift]; exact Nat.mod_lt _ hN_pos)) := by
              simp
      have hα1_eq : α₁ = 1 := hAffineInj (hNeq_lift k₁ hk₁) hComb1
      linarith [hα₁.2]
    · have hmod2 : (k₂ + 1) % N = 0 := by
        rw [hk2_N1, show N - 1 + 1 = N by omega, Nat.mod_self]
      have hv_eq : V_lift[0]'(by rw [hN_lift]; exact hN_pos) =
          V_lift[(k₂ + 1) % N]'(by rw [hN_lift]; exact Nat.mod_lt _ hN_pos) := by
        apply hGetEq
        exact hmod2.symm
      have hComb2 :
          (1 - α₂) • (V_lift[k₂]'(by rw [hN_lift]; exact hk₂)) +
              α₂ • (V_lift[(k₂ + 1) % N]'(by rw [hN_lift]; exact Nat.mod_lt _ hN_pos)) =
            (1 - (1 : ℝ)) • (V_lift[k₂]'(by rw [hN_lift]; exact hk₂)) +
              (1 : ℝ) • (V_lift[(k₂ + 1) % N]'(by rw [hN_lift]; exact Nat.mod_lt _ hN_pos)) := by
        calc (1 - α₂) • (V_lift[k₂]'(by rw [hN_lift]; exact hk₂)) +
                α₂ • (V_lift[(k₂ + 1) % N]'(by rw [hN_lift]; exact Nat.mod_lt _ hN_pos))
            = X := hEq.symm
          _ = V_lift[0]'(by rw [hN_lift]; exact hN_pos) := hX_eq
          _ = V_lift[(k₂ + 1) % N]'(by rw [hN_lift]; exact Nat.mod_lt _ hN_pos) := hv_eq
          _ = (1 - (1 : ℝ)) • (V_lift[k₂]'(by rw [hN_lift]; exact hk₂)) +
                (1 : ℝ) • (V_lift[(k₂ + 1) % N]'(by rw [hN_lift]; exact Nat.mod_lt _ hN_pos)) := by
              simp
      have hα2_eq : α₂ = 1 := hAffineInj (hNeq_lift k₂ hk₂) hComb2
      linarith [hα₂.2]

  refine ⟨by omega, ?_⟩
  intro s₁ hs₁ s₂ hs₂ hpl_eq
  obtain ⟨hk₁L, hα₁, hs₁_eq, hval₁⟩ := hPlCurve_decomp V_lift (by omega) s₁ hs₁
  obtain ⟨hk₂L, hα₂, hs₂_eq, hval₂⟩ := hPlCurve_decomp V_lift (by omega) s₂ hs₂
  set k₁ : ℕ := (Int.floor s₁).toNat
  set α₁ : ℝ := s₁ - (k₁ : ℝ)
  set k₂ : ℕ := (Int.floor s₂).toNat
  set α₂ : ℝ := s₂ - (k₂ : ℝ)
  have hk₁ : k₁ < N := by rw [← hN_lift]; exact hk₁L
  have hk₂ : k₂ < N := by rw [← hN_lift]; exact hk₂L
  have hv₁_next :
      V_lift[(k₁ + 1) % V_lift.length]'(Nat.mod_lt _ (by omega)) =
        V_lift[(k₁ + 1) % N]'(by rw [hN_lift]; exact Nat.mod_lt _ hN_pos) := by
    apply hGetEq
    rw [hN_lift]
  have hv₂_next :
      V_lift[(k₂ + 1) % V_lift.length]'(Nat.mod_lt _ (by omega)) =
        V_lift[(k₂ + 1) % N]'(by rw [hN_lift]; exact Nat.mod_lt _ hN_pos) := by
    apply hGetEq
    rw [hN_lift]
  have hComb_eq :
      (1 - α₁) • (V_lift[k₁]'(by rw [hN_lift]; exact hk₁)) +
          α₁ • (V_lift[(k₁ + 1) % N]'(by rw [hN_lift]; exact Nat.mod_lt _ hN_pos)) =
        (1 - α₂) • (V_lift[k₂]'(by rw [hN_lift]; exact hk₂)) +
          α₂ • (V_lift[(k₂ + 1) % N]'(by rw [hN_lift]; exact Nat.mod_lt _ hN_pos)) := by
    calc (1 - α₁) • (V_lift[k₁]'(by rw [hN_lift]; exact hk₁)) +
            α₁ • (V_lift[(k₁ + 1) % N]'(by rw [hN_lift]; exact Nat.mod_lt _ hN_pos))
        = (1 - α₁) • (V_lift[k₁]'hk₁L) +
            α₁ • (V_lift[(k₁ + 1) % V_lift.length]'(Nat.mod_lt _ (by omega))) := by
          rw [hv₁_next]
      _ = plCurve V_lift s₁ := hval₁.symm
      _ = plCurve V_lift s₂ := hpl_eq
      _ = (1 - α₂) • (V_lift[k₂]'hk₂L) +
            α₂ • (V_lift[(k₂ + 1) % V_lift.length]'(Nat.mod_lt _ (by omega))) := hval₂
      _ = (1 - α₂) • (V_lift[k₂]'(by rw [hN_lift]; exact hk₂)) +
            α₂ • (V_lift[(k₂ + 1) % N]'(by rw [hN_lift]; exact Nat.mod_lt _ hN_pos)) := by
          rw [hv₂_next]
  rcases lt_trichotomy k₁ k₂ with hlt | hk_eq | hgt
  · exact False.elim (hHalfOpenDisj k₁ k₂ hlt hk₂ α₁ α₂ hα₁ hα₂ hComb_eq)
  · have hk_v0 : V_lift[k₂]'(by rw [hN_lift]; exact hk₂) =
        V_lift[k₁]'(by rw [hN_lift]; exact hk₁) := by
      apply hGetEq
      exact hk_eq.symm
    have hk_v1 :
        V_lift[(k₂ + 1) % N]'(by rw [hN_lift]; exact Nat.mod_lt _ hN_pos) =
          V_lift[(k₁ + 1) % N]'(by rw [hN_lift]; exact Nat.mod_lt _ hN_pos) := by
      apply hGetEq
      rw [hk_eq]
    rw [hk_v0, hk_v1] at hComb_eq
    have hα_eq : α₁ = α₂ := hAffineInj (hNeq_lift k₁ hk₁) hComb_eq
    rw [hs₁_eq, hs₂_eq, hk_eq, hα_eq]
  · exact False.elim (hHalfOpenDisj k₂ k₁ hgt hk₁ α₂ α₁ hα₂ hα₁ hComb_eq.symm)


theorem high_altitude_open_chain_apex_cone_delta_equiv (A_col C_col : R3) (p_start p_end : ℝ × ℝ) (mid_xy : List (ℝ × ℝ))
    (V_rest V_bg_witness : List R3) (z_hi : ℝ) :
    let C_2d : List (ℝ × ℝ) := [p_start] ++ mid_xy ++ [p_end]
    let bgChain : List R3 := [C_col] ++ V_rest ++ [A_col]
    let V_chain : List R3 := [A_col] ++ C_2d.map (liftPt2D z_hi) ++ [C_col] ++ V_rest
    let V_cone : List R3 :=
      [A_col, liftPt2D z_hi p_start, liftPt2D (z_hi + 1) (0, 0),
       liftPt2D z_hi p_end, C_col] ++ V_rest
    1 ≤ V_rest.length →
    2 ≤ V_bg_witness.length →
    IsSimplePoly ([A_col] ++ V_bg_witness ++ [C_col] ++ V_rest) →
    projZ A_col < z_hi →
    projZ C_col < z_hi →
    (∀ v ∈ V_rest, projZ v < z_hi) →
    projXY A_col ≠ p_start →
    p_end ≠ projXY C_col →
    IsOpenSimpleChain2D C_2d →
    Disjoint (segment ℝ (projXY A_col) p_start) (segment ℝ p_end (projXY C_col)) →
    (∀ (j : ℕ) (hj : j + 1 < bgChain.length),
      let s_bg := segment ℝ (projXY (bgChain[j]'(Nat.lt_of_succ_lt hj)))
                            (projXY (bgChain[j + 1]'hj))
      (j + 2 < bgChain.length →
        Disjoint (segment ℝ (projXY A_col) p_start) s_bg) ∧
      (j + 2 = bgChain.length →
        projXY (bgChain[j]'(Nat.lt_of_succ_lt hj)) ≠ projXY A_col ∧
        segment ℝ (projXY A_col) p_start ∩ s_bg ⊆ {projXY A_col}) ∧
      (j = 0 →
        projXY C_col ≠ projXY (bgChain[j + 1]'hj) ∧
        segment ℝ p_end (projXY C_col) ∩ s_bg ⊆ {projXY C_col}) ∧
      (1 ≤ j →
        Disjoint (segment ℝ p_end (projXY C_col)) s_bg)) →
    IsSimplePoly V_chain ∧ IsSimplePoly V_cone ∧ Relation.EqvGen PLDeltaStep V_chain V_cone :=
by
  dsimp only
  set C_2d : List (ℝ × ℝ) := [p_start] ++ mid_xy ++ [p_end]
  set bgChain : List R3 := [C_col] ++ V_rest ++ [A_col]
  set V_chain : List R3 := [A_col] ++ C_2d.map (liftPt2D z_hi) ++ [C_col] ++ V_rest
  set V_cone : List R3 :=
    [A_col, liftPt2D z_hi p_start, liftPt2D (z_hi + 1) (0, 0),
     liftPt2D z_hi p_end, C_col] ++ V_rest
  intro hVrest_len hVwit_len hSimp_wit hZA hZC hZVrest hNeA hNeC hChain2D hDisjCol hColBg

  have hGetEq : ∀ {α : Type} (M : List α) (a b : ℕ) (ha : a < M.length) (hb : b < M.length),
      a = b → M[a]'ha = M[b]'hb := by
    rintro α M a _ ha _ rfl
    rfl

  
  
  
  have hPlCurve_decomp : ∀ (V : List R3) (_ : 3 ≤ V.length) (s : ℝ)
      (hs : s ∈ Set.Ico (0 : ℝ) (V.length : ℝ)),
      let k : ℕ := (Int.floor s).toNat
      let α : ℝ := s - (k : ℝ)
      ∃ (hk : k < V.length),
        α ∈ Set.Ico (0 : ℝ) 1 ∧
        s = (k : ℝ) + α ∧
        plCurve V s =
          (1 - α) • (V[k]'hk) +
            α • (V[(k + 1) % V.length]'(Nat.mod_lt _ (by omega))) := by
    intro V hLen s hs
    dsimp only
    set k : ℕ := (Int.floor s).toNat
    set α : ℝ := s - (k : ℝ)
    have hV_ne : V.length ≠ 0 := by omega
    have hV_pos_R : (0 : ℝ) < (V.length : ℝ) := by
      exact_mod_cast (show 0 < V.length by omega)
    have hfloor_div : Int.floor (s / (V.length : ℝ)) = 0 := by
      rw [Int.floor_eq_iff]
      refine ⟨?_, ?_⟩
      · simp only [Int.cast_zero]
        exact div_nonneg hs.1 (le_of_lt hV_pos_R)
      · simp only [Int.cast_zero, zero_add]
        exact (div_lt_one hV_pos_R).mpr hs.2
    have hfloor_nonneg : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs.1
    have hfloor_lt : Int.floor s < (V.length : ℤ) :=
      Int.floor_lt.mpr (by exact_mod_cast hs.2)
    have hk : k < V.length := by dsimp [k]; omega
    have hk_int : (k : ℤ) = Int.floor s := by dsimp [k]; omega
    have hk_real : (k : ℝ) = ((Int.floor s : ℤ) : ℝ) := by exact_mod_cast hk_int
    have hα_mem : α ∈ Set.Ico (0 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · dsimp [α]; rw [hk_real]; linarith [Int.floor_le s]
      · dsimp [α]; rw [hk_real]; linarith [Int.lt_floor_add_one s]
    have hs_eq : s = (k : ℝ) + α := by dsimp [α]; ring
    refine ⟨hk, hα_mem, hs_eq, ?_⟩
    unfold plCurve
    rw [dif_neg hV_ne]
    dsimp only
    set s' : ℝ := s - (V.length : ℝ) * (Int.floor (s / (V.length : ℝ)) : ℝ)
    have hs'_eq : s' = s := by
      dsimp [s']
      rw [hfloor_div]
      simp
    have hk'_eq : (Int.floor s').toNat = k := by rw [hs'_eq]
    have hα'_eq : s' - (((Int.floor s').toNat : ℕ) : ℝ) = α := by
      rw [hs'_eq]
    have hv0 :
        V[(Int.floor s').toNat % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hV_ne)) =
          V[k]'hk := by
      apply hGetEq V _ k _ hk
      rw [hk'_eq]
      exact Nat.mod_eq_of_lt hk
    have hv1 :
        V[((Int.floor s').toNat + 1) % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hV_ne)) =
          V[(k + 1) % V.length]'(Nat.mod_lt _ (by omega)) := by
      apply hGetEq V _ ((k + 1) % V.length) _ (Nat.mod_lt _ (by omega))
      rw [hk'_eq]
    rw [hα'_eq, hv0, hv1]

  have hPlCurve_eval : ∀ (V : List R3) (_ : 3 ≤ V.length) (k : ℕ) (hk : k < V.length)
      (α : ℝ) (_ : α ∈ Set.Ico (0 : ℝ) 1),
      (k : ℝ) + α ∈ Set.Ico (0 : ℝ) (V.length : ℝ) ∧
      plCurve V ((k : ℝ) + α) =
        (1 - α) • (V[k]'hk) +
          α • (V[(k + 1) % V.length]'(Nat.mod_lt _ (by omega))) := by
    intro V hLen k hk α hα
    have hs_mem : (k : ℝ) + α ∈ Set.Ico (0 : ℝ) (V.length : ℝ) := by
      refine ⟨?_, ?_⟩
      · have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith [hα.1]
      · have hk1 : k + 1 ≤ V.length := hk
        have hk1_R : (k : ℝ) + 1 ≤ (V.length : ℝ) := by exact_mod_cast hk1
        linarith [hα.2]
    obtain ⟨hk', _, _, hval⟩ := hPlCurve_decomp V hLen ((k : ℝ) + α) hs_mem
    have hfloor : Int.floor ((k : ℝ) + α) = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      simp only [Int.cast_natCast]
      exact ⟨by linarith [hα.1], by linarith [hα.2]⟩
    have hk'_eq : (Int.floor ((k : ℝ) + α)).toNat = k := by
      rw [hfloor]
      omega
    have hα'_eq : ((k : ℝ) + α) - (((Int.floor ((k : ℝ) + α)).toNat : ℕ) : ℝ) = α := by
      rw [hk'_eq]
      ring
    refine ⟨hs_mem, ?_⟩
    have hv0 : V[(Int.floor ((k : ℝ) + α)).toNat]'hk' = V[k]'hk :=
      hGetEq V _ k hk' hk hk'_eq
    have hv1 :
        V[((Int.floor ((k : ℝ) + α)).toNat + 1) % V.length]'(Nat.mod_lt _ (by omega)) =
          V[(k + 1) % V.length]'(Nat.mod_lt _ (by omega)) :=
      hGetEq V _ ((k + 1) % V.length) _ (Nat.mod_lt _ (by omega)) (by rw [hk'_eq])
    rw [hval, hα'_eq, hv0, hv1]

  have hNatFracInj : ∀ (a b : ℕ) (x y : ℝ),
      x ∈ Set.Ico (0 : ℝ) 1 → y ∈ Set.Ico (0 : ℝ) 1 →
      (a : ℝ) + x = (b : ℝ) + y → a = b ∧ x = y := by
    intro a b x y hx hy heq
    have hab : a = b := by
      rcases lt_trichotomy a b with hlt | h | hgt
      · have hle : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (show a + 1 ≤ b from hlt)
        linarith [hx.2, hy.1]
      · exact h
      · have hle : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast (show b + 1 ≤ a from hgt)
        linarith [hy.2, hx.1]
    subst hab
    exact ⟨rfl, by linarith⟩

  have hAffineInj : ∀ {u w : R3} {α β : ℝ},
      u ≠ w → (1 - α) • u + α • w = (1 - β) • u + β • w → α = β := by
    intro u w α β hne hEq
    have hsmul : (α - β) • (w - u) = 0 := by
      calc (α - β) • (w - u)
          = ((1 - α) • u + α • w) - ((1 - β) • u + β • w) := by
              simp only [sub_smul, one_smul, smul_sub]
              abel
        _ = 0 := sub_eq_zero.mpr hEq
    have hsub_ne : w - u ≠ 0 := sub_ne_zero.mpr hne.symm
    rcases smul_eq_zero.mp hsmul with h0 | h0
    · linarith
    · exact False.elim (hsub_ne h0)

  have hPolyImage_eq_edgeUnion : ∀ (V : List R3), 3 ≤ V.length →
      plPolyImage V = plEdgeUnion V := by
    intro V hLen
    apply Set.Subset.antisymm
    · rintro X ⟨s, hs, rfl⟩
      let k : ℕ := (Int.floor s).toNat
      let α : ℝ := s - (k : ℝ)
      obtain ⟨hk, hα, _, hval⟩ := hPlCurve_decomp V hLen s hs
      rw [plEdgeUnion, Set.mem_iUnion]
      refine ⟨⟨k, hk⟩, ?_⟩
      rw [segment_eq_image ℝ]
      exact ⟨α, ⟨hα.1, le_of_lt hα.2⟩, hval.symm⟩
    · intro X hX
      rw [plEdgeUnion, Set.mem_iUnion] at hX
      rcases hX with ⟨i, hiX⟩
      rw [segment_eq_image ℝ] at hiX
      rcases hiX with ⟨α, hα, rfl⟩
      dsimp only
      by_cases hα1 : α < 1
      · obtain ⟨hs, hval⟩ := hPlCurve_eval V hLen i.val i.isLt α ⟨hα.1, hα1⟩
        exact ⟨(i.val : ℝ) + α, hs, hval⟩
      · have hα_eq : α = 1 := by linarith [hα.2]
        let i' : ℕ := (i.val + 1) % V.length
        have hi' : i' < V.length := Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
        obtain ⟨hs, hval⟩ := hPlCurve_eval V hLen i' hi' 0 ⟨le_refl 0, zero_lt_one⟩
        refine ⟨(i' : ℝ) + 0, hs, ?_⟩
        rw [hval, hα_eq]
        simp [i']

  have hSimple_of_pairLt : ∀ (V : List R3) (hLen : 3 ≤ V.length),
      (∀ (k : ℕ) (hk : k < V.length),
        V[k]'hk ≠ V[(k + 1) % V.length]'(Nat.mod_lt _ (by omega))) →
      (∀ (k₁ k₂ : ℕ) (hk12 : k₁ < k₂) (hk₂ : k₂ < V.length) (X : R3),
        X ∈ segment ℝ (V[k₁]'(Nat.lt_trans hk12 hk₂))
              (V[(k₁ + 1) % V.length]'(Nat.mod_lt _ (by omega))) →
        X ∈ segment ℝ (V[k₂]'hk₂)
              (V[(k₂ + 1) % V.length]'(Nat.mod_lt _ (by omega))) →
        (k₂ = k₁ + 1 ∧ X = V[k₂]'hk₂) ∨
        (k₁ = 0 ∧ k₂ = V.length - 1 ∧ X = V[0]'(by omega))) →
      IsSimplePoly V := by
    intro V hLen hNe hPairLt
    have hNotRight : ∀ (k : ℕ) (hk : k < V.length) (α : ℝ),
        α ∈ Set.Ico (0 : ℝ) 1 →
        (1 - α) • (V[k]'hk) +
          α • (V[(k + 1) % V.length]'(Nat.mod_lt _ (by omega))) ≠
          V[(k + 1) % V.length]'(Nat.mod_lt _ (by omega)) := by
      intro k hk α hα hEq
      have hEq1 :
          (1 - α) • (V[k]'hk) + α • (V[(k + 1) % V.length]'(Nat.mod_lt _ (by omega))) =
          (1 - (1 : ℝ)) • (V[k]'hk) +
            (1 : ℝ) • (V[(k + 1) % V.length]'(Nat.mod_lt _ (by omega))) := by
        simpa using hEq
      have hα1 : α = 1 := hAffineInj (hNe k hk) hEq1
      linarith [hα.2]
    have hLtFalse : ∀ (k₁ k₂ : ℕ) (hk12 : k₁ < k₂) (hk₂ : k₂ < V.length)
        (α₁ α₂ : ℝ),
        α₁ ∈ Set.Ico (0 : ℝ) 1 → α₂ ∈ Set.Ico (0 : ℝ) 1 →
        (1 - α₁) • (V[k₁]'(Nat.lt_trans hk12 hk₂)) +
          α₁ • (V[(k₁ + 1) % V.length]'(Nat.mod_lt _ (by omega))) =
        (1 - α₂) • (V[k₂]'hk₂) +
          α₂ • (V[(k₂ + 1) % V.length]'(Nat.mod_lt _ (by omega))) →
        False := by
      intro k₁ k₂ hk12 hk₂ α₁ α₂ hα₁ hα₂ hEq
      have hk₁ : k₁ < V.length := Nat.lt_trans hk12 hk₂
      let X : R3 := (1 - α₁) • (V[k₁]'hk₁) +
        α₁ • (V[(k₁ + 1) % V.length]'(Nat.mod_lt _ (by omega)))
      have hX1 : X ∈ segment ℝ (V[k₁]'hk₁)
          (V[(k₁ + 1) % V.length]'(Nat.mod_lt _ (by omega))) := by
        rw [segment_eq_image ℝ]
        exact ⟨α₁, ⟨hα₁.1, le_of_lt hα₁.2⟩, rfl⟩
      have hX2 : X ∈ segment ℝ (V[k₂]'hk₂)
          (V[(k₂ + 1) % V.length]'(Nat.mod_lt _ (by omega))) := by
        rw [segment_eq_image ℝ]
        exact ⟨α₂, ⟨hα₂.1, le_of_lt hα₂.2⟩, hEq.symm⟩
      rcases hPairLt k₁ k₂ hk12 hk₂ X hX1 hX2 with ⟨hstep, hX_eq⟩ | ⟨_, hk₂_last, hX_eq⟩
      · have hmod : (k₁ + 1) % V.length = k₂ := by
          rw [← hstep]
          exact Nat.mod_eq_of_lt hk₂
        have hV_eq : V[k₂]'hk₂ = V[(k₁ + 1) % V.length]'(Nat.mod_lt _ (by omega)) :=
          hGetEq V k₂ ((k₁ + 1) % V.length) hk₂ (Nat.mod_lt _ (by omega)) hmod.symm
        exact hNotRight k₁ hk₁ α₁ hα₁ (hX_eq.trans hV_eq)
      · have hmod : (k₂ + 1) % V.length = 0 := by
          rw [hk₂_last, show V.length - 1 + 1 = V.length by omega, Nat.mod_self]
        have hV_eq : V[0]'(by omega) = V[(k₂ + 1) % V.length]'(Nat.mod_lt _ (by omega)) :=
          hGetEq V 0 ((k₂ + 1) % V.length) (by omega) (Nat.mod_lt _ (by omega)) hmod.symm
        exact hNotRight k₂ hk₂ α₂ hα₂ (hEq.symm.trans (hX_eq.trans hV_eq))
    refine ⟨hLen, ?_⟩
    intro s₁ hs₁ s₂ hs₂ hEq
    obtain ⟨hk₁, hα₁, hs₁_eq, hval₁⟩ := hPlCurve_decomp V hLen s₁ hs₁
    obtain ⟨hk₂, hα₂, hs₂_eq, hval₂⟩ := hPlCurve_decomp V hLen s₂ hs₂
    set k₁ : ℕ := (Int.floor s₁).toNat
    set k₂ : ℕ := (Int.floor s₂).toNat
    set α₁ : ℝ := s₁ - (k₁ : ℝ)
    set α₂ : ℝ := s₂ - (k₂ : ℝ)
    have hCombEq :
        (1 - α₁) • (V[k₁]'hk₁) +
          α₁ • (V[(k₁ + 1) % V.length]'(Nat.mod_lt _ (by omega))) =
        (1 - α₂) • (V[k₂]'hk₂) +
          α₂ • (V[(k₂ + 1) % V.length]'(Nat.mod_lt _ (by omega))) :=
      hval₁.symm.trans (hEq.trans hval₂)
    rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
    · exact False.elim (hLtFalse k₁ k₂ hlt hk₂ α₁ α₂ hα₁ hα₂ hCombEq)
    · have hCombEq' :
          (1 - α₁) • (V[k₁]'hk₁) +
            α₁ • (V[(k₁ + 1) % V.length]'(Nat.mod_lt _ (by omega))) =
          (1 - α₂) • (V[k₁]'hk₁) +
            α₂ • (V[(k₁ + 1) % V.length]'(Nat.mod_lt _ (by omega))) := by
        rw [hGetEq V k₂ k₁ hk₂ hk₁ heq.symm,
            hGetEq V ((k₂ + 1) % V.length) ((k₁ + 1) % V.length)
              (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (by rw [heq])] at hCombEq
        exact hCombEq
      have hα_eq : α₁ = α₂ := hAffineInj (hNe k₁ hk₁) hCombEq'
      rw [hs₁_eq, hs₂_eq, heq, hα_eq]
    · exact False.elim (hLtFalse k₂ k₁ hgt hk₁ α₂ α₁ hα₂ hα₁ hCombEq.symm)

  
  
  
  have hLift_xy : ∀ (z : ℝ) (p : ℝ × ℝ), projXY (liftPt2D z p) = p := by
    intro z p
    ext <;> simp [projXY, liftPt2D, BraidClosure.mkR3]

  have hLift_z : ∀ (z : ℝ) (p : ℝ × ℝ), projZ (liftPt2D z p) = z := by
    intro z p
    simp [projZ, liftPt2D, BraidClosure.mkR3]

  have hEq_of_projZ_lift : ∀ (X : R3) (z : ℝ), projZ X = z →
      liftPt2D z (projXY X) = X := by
    intro X z hz
    ext c
    fin_cases c
    · simp [liftPt2D, BraidClosure.mkR3, projXY]
    · simp [liftPt2D, BraidClosure.mkR3, projXY]
    · simpa [liftPt2D, BraidClosure.mkR3, projZ] using hz.symm

  have hProjXY_comb : ∀ (u w : R3) (α : ℝ),
      projXY ((1 - α) • u + α • w) = (1 - α) • projXY u + α • projXY w := by
    intro u w α
    ext <;> simp [projXY]

  have hProjZ_comb : ∀ (u w : R3) (α : ℝ),
      projZ ((1 - α) • u + α • w) = (1 - α) * projZ u + α * projZ w := by
    intro u w α
    simp [projZ]

  have hProjXY_mem_seg : ∀ {u w X : R3},
      X ∈ segment ℝ u w → projXY X ∈ segment ℝ (projXY u) (projXY w) := by
    intro u w X hX
    rw [segment_eq_image ℝ] at hX ⊢
    rcases hX with ⟨α, hα, rfl⟩
    exact ⟨α, hα, (hProjXY_comb u w α).symm⟩

  have hDisj_of_projXY : ∀ {u₁ w₁ u₂ w₂ : R3},
      Disjoint (segment ℝ (projXY u₁) (projXY w₁)) (segment ℝ (projXY u₂) (projXY w₂)) →
      Disjoint (segment ℝ u₁ w₁) (segment ℝ u₂ w₂) := by
    intro u₁ w₁ u₂ w₂ hDisj
    rw [Set.disjoint_left] at hDisj ⊢
    intro X hX1 hX2
    exact hDisj (hProjXY_mem_seg hX1) (hProjXY_mem_seg hX2)

  have hEq_of_projXY_mem_seg : ∀ {u w X v : R3},
      projXY u ≠ projXY w →
      X ∈ segment ℝ u w →
      v ∈ segment ℝ u w →
      projXY X = projXY v →
      X = v := by
    intro u w X v hNe hX hv hEq
    rw [segment_eq_image ℝ] at hX hv
    rcases hX with ⟨α, _, rfl⟩
    rcases hv with ⟨β, _, rfl⟩
    dsimp only at hEq ⊢
    rw [hProjXY_comb, hProjXY_comb] at hEq
    have hsmul : (α - β) • (projXY w - projXY u) = 0 := by
      ext
      · have h1 := congrArg Prod.fst hEq
        simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, Prod.fst_zero, smul_eq_mul] at h1 ⊢
        calc (α - β) * ((projXY w).1 - (projXY u).1)
            = ((1 - α) * (projXY u).1 + α * (projXY w).1) -
              ((1 - β) * (projXY u).1 + β * (projXY w).1) := by ring
          _ = 0 := sub_eq_zero.mpr h1
      · have h2 := congrArg Prod.snd hEq
        simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, Prod.snd_zero, smul_eq_mul] at h2 ⊢
        calc (α - β) * ((projXY w).2 - (projXY u).2)
            = ((1 - α) * (projXY u).2 + α * (projXY w).2) -
              ((1 - β) * (projXY u).2 + β * (projXY w).2) := by ring
          _ = 0 := sub_eq_zero.mpr h2
    have hsub_ne : projXY w - projXY u ≠ 0 := sub_ne_zero.mpr hNe.symm
    have hαβ : α = β := by
      rcases smul_eq_zero.mp hsmul with h0 | h0
      · linarith
      · exact False.elim (hsub_ne h0)
    rw [hαβ]

  have hSeg_projZ_lt : ∀ {u w X : R3},
      projZ u < z_hi → projZ w < z_hi → X ∈ segment ℝ u w → projZ X < z_hi := by
    intro u w X hu hw hX
    rw [segment_eq_image ℝ] at hX
    rcases hX with ⟨α, ⟨hα0, hα1⟩, rfl⟩
    dsimp only
    rw [hProjZ_comb]
    by_cases h0 : α = 0
    · rw [h0]; linarith
    · have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm h0)
      have h1 : (1 - α) * projZ u ≤ (1 - α) * z_hi :=
        mul_le_mul_of_nonneg_left (le_of_lt hu) (by linarith)
      have h2 : α * projZ w < α * z_hi := mul_lt_mul_of_pos_left hw hα_pos
      linarith

  have hSeg_projZ_ge : ∀ {u w X : R3},
      z_hi ≤ projZ u → z_hi ≤ projZ w → X ∈ segment ℝ u w → z_hi ≤ projZ X := by
    intro u w X hu hw hX
    rw [segment_eq_image ℝ] at hX
    rcases hX with ⟨α, ⟨hα0, hα1⟩, rfl⟩
    dsimp only
    rw [hProjZ_comb]
    have h1 : (1 - α) * z_hi ≤ (1 - α) * projZ u :=
      mul_le_mul_of_nonneg_left hu (by linarith)
    have h2 : α * z_hi ≤ α * projZ w := mul_le_mul_of_nonneg_left hw hα0
    linarith

  have hSeg_projZ_eq : ∀ {u w X : R3} {z : ℝ},
      projZ u = z → projZ w = z → X ∈ segment ℝ u w → projZ X = z := by
    intro u w X z hu hw hX
    rw [segment_eq_image ℝ] at hX
    rcases hX with ⟨α, _, rfl⟩
    dsimp only
    rw [hProjZ_comb, hu, hw]
    ring

  have hSeg_rise_z : ∀ {u w X : R3},
      projZ u < z_hi → projZ w = z_hi → X ∈ segment ℝ u w →
      projZ X ≤ z_hi ∧ (z_hi ≤ projZ X → X = w) := by
    intro u w X hu hw hX
    rw [segment_eq_image ℝ] at hX
    rcases hX with ⟨α, ⟨hα0, hα1⟩, rfl⟩
    dsimp only
    have hz : projZ ((1 - α) • u + α • w) = z_hi - (1 - α) * (z_hi - projZ u) := by
      rw [hProjZ_comb, hw]
      ring
    have hnonneg : 0 ≤ (1 - α) * (z_hi - projZ u) :=
      mul_nonneg (by linarith) (by linarith)
    refine ⟨by linarith, ?_⟩
    intro hge
    have hα_eq1 : α = 1 := by
      by_contra hne
      have hlt1 : α < 1 := lt_of_le_of_ne hα1 hne
      have hpos : 0 < (1 - α) * (z_hi - projZ u) :=
        mul_pos (by linarith) (by linarith)
      linarith
    rw [hα_eq1]
    simp

  have hSeg_fall_z : ∀ {u w X : R3},
      projZ u = z_hi → projZ w < z_hi → X ∈ segment ℝ u w →
      projZ X ≤ z_hi ∧ (z_hi ≤ projZ X → X = u) := by
    intro u w X hu hw hX
    rw [segment_symm] at hX
    exact hSeg_rise_z hw hu hX

  have hApexNotCollinear : ∀ {P u v : R3},
      projZ P = z_hi + 1 → projZ u = z_hi → projZ v = z_hi → u ≠ v →
      ¬ Collinear ℝ ({P, u, v} : Set R3) := by
    intro P u v hP hu hv hne hCol
    have hu_mem : u ∈ ({P, u, v} : Set R3) := by simp
    rw [collinear_iff_of_mem hu_mem] at hCol
    rcases hCol with ⟨d, hd⟩
    obtain ⟨rP, hrP⟩ := hd P (by simp)
    obtain ⟨rv, hrv⟩ := hd v (by simp)
    rw [vadd_eq_add] at hrP hrv
    have hPz : projZ P = rP * d 2 + projZ u := by
      rw [hrP]
      simp [projZ]
    have hvz : projZ v = rv * d 2 + projZ u := by
      rw [hrv]
      simp [projZ]
    have hrP1 : rP * d 2 = 1 := by linarith
    have hrv0 : rv * d 2 = 0 := by linarith
    have hd2_ne : d 2 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hrP1
      norm_num at hrP1
    have hrv_eq0 : rv = 0 := (mul_eq_zero.mp hrv0).resolve_right hd2_ne
    rw [hrv_eq0, zero_smul, zero_add] at hrv
    exact hne hrv.symm

  have hHullApexDecomp : ∀ {P u v X : R3},
      X ∈ convexHull ℝ ({P, u, v} : Set R3) →
      ∃ q ∈ segment ℝ u v, ∃ θ ∈ Set.Icc (0 : ℝ) 1,
        X = (1 - θ) • P + θ • q := by
    intro P u v X hX
    rw [← convexJoin_singleton_segment, mem_convexJoin] at hX
    rcases hX with ⟨a, ha, q, hq, hXseg⟩
    rw [Set.mem_singleton_iff.mp ha, segment_eq_image ℝ] at hXseg
    rcases hXseg with ⟨θ, hθ, rfl⟩
    exact ⟨q, hq, θ, hθ, rfl⟩

  
  
  
  let L : ℕ := mid_xy.length + 1
  let R : ℕ := V_rest.length
  let M_wit : ℕ := V_bg_witness.length
  let B : ℕ := bgChain.length
  let W : List R3 := C_2d.map (liftPt2D z_hi)
  let w_0 : R3 := liftPt2D z_hi p_start
  let w_L : R3 := liftPt2D z_hi p_end
  let P_apex : R3 := liftPt2D (z_hi + 1) (0, 0)

  have hL_ge1 : 1 ≤ L := by dsimp [L]; omega
  have hR_ge1 : 1 ≤ R := hVrest_len
  have hM_ge2 : 2 ≤ M_wit := hVwit_len
  have hB_eq : B = R + 2 := by simp [B, bgChain, R]
  have hC2D_len : C_2d.length = L + 1 := by
    simp [C_2d, L]
  have hW_len : W.length = L + 1 := by simp [W, hC2D_len]

  have hC2D_0 : C_2d[0]'(by omega) = p_start := by simp [C_2d]

  have hC2D_L : C_2d[L]'(by omega) = p_end := by
    have hsnoc : C_2d = ([p_start] ++ mid_xy) ++ [p_end] := by
      simp [C_2d, List.append_assoc]
    have hge : ([p_start] ++ mid_xy).length ≤ L := by simp [L]
    have hlt : L < (([p_start] ++ mid_xy) ++ [p_end]).length := by simp [L]
    calc C_2d[L]'(by omega)
        = (([p_start] ++ mid_xy) ++ [p_end])[L]'hlt := by simp only [hsnoc]
      _ = [p_end][L - ([p_start] ++ mid_xy).length]'(by simp [L]) :=
            List.getElem_append_right hge
      _ = [p_end][0]'(by simp) := hGetEq [p_end] _ 0 _ (by simp) (by simp [L])
      _ = p_end := rfl

  have hW_get : ∀ (k : ℕ) (hkW : k < W.length) (hkC : k < C_2d.length),
      W[k]'hkW = liftPt2D z_hi (C_2d[k]'hkC) := by
    intro k _ _
    simp [W]

  have hW_0 : W[0]'(by omega) = w_0 := by
    rw [hW_get 0 (by omega) (by omega), hC2D_0]

  have hW_L : W[L]'(by omega) = w_L := by
    rw [hW_get L (by omega) (by omega), hC2D_L]

  have hW_z : ∀ (k : ℕ) (hk : k < W.length), projZ (W[k]'hk) = z_hi := by
    intro k hk
    rw [hW_get k hk (by omega)]
    exact hLift_z z_hi _

  rcases hChain2D with ⟨_, hC2D_ne, hC2D_adj, hC2D_disj⟩

  have hC2D_vert_in_seg : ∀ (r k : ℕ) (hr : r < C_2d.length) (hk : k + 1 < C_2d.length),
      C_2d[r]'hr ∈ segment ℝ (C_2d[k]'(Nat.lt_of_succ_lt hk)) (C_2d[k + 1]'hk) →
      r = k ∨ r = k + 1 := by
    intro r k hr hk hmem
    by_cases hrk1 : r + 1 < k
    · exfalso
      have hr1 : r + 1 < C_2d.length := by omega
      have hleft : C_2d[r]'hr ∈ segment ℝ (C_2d[r]'hr) (C_2d[r + 1]'hr1) :=
        left_mem_segment ℝ _ _
      exact Set.disjoint_left.mp (hC2D_disj r k hr1 hk hrk1) hleft hmem
    · by_cases hr1_eq : r + 1 = k
      · exfalso
        have hr1 : r + 1 < C_2d.length := by omega
        have hr2 : r + 2 < C_2d.length := by omega
        have hleft : C_2d[r]'hr ∈ segment ℝ (C_2d[r]'hr) (C_2d[r + 1]'hr1) :=
          left_mem_segment ℝ _ _
        have hmem' : C_2d[r]'hr ∈ segment ℝ (C_2d[r + 1]'hr1) (C_2d[r + 2]'hr2) := by
          rw [hGetEq C_2d (r + 1) k hr1 (Nat.lt_of_succ_lt hk) hr1_eq,
              hGetEq C_2d (r + 2) (k + 1) hr2 hk (by omega)]
          exact hmem
        have hEq : C_2d[r]'hr = C_2d[r + 1]'hr1 :=
          Set.mem_singleton_iff.mp (hC2D_adj r hr2 ⟨hleft, hmem'⟩)
        exact hC2D_ne r hr1 hEq
      · by_cases hr_le : r ≤ k + 1
        · omega
        · by_cases hr_eq2 : r = k + 2
          · exfalso
            have hk2 : k + 2 < C_2d.length := by omega
            have hmem1 : C_2d[k + 2]'hk2 ∈
                segment ℝ (C_2d[k]'(Nat.lt_of_succ_lt hk)) (C_2d[k + 1]'hk) := by
              rw [← hGetEq C_2d r (k + 2) hr hk2 hr_eq2]
              exact hmem
            have hright : C_2d[k + 2]'hk2 ∈ segment ℝ (C_2d[k + 1]'hk) (C_2d[k + 2]'hk2) :=
              right_mem_segment ℝ _ _
            have hEq : C_2d[k + 2]'hk2 = C_2d[k + 1]'hk :=
              Set.mem_singleton_iff.mp (hC2D_adj k hk2 ⟨hmem1, hright⟩)
            exact hC2D_ne (k + 1) hk2 hEq.symm
          · exfalso
            let j' : ℕ := r - 1
            have hj'1 : j' + 1 < C_2d.length := by dsimp [j']; omega
            have hk_lt_j' : k + 1 < j' := by dsimp [j']; omega
            have hright : C_2d[r]'hr ∈
                segment ℝ (C_2d[j']'(Nat.lt_of_succ_lt hj'1)) (C_2d[j' + 1]'hj'1) := by
              rw [hGetEq C_2d r (j' + 1) hr hj'1 (by dsimp [j']; omega)]
              exact right_mem_segment ℝ _ _
            exact Set.disjoint_left.mp (hC2D_disj k j' hk hj'1 hk_lt_j') hmem hright

  have hC2D_inj : ∀ (a b : ℕ) (hab : a < b) (hb : b < C_2d.length),
      C_2d[a]'(Nat.lt_trans hab hb) ≠ C_2d[b]'hb := by
    intro a b hab hb hEq
    have ha1 : a + 1 < C_2d.length := by omega
    have hmem : C_2d[b]'hb ∈ segment ℝ (C_2d[a]'(Nat.lt_of_succ_lt ha1)) (C_2d[a + 1]'ha1) := by
      rw [← hEq]
      exact left_mem_segment ℝ _ _
    rcases hC2D_vert_in_seg b a hb ha1 hmem with hba | hba1
    · omega
    · have hEq' : C_2d[a]'(Nat.lt_of_succ_lt ha1) = C_2d[a + 1]'ha1 :=
        hEq.trans (hGetEq C_2d b (a + 1) hb ha1 hba1)
      exact hC2D_ne a ha1 hEq'

  
  have hBg_cons : bgChain = C_col :: (V_rest ++ [A_col]) := by simp [bgChain]
  have hBg_0 : bgChain[0]'(by omega) = C_col := by simp [hBg_cons]

  have hBg_mid : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmR : m ≤ R) (hmB : m < B),
      bgChain[m]'hmB = V_rest[m - 1]'(by omega) := by
    intro m hm1 hmR hmB
    have hlt1 : (m - 1) + 1 < (C_col :: (V_rest ++ [A_col])).length := by
      simp only [List.length_cons, List.length_append, List.length_singleton]
      change (m - 1) + 1 < R + 1 + 1
      omega
    have hlt2 : m - 1 < V_rest.length := by change m - 1 < R; omega
    calc bgChain[m]'hmB
        = (C_col :: (V_rest ++ [A_col]))[(m - 1) + 1]'hlt1 := by
            simp only [hBg_cons]
            exact hGetEq _ m ((m - 1) + 1) _ hlt1 (by omega)
      _ = (V_rest ++ [A_col])[m - 1]'(by
            simp only [List.length_append, List.length_singleton]
            change m - 1 < R + 1
            omega) := rfl
      _ = V_rest[m - 1]'hlt2 := List.getElem_append_left hlt2

  have hBg_last : bgChain[R + 1]'(by omega) = A_col := by
    have hlt1 : R + 1 < (C_col :: (V_rest ++ [A_col])).length := by simp [R]
    have hge : V_rest.length ≤ R := le_refl R
    calc bgChain[R + 1]'(by omega)
        = (C_col :: (V_rest ++ [A_col]))[R + 1]'hlt1 := by simp only [hBg_cons]
      _ = (V_rest ++ [A_col])[R]'(by simp [R]) := rfl
      _ = [A_col][R - V_rest.length]'(by simp [R]) := List.getElem_append_right hge
      _ = [A_col][0]'(by simp) := hGetEq [A_col] _ 0 _ (by simp) (by simp [R])
      _ = A_col := rfl

  have hBg_z : ∀ (m : ℕ) (hm : m < B), projZ (bgChain[m]'hm) < z_hi := by
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0; rw [hBg_0]; exact hZC
    · by_cases hmR : m ≤ R
      · rw [hBg_mid m (by omega) hmR hm]
        exact hZVrest _ (List.getElem_mem _)
      · have hm_last : m = R + 1 := by omega
        rw [hGetEq bgChain m (R + 1) hm (by omega) hm_last, hBg_last]
        exact hZA

  let V_wit : List R3 := [A_col] ++ V_bg_witness ++ [C_col] ++ V_rest
  let N_wit : ℕ := V_wit.length
  have hNwit_eq : N_wit = M_wit + R + 2 := by
    simp [N_wit, V_wit, M_wit, R]
    omega
  have hNwit_ge5 : 5 ≤ N_wit := by omega
  have hWit_cons : V_wit = A_col :: (V_bg_witness ++ (C_col :: V_rest)) := by simp [V_wit]
  have hWit_0 : V_wit[0]'(by omega) = A_col := by simp [hWit_cons]

  have hWit_C : V_wit[M_wit + 1]'(by omega) = C_col := by
    have hlt1 : M_wit + 1 < (A_col :: (V_bg_witness ++ (C_col :: V_rest))).length := by
      simp [M_wit]
    have hge : V_bg_witness.length ≤ M_wit := le_refl M_wit
    calc V_wit[M_wit + 1]'(by omega)
        = (A_col :: (V_bg_witness ++ (C_col :: V_rest)))[M_wit + 1]'hlt1 := by
            simp only [hWit_cons]
      _ = (V_bg_witness ++ (C_col :: V_rest))[M_wit]'(by simp [M_wit]) := rfl
      _ = (C_col :: V_rest)[M_wit - V_bg_witness.length]'(by simp [M_wit]) :=
            List.getElem_append_right hge
      _ = (C_col :: V_rest)[0]'(by simp) :=
            hGetEq (C_col :: V_rest) _ 0 _ (by simp) (by simp [M_wit])
      _ = C_col := rfl

  have hWit_rest : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmR : m ≤ R)
      (hk : M_wit + 1 + m < V_wit.length) (hmB : m < B),
      V_wit[M_wit + 1 + m]'hk = bgChain[m]'hmB := by
    intro m hm1 hmR hk hmB
    have hlt1 : (M_wit + m) + 1 < (A_col :: (V_bg_witness ++ (C_col :: V_rest))).length := by
      simp only [List.length_cons, List.length_append]
      change (M_wit + m) + 1 < M_wit + (R + 1) + 1
      omega
    have hge : V_bg_witness.length ≤ M_wit + m := by change M_wit ≤ M_wit + m; omega
    have hm_eq : (M_wit + m) - V_bg_witness.length = (m - 1) + 1 := by
      change (M_wit + m) - M_wit = (m - 1) + 1
      omega
    calc V_wit[M_wit + 1 + m]'hk
        = (A_col :: (V_bg_witness ++ (C_col :: V_rest)))[(M_wit + m) + 1]'hlt1 := by
            simp only [hWit_cons]
            exact hGetEq _ _ _ _ hlt1 (by omega)
      _ = (V_bg_witness ++ (C_col :: V_rest))[M_wit + m]'(by
            simp only [List.length_append, List.length_cons]
            change M_wit + m < M_wit + (R + 1)
            omega) := rfl
      _ = (C_col :: V_rest)[(M_wit + m) - V_bg_witness.length]'(by
            simp only [List.length_cons]
            change (M_wit + m) - M_wit < R + 1
            omega) := List.getElem_append_right hge
      _ = (C_col :: V_rest)[(m - 1) + 1]'(by
            simp only [List.length_cons]
            change (m - 1) + 1 < R + 1
            omega) := hGetEq (C_col :: V_rest) _ _ _ _ hm_eq
      _ = V_rest[m - 1]'(by change m - 1 < R; omega) := rfl
      _ = bgChain[m]'hmB := (hBg_mid m hm1 hmR hmB).symm

  have hWit_bg_align : ∀ (m : ℕ) (hm : m < B)
      (hk : (M_wit + 1 + m) % N_wit < V_wit.length),
      V_wit[(M_wit + 1 + m) % N_wit]'hk = bgChain[m]'hm := by
    intro m hm hk
    by_cases hm0 : m = 0
    · subst hm0
      have hmod : (M_wit + 1 + 0) % N_wit = M_wit + 1 := Nat.mod_eq_of_lt (by omega)
      exact (hGetEq V_wit _ (M_wit + 1) hk (by omega) hmod).trans (hWit_C.trans hBg_0.symm)
    · by_cases hmR : m ≤ R
      · have hmod : (M_wit + 1 + m) % N_wit = M_wit + 1 + m := Nat.mod_eq_of_lt (by omega)
        exact (hGetEq V_wit _ (M_wit + 1 + m) hk (by omega) hmod).trans
          (hWit_rest m (by omega) hmR (by omega) hm)
      · have hm_last : m = R + 1 := by omega
        have hmod : (M_wit + 1 + m) % N_wit = 0 := by
          rw [show M_wit + 1 + m = N_wit by omega, Nat.mod_self]
        calc V_wit[(M_wit + 1 + m) % N_wit]'hk
            = V_wit[0]'(by omega) := hGetEq V_wit _ 0 hk (by omega) hmod
          _ = A_col := hWit_0
          _ = bgChain[R + 1]'(by omega) := hBg_last.symm
          _ = bgChain[m]'hm := hGetEq bgChain (R + 1) m (by omega) hm hm_last.symm

  have hWit_edge_endpts : ∀ (m : ℕ) (hm : m + 1 < B),
      let idx : ℕ := M_wit + 1 + m
      ∀ (h0 : idx < V_wit.length) (h1 : (idx + 1) % V_wit.length < V_wit.length),
        V_wit[idx]'h0 = bgChain[m]'(Nat.lt_of_succ_lt hm) ∧
        V_wit[(idx + 1) % V_wit.length]'h1 = bgChain[m + 1]'hm := by
    intro m hm idx h0 h1
    have hmod0 : idx = (M_wit + 1 + m) % N_wit := (Nat.mod_eq_of_lt h0).symm
    have hmod1 : (idx + 1) % V_wit.length = (M_wit + 1 + (m + 1)) % N_wit := by
      dsimp [idx, N_wit]
      rw [show M_wit + 1 + m + 1 = M_wit + 1 + (m + 1) by omega]
    exact ⟨
      (hGetEq V_wit idx ((M_wit + 1 + m) % N_wit) h0 (Nat.mod_lt _ (by omega)) hmod0).trans
        (hWit_bg_align m (Nat.lt_of_succ_lt hm) _),
      (hGetEq V_wit _ ((M_wit + 1 + (m + 1)) % N_wit) h1 (Nat.mod_lt _ (by omega)) hmod1).trans
        (hWit_bg_align (m + 1) hm _)⟩

  have hBg_ne : ∀ (m : ℕ) (hm : m + 1 < B),
      bgChain[m]'(Nat.lt_of_succ_lt hm) ≠ bgChain[m + 1]'hm := by
    intro m hm hEq
    let idx : ℕ := M_wit + 1 + m
    have hidx : idx < V_wit.length := by dsimp [idx]; omega
    have hidx1 : (idx + 1) % V_wit.length < V_wit.length := Nat.mod_lt _ (by omega)
    obtain ⟨he0, he1⟩ := hWit_edge_endpts m hm hidx hidx1
    have hVeq : V_wit[idx]'hidx = V_wit[(idx + 1) % V_wit.length]'hidx1 :=
      he0.trans (hEq.trans he1.symm)
    obtain ⟨hs0, hval0⟩ := hPlCurve_eval V_wit (by omega) idx hidx 0 ⟨le_refl 0, zero_lt_one⟩
    obtain ⟨hs1, hval1⟩ := hPlCurve_eval V_wit (by omega) idx hidx (1 / 2) ⟨by norm_num, by norm_num⟩
    have hCurveEq : plCurve V_wit ((idx : ℝ) + 0) = plCurve V_wit ((idx : ℝ) + 1 / 2) := by
      rw [hval0, hval1, ← hVeq]
      simp only [sub_zero, one_smul, zero_smul, add_zero]
      rw [← add_smul]
      norm_num
    have hsEq : (idx : ℝ) + 0 = (idx : ℝ) + 1 / 2 := hSimp_wit.2 _ hs0 _ hs1 hCurveEq
    linarith

  have hBg_pairLt : ∀ (m₁ m₂ : ℕ) (hlt : m₁ < m₂) (hm₂ : m₂ + 1 < B) (X : R3),
      X ∈ segment ℝ (bgChain[m₁]'(by omega)) (bgChain[m₁ + 1]'(by omega)) →
      X ∈ segment ℝ (bgChain[m₂]'(Nat.lt_of_succ_lt hm₂)) (bgChain[m₂ + 1]'hm₂) →
      m₂ = m₁ + 1 ∧ X = bgChain[m₂]'(Nat.lt_of_succ_lt hm₂) := by
    intro m₁ m₂ hlt hm₂ X hX1 hX2
    let idx₁ : ℕ := M_wit + 1 + m₁
    let idx₂ : ℕ := M_wit + 1 + m₂
    have hidx₁ : idx₁ < V_wit.length := by dsimp [idx₁]; omega
    have hidx₂ : idx₂ < V_wit.length := by dsimp [idx₂]; omega
    have hidx₁_next_lt : idx₁ + 1 < V_wit.length := by dsimp [idx₁]; omega
    have hidx₁_mod : (idx₁ + 1) % V_wit.length = idx₁ + 1 := Nat.mod_eq_of_lt hidx₁_next_lt
    obtain ⟨he₁0, he₁1⟩ := hWit_edge_endpts m₁ (by omega) hidx₁ (Nat.mod_lt _ (by omega))
    obtain ⟨he₂0, he₂1⟩ := hWit_edge_endpts m₂ hm₂ hidx₂ (Nat.mod_lt _ (by omega))
    rw [← he₁0, ← he₁1, segment_eq_image ℝ] at hX1
    rw [← he₂0, ← he₂1, segment_eq_image ℝ] at hX2
    rcases hX1 with ⟨α₁, ⟨hα₁0, hα₁1⟩, hX_α₁⟩
    rcases hX2 with ⟨α₂, ⟨hα₂0, hα₂1⟩, hX_α₂⟩
    dsimp only at hX_α₁ hX_α₂
    have hidx₂_mod_ne : ∀ {q : ℕ}, idx₁ ≤ q → q ≤ idx₂ →
        (idx₂ + 1) % V_wit.length ≠ q := by
      intro q hq_lo hq_hi
      by_cases hlt_w : idx₂ + 1 < V_wit.length
      · rw [Nat.mod_eq_of_lt hlt_w]; omega
      · have heq_w : idx₂ + 1 = V_wit.length := by omega
        rw [heq_w, Nat.mod_self]
        dsimp [idx₁] at hq_lo
        omega
    by_cases h1 : α₁ < 1
    · obtain ⟨hs₁, hval₁⟩ := hPlCurve_eval V_wit (by omega) idx₁ hidx₁ α₁ ⟨hα₁0, h1⟩
      have hp₁ : plCurve V_wit ((idx₁ : ℝ) + α₁) = X := hval₁.trans hX_α₁
      by_cases h2 : α₂ < 1
      · obtain ⟨hs₂, hval₂⟩ := hPlCurve_eval V_wit (by omega) idx₂ hidx₂ α₂ ⟨hα₂0, h2⟩
        have hp₂ : plCurve V_wit ((idx₂ : ℝ) + α₂) = X := hval₂.trans hX_α₂
        have hsEq := hSimp_wit.2 _ hs₁ _ hs₂ (hp₁.trans hp₂.symm)
        have hIdxEq := (hNatFracInj idx₁ idx₂ α₁ α₂ ⟨hα₁0, h1⟩ ⟨hα₂0, h2⟩ hsEq).1
        dsimp [idx₁, idx₂] at hIdxEq
        omega
      · have hα₂_eq1 : α₂ = 1 := by linarith
        let k₂' : ℕ := (idx₂ + 1) % V_wit.length
        have hk₂' : k₂' < V_wit.length := Nat.mod_lt _ (by omega)
        obtain ⟨hs₂, hval₂⟩ := hPlCurve_eval V_wit (by omega) k₂' hk₂' 0 ⟨le_refl 0, zero_lt_one⟩
        have hp₂ : plCurve V_wit ((k₂' : ℝ) + 0) = X := by
          rw [hval₂]; rw [hα₂_eq1] at hX_α₂; simpa [k₂'] using hX_α₂
        have hsEq := hSimp_wit.2 _ hs₁ _ hs₂ (hp₁.trans hp₂.symm)
        have hIdxEq := (hNatFracInj idx₁ k₂' α₁ 0 ⟨hα₁0, h1⟩ ⟨le_refl 0, zero_lt_one⟩ hsEq).1
        exact False.elim (hidx₂_mod_ne (le_refl idx₁) (by dsimp [idx₁, idx₂]; omega) hIdxEq.symm)
    · have hα₁_eq1 : α₁ = 1 := by linarith
      obtain ⟨hs₁, hval₁⟩ :=
        hPlCurve_eval V_wit (by omega) (idx₁ + 1) hidx₁_next_lt 0 ⟨le_refl 0, zero_lt_one⟩
      have hp₁ : plCurve V_wit (((idx₁ + 1 : ℕ) : ℝ) + 0) = X := by
        rw [hval₁]
        rw [hα₁_eq1] at hX_α₁
        simp only [sub_self, sub_zero, zero_smul, one_smul, zero_add, add_zero] at hX_α₁ ⊢
        exact (hGetEq V_wit (idx₁ + 1) ((idx₁ + 1) % V_wit.length)
          hidx₁_next_lt (Nat.mod_lt _ (by omega)) hidx₁_mod.symm).trans hX_α₁
      by_cases h2 : α₂ < 1
      · obtain ⟨hs₂, hval₂⟩ := hPlCurve_eval V_wit (by omega) idx₂ hidx₂ α₂ ⟨hα₂0, h2⟩
        have hp₂ : plCurve V_wit ((idx₂ : ℝ) + α₂) = X := hval₂.trans hX_α₂
        have hsEq := hSimp_wit.2 _ hs₁ _ hs₂ (hp₁.trans hp₂.symm)
        obtain ⟨hIdxEq, hFracEq⟩ :=
          hNatFracInj (idx₁ + 1) idx₂ 0 α₂ ⟨le_refl 0, zero_lt_one⟩ ⟨hα₂0, h2⟩ hsEq
        have hm_step : m₂ = m₁ + 1 := by dsimp [idx₁, idx₂] at hIdxEq; omega
        have hα₂_0 : α₂ = 0 := hFracEq.symm
        refine ⟨hm_step, ?_⟩
        rw [← hX_α₂, hα₂_0, sub_zero, one_smul, zero_smul, add_zero, he₂0]
      · have hα₂_eq1 : α₂ = 1 := by linarith
        let k₂' : ℕ := (idx₂ + 1) % V_wit.length
        have hk₂' : k₂' < V_wit.length := Nat.mod_lt _ (by omega)
        obtain ⟨hs₂, hval₂⟩ := hPlCurve_eval V_wit (by omega) k₂' hk₂' 0 ⟨le_refl 0, zero_lt_one⟩
        have hp₂ : plCurve V_wit ((k₂' : ℝ) + 0) = X := by
          rw [hval₂]; rw [hα₂_eq1] at hX_α₂; simpa [k₂'] using hX_α₂
        have hsEq := hSimp_wit.2 _ hs₁ _ hs₂ (hp₁.trans hp₂.symm)
        have hIdxEq :=
          (hNatFracInj (idx₁ + 1) k₂' 0 0 ⟨le_refl 0, zero_lt_one⟩ ⟨le_refl 0, zero_lt_one⟩ hsEq).1
        exact False.elim (hidx₂_mod_ne (by dsimp [idx₁]; omega)
          (by dsimp [idx₁, idx₂]; omega) hIdxEq.symm)

  
  
  
  let V_of : List R3 → List R3 := fun U => [A_col] ++ U ++ [C_col] ++ V_rest

  have hVof_len : ∀ (U : List R3), (V_of U).length = U.length + R + 2 := by
    intro U
    simp [V_of, R]
    omega

  have hVof_0 : ∀ (U : List R3) (h0 : 0 < (V_of U).length),
      (V_of U)[0]'h0 = A_col := by
    intro U _
    simp [V_of]

  have hVof_U : ∀ (U : List R3) (r : ℕ) (hr : r < U.length)
      (hk : 1 + r < (V_of U).length),
      (V_of U)[1 + r]'hk = U[r]'hr := by
    intro U r hr hk
    have hcons : V_of U = A_col :: (U ++ (C_col :: V_rest)) := by simp [V_of]
    have hlt1 : r + 1 < (A_col :: (U ++ (C_col :: V_rest))).length := by
      simp only [List.length_cons, List.length_append]
      omega
    calc (V_of U)[1 + r]'hk
        = (A_col :: (U ++ (C_col :: V_rest)))[r + 1]'hlt1 := by
            simp only [hcons]
            exact hGetEq _ (1 + r) (r + 1) _ hlt1 (Nat.add_comm 1 r)
      _ = (U ++ (C_col :: V_rest))[r]'(by simp only [List.length_append]; omega) := rfl
      _ = U[r]'hr := List.getElem_append_left hr

  have hVof_C : ∀ (U : List R3) (hC : U.length + 1 < (V_of U).length),
      (V_of U)[U.length + 1]'hC = C_col := by
    intro U hC
    have hcons : V_of U = A_col :: (U ++ (C_col :: V_rest)) := by simp [V_of]
    have hlt1 : U.length + 1 < (A_col :: (U ++ (C_col :: V_rest))).length := by simp
    calc (V_of U)[U.length + 1]'hC
        = (A_col :: (U ++ (C_col :: V_rest)))[U.length + 1]'hlt1 := by simp only [hcons]
      _ = (U ++ (C_col :: V_rest))[U.length]'(by simp) := rfl
      _ = (C_col :: V_rest)[U.length - U.length]'(by simp) :=
            List.getElem_append_right (le_refl U.length)
      _ = (C_col :: V_rest)[0]'(by simp) :=
            hGetEq (C_col :: V_rest) _ 0 _ (by simp) (Nat.sub_self U.length)
      _ = C_col := rfl

  have hVof_bg_align : ∀ (U : List R3) (m : ℕ) (hm : m < B)
      (hk : (U.length + 1 + m) % (V_of U).length < (V_of U).length),
      (V_of U)[(U.length + 1 + m) % (V_of U).length]'hk = bgChain[m]'hm := by
    intro U m hm hk
    have hLen := hVof_len U
    by_cases hm0 : m = 0
    · subst hm0
      have hmod : (U.length + 1 + 0) % (V_of U).length = U.length + 1 :=
        Nat.mod_eq_of_lt (by omega)
      exact (hGetEq (V_of U) _ (U.length + 1) hk (by omega) hmod).trans
        ((hVof_C U (by omega)).trans hBg_0.symm)
    · by_cases hmR : m ≤ R
      · have hmod : (U.length + 1 + m) % (V_of U).length = U.length + 1 + m :=
          Nat.mod_eq_of_lt (by omega)
        have hcons : V_of U = A_col :: (U ++ (C_col :: V_rest)) := by simp [V_of]
        have hlt1 : (U.length + m) + 1 < (A_col :: (U ++ (C_col :: V_rest))).length := by
          simp only [List.length_cons, List.length_append]
          change (U.length + m) + 1 < U.length + (R + 1) + 1
          omega
        have hge : U.length ≤ U.length + m := Nat.le_add_right _ _
        have hm_sub : (U.length + m) - U.length = (m - 1) + 1 := by omega
        have hval : (V_of U)[U.length + 1 + m]'(by omega) = bgChain[m]'hm := by
          calc (V_of U)[U.length + 1 + m]'(by omega)
              = (A_col :: (U ++ (C_col :: V_rest)))[(U.length + m) + 1]'hlt1 := by
                  simp only [hcons]
                  exact hGetEq _ _ _ _ hlt1 (by omega)
            _ = (U ++ (C_col :: V_rest))[U.length + m]'(by
                  simp only [List.length_append, List.length_cons]
                  change U.length + m < U.length + (R + 1)
                  omega) := rfl
            _ = (C_col :: V_rest)[(U.length + m) - U.length]'(by
                  simp only [List.length_cons]
                  change (U.length + m) - U.length < R + 1
                  omega) := List.getElem_append_right hge
            _ = (C_col :: V_rest)[(m - 1) + 1]'(by
                  simp only [List.length_cons]
                  change (m - 1) + 1 < R + 1
                  omega) := hGetEq (C_col :: V_rest) _ _ _ _ hm_sub
            _ = V_rest[m - 1]'(by change m - 1 < R; omega) := rfl
            _ = bgChain[m]'hm := (hBg_mid m (by omega) hmR hm).symm
        exact (hGetEq (V_of U) _ (U.length + 1 + m) hk (by omega) hmod).trans hval
      · have hm_last : m = R + 1 := by omega
        have hmod : (U.length + 1 + m) % (V_of U).length = 0 := by
          rw [show U.length + 1 + m = (V_of U).length by omega, Nat.mod_self]
        calc (V_of U)[(U.length + 1 + m) % (V_of U).length]'hk
            = (V_of U)[0]'(by omega) := hGetEq (V_of U) _ 0 hk (by omega) hmod
          _ = A_col := hVof_0 U (by omega)
          _ = bgChain[R + 1]'(by omega) := hBg_last.symm
          _ = bgChain[m]'hm := hGetEq bgChain (R + 1) m (by omega) hm hm_last.symm

  have hVof_edge_class : ∀ (U : List R3) (_ : 2 ≤ U.length)
      (_ : U[0]'(by omega) = w_0) (_ : U[U.length - 1]'(by omega) = w_L)
      (k : ℕ) (hk : k < (V_of U).length),
      let E_k := segment ℝ ((V_of U)[k]'hk)
        ((V_of U)[(k + 1) % (V_of U).length]'(Nat.mod_lt _ (by have := hVof_len U; omega)))
      (k = 0 ∧ E_k = segment ℝ A_col w_0) ∨
      (∃ (r : ℕ) (hr : r + 1 < U.length), k = 1 + r ∧
        E_k = segment ℝ (U[r]'(Nat.lt_of_succ_lt hr)) (U[r + 1]'hr)) ∨
      (k = U.length ∧ E_k = segment ℝ w_L C_col) ∨
      (∃ (m : ℕ) (hm : m + 1 < B), k = U.length + 1 + m ∧
        E_k = segment ℝ (bgChain[m]'(Nat.lt_of_succ_lt hm)) (bgChain[m + 1]'hm)) := by
    intro U hK2 hU0 hUL k hk E_k
    have hLen := hVof_len U
    by_cases hk0 : k = 0
    · left
      refine ⟨hk0, ?_⟩
      dsimp only [E_k]
      have hmod1 : (k + 1) % (V_of U).length = 1 + 0 := by
        rw [hk0]; exact Nat.mod_eq_of_lt (by omega)
      have he0 : (V_of U)[k]'hk = A_col :=
        (hGetEq (V_of U) k 0 hk (by omega) hk0).trans (hVof_0 U (by omega))
      have he1 : (V_of U)[(k + 1) % (V_of U).length]'(Nat.mod_lt _ (by omega)) = w_0 :=
        (hGetEq (V_of U) _ (1 + 0) _ (by omega) hmod1).trans
          ((hVof_U U 0 (by omega) (by omega)).trans hU0)
      rw [he0, he1]
    · by_cases hkU : k < U.length
      · right; left
        let r : ℕ := k - 1
        have hr : r + 1 < U.length := by dsimp [r]; omega
        have hk_eq : k = 1 + r := by dsimp [r]; omega
        refine ⟨r, hr, hk_eq, ?_⟩
        dsimp only [E_k]
        have hmod1 : (k + 1) % (V_of U).length = 1 + (r + 1) := by
          rw [hk_eq, show 1 + r + 1 = 1 + (r + 1) by omega]
          exact Nat.mod_eq_of_lt (by omega)
        have he0 : (V_of U)[k]'hk = U[r]'(Nat.lt_of_succ_lt hr) :=
          (hGetEq (V_of U) k (1 + r) hk (by omega) hk_eq).trans
            (hVof_U U r (Nat.lt_of_succ_lt hr) (by omega))
        have he1 : (V_of U)[(k + 1) % (V_of U).length]'(Nat.mod_lt _ (by omega)) = U[r + 1]'hr :=
          (hGetEq (V_of U) _ (1 + (r + 1)) _ (by omega) hmod1).trans
            (hVof_U U (r + 1) hr (by omega))
        rw [he0, he1]
      · by_cases hk_eqK : k = U.length
        · right; right; left
          refine ⟨hk_eqK, ?_⟩
          dsimp only [E_k]
          have hk_u : k = 1 + (U.length - 1) := by omega
          have hmod1 : (k + 1) % (V_of U).length = U.length + 1 := by
            rw [hk_eqK]; exact Nat.mod_eq_of_lt (by omega)
          have he0 : (V_of U)[k]'hk = w_L :=
            (hGetEq (V_of U) k (1 + (U.length - 1)) hk (by omega) hk_u).trans
              ((hVof_U U (U.length - 1) (by omega) (by omega)).trans hUL)
          have he1 : (V_of U)[(k + 1) % (V_of U).length]'(Nat.mod_lt _ (by omega)) = C_col :=
            (hGetEq (V_of U) _ (U.length + 1) _ (by omega) hmod1).trans (hVof_C U (by omega))
          rw [he0, he1]
        · right; right; right
          let m : ℕ := k - (U.length + 1)
          have hm : m + 1 < B := by dsimp [m]; omega
          have hk_eq : k = U.length + 1 + m := by dsimp [m]; omega
          refine ⟨m, hm, hk_eq, ?_⟩
          dsimp only [E_k]
          have hmod0 : k = (U.length + 1 + m) % (V_of U).length := by
            rw [← hk_eq]; exact (Nat.mod_eq_of_lt hk).symm
          have hmod1 : (k + 1) % (V_of U).length =
              (U.length + 1 + (m + 1)) % (V_of U).length := by
            rw [hk_eq, show U.length + 1 + m + 1 = U.length + 1 + (m + 1) by omega]
          have he0 : (V_of U)[k]'hk = bgChain[m]'(Nat.lt_of_succ_lt hm) :=
            (hGetEq (V_of U) k _ hk (Nat.mod_lt _ (by omega)) hmod0).trans
              (hVof_bg_align U m (Nat.lt_of_succ_lt hm) _)
          have he1 : (V_of U)[(k + 1) % (V_of U).length]'(Nat.mod_lt _ (by omega)) =
              bgChain[m + 1]'hm :=
            (hGetEq (V_of U) _ _ _ (Nat.mod_lt _ (by omega)) hmod1).trans
              (hVof_bg_align U (m + 1) hm _)
          rw [he0, he1]

  have hHighEdgeFilter : ∀ (U : List R3) (hK2 : 2 ≤ U.length)
      (hU0 : U[0]'(by omega) = w_0) (hUL : U[U.length - 1]'(by omega) = w_L) (X : R3),
      X ∈ plEdgeUnion (V_of U) →
      z_hi ≤ projZ X →
      ∃ (r : ℕ) (hr : r + 1 < U.length),
        X ∈ segment ℝ (U[r]'(Nat.lt_of_succ_lt hr)) (U[r + 1]'hr) := by
    intro U hK2 hU0 hUL X hX hzX
    rw [plEdgeUnion, Set.mem_iUnion] at hX
    rcases hX with ⟨i, hiX⟩
    rcases hVof_edge_class U hK2 hU0 hUL i.val i.isLt with
      ⟨_, hE⟩ | ⟨r, hr, _, hE⟩ | ⟨_, hE⟩ | ⟨m, hm, _, hE⟩
    · rw [hE] at hiX
      have hXw0 : X = w_0 := (hSeg_rise_z hZA (hLift_z z_hi p_start) hiX).2 hzX
      refine ⟨0, by omega, ?_⟩
      rw [hXw0, ← hU0]
      exact left_mem_segment ℝ _ _
    · rw [hE] at hiX
      exact ⟨r, hr, hiX⟩
    · rw [hE] at hiX
      have hXwL : X = w_L := (hSeg_fall_z (hLift_z z_hi p_end) hZC hiX).2 hzX
      refine ⟨U.length - 2, by omega, ?_⟩
      rw [hXwL, ← hUL,
          hGetEq U (U.length - 1) (U.length - 2 + 1) (by omega) (by omega) (by omega)]
      exact right_mem_segment ℝ _ _
    · rw [hE] at hiX
      have hlt : projZ X < z_hi :=
        hSeg_projZ_lt (hBg_z m (Nat.lt_of_succ_lt hm)) (hBg_z (m + 1) hm) hiX
      linarith

  have hMasterSpliceSimple : ∀ (U : List R3)
      (_ : 2 ≤ U.length)
      (_ : U[0]'(by omega) = w_0)
      (_ : U[U.length - 1]'(by omega) = w_L)
      (_ : ∀ (r : ℕ) (hr : r < U.length), z_hi ≤ projZ (U[r]'hr))
      (_ : ∀ (r : ℕ) (hr : r + 1 < U.length), U[r]'(Nat.lt_of_succ_lt hr) ≠ U[r + 1]'hr)
      (_ : ∀ (r₁ r₂ : ℕ) (_ : r₁ < r₂) (hr₂ : r₂ + 1 < U.length) (X : R3),
        X ∈ segment ℝ (U[r₁]'(by omega)) (U[r₁ + 1]'(by omega)) →
        X ∈ segment ℝ (U[r₂]'(Nat.lt_of_succ_lt hr₂)) (U[r₂ + 1]'hr₂) →
        r₂ = r₁ + 1 ∧ X = U[r₂]'(Nat.lt_of_succ_lt hr₂))
      (_ : ∀ (r : ℕ) (hr : r + 1 < U.length),
        w_0 ∈ segment ℝ (U[r]'(Nat.lt_of_succ_lt hr)) (U[r + 1]'hr) → r = 0)
      (_ : ∀ (r : ℕ) (hr : r + 1 < U.length),
        w_L ∈ segment ℝ (U[r]'(Nat.lt_of_succ_lt hr)) (U[r + 1]'hr) → r + 2 = U.length),
      IsSimplePoly (V_of U) := by
    intro U hK2 hU0 hUL hUz hUne hUpair hUw0 hUwL
    have hLen := hVof_len U
    have h3 : 3 ≤ (V_of U).length := by omega
    apply hSimple_of_pairLt (V_of U) h3
    · 
      intro k hk
      rcases hVof_edge_class U hK2 hU0 hUL k hk with
        ⟨hk0, _⟩ | ⟨r, hr, hk_eq, _⟩ | ⟨hkK, _⟩ | ⟨m, hm, hk_eq, _⟩
      · intro hEq
        have hmod1 : (k + 1) % (V_of U).length = 1 + 0 := by
          rw [hk0]; exact Nat.mod_eq_of_lt (by omega)
        have hAw0 : A_col = w_0 :=
          (hVof_0 U (by omega)).symm.trans
            ((hGetEq (V_of U) 0 k (by omega) hk hk0.symm).trans
              (hEq.trans ((hGetEq (V_of U) _ (1 + 0) _ (by omega) hmod1).trans
                ((hVof_U U 0 (by omega) (by omega)).trans hU0))))
        have hXY := congrArg projXY hAw0
        rw [hLift_xy] at hXY
        exact hNeA hXY
      · intro hEq
        have hmod1 : (k + 1) % (V_of U).length = 1 + (r + 1) := by
          rw [hk_eq, show 1 + r + 1 = 1 + (r + 1) by omega]
          exact Nat.mod_eq_of_lt (by omega)
        have hUeq : U[r]'(Nat.lt_of_succ_lt hr) = U[r + 1]'hr :=
          (hVof_U U r (Nat.lt_of_succ_lt hr) (by omega)).symm.trans
            ((hGetEq (V_of U) (1 + r) k (by omega) hk hk_eq.symm).trans
              (hEq.trans ((hGetEq (V_of U) _ (1 + (r + 1)) _ (by omega) hmod1).trans
                (hVof_U U (r + 1) hr (by omega)))))
        exact hUne r hr hUeq
      · intro hEq
        have hk_u : k = 1 + (U.length - 1) := by omega
        have hmod1 : (k + 1) % (V_of U).length = U.length + 1 := by
          rw [hkK]; exact Nat.mod_eq_of_lt (by omega)
        have hwLC : w_L = C_col :=
          hUL.symm.trans ((hVof_U U (U.length - 1) (by omega) (by omega)).symm.trans
            ((hGetEq (V_of U) (1 + (U.length - 1)) k (by omega) hk hk_u.symm).trans
              (hEq.trans ((hGetEq (V_of U) _ (U.length + 1) _ (by omega) hmod1).trans
                (hVof_C U (by omega))))))
        have hXY := congrArg projXY hwLC
        rw [hLift_xy] at hXY
        exact hNeC hXY
      · intro hEq
        have hmod0 : k = (U.length + 1 + m) % (V_of U).length := by
          rw [← hk_eq]; exact (Nat.mod_eq_of_lt hk).symm
        have hmod1 : (k + 1) % (V_of U).length =
            (U.length + 1 + (m + 1)) % (V_of U).length := by
          rw [hk_eq, show U.length + 1 + m + 1 = U.length + 1 + (m + 1) by omega]
        have hBgeq : bgChain[m]'(Nat.lt_of_succ_lt hm) = bgChain[m + 1]'hm :=
          (hVof_bg_align U m (Nat.lt_of_succ_lt hm) (Nat.mod_lt _ (by omega))).symm.trans
            ((hGetEq (V_of U) _ k (Nat.mod_lt _ (by omega)) hk hmod0.symm).trans
              (hEq.trans ((hGetEq (V_of U) _ _ _ (Nat.mod_lt _ (by omega)) hmod1).trans
                (hVof_bg_align U (m + 1) hm (Nat.mod_lt _ (by omega))))))
        exact hBg_ne m hm hBgeq
    · 
      intro k₁ k₂ hk12 hk₂ X hX1 hX2
      have hk₁ : k₁ < (V_of U).length := Nat.lt_trans hk12 hk₂
      rcases hVof_edge_class U hK2 hU0 hUL k₁ hk₁ with
        ⟨rfl, hE1⟩ | ⟨r₁, hr₁, rfl, hE1⟩ | ⟨rfl, hE1⟩ | ⟨m₁, hm₁, rfl, hE1⟩
      · 
        rw [hE1] at hX1
        rcases hVof_edge_class U hK2 hU0 hUL k₂ hk₂ with
          ⟨rfl, _⟩ | ⟨r₂, hr₂, rfl, hE2⟩ | ⟨rfl, hE2⟩ | ⟨m₂, hm₂, rfl, hE2⟩
        · omega
        · rw [hE2] at hX2
          have hz_ge : z_hi ≤ projZ X :=
            hSeg_projZ_ge (hUz r₂ (Nat.lt_of_succ_lt hr₂)) (hUz (r₂ + 1) hr₂) hX2
          have hXw0 : X = w_0 := (hSeg_rise_z hZA (hLift_z z_hi p_start) hX1).2 hz_ge
          have hr2_0 : r₂ = 0 := hUw0 r₂ hr₂ (hXw0 ▸ hX2)
          subst hr2_0
          left
          refine ⟨rfl, ?_⟩
          exact hXw0.trans (hU0.symm.trans (hVof_U U 0 (by omega) hk₂).symm)
        · exfalso
          rw [hE2] at hX2
          have hDisj3D : Disjoint (segment ℝ A_col w_0) (segment ℝ w_L C_col) := by
            apply hDisj_of_projXY
            simpa [w_0, w_L, hLift_xy] using hDisjCol
          exact Set.disjoint_left.mp hDisj3D hX1 hX2
        · rw [hE2] at hX2
          by_cases hm2_lt : m₂ + 2 < B
          · exfalso
            have hDisj2D := (hColBg m₂ hm₂).1 hm2_lt
            have hDisj3D : Disjoint (segment ℝ A_col w_0)
                (segment ℝ (bgChain[m₂]'(Nat.lt_of_succ_lt hm₂)) (bgChain[m₂ + 1]'hm₂)) := by
              apply hDisj_of_projXY
              simpa [w_0, hLift_xy] using hDisj2D
            exact Set.disjoint_left.mp hDisj3D hX1 hX2
          · have hm2_eq : m₂ + 2 = B := by omega
            have hXY1 : projXY X ∈ segment ℝ (projXY A_col) p_start := by
              have h := hProjXY_mem_seg hX1
              rwa [hLift_xy] at h
            have hXY2 : projXY X ∈
                segment ℝ (projXY (bgChain[m₂]'(Nat.lt_of_succ_lt hm₂)))
                  (projXY (bgChain[m₂ + 1]'hm₂)) :=
              hProjXY_mem_seg hX2
            have hXY_eq : projXY X = projXY A_col :=
              Set.mem_singleton_iff.mp (((hColBg m₂ hm₂).2.1 hm2_eq).2 ⟨hXY1, hXY2⟩)
            have hNeAw0 : projXY A_col ≠ projXY w_0 := by
              simpa [w_0, hLift_xy] using hNeA
            have hXA : X = A_col :=
              hEq_of_projXY_mem_seg hNeAw0 hX1 (left_mem_segment ℝ _ _) hXY_eq
            right
            exact ⟨rfl, by omega, hXA.trans (hVof_0 U (by omega)).symm⟩
      · 
        rw [hE1] at hX1
        have hz_ge : z_hi ≤ projZ X :=
          hSeg_projZ_ge (hUz r₁ (Nat.lt_of_succ_lt hr₁)) (hUz (r₁ + 1) hr₁) hX1
        rcases hVof_edge_class U hK2 hU0 hUL k₂ hk₂ with
          ⟨rfl, _⟩ | ⟨r₂, hr₂, rfl, hE2⟩ | ⟨rfl, hE2⟩ | ⟨m₂, hm₂, rfl, hE2⟩
        · omega
        · rw [hE2] at hX2
          obtain ⟨hstep, hX_eq⟩ := hUpair r₁ r₂ (by omega) hr₂ X hX1 hX2
          left
          refine ⟨by omega, ?_⟩
          exact hX_eq.trans (hVof_U U r₂ (Nat.lt_of_succ_lt hr₂) hk₂).symm
        · rw [hE2] at hX2
          have hXwL : X = w_L := (hSeg_fall_z (hLift_z z_hi p_end) hZC hX2).2 hz_ge
          have hr1_end : r₁ + 2 = U.length := hUwL r₁ hr₁ (hXwL ▸ hX1)
          left
          refine ⟨by omega, ?_⟩
          have hk₂_u : U.length = 1 + (U.length - 1) := by omega
          have hVU : (V_of U)[U.length]'hk₂ = w_L :=
            (hGetEq (V_of U) U.length (1 + (U.length - 1)) hk₂ (by omega) hk₂_u).trans
              ((hVof_U U (U.length - 1) (by omega) (by omega)).trans hUL)
          exact hXwL.trans hVU.symm
        · exfalso
          rw [hE2] at hX2
          have hz_lt : projZ X < z_hi :=
            hSeg_projZ_lt (hBg_z m₂ (Nat.lt_of_succ_lt hm₂)) (hBg_z (m₂ + 1) hm₂) hX2
          linarith
      · 
        rw [hE1] at hX1
        rcases hVof_edge_class U hK2 hU0 hUL k₂ hk₂ with
          ⟨rfl, _⟩ | ⟨r₂, hr₂, rfl, _⟩ | ⟨rfl, _⟩ | ⟨m₂, hm₂, rfl, hE2⟩
        · omega
        · omega
        · omega
        · rw [hE2] at hX2
          by_cases hm2_0 : m₂ = 0
          · subst hm2_0
            have hXY1 : projXY X ∈ segment ℝ p_end (projXY C_col) := by
              have h := hProjXY_mem_seg hX1
              rwa [hLift_xy] at h
            have hXY2 : projXY X ∈
                segment ℝ (projXY (bgChain[0]'(Nat.lt_of_succ_lt hm₂)))
                  (projXY (bgChain[0 + 1]'hm₂)) :=
              hProjXY_mem_seg hX2
            have hXY_eq : projXY X = projXY C_col :=
              Set.mem_singleton_iff.mp (((hColBg 0 hm₂).2.2.1 rfl).2 ⟨hXY1, hXY2⟩)
            have hNewLC : projXY w_L ≠ projXY C_col := by
              simpa [w_L, hLift_xy] using hNeC
            have hXC : X = C_col :=
              hEq_of_projXY_mem_seg hNewLC hX1 (right_mem_segment ℝ _ _) hXY_eq
            left
            refine ⟨by omega, ?_⟩
            have hVC : (V_of U)[U.length + 1 + 0]'hk₂ = C_col :=
              (hGetEq (V_of U) (U.length + 1 + 0) (U.length + 1) hk₂ (by omega) (by omega)).trans
                (hVof_C U (by omega))
            exact hXC.trans hVC.symm
          · exfalso
            have hDisj2D := (hColBg m₂ hm₂).2.2.2 (by omega)
            have hDisj3D : Disjoint (segment ℝ w_L C_col)
                (segment ℝ (bgChain[m₂]'(Nat.lt_of_succ_lt hm₂)) (bgChain[m₂ + 1]'hm₂)) := by
              apply hDisj_of_projXY
              simpa [w_L, hLift_xy] using hDisj2D
            exact Set.disjoint_left.mp hDisj3D hX1 hX2
      · 
        rw [hE1] at hX1
        rcases hVof_edge_class U hK2 hU0 hUL k₂ hk₂ with
          ⟨rfl, _⟩ | ⟨r₂, hr₂, rfl, _⟩ | ⟨rfl, _⟩ | ⟨m₂, hm₂, rfl, hE2⟩
        · omega
        · omega
        · omega
        · rw [hE2] at hX2
          obtain ⟨hstep, hX_eq⟩ := hBg_pairLt m₁ m₂ (by omega) hm₂ X hX1 hX2
          left
          refine ⟨by omega, ?_⟩
          have hmod : U.length + 1 + m₂ = (U.length + 1 + m₂) % (V_of U).length :=
            (Nat.mod_eq_of_lt hk₂).symm
          have hVbg : (V_of U)[U.length + 1 + m₂]'hk₂ = bgChain[m₂]'(Nat.lt_of_succ_lt hm₂) :=
            (hGetEq (V_of U) _ _ hk₂ (Nat.mod_lt _ (by omega)) hmod).trans
              (hVof_bg_align U m₂ (Nat.lt_of_succ_lt hm₂) _)
          exact hX_eq.trans hVbg.symm

  
  
  
  have hW_ne : ∀ (k : ℕ) (hk : k + 1 < W.length),
      W[k]'(Nat.lt_of_succ_lt hk) ≠ W[k + 1]'hk := by
    intro k hk hEq
    have hkC : k + 1 < C_2d.length := by omega
    have hXY := congrArg projXY hEq
    rw [hW_get k (Nat.lt_of_succ_lt hk) (Nat.lt_of_succ_lt hkC),
        hW_get (k + 1) hk hkC, hLift_xy, hLift_xy] at hXY
    exact hC2D_ne k hkC hXY

  have hW_vert_in_seg : ∀ (r k : ℕ) (hr : r < W.length) (hk : k + 1 < W.length),
      W[r]'hr ∈ segment ℝ (W[k]'(Nat.lt_of_succ_lt hk)) (W[k + 1]'hk) →
      r = k ∨ r = k + 1 := by
    intro r k hr hk hmem
    have hrC : r < C_2d.length := by omega
    have hkC : k + 1 < C_2d.length := by omega
    have hXY := hProjXY_mem_seg hmem
    rw [hW_get r hr hrC, hW_get k (Nat.lt_of_succ_lt hk) (Nat.lt_of_succ_lt hkC),
        hW_get (k + 1) hk hkC, hLift_xy, hLift_xy, hLift_xy] at hXY
    exact hC2D_vert_in_seg r k hrC hkC hXY

  have hW_inj : ∀ (a b : ℕ) (hab : a < b) (hb : b < W.length),
      W[a]'(Nat.lt_trans hab hb) ≠ W[b]'hb := by
    intro a b hab hb hEq
    have hbC : b < C_2d.length := by omega
    have hXY := congrArg projXY hEq
    rw [hW_get a (Nat.lt_trans hab hb) (Nat.lt_trans hab hbC),
        hW_get b hb hbC, hLift_xy, hLift_xy] at hXY
    exact hC2D_inj a b hab hbC hXY

  have hW_pairLt : ∀ (k₁ k₂ : ℕ) (_ : k₁ < k₂) (hk₂ : k₂ + 1 < W.length) (X : R3),
      X ∈ segment ℝ (W[k₁]'(by omega)) (W[k₁ + 1]'(by omega)) →
      X ∈ segment ℝ (W[k₂]'(Nat.lt_of_succ_lt hk₂)) (W[k₂ + 1]'hk₂) →
      k₂ = k₁ + 1 ∧ X = W[k₂]'(Nat.lt_of_succ_lt hk₂) := by
    intro k₁ k₂ hk12 hk₂ X hX1 hX2
    have hk₁C : k₁ + 1 < C_2d.length := by omega
    have hk₂C : k₂ + 1 < C_2d.length := by omega
    have hXY1 : projXY X ∈ segment ℝ (C_2d[k₁]'(Nat.lt_of_succ_lt hk₁C)) (C_2d[k₁ + 1]'hk₁C) := by
      have h := hProjXY_mem_seg hX1
      rwa [hW_get k₁ _ (Nat.lt_of_succ_lt hk₁C), hW_get (k₁ + 1) _ hk₁C, hLift_xy, hLift_xy] at h
    have hXY2 : projXY X ∈ segment ℝ (C_2d[k₂]'(Nat.lt_of_succ_lt hk₂C)) (C_2d[k₂ + 1]'hk₂C) := by
      have h := hProjXY_mem_seg hX2
      rwa [hW_get k₂ _ (Nat.lt_of_succ_lt hk₂C), hW_get (k₂ + 1) _ hk₂C, hLift_xy, hLift_xy] at h
    have hzX : projZ X = z_hi :=
      hSeg_projZ_eq (hW_z k₁ (by omega)) (hW_z (k₁ + 1) (by omega)) hX1
    by_cases hstep : k₂ = k₁ + 1
    · subst hstep
      have hk₁2C : k₁ + 2 < C_2d.length := hk₂C
      have hXY2' : projXY X ∈ segment ℝ (C_2d[k₁ + 1]'hk₁C) (C_2d[k₁ + 2]'hk₁2C) := hXY2
      have hXY_eq : projXY X = C_2d[k₁ + 1]'hk₁C :=
        Set.mem_singleton_iff.mp (hC2D_adj k₁ hk₁2C ⟨hXY1, hXY2'⟩)
      refine ⟨rfl, ?_⟩
      calc X = liftPt2D z_hi (projXY X) := (hEq_of_projZ_lift X z_hi hzX).symm
        _ = liftPt2D z_hi (C_2d[k₁ + 1]'hk₁C) := by rw [hXY_eq]
        _ = W[k₁ + 1]'(Nat.lt_of_succ_lt hk₂) := (hW_get (k₁ + 1) _ hk₁C).symm
    · exfalso
      exact Set.disjoint_left.mp (hC2D_disj k₁ k₂ hk₁C hk₂C (by omega)) hXY1 hXY2

  have hSimp_chain : IsSimplePoly V_chain := by
    change IsSimplePoly (V_of W)
    exact hMasterSpliceSimple W (by omega) hW_0
      (by rw [hGetEq W (W.length - 1) L (by omega) (by omega) (by omega)]; exact hW_L)
      (fun r hr => le_of_eq (hW_z r hr).symm)
      hW_ne hW_pairLt
      (fun r hr hw0_mem => by
        rw [← hW_0] at hw0_mem
        rcases hW_vert_in_seg 0 r (by omega) hr hw0_mem with h | h <;> omega)
      (fun r hr hwL_mem => by
        rw [← hW_L] at hwL_mem
        rcases hW_vert_in_seg L r (by omega) hr hwL_mem with h | h <;> omega)

  let U_part : ℕ → List R3 := fun m => [w_0, P_apex] ++ W.drop m
  let V_part : ℕ → List R3 := fun m => V_of (U_part m)

  have hUpart_len : ∀ (m : ℕ), 1 ≤ m → m ≤ L → (U_part m).length = 3 + L - m := by
    intro m hm1 hmL
    simp [U_part, List.length_drop, hW_len]
    omega

  have hUpart_0 : ∀ (m : ℕ) (h0 : 0 < (U_part m).length),
      (U_part m)[0]'h0 = w_0 := by
    intro m _
    simp [U_part]

  have hUpart_1 : ∀ (m : ℕ) (h1 : 1 < (U_part m).length),
      (U_part m)[1]'h1 = P_apex := by
    intro m _
    simp [U_part]

  have hUpart_2t : ∀ (m t : ℕ) (ht : m + t < W.length)
      (hk : 2 + t < (U_part m).length),
      (U_part m)[2 + t]'hk = W[m + t]'ht := by
    intro m t ht hk
    have hcons : U_part m = w_0 :: P_apex :: W.drop m := by simp [U_part]
    have hlt1 : t + 2 < (w_0 :: P_apex :: W.drop m).length := by
      simp only [List.length_cons, List.length_drop]
      omega
    calc (U_part m)[2 + t]'hk
        = (w_0 :: P_apex :: W.drop m)[t + 2]'hlt1 := by
            simp only [hcons]
            exact hGetEq _ (2 + t) (t + 2) _ hlt1 (Nat.add_comm 2 t)
      _ = (W.drop m)[t]'(by simp only [List.length_drop]; omega) := rfl
      _ = W[m + t]'ht := List.getElem_drop

  have hUpart_last : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmL : m ≤ L),
      (U_part m)[(U_part m).length - 1]'(by rw [hUpart_len m hm1 hmL]; omega) = w_L := by
    intro m hm1 hmL
    have hLen := hUpart_len m hm1 hmL
    have hidx : (U_part m).length - 1 = 2 + (L - m) := by omega
    calc (U_part m)[(U_part m).length - 1]'(by omega)
        = (U_part m)[2 + (L - m)]'(by omega) := hGetEq (U_part m) _ _ _ _ hidx
      _ = W[m + (L - m)]'(by omega) := hUpart_2t m (L - m) (by omega) (by omega)
      _ = W[L]'(by omega) := hGetEq W _ L _ (by omega) (by omega)
      _ = w_L := hW_L

  have hUpart_edge_class : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmL : m ≤ L)
      (r : ℕ) (hr : r + 1 < (U_part m).length),
      let E_r := segment ℝ ((U_part m)[r]'(Nat.lt_of_succ_lt hr)) ((U_part m)[r + 1]'hr)
      (r = 0 ∧ E_r = segment ℝ w_0 P_apex) ∨
      (r = 1 ∧ E_r = segment ℝ P_apex (W[m]'(by omega))) ∨
      (∃ (t : ℕ) (ht : m + t + 1 < W.length), r = 2 + t ∧
        E_r = segment ℝ (W[m + t]'(Nat.lt_of_succ_lt ht)) (W[m + t + 1]'ht)) := by
    intro m hm1 hmL r hr E_r
    have hLen := hUpart_len m hm1 hmL
    by_cases hr0 : r = 0
    · left
      refine ⟨hr0, ?_⟩
      dsimp only [E_r]
      have he0 : (U_part m)[r]'(Nat.lt_of_succ_lt hr) = w_0 :=
        (hGetEq (U_part m) r 0 _ (by omega) hr0).trans (hUpart_0 m (by omega))
      have he1 : (U_part m)[r + 1]'hr = P_apex :=
        (hGetEq (U_part m) (r + 1) 1 hr (by omega) (by omega)).trans (hUpart_1 m (by omega))
      rw [he0, he1]
    · by_cases hr1 : r = 1
      · right; left
        refine ⟨hr1, ?_⟩
        dsimp only [E_r]
        have he0 : (U_part m)[r]'(Nat.lt_of_succ_lt hr) = P_apex :=
          (hGetEq (U_part m) r 1 _ (by omega) hr1).trans (hUpart_1 m (by omega))
        have he1 : (U_part m)[r + 1]'hr = W[m]'(by omega) := by
          calc (U_part m)[r + 1]'hr
              = (U_part m)[2 + 0]'(by omega) := hGetEq (U_part m) _ (2 + 0) hr (by omega) (by omega)
            _ = W[m + 0]'(by omega) := hUpart_2t m 0 (by omega) (by omega)
            _ = W[m]'(by omega) := hGetEq W (m + 0) m _ (by omega) (Nat.add_zero m)
        rw [he0, he1]
      · right; right
        let t : ℕ := r - 2
        have ht : m + t + 1 < W.length := by dsimp [t]; omega
        have hr_eq : r = 2 + t := by dsimp [t]; omega
        refine ⟨t, ht, hr_eq, ?_⟩
        dsimp only [E_r]
        have he0 : (U_part m)[r]'(Nat.lt_of_succ_lt hr) = W[m + t]'(Nat.lt_of_succ_lt ht) :=
          (hGetEq (U_part m) r (2 + t) _ (by omega) hr_eq).trans
            (hUpart_2t m t (Nat.lt_of_succ_lt ht) (by omega))
        have he1 : (U_part m)[r + 1]'hr = W[m + t + 1]'ht := by
          calc (U_part m)[r + 1]'hr
              = (U_part m)[2 + (t + 1)]'(by omega) :=
                  hGetEq (U_part m) _ (2 + (t + 1)) hr (by omega) (by omega)
            _ = W[m + (t + 1)]'(by omega) := hUpart_2t m (t + 1) (by omega) (by omega)
            _ = W[m + t + 1]'ht := hGetEq W (m + (t + 1)) (m + t + 1) _ ht (by omega)
        rw [he0, he1]

  have hConeGen_z : ∀ {u X : R3},
      projZ u = z_hi → X ∈ segment ℝ u P_apex →
      z_hi ≤ projZ X ∧ (projZ X ≤ z_hi → X = u) := by
    intro u X hu hX
    rw [segment_eq_image ℝ] at hX
    rcases hX with ⟨α, ⟨hα0, hα1⟩, rfl⟩
    dsimp only
    have hz : projZ ((1 - α) • u + α • P_apex) = z_hi + α := by
      rw [hProjZ_comb, hu, hLift_z]
      ring
    refine ⟨by linarith, ?_⟩
    intro hle
    have hα_0 : α = 0 := by linarith
    rw [hα_0]
    simp

  have hConeGen_rev_z : ∀ {u X : R3},
      projZ u = z_hi → X ∈ segment ℝ P_apex u →
      z_hi ≤ projZ X ∧ (projZ X ≤ z_hi → X = u) := by
    intro u X hu hX
    rw [segment_symm] at hX
    exact hConeGen_z hu hX

  have hSimp_part : ∀ (m : ℕ), 1 ≤ m → m ≤ L → IsSimplePoly (V_part m) := by
    intro m hm1 hmL
    have hLen := hUpart_len m hm1 hmL
    have hUz : ∀ (r : ℕ) (hr : r < (U_part m).length), z_hi ≤ projZ ((U_part m)[r]'hr) := by
      intro r hr
      by_cases hr0 : r = 0
      · rw [hGetEq (U_part m) r 0 hr (by omega) hr0, hUpart_0 m (by omega), hLift_z]
      · by_cases hr1 : r = 1
        · rw [hGetEq (U_part m) r 1 hr (by omega) hr1, hUpart_1 m (by omega), hLift_z]
          linarith
        · let t : ℕ := r - 2
          rw [hGetEq (U_part m) r (2 + t) hr (by omega) (by dsimp [t]; omega),
              hUpart_2t m t (by dsimp [t]; omega) (by omega), hW_z]
    have hUne : ∀ (r : ℕ) (hr : r + 1 < (U_part m).length),
        (U_part m)[r]'(Nat.lt_of_succ_lt hr) ≠ (U_part m)[r + 1]'hr := by
      intro r hr hEq
      by_cases hr0 : r = 0
      · have he0 : (U_part m)[r]'(Nat.lt_of_succ_lt hr) = w_0 :=
          (hGetEq (U_part m) r 0 _ (by omega) hr0).trans (hUpart_0 m (by omega))
        have he1 : (U_part m)[r + 1]'hr = P_apex :=
          (hGetEq (U_part m) (r + 1) 1 hr (by omega) (by omega)).trans (hUpart_1 m (by omega))
        have hz := congrArg projZ (he0.symm.trans (hEq.trans he1))
        rw [hLift_z, hLift_z] at hz
        linarith
      · by_cases hr1 : r = 1
        · have he0 : (U_part m)[r]'(Nat.lt_of_succ_lt hr) = P_apex :=
            (hGetEq (U_part m) r 1 _ (by omega) hr1).trans (hUpart_1 m (by omega))
          have he1 : (U_part m)[r + 1]'hr = W[m + 0]'(by omega) :=
            (hGetEq (U_part m) (r + 1) (2 + 0) hr (by omega) (by omega)).trans
              (hUpart_2t m 0 (by omega) (by omega))
          have hz := congrArg projZ (he0.symm.trans (hEq.trans he1))
          rw [hLift_z, hW_z] at hz
          linarith
        · let t : ℕ := r - 2
          have ht : m + t + 1 < W.length := by dsimp [t]; omega
          have he0 : (U_part m)[r]'(Nat.lt_of_succ_lt hr) = W[m + t]'(Nat.lt_of_succ_lt ht) :=
            (hGetEq (U_part m) r (2 + t) _ (by omega) (by dsimp [t]; omega)).trans
              (hUpart_2t m t (Nat.lt_of_succ_lt ht) (by omega))
          have he1 : (U_part m)[r + 1]'hr = W[m + t + 1]'ht :=
            (hGetEq (U_part m) (r + 1) (2 + (t + 1)) hr (by omega) (by dsimp [t]; omega)).trans
              ((hUpart_2t m (t + 1) (by dsimp [t]; omega) (by omega)).trans
                (hGetEq W (m + (t + 1)) (m + t + 1) _ ht (by omega)))
          exact hW_ne (m + t) ht (he0.symm.trans (hEq.trans he1))
    have hUw0 : ∀ (r : ℕ) (hr : r + 1 < (U_part m).length),
        w_0 ∈ segment ℝ ((U_part m)[r]'(Nat.lt_of_succ_lt hr)) ((U_part m)[r + 1]'hr) →
        r = 0 := by
      intro r hr hmem
      rcases hUpart_edge_class m hm1 hmL r hr with
        ⟨hr0, _⟩ | ⟨_, hE⟩ | ⟨t, ht, _, hE⟩
      · exact hr0
      · exfalso
        rw [hE] at hmem
        have hw0_eq : w_0 = W[m]'(by omega) :=
          (hConeGen_rev_z (hW_z m (by omega)) hmem).2 (le_of_eq (hLift_z z_hi p_start))
        exact hW_inj 0 m (by omega) (by omega) (hW_0.trans hw0_eq)
      · exfalso
        rw [hE, ← hW_0] at hmem
        rcases hW_vert_in_seg 0 (m + t) (by omega) ht hmem with h | h <;> omega
    have hUwL : ∀ (r : ℕ) (hr : r + 1 < (U_part m).length),
        w_L ∈ segment ℝ ((U_part m)[r]'(Nat.lt_of_succ_lt hr)) ((U_part m)[r + 1]'hr) →
        r + 2 = (U_part m).length := by
      intro r hr hmem
      rcases hUpart_edge_class m hm1 hmL r hr with
        ⟨_, hE⟩ | ⟨hr1, hE⟩ | ⟨t, ht, hr_eq, hE⟩
      · exfalso
        rw [hE] at hmem
        have hwL_eq : w_L = w_0 :=
          (hConeGen_z (hLift_z z_hi p_start) hmem).2 (le_of_eq (hLift_z z_hi p_end))
        exact hW_inj 0 L (by omega) (by omega) (hW_0.trans (hwL_eq.symm.trans hW_L.symm))
      · rw [hE] at hmem
        have hwL_eq : w_L = W[m]'(by omega) :=
          (hConeGen_rev_z (hW_z m (by omega)) hmem).2 (le_of_eq (hLift_z z_hi p_end))
        have hm_eqL : m = L := by
          by_contra hne
          exact hW_inj m L (by omega) (by omega) (hwL_eq.symm.trans hW_L.symm)
        omega
      · rw [hE, ← hW_L] at hmem
        rcases hW_vert_in_seg L (m + t) (by omega) ht hmem with h | h <;> omega
    have hUpair : ∀ (r₁ r₂ : ℕ) (_ : r₁ < r₂) (hr₂ : r₂ + 1 < (U_part m).length) (X : R3),
        X ∈ segment ℝ ((U_part m)[r₁]'(by omega)) ((U_part m)[r₁ + 1]'(by omega)) →
        X ∈ segment ℝ ((U_part m)[r₂]'(Nat.lt_of_succ_lt hr₂)) ((U_part m)[r₂ + 1]'hr₂) →
        r₂ = r₁ + 1 ∧ X = (U_part m)[r₂]'(Nat.lt_of_succ_lt hr₂) := by
      intro r₁ r₂ hr12 hr₂ X hX1 hX2
      rcases hUpart_edge_class m hm1 hmL r₁ (by omega) with
        ⟨rfl, hE1⟩ | ⟨rfl, hE1⟩ | ⟨t₁, ht₁, rfl, hE1⟩
      · rw [hE1] at hX1
        rcases hUpart_edge_class m hm1 hmL r₂ hr₂ with
          ⟨rfl, _⟩ | ⟨rfl, hE2⟩ | ⟨t₂, ht₂, rfl, hE2⟩
        · omega
        · rw [hE2] at hX2
          rw [segment_eq_image ℝ] at hX1 hX2
          rcases hX1 with ⟨α, ⟨hα0, hα1⟩, hXα⟩
          rcases hX2 with ⟨β, ⟨hβ0, hβ1⟩, hXβ⟩
          dsimp only at hXα hXβ
          have hzα : projZ X = z_hi + α := by
            rw [← hXα, hProjZ_comb, hLift_z, hLift_z]; ring
          have hzβ : projZ X = z_hi + (1 - β) := by
            rw [← hXβ, hProjZ_comb, hLift_z, hW_z]; ring
          have hβ_eq : β = 1 - α := by linarith
          by_cases hβ_0 : β = 0
          · have hα_1 : α = 1 := by linarith
            refine ⟨rfl, ?_⟩
            rw [← hXα, hα_1, sub_self, zero_smul, one_smul, zero_add]
            exact (hUpart_1 m _).symm
          · exfalso
            have hsmul : β • (w_0 - W[m]'(by omega)) = 0 := by
              calc β • (w_0 - W[m]'(by omega))
                  = ((1 - α) • w_0 + α • P_apex) -
                    ((1 - β) • P_apex + β • (W[m]'(by omega))) := by
                      rw [hβ_eq, show 1 - (1 - α) = α by ring]
                      simp only [smul_sub]
                      abel
                _ = 0 := sub_eq_zero.mpr (hXα.trans hXβ.symm)
            have hw0_ne : w_0 - W[m]'(by omega) ≠ 0 := by
              apply sub_ne_zero.mpr
              rw [← hW_0]
              exact hW_inj 0 m (by omega) (by omega)
            rcases smul_eq_zero.mp hsmul with h0 | h0
            · exact hβ_0 h0
            · exact hw0_ne h0
        · exfalso
          rw [hE2] at hX2
          have hzX : projZ X = z_hi :=
            hSeg_projZ_eq (hW_z (m + t₂) (Nat.lt_of_succ_lt ht₂)) (hW_z (m + t₂ + 1) ht₂) hX2
          have hXw0 : X = w_0 :=
            (hConeGen_z (hLift_z z_hi p_start) hX1).2 (le_of_eq hzX)
          rw [hXw0, ← hW_0] at hX2
          rcases hW_vert_in_seg 0 (m + t₂) (by omega) ht₂ hX2 with h | h <;> omega
      · rw [hE1] at hX1
        rcases hUpart_edge_class m hm1 hmL r₂ hr₂ with
          ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨t₂, ht₂, rfl, hE2⟩
        · omega
        · omega
        · rw [hE2] at hX2
          have hzX : projZ X = z_hi :=
            hSeg_projZ_eq (hW_z (m + t₂) (Nat.lt_of_succ_lt ht₂)) (hW_z (m + t₂ + 1) ht₂) hX2
          have hXWm : X = W[m]'(by omega) :=
            (hConeGen_rev_z (hW_z m (by omega)) hX1).2 (le_of_eq hzX)
          rw [hXWm] at hX2
          rcases hW_vert_in_seg m (m + t₂) (by omega) ht₂ hX2 with h | h
          · have ht2_0 : t₂ = 0 := by omega
            subst ht2_0
            refine ⟨rfl, ?_⟩
            rw [hXWm]
            exact ((hUpart_2t m 0 (by omega) _).trans
              (hGetEq W (m + 0) m _ (by omega) (Nat.add_zero m))).symm
          · omega
      · rw [hE1] at hX1
        rcases hUpart_edge_class m hm1 hmL r₂ hr₂ with
          ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨t₂, ht₂, rfl, hE2⟩
        · omega
        · omega
        · rw [hE2] at hX2
          obtain ⟨hstep, hX_eq⟩ := hW_pairLt (m + t₁) (m + t₂) (by omega) ht₂ X hX1 hX2
          refine ⟨by omega, ?_⟩
          exact hX_eq.trans (hUpart_2t m t₂ (Nat.lt_of_succ_lt ht₂) _).symm
    exact hMasterSpliceSimple (U_part m) (by omega)
      (hUpart_0 m (by omega)) (hUpart_last m hm1 hmL) hUz hUne hUpair hUw0 hUwL

  
  
  
  have hSeedStep : Relation.EqvGen PLDeltaStep V_chain (V_part 1) := by
    let w_1 : R3 := W[1]'(by omega)
    let tail₂ : List R3 := W.drop 2 ++ [C_col] ++ V_rest
    have hW_split0 : W = w_0 :: W.drop 1 := by
      have h := List.drop_eq_getElem_cons (l := W) (i := 0) (by omega)
      simpa [hW_0] using h
    have hW_split1 : W.drop 1 = w_1 :: W.drop 2 := by
      simpa [w_1] using (List.drop_eq_getElem_cons (l := W) (i := 1) (by omega)).symm
    have hChain_eq : V_chain = [A_col] ++ [w_0, w_1] ++ tail₂ := by
      change V_of W = [A_col] ++ [w_0, w_1] ++ tail₂
      dsimp only [V_of, tail₂]
      rw [hW_split0, hW_split1]
      simp [List.append_assoc]
    have hPart1_eq : V_part 1 = [A_col] ++ [w_0, P_apex, w_1] ++ tail₂ := by
      dsimp only [V_part, V_of, U_part, tail₂]
      rw [hW_split1]
      simp [List.append_assoc]
    have hw01_ne : w_0 ≠ w_1 := by
      rw [← hW_0]
      exact hW_ne 0 (by omega)
    have hNotCol : ¬ Collinear ℝ ({w_0, P_apex, w_1} : Set R3) := by
      rw [Set.insert_comm w_0 P_apex {w_1}]
      exact hApexNotCollinear (hLift_z (z_hi + 1) (0, 0))
        (hLift_z z_hi p_start) (hW_z 1 (by omega)) hw01_ne
    have hChain_len : 5 ≤ V_chain.length := by
      rw [hChain_eq]
      simp only [List.length_append, List.length_cons, List.length_nil, tail₂]
      omega
    have hHullEq :
        plPolyImage V_chain ∩ convexHull ℝ ({w_0, P_apex, w_1} : Set R3) =
          segment ℝ w_0 w_1 := by
      rw [hPolyImage_eq_edgeUnion V_chain (by omega)]
      apply Set.Subset.antisymm
      · rintro X ⟨hXedge, hXhull⟩
        rw [Set.insert_comm w_0 P_apex {w_1}] at hXhull
        obtain ⟨q, hq, θ, ⟨hθ0, hθ1⟩, rfl⟩ := hHullApexDecomp hXhull
        have hqz : projZ q = z_hi :=
          hSeg_projZ_eq (hLift_z z_hi p_start) (hW_z 1 (by omega)) hq
        have hXz_theta : projZ ((1 - θ) • P_apex + θ • q) = z_hi + (1 - θ) := by
          rw [hProjZ_comb, hLift_z, hqz]
          ring
        obtain ⟨r, hr, hXr⟩ :=
          hHighEdgeFilter W (by omega) hW_0
            (by rw [hGetEq W (W.length - 1) L (by omega) (by omega) (by omega)]; exact hW_L)
            ((1 - θ) • P_apex + θ • q) hXedge (by linarith)
        have hXz_eq : projZ ((1 - θ) • P_apex + θ • q) = z_hi :=
          hSeg_projZ_eq (hW_z r (Nat.lt_of_succ_lt hr)) (hW_z (r + 1) hr) hXr
        have hθ_eq1 : θ = 1 := by linarith
        simpa [hθ_eq1] using hq
      · intro X hXseg
        refine ⟨?_, segment_subset_convexHull (by simp) (by simp) hXseg⟩
        rw [plEdgeUnion, Set.mem_iUnion]
        refine ⟨⟨1, by omega⟩, ?_⟩
        have hmod : (1 + 1) % V_chain.length = 2 := Nat.mod_eq_of_lt (by omega)
        have hv1 : V_chain[1]'(by omega) = w_0 := by
          have hlt : 1 < ([A_col] ++ [w_0, w_1] ++ tail₂).length := by
            rw [← hChain_eq]; omega
          calc V_chain[1]'(by omega)
              = ([A_col] ++ [w_0, w_1] ++ tail₂)[1]'hlt := by simp only [hChain_eq]
            _ = w_0 := rfl
        have hv2 : V_chain[(1 + 1) % V_chain.length]'(Nat.mod_lt _ (by omega)) = w_1 := by
          have hlt : 2 < ([A_col] ++ [w_0, w_1] ++ tail₂).length := by
            rw [← hChain_eq]; omega
          calc V_chain[(1 + 1) % V_chain.length]'(Nat.mod_lt _ (by omega))
              = V_chain[2]'(by omega) := hGetEq V_chain _ 2 _ (by omega) hmod
            _ = ([A_col] ++ [w_0, w_1] ++ tail₂)[2]'hlt := by simp only [hChain_eq]
            _ = w_1 := rfl
        rwa [hv1, hv2]
    have hExpand : ElementaryTriangleExpand V_chain (V_part 1) :=
      ⟨[A_col], w_0, P_apex, w_1, tail₂, hChain_eq, hPart1_eq, hNotCol, hHullEq⟩
    have hStep : PLDeltaStep V_chain (V_part 1) :=
      ⟨hSimp_chain, hSimp_part 1 (le_refl 1) hL_ge1, Or.inr (Or.inr (Or.inl hExpand))⟩
    exact Relation.EqvGen.rel _ _ hStep

  have hContractStep : ∀ (j : ℕ), 1 ≤ j → j + 1 ≤ L →
      PLDeltaStep (V_part j) (V_part (j + 1)) := by
    intro j hj1 hjL
    let w_j : R3 := W[j]'(by omega)
    let w_j1 : R3 := W[j + 1]'(by omega)
    let tail_next : List R3 := W.drop (j + 2) ++ [C_col] ++ V_rest
    have hW_drop_j : W.drop j = w_j :: W.drop (j + 1) := by
      simpa [w_j] using (List.drop_eq_getElem_cons (l := W) (i := j) (by omega)).symm
    have hW_drop_j1 : W.drop (j + 1) = w_j1 :: W.drop (j + 2) := by
      simpa [w_j1] using (List.drop_eq_getElem_cons (l := W) (i := j + 1) (by omega)).symm
    have hNext_eq : V_part (j + 1) = [A_col, w_0] ++ [P_apex, w_j1] ++ tail_next := by
      dsimp only [V_part, V_of, U_part, tail_next]
      rw [hW_drop_j1]
      simp [List.append_assoc]
    have hCurr_eq : V_part j = [A_col, w_0] ++ [P_apex, w_j, w_j1] ++ tail_next := by
      dsimp only [V_part, V_of, U_part, tail_next]
      rw [hW_drop_j, hW_drop_j1]
      simp [List.append_assoc]
    have hw_ne : w_j ≠ w_j1 := hW_ne j (by omega)
    have hNotCol : ¬ Collinear ℝ ({P_apex, w_j, w_j1} : Set R3) :=
      hApexNotCollinear (hLift_z (z_hi + 1) (0, 0))
        (hW_z j (by omega)) (hW_z (j + 1) (by omega)) hw_ne
    have hNext_len : 6 ≤ (V_part (j + 1)).length := by
      rw [hNext_eq]
      simp only [List.length_append, List.length_cons, List.length_nil, tail_next]
      omega
    have hHullEq :
        plPolyImage (V_part (j + 1)) ∩ convexHull ℝ ({P_apex, w_j, w_j1} : Set R3) =
          segment ℝ P_apex w_j1 := by
      rw [hPolyImage_eq_edgeUnion (V_part (j + 1)) (by omega)]
      apply Set.Subset.antisymm
      · rintro X ⟨hXedge, hXhull⟩
        obtain ⟨q, hq, θ, ⟨hθ0, hθ1⟩, hX_theta⟩ := hHullApexDecomp hXhull
        have hqz : projZ q = z_hi :=
          hSeg_projZ_eq (hW_z j (by omega)) (hW_z (j + 1) (by omega)) hq
        have hXz_theta : projZ X = z_hi + (1 - θ) := by
          rw [hX_theta, hProjZ_comb, hLift_z, hqz]
          ring
        have hU_len := hUpart_len (j + 1) (by omega) hjL
        obtain ⟨r, hr, hXr⟩ :=
          hHighEdgeFilter (U_part (j + 1)) (by omega)
            (hUpart_0 (j + 1) (by omega)) (hUpart_last (j + 1) (by omega) hjL)
            X hXedge (by linarith)
        rcases hUpart_edge_class (j + 1) (by omega) hjL r hr with
          ⟨_, hEr⟩ | ⟨_, hEr⟩ | ⟨t, ht, _, hEr⟩
        · rw [hEr, segment_eq_image ℝ] at hXr
          rcases hXr with ⟨α, ⟨hα0, hα1⟩, hXα⟩
          dsimp only at hXα
          have hXz_α : projZ X = z_hi + α := by
            rw [← hXα, hProjZ_comb, hLift_z, hLift_z]
            ring
          have hθ_eq : θ = 1 - α := by linarith
          by_cases hθ_0 : θ = 0
          · rw [hX_theta, hθ_0, sub_zero, one_smul, zero_smul, add_zero]
            exact left_mem_segment ℝ _ _
          · exfalso
            have hsmul : θ • (w_0 - q) = 0 := by
              calc θ • (w_0 - q)
                  = ((1 - α) • w_0 + α • P_apex) - ((1 - θ) • P_apex + θ • q) := by
                      rw [hθ_eq, show 1 - (1 - α) = α by ring]
                      simp only [smul_sub]
                      abel
                _ = 0 := sub_eq_zero.mpr (hXα.trans hX_theta)
            have hw0_eq_q : w_0 = q := by
              rcases smul_eq_zero.mp hsmul with h0 | h0
              · exact False.elim (hθ_0 h0)
              · exact sub_eq_zero.mp h0
            have hw0_mem : W[0]'(by omega) ∈ segment ℝ (W[j]'(by omega)) (W[j + 1]'(by omega)) := by
              rw [hW_0, hw0_eq_q]
              exact hq
            rcases hW_vert_in_seg 0 j (by omega) (by omega) hw0_mem with h | h <;> omega
        · rwa [hEr] at hXr
        · rw [hEr] at hXr
          have hXz_eq : projZ X = z_hi :=
            hSeg_projZ_eq (hW_z (j + 1 + t) (Nat.lt_of_succ_lt ht)) (hW_z (j + 1 + t + 1) ht) hXr
          have hθ_1 : θ = 1 := by linarith
          have hX_eq_q : X = q := by
            rw [hX_theta, hθ_1, sub_self, zero_smul, one_smul, zero_add]
          have hX1 : X ∈ segment ℝ (W[j]'(by omega)) (W[j + 1]'(by omega)) := by
            rwa [hX_eq_q]
          obtain ⟨_, hX_wj1⟩ := hW_pairLt j (j + 1 + t) (by omega) ht X hX1 hXr
          have ht0 : t = 0 := by
            by_contra ht_ne
            have hjC : j + 1 < C_2d.length := by omega
            have htC : j + 1 + t + 1 < C_2d.length := by omega
            have hXY1 : projXY X ∈ segment ℝ (C_2d[j]'(by omega)) (C_2d[j + 1]'hjC) := by
              have h := hProjXY_mem_seg hX1
              rwa [hW_get j _ (by omega), hW_get (j + 1) _ hjC, hLift_xy, hLift_xy] at h
            have hXY2 : projXY X ∈
                segment ℝ (C_2d[j + 1 + t]'(by omega)) (C_2d[j + 1 + t + 1]'htC) := by
              have h := hProjXY_mem_seg hXr
              rwa [hW_get (j + 1 + t) _ (by omega), hW_get (j + 1 + t + 1) _ htC,
                hLift_xy, hLift_xy] at h
            exact Set.disjoint_left.mp (hC2D_disj j (j + 1 + t) hjC htC (by omega)) hXY1 hXY2
          subst ht0
          have hX_eq_wj1 : X = w_j1 :=
            hX_wj1.trans (hGetEq W (j + 1 + 0) (j + 1) _ (by omega) (Nat.add_zero _))
          rw [hX_eq_wj1]
          exact right_mem_segment ℝ _ _
      · intro X hXseg
        refine ⟨?_, segment_subset_convexHull (by simp) (by simp) hXseg⟩
        rw [plEdgeUnion, Set.mem_iUnion]
        refine ⟨⟨2, by omega⟩, ?_⟩
        have hmod : (2 + 1) % (V_part (j + 1)).length = 3 := Nat.mod_eq_of_lt (by omega)
        have hv2 : (V_part (j + 1))[2]'(by omega) = P_apex := by
          have hlt : 2 < ([A_col, w_0] ++ [P_apex, w_j1] ++ tail_next).length := by
            rw [← hNext_eq]; omega
          calc (V_part (j + 1))[2]'(by omega)
              = ([A_col, w_0] ++ [P_apex, w_j1] ++ tail_next)[2]'hlt := by simp only [hNext_eq]
            _ = P_apex := rfl
        have hv3 :
            (V_part (j + 1))[(2 + 1) % (V_part (j + 1)).length]'(Nat.mod_lt _ (by omega)) =
              w_j1 := by
          have hlt : 3 < ([A_col, w_0] ++ [P_apex, w_j1] ++ tail_next).length := by
            rw [← hNext_eq]; omega
          calc (V_part (j + 1))[(2 + 1) % (V_part (j + 1)).length]'(Nat.mod_lt _ (by omega))
              = (V_part (j + 1))[3]'(by omega) := hGetEq (V_part (j + 1)) _ 3 _ (by omega) hmod
            _ = ([A_col, w_0] ++ [P_apex, w_j1] ++ tail_next)[3]'hlt := by simp only [hNext_eq]
            _ = w_j1 := rfl
        rwa [hv2, hv3]
    have hExpand : ElementaryTriangleExpand (V_part (j + 1)) (V_part j) :=
      ⟨[A_col, w_0], P_apex, w_j, w_j1, tail_next, hNext_eq, hCurr_eq, hNotCol, hHullEq⟩
    exact ⟨hSimp_part j hj1 (by omega), hSimp_part (j + 1) (by omega) hjL,
      Or.inr (Or.inr (Or.inr hExpand))⟩

  have hEqv_chain : ∀ (k : ℕ), k ≤ mid_xy.length →
      Relation.EqvGen PLDeltaStep V_chain (V_part (k + 1)) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact hSeedStep
    | succ k ih =>
      intro hk1
      have hPrev : Relation.EqvGen PLDeltaStep V_chain (V_part (k + 1)) := ih (by omega)
      have hStep : PLDeltaStep (V_part (k + 1)) (V_part (k + 2)) :=
        hContractStep (k + 1) (by omega) (by dsimp [L]; omega)
      exact Relation.EqvGen.trans _ _ _ hPrev (Relation.EqvGen.rel _ _ hStep)

  have hW_drop_L : W.drop L = [w_L] := by
    have hW_cons : W = w_0 :: (mid_xy.map (liftPt2D z_hi) ++ [w_L]) := by
      simp [W, C_2d, w_0, w_L]
    have hL_succ : L = (mid_xy.map (liftPt2D z_hi)).length + 1 := by
      simp [L]
    rw [hW_cons, hL_succ, List.drop_succ_cons, List.drop_left]

  have hVpartL_eq_cone : V_part L = V_cone := by
    simp [V_part, V_of, U_part, V_cone, hW_drop_L, w_0, P_apex, w_L, List.append_assoc]

  have hSimp_cone : IsSimplePoly V_cone := by
    rw [← hVpartL_eq_cone]
    exact hSimp_part L hL_ge1 (le_refl L)

  have hEqv_cone : Relation.EqvGen PLDeltaStep V_chain V_cone := by
    rw [← hVpartL_eq_cone]
    exact hEqv_chain mid_xy.length (le_refl _)

  exact ⟨hSimp_chain, hSimp_cone, hEqv_cone⟩


theorem z3_delta_chain_and_curtain_engine : Z3DeltaAndCurtainEngineSpec :=
by
  have hGetEq : ∀ (L : List R3) (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    rintro L a _ ha hb rfl
    rfl
  have hCycInv : ∀ (V : List R3), IsSimplePoly V → ∀ r : ℕ, r ≤ V.length →
      IsSimplePoly (V.drop r ++ V.take r) ∧
      Relation.EqvGen PLDeltaStep V (V.drop r ++ V.take r) ∧
      (r < V.length → ∀ m : ℕ,
        ∀ hm : m < (V.drop r ++ V.take r).length,
        ∀ hmod : (r + m) % V.length < V.length,
        (V.drop r ++ V.take r)[m]'hm = V[(r + m) % V.length]'hmod) := by
    intro V hV r hr
    obtain ⟨_, hIdx, hSimpRot, _, hEqvRot⟩ :=
      (pl_cyclic_and_reverse_delta_equiv V hV).2 r hr
    refine ⟨hSimpRot, hEqvRot, ?_⟩
    intro _ m hm hmod
    exact (hIdx ⟨m, hm⟩).trans (hGetEq V _ _ _ hmod rfl)
  have hBallClearAll := simple_poly_ball_clearance_and_gp_point.1
  have hAvoidTriples := simple_poly_ball_clearance_and_gp_point.2

  
  have hLocalPerturb : ∀ (U : List R3), IsSimplePoly U →
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ (U' : List R3), U'.length = U.length →
        (∀ i : ℕ, ∀ hi' : i < U'.length, ∀ hi : i < U.length,
          ‖U'[i]'hi' - U[i]'hi‖ < ρ) →
        Relation.EqvGen PLDeltaStep U U' := by
    intro U hU
    set m_len := U.length
    have hm3 : 3 ≤ m_len := hU.1
    have hm_pos : 0 < m_len := by omega
    have hMod2m : ∀ x : ℕ, x < 2 * m_len → x % m_len = if x < m_len then x else x - m_len := by
      intro x hx
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have hsub : x - m_len < m_len := by omega
        conv_lhs => rw [show x = (x - m_len) + m_len by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
    obtain ⟨ρ, δ_clear, hρ_pos, h2ρ_lt, hBallClear⟩ := hBallClearAll U hU
    refine ⟨ρ, hρ_pos, ?_⟩
    intro U' hLen hDist
    let W : ℕ → List R3 := fun k => U'.take k ++ U.drop k
    have hW_len : ∀ k : ℕ, k ≤ m_len → (W k).length = m_len := by
      intro k hk
      simp [W, List.length_append, List.length_take, List.length_drop, hLen]
      omega
    have hW_get_lt : ∀ k i : ℕ, k ≤ m_len → i < k →
        ∀ hiW : i < (W k).length, ∀ hi' : i < U'.length,
        (W k)[i]'hiW = U'[i]'hi' := by
      intro k i hk hik hiW hi'
      have htake_len : (U'.take k).length = k := by
        simp [List.length_take, hLen]
        omega
      have hi_take : i < (U'.take k).length := by omega
      dsimp only [W]
      rw [List.getElem_append_left hi_take, List.getElem_take]
    have hW_get_ge : ∀ k i : ℕ, k ≤ m_len → k ≤ i →
        ∀ hiW : i < (W k).length, ∀ hi : i < U.length,
        (W k)[i]'hiW = U[i]'hi := by
      intro k i hk hki hiW hi
      have htake_len : (U'.take k).length = k := by
        simp [List.length_take, hLen]
        omega
      have hge_take : (U'.take k).length ≤ i := by omega
      dsimp only [W]
      rw [List.getElem_append_right hge_take, List.getElem_drop]
      apply hGetEq
      omega
    have hW_props : ∀ k : ℕ, k ≤ m_len →
        IsSimplePoly (W k) ∧
        (∀ i j : ℕ, ∀ hi : i < (W k).length, ∀ hj : j < (W k).length,
          ∀ hi1 : (i + 1) % (W k).length < (W k).length,
          ∀ hj1 : (j + 1) % (W k).length < (W k).length,
          i ≠ j → (i + 1) % (W k).length ≠ j → (j + 1) % (W k).length ≠ i →
          ∀ x ∈ segment ℝ ((W k)[i]'hi) ((W k)[(i + 1) % (W k).length]'hi1),
          ∀ y ∈ segment ℝ ((W k)[j]'hj) ((W k)[(j + 1) % (W k).length]'hj1),
            δ_clear ≤ ‖x - y‖) := by
      intro k hk
      apply hBallClear (W k) (hW_len k hk)
      intro i hiW hiU
      by_cases hik : i < k
      · have hi' : i < U'.length := by omega
        rw [hW_get_lt k i hk hik hiW hi']
        exact hDist i hi' hiU
      · rw [hW_get_ge k i hk (by omega) hiW hiU, sub_self, norm_zero]
        exact hρ_pos
    have hStepChain : ∀ k : ℕ, k ≤ m_len → Relation.EqvGen PLDeltaStep U (W k) := by
      intro k
      induction k with
      | zero =>
        intro _
        have hW0 : W 0 = U := by simp [W]
        rw [hW0]
        exact Relation.EqvGen.refl U
      | succ k ih =>
        intro hk1
        have hk : k ≤ m_len := by omega
        have hk_lt : k < m_len := by omega
        have hEqv_prev : Relation.EqvGen PLDeltaStep U (W k) := ih hk
        let r : ℕ := if k = 0 then m_len - 1 else k - 1
        have hr_lt : r < m_len := by
          dsimp only [r]
          split_ifs <;> omega
        have hr1_mod : (r + 1) % m_len = k := by
          rw [hMod2m (r + 1) (by omega)]
          dsimp only [r]
          split_ifs <;> omega
        have hShiftInj : ∀ a b : ℕ, a < m_len → b < m_len →
            (r + a) % m_len = (r + b) % m_len → a = b := by
          intro a b ha hb heq
          rw [hMod2m (r + a) (by omega), hMod2m (r + b) (by omega)] at heq
          split_ifs at heq <;> omega
        have hShiftSucc : ∀ i : ℕ, i < m_len →
            ((r + i) % m_len + 1) % m_len = (r + (i + 1) % m_len) % m_len := by
          intro i hi
          have hri : (r + i) % m_len < m_len := Nat.mod_lt _ hm_pos
          have hi1 : (i + 1) % m_len < m_len := Nat.mod_lt _ hm_pos
          rw [hMod2m ((r + i) % m_len + 1) (by omega),
            hMod2m (r + (i + 1) % m_len) (by omega),
            hMod2m (r + i) (by omega), hMod2m (i + 1) (by omega)]
          split_ifs <;> omega
        have hWk_len : (W k).length = m_len := hW_len k hk
        have hWk1_len : (W (k + 1)).length = m_len := hW_len (k + 1) hk1
        have hWk_simple : IsSimplePoly (W k) := (hW_props k hk).1
        have hWk1_simple : IsSimplePoly (W (k + 1)) := (hW_props (k + 1) hk1).1
        let Z₁ : List R3 := (W k).drop r ++ (W k).take r
        let Z₂ : List R3 := (W (k + 1)).drop r ++ (W (k + 1)).take r
        obtain ⟨hZ₁_simple, hEqv_Wk_Z₁, hZ₁_idx_imp⟩ :=
          hCycInv (W k) hWk_simple r (by omega)
        obtain ⟨hZ₂_simple, hEqv_Wk1_Z₂, hZ₂_idx_imp⟩ :=
          hCycInv (W (k + 1)) hWk1_simple r (by omega)
        have hZ₁_idx := hZ₁_idx_imp (by omega)
        have hZ₂_idx := hZ₂_idx_imp (by omega)
        have hZ₁_len : Z₁.length = m_len := by
          simp [Z₁, List.length_append, List.length_drop, List.length_take, hWk_len]
          omega
        have hZ₂_len : Z₂.length = m_len := by
          simp [Z₂, List.length_append, List.length_drop, List.length_take, hWk1_len]
          omega
        have hRotClear : ∀ (M : List R3), M.length = m_len → IsSimplePoly M →
            (∀ i j : ℕ, ∀ hi : i < M.length, ∀ hj : j < M.length,
              ∀ hi1 : (i + 1) % M.length < M.length,
              ∀ hj1 : (j + 1) % M.length < M.length,
              i ≠ j → (i + 1) % M.length ≠ j → (j + 1) % M.length ≠ i →
              ∀ x ∈ segment ℝ (M[i]'hi) (M[(i + 1) % M.length]'hi1),
              ∀ y ∈ segment ℝ (M[j]'hj) (M[(j + 1) % M.length]'hj1),
                δ_clear ≤ ‖x - y‖) →
            let Z := M.drop r ++ M.take r
            ∀ i j : ℕ, ∀ hi : i < Z.length, ∀ hj : j < Z.length,
              ∀ hi1 : (i + 1) % Z.length < Z.length,
              ∀ hj1 : (j + 1) % Z.length < Z.length,
              i ≠ j → (i + 1) % Z.length ≠ j → (j + 1) % Z.length ≠ i →
              ∀ x ∈ segment ℝ (Z[i]'hi) (Z[(i + 1) % Z.length]'hi1),
              ∀ y ∈ segment ℝ (Z[j]'hj) (Z[(j + 1) % Z.length]'hj1),
                δ_clear ≤ ‖x - y‖ := by
          intro M hM_len hM_simple hM_clear
          dsimp only
          set Z := M.drop r ++ M.take r
          have hZ_len : Z.length = m_len := by
            simp [Z, List.length_append, List.length_drop, List.length_take, hM_len]
            omega
          have hZ_get := (hCycInv M hM_simple r (by omega)).2.2 (by omega)
          intro i j hi hj hi1 hj1 hij hi1j hj1i x hx y hy
          have hi_m : i < m_len := by omega
          have hj_m : j < m_len := by omega
          have hi1_mod_eq : (i + 1) % Z.length = (i + 1) % m_len := by rw [hZ_len]
          have hj1_mod_eq : (j + 1) % Z.length = (j + 1) % m_len := by rw [hZ_len]
          let i' : ℕ := (r + i) % m_len
          let j' : ℕ := (r + j) % m_len
          have hi'_M : i' < M.length := by
            rw [hM_len]
            exact Nat.mod_lt _ hm_pos
          have hj'_M : j' < M.length := by
            rw [hM_len]
            exact Nat.mod_lt _ hm_pos
          have hi'1_M : (i' + 1) % M.length < M.length := by
            rw [hM_len]
            exact Nat.mod_lt _ hm_pos
          have hj'1_M : (j' + 1) % M.length < M.length := by
            rw [hM_len]
            exact Nat.mod_lt _ hm_pos
          have hZi : Z[i]'hi = M[i']'hi'_M := by
            have hmod_M : (r + i) % M.length < M.length := by
              rw [hM_len]
              exact Nat.mod_lt _ hm_pos
            rw [hZ_get i hi hmod_M]
            apply hGetEq
            rw [hM_len]
          have hZj : Z[j]'hj = M[j']'hj'_M := by
            have hmod_M : (r + j) % M.length < M.length := by
              rw [hM_len]
              exact Nat.mod_lt _ hm_pos
            rw [hZ_get j hj hmod_M]
            apply hGetEq
            rw [hM_len]
          have hZi1 : Z[(i + 1) % Z.length]'hi1 = M[(i' + 1) % M.length]'hi'1_M := by
            have hmod_M : (r + (i + 1) % Z.length) % M.length < M.length := by
              rw [hM_len]
              exact Nat.mod_lt _ hm_pos
            rw [hZ_get ((i + 1) % Z.length) hi1 hmod_M]
            apply hGetEq
            rw [hi1_mod_eq, hM_len]
            exact (hShiftSucc i hi_m).symm
          have hZj1 : Z[(j + 1) % Z.length]'hj1 = M[(j' + 1) % M.length]'hj'1_M := by
            have hmod_M : (r + (j + 1) % Z.length) % M.length < M.length := by
              rw [hM_len]
              exact Nat.mod_lt _ hm_pos
            rw [hZ_get ((j + 1) % Z.length) hj1 hmod_M]
            apply hGetEq
            rw [hj1_mod_eq, hM_len]
            exact (hShiftSucc j hj_m).symm
          rw [hZi, hZi1] at hx
          rw [hZj, hZj1] at hy
          have hi'j' : i' ≠ j' := fun heq => hij (hShiftInj i j hi_m hj_m heq)
          have hi'1j' : (i' + 1) % M.length ≠ j' := by
            rw [hM_len]
            dsimp only [i', j']
            rw [hShiftSucc i hi_m]
            intro heq
            apply hi1j
            rw [hi1_mod_eq]
            exact hShiftInj ((i + 1) % m_len) j (Nat.mod_lt _ hm_pos) hj_m heq
          have hj'1i' : (j' + 1) % M.length ≠ i' := by
            rw [hM_len]
            dsimp only [i', j']
            rw [hShiftSucc j hj_m]
            intro heq
            apply hj1i
            rw [hj1_mod_eq]
            exact hShiftInj ((j + 1) % m_len) i (Nat.mod_lt _ hm_pos) hi_m heq
          exact hM_clear i' j' hi'_M hj'_M hi'1_M hj'1_M hi'j' hi'1j' hj'1i' x hx y hy
        have hZ₁_clear := hRotClear (W k) hWk_len hWk_simple (hW_props k hk).2
        have hZ₂_clear := hRotClear (W (k + 1)) hWk1_len hWk1_simple (hW_props (k + 1) hk1).2
        obtain ⟨u₀, b, u₂, rest, hZ₁_eq⟩ : ∃ u₀ b u₂ rest, Z₁ = u₀ :: b :: u₂ :: rest := by
          rcases h : Z₁ with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, xs⟩⟩⟩
          · exfalso; rw [h] at hZ₁_len; simp at hZ₁_len; omega
          · exfalso; rw [h] at hZ₁_len; simp at hZ₁_len; omega
          · exfalso; rw [h] at hZ₁_len; simp at hZ₁_len; omega
          · exact ⟨x0, x1, x2, xs, rfl⟩
        let b'' : R3 := Z₂[1]'(by omega)
        have hWW_agree : ∀ idx : ℕ, idx < m_len → idx ≠ k →
            ∀ h1 : idx < (W k).length, ∀ h2 : idx < (W (k + 1)).length,
            (W k)[idx]'h1 = (W (k + 1))[idx]'h2 := by
          intro idx hidx hne h1 h2
          by_cases hlt : idx < k
          · have hi' : idx < U'.length := by omega
            rw [hW_get_lt k idx hk hlt h1 hi',
              hW_get_lt (k + 1) idx hk1 (by omega) h2 hi']
          · have hiU : idx < U.length := hidx
            rw [hW_get_ge k idx hk (by omega) h1 hiU,
              hW_get_ge (k + 1) idx hk1 (by omega) h2 hiU]
        have hZ_agree_ne1 : ∀ m : ℕ, m ≠ 1 →
            ∀ hm1 : m < Z₁.length, ∀ hm2 : m < Z₂.length,
            Z₁[m]'hm1 = Z₂[m]'hm2 := by
          intro m hm_ne hm1 hm2
          have hm_n : m < m_len := by omega
          have hmod1 : (r + m) % (W k).length < (W k).length := by
            rw [hWk_len]
            exact Nat.mod_lt _ hm_pos
          have hmod2 : (r + m) % (W (k + 1)).length < (W (k + 1)).length := by
            rw [hWk1_len]
            exact Nat.mod_lt _ hm_pos
          rw [hZ₁_idx m hm1 hmod1, hZ₂_idx m hm2 hmod2]
          have hidx_lt : (r + m) % m_len < m_len := Nat.mod_lt _ hm_pos
          have hidx_ne_k : (r + m) % m_len ≠ k := by
            rw [← hr1_mod]
            intro heq
            exact hm_ne (hShiftInj m 1 hm_n (by omega) heq)
          have h1' : (r + m) % m_len < (W k).length := by omega
          have h2' : (r + m) % m_len < (W (k + 1)).length := by omega
          calc (W k)[(r + m) % (W k).length]'hmod1
              = (W k)[(r + m) % m_len]'h1' := by apply hGetEq; rw [hWk_len]
            _ = (W (k + 1))[(r + m) % m_len]'h2' := hWW_agree ((r + m) % m_len) hidx_lt hidx_ne_k h1' h2'
            _ = (W (k + 1))[(r + m) % (W (k + 1)).length]'hmod2 := by apply hGetEq; rw [hWk1_len]
        have hZ₂_eq : Z₂ = u₀ :: b'' :: u₂ :: rest := by
          have hLen_eq : Z₂.length = (u₀ :: b'' :: u₂ :: rest).length := by
            have h1_len : (u₀ :: b :: u₂ :: rest).length = m_len := hZ₁_eq ▸ hZ₁_len
            simp only [List.length_cons] at h1_len ⊢
            omega
          apply List.ext_getElem hLen_eq
          intro m hmZ₂ hmRhs
          rcases m with _ | _ | m2
          · have hmZ₁ : 0 < Z₁.length := by omega
            have hZ₁_0 : Z₁[0]'hmZ₁ = u₀ := by simp [hZ₁_eq]
            calc Z₂[0]'hmZ₂ = Z₁[0]'hmZ₁ := (hZ_agree_ne1 0 (by omega) hmZ₁ hmZ₂).symm
              _ = u₀ := hZ₁_0
          · rfl
          · have hmZ₁ : m2 + 2 < Z₁.length := by omega
            have hZ₁_m : Z₁[m2 + 2]'hmZ₁ = (u₀ :: b'' :: u₂ :: rest)[m2 + 2]'hmRhs := by
              simp [hZ₁_eq]
            calc Z₂[m2 + 2]'hmZ₂
                = Z₁[m2 + 2]'hmZ₁ := (hZ_agree_ne1 (m2 + 2) (by omega) hmZ₁ hmZ₂).symm
              _ = (u₀ :: b'' :: u₂ :: rest)[m2 + 2]'hmRhs := hZ₁_m
        have hb_eq : b = U[k]'hk_lt := by
          have hm1 : 1 < Z₁.length := by omega
          have hZ₁_1 : Z₁[1]'hm1 = b := by simp [hZ₁_eq]
          have hmod1 : (r + 1) % (W k).length < (W k).length := by
            rw [hWk_len]
            exact Nat.mod_lt _ hm_pos
          have hk_Wk : k < (W k).length := by omega
          calc b = Z₁[1]'hm1 := hZ₁_1.symm
            _ = (W k)[(r + 1) % (W k).length]'hmod1 := hZ₁_idx 1 hm1 hmod1
            _ = (W k)[k]'hk_Wk := by apply hGetEq; rw [hWk_len, hr1_mod]
            _ = U[k]'hk_lt := hW_get_ge k k hk (le_refl k) hk_Wk hk_lt
        have hb''_eq : b'' = U'[k]'(by omega) := by
          have hm2 : 1 < Z₂.length := by omega
          have hmod2 : (r + 1) % (W (k + 1)).length < (W (k + 1)).length := by
            rw [hWk1_len]
            exact Nat.mod_lt _ hm_pos
          have hk_Wk1 : k < (W (k + 1)).length := by omega
          calc b'' = Z₂[1]'hm2 := rfl
            _ = (W (k + 1))[(r + 1) % (W (k + 1)).length]'hmod2 := hZ₂_idx 1 hm2 hmod2
            _ = (W (k + 1))[k]'hk_Wk1 := by apply hGetEq; rw [hWk1_len, hr1_mod]
            _ = U'[k]'(by omega) := hW_get_lt (k + 1) k hk1 (by omega) hk_Wk1 (by omega)
        have hb''_dist : ‖b'' - b‖ < ρ := by
          rw [hb''_eq, hb_eq]
          exact hDist k (by omega) hk_lt
        let W₁ : List R3 := u₀ :: b :: u₂ :: rest
        let W₂ : List R3 := u₀ :: b'' :: u₂ :: rest
        have hW₁_n1 : W₁.length - 1 < W₁.length := by simp [W₁]
        have hW₁_3 : 3 % W₁.length < W₁.length := Nat.mod_lt _ (by simp [W₁])
        have hW₂_n1 : W₂.length - 1 < W₂.length := by simp [W₂]
        have hW₂_3 : 3 % W₂.length < W₂.length := Nat.mod_lt _ (by simp [W₂])
        let triples : List (R3 × R3 × R3) :=
          [(u₀, b, u₂),
           (W₁[W₁.length - 1]'hW₁_n1, u₀, b),
           (b, u₂, W₁[3 % W₁.length]'hW₁_3),
           (u₀, b'', u₂),
           (W₂[W₂.length - 1]'hW₂_n1, u₀, b''),
           (b'', u₂, W₂[3 % W₂.length]'hW₂_3)]
        obtain ⟨b_gp, hb_gp_ball, hb_gp_avoid⟩ := hAvoidTriples b ρ hρ_pos triples
        have hb_gp_b : ‖b_gp - b‖ < ρ := by
          simpa only [Metric.mem_ball, dist_eq_norm] using hb_gp_ball
        have hb_gp_b_clear : ‖b_gp - b‖ < δ_clear := by linarith
        have hb_gp_b''_clear : ‖b_gp - b''‖ < δ_clear := by
          have hsub : b_gp - b'' = (b_gp - b) - (b'' - b) := by abel
          have htri : ‖b_gp - b''‖ ≤ ‖b_gp - b‖ + ‖b'' - b‖ := by
            rw [hsub]
            exact norm_sub_le _ _
          linarith
        have hApplyHeadMove : ∀ (b_cur : R3),
            let W_cur := u₀ :: b_cur :: u₂ :: rest
            W_cur.length = m_len →
            IsSimplePoly W_cur →
            (∀ i j : ℕ, ∀ hi : i < W_cur.length, ∀ hj : j < W_cur.length,
              ∀ hi1 : (i + 1) % W_cur.length < W_cur.length,
              ∀ hj1 : (j + 1) % W_cur.length < W_cur.length,
              i ≠ j → (i + 1) % W_cur.length ≠ j → (j + 1) % W_cur.length ≠ i →
              ∀ x ∈ segment ℝ (W_cur[i]'hi) (W_cur[(i + 1) % W_cur.length]'hi1),
              ∀ y ∈ segment ℝ (W_cur[j]'hj) (W_cur[(j + 1) % W_cur.length]'hj1),
                δ_clear ≤ ‖x - y‖) →
            ‖b_gp - b_cur‖ < δ_clear →
            b_gp ∉ affineSpan ℝ ({u₀, b_cur, u₂} : Set R3) →
            (∀ hn1 : W_cur.length - 1 < W_cur.length,
              b_gp ∉ affineSpan ℝ ({W_cur[W_cur.length - 1]'hn1, u₀, b_cur} : Set R3)) →
            (∀ h3 : 3 % W_cur.length < W_cur.length,
              b_gp ∉ affineSpan ℝ ({b_cur, u₂, W_cur[3 % W_cur.length]'h3} : Set R3)) →
            Relation.EqvGen PLDeltaStep (u₀ :: b_cur :: u₂ :: rest) (u₀ :: b_gp :: u₂ :: rest) := by
          intro b_cur
          dsimp only
          intro hWcur_len hWcur_simple hWcur_clear hbcur_dist hAv1 hAv2 hAv3
          refine (head_gp_vertex_move_delta_step u₀ b_cur b_gp u₂ rest hWcur_simple
            hAv1 hAv2 hAv3 ?_ ?_).2
          · intro j hj2 hj1 hj x hx y hy
            let W_cur := u₀ :: b_cur :: u₂ :: rest
            have hi0 : 0 < W_cur.length := by simp [W_cur]
            have hi01 : (0 + 1) % W_cur.length < W_cur.length :=
              Nat.mod_lt _ (by simp [W_cur])
            have hj1_mod : (j + 1) % W_cur.length < W_cur.length :=
              Nat.mod_lt _ (by simp [W_cur])
            have h0_eq : W_cur[0]'hi0 = u₀ := rfl
            have h01_eq : W_cur[(0 + 1) % W_cur.length]'hi01 = b_cur := by
              have hmod1 : (0 + 1) % W_cur.length = 1 :=
                Nat.mod_eq_of_lt (by simp [W_cur])
              calc W_cur[(0 + 1) % W_cur.length]'hi01
                  = W_cur[1]'(by simp [W_cur]) := hGetEq W_cur _ _ hi01 _ hmod1
                _ = b_cur := rfl
            have hj1_eq : W_cur[j + 1]'hj1 = W_cur[(j + 1) % W_cur.length]'hj1_mod :=
              hGetEq W_cur _ _ hj1 hj1_mod (Nat.mod_eq_of_lt hj1).symm
            rw [← h0_eq, ← h01_eq] at hx
            rw [hj1_eq] at hy
            have h0j : (0 : ℕ) ≠ j := by omega
            have h01j : (0 + 1) % W_cur.length ≠ j := by
              rw [Nat.mod_eq_of_lt (by simp [W_cur])]
              omega
            have hj10 : (j + 1) % W_cur.length ≠ 0 := by
              rw [Nat.mod_eq_of_lt hj1]
              omega
            have hge := hWcur_clear 0 j hi0 hj hi01 hj1_mod h0j h01j hj10 x hx y hy
            linarith
          · intro j hj3 hj hj1 x hx y hy
            let W_cur := u₀ :: b_cur :: u₂ :: rest
            have hi1 : 1 < W_cur.length := by simp [W_cur]
            have hi12 : (1 + 1) % W_cur.length < W_cur.length :=
              Nat.mod_lt _ (by simp [W_cur])
            have h1_eq : W_cur[1]'hi1 = b_cur := rfl
            have h12_eq : W_cur[(1 + 1) % W_cur.length]'hi12 = u₂ := by
              have hmod2 : (1 + 1) % W_cur.length = 2 :=
                Nat.mod_eq_of_lt (by simp [W_cur])
              calc W_cur[(1 + 1) % W_cur.length]'hi12
                  = W_cur[2]'(by simp [W_cur]) := hGetEq W_cur _ _ hi12 _ hmod2
                _ = u₂ := rfl
            rw [← h1_eq, ← h12_eq] at hx
            have h1j : (1 : ℕ) ≠ j := by omega
            have h12j : (1 + 1) % W_cur.length ≠ j := by
              rw [Nat.mod_eq_of_lt (by simp [W_cur])]
              omega
            have hj11 : (j + 1) % W_cur.length ≠ 1 := by
              rw [hWcur_len, hMod2m (j + 1) (by omega)]
              split_ifs <;> omega
            have hge := hWcur_clear 1 j hi1 hj hi12 hj1 h1j h12j hj11 x hx y hy
            linarith
        have hMove1 : Relation.EqvGen PLDeltaStep Z₁ (u₀ :: b_gp :: u₂ :: rest) := by
          rw [hZ₁_eq]
          apply hApplyHeadMove b (hZ₁_eq ▸ hZ₁_len) (hZ₁_eq ▸ hZ₁_simple)
            (hZ₁_eq ▸ hZ₁_clear) hb_gp_b_clear
          · exact hb_gp_avoid (u₀, b, u₂) (by simp [triples])
          · intro _
            exact hb_gp_avoid (W₁[W₁.length - 1]'hW₁_n1, u₀, b) (by simp [triples])
          · intro _
            exact hb_gp_avoid (b, u₂, W₁[3 % W₁.length]'hW₁_3) (by simp [triples])
        have hMove2 : Relation.EqvGen PLDeltaStep Z₂ (u₀ :: b_gp :: u₂ :: rest) := by
          rw [hZ₂_eq]
          apply hApplyHeadMove b'' (hZ₂_eq ▸ hZ₂_len) (hZ₂_eq ▸ hZ₂_simple)
            (hZ₂_eq ▸ hZ₂_clear) hb_gp_b''_clear
          · exact hb_gp_avoid (u₀, b'', u₂) (by simp [triples])
          · intro _
            exact hb_gp_avoid (W₂[W₂.length - 1]'hW₂_n1, u₀, b'') (by simp [triples])
          · intro _
            exact hb_gp_avoid (b'', u₂, W₂[3 % W₂.length]'hW₂_3) (by simp [triples])
        have hStep_k : Relation.EqvGen PLDeltaStep (W k) (W (k + 1)) :=
          Relation.EqvGen.trans _ _ _ hEqv_Wk_Z₁
            (Relation.EqvGen.trans _ _ _ hMove1
              (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hMove2)
                (Relation.EqvGen.symm _ _ hEqv_Wk1_Z₂)))
        exact Relation.EqvGen.trans _ _ _ hEqv_prev hStep_k
    have hWn : W m_len = U' := by
      dsimp only [W, m_len]
      rw [← hLen, List.take_length, hLen, List.drop_length, List.append_nil]
    rw [← hWn]
    exact hStepChain m_len (le_refl m_len)

  
  have hContPath : ∀ (n : ℕ) (γ : ℝ → List R3),
      4 ≤ n →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (γ t).length = n) →
      (∀ i : Fin n,
        ContinuousOn (fun t : ℝ => (γ t).getD i.val 0) (Set.Icc (0 : ℝ) 1)) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, IsSimplePoly (γ t)) →
      Relation.EqvGen PLDeltaStep (γ 0) (γ 1) := by
    intro n γ _ hLen hCont hSimp
    let τ : ℝ → ℝ := fun t => max 0 (min 1 t)
    have hτ_cont : Continuous τ :=
      continuous_const.max (continuous_const.min continuous_id)
    have hτ_mem : ∀ t : ℝ, τ t ∈ Set.Icc (0 : ℝ) 1 := by
      intro t
      dsimp only [τ]
      exact ⟨le_max_left 0 (min 1 t), max_le (by norm_num) (min_le_left 1 t)⟩
    have hτ_id : ∀ t ∈ Set.Icc (0 : ℝ) 1, τ t = t := by
      rintro t ⟨ht0, ht1⟩
      dsimp only [τ]
      rw [min_eq_right ht1, max_eq_right ht0]
    let V : ℝ → List R3 := fun t => γ (τ t)
    have hV_len : ∀ t : ℝ, (V t).length = n := fun t => hLen (τ t) (hτ_mem t)
    have hV_simp : ∀ t : ℝ, IsSimplePoly (V t) := fun t => hSimp (τ t) (hτ_mem t)
    have hV_cont : ∀ i : Fin n, Continuous (fun t : ℝ => (V t).getD i.val 0) :=
      fun i => (hCont i).comp_continuous hτ_cont hτ_mem
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let ρOf : Set.Icc (0 : ℝ) 1 → ℝ :=
      fun x => Classical.choose (hLocalPerturb (V x.1) (hV_simp x.1))
    have hρ_spec : ∀ x : Set.Icc (0 : ℝ) 1,
        0 < ρOf x ∧ ∀ (U' : List R3), U'.length = (V x.1).length →
          (∀ i : ℕ, ∀ hi' : i < U'.length, ∀ hi : i < (V x.1).length,
            ‖U'[i]'hi' - (V x.1)[i]'hi‖ < ρOf x) →
          Relation.EqvGen PLDeltaStep (V x.1) U' :=
      fun x => Classical.choose_spec (hLocalPerturb (V x.1) (hV_simp x.1))
    let O : Set.Icc (0 : ℝ) 1 → Set ℝ := fun x =>
      ⋂ i : Fin n,
        {t : ℝ | ‖(V t).getD i.val 0 - (V x.1).getD i.val 0‖ < ρOf x}
    have hO_open : ∀ x : Set.Icc (0 : ℝ) 1, IsOpen (O x) := by
      intro x
      apply isOpen_iInter_of_finite
      intro i
      exact isOpen_lt ((hV_cont i).sub continuous_const).norm continuous_const
    have hO_self : ∀ x : Set.Icc (0 : ℝ) 1, x.1 ∈ O x := by
      intro x
      rw [Set.mem_iInter]
      intro i
      change ‖(V x.1).getD i.val 0 - (V x.1).getD i.val 0‖ < ρOf x
      rw [sub_self, norm_zero]
      exact (hρ_spec x).1
    have hO_eqv : ∀ (x : Set.Icc (0 : ℝ) 1) {t : ℝ},
        t ∈ O x → Relation.EqvGen PLDeltaStep (V x.1) (V t) := by
      intro x t ht
      apply (hρ_spec x).2 (V t)
      · rw [hV_len t, hV_len x.1]
      · intro i hi' hi
        have hi_n : i < n := by rw [← hV_len t]; exact hi'
        rw [← List.getD_eq_getElem (V t) (0 : R3) hi',
          ← List.getD_eq_getElem (V x.1) (0 : R3) hi]
        exact Set.mem_iInter.mp ht ⟨i, hi_n⟩
    let U_yes : Set ℝ :=
      ⋃ (x : Set.Icc (0 : ℝ) 1) (_ : Relation.EqvGen PLDeltaStep (V 0) (V x.1)), O x
    let U_no : Set ℝ :=
      ⋃ (x : Set.Icc (0 : ℝ) 1) (_ : ¬ Relation.EqvGen PLDeltaStep (V 0) (V x.1)), O x
    have hU_yes_open : IsOpen U_yes :=
      isOpen_iUnion (fun x => isOpen_iUnion (fun _ => hO_open x))
    have hU_no_open : IsOpen U_no :=
      isOpen_iUnion (fun x => isOpen_iUnion (fun _ => hO_open x))
    have hDisj : Disjoint U_yes U_no := by
      rw [Set.disjoint_left]
      intro t ht_yes ht_no
      rcases Set.mem_iUnion.mp ht_yes with ⟨x₁, hx₁⟩
      rcases Set.mem_iUnion.mp hx₁ with ⟨hEqv₁, htO₁⟩
      rcases Set.mem_iUnion.mp ht_no with ⟨x₂, hx₂⟩
      rcases Set.mem_iUnion.mp hx₂ with ⟨hNotEqv₂, htO₂⟩
      have h1t : Relation.EqvGen PLDeltaStep (V x₁.1) (V t) := hO_eqv x₁ htO₁
      have h2t : Relation.EqvGen PLDeltaStep (V x₂.1) (V t) := hO_eqv x₂ htO₂
      exact hNotEqv₂ (Relation.EqvGen.trans _ _ _ hEqv₁
        (Relation.EqvGen.trans _ _ _ h1t (Relation.EqvGen.symm _ _ h2t)))
    have hCover : Set.Icc (0 : ℝ) 1 ⊆ U_yes ∪ U_no := by
      intro t ht
      by_cases h : Relation.EqvGen PLDeltaStep (V 0) (V t)
      · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨t, ht⟩, Set.mem_iUnion.mpr ⟨h, hO_self ⟨t, ht⟩⟩⟩)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨t, ht⟩, Set.mem_iUnion.mpr ⟨h, hO_self ⟨t, ht⟩⟩⟩)
    have hNonempty : (Set.Icc (0 : ℝ) 1 ∩ U_yes).Nonempty :=
      ⟨0, h0_mem,
        Set.mem_iUnion.mpr ⟨⟨0, h0_mem⟩,
          Set.mem_iUnion.mpr ⟨Relation.EqvGen.refl (V 0), hO_self ⟨0, h0_mem⟩⟩⟩⟩
    have hSub_yes : Set.Icc (0 : ℝ) 1 ⊆ U_yes :=
      IsPreconnected.subset_left_of_subset_union hU_yes_open hU_no_open hDisj hCover hNonempty
        isPreconnected_Icc
    have h1_yes : (1 : ℝ) ∈ U_yes := hSub_yes h1_mem
    rcases Set.mem_iUnion.mp h1_yes with ⟨x₁, hx₁⟩
    rcases Set.mem_iUnion.mp hx₁ with ⟨hEqv₀₁, h1_O⟩
    have hEqv_V0_V1 : Relation.EqvGen PLDeltaStep (V 0) (V 1) :=
      Relation.EqvGen.trans _ _ _ hEqv₀₁ (hO_eqv x₁ h1_O)
    have hV0_eq : V 0 = γ 0 := by dsimp only [V]; rw [hτ_id 0 h0_mem]
    have hV1_eq : V 1 = γ 1 := by dsimp only [V]; rw [hτ_id 1 h1_mem]
    rwa [hV0_eq, hV1_eq] at hEqv_V0_V1

  
  refine ⟨?_, hContPath, ?_⟩
  · 
    have hSteps : ∀ (moves : List Z3DeltaMove) (V₁ V₂ : List (ℤ × ℤ × ℤ)),
        IsSimplePoly (V₁.map z3ToR3) →
        runZ3DeltaSteps V₁ moves = some V₂ →
        IsSimplePoly (V₂.map z3ToR3) ∧
          Relation.EqvGen PLDeltaStep (V₁.map z3ToR3) (V₂.map z3ToR3) := by
      intro moves
      induction moves with
      | nil =>
        intro V₁ V₂ hSimp₁ hRun
        simp only [runZ3DeltaSteps, Option.some.injEq] at hRun
        subst hRun
        exact ⟨hSimp₁, Relation.EqvGen.refl _⟩
      | cons m ms ih =>
        intro V₁ V₂ hSimp₁ hRun
        simp only [runZ3DeltaSteps] at hRun
        cases hStep : stepZ3DeltaMove V₁ m with
        | none =>
          rw [hStep] at hRun
          simp at hRun
        | some V' =>
          rw [hStep] at hRun
          obtain ⟨hSimp', hEqv₁⟩ := z3_single_step_delta_sound V₁ V' m hSimp₁ hStep
          obtain ⟨hSimp₂, hEqv₂⟩ := ih V' V₂ hSimp' hRun
          exact ⟨hSimp₂, Relation.EqvGen.trans _ _ _ hEqv₁ hEqv₂⟩
    intro V₁ V₂ moves hChk hRun
    exact hSteps moves V₁ V₂ (z3_check_simple_and_disjoint_sound V₁ hChk) hRun
  · 
    intro A_col A_col2 C_col2 C_col u_mid V_rest m_xy z_hi
    dsimp only
    set overOld : List R3 := [A_col2] ++ u_mid ++ [C_col2]
    set bgChain : List R3 := [C_col] ++ V_rest ++ [A_col]
    set V_src : List R3 := [A_col] ++ overOld ++ [C_col] ++ V_rest
    set overNew2D : List (ℝ × ℝ) := [projXY A_col2] ++ m_xy ++ [projXY C_col2]
    set V_tgt : List R3 := [A_col] ++ overNew2D.map (liftPt2D z_hi) ++ [C_col] ++ V_rest
    intro hVrest_len hSimp_src hZ_lt hNeA hNeC hChainOld hChainNew
      hDisjCol hInterOldA hInterOldC hColBg hOverZ
    let liftAt : ℝ → R3 → R3 :=
      fun t v => BraidClosure.mkR3 (v 0) (v 1) ((1 - t) * v 2 + t * z_hi)
    let γ_lift : ℝ → List R3 :=
      fun t => [A_col] ++ overOld.map (liftAt t) ++ [C_col] ++ V_rest
    let n_src : ℕ := V_src.length
    have hn4 : 4 ≤ n_src := by
      simp only [n_src, V_src, overOld, List.length_append, List.length_cons, List.length_nil]
      omega
    have hγ_len : ∀ t : ℝ, (γ_lift t).length = n_src := by
      intro t
      simp [γ_lift, n_src, V_src]
      omega
    have hLiftAt_cont : ∀ v : R3, Continuous (fun t : ℝ => liftAt t v) := by
      intro v
      have hEq : (fun t : ℝ => liftAt t v) =
          (fun t : ℝ => v + (t * (z_hi - v 2)) • BraidClosure.mkR3 0 0 1) := by
        funext t
        ext j
        fin_cases j <;> simp [liftAt, BraidClosure.mkR3] <;> ring
      rw [hEq]
      exact continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
    have hγ_cont : ∀ i : Fin n_src,
        ContinuousOn (fun t : ℝ => (γ_lift t).getD i.val 0) (Set.Icc (0 : ℝ) 1) := by
      intro i
      apply Continuous.continuousOn
      have hi_lt : i.val < n_src := i.isLt
      by_cases hi0 : i.val = 0
      · have hEq : (fun t : ℝ => (γ_lift t).getD i.val 0) = fun _ => A_col := by
          funext t
          rw [hi0]
          rfl
        rw [hEq]
        exact continuous_const
      · by_cases hi_over : i.val < 1 + overOld.length
        · have hk_lt : i.val - 1 < overOld.length := by omega
          let v₀ : R3 := overOld[i.val - 1]'hk_lt
          have hEq : (fun t : ℝ => (γ_lift t).getD i.val 0) = fun t => liftAt t v₀ := by
            funext t
            have hi_γ : i.val < (γ_lift t).length := by rw [hγ_len t]; exact hi_lt
            rw [List.getD_eq_getElem (γ_lift t) (0 : R3) hi_γ]
            have hi_left1 : i.val < ([A_col] ++ overOld.map (liftAt t) ++ [C_col]).length := by
              simp only [List.length_append, List.length_map, List.length_singleton]
              omega
            have hi_left2 : i.val < ([A_col] ++ overOld.map (liftAt t)).length := by
              simp only [List.length_append, List.length_map, List.length_singleton]
              omega
            have hge1 : ([A_col] : List R3).length ≤ i.val := by simp; omega
            dsimp only [γ_lift]
            rw [List.getElem_append_left hi_left1, List.getElem_append_left hi_left2,
              List.getElem_append_right hge1]
            simp only [List.length_singleton, List.getElem_map]
            rfl
          rw [hEq]
          exact hLiftAt_cont v₀
        · let tail : List R3 := [C_col] ++ V_rest
          have htail_lt : i.val - (1 + overOld.length) < tail.length := by
            have htot : n_src = 1 + overOld.length + tail.length := by
              simp [n_src, V_src, tail, Nat.add_assoc]
              omega
            omega
          let w₀ : R3 := tail[i.val - (1 + overOld.length)]'htail_lt
          have hEq : (fun t : ℝ => (γ_lift t).getD i.val 0) = fun _ => w₀ := by
            funext t
            have hi_γ : i.val < (γ_lift t).length := by rw [hγ_len t]; exact hi_lt
            rw [List.getD_eq_getElem (γ_lift t) (0 : R3) hi_γ]
            have hγ_assoc : γ_lift t = ([A_col] ++ overOld.map (liftAt t)) ++ tail := by
              simp [γ_lift, tail, List.append_assoc]
            have hge : ([A_col] ++ overOld.map (liftAt t)).length ≤ i.val := by
              simp only [List.length_append, List.length_map, List.length_singleton]
              omega
            have hi_assoc : i.val < (([A_col] ++ overOld.map (liftAt t)) ++ tail).length := by
              rw [← hγ_assoc]
              exact hi_γ
            calc (γ_lift t)[i.val]'hi_γ
                = (([A_col] ++ overOld.map (liftAt t)) ++ tail)[i.val]'hi_assoc := by
                    congr 1
              _ = w₀ := by
                    rw [List.getElem_append_right hge]
                    dsimp only [w₀]
                    apply hGetEq
                    simp only [List.length_append, List.length_map, List.length_singleton]
          rw [hEq]
          exact continuous_const
    have hγ_simp : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSimplePoly (γ_lift t) := by
      intro t ht
      exact over_strand_vertical_lift_simple A_col A_col2 C_col2 C_col u_mid V_rest z_hi t
        ht hVrest_len hSimp_src hZ_lt hNeA hNeC hChainOld
        hDisjCol hInterOldA hInterOldC hColBg hOverZ
    have hEqv_01_raw : Relation.EqvGen PLDeltaStep (γ_lift 0) (γ_lift 1) :=
      hContPath n_src γ_lift hn4 (fun t _ => hγ_len t) hγ_cont hγ_simp
    have hγ0 : γ_lift 0 = V_src := by
      have hId : liftAt 0 = id := by
        funext v
        ext j
        fin_cases j <;> simp [liftAt, BraidClosure.mkR3]
      simp [γ_lift, V_src, hId]
    let V_lifted : List R3 :=
      [A_col] ++ (overOld.map projXY).map (liftPt2D z_hi) ++ [C_col] ++ V_rest
    have hγ1 : γ_lift 1 = V_lifted := by
      have hOne : liftAt 1 = liftPt2D z_hi ∘ projXY := by
        funext v
        ext j
        fin_cases j <;> simp [liftAt, liftPt2D, projXY, BraidClosure.mkR3]
      simp [γ_lift, V_lifted, List.map_map, hOne]
    have hEqv_src_lift : Relation.EqvGen PLDeltaStep V_src V_lifted := by
      rwa [hγ0, hγ1] at hEqv_01_raw
    have hOver_len2 : 2 ≤ overOld.length := by
      simp [overOld]
    have hZA : projZ A_col < z_hi := hZ_lt A_col (by simp [V_src])
    have hZC : projZ C_col < z_hi := hZ_lt C_col (by simp [V_src])
    have hZVrest : ∀ v ∈ V_rest, projZ v < z_hi :=
      fun v hv => hZ_lt v (by simp [V_src, hv])
    have hOld2D_eq : [projXY A_col2] ++ u_mid.map projXY ++ [projXY C_col2] =
        overOld.map projXY := by
      simp [overOld]
    have hChainOld' :
        IsOpenSimpleChain2D ([projXY A_col2] ++ u_mid.map projXY ++ [projXY C_col2]) := by
      rwa [hOld2D_eq]
    obtain ⟨_, _, hEqv_old_cone⟩ :=
      high_altitude_open_chain_apex_cone_delta_equiv
        A_col C_col (projXY A_col2) (projXY C_col2) (u_mid.map projXY) V_rest overOld z_hi
        hVrest_len hOver_len2 hSimp_src hZA hZC hZVrest hNeA hNeC hChainOld' hDisjCol hColBg
    have hEqv_lift_cone :
        Relation.EqvGen PLDeltaStep V_lifted
          ([A_col, liftPt2D z_hi (projXY A_col2), liftPt2D (z_hi + 1) (0, 0),
            liftPt2D z_hi (projXY C_col2), C_col] ++ V_rest) := by
      simpa only [V_lifted, hOld2D_eq] using hEqv_old_cone
    obtain ⟨hSimp_tgt, _, hEqv_tgt_cone⟩ :=
      high_altitude_open_chain_apex_cone_delta_equiv
        A_col C_col (projXY A_col2) (projXY C_col2) m_xy V_rest overOld z_hi
        hVrest_len hOver_len2 hSimp_src hZA hZC hZVrest hNeA hNeC hChainNew hDisjCol hColBg
    exact ⟨hSimp_tgt,
      Relation.EqvGen.trans _ _ _ hEqv_src_lift
        (Relation.EqvGen.trans _ _ _ hEqv_lift_cone
          (Relation.EqvGen.symm _ _ hEqv_tgt_cone))⟩


theorem g12_scale_retract_and_shear_to_w0 (hZ3Step : ∀ (V₁ V₂ : List (ℤ × ℤ × ℤ)) (moves : List Z3DeltaMove),
      checkSimpleZ3 V₁ = true →
      runZ3DeltaSteps V₁ moves = some V₂ →
      IsSimplePoly (V₂.map z3ToR3) ∧
        Relation.EqvGen PLDeltaStep (V₁.map z3ToR3) (V₂.map z3ToR3))
    (hRev : ∀ V : List R3, IsSimplePoly V →
      IsSimplePoly V.reverse ∧ Relation.EqvGen PLDeltaStep V V.reverse)
    (P_g12 : PLKnot)
    (hSimp_g12 : P_g12.IsSimple)
    (hVerts_g12 : P_g12.vertices = g12CleanVerts) :
    IsSimplePoly (w0PicZ3.map z3ToR3) ∧
      Relation.EqvGen PLDeltaStep P_g12.vertices (w0PicZ3.map z3ToR3) :=
by
  let L1024 : R3 →ₗ[ℝ] R3 := (1024 : ℝ) • LinearMap.id
  let A1024 : R3 →ᵃ[ℝ] R3 := L1024.toAffineMap
  have hDet1024 : 0 < LinearMap.det A1024.linear := by
    change 0 < LinearMap.det ((1024 : ℝ) • (LinearMap.id : R3 →ₗ[ℝ] R3))
    rw [LinearMap.det_smul, finrank_euclideanSpace_fin, LinearMap.det_id]
    norm_num
  obtain ⟨Q₀, hQ₀_verts, _, hDelta₀⟩ :=
    pl_gl3_pos_affine_delta_equiv P_g12 hSimp_g12 A1024 hDet1024
  have hScalePt : A1024 ∘ q1024ToR3 = z3ToR3 := by
    funext q
    ext i
    change ((1024 : ℝ) • q1024ToR3 q) i = (z3ToR3 q) i
    rw [PiLp.smul_apply, smul_eq_mul]
    fin_cases i <;> simp [q1024ToR3, z3ToR3, BraidClosure.mkR3] <;> ring
  have hQ₀_eq : Q₀.vertices = g12CleanQ1024.map z3ToR3 := by
    rw [hQ₀_verts, hVerts_g12, g12CleanVerts, List.map_map, hScalePt]
  have hEqvScale : Relation.EqvGen PLDeltaStep P_g12.vertices (g12CleanQ1024.map z3ToR3) := by
    have h := hDelta₀.2.2
    rw [hQ₀_eq] at h
    exact h
  have hSound :
      ∀ (V_init : List (ℤ × ℤ × ℤ)) (chunks : List (List Z3DeltaMove))
        (V_target : List (ℤ × ℤ × ℤ)),
        g12s_certifyChunks V_init chunks V_target = true →
        runZ3DeltaSteps V_init chunks.flatten = some V_target := by
    have hcZ : ∀ x : ℤ, fle_cloneZ x = some x := fun x => by cases x <;> rfl
    have hcL : ∀ L : List (ℤ × ℤ × ℤ), fle_cloneZ3List L = some L := by
      intro L
      induction L with
      | nil => rfl
      | cons p rest ih =>
          rcases p with ⟨x, y, z⟩
          simp only [fle_cloneZ3List, hcZ, ih]
    have hNth : ∀ {α : Type} (L : List α) (i : ℕ), g12s_nthOpt L i = L[i]? := by
      intro α L
      induction L with
      | nil => intro i; rfl
      | cons x xs ih =>
          intro i
          cases i with
          | zero => rfl
          | succ n => exact ih n
    have hltZ : ∀ a b : ℤ, fle_ltZ a b = decide (a < b) := by
      intro a b
      rw [Bool.eq_iff_iff]
      cases a <;> cases b <;>
        simp [fle_ltZ, ← Bool.not_eq_true, Nat.ble_eq, Int.negSucc_eq] <;>
        omega
    have heqZ : ∀ a b : ℤ, fle_eqZ a b = (a == b) := by
      intro a b
      rw [Bool.eq_iff_iff]
      cases a <;> cases b <;> simp [fle_eqZ, Nat.beq_eq]
    have hminZ : ∀ a b : ℤ, fle_minZ a b = min a b := by
      intro a b; simp only [fle_minZ, hltZ]; by_cases h : a < b <;> simp [h] <;> omega
    have hmaxZ : ∀ a b : ℤ, fle_maxZ a b = max a b := by
      intro a b; simp only [fle_maxZ, hltZ]; by_cases h : b < a <;> simp [h] <;> omega
    have heqPt : ∀ p q : ℤ × ℤ × ℤ, g12s_eqPt p q = (p == q) := by
      rintro ⟨p1, p2, p3⟩ ⟨q1, q2, q3⟩
      rw [Bool.eq_iff_iff]; simp [g12s_eqPt, heqZ, and_assoc]
    have heqPt2 : ∀ p q : ℤ × ℤ, g12s_eqPt2 p q = (p == q) := by
      rintro ⟨p1, p2⟩ ⟨q1, q2⟩
      rw [Bool.eq_iff_iff]; simp [g12s_eqPt2, heqZ]
    have hSub : g12s_sub = z3Sub := rfl
    have hDot : g12s_dot = z3Dot := rfl
    have hCross : g12s_cross = z3Cross := rfl
    have hDet2 : g12s_det2 = z3Det2 := rfl
    have hProj : g12s_projDrop = z3ProjDrop := rfl
    have hDom : ∀ N, g12s_domAxis N = z3DomAxis N := by
      intro N
      unfold g12s_domAxis z3DomAxis
      simp only [ge_iff_le, ← Nat.ble_eq, Bool.and_eq_true]
    have hMeets : ∀ P Q A B C,
        g12s_segMeets P Q A B C (z3Cross (z3Sub B A) (z3Sub C A)) =
          z3SegMeetsTriOnlyAtP P Q A B C := by
      intro P Q A B C
      unfold g12s_segMeets z3SegMeetsTriOnlyAtP
      simp only [heqPt, heqPt2, hSub, hDot, hDet2, hProj, hDom, hltZ, heqZ, bne, decide_eq_true_iff]
    have hEdgeAt : ∀ v₀ L n, g12s_edgeAt v₀ L n = (z3CycleEdgesAux v₀ L)[n]? := by
      intro v₀ L
      induction L with
      | nil => intro n; rfl
      | cons x rest ih =>
          cases rest with
          | nil =>
              intro n
              cases n <;> rfl
          | cons y tl =>
              intro n
              cases n with
              | zero => rfl
              | succ k => exact ih k
    have hCycleEdgeAt : ∀ V n, g12s_cycleEdgeAt V n = (z3CycleEdges V)[n]? := by
      intro V n
      cases V with
      | nil => rfl
      | cons v₀ rest => exact hEdgeAt v₀ (v₀ :: rest) n
    have hInsAt : ∀ k b L, g12s_insAt k b L = some (L.take k ++ [b] ++ L.drop k) := by
      intro k
      induction k with
      | zero => intro b L; rfl
      | succ n ih =>
          intro b L
          cases L with
          | nil => rfl
          | cons v rest =>
              simp only [g12s_insAt, ih b rest, List.take_succ_cons, List.drop_succ_cons,
                List.cons_append]
    have hDelAt : ∀ k L, g12s_delAt k L = some (L.take k ++ L.drop (k + 1)) := by
      intro k
      induction k with
      | zero =>
          intro L
          cases L <;> rfl
      | succ n ih =>
          intro L
          cases L with
          | nil => rfl
          | cons v rest =>
              simp only [g12s_delAt, ih rest, List.take_succ_cons, List.drop_succ_cons,
                List.cons_append]
    have hNe1D : ∀ p a b c : ℤ,
        (p < min a (min b c) ∨ max a (max b c) < p) → p ≠ a ∧ p ≠ c := by
      intro p a b c h
      simp only [lt_min_iff, max_lt_iff] at h
      omega
    have hClearCycle : ∀ A B C V,
        g12s_clearCycle A B C (z3Cross (z3Sub B A) (z3Sub C A))
          (min A.1 (min B.1 C.1)) (max A.1 (max B.1 C.1))
          (min A.2.1 (min B.2.1 C.2.1)) (max A.2.1 (max B.2.1 C.2.1))
          (min A.2.2 (min B.2.2 C.2.2)) (max A.2.2 (max B.2.2 C.2.2)) V =
        z3AllEdgesClearOfTri A B C (z3CycleEdges V) := by
      intro A B C V
      set x0 := min A.1 (min B.1 C.1)
      set x1 := max A.1 (max B.1 C.1)
      set y0 := min A.2.1 (min B.2.1 C.2.1)
      set y1 := max A.2.1 (max B.2.1 C.2.1)
      set z0 := min A.2.2 (min B.2.2 C.2.2)
      set z1 := max A.2.2 (max B.2.2 C.2.2)
      have hEdge : ∀ P Q,
          g12s_edgeOk A B C (z3Cross (z3Sub B A) (z3Sub C A)) x0 x1 y0 y1 z0 z1 P Q =
          z3EdgeClearOfTri A B C (P, Q) := by
        intro P Q
        have hBB : g12s_bboxDisj P Q x0 x1 y0 y1 z0 z1 = z3BboxDisjointSegTri P Q A B C := by
          rw [Bool.eq_iff_iff]
          have hRhs :
              (z3BboxDisjointSegTri P Q A B C = true) ↔
                ((P.1 < x0 ∧ Q.1 < x0) ∨ (x1 < P.1 ∧ x1 < Q.1) ∨
                 (P.2.1 < y0 ∧ Q.2.1 < y0) ∨ (y1 < P.2.1 ∧ y1 < Q.2.1) ∨
                 (P.2.2 < z0 ∧ Q.2.2 < z0) ∨ (z1 < P.2.2 ∧ z1 < Q.2.2)) := by
            change decide
                (max P.1 Q.1 < x0 ∨ min P.1 Q.1 > x1 ∨
                 max P.2.1 Q.2.1 < y0 ∨ min P.2.1 Q.2.1 > y1 ∨
                 max P.2.2 Q.2.2 < z0 ∨ min P.2.2 Q.2.2 > z1) = true ↔ _
            simp only [decide_eq_true_eq, gt_iff_lt, max_lt_iff, lt_min_iff]
          rw [hRhs]
          simp only [g12s_bboxDisj, hltZ, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        by_cases hb : g12s_bboxDisj P Q x0 x1 y0 y1 z0 z1 = true
        · have hb' : z3BboxDisjointSegTri P Q A B C = true := hBB.symm.trans hb
          have hNePts : P ≠ A ∧ Q ≠ A ∧ P ≠ C ∧ Q ≠ C := by
            have hbProp :
                (P.1 < x0 ∧ Q.1 < x0) ∨ (x1 < P.1 ∧ x1 < Q.1) ∨
                (P.2.1 < y0 ∧ Q.2.1 < y0) ∨ (y1 < P.2.1 ∧ y1 < Q.2.1) ∨
                (P.2.2 < z0 ∧ Q.2.2 < z0) ∨ (z1 < P.2.2 ∧ z1 < Q.2.2) := by
              simpa only [g12s_bboxDisj, hltZ, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using hb
            rcases hbProp with ⟨hP, hQ⟩ | ⟨hP, hQ⟩ | ⟨hP, hQ⟩ | ⟨hP, hQ⟩ | ⟨hP, hQ⟩ | ⟨hP, hQ⟩
            · have ⟨nPA, nPC⟩ := hNe1D P.1 A.1 B.1 C.1 (Or.inl hP)
              have ⟨nQA, nQC⟩ := hNe1D Q.1 A.1 B.1 C.1 (Or.inl hQ)
              exact ⟨fun e => nPA (congrArg Prod.fst e), fun e => nQA (congrArg Prod.fst e),
                     fun e => nPC (congrArg Prod.fst e), fun e => nQC (congrArg Prod.fst e)⟩
            · have ⟨nPA, nPC⟩ := hNe1D P.1 A.1 B.1 C.1 (Or.inr hP)
              have ⟨nQA, nQC⟩ := hNe1D Q.1 A.1 B.1 C.1 (Or.inr hQ)
              exact ⟨fun e => nPA (congrArg Prod.fst e), fun e => nQA (congrArg Prod.fst e),
                     fun e => nPC (congrArg Prod.fst e), fun e => nQC (congrArg Prod.fst e)⟩
            · have ⟨nPA, nPC⟩ := hNe1D P.2.1 A.2.1 B.2.1 C.2.1 (Or.inl hP)
              have ⟨nQA, nQC⟩ := hNe1D Q.2.1 A.2.1 B.2.1 C.2.1 (Or.inl hQ)
              exact ⟨fun e => nPA (congrArg (fun u => u.2.1) e), fun e => nQA (congrArg (fun u => u.2.1) e),
                     fun e => nPC (congrArg (fun u => u.2.1) e), fun e => nQC (congrArg (fun u => u.2.1) e)⟩
            · have ⟨nPA, nPC⟩ := hNe1D P.2.1 A.2.1 B.2.1 C.2.1 (Or.inr hP)
              have ⟨nQA, nQC⟩ := hNe1D Q.2.1 A.2.1 B.2.1 C.2.1 (Or.inr hQ)
              exact ⟨fun e => nPA (congrArg (fun u => u.2.1) e), fun e => nQA (congrArg (fun u => u.2.1) e),
                     fun e => nPC (congrArg (fun u => u.2.1) e), fun e => nQC (congrArg (fun u => u.2.1) e)⟩
            · have ⟨nPA, nPC⟩ := hNe1D P.2.2 A.2.2 B.2.2 C.2.2 (Or.inl hP)
              have ⟨nQA, nQC⟩ := hNe1D Q.2.2 A.2.2 B.2.2 C.2.2 (Or.inl hQ)
              exact ⟨fun e => nPA (congrArg (fun u => u.2.2) e), fun e => nQA (congrArg (fun u => u.2.2) e),
                     fun e => nPC (congrArg (fun u => u.2.2) e), fun e => nQC (congrArg (fun u => u.2.2) e)⟩
            · have ⟨nPA, nPC⟩ := hNe1D P.2.2 A.2.2 B.2.2 C.2.2 (Or.inr hP)
              have ⟨nQA, nQC⟩ := hNe1D Q.2.2 A.2.2 B.2.2 C.2.2 (Or.inr hQ)
              exact ⟨fun e => nPA (congrArg (fun u => u.2.2) e), fun e => nQA (congrArg (fun u => u.2.2) e),
                     fun e => nPC (congrArg (fun u => u.2.2) e), fun e => nQC (congrArg (fun u => u.2.2) e)⟩
          have hPA : (P == A) = false := beq_eq_false_iff_ne.mpr hNePts.1
          have hQA : (Q == A) = false := beq_eq_false_iff_ne.mpr hNePts.2.1
          have hPC : (P == C) = false := beq_eq_false_iff_ne.mpr hNePts.2.2.1
          have hQC : (Q == C) = false := beq_eq_false_iff_ne.mpr hNePts.2.2.2
          unfold g12s_edgeOk z3EdgeClearOfTri z3SegIntersectsTri
          simp [hb, hb', hPA, hQA, hPC, hQC]
        · have hbF : g12s_bboxDisj P Q x0 x1 y0 y1 z0 z1 = false := Bool.eq_false_iff.mpr hb
          have hbF' : z3BboxDisjointSegTri P Q A B C = false := hBB.symm.trans hbF
          have hBody : g12s_segBodyFast P Q A B C (z3Cross (z3Sub B A) (z3Sub C A)) =
              g12s_segBody P Q A B C (z3Cross (z3Sub B A) (z3Sub C A)) := by
            have hSubZ : ∀ a b : ℤ, Int.sub a b = a - b := fun _ _ => rfl
            have hAddZ : ∀ a b : ℤ, Int.add a b = a + b := fun _ _ => rfl
            have hMulZ : ∀ a b : ℤ, Int.mul a b = a * b := fun _ _ => rfl
            have hNegZ : ∀ a : ℤ, Int.neg a = -a := fun _ => rfl
            unfold g12s_segBodyFast
            simp only [hDot, hSub, hCross, hSubZ, hAddZ, hMulZ, hNegZ]
            set dP := z3Dot (z3Cross (z3Sub B A) (z3Sub C A)) (z3Sub P A)
            set dQ := z3Dot (z3Cross (z3Sub B A) (z3Sub C A)) (z3Sub Q A)
            have hSide : ((fle_ltZ 0 dP && fle_ltZ 0 dQ) || (fle_ltZ dP 0 && fle_ltZ dQ 0)) =
                decide ((dP > 0 ∧ dQ > 0) ∨ (dP < 0 ∧ dQ < 0)) := by
              rw [Bool.eq_iff_iff]
              simp only [hltZ, gt_iff_lt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
            have hZero : (!fle_eqZ dP 0 || !fle_eqZ dQ 0) = !(dP == 0 && dQ == 0) := by
              simp only [heqZ, Bool.not_and]
            rw [hSide, hZero]
            by_cases hs : ((dP > 0 ∧ dQ > 0) ∨ (dP < 0 ∧ dQ < 0))
            · simp only [hs, decide_true, ↓reduceIte]
              unfold g12s_segBody
              dsimp only [dP, dQ] at hs
              simp only [hs, ↓reduceIte]
            · by_cases hz : (dP == 0 && dQ == 0) = true
              · simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte, hz, Bool.not_true]
              · have hzF : (dP == 0 && dQ == 0) = false := Bool.eq_false_iff.mpr hz
                simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte, hzF, Bool.not_false]
                unfold g12s_segBody
                dsimp only [dP, dQ] at hs hzF ⊢
                simp only [hs, ↓reduceIte, hzF, Bool.false_eq_true]
                rw [Bool.eq_iff_iff]
                simp only [Bool.and_eq_true, Bool.not_eq_true', hltZ, decide_eq_true_iff,
                  decide_eq_false_iff_not, not_lt, and_assoc]
          unfold g12s_edgeOk z3EdgeClearOfTri z3SegIntersectsTri
          simp only [hbF, hbF', Bool.false_eq_true, ↓reduceIte, heqPt, hMeets, hBody]
          rfl
      have hAux : ∀ v₀ L,
          g12s_clearAux A B C (z3Cross (z3Sub B A) (z3Sub C A)) x0 x1 y0 y1 z0 z1 v₀ L =
          z3AllEdgesClearOfTri A B C (z3CycleEdgesAux v₀ L) := by
        intro v₀ L
        induction L with
        | nil => rfl
        | cons x rest ih =>
            cases rest with
            | nil => simp only [g12s_clearAux, z3CycleEdgesAux, z3AllEdgesClearOfTri, hEdge]
            | cons y tl => simp only [g12s_clearAux, z3CycleEdgesAux, z3AllEdgesClearOfTri, hEdge, ih]
      cases V with
      | nil => rfl
      | cons v₀ rest => exact hAux v₀ (v₀ :: rest)
    have hTriClear : ∀ A B C V,
        g12s_checkTri A B C V = (!z3IsCollinear A B C && z3AllEdgesClearOfTri A B C (z3CycleEdges V)) := by
      intro A B C V
      unfold g12s_checkTri z3IsCollinear
      simp only [hCross, hSub, hcZ, heqPt, hminZ, hmaxZ, hClearCycle]
      cases (z3Cross (z3Sub B A) (z3Sub C A) == (0, 0, 0)) <;> rfl
    have hStep : ∀ V m, g12s_step V m = stepZ3DeltaMove V m := by
      intro V m
      cases m with
      | expand idx B =>
          rcases B with ⟨bx, by_, bz⟩
          cases V with
          | nil => simp [g12s_step, stepZ3DeltaMove, z3CanExpand, hcZ]
          | cons v0 r0 =>
              cases r0 with
              | nil => simp [g12s_step, stepZ3DeltaMove, z3CanExpand, hcZ]
              | cons v1 r1 =>
                  cases r1 with
                  | nil => simp [g12s_step, stepZ3DeltaMove, z3CanExpand, hcZ]
                  | cons v2 rest =>
                      unfold g12s_step stepZ3DeltaMove z3CanExpand
                      simp only [hcZ, ← hCycleEdgeAt]
                      cases g12s_cycleEdgeAt (v0 :: v1 :: v2 :: rest) idx with
                      | none => rfl
                      | some p =>
                          rcases p with ⟨A, C⟩
                          simp only [hTriClear, hInsAt]
      | contract idx =>
          cases V with
          | nil => rfl
          | cons v0 r0 =>
              cases r0 with
              | nil => rfl
              | cons v1 r1 =>
                  cases r1 with
                  | nil => rfl
                  | cons v2 r2 =>
                      cases r2 with
                      | nil => rfl
                      | cons v3 rest =>
                          unfold g12s_step stepZ3DeltaMove z3CanContract
                          simp only [← hNth (v0 :: v1 :: v2 :: v3 :: rest) idx]
                          cases g12s_nthOpt (v0 :: v1 :: v2 :: v3 :: rest) idx with
                          | none => rfl
                          | some B =>
                              have hBeq0 : Nat.beq idx 0 = (idx == 0) := rfl
                              simp only [hDelAt, hBeq0, ← hCycleEdgeAt]
                              let V_red := (v0 :: v1 :: v2 :: v3 :: rest).take idx ++
                                (v0 :: v1 :: v2 :: v3 :: rest).drop (idx + 1)
                              let iPrev := if idx == 0 then V_red.length - 1 else idx - 1
                              cases g12s_cycleEdgeAt V_red iPrev with
                              | none => rfl
                              | some p =>
                                  rcases p with ⟨A, C⟩
                                  simp only [hTriClear]
    have hRunCloned : ∀ moves V, g12s_runCloned V moves = runZ3DeltaSteps V moves := by
      intro moves
      induction moves with
      | nil => intro V; rfl
      | cons m ms ih =>
          intro V
          simp only [g12s_runCloned, runZ3DeltaSteps, hStep]
          cases stepZ3DeltaMove V m with
          | none => rfl
          | some V' => exact ih V'
    have hAppend : ∀ m1 m2 V,
        runZ3DeltaSteps V (m1 ++ m2) =
          match runZ3DeltaSteps V m1 with
          | some V_mid => runZ3DeltaSteps V_mid m2
          | none => none := by
      intro m1 m2
      induction m1 with
      | nil => intro V; rfl
      | cons m ms ih =>
          intro V
          simp only [List.cons_append, runZ3DeltaSteps]
          cases stepZ3DeltaMove V m with
          | none => rfl
          | some V' => exact ih V'
    have hChunks : ∀ chunks V, g12s_runChunks V chunks = runZ3DeltaSteps V chunks.flatten := by
      intro chunks
      induction chunks with
      | nil => intro V; rfl
      | cons c cs ih =>
          intro V
          simp only [g12s_runChunks, List.flatten_cons, hAppend, hRunCloned]
          cases runZ3DeltaSteps V c with
          | none => rfl
          | some V' => exact ih V'
    have hEqList : ∀ L1 L2, g12s_eqList L1 L2 = true → L1 = L2 := by
      intro L1
      induction L1 with
      | nil =>
          intro L2 h
          cases L2 with
          | nil => rfl
          | cons _ _ => simp [g12s_eqList] at h
      | cons p ps ih =>
          intro L2 h
          cases L2 with
          | nil => simp [g12s_eqList] at h
          | cons q qs =>
              simp only [g12s_eqList, Bool.and_eq_true, heqPt, beq_iff_eq] at h
              rw [h.1, ih qs h.2]
    intro V_init chunks V_target hCert
    unfold g12s_certifyChunks at hCert
    simp only [hcL] at hCert
    rw [hChunks] at hCert
    cases hRun : runZ3DeltaSteps V_init chunks.flatten with
    | none => simp [hRun] at hCert
    | some V_out =>
        simp only [hRun] at hCert
        rw [hEqList V_out V_target hCert]
  have hZ3Out :
      IsSimplePoly (g12s_best55Z3.map z3ToR3) ∧
        Relation.EqvGen PLDeltaStep (g12CleanQ1024.map z3ToR3) (g12s_best55Z3.map z3ToR3) :=
    set_option maxRecDepth 200000 in
    by
      have hSimple0 : checkSimpleZ3 g12CleanQ1024 = true := by
        set_option maxRecDepth 200000 in rfl
      let e := Z3DeltaMove.expand
      let c := Z3DeltaMove.contract
      let movesAllChunks : List (List Z3DeltaMove) :=
        [
          [c 111, e 114 (367, -751, 280), c 116, e 115 (623, -543, 280), c 117, e 116 (782, -255, 280), c 118, e 117 (830, 80, 280), c 119, e 119 (527, 639, 280),
           c 121, e 121 (-96, 830, 280), c 123, c 123, c 123, e 59 (-96, 829, 274), c 61, e 63 (829, 80, 274), c 65, c 72,
           e 200 (-270, -779, 268), c 202, e 203 (-573, -259, 268), c 205, e 147 (374, -651, 499), c 149, c 163, c 77, c 14, e 0 (1038, -78, 595),
           c 0, c 84, c 202, c 14, c 43, c 117, e 21 (118, 686, 48), c 23, c 43, e 32 (8, -184, 811),
           c 34, c 114, c 161, c 29, e 128 (730, 495, 441), c 130, c 196, c 54, c 139, c 87,
           e 179 (490, 618, 284), c 181, c 192, c 77, c 33, e 81 (-1135, -158, -309), c 83, c 89, c 135, c 160],
          [c 39, c 21, c 28, e 18 (-250, 486, 66), c 20, c 6, e 23 (665, -239, 205), c 25, c 28, e 25 (9, -668, 283),
           c 27, c 61, e 149 (1370, 292, 865), c 151, c 88, e 129 (470, 582, 265), c 131, e 139 (-941, -146, 293), c 141, c 32,
           c 109, c 118, c 74, e 109 (341, -789, 38), c 111, c 128, c 162, e 26 (116, -445, 667), c 28, c 78,
           e 95 (665, 353, 309), c 97, c 23, c 141, e 139 (946, 899, 261), c 141, e 57 (-650, -258, 250), c 161, c 133, c 166,
           e 29 (-189, 631, 235), c 31, c 2, c 15, e 69 (-1426, 104, -347), c 71, c 105, e 30 (716, -809, 301), c 32, c 33,
           c 141, c 34, c 144, c 32, c 75, e 77 (336, -398, 481), c 79, c 39, c 122, c 58],
          [c 136, c 115, e 113 (467, 64, 200), c 115, c 115, e 107 (-103, -386, 680), c 109, e 104 (34, 495, 243), c 106, c 73,
           c 145, e 106 (-474, -352, 1437), c 108, c 7, e 10 (-1056, -54, -87), c 12, c 104, c 115, c 76, c 57,
           c 105, e 88 (-1918, -449, 150), c 90, c 52, c 13, c 114, c 137, c 64, c 80, c 43,
           c 13, c 14, e 56 (-1123, -318, -523), c 58, e 23 (723, 476, 468), c 25, e 103 (-568, 335, 59), c 105, c 60, e 95 (-480, -448, 794),
           c 97, c 35, c 81, c 123, c 74, c 6, c 35, c 45, e 82 (1355, -936, 872), c 84,
           c 29, c 78, c 82, e 54 (-964, -378, -305), c 90, c 69, c 15, e 82 (131, 351, 433), c 84, c 5],
          [c 106, c 95, c 62, e 9 (-1182, 21, -422), c 11, c 94, c 85, c 82, e 61 (-638, -418, 205), c 63,
           c 92, e 110 (128, -730, 264), c 112, c 49, c 8, e 62 (180, -746, 346), c 64, c 80, e 38 (-692, -373, 255), c 40,
           e 18 (-42, 508, 198), c 20, c 18, c 90, c 66, c 58, c 17, c 12, e 67 (-592, -421, 109), c 69,
           c 50, e 20 (-736, -327, -209), c 22, e 37 (214, -438, 414), c 39, e 12 (269, -403, 222), c 14, c 39, e 88 (-623, -349, -483), c 90,
           c 104, e 46 (-908, -292, -361), c 48, c 101, c 34, c 22, e 22 (-1268, -87, -445), c 24, e 94 (244, 453, 270), c 96,
           c 75, e 97 (-423, -432, 325), c 99, c 46, e 34 (-309, -353, 310), c 36, c 75, e 84 (-1065, -98, -14), c 90, e 43 (-1145, 1, -345)],
          [c 45, c 12, c 47, c 21, e 5 (-576, 30, -112), c 7, e 69 (-65, 184, 88), c 71, c 2, c 28,
           c 83, c 24, e 41 (819, -833, 308), c 43, e 64 (264, -696, 445), c 56, c 65, c 6, c 61, e 12 (211, 201, 399),
           c 14, e 31 (792, -740, 389), c 33, c 42, c 31, c 77, e 8 (-131, 141, 42), c 10, c 27, c 60,
           c 76, c 46, c 76, c 50, e 45 (178, 461, 363), c 47, e 60 (-955, -91, 50), c 62, e 73 (307, 462, 154), c 75,
           c 33, c 24, c 2, e 58 (-234, 314, -252), e 73 (138, -406, 173), c 75, e 47 (-496, -1239, 228), c 49, e 20 (-276, 450, 396), c 22,
           c 73, c 64, c 29, e 9 (48, -468, 410), c 11, c 48, e 21 (538, 300, 324), c 23, c 38, e 2 (-237, 690, 291)],
          [c 63, e 25 (-538, -419, 274), c 27, e 60 (742, 254, 441), c 62, c 10, e 66 (7, 19, 188), c 68, c 2, e 38 (460, -407, 293),
           c 40, c 56, c 68, e 18 (-744, 344, 66), c 20, e 36 (-212, -625, 314), c 38, e 0 (844, 16, 776), c 0, c 38,
           e 47 (421, -62, 710), c 11, e 6 (-668, 79, -67), c 8, c 38, e 12 (942, -859, 364), c 14, e 31 (-106, -863, 49), c 33, c 8,
           c 48, c 40, e 13 (-533, -550, 22), c 15, c 1, e 19 (93, -467, 204), c 21, c 53, e 43 (74, -89, 686), e 30 (150, -574, 201),
           c 32, c 2, c 11, e 34 (-1222, 43, -418), c 36, c 27, e 19 (-389, -418, 291), e 43 (-12, -410, 551), c 19, c 16,
           e 51 (-777, -231, -272), c 51, e 30 (27, -282, 310), c 32, e 56 (-124, -467, 272), c 58, c 41, c 35, e 37 (543, 183, 551), c 39],
          [c 51, c 9, e 48 (-563, -59, -22), e 0 (144, 661, 225), e 15 (904, -353, 547), c 17, e 26 (-121, -536, 67), e 7 (80, -460, 532), e 8 (258, -169, 575), c 10,
           c 16, e 47 (731, 1580, 1589), c 49, c 37, c 22, c 39, e 33 (-1809, -211, 340), e 23 (-1267, 46, -359), c 2, e 51 (-844, 596, -250),
           c 53, c 53, e 15 (470, -435, 426), e 0 (498, 377, 521), c 16, e 18 (-188, -400, 337), e 48 (703, 267, 317), c 50, e 40 (298, -148, 594), c 42,
           c 2, e 51 (-1058, -67, -240), c 46, c 19, e 7 (175, -297, 526), e 1 (-586, 132, -181), c 3, c 36, c 7, e 16 (-350, -445, 307),
           c 18, c 46, e 36 (737, 531, 353), e 43 (-590, 116, -100), c 49, e 19 (-66, -805, -130), c 21, e 0 (543, -15, 650), c 0, e 23 (-1138, 6, -338),
           c 25, e 4 (-950, 52, -123), c 8, e 42 (-957, -98, -139), c 44, e 44 (-94, 486, 59), c 46, e 43 (-479, 108, -87), c 45, c 45],
          [c 27, e 12 (-1103, 156, -252), c 6, e 0 (484, 55, 661), e 27 (267, -416, 426), e 8 (711, 575, 448), c 10, e 12 (-1236, -6, -404), e 41 (286, -733, 465), c 43,
           c 27, c 15, e 16 (-121, -267, 171), c 2, e 14 (-307, 29, 197), c 16, e 0 (418, -24, 636), e 52 (-478, -446, 320), c 54, e 48 (-1008, -215, -208),
           c 50, c 2, e 35 (340, -1212, 978), e 22 (-1615, 171, -606), c 24, c 35, e 28 (-72, -431, 373), e 27 (142, -450, 423), c 29, c 48,
           c 14, e 40 (-561, 314, 42), c 42, c 38, e 48 (-207, -209, 154), c 21, e 2 (-1027, -59, -174), c 4, e 43 (664, 377, 347), c 45,
           e 14 (-266, -24, 184), e 16 (-141, -462, 248), c 18, e 18 (-120, -413, 364), c 20, e 27 (-121, -408, 341), c 29, e 22 (-1239, 27, -336), c 24, e 9 (327, -874, 215),
           c 11, c 11, e 29 (-30, -333, 254), e 46 (-1217, 88, -435), c 48, c 17, e 30 (-1087, 0, 8), e 5 (172, -508, 422), c 7, c 32],
          [e 11 (-846, 107, -56), c 13, e 13 (-426, -21, 146), e 10 (-1297, -9, -461), c 12, e 27 (-241, -441, 280), e 48 (-810, 147, -137), c 50, c 9, c 12,
           e 29 (-31, -303, 314), c 27, e 47 (-287, -187, 196), c 49, e 25 (-213, -479, 247), c 27, e 32 (-1118, -327, 82), c 30, e 19 (-1294, -223, -593), e 25 (-128, -423, 309),
           c 27, c 19, e 43 (619, 698, 877), e 41 (-677, 77, -78), c 35, e 38 (-1098, 103, -320), e 50 (-168, -310, 231), e 19 (-1279, -89, -476), e 1 (-478, 52, -97), c 3,
           e 15 (-127, -419, 338), c 17, e 53 (-137, -426, 325), c 45, c 14, e 46 (-1190, -21, -357), e 11 (-510, -63, 142), c 44, e 25 (26, -444, 386), e 34 (583, -903, 297),
           c 36, e 46 (-756, -196, -57), c 48, e 31 (-717, 135, 205), c 33, e 47 (-1164, -92, -459), c 49, c 36, e 21 (-965, -13, -187), c 23,
           e 9 (-162, -1420, 234), e 7 (462, 214, 533), e 46 (630, 548, 631), e 51 (-806, 28, -114), c 53, c 27, e 53 (-120, -445, 288), c 55, c 15, c 49],
          [c 44, e 5 (-286, -180, 229), c 51, c 41, e 4 (-855, -34, -96), c 6, e 13 (-1070, 56, -268), c 22, e 6 (-1, -447, 345), e 35 (-1015, -163, -59),
           e 29 (-160, -476, 280), e 7 (244, -495, 485), c 9, c 31, e 53 (418, 155, 371), c 55, e 18 (-202, -242, 214), e 42 (-513, -22, 57), c 17, e 39 (195, -158, 509),
           c 41, e 49 (-939, -35, -292), c 51, c 33, e 7 (119, -476, 420), e 6 (-32, -439, 355), c 8, e 21 (7, -434, 367), e 40 (613, 461, 466), e 15 (-1057, 47, -273),
           c 17, c 6, e 3 (-1008, -2, -227), c 5, e 44 (-956, -11, -269), c 46, e 33 (-755, 478, 262), e 11 (451, -719, 16), c 13, c 35,
           c 6, e 1 (-260, 194, -10), c 3, e 35 (-692, -295, -1), c 13, e 37 (702, -123, 367), c 22, e 5 (121, -497, 435), c 7, e 22 (-1130, 1, -283),
           c 34, e 46 (588, 510, 722), c 48, c 20, c 8, e 7 (490, 314, 609), c 9, e 0 (174, -3, 499), e 9 (738, 928, 745), c 11],
          [c 51, e 53 (396, 37, 489), e 18 (25, -403, 405), c 20, c 2, e 37 (276, -186, 513), c 39, c 33, e 17 (-53, -413, 376), e 29 (-63, -395, 258),
           e 37 (410, 229, 543), c 39, e 54 (390, -23, 539), c 53, e 26 (-151, -403, 308), c 28, e 14 (-206, -226, 193), c 16, e 6 (291, -174, 520), c 8,
           e 0 (286, -128, 596), c 0, e 10 (-317, -1052, 17), c 12, c 39, e 39 (-359, -184, 126), c 41, c 7, e 12 (-714, 53, -53), e 28 (-77, -430, 265),
           c 30, e 52 (415, -51, 515), c 54, c 12, c 51, e 12 (-697, 55, -27), c 1, c 29, e 20 (-1029, -114, -278), e 18 (-189, -661, -45),
           c 20, c 6, c 19, e 37 (-730, 140, -67), c 39, e 26 (-100, -444, 257), e 4 (-367, -285, 163), e 22 (-509, -257, -7), e 46 (286, 240, 273), e 42 (-912, -58, -164),
           c 44, c 40, e 33 (-963, -103, -224), e 32 (-968, 109, -166), c 34, e 26 (-49, -417, 360), e 10 (-846, 38, -145), c 12, c 20, c 13],
          [e 22 (-60, -561, -196), c 24, e 34 (-198, -882, 123), c 36, e 16 (36, -388, 282), c 18, e 37 (522, 351, 509), e 23 (-31, -499, 130), c 25, e 3 (-865, -21, -120),
           e 42 (-795, 53, -141), c 44, e 10 (-915, -91, -199), c 12, e 10 (-1092, -206, -301), c 5, e 33 (-908, -105, -197), c 35, e 36 (958, -1286, -485), c 38,
           e 46 (472, 287, 502), c 48, e 19 (-1134, 16, -266), c 21, c 23, e 49 (-622, -162, -318), e 28 (-56, -245, 310), c 30, e 13 (-476, -86, 86), e 42 (-788, 64, -167),
           c 44, c 50, c 31, c 34, e 2 (-1007, -7, -208), e 11 (-970, -98, -224), c 13, e 17 (-129, -439, 298), e 3 (-962, -4, -180), c 5,
           c 19, e 33 (-943, 4, -180), e 23 (-735, -130, -99), c 11, e 41 (-668, 112, -22), c 43, c 33, c 24, c 36, e 6 (85, -500, 450),
           c 8, e 48 (-362, -231, 188), e 41 (-703, 23, -63), c 43, e 52 (225, -153, 753), e 2 (-995, -46, -188), e 1 (-590, 63, -81), c 3, c 1, e 11 (-880, -9, -171)],
          [e 14 (-406, -79, 119), c 16, e 33 (-924, -112, -213), c 35, c 0, e 40 (-847, 1, -163), e 36 (526, 365, 500), e 15 (-164, -409, 222), c 17, e 11 (-815, 45, -114),
           c 13, c 36, c 13, e 8 (-32, -840, 38), e 51 (-125, -419, 369), c 53, e 26 (-122, -400, 336), c 28, e 2 (-950, -4, -182), c 16,
           c 40, e 1 (-958, 221, -448), c 3, e 30 (-475, 26, 193), e 0 (-795, 6, -137), c 25, e 28 (-128, -452, 252), e 25 (2, -434, 254), c 27, e 33 (-917, 14, -151),
           c 35, c 5, c 5, e 20 (-961, -23, -184), c 22, e 43 (477, 362, 637), c 12, c 10, e 13 (-149, -429, 262), e 35 (1097, 1028, 32),
           e 0 (-603, -6, -9), c 31, e 27 (-196, -310, 181), c 29, e 13 (-216, -306, 192), c 15, c 35, c 45, e 26 (-179, -426, 224), e 1 (-806, -39, -122),
           c 3, e 0 (-286, -53, 217), c 0, e 40 (-865, -6, -159), c 30, e 16 (-91, -406, 364), c 18, e 16 (-111, -418, 328), e 50 (-111, -425, 309), c 52],
          [c 29, e 25 (-45, -429, 270), c 28, e 16 (-128, -424, 310), e 6 (-115, -408, 331), e 20 (-37, -381, 293), e 26 (16, -519, -85), c 28, e 9 (627, -128, -85), c 11,
           c 17, e 48 (-740, -106, -144), c 45, e 46 (847, -577, 101), c 50, e 48 (-756, -142, -119), e 20 (-163, -528, 34), c 22, c 46, e 3 (-942, -1, -231),
           c 7, c 18, e 45 (-40, -323, -29), c 51, e 46 (-586, -214, -64), e 44 (782, -39, 868), c 49, e 4 (-876, 44, -92), c 6, e 50 (-805, -37, -136),
           e 51 (-833, 23, -106), c 53, c 44, e 32 (-920, -49, -184), c 46, e 12 (-898, 11, -165), e 31 (-627, 155, 72), c 33, e 30 (-158, -354, 202), e 49 (-486, -353, -36),
           c 43, c 48, c 32, c 35, c 6, e 43 (275, -196, 386), e 3 (-933, 38, -215), c 5, e 47 (-678, -184, -100), c 45,
           e 22 (-1435, -46, -473), e 11 (-754, -151, -135), c 23, c 14, c 21, e 43 (91, -224, 267), c 11, e 21 (-588, -185, -48), c 23, c 47],
          [e 43 (-249, -293, 149), c 45, c 42, c 23, e 45 (-829, -1, -107), e 13 (-353, -158, 141), e 11 (-925, 36, -175), c 13, e 29 (-746, 111, -135), c 13,
           e 11 (-973, -263, -233), e 32 (-1061, -1808, -190), c 34, c 34, e 15 (-184, -349, 197), c 17, e 18 (-58, -393, 290), c 20, e 21 (-1200, -37, -327), e 24 (-142, -436, 126),
           c 26, c 21, e 39 (-807, -21, -109), e 53 (313, 10, 704), c 45, e 30 (-869, 21, -123), c 32, c 0, e 33 (496, 422, 337), e 52 (194, -62, 772),
           e 50 (19, -359, 385), c 53, e 5 (-19, -437, 380), c 11, e 40 (-572, -13, -82), c 49, e 38 (-910, -77, -168), c 40, e 39 (-797, -22, -101), c 41,
           e 8 (619, 578, 381), e 12 (-917, -114, -191), c 16, e 6 (137, -91, 420), c 8, c 12, c 8, e 33 (315, -91, 517), c 35, e 42 (434, -123, 564),
           e 9 (-339, -736, 252), c 11, e 24 (-166, -404, 303), c 45, e 27 (-489, 43, 115), c 29, e 14 (-176, -375, 234), e 52 (424, -23, 536), c 54, e 25 (-101, -395, 345)],
          [e 47 (-627, -237, -61), c 49, e 0 (-631, -33, -49), c 0, c 22, c 24, e 37 (-784, 34, -101), c 39, c 1, e 12 (-239, -263, 194),
           c 14, e 28 (-706, 14, -129), e 50 (94, -307, 384), c 52, c 28, e 0 (-972, -54, -189), c 2, e 52 (-94, -44, 295), c 54, c 52,
           c 41, e 14 (-146, -415, 289), e 30 (-929, -59, -181), c 32, c 16, e 5 (25, -351, 403), e 23 (-57, -407, 296), e 0 (-613, -55, -31), c 0, e 34 (513, 226, 260),
           c 36, e 18 (-150, -487, 120), e 42 (-590, -17, -13), e 29 (-521, 4, 43), c 31, e 41 (-798, -49, -90), c 43, c 35, e 15 (-138, -429, 285), c 17,
           e 21 (-1368, -100, -517), c 21, c 15, e 45 (-336, -214, 76), e 16 (-85, -328, 402), e 42 (-503, -8, 32), c 47, e 12 (-453, -89, 142), c 14, c 29,
           c 43, c 41, c 7, e 14 (-128, -392, 339), c 16, c 16, e 25 (-176, -391, 252), e 35 (-585, 18, 50), c 37, e 41 (342, 630, 776)],
          [e 15 (-75, -393, 335), c 42, e 42 (599, -293, 667), c 44, e 16 (-86, -407, 237), c 18, e 8 (506, -607, 351), e 15 (-137, -426, 310), c 25, e 19 (-123, -442, 173),
           e 37 (64, -520, 369), c 39, e 48 (-834, -22, -98), c 50, e 5 (86, -298, 398), c 7, c 8, e 9 (-830, -183, -184), c 11, e 50 (2, -318, 387),
           c 5, c 53, e 36 (-339, -246, 173), c 38, c 20, c 27, e 38 (-697, -8, -129), c 17, e 46 (-73, -417, 357), c 48,
           e 27 (-780, 26, -109), c 18, e 14 (101, -331, 514), e 3 (-96, -407, 338), c 5, e 16 (-88, -326, 343), c 18, e 7 (-389, -415, 83), c 9, c 16,
           c 26, c 25, e 40 (-302, -224, 115), e 0 (-942, -74, -178), c 2, c 45, c 24, e 11 (-464, -174, 80), c 13, e 23 (-792, 29, -112),
           c 25, e 35 (-293, 1630, -585), e 37 (175, 501, 413), c 35, e 19 (-120, -436, 153), c 21, c 38, c 36, e 44 (182, -239, 403), e 41 (-749, -60, -118)],
          [c 13, c 37, e 43 (72, -306, 395), c 39, e 6 (451, -502, 383), c 8, e 36 (-280, -246, 132), c 38, e 15 (-430, -301, 48), c 17,
           e 24 (-958, -134, -214), c 26, e 26 (1056, -1241, 767), e 29 (-26, -497, 372), c 31, c 20, c 25, c 44, e 20 (-131, -360, 357), e 39 (-751, -73, -116),
           e 5 (297, -40, 408), c 44, c 31, e 8 (-55, -520, 371), e 26 (-919, -79, -183), e 12 (-762, 0, -65), c 23, e 21 (-230, -379, 117), c 10, e 47 (-125, -92, 92),
           e 15 (-104, -335, 390), c 17, e 44 (-5, -371, 389), e 0 (-701, -60, -69), e 2 (-928, -50, -204), c 24, e 14 (-578, -53, -8), c 16, e 46 (62, -282, 367), c 48,
           e 4 (-898, 440, 600), e 21 (-733, -311, -353), c 23, c 43, e 49 (232, -20, 601), c 20, e 44 (-95, -381, 365), c 46, c 0, c 3,
           e 45 (251, -215, 478), c 47, c 45, e 12 (-843, -3, -131), c 19, e 8 (591, -400, 583), c 10, e 16 (-396, -242, 98), e 27 (-956, -235, -89), e 17 (-175, -411, 419)],
          [c 19, c 40, c 16, e 34 (-856, -68, -124), e 32 (-410, -227, 130), c 28, e 21 (-179, -320, 205), c 3, e 22 (-242, -342, 248), c 24,
           c 11, e 26 (765, -635, 315), c 28, c 24, c 27, e 29 (-601, -91, 4), e 25 (-206, -662, -103), e 3 (-249, -237, 330), c 28, e 14 (-464, -240, 109),
           c 16, e 34 (-453, 90, 14), c 36, e 34 (-639, 13, -45), e 28 (-122, -481, 393), c 30, e 29 (-386, -271, 163), c 31, e 0 (-884, -64, -141), e 3 (-406, 309, 26),
           c 39, c 10, e 37 (48, 89, 313), c 39, c 3, c 36, e 18 (-1018, -208, -62), e 26 (-613, -295, 142), c 28, c 4,
           e 30 (-561, -129, 24), c 32, e 16 (-381, -419, -6), e 15 (-174, -319, 355), e 16 (-130, -329, 374), c 33, e 0 (-576, -98, -37), c 0, c 18, e 30 (-76, -453, 401),
           e 36 (-790, -95, -89), e 4 (-182, -317, 335), c 37, e 5 (-109, -396, 316), c 7, c 20, e 36 (-679, -10, -76), c 16, c 37, e 1 (-857, -88, -112)],
          [c 5, e 45 (259, -150, 526), e 12 (-760, 49, -63), c 14, c 1, e 18 (-940, -288, -99), c 18, c 46, e 3 (-171, -336, 350), c 5,
           e 13 (-463, -189, 70), e 31 (-356, -270, 177), c 22, e 9 (-237, -406, 213), c 48, e 11 (-670, -203, -75), e 21 (-948, 4, -165), c 23, e 37 (-475, -2, 31), c 39,
           c 11, e 22 (-191, -322, 125), e 0 (-786, -67, -88), c 2, c 22, c 31, e 41 (-69, -409, 370), c 43, c 14, e 11 (-817, -25, -138),
           e 34 (-686, -73, -46), c 36, e 30 (-243, -415, 263), c 32, e 10 (-577, -234, 27), c 12, e 9 (-64, -615, 347), c 37, e 18 (-180, -266, 357), e 17 (-217, -298, 359),
           c 19, e 3 (-292, -252, 322), c 5, c 9, e 7 (224, -451, 409), e 30 (244, -217, 437), e 15 (-532, -152, 29), c 17, e 35 (-784, 31, -95), c 37,
           e 20 (-301, -394, 114), e 7 (670, 74, 407), e 0 (-272, -20, 77), c 0, e 36 (-435, -243, 109), e 31 (-279, -411, 148), e 52 (-46, -33, 185), e 5 (112, -250, 412), c 7, c 23],
          [e 40 (-720, -96, -63), e 33 (147, -240, 487), c 35, e 9 (-71, -639, 110), c 7, c 42, e 29 (-490, -289, 46), c 31, c 51, e 11 (-636, -378, 55),
           c 13, c 10, e 25 (-330, -312, 206), c 27, e 36 (-567, -132, 35), c 38, e 16 (-513, -204, 60), c 18, e 43 (-600, -139, -44), c 45,
           e 32 (211, -207, 464), c 12, e 12 (-778, 49, -84), c 14, c 19, e 46 (98, -259, 387), c 14, e 20 (-788, -67, -101), e 16 (-212, -296, 327), c 18,
           e 39 (-162, -94, 214), e 21 (-536, -147, -13), c 44, c 10, e 17 (-634, -339, 16), e 45 (-165, -353, 321), c 47, c 49, e 29 (-293, -417, 211), c 34,
           e 38 (-832, -13, -135), c 29, e 36 (-705, -42, -30), c 38, e 38 (-849, -38, -145), e 10 (-785, -58, -137), c 12, c 13, c 18, e 9 (-291, -676, 109),
           e 41 (187, -132, 542), c 43, e 42 (310, -304, 455), c 44, c 9, c 38, e 32 (-367, -293, 203), e 24 (-868, -16, -255), e 19 (-657, -112, -52), c 34],
          [e 31 (155, -277, 347), e 12 (-644, -73, -7), e 37 (-476, -196, 104), c 20, e 41 (-602, -144, -17), c 43, c 38, c 31, e 19 (-888, -32, -121), c 42,
           e 16 (-260, -330, 228), c 0, c 28, e 10 (-730, -29, -51), c 12, e 30 (37, -413, 312), e 32 (166, -238, 429), e 11 (-612, -96, 2), c 13, e 7 (-351, -946, 441),
           c 9, e 16 (-486, -411, 14), c 35, c 29, e 19 (-820, -152, -120), c 21, c 18, e 41 (245, -213, 512), c 9, e 30 (154, -267, 365),
           e 35 (-565, -129, 70), c 37, c 30, e 1 (-1099, 96, -124), c 29, c 36, e 10 (-733, -81, -92), c 8, c 18, e 21 (-257, -249, 140),
           c 23, c 9, e 44 (265, -251, 514), c 46, c 37, e 41 (-84, -378, 315), c 43, e 14 (-259, -256, -225), c 16, c 14,
           e 13 (-231, -281, 73), e 28 (209, -255, 392), c 44, c 28, e 44 (-529, -51, -5), e 37 (282, -264, 485), c 45, e 25 (-625, -218, 44), e 3 (-509, -73, 44), e 12 (-563, -171, 49)],
          [e 17 (-525, -242, -71), c 19, c 3, c 16, e 14 (-217, -290, 225), c 28, e 34 (-701, -69, -33), c 16, e 45 (-334, -117, 132), c 47,
           e 17 (-793, -50, -78), c 19, c 13, e 31 (-493, -184, 107), c 18, e 3 (-364, -206, 157), c 5, e 12 (-371, -319, 278), e 25 (-242, -422, 168), e 29 (-45, -428, 504),
           e 28 (91, -304, 475), e 14 (-263, -256, 222), c 16, c 27, c 35, e 6 (354, -174, 336), c 1, c 14, e 11 (-622, -90, -2), e 3 (-268, -334, 243),
           e 18 (-785, -72, -86), c 31, e 38 (-662, -122, -39), c 3, e 37 (-828, -47, -118), e 2 (-295, -274, 207), c 4, e 26 (-359, -390, 116), e 43 (124, -281, 377), c 45,
           e 10 (-699, -22, -35), c 12, e 47 (-36, -313, 303), e 17 (-732, -140, -81), c 39, e 4 (104, -228, 378), c 6, c 41, e 21 (-335, -203, 28), e 49 (144, -293, 433),
           e 36 (-563, -117, 44), c 38, c 28, c 2, e 16 (-512, -270, -355), c 16, c 32, e 37 (-659, -145, -25), c 39, e 39 (244, -285, 487)],
          [c 20, c 40, c 6, e 7 (-730, -63, -91), e 28 (155, -276, 416), c 30, c 18, e 24 (-737, -130, -122), c 15, e 34 (-924, 21, -53),
           c 34, c 44, e 41 (-495, -190, 113), e 27 (187, -264, 399), c 23, e 40 (-834, -4, -85), c 42, c 46, e 12 (-439, -245, 138), c 12,
           e 45 (-363, -190, 131), c 47, e 22 (-645, -153, -58), c 24, e 30 (-303, -329, 291), e 39 (164, -280, 423), c 30, e 16 (-754, -97, -83), c 7, c 29,
           e 1 (-784, 172, 301), e 20 (-269, -259, 205), e 45 (-71, -288, 234), c 47, e 8 (-723, -42, -77), c 10, c 34, c 38, e 15 (-604, -204, -112), e 10 (-657, -69, -23),
           c 29, e 5 (214, -220, 360), c 19, e 8 (-612, -297, 17), c 10, e 7 (-67, -686, 453), e 21 (-456, -138, 47), c 23, c 14, e 40 (-577, -109, -13),
           c 42, c 29, e 41 (-523, -158, 108), c 43, c 9, c 29, e 6 (15, -479, 445), c 8, e 2 (-299, -322, 95), c 4],
          [c 16, e 37 (-664, -81, -27), e 5 (437, -42, 385), c 7, c 34, e 4 (-11, -300, 319), c 4, c 8, c 37, e 25 (127, -313, 354),
           e 4 (108, -262, 389), c 6, e 7 (-175, -506, 412), e 1 (-665, 60, 189), c 3, e 39 (-264, -277, 183), c 41, e 14 (-401, -201, 156), e 42 (82, -288, 389), e 15 (-412, -209, 105),
           c 17, c 23, e 34 (-321, -199, 171), c 4, e 21 (-323, -238, 212), e 5 (101, -367, 434), e 39 (-619, -100, -22), e 15 (-405, -203, 128), e 22 (-351, -207, 138), c 24,
           c 17, e 14 (-468, -185, 218), e 9 (-620, -189, -33), c 11, c 9, e 34 (-644, -116, -17), c 36, e 42 (-396, -220, 140), e 23 (-369, -265, 176), e 9 (-724, -51, -56),
           c 41, c 28, e 30 (64, -278, 361), c 48, e 21 (-420, -165, 79), e 33 (-354, -310, 210), c 47, e 11 (-635, -72, -13), e 20 (-706, -80, -24), c 22,
           e 42 (104, -283, 317), c 44, c 7, c 27, e 29 (152, -291, 381), c 12, c 22, c 13, e 3 (-93, -284, 239), c 22],
          [e 23 (-569, -123, 52), e 28 (217, -237, 428), c 30, e 12 (-603, -107, 13), c 34, c 5, e 12 (-581, -145, 27), c 16, e 29 (-23, -297, 312), e 3 (-90, -210, 301),
           c 5, e 38 (35, -244, 378), c 31, c 14, e 6 (-219, -869, -143), c 8, e 4 (273, -134, 331), c 12, e 37 (143, -265, 392), c 39,
           e 18 (-531, -107, 5), c 20, c 7, c 25, e 29 (-472, -201, 106), e 32 (-843, -4, -87), c 8, e 8 (-707, -56, -52), e 31 (-602, -64, 72), e 25 (180, -242, 423),
           c 30, e 46 (-26, -288, 346), c 8, e 44 (35, -308, 312), c 46, c 26, e 26 (-153, -327, 291), c 39, e 46 (-602, -114, 6), e 19 (-387, -256, 158),
           c 21, c 32, e 41 (-231, -280, 159), e 25 (105, -259, 383), e 0 (-782, -59, -66), c 0, c 6, e 21 (-260, -378, 162), c 23, e 13 (-548, -270, -186),
           e 6 (-513, -339, 5), c 35, c 8, c 43, c 27, e 35 (91, -234, 407), e 24 (139, -286, 393), c 36, c 35, e 19 (-383, -219, 170)],
          [c 6, e 32 (-702, 16, 91), e 30 (-536, -152, 72), e 42 (-130, -287, 208), c 44, c 14, c 17, c 31, e 24 (62, -250, 357), c 26,
           e 33 (-63, -206, 379), c 35, e 12 (-355, -267, -114), e 38 (-632, -110, 40), e 32 (-735, 4, -23), c 34, e 37 (-563, -107, 4), c 44, e 3 (76, -243, 359), c 5,
           c 23, e 8 (-582, -165, 134), c 10, c 10, e 41 (8, -307, 345), e 22 (178, -298, 371), e 16 (-397, -195, 137), c 18, e 5 (429, -467, 92), c 12,
           e 13 (-689, -93, 5), c 15, e 43 (-32, -272, 354), c 45, e 15 (-489, -143, 50), c 29, c 27, e 36 (-637, -87, -12), e 3 (-94, -281, 323), e 8 (-608, -179, -10),
           e 48 (-675, -98, -8), c 25, e 39 (-638, -110, 76), c 41, c 8, c 42, e 26 (-37, -269, 326), e 35 (-38, -240, 280), c 40, e 34 (2, -274, 336),
           c 36, e 9 (-648, -60, -40), e 23 (-733, -40, -91), c 26, c 5, e 13 (-505, -258, -78), c 10, c 31, e 6 (-620, -238, 38), c 8],
          [c 14, e 8 (-674, -41, -30), e 21 (-735, -3, -58), c 23, c 18, c 35, e 40 (-43, -283, 278), e 2 (-446, -166, 124), c 11, c 38,
           e 17 (-471, -179, 47), c 2, c 39, c 41, e 13 (-658, -150, 6), e 28 (-343, -286, 199), e 14 (-678, -110, 25), c 16, c 17, e 3 (-121, -268, 297),
           c 5, e 15 (-616, -95, 28), c 15, e 43 (-697, -59, 13), e 0 (-748, 50, 66), c 2, e 38 (-374, -236, 147), c 44, e 4 (12, -256, 318), c 6,
           c 0, e 42 (-636, -115, -20), c 35, c 26, e 38 (-137, -277, 303), c 40, e 14 (-577, -98, 15), c 38, e 25 (-6, -262, 338), c 27,
           c 1, e 12 (-638, -122, 41), c 14, c 41, e 0 (-369, -261, 100), c 2, e 14 (-582, -16, -35), c 14, e 11 (-1031, -101, 345), e 36 (-334, -250, 121),
           c 38, c 16, c 13, e 6 (-677, -37, -36), e 1 (-141, -271, 252), c 9, c 24, e 16 (-370, -64, -35), c 18, e 37 (-385, -188, 102)],
          [e 35 (-217, -372, 203), c 37, e 30 (-87, -254, 311), e 41 (-694, -31, 21), e 33 (-420, -72, 119), e 24 (-66, -300, 270), c 31, e 8 (-627, -91, 21), e 5 (-379, -653, 60), e 32 (-369, -169, 144),
           e 35 (22, -265, 242), c 34, c 44, e 28 (-485, -208, 85), c 30, e 24 (-162, -543, 279), e 35 (-158, -376, 214), e 30 (-541, -88, 50), c 32, c 3,
           e 10 (-466, -152, 121), e 28 (-317, -285, 166), c 30, e 34 (-111, -282, 269), c 36, e 14 (-630, -183, -51), c 12, e 8 (-674, -39, -29), c 28, e 40 (-621, -100, 70),
           c 42, e 27 (-51, -283, 283), e 0 (-367, -241, 107), c 2, c 19, e 24 (-194, -399, 106), c 26, e 25 (-164, -433, 358), c 27, c 14,
           e 44 (-535, -110, 28), e 19 (-602, -85, 20), c 21, e 21 (-693, -113, -47), c 23, e 34 (-206, -393, 225), c 36, e 41 (-330, -285, 153), c 8, c 26,
           e 25 (-110, -309, 245), c 25, e 44 (-623, -113, 30), c 46, c 22, e 27 (-662, -72, 14), c 29, c 6, c 13, e 30 (-155, -311, 17)],
          [c 32, e 9 (-523, -167, 114), c 4, c 21, e 25 (-625, -124, -22), c 8, e 34 (-540, -134, 90), c 31, e 30 (446, 604, -1237), e 37 (-306, -273, 191),
           c 39, e 2 (280, -587, -135), c 4, e 15 (-475, -177, 103), c 27, c 7, e 3 (-389, -822, 344), e 13 (-290, -87, 0), c 15, e 22 (-377, -239, 141),
           e 20 (-169, -360, 170), e 33 (-309, 532, -818), e 10 (-549, -200, -13), e 6 (-678, -41, -27), c 8, e 40 (-332, -266, 149), e 30 (-115, -189, 324), c 32, e 14 (-850, 88, -439), e 16 (-402, -213, 127),
           c 18, e 9 (-474, -168, 74), c 11, c 25, e 23 (-287, -291, 156), c 25, e 47 (-647, -104, 10), e 9 (-486, -139, 85), e 32 (-256, -347, 194), c 34,
           e 37 (-622, -37, -125), e 43 (-309, -251, 217), c 45, e 1 (-273, -276, 214), c 3, e 14 (-600, 53, -194), c 16, e 22 (-581, -177, -12), c 47, e 45 (-377, -166, 94),
           c 47, e 12 (-572, -588, 62), c 14, e 43 (-360, -297, 136), c 45, c 32, c 46, e 5 (-570, -315, 28), c 23, c 35],
          [e 38 (-629, -85, 29), c 21, c 39, c 35, e 9 (-476, -158, 112), e 24 (-208, -330, 182), c 26, c 45, c 11, e 34 (-322, 287, -540),
           c 37, e 43 (-651, -112, 15), c 45, e 0 (-457, -175, 91), e 30 (-568, -170, -11), c 32, c 44, c 45, e 24 (-407, -437, -30), e 38 (-644, -62, -94),
           c 38, c 6, e 8 (-559, -125, 37), c 36, e 44 (-551, -94, 139), c 8, c 0, e 34 (63, 795, -554), c 26, e 31 (-189, -324, 149),
           c 34, c 33, e 35 (-589, -95, 74), e 12 (-862, -378, -227), e 7 (-527, -153, 71), e 42 (-283, -241, 89), e 36 (-640, -86, 4), c 38, c 24, e 10 (-460, -139, 93),
           c 12, e 45 (-479, -157, 84), e 24 (-314, -387, 82), c 15, e 21 (-607, -341, -27), c 23, e 0 (-430, -211, 103), e 7 (-596, -80, -7), c 2, c 0,
           c 13, e 24 (-324, -294, 154), c 26, e 19 (-680, -43, -35), c 7, c 37, e 36 (-402, -210, 110), c 38, e 5 (-549, -127, 43), c 7],
          [c 22, e 27 (-617, -116, -1), c 15, e 19 (-654, -271, -25), c 4, c 20, e 29 (-214, -74, -15), c 31, c 6, e 12 (-552, 3, -432),
           c 31, c 14, e 25 (-492, -184, 11), c 27, e 18 (-482, -331, 26), c 7, e 29 (-397, -76, -182), e 7 (-518, -275, 20), e 17 (-615, -216, -11), c 19,
           e 25 (-644, -105, -16), c 27, e 0 (-417, -208, 114), c 0, e 0 (-357, -250, 150), e 20 (-410, -332, 58), e 24 (-403, -241, 120), e 32 (-280, -291, 121), e 4 (-618, -158, 29), e 12 (-611, -220, 28),
           e 44 (-384, -183, 89), e 24 (-108, -311, 72), c 26, c 28, e 16 (-482, -103, -155), e 14 (-620, -59, -39), c 45, c 39, e 1 (-225, -293, 133), c 3,
           e 26 (-78, -289, 81), c 28, e 6 (-680, -35, -28), e 35 (-232, -321, 211), c 37, e 46 (-531, -159, -1), e 10 (-481, -194, 47), e 2 (-338, -333, 163), c 4, e 29 (-303, -283, 136),
           c 31, e 38 (-279, -269, 97), c 48, e 16 (-613, -23, -53), c 18, c 40, e 21 (-505, -155, 73), e 15 (-626, -151, 53), c 17, c 4],
          [c 22, c 36, c 17, e 8 (-469, -145, 95), e 47 (-517, -124, 114), e 11 (-541, -231, 12), c 26, c 24, c 46, e 27 (-263, -265, 143),
           e 18 (-416, 48, -220), c 20, e 4 (-690, -96, -37), c 6, c 29, e 30 (-531, 132, 444), c 14, e 21 (-650, -61, 19), c 14, e 12 (-1282, -1932, -458),
           c 14, c 4, e 22 (-564, -278, 13), e 6 (-564, -139, 44), c 12, e 33 (-294, -198, 234), c 35, e 37 (-539, -98, -48), e 10 (-504, -467, -118), c 12,
           e 0 (-297, -251, 153), c 2, c 31, e 22 (-636, -262, -46), c 15, c 12, e 41 (-378, -204, 122), e 0 (-355, -238, 161), e 17 (-496, -161, 126), c 37,
           c 26, e 10 (-449, -170, 104), e 14 (-612, -276, 36), e 5 (-674, 143, -170), c 7, e 8 (-538, -135, 105), c 10, e 48 (-506, -138, 81), c 7, c 20,
           e 16 (-438, -48, -155), e 35 (-345, -108, 193), c 37, c 18, e 39 (-392, -244, 116), c 49, e 0 (-438, -248, 119), e 37 (-677, -45, -154), c 10, e 48 (-529, -105, 68)],
          [e 27 (-329, -250, 151), e 9 (-489, -155, 109), e 16 (-538, -81, -44), c 18, c 0, e 35 (-320, -218, 143), c 47, e 51 (-476, -196, 73), c 19, c 50,
           e 47 (-613, -99, 82), e 49 (-564, -102, 80), c 24, c 21, e 0 (-433, -210, 125), c 2, e 31 (-318, -260, 149), c 33, c 47, e 22 (-342, -495, 222),
           c 0, e 26 (-492, -157, 85), c 10, e 16 (-538, -138, 91), c 11, e 44 (-608, -140, 23), c 46, e 42 (-403, -191, 92), c 44, c 20,
           e 3 (-594, -178, 22), e 6 (-534, -146, 90), c 8, c 48, e 46 (-588, -94, 86), e 37 (-581, -109, 88), c 39, e 17 (-589, -102, 60), e 41 (-420, -246, 135), c 43,
           e 21 (-577, -203, 0), e 1 (-328, -293, 163), c 3, c 48, e 48 (-536, -135, 86), c 50, e 30 (-650, -133, 7), c 32, c 3, e 9 (-456, -394, 36),
           e 47 (-603, -115, 56), e 12 (-571, -141, 68), c 14, c 51, e 29 (-466, 198, 211), c 40, e 38 (-682, -28, -364), c 40, e 18 (-607, -96, 31), c 20],
          [c 25, e 39 (-481, -150, 101), c 41, e 38 (-637, -71, -136), e 49 (-470, -171, 101), c 51, e 30 (-719, -109, 77), c 32, c 38, c 11,
           e 9 (-433, -281, 76), c 17, c 19, e 45 (-607, -92, 84), c 11, e 33 (-411, -143, 90), e 11 (-1269, -815, -308), c 28, c 7, c 25,
           e 45 (-511, -133, 89), c 10, c 32, e 5 (-544, -72, 19), c 13, e 12 (-413, 78, -165), e 26 (-674, -134, 46), e 30 (-285, -202, 77), c 32, c 45,
           e 21 (-302, -232, 120), c 23, c 26, c 40, e 20 (-361, -305, 149), e 28 (-413, -191, 108), c 33, e 13 (-379, -193, 68), c 15, c 19,
           e 26 (-524, -189, 41), c 28, e 32 (-569, -116, -76), c 34, e 3 (-624, -262, 22), c 3, e 29 (-324, -254, 136), c 31, e 20 (-227, -229, 143), c 22,
           c 2, e 25 (-630, -140, 40), c 21, e 23 (-666, -7, 20), c 3, e 33 (-525, -132, 84), e 43 (-472, -179, 98), e 23 (-628, -59, 21), c 25, e 26 (-448, -171, 84)],
          [e 43 (-562, -103, 65), c 45, e 38 (-390, -197, 160), c 40, c 46, e 2 (-988, 39, -82), c 4, e 0 (-328, -241, 140), e 17 (-524, -244, 19), c 19,
           e 41 (-552, -136, 10), c 43, e 31 (-300, -226, 111), c 17, c 28, e 7 (-443, -171, 105), e 41 (-472, -180, -6), c 37, c 40, e 17 (-602, -104, 23),
           e 8 (-401, -334, 2), c 10, c 10, c 16, e 25 (-765, -410, -75), e 2 (-367, -253, 150), c 33, e 8 (-464, -153, 107), c 29, c 27,
           c 8, e 1 (-315, -254, 142), e 19 (-281, -286, 201), c 21, e 34 (-468, -160, 103), c 36, e 6 (-788, -108, -73), e 29 (-456, -159, 75), c 29, c 6,
           e 11 (-921, -506, 289), c 13, e 13 (-457, -106, 35), e 29 (-376, -156, 177), c 31, e 19 (-576, -136, 9), e 22 (-336, -220, 109), c 24, e 0 (-354, -222, 139), c 2,
           e 44 (-568, -85, 72), e 5 (-1003, -53, -54), c 7, e 38 (-404, -137, 301), c 40, c 19, e 19 (-574, -157, 1), c 5, e 29 (-446, -159, 85), c 44],
          [e 11 (-741, -352, 189), c 13, e 31 (-341, -234, 142), c 11, c 17, e 7 (-512, -139, 122), c 9, e 4 (-590, -152, 35), e 25 (-737, -173, -28), c 41,
           e 17 (-582, -118, 22), e 15 (-447, -187, 128), c 17, e 11 (-590, -245, 99), e 30 (-546, -266, 44), c 32, e 38 (-568, -126, 97), c 40, c 47, e 44 (-600, -123, 65),
           e 19 (-578, -129, 8), e 35 (-241, -266, -62), e 20 (-504, -213, 54)]
        ] ++
        [
          [c 22, e 25 (-453, -216, 99), e 26 (-483, -110, 80), c 28, c 13, e 2 (-325, -275, 162), c 4, c 37, e 41 (-386, -242, 102), c 14,
           e 24 (-473, -165, 91), c 31, c 30, e 6 (-725, -51, -26), e 0 (-352, -203, 121), c 2, e 20 (524, -950, 1218), c 22, c 24, e 11 (-423, -239, 57),
           e 12 (-452, -263, 125), c 14, c 4, e 13 (-552, -146, 66), e 29 (-637, -193, -14), c 31, c 45, e 3 (-492, -210, 75), e 1 (-296, -286, 110), c 3,
           c 3, e 33 (-362, -222, 135), c 13, e 14 (-399, -36, -76), c 16, e 23 (-443, -179, 113), c 25, c 30, c 5, e 15 (-550, -123, 72),
           c 17, c 44, e 8 (-448, -167, 120), c 10, e 28 (-550, -178, 41), e 0 (-412, -220, 104), c 0, e 32 (-350, -220, 85), c 34, e 44 (-507, -105, 65),
           c 46, c 8, e 41 (-470, -168, 53), e 9 (-447, -243, 71), c 34, c 34, e 32 (-358, -244, 114), c 43, c 3, e 14 (-532, -119, 72)],
          [c 16, e 16 (-580, -106, 36), e 42 (-506, -152, 52), e 30 (-411, -91, 100), c 32, e 11 (-521, -143, 51), c 31, e 44 (-583, 65, 54), e 18 (-569, -132, 5), c 20,
           c 17, e 16 (-561, -108, 59), e 31 (-170, 234, 716), c 41, e 2 (-557, -179, 52), c 4, c 33, e 7 (-441, -178, 91), c 9, e 39 (-418, -163, 134),
           c 41, e 27 (-540, 244, 139), e 5 (-542, -94, 51), e 32 (-515, -159, 56), e 0 (-358, -213, 124), c 2, c 28, e 18 (-535, -116, 77), c 14, c 30,
           e 36 (-508, -136, 36), c 38, e 22 (-258, -199, 151), c 24, c 24, c 17, e 12 (-529, -153, 66), c 14, e 21 (-459, -308, 179), c 45,
           e 3 (-835, -275, -299), c 5, e 31 (-394, -121, 191), c 18, e 37 (-487, -150, 109), e 11 (-664, -214, 17), c 13, c 20, e 25 (-896, -130, -22), c 27,
           e 16 (-549, -118, 103), c 18, c 11, e 15 (-539, -117, 89), c 27, e 6 (-536, -132, 86), c 8, e 15 (-531, -120, 82), e 3 (-592, -140, -9), e 46 (-459, -196, 94)],
          [e 2 (-567, -190, 76), c 4, c 42, c 16, c 20, e 38 (-417, -197, 143), c 11, c 17, c 6, e 32 (-484, -145, 104),
           c 34, e 31 (-562, -147, 96), e 38 (-439, -170, 122), e 10 (-595, -182, 46), e 15 (-552, -113, 92), c 17, e 43 (-571, -18, 61), e 9 (-639, -256, -64), c 11, c 39,
           e 18 (-399, -678, 510), c 45, c 18, c 28, e 13 (-422, -188, 128), c 15, c 5, e 13 (-503, -179, 95), c 35, e 17 (73, -701, 474),
           e 36 (-403, -239, 137), c 19, c 41, c 37, e 14 (-501, -148, 77), e 12 (-409, -132, 76), e 29 (-379, -241, 106), c 31, e 39 (-447, -165, 99), e 14 (-458, -179, 106),
           e 2 (-394, -301, 175), e 12 (-465, -114, 54), c 14, e 46 (-452, -212, 89), e 11 (-833, -259, 176), c 13, e 18 (-547, -114, 84), c 20, c 46, e 45 (-529, -90, 101),
           e 46 (-485, -185, 75), c 48, c 37, c 2, e 33 (-429, -127, 61), e 23 (-456, -200, 111), e 44 (-710, 82, 146), e 32 (-354, -218, 76), c 23, c 25],
          [c 19, e 37 (-419, -238, 143), e 34 (-559, -130, 62), c 10, c 33, e 5 (-521, -138, 80), c 7, e 4 (-601, -122, -8), e 11 (-644, -192, 113), c 4,
           e 8 (-452, -179, 58), e 13 (-443, -113, 44), e 30 (-396, -168, 140), e 24 (-489, -82, 50), c 26, c 48, e 39 (-417, -199, 84), c 30, e 45 (-566, -122, 53), c 47,
           e 48 (-487, -160, 69), c 48, e 18 (-503, -150, 76), e 45 (-431, -151, 100), e 35 (-479, -134, 58), c 37, c 20, c 33, e 46 (-559, -76, 69), c 48,
           c 8, e 23 (-495, -99, 58), e 3 (-717, 68, -407), c 5, c 5, e 0 (-353, -246, 104), e 33 (-436, -137, 50), c 49, c 42, e 21 (-66, -278, 14),
           c 23, e 12 (-440, -143, 45), c 14, e 41 (-424, -207, 137), c 30, c 26, e 22 (-266, -241, 67), c 10, e 38 (-391, -260, 43), c 40,
           c 2, c 12, e 15 (-498, -132, 101), e 16 (-532, -122, 68), c 18, e 7 (-258, -709, -160), e 16 (-503, -141, 86), c 22, c 33, e 39 (-416, -188, 145)],
          [c 37, e 12 (-404, -160, 110), c 14, c 40, e 20 (-34, -538, 269), c 22, c 40, c 39, c 18, c 30,
           e 29 (-440, -138, 49), e 36 (-403, -239, 88), c 31, c 35, e 10 (-492, -119, 52), c 12, e 37 (-496, -166, 27), c 39, c 24, e 13 (-433, -174, 105),
           c 9, e 1 (-393, -284, 123), c 15, e 5 (-569, -92, -39), e 33 (-477, -159, 101), c 14, c 16, e 0 (-402, -229, 102), e 8 (-514, -138, 94), e 23 (-503, -143, 67),
           e 10 (-466, -165, 79), e 28 (-382, -151, 95), c 30, e 17 (-480, -181, 140), c 19, c 0, c 3, e 24 (-187, 662, 476), e 35 (-460, -177, 88), c 37,
           c 24, e 16 (-483, -165, 134), e 25 (-548, 339, 14), e 17 (-480, -177, 116), e 7 (-474, -165, 111), c 9, e 34 (-504, -158, 142), c 36, e 9 (-390, -302, 25), c 11,
           c 19, e 18 (-522, -135, 72), c 11, e 23 (-470, -173, 88), c 15, c 4, e 18 (-307, -340, 132), c 25, e 4 (-569, -94, 3), c 6],
          [e 4 (-575, -118, -5), c 6, e 2 (-558, -241, -23), e 13 (-450, -162, 50), c 15, e 38 (-449, -211, 84), c 35, e 10 (-305, -459, 25), c 26, e 7 (-496, -154, 100),
           c 5, e 19 (-556, -129, 41), e 7 (-462, -170, 98), c 9, c 14, c 28, e 29 (-353, -237, 84), e 19 (-555, -144, 37), c 38, c 4,
           e 30 (-193, -32, -24), c 8, e 22 (-283, -270, 93), e 25 (-461, -8, 45), e 11 (-465, -141, 48), c 22, e 16 (-571, -104, 40), c 18, e 43 (-481, -79, 73), c 45,
           e 36 (-501, -147, 106), c 22, e 0 (-383, -233, 98), c 19, c 26, e 13 (-451, -157, 45), e 17 (-501, -140, 68), c 36, e 39 (-443, -210, 141), e 11 (-536, -196, 94),
           c 42, e 3 (-514, -269, 107), c 21, e 10 (-690, -764, 1197), c 12, c 17, c 37, e 34 (-459, -146, 63), e 40 (-422, -173, 154), e 16 (-446, -172, 105),
           e 40 (-454, -217, 97), c 3, e 28 (-644, -146, 34), c 44, e 38 (-476, -157, 108), e 24 (-434, -199, 105), c 26, c 11, e 17 (-496, -155, 81), c 19],
          [e 15 (-462, -172, 128), c 14, c 21, c 33, e 19 (-562, -140, 37), e 13 (-451, -167, 66), e 42 (-401, -161, 148), c 44, c 22, e 6 (-487, -158, 75),
           c 16, e 38 (-450, -216, 68), c 40, e 10 (-356, -486, 405), c 15, e 40 (-434, -215, 108), c 12, e 19 (-574, -113, 37), e 12 (-499, -126, 58), c 14,
           c 16, e 21 (-268, -234, 86), c 23, e 0 (-407, -241, 83), c 0, e 20 (-451, -272, 82), c 4, c 21, e 6 (-465, -188, 93), c 20,
           e 11 (-491, -247, 191), e 27 (-497, -153, 57), e 0 (-364, -222, 107), c 2, e 34 (-529, -135, 63), c 8, e 37 (-456, -196, 57), c 39, e 44 (-511, -152, 13), c 44,
           e 19 (-504, -200, 23), c 36, e 33 (-231, -54, 162), c 33, e 42 (-435, -180, 125), e 24 (-509, 92, -52), c 32, e 34 (-527, -155, 60), c 36, c 39,
           e 15 (-480, -180, 129), e 9 (-216, -459, 25), c 28, e 12 (-529, -174, 71), c 14, c 0, e 4 (-508, -145, 85), c 42, c 28, e 44 (-516, -112, 104)],
          [e 16 (-466, -163, 104), c 4, e 5 (-508, -199, 58), c 7, c 39, e 20 (-559, -90, 45), e 1 (-528, -308, 156), c 3, c 15, c 17,
           c 18, e 23 (-457, -184, 91), e 36 (-461, -170, 83), e 33 (-497, -155, 67), e 16 (-504, -143, 63), c 18, e 29 (-378, -188, 112), e 40 (-449, -214, 73), c 1, e 13 (-463, -168, 89),
           c 9, c 41, e 6 (-445, -201, 80), e 16 (-511, -187, 88), e 13 (-446, -165, 68), c 49, c 8, e 26 (-507, -93, 58), e 23 (-414, -175, 116), c 25,
           e 43 (-438, -168, 128), c 45, e 35 (-472, -152, 84), c 37, e 36 (-495, -146, 42), c 38, c 39, e 8 (-479, -318, 165), c 10, e 7 (-406, -268, 74),
           e 6 (-424, -194, 82), c 8, c 9, e 19 (-563, -111, 34), e 2 (-513, -141, 81), c 4, c 45, c 12, c 14, e 32 (-341, -205, 93),
           e 38 (-500, -157, 111), e 47 (-489, -152, 79), c 25, e 30 (-388, -225, 104), c 32, c 33, e 40 (-446, -213, 92), c 42, e 24 (-479, -156, 83), e 3 (-503, -157, 77)],
          [c 5, e 34 (-639, 196, -329), e 38 (-543, -166, 76), c 41, c 19, e 7 (-532, -534, -237), c 9, e 18 (-556, -154, 0), e 27 (-583, -179, 49), c 29,
           e 45 (-526, -156, 46), c 34, e 13 (-475, -170, 95), c 38, e 20 (-371, -264, 80), c 22, e 46 (-516, -146, 81), c 34, c 15, e 23 (-446, -175, 98),
           e 14 (-512, -149, 76), c 16, e 45 (-529, -146, 83), e 36 (-540, -174, 77), c 38, e 35 (-486, -152, 38), e 39 (-470, -160, 97), c 50, e 14 (-497, -172, 99), c 48,
           e 11 (-470, -130, 25), c 13, e 42 (-473, -177, 61), e 37 (-522, -142, 65), c 39, c 39, e 4 (-509, -171, 91), c 18, e 38 (-534, -167, 89), e 34 (-400, 5, 11),
           c 36, c 36, e 13 (-459, -142, 17), c 6, c 39, e 32 (-290, -16, 142), c 34, c 24, e 0 (-507, -271, 98), c 2,
           c 22, e 17 (-501, -125, 44), c 19, e 10 (-500, -137, 55), e 15 (-464, -167, 94), e 24 (-394, -174, 116), c 26, e 8 (-490, -292, 118), e 37 (-506, -145, 49), e 35 (-430, -151, 69)],
          [c 37, c 44, e 19 (-513, -181, 101), c 14, c 13, c 19, e 3 (-503, -151, 77), c 11, c 40, e 36 (-517, -127, 46),
           c 38, c 16, c 30, e 20 (-482, -246, 61), c 34, e 38 (-475, -191, 61), c 6, e 22 (-364, -205, 64), e 12 (-454, -175, 62), e 11 (-412, -102, 72),
           c 13, e 32 (-345, -107, 121), c 23, e 36 (-524, -164, 115), c 38, e 44 (-526, -142, 80), c 46, c 44, c 45, c 14,
           c 30, e 25 (-522, -79, 26), c 34, e 38 (-465, -203, 78), e 14 (-466, -169, 104), e 29 (-582, -157, 44), c 31, e 18 (-541, -113, 67), e 25 (-459, -193, 101), c 27,
           e 13 (-401, -137, 23), c 15, c 39, c 16, e 2 (-519, -124, 50), c 4, e 1 (-510, -229, 78), c 5, e 18 (-539, -132, 33), c 20,
           c 13, c 19, c 21, e 9 (-564, -246, 178), e 2 (-604, -150, -150), e 21 (-405, -250, 45), c 4, c 28, e 5 (-464, -171, 97), e 44 (-416, -201, 98)],
          [c 12, e 13 (-425, -119, 55), c 1, e 1 (-429, -324, 150), e 30 (-476, -140, 64), c 23, c 1, c 12, e 41 (-463, -198, 84), c 43,
           e 18 (-520, -188, 34), c 28, e 33 (-516, -174, 107), e 37 (-414, -193, 108), c 39, e 21 (-301, -155, 71), c 23, c 18, e 38 (-451, -164, 99), c 32,
           e 3 (-484, -164, 90), c 5, e 27 (-441, -144, 85), c 23, e 27 (-400, -101, 126), e 22 (-482, -148, 76), c 39, c 30, e 18 (-518, -205, 58), e 42 (-484, -163, 90),
           c 28, e 5 (-453, -231, -1), c 7, e 32 (-521, -151, 78), c 34, c 26, e 0 (-373, -208, 101), c 0, e 25 (-908, 165, 119), e 13 (-434, -172, 90),
           c 15, e 27 (-535, -168, 68), e 35 (-464, -158, 91), c 20, e 39 (-484, -162, 65), e 40 (-516, -163, 67), c 36, e 40 (-539, -126, 68), c 42, e 14 (-455, -195, 108),
           c 27, e 31 (-502, -139, -10), c 33, e 16 (-505, -151, 74), c 43, e 27 (-664, 92, 117), e 0 (-431, -281, 77), c 2, c 27, c 43],
          [e 38 (-428, -176, 100), c 9, e 30 (-425, -154, 66), e 10 (-494, -136, 47), e 9 (-577, -228, 160), c 11, e 24 (-471, -152, 86), c 27, c 6, e 20 (-433, -237, 50),
           e 14 (-513, -171, 76), c 16, e 15 (-500, -147, 72), c 17, c 33, e 43 (-474, -159, 91), c 45, e 2 (-544, -131, 47), c 4, c 40,
           e 0 (-835, -544, -196), c 2, e 24 (-470, -171, 91), c 13, c 4, e 4 (-429, -677, -524), c 19, c 14, c 2, e 25 (-511, -164, 72),
           e 22 (-493, -7, 26), c 24, c 5, e 38 (-528, -135, 65), c 21, c 39, c 13, c 16, e 34 (-486, -157, 59), c 6,
           e 11 (-527, -112, 75), c 13, c 39, e 30 (-456, -225, 93), c 8, e 26 (-514, -152, 93), c 5, c 33, e 0 (-535, -289, 17), c 26,
           c 2, e 0 (-530, -334, 32), e 29 (-470, -197, 77), e 23 (-414, -172, 81), e 13 (-326, -359, 142), e 8 (-365, -144, 38), c 8, e 11 (-541, -206, 8), c 13, e 34 (-438, -193, 101)],
          [e 20 (-544, -135, 68), e 31 (-479, -169, 68), c 13, c 32, c 19, c 28, e 23 (-389, -218, 96), e 29 (-451, -156, 106), c 29, e 36 (-511, -169, 47),
           c 38, e 35 (-442, -145, 104), c 33, c 23, e 31 (-451, -213, 100), e 37 (-518, -150, 88), e 14 (-430, -190, 95), c 40, e 22 (-357, -208, 175), c 24,
           e 4 (-477, -385, -194), e 13 (-428, -326, -11), c 15, e 0 (-444, -275, 83), c 2, e 22 (-466, -132, 66), c 24, e 20 (-707, -353, 132), c 22, c 36,
           e 14 (-306, -223, 92), c 23, e 3 (-536, -117, 63), e 2 (-541, -175, 48), e 38 (-461, -169, 65), c 40, e 36 (-450, -202, 109), c 18, c 28, e 15 (-552, -226, 24),
           e 23 (-777, -367, 82), c 15, c 34, c 2, e 17 (-464, -174, 96), c 19, c 35, e 30 (-457, -158, 99), e 25 (-417, -217, 88), c 27,
           c 7, e 17 (-475, -132, 94), c 19, e 14 (-377, -205, 86), c 16, e 22 (-529, -181, 56), e 12 (-496, -266, 12), c 14, c 16, e 33 (-432, -187, 139)],
          [c 35, c 35, c 21, c 3, e 6 (-513, -162, 76), c 28, e 26 (-508, -146, 45), e 17 (-395, -8, -47), e 33 (-422, -204, 129), e 38 (-496, -119, 95),
           c 19, e 6 (-558, -300, 47), c 20, e 1 (-543, -170, 34), c 40, e 22 (-396, -154, 74), c 24, c 3, e 8 (-414, -118, 67), c 10,
           e 0 (-412, -259, 86), c 7, e 29 (-455, -154, 91), e 22 (265, 236, 389), e 32 (-475, -205, 103), e 11 (-478, -163, 94), e 0 (-407, -206, 92), c 0, c 16, e 28 (-466, -138, 483),
           c 24, c 22, e 2 (-533, -186, 39), c 35, e 22 (-342, -75, 150), c 35, e 7 (-527, -292, 1), c 4, c 8, e 38 (-485, -119, 99),
           c 40, e 6 (-495, -309, -8), e 21 (-560, -176, -2), c 28, e 27 (-406, -126, 69), c 25, e 31 (-448, -169, 245), e 7 (-546, -310, -3), e 35 (-511, -190, 56), c 9,
           e 33 (-458, -154, 75), c 35, c 33, e 11 (-434, -160, 86), c 32, e 18 (-404, -205, 90), e 38 (-462, -157, 59), c 32, e 41 (-540, -102, 93), c 23],
          [e 32 (-460, -158, 70), c 34, e 28 (-504, -150, 31), c 30, c 27, c 18, c 21, e 21 (-563, -180, 43), e 22 (-419, -134, 95), c 24,
           c 36, e 10 (-415, -111, 71), e 5 (-458, -191, 45), c 7, e 7 (-586, -176, 149), c 9, e 35 (-444, -155, 95), c 34, e 21 (-490, -5, -15), c 39,
           c 1, e 24 (-369, -108, 199), c 26, e 33 (-481, -214, 78), c 9, e 18 (-465, -158, 97), e 26 (-408, -173, 71), c 34, e 25 (-467, -245, 50), c 27,
           e 17 (-396, -206, 69), c 23, e 36 (-453, -173, 49), c 38, c 17, e 18 (-464, -173, 93), e 34 (-451, -198, 157), c 36, e 39 (-483, -139, 91), e 9 (-415, -142, -34),
           c 11, e 11 (-437, -177, 84), c 32, e 23 (-603, -70, 10), e 34 (-478, -185, 47), c 22, e 20 (-452, -127, 122), c 22, e 8 (-477, -152, 64), c 8,
           e 30 (-504, -151, 157), e 18 (-447, -188, 85), e 19 (-440, -198, 63), c 21, c 23, e 35 (-489, -193, 63), e 44 (-459, -204, 61), c 46, e 12 (-473, -204, 88), e 30 (-432, -135, 29)],
          [c 39, e 38 (-488, -204, 87), c 30, e 32 (-444, -143, 125), c 34, e 5 (-504, -239, 7), c 41, e 11 (-403, -152, 5), e 0 (-420, -229, 73), c 37,
           e 14 (-434, -174, 85), c 16, c 17, e 42 (-516, -128, 101), c 23, c 0, c 42, e 23 (-488, -70, 37), c 11, c 7,
           c 42, e 13 (-468, -187, 107), c 15, c 33, e 40 (-481, -155, 81), e 12 (-476, -201, 107), c 14, e 41 (-470, -168, 95), c 40, e 39 (-481, -142, 80),
           e 39 (-515, -141, 93), c 21, c 11, e 6 (-565, -238, 154), e 27 (-420, -149, 67), c 29, e 5 (-498, -244, -1), e 13 (-435, -183, 81), c 15, e 40 (-481, -104, 40),
           c 42, c 42, c 39, e 32 (-448, -162, 94), e 24 (-455, -174, 60), c 26, c 36, e 12 (-401, -131, 20), c 7, e 21 (-458, -92, 73),
           c 23, c 32, e 36 (-475, -175, 60), c 11, c 10, e 37 (-491, -122, 70), e 18 (-468, -179, 82), c 20, e 40 (-475, -186, 79), e 28 (-506, -156, 97)],
          [e 13 (-484, -163, 80), e 39 (-510, -139, 80), c 31, e 41 (-483, -134, 68), c 43, e 17 (-429, -325, -30), e 10 (-406, -133, 41), c 12, e 30 (-491, -156, 87), c 32,
           e 5 (-488, -216, -48), c 7, e 9 (-474, -129, 52), e 20 (-408, -205, 88), c 22, c 11, c 15, e 15 (-511, -176, 50), c 39, e 29 (-461, -149, 53),
           c 8, c 16, e 4 (-459, -177, 95), c 6, c 40, e 32 (-472, -195, 71), c 34, e 0 (-438, -247, 82), c 0, c 37,
           e 34 (-447, -177, 68), c 4, e 20 (-565, -124, 83), c 16, e 38 (-473, -137, 67), e 33 (-445, -183, 109), e 30 (-475, -177, 64), c 32, e 36 (-503, -173, 57), c 38,
           e 27 (-507, -144, 59), e 26 (-434, -156, 55), e 44 (-439, -213, 62), c 46, c 19, c 42, e 41 (-482, -173, 75), e 19 (-506, -174, 54), c 21, c 1,
           e 7 (-250, -25, -328), c 43, e 1 (-516, -180, 51), e 22 (-433, -178, 79), c 36, e 39 (-505, -158, 61), c 10, c 28, e 35 (-457, -178, 48), c 1],
          [e 26 (-510, -136, 22), c 29, e 16 (-457, -131, 83), e 6 (-441, -125, -3), e 5 (-510, -180, 107), c 7, c 8, e 6 (-449, -137, 36), c 8, c 28,
           e 28 (-469, -169, 122), c 30, e 23 (-462, -209, 59), c 25, c 5, c 7, e 10 (-528, -124, 72), c 35, e 3 (-483, -192, 14), c 13,
           c 17, e 12 (-498, -186, 47), c 25, c 34, e 7 (-412, -165, 63), e 4 (-537, -264, 111), c 6, e 29 (-452, -160, 81), c 20, c 34,
           e 19 (-466, -170, 61), c 37, e 24 (-418, -195, 48), e 15 (-380, -247, 9), c 17, e 27 (-480, -123, 14), c 15, e 36 (-520, -115, 86), c 20, e 16 (-489, -105, 106),
           c 18, e 12 (-550, -121, 81), c 14, c 29, e 18 (-554, -127, 87), e 23 (-406, -216, 34), e 19 (-505, -147, 72), e 34 (-457, -202, 82), c 26, e 38 (-516, -110, 88),
           c 33, e 4 (-537, -331, 40), e 0 (-542, -231, 30), c 0, e 12 (-497, -137, 69), e 26 (-417, -216, 36), c 6, c 19, e 39 (-489, -115, 79), c 41],
          [c 13, e 22 (-396, -1391, 870), e 20 (-489, -195, -133), c 1, e 36 (-484, -191, -22), e 14 (-413, -214, 57), e 19 (-527, -188, -134), e 4 (-499, -193, 58), c 6, c 44,
           e 8 (-475, -176, 126), c 10, c 28, e 28 (-396, 52, 210), c 28, e 12 (-478, -230, 21), c 14, e 36 (-427, -157, 97), c 38, e 2 (-469, -183, 59),
           c 22, e 39 (-518, -116, 101), e 31 (-492, -164, 69), c 15, c 30, e 22 (-416, -159, 68), c 24, c 9, e 15 (-507, -50, 92), e 36 (-495, -189, 44),
           c 38, e 34 (-444, -215, 61), c 36, e 30 (-497, -169, 114), e 2 (-462, -185, 72), e 17 (-929, -204, 507), c 19, e 0 (-558, -197, 50), e 12 (-524, -94, 87), c 14,
           e 41 (-540, -136, 54), c 20, e 14 (-528, -143, 85), c 41, c 14, c 36, c 23, e 2 (-485, -139, 104), c 4, e 17 (-483, -117, 85),
           e 3 (-472, -164, 93), e 22 (-489, -178, -20), c 24, e 43 (-540, 322, -94), e 15 (-506, -198, 42), e 8 (-503, -240, 53), e 23 (-523, -171, 104), c 25, e 30 (75, 160, 398), e 9 (-474, -167, 74)],
          [c 11, e 14 (-514, -138, 64), c 14, e 2 (-512, -118, 98), c 47, e 37 (-454, -149, 91), c 39, e 8 (-491, -223, 31), c 10, e 17 (-506, -206, 63),
           c 19, e 1 (-559, -135, 44), c 3, c 36, c 1, e 4 (-448, -160, 96), c 6, c 32, c 45, c 7,
           e 32 (-526, -144, 74), e 34 (-481, -161, 104), e 30 (-288, -77, 151), e 2 (-509, -120, 71), c 4, e 32 (-490, -156, 42), c 34, c 35, c 4, e 27 (-352, -181, 53),
           e 2 (-510, -123, 71), e 11 (-504, -204, 105), c 13, e 13 (-525, -141, 52), e 1 (-553, -126, 57), c 3, e 36 (-525, -150, 90), e 49 (-426, -217, 51), c 51, c 1,
           c 30, c 34, e 36 (-444, -142, 76), e 10 (-412, -179, 64), c 46, c 3, e 8 (-375, -139, 74), c 2, e 23 (-498, -157, 53), c 9,
           c 20, e 6 (-194, 61, 29), c 8, e 38 (-455, -198, 64), c 37, e 19 (-453, 176, 167), e 42 (-520, -144, 65), c 44, c 19, e 39 (-419, -156, 115)],
          [c 20, c 34, e 23 (-388, -289, 6), e 39 (-397, -151, 66), c 41, e 21 (-426, -398, -304), c 23, e 13 (-534, -126, 69), c 15, e 26 (-449, -231, 94),
           c 23, e 21 (-492, -167, 37), e 2 (-337, -354, -163), c 4, c 12, e 44 (-460, -149, 74), c 14, e 0 (-518, -214, 31), c 0, c 24,
           c 42, c 19, e 8 (-409, -185, 58), c 10, e 10 (-475, -153, 75), c 12, c 8, c 11, e 26 (-469, -167, 36), c 28,
           e 30 (-427, -142, 85), e 18 (-365, -460, -241), e 7 (-214, 178, -184), c 32, e 22 (-411, -182, 63), c 27, e 27 (-381, -136, 45), c 27, e 15 (-434, 15, 129), c 29,
           c 17, e 15 (-430, 37, 107), c 17, e 4 (-509, -206, 62), c 6, e 21 (-314, -189, -168), c 23, e 39 (-503, -121, 94), e 20 (236, 50, -574), c 22,
           e 9 (-465, -183, 87), e 25 (-424, -211, 38), c 27, e 34 (-430, -182, 111), c 36, e 27 (-372, -185, 82), c 41, e 34 (-473, -196, 64), c 36, c 29],
          [e 31 (-418, -134, 73), c 33, e 2 (-395, -270, -62), c 5, e 3 (-195, -599, 884), c 5, e 22 (-39, -108, -281), c 11, e 0 (-590, -549, 476), c 0,
           e 40 (-475, -121, 59), c 42, e 12 (-523, -158, 59), e 30 (-513, -149, 103), c 32, c 8, c 33, c 31, c 21, e 7 (-104, -88, -84),
           e 10 (-489, -194, 85), e 17 (-470, -89, 69), c 25, c 7, e 36 (-512, -159, 62), c 22, c 27, e 31 (-428, -171, 59), c 33, e 2 (-457, -159, 92),
           c 34, e 9 (-446, -179, 89), c 11, e 23 (-347, -171, -54), e 19 (-552, -186, 157), c 21, e 15 (-386, -243, 5), c 17, c 37, c 2,
           e 7 (-416, -214, -6), c 9, e 31 (-438, -184, 103), e 24 (-443, -206, 71), e 0 (-546, -128, 21), c 2, c 22, e 0 (-299, -616, -102), c 19, e 5 (-444, -287, 165),
           e 22 (-403, -168, -13), c 24, e 16 (-575, -357, 160), c 25, e 32 (-469, -199, 73), c 35, e 37 (-545, -191, 111), e 8 (-392, -143, 15), c 38, c 17],
          [e 33 (-460, -205, 94), c 5, e 1 (-568, -160, -19), e 28 (-399, -167, 22), c 23, e 29 (-495, -161, 90), c 31, e 10 (-423, -178, -2), c 12, e 17 (-656, -358, 200),
           e 4 (-424, -213, 17), e 33 (-464, -183, 65), c 35, e 6 (205, -92, 60), c 0, e 40 (-486, -148, 95), c 42, c 29, c 5, e 41 (-398, -245, 43),
           c 43, e 7 (-478, -189, 69), c 9, e 27 (-411, -148, 24), c 29, e 40 (-473, -195, 76), e 23 (-338, -303, -138), e 2 (-489, -154, 82), e 9 (-437, -162, 52), e 25 (-482, -180, 37),
           c 39, c 19, e 10 (-379, -142, 85), c 12, e 19 (-483, -282, 86), e 17 (-693, -142, 147), c 19, c 2, e 39 (-509, -193, 27), c 16,
           c 38, e 22 (-496, -175, 86), c 24, e 28 (-421, -246, 55), e 16 (-605, -16, 241), e 35 (-465, -140, 99), e 0 (-506, -364, -44), c 8, c 0, c 45,
           e 19 (-425, -216, 48), e 7 (-464, -176, 47), c 9, e 22 (-437, -52, 24), e 13 (-474, -169, 86), c 23, c 36, c 42, e 4 (-335, -233, 26), e 20 (-408, -249, 30)],
          [c 22, c 31, c 14, e 10 (-421, -203, 1), c 12, e 35 (-460, -164, 80), e 22 (-445, -94, 72), c 24, e 35 (-450, -150, 89), c 35,
           e 36 (-464, -172, 70), e 29 (-451, -241, 63), c 31, c 36, e 33 (-473, -174, 64), e 38 (-462, -205, 71), c 38, e 13 (-459, -169, 97), c 15, c 16,
           e 43 (-465, -118, 78), c 20, e 39 (-460, -194, 29), c 43, e 22 (-504, -151, 107), e 3 (-454, -234, 38), c 5, e 3 (-447, -178, 46), e 18 (-1133, -303, -103), e 0 (-549, -265, 6),
           c 19, e 37 (-452, -179, 55), c 39, e 7 (-479, -420, 120), c 9, c 9, e 3 (-486, -166, 78), e 43 (-485, -192, 67), c 2, c 39,
           e 18 (-666, -289, 29), c 20, c 9, e 12 (-451, -191, 49), c 14, e 29 (-431, -224, 40), c 17, e 45 (-432, -221, 54), e 11 (-419, -166, 42), c 13,
           e 10 (-417, -198, 32), e 32 (-319, 10, 111), e 35 (-482, -166, 82), c 22, e 6 (-381, -239, -2), c 37, e 39 (-449, -207, 88), e 0 (-877, 495, -794), c 2, c 32],
          [c 2, e 40 (-445, -145, 31), c 42, c 39, e 37 (-455, -210, 75), e 26 (-427, -206, 61), c 28, c 5, e 18 (-433, -219, 51), e 7 (-491, -267, 129),
           c 33, c 40, c 31, e 40 (-506, -192, 79), c 42, e 28 (-455, -229, 65), e 18 (-846, -732, 335), c 20, e 12 (-396, -192, -58), e 30 (-436, -246, 43),
           e 22 (-451, -150, 87), c 19, e 41 (-437, -158, 40), c 32, e 16 (-466, -177, 95), c 43, e 34 (-371, -113, 56), c 42, e 21 (-456, -204, 71), e 42 (-410, -131, 37),
           c 44, e 31 (-437, -219, 62), c 16, e 1 (-589, 46, -174), c 13, c 27, e 41 (-456, -232, 89), c 33, e 6 (-165, -92, 110), e 22 (-458, -176, 54),
           c 24, e 19 (-706, -440, 176), e 12 (-392, -194, 35), e 42 (-468, -212, 65), c 44, e 33 (-463, -265, 41), c 35, c 42, e 51 (-891, -1066, 38), c 8,
           c 0, e 16 (-478, -107, 49), c 18, c 34, c 15, e 44 (-474, -215, 86), c 46, e 18 (-539, -399, 171), e 3 (-450, -177, 74), c 8],
          [e 13 (-442, -177, 68), c 15, c 13, e 30 (-445, -237, 49), c 19, c 47, e 31 (-404, -227, 64), c 33, e 2 (-449, -155, 93), c 4,
           c 23, e 27 (-427, -211, 59), e 46 (-435, -309, 89), c 31, e 19 (-470, -215, 96), c 21, e 17 (-522, -335, 143), c 19, e 7 (50, 549, 164), c 14,
           c 27, e 18 (-405, -205, 34), c 20, e 26 (-422, -196, 57), c 28, c 16, e 28 (-434, -242, 49), c 0, e 41 (-472, -198, 80), c 43,
           e 28 (-408, -249, 54), e 23 (-407, -186, 12), e 32 (-411, -106, 50), c 6, e 0 (-547, -177, 51), c 2, c 31, c 27, c 24, e 11 (-431, -194, 48),
           e 36 (-415, -167, 59), e 45 (-517, -636, 609), e 20 (35, 501, 409), c 35, e 8 (-433, -165, 67), c 23, e 18 (-467, -185, 89), c 20, c 12, e 25 (-466, -249, 66),
           c 27, c 31, e 3 (-417, -188, 15), c 5, e 7 (-476, -200, 65), c 9, c 27, e 22 (-458, -190, 12), c 24, e 33 (-407, -204, 75)]
        ] ++
        [
          [e 45 (-733, -130, 482), c 33, c 20, e 35 (-491, -186, 76), e 34 (-467, -173, 50), c 36, c 34, e 2 (-435, -186, 76), c 4, e 16 (-433, -221, 50),
           c 44, e 9 (-403, -185, 77), e 6 (-379, -282, 99), c 8, c 6, e 9 (-361, -174, 42), c 11, c 28, c 0, e 20 (-445, -88, 121),
           e 37 (-487, -108, 86), e 28 (-430, -134, 51), e 12 (-476, -130, 46), c 44, e 16 (-460, -262, 82), e 29 (-386, -181, 40), e 4 (-366, -372, -118), e 36 (-440, -206, 72), e 38 (-374, -148, 51), c 40,
           e 14 (-395, 180, 186), c 16, c 17, e 47 (-1353, 143, 770), c 37, e 2 (-431, -189, 40), e 43 (-467, -131, 76), c 23, e 13 (-444, -185, 85), c 4,
           e 7 (-454, -185, 47), c 9, c 20, c 43, e 39 (-526, -127, 80), e 19 (-458, -176, 86), c 21, e 16 (-479, -20, 137), c 40, e 39 (-522, -118, 212),
           c 41, e 11 (-414, -211, 38), c 13, c 11, e 8 (-390, -172, 92), c 10, c 47, e 20 (-454, -149, 84), c 22, c 4],
          [c 29, e 2 (-432, -211, 37), c 4, c 24, c 14, e 0 (-500, -168, 70), e 15 (-530, -120, 106), e 18 (-448, -193, 21), c 20, e 24 (-236, 36, -90),
           c 36, c 15, e 14 (-534, -147, 132), c 16, e 34 (-455, -176, 41), e 25 (-405, -187, 49), c 0, e 32 (-439, -210, 66), c 34, e 39 (-465, -137, 82),
           c 41, c 22, c 23, c 36, e 21 (-441, -142, 31), c 23, c 20, c 15, e 18 (-465, -117, 106), e 39 (-741, -4, 455),
           e 34 (-444, -70, 117), c 36, e 17 (-467, -171, 76), c 19, e 25 (-332, -43, -1), c 42, e 23 (-396, -219, 70), c 25, c 2, e 2 (-203, -384, 206),
           e 8 (-367, -175, 47), c 4, c 4, e 28 (-461, -186, 59), e 11 (-478, -150, 66), c 13, c 10, c 8, c 22, e 20 (-368, -281, 120),
           e 29 (-403, -147, 69), c 31, e 30 (-440, -158, 30), e 10 (-506, 262, 474), e 12 (-542, -242, 61), e 14 (-455, -240, 62), e 21 (-411, -168, 21), c 12, e 29 (-442, -162, 66), e 25 (-383, -153, 16)],
          [c 27, e 33 (-393, -179, 57), c 35, e 38 (-460, -97, 164), e 19 (-474, -157, 63), c 28, e 2 (-363, -273, 101), c 41, c 39, e 41 (-436, -218, 38),
           e 7 (-351, -178, 45), c 9, e 16 (-459, -191, 63), c 18, e 33 (-422, -188, 85), c 35, e 4 (-468, -236, 149), e 7 (-430, -167, 54), c 29, c 18,
           e 15 (-491, -258, 88), c 17, e 26 (-415, -241, 90), c 28, c 35, e 9 (-365, -177, 68), c 11, e 14 (-500, -178, 93), c 16, c 9,
           e 33 (-415, -194, 74), c 13, e 31 (-453, -196, 93), c 33, e 39 (-458, -189, 80), c 41, c 16, c 29, e 6 (-455, -180, 59), c 8,
           e 39 (-516, -224, 139), c 4, c 40, e 9 (-472, -185, 109), c 11, e 1 (-459, -165, 96), c 8, e 15 (-464, -142, 86), e 11 (-502, -146, 98), c 18,
           e 26 (-471, -160, 87), e 32 (-443, -181, 23), c 34, c 16, e 29 (-467, -212, 78), e 33 (-476, -196, 56), c 35, c 31, e 17 (-487, -171, 79), e 0 (-493, -149, 66)],
          [c 2, e 28 (-431, -147, 80), c 30, c 28, c 21, e 15 (-454, -182, 75), c 21, e 31 (-455, -184, 44), e 26 (-438, -165, 113), c 26,
           e 5 (-472, -208, 81), c 7, e 24 (-371, -108, 58), e 23 (-371, -172, 62), e 28 (-435, -167, 68), c 30, c 23, e 3 (-405, -220, 77), e 36 (-523, -123, 153), c 36,
           e 31 (-418, -199, 75), e 0 (-599, -216, 129), e 8 (-475, -204, 65), e 10 (-395, -130, 78), e 9 (-437, -160, 74), c 38, e 42 (-459, -193, 77), c 44, c 11, e 9 (-458, -184, 74),
           c 11, c 28, e 43 (-484, -223, 92), c 42, e 28 (-457, -154, 78), e 11 (-321, -147, 120), c 46, e 16 (-526, -34, -34), c 18, e 43 (-444, -202, 67),
           c 41, c 6, e 10 (-379, -103, 84), c 10, c 8, e 4 (-411, -226, 49), e 33 (-460, -219, 72), c 12, e 1 (-674, -1521, -11), e 24 (-356, -86, 55),
           c 26, c 7, c 27, c 0, e 14 (-521, -201, 48), c 16, c 14, c 42, e 24 (-412, -168, 75), e 41 (-468, -225, 80)],
          [c 43, c 32, e 5 (-376, -381, 86), c 20, c 7, e 31 (-438, -182, 80), c 33, e 22 (-394, -205, 94), c 24, c 10,
           e 30 (-439, -182, 103), e 27 (-450, -188, 61), c 31, e 13 (-525, -254, 84), c 30, e 14 (-548, -260, 124), e 11 (-476, -136, 54), c 13, e 19 (-450, -123, 108), e 34 (-433, -177, 47),
           e 40 (-490, -224, 103), c 19, c 29, c 5, e 33 (-477, -189, 75), c 15, e 41 (-924, -362, 129), e 5 (-504, -239, 99), c 7, c 0,
           c 33, c 21, e 20 (-449, -261, 105), e 12 (-931, -841, 528), e 28 (-444, -205, 81), c 30, e 27 (-479, -216, 51), c 31, e 39 (-440, -239, 53), e 41 (-939, -400, 290),
           c 43, e 38 (-444, -205, 66), e 41 (-474, -236, 88), e 10 (-606, -218, 95), c 12, e 35 (-467, -157, 84), c 37, c 40, c 12, e 36 (-453, -197, 83),
           c 38, e 39 (-430, -247, 45), e 12 (-643, -389, 217), e 16 (-462, -157, 96), e 3 (-136, -551, 123), c 5, e 31 (-422, -173, 53), c 33, e 35 (-497, -11, -85), e 2 (-453, -183, 81)],
          [e 1 (-473, -141, 85), c 3, e 24 (-383, -324, 72), c 44, e 18 (-483, -160, 72), c 20, c 39, e 44 (-685, -289, 159), c 46, c 40,
           e 38 (-489, -59, 37), c 46, e 45 (-859, -459, 95), e 35 (-599, -180, 126), c 37, c 15, c 31, e 40 (-428, -235, 32), c 23, c 41,
           c 0, c 38, e 9 (-469, -156, 76), e 8 (-434, -220, 49), c 36, e 41 (-904, -365, 24), c 20, e 35 (-484, -93, 66), c 43, c 8,
           e 11 (-596, -165, 100), e 22 (-433, -262, 86), c 24, e 37 (-453, -192, 82), e 0 (-690, -237, 62), c 0, c 20, c 42, e 38 (-428, -219, 39), c 38,
           e 11 (-562, -172, 91), c 35, e 36 (-467, -167, 87), c 13, e 4 (-402, -281, 116), e 3 (-334, -261, 32), e 21 (-492, -126, -39), c 5, e 38 (-457, -165, 108), c 40,
           e 21 (-366, -89, 60), c 23, e 39 (-441, -190, 75), e 26 (-432, -158, 67), c 43, e 17 (-456, -202, 69), e 14 (-616, -392, 105), c 36, c 39, c 28],
          [e 21 (-482, -164, 73), c 37, e 42 (-606, -252, 99), c 39, c 23, c 42, e 8 (-286, -89, 186), e 40 (-452, -237, 71), e 2 (-442, -258, 35), c 4,
           c 4, e 31 (-462, -204, 66), e 27 (-405, -163, 82), e 39 (-445, -198, 92), c 34, c 43, e 40 (-429, -197, 50), c 16, e 20 (-463, -160, 94), e 44 (-606, -225, 120),
           e 28 (-439, -148, 45), c 30, c 20, e 36 (-460, -162, 79), e 22 (-387, -140, 65), c 24, c 15, e 9 (-446, -200, 86), c 11, e 11 (-521, -140, 88),
           c 13, e 7 (112, 802, 630), e 4 (-499, -251, 148), c 6, c 42, e 18 (-448, -152, 98), c 20, c 4, e 32 (-428, -184, 62), c 8,
           e 7 (-155, 118, -337), c 9, e 21 (-432, -190, 63), e 0 (-593, -177, 88), c 0, e 5 (-428, -103, 70), e 37 (-530, -38, 162), c 26, c 36, e 19 (-490, -167, 58),
           c 21, e 12 (-626, -218, 92), c 14, c 7, e 32 (-430, -181, 62), e 30 (-457, -223, 67), c 32, c 7, e 37 (-465, -173, 100), c 39],
          [e 23 (-359, -239, 22), e 44 (-564, -203, 97), c 23, e 13 (-518, -300, 112), e 30 (-466, -216, 59), e 23 (-436, -255, 47), c 45, c 25, e 41 (-437, -193, 59), c 12,
           c 29, c 43, e 8 (-462, -208, 121), e 33 (-444, -174, 20), c 35, c 13, e 19 (-364, -140, 31), c 21, e 7 (-396, -162, -1), c 9,
           e 35 (-473, -133, 72), c 37, c 32, e 39 (-452, -237, 74), c 41, e 38 (-434, -190, 63), c 38, c 34, c 19, e 15 (-452, -166, 87),
           e 5 (-434, -133, 62), e 1 (-459, -162, 86), e 14 (-529, -308, 108), c 16, c 19, e 4 (-475, -253, 79), e 25 (-313, -224, 209), c 27, e 39 (-433, -235, 45), c 41,
           c 25, e 17 (-463, -223, 60), c 24, e 23 (-396, -177, 52), c 42, e 37 (-463, -169, 86), c 19, e 33 (-498, -180, 84), e 35 (-481, -131, 114), e 43 (-555, -214, 53),
           e 7 (-491, -187, 69), e 22 (-345, -87, 8), c 24, e 9 (-400, -103, 57), c 11, e 38 (-465, -135, 56), c 40, e 28 (-461, -168, 94), e 13 (-468, -180, 100), c 38],
          [e 24 (-375, -166, 65), c 6, c 39, e 22 (-417, -133, 38), c 24, c 6, e 31 (-473, -215, 74), c 7, e 35 (-495, -173, 45), c 37,
           c 32, e 5 (-480, -196, 90), c 7, e 28 (-434, -162, 76), c 30, e 30 (-476, -218, 87), c 32, e 43 (-544, -178, 116), c 45, e 32 (-419, -182, 68),
           c 34, c 23, e 22 (-403, -181, 52), c 32, e 16 (-450, -192, 63), c 18, e 4 (-586, -336, 253), c 6, c 22, c 41,
           c 14, c 8, c 36, e 3 (-413, -217, 11), c 5, e 33 (-470, -127, 40), e 28 (-443, -198, 72), e 37 (-445, -197, 61), c 34, e 20 (-453, -216, 72),
           c 32, e 10 (-472, -142, 62), c 12, e 28 (-477, -219, 57), c 30, c 28, e 0 (-627, -233, 27), c 0, e 36 (-445, -208, 62), e 8 (-444, -195, 73),
           e 11 (-464, -159, 82), e 13 (-492, -143, 70), c 13, c 40, e 33 (-496, -157, 82), e 1 (-362, -51, 127), e 4 (-428, -198, 48), e 6 (-144, -319, 130), c 13, e 16 (-523, -188, 95)],
          [e 39 (-452, -112, 77), c 39, c 6, c 37, e 30 (-450, -167, 87), c 41, e 24 (217, -193, 428), e 20 (-443, -147, 105), e 35 (-456, -209, 96), c 37,
           c 15, e 23 (-413, -148, 15), c 25, c 21, e 36 (-503, -169, 65), e 11 (-463, -193, 85), e 14 (-390, 249, -253), c 16, e 15 (-430, 136, -172), e 1 (-459, -148, 86),
           c 3, e 0 (-863, -347, -410), c 0, e 7 (-483, -222, 110), c 1, c 38, c 24, e 0 (-666, -246, -157), c 3, e 19 (-437, -200, 56),
           c 21, e 43 (-540, -244, 107), c 15, e 7 (-461, -169, 78), c 9, e 29 (-477, -166, 93), c 13, c 30, e 23 (-438, -229, 58), c 37,
           e 21 (-454, -160, 41), c 44, e 12 (-470, -178, 96), e 3 (-434, -206, 55), e 11 (-376, -199, 21), e 18 (-545, -233, 67), e 20 (-479, -259, 87), c 22, e 37 (-456, -216, 48), c 39,
           e 35 (-454, -168, 105), c 37, c 13, c 17, c 5, e 27 (-457, -229, 59), e 34 (-439, -167, 85), c 20, c 35, e 13 (-460, -110, 20)],
          [c 15, c 15, c 16, e 13 (-464, -161, 82), e 10 (-321, -238, -7), c 12, c 30, e 19 (-491, -166, 79), c 21, e 31 (-449, -173, 97),
           c 27, e 3 (-442, -193, 70), e 41 (-488, -283, 105), e 4 (-418, -234, 54), c 6, e 7 (-463, -237, 94), c 0, c 8, c 42, e 35 (-474, -200, 44),
           c 2, e 26 (-429, -158, 44), c 28, c 39, e 20 (-370, -144, 131), c 22, e 7 (-390, 0, 113), e 27 (-403, -169, 61), e 27 (-425, -227, 84), c 27,
           c 9, c 4, c 10, e 3 (-431, -256, 50), c 5, e 32 (-417, -179, 57), e 27 (-479, -185, 98), c 29, e 20 (-404, -282, 102), e 5 (-459, -208, 57),
           c 7, c 28, c 20, e 27 (-475, -188, 96), c 34, e 17 (-425, -133, 54), c 19, c 3, e 6 (-251, 140, 107), e 0 (-545, -173, -44),
           e 11 (-469, -138, 54), c 13, e 19 (-332, -195, 66), c 21, c 7, e 27 (-489, -182, 90), e 23 (-444, -233, 87), e 22 (-455, -223, 47), c 24, c 25],
          [c 27, c 8, e 33 (-716, -63, 385), c 35, e 10 (-534, -153, 15), c 12, c 12, c 38, e 8 (-341, -197, 5), e 13 (-460, -227, 65),
           e 19 (-378, -253, 110), c 22, e 29 (-424, -174, 75), e 30 (-444, -196, 55), c 32, e 35 (-536, -182, 127), c 8, e 27 (-450, -198, 103), c 29, e 33 (-455, -205, 25),
           c 35, c 12, c 37, e 10 (-484, -138, 77), e 38 (-464, -240, 74), e 20 (-453, -223, 67), c 0, e 16 (-391, -134, 1), c 18, c 27,
           e 4 (-459, -219, 72), c 17, c 19, e 24 (-452, -173, 59), c 4, e 0 (-555, -109, 48), e 27 (-420, -172, 65), c 29, e 12 (-518, -176, 27), e 19 (-383, -233, 97),
           c 37, e 24 (-427, -210, 85), e 24 (-438, -224, 84), c 12, c 33, e 19 (-419, -220, 100), c 24, e 12 (-489, -205, 41), c 28, e 27 (-408, -163, 60),
           e 9 (-486, -132, 56), c 31, e 14 (-461, -232, 70), c 16, c 28, e 33 (-413, -173, 87), e 25 (-451, -225, 64), c 36, c 3, e 6 (-382, 135, 121)],
          [c 22, c 6, c 39, c 12, e 34 (-473, -54, 98), c 36, c 25, e 30 (-425, -189, 76), e 31 (-420, -174, 53), c 33,
           e 15 (-469, -164, 94), e 14 (-459, -162, 88), c 16, e 0 (-559, -162, 65), e 28 (-454, -187, 92), c 0, c 29, e 30 (-450, -202, 68), e 26 (-411, -157, 84), e 27 (-442, -169, 57),
           e 6 (-294, -152, 92), c 27, e 37 (-523, -170, 125), c 20, e 27 (-464, -160, 69), c 21, e 5 (-428, -148, 78), e 9 (-404, -190, 39), e 4 (-460, -220, 62), c 10,
           c 8, e 20 (-380, -128, 1), c 35, e 29 (-471, -185, 94), c 31, e 6 (-447, -138, 74), c 8, e 27 (-432, -158, 72), e 9 (-455, -177, 80), c 11,
           e 25 (-318, -215, 381), c 41, c 12, e 12 (-517, -141, 97), c 27, e 31 (-421, -168, 106), c 33, c 20, e 34 (-448, -212, 81), e 35 (-408, -175, 48),
           c 37, e 17 (-481, -165, 63), c 19, e 28 (-469, -182, 73), c 30, c 30, c 36, e 2 (-456, -174, 72), c 20, e 24 (-398, -236, 198)],
          [e 0 (-612, -247, 35), c 27, c 0, e 5 (-463, -235, 83), e 33 (-456, -178, 48), c 35, e 21 (-422, -197, 67), c 5, c 33, e 12 (-477, -120, 92),
           e 25 (-328, -341, 217), c 27, c 33, e 22 (-461, -227, 71), c 24, c 24, e 38 (-487, -296, 86), e 17 (-435, -203, 39), c 19, e 30 (-444, -170, 93),
           e 11 (-498, -135, 50), c 13, c 41, e 29 (-464, -155, 68), e 36 (-481, -190, 38), c 38, e 24 (-406, -287, 145), e 0 (-546, -416, 64), c 0, c 42,
           e 1 (-467, -157, 75), c 3, e 34 (-444, -175, 75), c 26, e 3 (-426, -250, 58), e 8 (-507, -215, 52), e 39 (-457, -168, 43), e 42 (-499, -69, 128), e 38 (-430, -177, 82), e 46 (-494, -317, 61),
           c 0, e 4 (-467, -622, 357), c 2, c 15, c 38, c 5, e 41 (-461, -136, 78), c 26, e 22 (-455, -215, 80), e 9 (-424, -217, 34),
           c 11, e 37 (-521, -169, 103), c 39, e 9 (-393, -177, 33), c 40, c 3, c 40, c 5, c 12, e 37 (-547, -6, 90)],
          [c 20, e 28 (-453, -171, 77), c 30, c 4, e 25 (-477, -184, 63), c 36, c 27, c 6, c 21, e 33 (-477, -109, 84),
           c 35, c 27, e 34 (-458, -234, 72), c 22, e 15 (-178, 378, -355), e 21 (-330, -349, 116), e 2 (-430, -266, 100), c 22, e 23 (-408, -182, 70), c 18,
           e 28 (-466, -186, 51), e 12 (-388, -320, -715), e 36 (-463, -161, 78), c 29, e 14 (-443, -213, 59), c 12, e 20 (-452, -222, 60), c 22, e 37 (-429, -418, 169), c 39,
           c 4, e 18 (-412, -205, 59), c 39, e 12 (-453, -234, 81), c 14, e 33 (-611, 42, -90), c 18, e 16 (-363, -56, -119), c 18, e 33 (-662, 132, -201),
           e 10 (-506, -186, 68), e 16 (-482, -167, 68), c 37, e 28 (-453, -171, 91), e 0 (-486, -152, 69), c 14, c 24, e 26 (-459, -199, 82), c 28, c 18,
           c 36, e 0 (-602, -249, -80), c 0, e 22 (-175, -419, 188), e 13 (-436, -232, 31), e 39 (-453, -268, 89), e 33 (-460, -172, 41), c 23, e 6 (-398, -194, 38), c 35],
          [c 27, e 32 (-423, -172, 17), c 34, e 5 (-479, -187, 62), e 3 (-459, -261, 113), e 33 (-442, -206, 74), c 35, c 5, e 35 (-696, -48, 72), c 37,
           e 13 (-517, -253, -15), c 15, e 34 (-513, -166, 100), e 38 (-460, -158, 84), c 40, c 9, e 11 (-552, -119, 23), c 32, e 10 (-478, -155, 58), c 36,
           e 0 (-563, -216, -26), e 35 (-535, -170, 83), c 37, e 1 (-517, -164, 22), c 3, c 0, c 14, e 12 (-514, -119, 60), c 14, e 17 (-446, -217, 65),
           e 29 (-449, -161, 112), c 31, e 0 (-539, -123, 37), c 0, e 37 (-558, -41, 70), c 5, c 1, c 40, e 28 (-458, -173, 51), c 30,
           e 6 (-388, -201, 66), c 35, e 31 (-456, -208, 64), e 14 (-426, -225, 41), e 33 (-433, -192, 73), c 35, e 25 (-399, -234, 75), c 27, c 37, e 16 (-467, -242, 64),
           c 16, c 17, e 38 (-447, -236, 80), e 20 (-450, -160, 57), e 2 (-465, -265, 113), c 33, e 6 (-393, -128, -9), c 8, c 12, c 36],
          [e 33 (-465, -158, 47), c 35, e 17 (-450, -174, 64), c 19, c 22, e 9 (-437, -187, 56), c 8, c 8, e 24 (-347, -108, 37), c 26,
           e 10 (-511, -118, 38), c 10, e 27 (-445, -159, 74), c 29, e 21 (-420, -207, 107), e 3 (-486, -246, 102), e 24 (-475, -237, 50), c 26, e 3 (-454, -261, 97), c 6,
           e 39 (-655, -1198, 220), c 3, e 11 (-524, -145, 70), e 7 (-441, -179, 42), c 14, e 0 (-508, -142, 51), e 34 (-434, -170, 38), c 10, e 38 (-479, -549, 73), c 40,
           e 12 (-518, -197, 32), c 14, c 22, e 21 (-374, -191, 44), c 23, c 39, e 12 (-513, -136, 57), e 4 (-463, -261, 93), e 22 (-143, 27, -66), c 24,
           c 16, e 14 (-513, -151, 52), e 36 (-518, -172, 64), c 4, e 27 (-464, -157, 66), c 29, e 15 (-843, -551, -498), e 9 (-446, -173, 66), e 21 (-450, -166, 71), c 18,
           e 27 (-439, -241, 57), c 13, e 43 (-985, -745, -114), e 29 (-421, -133, 49), e 34 (-456, -208, 65), e 37 (-433, -184, 64), e 27 (-104, -124, 407), c 29, e 17 (-448, -202, 55), c 19],
          [c 19, c 0, c 14, c 36, c 38, e 34 (-446, -156, 65), c 36, c 4, c 20, c 24,
           e 29 (-428, -153, 97), c 31, e 27 (-447, -168, 48), c 29, c 11, e 24 (-462, -217, 88), c 26, e 6 (-430, -141, -12), c 8, e 11 (-502, -234, 89),
           c 13, c 36, c 30, c 6, e 31 (-506, -78, 166), e 18 (-453, -227, 73), e 17 (-2, -34, 0), c 19, e 6 (-419, -179, 22), c 8,
           e 30 (-495, -176, 65), c 32, e 11 (-466, -245, 58), e 37 (-1395, -585, -791), c 39, c 0, e 20 (-468, -243, 45), e 19 (-486, -228, 76), c 21, e 4 (-318, -29, 18),
           c 6, e 6 (-427, -182, 43), e 38 (-1219, -610, -556), c 13, e 3 (-452, -154, 74), c 11, c 5, e 2 (-505, -328, 150), e 29 (-447, -206, 69), e 35 (-457, -159, 74),
           c 37, c 40, e 36 (-449, -189, 70), e 30 (-409, -180, 47), e 41 (-923, -413, -183), e 26 (-432, -183, 80), c 28, e 15 (-475, -146, 91), e 31 (-418, -199, 71), c 33],
          [c 15, c 19, c 29, e 30 (-459, -185, 52), c 32, c 33, e 14 (-462, -165, 88), c 16, e 4 (-453, -167, 63), e 27 (-441, -161, 25),
           c 29, c 2, e 6 (-437, -98, 52), c 8, c 6, e 27 (-431, -194, 75), c 38, e 18 (-484, -224, 30), c 20, e 9 (-502, -187, 69),
           e 31 (-436, -170, 61), e 25 (-444, -187, 79), e 0 (-461, -178, 67), e 3 (-463, -182, 59), e 35 (-472, -199, 59), c 37, e 3 (-484, -188, 91), e 11 (-475, -159, 67), e 31 (-432, -174, 50), e 28 (-467, -181, 76),
           c 30, e 34 (-459, -214, 86), c 41, c 34, e 33 (-479, -179, 10), e 42 (-465, -144, 75), c 33, e 25 (191, -347, 529), e 15 (-477, -255, 55), c 17,
           c 37, e 12 (-495, -150, 51), c 16, c 32, e 0 (-470, -157, 79), c 9, c 0, e 36 (-552, -32, -233), c 13, e 43 (-768, -403, -44),
           c 45, e 30 (-458, -175, 25), e 14 (-455, -193, 62), c 16, c 32, c 6, e 10 (-497, -143, 73), e 30 (-465, -192, 12), c 32, e 42 (-581, -293, -28)],
          [c 12, e 16 (-477, -171, 83), e 3 (-497, -267, 52), e 35 (-429, -171, 51), c 3, c 34, c 44, e 17 (-482, -171, 73), e 3 (-494, -237, 63), e 10 (-491, -160, 71),
           c 12, c 17, e 32 (-457, -184, 94), c 34, e 35 (-517, -30, -77), c 37, c 1, e 21 (-487, -228, 51), e 23 (-476, -235, 35), c 11,
           e 44 (-2367, -1364, -796), c 37, e 1 (-403, -321, 98), c 46, e 17 (-410, -110, 41), c 19, c 27, e 29 (-464, -176, 104), c 14, e 37 (-504, -174, 86),
           c 40, e 12 (-487, -258, 40), c 14, c 18, e 5 (-467, -170, 66), c 39, c 7, e 26 (-469, -175, 76), e 31 (-462, -178, 64), c 33,
           e 12 (-537, -358, 71), c 29, c 30, e 42 (-1113, -608, -186), e 40 (-567, -288, 12), c 42, c 3, e 38 (-422, -204, 58), c 40, e 0 (-433, -232, 45),
           c 2, e 13 (-480, -222, 49), c 11, c 21, e 28 (-432, -170, 28), c 12, e 11 (-509, -280, 72), e 19 (-439, -221, 63), c 29, c 19],
          [e 28 (-434, -172, 26), e 2 (-122, -838, -317), e 5 (-457, -161, 60), c 7, c 2, e 17 (-359, -134, 61), c 19, e 14 (-463, -161, 102), c 16, c 28,
           e 19 (-445, -213, 59), e 5 (-433, -35, 172), c 7, e 12 (-466, -224, 38), c 14, e 18 (-393, -191, 86), c 20, e 2 (-460, -315, 62), c 24, e 28 (-439, -152, 60),
           c 30, c 5, e 33 (-484, -178, 57), c 35, e 1 (-401, -293, 18), e 11 (-549, -199, 116), c 33, c 1, e 16 (-474, -185, 62), c 18,
           e 7 (-328, -157, -82), c 9, e 24 (307, 49, 603), c 41, e 11 (-556, -259, 147), c 13, c 40, c 4, e 25 (-444, -135, 71), c 23,
           e 27 (-460, -158, 114), c 29, e 22 (325, -91, 578), e 32 (-310, -136, 15), e 26 (-469, -157, 58), c 28, c 25, c 34, c 33, e 35 (-459, -162, 76),
           c 12, e 9 (-922, 377, -365), c 2, c 10, e 2 (-497, -244, 85), e 29 (-471, -201, 92), e 24 (-296, -121, 141), c 16, c 22, e 18 (-451, -209, 66)],
          [c 31, e 19 (-479, -218, 21), c 21, c 6, e 33 (-460, -153, 81), c 33, c 17, e 29 (-447, -110, 34), e 23 (-473, -160, 68), e 14 (-466, -121, 31),
           e 4 (-443, -103, 114), c 23, e 14 (-489, -184, 58), c 2, e 28 (-440, -156, -45), c 30, e 8 (-547, -142, 141), c 10, c 28, e 10 (-472, -215, 12),
           c 12, c 15, e 5 (-88, 300, -229), e 22 (-201, -29, 81), c 24, c 34, e 36 (-443, -210, 43), c 5, c 23, e 31 (-461, -153, 93),
           e 19 (-364, -295, 115), c 21, e 37 (-917, -234, 159), e 5 (-157, 0, -207), c 7, c 16, c 33, e 15 (-403, -135, 63), e 29 (-499, -141, 29), c 31,
           e 36 (-949, -272, 78), e 13 (-505, -176, 39), c 15, e 27 (-365, -143, 16), c 29, e 7 (-508, -114, 71), c 9, e 27 (-454, -192, 106), c 35, e 19 (-421, -265, 96),
           e 34 (-474, -36, 184), e 25 (-472, -181, 115), c 25, e 6 (-300, -185, 39), e 18 (-424, -201, 86), c 42, c 18, e 14 (-492, -150, 18), c 16, e 17 (-419, -174, 76)],
          [c 36, e 28 (-441, -153, 75), c 24, c 23, c 26, e 34 (-463, -117, 97), e 16 (-423, -153, 35), c 18, c 16, e 13 (-450, -167, 75),
           c 5, c 33, e 34 (-446, -207, 54), c 34, e 37 (-558, -148, 58), e 22 (-342, -116, 41), c 12, e 27 (-467, -201, 94), e 6 (-394, -183, 24), c 39,
           c 6, c 29, c 21, e 23 (-460, -176, 91), e 5 (-348, -145, 7), e 22 (-403, -140, 49), c 10, e 35 (-515, -250, 61), c 17, e 19 (-397, -262, 167),
           c 21, e 31 (-541, -202, 51), e 20 (-420, -134, 63), c 22, c 5, c 32, c 35, e 5 (-420, -189, 27), c 7, e 36 (-506, -157, 66),
           e 16 (-473, -215, 50), e 4 (-373, -141, 37), c 37, e 37 (-524, -157, 69), e 34 (-454, -181, 68), e 3 (-430, -137, 91), e 30 (-395, -168, 1), c 32, e 15 (-436, -152, 70), e 34 (-338, 154, 35),
           c 34, e 37 (-467, -207, 52), c 17, c 5, e 11 (-430, -167, 44), c 13, c 39, e 5 (-406, -201, 2), c 7, e 36 (-516, -285, 25)],
          [c 38, e 37 (-925, -344, 155), c 39, c 7, e 4 (-366, -91, 139), c 6, c 30, e 35 (-737, -321, 87), c 23, e 22 (-451, -175, 99),
           c 38, c 24, c 16, e 24 (-461, -180, 67), e 19 (-417, -132, 78), c 21, c 24, e 24 (-471, -192, 67), e 1 (-778, -434, 453), c 37,
           e 33 (-454, -195, 43), c 35, e 24 (-452, -159, 63), c 26, e 36 (-506, -136, 74), c 38, e 13 (-502, -152, 52), c 15, e 12 (-451, -165, 99), c 14,
           e 24 (-422, -163, 50), e 24 (-433, -166, 77), e 16 (-460, -222, 69), c 18, e 15 (-415, -153, 62), c 25, e 34 (-466, -157, 85), e 23 (-481, -164, 90), c 20, e 8 (-487, -144, 70),
           e 30 (-428, -174, 87), e 4 (-425, -16, 264), c 6, c 32, e 6 (-368, -166, 22), e 27 (-445, -164, 93), c 8, e 24 (-494, -175, 93), c 26, c 24,
           e 19 (-486, -197, 55), e 38 (-461, -181, 54), e 35 (-513, -161, 67), c 37, e 0 (-470, -160, 76), c 0, c 6, e 35 (-491, -144, 85), e 12 (-461, -156, 98), c 14],
          [c 30, c 15, e 26 (-421, -155, 14), e 36 (-447, -176, 61), c 24, c 35, c 38, c 36, c 25, e 20 (-410, -188, 101),
           e 36 (-483, -246, 46), e 18 (-494, -193, 65), e 38 (-512, -253, 62), c 40, e 16 (-431, -192, 96), e 14 (-420, -123, 64), c 16, c 38, c 40, e 9 (-516, -220, 80),
           c 11, c 16, e 11 (-447, -172, 46), c 13, c 27, c 3, e 0 (-421, -233, 66), c 32, e 8 (-476, -118, 93), c 10,
           e 20 (-448, -235, 59), c 22, e 21 (-419, -205, 81), e 33 (-473, -131, 83), c 35, e 37 (-566, -16, 93), c 39, e 33 (-491, -144, 80), c 2, c 32,
           e 27 (-469, -195, 83), c 29, e 2 (-490, -178, 102), e 30 (-401, -65, 29), c 32, c 23, e 3 (-472, -175, 83), e 2 (-579, -336, 380), c 20, e 16 (-473, -134, 41),
           e 36 (-469, -204, 49), e 25 (-457, -150, 47), c 27, e 37 (-512, -249, 23), c 39, e 4 (-486, -175, 97), e 16 (-504, -176, 76), c 18, c 40, e 37 (-463, -192, 53)],
          [e 34 (-491, 142, -10), c 0, e 7 (-411, -177, 32), c 9, e 27 (-450, -151, 113), e 31 (-435, -174, 64), c 33, e 11 (-519, -193, 83), e 7 (-404, -98, 71), e 42 (-513, -238, 46),
           e 2 (-711, -169, 113), c 32, e 29 (-469, -161, 57), e 9 (-396, -102, 40), e 28 (-400, -190, 95), e 13 (-477, -126, 76), e 8 (-434, -90, 117), e 40 (-224, 109, 65), c 50, e 50 (-489, -127, 81),
           e 0 (-504, -363, 405), e 0 (-418, -327, 346), e 4 (-624, -346, 251), e 34 (-452, -154, 79), c 36, e 10 (-459, -124, 93), c 12, e 22 (-446, -201, 20), e 27 (-417, -156, 79), c 29,
           c 54, e 44 (-314, 15, 73), e 54 (-532, -196, 44), e 1 (-473, -369, 379), e 13 (-421, -99, 92), e 3 (-591, -370, 314), c 5, e 35 (-439, -219, 78), c 37, e 0 (-436, -258, 201),
           e 7 (-767, -212, 151), e 24 (-510, -190, 57), e 14 (-442, -102, 110), e 46 (-456, -160, 90), e 45 (-475, -174, 100), c 47]
        ]
      have hCert : g12s_certifyChunks g12CleanQ1024 movesAllChunks g12s_best55Z3 = true := by
        set_option maxRecDepth 200000 in rfl
      exact hZ3Step g12CleanQ1024 g12s_best55Z3 movesAllChunks.flatten hSimple0
        (hSound g12CleanQ1024 movesAllChunks g12s_best55Z3 hCert)
  rcases hZ3Out with ⟨hSimpBest, hEqvZ3⟩
  obtain ⟨hSimpRev', hEqvRev'⟩ := hRev (g12s_best55Z3.map z3ToR3) hSimpBest
  rw [← List.map_reverse] at hSimpRev' hEqvRev'
  have h51_le : 51 ≤ (g12s_best55Z3.reverse.map z3ToR3).length := by
    rw [List.length_map, List.length_reverse]
    decide
  have hRot :=
    (pl_cyclic_and_reverse_delta_equiv (g12s_best55Z3.reverse.map z3ToR3) hSimpRev').2 51 h51_le
  have hSimpB55 : IsSimplePoly (g12s_b55RevZ3.map z3ToR3) := by
    have hs := hRot.2.2.1
    rw [← List.map_drop, ← List.map_take, ← List.map_append] at hs
    exact hs
  have hEqvRot :
      Relation.EqvGen PLDeltaStep (g12s_best55Z3.reverse.map z3ToR3) (g12s_b55RevZ3.map z3ToR3) := by
    have he := hRot.2.2.2.2
    rw [← List.map_drop, ← List.map_take, ← List.map_append] at he
    exact he
  let P_b55 : PLKnot := ⟨g12s_b55RevZ3.map z3ToR3, hSimpB55.1⟩
  have hSimp_Pb55 : P_b55.IsSimple := fun s t hs ht hEq => hSimpB55.2 s hs t ht hEq
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let MS : Matrix (Fin 3) (Fin 3) ℝ :=
    !![(10 : ℝ) ^ 32 * 10007, 0, (10 : ℝ) ^ 32 * 3;
       0, (10 : ℝ) ^ 32 * 10007, (10 : ℝ) ^ 32 * 5;
       0, 0, (10 : ℝ) ^ 32]
  let Ashear : R3 →ᵃ[ℝ] R3 := (Matrix.toLin b b MS).toAffineMap
  have hDetShear : 0 < LinearMap.det Ashear.linear := by
    change 0 < LinearMap.det (Matrix.toLin b b MS)
    rw [LinearMap.det_toLin b MS, Matrix.det_fin_three]
    norm_num [MS]
  obtain ⟨Q_w0, hQw0_verts, hSimp_Qw0, hDeltaShear⟩ :=
    pl_gl3_pos_affine_delta_equiv P_b55 hSimp_Pb55 Ashear hDetShear
  have hShearPt : Ashear ∘ z3ToR3 = z3ToR3 ∘ g12s_z3ShearW0 := by
    funext q
    ext i
    change ((Matrix.toLin b b MS) (z3ToR3 q)) i = (z3ToR3 (g12s_z3ShearW0 q)) i
    rw [Matrix.toLin_apply, Fin.sum_univ_three]
    have hb : ∀ j : Fin 3, b j = EuclideanSpace.single j (1 : ℝ) := by
      intro j
      simp [b, EuclideanSpace.basisFun_apply]
    have hrepr : ∀ (v : R3) (j : Fin 3), (b.repr v) j = v j := by
      intro v j
      simp [b, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    simp only [hb, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hrepr]
    fin_cases i <;>
      { simp [MS, z3ToR3, g12s_z3ShearW0, BraidClosure.mkR3]
        try norm_num
        try ring }
  have hShearZ3 : g12s_b55RevZ3.map g12s_z3ShearW0 = w0PicZ3 := by
    set_option maxRecDepth 200000 in decide
  have hQw0_eq : Q_w0.vertices = w0PicZ3.map z3ToR3 := by
    rw [hQw0_verts]
    change (g12s_b55RevZ3.map z3ToR3).map Ashear = w0PicZ3.map z3ToR3
    rw [List.map_map, hShearPt, ← List.map_map, hShearZ3]
  have hSimpW0 : IsSimplePoly (w0PicZ3.map z3ToR3) := by
    have hSimpQ : IsSimplePoly Q_w0.vertices :=
      ⟨Q_w0.three_le, fun s hs t ht hEq => hSimp_Qw0 s t hs ht hEq⟩
    rw [hQw0_eq] at hSimpQ
    exact hSimpQ
  have hEqvShear :
      Relation.EqvGen PLDeltaStep (g12s_b55RevZ3.map z3ToR3) (w0PicZ3.map z3ToR3) := by
    have h := hDeltaShear.2.2
    change Relation.EqvGen PLDeltaStep (g12s_b55RevZ3.map z3ToR3) Q_w0.vertices at h
    rw [hQw0_eq] at h
    exact h
  exact ⟨hSimpW0,
    Relation.EqvGen.trans _ _ _ hEqvScale
      (Relation.EqvGen.trans _ _ _ hEqvZ3
        (Relation.EqvGen.trans _ _ _ hEqvRev'
          (Relation.EqvGen.trans _ _ _ hEqvRot hEqvShear)))⟩


theorem w0_r3_stage1_bvh_cert : ∃ moves₁ : List Z3DeltaMove, z3RunBVH w0PicZ3 moves₁ = some wR3Stage1Z3 :=
by
  have hRunBVH_of_len3 : ∀ (V : List (ℤ × ℤ × ℤ)) (ms : List Z3DeltaMove),
      3 ≤ V.length →
      z3RunBVH V ms = z3RunBVHLoop (z3BvhBuild 10 (z3CycleEdges V)) 0 ms := by
    intro V ms hLen
    rcases V with _ | ⟨v₀, _ | ⟨v₁, _ | ⟨v₂, rest⟩⟩⟩
    · simp at hLen
    · simp at hLen
    · simp at hLen
    · rfl
  have hLoopAppend : ∀ (ms₁ ms₂ : List Z3DeltaMove) (t : Z3EdgeBVH) (s : ℕ),
      z3RunBVHLoop t s (ms₁ ++ ms₂) =
        match w0s1_runState t s ms₁ with
        | some (t', s') => z3RunBVHLoop t' s' ms₂
        | none => none := by
    intro ms₁ ms₂
    induction ms₁ with
    | nil =>
        intro t s
        rfl
    | cons m ms ih =>
        intro t s
        change (match z3StepBVH t s m with
          | some (t', stepMod') => z3RunBVHLoop t' stepMod' (ms ++ ms₂)
          | none => none) =
          match (match z3StepBVH t s m with
            | some (t', s') => w0s1_runState t' s' ms
            | none => none) with
          | some (t', s') => z3RunBVHLoop t' s' ms₂
          | none => none
        cases z3StepBVH t s m with
        | none => rfl
        | some pr =>
            rcases pr with ⟨t₁, s₁⟩
            exact ih t₁ s₁
  have hQuarterChain : ∀ (V_in V_out : List (ℤ × ℤ × ℤ)) (ms₁ ms₂ : List Z3DeltaMove),
      ms₂ ≠ [] →
      w0s1_checkQ64 V_in V_out ms₁ = true →
      z3RunBVHLoop (z3BvhBuild 10 (z3CycleEdges V_in)) 0 (ms₁ ++ ms₂) =
        z3RunBVHLoop (z3BvhBuild 10 (z3CycleEdges V_out)) 0 ms₂ := by
    intro V_in V_out ms₁ ms₂ hNe hChk
    cases ms₂ with
    | nil => exact absurd rfl hNe
    | cons m rest =>
        rw [hLoopAppend ms₁ (m :: rest) (z3BvhBuild 10 (z3CycleEdges V_in)) 0]
        unfold w0s1_checkQ64 at hChk
        revert hChk
        cases w0s1_runState (z3BvhBuild 10 (z3CycleEdges V_in)) 0 ms₁ with
        | none =>
            intro hChk
            cases hChk
        | some pr =>
            rcases pr with ⟨t', s'⟩
            intro hChk
            dsimp only at hChk ⊢
            rw [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hChk
            rcases hChk with ⟨rfl, hEdges⟩
            have hStepEq : z3StepBVH t' 64 m =
                z3StepBVH (z3BvhBuild 10 (z3CycleEdges V_out)) 0 m := by
              have hReset : z3StepBVH t' 64 m =
                  z3StepBVH (z3BvhBuild 10 (z3BvhEdges t')) 0 m := rfl
              rw [hEdges] at hReset
              exact hReset
            change (match z3StepBVH t' 64 m with
              | some (t'', stepMod'') => z3RunBVHLoop t'' stepMod'' rest
              | none => none) =
              (match z3StepBVH (z3BvhBuild 10 (z3CycleEdges V_out)) 0 m with
              | some (t'', stepMod'') => z3RunBVHLoop t'' stepMod'' rest
              | none => none)
            rw [hStepEq]
  have hPos3 : 0 < w0s1_q3.length := by decide +kernel
  have hNe3 : w0s1_q3 ≠ [] := List.ne_nil_of_length_pos hPos3
  have hNe23 : w0s1_q2 ++ w0s1_q3 ≠ [] := List.append_ne_nil_of_right_ne_nil w0s1_q2 hNe3
  have hNe123 : w0s1_q1 ++ (w0s1_q2 ++ w0s1_q3) ≠ [] := List.append_ne_nil_of_right_ne_nil w0s1_q1 hNe23
  have hLen0 : 3 ≤ w0PicZ3.length := by decide +kernel
  have hLen768 : 3 ≤ w0s1_wp768.length := by decide +kernel
  have hq0 : w0s1_checkQ64 w0PicZ3 w0s1_wp256 w0s1_q0 = true := by decide +kernel
  have hq1 : w0s1_checkQ64 w0s1_wp256 w0s1_wp512 w0s1_q1 = true := by decide +kernel
  have hq2 : w0s1_checkQ64 w0s1_wp512 w0s1_wp768 w0s1_q2 = true := by decide +kernel
  have hq3_beq : (z3RunBVH w0s1_wp768 w0s1_q3 == some wR3Stage1Z3) = true := by decide +kernel
  have hq3 : z3RunBVH w0s1_wp768 w0s1_q3 = some wR3Stage1Z3 := beq_iff_eq.mp hq3_beq
  refine ⟨w0s1_moves1, ?_⟩
  change z3RunBVH w0PicZ3 (w0s1_q0 ++ (w0s1_q1 ++ (w0s1_q2 ++ w0s1_q3))) = some wR3Stage1Z3
  rw [hRunBVH_of_len3 w0PicZ3 _ hLen0,
      hQuarterChain w0PicZ3 w0s1_wp256 w0s1_q0 _ hNe123 hq0,
      hQuarterChain w0s1_wp256 w0s1_wp512 w0s1_q1 _ hNe23 hq1,
      hQuarterChain w0s1_wp512 w0s1_wp768 w0s1_q2 w0s1_q3 hNe3 hq2,
      ← hRunBVH_of_len3 w0s1_wp768 w0s1_q3 hLen768,
      hq3]


theorem w_stage1_r3_stage2_bvh_cert : ∃ moves₂ : List Z3DeltaMove, z3RunBVH wR3Stage1Z3 moves₂ = some wR3Stage2Z3 :=
by
  have hEqZ : ∀ a b : ℤ, fle_eqZ a b = true → a = b := by
    intro a b h
    cases a with
    | ofNat m =>
        cases b with
        | ofNat n =>
            simp only [fle_eqZ, Nat.beq_eq] at h
            exact congrArg Int.ofNat h
        | negSucc n =>
            simp [fle_eqZ] at h
    | negSucc m =>
        cases b with
        | ofNat n =>
            simp [fle_eqZ] at h
        | negSucc n =>
            simp only [fle_eqZ, Nat.beq_eq] at h
            exact congrArg Int.negSucc h
  have hEqPt : ∀ p q : ℤ × ℤ × ℤ, ws2_eqPt p q = true → p = q := by
    rintro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ h
    simp only [ws2_eqPt, Bool.and_eq_true] at h
    rcases h with ⟨⟨hx, hy⟩, hz⟩
    rw [hEqZ x₁ x₂ hx, hEqZ y₁ y₂ hy, hEqZ z₁ z₂ hz]
  have hEqList : ∀ L₁ L₂ : List (ℤ × ℤ × ℤ), ws2_eqList L₁ L₂ = true → L₁ = L₂ := by
    intro L₁
    induction L₁ with
    | nil =>
        intro L₂ h
        cases L₂ with
        | nil => rfl
        | cons q qs => simp [ws2_eqList] at h
    | cons p ps ih =>
        intro L₂ h
        cases L₂ with
        | nil => simp [ws2_eqList] at h
        | cons q qs =>
            simp only [ws2_eqList, Bool.and_eq_true] at h
            rw [hEqPt p q h.1, ih qs h.2]
  have hEqOpt : ∀ (o : Option (List (ℤ × ℤ × ℤ))) (target : List (ℤ × ℤ × ℤ)),
      ws2_eqOpt o target = true → o = some target := by
    intro o target h
    cases o with
    | none => simp [ws2_eqOpt] at h
    | some V =>
        simp only [ws2_eqOpt] at h
        exact congrArg Option.some (hEqList V target h)
  have hCert : ws2_eqOpt (z3RunBVH wR3Stage1Z3 ws2_moves₂) wR3Stage2Z3 = true := by
    decide +kernel
  exact ⟨ws2_moves₂, hEqOpt (z3RunBVH wR3Stage1Z3 ws2_moves₂) wR3Stage2Z3 hCert⟩


theorem w_stage2_isolation_contraction_to_w157_bvh_cert : ∃ moves₃ : List Z3DeltaMove, z3RunBVH wR3Stage2Z3 moves₃ = some w157PicZ3 :=
by
  have hcZ : ∀ x : ℤ, fle_cloneZ x = some x := fun x => by cases x <;> rfl
  have hltZ : ∀ a b : ℤ, fle_ltZ a b = decide (a < b) := by
    intro a b
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    cases a with
    | ofNat m =>
      cases b with
      | ofNat n =>
        simp only [fle_ltZ, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Nat.ble_eq,
          Int.ofNat_eq_natCast]
        omega
      | negSucc n =>
        simp only [fle_ltZ, Bool.false_eq_true, false_iff, Int.ofNat_eq_natCast, Int.negSucc_eq]
        omega
    | negSucc m =>
      cases b with
      | ofNat n =>
        simp only [fle_ltZ, true_iff, Int.ofNat_eq_natCast, Int.negSucc_eq]
        omega
      | negSucc n =>
        simp only [fle_ltZ, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Nat.ble_eq, Int.negSucc_eq]
        omega
  have hnotDecLt : ∀ a b : ℤ, (!decide (a < b)) = decide (b ≤ a) := by
    intro a b
    rw [Bool.eq_iff_iff, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      decide_eq_true_eq, decide_eq_true_eq]
    omega
  have heqZ : ∀ a b : ℤ, fle_eqZ a b = (a == b) := by
    intro a b
    rw [Bool.eq_iff_iff, beq_iff_eq]
    cases a with
    | ofNat m =>
      cases b with
      | ofNat n => simp [fle_eqZ, Nat.beq_eq]
      | negSucc n => simp [fle_eqZ]
    | negSucc m =>
      cases b with
      | ofNat n => simp [fle_eqZ]
      | negSucc n => simp [fle_eqZ, Nat.beq_eq]
  have hminZ : ∀ a b : ℤ, fle_minZ a b = min a b := by
    intro a b
    unfold fle_minZ
    rw [hltZ]
    by_cases h : a < b
    · simp only [decide_eq_true h, ↓reduceIte]; omega
    · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]; omega
  have hmaxZ : ∀ a b : ℤ, fle_maxZ a b = max a b := by
    intro a b
    unfold fle_maxZ
    rw [hltZ]
    by_cases h : b < a
    · simp only [decide_eq_true h, ↓reduceIte]; omega
    · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]; omega
  have heqPt : ∀ p q : ℤ × ℤ × ℤ, ws3_eqPt p q = (p == q) := by
    rintro ⟨px, py, pz⟩ ⟨qx, qy, qz⟩
    rw [Bool.eq_iff_iff, beq_iff_eq]
    simp only [ws3_eqPt, heqZ, Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq, and_assoc]
  have heqPt2 : ∀ p q : ℤ × ℤ, ws3_eqPt2 p q = (p == q) := by
    rintro ⟨px, py⟩ ⟨qx, qy⟩
    rw [Bool.eq_iff_iff, beq_iff_eq]
    simp only [ws3_eqPt2, heqZ, Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq]
  have hProj : ∀ (ax : ℕ) (p : ℤ × ℤ × ℤ), ws3_projDrop ax p = z3ProjDrop ax p := by
    intro ax p
    unfold ws3_projDrop z3ProjDrop
    simp only [Nat.beq_eq, beq_iff_eq]
  have hDom : ∀ N : ℤ × ℤ × ℤ, ws3_domAxis N = z3DomAxis N := by
    intro N
    unfold ws3_domAxis z3DomAxis
    dsimp only
    simp only [Bool.and_eq_true, Nat.ble_eq, ge_iff_le]
  have hDec3 : ∀ (P₁ P₂ P₃ : Prop) [Decidable P₁] [Decidable P₂] [Decidable P₃],
      (decide P₁ && decide P₂ && decide P₃) = decide (P₁ ∧ P₂ ∧ P₃) := by
    intro P₁ P₂ P₃ _ _ _
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  have hMeets : ∀ P Q A B C : ℤ × ℤ × ℤ,
      ws3_segMeetsFast P Q A B C (z3Cross (z3Sub B A) (z3Sub C A)) =
        z3SegMeetsTriOnlyAtP P Q A B C := by
    intro P Q A B C
    unfold ws3_segMeetsFast z3SegMeetsTriOnlyAtP
    dsimp only
    simp only [heqPt, heqZ, bne, hDom, hProj, hltZ, heqPt2, decide_eq_true_eq]
  have hBB : ∀ P Q A B C : ℤ × ℤ × ℤ,
      let tx0 := fle_minZ A.1 (fle_minZ B.1 C.1)
      let tx1 := fle_maxZ A.1 (fle_maxZ B.1 C.1)
      let ty0 := fle_minZ A.2.1 (fle_minZ B.2.1 C.2.1)
      let ty1 := fle_maxZ A.2.1 (fle_maxZ B.2.1 C.2.1)
      let tz0 := fle_minZ A.2.2 (fle_minZ B.2.2 C.2.2)
      let tz1 := fle_maxZ A.2.2 (fle_maxZ B.2.2 C.2.2)
      (((fle_ltZ P.1 tx0 && fle_ltZ Q.1 tx0) || (fle_ltZ tx1 P.1 && fle_ltZ tx1 Q.1) ||
        (fle_ltZ P.2.1 ty0 && fle_ltZ Q.2.1 ty0) || (fle_ltZ ty1 P.2.1 && fle_ltZ ty1 Q.2.1) ||
        (fle_ltZ P.2.2 tz0 && fle_ltZ Q.2.2 tz0) || (fle_ltZ tz1 P.2.2 && fle_ltZ tz1 Q.2.2))) =
        z3BboxDisjointSegTri P Q A B C := by
    intro P Q A B C
    dsimp only
    unfold z3BboxDisjointSegTri
    rw [Bool.eq_iff_iff]
    simp only [hminZ, hmaxZ, hltZ, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt]
    omega
  have hSegBody : ∀ P Q A B C : ℤ × ℤ × ℤ,
      (z3BboxDisjointSegTri P Q A B C ||
        !ws3_segBodyFast P Q A B C (z3Cross (z3Sub B A) (z3Sub C A))) =
        !z3SegIntersectsTri P Q A B C := by
    intro P Q A B C
    unfold z3SegIntersectsTri
    cases z3BboxDisjointSegTri P Q A B C
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      congr 1
      unfold ws3_segBodyFast
      rw [hcZ, hcZ]
      dsimp only
      simp only [hcZ, hDom, hProj, heqZ, heqPt2, hminZ, hmaxZ, hltZ, hnotDecLt, hDec3,
        Prod.mk.eta, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, or_assoc]
    · rfl
  have hEdgeClear : ∀ (A B C : ℤ × ℤ × ℤ) (e : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)),
      ws3_edgeClearFast A B C (z3Cross (z3Sub B A) (z3Sub C A))
        (fle_minZ A.1 (fle_minZ B.1 C.1)) (fle_maxZ A.1 (fle_maxZ B.1 C.1))
        (fle_minZ A.2.1 (fle_minZ B.2.1 C.2.1)) (fle_maxZ A.2.1 (fle_maxZ B.2.1 C.2.1))
        (fle_minZ A.2.2 (fle_minZ B.2.2 C.2.2)) (fle_maxZ A.2.2 (fle_maxZ B.2.2 C.2.2)) e =
        z3EdgeClearOfTri A B C e := by
    rintro A B C ⟨P, Q⟩
    unfold ws3_edgeClearFast z3EdgeClearOfTri
    dsimp only
    rw [heqPt, heqPt, heqPt, heqPt, hMeets, hMeets, hMeets, hMeets, hBB, hSegBody]
  have hBvhClear : ∀ (A B C : ℤ × ℤ × ℤ) (t : Z3EdgeBVH),
      ws3_bvhClearFast A B C (z3Cross (z3Sub B A) (z3Sub C A))
        (fle_minZ A.1 (fle_minZ B.1 C.1)) (fle_maxZ A.1 (fle_maxZ B.1 C.1))
        (fle_minZ A.2.1 (fle_minZ B.2.1 C.2.1)) (fle_maxZ A.2.1 (fle_maxZ B.2.1 C.2.1))
        (fle_minZ A.2.2 (fle_minZ B.2.2 C.2.2)) (fle_maxZ A.2.2 (fle_maxZ B.2.2 C.2.2)) t =
        z3BvhClear A B C
          (fle_minZ A.1 (fle_minZ B.1 C.1)) (fle_maxZ A.1 (fle_maxZ B.1 C.1))
          (fle_minZ A.2.1 (fle_minZ B.2.1 C.2.1)) (fle_maxZ A.2.1 (fle_maxZ B.2.1 C.2.1))
          (fle_minZ A.2.2 (fle_minZ B.2.2 C.2.2)) (fle_maxZ A.2.2 (fle_maxZ B.2.2 C.2.2)) t := by
    intro A B C t
    induction t with
    | leaf x0 x1 y0 y1 z0 z1 P Q =>
      unfold ws3_bvhClearFast z3BvhClear
      rw [hEdgeClear]
    | node sz x0 x1 y0 y1 z0 z1 L R ihL ihR =>
      unfold ws3_bvhClearFast z3BvhClear
      rw [ihL, ihR]
  have hCheckAndClear : ∀ (A B C : ℤ × ℤ × ℤ) (t : Z3EdgeBVH),
      ws3_checkAndClearBVH A B C t =
        (!z3IsCollinear A B C &&
          z3BvhClear A B C
            (fle_minZ A.1 (fle_minZ B.1 C.1)) (fle_maxZ A.1 (fle_maxZ B.1 C.1))
            (fle_minZ A.2.1 (fle_minZ B.2.1 C.2.1)) (fle_maxZ A.2.1 (fle_maxZ B.2.1 C.2.1))
            (fle_minZ A.2.2 (fle_minZ B.2.2 C.2.2)) (fle_maxZ A.2.2 (fle_maxZ B.2.2 C.2.2)) t) := by
    intro A B C t
    unfold ws3_checkAndClearBVH z3IsCollinear
    dsimp only
    rw [hcZ, hcZ, hcZ, hcZ, hcZ, hcZ, hcZ, hcZ, hcZ]
    dsimp only
    rw [heqPt, hBvhClear]
    cases (z3Cross (z3Sub B A) (z3Sub C A) == (0, 0, 0)) <;> rfl
  have hStepFast : ∀ (t₀ : Z3EdgeBVH) (stepMod₀ : ℕ) (m : Z3DeltaMove),
      ws3_stepBVHFast t₀ stepMod₀ m = z3StepBVH t₀ stepMod₀ m := by
    intro t₀ stepMod₀ m
    unfold ws3_stepBVHFast z3StepBVH
    cases m <;> (simp only [hCheckAndClear]; rfl)
  have hLoopFast : ∀ (c rest : List Z3DeltaMove) (t : Z3EdgeBVH) (sm : ℕ),
      z3RunBVHLoop t sm (c ++ rest) =
        match ws3_runLoopFast t sm c with
        | some (t', sm') => z3RunBVHLoop t' sm' rest
        | none => none := by
    intro c rest
    induction c with
    | nil => intro t sm; rfl
    | cons m ms ih =>
      intro t sm
      change (match z3StepBVH t sm m with
        | some (t', stepMod') => z3RunBVHLoop t' stepMod' (ms ++ rest)
        | none => none) =
        match (match ws3_stepBVHFast t sm m with
          | some (t', stepMod') => ws3_runLoopFast t' stepMod' ms
          | none => none) with
        | some (t', sm') => z3RunBVHLoop t' sm' rest
        | none => none
      rw [← hStepFast t sm m]
      cases ws3_stepBVHFast t sm m with
      | none => rfl
      | some pr =>
        rcases pr with ⟨t', sm'⟩
        dsimp only
        exact ih t' sm'
  have hChunksFast : ∀ (chunks : List (List Z3DeltaMove)) (t : Z3EdgeBVH) (sm : ℕ),
      ws3_runChunksFast t sm chunks = z3RunBVHLoop t sm chunks.flatten := by
    intro chunks
    induction chunks with
    | nil => intro t sm; rfl
    | cons c cs ih =>
      intro t sm
      rw [List.flatten_cons, hLoopFast c cs.flatten t sm]
      unfold ws3_runChunksFast
      cases ws3_runLoopFast t sm c with
      | none => rfl
      | some pr =>
        rcases pr with ⟨t', sm'⟩
        exact ih t' sm'
  have hEqList : ∀ L₁ L₂ : List (ℤ × ℤ × ℤ), ws3_eqList L₁ L₂ = true → L₁ = L₂ := by
    intro L₁
    induction L₁ with
    | nil =>
      intro L₂ h
      cases L₂ with
      | nil => rfl
      | cons _ _ => simp [ws3_eqList] at h
    | cons p ps ih =>
      intro L₂ h
      cases L₂ with
      | nil => simp [ws3_eqList] at h
      | cons q qs =>
        simp only [ws3_eqList, Bool.and_eq_true, heqPt, beq_iff_eq] at h
        exact congrArg₂ List.cons h.1 (ih qs h.2)
  have hCertSound : ∀ (V₁ : List (ℤ × ℤ × ℤ)) (chunks : List (List Z3DeltaMove))
      (V₂ : List (ℤ × ℤ × ℤ)),
      ws3_certifyChunks V₁ chunks V₂ = true →
      z3RunBVH V₁ chunks.flatten = some V₂ := by
    intro V₁ chunks V₂ hCert
    rcases V₁ with _ | ⟨v₀, _ | ⟨v₁, _ | ⟨v₂, rest⟩⟩⟩
    · simp [ws3_certifyChunks] at hCert
    · simp [ws3_certifyChunks] at hCert
    · simp [ws3_certifyChunks] at hCert
    · dsimp only [ws3_certifyChunks] at hCert
      dsimp only [z3RunBVH]
      rw [hChunksFast chunks (z3BvhBuild 10 (z3CycleEdges (v₀ :: v₁ :: v₂ :: rest))) 0] at hCert
      generalize z3RunBVHLoop (z3BvhBuild 10 (z3CycleEdges (v₀ :: v₁ :: v₂ :: rest))) 0 chunks.flatten = res at hCert ⊢
      cases res with
      | none => simp at hCert
      | some V_out =>
        dsimp only at hCert
        rw [hEqList V_out V₂ hCert]
  have hCert : ws3_certifyChunks wR3Stage2Z3 ws3_moveChunks w157PicZ3 = true := by decide +kernel
  exact ⟨ws3_moveChunks.flatten, hCertSound wR3Stage2Z3 ws3_moveChunks w157PicZ3 hCert⟩

