import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part60

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem exterior_box_chain_flow_and_punctured_slices : ∀ (K : List (R3 × R3 × R3)),
      IsConformingTriList K →
      ∀ (R₀ z_prev z_next : ℝ) (v_k : R3)
        (C_lo C_hi : List (R3 × R3)) (u_lo u_hi : ℕ)
        (e_L e_R : R3 × R3) (down_u up_w : List R3) (ext_rest : List (R3 × R3))
        (d_k : ℝ × ℝ) (ρ_d ρ_n ε_k : ℝ),
        (∀ y ∈ surfCarrier K, |y 0| < R₀ / 2 ∧ |y 1| < R₀ / 2) →
        LocalVertexBoxSpec K R₀ z_prev z_next v_k C_lo C_hi u_lo u_hi
          e_L e_R down_u up_w ext_rest d_k ρ_d ρ_n ε_k →
        ∀ ε ∈ Set.Ioo (0 : ℝ) ε_k,
          let c_k := (v_k 0, v_k 1)
          let n_k := (-d_k.2, d_k.1)
          let B_k := rotRect2D c_k d_k n_k ρ_d ρ_n
          let B_k_open := openRotRect2D c_k d_k n_k ρ_d ρ_n
          let β_lo := vBoxBeta v_k d_k ρ_d e_L e_R ext_rest (v_k 2 - ε)
          let β_hi := vBoxBeta v_k d_k ρ_d e_L e_R ext_rest (v_k 2 + ε)
          3 ≤ β_lo.length ∧
          β_lo.length = β_hi.length ∧
          (∀ θ : ℝ,
            lerpChain2D β_lo β_hi θ =
              vBoxBeta v_k d_k ρ_d e_L e_R ext_rest
                ((1 - θ) * (v_k 2 - ε) + θ * (v_k 2 + ε))) ∧
          (∀ i : Fin (β_lo.length - 1),
            ∀ hi0 : i.val < β_hi.length, ∀ hi1 : i.val + 1 < β_hi.length,
            ∃ κ : ℝ, 0 < κ ∧
              (β_hi[i.val + 1]'hi1 - β_hi[i.val]'hi0) =
                κ • (β_lo[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt) -
                     β_lo[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))) ∧
          (∀ θ ∈ Set.Icc (0 : ℝ) 1,
            ∀ hblo0 : 0 < β_lo.length, ∀ hbloL : β_lo.length - 1 < β_lo.length,
            ∀ hbhi0 : 0 < β_hi.length, ∀ hbhiL : β_hi.length - 1 < β_hi.length,
            let z := (1 - θ) * (v_k 2 - ε) + θ * (v_k 2 + ε)
            let β_θ := lerpChain2D β_lo β_hi θ
            let aR_θ := (1 - θ) • (β_lo[0]'hblo0) + θ • (β_hi[0]'hbhi0)
            let aL_θ := (1 - θ) • (β_lo[β_lo.length - 1]'hbloL) +
                        θ • (β_hi[β_hi.length - 1]'hbhiL)
            IsSimplePoly2D β_θ ∧
            (∀ p ∈ polyChainSet2D β_θ \ {aR_θ, aL_θ},
              |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2 ∧ p ∉ B_k) ∧
            surfCarrier K ∩ {y : R3 | y 2 = z ∧ (y 0, y 1) ∉ B_k_open} =
              liftPt2D z '' polyChainSet2D β_θ) :=
by
  classical
  intro K hConf R₀ z_prev z_next v_k C_lo C_hi u_lo u_hi e_L e_R down_u up_w ext_rest
    d_k ρ_d ρ_n ε_k hBound hSpec ε hε
  dsimp only
  let c_k : ℝ × ℝ := (v_k 0, v_k 1)
  let n_k : ℝ × ℝ := (-d_k.2, d_k.1)
  let B_k : Set (ℝ × ℝ) := rotRect2D c_k d_k n_k ρ_d ρ_n
  let B_k_open : Set (ℝ × ℝ) := openRotRect2D c_k d_k n_k ρ_d ρ_n
  let z_lo : ℝ := v_k 2 - ε
  let z_hi : ℝ := v_k 2 + ε
  let β_lo : List (ℝ × ℝ) := vBoxBeta v_k d_k ρ_d e_L e_R ext_rest z_lo
  let β_hi : List (ℝ × ℝ) := vBoxBeta v_k d_k ρ_d e_L e_R ext_rest z_hi
  let C_lo' : List (R3 × R3) := rotEdgeList C_lo u_lo
  let ext_full : List (R3 × R3) := [e_R] ++ ext_rest ++ [e_L]
  let N : ℕ := ext_rest.length
  let r_m : ℕ := down_u.length

  rcases hConf with ⟨_, hConf_noncol, _, hConf_inter⟩
  rcases hSpec with
    ⟨_, hε_k, _, _, hz_prev_gap, hz_next_gap, _, hρ_d, hρ_n, _,
     hdown_len, hup_len, _, hClo'_eq, _, hClo', _, hVertTrichot,
     hdown0, hdownLast, hup0, hupLast, hdownZ, hupZ, hextZ,
     htL_ex, htR_ex, _, _, hStarClass, hNonIncAvoid, _, _, hBoxZ⟩
  rcases hClo' with ⟨_, _, _, _, _, hClo_adj, hClo_cover, _, hClo_inter⟩

  
  have hGet2DIdx : ∀ (L : List (ℝ × ℝ)) (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    intro L a b ha hb hab; subst hab; rfl
  have hGetEdgeIdx : ∀ (L : List (R3 × R3)) (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    intro L a b ha hb hab; subst hab; rfl
  have hGetEdgeEqList : ∀ (L₁ L₂ : List (R3 × R3)) (hEq : L₁ = L₂) (i : ℕ)
      (h₁ : i < L₁.length) (h₂ : i < L₂.length),
      L₁[i]'h₁ = L₂[i]'h₂ := by
    intro L₁ L₂ hEq i h₁ h₂; subst hEq; rfl
  have hGet2DEqList : ∀ (L₁ L₂ : List (ℝ × ℝ)) (hEq : L₁ = L₂) (i : ℕ)
      (h₁ : i < L₁.length) (h₂ : i < L₂.length),
      L₁[i]'h₁ = L₂[i]'h₂ := by
    intro L₁ L₂ hEq i h₁ h₂; subst hEq; rfl

  have hExtLen : ext_full.length = N + 2 := by
    dsimp only [ext_full, N]; simp
  have hExt0 : ∀ h0 : 0 < ext_full.length, ext_full[0]'h0 = e_R := by
    intro h0
    rw [hGetEdgeEqList _ ([e_R] ++ ext_rest ++ [e_L]) rfl 0 h0 (by simp)]
    rw [List.getElem_append_left (by simp), List.getElem_append_left (by simp)]
    rfl
  have hExtLast : ∀ hL : N + 1 < ext_full.length, ext_full[N + 1]'hL = e_L := by
    intro hL
    rw [hGetEdgeEqList _ ([e_R] ++ ext_rest ++ [e_L]) rfl (N + 1) hL (by dsimp only [N]; simp)]
    dsimp only [N]
    rw [List.getElem_append_right (by simp)]
    simp

  have hBetaDef : ∀ z : ℝ,
      vBoxBeta v_k d_k ρ_d e_L e_R ext_rest z =
        [vBoxPtR2D v_k d_k ρ_d e_R z] ++
          (([e_R] ++ ext_rest ++ [e_L]).map (sliceEdgePt2D z)) ++
          [vBoxPtL2D v_k d_k ρ_d e_L z] := fun _ => rfl
  have hBetaLen : ∀ z : ℝ, (vBoxBeta v_k d_k ρ_d e_L e_R ext_rest z).length = N + 4 := by
    intro z; dsimp only [vBoxBeta, N]; simp
  have hBeta0 : ∀ (z : ℝ) (h0 : 0 < (vBoxBeta v_k d_k ρ_d e_L e_R ext_rest z).length),
      (vBoxBeta v_k d_k ρ_d e_L e_R ext_rest z)[0]'h0 = vBoxPtR2D v_k d_k ρ_d e_R z := by
    intro z h0
    have h0_b : 0 < ([vBoxPtR2D v_k d_k ρ_d e_R z] ++
        (([e_R] ++ ext_rest ++ [e_L]).map (sliceEdgePt2D z)) ++
        [vBoxPtL2D v_k d_k ρ_d e_L z]).length := by simp
    refine (hGet2DEqList _ _ (hBetaDef z) 0 h0 h0_b).trans ?_
    rw [List.getElem_append_left (by simp), List.getElem_append_left (by simp)]
    rfl
  have hBetaMid : ∀ (z : ℝ) (k : ℕ) (hk : k < ext_full.length)
      (h1k : 1 + k < (vBoxBeta v_k d_k ρ_d e_L e_R ext_rest z).length),
      (vBoxBeta v_k d_k ρ_d e_L e_R ext_rest z)[1 + k]'h1k =
        sliceEdgePt2D z (ext_full[k]'hk) := by
    intro z k hk h1k
    have hk_bound : 1 + k < ([vBoxPtR2D v_k d_k ρ_d e_R z] ++
        (([e_R] ++ ext_rest ++ [e_L]).map (sliceEdgePt2D z)) ++
        [vBoxPtL2D v_k d_k ρ_d e_L z]).length := by
      simp [ext_full] at hk ⊢; omega
    have hlt1 : 1 + k < ([vBoxPtR2D v_k d_k ρ_d e_R z] ++
        (([e_R] ++ ext_rest ++ [e_L]).map (sliceEdgePt2D z))).length := by
      simp [ext_full] at hk ⊢; omega
    refine (hGet2DEqList _ _ (hBetaDef z) (1 + k) h1k hk_bound).trans ?_
    rw [List.getElem_append_left hlt1, List.getElem_append_right (by simp)]
    rw [List.getElem_map]
    congr 1
    exact hGetEdgeIdx ext_full _ k _ hk (by simp)
  have hBetaLast : ∀ (z : ℝ)
      (hL : N + 3 < (vBoxBeta v_k d_k ρ_d e_L e_R ext_rest z).length),
      (vBoxBeta v_k d_k ρ_d e_L e_R ext_rest z)[N + 3]'hL =
        vBoxPtL2D v_k d_k ρ_d e_L z := by
    intro z hL
    have hL_bound : N + 3 < ([vBoxPtR2D v_k d_k ρ_d e_R z] ++
        (([e_R] ++ ext_rest ++ [e_L]).map (sliceEdgePt2D z)) ++
        [vBoxPtL2D v_k d_k ρ_d e_L z]).length := by dsimp only [N]; simp
    have hle : ([vBoxPtR2D v_k d_k ρ_d e_R z] ++
        (([e_R] ++ ext_rest ++ [e_L]).map (sliceEdgePt2D z))).length ≤
        N + 3 := by dsimp only [N]; simp
    refine (hGet2DEqList _ _ (hBetaDef z) (N + 3) hL hL_bound).trans ?_
    rw [List.getElem_append_right hle]
    have hsub : N + 3 -
        ([vBoxPtR2D v_k d_k ρ_d e_R z] ++
          (([e_R] ++ ext_rest ++ [e_L]).map (sliceEdgePt2D z))).length = 0 := by
      dsimp only [N]; simp
    exact (hGet2DIdx [vBoxPtL2D v_k d_k ρ_d e_L z] _ 0 _ (by simp) hsub).trans rfl

  
  have hClo'Len : C_lo'.length = r_m + N + 2 := by
    dsimp only [C_lo', r_m, N]
    rw [hClo'_eq]
    simp; omega
  have hClo'_split : C_lo' =
      ([e_L] ++ down_u.map (fun u => (u, v_k))) ++ ([e_R] ++ ext_rest) := by
    dsimp only [C_lo']
    rw [hClo'_eq, List.append_assoc]
  have hClo'0 : ∀ h0 : 0 < C_lo'.length, C_lo'[0]'h0 = e_L := by
    intro h0
    rw [hGetEdgeEqList _ _ hClo'_split 0 h0 (by simp)]
    rw [List.getElem_append_left (by simp), List.getElem_append_left (by simp)]
    rfl
  have hClo'Down : ∀ (s : ℕ) (hs : s < r_m) (h1s : 1 + s < C_lo'.length),
      C_lo'[1 + s]'h1s = (down_u[s]'hs, v_k) := by
    intro s hs h1s
    have hltL : 1 + s < ([e_L] ++ down_u.map (fun u => (u, v_k))).length := by
      simp [r_m] at hs ⊢; omega
    rw [hGetEdgeEqList _ _ hClo'_split (1 + s) h1s (by simp [r_m] at hs ⊢; omega)]
    rw [List.getElem_append_left hltL, List.getElem_append_right (by simp)]
    rw [List.getElem_map]
    simp
  have hClo'Ext : ∀ (k : ℕ) (hk : k < N + 1) (hidx : 1 + r_m + k < C_lo'.length)
      (hk_ext : k < ext_full.length),
      C_lo'[1 + r_m + k]'hidx = ext_full[k]'hk_ext := by
    intro k hk hidx hk_ext
    have hleL : ([e_L] ++ down_u.map (fun u => (u, v_k))).length ≤ 1 + r_m + k := by
      simp [r_m]; omega
    have hsub : 1 + r_m + k - ([e_L] ++ down_u.map (fun u => (u, v_k))).length = k := by
      simp [r_m]; omega
    rw [hGetEdgeEqList _ _ hClo'_split (1 + r_m + k) hidx (by simp [r_m, N] at hk ⊢; omega)]
    rw [List.getElem_append_right hleL]
    have hk_rhs : k < ([e_R] ++ ext_rest).length := by simp [N] at hk ⊢; omega
    rw [hGetEdgeIdx ([e_R] ++ ext_rest) _ k _ hk_rhs hsub]
    dsimp only [ext_full]
    rw [List.getElem_append_left hk_rhs]
  have hClo'ExtNext : ∀ (k : ℕ) (hk : k < N + 1)
      (hnext : (1 + r_m + k + 1) % C_lo'.length < C_lo'.length)
      (hk1_ext : k + 1 < ext_full.length),
      C_lo'[(1 + r_m + k + 1) % C_lo'.length]'hnext = ext_full[k + 1]'hk1_ext := by
    intro k hk hnext hk1_ext
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hltN | rfl
    · have hmod : (1 + r_m + k + 1) % C_lo'.length = 1 + r_m + (k + 1) := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [hGetEdgeIdx C_lo' _ (1 + r_m + (k + 1)) hnext (by omega) hmod]
      exact hClo'Ext (k + 1) (by omega) (by omega) hk1_ext
    · have hmod : (1 + r_m + N + 1) % C_lo'.length = 0 := by
        rw [show 1 + r_m + N + 1 = C_lo'.length by omega, Nat.mod_self]
      rw [hGetEdgeIdx C_lo' _ 0 hnext (by omega) hmod, hClo'0 (by omega), hExtLast hk1_ext]

  have hExtShareAndTri : ∀ (k : ℕ) (hk1 : k + 1 < ext_full.length),
      let e₀ := ext_full[k]'(Nat.lt_of_succ_lt hk1)
      let e₁ := ext_full[k + 1]'hk1
      (e₀.1 = e₁.1 ∨ e₀.2 = e₁.2) ∧
      ∃ t ∈ K, surfTriVerts t = ({e₀.1, e₀.2} : Set R3) ∪ {e₁.1, e₁.2} := by
    intro k hk1
    have hk : k < N + 1 := by omega
    have hidx : 1 + r_m + k < C_lo'.length := by omega
    obtain ⟨hshare, t, htK, htV⟩ := hClo_adj ⟨1 + r_m + k, hidx⟩
    dsimp only at hshare htV ⊢
    rw [hClo'Ext k hk hidx (Nat.lt_of_succ_lt hk1),
        hClo'ExtNext k hk _ hk1] at hshare htV
    exact ⟨hshare, t, htK, htV⟩

  
  have hLen3 : 3 ≤ β_lo.length := by
    dsimp only [β_lo]; rw [hBetaLen]; omega
  have hLenEq : β_lo.length = β_hi.length := by
    dsimp only [β_lo, β_hi]; rw [hBetaLen, hBetaLen]

  have hAffSlice2D : ∀ (z₁ z₂ θ : ℝ) (e : R3 × R3),
      (1 - θ) • sliceEdgePt2D z₁ e + θ • sliceEdgePt2D z₂ e =
        sliceEdgePt2D ((1 - θ) * z₁ + θ * z₂) e := by
    intro z₁ z₂ θ e
    ext
    · simp only [sliceEdgePt2D, sliceEdgePt3D]
      change (1 - θ) * (e.1 0 + ((z₁ - e.1 2) / (e.2 2 - e.1 2)) * (e.2 0 - e.1 0)) +
          θ * (e.1 0 + ((z₂ - e.1 2) / (e.2 2 - e.1 2)) * (e.2 0 - e.1 0)) =
        e.1 0 + ((((1 - θ) * z₁ + θ * z₂) - e.1 2) / (e.2 2 - e.1 2)) * (e.2 0 - e.1 0)
      simp only [div_eq_mul_inv]
      ring
    · simp only [sliceEdgePt2D, sliceEdgePt3D]
      change (1 - θ) * (e.1 1 + ((z₁ - e.1 2) / (e.2 2 - e.1 2)) * (e.2 1 - e.1 1)) +
          θ * (e.1 1 + ((z₂ - e.1 2) / (e.2 2 - e.1 2)) * (e.2 1 - e.1 1)) =
        e.1 1 + ((((1 - θ) * z₁ + θ * z₂) - e.1 2) / (e.2 2 - e.1 2)) * (e.2 1 - e.1 1)
      simp only [div_eq_mul_inv]
      ring

  have hAffPtR2D : ∀ (z₁ z₂ θ : ℝ),
      (1 - θ) • vBoxPtR2D v_k d_k ρ_d e_R z₁ + θ • vBoxPtR2D v_k d_k ρ_d e_R z₂ =
        vBoxPtR2D v_k d_k ρ_d e_R ((1 - θ) * z₁ + θ * z₂) := by
    intro z₁ z₂ θ
    let z_m := (1 - θ) * z₁ + θ * z₂
    let Δ_R := sliceEdgePt2D (v_k 2) e_R - c_k
    have hTauAff : vBoxTauR c_k d_k Δ_R ρ_d e_R z_m =
        (1 - θ) * vBoxTauR c_k d_k Δ_R ρ_d e_R z₁ +
        θ * vBoxTauR c_k d_k Δ_R ρ_d e_R z₂ := by
      have hSl := hAffSlice2D z₁ z₂ θ e_R
      have hSl1 : (sliceEdgePt2D z_m e_R).1 =
          (1 - θ) * (sliceEdgePt2D z₁ e_R).1 + θ * (sliceEdgePt2D z₂ e_R).1 :=
        (congrArg Prod.fst hSl).symm
      have hSl2 : (sliceEdgePt2D z_m e_R).2 =
          (1 - θ) * (sliceEdgePt2D z₁ e_R).2 + θ * (sliceEdgePt2D z₂ e_R).2 :=
        (congrArg Prod.snd hSl).symm
      simp only [vBoxTauR, dot2D, Prod.fst_sub, Prod.snd_sub, div_eq_mul_inv]
      rw [hSl1, hSl2]
      ring
    have hSl := hAffSlice2D z₁ z₂ θ e_R
    have hSl1 : (sliceEdgePt2D z_m e_R).1 =
        (1 - θ) * (sliceEdgePt2D z₁ e_R).1 + θ * (sliceEdgePt2D z₂ e_R).1 :=
      (congrArg Prod.fst hSl).symm
    have hSl2 : (sliceEdgePt2D z_m e_R).2 =
        (1 - θ) * (sliceEdgePt2D z₁ e_R).2 + θ * (sliceEdgePt2D z₂ e_R).2 :=
      (congrArg Prod.snd hSl).symm
    ext
    · change (1 - θ) * ((sliceEdgePt2D z₁ e_R).1 -
          vBoxTauR c_k d_k Δ_R ρ_d e_R z₁ * ((sliceEdgePt3D (v_k 2) e_R) 0 - v_k 0)) +
        θ * ((sliceEdgePt2D z₂ e_R).1 -
          vBoxTauR c_k d_k Δ_R ρ_d e_R z₂ * ((sliceEdgePt3D (v_k 2) e_R) 0 - v_k 0)) =
        (sliceEdgePt2D z_m e_R).1 -
          vBoxTauR c_k d_k Δ_R ρ_d e_R z_m * ((sliceEdgePt3D (v_k 2) e_R) 0 - v_k 0)
      rw [hSl1, hTauAff]; ring
    · change (1 - θ) * ((sliceEdgePt2D z₁ e_R).2 -
          vBoxTauR c_k d_k Δ_R ρ_d e_R z₁ * ((sliceEdgePt3D (v_k 2) e_R) 1 - v_k 1)) +
        θ * ((sliceEdgePt2D z₂ e_R).2 -
          vBoxTauR c_k d_k Δ_R ρ_d e_R z₂ * ((sliceEdgePt3D (v_k 2) e_R) 1 - v_k 1)) =
        (sliceEdgePt2D z_m e_R).2 -
          vBoxTauR c_k d_k Δ_R ρ_d e_R z_m * ((sliceEdgePt3D (v_k 2) e_R) 1 - v_k 1)
      rw [hSl2, hTauAff]; ring

  have hAffPtL2D : ∀ (z₁ z₂ θ : ℝ),
      (1 - θ) • vBoxPtL2D v_k d_k ρ_d e_L z₁ + θ • vBoxPtL2D v_k d_k ρ_d e_L z₂ =
        vBoxPtL2D v_k d_k ρ_d e_L ((1 - θ) * z₁ + θ * z₂) := by
    intro z₁ z₂ θ
    let z_m := (1 - θ) * z₁ + θ * z₂
    let Δ_L := sliceEdgePt2D (v_k 2) e_L - c_k
    have hTauAff : vBoxTauL c_k d_k Δ_L ρ_d e_L z_m =
        (1 - θ) * vBoxTauL c_k d_k Δ_L ρ_d e_L z₁ +
        θ * vBoxTauL c_k d_k Δ_L ρ_d e_L z₂ := by
      have hSl := hAffSlice2D z₁ z₂ θ e_L
      have hSl1 : (sliceEdgePt2D z_m e_L).1 =
          (1 - θ) * (sliceEdgePt2D z₁ e_L).1 + θ * (sliceEdgePt2D z₂ e_L).1 :=
        (congrArg Prod.fst hSl).symm
      have hSl2 : (sliceEdgePt2D z_m e_L).2 =
          (1 - θ) * (sliceEdgePt2D z₁ e_L).2 + θ * (sliceEdgePt2D z₂ e_L).2 :=
        (congrArg Prod.snd hSl).symm
      simp only [vBoxTauL, dot2D, Prod.fst_sub, Prod.snd_sub, div_eq_mul_inv]
      rw [hSl1, hSl2]
      ring
    have hSl := hAffSlice2D z₁ z₂ θ e_L
    have hSl1 : (sliceEdgePt2D z_m e_L).1 =
        (1 - θ) * (sliceEdgePt2D z₁ e_L).1 + θ * (sliceEdgePt2D z₂ e_L).1 :=
      (congrArg Prod.fst hSl).symm
    have hSl2 : (sliceEdgePt2D z_m e_L).2 =
        (1 - θ) * (sliceEdgePt2D z₁ e_L).2 + θ * (sliceEdgePt2D z₂ e_L).2 :=
      (congrArg Prod.snd hSl).symm
    ext
    · change (1 - θ) * ((sliceEdgePt2D z₁ e_L).1 -
          vBoxTauL c_k d_k Δ_L ρ_d e_L z₁ * ((sliceEdgePt3D (v_k 2) e_L) 0 - v_k 0)) +
        θ * ((sliceEdgePt2D z₂ e_L).1 -
          vBoxTauL c_k d_k Δ_L ρ_d e_L z₂ * ((sliceEdgePt3D (v_k 2) e_L) 0 - v_k 0)) =
        (sliceEdgePt2D z_m e_L).1 -
          vBoxTauL c_k d_k Δ_L ρ_d e_L z_m * ((sliceEdgePt3D (v_k 2) e_L) 0 - v_k 0)
      rw [hSl1, hTauAff]; ring
    · change (1 - θ) * ((sliceEdgePt2D z₁ e_L).2 -
          vBoxTauL c_k d_k Δ_L ρ_d e_L z₁ * ((sliceEdgePt3D (v_k 2) e_L) 1 - v_k 1)) +
        θ * ((sliceEdgePt2D z₂ e_L).2 -
          vBoxTauL c_k d_k Δ_L ρ_d e_L z₂ * ((sliceEdgePt3D (v_k 2) e_L) 1 - v_k 1)) =
        (sliceEdgePt2D z_m e_L).2 -
          vBoxTauL c_k d_k Δ_L ρ_d e_L z_m * ((sliceEdgePt3D (v_k 2) e_L) 1 - v_k 1)
      rw [hSl2, hTauAff]; ring

  have hZipMapSnoc : ∀ (f : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ))
      (g₁ g₂ g₃ : (R3 × R3) → (ℝ × ℝ)) (b₁ b₂ b₃ : ℝ × ℝ)
      (L : List (R3 × R3)),
      (∀ e : R3 × R3, f (g₁ e) (g₂ e) = g₃ e) →
      f b₁ b₂ = b₃ →
      List.zipWith f (L.map g₁ ++ [b₁]) (L.map g₂ ++ [b₂]) = L.map g₃ ++ [b₃] := by
    intro f g₁ g₂ g₃ b₁ b₂ b₃ L hg hb
    induction L with
    | nil => simp [hb]
    | cons e es ih => simp [hg e, ih]

  have hLerpBeta : ∀ θ : ℝ,
      lerpChain2D β_lo β_hi θ =
        vBoxBeta v_k d_k ρ_d e_L e_R ext_rest ((1 - θ) * z_lo + θ * z_hi) := by
    intro θ
    let z_m := (1 - θ) * z_lo + θ * z_hi
    change List.zipWith (fun a b : ℝ × ℝ => (1 - θ) • a + θ • b)
        (vBoxPtR2D v_k d_k ρ_d e_R z_lo ::
          (ext_full.map (sliceEdgePt2D z_lo) ++ [vBoxPtL2D v_k d_k ρ_d e_L z_lo]))
        (vBoxPtR2D v_k d_k ρ_d e_R z_hi ::
          (ext_full.map (sliceEdgePt2D z_hi) ++ [vBoxPtL2D v_k d_k ρ_d e_L z_hi])) =
      vBoxPtR2D v_k d_k ρ_d e_R z_m ::
        (ext_full.map (sliceEdgePt2D z_m) ++ [vBoxPtL2D v_k d_k ρ_d e_L z_m])
    rw [List.zipWith_cons_cons, hAffPtR2D z_lo z_hi θ]
    congr 1
    exact hZipMapSnoc _ _ _ _ _ _ _ ext_full
      (hAffSlice2D z_lo z_hi θ) (hAffPtL2D z_lo z_hi θ)

  have hSliceTopForm : ∀ (z : ℝ) (e : R3 × R3) (c : Fin 3),
      e.2 2 - e.1 2 ≠ 0 →
      (sliceEdgePt3D z e) c =
        e.2 c + ((e.2 2 - z) / (e.2 2 - e.1 2)) * (e.1 c - e.2 c) := by
    intro z e c hD
    dsimp only [sliceEdgePt3D]
    change e.1 c + ((z - e.1 2) / (e.2 2 - e.1 2)) * (e.2 c - e.1 c) =
      e.2 c + ((e.2 2 - z) / (e.2 2 - e.1 2)) * (e.1 c - e.2 c)
    field_simp [hD]
    ring

  have hz_lo_Icc : z_lo ∈ Set.Icc (v_k 2 - ε_k) (v_k 2 + ε_k) :=
    ⟨by dsimp only [z_lo]; linarith [hε.2], by dsimp only [z_lo]; linarith [hε.1, hε_k]⟩
  have hz_hi_Icc : z_hi ∈ Set.Icc (v_k 2 - ε_k) (v_k 2 + ε_k) :=
    ⟨by dsimp only [z_hi]; linarith [hε.1, hε_k], by dsimp only [z_hi]; linarith [hε.2]⟩

  have hPar : ∀ i : Fin (β_lo.length - 1),
      ∀ hi0 : i.val < β_hi.length, ∀ hi1 : i.val + 1 < β_hi.length,
      ∃ κ : ℝ, 0 < κ ∧
        (β_hi[i.val + 1]'hi1 - β_hi[i.val]'hi0) =
          κ • (β_lo[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt) -
               β_lo[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _))) := by
    intro i hi0 hi1
    have hlo_len : β_lo.length = N + 4 := hBetaLen z_lo
    have hi_lt : i.val < N + 3 := by
      have := i.isLt; omega
    have hlo0_b : i.val < β_lo.length := Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)
    have hlo1_b : i.val + 1 < β_lo.length := Nat.add_lt_of_lt_sub i.isLt
    rcases hBoxZ z_lo hz_lo_Icc with ⟨hTauL_lo, hTauR_lo, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    rcases hBoxZ z_hi hz_hi_Icc with ⟨hTauL_hi, hTauR_hi, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    by_cases h0 : i.val = 0
    · 
      let Δ_R := sliceEdgePt2D (v_k 2) e_R - c_k
      have hEdge0 : ∀ z : ℝ,
          sliceEdgePt2D z e_R - vBoxPtR2D v_k d_k ρ_d e_R z =
            (vBoxTauR c_k d_k Δ_R ρ_d e_R z) • Δ_R := by
        intro z
        ext
        · change (sliceEdgePt3D z e_R) 0 -
              ((sliceEdgePt3D z e_R) 0 -
                vBoxTauR c_k d_k Δ_R ρ_d e_R z * ((sliceEdgePt3D (v_k 2) e_R) 0 - v_k 0)) =
            vBoxTauR c_k d_k Δ_R ρ_d e_R z * ((sliceEdgePt3D (v_k 2) e_R) 0 - v_k 0)
          ring
        · change (sliceEdgePt3D z e_R) 1 -
              ((sliceEdgePt3D z e_R) 1 -
                vBoxTauR c_k d_k Δ_R ρ_d e_R z * ((sliceEdgePt3D (v_k 2) e_R) 1 - v_k 1)) =
            vBoxTauR c_k d_k Δ_R ρ_d e_R z * ((sliceEdgePt3D (v_k 2) e_R) 1 - v_k 1)
          ring
      have hb_lo0 : β_lo[i.val]'hlo0_b = vBoxPtR2D v_k d_k ρ_d e_R z_lo := by
        rw [hGet2DIdx β_lo i.val 0 hlo0_b (by dsimp only [β_lo]; rw [hBetaLen]; omega) h0]
        exact hBeta0 z_lo _
      have hb_hi0 : β_hi[i.val]'hi0 = vBoxPtR2D v_k d_k ρ_d e_R z_hi := by
        rw [hGet2DIdx β_hi i.val 0 hi0 (by dsimp only [β_hi]; rw [hBetaLen]; omega) h0]
        exact hBeta0 z_hi _
      have hb_lo1 : β_lo[i.val + 1]'hlo1_b = sliceEdgePt2D z_lo e_R := by
        rw [hGet2DIdx β_lo (i.val + 1) (1 + 0) hlo1_b
          (by dsimp only [β_lo]; rw [hBetaLen]; omega) (by omega)]
        rw [hBetaMid z_lo 0 (by omega) _, hExt0]
      have hb_hi1 : β_hi[i.val + 1]'hi1 = sliceEdgePt2D z_hi e_R := by
        rw [hGet2DIdx β_hi (i.val + 1) (1 + 0) hi1
          (by dsimp only [β_hi]; rw [hBetaLen]; omega) (by omega)]
        rw [hBetaMid z_hi 0 (by omega) _, hExt0]
      refine ⟨vBoxTauR c_k d_k Δ_R ρ_d e_R z_hi / vBoxTauR c_k d_k Δ_R ρ_d e_R z_lo,
        div_pos hTauR_hi hTauR_lo, ?_⟩
      rw [hb_hi1, hb_hi0, hb_lo1, hb_lo0, hEdge0 z_hi, hEdge0 z_lo, smul_smul,
        div_mul_cancel₀ _ (ne_of_gt hTauR_lo)]
    · by_cases hlast : i.val = N + 2
      · 
        let Δ_L := sliceEdgePt2D (v_k 2) e_L - c_k
        have hEdgeLast : ∀ z : ℝ,
            vBoxPtL2D v_k d_k ρ_d e_L z - sliceEdgePt2D z e_L =
              (-vBoxTauL c_k d_k Δ_L ρ_d e_L z) • Δ_L := by
          intro z
          ext
          · change ((sliceEdgePt3D z e_L) 0 -
                vBoxTauL c_k d_k Δ_L ρ_d e_L z * ((sliceEdgePt3D (v_k 2) e_L) 0 - v_k 0)) -
              (sliceEdgePt3D z e_L) 0 =
              (-vBoxTauL c_k d_k Δ_L ρ_d e_L z) * ((sliceEdgePt3D (v_k 2) e_L) 0 - v_k 0)
            ring
          · change ((sliceEdgePt3D z e_L) 1 -
                vBoxTauL c_k d_k Δ_L ρ_d e_L z * ((sliceEdgePt3D (v_k 2) e_L) 1 - v_k 1)) -
              (sliceEdgePt3D z e_L) 1 =
              (-vBoxTauL c_k d_k Δ_L ρ_d e_L z) * ((sliceEdgePt3D (v_k 2) e_L) 1 - v_k 1)
            ring
        have hb_lo0 : β_lo[i.val]'hlo0_b = sliceEdgePt2D z_lo e_L := by
          rw [hGet2DIdx β_lo i.val (1 + (N + 1)) hlo0_b
            (by dsimp only [β_lo]; rw [hBetaLen]; omega) (by omega)]
          rw [hBetaMid z_lo (N + 1) (by omega) _, hExtLast]
        have hb_hi0 : β_hi[i.val]'hi0 = sliceEdgePt2D z_hi e_L := by
          rw [hGet2DIdx β_hi i.val (1 + (N + 1)) hi0
            (by dsimp only [β_hi]; rw [hBetaLen]; omega) (by omega)]
          rw [hBetaMid z_hi (N + 1) (by omega) _, hExtLast]
        have hb_lo1 : β_lo[i.val + 1]'hlo1_b = vBoxPtL2D v_k d_k ρ_d e_L z_lo := by
          rw [hGet2DIdx β_lo (i.val + 1) (N + 3) hlo1_b
            (by dsimp only [β_lo]; rw [hBetaLen]; omega) (by omega)]
          exact hBetaLast z_lo _
        have hb_hi1 : β_hi[i.val + 1]'hi1 = vBoxPtL2D v_k d_k ρ_d e_L z_hi := by
          rw [hGet2DIdx β_hi (i.val + 1) (N + 3) hi1
            (by dsimp only [β_hi]; rw [hBetaLen]; omega) (by omega)]
          exact hBetaLast z_hi _
        refine ⟨vBoxTauL c_k d_k Δ_L ρ_d e_L z_hi / vBoxTauL c_k d_k Δ_L ρ_d e_L z_lo,
          div_pos hTauL_hi hTauL_lo, ?_⟩
        rw [hb_hi1, hb_hi0, hb_lo1, hb_lo0, hEdgeLast z_hi, hEdgeLast z_lo, smul_smul,
          mul_neg, div_mul_cancel₀ _ (ne_of_gt hTauL_lo)]
      · 
        let k : ℕ := i.val - 1
        have hk1 : k + 1 < ext_full.length := by omega
        have hk0 : k < ext_full.length := Nat.lt_of_succ_lt hk1
        let e₀ := ext_full[k]'hk0
        let e₁ := ext_full[k + 1]'hk1
        have hb_lo0 : β_lo[i.val]'hlo0_b = sliceEdgePt2D z_lo e₀ := by
          rw [hGet2DIdx β_lo i.val (1 + k) hlo0_b
            (by dsimp only [β_lo]; rw [hBetaLen]; omega) (by omega)]
          exact hBetaMid z_lo k hk0 _
        have hb_hi0 : β_hi[i.val]'hi0 = sliceEdgePt2D z_hi e₀ := by
          rw [hGet2DIdx β_hi i.val (1 + k) hi0
            (by dsimp only [β_hi]; rw [hBetaLen]; omega) (by omega)]
          exact hBetaMid z_hi k hk0 _
        have hb_lo1 : β_lo[i.val + 1]'hlo1_b = sliceEdgePt2D z_lo e₁ := by
          rw [hGet2DIdx β_lo (i.val + 1) (1 + (k + 1)) hlo1_b
            (by dsimp only [β_lo]; rw [hBetaLen]; omega) (by omega)]
          exact hBetaMid z_lo (k + 1) hk1 _
        have hb_hi1 : β_hi[i.val + 1]'hi1 = sliceEdgePt2D z_hi e₁ := by
          rw [hGet2DIdx β_hi (i.val + 1) (1 + (k + 1)) hi1
            (by dsimp only [β_hi]; rw [hBetaLen]; omega) (by omega)]
          exact hBetaMid z_hi (k + 1) hk1 _
        have he₀_z := hextZ e₀ (List.getElem_mem hk0)
        have he₁_z := hextZ e₁ (List.getElem_mem hk1)
        obtain ⟨hshare, _⟩ := hExtShareAndTri k hk1
        rcases hshare with hbot | htop
        · 
          have hlo_pos : 0 < z_lo - e₀.1 2 := by dsimp only [z_lo]; linarith [hε.2, he₀_z.1]
          have hhi_pos : 0 < z_hi - e₀.1 2 := by dsimp only [z_hi]; linarith [hε.1, hε_k, he₀_z.1]
          refine ⟨(z_hi - e₀.1 2) / (z_lo - e₀.1 2), div_pos hhi_pos hlo_pos, ?_⟩
          rw [hb_hi1, hb_hi0, hb_lo1, hb_lo0]
          have hmul : ((z_hi - e₀.1 2) / (z_lo - e₀.1 2)) * (z_lo - e₀.1 2) = z_hi - e₀.1 2 :=
            div_mul_cancel₀ _ (ne_of_gt hlo_pos)
          ext
          · simp only [sliceEdgePt2D, sliceEdgePt3D]
            change (e₁.1 0 + ((z_hi - e₁.1 2) / (e₁.2 2 - e₁.1 2)) * (e₁.2 0 - e₁.1 0)) -
                (e₀.1 0 + ((z_hi - e₀.1 2) / (e₀.2 2 - e₀.1 2)) * (e₀.2 0 - e₀.1 0)) =
              ((z_hi - e₀.1 2) / (z_lo - e₀.1 2)) *
                ((e₁.1 0 + ((z_lo - e₁.1 2) / (e₁.2 2 - e₁.1 2)) * (e₁.2 0 - e₁.1 0)) -
                 (e₀.1 0 + ((z_lo - e₀.1 2) / (e₀.2 2 - e₀.1 2)) * (e₀.2 0 - e₀.1 0)))
            rw [← hbot]
            linear_combination
              (((e₁.2 0 - e₀.1 0) / (e₁.2 2 - e₀.1 2)) -
               ((e₀.2 0 - e₀.1 0) / (e₀.2 2 - e₀.1 2))) * hmul.symm
          · simp only [sliceEdgePt2D, sliceEdgePt3D]
            change (e₁.1 1 + ((z_hi - e₁.1 2) / (e₁.2 2 - e₁.1 2)) * (e₁.2 1 - e₁.1 1)) -
                (e₀.1 1 + ((z_hi - e₀.1 2) / (e₀.2 2 - e₀.1 2)) * (e₀.2 1 - e₀.1 1)) =
              ((z_hi - e₀.1 2) / (z_lo - e₀.1 2)) *
                ((e₁.1 1 + ((z_lo - e₁.1 2) / (e₁.2 2 - e₁.1 2)) * (e₁.2 1 - e₁.1 1)) -
                 (e₀.1 1 + ((z_lo - e₀.1 2) / (e₀.2 2 - e₀.1 2)) * (e₀.2 1 - e₀.1 1)))
            rw [← hbot]
            linear_combination
              (((e₁.2 1 - e₀.1 1) / (e₁.2 2 - e₀.1 2)) -
               ((e₀.2 1 - e₀.1 1) / (e₀.2 2 - e₀.1 2))) * hmul.symm
        · 
          have hlo_pos : 0 < e₀.2 2 - z_lo := by dsimp only [z_lo]; linarith [hε.1, hε_k, he₀_z.2]
          have hhi_pos : 0 < e₀.2 2 - z_hi := by dsimp only [z_hi]; linarith [hε.2, he₀_z.2]
          have hD₀ : e₀.2 2 - e₀.1 2 ≠ 0 := by linarith [he₀_z.1, he₀_z.2, hε_k]
          have hD₁ : e₁.2 2 - e₁.1 2 ≠ 0 := by linarith [he₁_z.1, he₁_z.2, hε_k]
          refine ⟨(e₀.2 2 - z_hi) / (e₀.2 2 - z_lo), div_pos hhi_pos hlo_pos, ?_⟩
          rw [hb_hi1, hb_hi0, hb_lo1, hb_lo0]
          have hmul : ((e₀.2 2 - z_hi) / (e₀.2 2 - z_lo)) * (e₀.2 2 - z_lo) = e₀.2 2 - z_hi :=
            div_mul_cancel₀ _ (ne_of_gt hlo_pos)
          ext
          · change (sliceEdgePt3D z_hi e₁) 0 - (sliceEdgePt3D z_hi e₀) 0 =
              ((e₀.2 2 - z_hi) / (e₀.2 2 - z_lo)) *
                ((sliceEdgePt3D z_lo e₁) 0 - (sliceEdgePt3D z_lo e₀) 0)
            rw [hSliceTopForm z_hi e₁ 0 hD₁, hSliceTopForm z_hi e₀ 0 hD₀,
                hSliceTopForm z_lo e₁ 0 hD₁, hSliceTopForm z_lo e₀ 0 hD₀, ← htop]
            linear_combination
              (((e₁.1 0 - e₀.2 0) / (e₀.2 2 - e₁.1 2)) -
               ((e₀.1 0 - e₀.2 0) / (e₀.2 2 - e₀.1 2))) * hmul.symm
          · change (sliceEdgePt3D z_hi e₁) 1 - (sliceEdgePt3D z_hi e₀) 1 =
              ((e₀.2 2 - z_hi) / (e₀.2 2 - z_lo)) *
                ((sliceEdgePt3D z_lo e₁) 1 - (sliceEdgePt3D z_lo e₀) 1)
            rw [hSliceTopForm z_hi e₁ 1 hD₁, hSliceTopForm z_hi e₀ 1 hD₀,
                hSliceTopForm z_lo e₁ 1 hD₁, hSliceTopForm z_lo e₀ 1 hD₀, ← htop]
            linear_combination
              (((e₁.1 1 - e₀.2 1) / (e₀.2 2 - e₁.1 2)) -
               ((e₀.1 1 - e₀.2 1) / (e₀.2 2 - e₀.1 2))) * hmul.symm

  
  let δ2D : ℝ × ℝ → ℝ := fun p => dot2D (p - c_k) d_k
  let ν2D : ℝ × ℝ → ℝ := fun p => dot2D (p - c_k) n_k
  have hδAff : ∀ (p q : ℝ × ℝ) (a b : ℝ), a + b = 1 →
      δ2D (a • p + b • q) = a * δ2D p + b * δ2D q := by
    intro p q a b hab
    have hb : b = 1 - a := by linarith
    subst hb
    simp only [δ2D, dot2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hνAff : ∀ (p q : ℝ × ℝ) (a b : ℝ), a + b = 1 →
      ν2D (a • p + b • q) = a * ν2D p + b * ν2D q := by
    intro p q a b hab
    have hb : b = 1 - a := by linarith
    subst hb
    simp only [ν2D, dot2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hMemBk : ∀ p : ℝ × ℝ, p ∈ B_k ↔ |δ2D p| ≤ ρ_d ∧ |ν2D p| ≤ ρ_n := fun _ => Iff.rfl
  have hMemBkOpen : ∀ p : ℝ × ℝ, p ∈ B_k_open ↔ |δ2D p| < ρ_d ∧ |ν2D p| < ρ_n := fun _ => Iff.rfl
  have hCkInOpen : c_k ∈ B_k_open := by
    rw [hMemBkOpen]
    have h1 : δ2D c_k = 0 := by simp [δ2D, dot2D]
    have h2 : ν2D c_k = 0 := by simp [ν2D, dot2D]
    rw [h1, h2, abs_zero]
    exact ⟨hρ_d, hρ_n⟩
  have hConvBk : Convex ℝ B_k := by
    intro p hp q hq a b ha hb hab
    rw [hMemBk] at hp hq ⊢
    refine ⟨?_, ?_⟩
    · rw [hδAff p q a b hab]
      calc |a * δ2D p + b * δ2D q|
          ≤ |a * δ2D p| + |b * δ2D q| := abs_add_le _ _
        _ = a * |δ2D p| + b * |δ2D q| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * ρ_d + b * ρ_d :=
            add_le_add (mul_le_mul_of_nonneg_left hp.1 ha) (mul_le_mul_of_nonneg_left hq.1 hb)
        _ = ρ_d := by linear_combination ρ_d * hab
    · rw [hνAff p q a b hab]
      calc |a * ν2D p + b * ν2D q|
          ≤ |a * ν2D p| + |b * ν2D q| := abs_add_le _ _
        _ = a * |ν2D p| + b * |ν2D q| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * ρ_n + b * ρ_n :=
            add_le_add (mul_le_mul_of_nonneg_left hp.2 ha) (mul_le_mul_of_nonneg_left hq.2 hb)
        _ = ρ_n := by linear_combination ρ_n * hab
  have hConvBkOpen : Convex ℝ B_k_open := by
    intro p hp q hq a b ha hb hab
    rw [hMemBkOpen] at hp hq ⊢
    refine ⟨?_, ?_⟩
    · rw [hδAff p q a b hab]
      have htri : |a * δ2D p + b * δ2D q| ≤ a * |δ2D p| + b * |δ2D q| := by
        calc |a * δ2D p + b * δ2D q|
            ≤ |a * δ2D p| + |b * δ2D q| := abs_add_le _ _
          _ = a * |δ2D p| + b * |δ2D q| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      have hsum_d : a * ρ_d + b * ρ_d = ρ_d := by linear_combination ρ_d * hab
      rcases lt_or_eq_of_le ha with ha_pos | ha_zero
      · have h1 : a * |δ2D p| < a * ρ_d := mul_lt_mul_of_pos_left hp.1 ha_pos
        have h2 : b * |δ2D q| ≤ b * ρ_d := mul_le_mul_of_nonneg_left (le_of_lt hq.1) hb
        linarith
      · have hb_pos : 0 < b := by linarith
        have h1 : a * |δ2D p| ≤ a * ρ_d := mul_le_mul_of_nonneg_left (le_of_lt hp.1) ha
        have h2 : b * |δ2D q| < b * ρ_d := mul_lt_mul_of_pos_left hq.1 hb_pos
        linarith
    · rw [hνAff p q a b hab]
      have htri : |a * ν2D p + b * ν2D q| ≤ a * |ν2D p| + b * |ν2D q| := by
        calc |a * ν2D p + b * ν2D q|
            ≤ |a * ν2D p| + |b * ν2D q| := abs_add_le _ _
          _ = a * |ν2D p| + b * |ν2D q| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      have hsum_n : a * ρ_n + b * ρ_n = ρ_n := by linear_combination ρ_n * hab
      rcases lt_or_eq_of_le ha with ha_pos | ha_zero
      · have h1 : a * |ν2D p| < a * ρ_n := mul_lt_mul_of_pos_left hp.2 ha_pos
        have h2 : b * |ν2D q| ≤ b * ρ_n := mul_le_mul_of_nonneg_left (le_of_lt hq.2) hb
        linarith
      · have hb_pos : 0 < b := by linarith
        have h1 : a * |ν2D p| ≤ a * ρ_n := mul_le_mul_of_nonneg_left (le_of_lt hp.2) ha
        have h2 : b * |ν2D q| < b * ρ_n := mul_lt_mul_of_pos_left hq.2 hb_pos
        linarith

  have hLiftAff : ∀ (z : ℝ) (p q : ℝ × ℝ) (a b : ℝ), a + b = 1 →
      liftPt2D z (a • p + b • q) = a • liftPt2D z p + b • liftPt2D z q := by
    intro z p q a b hab
    ext i
    fin_cases i <;> simp [liftPt2D, BraidClosure.mkR3]
    linear_combination -z * hab
  have hLiftCoord : ∀ (z : ℝ) (p : ℝ × ℝ),
      (liftPt2D z p) 0 = p.1 ∧ (liftPt2D z p) 1 = p.2 ∧ (liftPt2D z p) 2 = z := by
    intro z p
    simp [liftPt2D, BraidClosure.mkR3]
  have hLiftOfZ : ∀ (y : R3) (z : ℝ), y 2 = z → liftPt2D z (y 0, y 1) = y := by
    intro y z hyz
    ext i
    fin_cases i <;> simp [liftPt2D, BraidClosure.mkR3, hyz]
  have hLiftSegSub : ∀ (z : ℝ) (p q : ℝ × ℝ) (S : Set R3),
      Convex ℝ S → liftPt2D z p ∈ S → liftPt2D z q ∈ S →
      ∀ x ∈ segment ℝ p q, liftPt2D z x ∈ S := by
    intro z p q S hConv hp hq x hx
    rcases hx with ⟨a, b, ha, hb, hab, rfl⟩
    rw [hLiftAff z p q a b hab]
    exact hConv hp hq ha hb hab

  have hSlicePtInSeg : ∀ (z : ℝ) (e : R3 × R3),
      e.1 2 < z → z < e.2 2 →
      liftPt2D z (sliceEdgePt2D z e) = sliceEdgePt3D z e ∧
      sliceEdgePt3D z e ∈ segment ℝ e.1 e.2 := by
    intro z e hlo hhi
    have hD_pos : 0 < e.2 2 - e.1 2 := by linarith
    have hD_ne : e.2 2 - e.1 2 ≠ 0 := ne_of_gt hD_pos
    have hz_eq : (sliceEdgePt3D z e) 2 = z := by
      dsimp only [sliceEdgePt3D]
      change e.1 2 + ((z - e.1 2) / (e.2 2 - e.1 2)) * (e.2 2 - e.1 2) = z
      rw [div_mul_cancel₀ _ hD_ne]
      ring
    refine ⟨hLiftOfZ (sliceEdgePt3D z e) z hz_eq, ?_⟩
    let b := (z - e.1 2) / (e.2 2 - e.1 2)
    have hb0 : 0 ≤ b := div_nonneg (by linarith) (le_of_lt hD_pos)
    have hb1 : b ≤ 1 := le_of_lt ((div_lt_one hD_pos).mpr (by linarith))
    refine ⟨1 - b, b, by linarith, hb0, by ring, ?_⟩
    ext i
    dsimp only [sliceEdgePt3D, b]
    change (1 - (z - e.1 2) / (e.2 2 - e.1 2)) * e.1 i +
        ((z - e.1 2) / (e.2 2 - e.1 2)) * e.2 i =
      e.1 i + ((z - e.1 2) / (e.2 2 - e.1 2)) * (e.2 i - e.1 i)
    ring

  have hSegUniqueSlice : ∀ (z : ℝ) (e : R3 × R3) (y : R3),
      e.1 2 < z → z < e.2 2 → y ∈ segment ℝ e.1 e.2 → y 2 = z →
      y = sliceEdgePt3D z e := by
    intro z e y hlo hhi hy hyz
    rcases hy with ⟨a, b, _, _, hab, rfl⟩
    have ha : a = 1 - b := by linarith
    have hD_ne : e.2 2 - e.1 2 ≠ 0 := by linarith
    have hy2 : (a • e.1 + b • e.2) 2 = a * e.1 2 + b * e.2 2 := rfl
    rw [hy2, ha] at hyz
    have hb_eq : b = (z - e.1 2) / (e.2 2 - e.1 2) := by
      rw [eq_div_iff hD_ne]
      linarith
    ext i
    dsimp only [sliceEdgePt3D]
    change a * e.1 i + b * e.2 i = e.1 i + ((z - e.1 2) / (e.2 2 - e.1 2)) * (e.2 i - e.1 i)
    rw [ha, ← hb_eq]
    ring

  have hConvZLe : ∀ c : ℝ, Convex ℝ {x : R3 | x 2 ≤ c} := by
    intro c x hx y hy a b ha hb hab
    change a * x 2 + b * y 2 ≤ c
    have hx' : x 2 ≤ c := hx
    have hy' : y 2 ≤ c := hy
    calc a * x 2 + b * y 2
        ≤ a * c + b * c :=
          add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
      _ = c := by linear_combination c * hab
  have hConvZGe : ∀ c : ℝ, Convex ℝ {x : R3 | c ≤ x 2} := by
    intro c x hx y hy a b ha hb hab
    change c ≤ a * x 2 + b * y 2
    have hx' : c ≤ x 2 := hx
    have hy' : c ≤ y 2 := hy
    calc c = a * c + b * c := by linear_combination -c * hab
      _ ≤ a * x 2 + b * y 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)

  have hMemConvexHull3 : ∀ (v₀ v₁ v₂ x : R3),
      x ∈ convexHull ℝ ({v₀, v₁, v₂} : Set R3) →
      ∃ l₀ l₁ l₂ : ℝ, 0 ≤ l₀ ∧ 0 ≤ l₁ ∧ 0 ≤ l₂ ∧ l₀ + l₁ + l₂ = 1 ∧
        x = l₀ • v₀ + l₁ • v₁ + l₂ • v₂ := by
    intro v₀ v₁ v₂ x hx
    let S : Set R3 := {w : R3 | ∃ l₀ l₁ l₂ : ℝ,
      0 ≤ l₀ ∧ 0 ≤ l₁ ∧ 0 ≤ l₂ ∧ l₀ + l₁ + l₂ = 1 ∧ w = l₀ • v₀ + l₁ • v₁ + l₂ • v₂}
    have hSub : ({v₀, v₁, v₂} : Set R3) ⊆ S := by
      intro w hw
      rcases hw with rfl | rfl | rfl
      · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩
    have hConvS : Convex ℝ S := by
      rintro w₁ ⟨l₀, l₁, l₂, hl₀, hl₁, hl₂, hlsum, rfl⟩
        w₂ ⟨m₀, m₁, m₂, hm₀, hm₁, hm₂, hmsum, rfl⟩ a b ha hb hab
      refine ⟨a * l₀ + b * m₀, a * l₁ + b * m₁, a * l₂ + b * m₂,
        by positivity, by positivity, by positivity, by nlinarith, ?_⟩
      ext i
      change a * (l₀ * v₀ i + l₁ * v₁ i + l₂ * v₂ i) +
          b * (m₀ * v₀ i + m₁ * v₁ i + m₂ * v₂ i) =
        (a * l₀ + b * m₀) * v₀ i + (a * l₁ + b * m₁) * v₁ i + (a * l₂ + b * m₂) * v₂ i
      ring
    exact convexHull_min hSub hConvS hx

  have hTriSlice2D : ∀ (z : ℝ) (e₀ e₁ : R3 × R3) (x : R3),
      (e₀.1 = e₁.1 ∨ e₀.2 = e₁.2) →
      e₀.1 2 < z → z < e₀.2 2 → e₁.1 2 < z → z < e₁.2 2 →
      x ∈ convexHull ℝ (({e₀.1, e₀.2} : Set R3) ∪ {e₁.1, e₁.2}) →
      x 2 = z →
      (x 0, x 1) ∈ segment ℝ (sliceEdgePt2D z e₀) (sliceEdgePt2D z e₁) := by
    intro z e₀ e₁ x hsh he₀_lo he₀_hi he₁_lo he₁_hi hx hxz
    rcases hsh with hbot | htop
    · have hSetEq : (({e₀.1, e₀.2} : Set R3) ∪ {e₁.1, e₁.2}) = {e₀.1, e₀.2, e₁.2} := by
        rw [← hbot]; ext v; simp; tauto
      rw [hSetEq] at hx
      obtain ⟨l₀, l₁, l₂, hl₀, hl₁, hl₂, hlsum, rfl⟩ := hMemConvexHull3 e₀.1 e₀.2 e₁.2 x hx
      have hx2 : (l₀ • e₀.1 + l₁ • e₀.2 + l₂ • e₁.2) 2 =
          l₀ * e₀.1 2 + l₁ * e₀.2 2 + l₂ * e₁.2 2 := rfl
      rw [hx2] at hxz
      have hz_pos : 0 < z - e₀.1 2 := by linarith
      have hz_ne : z - e₀.1 2 ≠ 0 := ne_of_gt hz_pos
      have hD₀ : e₀.2 2 - e₀.1 2 ≠ 0 := by linarith
      have hD₁ : e₁.2 2 - e₀.1 2 ≠ 0 := by linarith [hbot]
      let μ₀ := l₁ * (e₀.2 2 - e₀.1 2) / (z - e₀.1 2)
      let μ₁ := l₂ * (e₁.2 2 - e₀.1 2) / (z - e₀.1 2)
      have hμ₀ : 0 ≤ μ₀ := div_nonneg (mul_nonneg hl₁ (by linarith)) (le_of_lt hz_pos)
      have hμ₁ : 0 ≤ μ₁ := div_nonneg (mul_nonneg hl₂ (by linarith [hbot])) (le_of_lt hz_pos)
      have hμsum : μ₀ + μ₁ = 1 := by
        dsimp only [μ₀, μ₁]
        rw [← add_div, div_eq_one_iff_eq hz_ne]
        linear_combination hxz - (e₀.1 2) * hlsum
      refine ⟨μ₀, μ₁, hμ₀, hμ₁, hμsum, ?_⟩
      have hc0 : μ₀ * ((z - e₀.1 2) / (e₀.2 2 - e₀.1 2)) = l₁ := by
        dsimp only [μ₀]; field_simp [hz_ne, hD₀]
      have hc1 : μ₁ * ((z - e₀.1 2) / (e₁.2 2 - e₀.1 2)) = l₂ := by
        dsimp only [μ₁]; field_simp [hz_ne, hD₁]
      ext
      · simp only [sliceEdgePt2D, sliceEdgePt3D]
        change μ₀ * (e₀.1 0 + ((z - e₀.1 2) / (e₀.2 2 - e₀.1 2)) * (e₀.2 0 - e₀.1 0)) +
            μ₁ * (e₁.1 0 + ((z - e₁.1 2) / (e₁.2 2 - e₁.1 2)) * (e₁.2 0 - e₁.1 0)) =
          l₀ * e₀.1 0 + l₁ * e₀.2 0 + l₂ * e₁.2 0
        rw [← hbot]
        linear_combination
          (e₀.2 0 - e₀.1 0) * hc0 + (e₁.2 0 - e₀.1 0) * hc1 +
          e₀.1 0 * (hμsum.trans hlsum.symm)
      · simp only [sliceEdgePt2D, sliceEdgePt3D]
        change μ₀ * (e₀.1 1 + ((z - e₀.1 2) / (e₀.2 2 - e₀.1 2)) * (e₀.2 1 - e₀.1 1)) +
            μ₁ * (e₁.1 1 + ((z - e₁.1 2) / (e₁.2 2 - e₁.1 2)) * (e₁.2 1 - e₁.1 1)) =
          l₀ * e₀.1 1 + l₁ * e₀.2 1 + l₂ * e₁.2 1
        rw [← hbot]
        linear_combination
          (e₀.2 1 - e₀.1 1) * hc0 + (e₁.2 1 - e₀.1 1) * hc1 +
          e₀.1 1 * (hμsum.trans hlsum.symm)
    · have hSetEq : (({e₀.1, e₀.2} : Set R3) ∪ {e₁.1, e₁.2}) = {e₀.2, e₀.1, e₁.1} := by
        rw [← htop]; ext v; simp; tauto
      rw [hSetEq] at hx
      obtain ⟨l₀, l₁, l₂, hl₀, hl₁, hl₂, hlsum, rfl⟩ := hMemConvexHull3 e₀.2 e₀.1 e₁.1 x hx
      have hx2 : (l₀ • e₀.2 + l₁ • e₀.1 + l₂ • e₁.1) 2 =
          l₀ * e₀.2 2 + l₁ * e₀.1 2 + l₂ * e₁.1 2 := rfl
      rw [hx2] at hxz
      have hz_pos : 0 < e₀.2 2 - z := by linarith
      have hz_ne : e₀.2 2 - z ≠ 0 := ne_of_gt hz_pos
      have hD₀ : e₀.2 2 - e₀.1 2 ≠ 0 := by linarith
      have hD₁ : e₁.2 2 - e₁.1 2 ≠ 0 := by linarith
      have hD₁' : e₀.2 2 - e₁.1 2 ≠ 0 := by linarith [htop]
      let μ₀ := l₁ * (e₀.2 2 - e₀.1 2) / (e₀.2 2 - z)
      let μ₁ := l₂ * (e₀.2 2 - e₁.1 2) / (e₀.2 2 - z)
      have hμ₀ : 0 ≤ μ₀ := div_nonneg (mul_nonneg hl₁ (by linarith)) (le_of_lt hz_pos)
      have hμ₁ : 0 ≤ μ₁ := div_nonneg (mul_nonneg hl₂ (by linarith [htop])) (le_of_lt hz_pos)
      have hμsum : μ₀ + μ₁ = 1 := by
        dsimp only [μ₀, μ₁]
        rw [← add_div, div_eq_one_iff_eq hz_ne]
        linear_combination (e₀.2 2) * hlsum - hxz
      refine ⟨μ₀, μ₁, hμ₀, hμ₁, hμsum, ?_⟩
      have hc0 : μ₀ * ((e₀.2 2 - z) / (e₀.2 2 - e₀.1 2)) = l₁ := by
        dsimp only [μ₀]; field_simp [hz_ne, hD₀]
      have hc1 : μ₁ * ((e₀.2 2 - z) / (e₀.2 2 - e₁.1 2)) = l₂ := by
        dsimp only [μ₁]; field_simp [hz_ne, hD₁']
      ext
      · change μ₀ * (sliceEdgePt3D z e₀) 0 + μ₁ * (sliceEdgePt3D z e₁) 0 =
          l₀ * e₀.2 0 + l₁ * e₀.1 0 + l₂ * e₁.1 0
        rw [hSliceTopForm z e₀ 0 hD₀, hSliceTopForm z e₁ 0 hD₁, ← htop]
        linear_combination
          (e₀.1 0 - e₀.2 0) * hc0 + (e₁.1 0 - e₀.2 0) * hc1 +
          e₀.2 0 * (hμsum.trans hlsum.symm)
      · change μ₀ * (sliceEdgePt3D z e₀) 1 + μ₁ * (sliceEdgePt3D z e₁) 1 =
          l₀ * e₀.2 1 + l₁ * e₀.1 1 + l₂ * e₁.1 1
        rw [hSliceTopForm z e₀ 1 hD₀, hSliceTopForm z e₁ 1 hD₁, ← htop]
        linear_combination
          (e₀.1 1 - e₀.2 1) * hc0 + (e₁.1 1 - e₀.2 1) * hc1 +
          e₀.2 1 * (hμsum.trans hlsum.symm)

  have hTriSliceCrit2D : ∀ (e : R3 × R3) (x : R3),
      e.1 2 < v_k 2 → v_k 2 < e.2 2 →
      x ∈ convexHull ℝ ({v_k, e.1, e.2} : Set R3) →
      x 2 = v_k 2 →
      (x 0, x 1) ∈ segment ℝ c_k (sliceEdgePt2D (v_k 2) e) := by
    intro e x hlo hhi hx hxz
    obtain ⟨l₀, l₁, l₂, hl₀, hl₁, hl₂, hlsum, rfl⟩ := hMemConvexHull3 v_k e.1 e.2 x hx
    have hx2 : (l₀ • v_k + l₁ • e.1 + l₂ • e.2) 2 = l₀ * v_k 2 + l₁ * e.1 2 + l₂ * e.2 2 := rfl
    rw [hx2] at hxz
    have hD_ne : e.2 2 - e.1 2 ≠ 0 := by linarith
    let μ := l₁ + l₂
    have hl₂_eq : μ * ((v_k 2 - e.1 2) / (e.2 2 - e.1 2)) = l₂ := by
      dsimp only [μ]
      rw [← mul_div_assoc, div_eq_iff hD_ne]
      linear_combination (v_k 2) * hlsum - hxz
    refine ⟨l₀, μ, hl₀, by linarith, by dsimp only [μ]; linarith, ?_⟩
    have hμ_def : μ = l₁ + l₂ := rfl
    ext
    · simp only [c_k, sliceEdgePt2D, sliceEdgePt3D]
      change l₀ * v_k 0 + μ * (e.1 0 + ((v_k 2 - e.1 2) / (e.2 2 - e.1 2)) * (e.2 0 - e.1 0)) =
        l₀ * v_k 0 + l₁ * e.1 0 + l₂ * e.2 0
      linear_combination (e.2 0 - e.1 0) * hl₂_eq + e.1 0 * hμ_def
    · simp only [c_k, sliceEdgePt2D, sliceEdgePt3D]
      change l₀ * v_k 1 + μ * (e.1 1 + ((v_k 2 - e.1 2) / (e.2 2 - e.1 2)) * (e.2 1 - e.1 1)) =
        l₀ * v_k 1 + l₁ * e.1 1 + l₂ * e.2 1
      linear_combination (e.2 1 - e.1 1) * hl₂_eq + e.1 1 * hμ_def

  have hBoxExit : ∀ (q_in q_out a p : ℝ × ℝ),
      q_in ∈ B_k_open →
      |δ2D a| = ρ_d → |ν2D a| < ρ_n →
      ρ_d < |δ2D q_out| →
      a ∈ segment ℝ q_in q_out →
      p ∈ segment ℝ q_in q_out →
      p ∉ B_k_open →
      p ∈ segment ℝ a q_out := by
    intro q_in q_out a p hqin ha_d ha_n hqout_d ha_seg hp_seg hp_not
    rw [hMemBkOpen] at hqin
    rcases ha_seg with ⟨u₀, u₁, hu₀, hu₁, husum, ha_eq⟩
    rcases hp_seg with ⟨t₀, t₁, ht₀, ht₁, htsum, hp_eq⟩
    have hu₁_pos : 0 < u₁ := by
      rcases lt_or_eq_of_le hu₁ with hpos | rfl
      · exact hpos
      · have hu₀_one : u₀ = 1 := by linarith
        rw [hu₀_one, one_smul, zero_smul, add_zero] at ha_eq
        rw [← ha_eq] at ha_d
        linarith [hqin.1]
    have hu₀_pos : 0 < u₀ := by
      rcases lt_or_eq_of_le hu₀ with hpos | rfl
      · exact hpos
      · have hu₁_one : u₁ = 1 := by linarith
        rw [zero_smul, zero_add, hu₁_one, one_smul] at ha_eq
        rw [← ha_eq] at ha_d
        linarith
    have hu₁_le_t₁ : u₁ ≤ t₁ := by
      by_contra hlt
      push_neg at hlt
      let s := t₁ / u₁
      have hs0 : 0 ≤ s := div_nonneg ht₁ (le_of_lt hu₁_pos)
      have hs1 : s < 1 := (div_lt_one hu₁_pos).mpr hlt
      have h1s_pos : 0 < 1 - s := by linarith
      have hs_mul : s * u₁ = t₁ := div_mul_cancel₀ _ (ne_of_gt hu₁_pos)
      have hp_comb : p = (1 - s) • q_in + s • a := by
        rw [← hp_eq, ← ha_eq]
        have hu₀_eq : u₀ = 1 - u₁ := by linarith
        have ht₀_eq : t₀ = 1 - t₁ := by linarith
        rw [hu₀_eq, ht₀_eq]
        ext
        · change (1 - t₁) * q_in.1 + t₁ * q_out.1 =
            (1 - s) * q_in.1 + s * ((1 - u₁) * q_in.1 + u₁ * q_out.1)
          linear_combination (q_out.1 - q_in.1) * hs_mul.symm
        · change (1 - t₁) * q_in.2 + t₁ * q_out.2 =
            (1 - s) * q_in.2 + s * ((1 - u₁) * q_in.2 + u₁ * q_out.2)
          linear_combination (q_out.2 - q_in.2) * hs_mul.symm
      apply hp_not
      rw [hMemBkOpen, hp_comb]
      refine ⟨?_, ?_⟩
      · rw [hδAff q_in a (1 - s) s (by ring)]
        calc |(1 - s) * δ2D q_in + s * δ2D a|
            ≤ |(1 - s) * δ2D q_in| + |s * δ2D a| := abs_add_le _ _
          _ = (1 - s) * |δ2D q_in| + s * |δ2D a| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (le_of_lt h1s_pos), abs_of_nonneg hs0]
          _ < (1 - s) * ρ_d + s * ρ_d := by
              rw [ha_d]
              linarith [mul_lt_mul_of_pos_left hqin.1 h1s_pos]
          _ = ρ_d := by ring
      · rw [hνAff q_in a (1 - s) s (by ring)]
        calc |(1 - s) * ν2D q_in + s * ν2D a|
            ≤ |(1 - s) * ν2D q_in| + |s * ν2D a| := abs_add_le _ _
          _ = (1 - s) * |ν2D q_in| + s * |ν2D a| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (le_of_lt h1s_pos), abs_of_nonneg hs0]
          _ < (1 - s) * ρ_n + s * ρ_n := by
              have h1 := mul_lt_mul_of_pos_left hqin.2 h1s_pos
              have h2 := mul_le_mul_of_nonneg_left (le_of_lt ha_n) hs0
              linarith
          _ = ρ_n := by ring
    have h1u₁_pos : 0 < 1 - u₁ := by linarith
    let w := (t₁ - u₁) / (1 - u₁)
    have hw0 : 0 ≤ w := div_nonneg (by linarith) (le_of_lt h1u₁_pos)
    have hw1 : w ≤ 1 := (div_le_one h1u₁_pos).mpr (by linarith)
    have hw_mul : w * (1 - u₁) = t₁ - u₁ := div_mul_cancel₀ _ (ne_of_gt h1u₁_pos)
    refine ⟨1 - w, w, by linarith, hw0, by ring, ?_⟩
    rw [← hp_eq, ← ha_eq]
    have hu₀_eq : u₀ = 1 - u₁ := by linarith
    have ht₀_eq : t₀ = 1 - t₁ := by linarith
    rw [hu₀_eq, ht₀_eq]
    ext
    · change (1 - w) * ((1 - u₁) * q_in.1 + u₁ * q_out.1) + w * q_out.1 =
        (1 - t₁) * q_in.1 + t₁ * q_out.1
      linear_combination (q_out.1 - q_in.1) * hw_mul
    · change (1 - w) * ((1 - u₁) * q_in.2 + u₁ * q_out.2) + w * q_out.2 =
        (1 - t₁) * q_in.2 + t₁ * q_out.2
      linear_combination (q_out.2 - q_in.2) * hw_mul

  
  have hSingleHeight : ∀ z ∈ Set.Icc (v_k 2 - ε_k) (v_k 2 + ε_k),
      let β_z := vBoxBeta v_k d_k ρ_d e_L e_R ext_rest z
      let aR_z := vBoxPtR2D v_k d_k ρ_d e_R z
      let aL_z := vBoxPtL2D v_k d_k ρ_d e_L z
      IsSimplePoly2D β_z ∧
      (∀ p ∈ polyChainSet2D β_z \ {aR_z, aL_z},
        |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2 ∧ p ∉ B_k) ∧
      surfCarrier K ∩ {y : R3 | y 2 = z ∧ (y 0, y 1) ∉ B_k_open} =
        liftPt2D z '' polyChainSet2D β_z := by
    intro z hz
    dsimp only
    let β_z := vBoxBeta v_k d_k ρ_d e_L e_R ext_rest z
    let aR_z := vBoxPtR2D v_k d_k ρ_d e_R z
    let aL_z := vBoxPtL2D v_k d_k ρ_d e_L z
    let AL_z := vBoxPtL3D v_k d_k ρ_d e_L z
    let AR_z := vBoxPtR3D v_k d_k ρ_d e_R z
    let qR_z := sliceEdgePt2D z e_R
    let qL_z := sliceEdgePt2D z e_L
    have hz_abs : |z - v_k 2| ≤ ε_k := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hz_gt_prev : z_prev < z := by linarith [hz.1]
    have hz_lt_next : z < z_next := by linarith [hz.2]
    rcases hBoxZ z hz with
      ⟨_, _, hAL_hull, hAR_hull, hAL_z, hAR_z, hAL_lift, hAR_lift,
       haL_d, haL_n, haR_d, haR_n, hqL_d, hqR_d, hFanDown, hFanUp⟩
    obtain ⟨t_L, htL_K, htL_V⟩ := htL_ex
    obtain ⟨t_R, htR_K, htR_V⟩ := htR_ex
    have hLenBz : β_z.length = N + 4 := hBetaLen z
    have hPosBz : 0 < β_z.length := by omega

    let cycSeg : ℕ → Set (ℝ × ℝ) := fun m =>
      if hm : m < β_z.length then
        segment ℝ (β_z[m]'hm) (β_z[(m + 1) % β_z.length]'(Nat.mod_lt _ hPosBz))
      else ∅
    have hCycSegEq : ∀ (m : ℕ) (hm : m < β_z.length),
        cycSeg m = segment ℝ (β_z[m]'hm) (β_z[(m + 1) % β_z.length]'(Nat.mod_lt _ hPosBz)) :=
      fun m hm => dif_pos hm
    have hCycSegOpen : ∀ (m : ℕ) (hm1 : m + 1 < β_z.length),
        cycSeg m = segment ℝ (β_z[m]'(Nat.lt_of_succ_lt hm1)) (β_z[m + 1]'hm1) := by
      intro m hm1
      rw [hCycSegEq m (Nat.lt_of_succ_lt hm1)]
      congr 1
      exact hGet2DIdx β_z _ _ _ hm1 (Nat.mod_eq_of_lt hm1)

    
    have hCyc0 : cycSeg 0 = segment ℝ aR_z qR_z := by
      rw [hCycSegOpen 0 (by omega)]
      have h0 : β_z[0]'(by omega) = aR_z := hBeta0 z _
      have h1 : β_z[1]'(by omega) = qR_z := by
        rw [hGet2DIdx β_z 1 (1 + 0) _ (by omega) rfl, hBetaMid z 0 (by omega) _, hExt0]
      rw [h0, h1]
    have hCycExt : ∀ (k : ℕ) (hk1 : k + 1 < ext_full.length),
        cycSeg (1 + k) =
          segment ℝ (sliceEdgePt2D z (ext_full[k]'(Nat.lt_of_succ_lt hk1)))
            (sliceEdgePt2D z (ext_full[k + 1]'hk1)) := by
      intro k hk1
      rw [hCycSegOpen (1 + k) (by omega)]
      have h0 : β_z[1 + k]'(by omega) = sliceEdgePt2D z (ext_full[k]'(Nat.lt_of_succ_lt hk1)) :=
        hBetaMid z k (Nat.lt_of_succ_lt hk1) _
      have h1 : β_z[1 + k + 1]'(by omega) = sliceEdgePt2D z (ext_full[k + 1]'hk1) := by
        rw [hGet2DIdx β_z (1 + k + 1) (1 + (k + 1)) _ (by omega) (by omega)]
        exact hBetaMid z (k + 1) hk1 _
      rw [h0, h1]
    have hCycN2 : cycSeg (N + 2) = segment ℝ qL_z aL_z := by
      rw [hCycSegOpen (N + 2) (by omega)]
      have h0 : β_z[N + 2]'(by omega) = qL_z := by
        rw [hGet2DIdx β_z (N + 2) (1 + (N + 1)) _ (by omega) (by omega),
            hBetaMid z (N + 1) (by omega) _, hExtLast]
      have h1 : β_z[N + 2 + 1]'(by omega) = aL_z := by
        rw [hGet2DIdx β_z (N + 2 + 1) (N + 3) _ (by omega) (by omega)]
        exact hBetaLast z _
      rw [h0, h1]
    have hCycN3 : cycSeg (N + 3) = segment ℝ aL_z aR_z := by
      rw [hCycSegEq (N + 3) (by omega)]
      have hmod : (N + 3 + 1) % β_z.length = 0 := by
        rw [show N + 3 + 1 = β_z.length by omega, Nat.mod_self]
      rw [hBetaLast z _, hGet2DIdx β_z _ 0 _ (by omega) hmod, hBeta0 z _]

    
    have haR_in_Bk : aR_z ∈ B_k := by
      rw [hMemBk]
      exact ⟨by change |δ2D aR_z| ≤ ρ_d; rw [show δ2D aR_z = ρ_d from haR_d, abs_of_pos hρ_d],
             le_of_lt haR_n⟩
    have hZone0 : aR_z ≠ qR_z ∧
        (∀ p ∈ cycSeg 0, ρ_d ≤ δ2D p ∧ p ∉ B_k_open ∧ (p ∈ B_k → p = aR_z)) ∧
        (∀ p ∈ cycSeg 0, liftPt2D z p ∈ surfTriHull t_R) := by
      refine ⟨fun hEq => by
        have : δ2D aR_z = δ2D qR_z := congrArg δ2D hEq
        linarith [show δ2D aR_z = ρ_d from haR_d, show ρ_d < δ2D qR_z from hqR_d], ?_, ?_⟩
      · intro p hp
        rw [hCyc0] at hp
        rcases hp with ⟨a, b, ha, hb, hab, rfl⟩
        have haR_d' : δ2D aR_z = ρ_d := haR_d
        have hsum_d : a * ρ_d + b * ρ_d = ρ_d := by linear_combination ρ_d * hab
        have hδp : δ2D (a • aR_z + b • qR_z) = a * ρ_d + b * δ2D qR_z := by
          rw [hδAff aR_z qR_z a b hab, haR_d']
        have hge : ρ_d ≤ δ2D (a • aR_z + b • qR_z) := by
          rw [hδp]
          have h1 : b * ρ_d ≤ b * δ2D qR_z :=
            mul_le_mul_of_nonneg_left (le_of_lt hqR_d) hb
          linarith
        refine ⟨hge, ?_, ?_⟩
        · intro hopen
          rw [hMemBkOpen] at hopen
          linarith [(abs_lt.mp hopen.1).2]
        · intro hbk
          rw [hMemBk] at hbk
          have hle : δ2D (a • aR_z + b • qR_z) ≤ ρ_d := (abs_le.mp hbk.1).2
          rw [hδp] at hle
          have hb_zero : b = 0 := by
            rcases lt_or_eq_of_le hb with hb_pos | hzero
            · exfalso
              have : b * ρ_d < b * δ2D qR_z := mul_lt_mul_of_pos_left hqR_d hb_pos
              linarith
            · exact hzero.symm
          have ha_one : a = 1 := by linarith
          rw [ha_one, hb_zero, one_smul, zero_smul, add_zero]
      · intro p hp
        rw [hCyc0] at hp
        have heR_z := hextZ e_R (by simp)
        obtain ⟨hqR_lift, hqR_seg⟩ :=
          hSlicePtInSeg z e_R (by linarith [heR_z.1]) (by linarith [heR_z.2])
        have hAR_in : liftPt2D z aR_z ∈ surfTriHull t_R := by
          rw [hAR_lift]; dsimp only [surfTriHull]; rwa [htR_V]
        have hqR_in : liftPt2D z qR_z ∈ surfTriHull t_R := by
          rw [hqR_lift]; dsimp only [surfTriHull]; rw [htR_V]
          exact segment_subset_convexHull (by simp) (by simp) hqR_seg
        exact hLiftSegSub z aR_z qR_z (surfTriHull t_R) (convex_convexHull ℝ _) hAR_in hqR_in p hp

    
    have haL_in_Bk : aL_z ∈ B_k := by
      rw [hMemBk]
      have habs : |δ2D aL_z| = ρ_d := by
        change |dot2D (aL_z - c_k) d_k| = ρ_d
        rw [haL_d, abs_neg, abs_of_pos hρ_d]
      exact ⟨le_of_eq habs, le_of_lt haL_n⟩
    have hZone2 : qL_z ≠ aL_z ∧
        (∀ p ∈ cycSeg (N + 2), δ2D p ≤ -ρ_d ∧ p ∉ B_k_open ∧ (p ∈ B_k → p = aL_z)) ∧
        (∀ p ∈ cycSeg (N + 2), liftPt2D z p ∈ surfTriHull t_L) := by
      refine ⟨fun hEq => by
        have : δ2D qL_z = δ2D aL_z := congrArg δ2D hEq
        linarith [show δ2D aL_z = -ρ_d from haL_d, show δ2D qL_z < -ρ_d from hqL_d], ?_, ?_⟩
      · intro p hp
        rw [hCycN2] at hp
        rcases hp with ⟨a, b, ha, hb, hab, rfl⟩
        have haL_d' : δ2D aL_z = -ρ_d := haL_d
        have hsum_d : a * (-ρ_d) + b * (-ρ_d) = -ρ_d := by linear_combination (-ρ_d) * hab
        have hδp : δ2D (a • qL_z + b • aL_z) = a * δ2D qL_z + b * (-ρ_d) := by
          rw [hδAff qL_z aL_z a b hab, haL_d']
        have hle : δ2D (a • qL_z + b • aL_z) ≤ -ρ_d := by
          rw [hδp]
          have h1 : a * δ2D qL_z ≤ a * (-ρ_d) :=
            mul_le_mul_of_nonneg_left (le_of_lt hqL_d) ha
          linarith
        refine ⟨hle, ?_, ?_⟩
        · intro hopen
          rw [hMemBkOpen] at hopen
          linarith [(abs_lt.mp hopen.1).1]
        · intro hbk
          rw [hMemBk] at hbk
          have hge : -ρ_d ≤ δ2D (a • qL_z + b • aL_z) := (abs_le.mp hbk.1).1
          rw [hδp] at hge
          have ha_zero : a = 0 := by
            rcases lt_or_eq_of_le ha with ha_pos | hzero
            · exfalso
              have : a * δ2D qL_z < a * (-ρ_d) := mul_lt_mul_of_pos_left hqL_d ha_pos
              linarith
            · exact hzero.symm
          have hb_one : b = 1 := by linarith
          rw [ha_zero, hb_one, zero_smul, zero_add, one_smul]
      · intro p hp
        rw [hCycN2] at hp
        have heL_z := hextZ e_L (by simp)
        obtain ⟨hqL_lift, hqL_seg⟩ :=
          hSlicePtInSeg z e_L (by linarith [heL_z.1]) (by linarith [heL_z.2])
        have hAL_in : liftPt2D z aL_z ∈ surfTriHull t_L := by
          rw [hAL_lift]; dsimp only [surfTriHull]; rwa [htL_V]
        have hqL_in : liftPt2D z qL_z ∈ surfTriHull t_L := by
          rw [hqL_lift]; dsimp only [surfTriHull]; rw [htL_V]
          exact segment_subset_convexHull (by simp) (by simp) hqL_seg
        exact hLiftSegSub z qL_z aL_z (surfTriHull t_L) (convex_convexHull ℝ _) hqL_in hAL_in p hp

    
    have hZone3 : aL_z ≠ aR_z ∧ ∀ p ∈ cycSeg (N + 3), p ∈ B_k := by
      refine ⟨fun hEq => by
        have : δ2D aL_z = δ2D aR_z := congrArg δ2D hEq
        linarith [show δ2D aL_z = -ρ_d from haL_d, show δ2D aR_z = ρ_d from haR_d], ?_⟩
      intro p hp
      rw [hCycN3] at hp
      exact hConvBk.segment_subset haL_in_Bk haR_in_Bk hp

    
    have hZone1 : ∀ (k : ℕ) (hk1 : k + 1 < ext_full.length),
        let e₀ := ext_full[k]'(Nat.lt_of_succ_lt hk1)
        let e₁ := ext_full[k + 1]'hk1
        sliceEdgePt2D z e₀ ≠ sliceEdgePt2D z e₁ ∧
        (∀ p ∈ cycSeg (1 + k), p ∉ B_k ∧ p ∉ B_k_open) ∧
        ∃ t_k ∈ K,
          surfTriVerts t_k = ({e₀.1, e₀.2} : Set R3) ∪ {e₁.1, e₁.2} ∧
          (∀ v ∈ surfTriVerts t_k, v 2 ≤ z_prev ∨ z_next ≤ v 2) ∧
          (∀ p ∈ cycSeg (1 + k), liftPt2D z p ∈ surfTriHull t_k) := by
      intro k hk1
      let e₀ := ext_full[k]'(Nat.lt_of_succ_lt hk1)
      let e₁ := ext_full[k + 1]'hk1
      obtain ⟨hshare, t_k, ht_k, htV⟩ := hExtShareAndTri k hk1
      dsimp only at hshare htV ⊢
      have he₀_z := hextZ e₀ (List.getElem_mem (Nat.lt_of_succ_lt hk1))
      have he₁_z := hextZ e₁ (List.getElem_mem hk1)
      have hv_z : ∀ v ∈ surfTriVerts t_k, v 2 ≤ z_prev ∨ z_next ≤ v 2 := by
        intro v hv
        rw [htV] at hv
        rcases hv with (rfl | rfl) | (rfl | rfl)
        · exact Or.inl he₀_z.1
        · exact Or.inr he₀_z.2
        · exact Or.inl he₁_z.1
        · exact Or.inr he₁_z.2
      have hvk_not : v_k ∉ surfTriVerts t_k := by
        intro hvk
        rcases hv_z v_k hvk with hlo | hhi <;> linarith
      obtain ⟨hlift₀, hseg₀⟩ :=
        hSlicePtInSeg z e₀ (by linarith [he₀_z.1]) (by linarith [he₀_z.2])
      obtain ⟨hlift₁, hseg₁⟩ :=
        hSlicePtInSeg z e₁ (by linarith [he₁_z.1]) (by linarith [he₁_z.2])
      have hLiftIn : ∀ p ∈ cycSeg (1 + k), liftPt2D z p ∈ surfTriHull t_k := by
        intro p hp
        rw [hCycExt k hk1] at hp
        have hin₀ : liftPt2D z (sliceEdgePt2D z e₀) ∈ surfTriHull t_k := by
          rw [hlift₀]; dsimp only [surfTriHull]; rw [htV]
          exact segment_subset_convexHull (by simp [e₀, e₁]) (by simp [e₀, e₁]) hseg₀
        have hin₁ : liftPt2D z (sliceEdgePt2D z e₁) ∈ surfTriHull t_k := by
          rw [hlift₁]; dsimp only [surfTriHull]; rw [htV]
          exact segment_subset_convexHull (by simp [e₀, e₁]) (by simp [e₀, e₁]) hseg₁
        exact hLiftSegSub z _ _ (surfTriHull t_k) (convex_convexHull ℝ _) hin₀ hin₁ p hp
      have hAvoid : ∀ p ∈ cycSeg (1 + k), p ∉ B_k ∧ p ∉ B_k_open := by
        intro p hp
        have hy := hLiftIn p hp
        have hc := hLiftCoord z p
        have hnotBk : p ∉ B_k := by
          have := hNonIncAvoid t_k ht_k hvk_not (liftPt2D z p) hy (by rw [hc.2.2]; exact hz_abs)
          rwa [hc.1, hc.2.1] at this
        exact ⟨hnotBk, fun ho => hnotBk ⟨le_of_lt (hMemBkOpen p |>.mp ho).1,
          le_of_lt (hMemBkOpen p |>.mp ho).2⟩⟩
      have hNePts : sliceEdgePt2D z e₀ ≠ sliceEdgePt2D z e₁ := by
        intro hEq2D
        have hEq3D : sliceEdgePt3D z e₀ = sliceEdgePt3D z e₁ := by
          rw [← hlift₀, ← hlift₁, hEq2D]
        apply hConf_noncol t_k ht_k
        rw [collinear_iff_exists_forall_eq_smul_vadd]
        rcases hshare with hbot | htop
        · let α₀ := (z - e₀.1 2) / (e₀.2 2 - e₀.1 2)
          let α₁ := (z - e₁.1 2) / (e₁.2 2 - e₁.1 2)
          have hα₁_pos : 0 < α₁ :=
            div_pos (by linarith [he₁_z.1]) (by linarith [he₁_z.1, he₁_z.2])
          have hα₁_ne : α₁ ≠ 0 := ne_of_gt hα₁_pos
          have hVec : α₁ • (e₁.2 - e₀.1) = α₀ • (e₀.2 - e₀.1) := by
            have htmp : e₀.1 + α₀ • (e₀.2 - e₀.1) = e₁.1 + α₁ • (e₁.2 - e₁.1) := hEq3D
            rw [← hbot] at htmp
            exact (add_left_cancel htmp).symm
          refine ⟨e₀.1, e₀.2 - e₀.1, fun v hv => ?_⟩
          rw [htV, ← hbot] at hv
          rcases hv with (rfl | rfl) | (rfl | rfl)
          · exact ⟨0, by simp [e₀, e₁]⟩
          · exact ⟨1, by simp [e₀, e₁]⟩
          · exact ⟨0, by simp [e₀, e₁]⟩
          · refine ⟨α₁⁻¹ * α₀, ?_⟩
            change e₁.2 = (α₁⁻¹ * α₀) • (e₀.2 - e₀.1) + e₀.1
            rw [mul_smul, ← hVec, smul_smul, inv_mul_cancel₀ hα₁_ne, one_smul, sub_add_cancel]
        · let β₀ := (e₀.2 2 - z) / (e₀.2 2 - e₀.1 2)
          let β₁ := (e₁.2 2 - z) / (e₁.2 2 - e₁.1 2)
          have hD₀ : e₀.2 2 - e₀.1 2 ≠ 0 := by linarith [he₀_z.1, he₀_z.2]
          have hD₁ : e₁.2 2 - e₁.1 2 ≠ 0 := by linarith [he₁_z.1, he₁_z.2]
          have hβ₁_pos : 0 < β₁ :=
            div_pos (by linarith [he₁_z.2]) (by linarith [he₁_z.1, he₁_z.2])
          have hβ₁_ne : β₁ ≠ 0 := ne_of_gt hβ₁_pos
          have hTop₀ : sliceEdgePt3D z e₀ = e₀.2 + β₀ • (e₀.1 - e₀.2) := by
            ext c; exact hSliceTopForm z e₀ c hD₀
          have hTop₁ : sliceEdgePt3D z e₁ = e₁.2 + β₁ • (e₁.1 - e₁.2) := by
            ext c; exact hSliceTopForm z e₁ c hD₁
          have hVec : β₁ • (e₁.1 - e₀.2) = β₀ • (e₀.1 - e₀.2) := by
            rw [hTop₀, hTop₁, ← htop] at hEq3D
            exact (add_left_cancel hEq3D).symm
          refine ⟨e₀.2, e₀.1 - e₀.2, fun v hv => ?_⟩
          rw [htV, ← htop] at hv
          rcases hv with (rfl | rfl) | (rfl | rfl)
          · exact ⟨1, by simp [e₀, e₁]⟩
          · exact ⟨0, by simp [e₀, e₁]⟩
          · refine ⟨β₁⁻¹ * β₀, ?_⟩
            change e₁.1 = (β₁⁻¹ * β₀) • (e₀.1 - e₀.2) + e₀.2
            rw [mul_smul, ← hVec, smul_smul, inv_mul_cancel₀ hβ₁_ne, one_smul, sub_add_cancel]
          · exact ⟨0, by simp [e₀, e₁]⟩
      exact ⟨hNePts, hAvoid, t_k, ht_k, htV, hv_z, hLiftIn⟩

    
    let idxLo : ℕ → ℕ := fun m => if m = N + 2 then 0 else r_m + m
    have hIdxLoLt : ∀ m ≤ N + 2, idxLo m < C_lo'.length := by
      intro m hm; dsimp only [idxLo]; split_ifs <;> omega
    let V_lo : ℕ → Set R3 := fun idx =>
      if h : idx < C_lo'.length then
        let e₀ := C_lo'[idx]'h
        let e₁ := C_lo'[(idx + 1) % C_lo'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h))
        ({e₀.1, e₀.2} : Set R3) ∪ {e₁.1, e₁.2}
      else ∅
    have hVloEq : ∀ (idx : ℕ) (h : idx < C_lo'.length),
        V_lo idx =
          (({(C_lo'[idx]'h).1, (C_lo'[idx]'h).2} : Set R3) ∪
           {(C_lo'[(idx + 1) % C_lo'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h))).1,
            (C_lo'[(idx + 1) % C_lo'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h))).2}) :=
      fun idx h => dif_pos h

    have hSegTriMap : ∀ m ≤ N + 2,
        ∃ T ∈ K,
          surfTriVerts T = V_lo (idxLo m) ∧
          (∀ p ∈ cycSeg m, liftPt2D z p ∈ surfTriHull T) ∧
          (1 ≤ m → m ≤ N + 1 → ∀ v ∈ V_lo (idxLo m), v 2 ≤ z_prev ∨ z_next ≤ v 2) := by
      intro m hm
      have hrm_pos : 1 ≤ r_m := hdown_len
      by_cases hm0 : m = 0
      · subst hm0
        refine ⟨t_R, htR_K, ?_, hZone0.2.2, fun h1 _ => absurd h1 (by omega)⟩
        have hidx0 : idxLo 0 = r_m := by dsimp only [idxLo]; simp
        rw [hVloEq (idxLo 0) (hIdxLoLt 0 hm)]
        have hrm_lt : r_m < C_lo'.length := by omega
        have hrm1_lt : r_m + 1 < C_lo'.length := by omega
        have hmod : (idxLo 0 + 1) % C_lo'.length = r_m + 1 := by
          rw [hidx0, Nat.mod_eq_of_lt hrm1_lt]
        have hc0 : C_lo'[idxLo 0]'(hIdxLoLt 0 hm) = (e_R.1, v_k) := by
          rw [hGetEdgeIdx C_lo' _ (1 + (r_m - 1)) (hIdxLoLt 0 hm) (by omega) (by omega),
              hClo'Down (r_m - 1) (by omega) _, hdownLast (by omega)]
        have hc1 : C_lo'[(idxLo 0 + 1) % C_lo'.length]'(Nat.mod_lt _ (by omega)) = e_R := by
          rw [hGetEdgeIdx C_lo' _ (1 + r_m + 0) (Nat.mod_lt _ (by omega)) (by omega) (by omega),
              hClo'Ext 0 (by omega) _ (by omega), hExt0]
        rw [hc0, hc1, htR_V]
        ext v; simp; tauto
      · by_cases hmLast : m = N + 2
        · subst hmLast
          refine ⟨t_L, htL_K, ?_, hZone2.2.2, fun _ hle => absurd hle (by omega)⟩
          have hidxL : idxLo (N + 2) = 0 := by dsimp only [idxLo]; simp
          rw [hVloEq (idxLo (N + 2)) (hIdxLoLt (N + 2) le_rfl)]
          have hc0 : C_lo'[idxLo (N + 2)]'(hIdxLoLt (N + 2) le_rfl) = e_L := by
            rw [hGetEdgeIdx C_lo' _ 0 (hIdxLoLt (N + 2) le_rfl) (by omega) hidxL, hClo'0]
          have hc1 : C_lo'[(idxLo (N + 2) + 1) % C_lo'.length]'(Nat.mod_lt _ (by omega)) =
              (e_L.1, v_k) := by
            have hmod : (idxLo (N + 2) + 1) % C_lo'.length = 1 + 0 := by
              rw [hidxL, Nat.mod_eq_of_lt (by omega)]
            rw [hGetEdgeIdx C_lo' _ (1 + 0) (Nat.mod_lt _ (by omega)) (by omega) hmod,
                hClo'Down 0 (by omega) _, hdown0 (by omega)]
          rw [hc0, hc1, htL_V]
          ext v; simp
        · let k := m - 1
          have hm_eq : m = 1 + k := by omega
          have hk1 : k + 1 < ext_full.length := by omega
          obtain ⟨_, _, t_k, ht_k, htV, hv_z, hLiftIn⟩ := hZone1 k hk1
          have hidx_eq : idxLo m = 1 + r_m + k := by
            dsimp only [idxLo]; rw [if_neg hmLast]; omega
          have hEqV : surfTriVerts t_k = V_lo (idxLo m) := by
            rw [hVloEq (idxLo m) (hIdxLoLt m hm), htV]
            have hc0 : C_lo'[idxLo m]'(hIdxLoLt m hm) = ext_full[k]'(Nat.lt_of_succ_lt hk1) := by
              rw [hGetEdgeIdx C_lo' _ (1 + r_m + k) (hIdxLoLt m hm) (by omega) hidx_eq]
              exact hClo'Ext k (by omega) _ _
            have hc1 : C_lo'[(idxLo m + 1) % C_lo'.length]'(Nat.mod_lt _ (by omega)) =
                ext_full[k + 1]'hk1 := by
              have hmod : (idxLo m + 1) % C_lo'.length = (1 + r_m + k + 1) % C_lo'.length := by
                rw [hidx_eq]
              rw [hGetEdgeIdx C_lo' _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hmod]
              exact hClo'ExtNext k (by omega) _ hk1
            rw [hc0, hc1]
          refine ⟨t_k, ht_k, hEqV, ?_, ?_⟩
          · intro p hp
            rw [hm_eq] at hp
            exact hLiftIn p hp
          · intro _ _ v hv
            rw [← hEqV] at hv
            exact hv_z v hv

    have hIdxLoStep : ∀ (m : ℕ) (hm : m ≤ N + 1),
        (idxLo m + 1) % C_lo'.length = idxLo (m + 1) ∧
        ∀ (hnext : (idxLo m + 1) % C_lo'.length < C_lo'.length) (hm_ext : m < ext_full.length),
          C_lo'[(idxLo m + 1) % C_lo'.length]'hnext = ext_full[m]'hm_ext := by
      intro m hm
      have hidx_m : idxLo m = r_m + m := by dsimp only [idxLo]; rw [if_neg (by omega)]
      refine ⟨?_, ?_⟩
      · by_cases hmN1 : m = N + 1
        · subst hmN1
          have h1 : idxLo (N + 1 + 1) = 0 := by dsimp only [idxLo]; simp
          rw [hidx_m, h1, show r_m + (N + 1) + 1 = C_lo'.length by omega, Nat.mod_self]
        · have h1 : idxLo (m + 1) = r_m + (m + 1) := by
            dsimp only [idxLo]; rw [if_neg (by omega)]
          rw [hidx_m, h1, Nat.mod_eq_of_lt (by omega)]
          omega
      · intro hnext hm_ext
        by_cases hm0 : m = 0
        · subst hm0
          have hmod : (idxLo 0 + 1) % C_lo'.length = 1 + r_m + 0 := by
            rw [hidx_m, Nat.mod_eq_of_lt (by omega)]; omega
          rw [hGetEdgeIdx C_lo' _ (1 + r_m + 0) hnext (by omega) hmod]
          exact hClo'Ext 0 (by omega) _ hm_ext
        · let k := m - 1
          have hmod : (idxLo m + 1) % C_lo'.length = (1 + r_m + k + 1) % C_lo'.length := by
            rw [hidx_m]; congr 1; omega
          rw [hGetEdgeIdx C_lo' _ _ hnext (Nat.mod_lt _ (by omega)) hmod]
          rw [hGetEdgeIdx ext_full m (k + 1) hm_ext (by omega) (by omega)]
          exact hClo'ExtNext k (by omega) _ (by omega)

    have hCaseIII : ∀ (a b : ℕ) (hab : a < b) (hb : b ≤ N + 2), ¬ (a = 0 ∧ b = N + 2) →
        (a + 1 < b → Disjoint (cycSeg a) (cycSeg b)) ∧
        (a + 1 = b → ∀ p ∈ cycSeg a ∩ cycSeg b, p = β_z[a + 1]'(by rw [hLenBz]; omega)) := by
      intro a b hab hb hnot0N2
      have ha_le : a ≤ N + 1 := by omega
      obtain ⟨Ta, hTa_K, hTa_V, hTa_lift, hTa_ext⟩ := hSegTriMap a (by omega)
      obtain ⟨Tb, hTb_K, hTb_V, hTb_lift, hTb_ext⟩ := hSegTriMap b hb
      let ia : Fin C_lo'.length := ⟨idxLo a, hIdxLoLt a (by omega)⟩
      let ib : Fin C_lo'.length := ⟨idxLo b, hIdxLoLt b hb⟩
      have hia_ne_ib : ia ≠ ib := by
        intro hEq
        have hv : idxLo a = idxLo b := Fin.mk.inj hEq
        dsimp only [idxLo] at hv
        split_ifs at hv <;> omega
      have hib_next_ne : (ib.val + 1) % C_lo'.length ≠ ia.val := by
        dsimp only [ia, ib]
        by_cases hbLast : b = N + 2
        · subst hbLast
          have ha_ge1 : 1 ≤ a := by omega
          have hidx_b : idxLo (N + 2) = 0 := by dsimp only [idxLo]; simp
          have hidx_a : idxLo a = r_m + a := by dsimp only [idxLo]; rw [if_neg (by omega)]
          rw [hidx_b, hidx_a, Nat.mod_eq_of_lt (by omega)]
          omega
        · rw [(hIdxLoStep b (by omega)).1]
          dsimp only [idxLo]
          split_ifs <;> omega
      have hSab_ext : ∀ v ∈ V_lo ia.val ∩ V_lo ib.val, v 2 ≤ z_prev ∨ z_next ≤ v 2 := by
        intro v hv
        by_cases ha1 : 1 ≤ a
        · exact hTa_ext ha1 ha_le v hv.1
        · have ha0 : a = 0 := by omega
          have hb_mid : 1 ≤ b ∧ b ≤ N + 1 := by omega
          exact hTb_ext hb_mid.1 hb_mid.2 v hv.2
      have hInterPt : ∀ p ∈ cycSeg a ∩ cycSeg b,
          let y := liftPt2D z p
          y ∈ convexHull ℝ (V_lo ia.val ∩ V_lo ib.val) ∧
          (∃ u₀ ∈ V_lo ia.val ∩ V_lo ib.val, u₀ 2 ≤ z_prev) ∧
          (∃ w₀ ∈ V_lo ia.val ∩ V_lo ib.val, z_next ≤ w₀ 2) := by
        intro p hp
        let y := liftPt2D z p
        have hy_inter : y ∈ surfTriHull Ta ∩ surfTriHull Tb :=
          ⟨hTa_lift p hp.1, hTb_lift p hp.2⟩
        rw [hConf_inter Ta hTa_K Tb hTb_K, hTa_V, hTb_V] at hy_inter
        have hyz : y 2 = z := (hLiftCoord z p).2.2
        have hu_ex : ∃ u₀ ∈ V_lo ia.val ∩ V_lo ib.val, u₀ 2 ≤ z_prev := by
          by_contra hno
          push_neg at hno
          have hSub : V_lo ia.val ∩ V_lo ib.val ⊆ {x : R3 | z_next ≤ x 2} := by
            intro v hv
            rcases hSab_ext v hv with hlo | hhi
            · linarith [hno v hv]
            · exact hhi
          have : z_next ≤ y 2 := convexHull_min hSub (hConvZGe z_next) hy_inter
          linarith
        have hw_ex : ∃ w₀ ∈ V_lo ia.val ∩ V_lo ib.val, z_next ≤ w₀ 2 := by
          by_contra hno
          push_neg at hno
          have hSub : V_lo ia.val ∩ V_lo ib.val ⊆ {x : R3 | x 2 ≤ z_prev} := by
            intro v hv
            rcases hSab_ext v hv with hlo | hhi
            · exact hlo
            · linarith [hno v hv]
          have : y 2 ≤ z_prev := convexHull_min hSub (hConvZLe z_prev) hy_inter
          linarith
        exact ⟨hy_inter, hu_ex, hw_ex⟩
      refine ⟨?_, ?_⟩
      · intro hgap
        rw [Set.disjoint_left]
        intro p hpa hpb
        obtain ⟨_, ⟨u₀, hu₀_mem, hu₀_z⟩, ⟨w₀, hw₀_mem, hw₀_z⟩⟩ := hInterPt p ⟨hpa, hpb⟩
        have hia_next_ne : (ia.val + 1) % C_lo'.length ≠ ib.val := by
          dsimp only [ia, ib]
          rw [(hIdxLoStep a ha_le).1]
          dsimp only [idxLo]
          split_ifs <;> omega
        have hCl := hClo_inter ia ib
        dsimp only at hCl
        rw [← hVloEq ia.val ia.isLt, ← hVloEq ib.val ib.isLt] at hCl
        rcases hCl u₀ hu₀_mem w₀ hw₀_mem hu₀_z (by linarith [hw₀_z]) with
          hEq | ⟨hNextA, _⟩ | ⟨hNextB, _⟩
        · exact hia_ne_ib hEq
        · exact hia_next_ne hNextA
        · exact hib_next_ne hNextB
      · intro hadj p hp
        obtain ⟨hy_hull, ⟨u₀, hu₀_mem, hu₀_z⟩, ⟨w₀, hw₀_mem, hw₀_z⟩⟩ := hInterPt p hp
        have ha_ext : a < ext_full.length := by omega
        let ea := ext_full[a]'ha_ext
        have hea_eq : C_lo'[(ia.val + 1) % C_lo'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt ia.isLt)) =
            ea := (hIdxLoStep a ha_le).2 _ ha_ext
        have hCl := hClo_inter ia ib
        dsimp only at hCl
        rw [← hVloEq ia.val ia.isLt, ← hVloEq ib.val ib.isLt] at hCl
        have hSubPair : V_lo ia.val ∩ V_lo ib.val ⊆ ({ea.1, ea.2} : Set R3) := by
          intro v hv
          rcases hSab_ext v hv with hv_lo | hv_hi
          · rcases hCl v hv w₀ hw₀_mem hv_lo (by linarith [hw₀_z]) with
              hEq | ⟨_, hpair⟩ | ⟨hNextB, _⟩
            · exact absurd hEq hia_ne_ib
            · rw [hea_eq] at hpair
              exact Or.inl (congrArg Prod.fst hpair)
            · exact absurd hNextB hib_next_ne
          · rcases hCl u₀ hu₀_mem v hv hu₀_z (by linarith [hv_hi]) with
              hEq | ⟨_, hpair⟩ | ⟨hNextB, _⟩
            · exact absurd hEq hia_ne_ib
            · rw [hea_eq] at hpair
              exact Or.inr (congrArg Prod.snd hpair)
            · exact absurd hNextB hib_next_ne
        have hy_seg : liftPt2D z p ∈ segment ℝ ea.1 ea.2 := by
          rw [← convexHull_pair]
          exact convexHull_mono hSubPair hy_hull
        have hea_z := hextZ ea (List.getElem_mem ha_ext)
        have hy_eq : liftPt2D z p = sliceEdgePt3D z ea :=
          hSegUniqueSlice z ea (liftPt2D z p) (by linarith [hea_z.1]) (by linarith [hea_z.2])
            hy_seg (hLiftCoord z p).2.2
        have hp_eq : p = sliceEdgePt2D z ea := by
          ext
          · have h0 := congrArg (fun x : R3 => x 0) hy_eq
            simpa [liftPt2D, BraidClosure.mkR3, sliceEdgePt2D] using h0
          · have h1 := congrArg (fun x : R3 => x 1) hy_eq
            simpa [liftPt2D, BraidClosure.mkR3, sliceEdgePt2D] using h1
        rw [hp_eq, hGet2DIdx β_z (a + 1) (1 + a) _ (by omega) (by omega)]
        exact (hBetaMid z a ha_ext _).symm

    
    have hSimpleBz : IsSimplePoly2D β_z := by
      refine ⟨by omega, ?_, ?_, ?_⟩
      · 
        intro i
        have hi : i.val < N + 4 := by omega
        by_cases h0 : i.val = 0
        · have hmod : (i.val + 1) % β_z.length = 1 + 0 := by
            rw [h0, Nat.mod_eq_of_lt (by omega)]
          rw [hGet2DIdx β_z i.val 0 i.isLt (by omega) h0, hBeta0 z _,
              hGet2DIdx β_z _ (1 + 0) _ (by omega) hmod, hBetaMid z 0 (by omega) _, hExt0]
          exact hZone0.1
        · by_cases hN2 : i.val = N + 2
          · have hmod : (i.val + 1) % β_z.length = N + 3 := by
              rw [hN2, Nat.mod_eq_of_lt (by omega)]
            rw [hGet2DIdx β_z i.val (1 + (N + 1)) i.isLt (by omega) (by omega),
                hBetaMid z (N + 1) (by omega) _, hExtLast,
                hGet2DIdx β_z _ (N + 3) _ (by omega) hmod, hBetaLast z _]
            exact hZone2.1
          · by_cases hN3 : i.val = N + 3
            · have hmod : (i.val + 1) % β_z.length = 0 := by
                rw [hN3, show N + 3 + 1 = β_z.length by omega, Nat.mod_self]
              rw [hGet2DIdx β_z i.val (N + 3) i.isLt (by omega) hN3, hBetaLast z _,
                  hGet2DIdx β_z _ 0 _ (by omega) hmod, hBeta0 z _]
              exact hZone3.1
            · let k := i.val - 1
              have hk1 : k + 1 < ext_full.length := by omega
              have hmod : (i.val + 1) % β_z.length = 1 + (k + 1) := by
                rw [Nat.mod_eq_of_lt (by omega)]; omega
              rw [hGet2DIdx β_z i.val (1 + k) i.isLt (by omega) (by omega),
                  hBetaMid z k (Nat.lt_of_succ_lt hk1) _,
                  hGet2DIdx β_z _ (1 + (k + 1)) _ (by omega) hmod,
                  hBetaMid z (k + 1) hk1 _]
              exact (hZone1 k hk1).1
      · 
        intro i p hp
        have hi : i.val < N + 4 := by omega
        have hm1_lt : (i.val + 1) % β_z.length < β_z.length := Nat.mod_lt _ hPosBz
        have hmod2 : ((i.val + 1) % β_z.length + 1) % β_z.length = (i.val + 2) % β_z.length := by
          rw [Nat.mod_add_mod]
        have hp1 : p ∈ cycSeg i.val := by
          rw [hCycSegEq i.val i.isLt]
          exact hp.1
        have hm2_lt : (i.val + 2) % β_z.length < β_z.length := Nat.mod_lt _ hPosBz
        have hm11_lt : ((i.val + 1) % β_z.length + 1) % β_z.length < β_z.length :=
          Nat.mod_lt _ hPosBz
        have hp2 : p ∈ cycSeg ((i.val + 1) % β_z.length) := by
          rw [hCycSegEq _ hm1_lt]
          have hEqSeg : segment ℝ (β_z[(i.val + 1) % β_z.length]'hm1_lt)
              (β_z[((i.val + 1) % β_z.length + 1) % β_z.length]'hm11_lt) =
            segment ℝ (β_z[(i.val + 1) % β_z.length]'hm1_lt)
              (β_z[(i.val + 2) % β_z.length]'hm2_lt) := by
            congr 1
            exact hGet2DIdx β_z _ _ hm11_lt hm2_lt hmod2
          rw [hEqSeg]
          exact hp.2
        rw [Set.mem_singleton_iff]
        by_cases hN2 : i.val = N + 2
        · have hm1 : (i.val + 1) % β_z.length = N + 3 := by
            rw [hN2, Nat.mod_eq_of_lt (by omega)]
          rw [hN2] at hp1
          rw [hm1] at hp2
          rw [hGet2DIdx β_z _ (N + 3) hm1_lt (by omega) hm1, hBetaLast z _]
          exact (hZone2.2.1 p hp1).2.2 (hZone3.2 p hp2)
        · by_cases hN3 : i.val = N + 3
          · have hm1 : (i.val + 1) % β_z.length = 0 := by
              rw [hN3, show N + 3 + 1 = β_z.length by omega, Nat.mod_self]
            rw [hN3] at hp1
            rw [hm1] at hp2
            rw [hGet2DIdx β_z _ 0 hm1_lt (by omega) hm1, hBeta0 z _]
            exact (hZone0.2.1 p hp2).2.2 (hZone3.2 p hp1)
          · have hi_le : i.val ≤ N + 1 := by omega
            have hm1 : (i.val + 1) % β_z.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
            rw [hm1] at hp2
            have hp_eq := (hCaseIII i.val (i.val + 1) (by omega) (by omega) (by omega)).2 rfl
              p ⟨hp1, hp2⟩
            rw [hGet2DIdx β_z _ (i.val + 1) hm1_lt (by omega) hm1]
            exact hp_eq
      · 
        have hDisjLt : ∀ a b : ℕ, a < b → b < N + 4 →
            (a + 1) % β_z.length ≠ b → (b + 1) % β_z.length ≠ a →
            Disjoint (cycSeg a) (cycSeg b) := by
          intro a b hab hb hna hnb
          have ha1_lt : a + 1 < b := by
            have hmod : (a + 1) % β_z.length = a + 1 := Nat.mod_eq_of_lt (by omega)
            omega
          by_cases hbN3 : b = N + 3
          · subst hbN3
            have ha_ne0 : a ≠ 0 := by
              intro ha0; subst ha0
              apply hnb
              rw [show N + 3 + 1 = β_z.length by omega, Nat.mod_self]
            let k := a - 1
            have hk1 : k + 1 < ext_full.length := by omega
            have ha_eq : a = 1 + k := by omega
            rw [ha_eq, Set.disjoint_left]
            intro p hpa hpb
            exact ((hZone1 k hk1).2.1 p hpa).1 (hZone3.2 p hpb)
          · by_cases h0N2 : a = 0 ∧ b = N + 2
            · rcases h0N2 with ⟨rfl, rfl⟩
              rw [Set.disjoint_left]
              intro p hp0 hpN2
              have h1 := (hZone0.2.1 p hp0).1
              have h2 := (hZone2.2.1 p hpN2).1
              linarith
            · exact (hCaseIII a b hab (by omega) h0N2).1 ha1_lt
        intro i j hij hnext_i hnext_j
        rw [← hCycSegEq i.val i.isLt, ← hCycSegEq j.val j.isLt]
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact hDisjLt i.val j.val hlt (by omega) hnext_i hnext_j
        · exact (hDisjLt j.val i.val hgt (by omega) hnext_j hnext_i).symm

    
    have hFwdChain : ∀ p ∈ polyChainSet2D β_z,
        liftPt2D z p ∈ surfCarrier K ∧ p ∉ B_k_open ∧
        (p ∉ ({aR_z, aL_z} : Set (ℝ × ℝ)) → p ∉ B_k) := by
      intro p hp
      simp only [polyChainSet2D, Set.mem_iUnion] at hp
      rcases hp with ⟨m, hm_seg⟩
      have hm_lt : m.val < N + 3 := by omega
      have hp_cyc : p ∈ cycSeg m.val := by rwa [hCycSegOpen m.val (by omega)]
      by_cases hm0 : m.val = 0
      · rw [hm0] at hp_cyc
        refine ⟨Set.mem_biUnion htR_K (hZone0.2.2 p hp_cyc), (hZone0.2.1 p hp_cyc).2.1, ?_⟩
        intro hnot hbk
        exact hnot (Or.inl ((hZone0.2.1 p hp_cyc).2.2 hbk))
      · by_cases hmLast : m.val = N + 2
        · rw [hmLast] at hp_cyc
          refine ⟨Set.mem_biUnion htL_K (hZone2.2.2 p hp_cyc), (hZone2.2.1 p hp_cyc).2.1, ?_⟩
          intro hnot hbk
          exact hnot (Or.inr ((hZone2.2.1 p hp_cyc).2.2 hbk))
        · let k := m.val - 1
          have hk1 : k + 1 < ext_full.length := by omega
          have hm_eq : m.val = 1 + k := by omega
          rw [hm_eq] at hp_cyc
          obtain ⟨_, hAvoid, t_k, ht_k, _, _, hLiftIn⟩ := hZone1 k hk1
          exact ⟨Set.mem_biUnion ht_k (hLiftIn p hp_cyc), (hAvoid p hp_cyc).2,
            fun _ => (hAvoid p hp_cyc).1⟩

    have hChainBounds : ∀ p ∈ polyChainSet2D β_z \ {aR_z, aL_z},
        |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2 ∧ p ∉ B_k := by
      rintro p ⟨hp_chain, hp_not⟩
      obtain ⟨hliftK, _, hnotBk⟩ := hFwdChain p hp_chain
      have hbnd := hBound (liftPt2D z p) hliftK
      have hc := hLiftCoord z p
      rw [hc.1, hc.2.1] at hbnd
      exact ⟨hbnd.1, hbnd.2, hnotBk hp_not⟩

    
    have hMemChainSeg : ∀ (m : ℕ) (hm : m < N + 3) (p : ℝ × ℝ),
        p ∈ cycSeg m → p ∈ polyChainSet2D β_z := by
      intro m hm p hp
      rw [hCycSegOpen m (by omega)] at hp
      simp only [polyChainSet2D, Set.mem_iUnion]
      exact ⟨⟨m, by omega⟩, hp⟩

    have hFlankExit : ∀ (e : R3 × R3) (a : ℝ × ℝ) (A : R3),
        e.1 ∈ down_u → e.2 ∈ up_w →
        A ∈ convexHull ℝ ({v_k, e.1, e.2} : Set R3) →
        A 2 = z → (A 0, A 1) = a →
        |δ2D a| = ρ_d → |ν2D a| < ρ_n →
        ρ_d < |δ2D (sliceEdgePt2D z e)| →
        ∀ y ∈ convexHull ℝ ({v_k, e.1, e.2} : Set R3),
          y 2 = z → (y 0, y 1) ∉ B_k_open →
          (y 0, y 1) ∈ segment ℝ a (sliceEdgePt2D z e) := by
      intro e a A he1_down he2_up hA_hull hA_z hA_xy ha_d ha_n hqe_d y hy_hull hy_z hy_not
      have he1_z : e.1 2 ≤ z_prev := hdownZ e.1 he1_down
      have he2_z : z_next ≤ e.2 2 := hupZ e.2 he2_up
      have hExQin : ∃ q_in ∈ B_k_open,
          ∀ x ∈ convexHull ℝ ({v_k, e.1, e.2} : Set R3), x 2 = z →
            (x 0, x 1) ∈ segment ℝ q_in (sliceEdgePt2D z e) := by
        rcases lt_trichotomy z (v_k 2) with hz_lt | rfl | hz_gt
        · refine ⟨sliceEdgePt2D z (e.1, v_k), hFanDown hz_lt e.1 he1_down, ?_⟩
          intro x hx hxz
          have hSetEq : ({v_k, e.1, e.2} : Set R3) = ({e.1, v_k} : Set R3) ∪ {e.1, e.2} := by
            ext v; simp <;> tauto
          rw [hSetEq] at hx
          exact hTriSlice2D z (e.1, v_k) e x (Or.inl rfl)
            (by linarith) hz_lt (by linarith) (by linarith) hx hxz
        · exact ⟨c_k, hCkInOpen, fun x hx hxz =>
            hTriSliceCrit2D e x (by linarith) (by linarith) hx hxz⟩
        · refine ⟨sliceEdgePt2D z (v_k, e.2), hFanUp hz_gt e.2 he2_up, ?_⟩
          intro x hx hxz
          have hSetEq : ({v_k, e.1, e.2} : Set R3) = ({v_k, e.2} : Set R3) ∪ {e.1, e.2} := by
            ext v; simp <;> tauto
          rw [hSetEq] at hx
          exact hTriSlice2D z (v_k, e.2) e x (Or.inr rfl)
            hz_gt (by linarith) (by linarith) (by linarith) hx hxz
      obtain ⟨q_in, hqin_open, hAllSlice⟩ := hExQin
      have ha_seg : a ∈ segment ℝ q_in (sliceEdgePt2D z e) := by
        rw [← hA_xy]; exact hAllSlice A hA_hull hA_z
      have hy_seg : (y 0, y 1) ∈ segment ℝ q_in (sliceEdgePt2D z e) :=
        hAllSlice y hy_hull hy_z
      exact hBoxExit q_in (sliceEdgePt2D z e) a (y 0, y 1)
        hqin_open ha_d ha_n hqe_d ha_seg hy_seg hy_not

    have hSliceEq : surfCarrier K ∩ {y : R3 | y 2 = z ∧ (y 0, y 1) ∉ B_k_open} =
        liftPt2D z '' polyChainSet2D β_z := by
      apply Set.Subset.antisymm
      · rintro y ⟨hy_K, hyz, hy_notOpen⟩
        refine ⟨(y 0, y 1), ?_, hLiftOfZ y z hyz⟩
        simp only [surfCarrier, Set.mem_iUnion] at hy_K
        rcases hy_K with ⟨t, ht_K, hy_t⟩
        by_cases hvk_t : v_k ∈ surfTriVerts t
        · rcases hStarClass t ht_K hvk_t with ht_eqL | ht_eqR | ⟨s, hs, ht_down⟩ | ⟨s, hs, ht_up⟩
          · 
            dsimp only [surfTriHull] at hy_t
            rw [ht_eqL] at hy_t
            have heL1_down : e_L.1 ∈ down_u := by
              rw [← hdown0 (by omega)]; exact List.getElem_mem _
            have heL2_up : e_L.2 ∈ up_w := by
              rw [← hup0 (by omega)]; exact List.getElem_mem _
            have haL_abs : |δ2D aL_z| = ρ_d := by
              change |dot2D (aL_z - c_k) d_k| = ρ_d
              rw [haL_d, abs_neg, abs_of_pos hρ_d]
            have hqL_abs : ρ_d < |δ2D qL_z| := by
              have : ρ_d < -δ2D qL_z := by change ρ_d < -dot2D (qL_z - c_k) d_k; linarith
              exact lt_of_lt_of_le this (neg_le_abs _)
            have hseg := hFlankExit e_L aL_z AL_z heL1_down heL2_up
              hAL_hull hAL_z rfl haL_abs haL_n hqL_abs y hy_t hyz hy_notOpen
            rw [segment_symm ℝ] at hseg
            exact hMemChainSeg (N + 2) (by omega) (y 0, y 1) (by rwa [hCycN2])
          · 
            dsimp only [surfTriHull] at hy_t
            rw [ht_eqR] at hy_t
            have heR1_down : e_R.1 ∈ down_u := by
              rw [← hdownLast (by omega)]; exact List.getElem_mem _
            have heR2_up : e_R.2 ∈ up_w := by
              rw [← hupLast (by omega)]; exact List.getElem_mem _
            have haR_abs : |δ2D aR_z| = ρ_d := by
              change |dot2D (aR_z - c_k) d_k| = ρ_d
              rw [haR_d, abs_of_pos hρ_d]
            have hqR_abs : ρ_d < |δ2D qR_z| :=
              lt_of_lt_of_le hqR_d (le_abs_self _)
            have hseg := hFlankExit e_R aR_z AR_z heR1_down heR2_up
              hAR_hull hAR_z rfl haR_abs haR_n hqR_abs y hy_t hyz hy_notOpen
            exact hMemChainSeg 0 (by omega) (y 0, y 1) (by rwa [hCyc0])
          · 
            exfalso
            let u₁ := down_u[s]'(Nat.lt_of_succ_lt hs)
            let u₂ := down_u[s + 1]'hs
            have hu₁_z : u₁ 2 ≤ z_prev := hdownZ u₁ (List.getElem_mem _)
            have hu₂_z : u₂ 2 ≤ z_prev := hdownZ u₂ (List.getElem_mem _)
            dsimp only [surfTriHull] at hy_t
            rw [ht_down] at hy_t
            rcases lt_trichotomy z (v_k 2) with hz_lt | hz_eq | hz_gt
            · have hSetEq : ({v_k, u₁, u₂} : Set R3) = ({u₁, v_k} : Set R3) ∪ {u₂, v_k} := by
                ext v; simp <;> tauto
              rw [hSetEq] at hy_t
              have hseg := hTriSlice2D z (u₁, v_k) (u₂, v_k) y (Or.inr rfl)
                (by linarith) hz_lt (by linarith) hz_lt hy_t hyz
              exact hy_notOpen (hConvBkOpen.segment_subset
                (hFanDown hz_lt u₁ (List.getElem_mem _))
                (hFanDown hz_lt u₂ (List.getElem_mem _)) hseg)
            · obtain ⟨l₀, l₁, l₂, hl₀, hl₁, hl₂, hlsum, rfl⟩ :=
                hMemConvexHull3 v_k u₁ u₂ y hy_t
              have hy2 : (l₀ • v_k + l₁ • u₁ + l₂ • u₂) 2 =
                  l₀ * v_k 2 + l₁ * u₁ 2 + l₂ * u₂ 2 := rfl
              rw [hy2, hz_eq] at hyz
              have hd1 : 0 < v_k 2 - u₁ 2 := by linarith
              have hd2 : 0 < v_k 2 - u₂ 2 := by linarith
              have hlin : l₁ * (v_k 2 - u₁ 2) + l₂ * (v_k 2 - u₂ 2) = 0 := by
                linear_combination (v_k 2) * hlsum - hyz
              have hnn1 : 0 ≤ l₁ * (v_k 2 - u₁ 2) := mul_nonneg hl₁ (le_of_lt hd1)
              have hnn2 : 0 ≤ l₂ * (v_k 2 - u₂ 2) := mul_nonneg hl₂ (le_of_lt hd2)
              have hl₁0 : l₁ = 0 := (mul_eq_zero.mp (by linarith)).resolve_right (ne_of_gt hd1)
              have hl₂0 : l₂ = 0 := (mul_eq_zero.mp (by linarith)).resolve_right (ne_of_gt hd2)
              have hl₀1 : l₀ = 1 := by linarith
              rw [hl₀1, hl₁0, hl₂0, one_smul, zero_smul, zero_smul, add_zero, add_zero] at hy_notOpen
              exact hy_notOpen hCkInOpen
            · have hSub : ({v_k, u₁, u₂} : Set R3) ⊆ {x : R3 | x 2 ≤ v_k 2} := by
                intro v hv
                rcases hv with h | h | h <;> rw [h] <;> change _ ≤ v_k 2 <;> linarith
              have : y 2 ≤ v_k 2 := convexHull_min hSub (hConvZLe (v_k 2)) hy_t
              linarith
          · 
            exfalso
            let w₁ := up_w[s]'(Nat.lt_of_succ_lt hs)
            let w₂ := up_w[s + 1]'hs
            have hw₁_z : z_next ≤ w₁ 2 := hupZ w₁ (List.getElem_mem _)
            have hw₂_z : z_next ≤ w₂ 2 := hupZ w₂ (List.getElem_mem _)
            dsimp only [surfTriHull] at hy_t
            rw [ht_up] at hy_t
            rcases lt_trichotomy z (v_k 2) with hz_lt | hz_eq | hz_gt
            · have hSub : ({v_k, w₁, w₂} : Set R3) ⊆ {x : R3 | v_k 2 ≤ x 2} := by
                intro v hv
                rcases hv with h | h | h <;> rw [h] <;> change v_k 2 ≤ _ <;> linarith
              have : v_k 2 ≤ y 2 := convexHull_min hSub (hConvZGe (v_k 2)) hy_t
              linarith
            · obtain ⟨l₀, l₁, l₂, hl₀, hl₁, hl₂, hlsum, rfl⟩ :=
                hMemConvexHull3 v_k w₁ w₂ y hy_t
              have hy2 : (l₀ • v_k + l₁ • w₁ + l₂ • w₂) 2 =
                  l₀ * v_k 2 + l₁ * w₁ 2 + l₂ * w₂ 2 := rfl
              rw [hy2, hz_eq] at hyz
              have hd1 : 0 < w₁ 2 - v_k 2 := by linarith
              have hd2 : 0 < w₂ 2 - v_k 2 := by linarith
              have hlin : l₁ * (w₁ 2 - v_k 2) + l₂ * (w₂ 2 - v_k 2) = 0 := by
                linear_combination hyz - (v_k 2) * hlsum
              have hnn1 : 0 ≤ l₁ * (w₁ 2 - v_k 2) := mul_nonneg hl₁ (le_of_lt hd1)
              have hnn2 : 0 ≤ l₂ * (w₂ 2 - v_k 2) := mul_nonneg hl₂ (le_of_lt hd2)
              have hl₁0 : l₁ = 0 := (mul_eq_zero.mp (by linarith)).resolve_right (ne_of_gt hd1)
              have hl₂0 : l₂ = 0 := (mul_eq_zero.mp (by linarith)).resolve_right (ne_of_gt hd2)
              have hl₀1 : l₀ = 1 := by linarith
              rw [hl₀1, hl₁0, hl₂0, one_smul, zero_smul, zero_smul, add_zero, add_zero] at hy_notOpen
              exact hy_notOpen hCkInOpen
            · have hSetEq : ({v_k, w₁, w₂} : Set R3) = ({v_k, w₁} : Set R3) ∪ {v_k, w₂} := by
                ext v; simp <;> tauto
              rw [hSetEq] at hy_t
              have hseg := hTriSlice2D z (v_k, w₁) (v_k, w₂) y (Or.inl rfl)
                hz_gt (by linarith) hz_gt (by linarith) hy_t hyz
              exact hy_notOpen (hConvBkOpen.segment_subset
                (hFanUp hz_gt w₁ (List.getElem_mem _))
                (hFanUp hz_gt w₂ (List.getElem_mem _)) hseg)
        · 
          have hv_out : ∀ v ∈ surfTriVerts t, v 2 ≤ z_prev ∨ z_next ≤ v 2 := by
            intro v hv
            rcases hVertTrichot t ht_K v hv with hlo | rfl | hhi
            · exact Or.inl hlo
            · exact absurd hv hvk_t
            · exact Or.inr hhi
          have hu_ex : ∃ u ∈ surfTriVerts t, u 2 ≤ z_prev := by
            by_contra hno; push_neg at hno
            have hSub : surfTriVerts t ⊆ {x : R3 | z_next ≤ x 2} := by
              intro v hv
              rcases hv_out v hv with hlo | hhi
              · linarith [hno v hv]
              · exact hhi
            have : z_next ≤ y 2 := convexHull_min hSub (hConvZGe z_next) hy_t
            linarith
          have hw_ex : ∃ w ∈ surfTriVerts t, v_k 2 ≤ w 2 := by
            by_contra hno; push_neg at hno
            have hSub : surfTriVerts t ⊆ {x : R3 | x 2 ≤ z_prev} := by
              intro v hv
              rcases hv_out v hv with hlo | hhi
              · exact hlo
              · linarith [hno v hv]
            have : y 2 ≤ z_prev := convexHull_min hSub (hConvZLe z_prev) hy_t
            linarith
          obtain ⟨i_c, hi_cV⟩ := hClo_cover t ht_K ⟨hu_ex, hw_ex⟩
          dsimp only at hi_cV
          have hrm_eq : down_u.length = r_m := rfl
          have hrot_len : (rotEdgeList C_lo u_lo).length = r_m + N + 2 := hClo'Len
          have hi_ge : 1 + r_m ≤ i_c.val := by
            by_contra hlt
            push_neg at hlt
            apply hvk_t
            rw [hi_cV]
            by_cases hi0 : i_c.val = 0
            · have hmod : (i_c.val + 1) % C_lo'.length = 1 + 0 := by
                rw [hi0, Nat.mod_eq_of_lt (by omega)]
              have hc1 : C_lo'[(i_c.val + 1) % C_lo'.length]'(Nat.mod_lt _ (by omega)) =
                  (down_u[0]'(by omega), v_k) := by
                rw [hGetEdgeIdx C_lo' _ (1 + 0) (Nat.mod_lt _ (by omega)) (by omega) hmod]
                exact hClo'Down 0 (by omega) _
              rw [hc1]; simp
            · have hc0 : C_lo'[i_c.val]'i_c.isLt =
                  (down_u[i_c.val - 1]'(by omega), v_k) := by
                rw [hGetEdgeIdx C_lo' i_c.val (1 + (i_c.val - 1)) i_c.isLt (by omega) (by omega)]
                exact hClo'Down (i_c.val - 1) (by omega) _
              rw [hc0]; simp
          have hi_c_lt : i_c.val < r_m + N + 2 := by
            have := i_c.isLt; omega
          let k := i_c.val - (1 + r_m)
          have hk_lt : k < N + 1 := by dsimp only [k]; omega
          have hk1_ext : k + 1 < ext_full.length := by omega
          have hi_eq : i_c.val = 1 + r_m + k := by omega
          let e₀ := ext_full[k]'(Nat.lt_of_succ_lt hk1_ext)
          let e₁ := ext_full[k + 1]'hk1_ext
          have hc0 : C_lo'[i_c.val]'i_c.isLt = e₀ := by
            rw [hGetEdgeIdx C_lo' i_c.val (1 + r_m + k) i_c.isLt (by omega) hi_eq]
            exact hClo'Ext k hk_lt _ _
          have hc1 : C_lo'[(i_c.val + 1) % C_lo'.length]'(Nat.mod_lt _ (by omega)) = e₁ := by
            have hmod : (i_c.val + 1) % C_lo'.length = (1 + r_m + k + 1) % C_lo'.length := by
              rw [hi_eq]
            rw [hGetEdgeIdx C_lo' _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hmod]
            exact hClo'ExtNext k hk_lt _ hk1_ext
          rw [hc0, hc1] at hi_cV
          dsimp only [surfTriHull] at hy_t
          rw [hi_cV] at hy_t
          have he₀_z := hextZ e₀ (List.getElem_mem (Nat.lt_of_succ_lt hk1_ext))
          have he₁_z := hextZ e₁ (List.getElem_mem hk1_ext)
          obtain ⟨hsh, _⟩ := hExtShareAndTri k hk1_ext
          have hseg := hTriSlice2D z e₀ e₁ y hsh
            (by linarith [he₀_z.1]) (by linarith [he₀_z.2])
            (by linarith [he₁_z.1]) (by linarith [he₁_z.2]) hy_t hyz
          exact hMemChainSeg (1 + k) (by omega) (y 0, y 1) (by rwa [hCycExt k hk1_ext])
      · rintro _ ⟨p, hp_chain, rfl⟩
        obtain ⟨hliftK, hnotOpen, _⟩ := hFwdChain p hp_chain
        have hc := hLiftCoord z p
        refine ⟨hliftK, hc.2.2, ?_⟩
        rwa [hc.1, hc.2.1]

    exact ⟨hSimpleBz, hChainBounds, hSliceEq⟩

  
  refine ⟨hLen3, hLenEq, hLerpBeta, hPar, ?_⟩
  intro θ hθ hblo0 hbloL hbhi0 hbhiL
  let z := (1 - θ) * z_lo + θ * z_hi
  have hz_Icc : z ∈ Set.Icc (v_k 2 - ε_k) (v_k 2 + ε_k) := by
    refine ⟨?_, ?_⟩ <;>
    · dsimp only [z, z_lo, z_hi]
      nlinarith [hθ.1, hθ.2, hε.1, hε.2]
  have hβ_eq : lerpChain2D β_lo β_hi θ = vBoxBeta v_k d_k ρ_d e_L e_R ext_rest z :=
    hLerpBeta θ
  have haR_eq : (1 - θ) • (β_lo[0]'hblo0) + θ • (β_hi[0]'hbhi0) =
      vBoxPtR2D v_k d_k ρ_d e_R z := by
    rw [hBeta0 z_lo hblo0, hBeta0 z_hi hbhi0]
    exact hAffPtR2D z_lo z_hi θ
  have haL_eq : (1 - θ) • (β_lo[β_lo.length - 1]'hbloL) +
      θ • (β_hi[β_hi.length - 1]'hbhiL) = vBoxPtL2D v_k d_k ρ_d e_L z := by
    have hlo_last : β_lo[β_lo.length - 1]'hbloL = vBoxPtL2D v_k d_k ρ_d e_L z_lo := by
      rw [hGet2DIdx β_lo (β_lo.length - 1) (N + 3) hbloL
        (by dsimp only [β_lo]; rw [hBetaLen]; omega)
        (by dsimp only [β_lo]; rw [hBetaLen]; omega)]
      exact hBetaLast z_lo _
    have hhi_last : β_hi[β_hi.length - 1]'hbhiL = vBoxPtL2D v_k d_k ρ_d e_L z_hi := by
      rw [hGet2DIdx β_hi (β_hi.length - 1) (N + 3) hbhiL
        (by dsimp only [β_hi]; rw [hBetaLen]; omega)
        (by dsimp only [β_hi]; rw [hBetaLen]; omega)]
      exact hBetaLast z_hi _
    rw [hlo_last, hhi_last]
    exact hAffPtL2D z_lo z_hi θ
  obtain ⟨hSimp, hBnd, hSl⟩ := hSingleHeight z hz_Icc
  rw [hβ_eq, haR_eq, haL_eq]
  exact ⟨hSimp, hBnd, hSl⟩


theorem vertex_box_3d_cone_set_equality : ∀ (K : List (R3 × R3 × R3)) (R₀ z_prev z_next : ℝ) (v_k : R3)
      (C_lo C_hi : List (R3 × R3)) (u_lo u_hi : ℕ)
      (e_L e_R : R3 × R3) (down_u up_w : List R3) (ext_rest : List (R3 × R3))
      (d_k : ℝ × ℝ) (ρ_d ρ_n ε_k : ℝ),
      LocalVertexBoxSpec K R₀ z_prev z_next v_k C_lo C_hi u_lo u_hi
        e_L e_R down_u up_w ext_rest d_k ρ_d ρ_n ε_k →
      ∀ ε₁ ∈ Set.Ioo (0 : ℝ) ε_k,
        let c_k := (v_k 0, v_k 1)
        let n_k := (-d_k.2, d_k.1)
        let B_k := rotRect2D c_k d_k n_k ρ_d ρ_n
        let C_k₁ : Set R3 :=
          {y : R3 | (y 0, y 1) ∈ B_k ∧ v_k 2 - ε₁ ≤ y 2 ∧ y 2 ≤ v_k 2 + ε₁}
        let z_lo := v_k 2 - ε₁
        let z_hi := v_k 2 + ε₁
        let γ_lo₁ := vBoxGammaLo v_k d_k ρ_d e_L e_R down_u z_lo
        let γ_hi₁ := vBoxGammaHi v_k d_k ρ_d e_L e_R up_w z_hi
        let aL_lo := vBoxPtL2D v_k d_k ρ_d e_L z_lo
        let aR_lo := vBoxPtR2D v_k d_k ρ_d e_R z_lo
        let aL_hi := vBoxPtL2D v_k d_k ρ_d e_L z_hi
        let aR_hi := vBoxPtR2D v_k d_k ρ_d e_R z_hi
        surfCarrier K ∩ C_k₁ = coneSet3D v_k
          ((liftPt2D z_lo '' polyChainSet2D γ_lo₁) ∪
           (liftPt2D z_hi '' polyChainSet2D γ_hi₁) ∪
           segment ℝ (liftPt2D z_lo aL_lo) (liftPt2D z_hi aL_hi) ∪
           segment ℝ (liftPt2D z_lo aR_lo) (liftPt2D z_hi aR_hi)) :=
by
  intro K R₀ z_prev z_next v_k C_lo C_hi u_lo u_hi e_L e_R down_u up_w ext_rest d_k ρ_d ρ_n ε_k
    hSpec ε₁ hε₁ c_k n_k B_k C_k₁ z_lo z_hi γ_lo₁ γ_hi₁ aL_lo aR_lo aL_hi aR_hi
  rcases hSpec with
    ⟨_, hε_k, _, _, hz_prev, hz_next, _, hρ_d, hρ_n, _,
     hdown_len, hup_len, _, _, _, _, _, _,
     hdown_0, hdown_last, hup_0, hup_last, hdown_z, hup_z, hext_z,
     htL_ex, htR_ex, hdown_tri, hup_tri, hStarCases, hNonInc,
     hDotR_pos, hDotL_neg, hBoxZ⟩
  rcases hε₁ with ⟨hε₁_pos, hε₁_lt⟩
  have hz_lo_Icc : z_lo ∈ Set.Icc (v_k 2 - ε_k) (v_k 2 + ε_k) :=
    ⟨by dsimp only [z_lo]; linarith, by dsimp only [z_lo]; linarith⟩
  have hz_hi_Icc : z_hi ∈ Set.Icc (v_k 2 - ε_k) (v_k 2 + ε_k) :=
    ⟨by dsimp only [z_hi]; linarith, by dsimp only [z_hi]; linarith⟩
  have hz_lo_lt_vk : z_lo < v_k 2 := by dsimp only [z_lo]; linarith
  have hvk_lt_z_hi : v_k 2 < z_hi := by dsimp only [z_hi]; linarith
  have hz_prev_lt_lo : z_prev < z_lo := by dsimp only [z_lo]; linarith
  have hz_hi_lt_next : z_hi < z_next := by dsimp only [z_hi]; linarith
  rcases hBoxZ z_lo hz_lo_Icc with
    ⟨_, _, hAL_lo_hull, hAR_lo_hull, _, _, hLift_aL_lo, hLift_aR_lo,
     haL_lo_d, haL_lo_n, haR_lo_d, haR_lo_n, _, _, hDown_open_lo, _⟩
  rcases hBoxZ z_hi hz_hi_Icc with
    ⟨_, _, hAL_hi_hull, hAR_hi_hull, _, _, hLift_aL_hi, hLift_aR_hi,
     haL_hi_d, haL_hi_n, haR_hi_d, haR_hi_n, _, _, _, hUp_open_hi⟩

  
  have hLift0 : ∀ (z : ℝ) (p : ℝ × ℝ), (liftPt2D z p) 0 = p.1 := fun _ _ => by
    simp [liftPt2D, BraidClosure.mkR3]
  have hLift1 : ∀ (z : ℝ) (p : ℝ × ℝ), (liftPt2D z p) 1 = p.2 := fun _ _ => by
    simp [liftPt2D, BraidClosure.mkR3]
  have hLift2 : ∀ (z : ℝ) (p : ℝ × ℝ), (liftPt2D z p) 2 = z := fun _ _ => by
    simp [liftPt2D, BraidClosure.mkR3]
  have hLiftAffine : ∀ (z : ℝ) (p₁ p₂ : ℝ × ℝ) (a b : ℝ),
      a + b = 1 → liftPt2D z (a • p₁ + b • p₂) = a • liftPt2D z p₁ + b • liftPt2D z p₂ := by
    intro z p₁ p₂ a b hab
    ext i
    fin_cases i <;> simp [liftPt2D, BraidClosure.mkR3]
    linear_combination z * hab.symm
  have hLiftSegEq : ∀ (z : ℝ) (p₁ p₂ : ℝ × ℝ),
      liftPt2D z '' segment ℝ p₁ p₂ = segment ℝ (liftPt2D z p₁) (liftPt2D z p₂) := by
    intro z p₁ p₂
    rw [segment_eq_image, segment_eq_image, ← Set.image_comp]
    refine Set.image_congr fun θ _ => ?_
    dsimp [Function.comp]
    exact hLiftAffine z p₁ p₂ (1 - θ) θ (by ring)
  have hSliceZ : ∀ (z : ℝ) (e : R3 × R3), e.1 2 ≠ e.2 2 → (sliceEdgePt3D z e) 2 = z := by
    intro z e hne
    have hd : e.2 2 - e.1 2 ≠ 0 := sub_ne_zero.mpr hne.symm
    change e.1 2 + ((z - e.1 2) / (e.2 2 - e.1 2)) * (e.2 2 - e.1 2) = z
    rw [div_mul_cancel₀ _ hd]
    ring
  have hLiftSlice : ∀ (z : ℝ) (e : R3 × R3), e.1 2 ≠ e.2 2 →
      liftPt2D z (sliceEdgePt2D z e) = sliceEdgePt3D z e := by
    intro z e hne
    ext i
    fin_cases i
    · exact hLift0 z (sliceEdgePt2D z e)
    · exact hLift1 z (sliceEdgePt2D z e)
    · exact (hLift2 z (sliceEdgePt2D z e)).trans (hSliceZ z e hne).symm
  have hSliceInSeg : ∀ (z : ℝ) (e : R3 × R3), e.1 2 < z → z < e.2 2 →
      sliceEdgePt3D z e ∈ segment ℝ e.1 e.2 := by
    intro z e h1 h2
    rw [segment_eq_image']
    refine ⟨(z - e.1 2) / (e.2 2 - e.1 2), ⟨?_, ?_⟩, rfl⟩
    · exact div_nonneg (by linarith) (by linarith)
    · exact (div_le_one (by linarith)).mpr (by linarith)

  
  have hHull3Iff : ∀ (v₀ v₁ v₂ x : R3),
      x ∈ convexHull ℝ ({v₀, v₁, v₂} : Set R3) ↔
        ∃ β₀ β₁ β₂ : ℝ, 0 ≤ β₀ ∧ 0 ≤ β₁ ∧ 0 ≤ β₂ ∧ β₀ + β₁ + β₂ = 1 ∧
          x = β₀ • v₀ + β₁ • v₁ + β₂ • v₂ := by
    intro v₀ v₁ v₂ x
    let S : Set R3 := {w : R3 | ∃ β₀ β₁ β₂ : ℝ, 0 ≤ β₀ ∧ 0 ≤ β₁ ∧ 0 ≤ β₂ ∧
      β₀ + β₁ + β₂ = 1 ∧ w = β₀ • v₀ + β₁ • v₁ + β₂ • v₂}
    constructor
    · intro hx
      have hSub : ({v₀, v₁, v₂} : Set R3) ⊆ S := by
        intro w hw
        rcases hw with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hConvS : Convex ℝ S := by
        rintro w₁ ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsum_a, rfl⟩
               w₂ ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hsum_b, rfl⟩ p q hp hq hpq
        refine ⟨p * a₀ + q * b₀, p * a₁ + q * b₁, p * a₂ + q * b₂,
          by positivity, by positivity, by positivity, by nlinarith, ?_⟩
        ext i
        change p * (a₀ * v₀ i + a₁ * v₁ i + a₂ * v₂ i) +
          q * (b₀ * v₀ i + b₁ * v₁ i + b₂ * v₂ i) =
          (p * a₀ + q * b₀) * v₀ i + (p * a₁ + q * b₁) * v₁ i + (p * a₂ + q * b₂) * v₂ i
        ring
      exact convexHull_min hSub hConvS hx
    · rintro ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hsum, rfl⟩
      have hv₀ : v₀ ∈ convexHull ℝ ({v₀, v₁, v₂} : Set R3) :=
        subset_convexHull ℝ _ (by simp)
      have hv₁ : v₁ ∈ convexHull ℝ ({v₀, v₁, v₂} : Set R3) :=
        subset_convexHull ℝ _ (by simp)
      have hv₂ : v₂ ∈ convexHull ℝ ({v₀, v₁, v₂} : Set R3) :=
        subset_convexHull ℝ _ (by simp)
      by_cases hμ : β₁ + β₂ = 0
      · have h1 : β₁ = 0 := by linarith
        have h2 : β₂ = 0 := by linarith
        have h0 : β₀ = 1 := by linarith
        rw [h0, h1, h2]
        simpa using hv₀
      · have hμ_pos : 0 < β₁ + β₂ := lt_of_le_of_ne (by linarith) (Ne.symm hμ)
        have hμ_ne : β₁ + β₂ ≠ 0 := ne_of_gt hμ_pos
        let q : R3 := (β₁ / (β₁ + β₂)) • v₁ + (β₂ / (β₁ + β₂)) • v₂
        have hq_seg : q ∈ segment ℝ v₁ v₂ := by
          rw [segment_eq_image₂]
          exact ⟨(β₁ / (β₁ + β₂), β₂ / (β₁ + β₂)),
            ⟨div_nonneg hβ₁ (le_of_lt hμ_pos), div_nonneg hβ₂ (le_of_lt hμ_pos),
             by rw [← add_div, div_self hμ_ne]⟩, rfl⟩
        have hq_hull : q ∈ convexHull ℝ ({v₀, v₁, v₂} : Set R3) :=
          (convex_convexHull ℝ _).segment_subset hv₁ hv₂ hq_seg
        have hcomb : β₀ • v₀ + (β₁ + β₂) • q ∈ convexHull ℝ ({v₀, v₁, v₂} : Set R3) :=
          convex_convexHull ℝ _ hv₀ hq_hull hβ₀ (le_of_lt hμ_pos) (by linarith)
        have hEq : β₀ • v₀ + β₁ • v₁ + β₂ • v₂ = β₀ • v₀ + (β₁ + β₂) • q := by
          ext i
          dsimp only [q]
          change β₀ * v₀ i + β₁ * v₁ i + β₂ * v₂ i =
            β₀ * v₀ i + (β₁ + β₂) * ((β₁ / (β₁ + β₂)) * v₁ i + (β₂ / (β₁ + β₂)) * v₂ i)
          field_simp [hμ_ne]
          ring
        rwa [hEq]

  
  have hChainIdx0 : ∀ (p_L p_R : ℝ × ℝ) (xs : List R3) (f : R3 → ℝ × ℝ)
      (h0 : 0 < ([p_L] ++ xs.map f ++ [p_R]).length),
      ([p_L] ++ xs.map f ++ [p_R])[0]'h0 = p_L := fun _ _ _ _ _ => rfl
  have hChainIdxMid : ∀ (p_L p_R : ℝ × ℝ) (xs : List R3) (f : R3 → ℝ × ℝ)
      (k : ℕ) (hk : k < xs.length)
      (hk1 : k + 1 < ([p_L] ++ xs.map f ++ [p_R]).length),
      ([p_L] ++ xs.map f ++ [p_R])[k + 1]'hk1 = f (xs[k]'hk) := by
    intro p_L p_R xs f k hk hk1
    change (xs.map f ++ [p_R])[k]'(by simp; omega) = f (xs[k]'hk)
    rw [List.getElem_append_left (by simp [hk]), List.getElem_map]
  have hChainIdxLast : ∀ (p_L p_R : ℝ × ℝ) (xs : List R3) (f : R3 → ℝ × ℝ)
      (hL : xs.length + 1 < ([p_L] ++ xs.map f ++ [p_R]).length),
      ([p_L] ++ xs.map f ++ [p_R])[xs.length + 1]'hL = p_R := by
    intro p_L p_R xs f hL
    change (xs.map f ++ [p_R])[xs.length]'(by simp) = p_R
    rw [List.getElem_append_right (by simp)]
    simp

  
  have hFanDown : ∀ (u₁ u₂ : R3), u₁ 2 < z_lo → u₂ 2 < z_lo →
      ∀ y ∈ convexHull ℝ ({v_k, u₁, u₂} : Set R3), y ≠ v_k → z_lo ≤ y 2 →
      ∃ b ∈ liftPt2D z_lo '' segment ℝ (sliceEdgePt2D z_lo (u₁, v_k))
              (sliceEdgePt2D z_lo (u₂, v_k)),
        y ∈ segment ℝ v_k b := by
    intro u₁ u₂ hu₁ hu₂ y hy hy_ne hy_z
    obtain ⟨lam0, lam1, lam2, hlam0, hlam1, hlam2, hlam_sum, rfl⟩ := (hHull3Iff v_k u₁ u₂ y).mp hy
    let μ : ℝ := lam1 + lam2
    have hμ_pos : 0 < μ := by
      rcases lt_or_eq_of_le (show 0 ≤ μ by dsimp only [μ]; linarith) with hpos | hzero
      · exact hpos
      · exfalso
        have h1 : lam1 = 0 := by linarith
        have h2 : lam2 = 0 := by linarith
        have h0 : lam0 = 1 := by linarith
        apply hy_ne
        rw [h0, h1, h2]
        simp
    have hμ_ne : μ ≠ 0 := ne_of_gt hμ_pos
    let α₁ : ℝ := lam1 / μ
    let α₂ : ℝ := lam2 / μ
    have hα₁ : 0 ≤ α₁ := div_nonneg hlam1 (le_of_lt hμ_pos)
    have hα₂ : 0 ≤ α₂ := div_nonneg hlam2 (le_of_lt hμ_pos)
    have hα_sum : α₁ + α₂ = 1 := by dsimp only [α₁, α₂]; rw [← add_div, div_self hμ_ne]
    let q : R3 := α₁ • u₁ + α₂ • u₂
    have hq_z : q 2 < z_lo := by
      change α₁ * u₁ 2 + α₂ * u₂ 2 < z_lo
      rcases lt_or_eq_of_le hα₁ with hα₁_pos | hα₁_zero
      · have hm1 := mul_lt_mul_of_pos_left hu₁ hα₁_pos
        have hm2 := mul_le_mul_of_nonneg_left (le_of_lt hu₂) hα₂
        have hcomb_z : α₁ * z_lo + α₂ * z_lo = z_lo := by
          rw [show α₂ = 1 - α₁ by linarith]; ring
        linarith
      · have hα₂_one : α₂ = 1 := by linarith
        rw [← hα₁_zero, hα₂_one]
        linarith
    let D_q : ℝ := v_k 2 - q 2
    let D₁ : ℝ := v_k 2 - u₁ 2
    let D₂ : ℝ := v_k 2 - u₂ 2
    have hDq_pos : 0 < D_q := by dsimp only [D_q]; linarith
    have hD₁_pos : 0 < D₁ := by dsimp only [D₁]; linarith
    have hD₂_pos : 0 < D₂ := by dsimp only [D₂]; linarith
    have hDq_ne : D_q ≠ 0 := ne_of_gt hDq_pos
    have hD₁_ne : v_k 2 - u₁ 2 ≠ 0 := ne_of_gt hD₁_pos
    have hD₂_ne : v_k 2 - u₂ 2 ≠ 0 := ne_of_gt hD₂_pos
    have hy_eq : lam0 • v_k + lam1 • u₁ + lam2 • u₂ = (1 - μ) • v_k + μ • q := by
      ext i
      dsimp only [q, α₁, α₂]
      change lam0 * v_k i + lam1 * u₁ i + lam2 * u₂ i =
        (1 - μ) * v_k i + μ * ((lam1 / μ) * u₁ i + (lam2 / μ) * u₂ i)
      have h0 : lam0 = 1 - μ := by dsimp only [μ]; linarith
      rw [h0]
      field_simp [hμ_ne]
      ring
    have hy_z_eq : (lam0 • v_k + lam1 • u₁ + lam2 • u₂) 2 = v_k 2 - μ * D_q := by
      rw [hy_eq]
      dsimp only [D_q]
      change (1 - μ) * v_k 2 + μ * q 2 = v_k 2 - μ * (v_k 2 - q 2)
      ring
    have hμ_le : μ ≤ ε₁ / D_q := by
      rw [le_div_iff₀ hDq_pos]
      dsimp only [z_lo] at hy_z
      linarith
    let τ_star : ℝ := ε₁ / D_q
    have hτ_pos : 0 < τ_star := div_pos hε₁_pos hDq_pos
    have hτ_ne : τ_star ≠ 0 := ne_of_gt hτ_pos
    let b : R3 := (1 - τ_star) • v_k + τ_star • q
    refine ⟨b, ?_, ?_⟩
    · rw [hLiftSegEq, hLiftSlice z_lo (u₁, v_k) (by linarith),
          hLiftSlice z_lo (u₂, v_k) (by linarith), segment_eq_image₂]
      let c₁ : ℝ := α₁ * D₁ / D_q
      let c₂ : ℝ := α₂ * D₂ / D_q
      have hD_comb : α₁ * D₁ + α₂ * D₂ = D_q := by
        dsimp only [D₁, D₂, D_q, q]
        change α₁ * (v_k 2 - u₁ 2) + α₂ * (v_k 2 - u₂ 2) =
          v_k 2 - (α₁ * u₁ 2 + α₂ * u₂ 2)
        linear_combination v_k 2 * hα_sum
      refine ⟨(c₁, c₂), ⟨by positivity, by positivity, ?_⟩, ?_⟩
      · dsimp only [c₁, c₂]
        rw [← add_div, hD_comb, div_self hDq_ne]
      · ext i
        dsimp only [c₁, c₂, b, τ_star, q, sliceEdgePt3D, z_lo, D₁, D₂]
        change (α₁ * (v_k 2 - u₁ 2) / D_q) *
            (u₁ i + (v_k 2 - ε₁ - u₁ 2) / (v_k 2 - u₁ 2) * (v_k i - u₁ i)) +
          (α₂ * (v_k 2 - u₂ 2) / D_q) *
            (u₂ i + (v_k 2 - ε₁ - u₂ 2) / (v_k 2 - u₂ 2) * (v_k i - u₂ i)) =
          (1 - ε₁ / D_q) * v_k i + (ε₁ / D_q) * (α₁ * u₁ i + α₂ * u₂ i)
        have h1 : (α₁ * (v_k 2 - u₁ 2) / D_q) *
            (u₁ i + (v_k 2 - ε₁ - u₁ 2) / (v_k 2 - u₁ 2) * (v_k i - u₁ i)) =
          (α₁ * D₁ / D_q - α₁ * ε₁ / D_q) * v_k i + (ε₁ / D_q) * α₁ * u₁ i := by
          dsimp only [D₁]
          field_simp [hDq_ne, hD₁_ne]
          ring
        have h2 : (α₂ * (v_k 2 - u₂ 2) / D_q) *
            (u₂ i + (v_k 2 - ε₁ - u₂ 2) / (v_k 2 - u₂ 2) * (v_k i - u₂ i)) =
          (α₂ * D₂ / D_q - α₂ * ε₁ / D_q) * v_k i + (ε₁ / D_q) * α₂ * u₂ i := by
          dsimp only [D₂]
          field_simp [hDq_ne, hD₂_ne]
          ring
        rw [h1, h2]
        field_simp [hDq_ne]
        linear_combination v_k i * hD_comb - ε₁ * v_k i * hα_sum
    · rw [segment_eq_image]
      refine ⟨μ / τ_star, ⟨div_nonneg (by dsimp only [μ]; linarith) (le_of_lt hτ_pos),
        (div_le_one hτ_pos).mpr hμ_le⟩, ?_⟩
      rw [hy_eq]
      ext i
      dsimp only [b]
      change (1 - μ / τ_star) * v_k i +
        (μ / τ_star) * ((1 - τ_star) * v_k i + τ_star * q i) =
        (1 - μ) * v_k i + μ * q i
      field_simp [hτ_ne]
      ring

  
  have hFanUp : ∀ (w₁ w₂ : R3), z_hi < w₁ 2 → z_hi < w₂ 2 →
      ∀ y ∈ convexHull ℝ ({v_k, w₁, w₂} : Set R3), y ≠ v_k → y 2 ≤ z_hi →
      ∃ b ∈ liftPt2D z_hi '' segment ℝ (sliceEdgePt2D z_hi (v_k, w₁))
              (sliceEdgePt2D z_hi (v_k, w₂)),
        y ∈ segment ℝ v_k b := by
    intro w₁ w₂ hw₁ hw₂ y hy hy_ne hy_z
    obtain ⟨lam0, lam1, lam2, hlam0, hlam1, hlam2, hlam_sum, rfl⟩ := (hHull3Iff v_k w₁ w₂ y).mp hy
    let μ : ℝ := lam1 + lam2
    have hμ_pos : 0 < μ := by
      rcases lt_or_eq_of_le (show 0 ≤ μ by dsimp only [μ]; linarith) with hpos | hzero
      · exact hpos
      · exfalso
        have h1 : lam1 = 0 := by linarith
        have h2 : lam2 = 0 := by linarith
        have h0 : lam0 = 1 := by linarith
        apply hy_ne
        rw [h0, h1, h2]
        simp
    have hμ_ne : μ ≠ 0 := ne_of_gt hμ_pos
    let α₁ : ℝ := lam1 / μ
    let α₂ : ℝ := lam2 / μ
    have hα₁ : 0 ≤ α₁ := div_nonneg hlam1 (le_of_lt hμ_pos)
    have hα₂ : 0 ≤ α₂ := div_nonneg hlam2 (le_of_lt hμ_pos)
    have hα_sum : α₁ + α₂ = 1 := by dsimp only [α₁, α₂]; rw [← add_div, div_self hμ_ne]
    let q : R3 := α₁ • w₁ + α₂ • w₂
    have hq_z : z_hi < q 2 := by
      change z_hi < α₁ * w₁ 2 + α₂ * w₂ 2
      rcases lt_or_eq_of_le hα₁ with hα₁_pos | hα₁_zero
      · have hm1 := mul_lt_mul_of_pos_left hw₁ hα₁_pos
        have hm2 := mul_le_mul_of_nonneg_left (le_of_lt hw₂) hα₂
        have hcomb_z : α₁ * z_hi + α₂ * z_hi = z_hi := by
          rw [show α₂ = 1 - α₁ by linarith]; ring
        linarith
      · have hα₂_one : α₂ = 1 := by linarith
        rw [← hα₁_zero, hα₂_one]
        linarith
    let D_q : ℝ := q 2 - v_k 2
    let D₁ : ℝ := w₁ 2 - v_k 2
    let D₂ : ℝ := w₂ 2 - v_k 2
    have hDq_pos : 0 < D_q := by dsimp only [D_q]; linarith
    have hD₁_pos : 0 < D₁ := by dsimp only [D₁]; linarith
    have hD₂_pos : 0 < D₂ := by dsimp only [D₂]; linarith
    have hDq_ne : D_q ≠ 0 := ne_of_gt hDq_pos
    have hD₁_ne : w₁ 2 - v_k 2 ≠ 0 := ne_of_gt hD₁_pos
    have hD₂_ne : w₂ 2 - v_k 2 ≠ 0 := ne_of_gt hD₂_pos
    have hy_eq : lam0 • v_k + lam1 • w₁ + lam2 • w₂ = (1 - μ) • v_k + μ • q := by
      ext i
      dsimp only [q, α₁, α₂]
      change lam0 * v_k i + lam1 * w₁ i + lam2 * w₂ i =
        (1 - μ) * v_k i + μ * ((lam1 / μ) * w₁ i + (lam2 / μ) * w₂ i)
      have h0 : lam0 = 1 - μ := by dsimp only [μ]; linarith
      rw [h0]
      field_simp [hμ_ne]
      ring
    have hy_z_eq : (lam0 • v_k + lam1 • w₁ + lam2 • w₂) 2 = v_k 2 + μ * D_q := by
      rw [hy_eq]
      dsimp only [D_q]
      change (1 - μ) * v_k 2 + μ * q 2 = v_k 2 + μ * (q 2 - v_k 2)
      ring
    have hμ_le : μ ≤ ε₁ / D_q := by
      rw [le_div_iff₀ hDq_pos]
      dsimp only [z_hi] at hy_z
      linarith
    let τ_star : ℝ := ε₁ / D_q
    have hτ_pos : 0 < τ_star := div_pos hε₁_pos hDq_pos
    have hτ_ne : τ_star ≠ 0 := ne_of_gt hτ_pos
    let b : R3 := (1 - τ_star) • v_k + τ_star • q
    refine ⟨b, ?_, ?_⟩
    · rw [hLiftSegEq, hLiftSlice z_hi (v_k, w₁) (by linarith),
          hLiftSlice z_hi (v_k, w₂) (by linarith), segment_eq_image₂]
      let c₁ : ℝ := α₁ * D₁ / D_q
      let c₂ : ℝ := α₂ * D₂ / D_q
      have hD_comb : α₁ * D₁ + α₂ * D₂ = D_q := by
        dsimp only [D₁, D₂, D_q, q]
        change α₁ * (w₁ 2 - v_k 2) + α₂ * (w₂ 2 - v_k 2) =
          (α₁ * w₁ 2 + α₂ * w₂ 2) - v_k 2
        linear_combination -v_k 2 * hα_sum
      refine ⟨(c₁, c₂), ⟨by positivity, by positivity, ?_⟩, ?_⟩
      · dsimp only [c₁, c₂]
        rw [← add_div, hD_comb, div_self hDq_ne]
      · ext i
        dsimp only [c₁, c₂, b, τ_star, q, sliceEdgePt3D, z_hi, D₁, D₂]
        change (α₁ * (w₁ 2 - v_k 2) / D_q) *
            (v_k i + (v_k 2 + ε₁ - v_k 2) / (w₁ 2 - v_k 2) * (w₁ i - v_k i)) +
          (α₂ * (w₂ 2 - v_k 2) / D_q) *
            (v_k i + (v_k 2 + ε₁ - v_k 2) / (w₂ 2 - v_k 2) * (w₂ i - v_k i)) =
          (1 - ε₁ / D_q) * v_k i + (ε₁ / D_q) * (α₁ * w₁ i + α₂ * w₂ i)
        have h1 : (α₁ * (w₁ 2 - v_k 2) / D_q) *
            (v_k i + (v_k 2 + ε₁ - v_k 2) / (w₁ 2 - v_k 2) * (w₁ i - v_k i)) =
          (α₁ * D₁ / D_q - α₁ * ε₁ / D_q) * v_k i + (ε₁ / D_q) * α₁ * w₁ i := by
          dsimp only [D₁]
          field_simp [hDq_ne, hD₁_ne]
          ring
        have h2 : (α₂ * (w₂ 2 - v_k 2) / D_q) *
            (v_k i + (v_k 2 + ε₁ - v_k 2) / (w₂ 2 - v_k 2) * (w₂ i - v_k i)) =
          (α₂ * D₂ / D_q - α₂ * ε₁ / D_q) * v_k i + (ε₁ / D_q) * α₂ * w₂ i := by
          dsimp only [D₂]
          field_simp [hDq_ne, hD₂_ne]
          ring
        rw [h1, h2]
        field_simp [hDq_ne]
        linear_combination v_k i * hD_comb - ε₁ * v_k i * hα_sum
    · rw [segment_eq_image]
      refine ⟨μ / τ_star, ⟨div_nonneg (by dsimp only [μ]; linarith) (le_of_lt hτ_pos),
        (div_le_one hτ_pos).mpr hμ_le⟩, ?_⟩
      rw [hy_eq]
      ext i
      dsimp only [b]
      change (1 - μ / τ_star) * v_k i +
        (μ / τ_star) * ((1 - τ_star) * v_k i + τ_star * q i) =
        (1 - μ) * v_k i + μ * q i
      field_simp [hτ_ne]
      ring

  
  have hFlankRay : ∀ (e : R3 × R3) (d : ℝ × ℝ),
      e.1 2 < z_lo →
      z_hi < e.2 2 →
      0 < dot2D (sliceEdgePt2D (v_k 2) e - c_k) d →
      (∀ z ∈ Set.Icc z_lo z_hi, ρ_d < dot2D (sliceEdgePt2D z e - c_k) d) →
      vBoxPtR3D v_k d ρ_d e z_lo ∈ convexHull ℝ ({v_k, e.1, e.2} : Set R3) →
      vBoxPtR3D v_k d ρ_d e z_hi ∈ convexHull ℝ ({v_k, e.1, e.2} : Set R3) →
      dot2D (sliceEdgePt2D z_lo (e.1, v_k) - c_k) d < ρ_d →
      dot2D (sliceEdgePt2D z_hi (v_k, e.2) - c_k) d < ρ_d →
      ∀ y ∈ convexHull ℝ ({v_k, e.1, e.2} : Set R3),
        y ≠ v_k → z_lo ≤ y 2 → y 2 ≤ z_hi →
        dot2D ((y 0, y 1) - c_k) d ≤ ρ_d →
        ∃ b : R3,
          (b ∈ segment ℝ (vBoxPtR3D v_k d ρ_d e z_lo) (vBoxPtR3D v_k d ρ_d e z_hi) ∨
           b ∈ segment ℝ (sliceEdgePt3D z_lo (e.1, v_k)) (vBoxPtR3D v_k d ρ_d e z_lo) ∨
           b ∈ segment ℝ (sliceEdgePt3D z_hi (v_k, e.2)) (vBoxPtR3D v_k d ρ_d e z_hi)) ∧
          y ∈ segment ℝ v_k b := by
    intro e d he1_lt he2_gt hDotΔ hOppEdge hAR_lo_in hAR_hi_in hRad_lo hRad_hi
      y hy hy_ne hy_lo hy_hi hy_dot
    let P_star : R3 := sliceEdgePt3D (v_k 2) e
    let Δ : ℝ × ℝ := sliceEdgePt2D (v_k 2) e - c_k
    let δ_fn : R3 → ℝ := fun x => dot2D ((x 0, x 1) - c_k) d
    have hD_pos : 0 < e.2 2 - e.1 2 := by linarith
    have hD_ne : e.2 2 - e.1 2 ≠ 0 := ne_of_gt hD_pos
    have hDotΔ_ne : dot2D Δ d ≠ 0 := ne_of_gt hDotΔ
    have hPstar_z : P_star 2 = v_k 2 := hSliceZ (v_k 2) e (by linarith)

    have hδ_scale : ∀ (x : R3) (t : ℝ), δ_fn (v_k + t • (x - v_k)) = t * δ_fn x := by
      intro x t
      dsimp only [δ_fn, dot2D, c_k]
      change ((v_k 0 + t * (x 0 - v_k 0)) - v_k 0) * d.1 +
        ((v_k 1 + t * (x 1 - v_k 1)) - v_k 1) * d.2 =
        t * ((x 0 - v_k 0) * d.1 + (x 1 - v_k 1) * d.2)
      ring
    have hδ_aff : ∀ (x₁ x₂ : R3) (s₁ s₂ : ℝ), s₁ + s₂ = 1 →
        δ_fn (s₁ • x₁ + s₂ • x₂) = s₁ * δ_fn x₁ + s₂ * δ_fn x₂ := by
      intro x₁ x₂ s₁ s₂ hs
      dsimp only [δ_fn, dot2D, c_k]
      change ((s₁ * x₁ 0 + s₂ * x₂ 0) - v_k 0) * d.1 +
        ((s₁ * x₁ 1 + s₂ * x₂ 1) - v_k 1) * d.2 =
        s₁ * ((x₁ 0 - v_k 0) * d.1 + (x₁ 1 - v_k 1) * d.2) +
        s₂ * ((x₂ 0 - v_k 0) * d.1 + (x₂ 1 - v_k 1) * d.2)
      rw [show s₂ = 1 - s₁ by linarith]
      ring
    have hδ_slice_sub : ∀ (z τ : ℝ),
        δ_fn (sliceEdgePt3D z e - τ • (P_star - v_k)) =
          dot2D (sliceEdgePt2D z e - c_k) d - τ * dot2D Δ d := by
      intro z τ
      dsimp only [δ_fn, dot2D, sliceEdgePt2D, Δ, P_star, c_k]
      change (((sliceEdgePt3D z e) 0 - τ * ((sliceEdgePt3D (v_k 2) e) 0 - v_k 0)) - v_k 0) * d.1 +
        (((sliceEdgePt3D z e) 1 - τ * ((sliceEdgePt3D (v_k 2) e) 1 - v_k 1)) - v_k 1) * d.2 =
        (((sliceEdgePt3D z e) 0 - v_k 0) * d.1 + ((sliceEdgePt3D z e) 1 - v_k 1) * d.2) -
        τ * ((((sliceEdgePt3D (v_k 2) e) 0 - v_k 0) * d.1 +
              ((sliceEdgePt3D (v_k 2) e) 1 - v_k 1) * d.2))
      ring

    have hBarySlice : ∀ (β₀ β₁ β₂ : ℝ), β₀ + β₁ + β₂ = 1 →
        let x := β₀ • v_k + β₁ • e.1 + β₂ • e.2
        x = sliceEdgePt3D (x 2) e - β₀ • (P_star - v_k) := by
      intro β₀ β₁ β₂ hβ
      ext i
      dsimp only [sliceEdgePt3D, P_star]
      change β₀ * v_k i + β₁ * e.1 i + β₂ * e.2 i =
        e.1 i + ((β₀ * v_k 2 + β₁ * e.1 2 + β₂ * e.2 2 - e.1 2) / (e.2 2 - e.1 2)) *
          (e.2 i - e.1 i) -
        β₀ * (e.1 i + ((v_k 2 - e.1 2) / (e.2 2 - e.1 2)) * (e.2 i - e.1 i) - v_k i)
      field_simp [hD_ne]
      rw [show β₂ = 1 - β₀ - β₁ by linarith]
      ring

    have hvBox_z : ∀ z : ℝ, (vBoxPtR3D v_k d ρ_d e z) 2 = z := by
      intro z
      dsimp only [vBoxPtR3D]
      change (sliceEdgePt3D z e) 2 -
        vBoxTauR (v_k 0, v_k 1) d (sliceEdgePt2D (v_k 2) e - (v_k 0, v_k 1)) ρ_d e z *
          (P_star 2 - v_k 2) = z
      rw [hSliceZ z e (by linarith), hPstar_z, sub_self, mul_zero, sub_zero]
    have hvBox_δ : ∀ z : ℝ, δ_fn (vBoxPtR3D v_k d ρ_d e z) = ρ_d := by
      intro z
      change δ_fn (sliceEdgePt3D z e - (vBoxTauR c_k d Δ ρ_d e z) • (P_star - v_k)) = ρ_d
      rw [hδ_slice_sub, vBoxTauR, div_mul_cancel₀ _ hDotΔ_ne]
      ring
    have hvBox_aff : ∀ (z₁ z₂ θ : ℝ),
        vBoxPtR3D v_k d ρ_d e ((1 - θ) * z₁ + θ * z₂) =
          (1 - θ) • vBoxPtR3D v_k d ρ_d e z₁ + θ • vBoxPtR3D v_k d ρ_d e z₂ := by
      intro z₁ z₂ θ
      have hTauAff : vBoxTauR (v_k 0, v_k 1) d (sliceEdgePt2D (v_k 2) e - (v_k 0, v_k 1)) ρ_d e
            ((1 - θ) * z₁ + θ * z₂) =
          (1 - θ) * vBoxTauR (v_k 0, v_k 1) d (sliceEdgePt2D (v_k 2) e - (v_k 0, v_k 1)) ρ_d e z₁ +
          θ * vBoxTauR (v_k 0, v_k 1) d (sliceEdgePt2D (v_k 2) e - (v_k 0, v_k 1)) ρ_d e z₂ := by
        dsimp only [vBoxTauR, dot2D, sliceEdgePt2D, sliceEdgePt3D]
        change (((e.1 0 + (((1 - θ) * z₁ + θ * z₂ - e.1 2) / (e.2 2 - e.1 2)) * (e.2 0 - e.1 0) - v_k 0) * d.1 +
                 (e.1 1 + (((1 - θ) * z₁ + θ * z₂ - e.1 2) / (e.2 2 - e.1 2)) * (e.2 1 - e.1 1) - v_k 1) * d.2) - ρ_d) /
                 dot2D (sliceEdgePt2D (v_k 2) e - (v_k 0, v_k 1)) d =
          (1 - θ) * ((((e.1 0 + ((z₁ - e.1 2) / (e.2 2 - e.1 2)) * (e.2 0 - e.1 0) - v_k 0) * d.1 +
                       (e.1 1 + ((z₁ - e.1 2) / (e.2 2 - e.1 2)) * (e.2 1 - e.1 1) - v_k 1) * d.2) - ρ_d) /
                       dot2D (sliceEdgePt2D (v_k 2) e - (v_k 0, v_k 1)) d) +
          θ * ((((e.1 0 + ((z₂ - e.1 2) / (e.2 2 - e.1 2)) * (e.2 0 - e.1 0) - v_k 0) * d.1 +
                 (e.1 1 + ((z₂ - e.1 2) / (e.2 2 - e.1 2)) * (e.2 1 - e.1 1) - v_k 1) * d.2) - ρ_d) /
                 dot2D (sliceEdgePt2D (v_k 2) e - (v_k 0, v_k 1)) d)
        simp only [div_eq_mul_inv]
        ring
      ext i
      dsimp only [vBoxPtR3D]
      rw [hTauAff]
      dsimp only [sliceEdgePt3D]
      let τ₁ := vBoxTauR (v_k 0, v_k 1) d (sliceEdgePt2D (v_k 2) e - (v_k 0, v_k 1)) ρ_d e z₁
      let τ₂ := vBoxTauR (v_k 0, v_k 1) d (sliceEdgePt2D (v_k 2) e - (v_k 0, v_k 1)) ρ_d e z₂
      let Ps := e.1 + ((v_k 2 - e.1 2) / (e.2 2 - e.1 2)) • (e.2 - e.1)
      change (e.1 i + (((1 - θ) * z₁ + θ * z₂ - e.1 2) / (e.2 2 - e.1 2)) * (e.2 i - e.1 i)) -
          ((1 - θ) * τ₁ + θ * τ₂) * (Ps i - v_k i) =
        (1 - θ) * ((e.1 i + ((z₁ - e.1 2) / (e.2 2 - e.1 2)) * (e.2 i - e.1 i)) -
          τ₁ * (Ps i - v_k i)) +
        θ * ((e.1 i + ((z₂ - e.1 2) / (e.2 2 - e.1 2)) * (e.2 i - e.1 i)) -
          τ₂ * (Ps i - v_k i))
      simp only [div_eq_mul_inv]
      ring

    
    obtain ⟨lam0, lam1, lam2, hlam0, hlam1, hlam2, hlam_sum, hy_bary⟩ := (hHull3Iff v_k e.1 e.2 y).mp hy
    let ζ₁ : ℝ := y 2 - v_k 2
    let δ₁ : ℝ := δ_fn y
    have hζ₁_abs : |ζ₁| ≤ ε₁ := abs_le.mpr ⟨by dsimp only [ζ₁]; dsimp only [z_lo] at hy_lo; linarith,
      by dsimp only [ζ₁]; dsimp only [z_hi] at hy_hi; linarith⟩
    let M : ℝ := max (|ζ₁| / ε₁) (δ₁ / ρ_d)
    have hM_le_one : M ≤ 1 :=
      max_le ((div_le_one hε₁_pos).mpr hζ₁_abs) ((div_le_one hρ_d).mpr hy_dot)
    have hM_pos : 0 < M := by
      by_cases hζ_ne : ζ₁ = 0
      · have hy2_eq : y 2 = v_k 2 := by dsimp only [ζ₁] at hζ_ne; linarith
        have hy_slice : y = P_star - lam0 • (P_star - v_k) := by
          have h := hBarySlice lam0 lam1 lam2 hlam_sum
          dsimp only at h
          rw [← hy_bary, hy2_eq] at h
          exact h
        have h1mlam0_pos : 0 < 1 - lam0 := by
          rcases lt_or_eq_of_le (show 0 ≤ 1 - lam0 by linarith) with hpos | hzero
          · exact hpos
          · exfalso
            apply hy_ne
            have hlam0_one : lam0 = 1 := by linarith
            rw [hy_slice, hlam0_one, one_smul, sub_sub_cancel]
        have hδ₁_eq : δ₁ = (1 - lam0) * dot2D Δ d := by
          dsimp only [δ₁]
          rw [hy_slice, hδ_slice_sub (v_k 2) lam0]
          dsimp only [Δ]
          ring
        have hδ₁_pos : 0 < δ₁ := by rw [hδ₁_eq]; exact mul_pos h1mlam0_pos hDotΔ
        exact lt_of_lt_of_le (div_pos hδ₁_pos hρ_d) (le_max_right _ _)
      · exact lt_of_lt_of_le (div_pos (abs_pos.mpr hζ_ne) hε₁_pos) (le_max_left _ _)
    have hM_ne : M ≠ 0 := ne_of_gt hM_pos
    let t_star : ℝ := M⁻¹
    have ht_pos : 0 < t_star := inv_pos.mpr hM_pos
    let b : R3 := v_k + t_star • (y - v_k)
    have hy_in_seg : y ∈ segment ℝ v_k b := by
      rw [segment_eq_image']
      refine ⟨M, ⟨le_of_lt hM_pos, hM_le_one⟩, ?_⟩
      dsimp only [b, t_star]
      rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hM_ne, one_smul, add_sub_cancel]

    have hμ_le_M : lam1 + lam2 ≤ M := by
      by_contra hgt
      have hM_lt_μ : M < lam1 + lam2 := not_le.mp hgt
      let μ : ℝ := lam1 + lam2
      have hμ_pos : 0 < μ := lt_trans hM_pos hM_lt_μ
      have hμ_ne : μ ≠ 0 := ne_of_gt hμ_pos
      let q : R3 := (0 : ℝ) • v_k + (lam1 / μ) • e.1 + (lam2 / μ) • e.2
      have hq_sum : (0 : ℝ) + lam1 / μ + lam2 / μ = 1 := by
        dsimp only [μ]; rw [zero_add, ← add_div, div_self hμ_ne]
      have hq_ray : q = v_k + μ⁻¹ • (y - v_k) := by
        ext i
        rw [hy_bary]
        dsimp only [q]
        change 0 * v_k i + (lam1 / μ) * e.1 i + (lam2 / μ) * e.2 i =
          v_k i + μ⁻¹ * ((lam0 * v_k i + lam1 * e.1 i + lam2 * e.2 i) - v_k i)
        have h0 : lam0 = 1 - μ := by dsimp only [μ]; linarith
        rw [h0]
        field_simp [hμ_ne]
        ring
      have hζ_le_M : |ζ₁| ≤ M * ε₁ := (div_le_iff₀ hε₁_pos).mp (le_max_left _ _)
      have hq_abs : |q 2 - v_k 2| ≤ ε₁ := by
        have hq2 : q 2 - v_k 2 = μ⁻¹ * ζ₁ := by
          rw [hq_ray]
          dsimp only [ζ₁]
          change (v_k 2 + μ⁻¹ * (y 2 - v_k 2)) - v_k 2 = μ⁻¹ * (y 2 - v_k 2)
          ring
        rw [hq2, abs_mul, abs_of_pos (inv_pos.mpr hμ_pos)]
        have hlt : |ζ₁| ≤ μ * ε₁ := le_trans hζ_le_M (by dsimp only [μ]; nlinarith)
        calc μ⁻¹ * |ζ₁| ≤ μ⁻¹ * (μ * ε₁) :=
              mul_le_mul_of_nonneg_left hlt (le_of_lt (inv_pos.mpr hμ_pos))
          _ = ε₁ := inv_mul_cancel_left₀ hμ_ne ε₁
      have hq_Icc : q 2 ∈ Set.Icc z_lo z_hi :=
        ⟨by dsimp only [z_lo]; linarith [(abs_le.mp hq_abs).1],
         by dsimp only [z_hi]; linarith [(abs_le.mp hq_abs).2]⟩
      have hq_slice : q = sliceEdgePt3D (q 2) e := by
        have h := hBarySlice 0 (lam1 / μ) (lam2 / μ) hq_sum
        dsimp only at h
        simpa [q] using h
      have hOpp : ρ_d < δ_fn q := by
        have h := hOppEdge (q 2) hq_Icc
        dsimp only [δ_fn, sliceEdgePt2D] at h ⊢
        rwa [← hq_slice] at h
      have hδq : δ_fn q = μ⁻¹ * δ₁ := by
        rw [hq_ray, hδ_scale]
      rw [hδq] at hOpp
      have hmul : μ * ρ_d < δ₁ := by
        calc μ * ρ_d < μ * (μ⁻¹ * δ₁) := mul_lt_mul_of_pos_left hOpp hμ_pos
          _ = δ₁ := mul_inv_cancel_left₀ hμ_ne δ₁
      have hμ_lt_div : μ < δ₁ / ρ_d := (lt_div_iff₀ hρ_d).mpr hmul
      have hdiv_le_M : δ₁ / ρ_d ≤ M := le_max_right _ _
      dsimp only [μ] at hμ_lt_div
      linarith

    have hb_hull : b ∈ convexHull ℝ ({v_k, e.1, e.2} : Set R3) := by
      rw [hHull3Iff]
      refine ⟨1 - t_star * (lam1 + lam2), t_star * lam1, t_star * lam2, ?_, by positivity, by positivity,
        by ring, ?_⟩
      · have hle : t_star * (lam1 + lam2) ≤ t_star * M :=
          mul_le_mul_of_nonneg_left hμ_le_M (le_of_lt ht_pos)
        have h1 : t_star * M = 1 := inv_mul_cancel₀ hM_ne
        linarith
      · ext i
        dsimp only [b]
        rw [hy_bary]
        have h0 : lam0 = 1 - (lam1 + lam2) := by linarith
        rw [h0]
        change v_k i + t_star * (((1 - (lam1 + lam2)) * v_k i + lam1 * e.1 i + lam2 * e.2 i) - v_k i) =
          (1 - t_star * (lam1 + lam2)) * v_k i + (t_star * lam1) * e.1 i + (t_star * lam2) * e.2 i
        ring

    have hb_abs : |b 2 - v_k 2| ≤ ε₁ := by
      have hb2 : b 2 - v_k 2 = t_star * ζ₁ := by
        dsimp only [b, ζ₁]
        change (v_k 2 + t_star * (y 2 - v_k 2)) - v_k 2 = t_star * (y 2 - v_k 2)
        ring
      rw [hb2, abs_mul, abs_of_pos ht_pos]
      have hle : |ζ₁| ≤ M * ε₁ := (div_le_iff₀ hε₁_pos).mp (le_max_left _ _)
      calc t_star * |ζ₁| ≤ t_star * (M * ε₁) := mul_le_mul_of_nonneg_left hle (le_of_lt ht_pos)
        _ = ε₁ := inv_mul_cancel_left₀ hM_ne ε₁
    have hb_lo : z_lo ≤ b 2 := by dsimp only [z_lo]; linarith [(abs_le.mp hb_abs).1]
    have hb_hi : b 2 ≤ z_hi := by dsimp only [z_hi]; linarith [(abs_le.mp hb_abs).2]
    have hb_δ : δ_fn b ≤ ρ_d := by
      rw [hδ_scale]
      have hle : δ₁ ≤ M * ρ_d := (div_le_iff₀ hρ_d).mp (le_max_right _ _)
      calc t_star * δ₁ ≤ t_star * (M * ρ_d) := mul_le_mul_of_nonneg_left hle (le_of_lt ht_pos)
        _ = ρ_d := inv_mul_cancel_left₀ hM_ne ρ_d

    refine ⟨b, ?_, hy_in_seg⟩
    rcases max_choice (|ζ₁| / ε₁) (δ₁ / ρ_d) with hM_z | hM_d
    · 
      rcases lt_or_ge ζ₁ 0 with hζ_neg | hζ_nonneg
      · 
        right; left
        have hb2_lo : b 2 = z_lo := by
          have hM_eq : M = -ζ₁ / ε₁ := by
            change max (|ζ₁| / ε₁) (δ₁ / ρ_d) = -ζ₁ / ε₁
            rw [hM_z, abs_of_neg hζ_neg]
          have hζ_eq : ζ₁ = -M * ε₁ := by
            have h := congrArg (· * ε₁) hM_eq
            rw [div_mul_cancel₀ _ (ne_of_gt hε₁_pos)] at h
            linarith
          have hb2 : b 2 = v_k 2 + t_star * ζ₁ := rfl
          rw [hb2, hζ_eq]
          dsimp only [t_star, z_lo]
          field_simp [hM_ne]
          ring
        let p₁ : R3 := sliceEdgePt3D z_lo (e.1, v_k)
        let p₂ : R3 := sliceEdgePt3D z_lo e
        have hSliceLo : ∀ x ∈ convexHull ℝ ({v_k, e.1, e.2} : Set R3), x 2 = z_lo →
            ∃ s ∈ Set.Icc (0 : ℝ) 1, x = (1 - s) • p₁ + s • p₂ := by
          intro x hx hx2
          obtain ⟨γ₀, γ₁, γ₂, hγ₀, hγ₁, hγ₂, hγ_sum, rfl⟩ := (hHull3Iff v_k e.1 e.2 x).mp hx
          have h1 : 0 < z_lo - e.1 2 := by linarith
          have h2 : 0 < v_k 2 - e.1 2 := by linarith
          have h1_ne : z_lo - e.1 2 ≠ 0 := ne_of_gt h1
          have h1_ne' : v_k 2 - ε₁ - e.1 2 ≠ 0 := h1_ne
          have h2_ne : v_k 2 - e.1 2 ≠ 0 := ne_of_gt h2
          let s : ℝ := γ₂ * (e.2 2 - e.1 2) / (z_lo - e.1 2)
          have hε₁_eq : ε₁ = v_k 2 - (γ₀ * v_k 2 + γ₁ * e.1 2 + γ₂ * e.2 2) := by
            have hx2' : γ₀ * v_k 2 + γ₁ * e.1 2 + γ₂ * e.2 2 = v_k 2 - ε₁ := hx2
            linarith
          have h1ms : 1 - s = γ₀ * (v_k 2 - e.1 2) / (z_lo - e.1 2) := by
            dsimp only [s, z_lo]
            field_simp [h1_ne']
            rw [hε₁_eq, show γ₁ = 1 - γ₀ - γ₂ by linarith]
            ring
          refine ⟨s, ⟨by positivity, ?_⟩, ?_⟩
          · have hnn : 0 ≤ 1 - s := by rw [h1ms]; positivity
            linarith
          · ext i
            rw [h1ms]
            dsimp only [s, p₁, p₂, sliceEdgePt3D, z_lo]
            change γ₀ * v_k i + γ₁ * e.1 i + γ₂ * e.2 i =
              (γ₀ * (v_k 2 - e.1 2) / (v_k 2 - ε₁ - e.1 2)) *
                (e.1 i + ((v_k 2 - ε₁ - e.1 2) / (v_k 2 - e.1 2)) * (v_k i - e.1 i)) +
              (γ₂ * (e.2 2 - e.1 2) / (v_k 2 - ε₁ - e.1 2)) *
                (e.1 i + ((v_k 2 - ε₁ - e.1 2) / (e.2 2 - e.1 2)) * (e.2 i - e.1 i))
            field_simp [h1_ne', h2_ne, hD_ne]
            rw [hε₁_eq, show γ₁ = 1 - γ₀ - γ₂ by linarith]
            ring
        obtain ⟨s_b, ⟨hsb0, _⟩, hb_seg⟩ := hSliceLo b hb_hull hb2_lo
        obtain ⟨lam_star, ⟨hlams0, _⟩, hAR_seg⟩ :=
          hSliceLo (vBoxPtR3D v_k d ρ_d e z_lo) hAR_lo_in (hvBox_z z_lo)
        have hδ_p₁ : δ_fn p₁ < ρ_d := hRad_lo
        have hδ_p₂ : ρ_d < δ_fn p₂ := hOppEdge z_lo ⟨le_rfl, by linarith⟩
        have hδ_AR : δ_fn (vBoxPtR3D v_k d ρ_d e z_lo) = ρ_d := hvBox_δ z_lo
        rw [hAR_seg, hδ_aff p₁ p₂ (1 - lam_star) lam_star (by ring)] at hδ_AR
        have hδ_b_eq : δ_fn b = (1 - s_b) * δ_fn p₁ + s_b * δ_fn p₂ := by
          rw [hb_seg, hδ_aff p₁ p₂ (1 - s_b) s_b (by ring)]
        have hlams_pos : 0 < lam_star := by
          rcases lt_or_eq_of_le hlams0 with hpos | hzero
          · exact hpos
          · exfalso; rw [← hzero] at hδ_AR; linarith
        have hlams_ne : lam_star ≠ 0 := ne_of_gt hlams_pos
        have hsb_le : s_b ≤ lam_star := by nlinarith
        rw [segment_eq_image]
        refine ⟨s_b / lam_star, ⟨div_nonneg hsb0 (le_of_lt hlams_pos),
          (div_le_one hlams_pos).mpr hsb_le⟩, ?_⟩
        rw [hAR_seg, hb_seg]
        ext i
        change (1 - s_b / lam_star) * p₁ i +
          (s_b / lam_star) * ((1 - lam_star) * p₁ i + lam_star * p₂ i) =
          (1 - s_b) * p₁ i + s_b * p₂ i
        field_simp [hlams_ne]
        ring
      · 
        right; right
        have hb2_hi : b 2 = z_hi := by
          have hM_eq : M = ζ₁ / ε₁ := by
            change max (|ζ₁| / ε₁) (δ₁ / ρ_d) = ζ₁ / ε₁
            rw [hM_z, abs_of_nonneg hζ_nonneg]
          have hζ_eq : ζ₁ = M * ε₁ := by
            have h := congrArg (· * ε₁) hM_eq
            rw [div_mul_cancel₀ _ (ne_of_gt hε₁_pos)] at h
            linarith
          have hb2 : b 2 = v_k 2 + t_star * ζ₁ := rfl
          rw [hb2, hζ_eq]
          dsimp only [t_star, z_hi]
          field_simp [hM_ne]
        let q₁ : R3 := sliceEdgePt3D z_hi (v_k, e.2)
        let q₂ : R3 := sliceEdgePt3D z_hi e
        have hSliceHi : ∀ x ∈ convexHull ℝ ({v_k, e.1, e.2} : Set R3), x 2 = z_hi →
            ∃ s ∈ Set.Icc (0 : ℝ) 1, x = (1 - s) • q₁ + s • q₂ := by
          intro x hx hx2
          obtain ⟨γ₀, γ₁, γ₂, hγ₀, hγ₁, hγ₂, hγ_sum, rfl⟩ := (hHull3Iff v_k e.1 e.2 x).mp hx
          have h1 : 0 < e.2 2 - z_hi := by linarith
          have h2 : 0 < e.2 2 - v_k 2 := by linarith
          have h1_ne : e.2 2 - z_hi ≠ 0 := ne_of_gt h1
          have h1_ne' : e.2 2 - (v_k 2 + ε₁) ≠ 0 := h1_ne
          have h2_ne : e.2 2 - v_k 2 ≠ 0 := ne_of_gt h2
          let s : ℝ := γ₁ * (e.2 2 - e.1 2) / (e.2 2 - z_hi)
          have hε₁_eq : ε₁ = (γ₀ * v_k 2 + γ₁ * e.1 2 + γ₂ * e.2 2) - v_k 2 := by
            have hx2' : γ₀ * v_k 2 + γ₁ * e.1 2 + γ₂ * e.2 2 = v_k 2 + ε₁ := hx2
            linarith
          have h1ms : 1 - s = γ₀ * (e.2 2 - v_k 2) / (e.2 2 - z_hi) := by
            dsimp only [s, z_hi]
            field_simp [h1_ne']
            rw [hε₁_eq, show γ₂ = 1 - γ₀ - γ₁ by linarith]
            ring
          refine ⟨s, ⟨by positivity, ?_⟩, ?_⟩
          · have hnn : 0 ≤ 1 - s := by rw [h1ms]; positivity
            linarith
          · ext i
            rw [h1ms]
            dsimp only [s, q₁, q₂, sliceEdgePt3D, z_hi]
            change γ₀ * v_k i + γ₁ * e.1 i + γ₂ * e.2 i =
              (γ₀ * (e.2 2 - v_k 2) / (e.2 2 - (v_k 2 + ε₁))) *
                (v_k i + ((v_k 2 + ε₁ - v_k 2) / (e.2 2 - v_k 2)) * (e.2 i - v_k i)) +
              (γ₁ * (e.2 2 - e.1 2) / (e.2 2 - (v_k 2 + ε₁))) *
                (e.1 i + ((v_k 2 + ε₁ - e.1 2) / (e.2 2 - e.1 2)) * (e.2 i - e.1 i))
            field_simp [h1_ne', h2_ne, hD_ne]
            rw [hε₁_eq, show γ₂ = 1 - γ₀ - γ₁ by linarith]
            ring
        obtain ⟨s_b, ⟨hsb0, _⟩, hb_seg⟩ := hSliceHi b hb_hull hb2_hi
        obtain ⟨lam_star, ⟨hlams0, _⟩, hAR_seg⟩ :=
          hSliceHi (vBoxPtR3D v_k d ρ_d e z_hi) hAR_hi_in (hvBox_z z_hi)
        have hδ_q₁ : δ_fn q₁ < ρ_d := hRad_hi
        have hδ_q₂ : ρ_d < δ_fn q₂ := hOppEdge z_hi ⟨by linarith, le_rfl⟩
        have hδ_AR : δ_fn (vBoxPtR3D v_k d ρ_d e z_hi) = ρ_d := hvBox_δ z_hi
        rw [hAR_seg, hδ_aff q₁ q₂ (1 - lam_star) lam_star (by ring)] at hδ_AR
        have hδ_b_eq : δ_fn b = (1 - s_b) * δ_fn q₁ + s_b * δ_fn q₂ := by
          rw [hb_seg, hδ_aff q₁ q₂ (1 - s_b) s_b (by ring)]
        have hlams_pos : 0 < lam_star := by
          rcases lt_or_eq_of_le hlams0 with hpos | hzero
          · exact hpos
          · exfalso; rw [← hzero] at hδ_AR; linarith
        have hlams_ne : lam_star ≠ 0 := ne_of_gt hlams_pos
        have hsb_le : s_b ≤ lam_star := by nlinarith
        rw [segment_eq_image]
        refine ⟨s_b / lam_star, ⟨div_nonneg hsb0 (le_of_lt hlams_pos),
          (div_le_one hlams_pos).mpr hsb_le⟩, ?_⟩
        rw [hAR_seg, hb_seg]
        ext i
        change (1 - s_b / lam_star) * q₁ i +
          (s_b / lam_star) * ((1 - lam_star) * q₁ i + lam_star * q₂ i) =
          (1 - s_b) * q₁ i + s_b * q₂ i
        field_simp [hlams_ne]
        ring
    · 
      left
      have hδ₁_eq : δ₁ = M * ρ_d := by
        have h : M = δ₁ / ρ_d := hM_d
        have h' := congrArg (· * ρ_d) h
        rw [div_mul_cancel₀ _ (ne_of_gt hρ_d)] at h'
        exact h'.symm
      have hb_δ_eq : δ_fn b = ρ_d := by
        rw [hδ_scale]
        change t_star * δ₁ = ρ_d
        rw [hδ₁_eq]
        exact inv_mul_cancel_left₀ hM_ne ρ_d
      obtain ⟨β₀, β₁, β₂, _, _, _, hβ_sum, hb_bary⟩ := (hHull3Iff v_k e.1 e.2 b).mp hb_hull
      have hb_slice : b = sliceEdgePt3D (b 2) e - β₀ • (P_star - v_k) := by
        have h := hBarySlice β₀ β₁ β₂ hβ_sum
        dsimp only at h
        rwa [← hb_bary] at h
      have hβ₀_eq : β₀ = vBoxTauR (v_k 0, v_k 1) d
          (sliceEdgePt2D (v_k 2) e - (v_k 0, v_k 1)) ρ_d e (b 2) := by
        have h := hb_δ_eq
        rw [hb_slice, hδ_slice_sub (b 2) β₀] at h
        dsimp only [vBoxTauR]
        change β₀ = (dot2D (sliceEdgePt2D (b 2) e - c_k) d - ρ_d) / dot2D Δ d
        rw [eq_div_iff hDotΔ_ne]
        linarith
      have hb_pt : b = vBoxPtR3D v_k d ρ_d e (b 2) := by
        dsimp only [vBoxPtR3D]
        rw [← hβ₀_eq]
        exact hb_slice
      let θ_b : ℝ := (b 2 - z_lo) / (2 * ε₁)
      have h2ε_pos : 0 < 2 * ε₁ := by linarith
      have h2ε_ne : 2 * ε₁ ≠ 0 := ne_of_gt h2ε_pos
      have hθ_z : (1 - θ_b) * z_lo + θ_b * z_hi = b 2 := by
        dsimp only [θ_b, z_lo, z_hi]
        field_simp [h2ε_ne]
        ring
      rw [segment_eq_image]
      refine ⟨θ_b, ⟨div_nonneg (by linarith) (le_of_lt h2ε_pos),
        (div_le_one h2ε_pos).mpr (by dsimp only [z_lo]; dsimp only [z_hi] at hb_hi; linarith)⟩, ?_⟩
      dsimp only
      rw [← hvBox_aff z_lo z_hi θ_b, hθ_z, ← hb_pt]

  
  have hDotNeg : ∀ (p : ℝ × ℝ), dot2D p (-d_k) = -dot2D p d_k := by
    intro p; dsimp only [dot2D]; change p.1 * (-d_k.1) + p.2 * (-d_k.2) = -(p.1 * d_k.1 + p.2 * d_k.2); ring
  have hReflPt : ∀ (z : ℝ), vBoxPtR3D v_k (-d_k) ρ_d e_L z = vBoxPtL3D v_k d_k ρ_d e_L z := by
    intro z
    dsimp only [vBoxPtR3D, vBoxPtL3D, vBoxTauR, vBoxTauL]
    rw [hDotNeg, hDotNeg]
    have hEqTau : (-dot2D (sliceEdgePt2D z e_L - (v_k 0, v_k 1)) d_k - ρ_d) /
        (-dot2D (sliceEdgePt2D (v_k 2) e_L - (v_k 0, v_k 1)) d_k) =
        (dot2D (sliceEdgePt2D z e_L - (v_k 0, v_k 1)) d_k + ρ_d) /
        dot2D (sliceEdgePt2D (v_k 2) e_L - (v_k 0, v_k 1)) d_k := by
      rw [show -dot2D (sliceEdgePt2D z e_L - (v_k 0, v_k 1)) d_k - ρ_d =
        -(dot2D (sliceEdgePt2D z e_L - (v_k 0, v_k 1)) d_k + ρ_d) by ring, neg_div_neg_eq]
    rw [hEqTau]

  
  apply Set.Subset.antisymm
  · 
    rintro y ⟨hy_carr, hy_Ck1⟩
    rcases hy_Ck1 with ⟨hy_Bk, hy_lo, hy_hi⟩
    by_cases hy_vk : y = v_k
    · rw [hy_vk]
      let b₀ : R3 := liftPt2D z_lo aL_lo
      have hb₀_mem : b₀ ∈
          ((liftPt2D z_lo '' polyChainSet2D γ_lo₁) ∪
           (liftPt2D z_hi '' polyChainSet2D γ_hi₁) ∪
           segment ℝ (liftPt2D z_lo aL_lo) (liftPt2D z_hi aL_hi) ∪
           segment ℝ (liftPt2D z_lo aR_lo) (liftPt2D z_hi aR_hi)) :=
        Or.inl (Or.inr (left_mem_segment ℝ _ _))
      exact Set.mem_biUnion hb₀_mem (left_mem_segment ℝ v_k b₀)
    · simp only [surfCarrier, Set.mem_iUnion] at hy_carr
      rcases hy_carr with ⟨t, ht_mem, hy_t⟩
      have hvk_in_t : v_k ∈ surfTriVerts t := by
        by_contra hnot
        have habs_k : |y 2 - v_k 2| ≤ ε_k :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        exact hNonInc t ht_mem hnot y hy_t habs_k hy_Bk
      have heL_mem : e_L ∈ ([e_R] ++ ext_rest ++ [e_L]) := by simp
      have heR_mem : e_R ∈ ([e_R] ++ ext_rest ++ [e_L]) := by simp
      have heL_z := hext_z e_L heL_mem
      have heR_z := hext_z e_R heR_mem
      rcases hStarCases t ht_mem hvk_in_t with hEqL | hEqR | ⟨s, hs, hEqDown⟩ | ⟨s, hs, hEqUp⟩
      · 
        have hy_hull : y ∈ convexHull ℝ ({v_k, e_L.1, e_L.2} : Set R3) := by
          unfold surfTriHull at hy_t; rwa [hEqL] at hy_t
        have hdown0_pos : 0 < down_u.length := by omega
        have hup0_pos : 0 < up_w.length := by omega
        have heL1_mem : e_L.1 ∈ down_u := hdown_0 hdown0_pos ▸ List.getElem_mem hdown0_pos
        have heL2_mem : e_L.2 ∈ up_w := hup_0 hup0_pos ▸ List.getElem_mem hup0_pos
        have hOpen1 := (hDown_open_lo hz_lo_lt_vk e_L.1 heL1_mem).1
        have hOpen2 := (hUp_open_hi hvk_lt_z_hi e_L.2 heL2_mem).1
        obtain ⟨b, hb_cases, hy_seg⟩ := hFlankRay e_L (-d_k)
          (by linarith [heL_z.1]) (by linarith [heL_z.2])
          (by rw [hDotNeg]; linarith)
          (fun z hz => by
            have hz_k : z ∈ Set.Icc (v_k 2 - ε_k) (v_k 2 + ε_k) :=
              ⟨by dsimp only [z_lo] at hz; linarith [hz.1],
               by dsimp only [z_hi] at hz; linarith [hz.2]⟩
            have h := (hBoxZ z hz_k).2.2.2.2.2.2.2.2.2.2.2.2.1
            rw [hDotNeg]; linarith)
          (by rw [hReflPt]; exact hAL_lo_hull)
          (by rw [hReflPt]; exact hAL_hi_hull)
          (by rw [hDotNeg]; simp only [dot2D, Prod.fst_sub, Prod.snd_sub, c_k]; linarith [(abs_lt.mp hOpen1).1])
          (by rw [hDotNeg]; simp only [dot2D, Prod.fst_sub, Prod.snd_sub, c_k]; linarith [(abs_lt.mp hOpen2).1])
          y hy_hull hy_vk hy_lo hy_hi
          (by rw [hDotNeg]; simp only [dot2D, Prod.fst_sub, Prod.snd_sub, c_k]; linarith [(abs_le.mp hy_Bk.1).1])
        rw [hReflPt z_lo, hReflPt z_hi, ← hLift_aL_lo, ← hLift_aL_hi] at hb_cases
        refine Set.mem_biUnion ?_ hy_seg
        rcases hb_cases with hb_wall | hb_lo | hb_hi
        · exact Or.inl (Or.inr hb_wall)
        · left; left; left
          rw [segment_symm, ← hLiftSlice z_lo (e_L.1, v_k) (by linarith [heL_z.1]),
              ← hLiftSegEq] at hb_lo
          refine Set.image_mono ?_ hb_lo
          intro q hq
          have hlen_lo : 0 < γ_lo₁.length - 1 := by simp [γ_lo₁, vBoxGammaLo]
          refine Set.mem_iUnion.mpr ⟨⟨0, hlen_lo⟩, ?_⟩
          have h0 : γ_lo₁[0]'(Nat.lt_of_lt_of_le hlen_lo (Nat.sub_le _ _)) = aL_lo :=
            hChainIdx0 _ _ _ _ _
          have h1 : γ_lo₁[0 + 1]'(Nat.add_lt_of_lt_sub hlen_lo) = sliceEdgePt2D z_lo (e_L.1, v_k) := by
            have htmp := hChainIdxMid _ _ down_u _ 0 hdown0_pos (Nat.add_lt_of_lt_sub hlen_lo)
            rwa [hdown_0 hdown0_pos] at htmp
          simpa only [h0, h1] using hq
        · left; left; right
          rw [segment_symm, ← hLiftSlice z_hi (v_k, e_L.2) (by linarith [heL_z.2]),
              ← hLiftSegEq] at hb_hi
          refine Set.image_mono ?_ hb_hi
          intro q hq
          have hlen_hi : 0 < γ_hi₁.length - 1 := by simp [γ_hi₁, vBoxGammaHi]
          refine Set.mem_iUnion.mpr ⟨⟨0, hlen_hi⟩, ?_⟩
          have h0 : γ_hi₁[0]'(Nat.lt_of_lt_of_le hlen_hi (Nat.sub_le _ _)) = aL_hi :=
            hChainIdx0 _ _ _ _ _
          have h1 : γ_hi₁[0 + 1]'(Nat.add_lt_of_lt_sub hlen_hi) = sliceEdgePt2D z_hi (v_k, e_L.2) := by
            have htmp := hChainIdxMid _ _ up_w _ 0 hup0_pos (Nat.add_lt_of_lt_sub hlen_hi)
            rwa [hup_0 hup0_pos] at htmp
          simpa only [h0, h1] using hq
      · 
        have hy_hull : y ∈ convexHull ℝ ({v_k, e_R.1, e_R.2} : Set R3) := by
          unfold surfTriHull at hy_t; rwa [hEqR] at hy_t
        have hdownL_lt : down_u.length - 1 < down_u.length := by omega
        have hupL_lt : up_w.length - 1 < up_w.length := by omega
        have heR1_mem : e_R.1 ∈ down_u := hdown_last hdownL_lt ▸ List.getElem_mem hdownL_lt
        have heR2_mem : e_R.2 ∈ up_w := hup_last hupL_lt ▸ List.getElem_mem hupL_lt
        have hOpen1 := (hDown_open_lo hz_lo_lt_vk e_R.1 heR1_mem).1
        have hOpen2 := (hUp_open_hi hvk_lt_z_hi e_R.2 heR2_mem).1
        obtain ⟨b, hb_cases, hy_seg⟩ := hFlankRay e_R d_k
          (by linarith [heR_z.1]) (by linarith [heR_z.2])
          hDotR_pos
          (fun z hz => by
            have hz_k : z ∈ Set.Icc (v_k 2 - ε_k) (v_k 2 + ε_k) :=
              ⟨by dsimp only [z_lo] at hz; linarith [hz.1],
               by dsimp only [z_hi] at hz; linarith [hz.2]⟩
            exact (hBoxZ z hz_k).2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          hAR_lo_hull
          hAR_hi_hull
          (by simp only [dot2D, Prod.fst_sub, Prod.snd_sub, c_k]; linarith [(abs_lt.mp hOpen1).2])
          (by simp only [dot2D, Prod.fst_sub, Prod.snd_sub, c_k]; linarith [(abs_lt.mp hOpen2).2])
          y hy_hull hy_vk hy_lo hy_hi
          (by simp only [dot2D, Prod.fst_sub, Prod.snd_sub, c_k]; linarith [(abs_le.mp hy_Bk.1).2])
        rw [← hLift_aR_lo, ← hLift_aR_hi] at hb_cases
        refine Set.mem_biUnion ?_ hy_seg
        rcases hb_cases with hb_wall | hb_lo | hb_hi
        · exact Or.inr hb_wall
        · left; left; left
          rw [← hLiftSlice z_lo (e_R.1, v_k) (by linarith [heR_z.1]), ← hLiftSegEq] at hb_lo
          refine Set.image_mono ?_ hb_lo
          intro q hq
          have hidx_lo : down_u.length < γ_lo₁.length - 1 := by simp [γ_lo₁, vBoxGammaLo]
          refine Set.mem_iUnion.mpr ⟨⟨down_u.length, hidx_lo⟩, ?_⟩
          have hr_eq : (down_u.length - 1) + 1 = down_u.length := by omega
          have h0 : γ_lo₁[down_u.length]'(Nat.lt_of_lt_of_le hidx_lo (Nat.sub_le _ _)) =
              sliceEdgePt2D z_lo (e_R.1, v_k) := by
            have htmp : γ_lo₁[(down_u.length - 1) + 1]'(by simp [γ_lo₁, vBoxGammaLo]) =
                sliceEdgePt2D z_lo (down_u[down_u.length - 1]'hdownL_lt, v_k) :=
              hChainIdxMid _ _ down_u _ (down_u.length - 1) hdownL_lt _
            rw [hdown_last hdownL_lt] at htmp
            simpa only [hr_eq] using htmp
          have h1 : γ_lo₁[down_u.length + 1]'(Nat.add_lt_of_lt_sub hidx_lo) = aR_lo :=
            hChainIdxLast _ _ down_u _ _
          simpa only [h0, h1] using hq
        · left; left; right
          rw [← hLiftSlice z_hi (v_k, e_R.2) (by linarith [heR_z.2]), ← hLiftSegEq] at hb_hi
          refine Set.image_mono ?_ hb_hi
          intro q hq
          have hidx_hi : up_w.length < γ_hi₁.length - 1 := by simp [γ_hi₁, vBoxGammaHi]
          refine Set.mem_iUnion.mpr ⟨⟨up_w.length, hidx_hi⟩, ?_⟩
          have hr_eq : (up_w.length - 1) + 1 = up_w.length := by omega
          have h0 : γ_hi₁[up_w.length]'(Nat.lt_of_lt_of_le hidx_hi (Nat.sub_le _ _)) =
              sliceEdgePt2D z_hi (v_k, e_R.2) := by
            have htmp : γ_hi₁[(up_w.length - 1) + 1]'(by simp [γ_hi₁, vBoxGammaHi]) =
                sliceEdgePt2D z_hi (v_k, up_w[up_w.length - 1]'hupL_lt) :=
              hChainIdxMid _ _ up_w _ (up_w.length - 1) hupL_lt _
            rw [hup_last hupL_lt] at htmp
            simpa only [hr_eq] using htmp
          have h1 : γ_hi₁[up_w.length + 1]'(Nat.add_lt_of_lt_sub hidx_hi) = aR_hi :=
            hChainIdxLast _ _ up_w _ _
          simpa only [h0, h1] using hq
      · 
        have hs0 : s < down_u.length := Nat.lt_of_succ_lt hs
        let u₁ := down_u[s]'hs0
        let u₂ := down_u[s + 1]'hs
        have hy_hull : y ∈ convexHull ℝ ({v_k, u₁, u₂} : Set R3) := by
          unfold surfTriHull at hy_t; rwa [hEqDown] at hy_t
        obtain ⟨b, hb_img, hy_seg⟩ := hFanDown u₁ u₂
          (lt_of_le_of_lt (hdown_z u₁ (List.getElem_mem hs0)) hz_prev_lt_lo)
          (lt_of_le_of_lt (hdown_z u₂ (List.getElem_mem hs)) hz_prev_lt_lo)
          y hy_hull hy_vk hy_lo
        refine Set.mem_biUnion (Or.inl (Or.inl (Or.inl ?_))) hy_seg
        refine Set.image_mono ?_ hb_img
        intro q hq
        have hidx : s + 1 < γ_lo₁.length - 1 := by simp [γ_lo₁, vBoxGammaLo]; omega
        refine Set.mem_iUnion.mpr ⟨⟨s + 1, hidx⟩, ?_⟩
        have h0 : γ_lo₁[s + 1]'(Nat.lt_of_lt_of_le hidx (Nat.sub_le _ _)) =
            sliceEdgePt2D z_lo (u₁, v_k) :=
          hChainIdxMid _ _ down_u _ s hs0 _
        have h1 : γ_lo₁[(s + 1) + 1]'(Nat.add_lt_of_lt_sub hidx) =
            sliceEdgePt2D z_lo (u₂, v_k) :=
          hChainIdxMid _ _ down_u _ (s + 1) hs _
        simpa only [h0, h1] using hq
      · 
        have hs0 : s < up_w.length := Nat.lt_of_succ_lt hs
        let w₁ := up_w[s]'hs0
        let w₂ := up_w[s + 1]'hs
        have hy_hull : y ∈ convexHull ℝ ({v_k, w₁, w₂} : Set R3) := by
          unfold surfTriHull at hy_t; rwa [hEqUp] at hy_t
        obtain ⟨b, hb_img, hy_seg⟩ := hFanUp w₁ w₂
          (lt_of_lt_of_le hz_hi_lt_next (hup_z w₁ (List.getElem_mem hs0)))
          (lt_of_lt_of_le hz_hi_lt_next (hup_z w₂ (List.getElem_mem hs)))
          y hy_hull hy_vk hy_hi
        refine Set.mem_biUnion (Or.inl (Or.inl (Or.inr ?_))) hy_seg
        refine Set.image_mono ?_ hb_img
        intro q hq
        have hidx : s + 1 < γ_hi₁.length - 1 := by simp [γ_hi₁, vBoxGammaHi]; omega
        refine Set.mem_iUnion.mpr ⟨⟨s + 1, hidx⟩, ?_⟩
        have h0 : γ_hi₁[s + 1]'(Nat.lt_of_lt_of_le hidx (Nat.sub_le _ _)) =
            sliceEdgePt2D z_hi (v_k, w₁) :=
          hChainIdxMid _ _ up_w _ s hs0 _
        have h1 : γ_hi₁[(s + 1) + 1]'(Nat.add_lt_of_lt_sub hidx) =
            sliceEdgePt2D z_hi (v_k, w₂) :=
          hChainIdxMid _ _ up_w _ (s + 1) hs _
        simpa only [h0, h1] using hq

  · 
    have hConvBk : Convex ℝ B_k := by
      intro p hp q hq a b ha hb hab
      have hLin : ∀ (w : ℝ × ℝ) (ρ : ℝ),
          |(p.1 - c_k.1) * w.1 + (p.2 - c_k.2) * w.2| ≤ ρ →
          |(q.1 - c_k.1) * w.1 + (q.2 - c_k.2) * w.2| ≤ ρ →
          |((a * p.1 + b * q.1) - c_k.1) * w.1 + ((a * p.2 + b * q.2) - c_k.2) * w.2| ≤ ρ := by
        intro w ρ hpw hqw
        have hsplit : ((a * p.1 + b * q.1) - c_k.1) * w.1 +
            ((a * p.2 + b * q.2) - c_k.2) * w.2 =
          a * ((p.1 - c_k.1) * w.1 + (p.2 - c_k.2) * w.2) +
          b * ((q.1 - c_k.1) * w.1 + (q.2 - c_k.2) * w.2) := by
          rw [show b = 1 - a by linarith]
          ring
        rw [hsplit]
        calc |a * ((p.1 - c_k.1) * w.1 + (p.2 - c_k.2) * w.2) +
              b * ((q.1 - c_k.1) * w.1 + (q.2 - c_k.2) * w.2)|
            ≤ |a * ((p.1 - c_k.1) * w.1 + (p.2 - c_k.2) * w.2)| +
              |b * ((q.1 - c_k.1) * w.1 + (q.2 - c_k.2) * w.2)| := abs_add_le _ _
          _ = a * |(p.1 - c_k.1) * w.1 + (p.2 - c_k.2) * w.2| +
              b * |(q.1 - c_k.1) * w.1 + (q.2 - c_k.2) * w.2| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          _ ≤ a * ρ + b * ρ :=
              add_le_add (mul_le_mul_of_nonneg_left hpw ha) (mul_le_mul_of_nonneg_left hqw hb)
          _ = ρ := by rw [show b = 1 - a by linarith]; ring
      exact ⟨hLin d_k ρ_d hp.1 hq.1, hLin n_k ρ_n hp.2 hq.2⟩
    have hConvCk1 : Convex ℝ C_k₁ := by
      intro x hx y hy a b ha hb hab
      have hxy : ((a • x + b • y) 0, (a • x + b • y) 1) = a • (x 0, x 1) + b • (y 0, y 1) := rfl
      refine ⟨hxy ▸ hConvBk hx.1 hy.1 ha hb hab, ?_, ?_⟩
      · change v_k 2 - ε₁ ≤ a * x 2 + b * y 2
        calc v_k 2 - ε₁ = (a + b) * (v_k 2 - ε₁) := by rw [hab, one_mul]
          _ = a * (v_k 2 - ε₁) + b * (v_k 2 - ε₁) := by ring
          _ ≤ a * x 2 + b * y 2 :=
              add_le_add (mul_le_mul_of_nonneg_left hx.2.1 ha) (mul_le_mul_of_nonneg_left hy.2.1 hb)
      · change a * x 2 + b * y 2 ≤ v_k 2 + ε₁
        calc a * x 2 + b * y 2
            ≤ a * (v_k 2 + ε₁) + b * (v_k 2 + ε₁) :=
              add_le_add (mul_le_mul_of_nonneg_left hx.2.2 ha) (mul_le_mul_of_nonneg_left hy.2.2 hb)
          _ = (a + b) * (v_k 2 + ε₁) := by ring
          _ = v_k 2 + ε₁ := by rw [hab, one_mul]
    have hvk_Ck1 : v_k ∈ C_k₁ := by
      refine ⟨⟨?_, ?_⟩, by linarith, by linarith⟩
      · dsimp only [c_k]; simp [le_of_lt hρ_d]
      · dsimp only [c_k]; simp [le_of_lt hρ_n]
    have hOpenSubBk : openRotRect2D c_k d_k n_k ρ_d ρ_n ⊆ B_k :=
      fun _ hp => ⟨le_of_lt hp.1, le_of_lt hp.2⟩
    have haL_lo_Bk : aL_lo ∈ B_k := by
      refine ⟨?_, le_of_lt haL_lo_n⟩
      change |dot2D (aL_lo - c_k) d_k| ≤ ρ_d
      rw [haL_lo_d, abs_neg, abs_of_pos hρ_d]
    have haR_lo_Bk : aR_lo ∈ B_k := by
      refine ⟨?_, le_of_lt haR_lo_n⟩
      change |dot2D (aR_lo - c_k) d_k| ≤ ρ_d
      rw [haR_lo_d, abs_of_pos hρ_d]
    have haL_hi_Bk : aL_hi ∈ B_k := by
      refine ⟨?_, le_of_lt haL_hi_n⟩
      change |dot2D (aL_hi - c_k) d_k| ≤ ρ_d
      rw [haL_hi_d, abs_neg, abs_of_pos hρ_d]
    have haR_hi_Bk : aR_hi ∈ B_k := by
      refine ⟨?_, le_of_lt haR_hi_n⟩
      change |dot2D (aR_hi - c_k) d_k| ≤ ρ_d
      rw [haR_hi_d, abs_of_pos hρ_d]
    have hLiftInCk1 : ∀ (z : ℝ) (p : ℝ × ℝ), z_lo ≤ z → z ≤ z_hi → p ∈ B_k →
        liftPt2D z p ∈ C_k₁ := by
      intro z p hz1 hz2 hp
      refine ⟨?_, ?_, ?_⟩
      · rw [hLift0, hLift1]; exact hp
      · rw [hLift2]; exact hz1
      · rw [hLift2]; exact hz2
    have hChainSubBk : ∀ (L : List (ℝ × ℝ)), (∀ p ∈ L, p ∈ B_k) → polyChainSet2D L ⊆ B_k := by
      intro L hMem p hp
      simp only [polyChainSet2D, Set.mem_iUnion] at hp
      rcases hp with ⟨i, hi_seg⟩
      exact hConvBk.segment_subset (hMem _ (List.getElem_mem _)) (hMem _ (List.getElem_mem _)) hi_seg
    have hγlo_Bk : polyChainSet2D γ_lo₁ ⊆ B_k := by
      apply hChainSubBk
      intro p hp
      dsimp only [γ_lo₁, vBoxGammaLo] at hp
      simp only [List.mem_append, List.mem_singleton, List.mem_map] at hp
      rcases hp with (rfl | ⟨u, hu, rfl⟩) | rfl
      · exact haL_lo_Bk
      · exact hOpenSubBk (hDown_open_lo hz_lo_lt_vk u hu)
      · exact haR_lo_Bk
    have hγhi_Bk : polyChainSet2D γ_hi₁ ⊆ B_k := by
      apply hChainSubBk
      intro p hp
      dsimp only [γ_hi₁, vBoxGammaHi] at hp
      simp only [List.mem_append, List.mem_singleton, List.mem_map] at hp
      rcases hp with (rfl | ⟨w, hw, rfl⟩) | rfl
      · exact haL_hi_Bk
      · exact hOpenSubBk (hUp_open_hi hvk_lt_z_hi w hw)
      · exact haR_hi_Bk

    obtain ⟨t_L, ht_L_mem, ht_L_verts⟩ := htL_ex
    obtain ⟨t_R, ht_R_mem, ht_R_verts⟩ := htR_ex
    have heL_z := hext_z e_L (by simp)
    have heR_z := hext_z e_R (by simp)
    intro y hy_cone
    simp only [coneSet3D, Set.mem_iUnion] at hy_cone
    rcases hy_cone with ⟨b, hb_bdry, hy_seg⟩
    have hb_props : b ∈ C_k₁ ∧ ∃ t ∈ K, v_k ∈ surfTriVerts t ∧ b ∈ surfTriHull t := by
      rcases hb_bdry with ((hb_lo | hb_hi) | hb_wallL) | hb_wallR
      · 
        refine ⟨?_, ?_⟩
        · rcases hb_lo with ⟨p, hp, rfl⟩
          exact hLiftInCk1 z_lo p le_rfl (by linarith) (hγlo_Bk hp)
        · rcases hb_lo with ⟨p, hp, rfl⟩
          simp only [polyChainSet2D, Set.mem_iUnion] at hp
          rcases hp with ⟨i, hi_seg⟩
          have hb_seg3 : liftPt2D z_lo p ∈
              segment ℝ (liftPt2D z_lo (γ_lo₁[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _))))
                (liftPt2D z_lo (γ_lo₁[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))) := by
            rw [← hLiftSegEq]
            exact Set.mem_image_of_mem _ hi_seg
          have hi_lt : i.val < down_u.length + 1 := by
            have h := i.isLt; simp [γ_lo₁, vBoxGammaLo] at h; omega
          by_cases hi0 : i.val = 0
          · have hdown0_pos : 0 < down_u.length := by omega
            have h0 : γ_lo₁[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)) = aL_lo := by
              have htmp : γ_lo₁[0]'(by simp [γ_lo₁, vBoxGammaLo]) = aL_lo := hChainIdx0 _ _ _ _ _
              simpa only [hi0] using htmp
            have h1 : γ_lo₁[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt) =
                sliceEdgePt2D z_lo (e_L.1, v_k) := by
              have htmp : γ_lo₁[0 + 1]'(by simp [γ_lo₁, vBoxGammaLo]) =
                  sliceEdgePt2D z_lo (down_u[0]'hdown0_pos, v_k) :=
                hChainIdxMid _ _ down_u _ 0 hdown0_pos _
              rw [hdown_0 hdown0_pos] at htmp
              simpa only [hi0] using htmp
            rw [h0, h1, hLift_aL_lo, hLiftSlice z_lo (e_L.1, v_k) (by linarith [heL_z.1])] at hb_seg3
            refine ⟨t_L, ht_L_mem, by rw [ht_L_verts]; simp, ?_⟩
            unfold surfTriHull; rw [ht_L_verts]
            have hEnd2 : sliceEdgePt3D z_lo (e_L.1, v_k) ∈ convexHull ℝ ({v_k, e_L.1, e_L.2} : Set R3) :=
              (convex_convexHull ℝ _).segment_subset
                (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
                (hSliceInSeg z_lo (e_L.1, v_k) (by linarith [heL_z.1]) hz_lo_lt_vk)
            exact (convex_convexHull ℝ _).segment_subset hAL_lo_hull hEnd2 hb_seg3
          · by_cases hi_last : i.val = down_u.length
            · have hdownL_lt : down_u.length - 1 < down_u.length := by omega
              have hr_eq : (down_u.length - 1) + 1 = down_u.length := by omega
              have h0 : γ_lo₁[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)) =
                  sliceEdgePt2D z_lo (e_R.1, v_k) := by
                have htmp : γ_lo₁[(down_u.length - 1) + 1]'(by simp [γ_lo₁, vBoxGammaLo]) =
                    sliceEdgePt2D z_lo (down_u[down_u.length - 1]'hdownL_lt, v_k) :=
                  hChainIdxMid _ _ down_u _ (down_u.length - 1) hdownL_lt _
                rw [hdown_last hdownL_lt] at htmp
                simpa only [hi_last, hr_eq] using htmp
              have h1 : γ_lo₁[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt) = aR_lo := by
                have htmp : γ_lo₁[down_u.length + 1]'(by simp [γ_lo₁, vBoxGammaLo]) = aR_lo :=
                  hChainIdxLast _ _ down_u _ _
                simpa only [hi_last] using htmp
              rw [h0, h1, hLift_aR_lo, hLiftSlice z_lo (e_R.1, v_k) (by linarith [heR_z.1])] at hb_seg3
              refine ⟨t_R, ht_R_mem, by rw [ht_R_verts]; simp, ?_⟩
              unfold surfTriHull; rw [ht_R_verts]
              have hEnd1 : sliceEdgePt3D z_lo (e_R.1, v_k) ∈ convexHull ℝ ({v_k, e_R.1, e_R.2} : Set R3) :=
                (convex_convexHull ℝ _).segment_subset
                  (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
                  (hSliceInSeg z_lo (e_R.1, v_k) (by linarith [heR_z.1]) hz_lo_lt_vk)
              exact (convex_convexHull ℝ _).segment_subset hEnd1 hAR_lo_hull hb_seg3
            · let s : ℕ := i.val - 1
              have hs1_eq : s + 1 = i.val := by omega
              have hs : s + 1 < down_u.length := by omega
              have hs0 : s < down_u.length := Nat.lt_of_succ_lt hs
              obtain ⟨t_s, ht_s_mem, ht_s_verts⟩ := hdown_tri s hs
              have h0 : γ_lo₁[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)) =
                  sliceEdgePt2D z_lo (down_u[s]'hs0, v_k) := by
                have htmp : γ_lo₁[s + 1]'(by simp [γ_lo₁, vBoxGammaLo]; omega) =
                    sliceEdgePt2D z_lo (down_u[s]'hs0, v_k) :=
                  hChainIdxMid _ _ down_u _ s hs0 _
                simpa only [hs1_eq] using htmp
              have h1 : γ_lo₁[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt) =
                  sliceEdgePt2D z_lo (down_u[s + 1]'hs, v_k) := by
                have htmp : γ_lo₁[(s + 1) + 1]'(by simp [γ_lo₁, vBoxGammaLo]; omega) =
                    sliceEdgePt2D z_lo (down_u[s + 1]'hs, v_k) :=
                  hChainIdxMid _ _ down_u _ (s + 1) hs _
                simpa only [hs1_eq] using htmp
              have hu1_lt : (down_u[s]'hs0) 2 < z_lo :=
                lt_of_le_of_lt (hdown_z _ (List.getElem_mem hs0)) hz_prev_lt_lo
              have hu2_lt : (down_u[s + 1]'hs) 2 < z_lo :=
                lt_of_le_of_lt (hdown_z _ (List.getElem_mem hs)) hz_prev_lt_lo
              rw [h0, h1, hLiftSlice z_lo _ (by linarith), hLiftSlice z_lo _ (by linarith)] at hb_seg3
              refine ⟨t_s, ht_s_mem, by rw [ht_s_verts]; simp, ?_⟩
              unfold surfTriHull; rw [ht_s_verts]
              have hEnd1 := (convex_convexHull ℝ ({v_k, down_u[s]'hs0, down_u[s + 1]'hs} : Set R3)).segment_subset
                (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
                (hSliceInSeg z_lo (down_u[s]'hs0, v_k) hu1_lt hz_lo_lt_vk)
              have hEnd2 := (convex_convexHull ℝ ({v_k, down_u[s]'hs0, down_u[s + 1]'hs} : Set R3)).segment_subset
                (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
                (hSliceInSeg z_lo (down_u[s + 1]'hs, v_k) hu2_lt hz_lo_lt_vk)
              exact (convex_convexHull ℝ _).segment_subset hEnd1 hEnd2 hb_seg3
      · 
        refine ⟨?_, ?_⟩
        · rcases hb_hi with ⟨p, hp, rfl⟩
          exact hLiftInCk1 z_hi p (by linarith) le_rfl (hγhi_Bk hp)
        · rcases hb_hi with ⟨p, hp, rfl⟩
          simp only [polyChainSet2D, Set.mem_iUnion] at hp
          rcases hp with ⟨i, hi_seg⟩
          have hb_seg3 : liftPt2D z_hi p ∈
              segment ℝ (liftPt2D z_hi (γ_hi₁[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _))))
                (liftPt2D z_hi (γ_hi₁[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))) := by
            rw [← hLiftSegEq]
            exact Set.mem_image_of_mem _ hi_seg
          have hi_lt : i.val < up_w.length + 1 := by
            have h := i.isLt; simp [γ_hi₁, vBoxGammaHi] at h; omega
          by_cases hi0 : i.val = 0
          · have hup0_pos : 0 < up_w.length := by omega
            have h0 : γ_hi₁[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)) = aL_hi := by
              have htmp : γ_hi₁[0]'(by simp [γ_hi₁, vBoxGammaHi]) = aL_hi := hChainIdx0 _ _ _ _ _
              simpa only [hi0] using htmp
            have h1 : γ_hi₁[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt) =
                sliceEdgePt2D z_hi (v_k, e_L.2) := by
              have htmp : γ_hi₁[0 + 1]'(by simp [γ_hi₁, vBoxGammaHi]) =
                  sliceEdgePt2D z_hi (v_k, up_w[0]'hup0_pos) :=
                hChainIdxMid _ _ up_w _ 0 hup0_pos _
              rw [hup_0 hup0_pos] at htmp
              simpa only [hi0] using htmp
            rw [h0, h1, hLift_aL_hi, hLiftSlice z_hi (v_k, e_L.2) (by linarith [heL_z.2])] at hb_seg3
            refine ⟨t_L, ht_L_mem, by rw [ht_L_verts]; simp, ?_⟩
            unfold surfTriHull; rw [ht_L_verts]
            have hEnd2 : sliceEdgePt3D z_hi (v_k, e_L.2) ∈ convexHull ℝ ({v_k, e_L.1, e_L.2} : Set R3) :=
              (convex_convexHull ℝ _).segment_subset
                (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
                (hSliceInSeg z_hi (v_k, e_L.2) hvk_lt_z_hi (by linarith [heL_z.2]))
            exact (convex_convexHull ℝ _).segment_subset hAL_hi_hull hEnd2 hb_seg3
          · by_cases hi_last : i.val = up_w.length
            · have hupL_lt : up_w.length - 1 < up_w.length := by omega
              have hr_eq : (up_w.length - 1) + 1 = up_w.length := by omega
              have h0 : γ_hi₁[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)) =
                  sliceEdgePt2D z_hi (v_k, e_R.2) := by
                have htmp : γ_hi₁[(up_w.length - 1) + 1]'(by simp [γ_hi₁, vBoxGammaHi]) =
                    sliceEdgePt2D z_hi (v_k, up_w[up_w.length - 1]'hupL_lt) :=
                  hChainIdxMid _ _ up_w _ (up_w.length - 1) hupL_lt _
                rw [hup_last hupL_lt] at htmp
                simpa only [hi_last, hr_eq] using htmp
              have h1 : γ_hi₁[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt) = aR_hi := by
                have htmp : γ_hi₁[up_w.length + 1]'(by simp [γ_hi₁, vBoxGammaHi]) = aR_hi :=
                  hChainIdxLast _ _ up_w _ _
                simpa only [hi_last] using htmp
              rw [h0, h1, hLift_aR_hi, hLiftSlice z_hi (v_k, e_R.2) (by linarith [heR_z.2])] at hb_seg3
              refine ⟨t_R, ht_R_mem, by rw [ht_R_verts]; simp, ?_⟩
              unfold surfTriHull; rw [ht_R_verts]
              have hEnd1 : sliceEdgePt3D z_hi (v_k, e_R.2) ∈ convexHull ℝ ({v_k, e_R.1, e_R.2} : Set R3) :=
                (convex_convexHull ℝ _).segment_subset
                  (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
                  (hSliceInSeg z_hi (v_k, e_R.2) hvk_lt_z_hi (by linarith [heR_z.2]))
              exact (convex_convexHull ℝ _).segment_subset hEnd1 hAR_hi_hull hb_seg3
            · let s : ℕ := i.val - 1
              have hs1_eq : s + 1 = i.val := by omega
              have hs : s + 1 < up_w.length := by omega
              have hs0 : s < up_w.length := Nat.lt_of_succ_lt hs
              obtain ⟨t_s, ht_s_mem, ht_s_verts⟩ := hup_tri s hs
              have h0 : γ_hi₁[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)) =
                  sliceEdgePt2D z_hi (v_k, up_w[s]'hs0) := by
                have htmp : γ_hi₁[s + 1]'(by simp [γ_hi₁, vBoxGammaHi]; omega) =
                    sliceEdgePt2D z_hi (v_k, up_w[s]'hs0) :=
                  hChainIdxMid _ _ up_w _ s hs0 _
                simpa only [hs1_eq] using htmp
              have h1 : γ_hi₁[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt) =
                  sliceEdgePt2D z_hi (v_k, up_w[s + 1]'hs) := by
                have htmp : γ_hi₁[(s + 1) + 1]'(by simp [γ_hi₁, vBoxGammaHi]; omega) =
                    sliceEdgePt2D z_hi (v_k, up_w[s + 1]'hs) :=
                  hChainIdxMid _ _ up_w _ (s + 1) hs _
                simpa only [hs1_eq] using htmp
              have hw1_gt : z_hi < (up_w[s]'hs0) 2 :=
                lt_of_lt_of_le hz_hi_lt_next (hup_z _ (List.getElem_mem hs0))
              have hw2_gt : z_hi < (up_w[s + 1]'hs) 2 :=
                lt_of_lt_of_le hz_hi_lt_next (hup_z _ (List.getElem_mem hs))
              rw [h0, h1, hLiftSlice z_hi _ (by linarith), hLiftSlice z_hi _ (by linarith)] at hb_seg3
              refine ⟨t_s, ht_s_mem, by rw [ht_s_verts]; simp, ?_⟩
              unfold surfTriHull; rw [ht_s_verts]
              have hEnd1 := (convex_convexHull ℝ ({v_k, up_w[s]'hs0, up_w[s + 1]'hs} : Set R3)).segment_subset
                (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
                (hSliceInSeg z_hi (v_k, up_w[s]'hs0) hvk_lt_z_hi hw1_gt)
              have hEnd2 := (convex_convexHull ℝ ({v_k, up_w[s]'hs0, up_w[s + 1]'hs} : Set R3)).segment_subset
                (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
                (hSliceInSeg z_hi (v_k, up_w[s + 1]'hs) hvk_lt_z_hi hw2_gt)
              exact (convex_convexHull ℝ _).segment_subset hEnd1 hEnd2 hb_seg3
      · 
        refine ⟨hConvCk1.segment_subset (hLiftInCk1 z_lo aL_lo le_rfl (by linarith) haL_lo_Bk)
                  (hLiftInCk1 z_hi aL_hi (by linarith) le_rfl haL_hi_Bk) hb_wallL,
                t_L, ht_L_mem, by rw [ht_L_verts]; simp, ?_⟩
        unfold surfTriHull; rw [ht_L_verts]
        rw [hLift_aL_lo, hLift_aL_hi] at hb_wallL
        exact (convex_convexHull ℝ _).segment_subset hAL_lo_hull hAL_hi_hull hb_wallL
      · 
        refine ⟨hConvCk1.segment_subset (hLiftInCk1 z_lo aR_lo le_rfl (by linarith) haR_lo_Bk)
                  (hLiftInCk1 z_hi aR_hi (by linarith) le_rfl haR_hi_Bk) hb_wallR,
                t_R, ht_R_mem, by rw [ht_R_verts]; simp, ?_⟩
        unfold surfTriHull; rw [ht_R_verts]
        rw [hLift_aR_lo, hLift_aR_hi] at hb_wallR
        exact (convex_convexHull ℝ _).segment_subset hAR_lo_hull hAR_hi_hull hb_wallR
    rcases hb_props with ⟨hb_Ck1, t, ht_mem, hvk_t, hb_t⟩
    refine ⟨?_, hConvCk1.segment_subset hvk_Ck1 hb_Ck1 hy_seg⟩
    have hvk_hull : v_k ∈ surfTriHull t := subset_convexHull ℝ (surfTriVerts t) hvk_t
    have hy_hull : y ∈ surfTriHull t := (convex_convexHull ℝ _).segment_subset hvk_hull hb_t hy_seg
    exact Set.mem_biUnion ht_mem hy_hull


theorem intermediate_vertex_rotated_box_cone_structure (K : List (R3 × R3 × R3))
    (hConf : IsConformingTriList K)
    (R₀ : ℝ) (hR₀ : 2 < R₀)
    (hBound : ∀ y ∈ surfCarrier K, |y 0| < R₀ / 2 ∧ |y 1| < R₀ / 2)
    (hSlabBuilder : ∀ (z_lo z_hi a b : ℝ) (C : List (R3 × R3)),
      StradEdgeCycleAt K z_lo z_hi C →
      z_lo < a → a < b → b < z_hi →
      ValidSlabPolygonFlow (surfCarrier K) R₀ a b
        (C.map (sliceEdgePt2D a)) (C.map (sliceEdgePt2D b)))
    (hRotEdge : ∀ (L : List (ℝ × ℝ)) (u : ℕ), polyEdgeSet2D (rotList2D L u) = polyEdgeSet2D L)
    (z_prev z_next : ℝ) (v_k : R3) (C_lo C_hi : List (R3 × R3))
    (hv_k : v_k ∈ surfVertFinset K)
    (hUniqueZ : ∀ v ∈ surfVertFinset K, v 2 = v_k 2 → v = v_k)
    (hz_prev : z_prev < v_k 2)
    (hz_next : v_k 2 < z_next)
    (hClo : StradEdgeCycleAt K z_prev (v_k 2) C_lo)
    (hChi : StradEdgeCycleAt K (v_k 2) z_next C_hi)
    (hSplit : VertexLinkSplitAt v_k C_lo C_hi) :
    ∃ ε_k : ℝ, 0 < ε_k ∧
      ∀ ε ∈ Set.Ioo (0 : ℝ) ε_k,
        ∃ Q_lo Q_hi : List (ℝ × ℝ),
          polyEdgeSet2D Q_lo = polyEdgeSet2D (C_lo.map (sliceEdgePt2D (v_k 2 - ε))) ∧
          polyEdgeSet2D Q_hi = polyEdgeSet2D (C_hi.map (sliceEdgePt2D (v_k 2 + ε))) ∧
          ValidVertexBoxCone (surfCarrier K) R₀ v_k ε Q_lo Q_hi :=
by
  obtain ⟨u_lo, u_hi, e_L, e_R, down_u, up_w, ext_rest,
      hu_lo, hu_hi, he_ne, heL1, heL2, heR1, heR2,
      hdown_len, hdown_z, hup_len, hup_z, hext_z, hrot_lo, hrot_hi⟩ := hSplit
  obtain ⟨d_k, ρ_d, ρ_n, ε_k, hSpec⟩ :=
    vertex_star_and_rotated_box_setup K hConf R₀ hR₀ hBound
      z_prev z_next v_k C_lo C_hi u_lo u_hi e_L e_R down_u up_w ext_rest
      hv_k hUniqueZ hz_prev hz_next hClo hChi
      hu_lo hu_hi he_ne heL1 heL2 heR1 heR2
      hdown_len hdown_z hup_len hup_z hext_z hrot_lo hrot_hi
  obtain ⟨hRotSimp, hHeadSubdiv, hPrefixChain⟩ :=
    simple_poly_rot_head_subdiv_and_prefix_chain
  obtain ⟨hLoProps, hHiProps, hSubFlows⟩ :=
    subdivided_slice_polygons_and_outer_slab_flows K R₀ z_prev z_next v_k
      C_lo C_hi u_lo u_hi e_L e_R down_u up_w ext_rest d_k ρ_d ρ_n ε_k
      hSpec hSlabBuilder hRotEdge hRotSimp hHeadSubdiv
  have hSpecCopy := hSpec
  rcases hSpecCopy with
    ⟨_, hε_k, _, _, _, _, hd_unit, hρ_d, hρ_n, hBk_bnd,
     _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hBoxZ⟩
  have hGet0Eq : ∀ {L₁ L₂ : List (ℝ × ℝ)} (hEq : L₁ = L₂)
      (h₁ : 0 < L₁.length) (h₂ : 0 < L₂.length),
      L₁[0]'h₁ = L₂[0]'h₂ := by
    intro L₁ L₂ hEq h₁ h₂
    subst hEq
    rfl
  have hLastEq : ∀ {L₁ L₂ : List (ℝ × ℝ)} (hEq : L₁ = L₂)
      (h₁ : L₁.length - 1 < L₁.length) (h₂ : L₂.length - 1 < L₂.length),
      L₁[L₁.length - 1]'h₁ = L₂[L₂.length - 1]'h₂ := by
    intro L₁ L₂ hEq h₁ h₂
    subst hEq
    rfl
  have hLastSnoc : ∀ (xs : List (ℝ × ℝ)) (y : ℝ × ℝ)
      (hL : (xs ++ [y]).length - 1 < (xs ++ [y]).length),
      (xs ++ [y])[(xs ++ [y]).length - 1]'hL = y := by
    intro xs y hL
    have hle : xs.length ≤ (xs ++ [y]).length - 1 := by simp
    rw [List.getElem_append_right hle]
    simp
  refine ⟨ε_k, hε_k, fun ε hε => ?_⟩
  let Q_lo := vBoxQlo v_k d_k ρ_d e_L e_R down_u ext_rest (v_k 2 - ε)
  let Q_hi := vBoxQhi v_k d_k ρ_d e_L e_R up_w ext_rest (v_k 2 + ε)
  let β_lo := vBoxBeta v_k d_k ρ_d e_L e_R ext_rest (v_k 2 - ε)
  let β_hi := vBoxBeta v_k d_k ρ_d e_L e_R ext_rest (v_k 2 + ε)
  have hz_lo_mem : v_k 2 - ε ∈ Set.Ico (v_k 2 - ε_k) (v_k 2) :=
    ⟨by linarith [hε.2], by linarith [hε.1]⟩
  have hz_hi_mem : v_k 2 + ε ∈ Set.Ioc (v_k 2) (v_k 2 + ε_k) :=
    ⟨by linarith [hε.1], by linarith [hε.2]⟩
  obtain ⟨hSimp_Qlo, hEdge_Qlo, _⟩ := hLoProps (v_k 2 - ε) hz_lo_mem
  obtain ⟨hSimp_Qhi, hEdge_Qhi, _⟩ := hHiProps (v_k 2 + ε) hz_hi_mem
  obtain ⟨hβ_len3, hβ_lenEq, hβ_lerp, hβ_par, hβ_slice⟩ :=
    exterior_box_chain_flow_and_punctured_slices K hConf R₀ z_prev z_next v_k
      C_lo C_hi u_lo u_hi e_L e_R down_u up_w ext_rest d_k ρ_d ρ_n ε_k
      hBound hSpec ε hε
  have hSliceAt : ∀ ε₁ ∈ Set.Ioo (0 : ℝ) ε_k,
      ValidVertexBoxSliceAt (surfCarrier K) v_k d_k ρ_d ρ_n β_lo β_hi ε ε₁
        (vBoxGammaLo v_k d_k ρ_d e_L e_R down_u (v_k 2 - ε₁))
        (vBoxGammaHi v_k d_k ρ_d e_L e_R up_w (v_k 2 + ε₁))
        (vBoxQlo v_k d_k ρ_d e_L e_R down_u ext_rest (v_k 2 - ε₁))
        (vBoxQhi v_k d_k ρ_d e_L e_R up_w ext_rest (v_k 2 + ε₁)) := by
    intro ε₁ hε₁
    let z_lo₁ := v_k 2 - ε₁
    let z_hi₁ := v_k 2 + ε₁
    let γ_lo₁ := vBoxGammaLo v_k d_k ρ_d e_L e_R down_u z_lo₁
    let γ_hi₁ := vBoxGammaHi v_k d_k ρ_d e_L e_R up_w z_hi₁
    let Q_lo₁ := vBoxQlo v_k d_k ρ_d e_L e_R down_u ext_rest z_lo₁
    let Q_hi₁ := vBoxQhi v_k d_k ρ_d e_L e_R up_w ext_rest z_hi₁
    let B_lo₁ := vBoxBeta v_k d_k ρ_d e_L e_R ext_rest z_lo₁
    let B_hi₁ := vBoxBeta v_k d_k ρ_d e_L e_R ext_rest z_hi₁
    have hz_lo₁_Ico : z_lo₁ ∈ Set.Ico (v_k 2 - ε_k) (v_k 2) :=
      ⟨by dsimp only [z_lo₁]; linarith [hε₁.2], by dsimp only [z_lo₁]; linarith [hε₁.1]⟩
    have hz_hi₁_Ioc : z_hi₁ ∈ Set.Ioc (v_k 2) (v_k 2 + ε_k) :=
      ⟨by dsimp only [z_hi₁]; linarith [hε₁.1], by dsimp only [z_hi₁]; linarith [hε₁.2]⟩
    have hz_lo₁_Icc : z_lo₁ ∈ Set.Icc (v_k 2 - ε_k) (v_k 2 + ε_k) :=
      ⟨by dsimp only [z_lo₁]; linarith [hε₁.2], by dsimp only [z_lo₁]; linarith [hε₁.1, hε_k]⟩
    have hz_hi₁_Icc : z_hi₁ ∈ Set.Icc (v_k 2 - ε_k) (v_k 2 + ε_k) :=
      ⟨by dsimp only [z_hi₁]; linarith [hε₁.1, hε_k], by dsimp only [z_hi₁]; linarith [hε₁.2]⟩
    obtain ⟨hSimp_Qlo₁, _, hChain_lo₁⟩ := hLoProps z_lo₁ hz_lo₁_Ico
    obtain ⟨hSimp_Qhi₁, _, hChain_hi₁⟩ := hHiProps z_hi₁ hz_hi₁_Ioc
    rcases hBoxZ z_lo₁ hz_lo₁_Icc with
      ⟨_, _, _, _, _, _, _, _, haL_lo_d, haL_lo_n, haR_lo_d, haR_lo_n, _, _, _, _⟩
    rcases hBoxZ z_hi₁ hz_hi₁_Icc with
      ⟨_, _, _, _, _, _, _, _, haL_hi_d, haL_hi_n, haR_hi_d, haR_hi_n, _, _, _, _⟩
    have hγ_lo₁_len : 2 ≤ γ_lo₁.length := by simp [γ_lo₁, vBoxGammaLo]
    have hγ_hi₁_len : 2 ≤ γ_hi₁.length := by simp [γ_hi₁, vBoxGammaHi]
    have hε_ne : ε ≠ 0 := ne_of_gt hε.1
    let θ_lo : ℝ := (ε - ε₁) / (2 * ε)
    let θ_hi : ℝ := (ε + ε₁) / (2 * ε)
    have hθ_lo_z : (1 - θ_lo) * (v_k 2 - ε) + θ_lo * (v_k 2 + ε) = z_lo₁ := by
      dsimp only [θ_lo, z_lo₁]
      field_simp [hε_ne]
      ring
    have hθ_hi_z : (1 - θ_hi) * (v_k 2 - ε) + θ_hi * (v_k 2 + ε) = z_hi₁ := by
      dsimp only [θ_hi, z_hi₁]
      field_simp [hε_ne]
      ring
    have hβ_lo₁_eq : lerpChain2D β_lo β_hi θ_lo = B_lo₁ := by
      rw [hβ_lerp θ_lo, hθ_lo_z]
    have hβ_hi₁_eq : lerpChain2D β_lo β_hi θ_hi = B_hi₁ := by
      rw [hβ_lerp θ_hi, hθ_hi_z]
    have hBlo0 : 0 < B_lo₁.length := by simp [B_lo₁, vBoxBeta]
    have hBloL : B_lo₁.length - 1 < B_lo₁.length := by simp [B_lo₁, vBoxBeta]
    have hBhi0 : 0 < B_hi₁.length := by simp [B_hi₁, vBoxBeta]
    have hBhiL : B_hi₁.length - 1 < B_hi₁.length := by simp [B_hi₁, vBoxBeta]
    have hBlo3 : 3 ≤ (lerpChain2D β_lo β_hi θ_lo).length := by
      rw [hβ_lo₁_eq]
      simp [B_lo₁, vBoxBeta]
    have hBhi3 : 3 ≤ (lerpChain2D β_lo β_hi θ_hi).length := by
      rw [hβ_hi₁_eq]
      simp [B_hi₁, vBoxBeta]
    have hCone₁ := vertex_box_3d_cone_set_equality K R₀ z_prev z_next v_k
      C_lo C_hi u_lo u_hi e_L e_R down_u up_w ext_rest d_k ρ_d ρ_n ε_k
      hSpec ε₁ hε₁
    refine ⟨hSimp_Qlo₁, hSimp_Qhi₁, hγ_lo₁_len, hγ_hi₁_len, ?_⟩
    intro hlo0 hloL hhi0 hhiL hblo0 hbloL hbhi0 hbhiL
    have haL_lo_eq : γ_lo₁[0]'hlo0 = vBoxPtL2D v_k d_k ρ_d e_L z_lo₁ := rfl
    have haR_lo_eq : γ_lo₁[γ_lo₁.length - 1]'hloL = vBoxPtR2D v_k d_k ρ_d e_R z_lo₁ := by
      dsimp only [γ_lo₁, vBoxGammaLo] at hloL ⊢
      exact hLastSnoc _ _ hloL
    have haL_hi_eq : γ_hi₁[0]'hhi0 = vBoxPtL2D v_k d_k ρ_d e_L z_hi₁ := rfl
    have haR_hi_eq : γ_hi₁[γ_hi₁.length - 1]'hhiL = vBoxPtR2D v_k d_k ρ_d e_R z_hi₁ := by
      dsimp only [γ_hi₁, vBoxGammaHi] at hhiL ⊢
      exact hLastSnoc _ _ hhiL
    have hblo0_eq : (lerpChain2D β_lo β_hi θ_lo)[0]'hblo0 = γ_lo₁[γ_lo₁.length - 1]'hloL := by
      rw [hGet0Eq hβ_lo₁_eq hblo0 hBlo0, haR_lo_eq]
      rfl
    have hbloL_eq :
        (lerpChain2D β_lo β_hi θ_lo)[(lerpChain2D β_lo β_hi θ_lo).length - 1]'hbloL =
          γ_lo₁[0]'hlo0 := by
      rw [hLastEq hβ_lo₁_eq hbloL hBloL, haL_lo_eq]
      dsimp only [B_lo₁, vBoxBeta] at hBloL ⊢
      exact hLastSnoc _ _ hBloL
    have hbhi0_eq : (lerpChain2D β_lo β_hi θ_hi)[0]'hbhi0 = γ_hi₁[γ_hi₁.length - 1]'hhiL := by
      rw [hGet0Eq hβ_hi₁_eq hbhi0 hBhi0, haR_hi_eq]
      rfl
    have hbhiL_eq :
        (lerpChain2D β_lo β_hi θ_hi)[(lerpChain2D β_lo β_hi θ_hi).length - 1]'hbhiL =
          γ_hi₁[0]'hhi0 := by
      rw [hLastEq hβ_hi₁_eq hbhiL hBhiL, haL_hi_eq]
      dsimp only [B_hi₁, vBoxBeta] at hBhiL ⊢
      exact hLastSnoc _ _ hBhiL
    have hQlo₁_eq : Q_lo₁ = γ_lo₁.dropLast ++ (lerpChain2D β_lo β_hi θ_lo).dropLast := by
      rw [hβ_lo₁_eq]
      rfl
    have hQhi₁_eq : Q_hi₁ = γ_hi₁.dropLast ++ (lerpChain2D β_lo β_hi θ_hi).dropLast := by
      rw [hβ_hi₁_eq]
      rfl
    refine ⟨hblo0_eq, hbloL_eq, hbhi0_eq, hbhiL_eq, hQlo₁_eq, hQhi₁_eq,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [haL_lo_eq]
      exact ⟨haL_lo_d, haL_lo_n⟩
    · rw [haL_hi_eq]
      exact ⟨haL_hi_d, haL_hi_n⟩
    · rw [haR_lo_eq]
      exact ⟨haR_lo_d, haR_lo_n⟩
    · rw [haR_hi_eq]
      exact ⟨haR_hi_d, haR_hi_n⟩
    · rw [haL_lo_eq, haR_lo_eq]
      exact hChain_lo₁
    · rw [haL_hi_eq, haR_hi_eq]
      exact hChain_hi₁
    · exact hPrefixChain γ_lo₁ (lerpChain2D β_lo β_hi θ_lo) Q_lo₁
        hγ_lo₁_len hBlo3 (fun hγL hβ0 => hGet0Eq hβ_lo₁_eq hβ0 hBlo0 ▸ (haR_lo_eq ▸ rfl))
        hQlo₁_eq hSimp_Qlo₁
    · exact hPrefixChain γ_hi₁ (lerpChain2D β_lo β_hi θ_hi) Q_hi₁
        hγ_hi₁_len hBhi3 (fun hγL hβ0 => hGet0Eq hβ_hi₁_eq hβ0 hBhi0 ▸ (haR_hi_eq ▸ rfl))
        hQhi₁_eq hSimp_Qhi₁
    · rw [haL_lo_eq, haR_lo_eq, haL_hi_eq, haR_hi_eq]
      exact hCone₁
  refine ⟨Q_lo, Q_hi, hEdge_Qlo, hEdge_Qhi, hR₀, hε.1, hSimp_Qlo, hSimp_Qhi,
    d_k, ρ_d, ρ_n, β_lo, β_hi, hd_unit, hρ_d, hρ_n, hBk_bnd,
    hβ_len3, hβ_lenEq, hβ_par, ?_, ?_, hβ_slice⟩
  · exact ⟨vBoxGammaLo v_k d_k ρ_d e_L e_R down_u (v_k 2 - ε),
           vBoxGammaHi v_k d_k ρ_d e_L e_R up_w (v_k 2 + ε),
           hSliceAt ε hε⟩
  · intro ε₁ hε₁
    have hε₁_k : ε₁ ∈ Set.Ioo (0 : ℝ) ε_k := ⟨hε₁.1, lt_trans hε₁.2 hε.2⟩
    obtain ⟨hFlowLo, hFlowHi⟩ := hSubFlows ε hε ε₁ hε₁
    exact ⟨vBoxGammaLo v_k d_k ρ_d e_L e_R down_u (v_k 2 - ε₁),
           vBoxGammaHi v_k d_k ρ_d e_L e_R up_w (v_k 2 + ε₁),
           vBoxQlo v_k d_k ρ_d e_L e_R down_u ext_rest (v_k 2 - ε₁),
           vBoxQhi v_k d_k ρ_d e_L e_R up_w ext_rest (v_k 2 + ε₁),
           hFlowLo, hFlowHi, hSliceAt ε₁ hε₁_k⟩


theorem zero_saddle_sphere_euler_and_slice_structure (K : List (R3 × R3 × R3))
    (hSphere : IsPoly2Sphere K)
    (hGen : IsGenericHeightDir K (BraidClosure.mkR3 0 0 1))
    (hZero : sphereSaddleMult K (BraidClosure.mkR3 0 0 1) = 0) :
    ∃ (R₀ : ℝ) (verts : List R3) (ε : ℝ)
      (P_slab_lo P_slab_hi Q_bot Q_top : ℕ → List (ℝ × ℝ)),
      2 < R₀ ∧ 0 < ε ∧ 4 ≤ verts.length ∧
      (∀ y ∈ surfCarrier K, |y 0| < R₀ / 2 ∧ |y 1| < R₀ / 2) ∧
      (∀ k : ℕ, ∀ hk : k + 1 < verts.length,
        (verts[k]'(Nat.lt_of_succ_lt hk)) 2 + 4 * ε < (verts[k + 1]'hk) 2) ∧
      (∀ h0 : 0 < verts.length, ∀ hN : verts.length - 1 < verts.length,
        let v₀ := verts[0]'h0
        let v_N := verts[verts.length - 1]'hN
        |v₀ 0| < R₀ / 2 ∧ |v₀ 1| < R₀ / 2 ∧
        |v_N 0| < R₀ / 2 ∧ |v_N 1| < R₀ / 2 ∧
        IsSimplePoly2D (P_slab_lo 0) ∧
        (∀ p ∈ P_slab_lo 0, |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2) ∧
        {y ∈ surfCarrier K | y 2 ≤ v₀ 2 + ε} =
          coneSet3D v₀ (liftPt2D (v₀ 2 + ε) '' polyEdgeSet2D (P_slab_lo 0)) ∧
        {y ∈ surfCarrier K | v_N 2 - ε ≤ y 2} =
          coneSet3D v_N
            (liftPt2D (v_N 2 - ε) '' polyEdgeSet2D (P_slab_hi (verts.length - 2))) ∧
        surfCarrier K ∩ {y : R3 | y 2 = v_N 2 - ε} =
          liftPt2D (v_N 2 - ε) '' polyEdgeSet2D (P_slab_hi (verts.length - 2))) ∧
      (∀ k : ℕ, ∀ hk1 : k + 1 < verts.length,
        ValidSlabPolygonFlow (surfCarrier K) R₀
          ((verts[k]'(Nat.lt_of_succ_lt hk1)) 2 + ε)
          ((verts[k + 1]'hk1) 2 - ε)
          (P_slab_lo k) (P_slab_hi k)) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ hk1 : k + 1 < verts.length,
        polyEdgeSet2D (Q_bot k) = polyEdgeSet2D (P_slab_hi (k - 1)) ∧
        polyEdgeSet2D (Q_top k) = polyEdgeSet2D (P_slab_lo k) ∧
        ValidVertexBoxCone (surfCarrier K) R₀
          (verts[k]'(Nat.lt_of_succ_lt hk1)) ε (Q_bot k) (Q_top k)) :=
by
  classical
  
  let L_all : List R3 := K.flatMap surfTriVertList
  let S_norm : ℝ := (L_all.map (fun v : R3 => ‖v‖)).sum
  let R₀ : ℝ := 4 + 2 * S_norm
  have hListNonneg : ∀ x ∈ L_all.map (fun v : R3 => ‖v‖), (0 : ℝ) ≤ x := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨v, _, rfl⟩
    exact norm_nonneg v
  have hS_nonneg : 0 ≤ S_norm := List.sum_nonneg hListNonneg
  have hR₀ : 2 < R₀ := by dsimp only [R₀]; linarith
  have hCoordConv : ∀ (i : Fin 3) (x y : R3) (a b : ℝ),
      0 ≤ a → 0 ≤ b → a + b = 1 → |x i| < R₀ / 2 → |y i| < R₀ / 2 →
      |(a • x + b • y) i| < R₀ / 2 := by
    intro i x y a b ha hb hab hx hy
    have hcoord : (a • x + b • y) i = a * x i + b * y i := rfl
    rw [hcoord]
    have htri : |a * x i + b * y i| ≤ a * |x i| + b * |y i| := by
      calc |a * x i + b * y i|
          ≤ |a * x i| + |b * y i| := abs_add_le _ _
        _ = a * |x i| + b * |y i| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    rcases lt_or_eq_of_le ha with ha_pos | ha_zero
    · have h1 : a * |x i| < a * (R₀ / 2) := mul_lt_mul_of_pos_left hx ha_pos
      have h2 : b * |y i| ≤ b * (R₀ / 2) := mul_le_mul_of_nonneg_left (le_of_lt hy) hb
      nlinarith
    · have hb_pos : 0 < b := by linarith
      have h1 : a * |x i| ≤ a * (R₀ / 2) := mul_le_mul_of_nonneg_left (le_of_lt hx) ha
      have h2 : b * |y i| < b * (R₀ / 2) := mul_lt_mul_of_pos_left hy hb_pos
      nlinarith
  let B_xy : Set R3 := {z : R3 | |z 0| < R₀ / 2 ∧ |z 1| < R₀ / 2}
  have hConvBxy : Convex ℝ B_xy := by
    intro x hx y hy a b ha hb hab
    exact ⟨hCoordConv 0 x y a b ha hb hab hx.1 hy.1,
           hCoordConv 1 x y a b ha hb hab hx.2 hy.2⟩
  have hBound : ∀ y ∈ surfCarrier K, |y 0| < R₀ / 2 ∧ |y 1| < R₀ / 2 := by
    intro y hy
    simp only [surfCarrier, Set.mem_iUnion] at hy
    rcases hy with ⟨t, ht, hyt⟩
    have hVertsSub : surfTriVerts t ⊆ B_xy := by
      intro v hv
      have hv_list : v ∈ surfTriVertList t := by
        simpa [surfTriVerts, surfTriVertList] using hv
      have hv_all : v ∈ L_all := List.mem_flatMap.mpr ⟨t, ht, hv_list⟩
      have hv_norm_le : ‖v‖ ≤ S_norm :=
        List.single_le_sum hListNonneg ‖v‖ (List.mem_map.mpr ⟨v, hv_all, rfl⟩)
      have hv_norm_lt : ‖v‖ < R₀ / 2 := by dsimp only [R₀]; linarith
      have hc0 : |v 0| ≤ ‖v‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
      have hc1 : |v 1| ≤ ‖v‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v 1
      exact ⟨lt_of_le_of_lt hc0 hv_norm_lt, lt_of_le_of_lt hc1 hv_norm_lt⟩
    exact convexHull_min hVertsSub hConvBxy hyt

  have hMemFinset : ∀ v : R3, v ∈ surfVertFinset K ↔ v ∈ K.flatMap surfTriVertList := by
    intro v
    dsimp only [surfVertFinset]
    exact @List.mem_toFinset R3 (Classical.decEq R3) (K.flatMap surfTriVertList) v

  have hVertInCarrier : ∀ v ∈ surfVertFinset K, v ∈ surfCarrier K := by
    intro v hv
    rcases List.mem_flatMap.mp ((hMemFinset v).mp hv) with ⟨t, ht, hv_list⟩
    have hv_set : v ∈ surfTriVerts t := by
      simpa [surfTriVerts, surfTriVertList] using hv_list
    exact Set.mem_biUnion ht (subset_convexHull ℝ (surfTriVerts t) hv_set)

  
  have hConf : IsConformingTriList K := hSphere.1
  have hMan : PolySphereManifoldSpec K := poly_sphere_connected_and_vertex_links K hSphere
  obtain ⟨verts, C, hLen4, hNodup, hMemVerts, hStepLt, hCycles, hBotC, hTopC, hSplits⟩ :=
    zero_saddle_reeb_sweep_and_slab_cycles K hConf hMan hGen hZero
  obtain ⟨hSlabBuilder, hRotEdge, hBotConeBuilder, hTopConeBuilder⟩ :=
    straddling_cycle_slab_flow_and_end_cones K hConf R₀ hR₀ hBound

  have hInnerE2 : ∀ d : R3, inner ℝ (BraidClosure.mkR3 0 0 1) d = d 2 := by
    intro d
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [BraidClosure.mkR3]
  have hUniqueZ : ∀ u ∈ surfVertFinset K, ∀ w ∈ surfVertFinset K, u 2 = w 2 → u = w := by
    intro u hu w hw heq
    apply hGen.2 u ((hMemFinset u).mp hu) w ((hMemFinset w).mp hw)
    rw [hInnerE2, hInnerE2]
    exact heq

  have hVertsEq : ∀ (i j : ℕ) (hi : i < verts.length) (hj : j < verts.length),
      i = j → verts[i]'hi = verts[j]'hj := by
    intro i j hi hj hij
    subst hij
    rfl

  have hStepGap : ∀ (i d : ℕ) (h : i + d + 1 < verts.length),
      (verts[i]'(by omega)) 2 < (verts[i + d + 1]'h) 2 := by
    intro i d
    induction d with
    | zero =>
      intro h
      simpa only [Nat.add_zero] using hStepLt i h
    | succ d ih =>
      intro h
      have h1 : (verts[i]'(by omega)) 2 < (verts[i + d + 1]'(by omega)) 2 := ih (by omega)
      have h2 : (verts[i + d + 1]'(by omega)) 2 < (verts[(i + d + 1) + 1]'(by omega)) 2 :=
        hStepLt (i + d + 1) (by omega)
      have heq : verts[(i + d + 1) + 1]'(by omega) = verts[i + (d + 1) + 1]'h :=
        hVertsEq _ _ _ _ (by omega)
      rw [heq] at h2
      exact lt_trans h1 h2

  have hLtVerts : ∀ (a b : ℕ) (hab : a < b) (hb : b < verts.length),
      (verts[a]'(Nat.lt_trans hab hb)) 2 < (verts[b]'hb) 2 := by
    intro a b hab hb
    have h := hStepGap a (b - a - 1) (by omega)
    have heq : verts[a + (b - a - 1) + 1]'(by omega) = verts[b]'hb :=
      hVertsEq _ _ _ _ (by omega)
    rw [heq] at h
    exact h

  have hLeVerts : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b < verts.length),
      (verts[a]'(Nat.lt_of_le_of_lt hab hb)) 2 ≤ (verts[b]'hb) 2 := by
    intro a b hab hb
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (hLtVerts a b hlt hb)

  have hListMemIdx : ∀ (L : List R3) (v : R3), v ∈ L →
      ∃ (j : ℕ) (hj : j < L.length), L[j]'hj = v := by
    intro L
    induction L with
    | nil =>
      intro v hv
      cases hv
    | cons x xs ih =>
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hmem
      · exact ⟨0, Nat.zero_lt_succ _, rfl⟩
      · obtain ⟨j, hj, rfl⟩ := ih v hmem
        exact ⟨j + 1, Nat.succ_lt_succ hj, rfl⟩

  have hInterExists : ∀ k : ℕ, 1 ≤ k → ∀ hk1 : k + 1 < verts.length,
      ∃ ε_k : ℝ, 0 < ε_k ∧
        ∀ ε' ∈ Set.Ioo (0 : ℝ) ε_k,
          ∃ Q_lo Q_hi : List (ℝ × ℝ),
            polyEdgeSet2D Q_lo =
              polyEdgeSet2D ((C (k - 1)).map
                (sliceEdgePt2D ((verts[k]'(Nat.lt_of_succ_lt hk1)) 2 - ε'))) ∧
            polyEdgeSet2D Q_hi =
              polyEdgeSet2D ((C k).map
                (sliceEdgePt2D ((verts[k]'(Nat.lt_of_succ_lt hk1)) 2 + ε'))) ∧
            ValidVertexBoxCone (surfCarrier K) R₀
              (verts[k]'(Nat.lt_of_succ_lt hk1)) ε' Q_lo Q_hi := by
    intro k hk_ge1 hk1
    have hk : k < verts.length := Nat.lt_of_succ_lt hk1
    have hkm1 : k - 1 < verts.length := by omega
    have hkm1_succ : (k - 1) + 1 < verts.length := by omega
    have hv_eq : verts[(k - 1) + 1]'hkm1_succ = verts[k]'hk :=
      hVertsEq ((k - 1) + 1) k hkm1_succ hk (by omega)
    have hvk_mem : verts[k]'hk ∈ surfVertFinset K :=
      (hMemVerts (verts[k]'hk)).mp (List.getElem_mem hk)
    have hvk_uniq : ∀ v ∈ surfVertFinset K, v 2 = (verts[k]'hk) 2 → v = verts[k]'hk :=
      fun v hv heq => hUniqueZ v hv (verts[k]'hk) hvk_mem heq
    have hz_prev_lt : (verts[k - 1]'hkm1) 2 < (verts[k]'hk) 2 := by
      have h := hStepLt (k - 1) hkm1_succ
      rw [hv_eq] at h
      exact h
    have hz_next_gt : (verts[k]'hk) 2 < (verts[k + 1]'hk1) 2 := hStepLt k hk1
    have hClo : StradEdgeCycleAt K ((verts[k - 1]'hkm1) 2) ((verts[k]'hk) 2) (C (k - 1)) := by
      have h := hCycles (k - 1) hkm1_succ
      rw [hv_eq] at h
      exact h
    have hChi : StradEdgeCycleAt K ((verts[k]'hk) 2) ((verts[k + 1]'hk1) 2) (C k) :=
      hCycles k hk1
    have hSplit : VertexLinkSplitAt (verts[k]'hk) (C (k - 1)) (C k) :=
      hSplits k hk_ge1 hk1
    exact intermediate_vertex_rotated_box_cone_structure K hConf R₀ hR₀ hBound
      hSlabBuilder hRotEdge
      ((verts[k - 1]'hkm1) 2) ((verts[k + 1]'hk1) 2) (verts[k]'hk) (C (k - 1)) (C k)
      hvk_mem hvk_uniq hz_prev_lt hz_next_gt hClo hChi hSplit

  let ε_loc : ℕ → ℝ := fun k =>
    if h : 1 ≤ k ∧ k + 1 < verts.length then
      Classical.choose (hInterExists k h.1 h.2)
    else 1
  have hε_loc_pos : ∀ k : ℕ, 0 < ε_loc k := by
    intro k
    dsimp only [ε_loc]
    split_ifs with h
    · exact (Classical.choose_spec (hInterExists k h.1 h.2)).1
    · norm_num

  let gapBound : ℕ → ℝ := fun k =>
    if hk : k + 1 < verts.length then
      ((verts[k + 1]'hk) 2 - (verts[k]'(Nat.lt_of_succ_lt hk)) 2) / 8
    else 1
  have hGapPos : ∀ k : ℕ, 0 < gapBound k := by
    intro k
    dsimp only [gapBound]
    split_ifs with hk
    · have hlt := hStepLt k hk
      linarith
    · norm_num

  have hFoldMinPos : ∀ (L : List ℝ) (init : ℝ), 0 < init → (∀ x ∈ L, 0 < x) →
      0 < L.foldr min init := by
    intro L init hinit
    induction L with
    | nil =>
      intro _
      exact hinit
    | cons a as ih =>
      intro hall
      simp only [List.foldr_cons]
      exact lt_min (hall a List.mem_cons_self)
        (ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)))

  have hFoldMinLe : ∀ (L : List ℝ) (init x : ℝ), x ∈ L → L.foldr min init ≤ x := by
    intro L init x
    induction L with
    | nil =>
      intro hx
      cases hx
    | cons a as ih =>
      intro hx
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (ih hmem)

  let bounds : List ℝ :=
    (List.range verts.length).map gapBound ++ (List.range verts.length).map ε_loc
  let m_bound : ℝ := bounds.foldr min 1
  let ε : ℝ := m_bound / 2

  have hm_pos : 0 < m_bound := by
    apply hFoldMinPos bounds 1 (by norm_num)
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨k, _, rfl⟩
      exact hGapPos k
    · rcases List.mem_map.mp h2 with ⟨k, _, rfl⟩
      exact hε_loc_pos k

  have hε_pos : 0 < ε := by dsimp only [ε]; linarith

  have hStepClear : ∀ k : ℕ, ∀ hk : k + 1 < verts.length,
      (verts[k]'(Nat.lt_of_succ_lt hk)) 2 + 4 * ε < (verts[k + 1]'hk) 2 := by
    intro k hk
    have hk_lt : k < verts.length := Nat.lt_of_succ_lt hk
    have hmem : gapBound k ∈ bounds :=
      List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk_lt, rfl⟩)
    have hle : m_bound ≤ gapBound k := hFoldMinLe bounds 1 (gapBound k) hmem
    have hgap_eq : gapBound k = ((verts[k + 1]'hk) 2 - (verts[k]'hk_lt) 2) / 8 :=
      dif_pos hk
    rw [hgap_eq] at hle
    dsimp only [ε]
    linarith

  have hε_lt_loc : ∀ k : ℕ, 1 ≤ k → ∀ hk1 : k + 1 < verts.length, ε < ε_loc k := by
    intro k _ hk1
    have hk_lt : k < verts.length := Nat.lt_of_succ_lt hk1
    have hmem : ε_loc k ∈ bounds :=
      List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk_lt, rfl⟩)
    have hle : m_bound ≤ ε_loc k := hFoldMinLe bounds 1 (ε_loc k) hmem
    dsimp only [ε]
    linarith

  let P_slab_lo : ℕ → List (ℝ × ℝ) := fun k =>
    if hk : k + 1 < verts.length then
      (C k).map (sliceEdgePt2D ((verts[k]'(Nat.lt_of_succ_lt hk)) 2 + ε))
    else []
  let P_slab_hi : ℕ → List (ℝ × ℝ) := fun k =>
    if hk : k + 1 < verts.length then
      (C k).map (sliceEdgePt2D ((verts[k + 1]'hk) 2 - ε))
    else []

  have hQPairExists : ∀ k : ℕ, 1 ≤ k → ∀ hk1 : k + 1 < verts.length,
      ∃ Q_p : List (ℝ × ℝ) × List (ℝ × ℝ),
        polyEdgeSet2D Q_p.1 =
          polyEdgeSet2D ((C (k - 1)).map
            (sliceEdgePt2D ((verts[k]'(Nat.lt_of_succ_lt hk1)) 2 - ε))) ∧
        polyEdgeSet2D Q_p.2 =
          polyEdgeSet2D ((C k).map
            (sliceEdgePt2D ((verts[k]'(Nat.lt_of_succ_lt hk1)) 2 + ε))) ∧
        ValidVertexBoxCone (surfCarrier K) R₀
          (verts[k]'(Nat.lt_of_succ_lt hk1)) ε Q_p.1 Q_p.2 := by
    intro k hk_ge1 hk1
    have hcond : 1 ≤ k ∧ k + 1 < verts.length := ⟨hk_ge1, hk1⟩
    have hlt_loc : ε < Classical.choose (hInterExists k hk_ge1 hk1) := by
      have h := hε_lt_loc k hk_ge1 hk1
      dsimp only [ε_loc] at h
      rwa [dif_pos hcond] at h
    obtain ⟨Q_lo, Q_hi, h1, h2, h3⟩ :=
      (Classical.choose_spec (hInterExists k hk_ge1 hk1)).2 ε ⟨hε_pos, hlt_loc⟩
    exact ⟨(Q_lo, Q_hi), h1, h2, h3⟩

  let Q_pair : ℕ → List (ℝ × ℝ) × List (ℝ × ℝ) := fun k =>
    if h : 1 ≤ k ∧ k + 1 < verts.length then
      Classical.choose (hQPairExists k h.1 h.2)
    else ([], [])
  let Q_bot : ℕ → List (ℝ × ℝ) := fun k => (Q_pair k).1
  let Q_top : ℕ → List (ℝ × ℝ) := fun k => (Q_pair k).2

  have hSlabsOut : ∀ k : ℕ, ∀ hk1 : k + 1 < verts.length,
      ValidSlabPolygonFlow (surfCarrier K) R₀
        ((verts[k]'(Nat.lt_of_succ_lt hk1)) 2 + ε)
        ((verts[k + 1]'hk1) 2 - ε)
        (P_slab_lo k) (P_slab_hi k) := by
    intro k hk1
    have hclr := hStepClear k hk1
    have hlo_eq : P_slab_lo k =
        (C k).map (sliceEdgePt2D ((verts[k]'(Nat.lt_of_succ_lt hk1)) 2 + ε)) := dif_pos hk1
    have hhi_eq : P_slab_hi k =
        (C k).map (sliceEdgePt2D ((verts[k + 1]'hk1) 2 - ε)) := dif_pos hk1
    rw [hlo_eq, hhi_eq]
    exact hSlabBuilder
      ((verts[k]'(Nat.lt_of_succ_lt hk1)) 2) ((verts[k + 1]'hk1) 2)
      ((verts[k]'(Nat.lt_of_succ_lt hk1)) 2 + ε) ((verts[k + 1]'hk1) 2 - ε)
      (C k) (hCycles k hk1) (by linarith) (by linarith) (by linarith)

  have hLerp0 : ∀ (P Q : List (ℝ × ℝ)), P.length = Q.length → lerpChain2D P Q 0 = P := by
    unfold lerpChain2D
    intro P
    induction P with
    | nil =>
      intro Q _
      simp
    | cons a P ih =>
      intro Q hlen
      cases Q with
      | nil => simp at hlen
      | cons b Q =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        simp only [List.zipWith_cons_cons]
        rw [ih Q hlen]
        simp

  have hLerp1 : ∀ (P Q : List (ℝ × ℝ)), P.length = Q.length → lerpChain2D P Q 1 = Q := by
    unfold lerpChain2D
    intro P
    induction P with
    | nil =>
      intro Q hlen
      cases Q with
      | nil => simp
      | cons b Q => simp at hlen
    | cons a P ih =>
      intro Q hlen
      cases Q with
      | nil => simp at hlen
      | cons b Q =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        simp only [List.zipWith_cons_cons]
        rw [ih Q hlen]
        simp

  refine ⟨R₀, verts, ε, P_slab_lo, P_slab_hi, Q_bot, Q_top,
    hR₀, hε_pos, hLen4, hBound, hStepClear, ?_, hSlabsOut, ?_⟩
  · 
    intro h0 hN
    let v₀ : R3 := verts[0]'h0
    let v_N : R3 := verts[verts.length - 1]'hN
    have hv₀_fin : v₀ ∈ surfVertFinset K := (hMemVerts v₀).mp (List.getElem_mem h0)
    have hvN_fin : v_N ∈ surfVertFinset K := (hMemVerts v_N).mp (List.getElem_mem hN)
    have hv₀_bnd := hBound v₀ (hVertInCarrier v₀ hv₀_fin)
    have hvN_bnd := hBound v_N (hVertInCarrier v_N hvN_fin)
    have h1 : 0 + 1 < verts.length := by omega
    have hFlow0 := hSlabsOut 0 h1
    have hLen0 : (P_slab_lo 0).length = (P_slab_hi 0).length := hFlow0.2.2.1
    have hBndLo0 : ∀ p ∈ P_slab_lo 0, |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2 := hFlow0.2.2.2.2.1
    have hSimp0 : IsSimplePoly2D (P_slab_lo 0) := by
      have hθ0 := (hFlow0.2.2.2.2.2.2.2 0 ⟨le_rfl, zero_le_one⟩).1
      rwa [hLerp0 (P_slab_lo 0) (P_slab_hi 0) hLen0] at hθ0
    have hLo0Eq : P_slab_lo 0 = (C 0).map (sliceEdgePt2D (v₀ 2 + ε)) := dif_pos h1
    have hMinVerts : ∀ v ∈ surfVertFinset K, v = v₀ ∨ (verts[1]'h1) 2 ≤ v 2 := by
      intro v hv
      obtain ⟨j, hj, rfl⟩ := hListMemIdx verts v ((hMemVerts v).mpr hv)
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · exact Or.inl rfl
      · exact Or.inr (hLeVerts 1 j hj_pos hj)
    have hClr0 := hStepClear 0 h1
    have hBotCone : {y ∈ surfCarrier K | y 2 ≤ v₀ 2 + ε} =
        coneSet3D v₀ (liftPt2D (v₀ 2 + ε) '' polyEdgeSet2D (P_slab_lo 0)) := by
      rw [hLo0Eq]
      exact hBotConeBuilder v₀ ((verts[1]'h1) 2) (v₀ 2 + ε) (C 0)
        hv₀_fin hMinVerts (by linarith) (by linarith) (hCycles 0 h1) (hBotC h0)
    have hj_top : (verts.length - 2) + 1 < verts.length := by omega
    have hNm2 : verts.length - 2 < verts.length := Nat.lt_of_succ_lt hj_top
    have hvTopEq : verts[(verts.length - 2) + 1]'hj_top = v_N :=
      hVertsEq ((verts.length - 2) + 1) (verts.length - 1) hj_top hN (by omega)
    have hHiTopEq : P_slab_hi (verts.length - 2) =
        (C (verts.length - 2)).map (sliceEdgePt2D (v_N 2 - ε)) := by
      dsimp only [P_slab_hi]
      rw [dif_pos hj_top, hvTopEq]
    have hFlowTop := hSlabsOut (verts.length - 2) hj_top
    have hLenTop : (P_slab_lo (verts.length - 2)).length =
        (P_slab_hi (verts.length - 2)).length := hFlowTop.2.2.1
    have hTopSlice : surfCarrier K ∩ {y : R3 | y 2 = v_N 2 - ε} =
        liftPt2D (v_N 2 - ε) '' polyEdgeSet2D (P_slab_hi (verts.length - 2)) := by
      have hθ1 := (hFlowTop.2.2.2.2.2.2.2 1 ⟨zero_le_one, le_rfl⟩).2
      have hz1 : (1 - (1 : ℝ)) * ((verts[verts.length - 2]'hNm2) 2 + ε) +
          (1 : ℝ) * ((verts[(verts.length - 2) + 1]'hj_top) 2 - ε) = v_N 2 - ε := by
        rw [hvTopEq]
        ring
      rw [hz1, hLerp1 _ _ hLenTop] at hθ1
      exact hθ1
    have hMaxVerts : ∀ v ∈ surfVertFinset K,
        v = v_N ∨ v 2 ≤ (verts[verts.length - 2]'hNm2) 2 := by
      intro v hv
      obtain ⟨j, hj, rfl⟩ := hListMemIdx verts v ((hMemVerts v).mpr hv)
      by_cases hj_last : j = verts.length - 1
      · exact Or.inl (hVertsEq j (verts.length - 1) hj hN hj_last)
      · exact Or.inr (hLeVerts j (verts.length - 2) (by omega) hNm2)
    have hClrTop := hStepClear (verts.length - 2) hj_top
    rw [hvTopEq] at hClrTop
    have hCycTop : StradEdgeCycleAt K ((verts[verts.length - 2]'hNm2) 2) (v_N 2)
        (C (verts.length - 2)) := by
      have h := hCycles (verts.length - 2) hj_top
      rw [hvTopEq] at h
      exact h
    have hTopCone : {y ∈ surfCarrier K | v_N 2 - ε ≤ y 2} =
        coneSet3D v_N
          (liftPt2D (v_N 2 - ε) '' polyEdgeSet2D (P_slab_hi (verts.length - 2))) := by
      rw [hHiTopEq]
      exact hTopConeBuilder v_N ((verts[verts.length - 2]'hNm2) 2) (v_N 2 - ε)
        (C (verts.length - 2)) hvN_fin hMaxVerts (by linarith) (by linarith)
        hCycTop (hTopC hN)
    exact ⟨hv₀_bnd.1, hv₀_bnd.2, hvN_bnd.1, hvN_bnd.2,
           hSimp0, hBndLo0, hBotCone, hTopCone, hTopSlice⟩
  · 
    intro k hk_ge1 hk1
    have hcond : 1 ≤ k ∧ k + 1 < verts.length := ⟨hk_ge1, hk1⟩
    have hkm1_succ : (k - 1) + 1 < verts.length := by omega
    have hv_eq : verts[(k - 1) + 1]'hkm1_succ = verts[k]'(Nat.lt_of_succ_lt hk1) :=
      hVertsEq ((k - 1) + 1) k hkm1_succ (Nat.lt_of_succ_lt hk1) (by omega)
    have hHiPrev : P_slab_hi (k - 1) =
        (C (k - 1)).map (sliceEdgePt2D ((verts[k]'(Nat.lt_of_succ_lt hk1)) 2 - ε)) := by
      dsimp only [P_slab_hi]
      rw [dif_pos hkm1_succ, hv_eq]
    have hLoCur : P_slab_lo k =
        (C k).map (sliceEdgePt2D ((verts[k]'(Nat.lt_of_succ_lt hk1)) 2 + ε)) := dif_pos hk1
    have hQbotEq : Q_bot k = (Classical.choose (hQPairExists k hk_ge1 hk1)).1 := by
      dsimp only [Q_bot, Q_pair]
      rw [dif_pos hcond]
    have hQtopEq : Q_top k = (Classical.choose (hQPairExists k hk_ge1 hk1)).2 := by
      dsimp only [Q_top, Q_pair]
      rw [dif_pos hcond]
    obtain ⟨hEdge1, hEdge2, hVCone⟩ := Classical.choose_spec (hQPairExists k hk_ge1 hk1)
    rw [hQbotEq, hQtopEq, hHiPrev, hLoCur]
    exact ⟨hEdge1, hEdge2, hVCone⟩


theorem global_pa_lattice_and_mcshane_approx : (∀ (w : R3) (c : ℝ), IsGlobalPA (fun x => inner ℝ w x + c)) ∧
    (∀ (a : ℝ) (f : R3 → ℝ), IsGlobalPA f → IsGlobalPA (fun x => a * f x)) ∧
    (∀ f g : R3 → ℝ, IsGlobalPA f → IsGlobalPA g →
      IsGlobalPA (fun x => f x + g x) ∧
      IsGlobalPA (fun x => f x - g x) ∧
      IsGlobalPA (fun x => max (f x) (g x)) ∧
      IsGlobalPA (fun x => min (f x) (g x))) ∧
    (∀ (X : Set R3) (cells_X : List PolyCell3) (f₀ f₁ f₂ : R3 → ℝ),
      IsPolyCellPartition X cells_X →
      IsGlobalPA f₀ → IsGlobalPA f₁ → IsGlobalPA f₂ →
      IsPiecewiseAffineMapOn X (fun x => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x))) ∧
    (∀ (W : Set R3) (Φ : R3 → R3) (ε : ℝ),
      IsCompact W → ContinuousOn Φ W → 0 < ε →
      ∃ ψ₀ ψ₁ ψ₂ : R3 → ℝ,
        IsGlobalPA ψ₀ ∧ IsGlobalPA ψ₁ ∧ IsGlobalPA ψ₂ ∧
        ∀ y ∈ W, ∀ i : Fin 3,
          |(BraidClosure.mkR3 (ψ₀ y) (ψ₁ y) (ψ₂ y)) i - Φ y i| < ε) :=
by
  classical

  
  
  
  let DisjInt : PolyCell3 → PolyCell3 → Prop :=
    fun H₁ H₂ => Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂))
  let cellUnion : List PolyCell3 → Set R3 :=
    fun L => {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H}

  have hPairwise_to_fin : ∀ {L : List PolyCell3},
      L.Pairwise DisjInt →
      ∀ i j : Fin L.length, i ≠ j →
        Disjoint (interior (polyCellSet L[i])) (interior (polyCellSet L[j])) := by
    intro L hPW i j hij
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hrel := List.pairwise_iff_getElem.mp hPW
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hrel i.val j.val i.isLt j.isLt hlt
    · exact (hrel j.val i.val j.isLt i.isLt hgt).symm

  have hPairwiseFlatMap : ∀ {α : Type} (L : List α) (F : α → List PolyCell3),
      L.Pairwise (· ≠ ·) →
      (∀ a ∈ L, (F a).Pairwise DisjInt) →
      (∀ a ∈ L, ∀ b ∈ L, a ≠ b → ∀ H₁ ∈ F a, ∀ H₂ ∈ F b, DisjInt H₁ H₂) →
      (L.flatMap F).Pairwise DisjInt := by
    intro α L F
    induction L with
    | nil =>
      intro _ _ _
      exact List.Pairwise.nil
    | cons a as ih =>
      intro hNodup hLoc hCross
      rcases List.pairwise_cons.mp hNodup with ⟨ha_ne, has_nodup⟩
      rw [List.flatMap_cons, List.pairwise_append]
      refine ⟨hLoc a List.mem_cons_self,
        ih has_nodup
          (fun b hb => hLoc b (List.mem_cons_of_mem _ hb))
          (fun b hb c hc hbc =>
            hCross b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc) hbc),
        ?_⟩
      intro H₁ hH₁ H₂ hH₂
      rcases List.mem_flatMap.mp hH₂ with ⟨b, hb, hH₂b⟩
      exact hCross a List.mem_cons_self b (List.mem_cons_of_mem _ hb) (ha_ne b hb) H₁ hH₁ H₂ hH₂b

  have hCellClosed : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
      have hEq : polyCellSet [] = Set.univ := by
        ext x
        simp [polyCellSet]
      rw [hEq]
      exact isClosed_univ
    | cons p ps ih =>
      have hEq : polyCellSet (p :: ps) = {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet ps := by
        ext x
        simp [polyCellSet]
      rw [hEq]
      exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih

  have hCellConvex : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
    intro H x hx y hy a b ha hb hab p hp
    have hpx : inner ℝ p.1 x ≤ p.2 := hx p hp
    have hpy : inner ℝ p.1 y ≤ p.2 := hy p hp
    calc inner ℝ p.1 (a • x + b • y)
        = a * inner ℝ p.1 x + b * inner ℝ p.1 y := by
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      _ ≤ a * p.2 + b * p.2 :=
          add_le_add (mul_le_mul_of_nonneg_left hpx ha) (mul_le_mul_of_nonneg_left hpy hb)
      _ = (a + b) * p.2 := by ring
      _ = p.2 := by rw [hab, one_mul]

  have hCellClosureInt : ∀ (H : PolyCell3),
      (interior (polyCellSet H)).Nonempty →
      closure (interior (polyCellSet H)) = polyCellSet H := by
    intro H hne
    rw [(hCellConvex H).closure_interior_eq_closure_of_nonempty_interior hne,
      (hCellClosed H).closure_eq]

  have hCellAppend : ∀ H₁ H₂ : PolyCell3,
      polyCellSet (H₁ ++ H₂) = polyCellSet H₁ ∩ polyCellSet H₂ := by
    intro H₁ H₂
    ext x
    simp only [polyCellSet, Set.mem_ofPred_eq, Set.mem_inter_iff, List.mem_append]
    constructor
    · intro h
      exact ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩
    · rintro ⟨h₁, h₂⟩ p (hp | hp)
      · exact h₁ p hp
      · exact h₂ p hp

  have hUnionClosed : ∀ L : List PolyCell3, IsClosed (cellUnion L) := by
    intro L
    induction L with
    | nil =>
      have hEq : cellUnion [] = ∅ := by
        ext x
        simp [cellUnion]
      rw [hEq]
      exact isClosed_empty
    | cons H Ls ih =>
      have hEq : cellUnion (H :: Ls) = polyCellSet H ∪ cellUnion Ls := by
        ext x
        simp [cellUnion]
      rw [hEq]
      exact (hCellClosed H).union ih

  have hEmptyIntUnion : ∀ {A B : Set R3},
      IsClosed A → interior A = ∅ → interior B = ∅ → interior (A ∪ B) = ∅ := by
    intro A B hCA hIA hIB
    ext z
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hz
    have hSubA : interior (A ∪ B) ⊆ A := by
      intro w hw
      by_contra hwA
      have hOpenU : IsOpen (interior (A ∪ B) ∩ Aᶜ) :=
        isOpen_interior.inter hCA.isOpen_compl
      have hSubB : interior (A ∪ B) ∩ Aᶜ ⊆ B := by
        rintro u ⟨hu_int, hu_nA⟩
        rcases interior_subset hu_int with huA | huB
        · exact absurd huA hu_nA
        · exact huB
      have hw_intB : w ∈ interior B := interior_maximal hSubB hOpenU ⟨hw, hwA⟩
      rw [hIB] at hw_intB
      exact hw_intB
    have hz_intA : z ∈ interior A := interior_maximal hSubA isOpen_interior hz
    rw [hIA] at hz_intA
    exact hz_intA

  have hEmptyCellsUnion : ∀ (L : List PolyCell3),
      (∀ H ∈ L, ¬ (interior (polyCellSet H)).Nonempty) →
      interior (cellUnion L) = ∅ := by
    intro L
    induction L with
    | nil =>
      intro _
      have hEq : cellUnion [] = ∅ := by
        ext x
        simp [cellUnion]
      rw [hEq, interior_empty]
    | cons H Ls ih =>
      intro hL
      have hEq : cellUnion (H :: Ls) = polyCellSet H ∪ cellUnion Ls := by
        ext x
        simp [cellUnion]
      rw [hEq]
      exact hEmptyIntUnion (hCellClosed H)
        (Set.not_nonempty_iff_eq_empty.mp (hL H List.mem_cons_self))
        (ih (fun K hK => hL K (List.mem_cons_of_mem _ hK)))

  have hPartRegClosed : ∀ {Z : Set R3} {cells : List PolyCell3},
      IsPolyCellPartition Z cells → Z ⊆ closure (interior Z) := by
    intro Z cells hP x hx
    have hx_u : x ∈ cellUnion cells := by
      dsimp only [cellUnion]
      rwa [← hP.2.2]
    rcases hx_u with ⟨H, hH, hxH⟩
    have hSubH : polyCellSet H ⊆ Z := by
      intro y hy
      rw [hP.2.2]
      exact ⟨H, hH, hy⟩
    rw [← hCellClosureInt H (hP.1 H hH)] at hxH
    exact closure_mono (interior_mono hSubH) hxH

  have hFilterNonemptyEq : ∀ {Z : Set R3} (L : List PolyCell3),
      Z ⊆ closure (interior Z) →
      Z = cellUnion L →
      Z = cellUnion (L.filter (fun H => decide (interior (polyCellSet H)).Nonempty)) := by
    intro Z L hReg hZEq
    let pred : PolyCell3 → Bool := fun H => decide (interior (polyCellSet H)).Nonempty
    let L_pos := L.filter pred
    let L_zero := L.filter (fun H => !pred H)
    refine Set.Subset.antisymm ?_ ?_
    · have hEmptyZero : interior (cellUnion L_zero) = ∅ := by
        refine hEmptyCellsUnion L_zero ?_
        intro H hH
        have hp : (!pred H) = true := (List.mem_filter.mp hH).2
        have hp' : pred H = false := by simpa using hp
        exact of_decide_eq_false hp'
      have hIntSub : interior Z ⊆ cellUnion L_pos := by
        intro z hz
        by_contra hz_npos
        have hOpenV : IsOpen (interior Z ∩ (cellUnion L_pos)ᶜ) :=
          isOpen_interior.inter (hUnionClosed L_pos).isOpen_compl
        have hSubZero : interior Z ∩ (cellUnion L_pos)ᶜ ⊆ cellUnion L_zero := by
          rintro w ⟨hw_int, hw_npos⟩
          have hw_Z : w ∈ Z := interior_subset hw_int
          rw [hZEq] at hw_Z
          rcases hw_Z with ⟨H, hH, hwH⟩
          cases hpred : pred H with
          | false =>
            exact ⟨H, List.mem_filter.mpr ⟨hH, by simp [hpred]⟩, hwH⟩
          | true =>
            exact absurd ⟨H, List.mem_filter.mpr ⟨hH, hpred⟩, hwH⟩ hw_npos
        have hz_zero : z ∈ interior (cellUnion L_zero) :=
          interior_maximal hSubZero hOpenV ⟨hz, hz_npos⟩
        rw [hEmptyZero] at hz_zero
        exact hz_zero
      exact hReg.trans (closure_minimal hIntSub (hUnionClosed L_pos))
    · rintro x ⟨H, hH_pos, hxH⟩
      rw [hZEq]
      exact ⟨H, (List.mem_filter.mp hH_pos).1, hxH⟩

  have polycell_common_refinement : ∀ {X Y : Set R3} (L₁ L₂ : List PolyCell3),
      X ⊆ Y →
      IsPolyCellPartition X L₁ →
      IsPolyCellPartition Y L₂ →
      ∃ L₁₂ : List PolyCell3,
        IsPolyCellPartition X L₁₂ ∧
        ∀ H ∈ L₁₂,
          (∃ H₁ ∈ L₁, polyCellSet H ⊆ polyCellSet H₁) ∧
          (∃ H₂ ∈ L₂, polyCellSet H ⊆ polyCellSet H₂) := by
    intro X Y L₁ L₂ hXY hP₁ hP₂
    let rowFn : Fin L₁.length → List PolyCell3 := fun i =>
      (List.finRange L₂.length).map (fun j => L₁[i] ++ L₂[j])
    let L_raw : List PolyCell3 := (List.finRange L₁.length).flatMap rowFn
    let L₁₂ : List PolyCell3 :=
      L_raw.filter (fun H => decide (interior (polyCellSet H)).Nonempty)
    have hPW_raw : L_raw.Pairwise DisjInt := by
      refine hPairwiseFlatMap (List.finRange L₁.length) rowFn (List.nodup_finRange _) ?_ ?_
      · intro i _
        refine List.Pairwise.map _ (fun j₁ j₂ hj => ?_) (List.nodup_finRange L₂.length)
        have hSub₁ : polyCellSet (L₁[i] ++ L₂[j₁]) ⊆ polyCellSet L₂[j₁] := by
          rw [hCellAppend]; exact Set.inter_subset_right
        have hSub₂ : polyCellSet (L₁[i] ++ L₂[j₂]) ⊆ polyCellSet L₂[j₂] := by
          rw [hCellAppend]; exact Set.inter_subset_right
        exact (hP₂.2.1 j₁ j₂ hj).mono (interior_mono hSub₁) (interior_mono hSub₂)
      · intro i₁ _ i₂ _ hi H₁ hH₁ H₂ hH₂
        rcases List.mem_map.mp hH₁ with ⟨j₁, _, rfl⟩
        rcases List.mem_map.mp hH₂ with ⟨j₂, _, rfl⟩
        have hSub₁ : polyCellSet (L₁[i₁] ++ L₂[j₁]) ⊆ polyCellSet L₁[i₁] := by
          rw [hCellAppend]; exact Set.inter_subset_left
        have hSub₂ : polyCellSet (L₁[i₂] ++ L₂[j₂]) ⊆ polyCellSet L₁[i₂] := by
          rw [hCellAppend]; exact Set.inter_subset_left
        exact (hP₁.2.1 i₁ i₂ hi).mono (interior_mono hSub₁) (interior_mono hSub₂)
    have hPW_12 : L₁₂.Pairwise DisjInt := hPW_raw.filter _
    have hRawUnion : X = cellUnion L_raw := by
      ext x
      constructor
      · intro hxX
        have hxY : x ∈ Y := hXY hxX
        have hx1 : x ∈ cellUnion L₁ := by
          dsimp only [cellUnion]
          rwa [← hP₁.2.2]
        have hx2 : x ∈ cellUnion L₂ := by
          dsimp only [cellUnion]
          rwa [← hP₂.2.2]
        rcases hx1 with ⟨H₁, hH₁, hxH₁⟩
        rcases hx2 with ⟨H₂, hH₂, hxH₂⟩
        rcases List.mem_iff_getElem.mp hH₁ with ⟨i, hi, rfl⟩
        rcases List.mem_iff_getElem.mp hH₂ with ⟨j, hj, rfl⟩
        let i' : Fin L₁.length := ⟨i, hi⟩
        let j' : Fin L₂.length := ⟨j, hj⟩
        refine ⟨L₁[i'] ++ L₂[j'], ?_, ?_⟩
        · exact List.mem_flatMap.mpr ⟨i', List.mem_finRange i',
            List.mem_map.mpr ⟨j', List.mem_finRange j', rfl⟩⟩
        · rw [hCellAppend]
          exact ⟨hxH₁, hxH₂⟩
      · rintro ⟨H, hH_raw, hxH⟩
        rcases List.mem_flatMap.mp hH_raw with ⟨i, _, hH_row⟩
        rcases List.mem_map.mp hH_row with ⟨j, _, rfl⟩
        rw [hCellAppend] at hxH
        rw [hP₁.2.2]
        exact ⟨L₁[i], List.getElem_mem _, hxH.1⟩
    refine ⟨L₁₂, ⟨?_, hPairwise_to_fin hPW_12,
      hFilterNonemptyEq L_raw (hPartRegClosed hP₁) hRawUnion⟩, ?_⟩
    · intro H hH
      exact of_decide_eq_true (List.mem_filter.mp hH).2
    · intro H hH
      rcases List.mem_flatMap.mp (List.mem_filter.mp hH).1 with ⟨i, _, hH_row⟩
      rcases List.mem_map.mp hH_row with ⟨j, _, rfl⟩
      refine ⟨⟨L₁[i], List.getElem_mem _, ?_⟩, ⟨L₂[j], List.getElem_mem _, ?_⟩⟩
      · rw [hCellAppend]; exact Set.inter_subset_left
      · rw [hCellAppend]; exact Set.inter_subset_right

  
  
  
  have hSepDisj : ∀ (n : R3) (d : ℝ) (S₁ S₂ : Set R3),
      n ≠ 0 →
      (∀ x ∈ S₁, inner ℝ n x ≤ d) →
      (∀ x ∈ S₂, d ≤ inner ℝ n x) →
      Disjoint (interior S₁) (interior S₂) := by
    intro n d S₁ S₂ hn h₁ h₂
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨ε₁, hε₁, hB₁⟩ := Metric.isOpen_iff.mp isOpen_interior x hx₁
    obtain ⟨ε₂, hε₂, hB₂⟩ := Metric.isOpen_iff.mp isOpen_interior x hx₂
    have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn
    have hn_ne : ‖n‖ ≠ 0 := ne_of_gt hn_pos
    let ε : ℝ := min ε₁ ε₂
    have hε : 0 < ε := lt_min hε₁ hε₂
    let t : ℝ := ε / (2 * ‖n‖)
    have ht : 0 < t := div_pos hε (by linarith)
    have htn_norm : ‖t • n‖ = ε / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      dsimp only [t]
      field_simp [hn_ne]
    have hx_plus : x + t • n ∈ S₁ := by
      refine interior_subset (hB₁ ?_)
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, htn_norm]
      have hle : ε ≤ ε₁ := min_le_left _ _
      linarith
    have hx_minus : x - t • n ∈ S₂ := by
      refine interior_subset (hB₂ ?_)
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, htn_norm]
      have hle : ε ≤ ε₂ := min_le_right _ _
      linarith
    have hi₁ : inner ℝ n x + t * ‖n‖ ^ 2 ≤ d := by
      have h := h₁ (x + t • n) hx_plus
      rwa [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h
    have hi₂ : d ≤ inner ℝ n x - t * ‖n‖ ^ 2 := by
      have h := h₂ (x - t • n) hx_minus
      rwa [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h
    have hpos_prod : 0 < t * ‖n‖ ^ 2 := mul_pos ht (sq_pos_of_pos hn_pos)
    linarith

  have polycell_synchronized_max_partition :
      ∀ (f g : R3 → ℝ) (cells : List PolyCell3),
        IsPolyCellPartition Set.univ cells →
        (∀ H ∈ cells,
          (∃ (w₁ : R3) (c₁ : ℝ), ∀ x ∈ polyCellSet H, f x = inner ℝ w₁ x + c₁) ∧
          (∃ (w₂ : R3) (c₂ : ℝ), ∀ x ∈ polyCellSet H, g x = inner ℝ w₂ x + c₂)) →
        ∃ cells_max : List PolyCell3,
          IsPolyCellPartition Set.univ cells_max ∧
          ∀ K ∈ cells_max, ∃ (w : R3) (c : ℝ),
            ∀ x ∈ polyCellSet K, max (f x) (g x) = inner ℝ w x + c := by
    intro f g cells hPart hAff
    let w₁ : Fin cells.length → R3 := fun k => (hAff cells[k] (List.getElem_mem _)).1.choose
    let c₁ : Fin cells.length → ℝ := fun k =>
      (hAff cells[k] (List.getElem_mem _)).1.choose_spec.choose
    have hf_k : ∀ (k : Fin cells.length),
        ∀ x ∈ polyCellSet cells[k], f x = inner ℝ (w₁ k) x + c₁ k :=
      fun k => (hAff cells[k] (List.getElem_mem _)).1.choose_spec.choose_spec
    let w₂ : Fin cells.length → R3 := fun k => (hAff cells[k] (List.getElem_mem _)).2.choose
    let c₂ : Fin cells.length → ℝ := fun k =>
      (hAff cells[k] (List.getElem_mem _)).2.choose_spec.choose
    have hg_k : ∀ (k : Fin cells.length),
        ∀ x ∈ polyCellSet cells[k], g x = inner ℝ (w₂ k) x + c₂ k :=
      fun k => (hAff cells[k] (List.getElem_mem _)).2.choose_spec.choose_spec
    let Δw : Fin cells.length → R3 := fun k => w₁ k - w₂ k
    let Δc : Fin cells.length → ℝ := fun k => c₂ k - c₁ k
    let splitTagged : Fin cells.length → List (PolyCell3 × R3 × ℝ) := fun k =>
      if ¬ ∃ z ∈ interior (polyCellSet cells[k]), inner ℝ (Δw k) z < Δc k then
        [(cells[k], w₁ k, c₁ k)]
      else if ¬ ∃ z ∈ interior (polyCellSet cells[k]), Δc k < inner ℝ (Δw k) z then
        [(cells[k], w₂ k, c₂ k)]
      else
        [((Δw k, Δc k) :: cells[k], w₂ k, c₂ k),
         ((-Δw k, -Δc k) :: cells[k], w₁ k, c₁ k)]

    have hSplitSpec : ∀ k : Fin cells.length,
        (∀ t ∈ splitTagged k,
          (interior (polyCellSet t.1)).Nonempty ∧
          polyCellSet t.1 ⊆ polyCellSet cells[k] ∧
          (∀ x ∈ polyCellSet t.1, max (f x) (g x) = inner ℝ t.2.1 x + t.2.2)) ∧
        ((splitTagged k).map Prod.fst).Pairwise DisjInt ∧
        polyCellSet cells[k] = {x : R3 | ∃ t ∈ splitTagged k, x ∈ polyCellSet t.1} := by
      intro k
      have hH_int : (interior (polyCellSet cells[k])).Nonempty :=
        hPart.1 cells[k] (List.getElem_mem _)
      have hH_cl : closure (interior (polyCellSet cells[k])) = polyCellSet cells[k] :=
        hCellClosureInt cells[k] hH_int
      by_cases hNoLt : ¬ ∃ z ∈ interior (polyCellSet cells[k]), inner ℝ (Δw k) z < Δc k
      · dsimp only [splitTagged]
        simp only [hNoLt]
        have hGeAll : polyCellSet cells[k] ⊆ {x : R3 | Δc k ≤ inner ℝ (Δw k) x} := by
          rw [← hH_cl]
          refine closure_minimal ?_ (isClosed_le continuous_const (continuous_const.inner continuous_id))
          intro z hz
          exact not_lt.mp (fun hlt => hNoLt ⟨z, hz, hlt⟩)
        refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
        · intro t ht
          rcases List.mem_singleton.mp ht with rfl
          refine ⟨hH_int, Set.Subset.rfl, fun x hx => ?_⟩
          have hge : Δc k ≤ inner ℝ (Δw k) x := hGeAll hx
          have hfg : g x ≤ f x := by
            rw [hf_k k x hx, hg_k k x hx]
            dsimp only [Δw, Δc] at hge
            rw [inner_sub_left] at hge
            linarith
          rw [max_eq_left hfg, hf_k k x hx]
        · ext x
          simp
      · by_cases hNoGt : ¬ ∃ z ∈ interior (polyCellSet cells[k]), Δc k < inner ℝ (Δw k) z
        · dsimp only [splitTagged]
          simp only [hNoLt, hNoGt]
          have hLeAll : polyCellSet cells[k] ⊆ {x : R3 | inner ℝ (Δw k) x ≤ Δc k} := by
            rw [← hH_cl]
            refine closure_minimal ?_ (isClosed_le (continuous_const.inner continuous_id) continuous_const)
            intro z hz
            exact not_lt.mp (fun hgt => hNoGt ⟨z, hz, hgt⟩)
          refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
          · intro t ht
            rcases List.mem_singleton.mp ht with rfl
            refine ⟨hH_int, Set.Subset.rfl, fun x hx => ?_⟩
            have hle : inner ℝ (Δw k) x ≤ Δc k := hLeAll hx
            have hfg : f x ≤ g x := by
              rw [hf_k k x hx, hg_k k x hx]
              dsimp only [Δw, Δc] at hle
              rw [inner_sub_left] at hle
              linarith
            rw [max_eq_right hfg, hg_k k x hx]
          · ext x
            simp
        · dsimp only [splitTagged]
          simp only [hNoLt, hNoGt]
          obtain ⟨z₁, hz₁_int, hz₁_lt⟩ := Classical.not_not.mp hNoLt
          obtain ⟨z₂, hz₂_int, hz₂_gt⟩ := Classical.not_not.mp hNoGt
          let H_le : PolyCell3 := (Δw k, Δc k) :: cells[k]
          let H_ge : PolyCell3 := (-Δw k, -Δc k) :: cells[k]
          have hΔw_nz : Δw k ≠ 0 := by
            intro h0
            rw [h0, inner_zero_left] at hz₁_lt hz₂_gt
            linarith
          have hSub_le : polyCellSet H_le ⊆ polyCellSet cells[k] :=
            fun _ hx p hp => hx p (List.mem_cons_of_mem _ hp)
          have hSub_ge : polyCellSet H_ge ⊆ polyCellSet cells[k] :=
            fun _ hx p hp => hx p (List.mem_cons_of_mem _ hp)
          have hInt_le : (interior (polyCellSet H_le)).Nonempty := by
            let U₁ : Set R3 := interior (polyCellSet cells[k]) ∩ {x : R3 | inner ℝ (Δw k) x < Δc k}
            have hOpen_U₁ : IsOpen U₁ :=
              isOpen_interior.inter (isOpen_lt (continuous_const.inner continuous_id) continuous_const)
            have hz₁_U₁ : z₁ ∈ U₁ := ⟨hz₁_int, hz₁_lt⟩
            refine ⟨z₁, interior_maximal ?_ hOpen_U₁ hz₁_U₁⟩
            rintro x ⟨hx_int, hx_lt⟩ p hp
            rcases List.mem_cons.mp hp with rfl | hp_tl
            · exact le_of_lt hx_lt
            · exact interior_subset hx_int p hp_tl
          have hInt_ge : (interior (polyCellSet H_ge)).Nonempty := by
            let U₂ : Set R3 := interior (polyCellSet cells[k]) ∩ {x : R3 | Δc k < inner ℝ (Δw k) x}
            have hOpen_U₂ : IsOpen U₂ :=
              isOpen_interior.inter (isOpen_lt continuous_const (continuous_const.inner continuous_id))
            have hz₂_U₂ : z₂ ∈ U₂ := ⟨hz₂_int, hz₂_gt⟩
            refine ⟨z₂, interior_maximal ?_ hOpen_U₂ hz₂_U₂⟩
            rintro x ⟨hx_int, hx_gt⟩ p hp
            rcases List.mem_cons.mp hp with rfl | hp_tl
            · have hx_gt' : Δc k < inner ℝ (Δw k) x := hx_gt
              dsimp only
              rw [inner_neg_left]
              linarith
            · exact interior_subset hx_int p hp_tl
          have hDisj_pair : DisjInt H_le H_ge := by
            refine hSepDisj (Δw k) (Δc k) (polyCellSet H_le) (polyCellSet H_ge) hΔw_nz ?_ ?_
            · intro x hx
              exact hx (Δw k, Δc k) List.mem_cons_self
            · intro x hx
              have h := hx (-Δw k, -Δc k) List.mem_cons_self
              rw [inner_neg_left] at h
              linarith
          refine ⟨?_, ?_, ?_⟩
          · intro t ht
            rcases List.mem_cons.mp ht with rfl | ht_rest
            · refine ⟨hInt_le, hSub_le, fun x hx => ?_⟩
              have hx_base : x ∈ polyCellSet cells[k] := hSub_le hx
              have hle : inner ℝ (Δw k) x ≤ Δc k := hx (Δw k, Δc k) List.mem_cons_self
              have hfg : f x ≤ g x := by
                rw [hf_k k x hx_base, hg_k k x hx_base]
                dsimp only [Δw, Δc] at hle
                rw [inner_sub_left] at hle
                linarith
              rw [max_eq_right hfg, hg_k k x hx_base]
            · rcases List.mem_singleton.mp ht_rest with rfl
              refine ⟨hInt_ge, hSub_ge, fun x hx => ?_⟩
              have hx_base : x ∈ polyCellSet cells[k] := hSub_ge hx
              have hneg : inner ℝ (-Δw k) x ≤ -Δc k := hx (-Δw k, -Δc k) List.mem_cons_self
              rw [inner_neg_left] at hneg
              have hfg : g x ≤ f x := by
                rw [hf_k k x hx_base, hg_k k x hx_base]
                dsimp only [Δw, Δc] at hneg
                rw [inner_sub_left] at hneg
                linarith
              rw [max_eq_left hfg, hf_k k x hx_base]
          · change List.Pairwise DisjInt [H_le, H_ge]
            exact List.pairwise_cons.mpr ⟨fun K hK => by
              rcases List.mem_singleton.mp hK with rfl
              exact hDisj_pair, List.pairwise_singleton _ _⟩
          · ext x
            constructor
            · intro hx
              rcases le_total (inner ℝ (Δw k) x) (Δc k) with hle | hge
              · refine ⟨(H_le, w₂ k, c₂ k), List.mem_cons_self, fun p hp => ?_⟩
                rcases List.mem_cons.mp hp with rfl | hp_tl
                · exact hle
                · exact hx p hp_tl
              · refine ⟨(H_ge, w₁ k, c₁ k),
                  List.mem_cons_of_mem _ List.mem_cons_self, fun p hp => ?_⟩
                rcases List.mem_cons.mp hp with rfl | hp_tl
                · rw [inner_neg_left]
                  linarith
                · exact hx p hp_tl
            · rintro ⟨t, ht, hxt⟩
              rcases List.mem_cons.mp ht with rfl | ht_rest
              · exact hSub_le hxt
              · rcases List.mem_singleton.mp ht_rest with rfl
                exact hSub_ge hxt

    let T_all : List (PolyCell3 × R3 × ℝ) := (List.finRange cells.length).flatMap splitTagged
    let cells_max : List PolyCell3 := T_all.map Prod.fst
    have hPW_max : cells_max.Pairwise DisjInt := by
      dsimp only [cells_max, T_all]
      rw [List.map_flatMap]
      refine hPairwiseFlatMap (List.finRange cells.length)
        (fun k => (splitTagged k).map Prod.fst)
        (List.nodup_finRange _)
        (fun k _ => (hSplitSpec k).2.1) ?_
      intro k₁ _ k₂ _ hk H₁ hH₁ H₂ hH₂
      rcases List.mem_map.mp hH₁ with ⟨t₁, ht₁, rfl⟩
      rcases List.mem_map.mp hH₂ with ⟨t₂, ht₂, rfl⟩
      exact (hPart.2.1 k₁ k₂ hk).mono
        (interior_mono ((hSplitSpec k₁).1 t₁ ht₁).2.1)
        (interior_mono ((hSplitSpec k₂).1 t₂ ht₂).2.1)
    refine ⟨cells_max, ⟨?_, hPairwise_to_fin hPW_max, ?_⟩, ?_⟩
    · intro K hK
      rcases List.mem_map.mp hK with ⟨t, ht_all, rfl⟩
      rcases List.mem_flatMap.mp ht_all with ⟨k, _, htk⟩
      exact ((hSplitSpec k).1 t htk).1
    · ext x
      simp only [Set.mem_univ, true_iff]
      have hx_u : x ∈ cellUnion cells := by
        dsimp only [cellUnion]
        rw [← hPart.2.2]
        trivial
      rcases hx_u with ⟨H, hH, hxH⟩
      rcases List.mem_iff_getElem.mp hH with ⟨k, hk, rfl⟩
      let k' : Fin cells.length := ⟨k, hk⟩
      have hx_sp : x ∈ {y : R3 | ∃ t ∈ splitTagged k', y ∈ polyCellSet t.1} := by
        rwa [← (hSplitSpec k').2.2]
      rcases hx_sp with ⟨t, htk, hxt⟩
      exact ⟨t.1, List.mem_map.mpr ⟨t, List.mem_flatMap.mpr ⟨k', List.mem_finRange k', htk⟩, rfl⟩, hxt⟩
    · intro K hK
      rcases List.mem_map.mp hK with ⟨t, ht_all, rfl⟩
      rcases List.mem_flatMap.mp ht_all with ⟨k, _, htk⟩
      exact ⟨t.2.1, t.2.2, ((hSplitSpec k).1 t htk).2.2⟩

  
  
  
  have mcshane_compact_sup_cone_data :
      ∀ (W : Set R3) (g : R3 → ℝ) (ε : ℝ),
        IsCompact W → ContinuousOn g W → 0 < ε →
        ∃ (K : ℝ) (p₀ : R3) (ps : List R3),
          0 < K ∧
          ∀ y ∈ W,
            (∃ p ∈ p₀ :: ps,
              g p + K * max (|y 0 - p 0|) (max (|y 1 - p 1|) (|y 2 - p 2|)) < g y + ε) ∧
            (∀ p ∈ p₀ :: ps,
              g y - ε < g p + K * max (|y 0 - p 0|) (max (|y 1 - p 1|) (|y 2 - p 2|))) := by
    intro W g ε hComp hCont hε
    by_cases hNe : W.Nonempty
    · let supDist : R3 → R3 → ℝ := fun x y =>
        max (|x 0 - y 0|) (max (|x 1 - y 1|) (|x 2 - y 2|))
      have hSupNonneg : ∀ x y : R3, 0 ≤ supDist x y :=
        fun x y => le_trans (abs_nonneg _) (le_max_left _ _)
      have hDistLeTwoSup : ∀ x y : R3, dist x y ≤ 2 * supDist x y := by
        intro x y
        let M : ℝ := supDist x y
        have hM0 : 0 ≤ M := hSupNonneg x y
        have hc0 : |x 0 - y 0| ≤ M := le_max_left _ _
        have hc1 : |x 1 - y 1| ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
        have hc2 : |x 2 - y 2| ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
        have hsq0 : |x 0 - y 0| ^ 2 ≤ M ^ 2 := by
          have h0 : 0 ≤ |x 0 - y 0| := abs_nonneg _; nlinarith
        have hsq1 : |x 1 - y 1| ^ 2 ≤ M ^ 2 := by
          have h0 : 0 ≤ |x 1 - y 1| := abs_nonneg _; nlinarith
        have hsq2 : |x 2 - y 2| ^ 2 ≤ M ^ 2 := by
          have h0 : 0 ≤ |x 2 - y 2| := abs_nonneg _; nlinarith
        have hnorm_sq : ‖x - y‖ ^ 2 = ∑ i : Fin 3, ‖(x - y).ofLp i‖ ^ 2 :=
          PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (x - y)
        rw [Fin.sum_univ_three] at hnorm_sq
        have hn0 : ‖(x - y).ofLp 0‖ ^ 2 = |x 0 - y 0| ^ 2 := by simp [Real.norm_eq_abs]
        have hn1 : ‖(x - y).ofLp 1‖ ^ 2 = |x 1 - y 1| ^ 2 := by simp [Real.norm_eq_abs]
        have hn2 : ‖(x - y).ofLp 2‖ ^ 2 = |x 2 - y 2| ^ 2 := by simp [Real.norm_eq_abs]
        have hnorm_nonneg : 0 ≤ ‖x - y‖ := norm_nonneg (x - y)
        rw [dist_eq_norm]
        change ‖x - y‖ ≤ 2 * M
        nlinarith
      obtain ⟨η_E, hη_E_pos, hUC⟩ :=
        Metric.uniformContinuousOn_iff.mp (hComp.uniformContinuousOn_of_continuous hCont)
          (ε / 2) (by linarith)
      let η : ℝ := η_E / 2
      have hη_pos : 0 < η := by dsimp only [η]; linarith
      have hη_ne : η ≠ 0 := ne_of_gt hη_pos
      have hMod : ∀ {y p : R3}, y ∈ W → p ∈ W → supDist y p < η → |g p - g y| < ε / 2 := by
        intro y p hy hp hlt
        have hd : dist p y < η_E := by
          rw [dist_comm]
          have hle := hDistLeTwoSup y p
          dsimp only [η] at hlt
          linarith
        simpa only [Real.dist_eq] using hUC p hp y hy hd
      obtain ⟨x_hi, hx_hi_W, hMax⟩ := hComp.exists_isMaxOn hNe hCont
      obtain ⟨x_lo, hx_lo_W, hMin⟩ := hComp.exists_isMinOn hNe hCont
      have hMax' : ∀ z ∈ W, g z ≤ g x_hi := isMaxOn_iff.mp hMax
      have hMin' : ∀ z ∈ W, g x_lo ≤ g z := isMinOn_iff.mp hMin
      let B : ℝ := g x_hi - g x_lo
      have hB_nonneg : 0 ≤ B := by
        have h := hMin' x_hi hx_hi_W
        dsimp only [B]; linarith
      have hOsc : ∀ {y p : R3}, y ∈ W → p ∈ W → g y - g p ≤ B := by
        intro y p hy hp
        have h1 := hMax' y hy
        have h2 := hMin' p hp
        dsimp only [B]; linarith
      let K : ℝ := B / η + 1
      have hBη_nonneg : 0 ≤ B / η := div_nonneg hB_nonneg (le_of_lt hη_pos)
      have hK_ge1 : 1 ≤ K := by dsimp only [K]; linarith
      have hK_pos : 0 < K := by linarith
      have hK_ne : K ≠ 0 := ne_of_gt hK_pos
      let δ : ℝ := min (η / 2) (ε / (2 * K))
      have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hε (by linarith))
      have hδ_lt_η : δ < η := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hKδ_le : K * δ ≤ ε / 2 := by
        calc K * δ
            ≤ K * (ε / (2 * K)) := mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hK_pos)
          _ = ε / 2 := by field_simp [hK_ne]
      have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
        fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
      let U : W → Set R3 := fun q =>
        {x : R3 | |x 0 - q.val 0| < δ ∧ |x 1 - q.val 1| < δ ∧ |x 2 - q.val 2| < δ}
      have hOpen_U : ∀ q : W, IsOpen (U q) := by
        intro q
        have ho0 : IsOpen {x : R3 | |x 0 - q.val 0| < δ} :=
          isOpen_lt ((hCont_coord 0).sub continuous_const).abs continuous_const
        have ho1 : IsOpen {x : R3 | |x 1 - q.val 1| < δ} :=
          isOpen_lt ((hCont_coord 1).sub continuous_const).abs continuous_const
        have ho2 : IsOpen {x : R3 | |x 2 - q.val 2| < δ} :=
          isOpen_lt ((hCont_coord 2).sub continuous_const).abs continuous_const
        exact ho0.inter (ho1.inter ho2)
      have hCover_W : W ⊆ ⋃ q : W, U q := by
        intro y hy
        rw [Set.mem_iUnion]
        refine ⟨⟨y, hy⟩, ?_⟩
        dsimp only [U]
        simp [hδ_pos]
      obtain ⟨t, ht_sub⟩ := hComp.elim_finite_subcover U hOpen_U hCover_W
      let L_pts : List R3 := t.toList.map Subtype.val
      have hL_ne : L_pts ≠ [] := by
        intro hNil
        obtain ⟨y₀, hy₀⟩ := hNe
        have hy₀_u := ht_sub hy₀
        obtain ⟨q₀, hq₀_u⟩ := Set.mem_iUnion.mp hy₀_u
        obtain ⟨hq₀_t, _⟩ := Set.mem_iUnion.mp hq₀_u
        have hmem : q₀.val ∈ L_pts :=
          List.mem_map.mpr ⟨q₀, Finset.mem_toList.mpr hq₀_t, rfl⟩
        rw [hNil] at hmem
        exact List.not_mem_nil hmem
      cases hL : L_pts with
      | nil => exact absurd hL hL_ne
      | cons p₀ ps =>
        have hPtsInW : ∀ p ∈ p₀ :: ps, p ∈ W := by
          intro p hp
          rw [← hL] at hp
          rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
          exact q.2
        refine ⟨K, p₀, ps, hK_pos, ?_⟩
        intro y hyW
        refine ⟨?_, ?_⟩
        · have hy_u := ht_sub hyW
          obtain ⟨q, hq_u⟩ := Set.mem_iUnion.mp hy_u
          obtain ⟨hq_t, hy_Uq⟩ := Set.mem_iUnion.mp hq_u
          have hq_mem : q.val ∈ p₀ :: ps := by
            rw [← hL]
            exact List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hq_t, rfl⟩
          have hsd_lt_δ : supDist y q.val < δ :=
            max_lt hy_Uq.1 (max_lt hy_Uq.2.1 hy_Uq.2.2)
          have hsd_lt_η : supDist y q.val < η := lt_trans hsd_lt_δ hδ_lt_η
          have hg_diff : |g q.val - g y| < ε / 2 := hMod hyW q.2 hsd_lt_η
          have hg_hi : g q.val - g y < ε / 2 := (abs_lt.mp hg_diff).2
          have hK_lt : K * supDist y q.val < K * δ :=
            mul_lt_mul_of_pos_left hsd_lt_δ hK_pos
          refine ⟨q.val, hq_mem, ?_⟩
          change g q.val + K * supDist y q.val < g y + ε
          linarith
        · intro p hp_mem
          have hpW : p ∈ W := hPtsInW p hp_mem
          change g y - ε < g p + K * supDist y p
          by_cases hlt_η : supDist y p < η
          · have hg_diff : |g p - g y| < ε / 2 := hMod hyW hpW hlt_η
            have hg_lo : -(ε / 2) < g p - g y := (abs_lt.mp hg_diff).1
            have hKsd_nonneg : 0 ≤ K * supDist y p :=
              mul_nonneg (le_of_lt hK_pos) (hSupNonneg y p)
            linarith
          · have hge_η : η ≤ supDist y p := not_lt.mp hlt_η
            have hg_osc : g y - g p ≤ B := hOsc hyW hpW
            have hKη_eq : K * η = B + η := by
              dsimp only [K]
              calc (B / η + 1) * η
                  = (B / η) * η + η := by ring
                _ = B + η := by rw [div_mul_cancel₀ B hη_ne]
            have hKsd_ge : B + η ≤ K * supDist y p := by
              rw [← hKη_eq]
              exact mul_le_mul_of_nonneg_left hge_η (le_of_lt hK_pos)
            linarith
    · exact ⟨1, 0, [], by norm_num, fun y hy => False.elim (hNe ⟨y, hy⟩)⟩

  
  
  
  have hGPA_aff : ∀ (w : R3) (c : ℝ), IsGlobalPA (fun x => inner ℝ w x + c) := by
    intro w c
    refine ⟨(continuous_const.inner continuous_id).add continuous_const, [[]], ⟨?_, ?_, ?_⟩, ?_⟩
    · intro H hH
      rcases List.mem_singleton.mp hH with rfl
      have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
      rw [hEq, interior_univ]
      exact ⟨0, trivial⟩
    · intro i j hij
      have hi : i.val < 1 := i.isLt
      have hj : j.val < 1 := j.isLt
      exact False.elim (hij (Fin.ext (by omega)))
    · ext x
      simp [polyCellSet]
    · intro H _
      exact ⟨w, c, fun _ _ => rfl⟩

  have hGPA_smul : ∀ (a : ℝ) (f : R3 → ℝ), IsGlobalPA f → IsGlobalPA (fun x => a * f x) := by
    intro a f ⟨hf_c, cells, hP, hA⟩
    refine ⟨continuous_const.mul hf_c, cells, hP, ?_⟩
    intro H hH
    obtain ⟨w, c, hwc⟩ := hA H hH
    refine ⟨a • w, a * c, fun x hx => ?_⟩
    dsimp only
    rw [hwc x hx, real_inner_smul_left]
    ring

  have hGPA_add : ∀ {f g : R3 → ℝ}, IsGlobalPA f → IsGlobalPA g →
      IsGlobalPA (fun x => f x + g x) := by
    intro f g ⟨hf_c, cells_f, hPf, hAf⟩ ⟨hg_c, cells_g, hPg, hAg⟩
    obtain ⟨cells_fg, hPfg, hSub⟩ :=
      polycell_common_refinement cells_f cells_g Set.Subset.rfl hPf hPg
    refine ⟨hf_c.add hg_c, cells_fg, hPfg, ?_⟩
    intro H hH
    obtain ⟨⟨H₁, hH₁, hS₁⟩, ⟨H₂, hH₂, hS₂⟩⟩ := hSub H hH
    obtain ⟨w₁, c₁, hw₁⟩ := hAf H₁ hH₁
    obtain ⟨w₂, c₂, hw₂⟩ := hAg H₂ hH₂
    refine ⟨w₁ + w₂, c₁ + c₂, fun x hx => ?_⟩
    dsimp only
    rw [hw₁ x (hS₁ hx), hw₂ x (hS₂ hx), inner_add_left]
    ring

  have hGPA_sub : ∀ {f g : R3 → ℝ}, IsGlobalPA f → IsGlobalPA g →
      IsGlobalPA (fun x => f x - g x) := by
    intro f g hf hg
    have hEq : (fun x : R3 => f x - g x) = (fun x : R3 => f x + (-1 : ℝ) * g x) := by
      funext x; ring
    rw [hEq]
    exact hGPA_add hf (hGPA_smul (-1) g hg)

  have hGPA_max : ∀ {f g : R3 → ℝ}, IsGlobalPA f → IsGlobalPA g →
      IsGlobalPA (fun x => max (f x) (g x)) := by
    intro f g ⟨hf_c, cells_f, hPf, hAf⟩ ⟨hg_c, cells_g, hPg, hAg⟩
    obtain ⟨cells_fg, hPfg, hSub⟩ :=
      polycell_common_refinement cells_f cells_g Set.Subset.rfl hPf hPg
    obtain ⟨cells_max, hPmax, hAmax⟩ :=
      polycell_synchronized_max_partition f g cells_fg hPfg (fun H hH => by
        obtain ⟨⟨H₁, hH₁, hS₁⟩, ⟨H₂, hH₂, hS₂⟩⟩ := hSub H hH
        obtain ⟨w₁, c₁, hw₁⟩ := hAf H₁ hH₁
        obtain ⟨w₂, c₂, hw₂⟩ := hAg H₂ hH₂
        exact ⟨⟨w₁, c₁, fun x hx => hw₁ x (hS₁ hx)⟩, ⟨w₂, c₂, fun x hx => hw₂ x (hS₂ hx)⟩⟩)
    exact ⟨hf_c.max hg_c, cells_max, hPmax, hAmax⟩

  have hGPA_min : ∀ {f g : R3 → ℝ}, IsGlobalPA f → IsGlobalPA g →
      IsGlobalPA (fun x => min (f x) (g x)) := by
    intro f g hf hg
    have hEq : (fun x : R3 => min (f x) (g x)) =
        (fun x : R3 => (-1 : ℝ) * max ((-1 : ℝ) * f x) ((-1 : ℝ) * g x)) := by
      funext x
      rcases le_total (f x) (g x) with hle | hge
      · rw [min_eq_left hle, max_eq_left (by linarith)]; ring
      · rw [min_eq_right hge, max_eq_right (by linarith)]; ring
    rw [hEq]
    exact hGPA_smul (-1) _ (hGPA_max (hGPA_smul (-1) f hf) (hGPA_smul (-1) g hg))

  have hGPA_vec : ∀ (X : Set R3) (cells_X : List PolyCell3) (f₀ f₁ f₂ : R3 → ℝ),
      IsPolyCellPartition X cells_X →
      IsGlobalPA f₀ → IsGlobalPA f₁ → IsGlobalPA f₂ →
      IsPiecewiseAffineMapOn X (fun x => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)) := by
    intro X cells_X f₀ f₁ f₂ hPX ⟨hf₀_c, cells₀, hP₀, hA₀⟩
      ⟨hf₁_c, cells₁, hP₁, hA₁⟩ ⟨hf₂_c, cells₂, hP₂, hA₂⟩
    have hCont : Continuous (fun x => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> dsimp [BraidClosure.mkR3]
      · exact hf₀_c
      · exact hf₁_c
      · exact hf₂_c
    obtain ⟨c_X0, hPX0, hSub0⟩ :=
      polycell_common_refinement cells_X cells₀ (Set.subset_univ X) hPX hP₀
    obtain ⟨c_X01, hPX01, hSub1⟩ :=
      polycell_common_refinement c_X0 cells₁ (Set.subset_univ X) hPX0 hP₁
    obtain ⟨c_all, hPall, hSub2⟩ :=
      polycell_common_refinement c_X01 cells₂ (Set.subset_univ X) hPX01 hP₂
    refine ⟨hCont.continuousOn, c_all, hPall, ?_⟩
    intro H hH
    obtain ⟨⟨H₀₁, hH₀₁, hS_all_01⟩, ⟨K₂, hK₂, hS₂⟩⟩ := hSub2 H hH
    obtain ⟨⟨H_x0, hH_x0, hS_01_0⟩, ⟨K₁, hK₁, hS₁_raw⟩⟩ := hSub1 H₀₁ hH₀₁
    obtain ⟨_, ⟨K₀, hK₀, hS₀_raw⟩⟩ := hSub0 H_x0 hH_x0
    have hS₁ : polyCellSet H ⊆ polyCellSet K₁ := hS_all_01.trans hS₁_raw
    have hS₀ : polyCellSet H ⊆ polyCellSet K₀ := (hS_all_01.trans hS_01_0).trans hS₀_raw
    obtain ⟨w₀, c₀, hw₀⟩ := hA₀ K₀ hK₀
    obtain ⟨w₁, c₁, hw₁⟩ := hA₁ K₁ hK₁
    obtain ⟨w₂, c₂, hw₂⟩ := hA₂ K₂ hK₂
    let L_H : R3 →ₗ[ℝ] R3 := {
      toFun := fun x => BraidClosure.mkR3 (inner ℝ w₀ x) (inner ℝ w₁ x) (inner ℝ w₂ x)
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp [BraidClosure.mkR3, inner_add_right]
      map_smul' := fun r x => by
        ext i
        fin_cases i <;> simp [BraidClosure.mkR3, inner_smul_right]
    }
    let A_H : R3 →ᵃ[ℝ] R3 := L_H.toAffineMap + AffineMap.const ℝ R3 (BraidClosure.mkR3 c₀ c₁ c₂)
    refine ⟨A_H, fun x hx => ?_⟩
    ext i
    fin_cases i <;>
      simp [A_H, L_H, BraidClosure.mkR3, hw₀ x (hS₀ hx), hw₁ x (hS₁ hx), hw₂ x (hS₂ hx)]

  have hGPA_const : ∀ c : ℝ, IsGlobalPA (fun _ => c) := by
    intro c
    simpa only [inner_zero_left, zero_add] using hGPA_aff 0 c

  have hGPA_abs : ∀ {f : R3 → ℝ}, IsGlobalPA f → IsGlobalPA (fun x => |f x|) := by
    intro f hf
    have hEq : (fun x : R3 => |f x|) = (fun x : R3 => max (f x) ((-1 : ℝ) * f x)) := by
      funext x
      rw [neg_one_mul]
      exact abs_eq_max_neg
    rw [hEq]
    exact hGPA_max hf (hGPA_smul (-1) f hf)

  have hGPA_coord : ∀ i : Fin 3, IsGlobalPA (fun x : R3 => x i) := by
    intro i
    fin_cases i
    · change IsGlobalPA (fun x : R3 => x 0)
      have hEq : (fun x : R3 => x 0) = (fun x : R3 => inner ℝ (BraidClosure.mkR3 1 0 0) x + 0) := by
        funext x
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp [BraidClosure.mkR3]
      rw [hEq]
      exact hGPA_aff (BraidClosure.mkR3 1 0 0) 0
    · change IsGlobalPA (fun x : R3 => x 1)
      have hEq : (fun x : R3 => x 1) = (fun x : R3 => inner ℝ (BraidClosure.mkR3 0 1 0) x + 0) := by
        funext x
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp [BraidClosure.mkR3]
      rw [hEq]
      exact hGPA_aff (BraidClosure.mkR3 0 1 0) 0
    · change IsGlobalPA (fun x : R3 => x 2)
      have hEq : (fun x : R3 => x 2) = (fun x : R3 => inner ℝ (BraidClosure.mkR3 0 0 1) x + 0) := by
        funext x
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp [BraidClosure.mkR3]
      rw [hEq]
      exact hGPA_aff (BraidClosure.mkR3 0 0 1) 0

  have hFoldMin : ∀ (h : R3 → R3 → ℝ) (p₀ : R3) (ps : List R3),
      (∀ p ∈ p₀ :: ps, IsGlobalPA (h p)) →
      let m : R3 → ℝ := ps.foldr (fun p acc x => min (h p x) (acc x)) (h p₀)
      IsGlobalPA m ∧
      (∀ x : R3, ∀ p ∈ p₀ :: ps, m x ≤ h p x) ∧
      (∀ x : R3, ∃ p ∈ p₀ :: ps, m x = h p x) := by
    intro h p₀ ps
    induction ps with
    | nil =>
      intro hh
      refine ⟨hh p₀ List.mem_cons_self, ?_, ?_⟩
      · intro x p hp
        rcases List.mem_singleton.mp hp with rfl
        exact le_rfl
      · intro x
        exact ⟨p₀, List.mem_cons_self, rfl⟩
    | cons p₁ tail ih =>
      intro hh
      have hh_sub : ∀ p ∈ p₀ :: tail, IsGlobalPA (h p) := by
        intro p hp
        rcases List.mem_cons.mp hp with hp_eq | htail
        · rw [hp_eq]
          exact hh p₀ List.mem_cons_self
        · exact hh p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htail))
      obtain ⟨hGPA_tl, hLe_tl, hEx_tl⟩ := ih hh_sub
      have hp₁_mem : p₁ ∈ p₀ :: p₁ :: tail := List.mem_cons_of_mem _ List.mem_cons_self
      refine ⟨hGPA_min (hh p₁ hp₁_mem) hGPA_tl, ?_, ?_⟩
      · intro x p hp
        change min (h p₁ x) (tail.foldr (fun q acc y => min (h q y) (acc y)) (h p₀) x) ≤ h p x
        rcases List.mem_cons.mp hp with hp_eq | hp_rest
        · rw [hp_eq]
          exact le_trans (min_le_right _ _) (hLe_tl x p₀ List.mem_cons_self)
        · rcases List.mem_cons.mp hp_rest with hp_eq₁ | hp_tl
          · rw [hp_eq₁]
            exact min_le_left _ _
          · exact le_trans (min_le_right _ _) (hLe_tl x p (List.mem_cons_of_mem _ hp_tl))
      · intro x
        let m_tl := tail.foldr (fun q acc y => min (h q y) (acc y)) (h p₀)
        change ∃ p ∈ p₀ :: p₁ :: tail, min (h p₁ x) (m_tl x) = h p x
        rcases min_choice (h p₁ x) (m_tl x) with hm₁ | hm₂
        · exact ⟨p₁, hp₁_mem, hm₁⟩
        · obtain ⟨p, hp, hp_eq⟩ := hEx_tl x
          have hp_full : p ∈ p₀ :: p₁ :: tail := by
            rcases List.mem_cons.mp hp with hp_eq₀ | htail
            · rw [hp_eq₀]
              exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htail)
          exact ⟨p, hp_full, hm₂.trans hp_eq⟩

  have hMcShane : ∀ (W : Set R3) (Φ : R3 → R3) (ε : ℝ),
      IsCompact W → ContinuousOn Φ W → 0 < ε →
      ∃ ψ₀ ψ₁ ψ₂ : R3 → ℝ,
        IsGlobalPA ψ₀ ∧ IsGlobalPA ψ₁ ∧ IsGlobalPA ψ₂ ∧
        ∀ y ∈ W, ∀ i : Fin 3,
          |(BraidClosure.mkR3 (ψ₀ y) (ψ₁ y) (ψ₂ y)) i - Φ y i| < ε := by
    intro W Φ ε hComp_W hCont_Φ hε
    have hCoordApprox : ∀ i : Fin 3,
        ∃ ψ : R3 → ℝ, IsGlobalPA ψ ∧ ∀ y ∈ W, |ψ y - Φ y i| < ε := by
      intro i
      have hCont_i : ContinuousOn (fun y : R3 => Φ y i) W :=
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp_continuousOn hCont_Φ
      obtain ⟨K, p₀, ps, _, hEst⟩ :=
        mcshane_compact_sup_cone_data W (fun y => Φ y i) ε hComp_W hCont_i hε
      let h_cone : R3 → R3 → ℝ := fun p x =>
        Φ p i + K * max (|x 0 - p 0|) (max (|x 1 - p 1|) (|x 2 - p 2|))
      have hGPA_cone : ∀ p : R3, IsGlobalPA (h_cone p) := by
        intro p
        have hd0 := hGPA_abs (hGPA_sub (hGPA_coord 0) (hGPA_const (p 0)))
        have hd1 := hGPA_abs (hGPA_sub (hGPA_coord 1) (hGPA_const (p 1)))
        have hd2 := hGPA_abs (hGPA_sub (hGPA_coord 2) (hGPA_const (p 2)))
        exact hGPA_add (hGPA_const (Φ p i))
          (hGPA_smul K _ (hGPA_max hd0 (hGPA_max hd1 hd2)))
      obtain ⟨hGPA_ψ, hLe_ψ, hEx_ψ⟩ := hFoldMin h_cone p₀ ps (fun p _ => hGPA_cone p)
      let ψ : R3 → ℝ := ps.foldr (fun p acc x => min (h_cone p x) (acc x)) (h_cone p₀)
      refine ⟨ψ, hGPA_ψ, fun y hyW => ?_⟩
      obtain ⟨⟨p_up, hp_up_mem, hp_up_lt⟩, hLo_all⟩ := hEst y hyW
      have h_upper : ψ y < Φ y i + ε :=
        lt_of_le_of_lt (hLe_ψ y p_up hp_up_mem) hp_up_lt
      obtain ⟨p_min, hp_min_mem, hp_min_eq⟩ := hEx_ψ y
      have h_lower : Φ y i - ε < ψ y := by
        have h := hLo_all p_min hp_min_mem
        change Φ y i - ε < h_cone p_min y at h
        dsimp only [ψ]
        linarith [hp_min_eq]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    obtain ⟨ψ₀, hGPA₀, hErr₀⟩ := hCoordApprox 0
    obtain ⟨ψ₁, hGPA₁, hErr₁⟩ := hCoordApprox 1
    obtain ⟨ψ₂, hGPA₂, hErr₂⟩ := hCoordApprox 2
    refine ⟨ψ₀, ψ₁, ψ₂, hGPA₀, hGPA₁, hGPA₂, ?_⟩
    intro y hyW i
    fin_cases i
    · simpa [BraidClosure.mkR3] using hErr₀ y hyW
    · simpa [BraidClosure.mkR3] using hErr₁ y hyW
    · simpa [BraidClosure.mkR3] using hErr₂ y hyW

  exact ⟨hGPA_aff, hGPA_smul,
    fun f g hf hg => ⟨hGPA_add hf hg, hGPA_sub hf hg, hGPA_max hf hg, hGPA_min hf hg⟩,
    hGPA_vec, hMcShane⟩

