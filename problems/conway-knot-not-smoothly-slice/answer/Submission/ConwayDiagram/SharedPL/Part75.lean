import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part74

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem miter_ribbon_small_eta_conforming_and_bdry : WindingEngineSpec →
    ∀ (P : List (ℝ × ℝ)) (pinchRoot : Bool)
      (ear_idx : List (Fin P.length × Fin P.length × Fin P.length)),
      IsSimplePoly2D P →
      ear_idx ≠ [] →
      PolyTriangulationData P 1 (ear_idx.map (eval2DTri P)) →
      IsConforming2DTriList (ear_idx.map (eval2DTri P)) →
      (∀ k : Fin P.length,
        let kn : Fin P.length := ⟨(k.val + 1) % P.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
        ∃ t ∈ ear_idx,
          (k = t.1 ∨ k = t.2.1 ∨ k = t.2.2) ∧
          (kn = t.1 ∨ kn = t.2.1 ∨ kn = t.2.2)) →
      (∀ u v : Fin P.length,
        u ≠ v →
        (∃! t : Fin P.length × Fin P.length × Fin P.length,
          t ∈ ear_idx ∧
          (u = t.1 ∨ u = t.2.1 ∨ u = t.2.2) ∧
          (v = t.1 ∨ v = t.2.1 ∨ v = t.2.2)) →
        v.val = (u.val + 1) % P.length ∨ u.val = (v.val + 1) % P.length) →
      ∃ η₁ : ℝ, 0 < η₁ ∧
        ∀ η ∈ Set.Ioo (0 : ℝ) η₁,
          let V_ext := pnes_extVerts P pinchRoot η
          let hSub : P.length ≤ (P ++ V_ext).length :=
            le_trans (Nat.le_add_right P.length V_ext.length) (le_of_eq (List.length_append).symm)
          let all_tris := ear_idx.map (castTriIdx hSub) ++ pnes_ribTris P pinchRoot η
          (P ++ V_ext).Nodup ∧
          (∀ t ∈ all_tris,
            (t.1.val < P.length ∧ (pinchRoot = false ∨ 0 < t.1.val)) ∨
            (t.2.1.val < P.length ∧ (pinchRoot = false ∨ 0 < t.2.1.val)) ∨
            (t.2.2.val < P.length ∧ (pinchRoot = false ∨ 0 < t.2.2.val))) ∧
          IsConforming2DTriList (all_tris.map (eval2DTri (P ++ V_ext))) ∧
          (∀ f : Fin (P ++ V_ext).length × Fin (P ++ V_ext).length,
            f.1 ≠ f.2 →
            (∃! t : Fin (P ++ V_ext).length × Fin (P ++ V_ext).length × Fin (P ++ V_ext).length,
              t ∈ all_tris ∧
              (f.1 = t.1 ∨ f.1 = t.2.1 ∨ f.1 = t.2.2) ∧
              (f.2 = t.1 ∨ f.2 = t.2.1 ∨ f.2 = t.2.2)) →
            (P.length ≤ f.1.val ∨ (pinchRoot = true ∧ f.1.val = 0)) ∧
            (P.length ≤ f.2.val ∨ (pinchRoot = true ∧ f.2.val = 0))) :=
by
  intro hWind P pinchRoot ear_idx hSimple hEarNe hPT hConfEar hPolyEdges hUniqEar
  classical
  let m : ℕ := P.length
  have hm : 3 ≤ m := hSimple.1
  have hm_pos : 0 < m := by omega
  let nxt : Fin m → Fin m := fun k => ⟨(k.val + 1) % m, Nat.mod_lt _ hm_pos⟩
  let prv : Fin m → Fin m := fun k => ⟨(k.val + m - 1) % m, Nat.mod_lt _ hm_pos⟩
  have hPrvVal : ∀ k : Fin m, (prv k).val = if k.val = 0 then m - 1 else k.val - 1 := by
    intro k
    dsimp only [prv]
    have hk : k.val < m := k.isLt
    split_ifs with h0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
    · have h1 : k.val + m - 1 = (k.val - 1) + m := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hNxtVal : ∀ k : Fin m, (nxt k).val = if k.val + 1 = m then 0 else k.val + 1 := by
    intro k
    dsimp only [nxt]
    have hk : k.val < m := k.isLt
    split_ifs with h1
    · rw [h1, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have hPrvNxt : ∀ k : Fin m, nxt (prv k) = k := by
    intro k
    ext
    have hpk := hPrvVal k
    rw [hNxtVal (prv k), hpk]
    have hk : k.val < m := k.isLt
    split_ifs <;> omega
  have hNxtPrv : ∀ k : Fin m, prv (nxt k) = k := by
    intro k
    ext
    have hk : k.val < m := k.isLt
    by_cases h1 : k.val + 1 = m
    · have hnk : (nxt k).val = 0 := by rw [hNxtVal k, if_pos h1]
      rw [hPrvVal (nxt k), hnk, if_pos rfl]
      omega
    · have hnk : (nxt k).val = k.val + 1 := by rw [hNxtVal k, if_neg h1]
      rw [hPrvVal (nxt k), hnk, if_neg (by omega)]
      omega
  have hNxtNe : ∀ k : Fin m, nxt k ≠ k := by
    intro k hEq
    have hv := congrArg Fin.val hEq
    rw [hNxtVal k] at hv
    have hk : k.val < m := k.isLt
    split_ifs at hv <;> omega
  have hPrvNe : ∀ k : Fin m, prv k ≠ k := by
    intro k hEq
    exact hNxtNe (prv k) (by rw [hPrvNxt k, hEq])
  have hPrvNeNxt : ∀ k : Fin m, prv k ≠ nxt k := by
    intro k hEq
    have hv := congrArg Fin.val hEq
    rw [hPrvVal k, hNxtVal k] at hv
    have hk : k.val < m := k.isLt
    split_ifs at hv <;> omega
  have hNxtInj : Function.Injective nxt := by
    intro a b hab
    calc a = prv (nxt a) := (hNxtPrv a).symm
      _ = prv (nxt b) := by rw [hab]
      _ = b := hNxtPrv b
  have hPrvPlus2 : ∀ k : Fin m, ((prv k).val + 2) % m = (nxt k).val := by
    intro k
    rw [hPrvVal k, hNxtVal k]
    have hk : k.val < m := k.isLt
    split_ifs with h0 h1
    · omega
    · have : m - 1 + 2 = 1 + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have : k.val - 1 + 2 = m := by omega
      rw [this, Nat.mod_self]
    · have : k.val - 1 + 2 = k.val + 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]

  
  have hPNodup : P.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    dsimp only at hij
    by_contra hne
    have hij_val : i.val ≠ j.val := fun h => hne (Fin.ext h)
    by_cases h1 : (i.val + 1) % m = j.val
    · have hj_eq : P[j.val]'j.isLt = P[(i.val + 1) % P.length]'(Nat.mod_lt _ hm_pos) := by
        congr 1; exact h1.symm
      exact hSimple.2.1 i (hij.trans hj_eq)
    · by_cases h2 : (j.val + 1) % m = i.val
      · have hi_eq : P[i.val]'i.isLt = P[(j.val + 1) % P.length]'(Nat.mod_lt _ hm_pos) := by
          congr 1; exact h2.symm
        exact hSimple.2.1 j (hij.symm.trans hi_eq)
      · have hDisj := hSimple.2.2.2 i j hij_val h1 h2
        have hmem1 : P[i.val]'i.isLt ∈
            segment ℝ (P[i.val]'i.isLt) (P[(i.val + 1) % P.length]'(Nat.mod_lt _ hm_pos)) :=
          left_mem_segment ℝ _ _
        have hmem2 : P[i.val]'i.isLt ∈
            segment ℝ (P[j.val]'j.isLt) (P[(j.val + 1) % P.length]'(Nat.mod_lt _ hm_pos)) := by
          rw [hij]
          exact left_mem_segment ℝ _ _
        exact Set.disjoint_left.mp hDisj hmem1 hmem2

  
  let uVec : Fin m → ℝ × ℝ := fun k => P[(nxt k).val]'(nxt k).isLt - P[k.val]'k.isLt
  let rLen : Fin m → ℝ := fun k => pnes_eucNorm2D (uVec k)
  let nVec : Fin m → ℝ × ℝ := fun k => pnes_outNormal P k
  let bVec : Fin m → ℝ × ℝ := fun k => pnes_bisector P k
  let σVal : Fin m → ℝ := fun k => ((bVec k).1 ^ 2 + (bVec k).2 ^ 2) / 2

  have hu_ne : ∀ k : Fin m, uVec k ≠ (0, 0) := by
    intro k h0
    have hEq : P[(nxt k).val]'(nxt k).isLt = P[k.val]'k.isLt := sub_eq_zero.mp h0
    exact hSimple.2.1 k hEq.symm

  have hu_sq_pos : ∀ k : Fin m, 0 < (uVec k).1 ^ 2 + (uVec k).2 ^ 2 := by
    intro k
    by_contra hle
    have h1 : (uVec k).1 = 0 := by nlinarith [sq_nonneg (uVec k).1, sq_nonneg (uVec k).2]
    have h2 : (uVec k).2 = 0 := by nlinarith [sq_nonneg (uVec k).1, sq_nonneg (uVec k).2]
    exact hu_ne k (Prod.ext h1 h2)

  have hr_pos : ∀ k : Fin m, 0 < rLen k :=
    fun k => Real.sqrt_pos.mpr (hu_sq_pos k)

  have hr_ne : ∀ k : Fin m, rLen k ≠ 0 :=
    fun k => ne_of_gt (hr_pos k)

  have hr_sq : ∀ k : Fin m, (rLen k) ^ 2 = (uVec k).1 ^ 2 + (uVec k).2 ^ 2 :=
    fun k => Real.sq_sqrt (le_of_lt (hu_sq_pos k))

  have hn_def : ∀ k : Fin m, nVec k = ((uVec k).2 / rLen k, -(uVec k).1 / rLen k) :=
    fun _ => rfl

  have hb_def : ∀ k : Fin m, bVec k = nVec (prv k) + nVec k :=
    fun _ => rfl

  have hn_sq : ∀ k : Fin m, (nVec k).1 ^ 2 + (nVec k).2 ^ 2 = 1 := by
    intro k
    rw [hn_def k]
    dsimp only
    have hne := hr_ne k
    field_simp [hne]
    linarith [hr_sq k]

  have hn_norm : ∀ k : Fin m, ‖nVec k‖ ≤ 1 := by
    intro k
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    have hsq := hn_sq k
    have h1 : |(nVec k).1| ≤ 1 := by
      have : |(nVec k).1| ^ 2 ≤ 1 := by rw [sq_abs]; nlinarith [sq_nonneg (nVec k).2]
      nlinarith [abs_nonneg (nVec k).1]
    have h2 : |(nVec k).2| ≤ 1 := by
      have : |(nVec k).2| ^ 2 ≤ 1 := by rw [sq_abs]; nlinarith [sq_nonneg (nVec k).1]
      nlinarith [abs_nonneg (nVec k).2]
    exact max_le h1 h2

  have hb_norm : ∀ k : Fin m, ‖bVec k‖ ≤ 2 := by
    intro k
    rw [hb_def k]
    calc ‖nVec (prv k) + nVec k‖ ≤ ‖nVec (prv k)‖ + ‖nVec k‖ := norm_add_le _ _
      _ ≤ 1 + 1 := add_le_add (hn_norm (prv k)) (hn_norm k)
      _ = 2 := by norm_num

  have hdot_un : ∀ k : Fin m, pnes_dot2D (uVec k) (nVec k) = 0 := by
    intro k
    rw [hn_def k]
    dsimp only [pnes_dot2D]
    ring

  have hdet_un : ∀ (k : Fin m) (w : ℝ × ℝ), det2D w (uVec k) = rLen k * pnes_dot2D w (nVec k) := by
    intro k w
    rw [hn_def k]
    dsimp only [det2D, pnes_dot2D]
    field_simp [hr_ne k]
    ring

  have hdet_nu : ∀ k : Fin m, det2D (nVec k) (uVec k) = rLen k := by
    intro k
    rw [hdet_un k (nVec k)]
    dsimp only [pnes_dot2D]
    linear_combination rLen k * hn_sq k

  have hb_ne : ∀ k : Fin m, bVec k ≠ (0, 0) := by
    intro k hb0
    rw [hb_def k, hn_def (prv k), hn_def k] at hb0
    have h1 : (uVec (prv k)).2 / rLen (prv k) + (uVec k).2 / rLen k = 0 := congrArg Prod.fst hb0
    have h2 : -(uVec (prv k)).1 / rLen (prv k) + (-(uVec k).1 / rLen k) = 0 := congrArg Prod.snd hb0
    let kp := prv k
    have hrk_pos : 0 < rLen k := hr_pos k
    have hrkp_pos : 0 < rLen kp := hr_pos kp
    let lam : ℝ := rLen k / rLen kp
    have hlam_pos : 0 < lam := div_pos hrk_pos hrkp_pos
    have huk1 : (uVec k).1 = -lam * (uVec kp).1 := by
      dsimp only [lam, kp] at *
      field_simp [ne_of_gt hrkp_pos, ne_of_gt hrk_pos] at h2 ⊢
      linarith
    have huk2 : (uVec k).2 = -lam * (uVec kp).2 := by
      dsimp only [lam, kp] at *
      field_simp [ne_of_gt hrkp_pos, ne_of_gt hrk_pos] at h1 ⊢
      linarith
    have hAdj := hSimple.2.2.1 kp
    have hIdx1 : (kp.val + 1) % P.length = k.val := congrArg Fin.val (hPrvNxt k)
    have hIdx2 : (kp.val + 2) % P.length = (nxt k).val := hPrvPlus2 k
    have hAdj' : segment ℝ (P[kp.val]'kp.isLt) (P[k.val]'k.isLt) ∩
        segment ℝ (P[k.val]'k.isLt) (P[(nxt k).val]'(nxt k).isLt) ⊆ {P[k.val]'k.isLt} := by
      intro z hz
      have he1 : P[(kp.val + 1) % P.length]'(Nat.mod_lt _ hm_pos) = P[k.val]'k.isLt := by
        congr 1
      have he2 : P[(kp.val + 2) % P.length]'(Nat.mod_lt _ hm_pos) = P[(nxt k).val]'(nxt k).isLt := by
        congr 1
      rw [← he1]
      apply hAdj
      rw [he1, he2]
      exact hz
    have hu_kp_def : uVec kp = P[k.val]'k.isLt - P[kp.val]'kp.isLt := by
      dsimp only [uVec, kp]
      rw [hPrvNxt k]
    rcases le_or_gt lam 1 with hle1 | hgt1
    · have hPnxt_eq : lam • (P[kp.val]'kp.isLt) + (1 - lam) • (P[k.val]'k.isLt) =
          P[(nxt k).val]'(nxt k).isLt := by
        have hc1 := congrArg Prod.fst hu_kp_def
        have hc2 := congrArg Prod.snd hu_kp_def
        dsimp only [uVec, Prod.fst_sub, Prod.snd_sub] at huk1 huk2 hc1 hc2
        ext <;> dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
          nlinarith
      have hmem1 : P[(nxt k).val]'(nxt k).isLt ∈ segment ℝ (P[kp.val]'kp.isLt) (P[k.val]'k.isLt) := by
        rw [segment_eq_image₂]
        exact ⟨(lam, 1 - lam), ⟨le_of_lt hlam_pos, by linarith, by ring⟩, hPnxt_eq⟩
      have hmem2 : P[(nxt k).val]'(nxt k).isLt ∈
          segment ℝ (P[k.val]'k.isLt) (P[(nxt k).val]'(nxt k).isLt) :=
        right_mem_segment ℝ _ _
      have hEq : P[(nxt k).val]'(nxt k).isLt = P[k.val]'k.isLt :=
        Set.mem_singleton_iff.mp (hAdj' ⟨hmem1, hmem2⟩)
      exact hSimple.2.1 k hEq.symm
    · let μ : ℝ := lam⁻¹
      have hμ_pos : 0 < μ := inv_pos.mpr hlam_pos
      have hμ_lt1 : μ < 1 := inv_lt_one_of_one_lt₀ hgt1
      have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
      have hPkp_eq : (1 - μ) • (P[k.val]'k.isLt) + μ • (P[(nxt k).val]'(nxt k).isLt) =
          P[kp.val]'kp.isLt := by
        have hc1 := congrArg Prod.fst hu_kp_def
        have hc2 := congrArg Prod.snd hu_kp_def
        dsimp only [uVec, Prod.fst_sub, Prod.snd_sub] at huk1 huk2 hc1 hc2
        ext
        · dsimp only [μ, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          field_simp [hlam_ne]
          nlinarith
        · dsimp only [μ, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          field_simp [hlam_ne]
          nlinarith
      have hmem1 : P[kp.val]'kp.isLt ∈ segment ℝ (P[kp.val]'kp.isLt) (P[k.val]'k.isLt) :=
        left_mem_segment ℝ _ _
      have hmem2 : P[kp.val]'kp.isLt ∈
          segment ℝ (P[k.val]'k.isLt) (P[(nxt k).val]'(nxt k).isLt) := by
        rw [segment_eq_image₂]
        exact ⟨(1 - μ, μ), ⟨by linarith, le_of_lt hμ_pos, by ring⟩, hPkp_eq⟩
      have hEq : P[kp.val]'kp.isLt = P[k.val]'k.isLt :=
        Set.mem_singleton_iff.mp (hAdj' ⟨hmem1, hmem2⟩)
      have hEq' : P[kp.val]'kp.isLt = P[(kp.val + 1) % P.length]'(Nat.mod_lt _ hm_pos) := by
        refine hEq.trans ?_
        congr 1
        exact hIdx1.symm
      exact hSimple.2.1 kp hEq'

  have hσ_pos : ∀ k : Fin m, 0 < σVal k := by
    intro k
    dsimp only [σVal]
    by_contra hle
    have h1 : (bVec k).1 = 0 := by nlinarith [sq_nonneg (bVec k).1, sq_nonneg (bVec k).2]
    have h2 : (bVec k).2 = 0 := by nlinarith [sq_nonneg (bVec k).1, sq_nonneg (bVec k).2]
    exact hb_ne k (Prod.ext h1 h2)

  have hdot_bn : ∀ k : Fin m,
      pnes_dot2D (bVec k) (nVec k) = σVal k ∧ pnes_dot2D (bVec k) (nVec (prv k)) = σVal k := by
    intro k
    dsimp only [σVal]
    rw [hb_def k]
    dsimp only [pnes_dot2D, Prod.fst_add, Prod.snd_add]
    constructor
    · linear_combination (hn_sq k - hn_sq (prv k)) / 2
    · linear_combination (hn_sq (prv k) - hn_sq k) / 2

  
  let S_neq : Finset (Fin m × Fin m) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  have hS_neq_ne : S_neq.Nonempty := by
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro h
    have hv : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  obtain ⟨p_min, hp_min_mem, hp_min_le⟩ :=
    Finset.exists_min_image S_neq (fun p => ‖P[p.1.val]'p.1.isLt - P[p.2.val]'p.2.isLt‖) hS_neq_ne
  let δ_vert : ℝ := ‖P[p_min.1.val]'p_min.1.isLt - P[p_min.2.val]'p_min.2.isLt‖
  have hδ_vert_pos : 0 < δ_vert := by
    have hne : p_min.1 ≠ p_min.2 := (Finset.mem_filter.mp hp_min_mem).2
    have hPne : P[p_min.1.val]'p_min.1.isLt ≠ P[p_min.2.val]'p_min.2.isLt := by
      intro hEq
      have hv := (hPNodup.getElem_inj_iff).mp hEq
      exact hne (Fin.ext hv)
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hPne)
  have hδ_vert_le : ∀ i j : Fin m, i ≠ j → δ_vert ≤ ‖P[i.val]'i.isLt - P[j.val]'j.isLt‖ :=
    fun i j hij => hp_min_le (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)

  let NonAdj : Fin m → Fin m → Prop := fun i j =>
    i.val ≠ j.val ∧ (i.val + 1) % m ≠ j.val ∧ (j.val + 1) % m ≠ i.val
  let edgeSeg : Fin m → Set (ℝ × ℝ) := fun i =>
    segment ℝ (P[i.val]'i.isLt) (P[(nxt i).val]'(nxt i).isLt)
  have hEdgeComp : ∀ i : Fin m, IsCompact (edgeSeg i) := by
    intro i
    dsimp only [edgeSeg]
    rw [← convexHull_pair]
    exact Set.Finite.isCompact_convexHull ℝ (by simp)
  have hPairEdgeSep : ∀ p : Fin m × Fin m,
      ∃ c : ℝ, 0 < c ∧
        (NonAdj p.1 p.2 → ∀ x ∈ edgeSeg p.1, ∀ y ∈ edgeSeg p.2, 5 * c ≤ ‖x - y‖) := by
    intro p
    by_cases hNA : NonAdj p.1 p.2
    · have hCompProd : IsCompact (edgeSeg p.1 ×ˢ edgeSeg p.2) :=
        (hEdgeComp p.1).prod (hEdgeComp p.2)
      have hNeProd : (edgeSeg p.1 ×ˢ edgeSeg p.2).Nonempty :=
        ⟨(P[p.1.val]'p.1.isLt, P[p.2.val]'p.2.isLt),
          left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
      have hContSub : ContinuousOn (fun q : (ℝ × ℝ) × (ℝ × ℝ) => ‖q.1 - q.2‖)
          (edgeSeg p.1 ×ˢ edgeSeg p.2) :=
        (continuous_fst.sub continuous_snd).norm.continuousOn
      obtain ⟨q₀, hq₀_mem, hq₀_min⟩ := hCompProd.exists_isMinOn hNeProd hContSub
      have hq₀_min' : ∀ q ∈ edgeSeg p.1 ×ˢ edgeSeg p.2, ‖q₀.1 - q₀.2‖ ≤ ‖q.1 - q.2‖ :=
        isMinOn_iff.mp hq₀_min
      have hDisj := hSimple.2.2.2 p.1 p.2 hNA.1 hNA.2.1 hNA.2.2
      have hq₀_ne : q₀.1 ≠ q₀.2 := by
        intro hEq
        exact Set.disjoint_left.mp hDisj hq₀_mem.1 (hEq ▸ hq₀_mem.2)
      have hd_pos : 0 < ‖q₀.1 - q₀.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hq₀_ne)
      refine ⟨‖q₀.1 - q₀.2‖ / 5, by linarith, ?_⟩
      intro _ x hx y hy
      have hle := hq₀_min' (x, y) ⟨hx, hy⟩
      linarith
    · exact ⟨1, zero_lt_one, fun h => absurd h hNA⟩
  let cPair : Fin m × Fin m → ℝ := fun p => Classical.choose (hPairEdgeSep p)
  have hcPair_spec : ∀ p : Fin m × Fin m,
      0 < cPair p ∧
        (NonAdj p.1 p.2 → ∀ x ∈ edgeSeg p.1, ∀ y ∈ edgeSeg p.2, 5 * cPair p ≤ ‖x - y‖) :=
    fun p => Classical.choose_spec (hPairEdgeSep p)
  obtain ⟨p_e, _, hp_e_min⟩ := Finset.exists_min_image Finset.univ cPair
    ⟨(⟨0, hm_pos⟩, ⟨0, hm_pos⟩), Finset.mem_univ _⟩
  let η_edge : ℝ := cPair p_e
  have hη_edge_pos : 0 < η_edge := (hcPair_spec p_e).1
  have hη_edge_sep : ∀ i j : Fin m, NonAdj i j →
      ∀ x ∈ edgeSeg i, ∀ y ∈ edgeSeg j, 5 * η_edge ≤ ‖x - y‖ := by
    intro i j hNA x hx y hy
    have h1 : η_edge ≤ cPair (i, j) := hp_e_min (i, j) (Finset.mem_univ _)
    have h2 := (hcPair_spec (i, j)).2 hNA x hx y hy
    linarith

  let ρVal : Fin m → ℝ := fun k =>
    min (rLen k * min (σVal k) (σVal (nxt k)) / (|det2D (bVec k) (bVec (nxt k))| + 1))
        (rLen (prv k) * σVal k / (|det2D (bVec k) (bVec (prv k))| + 1))
  have hρ_pos : ∀ k : Fin m, 0 < ρVal k := by
    intro k
    dsimp only [ρVal]
    refine lt_min ?_ ?_
    · exact div_pos (mul_pos (hr_pos k) (lt_min (hσ_pos k) (hσ_pos (nxt k)))) (by positivity)
    · exact div_pos (mul_pos (hr_pos (prv k)) (hσ_pos k)) (by positivity)
  obtain ⟨k_b, _, hk_b_min⟩ := Finset.exists_min_image Finset.univ ρVal ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
  let η_bis : ℝ := ρVal k_b
  have hη_bis_pos : 0 < η_bis := hρ_pos k_b
  have hη_bis_le : ∀ k : Fin m, η_bis ≤ ρVal k :=
    fun k => hk_b_min k (Finset.mem_univ _)

  let η₁ : ℝ := min (δ_vert / 8) (min η_edge η_bis)
  have hη₁_pos : 0 < η₁ :=
    lt_min (by linarith) (lt_min hη_edge_pos hη_bis_pos)

  refine ⟨η₁, hη₁_pos, ?_⟩
  intro η hη
  rcases hη with ⟨hη_pos, hη_lt⟩
  have hη_vert : η < δ_vert / 8 := lt_of_lt_of_le hη_lt (min_le_left _ _)
  have hη_edge_lt : η < η_edge :=
    lt_of_lt_of_le hη_lt (le_trans (min_le_right _ _) (min_le_left _ _))
  have hη_bis_lt : η < η_bis :=
    lt_of_lt_of_le hη_lt (le_trans (min_le_right _ _) (min_le_right _ _))
  have hη_ρ : ∀ k : Fin m, η < ρVal k :=
    fun k => lt_of_lt_of_le hη_bis_lt (hη_bis_le k)

  let pOut : Fin m → ℝ × ℝ := fun k => P[k.val]'k.isLt + η • bVec k
  have hpOut_norm_diff : ∀ k : Fin m, ‖pOut k - P[k.val]'k.isLt‖ ≤ 2 * η := by
    intro k
    dsimp only [pOut]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt hη_pos)]
    nlinarith [hb_norm k]

  have hpOut_inj : Function.Injective pOut := by
    intro k₁ k₂ hEq
    by_contra hne
    have hdiff : P[k₁.val]'k₁.isLt - P[k₂.val]'k₂.isLt = η • bVec k₂ - η • bVec k₁ := by
      dsimp only [pOut] at hEq
      ext
      · have h1 := congrArg Prod.fst hEq
        dsimp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h1
        dsimp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul]; linarith
      · have h2 := congrArg Prod.snd hEq
        dsimp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h2
        dsimp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul]; linarith
    have hlo : δ_vert ≤ ‖P[k₁.val]'k₁.isLt - P[k₂.val]'k₂.isLt‖ := hδ_vert_le k₁ k₂ hne
    have hhi : ‖η • bVec k₂ - η • bVec k₁‖ ≤ 4 * η := by
      calc ‖η • bVec k₂ - η • bVec k₁‖
          ≤ ‖η • bVec k₂‖ + ‖η • bVec k₁‖ := norm_sub_le _ _
        _ = η * ‖bVec k₂‖ + η * ‖bVec k₁‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (le_of_lt hη_pos)]
        _ ≤ η * 2 + η * 2 := by nlinarith [hb_norm k₁, hb_norm k₂]
        _ = 4 * η := by ring
    rw [hdiff] at hlo
    linarith

  have hpOut_ne_P : ∀ i k : Fin m, pOut k ≠ P[i.val]'i.isLt := by
    intro i k hEq
    by_cases hik : i = k
    · subst hik
      dsimp only [pOut] at hEq
      have hsmul : η • bVec i = (0, 0) := by
        ext
        · have h1 := congrArg Prod.fst hEq; dsimp only [Prod.fst_add] at h1; linarith
        · have h2 := congrArg Prod.snd hEq; dsimp only [Prod.snd_add] at h2; linarith
      rcases smul_eq_zero.mp hsmul with hη0 | hb0
      · linarith
      · exact hb_ne i hb0
    · have hdiff : P[i.val]'i.isLt - P[k.val]'k.isLt = η • bVec k := by
        dsimp only [pOut] at hEq
        ext
        · have h1 := congrArg Prod.fst hEq; dsimp only [Prod.fst_add, Prod.fst_sub] at h1 ⊢; linarith
        · have h2 := congrArg Prod.snd hEq; dsimp only [Prod.snd_add, Prod.snd_sub] at h2 ⊢; linarith
      have hlo : δ_vert ≤ ‖P[i.val]'i.isLt - P[k.val]'k.isLt‖ := hδ_vert_le i k hik
      have hhi : ‖η • bVec k‖ ≤ 2 * η := by
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt hη_pos)]
        nlinarith [hb_norm k]
      rw [hdiff] at hlo
      linarith

  let V_ext := pnes_extVerts P pinchRoot η
  have hSub : P.length ≤ (P ++ V_ext).length :=
    le_trans (Nat.le_add_right P.length V_ext.length) (le_of_eq (List.length_append).symm)
  let all_tris := ear_idx.map (castTriIdx hSub) ++ pnes_ribTris P pinchRoot η

  have hRawNodup : (List.ofFn pOut).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    simp only [List.getElem_ofFn] at hij
    exact Fin.ext (Fin.mk.inj (hpOut_inj hij))

  have hVextNodup : V_ext.Nodup := by
    dsimp only [V_ext, pnes_extVerts]
    change (if pinchRoot = true then (List.ofFn pOut).drop 1 else List.ofFn pOut).Nodup
    split_ifs with hpr
    · rw [List.nodup_iff_injective_getElem]
      intro i j hij
      simp only [List.getElem_drop, List.getElem_ofFn] at hij
      have hfeq := hpOut_inj hij
      have hv := congrArg Fin.val hfeq
      dsimp only at hv
      exact Fin.ext (by omega)
    · exact hRawNodup

  have hDisjPV : P.Disjoint V_ext := by
    intro x hxP hxV
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxP
    dsimp only [V_ext, pnes_extVerts] at hxV
    change P[i] ∈ (if pinchRoot = true then (List.ofFn pOut).drop 1 else List.ofFn pOut) at hxV
    have hxRaw : P[i] ∈ List.ofFn pOut := by
      split_ifs at hxV with hpr
      · exact List.mem_of_mem_drop hxV
      · exact hxV
    rw [List.mem_ofFn] at hxRaw
    rcases hxRaw with ⟨k, hk_eq⟩
    exact hpOut_ne_P ⟨i, hi⟩ k hk_eq

  have hNodupAll : (P ++ V_ext).Nodup := List.Nodup.append hPNodup hVextNodup hDisjPV

  
  have hBisIneq : ∀ k : Fin m,
      η * |det2D (bVec k) (bVec (nxt k))| < rLen k * σVal k ∧
      η * |det2D (bVec k) (bVec (nxt k))| < rLen k * σVal (nxt k) ∧
      η * |det2D (bVec k) (bVec (prv k))| < rLen (prv k) * σVal k := by
    intro k
    have hlt := hη_ρ k
    have hlt1 : η < rLen k * min (σVal k) (σVal (nxt k)) /
        (|det2D (bVec k) (bVec (nxt k))| + 1) :=
      lt_of_lt_of_le hlt (min_le_left _ _)
    have hlt2 : η < rLen (prv k) * σVal k / (|det2D (bVec k) (bVec (prv k))| + 1) :=
      lt_of_lt_of_le hlt (min_le_right _ _)
    have hmul1 : η * (|det2D (bVec k) (bVec (nxt k))| + 1) <
        rLen k * min (σVal k) (σVal (nxt k)) :=
      (lt_div_iff₀ (by positivity)).mp hlt1
    have hmul2 : η * (|det2D (bVec k) (bVec (prv k))| + 1) < rLen (prv k) * σVal k :=
      (lt_div_iff₀ (by positivity)).mp hlt2
    have hmin1 : rLen k * min (σVal k) (σVal (nxt k)) ≤ rLen k * σVal k :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (le_of_lt (hr_pos k))
    have hmin2 : rLen k * min (σVal k) (σVal (nxt k)) ≤ rLen k * σVal (nxt k) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt (hr_pos k))
    exact ⟨by linarith, by linarith, by linarith⟩

  
  let V2d : List (ℝ × ℝ) := P ++ V_ext
  have hGetIn : ∀ (k : Fin m) (hk : k.val < V2d.length), V2d[k.val]'hk = P[k.val]'k.isLt :=
    fun k _ => List.getElem_append_left k.isLt
  have hGetExtFalse : pinchRoot = false →
      ∀ (k : Fin m) (hk : m + k.val < V2d.length), V2d[m + k.val]'hk = pOut k := by
    intro hpr k hk
    have hge : P.length ≤ m + k.val := Nat.le_add_right m k.val
    dsimp only [V2d]
    rw [List.getElem_append_right hge]
    dsimp only [V_ext, pnes_extVerts]
    have hsub : m + k.val - P.length = k.val := by dsimp only [m]; omega
    simp only [hpr, Bool.false_eq_true, ↓reduceIte, List.getElem_ofFn, hsub]
    rfl
  have hGetExtTrue : pinchRoot = true →
      ∀ (r : ℕ) (hr : r < m - 1) (hk : m + r < V2d.length),
        V2d[m + r]'hk = pOut ⟨r + 1, by omega⟩ := by
    intro hpr r hr hk
    have hge : P.length ≤ m + r := Nat.le_add_right m r
    dsimp only [V2d]
    rw [List.getElem_append_right hge]
    dsimp only [V_ext, pnes_extVerts]
    have hsub : m + r - P.length = r := by dsimp only [m]; omega
    simp only [hpr, ↓reduceIte, List.getElem_drop, List.getElem_ofFn, hsub]
    have hfin : (⟨1 + r, by omega⟩ : Fin m) = ⟨r + 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    exact congrArg pOut hfin

  
  let cellBox : Fin m → Set (ℝ × ℝ) := fun k =>
    {P[k.val]'k.isLt, pOut k, P[(nxt k).val]'(nxt k).isLt, pOut (nxt k)}

  have hDetShapeA : ∀ k : Fin m,
      0 < det2D (pOut k - P[k.val]'k.isLt) (P[(nxt k).val]'(nxt k).isLt - P[k.val]'k.isLt) := by
    intro k
    have h1 : pOut k - P[k.val]'k.isLt = η • bVec k := add_sub_cancel_left _ _
    have h2 : P[(nxt k).val]'(nxt k).isLt - P[k.val]'k.isLt = uVec k := rfl
    rw [h1, h2]
    have hdet : det2D (η • bVec k) (uVec k) = η * det2D (bVec k) (uVec k) := by
      dsimp only [det2D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [hdet, hdet_un k (bVec k), (hdot_bn k).1]
    exact mul_pos hη_pos (mul_pos (hr_pos k) (hσ_pos k))

  have hDetShapeS0 : ∀ k : Fin m,
      0 < det2D (pOut (nxt k) - P[k.val]'k.isLt)
                (P[(nxt k).val]'(nxt k).isLt - P[k.val]'k.isLt) := by
    intro k
    have h1 : pOut (nxt k) - P[k.val]'k.isLt = uVec k + η • bVec (nxt k) := by
      dsimp only [pOut, uVec]
      ext <;> dsimp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> ring
    have h2 : P[(nxt k).val]'(nxt k).isLt - P[k.val]'k.isLt = uVec k := rfl
    rw [h1, h2]
    have hdet : det2D (uVec k + η • bVec (nxt k)) (uVec k) = η * det2D (bVec (nxt k)) (uVec k) := by
      dsimp only [det2D, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hdot_nxt : pnes_dot2D (bVec (nxt k)) (nVec k) = σVal (nxt k) := by
      have h := (hdot_bn (nxt k)).2
      rwa [hNxtPrv k] at h
    rw [hdet, hdet_un k (bVec (nxt k)), hdot_nxt]
    exact mul_pos hη_pos (mul_pos (hr_pos k) (hσ_pos (nxt k)))

  have hDetShapeB : ∀ k : Fin m,
      0 < det2D (pOut k - P[(nxt k).val]'(nxt k).isLt)
                (pOut (nxt k) - P[(nxt k).val]'(nxt k).isLt) := by
    intro k
    have h1 : pOut k - P[(nxt k).val]'(nxt k).isLt = -uVec k + η • bVec k := by
      dsimp only [pOut, uVec]
      ext <;> dsimp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.fst_neg, Prod.snd_neg] <;> ring
    have h2 : pOut (nxt k) - P[(nxt k).val]'(nxt k).isLt = η • bVec (nxt k) :=
      add_sub_cancel_left _ _
    rw [h1, h2]
    have hdet : det2D (-uVec k + η • bVec k) (η • bVec (nxt k)) =
        η * (det2D (bVec (nxt k)) (uVec k) + η * det2D (bVec k) (bVec (nxt k))) := by
      dsimp only [det2D, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hdot_nxt : pnes_dot2D (bVec (nxt k)) (nVec k) = σVal (nxt k) := by
      have h := (hdot_bn (nxt k)).2
      rwa [hNxtPrv k] at h
    rw [hdet, hdet_un k (bVec (nxt k)), hdot_nxt]
    have hineq := (hBisIneq k).2.1
    have habs : -(η * |det2D (bVec k) (bVec (nxt k))|) ≤ η * det2D (bVec k) (bVec (nxt k)) := by
      nlinarith [neg_abs_le (det2D (bVec k) (bVec (nxt k)))]
    exact mul_pos hη_pos (by linarith)

  
  let ribTris := pnes_ribTris P pinchRoot η
  let rib := ribTris.map (eval2DTri V2d)

  have hRibNe : rib ≠ [] := by
    dsimp only [rib, ribTris, pnes_ribTris]
    rw [dif_pos hm]
    split_ifs with hpr
    · intro hNil
      rw [List.map_eq_nil_iff, List.flatMap_eq_nil_iff] at hNil
      have h0 : (⟨0, hm_pos⟩ : Fin m) ∈ List.finRange m := List.mem_finRange _
      have hc := hNil ⟨0, hm_pos⟩ h0
      simp at hc
    · simp

  have hRibClass : ∀ R ∈ rib,
      ∃ k : Fin m,
        ({R.1, R.2.1, R.2.2} : Set (ℝ × ℝ)) ⊆ cellBox k ∧
        (∃ j : Fin m, R.2.1 = pOut j) ∧
        0 < det2D (R.2.1 - R.1) (R.2.2 - R.1) ∧
        (((pinchRoot = false ∨ 0 < k.val) ∧
            R = (P[k.val]'k.isLt, pOut k, P[(nxt k).val]'(nxt k).isLt)) ∨
         (k.val = 0 ∧ pinchRoot = true ∧
            R = (P[k.val]'k.isLt, pOut (nxt k), P[(nxt k).val]'(nxt k).isLt)) ∨
         ((pinchRoot = false ∨ 0 < k.val) ∧
            R = (P[(nxt k).val]'(nxt k).isLt, pOut k, pOut (nxt k)))) := by
    intro R hR
    rcases List.mem_map.mp hR with ⟨t, ht, rfl⟩
    dsimp only [ribTris, pnes_ribTris] at ht
    rw [dif_pos hm] at ht
    by_cases hpr : pinchRoot = false
    · rw [dif_pos hpr] at ht
      rcases List.mem_flatMap.mp ht with ⟨k, _, hpair⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
      rcases hpair with rfl | rfl
      · refine ⟨k, ?_, ⟨k, ?_⟩, ?_, Or.inl ⟨Or.inl hpr, ?_⟩⟩
        · dsimp only [eval2DTri, cellBox]
          rw [hGetIn k _, hGetExtFalse hpr k _, hGetIn (nxt k) _]
          rintro z (rfl | rfl | rfl) <;> simp
        · dsimp only [eval2DTri]; exact hGetExtFalse hpr k _
        · dsimp only [eval2DTri]
          rw [hGetIn k _, hGetExtFalse hpr k _, hGetIn (nxt k) _]
          exact hDetShapeA k
        · dsimp only [eval2DTri]
          rw [hGetIn k _, hGetExtFalse hpr k _, hGetIn (nxt k) _]
      · refine ⟨k, ?_, ⟨k, ?_⟩, ?_, Or.inr (Or.inr ⟨Or.inl hpr, ?_⟩)⟩
        · dsimp only [eval2DTri, cellBox]
          rw [hGetIn (nxt k) _, hGetExtFalse hpr k _, hGetExtFalse hpr (nxt k) _]
          rintro z (rfl | rfl | rfl) <;> simp
        · dsimp only [eval2DTri]; exact hGetExtFalse hpr k _
        · dsimp only [eval2DTri]
          rw [hGetIn (nxt k) _, hGetExtFalse hpr k _, hGetExtFalse hpr (nxt k) _]
          exact hDetShapeB k
        · dsimp only [eval2DTri]
          rw [hGetIn (nxt k) _, hGetExtFalse hpr k _, hGetExtFalse hpr (nxt k) _]
    · rw [dif_neg hpr] at ht
      have hpr_t : pinchRoot = true := Bool.eq_true_of_not_eq_false hpr
      have hV : V_ext.length = m - 1 := by simp [V_ext, pnes_extVerts, hpr_t, m]
      have hLen : V2d.length = m + (m - 1) := by simp [V2d, List.length_append, hV, m]
      rcases List.mem_append.mp ht with hLeft | hEnd
      · rcases List.mem_append.mp hLeft with hStart | hmid
        · 
          rw [List.mem_singleton] at hStart
          let k₀ : Fin m := ⟨0, hm_pos⟩
          have hnxt0 : nxt k₀ = ⟨1, by omega⟩ := by
            ext; rw [hNxtVal k₀]; dsimp only [k₀]; split_ifs <;> omega
          have heval : eval2DTri V2d t =
              (P[k₀.val]'k₀.isLt, pOut (nxt k₀), P[(nxt k₀).val]'(nxt k₀).isLt) := by
            rw [hStart]
            dsimp only [eval2DTri]
            have h0 : V2d[0]'(by omega) = P[k₀.val]'k₀.isLt := hGetIn k₀ _
            have h1 : V2d[P.length]'(by dsimp only [m] at hLen hm; omega) = pOut ⟨1, by omega⟩ := by
              simpa [m] using hGetExtTrue hpr_t 0 (by omega) (by omega)
            have h2 : V2d[1]'(by omega) = P[1]'(by omega) := hGetIn ⟨1, by omega⟩ _
            rw [h0, h1, h2, hnxt0]
          refine ⟨k₀, ?_, ⟨nxt k₀, by rw [heval]⟩, ?_, Or.inr (Or.inl ⟨rfl, hpr_t, heval⟩)⟩
          · rw [heval]; rintro z (rfl | rfl | rfl) <;> simp [cellBox]
          · rw [heval]; exact hDetShapeS0 k₀
        · 
          rcases List.mem_flatMap.mp hmid with ⟨r, _, hpair⟩
          let kr : Fin m := ⟨r.val + 1, by dsimp only [m]; omega⟩
          have hnxt_kr : nxt kr = ⟨r.val + 2, by dsimp only [m]; omega⟩ := by
            ext; rw [hNxtVal kr]; dsimp only [kr, m]; split_ifs <;> omega
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
          rcases hpair with hpairA | hpairB
          · have heval : eval2DTri V2d t =
                (P[kr.val]'kr.isLt, pOut kr, P[(nxt kr).val]'(nxt kr).isLt) := by
              rw [hpairA]
              dsimp only [eval2DTri]
              have hext1 : V2d[P.length + r.val]'(by dsimp only [m] at hLen; omega) = pOut kr := by
                simpa [m, kr] using hGetExtTrue hpr_t r.val (by dsimp only [m]; omega) (by omega)
              rw [hGetIn kr _, hext1, hGetIn ⟨r.val + 2, by dsimp only [m]; omega⟩ _, hnxt_kr]
            refine ⟨kr, ?_, ⟨kr, by rw [heval]⟩, ?_, Or.inl ⟨Or.inr (by dsimp [kr]; omega), heval⟩⟩
            · rw [heval]; rintro z (rfl | rfl | rfl) <;> simp [cellBox]
            · rw [heval]; exact hDetShapeA kr
          · have heval : eval2DTri V2d t =
                (P[(nxt kr).val]'(nxt kr).isLt, pOut kr, pOut (nxt kr)) := by
              rw [hpairB]
              dsimp only [eval2DTri]
              have hext1 : V2d[P.length + r.val]'(by dsimp only [m] at hLen; omega) = pOut kr := by
                simpa [m, kr] using hGetExtTrue hpr_t r.val (by dsimp only [m]; omega) (by omega)
              have hm1 : P.length + r.val + 1 = m + (r.val + 1) := by dsimp only [m]; omega
              have hext2 : V2d[P.length + r.val + 1]'(by dsimp only [m] at hLen; omega) =
                  pOut ⟨r.val + 2, by dsimp only [m]; omega⟩ := by
                have h := hGetExtTrue hpr_t (r.val + 1) (by dsimp only [m]; omega) (by omega)
                simpa only [hm1] using h
              rw [hGetIn ⟨r.val + 2, by dsimp only [m]; omega⟩ _, hext1, hext2, hnxt_kr]
            refine ⟨kr, ?_, ⟨kr, by rw [heval]⟩, ?_,
              Or.inr (Or.inr ⟨Or.inr (by dsimp [kr]; omega), heval⟩)⟩
            · rw [heval]; rintro z (rfl | rfl | rfl) <;> simp [cellBox]
            · rw [heval]; exact hDetShapeB kr
      · 
        rw [List.mem_singleton] at hEnd
        let km : Fin m := ⟨m - 1, by omega⟩
        have hnxt_km : nxt km = ⟨0, hm_pos⟩ := by
          ext; rw [hNxtVal km]; dsimp only [km]; split_ifs <;> omega
        have heval : eval2DTri V2d t =
            (P[km.val]'km.isLt, pOut km, P[(nxt km).val]'(nxt km).isLt) := by
          rw [hEnd]
          dsimp only [eval2DTri]
          have hin1 : V2d[P.length - 1]'(by dsimp only [m] at hLen hm; omega) = P[km.val]'km.isLt :=
            hGetIn km _
          have hext : V2d[P.length + (P.length - 2)]'(by dsimp only [m] at hLen hm; omega) = pOut km := by
            have h := hGetExtTrue hpr_t (m - 2) (by omega) (by omega)
            have hidx : (⟨m - 2 + 1, by omega⟩ : Fin m) = km := Fin.ext (by dsimp [km]; omega)
            rw [hidx] at h
            exact h
          rw [hin1, hext, hGetIn ⟨0, hm_pos⟩ _, hnxt_km]
        refine ⟨km, ?_, ⟨km, by rw [heval]⟩, ?_, Or.inl ⟨Or.inr (by dsimp [km]; omega), heval⟩⟩
        · rw [heval]; rintro z (rfl | rfl | rfl) <;> simp [cellBox]
        · rw [heval]; exact hDetShapeA km

  
  have hTriBary2D : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (x : ℝ × ℝ),
      x ∈ triHull2D t ↔
        ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
          x = α₀ • t.1 + α₁ • t.2.1 + α₂ • t.2.2 := by
    intro t x
    let B : Set (ℝ × ℝ) := {z | ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧
      α₀ + α₁ + α₂ = 1 ∧ z = α₀ • t.1 + α₁ • t.2.1 + α₂ • t.2.2}
    have hSub : ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) ⊆ B := by
      rintro v (rfl | rfl | rfl)
      · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩
    have hConvB : Convex ℝ B := by
      rintro p ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, ha, rfl⟩
             q ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hb, rfl⟩ u v hu hv huv
      refine ⟨u * a₀ + v * b₀, u * a₁ + v * b₁, u * a₂ + v * b₂,
        by positivity, by positivity, by positivity, ?_, ?_⟩
      · linear_combination u * ha + v * hb + huv
      · ext <;> dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    constructor
    · exact fun hx => convexHull_min hSub hConvB hx
    · rintro ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hsum, rfl⟩
      have hConvH : Convex ℝ (triHull2D t) := convex_convexHull ℝ _
      have hv0 : t.1 ∈ triHull2D t := subset_convexHull ℝ _ (by simp)
      have hv1 : t.2.1 ∈ triHull2D t := subset_convexHull ℝ _ (by simp)
      have hv2 : t.2.2 ∈ triHull2D t := subset_convexHull ℝ _ (by simp)
      by_cases h12 : α₁ + α₂ = 0
      · have h1 : α₁ = 0 := by linarith
        have h2 : α₂ = 0 := by linarith
        have h0 : α₀ = 1 := by linarith
        rw [h0, h1, h2]; simpa using hv0
      · have hpos : 0 < α₁ + α₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
        have hne : α₁ + α₂ ≠ 0 := ne_of_gt hpos
        let q : ℝ × ℝ := (α₁ / (α₁ + α₂)) • t.2.1 + (α₂ / (α₁ + α₂)) • t.2.2
        have hq : q ∈ triHull2D t :=
          hConvH hv1 hv2 (div_nonneg hα₁ (le_of_lt hpos)) (div_nonneg hα₂ (le_of_lt hpos))
            (by field_simp [hne])
        have heq : α₀ • t.1 + α₁ • t.2.1 + α₂ • t.2.2 = α₀ • t.1 + (α₁ + α₂) • q := by
          dsimp only [q]
          ext <;> dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
            field_simp [hne] <;> ring
        rw [heq]
        exact hConvH hv0 hq hα₀ (le_of_lt hpos) (by linarith)

  have hZeroFaceHull : ∀ (f : ℝ × ℝ → ℝ)
      (hf : ∀ (x y : ℝ × ℝ) (a b : ℝ), a + b = 1 → f (a • x + b • y) = a * f x + b * f y)
      (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      ((0 ≤ f t.1 ∧ 0 ≤ f t.2.1 ∧ 0 ≤ f t.2.2) ∨ (f t.1 ≤ 0 ∧ f t.2.1 ≤ 0 ∧ f t.2.2 ≤ 0)) →
      ∀ x ∈ triHull2D t,
        ((0 ≤ f t.1 ∧ 0 ≤ f t.2.1 ∧ 0 ≤ f t.2.2 → 0 ≤ f x) ∧
         (f t.1 ≤ 0 ∧ f t.2.1 ≤ 0 ∧ f t.2.2 ≤ 0 → f x ≤ 0) ∧
         (f x = 0 → x ∈ convexHull ℝ {v ∈ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) | f v = 0})) := by
    intro f hf t hsign x hx
    obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hsum, rfl⟩ := (hTriBary2D t x).mp hx
    have hf3 : f (α₀ • t.1 + α₁ • t.2.1 + α₂ • t.2.2) = α₀ * f t.1 + α₁ * f t.2.1 + α₂ * f t.2.2 := by
      by_cases h12 : α₁ + α₂ = 0
      · have h1 : α₁ = 0 := by linarith
        have h2 : α₂ = 0 := by linarith
        have h0 : α₀ = 1 := by linarith
        rw [h0, h1, h2]; simp
      · have hne : α₁ + α₂ ≠ 0 := h12
        let q : ℝ × ℝ := (α₁ / (α₁ + α₂)) • t.2.1 + (α₂ / (α₁ + α₂)) • t.2.2
        have hfq : f q = (α₁ / (α₁ + α₂)) * f t.2.1 + (α₂ / (α₁ + α₂)) * f t.2.2 :=
          hf t.2.1 t.2.2 _ _ (by field_simp [hne])
        have heq : α₀ • t.1 + α₁ • t.2.1 + α₂ • t.2.2 = α₀ • t.1 + (α₁ + α₂) • q := by
          dsimp only [q]
          ext <;> dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
            field_simp [hne] <;> ring
        rw [heq, hf t.1 q α₀ (α₁ + α₂) (by linarith), hfq]
        field_simp [hne]
        ring
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨hp0, hp1, hp2⟩; rw [hf3]; nlinarith
    · rintro ⟨hn0, hn1, hn2⟩; rw [hf3]; nlinarith
    · intro hfx0
      rw [hf3] at hfx0
      have hvan : (α₀ = 0 ∨ f t.1 = 0) ∧ (α₁ = 0 ∨ f t.2.1 = 0) ∧ (α₂ = 0 ∨ f t.2.2 = 0) := by
        rcases hsign with ⟨s0, s1, s2⟩ | ⟨s0, s1, s2⟩
        · have p0 : 0 ≤ α₀ * f t.1 := mul_nonneg hα₀ s0
          have p1 : 0 ≤ α₁ * f t.2.1 := mul_nonneg hα₁ s1
          have p2 : 0 ≤ α₂ * f t.2.2 := mul_nonneg hα₂ s2
          exact ⟨mul_eq_zero.mp (by linarith), mul_eq_zero.mp (by linarith), mul_eq_zero.mp (by linarith)⟩
        · have p0 : α₀ * f t.1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα₀ s0
          have p1 : α₁ * f t.2.1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα₁ s1
          have p2 : α₂ * f t.2.2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα₂ s2
          exact ⟨mul_eq_zero.mp (by linarith), mul_eq_zero.mp (by linarith), mul_eq_zero.mp (by linarith)⟩
      let Z : Set (ℝ × ℝ) := {v ∈ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) | f v = 0}
      have hConvZ : Convex ℝ (convexHull ℝ Z) := convex_convexHull ℝ Z
      rcases hvan with ⟨h0 | hf0, h1 | hf1, h2 | hf2⟩
      · linarith
      · have ha2 : α₂ = 1 := by linarith
        rw [h0, h1, ha2, zero_smul, zero_smul, add_zero, zero_add, one_smul]
        exact subset_convexHull ℝ Z ⟨by simp, hf2⟩
      · have ha1 : α₁ = 1 := by linarith
        rw [h0, ha1, h2, zero_smul, one_smul, zero_smul, zero_add, add_zero]
        exact subset_convexHull ℝ Z ⟨by simp, hf1⟩
      · rw [h0, zero_smul, zero_add]
        exact hConvZ (subset_convexHull ℝ Z ⟨by simp, hf1⟩)
          (subset_convexHull ℝ Z ⟨by simp, hf2⟩) hα₁ hα₂ (by linarith)
      · have ha0 : α₀ = 1 := by linarith
        rw [ha0, h1, h2, one_smul, zero_smul, zero_smul, add_zero, add_zero]
        exact subset_convexHull ℝ Z ⟨by simp, hf0⟩
      · rw [h1, zero_smul, add_zero]
        exact hConvZ (subset_convexHull ℝ Z ⟨by simp, hf0⟩)
          (subset_convexHull ℝ Z ⟨by simp, hf2⟩) hα₀ hα₂ (by linarith)
      · rw [h2, zero_smul, add_zero]
        exact hConvZ (subset_convexHull ℝ Z ⟨by simp, hf0⟩)
          (subset_convexHull ℝ Z ⟨by simp, hf1⟩) hα₀ hα₁ (by linarith)
      · refine convexHull_mono ?_ hx
        rintro v (rfl | rfl | rfl)
        · exact ⟨by simp, hf0⟩
        · exact ⟨by simp, hf1⟩
        · exact ⟨by simp, hf2⟩

  have hPairSubHullInter : ∀ {p q : ℝ × ℝ} (hpq : p ≠ q) (Z₁ Z₂ : Set (ℝ × ℝ)),
      Z₁ ⊆ ({p, q} : Set (ℝ × ℝ)) → Z₂ ⊆ ({p, q} : Set (ℝ × ℝ)) →
      convexHull ℝ Z₁ ∩ convexHull ℝ Z₂ ⊆ convexHull ℝ (Z₁ ∩ Z₂) := by
    intro p q hpq Z₁ Z₂ hZ₁ hZ₂ x ⟨hx1, hx2⟩
    have hCases : ∀ Z : Set (ℝ × ℝ), Z ⊆ ({p, q} : Set (ℝ × ℝ)) →
        Z = ∅ ∨ Z = {p} ∨ Z = {q} ∨ Z = {p, q} := by
      intro Z hZ
      by_cases hp : p ∈ Z <;> by_cases hq : q ∈ Z
      · right; right; right
        apply Set.Subset.antisymm hZ
        rintro z (rfl | rfl) <;> assumption
      · right; left
        apply Set.Subset.antisymm
        · intro z hz
          rcases hZ hz with rfl | rfl
          · rfl
          · exact absurd hz hq
        · rintro z rfl; exact hp
      · right; right; left
        apply Set.Subset.antisymm
        · intro z hz
          rcases hZ hz with rfl | rfl
          · exact absurd hz hp
          · rfl
        · rintro z rfl; exact hq
      · left
        rw [Set.eq_empty_iff_forall_notMem]
        intro z hz
        rcases hZ hz with rfl | rfl <;> contradiction
    rcases hCases Z₁ hZ₁ with rfl | rfl | rfl | rfl <;>
      rcases hCases Z₂ hZ₂ with rfl | rfl | rfl | rfl
    · simp at hx1
    · simp at hx1
    · simp at hx1
    · simp at hx1
    · simp at hx2
    · simpa using hx1
    · rw [convexHull_singleton] at hx1 hx2
      exact absurd (hx1.symm.trans hx2) hpq
    · have hEq : ({p} : Set (ℝ × ℝ)) ∩ {p, q} = {p} := by ext z; simp
      rw [hEq]; exact hx1
    · simp at hx2
    · rw [convexHull_singleton] at hx1 hx2
      exact absurd (hx2.symm.trans hx1) hpq
    · simpa using hx1
    · have hEq : ({q} : Set (ℝ × ℝ)) ∩ {p, q} = {q} := by ext z; simp
      rw [hEq]; exact hx1
    · simp at hx2
    · have hEq : ({p, q} : Set (ℝ × ℝ)) ∩ {p} = {p} := by ext z; simp
      rw [hEq]; exact hx2
    · have hEq : ({p, q} : Set (ℝ × ℝ)) ∩ {q} = {q} := by ext z; simp
      rw [hEq]; exact hx2
    · simpa using hx1

  
  have hNearEdge : ∀ (k : Fin m) (R : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      ({R.1, R.2.1, R.2.2} : Set (ℝ × ℝ)) ⊆ cellBox k →
      ∀ x ∈ triHull2D R, ∃ z ∈ edgeSeg k, ‖x - z‖ ≤ 2 * η := by
    intro k R hSubR x hx
    have hVertBase : ∀ v ∈ cellBox k, ∃ zv ∈ edgeSeg k, ‖v - zv‖ ≤ 2 * η := by
      rintro v (rfl | rfl | rfl | rfl)
      · exact ⟨P[k.val]'k.isLt, left_mem_segment ℝ _ _, by simp; positivity⟩
      · exact ⟨P[k.val]'k.isLt, left_mem_segment ℝ _ _, hpOut_norm_diff k⟩
      · exact ⟨P[(nxt k).val]'(nxt k).isLt, right_mem_segment ℝ _ _, by simp; positivity⟩
      · exact ⟨P[(nxt k).val]'(nxt k).isLt, right_mem_segment ℝ _ _, hpOut_norm_diff (nxt k)⟩
    obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hsum, rfl⟩ := (hTriBary2D R x).mp hx
    obtain ⟨z₀, hz₀, hd₀⟩ := hVertBase R.1 (hSubR (by simp))
    obtain ⟨z₁, hz₁, hd₁⟩ := hVertBase R.2.1 (hSubR (by simp))
    obtain ⟨z₂, hz₂, hd₂⟩ := hVertBase R.2.2 (hSubR (by simp))
    have hConvSeg : Convex ℝ (edgeSeg k) := convex_segment _ _
    let z : ℝ × ℝ := α₀ • z₀ + α₁ • z₁ + α₂ • z₂
    have hz_mem : z ∈ edgeSeg k := by
      by_cases h12 : α₁ + α₂ = 0
      · have h1 : α₁ = 0 := by linarith
        have h2 : α₂ = 0 := by linarith
        have h0 : α₀ = 1 := by linarith
        dsimp only [z]; rw [h0, h1, h2]; simpa using hz₀
      · have hpos : 0 < α₁ + α₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
        have hne : α₁ + α₂ ≠ 0 := ne_of_gt hpos
        let q : ℝ × ℝ := (α₁ / (α₁ + α₂)) • z₁ + (α₂ / (α₁ + α₂)) • z₂
        have hq : q ∈ edgeSeg k :=
          hConvSeg hz₁ hz₂ (div_nonneg hα₁ (le_of_lt hpos)) (div_nonneg hα₂ (le_of_lt hpos))
            (by field_simp [hne])
        have heq : z = α₀ • z₀ + (α₁ + α₂) • q := by
          dsimp only [z, q]
          ext <;> dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
            field_simp [hne] <;> ring
        rw [heq]
        exact hConvSeg hz₀ hq hα₀ (le_of_lt hpos) (by linarith)
    refine ⟨z, hz_mem, ?_⟩
    have hdiff : (α₀ • R.1 + α₁ • R.2.1 + α₂ • R.2.2) - z =
        α₀ • (R.1 - z₀) + α₁ • (R.2.1 - z₁) + α₂ • (R.2.2 - z₂) := by
      dsimp only [z]
      ext <;> dsimp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    rw [hdiff]
    calc ‖α₀ • (R.1 - z₀) + α₁ • (R.2.1 - z₁) + α₂ • (R.2.2 - z₂)‖
        ≤ ‖α₀ • (R.1 - z₀) + α₁ • (R.2.1 - z₁)‖ + ‖α₂ • (R.2.2 - z₂)‖ := norm_add_le _ _
      _ ≤ ‖α₀ • (R.1 - z₀)‖ + ‖α₁ • (R.2.1 - z₁)‖ + ‖α₂ • (R.2.2 - z₂)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ = α₀ * ‖R.1 - z₀‖ + α₁ * ‖R.2.1 - z₁‖ + α₂ * ‖R.2.2 - z₂‖ := by
          rw [norm_smul, norm_smul, norm_smul,
            Real.norm_of_nonneg hα₀, Real.norm_of_nonneg hα₁, Real.norm_of_nonneg hα₂]
      _ ≤ α₀ * (2 * η) + α₁ * (2 * η) + α₂ * (2 * η) := by nlinarith
      _ = 2 * η := by linear_combination (2 * η) * hsum

  
  let L_fn : Fin m → ℝ × ℝ → ℝ := fun j x => det2D (bVec j) (x - P[j.val]'j.isLt)
  let M_fn : Fin m → ℝ × ℝ → ℝ := fun k x =>
    det2D (pOut k - P[(nxt k).val]'(nxt k).isLt) (x - P[(nxt k).val]'(nxt k).isLt)
  let H_fn : Fin m → ℝ × ℝ → ℝ := fun k x => pnes_dot2D (x - P[k.val]'k.isLt) (nVec k)

  have hL_aff : ∀ (j : Fin m) (x y : ℝ × ℝ) (a b : ℝ), a + b = 1 →
      L_fn j (a • x + b • y) = a * L_fn j x + b * L_fn j y := by
    intro j x y a b hab
    have ha1 : a = 1 - b := by linarith
    rw [ha1]
    dsimp only [L_fn, det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

  have hM_aff : ∀ (k : Fin m) (x y : ℝ × ℝ) (a b : ℝ), a + b = 1 →
      M_fn k (a • x + b • y) = a * M_fn k x + b * M_fn k y := by
    intro k x y a b hab
    have ha1 : a = 1 - b := by linarith
    rw [ha1]
    let p0 := P[(nxt k).val]'(nxt k).isLt
    let d0 := pOut k - p0
    change det2D d0 (((1 - b) • x + b • y) - p0) = (1 - b) * det2D d0 (x - p0) + b * det2D d0 (y - p0)
    dsimp only [det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

  have hH_aff : ∀ (k : Fin m) (x y : ℝ × ℝ) (a b : ℝ), a + b = 1 →
      H_fn k (a • x + b • y) = a * H_fn k x + b * H_fn k y := by
    intro k x y a b hab
    have ha1 : a = 1 - b := by linarith
    rw [ha1]
    dsimp only [H_fn, pnes_dot2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

  have hL_signs : ∀ j : Fin m,
      L_fn j (P[j.val]'j.isLt) = 0 ∧
      L_fn j (pOut j) = 0 ∧
      0 < L_fn j (P[(nxt j).val]'(nxt j).isLt) ∧
      0 < L_fn j (pOut (nxt j)) ∧
      L_fn j (P[(prv j).val]'(prv j).isLt) < 0 ∧
      L_fn j (pOut (prv j)) < 0 := by
    intro j
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [L_fn, det2D]; simp
    · dsimp only [L_fn, pOut]
      rw [add_sub_cancel_left]
      dsimp only [det2D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    · dsimp only [L_fn]
      change 0 < det2D (bVec j) (uVec j)
      rw [hdet_un j (bVec j), (hdot_bn j).1]
      exact mul_pos (hr_pos j) (hσ_pos j)
    · dsimp only [L_fn]
      have hdiff : pOut (nxt j) - P[j.val]'j.isLt = uVec j + η • bVec (nxt j) := by
        dsimp only [pOut, uVec]
        ext <;> dsimp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> ring
      rw [hdiff]
      have hdet : det2D (bVec j) (uVec j + η • bVec (nxt j)) =
          det2D (bVec j) (uVec j) + η * det2D (bVec j) (bVec (nxt j)) := by
        dsimp only [det2D, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [hdet, hdet_un j (bVec j), (hdot_bn j).1]
      have hineq := (hBisIneq j).1
      have habs : -(η * |det2D (bVec j) (bVec (nxt j))|) ≤ η * det2D (bVec j) (bVec (nxt j)) := by
        nlinarith [neg_abs_le (det2D (bVec j) (bVec (nxt j)))]
      linarith
    · dsimp only [L_fn]
      have hdiff : P[(prv j).val]'(prv j).isLt - P[j.val]'j.isLt = -uVec (prv j) := by
        dsimp only [uVec]; rw [hPrvNxt j]
        ext <;> dsimp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg] <;> ring
      rw [hdiff]
      have hdet : det2D (bVec j) (-uVec (prv j)) = -det2D (bVec j) (uVec (prv j)) := by
        dsimp only [det2D, Prod.fst_neg, Prod.snd_neg]; ring
      rw [hdet, hdet_un (prv j) (bVec j), (hdot_bn j).2]
      linarith [mul_pos (hr_pos (prv j)) (hσ_pos j)]
    · dsimp only [L_fn]
      have hdiff : pOut (prv j) - P[j.val]'j.isLt = -uVec (prv j) + η • bVec (prv j) := by
        dsimp only [pOut, uVec]; rw [hPrvNxt j]
        ext <;> dsimp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.fst_neg, Prod.snd_neg] <;> ring
      rw [hdiff]
      have hdet : det2D (bVec j) (-uVec (prv j) + η • bVec (prv j)) =
          -det2D (bVec j) (uVec (prv j)) + η * det2D (bVec j) (bVec (prv j)) := by
        dsimp only [det2D, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [hdet, hdet_un (prv j) (bVec j), (hdot_bn j).2]
      have hineq := (hBisIneq j).2.2
      have habs : η * det2D (bVec j) (bVec (prv j)) ≤ η * |det2D (bVec j) (bVec (prv j))| := by
        nlinarith [le_abs_self (det2D (bVec j) (bVec (prv j)))]
      linarith

  have hH_signs : ∀ k : Fin m,
      H_fn k (P[k.val]'k.isLt) = 0 ∧
      H_fn k (P[(nxt k).val]'(nxt k).isLt) = 0 ∧
      0 < H_fn k (pOut k) ∧
      0 < H_fn k (pOut (nxt k)) := by
    intro k
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [H_fn, pnes_dot2D]; simp
    · dsimp only [H_fn]; exact hdot_un k
    · dsimp only [H_fn, pOut]
      rw [add_sub_cancel_left]
      have hd : pnes_dot2D (η • bVec k) (nVec k) = η * pnes_dot2D (bVec k) (nVec k) := by
        dsimp only [pnes_dot2D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [hd, (hdot_bn k).1]
      exact mul_pos hη_pos (hσ_pos k)
    · dsimp only [H_fn]
      have hdiff : pOut (nxt k) - P[k.val]'k.isLt = uVec k + η • bVec (nxt k) := by
        dsimp only [pOut, uVec]
        ext <;> dsimp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> ring
      rw [hdiff]
      have hd : pnes_dot2D (uVec k + η • bVec (nxt k)) (nVec k) =
          pnes_dot2D (uVec k) (nVec k) + η * pnes_dot2D (bVec (nxt k)) (nVec k) := by
        dsimp only [pnes_dot2D, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      have hdot_nxt : pnes_dot2D (bVec (nxt k)) (nVec k) = σVal (nxt k) := by
        have h := (hdot_bn (nxt k)).2
        rwa [hNxtPrv k] at h
      rw [hd, hdot_un k, zero_add, hdot_nxt]
      exact mul_pos hη_pos (hσ_pos (nxt k))

  
  have hCellBoxInterAdj : ∀ j : Fin m,
      cellBox (prv j) ∩ cellBox j = {P[j.val]'j.isLt, pOut j} := by
    intro j
    have hpn : nxt (prv j) = j := hPrvNxt j
    have hne_pj : prv j ≠ j := hPrvNe j
    have hne_pn : prv j ≠ nxt j := hPrvNeNxt j
    have hne_jn : j ≠ nxt j := (hNxtNe j).symm
    apply Set.Subset.antisymm
    · rintro z ⟨hz1, hz2⟩
      dsimp only [cellBox] at hz1 hz2
      rw [hpn] at hz1
      rcases hz1 with rfl | rfl | h1 | h1
      · rcases hz2 with h2 | h2 | h2 | h2
        · exact absurd (Fin.ext ((hPNodup.getElem_inj_iff).mp h2)) hne_pj
        · exact absurd h2.symm (hpOut_ne_P (prv j) j)
        · exact absurd (Fin.ext ((hPNodup.getElem_inj_iff).mp h2)) hne_pn
        · exact absurd h2.symm (hpOut_ne_P (prv j) (nxt j))
      · rcases hz2 with h2 | h2 | h2 | h2
        · exact absurd h2 (hpOut_ne_P j (prv j))
        · exact absurd (hpOut_inj h2) hne_pj
        · exact absurd h2 (hpOut_ne_P (nxt j) (prv j))
        · exact absurd (hpOut_inj h2) hne_pn
      · exact Or.inl h1
      · exact Or.inr h1
    · rintro z (rfl | rfl)
      · refine ⟨?_, by simp [cellBox]⟩
        dsimp only [cellBox]; rw [hpn]; simp
      · refine ⟨?_, by simp [cellBox]⟩
        dsimp only [cellBox]; rw [hpn]; simp

  have hRibInterAdj : ∀ (j : Fin m) (R₁ R₂ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      ({R₁.1, R₁.2.1, R₁.2.2} : Set (ℝ × ℝ)) ⊆ cellBox (prv j) →
      ({R₂.1, R₂.2.1, R₂.2.2} : Set (ℝ × ℝ)) ⊆ cellBox j →
      triHull2D R₁ ∩ triHull2D R₂ ⊆
        convexHull ℝ (({R₁.1, R₁.2.1, R₁.2.2} : Set (ℝ × ℝ)) ∩ {R₂.1, R₂.2.1, R₂.2.2}) := by
    intro j R₁ R₂ hSub1 hSub2 x ⟨hx1, hx2⟩
    obtain ⟨hL0, hLp0, hLn, hLpn, hLprv, hLpprv⟩ := hL_signs j
    have hpn : nxt (prv j) = j := hPrvNxt j
    have hBoxNeg : ∀ v ∈ cellBox (prv j), L_fn j v ≤ 0 ∧
        (L_fn j v = 0 → v ∈ ({P[j.val]'j.isLt, pOut j} : Set (ℝ × ℝ))) := by
      intro v hv
      dsimp only [cellBox] at hv
      rw [hpn] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact ⟨le_of_lt hLprv, fun h => absurd h (ne_of_lt hLprv)⟩
      · exact ⟨le_of_lt hLpprv, fun h => absurd h (ne_of_lt hLpprv)⟩
      · exact ⟨le_of_eq hL0, fun _ => by simp⟩
      · exact ⟨le_of_eq hLp0, fun _ => by simp⟩
    have hBoxPos : ∀ v ∈ cellBox j, 0 ≤ L_fn j v ∧
        (L_fn j v = 0 → v ∈ ({P[j.val]'j.isLt, pOut j} : Set (ℝ × ℝ))) := by
      rintro v (rfl | rfl | rfl | rfl)
      · exact ⟨le_of_eq hL0.symm, fun _ => by simp⟩
      · exact ⟨le_of_eq hLp0.symm, fun _ => by simp⟩
      · exact ⟨le_of_lt hLn, fun h => absurd h (ne_of_gt hLn)⟩
      · exact ⟨le_of_lt hLpn, fun h => absurd h (ne_of_gt hLpn)⟩
    have hs1 : L_fn j R₁.1 ≤ 0 ∧ L_fn j R₁.2.1 ≤ 0 ∧ L_fn j R₁.2.2 ≤ 0 :=
      ⟨(hBoxNeg _ (hSub1 (by simp))).1, (hBoxNeg _ (hSub1 (by simp))).1, (hBoxNeg _ (hSub1 (by simp))).1⟩
    have hs2 : 0 ≤ L_fn j R₂.1 ∧ 0 ≤ L_fn j R₂.2.1 ∧ 0 ≤ L_fn j R₂.2.2 :=
      ⟨(hBoxPos _ (hSub2 (by simp))).1, (hBoxPos _ (hSub2 (by simp))).1, (hBoxPos _ (hSub2 (by simp))).1⟩
    have hzf1 := hZeroFaceHull (L_fn j) (hL_aff j) R₁ (Or.inr hs1) x hx1
    have hzf2 := hZeroFaceHull (L_fn j) (hL_aff j) R₂ (Or.inl hs2) x hx2
    have hLx0 : L_fn j x = 0 := le_antisymm (hzf1.2.1 hs1) (hzf2.1 hs2)
    let Z₁ : Set (ℝ × ℝ) := {v ∈ ({R₁.1, R₁.2.1, R₁.2.2} : Set (ℝ × ℝ)) | L_fn j v = 0}
    let Z₂ : Set (ℝ × ℝ) := {v ∈ ({R₂.1, R₂.2.1, R₂.2.2} : Set (ℝ × ℝ)) | L_fn j v = 0}
    have hZ1_sub : Z₁ ⊆ {P[j.val]'j.isLt, pOut j} :=
      fun v hv => (hBoxNeg v (hSub1 hv.1)).2 hv.2
    have hZ2_sub : Z₂ ⊆ {P[j.val]'j.isLt, pOut j} :=
      fun v hv => (hBoxPos v (hSub2 hv.1)).2 hv.2
    have hpq_ne : P[j.val]'j.isLt ≠ pOut j := (hpOut_ne_P j j).symm
    have hxZ : x ∈ convexHull ℝ (Z₁ ∩ Z₂) :=
      hPairSubHullInter hpq_ne Z₁ Z₂ hZ1_sub hZ2_sub ⟨hzf1.2.2 hLx0, hzf2.2.2 hLx0⟩
    refine convexHull_mono ?_ hxZ
    exact fun v ⟨hv1, hv2⟩ => ⟨hv1.1, hv2.1⟩

  have hRibInterIntra : ∀ k : Fin m,
      let A := (P[k.val]'k.isLt, pOut k, P[(nxt k).val]'(nxt k).isLt)
      let B := (P[(nxt k).val]'(nxt k).isLt, pOut k, pOut (nxt k))
      triHull2D A ∩ triHull2D B ⊆
        convexHull ℝ (({A.1, A.2.1, A.2.2} : Set (ℝ × ℝ)) ∩ {B.1, B.2.1, B.2.2}) := by
    intro k A B x ⟨hxA, hxB⟩
    have hM_Pnxt : M_fn k (P[(nxt k).val]'(nxt k).isLt) = 0 := by
      dsimp only [M_fn, det2D]; simp
    have hM_pOutk : M_fn k (pOut k) = 0 := by
      dsimp only [M_fn, det2D]; ring
    have hM_Pk : M_fn k (P[k.val]'k.isLt) < 0 := by
      dsimp only [M_fn]
      have hd : det2D (pOut k - P[(nxt k).val]'(nxt k).isLt)
            (P[k.val]'k.isLt - P[(nxt k).val]'(nxt k).isLt) =
          -det2D (pOut k - P[k.val]'k.isLt) (P[(nxt k).val]'(nxt k).isLt - P[k.val]'k.isLt) := by
        dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
      rw [hd]
      linarith [hDetShapeA k]
    have hM_pOutnxt : 0 < M_fn k (pOut (nxt k)) := hDetShapeB k
    have hsA : M_fn k A.1 ≤ 0 ∧ M_fn k A.2.1 ≤ 0 ∧ M_fn k A.2.2 ≤ 0 := by
      dsimp only [A]
      exact ⟨le_of_lt hM_Pk, le_of_eq hM_pOutk, le_of_eq hM_Pnxt⟩
    have hsB : 0 ≤ M_fn k B.1 ∧ 0 ≤ M_fn k B.2.1 ∧ 0 ≤ M_fn k B.2.2 := by
      dsimp only [B]
      exact ⟨le_of_eq hM_Pnxt.symm, le_of_eq hM_pOutk.symm, le_of_lt hM_pOutnxt⟩
    have hzfA := hZeroFaceHull (M_fn k) (hM_aff k) A (Or.inr hsA) x hxA
    have hzfB := hZeroFaceHull (M_fn k) (hM_aff k) B (Or.inl hsB) x hxB
    have hMx0 : M_fn k x = 0 := le_antisymm (hzfA.2.1 hsA) (hzfB.1 hsB)
    refine convexHull_mono ?_ (hzfA.2.2 hMx0)
    intro v ⟨hvA, hMv0⟩
    refine ⟨hvA, ?_⟩
    rcases hvA with rfl | rfl | rfl
    · exact absurd hMv0 (ne_of_lt hM_Pk)
    · dsimp only [A, B]; simp
    · dsimp only [A, B]; simp

  have hRibInterEq : ∀ R₁ ∈ rib, ∀ R₂ ∈ rib,
      triHull2D R₁ ∩ triHull2D R₂ =
        convexHull ℝ (({R₁.1, R₁.2.1, R₁.2.2} : Set (ℝ × ℝ)) ∩ {R₂.1, R₂.2.1, R₂.2.2}) := by
    intro R₁ hR₁ R₂ hR₂
    apply Set.Subset.antisymm
    · by_cases hEqR : R₁ = R₂
      · subst hEqR
        rw [Set.inter_self, Set.inter_self]
        rfl
      · obtain ⟨k₁, hSub1, _, _, hShape1⟩ := hRibClass R₁ hR₁
        obtain ⟨k₂, hSub2, _, _, hShape2⟩ := hRibClass R₂ hR₂
        by_cases hk12 : k₁ = k₂
        · subst hk12
          rcases hShape1 with ⟨hp1, hA1⟩ | ⟨hk0, hpt, hS1⟩ | ⟨hp1, hB1⟩
          · rcases hShape2 with ⟨_, hA2⟩ | ⟨hk0, hpt, _⟩ | ⟨_, hB2⟩
            · exact absurd (hA1.trans hA2.symm) hEqR
            · rcases hp1 with hpf | hpos1
              · rw [hpt] at hpf; cases hpf
              · omega
            · rw [hA1, hB2]; exact hRibInterIntra k₁
          · rcases hShape2 with ⟨hp2, _⟩ | ⟨_, _, hS2⟩ | ⟨hp2, _⟩
            · rcases hp2 with hpf | hpos2
              · rw [hpt] at hpf; cases hpf
              · omega
            · exact absurd (hS1.trans hS2.symm) hEqR
            · rcases hp2 with hpf | hpos2
              · rw [hpt] at hpf; cases hpf
              · omega
          · rcases hShape2 with ⟨_, hA2⟩ | ⟨hk0, hpt, _⟩ | ⟨_, hB2⟩
            · rw [hB1, hA2]
              intro x ⟨hxB, hxA⟩
              rw [Set.inter_comm]
              exact hRibInterIntra k₁ ⟨hxA, hxB⟩
            · rcases hp1 with hpf | hpos1
              · rw [hpt] at hpf; cases hpf
              · omega
            · exact absurd (hB1.trans hB2.symm) hEqR
        · by_cases hadj1 : nxt k₁ = k₂
          · subst hadj1
            have hk1_eq : k₁ = prv (nxt k₁) := (hNxtPrv k₁).symm
            rw [hk1_eq] at hSub1
            exact hRibInterAdj (nxt k₁) R₁ R₂ hSub1 hSub2
          · by_cases hadj2 : nxt k₂ = k₁
            · subst hadj2
              have hk2_eq : k₂ = prv (nxt k₂) := (hNxtPrv k₂).symm
              rw [hk2_eq] at hSub2
              intro x ⟨hx1, hx2⟩
              rw [Set.inter_comm]
              exact hRibInterAdj (nxt k₂) R₂ R₁ hSub2 hSub1 ⟨hx2, hx1⟩
            · have hNA : NonAdj k₁ k₂ :=
                ⟨fun h => hk12 (Fin.ext h),
                 fun h => hadj1 (Fin.ext h),
                 fun h => hadj2 (Fin.ext h)⟩
              intro x ⟨hx1, hx2⟩
              exfalso
              obtain ⟨z₁, hz₁, hd₁⟩ := hNearEdge k₁ R₁ hSub1 x hx1
              obtain ⟨z₂, hz₂, hd₂⟩ := hNearEdge k₂ R₂ hSub2 x hx2
              have hsep := hη_edge_sep k₁ k₂ hNA z₁ hz₁ z₂ hz₂
              have htri : ‖z₁ - z₂‖ ≤ ‖x - z₁‖ + ‖x - z₂‖ := by
                calc ‖z₁ - z₂‖ = ‖(z₁ - x) + (x - z₂)‖ := by congr 1; abel
                  _ ≤ ‖z₁ - x‖ + ‖x - z₂‖ := norm_add_le _ _
                  _ = ‖x - z₁‖ + ‖x - z₂‖ := by rw [norm_sub_rev]
              linarith
    · exact Set.subset_inter (convexHull_mono Set.inter_subset_left)
        (convexHull_mono Set.inter_subset_right)

  
  have hOmitVertDisjInt : ∀ (T₁ T₂ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      triHull2D T₁ ∩ triHull2D T₂ =
        convexHull ℝ (({T₁.1, T₁.2.1, T₁.2.2} : Set (ℝ × ℝ)) ∩ {T₂.1, T₂.2.1, T₂.2.2}) →
      ((∃ v ∈ ({T₁.1, T₁.2.1, T₁.2.2} : Set (ℝ × ℝ)), v ∉ ({T₂.1, T₂.2.1, T₂.2.2} : Set (ℝ × ℝ))) ∨
       (∃ v ∈ ({T₂.1, T₂.2.1, T₂.2.2} : Set (ℝ × ℝ)), v ∉ ({T₁.1, T₁.2.1, T₁.2.2} : Set (ℝ × ℝ)))) →
      Disjoint (triInt2D T₁) (triInt2D T₂) := by
    have hOneDir : ∀ (A B : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        triHull2D A ∩ triHull2D B =
          convexHull ℝ (({A.1, A.2.1, A.2.2} : Set (ℝ × ℝ)) ∩ {B.1, B.2.1, B.2.2}) →
        (∃ v ∈ ({A.1, A.2.1, A.2.2} : Set (ℝ × ℝ)), v ∉ ({B.1, B.2.1, B.2.2} : Set (ℝ × ℝ))) →
        Disjoint (triInt2D A) (triInt2D B) := by
      intro A B hInter ⟨v, hvA, hvB⟩
      rw [Set.disjoint_left]
      intro x hxA hxB
      have hxInter : x ∈ convexHull ℝ (({A.1, A.2.1, A.2.2} : Set (ℝ × ℝ)) ∩ {B.1, B.2.1, B.2.2}) := by
        rw [← hInter]; exact ⟨hxA.1, hxB.1⟩
      have hxEdge : x ∈ triEdges2D A := by
        rcases hvA with rfl | rfl | rfl
        · have hSub : ({A.1, A.2.1, A.2.2} : Set (ℝ × ℝ)) ∩ {B.1, B.2.1, B.2.2} ⊆ {A.2.1, A.2.2} := by
            rintro z ⟨hzA, hzB⟩
            rcases hzA with rfl | h2 | h3
            · exact absurd hzB hvB
            · exact Or.inl h2
            · exact Or.inr h3
          have hxSeg := convexHull_mono hSub hxInter
          rw [convexHull_pair] at hxSeg
          exact Or.inl (Or.inr hxSeg)
        · have hSub : ({A.1, A.2.1, A.2.2} : Set (ℝ × ℝ)) ∩ {B.1, B.2.1, B.2.2} ⊆ {A.2.2, A.1} := by
            rintro z ⟨hzA, hzB⟩
            rcases hzA with h1 | rfl | h3
            · exact Or.inr h1
            · exact absurd hzB hvB
            · exact Or.inl h3
          have hxSeg := convexHull_mono hSub hxInter
          rw [convexHull_pair] at hxSeg
          exact Or.inr hxSeg
        · have hSub : ({A.1, A.2.1, A.2.2} : Set (ℝ × ℝ)) ∩ {B.1, B.2.1, B.2.2} ⊆ {A.1, A.2.1} := by
            rintro z ⟨hzA, hzB⟩
            rcases hzA with h1 | h2 | rfl
            · exact Or.inl h1
            · exact Or.inr h2
            · exact absurd hzB hvB
          have hxSeg := convexHull_mono hSub hxInter
          rw [convexHull_pair] at hxSeg
          exact Or.inl (Or.inl hxSeg)
      exact hxA.2 hxEdge
    intro T₁ T₂ hInter hDiff
    rcases hDiff with h1 | h2
    · exact hOneDir T₁ T₂ hInter h1
    · refine (hOneDir T₂ T₁ ?_ h2).symm
      rw [Set.inter_comm (triHull2D T₂), hInter]
      congr 1
      exact Set.inter_comm _ _

  have hIdxDiffToVertDiff : ∀ (t₁ t₂ : Fin V2d.length × Fin V2d.length × Fin V2d.length),
      ((∃ u ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set (Fin V2d.length)),
          u ∉ ({t₂.1, t₂.2.1, t₂.2.2} : Set (Fin V2d.length))) ∨
       (∃ u ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set (Fin V2d.length)),
          u ∉ ({t₁.1, t₁.2.1, t₁.2.2} : Set (Fin V2d.length)))) →
      let R₁ := eval2DTri V2d t₁
      let R₂ := eval2DTri V2d t₂
      (∃ v ∈ ({R₁.1, R₁.2.1, R₁.2.2} : Set (ℝ × ℝ)), v ∉ ({R₂.1, R₂.2.1, R₂.2.2} : Set (ℝ × ℝ))) ∨
      (∃ v ∈ ({R₂.1, R₂.2.1, R₂.2.2} : Set (ℝ × ℝ)), v ∉ ({R₁.1, R₁.2.1, R₁.2.2} : Set (ℝ × ℝ))) := by
    have hMap : ∀ (a b : Fin V2d.length × Fin V2d.length × Fin V2d.length),
        (∃ u ∈ ({a.1, a.2.1, a.2.2} : Set (Fin V2d.length)),
          u ∉ ({b.1, b.2.1, b.2.2} : Set (Fin V2d.length))) →
        ∃ v ∈ ({(eval2DTri V2d a).1, (eval2DTri V2d a).2.1, (eval2DTri V2d a).2.2} : Set (ℝ × ℝ)),
          v ∉ ({(eval2DTri V2d b).1, (eval2DTri V2d b).2.1, (eval2DTri V2d b).2.2} : Set (ℝ × ℝ)) := by
      intro a b ⟨u, huA, huB⟩
      refine ⟨V2d[u.val]'u.isLt, ?_, ?_⟩
      · rcases huA with rfl | rfl | rfl <;> simp [eval2DTri]
      · intro hmem
        apply huB
        dsimp only [eval2DTri] at hmem
        rcases hmem with h1 | h2 | h3
        · left; exact Fin.ext ((hNodupAll.getElem_inj_iff).mp h1)
        · right; left; exact Fin.ext ((hNodupAll.getElem_inj_iff).mp h2)
        · right; right; exact Fin.ext ((hNodupAll.getElem_inj_iff).mp h3)
    intro t₁ t₂ h
    rcases h with h1 | h2
    · exact Or.inl (hMap t₁ t₂ h1)
    · exact Or.inr (hMap t₂ t₁ h2)

  have hPairFlat2 : ∀ {α : Type} {R_rel : α → α → Prop}
      (n_len : ℕ) (fA fB : Fin n_len → α),
      (∀ i : Fin n_len, R_rel (fA i) (fB i)) →
      (∀ i j : Fin n_len, i ≠ j →
        R_rel (fA i) (fA j) ∧ R_rel (fA i) (fB j) ∧ R_rel (fB i) (fA j) ∧ R_rel (fB i) (fB j)) →
      List.Pairwise R_rel ((List.finRange n_len).flatMap (fun i => [fA i, fB i])) := by
    intro α R_rel n_len fA fB hSame hCross
    have hAux : ∀ L : List (Fin n_len), L.Nodup →
        List.Pairwise R_rel (L.flatMap (fun i => [fA i, fB i])) := by
      intro L hLNodup
      induction L with
      | nil => simp
      | cons i rest ih =>
        rw [List.nodup_cons] at hLNodup
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.pairwise_cons]
        refine ⟨?_, ?_, ih hLNodup.2⟩
        · intro x hx
          simp only [List.mem_cons, List.mem_flatMap] at hx
          rcases hx with rfl | ⟨j, hj, hj_pair⟩
          · exact hSame i
          · have hij : i ≠ j := fun h => hLNodup.1 (h ▸ hj)
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hj_pair
            rcases hj_pair with rfl | rfl
            · exact (hCross i j hij).1
            · exact (hCross i j hij).2.1
        · intro x hx
          rw [List.mem_flatMap] at hx
          rcases hx with ⟨j, hj, hj_pair⟩
          have hij : i ≠ j := fun h => hLNodup.1 (h ▸ hj)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hj_pair
          rcases hj_pair with rfl | rfl
          · exact (hCross i j hij).2.2.1
          · exact (hCross i j hij).2.2.2
    exact hAux (List.finRange n_len) (List.nodup_finRange n_len)

  have hRibIdxPairwise : List.Pairwise (fun t₁ t₂ =>
      (∃ u ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set (Fin V2d.length)),
        u ∉ ({t₂.1, t₂.2.1, t₂.2.2} : Set (Fin V2d.length))) ∨
      (∃ u ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set (Fin V2d.length)),
        u ∉ ({t₁.1, t₁.2.1, t₁.2.2} : Set (Fin V2d.length)))) ribTris := by
    let RelIdx : (Fin V2d.length × Fin V2d.length × Fin V2d.length) →
        (Fin V2d.length × Fin V2d.length × Fin V2d.length) → Prop := fun t₁ t₂ =>
      (∃ u ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set (Fin V2d.length)),
        u ∉ ({t₂.1, t₂.2.1, t₂.2.2} : Set (Fin V2d.length))) ∨
      (∃ u ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set (Fin V2d.length)),
        u ∉ ({t₁.1, t₁.2.1, t₁.2.2} : Set (Fin V2d.length)))
    have hRelSymm : ∀ a b, RelIdx a b → RelIdx b a := fun _ _ h => h.symm
    dsimp only [ribTris, pnes_ribTris]
    rw [dif_pos hm]
    by_cases hpr : pinchRoot = false
    · rw [dif_pos hpr]
      have hV : V_ext.length = m := by simp [V_ext, pnes_extVerts, hpr, m]
      have hN : V2d.length = m + m := by simp [V2d, List.length_append, hV, m]
      let fA : Fin m → Fin V2d.length × Fin V2d.length × Fin V2d.length := fun k =>
        (⟨k.val, by omega⟩, ⟨m + k.val, by omega⟩, ⟨(nxt k).val, by omega⟩)
      let fB : Fin m → Fin V2d.length × Fin V2d.length × Fin V2d.length := fun k =>
        (⟨(nxt k).val, by omega⟩, ⟨m + k.val, by omega⟩, ⟨m + (nxt k).val, by omega⟩)
      refine hPairFlat2 m fA fB ?_ ?_
      · intro k
        left
        refine ⟨(fA k).1, by simp, ?_⟩
        rintro (h1 | h2 | h3)
        · exact hNxtNe k (Fin.ext (congrArg Fin.val h1).symm)
        · have hv := congrArg Fin.val h2; dsimp only [fA, fB] at hv; omega
        · have hv := congrArg Fin.val h3; dsimp only [fA, fB] at hv; omega
      · intro i j hij
        have hij_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
        have hnij : (nxt i).val ≠ (nxt j).val := fun h => hij (hNxtInj (Fin.ext h))
        have hAB : ∀ a b : Fin m, RelIdx (fA a) (fB b) := by
          intro a b
          left
          by_cases hanb : a.val = (nxt b).val
          · refine ⟨(fA a).2.2, by simp, ?_⟩
            rintro (h1 | h2 | h3)
            · have hv := congrArg Fin.val h1; dsimp only [fA, fB] at hv
              exact hNxtNe a (Fin.ext (hv.trans hanb.symm))
            · have hv := congrArg Fin.val h2; dsimp only [fA, fB] at hv
              have : (nxt a).val < m := (nxt a).isLt; omega
            · have hv := congrArg Fin.val h3; dsimp only [fA, fB] at hv
              have : (nxt a).val < m := (nxt a).isLt; omega
          · refine ⟨(fA a).1, by simp, ?_⟩
            rintro (h1 | h2 | h3)
            · exact hanb (Fin.mk.inj h1)
            · have hv := congrArg Fin.val h2; dsimp only [fA, fB] at hv; omega
            · have hv := congrArg Fin.val h3; dsimp only [fA, fB] at hv; omega
        refine ⟨?_, hAB i j, hRelSymm _ _ (hAB j i), ?_⟩
        · left
          refine ⟨(fA i).2.1, by simp, ?_⟩
          rintro (h1 | h2 | h3)
          · have hv := congrArg Fin.val h1; dsimp only [fA] at hv; omega
          · have hv := congrArg Fin.val h2; dsimp only [fA] at hv; omega
          · have hv := congrArg Fin.val h3; dsimp only [fA] at hv
            have : (nxt j).val < m := (nxt j).isLt; omega
        · left
          refine ⟨(fB i).1, by simp, ?_⟩
          rintro (h1 | h2 | h3)
          · exact hnij (Fin.mk.inj h1)
          · have hv := congrArg Fin.val h2; dsimp only [fB] at hv
            have : (nxt i).val < m := (nxt i).isLt; omega
          · have hv := congrArg Fin.val h3; dsimp only [fB] at hv
            have : (nxt i).val < m := (nxt i).isLt; omega
    · rw [dif_neg hpr]
      have hpr_t : pinchRoot = true := Bool.eq_true_of_not_eq_false hpr
      have hV : V_ext.length = m - 1 := by simp [V_ext, pnes_extVerts, hpr_t, m]
      have hN : V2d.length = m + (m - 1) := by simp [V2d, List.length_append, hV, m]
      let sTri : Fin V2d.length × Fin V2d.length × Fin V2d.length :=
        (⟨0, by omega⟩, ⟨m, by omega⟩, ⟨1, by omega⟩)
      let eTri : Fin V2d.length × Fin V2d.length × Fin V2d.length :=
        (⟨m - 1, by omega⟩, ⟨m + (m - 2), by omega⟩, ⟨0, by omega⟩)
      let fA : Fin (m - 2) → Fin V2d.length × Fin V2d.length × Fin V2d.length := fun r =>
        (⟨r.val + 1, by omega⟩, ⟨m + r.val, by omega⟩, ⟨r.val + 2, by omega⟩)
      let fB : Fin (m - 2) → Fin V2d.length × Fin V2d.length × Fin V2d.length := fun r =>
        (⟨r.val + 2, by omega⟩, ⟨m + r.val, by omega⟩, ⟨m + r.val + 1, by omega⟩)
      let midList := (List.finRange (m - 2)).flatMap (fun r => [fA r, fB r])
      have hMidPair : List.Pairwise RelIdx midList := by
        refine hPairFlat2 (m - 2) fA fB ?_ ?_
        · intro r; left; refine ⟨(fA r).1, by simp, ?_⟩
          rintro (h1 | h2 | h3)
          · have hv := congrArg Fin.val h1; dsimp only [fA, fB] at hv; omega
          · have hv := congrArg Fin.val h2; dsimp only [fA, fB] at hv; omega
          · have hv := congrArg Fin.val h3; dsimp only [fA, fB] at hv; omega
        · intro r₁ r₂ hrne
          have hrv : r₁.val ≠ r₂.val := fun h => hrne (Fin.ext h)
          have hAB : ∀ a b : Fin (m - 2), RelIdx (fA a) (fB b) := by
            intro a b; left
            by_cases hab : a.val + 1 = b.val + 2
            · refine ⟨(fA a).2.2, by simp, ?_⟩
              rintro (h1 | h2 | h3)
              · have hv := congrArg Fin.val h1; dsimp only [fA, fB] at hv; omega
              · have hv := congrArg Fin.val h2; dsimp only [fA, fB] at hv; omega
              · have hv := congrArg Fin.val h3; dsimp only [fA, fB] at hv; omega
            · refine ⟨(fA a).1, by simp, ?_⟩
              rintro (h1 | h2 | h3)
              · have hv := congrArg Fin.val h1; dsimp only [fA, fB] at hv; omega
              · have hv := congrArg Fin.val h2; dsimp only [fA, fB] at hv; omega
              · have hv := congrArg Fin.val h3; dsimp only [fA, fB] at hv; omega
          refine ⟨?_, hAB r₁ r₂, hRelSymm _ _ (hAB r₂ r₁), ?_⟩
          · left; refine ⟨(fA r₁).2.1, by simp, ?_⟩
            rintro (h1 | h2 | h3)
            · have hv := congrArg Fin.val h1; dsimp only [fA] at hv; omega
            · have hv := congrArg Fin.val h2; dsimp only [fA] at hv; omega
            · have hv := congrArg Fin.val h3; dsimp only [fA] at hv; omega
          · left; refine ⟨(fB r₁).1, by simp, ?_⟩
            rintro (h1 | h2 | h3)
            · have hv := congrArg Fin.val h1; dsimp only [fB] at hv; omega
            · have hv := congrArg Fin.val h2; dsimp only [fB] at hv; omega
            · have hv := congrArg Fin.val h3; dsimp only [fB] at hv; omega
      rw [List.pairwise_append]
      refine ⟨?_, by simp, ?_⟩
      · simp only [List.singleton_append, List.pairwise_cons]
        refine ⟨?_, hMidPair⟩
        intro t ht
        rw [List.mem_flatMap] at ht
        rcases ht with ⟨r, _, hpair⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
        left; refine ⟨sTri.1, Or.inl rfl, ?_⟩
        rcases hpair with rfl | rfl <;> rintro (h1 | h2 | h3)
        · have hv := congrArg Fin.val h1; dsimp only [sTri, fA] at hv; omega
        · have hv := congrArg Fin.val h2; dsimp only [sTri, fA] at hv; omega
        · have hv := congrArg Fin.val h3; dsimp only [sTri, fA] at hv; omega
        · have hv := congrArg Fin.val h1; dsimp only [sTri, fB] at hv; omega
        · have hv := congrArg Fin.val h2; dsimp only [sTri, fB] at hv; omega
        · have hv := congrArg Fin.val h3; dsimp only [sTri, fB] at hv; omega
      · intro t ht _ hb
        rw [List.mem_singleton] at hb; subst hb
        simp only [List.singleton_append, List.mem_cons, List.mem_flatMap] at ht
        rcases ht with rfl | ⟨r, _, hpair⟩
        · left; refine ⟨sTri.2.2, Or.inr (Or.inr rfl), ?_⟩
          rintro (h1 | h2 | h3)
          · have hv := congrArg Fin.val h1; dsimp only [sTri, eTri, m] at hv hm; omega
          · have hv := congrArg Fin.val h2; dsimp only [sTri, eTri, m] at hv hm; omega
          · have hv := congrArg Fin.val h3; dsimp only [sTri, eTri, m] at hv hm; omega
        · simp only [List.not_mem_nil, or_false] at hpair
          right; refine ⟨eTri.2.2, Or.inr (Or.inr rfl), ?_⟩
          rcases hpair with rfl | rfl <;> rintro (h1 | h2 | h3)
          · have hv := congrArg Fin.val h1; dsimp only [eTri, fA] at hv; omega
          · have hv := congrArg Fin.val h2; dsimp only [eTri, fA] at hv; omega
          · have hv := congrArg Fin.val h3; dsimp only [eTri, fA] at hv; omega
          · have hv := congrArg Fin.val h1; dsimp only [eTri, fB] at hv; omega
          · have hv := congrArg Fin.val h2; dsimp only [eTri, fB] at hv; omega
          · have hv := congrArg Fin.val h3; dsimp only [eTri, fB] at hv; omega

  have hRibPairwiseDisj : List.Pairwise (fun R₁ R₂ => Disjoint (triInt2D R₁) (triInt2D R₂)) rib := by
    dsimp only [rib]
    rw [List.pairwise_iff_getElem]
    rw [List.pairwise_iff_getElem] at hRibIdxPairwise
    intro i j hi hj hij
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map]
    have hMem1 : eval2DTri V2d ribTris[i] ∈ rib :=
      List.mem_map_of_mem (List.getElem_mem hi)
    have hMem2 : eval2DTri V2d ribTris[j] ∈ rib :=
      List.mem_map_of_mem (List.getElem_mem hj)
    exact hOmitVertDisjInt _ _ (hRibInterEq _ hMem1 _ hMem2)
      (hIdxDiffToVertDiff _ _ (hRibIdxPairwise i j hi hj hij))

  have hConfRib : IsConforming2DTriList rib :=
    ⟨hRibNe, fun R hR => (hRibClass R hR).choose_spec.2.2.1, hRibPairwiseDisj, hRibInterEq⟩

  
  have hOutSliceAvoidEdges : ∀ (k : Fin m) (R : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      ({R.1, R.2.1, R.2.2} : Set (ℝ × ℝ)) ⊆ cellBox k →
      Disjoint {x ∈ triHull2D R | 0 < H_fn k x} (polyEdgeSet2D P) := by
    intro k R hSubR
    rw [Set.disjoint_left]
    rintro x ⟨hxR, hHx_pos⟩ hxEdge
    simp only [polyEdgeSet2D, Set.mem_iUnion] at hxEdge
    rcases hxEdge with ⟨j, hxj⟩
    have hxj' : x ∈ edgeSeg j := hxj
    by_cases hjk : j = k
    · subst hjk
      dsimp only [edgeSeg] at hxj'
      rw [segment_eq_image₂] at hxj'
      rcases hxj' with ⟨⟨a, b⟩, ⟨_, _, hab⟩, rfl⟩
      dsimp only at hab hHx_pos
      rw [hH_aff j _ _ a b hab, (hH_signs j).1, (hH_signs j).2.1] at hHx_pos
      linarith
    · by_cases hj_prv : j = prv k
      · subst hj_prv
        obtain ⟨hL0, hLp0, hLn, hLpn, hLprv, _⟩ := hL_signs k
        have hBoxPos : ∀ v ∈ cellBox k, 0 ≤ L_fn k v := by
          rintro v (rfl | rfl | rfl | rfl)
          · exact le_of_eq hL0.symm
          · exact le_of_eq hLp0.symm
          · exact le_of_lt hLn
          · exact le_of_lt hLpn
        have hsR : 0 ≤ L_fn k R.1 ∧ 0 ≤ L_fn k R.2.1 ∧ 0 ≤ L_fn k R.2.2 :=
          ⟨hBoxPos _ (hSubR (by simp)), hBoxPos _ (hSubR (by simp)), hBoxPos _ (hSubR (by simp))⟩
        have hLx_ge : 0 ≤ L_fn k x :=
          (hZeroFaceHull (L_fn k) (hL_aff k) R (Or.inl hsR) x hxR).1 hsR
        dsimp only [edgeSeg] at hxj'
        rw [hPrvNxt k, segment_eq_image₂] at hxj'
        rcases hxj' with ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, rfl⟩
        dsimp only at ha hb hab hLx_ge hHx_pos
        rw [hL_aff k _ _ a b hab, hL0] at hLx_ge
        have ha0 : a = 0 := by
          rcases eq_or_lt_of_le ha with rfl | hapos
          · rfl
          · exfalso; have : a * L_fn k (P[(prv k).val]'(prv k).isLt) < 0 :=
              mul_neg_of_pos_of_neg hapos hLprv
            linarith
        have hb1 : b = 1 := by linarith
        rw [ha0, hb1, zero_smul, zero_add, one_smul, (hH_signs k).1] at hHx_pos
        linarith
      · by_cases hj_nxt : j = nxt k
        · subst hj_nxt
          let kn := nxt k
          obtain ⟨hL0, hLp0, hLn, _, _, _⟩ := hL_signs kn
          have hpn : prv kn = k := hNxtPrv k
          have hBoxNeg : ∀ v ∈ cellBox k, L_fn kn v ≤ 0 := by
            obtain ⟨h0', h1', _, _, h4', h5'⟩ := hL_signs kn
            rw [hpn] at h4' h5'
            rintro v (rfl | rfl | rfl | rfl)
            · exact le_of_lt h4'
            · exact le_of_lt h5'
            · exact le_of_eq h0'
            · exact le_of_eq h1'
          have hsR : L_fn kn R.1 ≤ 0 ∧ L_fn kn R.2.1 ≤ 0 ∧ L_fn kn R.2.2 ≤ 0 :=
            ⟨hBoxNeg _ (hSubR (by simp)), hBoxNeg _ (hSubR (by simp)), hBoxNeg _ (hSubR (by simp))⟩
          have hLx_le : L_fn kn x ≤ 0 :=
            (hZeroFaceHull (L_fn kn) (hL_aff kn) R (Or.inr hsR) x hxR).2.1 hsR
          dsimp only [edgeSeg] at hxj'
          rw [segment_eq_image₂] at hxj'
          rcases hxj' with ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, rfl⟩
          dsimp only at ha hb hab hLx_le hHx_pos
          rw [hL_aff kn _ _ a b hab, hL0] at hLx_le
          have hb0 : b = 0 := by
            rcases eq_or_lt_of_le hb with rfl | hbpos
            · rfl
            · exfalso; have : 0 < b * L_fn kn (P[(nxt kn).val]'(nxt kn).isLt) :=
                mul_pos hbpos hLn
              linarith
          have ha1 : a = 1 := by linarith
          rw [ha1, hb0, one_smul, zero_smul, add_zero, (hH_signs k).2.1] at hHx_pos
          linarith
        · have hNA : NonAdj k j := by
            refine ⟨fun h => hjk (Fin.ext h.symm), fun h => hj_nxt (Fin.ext h.symm), ?_⟩
            intro h
            have hnj : nxt j = k := Fin.ext h
            exact hj_prv (by rw [← hnj, hNxtPrv j])
          obtain ⟨z₁, hz₁, hd₁⟩ := hNearEdge k R hSubR x hxR
          have hsep := hη_edge_sep k j hNA z₁ hz₁ x hxj'
          rw [norm_sub_rev] at hd₁
          linarith

  have hOutSliceConv : ∀ (k : Fin m) (R : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      Convex ℝ {x ∈ triHull2D R | 0 < H_fn k x} := by
    intro k R x hx y hy a b ha hb hab
    refine ⟨(convex_convexHull ℝ _) hx.1 hy.1 ha hb hab, ?_⟩
    change 0 < H_fn k (a • x + b • y)
    rw [hH_aff k x y a b hab]
    have hx' : 0 < H_fn k x := hx.2
    have hy' : 0 < H_fn k y := hy.2
    rcases eq_or_lt_of_le ha with rfl | hapos
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · nlinarith

  have hBaseTriZeroWRay : ∀ (k : Fin m) (q : ℝ × ℝ),
      ({P[k.val]'k.isLt, q, P[(nxt k).val]'(nxt k).isLt} : Set (ℝ × ℝ)) ⊆ cellBox k →
      0 < det2D (q - P[k.val]'k.isLt) (uVec k) →
      ∀ x ∈ {z ∈ triHull2D (P[k.val]'k.isLt, q, P[(nxt k).val]'(nxt k).isLt) | 0 < H_fn k z},
        wRay P x = 0 := by
    intro k q hSubQ hDetQ x hx
    let Rb := (P[k.val]'k.isLt, q, P[(nxt k).val]'(nxt k).isLt)
    let S_Rb : Set (ℝ × ℝ) := {z ∈ triHull2D Rb | 0 < H_fn k z}
    have hPre : IsPreconnected S_Rb := (hOutSliceConv k Rb).isPreconnected
    have hDisj : Disjoint S_Rb (polyEdgeSet2D P) := hOutSliceAvoidEdges k Rb hSubQ
    obtain ⟨δ₀, hδ₀_pos, hJump⟩ := hWind.2.2.2.1 P hSimple k
    let aPt := P[k.val]'k.isLt
    let bPt := P[(nxt k).val]'(nxt k).isLt
    let mid : ℝ × ℝ := (1 / 2 : ℝ) • aPt + (1 / 2 : ℝ) • bPt
    let nL : ℝ × ℝ := (-(bPt.2 - aPt.2), bPt.1 - aPt.1)
    let v₁ : ℝ × ℝ := q - aPt
    let D : ℝ := det2D v₁ (uVec k)
    have hD_pos : 0 < D := hDetQ
    have hD_ne : D ≠ 0 := ne_of_gt hD_pos
    let C_bnd : ℝ := (rLen k) ^ 2 + |rLen k * det2D v₁ (nVec k)| + 1
    have hC_pos : 0 < C_bnd := by positivity
    let δ : ℝ := min (δ₀ / 2) (D / (8 * C_bnd))
    have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
    have hδ_lt : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hδ_bnd : δ * (8 * C_bnd) ≤ D :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    let zM : ℝ × ℝ := mid - δ • nL
    let zP : ℝ × ℝ := mid + δ • nL
    have hwJump : wRay P zP - wRay P zM = 1 := (hJump δ hδ_pos hδ_lt).2.2
    have hwP01 : wRay P zP = 0 ∨ wRay P zP = 1 := hPT.2.2.2.2.2 rfl zP
    have hwM01 : wRay P zM = 0 ∨ wRay P zM = 1 := hPT.2.2.2.2.2 rfl zM
    have hwM0 : wRay P zM = 0 := by omega
    have hnL_eq : -nL = rLen k • nVec k := by
      dsimp only [nL, aPt, bPt]
      rw [hn_def k]
      ext <;> dsimp only [uVec, Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, Prod.fst_sub, Prod.snd_sub] <;> field_simp [hr_ne k]
    have hzM_diff : zM - aPt = (1 / 2 : ℝ) • uVec k + (δ * rLen k) • nVec k := by
      have h1 : zM = mid + δ • (-nL) := by
        dsimp only [zM]
        ext <;> dsimp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, Prod.fst_neg, Prod.snd_neg, smul_eq_mul] <;> ring
      rw [h1, hnL_eq]
      dsimp only [mid, aPt, bPt, uVec]
      ext <;> dsimp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    have hHzM : 0 < H_fn k zM := by
      dsimp only [H_fn, aPt] at hzM_diff ⊢
      rw [hzM_diff]
      have hd : pnes_dot2D ((1 / 2 : ℝ) • uVec k + (δ * rLen k) • nVec k) (nVec k) =
          (1 / 2 : ℝ) * pnes_dot2D (uVec k) (nVec k) +
            (δ * rLen k) * ((nVec k).1 ^ 2 + (nVec k).2 ^ 2) := by
        dsimp only [pnes_dot2D, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [hd, hdot_un k, hn_sq k, mul_zero, zero_add, mul_one]
      exact mul_pos hδ_pos (hr_pos k)
    have hzM_hull : zM ∈ triHull2D Rb := by
      rw [hTriBary2D Rb zM]
      let w : ℝ × ℝ := zM - aPt
      have hCramer : D • w = det2D w (uVec k) • v₁ + det2D v₁ w • uVec k := by
        dsimp only [D, det2D]
        ext <;> dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      let α₁ : ℝ := det2D w (uVec k) / D
      let α₂ : ℝ := det2D v₁ w / D
      let α₀ : ℝ := 1 - α₁ - α₂
      have hdet_wu : det2D w (uVec k) = δ * (rLen k) ^ 2 := by
        dsimp only [w]; rw [hzM_diff]
        have hd : det2D ((1 / 2 : ℝ) • uVec k + (δ * rLen k) • nVec k) (uVec k) =
            (δ * rLen k) * det2D (nVec k) (uVec k) := by
          dsimp only [det2D, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        rw [hd, hdet_nu k]; ring
      have hdet_vw : det2D v₁ w = (1 / 2 : ℝ) * D + δ * (rLen k * det2D v₁ (nVec k)) := by
        dsimp only [w, D]; rw [hzM_diff]
        dsimp only [det2D, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      have hα₁_nn : 0 ≤ α₁ := by
        dsimp only [α₁]; rw [hdet_wu]; positivity
      have hα₁_le : α₁ ≤ 1 / 4 := by
        dsimp only [α₁]; rw [hdet_wu, div_le_iff₀ hD_pos]
        dsimp only [C_bnd] at hδ_bnd
        nlinarith [abs_nonneg (rLen k * det2D v₁ (nVec k))]
      have hα₂_lo : 1 / 4 ≤ α₂ := by
        dsimp only [α₂]; rw [hdet_vw, le_div_iff₀ hD_pos]
        dsimp only [C_bnd] at hδ_bnd
        have hneg : -(δ * |rLen k * det2D v₁ (nVec k)|) ≤ δ * (rLen k * det2D v₁ (nVec k)) := by
          nlinarith [neg_abs_le (rLen k * det2D v₁ (nVec k))]
        nlinarith [sq_nonneg (rLen k)]
      have hα₂_hi : α₂ ≤ 3 / 4 := by
        dsimp only [α₂]; rw [hdet_vw, div_le_iff₀ hD_pos]
        dsimp only [C_bnd] at hδ_bnd
        have hpos : δ * (rLen k * det2D v₁ (nVec k)) ≤ δ * |rLen k * det2D v₁ (nVec k)| := by
          nlinarith [le_abs_self (rLen k * det2D v₁ (nVec k))]
        nlinarith [sq_nonneg (rLen k)]
      refine ⟨α₀, α₁, α₂, by dsimp [α₀]; linarith, hα₁_nn, by linarith, by dsimp [α₀]; ring, ?_⟩
      have hw_rec : w = α₁ • v₁ + α₂ • uVec k := by
        calc w = D⁻¹ • (D • w) := (inv_smul_smul₀ hD_ne w).symm
          _ = D⁻¹ • (det2D w (uVec k) • v₁ + det2D v₁ w • uVec k) := by rw [hCramer]
          _ = α₁ • v₁ + α₂ • uVec k := by
              dsimp only [α₁, α₂]
              rw [smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
      dsimp only [Rb, aPt, v₁, uVec] at hw_rec ⊢
      dsimp only [w, aPt, α₀] at hw_rec ⊢
      ext
      · have h1 := congrArg Prod.fst hw_rec
        dsimp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h1 ⊢; linarith
      · have h2 := congrArg Prod.snd hw_rec
        dsimp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h2 ⊢; linarith
    have hzM_S : zM ∈ S_Rb := ⟨hzM_hull, hHzM⟩
    rw [hWind.2.2.1 P hm S_Rb hPre hDisj x hx zM hzM_S]
    exact hwM0

  have hOutSliceZeroWRay : ∀ R ∈ rib,
      ∀ k : Fin m,
        (((pinchRoot = false ∨ 0 < k.val) ∧
            R = (P[k.val]'k.isLt, pOut k, P[(nxt k).val]'(nxt k).isLt)) ∨
         (k.val = 0 ∧ pinchRoot = true ∧
            R = (P[k.val]'k.isLt, pOut (nxt k), P[(nxt k).val]'(nxt k).isLt)) ∨
         ((pinchRoot = false ∨ 0 < k.val) ∧
            R = (P[(nxt k).val]'(nxt k).isLt, pOut k, pOut (nxt k)))) →
      ∀ x ∈ {z ∈ triHull2D R | 0 < H_fn k z}, wRay P x = 0 := by
    intro R _ k hShape x hx
    rcases hShape with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩
    · refine hBaseTriZeroWRay k (pOut k) ?_ (hDetShapeA k) x hx
      rintro z (rfl | rfl | rfl) <;> simp [cellBox]
    · refine hBaseTriZeroWRay k (pOut (nxt k)) ?_ (hDetShapeS0 k) x hx
      rintro z (rfl | rfl | rfl) <;> simp [cellBox]
    · 
      let A_geom := (P[k.val]'k.isLt, pOut k, P[(nxt k).val]'(nxt k).isLt)
      let B_geom := (P[(nxt k).val]'(nxt k).isLt, pOut k, pOut (nxt k))
      have hSubA : ({A_geom.1, A_geom.2.1, A_geom.2.2} : Set (ℝ × ℝ)) ⊆ cellBox k := by
        rintro z (rfl | rfl | rfl) <;> simp [A_geom, cellBox]
      have hSubB : ({B_geom.1, B_geom.2.1, B_geom.2.2} : Set (ℝ × ℝ)) ⊆ cellBox k := by
        rintro z (rfl | rfl | rfl) <;> simp [B_geom, cellBox]
      let q_mid : ℝ × ℝ := (1 / 2 : ℝ) • P[(nxt k).val]'(nxt k).isLt + (1 / 2 : ℝ) • pOut k
      have hq_H : 0 < H_fn k q_mid := by
        dsimp only [q_mid]
        rw [hH_aff k _ _ (1 / 2) (1 / 2) (by norm_num), (hH_signs k).2.1]
        linarith [(hH_signs k).2.2.1]
      have hq_A : q_mid ∈ triHull2D A_geom := by
        rw [hTriBary2D A_geom q_mid]
        refine ⟨0, 1 / 2, 1 / 2, le_rfl, by norm_num, by norm_num, by norm_num, ?_⟩
        dsimp only [q_mid, A_geom]
        ext <;> dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      have hq_B : q_mid ∈ triHull2D B_geom := by
        rw [hTriBary2D B_geom q_mid]
        refine ⟨1 / 2, 1 / 2, 0, by norm_num, by norm_num, le_rfl, by norm_num, ?_⟩
        dsimp only [q_mid, B_geom]
        ext <;> dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      have hw_q : wRay P q_mid = 0 :=
        hBaseTriZeroWRay k (pOut k) hSubA (hDetShapeA k) q_mid ⟨hq_A, hq_H⟩
      let S_B : Set (ℝ × ℝ) := {z ∈ triHull2D B_geom | 0 < H_fn k z}
      rw [hWind.2.2.1 P hm S_B (hOutSliceConv k B_geom).isPreconnected
        (hOutSliceAvoidEdges k B_geom hSubB) x hx q_mid ⟨hq_B, hq_H⟩]
      exact hw_q

  
  have hThirdVertEar : ∀ (T_star : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (p q : ℝ × ℝ),
      0 < det2D (T_star.2.1 - T_star.1) (T_star.2.2 - T_star.1) →
      p ≠ q →
      p ∈ ({T_star.1, T_star.2.1, T_star.2.2} : Set (ℝ × ℝ)) →
      q ∈ ({T_star.1, T_star.2.1, T_star.2.2} : Set (ℝ × ℝ)) →
      ∃ w_star : ℝ × ℝ,
        ({T_star.1, T_star.2.1, T_star.2.2} : Set (ℝ × ℝ)) ⊆ {p, q, w_star} ∧
        det2D (q - p) (w_star - p) ≠ 0 := by
    intro T_star p q hdet hpq hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    · exact absurd rfl hpq
    · refine ⟨T_star.2.2, fun z hz => hz, ne_of_gt hdet⟩
    · refine ⟨T_star.2.1, ?_, ?_⟩
      · rintro z (rfl | rfl | rfl) <;> simp
      · intro h0; dsimp only [det2D, Prod.fst_sub, Prod.snd_sub] at h0 hdet; linarith
    · refine ⟨T_star.2.2, ?_, ?_⟩
      · rintro z (rfl | rfl | rfl) <;> simp
      · intro h0; dsimp only [det2D, Prod.fst_sub, Prod.snd_sub] at h0 hdet; linarith
    · exact absurd rfl hpq
    · refine ⟨T_star.1, ?_, ?_⟩
      · rintro z (rfl | rfl | rfl) <;> simp
      · intro h0; dsimp only [det2D, Prod.fst_sub, Prod.snd_sub] at h0 hdet; linarith
    · refine ⟨T_star.2.1, ?_, ?_⟩
      · rintro z (rfl | rfl | rfl) <;> simp
      · intro h0; dsimp only [det2D, Prod.fst_sub, Prod.snd_sub] at h0 hdet; linarith
    · refine ⟨T_star.1, ?_, ?_⟩
      · rintro z (rfl | rfl | rfl) <;> simp
      · intro h0; dsimp only [det2D, Prod.fst_sub, Prod.snd_sub] at h0 hdet; linarith
    · exact absurd rfl hpq

  
  have hCrossEarRib : ∀ T ∈ ear_idx.map (eval2DTri P), ∀ R ∈ rib,
      Disjoint (triInt2D T) (triInt2D R) ∧
      triHull2D T ∩ triHull2D R =
        convexHull ℝ (({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) ∩ {R.1, R.2.1, R.2.2}) := by
    intro T hT R hR
    obtain ⟨k, hSubR, ⟨j_out, hR21_out⟩, _, hShape⟩ := hRibClass R hR
    have hT_verts_P : T.1 ∈ P ∧ T.2.1 ∈ P ∧ T.2.2 ∈ P := by
      have h := hPT.2.1 T hT
      exact ⟨h.1, h.2.1, h.2.2.1⟩
    have hOutNotT : ∀ j : Fin m, pOut j ∉ ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) := by
      intro j hj
      have hmemP : pOut j ∈ P := by
        rcases hj with h1 | h2 | h3
        · exact h1 ▸ hT_verts_P.1
        · exact h2 ▸ hT_verts_P.2.1
        · exact h3 ▸ hT_verts_P.2.2
      obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmemP
      exact hpOut_ne_P ⟨idx, hidx⟩ j heq.symm
    have hInterTR : triHull2D T ∩ triHull2D R =
        convexHull ℝ (({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) ∩ {R.1, R.2.1, R.2.2}) := by
      apply Set.Subset.antisymm
      · intro x ⟨hxT, hxR⟩
        have hBoxH : ∀ v ∈ cellBox k, 0 ≤ H_fn k v := by
          obtain ⟨h0, h1, h2, h3⟩ := hH_signs k
          rintro v (rfl | rfl | rfl | rfl)
          · exact le_of_eq h0.symm
          · exact le_of_lt h2
          · exact le_of_eq h1.symm
          · exact le_of_lt h3
        have hsR : 0 ≤ H_fn k R.1 ∧ 0 ≤ H_fn k R.2.1 ∧ 0 ≤ H_fn k R.2.2 :=
          ⟨hBoxH _ (hSubR (by simp)), hBoxH _ (hSubR (by simp)), hBoxH _ (hSubR (by simp))⟩
        have hzfH := hZeroFaceHull (H_fn k) (hH_aff k) R (Or.inl hsR) x hxR
        have hHx_ge : 0 ≤ H_fn k x := hzfH.1 hsR
        have hHx_zero : H_fn k x = 0 := by
          rcases eq_or_lt_of_le hHx_ge with h0 | hpos
          · exact h0.symm
          · exfalso
            have hxSR : x ∈ {z ∈ triHull2D R | 0 < H_fn k z} := ⟨hxR, hpos⟩
            have hxNotEdge : x ∉ polyEdgeSet2D P :=
              Set.disjoint_left.mp (hOutSliceAvoidEdges k R hSubR) hxSR
            have hw0 : wRay P x = 0 := hOutSliceZeroWRay R hR k hShape x hxSR
            have hxDP : x ∈ ⋃ tr ∈ ear_idx.map (eval2DTri P), triHull2D tr :=
              Set.mem_iUnion₂.mpr ⟨T, hT, hxT⟩
            have hw1 : wRay P x = 1 := ((hPT.2.2.2.2.1 x hxNotEdge).1).mp hxDP
            omega
        have hxZR : x ∈ convexHull ℝ {v ∈ ({R.1, R.2.1, R.2.2} : Set (ℝ × ℝ)) | H_fn k v = 0} :=
          hzfH.2.2 hHx_zero
        obtain ⟨t_star, ht_star_mem, hk_t, hkn_t⟩ := hPolyEdges k
        let T_star := eval2DTri P t_star
        have hTstar_mem : T_star ∈ ear_idx.map (eval2DTri P) := List.mem_map_of_mem ht_star_mem
        have hDetStar : 0 < det2D (T_star.2.1 - T_star.1) (T_star.2.2 - T_star.1) :=
          hConfEar.2.1 T_star hTstar_mem
        let pk := P[k.val]'k.isLt
        let pkn := P[(nxt k).val]'(nxt k).isLt
        have hpk_star : pk ∈ ({T_star.1, T_star.2.1, T_star.2.2} : Set (ℝ × ℝ)) := by
          rcases hk_t with h | h | h
          · left; exact congrArg (fun i : Fin m => P[i.val]'i.isLt) h
          · right; left; exact congrArg (fun i : Fin m => P[i.val]'i.isLt) h
          · right; right; exact congrArg (fun i : Fin m => P[i.val]'i.isLt) h
        have hpkn_star : pkn ∈ ({T_star.1, T_star.2.1, T_star.2.2} : Set (ℝ × ℝ)) := by
          rcases hkn_t with h | h | h
          · left; exact congrArg (fun i : Fin m => P[i.val]'i.isLt) h
          · right; left; exact congrArg (fun i : Fin m => P[i.val]'i.isLt) h
          · right; right; exact congrArg (fun i : Fin m => P[i.val]'i.isLt) h
        have hp_ne : pk ≠ pkn := hSimple.2.1 k
        obtain ⟨w_star, hStarSub, hg_w_ne⟩ := hThirdVertEar T_star pk pkn hDetStar hp_ne hpk_star hpkn_star
        have hBaseCollapse : ∀ q_out : Fin m,
            R = (pk, pOut q_out, pkn) →
            x ∈ convexHull ℝ (({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) ∩ {R.1, R.2.1, R.2.2}) := by
          intro q_out hReq
          have hHq_pos : 0 < H_fn k (pOut q_out) := by
            have hv_box : pOut q_out ∈ cellBox k := hSubR (by rw [hReq]; simp)
            obtain ⟨h0, h1, h2, h3⟩ := hH_signs k
            rcases hv_box with h | h | h | h
            · exact absurd h (hpOut_ne_P k q_out)
            · rw [h]; exact h2
            · exact absurd h (hpOut_ne_P (nxt k) q_out)
            · rw [h]; exact h3
          have hZ_sub : {v ∈ ({R.1, R.2.1, R.2.2} : Set (ℝ × ℝ)) | H_fn k v = 0} ⊆ {pk, pkn} := by
            intro v ⟨hvR, hv0⟩
            rw [hReq] at hvR
            rcases hvR with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact absurd hv0 (ne_of_gt hHq_pos)
            · exact Or.inr rfl
          have hx_seg : x ∈ segment ℝ pk pkn := by
            rw [← convexHull_pair]
            exact convexHull_mono hZ_sub hxZR
          have hgx0 : det2D (pkn - pk) (x - pk) = 0 := by
            rw [segment_eq_image₂] at hx_seg
            rcases hx_seg with ⟨⟨a, b⟩, ⟨_, _, hab⟩, hx_eq⟩
            dsimp only at hab hx_eq
            have hxb : x - pk = b • (pkn - pk) := by
              rw [← hx_eq]
              have ha1 : a = 1 - b := by linarith
              rw [ha1]
              ext <;> dsimp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
                Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
            rw [hxb]
            dsimp only [det2D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
          have hxTstar : x ∈ triHull2D T_star :=
            (convex_convexHull ℝ _).segment_subset
              (subset_convexHull ℝ _ hpk_star) (subset_convexHull ℝ _ hpkn_star) hx_seg
          have hxInterEar : x ∈ convexHull ℝ
              (({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) ∩ {T_star.1, T_star.2.1, T_star.2.2}) := by
            rw [← hConfEar.2.2.2 T hT T_star hTstar_mem]
            exact ⟨hxT, hxTstar⟩
          by_cases hpk_T : pk ∈ ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) <;>
            by_cases hpkn_T : pkn ∈ ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ))
          · refine convexHull_mono ?_ (by rwa [convexHull_pair])
            rintro z (rfl | rfl)
            · exact ⟨hpk_T, by rw [hReq]; simp⟩
            · exact ⟨hpkn_T, by rw [hReq]; simp⟩
          · have hSub1 : ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) ∩ {T_star.1, T_star.2.1, T_star.2.2} ⊆
                {pk, w_star} := by
              rintro z ⟨hzT, hzS⟩
              rcases hStarSub hzS with rfl | rfl | h3
              · exact Or.inl rfl
              · exact absurd hzT hpkn_T
              · exact Or.inr h3
            have hx_pw := convexHull_mono hSub1 hxInterEar
            rw [convexHull_pair, segment_eq_image₂] at hx_pw
            rcases hx_pw with ⟨⟨a, b⟩, ⟨_, _, hab⟩, hx_eq⟩
            dsimp only at hab hx_eq
            have hxb : x - pk = b • (w_star - pk) := by
              rw [← hx_eq]
              have ha1 : a = 1 - b := by linarith
              rw [ha1]
              ext <;> dsimp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
                Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
            have hb0 : b = 0 := by
              rw [hxb] at hgx0
              have hd : det2D (pkn - pk) (b • (w_star - pk)) = b * det2D (pkn - pk) (w_star - pk) := by
                dsimp only [det2D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
              rw [hd] at hgx0
              exact (mul_eq_zero.mp hgx0).resolve_right hg_w_ne
            have hx_pk : x = pk := by
              have ha1 : a = 1 := by linarith
              rw [← hx_eq, ha1, hb0]; simp
            rw [hx_pk]
            exact subset_convexHull ℝ _ ⟨hpk_T, by rw [hReq]; simp⟩
          · have hSub2 : ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) ∩ {T_star.1, T_star.2.1, T_star.2.2} ⊆
                {pkn, w_star} := by
              rintro z ⟨hzT, hzS⟩
              rcases hStarSub hzS with rfl | rfl | h3
              · exact absurd hzT hpk_T
              · exact Or.inl rfl
              · exact Or.inr h3
            have hx_pw := convexHull_mono hSub2 hxInterEar
            rw [convexHull_pair, segment_eq_image₂] at hx_pw
            rcases hx_pw with ⟨⟨a, b⟩, ⟨_, _, hab⟩, hx_eq⟩
            dsimp only at hab hx_eq
            have hxb : x - pk = (pkn - pk) + b • (w_star - pkn) := by
              have ha1 : a = 1 - b := by linarith
              rw [← hx_eq, ha1]
              ext <;> dsimp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
                Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
            have hb0 : b = 0 := by
              rw [hxb] at hgx0
              have hd : det2D (pkn - pk) ((pkn - pk) + b • (w_star - pkn)) =
                  b * det2D (pkn - pk) (w_star - pk) := by
                dsimp only [det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
                  Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
              rw [hd] at hgx0
              exact (mul_eq_zero.mp hgx0).resolve_right hg_w_ne
            have hx_pkn : x = pkn := by
              have ha1 : a = 1 := by linarith
              rw [← hx_eq, ha1, hb0]; simp
            rw [hx_pkn]
            exact subset_convexHull ℝ _ ⟨hpkn_T, by rw [hReq]; simp⟩
          · exfalso
            have hSub0 : ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) ∩ {T_star.1, T_star.2.1, T_star.2.2} ⊆
                {w_star} := by
              rintro z ⟨hzT, hzS⟩
              rcases hStarSub hzS with rfl | rfl | h3
              · exact absurd hzT hpk_T
              · exact absurd hzT hpkn_T
              · exact h3
            have hx_w := convexHull_mono hSub0 hxInterEar
            rw [convexHull_singleton, Set.mem_singleton_iff] at hx_w
            rw [hx_w] at hgx0
            exact hg_w_ne hgx0
        rcases hShape with ⟨_, hReq⟩ | ⟨_, _, hReq⟩ | ⟨_, hReq⟩
        · exact hBaseCollapse k hReq
        · exact hBaseCollapse (nxt k) hReq
        · 
          have hZ_sub : {v ∈ ({R.1, R.2.1, R.2.2} : Set (ℝ × ℝ)) | H_fn k v = 0} ⊆ {pkn} := by
            intro v ⟨hvR, hv0⟩
            rw [hReq] at hvR
            rcases hvR with rfl | rfl | rfl
            · rfl
            · exact absurd hv0 (ne_of_gt (hH_signs k).2.2.1)
            · exact absurd hv0 (ne_of_gt (hH_signs k).2.2.2)
          have hx_pkn : x = pkn := by
            have h1 := convexHull_mono hZ_sub hxZR
            rwa [convexHull_singleton, Set.mem_singleton_iff] at h1
          rw [hx_pkn] at hxT ⊢
          have hxInterEar : pkn ∈ convexHull ℝ
              (({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) ∩ {T_star.1, T_star.2.1, T_star.2.2}) := by
            rw [← hConfEar.2.2.2 T hT T_star hTstar_mem]
            exact ⟨hxT, subset_convexHull ℝ _ hpkn_star⟩
          have hx_in_T : pkn ∈ ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) := by
            by_contra hx_not_T
            have hSub2 : ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) ∩ {T_star.1, T_star.2.1, T_star.2.2} ⊆
                {pk, w_star} := by
              rintro z ⟨hzT, hzS⟩
              rcases hStarSub hzS with rfl | rfl | h3
              · exact Or.inl rfl
              · exact absurd hzT hx_not_T
              · exact Or.inr h3
            have hx_pw := convexHull_mono hSub2 hxInterEar
            rw [convexHull_pair, segment_eq_image₂] at hx_pw
            rcases hx_pw with ⟨⟨a, b⟩, ⟨_, _, hab⟩, hx_eq⟩
            dsimp only at hab hx_eq
            have hxb : pkn - pk = b • (w_star - pk) := by
              rw [← hx_eq]
              have ha1 : a = 1 - b := by linarith
              rw [ha1]
              ext <;> dsimp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
                Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
            have hdet0 : det2D (pkn - pk) (w_star - pk) = 0 := by
              rw [hxb]
              dsimp only [det2D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
            exact hg_w_ne hdet0
          exact subset_convexHull ℝ _ ⟨hx_in_T, by rw [hReq]; dsimp only [pkn]; left; rfl⟩
      · exact Set.subset_inter (convexHull_mono Set.inter_subset_left)
          (convexHull_mono Set.inter_subset_right)
    refine ⟨?_, hInterTR⟩
    refine hOmitVertDisjInt T R hInterTR (Or.inr ⟨R.2.1, by simp, ?_⟩)
    rw [hR21_out]
    exact hOutNotT j_out

  
  have hEarNe12 : ∀ s ∈ ear_idx, s.1 ≠ s.2.1 := by
    intro s hs hEq
    have hdet := hConfEar.2.1 (eval2DTri P s) (List.mem_map_of_mem hs)
    dsimp only [eval2DTri] at hdet
    have hp_eq : P[s.2.1.val]'s.2.1.isLt = P[s.1.val]'s.1.isLt := by
      congr 1; exact (congrArg Fin.val hEq).symm
    rw [hp_eq, sub_self] at hdet
    dsimp only [det2D, Prod.fst_zero, Prod.snd_zero] at hdet
    linarith

  have hActAll : ∀ t ∈ all_tris,
      (t.1.val < P.length ∧ (pinchRoot = false ∨ 0 < t.1.val)) ∨
      (t.2.1.val < P.length ∧ (pinchRoot = false ∨ 0 < t.2.1.val)) ∨
      (t.2.2.val < P.length ∧ (pinchRoot = false ∨ 0 < t.2.2.val)) := by
    intro t ht
    have hmP : 3 ≤ P.length := hSimple.1
    rcases List.mem_append.mp ht with hEar | hRib
    · rcases List.mem_map.mp hEar with ⟨s, hs, rfl⟩
      have hne : s.1.val ≠ s.2.1.val := fun h => hEarNe12 s hs (Fin.ext h)
      dsimp only [castTriIdx]
      by_cases h0 : 0 < s.1.val
      · exact Or.inl ⟨s.1.isLt, Or.inr h0⟩
      · exact Or.inr (Or.inl ⟨s.2.1.isLt, Or.inr (by omega)⟩)
    · dsimp only [pnes_ribTris] at hRib
      rw [dif_pos hm] at hRib
      by_cases hpr : pinchRoot = false
      · rw [dif_pos hpr] at hRib
        rcases List.mem_flatMap.mp hRib with ⟨k, _, hpair⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
        rcases hpair with rfl | rfl
        · exact Or.inl ⟨k.isLt, Or.inl hpr⟩
        · exact Or.inl ⟨Nat.mod_lt _ hm_pos, Or.inl hpr⟩
      · rw [dif_neg hpr] at hRib
        rcases List.mem_append.mp hRib with hL | hEnd
        · rcases List.mem_append.mp hL with hStart | hMid
          · rw [List.mem_singleton] at hStart
            subst hStart
            exact Or.inr (Or.inr ⟨by dsimp only; omega, Or.inr (by dsimp only; omega)⟩)
          · rcases List.mem_flatMap.mp hMid with ⟨r, _, hpair⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
            rcases hpair with rfl | rfl
            · exact Or.inl ⟨by dsimp only; omega, Or.inr (by dsimp only; omega)⟩
            · exact Or.inl ⟨by dsimp only; omega, Or.inr (by dsimp only; omega)⟩
        · rw [List.mem_singleton] at hEnd
          subst hEnd
          exact Or.inl ⟨by dsimp only; omega, Or.inr (by dsimp only; omega)⟩

  have hEvalCast : ∀ s : Fin P.length × Fin P.length × Fin P.length,
      eval2DTri V2d (castTriIdx hSub s) = eval2DTri P s := by
    intro s
    dsimp only [eval2DTri, castTriIdx]
    rw [hGetIn s.1 _, hGetIn s.2.1 _, hGetIn s.2.2 _]

  have hMapAllEq : all_tris.map (eval2DTri V2d) = ear_idx.map (eval2DTri P) ++ rib := by
    dsimp only [all_tris, rib, ribTris]
    rw [List.map_append, List.map_map]
    congr 1
    apply List.map_congr_left
    intro s _
    exact hEvalCast s

  have hConfAll : IsConforming2DTriList (all_tris.map (eval2DTri V2d)) := by
    rw [hMapAllEq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hNil
      rw [List.append_eq_nil_iff, List.map_eq_nil_iff] at hNil
      exact hEarNe hNil.1
    · intro tr htr
      rcases List.mem_append.mp htr with h1 | h2
      · exact hConfEar.2.1 tr h1
      · exact hConfRib.2.1 tr h2
    · rw [List.pairwise_append]
      exact ⟨hConfEar.2.2.1, hConfRib.2.2.1, fun T hT R hR => (hCrossEarRib T hT R hR).1⟩
    · intro tr₁ htr₁ tr₂ htr₂
      rcases List.mem_append.mp htr₁ with h1 | h1 <;>
        rcases List.mem_append.mp htr₂ with h2 | h2
      · exact hConfEar.2.2.2 tr₁ h1 tr₂ h2
      · exact (hCrossEarRib tr₁ h1 tr₂ h2).2
      · rw [Set.inter_comm (triHull2D tr₁), (hCrossEarRib tr₂ h2 tr₁ h1).2]
        congr 1
        exact Set.inter_comm _ _
      · exact hConfRib.2.2.2 tr₁ h1 tr₂ h2

  
  let inTri : Fin V2d.length →
      (Fin V2d.length × Fin V2d.length × Fin V2d.length) → Prop :=
    fun u t => u = t.1 ∨ u = t.2.1 ∨ u = t.2.2

  have hCastInj : Function.Injective (castTriIdx hSub) := by
    intro s₁ s₂ hEq
    have h1 : s₁.1 = s₂.1 := Fin.ext (congrArg (fun t => t.1.val) hEq)
    have h2 : s₁.2.1 = s₂.2.1 := Fin.ext (congrArg (fun t => t.2.1.val) hEq)
    have h3 : s₁.2.2 = s₂.2.2 := Fin.ext (congrArg (fun t => t.2.2.val) hEq)
    exact Prod.ext h1 (Prod.ext h2 h3)

  have hRibCoverEdge : ∀ k : Fin m,
      ∃ t₂ ∈ ribTris,
        m ≤ t₂.2.1.val ∧
        inTri ⟨k.val, Nat.lt_of_lt_of_le k.isLt hSub⟩ t₂ ∧
        inTri ⟨(nxt k).val, Nat.lt_of_lt_of_le (nxt k).isLt hSub⟩ t₂ := by
    intro k
    dsimp only [ribTris, pnes_ribTris]
    rw [dif_pos hm]
    by_cases hpr : pinchRoot = false
    · rw [dif_pos hpr]
      have hV : V_ext.length = m := by simp [V_ext, pnes_extVerts, hpr, m]
      have hN : V2d.length = m + m := by simp [V2d, List.length_append, hV, m]
      let t₂ : Fin V2d.length × Fin V2d.length × Fin V2d.length :=
        (⟨k.val, by omega⟩, ⟨m + k.val, by omega⟩, ⟨(nxt k).val, by omega⟩)
      refine ⟨t₂, List.mem_flatMap.mpr ⟨k, List.mem_finRange k, List.mem_cons_self⟩,
        Nat.le_add_right m k.val, Or.inl rfl, Or.inr (Or.inr rfl)⟩
    · rw [dif_neg hpr]
      have hpr_t : pinchRoot = true := Bool.eq_true_of_not_eq_false hpr
      have hV : V_ext.length = m - 1 := by simp [V_ext, pnes_extVerts, hpr_t, m]
      have hN : V2d.length = m + (m - 1) := by simp [V2d, List.length_append, hV, m]
      by_cases hk0 : k.val = 0
      · let sTri : Fin V2d.length × Fin V2d.length × Fin V2d.length :=
          (⟨0, by omega⟩, ⟨m, by omega⟩, ⟨1, by omega⟩)
        have hnk1 : (nxt k).val = 1 := by rw [hNxtVal k]; split_ifs <;> omega
        refine ⟨sTri, List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _)),
          le_rfl, Or.inl (Fin.ext hk0), Or.inr (Or.inr (Fin.ext hnk1))⟩
      · by_cases hkLast : k.val + 1 = m
        · let eTri : Fin V2d.length × Fin V2d.length × Fin V2d.length :=
            (⟨m - 1, by omega⟩, ⟨m + (m - 2), by omega⟩, ⟨0, by omega⟩)
          have hnk0 : (nxt k).val = 0 := by rw [hNxtVal k, if_pos hkLast]
          refine ⟨eTri, List.mem_append_right _ (List.mem_singleton_self _),
            Nat.le_add_right m _, Or.inl (Fin.ext (by dsimp only [eTri]; omega)),
            Or.inr (Or.inr (Fin.ext hnk0))⟩
        · let r : Fin (m - 2) := ⟨k.val - 1, by omega⟩
          let aTri : Fin V2d.length × Fin V2d.length × Fin V2d.length :=
            (⟨r.val + 1, by omega⟩, ⟨m + r.val, by omega⟩, ⟨r.val + 2, by omega⟩)
          have hnk : (nxt k).val = r.val + 2 := by
            rw [hNxtVal k, if_neg hkLast]; dsimp only [r]; omega
          refine ⟨aTri, List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨r, List.mem_finRange r, List.mem_cons_self⟩)),
            Nat.le_add_right m _, Or.inl (Fin.ext (by dsimp only [aTri, r]; omega)),
            Or.inr (Or.inr (Fin.ext hnk))⟩

  have hTwoTris : ∀ (u v : Fin V2d.length)
      (t₀ : Fin V2d.length × Fin V2d.length × Fin V2d.length),
      u ≠ v →
      u.val < m →
      (pinchRoot = false ∨ 0 < u.val) →
      t₀ ∈ all_tris →
      inTri u t₀ →
      inTri v t₀ →
      ∃ t₁ ∈ all_tris, ∃ t₂ ∈ all_tris,
        t₁ ≠ t₂ ∧ inTri u t₁ ∧ inTri v t₁ ∧ inTri u t₂ ∧ inTri v t₂ := by
    intro u v t₀ huv hu_lt hu_act ht₀_all hu_t₀ hv_t₀
    have huv_val : u.val ≠ v.val := fun h => huv (Fin.ext h)
    by_cases hv_lt : v.val < m
    · let uP : Fin m := ⟨u.val, hu_lt⟩
      let vP : Fin m := ⟨v.val, hv_lt⟩
      have huvP : uP ≠ vP := fun h => huv_val (Fin.mk.inj h)
      by_cases hadj : v.val = (u.val + 1) % m ∨ u.val = (v.val + 1) % m
      · 
        have hPairForEdge : ∀ k : Fin m,
            ∃ t₁ ∈ all_tris, ∃ t₂ ∈ all_tris,
              t₁ ≠ t₂ ∧
              inTri ⟨k.val, Nat.lt_of_lt_of_le k.isLt hSub⟩ t₁ ∧
              inTri ⟨(nxt k).val, Nat.lt_of_lt_of_le (nxt k).isLt hSub⟩ t₁ ∧
              inTri ⟨k.val, Nat.lt_of_lt_of_le k.isLt hSub⟩ t₂ ∧
              inTri ⟨(nxt k).val, Nat.lt_of_lt_of_le (nxt k).isLt hSub⟩ t₂ := by
          intro k
          obtain ⟨s, hs, hk_s, hkn_s⟩ := hPolyEdges k
          let t₁ := castTriIdx hSub s
          have ht₁_all : t₁ ∈ all_tris := List.mem_append_left _ (List.mem_map_of_mem hs)
          have ht₁_u : inTri ⟨k.val, Nat.lt_of_lt_of_le k.isLt hSub⟩ t₁ := by
            rcases hk_s with h | h | h
            · have hv : k.val = s.1.val := congrArg Fin.val h; exact Or.inl (Fin.ext hv)
            · have hv : k.val = s.2.1.val := congrArg Fin.val h; exact Or.inr (Or.inl (Fin.ext hv))
            · have hv : k.val = s.2.2.val := congrArg Fin.val h; exact Or.inr (Or.inr (Fin.ext hv))
          have ht₁_v : inTri ⟨(nxt k).val, Nat.lt_of_lt_of_le (nxt k).isLt hSub⟩ t₁ := by
            rcases hkn_s with h | h | h
            · have hv : (nxt k).val = s.1.val := congrArg Fin.val h; exact Or.inl (Fin.ext hv)
            · have hv : (nxt k).val = s.2.1.val := congrArg Fin.val h; exact Or.inr (Or.inl (Fin.ext hv))
            · have hv : (nxt k).val = s.2.2.val := congrArg Fin.val h; exact Or.inr (Or.inr (Fin.ext hv))
          obtain ⟨t₂, ht₂_rib, ht₂_ge, ht₂_u, ht₂_v⟩ := hRibCoverEdge k
          have ht₂_all : t₂ ∈ all_tris := List.mem_append_right _ ht₂_rib
          have ht12_ne : t₁ ≠ t₂ := by
            intro hEq
            have hv21 : t₁.2.1.val = t₂.2.1.val := congrArg (fun t => t.2.1.val) hEq
            have hlt : t₁.2.1.val < m := s.2.1.isLt
            omega
          exact ⟨t₁, ht₁_all, t₂, ht₂_all, ht12_ne, ht₁_u, ht₁_v, ht₂_u, ht₂_v⟩
        rcases hadj with hvu | huv_mod
        · obtain ⟨t₁, ht₁, t₂, ht₂, hne, hu1, hv1, hu2, hv2⟩ := hPairForEdge uP
          have hu_eq : (⟨uP.val, Nat.lt_of_lt_of_le uP.isLt hSub⟩ : Fin V2d.length) = u :=
            Fin.ext rfl
          have hv_eq : (⟨(nxt uP).val, Nat.lt_of_lt_of_le (nxt uP).isLt hSub⟩ : Fin V2d.length) = v :=
            Fin.ext hvu.symm
          rw [hv_eq] at hv1 hv2
          rw [hu_eq] at hu1 hu2
          exact ⟨t₁, ht₁, t₂, ht₂, hne, hu1, hv1, hu2, hv2⟩
        · obtain ⟨t₁, ht₁, t₂, ht₂, hne, hv1, hu1, hv2, hu2⟩ := hPairForEdge vP
          have hv_eq : (⟨vP.val, Nat.lt_of_lt_of_le vP.isLt hSub⟩ : Fin V2d.length) = v :=
            Fin.ext rfl
          have hu_eq : (⟨(nxt vP).val, Nat.lt_of_lt_of_le (nxt vP).isLt hSub⟩ : Fin V2d.length) = u :=
            Fin.ext huv_mod.symm
          rw [hu_eq] at hu1 hu2
          rw [hv_eq] at hv1 hv2
          exact ⟨t₁, ht₁, t₂, ht₂, hne, hu1, hv1, hu2, hv2⟩
      · 
        rcases not_or.mp hadj with ⟨hn1, hn2⟩
        have ht₀_not_rib : t₀ ∉ ribTris := by
          intro hRib
          dsimp only [ribTris, pnes_ribTris] at hRib
          rw [dif_pos hm] at hRib
          by_cases hpr : pinchRoot = false
          · rw [dif_pos hpr] at hRib
            rcases List.mem_flatMap.mp hRib with ⟨k, _, hpair⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
            rcases hpair with rfl | rfl
            · rcases hu_t₀ with h | h | h <;> rcases hv_t₀ with g | g | g
              · exact huv (h.trans g.symm)
              · have := congrArg Fin.val g; dsimp only at this; omega
              · have hu' := congrArg Fin.val h; have hv' := congrArg Fin.val g
                dsimp only at hu' hv'; exact hn1 (hv'.trans (by rw [hu']))
              · have := congrArg Fin.val h; dsimp only at this; omega
              · exact huv (h.trans g.symm)
              · have := congrArg Fin.val h; dsimp only at this; omega
              · have hu' := congrArg Fin.val h; have hv' := congrArg Fin.val g
                dsimp only at hu' hv'; exact hn2 (hu'.trans (by rw [hv']))
              · have := congrArg Fin.val g; dsimp only at this; omega
              · exact huv (h.trans g.symm)
            · have hu_only : u.val = (k.val + 1) % m := by
                rcases hu_t₀ with h | h | h <;>
                  (have hv' := congrArg Fin.val h; dsimp only at hv'; omega)
              have hv_only : v.val = (k.val + 1) % m := by
                rcases hv_t₀ with g | g | g <;>
                  (have hv' := congrArg Fin.val g; dsimp only at hv'; omega)
              exact huv_val (hu_only.trans hv_only.symm)
          · rw [dif_neg hpr] at hRib
            rcases List.mem_append.mp hRib with hL | hEnd
            · rcases List.mem_append.mp hL with hStart | hMid
              · rw [List.mem_singleton] at hStart; subst hStart
                have hm1 : (0 + 1) % m = 1 := Nat.mod_eq_of_lt (by omega)
                rcases hu_t₀ with h | h | h <;> rcases hv_t₀ with g | g | g
                · exact huv (h.trans g.symm)
                · have := congrArg Fin.val g; dsimp only at this; omega
                · have hu' := congrArg Fin.val h; have hv' := congrArg Fin.val g
                  dsimp only at hu' hv'; rw [hu', hv'] at hn1; exact hn1 hm1.symm
                · have := congrArg Fin.val h; dsimp only at this; omega
                · exact huv (h.trans g.symm)
                · have := congrArg Fin.val h; dsimp only at this; omega
                · have hu' := congrArg Fin.val h; have hv' := congrArg Fin.val g
                  dsimp only at hu' hv'; rw [hu', hv'] at hn2; exact hn2 hm1.symm
                · have := congrArg Fin.val g; dsimp only at this; omega
                · exact huv (h.trans g.symm)
              · rcases List.mem_flatMap.mp hMid with ⟨r, _, hpair⟩
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
                rcases hpair with rfl | rfl
                · have hmod : (r.val + 1 + 1) % m = r.val + 2 := Nat.mod_eq_of_lt (by omega)
                  rcases hu_t₀ with h | h | h <;> rcases hv_t₀ with g | g | g
                  · exact huv (h.trans g.symm)
                  · have := congrArg Fin.val g; dsimp only at this; omega
                  · have hu' := congrArg Fin.val h; have hv' := congrArg Fin.val g
                    dsimp only at hu' hv'; rw [hu', hv'] at hn1; exact hn1 hmod.symm
                  · have := congrArg Fin.val h; dsimp only at this; omega
                  · exact huv (h.trans g.symm)
                  · have := congrArg Fin.val h; dsimp only at this; omega
                  · have hu' := congrArg Fin.val h; have hv' := congrArg Fin.val g
                    dsimp only at hu' hv'; rw [hu', hv'] at hn2; exact hn2 hmod.symm
                  · have := congrArg Fin.val g; dsimp only at this; omega
                  · exact huv (h.trans g.symm)
                · have hu_only : u.val = r.val + 2 := by
                    rcases hu_t₀ with h | h | h <;>
                      (have hv' := congrArg Fin.val h; dsimp only at hv'; omega)
                  have hv_only : v.val = r.val + 2 := by
                    rcases hv_t₀ with g | g | g <;>
                      (have hv' := congrArg Fin.val g; dsimp only at hv'; omega)
                  exact huv_val (hu_only.trans hv_only.symm)
            · rw [List.mem_singleton] at hEnd; subst hEnd
              have hmod : (m - 1 + 1) % m = 0 := by
                have : m - 1 + 1 = m := by omega
                rw [this, Nat.mod_self]
              rcases hu_t₀ with h | h | h <;> rcases hv_t₀ with g | g | g
              · exact huv (h.trans g.symm)
              · have := congrArg Fin.val g; dsimp only at this; omega
              · have hu' := congrArg Fin.val h; have hv' := congrArg Fin.val g
                dsimp only at hu' hv'; rw [hu', hv'] at hn1; exact hn1 hmod.symm
              · have := congrArg Fin.val h; dsimp only at this; omega
              · exact huv (h.trans g.symm)
              · have := congrArg Fin.val h; dsimp only at this; omega
              · have hu' := congrArg Fin.val h; have hv' := congrArg Fin.val g
                dsimp only at hu' hv'; rw [hu', hv'] at hn2; exact hn2 hmod.symm
              · have := congrArg Fin.val g; dsimp only at this; omega
              · exact huv (h.trans g.symm)
        have ht₀_ear : t₀ ∈ ear_idx.map (castTriIdx hSub) := by
          rcases List.mem_append.mp ht₀_all with hE | hR
          · exact hE
          · exact absurd hR ht₀_not_rib
        rcases List.mem_map.mp ht₀_ear with ⟨s₀, hs₀_mem, rfl⟩
        have hu_s₀ : uP = s₀.1 ∨ uP = s₀.2.1 ∨ uP = s₀.2.2 := by
          rcases hu_t₀ with h | h | h
          · have hv : u.val = s₀.1.val := congrArg Fin.val h; exact Or.inl (Fin.ext hv)
          · have hv : u.val = s₀.2.1.val := congrArg Fin.val h; exact Or.inr (Or.inl (Fin.ext hv))
          · have hv : u.val = s₀.2.2.val := congrArg Fin.val h; exact Or.inr (Or.inr (Fin.ext hv))
        have hv_s₀ : vP = s₀.1 ∨ vP = s₀.2.1 ∨ vP = s₀.2.2 := by
          rcases hv_t₀ with h | h | h
          · have hv : v.val = s₀.1.val := congrArg Fin.val h; exact Or.inl (Fin.ext hv)
          · have hv : v.val = s₀.2.1.val := congrArg Fin.val h; exact Or.inr (Or.inl (Fin.ext hv))
          · have hv : v.val = s₀.2.2.val := congrArg Fin.val h; exact Or.inr (Or.inr (Fin.ext hv))
        have hex_s₁ : ∃ s₁ ∈ ear_idx, s₁ ≠ s₀ ∧
            (uP = s₁.1 ∨ uP = s₁.2.1 ∨ uP = s₁.2.2) ∧
            (vP = s₁.1 ∨ vP = s₁.2.1 ∨ vP = s₁.2.2) := by
          by_contra hNoOther
          have hUniq : ∃! s, s ∈ ear_idx ∧
              (uP = s.1 ∨ uP = s.2.1 ∨ uP = s.2.2) ∧
              (vP = s.1 ∨ vP = s.2.1 ∨ vP = s.2.2) := by
            refine ⟨s₀, ⟨hs₀_mem, hu_s₀, hv_s₀⟩, ?_⟩
            intro s ⟨hs_m, hs_u, hs_v⟩
            by_contra hne
            exact hNoOther ⟨s, hs_m, hne, hs_u, hs_v⟩
          exact hadj (hUniqEar uP vP huvP hUniq)
        obtain ⟨s₁, hs₁_mem, hs10_ne, hu_s₁, hv_s₁⟩ := hex_s₁
        let t₁ := castTriIdx hSub s₁
        have hu_t₁ : inTri u t₁ := by
          rcases hu_s₁ with h | h | h
          · have hv : u.val = s₁.1.val := congrArg Fin.val h; exact Or.inl (Fin.ext hv)
          · have hv : u.val = s₁.2.1.val := congrArg Fin.val h; exact Or.inr (Or.inl (Fin.ext hv))
          · have hv : u.val = s₁.2.2.val := congrArg Fin.val h; exact Or.inr (Or.inr (Fin.ext hv))
        have hv_t₁ : inTri v t₁ := by
          rcases hv_s₁ with h | h | h
          · have hv : v.val = s₁.1.val := congrArg Fin.val h; exact Or.inl (Fin.ext hv)
          · have hv : v.val = s₁.2.1.val := congrArg Fin.val h; exact Or.inr (Or.inl (Fin.ext hv))
          · have hv : v.val = s₁.2.2.val := congrArg Fin.val h; exact Or.inr (Or.inr (Fin.ext hv))
        exact ⟨castTriIdx hSub s₀, ht₀_all, t₁,
          List.mem_append_left _ (List.mem_map_of_mem hs₁_mem),
          fun h => hs10_ne (hCastInj h.symm), hu_t₀, hv_t₀, hu_t₁, hv_t₁⟩
    · 
      have hv_ge : m ≤ v.val := Nat.le_of_not_lt hv_lt
      have ht₀_rib : t₀ ∈ ribTris := by
        rcases List.mem_append.mp ht₀_all with hEar | hRib
        · exfalso
          rcases List.mem_map.mp hEar with ⟨s, _, rfl⟩
          rcases hv_t₀ with h | h | h
          · have hv' := congrArg Fin.val h; dsimp only [castTriIdx] at hv'
            have : s.1.val < m := s.1.isLt; omega
          · have hv' := congrArg Fin.val h; dsimp only [castTriIdx] at hv'
            have : s.2.1.val < m := s.2.1.isLt; omega
          · have hv' := congrArg Fin.val h; dsimp only [castTriIdx] at hv'
            have : s.2.2.val < m := s.2.2.isLt; omega
        · exact hRib
      dsimp only [ribTris, pnes_ribTris] at ht₀_rib
      rw [dif_pos hm] at ht₀_rib
      by_cases hpr : pinchRoot = false
      · 
        rw [dif_pos hpr] at ht₀_rib
        have hV : V_ext.length = m := by simp [V_ext, pnes_extVerts, hpr, m]
        have hN : V2d.length = m + m := by simp [V2d, List.length_append, hV, m]
        let fA : Fin m → Fin V2d.length × Fin V2d.length × Fin V2d.length := fun k =>
          (⟨k.val, by omega⟩, ⟨m + k.val, by omega⟩, ⟨(nxt k).val, by omega⟩)
        let fB : Fin m → Fin V2d.length × Fin V2d.length × Fin V2d.length := fun k =>
          (⟨(nxt k).val, by omega⟩, ⟨m + k.val, by omega⟩, ⟨m + (nxt k).val, by omega⟩)
        have hfA_mem : ∀ k : Fin m, fA k ∈ all_tris := fun k => by
          refine List.mem_append_right _ ?_
          dsimp only [pnes_ribTris]; rw [dif_pos hm, dif_pos hpr]
          exact List.mem_flatMap.mpr ⟨k, List.mem_finRange k, List.mem_cons_self⟩
        have hfB_mem : ∀ k : Fin m, fB k ∈ all_tris := fun k => by
          refine List.mem_append_right _ ?_
          dsimp only [pnes_ribTris]; rw [dif_pos hm, dif_pos hpr]
          exact List.mem_flatMap.mpr ⟨k, List.mem_finRange k, List.Mem.tail _ List.mem_cons_self⟩
        have hfAB_ne : ∀ k₁ k₂ : Fin m, fA k₁ ≠ fB k₂ := by
          intro k₁ k₂ hEq
          have hv22 := congrArg (fun t => t.2.2.val) hEq
          dsimp only [fA, fB] at hv22
          have : (nxt k₁).val < m := (nxt k₁).isLt
          omega
        rcases List.mem_flatMap.mp ht₀_rib with ⟨k, _, hpair⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
        rcases hpair with rfl | rfl
        · have hv_eq : v = (fA k).2.1 := by
            rcases hv_t₀ with h | h | h
            · have hv' := congrArg Fin.val h; dsimp only [m] at hv' hv_ge; omega
            · exact h
            · have hv' := congrArg Fin.val h; dsimp only at hv'
              have : (k.val + 1) % P.length < P.length := Nat.mod_lt _ (by dsimp only [m] at hm_pos; exact hm_pos)
              dsimp only [m] at hv_ge; omega
          rcases hu_t₀ with h | h | h
          · refine ⟨fA k, hfA_mem k, fB (prv k), hfB_mem (prv k), hfAB_ne k (prv k),
              Or.inl h, Or.inr (Or.inl hv_eq), ?_, ?_⟩
            · left
              have hp : (nxt (prv k)).val = k.val := congrArg Fin.val (hPrvNxt k)
              exact Fin.ext ((congrArg Fin.val h).trans hp.symm)
            · right; right
              have hp : (nxt (prv k)).val = k.val := congrArg Fin.val (hPrvNxt k)
              exact Fin.ext ((congrArg Fin.val hv_eq).trans (by dsimp only [fA, fB]; omega))
          · have hu' := congrArg Fin.val h; dsimp only [m] at hu' hu_lt; omega
          · refine ⟨fA k, hfA_mem k, fB k, hfB_mem k, hfAB_ne k k,
              Or.inr (Or.inr h), Or.inr (Or.inl hv_eq),
              Or.inl h, Or.inr (Or.inl hv_eq)⟩
        · have hu_eq : u = (fB k).1 := by
            rcases hu_t₀ with h | h | h
            · exact h
            · have hu' := congrArg Fin.val h; dsimp only [m] at hu' hu_lt; omega
            · have hu' := congrArg Fin.val h; dsimp only [m] at hu' hu_lt; omega
          rcases hv_t₀ with g | g | g
          · have hv' := congrArg Fin.val g; dsimp only at hv'
            have : (k.val + 1) % P.length < P.length := Nat.mod_lt _ (by dsimp only [m] at hm_pos; exact hm_pos)
            dsimp only [m] at hv_ge; omega
          · refine ⟨fA k, hfA_mem k, fB k, hfB_mem k, hfAB_ne k k,
              Or.inr (Or.inr hu_eq), Or.inr (Or.inl g),
              Or.inl hu_eq, Or.inr (Or.inl g)⟩
          · refine ⟨fA (nxt k), hfA_mem (nxt k), fB k, hfB_mem k, hfAB_ne (nxt k) k,
              Or.inl hu_eq, Or.inr (Or.inl g),
              Or.inl hu_eq, Or.inr (Or.inr g)⟩
      · 
        rw [dif_neg hpr] at ht₀_rib
        have hpr_t : pinchRoot = true := Bool.eq_true_of_not_eq_false hpr
        have hu_pos : 0 < u.val := by
          rcases hu_act with hpf | hp
          · exact absurd hpf hpr
          · exact hp
        have hV : V_ext.length = m - 1 := by simp [V_ext, pnes_extVerts, hpr_t, m]
        have hN : V2d.length = m + (m - 1) := by simp [V2d, List.length_append, hV, m]
        let sTri : Fin V2d.length × Fin V2d.length × Fin V2d.length :=
          (⟨0, by omega⟩, ⟨m, by omega⟩, ⟨1, by omega⟩)
        let eTri : Fin V2d.length × Fin V2d.length × Fin V2d.length :=
          (⟨m - 1, by omega⟩, ⟨m + (m - 2), by omega⟩, ⟨0, by omega⟩)
        let fA : Fin (m - 2) → Fin V2d.length × Fin V2d.length × Fin V2d.length := fun r =>
          (⟨r.val + 1, by omega⟩, ⟨m + r.val, by omega⟩, ⟨r.val + 2, by omega⟩)
        let fB : Fin (m - 2) → Fin V2d.length × Fin V2d.length × Fin V2d.length := fun r =>
          (⟨r.val + 2, by omega⟩, ⟨m + r.val, by omega⟩, ⟨m + r.val + 1, by omega⟩)
        have hsTri_mem : sTri ∈ all_tris := by
          refine List.mem_append_right _ ?_
          dsimp only [pnes_ribTris]; rw [dif_pos hm, dif_neg hpr]
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _))
        have heTri_mem : eTri ∈ all_tris := by
          refine List.mem_append_right _ ?_
          dsimp only [pnes_ribTris]; rw [dif_pos hm, dif_neg hpr]
          exact List.mem_append_right _ (List.mem_singleton_self _)
        have hfA_mem : ∀ r : Fin (m - 2), fA r ∈ all_tris := fun r => by
          refine List.mem_append_right _ ?_
          dsimp only [pnes_ribTris]; rw [dif_pos hm, dif_neg hpr]
          exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨r, List.mem_finRange r, List.mem_cons_self⟩))
        have hfB_mem : ∀ r : Fin (m - 2), fB r ∈ all_tris := fun r => by
          refine List.mem_append_right _ ?_
          dsimp only [pnes_ribTris]; rw [dif_pos hm, dif_neg hpr]
          exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨r, List.mem_finRange r, List.Mem.tail _ List.mem_cons_self⟩))
        rcases List.mem_append.mp ht₀_rib with hL | hEnd
        · rcases List.mem_append.mp hL with hStart | hMid
          · rw [List.mem_singleton] at hStart; subst hStart
            have hu1 : u.val = 1 := by
              rcases hu_t₀ with h | h | h <;>
                (have hv' := congrArg Fin.val h; dsimp only [m] at hv' hu_pos hu_lt; omega)
            have hvm : v.val = m := by
              rcases hv_t₀ with g | g | g <;>
                (have hv' := congrArg Fin.val g; dsimp only [m] at hv' hv_ge ⊢; omega)
            let r₀ : Fin (m - 2) := ⟨0, by omega⟩
            refine ⟨sTri, hsTri_mem, fA r₀, hfA_mem r₀, ?_,
              Or.inr (Or.inr (Fin.ext (by dsimp only [sTri]; omega))),
              Or.inr (Or.inl (Fin.ext (by dsimp only [sTri]; omega))),
              Or.inl (Fin.ext (by dsimp only [fA, r₀]; omega)),
              Or.inr (Or.inl (Fin.ext (by dsimp only [fA, r₀]; omega)))⟩
            intro hEq; have hv' := congrArg (fun t => t.1.val) hEq; dsimp only [sTri, fA, r₀] at hv'; omega
          · rcases List.mem_flatMap.mp hMid with ⟨r, _, hpair⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
            rcases hpair with rfl | rfl
            · have hv_mr : v.val = m + r.val := by
                rcases hv_t₀ with g | g | g <;>
                  (have hv' := congrArg Fin.val g; dsimp only [m] at hv' hv_ge ⊢; omega)
              rcases hu_t₀ with h | h | h
              · have hu_r1 : u.val = r.val + 1 := congrArg Fin.val h
                by_cases hr0 : r.val = 0
                · refine ⟨sTri, hsTri_mem, fA r, hfA_mem r, ?_,
                    Or.inr (Or.inr (Fin.ext (by dsimp only [sTri]; omega))),
                    Or.inr (Or.inl (Fin.ext (by dsimp only [sTri]; omega))),
                    Or.inl (Fin.ext (by dsimp only [fA]; omega)),
                    Or.inr (Or.inl (Fin.ext (by dsimp only [fA]; omega)))⟩
                  intro hEq; have hv' := congrArg (fun t => t.1.val) hEq; dsimp only [sTri, fA] at hv'; omega
                · let r' : Fin (m - 2) := ⟨r.val - 1, by dsimp only [m]; omega⟩
                  refine ⟨fA r, hfA_mem r, fB r', hfB_mem r', ?_,
                    Or.inl (Fin.ext (by dsimp only [fA]; omega)),
                    Or.inr (Or.inl (Fin.ext (by dsimp only [fA]; omega))),
                    Or.inl (Fin.ext (by dsimp only [fB, r']; omega)),
                    Or.inr (Or.inr (Fin.ext (by dsimp only [fB, r']; omega)))⟩
                  intro hEq; have hv' := congrArg (fun t => t.2.2.val) hEq; dsimp only [fA, fB, r', m] at hv'; omega
              · have hu' := congrArg Fin.val h; dsimp only [m] at hu' hu_lt; omega
              · have hu_r2 : u.val = r.val + 2 := congrArg Fin.val h
                refine ⟨fA r, hfA_mem r, fB r, hfB_mem r, ?_,
                  Or.inr (Or.inr (Fin.ext (by dsimp only [fA]; omega))),
                  Or.inr (Or.inl (Fin.ext (by dsimp only [fA]; omega))),
                  Or.inl (Fin.ext (by dsimp only [fB]; omega)),
                  Or.inr (Or.inl (Fin.ext (by dsimp only [fB]; omega)))⟩
                intro hEq; have hv' := congrArg (fun t => t.2.2.val) hEq; dsimp only [fA, fB, m] at hv'; omega
            · have hu_r2 : u.val = r.val + 2 := by
                rcases hu_t₀ with h | h | h <;>
                  (have hv' := congrArg Fin.val h; dsimp only [m] at hv' hu_lt; omega)
              rcases hv_t₀ with g | g | g
              · have hv' := congrArg Fin.val g; dsimp only [m] at hv' hv_ge; omega
              · have hv_mr : v.val = m + r.val := by
                  have hv' := congrArg Fin.val g; dsimp only [m] at hv' ⊢; omega
                refine ⟨fA r, hfA_mem r, fB r, hfB_mem r, ?_,
                  Or.inr (Or.inr (Fin.ext (by dsimp only [fA]; omega))),
                  Or.inr (Or.inl (Fin.ext (by dsimp only [fA]; omega))),
                  Or.inl (Fin.ext (by dsimp only [fB]; omega)),
                  Or.inr (Or.inl (Fin.ext (by dsimp only [fB]; omega)))⟩
                intro hEq; have hv' := congrArg (fun t => t.2.2.val) hEq; dsimp only [fA, fB, m] at hv'; omega
              · have hv_mr1 : v.val = m + r.val + 1 := by
                  have hv' := congrArg Fin.val g; dsimp only [m] at hv' ⊢; omega
                by_cases hr_next : r.val + 1 < m - 2
                · let r' : Fin (m - 2) := ⟨r.val + 1, hr_next⟩
                  refine ⟨fA r', hfA_mem r', fB r, hfB_mem r, ?_,
                    Or.inl (Fin.ext (by dsimp only [fA, r']; omega)),
                    Or.inr (Or.inl (Fin.ext (by dsimp only [fA, r']; omega))),
                    Or.inl (Fin.ext (by dsimp only [fB]; omega)),
                    Or.inr (Or.inr (Fin.ext (by dsimp only [fB]; omega)))⟩
                  intro hEq; have hv' := congrArg (fun t => t.2.2.val) hEq; dsimp only [fA, fB, r', m] at hv'; omega
                · have hr_eq : r.val + 1 = m - 2 := by dsimp only [m] at hr_next ⊢; omega
                  refine ⟨eTri, heTri_mem, fB r, hfB_mem r, ?_,
                    Or.inl (Fin.ext (by dsimp only [eTri]; omega)),
                    Or.inr (Or.inl (Fin.ext (by dsimp only [eTri]; omega))),
                    Or.inl (Fin.ext (by dsimp only [fB]; omega)),
                    Or.inr (Or.inr (Fin.ext (by dsimp only [fB]; omega)))⟩
                  intro hEq; have hv' := congrArg (fun t => t.2.2.val) hEq; dsimp only [eTri, fB] at hv'; omega
        · rw [List.mem_singleton] at hEnd; subst hEnd
          have hu_last : u.val = m - 1 := by
            rcases hu_t₀ with h | h | h <;>
              (have hv' := congrArg Fin.val h; dsimp only [m] at hv' hu_pos hu_lt ⊢; omega)
          have hv_last : v.val = m + (m - 2) := by
            rcases hv_t₀ with g | g | g <;>
              (have hv' := congrArg Fin.val g; dsimp only [m] at hv' hv_ge ⊢; omega)
          let r' : Fin (m - 2) := ⟨m - 3, by omega⟩
          refine ⟨eTri, heTri_mem, fB r', hfB_mem r', ?_,
            Or.inl (Fin.ext (by dsimp only [eTri]; omega)),
            Or.inr (Or.inl (Fin.ext (by dsimp only [eTri]; omega))),
            Or.inl (Fin.ext (by dsimp only [fB, r']; omega)),
            Or.inr (Or.inr (Fin.ext (by dsimp only [fB, r']; omega)))⟩
          intro hEq; have hv' := congrArg (fun t => t.2.2.val) hEq; dsimp only [eTri, fB, r'] at hv'; omega

  have hBdryAll : ∀ f : Fin V2d.length × Fin V2d.length,
      f.1 ≠ f.2 →
      (∃! t : Fin V2d.length × Fin V2d.length × Fin V2d.length,
        t ∈ all_tris ∧ inTri f.1 t ∧ inTri f.2 t) →
      (P.length ≤ f.1.val ∨ (pinchRoot = true ∧ f.1.val = 0)) ∧
      (P.length ≤ f.2.val ∨ (pinchRoot = true ∧ f.2.val = 0)) := by
    have hInactOfUniq : ∀ u v : Fin V2d.length,
        u ≠ v →
        (∃! t, t ∈ all_tris ∧ inTri u t ∧ inTri v t) →
        P.length ≤ u.val ∨ (pinchRoot = true ∧ u.val = 0) := by
      intro u v huv ⟨t₀, ⟨ht₀_m, ht₀_u, ht₀_v⟩, ht₀_uniq⟩
      by_cases hge : P.length ≤ u.val
      · exact Or.inl hge
      · right
        have hu_lt : u.val < m := Nat.lt_of_not_ge hge
        by_contra hNotPinch0
        have hu_act : pinchRoot = false ∨ 0 < u.val := by
          cases hpr : pinchRoot
          · exact Or.inl rfl
          · right
            by_contra hu0
            have hu_zero : u.val = 0 := by omega
            exact hNotPinch0 ⟨hpr, hu_zero⟩
        obtain ⟨t₁, ht₁, t₂, ht₂, ht12, hu1, hv1, hu2, hv2⟩ :=
          hTwoTris u v t₀ huv hu_lt hu_act ht₀_m ht₀_u ht₀_v
        have h1 : t₁ = t₀ := ht₀_uniq t₁ ⟨ht₁, hu1, hv1⟩
        have h2 : t₂ = t₀ := ht₀_uniq t₂ ⟨ht₂, hu2, hv2⟩
        exact ht12 (h1.trans h2.symm)
    intro f hne hex
    refine ⟨hInactOfUniq f.1 f.2 hne hex, hInactOfUniq f.2 f.1 hne.symm ?_⟩
    obtain ⟨t₀, ⟨ht₀_m, ht₀_1, ht₀_2⟩, ht₀_uniq⟩ := hex
    exact ⟨t₀, ⟨ht₀_m, ht₀_2, ht₀_1⟩, fun t ⟨hm_t, h2_t, h1_t⟩ => ht₀_uniq t ⟨hm_t, h1_t, h2_t⟩⟩

  exact ⟨hNodupAll, hActAll, hConfAll, hBdryAll⟩


theorem miter_ribbon_polyhedral_segs_avoid_clearance : ∀ (P : List (ℝ × ℝ)) (pinchRoot : Bool)
      (segs_avoid : List ((ℝ × ℝ) × (ℝ × ℝ))) (D_P : Set (ℝ × ℝ)),
      IsSimplePoly2D P →
      IsCompact D_P →
      D_P.Nonempty →
      polyEdgeSet2D P ⊆ D_P →
      (∀ x ∈ D_P,
        x ∈ (⋃ s ∈ segs_avoid, segment ℝ s.1 s.2) →
        pinchRoot = true ∧ P[0]? = some x) →
      ∃ η₂ : ℝ, 0 < η₂ ∧
        ∀ η ∈ Set.Ioo (0 : ℝ) η₂,
          ∀ x ∈ (⋃ t ∈ (pnes_ribTris P pinchRoot η).map (eval2DTri (P ++ pnes_extVerts P pinchRoot η)), triHull2D t),
            x ∈ (⋃ s ∈ segs_avoid, segment ℝ s.1 s.2) →
            pinchRoot = true ∧ P[0]? = some x :=
by
  intro P pinchRoot segs_avoid D_P hSimple hCompDP _hNeDP hEdgeSub hAvoidAll
  have hm : 3 ≤ P.length := hSimple.1
  have h0 : 0 < P.length := by omega
  have h1 : 1 < P.length := by omega
  have h2 : 2 < P.length := by omega
  have hm1 : P.length - 1 < P.length := by omega

  
  have hCompSeg : ∀ a b : ℝ × ℝ, IsCompact (segment ℝ a b) := by
    intro a b
    rw [← convexHull_pair a b]
    exact Set.Finite.isCompact_convexHull ℝ (by simp)

  have hTriInEdgeThick : ∀ (a b : ℝ × ℝ) (δ η : ℝ),
      0 < η → 2 * η < δ →
      ∀ (z₁ z₂ z₃ : ℝ × ℝ) (w₁ w₂ w₃ : ℝ × ℝ),
        z₁ ∈ segment ℝ a b → z₂ ∈ segment ℝ a b → z₃ ∈ segment ℝ a b →
        ‖w₁‖ ≤ 2 → ‖w₂‖ ≤ 2 → ‖w₃‖ ≤ 2 →
        triHull2D (z₁ + η • w₁, z₂ + η • w₂, z₃ + η • w₃) ⊆
          Metric.thickening δ (segment ℝ a b) := by
    intro a b δ η hη h2η z₁ z₂ z₃ w₁ w₂ w₃ hz₁ hz₂ hz₃ hw₁ hw₂ hw₃
    have hShift : ∀ (z : ℝ × ℝ) (w : ℝ × ℝ),
        z ∈ segment ℝ a b → ‖w‖ ≤ 2 → z + η • w ∈ Metric.thickening δ (segment ℝ a b) := by
      intro z w hz hw
      rw [Metric.mem_thickening_iff]
      refine ⟨z, hz, ?_⟩
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hη]
      nlinarith
    unfold triHull2D
    refine convexHull_min ?_ ((convex_segment a b).thickening δ)
    intro y hy
    rcases hy with rfl | rfl | hy3
    · exact hShift z₁ w₁ hz₁ hw₁
    · exact hShift z₂ w₂ hz₂ hw₂
    · rw [Set.mem_singleton_iff.mp hy3]
      exact hShift z₃ w₃ hz₃ hw₃

  
  have hOutNorm : ∀ j : Fin P.length, ‖pnes_outNormal P j‖ ≤ 1 := by
    intro j
    let jn : Fin P.length := ⟨(j.val + 1) % P.length, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
    let u : ℝ × ℝ := P[jn.val]'jn.isLt - P[j.val]'j.isLt
    have hu_ne : u ≠ 0 := by
      intro hu0
      apply hSimple.2.1 j
      dsimp only [u, jn] at hu0
      exact (sub_eq_zero.mp hu0).symm
    have hu_sq_pos : 0 < u.1 ^ 2 + u.2 ^ 2 := by
      by_contra hgt
      have hle : u.1 ^ 2 + u.2 ^ 2 ≤ 0 := le_of_not_gt hgt
      have h10 : u.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
      have h20 : u.2 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
      exact hu_ne (Prod.ext h10 h20)
    let r : ℝ := pnes_eucNorm2D u
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hu_sq_pos
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hr_sq : r ^ 2 = u.1 ^ 2 + u.2 ^ 2 := Real.sq_sqrt (le_of_lt hu_sq_pos)
    have hsum1 : (u.2 / r) ^ 2 + (-u.1 / r) ^ 2 = 1 := by
      field_simp [hr_ne]
      linarith [hr_sq]
    have habs1 : |u.2 / r| ≤ 1 := by
      have hsq : |u.2 / r| ^ 2 ≤ 1 := by
        rw [sq_abs]
        nlinarith [sq_nonneg (-u.1 / r), hsum1]
      nlinarith [abs_nonneg (u.2 / r)]
    have habs2 : |-u.1 / r| ≤ 1 := by
      have hsq : |-u.1 / r| ^ 2 ≤ 1 := by
        rw [sq_abs]
        nlinarith [sq_nonneg (u.2 / r), hsum1]
      nlinarith [abs_nonneg (-u.1 / r)]
    change ‖(u.2 / r, -u.1 / r)‖ ≤ 1
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le habs1 habs2

  have hBisNorm : ∀ k : Fin P.length, ‖pnes_bisector P k‖ ≤ 2 := by
    intro k
    unfold pnes_bisector
    exact le_trans (norm_add_le _ _)
      (by linarith [hOutNorm ⟨(k.val + P.length - 1) % P.length,
        Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩, hOutNorm k])

  
  have hGetP : ∀ (pr : Bool) (η : ℝ)
      (i : Fin (P ++ pnes_extVerts P pr η).length) (hi : i.val < P.length),
      (P ++ pnes_extVerts P pr η)[i.val]'i.isLt = P[i.val]'hi := by
    intro pr η i hi
    exact List.getElem_append_left hi

  have hGetExtFalse : ∀ (η : ℝ) (k : Fin P.length)
      (i : Fin (P ++ pnes_extVerts P false η).length),
      i.val = P.length + k.val →
      (P ++ pnes_extVerts P false η)[i.val]'i.isLt =
        P[k.val]'k.isLt + η • pnes_bisector P k := by
    intro η k i hi
    have hge : P.length ≤ i.val := by omega
    rw [List.getElem_append_right hge]
    simp only [pnes_extVerts, Bool.false_eq_true, ↓reduceIte, List.getElem_ofFn]
    congr 1
    · congr 1; omega
    · congr 2; exact Fin.ext (by dsimp; omega)

  have hGetExtTrue : ∀ (η : ℝ) (r : ℕ) (hr1 : r + 1 < P.length)
      (i : Fin (P ++ pnes_extVerts P true η).length),
      i.val = P.length + r →
      (P ++ pnes_extVerts P true η)[i.val]'i.isLt =
        P[r + 1]'hr1 + η • pnes_bisector P ⟨r + 1, hr1⟩ := by
    intro η r hr1 i hi
    have hge : P.length ≤ i.val := by omega
    rw [List.getElem_append_right hge]
    simp only [pnes_extVerts, ↓reduceIte, List.getElem_drop, List.getElem_ofFn]
    congr 1
    · congr 1; omega
    · congr 2; exact Fin.ext (by dsimp; omega)

  have hEdgeMem : ∀ k : Fin P.length,
      segment ℝ (P[k.val]'k.isLt)
        (P[(k.val + 1) % P.length]'(Nat.mod_lt _ h0)) ⊆ polyEdgeSet2D P := by
    intro k
    exact Set.subset_iUnion
      (fun i : Fin P.length =>
        segment ℝ (P[i.val]'i.isLt)
          (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) k

  have hRibFalseThick : ∀ (δ η : ℝ), 0 < η → 2 * η < δ →
      ∀ T ∈ (pnes_ribTris P false η).map (eval2DTri (P ++ pnes_extVerts P false η)),
        triHull2D T ⊆ Metric.thickening δ (polyEdgeSet2D P) := by
    intro δ η hη h2η T hT
    rcases List.mem_map.mp hT with ⟨t, ht, hT_eq⟩
    subst hT_eq
    unfold pnes_ribTris at ht
    simp only [hm, ↓reduceDIte, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with ⟨k, ht1 | ht2⟩
    · let kn : Fin P.length := ⟨(k.val + 1) % P.length, Nat.mod_lt _ h0⟩
      have hv1 : (eval2DTri (P ++ pnes_extVerts P false η) t).1 = P[k.val]'k.isLt := by
        rw [ht1]; exact hGetP false η _ k.isLt
      have hv2 : (eval2DTri (P ++ pnes_extVerts P false η) t).2.1 =
          P[k.val]'k.isLt + η • pnes_bisector P k := by
        rw [ht1]; exact hGetExtFalse η k _ rfl
      have hv3 : (eval2DTri (P ++ pnes_extVerts P false η) t).2.2 = P[kn.val]'kn.isLt := by
        rw [ht1]; exact hGetP false η _ kn.isLt
      refine Set.Subset.trans ?_ (Metric.thickening_subset_of_subset δ (hEdgeMem k))
      have hEqT : eval2DTri (P ++ pnes_extVerts P false η) t =
          (P[k.val]'k.isLt + η • (0 : ℝ × ℝ),
           P[k.val]'k.isLt + η • pnes_bisector P k,
           P[kn.val]'kn.isLt + η • (0 : ℝ × ℝ)) := by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · dsimp only; rw [smul_zero, add_zero]; exact hv1
        · dsimp only; exact hv2
        · dsimp only; rw [smul_zero, add_zero]; exact hv3
      rw [hEqT]
      exact hTriInEdgeThick _ _ δ η hη h2η _ _ _ _ _ _
        (left_mem_segment ℝ _ _) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
        (by simp) (hBisNorm k) (by simp)
    · let kn : Fin P.length := ⟨(k.val + 1) % P.length, Nat.mod_lt _ h0⟩
      have hv1 : (eval2DTri (P ++ pnes_extVerts P false η) t).1 = P[kn.val]'kn.isLt := by
        rw [ht2]; exact hGetP false η _ kn.isLt
      have hv2 : (eval2DTri (P ++ pnes_extVerts P false η) t).2.1 =
          P[k.val]'k.isLt + η • pnes_bisector P k := by
        rw [ht2]; exact hGetExtFalse η k _ rfl
      have hv3 : (eval2DTri (P ++ pnes_extVerts P false η) t).2.2 =
          P[kn.val]'kn.isLt + η • pnes_bisector P kn := by
        rw [ht2]; exact hGetExtFalse η kn _ rfl
      refine Set.Subset.trans ?_ (Metric.thickening_subset_of_subset δ (hEdgeMem k))
      have hEqT : eval2DTri (P ++ pnes_extVerts P false η) t =
          (P[kn.val]'kn.isLt + η • (0 : ℝ × ℝ),
           P[k.val]'k.isLt + η • pnes_bisector P k,
           P[kn.val]'kn.isLt + η • pnes_bisector P kn) := by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · dsimp only; rw [smul_zero, add_zero]; exact hv1
        · dsimp only; exact hv2
        · dsimp only; exact hv3
      rw [hEqT]
      exact hTriInEdgeThick _ _ δ η hη h2η _ _ _ _ _ _
        (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
        (by simp) (hBisNorm k) (hBisNorm kn)

  
  let P₀ : ℝ × ℝ := P[0]'h0
  let v₁ : ℝ × ℝ := P[1]'h1 - P₀
  let v₂ : ℝ × ℝ := P[P.length - 1]'hm1 - P₀
  let E_mid : Set (ℝ × ℝ) :=
    ⋃ r : Fin (P.length - 2),
      segment ℝ (P[r.val + 1]'(by omega)) (P[r.val + 2]'(by omega))

  have hP0_opt : P[0]? = some P₀ := List.getElem?_eq_getElem h0

  have hClosed_Emid : IsClosed E_mid :=
    isClosed_iUnion_of_finite (fun r => (hCompSeg _ _).isClosed)

  have hEmid_sub : E_mid ⊆ polyEdgeSet2D P := by
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨r, hxr⟩
    have hr1 : r.val + 1 < P.length := by omega
    have hr2_mod : (r.val + 1 + 1) % P.length = r.val + 2 :=
      Nat.mod_eq_of_lt (by omega)
    have hEqSeg : segment ℝ (P[r.val + 1]'hr1) (P[r.val + 2]'(by omega)) =
        segment ℝ (P[r.val + 1]'hr1) (P[(r.val + 1 + 1) % P.length]'(Nat.mod_lt _ h0)) := by
      congr 2
      exact hr2_mod.symm
    rw [hEqSeg] at hxr
    exact hEdgeMem ⟨r.val + 1, hr1⟩ hxr

  have hP0_not_Emid : P₀ ∉ E_mid := by
    intro hmem
    rcases Set.mem_iUnion.mp hmem with ⟨r, hxr⟩
    have hmod1 : (0 + 1) % P.length = 1 := Nat.mod_eq_of_lt h1
    have hP0_e0 : P₀ ∈ segment ℝ (P[0]'h0) (P[(0 + 1) % P.length]'(Nat.mod_lt _ h0)) :=
      left_mem_segment ℝ _ _
    rcases Nat.eq_zero_or_pos r.val with hr0 | hr_pos
    · have hmod2 : (0 + 2) % P.length = 2 := Nat.mod_eq_of_lt h2
      have hxr' : P₀ ∈ segment ℝ (P[(0 + 1) % P.length]'(Nat.mod_lt _ h0))
          (P[(0 + 2) % P.length]'(Nat.mod_lt _ h0)) := by
        have hEqSeg : segment ℝ (P[r.val + 1]'(by omega)) (P[r.val + 2]'(by omega)) =
            segment ℝ (P[(0 + 1) % P.length]'(Nat.mod_lt _ h0))
              (P[(0 + 2) % P.length]'(Nat.mod_lt _ h0)) := by
          congr 2 <;> omega
        rwa [← hEqSeg]
      have hHit := hSimple.2.2.1 ⟨0, h0⟩ ⟨hP0_e0, hxr'⟩
      exact hSimple.2.1 ⟨0, h0⟩ (Set.mem_singleton_iff.mp hHit)
    · let ik : Fin P.length := ⟨r.val + 1, by omega⟩
      have hik_mod : (ik.val + 1) % P.length = r.val + 2 := by
        dsimp only [ik]
        exact Nat.mod_eq_of_lt (by omega)
      have hxr' : P₀ ∈ segment ℝ (P[ik.val]'ik.isLt)
          (P[(ik.val + 1) % P.length]'(Nat.mod_lt _ h0)) := by
        have hEqSeg : segment ℝ (P[r.val + 1]'(by omega)) (P[r.val + 2]'(by omega)) =
            segment ℝ (P[ik.val]'ik.isLt)
              (P[(ik.val + 1) % P.length]'(Nat.mod_lt _ h0)) := by
          congr 2
          exact hik_mod.symm
        rwa [← hEqSeg]
      have hDisj := hSimple.2.2.2 ⟨0, h0⟩ ik
        (by dsimp [ik]; omega)
        (by dsimp [ik]; rw [hmod1]; omega)
        (by dsimp; rw [hik_mod]; omega)
      exact Set.disjoint_left.mp hDisj hP0_e0 hxr'

  have hv1_ne : v₁ ≠ 0 := by
    intro hv0
    have hEq : P[0]'h0 = P[1]'h1 := (sub_eq_zero.mp hv0).symm
    have hmod1 : (0 + 1) % P.length = 1 := Nat.mod_eq_of_lt h1
    apply hSimple.2.1 ⟨0, h0⟩
    rw [hEq]
    congr 1
    exact hmod1.symm

  have hv2_ne : v₂ ≠ 0 := by
    intro hv0
    have hEq : P[P.length - 1]'hm1 = P[0]'h0 := sub_eq_zero.mp hv0
    have hmodL : (P.length - 1 + 1) % P.length = 0 := by
      rw [show P.length - 1 + 1 = P.length from by omega, Nat.mod_self]
    apply hSimple.2.1 ⟨P.length - 1, hm1⟩
    rw [hEq]
    congr 1
    exact hmodL.symm

  have hSeg_v1 : segment ℝ P₀ (P₀ + v₁) ⊆ polyEdgeSet2D P := by
    have hsum : P₀ + v₁ = P[1]'h1 := add_sub_cancel _ _
    have hmod1 : (0 + 1) % P.length = 1 := Nat.mod_eq_of_lt h1
    rw [hsum]
    have hEqSeg : segment ℝ P₀ (P[1]'h1) =
        segment ℝ (P[0]'h0) (P[(0 + 1) % P.length]'(Nat.mod_lt _ h0)) := by
      dsimp only [P₀]
      congr 2
      exact hmod1.symm
    rw [hEqSeg]
    exact hEdgeMem ⟨0, h0⟩

  have hSeg_v2 : segment ℝ P₀ (P₀ + v₂) ⊆ polyEdgeSet2D P := by
    have hsum : P₀ + v₂ = P[P.length - 1]'hm1 := add_sub_cancel _ _
    have hmodL : (P.length - 1 + 1) % P.length = 0 := by
      rw [show P.length - 1 + 1 = P.length from by omega, Nat.mod_self]
    rw [hsum, segment_symm]
    have hEqSeg : segment ℝ (P[P.length - 1]'hm1) P₀ =
        segment ℝ (P[P.length - 1]'hm1)
          (P[(P.length - 1 + 1) % P.length]'(Nat.mod_lt _ h0)) := by
      dsimp only [P₀]
      congr 2
      exact hmodL.symm
    rw [hEqSeg]
    exact hEdgeMem ⟨P.length - 1, hm1⟩

  have hRibTrueDecomp : ∀ (δ η : ℝ), 0 < η → 2 * η < δ →
      ∀ T ∈ (pnes_ribTris P true η).map (eval2DTri (P ++ pnes_extVerts P true η)),
        triHull2D T ⊆ Metric.thickening δ (polyEdgeSet2D P) ∧
        (triHull2D T ⊆ Metric.thickening δ E_mid ∨
          (∃ w : ℝ × ℝ, ‖w‖ ≤ 2 ∧
            (triHull2D T = convexHull ℝ ({P₀, P₀ + v₁, P₀ + v₁ + η • w} : Set (ℝ × ℝ)) ∨
             triHull2D T = convexHull ℝ ({P₀, P₀ + v₂, P₀ + v₂ + η • w} : Set (ℝ × ℝ))))) := by
    intro δ η hη h2η T hT
    rcases List.mem_map.mp hT with ⟨t, ht, hT_eq⟩
    subst hT_eq
    unfold pnes_ribTris at ht
    simp only [hm, Bool.true_eq_false, ↓reduceDIte,
      List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with (ht_s | ⟨r, ht_m1 | ht_m2⟩) | ht_e
    · 
      have hv_t1 : (eval2DTri (P ++ pnes_extVerts P true η) t).1 = P₀ := by
        rw [ht_s]; exact hGetP true η _ h0
      have hv_t2 : (eval2DTri (P ++ pnes_extVerts P true η) t).2.1 =
          P[1]'h1 + η • pnes_bisector P ⟨1, h1⟩ := by
        rw [ht_s]; exact hGetExtTrue η 0 h1 _ (Nat.add_zero P.length).symm
      have hv_t3 : (eval2DTri (P ++ pnes_extVerts P true η) t).2.2 = P[1]'h1 := by
        rw [ht_s]; exact hGetP true η _ h1
      have hP1_eq : P[1]'h1 = P₀ + v₁ := (add_sub_cancel _ _).symm
      constructor
      · refine Set.Subset.trans ?_ (Metric.thickening_subset_of_subset δ hSeg_v1)
        have hEqT : eval2DTri (P ++ pnes_extVerts P true η) t =
            (P₀ + η • (0 : ℝ × ℝ),
             (P₀ + v₁) + η • pnes_bisector P ⟨1, h1⟩,
             (P₀ + v₁) + η • (0 : ℝ × ℝ)) := by
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · dsimp only; rw [smul_zero, add_zero]; exact hv_t1
          · dsimp only; rw [← hP1_eq]; exact hv_t2
          · dsimp only; rw [smul_zero, add_zero, ← hP1_eq]; exact hv_t3
        rw [hEqT]
        exact hTriInEdgeThick _ _ δ η hη h2η _ _ _ _ _ _
          (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
          (by simp) (hBisNorm ⟨1, h1⟩) (by simp)
      · right
        refine ⟨pnes_bisector P ⟨1, h1⟩, hBisNorm ⟨1, h1⟩, Or.inl ?_⟩
        unfold triHull2D
        rw [hv_t1, hv_t2, hv_t3, hP1_eq]
        congr 1
        ext z
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
    · 
      have hr1 : r.val + 1 < P.length := by omega
      have hr2 : r.val + 2 < P.length := by omega
      have hv_t1 : (eval2DTri (P ++ pnes_extVerts P true η) t).1 = P[r.val + 1]'hr1 := by
        rw [ht_m1]; exact hGetP true η _ hr1
      have hv_t2 : (eval2DTri (P ++ pnes_extVerts P true η) t).2.1 =
          P[r.val + 1]'hr1 + η • pnes_bisector P ⟨r.val + 1, hr1⟩ := by
        rw [ht_m1]; exact hGetExtTrue η r.val hr1 _ rfl
      have hv_t3 : (eval2DTri (P ++ pnes_extVerts P true η) t).2.2 = P[r.val + 2]'hr2 := by
        rw [ht_m1]; exact hGetP true η _ hr2
      have hSubMid : triHull2D (eval2DTri (P ++ pnes_extVerts P true η) t) ⊆
          Metric.thickening δ E_mid := by
        have hSegIn : segment ℝ (P[r.val + 1]'hr1) (P[r.val + 2]'hr2) ⊆ E_mid :=
          Set.subset_iUnion
            (fun r' : Fin (P.length - 2) =>
              segment ℝ (P[r'.val + 1]'(by omega)) (P[r'.val + 2]'(by omega))) r
        refine Set.Subset.trans ?_ (Metric.thickening_subset_of_subset δ hSegIn)
        have hEqT : eval2DTri (P ++ pnes_extVerts P true η) t =
            (P[r.val + 1]'hr1 + η • (0 : ℝ × ℝ),
             P[r.val + 1]'hr1 + η • pnes_bisector P ⟨r.val + 1, hr1⟩,
             P[r.val + 2]'hr2 + η • (0 : ℝ × ℝ)) := by
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · dsimp only; rw [smul_zero, add_zero]; exact hv_t1
          · dsimp only; exact hv_t2
          · dsimp only; rw [smul_zero, add_zero]; exact hv_t3
        rw [hEqT]
        exact hTriInEdgeThick _ _ δ η hη h2η _ _ _ _ _ _
          (left_mem_segment ℝ _ _) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
          (by simp) (hBisNorm ⟨r.val + 1, hr1⟩) (by simp)
      exact ⟨Set.Subset.trans hSubMid (Metric.thickening_subset_of_subset δ hEmid_sub),
        Or.inl hSubMid⟩
    · 
      have hr1 : r.val + 1 < P.length := by omega
      have hr2 : r.val + 2 < P.length := by omega
      have hv_t1 : (eval2DTri (P ++ pnes_extVerts P true η) t).1 = P[r.val + 2]'hr2 := by
        rw [ht_m2]; exact hGetP true η _ hr2
      have hv_t2 : (eval2DTri (P ++ pnes_extVerts P true η) t).2.1 =
          P[r.val + 1]'hr1 + η • pnes_bisector P ⟨r.val + 1, hr1⟩ := by
        rw [ht_m2]; exact hGetExtTrue η r.val hr1 _ rfl
      have hv_t3 : (eval2DTri (P ++ pnes_extVerts P true η) t).2.2 =
          P[r.val + 2]'hr2 + η • pnes_bisector P ⟨r.val + 2, hr2⟩ := by
        rw [ht_m2]; exact hGetExtTrue η (r.val + 1) hr2 _ (by dsimp; omega)
      have hSubMid : triHull2D (eval2DTri (P ++ pnes_extVerts P true η) t) ⊆
          Metric.thickening δ E_mid := by
        have hSegIn : segment ℝ (P[r.val + 1]'hr1) (P[r.val + 2]'hr2) ⊆ E_mid :=
          Set.subset_iUnion
            (fun r' : Fin (P.length - 2) =>
              segment ℝ (P[r'.val + 1]'(by omega)) (P[r'.val + 2]'(by omega))) r
        refine Set.Subset.trans ?_ (Metric.thickening_subset_of_subset δ hSegIn)
        have hEqT : eval2DTri (P ++ pnes_extVerts P true η) t =
            (P[r.val + 2]'hr2 + η • (0 : ℝ × ℝ),
             P[r.val + 1]'hr1 + η • pnes_bisector P ⟨r.val + 1, hr1⟩,
             P[r.val + 2]'hr2 + η • pnes_bisector P ⟨r.val + 2, hr2⟩) := by
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · dsimp only; rw [smul_zero, add_zero]; exact hv_t1
          · dsimp only; exact hv_t2
          · dsimp only; exact hv_t3
        rw [hEqT]
        exact hTriInEdgeThick _ _ δ η hη h2η _ _ _ _ _ _
          (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
          (by simp) (hBisNorm ⟨r.val + 1, hr1⟩) (hBisNorm ⟨r.val + 2, hr2⟩)
      exact ⟨Set.Subset.trans hSubMid (Metric.thickening_subset_of_subset δ hEmid_sub),
        Or.inl hSubMid⟩
    · 
      have hm2_1 : (P.length - 2) + 1 = P.length - 1 := by omega
      have hv_t1 : (eval2DTri (P ++ pnes_extVerts P true η) t).1 = P[P.length - 1]'hm1 := by
        rw [ht_e]; exact hGetP true η _ hm1
      have hv_t2 : (eval2DTri (P ++ pnes_extVerts P true η) t).2.1 =
          P[P.length - 1]'hm1 + η • pnes_bisector P ⟨P.length - 1, hm1⟩ := by
        have hraw : (eval2DTri (P ++ pnes_extVerts P true η) t).2.1 =
            P[(P.length - 2) + 1]'(by omega) +
              η • pnes_bisector P ⟨(P.length - 2) + 1, by omega⟩ :=
          hGetExtTrue η (P.length - 2) (by omega) t.2.1 (by rw [ht_e])
        have hfin : (⟨(P.length - 2) + 1, by omega⟩ : Fin P.length) = ⟨P.length - 1, hm1⟩ :=
          Fin.ext hm2_1
        have hpt : P[(P.length - 2) + 1]'(by omega) = P[P.length - 1]'hm1 := by congr 1
        rw [hraw, hpt, hfin]
      have hv_t3 : (eval2DTri (P ++ pnes_extVerts P true η) t).2.2 = P₀ := by
        rw [ht_e]; exact hGetP true η _ h0
      have hPm1_eq : P[P.length - 1]'hm1 = P₀ + v₂ := (add_sub_cancel _ _).symm
      constructor
      · refine Set.Subset.trans ?_ (Metric.thickening_subset_of_subset δ hSeg_v2)
        have hEqT : eval2DTri (P ++ pnes_extVerts P true η) t =
            ((P₀ + v₂) + η • (0 : ℝ × ℝ),
             (P₀ + v₂) + η • pnes_bisector P ⟨P.length - 1, hm1⟩,
             P₀ + η • (0 : ℝ × ℝ)) := by
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · dsimp only; rw [smul_zero, add_zero, ← hPm1_eq]; exact hv_t1
          · dsimp only; rw [← hPm1_eq]; exact hv_t2
          · dsimp only; rw [smul_zero, add_zero]; exact hv_t3
        rw [hEqT]
        exact hTriInEdgeThick _ _ δ η hη h2η _ _ _ _ _ _
          (right_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
          (by simp) (hBisNorm ⟨P.length - 1, hm1⟩) (by simp)
      · right
        refine ⟨pnes_bisector P ⟨P.length - 1, hm1⟩, hBisNorm ⟨P.length - 1, hm1⟩, Or.inr ?_⟩
        unfold triHull2D
        rw [hv_t1, hv_t2, hv_t3, hPm1_eq]
        congr 1
        ext z
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto

  
  have hSegSplit : ∀ (p q : ℝ × ℝ), P₀ ∈ segment ℝ p q →
      segment ℝ p q ⊆ segment ℝ P₀ p ∪ segment ℝ P₀ q := by
    intro p q hP0_in x hx
    rw [segment_eq_image'] at hP0_in hx ⊢
    rw [segment_eq_image' ℝ P₀ q]
    rcases hP0_in with ⟨τ₀, ⟨hτ₀_0, hτ₀_1⟩, hP0_eq⟩
    rcases hx with ⟨τ, ⟨hτ_0, hτ_1⟩, rfl⟩
    rcases le_or_gt τ τ₀ with hle | hgt
    · left
      rcases eq_or_lt_of_le hτ₀_0 with rfl | hτ₀_pos
      · have hτz : τ = 0 := le_antisymm hle hτ_0
        subst hτz
        refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
        rw [← hP0_eq]
        simp
      · have hτ₀_ne : τ₀ ≠ 0 := ne_of_gt hτ₀_pos
        refine ⟨(τ₀ - τ) / τ₀, ⟨div_nonneg (by linarith) (le_of_lt hτ₀_pos),
          (div_le_one hτ₀_pos).mpr (by linarith)⟩, ?_⟩
        rw [← hP0_eq]
        ext <;> dsimp <;> field_simp [hτ₀_ne] <;> ring
    · right
      have h1τ₀_pos : 0 < 1 - τ₀ := by linarith
      have h1τ₀_ne : 1 - τ₀ ≠ 0 := ne_of_gt h1τ₀_pos
      refine ⟨(τ - τ₀) / (1 - τ₀), ⟨div_nonneg (by linarith) (le_of_lt h1τ₀_pos),
        (div_le_one h1τ₀_pos).mpr (by linarith)⟩, ?_⟩
      rw [← hP0_eq]
      ext <;> dsimp <;> field_simp [h1τ₀_ne] <;> ring

  
  have hConeRay : ∀ (q v : ℝ × ℝ),
      v ≠ 0 →
      segment ℝ P₀ q ∩ segment ℝ P₀ (P₀ + v) ⊆ {P₀} →
      ∃ η_cone : ℝ, 0 < η_cone ∧
        ∀ η ∈ Set.Ioo (0 : ℝ) η_cone, ∀ w : ℝ × ℝ, ‖w‖ ≤ 2 →
          convexHull ℝ ({P₀, P₀ + v, P₀ + v + η • w} : Set (ℝ × ℝ)) ∩ segment ℝ P₀ q ⊆ {P₀} := by
    intro q v hv hInter
    let d_q : ℝ × ℝ := q - P₀
    let L_v : ℝ := v.1 ^ 2 + v.2 ^ 2
    let S_v : ℝ := |v.1| + |v.2|
    have hLv_pos : 0 < L_v := by
      by_contra hgt
      have hle : L_v ≤ 0 := le_of_not_gt hgt
      have hv10 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
      have hv20 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
      exact hv (Prod.ext hv10 hv20)
    have hSv_pos : 0 < S_v := by
      by_contra hgt
      have hle : S_v ≤ 0 := le_of_not_gt hgt
      have ha1 : |v.1| = 0 := by linarith [abs_nonneg v.1, abs_nonneg v.2]
      have ha2 : |v.2| = 0 := by linarith [abs_nonneg v.1, abs_nonneg v.2]
      exact hv (Prod.ext (abs_eq_zero.mp ha1) (abs_eq_zero.mp ha2))
    have hWBounds : ∀ w : ℝ × ℝ, ‖w‖ ≤ 2 →
        |pnes_dot2D w v| ≤ 2 * S_v ∧ |det2D v w| ≤ 2 * S_v := by
      intro w hw
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hw
      have hw1 : |w.1| ≤ 2 := le_trans (le_max_left _ _) hw
      have hw2 : |w.2| ≤ 2 := le_trans (le_max_right _ _) hw
      constructor
      · calc |pnes_dot2D w v|
            = |w.1 * v.1 + w.2 * v.2| := rfl
          _ ≤ |w.1 * v.1| + |w.2 * v.2| := abs_add_le _ _
          _ = |w.1| * |v.1| + |w.2| * |v.2| := by rw [abs_mul, abs_mul]
          _ ≤ 2 * |v.1| + 2 * |v.2| :=
              add_le_add (mul_le_mul_of_nonneg_right hw1 (abs_nonneg _))
                (mul_le_mul_of_nonneg_right hw2 (abs_nonneg _))
          _ = 2 * S_v := by dsimp only [S_v]; ring
      · calc |det2D v w|
            = |v.1 * w.2 + -(v.2 * w.1)| := by dsimp only [det2D]; ring_nf
          _ ≤ |v.1 * w.2| + |-(v.2 * w.1)| := abs_add_le _ _
          _ = |v.1| * |w.2| + |v.2| * |w.1| := by rw [abs_neg, abs_mul, abs_mul]
          _ ≤ |v.1| * 2 + |v.2| * 2 :=
              add_le_add (mul_le_mul_of_nonneg_left hw2 (abs_nonneg _))
                (mul_le_mul_of_nonneg_left hw1 (abs_nonneg _))
          _ = 2 * S_v := by dsimp only [S_v]; ring
    have hDotLin : ∀ (a b : ℝ) (u₁ u₂ : ℝ × ℝ),
        pnes_dot2D (a • u₁ + b • u₂) v = a * pnes_dot2D u₁ v + b * pnes_dot2D u₂ v := by
      intro a b u₁ u₂
      dsimp only [pnes_dot2D]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hDetLin : ∀ (a b : ℝ) (u₁ u₂ : ℝ × ℝ),
        det2D v (a • u₁ + b • u₂) = a * det2D v u₁ + b * det2D v u₂ := by
      intro a b u₁ u₂
      dsimp only [det2D]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hDotSmul : ∀ (θ : ℝ) (u : ℝ × ℝ), pnes_dot2D (θ • u) v = θ * pnes_dot2D u v := by
      intro θ u
      dsimp only [pnes_dot2D]
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hDetSmul : ∀ (θ : ℝ) (u : ℝ × ℝ), det2D v (θ • u) = θ * det2D v u := by
      intro θ u
      dsimp only [det2D]
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hdot_vv : pnes_dot2D v v = L_v := by dsimp only [pnes_dot2D, L_v]; ring
    have hdet_vv : det2D v v = 0 := by dsimp only [det2D]; ring
    rcases le_or_gt (pnes_dot2D d_q v) 0 with hdot_le | hdot_pos
    · 
      let η_cone : ℝ := L_v / (4 * S_v)
      have hη_cone_pos : 0 < η_cone := div_pos hLv_pos (by linarith)
      refine ⟨η_cone, hη_cone_pos, ?_⟩
      intro η hη w hw
      let C_A : Set (ℝ × ℝ) := {y | y = P₀ ∨ 0 < pnes_dot2D (y - P₀) v}
      have hConvCA : Convex ℝ C_A := by
        intro y₁ hy₁ y₂ hy₂ a b ha hb hab
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1; simpa using hy₂
        · rcases eq_or_lt_of_le hb with rfl | hb_pos
          · have ha1 : a = 1 := by linarith
            subst ha1; simpa using hy₁
          · have hsub : (a • y₁ + b • y₂) - P₀ = a • (y₁ - P₀) + b • (y₂ - P₀) := by
              calc (a • y₁ + b • y₂) - P₀
                  = (a • y₁ + b • y₂) - (a + b) • P₀ := by rw [hab, one_smul]
                _ = a • (y₁ - P₀) + b • (y₂ - P₀) := by
                    rw [add_smul, smul_sub, smul_sub]; abel
            rcases hy₁ with rfl | hy₁_pos <;> rcases hy₂ with rfl | hy₂_pos
            · left; rw [← add_smul, hab, one_smul]
            · right
              rw [hsub, hDotLin, sub_self]
              have hz0 : pnes_dot2D 0 v = 0 := by dsimp [pnes_dot2D]; ring
              rw [hz0]
              nlinarith
            · right
              rw [hsub, hDotLin, sub_self]
              have hz0 : pnes_dot2D 0 v = 0 := by dsimp [pnes_dot2D]; ring
              rw [hz0]
              nlinarith
            · right
              rw [hsub, hDotLin]
              nlinarith
      have hHullSub : convexHull ℝ ({P₀, P₀ + v, P₀ + v + η • w} : Set (ℝ × ℝ)) ⊆ C_A := by
        refine convexHull_min ?_ hConvCA
        intro y hy
        rcases hy with rfl | rfl | hy3
        · exact Or.inl rfl
        · right
          rw [add_sub_cancel_left, hdot_vv]
          exact hLv_pos
        · rw [Set.mem_singleton_iff.mp hy3]
          right
          have hsub : P₀ + v + η • w - P₀ = (1 : ℝ) • v + η • w := by
            rw [one_smul]; abel
          rw [hsub, hDotLin, hdot_vv]
          have hw_dot : -(2 * S_v) ≤ pnes_dot2D w v := (abs_le.mp (hWBounds w hw).1).1
          have hη_lt : η * (4 * S_v) < L_v := (lt_div_iff₀ (by linarith)).mp hη.2
          nlinarith [hη.1]
      intro x ⟨hxHull, hxSeg⟩
      have hxCA : x ∈ C_A := hHullSub hxHull
      rw [segment_eq_image'] at hxSeg
      rcases hxSeg with ⟨θ, ⟨hθ0, _⟩, rfl⟩
      rcases hxCA with hEq | hPos
      · exact hEq
      · exfalso
        have hsub : P₀ + θ • (q - P₀) - P₀ = θ • d_q := add_sub_cancel_left _ _
        rw [hsub, hDotSmul] at hPos
        have hnonpos : θ * pnes_dot2D d_q v ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hθ0 hdot_le
        linarith
    · 
      have hdet_ne : det2D v d_q ≠ 0 := by
        intro hdet0
        let lam : ℝ := pnes_dot2D d_q v / L_v
        have hlam_pos : 0 < lam := div_pos hdot_pos hLv_pos
        have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
        have hLv_ne : L_v ≠ 0 := ne_of_gt hLv_pos
        have hdq_eq : d_q = lam • v := by
          have hid1 : L_v * d_q.1 - pnes_dot2D d_q v * v.1 = -v.2 * det2D v d_q := by
            dsimp only [L_v, pnes_dot2D, det2D]; ring
          have hid2 : L_v * d_q.2 - pnes_dot2D d_q v * v.2 = v.1 * det2D v d_q := by
            dsimp only [L_v, pnes_dot2D, det2D]; ring
          rw [hdet0, mul_zero] at hid1 hid2
          ext
          · dsimp only [lam, Prod.smul_fst, smul_eq_mul]
            field_simp [hLv_ne]
            linarith
          · dsimp only [lam, Prod.smul_snd, smul_eq_mul]
            field_simp [hLv_ne]
            linarith
        let θ_star : ℝ := min 1 lam⁻¹
        have hθ_pos : 0 < θ_star := lt_min zero_lt_one (inv_pos.mpr hlam_pos)
        have hθ_le1 : θ_star ≤ 1 := min_le_left 1 lam⁻¹
        have hθlam_pos : 0 < θ_star * lam := mul_pos hθ_pos hlam_pos
        have hθlam_le1 : θ_star * lam ≤ 1 := by
          calc θ_star * lam ≤ lam⁻¹ * lam :=
                mul_le_mul_of_nonneg_right (min_le_right 1 lam⁻¹) (le_of_lt hlam_pos)
            _ = 1 := inv_mul_cancel₀ hlam_ne
        let z_star : ℝ × ℝ := P₀ + θ_star • d_q
        have hz_seg1 : z_star ∈ segment ℝ P₀ q := by
          rw [segment_eq_image']
          exact ⟨θ_star, ⟨le_of_lt hθ_pos, hθ_le1⟩, rfl⟩
        have hz_seg2 : z_star ∈ segment ℝ P₀ (P₀ + v) := by
          rw [segment_eq_image']
          refine ⟨θ_star * lam, ⟨le_of_lt hθlam_pos, hθlam_le1⟩, ?_⟩
          dsimp only [z_star]
          rw [add_sub_cancel_left, hdq_eq, mul_smul]
        have hz_eq : z_star = P₀ := Set.mem_singleton_iff.mp (hInter ⟨hz_seg1, hz_seg2⟩)
        have hsmul0 : θ_star • d_q = 0 := by
          calc θ_star • d_q = z_star - P₀ := (add_sub_cancel_left _ _).symm
            _ = P₀ - P₀ := by rw [hz_eq]
            _ = 0 := sub_self P₀
        have hdq0 : d_q = 0 := (smul_eq_zero.mp hsmul0).resolve_left (ne_of_gt hθ_pos)
        have hdot0 : pnes_dot2D d_q v = 0 := by rw [hdq0]; dsimp [pnes_dot2D]; ring
        linarith
      let α_star : ℝ := pnes_dot2D d_q v
      let β_star : ℝ := |det2D v d_q|
      have hα_pos : 0 < α_star := hdot_pos
      have hβ_pos : 0 < β_star := abs_pos.mpr hdet_ne
      let η_cone : ℝ := min (L_v / (4 * S_v)) ((β_star * L_v) / (4 * α_star * S_v))
      have hη1_pos : 0 < L_v / (4 * S_v) := div_pos hLv_pos (by linarith)
      have hden2_pos : 0 < 4 * α_star * S_v := by positivity
      have hη2_pos : 0 < (β_star * L_v) / (4 * α_star * S_v) :=
        div_pos (mul_pos hβ_pos hLv_pos) hden2_pos
      refine ⟨η_cone, lt_min hη1_pos hη2_pos, ?_⟩
      intro η hη w hw
      let C_B : Set (ℝ × ℝ) :=
        {y | y = P₀ ∨ α_star * |det2D v (y - P₀)| < β_star * pnes_dot2D (y - P₀) v}
      have hConvCB : Convex ℝ C_B := by
        intro y₁ hy₁ y₂ hy₂ a b ha hb hab
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1; simpa using hy₂
        · rcases eq_or_lt_of_le hb with rfl | hb_pos
          · have ha1 : a = 1 := by linarith
            subst ha1; simpa using hy₁
          · have hsub : (a • y₁ + b • y₂) - P₀ = a • (y₁ - P₀) + b • (y₂ - P₀) := by
              calc (a • y₁ + b • y₂) - P₀
                  = (a • y₁ + b • y₂) - (a + b) • P₀ := by rw [hab, one_smul]
                _ = a • (y₁ - P₀) + b • (y₂ - P₀) := by
                    rw [add_smul, smul_sub, smul_sub]; abel
            have hdet0 : det2D v 0 = 0 := by dsimp [det2D]; ring
            have hdot0 : pnes_dot2D 0 v = 0 := by dsimp [pnes_dot2D]; ring
            rcases hy₁ with rfl | hy₁_lt <;> rcases hy₂ with rfl | hy₂_lt
            · left; rw [← add_smul, hab, one_smul]
            · right
              rw [hsub, hDetLin, hDotLin, sub_self, hdet0, hdot0, mul_zero, zero_add, zero_add,
                abs_mul, abs_of_pos hb_pos]
              nlinarith
            · right
              rw [hsub, hDetLin, hDotLin, sub_self, hdet0, hdot0, mul_zero, add_zero, add_zero,
                abs_mul, abs_of_pos ha_pos]
              nlinarith
            · right
              rw [hsub, hDetLin, hDotLin]
              have htri : |a * det2D v (y₁ - P₀) + b * det2D v (y₂ - P₀)| ≤
                  a * |det2D v (y₁ - P₀)| + b * |det2D v (y₂ - P₀)| := by
                calc |a * det2D v (y₁ - P₀) + b * det2D v (y₂ - P₀)|
                    ≤ |a * det2D v (y₁ - P₀)| + |b * det2D v (y₂ - P₀)| := abs_add_le _ _
                  _ = a * |det2D v (y₁ - P₀)| + b * |det2D v (y₂ - P₀)| := by
                      rw [abs_mul, abs_mul, abs_of_pos ha_pos, abs_of_pos hb_pos]
              nlinarith
      have hHullSub : convexHull ℝ ({P₀, P₀ + v, P₀ + v + η • w} : Set (ℝ × ℝ)) ⊆ C_B := by
        refine convexHull_min ?_ hConvCB
        intro y hy
        rcases hy with rfl | rfl | hy3
        · exact Or.inl rfl
        · right
          rw [add_sub_cancel_left, hdet_vv, abs_zero, mul_zero, hdot_vv]
          exact mul_pos hβ_pos hLv_pos
        · rw [Set.mem_singleton_iff.mp hy3]
          right
          have hsub : P₀ + v + η • w - P₀ = (1 : ℝ) • v + η • w := by
            rw [one_smul]; abel
          rw [hsub, hDetLin, hDotLin, hdet_vv, mul_zero, zero_add, hdot_vv, one_mul,
            abs_mul, abs_of_pos hη.1]
          have hw_det : |det2D v w| ≤ 2 * S_v := (hWBounds w hw).2
          have hw_dot : -(2 * S_v) ≤ pnes_dot2D w v := (abs_le.mp (hWBounds w hw).1).1
          have hη_lt1 : η < L_v / (4 * S_v) :=
            lt_of_lt_of_le hη.2 (min_le_left _ _)
          have hη_lt2 : η < (β_star * L_v) / (4 * α_star * S_v) :=
            lt_of_lt_of_le hη.2 (min_le_right _ _)
          have hmul1 : η * (4 * S_v) < L_v := (lt_div_iff₀ (by linarith)).mp hη_lt1
          have hmul2 : η * (4 * α_star * S_v) < β_star * L_v :=
            (lt_div_iff₀ hden2_pos).mp hη_lt2
          have hLHS : α_star * (η * |det2D v w|) < (β_star * L_v) / 2 := by
            have h1_le : η * |det2D v w| ≤ η * (2 * S_v) :=
              mul_le_mul_of_nonneg_left hw_det (le_of_lt hη.1)
            have h2_le : α_star * (η * |det2D v w|) ≤ α_star * (η * (2 * S_v)) :=
              mul_le_mul_of_nonneg_left h1_le (le_of_lt hα_pos)
            linarith [hmul2]
          have hRHS : (β_star * L_v) / 2 < β_star * (L_v + η * pnes_dot2D w v) := by
            have h1_ge : -(η * (2 * S_v)) ≤ η * pnes_dot2D w v := by
              nlinarith [hw_dot, hη.1]
            have h2_gt : L_v / 2 < L_v + η * pnes_dot2D w v := by
              linarith [hmul1, h1_ge]
            have h3_gt : β_star * (L_v / 2) < β_star * (L_v + η * pnes_dot2D w v) :=
              mul_lt_mul_of_pos_left h2_gt hβ_pos
            linarith
          linarith
      intro x ⟨hxHull, hxSeg⟩
      have hxCB : x ∈ C_B := hHullSub hxHull
      rw [segment_eq_image'] at hxSeg
      rcases hxSeg with ⟨θ, ⟨hθ0, _⟩, rfl⟩
      rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
      · simp
      · rcases hxCB with hEq | hLt
        · exact hEq
        · exfalso
          have hsub : P₀ + θ • (q - P₀) - P₀ = θ • d_q := add_sub_cancel_left _ _
          rw [hsub, hDetSmul, hDotSmul, abs_mul, abs_of_pos hθ_pos] at hLt
          dsimp only [α_star, β_star] at hLt
          linarith

  
  have hSingleSeg : ∀ (p q : ℝ × ℝ),
      (∀ x ∈ D_P, x ∈ segment ℝ p q → pinchRoot = true ∧ P[0]? = some x) →
      ∃ η_seg : ℝ, 0 < η_seg ∧
        ∀ η ∈ Set.Ioo (0 : ℝ) η_seg,
          ∀ T ∈ (pnes_ribTris P pinchRoot η).map (eval2DTri (P ++ pnes_extVerts P pinchRoot η)),
            ∀ x ∈ triHull2D T, x ∈ segment ℝ p q →
              pinchRoot = true ∧ P[0]? = some x := by
    intro p q hSeg
    cases pinchRoot
    · 
      have hDisj : Disjoint (segment ℝ p q) D_P := by
        rw [Set.disjoint_left]
        intro x hxS hxD
        exact Bool.false_ne_true (hSeg x hxD hxS).1
      obtain ⟨δ, hδ_pos, hDisjThick⟩ :=
        hDisj.exists_thickenings (hCompSeg p q) hCompDP.isClosed
      refine ⟨δ / 3, by linarith, ?_⟩
      intro η hη T hT x hxT hxS
      exfalso
      have h2η : 2 * η < δ := by linarith [hη.2]
      have hxThickDP : x ∈ Metric.thickening δ D_P :=
        Metric.thickening_subset_of_subset δ hEdgeSub (hRibFalseThick δ η hη.1 h2η T hT hxT)
      have hxThickS : x ∈ Metric.thickening δ (segment ℝ p q) :=
        Metric.self_subset_thickening hδ_pos _ hxS
      exact Set.disjoint_left.mp hDisjThick hxThickS hxThickDP
    · 
      by_cases hP0_in : P₀ ∈ segment ℝ p q
      · 
        have hRay : ∀ r : ℝ × ℝ, segment ℝ P₀ r ⊆ segment ℝ p q →
            ∃ η_ray : ℝ, 0 < η_ray ∧
              ∀ η ∈ Set.Ioo (0 : ℝ) η_ray,
                ∀ T ∈ (pnes_ribTris P true η).map (eval2DTri (P ++ pnes_extVerts P true η)),
                  ∀ x ∈ triHull2D T, x ∈ segment ℝ P₀ r →
                    true = true ∧ P[0]? = some x := by
          intro r hSub_r
          have hDisjMid : Disjoint (segment ℝ P₀ r) E_mid := by
            rw [Set.disjoint_left]
            intro x hxR hxE
            have hOpt : P[0]? = some x :=
              (hSeg x (hEdgeSub (hEmid_sub hxE)) (hSub_r hxR)).2
            rw [hP0_opt] at hOpt
            have hxP0 : x = P₀ := (Option.some.inj hOpt).symm
            exact hP0_not_Emid (hxP0 ▸ hxE)
          obtain ⟨δ_mid, hδ_mid_pos, hDisjThickMid⟩ :=
            hDisjMid.exists_thickenings (hCompSeg P₀ r) hClosed_Emid
          have hInter1 : segment ℝ P₀ r ∩ segment ℝ P₀ (P₀ + v₁) ⊆ {P₀} := by
            intro x ⟨hxR, hxV⟩
            have hOpt : P[0]? = some x :=
              (hSeg x (hEdgeSub (hSeg_v1 hxV)) (hSub_r hxR)).2
            rw [hP0_opt] at hOpt
            exact Set.mem_singleton_iff.mpr (Option.some.inj hOpt).symm
          have hInter2 : segment ℝ P₀ r ∩ segment ℝ P₀ (P₀ + v₂) ⊆ {P₀} := by
            intro x ⟨hxR, hxV⟩
            have hOpt : P[0]? = some x :=
              (hSeg x (hEdgeSub (hSeg_v2 hxV)) (hSub_r hxR)).2
            rw [hP0_opt] at hOpt
            exact Set.mem_singleton_iff.mpr (Option.some.inj hOpt).symm
          obtain ⟨η_c1, hη_c1_pos, hC1⟩ := hConeRay r v₁ hv1_ne hInter1
          obtain ⟨η_c2, hη_c2_pos, hC2⟩ := hConeRay r v₂ hv2_ne hInter2
          let η_ray : ℝ := min (δ_mid / 3) (min η_c1 η_c2)
          have hη_ray_pos : 0 < η_ray :=
            lt_min (by linarith) (lt_min hη_c1_pos hη_c2_pos)
          refine ⟨η_ray, hη_ray_pos, ?_⟩
          intro η hη T hT x hxT hxR
          have hη_lt_mid : η < δ_mid / 3 := lt_of_lt_of_le hη.2 (min_le_left _ _)
          have hη_lt_c : η < min η_c1 η_c2 := lt_of_lt_of_le hη.2 (min_le_right _ _)
          have hη_in1 : η ∈ Set.Ioo (0 : ℝ) η_c1 :=
            ⟨hη.1, lt_of_lt_of_le hη_lt_c (min_le_left _ _)⟩
          have hη_in2 : η ∈ Set.Ioo (0 : ℝ) η_c2 :=
            ⟨hη.1, lt_of_lt_of_le hη_lt_c (min_le_right _ _)⟩
          rcases (hRibTrueDecomp δ_mid η hη.1 (by linarith) T hT).2 with
            hInMid | ⟨w, hw, hEq1 | hEq2⟩
          · exfalso
            exact Set.disjoint_left.mp hDisjThickMid
              (Metric.self_subset_thickening hδ_mid_pos _ hxR) (hInMid hxT)
          · rw [hEq1] at hxT
            have hxP0 : x = P₀ := Set.mem_singleton_iff.mp (hC1 η hη_in1 w hw ⟨hxT, hxR⟩)
            exact ⟨rfl, hxP0 ▸ hP0_opt⟩
          · rw [hEq2] at hxT
            have hxP0 : x = P₀ := Set.mem_singleton_iff.mp (hC2 η hη_in2 w hw ⟨hxT, hxR⟩)
            exact ⟨rfl, hxP0 ▸ hP0_opt⟩
        obtain ⟨η_p, hη_p_pos, hRp⟩ :=
          hRay p ((convex_segment p q).segment_subset hP0_in (left_mem_segment ℝ p q))
        obtain ⟨η_q, hη_q_pos, hRq⟩ :=
          hRay q ((convex_segment p q).segment_subset hP0_in (right_mem_segment ℝ p q))
        refine ⟨min η_p η_q, lt_min hη_p_pos hη_q_pos, ?_⟩
        intro η hη T hT x hxT hxS
        rcases hSegSplit p q hP0_in hxS with hxSp | hxSq
        · exact hRp η ⟨hη.1, lt_of_lt_of_le hη.2 (min_le_left _ _)⟩ T hT x hxT hxSp
        · exact hRq η ⟨hη.1, lt_of_lt_of_le hη.2 (min_le_right _ _)⟩ T hT x hxT hxSq
      · 
        have hDisj : Disjoint (segment ℝ p q) D_P := by
          rw [Set.disjoint_left]
          intro x hxS hxD
          have hOpt : P[0]? = some x := (hSeg x hxD hxS).2
          rw [hP0_opt] at hOpt
          have hxP0 : x = P₀ := (Option.some.inj hOpt).symm
          exact hP0_in (hxP0 ▸ hxS)
        obtain ⟨δ, hδ_pos, hDisjThick⟩ :=
          hDisj.exists_thickenings (hCompSeg p q) hCompDP.isClosed
        refine ⟨δ / 3, by linarith, ?_⟩
        intro η hη T hT x hxT hxS
        exfalso
        have h2η : 2 * η < δ := by linarith [hη.2]
        have hxThickDP : x ∈ Metric.thickening δ D_P :=
          Metric.thickening_subset_of_subset δ hEdgeSub
            ((hRibTrueDecomp δ η hη.1 h2η T hT).1 hxT)
        have hxThickS : x ∈ Metric.thickening δ (segment ℝ p q) :=
          Metric.self_subset_thickening hδ_pos _ hxS
        exact Set.disjoint_left.mp hDisjThick hxThickS hxThickDP

  
  induction segs_avoid with
  | nil =>
    refine ⟨1, zero_lt_one, ?_⟩
    intro η _ x _ hxSeg
    simp at hxSeg
  | cons s₀ rest ih =>
    have hHead : ∀ x ∈ D_P, x ∈ segment ℝ s₀.1 s₀.2 →
        pinchRoot = true ∧ P[0]? = some x := by
      intro x hxD hxS
      exact hAvoidAll x hxD (Set.mem_iUnion₂.mpr ⟨s₀, List.mem_cons_self, hxS⟩)
    have hTail : ∀ x ∈ D_P, x ∈ (⋃ s ∈ rest, segment ℝ s.1 s.2) →
        pinchRoot = true ∧ P[0]? = some x := by
      intro x hxD hxRest
      rcases Set.mem_iUnion₂.mp hxRest with ⟨s, hs, hxS⟩
      exact hAvoidAll x hxD (Set.mem_iUnion₂.mpr ⟨s, List.mem_cons_of_mem s₀ hs, hxS⟩)
    obtain ⟨η_head, hη_head_pos, hClearHead⟩ := hSingleSeg s₀.1 s₀.2 hHead
    obtain ⟨η_tail, hη_tail_pos, hClearTail⟩ := ih hTail
    refine ⟨min η_head η_tail, lt_min hη_head_pos hη_tail_pos, ?_⟩
    intro η hη x hxRib hxSeg
    rcases Set.mem_iUnion₂.mp hxSeg with ⟨s, hs, hxS⟩
    rcases List.mem_cons.mp hs with rfl | hs_rest
    · rcases Set.mem_iUnion₂.mp hxRib with ⟨T, hT, hxT⟩
      exact hClearHead η ⟨hη.1, lt_of_lt_of_le hη.2 (min_le_left _ _)⟩ T hT x hxT hxS
    · exact hClearTail η ⟨hη.1, lt_of_lt_of_le hη.2 (min_le_right _ _)⟩ x hxRib
        (Set.mem_iUnion₂.mpr ⟨s, hs_rest, hxS⟩)


theorem polyhedral_nonroot_ear_shelling_and_miter_ribbon : ∀ (P : List (ℝ × ℝ)) (pinchRoot : Bool) (segs_avoid : List ((ℝ × ℝ) × (ℝ × ℝ))),
      IsSimplePoly2D P →
      0 < ((List.finRange P.length).map (fun i =>
        det2D (P[i.val]'i.isLt)
          (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))).sum →
      (∀ x : ℝ × ℝ, (x ∈ polyEdgeSet2D P ∨ wRay P x = 1) →
        x ∈ (⋃ s ∈ segs_avoid, segment ℝ s.1 s.2) →
        pinchRoot = true ∧ P[0]? = some x) →
      ∃ (ear_idx : List (Fin P.length × Fin P.length × Fin P.length))
        (rk : Fin P.length → ℕ)
        (V_ext : List (ℝ × ℝ))
        (all_tris : List (Fin (P ++ V_ext).length × Fin (P ++ V_ext).length × Fin (P ++ V_ext).length)),
        EarShellSpec P ear_idx rk ∧
        (P ++ V_ext).Nodup ∧
        (∀ k : Fin P.length,
          let kn : Fin P.length := ⟨(k.val + 1) % P.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
          ∃ t ∈ ear_idx,
            (k = t.1 ∨ k = t.2.1 ∨ k = t.2.2) ∧
            (kn = t.1 ∨ kn = t.2.1 ∨ kn = t.2.2)) ∧
        (∀ t ∈ ear_idx,
          castTriIdx (le_trans (Nat.le_add_right P.length V_ext.length)
            (le_of_eq (List.length_append).symm)) t ∈ all_tris) ∧
        (∀ t ∈ all_tris,
          (t.1.val < P.length ∧ (pinchRoot = false ∨ 0 < t.1.val)) ∨
          (t.2.1.val < P.length ∧ (pinchRoot = false ∨ 0 < t.2.1.val)) ∨
          (t.2.2.val < P.length ∧ (pinchRoot = false ∨ 0 < t.2.2.val))) ∧
        IsConforming2DTriList (all_tris.map (eval2DTri (P ++ V_ext))) ∧
        (∀ f : Fin (P ++ V_ext).length × Fin (P ++ V_ext).length,
          f.1 ≠ f.2 →
          (∃! t : Fin (P ++ V_ext).length × Fin (P ++ V_ext).length × Fin (P ++ V_ext).length,
            t ∈ all_tris ∧
            (f.1 = t.1 ∨ f.1 = t.2.1 ∨ f.1 = t.2.2) ∧
            (f.2 = t.1 ∨ f.2 = t.2.1 ∨ f.2 = t.2.2)) →
          (P.length ≤ f.1.val ∨ (pinchRoot = true ∧ f.1.val = 0)) ∧
          (P.length ≤ f.2.val ∨ (pinchRoot = true ∧ f.2.val = 0))) ∧
        (∀ x ∈ (⋃ t ∈ all_tris.map (eval2DTri (P ++ V_ext)), triHull2D t),
          x ∈ (⋃ s ∈ segs_avoid, segment ℝ s.1 s.2) →
          pinchRoot = true ∧ P[0]? = some x) :=
by
  intro P pinchRoot segs_avoid hSimple hShoe hAvoidIn
  have hWind : WindingEngineSpec := w_ray_engine_and_triangle
  obtain ⟨ear_idx, rk, hShell, hPolyEdges, hUniqEar⟩ :=
    ccw_simple_poly_nonroot_ear_shelling hWind P hSimple hShoe
  have hEarLen : ear_idx.length + 2 = P.length := hShell.1
  have hPT : PolyTriangulationData P 1 (ear_idx.map (eval2DTri P)) := hShell.2.1
  have hConfEar : IsConforming2DTriList (ear_idx.map (eval2DTri P)) := hShell.2.2.1
  have hLen3 : 3 ≤ P.length := hSimple.1
  have hEarNe : ear_idx ≠ [] := by
    intro hNil
    rw [hNil] at hEarLen
    simp at hEarLen
    omega
  have hTriHullComp : ∀ t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ), IsCompact (triHull2D t) := by
    intro t
    unfold triHull2D
    exact Set.Finite.isCompact_convexHull ℝ (by simp)
  have hListComp : ∀ L : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      IsCompact (⋃ t ∈ L, triHull2D t) := by
    intro L
    induction L with
    | nil =>
      have hEq : (⋃ t ∈ ([] : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))), triHull2D t) = ∅ := by
        ext x
        simp
      rw [hEq]
      exact isCompact_empty
    | cons t₀ ts ih =>
      have hEq : (⋃ t ∈ t₀ :: ts, triHull2D t) = triHull2D t₀ ∪ (⋃ t ∈ ts, triHull2D t) := by
        ext x
        simp only [Set.mem_iUnion, List.mem_cons, Set.mem_union]
        constructor
        · rintro ⟨t, rfl | hts, hx⟩
          · exact Or.inl hx
          · exact Or.inr ⟨t, hts, hx⟩
        · rintro (hx | ⟨t, hts, hx⟩)
          · exact ⟨t₀, Or.inl rfl, hx⟩
          · exact ⟨t, Or.inr hts, hx⟩
      rw [hEq]
      exact (hTriHullComp t₀).union ih
  let D_P : Set (ℝ × ℝ) := ⋃ t ∈ ear_idx.map (eval2DTri P), triHull2D t
  have hCompDP : IsCompact D_P := hListComp (ear_idx.map (eval2DTri P))
  have hNeDP : D_P.Nonempty := by
    cases hEqEar : ear_idx with
    | nil => exact absurd hEqEar hEarNe
    | cons idx₀ rest =>
      let T₀ := eval2DTri P idx₀
      refine ⟨T₀.1, Set.mem_iUnion₂.mpr ⟨T₀, ?_, ?_⟩⟩
      · exact List.mem_map.mpr ⟨idx₀, by simp [hEqEar], rfl⟩
      · exact subset_convexHull ℝ ({T₀.1, T₀.2.1, T₀.2.2} : Set (ℝ × ℝ)) (by simp)
  obtain ⟨_, _, _, hEdgeSubDP, hCharOff, _⟩ := hShell.2.1
  have hAvoidDP : ∀ x ∈ D_P,
      x ∈ (⋃ s ∈ segs_avoid, segment ℝ s.1 s.2) →
      pinchRoot = true ∧ P[0]? = some x := by
    intro x hxDP hxSeg
    by_cases hxEdge : x ∈ polyEdgeSet2D P
    · exact hAvoidIn x (Or.inl hxEdge) hxSeg
    · have hw : wRay P x = 1 := ((hCharOff x hxEdge).1).mp hxDP
      exact hAvoidIn x (Or.inr hw) hxSeg
  obtain ⟨η₁, hη₁_pos, hRib₁⟩ :=
    miter_ribbon_small_eta_conforming_and_bdry hWind P pinchRoot ear_idx
      hSimple hEarNe hPT hConfEar hPolyEdges hUniqEar
  obtain ⟨η₂, hη₂_pos, hRib₂⟩ :=
    miter_ribbon_polyhedral_segs_avoid_clearance P pinchRoot segs_avoid D_P
      hSimple hCompDP hNeDP hEdgeSubDP hAvoidDP
  let η : ℝ := min η₁ η₂ / 2
  have hη_pos : 0 < η := by
    have hmin : 0 < min η₁ η₂ := lt_min hη₁_pos hη₂_pos
    dsimp [η]
    linarith
  have hη_lt₁ : η < η₁ := by
    have hle : min η₁ η₂ ≤ η₁ := min_le_left η₁ η₂
    dsimp [η]
    linarith
  have hη_lt₂ : η < η₂ := by
    have hle : min η₁ η₂ ≤ η₂ := min_le_right η₁ η₂
    dsimp [η]
    linarith
  obtain ⟨hNodupAll, hActAll, hConfAll, hBdryAll⟩ := hRib₁ η ⟨hη_pos, hη_lt₁⟩
  have hClearRib := hRib₂ η ⟨hη_pos, hη_lt₂⟩
  let V_ext := pnes_extVerts P pinchRoot η
  have hSub : P.length ≤ (P ++ V_ext).length :=
    le_trans (Nat.le_add_right P.length V_ext.length) (le_of_eq (List.length_append).symm)
  let all_tris := ear_idx.map (castTriIdx hSub) ++ pnes_ribTris P pinchRoot η
  have hEvalCast : ∀ t : Fin P.length × Fin P.length × Fin P.length,
      eval2DTri (P ++ V_ext) (castTriIdx hSub t) = eval2DTri P t := by
    intro t
    dsimp only [eval2DTri, castTriIdx]
    rw [List.getElem_append_left t.1.isLt,
        List.getElem_append_left t.2.1.isLt,
        List.getElem_append_left t.2.2.isLt]
  refine ⟨ear_idx, rk, V_ext, all_tris,
    hShell, hNodupAll, hPolyEdges, ?_, hActAll, hConfAll, hBdryAll, ?_⟩
  · intro t ht
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨t, ht, rfl⟩))
  · intro x hxAll hxSeg
    rcases Set.mem_iUnion₂.mp hxAll with ⟨T, hT_mem, hxT⟩
    dsimp only [all_tris] at hT_mem
    rw [List.map_append] at hT_mem
    rcases List.mem_append.mp hT_mem with hT_ear | hT_rib
    · rcases List.mem_map.mp hT_ear with ⟨t_cast, ht_cast, rfl⟩
      rcases List.mem_map.mp ht_cast with ⟨t, ht, rfl⟩
      rw [hEvalCast t] at hxT
      have hxDP : x ∈ D_P :=
        Set.mem_iUnion₂.mpr ⟨eval2DTri P t, List.mem_map.mpr ⟨t, ht, rfl⟩, hxT⟩
      exact hAvoidDP x hxDP hxSeg
    · have hxRib : x ∈ ⋃ t ∈ (pnes_ribTris P pinchRoot η).map (eval2DTri (P ++ V_ext)), triHull2D t :=
        Set.mem_iUnion₂.mpr ⟨T, hT_rib, hxT⟩
      exact hClearRib x hxRib hxSeg


theorem noncrossing_interior_chords_bound : ∀ (hWind : WindingEngineSpec),
      (∀ (Q : List (ℝ × ℝ)), IsSimplePoly2D Q →
        ∃ (ε : ℤ) (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
          PolyTriangulationData Q ε tris) →
      ∀ (P : List (ℝ × ℝ)) (chords : List (Fin P.length × Fin P.length)),
        IsSimplePoly2D P →
        (∀ x : ℝ × ℝ, wRay P x = 0 ∨ wRay P x = 1) →
        chords.Nodup →
        (∀ e ∈ chords, e.1.val + 1 < e.2.val ∧ ¬ (e.1.val = 0 ∧ e.2.val + 1 = P.length)) →
        (∀ e ∈ chords,
          Disjoint (openSegment ℝ (P[e.1.val]'e.1.isLt) (P[e.2.val]'e.2.isLt)) (polyEdgeSet2D P) ∧
          ∀ p ∈ openSegment ℝ (P[e.1.val]'e.1.isLt) (P[e.2.val]'e.2.isLt), wRay P p = 1) →
        List.Pairwise (fun e₁ e₂ =>
          Disjoint (openSegment ℝ (P[e₁.1.val]'e₁.1.isLt) (P[e₁.2.val]'e₁.2.isLt))
                   (openSegment ℝ (P[e₂.1.val]'e₂.1.isLt) (P[e₂.2.val]'e₂.2.isLt))) chords →
        chords.length + 3 ≤ P.length :=
by
  classical
  intro hWind hTriEx P chords hSimpP hWRayP hNodup hNonAdj hChordIn hPairDisj

  have hAddMod : ∀ (m a b : ℕ), (a + b % m) % m = (a + b) % m := by
    intro m a b
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hModAdd : ∀ (m a b : ℕ), (a % m + b) % m = (a + b) % m := by
    intro m a b
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hGetCongr : ∀ (L : List (ℝ × ℝ)) {i j : ℕ} (hi : i < L.length) (hj : j < L.length),
      i = j → L[i]'hi = L[j]'hj := by
    rintro L i _ hi _ rfl
    rfl

  
  have hRot : ∀ (L : List (ℝ × ℝ)) (u : ℕ) (hu : u < L.length),
      let Q' := rotList2D L u
      Q'.length = L.length ∧
      (∀ (i : ℕ) (hi : i < Q'.length),
        Q'[i]'hi = L[(u + i) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hu))) ∧
      (IsSimplePoly2D L →
        IsSimplePoly2D Q' ∧
        polyEdgeSet2D Q' = polyEdgeSet2D L ∧
        ∀ x : ℝ × ℝ, wRay Q' x = wRay L x) := by
    intro L u hu Q'
    let m := L.length
    have hm_pos : 0 < m := Nat.zero_lt_of_lt hu
    have hLen : Q'.length = m := by
      dsimp only [Q', rotList2D, m]
      rw [List.length_append, List.length_drop, List.length_take]
      omega
    have hGet : ∀ (i : ℕ) (hi : i < Q'.length),
        Q'[i]'hi = L[(u + i) % m]'(Nat.mod_lt _ hm_pos) := by
      intro i hi
      have hi_m : i < m := hLen ▸ hi
      dsimp only [Q', rotList2D] at hi ⊢
      by_cases hlt : i < (L.drop u).length
      · rw [List.getElem_append_left hlt, List.getElem_drop]
        apply hGetCongr L
        have hlt' : i < m - u := by simpa only [List.length_drop] using hlt
        exact (Nat.mod_eq_of_lt (by omega)).symm
      · have hge : (L.drop u).length ≤ i := Nat.le_of_not_lt hlt
        rw [List.getElem_append_right hge, List.getElem_take]
        apply hGetCongr L
        have hdrop : (L.drop u).length = m - u := List.length_drop
        rw [hdrop]
        have hge' : m - u ≤ i := hdrop ▸ hge
        let k := i - (m - u)
        have hk_lt : k < m := by omega
        have huk : u + i = k + m := by omega
        calc k = k % m := (Nat.mod_eq_of_lt hk_lt).symm
          _ = (k + m) % m := (Nat.add_mod_right k m).symm
          _ = (u + i) % m := by rw [huk]
    refine ⟨hLen, hGet, ?_⟩
    intro hSimpL
    let σ : Fin m ≃ Fin m := {
      toFun := fun i => ⟨(u + i.val) % m, Nat.mod_lt _ hm_pos⟩
      invFun := fun j => ⟨(m - u + j.val) % m, Nat.mod_lt _ hm_pos⟩
      left_inv := fun i => Fin.ext (by
        dsimp only
        rw [hAddMod, show m - u + (u + i.val) = i.val + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])
      right_inv := fun j => Fin.ext (by
        dsimp only
        rw [hAddMod, show u + (m - u + j.val) = j.val + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt])
    }
    have hShift : ∀ (i c : ℕ), (u + (i + c) % m) % m = ((u + i) % m + c) % m := by
      intro i c
      rw [hAddMod, hModAdd, Nat.add_assoc]
    have hV0 : ∀ i : Fin Q'.length,
        Q'[i.val]'i.isLt = L[(σ ⟨i.val, hLen ▸ i.isLt⟩).val]'(σ ⟨i.val, hLen ▸ i.isLt⟩).isLt :=
      fun i => hGet i.val i.isLt
    have hV1 : ∀ i : Fin Q'.length,
        Q'[(i.val + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          L[((σ ⟨i.val, hLen ▸ i.isLt⟩).val + 1) % m]'(Nat.mod_lt _ hm_pos) := by
      intro i
      rw [hGet]
      apply hGetCongr L
      have hmod : (i.val + 1) % Q'.length = (i.val + 1) % m :=
        congrArg ((i.val + 1) % ·) hLen
      change (u + (i.val + 1) % Q'.length) % m = ((u + i.val) % m + 1) % m
      rw [hmod]
      exact hShift i.val 1
    have hV2 : ∀ i : Fin Q'.length,
        Q'[(i.val + 2) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          L[((σ ⟨i.val, hLen ▸ i.isLt⟩).val + 2) % m]'(Nat.mod_lt _ hm_pos) := by
      intro i
      rw [hGet]
      apply hGetCongr L
      have hmod : (i.val + 2) % Q'.length = (i.val + 2) % m :=
        congrArg ((i.val + 2) % ·) hLen
      change (u + (i.val + 2) % Q'.length) % m = ((u + i.val) % m + 2) % m
      rw [hmod]
      exact hShift i.val 2
    refine ⟨⟨hLen.symm ▸ hSimpL.1, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro i
      rw [hV0 i, hV1 i]
      exact hSimpL.2.1 (σ ⟨i.val, hLen ▸ i.isLt⟩)
    · intro i
      rw [hV0 i, hV1 i, hV2 i]
      exact hSimpL.2.2.1 (σ ⟨i.val, hLen ▸ i.isLt⟩)
    · intro i j hij hij1 hji1
      rw [hV0 i, hV1 i, hV0 j, hV1 j]
      let i₀ : Fin m := ⟨i.val, hLen ▸ i.isLt⟩
      let j₀ : Fin m := ⟨j.val, hLen ▸ j.isLt⟩
      refine hSimpL.2.2.2 (σ i₀) (σ j₀) ?_ ?_ ?_
      · intro hEq
        have hij_eq : i₀ = j₀ := σ.injective (Fin.ext hEq)
        have hij_val : i.val = j.val := congrArg (Fin.val : Fin m → ℕ) hij_eq
        exact hij hij_val
      · intro hEq
        have h1 : (σ ⟨(i.val + 1) % m, Nat.mod_lt _ hm_pos⟩).val = (σ j₀).val := by
          change ((u + i.val) % m + 1) % m = (u + j.val) % m at hEq
          change (u + (i.val + 1) % m) % m = (u + j.val) % m
          rw [hShift i.val 1]
          exact hEq
        have h2 : (i.val + 1) % m = j.val := congrArg Fin.val (σ.injective (Fin.ext h1))
        rw [← hLen] at h2
        exact hij1 h2
      · intro hEq
        have h1 : (σ ⟨(j.val + 1) % m, Nat.mod_lt _ hm_pos⟩).val = (σ i₀).val := by
          change ((u + j.val) % m + 1) % m = (u + i.val) % m at hEq
          change (u + (j.val + 1) % m) % m = (u + i.val) % m
          rw [hShift j.val 1]
          exact hEq
        have h2 : (j.val + 1) % m = i.val := congrArg Fin.val (σ.injective (Fin.ext h1))
        rw [← hLen] at h2
        exact hji1 h2
    · ext x
      simp only [polyEdgeSet2D, Set.mem_iUnion]
      constructor
      · rintro ⟨i, hx⟩
        rw [hV0 i, hV1 i] at hx
        exact ⟨σ ⟨i.val, hLen ▸ i.isLt⟩, hx⟩
      · rintro ⟨k, hx⟩
        let i₀ := σ.symm k
        let i : Fin Q'.length := ⟨i₀.val, hLen.symm ▸ i₀.isLt⟩
        have hσi : σ ⟨i.val, hLen ▸ i.isLt⟩ = k := σ.apply_symm_apply k
        refine ⟨i, ?_⟩
        rw [hV0 i, hV1 i]
        simpa only [hσi] using hx
    · intro x
      dsimp only [wRay]
      rw [← Fin.sum_univ_def, ← Fin.sum_univ_def]
      let e : Fin Q'.length ≃ Fin m := (finCongr hLen).trans σ
      have hTerm : ∀ i : Fin Q'.length,
          edgeCrossInt (Q'[i.val]'i.isLt)
            (Q'[(i.val + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) x =
          edgeCrossInt (L[(e i).val]'(e i).isLt)
            (L[((e i).val + 1) % m]'(Nat.mod_lt _ hm_pos)) x := by
        intro i
        rw [hV0 i, hV1 i]
        rfl
      simp_rw [hTerm]
      exact Equiv.sum_comp e (fun k : Fin m =>
        edgeCrossInt (L[k.val]'k.isLt) (L[(k.val + 1) % m]'(Nat.mod_lt _ hm_pos)) x)

  
  have hSubpolys : ∀ (Q' : List (ℝ × ℝ)) (d : ℕ),
      2 ≤ d → d + 2 ≤ Q'.length → IsSimplePoly2D Q' →
      ∀ (h0 : 0 < Q'.length) (hd : d < Q'.length),
        let q₀ := Q'[0]'h0
        let q_d := Q'[d]'hd
        let Q₁ := chordPolyLeft Q' d
        let Q₂ := chordPolyRight Q' d
        Disjoint (openSegment ℝ q₀ q_d) (polyEdgeSet2D Q') →
        IsSimplePoly2D Q₁ ∧
        IsSimplePoly2D Q₂ ∧
        (∀ (h20 : 0 < Q₂.length) (h21 : 1 < Q₂.length), Q₂[0]'h20 = q₀ ∧ Q₂[1]'h21 = q_d) ∧
        polyEdgeSet2D Q₁ ⊆ polyEdgeSet2D Q' ∪ segment ℝ q₀ q_d ∧
        polyEdgeSet2D Q₂ ⊆ polyEdgeSet2D Q' ∪ segment ℝ q₀ q_d ∧
        (∀ x : ℝ × ℝ, wRay Q₁ x + wRay Q₂ x = wRay Q' x) ∧
        (∀ (k : ℕ) (hk : k < Q'.length), 1 ≤ k → k < d →
          Q'[k]'hk ∉ polyEdgeSet2D Q₂ ∧
          Disjoint (openSegment ℝ (Q'[k]'hk) (Q'[(k + 1) % Q'.length]'(Nat.mod_lt _ h0)))
            (polyEdgeSet2D Q₂)) ∧
        (∀ (k : ℕ) (hk : k < Q'.length), d < k →
          Q'[k]'hk ∉ polyEdgeSet2D Q₁ ∧
          Disjoint (openSegment ℝ (Q'[k]'hk) (Q'[(k + 1) % Q'.length]'(Nat.mod_lt _ h0)))
            (polyEdgeSet2D Q₁)) := by
    intro Q' d hd2 hdm2 hSimp h0 hd q₀ q_d Q₁ Q₂ hDisjOpen
    let m := Q'.length
    have hm_eq : m = Q'.length := rfl
    have hm4 : 4 ≤ m := by omega
    let E : Fin m → Set (ℝ × ℝ) := fun r =>
      segment ℝ (Q'[r.val]'r.isLt) (Q'[(r.val + 1) % m]'(Nat.mod_lt _ h0))
    let C : Set (ℝ × ℝ) := segment ℝ q₀ q_d
    have hE_sub : ∀ r : Fin m, E r ⊆ polyEdgeSet2D Q' :=
      fun r _ hx => Set.mem_iUnion.mpr ⟨r, hx⟩
    have hAdjE : ∀ k : Fin m,
        E k ∩ E ⟨(k.val + 1) % m, Nat.mod_lt _ h0⟩ ⊆
          {Q'[(k.val + 1) % m]'(Nat.mod_lt _ h0)} := by
      intro k
      have hNext2 : ((k.val + 1) % m + 1) % m = (k.val + 2) % m := by
        dsimp only [m]
        rw [hModAdd, Nat.add_assoc]
      have hEqSeg : E ⟨(k.val + 1) % m, Nat.mod_lt _ h0⟩ =
          segment ℝ (Q'[(k.val + 1) % m]'(Nat.mod_lt _ h0))
            (Q'[(k.val + 2) % m]'(Nat.mod_lt _ h0)) := by
        dsimp only [E]
        rw [hGetCongr Q' _ _ hNext2]
      rw [hEqSeg]
      exact hSimp.2.2.1 k
    have hVertInE : ∀ k r : Fin m,
        Q'[k.val]'k.isLt ∈ E r ↔ k.val = r.val ∨ k.val = (r.val + 1) % m := by
      intro k r
      constructor
      · intro hmem
        by_contra hnot
        rcases not_or.mp hnot with ⟨hne1, hne2⟩
        have hk_in : Q'[k.val]'k.isLt ∈ E k := left_mem_segment ℝ _ _
        by_cases hadj : (k.val + 1) % m = r.val
        · have hr_eq : r = ⟨(k.val + 1) % m, Nat.mod_lt _ h0⟩ := Fin.ext hadj.symm
          rw [hr_eq] at hmem
          have hEq := Set.mem_singleton_iff.mp (hAdjE k ⟨hk_in, hmem⟩)
          exact hSimp.2.1 k hEq
        · exact Set.disjoint_left.mp (hSimp.2.2.2 k r hne1 hadj (Ne.symm hne2)) hk_in hmem
      · rintro (h1 | h2)
        · rw [hGetCongr Q' k.isLt r.isLt h1]
          exact left_mem_segment ℝ _ _
        · rw [hGetCongr Q' k.isLt (Nat.mod_lt _ h0) h2]
          exact right_mem_segment ℝ _ _
    have hVertInj : ∀ k₁ k₂ : Fin m, Q'[k₁.val]'k₁.isLt = Q'[k₂.val]'k₂.isLt → k₁ = k₂ := by
      intro k₁ k₂ hEq
      have hmem : Q'[k₁.val]'k₁.isLt ∈ E k₂ := by
        rw [hEq]
        exact left_mem_segment ℝ _ _
      rcases (hVertInE k₁ k₂).mp hmem with h1 | h2
      · exact Fin.ext h1
      · exfalso
        have hEq' : Q'[k₂.val]'k₂.isLt = Q'[(k₂.val + 1) % m]'(Nat.mod_lt _ h0) :=
          hEq.symm.trans (hGetCongr Q' k₁.isLt _ h2)
        exact hSimp.2.1 k₂ hEq'
    have hq0_ne_qd : q₀ ≠ q_d := by
      intro hEq
      have h := congrArg Fin.val (hVertInj ⟨0, h0⟩ ⟨d, hd⟩ hEq)
      dsimp only at h
      omega
    have hEr_inter_C : ∀ r : Fin m, E r ∩ C ⊆ {q₀, q_d} := by
      rintro r x ⟨hxE, hxC⟩
      dsimp only [C] at hxC
      rw [← insert_endpoints_openSegment ℝ q₀ q_d, Set.mem_insert_iff, Set.mem_insert_iff] at hxC
      rcases hxC with rfl | rfl | hxOpen
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact False.elim (Set.disjoint_left.mp hDisjOpen hxOpen (hE_sub r hxE))
    have hq0_in_Er : ∀ r : Fin m, q₀ ∈ E r ↔ r.val = 0 ∨ r.val = m - 1 := by
      intro r
      rw [show q₀ = Q'[(⟨0, h0⟩ : Fin m).val]'h0 from rfl, hVertInE ⟨0, h0⟩ r]
      dsimp only
      constructor
      · rintro (h1 | h2)
        · exact Or.inl h1.symm
        · by_cases hr_last : r.val = m - 1
          · exact Or.inr hr_last
          · have hlt : r.val + 1 < m := by omega
            rw [Nat.mod_eq_of_lt hlt] at h2
            omega
      · rintro (h1 | h2)
        · exact Or.inl h1.symm
        · right
          have hm_eq : r.val + 1 = m := by omega
          rw [hm_eq, Nat.mod_self]
    have hqd_in_Er : ∀ r : Fin m, q_d ∈ E r ↔ r.val = d ∨ r.val = d - 1 := by
      intro r
      rw [show q_d = Q'[(⟨d, hd⟩ : Fin m).val]'hd from rfl, hVertInE ⟨d, hd⟩ r]
      dsimp only
      constructor
      · rintro (h1 | h2)
        · exact Or.inl h1.symm
        · by_cases hr_last : r.val = m - 1
          · have hm_eq : r.val + 1 = m := by omega
            rw [hm_eq, Nat.mod_self] at h2
            omega
          · have hlt : r.val + 1 < m := by omega
            rw [Nat.mod_eq_of_lt hlt] at h2
            omega
      · rintro (h1 | h2)
        · exact Or.inl h1.symm
        · right
          have hlt : r.val + 1 < m := by omega
          rw [Nat.mod_eq_of_lt hlt]
          omega
    have hInter_q0 : ∀ r : Fin m, (r.val = 0 ∨ r.val = m - 1) → E r ∩ C ⊆ {q₀} := by
      rintro r hr0 x ⟨hxE, hxC⟩
      rcases hEr_inter_C r ⟨hxE, hxC⟩ with rfl | rfl
      · rfl
      · exfalso
        have hqd := (hqd_in_Er r).mp hxE
        omega
    have hInter_qd : ∀ r : Fin m, (r.val = d - 1 ∨ r.val = d) → E r ∩ C ⊆ {q_d} := by
      rintro r hrd x ⟨hxE, hxC⟩
      rcases hEr_inter_C r ⟨hxE, hxC⟩ with rfl | rfl
      · exfalso
        have hq0 := (hq0_in_Er r).mp hxE
        omega
      · rfl
    have hDisj_Er_C : ∀ r : Fin m,
        r.val ≠ 0 → r.val ≠ m - 1 → r.val ≠ d - 1 → r.val ≠ d → Disjoint (E r) C := by
      intro r h1 h2 h3 h4
      rw [Set.disjoint_left]
      intro x hxE hxC
      rcases hEr_inter_C r ⟨hxE, hxC⟩ with rfl | rfl
      · have := (hq0_in_Er r).mp hxE; omega
      · have := (hqd_in_Er r).mp hxE; omega

    
    have hLenQ1 : Q₁.length = d + 1 := by
      dsimp only [Q₁, chordPolyLeft]
      rw [List.length_take]
      omega
    have h0_Q1 : 0 < Q₁.length := by omega
    have hGetQ1 : ∀ (i : ℕ) (hi : i < Q₁.length),
        Q₁[i]'hi = Q'[i]'(by omega) := by
      intro i hi
      dsimp only [Q₁, chordPolyLeft]
      exact List.getElem_take
    have hEdgeQ1_lt : ∀ (i : Fin Q₁.length) (hi : i.val < d),
        Q₁[i.val]'i.isLt = Q'[i.val]'(by omega) ∧
        Q₁[(i.val + 1) % Q₁.length]'(Nat.mod_lt _ h0_Q1) =
          Q'[(i.val + 1) % m]'(Nat.mod_lt _ h0) ∧
        segment ℝ (Q₁[i.val]'i.isLt) (Q₁[(i.val + 1) % Q₁.length]'(Nat.mod_lt _ h0_Q1)) =
          E ⟨i.val, by omega⟩ := by
      intro i hi
      have hmod1 : (i.val + 1) % Q₁.length = i.val + 1 :=
        Nat.mod_eq_of_lt (by omega)
      have hmodm : (i.val + 1) % m = i.val + 1 :=
        Nat.mod_eq_of_lt (by omega)
      have hv0 : Q₁[i.val]'i.isLt = Q'[i.val]'(by omega) := hGetQ1 i.val i.isLt
      have hv1 : Q₁[(i.val + 1) % Q₁.length]'(Nat.mod_lt _ h0_Q1) =
          Q'[(i.val + 1) % m]'(Nat.mod_lt _ h0) := by
        rw [hGetQ1]
        exact hGetCongr Q' _ _ (hmod1.trans hmodm.symm)
      exact ⟨hv0, hv1, by dsimp only [E]; rw [hv0, hv1]⟩
    have hEdgeQ1_eq : ∀ (i : Fin Q₁.length), i.val = d →
        Q₁[i.val]'i.isLt = q_d ∧
        Q₁[(i.val + 1) % Q₁.length]'(Nat.mod_lt _ h0_Q1) = q₀ ∧
        segment ℝ (Q₁[i.val]'i.isLt) (Q₁[(i.val + 1) % Q₁.length]'(Nat.mod_lt _ h0_Q1)) = C := by
      intro i hid
      have hmod0 : (i.val + 1) % Q₁.length = 0 := by
        rw [hid, hLenQ1, Nat.mod_self]
      have hv0 : Q₁[i.val]'i.isLt = q_d := by
        rw [hGetQ1]
        exact hGetCongr Q' _ hd hid
      have hv1 : Q₁[(i.val + 1) % Q₁.length]'(Nat.mod_lt _ h0_Q1) = q₀ := by
        rw [hGetQ1]
        exact hGetCongr Q' _ h0 hmod0
      exact ⟨hv0, hv1, by dsimp only [C]; rw [hv0, hv1, segment_symm]⟩
    have hSubQ1 : polyEdgeSet2D Q₁ ⊆ polyEdgeSet2D Q' ∪ C := by
      rintro x hx
      simp only [polyEdgeSet2D, Set.mem_iUnion] at hx
      rcases hx with ⟨i, hxi⟩
      by_cases hi : i.val < d
      · rw [(hEdgeQ1_lt i hi).2.2] at hxi
        exact Or.inl (hE_sub ⟨i.val, by omega⟩ hxi)
      · have hid : i.val = d := by omega
        rw [(hEdgeQ1_eq i hid).2.2] at hxi
        exact Or.inr hxi
    have hSimpQ1 : IsSimplePoly2D Q₁ := by
      refine ⟨by omega, ?_, ?_, ?_⟩
      · intro i
        by_cases hi : i.val < d
        · rw [(hEdgeQ1_lt i hi).1, (hEdgeQ1_lt i hi).2.1]
          exact hSimp.2.1 ⟨i.val, by omega⟩
        · have hid : i.val = d := by omega
          rw [(hEdgeQ1_eq i hid).1, (hEdgeQ1_eq i hid).2.1]
          exact hq0_ne_qd.symm
      · intro i
        let i1 : Fin Q₁.length := ⟨(i.val + 1) % Q₁.length, Nat.mod_lt _ h0_Q1⟩
        have hNext2 : (i1.val + 1) % Q₁.length = (i.val + 2) % Q₁.length := by
          dsimp only [i1]
          rw [hModAdd, Nat.add_assoc]
        rw [hGetCongr Q₁ (Nat.mod_lt (i.val + 2) h0_Q1) (Nat.mod_lt (i1.val + 1) h0_Q1) hNext2.symm]
        by_cases hi2 : i.val + 1 < d
        · have hi : i.val < d := by omega
          have hi1_val : i1.val = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hi1_lt : i1.val < d := by omega
          rw [(hEdgeQ1_lt i hi).2.2, (hEdgeQ1_lt i1 hi1_lt).2.2]
          have hEqNext : (⟨i1.val, by omega⟩ : Fin m) =
              ⟨(i.val + 1) % m, Nat.mod_lt _ h0⟩ :=
            Fin.ext (hi1_val.trans (Nat.mod_eq_of_lt (by omega)).symm)
          have hV : Q₁[i1.val]'i1.isLt = Q'[(i.val + 1) % m]'(Nat.mod_lt _ h0) :=
            (hGetQ1 i1.val i1.isLt).trans (hGetCongr Q' _ _ (hi1_val.trans (Nat.mod_eq_of_lt (by omega)).symm))
          rw [hEqNext, hV]
          exact hAdjE ⟨i.val, by omega⟩
        · by_cases hid1 : i.val = d - 1
          · have hi : i.val < d := by omega
            have hi1_val : i1.val = d := by
              dsimp only [i1]
              rw [show i.val + 1 = d by omega, hLenQ1]
              exact Nat.mod_eq_of_lt (by omega)
            rw [(hEdgeQ1_lt i hi).2.2, (hEdgeQ1_eq i1 hi1_val).2.2, (hEdgeQ1_eq i1 hi1_val).1]
            exact hInter_qd ⟨i.val, by omega⟩ (Or.inl hid1)
          · have hid : i.val = d := by omega
            have hi1_val : i1.val = 0 := by
              dsimp only [i1]
              rw [hid, hLenQ1, Nat.mod_self]
            have hi1_lt : i1.val < d := by omega
            rw [(hEdgeQ1_eq i hid).2.2, (hEdgeQ1_lt i1 hi1_lt).2.2]
            have hV : Q₁[i1.val]'i1.isLt = q₀ :=
              (hGetQ1 i1.val i1.isLt).trans (hGetCongr Q' _ h0 hi1_val)
            have hE0 : E ⟨i1.val, by omega⟩ = E ⟨0, h0⟩ := by
              congr 1
              exact Fin.ext hi1_val
            rw [hE0, hV, Set.inter_comm]
            exact hInter_q0 ⟨0, h0⟩ (Or.inl rfl)
      · intro i j hij hij1 hji1
        by_cases hi : i.val < d <;> by_cases hj : j.val < d
        · rw [(hEdgeQ1_lt i hi).2.2, (hEdgeQ1_lt j hj).2.2]
          have hi1_eq : (i.val + 1) % Q₁.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hj1_eq : (j.val + 1) % Q₁.length = j.val + 1 := Nat.mod_eq_of_lt (by omega)
          have him : (i.val + 1) % Q'.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hjm : (j.val + 1) % Q'.length = j.val + 1 := Nat.mod_eq_of_lt (by omega)
          exact hSimp.2.2.2 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
            (by dsimp only; exact hij)
            (by dsimp only; omega)
            (by dsimp only; omega)
        · have hjd : j.val = d := by omega
          rw [(hEdgeQ1_lt i hi).2.2, (hEdgeQ1_eq j hjd).2.2]
          have hi1_eq : (i.val + 1) % Q₁.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hj1_eq : (j.val + 1) % Q₁.length = 0 := by rw [hjd, hLenQ1, Nat.mod_self]
          exact hDisj_Er_C ⟨i.val, by omega⟩
            (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
        · have hid : i.val = d := by omega
          rw [(hEdgeQ1_eq i hid).2.2, (hEdgeQ1_lt j hj).2.2]
          have hi1_eq : (i.val + 1) % Q₁.length = 0 := by rw [hid, hLenQ1, Nat.mod_self]
          have hj1_eq : (j.val + 1) % Q₁.length = j.val + 1 := Nat.mod_eq_of_lt (by omega)
          exact (hDisj_Er_C ⟨j.val, by omega⟩
            (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)).symm
        · omega

    
    have hQ2_cons : Q₂ = q₀ :: Q'.drop d := by
      rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos h0) with ⟨x₀, xs, hEq⟩
      have hq0_eq : q₀ = x₀ := by
        dsimp only [q₀]
        simp only [hEq, List.getElem_cons_zero]
      have hQ2_eq : Q₂ = x₀ :: (x₀ :: xs).drop d := by
        dsimp only [Q₂]
        rw [hEq]
        rfl
      rw [hQ2_eq, hq0_eq, ← hEq]
    have hLenQ2 : Q₂.length = m - d + 1 := by
      rw [hQ2_cons, List.length_cons, List.length_drop]
    have h0_Q2 : 0 < Q₂.length := by omega
    have hGetQ2_zero : ∀ h20 : 0 < Q₂.length, Q₂[0]'h20 = q₀ := by
      intro h20
      simp only [hQ2_cons, List.getElem_cons_zero]
    have hGetQ2_pos : ∀ (i : ℕ) (hi : i < Q₂.length), 1 ≤ i →
        Q₂[i]'hi = Q'[d + i - 1]'(by omega) := by
      intro i hi hi1
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have hj : j < (Q'.drop d).length := by
        rw [List.length_drop]
        omega
      have hcons : Q₂[j + 1]'hi = (Q'.drop d)[j]'hj := by
        simp only [hQ2_cons, List.getElem_cons_succ]
      rw [hcons, List.getElem_drop]
      exact hGetCongr Q' _ _ (by omega)
    have hQ2_head : ∀ (h20 : 0 < Q₂.length) (h21 : 1 < Q₂.length),
        Q₂[0]'h20 = q₀ ∧ Q₂[1]'h21 = q_d := by
      intro h20 h21
      refine ⟨hGetQ2_zero h20, ?_⟩
      rw [hGetQ2_pos 1 h21 (le_refl 1)]
      exact hGetCongr Q' _ hd (by omega)
    have hEdgeQ2_zero : ∀ (i : Fin Q₂.length), i.val = 0 →
        Q₂[i.val]'i.isLt = q₀ ∧
        Q₂[(i.val + 1) % Q₂.length]'(Nat.mod_lt _ h0_Q2) = q_d ∧
        segment ℝ (Q₂[i.val]'i.isLt) (Q₂[(i.val + 1) % Q₂.length]'(Nat.mod_lt _ h0_Q2)) = C := by
      intro i hi0
      have hmod1 : (i.val + 1) % Q₂.length = 1 := by
        rw [hi0]
        exact Nat.mod_eq_of_lt (by omega)
      have hv0 : Q₂[i.val]'i.isLt = q₀ := by
        rw [hGetCongr Q₂ i.isLt h0_Q2 hi0]
        exact hGetQ2_zero h0_Q2
      have hv1 : Q₂[(i.val + 1) % Q₂.length]'(Nat.mod_lt _ h0_Q2) = q_d := by
        have h1lt : 1 < Q₂.length := by omega
        rw [hGetCongr Q₂ _ h1lt hmod1]
        exact (hQ2_head h0_Q2 h1lt).2
      exact ⟨hv0, hv1, by dsimp only [C]; rw [hv0, hv1]⟩
    have hEdgeQ2_pos : ∀ (i : Fin Q₂.length) (hi1 : 1 ≤ i.val),
        let r : Fin m := ⟨d + i.val - 1, by omega⟩
        Q₂[i.val]'i.isLt = Q'[r.val]'r.isLt ∧
        Q₂[(i.val + 1) % Q₂.length]'(Nat.mod_lt _ h0_Q2) =
          Q'[(r.val + 1) % m]'(Nat.mod_lt _ h0) ∧
        segment ℝ (Q₂[i.val]'i.isLt) (Q₂[(i.val + 1) % Q₂.length]'(Nat.mod_lt _ h0_Q2)) =
          E r := by
      intro i hi1 r
      have hv0 : Q₂[i.val]'i.isLt = Q'[r.val]'r.isLt := hGetQ2_pos i.val i.isLt hi1
      have hv1 : Q₂[(i.val + 1) % Q₂.length]'(Nat.mod_lt _ h0_Q2) =
          Q'[(r.val + 1) % m]'(Nat.mod_lt _ h0) := by
        by_cases hlt : i.val + 1 < Q₂.length
        · have hmodQ2 : (i.val + 1) % Q₂.length = i.val + 1 := Nat.mod_eq_of_lt hlt
          have hmodm : (r.val + 1) % m = d + i.val := by
            dsimp only [r]
            rw [show d + i.val - 1 + 1 = d + i.val by omega]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hGetCongr Q₂ _ hlt hmodQ2, hGetQ2_pos (i.val + 1) hlt (by omega)]
          exact hGetCongr Q' _ _ (by omega)
        · have heq : i.val + 1 = Q₂.length := by omega
          have hmodQ2 : (i.val + 1) % Q₂.length = 0 := by rw [heq, Nat.mod_self]
          have hmodm : (r.val + 1) % m = 0 := by
            dsimp only [r]
            rw [show d + i.val - 1 + 1 = m by omega, Nat.mod_self]
          rw [hGetCongr Q₂ _ h0_Q2 hmodQ2, hGetQ2_zero h0_Q2]
          exact hGetCongr Q' h0 _ hmodm.symm
      exact ⟨hv0, hv1, by dsimp only [E]; rw [hv0, hv1]⟩
    have hSubQ2 : polyEdgeSet2D Q₂ ⊆ polyEdgeSet2D Q' ∪ C := by
      rintro x hx
      simp only [polyEdgeSet2D, Set.mem_iUnion] at hx
      rcases hx with ⟨i, hxi⟩
      by_cases hi0 : i.val = 0
      · rw [(hEdgeQ2_zero i hi0).2.2] at hxi
        exact Or.inr hxi
      · have hi1 : 1 ≤ i.val := by omega
        rw [(hEdgeQ2_pos i hi1).2.2] at hxi
        exact Or.inl (hE_sub _ hxi)
    have hSimpQ2 : IsSimplePoly2D Q₂ := by
      refine ⟨by omega, ?_, ?_, ?_⟩
      · intro i
        by_cases hi0 : i.val = 0
        · rw [(hEdgeQ2_zero i hi0).1, (hEdgeQ2_zero i hi0).2.1]
          exact hq0_ne_qd
        · have hi1 : 1 ≤ i.val := by omega
          rw [(hEdgeQ2_pos i hi1).1, (hEdgeQ2_pos i hi1).2.1]
          exact hSimp.2.1 ⟨d + i.val - 1, by omega⟩
      · intro i
        let i_next : Fin Q₂.length := ⟨(i.val + 1) % Q₂.length, Nat.mod_lt _ h0_Q2⟩
        have hNext2 : (i_next.val + 1) % Q₂.length = (i.val + 2) % Q₂.length := by
          dsimp only [i_next]
          rw [hModAdd, Nat.add_assoc]
        rw [hGetCongr Q₂ (Nat.mod_lt (i.val + 2) h0_Q2) (Nat.mod_lt (i_next.val + 1) h0_Q2) hNext2.symm]
        by_cases hi0 : i.val = 0
        · have hin_val : i_next.val = 1 := by
            dsimp only [i_next]
            rw [hi0]
            exact Nat.mod_eq_of_lt (by omega)
          have hin_pos : 1 ≤ i_next.val := by omega
          rw [(hEdgeQ2_zero i hi0).2.2, (hEdgeQ2_pos i_next hin_pos).2.2]
          have hEd : E ⟨d + i_next.val - 1, by omega⟩ = E ⟨d, hd⟩ :=
            congrArg E (Fin.ext (by dsimp only; omega))
          have hV : Q₂[i_next.val]'i_next.isLt = q_d := by
            rw [hGetQ2_pos i_next.val i_next.isLt hin_pos]
            exact hGetCongr Q' _ hd (by omega)
          rw [hEd, hV, Set.inter_comm]
          exact hInter_qd ⟨d, hd⟩ (Or.inr rfl)
        · have hi1 : 1 ≤ i.val := by omega
          by_cases hlt : i.val + 1 < Q₂.length
          · have hin_val : i_next.val = i.val + 1 := Nat.mod_eq_of_lt hlt
            have hin_pos : 1 ≤ i_next.val := by omega
            rw [(hEdgeQ2_pos i hi1).2.2, (hEdgeQ2_pos i_next hin_pos).2.2]
            let r : Fin m := ⟨d + i.val - 1, by omega⟩
            have hr_next : (r.val + 1) % m = d + i_next.val - 1 := by
              dsimp only [r]
              rw [hin_val, show d + i.val - 1 + 1 = d + i.val by omega,
                  show d + (i.val + 1) - 1 = d + i.val by omega]
              exact Nat.mod_eq_of_lt (by omega)
            have hEr : E ⟨d + i_next.val - 1, by omega⟩ = E ⟨(r.val + 1) % m, Nat.mod_lt _ h0⟩ := by
              congr 1; exact Fin.ext hr_next.symm
            have hV : Q₂[i_next.val]'i_next.isLt = Q'[(r.val + 1) % m]'(Nat.mod_lt _ h0) :=
              (hGetQ2_pos i_next.val i_next.isLt hin_pos).trans (hGetCongr Q' _ _ hr_next.symm)
            rw [hEr, hV]
            exact hAdjE r
          · have heq : i.val + 1 = Q₂.length := by omega
            have hin_val : i_next.val = 0 := by
              dsimp only [i_next]
              rw [heq, Nat.mod_self]
            rw [(hEdgeQ2_pos i hi1).2.2, (hEdgeQ2_zero i_next hin_val).2.2,
                (hEdgeQ2_zero i_next hin_val).1]
            exact hInter_q0 ⟨d + i.val - 1, by omega⟩ (Or.inr (by dsimp only; omega))
      · intro i j hij hij1 hji1
        by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
        · omega
        · have hj1 : 1 ≤ j.val := by omega
          rw [(hEdgeQ2_zero i hi0).2.2, (hEdgeQ2_pos j hj1).2.2]
          have hi1_eq : (i.val + 1) % Q₂.length = 1 := by
            rw [hi0]; exact Nat.mod_eq_of_lt (by omega)
          have hj_not_last : j.val + 1 < Q₂.length := by
            by_contra hge
            have hjeq : j.val + 1 = Q₂.length := by omega
            rw [hjeq, Nat.mod_self] at hji1
            exact hji1 hi0.symm
          exact (hDisj_Er_C ⟨d + j.val - 1, by omega⟩
            (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)).symm
        · have hi1 : 1 ≤ i.val := by omega
          rw [(hEdgeQ2_pos i hi1).2.2, (hEdgeQ2_zero j hj0).2.2]
          have hj1_eq : (j.val + 1) % Q₂.length = 1 := by
            rw [hj0]; exact Nat.mod_eq_of_lt (by omega)
          have hi_not_last : i.val + 1 < Q₂.length := by
            by_contra hge
            have hieq : i.val + 1 = Q₂.length := by omega
            rw [hieq, Nat.mod_self] at hij1
            exact hij1 hj0.symm
          exact hDisj_Er_C ⟨d + i.val - 1, by omega⟩
            (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
        · have hi1 : 1 ≤ i.val := by omega
          have hj1 : 1 ≤ j.val := by omega
          rw [(hEdgeQ2_pos i hi1).2.2, (hEdgeQ2_pos j hj1).2.2]
          let r_i : Fin m := ⟨d + i.val - 1, by omega⟩
          let r_j : Fin m := ⟨d + j.val - 1, by omega⟩
          refine hSimp.2.2.2 r_i r_j (by dsimp only [r_i, r_j]; omega) ?_ ?_
          · by_cases hilt : i.val + 1 < Q₂.length
            · have hi_mod : (i.val + 1) % Q₂.length = i.val + 1 := Nat.mod_eq_of_lt hilt
              have hr_mod : (r_i.val + 1) % Q'.length = d + i.val := by
                dsimp only [r_i]
                rw [show d + i.val - 1 + 1 = d + i.val by omega]
                exact Nat.mod_eq_of_lt (by omega)
              dsimp only [r_j]
              omega
            · have hi_mod : (i.val + 1) % Q₂.length = 0 := by
                rw [show i.val + 1 = Q₂.length by omega, Nat.mod_self]
              have hr_mod : (r_i.val + 1) % Q'.length = 0 := by
                dsimp only [r_i]
                rw [show d + i.val - 1 + 1 = Q'.length by omega, Nat.mod_self]
              dsimp only [r_j]
              omega
          · by_cases hjlt : j.val + 1 < Q₂.length
            · have hj_mod : (j.val + 1) % Q₂.length = j.val + 1 := Nat.mod_eq_of_lt hjlt
              have hr_mod : (r_j.val + 1) % Q'.length = d + j.val := by
                dsimp only [r_j]
                rw [show d + j.val - 1 + 1 = d + j.val by omega]
                exact Nat.mod_eq_of_lt (by omega)
              dsimp only [r_i]
              omega
            · have hj_mod : (j.val + 1) % Q₂.length = 0 := by
                rw [show j.val + 1 = Q₂.length by omega, Nat.mod_self]
              have hr_mod : (r_j.val + 1) % Q'.length = 0 := by
                dsimp only [r_j]
                rw [show d + j.val - 1 + 1 = Q'.length by omega, Nat.mod_self]
              dsimp only [r_i]
              omega

    
    have hWRayAdd : ∀ x : ℝ × ℝ, wRay Q₁ x + wRay Q₂ x = wRay Q' x := by
      intro x
      let ec : ℕ → ℤ := fun r =>
        if hr : r < m then
          edgeCrossInt (Q'[r]'hr) (Q'[(r + 1) % m]'(Nat.mod_lt _ h0)) x
        else 0
      have hwQ' : wRay Q' x = ∑ r ∈ Finset.range m, ec r := by
        dsimp only [wRay, m]
        rw [← Fin.sum_univ_def, Finset.sum_fin_eq_sum_range]
      let ec1 : ℕ → ℤ := fun r => if r < d then ec r else edgeCrossInt q_d q₀ x
      have hwQ1 : wRay Q₁ x = (∑ r ∈ Finset.range d, ec r) + edgeCrossInt q_d q₀ x := by
        dsimp only [wRay]
        rw [← Fin.sum_univ_def, Finset.sum_fin_eq_sum_range]
        have hEq1 : (∑ r ∈ Finset.range Q₁.length,
            if hr : r < Q₁.length then
              edgeCrossInt (Q₁[r]'hr) (Q₁[(r + 1) % Q₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr))) x
            else 0) = ∑ r ∈ Finset.range Q₁.length, ec1 r := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hr_lt : r < Q₁.length := Finset.mem_range.mp hr
          simp only [hr_lt, ↓reduceDIte, ec1]
          by_cases hrd : r < d
          · have hrm : r < m := by omega
            simp only [hrd, ↓reduceIte, ec, hrm, ↓reduceDIte]
            have hE := hEdgeQ1_lt ⟨r, hr_lt⟩ hrd
            rw [hE.1, hE.2.1]
          · have hreq : r = d := by omega
            simp only [hrd, ↓reduceIte]
            have hE := hEdgeQ1_eq ⟨r, hr_lt⟩ hreq
            rw [hE.1, hE.2.1]
        rw [hEq1, hLenQ1, Finset.sum_range_succ]
        congr 1
        · refine Finset.sum_congr rfl fun r hr => ?_
          have hrd : r < d := Finset.mem_range.mp hr
          simp only [ec1, hrd, ↓reduceIte]
        · simp only [ec1, Nat.lt_irrefl, ↓reduceIte]
      let ec2 : ℕ → ℤ := fun i => if i = 0 then edgeCrossInt q₀ q_d x else ec (d + i - 1)
      have hwQ2 : wRay Q₂ x = edgeCrossInt q₀ q_d x + ∑ j ∈ Finset.range (m - d), ec (d + j) := by
        dsimp only [wRay]
        rw [← Fin.sum_univ_def, Finset.sum_fin_eq_sum_range]
        have hEq2 : (∑ i ∈ Finset.range Q₂.length,
            if hi : i < Q₂.length then
              edgeCrossInt (Q₂[i]'hi) (Q₂[(i + 1) % Q₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))) x
            else 0) = ∑ i ∈ Finset.range Q₂.length, ec2 i := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi_lt : i < Q₂.length := Finset.mem_range.mp hi
          simp only [hi_lt, ↓reduceDIte, ec2]
          by_cases hi0 : i = 0
          · subst hi0
            simp only [↓reduceIte]
            have hE := hEdgeQ2_zero ⟨0, hi_lt⟩ rfl
            rw [hE.1, hE.2.1]
          · have hi1 : 1 ≤ i := by omega
            have hrm : d + i - 1 < m := by omega
            simp only [hi0, ↓reduceIte, ec, hrm, ↓reduceDIte]
            have hE := hEdgeQ2_pos ⟨i, hi_lt⟩ hi1
            rw [hE.1, hE.2.1]
        rw [hEq2, show Q₂.length = 1 + (m - d) by omega, Finset.sum_range_add, Finset.sum_range_one]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1j_ne : 1 + j ≠ 0 := by omega
        simp only [ec2, h1j_ne, ↓reduceIte, show d + (1 + j) - 1 = d + j by omega]
      rw [hwQ1, hwQ2, hwQ', hWind.1 q_d q₀ x]
      have hMerge : (∑ r ∈ Finset.range d, ec r) + (∑ j ∈ Finset.range (m - d), ec (d + j)) =
          ∑ r ∈ Finset.range m, ec r := by
        rw [← Finset.sum_range_add ec d (m - d), show d + (m - d) = m by omega]
      omega

    
    have hOpenNeEnd : ∀ (a b z : ℝ × ℝ), a ≠ b → z ∈ openSegment ℝ a b → z ≠ a ∧ z ≠ b := by
      intro a b z hab hz
      exact ⟨fun hza => hab ((left_mem_openSegment_iff.mp (hza ▸ hz)).symm.symm),
             fun hzb => hab (right_mem_openSegment_iff.mp (hzb ▸ hz))⟩

    
    have hOuter1 : ∀ (k : ℕ) (hk : k < m), 1 ≤ k → k < d →
        Q'[k]'hk ∉ polyEdgeSet2D Q₂ ∧
        Disjoint (openSegment ℝ (Q'[k]'hk) (Q'[(k + 1) % m]'(Nat.mod_lt _ h0)))
          (polyEdgeSet2D Q₂) := by
      intro k hk hk1 hkd
      refine ⟨?_, ?_⟩
      · intro hmem
        simp only [polyEdgeSet2D, Set.mem_iUnion] at hmem
        rcases hmem with ⟨i, hxi⟩
        by_cases hi0 : i.val = 0
        · rw [(hEdgeQ2_zero i hi0).2.2] at hxi
          have hkE : Q'[k]'hk ∈ E ⟨k, hk⟩ := left_mem_segment ℝ _ _
          rcases hEr_inter_C ⟨k, hk⟩ ⟨hkE, hxi⟩ with hEq0 | hEqd
          · have := congrArg Fin.val (hVertInj ⟨k, hk⟩ ⟨0, h0⟩ hEq0); dsimp at this; omega
          · have := congrArg Fin.val (hVertInj ⟨k, hk⟩ ⟨d, hd⟩ hEqd); dsimp at this; omega
        · have hi1 : 1 ≤ i.val := by omega
          rw [(hEdgeQ2_pos i hi1).2.2] at hxi
          let r : Fin m := ⟨d + i.val - 1, by omega⟩
          rcases (hVertInE ⟨k, hk⟩ r).mp hxi with h1 | h2
          · dsimp only [r] at h1; omega
          · by_cases hr_lt : r.val + 1 < m
            · dsimp only [r] at hr_lt h2; rw [Nat.mod_eq_of_lt hr_lt] at h2; omega
            · dsimp only [r] at hr_lt h2
              have hr_eq : d + i.val - 1 + 1 = m := by omega
              rw [hr_eq, Nat.mod_self] at h2; omega
      · rw [Set.disjoint_left]
        intro z hzOpen hzQ2
        have hNeEnd := hSimp.2.1 ⟨k, hk⟩
        obtain ⟨hza, hzb⟩ := hOpenNeEnd _ _ z hNeEnd hzOpen
        have hzEk : z ∈ E ⟨k, hk⟩ := openSegment_subset_segment ℝ _ _ hzOpen
        have hk_mod : (k + 1) % Q'.length = k + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [polyEdgeSet2D, Set.mem_iUnion] at hzQ2
        rcases hzQ2 with ⟨i, hzi⟩
        by_cases hi0 : i.val = 0
        · rw [(hEdgeQ2_zero i hi0).2.2] at hzi
          by_cases hkd1 : k = d - 1
          · have hzd : z = q_d := Set.mem_singleton_iff.mp
              (hInter_qd ⟨k, hk⟩ (Or.inl hkd1) ⟨hzEk, hzi⟩)
            exact hzb (hzd.trans (hGetCongr Q' hd _ (by dsimp only; omega)))
          · exact Set.disjoint_left.mp
              (hDisj_Er_C ⟨k, hk⟩ (by dsimp only; omega) (by dsimp only; omega)
                (by dsimp only; exact hkd1) (by dsimp only; omega)) hzEk hzi
        · have hi1 : 1 ≤ i.val := by omega
          rw [(hEdgeQ2_pos i hi1).2.2] at hzi
          let r : Fin m := ⟨d + i.val - 1, by omega⟩
          change z ∈ E r at hzi
          by_cases hadj : (k + 1) % Q'.length = r.val
          · have hr_eq : r = ⟨(k + 1) % m, Nat.mod_lt _ h0⟩ := Fin.ext hadj.symm
            rw [hr_eq] at hzi
            exact hzb (Set.mem_singleton_iff.mp (hAdjE ⟨k, hk⟩ ⟨hzEk, hzi⟩))
          · have hne_rk : (r.val + 1) % Q'.length ≠ k := by
              by_cases hr_lt : r.val + 1 < Q'.length
              · rw [Nat.mod_eq_of_lt hr_lt]; dsimp only [r]; omega
              · rw [show r.val + 1 = Q'.length by dsimp only [r] at hr_lt ⊢; omega, Nat.mod_self]; omega
            exact Set.disjoint_left.mp
              (hSimp.2.2.2 ⟨k, hk⟩ r (by dsimp only [r]; omega) hadj hne_rk) hzEk hzi

    
    have hOuter2 : ∀ (k : ℕ) (hk : k < m), d < k →
        Q'[k]'hk ∉ polyEdgeSet2D Q₁ ∧
        Disjoint (openSegment ℝ (Q'[k]'hk) (Q'[(k + 1) % m]'(Nat.mod_lt _ h0)))
          (polyEdgeSet2D Q₁) := by
      intro k hk hdk
      refine ⟨?_, ?_⟩
      · intro hmem
        simp only [polyEdgeSet2D, Set.mem_iUnion] at hmem
        rcases hmem with ⟨i, hxi⟩
        by_cases hi : i.val < d
        · rw [(hEdgeQ1_lt i hi).2.2] at hxi
          rcases (hVertInE ⟨k, hk⟩ ⟨i.val, by omega⟩).mp hxi with h1 | h2
          · dsimp at h1; omega
          · dsimp at h2
            rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < m)] at h2
            omega
        · have hid : i.val = d := by omega
          rw [(hEdgeQ1_eq i hid).2.2] at hxi
          have hkE : Q'[k]'hk ∈ E ⟨k, hk⟩ := left_mem_segment ℝ _ _
          rcases hEr_inter_C ⟨k, hk⟩ ⟨hkE, hxi⟩ with hEq0 | hEqd
          · have := congrArg Fin.val (hVertInj ⟨k, hk⟩ ⟨0, h0⟩ hEq0); dsimp at this; omega
          · have := congrArg Fin.val (hVertInj ⟨k, hk⟩ ⟨d, hd⟩ hEqd); dsimp at this; omega
      · rw [Set.disjoint_left]
        intro z hzOpen hzQ1
        have hNeEnd := hSimp.2.1 ⟨k, hk⟩
        obtain ⟨hza, hzb⟩ := hOpenNeEnd _ _ z hNeEnd hzOpen
        have hzEk : z ∈ E ⟨k, hk⟩ := openSegment_subset_segment ℝ _ _ hzOpen
        simp only [polyEdgeSet2D, Set.mem_iUnion] at hzQ1
        rcases hzQ1 with ⟨i, hzi⟩
        by_cases hi : i.val < d
        · rw [(hEdgeQ1_lt i hi).2.2] at hzi
          let r : Fin m := ⟨i.val, by omega⟩
          change z ∈ E r at hzi
          by_cases hadj : (k + 1) % Q'.length = r.val
          · have hr_eq : r = ⟨(k + 1) % m, Nat.mod_lt _ h0⟩ := Fin.ext hadj.symm
            rw [hr_eq] at hzi
            exact hzb (Set.mem_singleton_iff.mp (hAdjE ⟨k, hk⟩ ⟨hzEk, hzi⟩))
          · have hne_rk : (r.val + 1) % Q'.length ≠ k := by
              dsimp only [r]
              rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < Q'.length)]
              omega
            exact Set.disjoint_left.mp
              (hSimp.2.2.2 ⟨k, hk⟩ r (by dsimp only [r]; omega) hadj hne_rk) hzEk hzi
        · have hid : i.val = d := by omega
          rw [(hEdgeQ1_eq i hid).2.2] at hzi
          by_cases hkm1 : k = m - 1
          · have hzq0 : z = q₀ := Set.mem_singleton_iff.mp
              (hInter_q0 ⟨k, hk⟩ (Or.inr hkm1) ⟨hzEk, hzi⟩)
            have hk_mod0 : (k + 1) % Q'.length = 0 := by
              rw [show k + 1 = Q'.length by omega, Nat.mod_self]
            exact hzb (hzq0.trans (hGetCongr Q' h0 _ hk_mod0.symm))
          · exact Set.disjoint_left.mp
              (hDisj_Er_C ⟨k, hk⟩ (by dsimp only; omega) (by dsimp only; exact hkm1)
                (by dsimp only; omega) (by dsimp only; omega)) hzEk hzi

    exact ⟨hSimpQ1, hSimpQ2, hQ2_head, hSubQ1, hSubQ2, hWRayAdd, hOuter1, hOuter2⟩

  
  have hClosedEdges : ∀ Q : List (ℝ × ℝ), IsClosed (polyEdgeSet2D Q) := by
    intro Q
    refine isClosed_iUnion_of_finite fun i => ?_
    rw [segment_eq_image ℝ]
    exact (isCompact_Icc.image
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))).isClosed

  have hOffEdgeBall : ∀ (Q : List (ℝ × ℝ)), 3 ≤ Q.length → ∀ x ∉ polyEdgeSet2D Q,
      ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Metric.ball x r,
        y ∉ polyEdgeSet2D Q ∧ wRay Q y = wRay Q x := by
    intro Q h3 x hx
    have hOpen : IsOpen ((polyEdgeSet2D Q)ᶜ) := (hClosedEdges Q).isOpen_compl
    obtain ⟨r, hr, hSub⟩ := Metric.isOpen_iff.mp hOpen x hx
    have hDisj : Disjoint (Metric.ball x r) (polyEdgeSet2D Q) :=
      Set.disjoint_left.mpr fun y hy => hSub hy
    refine ⟨r, hr, fun y hy => ⟨hSub hy, ?_⟩⟩
    exact hWind.2.2.1 Q h3 (Metric.ball x r) (convex_ball x r).isPreconnected
      hDisj y hy x (Metric.mem_ball_self hr)

  have hMidInOpen : ∀ a b : ℝ × ℝ, (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b ∈ openSegment ℝ a b :=
    fun a b => ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩

  have hHalfSegSub : ∀ a b : ℝ × ℝ,
      segment ℝ a ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) ⊆ insert a (openSegment ℝ a b) := by
    rintro a b _ ⟨u, v, hu, hv, huv, rfl⟩
    rcases eq_or_lt_of_le hv with rfl | hv_pos
    · have hu1 : u = 1 := by linarith
      rw [hu1, one_smul, zero_smul, add_zero]
      exact Set.mem_insert a _
    · right
      refine ⟨u + v / 2, v / 2, by linarith, by linarith, by linarith, ?_⟩
      module

  have hPerturbInBall : ∀ (c nL : ℝ × ℝ) (r₀ δ₀ : ℝ), 0 < r₀ → 0 < δ₀ →
      ∃ δ : ℝ, 0 < δ ∧ δ < δ₀ ∧
        c + δ • nL ∈ Metric.ball c r₀ ∧ c - δ • nL ∈ Metric.ball c r₀ := by
    intro c nL r₀ δ₀ hr₀ hδ₀
    have hDenPos : 0 < ‖nL‖ + 1 := by linarith [norm_nonneg nL]
    let δ : ℝ := min (δ₀ / 2) ((r₀ / 2) / (‖nL‖ + 1))
    have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos (by linarith) hDenPos)
    have hδ_lt : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hδ_le_div : δ ≤ (r₀ / 2) / (‖nL‖ + 1) := min_le_right _ _
    have hMulLe : δ * (‖nL‖ + 1) ≤ r₀ / 2 := (le_div_iff₀ hDenPos).mp hδ_le_div
    have hNormLt : ‖δ • nL‖ < r₀ := by
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos)]
      nlinarith [norm_nonneg nL]
    refine ⟨δ, hδ_pos, hδ_lt, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hNormLt
    · rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      exact hNormLt

  have hExclude : ∀ (Q' : List (ℝ × ℝ)) (d k₁ k₂ : ℕ),
      2 ≤ d → d + 2 ≤ Q'.length → 1 ≤ k₁ → k₁ < d → d < k₂ → k₂ < Q'.length →
      IsSimplePoly2D Q' →
      (∀ x : ℝ × ℝ, wRay Q' x = 0 ∨ wRay Q' x = 1) →
      ∀ (h0 : 0 < Q'.length) (hd : d < Q'.length) (hk₁ : k₁ < Q'.length) (hk₂ : k₂ < Q'.length),
        let q₀ := Q'[0]'h0
        let q_d := Q'[d]'hd
        Disjoint (openSegment ℝ q₀ q_d) (polyEdgeSet2D Q') →
        (∀ p ∈ openSegment ℝ q₀ q_d, wRay Q' p = 1) →
        Disjoint (openSegment ℝ (Q'[k₁]'hk₁) (Q'[k₂]'hk₂)) (polyEdgeSet2D Q') →
        (∀ p ∈ openSegment ℝ (Q'[k₁]'hk₁) (Q'[k₂]'hk₂), wRay Q' p = 1) →
        ¬ Disjoint (openSegment ℝ q₀ q_d) (openSegment ℝ (Q'[k₁]'hk₁) (Q'[k₂]'hk₂)) := by
    intro Q' d k₁ k₂ hd2 hdm2 hk1_lo hk1_hi hk2_lo hk2_hi hSimpQ' hWRayQ'
      h0 hd hk₁ hk₂ q₀ q_d hDisj0d hIn0d hDisj12 hIn12 hDisjChords
    let Q₁ := chordPolyLeft Q' d
    let Q₂ := chordPolyRight Q' d
    have hSubAll := hSubpolys Q' d hd2 hdm2 hSimpQ' h0 hd hDisj0d
    change IsSimplePoly2D Q₁ ∧
        IsSimplePoly2D Q₂ ∧
        (∀ (h20 : 0 < Q₂.length) (h21 : 1 < Q₂.length), Q₂[0]'h20 = q₀ ∧ Q₂[1]'h21 = q_d) ∧
        polyEdgeSet2D Q₁ ⊆ polyEdgeSet2D Q' ∪ segment ℝ q₀ q_d ∧
        polyEdgeSet2D Q₂ ⊆ polyEdgeSet2D Q' ∪ segment ℝ q₀ q_d ∧
        (∀ x : ℝ × ℝ, wRay Q₁ x + wRay Q₂ x = wRay Q' x) ∧
        (∀ (k : ℕ) (hk : k < Q'.length), 1 ≤ k → k < d →
          Q'[k]'hk ∉ polyEdgeSet2D Q₂ ∧
          Disjoint (openSegment ℝ (Q'[k]'hk) (Q'[(k + 1) % Q'.length]'(Nat.mod_lt _ h0)))
            (polyEdgeSet2D Q₂)) ∧
        (∀ (k : ℕ) (hk : k < Q'.length), d < k →
          Q'[k]'hk ∉ polyEdgeSet2D Q₁ ∧
          Disjoint (openSegment ℝ (Q'[k]'hk) (Q'[(k + 1) % Q'.length]'(Nat.mod_lt _ h0)))
            (polyEdgeSet2D Q₁)) at hSubAll
    obtain ⟨hSimpQ1, hSimpQ2, hQ2_head, hSubQ1, hSubQ2, hWRayAdd, hOuter1, hOuter2⟩ := hSubAll
    obtain ⟨ε₁, tris₁, hPT₁⟩ := hTriEx Q₁ hSimpQ1
    obtain ⟨ε₂, tris₂, hPT₂⟩ := hTriEx Q₂ hSimpQ2

    
    have hSigns : ε₁ = 1 ∧ ε₂ = 1 := by
      let q_mid := (1 / 2 : ℝ) • q₀ + (1 / 2 : ℝ) • q_d
      have hq_mid_open : q_mid ∈ openSegment ℝ q₀ q_d := hMidInOpen q₀ q_d
      have hq_mid_notQ' : q_mid ∉ polyEdgeSet2D Q' :=
        Set.disjoint_left.mp hDisj0d hq_mid_open
      obtain ⟨r₀, hr₀, hBall0⟩ := hOffEdgeBall Q' hSimpQ'.1 q_mid hq_mid_notQ'
      have h3_Q2 : 3 ≤ Q₂.length := hSimpQ2.1
      have h20 : 0 < Q₂.length := by omega
      have h21 : 1 < Q₂.length := by omega
      have hMod1 : (0 + 1) % Q₂.length = 1 := Nat.mod_eq_of_lt h21
      obtain ⟨hQ2_0, hQ2_1⟩ := hQ2_head h20 h21
      have hQ2_next0 : Q₂[(0 + 1) % Q₂.length]'(Nat.mod_lt _ h20) = q_d :=
        (hGetCongr Q₂ _ h21 hMod1).trans hQ2_1
      have hSegInQ2 : segment ℝ q₀ q_d ⊆ polyEdgeSet2D Q₂ := by
        intro x hx
        refine Set.mem_iUnion.mpr ⟨⟨0, h20⟩, ?_⟩
        dsimp only
        rwa [hQ2_0, hQ2_next0]
      obtain ⟨δ₀, hδ₀, hJump⟩ := hWind.2.2.2.1 Q₂ hSimpQ2 ⟨0, h20⟩
      dsimp only at hJump
      rw [hQ2_0, hQ2_next0] at hJump
      let nL := (-(q_d.2 - q₀.2), q_d.1 - q₀.1)
      obtain ⟨δ, hδ_pos, hδ_lt, hzPosBall, hzNegBall⟩ :=
        hPerturbInBall q_mid nL r₀ δ₀ hr₀ hδ₀
      let zPos := q_mid + δ • nL
      let zNeg := q_mid - δ • nL
      obtain ⟨hzPos_notQ2, hzNeg_notQ2, hDiff1_raw⟩ := hJump δ hδ_pos hδ_lt
      have hDiff1 : wRay Q₂ zPos - wRay Q₂ zNeg = 1 := hDiff1_raw
      obtain ⟨hzPos_notQ', hzPos_wQ'⟩ := hBall0 zPos hzPosBall
      obtain ⟨hzNeg_notQ', hzNeg_wQ'⟩ := hBall0 zNeg hzNegBall
      have hwQ'_mid : wRay Q' q_mid = 1 := hIn0d q_mid hq_mid_open
      have hzPos_notQ1 : zPos ∉ polyEdgeSet2D Q₁ := by
        intro hmem
        rcases hSubQ1 hmem with h1 | h2
        · exact hzPos_notQ' h1
        · exact hzPos_notQ2 (hSegInQ2 h2)
      have hzNeg_notQ1 : zNeg ∉ polyEdgeSet2D Q₁ := by
        intro hmem
        rcases hSubQ1 hmem with h1 | h2
        · exact hzNeg_notQ' h1
        · exact hzNeg_notQ2 (hSegInQ2 h2)
      have haPos := (hPT₁.2.2.2.2.1 zPos hzPos_notQ1).2
      have haNeg := (hPT₁.2.2.2.2.1 zNeg hzNeg_notQ1).2
      have hbPos := (hPT₂.2.2.2.2.1 zPos hzPos_notQ2).2
      have hbNeg := (hPT₂.2.2.2.2.1 zNeg hzNeg_notQ2).2
      have hSumPos : wRay Q₁ zPos + wRay Q₂ zPos = 1 :=
        (hWRayAdd zPos).trans (hzPos_wQ'.trans hwQ'_mid)
      have hSumNeg : wRay Q₁ zNeg + wRay Q₂ zNeg = 1 :=
        (hWRayAdd zNeg).trans (hzNeg_wQ'.trans hwQ'_mid)
      have hε1 := hPT₁.1
      have hε2 := hPT₂.1
      omega

    have hBoundsQ1 : ∀ x : ℝ × ℝ, 0 ≤ wRay Q₁ x ∧ wRay Q₁ x ≤ wRay Q' x := by
      intro x
      have h1 := hPT₁.2.2.2.2.2 hSigns.1 x
      have h2 := hPT₂.2.2.2.2.2 hSigns.2 x
      have h3 := hWRayAdd x
      omega
    have hBoundsQ2 : ∀ x : ℝ × ℝ, 0 ≤ wRay Q₂ x ∧ wRay Q₂ x ≤ wRay Q' x := by
      intro x
      have h1 := hPT₁.2.2.2.2.2 hSigns.1 x
      have h2 := hPT₂.2.2.2.2.2 hSigns.2 x
      have h3 := hWRayAdd x
      omega

    
    have hOuterZero : ∀ (Q_opp : List (ℝ × ℝ)) (k : Fin Q'.length) (p : ℝ × ℝ),
        3 ≤ Q_opp.length →
        (∀ x : ℝ × ℝ, 0 ≤ wRay Q_opp x ∧ wRay Q_opp x ≤ wRay Q' x) →
        Q'[k.val]'k.isLt ∉ polyEdgeSet2D Q_opp →
        Disjoint (openSegment ℝ (Q'[k.val]'k.isLt)
          (Q'[(k.val + 1) % Q'.length]'(Nat.mod_lt _ h0))) (polyEdgeSet2D Q_opp) →
        Disjoint (segment ℝ p (Q'[k.val]'k.isLt)) (polyEdgeSet2D Q_opp) →
        wRay Q_opp p = 0 := by
      intro Q_opp k p h3_opp hBounds ha_not hOpenDisj hpaDisj
      let a := Q'[k.val]'k.isLt
      let b := Q'[(k.val + 1) % Q'.length]'(Nat.mod_lt _ h0)
      let mid_k := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
      have hw_pa : wRay Q_opp p = wRay Q_opp a :=
        hWind.2.2.1 Q_opp h3_opp (segment ℝ p a) (convex_segment p a).isPreconnected hpaDisj
          p (left_mem_segment ℝ p a) a (right_mem_segment ℝ p a)
      have hHalfDisj : Disjoint (segment ℝ a mid_k) (polyEdgeSet2D Q_opp) := by
        rw [Set.disjoint_left]
        intro y hy hyOpp
        rcases Set.mem_insert_iff.mp (hHalfSegSub a b hy) with rfl | hyOpen
        · exact ha_not hyOpp
        · exact Set.disjoint_left.mp hOpenDisj hyOpen hyOpp
      have hw_amid : wRay Q_opp a = wRay Q_opp mid_k :=
        hWind.2.2.1 Q_opp h3_opp (segment ℝ a mid_k) (convex_segment a mid_k).isPreconnected
          hHalfDisj a (left_mem_segment ℝ a mid_k) mid_k (right_mem_segment ℝ a mid_k)
      have hmid_not : mid_k ∉ polyEdgeSet2D Q_opp :=
        Set.disjoint_left.mp hOpenDisj (hMidInOpen a b)
      obtain ⟨r_opp, hr_opp, hBall_opp⟩ := hOffEdgeBall Q_opp h3_opp mid_k hmid_not
      obtain ⟨δ_k, hδ_k, hJump_k⟩ := hWind.2.2.2.1 Q' hSimpQ' k
      let nLk := (-(b.2 - a.2), b.1 - a.1)
      obtain ⟨η, hη_pos, hη_lt, _, hzNegBall⟩ :=
        hPerturbInBall mid_k nLk r_opp δ_k hr_opp hδ_k
      let zPos := mid_k + η • nLk
      let zNeg := mid_k - η • nLk
      have hDiff_k : wRay Q' zPos - wRay Q' zNeg = 1 := (hJump_k η hη_pos hη_lt).2.2
      have hwQ'_pos := hWRayQ' zPos
      have hwQ'_neg := hWRayQ' zNeg
      have hwQ'_neg0 : wRay Q' zNeg = 0 := by omega
      have hw_opp_eq : wRay Q_opp zNeg = wRay Q_opp mid_k := (hBall_opp zNeg hzNegBall).2
      have hBnd := hBounds zNeg
      omega

    
    let p₁ := Q'[k₁]'hk₁
    let p₂ := Q'[k₂]'hk₂
    let S₁₂ := openSegment ℝ p₁ p₂
    let p := (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂
    have hp_mem : p ∈ S₁₂ := hMidInOpen p₁ p₂
    have hwQ'_p : wRay Q' p = 1 := hIn12 p hp_mem
    have hq0_in_Q' : q₀ ∈ polyEdgeSet2D Q' :=
      Set.mem_iUnion.mpr ⟨⟨0, h0⟩, left_mem_segment ℝ _ _⟩
    have hqd_in_Q' : q_d ∈ polyEdgeSet2D Q' :=
      Set.mem_iUnion.mpr ⟨⟨d, hd⟩, left_mem_segment ℝ _ _⟩
    have hDisjS12_union : Disjoint S₁₂ (polyEdgeSet2D Q' ∪ segment ℝ q₀ q_d) := by
      rw [Set.disjoint_left]
      rintro x hxS (hxQ' | hxSeg)
      · exact Set.disjoint_left.mp hDisj12 hxS hxQ'
      · rw [← insert_endpoints_openSegment ℝ q₀ q_d, Set.mem_insert_iff, Set.mem_insert_iff] at hxSeg
        rcases hxSeg with rfl | rfl | hx0d
        · exact Set.disjoint_left.mp hDisj12 hxS hq0_in_Q'
        · exact Set.disjoint_left.mp hDisj12 hxS hqd_in_Q'
        · exact Set.disjoint_left.mp hDisjChords hx0d hxS
    have hDisjS12_Q1 : Disjoint S₁₂ (polyEdgeSet2D Q₁) :=
      Disjoint.mono_right hSubQ1 hDisjS12_union
    have hDisjS12_Q2 : Disjoint S₁₂ (polyEdgeSet2D Q₂) :=
      Disjoint.mono_right hSubQ2 hDisjS12_union

    obtain ⟨hp1_notQ2, hk1_openDisj⟩ := hOuter1 k₁ hk₁ hk1_lo hk1_hi
    have hDisj_pp1 : Disjoint (segment ℝ p p₁) (polyEdgeSet2D Q₂) := by
      rw [segment_symm, Set.disjoint_left]
      intro y hy hyQ2
      rcases Set.mem_insert_iff.mp (hHalfSegSub p₁ p₂ hy) with rfl | hyS
      · exact hp1_notQ2 hyQ2
      · exact Set.disjoint_left.mp hDisjS12_Q2 hyS hyQ2
    have hwQ2_p : wRay Q₂ p = 0 :=
      hOuterZero Q₂ ⟨k₁, hk₁⟩ p hSimpQ2.1 hBoundsQ2 hp1_notQ2 hk1_openDisj hDisj_pp1

    obtain ⟨hp2_notQ1, hk2_openDisj⟩ := hOuter2 k₂ hk₂ hk2_lo
    have hp_symm : p = (1 / 2 : ℝ) • p₂ + (1 / 2 : ℝ) • p₁ := add_comm _ _
    have hDisj_pp2 : Disjoint (segment ℝ p p₂) (polyEdgeSet2D Q₁) := by
      rw [segment_symm, hp_symm, Set.disjoint_left]
      intro y hy hyQ1
      rcases Set.mem_insert_iff.mp (hHalfSegSub p₂ p₁ hy) with rfl | hyS
      · exact hp2_notQ1 hyQ1
      · rw [openSegment_symm] at hyS
        exact Set.disjoint_left.mp hDisjS12_Q1 hyS hyQ1
    have hwQ1_p : wRay Q₁ p = 0 :=
      hOuterZero Q₁ ⟨k₂, hk₂⟩ p hSimpQ1.1 hBoundsQ1 hp2_notQ1 hk2_openDisj hDisj_pp2

    have hAdd_p := hWRayAdd p
    omega

  
  have hComb : ∀ (m : ℕ), 3 ≤ m → ∀ (S : Finset (Fin m × Fin m)),
      (∀ e ∈ S, e.1.val + 1 < e.2.val ∧ ¬ (e.1.val = 0 ∧ e.2.val + 1 = m)) →
      (∀ e₁ ∈ S, ∀ e₂ ∈ S, ¬ (e₁.1.val < e₂.1.val ∧ e₂.1.val < e₁.2.val ∧ e₁.2.val < e₂.2.val)) →
      S.card + 3 ≤ m := by
    intro m
    refine Nat.strong_induction_on m fun m ih hm3 S hNonAdjS hNonInterS => ?_
    rcases S.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
    · simp only [Finset.card_empty, zero_add]
      exact hm3
    · let a := e₀.1
      let b := e₀.2
      have ha_eq : a = e₀.1 := rfl
      have hb_eq : b = e₀.2 := rfl
      obtain ⟨hab_lt, hab_nwrap⟩ := hNonAdjS e₀ he₀
      rw [← ha_eq, ← hb_eq] at hab_lt hab_nwrap
      have hb_lt : b.val < m := b.isLt
      let d := b.val - a.val
      have hd_eq : d = b.val - a.val := rfl
      have hd2 : 2 ≤ d := by omega
      have hdm2 : d + 2 ≤ m := by omega
      let S' := S.erase e₀
      have hCardS' : S'.card + 1 = S.card := Finset.card_erase_add_one he₀
      let P_in : Fin m × Fin m → Prop := fun e => a.val ≤ e.1.val ∧ e.2.val ≤ b.val
      let S_in := S'.filter P_in
      let S_out := S'.filter (fun e => ¬ P_in e)
      have hCardSplit : S_in.card + S_out.card = S'.card :=
        Finset.card_filter_add_card_filter_not P_in

      
      let idxIn : Fin m → Fin (d + 1) := fun x =>
        if hx : x.val ≤ b.val then ⟨x.val - a.val, by omega⟩ else ⟨0, by omega⟩
      let f_in : Fin m × Fin m → Fin (d + 1) × Fin (d + 1) := fun e => (idxIn e.1, idxIn e.2)
      have hSinProps : ∀ e ∈ S_in,
          e ∈ S ∧ e ≠ e₀ ∧ a.val ≤ e.1.val ∧ e.1.val + 1 < e.2.val ∧ e.2.val ≤ b.val ∧
          (f_in e).1.val = e.1.val - a.val ∧ (f_in e).2.val = e.2.val - a.val := by
        intro e he
        obtain ⟨heS', hae, heb⟩ := Finset.mem_filter.mp he
        obtain ⟨he_ne, heS⟩ := Finset.mem_erase.mp heS'
        have he12 := (hNonAdjS e heS).1
        have he1_le : e.1.val ≤ b.val := by omega
        exact ⟨heS, he_ne, hae, he12, heb,
          by simp only [f_in, idxIn, he1_le, ↓reduceDIte],
          by simp only [f_in, idxIn, heb, ↓reduceDIte]⟩
      have hInjIn : Set.InjOn f_in ↑S_in := by
        intro e₁ he₁ e₂ he₂ hEq
        obtain ⟨_, _, ha1, h12_1, _, hf1_1, hf1_2⟩ := hSinProps e₁ he₁
        obtain ⟨_, _, ha2, h12_2, _, hf2_1, hf2_2⟩ := hSinProps e₂ he₂
        have hEq1 : (f_in e₁).1.val = (f_in e₂).1.val := congrArg (Fin.val ∘ Prod.fst) hEq
        have hEq2 : (f_in e₁).2.val = (f_in e₂).2.val := congrArg (Fin.val ∘ Prod.snd) hEq
        rw [hf1_1, hf2_1] at hEq1
        rw [hf1_2, hf2_2] at hEq2
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      let T_in := S_in.image f_in
      have hCardIn : T_in.card = S_in.card := Finset.card_image_of_injOn hInjIn
      have hBoundIn : T_in.card + 3 ≤ d + 1 := by
        refine ih (d + 1) (by omega) (by omega) T_in ?_ ?_
        · intro e' he'
          rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
          obtain ⟨_, he_ne, hae, he12, heb, hf1, hf2⟩ := hSinProps e he
          rw [hf1, hf2]
          refine ⟨by omega, ?_⟩
          rintro ⟨h0_eq, hd_eq'⟩
          have he1_eq : e.1 = a := Fin.ext (by omega)
          have he2_eq : e.2 = b := Fin.ext (by omega)
          exact he_ne (Prod.ext (he1_eq.trans ha_eq) (he2_eq.trans hb_eq))
        · intro e₁' he₁' e₂' he₂' hInter'
          rcases Finset.mem_image.mp he₁' with ⟨e₁, he₁, rfl⟩
          rcases Finset.mem_image.mp he₂' with ⟨e₂, he₂, rfl⟩
          obtain ⟨he₁S, _, ha1, h12_1, _, hf1_1, hf1_2⟩ := hSinProps e₁ he₁
          obtain ⟨he₂S, _, ha2, h12_2, _, hf2_1, hf2_2⟩ := hSinProps e₂ he₂
          rw [hf1_1, hf1_2, hf2_1, hf2_2] at hInter'
          exact hNonInterS e₁ he₁S e₂ he₂S (by omega)

      
      let idxOut : Fin m → Fin (m - d + 1) := fun x =>
        if hx : x.val ≤ a.val then ⟨x.val, by omega⟩ else ⟨x.val - (d - 1), by omega⟩
      have hIdxOutVal : ∀ x : Fin m,
          (idxOut x).val = if x.val ≤ a.val then x.val else x.val - (d - 1) := by
        intro x
        dsimp only [idxOut]
        split_ifs <;> rfl
      let f_out : Fin m × Fin m → Fin (m - d + 1) × Fin (m - d + 1) :=
        fun e => (idxOut e.1, idxOut e.2)
      have hSoutDom : ∀ e ∈ S_out,
          e ∈ S ∧ e ≠ e₀ ∧
          (e.1.val ≤ a.val ∨ b.val ≤ e.1.val) ∧ (e.2.val ≤ a.val ∨ b.val ≤ e.2.val) := by
        intro e he
        obtain ⟨heS', hNotIn⟩ := Finset.mem_filter.mp he
        obtain ⟨he_ne, heS⟩ := Finset.mem_erase.mp heS'
        have he12 := (hNonAdjS e heS).1
        have hNI1 := hNonInterS e₀ he₀ e heS
        have hNI2 := hNonInterS e heS e₀ he₀
        rw [← ha_eq, ← hb_eq] at hNI1 hNI2
        dsimp only [P_in] at hNotIn
        exact ⟨heS, he_ne, by omega, by omega⟩
      have hIdxOutLt : ∀ x y : Fin m,
          (x.val ≤ a.val ∨ b.val ≤ x.val) → (y.val ≤ a.val ∨ b.val ≤ y.val) →
          ((idxOut x).val < (idxOut y).val ↔ x.val < y.val) := by
        intro x y hx hy
        rw [hIdxOutVal x, hIdxOutVal y]
        split_ifs <;> omega
      have hIdxOutInj : ∀ x y : Fin m,
          (x.val ≤ a.val ∨ b.val ≤ x.val) → (y.val ≤ a.val ∨ b.val ≤ y.val) →
          idxOut x = idxOut y → x = y := by
        intro x y hx hy hEq
        have hval : (idxOut x).val = (idxOut y).val := congrArg Fin.val hEq
        rw [hIdxOutVal x, hIdxOutVal y] at hval
        apply Fin.ext
        split_ifs at hval <;> omega
      have hInjOut : Set.InjOn f_out ↑S_out := by
        intro e₁ he₁ e₂ he₂ hEq
        obtain ⟨_, _, h1_1, h1_2⟩ := hSoutDom e₁ he₁
        obtain ⟨_, _, h2_1, h2_2⟩ := hSoutDom e₂ he₂
        exact Prod.ext
          (hIdxOutInj e₁.1 e₂.1 h1_1 h2_1 (congrArg Prod.fst hEq))
          (hIdxOutInj e₁.2 e₂.2 h1_2 h2_2 (congrArg Prod.snd hEq))
      let T_out := S_out.image f_out
      have hCardOut : T_out.card = S_out.card := Finset.card_image_of_injOn hInjOut
      have hBoundOut : T_out.card + 3 ≤ m - d + 1 := by
        refine ih (m - d + 1) (by omega) (by omega) T_out ?_ ?_
        · intro e' he'
          rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
          obtain ⟨heS, he_ne, hd1, hd2⟩ := hSoutDom e he
          obtain ⟨he12, he_nwrap⟩ := hNonAdjS e heS
          have hNotAB : ¬ (e.1.val = a.val ∧ e.2.val = b.val) := by
            rintro ⟨h1, h2⟩
            exact he_ne (Prod.ext (Fin.ext (h1.trans (congrArg Fin.val ha_eq)))
              (Fin.ext (h2.trans (congrArg Fin.val hb_eq))))
          have he2_lt : e.2.val < m := e.2.isLt
          dsimp only [f_out]
          rw [hIdxOutVal e.1, hIdxOutVal e.2]
          split_ifs <;> omega
        · intro e₁' he₁' e₂' he₂' hInter'
          rcases Finset.mem_image.mp he₁' with ⟨e₁, he₁, rfl⟩
          rcases Finset.mem_image.mp he₂' with ⟨e₂, he₂, rfl⟩
          obtain ⟨he₁S, _, h1_1, h1_2⟩ := hSoutDom e₁ he₁
          obtain ⟨he₂S, _, h2_1, h2_2⟩ := hSoutDom e₂ he₂
          dsimp only [f_out] at hInter'
          rw [hIdxOutLt e₁.1 e₂.1 h1_1 h2_1,
              hIdxOutLt e₂.1 e₁.2 h2_1 h1_2,
              hIdxOutLt e₁.2 e₂.2 h1_2 h2_2] at hInter'
          exact hNonInterS e₁ he₁S e₂ he₂S hInter'

      omega

  
  let m := P.length
  let S : Finset (Fin m × Fin m) := chords.toFinset
  have hCardS : S.card = chords.length := List.toFinset_card_of_nodup hNodup
  have hPairAll : ∀ {L : List (Fin m × Fin m)} {R : (Fin m × Fin m) → (Fin m × Fin m) → Prop},
      (∀ a b, R a b → R b a) → List.Pairwise R L → ∀ a ∈ L, ∀ b ∈ L, a ≠ b → R a b := by
    intro L R hSym hP
    induction hP with
    | nil => intro a ha; cases ha
    | @cons x xs hx _ ih =>
      intro a ha b hb hab
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd rfl hab
      · exact hx b hb'
      · exact hSym _ _ (hx a ha')
      · exact ih a ha' b hb' hab
  have hBoundS : S.card + 3 ≤ m := by
    refine hComb m hSimpP.1 S ?_ ?_
    · intro e he
      exact hNonAdj e (List.mem_toFinset.mp he)
    · rintro e₁ he₁S e₂ he₂S ⟨h12, h23, h34⟩
      have he₁ : e₁ ∈ chords := List.mem_toFinset.mp he₁S
      have he₂ : e₂ ∈ chords := List.mem_toFinset.mp he₂S
      have hne12 : e₁ ≠ e₂ := fun h => by rw [h] at h12; exact Nat.lt_irrefl _ h12
      have hDisj12 := hPairAll (fun _ _ h => h.symm) hPairDisj e₁ he₁ e₂ he₂ hne12
      let u := e₁.1.val
      have hu : u < m := e₁.1.isLt
      let d := e₁.2.val - u
      let k₁ := e₂.1.val - u
      let k₂ := e₂.2.val - u
      have he₁_adj := (hNonAdj e₁ he₁).1
      have he₂2_lt : e₂.2.val < m := e₂.2.isLt
      have hd2 : 2 ≤ d := by dsimp only [d, u]; omega
      have hdm2 : d + 2 ≤ m := by dsimp only [d, u]; omega
      have hk1_lo : 1 ≤ k₁ := by dsimp only [k₁, u]; omega
      have hk1_hi : k₁ < d := by dsimp only [k₁, d, u]; omega
      have hk2_lo : d < k₂ := by dsimp only [k₂, d, u]; omega
      have hk2_m : k₂ < m := by dsimp only [k₂, u]; omega
      let Q' := rotList2D P u
      obtain ⟨hLenQ', hGetQ', hRotProps⟩ := hRot P u hu
      obtain ⟨hSimpQ', hEdgeQ', hWRayQ'_eq⟩ := hRotProps hSimpP
      have h0_Q' : 0 < Q'.length := by rw [hLenQ']; omega
      have hd_Q' : d < Q'.length := by rw [hLenQ']; omega
      have hk₁_Q' : k₁ < Q'.length := by rw [hLenQ']; omega
      have hk₂_Q' : k₂ < Q'.length := by rw [hLenQ']; omega
      have hEq0 : Q'[0]'h0_Q' = P[e₁.1.val]'e₁.1.isLt :=
        (hGetQ' 0 h0_Q').trans (hGetCongr P _ e₁.1.isLt
          ((Nat.add_zero u).symm ▸ Nat.mod_eq_of_lt hu))
      have hEqd : Q'[d]'hd_Q' = P[e₁.2.val]'e₁.2.isLt :=
        (hGetQ' d hd_Q').trans (hGetCongr P _ e₁.2.isLt
          (by rw [show u + d = e₁.2.val by dsimp only [d, u]; omega]; exact Nat.mod_eq_of_lt e₁.2.isLt))
      have hEqk1 : Q'[k₁]'hk₁_Q' = P[e₂.1.val]'e₂.1.isLt :=
        (hGetQ' k₁ hk₁_Q').trans (hGetCongr P _ e₂.1.isLt
          (by rw [show u + k₁ = e₂.1.val by dsimp only [k₁, u]; omega]; exact Nat.mod_eq_of_lt e₂.1.isLt))
      have hEqk2 : Q'[k₂]'hk₂_Q' = P[e₂.2.val]'e₂.2.isLt :=
        (hGetQ' k₂ hk₂_Q').trans (hGetCongr P _ e₂.2.isLt
          (by rw [show u + k₂ = e₂.2.val by dsimp only [k₂, u]; omega]; exact Nat.mod_eq_of_lt e₂.2.isLt))
      obtain ⟨hDisjP1, hInP1⟩ := hChordIn e₁ he₁
      obtain ⟨hDisjP2, hInP2⟩ := hChordIn e₂ he₂
      refine hExclude Q' d k₁ k₂ hd2 (hLenQ'.symm ▸ hdm2) hk1_lo hk1_hi hk2_lo hk₂_Q'
        hSimpQ' (fun x => hWRayQ'_eq x ▸ hWRayP x) h0_Q' hd_Q' hk₁_Q' hk₂_Q'
        ?_ ?_ ?_ ?_ ?_
      · rwa [hEq0, hEqd, hEdgeQ']
      · intro p hp
        rw [hEq0, hEqd] at hp
        rw [hWRayQ'_eq p]
        exact hInP1 p hp
      · rwa [hEqk1, hEqk2, hEdgeQ']
      · intro p hp
        rw [hEqk1, hEqk2] at hp
        rw [hWRayQ'_eq p]
        exact hInP2 p hp
      · rwa [hEq0, hEqd, hEqk1, hEqk2]
  rwa [← hCardS]

