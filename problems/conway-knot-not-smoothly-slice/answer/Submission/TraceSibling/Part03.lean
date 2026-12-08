import ChallengeDeps
import Mathlib
import Submission.TraceSibling.Part01
import Submission.TraceSibling.Part02

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem polygonal_vertical_bridge_flattening (P₀ : PLKnot) (τ_P : ℤ → ℝ)
    (hSimp₀ : P₀.IsSimple)
    (hN100 : 100 ≤ P₀.vertices.length)
    (hProj₀ : ProjectsPolygonalWith P₀.vertices mirrorConwayDiagram τ_P)
    (hGap : ∀ k : ℤ, Int.floor (τ_P k) + 8 ≤ Int.floor (τ_P (k + 1))) :
    ∃ P_flat : PLKnot,
      P_flat.vertices.length = P₀.vertices.length ∧
      PLDeltaEquiv P₀ P_flat ∧
      (∀ t : ℝ, projXY (plCurve P_flat.vertices t) = projXY (plCurve P₀.vertices t)) ∧
      ProjectsPolygonalWith P_flat.vertices mirrorConwayDiagram τ_P ∧
      (∀ i : Fin P_flat.vertices.length,
        projZ (P_flat.vertices[i.val]'i.isLt) =
          if ∃ r : Fin 11,
            let c := mirrorConwayDiagram[r.val]'r.isLt
            let m_r := ((Int.floor (τ_P (crossingOverIn c : ℤ))) % (P_flat.vertices.length : ℤ)).toNat
            i.val = m_r ∨ i.val = (m_r + 1) % P_flat.vertices.length
          then 1 else 0) :=
by
  have hGetEq : ∀ {L : List R3} {a b : ℕ} (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    intro L a b ha hb hab
    subst hab
    rfl
  have hMod2n : ∀ {n : ℕ}, 0 < n → ∀ x : ℕ, x < 2 * n →
      x % n = if x < n then x else x - n := by
    intro n _ x hx
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have hsub : x - n < n := by omega
      conv_lhs => rw [show x = (x - n) + n by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
  
  have hModToNatLt : ∀ {n : ℕ} (hn : 0 < n) (z : ℤ),
      (z % (n : ℤ)).toNat < n := by
    intro n hn z
    have hnonneg : 0 ≤ z % (n : ℤ) := Int.emod_nonneg z (by omega)
    have hlt : z % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos z (by omega)
    have hcast : ((z % (n : ℤ)).toNat : ℤ) = z % (n : ℤ) := Int.toNat_of_nonneg hnonneg
    omega
  have hCurveMod : ∀ (V : List R3) (hpos : 0 < V.length) (t : ℝ),
      let m := ((Int.floor t) % (V.length : ℤ)).toNat
      let α := t - (Int.floor t : ℝ)
      plCurve V t =
        (1 - α) • V[m]'(hModToNatLt hpos (Int.floor t)) +
          α • V[(m + 1) % V.length]'(Nat.mod_lt _ hpos) := by
    intro V hpos t
    set n := V.length
    have hn_ne : n ≠ 0 := by omega
    have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hpos
    have hn_ipos : (0 : ℤ) < (n : ℤ) := by omega
    let d : ℤ := (Int.floor t) / (n : ℤ)
    let r : ℤ := (Int.floor t) % (n : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg (Int.floor t) (by omega)
    have hrn : r < (n : ℤ) := Int.emod_lt_of_pos (Int.floor t) hn_ipos
    have hr1 : r + 1 ≤ (n : ℤ) := by omega
    have hdiv_mod : (n : ℤ) * d + r = Int.floor t := Int.mul_ediv_add_emod (Int.floor t) (n : ℤ)
    have hdiv_mod_r : (n : ℝ) * (d : ℝ) + (r : ℝ) = (Int.floor t : ℝ) := by
      exact_mod_cast hdiv_mod
    have hr0_r : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
    have hr1_r : (r : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hr1
    have hft_le : (Int.floor t : ℝ) ≤ t := Int.floor_le t
    have hft_lt : t < (Int.floor t : ℝ) + 1 := Int.lt_floor_add_one t
    have hfloor_div : Int.floor (t / (n : ℝ)) = d := by
      rw [Int.floor_eq_iff]
      constructor
      · rw [le_div_iff₀ hn_rpos, mul_comm]
        linarith
      · rw [div_lt_iff₀ hn_rpos]
        linarith
    let s : ℝ := t - (n : ℝ) * (Int.floor (t / (n : ℝ)) : ℝ)
    have hs_eq : s = (t - (Int.floor t : ℝ)) + (r : ℝ) := by
      dsimp only [s]
      rw [hfloor_div]
      linarith
    have hfloor_s : Int.floor s = r := by
      rw [Int.floor_eq_iff]
      constructor <;> linarith
    let m : ℕ := r.toNat
    have hm_int : (m : ℤ) = r := Int.toNat_of_nonneg hr0
    have hm_lt : m < n := by omega
    have hm_r : (m : ℝ) = (r : ℝ) := by exact_mod_cast hm_int
    have hk_eq : (Int.floor s).toNat = m := by rw [hfloor_s]
    have hα_eq : s - ((Int.floor s).toNat : ℝ) = t - (Int.floor t : ℝ) := by
      rw [hk_eq, hm_r, hs_eq]
      ring
    have hm_mod : m % n = m := Nat.mod_eq_of_lt hm_lt
    dsimp only [plCurve]
    split_ifs with h0
    · exact absurd h0 hn_ne
    · have hv0 : V[(Int.floor s).toNat % n]'(Nat.mod_lt _ hpos) = V[m]'(hModToNatLt hpos (Int.floor t)) := by
        apply hGetEq
        rw [hk_eq, hm_mod]
      have hv1 : V[((Int.floor s).toNat + 1) % n]'(Nat.mod_lt _ hpos) =
          V[(m + 1) % n]'(Nat.mod_lt _ hpos) := by
        apply hGetEq
        rw [hk_eq]
      rw [hα_eq, hv0, hv1]
  have hCurveInt : ∀ (V : List R3) (hpos : 0 < V.length) (j : ℤ),
      plCurve V (j : ℝ) = V[(j % (V.length : ℤ)).toNat]'(hModToNatLt hpos j) := by
    intro V hpos j
    rw [hCurveMod V hpos (j : ℝ)]
    have hfj : Int.floor (j : ℝ) = j := Int.floor_intCast j
    have hv : V[((Int.floor (j : ℝ)) % (V.length : ℤ)).toNat]'(hModToNatLt hpos (Int.floor (j : ℝ))) =
        V[(j % (V.length : ℤ)).toNat]'(hModToNatLt hpos j) := by
      apply hGetEq
      rw [hfj]
    rw [hv, hfj, sub_self, sub_zero, one_smul, zero_smul, add_zero]
  have hCurveNat : ∀ (V : List R3) (i : ℕ) (hi : i < V.length),
      plCurve V (i : ℝ) = V[i]'hi := by
    intro V i hi
    have hpos : 0 < V.length := Nat.zero_lt_of_lt hi
    have hcast : ((i : ℤ) : ℝ) = (i : ℝ) := Int.cast_natCast i
    rw [← hcast, hCurveInt V hpos (i : ℤ)]
    apply hGetEq
    have hmod : (i : ℤ) % (V.length : ℤ) = (i : ℤ) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod, Int.toNat_natCast]
  have hCurvePer : ∀ (V : List R3) (hpos : 0 < V.length) (t : ℝ) (q : ℤ),
      plCurve V (t + (q : ℝ) * (V.length : ℝ)) = plCurve V t := by
    intro V hpos t q
    let t' := t + (q : ℝ) * (V.length : ℝ)
    have ht'_eq : t' = t + ((q * (V.length : ℤ) : ℤ) : ℝ) := by
      dsimp only [t']
      push_cast
      ring
    have hfl : Int.floor t' = Int.floor t + q * (V.length : ℤ) := by
      rw [ht'_eq, Int.floor_add_intCast]
    have hmod : (Int.floor t') % (V.length : ℤ) = (Int.floor t) % (V.length : ℤ) := by
      rw [hfl, Int.add_mul_emod_self_right]
    have hα : t' - (Int.floor t' : ℝ) = t - (Int.floor t : ℝ) := by
      rw [hfl, ht'_eq]
      push_cast
      ring
    rw [hCurveMod V hpos t', hCurveMod V hpos t]
    have hv0 : V[((Int.floor t') % (V.length : ℤ)).toNat]'(hModToNatLt hpos (Int.floor t')) =
        V[((Int.floor t) % (V.length : ℤ)).toNat]'(hModToNatLt hpos (Int.floor t)) := by
      apply hGetEq
      rw [hmod]
    have hv1 : V[(((Int.floor t') % (V.length : ℤ)).toNat + 1) % V.length]'(Nat.mod_lt _ hpos) =
        V[(((Int.floor t) % (V.length : ℤ)).toNat + 1) % V.length]'(Nat.mod_lt _ hpos) := by
      apply hGetEq
      rw [hmod]
    rw [hα, hv0, hv1]
  have hEdgeParam : ∀ (V : List R3) (i : ℕ) (hi : i < V.length) (θ : ℝ),
      0 ≤ θ → θ ≤ 1 →
      let τe : ℝ := if θ < 1 then (i : ℝ) + θ else (((i + 1) % V.length : ℕ) : ℝ)
      τe ∈ Set.Ico (0 : ℝ) (V.length : ℝ) ∧
      Int.floor τe = (if θ < 1 then (i : ℤ) else (((i + 1) % V.length : ℕ) : ℤ)) ∧
      plCurve V τe =
        (1 - θ) • V[i]'hi + θ • V[(i + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) := by
    intro V i hi θ hθ0 hθ1
    have hpos : 0 < V.length := Nat.zero_lt_of_lt hi
    dsimp only
    split_ifs with hlt
    · have hi_r : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      have hi1_le : (i : ℝ) + 1 ≤ (V.length : ℝ) := by exact_mod_cast hi
      have hfl : Int.floor ((i : ℝ) + θ) = (i : ℤ) := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      refine ⟨⟨by linarith, by linarith⟩, hfl, ?_⟩
      rw [hCurveMod V hpos ((i : ℝ) + θ)]
      have hmod_i : ((Int.floor ((i : ℝ) + θ)) % (V.length : ℤ)).toNat = i := by
        rw [hfl, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
      have hv0 : V[((Int.floor ((i : ℝ) + θ)) % (V.length : ℤ)).toNat]'(hModToNatLt hpos _) = V[i]'hi :=
        hGetEq _ _ hmod_i
      have hv1 : V[(((Int.floor ((i : ℝ) + θ)) % (V.length : ℤ)).toNat + 1) % V.length]'(Nat.mod_lt _ hpos) =
          V[(i + 1) % V.length]'(Nat.mod_lt _ hpos) := by
        apply hGetEq
        rw [hmod_i]
      have hα : ((i : ℝ) + θ) - (Int.floor ((i : ℝ) + θ) : ℝ) = θ := by
        rw [hfl]
        push_cast
        ring
      rw [hα, hv0, hv1]
    · have hθ_eq : θ = 1 := by linarith
      have hmod_lt : (i + 1) % V.length < V.length := Nat.mod_lt _ hpos
      refine ⟨⟨Nat.cast_nonneg _, Nat.cast_lt.mpr hmod_lt⟩, Int.floor_natCast _, ?_⟩
      rw [hθ_eq, sub_self, zero_smul, one_smul, zero_add]
      exact hCurveNat V ((i + 1) % V.length) hmod_lt
  
  have hImgEqEdge : ∀ (V : List R3), 3 ≤ V.length → plPolyImage V = plEdgeUnion V := by
    intro V hLen
    have hpos : 0 < V.length := by omega
    apply Set.Subset.antisymm
    · rintro p ⟨t, -, rfl⟩
      rw [hCurveMod V hpos t]
      let m := ((Int.floor t) % (V.length : ℤ)).toNat
      have hm : m < V.length := hModToNatLt hpos (Int.floor t)
      let α := t - (Int.floor t : ℝ)
      have hα0 : 0 ≤ α := sub_nonneg.mpr (Int.floor_le t)
      have hα1 : α ≤ 1 := le_of_lt (by dsimp only [α]; linarith [Int.lt_floor_add_one t])
      refine Set.mem_iUnion.mpr ⟨⟨m, hm⟩, ?_⟩
      rw [segment_eq_image]
      exact ⟨α, ⟨hα0, hα1⟩, rfl⟩
    · intro p hp
      rcases Set.mem_iUnion.mp hp with ⟨i, hp_seg⟩
      rw [segment_eq_image] at hp_seg
      rcases hp_seg with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      obtain ⟨hMem, -, hEq⟩ := hEdgeParam V i.val i.isLt θ hθ0 hθ1
      exact ⟨_, hMem, hEq⟩
  have hAffSegInj : ∀ {X Y : R3} {u v : ℝ},
      X ≠ Y → (1 - u) • X + u • Y = (1 - v) • X + v • Y → u = v := by
    intro X Y u v hXY hEq
    have hsub : (u - v) • (Y - X) = 0 := by
      calc (u - v) • (Y - X)
          = ((1 - u) • X + u • Y) - ((1 - v) • X + v • Y) := by module
        _ = 0 := sub_eq_zero.mpr hEq
    rcases smul_eq_zero.mp hsub with huv | hYX
    · linarith
    · exfalso
      exact hXY (sub_eq_zero.mp hYX).symm
  have hSegIffSimp : ∀ (V : List R3), 3 ≤ V.length → (IsSimplePoly V ↔ SegmentSimple V) := by
    intro V hLen
    have hpos : 0 < V.length := by omega
    constructor
    · intro hSimp
      refine ⟨hLen, ?_, ?_, ?_⟩
      · intro i hEqV
        obtain ⟨h0_mem, hf0, hc0⟩ := hEdgeParam V i.val i.isLt 0 le_rfl zero_le_one
        obtain ⟨h1_mem, hf1, hc1⟩ := hEdgeParam V i.val i.isLt 1 zero_le_one le_rfl
        have hτ_eq : (if (0 : ℝ) < 1 then (i.val : ℝ) + 0 else (((i.val + 1) % V.length : ℕ) : ℝ)) =
            (if (1 : ℝ) < 1 then (i.val : ℝ) + 1 else (((i.val + 1) % V.length : ℕ) : ℝ)) := by
          apply hSimp.2 _ h0_mem _ h1_mem
          rw [hc0, hc1]
          simp [hEqV]
        have hfl_eq := congrArg Int.floor hτ_eq
        rw [hf0, hf1] at hfl_eq
        norm_num at hfl_eq
        have hfl_nat : i.val = (i.val + 1) % V.length := Int.ofNat.inj hfl_eq
        have hi_lt := i.isLt
        rw [hMod2n hpos (i.val + 1) (by omega)] at hfl_nat
        split_ifs at hfl_nat <;> omega
      · intro i p hp
        rcases hp with ⟨hp1, hp2⟩
        rw [segment_eq_image] at hp1 hp2
        rcases hp1 with ⟨α, ⟨hα0, hα1⟩, rfl⟩
        rcases hp2 with ⟨β, ⟨hβ0, hβ1⟩, hEqP⟩
        let i1 : ℕ := (i.val + 1) % V.length
        have hi1 : i1 < V.length := Nat.mod_lt _ hpos
        have hi1_succ : (i1 + 1) % V.length = (i.val + 2) % V.length := by
          dsimp only [i1]
          rw [Nat.mod_add_mod]
        obtain ⟨hMem1, hFl1, hC1⟩ := hEdgeParam V i.val i.isLt α hα0 hα1
        obtain ⟨hMem2, hFl2, hC2⟩ := hEdgeParam V i1 hi1 β hβ0 hβ1
        have hv2 : V[(i1 + 1) % V.length]'(Nat.mod_lt _ hpos) =
            V[(i.val + 2) % V.length]'(Nat.mod_lt _ hpos) := hGetEq _ _ hi1_succ
        rw [hv2] at hC2
        have hτ_eq := hSimp.2 _ hMem1 _ hMem2 (by rw [hC1, hC2]; exact hEqP.symm)
        have hfl_eq := congrArg Int.floor hτ_eq
        rw [hFl1, hFl2, hi1_succ] at hfl_eq
        have hi_lt := i.isLt
        have hne01 : i.val ≠ (i.val + 1) % V.length := by
          rw [hMod2n hpos (i.val + 1) (by omega)]; split_ifs <;> omega
        have hne02 : i.val ≠ (i.val + 2) % V.length := by
          rw [hMod2n hpos (i.val + 2) (by omega)]; split_ifs <;> omega
        have hα_not_lt : ¬ α < 1 := by
          intro hα_lt
          simp only [hα_lt, ↓reduceIte] at hfl_eq
          split_ifs at hfl_eq with hβ_lt
          · exact hne01 (Int.ofNat.inj hfl_eq)
          · exact hne02 (Int.ofNat.inj hfl_eq)
        have hα_eq1 : α = 1 := by linarith
        simp [Set.mem_singleton_iff, hα_eq1]
      · intro i j hij hi1j hj1i
        rw [Set.disjoint_left]
        intro p hp1 hp2
        rw [segment_eq_image] at hp1 hp2
        rcases hp1 with ⟨α, ⟨hα0, hα1⟩, rfl⟩
        rcases hp2 with ⟨β, ⟨hβ0, hβ1⟩, hEqP⟩
        obtain ⟨hMem1, hFl1, hC1⟩ := hEdgeParam V i.val i.isLt α hα0 hα1
        obtain ⟨hMem2, hFl2, hC2⟩ := hEdgeParam V j.val j.isLt β hβ0 hβ1
        have hτ_eq := hSimp.2 _ hMem1 _ hMem2 (by rw [hC1, hC2]; exact hEqP.symm)
        have hfl_eq := congrArg Int.floor hτ_eq
        rw [hFl1, hFl2] at hfl_eq
        have hi_lt := i.isLt
        have hj_lt := j.isLt
        split_ifs at hfl_eq with hα_lt hβ_lt hβ_lt2
        · exact hij (Int.ofNat.inj hfl_eq)
        · exact hj1i (Int.ofNat.inj hfl_eq).symm
        · exact hi1j (Int.ofNat.inj hfl_eq)
        · have hmod_eq : (i.val + 1) % V.length = (j.val + 1) % V.length := Int.ofNat.inj hfl_eq
          rw [hMod2n hpos (i.val + 1) (by omega), hMod2n hpos (j.val + 1) (by omega)] at hmod_eq
          apply hij
          split_ifs at hmod_eq <;> omega
    · intro hSeg
      refine ⟨hLen, ?_⟩
      intro s hs t ht hEq
      have hDecompIco : ∀ x ∈ Set.Ico (0 : ℝ) (V.length : ℝ),
          ∃ (k : Fin V.length) (α : ℝ),
            0 ≤ α ∧ α < 1 ∧ x = (k.val : ℝ) + α ∧
            plCurve V x =
              (1 - α) • V[k.val]'k.isLt +
                α • V[(k.val + 1) % V.length]'(Nat.mod_lt _ hpos) := by
        intro x hx
        rcases hx with ⟨hx0, hxn⟩
        have hfl0 : 0 ≤ Int.floor x := Int.floor_nonneg.mpr hx0
        have hfl_lt : Int.floor x < (V.length : ℤ) := by
          have : (Int.floor x : ℝ) < (V.length : ℝ) := lt_of_le_of_lt (Int.floor_le x) hxn
          exact_mod_cast this
        let k : ℕ := (Int.floor x).toNat
        have hk_int : (k : ℤ) = Int.floor x := Int.toNat_of_nonneg hfl0
        have hk_lt : k < V.length := by omega
        let α : ℝ := x - (Int.floor x : ℝ)
        have hα0 : 0 ≤ α := sub_nonneg.mpr (Int.floor_le x)
        have hα1 : α < 1 := by dsimp only [α]; linarith [Int.lt_floor_add_one x]
        have hx_eq : x = (k : ℝ) + α := by
          dsimp only [α]
          have : (k : ℝ) = (Int.floor x : ℝ) := by exact_mod_cast hk_int
          linarith
        refine ⟨⟨k, hk_lt⟩, α, hα0, hα1, hx_eq, ?_⟩
        rw [hCurveMod V hpos x]
        have hmod : ((Int.floor x) % (V.length : ℤ)).toNat = k := by
          rw [Int.emod_eq_of_lt hfl0 hfl_lt]
        have hv0 : V[((Int.floor x) % (V.length : ℤ)).toNat]'(hModToNatLt hpos _) = V[k]'hk_lt :=
          hGetEq _ _ hmod
        have hv1 : V[(((Int.floor x) % (V.length : ℤ)).toNat + 1) % V.length]'(Nat.mod_lt _ hpos) =
            V[(k + 1) % V.length]'(Nat.mod_lt _ hpos) := by
          apply hGetEq; rw [hmod]
        rw [hv0, hv1]
      obtain ⟨i, α, hα0, hα1, rfl, hCs⟩ := hDecompIco s hs
      obtain ⟨j, β, hβ0, hβ1, rfl, hCt⟩ := hDecompIco t ht
      let p : R3 := plCurve V ((i.val : ℝ) + α)
      have hp_i : p ∈ segment ℝ (V[i.val]'i.isLt)
          (V[(i.val + 1) % V.length]'(Nat.mod_lt _ hpos)) := by
        rw [segment_eq_image]
        exact ⟨α, ⟨hα0, le_of_lt hα1⟩, hCs.symm⟩
      have hp_j : p ∈ segment ℝ (V[j.val]'j.isLt)
          (V[(j.val + 1) % V.length]'(Nat.mod_lt _ hpos)) := by
        rw [segment_eq_image]
        exact ⟨β, ⟨hβ0, le_of_lt hβ1⟩, (hEq.trans hCt).symm⟩
      by_cases hij : i.val = j.val
      · have hij_fin : i = j := Fin.ext hij
        subst hij_fin
        rw [hCs, hCt] at hEq
        have hαβ := hAffSegInj (hSeg.2.1 i) hEq
        rw [hαβ]
      · by_cases hi1j : (i.val + 1) % V.length = j.val
        · exfalso
          have hj_seg : segment ℝ (V[j.val]'j.isLt)
              (V[(j.val + 1) % V.length]'(Nat.mod_lt _ hpos)) =
            segment ℝ (V[(i.val + 1) % V.length]'(Nat.mod_lt _ hpos))
              (V[(i.val + 2) % V.length]'(Nat.mod_lt _ hpos)) := by
            have h1 : V[j.val]'j.isLt = V[(i.val + 1) % V.length]'(Nat.mod_lt _ hpos) :=
              hGetEq _ _ hi1j.symm
            have h2 : V[(j.val + 1) % V.length]'(Nat.mod_lt _ hpos) =
                V[(i.val + 2) % V.length]'(Nat.mod_lt _ hpos) := by
              apply hGetEq
              rw [← hi1j, Nat.mod_add_mod]
            rw [h1, h2]
          rw [hj_seg] at hp_j
          have hp_eq : p = V[(i.val + 1) % V.length]'(Nat.mod_lt _ hpos) :=
            Set.mem_singleton_iff.mp (hSeg.2.2.1 i ⟨hp_i, hp_j⟩)
          have h1 : (1 - α) • V[i.val]'i.isLt + α • V[(i.val + 1) % V.length]'(Nat.mod_lt _ hpos) =
              (1 - (1 : ℝ)) • V[i.val]'i.isLt + (1 : ℝ) • V[(i.val + 1) % V.length]'(Nat.mod_lt _ hpos) := by
            simp only [sub_self, zero_smul, one_smul, zero_add]
            exact hCs.symm.trans hp_eq
          have := hAffSegInj (hSeg.2.1 i) h1
          linarith
        · by_cases hj1i : (j.val + 1) % V.length = i.val
          · exfalso
            have hi_seg : segment ℝ (V[i.val]'i.isLt)
                (V[(i.val + 1) % V.length]'(Nat.mod_lt _ hpos)) =
              segment ℝ (V[(j.val + 1) % V.length]'(Nat.mod_lt _ hpos))
                (V[(j.val + 2) % V.length]'(Nat.mod_lt _ hpos)) := by
              have h1 : V[i.val]'i.isLt = V[(j.val + 1) % V.length]'(Nat.mod_lt _ hpos) :=
                hGetEq _ _ hj1i.symm
              have h2 : V[(i.val + 1) % V.length]'(Nat.mod_lt _ hpos) =
                  V[(j.val + 2) % V.length]'(Nat.mod_lt _ hpos) := by
                apply hGetEq
                rw [← hj1i, Nat.mod_add_mod]
              rw [h1, h2]
            rw [hi_seg] at hp_i
            have hp_eq : p = V[(j.val + 1) % V.length]'(Nat.mod_lt _ hpos) :=
              Set.mem_singleton_iff.mp (hSeg.2.2.1 j ⟨hp_j, hp_i⟩)
            have h1 : (1 - β) • V[j.val]'j.isLt + β • V[(j.val + 1) % V.length]'(Nat.mod_lt _ hpos) =
                (1 - (1 : ℝ)) • V[j.val]'j.isLt + (1 : ℝ) • V[(j.val + 1) % V.length]'(Nat.mod_lt _ hpos) := by
              simp only [sub_self, zero_smul, one_smul, zero_add]
              exact hCt.symm.trans (hEq.symm.trans hp_eq)
            have := hAffSegInj (hSeg.2.1 j) h1
            linarith
          · exfalso
            exact Set.disjoint_left.mp (hSeg.2.2.2 i j hij hi1j hj1i) hp_i hp_j
  have hCycOne : ∀ (v : R3) (vs : List R3),
      IsSimplePoly (v :: vs) →
      IsSimplePoly (vs ++ [v]) ∧ PLDeltaStep (v :: vs) (vs ++ [v]) := by
    intro v vs hSimp
    let V := v :: vs
    let V' := vs ++ [v]
    have hLen : 3 ≤ V.length := hSimp.1
    have hpos : 0 < V.length := by omega
    have hLenEq : V'.length = V.length := by simp [V, V']
    have hpos' : 0 < V'.length := by omega
    have hGetShift : ∀ (m : ℕ) (hm' : m < V'.length),
        V'[m]'hm' = V[(m + 1) % V.length]'(Nat.mod_lt _ hpos) := by
      intro m hm'
      have hm : m < vs.length + 1 := by simpa [V'] using hm'
      by_cases hlt : m < vs.length
      · rw [List.getElem_append_left hlt]
        have hmod : (m + 1) % V.length = m + 1 := by
          apply Nat.mod_eq_of_lt
          simp [V]; omega
        calc vs[m]'hlt = V[m + 1]'(by simp [V]; omega) := rfl
          _ = V[(m + 1) % V.length]'(Nat.mod_lt _ hpos) := hGetEq _ _ hmod.symm
      · have hm_eq : m = vs.length := by omega
        have hge : vs.length ≤ m := by omega
        rw [List.getElem_append_right hge]
        have h0 : m - vs.length = 0 := by omega
        have hmod : (m + 1) % V.length = 0 := by
          have : m + 1 = V.length := by simp [V]; omega
          rw [this, Nat.mod_self]
        calc [v][m - vs.length]'(by simp [hm_eq]) = v := by simp [h0]
          _ = V[0]'hpos := rfl
          _ = V[(m + 1) % V.length]'(Nat.mod_lt _ hpos) := hGetEq _ _ hmod.symm
    have hCurveShift : ∀ t : ℝ, plCurve V' t = plCurve V (t + 1) := by
      intro t
      rw [hCurveMod V' hpos' t, hCurveMod V hpos (t + 1)]
      have hfl1 : Int.floor (t + 1) = Int.floor t + 1 := Int.floor_add_one t
      have hα : (t + 1) - (Int.floor (t + 1) : ℝ) = t - (Int.floor t : ℝ) := by
        rw [hfl1]; push_cast; ring
      let m := ((Int.floor t) % (V.length : ℤ)).toNat
      have hm_lt : m < V.length := hModToNatLt hpos (Int.floor t)
      have hm'_lt : ((Int.floor t) % (V'.length : ℤ)).toNat < V'.length :=
        hModToNatLt hpos' (Int.floor t)
      have hm_eq : ((Int.floor t) % (V'.length : ℤ)).toNat = m := by rw [hLenEq]
      have hm1_mod : ((Int.floor (t + 1)) % (V.length : ℤ)).toNat = (m + 1) % V.length := by
        rw [hfl1]
        have hm_int : (m : ℤ) = (Int.floor t) % (V.length : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
        have h1 : (Int.floor t + 1) % (V.length : ℤ) = ((m : ℤ) + 1) % (V.length : ℤ) := by
          conv_lhs => rw [← Int.mul_ediv_add_emod (Int.floor t) (V.length : ℤ)]
          rw [← hm_int, add_assoc, add_comm ((V.length : ℤ) * _), Int.add_mul_emod_self_left]
        have h12 : (Int.floor t + 1) % (V.length : ℤ) = (((m + 1) % V.length : ℕ) : ℤ) := by
          have hcast : ((m + 1 : ℕ) : ℤ) % (V.length : ℤ) = (((m + 1) % V.length : ℕ) : ℤ) :=
            Int.natCast_emod (m + 1) V.length
          rw [h1]
          exact mod_cast hcast
        rw [h12, Int.toNat_natCast]
      have hv0 : V'[((Int.floor t) % (V'.length : ℤ)).toNat]'hm'_lt =
          V[((Int.floor (t + 1)) % (V.length : ℤ)).toNat]'(hModToNatLt hpos _) := by
        rw [hGetShift _ hm'_lt]
        apply hGetEq
        rw [hm_eq, hm1_mod]
      have hv1 : V'[(((Int.floor t) % (V'.length : ℤ)).toNat + 1) % V'.length]'(Nat.mod_lt _ hpos') =
          V[(((Int.floor (t + 1)) % (V.length : ℤ)).toNat + 1) % V.length]'(Nat.mod_lt _ hpos) := by
        rw [hGetShift _ (Nat.mod_lt _ hpos')]
        apply hGetEq
        rw [hm_eq, hLenEq, hm1_mod]
      rw [hα, hv0, hv1]
    have hSimp' : IsSimplePoly V' := by
      refine ⟨by omega, ?_⟩
      intro s hs t ht hEq
      rw [hLenEq] at hs ht
      rw [hCurveShift s, hCurveShift t] at hEq
      have hLen_r : (3 : ℝ) ≤ (V.length : ℝ) := by exact_mod_cast hLen
      let wrap : ℝ → ℝ := fun x =>
        if x + 1 < (V.length : ℝ) then x + 1 else x + 1 - (V.length : ℝ)
      have hWrapMem : ∀ x ∈ Set.Ico (0 : ℝ) (V.length : ℝ),
          wrap x ∈ Set.Ico (0 : ℝ) (V.length : ℝ) ∧ plCurve V (wrap x) = plCurve V (x + 1) := by
        intro x ⟨hx0, hxn⟩
        dsimp only [wrap]
        split_ifs with hlt
        · exact ⟨⟨by linarith, hlt⟩, rfl⟩
        · refine ⟨⟨by linarith, by linarith⟩, ?_⟩
          have hw_eq : x + 1 - (V.length : ℝ) = (x + 1) + ((-1 : ℤ) : ℝ) * (V.length : ℝ) := by
            push_cast; ring
          rw [hw_eq]
          exact hCurvePer V hpos (x + 1) (-1)
      obtain ⟨hsW, hCsW⟩ := hWrapMem s hs
      obtain ⟨htW, hCtW⟩ := hWrapMem t ht
      have hWEq := hSimp.2 _ hsW _ htW (by rw [hCsW, hCtW]; exact hEq)
      dsimp only [wrap] at hWEq
      rcases hs with ⟨hs0, hsn⟩
      rcases ht with ⟨ht0, htn⟩
      split_ifs at hWEq <;> linarith
    exact ⟨hSimp', hSimp, hSimp', Or.inl ⟨v, vs, rfl, rfl⟩⟩
  have hCycRot : ∀ (V : List R3) (hSimp : IsSimplePoly V) (r : ℕ), r < V.length →
      let W := V.drop r ++ V.take r
      W.length = V.length ∧
      (∀ (j : ℕ) (hj : j < W.length),
        W[j]'hj = V[(r + j) % V.length]'(Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide : 0 < 3) hSimp.1))) ∧
      IsSimplePoly W ∧
      Relation.EqvGen PLDeltaStep V W := by
    intro V hSimp
    have hStepInd : ∀ r : ℕ, r ≤ V.length →
        IsSimplePoly (V.drop r ++ V.take r) ∧
        Relation.EqvGen PLDeltaStep V (V.drop r ++ V.take r) := by
      intro r
      induction r with
      | zero =>
        intro _
        simp only [List.drop_zero, List.take_zero, List.append_nil]
        exact ⟨hSimp, Relation.EqvGen.refl V⟩
      | succ r ih =>
        intro hr1
        have hr_lt : r < V.length := by omega
        obtain ⟨hSimp_r, hEqv_r⟩ := ih (by omega)
        have hdrop : V.drop r = V[r]'hr_lt :: V.drop (r + 1) :=
          List.drop_eq_getElem_cons hr_lt
        have htake : V.take (r + 1) = V.take r ++ [V[r]'hr_lt] :=
          (List.take_concat_get' V r hr_lt).symm
        have hWr : V.drop r ++ V.take r = V[r]'hr_lt :: (V.drop (r + 1) ++ V.take r) := by
          rw [hdrop, List.cons_append]
        have hWr1 : V.drop (r + 1) ++ V.take (r + 1) =
            (V.drop (r + 1) ++ V.take r) ++ [V[r]'hr_lt] := by
          rw [htake, List.append_assoc]
        rw [hWr] at hSimp_r hEqv_r
        obtain ⟨hSimp_next, hStep_next⟩ := hCycOne (V[r]'hr_lt) (V.drop (r + 1) ++ V.take r) hSimp_r
        rw [hWr1]
        exact ⟨hSimp_next, Relation.EqvGen.trans _ _ _ hEqv_r (Relation.EqvGen.rel _ _ hStep_next)⟩
    intro r hr_lt
    dsimp only
    obtain ⟨hSimpW, hEqvW⟩ := hStepInd r (le_of_lt hr_lt)
    have hpos : 0 < V.length := by omega
    have hWlen : (V.drop r ++ V.take r).length = V.length := by
      simp [List.length_append, List.length_drop, List.length_take]
      omega
    refine ⟨hWlen, ?_, hSimpW, hEqvW⟩
    intro j hj
    have hj_n : j < V.length := by omega
    have hdrop_len : (V.drop r).length = V.length - r := List.length_drop
    by_cases hlt : j < V.length - r
    · have hj_drop : j < (V.drop r).length := by omega
      rw [List.getElem_append_left hj_drop, List.getElem_drop]
      apply hGetEq
      rw [Nat.mod_eq_of_lt (by omega)]
    · have hge_drop : (V.drop r).length ≤ j := by omega
      rw [List.getElem_append_right hge_drop, List.getElem_take]
      apply hGetEq
      have hnlt : ¬ r + j < V.length := by omega
      rw [hdrop_len, hMod2n hpos (r + j) (by omega)]
      simp only [hnlt, ↓reduceIte]
      omega
  
  let V₀ : List R3 := P₀.vertices
  let N : ℕ := V₀.length
  have hN100' : 100 ≤ N := hN100
  have hN3 : 3 ≤ N := by omega
  have hN4 : 4 ≤ N := by omega
  have hN_pos : 0 < N := by omega
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let withZ : (ℕ → ℝ) → List R3 := fun z =>
    List.ofFn (fun i : Fin N => BraidClosure.mkR3 ((V₀[i.val]'i.isLt) 0) ((V₀[i.val]'i.isLt) 1) (z i.val))
  let ValidCrossZ : (ℕ → ℝ) → Prop := fun z =>
    ∀ r : Fin 11,
      let c := mirrorConwayDiagram[r.val]'r.isLt
      projZ (plCurve (withZ z) (τ_P (c.1 : ℤ))) <
        projZ (plCurve (withZ z) (τ_P (crossingOverIn c : ℤ)))
  have hWithZ_len : ∀ z : ℕ → ℝ, (withZ z).length = N := fun _ => List.length_ofFn
  have hWithZ_coords : ∀ (z : ℕ → ℝ) (i : ℕ) (hi : i < (withZ z).length) (hi₀ : i < N),
      ((withZ z)[i]'hi) 0 = (V₀[i]'hi₀) 0 ∧
      ((withZ z)[i]'hi) 1 = (V₀[i]'hi₀) 1 ∧
      ((withZ z)[i]'hi) 2 = z i := by
    intro z i hi hi₀
    have hfn : (withZ z)[i]'hi = BraidClosure.mkR3 ((V₀[i]'hi₀) 0) ((V₀[i]'hi₀) 1) (z i) := by
      simp [withZ]
    rw [hfn]
    refine ⟨?_, ?_, ?_⟩ <;> simp [BraidClosure.mkR3]
  have hWithZ_xy : ∀ (z : ℕ → ℝ) (i : ℕ) (hi : i < (withZ z).length) (hi₀ : i < N),
      projXY ((withZ z)[i]'hi) = projXY (V₀[i]'hi₀) := by
    intro z i hi hi₀
    obtain ⟨c0, c1, -⟩ := hWithZ_coords z i hi hi₀
    ext <;> simp [projXY, c0, c1]
  have hProjXY_lin : ∀ (a b : ℝ) (u v : R3),
      projXY (a • u + b • v) = a • projXY u + b • projXY v := by
    intro a b u v
    ext <;> simp [projXY]
  have hProjZ_lin : ∀ (a b : ℝ) (u v : R3),
      projZ (a • u + b • v) = a * projZ u + b * projZ v := by
    intro a b u v
    simp [projZ]
  have hProjXY_eq : ∀ (z : ℕ → ℝ) (t : ℝ),
      projXY (plCurve (withZ z) t) = projXY (plCurve V₀ t) := by
    intro z t
    have hposZ : 0 < (withZ z).length := by rw [hWithZ_len]; exact hN_pos
    rw [hCurveMod (withZ z) hposZ t, hCurveMod V₀ hN_pos t, hProjXY_lin, hProjXY_lin]
    let m := ((Int.floor t) % (N : ℤ)).toNat
    have hm : m < N := hModToNatLt hN_pos (Int.floor t)
    have hmZ : ((Int.floor t) % ((withZ z).length : ℤ)).toNat < (withZ z).length :=
      hModToNatLt hposZ (Int.floor t)
    have hm_eq : ((Int.floor t) % ((withZ z).length : ℤ)).toNat = m := by rw [hWithZ_len]
    have h1 : projXY ((withZ z)[((Int.floor t) % ((withZ z).length : ℤ)).toNat]'hmZ) =
        projXY (V₀[m]'hm) := by
      have hw : (withZ z)[((Int.floor t) % ((withZ z).length : ℤ)).toNat]'hmZ =
          (withZ z)[m]'(by rw [hWithZ_len]; exact hm) := hGetEq _ _ hm_eq
      rw [hw]
      exact hWithZ_xy z m _ hm
    have h2 : projXY ((withZ z)[(((Int.floor t) % ((withZ z).length : ℤ)).toNat + 1) % (withZ z).length]'(Nat.mod_lt _ hposZ)) =
        projXY (V₀[(m + 1) % N]'(Nat.mod_lt _ hN_pos)) := by
      have hw : (withZ z)[(((Int.floor t) % ((withZ z).length : ℤ)).toNat + 1) % (withZ z).length]'(Nat.mod_lt _ hposZ) =
          (withZ z)[(m + 1) % N]'(by rw [hWithZ_len]; exact Nat.mod_lt _ hN_pos) := by
        apply hGetEq
        rw [hm_eq, hWithZ_len]
      rw [hw]
      exact hWithZ_xy z ((m + 1) % N) _ (Nat.mod_lt _ hN_pos)
    rw [h1, h2]
  have hProjZ_eq : ∀ (z : ℕ → ℝ) (t : ℝ),
      let m := ((Int.floor t) % (N : ℤ)).toNat
      let α := t - (Int.floor t : ℝ)
      projZ (plCurve (withZ z) t) = (1 - α) * z m + α * z ((m + 1) % N) := by
    intro z t
    have hposZ : 0 < (withZ z).length := by rw [hWithZ_len]; exact hN_pos
    rw [hCurveMod (withZ z) hposZ t, hProjZ_lin]
    let m := ((Int.floor t) % (N : ℤ)).toNat
    have hm : m < N := hModToNatLt hN_pos (Int.floor t)
    have hm_eq : ((Int.floor t) % ((withZ z).length : ℤ)).toNat = m := by rw [hWithZ_len]
    have hz1 : projZ ((withZ z)[((Int.floor t) % ((withZ z).length : ℤ)).toNat]'(hModToNatLt hposZ _)) = z m := by
      have hw : (withZ z)[((Int.floor t) % ((withZ z).length : ℤ)).toNat]'(hModToNatLt hposZ _) =
          (withZ z)[m]'(by rw [hWithZ_len]; exact hm) := hGetEq _ _ hm_eq
      rw [hw]
      exact (hWithZ_coords z m (by rw [hWithZ_len]; exact hm) hm).2.2
    have hz2 : projZ ((withZ z)[(((Int.floor t) % ((withZ z).length : ℤ)).toNat + 1) % (withZ z).length]'(Nat.mod_lt _ hposZ)) =
        z ((m + 1) % N) := by
      have hw : (withZ z)[(((Int.floor t) % ((withZ z).length : ℤ)).toNat + 1) % (withZ z).length]'(Nat.mod_lt _ hposZ) =
          (withZ z)[(m + 1) % N]'(by rw [hWithZ_len]; exact Nat.mod_lt _ hN_pos) := by
        apply hGetEq; rw [hm_eq, hWithZ_len]
      rw [hw]
      exact (hWithZ_coords z ((m + 1) % N) (by rw [hWithZ_len]; exact Nat.mod_lt _ hN_pos) (Nat.mod_lt _ hN_pos)).2.2
    rw [hz1, hz2]
  have hIntMulZero : ∀ {x : ℝ} {m : ℤ}, -N < x → x < N → x = (m : ℝ) * (N : ℝ) → x = 0 := by
    intro x m hlo hhi hxm
    have hm_lo : (-1 : ℝ) < (m : ℝ) := by
      have : -(N : ℝ) < (m : ℝ) * (N : ℝ) := by linarith
      nlinarith
    have hm_hi : (m : ℝ) < (1 : ℝ) := by
      have : (m : ℝ) * (N : ℝ) < (N : ℝ) := by linarith
      nlinarith
    have hm_lo_z : (-1 : ℤ) < m := by exact_mod_cast hm_lo
    have hm_hi_z : m < (1 : ℤ) := by exact_mod_cast hm_hi
    have hm0 : m = 0 := by omega
    rw [hxm, hm0, Int.cast_zero, zero_mul]
  have hTauCover : ∀ x : ℝ, ∃ j : ℤ, τ_P j ≤ x ∧ x < τ_P (j + 1) := by
    intro x
    have hStep1 : ∀ k : ℤ, τ_P k + 1 ≤ τ_P (k + 1) := by
      intro k
      have hg : (Int.floor (τ_P k) : ℝ) + 8 ≤ (Int.floor (τ_P (k + 1)) : ℝ) := by
        exact_mod_cast hGap k
      linarith [Int.lt_floor_add_one (τ_P k), Int.floor_le (τ_P (k + 1))]
    have hUp : ∀ n : ℕ, τ_P 0 + (n : ℝ) ≤ τ_P (n : ℤ) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 := hStep1 (n : ℤ)
        push_cast at ih ⊢
        linarith
    have hDn : ∀ n : ℕ, τ_P (-(n : ℤ)) ≤ τ_P 0 - (n : ℝ) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 := hStep1 (-(n : ℤ) - 1)
        have hidx1 : (-(n : ℤ) - 1) + 1 = -(n : ℤ) := by omega
        have hidx2 : -(((n + 1 : ℕ) : ℤ)) = -(n : ℤ) - 1 := by omega
        rw [hidx1] at h1
        rw [hidx2]
        push_cast
        linarith
    let n_lo : ℕ := (Int.floor (τ_P 0 - x)).toNat + 1
    let n_hi : ℕ := (Int.floor (x - τ_P 0)).toNat + 1
    have h_lo_le : τ_P (-(n_lo : ℤ)) ≤ x := by
      have h1 := hDn n_lo
      have hgt : τ_P 0 - x < (n_lo : ℝ) := by
        by_cases hnn : 0 ≤ Int.floor (τ_P 0 - x)
        · have htn : ((Int.floor (τ_P 0 - x)).toNat : ℝ) = (Int.floor (τ_P 0 - x) : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg hnn
          dsimp only [n_lo]; push_cast; rw [htn]
          linarith [Int.lt_floor_add_one (τ_P 0 - x)]
        · have hneg : τ_P 0 - x < 0 := by
            by_contra hge
            exact hnn (Int.floor_nonneg.mpr (not_lt.mp hge))
          have hpos_n : (1 : ℝ) ≤ (n_lo : ℝ) := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le _))
          linarith
      linarith
    have h_hi_gt : x < τ_P (n_hi : ℤ) := by
      have h1 := hUp n_hi
      have hgt : x - τ_P 0 < (n_hi : ℝ) := by
        by_cases hnn : 0 ≤ Int.floor (x - τ_P 0)
        · have htn : ((Int.floor (x - τ_P 0)).toNat : ℝ) = (Int.floor (x - τ_P 0) : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg hnn
          dsimp only [n_hi]; push_cast; rw [htn]
          linarith [Int.lt_floor_add_one (x - τ_P 0)]
        · have hneg : x - τ_P 0 < 0 := by
            by_contra hge
            exact hnn (Int.floor_nonneg.mpr (not_lt.mp hge))
          have hpos_n : (1 : ℝ) ≤ (n_hi : ℝ) := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le _))
          linarith
      linarith
    classical
    let S : Finset ℤ := (Finset.Icc (-(n_lo : ℤ)) (n_hi : ℤ)).filter (fun m => τ_P m ≤ x)
    have hlo_mem : -(n_lo : ℤ) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨le_rfl, by omega⟩, h_lo_le⟩
    let j : ℤ := S.max' ⟨-(n_lo : ℤ), hlo_mem⟩
    have hj_mem : j ∈ S := Finset.max'_mem S ⟨-(n_lo : ℤ), hlo_mem⟩
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hj_mem
    rcases hj_mem with ⟨⟨hj_ge, hj_le⟩, hj_tau⟩
    have hj_lt_hi : j < (n_hi : ℤ) := by
      by_contra hge
      have heq : j = (n_hi : ℤ) := by omega
      rw [heq] at hj_tau
      linarith
    refine ⟨j, hj_tau, ?_⟩
    by_contra hge1
    have hj1_mem : j + 1 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, not_lt.mp hge1⟩
    have hj1_le : j + 1 ≤ j := Finset.le_max' S (j + 1) hj1_mem
    omega
  have hTauPer : ∀ (a q : ℤ), τ_P (a + 22 * q) = τ_P a + (q : ℝ) * (N : ℝ) := by
    have hPer22 : ∀ k : ℤ, τ_P (k + 22) = τ_P k + (N : ℝ) := by
      intro k
      simpa [mirrorConwayDiagram] using hProj₀.2.2.2.2.2.1 k
    have hNat : ∀ (a : ℤ) (n : ℕ), τ_P (a + 22 * (n : ℤ)) = τ_P a + (n : ℝ) * (N : ℝ) := by
      intro a n
      induction n with
      | zero => simp
      | succ n ih =>
        have hidx : a + 22 * ((n + 1 : ℕ) : ℤ) = (a + 22 * (n : ℤ)) + 22 := by omega
        rw [hidx, hPer22, ih]
        push_cast
        ring
    intro a q
    rcases Int.eq_nat_or_neg q with ⟨n, rfl | rfl⟩
    · exact hNat a n
    · have h1 := hNat (a - 22 * (n : ℤ)) n
      have hidx : a - 22 * (n : ℤ) + 22 * (n : ℤ) = a := by omega
      rw [hidx] at h1
      have hidx2 : a + 22 * -(n : ℤ) = a - 22 * (n : ℤ) := by omega
      rw [hidx2]
      push_cast
      linarith
  have hArcCov : ∀ a : Fin 22, ∃ r : Fin 11,
      a.val + 1 = (mirrorConwayDiagram[r.val]'r.isLt).1 ∨
      a.val + 1 = crossingOverIn (mirrorConwayDiagram[r.val]'r.isLt) := by
    decide
  have hValidImp : ∀ z : ℕ → ℝ, ValidCrossZ z →
      ProjectsPolygonalWith (withZ z) mirrorConwayDiagram τ_P ∧ IsSimplePoly (withZ z) := by
    intro z hValid
    have hCompXY : projXY ∘ plCurve (withZ z) = projXY ∘ plCurve V₀ := by
      funext t
      exact hProjXY_eq z t
    have hProjZ_poly : ProjectsPolygonalWith (withZ z) mirrorConwayDiagram τ_P := by
      refine ⟨by rw [hWithZ_len]; exact hN3, hProj₀.2.1, ?_, ?_, hProj₀.2.2.2.2.1,
        ?_, hProj₀.2.2.2.2.2.2.1, ?_, ?_, ?_⟩
      · intro k
        let kval : ℕ := k.val
        have hkZ : kval < (withZ z).length := k.isLt
        have hkN : kval < N := by rw [← hWithZ_len z]; exact hkZ
        have hk1N : (kval + 1) % N < N := Nat.mod_lt _ hN_pos
        have hk1Z : (kval + 1) % N < (withZ z).length := by rw [hWithZ_len]; exact hk1N
        have hw0 : projXY ((withZ z)[k.val]'k.isLt) = projXY (V₀[kval]'hkN) :=
          hWithZ_xy z kval hkZ hkN
        have hw1 : projXY ((withZ z)[(k.val + 1) % (withZ z).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) =
            projXY (V₀[(kval + 1) % N]'hk1N) := by
          have heq : (withZ z)[(k.val + 1) % (withZ z).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
              (withZ z)[(kval + 1) % N]'hk1Z := by
            apply hGetEq
            change (kval + 1) % (withZ z).length = (kval + 1) % N
            rw [hWithZ_len]
          rw [heq]
          exact hWithZ_xy z ((kval + 1) % N) hk1Z hk1N
        rw [hw0, hw1]
        exact hProj₀.2.2.1 ⟨kval, hkN⟩
      · intro j t hEq
        rw [hProjXY_eq z (j : ℝ), hProjXY_eq z t] at hEq
        rw [hWithZ_len]
        exact hProj₀.2.2.2.1 j t hEq
      · intro k
        rw [hWithZ_len]
        exact hProj₀.2.2.2.2.2.1 k
      · intro j k s hs t ht hEq
        rw [hProjXY_eq z s, hProjXY_eq z t] at hEq
        rw [hWithZ_len]
        exact hProj₀.2.2.2.2.2.2.2.1 j k s hs t ht hEq
      · intro j k s hs
        rw [hProjXY_eq z s, hProjXY_eq z (τ_P k)]
        exact hProj₀.2.2.2.2.2.2.2.2.1 j k s hs
      · intro r
        have hr11 : r.val < 11 := by simpa [mirrorConwayDiagram] using r.isLt
        obtain ⟨hCrXY, -, hCrSep, hCrDet⟩ := hProj₀.2.2.2.2.2.2.2.2.2 r
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hProjXY_eq, hProjXY_eq]; exact hCrXY
        · exact hValid ⟨r.val, hr11⟩
        · intro r' hr'
          rw [hProjXY_eq, hProjXY_eq]
          exact hCrSep r' hr'
        · rw [hCompXY]
          exact hCrDet
    refine ⟨hProjZ_poly, by rw [hWithZ_len]; exact hN3, ?_⟩
    intro s hs t ht hEq
    rw [hWithZ_len] at hs ht
    have hXY : projXY (plCurve V₀ s) = projXY (plCurve V₀ t) := by
      rw [← hProjXY_eq z s, ← hProjXY_eq z t, hEq]
    have hst_lo : -(N : ℝ) < s - t := by linarith [hs.1, ht.2]
    have hst_hi : s - t < (N : ℝ) := by linarith [hs.2, ht.1]
    obtain ⟨j, hs_ge, hs_lt⟩ := hTauCover s
    obtain ⟨k, ht_ge, ht_lt⟩ := hTauCover t
    rcases lt_or_eq_of_le hs_ge with hs_gt | rfl
    · rcases lt_or_eq_of_le ht_ge with ht_gt | rfl
      · obtain ⟨m, hm⟩ := hProj₀.2.2.2.2.2.2.2.1 j k s ⟨hs_gt, hs_lt⟩ t ⟨ht_gt, ht_lt⟩ hXY
        linarith [hIntMulZero hst_lo hst_hi hm]
      · exfalso
        exact hProj₀.2.2.2.2.2.2.2.2.1 j k s ⟨hs_gt, hs_lt⟩ hXY
    · rcases lt_or_eq_of_le ht_ge with ht_gt | rfl
      · exfalso
        exact hProj₀.2.2.2.2.2.2.2.2.1 k j t ⟨ht_gt, ht_lt⟩ hXY.symm
      · let qj : ℤ := (j - 1) / 22
        let rj : ℕ := ((j - 1) % 22).toNat
        have hrj_lt : rj < 22 := hModToNatLt (by decide) (j - 1)
        let aj : ℕ := rj + 1
        have haj_eq : j = (aj : ℤ) + 22 * qj := by
          have hdiv := Int.mul_ediv_add_emod (j - 1) 22
          have hrj_int : (rj : ℤ) = (j - 1) % 22 :=
            Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
          dsimp only [aj, qj]
          omega
        let qk : ℤ := (k - 1) / 22
        let rk : ℕ := ((k - 1) % 22).toNat
        have hrk_lt : rk < 22 := hModToNatLt (by decide) (k - 1)
        let ak : ℕ := rk + 1
        have hak_eq : k = (ak : ℤ) + 22 * qk := by
          have hdiv := Int.mul_ediv_add_emod (k - 1) 22
          have hrk_int : (rk : ℤ) = (k - 1) % 22 :=
            Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
          dsimp only [ak, qk]
          omega
        have hposZ : 0 < (withZ z).length := by rw [hWithZ_len]; exact hN_pos
        have hs_per : plCurve (withZ z) (τ_P j) = plCurve (withZ z) (τ_P (aj : ℤ)) := by
          rw [haj_eq, hTauPer (aj : ℤ) qj, ← hWithZ_len z]
          exact hCurvePer (withZ z) hposZ (τ_P (aj : ℤ)) qj
        have ht_per : plCurve (withZ z) (τ_P k) = plCurve (withZ z) (τ_P (ak : ℤ)) := by
          rw [hak_eq, hTauPer (ak : ℤ) qk, ← hWithZ_len z]
          exact hCurvePer (withZ z) hposZ (τ_P (ak : ℤ)) qk
        have hCurveA : plCurve (withZ z) (τ_P (aj : ℤ)) = plCurve (withZ z) (τ_P (ak : ℤ)) := by
          rw [← hs_per, ← ht_per]; exact hEq
        have hXY_A : projXY (plCurve V₀ (τ_P (aj : ℤ))) = projXY (plCurve V₀ (τ_P (ak : ℤ))) := by
          rw [← hProjXY_eq z, ← hProjXY_eq z, hCurveA]
        obtain ⟨r₁, hr₁⟩ := hArcCov ⟨rj, hrj_lt⟩
        obtain ⟨r₂, hr₂⟩ := hArcCov ⟨rk, hrk_lt⟩
        have hCrLen : mirrorConwayDiagram.length = 11 := rfl
        have hXY_r₁ : projXY (plCurve V₀ (τ_P (aj : ℤ))) =
            projXY (plCurve V₀ (τ_P ((mirrorConwayDiagram[r₁.val]'r₁.isLt).1 : ℤ))) := by
          rcases hr₁ with h1 | h1
          · change aj = _ at h1; rw [h1]
          · change aj = _ at h1; rw [h1]
            exact (hProj₀.2.2.2.2.2.2.2.2.2 ⟨r₁.val, by rw [hCrLen]; exact r₁.isLt⟩).1.symm
        have hXY_r₂ : projXY (plCurve V₀ (τ_P (ak : ℤ))) =
            projXY (plCurve V₀ (τ_P ((mirrorConwayDiagram[r₂.val]'r₂.isLt).1 : ℤ))) := by
          rcases hr₂ with h2 | h2
          · change ak = _ at h2; rw [h2]
          · change ak = _ at h2; rw [h2]
            exact (hProj₀.2.2.2.2.2.2.2.2.2 ⟨r₂.val, by rw [hCrLen]; exact r₂.isLt⟩).1.symm
        have hr12 : r₁ = r₂ := by
          by_contra hne
          have hne' : (⟨r₂.val, by rw [hCrLen]; exact r₂.isLt⟩ : Fin mirrorConwayDiagram.length) ≠
              ⟨r₁.val, by rw [hCrLen]; exact r₁.isLt⟩ := by
            intro heq; exact hne (Fin.ext (Fin.mk.inj heq).symm)
          have hsep := (hProj₀.2.2.2.2.2.2.2.2.2 ⟨r₁.val, by rw [hCrLen]; exact r₁.isLt⟩).2.2.1
            ⟨r₂.val, by rw [hCrLen]; exact r₂.isLt⟩ hne'
          exact hsep (hXY_r₁.symm.trans (hXY_A.trans hXY_r₂))
        subst hr12
        by_cases ha_eq : aj = ak
        · have hdiff : τ_P j - τ_P k = ((qj - qk : ℤ) : ℝ) * (N : ℝ) := by
            rw [haj_eq, hak_eq, ha_eq, hTauPer, hTauPer]
            push_cast; ring
          linarith [hIntMulZero hst_lo hst_hi hdiff]
        · exfalso
          have hZ_eq : projZ (plCurve (withZ z) (τ_P (aj : ℤ))) =
              projZ (plCurve (withZ z) (τ_P (ak : ℤ))) := congrArg projZ hCurveA
          have hZ_lt := hValid r₁
          dsimp only at hZ_lt
          change aj = _ ∨ aj = _ at hr₁
          change ak = _ ∨ ak = _ at hr₂
          rcases hr₁ with h1 | h1 <;> rcases hr₂ with h2 | h2
          · exact ha_eq (h1.trans h2.symm)
          · rw [h1, h2] at hZ_eq; linarith
          · rw [h1, h2] at hZ_eq; linarith
          · exact ha_eq (h1.trans h2.symm)
  have hLocXY : ∀ i₀ : Fin N,
      projXY (V₀[(i₀.val + N - 1) % N]'(Nat.mod_lt _ hN_pos)) ≠ projXY (V₀[i₀.val]'i₀.isLt) ∧
      projXY (V₀[(i₀.val + 1) % N]'(Nat.mod_lt _ hN_pos)) ≠ projXY (V₀[i₀.val]'i₀.isLt) ∧
      (∀ e : Fin N, e.val ≠ i₀.val → e.val ≠ (i₀.val + N - 1) % N →
        ∀ x ∈ segment ℝ (projXY (V₀[e.val]'e.isLt)) (projXY (V₀[(e.val + 1) % N]'(Nat.mod_lt _ hN_pos))),
          x ≠ projXY (V₀[i₀.val]'i₀.isLt)) ∧
      (segment ℝ (projXY (V₀[(i₀.val + N - 1) % N]'(Nat.mod_lt _ hN_pos))) (projXY (V₀[i₀.val]'i₀.isLt)) ∩
        segment ℝ (projXY (V₀[i₀.val]'i₀.isLt)) (projXY (V₀[(i₀.val + 1) % N]'(Nat.mod_lt _ hN_pos))) ⊆
          {projXY (V₀[i₀.val]'i₀.isLt)}) := by
    intro i₀
    have hi₀_lt := i₀.isLt
    have hprev_succ : ((i₀.val + N - 1) % N + 1) % N = i₀.val := by
      rw [Nat.mod_add_mod]
      have : i₀.val + N - 1 + 1 = i₀.val + N := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi₀_lt]
    have hPrev : projXY (V₀[(i₀.val + N - 1) % N]'(Nat.mod_lt _ hN_pos)) ≠ projXY (V₀[i₀.val]'i₀.isLt) := by
      have h := (hProj₀.2.2.1 ⟨(i₀.val + N - 1) % N, Nat.mod_lt _ hN_pos⟩).symm
      have hv : V₀[((i₀.val + N - 1) % N + 1) % N]'(Nat.mod_lt _ hN_pos) = V₀[i₀.val]'i₀.isLt :=
        hGetEq _ _ hprev_succ
      dsimp only at h
      rwa [hv] at h
    have hNext : projXY (V₀[(i₀.val + 1) % N]'(Nat.mod_lt _ hN_pos)) ≠ projXY (V₀[i₀.val]'i₀.isLt) :=
      hProj₀.2.2.1 i₀
    refine ⟨hPrev, hNext, ?_, ?_⟩
    · intro e he1 he2 x hx hEqX
      rw [segment_eq_image] at hx
      rcases hx with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      obtain ⟨hMem, hFl, hCe⟩ := hEdgeParam V₀ e.val e.isLt θ hθ0 hθ1
      have hXY_eq : projXY (plCurve V₀ (i₀.val : ℝ)) =
          projXY (plCurve V₀ (if θ < 1 then (e.val : ℝ) + θ else (((e.val + 1) % N : ℕ) : ℝ))) := by
        rw [hCurveNat V₀ i₀.val hi₀_lt, hCe, hProjXY_lin]
        exact hEqX.symm
      have hcast_i : ((i₀.val : ℤ) : ℝ) = (i₀.val : ℝ) := Int.cast_natCast i₀.val
      rw [← hcast_i] at hXY_eq
      obtain ⟨m, hm⟩ := hProj₀.2.2.2.1 (i₀.val : ℤ) _ hXY_eq
      rw [hcast_i] at hm
      have hi_lo : (0 : ℝ) ≤ (i₀.val : ℝ) := Nat.cast_nonneg _
      have hi_hi : (i₀.val : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hi₀_lt
      have hdiff0 := hIntMulZero (by linarith [hMem.2]) (by linarith [hMem.1]) hm
      have hτ_eq : (if θ < 1 then (e.val : ℝ) + θ else (((e.val + 1) % N : ℕ) : ℝ)) = (i₀.val : ℝ) := by
        linarith
      have hfl_eq := congrArg Int.floor hτ_eq
      rw [hFl, Int.floor_natCast] at hfl_eq
      split_ifs at hfl_eq with hlt
      · exact he1 (Int.ofNat.inj hfl_eq)
      · have he1_mod : (e.val + 1) % N = i₀.val := Int.ofNat.inj hfl_eq
        apply he2
        have he_lt := e.isLt
        rw [hMod2n hN_pos (e.val + 1) (by omega)] at he1_mod
        rw [hMod2n hN_pos (i₀.val + N - 1) (by omega)]
        split_ifs at he1_mod ⊢ <;> omega
    · intro x hx
      rw [Set.mem_singleton_iff]
      by_contra hx_ne
      rcases hx with ⟨hx1, hx2⟩
      rw [segment_eq_image] at hx1 hx2
      rcases hx1 with ⟨α, ⟨hα0, hα1⟩, rfl⟩
      rcases hx2 with ⟨β, ⟨hβ0, hβ1⟩, hEqX⟩
      have hα_lt1 : α < 1 := by
        rcases lt_or_eq_of_le hα1 with hlt | rfl
        · exact hlt
        · exfalso; apply hx_ne; simp
      have hβ_gt0 : 0 < β := by
        rcases lt_or_eq_of_le hβ0 with hgt | rfl
        · exact hgt
        · exfalso; apply hx_ne; rw [← hEqX]; simp
      let s : ℝ := (((i₀.val : ℤ) - 1 : ℤ) : ℝ) + α
      let t : ℝ := (i₀.val : ℝ) + β
      have hfl_s : Int.floor s = (i₀.val : ℤ) - 1 := by
        dsimp only [s]
        rw [Int.floor_eq_iff]
        constructor <;> linarith
      have hmod_s : (((i₀.val : ℤ) - 1) % (N : ℤ)).toNat = (i₀.val + N - 1) % N := by
        have h1 : (i₀.val : ℤ) - 1 = (((i₀.val + N - 1 : ℕ) : ℤ)) + (-1 : ℤ) * (N : ℤ) := by omega
        rw [h1, Int.add_mul_emod_self_right, ← Int.natCast_emod, Int.toNat_natCast]
      have hCs : projXY (plCurve V₀ s) =
          (1 - α) • projXY (V₀[(i₀.val + N - 1) % N]'(Nat.mod_lt _ hN_pos)) +
            α • projXY (V₀[i₀.val]'hi₀_lt) := by
        rw [hCurveMod V₀ hN_pos s, hProjXY_lin]
        have hm_eq : ((Int.floor s) % (N : ℤ)).toNat = (i₀.val + N - 1) % N := by rw [hfl_s, hmod_s]
        have hv0 : V₀[((Int.floor s) % (N : ℤ)).toNat]'(hModToNatLt hN_pos _) =
            V₀[(i₀.val + N - 1) % N]'(Nat.mod_lt _ hN_pos) := hGetEq _ _ hm_eq
        have hv1 : V₀[(((Int.floor s) % (N : ℤ)).toNat + 1) % N]'(Nat.mod_lt _ hN_pos) =
            V₀[i₀.val]'hi₀_lt := by
          apply hGetEq
          rw [hm_eq, hprev_succ]
        have hα_s : s - (Int.floor s : ℝ) = α := by rw [hfl_s]; dsimp only [s]; ring
        rw [hα_s, hv0, hv1]
      have hCt : projXY (plCurve V₀ t) =
          (1 - β) • projXY (V₀[i₀.val]'hi₀_lt) +
            β • projXY (V₀[(i₀.val + 1) % N]'(Nat.mod_lt _ hN_pos)) := by
        rcases lt_or_eq_of_le hβ1 with hβ_lt1 | rfl
        · have hfl_t : Int.floor t = (i₀.val : ℤ) := by
            dsimp only [t]
            rw [Int.floor_eq_iff]
            push_cast
            constructor <;> linarith
          rw [hCurveMod V₀ hN_pos t, hProjXY_lin]
          have hm_eq : ((Int.floor t) % (N : ℤ)).toNat = i₀.val := by
            rw [hfl_t, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
          have hv0 : V₀[((Int.floor t) % (N : ℤ)).toNat]'(hModToNatLt hN_pos _) = V₀[i₀.val]'hi₀_lt :=
            hGetEq _ _ hm_eq
          have hv1 : V₀[(((Int.floor t) % (N : ℤ)).toNat + 1) % N]'(Nat.mod_lt _ hN_pos) =
              V₀[(i₀.val + 1) % N]'(Nat.mod_lt _ hN_pos) := by
            apply hGetEq; rw [hm_eq]
          have hβ_t : t - (Int.floor t : ℝ) = β := by
            rw [hfl_t]; dsimp only [t]; push_cast; ring
          rw [hβ_t, hv0, hv1]
        · dsimp only [t]
          simp only [sub_self, zero_smul, one_smul, zero_add]
          have ht_cast : (i₀.val : ℝ) + 1 = (((i₀.val + 1 : ℕ) : ℤ) : ℝ) := by push_cast; ring
          rw [ht_cast, hCurveInt V₀ hN_pos ((i₀.val + 1 : ℕ) : ℤ)]
          have hv : V₀[(((i₀.val + 1 : ℕ) : ℤ) % (N : ℤ)).toNat]'(hModToNatLt hN_pos _) =
              V₀[(i₀.val + 1) % N]'(Nat.mod_lt _ hN_pos) := by
            apply hGetEq
            rw [← Int.natCast_emod, Int.toNat_natCast]
          rw [hv]
      have hXY_st : projXY (plCurve V₀ s) = projXY (plCurve V₀ t) := by
        rw [hCs, hCt]; exact hEqX.symm
      have hts_pos : 0 < t - s := by dsimp only [s, t]; push_cast; linarith
      have hts_le2 : t - s ≤ 2 := by dsimp only [s, t]; push_cast; linarith
      have hN100_r : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN100'
      rcases eq_or_lt_of_le hα0 with rfl | hα_pos
      · have hs_int : s = (((i₀.val : ℤ) - 1 : ℤ) : ℝ) := by simp [s]
        rw [hs_int] at hXY_st
        obtain ⟨m, hm⟩ := hProj₀.2.2.2.1 ((i₀.val : ℤ) - 1) t hXY_st
        rw [← hs_int] at hm
        have := hIntMulZero (by linarith) (by linarith) hm
        linarith
      · rcases lt_or_eq_of_le hβ1 with hβ_lt1 | rfl
        · have hfl_t : Int.floor t = (i₀.val : ℤ) := by
            dsimp only [t]; rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
          obtain ⟨j, hs_ge, hs_lt⟩ := hTauCover s
          obtain ⟨k, ht_ge, ht_lt⟩ := hTauCover t
          rcases lt_or_eq_of_le hs_ge with hs_gt | hs_eq
          · rcases lt_or_eq_of_le ht_ge with ht_gt | ht_eq
            · obtain ⟨m, hm⟩ := hProj₀.2.2.2.2.2.2.2.1 j k s ⟨hs_gt, hs_lt⟩ t ⟨ht_gt, ht_lt⟩ hXY_st
              have := hIntMulZero (by linarith) (by linarith) hm
              linarith
            · exact hProj₀.2.2.2.2.2.2.2.2.1 j k s ⟨hs_gt, hs_lt⟩ (ht_eq ▸ hXY_st)
          · rcases lt_or_eq_of_le ht_ge with ht_gt | ht_eq
            · exact hProj₀.2.2.2.2.2.2.2.2.1 k j t ⟨ht_gt, ht_lt⟩ (hs_eq ▸ hXY_st.symm)
            · have hjk : j + 1 ≤ k := by
                by_contra hle
                have hk_le_j : k ≤ j := by omega
                have htau_le : τ_P k ≤ τ_P j := hProj₀.2.2.2.2.1.monotone hk_le_j
                linarith
              have htau_jk : τ_P (j + 1) ≤ τ_P k := hProj₀.2.2.2.2.1.monotone hjk
              have hfl_jk : Int.floor (τ_P (j + 1)) ≤ Int.floor (τ_P k) := Int.floor_mono htau_jk
              have hg := hGap j
              rw [← hs_eq] at hfl_s
              rw [← ht_eq] at hfl_t
              omega
        · have ht_int : t = (((i₀.val + 1 : ℕ) : ℤ) : ℝ) := by dsimp only [t]; push_cast; ring
          rw [ht_int] at hXY_st
          obtain ⟨m, hm⟩ := hProj₀.2.2.2.1 ((i₀.val + 1 : ℕ) : ℤ) s hXY_st.symm
          rw [← ht_int] at hm
          have := hIntMulZero (by linarith) (by linarith) hm
          linarith
  have hSegProjXY : ∀ {P Q p : R3}, p ∈ segment ℝ P Q →
      projXY p ∈ segment ℝ (projXY P) (projXY Q) ∧
      (projXY P ≠ projXY Q → projXY p = projXY Q → p = Q) ∧
      (projXY P ≠ projXY Q → projXY p = projXY P → p = P) := by
    intro P Q p hp
    rw [segment_eq_image] at hp
    rcases hp with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [segment_eq_image]
      exact ⟨θ, ⟨hθ0, hθ1⟩, (hProjXY_lin (1 - θ) θ P Q).symm⟩
    · intro hne hEq
      have hθ_eq : θ = 1 := by
        by_contra hne1
        have h1θ : 1 - θ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne1)
        have hc0 : (1 - θ) * (P 0 - Q 0) = 0 := by
          have := congrArg Prod.fst hEq
          simp only [projXY, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
          linarith
        have hc1 : (1 - θ) * (P 1 - Q 1) = 0 := by
          have := congrArg Prod.snd hEq
          simp only [projXY, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
          linarith
        have hp0 : P 0 = Q 0 := sub_eq_zero.mp ((mul_eq_zero.mp hc0).resolve_left h1θ)
        have hp1 : P 1 = Q 1 := sub_eq_zero.mp ((mul_eq_zero.mp hc1).resolve_left h1θ)
        exact hne (Prod.ext hp0 hp1)
      simp [hθ_eq]
    · intro hne hEq
      have hθ_eq : θ = 0 := by
        by_contra hne0
        have hc0 : θ * (Q 0 - P 0) = 0 := by
          have := congrArg Prod.fst hEq
          simp only [projXY, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
          linarith
        have hc1 : θ * (Q 1 - P 1) = 0 := by
          have := congrArg Prod.snd hEq
          simp only [projXY, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
          linarith
        have hp0 : P 0 = Q 0 := (sub_eq_zero.mp ((mul_eq_zero.mp hc0).resolve_left hne0)).symm
        have hp1 : P 1 = Q 1 := (sub_eq_zero.mp ((mul_eq_zero.mp hc1).resolve_left hne0)).symm
        exact hne (Prod.ext hp0 hp1)
      simp [hθ_eq]
  clear hCurveMod hCurveInt hCurveNat hCurvePer hEdgeParam hAffSegInj hCycOne hIntMulZero hTauCover hTauPer hArcCov
  
  have hSingleMove : ∀ (i₀ : Fin N) (z z' : ℕ → ℝ),
      (∀ j : ℕ, j < N → j ≠ i₀.val → z' j = z j) →
      (∀ lam ∈ Set.Icc (0 : ℝ) 1,
        IsSimplePoly (withZ (fun j => (1 - lam) * z j + lam * z' j))) →
      Relation.EqvGen PLDeltaStep (withZ z) (withZ z') := by
    intro i₀ z z' hAgree hSimpFam
    by_cases hz : z' i₀.val = z i₀.val
    · have hSame : withZ z = withZ z' := by
        apply List.ext_getElem (by rw [hWithZ_len, hWithZ_len])
        intro j hj1 hj2
        have hjN : j < N := by rw [← hWithZ_len z]; exact hj1
        have hzj : z' j = z j := by
          by_cases hji : j = i₀.val
          · subst hji; exact hz
          · exact hAgree j hjN hji
        simp [withZ, hzj]
      rw [hSame]
      exact Relation.EqvGen.refl _
    · obtain ⟨hPrevXY, hNextXY, hNonIncXY, hAdjXY⟩ := hLocXY i₀
      have hi₀_lt : i₀.val < N := i₀.isLt
      let U : ℝ → List R3 := fun lam => withZ (fun j => (1 - lam) * z j + lam * z' j)
      have hU_len : ∀ lam : ℝ, (U lam).length = N := fun _ => List.length_ofFn
      have hU0_eq : U 0 = withZ z := by
        apply List.ext_getElem (by rw [hU_len, hWithZ_len])
        intro j hj1 hj2; simp [U, withZ]
      have hU1_eq : U 1 = withZ z' := by
        apply List.ext_getElem (by rw [hU_len, hWithZ_len])
        intro j hj1 hj2; simp [U, withZ]
      let U₀ : List R3 := withZ z
      let U₂ : List R3 := withZ z'
      have h0_icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have h1_icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      have hSimpU₀ : IsSimplePoly U₀ := by
        dsimp only [U₀]; rw [← hU0_eq]; exact hSimpFam 0 h0_icc
      have hSimpU₂ : IsSimplePoly U₂ := by
        dsimp only [U₂]; rw [← hU1_eq]; exact hSimpFam 1 h1_icc
      have hSegU : ∀ lam ∈ Set.Icc (0 : ℝ) 1, SegmentSimple (U lam) := by
        intro lam hlam
        exact (hSegIffSimp (U lam) (by rw [hU_len]; exact hN3)).mp (hSimpFam lam hlam)
      let r_rot : ℕ := (i₀.val + N - 1) % N
      have hr_lt : r_rot < N := Nat.mod_lt _ hN_pos
      have hr0 : (r_rot + 0) % N = r_rot := by simp [Nat.mod_eq_of_lt hr_lt]
      have hr1 : (r_rot + 1) % N = i₀.val := by
        dsimp only [r_rot]
        rw [Nat.mod_add_mod]
        have : i₀.val + N - 1 + 1 = i₀.val + N := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi₀_lt]
      have hr2 : (r_rot + 2) % N = (i₀.val + 1) % N := by
        dsimp only [r_rot]
        rw [Nat.mod_add_mod]
        have : i₀.val + N - 1 + 2 = (i₀.val + 1) + N := by omega
        rw [this, Nat.add_mod_right]
      have hRotInj : ∀ a b : ℕ, a < N → b < N → (r_rot + a) % N = (r_rot + b) % N → a = b := by
        intro a b ha hb heq
        rw [hMod2n hN_pos (r_rot + a) (by omega), hMod2n hN_pos (r_rot + b) (by omega)] at heq
        split_ifs at heq <;> omega
      have hRotSucc : ∀ j : ℕ, j < N → ((r_rot + j) % N + 1) % N = (r_rot + (j + 1) % N) % N := by
        intro j hj
        have hrj : (r_rot + j) % N < N := Nat.mod_lt _ hN_pos
        have hj1 : (j + 1) % N < N := Nat.mod_lt _ hN_pos
        rw [hMod2n hN_pos ((r_rot + j) % N + 1) (by omega),
          hMod2n hN_pos (r_rot + (j + 1) % N) (by omega),
          hMod2n hN_pos (r_rot + j) (by omega),
          hMod2n hN_pos (j + 1) (by omega)]
        split_ifs <;> omega
      have hr_ne_i0 : r_rot ≠ i₀.val := by
        intro heq
        have := hRotInj 0 1 hN_pos (by omega) (by rw [hr0, hr1]; exact heq)
        omega
      have hi01_ne_i0 : (i₀.val + 1) % N ≠ i₀.val := by
        rw [hMod2n hN_pos (i₀.val + 1) (by omega)]; split_ifs <;> omega
      obtain ⟨hW₀_len, hW₀_get, hSimpW₀, hEqv_U₀_W₀⟩ :=
        hCycRot U₀ hSimpU₀ r_rot (by rw [hWithZ_len]; exact hr_lt)
      obtain ⟨hW₂_len, hW₂_get, hSimpW₂, hEqv_U₂_W₂⟩ :=
        hCycRot U₂ hSimpU₂ r_rot (by rw [hWithZ_len]; exact hr_lt)
      let W₀ : List R3 := U₀.drop r_rot ++ U₀.take r_rot
      let W₂ : List R3 := U₂.drop r_rot ++ U₂.take r_rot
      rw [hWithZ_len] at hW₀_len hW₂_len
      have hW₀_lenN : W₀.length = N := hW₀_len
      have hW₂_lenN : W₂.length = N := hW₂_len
      have hSegW₀ : SegmentSimple W₀ := (hSegIffSimp W₀ (by omega)).mp hSimpW₀
      have hSegW₂ : SegmentSimple W₂ := (hSegIffSimp W₂ (by omega)).mp hSimpW₂
      have hEdgeRot : ∀ (V : List R3) (hVlen : V.length = N) (hSimpV : IsSimplePoly V),
          plEdgeUnion (V.drop r_rot ++ V.take r_rot) = plEdgeUnion V := by
        intro V hVlen hSimpV
        obtain ⟨hRlen, hRget, -, -⟩ := hCycRot V hSimpV r_rot (by omega)
        rw [hVlen] at hRlen
        apply Set.Subset.antisymm
        · intro p hp
          rcases Set.mem_iUnion.mp hp with ⟨⟨jval, hjLt⟩, hp_seg⟩
          dsimp only at hp_seg
          have hjN : jval < N := by omega
          let e : ℕ := (r_rot + jval) % N
          have heV : e < V.length := by rw [hVlen]; exact Nat.mod_lt _ hN_pos
          have hv0 : (V.drop r_rot ++ V.take r_rot)[jval]'hjLt = V[e]'heV := by
            rw [hRget jval hjLt]
            apply hGetEq; rw [hVlen]
          have hv1 : (V.drop r_rot ++ V.take r_rot)[(jval + 1) % (V.drop r_rot ++ V.take r_rot).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hjLt)) =
              V[(e + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt heV)) := by
            rw [hRget _ (Nat.mod_lt _ (Nat.zero_lt_of_lt hjLt))]
            apply hGetEq
            rw [hRlen, hVlen, ← hRotSucc jval hjN]
          rw [hv0, hv1] at hp_seg
          exact Set.mem_iUnion.mpr ⟨⟨e, heV⟩, hp_seg⟩
        · intro p hp
          rcases Set.mem_iUnion.mp hp with ⟨⟨eval, heLt⟩, hp_seg⟩
          dsimp only at hp_seg
          have heN : eval < N := by omega
          let j : ℕ := (eval + N - r_rot) % N
          have hjN : j < N := Nat.mod_lt _ hN_pos
          have hjR : j < (V.drop r_rot ++ V.take r_rot).length := by omega
          have hrj_eq : (r_rot + j) % N = eval := by
            dsimp only [j]
            rw [Nat.add_mod_mod]
            have : r_rot + (eval + N - r_rot) = eval + N := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt heN]
          have hv0 : (V.drop r_rot ++ V.take r_rot)[j]'hjR = V[eval]'heLt := by
            rw [hRget j hjR]
            apply hGetEq; rw [hVlen, hrj_eq]
          have hv1 : (V.drop r_rot ++ V.take r_rot)[(j + 1) % (V.drop r_rot ++ V.take r_rot).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hjR)) =
              V[(eval + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt heLt)) := by
            rw [hRget _ (Nat.mod_lt _ (Nat.zero_lt_of_lt hjR))]
            apply hGetEq
            rw [hRlen, hVlen, ← hRotSucc j hjN, hrj_eq]
          rw [← hv0, ← hv1] at hp_seg
          exact Set.mem_iUnion.mpr ⟨⟨j, hjR⟩, hp_seg⟩
      have hDecompW₀ : ∃ (A B C : R3) (R : List R3), W₀ = A :: B :: C :: R := by
        rcases h : W₀ with _ | ⟨A, _ | ⟨B, _ | ⟨C, R⟩⟩⟩
        · exfalso; have hl := congrArg List.length h; simp [hW₀_lenN] at hl; omega
        · exfalso; have hl := congrArg List.length h; simp [hW₀_lenN] at hl; omega
        · exfalso; have hl := congrArg List.length h; simp [hW₀_lenN] at hl; omega
        · exact ⟨A, B, C, R, rfl⟩
      obtain ⟨A, B, C, R, hW₀_eq⟩ := hDecompW₀
      let B' : R3 := W₂[1]'(by omega)
      have hU₀_U₂_ne : ∀ (m : ℕ) (hm0 : m < U₀.length) (hm2 : m < U₂.length),
          m ≠ i₀.val → U₂[m]'hm2 = U₀[m]'hm0 := by
        intro m hm0 hm2 hne
        have hmN : m < N := by rw [← hWithZ_len z]; exact hm0
        simp [U₀, U₂, withZ, hAgree m hmN hne]
      have hW₀_W₂_ne1 : ∀ (j : ℕ) (hj0 : j < W₀.length) (hj2 : j < W₂.length),
          j ≠ 1 → W₂[j]'hj2 = W₀[j]'hj0 := by
        intro j hj0 hj2 hj_ne1
        have hjN : j < N := by omega
        rw [hW₂_get j hj2, hW₀_get j hj0]
        have hne_i0 : (r_rot + j) % N ≠ i₀.val := by
          intro heq
          exact hj_ne1 (hRotInj j 1 hjN (by omega) (heq.trans hr1.symm))
        have hm0 : (r_rot + j) % N < U₀.length := by rw [hWithZ_len]; exact Nat.mod_lt _ hN_pos
        have hm2 : (r_rot + j) % N < U₂.length := by rw [hWithZ_len]; exact Nat.mod_lt _ hN_pos
        calc U₂[(r_rot + j) % U₂.length]'(Nat.mod_lt _ (by rw [hWithZ_len]; exact hN_pos))
            = U₂[(r_rot + j) % N]'hm2 := by apply hGetEq; rw [hWithZ_len]
          _ = U₀[(r_rot + j) % N]'hm0 := hU₀_U₂_ne _ hm0 hm2 hne_i0
          _ = U₀[(r_rot + j) % U₀.length]'(Nat.mod_lt _ (by rw [hWithZ_len]; exact hN_pos)) := by
              apply hGetEq; rw [hWithZ_len]
      have hW₂_eq : W₂ = A :: B' :: C :: R := by
        have hLenEq : W₂.length = (A :: B' :: C :: R).length := by
          have h1 : (A :: B :: C :: R).length = N := hW₀_eq ▸ hW₀_lenN
          simp only [List.length_cons] at h1 ⊢
          omega
        apply List.ext_getElem hLenEq
        intro j hj2 hjRhs
        rcases j with _ | _ | j2
        · have hj0 : 0 < W₀.length := by omega
          calc W₂[0]'hj2 = W₀[0]'hj0 := hW₀_W₂_ne1 0 hj0 hj2 (by omega)
            _ = A := by simp [hW₀_eq]
        · rfl
        · have hj0 : j2 + 2 < W₀.length := by omega
          calc W₂[j2 + 2]'hj2 = W₀[j2 + 2]'hj0 := hW₀_W₂_ne1 (j2 + 2) hj0 hj2 (by omega)
            _ = (A :: B' :: C :: R)[j2 + 2]'hjRhs := by simp [hW₀_eq]
      have hA_eq : A = U₀[r_rot]'(by rw [hWithZ_len]; exact hr_lt) := by
        have hj0 : 0 < W₀.length := by omega
        have h0 : W₀[0]'hj0 = A := by simp [hW₀_eq]
        rw [← h0, hW₀_get 0 hj0]
        apply hGetEq; rw [hWithZ_len, hr0]
      have hB_eq : B = U₀[i₀.val]'(by rw [hWithZ_len]; exact hi₀_lt) := by
        have hj1 : 1 < W₀.length := by omega
        have h1 : W₀[1]'hj1 = B := by simp [hW₀_eq]
        rw [← h1, hW₀_get 1 hj1]
        apply hGetEq; rw [hWithZ_len, hr1]
      have hB'_eq : B' = U₂[i₀.val]'(by rw [hWithZ_len]; exact hi₀_lt) := by
        dsimp only [B']
        rw [hW₂_get 1 (by omega)]
        apply hGetEq; rw [hWithZ_len, hr1]
      have hC_eq : C = U₀[(i₀.val + 1) % N]'(by rw [hWithZ_len]; exact Nat.mod_lt _ hN_pos) := by
        have hj2 : 2 < W₀.length := by omega
        have h2 : W₀[2]'hj2 = C := by simp [hW₀_eq]
        rw [← h2, hW₀_get 2 hj2]
        apply hGetEq; rw [hWithZ_len, hr2]
      have hA_xy : projXY A = projXY (V₀[r_rot]'hr_lt) := by
        rw [hA_eq]; exact hWithZ_xy z r_rot _ hr_lt
      have hB_xy : projXY B = projXY (V₀[i₀.val]'hi₀_lt) := by
        rw [hB_eq]; exact hWithZ_xy z i₀.val _ hi₀_lt
      have hB'_xy : projXY B' = projXY (V₀[i₀.val]'hi₀_lt) := by
        rw [hB'_eq]; exact hWithZ_xy z' i₀.val _ hi₀_lt
      have hC_xy : projXY C = projXY (V₀[(i₀.val + 1) % N]'(Nat.mod_lt _ hN_pos)) := by
        rw [hC_eq]; exact hWithZ_xy z ((i₀.val + 1) % N) _ (Nat.mod_lt _ hN_pos)
      have hBB'_0 : B' 0 = B 0 := by
        have := congrArg Prod.fst (hB'_xy.trans hB_xy.symm); simpa [projXY] using this
      have hBB'_1 : B' 1 = B 1 := by
        have := congrArg Prod.snd (hB'_xy.trans hB_xy.symm); simpa [projXY] using this
      have hBB'_2 : B' 2 ≠ B 2 := by
        rw [hB'_eq, hB_eq, (hWithZ_coords z' i₀.val _ hi₀_lt).2.2,
          (hWithZ_coords z i₀.val _ hi₀_lt).2.2]
        exact hz
      have hBB'_ne : B ≠ B' := fun heq => hBB'_2 (congrArg (fun x : R3 => x 2) heq.symm)
      have hAB_xy_ne : projXY A ≠ projXY B := by rw [hA_xy, hB_xy]; exact hPrevXY
      have hCB_xy_ne : projXY C ≠ projXY B := by rw [hC_xy, hB_xy]; exact hNextXY
      have hB'C_xy_ne : projXY B' ≠ projXY C := by rw [hB'_xy, hC_xy]; exact hNextXY.symm
      have hAB_ne : A ≠ B := fun heq => hAB_xy_ne (congrArg projXY heq)
      have hB'C_ne : B' ≠ C := fun heq => hB'C_xy_ne (congrArg projXY heq)
      have hNonColVert : ∀ (X : R3), projXY X ≠ projXY B → ¬ Collinear ℝ ({B, B', X} : Set R3) := by
        intro X hX_ne hCol
        obtain ⟨v, hv⟩ := (collinear_iff_of_mem (by simp : B ∈ ({B, B', X} : Set R3))).mp hCol
        obtain ⟨r₁, hr₁⟩ := hv B' (by simp)
        obtain ⟨r₂, hr₂⟩ := hv X (by simp)
        have hB'2 : B' 2 = r₁ * v 2 + B 2 := by
          have := congrArg (fun x : R3 => x 2) hr₁
          simpa using this
        have hr₁_ne : r₁ ≠ 0 := by
          intro h0r
          rw [h0r, zero_mul, zero_add] at hB'2
          exact hBB'_2 hB'2
        have hv0 : v 0 = 0 := by
          have h0 : B' 0 = r₁ * v 0 + B 0 := by
            have := congrArg (fun x : R3 => x 0) hr₁
            simpa using this
          have hmul : r₁ * v 0 = 0 := by linarith [hBB'_0]
          exact (mul_eq_zero.mp hmul).resolve_left hr₁_ne
        have hv1 : v 1 = 0 := by
          have h1 : B' 1 = r₁ * v 1 + B 1 := by
            have := congrArg (fun x : R3 => x 1) hr₁
            simpa using this
          have hmul : r₁ * v 1 = 0 := by linarith [hBB'_1]
          exact (mul_eq_zero.mp hmul).resolve_left hr₁_ne
        have hX0 : X 0 = B 0 := by
          have h0 : X 0 = r₂ * v 0 + B 0 := by
            have := congrArg (fun x : R3 => x 0) hr₂
            simpa using this
          rw [hv0, mul_zero, zero_add] at h0; exact h0
        have hX1 : X 1 = B 1 := by
          have h1 : X 1 = r₂ * v 1 + B 1 := by
            have := congrArg (fun x : R3 => x 1) hr₂
            simpa using this
          rw [hv1, mul_zero, zero_add] at h1; exact h1
        exact hX_ne (Prod.ext hX0 hX1)
      have hNonCol1 : ¬ Collinear ℝ ({B, B', C} : Set R3) := hNonColVert C hCB_xy_ne
      have hNonCol2 : ¬ Collinear ℝ ({A, B, B'} : Set R3) := by
        have hset : ({A, B, B'} : Set R3) = {B, B', A} := by
          ext x; simp [or_comm, or_left_comm]
        rw [hset]
        exact hNonColVert A hAB_xy_ne
      
      let W₁ : List R3 := A :: B :: B' :: C :: R
      have hW₁_len : W₁.length = N + 1 := by
        have h1 : (A :: B :: C :: R).length = N := hW₀_eq ▸ hW₀_lenN
        simp only [W₁, List.length_cons] at h1 ⊢
        omega
      have hW₁_pos : 0 < W₁.length := by omega
      have hW₀_pos : 0 < W₀.length := by omega
      have hW₂_pos : 0 < W₂.length := by omega
      have hW₁_get_ge2 : ∀ (m : ℕ) (hm1 : m < W₁.length), 2 ≤ m →
          W₁[m]'hm1 = W₂[m - 1]'(by omega) := by
        intro m hm1 hm2
        rcases m with _ | _ | m2
        · omega
        · omega
        · simp [W₁, hW₂_eq]
      have hW₁_next_ge2 : ∀ (m : ℕ) (hm1 : m < W₁.length), 2 ≤ m →
          W₁[(m + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos) =
            W₂[(m - 1 + 1) % W₂.length]'(Nat.mod_lt _ hW₂_pos) := by
        intro m hm1 hm2
        by_cases hlt : m < N
        · have hm_mod1 : (m + 1) % W₁.length = m + 1 := by
            rw [hW₁_len]; exact Nat.mod_eq_of_lt (by omega)
          have hm_mod2 : (m - 1 + 1) % W₂.length = m := by
            rw [hW₂_lenN, show m - 1 + 1 = m by omega]; exact Nat.mod_eq_of_lt hlt
          calc W₁[(m + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos)
              = W₁[m + 1]'(by omega) := hGetEq _ _ hm_mod1
            _ = W₂[m]'(by omega) := hW₁_get_ge2 (m + 1) (by omega) (by omega)
            _ = W₂[(m - 1 + 1) % W₂.length]'(Nat.mod_lt _ hW₂_pos) := hGetEq _ _ hm_mod2.symm
        · have hm_eq : m = N := by omega
          have hm_mod1 : (m + 1) % W₁.length = 0 := by rw [hm_eq, hW₁_len, Nat.mod_self]
          have hm_mod2 : (m - 1 + 1) % W₂.length = 0 := by
            rw [hm_eq, hW₂_lenN, show N - 1 + 1 = N by omega, Nat.mod_self]
          calc W₁[(m + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos)
              = W₁[0]'hW₁_pos := hGetEq _ _ hm_mod1
            _ = A := rfl
            _ = W₂[0]'hW₂_pos := by simp [hW₂_eq]
            _ = W₂[(m - 1 + 1) % W₂.length]'(Nat.mod_lt _ hW₂_pos) := hGetEq _ _ hm_mod2.symm
      have hW₁_seg_W₂ : ∀ (m : ℕ) (hm1 : m < W₁.length), 2 ≤ m →
          segment ℝ (W₁[m]'hm1) (W₁[(m + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos)) =
            segment ℝ (W₂[m - 1]'(by omega))
              (W₂[(m - 1 + 1) % W₂.length]'(Nat.mod_lt _ hW₂_pos)) := by
        intro m hm1 hm2
        rw [hW₁_get_ge2 m hm1 hm2, hW₁_next_ge2 m hm1 hm2]
      have hW₂_seg_W₀ : ∀ (k : ℕ) (hk2 : k < W₂.length) (hk0 : k < W₀.length), 2 ≤ k →
          segment ℝ (W₂[k]'hk2) (W₂[(k + 1) % W₂.length]'(Nat.mod_lt _ hW₂_pos)) =
            segment ℝ (W₀[k]'hk0) (W₀[(k + 1) % W₀.length]'(Nat.mod_lt _ hW₀_pos)) := by
        intro k hk2 hk0 hk_ge2
        have hv0 : W₂[k]'hk2 = W₀[k]'hk0 := hW₀_W₂_ne1 k hk0 hk2 (by omega)
        have hk1_ne1 : (k + 1) % N ≠ 1 := by
          rw [hMod2n hN_pos (k + 1) (by omega)]; split_ifs <;> omega
        have hv1 : W₂[(k + 1) % W₂.length]'(Nat.mod_lt _ hW₂_pos) =
            W₀[(k + 1) % W₀.length]'(Nat.mod_lt _ hW₀_pos) := by
          calc W₂[(k + 1) % W₂.length]'(Nat.mod_lt _ hW₂_pos)
              = W₂[(k + 1) % N]'(by rw [hW₂_lenN]; exact Nat.mod_lt _ hN_pos) := by
                  apply hGetEq; rw [hW₂_lenN]
            _ = W₀[(k + 1) % N]'(by rw [hW₀_lenN]; exact Nat.mod_lt _ hN_pos) :=
                  hW₀_W₂_ne1 _ _ _ hk1_ne1
            _ = W₀[(k + 1) % W₀.length]'(Nat.mod_lt _ hW₀_pos) := by
                  apply hGetEq; rw [hW₀_lenN]
        rw [hv0, hv1]
      have hW₁_seg0 : ∀ (h0 : 0 < W₁.length),
          segment ℝ (W₁[0]'h0) (W₁[(0 + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos)) = segment ℝ A B := by
        intro h0
        have hmod : (0 + 1) % W₁.length = 1 := by rw [hW₁_len]; exact Nat.mod_eq_of_lt (by omega)
        have hv1 : W₁[(0 + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos) = B := by
          calc W₁[(0 + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos)
              = W₁[1]'(by omega) := hGetEq _ _ hmod
            _ = B := rfl
        rw [hv1]; rfl
      have hW₁_seg1 : ∀ (h1 : 1 < W₁.length),
          segment ℝ (W₁[1]'h1) (W₁[(1 + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos)) = segment ℝ B B' := by
        intro h1
        have hmod : (1 + 1) % W₁.length = 2 := by rw [hW₁_len]; exact Nat.mod_eq_of_lt (by omega)
        have hv2 : W₁[(1 + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos) = B' := by
          calc W₁[(1 + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos)
              = W₁[2]'(by omega) := hGetEq _ _ hmod
            _ = B' := rfl
        rw [hv2]; rfl
      have hW₁_seg2 : ∀ (h2 : 2 < W₁.length),
          segment ℝ (W₁[2]'h2) (W₁[(2 + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos)) = segment ℝ B' C := by
        intro h2
        have hmod : (2 + 1) % W₁.length = 3 := by rw [hW₁_len]; exact Nat.mod_eq_of_lt (by omega)
        have hv3 : W₁[(2 + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos) = C := by
          calc W₁[(2 + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos)
              = W₁[3]'(by omega) := hGetEq _ _ hmod
            _ = C := rfl
        rw [hv3]; rfl
      have hBB'_xy_const : ∀ p ∈ segment ℝ B B', projXY p = projXY (V₀[i₀.val]'hi₀_lt) := by
        intro p hp
        rw [segment_eq_image] at hp
        rcases hp with ⟨θ, -, rfl⟩
        rw [hProjXY_lin, hB_xy, hB'_xy, ← add_smul]
        simp
      have hSegW₁ : SegmentSimple W₁ := by
        refine ⟨by omega, ?_, ?_, ?_⟩
        · rintro ⟨ival, hiLt⟩
          dsimp only
          rcases ival with _ | _ | m2
          · have hmod : (0 + 1) % W₁.length = 1 := by
              rw [hW₁_len]; exact Nat.mod_eq_of_lt (by omega)
            have hv0 : W₁[0]'hiLt = A := rfl
            have hv1 : W₁[(0 + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos) = B := by
              calc W₁[(0 + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos)
                  = W₁[1]'(by omega) := hGetEq _ _ hmod
                _ = B := rfl
            rw [hv0, hv1]; exact hAB_ne
          · have hmod : (1 + 1) % W₁.length = 2 := by
              rw [hW₁_len]; exact Nat.mod_eq_of_lt (by omega)
            have hv0 : W₁[1]'hiLt = B := rfl
            have hv1 : W₁[(1 + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos) = B' := by
              calc W₁[(1 + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos)
                  = W₁[2]'(by omega) := hGetEq _ _ hmod
                _ = B' := rfl
            rw [hv0, hv1]; exact hBB'_ne
          · have hi_ge2 : 2 ≤ m2 + 2 := by omega
            rw [hW₁_get_ge2 (m2 + 2) hiLt hi_ge2, hW₁_next_ge2 (m2 + 2) hiLt hi_ge2]
            exact hSegW₂.2.1 ⟨m2 + 2 - 1, by omega⟩
        · rintro ⟨ival, hiLt⟩ p ⟨hp1, hp2⟩
          dsimp only at hp1 hp2 ⊢
          rw [Set.mem_singleton_iff]
          by_cases hi0 : ival = 0
          · have hs0 : segment ℝ (W₁[ival]'hiLt) (W₁[(ival + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos)) =
                segment ℝ A B := by
              have h1 : W₁[ival]'hiLt = W₁[0]'hW₁_pos := hGetEq _ _ hi0
              have h2 : W₁[(ival + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos) =
                  W₁[(0 + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos) := by
                apply hGetEq; rw [hi0]
              rw [h1, h2, hW₁_seg0 hW₁_pos]
            have hs1 : segment ℝ (W₁[(ival + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos))
                  (W₁[(ival + 2) % W₁.length]'(Nat.mod_lt _ hW₁_pos)) = segment ℝ B B' := by
              have hm1 : (ival + 1) % W₁.length = 1 := by
                rw [hi0, hW₁_len]; exact Nat.mod_eq_of_lt (by omega)
              have hm2 : (ival + 2) % W₁.length = (1 + 1) % W₁.length := by rw [hi0]
              have h1 : W₁[(ival + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos) = W₁[1]'(by omega) :=
                hGetEq _ _ hm1
              have h2 : W₁[(ival + 2) % W₁.length]'(Nat.mod_lt _ hW₁_pos) =
                  W₁[(1 + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos) := hGetEq _ _ hm2
              rw [h1, h2, hW₁_seg1 (by omega)]
            rw [hs0] at hp1; rw [hs1] at hp2
            have hvB : W₁[(ival + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos) = B := by
              have hm1 : (ival + 1) % W₁.length = 1 := by
                rw [hi0, hW₁_len]; exact Nat.mod_eq_of_lt (by omega)
              calc W₁[(ival + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos) = W₁[1]'(by omega) := hGetEq _ _ hm1
                _ = B := rfl
            rw [hvB]
            exact (hSegProjXY hp1).2.1 hAB_xy_ne ((hBB'_xy_const p hp2).trans hB_xy.symm)
          · by_cases hi1 : ival = 1
            · have hs1 : segment ℝ (W₁[ival]'hiLt) (W₁[(ival + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos)) =
                  segment ℝ B B' := by
                have h1 : W₁[ival]'hiLt = W₁[1]'(by omega) := hGetEq _ _ hi1
                have h2 : W₁[(ival + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos) =
                    W₁[(1 + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos) := by
                  apply hGetEq; rw [hi1]
                rw [h1, h2, hW₁_seg1 (by omega)]
              have hs2 : segment ℝ (W₁[(ival + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos))
                    (W₁[(ival + 2) % W₁.length]'(Nat.mod_lt _ hW₁_pos)) = segment ℝ B' C := by
                have hm1 : (ival + 1) % W₁.length = 2 := by
                  rw [hi1, hW₁_len]; exact Nat.mod_eq_of_lt (by omega)
                have hm2 : (ival + 2) % W₁.length = (2 + 1) % W₁.length := by rw [hi1]
                have h1 : W₁[(ival + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos) = W₁[2]'(by omega) :=
                  hGetEq _ _ hm1
                have h2 : W₁[(ival + 2) % W₁.length]'(Nat.mod_lt _ hW₁_pos) =
                    W₁[(2 + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos) := hGetEq _ _ hm2
                rw [h1, h2, hW₁_seg2 (by omega)]
              rw [hs1] at hp1; rw [hs2] at hp2
              have hvB' : W₁[(ival + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos) = B' := by
                have hm1 : (ival + 1) % W₁.length = 2 := by
                  rw [hi1, hW₁_len]; exact Nat.mod_eq_of_lt (by omega)
                calc W₁[(ival + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos) = W₁[2]'(by omega) := hGetEq _ _ hm1
                  _ = B' := rfl
              rw [hvB']
              exact (hSegProjXY hp2).2.2 hB'C_xy_ne ((hBB'_xy_const p hp1).trans hB'_xy.symm)
            · by_cases hiN : ival < N
              · have hi_ge2 : 2 ≤ ival := by omega
                have hs_a := hW₁_seg_W₂ ival hiLt hi_ge2
                have hm1 : (ival + 1) % W₁.length = ival + 1 := by
                  rw [hW₁_len]; exact Nat.mod_eq_of_lt (by omega)
                have hs_b : segment ℝ (W₁[(ival + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos))
                      (W₁[(ival + 2) % W₁.length]'(Nat.mod_lt _ hW₁_pos)) =
                    segment ℝ (W₂[(ival - 1 + 1) % W₂.length]'(Nat.mod_lt _ hW₂_pos))
                      (W₂[(ival - 1 + 2) % W₂.length]'(Nat.mod_lt _ hW₂_pos)) := by
                  have h1 : W₁[(ival + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos) = W₁[ival + 1]'(by omega) :=
                    hGetEq _ _ hm1
                  have h2 : W₁[(ival + 2) % W₁.length]'(Nat.mod_lt _ hW₁_pos) =
                      W₁[(ival + 1 + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos) := by
                    apply hGetEq; rfl
                  rw [h1, h2, hW₁_seg_W₂ (ival + 1) (by omega) (by omega)]
                  have hm_w2 : (ival - 1 + 1) % W₂.length = ival + 1 - 1 := by
                    rw [hW₂_lenN, show ival - 1 + 1 = ival by omega, show ival + 1 - 1 = ival by omega]
                    exact Nat.mod_eq_of_lt hiN
                  have hv0 : W₂[ival + 1 - 1]'(by omega) =
                      W₂[(ival - 1 + 1) % W₂.length]'(Nat.mod_lt _ hW₂_pos) := hGetEq _ _ hm_w2.symm
                  have hv1 : W₂[(ival + 1 - 1 + 1) % W₂.length]'(Nat.mod_lt _ hW₂_pos) =
                      W₂[(ival - 1 + 2) % W₂.length]'(Nat.mod_lt _ hW₂_pos) := by
                    apply hGetEq; congr 1; omega
                  rw [hv0, hv1]
                rw [hs_a] at hp1; rw [hs_b] at hp2
                have hp_eq := Set.mem_singleton_iff.mp (hSegW₂.2.2.1 ⟨ival - 1, by omega⟩ ⟨hp1, hp2⟩)
                rw [hp_eq, ← hW₁_next_ge2 ival hiLt hi_ge2]
              · have hi_eq : ival = N := by omega
                have hs_a : segment ℝ (W₁[ival]'hiLt) (W₁[(ival + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos)) =
                    segment ℝ (W₀[N - 1]'(by omega)) (W₀[(N - 1 + 1) % W₀.length]'(Nat.mod_lt _ hW₀_pos)) := by
                  rw [hW₁_seg_W₂ ival hiLt (by omega)]
                  have h1 : W₂[ival - 1]'(by omega) = W₂[N - 1]'(by omega) := by
                    apply hGetEq; omega
                  have h2 : W₂[(ival - 1 + 1) % W₂.length]'(Nat.mod_lt _ hW₂_pos) =
                      W₂[(N - 1 + 1) % W₂.length]'(Nat.mod_lt _ hW₂_pos) := by
                    apply hGetEq; rw [hi_eq]
                  rw [h1, h2, hW₂_seg_W₀ (N - 1) (by omega) (by omega) (by omega)]
                have hs_b : segment ℝ (W₁[(ival + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos))
                      (W₁[(ival + 2) % W₁.length]'(Nat.mod_lt _ hW₁_pos)) =
                    segment ℝ (W₀[(N - 1 + 1) % W₀.length]'(Nat.mod_lt _ hW₀_pos))
                      (W₀[(N - 1 + 2) % W₀.length]'(Nat.mod_lt _ hW₀_pos)) := by
                  have hm1 : (ival + 1) % W₁.length = 0 := by rw [hi_eq, hW₁_len, Nat.mod_self]
                  have hm2 : (ival + 2) % W₁.length = 1 := by
                    rw [hi_eq, hW₁_len, show N + 2 = 1 + (N + 1) by omega, Nat.add_mod_right]
                    exact Nat.mod_eq_of_lt (by omega)
                  have hw0_0 : (N - 1 + 1) % W₀.length = 0 := by
                    rw [hW₀_lenN, show N - 1 + 1 = N by omega, Nat.mod_self]
                  have hw0_1 : (N - 1 + 2) % W₀.length = 1 := by
                    rw [hW₀_lenN, show N - 1 + 2 = 1 + N by omega, Nat.add_mod_right]
                    exact Nat.mod_eq_of_lt (by omega)
                  have hv1 : W₁[(ival + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos) = A := by
                    calc W₁[(ival + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos) = W₁[0]'hW₁_pos := hGetEq _ _ hm1
                      _ = A := rfl
                  have hv2 : W₁[(ival + 2) % W₁.length]'(Nat.mod_lt _ hW₁_pos) = B := by
                    calc W₁[(ival + 2) % W₁.length]'(Nat.mod_lt _ hW₁_pos) = W₁[1]'(by omega) := hGetEq _ _ hm2
                      _ = B := rfl
                  have hv3 : W₀[(N - 1 + 1) % W₀.length]'(Nat.mod_lt _ hW₀_pos) = A := by
                    calc W₀[(N - 1 + 1) % W₀.length]'(Nat.mod_lt _ hW₀_pos) = W₀[0]'hW₀_pos := hGetEq _ _ hw0_0
                      _ = A := by simp [hW₀_eq]
                  have hv4 : W₀[(N - 1 + 2) % W₀.length]'(Nat.mod_lt _ hW₀_pos) = B := by
                    calc W₀[(N - 1 + 2) % W₀.length]'(Nat.mod_lt _ hW₀_pos) = W₀[1]'(by omega) := hGetEq _ _ hw0_1
                      _ = B := by simp [hW₀_eq]
                  rw [hv1, hv2, hv3, hv4]
                rw [hs_a] at hp1; rw [hs_b] at hp2
                have hp_eq := Set.mem_singleton_iff.mp (hSegW₀.2.2.1 ⟨N - 1, by omega⟩ ⟨hp1, hp2⟩)
                have hm1 : (ival + 1) % W₁.length = 0 := by rw [hi_eq, hW₁_len, Nat.mod_self]
                have hw0_0 : (N - 1 + 1) % W₀.length = 0 := by
                  rw [hW₀_lenN, show N - 1 + 1 = N by omega, Nat.mod_self]
                rw [hp_eq]
                calc W₀[(N - 1 + 1) % W₀.length]'(Nat.mod_lt _ hW₀_pos)
                    = W₀[0]'hW₀_pos := hGetEq _ _ hw0_0
                  _ = A := by simp [hW₀_eq]
                  _ = W₁[0]'hW₁_pos := rfl
                  _ = W₁[(ival + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos) := hGetEq _ _ hm1.symm
        · have hOrdDisj : ∀ (i j : Fin W₁.length),
              i.val < j.val →
              (i.val + 1) % W₁.length ≠ j.val →
              (j.val + 1) % W₁.length ≠ i.val →
              Disjoint
                (segment ℝ (W₁[i.val]'i.isLt)
                  (W₁[(i.val + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos)))
                (segment ℝ (W₁[j.val]'j.isLt)
                  (W₁[(j.val + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos))) := by
            rintro ⟨ival, hiLt⟩ ⟨jval, hjLt⟩ hij hi1j hj1i
            dsimp only at hij hi1j hj1i ⊢
            have hij2 : ival + 2 ≤ jval := by
              have hm : (ival + 1) % W₁.length = ival + 1 := by
                rw [hW₁_len]; exact Nat.mod_eq_of_lt (by omega)
              rw [hm] at hi1j; omega
            by_cases hi0 : ival = 0
            · have hs_i : segment ℝ (W₁[ival]'hiLt) (W₁[(ival + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos)) =
                  segment ℝ A B := by
                have h1 : W₁[ival]'hiLt = W₁[0]'hW₁_pos := hGetEq _ _ hi0
                have h2 : W₁[(ival + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos) =
                    W₁[(0 + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos) := by apply hGetEq; rw [hi0]
                rw [h1, h2, hW₁_seg0 hW₁_pos]
              by_cases hj2 : jval = 2
              · have hs_j : segment ℝ (W₁[jval]'hjLt) (W₁[(jval + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos)) =
                    segment ℝ B' C := by
                  have h1 : W₁[jval]'hjLt = W₁[2]'(by omega) := hGetEq _ _ hj2
                  have h2 : W₁[(jval + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos) =
                      W₁[(2 + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos) := by apply hGetEq; rw [hj2]
                  rw [h1, h2, hW₁_seg2 (by omega)]
                rw [hs_i, hs_j, Set.disjoint_left]
                intro p hpAB hpB'C
                have hxy1 := (hSegProjXY hpAB).1
                have hxy2 := (hSegProjXY hpB'C).1
                rw [hA_xy, hB_xy] at hxy1
                rw [hB'_xy, hC_xy] at hxy2
                have hxy_eq : projXY p = projXY (V₀[i₀.val]'hi₀_lt) :=
                  Set.mem_singleton_iff.mp (hAdjXY ⟨hxy1, hxy2⟩)
                have hpB : p = B := (hSegProjXY hpAB).2.1 hAB_xy_ne (hxy_eq.trans hB_xy.symm)
                have hpB' : p = B' := (hSegProjXY hpB'C).2.2 hB'C_xy_ne (hxy_eq.trans hB'_xy.symm)
                exact hBB'_ne (hpB.symm.trans hpB')
              · have hj_ge3 : 3 ≤ jval := by omega
                have hj_ltN : jval < N := by
                  by_contra hge
                  have heqN : jval = N := by omega
                  rw [heqN, hi0, hW₁_len, Nat.mod_self] at hj1i
                  exact hj1i rfl
                have hs_i0 : segment ℝ A B =
                    segment ℝ (W₀[0]'hW₀_pos) (W₀[(0 + 1) % W₀.length]'(Nat.mod_lt _ hW₀_pos)) := by
                  have hm : (0 + 1) % W₀.length = 1 := by rw [hW₀_lenN]; exact Nat.mod_eq_of_lt (by omega)
                  have hv0 : W₀[0]'hW₀_pos = A := by simp [hW₀_eq]
                  have hv1 : W₀[(0 + 1) % W₀.length]'(Nat.mod_lt _ hW₀_pos) = B := by
                    calc W₀[(0 + 1) % W₀.length]'(Nat.mod_lt _ hW₀_pos) = W₀[1]'(by omega) := hGetEq _ _ hm
                      _ = B := by simp [hW₀_eq]
                  rw [hv0, hv1]
                rw [hs_i, hs_i0, hW₁_seg_W₂ jval hjLt (by omega),
                  hW₂_seg_W₀ (jval - 1) (by omega) (by omega) (by omega)]
                apply hSegW₀.2.2.2 ⟨0, hW₀_pos⟩ ⟨jval - 1, by omega⟩
                · dsimp only; omega
                · dsimp only; rw [hW₀_lenN, Nat.mod_eq_of_lt (by omega)]; omega
                · dsimp only; rw [hW₀_lenN, show jval - 1 + 1 = jval by omega, Nat.mod_eq_of_lt hj_ltN]
                  omega
            · by_cases hi1 : ival = 1
              · have hs_i : segment ℝ (W₁[ival]'hiLt) (W₁[(ival + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos)) =
                    segment ℝ B B' := by
                  have h1 : W₁[ival]'hiLt = W₁[1]'(by omega) := hGetEq _ _ hi1
                  have h2 : W₁[(ival + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos) =
                      W₁[(1 + 1) % W₁.length]'(Nat.mod_lt _ hW₁_pos) := by apply hGetEq; rw [hi1]
                  rw [h1, h2, hW₁_seg1 (by omega)]
                have hj_ge3 : 3 ≤ jval := by omega
                rw [hs_i, hW₁_seg_W₂ jval hjLt (by omega),
                  hW₂_seg_W₀ (jval - 1) (by omega) (by omega) (by omega), Set.disjoint_left]
                intro p hpBB' hpW₀
                let k : ℕ := jval - 1
                have hk_ge2 : 2 ≤ k := by omega
                have hk_ltN : k < N := by omega
                let e : ℕ := (r_rot + k) % N
                have he_ltN : e < N := Nat.mod_lt _ hN_pos
                have he_ne_i0 : e ≠ i₀.val := by
                  intro heq
                  have := hRotInj k 1 hk_ltN (by omega) (heq.trans hr1.symm)
                  omega
                have he_ne_r : e ≠ r_rot := by
                  intro heq
                  have := hRotInj k 0 hk_ltN hN_pos (heq.trans hr0.symm)
                  omega
                have hxy_seg : projXY p ∈ segment ℝ (projXY (V₀[e]'he_ltN))
                    (projXY (V₀[(e + 1) % N]'(Nat.mod_lt _ hN_pos))) := by
                  have h1 := (hSegProjXY hpW₀).1
                  have hU₀_pos : 0 < U₀.length := by rw [hWithZ_len]; exact hN_pos
                  have hw0 : projXY (W₀[k]'(by omega)) = projXY (V₀[e]'he_ltN) := by
                    rw [hW₀_get k (by omega)]
                    have hu : U₀[(r_rot + k) % U₀.length]'(Nat.mod_lt _ hU₀_pos) =
                        U₀[e]'(by rw [hWithZ_len]; exact he_ltN) := by
                      apply hGetEq; rw [hWithZ_len]
                    rw [hu]; exact hWithZ_xy z e _ he_ltN
                  have hw1 : projXY (W₀[(k + 1) % W₀.length]'(Nat.mod_lt _ hW₀_pos)) =
                      projXY (V₀[(e + 1) % N]'(Nat.mod_lt _ hN_pos)) := by
                    rw [hW₀_get _ (Nat.mod_lt _ hW₀_pos)]
                    have hu : U₀[(r_rot + (k + 1) % W₀.length) % U₀.length]'(Nat.mod_lt _ hU₀_pos) =
                        U₀[(e + 1) % N]'(by rw [hWithZ_len]; exact Nat.mod_lt _ hN_pos) := by
                      apply hGetEq
                      rw [hW₀_lenN, hWithZ_len, ← hRotSucc k hk_ltN]
                    rw [hu]; exact hWithZ_xy z ((e + 1) % N) _ (Nat.mod_lt _ hN_pos)
                  rwa [hw0, hw1] at h1
                exact hNonIncXY ⟨e, he_ltN⟩ he_ne_i0 he_ne_r (projXY p) hxy_seg (hBB'_xy_const p hpBB')
              · have hi_ge2 : 2 ≤ ival := by omega
                have hj_ge2 : 2 ≤ jval := by omega
                rw [hW₁_seg_W₂ ival hiLt hi_ge2, hW₁_seg_W₂ jval hjLt hj_ge2]
                apply hSegW₂.2.2.2 ⟨ival - 1, by omega⟩ ⟨jval - 1, by omega⟩
                · dsimp only; omega
                · dsimp only
                  rw [hW₂_lenN, show ival - 1 + 1 = ival by omega, Nat.mod_eq_of_lt (by omega)]
                  omega
                · dsimp only
                  rw [hW₂_lenN, hMod2n hN_pos (jval - 1 + 1) (by omega)]
                  split_ifs <;> omega
          intro i j hij hi1j hj1i
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · exact hOrdDisj i j hlt hi1j hj1i
          · exact (hOrdDisj j i hgt hj1i hi1j).symm
      have hSimpW₁ : IsSimplePoly W₁ := (hSegIffSimp W₁ (by omega)).mpr hSegW₁
      have hU_pos : ∀ lam : ℝ, 0 < (U lam).length := fun lam => by rw [hU_len]; exact hN_pos
      have hU₀_pos : 0 < U₀.length := by rw [hWithZ_len]; exact hN_pos
      have hU₂_pos : 0 < U₂.length := by rw [hWithZ_len]; exact hN_pos
      
      have hTri1 : plPolyImage W₀ ∩ convexHull ℝ ({B, B', C} : Set R3) = segment ℝ B C := by
        rw [hImgEqEdge W₀ (by omega), hEdgeRot U₀ (hWithZ_len z) hSimpU₀]
        apply Set.Subset.antisymm
        · intro p ⟨hpEdge, hpHull⟩
          have hset : ({B, B', C} : Set R3) = insert C {B, B'} := by
            ext x; simp [or_comm, or_left_comm]
          rw [hset, ← convexJoin_singleton_segment, convexJoin_comm] at hpHull
          rcases mem_convexJoin.mp hpHull with ⟨x, hxBB', y, hyC, hp_xy⟩
          rw [Set.mem_singleton_iff] at hyC; rw [hyC] at hp_xy
          rw [segment_eq_image] at hxBB'
          rcases hxBB' with ⟨lam, hlam, rfl⟩
          have hUx : (U lam)[i₀.val]'(by rw [hU_len]; exact hi₀_lt) = (1 - lam) • B + lam • B' := by
            rw [hB_eq, hB'_eq]
            ext c
            fin_cases c <;> simp [U, U₀, U₂, withZ, BraidClosure.mkR3] <;> ring
          have hUC : (U lam)[(i₀.val + 1) % (U lam).length]'(Nat.mod_lt _ (hU_pos lam)) = C := by
            have heq : (U lam)[(i₀.val + 1) % (U lam).length]'(Nat.mod_lt _ (hU_pos lam)) =
                (U lam)[(i₀.val + 1) % N]'(by rw [hU_len]; exact Nat.mod_lt _ hN_pos) := by
              apply hGetEq; rw [hU_len]
            rw [heq, hC_eq]
            have hzC : (1 - lam) * z ((i₀.val + 1) % N) + lam * z' ((i₀.val + 1) % N) =
                z ((i₀.val + 1) % N) := by
              rw [hAgree _ (Nat.mod_lt _ hN_pos) hi01_ne_i0]; ring
            simp [U, U₀, withZ, hzC]
          have hp_Ulam_i0 : p ∈ segment ℝ ((U lam)[i₀.val]'(by rw [hU_len]; exact hi₀_lt))
              ((U lam)[(i₀.val + 1) % (U lam).length]'(Nat.mod_lt _ (hU_pos lam))) := by
            rwa [hUx, hUC]
          rcases Set.mem_iUnion.mp hpEdge with ⟨⟨eval, heLt⟩, hp_e⟩
          dsimp only at hp_e
          have heN : eval < N := by rw [← hWithZ_len z]; exact heLt
          by_cases he_i0 : eval = i₀.val
          · have hv0 : U₀[eval]'heLt = B := by rw [hB_eq]; exact hGetEq _ _ he_i0
            have hv1 : U₀[(eval + 1) % U₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt heLt)) = C := by
              rw [hC_eq]; apply hGetEq; rw [he_i0, hWithZ_len]
            rwa [hv0, hv1] at hp_e
          · by_cases he_r : eval = r_rot
            · have hv0 : U₀[eval]'heLt = A := by rw [hA_eq]; exact hGetEq _ _ he_r
              have hv1 : U₀[(eval + 1) % U₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt heLt)) = B := by
                rw [hB_eq]; apply hGetEq; rw [he_r, hWithZ_len, hr1]
              rw [hv0, hv1] at hp_e
              have hxy1 := (hSegProjXY hp_e).1
              have hxy2 := (hSegProjXY hp_xy).1
              have hx_xy : projXY ((1 - lam) • B + lam • B') = projXY (V₀[i₀.val]'hi₀_lt) :=
                hBB'_xy_const _ (by rw [segment_eq_image]; exact ⟨lam, hlam, rfl⟩)
              rw [hA_xy, hB_xy] at hxy1
              rw [hx_xy, hC_xy] at hxy2
              have hxy_eq : projXY p = projXY (V₀[i₀.val]'hi₀_lt) :=
                Set.mem_singleton_iff.mp (hAdjXY ⟨hxy1, hxy2⟩)
              have hpB : p = B := (hSegProjXY hp_e).2.1 hAB_xy_ne (hxy_eq.trans hB_xy.symm)
              rw [hpB]; exact left_mem_segment ℝ B C
            · have he1_ne_i0 : (eval + 1) % N ≠ i₀.val := by
                intro heq
                apply he_r
                rw [hMod2n hN_pos (eval + 1) (by omega)] at heq
                dsimp only [r_rot]
                rw [hMod2n hN_pos (i₀.val + N - 1) (by omega)]
                split_ifs at heq ⊢ <;> omega
              have hUe0 : (U lam)[eval]'(by rw [hU_len]; exact heN) = U₀[eval]'heLt := by
                have hze : (1 - lam) * z eval + lam * z' eval = z eval := by
                  rw [hAgree eval heN he_i0]; ring
                simp [U, U₀, withZ, hze]
              have hUe1 : (U lam)[(eval + 1) % (U lam).length]'(Nat.mod_lt _ (hU_pos lam)) =
                  U₀[(eval + 1) % U₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt heLt)) := by
                have hze1 : (1 - lam) * z ((eval + 1) % N) + lam * z' ((eval + 1) % N) =
                    z ((eval + 1) % N) := by
                  rw [hAgree _ (Nat.mod_lt _ hN_pos) he1_ne_i0]; ring
                have hu1 : (U lam)[(eval + 1) % (U lam).length]'(Nat.mod_lt _ (hU_pos lam)) =
                    (U lam)[(eval + 1) % N]'(by rw [hU_len]; exact Nat.mod_lt _ hN_pos) := by
                  apply hGetEq; rw [hU_len]
                have hu0 : U₀[(eval + 1) % U₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt heLt)) =
                    U₀[(eval + 1) % N]'(by rw [hWithZ_len]; exact Nat.mod_lt _ hN_pos) := by
                  apply hGetEq; rw [hWithZ_len]
                rw [hu1, hu0]
                simp [U, U₀, withZ, hze1]
              have hp_Ulam_e : p ∈ segment ℝ ((U lam)[eval]'(by rw [hU_len]; exact heN))
                  ((U lam)[(eval + 1) % (U lam).length]'(Nat.mod_lt _ (hU_pos lam))) := by
                rwa [hUe0, hUe1]
              have hSegL := hSegU lam hlam
              by_cases he_next : eval = (i₀.val + 1) % N
              · have hs_adj : segment ℝ ((U lam)[eval]'(by rw [hU_len]; exact heN))
                      ((U lam)[(eval + 1) % (U lam).length]'(Nat.mod_lt _ (hU_pos lam))) =
                    segment ℝ ((U lam)[(i₀.val + 1) % (U lam).length]'(Nat.mod_lt _ (hU_pos lam)))
                      ((U lam)[(i₀.val + 2) % (U lam).length]'(Nat.mod_lt _ (hU_pos lam))) := by
                  have h1 : (U lam)[eval]'(by rw [hU_len]; exact heN) =
                      (U lam)[(i₀.val + 1) % (U lam).length]'(Nat.mod_lt _ (hU_pos lam)) := by
                    apply hGetEq; rw [hU_len, he_next]
                  have h2 : (U lam)[(eval + 1) % (U lam).length]'(Nat.mod_lt _ (hU_pos lam)) =
                      (U lam)[(i₀.val + 2) % (U lam).length]'(Nat.mod_lt _ (hU_pos lam)) := by
                    apply hGetEq; rw [hU_len, he_next, Nat.mod_add_mod]
                  rw [h1, h2]
                rw [hs_adj] at hp_Ulam_e
                have hpC : p = C := by
                  have hp_eq := Set.mem_singleton_iff.mp
                    (hSegL.2.2.1 ⟨i₀.val, by rw [hU_len]; exact hi₀_lt⟩ ⟨hp_Ulam_i0, hp_Ulam_e⟩)
                  exact hp_eq.trans hUC
                rw [hpC]; exact right_mem_segment ℝ B C
              · exfalso
                have hdisj := hSegL.2.2.2 ⟨i₀.val, by rw [hU_len]; exact hi₀_lt⟩
                  ⟨eval, by rw [hU_len]; exact heN⟩
                  (Ne.symm he_i0)
                  (by dsimp only; rw [hU_len]; exact Ne.symm he_next)
                  (by dsimp only; rw [hU_len]; exact he1_ne_i0)
                exact Set.disjoint_left.mp hdisj hp_Ulam_i0 hp_Ulam_e
        · intro p hpBC
          refine ⟨?_, segment_subset_convexHull (by simp) (by simp) hpBC⟩
          refine Set.mem_iUnion.mpr ⟨⟨i₀.val, by rw [hWithZ_len]; exact hi₀_lt⟩, ?_⟩
          have hv1 : U₀[(i₀.val + 1) % U₀.length]'(Nat.mod_lt _ hU₀_pos) = C := by
            rw [hC_eq]; apply hGetEq; rw [hWithZ_len]
          rwa [← hB_eq, hv1]
      
      have hTri2 : plPolyImage W₂ ∩ convexHull ℝ ({A, B, B'} : Set R3) = segment ℝ A B' := by
        rw [hImgEqEdge W₂ (by omega), hEdgeRot U₂ (hWithZ_len z') hSimpU₂]
        apply Set.Subset.antisymm
        · intro p ⟨hpEdge, hpHull⟩
          rw [← convexJoin_singleton_segment] at hpHull
          rcases mem_convexJoin.mp hpHull with ⟨x, hxA, y, hyBB', hp_xy⟩
          rw [Set.mem_singleton_iff] at hxA; rw [hxA] at hp_xy
          rw [segment_eq_image] at hyBB'
          rcases hyBB' with ⟨lam, hlam, rfl⟩
          have hUA : (U lam)[r_rot]'(by rw [hU_len]; exact hr_lt) = A := by
            rw [hA_eq]
            have hzA : (1 - lam) * z r_rot + lam * z' r_rot = z r_rot := by
              rw [hAgree r_rot hr_lt hr_ne_i0]; ring
            simp [U, U₀, withZ, hzA]
          have hUy : (U lam)[(r_rot + 1) % (U lam).length]'(Nat.mod_lt _ (hU_pos lam)) =
              (1 - lam) • B + lam • B' := by
            have heq : (U lam)[(r_rot + 1) % (U lam).length]'(Nat.mod_lt _ (hU_pos lam)) =
                (U lam)[i₀.val]'(by rw [hU_len]; exact hi₀_lt) := by
              apply hGetEq; rw [hU_len, hr1]
            rw [heq, hB_eq, hB'_eq]
            ext c
            fin_cases c <;> simp [U, U₀, U₂, withZ, BraidClosure.mkR3] <;> ring
          have hp_Ulam_r : p ∈ segment ℝ ((U lam)[r_rot]'(by rw [hU_len]; exact hr_lt))
              ((U lam)[(r_rot + 1) % (U lam).length]'(Nat.mod_lt _ (hU_pos lam))) := by
            rwa [hUA, hUy]
          rcases Set.mem_iUnion.mp hpEdge with ⟨⟨eval, heLt⟩, hp_e⟩
          dsimp only at hp_e
          have heN : eval < N := by rw [← hWithZ_len z']; exact heLt
          by_cases he_r : eval = r_rot
          · have hv0 : U₂[eval]'heLt = A := by
              rw [hA_eq, ← hU₀_U₂_ne r_rot _ (by rw [hWithZ_len]; exact hr_lt) hr_ne_i0]
              exact hGetEq _ _ he_r
            have hv1 : U₂[(eval + 1) % U₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt heLt)) = B' := by
              rw [hB'_eq]; apply hGetEq; rw [he_r, hWithZ_len, hr1]
            rwa [hv0, hv1] at hp_e
          · by_cases he_i0 : eval = i₀.val
            · have hv0 : U₂[eval]'heLt = B' := by rw [hB'_eq]; exact hGetEq _ _ he_i0
              have hv1 : U₂[(eval + 1) % U₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt heLt)) = C := by
                rw [hC_eq, ← hU₀_U₂_ne ((i₀.val + 1) % N) _ (by rw [hWithZ_len]; exact Nat.mod_lt _ hN_pos) hi01_ne_i0]
                apply hGetEq; rw [he_i0, hWithZ_len]
              rw [hv0, hv1] at hp_e
              have hxy1 := (hSegProjXY hp_xy).1
              have hxy2 := (hSegProjXY hp_e).1
              have hy_xy : projXY ((1 - lam) • B + lam • B') = projXY (V₀[i₀.val]'hi₀_lt) :=
                hBB'_xy_const _ (by rw [segment_eq_image]; exact ⟨lam, hlam, rfl⟩)
              rw [hA_xy, hy_xy] at hxy1
              rw [hB'_xy, hC_xy] at hxy2
              have hxy_eq : projXY p = projXY (V₀[i₀.val]'hi₀_lt) :=
                Set.mem_singleton_iff.mp (hAdjXY ⟨hxy1, hxy2⟩)
              have hpB' : p = B' := (hSegProjXY hp_e).2.2 hB'C_xy_ne (hxy_eq.trans hB'_xy.symm)
              rw [hpB']; exact right_mem_segment ℝ A B'
            · have he1_ne_i0 : (eval + 1) % N ≠ i₀.val := by
                intro heq
                apply he_r
                rw [hMod2n hN_pos (eval + 1) (by omega)] at heq
                dsimp only [r_rot]
                rw [hMod2n hN_pos (i₀.val + N - 1) (by omega)]
                split_ifs at heq ⊢ <;> omega
              have hUe0 : (U lam)[eval]'(by rw [hU_len]; exact heN) = U₂[eval]'heLt := by
                have hze : (1 - lam) * z eval + lam * z' eval = z' eval := by
                  rw [hAgree eval heN he_i0]; ring
                simp [U, U₂, withZ, hze]
              have hUe1 : (U lam)[(eval + 1) % (U lam).length]'(Nat.mod_lt _ (hU_pos lam)) =
                  U₂[(eval + 1) % U₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt heLt)) := by
                have hze1 : (1 - lam) * z ((eval + 1) % N) + lam * z' ((eval + 1) % N) =
                    z' ((eval + 1) % N) := by
                  rw [hAgree _ (Nat.mod_lt _ hN_pos) he1_ne_i0]; ring
                have hu1 : (U lam)[(eval + 1) % (U lam).length]'(Nat.mod_lt _ (hU_pos lam)) =
                    (U lam)[(eval + 1) % N]'(by rw [hU_len]; exact Nat.mod_lt _ hN_pos) := by
                  apply hGetEq; rw [hU_len]
                have hu2 : U₂[(eval + 1) % U₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt heLt)) =
                    U₂[(eval + 1) % N]'(by rw [hWithZ_len]; exact Nat.mod_lt _ hN_pos) := by
                  apply hGetEq; rw [hWithZ_len]
                rw [hu1, hu2]
                simp [U, U₂, withZ, hze1]
              have hp_Ulam_e : p ∈ segment ℝ ((U lam)[eval]'(by rw [hU_len]; exact heN))
                  ((U lam)[(eval + 1) % (U lam).length]'(Nat.mod_lt _ (hU_pos lam))) := by
                rwa [hUe0, hUe1]
              have hSegL := hSegU lam hlam
              by_cases he_prev : (eval + 1) % N = r_rot
              · have hs_adj : segment ℝ ((U lam)[r_rot]'(by rw [hU_len]; exact hr_lt))
                      ((U lam)[(r_rot + 1) % (U lam).length]'(Nat.mod_lt _ (hU_pos lam))) =
                    segment ℝ ((U lam)[(eval + 1) % (U lam).length]'(Nat.mod_lt _ (hU_pos lam)))
                      ((U lam)[(eval + 2) % (U lam).length]'(Nat.mod_lt _ (hU_pos lam))) := by
                  have h1 : (U lam)[r_rot]'(by rw [hU_len]; exact hr_lt) =
                      (U lam)[(eval + 1) % (U lam).length]'(Nat.mod_lt _ (hU_pos lam)) := by
                    apply hGetEq; rw [hU_len, he_prev]
                  have h2 : (U lam)[(r_rot + 1) % (U lam).length]'(Nat.mod_lt _ (hU_pos lam)) =
                      (U lam)[(eval + 2) % (U lam).length]'(Nat.mod_lt _ (hU_pos lam)) := by
                    apply hGetEq; rw [hU_len, ← he_prev, Nat.mod_add_mod]
                  rw [h1, h2]
                rw [hs_adj] at hp_Ulam_r
                have hpA : p = A := by
                  have hp_eq := Set.mem_singleton_iff.mp
                    (hSegL.2.2.1 ⟨eval, by rw [hU_len]; exact heN⟩ ⟨hp_Ulam_e, hp_Ulam_r⟩)
                  have huA : (U lam)[(eval + 1) % (U lam).length]'(Nat.mod_lt _ (hU_pos lam)) =
                      (U lam)[r_rot]'(by rw [hU_len]; exact hr_lt) := by
                    apply hGetEq; rw [hU_len, he_prev]
                  exact hp_eq.trans (huA.trans hUA)
                rw [hpA]; exact left_mem_segment ℝ A B'
              · exfalso
                have hdisj := hSegL.2.2.2 ⟨eval, by rw [hU_len]; exact heN⟩
                  ⟨r_rot, by rw [hU_len]; exact hr_lt⟩
                  he_r
                  (by dsimp only; rw [hU_len]; exact he_prev)
                  (by dsimp only; rw [hU_len, hr1]; exact Ne.symm he_i0)
                exact Set.disjoint_left.mp hdisj hp_Ulam_e hp_Ulam_r
        · intro p hpAB'
          refine ⟨?_, segment_subset_convexHull (by simp) (by simp) hpAB'⟩
          refine Set.mem_iUnion.mpr ⟨⟨r_rot, by rw [hWithZ_len]; exact hr_lt⟩, ?_⟩
          have hv0 : U₂[r_rot]'(by rw [hWithZ_len]; exact hr_lt) = A := by
            rw [hA_eq]; exact hU₀_U₂_ne r_rot _ _ hr_ne_i0
          have hv1 : U₂[(r_rot + 1) % U₂.length]'(Nat.mod_lt _ hU₂_pos) = B' := by
            rw [hB'_eq]; apply hGetEq; rw [hWithZ_len, hr1]
          rwa [hv0, hv1]
      have hStep1 : PLDeltaStep W₀ W₁ :=
        ⟨hSimpW₀, hSimpW₁, Or.inr (Or.inr (Or.inl ⟨[A], B, B', C, R, hW₀_eq, rfl, hNonCol1, hTri1⟩))⟩
      have hStep2 : PLDeltaStep W₂ W₁ :=
        ⟨hSimpW₂, hSimpW₁, Or.inr (Or.inr (Or.inl ⟨[], A, B, B', C :: R, hW₂_eq, rfl, hNonCol2, hTri2⟩))⟩
      exact Relation.EqvGen.trans _ _ _ hEqv_U₀_W₀
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hStep1)
          (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hStep2))
            (Relation.EqvGen.symm _ _ hEqv_U₂_W₂)))
  clear hImgEqEdge hSegIffSimp hCycRot hSegProjXY hLocXY
  
  let IsOverVertIdx : ℕ → Prop := fun i =>
    ∃ r : Fin 11,
      let c := mirrorConwayDiagram[r.val]'r.isLt
      let m_r := ((Int.floor (τ_P (crossingOverIn c : ℤ))) % (N : ℤ)).toNat
      i = m_r ∨ i = (m_r + 1) % N
  let hybridZ : (ℕ → ℝ) → (ℕ → ℝ) → ℕ → ℕ → ℝ := fun zA zB k j =>
    if j < k then zB j else zA j
  let z₀ : ℕ → ℝ := fun i => if h : i < N then projZ (V₀[i]'h) else 0
  have hz₀_withZ : withZ z₀ = V₀ := by
    apply List.ext_getElem (hWithZ_len z₀)
    intro i hi1 hi2
    have hfn : (withZ z₀)[i]'hi1 = BraidClosure.mkR3 ((V₀[i]'hi2) 0) ((V₀[i]'hi2) 1) (z₀ i) := by
      simp [withZ]
    rw [hfn]
    have hiN : i < N := hi2
    have hz₀_i : z₀ i = (V₀[i]'hi2) 2 := by simp [z₀, hiN, projZ]
    rw [hz₀_i]
    ext c
    fin_cases c <;> simp [BraidClosure.mkR3]
  have hValid₀ : ValidCrossZ z₀ := by
    intro r
    dsimp only
    rw [hz₀_withZ]
    have hrD : r.val < mirrorConwayDiagram.length := r.isLt
    exact (hProj₀.2.2.2.2.2.2.2.2.2 ⟨r.val, hrD⟩).2.1
  let S_norm : ℝ := (V₀.map (fun v : R3 => ‖v‖)).sum
  let M_hi : ℝ := 1 + S_norm
  have hListNonneg : ∀ x ∈ V₀.map (fun v : R3 => ‖v‖), (0 : ℝ) ≤ x := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨v, -, rfl⟩
    exact norm_nonneg v
  have hS_nonneg : 0 ≤ S_norm := List.sum_nonneg hListNonneg
  have hM_neg_lt_one : -M_hi < 1 := by dsimp only [M_hi]; linarith
  have hM_lt_z₀ : ∀ i : ℕ, i < N → -M_hi < z₀ i := by
    intro i hi
    have hz_eq : z₀ i = (V₀[i]'hi) 2 := by simp [z₀, hi, projZ]
    have hcoord : |(V₀[i]'hi) 2| ≤ ‖V₀[i]'hi‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (V₀[i]'hi) 2
    have hv_le : ‖V₀[i]'hi‖ ≤ S_norm :=
      List.single_le_sum hListNonneg ‖V₀[i]'hi‖ (List.mem_map.mpr ⟨V₀[i]'hi, List.getElem_mem _, rfl⟩)
    have hneg_le : -‖V₀[i]'hi‖ ≤ (V₀[i]'hi) 2 := neg_le_of_abs_le hcoord
    rw [hz_eq]; dsimp only [M_hi]; linarith
  have hGapIter : ∀ (k : ℤ) (d : ℕ), Int.floor (τ_P k) + 8 * (d : ℤ) ≤ Int.floor (τ_P (k + (d : ℤ))) := by
    intro k d
    induction d with
    | zero => simp
    | succ d ih =>
      have hg := hGap (k + (d : ℤ))
      have hidx : k + ((d + 1 : ℕ) : ℤ) = (k + (d : ℤ)) + 1 := by omega
      rw [hidx]
      omega
  have hFloorPer22 : ∀ k : ℤ, Int.floor (τ_P (k + 22)) = Int.floor (τ_P k) + (N : ℤ) := by
    intro k
    have h1 : τ_P (k + 22) = τ_P k + ((N : ℤ) : ℝ) := by
      simpa [mirrorConwayDiagram] using hProj₀.2.2.2.2.2.1 k
    rw [h1, Int.floor_add_intCast]
  have hDiagDisj : ∀ (r r' : Fin 11),
      let a := (mirrorConwayDiagram[r.val]'r.isLt).1
      let b := crossingOverIn (mirrorConwayDiagram[r'.val]'r'.isLt)
      1 ≤ a ∧ a ≤ 22 ∧ 1 ≤ b ∧ b ≤ 22 ∧ a ≠ b := by
    decide
  have hUnderNotOver : ∀ r : Fin 11,
      let c := mirrorConwayDiagram[r.val]'r.isLt
      let mu := ((Int.floor (τ_P (c.1 : ℤ))) % (N : ℤ)).toNat
      ¬ IsOverVertIdx mu ∧ ¬ IsOverVertIdx ((mu + 1) % N) := by
    intro r
    let a : ℕ := (mirrorConwayDiagram[r.val]'r.isLt).1
    let Ma : ℤ := Int.floor (τ_P (a : ℤ))
    let mu : ℕ := (Ma % (N : ℤ)).toNat
    have hDisjDelta : ∀ (δa δb : ℕ), δa ≤ 1 → δb ≤ 1 → ∀ r' : Fin 11,
        let b := crossingOverIn (mirrorConwayDiagram[r'.val]'r'.isLt)
        let Mb := Int.floor (τ_P (b : ℤ))
        let mb := (Mb % (N : ℤ)).toNat
        (mu + δa) % N ≠ (mb + δb) % N := by
      intro δa δb hδa hδb r' b Mb mb hEqMod
      have hdiag : 1 ≤ a ∧ a ≤ 22 ∧ 1 ≤ b ∧ b ≤ 22 ∧ a ≠ b := hDiagDisj r r'
      rcases hdiag with ⟨ha1, ha22, hb1, hb22, hab⟩
      have hmu_lt : mu < N := hModToNatLt hN_pos Ma
      have hmb_lt : mb < N := hModToNatLt hN_pos Mb
      have hmu_int : (mu : ℤ) = Ma % (N : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
      have hmb_int : (mb : ℤ) = Mb % (N : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
      let qa : ℤ := Ma / (N : ℤ)
      let qb : ℤ := Mb / (N : ℤ)
      have hMa_div : (N : ℤ) * qa + (mu : ℤ) = Ma := by
        rw [hmu_int]; exact Int.mul_ediv_add_emod Ma (N : ℤ)
      have hMb_div : (N : ℤ) * qb + (mb : ℤ) = Mb := by
        rw [hmb_int]; exact Int.mul_ediv_add_emod Mb (N : ℤ)
      have hModCong : ∃ s : ℤ, ((mb + δb : ℕ) : ℤ) - ((mu + δa : ℕ) : ℤ) = (N : ℤ) * s := by
        rw [hMod2n hN_pos (mu + δa) (by omega), hMod2n hN_pos (mb + δb) (by omega)] at hEqMod
        split_ifs at hEqMod with h1 h2 h3
        · exact ⟨0, by omega⟩
        · exact ⟨1, by ring_nf; omega⟩
        · exact ⟨-1, by ring_nf; omega⟩
        · exact ⟨0, by omega⟩
      obtain ⟨s, hs⟩ := hModCong
      let q : ℤ := qb - qa + s
      have hMult : (Mb - Ma) + ((δb : ℤ) - (δa : ℤ)) = (N : ℤ) * q := by
        dsimp only [q]
        have hs' : (mb : ℤ) + (δb : ℤ) - ((mu : ℤ) + (δa : ℤ)) = (N : ℤ) * s := by
          exact_mod_cast hs
        linarith
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have hg1 := hGapIter (a : ℤ) (b - a)
        have hidx1 : (a : ℤ) + ((b - a : ℕ) : ℤ) = (b : ℤ) := by omega
        rw [hidx1] at hg1
        have hg2 := hGapIter (b : ℤ) (a + 22 - b)
        have hidx2 : (b : ℤ) + ((a + 22 - b : ℕ) : ℤ) = (a : ℤ) + 22 := by omega
        rw [hidx2, hFloorPer22] at hg2
        have hd1 : 1 ≤ b - a := by omega
        have hd2 : 1 ≤ a + 22 - b := by omega
        have hMbMa_lo : 8 ≤ Mb - Ma := by dsimp only [Ma, Mb]; omega
        have hMbMa_hi : Mb - Ma ≤ (N : ℤ) - 8 := by dsimp only [Ma, Mb]; omega
        have hNq_lo : 7 ≤ (N : ℤ) * q := by omega
        have hNq_hi : (N : ℤ) * q ≤ (N : ℤ) - 7 := by omega
        by_cases hq : q ≤ 0
        · have : (N : ℤ) * q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) hq
          omega
        · have hq1 : 1 ≤ q := by omega
          have : (N : ℤ) * 1 ≤ (N : ℤ) * q := Int.mul_le_mul_of_nonneg_left hq1 (by omega)
          omega
      · have hg1 := hGapIter (b : ℤ) (a - b)
        have hidx1 : (b : ℤ) + ((a - b : ℕ) : ℤ) = (a : ℤ) := by omega
        rw [hidx1] at hg1
        have hg2 := hGapIter (a : ℤ) (b + 22 - a)
        have hidx2 : (a : ℤ) + ((b + 22 - a : ℕ) : ℤ) = (b : ℤ) + 22 := by omega
        rw [hidx2, hFloorPer22] at hg2
        have hd1 : 1 ≤ a - b := by omega
        have hd2 : 1 ≤ b + 22 - a := by omega
        have hMaMb_lo : 8 ≤ Ma - Mb := by dsimp only [Ma, Mb]; omega
        have hMaMb_hi : Ma - Mb ≤ (N : ℤ) - 8 := by dsimp only [Ma, Mb]; omega
        have hNq_hi : (N : ℤ) * q ≤ -7 := by omega
        have hNq_lo : -(N : ℤ) + 7 ≤ (N : ℤ) * q := by omega
        by_cases hq : 0 ≤ q
        · have : 0 ≤ (N : ℤ) * q := mul_nonneg (by omega) hq
          omega
        · have hq1 : q ≤ -1 := by omega
          have : (N : ℤ) * q ≤ (N : ℤ) * (-1) := Int.mul_le_mul_of_nonneg_left hq1 (by omega)
          omega
    have hmu_lt : mu < N := hModToNatLt hN_pos Ma
    refine ⟨?_, ?_⟩
    · rintro ⟨r', hr'⟩
      let mb := ((Int.floor (τ_P (crossingOverIn (mirrorConwayDiagram[r'.val]'r'.isLt) : ℤ))) % (N : ℤ)).toNat
      have hmb_lt : mb < N := hModToNatLt hN_pos _
      rcases hr' with h0 | h1
      · apply hDisjDelta 0 0 (by omega) (by omega) r'
        change (mu + 0) % N = (mb + 0) % N
        rw [Nat.add_zero, Nat.add_zero, Nat.mod_eq_of_lt hmu_lt, Nat.mod_eq_of_lt hmb_lt]
        exact h0
      · apply hDisjDelta 0 1 (by omega) (by omega) r'
        change (mu + 0) % N = (mb + 1) % N
        rw [Nat.add_zero, Nat.mod_eq_of_lt hmu_lt]
        exact h1
    · rintro ⟨r', hr'⟩
      let mb := ((Int.floor (τ_P (crossingOverIn (mirrorConwayDiagram[r'.val]'r'.isLt) : ℤ))) % (N : ℤ)).toNat
      have hmb_lt : mb < N := hModToNatLt hN_pos _
      rcases hr' with h0 | h1
      · have hmb0 : (mb + 0) % N = mb := by
          rw [Nat.add_zero]
          exact Nat.mod_eq_of_lt hmb_lt
        exact hDisjDelta 1 0 (by omega) (by omega) r' (h0.trans hmb0.symm)
      · exact hDisjDelta 1 1 (by omega) (by omega) r' h1
  classical
  let z₁ : ℕ → ℝ := fun i => if IsOverVertIdx i then z₀ i else -M_hi
  let z₂ : ℕ → ℝ := fun i => if IsOverVertIdx i then 1 else -M_hi
  let z₃ : ℕ → ℝ := fun i => if IsOverVertIdx i then 1 else 0
  have hOverEndpoints : ∀ r : Fin 11,
      let c := mirrorConwayDiagram[r.val]'r.isLt
      let mo := ((Int.floor (τ_P (crossingOverIn c : ℤ))) % (N : ℤ)).toNat
      IsOverVertIdx mo ∧ IsOverVertIdx ((mo + 1) % N) := by
    intro r
    exact ⟨⟨r, Or.inl rfl⟩, ⟨r, Or.inr rfl⟩⟩
  have hAlphaBounds : ∀ t : ℝ,
      0 < 1 - (t - (Int.floor t : ℝ)) ∧ 0 ≤ t - (Int.floor t : ℝ) := by
    intro t
    exact ⟨by linarith [Int.lt_floor_add_one t], sub_nonneg.mpr (Int.floor_le t)⟩
  have hP1 : ∀ k : ℕ, ValidCrossZ (hybridZ z₀ z₁ k) := by
    intro k r
    let c := mirrorConwayDiagram[r.val]'r.isLt
    let u := τ_P (c.1 : ℤ)
    let o := τ_P (crossingOverIn c : ℤ)
    let mu := ((Int.floor u) % (N : ℤ)).toNat
    let mo := ((Int.floor o) % (N : ℤ)).toNat
    have hNotU0 : ¬ IsOverVertIdx mu := (hUnderNotOver r).1
    have hNotU1 : ¬ IsOverVertIdx ((mu + 1) % N) := (hUnderNotOver r).2
    have hOv0 : IsOverVertIdx mo := (hOverEndpoints r).1
    have hOv1 : IsOverVertIdx ((mo + 1) % N) := (hOverEndpoints r).2
    obtain ⟨h1αu, hαu⟩ := hAlphaBounds u
    have hmu_lt : mu < N := hModToNatLt hN_pos _
    have hmu1_lt : (mu + 1) % N < N := Nat.mod_lt _ hN_pos
    have ho0 : hybridZ z₀ z₁ k mo = z₀ mo := by
      by_cases hk : mo < k <;> simp [hybridZ, z₁, hk, hOv0]
    have ho1 : hybridZ z₀ z₁ k ((mo + 1) % N) = z₀ ((mo + 1) % N) := by
      by_cases hk : (mo + 1) % N < k <;> simp [hybridZ, z₁, hk, hOv1]
    have hu0 : hybridZ z₀ z₁ k mu ≤ z₀ mu := by
      by_cases hk : mu < k
      · simp only [hybridZ, z₁, hk, hNotU0, ↓reduceIte]
        exact le_of_lt (hM_lt_z₀ mu hmu_lt)
      · simp [hybridZ, hk]
    have hu1 : hybridZ z₀ z₁ k ((mu + 1) % N) ≤ z₀ ((mu + 1) % N) := by
      by_cases hk : (mu + 1) % N < k
      · simp only [hybridZ, z₁, hk, hNotU1, ↓reduceIte]
        exact le_of_lt (hM_lt_z₀ _ hmu1_lt)
      · simp [hybridZ, hk]
    have hBase : projZ (plCurve (withZ z₀) u) < projZ (plCurve (withZ z₀) o) := hValid₀ r
    change projZ (plCurve (withZ (hybridZ z₀ z₁ k)) u) < projZ (plCurve (withZ (hybridZ z₀ z₁ k)) o)
    rw [hProjZ_eq (hybridZ z₀ z₁ k) u, hProjZ_eq (hybridZ z₀ z₁ k) o]
    rw [hProjZ_eq z₀ u, hProjZ_eq z₀ o] at hBase
    change (1 - (u - (Int.floor u : ℝ))) * z₀ mu + (u - (Int.floor u : ℝ)) * z₀ ((mu + 1) % N) <
      (1 - (o - (Int.floor o : ℝ))) * z₀ mo + (o - (Int.floor o : ℝ)) * z₀ ((mo + 1) % N) at hBase
    change (1 - (u - (Int.floor u : ℝ))) * hybridZ z₀ z₁ k mu +
        (u - (Int.floor u : ℝ)) * hybridZ z₀ z₁ k ((mu + 1) % N) <
      (1 - (o - (Int.floor o : ℝ))) * hybridZ z₀ z₁ k mo +
        (o - (Int.floor o : ℝ)) * hybridZ z₀ z₁ k ((mo + 1) % N)
    rw [ho0, ho1]
    have hle1 := mul_le_mul_of_nonneg_left hu0 (le_of_lt h1αu)
    have hle2 := mul_le_mul_of_nonneg_left hu1 hαu
    linarith
  have hP2 : ∀ k : ℕ, ValidCrossZ (hybridZ z₁ z₂ k) := by
    intro k r
    let c := mirrorConwayDiagram[r.val]'r.isLt
    let u := τ_P (c.1 : ℤ)
    let o := τ_P (crossingOverIn c : ℤ)
    let mu := ((Int.floor u) % (N : ℤ)).toNat
    let mo := ((Int.floor o) % (N : ℤ)).toNat
    have hNotU0 : ¬ IsOverVertIdx mu := (hUnderNotOver r).1
    have hNotU1 : ¬ IsOverVertIdx ((mu + 1) % N) := (hUnderNotOver r).2
    have hOv0 : IsOverVertIdx mo := (hOverEndpoints r).1
    have hOv1 : IsOverVertIdx ((mo + 1) % N) := (hOverEndpoints r).2
    obtain ⟨h1αo, hαo⟩ := hAlphaBounds o
    have hmo_lt : mo < N := hModToNatLt hN_pos _
    have hmo1_lt : (mo + 1) % N < N := Nat.mod_lt _ hN_pos
    have hu0 : hybridZ z₁ z₂ k mu = -M_hi := by
      by_cases hk : mu < k <;> simp [hybridZ, z₁, z₂, hk, hNotU0]
    have hu1 : hybridZ z₁ z₂ k ((mu + 1) % N) = -M_hi := by
      by_cases hk : (mu + 1) % N < k <;> simp [hybridZ, z₁, z₂, hk, hNotU1]
    have ho0 : -M_hi < hybridZ z₁ z₂ k mo := by
      by_cases hk : mo < k
      · simp only [hybridZ, z₂, hk, hOv0, ↓reduceIte]; exact hM_neg_lt_one
      · simp only [hybridZ, z₁, hk, hOv0, ↓reduceIte]; exact hM_lt_z₀ mo hmo_lt
    have ho1 : -M_hi < hybridZ z₁ z₂ k ((mo + 1) % N) := by
      by_cases hk : (mo + 1) % N < k
      · simp only [hybridZ, z₂, hk, hOv1, ↓reduceIte]; exact hM_neg_lt_one
      · simp only [hybridZ, z₁, hk, hOv1, ↓reduceIte]; exact hM_lt_z₀ _ hmo1_lt
    change projZ (plCurve (withZ (hybridZ z₁ z₂ k)) u) < projZ (plCurve (withZ (hybridZ z₁ z₂ k)) o)
    rw [hProjZ_eq (hybridZ z₁ z₂ k) u, hProjZ_eq (hybridZ z₁ z₂ k) o]
    change (1 - (u - (Int.floor u : ℝ))) * hybridZ z₁ z₂ k mu +
        (u - (Int.floor u : ℝ)) * hybridZ z₁ z₂ k ((mu + 1) % N) <
      (1 - (o - (Int.floor o : ℝ))) * hybridZ z₁ z₂ k mo +
        (o - (Int.floor o : ℝ)) * hybridZ z₁ z₂ k ((mo + 1) % N)
    rw [hu0, hu1]
    have hlt1 := mul_lt_mul_of_pos_left ho0 h1αo
    have hle2 := mul_le_mul_of_nonneg_left (le_of_lt ho1) hαo
    linarith
  have hP3 : ∀ k : ℕ, ValidCrossZ (hybridZ z₂ z₃ k) := by
    intro k r
    let c := mirrorConwayDiagram[r.val]'r.isLt
    let u := τ_P (c.1 : ℤ)
    let o := τ_P (crossingOverIn c : ℤ)
    let mu := ((Int.floor u) % (N : ℤ)).toNat
    let mo := ((Int.floor o) % (N : ℤ)).toNat
    have hNotU0 : ¬ IsOverVertIdx mu := (hUnderNotOver r).1
    have hNotU1 : ¬ IsOverVertIdx ((mu + 1) % N) := (hUnderNotOver r).2
    have hOv0 : IsOverVertIdx mo := (hOverEndpoints r).1
    have hOv1 : IsOverVertIdx ((mo + 1) % N) := (hOverEndpoints r).2
    obtain ⟨h1αu, hαu⟩ := hAlphaBounds u
    have ho0 : hybridZ z₂ z₃ k mo = 1 := by
      by_cases hk : mo < k <;> simp [hybridZ, z₂, z₃, hk, hOv0]
    have ho1 : hybridZ z₂ z₃ k ((mo + 1) % N) = 1 := by
      by_cases hk : (mo + 1) % N < k <;> simp [hybridZ, z₂, z₃, hk, hOv1]
    have hu0 : hybridZ z₂ z₃ k mu < 1 := by
      by_cases hk : mu < k
      · simp only [hybridZ, z₃, hk, hNotU0, ↓reduceIte]; norm_num
      · simp only [hybridZ, z₂, hk, hNotU0, ↓reduceIte]; exact hM_neg_lt_one
    have hu1 : hybridZ z₂ z₃ k ((mu + 1) % N) < 1 := by
      by_cases hk : (mu + 1) % N < k
      · simp only [hybridZ, z₃, hk, hNotU1, ↓reduceIte]; norm_num
      · simp only [hybridZ, z₂, hk, hNotU1, ↓reduceIte]; exact hM_neg_lt_one
    change projZ (plCurve (withZ (hybridZ z₂ z₃ k)) u) < projZ (plCurve (withZ (hybridZ z₂ z₃ k)) o)
    rw [hProjZ_eq (hybridZ z₂ z₃ k) u, hProjZ_eq (hybridZ z₂ z₃ k) o]
    change (1 - (u - (Int.floor u : ℝ))) * hybridZ z₂ z₃ k mu +
        (u - (Int.floor u : ℝ)) * hybridZ z₂ z₃ k ((mu + 1) % N) <
      (1 - (o - (Int.floor o : ℝ))) * hybridZ z₂ z₃ k mo +
        (o - (Int.floor o : ℝ)) * hybridZ z₂ z₃ k ((mo + 1) % N)
    rw [ho0, ho1]
    have hlt1 := mul_lt_mul_of_pos_left hu0 h1αu
    have hle2 := mul_le_mul_of_nonneg_left (le_of_lt hu1) hαu
    linarith
  have hValidConv : ∀ (w w' : ℕ → ℝ), ValidCrossZ w → ValidCrossZ w' →
      ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        ValidCrossZ (fun j => (1 - lam) * w j + lam * w' j) := by
    intro w w' hw hw' lam ⟨hlam0, hlam1⟩ r
    let c := mirrorConwayDiagram[r.val]'r.isLt
    let u := τ_P (c.1 : ℤ)
    let o := τ_P (crossingOverIn c : ℤ)
    have hw_r : projZ (plCurve (withZ w) u) < projZ (plCurve (withZ w) o) := hw r
    have hw'_r : projZ (plCurve (withZ w') u) < projZ (plCurve (withZ w') o) := hw' r
    change projZ (plCurve (withZ (fun j => (1 - lam) * w j + lam * w' j)) u) <
      projZ (plCurve (withZ (fun j => (1 - lam) * w j + lam * w' j)) o)
    rw [hProjZ_eq w u, hProjZ_eq w o] at hw_r
    rw [hProjZ_eq w' u, hProjZ_eq w' o] at hw'_r
    rw [hProjZ_eq (fun j => (1 - lam) * w j + lam * w' j) u,
      hProjZ_eq (fun j => (1 - lam) * w j + lam * w' j) o]
    rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
    · simp only [sub_zero, one_mul, zero_mul, add_zero]; exact hw_r
    · have h1 := mul_le_mul_of_nonneg_left (le_of_lt hw_r) (sub_nonneg.mpr hlam1)
      have h2 := mul_lt_mul_of_pos_left hw'_r hlam_pos
      linarith
  have hHybridEnd : ∀ (zA zB : ℕ → ℝ), withZ (hybridZ zA zB N) = withZ zB := by
    intro zA zB
    apply List.ext_getElem (by rw [hWithZ_len, hWithZ_len])
    intro i hi1 hi2
    have hiN : i < N := by rw [← hWithZ_len zB]; exact hi2
    have hh : hybridZ zA zB N i = zB i := by simp [hybridZ, hiN]
    simp [withZ, hh]
  have hPass : ∀ (zA zB : ℕ → ℝ), (∀ k : ℕ, ValidCrossZ (hybridZ zA zB k)) →
      Relation.EqvGen PLDeltaStep (withZ zA) (withZ zB) := by
    intro zA zB hAll
    have hInd : ∀ k : ℕ, k ≤ N →
        Relation.EqvGen PLDeltaStep (withZ zA) (withZ (hybridZ zA zB k)) := by
      intro k
      induction k with
      | zero =>
        intro _
        have h0 : hybridZ zA zB 0 = zA := by funext j; simp [hybridZ]
        rw [h0]
        exact Relation.EqvGen.refl _
      | succ k ih =>
        intro hk1
        have hk : k < N := by omega
        have hPrevEqv := ih (le_of_lt hk)
        have hStepEqv : Relation.EqvGen PLDeltaStep
            (withZ (hybridZ zA zB k)) (withZ (hybridZ zA zB (k + 1))) := by
          apply hSingleMove ⟨k, hk⟩ (hybridZ zA zB k) (hybridZ zA zB (k + 1))
          · intro j _ hj_ne
            have hj_ne_k : j ≠ k := hj_ne
            dsimp only [hybridZ]
            by_cases hjk : j < k
            · have hjk1 : j < k + 1 := by omega
              simp [hjk, hjk1]
            · have hjk1 : ¬ j < k + 1 := by omega
              simp [hjk, hjk1]
          · intro lam hlam
            exact (hValidImp
              (fun j => (1 - lam) * hybridZ zA zB k j + lam * hybridZ zA zB (k + 1) j)
              (hValidConv _ _ (hAll k) (hAll (k + 1)) lam hlam)).2
        exact Relation.EqvGen.trans _ _ _ hPrevEqv hStepEqv
    rw [← hHybridEnd zA zB]
    exact hInd N le_rfl
  have hEqv01 : Relation.EqvGen PLDeltaStep (withZ z₀) (withZ z₁) := hPass z₀ z₁ hP1
  have hEqv12 : Relation.EqvGen PLDeltaStep (withZ z₁) (withZ z₂) := hPass z₁ z₂ hP2
  have hEqv23 : Relation.EqvGen PLDeltaStep (withZ z₂) (withZ z₃) := hPass z₂ z₃ hP3
  have hEqvTotal : Relation.EqvGen PLDeltaStep V₀ (withZ z₃) := by
    rw [← hz₀_withZ]
    exact Relation.EqvGen.trans _ _ _ hEqv01 (Relation.EqvGen.trans _ _ _ hEqv12 hEqv23)
  have hValid₃ : ValidCrossZ z₃ := by
    intro r
    have hr := hP3 N r
    dsimp only at hr ⊢
    rwa [hHybridEnd z₂ z₃] at hr
  obtain ⟨hProjFlat, hSimpFlat⟩ := hValidImp z₃ hValid₃
  let P_flat : PLKnot := {
    vertices := withZ z₃
    three_le := by rw [hWithZ_len]; exact hN3
  }
  have hLenFlat : P_flat.vertices.length = N := hWithZ_len z₃
  have hP_flat_simp : P_flat.IsSimple := fun s t hs ht hEq => hSimpFlat.2 s hs t ht hEq
  refine ⟨P_flat, hLenFlat, ⟨hSimp₀, hP_flat_simp, hEqvTotal⟩, hProjXY_eq z₃, hProjFlat, ?_⟩
  intro i
  let ival : ℕ := i.val
  have hiFlat : ival < P_flat.vertices.length := i.isLt
  have hiN : ival < N := by rw [← hLenFlat]; exact hiFlat
  have hz_get : projZ (P_flat.vertices[i.val]'i.isLt) = z₃ ival :=
    (hWithZ_coords z₃ ival hiFlat hiN).2.2
  rw [hz_get]
  change z₃ ival =
    if ∃ r : Fin 11,
      let c := mirrorConwayDiagram[r.val]'r.isLt
      let m_r := ((Int.floor (τ_P (crossingOverIn c : ℤ))) % (P_flat.vertices.length : ℤ)).toNat
      ival = m_r ∨ ival = (m_r + 1) % P_flat.vertices.length
    then 1 else 0
  rw [hLenFlat]


theorem east_aligned_knot_to_flat_polygon (K : Knot)
    (hK_al : IsEastRayAlignedMirrorKnot K) :
    ∃ (P₀ P_flat : PLKnot) (ε : ℝ) (K_ε : Knot),
      P₀.IsSimple ∧
      ValidRoundingRadius P₀.vertices ε ∧
      K_ε.curve = smoothCornerRound P₀.vertices ε ∧
      SmoothlyAmbIsotopicSet (Set.range K.curve) (Set.range K_ε.curve) ∧
      PLDeltaEquiv P₀ P_flat ∧
      IsNormalizedMirrorPolygon P_flat :=
by
  obtain ⟨N₁, _, hS1⟩ := shifted_inscribed_simple_and_valid_radius K
  obtain ⟨N₂, _, hS2⟩ := shifted_rounded_inscribed_smooth_isotopic K
  let N_min : ℕ := max 100 (max N₁ N₂)
  obtain ⟨N, θ₀, τ_P, k_ray, η_ray, hN_min, hN100, hProj₀, hGap,
      hRay1, hRay2, hη_pos, hBot, hTop, hRayDisj⟩ :=
    east_aligned_shifted_inscribed_projection K hK_al N_min
  have hN₁ : N₁ ≤ N := by
    have hmax : max 100 (max N₁ N₂) ≤ N := hN_min
    omega
  have hN₂ : N₂ ≤ N := by
    have hmax : max 100 (max N₁ N₂) ≤ N := hN_min
    omega
  have hLen₀ : (shiftedInscribedVertices K θ₀ N).length = N := by
    rw [shiftedInscribedVertices, List.length_ofFn]
  let P₀ : PLKnot := {
    vertices := shiftedInscribedVertices K θ₀ N
    three_le := by omega
  }
  obtain ⟨hSimpPoly₀, hValid₀⟩ := hS1 N hN₁ θ₀
  have hSimp₀ : P₀.IsSimple := by
    intro s t hs ht hEq
    exact hSimpPoly₀.2 s hs t ht hEq
  obtain ⟨K_ε, hKε_curve, hIso⟩ := hS2 N hN₂ θ₀ P₀ rfl hSimp₀ hValid₀
  have hP₀_100 : 100 ≤ P₀.vertices.length := by
    change 100 ≤ (shiftedInscribedVertices K θ₀ N).length
    omega
  obtain ⟨P_flat, hLenFlat, hDelta, hProjEq, hProjFlat, hZFlat⟩ :=
    polygonal_vertical_bridge_flattening P₀ τ_P hSimp₀ hP₀_100 hProj₀ hGap
  have hNormFlat : IsNormalizedMirrorPolygon P_flat := by
    refine ⟨hDelta.2.1, ?_, τ_P, k_ray, η_ray, hProjFlat, hGap, hZFlat,
        hRay1, hRay2, hη_pos, ?_, ?_, ?_⟩
    · rw [hLenFlat]
      exact hP₀_100
    · rw [hProjEq ((k_ray : ℝ) + 1)]
      exact hBot
    · rw [hProjEq (k_ray : ℝ)]
      exact hTop
    · intro α hα
      dsimp only
      intro hq x hx hMem
      have hTopEq : projXY (plCurve P_flat.vertices (k_ray : ℝ)) =
          projXY (plCurve P₀.vertices (k_ray : ℝ)) := hProjEq (k_ray : ℝ)
      have hBotEq : projXY (plCurve P_flat.vertices ((k_ray : ℝ) + 1)) =
          projXY (plCurve P₀.vertices ((k_ray : ℝ) + 1)) := hProjEq ((k_ray : ℝ) + 1)
      have hq₀ : ((1 - α) • projXY (plCurve P₀.vertices (k_ray : ℝ)) +
          α • projXY (plCurve P₀.vertices ((k_ray : ℝ) + 1))).2 ∈
          Set.Icc (-η_ray) η_ray := by
        rwa [← hTopEq, ← hBotEq]
      have hx₀ : ((1 - α) • projXY (plCurve P₀.vertices (k_ray : ℝ)) +
          α • projXY (plCurve P₀.vertices ((k_ray : ℝ) + 1))).1 < x := by
        rwa [← hTopEq, ← hBotEq]
      have hMem₀ : (x, ((1 - α) • projXY (plCurve P₀.vertices (k_ray : ℝ)) +
          α • projXY (plCurve P₀.vertices ((k_ray : ℝ) + 1))).2) ∈
          projXY '' plPolyImage P₀.vertices := by
        rcases hMem with ⟨y, ⟨t, ht, rfl⟩, hyEq⟩
        have ht₀ : t ∈ Set.Ico (0 : ℝ) (P₀.vertices.length : ℝ) := by
          rwa [hLenFlat] at ht
        refine ⟨plCurve P₀.vertices t, ⟨t, ht₀, rfl⟩, ?_⟩
        rw [← hProjEq t, hyEq, hTopEq, hBotEq]
      exact hRayDisj α hα hq₀ x hx₀ hMem₀
  exact ⟨P₀, P_flat, (1 / 4 : ℝ), K_ε, hSimp₀, hValid₀, hKε_curve, hIso, hDelta, hNormFlat⟩


theorem combinatorial_14_cell_incidence (tc : TargetCounts) (hPos : ValidPosTarget tc) :
    CombinatorialCellSpec tc ∧
    ∀ (eval : SkelVert → ℝ × ℝ) (x : ℝ × ℝ),
      (∀ a b : ℝ × ℝ, edgeCrossInt b a x = -edgeCrossInt a b x) →
      ((List.finRange 14).map (fun f => wRay ((polyVertIDs tc f).map eval) x)).sum =
        edgeCrossInt (eval (SkelVert.box ⟨4, by decide⟩)) (eval (SkelVert.box ⟨5, by decide⟩)) x +
        edgeCrossInt (eval (SkelVert.box ⟨5, by decide⟩)) (eval (SkelVert.box ⟨0, by decide⟩)) x +
        edgeCrossInt (eval (SkelVert.box ⟨0, by decide⟩)) (eval (SkelVert.box ⟨1, by decide⟩)) x +
        edgeCrossInt (eval (SkelVert.box ⟨1, by decide⟩)) (eval (SkelVert.box ⟨2, by decide⟩)) x +
        edgeCrossInt (eval (SkelVert.box ⟨2, by decide⟩)) (eval (SkelVert.box ⟨3, by decide⟩)) x +
        edgeCrossInt (eval (SkelVert.box ⟨3, by decide⟩)) (eval (SkelVert.box ⟨4, by decide⟩)) x :=
by
  let cycAdjPairs : ∀ {α : Type}, List α → List (α × α) := fun L =>
    (List.finRange L.length).map (fun i =>
      (L[i.val]'i.isLt,
       L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))
  have hGetCongr : ∀ {α : Type} (L : List α) {i j : ℕ} (hi : i < L.length) (hj : j < L.length),
      i = j → L[i]'hi = L[j]'hj := by
    rintro _ _ _ _ _ _ rfl
    rfl
  
  have hChainNil : ∀ {α : Type}, chainAdjPairs ([] : List α) = [] := fun {_} => rfl
  have hChainSing : ∀ {α : Type} (a : α), chainAdjPairs [a] = [] := fun _ => rfl
  have hChainCons2 : ∀ {α : Type} (a b : α) (xs : List α),
      chainAdjPairs (a :: b :: xs) = (a, b) :: chainAdjPairs (b :: xs) := by
    intro α a b xs
    unfold chainAdjPairs
    have hlen1 : (a :: b :: xs).length - 1 = xs.length + 1 := rfl
    have hlen2 : (b :: xs).length - 1 = xs.length := rfl
    rw [hlen1, hlen2, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
    simp only [Function.comp_def, List.getElem?_cons_zero, List.getElem?_cons_succ]
  have hChainMem : ∀ {α : Type} (V : List α) (e : α × α),
      e ∈ chainAdjPairs V → e.1 ∈ V ∧ e.2 ∈ V := by
    intro α V
    induction V with
    | nil => intro e he; simp [hChainNil] at he
    | cons a tl ih =>
      cases tl with
      | nil => intro e he; simp [hChainSing] at he
      | cons b xs =>
        intro e he
        rw [hChainCons2, List.mem_cons] at he
        rcases he with rfl | he
        · simp
        · obtain ⟨h1, h2⟩ := ih e he
          exact ⟨List.mem_cons_of_mem a h1, List.mem_cons_of_mem a h2⟩
  have hChainFst : ∀ {α : Type} (L : List α) (z : α) (e : α × α),
      e ∈ chainAdjPairs (L ++ [z]) → e.1 ∈ L := by
    intro α L z
    induction L with
    | nil => intro e he; simp [hChainSing] at he
    | cons y tl ih =>
      cases tl with
      | nil =>
        intro e he
        change e ∈ chainAdjPairs [y, z] at he
        rw [hChainCons2, hChainSing, List.mem_singleton] at he
        subst he
        simp
      | cons y₂ ys =>
        intro e he
        change e ∈ chainAdjPairs (y :: y₂ :: (ys ++ [z])) at he
        rw [hChainCons2, List.mem_cons] at he
        rcases he with rfl | he
        · simp
        · exact List.mem_cons_of_mem y (ih e he)
  have hChainNodupProps : ∀ {α : Type} (V : List α), V.Nodup →
      (∀ e ∈ chainAdjPairs V, e.1 ≠ e.2) ∧
      (chainAdjPairs V).Nodup ∧
      (∀ e ∈ chainAdjPairs V, (e.2, e.1) ∉ chainAdjPairs V) := by
    intro α V
    induction V with
    | nil => intro _; simp [hChainNil]
    | cons a tl ih =>
      cases tl with
      | nil => intro _; simp [hChainSing]
      | cons b xs =>
        intro hnd
        rw [List.nodup_cons] at hnd
        obtain ⟨ha_not, hnd_tl⟩ := hnd
        obtain ⟨hNe, hNd, hNoRev⟩ := ih hnd_tl
        rw [hChainCons2]
        have hab_ne : a ≠ b := fun h => ha_not (by simp [h])
        have ha_not_1 : ∀ e ∈ chainAdjPairs (b :: xs), e.1 ≠ a := by
          intro e he h; exact ha_not (h ▸ (hChainMem _ e he).1)
        have ha_not_2 : ∀ e ∈ chainAdjPairs (b :: xs), e.2 ≠ a := by
          intro e he h; exact ha_not (h ▸ (hChainMem _ e he).2)
        refine ⟨?_, ?_, ?_⟩
        · intro e he
          rw [List.mem_cons] at he
          rcases he with rfl | he
          · exact hab_ne
          · exact hNe e he
        · rw [List.nodup_cons]
          exact ⟨fun hmem => ha_not_1 (a, b) hmem rfl, hNd⟩
        · intro e he hrev
          rw [List.mem_cons] at he hrev
          rcases he with rfl | he <;> rcases hrev with hrev | hrev
          · exact hab_ne (Prod.ext_iff.mp hrev).2
          · exact ha_not_2 (b, a) hrev rfl
          · exact ha_not_2 e he (Prod.ext_iff.mp hrev).1
          · exact hNoRev e he hrev
  have hChainSplice : ∀ {α : Type} (L₁ L₂ : List α) (x : α),
      chainAdjPairs (L₁ ++ x :: L₂) = chainAdjPairs (L₁ ++ [x]) ++ chainAdjPairs (x :: L₂) := by
    intro α L₁ L₂ x
    induction L₁ with
    | nil => simp [hChainSing]
    | cons a tl ih =>
      cases tl with
      | nil =>
        change chainAdjPairs (a :: x :: L₂) = chainAdjPairs [a, x] ++ chainAdjPairs (x :: L₂)
        rw [hChainCons2, hChainCons2, hChainSing, List.singleton_append]
      | cons b rest =>
        simp only [List.cons_append] at ih ⊢
        rw [hChainCons2, hChainCons2, ih, List.cons_append]
  have hChainRev : ∀ {α : Type} (L : List α),
      chainAdjPairs L.reverse = ((chainAdjPairs L).reverse).map Prod.swap := by
    intro α L
    induction L with
    | nil => simp [hChainNil]
    | cons a tl ih =>
      cases tl with
      | nil => simp [hChainSing]
      | cons b rest =>
        have hrev_eq : (a :: b :: rest).reverse = rest.reverse ++ b :: [a] := by
          simp [List.reverse_cons, List.append_assoc]
        rw [hrev_eq, hChainSplice, show rest.reverse ++ [b] = (b :: rest).reverse by simp [List.reverse_cons]]
        rw [ih, hChainCons2, hChainCons2, hChainSing]
        simp [List.reverse_cons, List.map_append]
  have hChainLen : ∀ {α : Type} (W : List α), (chainAdjPairs W).length = W.length - 1 := by
    intro α W
    induction W with
    | nil => rfl
    | cons a tl ih =>
      cases tl with
      | nil => rfl
      | cons b rest =>
        rw [hChainCons2, List.length_cons, ih]
        rfl
  have hChainGet : ∀ {α : Type} (W : List α) (i : ℕ) (hi : i < (chainAdjPairs W).length),
      (chainAdjPairs W)[i]'hi =
        (W[i]'(by have := hChainLen W; omega), W[i + 1]'(by have := hChainLen W; omega)) := by
    intro α W
    induction W with
    | nil => intro i hi; simp [hChainNil] at hi
    | cons a tl ih =>
      cases tl with
      | nil => intro i hi; simp [hChainSing] at hi
      | cons b rest =>
        intro i hi
        cases i with
        | zero => simp [hChainCons2]
        | succ k =>
          have hk : k < (chainAdjPairs (b :: rest)).length := by
            rw [hChainCons2, List.length_cons] at hi; omega
          simp only [hChainCons2, List.getElem_cons_succ]
          exact ih k hk
  have hFinRangeVal : ∀ (n k : ℕ) (hk : k < (List.finRange n).length),
      ((List.finRange n)[k]'hk).val = k := by
    intro n k hk
    simp
  have hCycCons : ∀ {α : Type} (x : α) (xs : List α),
      cycAdjPairs (x :: xs) = chainAdjPairs ((x :: xs) ++ [x]) := by
    intro α x xs
    apply List.ext_getElem
    · simp [cycAdjPairs, hChainLen]
    · intro i hi₁ hi₂
      have hi : i < xs.length + 1 := by simpa [cycAdjPairs] using hi₁
      simp only [cycAdjPairs, List.getElem_map, hFinRangeVal]
      rw [hChainGet _ i hi₂]
      apply Prod.ext
      · dsimp only
        rw [List.getElem_append_left (by simp; omega)]
      · dsimp only
        by_cases hlt : i + 1 < xs.length + 1
        · have hlt' : i + 1 < (x :: xs).length := by simpa using hlt
          have hmod : (i + 1) % (x :: xs).length = i + 1 := Nat.mod_eq_of_lt hlt'
          rw [hGetCongr (x :: xs) _ hlt' hmod, List.getElem_append_left hlt']
        · have hi_eq : i = xs.length := by omega
          subst hi_eq
          have hmod : (xs.length + 1) % (x :: xs).length = 0 := Nat.mod_self (xs.length + 1)
          rw [hGetCongr (x :: xs) _ (Nat.zero_lt_succ xs.length) hmod]
          rw [List.getElem_append_right (by simp)]
          simp

  
  rcases hPos with ⟨hPos1, hPos2, hPosStd⟩
  have hArcAudit :
      ((List.range 22).map (· + 1)).all (fun a =>
        decide (arcStartCrossing a ≠ arcEndCrossing a) &&
        (decide (a = 5) || decide (a = 18) || arcStartIsOver a || arcEndIsOver a)) = true := by
    decide
  have hPortAudit :
      (List.range 44).all (fun p =>
        let a := (diagramAllArcsFlat mirrorConwayDiagram).getD p 0
        decide (1 ≤ a ∧ a ≤ 22) &&
        decide ((if refPortIn mirrorConwayDiagram p then (arcEndCrossing a).val else (arcStartCrossing a).val) = p / 4) &&
        decide ((if refPortIn mirrorConwayDiagram p then (arcStartCrossing a).val else (arcEndCrossing a).val) =
          (sigmaArcFlat mirrorConwayDiagram p) / 4) &&
        decide (sigmaArcFlat mirrorConwayDiagram p < 44)) = true := by
    decide
  have hFaceAudit :
      (List.finRange 13).all (fun h =>
        let ps := mirrorFacePorts h
        decide (ps ≠ []) &&
        ps.all (· < 44) &&
        decide ((ps.map (· / 4)).Nodup) &&
        decide ((ps.map (fun p => (diagramAllArcsFlat mirrorConwayDiagram).getD p 0)).Nodup) &&
        (chainAdjPairs (ps ++ [ps.headD 0])).all
          (fun pq => decide ((sigmaArcFlat mirrorConwayDiagram pq.1) / 4 = pq.2 / 4)) &&
        (decide (3 ≤ ps.length) ||
         (decide (2 ≤ ps.length) &&
          let a₀ := (diagramAllArcsFlat mirrorConwayDiagram).getD (ps.headD 0) 0
          arcStartIsOver a₀ || arcEndIsOver a₀))) = true := by
    decide
  let fwdPort : ℕ → ℕ := fun a =>
    ((List.range 44).find? (fun p =>
      ((diagramAllArcsFlat mirrorConwayDiagram).getD p 0 == a) && !refPortIn mirrorConwayDiagram p)).getD 0
  let revPort : ℕ → ℕ := fun a =>
    ((List.range 44).find? (fun p =>
      ((diagramAllArcsFlat mirrorConwayDiagram).getD p 0 == a) && refPortIn mirrorConwayDiagram p)).getD 0
  have hPortPermAudit :
      ((List.finRange 13).flatMap mirrorFacePorts).Perm
        (((List.range 22).map (· + 1)).flatMap (fun a => [fwdPort a, revPort a])) ∧
      ((List.range 22).map (· + 1)).all (fun a =>
        decide ((diagramAllArcsFlat mirrorConwayDiagram).getD (fwdPort a) 0 = a) &&
        decide (refPortIn mirrorConwayDiagram (fwdPort a) = false) &&
        decide ((diagramAllArcsFlat mirrorConwayDiagram).getD (revPort a) 0 = a) &&
        decide (refPortIn mirrorConwayDiagram (revPort a) = true)) = true := by
    decide
  have hArc2Segs : arcTotalSegs tc 2 = 3 + tc.1.1 + tc.1.2 := by
    have hSO2 : arcStartIsOver 2 = true := by decide
    have hEO2 : arcEndIsOver 2 = false := by decide
    unfold arcTotalSegs
    simp [hSO2, hEO2]
    omega
  have hSegsPos : ∀ a : ℕ, 1 ≤ a → a ≤ 22 → 1 ≤ arcTotalSegs tc a := by
    intro a ha1 ha22
    by_cases ha2 : a = 2
    · subst ha2; rw [hArc2Segs]; omega
    · have hbeq : (a == 2) = false := beq_false_of_ne ha2
      have hlt : a - 1 < 22 := by omega
      have hstd := hPosStd ⟨a - 1, hlt⟩
      unfold arcTotalSegs
      simp [hbeq, hlt]
      omega
  have hSegsOverGe3 : ∀ a : ℕ, 1 ≤ a → a ≤ 22 →
      (arcStartIsOver a || arcEndIsOver a) = true → 3 ≤ arcTotalSegs tc a := by
    intro a ha1 ha22 hover
    by_cases ha2 : a = 2
    · subst ha2; rw [hArc2Segs]; omega
    · have hbeq : (a == 2) = false := beq_false_of_ne ha2
      have hlt : a - 1 < 22 := by omega
      have hstd := hPosStd ⟨a - 1, hlt⟩
      unfold arcTotalSegs
      rw [Bool.or_eq_true] at hover
      rcases hover with hs | he
      · simp [hbeq, hlt, hs]; omega
      · simp [hbeq, hlt, he]; omega
  have hArcMemRange : ∀ a : ℕ, 1 ≤ a → a ≤ 22 → a ∈ (List.range 22).map (· + 1) := by
    intro a ha1 ha22
    exact List.mem_map.mpr ⟨a - 1, List.mem_range.mpr (by omega), by omega⟩
  have hArcStartNeEnd : ∀ a : ℕ, 1 ≤ a → a ≤ 22 → arcStartCrossing a ≠ arcEndCrossing a := by
    intro a ha1 ha22
    have hall := List.all_eq_true.mp hArcAudit a (hArcMemRange a ha1 ha22)
    rw [Bool.and_eq_true, decide_eq_true_eq] at hall
    exact hall.1
  have hSegsGe3OfNe5Ne18 : ∀ a : ℕ, 1 ≤ a → a ≤ 22 → a ≠ 5 → a ≠ 18 → 3 ≤ arcTotalSegs tc a := by
    intro a ha1 ha22 h5 h18
    have hall := List.all_eq_true.mp hArcAudit a (hArcMemRange a ha1 ha22)
    rw [Bool.and_eq_true] at hall
    have hor := hall.2
    simp [h5, h18] at hor
    exact hSegsOverGe3 a ha1 ha22 (by rw [Bool.or_eq_true]; exact hor)

  
  let qa : SkelVert := SkelVert.arcInt 2 (arc2QaIdx tc)
  let qb : SkelVert := SkelVert.arcInt 2 (arc2QbIdx tc)
  have hQaValid : ValidSkelVert tc qa := by
    dsimp [ValidSkelVert, qa, arc2QaIdx]
    rw [hArc2Segs]
    omega
  have hQbValid : ValidSkelVert tc qb := by
    dsimp [ValidSkelVert, qb, arc2QbIdx]
    rw [hArc2Segs]
    omega
  have hQaNeQb : qa ≠ qb := by
    intro h
    injection h with _ hk
    dsimp [arc2QaIdx, arc2QbIdx] at hk
    omega
  have hArcVertProps : ∀ a : ℕ, 1 ≤ a → a ≤ 22 →
      (arcVertIDs tc a).Nodup ∧
      ∀ v ∈ arcVertIDs tc a,
        ValidSkelVert tc v ∧
        (∀ b, v ≠ SkelVert.box b) ∧
        ((∃ r, v = SkelVert.crossing r) ∨ (∃ k, v = SkelVert.arcInt a k)) := by
    intro a ha1 ha22
    let mid := (List.range (arcTotalSegs tc a - 1)).map (fun j => SkelVert.arcInt a (j + 1))
    have hMidNd : mid.Nodup := by
      refine List.Nodup.map (fun j₁ j₂ h => ?_) (List.nodup_range)
      injection h with _ hk
      omega
    have hMidNotCr : ∀ v ∈ mid, ∀ r, v ≠ SkelVert.crossing r := by
      intro v hv r h
      rcases List.mem_map.mp hv with ⟨j, _, hjeq⟩
      rw [← hjeq] at h
      injection h
    have hSneE : SkelVert.crossing (arcStartCrossing a) ≠ SkelVert.crossing (arcEndCrossing a) := by
      intro h
      injection h with hr
      exact hArcStartNeEnd a ha1 ha22 hr
    refine ⟨?_, ?_⟩
    · change ([SkelVert.crossing (arcStartCrossing a)] ++ mid ++ [SkelVert.crossing (arcEndCrossing a)]).Nodup
      rw [List.nodup_append]
      refine ⟨?_, List.nodup_singleton _, ?_⟩
      · rw [List.nodup_append]
        refine ⟨List.nodup_singleton _, hMidNd, ?_⟩
        intro u hu v hv huv
        rw [List.mem_singleton] at hu
        exact hMidNotCr v hv _ (huv.symm.trans hu)
      · intro u hu v hv huv
        rw [List.mem_singleton] at hv
        rw [List.mem_append, List.mem_singleton] at hu
        rcases hu with rfl | hu
        · exact hSneE (huv.trans hv)
        · exact hMidNotCr u hu _ (huv.trans hv)
    · intro v hv
      unfold arcVertIDs at hv
      rw [List.mem_append, List.mem_append, List.mem_singleton, List.mem_singleton] at hv
      rcases hv with (rfl | hv) | rfl
      · exact ⟨trivial, fun b h => by injection h, Or.inl ⟨_, rfl⟩⟩
      · rcases List.mem_map.mp hv with ⟨j, hj, rfl⟩
        rw [List.mem_range] at hj
        have hM := hSegsPos a ha1 ha22
        exact ⟨⟨ha1, ha22, by omega, by omega⟩, fun b h => by injection h, Or.inr ⟨j + 1, rfl⟩⟩
      · exact ⟨trivial, fun b h => by injection h, Or.inl ⟨_, rfl⟩⟩
  have hArcEdgeHasInt : ∀ a : ℕ, 1 ≤ a → a ≤ 22 → 2 ≤ arcTotalSegs tc a →
      ∀ e ∈ chainAdjPairs (arcVertIDs tc a),
        ∃ k, e.1 = SkelVert.arcInt a k ∨ e.2 = SkelVert.arcInt a k := by
    intro a ha1 ha22 hM2 e he
    let mid := (List.range (arcTotalSegs tc a - 1)).map (fun j => SkelVert.arcInt a (j + 1))
    have hMidLen : 1 ≤ mid.length := by
      simp only [mid, List.length_map, List.length_range]
      omega
    cases hMid : mid with
    | nil => simp [hMid] at hMidLen
    | cons d ds =>
      have hV : arcVertIDs tc a =
          SkelVert.crossing (arcStartCrossing a) :: d :: (ds ++ [SkelVert.crossing (arcEndCrossing a)]) := by
        unfold arcVertIDs
        change ([SkelVert.crossing (arcStartCrossing a)] ++ mid ++ [SkelVert.crossing (arcEndCrossing a)]) = _
        rw [hMid]
        simp [List.append_assoc]
      rw [hV, hChainCons2, List.mem_cons] at he
      have hd_mem : d ∈ mid := by simp [hMid]
      rcases he with rfl | he
      · rcases List.mem_map.mp hd_mem with ⟨j, _, rfl⟩
        exact ⟨j + 1, Or.inr rfl⟩
      · have he1 : e.1 ∈ d :: ds := hChainFst (d :: ds) _ e he
        rw [← hMid] at he1
        rcases List.mem_map.mp he1 with ⟨j, _, hjeq⟩
        exact ⟨j + 1, Or.inl hjeq.symm⟩
  have hInterArcDisj : ∀ a₁ a₂ : ℕ, 1 ≤ a₁ → a₁ ≤ 22 → 1 ≤ a₂ → a₂ ≤ 22 → a₁ ≠ a₂ →
      ∀ e₁ ∈ chainAdjPairs (arcVertIDs tc a₁),
      ∀ e₂ ∈ chainAdjPairs (arcVertIDs tc a₂),
        e₁ ≠ e₂ ∧ e₁ ≠ (e₂.2, e₂.1) := by
    intro a₁ a₂ ha₁1 ha₁22 ha₂1 ha₂22 hne e₁ he₁ e₂ he₂
    have hNotInt1In2 : ∀ k, SkelVert.arcInt a₁ k ∉ arcVertIDs tc a₂ := by
      intro k hmem
      rcases (hArcVertProps a₂ ha₂1 ha₂22).2 _ hmem with ⟨_, _, ⟨r, hr⟩ | ⟨k₂, hk₂⟩⟩
      · injection hr
      · injection hk₂ with ha_eq _; exact hne ha_eq
    have hNotInt2In1 : ∀ k, SkelVert.arcInt a₂ k ∉ arcVertIDs tc a₁ := by
      intro k hmem
      rcases (hArcVertProps a₁ ha₁1 ha₁22).2 _ hmem with ⟨_, _, ⟨r, hr⟩ | ⟨k₁, hk₁⟩⟩
      · injection hr
      · injection hk₁ with ha_eq _; exact hne ha_eq.symm
    have hBoth : ¬ (e₁ = e₂ ∨ e₁ = (e₂.2, e₂.1)) := by
      intro hor
      rcases e₁ with ⟨u₁, v₁⟩
      rcases e₂ with ⟨u₂, v₂⟩
      by_cases hM₁ : 2 ≤ arcTotalSegs tc a₁
      · obtain ⟨k, hk | hk⟩ := hArcEdgeHasInt a₁ ha₁1 ha₁22 hM₁ (u₁, v₁) he₁
        · dsimp only at hk
          rcases hor with h | h <;> injection h with hu hv
          · have hm := (hChainMem _ (u₂, v₂) he₂).1
            rw [← hu, hk] at hm
            exact hNotInt1In2 k hm
          · have hm := (hChainMem _ (u₂, v₂) he₂).2
            rw [← hu, hk] at hm
            exact hNotInt1In2 k hm
        · dsimp only at hk
          rcases hor with h | h <;> injection h with hu hv
          · have hm := (hChainMem _ (u₂, v₂) he₂).2
            rw [← hv, hk] at hm
            exact hNotInt1In2 k hm
          · have hm := (hChainMem _ (u₂, v₂) he₂).1
            rw [← hv, hk] at hm
            exact hNotInt1In2 k hm
      · by_cases hM₂ : 2 ≤ arcTotalSegs tc a₂
        · obtain ⟨k, hk | hk⟩ := hArcEdgeHasInt a₂ ha₂1 ha₂22 hM₂ (u₂, v₂) he₂
          · dsimp only at hk
            rcases hor with h | h <;> injection h with hu hv
            · have hm := (hChainMem _ (u₁, v₁) he₁).1
              rw [hu, hk] at hm
              exact hNotInt2In1 k hm
            · have hm := (hChainMem _ (u₁, v₁) he₁).2
              rw [hv, hk] at hm
              exact hNotInt2In1 k hm
          · dsimp only at hk
            rcases hor with h | h <;> injection h with hu hv
            · have hm := (hChainMem _ (u₁, v₁) he₁).2
              rw [hv, hk] at hm
              exact hNotInt2In1 k hm
            · have hm := (hChainMem _ (u₁, v₁) he₁).1
              rw [hu, hk] at hm
              exact hNotInt2In1 k hm
        · have h1_eq1 : arcTotalSegs tc a₁ = 1 := by have := hSegsPos a₁ ha₁1 ha₁22; omega
          have h2_eq1 : arcTotalSegs tc a₂ = 1 := by have := hSegsPos a₂ ha₂1 ha₂22; omega
          have ha₁_518 : a₁ = 5 ∨ a₁ = 18 := by
            by_contra hnot
            push_neg at hnot
            have := hSegsGe3OfNe5Ne18 a₁ ha₁1 ha₁22 hnot.1 hnot.2
            omega
          have ha₂_518 : a₂ = 5 ∨ a₂ = 18 := by
            by_contra hnot
            push_neg at hnot
            have := hSegsGe3OfNe5Ne18 a₂ ha₂1 ha₂22 hnot.1 hnot.2
            omega
          have he₁_eq : (u₁, v₁) = (SkelVert.crossing (arcStartCrossing a₁), SkelVert.crossing (arcEndCrossing a₁)) := by
            unfold arcVertIDs at he₁
            rw [h1_eq1] at he₁
            change (u₁, v₁) ∈ chainAdjPairs [SkelVert.crossing (arcStartCrossing a₁), SkelVert.crossing (arcEndCrossing a₁)] at he₁
            rw [hChainCons2, hChainSing, List.mem_singleton] at he₁
            exact he₁
          have he₂_eq : (u₂, v₂) = (SkelVert.crossing (arcStartCrossing a₂), SkelVert.crossing (arcEndCrossing a₂)) := by
            unfold arcVertIDs at he₂
            rw [h2_eq1] at he₂
            change (u₂, v₂) ∈ chainAdjPairs [SkelVert.crossing (arcStartCrossing a₂), SkelVert.crossing (arcEndCrossing a₂)] at he₂
            rw [hChainCons2, hChainSing, List.mem_singleton] at he₂
            exact he₂
          dsimp only at hor
          rw [he₁_eq] at hor
          injection he₂_eq with hu₂ hv₂
          rw [hu₂, hv₂] at hor
          have h5_18 :
              arcStartCrossing 5 ≠ arcStartCrossing 18 ∧
              arcStartCrossing 5 ≠ arcEndCrossing 18 ∧
              arcStartCrossing 18 ≠ arcStartCrossing 5 ∧
              arcStartCrossing 18 ≠ arcEndCrossing 5 := by
            decide
          rcases ha₁_518 with rfl | rfl <;> rcases ha₂_518 with rfl | rfl
          · exact hne rfl
          · rcases hor with h | h <;> injection h with h1 _ <;> injection h1 with hr
            · exact h5_18.1 hr
            · exact h5_18.2.1 hr
          · rcases hor with h | h <;> injection h with h1 _ <;> injection h1 with hr
            · exact h5_18.2.2.1 hr
            · exact h5_18.2.2.2 hr
          · exact hne rfl
    exact ⟨fun h => hBoth (Or.inl h), fun h => hBoth (Or.inr h)⟩
  have hKnotEdgesProps :
      (∀ e ∈ skelKnotEdgeIDs tc,
        ValidSkelVert tc e.1 ∧ ValidSkelVert tc e.2 ∧ e.1 ≠ e.2 ∧
        (∀ b, e.1 ≠ SkelVert.box b) ∧ (∀ b, e.2 ≠ SkelVert.box b)) ∧
      (skelKnotEdgeIDs tc).Nodup ∧
      (∀ e ∈ skelKnotEdgeIDs tc, (e.2, e.1) ∉ skelKnotEdgeIDs tc) := by
    have hFlatProps : ∀ (as : List ℕ), as.Nodup → (∀ a ∈ as, 1 ≤ a ∧ a ≤ 22) →
        (as.flatMap (fun a => chainAdjPairs (arcVertIDs tc a))).Nodup ∧
        ∀ e ∈ as.flatMap (fun a => chainAdjPairs (arcVertIDs tc a)),
          (e.2, e.1) ∉ as.flatMap (fun a => chainAdjPairs (arcVertIDs tc a)) := by
      intro as
      induction as with
      | nil => intros; simp
      | cons a tl ih =>
        intro hnd hbounds
        rw [List.nodup_cons] at hnd
        obtain ⟨ha_not, hnd_tl⟩ := hnd
        obtain ⟨ha1, ha22⟩ := hbounds a (by simp)
        obtain ⟨hTlNd, hTlNoRev⟩ := ih hnd_tl (fun x hx => hbounds x (List.mem_cons_of_mem a hx))
        obtain ⟨_, hChNd, hChNoRev⟩ := hChainNodupProps _ (hArcVertProps a ha1 ha22).1
        simp only [List.flatMap_cons]
        refine ⟨List.nodup_append.mpr ⟨hChNd, hTlNd, ?_⟩, ?_⟩
        · intro e₁ he₁ e₂ he₂ heq
          rcases List.mem_flatMap.mp he₂ with ⟨a₂, ha₂, he₂'⟩
          obtain ⟨ha₂1, ha₂22⟩ := hbounds a₂ (List.mem_cons_of_mem a ha₂)
          exact (hInterArcDisj a a₂ ha1 ha22 ha₂1 ha₂22 (fun h => ha_not (h ▸ ha₂)) e₁ he₁ e₂ he₂').1 heq
        · intro e he hrev
          rw [List.mem_append] at he hrev
          rcases he with he | he <;> rcases hrev with hrev | hrev
          · exact hChNoRev e he hrev
          · rcases List.mem_flatMap.mp hrev with ⟨a₂, ha₂, hrev'⟩
            obtain ⟨ha₂1, ha₂22⟩ := hbounds a₂ (List.mem_cons_of_mem a ha₂)
            exact (hInterArcDisj a a₂ ha1 ha22 ha₂1 ha₂22 (fun h => ha_not (h ▸ ha₂)) e he (e.2, e.1) hrev').2 rfl
          · rcases List.mem_flatMap.mp he with ⟨a₂, ha₂, he'⟩
            obtain ⟨ha₂1, ha₂22⟩ := hbounds a₂ (List.mem_cons_of_mem a ha₂)
            exact (hInterArcDisj a a₂ ha1 ha22 ha₂1 ha₂22 (fun h => ha_not (h ▸ ha₂)) (e.2, e.1) hrev e he').2 rfl
          · exact hTlNoRev e he hrev
    have hRangeNd : ((List.range 22).map (· + 1)).Nodup :=
      List.Nodup.map (fun x y h => by omega) List.nodup_range
    have hRangeBounds : ∀ a ∈ (List.range 22).map (· + 1), 1 ≤ a ∧ a ≤ 22 := by
      intro a ha
      rcases List.mem_map.mp ha with ⟨k, hk, rfl⟩
      rw [List.mem_range] at hk
      omega
    obtain ⟨hKNd, hKNoRev⟩ := hFlatProps _ hRangeNd hRangeBounds
    refine ⟨?_, hKNd, hKNoRev⟩
    intro e he
    unfold skelKnotEdgeIDs at he
    rcases List.mem_flatMap.mp he with ⟨a, ha, he_ch⟩
    obtain ⟨ha1, ha22⟩ := hRangeBounds a ha
    obtain ⟨hVNd, hVValid⟩ := hArcVertProps a ha1 ha22
    obtain ⟨h1_mem, h2_mem⟩ := hChainMem _ e he_ch
    exact ⟨(hVValid e.1 h1_mem).1, (hVValid e.2 h2_mem).1,
           (hChainNodupProps _ hVNd).1 e he_ch,
           (hVValid e.1 h1_mem).2.1, (hVValid e.2 h2_mem).2.1⟩
  have hCollarEdgesProps :
      (∀ e ∈ skelCollarEdgeIDs tc,
        ValidSkelVert tc e.1 ∧ ValidSkelVert tc e.2 ∧ e.1 ≠ e.2 ∧
        ∃ b, e.2 = SkelVert.box b) ∧
      (skelCollarEdgeIDs tc).Nodup ∧
      (∀ e ∈ skelCollarEdgeIDs tc, (e.2, e.1) ∉ skelCollarEdgeIDs tc) := by
    let box6 : List (SkelVert × SkelVert) :=
      [(SkelVert.box ⟨5, by decide⟩, SkelVert.box ⟨0, by decide⟩),
       (SkelVert.box ⟨0, by decide⟩, SkelVert.box ⟨1, by decide⟩),
       (SkelVert.box ⟨1, by decide⟩, SkelVert.box ⟨2, by decide⟩),
       (SkelVert.box ⟨2, by decide⟩, SkelVert.box ⟨3, by decide⟩),
       (SkelVert.box ⟨3, by decide⟩, SkelVert.box ⟨4, by decide⟩),
       (SkelVert.box ⟨4, by decide⟩, SkelVert.box ⟨5, by decide⟩)]
    have hBox6 :
        box6.Nodup ∧
        (∀ e ∈ box6, e.1 ≠ e.2 ∧ (e.2, e.1) ∉ box6 ∧
          ∃ b₁ b₂, e.1 = SkelVert.box b₁ ∧ e.2 = SkelVert.box b₂) := by
      decide
    have hColEq : skelCollarEdgeIDs tc =
        (qa, SkelVert.box ⟨0, by decide⟩) :: (qb, SkelVert.box ⟨5, by decide⟩) :: box6 := rfl
    have hSndBox : ∀ e ∈ skelCollarEdgeIDs tc, ∃ b, e.2 = SkelVert.box b := by
      intro e he
      rw [hColEq, List.mem_cons, List.mem_cons] at he
      rcases he with rfl | rfl | he
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · obtain ⟨_, _, _, b₂, _, hb2⟩ := hBox6.2 e he
        exact ⟨b₂, hb2⟩
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      have hb2 := hSndBox e he
      rw [hColEq, List.mem_cons, List.mem_cons] at he
      rcases he with rfl | rfl | he
      · exact ⟨hQaValid, trivial, fun h => by injection h, hb2⟩
      · exact ⟨hQbValid, trivial, fun h => by injection h, hb2⟩
      · obtain ⟨hne, _, b₁, b₂, hb1, hb2'⟩ := hBox6.2 e he
        exact ⟨hb1 ▸ trivial, hb2' ▸ trivial, hne, hb2⟩
    · rw [hColEq, List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, hBox6.1⟩
      · intro hmem
        rw [List.mem_cons] at hmem
        rcases hmem with h | hmem
        · exact hQaNeQb (Prod.ext_iff.mp h).1
        · obtain ⟨_, _, b₁, _, hb1, _⟩ := hBox6.2 _ hmem
          dsimp [qa] at hb1
          injection hb1
      · intro hmem
        obtain ⟨_, _, b₁, _, hb1, _⟩ := hBox6.2 _ hmem
        dsimp [qb] at hb1
        injection hb1
    · intro e he hrev
      rw [hColEq, List.mem_cons, List.mem_cons] at he
      rcases he with rfl | rfl | he
      · obtain ⟨b, hb⟩ := hSndBox _ hrev
        dsimp [qa] at hb
        injection hb
      · obtain ⟨b, hb⟩ := hSndBox _ hrev
        dsimp [qb] at hb
        injection hb
      · rw [hColEq, List.mem_cons, List.mem_cons] at hrev
        obtain ⟨_, hnot6, b₁, b₂, _, hb2⟩ := hBox6.2 e he
        rcases hrev with h | h | hrev
        · have h1 := (Prod.ext_iff.mp h).1
          rw [hb2] at h1
          dsimp [qa] at h1
          injection h1
        · have h1 := (Prod.ext_iff.mp h).1
          rw [hb2] at h1
          dsimp [qb] at h1
          injection h1
        · exact hnot6 hrev
  have hSkelValid : ∀ e ∈ skelEdgeIDs tc, ValidSkelVert tc e.1 ∧ ValidSkelVert tc e.2 ∧ e.1 ≠ e.2 := by
    intro e he
    rw [skelEdgeIDs, List.mem_append] at he
    rcases he with he | he
    · obtain ⟨h1, h2, hne, _, _⟩ := hKnotEdgesProps.1 e he
      exact ⟨h1, h2, hne⟩
    · obtain ⟨h1, h2, hne, _⟩ := hCollarEdgesProps.1 e he
      exact ⟨h1, h2, hne⟩
  have hSkelNodupAndNoRev :
      (skelEdgeIDs tc).Nodup ∧ ∀ e ∈ skelEdgeIDs tc, (e.2, e.1) ∉ skelEdgeIDs tc := by
    refine ⟨List.nodup_append.mpr ⟨hKnotEdgesProps.2.1, hCollarEdgesProps.2.1, ?_⟩, ?_⟩
    · intro e₁ he₁ e₂ he₂ heq
      obtain ⟨_, _, _, _, hnotbox⟩ := hKnotEdgesProps.1 e₁ he₁
      obtain ⟨_, _, _, b, hb⟩ := hCollarEdgesProps.1 e₂ he₂
      exact hnotbox b ((Prod.ext_iff.mp heq).2.trans hb)
    · intro e he hrev
      rw [skelEdgeIDs, List.mem_append] at he hrev
      rcases he with he | he <;> rcases hrev with hrev | hrev
      · exact hKnotEdgesProps.2.2 e he hrev
      · obtain ⟨_, _, _, hnotbox1, _⟩ := hKnotEdgesProps.1 e he
        obtain ⟨_, _, _, b, hb⟩ := hCollarEdgesProps.1 (e.2, e.1) hrev
        exact hnotbox1 b hb
      · obtain ⟨_, _, _, hnotbox1, _⟩ := hKnotEdgesProps.1 (e.2, e.1) hrev
        obtain ⟨_, _, _, b, hb⟩ := hCollarEdgesProps.1 e he
        exact hnotbox1 b hb
      · exact hCollarEdgesProps.2.2 e he hrev
  have hSkelUniq : ∀ i₁ i₂ : Fin (skelEdgeIDs tc).length,
      let e₁ := (skelEdgeIDs tc)[i₁.val]'i₁.isLt
      let e₂ := (skelEdgeIDs tc)[i₂.val]'i₂.isLt
      (e₁ = e₂ ∨ e₁ = (e₂.2, e₂.1)) → i₁ = i₂ := by
    intro i₁ i₂
    dsimp only
    intro hor
    rcases hor with heq | hswap
    · exact Fin.ext ((hSkelNodupAndNoRev.1.getElem_inj_iff).mp heq)
    · exfalso
      have he₁_mem : (skelEdgeIDs tc)[i₁.val]'i₁.isLt ∈ skelEdgeIDs tc := List.getElem_mem _
      have he₂_mem : (skelEdgeIDs tc)[i₂.val]'i₂.isLt ∈ skelEdgeIDs tc := List.getElem_mem _
      rw [hswap] at he₁_mem
      exact hSkelNodupAndNoRev.2 _ he₂_mem he₁_mem

  
  let portArc : ℕ → ℕ := fun p => (diagramAllArcsFlat mirrorConwayDiagram).getD p 0
  let dirCh : ℕ → List SkelVert := fun p =>
    let ch := arcVertIDs tc (portArc p)
    if refPortIn mirrorConwayDiagram p then ch.reverse else ch
  have hPortFacts : ∀ p : ℕ, p < 44 →
      1 ≤ portArc p ∧ portArc p ≤ 22 ∧
      (if refPortIn mirrorConwayDiagram p then (arcEndCrossing (portArc p)).val
       else (arcStartCrossing (portArc p)).val) = p / 4 ∧
      (if refPortIn mirrorConwayDiagram p then (arcStartCrossing (portArc p)).val
       else (arcEndCrossing (portArc p)).val) = (sigmaArcFlat mirrorConwayDiagram p) / 4 ∧
      sigmaArcFlat mirrorConwayDiagram p < 44 := by
    intro p hp
    have hall := List.all_eq_true.mp hPortAudit p (List.mem_range.mpr hp)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
    exact ⟨hall.1.1.1.1, hall.1.1.1.2, hall.1.1.2, hall.1.2, hall.2⟩
  have hDirChProps : ∀ p : ℕ, ∀ hp : p < 44,
      (∃ m : List SkelVert,
        (dirCh p).dropLast = SkelVert.crossing ⟨p / 4, by omega⟩ :: m ∧
        (dirCh p).dropLast ++
          [SkelVert.crossing ⟨(sigmaArcFlat mirrorConwayDiagram p) / 4, by
            have := (hPortFacts p hp).2.2.2.2; omega⟩] = dirCh p) ∧
      ((dirCh p).dropLast).length = arcTotalSegs tc (portArc p) ∧
      ((dirCh p).dropLast).Nodup ∧
      ∀ v ∈ (dirCh p).dropLast,
        ValidSkelVert tc v ∧
        (∀ b, v ≠ SkelVert.box b) ∧
        ((∃ r : Fin 11, v = SkelVert.crossing r ∧ r.val = p / 4) ∨
         (∃ k, v = SkelVert.arcInt (portArc p) k)) := by
    intro p hp
    obtain ⟨ha1, ha22, hStartEq, hEndEq, hSigLt⟩ := hPortFacts p hp
    have hp4 : p / 4 < 11 := by omega
    have hsp4 : (sigmaArcFlat mirrorConwayDiagram p) / 4 < 11 := by omega
    have hM := hSegsPos (portArc p) ha1 ha22
    obtain ⟨hChNd, _⟩ := hArcVertProps (portArc p) ha1 ha22
    let mid := (List.range (arcTotalSegs tc (portArc p) - 1)).map
      (fun j => SkelVert.arcInt (portArc p) (j + 1))
    by_cases href : refPortIn mirrorConwayDiagram p = true
    · 
      simp only [href, ↓reduceIte] at hStartEq hEndEq
      have hs : arcEndCrossing (portArc p) = ⟨p / 4, hp4⟩ := Fin.ext hStartEq
      have he : arcStartCrossing (portArc p) = ⟨(sigmaArcFlat mirrorConwayDiagram p) / 4, hsp4⟩ := Fin.ext hEndEq
      have hdir : dirCh p =
          (SkelVert.crossing ⟨p / 4, hp4⟩ :: mid.reverse) ++
            [SkelVert.crossing ⟨(sigmaArcFlat mirrorConwayDiagram p) / 4, hsp4⟩] := by
        dsimp [dirCh]
        rw [if_pos href]
        unfold arcVertIDs
        rw [hs, he]
        simp [mid, List.reverse_append, List.append_assoc]
      have hdrop : (dirCh p).dropLast = SkelVert.crossing ⟨p / 4, hp4⟩ :: mid.reverse := by
        rw [hdir, List.dropLast_concat]
      refine ⟨⟨mid.reverse, hdrop, by rw [hdrop, ← hdir]⟩, ?_, ?_, ?_⟩
      · rw [hdrop, List.length_cons, List.length_reverse]
        simp only [mid, List.length_map, List.length_range]
        omega
      · have hDirNd : (dirCh p).Nodup := by
          dsimp [dirCh]; rw [if_pos href]; exact List.nodup_reverse.mpr hChNd
        exact hDirNd.sublist (List.dropLast_sublist _)
      · intro v hv
        rw [hdrop, List.mem_cons, List.mem_reverse] at hv
        rcases hv with rfl | hv
        · exact ⟨trivial, fun b h => by injection h, Or.inl ⟨_, rfl, rfl⟩⟩
        · rcases List.mem_map.mp hv with ⟨j, hj, rfl⟩
          rw [List.mem_range] at hj
          exact ⟨⟨ha1, ha22, by omega, by omega⟩, fun b h => by injection h, Or.inr ⟨j + 1, rfl⟩⟩
    · 
      have href_f : refPortIn mirrorConwayDiagram p = false := Bool.eq_false_iff.mpr href
      simp only [href_f, Bool.false_eq_true, ↓reduceIte] at hStartEq hEndEq
      have hs : arcStartCrossing (portArc p) = ⟨p / 4, hp4⟩ := Fin.ext hStartEq
      have he : arcEndCrossing (portArc p) = ⟨(sigmaArcFlat mirrorConwayDiagram p) / 4, hsp4⟩ := Fin.ext hEndEq
      have hdir : dirCh p =
          (SkelVert.crossing ⟨p / 4, hp4⟩ :: mid) ++
            [SkelVert.crossing ⟨(sigmaArcFlat mirrorConwayDiagram p) / 4, hsp4⟩] := by
        dsimp [dirCh]
        rw [if_neg href]
        unfold arcVertIDs
        rw [hs, he]
        rfl
      have hdrop : (dirCh p).dropLast = SkelVert.crossing ⟨p / 4, hp4⟩ :: mid := by
        rw [hdir, List.dropLast_concat]
      refine ⟨⟨mid, hdrop, by rw [hdrop, ← hdir]⟩, ?_, ?_, ?_⟩
      · rw [hdrop, List.length_cons]
        simp only [mid, List.length_map, List.length_range]
        omega
      · have hDirNd : (dirCh p).Nodup := by dsimp [dirCh]; rw [if_neg href]; exact hChNd
        exact hDirNd.sublist (List.dropLast_sublist _)
      · intro v hv
        rw [hdrop, List.mem_cons] at hv
        rcases hv with rfl | hv
        · exact ⟨trivial, fun b h => by injection h, Or.inl ⟨_, rfl, rfl⟩⟩
        · rcases List.mem_map.mp hv with ⟨j, hj, rfl⟩
          rw [List.mem_range] at hj
          exact ⟨⟨ha1, ha22, by omega, by omega⟩, fun b h => by injection h, Or.inr ⟨j + 1, rfl⟩⟩
  have hRawFaceProps : ∀ h : Fin 13,
      3 ≤ (rawFaceVertIDs tc h).length ∧
      (rawFaceVertIDs tc h).Nodup ∧
      ∀ v ∈ rawFaceVertIDs tc h, ValidSkelVert tc v ∧ (∀ b, v ≠ SkelVert.box b) := by
    intro h
    have hall := List.all_eq_true.mp hFaceAudit h (List.mem_finRange h)
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hall
    obtain ⟨⟨⟨⟨⟨hps_ne, hps_lt44⟩, hDivNd⟩, hArcNd⟩, _⟩, hLenCond⟩ := hall
    have hRawEq : rawFaceVertIDs tc h = (mirrorFacePorts h).flatMap (fun p => (dirCh p).dropLast) := rfl
    have hFlatNdAndLen : ∀ qs : List ℕ,
        (∀ q ∈ qs, q < 44) →
        (qs.map (· / 4)).Nodup →
        (qs.map portArc).Nodup →
        qs.length ≤ (qs.flatMap (fun q => (dirCh q).dropLast)).length ∧
        (qs.flatMap (fun q => (dirCh q).dropLast)).Nodup := by
      intro qs
      induction qs with
      | nil => intros; simp
      | cons q tl ih =>
        intro hlt hnd1 hnd2
        have hq : q < 44 := hlt q (by simp)
        rw [List.map_cons, List.nodup_cons] at hnd1 hnd2
        obtain ⟨hTlLen, hTlNd⟩ := ih (fun x hx => hlt x (List.mem_cons_of_mem q hx)) hnd1.2 hnd2.2
        obtain ⟨_, hDLen, hDNd, hDMem⟩ := hDirChProps q hq
        have hM := hSegsPos (portArc q) (hPortFacts q hq).1 (hPortFacts q hq).2.1
        simp only [List.flatMap_cons, List.length_cons, List.length_append]
        refine ⟨by omega, List.nodup_append.mpr ⟨hDNd, hTlNd, ?_⟩⟩
        intro u hu v hv huv
        rcases List.mem_flatMap.mp hv with ⟨q₂, hq₂, hv'⟩
        have hq₂_lt : q₂ < 44 := hlt q₂ (List.mem_cons_of_mem q hq₂)
        obtain ⟨_, _, htag₁⟩ := hDMem u hu
        obtain ⟨_, _, htag₂⟩ := (hDirChProps q₂ hq₂_lt).2.2.2 v hv'
        rw [huv] at htag₁
        rcases htag₁ with ⟨r₁, rfl, hr₁⟩ | ⟨k₁, rfl⟩ <;>
          rcases htag₂ with ⟨r₂, hr₂_eq, hr₂⟩ | ⟨k₂, hk₂_eq⟩
        · injection hr₂_eq with hreq
          have hdiv_eq : q / 4 = q₂ / 4 := by rw [← hr₁, ← hr₂, hreq]
          exact hnd1.1 (List.mem_map.mpr ⟨q₂, hq₂, hdiv_eq.symm⟩)
        · injection hk₂_eq
        · injection hr₂_eq
        · injection hk₂_eq with ha_eq _
          exact hnd2.1 (List.mem_map.mpr ⟨q₂, hq₂, ha_eq.symm⟩)
    obtain ⟨hGePsLen, hRawNd⟩ := hFlatNdAndLen (mirrorFacePorts h) hps_lt44 hDivNd hArcNd
    refine ⟨?_, by rwa [hRawEq], ?_⟩
    · rw [hRawEq]
      rcases hLenCond with h3 | ⟨h2, hover⟩
      · omega
      · cases hps_cases : mirrorFacePorts h with
        | nil => rw [hps_cases] at h2; simp at h2
        | cons p₀ tl =>
          cases tl with
          | nil => rw [hps_cases] at h2; simp at h2
          | cons p₁ rest =>
            have hp₀ : p₀ < 44 := hps_lt44 p₀ (by simp [hps_cases])
            have hp₁ : p₁ < 44 := hps_lt44 p₁ (by simp [hps_cases])
            have hover₀ : (arcStartIsOver (portArc p₀) || arcEndIsOver (portArc p₀)) = true := by
              rw [Bool.or_eq_true]
              simpa [hps_cases, portArc] using hover
            have hM₀ := hSegsOverGe3 (portArc p₀) (hPortFacts p₀ hp₀).1 (hPortFacts p₀ hp₀).2.1 hover₀
            have hM₁ := hSegsPos (portArc p₁) (hPortFacts p₁ hp₁).1 (hPortFacts p₁ hp₁).2.1
            have hL₀ := (hDirChProps p₀ hp₀).2.1
            have hL₁ := (hDirChProps p₁ hp₁).2.1
            simp only [List.flatMap_cons, List.length_append]
            omega
    · intro v hv
      rw [hRawEq] at hv
      rcases List.mem_flatMap.mp hv with ⟨p, hp_mem, hv_d⟩
      obtain ⟨hval, hnb, _⟩ := (hDirChProps p (hps_lt44 p hp_mem)).2.2.2 v hv_d
      exact ⟨hval, hnb⟩
  have hPolyVertsProps : ∀ f : Fin 14,
      3 ≤ (polyVertIDs tc f).length ∧
      (polyVertIDs tc f).Nodup ∧
      ∀ v ∈ polyVertIDs tc f, ValidSkelVert tc v := by
    intro f
    unfold polyVertIDs
    split_ifs with h0 h11 h12
    · obtain ⟨hL, hN, hV⟩ := hRawFaceProps ⟨0, by decide⟩
      exact ⟨hL, hN, fun v hv => (hV v hv).1⟩
    · obtain ⟨hL, hN, hV⟩ := hRawFaceProps ⟨f.val + 1, by omega⟩
      exact ⟨hL, hN, fun v hv => (hV v hv).1⟩
    · refine ⟨by simp, ?_, ?_⟩
      · rw [List.nodup_cons, List.nodup_cons]
        refine ⟨?_, ?_, by decide⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (h | h | h)
          · exact hQaNeQb h
          · dsimp [qa] at h; injection h
          · dsimp [qa] at h; injection h
        · simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (h | h) <;> (dsimp [qb] at h; injection h)
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact hQaValid
        · exact hQbValid
        · trivial
        · trivial
    · 
      let f1 := rawFaceVertIDs tc ⟨1, by decide⟩
      obtain ⟨hf1Len, hf1Nd, hf1Val⟩ := hRawFaceProps ⟨1, by decide⟩
      have hQbEq : arc2QbIdx tc = arc2QaIdx tc + 1 := by
        dsimp [arc2QaIdx, arc2QbIdx]; omega
      have hPart : f1.take (arc2QaIdx tc + 1) ++ f1.drop (arc2QbIdx tc) = f1 := by
        rw [hQbEq]; exact List.take_append_drop _ f1
      let rotF1 := f1.drop (arc2QbIdx tc) ++ f1.take (arc2QaIdx tc + 1)
      have hRotPerm : rotF1.Perm f1 := by
        dsimp [rotF1]
        exact List.perm_append_comm.trans (by rw [hPart])
      have hRotNd : rotF1.Nodup := by
        dsimp [rotF1]
        exact List.nodup_append_comm.mp (hPart.symm ▸ hf1Nd)
      let boxList : List SkelVert :=
        [SkelVert.box ⟨0, by decide⟩, SkelVert.box ⟨1, by decide⟩,
         SkelVert.box ⟨2, by decide⟩, SkelVert.box ⟨3, by decide⟩,
         SkelVert.box ⟨4, by decide⟩, SkelVert.box ⟨5, by decide⟩]
      have hBoxNd : boxList.Nodup := by decide
      refine ⟨?_, List.nodup_append.mpr ⟨hRotNd, hBoxNd, ?_⟩, ?_⟩
      · have hRotLen : rotF1.length = f1.length := hRotPerm.length_eq
        change 3 ≤ (rotF1 ++ boxList).length
        rw [List.length_append, hRotLen]
        have : boxList.length = 6 := rfl
        omega
      · intro u hu v hv huv
        have hu_f1 : u ∈ f1 := hRotPerm.mem_iff.mp hu
        simp only [boxList, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact (hf1Val u hu_f1).2 _ huv
      · intro v hv
        change v ∈ rotF1 ++ boxList at hv
        rw [List.mem_append] at hv
        rcases hv with hv | hv
        · exact (hf1Val v (hRotPerm.mem_iff.mp hv)).1
        · simp only [boxList, List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

  
  have hLinkedFlatten : ∀ (ps : List ℕ) (q : ℕ) (hne : ps ≠ []) (hq : q < 44)
      (hlt : ∀ p ∈ ps, p < 44)
      (hlink : ∀ pq ∈ chainAdjPairs (ps ++ [q]),
        (sigmaArcFlat mirrorConwayDiagram pq.1) / 4 = pq.2 / 4),
      (∃ tail : List SkelVert,
        ps.flatMap (fun p => (dirCh p).dropLast) =
          SkelVert.crossing ⟨(ps.headD 0) / 4, by
            cases hps : ps with
            | nil => exact False.elim (hne hps)
            | cons p₀ _ => simp only [List.headD_cons]; have := hlt p₀ (by simp [hps]); omega⟩ :: tail) ∧
      chainAdjPairs
        ((ps.flatMap (fun p => (dirCh p).dropLast)) ++
          [SkelVert.crossing ⟨q / 4, by omega⟩]) =
        ps.flatMap (fun p => chainAdjPairs (dirCh p)) := by
    intro ps q
    induction ps with
    | nil => intro hne; exact False.elim (hne rfl)
    | cons p₁ tl ih =>
      cases tl with
      | nil =>
        intro _ hq hlt hlink
        have hp₁ : p₁ < 44 := hlt p₁ (by simp)
        obtain ⟨⟨m₁, hdrop₁, hcat₁⟩, _, _, _⟩ := hDirChProps p₁ hp₁
        have hsig_eq : (sigmaArcFlat mirrorConwayDiagram p₁) / 4 = q / 4 := by
          apply hlink (p₁, q)
          change (p₁, q) ∈ chainAdjPairs [p₁, q]
          rw [hChainCons2, hChainSing, List.mem_singleton]
        have hfin_eq :
            (⟨(sigmaArcFlat mirrorConwayDiagram p₁) / 4, by
              have := (hPortFacts p₁ hp₁).2.2.2.2; omega⟩ : Fin 11) =
            ⟨q / 4, by omega⟩ := Fin.ext hsig_eq
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.headD_cons]
        refine ⟨⟨m₁, hdrop₁⟩, ?_⟩
        rw [← hfin_eq, hcat₁]
      | cons p₂ rest =>
        intro _ hq hlt hlink
        have hp₁ : p₁ < 44 := hlt p₁ (by simp)
        have hp₂ : p₂ < 44 := hlt p₂ (by simp)
        have hlink12 : (sigmaArcFlat mirrorConwayDiagram p₁) / 4 = p₂ / 4 := by
          apply hlink (p₁, p₂)
          change (p₁, p₂) ∈ chainAdjPairs (p₁ :: p₂ :: (rest ++ [q]))
          rw [hChainCons2]
          simp
        have hlink_rest : ∀ pq ∈ chainAdjPairs ((p₂ :: rest) ++ [q]),
            (sigmaArcFlat mirrorConwayDiagram pq.1) / 4 = pq.2 / 4 := by
          intro pq hpq
          apply hlink pq
          change pq ∈ chainAdjPairs (p₁ :: p₂ :: (rest ++ [q]))
          rw [hChainCons2]
          exact List.mem_cons_of_mem _ hpq
        obtain ⟨⟨tail₂, hhead₂⟩, hih⟩ :=
          ih (List.cons_ne_nil _ _) hq (fun x hx => hlt x (List.mem_cons_of_mem p₁ hx)) hlink_rest
        obtain ⟨⟨m₁, hdrop₁, hcat₁⟩, _, _, _⟩ := hDirChProps p₁ hp₁
        have hfin12 :
            (⟨(sigmaArcFlat mirrorConwayDiagram p₁) / 4, by
              have := (hPortFacts p₁ hp₁).2.2.2.2; omega⟩ : Fin 11) =
            ⟨p₂ / 4, by omega⟩ := Fin.ext hlink12
        simp only [List.headD_cons] at hhead₂
        refine ⟨⟨m₁ ++ ((p₂ :: rest).flatMap (fun p => (dirCh p).dropLast)), ?_⟩, ?_⟩
        · simp only [List.flatMap_cons, List.headD_cons, hdrop₁, List.cons_append]
        · change chainAdjPairs
              (((dirCh p₁).dropLast ++ (p₂ :: rest).flatMap (fun p => (dirCh p).dropLast)) ++
                [SkelVert.crossing ⟨q / 4, by omega⟩]) =
            chainAdjPairs (dirCh p₁) ++ (p₂ :: rest).flatMap (fun p => chainAdjPairs (dirCh p))
          rw [List.append_assoc, hhead₂, List.cons_append, hChainSplice]
          rw [← hfin12, hcat₁, hfin12, ← List.cons_append, ← hhead₂, hih]
  have hRawCyc : ∀ h : Fin 13,
      cycAdjPairs (rawFaceVertIDs tc h) =
        (mirrorFacePorts h).flatMap (fun p => chainAdjPairs (dirCh p)) := by
    intro h
    have hall := List.all_eq_true.mp hFaceAudit h (List.mem_finRange h)
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hall
    obtain ⟨⟨⟨⟨⟨hps_ne, hps_lt44⟩, _⟩, _⟩, hlink⟩, _⟩ := hall
    have hq_mem : (mirrorFacePorts h).headD 0 ∈ mirrorFacePorts h := by
      cases hps : mirrorFacePorts h with
      | nil => exact False.elim (hps_ne hps)
      | cons p₀ _ => simp
    have hq_lt : (mirrorFacePorts h).headD 0 < 44 := hps_lt44 _ hq_mem
    obtain ⟨⟨tail, hhead⟩, hflat⟩ :=
      hLinkedFlatten (mirrorFacePorts h) ((mirrorFacePorts h).headD 0) hps_ne hq_lt hps_lt44 hlink
    change cycAdjPairs ((mirrorFacePorts h).flatMap (fun p => (dirCh p).dropLast)) = _
    rw [hhead, hCycCons, ← hhead, hflat]
  let C_cancel : List (SkelVert × SkelVert) :=
    [(qa, SkelVert.box ⟨0, by decide⟩),
     (SkelVert.box ⟨0, by decide⟩, qa),
     (qb, SkelVert.box ⟨5, by decide⟩),
     (SkelVert.box ⟨5, by decide⟩, qb)]
  let B_6 : List (SkelVert × SkelVert) :=
    [(SkelVert.box ⟨4, by decide⟩, SkelVert.box ⟨5, by decide⟩),
     (SkelVert.box ⟨5, by decide⟩, SkelVert.box ⟨0, by decide⟩),
     (SkelVert.box ⟨0, by decide⟩, SkelVert.box ⟨1, by decide⟩),
     (SkelVert.box ⟨1, by decide⟩, SkelVert.box ⟨2, by decide⟩),
     (SkelVert.box ⟨2, by decide⟩, SkelVert.box ⟨3, by decide⟩),
     (SkelVert.box ⟨3, by decide⟩, SkelVert.box ⟨4, by decide⟩)]
  have hCollarSplicePerm :
      (cycAdjPairs (polyVertIDs tc ⟨12, by decide⟩) ++
       cycAdjPairs (polyVertIDs tc ⟨13, by decide⟩)).Perm
        (cycAdjPairs (rawFaceVertIDs tc ⟨1, by decide⟩) ++ C_cancel ++ B_6) := by
    let f1 := rawFaceVertIDs tc ⟨1, by decide⟩
    have hf1_eq : f1 = (dirCh 1).dropLast ++ (dirCh 7).dropLast := by
      change ([1, 7] : List ℕ).flatMap (fun p => (dirCh p).dropLast) = _
      simp
    have hp1A : portArc 1 = 2 := by decide
    have hp1Ref : refPortIn mirrorConwayDiagram 1 = false := by decide
    have hd1_eq : (dirCh 1).dropLast =
        SkelVert.crossing (arcStartCrossing 2) ::
          (List.range (arcTotalSegs tc 2 - 1)).map (fun j => SkelVert.arcInt 2 (j + 1)) := by
      have hch1 : dirCh 1 = arcVertIDs tc 2 := by
        dsimp [dirCh]; rw [hp1Ref, if_neg Bool.false_ne_true, hp1A]
      rw [hch1]
      unfold arcVertIDs
      rw [List.dropLast_concat]
      rfl
    have hd1_len : ((dirCh 1).dropLast).length = arcTotalSegs tc 2 := by
      rw [hd1_eq, List.length_cons, List.length_map, List.length_range, hArc2Segs]
      omega
    have hd1_get : ∀ k : ℕ, 1 ≤ k → ∀ hk : k < ((dirCh 1).dropLast).length,
        f1[k]'(by rw [hf1_eq, List.length_append]; omega) = SkelVert.arcInt 2 k := by
      intro k hk1 hk
      have hf1_left : f1[k]'(by rw [hf1_eq, List.length_append]; omega) = ((dirCh 1).dropLast)[k]'hk := by
        simp only [hf1_eq]
        exact List.getElem_append_left hk
      rw [hf1_left]
      cases k with
      | zero => omega
      | succ j =>
        simp only [hd1_eq, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
    let idx := arc2QaIdx tc
    have hidx_pos : 1 ≤ idx := by dsimp [idx, arc2QaIdx]; omega
    have hQbEq : arc2QbIdx tc = idx + 1 := by dsimp [idx, arc2QaIdx, arc2QbIdx]; omega
    have hidx1_lt_d1 : idx + 1 < ((dirCh 1).dropLast).length := by
      rw [hd1_len, hArc2Segs]; dsimp [idx, arc2QaIdx]; omega
    have hidx1_lt_f1 : idx + 1 < f1.length := by
      rw [hf1_eq, List.length_append]; omega
    have hidx_lt_f1 : idx < f1.length := by omega
    have hf1_qa : f1[idx]'hidx_lt_f1 = qa := hd1_get idx hidx_pos (by omega)
    have hf1_qb : f1[idx + 1]'hidx1_lt_f1 = qb :=
      (hd1_get (idx + 1) (by omega) hidx1_lt_d1).trans (by dsimp [qb]; rw [hQbEq])
    let A_pre := f1.take idx
    let B_suf := f1.drop (idx + 2)
    have hApre_len : A_pre.length = idx := List.length_take_of_le (by omega)
    cases hA : A_pre with
    | nil => simp [hA] at hApre_len; omega
    | cons u₀ A_mid =>
      have hTakeIdx1 : f1.take (idx + 1) = (u₀ :: A_mid) ++ [qa] := by
        rw [← List.take_concat_get' f1 idx hidx_lt_f1, hf1_qa, ← hA]
      have hDropIdx1 : f1.drop (idx + 1) = qb :: B_suf := by
        rw [List.drop_eq_getElem_cons hidx1_lt_f1, hf1_qb]
      have hf1_split : f1 = ((u₀ :: A_mid) ++ [qa]) ++ (qb :: B_suf) := by
        rw [← hTakeIdx1, ← hDropIdx1, List.take_append_drop]
      let X₁ := chainAdjPairs ((u₀ :: A_mid) ++ [qa])
      let X₂ := chainAdjPairs (qb :: B_suf ++ [u₀])
      have hCycF1 : cycAdjPairs f1 = X₁ ++ [(qa, qb)] ++ X₂ := by
        have hf1_cons : f1 = u₀ :: (A_mid ++ [qa] ++ (qb :: B_suf)) := by
          rw [hf1_split]; simp [List.append_assoc]
        have harg : (u₀ :: (A_mid ++ [qa] ++ (qb :: B_suf))) ++ [u₀] =
            ((u₀ :: A_mid) ++ [qa]) ++ qb :: (B_suf ++ [u₀]) := by
          simp [List.append_assoc]
        have harg2 : ((u₀ :: A_mid) ++ [qa]) ++ [qb] = (u₀ :: A_mid) ++ qa :: [qb] := by
          simp [List.append_assoc]
        rw [hf1_cons, hCycCons, harg, hChainSplice, harg2, hChainSplice, hChainCons2, hChainSing]
        simp only [X₁, X₂, List.cons_append]
      have hQ12_eq : polyVertIDs tc ⟨12, by decide⟩ =
          [qa, qb, SkelVert.box ⟨5, by decide⟩, SkelVert.box ⟨0, by decide⟩] := rfl
      have hCycQ12 : cycAdjPairs (polyVertIDs tc ⟨12, by decide⟩) =
          [(qa, qb),
           (qb, SkelVert.box ⟨5, by decide⟩),
           (SkelVert.box ⟨5, by decide⟩, SkelVert.box ⟨0, by decide⟩),
           (SkelVert.box ⟨0, by decide⟩, qa)] := by
        rw [hQ12_eq, hCycCons]
        simp only [List.cons_append, List.nil_append, hChainCons2, hChainSing]
      have hQ13_eq : polyVertIDs tc ⟨13, by decide⟩ =
          (qb :: B_suf) ++ ((u₀ :: A_mid) ++ [qa]) ++
            [SkelVert.box ⟨0, by decide⟩, SkelVert.box ⟨1, by decide⟩,
             SkelVert.box ⟨2, by decide⟩, SkelVert.box ⟨3, by decide⟩,
             SkelVert.box ⟨4, by decide⟩, SkelVert.box ⟨5, by decide⟩] := by
        change f1.drop (arc2QbIdx tc) ++ f1.take (idx + 1) ++ _ = _
        rw [hQbEq, hDropIdx1, hTakeIdx1]
      have hCycQ13 : cycAdjPairs (polyVertIDs tc ⟨13, by decide⟩) =
          X₂ ++ X₁ ++
            [(qa, SkelVert.box ⟨0, by decide⟩),
             (SkelVert.box ⟨0, by decide⟩, SkelVert.box ⟨1, by decide⟩),
             (SkelVert.box ⟨1, by decide⟩, SkelVert.box ⟨2, by decide⟩),
             (SkelVert.box ⟨2, by decide⟩, SkelVert.box ⟨3, by decide⟩),
             (SkelVert.box ⟨3, by decide⟩, SkelVert.box ⟨4, by decide⟩),
             (SkelVert.box ⟨4, by decide⟩, SkelVert.box ⟨5, by decide⟩),
             (SkelVert.box ⟨5, by decide⟩, qb)] := by
        have hQ13_cons : polyVertIDs tc ⟨13, by decide⟩ =
            qb :: (B_suf ++ (u₀ :: A_mid) ++ [qa] ++
              [SkelVert.box ⟨0, by decide⟩, SkelVert.box ⟨1, by decide⟩,
               SkelVert.box ⟨2, by decide⟩, SkelVert.box ⟨3, by decide⟩,
               SkelVert.box ⟨4, by decide⟩, SkelVert.box ⟨5, by decide⟩]) := by
          rw [hQ13_eq]; simp [List.append_assoc]
        have harg : (qb :: (B_suf ++ (u₀ :: A_mid) ++ [qa] ++
              [SkelVert.box ⟨0, by decide⟩, SkelVert.box ⟨1, by decide⟩,
               SkelVert.box ⟨2, by decide⟩, SkelVert.box ⟨3, by decide⟩,
               SkelVert.box ⟨4, by decide⟩, SkelVert.box ⟨5, by decide⟩])) ++ [qb] =
            (qb :: B_suf) ++ u₀ :: (A_mid ++ qa ::
              [SkelVert.box ⟨0, by decide⟩, SkelVert.box ⟨1, by decide⟩,
               SkelVert.box ⟨2, by decide⟩, SkelVert.box ⟨3, by decide⟩,
               SkelVert.box ⟨4, by decide⟩, SkelVert.box ⟨5, by decide⟩, qb]) := by
          simp [List.append_assoc]
        have harg2 : u₀ :: (A_mid ++ qa ::
              [SkelVert.box ⟨0, by decide⟩, SkelVert.box ⟨1, by decide⟩,
               SkelVert.box ⟨2, by decide⟩, SkelVert.box ⟨3, by decide⟩,
               SkelVert.box ⟨4, by decide⟩, SkelVert.box ⟨5, by decide⟩, qb]) =
            (u₀ :: A_mid) ++ qa ::
              [SkelVert.box ⟨0, by decide⟩, SkelVert.box ⟨1, by decide⟩,
               SkelVert.box ⟨2, by decide⟩, SkelVert.box ⟨3, by decide⟩,
               SkelVert.box ⟨4, by decide⟩, SkelVert.box ⟨5, by decide⟩, qb] := by
          simp [List.append_assoc]
        rw [hQ13_cons, hCycCons, harg, hChainSplice]
        change X₂ ++ chainAdjPairs (u₀ :: (A_mid ++ qa ::
            [SkelVert.box ⟨0, by decide⟩, SkelVert.box ⟨1, by decide⟩,
             SkelVert.box ⟨2, by decide⟩, SkelVert.box ⟨3, by decide⟩,
             SkelVert.box ⟨4, by decide⟩, SkelVert.box ⟨5, by decide⟩, qb])) = _
        rw [harg2, hChainSplice, List.append_assoc]
        simp only [hChainCons2, hChainSing]
        rfl
      change (cycAdjPairs (polyVertIDs tc ⟨12, by decide⟩) ++
              cycAdjPairs (polyVertIDs tc ⟨13, by decide⟩)).Perm
             (cycAdjPairs f1 ++ C_cancel ++ B_6)
      rw [hCycQ12, hCycQ13, hCycF1, List.perm_iff_count]
      intro e
      simp only [C_cancel, B_6, List.count_append, List.count_cons, List.count_nil]
      omega
  have hPermFlatMap : ∀ {α β : Type} (l₁ l₂ : List α) (g : α → List β),
      l₁.Perm l₂ → (l₁.flatMap g).Perm (l₂.flatMap g) := by
    intro α β l₁ l₂ g hp
    induction hp with
    | nil => exact List.Perm.refl _
    | cons x _ ih => exact ih.append_left (g x)
    | swap x y l =>
      simp only [List.flatMap_cons, ← List.append_assoc]
      exact List.perm_append_comm.append_right _
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hMasterPerm :
      ((List.finRange 14).flatMap (fun f => cycAdjPairs (polyVertIDs tc f))).Perm
        (skelKnotEdgeIDs tc ++ (skelKnotEdgeIDs tc).map Prod.swap ++ C_cancel ++ B_6) := by
    have hFin14 : List.finRange 14 =
        [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
         ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩,
         ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩,
         ⟨12, by decide⟩, ⟨13, by decide⟩] := by decide
    have hFin13 : List.finRange 13 =
        [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
         ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩,
         ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩,
         ⟨12, by decide⟩] := by decide
    have hStep1 :
        ((List.finRange 14).flatMap (fun f => cycAdjPairs (polyVertIDs tc f))).Perm
          (((List.finRange 13).flatMap (fun h => cycAdjPairs (rawFaceVertIDs tc h))) ++ C_cancel ++ B_6) := by
      rw [hFin14, hFin13, List.perm_iff_count]
      intro e
      have hcnt1213 := hCollarSplicePerm.count_eq e
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append] at hcnt1213 ⊢
      change
        List.count e (cycAdjPairs (rawFaceVertIDs tc ⟨0, by decide⟩)) +
        (List.count e (cycAdjPairs (rawFaceVertIDs tc ⟨2, by decide⟩)) +
         (List.count e (cycAdjPairs (rawFaceVertIDs tc ⟨3, by decide⟩)) +
          (List.count e (cycAdjPairs (rawFaceVertIDs tc ⟨4, by decide⟩)) +
           (List.count e (cycAdjPairs (rawFaceVertIDs tc ⟨5, by decide⟩)) +
            (List.count e (cycAdjPairs (rawFaceVertIDs tc ⟨6, by decide⟩)) +
             (List.count e (cycAdjPairs (rawFaceVertIDs tc ⟨7, by decide⟩)) +
              (List.count e (cycAdjPairs (rawFaceVertIDs tc ⟨8, by decide⟩)) +
               (List.count e (cycAdjPairs (rawFaceVertIDs tc ⟨9, by decide⟩)) +
                (List.count e (cycAdjPairs (rawFaceVertIDs tc ⟨10, by decide⟩)) +
                 (List.count e (cycAdjPairs (rawFaceVertIDs tc ⟨11, by decide⟩)) +
                  (List.count e (cycAdjPairs (rawFaceVertIDs tc ⟨12, by decide⟩)) +
                   (List.count e (cycAdjPairs (polyVertIDs tc ⟨12, by decide⟩)) +
                    List.count e (cycAdjPairs (polyVertIDs tc ⟨13, by decide⟩)))))))))))))) = _
      omega
    have hRawFlat :
        (List.finRange 13).flatMap (fun h => cycAdjPairs (rawFaceVertIDs tc h)) =
          ((List.finRange 13).flatMap mirrorFacePorts).flatMap (fun p => chainAdjPairs (dirCh p)) := by
      rw [List.flatMap_assoc]
      congr 1
      funext h
      exact hRawCyc h
    have hStep2 :
        (((List.finRange 13).flatMap mirrorFacePorts).flatMap (fun p => chainAdjPairs (dirCh p))).Perm
          (((List.range 22).map (· + 1)).flatMap
            (fun a => chainAdjPairs (dirCh (fwdPort a)) ++ chainAdjPairs (dirCh (revPort a)))) := by
      refine (hPermFlatMap _ _ (fun p => chainAdjPairs (dirCh p)) hPortPermAudit.1).trans ?_
      rw [List.flatMap_assoc]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact List.Perm.refl _
    have hStep3 :
        (((List.range 22).map (· + 1)).flatMap
          (fun a => chainAdjPairs (dirCh (fwdPort a)) ++ chainAdjPairs (dirCh (revPort a)))).Perm
          (skelKnotEdgeIDs tc ++ (skelKnotEdgeIDs tc).map Prod.swap) := by
      have hSplitPerm : ∀ (as : List ℕ),
          (∀ a ∈ as, a ∈ (List.range 22).map (· + 1)) →
          (as.flatMap (fun a => chainAdjPairs (dirCh (fwdPort a)) ++ chainAdjPairs (dirCh (revPort a)))).Perm
            (as.flatMap (fun a => chainAdjPairs (arcVertIDs tc a)) ++
             as.flatMap (fun a => (chainAdjPairs (arcVertIDs tc a)).map Prod.swap)) := by
        intro as
        induction as with
        | nil => intros; exact List.Perm.refl _
        | cons a tl ih =>
          intro hmem
          have ha := List.all_eq_true.mp hPortPermAudit.2 a (hmem a (by simp))
          simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
          obtain ⟨⟨⟨hfA, hfRef⟩, hrA⟩, hrRef⟩ := ha
          have hFwdEq : dirCh (fwdPort a) = arcVertIDs tc a := by
            dsimp [dirCh, portArc]; rw [hfRef, if_neg Bool.false_ne_true, hfA]
          have hRevEq : dirCh (revPort a) = (arcVertIDs tc a).reverse := by
            dsimp [dirCh, portArc]; rw [hrRef, if_pos rfl, hrA]
          have hRevPerm :
              (chainAdjPairs (dirCh (revPort a))).Perm
                ((chainAdjPairs (arcVertIDs tc a)).map Prod.swap) := by
            rw [hRevEq, hChainRev]
            exact (List.reverse_perm _).map Prod.swap
          have hih := ih (fun x hx => hmem x (List.mem_cons_of_mem a hx))
          simp only [List.flatMap_cons, hFwdEq]
          rw [List.perm_iff_count]
          intro e
          have hc1 := hRevPerm.count_eq e
          have hc2 := hih.count_eq e
          simp only [List.count_append] at hc1 hc2 ⊢
          omega
      have hMain := hSplitPerm ((List.range 22).map (· + 1)) (fun _ h => h)
      unfold skelKnotEdgeIDs
      rw [List.map_flatMap]
      exact hMain
    exact hStep1.trans
      (((hRawFlat ▸ hStep2).trans hStep3).append_right C_cancel |>.append_right B_6)

  
  refine ⟨⟨hSkelValid, hSkelUniq, ?_, ?_⟩, ?_⟩
  · 
    intro f
    obtain ⟨hL, hN, hV⟩ := hPolyVertsProps f
    refine ⟨hL, hN, hV, ?_⟩
    intro i
    dsimp only
    let u := (polyVertIDs tc f)[i.val]'i.isLt
    let v := (polyVertIDs tc f)[(i.val + 1) % (polyVertIDs tc f).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    change (u, v) ∈ skelEdgeIDs tc ∨ (v, u) ∈ skelEdgeIDs tc
    have huv_cyc : (u, v) ∈ cycAdjPairs (polyVertIDs tc f) :=
      List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    have huv_all : (u, v) ∈ (List.finRange 14).flatMap (fun g => cycAdjPairs (polyVertIDs tc g)) :=
      List.mem_flatMap.mpr ⟨f, List.mem_finRange f, huv_cyc⟩
    have huv_rhs := hMasterPerm.mem_iff.mp huv_all
    rw [List.mem_append, List.mem_append, List.mem_append] at huv_rhs
    rcases huv_rhs with ((hK | hKS) | hC) | hB
    · exact Or.inl (List.mem_append_left _ hK)
    · rcases List.mem_map.mp hKS with ⟨⟨a', b'⟩, hab', heq⟩
      dsimp [Prod.swap] at heq
      injection heq with hu_eq hv_eq
      rw [← hu_eq, ← hv_eq]
      exact Or.inr (List.mem_append_left _ hab')
    · simp only [C_cancel, List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with h | h | h | h <;> injection h with hu_eq hv_eq <;> rw [hu_eq, hv_eq]
      · exact Or.inl (List.mem_append_right _ (by simp [skelCollarEdgeIDs, qa]))
      · exact Or.inr (List.mem_append_right _ (by simp [skelCollarEdgeIDs, qa]))
      · exact Or.inl (List.mem_append_right _ (by simp [skelCollarEdgeIDs, qb]))
      · exact Or.inr (List.mem_append_right _ (by simp [skelCollarEdgeIDs, qb]))
    · simp only [B_6, List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with h | h | h | h | h | h <;> injection h with hu_eq hv_eq <;> rw [hu_eq, hv_eq] <;>
        exact Or.inl (List.mem_append_right _ (by simp [skelCollarEdgeIDs]))
  · 
    intro e he
    have he_rhs : e ∈ skelKnotEdgeIDs tc ++ (skelKnotEdgeIDs tc).map Prod.swap ++ C_cancel ++ B_6 := by
      rw [skelEdgeIDs, List.mem_append] at he
      rw [List.mem_append, List.mem_append, List.mem_append]
      rcases he with he | he
      · exact Or.inl (Or.inl (Or.inl he))
      · simp only [skelCollarEdgeIDs, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (Or.inr (by simp [C_cancel, qa]))
        · exact Or.inl (Or.inr (by simp [C_cancel, qb]))
        · exact Or.inr (by simp [B_6])
        · exact Or.inr (by simp [B_6])
        · exact Or.inr (by simp [B_6])
        · exact Or.inr (by simp [B_6])
        · exact Or.inr (by simp [B_6])
        · exact Or.inr (by simp [B_6])
    have he_all := hMasterPerm.symm.mem_iff.mp he_rhs
    rcases List.mem_flatMap.mp he_all with ⟨f, _, he_cyc⟩
    rcases List.mem_map.mp he_cyc with ⟨i, _, he_eq⟩
    exact ⟨f, i, Or.inl he_eq.symm⟩
  · 
    intro eval x hAnti
    let g : SkelVert × SkelVert → ℤ := fun uv => edgeCrossInt (eval uv.1) (eval uv.2) x
    have hwRayEq : ∀ L : List SkelVert, wRay (L.map eval) x = ((cycAdjPairs L).map g).sum := by
      intro L
      unfold wRay
      congr 1
      apply List.ext_getElem
      · simp [cycAdjPairs]
      · intro k hk₁ hk₂
        have hk : k < L.length := by simpa [cycAdjPairs] using hk₂
        have hk1_mod : (k + 1) % L.length < L.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hk)
        simp only [cycAdjPairs, g, List.getElem_map, hFinRangeVal]
        have hmod_eq : (k + 1) % (L.map eval).length = (k + 1) % L.length := by
          rw [List.length_map]
        rw [hGetCongr L _ hk1_mod hmod_eq]
    have hFlatSum : ∀ fs : List (Fin 14),
        (fs.map (fun f => wRay ((polyVertIDs tc f).map eval) x)).sum =
          (((fs.flatMap (fun f => cycAdjPairs (polyVertIDs tc f))).map g)).sum := by
      intro fs
      induction fs with
      | nil => rfl
      | cons f tl ih =>
        simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append]
        rw [hwRayEq, ih]
    have hCancelKnot : ∀ L : List (SkelVert × SkelVert),
        (L.map g).sum + ((L.map Prod.swap).map g).sum = 0 := by
      intro L
      induction L with
      | nil => simp
      | cons uv tl ih =>
        simp only [List.map_cons, List.sum_cons, Prod.swap]
        have hswap : g (uv.2, uv.1) = -g uv := hAnti (eval uv.1) (eval uv.2)
        omega
    rw [hFlatSum, (hMasterPerm.map g).sum_eq]
    simp only [List.map_append, List.sum_append]
    have hKnotZero := hCancelKnot (skelKnotEdgeIDs tc)
    have hCancelCollar : (C_cancel.map g).sum = 0 := by
      simp only [C_cancel, g, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      have h1 := hAnti (eval qa) (eval (SkelVert.box ⟨0, by decide⟩))
      have h2 := hAnti (eval qb) (eval (SkelVert.box ⟨5, by decide⟩))
      omega
    have hB6Sum :
        (B_6.map g).sum =
          edgeCrossInt (eval (SkelVert.box ⟨4, by decide⟩)) (eval (SkelVert.box ⟨5, by decide⟩)) x +
          edgeCrossInt (eval (SkelVert.box ⟨5, by decide⟩)) (eval (SkelVert.box ⟨0, by decide⟩)) x +
          edgeCrossInt (eval (SkelVert.box ⟨0, by decide⟩)) (eval (SkelVert.box ⟨1, by decide⟩)) x +
          edgeCrossInt (eval (SkelVert.box ⟨1, by decide⟩)) (eval (SkelVert.box ⟨2, by decide⟩)) x +
          edgeCrossInt (eval (SkelVert.box ⟨2, by decide⟩)) (eval (SkelVert.box ⟨3, by decide⟩)) x +
          edgeCrossInt (eval (SkelVert.box ⟨3, by decide⟩)) (eval (SkelVert.box ⟨4, by decide⟩)) x := by
      simp only [B_6, g, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
    omega

