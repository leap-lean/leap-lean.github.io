import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part76

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem ear_shell_bdry_and_vertex_hull_intersections : ∀ (hWind : WindingEngineSpec),
      (∀ (Q : List (ℝ × ℝ)), IsSimplePoly2D Q →
        ∃ (ε : ℤ) (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
          PolyTriangulationData Q ε tris) →
      ∀ (P : List (ℝ × ℝ))
        (ear_idx : List (Fin P.length × Fin P.length × Fin P.length))
        (rk : Fin P.length → ℕ),
        IsSimplePoly2D P →
        EarShellSpec P ear_idx rk →
        (∀ i j : Fin P.length, P[i.val]'i.isLt = P[j.val]'j.isLt → i = j) ∧
        (∀ i : Fin P.length, ∀ t ∈ ear_idx,
          P[i.val]'i.isLt ∈ triHull2D (eval2DTri P t) →
          (i = t.1 ∨ i = t.2.1 ∨ i = t.2.2)) ∧
        (∀ j : Fin P.length, ∀ t ∈ ear_idx,
          let jn : Fin P.length :=
            ⟨(j.val + 1) % P.length, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
          triHull2D (eval2DTri P t) ∩
              segment ℝ (P[j.val]'j.isLt) (P[jn.val]'jn.isLt) =
            convexHull ℝ
              (({P[t.1.val]'t.1.isLt, P[t.2.1.val]'t.2.1.isLt, P[t.2.2.val]'t.2.2.isLt} :
                  Set (ℝ × ℝ)) ∩
                {P[j.val]'j.isLt, P[jn.val]'jn.isLt})) :=
by
  intro hWind hTriEx P ear_idx rk hSimp hEar
  have hm3 : 3 ≤ P.length := hSimp.1
  have hm_pos : 0 < P.length := by omega
  obtain ⟨hEarLen, hPT, hConf, _⟩ := hEar

  let getP : Fin P.length → ℝ × ℝ := fun u => P[u.val]'u.isLt
  let nextIdx : Fin P.length → Fin P.length :=
    fun u => ⟨(u.val + 1) % P.length, Nat.mod_lt _ hm_pos⟩
  let edgeAt : Fin P.length → Set (ℝ × ℝ) :=
    fun u => segment ℝ (getP u) (getP (nextIdx u))

  have hVertInc : ∀ i k : Fin P.length,
      P[i.val]'i.isLt ∈
        segment ℝ (P[k.val]'k.isLt)
          (P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) ↔
        (i.val = k.val ∨ i.val = (k.val + 1) % P.length) := by
    intro i k
    constructor
    · intro hi_mem
      by_contra hNot
      have hik : i.val ≠ k.val := fun h => hNot (Or.inl h)
      have hikn : i.val ≠ (k.val + 1) % P.length := fun h => hNot (Or.inr h)
      have hi_self : getP i ∈ edgeAt i := left_mem_segment ℝ _ _
      by_cases hin_k : (i.val + 1) % P.length = k.val
      · have hkn_eq : (k.val + 1) % P.length = (i.val + 2) % P.length := by
          calc (k.val + 1) % P.length
              = ((i.val + 1) % P.length + 1) % P.length := by rw [hin_k]
            _ = (i.val + 1 + 1) % P.length := Nat.mod_add_mod _ _ _
            _ = (i.val + 2) % P.length := rfl
        let in2 : Fin P.length := ⟨(i.val + 2) % P.length, Nat.mod_lt _ hm_pos⟩
        have h1 : getP k = getP (nextIdx i) :=
          congrArg getP (Fin.ext hin_k.symm)
        have h2 : getP (nextIdx k) = getP in2 :=
          congrArg getP (Fin.ext hkn_eq)
        have hi_mem2 : getP i ∈ segment ℝ (getP (nextIdx i)) (getP in2) := by
          simpa only [getP, nextIdx, in2, h1, h2] using hi_mem
        have hEqNext : getP i = getP (nextIdx i) :=
          Set.mem_singleton_iff.mp (hSimp.2.2.1 i ⟨hi_self, hi_mem2⟩)
        exact hSimp.2.1 i hEqNext
      · exact Set.disjoint_left.mp
          (hSimp.2.2.2 i k hik hin_k (Ne.symm hikn)) hi_self hi_mem
    · rintro (hik | hikn)
      · have hEq : getP i = getP k := congrArg getP (Fin.ext hik)
        change getP i ∈ segment ℝ (getP k) (getP (nextIdx k))
        rw [hEq]
        exact left_mem_segment ℝ _ _
      · have hEq : getP i = getP (nextIdx k) := congrArg getP (Fin.ext hikn)
        change getP i ∈ segment ℝ (getP k) (getP (nextIdx k))
        rw [hEq]
        exact right_mem_segment ℝ _ _

  have hP_inj : ∀ i j : Fin P.length, P[i.val]'i.isLt = P[j.val]'j.isLt → i = j := by
    intro i j hEq
    have hi_mem : getP i ∈ segment ℝ (getP j) (getP (nextIdx j)) := by
      change P[i.val]'i.isLt ∈ segment ℝ (P[j.val]'j.isLt) _
      rw [hEq]
      exact left_mem_segment ℝ _ _
    rcases (hVertInc i j).mp hi_mem with hij | hijn
    · exact Fin.ext hij
    · exfalso
      have hi_jn : i = nextIdx j := Fin.ext hijn
      have hPi_Pjn : getP i = getP (nextIdx j) := congrArg getP hi_jn
      exact hSimp.2.1 j (hEq.symm.trans hPi_Pjn)

  have hSegCompact : ∀ u v : ℝ × ℝ, IsCompact (segment ℝ u v) := by
    intro u v
    rw [segment_eq_image]
    exact isCompact_Icc.image
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))

  have hOpenJump : ∀ k : Fin P.length, ∀ s₀ ∈ Set.Ioo (0 : ℝ) 1,
      let a := P[k.val]'k.isLt
      let b := P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
      let p₀ := (1 - s₀) • a + s₀ • b
      let nL := (-(b.2 - a.2), b.1 - a.1)
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Set.Ioo (0 : ℝ) η₀,
        p₀ + η • nL ∉ polyEdgeSet2D P ∧
        p₀ - η • nL ∉ polyEdgeSet2D P ∧
        wRay P (p₀ + η • nL) - wRay P (p₀ - η • nL) = 1 := by
    intro k s₀ ⟨hs₀_pos, hs₀_lt⟩
    let kn : Fin P.length := nextIdx k
    let a : ℝ × ℝ := getP k
    let b : ℝ × ℝ := getP kn
    have hab : a ≠ b := hSimp.2.1 k
    let mid : ℝ × ℝ := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
    let p₀ : ℝ × ℝ := (1 - s₀) • a + s₀ • b
    let nL : ℝ × ℝ := (-(b.2 - a.2), b.1 - a.1)
    let K_seg : Set (ℝ × ℝ) := segment ℝ p₀ mid
    let otherIdx : Finset (Fin P.length) := (Finset.univ : Finset (Fin P.length)).erase k
    let E_other : Set (ℝ × ℝ) := ⋃ r ∈ otherIdx, edgeAt r

    have hp₀_open : p₀ ∈ openSegment ℝ a b := by
      rw [openSegment_eq_image₂]
      exact ⟨(1 - s₀, s₀), ⟨by linarith, hs₀_pos, by ring⟩, rfl⟩
    have hmid_open : mid ∈ openSegment ℝ a b := by
      rw [openSegment_eq_image₂]
      exact ⟨(1 / 2, 1 / 2), ⟨by norm_num, by norm_num, by norm_num⟩, rfl⟩
    have hK_sub_open : K_seg ⊆ openSegment ℝ a b :=
      (convex_openSegment a b).segment_subset hp₀_open hmid_open

    have hOpenNeEnd : ∀ z ∈ openSegment ℝ a b, z ≠ a ∧ z ≠ b := by
      intro z hz
      rw [openSegment_eq_image₂] at hz
      rcases hz with ⟨⟨α, β⟩, ⟨hα, hβ, hαβ⟩, rfl⟩
      dsimp only at hα hβ hαβ ⊢
      constructor
      · intro hEq
        have h1 : α * a.1 + β * b.1 = a.1 := congrArg Prod.fst hEq
        have h2 : α * a.2 + β * b.2 = a.2 := congrArg Prod.snd hEq
        have hb1 : β * (b.1 - a.1) = 0 := by linear_combination h1 - a.1 * hαβ
        have hb2 : β * (b.2 - a.2) = 0 := by linear_combination h2 - a.2 * hαβ
        have ha1 : a.1 = b.1 := by
          have := (mul_eq_zero.mp hb1).resolve_left (ne_of_gt hβ); linarith
        have ha2 : a.2 = b.2 := by
          have := (mul_eq_zero.mp hb2).resolve_left (ne_of_gt hβ); linarith
        exact hab (Prod.ext ha1 ha2)
      · intro hEq
        have h1 : α * a.1 + β * b.1 = b.1 := congrArg Prod.fst hEq
        have h2 : α * a.2 + β * b.2 = b.2 := congrArg Prod.snd hEq
        have ha1' : α * (a.1 - b.1) = 0 := by linear_combination h1 - b.1 * hαβ
        have ha2' : α * (a.2 - b.2) = 0 := by linear_combination h2 - b.2 * hαβ
        have ha1 : a.1 = b.1 := by
          have := (mul_eq_zero.mp ha1').resolve_left (ne_of_gt hα); linarith
        have ha2 : a.2 = b.2 := by
          have := (mul_eq_zero.mp ha2').resolve_left (ne_of_gt hα); linarith
        exact hab (Prod.ext ha1 ha2)

    have hDisjKE : Disjoint K_seg E_other := by
      rw [Set.disjoint_left]
      intro z hzK hzE
      have hz_open : z ∈ openSegment ℝ a b := hK_sub_open hzK
      have hz_ek : z ∈ edgeAt k := openSegment_subset_segment ℝ a b hz_open
      obtain ⟨hz_ne_a, hz_ne_b⟩ := hOpenNeEnd z hz_open
      simp only [E_other, Set.mem_iUnion, exists_prop] at hzE
      rcases hzE with ⟨r, hr_mem, hz_er⟩
      have hr_ne_k : r ≠ k := (Finset.mem_erase.mp hr_mem).1
      have hr_val_ne : r.val ≠ k.val := fun h => hr_ne_k (Fin.ext h)
      by_cases hkr : (k.val + 1) % P.length = r.val
      · have hr_eq : r = kn := Fin.ext hkr.symm
        rw [hr_eq] at hz_er
        have hkn_next : (kn.val + 1) % P.length = (k.val + 2) % P.length := by
          dsimp only [kn, nextIdx]
          calc ((k.val + 1) % P.length + 1) % P.length
              = (k.val + 1 + 1) % P.length := Nat.mod_add_mod _ _ _
            _ = (k.val + 2) % P.length := rfl
        let kn2 : Fin P.length := ⟨(k.val + 2) % P.length, Nat.mod_lt _ hm_pos⟩
        have h2 : getP (nextIdx kn) = getP kn2 := congrArg getP (Fin.ext hkn_next)
        have hz_er' : z ∈ segment ℝ (getP kn) (getP kn2) := by
          simpa only [edgeAt, h2] using hz_er
        exact hz_ne_b (Set.mem_singleton_iff.mp (hSimp.2.2.1 k ⟨hz_ek, hz_er'⟩))
      · by_cases hrk : (r.val + 1) % P.length = k.val
        · have hk_eq : k = nextIdx r := Fin.ext hrk.symm
          have hk_next : (k.val + 1) % P.length = (r.val + 2) % P.length := by
            calc (k.val + 1) % P.length
                = ((r.val + 1) % P.length + 1) % P.length := by rw [hrk]
              _ = (r.val + 1 + 1) % P.length := Nat.mod_add_mod _ _ _
              _ = (r.val + 2) % P.length := rfl
          let rn2 : Fin P.length := ⟨(r.val + 2) % P.length, Nat.mod_lt _ hm_pos⟩
          have h1 : getP k = getP (nextIdx r) := congrArg getP hk_eq
          have h2 : getP kn = getP rn2 := congrArg getP (Fin.ext hk_next)
          have hz_ek' : z ∈ segment ℝ (getP (nextIdx r)) (getP rn2) := by
            simpa only [edgeAt, kn, h1, h2] using hz_ek
          have hz_eq : z = getP (nextIdx r) :=
            Set.mem_singleton_iff.mp (hSimp.2.2.1 r ⟨hz_er, hz_ek'⟩)
          exact hz_ne_a (hz_eq.trans h1.symm)
        · exact Set.disjoint_left.mp
            (hSimp.2.2.2 k r (Ne.symm hr_val_ne) hkr hrk) hz_ek hz_er

    have hCompK : IsCompact K_seg := hSegCompact p₀ mid
    have hCompE : IsCompact E_other :=
      otherIdx.isCompact_biUnion fun r _ => hSegCompact _ _
    have hNeK : K_seg.Nonempty := ⟨p₀, left_mem_segment ℝ p₀ mid⟩
    have hkn_ne_k : kn ≠ k := fun hEq => hab (congrArg getP hEq.symm)
    have hkn_mem : kn ∈ otherIdx := Finset.mem_erase.mpr ⟨hkn_ne_k, Finset.mem_univ kn⟩
    have hNeE : E_other.Nonempty :=
      ⟨getP kn, Set.mem_biUnion hkn_mem (left_mem_segment ℝ _ _)⟩

    obtain ⟨⟨x_min, y_min⟩, ⟨hx_min, hy_min⟩, hMin⟩ :=
      (hCompK.prod hCompE).exists_isMinOn (hNeK.prod hNeE) continuous_dist.continuousOn
    have hMin' : ∀ p ∈ K_seg ×ˢ E_other, dist x_min y_min ≤ dist p.1 p.2 :=
      isMinOn_iff.mp hMin
    have hxy_ne : x_min ≠ y_min := fun hEq =>
      Set.disjoint_left.mp hDisjKE hx_min (hEq ▸ hy_min)
    let d_min : ℝ := dist x_min y_min
    have hd_pos : 0 < d_min := dist_pos.mpr hxy_ne

    obtain ⟨δ₀, hδ₀_pos, hJumpMid⟩ := hWind.2.2.2.1 P hSimp k
    have hnL_pos1 : 0 < ‖nL‖ + 1 := by linarith [norm_nonneg nL]
    let η₀ : ℝ := min δ₀ (d_min / (‖nL‖ + 1))
    have hη₀_pos : 0 < η₀ := lt_min hδ₀_pos (div_pos hd_pos hnL_pos1)

    have hSqPos : 0 < (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 := by
      by_contra hLe
      have h1 : (b.1 - a.1) ^ 2 = 0 := by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
      have h2 : (b.2 - a.2) ^ 2 = 0 := by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
      have hb1 : b.1 = a.1 := by linarith [sq_eq_zero_iff.mp h1]
      have hb2 : b.2 = a.2 := by linarith [sq_eq_zero_iff.mp h2]
      exact hab (Prod.ext hb1.symm hb2.symm)

    have hShiftAvoid : ∀ (σ : ℝ), σ ≠ 0 → |σ| < η₀ →
        ∀ x ∈ K_seg, x + σ • nL ∉ polyEdgeSet2D P := by
      intro σ hσ_ne hσ_lt x hxK hxPoly
      simp only [polyEdgeSet2D, Set.mem_iUnion] at hxPoly
      rcases hxPoly with ⟨r, hxr⟩
      by_cases hrk : r = k
      · rw [hrk] at hxr
        have hx_ek : x ∈ segment ℝ a b := openSegment_subset_segment ℝ a b (hK_sub_open hxK)
        rw [segment_eq_image₂] at hx_ek hxr
        rcases hx_ek with ⟨⟨α₁, β₁⟩, ⟨_, _, hαβ₁⟩, hx_eq⟩
        rcases hxr with ⟨⟨α₂, β₂⟩, ⟨_, _, hαβ₂⟩, hy_eq⟩
        dsimp only at hαβ₁ hx_eq hαβ₂ hy_eq
        have hα₁ : α₁ = 1 - β₁ := by linarith
        have hα₂ : α₂ = 1 - β₂ := by linarith
        have hx1 : x.1 = (1 - β₁) * a.1 + β₁ * b.1 := by
          simpa only [a, b, getP, kn, nextIdx, hα₁, Prod.fst_add, Prod.smul_fst, smul_eq_mul] using
            (congrArg Prod.fst hx_eq).symm
        have hx2 : x.2 = (1 - β₁) * a.2 + β₁ * b.2 := by
          simpa only [a, b, getP, kn, nextIdx, hα₁, Prod.snd_add, Prod.smul_snd, smul_eq_mul] using
            (congrArg Prod.snd hx_eq).symm
        have hy1 : (x + σ • nL).1 = (1 - β₂) * a.1 + β₂ * b.1 := by
          simpa only [a, b, getP, kn, nextIdx, hα₂, Prod.fst_add, Prod.smul_fst, smul_eq_mul] using
            (congrArg Prod.fst hy_eq).symm
        have hy2 : (x + σ • nL).2 = (1 - β₂) * a.2 + β₂ * b.2 := by
          simpa only [a, b, getP, kn, nextIdx, hα₂, Prod.snd_add, Prod.smul_snd, smul_eq_mul] using
            (congrArg Prod.snd hy_eq).symm
        have hdet_eq :
            (b.1 - a.1) * ((x + σ • nL).2 - a.2) - (b.2 - a.2) * ((x + σ • nL).1 - a.1) = 0 := by
          rw [hy1, hy2]; ring
        have hdet_val :
            (b.1 - a.1) * ((x + σ • nL).2 - a.2) - (b.2 - a.2) * ((x + σ • nL).1 - a.1) =
              σ * ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) := by
          dsimp only [nL]
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          rw [hx1, hx2]; ring
        rw [hdet_val] at hdet_eq
        exact hσ_ne ((mul_eq_zero.mp hdet_eq).resolve_right (ne_of_gt hSqPos))
      · have hr_mem : r ∈ otherIdx := Finset.mem_erase.mpr ⟨hrk, Finset.mem_univ r⟩
        have hyE : x + σ • nL ∈ E_other := Set.mem_biUnion hr_mem hxr
        have hge : d_min ≤ dist x (x + σ • nL) := hMin' (x, x + σ • nL) ⟨hxK, hyE⟩
        have hdist_eq : dist x (x + σ • nL) = |σ| * ‖nL‖ := by
          rw [dist_eq_norm, show x - (x + σ • nL) = (-σ) • nL by rw [neg_smul]; abel,
              norm_smul, Real.norm_eq_abs, abs_neg]
        have hσ_bound : |σ| * (‖nL‖ + 1) < d_min :=
          (lt_div_iff₀ hnL_pos1).mp (lt_of_lt_of_le hσ_lt (min_le_right _ _))
        rw [hdist_eq] at hge
        nlinarith [abs_nonneg σ]

    have hShiftConst : ∀ (σ : ℝ), σ ≠ 0 → |σ| < η₀ →
        (p₀ + σ • nL ∉ polyEdgeSet2D P) ∧
        wRay P (p₀ + σ • nL) = wRay P (mid + σ • nL) := by
      intro σ hσ_ne hσ_lt
      have hp₀_not : p₀ + σ • nL ∉ polyEdgeSet2D P :=
        hShiftAvoid σ hσ_ne hσ_lt p₀ (left_mem_segment ℝ p₀ mid)
      let S_σ : Set (ℝ × ℝ) := segment ℝ (p₀ + σ • nL) (mid + σ • nL)
      have hDisjS : Disjoint S_σ (polyEdgeSet2D P) := by
        rw [Set.disjoint_left]
        intro w hwS hwPoly
        dsimp only [S_σ] at hwS
        rw [segment_eq_image₂] at hwS
        rcases hwS with ⟨⟨α, β⟩, ⟨hα, hβ, hαβ⟩, rfl⟩
        dsimp only at hα hβ hαβ hwPoly
        let x : ℝ × ℝ := α • p₀ + β • mid
        have hxK : x ∈ K_seg := by
          dsimp only [K_seg]
          rw [segment_eq_image₂]
          exact ⟨(α, β), ⟨hα, hβ, hαβ⟩, rfl⟩
        have hw_eq : α • (p₀ + σ • nL) + β • (mid + σ • nL) = x + σ • nL := by
          dsimp only [x]
          calc α • (p₀ + σ • nL) + β • (mid + σ • nL)
              = (α • p₀ + β • mid) + (α + β) • (σ • nL) := by module
            _ = (α • p₀ + β • mid) + σ • nL := by rw [hαβ, one_smul]
        rw [hw_eq] at hwPoly
        exact hShiftAvoid σ hσ_ne hσ_lt x hxK hwPoly
      have hw_eq := hWind.2.2.1 P hm3 S_σ (convex_segment _ _).isPreconnected hDisjS
        (p₀ + σ • nL) (left_mem_segment ℝ _ _)
        (mid + σ • nL) (right_mem_segment ℝ _ _)
      exact ⟨hp₀_not, hw_eq⟩

    refine ⟨η₀, hη₀_pos, ?_⟩
    rintro η ⟨hη_pos, hη_lt⟩
    have hη_lt_δ₀ : η < δ₀ := lt_of_lt_of_le hη_lt (min_le_left _ _)
    obtain ⟨hp_plus, hw_plus⟩ :=
      hShiftConst η (ne_of_gt hη_pos) (by rwa [abs_of_pos hη_pos])
    obtain ⟨hp_minus, hw_minus⟩ :=
      hShiftConst (-η) (neg_ne_zero.mpr (ne_of_gt hη_pos))
        (by rwa [abs_neg, abs_of_pos hη_pos])
    have hsub_eq : p₀ + (-η) • nL = p₀ - η • nL := by rw [neg_smul, sub_eq_add_neg]
    have hmid_sub_eq : mid + (-η) • nL = mid - η • nL := by rw [neg_smul, sub_eq_add_neg]
    rw [hsub_eq] at hp_minus hw_minus
    rw [hmid_sub_eq] at hw_minus
    obtain ⟨_, _, hMidDiff⟩ := hJumpMid η hη_pos hη_lt_δ₀
    exact ⟨hp_plus, hp_minus, by rw [hw_plus, hw_minus]; exact hMidDiff⟩

  obtain ⟨hOffBallAll, hRotProps, hSplitProps⟩ := simple_poly_rot_and_head_chord_split hWind
  obtain ⟨hSubInter, B_dir, intEdges, hCount, _hB_nodup, hBfst_nodup, hB_props,
      hInt_nodup, hInt_props, hInt_disj⟩ :=
    conforming_tri_dir_edges_twin_and_bdry_bound P ear_idx hSimp hPT hConf
      (hOffBallAll P hm3) hVertInc hP_inj hOpenJump
  obtain ⟨hCrossFalse, hChordBound⟩ := noninterleaving_polygon_chords_bound hWind hTriEx

  have hNoInterleave : ∀ e₁ ∈ intEdges, ∀ e₂ ∈ intEdges,
      ¬ (e₁.1.val < e₂.1.val ∧ e₂.1.val < e₁.2.val ∧ e₁.2.val < e₂.2.val) := by
    rintro e₁ he₁ e₂ he₂ ⟨h12, h21, h12'⟩
    let u₁ : ℕ := e₁.1.val
    let v₁ : ℕ := e₁.2.val
    let u₂ : ℕ := e₂.1.val
    let v₂ : ℕ := e₂.2.val
    have hu₁_lt : u₁ < P.length := e₁.1.isLt
    have hv₁_lt : v₁ < P.length := e₁.2.isLt
    have hu₂_lt : u₂ < P.length := e₂.1.isLt
    have hv₂_lt : v₂ < P.length := e₂.2.isLt
    obtain ⟨_, hd2, hd_len, hDisj1, hW1⟩ := hInt_props e₁ he₁
    obtain ⟨_, _, _, hDisj2, hW2⟩ := hInt_props e₂ he₂
    have hSegDisj := hInt_disj e₁ he₁ e₂ he₂ h12 h21 h12'

    let Q' : List (ℝ × ℝ) := rotList2D P u₁
    let d : ℕ := v₁ - u₁
    let k₁ : ℕ := u₂ - u₁
    let k₂ : ℕ := v₂ - u₁
    obtain ⟨hQ'_len, _, _, hRotSimp⟩ := hRotProps P u₁ hu₁_lt
    obtain ⟨hSimpQ', hEdgeQ', hwRayQ'⟩ := hRotSimp hSimp

    have h0 : 0 < Q'.length := by rw [hQ'_len]; exact hm_pos
    have hd : d < Q'.length := by rw [hQ'_len]; dsimp only [d]; omega
    have hk₁ : k₁ < Q'.length := by rw [hQ'_len]; dsimp only [k₁]; omega
    have hk₂ : k₂ < Q'.length := by rw [hQ'_len]; dsimp only [k₂]; omega

    have hQ'_get : ∀ (r idx : ℕ) (hr : r < Q'.length) (hidx : idx < P.length),
        u₁ + r = idx → Q'[r]'hr = P[idx]'hidx := by
      intro r idx hr hidx hsum
      dsimp only [Q', rotList2D] at hr ⊢
      have hr_drop : r < (P.drop u₁).length := by simp; omega
      rw [List.getElem_append_left hr_drop, List.getElem_drop]
      exact congrArg getP (show (⟨u₁ + r, by omega⟩ : Fin P.length) = ⟨idx, hidx⟩ from Fin.ext hsum)

    have hq0_eq : Q'[0]'h0 = P[u₁]'hu₁_lt := hQ'_get 0 u₁ h0 hu₁_lt (Nat.add_zero u₁)
    have hqd_eq : Q'[d]'hd = P[v₁]'hv₁_lt := hQ'_get d v₁ hd hv₁_lt (by dsimp only [d]; omega)
    have hqk1_eq : Q'[k₁]'hk₁ = P[u₂]'hu₂_lt := hQ'_get k₁ u₂ hk₁ hu₂_lt (by dsimp only [k₁]; omega)
    have hqk2_eq : Q'[k₂]'hk₂ = P[v₂]'hv₂_lt := hQ'_get k₂ v₂ hk₂ hv₂_lt (by dsimp only [k₂]; omega)

    have hDisjQ'_d : Disjoint (openSegment ℝ (Q'[0]'h0) (Q'[d]'hd)) (polyEdgeSet2D Q') := by
      rwa [hq0_eq, hqd_eq, hEdgeQ']
    have hWQ'_d : ∀ p ∈ openSegment ℝ (Q'[0]'h0) (Q'[d]'hd), wRay Q' p = 1 := by
      intro p hp
      rw [hq0_eq, hqd_eq] at hp
      rw [hwRayQ' p]
      exact hW1 p hp
    have hDisjQ'_k : Disjoint (openSegment ℝ (Q'[k₁]'hk₁) (Q'[k₂]'hk₂)) (polyEdgeSet2D Q') := by
      rwa [hqk1_eq, hqk2_eq, hEdgeQ']
    have hWQ'_k : ∀ p ∈ openSegment ℝ (Q'[k₁]'hk₁) (Q'[k₂]'hk₂), wRay Q' p = 1 := by
      intro p hp
      rw [hqk1_eq, hqk2_eq] at hp
      rw [hwRayQ' p]
      exact hW2 p hp
    have hSegDisjQ' :
        Disjoint (segment ℝ (Q'[0]'h0) (Q'[d]'hd))
          (segment ℝ (Q'[k₁]'hk₁) (Q'[k₂]'hk₂)) := by
      rwa [hq0_eq, hqd_eq, hqk1_eq, hqk2_eq]

    have hd_lenQ' : d + 2 ≤ Q'.length := by rw [hQ'_len]; exact hd_len
    obtain ⟨hSimpQ₁, hSimpQ₂, hUnionQ, hwRayAdd, hDisj12, hDisj21, _, _⟩ :=
      hSplitProps Q' d hd2 hd_lenQ' hSimpQ' h0 hd hDisjQ'_d

    have hwRayQ'_01 : ∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D Q' → wRay Q' x = 0 ∨ wRay Q' x = 1 := by
      intro x _
      rw [hwRayQ' x]
      exact hPT.2.2.2.2.2 rfl x

    exact hCrossFalse Q' d k₁ k₂ hSimpQ' hwRayQ'_01 hd2 hd_lenQ'
      (by dsimp only [k₁]; omega)
      (by dsimp only [k₁, d]; omega)
      (by dsimp only [d, k₂]; omega)
      hk₂ h0 hd hk₁ hk₂
      hSimpQ₁ hSimpQ₂ hUnionQ hwRayAdd hDisj12 hDisj21
      hDisjQ'_d hWQ'_d hDisjQ'_k hWQ'_k hSegDisjQ'

  have hInt_le : intEdges.length ≤ P.length - 3 :=
    hChordBound P.length hm3 intEdges hInt_nodup
      (fun e he => ⟨(hInt_props e he).1, (hInt_props e he).2.1, (hInt_props e he).2.2.1⟩)
      hNoInterleave

  let L_fst : List (Fin P.length) := B_dir.map Prod.fst
  have hLfst_card : L_fst.toFinset.card = B_dir.length := by
    rw [List.toFinset_card_of_nodup hBfst_nodup, List.length_map]
  have hB_le : B_dir.length ≤ P.length := by
    calc B_dir.length = L_fst.toFinset.card := hLfst_card.symm
      _ ≤ (Finset.univ : Finset (Fin P.length)).card := Finset.card_le_univ _
      _ = P.length := Finset.card_fin P.length
  have hB_eq : B_dir.length = P.length := by omega
  have hLfst_univ : L_fst.toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [hLfst_card, hB_eq, Fintype.card_fin]

  have hExBdirAt : ∀ u : Fin P.length, ∃ e ∈ B_dir, e.1 = u := by
    intro u
    have hu_mem : u ∈ L_fst := by
      rw [← List.mem_toFinset, hLfst_univ]
      exact Finset.mem_univ u
    rcases List.mem_map.mp hu_mem with ⟨e, he, he1⟩
    exact ⟨e, he, he1⟩

  have hVertPresent : ∀ u : Fin P.length, ∃ τ ∈ ear_idx,
      u = τ.1 ∨ u = τ.2.1 ∨ u = τ.2.2 := by
    intro u
    obtain ⟨e, he, he1⟩ := hExBdirAt u
    obtain ⟨⟨τ, hτ, hτ1, _⟩, _⟩ := hB_props e he
    exact ⟨τ, hτ, he1 ▸ hτ1⟩

  have hEdgePresent : ∀ j : Fin P.length,
      let jn : Fin P.length := nextIdx j
      ∃ τ ∈ ear_idx,
        (j = τ.1 ∨ j = τ.2.1 ∨ j = τ.2.2) ∧
        (jn = τ.1 ∨ jn = τ.2.1 ∨ jn = τ.2.2) := by
    intro j jn
    obtain ⟨e, he, he1⟩ := hExBdirAt j
    obtain ⟨⟨τ, hτ, hτ1, hτ2⟩, lam, hlam_ge, hlam_vec, hlam_gt⟩ := hB_props e he
    obtain ⟨τ', hτ', hjn_in⟩ := hVertPresent jn
    have hlam_le : lam ≤ 1 := by
      by_contra hNotLe
      have hgt : 1 < lam := lt_of_not_ge hNotLe
      have hne := hlam_gt hgt τ' hτ' jn hjn_in
      apply hne
      dsimp only [jn, nextIdx]
      rw [he1]
    have hlam_eq : lam = 1 := le_antisymm hlam_le hlam_ge
    have hPe2_eq : getP e.2 = getP jn := by
      have h1 : P[e.1.val]'e.1.isLt = getP j := congrArg getP he1
      have h2 : P[(e.1.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt e.1.isLt)) =
          getP jn :=
        congrArg getP (show (⟨(e.1.val + 1) % P.length,
            Nat.mod_lt _ (Nat.zero_lt_of_lt e.1.isLt)⟩ : Fin P.length) = jn from
          Fin.ext (by dsimp only [jn, nextIdx]; rw [he1]))
      have hvec : getP e.2 - getP j = (1 : ℝ) • (getP jn - getP j) := by
        calc getP e.2 - getP j
            = P[e.2.val]'e.2.isLt - P[e.1.val]'e.1.isLt := by rw [h1]
          _ = lam • (P[(e.1.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt e.1.isLt)) -
                P[e.1.val]'e.1.isLt) := hlam_vec
          _ = (1 : ℝ) • (getP jn - getP j) := by rw [hlam_eq, h2, h1]
      rw [one_smul] at hvec
      exact sub_left_inj.mp hvec
    have he2_eq : e.2 = jn := hP_inj e.2 jn hPe2_eq
    exact ⟨τ, hτ, he1 ▸ hτ1, he2_eq ▸ hτ2⟩

  refine ⟨hP_inj, ?_, ?_⟩
  · intro i t ht hPi_in
    obtain ⟨t_i, hti, hi_ti⟩ := hVertPresent i
    let V_t : Set (ℝ × ℝ) := {getP t.1, getP t.2.1, getP t.2.2}
    let V_ti : Set (ℝ × ℝ) := {getP t_i.1, getP t_i.2.1, getP t_i.2.2}
    have hPi_Vti : getP i ∈ V_ti := by
      rcases hi_ti with h | h | h
      · exact Or.inl (congrArg getP h)
      · exact Or.inr (Or.inl (congrArg getP h))
      · exact Or.inr (Or.inr (congrArg getP h))
    have hPi_hull_ti : getP i ∈ triHull2D (eval2DTri P t_i) :=
      subset_convexHull ℝ V_ti hPi_Vti
    have hConf_eq := hConf.2.2.2 (eval2DTri P t) (List.mem_map_of_mem ht)
      (eval2DTri P t_i) (List.mem_map_of_mem hti)
    have hPi_inter : getP i ∈ convexHull ℝ (V_t ∩ V_ti) := by
      have hmem : getP i ∈ triHull2D (eval2DTri P t) ∩ triHull2D (eval2DTri P t_i) :=
        ⟨hPi_in, hPi_hull_ti⟩
      rwa [hConf_eq] at hmem
    have hdet_ti : 0 < det2D ((eval2DTri P t_i).2.1 - (eval2DTri P t_i).1)
        ((eval2DTri P t_i).2.2 - (eval2DTri P t_i).1) :=
      hConf.2.1 (eval2DTri P t_i) (List.mem_map_of_mem hti)
    have hSubEq := hSubInter (eval2DTri P t_i) hdet_ti (V_t ∩ V_ti) {getP i}
      Set.inter_subset_right (by rintro _ rfl; exact hPi_Vti)
    have hPi_single : getP i ∈ convexHull ℝ ((V_t ∩ V_ti) ∩ {getP i}) := by
      rw [← hSubEq]
      exact ⟨hPi_inter, subset_convexHull ℝ {getP i} (Set.mem_singleton _)⟩
    have hPi_Vt : getP i ∈ V_t := by
      by_contra hNotVt
      have hEmpty : (V_t ∩ V_ti) ∩ {getP i} = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro x ⟨⟨hxVt, _⟩, hxEq⟩
        rw [Set.mem_singleton_iff.mp hxEq] at hxVt
        exact hNotVt hxVt
      rw [hEmpty, convexHull_empty] at hPi_single
      exact hPi_single
    rcases hPi_Vt with h1 | h2 | h3
    · exact Or.inl (hP_inj i t.1 h1)
    · exact Or.inr (Or.inl (hP_inj i t.2.1 h2))
    · exact Or.inr (Or.inr (hP_inj i t.2.2 h3))
  · intro j t ht jn
    obtain ⟨t_j, htj, hj_tj, hjn_tj⟩ := hEdgePresent j
    let V_t : Set (ℝ × ℝ) := {getP t.1, getP t.2.1, getP t.2.2}
    let V_tj : Set (ℝ × ℝ) := {getP t_j.1, getP t_j.2.1, getP t_j.2.2}
    let E_j : Set (ℝ × ℝ) := {getP j, getP jn}
    have hj_Vtj : getP j ∈ V_tj := by
      rcases hj_tj with h | h | h
      · exact Or.inl (congrArg getP h)
      · exact Or.inr (Or.inl (congrArg getP h))
      · exact Or.inr (Or.inr (congrArg getP h))
    have hjn_Vtj : getP jn ∈ V_tj := by
      rcases hjn_tj with h | h | h
      · exact Or.inl (congrArg getP h)
      · exact Or.inr (Or.inl (congrArg getP h))
      · exact Or.inr (Or.inr (congrArg getP h))
    have hEj_sub : E_j ⊆ V_tj := by
      rintro x (rfl | rfl)
      · exact hj_Vtj
      · exact hjn_Vtj
    have hSeg_eq_hull : segment ℝ (getP j) (getP jn) = convexHull ℝ E_j := by
      dsimp only [E_j]
      rw [convexHull_pair]
    have hSeg_sub_tj : convexHull ℝ E_j ⊆ triHull2D (eval2DTri P t_j) :=
      convexHull_mono hEj_sub
    have hConf_eq := hConf.2.2.2 (eval2DTri P t) (List.mem_map_of_mem ht)
      (eval2DTri P t_j) (List.mem_map_of_mem htj)
    have hdet_tj : 0 < det2D ((eval2DTri P t_j).2.1 - (eval2DTri P t_j).1)
        ((eval2DTri P t_j).2.2 - (eval2DTri P t_j).1) :=
      hConf.2.1 (eval2DTri P t_j) (List.mem_map_of_mem htj)
    have hSubEq := hSubInter (eval2DTri P t_j) hdet_tj (V_t ∩ V_tj) E_j
      Set.inter_subset_right hEj_sub
    have hSetInterEq : (V_t ∩ V_tj) ∩ E_j = V_t ∩ E_j := by
      ext x
      simp only [Set.mem_inter_iff]
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, hEj_sub h3⟩, h3⟩⟩
    change triHull2D (eval2DTri P t) ∩ segment ℝ (getP j) (getP jn) = convexHull ℝ (V_t ∩ E_j)
    calc triHull2D (eval2DTri P t) ∩ segment ℝ (getP j) (getP jn)
        = triHull2D (eval2DTri P t) ∩ convexHull ℝ E_j := by rw [hSeg_eq_hull]
      _ = (triHull2D (eval2DTri P t) ∩ triHull2D (eval2DTri P t_j)) ∩ convexHull ℝ E_j := by
            ext x
            simp only [Set.mem_inter_iff]
            exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, hSeg_sub_tj h2⟩, h2⟩,
                   fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
      _ = convexHull ℝ (V_t ∩ V_tj) ∩ convexHull ℝ E_j := by rw [hConf_eq]; rfl
      _ = convexHull ℝ ((V_t ∩ V_tj) ∩ E_j) := hSubEq
      _ = convexHull ℝ (V_t ∩ E_j) := by rw [hSetInterEq]


theorem lifted_bdry_surface_intersections : ∀ (K : List (R3 × R3 × R3)) (Q : R3) (W_γ : List R3) (S₁_open S₂_open : Set R3)
      (u_lo u_hi : Fin W_γ.length → R3),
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
      ∃ Δ_vert : ℝ, 0 < Δ_vert ∧
        (∀ v ∈ surfVertFinset K, v ≠ Q → Δ_vert ≤ |v 2 - Q 2|) ∧
        (∀ t ∈ K, Q ∈ surfTriHull t → Q ∈ surfTriVerts t) ∧
        (Q ∈ plEdgeUnion W_γ → W_γ[0]? = some Q) ∧
        ∀ (z_cut : Fin W_γ.length → ℝ),
          (∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt = Q → z_cut k = Q 2) →
          (∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q → |z_cut k - Q 2| < Δ_vert) →
          let wL := wLiftAtZ Q W_γ u_lo u_hi
          let V_bdry := List.ofFn (fun k : Fin W_γ.length => wL k (z_cut k))
          plEdgeUnion V_bdry ⊆ surfCarrier K ∧
          (∀ t ∈ nonSliceTris K W_γ, surfTriHull t ∩ plEdgeUnion V_bdry ⊆ {Q}) ∧
          (∀ k : Fin W_γ.length, ∀ t ∈ K,
            let kn : Fin W_γ.length :=
              ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
            segment ℝ (W_γ[k.val]'k.isLt) (W_γ[kn.val]'kn.isLt) ⊆ surfTriHull t →
            surfTriHull t ∩ plEdgeUnion V_bdry =
              segment ℝ (wL k (z_cut k)) (wL kn (z_cut kn))) :=
by
  classical
  intro K Q W_γ S₁_open S₂_open u_lo u_hi hConfK hGenK hSlice hStrad_u
  obtain ⟨hK_ne, hNonCol, _, hConfInter⟩ := hConfK
  obtain ⟨_, hGenInj⟩ := hGenK
  obtain ⟨hQ_sad, _, hm3, hSimpP, _, _, hRootCases, hW_verts, hW_strad, hW_nonSlice, _⟩ := id hSlice
  have h0_lt_W : 0 < W_γ.length := by omega

  have hDecTrue : ∀ {P_prop : Prop} (dP : Decidable P_prop), P_prop → @decide P_prop dP = true := by
    intro P_prop dP h
    cases dP with
    | isTrue _ => rfl
    | isFalse hn => exact absurd h hn
  have hDecFalse : ∀ {P_prop : Prop} (dP : Decidable P_prop), ¬ P_prop → @decide P_prop dP = false := by
    intro P_prop dP hn
    cases dP with
    | isTrue h => exact absurd h hn
    | isFalse _ => rfl
  have hOfDecTrue : ∀ {P_prop : Prop} {dP : Decidable P_prop}, @decide P_prop dP = true → P_prop := by
    intro P_prop dP h
    cases dP with
    | isTrue hp => exact hp
    | isFalse _ => cases h

  have hEz_inner : ∀ x : R3, inner ℝ eVertical x = x 2 := by
    intro x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [eVertical, BraidClosure.mkR3]

  have hMemVertFinset : ∀ u : R3, u ∈ surfVertFinset K ↔ u ∈ K.flatMap surfTriVertList := by
    intro u
    letI := Classical.decEq R3
    simp only [surfVertFinset, List.mem_toFinset]

  have hMemVertList : ∀ (t : R3 × R3 × R3) (u : R3),
      u ∈ surfTriVertList t ↔ u ∈ surfTriVerts t := by
    intro t u
    simp [surfTriVertList, surfTriVerts]

  have hQ_vert : Q ∈ surfVertFinset K := (Finset.mem_filter.mp hQ_sad).1
  have hQ_flat : Q ∈ K.flatMap surfTriVertList := (hMemVertFinset Q).mp hQ_vert

  have hK_ex : ∃ t₀, t₀ ∈ K := by
    cases K with
    | nil => exact absurd rfl hK_ne
    | cons t₀ _ => exact ⟨t₀, List.mem_cons_self⟩
  obtain ⟨t₀, ht₀⟩ := hK_ex

  let V_other : Finset R3 := (surfVertFinset K).erase Q
  have hV_other_ne : V_other.Nonempty := by
    have ht₀_1 : t₀.1 ∈ surfVertFinset K :=
      (hMemVertFinset t₀.1).mpr (List.mem_flatMap.mpr ⟨t₀, ht₀, (hMemVertList t₀ t₀.1).mpr (Or.inl rfl)⟩)
    have ht₀_2 : t₀.2.1 ∈ surfVertFinset K :=
      (hMemVertFinset t₀.2.1).mpr (List.mem_flatMap.mpr ⟨t₀, ht₀, (hMemVertList t₀ t₀.2.1).mpr (Or.inr (Or.inl rfl))⟩)
    by_cases h1 : t₀.1 = Q
    · have h2 : t₀.2.1 ≠ Q := by
        intro h2
        apply hNonCol t₀ ht₀
        have hEq : surfTriVerts t₀ = {Q, t₀.2.2} := by
          dsimp only [surfTriVerts]
          rw [h1, h2, Set.insert_idem]
        rw [hEq]
        exact collinear_pair ℝ Q t₀.2.2
      exact ⟨t₀.2.1, Finset.mem_erase.mpr ⟨h2, ht₀_2⟩⟩
    · exact ⟨t₀.1, Finset.mem_erase.mpr ⟨h1, ht₀_1⟩⟩

  have hVertZPos : ∀ v ∈ surfVertFinset K, v ≠ Q → 0 < |v 2 - Q 2| := by
    intro v hv_mem hv_ne
    have hv_flat : v ∈ K.flatMap surfTriVertList := (hMemVertFinset v).mp hv_mem
    have hz_ne : v 2 ≠ Q 2 := by
      intro hEqZ
      exact hv_ne (hGenInj v hv_flat Q hQ_flat (by rw [hEz_inner, hEz_inner, hEqZ]))
    exact abs_pos.mpr (sub_ne_zero.mpr hz_ne)

  let D_vert : Finset ℝ := V_other.image (fun v : R3 => |v 2 - Q 2|)
  have hD_vert_ne : D_vert.Nonempty := hV_other_ne.image _
  let Δ_vert : ℝ := D_vert.min' hD_vert_ne

  have hΔ_pos : 0 < Δ_vert := by
    rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨v, hv_er, rfl⟩
    obtain ⟨hv_ne, hv_mem⟩ := Finset.mem_erase.mp hv_er
    exact hVertZPos v hv_mem hv_ne

  have hΔ_le : ∀ v ∈ surfVertFinset K, v ≠ Q → Δ_vert ≤ |v 2 - Q 2| := by
    intro v hv_mem hv_ne
    have hv_er : v ∈ V_other := Finset.mem_erase.mpr ⟨hv_ne, hv_mem⟩
    exact Finset.min'_le D_vert (|v 2 - Q 2|) (Finset.mem_image_of_mem _ hv_er)

  have hThreePerm : ∀ (τ : R3 × R3 × R3) (v : R3), v ∈ surfTriVerts τ →
      ∃ u₁ u₂ : R3, surfTriVerts τ = {v, u₁, u₂} := by
    intro τ v hv
    rcases hv with hv1 | hv2 | hv3
    · exact ⟨τ.2.1, τ.2.2, by dsimp only [surfTriVerts]; rw [← hv1]⟩
    · exact ⟨τ.1, τ.2.2, by dsimp only [surfTriVerts]; rw [← hv2, Set.insert_comm τ.1 v]⟩
    · exact ⟨τ.1, τ.2.1, by
        dsimp only [surfTriVerts]
        rw [← hv3, Set.pair_comm τ.2.1 v, Set.insert_comm τ.1 v]⟩

  have hTriBary : ∀ (v₁ v₂ v₃ : R3), ∀ y ∈ convexHull ℝ ({v₁, v₂, v₃} : Set R3),
      ∃ a₁ a₂ a₃ : ℝ, 0 ≤ a₁ ∧ 0 ≤ a₂ ∧ 0 ≤ a₃ ∧ a₁ + a₂ + a₃ = 1 ∧
        y = a₁ • v₁ + a₂ • v₂ + a₃ • v₃ := by
    intro v₁ v₂ v₃ y hy
    let B : Set R3 := {z : R3 | ∃ a₁ a₂ a₃ : ℝ,
      0 ≤ a₁ ∧ 0 ≤ a₂ ∧ 0 ≤ a₃ ∧ a₁ + a₂ + a₃ = 1 ∧ z = a₁ • v₁ + a₂ • v₂ + a₃ • v₃}
    have hSub : ({v₁, v₂, v₃} : Set R3) ⊆ B := by
      rintro v (rfl | rfl | rfl)
      · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    have hConv : Convex ℝ B := by
      rintro x₁ ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, has, rfl⟩
             x₂ ⟨b₁, b₂, b₃, hb₁, hb₂, hb₃, hbs, rfl⟩ α β hα hβ hαβ
      refine ⟨α * a₁ + β * b₁, α * a₂ + β * b₂, α * a₃ + β * b₃,
        by positivity, by positivity, by positivity, by nlinarith, ?_⟩
      ext j; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    exact convexHull_min hSub hConv hy

  have hBarySupp : ∀ (τ : R3 × R3 × R3) (S : Set R3) (v y : R3) (c : ℝ),
      τ ∈ K →
      S ⊆ surfTriVerts τ →
      v ∈ surfTriVerts τ →
      y ∈ surfTriHull τ →
      0 < c → c ≤ 1 →
      c • v + (1 - c) • y ∈ convexHull ℝ S →
      v ∈ S := by
    intro τ S v y c hτ hS_sub hv_τ hy_τ hc0 hc1 hx_S
    by_contra hv_not_S
    obtain ⟨u₁, u₂, hVerts_τ⟩ := hThreePerm τ v hv_τ
    have hSubPair : S ⊆ ({u₁, u₂} : Set R3) := by
      intro z hz
      have hz_τ : z ∈ ({v, u₁, u₂} : Set R3) := hVerts_τ ▸ hS_sub hz
      rcases hz_τ with rfl | hzu1 | hzu2
      · exact absurd hz hv_not_S
      · exact Or.inl hzu1
      · exact Or.inr hzu2
    have hx_seg : c • v + (1 - c) • y ∈ segment ℝ u₁ u₂ := by
      rw [← convexHull_pair]
      exact convexHull_mono hSubPair hx_S
    rw [segment_eq_image₂] at hx_seg
    rcases hx_seg with ⟨⟨d₁, d₂⟩, ⟨_, _, hd_sum⟩, hx_comb⟩
    dsimp only at hd_sum hx_comb
    have hy_hull' : y ∈ convexHull ℝ ({v, u₁, u₂} : Set R3) := by
      dsimp only [surfTriHull] at hy_τ
      rwa [hVerts_τ] at hy_τ
    obtain ⟨a₀, a₁, a₂, ha₀, _, _, ha_sum, hy_comb⟩ := hTriBary v u₁ u₂ y hy_hull'
    let μ : ℝ := c + (1 - c) * a₀
    have h1c_nn : 0 ≤ 1 - c := by linarith
    have hμ_pos : 0 < μ := by
      dsimp only [μ]
      linarith [mul_nonneg h1c_nn ha₀]
    have hμ_ne : μ ≠ 0 := ne_of_gt hμ_pos
    let γ₂ : ℝ := (d₂ - (1 - c) * a₂) / μ
    have hv_eq : v = γ₂ • (u₂ - u₁) + u₁ := by
      ext j
      have hj : d₁ * u₁ j + d₂ * u₂ j =
          c * v j + (1 - c) * (a₀ * v j + a₁ * u₁ j + a₂ * u₂ j) := by
        have hEqJ := congrArg (fun p : R3 => p j) hx_comb
        rw [hy_comb] at hEqJ
        simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hEqJ
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      apply mul_left_cancel₀ hμ_ne
      have hγ_mul : μ * (γ₂ * (u₂ j - u₁ j) + u₁ j) =
          (d₂ - (1 - c) * a₂) * (u₂ j - u₁ j) + μ * u₁ j := by
        dsimp only [γ₂]
        calc μ * (((d₂ - (1 - c) * a₂) / μ) * (u₂ j - u₁ j) + u₁ j)
            = (μ * ((d₂ - (1 - c) * a₂) / μ)) * (u₂ j - u₁ j) + μ * u₁ j := by ring
          _ = (d₂ - (1 - c) * a₂) * (u₂ j - u₁ j) + μ * u₁ j := by
              rw [mul_div_cancel₀ _ hμ_ne]
      rw [hγ_mul]
      dsimp only [μ]
      linear_combination -hj + (u₁ j) * hd_sum - (1 - c) * (u₁ j) * ha_sum
    have hCol : Collinear ℝ ({v, u₁, u₂} : Set R3) := by
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨u₁, u₂ - u₁, ?_⟩
      rintro p (rfl | rfl | rfl)
      · exact ⟨γ₂, by rw [vadd_eq_add]; exact hv_eq⟩
      · exact ⟨0, by rw [vadd_eq_add, zero_smul, zero_add]⟩
      · exact ⟨1, by rw [vadd_eq_add, one_smul, sub_add_cancel]⟩
    exact hNonCol τ hτ (hVerts_τ.symm ▸ hCol)

  have hQ_in_verts : ∀ t ∈ K, Q ∈ surfTriHull t → Q ∈ surfTriVerts t := by
    obtain ⟨t_Q, ht_Q_K, hQ_list⟩ := List.mem_flatMap.mp hQ_flat
    have hQ_vtQ : Q ∈ surfTriVerts t_Q := (hMemVertList t_Q Q).mp hQ_list
    have hQ_htQ : Q ∈ surfTriHull t_Q := subset_convexHull ℝ _ hQ_vtQ
    intro t ht_K hQ_ht
    have hQ_inter : (1 : ℝ) • Q + (1 - (1 : ℝ)) • Q ∈
        convexHull ℝ (surfTriVerts t ∩ surfTriVerts t_Q) := by
      simp only [one_smul, sub_self, zero_smul, add_zero]
      rw [← hConfInter t ht_K t_Q ht_Q_K]
      exact ⟨hQ_ht, hQ_htQ⟩
    exact (hBarySupp t_Q (surfTriVerts t ∩ surfTriVerts t_Q) Q Q 1
      ht_Q_K Set.inter_subset_right hQ_vtQ hQ_htQ zero_lt_one le_rfl hQ_inter).1

  have hVertExtreme : ∀ τ ∈ K, ∀ v₀ ∈ surfTriVerts τ,
      ∀ x₁ ∈ surfTriHull τ, ∀ x₂ ∈ surfTriHull τ,
      v₀ ∈ segment ℝ x₁ x₂ → v₀ = x₁ ∨ v₀ = x₂ := by
    intro τ hτ v₀ hv₀ x₁ hx₁ x₂ hx₂ hv₀_seg
    by_contra hNotEnd
    push_neg at hNotEnd
    obtain ⟨hv1_ne, hv2_ne⟩ := hNotEnd
    obtain ⟨u₁, u₂, hVerts_τ⟩ := hThreePerm τ v₀ hv₀
    have hx₁' : x₁ ∈ convexHull ℝ ({v₀, u₁, u₂} : Set R3) := by
      dsimp only [surfTriHull] at hx₁; rwa [hVerts_τ] at hx₁
    have hx₂' : x₂ ∈ convexHull ℝ ({v₀, u₁, u₂} : Set R3) := by
      dsimp only [surfTriHull] at hx₂; rwa [hVerts_τ] at hx₂
    obtain ⟨a₁, b₁, c₁, _, hb₁, hc₁, hs₁, hx₁_eq⟩ := hTriBary v₀ u₁ u₂ x₁ hx₁'
    obtain ⟨a₂, b₂, c₂, _, hb₂, hc₂, hs₂, hx₂_eq⟩ := hTriBary v₀ u₁ u₂ x₂ hx₂'
    rw [segment_eq_image₂] at hv₀_seg
    rcases hv₀_seg with ⟨⟨α, β⟩, ⟨hα0, hβ0, hαβ⟩, hv₀_eq⟩
    dsimp only at hα0 hβ0 hαβ hv₀_eq
    have hα_pos : 0 < α := by
      rcases eq_or_lt_of_le hα0 with rfl | hpos
      · exfalso
        have hβ1 : β = 1 := by linarith
        apply hv2_ne
        rw [← hv₀_eq, hβ1]
        simp
      · exact hpos
    have h1a₁_pos : 0 < 1 - a₁ := by
      have ha₁_le : a₁ ≤ 1 := by linarith
      rcases eq_or_lt_of_le ha₁_le with ha₁_eq | ha₁_lt
      · exfalso
        have hb₁0 : b₁ = 0 := by linarith
        have hc₁0 : c₁ = 0 := by linarith
        apply hv1_ne
        rw [hx₁_eq, ha₁_eq, hb₁0, hc₁0]
        simp
      · linarith
    have h1a₂_nn : 0 ≤ 1 - a₂ := by linarith
    let den : ℝ := 1 - (α * a₁ + β * a₂)
    have hden_eq : den = α * (1 - a₁) + β * (1 - a₂) := by
      dsimp only [den]
      linear_combination -hαβ
    have hden_pos : 0 < den := by
      rw [hden_eq]
      exact add_pos_of_pos_of_nonneg (mul_pos hα_pos h1a₁_pos) (mul_nonneg hβ0 h1a₂_nn)
    have hden_ne : den ≠ 0 := ne_of_gt hden_pos
    let r : ℝ := (α * c₁ + β * c₂) / den
    have hv₀_comb : v₀ = r • (u₂ - u₁) + u₁ := by
      ext j
      have hj : α * (a₁ * v₀ j + b₁ * u₁ j + c₁ * u₂ j) +
          β * (a₂ * v₀ j + b₂ * u₁ j + c₂ * u₂ j) = v₀ j := by
        have hEqJ := congrArg (fun p : R3 => p j) hv₀_eq
        rw [hx₁_eq, hx₂_eq] at hEqJ
        simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hEqJ
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      apply mul_left_cancel₀ hden_ne
      have hr_mul : den * (r * (u₂ j - u₁ j) + u₁ j) =
          (α * c₁ + β * c₂) * (u₂ j - u₁ j) + den * u₁ j := by
        dsimp only [r]
        calc den * (((α * c₁ + β * c₂) / den) * (u₂ j - u₁ j) + u₁ j)
            = (den * ((α * c₁ + β * c₂) / den)) * (u₂ j - u₁ j) + den * u₁ j := by ring
          _ = (α * c₁ + β * c₂) * (u₂ j - u₁ j) + den * u₁ j := by
              rw [mul_div_cancel₀ _ hden_ne]
      rw [hr_mul]
      dsimp only [den]
      linear_combination -hj + (u₁ j) * hαβ + α * (u₁ j) * hs₁ + β * (u₁ j) * hs₂
    have hCol : Collinear ℝ ({v₀, u₁, u₂} : Set R3) := by
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨u₁, u₂ - u₁, ?_⟩
      rintro p (rfl | rfl | rfl)
      · exact ⟨r, by rw [vadd_eq_add]; exact hv₀_comb⟩
      · exact ⟨0, by rw [vadd_eq_add, zero_smul, zero_add]⟩
      · exact ⟨1, by rw [vadd_eq_add, one_smul, sub_add_cancel]⟩
    exact hNonCol τ hτ (hVerts_τ.symm ▸ hCol)

  have hQ_root : Q ∈ plEdgeUnion W_γ → W_γ[0]? = some Q := by
    intro hQ_pl
    simp only [plEdgeUnion, Set.mem_iUnion] at hQ_pl
    rcases hQ_pl with ⟨k, hQ_seg⟩
    let kn : Fin W_γ.length := ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
    obtain ⟨τ, hτ_K, _, hτ_slice, _⟩ := hW_strad k
    have hSub_τ : segment ℝ (W_γ[k.val]'k.isLt) (W_γ[kn.val]'kn.isLt) ⊆ surfTriHull τ := by
      intro z hz
      have hz' : z ∈ surfTriHull τ ∩ {y : R3 | y 2 = Q 2} := by
        rw [hτ_slice]
        exact hz
      exact hz'.1
    have hQ_vt : Q ∈ surfTriVerts τ := hQ_in_verts τ hτ_K (hSub_τ hQ_seg)
    have hEnd : Q = W_γ[k.val]'k.isLt ∨ Q = W_γ[kn.val]'kn.isLt :=
      hVertExtreme τ hτ_K Q hQ_vt _ (hSub_τ (left_mem_segment ℝ _ _))
        _ (hSub_τ (right_mem_segment ℝ _ _)) hQ_seg
    rcases hRootCases with ⟨h0_eq, _⟩ | hNoQ
    · exact h0_eq
    · exfalso
      rcases hEnd with hEq | hEq
      · exact hNoQ k hEq.symm
      · exact hNoQ kn hEq.symm

  let P : List (ℝ × ℝ) := W_γ.map projXY
  have hPW_len : P.length = W_γ.length := List.length_map _
  have h0_lt_P : 0 < P.length := hPW_len ▸ h0_lt_W

  have hProjSegMem : ∀ {a b x : R3}, x ∈ segment ℝ a b →
      projXY x ∈ segment ℝ (projXY a) (projXY b) := by
    intro a b x hx
    rw [segment_eq_image₂] at hx ⊢
    rcases hx with ⟨⟨α, β⟩, hαβ, rfl⟩
    refine ⟨(α, β), hαβ, ?_⟩
    dsimp only
    ext <;> simp [projXY]

  have hVertEdgeInc : ∀ (i k : Fin W_γ.length),
      let kn : Fin W_γ.length :=
        ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
      W_γ[i.val]'i.isLt ∈ segment ℝ (W_γ[k.val]'k.isLt) (W_γ[kn.val]'kn.isLt) →
      i = k ∨ i = kn := by
    intro i k kn hWi_seg
    by_contra hik
    push_neg at hik
    obtain ⟨hi_ne_k, hi_ne_kn⟩ := hik
    let iP : Fin P.length := ⟨i.val, by rw [hPW_len]; exact i.isLt⟩
    let kP : Fin P.length := ⟨k.val, by rw [hPW_len]; exact k.isLt⟩
    let inP : Fin P.length := ⟨(iP.val + 1) % P.length, Nat.mod_lt _ h0_lt_P⟩
    let i2P : Fin P.length := ⟨(iP.val + 2) % P.length, Nat.mod_lt _ h0_lt_P⟩
    let knP : Fin P.length := ⟨(kP.val + 1) % P.length, Nat.mod_lt _ h0_lt_P⟩
    have hiP_get : P[iP.val]'iP.isLt = projXY (W_γ[i.val]'i.isLt) := by simp [P, iP]
    have hkP_get : P[kP.val]'kP.isLt = projXY (W_γ[k.val]'k.isLt) := by simp [P, kP]
    have hknP_get : P[knP.val]'knP.isLt =
        projXY (W_γ[kn.val]'kn.isLt) := by
      simp [P, knP, kP, kn, hPW_len]
    have hiP_in_k : P[iP.val]'iP.isLt ∈
        segment ℝ (P[kP.val]'kP.isLt) (P[knP.val]'knP.isLt) := by
      rw [hiP_get, hkP_get, hknP_get]
      exact hProjSegMem hWi_seg
    have hiP_in_i : P[iP.val]'iP.isLt ∈
        segment ℝ (P[iP.val]'iP.isLt) (P[inP.val]'inP.isLt) :=
      left_mem_segment ℝ _ _
    have hik_val : iP.val ≠ kP.val := fun h => hi_ne_k (Fin.ext h)
    have hkni_val : (kP.val + 1) % P.length ≠ iP.val := by
      intro h
      have h' : (k.val + 1) % P.length = i.val := h
      rw [hPW_len] at h'
      exact hi_ne_kn (Fin.ext h'.symm)
    by_cases h_inext : (iP.val + 1) % P.length = kP.val
    · have h_i2 : (iP.val + 2) % P.length = (kP.val + 1) % P.length := by
        calc (iP.val + 2) % P.length
            = ((iP.val + 1) + 1) % P.length := rfl
          _ = (((iP.val + 1) % P.length) + (1 % P.length)) % P.length := Nat.add_mod _ _ _
          _ = (kP.val + (1 % P.length)) % P.length := by rw [h_inext]
          _ = ((kP.val % P.length) + (1 % P.length)) % P.length := by
              rw [Nat.mod_eq_of_lt kP.isLt]
          _ = (kP.val + 1) % P.length := (Nat.add_mod _ _ _).symm
      have hEq1 : P[inP.val]'inP.isLt = P[kP.val]'kP.isLt :=
        congrArg (fun idx : Fin P.length => P[idx.val]'idx.isLt) (Fin.ext (show inP.val = kP.val from h_inext))
      have hEq2 : P[i2P.val]'i2P.isLt = P[knP.val]'knP.isLt :=
        congrArg (fun idx : Fin P.length => P[idx.val]'idx.isLt) (Fin.ext (show i2P.val = knP.val from h_i2))
      have hiP_adj : P[iP.val]'iP.isLt ∈
          segment ℝ (P[iP.val]'iP.isLt) (P[inP.val]'inP.isLt) ∩
          segment ℝ (P[inP.val]'inP.isLt) (P[i2P.val]'i2P.isLt) := by
        refine ⟨hiP_in_i, ?_⟩
        rwa [hEq1, hEq2]
      have hPi_eq : P[iP.val]'iP.isLt = P[inP.val]'inP.isLt :=
        Set.mem_singleton_iff.mp (hSimpP.2.2.1 iP hiP_adj)
      exact hSimpP.2.1 iP hPi_eq
    · exact Set.disjoint_left.mp (hSimpP.2.2.2 iP kP hik_val h_inext hkni_val)
        hiP_in_i hiP_in_k

  refine ⟨Δ_vert, hΔ_pos, hΔ_le, hQ_in_verts, hQ_root, ?_⟩
  intro z_cut _ hz_act wL V_bdry

  have hwL_Q : ∀ j : Fin W_γ.length, W_γ[j.val]'j.isLt = Q → wL j (z_cut j) = Q := by
    intro j hjQ
    dsimp only [wL, wLiftAtZ]
    rw [if_pos (hDecTrue _ hjQ)]

  have hwL_active : ∀ j : Fin W_γ.length, W_γ[j.val]'j.isLt ≠ Q →
      ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ α + β = 1 ∧
        wL j (z_cut j) = α • u_lo j + β • u_hi j := by
    intro j hjNe
    obtain ⟨hlo_mem, hhi_mem, hlo_lt, hhi_gt, _, _⟩ := hStrad_u j hjNe
    have hlo_ne : u_lo j ≠ Q := fun h => lt_irrefl (Q 2) (h ▸ hlo_lt)
    have hhi_ne : u_hi j ≠ Q := fun h => lt_irrefl (Q 2) (h ▸ hhi_gt)
    have hlo_sep : Δ_vert ≤ Q 2 - (u_lo j) 2 := by
      have h := hΔ_le (u_lo j) hlo_mem hlo_ne
      rwa [abs_of_neg (sub_neg.mpr hlo_lt), neg_sub] at h
    have hhi_sep : Δ_vert ≤ (u_hi j) 2 - Q 2 := by
      have h := hΔ_le (u_hi j) hhi_mem hhi_ne
      rwa [abs_of_pos (sub_pos.mpr hhi_gt)] at h
    obtain ⟨hz_lo_cut, hz_hi_cut⟩ := abs_lt.mp (hz_act j hjNe)
    have hcut_gt_lo : (u_lo j) 2 < z_cut j := by linarith
    have hcut_lt_hi : z_cut j < (u_hi j) 2 := by linarith
    have hd_pos : 0 < (u_hi j) 2 - (u_lo j) 2 := by linarith
    have hd_ne : (u_hi j) 2 - (u_lo j) 2 ≠ 0 := ne_of_gt hd_pos
    let α : ℝ := ((u_hi j) 2 - z_cut j) / ((u_hi j) 2 - (u_lo j) 2)
    let β : ℝ := (z_cut j - (u_lo j) 2) / ((u_hi j) 2 - (u_lo j) 2)
    have hα_pos : 0 < α := div_pos (by linarith) hd_pos
    have hβ_pos : 0 < β := div_pos (by linarith) hd_pos
    have hαβ_sum : α + β = 1 := by
      dsimp only [α, β]
      field_simp [hd_ne]
      ring
    have hwL_eq : wL j (z_cut j) = α • u_lo j + β • u_hi j := by
      dsimp only [wL, wLiftAtZ, α, β]
      rw [if_neg (by rw [hDecFalse _ hjNe]; decide)]
    exact ⟨α, β, hα_pos, hβ_pos, hαβ_sum, hwL_eq⟩

  have hwL_in_hull : ∀ (j : Fin W_γ.length) (τ : R3 × R3 × R3), τ ∈ K →
      W_γ[j.val]'j.isLt ∈ surfTriHull τ → wL j (z_cut j) ∈ surfTriHull τ := by
    intro j τ hτ hWj_τ
    by_cases hjQ : W_γ[j.val]'j.isLt = Q
    · rw [hwL_Q j hjQ]
      exact hjQ ▸ hWj_τ
    · obtain ⟨α, β, hα, hβ, hαβ, hw_eq⟩ := hwL_active j hjQ
      obtain ⟨hlo_vt, hhi_vt⟩ := ((hStrad_u j hjQ).2.2.2.2.2 τ hτ).mp hWj_τ
      rw [hw_eq]
      exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ hlo_vt)
        (subset_convexHull ℝ _ hhi_vt) (le_of_lt hα) (le_of_lt hβ) hαβ

  have hMemVbdry : ∀ x ∈ plEdgeUnion V_bdry, ∃ j : Fin W_γ.length,
      let jn : Fin W_γ.length :=
        ⟨(j.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
      x ∈ segment ℝ (wL j (z_cut j)) (wL jn (z_cut jn)) := by
    intro x hx
    simp only [plEdgeUnion, Set.mem_iUnion] at hx
    rcases hx with ⟨i, hxi⟩
    have hiW : i.val < W_γ.length := by simpa [V_bdry] using i.isLt
    let j : Fin W_γ.length := ⟨i.val, hiW⟩
    let jn : Fin W_γ.length :=
      ⟨(j.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
    have h1 : V_bdry[i.val]'i.isLt = wL j (z_cut j) := by simp [V_bdry, j]
    have h2 : V_bdry[(i.val + 1) % V_bdry.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
        wL jn (z_cut jn) := by simp [V_bdry, j, jn]
    rw [h1, h2] at hxi
    exact ⟨j, hxi⟩

  have hSegSubVbdry : ∀ j : Fin W_γ.length,
      let jn : Fin W_γ.length :=
        ⟨(j.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
      segment ℝ (wL j (z_cut j)) (wL jn (z_cut jn)) ⊆ plEdgeUnion V_bdry := by
    intro j jn x hx
    let j' : Fin V_bdry.length := ⟨j.val, by simp [V_bdry, j.isLt]⟩
    refine Set.mem_iUnion.mpr ⟨j', ?_⟩
    have h1 : V_bdry[j'.val]'j'.isLt = wL j (z_cut j) := by simp [V_bdry, j']
    have h2 : V_bdry[(j'.val + 1) % V_bdry.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j'.isLt)) =
        wL jn (z_cut jn) := by simp [V_bdry, j', jn]
    rwa [h1, h2]

  have hEdgeTau : ∀ j : Fin W_γ.length,
      let jn : Fin W_γ.length :=
        ⟨(j.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
      ∃ τ ∈ K, W_γ[j.val]'j.isLt ∈ surfTriHull τ ∧ W_γ[jn.val]'jn.isLt ∈ surfTriHull τ ∧
        segment ℝ (wL j (z_cut j)) (wL jn (z_cut jn)) ⊆ surfTriHull τ := by
    intro j jn
    obtain ⟨τ, hτ_K, _, hτ_slice, _⟩ := hW_strad j
    have hSubW : segment ℝ (W_γ[j.val]'j.isLt) (W_γ[jn.val]'jn.isLt) ⊆ surfTriHull τ := by
      intro y hy
      have hy' : y ∈ surfTriHull τ ∩ {z : R3 | z 2 = Q 2} := by rw [hτ_slice]; exact hy
      exact hy'.1
    have hWj : W_γ[j.val]'j.isLt ∈ surfTriHull τ := hSubW (left_mem_segment ℝ _ _)
    have hWjn : W_γ[jn.val]'jn.isLt ∈ surfTriHull τ := hSubW (right_mem_segment ℝ _ _)
    refine ⟨τ, hτ_K, hWj, hWjn, ?_⟩
    exact (convex_convexHull ℝ _).segment_subset
      (hwL_in_hull j τ hτ_K hWj) (hwL_in_hull jn τ hτ_K hWjn)

  have hPosTransfer : ∀ (a b : Fin W_γ.length) (τ t : R3 × R3 × R3) (c : ℝ),
      τ ∈ K → t ∈ K →
      W_γ[a.val]'a.isLt ∈ surfTriHull τ →
      W_γ[b.val]'b.isLt ∈ surfTriHull τ →
      0 < c → c ≤ 1 →
      c • wL a (z_cut a) + (1 - c) • wL b (z_cut b) ∈ surfTriHull t →
      W_γ[a.val]'a.isLt ∈ surfTriHull t := by
    intro a b τ t c hτ ht hWa_τ hWb_τ hc0 hc1 hx_t
    have hwa_τ : wL a (z_cut a) ∈ surfTriHull τ := hwL_in_hull a τ hτ hWa_τ
    have hwb_τ : wL b (z_cut b) ∈ surfTriHull τ := hwL_in_hull b τ hτ hWb_τ
    have hx_τ : c • wL a (z_cut a) + (1 - c) • wL b (z_cut b) ∈ surfTriHull τ :=
      (convex_convexHull ℝ _) hwa_τ hwb_τ (le_of_lt hc0) (by linarith) (add_sub_cancel c 1)
    let S : Set R3 := surfTriVerts t ∩ surfTriVerts τ
    have hx_S : c • wL a (z_cut a) + (1 - c) • wL b (z_cut b) ∈ convexHull ℝ S := by
      rw [← hConfInter t ht τ hτ]
      exact ⟨hx_t, hx_τ⟩
    by_cases haQ : W_γ[a.val]'a.isLt = Q
    · have hQ_vτ : Q ∈ surfTriVerts τ := hQ_in_verts τ hτ (haQ ▸ hWa_τ)
      have hx_Q : c • Q + (1 - c) • wL b (z_cut b) ∈ convexHull ℝ S := by
        rwa [← hwL_Q a haQ]
      have hQ_S : Q ∈ S :=
        hBarySupp τ S Q (wL b (z_cut b)) c hτ Set.inter_subset_right hQ_vτ hwb_τ hc0 hc1 hx_Q
      rw [haQ]
      exact subset_convexHull ℝ _ hQ_S.1
    · obtain ⟨hlo_vτ, hhi_vτ⟩ := ((hStrad_u a haQ).2.2.2.2.2 τ hτ).mp hWa_τ
      obtain ⟨α_a, β_a, hαa, hβa, hαβa, hwL_a⟩ := hwL_active a haQ
      have hSubWeight : ∀ (u₁ u₂ : R3) (α β : ℝ),
          u₁ ∈ surfTriVerts τ → u₂ ∈ surfTriVerts τ →
          0 < α → 0 < β → α + β = 1 →
          c • (α • u₁ + β • u₂) + (1 - c) • wL b (z_cut b) ∈ convexHull ℝ S →
          u₁ ∈ S := by
        intro u₁ u₂ α β hu₁_vτ hu₂_vτ hα hβ hαβ hcomb_S
        have hα_lt1 : α < 1 := by linarith
        let c₁ : ℝ := c * α
        have hc₁_pos : 0 < c₁ := mul_pos hc0 hα
        have hc₁_lt1 : c₁ < 1 := by
          dsimp only [c₁]
          calc c * α < c * 1 := mul_lt_mul_of_pos_left hα_lt1 hc0
            _ = c := mul_one c
            _ ≤ 1 := hc1
        have h1c₁_pos : 0 < 1 - c₁ := by linarith
        have h1c₁_ne : 1 - c₁ ≠ 0 := ne_of_gt h1c₁_pos
        let y₁ : R3 := ((c * β) / (1 - c₁)) • u₂ + ((1 - c) / (1 - c₁)) • wL b (z_cut b)
        have hy₁_w1 : 0 ≤ (c * β) / (1 - c₁) :=
          div_nonneg (mul_nonneg (le_of_lt hc0) (le_of_lt hβ)) (le_of_lt h1c₁_pos)
        have hy₁_w2 : 0 ≤ (1 - c) / (1 - c₁) :=
          div_nonneg (by linarith) (le_of_lt h1c₁_pos)
        have hy₁_sum : (c * β) / (1 - c₁) + (1 - c) / (1 - c₁) = 1 := by
          rw [← add_div, div_eq_iff h1c₁_ne]
          dsimp only [c₁]
          linear_combination c * hαβ
        have hy₁_τ : y₁ ∈ surfTriHull τ :=
          (convex_convexHull ℝ _) (subset_convexHull ℝ _ hu₂_vτ) hwb_τ hy₁_w1 hy₁_w2 hy₁_sum
        have hEq_comb : c₁ • u₁ + (1 - c₁) • y₁ =
            c • (α • u₁ + β • u₂) + (1 - c) • wL b (z_cut b) := by
          dsimp only [y₁, c₁]
          ext j
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have hmul1 : (1 - c * α) * (c * β / (1 - c * α) * u₂ j + (1 - c) / (1 - c * α) * wL b (z_cut b) j) =
              ((1 - c * α) * (c * β / (1 - c * α))) * u₂ j +
              ((1 - c * α) * ((1 - c) / (1 - c * α))) * wL b (z_cut b) j := by ring
          rw [hmul1, mul_div_cancel₀ _ h1c₁_ne, mul_div_cancel₀ _ h1c₁_ne]
          ring
        rw [← hEq_comb] at hcomb_S
        exact hBarySupp τ S u₁ y₁ c₁ hτ Set.inter_subset_right hu₁_vτ hy₁_τ
          hc₁_pos (le_of_lt hc₁_lt1) hcomb_S
      have hlo_S : u_lo a ∈ S :=
        hSubWeight (u_lo a) (u_hi a) α_a β_a hlo_vτ hhi_vτ hαa hβa hαβa (hwL_a ▸ hx_S)
      have hhi_S : u_hi a ∈ S :=
        hSubWeight (u_hi a) (u_lo a) β_a α_a hhi_vτ hlo_vτ hβa hαa
          (by linarith) (by rwa [add_comm (β_a • u_hi a), ← hwL_a])
      exact ((hStrad_u a haQ).2.2.2.2.2 t ht).mpr ⟨hlo_S.1, hhi_S.1⟩

  refine ⟨?_, ?_, ?_⟩
  · intro x hx_Vb
    obtain ⟨j, hx_seg⟩ := hMemVbdry x hx_Vb
    obtain ⟨τ, hτ_K, _, _, hSeg_τ⟩ := hEdgeTau j
    exact Set.mem_iUnion₂.mpr ⟨τ, hτ_K, hSeg_τ hx_seg⟩
  · intro t ht_ns x ⟨hx_t, hx_Vb⟩
    have ht_filt := List.mem_filter.mp ht_ns
    have ht_K : t ∈ K := ht_filt.1
    have ht_W : surfTriHull t ∩ plEdgeUnion W_γ ⊆ {Q} :=
      hW_nonSlice t ht_K (hOfDecTrue ht_filt.2)
    obtain ⟨j, hx_seg⟩ := hMemVbdry x hx_Vb
    dsimp only at hx_seg
    let jn : Fin W_γ.length :=
      ⟨(j.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
    obtain ⟨τ_j, hτ_j_K, hWj_τ, hWjn_τ, _⟩ := hEdgeTau j
    rw [segment_eq_image₂] at hx_seg
    rcases hx_seg with ⟨⟨α, β⟩, ⟨hα0, hβ0, hαβ⟩, hx_comb⟩
    dsimp only at hα0 hβ0 hαβ hx_comb
    have hWj_pl : W_γ[j.val]'j.isLt ∈ plEdgeUnion W_γ :=
      Set.mem_iUnion.mpr ⟨j, left_mem_segment ℝ _ _⟩
    have hWjn_pl : W_γ[jn.val]'jn.isLt ∈ plEdgeUnion W_γ :=
      Set.mem_iUnion.mpr ⟨j, right_mem_segment ℝ _ _⟩
    have hTerm1 : α • wL j (z_cut j) = α • Q := by
      rcases eq_or_lt_of_le hα0 with rfl | hα_pos
      · simp
      · have hβ_eq : β = 1 - α := by linarith
        have hx_t' : α • wL j (z_cut j) + (1 - α) • wL jn (z_cut jn) ∈ surfTriHull t := by
          rwa [← hβ_eq, hx_comb]
        have hWj_t : W_γ[j.val]'j.isLt ∈ surfTriHull t :=
          hPosTransfer j jn τ_j t α hτ_j_K ht_K hWj_τ hWjn_τ hα_pos (by linarith) hx_t'
        have hjQ : W_γ[j.val]'j.isLt = Q :=
          Set.mem_singleton_iff.mp (ht_W ⟨hWj_t, hWj_pl⟩)
        rw [hwL_Q j hjQ]
    have hTerm2 : β • wL jn (z_cut jn) = β • Q := by
      rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
      · simp
      · have hα_eq : α = 1 - β := by linarith
        have hx_t' : β • wL jn (z_cut jn) + (1 - β) • wL j (z_cut j) ∈ surfTriHull t := by
          rwa [add_comm, ← hα_eq, hx_comb]
        have hWjn_t : W_γ[jn.val]'jn.isLt ∈ surfTriHull t :=
          hPosTransfer jn j τ_j t β hτ_j_K ht_K hWjn_τ hWj_τ hβ_pos (by linarith) hx_t'
        have hjnQ : W_γ[jn.val]'jn.isLt = Q :=
          Set.mem_singleton_iff.mp (ht_W ⟨hWjn_t, hWjn_pl⟩)
        rw [hwL_Q jn hjnQ]
    rw [Set.mem_singleton_iff, ← hx_comb, hTerm1, hTerm2, ← add_smul, hαβ, one_smul]
  · intro k t ht_K kn hSeg_t
    obtain ⟨τ_k, _, hτ_uniq, hτ_slice, _⟩ := hW_strad k
    have ht_eq : t = τ_k := hτ_uniq t ht_K hSeg_t
    have ht_slice : surfTriHull t ∩ {y : R3 | y 2 = Q 2} =
        segment ℝ (W_γ[k.val]'k.isLt) (W_γ[kn.val]'kn.isLt) := ht_eq ▸ hτ_slice
    have hr_in_k : ∀ r : Fin W_γ.length,
        W_γ[r.val]'r.isLt ∈ surfTriHull t → r = k ∨ r = kn := by
      intro r hr_t
      have hr_seg : W_γ[r.val]'r.isLt ∈
          segment ℝ (W_γ[k.val]'k.isLt) (W_γ[kn.val]'kn.isLt) := by
        rw [← ht_slice]
        exact ⟨hr_t, (hW_verts r).1⟩
      exact hVertEdgeInc r k hr_seg
    apply Set.Subset.antisymm
    · rintro x ⟨hx_t, hx_Vb⟩
      obtain ⟨j, hx_seg⟩ := hMemVbdry x hx_Vb
      dsimp only at hx_seg
      let jn : Fin W_γ.length :=
        ⟨(j.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
      obtain ⟨τ_j, hτ_j_K, hWj_τ, hWjn_τ, _⟩ := hEdgeTau j
      have hj_ne_jn : j ≠ jn := by
        intro hEq
        let jP : Fin P.length := ⟨j.val, by rw [hPW_len]; exact j.isLt⟩
        have hP1 : P[jP.val]'jP.isLt = projXY (W_γ[j.val]'j.isLt) := by simp [P, jP]
        have hP2 : P[(jP.val + 1) % P.length]'(Nat.mod_lt _ h0_lt_P) =
            projXY (W_γ[jn.val]'jn.isLt) := by simp [P, jP, jn, hPW_len]
        exact hSimpP.2.1 jP (by rw [hP1, hP2, hEq])
      have hx_seg_orig : x ∈ segment ℝ (wL j (z_cut j)) (wL jn (z_cut jn)) := hx_seg
      rw [segment_eq_image₂] at hx_seg
      rcases hx_seg with ⟨⟨α, β⟩, ⟨hα0, hβ0, hαβ⟩, hx_comb⟩
      dsimp only at hα0 hβ0 hαβ hx_comb
      rcases eq_or_lt_of_le hα0 with rfl | hα_pos
      · have hβ1 : β = 1 := by linarith
        have hx_eq_jn : x = wL jn (z_cut jn) := by
          rw [← hx_comb, hβ1, zero_smul, zero_add, one_smul]
        have hx_t' : (1 : ℝ) • wL jn (z_cut jn) + (1 - (1 : ℝ)) • wL j (z_cut j) ∈ surfTriHull t := by
          rw [one_smul, sub_self, zero_smul, add_zero, ← hx_eq_jn]
          exact hx_t
        have hWjn_t : W_γ[jn.val]'jn.isLt ∈ surfTriHull t :=
          hPosTransfer jn j τ_j t 1 hτ_j_K ht_K hWjn_τ hWj_τ zero_lt_one le_rfl hx_t'
        rcases hr_in_k jn hWjn_t with hjn_k | hjn_kn
        · rw [hx_eq_jn, hjn_k]; exact left_mem_segment ℝ _ _
        · rw [hx_eq_jn, hjn_kn]; exact right_mem_segment ℝ _ _
      · rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
        · have hα1 : α = 1 := by linarith
          have hx_eq_j : x = wL j (z_cut j) := by
            rw [← hx_comb, hα1, one_smul, zero_smul, add_zero]
          have hx_t' : (1 : ℝ) • wL j (z_cut j) + (1 - (1 : ℝ)) • wL jn (z_cut jn) ∈ surfTriHull t := by
            rw [one_smul, sub_self, zero_smul, add_zero, ← hx_eq_j]
            exact hx_t
          have hWj_t : W_γ[j.val]'j.isLt ∈ surfTriHull t :=
            hPosTransfer j jn τ_j t 1 hτ_j_K ht_K hWj_τ hWjn_τ zero_lt_one le_rfl hx_t'
          rcases hr_in_k j hWj_t with hj_k | hj_kn
          · rw [hx_eq_j, hj_k]; exact left_mem_segment ℝ _ _
          · rw [hx_eq_j, hj_kn]; exact right_mem_segment ℝ _ _
        · have hβ_eq : β = 1 - α := by linarith
          have hx_t1 : α • wL j (z_cut j) + (1 - α) • wL jn (z_cut jn) ∈ surfTriHull t := by
            rwa [← hβ_eq, hx_comb]
          have hWj_t : W_γ[j.val]'j.isLt ∈ surfTriHull t :=
            hPosTransfer j jn τ_j t α hτ_j_K ht_K hWj_τ hWjn_τ hα_pos (by linarith) hx_t1
          have hα_eq : α = 1 - β := by linarith
          have hx_t2 : β • wL jn (z_cut jn) + (1 - β) • wL j (z_cut j) ∈ surfTriHull t := by
            rwa [add_comm, ← hα_eq, hx_comb]
          have hWjn_t : W_γ[jn.val]'jn.isLt ∈ surfTriHull t :=
            hPosTransfer jn j τ_j t β hτ_j_K ht_K hWjn_τ hWj_τ hβ_pos (by linarith) hx_t2
          rcases hr_in_k j hWj_t with hj_eq | hj_eq <;>
            rcases hr_in_k jn hWjn_t with hjn_eq | hjn_eq
          · exact absurd (hj_eq.trans hjn_eq.symm) hj_ne_jn
          · rwa [hj_eq, hjn_eq] at hx_seg_orig
          · rw [segment_symm]
            rwa [hj_eq, hjn_eq] at hx_seg_orig
          · exact absurd (hj_eq.trans hjn_eq.symm) hj_ne_jn
    · intro x hx_seg
      have hWk_t : W_γ[k.val]'k.isLt ∈ surfTriHull t := hSeg_t (left_mem_segment ℝ _ _)
      have hWkn_t : W_γ[kn.val]'kn.isLt ∈ surfTriHull t := hSeg_t (right_mem_segment ℝ _ _)
      have hx_t : x ∈ surfTriHull t :=
        (convex_convexHull ℝ _).segment_subset
          (hwL_in_hull k t ht_K hWk_t) (hwL_in_hull kn t ht_K hWkn_t) hx_seg
      exact ⟨hx_t, hSegSubVbdry k hx_seg⟩


theorem pinched_q_vertex_ear_tri_clearance : ∀ (Q u₁ u₂ w_b₀ b_lo b_hi w_c₀ c_lo c_hi : R3),
      ¬ Collinear ℝ ({Q, u₁, u₂} : Set R3) →
      u₁ 2 ≠ Q 2 →
      u₂ 2 ≠ Q 2 →
      w_b₀ ≠ Q →
      w_c₀ ≠ Q →
      w_b₀ 2 = Q 2 →
      w_c₀ 2 = Q 2 →
      b_lo 2 < Q 2 →
      Q 2 < b_hi 2 →
      w_b₀ ∈ openSegment ℝ b_lo b_hi →
      c_lo 2 < Q 2 →
      Q 2 < c_hi 2 →
      w_c₀ ∈ openSegment ℝ c_lo c_hi →
      det2D (projXY w_b₀ - projXY Q) (projXY w_c₀ - projXY Q) ≠ 0 →
      convexHull ℝ ({Q, u₁, u₂} : Set R3) ∩
          (embedXYAtZ (Q 2) '' triHull2D (projXY Q, projXY w_b₀, projXY w_c₀)) ⊆ {Q} →
      ∃ δ_q : ℝ, 0 < δ_q ∧ ∀ δ ∈ Set.Ioo (0 : ℝ) δ_q,
        ∀ z_b z_c : ℝ,
          ((z_b ∈ Set.Ioo (Q 2 - δ) (Q 2) ∧ z_c ∈ Set.Ioo (Q 2 - δ) (Q 2)) ∨
           (z_b ∈ Set.Ioo (Q 2) (Q 2 + δ) ∧ z_c ∈ Set.Ioo (Q 2) (Q 2 + δ))) →
          convexHull ℝ ({Q, linePtZ Q w_b₀ b_lo b_hi z_b, linePtZ Q w_c₀ c_lo c_hi z_c} : Set R3) ∩
              convexHull ℝ ({Q, u₁, u₂} : Set R3) ⊆ {Q} :=
by
  intro Q u₁ u₂ w_b₀ b_lo b_hi w_c₀ c_lo c_hi
    hNonCol hu₁_z hu₂_z hwb_ne hwc_ne hwb_z hwc_z
    hblo hbhi hwb_seg hclo hchi hwc_seg hdet hInter0

  
  have hDecFalse : ∀ {P_prop : Prop} (dP : Decidable P_prop), ¬ P_prop → @decide P_prop dP = false := by
    intro P_prop dP hn
    cases dP with
    | isTrue h => exact absurd h hn
    | isFalse _ => rfl

  have hProjAdd : ∀ u v : R3, projXY (u + v) = projXY u + projXY v := by
    intro u v; ext <;> rfl
  have hProjSub : ∀ u v : R3, projXY (u - v) = projXY u - projXY v := by
    intro u v; ext <;> rfl
  have hProjSmul : ∀ (r : ℝ) (u : R3), projXY (r • u) = r • projXY u := by
    intro r u; ext <;> rfl
  have hProjNorm : ∀ v : R3, ‖projXY v‖ ≤ ‖v‖ := by
    intro v
    rw [Prod.norm_def]
    exact max_le (PiLp.norm_apply_le v 0) (PiLp.norm_apply_le v 1)

  have hLineProps : ∀ (w₀ lo hi : R3),
      w₀ ≠ Q → w₀ 2 = Q 2 → lo 2 < Q 2 → Q 2 < hi 2 → w₀ ∈ openSegment ℝ lo hi →
      ∀ z : ℝ,
        (linePtZ Q w₀ lo hi z) 2 = z ∧
        ‖linePtZ Q w₀ lo hi z - w₀‖ = (‖hi - lo‖ / (hi 2 - lo 2)) * |z - Q 2| := by
    intro w₀ lo hi hw_ne hw_z hlo hhi hseg z
    have hd_pos : 0 < hi 2 - lo 2 := by linarith
    have hd_ne : hi 2 - lo 2 ≠ 0 := ne_of_gt hd_pos
    rw [openSegment_eq_image₂] at hseg
    rcases hseg with ⟨⟨α, β⟩, ⟨_, _, hαβ⟩, hw_comb⟩
    dsimp only at hαβ hw_comb
    have hw_z_eq : α * lo 2 + β * hi 2 = Q 2 := by
      calc α * lo 2 + β * hi 2
          = (α • lo + β • hi) 2 := rfl
        _ = w₀ 2 := by rw [hw_comb]
        _ = Q 2 := hw_z
    have hα_eq : α = (hi 2 - Q 2) / (hi 2 - lo 2) := by
      rw [eq_div_iff hd_ne]
      linear_combination (hi 2) * hαβ - hw_z_eq
    have hβ_eq : β = (Q 2 - lo 2) / (hi 2 - lo 2) := by
      rw [eq_div_iff hd_ne]
      linear_combination hw_z_eq - (lo 2) * hαβ
    have hw_val : linePtZ Q w₀ lo hi z =
        ((hi 2 - z) / (hi 2 - lo 2)) • lo + ((z - lo 2) / (hi 2 - lo 2)) • hi := by
      dsimp only [linePtZ]
      simp [hDecFalse _ hw_ne]
    have hz_coord : (linePtZ Q w₀ lo hi z) 2 = z := by
      rw [hw_val]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hd_ne]
      ring
    have hDiff : linePtZ Q w₀ lo hi z - w₀ =
        ((z - Q 2) / (hi 2 - lo 2)) • (hi - lo) := by
      rw [hw_val, ← hw_comb, hα_eq, hβ_eq]
      ext i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hd_ne]
      ring
    refine ⟨hz_coord, ?_⟩
    rw [hDiff, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hd_pos]
    ring

  let S_b : ℝ := ‖b_hi - b_lo‖ / (b_hi 2 - b_lo 2)
  let S_c : ℝ := ‖c_hi - c_lo‖ / (c_hi 2 - c_lo 2)
  let S_bc : ℝ := max S_b S_c
  have hSb_nn : 0 ≤ S_b := div_nonneg (norm_nonneg _) (by linarith)
  have hS_bc_nn : 0 ≤ S_bc := le_trans hSb_nn (le_max_left _ _)
  have hwb_z_eval : ∀ z : ℝ, (linePtZ Q w_b₀ b_lo b_hi z) 2 = z :=
    fun z => (hLineProps w_b₀ b_lo b_hi hwb_ne hwb_z hblo hbhi hwb_seg z).1
  have hwc_z_eval : ∀ z : ℝ, (linePtZ Q w_c₀ c_lo c_hi z) 2 = z :=
    fun z => (hLineProps w_c₀ c_lo c_hi hwc_ne hwc_z hclo hchi hwc_seg z).1
  have hwb_proj_le : ∀ z : ℝ, ‖projXY (linePtZ Q w_b₀ b_lo b_hi z - w_b₀)‖ ≤ S_bc * |z - Q 2| := by
    intro z
    calc ‖projXY (linePtZ Q w_b₀ b_lo b_hi z - w_b₀)‖
        ≤ ‖linePtZ Q w_b₀ b_lo b_hi z - w_b₀‖ := hProjNorm _
      _ = S_b * |z - Q 2| := (hLineProps w_b₀ b_lo b_hi hwb_ne hwb_z hblo hbhi hwb_seg z).2
      _ ≤ S_bc * |z - Q 2| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  have hwc_proj_le : ∀ z : ℝ, ‖projXY (linePtZ Q w_c₀ c_lo c_hi z - w_c₀)‖ ≤ S_bc * |z - Q 2| := by
    intro z
    calc ‖projXY (linePtZ Q w_c₀ c_lo c_hi z - w_c₀)‖
        ≤ ‖linePtZ Q w_c₀ c_lo c_hi z - w_c₀‖ := hProjNorm _
      _ = S_c * |z - Q 2| := (hLineProps w_c₀ c_lo c_hi hwc_ne hwc_z hclo hchi hwc_seg z).2
      _ ≤ S_bc * |z - Q 2| := mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)

  
  have hTriBary3 : ∀ (v₁ v₂ v₃ : R3), ∀ y ∈ convexHull ℝ ({v₁, v₂, v₃} : Set R3),
      ∃ a₁ a₂ a₃ : ℝ, 0 ≤ a₁ ∧ 0 ≤ a₂ ∧ 0 ≤ a₃ ∧ a₁ + a₂ + a₃ = 1 ∧
        y = a₁ • v₁ + a₂ • v₂ + a₃ • v₃ := by
    intro v₁ v₂ v₃ y hy
    let B : Set R3 := {z : R3 | ∃ a₁ a₂ a₃ : ℝ,
      0 ≤ a₁ ∧ 0 ≤ a₂ ∧ 0 ≤ a₃ ∧ a₁ + a₂ + a₃ = 1 ∧ z = a₁ • v₁ + a₂ • v₂ + a₃ • v₃}
    have hSub : ({v₁, v₂, v₃} : Set R3) ⊆ B := by
      rintro v (rfl | rfl | rfl)
      · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    have hConv : Convex ℝ B := by
      rintro x₁ ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, has, rfl⟩
             x₂ ⟨b₁, b₂, b₃, hb₁, hb₂, hb₃, hbs, rfl⟩ α β hα hβ hαβ
      refine ⟨α * a₁ + β * b₁, α * a₂ + β * b₂, α * a₃ + β * b₃,
        by positivity, by positivity, by positivity, by nlinarith, ?_⟩
      ext j; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    exact convexHull_min hSub hConv hy

  have hBarySub : ∀ {v₁ v₂ : R3} {b₀ b₁ b₂ : ℝ},
      b₀ + b₁ + b₂ = 1 →
      (b₀ • Q + b₁ • v₁ + b₂ • v₂) - Q = b₁ • (v₁ - Q) + b₂ • (v₂ - Q) := by
    intro v₁ v₂ b₀ b₁ b₂ hsum
    have hb0 : b₀ = 1 - b₁ - b₂ := by linarith
    rw [hb0]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have hCombMemTri2D : ∀ (p₁ p₂ p₃ : ℝ × ℝ) {a₁ a₂ a₃ : ℝ},
      0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ a₃ → a₁ + a₂ + a₃ = 1 →
      a₁ • p₁ + a₂ • p₂ + a₃ • p₃ ∈ triHull2D (p₁, p₂, p₃) := by
    intro p₁ p₂ p₃ a₁ a₂ a₃ ha₁ ha₂ ha₃ has
    dsimp only [triHull2D]
    have h1 : p₁ ∈ convexHull ℝ ({p₁, p₂, p₃} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
    have h2 : p₂ ∈ convexHull ℝ ({p₁, p₂, p₃} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
    have h3 : p₃ ∈ convexHull ℝ ({p₁, p₂, p₃} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
    by_cases h12 : a₁ + a₂ = 0
    · have ha1_0 : a₁ = 0 := by linarith
      have ha2_0 : a₂ = 0 := by linarith
      have ha3_1 : a₃ = 1 := by linarith
      simpa [ha1_0, ha2_0, ha3_1] using h3
    · have h12_pos : 0 < a₁ + a₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
      have h12_ne : a₁ + a₂ ≠ 0 := ne_of_gt h12_pos
      let u₁₂ : ℝ × ℝ := (a₁ / (a₁ + a₂)) • p₁ + (a₂ / (a₁ + a₂)) • p₂
      have hu₁₂ : u₁₂ ∈ convexHull ℝ ({p₁, p₂, p₃} : Set (ℝ × ℝ)) :=
        (convex_convexHull ℝ _) h1 h2 (div_nonneg ha₁ (le_of_lt h12_pos))
          (div_nonneg ha₂ (le_of_lt h12_pos)) (by field_simp [h12_ne])
      have hEq : (a₁ + a₂) • u₁₂ + a₃ • p₃ = a₁ • p₁ + a₂ • p₂ + a₃ • p₃ := by
        dsimp only [u₁₂]
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12_ne, mul_div_cancel₀ _ h12_ne]
      rw [← hEq]
      exact (convex_convexHull ℝ _) hu₁₂ h3 (le_of_lt h12_pos) ha₃ has

  let p_b₀ : ℝ × ℝ := projXY w_b₀ - projXY Q
  let p_c₀ : ℝ × ℝ := projXY w_c₀ - projXY Q
  let S₀ : Set (ℝ × ℝ) := segment ℝ p_b₀ p_c₀
  have hZeroNotMemS₀ : (0 : ℝ × ℝ) ∉ S₀ := by
    intro h0
    dsimp only [S₀] at h0
    rw [segment_eq_image] at h0
    rcases h0 with ⟨θ, _, hComb⟩
    have h1 : (1 - θ) * p_b₀.1 + θ * p_c₀.1 = 0 := congrArg Prod.fst hComb
    have h2 : (1 - θ) * p_b₀.2 + θ * p_c₀.2 = 0 := congrArg Prod.snd hComb
    apply hdet
    change p_b₀.1 * p_c₀.2 - p_b₀.2 * p_c₀.1 = 0
    linear_combination (p_c₀.2 - p_b₀.2) * h1 - (p_c₀.1 - p_b₀.1) * h2
  have hCompS₀ : IsCompact S₀ := by
    dsimp only [S₀]
    rw [segment_eq_image]
    exact isCompact_Icc.image
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))
  have hNeS₀ : S₀.Nonempty := ⟨p_b₀, left_mem_segment ℝ p_b₀ p_c₀⟩
  obtain ⟨q_min, hq_min_mem, hq_min⟩ :=
    hCompS₀.exists_isMinOn hNeS₀ continuous_norm.continuousOn
  have hq_min_le : ∀ q ∈ S₀, ‖q_min‖ ≤ ‖q‖ := isMinOn_iff.mp hq_min
  have hq_min_ne : q_min ≠ (0 : ℝ × ℝ) := by
    intro hEq
    rw [hEq] at hq_min_mem
    exact hZeroNotMemS₀ hq_min_mem
  let r₀ : ℝ := ‖q_min‖
  have hr₀_pos : 0 < r₀ := norm_pos_iff.mpr hq_min_ne

  
  have hSignedClearance : ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) →
      ∃ δ_σ : ℝ, 0 < δ_σ ∧ ∀ δ ∈ Set.Ioo (0 : ℝ) δ_σ,
        ∀ z_b z_c : ℝ,
          0 < σ * (z_b - Q 2) → σ * (z_b - Q 2) < δ →
          0 < σ * (z_c - Q 2) → σ * (z_c - Q 2) < δ →
          convexHull ℝ ({Q, linePtZ Q w_b₀ b_lo b_hi z_b, linePtZ Q w_c₀ c_lo c_hi z_c} : Set R3) ∩
              convexHull ℝ ({Q, u₁, u₂} : Set R3) ⊆ {Q} := by
    intro σ hσ
    have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    have hAbsSigma : ∀ t : ℝ, 0 < σ * t → |t| = σ * t := by
      intro t ht
      rcases hσ with rfl | rfl
      · rw [one_mul] at ht ⊢; exact abs_of_pos ht
      · have ht_neg : t < 0 := by linarith
        rw [abs_of_neg ht_neg]; ring

    
    have hEarConeDecomp : ∀ {δ z_b z_c : ℝ} {y : R3},
        0 < δ →
        0 < σ * (z_b - Q 2) → σ * (z_b - Q 2) < δ →
        0 < σ * (z_c - Q 2) → σ * (z_c - Q 2) < δ →
        y ∈ convexHull ℝ ({Q, linePtZ Q w_b₀ b_lo b_hi z_b, linePtZ Q w_c₀ c_lo c_hi z_c} : Set R3) →
        y ≠ Q →
        ∃ (Λ : ℝ) (q_θ err : ℝ × ℝ),
          0 < Λ ∧
          0 < σ * (y 2 - Q 2) ∧
          σ * (y 2 - Q 2) < Λ * δ ∧
          q_θ ∈ S₀ ∧
          Λ⁻¹ • projXY (y - Q) = q_θ + err ∧
          ‖err‖ ≤ S_bc * δ := by
      intro δ z_b z_c y _ hzb_pos hzb_lt hzc_pos hzc_lt hy_ear hy_ne
      let w_b := linePtZ Q w_b₀ b_lo b_hi z_b
      let w_c := linePtZ Q w_c₀ c_lo c_hi z_c
      obtain ⟨a₀, a_b, a_c, ha₀, ha_b, ha_c, ha_sum, hy_eq⟩ := hTriBary3 Q w_b w_c y hy_ear
      let Λ : ℝ := a_b + a_c
      have hΛ_pos : 0 < Λ := by
        by_contra hle
        have hb0 : a_b = 0 := by dsimp only [Λ] at hle; linarith
        have hc0 : a_c = 0 := by dsimp only [Λ] at hle; linarith
        have h01 : a₀ = 1 := by linarith
        apply hy_ne
        rw [hy_eq, h01, hb0, hc0]
        simp
      have hΛ_ne : Λ ≠ 0 := ne_of_gt hΛ_pos
      have hy_sub : y - Q = a_b • (w_b - Q) + a_c • (w_c - Q) := by
        rw [hy_eq, hBarySub ha_sum]
      have hy_z_eq : σ * (y 2 - Q 2) = a_b * (σ * (z_b - Q 2)) + a_c * (σ * (z_c - Q 2)) := by
        have h2 : (y - Q) 2 = a_b * (w_b 2 - Q 2) + a_c * (w_c 2 - Q 2) := by
          rw [hy_sub]
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        have hwb2 : w_b 2 = z_b := hwb_z_eval z_b
        have hwc2 : w_c 2 = z_c := hwc_z_eval z_c
        calc σ * (y 2 - Q 2) = σ * (y - Q) 2 := rfl
          _ = σ * (a_b * (w_b 2 - Q 2) + a_c * (w_c 2 - Q 2)) := by rw [h2]
          _ = a_b * (σ * (z_b - Q 2)) + a_c * (σ * (z_c - Q 2)) := by rw [hwb2, hwc2]; ring
      have hy_z_pos : 0 < σ * (y 2 - Q 2) := by
        rw [hy_z_eq]
        rcases eq_or_lt_of_le ha_b with hab0 | hab_pos
        · have hac_pos : 0 < a_c := by dsimp only [Λ] at hΛ_pos; linarith
          rw [← hab0, zero_mul, zero_add]
          exact mul_pos hac_pos hzc_pos
        · exact add_pos_of_pos_of_nonneg (mul_pos hab_pos hzb_pos)
            (mul_nonneg ha_c (le_of_lt hzc_pos))
      have hy_z_lt : σ * (y 2 - Q 2) < Λ * δ := by
        rw [hy_z_eq]
        dsimp only [Λ]
        rcases eq_or_lt_of_le ha_b with hab0 | hab_pos
        · have hac_pos : 0 < a_c := by linarith
          rw [← hab0, zero_mul, zero_add, zero_add]
          exact mul_lt_mul_of_pos_left hzc_lt hac_pos
        · have h1 : a_b * (σ * (z_b - Q 2)) < a_b * δ := mul_lt_mul_of_pos_left hzb_lt hab_pos
          have h2 : a_c * (σ * (z_c - Q 2)) ≤ a_c * δ :=
            mul_le_mul_of_nonneg_left (le_of_lt hzc_lt) ha_c
          linarith
      let θ : ℝ := a_c / Λ
      have hθ0 : 0 ≤ θ := div_nonneg ha_c (le_of_lt hΛ_pos)
      have h1θ : 1 - θ = a_b / Λ := by
        dsimp only [θ]
        rw [eq_div_iff hΛ_ne, sub_mul, one_mul, div_mul_cancel₀ _ hΛ_ne]
        dsimp only [Λ]
        ring
      have h1θ0 : 0 ≤ 1 - θ := by
        rw [h1θ]
        exact div_nonneg ha_b (le_of_lt hΛ_pos)
      have hθ1 : θ ≤ 1 := by linarith
      let q_θ : ℝ × ℝ := (1 - θ) • p_b₀ + θ • p_c₀
      have hq_θ_mem : q_θ ∈ S₀ := by
        dsimp only [S₀]
        rw [segment_eq_image]
        exact ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      let err : ℝ × ℝ := (1 - θ) • projXY (w_b - w_b₀) + θ • projXY (w_c - w_c₀)
      have hProjEq : Λ⁻¹ • projXY (y - Q) = q_θ + err := by
        rw [hy_sub, hProjAdd, hProjSmul, hProjSmul]
        dsimp only [q_θ, err, p_b₀, p_c₀]
        rw [h1θ]
        dsimp only [θ]
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, projXY, smul_eq_mul, PiLp.sub_apply] <;>
          field_simp [hΛ_ne] <;> ring
      have hzb_abs : |z_b - Q 2| ≤ δ := by
        rw [hAbsSigma _ hzb_pos]
        exact le_of_lt hzb_lt
      have hzc_abs : |z_c - Q 2| ≤ δ := by
        rw [hAbsSigma _ hzc_pos]
        exact le_of_lt hzc_lt
      have herr_b : ‖projXY (w_b - w_b₀)‖ ≤ S_bc * δ :=
        le_trans (hwb_proj_le z_b) (mul_le_mul_of_nonneg_left hzb_abs hS_bc_nn)
      have herr_c : ‖projXY (w_c - w_c₀)‖ ≤ S_bc * δ :=
        le_trans (hwc_proj_le z_c) (mul_le_mul_of_nonneg_left hzc_abs hS_bc_nn)
      have herr_le : ‖err‖ ≤ S_bc * δ := by
        dsimp only [err]
        calc ‖(1 - θ) • projXY (w_b - w_b₀) + θ • projXY (w_c - w_c₀)‖
            ≤ ‖(1 - θ) • projXY (w_b - w_b₀)‖ + ‖θ • projXY (w_c - w_c₀)‖ := norm_add_le _ _
          _ = (1 - θ) * ‖projXY (w_b - w_b₀)‖ + θ * ‖projXY (w_c - w_c₀)‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg h1θ0, Real.norm_of_nonneg hθ0]
          _ ≤ (1 - θ) * (S_bc * δ) + θ * (S_bc * δ) :=
              add_le_add (mul_le_mul_of_nonneg_left herr_b h1θ0)
                (mul_le_mul_of_nonneg_left herr_c hθ0)
          _ = S_bc * δ := by ring
      exact ⟨Λ, q_θ, err, hΛ_pos, hy_z_pos, hy_z_lt, hq_θ_mem, hProjEq, herr_le⟩

    
    have hOppClear : ∀ (u_neg u_pos : R3),
        ({Q, u₁, u₂} : Set R3) = {Q, u_neg, u_pos} →
        σ * (u_neg 2 - Q 2) < 0 →
        0 < σ * (u_pos 2 - Q 2) →
        ∃ δ_σ : ℝ, 0 < δ_σ ∧ ∀ δ ∈ Set.Ioo (0 : ℝ) δ_σ,
          ∀ z_b z_c : ℝ,
            0 < σ * (z_b - Q 2) → σ * (z_b - Q 2) < δ →
            0 < σ * (z_c - Q 2) → σ * (z_c - Q 2) < δ →
            convexHull ℝ ({Q, linePtZ Q w_b₀ b_lo b_hi z_b, linePtZ Q w_c₀ c_lo c_hi z_c} : Set R3) ∩
                convexHull ℝ ({Q, u₁, u₂} : Set R3) ⊆ {Q} := by
      intro u_neg u_pos hSetEq hu_neg_lt hu_pos_gt
      let h_neg : ℝ := -(σ * (u_neg 2 - Q 2))
      let h_pos : ℝ := σ * (u_pos 2 - Q 2)
      have hh_neg : 0 < h_neg := by dsimp only [h_neg]; linarith
      have hh_pos : 0 < h_pos := hu_pos_gt
      have hh_sum : 0 < h_pos + h_neg := by linarith
      have hh_sum_ne : h_pos + h_neg ≠ 0 := ne_of_gt hh_sum
      have hh_pos_ne : h_pos ≠ 0 := ne_of_gt hh_pos
      let w_seg : R3 := (h_pos / (h_pos + h_neg)) • u_neg + (h_neg / (h_pos + h_neg)) • u_pos
      have hw_seg_hull : w_seg ∈ convexHull ℝ ({Q, u₁, u₂} : Set R3) := by
        rw [hSetEq]
        have hun : u_neg ∈ convexHull ℝ ({Q, u_neg, u_pos} : Set R3) :=
          subset_convexHull ℝ _ (by simp)
        have hup : u_pos ∈ convexHull ℝ ({Q, u_neg, u_pos} : Set R3) :=
          subset_convexHull ℝ _ (by simp)
        exact (convex_convexHull ℝ _) hun hup
          (div_nonneg (le_of_lt hh_pos) (le_of_lt hh_sum))
          (div_nonneg (le_of_lt hh_neg) (le_of_lt hh_sum))
          (by field_simp [hh_sum_ne])
      have hQ_hull : Q ∈ convexHull ℝ ({Q, u₁, u₂} : Set R3) :=
        subset_convexHull ℝ _ (by simp)
      have hw_seg_sub : w_seg - Q =
          (h_pos / (h_pos + h_neg)) • (u_neg - Q) +
          (h_neg / (h_pos + h_neg)) • (u_pos - Q) := by
        dsimp only [w_seg]
        ext i
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hh_sum_ne]
        ring
      have hw_seg_z : w_seg 2 = Q 2 := by
        have hσ_wz : σ * (w_seg 2 - Q 2) = 0 := by
          have h2 : w_seg 2 - Q 2 =
              (h_pos / (h_pos + h_neg)) * (u_neg 2 - Q 2) +
              (h_neg / (h_pos + h_neg)) * (u_pos 2 - Q 2) := by
            calc w_seg 2 - Q 2 = (w_seg - Q) 2 := rfl
              _ = (h_pos / (h_pos + h_neg)) * (u_neg 2 - Q 2) +
                  (h_neg / (h_pos + h_neg)) * (u_pos 2 - Q 2) := by
                    rw [hw_seg_sub]
                    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          rw [h2]
          have hn_eq : σ * (u_neg 2 - Q 2) = -h_neg := by dsimp only [h_neg]; ring
          have hp_eq : σ * (u_pos 2 - Q 2) = h_pos := rfl
          calc σ * ((h_pos / (h_pos + h_neg)) * (u_neg 2 - Q 2) +
                    (h_neg / (h_pos + h_neg)) * (u_pos 2 - Q 2))
              = (h_pos / (h_pos + h_neg)) * (σ * (u_neg 2 - Q 2)) +
                (h_neg / (h_pos + h_neg)) * (σ * (u_pos 2 - Q 2)) := by ring
            _ = (h_pos / (h_pos + h_neg)) * (-h_neg) +
                (h_neg / (h_pos + h_neg)) * h_pos := by rw [hn_eq, hp_eq]
            _ = 0 := by field_simp [hh_sum_ne]; ring
        have hwz0 : w_seg 2 - Q 2 = 0 := (mul_eq_zero.mp hσ_wz).resolve_left hσ_ne
        linarith
      let v_seg : ℝ × ℝ := projXY (w_seg - Q)
      have hv_seg_ne : v_seg ≠ (0 : ℝ × ℝ) := by
        intro hv0
        have hw_eq_Q : w_seg = Q := by
          ext i
          fin_cases i
          · have h0 : (w_seg - Q) 0 = 0 := congrArg Prod.fst hv0
            simp only [PiLp.sub_apply] at h0
            change w_seg 0 = Q 0
            linarith
          · have h1 : (w_seg - Q) 1 = 0 := congrArg Prod.snd hv0
            simp only [PiLp.sub_apply] at h1
            change w_seg 1 = Q 1
            linarith
          · change w_seg 2 = Q 2
            exact hw_seg_z
        apply hNonCol
        rw [hSetEq, collinear_iff_exists_forall_eq_smul_vadd]
        refine ⟨u_neg, u_pos - u_neg, ?_⟩
        rintro p (rfl | rfl | rfl)
        · refine ⟨h_neg / (h_pos + h_neg), ?_⟩
          rw [← hw_eq_Q, vadd_eq_add]
          dsimp only [w_seg]
          ext i
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp [hh_sum_ne]
          ring
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp [vadd_eq_add]⟩
      have hv_seg_norm_pos : 0 < ‖v_seg‖ := norm_pos_iff.mpr hv_seg_ne
      let L_sq : ℝ := v_seg.1 ^ 2 + v_seg.2 ^ 2
      have hL_sq_pos : 0 < L_sq := by
        by_contra hle
        have h1 : v_seg.1 = 0 := by dsimp only [L_sq] at hle; nlinarith
        have h2 : v_seg.2 = 0 := by dsimp only [L_sq] at hle; nlinarith
        exact hv_seg_ne (Prod.ext h1 h2)
      have hL_sq_ne : L_sq ≠ 0 := ne_of_gt hL_sq_pos

      
      let dot2 : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun p q => p.1 * q.1 + p.2 * q.2
      let v_perp : ℝ × ℝ := (-v_seg.2, v_seg.1)
      have hv_perp_norm : ‖v_perp‖ = ‖v_seg‖ := by
        simp only [v_perp, Prod.norm_def, Real.norm_eq_abs, abs_neg, max_comm]
      have hDot2Bound : ∀ w v : ℝ × ℝ, |dot2 w v| ≤ 2 * ‖w‖ * ‖v‖ := by
        intro w v
        have hw1 : |w.1| ≤ ‖w‖ := by
          rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact le_max_left _ _
        have hw2 : |w.2| ≤ ‖w‖ := by
          rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact le_max_right _ _
        have hv1 : |v.1| ≤ ‖v‖ := by
          rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact le_max_left _ _
        have hv2 : |v.2| ≤ ‖v‖ := by
          rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact le_max_right _ _
        have hprod1 : |w.1| * |v.1| ≤ ‖w‖ * ‖v‖ :=
          mul_le_mul hw1 hv1 (abs_nonneg _) (norm_nonneg _)
        have hprod2 : |w.2| * |v.2| ≤ ‖w‖ * ‖v‖ :=
          mul_le_mul hw2 hv2 (abs_nonneg _) (norm_nonneg _)
        dsimp only [dot2]
        calc |w.1 * v.1 + w.2 * v.2|
            ≤ |w.1 * v.1| + |w.2 * v.2| := abs_add_le _ _
          _ = |w.1| * |v.1| + |w.2| * |v.2| := by rw [abs_mul, abs_mul]
          _ ≤ ‖w‖ * ‖v‖ + ‖w‖ * ‖v‖ := add_le_add hprod1 hprod2
          _ = 2 * ‖w‖ * ‖v‖ := by ring

      let ψ : (ℝ × ℝ) → ℝ := fun q => max (|dot2 q v_perp|) (-dot2 q v_seg)
      have hCont_ψ : Continuous ψ := by
        dsimp only [ψ, dot2]
        exact (((continuous_fst.mul continuous_const).add
          (continuous_snd.mul continuous_const)).abs).max
          (((continuous_fst.mul continuous_const).add
            (continuous_snd.mul continuous_const)).neg)
      have hψ_pos_on_S₀ : ∀ q ∈ S₀, 0 < ψ q := by
        intro q hq_mem
        by_contra hnot
        have hle : ψ q ≤ 0 := le_of_not_gt hnot
        have hperp_abs_le : |dot2 q v_perp| ≤ 0 := le_trans (le_max_left _ _) hle
        have hperp_zero : dot2 q v_perp = 0 :=
          abs_eq_zero.mp (le_antisymm hperp_abs_le (abs_nonneg _))
        have hneg_le : -dot2 q v_seg ≤ 0 := le_trans (le_max_right _ _) hle
        have hdot_nn : 0 ≤ dot2 q v_seg := by linarith
        have hOrthoDecomp : L_sq • q = (dot2 q v_seg) • v_seg + (dot2 q v_perp) • v_perp := by
          ext <;> dsimp only [L_sq, dot2, v_perp, Prod.fst_add, Prod.snd_add,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
        let s : ℝ := dot2 q v_seg / L_sq
        have hq_eq_sv : q = s • v_seg := by
          have h1 : L_sq • q = (dot2 q v_seg) • v_seg := by
            rw [hOrthoDecomp, hperp_zero, zero_smul, add_zero]
          calc q = L_sq⁻¹ • (L_sq • q) := by rw [smul_smul, inv_mul_cancel₀ hL_sq_ne, one_smul]
            _ = L_sq⁻¹ • ((dot2 q v_seg) • v_seg) := by rw [h1]
            _ = s • v_seg := by dsimp only [s]; rw [smul_smul, div_eq_inv_mul]
        have hs_nn : 0 ≤ s := div_nonneg hdot_nn (le_of_lt hL_sq_pos)
        have hq_ne : q ≠ (0 : ℝ × ℝ) := by
          intro hEq
          rw [hEq] at hq_mem
          exact hZeroNotMemS₀ hq_mem
        have hs_ne : s ≠ 0 := by
          intro hs0
          apply hq_ne
          rw [hq_eq_sv, hs0, zero_smul]
        have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs_ne)
        let μ : ℝ := min 1 s⁻¹
        have hμ_pos : 0 < μ := lt_min zero_lt_one (inv_pos.mpr hs_pos)
        have hμ_le1 : μ ≤ 1 := min_le_left _ _
        have hμ_le_inv : μ ≤ s⁻¹ := min_le_right _ _
        have hμs_pos : 0 < μ * s := mul_pos hμ_pos hs_pos
        have hμs_le1 : μ * s ≤ 1 := by
          calc μ * s ≤ s⁻¹ * s := mul_le_mul_of_nonneg_right hμ_le_inv (le_of_lt hs_pos)
            _ = 1 := inv_mul_cancel₀ hs_ne
        let p_star : ℝ × ℝ := projXY Q + (μ * s) • v_seg
        let x_star : R3 := embedXYAtZ (Q 2) p_star
        have hp_star_tri : p_star ∈ triHull2D (projXY Q, projXY w_b₀, projXY w_c₀) := by
          have hq_seg := hq_mem
          dsimp only [S₀] at hq_seg
          rw [segment_eq_image] at hq_seg
          rcases hq_seg with ⟨α, ⟨hα0, hα1⟩, hq_α⟩
          have hμs_eq : (μ * s) • v_seg = μ • q := by
            rw [hq_eq_sv, smul_smul]
          have hp_comb : p_star =
              (1 - μ) • projXY Q + (μ * (1 - α)) • projXY w_b₀ + (μ * α) • projXY w_c₀ := by
            dsimp only [p_star]
            rw [hμs_eq, ← hq_α]
            dsimp only [p_b₀, p_c₀]
            ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
              Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
          rw [hp_comb]
          exact hCombMemTri2D (projXY Q) (projXY w_b₀) (projXY w_c₀)
            (by linarith)
            (mul_nonneg (le_of_lt hμ_pos) (by linarith))
            (mul_nonneg (le_of_lt hμ_pos) hα0)
            (by ring)
        have hx_star_img : x_star ∈ embedXYAtZ (Q 2) '' triHull2D (projXY Q, projXY w_b₀, projXY w_c₀) :=
          ⟨p_star, hp_star_tri, rfl⟩
        have hx_star_eq : x_star = (1 - μ * s) • Q + (μ * s) • w_seg := by
          ext i
          fin_cases i
          · simp [x_star, p_star, v_seg, embedXYAtZ, BraidClosure.mkR3, projXY]
            ring
          · simp [x_star, p_star, v_seg, embedXYAtZ, BraidClosure.mkR3, projXY]
            ring
          · simp [x_star, p_star, v_seg, embedXYAtZ, BraidClosure.mkR3, projXY, hw_seg_z]
            ring
        have hx_star_surf : x_star ∈ convexHull ℝ ({Q, u₁, u₂} : Set R3) := by
          rw [hx_star_eq]
          exact (convex_convexHull ℝ _) hQ_hull hw_seg_hull
            (by linarith) (le_of_lt hμs_pos) (by ring)
        have hx_star_Q : x_star = Q :=
          Set.mem_singleton_iff.mp (hInter0 ⟨hx_star_surf, hx_star_img⟩)
        have hp_star_Q : p_star = projXY Q := by
          have hProjX : projXY x_star = p_star := by
            ext <;> simp [x_star, embedXYAtZ, BraidClosure.mkR3, projXY]
          rw [← hProjX, hx_star_Q]
        have hμsv_zero : (μ * s) • v_seg = (0 : ℝ × ℝ) := by
          calc (μ * s) • v_seg = p_star - projXY Q := by dsimp only [p_star]; abel
            _ = (0 : ℝ × ℝ) := by rw [hp_star_Q, sub_self]
        have hv_zero : v_seg = (0 : ℝ × ℝ) :=
          (smul_eq_zero.mp hμsv_zero).resolve_left (ne_of_gt hμs_pos)
        exact hv_seg_ne hv_zero

      obtain ⟨q_ray, hq_ray_mem, hq_ray_min⟩ :=
        hCompS₀.exists_isMinOn hNeS₀ hCont_ψ.continuousOn
      let η_ray : ℝ := ψ q_ray
      have hη_ray_pos : 0 < η_ray := hψ_pos_on_S₀ q_ray hq_ray_mem
      have hη_ray_le : ∀ q ∈ S₀, η_ray ≤ ψ q := isMinOn_iff.mp hq_ray_min

      let C_rem : ℝ := ‖projXY (u_pos - Q)‖ / h_pos + S_bc
      have hC_rem_nn : 0 ≤ C_rem :=
        add_nonneg (div_nonneg (norm_nonneg _) (le_of_lt hh_pos)) hS_bc_nn
      have hDenom_pos : 0 < 4 * ‖v_seg‖ * (C_rem + 1) := by positivity
      let δ_σ : ℝ := η_ray / (4 * ‖v_seg‖ * (C_rem + 1))
      refine ⟨δ_σ, div_pos hη_ray_pos hDenom_pos, ?_⟩
      rintro δ ⟨hδ_pos, hδ_lt⟩ z_b z_c hzb_pos hzb_lt hzc_pos hzc_lt y ⟨hy_ear, hy_surf⟩
      rw [Set.mem_singleton_iff]
      by_contra hy_ne
      obtain ⟨Λ, q_θ, err, hΛ_pos, hy_z_pos, hy_z_lt, hq_θ_mem, hProjEq, herr_le⟩ :=
        hEarConeDecomp hδ_pos hzb_pos hzb_lt hzc_pos hzc_lt hy_ear hy_ne
      have hΛ_ne : Λ ≠ 0 := ne_of_gt hΛ_pos
      rw [hSetEq] at hy_surf
      obtain ⟨β₀, β_neg, β_pos, _, hβ_neg, _, hβ_sum, hy_u⟩ :=
        hTriBary3 Q u_neg u_pos y hy_surf
      have hy_sub_u : y - Q = β_neg • (u_neg - Q) + β_pos • (u_pos - Q) := by
        rw [hy_u, hBarySub hβ_sum]
      have hy_z_u : σ * (y 2 - Q 2) = -β_neg * h_neg + β_pos * h_pos := by
        have h2 : y 2 - Q 2 = β_neg * (u_neg 2 - Q 2) + β_pos * (u_pos 2 - Q 2) := by
          calc y 2 - Q 2 = (y - Q) 2 := rfl
            _ = β_neg * (u_neg 2 - Q 2) + β_pos * (u_pos 2 - Q 2) := by
                  rw [hy_sub_u]
                  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        rw [h2]
        dsimp only [h_neg, h_pos]
        ring
      have hβ_pos_eq : β_pos = (σ * (y 2 - Q 2) + β_neg * h_neg) / h_pos := by
        rw [eq_div_iff hh_pos_ne]
        linarith [hy_z_u]
      let s₁ : ℝ := β_neg * (h_pos + h_neg) / (Λ * h_pos)
      let s₂ : ℝ := σ * (y 2 - Q 2) / (Λ * h_pos)
      have hs₁_nn : 0 ≤ s₁ := by
        dsimp only [s₁]; positivity
      have hs₂_pos : 0 < s₂ := by
        dsimp only [s₂]; positivity
      have hs₂_lt : s₂ < δ / h_pos := by
        dsimp only [s₂]
        rw [div_lt_div_iff₀ (mul_pos hΛ_pos hh_pos) hh_pos]
        nlinarith
      have h3D_decomp : Λ⁻¹ • (y - Q) = s₁ • (w_seg - Q) + s₂ • (u_pos - Q) := by
        rw [hy_sub_u, hw_seg_sub, hβ_pos_eq]
        dsimp only [s₁, s₂]
        ext i
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hΛ_ne, hh_pos_ne, hh_sum_ne]
        ring
      have h2D_decomp : q_θ + err = s₁ • v_seg + s₂ • projXY (u_pos - Q) := by
        rw [← hProjEq]
        calc Λ⁻¹ • projXY (y - Q)
            = projXY (Λ⁻¹ • (y - Q)) := (hProjSmul _ _).symm
          _ = projXY (s₁ • (w_seg - Q) + s₂ • (u_pos - Q)) := by rw [h3D_decomp]
          _ = s₁ • v_seg + s₂ • projXY (u_pos - Q) := by
                rw [hProjAdd, hProjSmul, hProjSmul]
      let w_rem : ℝ × ℝ := s₂ • projXY (u_pos - Q) - err
      have hq_θ_eq : q_θ = s₁ • v_seg + w_rem := by
        dsimp only [w_rem]
        ext
        · have h1 := congrArg Prod.fst h2D_decomp
          simp only [Prod.fst_add, Prod.fst_sub] at h1 ⊢; linarith
        · have h2 := congrArg Prod.snd h2D_decomp
          simp only [Prod.snd_add, Prod.snd_sub] at h2 ⊢; linarith
      have hw_rem_lt : ‖w_rem‖ < (C_rem + 1) * δ := by
        have hs₂_norm : ‖s₂ • projXY (u_pos - Q)‖ ≤ (δ / h_pos) * ‖projXY (u_pos - Q)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (le_of_lt hs₂_pos)]
          exact mul_le_mul_of_nonneg_right (le_of_lt hs₂_lt) (norm_nonneg _)
        have hle_C : ‖w_rem‖ ≤ C_rem * δ := by
          dsimp only [w_rem, C_rem]
          calc ‖s₂ • projXY (u_pos - Q) - err‖
              ≤ ‖s₂ • projXY (u_pos - Q)‖ + ‖err‖ := norm_sub_le _ _
            _ ≤ (δ / h_pos) * ‖projXY (u_pos - Q)‖ + S_bc * δ := add_le_add hs₂_norm herr_le
            _ = (‖projXY (u_pos - Q)‖ / h_pos + S_bc) * δ := by ring
        linarith
      have hψ_b1 : |dot2 q_θ v_perp| ≤ 2 * ‖w_rem‖ * ‖v_seg‖ := by
        have hcancel : dot2 q_θ v_perp = dot2 w_rem v_perp := by
          rw [hq_θ_eq]
          dsimp only [dot2, v_perp, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        rw [hcancel, ← hv_perp_norm]
        exact hDot2Bound w_rem v_perp
      have hψ_b2 : -dot2 q_θ v_seg ≤ 2 * ‖w_rem‖ * ‖v_seg‖ := by
        have hexp : -dot2 q_θ v_seg = -s₁ * L_sq - dot2 w_rem v_seg := by
          rw [hq_θ_eq]
          dsimp only [dot2, L_sq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        have hnonpos : 0 ≤ s₁ * L_sq := mul_nonneg hs₁_nn (le_of_lt hL_sq_pos)
        calc -dot2 q_θ v_seg
            = -s₁ * L_sq - dot2 w_rem v_seg := hexp
          _ ≤ -dot2 w_rem v_seg := by linarith
          _ ≤ |dot2 w_rem v_seg| := neg_le_abs _
          _ ≤ 2 * ‖w_rem‖ * ‖v_seg‖ := hDot2Bound w_rem v_seg
      have hψ_le : ψ q_θ ≤ 2 * ‖w_rem‖ * ‖v_seg‖ := max_le hψ_b1 hψ_b2
      have hη_le : η_ray ≤ 2 * ‖w_rem‖ * ‖v_seg‖ := le_trans (hη_ray_le q_θ hq_θ_mem) hψ_le
      have hUpper_rem : 2 * ‖w_rem‖ * ‖v_seg‖ < 2 * ((C_rem + 1) * δ) * ‖v_seg‖ := by
        have h1 : 2 * ‖w_rem‖ < 2 * ((C_rem + 1) * δ) := by linarith
        exact mul_lt_mul_of_pos_right h1 hv_seg_norm_pos
      have hUpper_η : 4 * ‖v_seg‖ * (C_rem + 1) * δ < η_ray := by
        calc 4 * ‖v_seg‖ * (C_rem + 1) * δ
            = δ * (4 * ‖v_seg‖ * (C_rem + 1)) := by ring
          _ < η_ray := (lt_div_iff₀ hDenom_pos).mp hδ_lt
      have hHalf_eq : 2 * ((C_rem + 1) * δ) * ‖v_seg‖ = (4 * ‖v_seg‖ * (C_rem + 1) * δ) / 2 := by
        ring
      linarith

    
    have hsu₁_ne : σ * (u₁ 2 - Q 2) ≠ 0 := mul_ne_zero hσ_ne (sub_ne_zero.mpr hu₁_z)
    have hsu₂_ne : σ * (u₂ 2 - Q 2) ≠ 0 := mul_ne_zero hσ_ne (sub_ne_zero.mpr hu₂_z)
    rcases lt_or_gt_of_ne hsu₁_ne with hsu₁_neg | hsu₁_pos <;>
    rcases lt_or_gt_of_ne hsu₂_ne with hsu₂_neg | hsu₂_pos
    · 
      refine ⟨1, by norm_num, ?_⟩
      rintro δ ⟨hδ_pos, _⟩ z_b z_c hzb_pos hzb_lt hzc_pos hzc_lt y ⟨hy_ear, hy_surf⟩
      rw [Set.mem_singleton_iff]
      by_contra hy_ne
      obtain ⟨_, _, _, _, hy_z_pos, _, _, _, _⟩ :=
        hEarConeDecomp hδ_pos hzb_pos hzb_lt hzc_pos hzc_lt hy_ear hy_ne
      obtain ⟨β₀, β₁, β₂, _, hβ₁, hβ₂, hβ_sum, hy_u⟩ := hTriBary3 Q u₁ u₂ y hy_surf
      have hy_uz : σ * (y 2 - Q 2) = β₁ * (σ * (u₁ 2 - Q 2)) + β₂ * (σ * (u₂ 2 - Q 2)) := by
        have hy_sub_u : y - Q = β₁ • (u₁ - Q) + β₂ • (u₂ - Q) := by
          rw [hy_u, hBarySub hβ_sum]
        have h2 : y 2 - Q 2 = β₁ * (u₁ 2 - Q 2) + β₂ * (u₂ 2 - Q 2) := by
          calc y 2 - Q 2 = (y - Q) 2 := rfl
            _ = β₁ * (u₁ 2 - Q 2) + β₂ * (u₂ 2 - Q 2) := by
                  rw [hy_sub_u]
                  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        rw [h2]; ring
      nlinarith
    · 
      exact hOppClear u₁ u₂ rfl hsu₁_neg hsu₂_pos
    · 
      exact hOppClear u₂ u₁ (by rw [Set.pair_comm u₁ u₂]) hsu₂_neg hsu₁_pos
    · 
      let h_min : ℝ := min (σ * (u₁ 2 - Q 2)) (σ * (u₂ 2 - Q 2))
      have hh_min_pos : 0 < h_min := lt_min hsu₁_pos hsu₂_pos
      let R_max : ℝ := max ‖projXY (u₁ - Q)‖ ‖projXY (u₂ - Q)‖ + 1
      have hR_max_pos : 0 < R_max := by
        dsimp only [R_max]
        linarith [norm_nonneg (projXY (u₁ - Q)), le_max_left ‖projXY (u₁ - Q)‖ ‖projXY (u₂ - Q)‖]
      have hDen1_pos : 0 < 2 * (S_bc + 1) := by linarith
      have hDen2_pos : 0 < 4 * R_max := by linarith
      let δ_σ : ℝ := min (r₀ / (2 * (S_bc + 1))) ((r₀ * h_min) / (4 * R_max))
      have hδ_σ_pos : 0 < δ_σ :=
        lt_min (div_pos hr₀_pos hDen1_pos) (div_pos (mul_pos hr₀_pos hh_min_pos) hDen2_pos)
      refine ⟨δ_σ, hδ_σ_pos, ?_⟩
      rintro δ ⟨hδ_pos, hδ_lt⟩ z_b z_c hzb_pos hzb_lt hzc_pos hzc_lt y ⟨hy_ear, hy_surf⟩
      rw [Set.mem_singleton_iff]
      by_contra hy_ne
      obtain ⟨Λ, q_θ, err, hΛ_pos, _, hy_z_lt, hq_θ_mem, hProjEq, herr_le⟩ :=
        hEarConeDecomp hδ_pos hzb_pos hzb_lt hzc_pos hzc_lt hy_ear hy_ne
      have hδ_lt1 : δ < r₀ / (2 * (S_bc + 1)) := lt_of_lt_of_le hδ_lt (min_le_left _ _)
      have hδ_lt2 : δ < (r₀ * h_min) / (4 * R_max) := lt_of_lt_of_le hδ_lt (min_le_right _ _)
      have hS_lt_r₀ : δ * (2 * (S_bc + 1)) < r₀ := (lt_div_iff₀ hDen1_pos).mp hδ_lt1
      have hR_lt_rh : δ * (4 * R_max) < r₀ * h_min := (lt_div_iff₀ hDen2_pos).mp hδ_lt2
      have hq_norm_ge : r₀ ≤ ‖q_θ‖ := hq_min_le q_θ hq_θ_mem
      have hq_tri_ineq : ‖q_θ‖ ≤ Λ⁻¹ * ‖projXY (y - Q)‖ + ‖err‖ := by
        have hq_sub : q_θ = Λ⁻¹ • projXY (y - Q) - err := by
          ext
          · have h1 := congrArg Prod.fst hProjEq
            simp only [Prod.fst_add, Prod.fst_sub] at h1 ⊢; linarith
          · have h2 := congrArg Prod.snd hProjEq
            simp only [Prod.snd_add, Prod.snd_sub] at h2 ⊢; linarith
        calc ‖q_θ‖ = ‖Λ⁻¹ • projXY (y - Q) - err‖ := by rw [hq_sub]
          _ ≤ ‖Λ⁻¹ • projXY (y - Q)‖ + ‖err‖ := norm_sub_le _ _
          _ = Λ⁻¹ * ‖projXY (y - Q)‖ + ‖err‖ := by
                rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hΛ_pos))]
      have hInv_gt : r₀ / 2 < Λ⁻¹ * ‖projXY (y - Q)‖ := by linarith
      have hHoriz_gt : Λ * (r₀ / 2) < ‖projXY (y - Q)‖ := by
        have hmul := mul_lt_mul_of_pos_left hInv_gt hΛ_pos
        rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hΛ_pos), one_mul] at hmul
      obtain ⟨β₀, β₁, β₂, _, hβ₁, hβ₂, hβ_sum, hy_u⟩ := hTriBary3 Q u₁ u₂ y hy_surf
      have hy_sub_u : y - Q = β₁ • (u₁ - Q) + β₂ • (u₂ - Q) := by
        rw [hy_u, hBarySub hβ_sum]
      have hu₁_le_R : ‖projXY (u₁ - Q)‖ ≤ R_max := by
        dsimp only [R_max]; linarith [le_max_left ‖projXY (u₁ - Q)‖ ‖projXY (u₂ - Q)‖]
      have hu₂_le_R : ‖projXY (u₂ - Q)‖ ≤ R_max := by
        dsimp only [R_max]; linarith [le_max_right ‖projXY (u₁ - Q)‖ ‖projXY (u₂ - Q)‖]
      have hHoriz_le : ‖projXY (y - Q)‖ ≤ (β₁ + β₂) * R_max := by
        have hpeq : projXY (y - Q) = β₁ • projXY (u₁ - Q) + β₂ • projXY (u₂ - Q) := by
          rw [hy_sub_u, hProjAdd, hProjSmul, hProjSmul]
        rw [hpeq]
        calc ‖β₁ • projXY (u₁ - Q) + β₂ • projXY (u₂ - Q)‖
            ≤ ‖β₁ • projXY (u₁ - Q)‖ + ‖β₂ • projXY (u₂ - Q)‖ := norm_add_le _ _
          _ = β₁ * ‖projXY (u₁ - Q)‖ + β₂ * ‖projXY (u₂ - Q)‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg hβ₁, Real.norm_of_nonneg hβ₂]
          _ ≤ β₁ * R_max + β₂ * R_max :=
                add_le_add (mul_le_mul_of_nonneg_left hu₁_le_R hβ₁)
                  (mul_le_mul_of_nonneg_left hu₂_le_R hβ₂)
          _ = (β₁ + β₂) * R_max := by ring
      have hVert_ge : (β₁ + β₂) * h_min ≤ σ * (y 2 - Q 2) := by
        have h2 : y 2 - Q 2 = β₁ * (u₁ 2 - Q 2) + β₂ * (u₂ 2 - Q 2) := by
          calc y 2 - Q 2 = (y - Q) 2 := rfl
            _ = β₁ * (u₁ 2 - Q 2) + β₂ * (u₂ 2 - Q 2) := by
                  rw [hy_sub_u]
                  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        have heq : σ * (y 2 - Q 2) = β₁ * (σ * (u₁ 2 - Q 2)) + β₂ * (σ * (u₂ 2 - Q 2)) := by
          rw [h2]; ring
        have hm1 : h_min ≤ σ * (u₁ 2 - Q 2) := min_le_left _ _
        have hm2 : h_min ≤ σ * (u₂ 2 - Q 2) := min_le_right _ _
        rw [heq]
        calc (β₁ + β₂) * h_min = β₁ * h_min + β₂ * h_min := by ring
          _ ≤ β₁ * (σ * (u₁ 2 - Q 2)) + β₂ * (σ * (u₂ 2 - Q 2)) :=
                add_le_add (mul_le_mul_of_nonneg_left hm1 hβ₁)
                  (mul_le_mul_of_nonneg_left hm2 hβ₂)
      have hSlope : h_min * ‖projXY (y - Q)‖ ≤ R_max * (σ * (y 2 - Q 2)) := by
        calc h_min * ‖projXY (y - Q)‖
            ≤ h_min * ((β₁ + β₂) * R_max) := mul_le_mul_of_nonneg_left hHoriz_le (le_of_lt hh_min_pos)
          _ = R_max * ((β₁ + β₂) * h_min) := by ring
          _ ≤ R_max * (σ * (y 2 - Q 2)) := mul_le_mul_of_nonneg_left hVert_ge (le_of_lt hR_max_pos)
      have hUpper1 : R_max * (σ * (y 2 - Q 2)) < R_max * (Λ * δ) :=
        mul_lt_mul_of_pos_left hy_z_lt hR_max_pos
      have hUpper2 : 4 * (R_max * (Λ * δ)) < Λ * (r₀ * h_min) := by
        calc 4 * (R_max * (Λ * δ))
            = Λ * (δ * (4 * R_max)) := by ring
          _ < Λ * (r₀ * h_min) := mul_lt_mul_of_pos_left hR_lt_rh hΛ_pos
      have hUpper3 : Λ * (r₀ * h_min) < 2 * (h_min * ‖projXY (y - Q)‖) := by
        calc Λ * (r₀ * h_min)
            = 2 * h_min * (Λ * (r₀ / 2)) := by ring
          _ < 2 * h_min * ‖projXY (y - Q)‖ :=
                mul_lt_mul_of_pos_left hHoriz_gt (by positivity)
          _ = 2 * (h_min * ‖projXY (y - Q)‖) := by ring
      have hPosProd : 0 < h_min * ‖projXY (y - Q)‖ :=
        mul_pos hh_min_pos (lt_trans (by positivity) hHoriz_gt)
      linarith

  
  obtain ⟨δ_pos, hδ_pos_gt, hClr_pos⟩ := hSignedClearance 1 (Or.inl rfl)
  obtain ⟨δ_neg, hδ_neg_gt, hClr_neg⟩ := hSignedClearance (-1) (Or.inr rfl)
  refine ⟨min δ_pos δ_neg, lt_min hδ_pos_gt hδ_neg_gt, ?_⟩
  rintro δ ⟨hδ_pos, hδ_lt⟩ z_b z_c (⟨hzb_lo, hzc_lo⟩ | ⟨hzb_hi, hzc_hi⟩)
  · exact hClr_neg δ ⟨hδ_pos, lt_of_lt_of_le hδ_lt (min_le_right _ _)⟩ z_b z_c
      (by linarith [hzb_lo.2]) (by linarith [hzb_lo.1])
      (by linarith [hzc_lo.2]) (by linarith [hzc_lo.1])
  · exact hClr_pos δ ⟨hδ_pos, lt_of_lt_of_le hδ_lt (min_le_left _ _)⟩ z_b z_c
      (by linarith [hzb_hi.1]) (by linarith [hzb_hi.2])
      (by linarith [hzc_hi.1]) (by linarith [hzc_hi.2])


theorem straddling_slice_tri_linear_homogeneity_clearance : (∀ (Q : R3) (τ : R3 × R3 × R3)
       (w_a lo_a hi_a w_b lo_b hi_b w_c lo_c hi_c : R3),
      ¬ Collinear ℝ (surfTriVerts τ) →
      (∃ u ∈ surfTriVerts τ, u 2 < Q 2) →
      (∃ u ∈ surfTriVerts τ, Q 2 < u 2) →
      w_a 2 = Q 2 →
      w_b 2 = Q 2 →
      w_c 2 = Q 2 →
      surfTriHull τ ∩ {y : R3 | y 2 = Q 2} = segment ℝ w_a w_b →
      (w_a = Q → Q ∈ surfTriVerts τ) →
      (w_a ≠ Q → lo_a 2 < Q 2 ∧ Q 2 < hi_a 2 ∧ w_a ∈ openSegment ℝ lo_a hi_a ∧
        lo_a ∈ surfTriVerts τ ∧ hi_a ∈ surfTriVerts τ) →
      (w_b = Q → Q ∈ surfTriVerts τ) →
      (w_b ≠ Q → lo_b 2 < Q 2 ∧ Q 2 < hi_b 2 ∧ w_b ∈ openSegment ℝ lo_b hi_b ∧
        lo_b ∈ surfTriVerts τ ∧ hi_b ∈ surfTriVerts τ) →
      (w_c ≠ Q → lo_c 2 < Q 2 ∧ Q 2 < hi_c 2 ∧ w_c ∈ openSegment ℝ lo_c hi_c) →
      det2D (projXY w_b - projXY w_a) (projXY w_c - projXY w_a) ≠ 0 →
      ∃ δ_e : ℝ, 0 < δ_e ∧ ∀ z_a z_b z_c : ℝ,
        (w_a = Q → z_a = Q 2) →
        (w_b = Q → z_b = Q 2) →
        (w_c = Q → z_c = Q 2) →
        |z_a - Q 2| < δ_e →
        |z_b - Q 2| < δ_e →
        |z_c - Q 2| < δ_e →
        convexHull ℝ ({linePtZ Q w_a lo_a hi_a z_a,
            linePtZ Q w_b lo_b hi_b z_b,
            linePtZ Q w_c lo_c hi_c z_c} : Set R3) ∩
          surfTriHull τ ⊆
          segment ℝ (linePtZ Q w_a lo_a hi_a z_a) (linePtZ Q w_b lo_b hi_b z_b)) ∧
    (∀ (Q : R3) (τ : R3 × R3 × R3)
       (w_a lo_a hi_a w_o w_b lo_b hi_b w_c lo_c hi_c : R3),
      ¬ Collinear ℝ (surfTriVerts τ) →
      w_a ≠ Q →
      w_o ≠ w_a →
      w_a 2 = Q 2 →
      w_o 2 = Q 2 →
      w_b 2 = Q 2 →
      w_c 2 = Q 2 →
      lo_a 2 < Q 2 →
      Q 2 < hi_a 2 →
      w_a ∈ openSegment ℝ lo_a hi_a →
      lo_a ∈ surfTriVerts τ →
      hi_a ∈ surfTriVerts τ →
      w_o ∈ surfTriHull τ →
      (w_b ≠ Q → lo_b 2 < Q 2 ∧ Q 2 < hi_b 2 ∧ w_b ∈ openSegment ℝ lo_b hi_b) →
      (w_c ≠ Q → lo_c 2 < Q 2 ∧ Q 2 < hi_c 2 ∧ w_c ∈ openSegment ℝ lo_c hi_c) →
      det2D (projXY w_b - projXY w_a) (projXY w_c - projXY w_a) ≠ 0 →
      triHull2D (projXY w_a, projXY w_b, projXY w_c) ∩
          segment ℝ (projXY w_a) (projXY w_o) ⊆ {projXY w_a} →
      ∃ δ_v : ℝ, 0 < δ_v ∧ ∀ z_a z_b z_c : ℝ,
        (w_b = Q → z_b = Q 2) →
        (w_c = Q → z_c = Q 2) →
        |z_a - Q 2| < δ_v →
        |z_b - Q 2| < δ_v →
        |z_c - Q 2| < δ_v →
        convexHull ℝ ({linePtZ Q w_a lo_a hi_a z_a,
            linePtZ Q w_b lo_b hi_b z_b,
            linePtZ Q w_c lo_c hi_c z_c} : Set R3) ∩
          surfTriHull τ ⊆
          {linePtZ Q w_a lo_a hi_a z_a}) :=
by
  
  have hNormSq : ∀ u : R3, ‖u‖ ^ 2 = u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 + u.ofLp 2 ^ 2 := by
    intro u
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  have hCrossOrthL : ∀ u v : R3, inner ℝ (crossR3 u v) u = 0 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [crossR3, BraidClosure.mkR3]
    ring
  have hCrossOrthR : ∀ u v : R3, inner ℝ (crossR3 u v) v = 0 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [crossR3, BraidClosure.mkR3]
    ring
  have hCrossBAC : ∀ a b : R3,
      crossR3 (crossR3 a b) a = (‖a‖ ^ 2) • b - (inner ℝ a b) • a := by
    intro a b
    ext i
    fin_cases i <;>
      (simp [crossR3, BraidClosure.mkR3, PiLp.inner_apply, Fin.sum_univ_three, smul_eq_mul];
       rw [hNormSq a]; ring)
  have hCrossCAB : ∀ a b : R3,
      crossR3 a (crossR3 b a) = (‖a‖ ^ 2) • b - (inner ℝ a b) • a := by
    intro a b
    ext i
    fin_cases i <;>
      (simp [crossR3, BraidClosure.mkR3, PiLp.inner_apply, Fin.sum_univ_three, smul_eq_mul];
       rw [hNormSq a]; ring)
  have hScalarTriple : ∀ a b c : R3,
      inner ℝ (crossR3 a b) c = inner ℝ a (crossR3 b c) := by
    intro a b c
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    simp [crossR3, BraidClosure.mkR3]
    ring
  have hCramer3D : ∀ a b c v : R3,
      (inner ℝ (crossR3 a b) c) • v =
        (inner ℝ (crossR3 v b) c) • a +
        (inner ℝ (crossR3 a v) c) • b +
        (inner ℝ (crossR3 a b) v) • c := by
    intro a b c v
    ext i
    fin_cases i <;>
      simp [crossR3, BraidClosure.mkR3, PiLp.inner_apply, Fin.sum_univ_three, smul_eq_mul] <;>
      ring
  have hNonColCross : ∀ p₀ p₁ p₂ : R3,
      ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) →
      0 < ‖p₁ - p₀‖ ∧ 0 < ‖crossR3 (p₁ - p₀) (p₂ - p₀)‖ := by
    intro p₀ p₁ p₂ hNC
    have hd1_ne : p₁ - p₀ ≠ 0 := by
      intro h0
      have hp1 : p₁ = p₀ := sub_eq_zero.mp h0
      apply hNC
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨p₀, p₂ - p₀, ?_⟩
      rintro p (rfl | rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp [hp1]⟩
      · exact ⟨1, by simp⟩
    have hd1_pos : 0 < ‖p₁ - p₀‖ := norm_pos_iff.mpr hd1_ne
    have hd1_sq_ne : ‖p₁ - p₀‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hd1_pos)
    have hn_ne : crossR3 (p₁ - p₀) (p₂ - p₀) ≠ 0 := by
      intro hn0
      have h0 : crossR3 (crossR3 (p₁ - p₀) (p₂ - p₀)) (p₁ - p₀) = 0 := by
        rw [hn0]
        ext i; fin_cases i <;> simp [crossR3, BraidClosure.mkR3]
      rw [hCrossBAC] at h0
      have hsub := sub_eq_zero.mp h0
      let r₂ : ℝ := inner ℝ (p₁ - p₀) (p₂ - p₀) / (‖p₁ - p₀‖ ^ 2)
      have hp2 : p₂ = r₂ • (p₁ - p₀) + p₀ := by
        ext i
        have hi := congrArg (fun x : R3 => x i) hsub
        simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul] at hi ⊢
        dsimp only [r₂]
        field_simp [hd1_sq_ne]
        linarith
      apply hNC
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨p₀, p₁ - p₀, ?_⟩
      rintro p (rfl | rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨r₂, hp2⟩
    exact ⟨hd1_pos, norm_pos_iff.mpr hn_ne⟩

  
  let affFn : R3 → R3 → R3 → ℝ := fun u x₀ x => inner ℝ u (x - x₀)
  have hAffBase : ∀ u x₀ : R3, affFn u x₀ x₀ = 0 := by
    intro u x₀
    dsimp only [affFn]
    rw [sub_self, inner_zero_right]
  have hAffDiff : ∀ u x₀ x y : R3, affFn u x₀ x - affFn u x₀ y = inner ℝ u (x - y) := by
    intro u x₀ x y
    dsimp only [affFn]
    rw [← inner_sub_right, sub_sub_sub_cancel_right]
  have hAffComb2 : ∀ (u x₀ x y : R3) {α β : ℝ},
      α + β = 1 → affFn u x₀ (α • x + β • y) = α * affFn u x₀ x + β * affFn u x₀ y := by
    intro u x₀ x y α β hαβ
    have hVec : (α • x + β • y) - x₀ = α • (x - x₀) + β • (y - x₀) := by
      calc (α • x + β • y) - x₀
          = (α • x + β • y) - (α + β) • x₀ := by rw [hαβ, one_smul]
        _ = α • (x - x₀) + β • (y - x₀) := by
            rw [add_smul, smul_sub, smul_sub]
            abel
    dsimp only [affFn]
    rw [hVec, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hAffComb3 : ∀ (u x₀ x₁ x₂ x₃ : R3) {c₁ c₂ c₃ : ℝ},
      c₁ + c₂ + c₃ = 1 →
      affFn u x₀ (c₁ • x₁ + c₂ • x₂ + c₃ • x₃) =
        c₁ * affFn u x₀ x₁ + c₂ * affFn u x₀ x₂ + c₃ * affFn u x₀ x₃ := by
    intro u x₀ x₁ x₂ x₃ c₁ c₂ c₃ hcs
    have hVec : (c₁ • x₁ + c₂ • x₂ + c₃ • x₃) - x₀ =
        c₁ • (x₁ - x₀) + c₂ • (x₂ - x₀) + c₃ • (x₃ - x₀) := by
      calc (c₁ • x₁ + c₂ • x₂ + c₃ • x₃) - x₀
          = (c₁ • x₁ + c₂ • x₂ + c₃ • x₃) - (c₁ + c₂ + c₃) • x₀ := by rw [hcs, one_smul]
        _ = c₁ • (x₁ - x₀) + c₂ • (x₂ - x₀) + c₃ • (x₃ - x₀) := by
            rw [add_smul, add_smul, smul_sub, smul_sub, smul_sub]
            abel
    dsimp only [affFn]
    rw [hVec, inner_add_right, inner_add_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]

  have hTriBary3 : ∀ (v₁ v₂ v₃ : R3), ∀ y ∈ convexHull ℝ ({v₁, v₂, v₃} : Set R3),
      ∃ a₁ a₂ a₃ : ℝ, 0 ≤ a₁ ∧ 0 ≤ a₂ ∧ 0 ≤ a₃ ∧ a₁ + a₂ + a₃ = 1 ∧
        y = a₁ • v₁ + a₂ • v₂ + a₃ • v₃ := by
    intro v₁ v₂ v₃ y hy
    let B : Set R3 := {z : R3 | ∃ a₁ a₂ a₃ : ℝ,
      0 ≤ a₁ ∧ 0 ≤ a₂ ∧ 0 ≤ a₃ ∧ a₁ + a₂ + a₃ = 1 ∧ z = a₁ • v₁ + a₂ • v₂ + a₃ • v₃}
    have hSub : ({v₁, v₂, v₃} : Set R3) ⊆ B := by
      rintro v (rfl | rfl | rfl)
      · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    have hConv : Convex ℝ B := by
      rintro x₁ ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, has, rfl⟩
             x₂ ⟨b₁, b₂, b₃, hb₁, hb₂, hb₃, hbs, rfl⟩ α β hα hβ hαβ
      refine ⟨α * a₁ + β * b₁, α * a₂ + β * b₂, α * a₃ + β * b₃,
        by positivity, by positivity, by positivity, by nlinarith, ?_⟩
      ext j; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    exact convexHull_min hSub hConv hy

  have hCombMemHull2D : ∀ (q₁ q₂ q₃ : ℝ × ℝ) {a₁ a₂ a₃ : ℝ},
      0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ a₃ → a₁ + a₂ + a₃ = 1 →
      a₁ • q₁ + a₂ • q₂ + a₃ • q₃ ∈ convexHull ℝ ({q₁, q₂, q₃} : Set (ℝ × ℝ)) := by
    intro q₁ q₂ q₃ a₁ a₂ a₃ ha₁ ha₂ ha₃ has
    have h1 : q₁ ∈ convexHull ℝ ({q₁, q₂, q₃} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
    have h2 : q₂ ∈ convexHull ℝ ({q₁, q₂, q₃} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
    have h3 : q₃ ∈ convexHull ℝ ({q₁, q₂, q₃} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
    by_cases h12 : a₁ + a₂ = 0
    · have ha1_0 : a₁ = 0 := by linarith
      have ha2_0 : a₂ = 0 := by linarith
      have ha3_1 : a₃ = 1 := by linarith
      simpa [ha1_0, ha2_0, ha3_1] using h3
    · have h12_pos : 0 < a₁ + a₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
      have h12_ne : a₁ + a₂ ≠ 0 := ne_of_gt h12_pos
      let u₁₂ : ℝ × ℝ := (a₁ / (a₁ + a₂)) • q₁ + (a₂ / (a₁ + a₂)) • q₂
      have hu₁₂ : u₁₂ ∈ convexHull ℝ ({q₁, q₂, q₃} : Set (ℝ × ℝ)) :=
        (convex_convexHull ℝ _) h1 h2 (div_nonneg ha₁ (le_of_lt h12_pos))
          (div_nonneg ha₂ (le_of_lt h12_pos)) (by field_simp [h12_ne])
      have hEq : (a₁ + a₂) • u₁₂ + a₃ • q₃ = a₁ • q₁ + a₂ • q₂ + a₃ • q₃ := by
        dsimp only [u₁₂]
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12_ne, mul_div_cancel₀ _ h12_ne]
      rw [← hEq]
      exact (convex_convexHull ℝ _) hu₁₂ h3 (le_of_lt h12_pos) ha₃ has

  have hDecTrue : ∀ {P_prop : Prop} (dP : Decidable P_prop), P_prop → @decide P_prop dP = true := by
    intro P_prop dP h
    cases dP with
    | isTrue _ => rfl
    | isFalse hn => exact absurd h hn
  have hDecFalse : ∀ {P_prop : Prop} (dP : Decidable P_prop), ¬ P_prop → @decide P_prop dP = false := by
    intro P_prop dP hn
    cases dP with
    | isTrue h => exact absurd h hn
    | isFalse _ => rfl

  let slopePt : R3 → R3 → R3 → R3 → ℝ := fun Q w₀ lo hi =>
    if @decide (w₀ = Q) (Classical.propDecidable _) then 0
    else ‖hi - lo‖ / (hi 2 - lo 2)
  have hSlopeNn : ∀ (Q w₀ lo hi : R3),
      (w₀ ≠ Q → lo 2 < Q 2 ∧ Q 2 < hi 2 ∧ w₀ ∈ openSegment ℝ lo hi) →
      0 ≤ slopePt Q w₀ lo hi := by
    intro Q w₀ lo hi hStrad
    dsimp only [slopePt]
    by_cases hwQ : w₀ = Q
    · simp [hDecTrue _ hwQ]
    · simp only [hDecFalse _ hwQ, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hlo, hhi, _⟩ := hStrad hwQ
      exact div_nonneg (norm_nonneg _) (by linarith)
  have hLineShift : ∀ (Q w₀ lo hi : R3) (z : ℝ),
      w₀ 2 = Q 2 →
      (w₀ ≠ Q → lo 2 < Q 2 ∧ Q 2 < hi 2 ∧ w₀ ∈ openSegment ℝ lo hi) →
      ‖linePtZ Q w₀ lo hi z - w₀‖ ≤ slopePt Q w₀ lo hi * |z - Q 2| := by
    intro Q w₀ lo hi z hw_z hStrad
    by_cases hwQ : w₀ = Q
    · have hpQ : linePtZ Q w₀ lo hi z = Q := by
        dsimp only [linePtZ]
        simp [hDecTrue _ hwQ]
      have hs0 : slopePt Q w₀ lo hi = 0 := by
        dsimp only [slopePt]
        simp [hDecTrue _ hwQ]
      rw [hpQ, hs0, hwQ, sub_self, norm_zero, zero_mul]
    · obtain ⟨hlo, hhi, hopen⟩ := hStrad hwQ
      have hd_pos : 0 < hi 2 - lo 2 := by linarith
      have hd_ne : hi 2 - lo 2 ≠ 0 := ne_of_gt hd_pos
      rw [openSegment_eq_image₂] at hopen
      rcases hopen with ⟨⟨α, β⟩, ⟨_, _, hαβ⟩, hw_comb⟩
      dsimp only at hαβ hw_comb
      have hw_z_comb : α * lo 2 + β * hi 2 = Q 2 := by
        calc α * lo 2 + β * hi 2
            = (α • lo + β • hi) 2 := rfl
          _ = w₀ 2 := by rw [hw_comb]
          _ = Q 2 := hw_z
      have hα_eq : α = (hi 2 - Q 2) / (hi 2 - lo 2) := by
        rw [eq_div_iff hd_ne]
        linear_combination (hi 2) * hαβ - hw_z_comb
      have hβ_eq : β = (Q 2 - lo 2) / (hi 2 - lo 2) := by
        rw [eq_div_iff hd_ne]
        linear_combination hw_z_comb - (lo 2) * hαβ
      have hp_val : linePtZ Q w₀ lo hi z =
          ((hi 2 - z) / (hi 2 - lo 2)) • lo + ((z - lo 2) / (hi 2 - lo 2)) • hi := by
        dsimp only [linePtZ]
        simp [hDecFalse _ hwQ]
      have hDiff : linePtZ Q w₀ lo hi z - w₀ =
          ((z - Q 2) / (hi 2 - lo 2)) • (hi - lo) := by
        rw [hp_val, ← hw_comb, hα_eq, hβ_eq]
        ext j
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hd_ne]
        ring
      have hs_val : slopePt Q w₀ lo hi = ‖hi - lo‖ / (hi 2 - lo 2) := by
        dsimp only [slopePt]
        simp [hDecFalse _ hwQ]
      rw [hDiff, hs_val, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hd_pos]
      exact le_of_eq (by ring)

  have hAffLineNe : ∀ (u x₀ Q w₀ lo hi : R3) (z : ℝ),
      w₀ ≠ Q → lo 2 < hi 2 →
      affFn u x₀ lo = 0 → affFn u x₀ hi = 0 →
      affFn u x₀ (linePtZ Q w₀ lo hi z) = 0 := by
    intro u x₀ Q w₀ lo hi z hw_ne hlt h0_lo h0_hi
    have hd_ne : hi 2 - lo 2 ≠ 0 := by linarith
    have hp_val : linePtZ Q w₀ lo hi z =
        ((hi 2 - z) / (hi 2 - lo 2)) • lo + ((z - lo 2) / (hi 2 - lo 2)) • hi := by
      dsimp only [linePtZ]
      simp [hDecFalse _ hw_ne]
    have hsum : (hi 2 - z) / (hi 2 - lo 2) + (z - lo 2) / (hi 2 - lo 2) = 1 := by
      field_simp [hd_ne]
      ring
    rw [hp_val, hAffComb2 u x₀ lo hi hsum, h0_lo, h0_hi]
    ring

  constructor
  
  
  
  · intro Q τ w_a lo_a hi_a w_b lo_b hi_b w_c lo_c hi_c
      hNonCol hLo hHi hwa_z hwb_z hwc_z hSlice
      ha_Q ha_ne hb_Q hb_ne hc_ne hdet
    let p₀ : R3 := τ.1
    let p₁ : R3 := τ.2.1
    let p₂ : R3 := τ.2.2
    let n_τ : R3 := crossR3 (p₁ - p₀) (p₂ - p₀)
    let L_τ : R3 → ℝ := affFn n_τ p₀
    have hn_pos : 0 < ‖n_τ‖ := (hNonColCross p₀ p₁ p₂ hNonCol).2
    have hn_ne : n_τ ≠ 0 := norm_pos_iff.mp hn_pos
    have hn_norm_ne : ‖n_τ‖ ≠ 0 := ne_of_gt hn_pos

    have hL_hull : ∀ x ∈ surfTriHull τ, L_τ x = 0 := by
      have hSub : surfTriVerts τ ⊆ {x : R3 | L_τ x = 0} := by
        rintro x (rfl | rfl | rfl)
        · exact hAffBase n_τ p₀
        · exact hCrossOrthL (p₁ - p₀) (p₂ - p₀)
        · exact hCrossOrthR (p₁ - p₀) (p₂ - p₀)
      have hConv : Convex ℝ {x : R3 | L_τ x = 0} := by
        intro x hx y hy α β _ _ hαβ
        change affFn n_τ p₀ (α • x + β • y) = 0
        have hx' : affFn n_τ p₀ x = 0 := hx
        have hy' : affFn n_τ p₀ y = 0 := hy
        rw [hAffComb2 n_τ p₀ x y hαβ, hx', hy']
        ring
      exact convexHull_min hSub hConv

    have hL_vert : ∀ v ∈ surfTriVerts τ, L_τ v = 0 :=
      fun v hv => hL_hull v (subset_convexHull ℝ _ hv)

    have hwa_hull : w_a ∈ surfTriHull τ := by
      have hmem : w_a ∈ segment ℝ w_a w_b := left_mem_segment ℝ w_a w_b
      rw [← hSlice] at hmem
      exact hmem.1
    have hwb_hull : w_b ∈ surfTriHull τ := by
      have hmem : w_b ∈ segment ℝ w_a w_b := right_mem_segment ℝ w_a w_b
      rw [← hSlice] at hmem
      exact hmem.1
    have hL_wa : L_τ w_a = 0 := hL_hull w_a hwa_hull
    have hL_wb : L_τ w_b = 0 := hL_hull w_b hwb_hull

    have hL_pa : ∀ z_a : ℝ, L_τ (linePtZ Q w_a lo_a hi_a z_a) = 0 := by
      intro z_a
      by_cases hEq : w_a = Q
      · have hp : linePtZ Q w_a lo_a hi_a z_a = Q := by
          dsimp only [linePtZ]; simp [hDecTrue _ hEq]
        rw [hp]
        exact hL_vert Q (ha_Q hEq)
      · obtain ⟨h1, h2, _, hv_lo, hv_hi⟩ := ha_ne hEq
        exact hAffLineNe n_τ p₀ Q w_a lo_a hi_a z_a hEq (lt_trans h1 h2)
          (hL_vert lo_a hv_lo) (hL_vert hi_a hv_hi)

    have hL_pb : ∀ z_b : ℝ, L_τ (linePtZ Q w_b lo_b hi_b z_b) = 0 := by
      intro z_b
      by_cases hEq : w_b = Q
      · have hp : linePtZ Q w_b lo_b hi_b z_b = Q := by
          dsimp only [linePtZ]; simp [hDecTrue _ hEq]
        rw [hp]
        exact hL_vert Q (hb_Q hEq)
      · obtain ⟨h1, h2, _, hv_lo, hv_hi⟩ := hb_ne hEq
        exact hAffLineNe n_τ p₀ Q w_b lo_b hi_b z_b hEq (lt_trans h1 h2)
          (hL_vert lo_b hv_lo) (hL_vert hi_b hv_hi)

    have hL_wc_ne : L_τ w_c ≠ 0 := by
      intro h0
      have heb_in : inner ℝ n_τ (w_b - w_a) = 0 := by
        rw [← hAffDiff n_τ p₀ w_b w_a]
        change L_τ w_b - L_τ w_a = 0
        rw [hL_wb, hL_wa, sub_self]
      have hec_in : inner ℝ n_τ (w_c - w_a) = 0 := by
        rw [← hAffDiff n_τ p₀ w_c w_a]
        change L_τ w_c - L_τ w_a = 0
        rw [h0, hL_wa, sub_self]
      have hwb_z_sub : w_b.ofLp 2 - w_a.ofLp 2 = 0 := by
        rw [hwb_z, hwa_z, sub_self]
      have hwc_z_sub : w_c.ofLp 2 - w_a.ofLp 2 = 0 := by
        rw [hwc_z, hwa_z, sub_self]
      rw [PiLp.inner_apply, Fin.sum_univ_three] at heb_in hec_in
      simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial] at heb_in hec_in
      have heb2 : (w_b.ofLp 0 - w_a.ofLp 0) * n_τ.ofLp 0 +
          (w_b.ofLp 1 - w_a.ofLp 1) * n_τ.ofLp 1 = 0 := by
        linear_combination heb_in - n_τ.ofLp 2 * hwb_z_sub
      have hec2 : (w_c.ofLp 0 - w_a.ofLp 0) * n_τ.ofLp 0 +
          (w_c.ofLp 1 - w_a.ofLp 1) * n_τ.ofLp 1 = 0 := by
        linear_combination hec_in - n_τ.ofLp 2 * hwc_z_sub
      let D : ℝ := det2D (projXY w_b - projXY w_a) (projXY w_c - projXY w_a)
      have hD_val : D = (w_b.ofLp 0 - w_a.ofLp 0) * (w_c.ofLp 1 - w_a.ofLp 1) -
          (w_b.ofLp 1 - w_a.ofLp 1) * (w_c.ofLp 0 - w_a.ofLp 0) := rfl
      have hD_ne : D ≠ 0 := hdet
      have hn0_mul : D * n_τ.ofLp 0 = 0 := by
        rw [hD_val]
        linear_combination (w_c.ofLp 1 - w_a.ofLp 1) * heb2 - (w_b.ofLp 1 - w_a.ofLp 1) * hec2
      have hn1_mul : D * n_τ.ofLp 1 = 0 := by
        rw [hD_val]
        linear_combination -(w_c.ofLp 0 - w_a.ofLp 0) * heb2 + (w_b.ofLp 0 - w_a.ofLp 0) * hec2
      have hn0 : n_τ.ofLp 0 = 0 := (mul_eq_zero.mp hn0_mul).resolve_left hD_ne
      have hn1 : n_τ.ofLp 1 = 0 := (mul_eq_zero.mp hn1_mul).resolve_left hD_ne
      rcases hLo with ⟨u_lo, hu_lo_v, hu_lo_z⟩
      rcases hHi with ⟨u_hi, hu_hi_v, hu_hi_z⟩
      have hu_in : inner ℝ n_τ (u_hi - u_lo) = 0 := by
        rw [← hAffDiff n_τ p₀ u_hi u_lo]
        change L_τ u_hi - L_τ u_lo = 0
        rw [hL_vert u_hi hu_hi_v, hL_vert u_lo hu_lo_v, sub_self]
      rw [PiLp.inner_apply, Fin.sum_univ_three] at hu_in
      simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial, hn0, hn1, mul_zero, zero_add] at hu_in
      have hz_diff_ne : u_hi.ofLp 2 - u_lo.ofLp 2 ≠ 0 := by
        linarith
      have hn2 : n_τ.ofLp 2 = 0 := (mul_eq_zero.mp hu_in).resolve_left hz_diff_ne
      apply hn_ne
      ext i
      fin_cases i
      · exact hn0
      · exact hn1
      · exact hn2

    have hAbs_wc_pos : 0 < |L_τ w_c| := abs_pos.mpr hL_wc_ne
    let S_c : ℝ := slopePt Q w_c lo_c hi_c
    have hSc_nn : 0 ≤ S_c := hSlopeNn Q w_c lo_c hi_c hc_ne
    have hDen_pos : 0 < 2 * ‖n_τ‖ * (S_c + 1) := by positivity
    let δ_e : ℝ := |L_τ w_c| / (2 * ‖n_τ‖ * (S_c + 1))
    refine ⟨δ_e, div_pos hAbs_wc_pos hDen_pos, ?_⟩
    intro z_a z_b z_c _ _ _ _ _ hzc
    let p_a : R3 := linePtZ Q w_a lo_a hi_a z_a
    let p_b : R3 := linePtZ Q w_b lo_b hi_b z_b
    let p_c : R3 := linePtZ Q w_c lo_c hi_c z_c
    have hShift_c : ‖p_c - w_c‖ < |L_τ w_c| / (2 * ‖n_τ‖) := by
      have h1 : ‖p_c - w_c‖ ≤ S_c * |z_c - Q 2| := hLineShift Q w_c lo_c hi_c z_c hwc_z hc_ne
      have h2 : S_c * |z_c - Q 2| ≤ S_c * δ_e :=
        mul_le_mul_of_nonneg_left (le_of_lt hzc) hSc_nn
      have hδ_pos : 0 < δ_e := div_pos hAbs_wc_pos hDen_pos
      have h3 : S_c * δ_e < (S_c + 1) * δ_e := by linarith
      have h4 : (S_c + 1) * δ_e = |L_τ w_c| / (2 * ‖n_τ‖) := by
        dsimp only [δ_e]
        have hSc1_ne : S_c + 1 ≠ 0 := by linarith
        field_simp [hn_norm_ne, hSc1_ne]
      linarith
    have hL_pc_ne : L_τ p_c ≠ 0 := by
      intro hpc0
      have hDiff_abs : |L_τ p_c - L_τ w_c| < |L_τ w_c| / 2 := by
        have hEq : L_τ p_c - L_τ w_c = inner ℝ n_τ (p_c - w_c) := hAffDiff n_τ p₀ p_c w_c
        rw [hEq]
        calc |inner ℝ n_τ (p_c - w_c)|
            ≤ ‖n_τ‖ * ‖p_c - w_c‖ := abs_real_inner_le_norm n_τ (p_c - w_c)
          _ < ‖n_τ‖ * (|L_τ w_c| / (2 * ‖n_τ‖)) := mul_lt_mul_of_pos_left hShift_c hn_pos
          _ = |L_τ w_c| / 2 := by field_simp [hn_norm_ne]
      rw [hpc0, zero_sub, abs_neg] at hDiff_abs
      linarith
    rintro p ⟨hp_cap, hp_τ⟩
    obtain ⟨c_a, c_b, c_c, hca, hcb, hcc, hcs, hp_eq⟩ := hTriBary3 p_a p_b p_c p hp_cap
    have hLp : L_τ p = 0 := hL_hull p hp_τ
    rw [hp_eq] at hLp
    change affFn n_τ p₀ (c_a • p_a + c_b • p_b + c_c • p_c) = 0 at hLp
    rw [hAffComb3 n_τ p₀ p_a p_b p_c hcs] at hLp
    change c_a * L_τ p_a + c_b * L_τ p_b + c_c * L_τ p_c = 0 at hLp
    rw [hL_pa z_a, hL_pb z_b] at hLp
    have hcc_mul : c_c * L_τ p_c = 0 := by linarith
    have hcc0 : c_c = 0 := (mul_eq_zero.mp hcc_mul).resolve_right hL_pc_ne
    rw [segment_eq_image₂]
    refine ⟨(c_a, c_b), ⟨hca, hcb, by linarith⟩, ?_⟩
    dsimp only
    rw [hp_eq, hcc0, zero_smul, add_zero]

  
  
  
  · intro Q τ w_a lo_a hi_a w_o w_b lo_b hi_b w_c lo_c hi_c
      hNonCol hwa_ne_Q hwo_ne_wa
      hwa_z hwo_z hwb_z hwc_z
      hloa_lt hhia_gt hwa_open hloa_vert hhia_vert hwo_hull
      hb_ne hc_ne hdet h2D_inter

    have hlo_ne_hi : lo_a ≠ hi_a := by
      intro hEq
      have hz : lo_a 2 = hi_a 2 := congrArg (fun x : R3 => x 2) hEq
      linarith

    obtain ⟨v₃, hVertsEq⟩ : ∃ v₃ : R3, surfTriVerts τ = {lo_a, hi_a, v₃} := by
      rcases hloa_vert with h1 | h2 | h3 <;> rcases hhia_vert with g1 | g2 | g3
      · exact absurd (h1.trans g1.symm) hlo_ne_hi
      · exact ⟨τ.2.2, by dsimp only [surfTriVerts]; rw [h1, g2]⟩
      · exact ⟨τ.2.1, by dsimp only [surfTriVerts]; rw [h1, g3, Set.pair_comm τ.2.1 τ.2.2]⟩
      · exact ⟨τ.2.2, by dsimp only [surfTriVerts]; rw [h2, g1, Set.insert_comm τ.1 τ.2.1]⟩
      · exact absurd (h2.trans g2.symm) hlo_ne_hi
      · exact ⟨τ.1, by dsimp only [surfTriVerts]; rw [h2, g3, Set.insert_comm τ.1 τ.2.1, Set.pair_comm τ.1 τ.2.2]⟩
      · exact ⟨τ.2.1, by dsimp only [surfTriVerts]; rw [h3, g1, Set.pair_comm τ.2.1 τ.2.2, Set.insert_comm τ.1 τ.2.2]⟩
      · exact ⟨τ.1, by dsimp only [surfTriVerts]; rw [h3, g2, Set.pair_comm τ.2.1 τ.2.2, Set.insert_comm τ.1 τ.2.2, Set.pair_comm τ.1 τ.2.1]⟩
      · exact absurd (h3.trans g3.symm) hlo_ne_hi

    have hNC3 : ¬ Collinear ℝ ({lo_a, hi_a, v₃} : Set R3) := hVertsEq ▸ hNonCol
    have hHullEq : surfTriHull τ = convexHull ℝ ({lo_a, hi_a, v₃} : Set R3) := by
      dsimp only [surfTriHull]; rw [hVertsEq]

    let d₁ : R3 := hi_a - lo_a
    let d₂ : R3 := v₃ - lo_a
    let n : R3 := crossR3 d₁ d₂
    let m_tilde : R3 := crossR3 n d₁
    obtain ⟨hd1_pos, hn_pos⟩ := hNonColCross lo_a hi_a v₃ hNC3
    have hd1_sq_pos : 0 < ‖d₁‖ ^ 2 := sq_pos_of_pos hd1_pos
    have hn_sq_pos : 0 < ‖n‖ ^ 2 := sq_pos_of_pos hn_pos
    have hd1_z_pos : 0 < d₁ 2 := by
      change 0 < hi_a 2 - lo_a 2
      linarith

    have hn_orth_d1 : inner ℝ n d₁ = 0 := hCrossOrthL d₁ d₂
    have hd1_orth_n : inner ℝ d₁ n = 0 := by rw [real_inner_comm, hn_orth_d1]
    have hCross_d1_m : crossR3 d₁ m_tilde = (‖d₁‖ ^ 2) • n := by
      dsimp only [m_tilde]
      rw [hCrossCAB d₁ n, hd1_orth_n, zero_smul, sub_zero]
    have hCross_m_n : crossR3 m_tilde n = (‖n‖ ^ 2) • d₁ := by
      dsimp only [m_tilde]
      rw [hCrossBAC n d₁, hn_orth_d1, zero_smul, sub_zero]

    let L₁ : R3 → ℝ := affFn n lo_a
    let L₂ : R3 → ℝ := affFn m_tilde lo_a

    have hL1_lo : L₁ lo_a = 0 := hAffBase n lo_a
    have hL1_hi : L₁ hi_a = 0 := hn_orth_d1
    have hL1_v3 : L₁ v₃ = 0 := hCrossOrthR d₁ d₂
    have hL2_lo : L₂ lo_a = 0 := hAffBase m_tilde lo_a
    have hL2_hi : L₂ hi_a = 0 := hCrossOrthR n d₁
    have hL2_v3 : L₂ v₃ = ‖n‖ ^ 2 := by
      change inner ℝ (crossR3 n d₁) d₂ = ‖n‖ ^ 2
      rw [hScalarTriple n d₁ d₂]
      exact real_inner_self_eq_norm_sq n

    have hHull_L12 : ∀ x ∈ surfTriHull τ, L₁ x = 0 ∧ 0 ≤ L₂ x := by
      rw [hHullEq]
      have hSub : ({lo_a, hi_a, v₃} : Set R3) ⊆ {x : R3 | L₁ x = 0 ∧ 0 ≤ L₂ x} := by
        rintro x (rfl | rfl | rfl)
        · exact ⟨hL1_lo, le_of_eq hL2_lo.symm⟩
        · exact ⟨hL1_hi, le_of_eq hL2_hi.symm⟩
        · exact ⟨hL1_v3, le_of_lt (hL2_v3.symm ▸ hn_sq_pos)⟩
      have hConv : Convex ℝ {x : R3 | L₁ x = 0 ∧ 0 ≤ L₂ x} := by
        rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ α β hα hβ hαβ
        refine ⟨?_, ?_⟩
        · change affFn n lo_a (α • x + β • y) = 0
          have hx1' : affFn n lo_a x = 0 := hx1
          have hy1' : affFn n lo_a y = 0 := hy1
          rw [hAffComb2 n lo_a x y hαβ, hx1', hy1']; ring
        · change 0 ≤ affFn m_tilde lo_a (α • x + β • y)
          have hx2' : 0 ≤ affFn m_tilde lo_a x := hx2
          have hy2' : 0 ≤ affFn m_tilde lo_a y := hy2
          rw [hAffComb2 m_tilde lo_a x y hαβ]
          positivity
      exact convexHull_min hSub hConv

    have hwa_L1 : L₁ w_a = 0 := by
      have hw_open := hwa_open
      rw [openSegment_eq_image₂] at hw_open
      rcases hw_open with ⟨⟨α, β⟩, ⟨_, _, hαβ⟩, hw_eq⟩
      dsimp only at hαβ hw_eq
      rw [← hw_eq]
      dsimp only [L₁] at hL1_lo hL1_hi ⊢
      rw [hAffComb2 n lo_a lo_a hi_a hαβ, hL1_lo, hL1_hi]; ring
    have hwa_L2 : L₂ w_a = 0 := by
      have hw_open := hwa_open
      rw [openSegment_eq_image₂] at hw_open
      rcases hw_open with ⟨⟨α, β⟩, ⟨_, _, hαβ⟩, hw_eq⟩
      dsimp only at hαβ hw_eq
      rw [← hw_eq]
      dsimp only [L₂] at hL2_lo hL2_hi ⊢
      rw [hAffComb2 m_tilde lo_a lo_a hi_a hαβ, hL2_lo, hL2_hi]; ring

    have hL1_from_wa : ∀ q : R3, inner ℝ n (q - w_a) = L₁ q := by
      intro q
      rw [← hAffDiff n lo_a q w_a]
      change L₁ q - L₁ w_a = L₁ q
      rw [hwa_L1, sub_zero]
    have hL2_from_wa : ∀ q : R3, inner ℝ m_tilde (q - w_a) = L₂ q := by
      intro q
      rw [← hAffDiff m_tilde lo_a q w_a]
      change L₂ q - L₂ w_a = L₂ q
      rw [hwa_L2, sub_zero]

    have hpa_L1 : ∀ z_a : ℝ, L₁ (linePtZ Q w_a lo_a hi_a z_a) = 0 :=
      fun z_a => hAffLineNe n lo_a Q w_a lo_a hi_a z_a hwa_ne_Q (lt_trans hloa_lt hhia_gt) hL1_lo hL1_hi
    have hpa_L2 : ∀ z_a : ℝ, L₂ (linePtZ Q w_a lo_a hi_a z_a) = 0 :=
      fun z_a => hAffLineNe m_tilde lo_a Q w_a lo_a hi_a z_a hwa_ne_Q (lt_trans hloa_lt hhia_gt) hL2_lo hL2_hi

    
    have hFrameExp : ∀ v : R3,
        (‖d₁‖ ^ 2 * ‖n‖ ^ 2) • v =
          (‖n‖ ^ 2 * inner ℝ d₁ v) • d₁ +
          (inner ℝ m_tilde v) • m_tilde +
          (‖d₁‖ ^ 2 * inner ℝ n v) • n := by
      intro v
      have hc := hCramer3D d₁ m_tilde n v
      have ht0 : inner ℝ (crossR3 d₁ m_tilde) n = ‖d₁‖ ^ 2 * ‖n‖ ^ 2 := by
        rw [hCross_d1_m, real_inner_smul_left, real_inner_self_eq_norm_sq]
      have ht1 : inner ℝ (crossR3 v m_tilde) n = ‖n‖ ^ 2 * inner ℝ d₁ v := by
        rw [hScalarTriple v m_tilde n, hCross_m_n, real_inner_smul_right, real_inner_comm]
      have ht2 : inner ℝ (crossR3 d₁ v) n = inner ℝ m_tilde v := by
        rw [real_inner_comm, ← hScalarTriple n d₁ v]
      have ht3 : inner ℝ (crossR3 d₁ m_tilde) v = ‖d₁‖ ^ 2 * inner ℝ n v := by
        rw [hCross_d1_m, real_inner_smul_left]
      rwa [ht0, ht1, ht2, ht3] at hc

    let K_a : ℝ := d₁ 2 * (‖d₁‖ ^ 2 * ‖n‖ ^ 2)
    have hKa_pos : 0 < K_a := by positivity
    have hKa_ne : K_a ≠ 0 := ne_of_gt hKa_pos
    let u_ray : R3 := (d₁ 2) • m_tilde - (m_tilde 2) • d₁

    have hSliceVec : ∀ q : R3, q 2 = Q 2 → L₁ q = 0 →
        K_a • (q - w_a) = (L₂ q) • u_ray := by
      intro q hqz hqL1
      let v : R3 := q - w_a
      have hv_exp := hFrameExp v
      have hn_v : inner ℝ n v = 0 := by rw [hL1_from_wa q, hqL1]
      have hm_v : inner ℝ m_tilde v = L₂ q := hL2_from_wa q
      rw [hn_v, hm_v, mul_zero, zero_smul, add_zero] at hv_exp
      have hv2 : v 2 = 0 := by
        change q 2 - w_a 2 = 0
        rw [hqz, hwa_z, sub_self]
      have hz_eq := congrArg (fun x : R3 => x 2) hv_exp
      simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hv2, mul_zero] at hz_eq
      ext i
      have hi_eq := congrArg (fun x : R3 => x i) hv_exp
      simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul, K_a, u_ray, v] at hi_eq ⊢
      linear_combination (d₁ 2) * hi_eq - (d₁ i) * hz_eq

    obtain ⟨hwo_L1, hwo_L2_nn⟩ := hHull_L12 w_o hwo_hull
    have hwo_vec := hSliceVec w_o hwo_z hwo_L1
    have hwo_L2_pos : 0 < L₂ w_o := by
      rcases lt_or_eq_of_le hwo_L2_nn with hpos | hzero
      · exact hpos
      · exfalso
        rw [← hzero, zero_smul] at hwo_vec
        rcases smul_eq_zero.mp hwo_vec with hK0 | hv0
        · exact hKa_ne hK0
        · exact hwo_ne_wa (sub_eq_zero.mp hv0)

    have hRayId : ∀ q : R3, q 2 = Q 2 → L₁ q = 0 →
        (L₂ w_o) • (q - w_a) = (L₂ q) • (w_o - w_a) := by
      intro q hqz hqL1
      have hq_vec := hSliceVec q hqz hqL1
      ext i
      have hqi := congrArg (fun x : R3 => x i) hq_vec
      have hwoi := congrArg (fun x : R3 => x i) hwo_vec
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hqi hwoi ⊢
      have hKmul : K_a * (L₂ w_o * (q i - w_a i) - L₂ q * (w_o i - w_a i)) = 0 := by
        linear_combination (L₂ w_o) * hqi - (L₂ q) * hwoi
      have hDiff0 := (mul_eq_zero.mp hKmul).resolve_left hKa_ne
      linarith

    
    let G : ℝ → ℝ := fun θ =>
      max (|(1 - θ) * L₁ w_b + θ * L₁ w_c|) (-((1 - θ) * L₂ w_b + θ * L₂ w_c))
    have hContG : Continuous G := by
      refine Continuous.max ?_ ?_
      · exact (((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)).abs
      · exact (((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)).neg

    have hG_pos : ∀ θ ∈ Set.Icc (0 : ℝ) 1, 0 < G θ := by
      rintro θ ⟨hθ0, hθ1⟩
      by_contra hNotPos
      have hGle0 : G θ ≤ 0 := le_of_not_gt hNotPos
      let q_θ : R3 := (1 - θ) • w_b + θ • w_c
      have hsum_θ : (1 - θ) + θ = 1 := by ring
      have hL1_qθ : L₁ q_θ = (1 - θ) * L₁ w_b + θ * L₁ w_c :=
        hAffComb2 n lo_a w_b w_c hsum_θ
      have hL2_qθ : L₂ q_θ = (1 - θ) * L₂ w_b + θ * L₂ w_c :=
        hAffComb2 m_tilde lo_a w_b w_c hsum_θ
      have hAbs_le0 : |L₁ q_θ| ≤ 0 := by
        rw [hL1_qθ]
        exact le_trans (le_max_left _ _) hGle0
      have hNeg_le0 : -L₂ q_θ ≤ 0 := by
        rw [hL2_qθ]
        exact le_trans (le_max_right _ _) hGle0
      have hqθ_L1 : L₁ q_θ = 0 := abs_nonpos_iff.mp hAbs_le0
      have hqθ_L2_nn : 0 ≤ L₂ q_θ := by linarith
      have hqθ_z : q_θ 2 = Q 2 := by
        change (1 - θ) * w_b 2 + θ * w_c 2 = Q 2
        rw [hwb_z, hwc_z]
        ring
      have hRay_qθ := hRayId q_θ hqθ_z hqθ_L1
      have hwo_L2_ne : L₂ w_o ≠ 0 := ne_of_gt hwo_L2_pos
      let s : ℝ := L₂ q_θ / L₂ w_o
      have hs_nn : 0 ≤ s := div_nonneg hqθ_L2_nn (le_of_lt hwo_L2_pos)
      have hqθ_coord : ∀ i : Fin 3, q_θ i - w_a i = s * (w_o i - w_a i) := by
        intro i
        have hi := congrArg (fun x : R3 => x i) hRay_qθ
        simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hi
        dsimp only [s]
        rw [div_mul_eq_mul_div, eq_div_iff hwo_L2_ne, mul_comm (q_θ i - w_a i)]
        exact hi
      rcases lt_or_eq_of_le hs_nn with hs_pos | hs_zero
      · 
        let μ : ℝ := min 1 s⁻¹
        have hs_inv_pos : 0 < s⁻¹ := inv_pos.mpr hs_pos
        have hμ_pos : 0 < μ := lt_min zero_lt_one hs_inv_pos
        have hμ_nn : 0 ≤ μ := le_of_lt hμ_pos
        have hμ_le1 : μ ≤ 1 := min_le_left 1 s⁻¹
        have hμ_le_inv : μ ≤ s⁻¹ := min_le_right 1 s⁻¹
        have hμs_pos : 0 < μ * s := mul_pos hμ_pos hs_pos
        have hμs_ne : μ * s ≠ 0 := ne_of_gt hμs_pos
        have hμs_le1 : μ * s ≤ 1 := by
          calc μ * s ≤ s⁻¹ * s := mul_le_mul_of_nonneg_right hμ_le_inv (le_of_lt hs_pos)
            _ = 1 := inv_mul_cancel₀ (ne_of_gt hs_pos)
        let p_star : ℝ × ℝ := (1 - μ * s) • projXY w_a + (μ * s) • projXY w_o
        have hp_seg : p_star ∈ segment ℝ (projXY w_a) (projXY w_o) := by
          rw [segment_eq_image₂]
          exact ⟨(1 - μ * s, μ * s), ⟨by linarith, le_of_lt hμs_pos, by ring⟩, rfl⟩
        have hp_tri_eq : p_star =
            (1 - μ) • projXY w_a + (μ * (1 - θ)) • projXY w_b + (μ * θ) • projXY w_c := by
          have hc0 := hqθ_coord 0
          have hc1 := hqθ_coord 1
          change (1 - θ) * w_b 0 + θ * w_c 0 - w_a 0 = s * (w_o 0 - w_a 0) at hc0
          change (1 - θ) * w_b 1 + θ * w_c 1 - w_a 1 = s * (w_o 1 - w_a 1) at hc1
          ext
          · dsimp only [p_star, projXY]
            simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
            linear_combination -μ * hc0
          · dsimp only [p_star, projXY]
            simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            linear_combination -μ * hc1
        have hp_tri : p_star ∈ triHull2D (projXY w_a, projXY w_b, projXY w_c) := by
          rw [hp_tri_eq]
          exact hCombMemHull2D (projXY w_a) (projXY w_b) (projXY w_c)
            (by linarith) (by nlinarith) (by nlinarith) (by ring)
        have hp_eq_wa : p_star = projXY w_a :=
          Set.mem_singleton_iff.mp (h2D_inter ⟨hp_tri, hp_seg⟩)
        have hx0_eq : (1 - μ * s) * w_a 0 + (μ * s) * w_o 0 = w_a 0 :=
          congrArg Prod.fst hp_eq_wa
        have hx1_eq : (1 - μ * s) * w_a 1 + (μ * s) * w_o 1 = w_a 1 :=
          congrArg Prod.snd hp_eq_wa
        have hm0 : (μ * s) * (w_o 0 - w_a 0) = 0 := by linear_combination hx0_eq
        have hm1 : (μ * s) * (w_o 1 - w_a 1) = 0 := by linear_combination hx1_eq
        have hd0 : w_o 0 - w_a 0 = 0 := (mul_eq_zero.mp hm0).resolve_left hμs_ne
        have hd1' : w_o 1 - w_a 1 = 0 := (mul_eq_zero.mp hm1).resolve_left hμs_ne
        apply hwo_ne_wa
        ext i
        fin_cases i
        · change w_o 0 = w_a 0; linarith
        · change w_o 1 = w_a 1; linarith
        · change w_o 2 = w_a 2; rw [hwo_z, hwa_z]
      · 
        have hc0 := hqθ_coord 0
        have hc1 := hqθ_coord 1
        rw [← hs_zero, zero_mul] at hc0 hc1
        change (1 - θ) * w_b 0 + θ * w_c 0 - w_a 0 = 0 at hc0
        change (1 - θ) * w_b 1 + θ * w_c 1 - w_a 1 = 0 at hc1
        have hf0 : (1 - θ) * (w_b 0 - w_a 0) + θ * (w_c 0 - w_a 0) = 0 := by
          linear_combination hc0
        have hf1 : (1 - θ) * (w_b 1 - w_a 1) + θ * (w_c 1 - w_a 1) = 0 := by
          linear_combination hc1
        apply hdet
        change (w_b 0 - w_a 0) * (w_c 1 - w_a 1) - (w_b 1 - w_a 1) * (w_c 0 - w_a 0) = 0
        linear_combination ((w_c 1 - w_a 1) - (w_b 1 - w_a 1)) * hf0 +
          ((w_b 0 - w_a 0) - (w_c 0 - w_a 0)) * hf1

    have hIcc_ne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num, by norm_num⟩
    obtain ⟨θ_min, hθ_min_mem, hMinG⟩ :=
      isCompact_Icc.exists_isMinOn hIcc_ne hContG.continuousOn
    let η : ℝ := G θ_min
    have hη_pos : 0 < η := hG_pos θ_min hθ_min_mem
    have hη_le : ∀ θ ∈ Set.Icc (0 : ℝ) 1, η ≤ G θ := isMinOn_iff.mp hMinG

    let M_L : ℝ := max ‖n‖ ‖m_tilde‖
    have hML_pos : 0 < M_L := lt_of_lt_of_le hn_pos (le_max_left _ _)
    have hML_ne : M_L ≠ 0 := ne_of_gt hML_pos
    let S_b : ℝ := slopePt Q w_b lo_b hi_b
    let S_c : ℝ := slopePt Q w_c lo_c hi_c
    have hSb_nn : 0 ≤ S_b := hSlopeNn Q w_b lo_b hi_b hb_ne
    have hSc_nn : 0 ≤ S_c := hSlopeNn Q w_c lo_c hi_c hc_ne
    let S_bc : ℝ := max S_b S_c
    have hSbc_nn : 0 ≤ S_bc := le_trans hSb_nn (le_max_left _ _)
    have hDen_v_pos : 0 < 2 * M_L * (S_bc + 1) := by positivity
    let δ_v : ℝ := η / (2 * M_L * (S_bc + 1))
    have hδ_v_pos : 0 < δ_v := div_pos hη_pos hDen_v_pos

    refine ⟨δ_v, hδ_v_pos, ?_⟩
    intro z_a z_b z_c _ _ _ hzb hzc
    let p_a : R3 := linePtZ Q w_a lo_a hi_a z_a
    let p_b : R3 := linePtZ Q w_b lo_b hi_b z_b
    let p_c : R3 := linePtZ Q w_c lo_c hi_c z_c
    rintro p ⟨hp_cap, hp_τ⟩
    rw [Set.mem_singleton_iff]
    by_contra hp_ne_pa
    obtain ⟨c_a, c_b, c_c, hca, hcb, hcc, hcs, hp_eq⟩ := hTriBary3 p_a p_b p_c p hp_cap
    let Λ : ℝ := c_b + c_c
    have hΛ_pos : 0 < Λ := by
      rcases lt_or_eq_of_le (show (0 : ℝ) ≤ Λ by dsimp only [Λ]; linarith) with hpos | hzero
      · exact hpos
      · exfalso
        have hcb0 : c_b = 0 := by linarith
        have hcc0 : c_c = 0 := by linarith
        have hca1 : c_a = 1 := by linarith
        apply hp_ne_pa
        rw [hp_eq, hca1, hcb0, hcc0, one_smul, zero_smul, zero_smul, add_zero, add_zero]
    have hΛ_ne : Λ ≠ 0 := ne_of_gt hΛ_pos

    let θ : ℝ := c_c / Λ
    have hθ_nn : 0 ≤ θ := div_nonneg hcc (le_of_lt hΛ_pos)
    have hθ_le1 : θ ≤ 1 := (div_le_one hΛ_pos).mpr (by dsimp only [Λ]; linarith)
    have h1θ_nn : 0 ≤ 1 - θ := by linarith
    have hθ_mem : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ_nn, hθ_le1⟩
    have h1θ_eq : 1 - θ = c_b / Λ := by
      rw [eq_div_iff hΛ_ne, sub_mul, one_mul]
      dsimp only [θ]
      rw [div_mul_cancel₀ _ hΛ_ne]
      dsimp only [Λ]
      ring

    let q_0 : R3 := (1 - θ) • w_b + θ • w_c
    let q_cut : R3 := (1 - θ) • p_b + θ • p_c
    have hp_comb2 : p = c_a • p_a + Λ • q_cut := by
      rw [hp_eq]
      dsimp only [q_cut]
      rw [smul_add, smul_smul, smul_smul, h1θ_eq,
          mul_div_cancel₀ _ hΛ_ne, mul_div_cancel₀ _ hΛ_ne, add_assoc]
    have hcaΛ : c_a + Λ = 1 := by dsimp only [Λ]; linarith

    obtain ⟨hp_L1, hp_L2_nn⟩ := hHull_L12 p hp_τ
    have hqcut_L1 : L₁ q_cut = 0 := by
      have h1 : L₁ p = c_a * L₁ p_a + Λ * L₁ q_cut := by
        rw [hp_comb2]
        exact hAffComb2 n lo_a p_a q_cut hcaΛ
      rw [hp_L1, hpa_L1 z_a, mul_zero, zero_add] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left hΛ_ne
    have hqcut_L2_nn : 0 ≤ L₂ q_cut := by
      have h2 : L₂ p = c_a * L₂ p_a + Λ * L₂ q_cut := by
        rw [hp_comb2]
        exact hAffComb2 m_tilde lo_a p_a q_cut hcaΛ
      rw [hpa_L2 z_a, mul_zero, zero_add] at h2
      have hprod : 0 ≤ Λ * L₂ q_cut := h2 ▸ hp_L2_nn
      exact nonneg_of_mul_nonneg_right hprod hΛ_pos

    have hb_shift : ‖p_b - w_b‖ ≤ S_bc * δ_v := by
      calc ‖p_b - w_b‖
          ≤ S_b * |z_b - Q 2| := hLineShift Q w_b lo_b hi_b z_b hwb_z hb_ne
        _ ≤ S_bc * |z_b - Q 2| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
        _ ≤ S_bc * δ_v := mul_le_mul_of_nonneg_left (le_of_lt hzb) hSbc_nn
    have hc_shift : ‖p_c - w_c‖ ≤ S_bc * δ_v := by
      calc ‖p_c - w_c‖
          ≤ S_c * |z_c - Q 2| := hLineShift Q w_c lo_c hi_c z_c hwc_z hc_ne
        _ ≤ S_bc * |z_c - Q 2| := mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
        _ ≤ S_bc * δ_v := mul_le_mul_of_nonneg_left (le_of_lt hzc) hSbc_nn

    have hq_diff_eq : q_cut - q_0 = (1 - θ) • (p_b - w_b) + θ • (p_c - w_c) := by
      dsimp only [q_cut, q_0]
      ext j; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hq_shift : ‖q_cut - q_0‖ < η / (2 * M_L) := by
      have hle : ‖q_cut - q_0‖ ≤ S_bc * δ_v := by
        rw [hq_diff_eq]
        calc ‖(1 - θ) • (p_b - w_b) + θ • (p_c - w_c)‖
            ≤ ‖(1 - θ) • (p_b - w_b)‖ + ‖θ • (p_c - w_c)‖ := norm_add_le _ _
          _ = (1 - θ) * ‖p_b - w_b‖ + θ * ‖p_c - w_c‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg h1θ_nn, Real.norm_of_nonneg hθ_nn]
          _ ≤ (1 - θ) * (S_bc * δ_v) + θ * (S_bc * δ_v) :=
              add_le_add (mul_le_mul_of_nonneg_left hb_shift h1θ_nn)
                (mul_le_mul_of_nonneg_left hc_shift hθ_nn)
          _ = S_bc * δ_v := by ring
      have hlt : S_bc * δ_v < (S_bc + 1) * δ_v := by linarith
      have heq : (S_bc + 1) * δ_v = η / (2 * M_L) := by
        dsimp only [δ_v]
        have hSbc1_ne : S_bc + 1 ≠ 0 := by linarith
        field_simp [hML_ne, hSbc1_ne]
      linarith

    have hsum_θ : (1 - θ) + θ = 1 := by ring
    have hL1_q0_val : (1 - θ) * L₁ w_b + θ * L₁ w_c = L₁ q_0 :=
      (hAffComb2 n lo_a w_b w_c hsum_θ).symm
    have hL2_q0_val : (1 - θ) * L₂ w_b + θ * L₂ w_c = L₂ q_0 :=
      (hAffComb2 m_tilde lo_a w_b w_c hsum_θ).symm

    have hBound1 : |L₁ q_0| < η / 2 := by
      have hEq : L₁ q_0 = -(inner ℝ n (q_cut - q_0)) := by
        have hd := hAffDiff n lo_a q_cut q_0
        change L₁ q_cut - L₁ q_0 = inner ℝ n (q_cut - q_0) at hd
        rw [hqcut_L1, zero_sub] at hd
        linarith
      rw [hEq, abs_neg]
      calc |inner ℝ n (q_cut - q_0)|
          ≤ ‖n‖ * ‖q_cut - q_0‖ := abs_real_inner_le_norm n (q_cut - q_0)
        _ ≤ M_L * ‖q_cut - q_0‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
        _ < M_L * (η / (2 * M_L)) := mul_lt_mul_of_pos_left hq_shift hML_pos
        _ = η / 2 := by field_simp [hML_ne]

    have hBound2 : -L₂ q_0 < η / 2 := by
      have hd : L₂ q_cut - L₂ q_0 = inner ℝ m_tilde (q_cut - q_0) :=
        hAffDiff m_tilde lo_a q_cut q_0
      have hle_diff : -L₂ q_0 ≤ inner ℝ m_tilde (q_cut - q_0) := by linarith
      calc -L₂ q_0
          ≤ inner ℝ m_tilde (q_cut - q_0) := hle_diff
        _ ≤ |inner ℝ m_tilde (q_cut - q_0)| := le_abs_self _
        _ ≤ ‖m_tilde‖ * ‖q_cut - q_0‖ := abs_real_inner_le_norm m_tilde (q_cut - q_0)
        _ ≤ M_L * ‖q_cut - q_0‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
        _ < M_L * (η / (2 * M_L)) := mul_lt_mul_of_pos_left hq_shift hML_pos
        _ = η / 2 := by field_simp [hML_ne]

    have hG_lt : G θ < η / 2 := by
      dsimp only [G]
      rw [hL1_q0_val, hL2_q0_val]
      exact max_lt hBound1 hBound2
    have hη_le_G : η ≤ G θ := hη_le θ hθ_mem
    linarith


theorem slanted_cap_surface_collision_clearance : ∀ (K : List (R3 × R3 × R3)) (Q : R3) (W_γ : List R3) (S₁_open S₂_open : Set R3)
      (u_lo u_hi : Fin W_γ.length → R3)
      (ear_idx : List (Fin (W_γ.map projXY).length × Fin (W_γ.map projXY).length × Fin (W_γ.map projXY).length))
      (rk : Fin (W_γ.map projXY).length → ℕ),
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
      EarShellSpec (W_γ.map projXY) ear_idx rk →
      ∃ δ_clr : ℝ, 0 < δ_clr ∧ ∀ δ ∈ Set.Ioo (0 : ℝ) δ_clr,
        ∀ (z_cut : Fin W_γ.length → ℝ),
          (∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt = Q → z_cut k = Q 2) →
          ((∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q → z_cut k ∈ Set.Ioo (Q 2 - δ) (Q 2)) ∨
           (∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q → z_cut k ∈ Set.Ioo (Q 2) (Q 2 + δ))) →
          let wL := wLiftAtZ Q W_γ u_lo u_hi
          let V_bdry := List.ofFn (fun k : Fin W_γ.length => wL k (z_cut k))
          let ear_w := ear_idx.map (castTriIdx (le_of_eq (List.length_map _)))
          let D_cap := ear_w.map (fun t =>
            (wL t.1 (z_cut t.1), wL t.2.1 (z_cut t.2.1), wL t.2.2 (z_cut t.2.2)))
          plEdgeUnion V_bdry ⊆ surfCarrier D_cap →
          surfCarrier D_cap ∩ surfCarrier K = plEdgeUnion V_bdry ∧
          (∀ t ∈ nonSliceTris K W_γ, surfTriHull t ∩ plEdgeUnion V_bdry ⊆ {Q}) ∧
          (∀ k : Fin W_γ.length, ∀ t ∈ K,
            let kn : Fin W_γ.length :=
              ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
            segment ℝ (W_γ[k.val]'k.isLt) (W_γ[kn.val]'kn.isLt) ⊆ surfTriHull t →
            surfTriHull t ∩ plEdgeUnion V_bdry =
              segment ℝ (wL k (z_cut k)) (wL kn (z_cut kn))) :=
by
  classical
  intro K Q W_γ S₁_open S₂_open u_lo u_hi ear_idx rk
    hConfK hGenK hSlice hStrad_u hEar

  let P : List (ℝ × ℝ) := W_γ.map projXY
  have hPW_len : P.length = W_γ.length := List.length_map _
  obtain ⟨hQ_sad, _, hm3, hSimpP, _, hInner, _, hW_verts, hW_strad, hW_nonSlice, _⟩ := id hSlice
  have h0_lt_W : 0 < W_γ.length := by omega
  have h0_lt_P : 0 < P.length := by rw [hPW_len]; exact h0_lt_W

  
  let hWind : WindingEngineSpec := w_ray_engine_and_triangle
  have hTriEx : ∀ Q_p : List (ℝ × ℝ), IsSimplePoly2D Q_p →
      ∃ (ε : ℤ) (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
        PolyTriangulationData Q_p ε tris :=
    fun Q_p hS =>
      let ⟨ε, tris, hPT, _⟩ := meisters_polygon_triangulation_and_parabola_homeo hWind Q_p hS
      ⟨ε, tris, hPT⟩

  obtain ⟨hP_inj, hVertInEar, hEarSeg⟩ :=
    ear_shell_bdry_and_vertex_hull_intersections hWind hTriEx P ear_idx rk hSimpP hEar

  obtain ⟨Δ_vert, hΔ_vert_pos, _, hQ_verts, hQ_root, hBdryMain⟩ :=
    lifted_bdry_surface_intersections K Q W_γ S₁_open S₂_open u_lo u_hi
      hConfK hGenK hSlice hStrad_u

  obtain ⟨hStradEdgeClr, hStradVertClr⟩ :=
    straddling_slice_tri_linear_homogeneity_clearance

  
  have hDecTrue : ∀ {P_prop : Prop} (dP : Decidable P_prop), P_prop → @decide P_prop dP = true := by
    intro P_prop dP h
    cases dP with
    | isTrue _ => rfl
    | isFalse hn => exact absurd h hn
  have hDecFalse : ∀ {P_prop : Prop} (dP : Decidable P_prop), ¬ P_prop → @decide P_prop dP = false := by
    intro P_prop dP hn
    cases dP with
    | isTrue h => exact absurd h hn
    | isFalse _ => rfl
  have hOfDecTrue : ∀ {P_prop : Prop} {dP : Decidable P_prop}, @decide P_prop dP = true → P_prop := by
    intro P_prop dP h
    cases dP with
    | isTrue hp => exact hp
    | isFalse _ => cases h

  
  let toP : Fin W_γ.length → Fin P.length := fun k => ⟨k.val, hPW_len.symm ▸ k.isLt⟩
  have hP_get : ∀ k : Fin W_γ.length, P[(toP k).val]'(toP k).isLt = projXY (W_γ[k.val]'k.isLt) := by
    intro k; simp [P, toP]
  have hW_inj : ∀ i j : Fin W_γ.length,
      projXY (W_γ[i.val]'i.isLt) = projXY (W_γ[j.val]'j.isLt) → i = j := by
    intro i j hEq
    have hEqP : P[(toP i).val]'(toP i).isLt = P[(toP j).val]'(toP j).isLt := by
      rw [hP_get, hP_get, hEq]
    have hval : (toP i).val = (toP j).val :=
      congrArg (Fin.val : Fin P.length → ℕ) (hP_inj (toP i) (toP j) hEqP)
    exact Fin.ext hval

  
  have hEz_inner : ∀ x : R3, inner ℝ eVertical x = x 2 := by
    intro x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [eVertical, BraidClosure.mkR3]
  have hQ_vert : Q ∈ surfVertFinset K := (Finset.mem_filter.mp hQ_sad).1
  have hQ_flat : Q ∈ K.flatMap surfTriVertList := by
    letI := Classical.decEq R3
    simpa only [surfVertFinset, List.mem_toFinset] using hQ_vert
  have hVertZNe : ∀ t ∈ K, ∀ u ∈ surfTriVerts t, u ≠ Q → u 2 ≠ Q 2 := by
    intro t ht u hu hu_ne hEqZ
    have hu_flat : u ∈ K.flatMap surfTriVertList := by
      refine List.mem_flatMap.mpr ⟨t, ht, ?_⟩
      simpa [surfTriVertList, surfTriVerts] using hu
    exact hu_ne (hGenK.2 u hu_flat Q hQ_flat (by rw [hEz_inner, hEz_inner, hEqZ]))

  
  let L_xy : (ℝ × ℝ) →ₗ[ℝ] R3 := {
    toFun := fun p => BraidClosure.mkR3 p.1 p.2 0
    map_add' := fun p q => by ext i; fin_cases i <;> simp [BraidClosure.mkR3]
    map_smul' := fun r p => by ext i; fin_cases i <;> simp [BraidClosure.mkR3]
  }
  let E_Q : (ℝ × ℝ) →ᵃ[ℝ] R3 := {
    toFun := embedXYAtZ (Q 2)
    linear := L_xy
    map_vadd' := fun p v => by
      ext i; fin_cases i <;> simp [L_xy, embedXYAtZ, BraidClosure.mkR3, add_comm]
  }
  have hProjEmbed : ∀ p : ℝ × ℝ, projXY (embedXYAtZ (Q 2) p) = p := by
    intro p
    ext <;> simp [projXY, embedXYAtZ, BraidClosure.mkR3]
  have hEmbedZ : ∀ p : ℝ × ℝ, (embedXYAtZ (Q 2) p) 2 = Q 2 := by
    intro p
    simp [embedXYAtZ, BraidClosure.mkR3]
  have hEmbedProj : ∀ y : R3, y 2 = Q 2 → embedXYAtZ (Q 2) (projXY y) = y := by
    intro y hy
    ext i; fin_cases i <;> simp [embedXYAtZ, projXY, BraidClosure.mkR3]
    exact hy.symm
  have hEmbedInj : Function.Injective (embedXYAtZ (Q 2)) := by
    intro p₁ p₂ hEq
    rw [← hProjEmbed p₁, ← hProjEmbed p₂, hEq]
  have hEmbedHull : ∀ S : Set (ℝ × ℝ),
      embedXYAtZ (Q 2) '' convexHull ℝ S = convexHull ℝ (embedXYAtZ (Q 2) '' S) :=
    fun S => E_Q.image_convexHull S
  have hEmbedSeg : ∀ p₁ p₂ : ℝ × ℝ,
      embedXYAtZ (Q 2) '' segment ℝ p₁ p₂ =
        segment ℝ (embedXYAtZ (Q 2) p₁) (embedXYAtZ (Q 2) p₂) := by
    intro p₁ p₂
    rw [← convexHull_pair, ← convexHull_pair, hEmbedHull, Set.image_pair]
  have hEmbedTri : ∀ a b c : R3, a 2 = Q 2 → b 2 = Q 2 → c 2 = Q 2 →
      embedXYAtZ (Q 2) '' triHull2D (projXY a, projXY b, projXY c) =
        convexHull ℝ ({a, b, c} : Set R3) := by
    intro a b c ha hb hc
    dsimp only [triHull2D]
    rw [hEmbedHull]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rcases hp with hp1 | hp2 | hp3
      · rw [hp1]; exact Or.inl (hEmbedProj a ha)
      · rw [hp2]; exact Or.inr (Or.inl (hEmbedProj b hb))
      · rw [hp3]; exact Or.inr (Or.inr (hEmbedProj c hc))
    · rintro (hxa | hxb | hxc)
      · rw [hxa]; exact ⟨projXY a, Or.inl rfl, hEmbedProj a ha⟩
      · rw [hxb]; exact ⟨projXY b, Or.inr (Or.inl rfl), hEmbedProj b hb⟩
      · rw [hxc]; exact ⟨projXY c, Or.inr (Or.inr rfl), hEmbedProj c hc⟩

  have hEmbedPolyEdge : ∀ q ∈ polyEdgeSet2D P, embedXYAtZ (Q 2) q ∈ plEdgeUnion W_γ := by
    intro q hq
    simp only [polyEdgeSet2D, Set.mem_iUnion] at hq
    rcases hq with ⟨i, hq_seg⟩
    let kw : Fin W_γ.length := ⟨i.val, hPW_len ▸ i.isLt⟩
    let knw : Fin W_γ.length := ⟨(kw.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt kw.isLt)⟩
    have hi_eq : P[i.val]'i.isLt = projXY (W_γ[kw.val]'kw.isLt) := by simp [P, kw]
    have hin_eq : P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
        projXY (W_γ[knw.val]'knw.isLt) := by
      simp only [P, List.getElem_map, knw, kw, hPW_len]
    rw [hi_eq, hin_eq] at hq_seg
    have hImg := Set.mem_image_of_mem (embedXYAtZ (Q 2)) hq_seg
    rw [hEmbedSeg, hEmbedProj _ (hW_verts kw).1, hEmbedProj _ (hW_verts knw).1] at hImg
    exact Set.mem_iUnion.mpr ⟨kw, hImg⟩

  
  let wL := wLiftAtZ Q W_γ u_lo u_hi
  let slope3D : Fin W_γ.length → ℝ := fun k =>
    if @decide (W_γ[k.val]'k.isLt = Q) (Classical.propDecidable _) then 0
    else ‖u_hi k - u_lo k‖ / ((u_hi k) 2 - (u_lo k) 2)
  have hSlope3D_nn : ∀ k : Fin W_γ.length, 0 ≤ slope3D k := by
    intro k
    dsimp only [slope3D]
    by_cases hkQ : W_γ[k.val]'k.isLt = Q
    · simp [hDecTrue _ hkQ]
    · simp only [hDecFalse _ hkQ, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨_, _, hlo_lt, hhi_gt, _, _⟩ := hStrad_u k hkQ
      exact div_nonneg (norm_nonneg _) (by linarith)
  have hUnivW_ne : (Finset.univ : Finset (Fin W_γ.length)).Nonempty :=
    ⟨⟨0, h0_lt_W⟩, Finset.mem_univ _⟩
  let S_max : ℝ := (Finset.univ : Finset (Fin W_γ.length)).sup' hUnivW_ne slope3D
  have hS_max_nn : 0 ≤ S_max :=
    le_trans (hSlope3D_nn ⟨0, h0_lt_W⟩)
      (Finset.le_sup' slope3D (Finset.mem_univ ⟨0, h0_lt_W⟩))

  have hwL_shift : ∀ (k : Fin W_γ.length) (z : ℝ),
      ‖wL k z - W_γ[k.val]'k.isLt‖ ≤ S_max * |z - Q 2| := by
    intro k z
    by_cases hkQ : W_γ[k.val]'k.isLt = Q
    · have hwQ : wL k z = Q := by
        dsimp only [wL, wLiftAtZ]
        simp [hDecTrue _ hkQ]
      rw [hwQ, hkQ, sub_self, norm_zero]
      exact mul_nonneg hS_max_nn (abs_nonneg _)
    · obtain ⟨_, _, hlo_lt, hhi_gt, hopen_k, _⟩ := hStrad_u k hkQ
      have hd_pos : 0 < (u_hi k) 2 - (u_lo k) 2 := by linarith
      have hd_ne : (u_hi k) 2 - (u_lo k) 2 ≠ 0 := ne_of_gt hd_pos
      rw [openSegment_eq_image₂] at hopen_k
      rcases hopen_k with ⟨⟨α, β⟩, ⟨_, _, hαβ⟩, hWk_comb⟩
      dsimp only at hαβ hWk_comb
      have hWk_z : α * (u_lo k) 2 + β * (u_hi k) 2 = Q 2 := by
        calc α * (u_lo k) 2 + β * (u_hi k) 2
            = (α • u_lo k + β • u_hi k) 2 := rfl
          _ = (W_γ[k.val]'k.isLt) 2 := by rw [hWk_comb]
          _ = Q 2 := (hW_verts k).1
      have hα_eq : α = ((u_hi k) 2 - Q 2) / ((u_hi k) 2 - (u_lo k) 2) := by
        rw [eq_div_iff hd_ne]
        linear_combination ((u_hi k) 2) * hαβ - hWk_z
      have hβ_eq : β = (Q 2 - (u_lo k) 2) / ((u_hi k) 2 - (u_lo k) 2) := by
        rw [eq_div_iff hd_ne]
        linear_combination hWk_z - ((u_lo k) 2) * hαβ
      have hwL_val : wL k z =
          (((u_hi k) 2 - z) / ((u_hi k) 2 - (u_lo k) 2)) • u_lo k +
          ((z - (u_lo k) 2) / ((u_hi k) 2 - (u_lo k) 2)) • u_hi k := by
        dsimp only [wL, wLiftAtZ]
        simp [hDecFalse _ hkQ]
      have hDiff : wL k z - W_γ[k.val]'k.isLt =
          ((z - Q 2) / ((u_hi k) 2 - (u_lo k) 2)) • (u_hi k - u_lo k) := by
        rw [hwL_val, ← hWk_comb, hα_eq, hβ_eq]
        ext j
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hd_ne]
        ring
      have hSlope_eq : ‖u_hi k - u_lo k‖ / ((u_hi k) 2 - (u_lo k) 2) = slope3D k := by
        dsimp only [slope3D]
        simp [hDecFalse _ hkQ]
      have hSlope_le : slope3D k ≤ S_max := Finset.le_sup' slope3D (Finset.mem_univ k)
      rw [hDiff, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hd_pos,
          div_mul_eq_mul_div, mul_div_assoc, hSlope_eq, mul_comm]
      exact mul_le_mul_of_nonneg_right hSlope_le (abs_nonneg _)

  
  have hTriBary : ∀ (v₁ v₂ v₃ : R3), ∀ y ∈ convexHull ℝ ({v₁, v₂, v₃} : Set R3),
      ∃ a₁ a₂ a₃ : ℝ, 0 ≤ a₁ ∧ 0 ≤ a₂ ∧ 0 ≤ a₃ ∧ a₁ + a₂ + a₃ = 1 ∧
        y = a₁ • v₁ + a₂ • v₂ + a₃ • v₃ := by
    intro v₁ v₂ v₃ y hy
    let B : Set R3 := {z : R3 | ∃ a₁ a₂ a₃ : ℝ,
      0 ≤ a₁ ∧ 0 ≤ a₂ ∧ 0 ≤ a₃ ∧ a₁ + a₂ + a₃ = 1 ∧ z = a₁ • v₁ + a₂ • v₂ + a₃ • v₃}
    have hSub : ({v₁, v₂, v₃} : Set R3) ⊆ B := by
      rintro v (rfl | rfl | rfl)
      · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    have hConv : Convex ℝ B := by
      rintro x₁ ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, has, rfl⟩
             x₂ ⟨b₁, b₂, b₃, hb₁, hb₂, hb₃, hbs, rfl⟩ α β hα hβ hαβ
      refine ⟨α * a₁ + β * b₁, α * a₂ + β * b₂, α * a₃ + β * b₃,
        by positivity, by positivity, by positivity, by nlinarith, ?_⟩
      ext j; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    exact convexHull_min hSub hConv hy

  have hCombMemHull : ∀ (v₁ v₂ v₃ : R3) {a₁ a₂ a₃ : ℝ},
      0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ a₃ → a₁ + a₂ + a₃ = 1 →
      a₁ • v₁ + a₂ • v₂ + a₃ • v₃ ∈ convexHull ℝ ({v₁, v₂, v₃} : Set R3) := by
    intro v₁ v₂ v₃ a₁ a₂ a₃ ha₁ ha₂ ha₃ has
    have h1 : v₁ ∈ convexHull ℝ ({v₁, v₂, v₃} : Set R3) := subset_convexHull ℝ _ (by simp)
    have h2 : v₂ ∈ convexHull ℝ ({v₁, v₂, v₃} : Set R3) := subset_convexHull ℝ _ (by simp)
    have h3 : v₃ ∈ convexHull ℝ ({v₁, v₂, v₃} : Set R3) := subset_convexHull ℝ _ (by simp)
    by_cases h12 : a₁ + a₂ = 0
    · have ha1_0 : a₁ = 0 := by linarith
      have ha2_0 : a₂ = 0 := by linarith
      have ha3_1 : a₃ = 1 := by linarith
      simpa [ha1_0, ha2_0, ha3_1] using h3
    · have h12_pos : 0 < a₁ + a₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
      have h12_ne : a₁ + a₂ ≠ 0 := ne_of_gt h12_pos
      let u₁₂ : R3 := (a₁ / (a₁ + a₂)) • v₁ + (a₂ / (a₁ + a₂)) • v₂
      have hu₁₂ : u₁₂ ∈ convexHull ℝ ({v₁, v₂, v₃} : Set R3) :=
        (convex_convexHull ℝ _) h1 h2 (div_nonneg ha₁ (le_of_lt h12_pos))
          (div_nonneg ha₂ (le_of_lt h12_pos)) (by field_simp [h12_ne])
      have hEq : (a₁ + a₂) • u₁₂ + a₃ • v₃ = a₁ • v₁ + a₂ • v₂ + a₃ • v₃ := by
        dsimp only [u₁₂]
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12_ne, mul_div_cancel₀ _ h12_ne]
      rw [← hEq]
      exact (convex_convexHull ℝ _) hu₁₂ h3 (le_of_lt h12_pos) ha₃ has

  have hCompactTri3 : ∀ (v₁ v₂ v₃ : R3),
      IsCompact (convexHull ℝ ({v₁, v₂, v₃} : Set R3)) := by
    intro v₁ v₂ v₃
    let S_std : Set (ℝ × ℝ × ℝ) :=
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) ∩
        {w : ℝ × ℝ × ℝ | w.1 + w.2.1 + w.2.2 = 1}
    have hCompBox : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :=
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hClosedPlane : IsClosed {w : ℝ × ℝ × ℝ | w.1 + w.2.1 + w.2.2 = 1} :=
      isClosed_eq
        ((continuous_fst.add (continuous_fst.comp continuous_snd)).add
          (continuous_snd.comp continuous_snd))
        continuous_const
    have hCompStd : IsCompact S_std := hCompBox.inter_right hClosedPlane
    let eLp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
    let φ_raw : ℝ × ℝ × ℝ → (Fin 3 → ℝ) :=
      fun w i => w.1 * v₁ i + w.2.1 * v₂ i + w.2.2 * v₃ i
    have hContRaw : Continuous φ_raw :=
      continuous_pi fun i =>
        ((continuous_fst.mul continuous_const).add
          ((continuous_fst.comp continuous_snd).mul continuous_const)).add
          ((continuous_snd.comp continuous_snd).mul continuous_const)
    let φ : ℝ × ℝ × ℝ → R3 := fun w => w.1 • v₁ + w.2.1 • v₂ + w.2.2 • v₃
    have hφ_eq : φ = eLp ∘ φ_raw := by
      funext w
      ext i
      rfl
    have hContφ : Continuous φ := by
      rw [hφ_eq]
      exact eLp.continuous.comp hContRaw
    have hImgEq : φ '' S_std = convexHull ℝ ({v₁, v₂, v₃} : Set R3) := by
      ext y
      constructor
      · rintro ⟨⟨a₁, a₂, a₃⟩, ⟨⟨⟨ha₁, _⟩, ⟨ha₂, _⟩, ⟨ha₃, _⟩⟩, has⟩, rfl⟩
        exact hCombMemHull v₁ v₂ v₃ ha₁ ha₂ ha₃ has
      · intro hy
        obtain ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, has, rfl⟩ := hTriBary v₁ v₂ v₃ y hy
        exact ⟨(a₁, a₂, a₃),
          ⟨⟨⟨ha₁, by linarith⟩, ⟨ha₂, by linarith⟩, ⟨ha₃, by linarith⟩⟩, has⟩, rfl⟩
    rw [← hImgEq]
    exact hCompStd.image hContφ

  have hDisjointClear : ∀ (a b c : Fin W_γ.length) (t : R3 × R3 × R3),
      convexHull ℝ ({W_γ[a.val]'a.isLt, W_γ[b.val]'b.isLt, W_γ[c.val]'c.isLt} : Set R3) ∩
        surfTriHull t = ∅ →
      ∃ δ_d : ℝ, 0 < δ_d ∧ ∀ δ ∈ Set.Ioo (0 : ℝ) δ_d,
        ∀ (z_cut : Fin W_γ.length → ℝ),
          (∀ k : Fin W_γ.length, |z_cut k - Q 2| < δ) →
          surfTriHull (wL a (z_cut a), wL b (z_cut b), wL c (z_cut c)) ∩ surfTriHull t = ∅ := by
    intro a b c t hDisj0
    let Δ₀ : Set R3 := convexHull ℝ ({W_γ[a.val]'a.isLt, W_γ[b.val]'b.isLt, W_γ[c.val]'c.isLt} : Set R3)
    have hCompΔ : IsCompact Δ₀ := hCompactTri3 _ _ _
    have hCompT : IsCompact (surfTriHull t) := hCompactTri3 t.1 t.2.1 t.2.2
    have hNeΔ : Δ₀.Nonempty :=
      ⟨W_γ[a.val]'a.isLt, subset_convexHull ℝ _ (Or.inl rfl)⟩
    have hNeT : (surfTriHull t).Nonempty :=
      ⟨t.1, subset_convexHull ℝ _ (Or.inl rfl)⟩
    obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hMin⟩ :=
      (hCompΔ.prod hCompT).exists_isMinOn (hNeΔ.prod hNeT) continuous_dist.continuousOn
    have hMin' : ∀ p ∈ Δ₀ ×ˢ surfTriHull t, dist x₀ y₀ ≤ dist p.1 p.2 := isMinOn_iff.mp hMin
    have hxy_ne : x₀ ≠ y₀ := by
      intro hEq
      have hIn : x₀ ∈ Δ₀ ∩ surfTriHull t := ⟨hx₀, hEq ▸ hy₀⟩
      rw [hDisj0] at hIn
      exact hIn
    have hd₀_pos : 0 < dist x₀ y₀ := dist_pos.mpr hxy_ne
    have hS1_pos : 0 < 2 * (S_max + 1) := by linarith
    let δ_d : ℝ := dist x₀ y₀ / (2 * (S_max + 1))
    refine ⟨δ_d, div_pos hd₀_pos hS1_pos, ?_⟩
    rintro δ ⟨_, hδ_lt⟩ z_cut hz_bound
    rw [Set.eq_empty_iff_forall_notMem]
    rintro p ⟨hpΔ, hpT⟩
    obtain ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, hcs, hp_eq⟩ := hTriBary _ _ _ p hpΔ
    let p₀ : R3 := c₁ • (W_γ[a.val]'a.isLt) + c₂ • (W_γ[b.val]'b.isLt) + c₃ • (W_γ[c.val]'c.isLt)
    have hp₀_mem : p₀ ∈ Δ₀ := hCombMemHull _ _ _ hc₁ hc₂ hc₃ hcs
    have hdist_ge : dist x₀ y₀ ≤ ‖p₀ - p‖ := by
      rw [← dist_eq_norm]
      exact hMin' (p₀, p) ⟨hp₀_mem, hpT⟩
    have hSubEq : p - p₀ =
        c₁ • (wL a (z_cut a) - W_γ[a.val]'a.isLt) +
        c₂ • (wL b (z_cut b) - W_γ[b.val]'b.isLt) +
        c₃ • (wL c (z_cut c) - W_γ[c.val]'c.isLt) := by
      rw [hp_eq]
      dsimp only [p₀]
      ext j; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hb_a : ‖wL a (z_cut a) - W_γ[a.val]'a.isLt‖ ≤ S_max * δ :=
      le_trans (hwL_shift a (z_cut a)) (mul_le_mul_of_nonneg_left (le_of_lt (hz_bound a)) hS_max_nn)
    have hb_b : ‖wL b (z_cut b) - W_γ[b.val]'b.isLt‖ ≤ S_max * δ :=
      le_trans (hwL_shift b (z_cut b)) (mul_le_mul_of_nonneg_left (le_of_lt (hz_bound b)) hS_max_nn)
    have hb_c : ‖wL c (z_cut c) - W_γ[c.val]'c.isLt‖ ≤ S_max * δ :=
      le_trans (hwL_shift c (z_cut c)) (mul_le_mul_of_nonneg_left (le_of_lt (hz_bound c)) hS_max_nn)
    have hnorm_le : ‖p - p₀‖ ≤ S_max * δ := by
      rw [hSubEq]
      calc ‖c₁ • (wL a (z_cut a) - W_γ[a.val]'a.isLt) +
            c₂ • (wL b (z_cut b) - W_γ[b.val]'b.isLt) +
            c₃ • (wL c (z_cut c) - W_γ[c.val]'c.isLt)‖
          ≤ ‖c₁ • (wL a (z_cut a) - W_γ[a.val]'a.isLt) +
              c₂ • (wL b (z_cut b) - W_γ[b.val]'b.isLt)‖ +
            ‖c₃ • (wL c (z_cut c) - W_γ[c.val]'c.isLt)‖ := norm_add_le _ _
        _ ≤ ‖c₁ • (wL a (z_cut a) - W_γ[a.val]'a.isLt)‖ +
            ‖c₂ • (wL b (z_cut b) - W_γ[b.val]'b.isLt)‖ +
            ‖c₃ • (wL c (z_cut c) - W_γ[c.val]'c.isLt)‖ :=
              add_le_add (norm_add_le _ _) le_rfl
        _ = c₁ * ‖wL a (z_cut a) - W_γ[a.val]'a.isLt‖ +
            c₂ * ‖wL b (z_cut b) - W_γ[b.val]'b.isLt‖ +
            c₃ * ‖wL c (z_cut c) - W_γ[c.val]'c.isLt‖ := by
              rw [norm_smul, norm_smul, norm_smul,
                  Real.norm_of_nonneg hc₁, Real.norm_of_nonneg hc₂, Real.norm_of_nonneg hc₃]
        _ ≤ c₁ * (S_max * δ) + c₂ * (S_max * δ) + c₃ * (S_max * δ) :=
              add_le_add (add_le_add (mul_le_mul_of_nonneg_left hb_a hc₁)
                (mul_le_mul_of_nonneg_left hb_b hc₂))
                (mul_le_mul_of_nonneg_left hb_c hc₃)
        _ = (c₁ + c₂ + c₃) * (S_max * δ) := by ring
        _ = S_max * δ := by rw [hcs, one_mul]
    have hδ_prod : δ * (2 * (S_max + 1)) < dist x₀ y₀ := (lt_div_iff₀ hS1_pos).mp hδ_lt
    rw [norm_sub_rev] at hdist_ge
    nlinarith

  
  let IsPerm3 : ∀ {α : Type}, (α × α × α) → (α × α × α) → Prop := fun x y =>
    y = (x.1, x.2.1, x.2.2) ∨ y = (x.1, x.2.2, x.2.1) ∨
    y = (x.2.1, x.1, x.2.2) ∨ y = (x.2.1, x.2.2, x.1) ∨
    y = (x.2.2, x.1, x.2.1) ∨ y = (x.2.2, x.2.1, x.1)

  have hPermMap : ∀ {α β : Type} (f : α → β) {x y : α × α × α},
      IsPerm3 x y → IsPerm3 (f x.1, f x.2.1, f x.2.2) (f y.1, f y.2.1, f y.2.2) := by
    rintro α β f x y (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

  have hPermSet : ∀ {α β : Type} (f : α → β) {x y : α × α × α},
      IsPerm3 x y → ({f y.1, f y.2.1, f y.2.2} : Set β) = {f x.1, f x.2.1, f x.2.2} := by
    rintro α β f x y (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      (ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; try tauto)

  have hPermDet : ∀ {x y : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)},
      IsPerm3 x y → det2D (x.2.1 - x.1) (x.2.2 - x.1) ≠ 0 →
      det2D (y.2.1 - y.1) (y.2.2 - y.1) ≠ 0 := by
    rintro x y (rfl | rfl | rfl | rfl | rfl | rfl) hdet h0 <;> apply hdet <;>
      dsimp only [det2D, Prod.fst_sub, Prod.snd_sub] at h0 ⊢
    · linear_combination h0
    · linear_combination -h0
    · linear_combination -h0
    · linear_combination h0
    · linear_combination h0
    · linear_combination -h0

  have hZCutAllLt : ∀ {δ : ℝ} (hδ_pos : 0 < δ) {z_cut : Fin W_γ.length → ℝ},
      (∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt = Q → z_cut k = Q 2) →
      ((∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q → z_cut k ∈ Set.Ioo (Q 2 - δ) (Q 2)) ∨
       (∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q → z_cut k ∈ Set.Ioo (Q 2) (Q 2 + δ))) →
      ∀ k : Fin W_γ.length, |z_cut k - Q 2| < δ := by
    intro δ hδ_pos z_cut hz_root hz_sign k
    by_cases hkQ : W_γ[k.val]'k.isLt = Q
    · rw [hz_root k hkQ, sub_self, abs_zero]
      exact hδ_pos
    · rcases hz_sign with hlo | hhi
      · exact abs_lt.mpr ⟨by linarith [(hlo k hkQ).1], by linarith [(hlo k hkQ).2]⟩
      · exact abs_lt.mpr ⟨by linarith [(hhi k hkQ).1], by linarith [(hhi k hkQ).2]⟩

  have hMemVbdryVert : ∀ (z_cut : Fin W_γ.length → ℝ) (a : Fin W_γ.length),
      wL a (z_cut a) ∈ plEdgeUnion (List.ofFn (fun k : Fin W_γ.length => wL k (z_cut k))) := by
    intro z_cut a
    let V_b := List.ofFn (fun k : Fin W_γ.length => wL k (z_cut k))
    let a' : Fin V_b.length := ⟨a.val, by simp only [V_b, List.length_ofFn]; exact a.isLt⟩
    refine Set.mem_iUnion.mpr ⟨a', ?_⟩
    have h1 : V_b[a'.val]'a'.isLt = wL a (z_cut a) := by
      simp only [V_b, a', List.getElem_ofFn]
    rw [← h1]
    exact left_mem_segment ℝ (V_b[a'.val]'a'.isLt)
      (V_b[(a'.val + 1) % V_b.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt a'.isLt)))

  have hMemVbdrySeg : ∀ (z_cut : Fin W_γ.length → ℝ) (j : Fin W_γ.length),
      let jn : Fin W_γ.length := ⟨(j.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
      segment ℝ (wL j (z_cut j)) (wL jn (z_cut jn)) ⊆
        plEdgeUnion (List.ofFn (fun k : Fin W_γ.length => wL k (z_cut k))) := by
    intro z_cut j jn x hx
    let V_b := List.ofFn (fun k : Fin W_γ.length => wL k (z_cut k))
    let j' : Fin V_b.length := ⟨j.val, by simp only [V_b, List.length_ofFn]; exact j.isLt⟩
    refine Set.mem_iUnion.mpr ⟨j', ?_⟩
    have h1 : V_b[j'.val]'j'.isLt = wL j (z_cut j) := by
      simp only [V_b, j', List.getElem_ofFn]
    have h2 : V_b[(j'.val + 1) % V_b.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j'.isLt)) =
        wL jn (z_cut jn) := by
      simp only [V_b, j', jn, List.length_ofFn, List.getElem_ofFn]
    rwa [h1, h2]

  
  let ear_w := ear_idx.map (castTriIdx (le_of_eq (List.length_map _)))
  have hPairClear : ∀ e ∈ ear_w, ∀ t ∈ K,
      ∃ δ_p : ℝ, 0 < δ_p ∧ ∀ δ ∈ Set.Ioo (0 : ℝ) δ_p,
        ∀ (z_cut : Fin W_γ.length → ℝ),
          (∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt = Q → z_cut k = Q 2) →
          ((∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q → z_cut k ∈ Set.Ioo (Q 2 - δ) (Q 2)) ∨
           (∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q → z_cut k ∈ Set.Ioo (Q 2) (Q 2 + δ))) →
          surfTriHull (wL e.1 (z_cut e.1), wL e.2.1 (z_cut e.2.1), wL e.2.2 (z_cut e.2.2)) ∩
            surfTriHull t ⊆
            plEdgeUnion (List.ofFn (fun k : Fin W_γ.length => wL k (z_cut k))) := by
    intro e he t htK
    rcases List.mem_map.mp he with ⟨t_ear, ht_ear, rfl⟩
    let i₁ : Fin W_γ.length := (castTriIdx (le_of_eq (List.length_map _)) t_ear).1
    let i₂ : Fin W_γ.length := (castTriIdx (le_of_eq (List.length_map _)) t_ear).2.1
    let i₃ : Fin W_γ.length := (castTriIdx (le_of_eq (List.length_map _)) t_ear).2.2
    have hEvalEq : eval2DTri P t_ear =
        (projXY (W_γ[i₁.val]'i₁.isLt),
         projXY (W_γ[i₂.val]'i₂.isLt),
         projXY (W_γ[i₃.val]'i₃.isLt)) :=
      Prod.ext (List.getElem_map _) (Prod.ext (List.getElem_map _) (List.getElem_map _))
    have hEval1 : P[t_ear.1.val]'t_ear.1.isLt = projXY (W_γ[i₁.val]'i₁.isLt) :=
      congrArg Prod.fst hEvalEq
    have hEval2 : P[t_ear.2.1.val]'t_ear.2.1.isLt = projXY (W_γ[i₂.val]'i₂.isLt) :=
      congrArg (fun p => p.2.1) hEvalEq
    have hEval3 : P[t_ear.2.2.val]'t_ear.2.2.isLt = projXY (W_γ[i₃.val]'i₃.isLt) :=
      congrArg (fun p => p.2.2) hEvalEq
    have hdet_pos : 0 < det2D (projXY (W_γ[i₂.val]'i₂.isLt) - projXY (W_γ[i₁.val]'i₁.isLt))
        (projXY (W_γ[i₃.val]'i₃.isLt) - projXY (W_γ[i₁.val]'i₁.isLt)) := by
      have hpos := hEar.2.2.1.2.1 (eval2DTri P t_ear) (List.mem_map_of_mem ht_ear)
      rwa [hEvalEq] at hpos
    have hdet_ne : det2D (projXY (W_γ[i₂.val]'i₂.isLt) - projXY (W_γ[i₁.val]'i₁.isLt))
        (projXY (W_γ[i₃.val]'i₃.isLt) - projXY (W_γ[i₁.val]'i₁.isLt)) ≠ 0 :=
      ne_of_gt hdet_pos
    have hi12 : i₁ ≠ i₂ := by
      intro hEq; apply hdet_ne; rw [hEq]
      dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
    have hi13 : i₁ ≠ i₃ := by
      intro hEq; apply hdet_ne; rw [hEq]
      dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
    have hi23 : i₂ ≠ i₃ := by
      intro hEq; apply hdet_ne; rw [hEq]
      dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring

    let Δ₀ : Set R3 := convexHull ℝ
      ({W_γ[i₁.val]'i₁.isLt, W_γ[i₂.val]'i₂.isLt, W_γ[i₃.val]'i₃.isLt} : Set R3)
    have hΔ₀_eq : Δ₀ = embedXYAtZ (Q 2) '' triHull2D (eval2DTri P t_ear) := by
      rw [hEvalEq]
      exact (hEmbedTri _ _ _ (hW_verts i₁).1 (hW_verts i₂).1 (hW_verts i₃).1).symm

    
    have hPinchAtA : ∀ (a b c : Fin W_γ.length),
        IsPerm3 (i₁, i₂, i₃) (a, b, c) →
        W_γ[a.val]'a.isLt = Q →
        Q ∈ surfTriVerts t →
        surfTriHull t ∩ Δ₀ ⊆ {Q} →
        ∃ δ_p : ℝ, 0 < δ_p ∧ ∀ δ ∈ Set.Ioo (0 : ℝ) δ_p,
          ∀ (z_cut : Fin W_γ.length → ℝ),
            (∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt = Q → z_cut k = Q 2) →
            ((∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q → z_cut k ∈ Set.Ioo (Q 2 - δ) (Q 2)) ∨
             (∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q → z_cut k ∈ Set.Ioo (Q 2) (Q 2 + δ))) →
            surfTriHull (wL i₁ (z_cut i₁), wL i₂ (z_cut i₂), wL i₃ (z_cut i₃)) ∩
              surfTriHull t ⊆
              plEdgeUnion (List.ofFn (fun k : Fin W_γ.length => wL k (z_cut k))) := by
      intro a b c hPerm haQ hQt hInterQ
      obtain ⟨u₁, u₂, hVerts_t⟩ : ∃ u₁ u₂ : R3, surfTriVerts t = {Q, u₁, u₂} := by
        rcases hQt with hQ1 | hQ2 | hQ3
        · exact ⟨t.2.1, t.2.2, by dsimp only [surfTriVerts]; rw [← hQ1]⟩
        · exact ⟨t.1, t.2.2, by dsimp only [surfTriVerts]; rw [← hQ2, Set.insert_comm t.1 Q]⟩
        · exact ⟨t.1, t.2.1, by
            dsimp only [surfTriVerts]
            rw [← hQ3, Set.pair_comm t.2.1 Q, Set.insert_comm t.1 Q]⟩
      have hNonCol_t : ¬ Collinear ℝ ({Q, u₁, u₂} : Set R3) := hVerts_t ▸ hConfK.2.1 t htK
      have hu₁_mem : u₁ ∈ surfTriVerts t := by rw [hVerts_t]; exact Or.inr (Or.inl rfl)
      have hu₂_mem : u₂ ∈ surfTriVerts t := by rw [hVerts_t]; exact Or.inr (Or.inr rfl)
      have hu₁_ne : u₁ ≠ Q := by
        intro hEq; apply hNonCol_t
        have hSet : ({Q, u₁, u₂} : Set R3) = {Q, u₂} := by rw [hEq, Set.insert_idem]
        rw [hSet]; exact collinear_pair ℝ Q u₂
      have hu₂_ne : u₂ ≠ Q := by
        intro hEq; apply hNonCol_t
        have hSet : ({Q, u₁, u₂} : Set R3) = {Q, u₁} := by
          rw [hEq, Set.pair_comm u₁ Q, Set.insert_idem]
        rw [hSet]; exact collinear_pair ℝ Q u₁
      have hu₁_z : u₁ 2 ≠ Q 2 := hVertZNe t htK u₁ hu₁_mem hu₁_ne
      have hu₂_z : u₂ 2 ≠ Q 2 := hVertZNe t htK u₂ hu₂_mem hu₂_ne
      have hdet_abc : det2D (projXY (W_γ[b.val]'b.isLt) - projXY Q)
          (projXY (W_γ[c.val]'c.isLt) - projXY Q) ≠ 0 := by
        rw [← haQ]
        exact hPermDet (hPermMap (fun k : Fin W_γ.length => projXY (W_γ[k.val]'k.isLt)) hPerm) hdet_ne
      have hb_ne_Q : W_γ[b.val]'b.isLt ≠ Q := by
        intro hEq; apply hdet_abc; rw [hEq]
        dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
      have hc_ne_Q : W_γ[c.val]'c.isLt ≠ Q := by
        intro hEq; apply hdet_abc; rw [hEq]
        dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
      obtain ⟨_, _, hblo_lt, hbhi_gt, hb_open, _⟩ := hStrad_u b hb_ne_Q
      obtain ⟨_, _, hclo_lt, hchi_gt, hc_open, _⟩ := hStrad_u c hc_ne_Q
      have hHull_t : surfTriHull t = convexHull ℝ ({Q, u₁, u₂} : Set R3) := by
        dsimp only [surfTriHull]; rw [hVerts_t]
      have hImg_abc : embedXYAtZ (Q 2) ''
          triHull2D (projXY Q, projXY (W_γ[b.val]'b.isLt), projXY (W_γ[c.val]'c.isLt)) = Δ₀ := by
        rw [hEmbedTri Q _ _ rfl (hW_verts b).1 (hW_verts c).1]
        dsimp only [Δ₀]
        rw [← haQ, hPermSet (fun k : Fin W_γ.length => W_γ[k.val]'k.isLt) hPerm]
      have hHypInter : convexHull ℝ ({Q, u₁, u₂} : Set R3) ∩
          (embedXYAtZ (Q 2) ''
            triHull2D (projXY Q, projXY (W_γ[b.val]'b.isLt), projXY (W_γ[c.val]'c.isLt))) ⊆ {Q} := by
        rwa [← hHull_t, hImg_abc]
      obtain ⟨δ_q, hδ_q_pos, hClr_q⟩ :=
        pinched_q_vertex_ear_tri_clearance Q u₁ u₂
          (W_γ[b.val]'b.isLt) (u_lo b) (u_hi b)
          (W_γ[c.val]'c.isLt) (u_lo c) (u_hi c)
          hNonCol_t hu₁_z hu₂_z hb_ne_Q hc_ne_Q
          (hW_verts b).1 (hW_verts c).1
          hblo_lt hbhi_gt hb_open hclo_lt hchi_gt hc_open
          hdet_abc hHypInter
      refine ⟨δ_q, hδ_q_pos, ?_⟩
      intro δ hδ z_cut _ hz_sign
      have hz_bc : (z_cut b ∈ Set.Ioo (Q 2 - δ) (Q 2) ∧ z_cut c ∈ Set.Ioo (Q 2 - δ) (Q 2)) ∨
          (z_cut b ∈ Set.Ioo (Q 2) (Q 2 + δ) ∧ z_cut c ∈ Set.Ioo (Q 2) (Q 2 + δ)) := by
        rcases hz_sign with hlo | hhi
        · exact Or.inl ⟨hlo b hb_ne_Q, hlo c hc_ne_Q⟩
        · exact Or.inr ⟨hhi b hb_ne_Q, hhi c hc_ne_Q⟩
      have hwL_a : wL a (z_cut a) = Q := by
        dsimp only [wL, wLiftAtZ]
        rw [if_pos (hDecTrue _ haQ)]
      have hCapEq : surfTriHull (wL i₁ (z_cut i₁), wL i₂ (z_cut i₂), wL i₃ (z_cut i₃)) =
          convexHull ℝ ({Q,
            linePtZ Q (W_γ[b.val]'b.isLt) (u_lo b) (u_hi b) (z_cut b),
            linePtZ Q (W_γ[c.val]'c.isLt) (u_lo c) (u_hi c) (z_cut c)} : Set R3) := by
        dsimp only [surfTriHull, surfTriVerts]
        rw [← hPermSet (fun k : Fin W_γ.length => wL k (z_cut k)) hPerm, hwL_a]
        rfl
      intro x hx
      rw [hCapEq, hHull_t] at hx
      have hxQ : x = Q := Set.mem_singleton_iff.mp (hClr_q δ hδ (z_cut b) (z_cut c) hz_bc hx)
      rw [hxQ, ← hwL_a]
      exact hMemVbdryVert z_cut a

    
    by_cases htNS : t ∈ nonSliceTris K W_γ
    · 
      have ht_ns_prop := hOfDecTrue (List.mem_filter.mp htNS).2
      have hSubQ : surfTriHull t ∩ Δ₀ ⊆ {Q} := by
        rintro x ⟨hxt, hxΔ⟩
        rw [hΔ₀_eq] at hxΔ
        rcases hxΔ with ⟨q, hq_tri, rfl⟩
        have hq_D : q ∈ ⋃ tr ∈ ear_idx.map (eval2DTri P), triHull2D tr :=
          Set.mem_iUnion₂.mpr ⟨eval2DTri P t_ear, List.mem_map_of_mem ht_ear, hq_tri⟩
        have hq_edge : q ∈ polyEdgeSet2D P := by
          by_contra hq_ne
          have hw1 : wRay P q = 1 := ((hEar.2.1.2.2.2.2.1 q hq_ne).1.mp hq_D)
          exact hInner q hq_ne hw1 (Set.mem_iUnion₂.mpr ⟨t, htK, hxt⟩)
        exact hW_nonSlice t htK ht_ns_prop ⟨hxt, hEmbedPolyEdge q hq_edge⟩
      by_cases hQ_in : Q ∈ surfTriHull t ∩ Δ₀
      · have hQt_vert : Q ∈ surfTriVerts t := hQ_verts t htK hQ_in.1
        have hQ_in_img : embedXYAtZ (Q 2) (projXY Q) ∈ embedXYAtZ (Q 2) '' triHull2D (eval2DTri P t_ear) := by
          rw [hEmbedProj Q rfl, ← hΔ₀_eq]
          exact hQ_in.2
        have hqQ_tri : projXY Q ∈ triHull2D (eval2DTri P t_ear) := by
          rcases hQ_in_img with ⟨q, hq, hEq⟩
          rwa [← hEmbedInj hEq]
        have hqQ_D : projXY Q ∈ ⋃ tr ∈ ear_idx.map (eval2DTri P), triHull2D tr :=
          Set.mem_iUnion₂.mpr ⟨eval2DTri P t_ear, List.mem_map_of_mem ht_ear, hqQ_tri⟩
        have hqQ_edge : projXY Q ∈ polyEdgeSet2D P := by
          by_contra hq_ne
          have hw1 : wRay P (projXY Q) = 1 := ((hEar.2.1.2.2.2.2.1 (projXY Q) hq_ne).1.mp hqQ_D)
          have hQ_carr : embedXYAtZ (Q 2) (projXY Q) ∈ surfCarrier K := by
            rw [hEmbedProj Q rfl]
            exact Set.mem_iUnion₂.mpr ⟨t, htK, hQ_in.1⟩
          exact hInner (projXY Q) hq_ne hw1 hQ_carr
        have hQ_pl : Q ∈ plEdgeUnion W_γ := by
          rw [← hEmbedProj Q rfl]
          exact hEmbedPolyEdge (projXY Q) hqQ_edge
        have hW0_some : W_γ[0]? = some Q := hQ_root hQ_pl
        let k₀ : Fin W_γ.length := ⟨0, h0_lt_W⟩
        have hk₀_Q : W_γ[k₀.val]'k₀.isLt = Q :=
          Option.some.inj ((List.getElem?_eq_getElem h0_lt_W).symm.trans hW0_some)
        have hP0_Q : P[(toP k₀).val]'(toP k₀).isLt = projXY Q := by
          rw [hP_get k₀, hk₀_Q]
        have hk₀_mem := hVertInEar (toP k₀) t_ear ht_ear (hP0_Q.symm ▸ hqQ_tri)
        rcases hk₀_mem with h1 | h2 | h3
        · have hk1 : k₀ = i₁ := Fin.ext (congrArg (Fin.val : Fin P.length → ℕ) h1)
          exact hPinchAtA i₁ i₂ i₃ (Or.inl rfl) (hk1 ▸ hk₀_Q) hQt_vert hSubQ
        · have hk2 : k₀ = i₂ := Fin.ext (congrArg (Fin.val : Fin P.length → ℕ) h2)
          exact hPinchAtA i₂ i₃ i₁ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (hk2 ▸ hk₀_Q) hQt_vert hSubQ
        · have hk3 : k₀ = i₃ := Fin.ext (congrArg (Fin.val : Fin P.length → ℕ) h3)
          exact hPinchAtA i₃ i₁ i₂ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (hk3 ▸ hk₀_Q) hQt_vert hSubQ
      · have hDisj0 : Δ₀ ∩ surfTriHull t = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          rintro x ⟨hxΔ, hxt⟩
          have hxQ : x = Q := Set.mem_singleton_iff.mp (hSubQ ⟨hxt, hxΔ⟩)
          exact hQ_in (hxQ ▸ ⟨hxt, hxΔ⟩)
        obtain ⟨δ_d, hδ_d_pos, hClr_d⟩ := hDisjointClear i₁ i₂ i₃ t hDisj0
        refine ⟨δ_d, hδ_d_pos, ?_⟩
        intro δ hδ z_cut hz_root hz_sign x hx
        rw [hClr_d δ hδ z_cut (hZCutAllLt hδ.1 hz_root hz_sign)] at hx
        exact False.elim hx

    · 
      have hNotAll : ¬ ∀ k : Fin W_γ.length,
          let next := (k.val + 1) % W_γ.length
          have hn : next < W_γ.length := Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
          ¬ (segment ℝ (W_γ[k.val]'k.isLt) (W_γ[next]'hn) ⊆ surfTriHull t) := by
        intro hAll
        exact htNS (List.mem_filter.mpr ⟨htK, hDecTrue _ hAll⟩)
      obtain ⟨j, hj_nn⟩ := Classical.not_forall.mp hNotAll
      let jn : Fin W_γ.length := ⟨(j.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
      have hj_seg : segment ℝ (W_γ[j.val]'j.isLt) (W_γ[jn.val]'jn.isLt) ⊆ surfTriHull t :=
        not_not.mp hj_nn
      obtain ⟨τ_j, _, hτ_uniq, hτ_slice, hτ_lo_l, hτ_hi_l, _⟩ := hW_strad j
      have ht_eq_τ : t = τ_j := hτ_uniq t htK hj_seg
      rw [← ht_eq_τ] at hτ_slice hτ_lo_l hτ_hi_l
      have ht_lo : ∃ u ∈ surfTriVerts t, u 2 < Q 2 := by
        rcases hτ_lo_l with ⟨u, hu_l, hu_lt⟩
        simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hu_l
        exact ⟨u, hu_l, hu_lt⟩
      have ht_hi : ∃ w ∈ surfTriVerts t, Q 2 < w 2 := by
        rcases hτ_hi_l with ⟨w, hw_l, hw_gt⟩
        simp only [surfTriVertList, List.mem_cons, List.not_mem_nil, or_false] at hw_l
        exact ⟨w, hw_l, hw_gt⟩
      let jP : Fin P.length := toP j
      let jnP : Fin P.length := ⟨(jP.val + 1) % P.length, Nat.mod_lt _ (Nat.zero_lt_of_lt jP.isLt)⟩
      have hjnP_eq : jnP = toP jn := Fin.ext (by dsimp only [jnP, jP, toP, jn]; rw [hPW_len])
      have hP_jnP : P[(jP.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt jP.isLt)) =
          projXY (W_γ[jn.val]'jn.isLt) := by
        change P[jnP.val]'jnP.isLt = projXY (W_γ[jn.val]'jn.isLt)
        rw [hjnP_eq]
        exact hP_get jn
      have hj_ne_jn : j ≠ jn := by
        intro hEq
        have hEqP : P[jP.val]'jP.isLt = P[jnP.val]'jnP.isLt := by
          rw [hjnP_eq, hP_get, hP_get, hEq]
        exact hSimpP.2.1 jP hEqP

      
      have hInter0_eq : Δ₀ ∩ surfTriHull t =
          convexHull ℝ ((fun k : Fin W_γ.length => W_γ[k.val]'k.isLt) ''
            (({i₁, i₂, i₃} : Set (Fin W_γ.length)) ∩ {j, jn})) := by
        have hSubZ : Δ₀ ⊆ {y : R3 | y 2 = Q 2} := by
          rw [hΔ₀_eq]
          rintro _ ⟨q, _, rfl⟩
          exact hEmbedZ q
        have hStep1 : Δ₀ ∩ surfTriHull t = Δ₀ ∩ segment ℝ (W_γ[j.val]'j.isLt) (W_γ[jn.val]'jn.isLt) := by
          rw [← hτ_slice]
          ext x
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2, hSubZ h1⟩, fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩⟩
        have hSegImg : segment ℝ (W_γ[j.val]'j.isLt) (W_γ[jn.val]'jn.isLt) =
            embedXYAtZ (Q 2) '' segment ℝ (P[jP.val]'jP.isLt) (P[jnP.val]'jnP.isLt) := by
          rw [hEmbedSeg, hjnP_eq, hP_get, hP_get,
              hEmbedProj _ (hW_verts j).1, hEmbedProj _ (hW_verts jn).1]
        rw [hStep1, hΔ₀_eq, hSegImg, ← Set.image_inter hEmbedInj, hEarSeg jP t_ear ht_ear, hEmbedHull]
        congr 1
        ext x
        simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨p, ⟨hp_e, hp_j⟩, rfl⟩
          have he_idx : ∃ a : Fin W_γ.length, (a = i₁ ∨ a = i₂ ∨ a = i₃) ∧ p = projXY (W_γ[a.val]'a.isLt) := by
            rcases hp_e with hp1 | hp2 | hp3
            · exact ⟨i₁, Or.inl rfl, hp1.trans hEval1⟩
            · exact ⟨i₂, Or.inr (Or.inl rfl), hp2.trans hEval2⟩
            · exact ⟨i₃, Or.inr (Or.inr rfl), hp3.trans hEval3⟩
          have hj_idx : ∃ b : Fin W_γ.length, (b = j ∨ b = jn) ∧ p = projXY (W_γ[b.val]'b.isLt) := by
            rcases hp_j with hp1 | hp2
            · exact ⟨j, Or.inl rfl, by rw [hp1, hP_get j]⟩
            · exact ⟨jn, Or.inr rfl, hp2.trans hP_jnP⟩
          rcases he_idx with ⟨a, ha_mem, hp_a⟩
          rcases hj_idx with ⟨b, hb_mem, hp_b⟩
          have hab : a = b := hW_inj a b (hp_a.symm.trans hp_b)
          exact ⟨a, ⟨ha_mem, hab ▸ hb_mem⟩, by rw [hp_a, hEmbedProj _ (hW_verts a).1]⟩
        · rintro ⟨a, ⟨ha_e, ha_j⟩, rfl⟩
          refine ⟨projXY (W_γ[a.val]'a.isLt), ⟨?_, ?_⟩, hEmbedProj _ (hW_verts a).1⟩
          · rcases ha_e with ha1 | ha2 | ha3
            · left; rw [ha1]; exact hEval1.symm
            · right; left; rw [ha2]; exact hEval2.symm
            · right; right; rw [ha3]; exact hEval3.symm
          · rcases ha_j with haj | hajn
            · left; rw [haj]; exact (hP_get j).symm
            · right; rw [hajn]; exact hP_jnP.symm

      
      have hTwoHits : ∀ (a b c : Fin W_γ.length),
          IsPerm3 (i₁, i₂, i₃) (a, b, c) →
          a ≠ b →
          a ∈ ({j, jn} : Set (Fin W_γ.length)) →
          b ∈ ({j, jn} : Set (Fin W_γ.length)) →
          ∃ δ_p : ℝ, 0 < δ_p ∧ ∀ δ ∈ Set.Ioo (0 : ℝ) δ_p,
            ∀ (z_cut : Fin W_γ.length → ℝ),
              (∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt = Q → z_cut k = Q 2) →
              ((∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q → z_cut k ∈ Set.Ioo (Q 2 - δ) (Q 2)) ∨
               (∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q → z_cut k ∈ Set.Ioo (Q 2) (Q 2 + δ))) →
              surfTriHull (wL i₁ (z_cut i₁), wL i₂ (z_cut i₂), wL i₃ (z_cut i₃)) ∩
                surfTriHull t ⊆
                plEdgeUnion (List.ofFn (fun k : Fin W_γ.length => wL k (z_cut k))) := by
        intro a b c hPerm hab ha hb
        have hab_cases : (a = j ∧ b = jn) ∨ (a = jn ∧ b = j) := by
          rcases ha with ha' | ha' <;> rcases hb with hb' | hb'
          · exact absurd (ha'.trans hb'.symm) hab
          · exact Or.inl ⟨ha', hb'⟩
          · exact Or.inr ⟨ha', hb'⟩
          · exact absurd (ha'.trans hb'.symm) hab
        have hSegW : segment ℝ (W_γ[j.val]'j.isLt) (W_γ[jn.val]'jn.isLt) =
            segment ℝ (W_γ[a.val]'a.isLt) (W_γ[b.val]'b.isLt) := by
          rcases hab_cases with ⟨haj, hbjn⟩ | ⟨hajn, hbj⟩
          · rw [haj, hbjn]
          · rw [hajn, hbj]; exact segment_symm ℝ _ _
        have hSlice_ab : surfTriHull t ∩ {y : R3 | y 2 = Q 2} =
            segment ℝ (W_γ[a.val]'a.isLt) (W_γ[b.val]'b.isLt) := hτ_slice.trans hSegW
        have hWa_hull : W_γ[a.val]'a.isLt ∈ surfTriHull t :=
          hj_seg (hSegW.symm ▸ left_mem_segment ℝ _ _)
        have hWb_hull : W_γ[b.val]'b.isLt ∈ surfTriHull t :=
          hj_seg (hSegW.symm ▸ right_mem_segment ℝ _ _)
        have ha_Q : W_γ[a.val]'a.isLt = Q → Q ∈ surfTriVerts t :=
          fun hEq => hQ_verts t htK (hEq ▸ hWa_hull)
        have ha_ne : W_γ[a.val]'a.isLt ≠ Q →
            (u_lo a) 2 < Q 2 ∧ Q 2 < (u_hi a) 2 ∧
            W_γ[a.val]'a.isLt ∈ openSegment ℝ (u_lo a) (u_hi a) ∧
            u_lo a ∈ surfTriVerts t ∧ u_hi a ∈ surfTriVerts t := by
          intro hne
          obtain ⟨_, _, h1, h2, h3, h4⟩ := hStrad_u a hne
          have hvt := (h4 t htK).mp hWa_hull
          exact ⟨h1, h2, h3, hvt.1, hvt.2⟩
        have hb_Q : W_γ[b.val]'b.isLt = Q → Q ∈ surfTriVerts t :=
          fun hEq => hQ_verts t htK (hEq ▸ hWb_hull)
        have hb_ne : W_γ[b.val]'b.isLt ≠ Q →
            (u_lo b) 2 < Q 2 ∧ Q 2 < (u_hi b) 2 ∧
            W_γ[b.val]'b.isLt ∈ openSegment ℝ (u_lo b) (u_hi b) ∧
            u_lo b ∈ surfTriVerts t ∧ u_hi b ∈ surfTriVerts t := by
          intro hne
          obtain ⟨_, _, h1, h2, h3, h4⟩ := hStrad_u b hne
          have hvt := (h4 t htK).mp hWb_hull
          exact ⟨h1, h2, h3, hvt.1, hvt.2⟩
        have hc_ne : W_γ[c.val]'c.isLt ≠ Q →
            (u_lo c) 2 < Q 2 ∧ Q 2 < (u_hi c) 2 ∧
            W_γ[c.val]'c.isLt ∈ openSegment ℝ (u_lo c) (u_hi c) := by
          intro hne
          obtain ⟨_, _, h1, h2, h3, _⟩ := hStrad_u c hne
          exact ⟨h1, h2, h3⟩
        have hdet_abc : det2D (projXY (W_γ[b.val]'b.isLt) - projXY (W_γ[a.val]'a.isLt))
            (projXY (W_γ[c.val]'c.isLt) - projXY (W_γ[a.val]'a.isLt)) ≠ 0 :=
          hPermDet (hPermMap (fun k : Fin W_γ.length => projXY (W_γ[k.val]'k.isLt)) hPerm) hdet_ne
        obtain ⟨δ_e, hδ_e_pos, hClr_e⟩ :=
          hStradEdgeClr Q t
            (W_γ[a.val]'a.isLt) (u_lo a) (u_hi a)
            (W_γ[b.val]'b.isLt) (u_lo b) (u_hi b)
            (W_γ[c.val]'c.isLt) (u_lo c) (u_hi c)
            (hConfK.2.1 t htK) ht_lo ht_hi
            (hW_verts a).1 (hW_verts b).1 (hW_verts c).1
            hSlice_ab ha_Q ha_ne hb_Q hb_ne hc_ne hdet_abc
        refine ⟨δ_e, hδ_e_pos, ?_⟩
        intro δ ⟨hδ_pos, hδ_lt⟩ z_cut hz_root hz_sign x hx
        have hz_all := fun k => lt_trans (hZCutAllLt hδ_pos hz_root hz_sign k) hδ_lt
        have hCapEq : surfTriHull (wL i₁ (z_cut i₁), wL i₂ (z_cut i₂), wL i₃ (z_cut i₃)) =
            convexHull ℝ ({linePtZ Q (W_γ[a.val]'a.isLt) (u_lo a) (u_hi a) (z_cut a),
              linePtZ Q (W_γ[b.val]'b.isLt) (u_lo b) (u_hi b) (z_cut b),
              linePtZ Q (W_γ[c.val]'c.isLt) (u_lo c) (u_hi c) (z_cut c)} : Set R3) := by
          dsimp only [surfTriHull, surfTriVerts]
          rw [← hPermSet (fun k : Fin W_γ.length => wL k (z_cut k)) hPerm]
          rfl
        rw [hCapEq] at hx
        have hx_seg := hClr_e (z_cut a) (z_cut b) (z_cut c)
          (hz_root a) (hz_root b) (hz_root c) (hz_all a) (hz_all b) (hz_all c) hx
        change x ∈ segment ℝ (wL a (z_cut a)) (wL b (z_cut b)) at hx_seg
        have hSegL : segment ℝ (wL a (z_cut a)) (wL b (z_cut b)) =
            segment ℝ (wL j (z_cut j)) (wL jn (z_cut jn)) := by
          rcases hab_cases with ⟨haj, hbjn⟩ | ⟨hajn, hbj⟩
          · rw [haj, hbjn]
          · rw [hajn, hbj]; exact segment_symm ℝ _ _
        exact hMemVbdrySeg z_cut j (hSegL ▸ hx_seg)

      
      have hOneHit : ∀ (a b c : Fin W_γ.length),
          IsPerm3 (i₁, i₂, i₃) (a, b, c) →
          a ∈ ({j, jn} : Set (Fin W_γ.length)) →
          b ∉ ({j, jn} : Set (Fin W_γ.length)) →
          c ∉ ({j, jn} : Set (Fin W_γ.length)) →
          ∃ δ_p : ℝ, 0 < δ_p ∧ ∀ δ ∈ Set.Ioo (0 : ℝ) δ_p,
            ∀ (z_cut : Fin W_γ.length → ℝ),
              (∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt = Q → z_cut k = Q 2) →
              ((∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q → z_cut k ∈ Set.Ioo (Q 2 - δ) (Q 2)) ∨
               (∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q → z_cut k ∈ Set.Ioo (Q 2) (Q 2 + δ))) →
              surfTriHull (wL i₁ (z_cut i₁), wL i₂ (z_cut i₂), wL i₃ (z_cut i₃)) ∩
                surfTriHull t ⊆
                plEdgeUnion (List.ofFn (fun k : Fin W_γ.length => wL k (z_cut k))) := by
        intro a b c hPerm ha hb hc
        have hS_single : (({i₁, i₂, i₃} : Set (Fin W_γ.length)) ∩ {j, jn}) = {a} := by
          have hPermIdx : ({a, b, c} : Set (Fin W_γ.length)) = {i₁, i₂, i₃} :=
            hPermSet id hPerm
          rw [← hPermIdx]
          ext k
          simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨hk_abc, hkj⟩
            rcases hk_abc with hka | hkb | hkc
            · exact hka
            · exact absurd (hkb ▸ hkj) hb
            · exact absurd (hkc ▸ hkj) hc
          · intro hka
            rw [hka]
            exact ⟨Or.inl rfl, ha⟩
        have hInter_a : Δ₀ ∩ surfTriHull t = {W_γ[a.val]'a.isLt} := by
          rw [hInter0_eq, hS_single, Set.image_singleton, convexHull_singleton]
        by_cases haQ : W_γ[a.val]'a.isLt = Q
        · have hQ_in_t : Q ∈ surfTriHull t := by
            have hMem : Q ∈ Δ₀ ∩ surfTriHull t := by rw [hInter_a, haQ]; rfl
            exact hMem.2
          have hSubQ : surfTriHull t ∩ Δ₀ ⊆ {Q} := by
            rw [Set.inter_comm, hInter_a, haQ]
          exact hPinchAtA a b c hPerm haQ (hQ_verts t htK hQ_in_t) hSubQ
        · let o : Fin W_γ.length := if a = j then jn else j
          have hao_cases : (a = j ∧ o = jn) ∨ (a = jn ∧ o = j) := by
            rcases ha with haj | hajn
            · exact Or.inl ⟨haj, by dsimp only [o]; rw [if_pos haj]⟩
            · exact Or.inr ⟨hajn, by dsimp only [o]; rw [if_neg (by rw [hajn]; exact hj_ne_jn.symm)]⟩
          have ho_ne_a : o ≠ a := by
            rcases hao_cases with ⟨haj, hojn⟩ | ⟨hajn, hoj⟩
            · rw [haj, hojn]; exact hj_ne_jn.symm
            · rw [hajn, hoj]; exact hj_ne_jn
          have hWo_ne_Wa : W_γ[o.val]'o.isLt ≠ W_γ[a.val]'a.isLt :=
            fun hEq => ho_ne_a (hW_inj o a (congrArg projXY hEq))
          have hSegW_ao : segment ℝ (W_γ[a.val]'a.isLt) (W_γ[o.val]'o.isLt) =
              segment ℝ (W_γ[j.val]'j.isLt) (W_γ[jn.val]'jn.isLt) := by
            rcases hao_cases with ⟨haj, hojn⟩ | ⟨hajn, hoj⟩
            · rw [haj, hojn]
            · rw [hajn, hoj]; exact segment_symm ℝ _ _
          have hWa_hull : W_γ[a.val]'a.isLt ∈ surfTriHull t :=
            hj_seg (hSegW_ao ▸ left_mem_segment ℝ _ _)
          have hWo_hull : W_γ[o.val]'o.isLt ∈ surfTriHull t :=
            hj_seg (hSegW_ao ▸ right_mem_segment ℝ _ _)
          obtain ⟨_, _, halo_lt, hahi_gt, ha_open, ha_iff⟩ := hStrad_u a haQ
          obtain ⟨halo_vt, hahi_vt⟩ := (ha_iff t htK).mp hWa_hull
          have hb_ne : W_γ[b.val]'b.isLt ≠ Q →
              (u_lo b) 2 < Q 2 ∧ Q 2 < (u_hi b) 2 ∧
              W_γ[b.val]'b.isLt ∈ openSegment ℝ (u_lo b) (u_hi b) := by
            intro hne; obtain ⟨_, _, h1, h2, h3, _⟩ := hStrad_u b hne; exact ⟨h1, h2, h3⟩
          have hc_ne : W_γ[c.val]'c.isLt ≠ Q →
              (u_lo c) 2 < Q 2 ∧ Q 2 < (u_hi c) 2 ∧
              W_γ[c.val]'c.isLt ∈ openSegment ℝ (u_lo c) (u_hi c) := by
            intro hne; obtain ⟨_, _, h1, h2, h3, _⟩ := hStrad_u c hne; exact ⟨h1, h2, h3⟩
          have hdet_abc : det2D (projXY (W_γ[b.val]'b.isLt) - projXY (W_γ[a.val]'a.isLt))
              (projXY (W_γ[c.val]'c.isLt) - projXY (W_γ[a.val]'a.isLt)) ≠ 0 :=
            hPermDet (hPermMap (fun k : Fin W_γ.length => projXY (W_γ[k.val]'k.isLt)) hPerm) hdet_ne
          have h2D_inter : triHull2D (projXY (W_γ[a.val]'a.isLt),
                projXY (W_γ[b.val]'b.isLt), projXY (W_γ[c.val]'c.isLt)) ∩
              segment ℝ (projXY (W_γ[a.val]'a.isLt)) (projXY (W_γ[o.val]'o.isLt)) ⊆
              {projXY (W_γ[a.val]'a.isLt)} := by
            rintro q ⟨hq_tri, hq_seg⟩
            have hx_Δ : embedXYAtZ (Q 2) q ∈ Δ₀ := by
              have hImg := Set.mem_image_of_mem (embedXYAtZ (Q 2)) hq_tri
              rw [hEmbedTri _ _ _ (hW_verts a).1 (hW_verts b).1 (hW_verts c).1] at hImg
              dsimp only [Δ₀]
              rwa [← hPermSet (fun k : Fin W_γ.length => W_γ[k.val]'k.isLt) hPerm]
            have hx_t : embedXYAtZ (Q 2) q ∈ surfTriHull t := by
              have hImg := Set.mem_image_of_mem (embedXYAtZ (Q 2)) hq_seg
              rw [hEmbedSeg, hEmbedProj _ (hW_verts a).1, hEmbedProj _ (hW_verts o).1, hSegW_ao] at hImg
              exact hj_seg hImg
            have hx_eq : embedXYAtZ (Q 2) q = W_γ[a.val]'a.isLt :=
              Set.mem_singleton_iff.mp (hInter_a ▸ ⟨hx_Δ, hx_t⟩)
            rw [Set.mem_singleton_iff, ← hProjEmbed q, hx_eq]
          obtain ⟨δ_v, hδ_v_pos, hClr_v⟩ :=
            hStradVertClr Q t
              (W_γ[a.val]'a.isLt) (u_lo a) (u_hi a)
              (W_γ[o.val]'o.isLt)
              (W_γ[b.val]'b.isLt) (u_lo b) (u_hi b)
              (W_γ[c.val]'c.isLt) (u_lo c) (u_hi c)
              (hConfK.2.1 t htK) haQ hWo_ne_Wa
              (hW_verts a).1 (hW_verts o).1 (hW_verts b).1 (hW_verts c).1
              halo_lt hahi_gt ha_open halo_vt hahi_vt hWo_hull
              hb_ne hc_ne hdet_abc h2D_inter
          refine ⟨δ_v, hδ_v_pos, ?_⟩
          intro δ ⟨hδ_pos, hδ_lt⟩ z_cut hz_root hz_sign x hx
          have hz_all := fun k => lt_trans (hZCutAllLt hδ_pos hz_root hz_sign k) hδ_lt
          have hCapEq : surfTriHull (wL i₁ (z_cut i₁), wL i₂ (z_cut i₂), wL i₃ (z_cut i₃)) =
              convexHull ℝ ({linePtZ Q (W_γ[a.val]'a.isLt) (u_lo a) (u_hi a) (z_cut a),
                linePtZ Q (W_γ[b.val]'b.isLt) (u_lo b) (u_hi b) (z_cut b),
                linePtZ Q (W_γ[c.val]'c.isLt) (u_lo c) (u_hi c) (z_cut c)} : Set R3) := by
            dsimp only [surfTriHull, surfTriVerts]
            rw [← hPermSet (fun k : Fin W_γ.length => wL k (z_cut k)) hPerm]
            rfl
          rw [hCapEq] at hx
          have hx_eq := Set.mem_singleton_iff.mp
            (hClr_v (z_cut a) (z_cut b) (z_cut c)
              (hz_root b) (hz_root c) (hz_all a) (hz_all b) (hz_all c) hx)
          rw [hx_eq]
          exact hMemVbdryVert z_cut a

      
      by_cases h1 : i₁ ∈ ({j, jn} : Set (Fin W_γ.length)) <;>
      by_cases h2 : i₂ ∈ ({j, jn} : Set (Fin W_γ.length)) <;>
      by_cases h3 : i₃ ∈ ({j, jn} : Set (Fin W_γ.length))
      · exfalso
        rcases h1 with h1' | h1' <;> rcases h2 with h2' | h2' <;> rcases h3 with h3' | h3'
        · exact hi12 (h1'.trans h2'.symm)
        · exact hi12 (h1'.trans h2'.symm)
        · exact hi13 (h1'.trans h3'.symm)
        · exact hi23 (h2'.trans h3'.symm)
        · exact hi23 (h2'.trans h3'.symm)
        · exact hi13 (h1'.trans h3'.symm)
        · exact hi12 (h1'.trans h2'.symm)
        · exact hi12 (h1'.trans h2'.symm)
      · exact hTwoHits i₁ i₂ i₃ (Or.inl rfl) hi12 h1 h2
      · exact hTwoHits i₁ i₃ i₂ (Or.inr (Or.inl rfl)) hi13 h1 h3
      · exact hOneHit i₁ i₂ i₃ (Or.inl rfl) h1 h2 h3
      · exact hTwoHits i₂ i₃ i₁ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hi23 h2 h3
      · exact hOneHit i₂ i₃ i₁ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) h2 h3 h1
      · exact hOneHit i₃ i₁ i₂ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) h3 h1 h2
      · have hEmptyS : (({i₁, i₂, i₃} : Set (Fin W_γ.length)) ∩ {j, jn}) = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          rintro k ⟨hk_e, hkj⟩
          rcases hk_e with hk1 | hk2 | hk3
          · exact h1 (hk1 ▸ hkj)
          · exact h2 (hk2 ▸ hkj)
          · exact h3 (hk3 ▸ hkj)
        have hDisj0 : Δ₀ ∩ surfTriHull t = ∅ := by
          rw [hInter0_eq, hEmptyS, Set.image_empty, convexHull_empty]
        obtain ⟨δ_d, hδ_d_pos, hClr_d⟩ := hDisjointClear i₁ i₂ i₃ t hDisj0
        refine ⟨δ_d, hδ_d_pos, ?_⟩
        intro δ hδ z_cut hz_root hz_sign x hx
        rw [hClr_d δ hδ z_cut (hZCutAllLt hδ.1 hz_root hz_sign)] at hx
        exact False.elim hx

  
  let pairs := ear_w.flatMap (fun e => K.map (fun t => (e, t)))
  let δ_of_pair : (Fin W_γ.length × Fin W_γ.length × Fin W_γ.length) × (R3 × R3 × R3) → ℝ :=
    fun p => if hp : p.1 ∈ ear_w ∧ p.2 ∈ K then Classical.choose (hPairClear p.1 hp.1 p.2 hp.2) else 1
  have hδ_pair_pos : ∀ p, 0 < δ_of_pair p := by
    intro p
    dsimp only [δ_of_pair]
    by_cases hp : p.1 ∈ ear_w ∧ p.2 ∈ K
    · rw [dif_pos hp]
      exact (Classical.choose_spec (hPairClear p.1 hp.1 p.2 hp.2)).1
    · rw [dif_neg hp]
      norm_num

  let δ_clr : ℝ := pairs.foldr (fun p acc => min (δ_of_pair p) acc) Δ_vert
  have hFoldProps : ∀ L : List ((Fin W_γ.length × Fin W_γ.length × Fin W_γ.length) × (R3 × R3 × R3)),
      let v := L.foldr (fun p acc => min (δ_of_pair p) acc) Δ_vert
      0 < v ∧ v ≤ Δ_vert ∧ (∀ p ∈ L, v ≤ δ_of_pair p) := by
    intro L
    induction L with
    | nil =>
      exact ⟨hΔ_vert_pos, le_rfl, fun _ hp => False.elim (List.not_mem_nil hp)⟩
    | cons q qs ih =>
      obtain ⟨hpos_qs, hle_vert, hle_mem⟩ := ih
      refine ⟨lt_min (hδ_pair_pos q) hpos_qs, le_trans (min_le_right _ _) hle_vert, ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hps
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (hle_mem p hps)

  obtain ⟨hδ_clr_pos, hδ_clr_vert, hδ_clr_pair⟩ := hFoldProps pairs
  refine ⟨δ_clr, hδ_clr_pos, ?_⟩
  rintro δ ⟨hδ_pos, hδ_lt_clr⟩ z_cut hz_root hz_sign
  dsimp only
  intro hSubCap
  have hδ_lt_vert : δ < Δ_vert := lt_of_lt_of_le hδ_lt_clr hδ_clr_vert
  have hz_lt_vert : ∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q → |z_cut k - Q 2| < Δ_vert :=
    fun k _ => lt_trans (hZCutAllLt hδ_pos hz_root hz_sign k) hδ_lt_vert

  obtain ⟨hSubK, hOut2, hOut3⟩ := hBdryMain z_cut hz_root hz_lt_vert
  refine ⟨?_, hOut2, hOut3⟩
  apply Set.Subset.antisymm
  · rintro x ⟨hxCap, hxK⟩
    simp only [surfCarrier, Set.mem_iUnion, List.mem_map] at hxCap hxK
    rcases hxCap with ⟨_, ⟨e, he_raw, rfl⟩, hx_e⟩
    have he : e ∈ ear_w := List.mem_map.mpr he_raw
    rcases hxK with ⟨t, htK, hx_t⟩
    have hp_mem : (e, t) ∈ pairs :=
      List.mem_flatMap.mpr ⟨e, he, List.mem_map_of_mem htK⟩
    have hle_p : δ_clr ≤ δ_of_pair (e, t) := hδ_clr_pair (e, t) hp_mem
    have hδ_lt_p : δ < Classical.choose (hPairClear e he t htK) := by
      have hEq : δ_of_pair (e, t) = Classical.choose (hPairClear e he t htK) := by
        dsimp only [δ_of_pair]
        exact dif_pos ⟨he, htK⟩
      linarith
    exact (Classical.choose_spec (hPairClear e he t htK)).2 δ ⟨hδ_pos, hδ_lt_p⟩
      z_cut hz_root hz_sign ⟨hx_e, hx_t⟩
  · exact Set.subset_inter hSubCap hSubK


theorem simplex_fan3_subdiv_and_collinear_chain_inter : (∀ (T : R3 × R3 × R3), ¬ Collinear ℝ (surfTriVerts T) →
      (surfTriOpen T).Nonempty ∧
      (∀ T' : R3 × R3 × R3, surfTriVerts T' = surfTriVerts T →
        ¬ Collinear ℝ (surfTriVerts T') ∧
        surfTriHull T' = surfTriHull T ∧
        surfTriEdges T' = surfTriEdges T ∧
        surfTriOpen T' = surfTriOpen T) ∧
      (∀ A : R3 × R3 × R3, surfTriHull A ⊆ surfTriHull T →
        (∀ v ∈ surfTriVerts T, v ∈ surfTriHull A → v ∈ surfTriVerts A) ∧
        (¬ Collinear ℝ (surfTriVerts A) → surfTriOpen A ⊆ surfTriOpen T))) ∧
    (∀ (u w : R3) (S₁ S₂ : Set R3),
      S₁ ⊆ ({u, w} : Set R3) → S₂ ⊆ ({u, w} : Set R3) →
      convexHull ℝ S₁ ∩ convexHull ℝ S₂ = convexHull ℝ (S₁ ∩ S₂)) ∧
    (∀ (u w : R3) (a c : ℝ),
      u ≠ w → 0 < a → a < c → c < 1 →
      let q₀ := u
      let q₁ := (1 - a) • u + a • w
      let q₂ := (1 - c) • u + c • w
      let q₃ := w
      ∀ G₁ G₂ : Set R3,
        (G₁ ⊆ ({q₀, q₁} : Set R3) ∨ G₁ ⊆ ({q₁, q₂} : Set R3) ∨ G₁ ⊆ ({q₂, q₃} : Set R3)) →
        (G₂ ⊆ ({q₀, q₁} : Set R3) ∨ G₂ ⊆ ({q₁, q₂} : Set R3) ∨ G₂ ⊆ ({q₂, q₃} : Set R3)) →
        convexHull ℝ G₁ ∩ convexHull ℝ G₂ = convexHull ℝ (G₁ ∩ G₂)) ∧
    (∀ (p₀ p₁ p₂ : R3) (a c : ℝ),
      ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) →
      0 < a → a < c → c < 1 →
      let q_a := (1 - a) • p₁ + a • p₂
      let q_c := (1 - c) • p₁ + c • p₂
      let T_hi := (p₀, q_c, p₂)
      let T_mid := (p₀, q_a, q_c)
      let T_lo := (p₀, p₁, q_a)
      IsConformingTriList [T_hi, T_mid, T_lo] ∧
      surfTriHull (p₀, p₁, p₂) = surfTriHull T_hi ∪ surfTriHull T_mid ∪ surfTriHull T_lo ∧
      surfTriHull T_hi ∪ surfTriHull T_mid = surfTriHull (p₀, q_a, p₂) ∧
      surfTriHull T_lo ∪ surfTriHull T_mid = surfTriHull (p₀, p₁, q_c) ∧
      ∀ A ∈ ([T_hi, T_mid, T_lo] : List (R3 × R3 × R3)),
        surfTriHull A ⊆ surfTriHull (p₀, p₁, p₂) ∧
        surfTriHull A ∩ segment ℝ p₀ p₁ = convexHull ℝ (surfTriVerts A ∩ {p₀, p₁}) ∧
        surfTriHull A ∩ segment ℝ p₀ p₂ = convexHull ℝ (surfTriVerts A ∩ {p₀, p₂}) ∧
        surfTriHull A ∩ segment ℝ p₁ p₂ = convexHull ℝ (surfTriVerts A ∩ {p₁, q_a, q_c, p₂}) ∧
        (surfTriVerts A ∩ {p₁, q_a, q_c, p₂} ⊆ {p₁, q_a} ∨
         surfTriVerts A ∩ {p₁, q_a, q_c, p₂} ⊆ {q_a, q_c} ∨
         surfTriVerts A ∩ {p₁, q_a, q_c, p₂} ⊆ {q_c, p₂}) ∧
        surfTriHull A ∩ segment ℝ p₀ q_c = convexHull ℝ (surfTriVerts A ∩ {p₀, q_c}) ∧
        surfTriHull A ∩ segment ℝ p₀ q_a = convexHull ℝ (surfTriVerts A ∩ {p₀, q_a})) :=
by
  
  
  
  have hMemSeg : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (x y : E) (θ : ℝ),
      0 ≤ θ → θ ≤ 1 → (1 - θ) • x + θ • y ∈ segment ℝ x y := by
    intro E _ _ x y θ hθ0 hθ1
    rw [segment_eq_image₂]
    exact ⟨(1 - θ, θ), ⟨by linarith, hθ0, by ring⟩, rfl⟩

  have hHull3 : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (u₀ u₁ u₂ : E),
      convexHull ℝ ({u₀, u₁, u₂} : Set E) =
        {z : E | ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧
          w₀ + w₁ + w₂ = 1 ∧ z = w₀ • u₀ + w₁ • u₁ + w₂ • u₂} := by
    intro E _ _ u₀ u₁ u₂
    apply Set.Subset.antisymm
    · refine convexHull_min ?_ ?_
      · rintro z (rfl | rfl | rfl)
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · rintro x ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, ha_sum, rfl⟩
          y ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hb_sum, rfl⟩ α β hα hβ hαβ
        refine ⟨α * a₀ + β * b₀, α * a₁ + β * b₁, α * a₂ + β * b₂,
          by positivity, by positivity, by positivity, by nlinarith, ?_⟩
        module
    · rintro z ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hw_sum, rfl⟩
      have hConv : Convex ℝ (convexHull ℝ ({u₀, u₁, u₂} : Set E)) := convex_convexHull ℝ _
      have hu₀ : u₀ ∈ convexHull ℝ ({u₀, u₁, u₂} : Set E) := subset_convexHull ℝ _ (by simp)
      have hu₁ : u₁ ∈ convexHull ℝ ({u₀, u₁, u₂} : Set E) := subset_convexHull ℝ _ (by simp)
      have hu₂ : u₂ ∈ convexHull ℝ ({u₀, u₁, u₂} : Set E) := subset_convexHull ℝ _ (by simp)
      by_cases h01 : w₀ + w₁ = 0
      · have hw0_eq : w₀ = 0 := by linarith
        have hw1_eq : w₁ = 0 := by linarith
        have hw2_eq : w₂ = 1 := by linarith
        rw [hw0_eq, hw1_eq, hw2_eq]
        simpa using hu₂
      · have h01_pos : 0 < w₀ + w₁ := lt_of_le_of_ne (by linarith) (Ne.symm h01)
        let m : E := (w₀ / (w₀ + w₁)) • u₀ + (w₁ / (w₀ + w₁)) • u₁
        have hm : m ∈ convexHull ℝ ({u₀, u₁, u₂} : Set E) :=
          hConv hu₀ hu₁ (div_nonneg hw₀ (le_of_lt h01_pos))
            (div_nonneg hw₁ (le_of_lt h01_pos))
            (by rw [← add_div, div_self h01])
        have hz_eq : w₀ • u₀ + w₁ • u₁ + w₂ • u₂ = (w₀ + w₁) • m + w₂ • u₂ := by
          dsimp only [m]
          rw [smul_add, smul_smul, smul_smul,
              mul_div_cancel₀ w₀ h01, mul_div_cancel₀ w₁ h01]
        rw [hz_eq]
        exact hConv hm hu₂ (le_of_lt h01_pos) hw₂ (by linarith)

  have hHull2 : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (u w : E) (S₁ S₂ : Set E),
      S₁ ⊆ ({u, w} : Set E) → S₂ ⊆ ({u, w} : Set E) →
      convexHull ℝ S₁ ∩ convexHull ℝ S₂ = convexHull ℝ (S₁ ∩ S₂) := by
    intro E _ _ u w S₁ S₂ hS₁ hS₂
    have hClass : ∀ S : Set E, S ⊆ ({u, w} : Set E) →
        S = ∅ ∨ S = {u, w} ∨ (∃ v : E, S = {v}) := by
      intro S hS
      by_cases hu : u ∈ S <;> by_cases hw : w ∈ S
      · right; left
        refine Set.Subset.antisymm hS ?_
        rintro x (rfl | rfl) <;> assumption
      · right; right
        refine ⟨u, Set.Subset.antisymm ?_ (by rintro x rfl; exact hu)⟩
        intro x hx
        rcases hS hx with rfl | rfl
        · rfl
        · exact absurd hx hw
      · right; right
        refine ⟨w, Set.Subset.antisymm ?_ (by rintro x rfl; exact hw)⟩
        intro x hx
        rcases hS hx with rfl | rfl
        · exact absurd hx hu
        · rfl
      · left
        rw [Set.eq_empty_iff_forall_notMem]
        intro x hx
        rcases hS hx with rfl | rfl
        · exact hu hx
        · exact hw hx
    apply Set.Subset.antisymm
    · intro x ⟨hx₁, hx₂⟩
      rcases hClass S₁ hS₁ with rfl | rfl | ⟨v₁, rfl⟩
      · rw [convexHull_empty] at hx₁; exact False.elim hx₁
      · rw [Set.inter_eq_right.mpr hS₂]; exact hx₂
      · rcases hClass S₂ hS₂ with rfl | rfl | ⟨v₂, rfl⟩
        · rw [convexHull_empty] at hx₂; exact False.elim hx₂
        · rw [Set.inter_eq_left.mpr hS₁]; exact hx₁
        · rw [convexHull_singleton, Set.mem_singleton_iff] at hx₁ hx₂
          exact subset_convexHull ℝ _ ⟨hx₁, hx₂⟩
    · exact Set.subset_inter
        (convexHull_mono Set.inter_subset_left)
        (convexHull_mono Set.inter_subset_right)

  
  
  
  have hConj3 : ∀ (u w : R3) (a c : ℝ),
      u ≠ w → 0 < a → a < c → c < 1 →
      let q₀ := u
      let q₁ := (1 - a) • u + a • w
      let q₂ := (1 - c) • u + c • w
      let q₃ := w
      ∀ G₁ G₂ : Set R3,
        (G₁ ⊆ ({q₀, q₁} : Set R3) ∨ G₁ ⊆ ({q₁, q₂} : Set R3) ∨ G₁ ⊆ ({q₂, q₃} : Set R3)) →
        (G₂ ⊆ ({q₀, q₁} : Set R3) ∨ G₂ ⊆ ({q₁, q₂} : Set R3) ∨ G₂ ⊆ ({q₂, q₃} : Set R3)) →
        convexHull ℝ G₁ ∩ convexHull ℝ G₂ = convexHull ℝ (G₁ ∩ G₂) := by
    intro u w a c huw ha hac hc q₀ q₁ q₂ q₃ G₁ G₂ hG₁ hG₂
    have hAdj1D : ∀ (r m s : ℝ), r < m → m < s →
        ∀ I₁ I₂ : Set ℝ, I₁ ⊆ ({r, m} : Set ℝ) → I₂ ⊆ ({m, s} : Set ℝ) →
        convexHull ℝ I₁ ∩ convexHull ℝ I₂ ⊆ convexHull ℝ (I₁ ∩ I₂) := by
      intro r m s hrm hms I₁ I₂ hI₁ hI₂ t ⟨ht₁, ht₂⟩
      have ht_rm : t ∈ Set.Icc r m := by
        have h := convexHull_mono hI₁ ht₁
        rwa [convexHull_pair, segment_eq_Icc (le_of_lt hrm)] at h
      have ht_ms : t ∈ Set.Icc m s := by
        have h := convexHull_mono hI₂ ht₂
        rwa [convexHull_pair, segment_eq_Icc (le_of_lt hms)] at h
      have htm : t = m := by linarith [ht_rm.2, ht_ms.1]
      have hm₁ : m ∈ I₁ := by
        by_contra hnm₁
        have hSub : I₁ ⊆ ({r} : Set ℝ) := by
          intro y hy
          rcases hI₁ hy with rfl | rfl
          · exact rfl
          · exact absurd hy hnm₁
        have htr : t ∈ convexHull ℝ ({r} : Set ℝ) := convexHull_mono hSub ht₁
        rw [convexHull_singleton, Set.mem_singleton_iff] at htr
        linarith
      have hm₂ : m ∈ I₂ := by
        by_contra hnm₂
        have hSub : I₂ ⊆ ({s} : Set ℝ) := by
          intro y hy
          rcases hI₂ hy with rfl | rfl
          · exact absurd hy hnm₂
          · exact rfl
        have hts : t ∈ convexHull ℝ ({s} : Set ℝ) := convexHull_mono hSub ht₂
        rw [convexHull_singleton, Set.mem_singleton_iff] at hts
        linarith
      rw [htm]
      exact subset_convexHull ℝ (I₁ ∩ I₂) ⟨hm₁, hm₂⟩
    have hSep1D : ∀ (r₁ s₁ r₂ s₂ : ℝ), r₁ ≤ s₁ → s₁ < r₂ → r₂ ≤ s₂ →
        ∀ I₁ I₂ : Set ℝ, I₁ ⊆ ({r₁, s₁} : Set ℝ) → I₂ ⊆ ({r₂, s₂} : Set ℝ) →
        convexHull ℝ I₁ ∩ convexHull ℝ I₂ ⊆ convexHull ℝ (I₁ ∩ I₂) := by
      intro r₁ s₁ r₂ s₂ hr₁ hs₁₂ hr₂ I₁ I₂ hI₁ hI₂ t ⟨ht₁, ht₂⟩
      have ht_1 : t ∈ Set.Icc r₁ s₁ := by
        have h := convexHull_mono hI₁ ht₁
        rwa [convexHull_pair, segment_eq_Icc hr₁] at h
      have ht_2 : t ∈ Set.Icc r₂ s₂ := by
        have h := convexHull_mono hI₂ ht₂
        rwa [convexHull_pair, segment_eq_Icc hr₂] at h
      exfalso
      linarith [ht_1.2, ht_2.1]
    let γ : ℝ →ᵃ[ℝ] R3 := AffineMap.lineMap u w
    have hγ_inj : Function.Injective γ := AffineMap.lineMap_injective ℝ huw
    have hγ0 : γ 0 = q₀ := by simp [γ, q₀]
    have hγa : γ a = q₁ := by simp [γ, q₁, AffineMap.lineMap_apply_module]
    have hγc : γ c = q₂ := by simp [γ, q₂, AffineMap.lineMap_apply_module]
    have hγ1 : γ 1 = q₃ := by simp [γ, q₃]
    have hPullPair : ∀ (G : Set R3) (r s : ℝ), G ⊆ ({γ r, γ s} : Set R3) →
        γ '' (γ ⁻¹' G) = G ∧ γ ⁻¹' G ⊆ ({r, s} : Set ℝ) := by
      intro G r s hG
      refine ⟨Set.image_preimage_eq_of_subset ?_, ?_⟩
      · intro y hy
        rcases hG hy with rfl | rfl
        · exact ⟨r, rfl⟩
        · exact ⟨s, rfl⟩
      · intro t ht
        rcases hG ht with hEq | hEq
        · exact Or.inl (hγ_inj hEq)
        · exact Or.inr (hγ_inj hEq)
    let I₁ : Set ℝ := γ ⁻¹' G₁
    let I₂ : Set ℝ := γ ⁻¹' G₂
    have hPull₁ : γ '' I₁ = G₁ ∧
        (I₁ ⊆ ({0, a} : Set ℝ) ∨ I₁ ⊆ ({a, c} : Set ℝ) ∨ I₁ ⊆ ({c, 1} : Set ℝ)) := by
      rcases hG₁ with h | h | h
      · rw [← hγ0, ← hγa] at h
        obtain ⟨hImg, hSub⟩ := hPullPair G₁ 0 a h
        exact ⟨hImg, Or.inl hSub⟩
      · rw [← hγa, ← hγc] at h
        obtain ⟨hImg, hSub⟩ := hPullPair G₁ a c h
        exact ⟨hImg, Or.inr (Or.inl hSub)⟩
      · rw [← hγc, ← hγ1] at h
        obtain ⟨hImg, hSub⟩ := hPullPair G₁ c 1 h
        exact ⟨hImg, Or.inr (Or.inr hSub)⟩
    have hPull₂ : γ '' I₂ = G₂ ∧
        (I₂ ⊆ ({0, a} : Set ℝ) ∨ I₂ ⊆ ({a, c} : Set ℝ) ∨ I₂ ⊆ ({c, 1} : Set ℝ)) := by
      rcases hG₂ with h | h | h
      · rw [← hγ0, ← hγa] at h
        obtain ⟨hImg, hSub⟩ := hPullPair G₂ 0 a h
        exact ⟨hImg, Or.inl hSub⟩
      · rw [← hγa, ← hγc] at h
        obtain ⟨hImg, hSub⟩ := hPullPair G₂ a c h
        exact ⟨hImg, Or.inr (Or.inl hSub)⟩
      · rw [← hγc, ← hγ1] at h
        obtain ⟨hImg, hSub⟩ := hPullPair G₂ c 1 h
        exact ⟨hImg, Or.inr (Or.inr hSub)⟩
    have h1DEq : convexHull ℝ I₁ ∩ convexHull ℝ I₂ = convexHull ℝ (I₁ ∩ I₂) := by
      apply Set.Subset.antisymm
      · rcases hPull₁.2 with h1 | h1 | h1 <;> rcases hPull₂.2 with h2 | h2 | h2
        · exact (hHull2 0 a I₁ I₂ h1 h2).subset
        · exact hAdj1D 0 a c ha hac I₁ I₂ h1 h2
        · exact hSep1D 0 a c 1 (le_of_lt ha) hac (le_of_lt hc) I₁ I₂ h1 h2
        · rw [Set.inter_comm (convexHull ℝ I₁), Set.inter_comm I₁]
          exact hAdj1D 0 a c ha hac I₂ I₁ h2 h1
        · exact (hHull2 a c I₁ I₂ h1 h2).subset
        · exact hAdj1D a c 1 hac hc I₁ I₂ h1 h2
        · rw [Set.inter_comm (convexHull ℝ I₁), Set.inter_comm I₁]
          exact hSep1D 0 a c 1 (le_of_lt ha) hac (le_of_lt hc) I₂ I₁ h2 h1
        · rw [Set.inter_comm (convexHull ℝ I₁), Set.inter_comm I₁]
          exact hAdj1D a c 1 hac hc I₂ I₁ h2 h1
        · exact (hHull2 c 1 I₁ I₂ h1 h2).subset
      · exact Set.subset_inter
          (convexHull_mono Set.inter_subset_left)
          (convexHull_mono Set.inter_subset_right)
    calc convexHull ℝ G₁ ∩ convexHull ℝ G₂
        = convexHull ℝ (γ '' I₁) ∩ convexHull ℝ (γ '' I₂) := by rw [hPull₁.1, hPull₂.1]
      _ = (γ '' convexHull ℝ I₁) ∩ (γ '' convexHull ℝ I₂) := by
          rw [← AffineMap.image_convexHull, ← AffineMap.image_convexHull]
      _ = γ '' (convexHull ℝ I₁ ∩ convexHull ℝ I₂) := (Set.image_inter hγ_inj).symm
      _ = γ '' convexHull ℝ (I₁ ∩ I₂) := by rw [h1DEq]
      _ = convexHull ℝ (γ '' (I₁ ∩ I₂)) := AffineMap.image_convexHull γ (I₁ ∩ I₂)
      _ = convexHull ℝ (G₁ ∩ G₂) := by rw [Set.image_inter hγ_inj, hPull₁.1, hPull₂.1]

  
  
  
  let mkAff : R3 → R3 → R3 → ((ℝ × ℝ) →ᵃ[ℝ] R3) := fun p₀ p₁ p₂ =>
    { toFun := fun q => q.1 • (p₁ - p₀) + q.2 • (p₂ - p₀) + p₀
      linear := (LinearMap.fst ℝ ℝ ℝ).smulRight (p₁ - p₀) +
                (LinearMap.snd ℝ ℝ ℝ).smulRight (p₂ - p₀)
      map_vadd' := fun q v => by
        simp only [vadd_eq_add, LinearMap.add_apply, LinearMap.smulRight_apply,
          LinearMap.fst_apply, LinearMap.snd_apply, Prod.fst_add, Prod.snd_add, add_smul]
        abel }

  have hAffApply : ∀ (p₀ p₁ p₂ : R3) (q : ℝ × ℝ),
      mkAff p₀ p₁ p₂ q = q.1 • (p₁ - p₀) + q.2 • (p₂ - p₀) + p₀ :=
    fun _ _ _ _ => rfl

  have hAffInj : ∀ (p₀ p₁ p₂ : R3), ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) →
      Function.Injective (mkAff p₀ p₁ p₂) := by
    intro p₀ p₁ p₂ hNC q₁ q₂ hEq
    have hSub : mkAff p₀ p₁ p₂ q₁ - mkAff p₀ p₁ p₂ q₂ = 0 := sub_eq_zero.mpr hEq
    have hLin : (q₁.1 - q₂.1) • (p₁ - p₀) + (q₁.2 - q₂.2) • (p₂ - p₀) = 0 := by
      rw [← hSub, hAffApply, hAffApply]; module
    have hy : q₁.2 = q₂.2 := by
      by_contra hne
      have hdy : q₁.2 - q₂.2 ≠ 0 := sub_ne_zero.mpr hne
      let r : ℝ := -(q₁.1 - q₂.1) / (q₁.2 - q₂.2)
      have hp₂_sub : p₂ - p₀ = r • (p₁ - p₀) := by
        have h1 : (q₁.2 - q₂.2) • (p₂ - p₀) = (-(q₁.1 - q₂.1)) • (p₁ - p₀) := by
          calc (q₁.2 - q₂.2) • (p₂ - p₀)
              = ((q₁.1 - q₂.1) • (p₁ - p₀) + (q₁.2 - q₂.2) • (p₂ - p₀)) -
                  (q₁.1 - q₂.1) • (p₁ - p₀) := by abel
            _ = 0 - (q₁.1 - q₂.1) • (p₁ - p₀) := by rw [hLin]
            _ = (-(q₁.1 - q₂.1)) • (p₁ - p₀) := by module
        calc p₂ - p₀
            = (q₁.2 - q₂.2)⁻¹ • ((q₁.2 - q₂.2) • (p₂ - p₀)) := (inv_smul_smul₀ hdy _).symm
          _ = (q₁.2 - q₂.2)⁻¹ • ((-(q₁.1 - q₂.1)) • (p₁ - p₀)) := by rw [h1]
          _ = r • (p₁ - p₀) := by rw [smul_smul]; dsimp only [r]; rw [div_eq_inv_mul]
      have hp₂ : p₂ = r • (p₁ - p₀) + p₀ := eq_add_of_sub_eq hp₂_sub
      apply hNC
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨p₀, p₁ - p₀, ?_⟩
      rintro p (rfl | rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨r, by simp [vadd_eq_add, hp₂]⟩
    have hx : q₁.1 = q₂.1 := by
      by_contra hne
      rw [hy, sub_self, zero_smul, add_zero] at hLin
      rcases smul_eq_zero.mp hLin with hdx | hp10
      · exact hne (sub_eq_zero.mp hdx)
      · have hp₁ : p₁ = p₀ := sub_eq_zero.mp hp10
        have hSet : ({p₀, p₁, p₂} : Set R3) = {p₀, p₂} := by ext z; simp [hp₁]
        exact hNC (hSet ▸ collinear_pair ℝ p₀ p₂)
    exact Prod.ext hx hy

  let mapTri : ((ℝ × ℝ) →ᵃ[ℝ] R3) → ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → R3 × R3 × R3 :=
    fun ι t => (ι t.1, ι t.2.1, ι t.2.2)

  have hMapVerts : ∀ (ι : (ℝ × ℝ) →ᵃ[ℝ] R3) (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      surfTriVerts (mapTri ι t) = ι '' ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) := by
    intro ι t
    simp only [surfTriVerts, mapTri, Set.image_insert_eq, Set.image_singleton]

  have hMapSeg : ∀ (ι : (ℝ × ℝ) →ᵃ[ℝ] R3) (u v : ℝ × ℝ),
      segment ℝ (ι u) (ι v) = ι '' segment ℝ u v := by
    intro ι u v
    rw [← convexHull_pair, ← convexHull_pair, AffineMap.image_convexHull, Set.image_pair]

  have hMapHull : ∀ (ι : (ℝ × ℝ) →ᵃ[ℝ] R3) (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      surfTriHull (mapTri ι t) = ι '' triHull2D t := by
    intro ι t
    rw [surfTriHull, hMapVerts, ← AffineMap.image_convexHull, triHull2D]

  have hMapEdges : ∀ (ι : (ℝ × ℝ) →ᵃ[ℝ] R3) (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      surfTriEdges (mapTri ι t) = ι '' triEdges2D t := by
    intro ι t
    simp only [surfTriEdges, triEdges2D, mapTri, Set.image_union, hMapSeg]

  have hMapOpen : ∀ (ι : (ℝ × ℝ) →ᵃ[ℝ] R3), Function.Injective ι →
      ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        surfTriOpen (mapTri ι t) = ι '' triInt2D t := by
    intro ι hInj t
    rw [surfTriOpen, triInt2D, Set.image_sdiff hInj, hMapHull, hMapEdges]

  have hMapCollinearFwd : ∀ (ι : (ℝ × ℝ) →ᵃ[ℝ] R3) (S : Set (ℝ × ℝ)),
      Collinear ℝ S → Collinear ℝ (ι '' S) := by
    intro ι S hCol
    rw [collinear_iff_exists_forall_eq_smul_vadd] at hCol ⊢
    rcases hCol with ⟨q₀, v, hCol⟩
    refine ⟨ι q₀, ι.linear v, ?_⟩
    rintro x ⟨q, hqS, rfl⟩
    obtain ⟨r, rfl⟩ := hCol q hqS
    exact ⟨r, by rw [AffineMap.map_vadd, map_smul]⟩

  have hDetPosNonCollinear : ∀ (p₀ p₁ p₂ : R3), ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) →
      ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
        ¬ Collinear ℝ (surfTriVerts (mapTri (mkAff p₀ p₁ p₂) t)) := by
    intro p₀ p₁ p₂ hNC t hDet hCol
    let ι := mkAff p₀ p₁ p₂
    have hInj : Function.Injective ι := hAffInj p₀ p₁ p₂ hNC
    rw [collinear_iff_exists_forall_eq_smul_vadd] at hCol
    rcases hCol with ⟨z₀, w, hCol⟩
    obtain ⟨r₀, hr₀⟩ := hCol (ι t.1) (by simp [surfTriVerts, mapTri, ι])
    obtain ⟨r₁, hr₁⟩ := hCol (ι t.2.1) (by simp [surfTriVerts, mapTri, ι])
    obtain ⟨r₂, hr₂⟩ := hCol (ι t.2.2) (by simp [surfTriVerts, mapTri, ι])
    simp only [vadd_eq_add] at hr₀ hr₁ hr₂
    by_cases hr10 : r₁ = r₀
    · have ht : t.2.1 = t.1 := hInj (by rw [hr₁, hr₀, hr10])
      rw [ht, sub_self] at hDet
      simp [det2D] at hDet
    · have hdr : r₁ - r₀ ≠ 0 := sub_ne_zero.mpr hr10
      let lam : ℝ := (r₂ - r₀) / (r₁ - r₀)
      have hComb : ι ((1 - lam) • t.1 + lam • t.2.1) = ι t.2.2 := by
        have hAffComb : ι ((1 - lam) • t.1 + lam • t.2.1) =
            (1 - lam) • ι t.1 + lam • ι t.2.1 := by
          dsimp only [ι]
          rw [hAffApply, hAffApply, hAffApply]
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          module
        rw [hAffComb, hr₀, hr₁, hr₂]
        have hCoeff1 : (1 - lam) * r₀ + lam * r₁ = r₂ := by
          dsimp only [lam]; field_simp; ring
        have hCoeff2 : (1 - lam) + lam = 1 := by ring
        calc (1 - lam) • (r₀ • w + z₀) + lam • (r₁ • w + z₀)
            = ((1 - lam) * r₀ + lam * r₁) • w + ((1 - lam) + lam) • z₀ := by module
          _ = r₂ • w + z₀ := by rw [hCoeff1, hCoeff2, one_smul]
      have ht22 : t.2.2 = (1 - lam) • t.1 + lam • t.2.1 := (hInj hComb).symm
      have hDetZero : det2D (t.2.1 - t.1) (t.2.2 - t.1) = 0 := by
        rw [ht22]
        simp only [det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      linarith

  
  
  
  have hConj1 : ∀ (T : R3 × R3 × R3), ¬ Collinear ℝ (surfTriVerts T) →
      (surfTriOpen T).Nonempty ∧
      (∀ T' : R3 × R3 × R3, surfTriVerts T' = surfTriVerts T →
        ¬ Collinear ℝ (surfTriVerts T') ∧
        surfTriHull T' = surfTriHull T ∧
        surfTriEdges T' = surfTriEdges T ∧
        surfTriOpen T' = surfTriOpen T) ∧
      (∀ A : R3 × R3 × R3, surfTriHull A ⊆ surfTriHull T →
        (∀ v ∈ surfTriVerts T, v ∈ surfTriHull A → v ∈ surfTriVerts A) ∧
        (¬ Collinear ℝ (surfTriVerts A) → surfTriOpen A ⊆ surfTriOpen T)) := by
    have hEdgesSym : ∀ (t : R3 × R3 × R3),
        surfTriEdges t = ⋃ u ∈ surfTriVerts t, ⋃ v ∈ surfTriVerts t, segment ℝ u v := by
      intro t
      apply Set.Subset.antisymm
      · intro x hx
        simp only [Set.mem_iUnion]
        rcases hx with (hx | hx) | hx
        · exact ⟨t.1, by simp [surfTriVerts], t.2.1, by simp [surfTriVerts], hx⟩
        · exact ⟨t.2.1, by simp [surfTriVerts], t.2.2, by simp [surfTriVerts], hx⟩
        · exact ⟨t.2.2, by simp [surfTriVerts], t.1, by simp [surfTriVerts], hx⟩
      · intro x hx
        simp only [Set.mem_iUnion] at hx
        rcases hx with ⟨u, hu, v, hv, hseg⟩
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        · rw [segment_same, Set.mem_singleton_iff] at hseg; subst hseg
          exact Or.inl (Or.inl (left_mem_segment ℝ t.1 t.2.1))
        · exact Or.inl (Or.inl hseg)
        · rw [segment_symm] at hseg; exact Or.inr hseg
        · rw [segment_symm] at hseg; exact Or.inl (Or.inl hseg)
        · rw [segment_same, Set.mem_singleton_iff] at hseg; subst hseg
          exact Or.inl (Or.inr (left_mem_segment ℝ t.2.1 t.2.2))
        · exact Or.inl (Or.inr hseg)
        · exact Or.inr hseg
        · rw [segment_symm] at hseg; exact Or.inl (Or.inr hseg)
        · rw [segment_same, Set.mem_singleton_iff] at hseg; subst hseg
          exact Or.inr (left_mem_segment ℝ t.2.2 t.1)
    let T₀_2d : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := ((0, 0), (1, 0), (0, 1))
    have hStdHull : triHull2D T₀_2d =
        {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1} := by
      ext q
      rw [triHull2D, hHull3]
      simp only [T₀_2d, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hw_sum, hq⟩
        have hq1 : q.1 = w₁ := by
          have := congrArg Prod.fst hq; simp at this; linarith
        have hq2 : q.2 = w₂ := by
          have := congrArg Prod.snd hq; simp at this; linarith
        exact ⟨by linarith, by linarith, by linarith⟩
      · rintro ⟨hq1, hq2, hq12⟩
        refine ⟨1 - q.1 - q.2, q.1, q.2, by linarith, hq1, hq2, by ring, ?_⟩
        ext <;> simp
    have hStdInt : triInt2D T₀_2d =
        {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < 1} := by
      ext q
      simp only [triInt2D, Set.mem_sdiff, hStdHull, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hq1, hq2, hq12⟩, hNotEdge⟩
        have hq2_pos : 0 < q.2 := by
          rcases eq_or_lt_of_le hq2 with heq | hlt
          · exfalso; apply hNotEdge; left; left
            have hq_eq : q = (1 - q.1) • ((0 : ℝ), (0 : ℝ)) + q.1 • ((1 : ℝ), (0 : ℝ)) := by
              ext <;> simp [← heq]
            rw [hq_eq]
            exact hMemSeg (0, 0) (1, 0) q.1 hq1 (by linarith)
          · exact hlt
        have hq12_lt : q.1 + q.2 < 1 := by
          rcases lt_or_eq_of_le hq12 with hlt | heq
          · exact hlt
          · exfalso; apply hNotEdge; left; right
            have hq_eq : q = (1 - q.2) • ((1 : ℝ), (0 : ℝ)) + q.2 • ((0 : ℝ), (1 : ℝ)) :=
              Prod.ext (by simp; linarith) (by simp)
            rw [hq_eq]
            exact hMemSeg (1, 0) (0, 1) q.2 hq2 (by linarith)
        have hq1_pos : 0 < q.1 := by
          rcases eq_or_lt_of_le hq1 with heq | hlt
          · exfalso; apply hNotEdge; right
            have hq_eq : q = (1 - (1 - q.2)) • ((0 : ℝ), (1 : ℝ)) + (1 - q.2) • ((0 : ℝ), (0 : ℝ)) := by
              ext <;> simp [← heq]
            rw [hq_eq]
            exact hMemSeg (0, 1) (0, 0) (1 - q.2) (by linarith) (by linarith)
          · exact hlt
        exact ⟨hq1_pos, hq2_pos, hq12_lt⟩
      · rintro ⟨hq1, hq2, hq12⟩
        refine ⟨⟨le_of_lt hq1, le_of_lt hq2, le_of_lt hq12⟩, ?_⟩
        rintro ((hE01 | hE12) | hE20)
        · rw [segment_eq_image₂] at hE01
          rcases hE01 with ⟨⟨u, v⟩, -, huv⟩
          have := congrArg Prod.snd huv; simp at this; linarith
        · rw [segment_eq_image₂] at hE12
          rcases hE12 with ⟨⟨u, v⟩, ⟨_, _, huv_sum⟩, huv⟩
          have h1 := congrArg Prod.fst huv
          have h2 := congrArg Prod.snd huv
          simp at h1 h2; linarith
        · rw [segment_eq_image₂] at hE20
          rcases hE20 with ⟨⟨u, v⟩, -, huv⟩
          have := congrArg Prod.fst huv; simp at this; linarith
    rintro ⟨p₀, p₁, p₂⟩ hNC
    let ι := mkAff p₀ p₁ p₂
    have hNC' : ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) := hNC
    have hInj : Function.Injective ι := hAffInj p₀ p₁ p₂ hNC'
    have hMapT₀ : mapTri ι T₀_2d = (p₀, p₁, p₂) := by
      dsimp only [mapTri, T₀_2d, ι]
      ext <;> simp [hAffApply]
    refine ⟨?_, ?_, ?_⟩
    · 
      rw [← hMapT₀, hMapOpen ι hInj T₀_2d, hStdInt]
      exact ⟨ι (1 / 3, 1 / 3), ⟨1 / 3, 1 / 3⟩, ⟨by norm_num, by norm_num, by norm_num⟩, rfl⟩
    · 
      intro T' hVerts
      have hHullEq : surfTriHull T' = surfTriHull (p₀, p₁, p₂) := by
        simp only [surfTriHull, hVerts]
      have hEdgesEq : surfTriEdges T' = surfTriEdges (p₀, p₁, p₂) := by
        rw [hEdgesSym T', hEdgesSym (p₀, p₁, p₂), hVerts]
      exact ⟨hVerts ▸ hNC, hHullEq, hEdgesEq, by simp only [surfTriOpen, hHullEq, hEdgesEq]⟩
    · 
      intro A hSub
      have hHullT : surfTriHull (p₀, p₁, p₂) = ι '' triHull2D T₀_2d := by
        rw [← hMapT₀, hMapHull]
      have hMemA1 : A.1 ∈ ι '' triHull2D T₀_2d :=
        hHullT ▸ hSub (subset_convexHull ℝ (surfTriVerts A) (by simp [surfTriVerts]))
      have hMemA2 : A.2.1 ∈ ι '' triHull2D T₀_2d :=
        hHullT ▸ hSub (subset_convexHull ℝ (surfTriVerts A) (by simp [surfTriVerts]))
      have hMemA3 : A.2.2 ∈ ι '' triHull2D T₀_2d :=
        hHullT ▸ hSub (subset_convexHull ℝ (surfTriVerts A) (by simp [surfTriVerts]))
      rcases hMemA1 with ⟨a₀, ha₀, ha₀_eq⟩
      rcases hMemA2 with ⟨a₁, ha₁, ha₁_eq⟩
      rcases hMemA3 with ⟨a₂, ha₂, ha₂_eq⟩
      rw [hStdHull] at ha₀ ha₁ ha₂
      simp only [Set.mem_ofPred_eq] at ha₀ ha₁ ha₂
      let A₂ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := (a₀, a₁, a₂)
      have hMapA₂ : mapTri ι A₂ = A := by
        rcases A with ⟨x₀, x₁, x₂⟩
        dsimp only [mapTri, A₂] at ha₀_eq ha₁_eq ha₂_eq ⊢
        rw [ha₀_eq, ha₁_eq, ha₂_eq]
      constructor
      · 
        intro v hvT hvA
        rw [← hMapA₂, hMapHull] at hvA
        rw [← hMapA₂, hMapVerts]
        have hv0_ex : ∃ v₀ : ℝ × ℝ,
            (v₀ = (0, 0) ∨ v₀ = (1, 0) ∨ v₀ = (0, 1)) ∧ ι v₀ = v := by
          rcases hvT with rfl | rfl | rfl
          · exact ⟨(0, 0), Or.inl rfl, by dsimp only [ι]; rw [hAffApply]; simp⟩
          · exact ⟨(1, 0), Or.inr (Or.inl rfl), by dsimp only [ι]; rw [hAffApply]; simp⟩
          · exact ⟨(0, 1), Or.inr (Or.inr rfl), by dsimp only [ι]; rw [hAffApply]; simp⟩
        rcases hv0_ex with ⟨v₀, hv₀_cases, rfl⟩
        rcases hvA with ⟨q, hqA, hq_eq⟩
        have hv₀_mem : v₀ ∈ triHull2D A₂ := (hInj hq_eq) ▸ hqA
        rw [triHull2D, hHull3] at hv₀_mem
        rcases hv₀_mem with ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hw_sum, hv₀_comb⟩
        have hv₀_fst : v₀.1 = w₀ * a₀.1 + w₁ * a₁.1 + w₂ * a₂.1 := by
          have := congrArg Prod.fst hv₀_comb; simpa using this
        have hv₀_snd : v₀.2 = w₀ * a₀.2 + w₁ * a₁.2 + w₂ * a₂.2 := by
          have := congrArg Prod.snd hv₀_comb; simpa using this
        have hw_pos : 0 < w₀ ∨ 0 < w₁ ∨ 0 < w₂ := by
          by_contra! hle; linarith
        have hFindVert : ∃ a ∈ ({a₀, a₁, a₂} : Set (ℝ × ℝ)), a = v₀ := by
          rcases hv₀_cases with rfl | rfl | rfl
          · rcases hw_pos with hpos | hpos | hpos
            · exact ⟨a₀, by simp, Prod.ext (by nlinarith [ha₀.1, ha₁.1, ha₂.1])
                (by nlinarith [ha₀.2.1, ha₁.2.1, ha₂.2.1])⟩
            · exact ⟨a₁, by simp, Prod.ext (by nlinarith [ha₀.1, ha₁.1, ha₂.1])
                (by nlinarith [ha₀.2.1, ha₁.2.1, ha₂.2.1])⟩
            · exact ⟨a₂, by simp, Prod.ext (by nlinarith [ha₀.1, ha₁.1, ha₂.1])
                (by nlinarith [ha₀.2.1, ha₁.2.1, ha₂.2.1])⟩
          · have h1_0 : 0 ≤ 1 - a₀.1 := by linarith [ha₀.2.1, ha₀.2.2]
            have h1_1 : 0 ≤ 1 - a₁.1 := by linarith [ha₁.2.1, ha₁.2.2]
            have h1_2 : 0 ≤ 1 - a₂.1 := by linarith [ha₂.2.1, ha₂.2.2]
            dsimp only at hv₀_fst
            have hSum0 : w₀ * (1 - a₀.1) + w₁ * (1 - a₁.1) + w₂ * (1 - a₂.1) = 0 := by
              linarith
            rcases hw_pos with hpos | hpos | hpos
            · have hx1 : a₀.1 = 1 := by nlinarith
              exact ⟨a₀, by simp, Prod.ext hx1 (by linarith [ha₀.2.1, ha₀.2.2])⟩
            · have hx1 : a₁.1 = 1 := by nlinarith
              exact ⟨a₁, by simp, Prod.ext hx1 (by linarith [ha₁.2.1, ha₁.2.2])⟩
            · have hx1 : a₂.1 = 1 := by nlinarith
              exact ⟨a₂, by simp, Prod.ext hx1 (by linarith [ha₂.2.1, ha₂.2.2])⟩
          · have h1_0 : 0 ≤ 1 - a₀.2 := by linarith [ha₀.1, ha₀.2.2]
            have h1_1 : 0 ≤ 1 - a₁.2 := by linarith [ha₁.1, ha₁.2.2]
            have h1_2 : 0 ≤ 1 - a₂.2 := by linarith [ha₂.1, ha₂.2.2]
            dsimp only at hv₀_snd
            have hSum0 : w₀ * (1 - a₀.2) + w₁ * (1 - a₁.2) + w₂ * (1 - a₂.2) = 0 := by
              linarith
            rcases hw_pos with hpos | hpos | hpos
            · have hy1 : a₀.2 = 1 := by nlinarith
              exact ⟨a₀, by simp, Prod.ext (by linarith [ha₀.1, ha₀.2.2]) hy1⟩
            · have hy1 : a₁.2 = 1 := by nlinarith
              exact ⟨a₁, by simp, Prod.ext (by linarith [ha₁.1, ha₁.2.2]) hy1⟩
            · have hy1 : a₂.2 = 1 := by nlinarith
              exact ⟨a₂, by simp, Prod.ext (by linarith [ha₂.1, ha₂.2.2]) hy1⟩
        rcases hFindVert with ⟨a, ha_mem, rfl⟩
        exact ⟨a, ha_mem, rfl⟩
      · 
        intro hNCA
        have hNCA₂ : ¬ Collinear ℝ ({a₀, a₁, a₂} : Set (ℝ × ℝ)) := by
          intro hCol₂
          apply hNCA
          rw [← hMapA₂, hMapVerts]
          exact hMapCollinearFwd ι _ hCol₂
        rw [← hMapA₂, hMapOpen ι hInj A₂, ← hMapT₀, hMapOpen ι hInj T₀_2d,
            Set.image_subset_image_iff hInj, hStdInt]
        rintro q ⟨hqHull, hqNotEdge⟩
        rw [triHull2D, hHull3] at hqHull
        rcases hqHull with ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hw_sum, hq_comb⟩
        have hw₂_pos : 0 < w₂ := by
          rcases eq_or_lt_of_le hw₂ with rfl | hlt
          · exfalso; apply hqNotEdge; left; left
            have hq_seg : q = (1 - w₁) • a₀ + w₁ • a₁ := by
              have hw01 : w₀ = 1 - w₁ := by linarith
              rw [hq_comb, hw01, zero_smul, add_zero]
            rw [hq_seg]
            exact hMemSeg a₀ a₁ w₁ hw₁ (by linarith)
          · exact hlt
        have hw₀_pos : 0 < w₀ := by
          rcases eq_or_lt_of_le hw₀ with rfl | hlt
          · exfalso; apply hqNotEdge; left; right
            have hq_seg : q = (1 - w₂) • a₁ + w₂ • a₂ := by
              have hw12 : w₁ = 1 - w₂ := by linarith
              rw [hq_comb, zero_smul, zero_add, hw12]
            rw [hq_seg]
            exact hMemSeg a₁ a₂ w₂ hw₂ (by linarith)
          · exact hlt
        have hw₁_pos : 0 < w₁ := by
          rcases eq_or_lt_of_le hw₁ with rfl | hlt
          · exfalso; apply hqNotEdge; right
            have hq_seg : q = (1 - w₀) • a₂ + w₀ • a₀ := by
              have hw20 : w₂ = 1 - w₀ := by linarith
              rw [hq_comb, zero_smul, add_zero, hw20, add_comm]
            rw [hq_seg]
            exact hMemSeg a₂ a₀ w₀ hw₀ (by linarith)
          · exact hlt
        have hq1 : q.1 = w₀ * a₀.1 + w₁ * a₁.1 + w₂ * a₂.1 := by
          have := congrArg Prod.fst hq_comb; simpa using this
        have hq2 : q.2 = w₀ * a₀.2 + w₁ * a₁.2 + w₂ * a₂.2 := by
          have := congrArg Prod.snd hq_comb; simpa using this
        have hq1_pos : 0 < q.1 := by
          have hq1_nn : 0 ≤ q.1 := by nlinarith [ha₀.1, ha₁.1, ha₂.1]
          rcases eq_or_lt_of_le hq1_nn with heq | hlt
          · exfalso; apply hNCA₂
            have ha0_x : a₀.1 = 0 := by nlinarith [ha₀.1, ha₁.1, ha₂.1]
            have ha1_x : a₁.1 = 0 := by nlinarith [ha₀.1, ha₁.1, ha₂.1]
            have ha2_x : a₂.1 = 0 := by nlinarith [ha₀.1, ha₁.1, ha₂.1]
            rw [collinear_iff_exists_forall_eq_smul_vadd]
            refine ⟨(0, 0), (0, 1), ?_⟩
            rintro p (hp | hp | hp) <;> rw [hp]
            · exact ⟨a₀.2, Prod.ext (by simp [vadd_eq_add, ha0_x]) (by simp [vadd_eq_add])⟩
            · exact ⟨a₁.2, Prod.ext (by simp [vadd_eq_add, ha1_x]) (by simp [vadd_eq_add])⟩
            · exact ⟨a₂.2, Prod.ext (by simp [vadd_eq_add, ha2_x]) (by simp [vadd_eq_add])⟩
          · exact hlt
        have hq2_pos : 0 < q.2 := by
          have hq2_nn : 0 ≤ q.2 := by nlinarith [ha₀.2.1, ha₁.2.1, ha₂.2.1]
          rcases eq_or_lt_of_le hq2_nn with heq | hlt
          · exfalso; apply hNCA₂
            have ha0_y : a₀.2 = 0 := by nlinarith [ha₀.2.1, ha₁.2.1, ha₂.2.1]
            have ha1_y : a₁.2 = 0 := by nlinarith [ha₀.2.1, ha₁.2.1, ha₂.2.1]
            have ha2_y : a₂.2 = 0 := by nlinarith [ha₀.2.1, ha₁.2.1, ha₂.2.1]
            rw [collinear_iff_exists_forall_eq_smul_vadd]
            refine ⟨(0, 0), (1, 0), ?_⟩
            rintro p (hp | hp | hp) <;> rw [hp]
            · exact ⟨a₀.1, Prod.ext (by simp [vadd_eq_add]) (by simp [vadd_eq_add, ha0_y])⟩
            · exact ⟨a₁.1, Prod.ext (by simp [vadd_eq_add]) (by simp [vadd_eq_add, ha1_y])⟩
            · exact ⟨a₂.1, Prod.ext (by simp [vadd_eq_add]) (by simp [vadd_eq_add, ha2_y])⟩
          · exact hlt
        have hq12_lt : q.1 + q.2 < 1 := by
          have h0_rem : 0 ≤ 1 - a₀.1 - a₀.2 := by linarith [ha₀.2.2]
          have h1_rem : 0 ≤ 1 - a₁.1 - a₁.2 := by linarith [ha₁.2.2]
          have h2_rem : 0 ≤ 1 - a₂.1 - a₂.2 := by linarith [ha₂.2.2]
          have hrem_nn : 0 ≤ w₀ * (1 - a₀.1 - a₀.2) + w₁ * (1 - a₁.1 - a₁.2) +
              w₂ * (1 - a₂.1 - a₂.2) := by positivity
          have hrem_eq : 1 - (q.1 + q.2) = w₀ * (1 - a₀.1 - a₀.2) +
              w₁ * (1 - a₁.1 - a₁.2) + w₂ * (1 - a₂.1 - a₂.2) := by linarith
          have hq12_le : q.1 + q.2 ≤ 1 := by linarith
          rcases lt_or_eq_of_le hq12_le with hlt | heq
          · exact hlt
          · exfalso; apply hNCA₂
            have ha0_s : a₀.1 = 1 - a₀.2 := by nlinarith
            have ha1_s : a₁.1 = 1 - a₁.2 := by nlinarith
            have ha2_s : a₂.1 = 1 - a₂.2 := by nlinarith
            rw [collinear_iff_exists_forall_eq_smul_vadd]
            refine ⟨(1, 0), (-1, 1), ?_⟩
            rintro p (hp | hp | hp) <;> rw [hp]
            · exact ⟨a₀.2, Prod.ext (by simp [vadd_eq_add]; linarith) (by simp [vadd_eq_add])⟩
            · exact ⟨a₁.2, Prod.ext (by simp [vadd_eq_add]; linarith) (by simp [vadd_eq_add])⟩
            · exact ⟨a₂.2, Prod.ext (by simp [vadd_eq_add]; linarith) (by simp [vadd_eq_add])⟩
        exact ⟨hq1_pos, hq2_pos, hq12_lt⟩

  
  
  
  have hConj4 : ∀ (p₀ p₁ p₂ : R3) (a c : ℝ),
      ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) →
      0 < a → a < c → c < 1 →
      let q_a := (1 - a) • p₁ + a • p₂
      let q_c := (1 - c) • p₁ + c • p₂
      let T_hi := (p₀, q_c, p₂)
      let T_mid := (p₀, q_a, q_c)
      let T_lo := (p₀, p₁, q_a)
      IsConformingTriList [T_hi, T_mid, T_lo] ∧
      surfTriHull (p₀, p₁, p₂) = surfTriHull T_hi ∪ surfTriHull T_mid ∪ surfTriHull T_lo ∧
      surfTriHull T_hi ∪ surfTriHull T_mid = surfTriHull (p₀, q_a, p₂) ∧
      surfTriHull T_lo ∪ surfTriHull T_mid = surfTriHull (p₀, p₁, q_c) ∧
      ∀ A ∈ ([T_hi, T_mid, T_lo] : List (R3 × R3 × R3)),
        surfTriHull A ⊆ surfTriHull (p₀, p₁, p₂) ∧
        surfTriHull A ∩ segment ℝ p₀ p₁ = convexHull ℝ (surfTriVerts A ∩ {p₀, p₁}) ∧
        surfTriHull A ∩ segment ℝ p₀ p₂ = convexHull ℝ (surfTriVerts A ∩ {p₀, p₂}) ∧
        surfTriHull A ∩ segment ℝ p₁ p₂ = convexHull ℝ (surfTriVerts A ∩ {p₁, q_a, q_c, p₂}) ∧
        (surfTriVerts A ∩ {p₁, q_a, q_c, p₂} ⊆ {p₁, q_a} ∨
         surfTriVerts A ∩ {p₁, q_a, q_c, p₂} ⊆ {q_a, q_c} ∨
         surfTriVerts A ∩ {p₁, q_a, q_c, p₂} ⊆ {q_c, p₂}) ∧
        surfTriHull A ∩ segment ℝ p₀ q_c = convexHull ℝ (surfTriVerts A ∩ {p₀, q_c}) ∧
        surfTriHull A ∩ segment ℝ p₀ q_a = convexHull ℝ (surfTriVerts A ∩ {p₀, q_a}) := by
    let o2 : ℝ × ℝ := (0, 0)
    let q2 : ℝ → ℝ × ℝ := fun t => (1 - t, t)
    let secTri : ℝ → ℝ → ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) := fun r s => (o2, q2 r, q2 s)
    let secSet : ℝ → ℝ → Set (ℝ × ℝ) := fun r s =>
      {q : ℝ × ℝ | q.1 + q.2 ≤ 1 ∧ r * (q.1 + q.2) ≤ q.2 ∧ q.2 ≤ s * (q.1 + q.2)}
    let secOpen : ℝ → ℝ → Set (ℝ × ℝ) := fun r s =>
      {q : ℝ × ℝ | q.1 + q.2 < 1 ∧ r * (q.1 + q.2) < q.2 ∧ q.2 < s * (q.1 + q.2)}
    have hSecDet : ∀ (r s : ℝ), r < s →
        0 < det2D ((secTri r s).2.1 - (secTri r s).1) ((secTri r s).2.2 - (secTri r s).1) := by
      intro r s hrs
      have hEq : det2D ((secTri r s).2.1 - (secTri r s).1)
          ((secTri r s).2.2 - (secTri r s).1) = s - r := by
        simp only [secTri, o2, q2, det2D, Prod.fst_sub, Prod.snd_sub]
        ring
      linarith
    have hSecHull : ∀ (r s : ℝ), 0 ≤ r → r < s → s ≤ 1 →
        triHull2D (secTri r s) = secSet r s := by
      intro r s hr0 hrs hs1
      apply Set.Subset.antisymm
      · refine convexHull_min ?_ ?_
        · rintro z (rfl | rfl | rfl)
          · simp [secTri, secSet, o2]
          · simp only [secTri, secSet, Set.mem_ofPred_eq, q2]
            exact ⟨by linarith, by linarith, by linarith⟩
          · simp only [secTri, secSet, Set.mem_ofPred_eq, q2]
            exact ⟨by linarith, by linarith, by linarith⟩
        · rintro x ⟨hx1, hxr, hxs⟩ y ⟨hy1, hyr, hys⟩ α β hα hβ hαβ
          simp only [secSet, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
      · intro q ⟨hq1, hqr, hqs⟩
        have hsr : s - r ≠ 0 := by linarith
        have hsum_nn : 0 ≤ q.1 + q.2 := by nlinarith
        rw [triHull2D, hHull3]
        refine ⟨1 - q.1 - q.2, (s * (q.1 + q.2) - q.2) / (s - r),
          (q.2 - r * (q.1 + q.2)) / (s - r),
          by linarith,
          div_nonneg (by linarith) (by linarith),
          div_nonneg (by linarith) (by linarith),
          by field_simp; ring, ?_⟩
        ext <;> simp [secTri, o2, q2] <;> field_simp <;> ring
    have hSecIntSub : ∀ (r s : ℝ), 0 ≤ r → r < s → s ≤ 1 →
        triInt2D (secTri r s) ⊆ secOpen r s := by
      intro r s hr0 hrs hs1 q ⟨hqHull, hqNotEdge⟩
      rw [hSecHull r s hr0 hrs hs1] at hqHull
      rcases hqHull with ⟨hq1, hqr, hqs⟩
      have hsr : s - r ≠ 0 := by linarith
      have hsum_nn : 0 ≤ q.1 + q.2 := by nlinarith
      have hlt1 : q.1 + q.2 < 1 := by
        rcases lt_or_eq_of_le hq1 with hlt | heq
        · exact hlt
        · exfalso; apply hqNotEdge; left; right
          have hqr1 : r ≤ q.2 := by nlinarith
          have hqs1 : q.2 ≤ s := by nlinarith
          have hq1_eq : q.1 = 1 - q.2 := by linarith
          let θ : ℝ := (q.2 - r) / (s - r)
          have hq_eq : q = (1 - θ) • q2 r + θ • q2 s := by
            ext <;> simp [q2, θ, hq1_eq] <;> field_simp <;> ring
          rw [hq_eq]
          exact hMemSeg (q2 r) (q2 s) θ
            (div_nonneg (by linarith) (by linarith))
            ((div_le_one (by linarith)).mpr (by linarith))
      have hltr : r * (q.1 + q.2) < q.2 := by
        rcases lt_or_eq_of_le hqr with hlt | heq
        · exact hlt
        · exfalso; apply hqNotEdge; left; left
          let θ : ℝ := q.1 + q.2
          have hq_eq : q = (1 - θ) • o2 + θ • q2 r := by
            ext <;> simp [o2, q2, θ] <;> linarith
          rw [hq_eq]
          exact hMemSeg o2 (q2 r) θ hsum_nn hq1
      have hlts : q.2 < s * (q.1 + q.2) := by
        rcases lt_or_eq_of_le hqs with hlt | heq
        · exact hlt
        · exfalso; apply hqNotEdge; right
          let θ : ℝ := q.1 + q.2
          have hq_eq : q = (1 - (1 - θ)) • q2 s + (1 - θ) • o2 := by
            ext <;> simp [o2, q2, θ] <;> linarith
          rw [hq_eq]
          exact hMemSeg (q2 s) o2 (1 - θ) (by linarith) (by linarith)
      exact ⟨hlt1, hltr, hlts⟩
    have hSecDisj : ∀ (r₁ s₁ r₂ s₂ : ℝ),
        0 ≤ r₁ → r₁ < s₁ → s₁ ≤ r₂ → r₂ < s₂ → s₂ ≤ 1 →
        Disjoint (triInt2D (secTri r₁ s₁)) (triInt2D (secTri r₂ s₂)) := by
      intro r₁ s₁ r₂ s₂ hr₁ hs₁ hs₁r₂ hr₂ hs₂
      rw [Set.disjoint_left]
      intro q hq₁ hq₂
      obtain ⟨_, hqr₁, hqs₁⟩ := hSecIntSub r₁ s₁ hr₁ hs₁ (by linarith) hq₁
      obtain ⟨_, hqr₂, _⟩ := hSecIntSub r₂ s₂ (by linarith) hr₂ hs₂ hq₂
      have hsum_pos : 0 < q.1 + q.2 := by nlinarith
      nlinarith
    have hSecPairInter : ∀ (r₁ s₁ r₂ s₂ : ℝ),
        0 ≤ r₁ → r₁ < s₁ → s₁ ≤ r₂ → r₂ < s₂ → s₂ ≤ 1 →
        triHull2D (secTri r₁ s₁) ∩ triHull2D (secTri r₂ s₂) =
          convexHull ℝ (({(secTri r₁ s₁).1, (secTri r₁ s₁).2.1, (secTri r₁ s₁).2.2} : Set (ℝ × ℝ)) ∩
            {(secTri r₂ s₂).1, (secTri r₂ s₂).2.1, (secTri r₂ s₂).2.2}) := by
      intro r₁ s₁ r₂ s₂ hr₁ hs₁ hs₁r₂ hr₂ hs₂
      apply Set.Subset.antisymm
      · intro q ⟨hq₁, hq₂⟩
        rw [hSecHull r₁ s₁ hr₁ hs₁ (by linarith)] at hq₁
        rw [hSecHull r₂ s₂ (by linarith) hr₂ hs₂] at hq₂
        rcases hq₁ with ⟨hq1, hqr₁, hqs₁⟩
        rcases hq₂ with ⟨_, hqr₂, hqs₂⟩
        have hsum_nn : 0 ≤ q.1 + q.2 := by nlinarith
        rcases eq_or_lt_of_le hs₁r₂ with rfl | hlt
        · have hy_eq : q.2 = s₁ * (q.1 + q.2) := by linarith
          let θ : ℝ := q.1 + q.2
          have hq_seg : q ∈ segment ℝ o2 (q2 s₁) := by
            have hq_eq : q = (1 - θ) • o2 + θ • q2 s₁ := by
              ext <;> simp [o2, q2, θ] <;> linarith
            rw [hq_eq]
            exact hMemSeg o2 (q2 s₁) θ hsum_nn hq1
          rw [← convexHull_pair] at hq_seg
          refine convexHull_mono ?_ hq_seg
          rintro z (rfl | rfl) <;> simp [secTri]
        · have hsum0 : q.1 + q.2 = 0 := by nlinarith
          have hy0 : q.2 = 0 := by nlinarith
          have hx0 : q.1 = 0 := by linarith
          have hq0 : q = o2 := Prod.ext hx0 hy0
          rw [hq0]
          exact subset_convexHull ℝ _ (by simp [secTri])
      · exact Set.subset_inter
          (convexHull_mono Set.inter_subset_left)
          (convexHull_mono Set.inter_subset_right)
    have hSecRayInter : ∀ (r s t : ℝ),
        0 ≤ r → r < s → s ≤ 1 → (t = r ∨ t = s ∨ t < r ∨ s < t) →
        triHull2D (secTri r s) ∩ segment ℝ o2 (q2 t) =
          convexHull ℝ (({(secTri r s).1, (secTri r s).2.1, (secTri r s).2.2} : Set (ℝ × ℝ)) ∩
            {o2, q2 t}) := by
      intro r s t hr0 hrs hs1 ht_cases
      apply Set.Subset.antisymm
      · rcases ht_cases with rfl | rfl | htr | hst
        · intro z ⟨_, hz_seg⟩
          rw [← convexHull_pair] at hz_seg
          refine convexHull_mono ?_ hz_seg
          rintro w (rfl | rfl) <;> simp [secTri]
        · intro z ⟨_, hz_seg⟩
          rw [← convexHull_pair] at hz_seg
          refine convexHull_mono ?_ hz_seg
          rintro w (rfl | rfl) <;> simp [secTri]
        · intro z ⟨hz_hull, hz_seg⟩
          rw [hSecHull r s hr0 hrs hs1] at hz_hull
          rw [segment_eq_image₂] at hz_seg
          rcases hz_seg with ⟨⟨u, θ⟩, ⟨hu0, hθ0, huθ⟩, hz_eq⟩
          have hz1 : z.1 = (1 - t) * θ := by
            have := congrArg Prod.fst hz_eq; simp [o2, q2] at this; linarith
          have hz2 : z.2 = t * θ := by
            have := congrArg Prod.snd hz_eq; simp [o2, q2] at this; linarith
          have hz_sum : z.1 + z.2 = θ := by linarith
          have hθ_zero : θ = 0 := by nlinarith [hz_hull.2.1]
          have hz0 : z = o2 := Prod.ext (by simp [o2, hz1, hθ_zero]) (by simp [o2, hz2, hθ_zero])
          rw [hz0]
          exact subset_convexHull ℝ _ (by simp [secTri])
        · intro z ⟨hz_hull, hz_seg⟩
          rw [hSecHull r s hr0 hrs hs1] at hz_hull
          rw [segment_eq_image₂] at hz_seg
          rcases hz_seg with ⟨⟨u, θ⟩, ⟨hu0, hθ0, huθ⟩, hz_eq⟩
          have hz1 : z.1 = (1 - t) * θ := by
            have := congrArg Prod.fst hz_eq; simp [o2, q2] at this; linarith
          have hz2 : z.2 = t * θ := by
            have := congrArg Prod.snd hz_eq; simp [o2, q2] at this; linarith
          have hz_sum : z.1 + z.2 = θ := by linarith
          have hθ_zero : θ = 0 := by nlinarith [hz_hull.2.2]
          have hz0 : z = o2 := Prod.ext (by simp [o2, hz1, hθ_zero]) (by simp [o2, hz2, hθ_zero])
          rw [hz0]
          exact subset_convexHull ℝ _ (by simp [secTri])
      · refine Set.subset_inter (convexHull_mono Set.inter_subset_left) ?_
        rw [← convexHull_pair]
        exact convexHull_mono Set.inter_subset_right
    have hSecBaseInter : ∀ (r s : ℝ), 0 ≤ r → r < s → s ≤ 1 →
        triHull2D (secTri r s) ∩ segment ℝ (q2 0) (q2 1) =
          convexHull ℝ ({q2 r, q2 s} : Set (ℝ × ℝ)) := by
      intro r s hr0 hrs hs1
      apply Set.Subset.antisymm
      · intro z ⟨hz_hull, hz_seg⟩
        rw [hSecHull r s hr0 hrs hs1] at hz_hull
        rw [segment_eq_image₂] at hz_seg
        rcases hz_seg with ⟨⟨u, t⟩, ⟨hu0, ht0, hut⟩, hz_eq⟩
        have hz1 : z.1 = 1 - t := by
          have := congrArg Prod.fst hz_eq; simp [q2] at this; linarith
        have hz2 : z.2 = t := by
          have := congrArg Prod.snd hz_eq; simp [q2] at this; linarith
        have hz_sum : z.1 + z.2 = 1 := by linarith
        have hrt : r ≤ t := by nlinarith [hz_hull.2.1]
        have hts : t ≤ s := by nlinarith [hz_hull.2.2]
        have hsr : s - r ≠ 0 := by linarith
        let θ : ℝ := (t - r) / (s - r)
        have hz_comb : z = (1 - θ) • q2 r + θ • q2 s := by
          ext <;> simp [q2, θ, hz1, hz2] <;> field_simp <;> ring
        rw [convexHull_pair, hz_comb]
        exact hMemSeg (q2 r) (q2 s) θ
          (div_nonneg (by linarith) (by linarith))
          ((div_le_one (by linarith)).mpr (by linarith))
      · refine convexHull_min ?_ ((convex_convexHull ℝ _).inter (convex_segment (q2 0) (q2 1)))
        rintro z (rfl | rfl)
        · refine ⟨subset_convexHull ℝ _ (by simp [secTri]), ?_⟩
          have h_eq : q2 r = (1 - r) • q2 0 + r • q2 1 := by ext <;> simp [q2]
          rw [h_eq]; exact hMemSeg (q2 0) (q2 1) r hr0 (by linarith)
        · refine ⟨subset_convexHull ℝ _ (by simp [secTri]), ?_⟩
          have h_eq : q2 s = (1 - s) • q2 0 + s • q2 1 := by ext <;> simp [q2]
          rw [h_eq]; exact hMemSeg (q2 0) (q2 1) s (by linarith) hs1
    intro p₀ p₁ p₂ a c hNC ha hac hc q_a q_c T_hi T_mid T_lo
    let ι := mkAff p₀ p₁ p₂
    have hInj : Function.Injective ι := hAffInj p₀ p₁ p₂ hNC
    have hι0 : ι o2 = p₀ := by dsimp only [ι, o2]; rw [hAffApply]; simp
    have hιq : ∀ t : ℝ, ι (q2 t) = (1 - t) • p₁ + t • p₂ := by
      intro t; dsimp only [ι, q2]; rw [hAffApply]; dsimp only; module
    have hι_p1 : ι (q2 0) = p₁ := by rw [hιq]; simp
    have hι_p2 : ι (q2 1) = p₂ := by rw [hιq]; simp
    have hι_qa : ι (q2 a) = q_a := hιq a
    have hι_qc : ι (q2 c) = q_c := hιq c
    have hMap_parent : mapTri ι (secTri 0 1) = (p₀, p₁, p₂) := by
      simp only [mapTri, secTri, hι0, hι_p1, hι_p2]
    have hMap_hi : mapTri ι (secTri c 1) = T_hi := by
      simp only [mapTri, secTri, T_hi, hι0, hι_qc, hι_p2]
    have hMap_mid : mapTri ι (secTri a c) = T_mid := by
      simp only [mapTri, secTri, T_mid, hι0, hι_qa, hι_qc]
    have hMap_lo : mapTri ι (secTri 0 a) = T_lo := by
      simp only [mapTri, secTri, T_lo, hι0, hι_p1, hι_qa]
    have hMap_qa_p2 : mapTri ι (secTri a 1) = (p₀, q_a, p₂) := by
      simp only [mapTri, secTri, hι0, hι_qa, hι_p2]
    have hMap_p1_qc : mapTri ι (secTri 0 c) = (p₀, p₁, q_c) := by
      simp only [mapTri, secTri, hι0, hι_p1, hι_qc]
    have hPushPairInter : ∀ (t₁ t₂ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        triHull2D t₁ ∩ triHull2D t₂ =
          convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set (ℝ × ℝ)) ∩ {t₂.1, t₂.2.1, t₂.2.2}) →
        surfTriHull (mapTri ι t₁) ∩ surfTriHull (mapTri ι t₂) =
          convexHull ℝ (surfTriVerts (mapTri ι t₁) ∩ surfTriVerts (mapTri ι t₂)) := by
      intro t₁ t₂ h2D
      calc surfTriHull (mapTri ι t₁) ∩ surfTriHull (mapTri ι t₂)
          = (ι '' triHull2D t₁) ∩ (ι '' triHull2D t₂) := by rw [hMapHull, hMapHull]
        _ = ι '' (triHull2D t₁ ∩ triHull2D t₂) := (Set.image_inter hInj).symm
        _ = ι '' convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set (ℝ × ℝ)) ∩
              {t₂.1, t₂.2.1, t₂.2.2}) := by rw [h2D]
        _ = convexHull ℝ (ι '' (({t₁.1, t₁.2.1, t₁.2.2} : Set (ℝ × ℝ)) ∩
              {t₂.1, t₂.2.1, t₂.2.2})) := AffineMap.image_convexHull ι _
        _ = convexHull ℝ (surfTriVerts (mapTri ι t₁) ∩ surfTriVerts (mapTri ι t₂)) := by
            rw [Set.image_inter hInj, hMapVerts, hMapVerts]
    have hPushDisj : ∀ (t₁ t₂ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        Disjoint (triInt2D t₁) (triInt2D t₂) →
        Disjoint (surfTriOpen (mapTri ι t₁)) (surfTriOpen (mapTri ι t₂)) := by
      intro t₁ t₂ hDisj
      rw [hMapOpen ι hInj t₁, hMapOpen ι hInj t₂, Set.disjoint_left]
      rintro _ ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, hEq⟩
      exact Set.disjoint_left.mp hDisj hq₁ ((hInj hEq) ▸ hq₂)
    have hPushRay : ∀ (r s t : ℝ),
        0 ≤ r → r < s → s ≤ 1 → (t = r ∨ t = s ∨ t < r ∨ s < t) →
        surfTriHull (mapTri ι (secTri r s)) ∩ segment ℝ p₀ (ι (q2 t)) =
          convexHull ℝ (surfTriVerts (mapTri ι (secTri r s)) ∩ {p₀, ι (q2 t)}) := by
      intro r s t hr0 hrs hs1 ht_cases
      calc surfTriHull (mapTri ι (secTri r s)) ∩ segment ℝ p₀ (ι (q2 t))
          = (ι '' triHull2D (secTri r s)) ∩ (ι '' segment ℝ o2 (q2 t)) := by
            rw [hMapHull, ← hι0, hMapSeg]
        _ = ι '' (triHull2D (secTri r s) ∩ segment ℝ o2 (q2 t)) := (Set.image_inter hInj).symm
        _ = ι '' convexHull ℝ (({(secTri r s).1, (secTri r s).2.1, (secTri r s).2.2} : Set (ℝ × ℝ)) ∩
              {o2, q2 t}) := by rw [hSecRayInter r s t hr0 hrs hs1 ht_cases]
        _ = convexHull ℝ (ι '' (({(secTri r s).1, (secTri r s).2.1, (secTri r s).2.2} : Set (ℝ × ℝ)) ∩
              {o2, q2 t})) := AffineMap.image_convexHull ι _
        _ = convexHull ℝ (surfTriVerts (mapTri ι (secTri r s)) ∩ {p₀, ι (q2 t)}) := by
            rw [Set.image_inter hInj, hMapVerts, Set.image_pair, hι0]
    have hBase4Set : ι '' ({q2 0, q2 a, q2 c, q2 1} : Set (ℝ × ℝ)) = {p₁, q_a, q_c, p₂} := by
      simp only [Set.image_insert_eq, Set.image_singleton, hι_p1, hι_qa, hι_qc, hι_p2]
    have hVertBaseInter2D : ∀ (r s : ℝ),
        q2 r ∈ ({q2 0, q2 a, q2 c, q2 1} : Set (ℝ × ℝ)) →
        q2 s ∈ ({q2 0, q2 a, q2 c, q2 1} : Set (ℝ × ℝ)) →
        ({(secTri r s).1, (secTri r s).2.1, (secTri r s).2.2} : Set (ℝ × ℝ)) ∩
          {q2 0, q2 a, q2 c, q2 1} = {q2 r, q2 s} := by
      intro r s hr_mem hs_mem
      apply Set.Subset.antisymm
      · rintro z ⟨hz_tri, hz_4⟩
        rcases hz_tri with rfl | rfl | rfl
        · exfalso
          rcases hz_4 with h | h | h | h <;>
            { have h1 := congrArg Prod.fst h
              have h2 := congrArg Prod.snd h
              simp [secTri, o2, q2] at h1 h2
              try linarith }
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro z (rfl | rfl)
        · exact ⟨by simp [secTri], hr_mem⟩
        · exact ⟨by simp [secTri], hs_mem⟩
    have hPushBase : ∀ (r s : ℝ), 0 ≤ r → r < s → s ≤ 1 →
        q2 r ∈ ({q2 0, q2 a, q2 c, q2 1} : Set (ℝ × ℝ)) →
        q2 s ∈ ({q2 0, q2 a, q2 c, q2 1} : Set (ℝ × ℝ)) →
        surfTriHull (mapTri ι (secTri r s)) ∩ segment ℝ p₁ p₂ =
          convexHull ℝ (surfTriVerts (mapTri ι (secTri r s)) ∩ {p₁, q_a, q_c, p₂}) ∧
        surfTriVerts (mapTri ι (secTri r s)) ∩ {p₁, q_a, q_c, p₂} = {ι (q2 r), ι (q2 s)} := by
      intro r s hr0 hrs hs1 hr_mem hs_mem
      have hVInter3D : surfTriVerts (mapTri ι (secTri r s)) ∩ {p₁, q_a, q_c, p₂} =
          {ι (q2 r), ι (q2 s)} := by
        rw [hMapVerts, ← hBase4Set, ← Set.image_inter hInj,
            hVertBaseInter2D r s hr_mem hs_mem, Set.image_pair]
      refine ⟨?_, hVInter3D⟩
      calc surfTriHull (mapTri ι (secTri r s)) ∩ segment ℝ p₁ p₂
          = (ι '' triHull2D (secTri r s)) ∩ (ι '' segment ℝ (q2 0) (q2 1)) := by
            rw [hMapHull, ← hι_p1, ← hι_p2, hMapSeg]
        _ = ι '' (triHull2D (secTri r s) ∩ segment ℝ (q2 0) (q2 1)) := (Set.image_inter hInj).symm
        _ = ι '' convexHull ℝ ({q2 r, q2 s} : Set (ℝ × ℝ)) := by
            rw [hSecBaseInter r s hr0 hrs hs1]
        _ = convexHull ℝ (ι '' ({q2 r, q2 s} : Set (ℝ × ℝ))) := AffineMap.image_convexHull ι _
        _ = convexHull ℝ ({ι (q2 r), ι (q2 s)} : Set R3) := by rw [Set.image_pair]
        _ = convexHull ℝ (surfTriVerts (mapTri ι (secTri r s)) ∩ {p₁, q_a, q_c, p₂}) := by
            rw [hVInter3D]
    
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · 
      refine ⟨List.cons_ne_nil _ _, ?_, ?_, ?_⟩
      · intro t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl
        · rw [← hMap_hi]; exact hDetPosNonCollinear p₀ p₁ p₂ hNC (secTri c 1) (hSecDet c 1 hc)
        · rw [← hMap_mid]; exact hDetPosNonCollinear p₀ p₁ p₂ hNC (secTri a c) (hSecDet a c hac)
        · rw [← hMap_lo]; exact hDetPosNonCollinear p₀ p₁ p₂ hNC (secTri 0 a) (hSecDet 0 a ha)
      · rw [List.pairwise_cons, List.pairwise_cons]
        refine ⟨?_, ⟨?_, List.pairwise_singleton _ _⟩⟩
        · intro t ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · rw [← hMap_hi, ← hMap_mid]
            exact (hPushDisj (secTri a c) (secTri c 1)
              (hSecDisj a c c 1 (le_of_lt ha) hac le_rfl hc le_rfl)).symm
          · rw [← hMap_hi, ← hMap_lo]
            exact (hPushDisj (secTri 0 a) (secTri c 1)
              (hSecDisj 0 a c 1 le_rfl ha (le_of_lt hac) hc le_rfl)).symm
        · intro t ht
          simp only [List.mem_singleton] at ht; subst ht
          rw [← hMap_mid, ← hMap_lo]
          exact (hPushDisj (secTri 0 a) (secTri a c)
            (hSecDisj 0 a a c le_rfl ha le_rfl hac (le_of_lt hc))).symm
      · intro t₁ ht₁ t₂ ht₂
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht₁ ht₂
        rcases ht₁ with rfl | rfl | rfl <;> rcases ht₂ with rfl | rfl | rfl
        · rw [Set.inter_self, Set.inter_self]; rfl
        · rw [Set.inter_comm (surfTriHull T_hi), Set.inter_comm (surfTriVerts T_hi),
              ← hMap_mid, ← hMap_hi]
          exact hPushPairInter (secTri a c) (secTri c 1)
            (hSecPairInter a c c 1 (le_of_lt ha) hac le_rfl hc le_rfl)
        · rw [Set.inter_comm (surfTriHull T_hi), Set.inter_comm (surfTriVerts T_hi),
              ← hMap_lo, ← hMap_hi]
          exact hPushPairInter (secTri 0 a) (secTri c 1)
            (hSecPairInter 0 a c 1 le_rfl ha (le_of_lt hac) hc le_rfl)
        · rw [← hMap_mid, ← hMap_hi]
          exact hPushPairInter (secTri a c) (secTri c 1)
            (hSecPairInter a c c 1 (le_of_lt ha) hac le_rfl hc le_rfl)
        · rw [Set.inter_self, Set.inter_self]; rfl
        · rw [Set.inter_comm (surfTriHull T_mid), Set.inter_comm (surfTriVerts T_mid),
              ← hMap_lo, ← hMap_mid]
          exact hPushPairInter (secTri 0 a) (secTri a c)
            (hSecPairInter 0 a a c le_rfl ha le_rfl hac (le_of_lt hc))
        · rw [← hMap_lo, ← hMap_hi]
          exact hPushPairInter (secTri 0 a) (secTri c 1)
            (hSecPairInter 0 a c 1 le_rfl ha (le_of_lt hac) hc le_rfl)
        · rw [← hMap_lo, ← hMap_mid]
          exact hPushPairInter (secTri 0 a) (secTri a c)
            (hSecPairInter 0 a a c le_rfl ha le_rfl hac (le_of_lt hc))
        · rw [Set.inter_self, Set.inter_self]; rfl
    · 
      rw [← hMap_parent, ← hMap_hi, ← hMap_mid, ← hMap_lo,
          hMapHull, hMapHull, hMapHull, hMapHull, ← Set.image_union, ← Set.image_union,
          hSecHull 0 1 le_rfl zero_lt_one le_rfl,
          hSecHull c 1 (by linarith) hc le_rfl,
          hSecHull a c (le_of_lt ha) hac (le_of_lt hc),
          hSecHull 0 a le_rfl ha (by linarith)]
      congr 1
      ext q
      simp only [secSet, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hq1, hq0, hq_le1⟩
        rcases le_total q.2 (a * (q.1 + q.2)) with hle_a | hge_a
        · right; exact ⟨hq1, hq0, hle_a⟩
        · rcases le_total q.2 (c * (q.1 + q.2)) with hle_c | hge_c
          · left; right; exact ⟨hq1, hge_a, hle_c⟩
          · left; left; exact ⟨hq1, hge_c, hq_le1⟩
      · rintro ((⟨hq1, hqc, hq_le1⟩ | ⟨hq1, hqa, hqc⟩) | ⟨hq1, hq0, hqa⟩)
        · exact ⟨hq1, by nlinarith, hq_le1⟩
        · exact ⟨hq1, by nlinarith, by nlinarith⟩
        · exact ⟨hq1, hq0, by nlinarith⟩
    · 
      rw [← hMap_hi, ← hMap_mid, ← hMap_qa_p2, hMapHull, hMapHull, hMapHull, ← Set.image_union,
          hSecHull c 1 (by linarith) hc le_rfl,
          hSecHull a c (le_of_lt ha) hac (le_of_lt hc),
          hSecHull a 1 (le_of_lt ha) (lt_trans hac hc) le_rfl]
      congr 1
      ext q
      simp only [secSet, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨hq1, hqc, hq_le1⟩ | ⟨hq1, hqa, hqc⟩)
        · exact ⟨hq1, by nlinarith, hq_le1⟩
        · exact ⟨hq1, hqa, by nlinarith⟩
      · rintro ⟨hq1, hqa, hq_le1⟩
        rcases le_total q.2 (c * (q.1 + q.2)) with hle_c | hge_c
        · right; exact ⟨hq1, hqa, hle_c⟩
        · left; exact ⟨hq1, hge_c, hq_le1⟩
    · 
      rw [← hMap_lo, ← hMap_mid, ← hMap_p1_qc, hMapHull, hMapHull, hMapHull, ← Set.image_union,
          hSecHull 0 a le_rfl ha (by linarith),
          hSecHull a c (le_of_lt ha) hac (le_of_lt hc),
          hSecHull 0 c le_rfl (lt_trans ha hac) (le_of_lt hc)]
      congr 1
      ext q
      simp only [secSet, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨hq1, hq0, hqa⟩ | ⟨hq1, hqa, hqc⟩)
        · exact ⟨hq1, hq0, by nlinarith⟩
        · exact ⟨hq1, by nlinarith, hqc⟩
      · rintro ⟨hq1, hq0, hqc⟩
        rcases le_total q.2 (a * (q.1 + q.2)) with hle_a | hge_a
        · left; exact ⟨hq1, hq0, hle_a⟩
        · right; exact ⟨hq1, hge_a, hqc⟩
    · 
      have hSubParent : ∀ (r s : ℝ), 0 ≤ r → r < s → s ≤ 1 →
          surfTriHull (mapTri ι (secTri r s)) ⊆ surfTriHull (p₀, p₁, p₂) := by
        intro r s hr0 hrs hs1
        rw [← hMap_parent, hMapHull, hMapHull, Set.image_subset_image_iff hInj,
            hSecHull r s hr0 hrs hs1, hSecHull 0 1 le_rfl zero_lt_one le_rfl]
        rintro q ⟨hq1, hqr, hqs⟩
        exact ⟨hq1, by nlinarith, by nlinarith⟩
      intro A hA
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
      rcases hA with rfl | rfl | rfl
      · 
        rw [← hMap_hi]
        obtain ⟨hBaseEq, hBaseV⟩ := hPushBase c 1 (by linarith) hc le_rfl (by simp) (by simp)
        refine ⟨hSubParent c 1 (by linarith) hc le_rfl, ?_, ?_, hBaseEq, ?_, ?_, ?_⟩
        · simpa only [hι_p1] using hPushRay c 1 0 (by linarith) hc le_rfl
            (Or.inr (Or.inr (Or.inl (lt_trans ha hac))))
        · simpa only [hι_p2] using hPushRay c 1 1 (by linarith) hc le_rfl (Or.inr (Or.inl rfl))
        · right; right; rw [hBaseV, hι_qc, hι_p2]
        · simpa only [hι_qc] using hPushRay c 1 c (by linarith) hc le_rfl (Or.inl rfl)
        · simpa only [hι_qa] using hPushRay c 1 a (by linarith) hc le_rfl
            (Or.inr (Or.inr (Or.inl hac)))
      · 
        rw [← hMap_mid]
        obtain ⟨hBaseEq, hBaseV⟩ := hPushBase a c (le_of_lt ha) hac (le_of_lt hc)
          (by simp) (by simp)
        refine ⟨hSubParent a c (le_of_lt ha) hac (le_of_lt hc), ?_, ?_, hBaseEq, ?_, ?_, ?_⟩
        · simpa only [hι_p1] using hPushRay a c 0 (le_of_lt ha) hac (le_of_lt hc)
            (Or.inr (Or.inr (Or.inl ha)))
        · simpa only [hι_p2] using hPushRay a c 1 (le_of_lt ha) hac (le_of_lt hc)
            (Or.inr (Or.inr (Or.inr hc)))
        · right; left; rw [hBaseV, hι_qa, hι_qc]
        · simpa only [hι_qc] using hPushRay a c c (le_of_lt ha) hac (le_of_lt hc)
            (Or.inr (Or.inl rfl))
        · simpa only [hι_qa] using hPushRay a c a (le_of_lt ha) hac (le_of_lt hc) (Or.inl rfl)
      · 
        rw [← hMap_lo]
        obtain ⟨hBaseEq, hBaseV⟩ := hPushBase 0 a le_rfl ha (by linarith) (by simp) (by simp)
        refine ⟨hSubParent 0 a le_rfl ha (by linarith), ?_, ?_, hBaseEq, ?_, ?_, ?_⟩
        · simpa only [hι_p1] using hPushRay 0 a 0 le_rfl ha (by linarith) (Or.inl rfl)
        · simpa only [hι_p2] using hPushRay 0 a 1 le_rfl ha (by linarith)
            (Or.inr (Or.inr (Or.inr (lt_trans hac hc))))
        · left; rw [hBaseV, hι_p1, hι_qa]
        · simpa only [hι_qc] using hPushRay 0 a c le_rfl ha (by linarith)
            (Or.inr (Or.inr (Or.inr hac)))
        · simpa only [hι_qa] using hPushRay 0 a a le_rfl ha (by linarith) (Or.inr (Or.inl rfl))

  exact ⟨hConj1, @hHull2 R3 _ _, hConj3, hConj4⟩

