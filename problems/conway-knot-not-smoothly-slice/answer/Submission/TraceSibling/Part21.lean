import ChallengeDeps
import Mathlib
import Submission.Shared.Part06
import Submission.TraceSibling.Part20

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem frame6_bandsum_poly_to_frame7_avoid_chain (G₆ : Knot)
    (hG6 : G₆.curve = smoothCornerRound frame6GreenVerts (1 / 1024 : ℝ)) :
    IsSimplePoly frame6BandSumVerts ∧
    ValidRoundingRadius frame6BandSumVerts (1 / 4096 : ℝ) ∧
    IsSimplePoly frame7BlueVerts ∧
    ValidRoundingRadius frame7BlueVerts (1 / 4096 : ℝ) ∧
    Disjoint (plPolyImage frame6BandSumVerts) (rbgTorus3 ∪ Set.range G₆.curve) ∧
    (∀ k : Fin frame6BandSumVerts.length,
      Disjoint (cornerTri frame6BandSumVerts (1 / 4096 : ℝ) k)
        (rbgTorus3 ∪ Set.range G₆.curve)) ∧
    (∀ k : Fin frame7BlueVerts.length,
      Disjoint (cornerTri frame7BlueVerts (1 / 4096 : ℝ) k)
        (rbgTorus3 ∪ Set.range G₆.curve)) ∧
    Relation.ReflTransGen (AvoidPLStep (rbgTorus3 ∪ Set.range G₆.curve))
      frame6BandSumVerts frame7BlueVerts :=
by
  have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
  have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
  have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl
  have hAddC : ∀ (u v : R3) (j : Fin 3), (u + v) j = u j + v j := fun _ _ _ => rfl
  have hSmulC : ∀ (r : ℝ) (u : R3) (j : Fin 3), (r • u) j = r * u j := fun _ _ _ => rfl
  have hModSucc : ∀ (k n : ℕ), k < n → ((k + 1) % n + 1) % n = (k + 2) % n := by
    intro k n hk
    by_cases hk1 : k + 1 < n
    · rw [Nat.mod_eq_of_lt hk1]
    · have hkn : k + 1 = n := by omega
      have hk2 : k + 2 = 1 + n := by omega
      rw [hkn, Nat.mod_self, zero_add, hk2, Nat.add_mod_right]
  have hModPrevSucc : ∀ (k n : ℕ), k < n → ((k + n - 1) % n + 1) % n = k := by
    intro k n hk
    by_cases hk0 : k = 0
    · subst hk0
      have hn1 : n - 1 < n := by omega
      have hn2 : n - 1 + 1 = n := by omega
      simp only [zero_add, Nat.mod_eq_of_lt hn1, hn2, Nat.mod_self]
    · have hk1 : k + n - 1 = (k - 1) + n := by omega
      have hklt : k - 1 < n := by omega
      have hk2 : k - 1 + 1 = k := by omega
      rw [hk1, Nat.add_mod_right, Nat.mod_eq_of_lt hklt, hk2, Nat.mod_eq_of_lt hk]
  
  have hPlDecomp : ∀ (W : List R3) (t : ℝ) (q : ℤ) (k : ℕ) (α : ℝ),
      3 ≤ W.length →
      ∀ (hk : k < W.length),
      0 ≤ α → α < 1 →
      t = (W.length : ℝ) * (q : ℝ) + (k : ℝ) + α →
      plCurve W t =
        (1 - α) • W[k]'hk +
        α • W[(k + 1) % W.length]'(Nat.mod_lt _ (by omega)) := by
    intro W t q k α hW hk hα0 hα1 ht
    have hne : W.length ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (W.length : ℝ) := by exact_mod_cast (show 0 < W.length by omega)
    have hk_le : (k : ℝ) + 1 ≤ (W.length : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hk)
    let s₀ : ℝ := (k : ℝ) + α
    have hs₀_lo : 0 ≤ s₀ := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      dsimp [s₀]; linarith
    have hs₀_hi : s₀ < (W.length : ℝ) := by dsimp [s₀]; linarith
    have hfl1 : Int.floor (t / (W.length : ℝ)) = q := by
      rw [Int.floor_eq_iff]
      constructor
      · rw [le_div_iff₀ hn_pos]; linarith
      · rw [div_lt_iff₀ hn_pos]; linarith
    have hs_eq : t - (W.length : ℝ) * (Int.floor (t / (W.length : ℝ)) : ℝ) = s₀ := by
      rw [hfl1]; dsimp [s₀]; linarith
    have hfl2 : Int.floor s₀ = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      dsimp [s₀]
      constructor <;> [push_cast; push_cast] <;> linarith
    unfold plCurve
    rw [dif_neg hne]
    dsimp only []
    simp only [hs_eq, hfl2, Int.toNat_natCast, Nat.mod_eq_of_lt hk]
    have hα_eq : s₀ - (k : ℝ) = α := by dsimp [s₀]; ring
    simp only [hα_eq]
  have hPlIco : ∀ (W : List R3) (t : ℝ),
      3 ≤ W.length →
      t ∈ Set.Ico (0 : ℝ) (W.length : ℝ) →
      ∃ (k : ℕ) (hk : k < W.length) (α : ℝ),
        0 ≤ α ∧ α < 1 ∧ t = (k : ℝ) + α ∧
        plCurve W t =
          (1 - α) • W[k]'hk +
          α • W[(k + 1) % W.length]'(Nat.mod_lt _ (by omega)) := by
    intro W t hW ht
    let m : ℤ := Int.floor t
    have hm0 : 0 ≤ m := Int.floor_nonneg.mpr ht.1
    have hmlt : m < (W.length : ℤ) := Int.floor_lt.mpr (by exact_mod_cast ht.2)
    let k : ℕ := m.toNat
    have hkm : (k : ℤ) = m := Int.toNat_of_nonneg hm0
    have hk : k < W.length := by omega
    have hkr : (k : ℝ) = (m : ℝ) := by exact_mod_cast hkm
    let α : ℝ := t - (k : ℝ)
    have hα0 : 0 ≤ α := by
      have := Int.floor_le t
      dsimp [α]; linarith
    have hα1 : α < 1 := by
      have := Int.lt_floor_add_one t
      dsimp [α]; linarith
    have ht_eq : t = (k : ℝ) + α := by dsimp [α]; ring
    refine ⟨k, hk, α, hα0, hα1, ht_eq, ?_⟩
    exact hPlDecomp W t 0 k α hW hk hα0 hα1 (by simp [ht_eq])
  have hMemSeg : ∀ (a b : R3) (α : ℝ), 0 ≤ α → α ≤ 1 →
      (1 - α) • a + α • b ∈ segment ℝ a b := by
    intro a b α h0 h1
    exact ⟨1 - α, α, by linarith, h0, by ring, rfl⟩
  have hImgEqEdge : ∀ (W : List R3), 3 ≤ W.length → plPolyImage W = plEdgeUnion W := by
    intro W hW
    apply Set.Subset.antisymm
    · rintro y ⟨t, ht, rfl⟩
      obtain ⟨k, hk, α, hα0, hα1, _, hpc⟩ := hPlIco W t hW ht
      rw [hpc]
      exact Set.mem_iUnion.mpr ⟨⟨k, hk⟩, hMemSeg _ _ α hα0 (le_of_lt hα1)⟩
    · intro y hy
      rcases Set.mem_iUnion.mp hy with ⟨i, hseg⟩
      rcases hseg with ⟨a, b, ha, hb, hab, rfl⟩
      have ha_eq : a = 1 - b := by linarith
      subst ha_eq
      have hb1 : b ≤ 1 := by linarith
      rcases lt_or_eq_of_le hb1 with hblt | rfl
      · let t : ℝ := (i.val : ℝ) + b
        have hi_le : (i.val : ℝ) + 1 ≤ (W.length : ℝ) := by
          exact_mod_cast (Nat.succ_le_of_lt i.isLt)
        have ht_mem : t ∈ Set.Ico (0 : ℝ) (W.length : ℝ) := by
          have : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg i.val
          exact ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
        refine ⟨t, ht_mem, ?_⟩
        exact hPlDecomp W t 0 i.val b hW i.isLt hb hblt (by dsimp [t]; ring)
      · simp only [sub_self, zero_smul, one_smul, zero_add]
        let j : ℕ := (i.val + 1) % W.length
        have hj : j < W.length := Nat.mod_lt _ (by omega)
        let t : ℝ := (j : ℝ)
        have ht_mem : t ∈ Set.Ico (0 : ℝ) (W.length : ℝ) :=
          ⟨Nat.cast_nonneg j, by dsimp [t]; exact_mod_cast hj⟩
        refine ⟨t, ht_mem, ?_⟩
        have hpc := hPlDecomp W t 0 j 0 hW hj le_rfl zero_lt_one (by dsimp [t]; ring)
        simpa using hpc
  have hSimpOfSeg : ∀ (W : List R3), SegmentSimple W → IsSimplePoly W := by
    rintro W ⟨hW, hNe, hAdj, hDisj⟩
    refine ⟨hW, ?_⟩
    intro s hs t ht heq
    obtain ⟨ks, hks, αs, hαs0, hαs1, hs_eq, hpcs⟩ := hPlIco W s hW hs
    obtain ⟨kt, hkt, αt, hαt0, hαt1, ht_eq, hpct⟩ := hPlIco W t hW ht
    let is_fin : Fin W.length := ⟨ks, hks⟩
    let it_fin : Fin W.length := ⟨kt, hkt⟩
    have hxs_mem : plCurve W s ∈
        segment ℝ (W[ks]'hks) (W[(ks + 1) % W.length]'(Nat.mod_lt _ (by omega))) := by
      rw [hpcs]; exact hMemSeg _ _ αs hαs0 (le_of_lt hαs1)
    have hxt_mem : plCurve W s ∈
        segment ℝ (W[kt]'hkt) (W[(kt + 1) % W.length]'(Nat.mod_lt _ (by omega))) := by
      rw [heq, hpct]; exact hMemSeg _ _ αt hαt0 (le_of_lt hαt1)
    by_cases h1 : ks = kt
    · subst h1
      rw [hpcs, hpct] at heq
      have hdiff : (αs - αt) • (W[(ks + 1) % W.length]'(Nat.mod_lt _ (by omega)) - W[ks]'hks) = 0 := by
        calc (αs - αt) • (W[(ks + 1) % W.length]'(Nat.mod_lt _ (by omega)) - W[ks]'hks)
            = ((1 - αs) • W[ks]'hks + αs • W[(ks + 1) % W.length]'(Nat.mod_lt _ (by omega))) -
              ((1 - αt) • W[ks]'hks + αt • W[(ks + 1) % W.length]'(Nat.mod_lt _ (by omega))) := by
                module
          _ = 0 := sub_eq_zero.mpr heq
      rcases smul_eq_zero.mp hdiff with hα_eq | hv_eq
      · rw [hs_eq, ht_eq, sub_eq_zero.mp hα_eq]
      · exact False.elim (hNe is_fin (sub_eq_zero.mp hv_eq).symm)
    · by_cases h2 : (ks + 1) % W.length = kt
      · have hmod2 : (kt + 1) % W.length = (ks + 2) % W.length := by
          rw [← h2]; exact hModSucc ks W.length hks
        have he1 : W[(ks + 1) % W.length]'(Nat.mod_lt _ (by omega)) = W[kt]'hkt := by
          simp only [h2]
        have he2 : W[(ks + 2) % W.length]'(Nat.mod_lt _ (by omega)) =
            W[(kt + 1) % W.length]'(Nat.mod_lt _ (by omega)) := by
          simp only [hmod2]
        have hxt_mem' : plCurve W s ∈
            segment ℝ (W[(ks + 1) % W.length]'(Nat.mod_lt _ (by omega)))
              (W[(ks + 2) % W.length]'(Nat.mod_lt _ (by omega))) := by
          rw [he1, he2]; exact hxt_mem
        have hpt_eq : plCurve W s = W[(ks + 1) % W.length]'(Nat.mod_lt _ (by omega)) :=
          hAdj is_fin ⟨hxs_mem, hxt_mem'⟩
        rw [hpcs] at hpt_eq
        have hdiff : (1 - αs) • (W[ks]'hks - W[(ks + 1) % W.length]'(Nat.mod_lt _ (by omega))) = 0 := by
          calc (1 - αs) • (W[ks]'hks - W[(ks + 1) % W.length]'(Nat.mod_lt _ (by omega)))
              = ((1 - αs) • W[ks]'hks + αs • W[(ks + 1) % W.length]'(Nat.mod_lt _ (by omega))) -
                W[(ks + 1) % W.length]'(Nat.mod_lt _ (by omega)) := by module
            _ = 0 := sub_eq_zero.mpr hpt_eq
        rcases smul_eq_zero.mp hdiff with h1s | hv_eq
        · linarith
        · exact False.elim (hNe is_fin (sub_eq_zero.mp hv_eq))
      · by_cases h3 : (kt + 1) % W.length = ks
        · have hmod2 : (ks + 1) % W.length = (kt + 2) % W.length := by
            rw [← h3]; exact hModSucc kt W.length hkt
        
          have he1 : W[(kt + 1) % W.length]'(Nat.mod_lt _ (by omega)) = W[ks]'hks := by
            simp only [h3]
          have he2 : W[(kt + 2) % W.length]'(Nat.mod_lt _ (by omega)) =
              W[(ks + 1) % W.length]'(Nat.mod_lt _ (by omega)) := by
            simp only [hmod2]
          have hxs_mem' : plCurve W s ∈
              segment ℝ (W[(kt + 1) % W.length]'(Nat.mod_lt _ (by omega)))
                (W[(kt + 2) % W.length]'(Nat.mod_lt _ (by omega))) := by
            rw [he1, he2]; exact hxs_mem
          have hpt_eq : plCurve W t = W[(kt + 1) % W.length]'(Nat.mod_lt _ (by omega)) := by
            rw [← heq]; exact hAdj it_fin ⟨hxt_mem, hxs_mem'⟩
          rw [hpct] at hpt_eq
          have hdiff : (1 - αt) • (W[kt]'hkt - W[(kt + 1) % W.length]'(Nat.mod_lt _ (by omega))) = 0 := by
            calc (1 - αt) • (W[kt]'hkt - W[(kt + 1) % W.length]'(Nat.mod_lt _ (by omega)))
                = ((1 - αt) • W[kt]'hkt + αt • W[(kt + 1) % W.length]'(Nat.mod_lt _ (by omega))) -
                  W[(kt + 1) % W.length]'(Nat.mod_lt _ (by omega)) := by module
              _ = 0 := sub_eq_zero.mpr hpt_eq
          rcases smul_eq_zero.mp hdiff with h1t | hv_eq
          · linarith
          · exact False.elim (hNe it_fin (sub_eq_zero.mp hv_eq))
        · exact False.elim (Set.disjoint_left.mp (hDisj is_fin it_fin h1 h2 h3) hxs_mem hxt_mem)
  
  have hPlPlus : ∀ (W : List R3) (k : ℕ) (hk : k < W.length) (ε : ℝ),
      3 ≤ W.length → 0 < ε → ε < 1 →
      plCurve W ((k : ℝ) + ε) =
        (1 - ε) • W[k]'hk + ε • W[(k + 1) % W.length]'(Nat.mod_lt _ (by omega)) := by
    intro W k hk ε hW hε0 hε1
    exact hPlDecomp W ((k : ℝ) + ε) 0 k ε hW hk (le_of_lt hε0) hε1 (by ring)
  have hPlOneMinus : ∀ (W : List R3) (j : ℕ) (hj : j < W.length) (ε : ℝ),
      3 ≤ W.length → 0 < ε → ε < 1 →
      plCurve W ((j : ℝ) + 1 - ε) =
        ε • W[j]'hj + (1 - ε) • W[(j + 1) % W.length]'(Nat.mod_lt _ (by omega)) := by
    intro W j hj ε hW hε0 hε1
    have hpc := hPlDecomp W ((j : ℝ) + 1 - ε) 0 j (1 - ε) hW hj (by linarith) (by linarith) (by ring)
    have h1 : 1 - (1 - ε) = ε := by ring
    simpa [h1] using hpc
  have hPlMinus : ∀ (W : List R3) (k : ℕ) (hk : k < W.length) (ε : ℝ),
      3 ≤ W.length → 0 < ε → ε < 1 →
      plCurve W ((k : ℝ) - ε) =
        ε • W[(k + W.length - 1) % W.length]'(Nat.mod_lt _ (by omega)) +
        (1 - ε) • W[k]'hk := by
    intro W k hk ε hW hε0 hε1
    let kp : ℕ := (k + W.length - 1) % W.length
    have hkp : kp < W.length := Nat.mod_lt _ (by omega)
    have hkp_succ : (kp + 1) % W.length = k := hModPrevSucc k W.length hk
    have hw_succ : W[(kp + 1) % W.length]'(Nat.mod_lt _ (by omega)) = W[k]'hk := by
      simp only [hkp_succ]
    by_cases hk0 : k = 0
    · subst hk0
      have hkp_eq : kp = W.length - 1 := by
        dsimp [kp]; rw [zero_add]
        exact Nat.mod_eq_of_lt (show W.length - 1 < W.length by omega)
      have hcast : ((kp : ℕ) : ℝ) = (W.length : ℝ) - 1 := by
        rw [hkp_eq, Nat.cast_sub (by omega), Nat.cast_one]
      have hpc := hPlDecomp W ((0 : ℝ) - ε) (-1) kp (1 - ε) hW hkp (by linarith) (by linarith)
        (by rw [hcast]; push_cast; ring)
      have h1 : 1 - (1 - ε) = ε := by ring
      rw [h1, hw_succ] at hpc
      simpa [kp] using hpc
    · have hkp_eq : kp = k - 1 := by
        dsimp [kp]
        have hk1 : k + W.length - 1 = (k - 1) + W.length := by omega
        rw [hk1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hcast : ((kp : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [hkp_eq, Nat.cast_sub (by omega), Nat.cast_one]
      have hpc := hPlDecomp W ((k : ℝ) - ε) 0 kp (1 - ε) hW hkp (by linarith) (by linarith)
        (by rw [hcast]; ring)
      have h1 : 1 - (1 - ε) = ε := by ring
      rw [h1, hw_succ] at hpc
      simpa [kp] using hpc
  
  have hBary3Mem : ∀ (p₁ p₂ p₃ : R3) (w₁ w₂ w₃ : ℝ),
      0 ≤ w₁ → 0 ≤ w₂ → 0 ≤ w₃ → w₁ + w₂ + w₃ = 1 →
      w₁ • p₁ + w₂ • p₂ + w₃ • p₃ ∈ convexHull ℝ ({p₁, p₂, p₃} : Set R3) := by
    intro p₁ p₂ p₃ w₁ w₂ w₃ hw1 hw2 hw3 hsum
    have hconv : Convex ℝ (convexHull ℝ ({p₁, p₂, p₃} : Set R3)) := convex_convexHull ℝ _
    have hp1 : p₁ ∈ convexHull ℝ ({p₁, p₂, p₃} : Set R3) := subset_convexHull ℝ _ (by simp)
    have hp2 : p₂ ∈ convexHull ℝ ({p₁, p₂, p₃} : Set R3) := subset_convexHull ℝ _ (by simp)
    have hp3 : p₃ ∈ convexHull ℝ ({p₁, p₂, p₃} : Set R3) := subset_convexHull ℝ _ (by simp)
    by_cases h12 : w₁ + w₂ = 0
    · have hw1_0 : w₁ = 0 := by linarith
      have hw2_0 : w₂ = 0 := by linarith
      have hw3_1 : w₃ = 1 := by linarith
      simpa [hw1_0, hw2_0, hw3_1] using hp3
    · have h12_pos : 0 < w₁ + w₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
      let q : R3 := (w₁ / (w₁ + w₂)) • p₁ + (w₂ / (w₁ + w₂)) • p₂
      have hq : q ∈ convexHull ℝ ({p₁, p₂, p₃} : Set R3) :=
        hconv hp1 hp2 (div_nonneg hw1 (le_of_lt h12_pos)) (div_nonneg hw2 (le_of_lt h12_pos))
          (by rw [← add_div, div_self h12])
      have hcomb : (w₁ + w₂) • q + w₃ • p₃ ∈ convexHull ℝ ({p₁, p₂, p₃} : Set R3) :=
        hconv hq hp3 (le_of_lt h12_pos) hw3 hsum
      have heq : (w₁ + w₂) • q + w₃ • p₃ = w₁ • p₁ + w₂ • p₂ + w₃ • p₃ := by
        dsimp [q]
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12, mul_div_cancel₀ _ h12]
      rwa [heq] at hcomb
  have hSubAvoid : rbgTorus3 ∪ Set.range G₆.curve ⊆ bsAvoidEnvG6 := by
    let g : ℝ → ℝ := fun σ => 2 * symmStep ((σ + 1) / 2) - 1
    have hst_cont : Continuous Real.smoothTransition :=
      (Real.smoothTransition.contDiff (n := (0 : ℕ))).continuous
    have hsym_cont : Continuous symmStep := by
      unfold symmStep
      exact ((hst_cont.add continuous_const).sub
        (hst_cont.comp (continuous_const.sub continuous_id))).div_const 2
    have hg_cont : Continuous g :=
      (continuous_const.mul (hsym_cont.comp ((continuous_id.add continuous_const).div_const 2))).sub
        continuous_const
    have hg_int : ∀ a b : ℝ, IntervalIntegrable g MeasureTheory.volume a b :=
      fun a b => hg_cont.intervalIntegrable a b
    have hg_bd : ∀ σ : ℝ, -1 ≤ g σ ∧ g σ ≤ 1 := by
      intro σ
      have h0a := Real.smoothTransition.nonneg ((σ + 1) / 2)
      have h1a := Real.smoothTransition.le_one ((σ + 1) / 2)
      have h0b := Real.smoothTransition.nonneg (1 - (σ + 1) / 2)
      have h1b := Real.smoothTransition.le_one (1 - (σ + 1) / 2)
      dsimp [g, symmStep]
      constructor <;> linarith
    have hg_le_neg1 : ∀ σ : ℝ, σ ≤ -1 → g σ = -1 := by
      intro σ hσ
      have h1 : Real.smoothTransition ((σ + 1) / 2) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      have h2 : Real.smoothTransition (1 - (σ + 1) / 2) = 1 :=
        Real.smoothTransition.one_of_one_le (by linarith)
      dsimp [g, symmStep]; rw [h1, h2]; ring
    have hg_ge_pos1 : ∀ σ : ℝ, 1 ≤ σ → g σ = 1 := by
      intro σ hσ
      have h1 : Real.smoothTransition ((σ + 1) / 2) = 1 :=
        Real.smoothTransition.one_of_one_le (by linarith)
      have h2 : Real.smoothTransition (1 - (σ + 1) / 2) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      dsimp [g, symmStep]; rw [h1, h2]; ring
    have hg_odd : ∀ σ : ℝ, g (-σ) = -g σ := by
      intro σ
      have ha : (-σ + 1) / 2 = 1 - (σ + 1) / 2 := by ring
      have hb : 1 - (1 - (σ + 1) / 2) = (σ + 1) / 2 := by ring
      dsimp [g, symmStep]; rw [ha, hb]; ring
    have hg_int0 : ∫ σ in (-1 : ℝ)..1, g σ = 0 := by
      have hneg := intervalIntegral.integral_comp_neg g (a := (-1 : ℝ)) (b := (1 : ℝ))
      have hcongr : (∫ σ in (-1 : ℝ)..1, g (-σ)) = -(∫ σ in (-1 : ℝ)..1, g σ) := by
        simp_rw [hg_odd]
        exact intervalIntegral.integral_neg
      rw [hcongr] at hneg
      norm_num at hneg
      linarith
    have hAbsNeg : ∀ w : ℝ, w ≤ -1 → smoothAbsUnit w = -w := by
      intro w hw
      change 1 + ∫ σ in (-1 : ℝ)..w, g σ = -w
      rw [intervalIntegral.integral_symm w (-1 : ℝ)]
      have hcongr : (∫ σ in w..(-1 : ℝ), g σ) = ∫ _ in w..(-1 : ℝ), (-1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro σ hσ
        rw [Set.uIcc_of_le hw] at hσ
        exact hg_le_neg1 σ hσ.2
      rw [hcongr, intervalIntegral.integral_const]
      simp [smul_eq_mul]
    have hAbsPos : ∀ w : ℝ, 1 ≤ w → smoothAbsUnit w = w := by
      intro w hw
      change 1 + ∫ σ in (-1 : ℝ)..w, g σ = w
      rw [← intervalIntegral.integral_add_adjacent_intervals (hg_int (-1) 1) (hg_int 1 w), hg_int0, zero_add]
      have hcongr : (∫ σ in (1 : ℝ)..w, g σ) = ∫ _ in (1 : ℝ)..w, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro σ hσ
        rw [Set.uIcc_of_le hw] at hσ
        exact hg_ge_pos1 σ hσ.1
      rw [hcongr, intervalIntegral.integral_const]
      simp [smul_eq_mul]
    have hAbsMid : ∀ w : ℝ, -1 ≤ w → w ≤ 1 → |w| ≤ smoothAbsUnit w ∧ smoothAbsUnit w ≤ 3 := by
      intro w hw1 hw2
      have hlo1 : (∫ _ in (-1 : ℝ)..w, (-1 : ℝ)) ≤ ∫ σ in (-1 : ℝ)..w, g σ :=
        intervalIntegral.integral_mono_on hw1 intervalIntegrable_const (hg_int (-1) w)
          (fun σ hσ => (hg_bd σ).1)
      have hhi1 : (∫ σ in (-1 : ℝ)..w, g σ) ≤ ∫ _ in (-1 : ℝ)..w, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hw1 (hg_int (-1) w) intervalIntegrable_const
          (fun σ hσ => (hg_bd σ).2)
      have hadj := intervalIntegral.integral_add_adjacent_intervals (hg_int (-1) w) (hg_int w 1)
      rw [hg_int0] at hadj
      have hhi2 : (∫ σ in w..(1 : ℝ), g σ) ≤ ∫ _ in w..(1 : ℝ), (1 : ℝ) :=
        intervalIntegral.integral_mono_on hw2 (hg_int w 1) intervalIntegrable_const
          (fun σ hσ => (hg_bd σ).2)
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hlo1 hhi1 hhi2
      change |w| ≤ 1 + (∫ σ in (-1 : ℝ)..w, g σ) ∧ 1 + (∫ σ in (-1 : ℝ)..w, g σ) ≤ 3
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith⟩
    intro x hx
    rcases hx with hxT | hxG
    · exact Or.inl (Or.inl hxT)
    · rw [hG6] at hxG
      rcases hxG with ⟨t, rfl⟩
      let V : List R3 := frame6GreenVerts
      have hVlen : V.length = 4 := by
        dsimp [V, frame6GreenVerts]; rw [List.length_map]; rfl
      have hV3 : 3 ≤ V.length := by omega
      have hVne : V.length ≠ 0 := by omega
      let ε : ℝ := 1 / 1024
      let η : ℝ := 3 / 1024
      let n : ℕ := V.length
      let s : ℝ := (n : ℝ) * t / (2 * Real.pi)
      let k : ℤ := Int.floor (s + 1 / 2)
      let u : ℝ := s - (k : ℝ)
      let idx : ℕ := (k % (n : ℤ)).toNat
      have hn_z : (0 : ℤ) < (n : ℤ) := by exact_mod_cast (show 0 < n by omega)
      have hmod0 : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k (by omega)
      have hmodlt : k % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos k hn_z
      have hidx_z : (idx : ℤ) = k % (n : ℤ) := Int.toNat_of_nonneg hmod0
      have hidx : idx < n := by omega
      have hu_lo : -(1 / 2 : ℝ) ≤ u := by
        have := Int.floor_le (s + 1 / 2)
        dsimp [u, k]; linarith
      have hu_hi : u ≤ (1 / 2 : ℝ) := by
        have := Int.lt_floor_add_one (s + 1 / 2)
        dsimp [u, k]; linarith
      let v_prev : R3 := V[(idx + n - 1) % n]'(Nat.mod_lt _ (by omega))
      let v_curr : R3 := V[idx]'hidx
      let v_next : R3 := V[(idx + 1) % n]'(Nat.mod_lt _ (by omega))
      have hscr : smoothCornerRound V ε t =
          v_curr + (u / 2) • ((v_curr - v_prev) + (v_next - v_curr)) +
            (smoothAbs ε u / 2) • ((v_next - v_curr) - (v_curr - v_prev)) := by
        unfold smoothCornerRound
        rw [dif_neg hVne]
        have hv_curr : V[idx % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hVne)) = v_curr := by
          have hm : idx % V.length = idx := Nat.mod_eq_of_lt hidx
          simp only [hm, v_curr]
        exact congr_arg₂ (· + ·)
          (congr_arg₂ (· + ·) hv_curr
            (congr_arg (fun w => (u / 2) • w)
              (congr_arg₂ (· + ·) (congr_arg₂ (· - ·) hv_curr rfl)
                (congr_arg₂ (· - ·) rfl hv_curr))))
          (congr_arg (fun w => (smoothAbs ε u / 2) • w)
            (congr_arg₂ (· - ·) (congr_arg₂ (· - ·) rfl hv_curr)
              (congr_arg₂ (· - ·) hv_curr rfl)))
      have hε_not_le : ¬ (ε ≤ 0) := by dsimp [ε]; norm_num
      have hε_pos : 0 < ε := by dsimp [ε]; norm_num
      by_cases hu1 : u ≤ -ε
      · have hw : u / ε ≤ -1 := (div_le_iff₀ hε_pos).mpr (by linarith)
        have hsa : smoothAbs ε u = -u := by
          unfold smoothAbs; rw [if_neg hε_not_le, hAbsNeg (u / ε) hw]
          dsimp [ε]; ring
        have hpt : smoothCornerRound V ε t = (1 - (1 + u)) • v_prev + (1 + u) • v_curr := by
          rw [hscr, hsa]; module
        let jp : ℕ := (idx + n - 1) % n
        have hjp : jp < n := Nat.mod_lt _ (by omega)
        have hjp_succ : (jp + 1) % n = idx := hModPrevSucc idx n hidx
        left; right
        refine Set.mem_iUnion.mpr ⟨⟨jp, hjp⟩, ?_⟩
        have hseg : smoothCornerRound V ε t ∈ segment ℝ v_prev v_curr := by
          rw [hpt]; exact hMemSeg v_prev v_curr (1 + u) (by linarith) (by dsimp [ε] at hu1; linarith)
        have hv_eq : V[(jp + 1) % V.length]'(Nat.mod_lt _ (by omega)) = v_curr := by
          dsimp [n] at hjp_succ
          simp only [hjp_succ, v_curr]
        change smoothCornerRound V ε t ∈
          segment ℝ v_prev (V[(jp + 1) % V.length]'(Nat.mod_lt _ (by omega)))
        rwa [hv_eq]
      · by_cases hu2 : ε ≤ u
        · have hw : 1 ≤ u / ε := (le_div_iff₀ hε_pos).mpr (by linarith)
          have hsa : smoothAbs ε u = u := by
            unfold smoothAbs; rw [if_neg hε_not_le, hAbsPos (u / ε) hw]
            dsimp [ε]; ring
          have hpt : smoothCornerRound V ε t = (1 - u) • v_curr + u • v_next := by
            rw [hscr, hsa]; module
          left; right
          refine Set.mem_iUnion.mpr ⟨⟨idx, hidx⟩, ?_⟩
          rw [hpt]
          exact hMemSeg v_curr v_next u (by dsimp [ε] at hu2; linarith) (by linarith)
        · have hw_lo : -1 ≤ u / ε := (le_div_iff₀ hε_pos).mpr (by linarith)
          have hw_hi : u / ε ≤ 1 := (div_le_iff₀ hε_pos).mpr (by linarith)
          obtain ⟨habs_lo, habs_hi⟩ := hAbsMid (u / ε) hw_lo hw_hi
          let a : ℝ := smoothAbs ε u
          have ha_eq : a = ε * smoothAbsUnit (u / ε) := by
            dsimp [a]; unfold smoothAbs; rw [if_neg hε_not_le]
          have ha_ge : |u| ≤ a := by
            have h1 : |u / ε| = |u| / ε := by rw [abs_div, abs_of_pos hε_pos]
            rw [h1, div_le_iff₀ hε_pos] at habs_lo
            rw [ha_eq]; linarith
          have ha_le : a ≤ η := by
            rw [ha_eq]; dsimp [ε, η] at habs_hi ⊢; linarith
          have hu_abs := le_abs_self u
          have hnu_abs := neg_le_abs u
          have hη0 : 0 < η := by dsimp [η]; norm_num
          have hη1 : η < 1 := by dsimp [η]; norm_num
          have hp_minus : plCurve V ((idx : ℝ) - η) = η • v_prev + (1 - η) • v_curr :=
            hPlMinus V idx hidx η hV3 hη0 hη1
          have hp_plus : plCurve V ((idx : ℝ) + η) = (1 - η) • v_curr + η • v_next :=
            hPlPlus V idx hidx η hV3 hη0 hη1
          let w₁ : ℝ := (a - u) / (2 * η)
          let w₂ : ℝ := 1 - a / η
          let w₃ : ℝ := (a + u) / (2 * η)
          have hw1 : 0 ≤ w₁ := div_nonneg (by linarith) (by linarith)
          have hw2 : 0 ≤ w₂ := by
            rw [sub_nonneg, div_le_one hη0]; exact ha_le
          have hw3 : 0 ≤ w₃ := div_nonneg (by linarith) (by linarith)
          have hwsum : w₁ + w₂ + w₃ = 1 := by dsimp [w₁, w₂, w₃, η]; ring
          have hpt : smoothCornerRound V ε t =
              w₁ • plCurve V ((idx : ℝ) - η) + w₂ • v_curr + w₃ • plCurve V ((idx : ℝ) + η) := by
            rw [hscr, hp_minus, hp_plus]
            change v_curr + (u / 2) • ((v_curr - v_prev) + (v_next - v_curr)) +
                (a / 2) • ((v_next - v_curr) - (v_curr - v_prev)) =
              ((a - u) / (2 * (3 / 1024 : ℝ))) • ((3 / 1024 : ℝ) • v_prev + (1 - (3 / 1024 : ℝ)) • v_curr) +
              (1 - a / (3 / 1024 : ℝ)) • v_curr +
              ((a + u) / (2 * (3 / 1024 : ℝ))) • ((1 - (3 / 1024 : ℝ)) • v_curr + (3 / 1024 : ℝ) • v_next)
            module
          right
          refine Set.mem_iUnion.mpr ⟨⟨idx, hidx⟩, ?_⟩
          unfold cornerTri
          rw [hpt]
          exact hBary3Mem _ _ _ w₁ w₂ w₃ hw1 hw2 hw3 hwsum
  
  have hR3Ext : ∀ u v : R3, u 0 = v 0 → u 1 = v 1 → u 2 = v 2 → u = v := by
    intro u v h0 h1 h2
    ext i
    fin_cases i <;> [exact h0; exact h1; exact h2]
  let bsLinForm : BsPt3 → (R3 →ₗ[ℝ] ℝ) := fun n => {
    toFun := fun x => (n.1 : ℝ) * x 0 + (n.2.1 : ℝ) * x 1 + (n.2.2 : ℝ) * x 2
    map_add' := fun x y => by
      change (n.1 : ℝ) * (x 0 + y 0) + (n.2.1 : ℝ) * (x 1 + y 1) + (n.2.2 : ℝ) * (x 2 + y 2) = _
      ring
    map_smul' := fun r x => by
      change (n.1 : ℝ) * (r * x 0) + (n.2.1 : ℝ) * (r * x 1) + (n.2.2 : ℝ) * (r * x 2) = _
      simp only [RingHom.id_apply]
      ring
  }
  have hLinScale : ∀ (n q : BsPt3) (scale : ℝ),
      bsLinForm n (bsScaleToR3 scale q) = (bsDotZ n q : ℝ) / scale := by
    intro n q scale
    change (n.1 : ℝ) * ((q.1 : ℝ) / scale) + (n.2.1 : ℝ) * ((q.2.1 : ℝ) / scale) +
        (n.2.2 : ℝ) * ((q.2.2 : ℝ) / scale) =
      ((n.1 * q.1 + n.2.1 * q.2.1 + n.2.2 * q.2.2 : ℤ) : ℝ) / scale
    push_cast
    ring
  have hMaxDot : ∀ (n : BsPt3) (L : List BsPt3) (m : ℤ),
      bsMaxDotZ n L = some m → ∀ p ∈ L, bsDotZ n p ≤ m := by
    intro n L
    induction L with
    | nil => intro m h; simp [bsMaxDotZ] at h
    | cons p ps ih =>
        cases ps with
        | nil =>
            intro m h q hq
            simp only [bsMaxDotZ, Option.some.injEq] at h
            simp only [List.mem_singleton] at hq
            subst hq; omega
        | cons r rs =>
            intro m h q hq
            simp only [bsMaxDotZ, Option.map_eq_some_iff] at h
            rcases h with ⟨m', hm', rfl⟩
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact le_max_left _ _
            · exact le_trans (ih m' hm' q hq') (le_max_right _ _)
  have hMinDot : ∀ (n : BsPt3) (L : List BsPt3) (m : ℤ),
      bsMinDotZ n L = some m → ∀ q ∈ L, m ≤ bsDotZ n q := by
    intro n L
    induction L with
    | nil => intro m h; simp [bsMinDotZ] at h
    | cons p ps ih =>
        cases ps with
        | nil =>
            intro m h q hq
            simp only [bsMinDotZ, Option.some.injEq] at h
            simp only [List.mem_singleton] at hq
            subst hq; omega
        | cons r rs =>
            intro m h q hq
            simp only [bsMinDotZ, Option.map_eq_some_iff] at h
            rcases h with ⟨m', hm', rfl⟩
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact min_le_left _ _
            · exact le_trans (min_le_right _ _) (ih m' hm' q hq')
  let bsHullSet : ℝ → List BsPt3 → Set R3 :=
    fun scale L => convexHull ℝ {x : R3 | x ∈ L.map (bsScaleToR3 scale)}
  have hHull2 : ∀ (scale : ℝ) (p q : BsPt3),
      bsHullSet scale [p, q] = segment ℝ (bsScaleToR3 scale p) (bsScaleToR3 scale q) := by
    intro scale p q
    dsimp [bsHullSet]
    have hset : {x : R3 | x ∈ [bsScaleToR3 scale p, bsScaleToR3 scale q]} =
        ({bsScaleToR3 scale p, bsScaleToR3 scale q} : Set R3) := by
      ext x; simp
    rw [List.map_cons, List.map_cons, List.map_nil, hset, convexHull_pair]
  have hHull3 : ∀ (scale : ℝ) (p q r : BsPt3),
      bsHullSet scale [p, q, r] =
        convexHull ℝ ({bsScaleToR3 scale p, bsScaleToR3 scale q, bsScaleToR3 scale r} : Set R3) := by
    intro scale p q r
    dsimp [bsHullSet]
    have hset : {x : R3 | x ∈ [bsScaleToR3 scale p, bsScaleToR3 scale q, bsScaleToR3 scale r]} =
        ({bsScaleToR3 scale p, bsScaleToR3 scale q, bsScaleToR3 scale r} : Set R3) := by
      ext x; simp
    rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil, hset]
  have hSepDirSound : ∀ (scale : ℝ) (S T : List BsPt3) (n : BsPt3),
      0 < scale → bsStrictSepDirZ S T n = true →
      Disjoint (bsHullSet scale S) (bsHullSet scale T) := by
    intro scale S T n hsc hdir
    unfold bsStrictSepDirZ at hdir
    cases hS : bsMaxDotZ n S with
    | none => simp [hS] at hdir
    | some mS =>
        cases hT : bsMinDotZ n T with
        | none => simp [hS, hT] at hdir
        | some mT =>
            simp only [hS, hT, decide_eq_true_eq] at hdir
            let φ := bsLinForm n
            have hSubS : bsHullSet scale S ⊆ φ ⁻¹' Set.Iic ((mS : ℝ) / scale) := by
              refine convexHull_min ?_ ((convex_Iic _).linear_preimage φ)
              intro x hx
              rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
              change φ (bsScaleToR3 scale p) ≤ (mS : ℝ) / scale
              rw [hLinScale]
              exact div_le_div_of_nonneg_right (by exact_mod_cast hMaxDot n S mS hS p hp)
                (le_of_lt hsc)
            have hSubT : bsHullSet scale T ⊆ φ ⁻¹' Set.Ici ((mT : ℝ) / scale) := by
              refine convexHull_min ?_ ((convex_Ici _).linear_preimage φ)
              intro y hy
              rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩
              change (mT : ℝ) / scale ≤ φ (bsScaleToR3 scale q)
              rw [hLinScale]
              exact div_le_div_of_nonneg_right (by exact_mod_cast hMinDot n T mT hT q hq)
                (le_of_lt hsc)
            rw [Set.disjoint_left]
            intro x hxS hxT
            have h1 : φ x ≤ (mS : ℝ) / scale := hSubS hxS
            have h2 : (mT : ℝ) / scale ≤ φ x := hSubT hxT
            have hlt : (mS : ℝ) / scale < (mT : ℝ) / scale :=
              div_lt_div_of_pos_right (by exact_mod_cast hdir) hsc
            linarith
  have hPolySepSound : ∀ (scale : ℝ) (S T : List BsPt3),
      0 < scale → bsPolySepZ S T = true →
      Disjoint (bsHullSet scale S) (bsHullSet scale T) := by
    intro scale S T hsc hsep
    rcases List.any_eq_true.mp hsep with ⟨n, _, hsym⟩
    rcases Bool.or_eq_true_iff.mp hsym with h1 | h2
    · exact hSepDirSound scale S T n hsc h1
    · exact (hSepDirSound scale T S n hsc h2).symm
  have hAdjSegSound : ∀ (scale : ℝ) (p0 p1 p2 : BsPt3),
      0 < scale → bsAdjSegSepZ p0 p1 p2 = true →
      segment ℝ (bsScaleToR3 scale p0) (bsScaleToR3 scale p1) ∩
        segment ℝ (bsScaleToR3 scale p1) (bsScaleToR3 scale p2) ⊆
        {bsScaleToR3 scale p1} := by
    intro scale p0 p1 p2 hsc hadj x ⟨hx01, hx12⟩
    rcases List.any_eq_true.mp hadj with ⟨n, _, hcond⟩
    rcases Bool.and_eq_true_iff.mp hcond with ⟨hc1, hc2⟩
    simp only [decide_eq_true_eq] at hc1 hc2
    let φ := bsLinForm n
    let P0 := bsScaleToR3 scale p0
    let P1 := bsScaleToR3 scale p1
    let P2 := bsScaleToR3 scale p2
    have h01 : φ P0 < φ P1 := by
      dsimp [φ, P0, P1]; rw [hLinScale, hLinScale]
      exact div_lt_div_of_pos_right (by exact_mod_cast hc1) hsc
    have h12 : φ P1 ≤ φ P2 := by
      dsimp [φ, P1, P2]; rw [hLinScale, hLinScale]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hc2) (le_of_lt hsc)
    have hge12 : φ P1 ≤ φ x := by
      rw [← convexHull_pair] at hx12
      have hsub : convexHull ℝ ({P1, P2} : Set R3) ⊆ φ ⁻¹' Set.Ici (φ P1) := by
        refine convexHull_min ?_ ((convex_Ici _).linear_preimage φ)
        intro y hy
        change φ P1 ≤ φ y
        rcases hy with rfl | rfl
        · exact le_rfl
        · exact h12
      exact hsub hx12
    change x ∈ segment ℝ P0 P1 at hx01
    rcases hx01 with ⟨a, b, ha, hb, hab, rfl⟩
    have hφx : φ (a • P0 + b • P1) = a * φ P0 + b * φ P1 := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [hφx] at hge12
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq] at hge12
    have ha0 : a = 0 := by
      by_contra ha_ne
      have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha_ne)
      have hpos : 0 < a * (φ P1 - φ P0) := mul_pos hapos (sub_pos.mpr h01)
      linarith
    have hb1 : b = 1 := by linarith
    dsimp [P1]
    simp [ha0, hb1]
  have hAdjTriSound : ∀ (scale : ℝ) (p_other v_sh v_b v_c : BsPt3),
      0 < scale → bsAdjTriSepZ p_other v_sh v_b v_c = true →
      segment ℝ (bsScaleToR3 scale p_other) (bsScaleToR3 scale v_sh) ∩
        convexHull ℝ ({bsScaleToR3 scale v_sh, bsScaleToR3 scale v_b, bsScaleToR3 scale v_c} : Set R3) ⊆
        {bsScaleToR3 scale v_sh} := by
    intro scale p_other v_sh v_b v_c hsc hadj x ⟨hx_seg, hx_tri⟩
    rcases List.any_eq_true.mp hadj with ⟨n, _, hcond⟩
    rcases Bool.and_eq_true_iff.mp hcond with ⟨hc12, hc3⟩
    rcases Bool.and_eq_true_iff.mp hc12 with ⟨hc1, hc2⟩
    simp only [decide_eq_true_eq] at hc1 hc2 hc3
    let φ := bsLinForm n
    let Po := bsScaleToR3 scale p_other
    let Vs := bsScaleToR3 scale v_sh
    let Vb := bsScaleToR3 scale v_b
    let Vc := bsScaleToR3 scale v_c
    have hlt : φ Po < φ Vs := by
      dsimp [φ, Po, Vs]; rw [hLinScale, hLinScale]
      exact div_lt_div_of_pos_right (by exact_mod_cast hc1) hsc
    have hleb : φ Vs ≤ φ Vb := by
      dsimp [φ, Vs, Vb]; rw [hLinScale, hLinScale]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hc2) (le_of_lt hsc)
    have hlec : φ Vs ≤ φ Vc := by
      dsimp [φ, Vs, Vc]; rw [hLinScale, hLinScale]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hc3) (le_of_lt hsc)
    have hge_tri : φ Vs ≤ φ x := by
      have hsub : convexHull ℝ ({Vs, Vb, Vc} : Set R3) ⊆ φ ⁻¹' Set.Ici (φ Vs) := by
        refine convexHull_min ?_ ((convex_Ici _).linear_preimage φ)
        intro y hy
        change φ Vs ≤ φ y
        rcases hy with rfl | rfl | rfl
        · exact le_rfl
        · exact hleb
        · exact hlec
      exact hsub hx_tri
    change x ∈ segment ℝ Po Vs at hx_seg
    rcases hx_seg with ⟨a, b, ha, hb, hab, rfl⟩
    have hφx : φ (a • Po + b • Vs) = a * φ Po + b * φ Vs := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [hφx] at hge_tri
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq] at hge_tri
    have ha0 : a = 0 := by
      by_contra ha_ne
      have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha_ne)
      have hpos : 0 < a * (φ Vs - φ Po) := mul_pos hapos (sub_pos.mpr hlt)
      linarith
    have hb1 : b = 1 := by linarith
    dsimp [Vs]
    simp [ha0, hb1]
  have hAvoidsTorusSound : ∀ (scale : ℤ) (pts : List BsPt3),
      (0 : ℝ) < (scale : ℝ) →
      (((scale / 16 : ℤ) : ℝ) / (scale : ℝ) = 1 / 16) →
      ((((7 * scale) / 8 : ℤ) : ℝ) / (scale : ℝ) = 7 / 8) →
      ((((9 * scale) / 8 : ℤ) : ℝ) / (scale : ℝ) = 9 / 8) →
      bsAvoidsTorusZ scale pts = true →
      Disjoint (bsHullSet (scale : ℝ) pts) rbgTorus3 := by
    intro scale pts hsc hz hrin hrout htor
    unfold bsAvoidsTorusZ at htor
    dsimp only [] at htor
    let z_lim : ℤ := scale / 16
    let r_in : ℤ := (7 * scale) / 8
    let r_out : ℤ := (9 * scale) / 8
    by_cases hb1 : pts.all (fun p => decide (z_lim < p.2.2)) = true
    · let φz := bsLinForm (0, 0, 1)
      have hsub : bsHullSet (scale : ℝ) pts ⊆ φz ⁻¹' Set.Ioi (1 / 16 : ℝ) := by
        refine convexHull_min ?_ ((convex_Ioi _).linear_preimage φz)
        intro x hx
        rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
        have hpz : z_lim < p.2.2 := of_decide_eq_true (List.all_eq_true.mp hb1 p hp)
        change (1 / 16 : ℝ) < φz (bsScaleToR3 (scale : ℝ) p)
        rw [hLinScale]
        have hdot : bsDotZ (0, 0, 1) p = p.2.2 := by simp [bsDotZ]
        rw [hdot, ← hz]
        exact div_lt_div_of_pos_right (by exact_mod_cast hpz) hsc
      rw [Set.disjoint_left]
      intro x hxS hxT
      have h1 : (1 / 16 : ℝ) < x 2 := by simpa [φz, bsLinForm] using hsub hxS
      have h2 : x 2 ≤ 1 / 16 := (abs_le.mp hxT.2.2).2
      linarith
    · rw [if_neg hb1] at htor
      by_cases hb2 : pts.all (fun p => decide (p.2.2 < -z_lim)) = true
      · let φz := bsLinForm (0, 0, 1)
        have hsub : bsHullSet (scale : ℝ) pts ⊆ φz ⁻¹' Set.Iio (-(1 / 16 : ℝ)) := by
          refine convexHull_min ?_ ((convex_Iio _).linear_preimage φz)
          intro x hx
          rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
          have hpz : p.2.2 < -z_lim := of_decide_eq_true (List.all_eq_true.mp hb2 p hp)
          change φz (bsScaleToR3 (scale : ℝ) p) < -(1 / 16 : ℝ)
          rw [hLinScale]
          have hdot : bsDotZ (0, 0, 1) p = p.2.2 := by simp [bsDotZ]
          have hnz : ((-z_lim : ℤ) : ℝ) / (scale : ℝ) = -(1 / 16 : ℝ) := by
            rw [Int.cast_neg, neg_div, hz]
          rw [hdot, ← hnz]
          exact div_lt_div_of_pos_right (by exact_mod_cast hpz) hsc
        rw [Set.disjoint_left]
        intro x hxS hxT
        have h1 : x 2 < -(1 / 16 : ℝ) := by simpa [φz, bsLinForm] using hsub hxS
        have h2 : -(1 / 16 : ℝ) ≤ x 2 := (abs_le.mp hxT.2.2).1
        linarith
      · rw [if_neg hb2] at htor
        by_cases hb3 : pts.all (fun p => decide (p.1 * p.1 + p.2.1 * p.2.1 < r_in * r_in)) = true
        · let U_in : Set R3 := {x : R3 | (x 0) ^ 2 + (x 1) ^ 2 < (7 / 8 : ℝ) ^ 2}
          have hconv_in : Convex ℝ U_in := by
            intro x hx y hy a b ha hb hab
            change (a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2 < (7 / 8 : ℝ) ^ 2
            have hid : (a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2 =
                (a + b) * (a * ((x 0) ^ 2 + (x 1) ^ 2) + b * ((y 0) ^ 2 + (y 1) ^ 2)) -
                  a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
              ring
            rw [hab, one_mul] at hid
            rw [hid]
            have hsq : 0 ≤ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by positivity
            have hab_nonneg : 0 ≤ a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) :=
              mul_nonneg (mul_nonneg ha hb) hsq
            change (x 0) ^ 2 + (x 1) ^ 2 < (7 / 8 : ℝ) ^ 2 at hx
            change (y 0) ^ 2 + (y 1) ^ 2 < (7 / 8 : ℝ) ^ 2 at hy
            by_cases ha0 : a = 0
            · subst ha0
              have hb1' : b = 1 := by linarith
              subst hb1'
              linarith
            · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
              nlinarith
          have hsub : bsHullSet (scale : ℝ) pts ⊆ U_in := by
            refine convexHull_min ?_ hconv_in
            intro x hx
            rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
            have hpr : p.1 * p.1 + p.2.1 * p.2.1 < r_in * r_in :=
              of_decide_eq_true (List.all_eq_true.mp hb3 p hp)
            have hpr_r : (p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 < (r_in : ℝ) ^ 2 := by
              have : ((p.1 * p.1 + p.2.1 * p.2.1 : ℤ) : ℝ) < ((r_in * r_in : ℤ) : ℝ) := by
                exact_mod_cast hpr
              push_cast at this
              nlinarith
            change ((p.1 : ℝ) / (scale : ℝ)) ^ 2 + ((p.2.1 : ℝ) / (scale : ℝ)) ^ 2 < (7 / 8 : ℝ) ^ 2
            rw [div_pow, div_pow, ← add_div, ← hrin, div_pow]
            exact div_lt_div_of_pos_right hpr_r (pow_pos hsc 2)
          rw [Set.disjoint_left]
          intro x hxS hxT
          have h1 : (x 0) ^ 2 + (x 1) ^ 2 < (7 / 8 : ℝ) ^ 2 := hsub hxS
          have h2 : (7 / 8 : ℝ) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2 := hxT.1
          linarith
        · rw [if_neg hb3] at htor
          rcases List.any_eq_true.mp htor with ⟨⟨nx, ny⟩, _, hall⟩
          let ψ := bsLinForm (nx, ny, 0)
          let C : ℝ := (9 / 8 : ℝ) ^ 2 * ((nx : ℝ) ^ 2 + (ny : ℝ) ^ 2)
          let W_out : Set R3 := {x : R3 | 0 < ψ x ∧ C < (ψ x) ^ 2}
          have hconv_out : Convex ℝ W_out := by
            intro x hx y hy a b ha hb hab
            have hψ : ψ (a • x + b • y) = a * ψ x + b * ψ y := by
              rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
            change 0 < ψ x ∧ C < (ψ x) ^ 2 at hx
            change 0 < ψ y ∧ C < (ψ y) ^ 2 at hy
            change 0 < ψ (a • x + b • y) ∧ C < (ψ (a • x + b • y)) ^ 2
            rw [hψ]
            rcases le_total (ψ x) (ψ y) with hxy | hyx
            · have hge : ψ x ≤ a * ψ x + b * ψ y := by nlinarith
              exact ⟨by linarith [hx.1], by nlinarith [hx.1, hx.2]⟩
            · have hge : ψ y ≤ a * ψ x + b * ψ y := by nlinarith
              exact ⟨by linarith [hy.1], by nlinarith [hy.1, hy.2]⟩
          have hsub : bsHullSet (scale : ℝ) pts ⊆ W_out := by
            refine convexHull_min ?_ hconv_out
            intro x hx
            rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
            have hp_both := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hall p hp)
            have hpd : 0 < nx * p.1 + ny * p.2.1 := of_decide_eq_true hp_both.1
            have hpq : (r_out * r_out) * (nx * nx + ny * ny) <
                (nx * p.1 + ny * p.2.1) * (nx * p.1 + ny * p.2.1) :=
              of_decide_eq_true hp_both.2
            have hψp : ψ (bsScaleToR3 (scale : ℝ) p) = ((nx * p.1 + ny * p.2.1 : ℤ) : ℝ) / (scale : ℝ) := by
              dsimp [ψ]; rw [hLinScale]; simp [bsDotZ]
            change 0 < ψ (bsScaleToR3 (scale : ℝ) p) ∧ C < (ψ (bsScaleToR3 (scale : ℝ) p)) ^ 2
            rw [hψp]
            constructor
            · exact div_pos (by exact_mod_cast hpd) hsc
            · rw [div_pow]
              have hC_eq : C = (((r_out * r_out) * (nx * nx + ny * ny) : ℤ) : ℝ) / (scale : ℝ) ^ 2 := by
                dsimp [C]
                rw [← hrout, div_pow]
                push_cast
                ring
              rw [hC_eq]
              have hpq_r : (((r_out * r_out) * (nx * nx + ny * ny) : ℤ) : ℝ) <
                  ((nx * p.1 + ny * p.2.1 : ℤ) : ℝ) ^ 2 := by
                have : (((r_out * r_out) * (nx * nx + ny * ny) : ℤ) : ℝ) <
                    (((nx * p.1 + ny * p.2.1) * (nx * p.1 + ny * p.2.1) : ℤ) : ℝ) := by
                  exact_mod_cast hpq
                push_cast at this ⊢
                nlinarith
              exact div_lt_div_of_pos_right hpq_r (pow_pos hsc 2)
          rw [Set.disjoint_left]
          intro x hxS hxT
          obtain ⟨_, hC_lt⟩ := hsub hxS
          have hψx : ψ x = (nx : ℝ) * x 0 + (ny : ℝ) * x 1 := by
            dsimp [ψ, bsLinForm]; ring
          have hlag : ((nx : ℝ) ^ 2 + (ny : ℝ) ^ 2) * ((x 0) ^ 2 + (x 1) ^ 2) =
              (ψ x) ^ 2 + ((nx : ℝ) * x 1 - (ny : ℝ) * x 0) ^ 2 := by
            rw [hψx]; ring
          have hr_le : (x 0) ^ 2 + (x 1) ^ 2 ≤ (9 / 8 : ℝ) ^ 2 := hxT.2.1
          have hn_nonneg : 0 ≤ (nx : ℝ) ^ 2 + (ny : ℝ) ^ 2 := by positivity
          have hsq_nonneg : 0 ≤ ((nx : ℝ) * x 1 - (ny : ℝ) * x 0) ^ 2 := sq_nonneg _
          dsimp [C] at hC_lt
          nlinarith
  
  have hQ256Eq : ∀ q : BsPt3, q256ToR3 q = bsScaleToR3 256 q := fun _ => rfl
  have hScale4096 : ∀ q : BsPt3,
      bsScaleToR3 1048576 (4096 * q.1, 4096 * q.2.1, 4096 * q.2.2) = q256ToR3 q := by
    intro q
    apply hR3Ext <;> simp [bsScaleToR3, q256ToR3, hMk0, hMk1, hMk2] <;> ring
  have hGreenEq : bsGreenQ256.map q256ToR3 = frame6GreenVerts := by
    unfold bsGreenQ256 bsScaleList frame6GreenVerts
    rw [List.map_map]
    congr 1
    funext q
    apply hR3Ext <;> simp [q256ToR3, q64ToR3, hMk0, hMk1, hMk2] <;> ring
  have hCornerHull20 : ∀ (V : List BsPt3) (m_step : ℤ),
      3 ≤ V.length → 0 < m_step → m_step ≤ 1024 →
      ∀ k : Fin (V.map q256ToR3).length,
        bsHullSet 1048576 (bsCornerTri20FromQ256 V m_step k.val) =
          cornerTri (V.map q256ToR3) ((m_step : ℝ) / 4096) k := by
    intro V m_step hV hm0 hm1 k
    let VR := V.map q256ToR3
    let ε : ℝ := (m_step : ℝ) / 4096
    have hk : k.val < V.length := by simpa [VR] using k.isLt
    have hVR_len : VR.length = V.length := List.length_map _
    have hVR3 : 3 ≤ VR.length := by omega
    have hε0 : 0 < ε := by
      dsimp [ε]; exact div_pos (by exact_mod_cast hm0) (by norm_num)
    have hε1 : ε < 1 := by
      have hm_r : (m_step : ℝ) ≤ 1024 := by exact_mod_cast hm1
      dsimp [ε]; linarith
    have hkp : (k.val + V.length - 1) % V.length < V.length := Nat.mod_lt _ (by omega)
    have hkn : (k.val + 1) % V.length < V.length := Nat.mod_lt _ (by omega)
    unfold bsCornerTri20FromQ256
    dsimp only []
    rw [List.getD_eq_getElem _ _ hkp, List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hkn, hHull3]
    unfold cornerTri
    congr 1
    have hp1 : bsScaleToR3 1048576
        (4096 * (V[k.val]'hk).1 - m_step * ((V[k.val]'hk).1 - (V[(k.val + V.length - 1) % V.length]'hkp).1),
         4096 * (V[k.val]'hk).2.1 - m_step * ((V[k.val]'hk).2.1 - (V[(k.val + V.length - 1) % V.length]'hkp).2.1),
         4096 * (V[k.val]'hk).2.2 - m_step * ((V[k.val]'hk).2.2 - (V[(k.val + V.length - 1) % V.length]'hkp).2.2)) =
        plCurve VR ((k.val : ℝ) - ε) := by
      rw [hPlMinus VR k.val k.isLt ε hVR3 hε0 hε1]
      simp only [VR, List.length_map, List.getElem_map]
      apply hR3Ext <;>
        simp [bsScaleToR3, q256ToR3, ε, hAddC, hSmulC, hMk0, hMk1, hMk2] <;> ring
    have hp2 : bsScaleToR3 1048576
        (4096 * (V[k.val]'hk).1, 4096 * (V[k.val]'hk).2.1, 4096 * (V[k.val]'hk).2.2) =
        VR[k.val]'k.isLt := by
      rw [hScale4096]; simp [VR]
    have hp3 : bsScaleToR3 1048576
        (4096 * (V[k.val]'hk).1 + m_step * ((V[(k.val + 1) % V.length]'hkn).1 - (V[k.val]'hk).1),
         4096 * (V[k.val]'hk).2.1 + m_step * ((V[(k.val + 1) % V.length]'hkn).2.1 - (V[k.val]'hk).2.1),
         4096 * (V[k.val]'hk).2.2 + m_step * ((V[(k.val + 1) % V.length]'hkn).2.2 - (V[k.val]'hk).2.2)) =
        plCurve VR ((k.val : ℝ) + ε) := by
      rw [hPlPlus VR k.val k.isLt ε hVR3 hε0 hε1]
      simp only [VR, List.length_map, List.getElem_map]
      apply hR3Ext <;>
        simp [bsScaleToR3, q256ToR3, ε, hAddC, hSmulC, hMk0, hMk1, hMk2] <;> ring
    rw [hp1, hp2, hp3]
  have hTruncHull20 : ∀ (V : List BsPt3) (m_step : ℤ),
      3 ≤ V.length → 0 < m_step → m_step ≤ 1024 →
      ∀ j : Fin (V.map q256ToR3).length,
        bsHullSet 1048576 (bsTruncSeg20FromQ256 V m_step j.val) =
          truncSeg (V.map q256ToR3) ((m_step : ℝ) / 4096) j := by
    intro V m_step hV hm0 hm1 j
    let VR := V.map q256ToR3
    let ε : ℝ := (m_step : ℝ) / 4096
    have hj : j.val < V.length := by simpa [VR] using j.isLt
    have hVR3 : 3 ≤ VR.length := by simp [VR]; omega
    have hε0 : 0 < ε := by
      dsimp [ε]; exact div_pos (by exact_mod_cast hm0) (by norm_num)
    have hε1 : ε < 1 := by
      have hm_r : (m_step : ℝ) ≤ 1024 := by exact_mod_cast hm1
      dsimp [ε]; linarith
    have hjn : (j.val + 1) % V.length < V.length := Nat.mod_lt _ (by omega)
    unfold bsTruncSeg20FromQ256
    dsimp only []
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hjn, hHull2]
    unfold truncSeg
    have hp1 : bsScaleToR3 1048576
        (4096 * (V[j.val]'hj).1 + m_step * ((V[(j.val + 1) % V.length]'hjn).1 - (V[j.val]'hj).1),
         4096 * (V[j.val]'hj).2.1 + m_step * ((V[(j.val + 1) % V.length]'hjn).2.1 - (V[j.val]'hj).2.1),
         4096 * (V[j.val]'hj).2.2 + m_step * ((V[(j.val + 1) % V.length]'hjn).2.2 - (V[j.val]'hj).2.2)) =
        plCurve VR ((j.val : ℝ) + ε) := by
      rw [hPlPlus VR j.val j.isLt ε hVR3 hε0 hε1]
      simp only [VR, List.length_map, List.getElem_map]
      apply hR3Ext <;>
        simp [bsScaleToR3, q256ToR3, ε, hAddC, hSmulC, hMk0, hMk1, hMk2] <;> ring
    have hp2 : bsScaleToR3 1048576
        (4096 * (V[(j.val + 1) % V.length]'hjn).1 - m_step * ((V[(j.val + 1) % V.length]'hjn).1 - (V[j.val]'hj).1),
         4096 * (V[(j.val + 1) % V.length]'hjn).2.1 - m_step * ((V[(j.val + 1) % V.length]'hjn).2.1 - (V[j.val]'hj).2.1),
         4096 * (V[(j.val + 1) % V.length]'hjn).2.2 - m_step * ((V[(j.val + 1) % V.length]'hjn).2.2 - (V[j.val]'hj).2.2)) =
        plCurve VR ((j.val : ℝ) + 1 - ε) := by
      rw [hPlOneMinus VR j.val j.isLt ε hVR3 hε0 hε1]
      simp only [VR, List.length_map, List.getElem_map]
      apply hR3Ext <;>
        simp [bsScaleToR3, q256ToR3, ε, hAddC, hSmulC, hMk0, hMk1, hMk2] <;> ring
    rw [hp1, hp2]
  have hEdge20 : ∀ (V : List BsPt3) (i : Fin (V.map q256ToR3).length),
      ∃ e ∈ bsEdgesZ (bsScaleList 4096 V),
        bsHullSet 1048576 e =
          segment ℝ ((V.map q256ToR3)[i.val]'i.isLt)
            ((V.map q256ToR3)[(i.val + 1) % (V.map q256ToR3).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
    intro V i
    have hi : i.val < V.length := by simpa using i.isLt
    let W := bsScaleList 4096 V
    have hWlen : W.length = V.length := by simp [W, bsScaleList]
    have hiW : i.val < W.length := by omega
    have hinW : (i.val + 1) % W.length < W.length := Nat.mod_lt _ (by omega)
    let e := [W.getD i.val (0, 0, 0), W.getD ((i.val + 1) % W.length) (0, 0, 0)]
    refine ⟨e, ?_, ?_⟩
    · unfold bsEdgesZ
      exact List.mem_map.mpr ⟨i.val, List.mem_range.mpr hiW, rfl⟩
    · dsimp [e]
      rw [List.getD_eq_getElem _ _ hiW, List.getD_eq_getElem _ _ hinW, hHull2]
      simp only [W, bsScaleList, List.length_map, List.getElem_map, hScale4096]
  have hDisjG6EnvOf20 : ∀ (S : List BsPt3),
      bsAvoidsTorusZ 1048576 S = true →
      bsG6Env20.all (bsPolySepZ S) = true →
      Disjoint (bsHullSet 1048576 S) bsAvoidEnvG6 := by
    intro S htor hsep
    have hDisjT : Disjoint (bsHullSet 1048576 S) rbgTorus3 :=
      hAvoidsTorusSound 1048576 S (by norm_num) (by norm_num) (by norm_num) (by norm_num) htor
    have hGrLen : bsGreenQ256.length = 4 := by
      unfold bsGreenQ256 bsScaleList frame6GreenQ64; rfl
    have hDisjEd : Disjoint (bsHullSet 1048576 S) (plEdgeUnion frame6GreenVerts) := by
      rw [← hGreenEq]
      unfold plEdgeUnion
      rw [Set.disjoint_iUnion_right]
      intro i
      obtain ⟨e, he_mem, he_eq⟩ := hEdge20 bsGreenQ256 i
      rw [← he_eq]
      have he_env : e ∈ bsG6Env20 := List.mem_append_left _ he_mem
      exact hPolySepSound 1048576 S e (by norm_num) (List.all_eq_true.mp hsep e he_env)
    have hCornerCongr : ∀ {W₁ W₂ : List R3} (_ : W₁ = W₂) (ε : ℝ)
        (k₁ : Fin W₁.length) (k₂ : Fin W₂.length),
        k₁.val = k₂.val → cornerTri W₁ ε k₁ = cornerTri W₂ ε k₂ := by
      rintro _ _ rfl _ ⟨v, _⟩ ⟨v, _⟩ rfl; rfl
    have hDisjCr : Disjoint (bsHullSet 1048576 S)
        (⋃ k : Fin frame6GreenVerts.length, cornerTri frame6GreenVerts (3 / 1024 : ℝ) k) := by
      rw [Set.disjoint_iUnion_right]
      intro k
      let k' : Fin (bsGreenQ256.map q256ToR3).length := ⟨k.val, by rw [hGreenEq]; exact k.isLt⟩
      have hck_eq : cornerTri frame6GreenVerts (3 / 1024 : ℝ) k =
          bsHullSet 1048576 (bsCornerTri20FromQ256 bsGreenQ256 12 k.val) := by
        have h12 : ((12 : ℤ) : ℝ) / 4096 = (3 / 1024 : ℝ) := by norm_num
        have hc := hCornerHull20 bsGreenQ256 12 (by omega) (by omega) (by omega) k'
        rw [hc, h12]
        exact hCornerCongr hGreenEq.symm (3 / 1024 : ℝ) k k' rfl
      rw [hck_eq]
      have hk4 : k.val < 4 := by
        have : frame6GreenVerts.length = 4 := by rw [← hGreenEq, List.length_map, hGrLen]
        omega
      have ht_mem : bsCornerTri20FromQ256 bsGreenQ256 12 k.val ∈ bsG6Env20 :=
        List.mem_append_right _ (List.mem_map.mpr ⟨k.val, List.mem_range.mpr hk4, rfl⟩)
      exact hPolySepSound 1048576 S _ (by norm_num) (List.all_eq_true.mp hsep _ ht_mem)
    exact (hDisjT.union_right hDisjEd).union_right hDisjCr
  have hCheckSimpleSound : ∀ (V : List BsPt3),
      bsCheckSimpleZ V = true → SegmentSimple (V.map q256ToR3) := by
    intro V hchk
    unfold bsCheckSimpleZ at hchk
    dsimp only [] at hchk
    rcases Bool.and_eq_true_iff.mp hchk with ⟨h12, hnonadj⟩
    rcases Bool.and_eq_true_iff.mp h12 with ⟨hn3_b, hadj_all⟩
    have hn3 : 3 ≤ V.length := of_decide_eq_true hn3_b
    have hVR_len : (V.map q256ToR3).length = V.length := List.length_map _
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro i
      have hi : i.val < V.length := by have := i.isLt; omega
      have hin : (i.val + 1) % V.length < V.length := Nat.mod_lt _ (by omega)
      have hp := Bool.and_eq_true_iff.mp
        (List.all_eq_true.mp hadj_all i.val (List.mem_range.mpr hi))
      have hne_pt : V[i.val]'hi ≠ V[(i.val + 1) % V.length]'hin := by
        have hfalse : (V.getD i.val (0, 0, 0) == V.getD ((i.val + 1) % V.length) (0, 0, 0)) = false := by
          simpa using hp.1
        rw [← List.getD_eq_getElem V (0, 0, 0) hi, ← List.getD_eq_getElem V (0, 0, 0) hin]
        exact beq_eq_false_iff_ne.mp hfalse
      intro heqR
      simp only [List.length_map, List.getElem_map] at heqR
      apply hne_pt
      rcases hvi : V[i.val]'hi with ⟨x1, y1, z1⟩
      rcases hvn : V[(i.val + 1) % V.length]'hin with ⟨x2, y2, z2⟩
      rw [hvi, hvn] at heqR
      have h0 := congr_arg (fun v : R3 => v 0) heqR
      have h1 := congr_arg (fun v : R3 => v 1) heqR
      have h2 := congr_arg (fun v : R3 => v 2) heqR
      simp only [q256ToR3, hMk0, hMk1, hMk2] at h0 h1 h2
      have hx : x1 = x2 := by exact_mod_cast (show (x1 : ℝ) = (x2 : ℝ) by linarith)
      have hy : y1 = y2 := by exact_mod_cast (show (y1 : ℝ) = (y2 : ℝ) by linarith)
      have hz : z1 = z2 := by exact_mod_cast (show (z1 : ℝ) = (z2 : ℝ) by linarith)
      rw [hx, hy, hz]
    · intro i
      have hi : i.val < V.length := by have := i.isLt; omega
      have hin1 : (i.val + 1) % V.length < V.length := Nat.mod_lt _ (by omega)
      have hin2 : (i.val + 2) % V.length < V.length := Nat.mod_lt _ (by omega)
      have hp := Bool.and_eq_true_iff.mp
        (List.all_eq_true.mp hadj_all i.val (List.mem_range.mpr hi))
      have hadj_i : bsAdjSegSepZ (V[i.val]'hi) (V[(i.val + 1) % V.length]'hin1)
          (V[(i.val + 2) % V.length]'hin2) = true := by
        rw [← List.getD_eq_getElem V (0, 0, 0) hi,
            ← List.getD_eq_getElem V (0, 0, 0) hin1,
            ← List.getD_eq_getElem V (0, 0, 0) hin2]
        exact hp.2
      simpa [hQ256Eq] using hAdjSegSound 256 _ _ _ (by norm_num) hadj_i
    · intro i j hij hij1 hji1
      have hi : i.val < V.length := by have := i.isLt; omega
      have hj : j.val < V.length := by have := j.isLt; omega
      have hPair : ∀ (a b : ℕ) (ha : a < V.length) (hb : b < V.length),
          a + 2 ≤ b → ¬ (a = 0 ∧ b = V.length - 1) →
          Disjoint
            (segment ℝ ((V.map q256ToR3)[a]'(by omega))
              ((V.map q256ToR3)[(a + 1) % (V.map q256ToR3).length]'(Nat.mod_lt _ (by omega))))
            (segment ℝ ((V.map q256ToR3)[b]'(by omega))
              ((V.map q256ToR3)[(b + 1) % (V.map q256ToR3).length]'(Nat.mod_lt _ (by omega)))) := by
        intro a b ha hb hab hnotwrap
        let ea := [V.getD a (0, 0, 0), V.getD ((a + 1) % V.length) (0, 0, 0)]
        let eb := [V.getD b (0, 0, 0), V.getD ((b + 1) % V.length) (0, 0, 0)]
        have hea : (a, ea) ∈ bsEdgesIdxZ V :=
          List.mem_map.mpr ⟨a, List.mem_range.mpr ha, rfl⟩
        have heb : (b, eb) ∈ bsEdgesIdxZ V :=
          List.mem_map.mpr ⟨b, List.mem_range.mpr hb, rfl⟩
        have hor := List.all_eq_true.mp (List.all_eq_true.mp hnonadj (a, ea) hea) (b, eb) heb
        have hf1 : decide (b ≤ a + 1) = false := decide_eq_false (by omega)
        have hf2 : (decide (a = 0) && decide (b = V.length - 1)) = false := by
          rw [Bool.and_eq_false_iff]
          by_cases ha0 : a = 0
          · right; exact decide_eq_false (fun hb' => hnotwrap ⟨ha0, hb'⟩)
          · left; exact decide_eq_false ha0
        simp only [hf1, hf2, Bool.false_or] at hor
        have hdisj := hPolySepSound 256 ea eb (by norm_num) hor
        have han : (a + 1) % V.length < V.length := Nat.mod_lt _ (by omega)
        have hbn : (b + 1) % V.length < V.length := Nat.mod_lt _ (by omega)
        dsimp [ea, eb] at hdisj
        rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ han,
            List.getD_eq_getElem _ _ hb, List.getD_eq_getElem _ _ hbn,
            hHull2, hHull2] at hdisj
        simpa [hQ256Eq] using hdisj
      rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
      · have hab : i.val + 2 ≤ j.val := by
          by_contra hc
          have h1 : i.val + 1 = j.val := by omega
          have hmod : (i.val + 1) % (V.map q256ToR3).length = j.val := by
            rw [h1, Nat.mod_eq_of_lt j.isLt]
          exact hij1 hmod
        have hnw : ¬ (i.val = 0 ∧ j.val = V.length - 1) := by
          rintro ⟨hi0, hj1⟩
          apply hji1
          rw [hi0, hj1, hVR_len, show V.length - 1 + 1 = V.length by omega, Nat.mod_self]
        exact hPair i.val j.val hi hj hab hnw
      · have hba : j.val + 2 ≤ i.val := by
          by_contra hc
          have h1 : j.val + 1 = i.val := by omega
          have hmod : (j.val + 1) % (V.map q256ToR3).length = i.val := by
            rw [h1, Nat.mod_eq_of_lt i.isLt]
          exact hji1 hmod
        have hnw : ¬ (j.val = 0 ∧ i.val = V.length - 1) := by
          rintro ⟨hj0, hi1⟩
          apply hij1
          rw [hj0, hi1, hVR_len, show V.length - 1 + 1 = V.length by omega, Nat.mod_self]
        exact (hPair j.val i.val hj hi hba hnw).symm
  have hCheckValidSound : ∀ (V : List BsPt3),
      bsCheckValidRoundingQ256 V 1 = true →
      ValidRoundingRadius (V.map q256ToR3) (1 / 4096 : ℝ) := by
    intro V hchk
    unfold bsCheckValidRoundingQ256 at hchk
    dsimp only [] at hchk
    rcases Bool.and_eq_true_iff.mp hchk with ⟨h123, hboth⟩
    rcases Bool.and_eq_true_iff.mp hboth with ⟨htt, hts⟩
    rcases Bool.and_eq_true_iff.mp h123 with ⟨h12, _⟩
    rcases Bool.and_eq_true_iff.mp h12 with ⟨hn3_b, _⟩
    have hn3 : 3 ≤ V.length := of_decide_eq_true hn3_b
    have hVR_len : (V.map q256ToR3).length = V.length := List.length_map _
    refine ⟨by omega, by norm_num, by norm_num, ?_, ?_⟩
    · intro i j hij
      have hPair : ∀ (a b : Fin (V.map q256ToR3).length), a.val < b.val →
          Disjoint (cornerTri (V.map q256ToR3) (1 / 4096 : ℝ) a)
            (cornerTri (V.map q256ToR3) (1 / 4096 : ℝ) b) := by
        intro a b hab
        have ha : a.val < V.length := by have := a.isLt; omega
        have hb : b.val < V.length := by have := b.isLt; omega
        let ta := bsCornerTri20FromQ256 V 1 a.val
        let tb := bsCornerTri20FromQ256 V 1 b.val
        have hta : (a.val, ta) ∈ (List.range V.length).map (fun k => (k, bsCornerTri20FromQ256 V 1 k)) :=
          List.mem_map.mpr ⟨a.val, List.mem_range.mpr ha, rfl⟩
        have htb : (b.val, tb) ∈ (List.range V.length).map (fun k => (k, bsCornerTri20FromQ256 V 1 k)) :=
          List.mem_map.mpr ⟨b.val, List.mem_range.mpr hb, rfl⟩
        have hor := List.all_eq_true.mp (List.all_eq_true.mp htt (a.val, ta) hta) (b.val, tb) htb
        have hf : decide (b.val ≤ a.val) = false := decide_eq_false (by omega)
        simp only [hf, Bool.false_or] at hor
        have hdisj := hPolySepSound 1048576 ta tb (by norm_num) hor
        rw [hCornerHull20 V 1 hn3 (by omega) (by omega) a,
            hCornerHull20 V 1 hn3 (by omega) (by omega) b] at hdisj
        norm_num at hdisj
        exact hdisj
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact hPair i j hlt
      · exact (hPair j i hgt).symm
    · intro k j hjk hj1k
      have hk : k.val < V.length := by have := k.isLt; omega
      have hj : j.val < V.length := by have := j.isLt; omega
      let tk := bsCornerTri20FromQ256 V 1 k.val
      let sj := bsTruncSeg20FromQ256 V 1 j.val
      have htk : (k.val, tk) ∈ (List.range V.length).map (fun c => (c, bsCornerTri20FromQ256 V 1 c)) :=
        List.mem_map.mpr ⟨k.val, List.mem_range.mpr hk, rfl⟩
      have hsj : (j.val, sj) ∈ (List.range V.length).map (fun c => (c, bsTruncSeg20FromQ256 V 1 c)) :=
        List.mem_map.mpr ⟨j.val, List.mem_range.mpr hj, rfl⟩
      have hor := List.all_eq_true.mp (List.all_eq_true.mp hts (k.val, tk) htk) (j.val, sj) hsj
      have hf1 : decide (j.val = k.val) = false := decide_eq_false hjk
      have hf2 : decide ((j.val + 1) % V.length = k.val) = false := by
        rw [← hVR_len]; exact decide_eq_false hj1k
      simp only [hf1, hf2, Bool.false_or] at hor
      have hdisj := hPolySepSound 1048576 tk sj (by norm_num) hor
      rw [hCornerHull20 V 1 hn3 (by omega) (by omega) k,
          hTruncHull20 V 1 hn3 (by omega) (by omega) j] at hdisj
      norm_num at hdisj
      exact hdisj
  have hCheckAvoidSound : ∀ (V : List BsPt3),
      bsCheckAvoidEnvQ256 V 1 = true →
      Disjoint (plPolyImage (V.map q256ToR3)) bsAvoidEnvG6 ∧
      ∀ k : Fin (V.map q256ToR3).length,
        Disjoint (cornerTri (V.map q256ToR3) (1 / 4096 : ℝ) k) bsAvoidEnvG6 := by
    intro V hchk
    unfold bsCheckAvoidEnvQ256 at hchk
    dsimp only [] at hchk
    rcases Bool.and_eq_true_iff.mp hchk with ⟨h123, hboth⟩
    rcases Bool.and_eq_true_iff.mp hboth with ⟨hedges, htris⟩
    rcases Bool.and_eq_true_iff.mp h123 with ⟨h12, _⟩
    rcases Bool.and_eq_true_iff.mp h12 with ⟨hn3_b, _⟩
    have hn3 : 3 ≤ V.length := of_decide_eq_true hn3_b
    have hVR_len : (V.map q256ToR3).length = V.length := List.length_map _
    refine ⟨?_, ?_⟩
    · rw [hImgEqEdge (V.map q256ToR3) (by omega)]
      unfold plEdgeUnion
      rw [Set.disjoint_iUnion_left]
      intro i
      obtain ⟨e, he_mem, he_eq⟩ := hEdge20 V i
      rw [← he_eq]
      have hb := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hedges e he_mem)
      exact hDisjG6EnvOf20 e hb.1 hb.2
    · intro k
      have hk : k.val < V.length := by have := k.isLt; omega
      let tk := bsCornerTri20FromQ256 V 1 k.val
      have htk : tk ∈ (List.range V.length).map (bsCornerTri20FromQ256 V 1) :=
        List.mem_map.mpr ⟨k.val, List.mem_range.mpr hk, rfl⟩
      have hb := Bool.and_eq_true_iff.mp (List.all_eq_true.mp htris tk htk)
      have hdisj := hDisjG6EnvOf20 tk hb.1 hb.2
      rw [hCornerHull20 V 1 hn3 (by omega) (by omega) k] at hdisj
      norm_num at hdisj
      exact hdisj
  
  have hCyclicOne : ∀ (avoid : Set R3) (v : R3) (vs : List R3),
      IsSimplePoly (v :: vs) →
      Disjoint (plPolyImage (v :: vs)) avoid →
      IsSimplePoly (vs ++ [v]) ∧
      Disjoint (plPolyImage (vs ++ [v])) avoid ∧
      AvoidPLStep avoid (v :: vs) (vs ++ [v]) := by
    intro avoid v vs hSimp1 hDisj1
    let V₁ : List R3 := v :: vs
    let V₂ : List R3 := vs ++ [v]
    have hn1 : V₁.length = vs.length + 1 := rfl
    have hn2 : V₂.length = vs.length + 1 := by simp [V₂]
    have hn_eq : V₂.length = V₁.length := by omega
    have h3 : 3 ≤ V₁.length := hSimp1.1
    have h3_2 : 3 ≤ V₂.length := by omega
    let n : ℕ := V₁.length
    have hVertShift : ∀ (m : ℕ) (hm : m < n),
        V₂[m]'(by omega) = V₁[(m + 1) % n]'(Nat.mod_lt _ (by omega)) := by
      intro m hm
      by_cases hlt : m < vs.length
      · have hm1 : m + 1 < n := by omega
        have hmod : (m + 1) % n = m + 1 := Nat.mod_eq_of_lt hm1
        have h1 : V₂[m]'(by omega) = vs[m]'hlt := List.getElem_append_left hlt
        have h2 : V₁[(m + 1) % n]'(Nat.mod_lt _ (by omega)) = vs[m]'hlt := by
          simp only [hmod, V₁, List.getElem_cons_succ]
        rw [h1, h2]
      · have hmeq : m = vs.length := by omega
        subst hmeq
        have hmod : (vs.length + 1) % n = 0 := by
          change (vs.length + 1) % (vs.length + 1) = 0
          exact Nat.mod_self _
        have h1 : V₂[vs.length]'(by omega) = v := by
          dsimp [V₂]
          rw [List.getElem_append_right (le_rfl)]
          simp
        have h2 : V₁[(vs.length + 1) % n]'(Nat.mod_lt _ (by omega)) = v := by
          simp only [hmod, V₁, List.getElem_cons_zero]
        rw [h1, h2]
    let σ : ℝ → ℝ := fun t => if t < (n : ℝ) - 1 then t + 1 else t + 1 - (n : ℝ)
    let τ : ℝ → ℝ := fun s => if s < 1 then s + (n : ℝ) - 1 else s - 1
    have hn_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h3
    have hσ_mem : ∀ t ∈ Set.Ico (0 : ℝ) (n : ℝ), σ t ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
      intro t ht
      dsimp [σ]
      split_ifs with hlt
      · exact ⟨by linarith [ht.1], by linarith⟩
      · exact ⟨by linarith, by linarith [ht.2]⟩
    have hτ_mem : ∀ s ∈ Set.Ico (0 : ℝ) (n : ℝ), τ s ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
      intro s hs
      dsimp [τ]
      split_ifs with hlt
      · exact ⟨by linarith [hs.1], by linarith⟩
      · exact ⟨by linarith, by linarith [hs.2]⟩
    have hτσ : ∀ t ∈ Set.Ico (0 : ℝ) (n : ℝ), τ (σ t) = t := by
      intro t ht
      dsimp [σ, τ]
      split_ifs with h1 h2 h3'
      · linarith [ht.1]
      · ring
      · ring
      · linarith [ht.2]
    have hστ : ∀ s ∈ Set.Ico (0 : ℝ) (n : ℝ), σ (τ s) = s := by
      intro s hs
      dsimp [σ, τ]
      split_ifs with h1 h2 h3'
      · linarith [hs.1]
      · ring
      · ring
      · linarith [hs.2]
    have hCurveShift : ∀ t ∈ Set.Ico (0 : ℝ) (n : ℝ), plCurve V₂ t = plCurve V₁ (σ t) := by
      intro t ht
      have ht2 : t ∈ Set.Ico (0 : ℝ) (V₂.length : ℝ) := by simpa [hn_eq] using ht
      obtain ⟨m, hm2, α, hα0, hα1, ht_eq, hpc2⟩ := hPlIco V₂ t h3_2 ht2
      have hm : m < n := by omega
      have hmn : (m + 1) % V₂.length = (m + 1) % n := by rw [hn_eq]
      have hv0 : V₂[m]'hm2 = V₁[(m + 1) % n]'(Nat.mod_lt _ (by omega)) := hVertShift m hm
      have hv1 : V₂[(m + 1) % V₂.length]'(Nat.mod_lt _ (by omega)) =
          V₁[(m + 2) % n]'(Nat.mod_lt _ (by omega)) := by
        have hm1 : (m + 1) % n < n := Nat.mod_lt _ (by omega)
        have hstep := hVertShift ((m + 1) % n) hm1
        have hmod2 : ((m + 1) % n + 1) % n = (m + 2) % n := hModSucc m n hm
        have heq_idx : V₂[(m + 1) % V₂.length]'(Nat.mod_lt _ (by omega)) =
            V₂[(m + 1) % n]'(by omega) := by
          simp only [hmn]
        rw [heq_idx, hstep]
        congr 1
      rw [hpc2, hv0, hv1]
      by_cases hm1 : m + 1 < n
      · have hm_le : (m : ℝ) + 1 ≤ (n : ℝ) - 1 := by
          have : m + 2 ≤ n := by omega
          have hr : ((m + 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
          push_cast at hr; linarith
        have ht_lt : t < (n : ℝ) - 1 := by linarith
        have hσt : σ t = ((m + 1 : ℕ) : ℝ) + α := by
          dsimp [σ]; rw [if_pos ht_lt, ht_eq]; push_cast; ring
        have hpc1 := hPlDecomp V₁ (σ t) 0 (m + 1) α h3 hm1 hα0 hα1 (by rw [hσt]; ring)
        have hmod1 : (m + 1) % n = m + 1 := Nat.mod_eq_of_lt hm1
        rw [hpc1]
        dsimp [n] at hmod1 ⊢
        simp only [hmod1]
      · have hmeq : m = n - 1 := by omega
        have hm_cast : (m : ℝ) = (n : ℝ) - 1 := by
          rw [hmeq, Nat.cast_sub (by omega), Nat.cast_one]
        have ht_not_lt : ¬ (t < (n : ℝ) - 1) := by linarith
        have hσt : σ t = ((0 : ℕ) : ℝ) + α := by
          dsimp [σ]; rw [if_neg ht_not_lt, ht_eq, hm_cast]; push_cast; ring
        have h0lt : 0 < n := by omega
        have hpc1 := hPlDecomp V₁ (σ t) 0 0 α h3 h0lt hα0 hα1 (by rw [hσt]; ring)
        have hmod1 : (m + 1) % n = 0 := by
          rw [hmeq, show n - 1 + 1 = n by omega, Nat.mod_self]
        have hmod2 : (m + 2) % n = 1 % n := by
          rw [hmeq, show n - 1 + 2 = 1 + n by omega, Nat.add_mod_right]
        rw [hpc1]
        dsimp [n] at hmod1 hmod2 ⊢
        simp only [hmod1, hmod2]
    have hImgEq : plPolyImage V₂ = plPolyImage V₁ := by
      apply Set.Subset.antisymm
      · rintro y ⟨t, ht2, rfl⟩
        have ht : t ∈ Set.Ico (0 : ℝ) (n : ℝ) := by simpa [hn_eq] using ht2
        exact ⟨σ t, hσ_mem t ht, (hCurveShift t ht).symm⟩
      · rintro y ⟨s, hs, rfl⟩
        have ht2 : τ s ∈ Set.Ico (0 : ℝ) (V₂.length : ℝ) := by
          simpa [hn_eq] using hτ_mem s hs
        refine ⟨τ s, ht2, ?_⟩
        rw [hCurveShift (τ s) (hτ_mem s hs), hστ s hs]
    have hSimp2 : IsSimplePoly V₂ := by
      refine ⟨h3_2, ?_⟩
      intro s hs2 t ht2 heq
      have hs : s ∈ Set.Ico (0 : ℝ) (n : ℝ) := by simpa [hn_eq] using hs2
      have ht : t ∈ Set.Ico (0 : ℝ) (n : ℝ) := by simpa [hn_eq] using ht2
      rw [hCurveShift s hs, hCurveShift t ht] at heq
      have hσ_eq := hSimp1.2 (σ s) (hσ_mem s hs) (σ t) (hσ_mem t ht) heq
      calc s = τ (σ s) := (hτσ s hs).symm
        _ = τ (σ t) := by rw [hσ_eq]
        _ = t := hτσ t ht
    have hDisj2 : Disjoint (plPolyImage V₂) avoid := by
      rwa [hImgEq]
    refine ⟨hSimp2, hDisj2, hSimp1, hSimp2, hDisj1, hDisj2, Or.inl ⟨v, vs, rfl, rfl⟩⟩
  have hCyclicChain : ∀ (avoid : Set R3) (V : List R3) (k : ℕ),
      k ≤ V.length → IsSimplePoly V → Disjoint (plPolyImage V) avoid →
      Relation.ReflTransGen (AvoidPLStep avoid) V (V.drop k ++ V.take k) := by
    intro avoid V k hk hSimp hDisj
    suffices hInv :
        IsSimplePoly (V.drop k ++ V.take k) ∧
        Disjoint (plPolyImage (V.drop k ++ V.take k)) avoid ∧
        Relation.ReflTransGen (AvoidPLStep avoid) V (V.drop k ++ V.take k) from hInv.2.2
    induction k with
    | zero =>
        simp only [List.drop_zero, List.take_zero, List.append_nil]
        exact ⟨hSimp, hDisj, Relation.ReflTransGen.refl⟩
    | succ k ih =>
        have hklt : k < V.length := Nat.lt_of_succ_le hk
        obtain ⟨hSk, hDk, hCk⟩ := ih (le_of_lt hklt)
        have hcons : V.drop k ++ V.take k = V[k]'hklt :: (V.drop (k + 1) ++ V.take k) := by
          rw [List.drop_eq_getElem_cons hklt, List.cons_append]
        have happ : (V.drop (k + 1) ++ V.take k) ++ [V[k]'hklt] =
            V.drop (k + 1) ++ V.take (k + 1) := by
          rw [List.append_assoc, List.take_append_getElem hklt]
        rw [hcons] at hSk hDk
        obtain ⟨hS_next, hD_next, hStep⟩ :=
          hCyclicOne avoid (V[k]'hklt) (V.drop (k + 1) ++ V.take k) hSk hDk
        rw [happ] at hS_next hD_next hStep
        rw [← hcons] at hStep
        exact ⟨hS_next, hD_next, Relation.ReflTransGen.tail hCk hStep⟩
  
  have hInteriorStep : ∀ (V_short : List BsPt3) (ia : ℕ) (b_pt : BsPt3),
      bsCheckInteriorTriStepQ256 V_short ia b_pt = true →
      let V_long := V_short.take (ia + 1) ++ [b_pt] ++ V_short.drop (ia + 1)
      let U₁ := V_short.map q256ToR3
      let U₂ := V_long.map q256ToR3
      AvoidElementaryExpand bsAvoidEnvG6 U₁ U₂ ∧
      ((SegmentSimple U₁ ∧ Disjoint (plPolyImage U₁) bsAvoidEnvG6) →
        SegmentSimple U₂ ∧ Disjoint (plPolyImage U₂) bsAvoidEnvG6 ∧
          AvoidPLStep bsAvoidEnvG6 U₁ U₂) ∧
      ((SegmentSimple U₂ ∧ Disjoint (plPolyImage U₂) bsAvoidEnvG6) →
        SegmentSimple U₁ ∧ Disjoint (plPolyImage U₁) bsAvoidEnvG6 ∧
          AvoidPLStep bsAvoidEnvG6 U₂ U₁) := by
    intro V_short ia b_pt hchk
    dsimp only []
    unfold bsCheckInteriorTriStepQ256 at hchk
    dsimp only [] at hchk
    rcases Bool.and_eq_true_iff.mp hchk with ⟨hb_bds, hbody⟩
    rcases Bool.and_eq_true_iff.mp hb_bds with ⟨hia1_b, hia3_b⟩
    have hia1 : 1 ≤ ia := of_decide_eq_true hia1_b
    have hia3 : ia + 3 ≤ V_short.length := of_decide_eq_true hia3_b
    rcases Bool.and_eq_true_iff.mp hbody with ⟨hb12345, htor⟩
    rcases Bool.and_eq_true_iff.mp hb12345 with ⟨hb1234, hg6⟩
    rcases Bool.and_eq_true_iff.mp hb1234 with ⟨hb123, heds⟩
    rcases Bool.and_eq_true_iff.mp hb123 with ⟨hb12, hadjC_raw⟩
    rcases Bool.and_eq_true_iff.mp hb12 with ⟨hcross_b, hadjA_raw⟩
    have hp_lt : ia - 1 < V_short.length := by omega
    have ha_lt : ia < V_short.length := by omega
    have hc_lt : ia + 1 < V_short.length := by omega
    have hn_lt : ia + 2 < V_short.length := by omega
    simp only [List.getD_eq_getElem V_short (0, 0, 0) hp_lt,
        List.getD_eq_getElem V_short (0, 0, 0) ha_lt,
        List.getD_eq_getElem V_short (0, 0, 0) hc_lt,
        List.getD_eq_getElem V_short (0, 0, 0) hn_lt] at hcross_b hadjA_raw hadjC_raw heds hg6 htor
    let p_prev : BsPt3 := V_short[ia - 1]'hp_lt
    let a_pt : BsPt3 := V_short[ia]'ha_lt
    let c_pt : BsPt3 := V_short[ia + 1]'hc_lt
    let p_next : BsPt3 := V_short[ia + 2]'hn_lt
    let U₁ : List R3 := V_short.map q256ToR3
    let V_long : List BsPt3 := V_short.take (ia + 1) ++ [b_pt] ++ V_short.drop (ia + 1)
    let U₂ : List R3 := V_long.map q256ToR3
    have hU1_len : U₁.length = V_short.length := List.length_map _
    have hVlong_len : V_long.length = V_short.length + 1 := by
      dsimp [V_long]
      rw [List.length_append, List.length_append, List.length_take_of_le (by omega),
          List.length_singleton, List.length_drop]
      omega
    have hU2_len : U₂.length = V_short.length + 1 := by
      dsimp [U₂]; rw [List.length_map, hVlong_len]
    let P_prev : R3 := q256ToR3 p_prev
    let A : R3 := q256ToR3 a_pt
    let B : R3 := q256ToR3 b_pt
    let C : R3 := q256ToR3 c_pt
    let P_next : R3 := q256ToR3 p_next
    let Δ : Set R3 := convexHull ℝ ({A, B, C} : Set R3)
    
    have hCrossNe : bsCrossZ (bsSubZ b_pt a_pt) (bsSubZ c_pt a_pt) ≠ (0, 0, 0) := by
      have hf : (bsCrossZ (bsSubZ b_pt a_pt) (bsSubZ c_pt a_pt) == (0, 0, 0)) = false := by
        simpa using hcross_b
      exact beq_eq_false_iff_ne.mp hf
    have hLI : ∀ α β : ℝ, α • (B - A) + β • (C - A) = 0 → α = 0 ∧ β = 0 := by
      intro α β hlin
      let u := bsSubZ b_pt a_pt
      let w := bsSubZ c_pt a_pt
      let cr := bsCrossZ u w
      have h0_raw := congr_arg (fun v : R3 => v 0) hlin
      have h1_raw := congr_arg (fun v : R3 => v 1) hlin
      have h2_raw := congr_arg (fun v : R3 => v 2) hlin
      change α * ((b_pt.1 : ℝ) / 256 - (a_pt.1 : ℝ) / 256) +
          β * ((c_pt.1 : ℝ) / 256 - (a_pt.1 : ℝ) / 256) = 0 at h0_raw
      change α * ((b_pt.2.1 : ℝ) / 256 - (a_pt.2.1 : ℝ) / 256) +
          β * ((c_pt.2.1 : ℝ) / 256 - (a_pt.2.1 : ℝ) / 256) = 0 at h1_raw
      change α * ((b_pt.2.2 : ℝ) / 256 - (a_pt.2.2 : ℝ) / 256) +
          β * ((c_pt.2.2 : ℝ) / 256 - (a_pt.2.2 : ℝ) / 256) = 0 at h2_raw
      have h0 : α * (u.1 : ℝ) + β * (w.1 : ℝ) = 0 := by
        dsimp [u, w, bsSubZ]; push_cast; linarith
      have h1 : α * (u.2.1 : ℝ) + β * (w.2.1 : ℝ) = 0 := by
        dsimp [u, w, bsSubZ]; push_cast; linarith
      have h2 : α * (u.2.2 : ℝ) + β * (w.2.2 : ℝ) = 0 := by
        dsimp [u, w, bsSubZ]; push_cast; linarith
      have hα0 : α * (cr.1 : ℝ) = 0 := by
        have hid : α * ((u.2.1 * w.2.2 - u.2.2 * w.2.1 : ℤ) : ℝ) =
            (w.2.2 : ℝ) * (α * (u.2.1 : ℝ) + β * (w.2.1 : ℝ)) -
            (w.2.1 : ℝ) * (α * (u.2.2 : ℝ) + β * (w.2.2 : ℝ)) := by
          push_cast; ring
        dsimp [cr, bsCrossZ]; rw [hid, h1, h2]; ring
      have hα1 : α * (cr.2.1 : ℝ) = 0 := by
        have hid : α * ((u.2.2 * w.1 - u.1 * w.2.2 : ℤ) : ℝ) =
            (w.1 : ℝ) * (α * (u.2.2 : ℝ) + β * (w.2.2 : ℝ)) -
            (w.2.2 : ℝ) * (α * (u.1 : ℝ) + β * (w.1 : ℝ)) := by
          push_cast; ring
        dsimp [cr, bsCrossZ]; rw [hid, h2, h0]; ring
      have hα2 : α * (cr.2.2 : ℝ) = 0 := by
        have hid : α * ((u.1 * w.2.1 - u.2.1 * w.1 : ℤ) : ℝ) =
            (w.2.1 : ℝ) * (α * (u.1 : ℝ) + β * (w.1 : ℝ)) -
            (w.1 : ℝ) * (α * (u.2.1 : ℝ) + β * (w.2.1 : ℝ)) := by
          push_cast; ring
        dsimp [cr, bsCrossZ]; rw [hid, h0, h1]; ring
      have hβ0 : β * (cr.1 : ℝ) = 0 := by
        have hid : β * ((u.2.1 * w.2.2 - u.2.2 * w.2.1 : ℤ) : ℝ) =
            (u.2.1 : ℝ) * (α * (u.2.2 : ℝ) + β * (w.2.2 : ℝ)) -
            (u.2.2 : ℝ) * (α * (u.2.1 : ℝ) + β * (w.2.1 : ℝ)) := by
          push_cast; ring
        dsimp [cr, bsCrossZ]; rw [hid, h1, h2]; ring
      have hβ1 : β * (cr.2.1 : ℝ) = 0 := by
        have hid : β * ((u.2.2 * w.1 - u.1 * w.2.2 : ℤ) : ℝ) =
            (u.2.2 : ℝ) * (α * (u.1 : ℝ) + β * (w.1 : ℝ)) -
            (u.1 : ℝ) * (α * (u.2.2 : ℝ) + β * (w.2.2 : ℝ)) := by
          push_cast; ring
        dsimp [cr, bsCrossZ]; rw [hid, h2, h0]; ring
      have hβ2 : β * (cr.2.2 : ℝ) = 0 := by
        have hid : β * ((u.1 * w.2.1 - u.2.1 * w.1 : ℤ) : ℝ) =
            (u.1 : ℝ) * (α * (u.2.1 : ℝ) + β * (w.2.1 : ℝ)) -
            (u.2.1 : ℝ) * (α * (u.1 : ℝ) + β * (w.1 : ℝ)) := by
          push_cast; ring
        dsimp [cr, bsCrossZ]; rw [hid, h0, h1]; ring
      by_cases hc0 : cr.1 ≠ 0
      · have hcr_r : (cr.1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc0
        exact ⟨(mul_eq_zero.mp hα0).resolve_right hcr_r, (mul_eq_zero.mp hβ0).resolve_right hcr_r⟩
      · by_cases hc1 : cr.2.1 ≠ 0
        · have hcr_r : (cr.2.1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc1
          exact ⟨(mul_eq_zero.mp hα1).resolve_right hcr_r, (mul_eq_zero.mp hβ1).resolve_right hcr_r⟩
        · have hc2 : cr.2.2 ≠ 0 := by
            intro hc2_0
            apply hCrossNe
            change cr = (0, 0, 0)
            rcases hcr : cr with ⟨x, y, z⟩
            rw [hcr] at hc0 hc1 hc2_0
            have hx0 : x = 0 := Classical.not_not.mp hc0
            have hy0 : y = 0 := Classical.not_not.mp hc1
            exact Prod.ext hx0 (Prod.ext hy0 hc2_0)
          have hcr_r : (cr.2.2 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc2
          exact ⟨(mul_eq_zero.mp hα2).resolve_right hcr_r, (mul_eq_zero.mp hβ2).resolve_right hcr_r⟩
    have hNonCol : ¬ Collinear ℝ ({A, B, C} : Set R3) := by
      intro hCol
      obtain ⟨v, hv⟩ := (collinear_iff_of_mem (show A ∈ ({A, B, C} : Set R3) by simp)).mp hCol
      obtain ⟨rB, hrB⟩ := hv B (by simp)
      obtain ⟨rC, hrC⟩ := hv C (by simp)
      rw [vadd_eq_add] at hrB hrC
      by_cases hrB0 : rB = 0
      · have hBA : B - A = 0 := by rw [hrB, hrB0, zero_smul, zero_add, sub_self]
        have h10 := (hLI 1 0 (by rw [hBA]; simp)).1
        norm_num at h10
      · have hrel : rC • (B - A) + (-rB) • (C - A) = 0 := by
          rw [hrB, hrC]; module
        have h0 := (hLI rC (-rB) hrel).2
        exact hrB0 (neg_eq_zero.mp h0)
    have hAB_ne : A ≠ B := fun h => by
      have := (hLI 1 0 (by rw [h]; simp)).1; norm_num at this
    have hAC_ne : A ≠ C := fun h => by
      have := (hLI 0 1 (by rw [h]; simp)).2; norm_num at this
    have hBC_ne : B ≠ C := fun h => by
      have := (hLI 1 (-1) (by rw [h]; module)).1; norm_num at this
    have hC_not_AB : C ∉ segment ℝ A B := by
      rintro ⟨a, b, _, _, hab, heq⟩
      have ha_eq : a = 1 - b := by linarith
      have hrel : b • (B - A) + (-1 : ℝ) • (C - A) = 0 := by
        calc b • (B - A) + (-1 : ℝ) • (C - A)
            = ((1 - b) • A + b • B) - C := by module
          _ = (a • A + b • B) - C := by rw [ha_eq]
          _ = 0 := sub_eq_zero.mpr heq
      have := (hLI b (-1) hrel).2
      norm_num at this
    have hA_not_BC : A ∉ segment ℝ B C := by
      rintro ⟨a, b, _, _, hab, heq⟩
      have hrel : a • (B - A) + b • (C - A) = 0 := by
        calc a • (B - A) + b • (C - A)
            = (a • B + b • C) - (a + b) • A := by module
          _ = A - (1 : ℝ) • A := by rw [heq, hab]
          _ = 0 := by simp
      obtain ⟨ha0, hb0⟩ := hLI a b hrel
      linarith
    have hAB_BC_sub : segment ℝ A B ∩ segment ℝ B C ⊆ {B} := by
      rintro x ⟨⟨a1, b1, _, _, hab1, rfl⟩, ⟨a2, b2, _, _, hab2, heq⟩⟩
      have ha1 : a1 = 1 - b1 := by linarith
      have ha2 : a2 = 1 - b2 := by linarith
      have hrel : (b1 - (1 - b2)) • (B - A) + (-b2) • (C - A) = 0 := by
        calc (b1 - (1 - b2)) • (B - A) + (-b2) • (C - A)
            = ((1 - b1) • A + b1 • B) - ((1 - b2) • B + b2 • C) := by module
          _ = (a1 • A + b1 • B) - (a2 • B + b2 • C) := by rw [← ha1, ← ha2]
          _ = 0 := sub_eq_zero.mpr heq.symm
      obtain ⟨_, hnb2⟩ := hLI (b1 - (1 - b2)) (-b2) hrel
      have hb2_eq : b2 = 0 := by linarith
      have ha2_eq : a2 = 1 := by linarith
      rw [← heq]
      simp [ha2_eq, hb2_eq]
    
    have hPrev_Δ : segment ℝ P_prev A ∩ Δ ⊆ {A} := by
      simpa [P_prev, A, B, C, Δ, hQ256Eq] using
        hAdjTriSound 256 p_prev a_pt b_pt c_pt (by norm_num) hadjA_raw
    have hNext_Δ : segment ℝ C P_next ∩ Δ ⊆ {C} := by
      have hset : ({bsScaleToR3 256 c_pt, bsScaleToR3 256 a_pt, bsScaleToR3 256 b_pt} : Set R3) =
          ({bsScaleToR3 256 a_pt, bsScaleToR3 256 b_pt, bsScaleToR3 256 c_pt} : Set R3) := by
        ext x; simp; tauto
      have hraw := hAdjTriSound 256 p_next c_pt a_pt b_pt (by norm_num) hadjC_raw
      rw [hset] at hraw
      rw [segment_symm]
      simpa [P_next, C, A, B, Δ, hQ256Eq] using hraw
    have hNonInc_Δ : ∀ (j : ℕ) (hj : j < V_short.length),
        j ≠ ia - 1 → j ≠ ia → j ≠ ia + 1 →
        Disjoint
          (segment ℝ (U₁[j]'(by omega))
            (U₁[(j + 1) % U₁.length]'(Nat.mod_lt _ (by omega))))
          Δ := by
      intro j hj hj_m1 hj_0 hj_p1
      let ej := [V_short.getD j (0, 0, 0), V_short.getD ((j + 1) % V_short.length) (0, 0, 0)]
      have hej : (j, ej) ∈ bsEdgesIdxZ V_short :=
        List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
      have hor := List.all_eq_true.mp heds (j, ej) hej
      have hf1 : decide (j = ia - 1) = false := decide_eq_false hj_m1
      have hf2 : decide (j = ia) = false := decide_eq_false hj_0
      have hf3 : decide (j = ia + 1) = false := decide_eq_false hj_p1
      simp only [hf1, hf2, hf3, Bool.false_or] at hor
      have hdisj := hPolySepSound 256 ej [a_pt, b_pt, c_pt] (by norm_num) hor
      have hjn : (j + 1) % V_short.length < V_short.length := Nat.mod_lt _ (by omega)
      dsimp [ej] at hdisj
      rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hjn, hHull2, hHull3] at hdisj
      simpa [U₁, Δ, A, B, C, hQ256Eq] using hdisj
    have hDisjΔ : Disjoint Δ bsAvoidEnvG6 := by
      have hDisjT : Disjoint Δ rbgTorus3 := by
        have hd := hAvoidsTorusSound 256 [a_pt, b_pt, c_pt]
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) htor
        rw [hHull3] at hd
        simpa [Δ, A, B, C, hQ256Eq] using hd
      have hHullEq : bsHullSet 1048576 (bsScaleList 4096 [a_pt, b_pt, c_pt]) = Δ := by
        dsimp [bsScaleList, List.map]
        rw [hHull3, hScale4096, hScale4096, hScale4096]
      have hGrLen : bsGreenQ256.length = 4 := by
        unfold bsGreenQ256 bsScaleList frame6GreenQ64; rfl
      have hDisjEd : Disjoint Δ (plEdgeUnion frame6GreenVerts) := by
        rw [← hHullEq, ← hGreenEq]
        unfold plEdgeUnion
        rw [Set.disjoint_iUnion_right]
        intro i
        obtain ⟨e, he_mem, he_eq⟩ := hEdge20 bsGreenQ256 i
        rw [← he_eq]
        exact hPolySepSound 1048576 _ e (by norm_num)
          (List.all_eq_true.mp hg6 e (List.mem_append_left _ he_mem))
      have hCornerCongr : ∀ {W₁ W₂ : List R3} (_ : W₁ = W₂) (ε : ℝ)
          (k₁ : Fin W₁.length) (k₂ : Fin W₂.length),
          k₁.val = k₂.val → cornerTri W₁ ε k₁ = cornerTri W₂ ε k₂ := by
        rintro _ _ rfl _ ⟨v, _⟩ ⟨v, _⟩ rfl; rfl
      have hDisjCr : Disjoint Δ
          (⋃ k : Fin frame6GreenVerts.length, cornerTri frame6GreenVerts (3 / 1024 : ℝ) k) := by
        rw [← hHullEq, Set.disjoint_iUnion_right]
        intro k
        let k' : Fin (bsGreenQ256.map q256ToR3).length := ⟨k.val, by rw [hGreenEq]; exact k.isLt⟩
        have hck_eq : cornerTri frame6GreenVerts (3 / 1024 : ℝ) k =
            bsHullSet 1048576 (bsCornerTri20FromQ256 bsGreenQ256 12 k.val) := by
          have h12 : ((12 : ℤ) : ℝ) / 4096 = (3 / 1024 : ℝ) := by norm_num
          have hc := hCornerHull20 bsGreenQ256 12 (by omega) (by omega) (by omega) k'
          rw [hc, h12]
          exact hCornerCongr hGreenEq.symm (3 / 1024 : ℝ) k k' rfl
        rw [hck_eq]
        have hk4 : k.val < 4 := by
          have : frame6GreenVerts.length = 4 := by rw [← hGreenEq, List.length_map, hGrLen]
          omega
        have ht_mem : bsCornerTri20FromQ256 bsGreenQ256 12 k.val ∈ bsG6Env20 :=
          List.mem_append_right _ (List.mem_map.mpr ⟨k.val, List.mem_range.mpr hk4, rfl⟩)
        exact hPolySepSound 1048576 _ _ (by norm_num) (List.all_eq_true.mp hg6 _ ht_mem)
      exact (hDisjT.union_right hDisjEd).union_right hDisjCr
    
    let L₁ : List R3 := U₁.take ia
    let L₂ : List R3 := U₁.drop (ia + 2)
    have hU1_ia : U₁[ia]'(by omega) = A := by simp [U₁, A, a_pt]
    have hU1_ia1 : U₁[ia + 1]'(by omega) = C := by simp [U₁, C, c_pt]
    have hU1_prev : U₁[ia - 1]'(by omega) = P_prev := by simp [U₁, P_prev, p_prev]
    have hU1_next : U₁[ia + 2]'(by omega) = P_next := by simp [U₁, P_next, p_next]
    have hTake_ia1 : U₁.take (ia + 1) = L₁ ++ [A] := by
      dsimp [L₁]
      rw [← List.take_append_getElem (show ia < U₁.length by omega), hU1_ia]
    have hDrop_ia1 : U₁.drop (ia + 1) = C :: L₂ := by
      dsimp [L₂]
      rw [List.drop_eq_getElem_cons (by omega), hU1_ia1]
    have hU1_decomp : U₁ = L₁ ++ [A, C] ++ L₂ := by
      conv_lhs => rw [← List.take_append_drop (ia + 1) U₁]
      rw [hTake_ia1, hDrop_ia1]
      simp [List.append_assoc]
    have hU2_eq_take : U₂ = U₁.take (ia + 1) ++ [B] ++ U₁.drop (ia + 1) := by
      dsimp [U₂, V_long, U₁, B]
      simp [List.map_append, List.map_take, List.map_drop]
    have hU2_decomp : U₂ = L₁ ++ [A, B, C] ++ L₂ := by
      rw [hU2_eq_take, hTake_ia1, hDrop_ia1]
      simp [List.append_assoc]
    have hEmptyInt : plPolyImage U₁ ∩ Δ = segment ℝ A C := by
      rw [hImgEqEdge U₁ (by omega)]
      apply Set.Subset.antisymm
      · rintro x ⟨hx_ed, hx_Δ⟩
        rcases Set.mem_iUnion.mp hx_ed with ⟨j, hx_j⟩
        have hj : j.val < V_short.length := by have := j.isLt; omega
        by_cases hj_ia : j.val = ia
        · have hj1 : (j.val + 1) % U₁.length = ia + 1 := by
            rw [hj_ia, hU1_len, Nat.mod_eq_of_lt hc_lt]
          have hs_eq : segment ℝ (U₁[j.val]'j.isLt)
              (U₁[(j.val + 1) % U₁.length]'(Nat.mod_lt _ (by omega))) = segment ℝ A C := by
            have h1 : U₁[j.val]'j.isLt = A := by simp only [hj_ia, hU1_ia]
            have h2 : U₁[(j.val + 1) % U₁.length]'(Nat.mod_lt _ (by omega)) = C := by
              simp only [hj1, hU1_ia1]
            rw [h1, h2]
          rwa [hs_eq] at hx_j
        · by_cases hj_m1 : j.val = ia - 1
          · have hj1 : (j.val + 1) % U₁.length = ia := by
              rw [hj_m1, show ia - 1 + 1 = ia by omega, hU1_len, Nat.mod_eq_of_lt ha_lt]
            have hs_eq : segment ℝ (U₁[j.val]'j.isLt)
                (U₁[(j.val + 1) % U₁.length]'(Nat.mod_lt _ (by omega))) = segment ℝ P_prev A := by
              have h1 : U₁[j.val]'j.isLt = P_prev := by simp only [hj_m1, hU1_prev]
              have h2 : U₁[(j.val + 1) % U₁.length]'(Nat.mod_lt _ (by omega)) = A := by
                simp only [hj1, hU1_ia]
              rw [h1, h2]
            rw [hs_eq] at hx_j
            have hxA : x = A := hPrev_Δ ⟨hx_j, hx_Δ⟩
            rw [hxA]; exact left_mem_segment ℝ A C
          · by_cases hj_p1 : j.val = ia + 1
            · have hj1 : (j.val + 1) % U₁.length = ia + 2 := by
                rw [hj_p1, hU1_len, Nat.mod_eq_of_lt hn_lt]
              have hs_eq : segment ℝ (U₁[j.val]'j.isLt)
                  (U₁[(j.val + 1) % U₁.length]'(Nat.mod_lt _ (by omega))) = segment ℝ C P_next := by
                have h1 : U₁[j.val]'j.isLt = C := by simp only [hj_p1, hU1_ia1]
                have h2 : U₁[(j.val + 1) % U₁.length]'(Nat.mod_lt _ (by omega)) = P_next := by
                  simp only [hj1, hU1_next]
                rw [h1, h2]
              rw [hs_eq] at hx_j
              have hxC : x = C := hNext_Δ ⟨hx_j, hx_Δ⟩
              rw [hxC]; exact right_mem_segment ℝ A C
            · exact False.elim (Set.disjoint_left.mp
                (hNonInc_Δ j.val hj hj_m1 hj_ia hj_p1) hx_j hx_Δ)
      · intro x hx_AC
        refine ⟨?_, segment_subset_convexHull (by simp) (by simp) hx_AC⟩
        refine Set.mem_iUnion.mpr ⟨⟨ia, by omega⟩, ?_⟩
        have hmod : (ia + 1) % U₁.length = ia + 1 := by
          rw [hU1_len]; exact Nat.mod_eq_of_lt hc_lt
        have h1 : U₁[ia]'(by omega) = A := hU1_ia
        have h2 : U₁[(ia + 1) % U₁.length]'(Nat.mod_lt _ (by omega)) = C := by
          simp only [hmod, hU1_ia1]
        dsimp only []
        rwa [h1, h2]
    have hExpand : AvoidElementaryExpand bsAvoidEnvG6 U₁ U₂ :=
      ⟨L₁, A, B, C, L₂, hU1_decomp, hU2_decomp, hNonCol, hEmptyInt, hDisjΔ⟩
    
    have hRawLen1 : (V_short.map q256ToR3).length = V_short.length := List.length_map _
    have hRawLen2 :
        ((V_short.take (ia + 1) ++ [b_pt] ++ V_short.drop (ia + 1)).map q256ToR3).length =
          V_short.length + 1 := hU2_len
    have hLenTakeB : (U₁.take (ia + 1) ++ [B]).length = ia + 2 := by
      rw [List.length_append, List.length_take_of_le (by omega), List.length_singleton]
    have hV2_le : ∀ (k : ℕ) (hk : k ≤ ia),
        U₂[k]'(by omega) = U₁[k]'(by omega) := by
      intro k hk
      have hk1 : k < (U₁.take (ia + 1)).length := by
        rw [List.length_take_of_le (by omega)]; omega
      have hk2 : k < (U₁.take (ia + 1) ++ [B]).length := by omega
      have h_eq : U₂[k]'(by omega) =
          (U₁.take (ia + 1) ++ [B] ++ U₁.drop (ia + 1))[k]'(by
            rw [← hU2_eq_take]; omega) := by
        congr 1
      rw [h_eq, List.getElem_append_left hk2, List.getElem_append_left hk1, List.getElem_take]
    have hV2_mid : U₂[ia + 1]'(by omega) = B := by
      have hk2 : ia + 1 < (U₁.take (ia + 1) ++ [B]).length := by omega
      have hk1 : (U₁.take (ia + 1)).length ≤ ia + 1 := by
        rw [List.length_take_of_le (by omega)]
      have h_eq : U₂[ia + 1]'(by omega) =
          (U₁.take (ia + 1) ++ [B] ++ U₁.drop (ia + 1))[ia + 1]'(by
            rw [← hU2_eq_take]; omega) := by
        congr 1
      rw [h_eq, List.getElem_append_left hk2, List.getElem_append_right hk1]
      simp [List.length_take_of_le (show ia + 1 ≤ U₁.length by omega)]
    have hV2_ge : ∀ (j : ℕ), ia + 1 ≤ j → ∀ (hj : j < V_short.length),
        U₂[j + 1]'(by omega) = U₁[j]'(by omega) := by
      intro j hj_lo hj
      have hk2 : (U₁.take (ia + 1) ++ [B]).length ≤ j + 1 := by omega
      have h_eq : U₂[j + 1]'(by omega) =
          (U₁.take (ia + 1) ++ [B] ++ U₁.drop (ia + 1))[j + 1]'(by
            rw [← hU2_eq_take]; omega) := by
        congr 1
      rw [h_eq, List.getElem_append_right hk2, List.getElem_drop]
      congr 1
      omega
    let e1 : ∀ (j : ℕ), j < V_short.length → Set R3 := fun j hj =>
      segment ℝ (U₁[j]'(by omega)) (U₁[(j + 1) % U₁.length]'(Nat.mod_lt _ (by omega)))
    let e2 : ∀ (k : ℕ), k < V_short.length + 1 → Set R3 := fun k hk =>
      segment ℝ (U₂[k]'(by omega)) (U₂[(k + 1) % U₂.length]'(Nat.mod_lt _ (by omega)))
    have he1_prev : e1 (ia - 1) hp_lt = segment ℝ P_prev A := by
      dsimp [e1]
      have hm1 : (ia - 1 + 1) % U₁.length = ia := by
        rw [show ia - 1 + 1 = ia by omega]
        exact Nat.mod_eq_of_lt (by omega)
      have h2 : U₁[(ia - 1 + 1) % U₁.length]'(Nat.mod_lt _ (by omega)) = A := by
        simp only [hm1, hU1_ia]
      rw [hU1_prev, h2]
    have he1_ia : e1 ia ha_lt = segment ℝ A C := by
      dsimp [e1]
      have hm1 : (ia + 1) % U₁.length = ia + 1 := Nat.mod_eq_of_lt (by omega)
      have h2 : U₁[(ia + 1) % U₁.length]'(Nat.mod_lt _ (by omega)) = C := by
        simp only [hm1, hU1_ia1]
      rw [hU1_ia, h2]
    have he1_next : e1 (ia + 1) hc_lt = segment ℝ C P_next := by
      dsimp [e1]
      have hm1 : (ia + 1 + 1) % U₁.length = ia + 2 := Nat.mod_eq_of_lt (by omega)
      have h2 : U₁[(ia + 1 + 1) % U₁.length]'(Nat.mod_lt _ (by omega)) = P_next := by
        simp only [hm1, hU1_next]
      rw [hU1_ia1, h2]
    have he2_lt : ∀ (j : ℕ) (hj : j < ia), e2 j (by omega) = e1 j (by omega) := by
      intro j hj
      dsimp [e2, e1]
      have hm1 : (j + 1) % U₁.length = j + 1 := Nat.mod_eq_of_lt (by omega)
      have hm2 : (j + 1) % U₂.length = j + 1 := Nat.mod_eq_of_lt (by omega)
      have hv1 : U₂[j]'(by omega) = U₁[j]'(by omega) := hV2_le j (by omega)
      have hv2 : U₂[(j + 1) % U₂.length]'(Nat.mod_lt _ (by omega)) =
          U₁[(j + 1) % U₁.length]'(Nat.mod_lt _ (by omega)) := by
        simp only [hm1, hm2]
        exact hV2_le (j + 1) (by omega)
      rw [hv1, hv2]
    have he2_ia : e2 ia (by omega) = segment ℝ A B := by
      dsimp [e2]
      have hm2 : (ia + 1) % U₂.length = ia + 1 := Nat.mod_eq_of_lt (by omega)
      have hv1 : U₂[ia]'(by omega) = A := by rw [hV2_le ia le_rfl, hU1_ia]
      have hv2 : U₂[(ia + 1) % U₂.length]'(Nat.mod_lt _ (by omega)) = B := by
        simp only [hm2, hV2_mid]
      rw [hv1, hv2]
    have he2_ia1 : e2 (ia + 1) (by omega) = segment ℝ B C := by
      dsimp [e2]
      have hm2 : (ia + 1 + 1) % U₂.length = (ia + 1) + 1 := Nat.mod_eq_of_lt (by omega)
      have hv2 : U₂[(ia + 1 + 1) % U₂.length]'(Nat.mod_lt _ (by omega)) = C := by
        simp only [hm2]
        rw [hV2_ge (ia + 1) le_rfl hc_lt, hU1_ia1]
      rw [hV2_mid, hv2]
    have he2_gt : ∀ (j : ℕ), ia + 1 ≤ j → ∀ (hj : j < V_short.length),
        e2 (j + 1) (by omega) = e1 j hj := by
      intro j hj_lo hj
      dsimp [e2, e1]
      have hv1 : U₂[j + 1]'(by omega) = U₁[j]'(by omega) := hV2_ge j hj_lo hj
      have hv2 : U₂[(j + 1 + 1) % U₂.length]'(Nat.mod_lt _ (by omega)) =
          U₁[(j + 1) % U₁.length]'(Nat.mod_lt _ (by omega)) := by
        by_cases hj1 : j + 1 < V_short.length
        · have hm1 : (j + 1) % U₁.length = j + 1 := Nat.mod_eq_of_lt (by omega)
          have hm2 : (j + 1 + 1) % U₂.length = (j + 1) + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [hm1, hm2]
          exact hV2_ge (j + 1) (by omega) hj1
        · have hm1 : (j + 1) % U₁.length = 0 := by
            rw [show j + 1 = U₁.length by omega, Nat.mod_self]
          have hm2 : (j + 1 + 1) % U₂.length = 0 := by
            rw [show j + 1 + 1 = U₂.length by omega, Nat.mod_self]
          simp only [hm1, hm2]
          exact hV2_le 0 (by omega)
      rw [hv1, hv2]
    have hAB_sub_Δ : segment ℝ A B ⊆ Δ := segment_subset_convexHull (by simp) (by simp)
    have hBC_sub_Δ : segment ℝ B C ⊆ Δ := segment_subset_convexHull (by simp) (by simp)
    have hAC_sub_Δ : segment ℝ A C ⊆ Δ := segment_subset_convexHull (by simp) (by simp)
    let idxBack : ℕ → ℕ := fun k => if k < ia then k else k - 1
    have hBackProps : ∀ (k : ℕ) (hk : k < V_short.length + 1) (hne0 : k ≠ ia) (hne1 : k ≠ ia + 1),
        idxBack k < V_short.length ∧ idxBack k ≠ ia ∧
        e2 k hk = e1 (idxBack k) (by dsimp [idxBack]; split_ifs <;> omega) := by
      intro k hk hne0 hne1
      by_cases hlt : k < ia
      · have hidx : idxBack k = k := if_pos hlt
        refine ⟨by rw [hidx]; omega, by rw [hidx]; omega, ?_⟩
        have hrhs : e1 (idxBack k) (by rw [hidx]; omega) = e1 k (by omega) := by
          dsimp [e1]; simp only [hidx]
        rw [hrhs, he2_lt k hlt]
      · have hidx : idxBack k = k - 1 := if_neg hlt
        have hk_ge : ia + 2 ≤ k := by omega
        have hj_lo : ia + 1 ≤ k - 1 := by omega
        have hj_lt : k - 1 < V_short.length := by omega
        refine ⟨by rw [hidx]; exact hj_lt, by rw [hidx]; omega, ?_⟩
        have hk_eq : k = (k - 1) + 1 := by omega
        have heq_e2 : e2 k hk = e2 ((k - 1) + 1) (by omega) := by
          dsimp [e2]; simp only [← hk_eq]
        have hrhs : e1 (idxBack k) (by rw [hidx]; exact hj_lt) = e1 (k - 1) hj_lt := by
          dsimp [e1]; simp only [hidx]
        rw [heq_e2, hrhs, he2_gt (k - 1) hj_lo hj_lt]
    refine ⟨hExpand, ?_, ?_⟩
    · 
      rintro ⟨hSeg1, hDisj1⟩
      have hDisj2 : Disjoint (plPolyImage U₂) bsAvoidEnvG6 := by
        rw [hImgEqEdge U₁ (by omega)] at hDisj1
        rw [hImgEqEdge U₂ (by omega)]
        unfold plEdgeUnion at hDisj1 ⊢
        rw [Set.disjoint_iUnion_left] at hDisj1 ⊢
        intro k
        have hk : k.val < V_short.length + 1 := by have := k.isLt; omega
        change Disjoint (e2 k.val hk) bsAvoidEnvG6
        by_cases hk0 : k.val = ia
        · have he_eq : e2 k.val hk = segment ℝ A B := by
            have : e2 k.val hk = e2 ia (by omega) := by dsimp [e2]; simp only [hk0]
            rw [this, he2_ia]
          rw [he_eq]; exact hDisjΔ.mono_left hAB_sub_Δ
        · by_cases hk1 : k.val = ia + 1
          · have he_eq : e2 k.val hk = segment ℝ B C := by
              have : e2 k.val hk = e2 (ia + 1) (by omega) := by dsimp [e2]; simp only [hk1]
              rw [this, he2_ia1]
            rw [he_eq]; exact hDisjΔ.mono_left hBC_sub_Δ
          · obtain ⟨hj, _, he_eq⟩ := hBackProps k.val hk hk0 hk1
            rw [he_eq]; exact hDisj1 ⟨idxBack k.val, by omega⟩
      have hSeg2 : SegmentSimple U₂ := by
        rcases hSeg1 with ⟨_, hNe1, hAdj1, hDisjPair1⟩
        refine ⟨by omega, ?_, ?_, ?_⟩
        · intro k
          have hk : k.val < V_short.length + 1 := by have := k.isLt; omega
          by_cases hklt : k.val < ia
          · have hm1 : (k.val + 1) % U₁.length = k.val + 1 := Nat.mod_eq_of_lt (by omega)
            have hm2 : (k.val + 1) % U₂.length = k.val + 1 := Nat.mod_eq_of_lt (by omega)
            have hv1 : U₂[k.val]'k.isLt = U₁[k.val]'(by omega) := hV2_le k.val (by omega)
            have hv2 : U₂[(k.val + 1) % U₂.length]'(Nat.mod_lt _ (by omega)) =
                U₁[(k.val + 1) % U₁.length]'(Nat.mod_lt _ (by omega)) := by
              simp only [hm1, hm2]; exact hV2_le (k.val + 1) (by omega)
            rw [hv1, hv2]; exact hNe1 ⟨k.val, by omega⟩
          · by_cases hk0 : k.val = ia
            · have hm2 : (k.val + 1) % U₂.length = ia + 1 := by
                rw [hk0]; exact Nat.mod_eq_of_lt (by omega)
              have hv1 : U₂[k.val]'k.isLt = A := by
                simp only [hk0]; rw [hV2_le ia le_rfl, hU1_ia]
              have hv2 : U₂[(k.val + 1) % U₂.length]'(Nat.mod_lt _ (by omega)) = B := by
                simp only [hm2, hV2_mid]
              rw [hv1, hv2]; exact hAB_ne
            · by_cases hk1 : k.val = ia + 1
              · have hm2 : (k.val + 1) % U₂.length = (ia + 1) + 1 := by
                  rw [hk1]; exact Nat.mod_eq_of_lt (by omega)
                have hv1 : U₂[k.val]'k.isLt = B := by simp only [hk1, hV2_mid]
                have hv2 : U₂[(k.val + 1) % U₂.length]'(Nat.mod_lt _ (by omega)) = C := by
                  simp only [hm2]; rw [hV2_ge (ia + 1) le_rfl hc_lt, hU1_ia1]
                rw [hv1, hv2]; exact hBC_ne
              · let j := k.val - 1
                have hj_lo : ia + 1 ≤ j := by omega
                have hj_lt : j < V_short.length := by omega
                have hk_eq : k.val = j + 1 := by omega
                have hv1 : U₂[k.val]'k.isLt = U₁[j]'(by omega) := by
                  have : U₂[k.val]'k.isLt = U₂[j + 1]'(by omega) := by simp only [hk_eq]
                  rw [this]; exact hV2_ge j hj_lo hj_lt
                have hv2 : U₂[(k.val + 1) % U₂.length]'(Nat.mod_lt _ (by omega)) =
                    U₁[(j + 1) % U₁.length]'(Nat.mod_lt _ (by omega)) := by
                  by_cases hj1 : j + 1 < V_short.length
                  · have hm1 : (j + 1) % U₁.length = j + 1 := Nat.mod_eq_of_lt (by omega)
                    have hm2 : (k.val + 1) % U₂.length = (j + 1) + 1 := by
                      rw [hk_eq]; exact Nat.mod_eq_of_lt (by omega)
                    simp only [hm1, hm2]; exact hV2_ge (j + 1) (by omega) hj1
                  · have hm1 : (j + 1) % U₁.length = 0 := by
                      rw [show j + 1 = U₁.length by omega, Nat.mod_self]
                    have hm2 : (k.val + 1) % U₂.length = 0 := by
                      rw [show k.val + 1 = U₂.length by omega, Nat.mod_self]
                    simp only [hm1, hm2]; exact hV2_le 0 (by omega)
                rw [hv1, hv2]; exact hNe1 ⟨j, by omega⟩
        · intro k
          have hk : k.val < V_short.length + 1 := by have := k.isLt; omega
          have hseg_next : segment ℝ (U₂[(k.val + 1) % U₂.length]'(Nat.mod_lt _ (by omega)))
              (U₂[(k.val + 2) % U₂.length]'(Nat.mod_lt _ (by omega))) =
              e2 ((k.val + 1) % U₂.length) (by rw [← hU2_len]; exact Nat.mod_lt _ (by omega)) := by
            dsimp [e2]
            have hmod : ((k.val + 1) % U₂.length + 1) % U₂.length = (k.val + 2) % U₂.length :=
              hModSucc k.val U₂.length k.isLt
            have hv : U₂[((k.val + 1) % U₂.length + 1) % U₂.length]'(Nat.mod_lt _ (by omega)) =
                U₂[(k.val + 2) % U₂.length]'(Nat.mod_lt _ (by omega)) := by
              simp only [hmod]
            rw [hv]
          change e2 k.val hk ∩ _ ⊆ _
          rw [hseg_next]
          by_cases hk_m1 : k.val = ia - 1
          · have hm2 : (k.val + 1) % U₂.length = ia := by
              rw [hk_m1, show ia - 1 + 1 = ia by omega]; exact Nat.mod_eq_of_lt (by omega)
            have he_a : e2 k.val hk = segment ℝ P_prev A := by
              have : e2 k.val hk = e2 (ia - 1) (by omega) := by dsimp [e2]; simp only [hk_m1]
              rw [this, he2_lt (ia - 1) (by omega), he1_prev]
            have he_b : e2 ((k.val + 1) % U₂.length) (by rw [← hU2_len]; exact Nat.mod_lt _ (by omega)) =
                segment ℝ A B := by
              have : e2 ((k.val + 1) % U₂.length) (by rw [← hU2_len]; exact Nat.mod_lt _ (by omega)) =
                  e2 ia (by omega) := by dsimp [e2]; simp only [hm2]
              rw [this, he2_ia]
            have hv_mid : U₂[(k.val + 1) % U₂.length]'(Nat.mod_lt _ (by omega)) = A := by
              simp only [hm2]; rw [hV2_le ia le_rfl, hU1_ia]
            rw [he_a, he_b, hv_mid]
            exact fun x hx => hPrev_Δ ⟨hx.1, hAB_sub_Δ hx.2⟩
          · by_cases hk_0 : k.val = ia
            · have hm2 : (k.val + 1) % U₂.length = ia + 1 := by
                rw [hk_0]; exact Nat.mod_eq_of_lt (by omega)
              have he_a : e2 k.val hk = segment ℝ A B := by
                have : e2 k.val hk = e2 ia (by omega) := by dsimp [e2]; simp only [hk_0]
                rw [this, he2_ia]
              have he_b : e2 ((k.val + 1) % U₂.length) (by rw [← hU2_len]; exact Nat.mod_lt _ (by omega)) =
                  segment ℝ B C := by
                have : e2 ((k.val + 1) % U₂.length) (by rw [← hU2_len]; exact Nat.mod_lt _ (by omega)) =
                    e2 (ia + 1) (by omega) := by dsimp [e2]; simp only [hm2]
                rw [this, he2_ia1]
              have hv_mid : U₂[(k.val + 1) % U₂.length]'(Nat.mod_lt _ (by omega)) = B := by
                simp only [hm2, hV2_mid]
              rw [he_a, he_b, hv_mid]
              exact hAB_BC_sub
            · by_cases hk_p1 : k.val = ia + 1
              · have hm2 : (k.val + 1) % U₂.length = ia + 2 := by
                  rw [hk_p1]; exact Nat.mod_eq_of_lt (by omega)
                have he_a : e2 k.val hk = segment ℝ B C := by
                  have : e2 k.val hk = e2 (ia + 1) (by omega) := by dsimp [e2]; simp only [hk_p1]
                  rw [this, he2_ia1]
                have he_b : e2 ((k.val + 1) % U₂.length) (by rw [← hU2_len]; exact Nat.mod_lt _ (by omega)) =
                    segment ℝ C P_next := by
                  have : e2 ((k.val + 1) % U₂.length) (by rw [← hU2_len]; exact Nat.mod_lt _ (by omega)) =
                      e2 ((ia + 1) + 1) (by omega) := by dsimp [e2]; simp only [hm2]
                  rw [this, he2_gt (ia + 1) le_rfl hc_lt, he1_next]
                have hv_mid : U₂[(k.val + 1) % U₂.length]'(Nat.mod_lt _ (by omega)) = C := by
                  simp only [hm2]; rw [hV2_ge (ia + 1) le_rfl hc_lt, hU1_ia1]
                rw [he_a, he_b, hv_mid]
                exact fun x hx => hNext_Δ ⟨hx.2, hBC_sub_Δ hx.1⟩
              · by_cases hk_lt : k.val < ia - 1
                · have hm2 : (k.val + 1) % U₂.length = k.val + 1 := Nat.mod_eq_of_lt (by omega)
                  have hm1 : (k.val + 1) % U₁.length = k.val + 1 := Nat.mod_eq_of_lt (by omega)
                  have he_a : e2 k.val hk = e1 k.val (by omega) := he2_lt k.val (by omega)
                  have he_b : e2 ((k.val + 1) % U₂.length) (by rw [← hU2_len]; exact Nat.mod_lt _ (by omega)) =
                      e1 (k.val + 1) (by omega) := by
                    have : e2 ((k.val + 1) % U₂.length) (by rw [← hU2_len]; exact Nat.mod_lt _ (by omega)) =
                        e2 (k.val + 1) (by omega) := by dsimp [e2]; simp only [hm2]
                    rw [this, he2_lt (k.val + 1) (by omega)]
                  have hv_mid : U₂[(k.val + 1) % U₂.length]'(Nat.mod_lt _ (by omega)) =
                      U₁[(k.val + 1) % U₁.length]'(Nat.mod_lt _ (by omega)) := by
                    simp only [hm1, hm2]; exact hV2_le (k.val + 1) (by omega)
                  have he1_next_k : e1 (k.val + 1) (by omega) =
                      segment ℝ (U₁[(k.val + 1) % U₁.length]'(Nat.mod_lt _ (by omega)))
                        (U₁[(k.val + 2) % U₁.length]'(Nat.mod_lt _ (by omega))) := by
                    dsimp [e1]; simp only [hm1]
                  rw [he_a, he_b, hv_mid, he1_next_k]
                  exact hAdj1 ⟨k.val, by omega⟩
                · let j := k.val - 1
                  have hj_lo : ia + 1 ≤ j := by omega
                  have hj_lt : j < V_short.length := by omega
                  have hk_eq : k.val = j + 1 := by omega
                  have he_a : e2 k.val hk = e1 j hj_lt := by
                    have : e2 k.val hk = e2 (j + 1) (by omega) := by dsimp [e2]; simp only [hk_eq]
                    rw [this, he2_gt j hj_lo hj_lt]
                  by_cases hj1 : j + 1 < V_short.length
                  · have hm2 : (k.val + 1) % U₂.length = (j + 1) + 1 := by
                      rw [hk_eq]; exact Nat.mod_eq_of_lt (by omega)
                    have hm1 : (j + 1) % U₁.length = j + 1 := Nat.mod_eq_of_lt (by omega)
                    have he_b : e2 ((k.val + 1) % U₂.length) (by rw [← hU2_len]; exact Nat.mod_lt _ (by omega)) =
                        e1 (j + 1) hj1 := by
                      have : e2 ((k.val + 1) % U₂.length) (by rw [← hU2_len]; exact Nat.mod_lt _ (by omega)) =
                          e2 ((j + 1) + 1) (by omega) := by dsimp [e2]; simp only [hm2]
                      rw [this, he2_gt (j + 1) (by omega) hj1]
                    have hv_mid : U₂[(k.val + 1) % U₂.length]'(Nat.mod_lt _ (by omega)) =
                        U₁[(j + 1) % U₁.length]'(Nat.mod_lt _ (by omega)) := by
                      simp only [hm1, hm2]; exact hV2_ge (j + 1) (by omega) hj1
                    have he1_next_j : e1 (j + 1) hj1 =
                        segment ℝ (U₁[(j + 1) % U₁.length]'(Nat.mod_lt _ (by omega)))
                          (U₁[(j + 2) % U₁.length]'(Nat.mod_lt _ (by omega))) := by
                      dsimp [e1]; simp only [hm1]
                    rw [he_a, he_b, hv_mid, he1_next_j]
                    exact hAdj1 ⟨j, by omega⟩
                  · have hm2 : (k.val + 1) % U₂.length = 0 := by
                      rw [show k.val + 1 = U₂.length by omega, Nat.mod_self]
                    have hm1 : (j + 1) % U₁.length = 0 := by
                      rw [show j + 1 = U₁.length by omega, Nat.mod_self]
                    have hm1_2 : (j + 2) % U₁.length = 1 % U₁.length := by
                      rw [show j + 2 = 1 + U₁.length by omega, Nat.add_mod_right]
                    have he_b : e2 ((k.val + 1) % U₂.length) (by rw [← hU2_len]; exact Nat.mod_lt _ (by omega)) =
                        e1 0 (by omega) := by
                      have : e2 ((k.val + 1) % U₂.length) (by rw [← hU2_len]; exact Nat.mod_lt _ (by omega)) =
                          e2 0 (by omega) := by dsimp [e2]; simp only [hm2]
                      rw [this, he2_lt 0 (by omega)]
                    have hv_mid : U₂[(k.val + 1) % U₂.length]'(Nat.mod_lt _ (by omega)) =
                        U₁[(j + 1) % U₁.length]'(Nat.mod_lt _ (by omega)) := by
                      simp only [hm1, hm2]; exact hV2_le 0 (by omega)
                    have he1_0 : e1 0 (by omega) =
                        segment ℝ (U₁[(j + 1) % U₁.length]'(Nat.mod_lt _ (by omega)))
                          (U₁[(j + 2) % U₁.length]'(Nat.mod_lt _ (by omega))) := by
                      dsimp [e1]; simp only [hm1, hm1_2]
                    rw [he_a, he_b, hv_mid, he1_0]
                    exact hAdj1 ⟨j, by omega⟩
        · intro k1 k2 hk12 hk1_next hk2_next
          have hk1 : k1.val < V_short.length + 1 := by have := k1.isLt; omega
          have hk2 : k2.val < V_short.length + 1 := by have := k2.isLt; omega
          change Disjoint (e2 k1.val hk1) (e2 k2.val hk2)
          have hNewVsOld : ∀ (ka kb : ℕ) (hka : ka < V_short.length + 1) (hkb : kb < V_short.length + 1),
              ka ≠ kb → (ka + 1) % U₂.length ≠ kb → (kb + 1) % U₂.length ≠ ka →
              (ka = ia ∨ ka = ia + 1) →
              Disjoint (e2 ka hka) (e2 kb hkb) := by
            intro ka kb hka hkb hne hn1 hn2 hnew
            rcases hnew with hka0 | hka1
            · rw [hka0] at hne hn1 hn2
              have hm_ia : (ia + 1) % U₂.length = ia + 1 := Nat.mod_eq_of_lt (by omega)
              have hkb_not_ia1 : kb ≠ ia + 1 := by rw [← hm_ia]; exact Ne.symm hn1
              have hkb_not_m1 : kb ≠ ia - 1 := by
                intro h_eq
                apply hn2
                rw [h_eq, show ia - 1 + 1 = ia by omega]
                exact Nat.mod_eq_of_lt (by omega)
              obtain ⟨hj, hj_ne_ia, he_kb⟩ := hBackProps kb hkb (Ne.symm hne) hkb_not_ia1
              have h_ia_eq : e2 ka hka = segment ℝ A B := by
                have : e2 ka hka = e2 ia (by omega) := by dsimp [e2]; simp only [hka0]
                rw [this, he2_ia]
              rw [h_ia_eq, he_kb]
              by_cases hj_p1 : idxBack kb = ia + 1
              · have he_j : e1 (idxBack kb) hj = segment ℝ C P_next := by
                  have : e1 (idxBack kb) hj = e1 (ia + 1) hc_lt := by dsimp [e1]; simp only [hj_p1]
                  rw [this, he1_next]
                rw [he_j, Set.disjoint_left]
                intro x hxAB hxCP
                have hxC : x = C := hNext_Δ ⟨hxCP, hAB_sub_Δ hxAB⟩
                rw [hxC] at hxAB
                exact hC_not_AB hxAB
              · have hj_m1 : idxBack kb ≠ ia - 1 := by
                  dsimp [idxBack]; split_ifs <;> omega
                exact (hNonInc_Δ (idxBack kb) hj hj_m1 hj_ne_ia hj_p1).symm.mono_left hAB_sub_Δ
            · rw [hka1] at hne hn1 hn2
              have hm_ia2 : (ia + 1 + 1) % U₂.length = ia + 2 := Nat.mod_eq_of_lt (by omega)
              have hkb_not_ia2 : kb ≠ ia + 2 := by rw [← hm_ia2]; exact Ne.symm hn1
              have hkb_not_ia : kb ≠ ia := by
                intro h_eq
                apply hn2
                rw [h_eq]; exact Nat.mod_eq_of_lt (by omega)
              obtain ⟨hj, hj_ne_ia, he_kb⟩ := hBackProps kb hkb hkb_not_ia (Ne.symm hne)
              have h_ia1_eq : e2 ka hka = segment ℝ B C := by
                have : e2 ka hka = e2 (ia + 1) (by omega) := by dsimp [e2]; simp only [hka1]
                rw [this, he2_ia1]
              rw [h_ia1_eq, he_kb]
              by_cases hj_m1 : idxBack kb = ia - 1
              · have he_j : e1 (idxBack kb) hj = segment ℝ P_prev A := by
                  have : e1 (idxBack kb) hj = e1 (ia - 1) hp_lt := by dsimp [e1]; simp only [hj_m1]
                  rw [this, he1_prev]
                rw [he_j, Set.disjoint_left]
                intro x hxBC hxPA
                have hxA : x = A := hPrev_Δ ⟨hxPA, hBC_sub_Δ hxBC⟩
                rw [hxA] at hxBC
                exact hA_not_BC hxBC
              · have hj_p1 : idxBack kb ≠ ia + 1 := by
                  dsimp [idxBack]; split_ifs <;> omega
                exact (hNonInc_Δ (idxBack kb) hj hj_m1 hj_ne_ia hj_p1).symm.mono_left hBC_sub_Δ
          by_cases hnew1 : k1.val = ia ∨ k1.val = ia + 1
          · exact hNewVsOld k1.val k2.val hk1 hk2 hk12 hk1_next hk2_next hnew1
          · by_cases hnew2 : k2.val = ia ∨ k2.val = ia + 1
            · exact (hNewVsOld k2.val k1.val hk2 hk1 (Ne.symm hk12) hk2_next hk1_next hnew2).symm
            · have hnew1_a : k1.val ≠ ia := fun h => hnew1 (Or.inl h)
              have hnew1_b : k1.val ≠ ia + 1 := fun h => hnew1 (Or.inr h)
              have hnew2_a : k2.val ≠ ia := fun h => hnew2 (Or.inl h)
              have hnew2_b : k2.val ≠ ia + 1 := fun h => hnew2 (Or.inr h)
              obtain ⟨hj1, hj1_ne, he_1⟩ := hBackProps k1.val hk1 hnew1_a hnew1_b
              obtain ⟨hj2, hj2_ne, he_2⟩ := hBackProps k2.val hk2 hnew2_a hnew2_b
              rw [he_1, he_2]
              have hj12 : idxBack k1.val ≠ idxBack k2.val := by
                dsimp [idxBack]; split_ifs <;> omega
              have hAdjMap : ∀ (ka kb : ℕ), ka < V_short.length + 1 → kb < V_short.length + 1 →
                  ka ≠ ia → ka ≠ ia + 1 → kb ≠ ia → kb ≠ ia + 1 →
                  (ka + 1) % U₂.length ≠ kb →
                  (idxBack ka + 1) % U₁.length ≠ idxBack kb := by
                intro ka kb hka hkb ha0 ha1 hb0 hb1 hna heq_mod
                apply hna
                rw [hU1_len] at heq_mod
                rw [hU2_len]
                dsimp [idxBack] at heq_mod
                split_ifs at heq_mod with h1 h2 h2'
                · rw [Nat.mod_eq_of_lt (by omega)] at heq_mod ⊢; omega
                · rw [Nat.mod_eq_of_lt (by omega)] at heq_mod; omega
                · by_cases hkam : ka = V_short.length
                  · rw [hkam, show V_short.length - 1 + 1 = V_short.length by omega, Nat.mod_self] at heq_mod
                    rw [hkam, Nat.mod_self]; omega
                  · rw [Nat.mod_eq_of_lt (by omega)] at heq_mod; omega
                · by_cases hkam : ka = V_short.length
                  · rw [hkam, show V_short.length - 1 + 1 = V_short.length by omega, Nat.mod_self] at heq_mod
                    omega
                  · rw [Nat.mod_eq_of_lt (by omega)] at heq_mod ⊢; omega
              exact hDisjPair1 ⟨idxBack k1.val, by omega⟩ ⟨idxBack k2.val, by omega⟩
                hj12
                (hAdjMap k1.val k2.val hk1 hk2 hnew1_a hnew1_b hnew2_a hnew2_b hk1_next)
                (hAdjMap k2.val k1.val hk2 hk1 hnew2_a hnew2_b hnew1_a hnew1_b hk2_next)
      refine ⟨hSeg2, hDisj2, hSimpOfSeg U₁ hSeg1, hSimpOfSeg U₂ hSeg2, hDisj1, hDisj2,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hExpand))))⟩
    · 
      rintro ⟨hSeg2, hDisj2⟩
      let idxFwd : ℕ → ℕ := fun j => if j < ia then j else j + 1
      have hFwdProps : ∀ (j : ℕ) (hj : j < V_short.length), j ≠ ia →
          idxFwd j < V_short.length + 1 ∧
          e1 j hj = e2 (idxFwd j) (by dsimp [idxFwd]; split_ifs <;> omega) := by
        intro j hj hj_ne
        by_cases hlt : j < ia
        · have hidx : idxFwd j = j := if_pos hlt
          refine ⟨by rw [hidx]; omega, ?_⟩
          have hrhs : e2 (idxFwd j) (by rw [hidx]; omega) = e2 j (by omega) := by
            dsimp [e2]; simp only [hidx]
          rw [hrhs, he2_lt j hlt]
        · have hidx : idxFwd j = j + 1 := if_neg hlt
          refine ⟨by rw [hidx]; omega, ?_⟩
          have hrhs : e2 (idxFwd j) (by rw [hidx]; omega) = e2 (j + 1) (by omega) := by
            dsimp [e2]; simp only [hidx]
          rw [hrhs, he2_gt j (by omega) hj]
      have hDisj1 : Disjoint (plPolyImage U₁) bsAvoidEnvG6 := by
        rw [hImgEqEdge U₂ (by omega)] at hDisj2
        rw [hImgEqEdge U₁ (by omega)]
        unfold plEdgeUnion at hDisj2 ⊢
        rw [Set.disjoint_iUnion_left] at hDisj2 ⊢
        intro j
        have hj : j.val < V_short.length := by have := j.isLt; omega
        change Disjoint (e1 j.val hj) bsAvoidEnvG6
        by_cases hj_ia : j.val = ia
        · have he_eq : e1 j.val hj = segment ℝ A C := by
            have : e1 j.val hj = e1 ia ha_lt := by dsimp [e1]; simp only [hj_ia]
            rw [this, he1_ia]
          rw [he_eq]
          exact hDisjΔ.mono_left hAC_sub_Δ
        · obtain ⟨hk, he_eq⟩ := hFwdProps j.val hj hj_ia
          rw [he_eq]
          exact hDisj2 ⟨idxFwd j.val, by omega⟩
      have hSeg1 : SegmentSimple U₁ := by
        rcases hSeg2 with ⟨_, hNe2, hAdj2, hDisjPair2⟩
        refine ⟨by omega, ?_, ?_, ?_⟩
        · intro j
          have hj : j.val < V_short.length := by have := j.isLt; omega
          by_cases hjlt : j.val < ia
          · have hm1 : (j.val + 1) % U₁.length = j.val + 1 := Nat.mod_eq_of_lt (by omega)
            have hm2 : (j.val + 1) % U₂.length = j.val + 1 := Nat.mod_eq_of_lt (by omega)
            have hv1 : U₁[j.val]'j.isLt = U₂[j.val]'(by omega) := (hV2_le j.val (by omega)).symm
            have hv2 : U₁[(j.val + 1) % U₁.length]'(Nat.mod_lt _ (by omega)) =
                U₂[(j.val + 1) % U₂.length]'(Nat.mod_lt _ (by omega)) := by
              simp only [hm1, hm2]; exact (hV2_le (j.val + 1) (by omega)).symm
            rw [hv1, hv2]; exact hNe2 ⟨j.val, by omega⟩
          · by_cases hj_ia : j.val = ia
            · have hm1 : (j.val + 1) % U₁.length = ia + 1 := by
                rw [hj_ia]; exact Nat.mod_eq_of_lt (by omega)
              have hv1 : U₁[j.val]'j.isLt = A := by simp only [hj_ia, hU1_ia]
              have hv2 : U₁[(j.val + 1) % U₁.length]'(Nat.mod_lt _ (by omega)) = C := by
                simp only [hm1, hU1_ia1]
              rw [hv1, hv2]; exact hAC_ne
            · have hj_lo : ia + 1 ≤ j.val := by omega
              have hv1 : U₁[j.val]'j.isLt = U₂[j.val + 1]'(by omega) :=
                (hV2_ge j.val hj_lo hj).symm
              have hv2 : U₁[(j.val + 1) % U₁.length]'(Nat.mod_lt _ (by omega)) =
                  U₂[(j.val + 1 + 1) % U₂.length]'(Nat.mod_lt _ (by omega)) := by
                by_cases hj1 : j.val + 1 < V_short.length
                · have hm1 : (j.val + 1) % U₁.length = j.val + 1 := Nat.mod_eq_of_lt (by omega)
                  have hm2 : (j.val + 1 + 1) % U₂.length = (j.val + 1) + 1 :=
                    Nat.mod_eq_of_lt (by omega)
                  simp only [hm1, hm2]; exact (hV2_ge (j.val + 1) (by omega) hj1).symm
                · have hm1 : (j.val + 1) % U₁.length = 0 := by
                    rw [show j.val + 1 = U₁.length by omega, Nat.mod_self]
                  have hm2 : (j.val + 1 + 1) % U₂.length = 0 := by
                    rw [show j.val + 1 + 1 = U₂.length by omega, Nat.mod_self]
                  simp only [hm1, hm2]; exact (hV2_le 0 (by omega)).symm
              rw [hv1, hv2]; exact hNe2 ⟨j.val + 1, by omega⟩
        · intro j
          have hj : j.val < V_short.length := by have := j.isLt; omega
          have hseg_next : segment ℝ (U₁[(j.val + 1) % U₁.length]'(Nat.mod_lt _ (by omega)))
              (U₁[(j.val + 2) % U₁.length]'(Nat.mod_lt _ (by omega))) =
              e1 ((j.val + 1) % U₁.length) (by rw [← hU1_len]; exact Nat.mod_lt _ (by omega)) := by
            dsimp [e1]
            have hmod : ((j.val + 1) % U₁.length + 1) % U₁.length = (j.val + 2) % U₁.length :=
              hModSucc j.val U₁.length j.isLt
            have hv : U₁[((j.val + 1) % U₁.length + 1) % U₁.length]'(Nat.mod_lt _ (by omega)) =
                U₁[(j.val + 2) % U₁.length]'(Nat.mod_lt _ (by omega)) := by
              simp only [hmod]
            rw [hv]
          change e1 j.val hj ∩ _ ⊆ _
          rw [hseg_next]
          by_cases hj_m1 : j.val = ia - 1
          · have hm1 : (j.val + 1) % U₁.length = ia := by
              rw [hj_m1, show ia - 1 + 1 = ia by omega]; exact Nat.mod_eq_of_lt (by omega)
            have he_a : e1 j.val hj = segment ℝ P_prev A := by
              have : e1 j.val hj = e1 (ia - 1) hp_lt := by dsimp [e1]; simp only [hj_m1]
              rw [this, he1_prev]
            have he_b : e1 ((j.val + 1) % U₁.length) (by rw [← hU1_len]; exact Nat.mod_lt _ (by omega)) =
                segment ℝ A C := by
              have : e1 ((j.val + 1) % U₁.length) (by rw [← hU1_len]; exact Nat.mod_lt _ (by omega)) =
                  e1 ia ha_lt := by dsimp [e1]; simp only [hm1]
              rw [this, he1_ia]
            have hv_mid : U₁[(j.val + 1) % U₁.length]'(Nat.mod_lt _ (by omega)) = A := by
              simp only [hm1, hU1_ia]
            rw [he_a, he_b, hv_mid]
            exact fun x hx => hPrev_Δ ⟨hx.1, hAC_sub_Δ hx.2⟩
          · by_cases hj_0 : j.val = ia
            · have hm1 : (j.val + 1) % U₁.length = ia + 1 := by
                rw [hj_0]; exact Nat.mod_eq_of_lt (by omega)
              have he_a : e1 j.val hj = segment ℝ A C := by
                have : e1 j.val hj = e1 ia ha_lt := by dsimp [e1]; simp only [hj_0]
                rw [this, he1_ia]
              have he_b : e1 ((j.val + 1) % U₁.length) (by rw [← hU1_len]; exact Nat.mod_lt _ (by omega)) =
                  segment ℝ C P_next := by
                have : e1 ((j.val + 1) % U₁.length) (by rw [← hU1_len]; exact Nat.mod_lt _ (by omega)) =
                    e1 (ia + 1) hc_lt := by dsimp [e1]; simp only [hm1]
                rw [this, he1_next]
              have hv_mid : U₁[(j.val + 1) % U₁.length]'(Nat.mod_lt _ (by omega)) = C := by
                simp only [hm1, hU1_ia1]
              rw [he_a, he_b, hv_mid]
              exact fun x hx => hNext_Δ ⟨hx.2, hAC_sub_Δ hx.1⟩
            · by_cases hj_lt : j.val < ia - 1
              · have hm1 : (j.val + 1) % U₁.length = j.val + 1 := Nat.mod_eq_of_lt (by omega)
                have hm2 : (j.val + 1) % U₂.length = j.val + 1 := Nat.mod_eq_of_lt (by omega)
                have he_a : e1 j.val hj = e2 j.val (by omega) := (he2_lt j.val (by omega)).symm
                have he_b : e1 ((j.val + 1) % U₁.length) (by rw [← hU1_len]; exact Nat.mod_lt _ (by omega)) =
                    e2 (j.val + 1) (by omega) := by
                  have : e1 ((j.val + 1) % U₁.length) (by rw [← hU1_len]; exact Nat.mod_lt _ (by omega)) =
                      e1 (j.val + 1) (by omega) := by dsimp [e1]; simp only [hm1]
                  rw [this, ← he2_lt (j.val + 1) (by omega)]
                have hv_mid : U₁[(j.val + 1) % U₁.length]'(Nat.mod_lt _ (by omega)) =
                    U₂[(j.val + 1) % U₂.length]'(Nat.mod_lt _ (by omega)) := by
                  simp only [hm1, hm2]; exact (hV2_le (j.val + 1) (by omega)).symm
                have he2_next_j : e2 (j.val + 1) (by omega) =
                    segment ℝ (U₂[(j.val + 1) % U₂.length]'(Nat.mod_lt _ (by omega)))
                      (U₂[(j.val + 2) % U₂.length]'(Nat.mod_lt _ (by omega))) := by
                  dsimp [e2]; simp only [hm2]
                rw [he_a, he_b, hv_mid, he2_next_j]
                exact hAdj2 ⟨j.val, by omega⟩
              · have hj_lo : ia + 1 ≤ j.val := by omega
                have he_a : e1 j.val hj = e2 (j.val + 1) (by omega) := (he2_gt j.val hj_lo hj).symm
                by_cases hj1 : j.val + 1 < V_short.length
                · have hm1 : (j.val + 1) % U₁.length = j.val + 1 := Nat.mod_eq_of_lt (by omega)
                  have hm2 : (j.val + 1 + 1) % U₂.length = (j.val + 1) + 1 :=
                    Nat.mod_eq_of_lt (by omega)
                  have he_b : e1 ((j.val + 1) % U₁.length) (by rw [← hU1_len]; exact Nat.mod_lt _ (by omega)) =
                      e2 ((j.val + 1) + 1) (by omega) := by
                    have : e1 ((j.val + 1) % U₁.length) (by rw [← hU1_len]; exact Nat.mod_lt _ (by omega)) =
                        e1 (j.val + 1) hj1 := by dsimp [e1]; simp only [hm1]
                    rw [this, ← he2_gt (j.val + 1) (by omega) hj1]
                  have hv_mid : U₁[(j.val + 1) % U₁.length]'(Nat.mod_lt _ (by omega)) =
                      U₂[(j.val + 1 + 1) % U₂.length]'(Nat.mod_lt _ (by omega)) := by
                    simp only [hm1, hm2]; exact (hV2_ge (j.val + 1) (by omega) hj1).symm
                  have he2_next_j : e2 ((j.val + 1) + 1) (by omega) =
                      segment ℝ (U₂[(j.val + 1 + 1) % U₂.length]'(Nat.mod_lt _ (by omega)))
                        (U₂[(j.val + 1 + 2) % U₂.length]'(Nat.mod_lt _ (by omega))) := by
                    dsimp [e2]; simp only [hm2]
                  rw [he_a, he_b, hv_mid, he2_next_j]
                  exact hAdj2 ⟨j.val + 1, by omega⟩
                · have hm1 : (j.val + 1) % U₁.length = 0 := by
                    rw [show j.val + 1 = U₁.length by omega, Nat.mod_self]
                  have hm2 : (j.val + 1 + 1) % U₂.length = 0 := by
                    rw [show j.val + 1 + 1 = U₂.length by omega, Nat.mod_self]
                  have hm2_2 : (j.val + 1 + 2) % U₂.length = 1 % U₂.length := by
                    rw [show j.val + 1 + 2 = 1 + U₂.length by omega, Nat.add_mod_right]
                  have he_b : e1 ((j.val + 1) % U₁.length) (by rw [← hU1_len]; exact Nat.mod_lt _ (by omega)) =
                      e2 0 (by omega) := by
                    have : e1 ((j.val + 1) % U₁.length) (by rw [← hU1_len]; exact Nat.mod_lt _ (by omega)) =
                        e1 0 (by omega) := by dsimp [e1]; simp only [hm1]
                    rw [this, ← he2_lt 0 (by omega)]
                  have hv_mid : U₁[(j.val + 1) % U₁.length]'(Nat.mod_lt _ (by omega)) =
                      U₂[(j.val + 1 + 1) % U₂.length]'(Nat.mod_lt _ (by omega)) := by
                    simp only [hm1, hm2]; exact (hV2_le 0 (by omega)).symm
                  have he2_0 : e2 0 (by omega) =
                      segment ℝ (U₂[(j.val + 1 + 1) % U₂.length]'(Nat.mod_lt _ (by omega)))
                        (U₂[(j.val + 1 + 2) % U₂.length]'(Nat.mod_lt _ (by omega))) := by
                    dsimp [e2]; simp only [hm2, hm2_2]
                  rw [he_a, he_b, hv_mid, he2_0]
                  exact hAdj2 ⟨j.val + 1, by omega⟩
        · intro j1 j2 hj12 hj1_next hj2_next
          have hj1 : j1.val < V_short.length := by have := j1.isLt; omega
          have hj2 : j2.val < V_short.length := by have := j1.isLt; have := j2.isLt; omega
          change Disjoint (e1 j1.val hj1) (e1 j2.val hj2)
          by_cases hj1_ia : j1.val = ia
          · have hm_ia : (ia + 1) % U₁.length = ia + 1 := Nat.mod_eq_of_lt (by omega)
            have hj2_not_ia : j2.val ≠ ia := by rw [← hj1_ia]; exact Ne.symm hj12
            have hj2_not_ia1 : j2.val ≠ ia + 1 := by
              rw [← hm_ia, ← hj1_ia]; exact Ne.symm hj1_next
            have hj2_not_m1 : j2.val ≠ ia - 1 := by
              intro h_eq; apply hj2_next
              rw [h_eq, hj1_ia, show ia - 1 + 1 = ia by omega]
              exact Nat.mod_eq_of_lt (by omega)
            have he_1 : e1 j1.val hj1 = segment ℝ A C := by
              have : e1 j1.val hj1 = e1 ia ha_lt := by dsimp [e1]; simp only [hj1_ia]
              rw [this, he1_ia]
            rw [he_1]
            exact (hNonInc_Δ j2.val hj2 hj2_not_m1 hj2_not_ia hj2_not_ia1).symm.mono_left hAC_sub_Δ
          · by_cases hj2_ia : j2.val = ia
            · have hm_ia : (ia + 1) % U₁.length = ia + 1 := Nat.mod_eq_of_lt (by omega)
              have hj1_not_ia : j1.val ≠ ia := hj1_ia
              have hj1_not_ia1 : j1.val ≠ ia + 1 := by
                rw [← hm_ia, ← hj2_ia]; exact Ne.symm hj2_next
              have hj1_not_m1 : j1.val ≠ ia - 1 := by
                intro h_eq; apply hj1_next
                rw [h_eq, hj2_ia, show ia - 1 + 1 = ia by omega]
                exact Nat.mod_eq_of_lt (by omega)
              have he_2 : e1 j2.val hj2 = segment ℝ A C := by
                have : e1 j2.val hj2 = e1 ia ha_lt := by dsimp [e1]; simp only [hj2_ia]
                rw [this, he1_ia]
              rw [he_2]
              exact (hNonInc_Δ j1.val hj1 hj1_not_m1 hj1_not_ia hj1_not_ia1).mono_right hAC_sub_Δ
            · obtain ⟨hk1, he_1⟩ := hFwdProps j1.val hj1 hj1_ia
              obtain ⟨hk2, he_2⟩ := hFwdProps j2.val hj2 hj2_ia
              rw [he_1, he_2]
              have hk12 : idxFwd j1.val ≠ idxFwd j2.val := by
                dsimp [idxFwd]; split_ifs <;> omega
              have hAdjFwd : ∀ (ja jb : ℕ), ja < V_short.length → jb < V_short.length →
                  ja ≠ ia → jb ≠ ia → (ja + 1) % U₁.length ≠ jb →
                  (idxFwd ja + 1) % U₂.length ≠ idxFwd jb := by
                intro ja jb hja hjb ha0 hb0 hna heq_mod
                apply hna
                rw [hU2_len] at heq_mod
                rw [hU1_len]
                dsimp [idxFwd] at heq_mod
                split_ifs at heq_mod with h1 h2 h2'
                · rw [Nat.mod_eq_of_lt (by omega)] at heq_mod ⊢; omega
                · rw [Nat.mod_eq_of_lt (by omega)] at heq_mod; omega
                · by_cases hjam : ja + 1 = V_short.length
                  · rw [show ja + 1 + 1 = V_short.length + 1 by omega, Nat.mod_self] at heq_mod
                    rw [hjam, Nat.mod_self]; omega
                  · rw [Nat.mod_eq_of_lt (by omega)] at heq_mod; omega
                · by_cases hjam : ja + 1 = V_short.length
                  · rw [show ja + 1 + 1 = V_short.length + 1 by omega, Nat.mod_self] at heq_mod
                    omega
                  · rw [Nat.mod_eq_of_lt (by omega)] at heq_mod ⊢; omega
              exact hDisjPair2 ⟨idxFwd j1.val, by omega⟩ ⟨idxFwd j2.val, by omega⟩
                hk12
                (hAdjFwd j1.val j2.val hj1 hj2 hj1_ia hj2_ia hj1_next)
                (hAdjFwd j2.val j1.val hj2 hj1 hj2_ia hj1_ia hj2_next)
      refine ⟨hSeg1, hDisj1, hSimpOfSeg U₂ hSeg2, hSimpOfSeg U₁ hSeg1, hDisj2, hDisj1,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hExpand))))⟩
  
  have hTakeAppendExact : ∀ {α : Type} (L₁ L₂ : List α) (k : ℕ),
      L₁.length = k → (L₁ ++ L₂).take k = L₁ := by
    intro α L₁ L₂
    induction L₁ with
    | nil => intro k hk; subst hk; simp
    | cons x xs ih =>
        intro k hk
        cases k with
        | zero => simp at hk
        | succ k' =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hk
            simp [ih k' hk]
  have hDropAppendExact : ∀ {α : Type} (L₁ L₂ : List α) (k : ℕ),
      L₁.length = k → (L₁ ++ L₂).drop k = L₂ := by
    intro α L₁ L₂
    induction L₁ with
    | nil => intro k hk; subst hk; simp
    | cons x xs ih =>
        intro k hk
        cases k with
        | zero => simp at hk
        | succ k' =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hk
            simp [ih k' hk]
  have hOneMoveSound : ∀ (V V' : List BsPt3) (isExp : Bool) (ia : ℕ) (b_pt : BsPt3),
      bsApplyOneMoveQ256 V isExp ia b_pt = some V' →
      SegmentSimple (V.map q256ToR3) →
      Disjoint (plPolyImage (V.map q256ToR3)) bsAvoidEnvG6 →
      SegmentSimple (V'.map q256ToR3) ∧
      Disjoint (plPolyImage (V'.map q256ToR3)) bsAvoidEnvG6 ∧
      AvoidPLStep bsAvoidEnvG6 (V.map q256ToR3) (V'.map q256ToR3) := by
    intro V V' isExp ia b_pt hmove hSeg hDisj
    unfold bsApplyOneMoveQ256 at hmove
    cases isExp with
    | true =>
        simp only [ite_true] at hmove
        by_cases hchk : bsCheckInteriorTriStepQ256 V ia b_pt = true
        · rw [if_pos hchk, Option.some.injEq] at hmove
          subst hmove
          exact (hInteriorStep V ia b_pt hchk).2.1 ⟨hSeg, hDisj⟩
        · rw [if_neg hchk] at hmove; simp at hmove
    | false =>
        simp only [Bool.false_eq_true, ite_false] at hmove
        by_cases hguard : (decide (1 ≤ ia) && decide (ia + 4 ≤ V.length) &&
            (V.getD (ia + 1) (0, 0, 0) == b_pt)) = true
        · rw [if_pos hguard] at hmove
          let V_short := V.take (ia + 1) ++ V.drop (ia + 2)
          by_cases hchk : bsCheckInteriorTriStepQ256 V_short ia b_pt = true
          · rw [if_pos hchk, Option.some.injEq] at hmove
            subst hmove
            rcases Bool.and_eq_true_iff.mp hguard with ⟨hg12, hbeq⟩
            rcases Bool.and_eq_true_iff.mp hg12 with ⟨hia1_b, hia4_b⟩
            have hia4 : ia + 4 ≤ V.length := of_decide_eq_true hia4_b
            have hia1_lt : ia + 1 < V.length := by omega
            have hb_eq : V[ia + 1]'hia1_lt = b_pt := by
              rw [← List.getD_eq_getElem V (0, 0, 0) hia1_lt]
              exact beq_iff_eq.mp hbeq
            have hTakeLen : (V.take (ia + 1)).length = ia + 1 :=
              List.length_take_of_le (by omega)
            have hVlong_eq : V_short.take (ia + 1) ++ [b_pt] ++ V_short.drop (ia + 1) = V := by
              dsimp [V_short]
              rw [hTakeAppendExact _ _ _ hTakeLen, hDropAppendExact _ _ _ hTakeLen,
                  List.append_assoc, List.singleton_append, ← hb_eq,
                  ← List.drop_eq_getElem_cons hia1_lt, List.take_append_drop]
            have hback := (hInteriorStep V_short ia b_pt hchk).2.2
            rw [hVlong_eq] at hback
            exact hback ⟨hSeg, hDisj⟩
          · rw [if_neg hchk] at hmove; simp at hmove
        · rw [if_neg hguard] at hmove; simp at hmove
  have hReplayStepsSound : ∀ (moves : List (Bool × ℕ × BsPt3)) (V V_end : List BsPt3),
      bsReplayStepsQ256 V moves = some V_end →
      SegmentSimple (V.map q256ToR3) →
      Disjoint (plPolyImage (V.map q256ToR3)) bsAvoidEnvG6 →
      Relation.ReflTransGen (AvoidPLStep bsAvoidEnvG6) (V.map q256ToR3) (V_end.map q256ToR3) := by
    intro moves
    induction moves with
    | nil =>
        intro V V_end hrep _ _
        simp only [bsReplayStepsQ256, Option.some.injEq] at hrep
        subst hrep
        exact Relation.ReflTransGen.refl
    | cons mv rest ih =>
        rcases mv with ⟨isExp, ia, b_pt⟩
        intro V V_end hrep hSeg hDisj
        simp only [bsReplayStepsQ256] at hrep
        cases hm : bsApplyOneMoveQ256 V isExp ia b_pt with
        | none => rw [hm] at hrep; simp at hrep
        | some V' =>
            rw [hm] at hrep
            obtain ⟨hSeg', hDisj', hStep⟩ := hOneMoveSound V V' isExp ia b_pt hm hSeg hDisj
            exact Relation.ReflTransGen.head hStep (ih V' V_end hrep hSeg' hDisj')
  have hReplayFullSound : ∀ (V_start V_end : List BsPt3) (moves : List (Bool × ℕ × BsPt3)),
      bsReplayPeelFullQ256 V_start V_end moves = true →
      Relation.ReflTransGen (AvoidPLStep bsAvoidEnvG6)
        (V_start.map q256ToR3) (V_end.map q256ToR3) := by
    intro V_start V_end moves hfull
    unfold bsReplayPeelFullQ256 at hfull
    dsimp only [] at hfull
    rcases Bool.and_eq_true_iff.mp hfull with ⟨h12, hrep_b⟩
    rcases Bool.and_eq_true_iff.mp h12 with ⟨hsimp_b, hedges_b⟩
    have hSeg0 : SegmentSimple (V_start.map q256ToR3) := hCheckSimpleSound V_start hsimp_b
    have hDisj0 : Disjoint (plPolyImage (V_start.map q256ToR3)) bsAvoidEnvG6 := by
      rw [hImgEqEdge (V_start.map q256ToR3) hSeg0.1]
      unfold plEdgeUnion
      rw [Set.disjoint_iUnion_left]
      intro i
      obtain ⟨e, he_mem, he_eq⟩ := hEdge20 V_start i
      rw [← he_eq]
      have hb := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hedges_b e he_mem)
      exact hDisjG6EnvOf20 e hb.1 hb.2
    have hrep : bsReplayStepsQ256 V_start moves = some V_end := beq_iff_eq.mp hrep_b
    exact hReplayStepsSound moves V_start V_end hrep hSeg0 hDisj0
  set_option maxRecDepth 100000 in
  have hCerts :
      bsCheckSimpleZ frame6BandSumQ256 = true ∧
      bsCheckValidRoundingQ256 frame6BandSumQ256 1 = true ∧
      bsCheckSimpleZ frame7BlueQ256 = true ∧
      bsCheckValidRoundingQ256 frame7BlueQ256 1 = true ∧
      bsCheckAvoidEnvQ256 frame6BandSumQ256 1 = true ∧
      bsCheckAvoidEnvQ256 frame7BlueQ256 1 = true ∧
      bsReplayPeelFullQ256 (frame6BandSumQ256.drop 43 ++ frame6BandSumQ256.take 43)
        frame7BlueQ256 bsMoves42 = true := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  rcases hCerts with ⟨hCSum, hVSum, hC7, hV7, hASum, hA7, hPeel⟩
  have hSimpSum : IsSimplePoly frame6BandSumVerts :=
    hSimpOfSeg frame6BandSumVerts (hCheckSimpleSound frame6BandSumQ256 hCSum)
  have hValSum : ValidRoundingRadius frame6BandSumVerts (1 / 4096 : ℝ) :=
    hCheckValidSound frame6BandSumQ256 hVSum
  have hSimp7 : IsSimplePoly frame7BlueVerts :=
    hSimpOfSeg frame7BlueVerts (hCheckSimpleSound frame7BlueQ256 hC7)
  have hVal7 : ValidRoundingRadius frame7BlueVerts (1 / 4096 : ℝ) :=
    hCheckValidSound frame7BlueQ256 hV7
  obtain ⟨hDisjPolySumEnv, hDisjTriSumEnv⟩ := hCheckAvoidSound frame6BandSumQ256 hASum
  obtain ⟨_, hDisjTri7Env⟩ := hCheckAvoidSound frame7BlueQ256 hA7
  have hLen43 : 43 ≤ frame6BandSumVerts.length := by
    unfold frame6BandSumVerts
    rw [List.length_map]
    decide
  have hShift43 : Relation.ReflTransGen (AvoidPLStep bsAvoidEnvG6)
      frame6BandSumVerts (frame6BandSumVerts.drop 43 ++ frame6BandSumVerts.take 43) :=
    hCyclicChain bsAvoidEnvG6 frame6BandSumVerts 43 hLen43 hSimpSum hDisjPolySumEnv
  have hRotMapEq : (frame6BandSumQ256.drop 43 ++ frame6BandSumQ256.take 43).map q256ToR3 =
      frame6BandSumVerts.drop 43 ++ frame6BandSumVerts.take 43 := by
    unfold frame6BandSumVerts
    rw [List.map_append, List.map_drop, List.map_take]
  have hPeelChain : Relation.ReflTransGen (AvoidPLStep bsAvoidEnvG6)
      (frame6BandSumVerts.drop 43 ++ frame6BandSumVerts.take 43) frame7BlueVerts := by
    have hp := hReplayFullSound
      (frame6BandSumQ256.drop 43 ++ frame6BandSumQ256.take 43) frame7BlueQ256 bsMoves42 hPeel
    rwa [hRotMapEq] at hp
  have hChainEnv : Relation.ReflTransGen (AvoidPLStep bsAvoidEnvG6)
      frame6BandSumVerts frame7BlueVerts :=
    Relation.ReflTransGen.trans hShift43 hPeelChain
  have hStepMono : ∀ V₁ V₂ : List R3,
      AvoidPLStep bsAvoidEnvG6 V₁ V₂ →
      AvoidPLStep (rbgTorus3 ∪ Set.range G₆.curve) V₁ V₂ := by
    rintro V₁ V₂ ⟨hS1, hS2, hD1, hD2, hMove⟩
    refine ⟨hS1, hS2, hD1.mono_right hSubAvoid, hD2.mono_right hSubAvoid, ?_⟩
    rcases hMove with h1 | h2 | h3 | h4 | h5 | h6
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · rcases h5 with ⟨L₁, A, B, C, L₂, hE1, hE2, hNC, hInt, hDisjT⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨L₁, A, B, C, L₂, hE1, hE2, hNC, hInt, hDisjT.mono_right hSubAvoid⟩))))
    · rcases h6 with ⟨L₁, A, B, C, L₂, hE1, hE2, hNC, hInt, hDisjT⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨L₁, A, B, C, L₂, hE1, hE2, hNC, hInt, hDisjT.mono_right hSubAvoid⟩))))
  have hRTGMono : ∀ (W₁ W₂ : List R3),
      Relation.ReflTransGen (AvoidPLStep bsAvoidEnvG6) W₁ W₂ →
      Relation.ReflTransGen (AvoidPLStep (rbgTorus3 ∪ Set.range G₆.curve)) W₁ W₂ := by
    intro W₁ W₂ h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (hStepMono _ _ hstep)
  have hChainFinal : Relation.ReflTransGen (AvoidPLStep (rbgTorus3 ∪ Set.range G₆.curve))
      frame6BandSumVerts frame7BlueVerts :=
    hRTGMono frame6BandSumVerts frame7BlueVerts hChainEnv
  exact ⟨hSimpSum, hValSum, hSimp7, hVal7,
    hDisjPolySumEnv.mono_right hSubAvoid,
    fun k => (hDisjTriSumEnv k).mono_right hSubAvoid,
    fun k => (hDisjTri7Env k).mono_right hSubAvoid,
    hChainFinal⟩


theorem frame6_slide_over_inner_longitude (hAvoidIso : AvoidPLChainIsoProp)
    (B_init G₆ B₇ : Knot)
    (hB6 : B_init.curve = smoothCornerRound frame6BlueVerts (1 / 4096 : ℝ))
    (hG6 : G₆.curve = smoothCornerRound frame6GreenVerts (1 / 1024 : ℝ))
    (hB7 : B₇.curve = smoothCornerRound frame7BlueVerts (1 / 4096 : ℝ))
    (hB_rin : Disjoint (Set.range B_init.curve) rInTorus3)
    (hG_rin : Disjoint (Set.range G₆.curve) rInTorus3) :
    RBGAnnulusChain B_init 0 G₆ 0 B₇ (-2) G₆ 0 :=
by
  let avoid : Set R3 := rbgTorus3 ∪ Set.range G₆.curve
  have hClosed_avoid : IsClosed avoid := by
    have hc0 : Continuous (fun x : R3 => x 0) := (inscribedProjR3 0).continuous
    have hc1 : Continuous (fun x : R3 => x 1) := (inscribedProjR3 1).continuous
    have hc2 : Continuous (fun x : R3 => x 2) := (inscribedProjR3 2).continuous
    have hxy : Continuous (fun x : R3 => (x 0) ^ 2 + (x 1) ^ 2) :=
      (hc0.pow 2).add (hc1.pow 2)
    have hz : Continuous (fun x : R3 => |x 2|) := hc2.abs
    have hT_eq : rbgTorus3 =
        {x : R3 | (7 / 8 : ℝ) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2} ∩
        ({x : R3 | (x 0) ^ 2 + (x 1) ^ 2 ≤ (9 / 8 : ℝ) ^ 2} ∩
         {x : R3 | |x 2| ≤ 1 / 16}) := by
      ext x; rfl
    have hClosedT : IsClosed rbgTorus3 := by
      rw [hT_eq]
      exact (isClosed_le continuous_const hxy).inter
        ((isClosed_le hxy continuous_const).inter (isClosed_le hz continuous_const))
    have hperG : Function.Periodic G₆.curve (2 * Real.pi) := G₆.periodic
    have hRange_eq : Set.range G₆.curve = G₆.curve '' Set.Icc (0 : ℝ) (2 * Real.pi) := by
      apply Set.Subset.antisymm
      · rintro y ⟨θ, rfl⟩
        have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
        let m : ℤ := Int.floor (θ / (2 * Real.pi))
        let u : ℝ := θ - (m : ℝ) * (2 * Real.pi)
        have hm_le : (m : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le (θ / (2 * Real.pi))
        have hm_lt : θ / (2 * Real.pi) < (m : ℝ) + 1 := Int.lt_floor_add_one (θ / (2 * Real.pi))
        have hu0 : 0 ≤ u := by
          have := (le_div_iff₀ h2pi).mp hm_le
          dsimp [u]; linarith
        have hu1 : u ≤ 2 * Real.pi := by
          have := (div_lt_iff₀ h2pi).mp hm_lt
          dsimp [u]; linarith
        refine ⟨u, ⟨hu0, hu1⟩, ?_⟩
        have hθ : θ = u + (m : ℝ) * (2 * Real.pi) := by dsimp [u]; ring
        conv_rhs => rw [hθ]
        exact (hperG.int_mul m u).symm
      · exact Set.image_subset_range G₆.curve _
    have hClosedG : IsClosed (Set.range G₆.curve) := by
      rw [hRange_eq]
      exact (isCompact_Icc.image G₆.smooth.continuous).isClosed
    exact hClosedT.union hClosedG
  have hRin_smooth : ContDiff ℝ (⊤ : ℕ∞) innerRLongitudeCurve := by
    let g : ℝ → (Fin 3 → ℝ) := fun θ i =>
      if i.val = 0 then (3 / 4) * Real.cos θ
      else if i.val = 1 then (3 / 4) * Real.sin θ
      else 0
    have hg : ContDiff ℝ (⊤ : ℕ∞) g := by
      rw [contDiff_pi]
      intro i
      fin_cases i
      · change ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => (3 / 4 : ℝ) * Real.cos θ)
        exact contDiff_const.mul Real.contDiff_cos
      · change ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => (3 / 4 : ℝ) * Real.sin θ)
        exact contDiff_const.mul Real.contDiff_sin
      · change ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ => (0 : ℝ))
        exact contDiff_const
    have heq : innerRLongitudeCurve =
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm ∘ g := by
      funext θ; rfl
    rw [heq]
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp hg
  have hRin_per : ∀ t : ℝ, innerRLongitudeCurve (t + 2 * Real.pi) = innerRLongitudeCurve t := by
    intro t
    simp [innerRLongitudeCurve, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hRin_inj : Set.InjOn innerRLongitudeCurve (Set.Ico 0 (2 * Real.pi)) := by
    intro s hs t ht hst
    have h0 : (innerRLongitudeCurve s) 0 = (innerRLongitudeCurve t) 0 :=
      congr_arg (fun v : R3 => v 0) hst
    have h1 : (innerRLongitudeCurve s) 1 = (innerRLongitudeCurve t) 1 :=
      congr_arg (fun v : R3 => v 1) hst
    change (3 / 4 : ℝ) * Real.cos s = (3 / 4 : ℝ) * Real.cos t at h0
    change (3 / 4 : ℝ) * Real.sin s = (3 / 4 : ℝ) * Real.sin t at h1
    have hcos : Real.cos s = Real.cos t := by linarith
    have hsin : Real.sin s = Real.sin t := by linarith
    have hexp : Complex.exp ((s : ℂ) * Complex.I) = Complex.exp ((t : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I]
      simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    rcases hexp with ⟨k, hk⟩
    have him : s = t + (k : ℝ) * (2 * Real.pi) := by
      have h_im := congr_arg Complex.im hk
      simp [Complex.mul_im, Complex.add_im] at h_im
      linarith
    have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith [hs.1, ht.2, Real.pi_pos]
    have hk_lt : (k : ℝ) < (1 : ℝ) := by nlinarith [hs.2, ht.1, Real.pi_pos]
    have hk_gt_z : (-1 : ℤ) < k := by exact_mod_cast hk_gt
    have hk_lt_z : k < (1 : ℤ) := by exact_mod_cast hk_lt
    have hk0 : k = 0 := by omega
    subst hk0
    simp at him
    exact him
  have hRin_imm : ∀ t : ℝ, deriv innerRLongitudeCurve t ≠ 0 := by
    intro t h0
    have hd : DifferentiableAt ℝ innerRLongitudeCurve t :=
      hRin_smooth.differentiable (by simp) t
    have hc0 : HasDerivAt (fun θ => inscribedProjR3 0 (innerRLongitudeCurve θ))
        (inscribedProjR3 0 (deriv innerRLongitudeCurve t)) t :=
      (inscribedProjR3 0).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
    have hc1 : HasDerivAt (fun θ => inscribedProjR3 1 (innerRLongitudeCurve θ))
        (inscribedProjR3 1 (deriv innerRLongitudeCurve t)) t :=
      (inscribedProjR3 1).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
    have heq0 : (fun θ => inscribedProjR3 0 (innerRLongitudeCurve θ)) =
        fun θ => (3 / 4 : ℝ) * Real.cos θ := by
      funext θ; rfl
    have heq1 : (fun θ => inscribedProjR3 1 (innerRLongitudeCurve θ)) =
        fun θ => (3 / 4 : ℝ) * Real.sin θ := by
      funext θ; rfl
    rw [heq0, h0, map_zero] at hc0
    rw [heq1, h0, map_zero] at hc1
    have hd0 : HasDerivAt (fun θ => (3 / 4 : ℝ) * Real.cos θ)
        ((3 / 4 : ℝ) * (-Real.sin t)) t :=
      (Real.hasDerivAt_cos t).const_mul (3 / 4 : ℝ)
    have hd1 : HasDerivAt (fun θ => (3 / 4 : ℝ) * Real.sin θ)
        ((3 / 4 : ℝ) * Real.cos t) t :=
      (Real.hasDerivAt_sin t).const_mul (3 / 4 : ℝ)
    have hs0 : (3 / 4 : ℝ) * (-Real.sin t) = 0 := hd0.unique hc0
    have hs1 : (3 / 4 : ℝ) * Real.cos t = 0 := hd1.unique hc1
    have hsc := Real.sin_sq_add_cos_sq t
    nlinarith
  let R_in : Knot := {
    curve := innerRLongitudeCurve
    smooth := hRin_smooth
    periodic := hRin_per
    injOn := hRin_inj
    immersion := hRin_imm
  }
  have hRin : IsInnerRLongitude R_in := fun _ => rfl
  have hGauss : RBGGaussHomotopyInv := rbg_annulus_gauss_shrink_birth_extract.1
  obtain ⟨hLk, τ₁, hTau1, hDisj12, hDisj1Av, hCol1, hNonRe1⟩ :=
    frame6_blue_zero_framed_tube_and_rin_linking hGauss B_init G₆ R_in hB6 hG6 hRin hB_rin
  obtain ⟨B_sum, hBSum, hBand⟩ :=
    frame6_band_sum_witness_and_framing hGauss gauss_linking_zero_of_disjoint_upper_disks
      B_init G₆ R_in τ₁ hB6 hG6 hRin hB_rin hLk hTau1 hDisj12 hDisj1Av hCol1 hNonRe1
  have hStep1 : RBGAnnulusStep B_init 0 G₆ 0 B_sum (-2) G₆ 0 :=
    RBGAnnulusStep.slide_B_over_R B_init 0 G₆ 0 B_sum (-2) R_in hB_rin hG_rin hRin hBand
  obtain ⟨hSimpSum, hValSum, hSimp7, hVal7, hDisjPolySum, hDisjTriSum, hDisjTri7, hPLChain⟩ :=
    frame6_bandsum_poly_to_frame7_avoid_chain G₆ hG6
  have hFamilyToKnot : ∀ (f : ℝ → R3),
      IsSmoothKnotFamily (fun _ θ => f θ) →
      ∃ K : Knot, K.curve = f := by
    intro f hf
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => ((0 : ℝ), θ)) :=
      contDiff_const.prodMk contDiff_id
    exact ⟨{
      curve := f
      smooth := hf.1.comp h1
      periodic := hf.2.1 0 h0_mem
      injOn := hf.2.2.1 0 h0_mem
      immersion := hf.2.2.2 0 h0_mem
    }, rfl⟩
  have hMkConstKnot : ∀ (L : List R3) (n : ℕ) (ε₀ : ℝ),
      L.length = n →
      0 < ε₀ → ε₀ ≤ 1 / 4 →
      IsSimplePoly L →
      ValidRoundingRadius L ε₀ →
      ∃ K : Knot, K.curve = smoothCornerRound L ε₀ := by
    intro L n ε₀ hL hPos hLe hSimp hVal
    have hLen : ∀ _ : ℝ, L.length = n := fun _ => hL
    have hFam : IsSmoothKnotFamily (fun _ θ => smoothCornerRound L ε₀ θ) :=
      parametric_corner_round_knot_family n
        (fun _ => L)
        (fun _ => ε₀)
        hLen
        (fun i => by
          have heq :
              (fun t : ℝ => ((fun _ : ℝ => L) t)[i.val]'(by rw [hLen t]; exact i.isLt)) =
              (fun _ : ℝ => L[i.val]'(by rw [hL]; exact i.isLt)) := by
            funext _; rfl
          rw [heq]
          exact contDiff_const)
        contDiff_const
        (fun _ => ⟨hPos, hLe⟩)
        (fun _ _ => hSimp)
        (fun _ _ => hVal)
    exact hFamilyToKnot (smoothCornerRound L ε₀) hFam
  have hLenSum : frame6BandSumVerts.length = 131 := by
    unfold frame6BandSumVerts
    rw [List.length_map]
    rfl
  obtain ⟨K_poly, hKPoly⟩ :=
    hMkConstKnot frame6BandSumVerts 131 (1 / 4096 : ℝ) hLenSum
      (by norm_num) (by norm_num) hSimpSum hValSum
  let P_sum : PLKnot := { vertices := frame6BandSumVerts, three_le := hSimpSum.1 }
  let P_7 : PLKnot := { vertices := frame7BlueVerts, three_le := hSimp7.1 }
  have hP_sum_simp : P_sum.IsSimple := fun s t hs ht heq => hSimpSum.2 s hs t ht heq
  have hP_7_simp : P_7.IsSimple := fun s t hs ht heq => hSimp7.2 s hs t ht heq
  obtain ⟨Ψ_pl, hFix_pl, hB_pl⟩ :=
    hAvoidIso avoid hClosed_avoid P_sum P_7 hP_sum_simp hP_7_simp hDisjPolySum hPLChain
      (1 / 4096 : ℝ) (1 / 4096 : ℝ) hValSum hVal7 hDisjTriSum hDisjTri7
      K_poly B₇ hKPoly hB7
  have hG_pl : Ψ_pl.H 1 '' Set.range G₆.curve = Set.range G₆.curve := by
    have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hFix_pl 1 h1_mem x (Or.inr hx)]
      exact hx
    · intro hy
      exact ⟨y, hy, hFix_pl 1 h1_mem y (Or.inr hy)⟩
  have hStep3 : RBGAnnulusStep K_poly (-2) G₆ 0 B₇ (-2) G₆ 0 :=
    RBGAnnulusStep.isotopy K_poly (-2) G₆ 0 B₇ G₆ Ψ_pl
      (fun t ht x hx => hFix_pl t ht x (Or.inl hx)) hB_pl hG_pl
  obtain ⟨Γ, hFam, hΓ0, hΓ1, hΓ_disj⟩ :=
    frame6_bsum_to_poly_smooth_isotopy B_init G₆ B_sum K_poly hB6 hG6 hBSum hKPoly
  let RelIso : Set R3 → Set R3 → Prop := fun A B =>
    ∃ Ψ : AmbientIsotopy,
      (∀ t : ℝ, ∀ x ∈ avoid, Ψ.H t x = x) ∧ Ψ.H 1 '' A = B
  have hRel_refl : ∀ A : Set R3, RelIso A A := by
    intro A
    exact ⟨{
      H := fun _ x => x
      Hinv := fun _ x => x
      smooth := contDiff_snd
      smooth_inv := contDiff_snd
      inv_left := fun _ _ => rfl
      inv_right := fun _ _ => rfl
      start := rfl
    }, fun _ _ _ => rfl, Set.image_id A⟩
  have hRel_symm : ∀ A B : Set R3, RelIso A B → RelIso B A := by
    rintro A B ⟨Ψ, hFix, hImg⟩
    let Ψ' : AmbientIsotopy := {
      H := Ψ.Hinv
      Hinv := Ψ.H
      smooth := Ψ.smooth_inv
      smooth_inv := Ψ.smooth
      inv_left := Ψ.inv_right
      inv_right := Ψ.inv_left
      start := by
        funext x
        calc Ψ.Hinv 0 x = Ψ.Hinv 0 (Ψ.H 0 x) := by rw [Ψ.start]; rfl
          _ = x := Ψ.inv_left 0 x
    }
    refine ⟨Ψ', ?_, ?_⟩
    · intro t x hx
      change Ψ.Hinv t x = x
      calc Ψ.Hinv t x = Ψ.Hinv t (Ψ.H t x) := by rw [hFix t x hx]
        _ = x := Ψ.inv_left t x
    · change Ψ.Hinv 1 '' B = A
      rw [← hImg, Set.image_image]
      simp only [Ψ.inv_left 1, Set.image_id']
  have hRel_trans : ∀ A B C : Set R3, RelIso A B → RelIso B C → RelIso A C := by
    rintro A B C ⟨Ψ₁, hFix₁, hImg₁⟩ ⟨Ψ₂, hFix₂, hImg₂⟩
    have hSmooth : ContDiff ℝ (⊤ : ℕ∞)
        (Function.uncurry (fun t x => Ψ₂.H t (Ψ₁.H t x))) := by
      have heq : Function.uncurry (fun t x => Ψ₂.H t (Ψ₁.H t x)) =
          (Function.uncurry Ψ₂.H) ∘ (fun p : ℝ × R3 => (p.1, Function.uncurry Ψ₁.H p)) := by
        funext ⟨t, x⟩; rfl
      rw [heq]
      exact Ψ₂.smooth.comp (contDiff_fst.prodMk Ψ₁.smooth)
    have hSmoothInv : ContDiff ℝ (⊤ : ℕ∞)
        (Function.uncurry (fun t y => Ψ₁.Hinv t (Ψ₂.Hinv t y))) := by
      have heq : Function.uncurry (fun t y => Ψ₁.Hinv t (Ψ₂.Hinv t y)) =
          (Function.uncurry Ψ₁.Hinv) ∘
            (fun p : ℝ × R3 => (p.1, Function.uncurry Ψ₂.Hinv p)) := by
        funext ⟨t, y⟩; rfl
      rw [heq]
      exact Ψ₁.smooth_inv.comp (contDiff_fst.prodMk Ψ₂.smooth_inv)
    let Ψ₁₂ : AmbientIsotopy := {
      H := fun t x => Ψ₂.H t (Ψ₁.H t x)
      Hinv := fun t y => Ψ₁.Hinv t (Ψ₂.Hinv t y)
      smooth := hSmooth
      smooth_inv := hSmoothInv
      inv_left := fun t x => by simp [Ψ₂.inv_left, Ψ₁.inv_left]
      inv_right := fun t y => by simp [Ψ₁.inv_right, Ψ₂.inv_right]
      start := by funext x; simp [Ψ₁.start, Ψ₂.start]
    }
    refine ⟨Ψ₁₂, ?_, ?_⟩
    · intro t x hx
      change Ψ₂.H t (Ψ₁.H t x) = x
      rw [hFix₁ t x hx, hFix₂ t x hx]
    · change (fun x => Ψ₂.H 1 (Ψ₁.H 1 x)) '' A = C
      rw [← Set.image_image, hImg₁, hImg₂]
  have hLoc : ∀ t₀ ∈ Set.Icc (0 : ℝ) 1, ∃ δ : ℝ, 0 < δ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ →
        RelIso (Set.range (Γ t₀)) (Set.range (Γ t)) := by
    intro t₀ ht₀
    let K_t₀ : Knot := {
      curve := Γ t₀
      smooth := hFam.1.comp (contDiff_const.prodMk contDiff_id)
      periodic := hFam.2.1 t₀ ht₀
      injOn := hFam.2.2.1 t₀ ht₀
      immersion := hFam.2.2.2 t₀ ht₀
    }
    obtain ⟨r₀, Φ, hr₀_pos, hr₀_le, hΦ_src, hΦ_diff, hΦ_symm_diff, hΦ_core⟩ :=
      knot_solid_torus_tubular_nhd K_t₀
    obtain ⟨r₁, hr₁_pos, hr₁_le, hDisj_tor, hSec⟩ :=
      knot_family_avoiding_tubular_sections avoid hClosed_avoid Γ hFam t₀ ht₀
        (hΓ_disj t₀ ht₀) r₀ Φ hr₀_pos hr₀_le hΦ_src hΦ_diff hΦ_symm_diff hΦ_core
    obtain ⟨δ_sec, hδ_sec_pos, hLiftSec⟩ :=
      supported_solid_torus_section_isotopy r₀ Φ hr₀_pos hr₀_le hΦ_src hΦ_diff
        hΦ_symm_diff r₁ hr₁_pos hr₁_le
    obtain ⟨δ_t, hδ_t_pos, hGetXi⟩ := hSec δ_sec hδ_sec_pos
    have hUnit_eq : Φ '' stdUnitCircle = Set.range (Γ t₀) := by
      ext y
      constructor
      · rintro ⟨u, ⟨θ, rfl⟩, rfl⟩
        exact ⟨θ, (hΦ_core θ).symm⟩
      · rintro ⟨θ, rfl⟩
        exact ⟨BraidClosure.mkR3 (Real.cos θ) (Real.sin θ) 0, ⟨θ, rfl⟩, hΦ_core θ⟩
    refine ⟨δ_t, hδ_t_pos, ?_⟩
    intro t ht hdist
    obtain ⟨ξ, hξ_sm, hξ_per, hξ_bd, hξ_img⟩ := hGetXi t ht hdist
    obtain ⟨Ψ, hΨ_supp, hΨ_img⟩ := hLiftSec ξ hξ_sm hξ_per hξ_bd
    refine ⟨Ψ, ?_, ?_⟩
    · intro s x hx
      exact hΨ_supp s x (fun hmem => Set.disjoint_left.mp hDisj_tor hmem hx)
    · rw [← hUnit_eq, hΨ_img, hξ_img]
  have hRel01 : RelIso (Set.range (Γ 0)) (Set.range (Γ 1)) := by
    classical
    let R : ℝ → ℝ → Prop := fun s t => RelIso (Set.range (Γ s)) (Set.range (Γ t))
    have hLocAll : ∀ t₀ : ℝ, ∃ δ : ℝ, 0 < δ ∧
        (t₀ ∈ Set.Icc (0 : ℝ) 1 → ∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ → R t₀ t) := by
      intro t₀
      by_cases ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1
      · obtain ⟨δ, hδ, hR⟩ := hLoc t₀ ht₀
        exact ⟨δ, hδ, fun _ => hR⟩
      · exact ⟨1, one_pos, fun h => False.elim (ht₀ h)⟩
    choose δ hδ_pos hδ_rel using hLocAll
    let U : Set ℝ := {t | t ∈ Set.Icc (0 : ℝ) 1 ∧ R 0 t}
    let V : Set ℝ := {t | t ∈ Set.Icc (0 : ℝ) 1 ∧ ¬ R 0 t}
    let O₁ : Set ℝ := ⋃ t₀ ∈ U, Metric.ball t₀ (δ t₀)
    let O₂ : Set ℝ := ⋃ t₀ ∈ V, Metric.ball t₀ (δ t₀)
    have hO₁_open : IsOpen O₁ := isOpen_biUnion (fun _ _ => Metric.isOpen_ball)
    have hO₂_open : IsOpen O₂ := isOpen_biUnion (fun _ _ => Metric.isOpen_ball)
    have hCov : Set.Icc (0 : ℝ) 1 ⊆ O₁ ∪ O₂ := by
      intro t ht
      by_cases hRt : R 0 t
      · left
        exact Set.mem_biUnion (show t ∈ U from ⟨ht, hRt⟩) (Metric.mem_ball_self (hδ_pos t))
      · right
        exact Set.mem_biUnion (show t ∈ V from ⟨ht, hRt⟩) (Metric.mem_ball_self (hδ_pos t))
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hNon1 : (Set.Icc (0 : ℝ) 1 ∩ O₁).Nonempty :=
      ⟨0, h0_mem, Set.mem_biUnion (show (0 : ℝ) ∈ U from ⟨h0_mem, hRel_refl _⟩)
        (Metric.mem_ball_self (hδ_pos 0))⟩
    by_contra hNot01
    have hNon2 : (Set.Icc (0 : ℝ) 1 ∩ O₂).Nonempty :=
      ⟨1, h1_mem, Set.mem_biUnion (show (1 : ℝ) ∈ V from ⟨h1_mem, hNot01⟩)
        (Metric.mem_ball_self (hδ_pos 1))⟩
    obtain ⟨t, ht_Icc, ht_O₁, ht_O₂⟩ :=
      isPreconnected_Icc O₁ O₂ hO₁_open hO₂_open hCov hNon1 hNon2
    rcases Set.mem_iUnion₂.mp ht_O₁ with ⟨t₁, ht₁U, ht_b1⟩
    rcases Set.mem_iUnion₂.mp ht_O₂ with ⟨t₂, ht₂V, ht_b2⟩
    rw [Metric.mem_ball, Real.dist_eq] at ht_b1 ht_b2
    have h0_t : R 0 t := hRel_trans _ _ _ ht₁U.2 (hδ_rel t₁ ht₁U.1 t ht_Icc ht_b1)
    have ht_t₂ : R t t₂ := hRel_symm _ _ (hδ_rel t₂ ht₂V.1 t ht_Icc ht_b2)
    exact ht₂V.2 (hRel_trans _ _ _ h0_t ht_t₂)
  obtain ⟨Ψ_sm, hFix_sm, hImg_sm⟩ := hRel01
  rw [hΓ0, hΓ1] at hImg_sm
  have hG_sm : Ψ_sm.H 1 '' Set.range G₆.curve = Set.range G₆.curve := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hFix_sm 1 x (Or.inr hx)]
      exact hx
    · intro hy
      exact ⟨y, hy, hFix_sm 1 y (Or.inr hy)⟩
  have hStep2 : RBGAnnulusStep B_sum (-2) G₆ 0 K_poly (-2) G₆ 0 :=
    RBGAnnulusStep.isotopy B_sum (-2) G₆ 0 K_poly G₆ Ψ_sm
      (fun t _ x hx => hFix_sm t x (Or.inl hx)) hImg_sm hG_sm
  exact RBGAnnulusChain.step B_init 0 G₆ 0 B_sum (-2) G₆ 0 B₇ (-2) G₆ 0 hStep1
    (RBGAnnulusChain.step B_sum (-2) G₆ 0 K_poly (-2) G₆ 0 B₇ (-2) G₆ 0 hStep2
      (RBGAnnulusChain.step K_poly (-2) G₆ 0 B₇ (-2) G₆ 0 B₇ (-2) G₆ 0 hStep3
        (RBGAnnulusChain.refl B₇ (-2) G₆ 0)))


theorem frame7_to_frame8_zipper_chain (hAvoidIso : AvoidPLChainIsoProp) (G₆ : Knot)
    (hG6 : G₆.curve = smoothCornerRound frame6GreenVerts (1 / 1024 : ℝ)) :
    ∃ B₇ B₈ G₈ : Knot,
      B₇.curve = smoothCornerRound frame7BlueVerts (1 / 4096 : ℝ) ∧
      IsFrame8Checkpoint B₈ G₈ ∧
      RBGAnnulusChain B₇ (-2) G₆ 0 B₈ (-2) G₈ 0 :=
by
  have hAnd : ∀ {a b : Bool}, (a && b) = true → a = true ∧ b = true := by decide
  have hOr : ∀ {a b : Bool}, (a || b) = true → a = true ∨ b = true := by decide
  have hSegIdx : ∀ (W : List R3) (a1 b1 a2 b2 : ℕ)
      (ha1 : a1 < W.length) (hb1 : b1 < W.length) (ha2 : a2 < W.length) (hb2 : b2 < W.length),
      a1 = a2 → b1 = b2 →
      segment ℝ (W[a1]'ha1) (W[b1]'hb1) = segment ℝ (W[a2]'ha2) (W[b2]'hb2) := by
    rintro W a1 b1 _ _ ha1 hb1 _ _ rfl rfl; rfl
  have hElemIdx : ∀ (W : List R3) (a1 a2 : ℕ) (ha1 : a1 < W.length) (ha2 : a2 < W.length),
      a1 = a2 → W[a1]'ha1 = W[a2]'ha2 := by
    rintro W a1 _ ha1 _ rfl; rfl
  have hMkR3_0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun x y z => rfl
  have hMkR3_1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun x y z => rfl
  have hMkR3_2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun x y z => rfl
  have hR3_ext : ∀ u v : R3, u 0 = v 0 → u 1 = v 1 → u 2 = v 2 → u = v := by
    intro u v h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hPlCurveIco : ∀ (V : List R3) (hV : 3 ≤ V.length) (t : ℝ),
      0 ≤ t → t < (V.length : ℝ) →
      let k := (Int.floor t).toNat
      ∃ hk : k < V.length,
        0 ≤ t - (k : ℝ) ∧ t - (k : ℝ) < 1 ∧
        plCurve V t = (1 - (t - (k : ℝ))) • V[k]'hk +
          (t - (k : ℝ)) • V[(k + 1) % V.length]'(Nat.mod_lt _ (by omega)) := by
    intro V hV t ht0 htn
    have hne : V.length ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (V.length : ℝ) := by exact_mod_cast (show 0 < V.length by omega)
    have hfl_div : Int.floor (t / (V.length : ℝ)) = 0 := by
      rw [Int.floor_eq_iff]
      exact ⟨by simp [div_nonneg ht0 hn_pos.le], by simp [(div_lt_one hn_pos).mpr htn]⟩
    have hfl_nonneg : 0 ≤ Int.floor t := Int.floor_nonneg.mpr ht0
    have hfl_lt : Int.floor t < (V.length : ℤ) := Int.floor_lt.mpr (by exact_mod_cast htn)
    let k := (Int.floor t).toNat
    have hk_z : (k : ℤ) = Int.floor t := Int.toNat_of_nonneg hfl_nonneg
    have hk : k < V.length := by omega
    have hk_r : (k : ℝ) = (Int.floor t : ℝ) := by exact_mod_cast hk_z
    refine ⟨hk, ?_, ?_, ?_⟩
    · rw [hk_r]; linarith [Int.floor_le t]
    · rw [hk_r]; linarith [Int.lt_floor_add_one t]
    · unfold plCurve
      rw [dif_neg hne]
      dsimp only
      simp only [hfl_div, Int.cast_zero, mul_zero, sub_zero]
      have hmod : k % V.length = k := Nat.mod_eq_of_lt hk
      congr 2 <;> simp [k, hmod]
  have hClause1 : ∀ V : List R3, 3 ≤ V.length → plPolyImage V = plEdgeUnion V ∧ IsClosed (plPolyImage V) := by
    intro V hV
    have hEq : plPolyImage V = plEdgeUnion V := by
      apply Set.Subset.antisymm
      · rintro x ⟨t, ⟨ht0, htn⟩, rfl⟩
        obtain ⟨hk, hα0, hα1, hEqC⟩ := hPlCurveIco V hV t ht0 htn
        rw [hEqC]
        refine Set.mem_iUnion.mpr ⟨⟨(Int.floor t).toNat, hk⟩, ?_⟩
        rw [segment_eq_image]
        exact ⟨t - ((Int.floor t).toNat : ℝ), ⟨hα0, hα1.le⟩, rfl⟩
      · intro x hx
        rcases Set.mem_iUnion.mp hx with ⟨i, hseg⟩
        rw [segment_eq_image] at hseg
        rcases hseg with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        rcases lt_or_eq_of_le hθ1 with hθ_lt | rfl
        · let t : ℝ := (i.val : ℝ) + θ
          have ht0 : 0 ≤ t := by dsimp only [t]; positivity
          have htn : t < (V.length : ℝ) := by
            have hi : (i.val : ℝ) + 1 ≤ (V.length : ℝ) := by exact_mod_cast i.isLt
            dsimp only [t]; linarith
          have hfl : Int.floor t = (i.val : ℤ) := by
            rw [Int.floor_eq_iff]
            exact ⟨by dsimp only [t]; simp [hθ0], by dsimp only [t]; simp [hθ_lt]⟩
          obtain ⟨hk, _, _, hEqC⟩ := hPlCurveIco V hV t ht0 htn
          refine ⟨t, ⟨ht0, htn⟩, ?_⟩
          rw [hEqC]
          have htoNat : (Int.floor t).toNat = i.val := by rw [hfl]; simp
          have hsub : t - ((Int.floor t).toNat : ℝ) = θ := by rw [htoNat]; dsimp only [t]; ring
          have hv1 : V[(Int.floor t).toNat]'hk = V[i.val]'i.isLt := hElemIdx V _ _ hk i.isLt htoNat
          have hv2 : V[((Int.floor t).toNat + 1) % V.length]'(Nat.mod_lt _ (by omega)) =
              V[(i.val + 1) % V.length]'(Nat.mod_lt _ (by omega)) :=
            hElemIdx V _ _ _ _ (by rw [htoNat])
          rw [hsub, hv1, hv2]
        · let j : ℕ := (i.val + 1) % V.length
          have hj : j < V.length := Nat.mod_lt _ (by omega)
          let t : ℝ := (j : ℝ)
          have ht0 : 0 ≤ t := by dsimp only [t]; positivity
          have htn : t < (V.length : ℝ) := by dsimp only [t]; exact_mod_cast hj
          have hfl : Int.floor t = (j : ℤ) := by
            dsimp only [t]; exact Int.floor_natCast j
          obtain ⟨hk, _, _, hEqC⟩ := hPlCurveIco V hV t ht0 htn
          refine ⟨t, ⟨ht0, htn⟩, ?_⟩
          rw [hEqC]
          have htoNat : (Int.floor t).toNat = j := by rw [hfl]; simp
          have hsub : t - ((Int.floor t).toNat : ℝ) = 0 := by rw [htoNat]; dsimp only [t]; ring
          have hv1 : V[(Int.floor t).toNat]'hk = V[j]'hj := hElemIdx V _ _ hk hj htoNat
          rw [hsub, hv1]
          simp [j]
    refine ⟨hEq, ?_⟩
    rw [hEq]
    exact isClosed_iUnion_of_finite (fun _ => by
      rw [← convexHull_pair]
      exact (Set.toFinite _).isClosed_convexHull ℝ)
  have hClause2 : ∀ V : List R3, SegmentSimple V → IsSimplePoly V := by
    intro V ⟨hV, hNe, hAdj, hDisj⟩
    refine ⟨hV, ?_⟩
    intro s ⟨hs0, hsn⟩ t ⟨ht0, htn⟩ hEq
    obtain ⟨hi, hα0, hα1, hsC⟩ := hPlCurveIco V hV s hs0 hsn
    obtain ⟨hj, hβ0, hβ1, htC⟩ := hPlCurveIco V hV t ht0 htn
    let i := (Int.floor s).toNat
    let j := (Int.floor t).toNat
    let α := s - (i : ℝ)
    let β := t - (j : ℝ)
    have hs_mem : plCurve V s ∈ segment ℝ (V[i]'hi) (V[(i + 1) % V.length]'(Nat.mod_lt _ (by omega))) := by
      rw [hsC, segment_eq_image]; exact ⟨α, ⟨hα0, hα1.le⟩, rfl⟩
    have ht_mem : plCurve V t ∈ segment ℝ (V[j]'hj) (V[(j + 1) % V.length]'(Nat.mod_lt _ (by omega))) := by
      rw [htC, segment_eq_image]; exact ⟨β, ⟨hβ0, hβ1.le⟩, rfl⟩
    by_cases hij : i = j
    · have hv0 : V[j]'hj = V[i]'hi := hElemIdx V j i hj hi hij.symm
      have hv1 : V[(j + 1) % V.length]'(Nat.mod_lt _ (by omega)) =
          V[(i + 1) % V.length]'(Nat.mod_lt _ (by omega)) :=
        hElemIdx V _ _ _ _ (by rw [hij])
      change plCurve V s = (1 - α) • V[i]'hi + α • V[(i + 1) % V.length]'(Nat.mod_lt _ (by omega)) at hsC
      change plCurve V t = (1 - β) • V[j]'hj + β • V[(j + 1) % V.length]'(Nat.mod_lt _ (by omega)) at htC
      rw [hv0, hv1] at htC
      rw [hsC, htC] at hEq
      have hsub : (α - β) • (V[(i + 1) % V.length]'(Nat.mod_lt _ (by omega)) - V[i]'hi) = 0 := by
        calc (α - β) • (V[(i + 1) % V.length]'(Nat.mod_lt _ (by omega)) - V[i]'hi)
            = ((1 - α) • V[i]'hi + α • V[(i + 1) % V.length]'(Nat.mod_lt _ (by omega))) -
              ((1 - β) • V[i]'hi + β • V[(i + 1) % V.length]'(Nat.mod_lt _ (by omega))) := by module
          _ = 0 := sub_eq_zero.mpr hEq
      rcases smul_eq_zero.mp hsub with hαβ | hv
      · have hij_r : (i : ℝ) = (j : ℝ) := by exact_mod_cast hij
        dsimp only [α, β] at hαβ
        linarith
      · exact False.elim ((hNe ⟨i, hi⟩) (sub_eq_zero.mp hv).symm)
    · by_cases hij1 : (i + 1) % V.length = j
      · have hmod2 : (j + 1) % V.length = (i + 2) % V.length := by
          rw [← hij1, Nat.mod_add_mod]
        have ht_mem' : plCurve V s ∈ segment ℝ (V[(i + 1) % V.length]'(Nat.mod_lt _ (by omega)))
            (V[(i + 2) % V.length]'(Nat.mod_lt _ (by omega))) := by
          rw [hEq, ← hSegIdx V j ((j + 1) % V.length) ((i + 1) % V.length) ((i + 2) % V.length)
            hj _ _ _ hij1.symm hmod2]
          exact ht_mem
        have hx_eq : plCurve V s = V[(i + 1) % V.length]'(Nat.mod_lt _ (by omega)) :=
          hAdj ⟨i, hi⟩ ⟨hs_mem, ht_mem'⟩
        change plCurve V s = (1 - α) • V[i]'hi + α • V[(i + 1) % V.length]'(Nat.mod_lt _ (by omega)) at hsC
        rw [hsC] at hx_eq
        have hsub : (1 - α) • (V[i]'hi - V[(i + 1) % V.length]'(Nat.mod_lt _ (by omega))) = 0 := by
          calc (1 - α) • (V[i]'hi - V[(i + 1) % V.length]'(Nat.mod_lt _ (by omega)))
              = ((1 - α) • V[i]'hi + α • V[(i + 1) % V.length]'(Nat.mod_lt _ (by omega))) -
                V[(i + 1) % V.length]'(Nat.mod_lt _ (by omega)) := by module
            _ = 0 := sub_eq_zero.mpr hx_eq
        rcases smul_eq_zero.mp hsub with hα | hv
        · dsimp only [α] at hα; linarith
        · exact False.elim ((hNe ⟨i, hi⟩) (sub_eq_zero.mp hv))
      · by_cases hji1 : (j + 1) % V.length = i
        · have hmod2 : (i + 1) % V.length = (j + 2) % V.length := by
            rw [← hji1, Nat.mod_add_mod]
          have hs_mem' : plCurve V t ∈ segment ℝ (V[(j + 1) % V.length]'(Nat.mod_lt _ (by omega)))
              (V[(j + 2) % V.length]'(Nat.mod_lt _ (by omega))) := by
            rw [← hEq, ← hSegIdx V i ((i + 1) % V.length) ((j + 1) % V.length) ((j + 2) % V.length)
              hi _ _ _ hji1.symm hmod2]
            exact hs_mem
          have hx_eq : plCurve V t = V[(j + 1) % V.length]'(Nat.mod_lt _ (by omega)) :=
            hAdj ⟨j, hj⟩ ⟨ht_mem, hs_mem'⟩
          change plCurve V t = (1 - β) • V[j]'hj + β • V[(j + 1) % V.length]'(Nat.mod_lt _ (by omega)) at htC
          rw [htC] at hx_eq
          have hsub : (1 - β) • (V[j]'hj - V[(j + 1) % V.length]'(Nat.mod_lt _ (by omega))) = 0 := by
            calc (1 - β) • (V[j]'hj - V[(j + 1) % V.length]'(Nat.mod_lt _ (by omega)))
                = ((1 - β) • V[j]'hj + β • V[(j + 1) % V.length]'(Nat.mod_lt _ (by omega))) -
                  V[(j + 1) % V.length]'(Nat.mod_lt _ (by omega)) := by module
              _ = 0 := sub_eq_zero.mpr hx_eq
          rcases smul_eq_zero.mp hsub with hβ | hv
          · dsimp only [β] at hβ; linarith
          · exact False.elim ((hNe ⟨j, hj⟩) (sub_eq_zero.mp hv))
        · have hD := hDisj ⟨i, hi⟩ ⟨j, hj⟩ hij hij1 hji1
          rw [← hEq] at ht_mem
          exact False.elim (Set.disjoint_left.mp hD hs_mem ht_mem)
  have hClause3 : ∀ L : List ZipperZPt3, (zipperScaleList 4 L).map q256ToR3 = L.map q64ToR3 := by
    intro L
    unfold zipperScaleList
    rw [List.map_map]
    congr 1
    funext q
    apply hR3_ext <;> simp [q256ToR3, q64ToR3, hMkR3_0, hMkR3_1, hMkR3_2] <;> ring
  let phiZ (n : ZipperZPt3) (x : R3) : ℝ :=
    (n.1 : ℝ) * x 0 + (n.2.1 : ℝ) * x 1 + (n.2.2 : ℝ) * x 2
  have hPhiLin : ∀ (n : ZipperZPt3) (a b : ℝ) (x y : R3),
      phiZ n (a • x + b • y) = a * phiZ n x + b * phiZ n y := by
    intro n a b x y
    simp only [phiZ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hPhiScale : ∀ (n : ZipperZPt3) (scale : ℝ) (q : ZipperZPt3),
      phiZ n (zipperQScaleToR3 scale q) = (zipperDotZ n q : ℝ) / scale := by
    intro n scale q
    simp only [phiZ, zipperQScaleToR3, zipperDotZ, hMkR3_0, hMkR3_1, hMkR3_2]
    push_cast
    ring
  have hMaxDot : ∀ (n : ZipperZPt3) (S : List ZipperZPt3) (mS : ℤ),
      zipperMaxDotZ n S = some mS → ∀ p ∈ S, zipperDotZ n p ≤ mS := by
    intro n S
    induction S with
    | nil => intro mS h; simp [zipperMaxDotZ] at h
    | cons p ps ih =>
        cases ps with
        | nil =>
            intro mS h q hq
            simp only [zipperMaxDotZ, Option.some.injEq] at h
            simp only [List.mem_singleton] at hq
            subst hq; omega
        | cons p2 rest =>
            intro mS h q hq
            simp only [zipperMaxDotZ, Option.map_eq_some_iff] at h
            rcases h with ⟨m', hm', rfl⟩
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact le_max_left _ _
            · exact le_trans (ih m' hm' q hq') (le_max_right _ _)
  have hMinDot : ∀ (n : ZipperZPt3) (T : List ZipperZPt3) (mT : ℤ),
      zipperMinDotZ n T = some mT → ∀ q ∈ T, mT ≤ zipperDotZ n q := by
    intro n T
    induction T with
    | nil => intro mT h; simp [zipperMinDotZ] at h
    | cons q qs ih =>
        cases qs with
        | nil =>
            intro mT h r hr
            simp only [zipperMinDotZ, Option.some.injEq] at h
            simp only [List.mem_singleton] at hr
            subst hr; omega
        | cons q2 rest =>
            intro mT h r hr
            simp only [zipperMinDotZ, Option.map_eq_some_iff] at h
            rcases h with ⟨m', hm', rfl⟩
            rcases List.mem_cons.mp hr with rfl | hr'
            · exact min_le_left _ _
            · exact le_trans (min_le_right _ _) (ih m' hm' r hr')
  have hSepDirSound : ∀ (scale : ℝ), 0 < scale → ∀ (S T : List ZipperZPt3) (n : ZipperZPt3),
      zipperStrictSepDirZ S T n = true →
      Disjoint
        (convexHull ℝ {x : R3 | x ∈ S.map (zipperQScaleToR3 scale)})
        (convexHull ℝ {y : R3 | y ∈ T.map (zipperQScaleToR3 scale)}) := by
    intro scale hScale S T n hDir
    unfold zipperStrictSepDirZ at hDir
    cases hMS : zipperMaxDotZ n S with
    | none => simp [hMS] at hDir
    | some mS =>
        cases hMT : zipperMinDotZ n T with
        | none => simp [hMS, hMT] at hDir
        | some mT =>
            simp only [hMS, hMT, decide_eq_true_eq] at hDir
            have hSubS : convexHull ℝ {x : R3 | x ∈ S.map (zipperQScaleToR3 scale)} ⊆
                {x : R3 | phiZ n x ≤ (mS : ℝ) / scale} := by
              refine convexHull_min ?_ ?_
              · rintro x hx
                rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
                change phiZ n (zipperQScaleToR3 scale p) ≤ (mS : ℝ) / scale
                rw [hPhiScale]
                exact div_le_div_of_nonneg_right (by exact_mod_cast hMaxDot n S mS hMS p hp) hScale.le
              · intro x hx y hy a b ha hb hab
                change phiZ n (a • x + b • y) ≤ (mS : ℝ) / scale
                rw [hPhiLin]
                have hx' : phiZ n x ≤ (mS : ℝ) / scale := hx
                have hy' : phiZ n y ≤ (mS : ℝ) / scale := hy
                have hxa := mul_le_mul_of_nonneg_left hx' ha
                have hyb := mul_le_mul_of_nonneg_left hy' hb
                linarith [show a * ((mS : ℝ) / scale) + b * ((mS : ℝ) / scale) =
                  (a + b) * ((mS : ℝ) / scale) by ring,
                  show (1 : ℝ) * ((mS : ℝ) / scale) = (mS : ℝ) / scale by ring,
                  congrArg (· * ((mS : ℝ) / scale)) hab]
            have hSubT : convexHull ℝ {y : R3 | y ∈ T.map (zipperQScaleToR3 scale)} ⊆
                {y : R3 | (mT : ℝ) / scale ≤ phiZ n y} := by
              refine convexHull_min ?_ ?_
              · rintro y hy
                rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩
                change (mT : ℝ) / scale ≤ phiZ n (zipperQScaleToR3 scale q)
                rw [hPhiScale]
                exact div_le_div_of_nonneg_right (by exact_mod_cast hMinDot n T mT hMT q hq) hScale.le
              · intro x hx y hy a b ha hb hab
                change (mT : ℝ) / scale ≤ phiZ n (a • x + b • y)
                rw [hPhiLin]
                have hx' : (mT : ℝ) / scale ≤ phiZ n x := hx
                have hy' : (mT : ℝ) / scale ≤ phiZ n y := hy
                have hxa := mul_le_mul_of_nonneg_left hx' ha
                have hyb := mul_le_mul_of_nonneg_left hy' hb
                linarith [show a * ((mT : ℝ) / scale) + b * ((mT : ℝ) / scale) =
                  (a + b) * ((mT : ℝ) / scale) by ring,
                  show (1 : ℝ) * ((mT : ℝ) / scale) = (mT : ℝ) / scale by ring,
                  congrArg (· * ((mT : ℝ) / scale)) hab]
            refine Set.disjoint_left.mpr (fun x hxS hxT => ?_)
            have h1 : phiZ n x ≤ (mS : ℝ) / scale := hSubS hxS
            have h2 : (mT : ℝ) / scale ≤ phiZ n x := hSubT hxT
            have hlt : (mS : ℝ) / scale < (mT : ℝ) / scale :=
              div_lt_div_of_pos_right (by exact_mod_cast hDir) hScale
            linarith
  have hSepSymSound : ∀ (scale : ℝ), 0 < scale → ∀ (S T : List ZipperZPt3) (n : ZipperZPt3),
      zipperStrictSepSymZ S T n = true →
      Disjoint
        (convexHull ℝ {x : R3 | x ∈ S.map (zipperQScaleToR3 scale)})
        (convexHull ℝ {y : R3 | y ∈ T.map (zipperQScaleToR3 scale)}) := by
    intro scale hScale S T n hSym
    unfold zipperStrictSepSymZ at hSym
    rcases hOr hSym with h1 | h2
    · exact hSepDirSound scale hScale S T n h1
    · exact (hSepDirSound scale hScale T S n h2).symm
  have hPolySepSound : ∀ (scale : ℝ), 0 < scale → ∀ (S T : List ZipperZPt3),
      zipperPolySepZ S T = true →
      Disjoint
        (convexHull ℝ {x : R3 | x ∈ S.map (zipperQScaleToR3 scale)})
        (convexHull ℝ {y : R3 | y ∈ T.map (zipperQScaleToR3 scale)}) := by
    intro scale hScale S T hSep
    unfold zipperPolySepZ at hSep
    split_ifs at hSep with hFast
    · rcases hOr hFast with h12 | h3
      · rcases hOr h12 with h1 | h2
        · exact hSepSymSound scale hScale S T (1, 0, 0) h1
        · exact hSepSymSound scale hScale S T (0, 1, 0) h2
      · exact hSepSymSound scale hScale S T (0, 0, 1) h3
    · dsimp only at hSep
      rcases List.any_eq_true.mp hSep with ⟨n, _, hn⟩
      exact hSepSymSound scale hScale S T n (hAnd hn).2
  have hHullPairMap : ∀ (f : ZipperZPt3 → R3) (p0 p1 : ZipperZPt3),
      convexHull ℝ {x : R3 | x ∈ [p0, p1].map f} = segment ℝ (f p0) (f p1) := by
    intro f p0 p1
    have hSet : {x : R3 | x ∈ [p0, p1].map f} = ({f p0, f p1} : Set R3) := by
      ext x; simp
    rw [hSet, convexHull_pair]
  have hHullTriMap : ∀ (f : ZipperZPt3 → R3) (p0 p1 p2 : ZipperZPt3),
      convexHull ℝ {x : R3 | x ∈ [p0, p1, p2].map f} =
        convexHull ℝ ({f p0, f p1, f p2} : Set R3) := by
    intro f p0 p1 p2
    congr 1; ext x; simp
  have hAdjSegSound : ∀ (scale : ℝ), 0 < scale → ∀ (p0 p1 p2 : ZipperZPt3),
      zipperAdjSegSepZ p0 p1 p2 = true →
      let f := zipperQScaleToR3 scale
      segment ℝ (f p0) (f p1) ∩ segment ℝ (f p1) (f p2) ⊆ {f p1} := by
    intro scale hScale p0 p1 p2 hAdj f x ⟨hx1, hx2⟩
    unfold zipperAdjSegSepZ at hAdj
    dsimp only at hAdj
    rcases List.any_eq_true.mp hAdj with ⟨n, _, hn⟩
    have hn' := hAnd hn
    have hlt01 : phiZ n (f p0) < phiZ n (f p1) := by
      dsimp only [f]; rw [hPhiScale, hPhiScale]
      exact div_lt_div_of_pos_right (by exact_mod_cast of_decide_eq_true hn'.1) hScale
    have hle12 : phiZ n (f p1) ≤ phiZ n (f p2) := by
      dsimp only [f]; rw [hPhiScale, hPhiScale]
      exact div_le_div_of_nonneg_right (by exact_mod_cast of_decide_eq_true hn'.2) hScale.le
    rw [segment_eq_image] at hx1 hx2
    rcases hx1 with ⟨α, ⟨hα0, hα1⟩, rfl⟩
    rcases hx2 with ⟨β, ⟨hβ0, hβ1⟩, hEq⟩
    dsimp only at hEq
    have hge : phiZ n (f p1) ≤ phiZ n ((1 - β) • f p1 + β • f p2) := by
      rw [hPhiLin]
      have := mul_le_mul_of_nonneg_left hle12 hβ0
      linarith
    rw [hEq, hPhiLin] at hge
    have hα_eq : α = 1 := by
      rcases eq_or_lt_of_le hα1 with rfl | hlt
      · rfl
      · exfalso
        have := mul_lt_mul_of_pos_left hlt01 (show 0 < 1 - α by linarith)
        linarith
    subst hα_eq
    simp
  have hAvoidTorusSound : ∀ (scale : ℤ), (scale = 256 ∨ scale = 1048576) →
      ∀ (pts : List ZipperZPt3), zipperAvoidsTorusZ scale pts = true →
      Disjoint (convexHull ℝ {x : R3 | x ∈ pts.map (zipperQScaleToR3 (scale : ℝ))}) rbgTorus3 := by
    intro scale hScEq pts hAv
    have hScale : (0 : ℝ) < (scale : ℝ) := by rcases hScEq with rfl | rfl <;> norm_num
    have hZlim : ((scale / 16 : ℤ) : ℝ) / (scale : ℝ) = 1 / 16 := by
      rcases hScEq with rfl | rfl <;> norm_num
    have hRin : (((7 * scale) / 8 : ℤ) : ℝ) / (scale : ℝ) = 7 / 8 := by
      rcases hScEq with rfl | rfl <;> norm_num
    have hRout : (((9 * scale) / 8 : ℤ) : ℝ) / (scale : ℝ) = 9 / 8 := by
      rcases hScEq with rfl | rfl <;> norm_num
    unfold zipperAvoidsTorusZ at hAv
    dsimp only at hAv
    split_ifs at hAv with hB1 hB2 hB3
    · have hSub : convexHull ℝ {x : R3 | x ∈ pts.map (zipperQScaleToR3 (scale : ℝ))} ⊆
          {x : R3 | (1 / 16 : ℝ) < x 2} := by
        refine convexHull_min ?_ ?_
        · rintro x hx
          rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
          have hpz : scale / 16 < p.2.2 := of_decide_eq_true (List.all_eq_true.mp hB1 p hp)
          change (1 / 16 : ℝ) < (zipperQScaleToR3 (scale : ℝ) p) 2
          simp only [zipperQScaleToR3, hMkR3_2, ← hZlim]
          exact div_lt_div_of_pos_right (by exact_mod_cast hpz) hScale
        · intro x hx y hy a b ha hb hab
          change (1 / 16 : ℝ) < (a • x + b • y) 2
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have hx' : (1 / 16 : ℝ) < x.ofLp 2 := hx
          have hy' : (1 / 16 : ℝ) < y.ofLp 2 := hy
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · have hb1 : b = 1 := by linarith
            subst hb1; linarith
          · have := mul_lt_mul_of_pos_left hx' ha_pos
            have := mul_le_mul_of_nonneg_left hy'.le hb
            linarith [show a * (1 / 16 : ℝ) + b * (1 / 16 : ℝ) = (a + b) * (1 / 16 : ℝ) by ring,
              congrArg (· * (1 / 16 : ℝ)) hab]
      refine Set.disjoint_left.mpr (fun x hxC hxT => ?_)
      have h1 : (1 / 16 : ℝ) < x 2 := hSub hxC
      have h2 : x 2 ≤ 1 / 16 := (abs_le.mp hxT.2.2).2
      linarith
    · have hSub : convexHull ℝ {x : R3 | x ∈ pts.map (zipperQScaleToR3 (scale : ℝ))} ⊆
          {x : R3 | x 2 < -(1 / 16 : ℝ)} := by
        refine convexHull_min ?_ ?_
        · rintro x hx
          rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
          have hpz : p.2.2 < -(scale / 16) := of_decide_eq_true (List.all_eq_true.mp hB2 p hp)
          change (zipperQScaleToR3 (scale : ℝ) p) 2 < -(1 / 16 : ℝ)
          simp only [zipperQScaleToR3, hMkR3_2, ← hZlim, ← neg_div]
          exact div_lt_div_of_pos_right (by exact_mod_cast hpz) hScale
        · intro x hx y hy a b ha hb hab
          change (a • x + b • y) 2 < -(1 / 16 : ℝ)
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have hx' : x.ofLp 2 < -(1 / 16 : ℝ) := hx
          have hy' : y.ofLp 2 < -(1 / 16 : ℝ) := hy
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · have hb1 : b = 1 := by linarith
            subst hb1; linarith
          · have := mul_lt_mul_of_pos_left hx' ha_pos
            have := mul_le_mul_of_nonneg_left hy'.le hb
            linarith [show a * (-(1 / 16 : ℝ)) + b * (-(1 / 16 : ℝ)) = (a + b) * (-(1 / 16 : ℝ)) by ring,
              congrArg (· * (-(1 / 16 : ℝ))) hab]
      refine Set.disjoint_left.mpr (fun x hxC hxT => ?_)
      have h1 : x 2 < -(1 / 16 : ℝ) := hSub hxC
      have h2 : -(1 / 16 : ℝ) ≤ x 2 := (abs_le.mp hxT.2.2).1
      linarith
    · have hSub : convexHull ℝ {x : R3 | x ∈ pts.map (zipperQScaleToR3 (scale : ℝ))} ⊆
          {x : R3 | (x 0) ^ 2 + (x 1) ^ 2 < (7 / 8 : ℝ) ^ 2} := by
        refine convexHull_min ?_ ?_
        · rintro x hx
          rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
          have hpr : p.1 * p.1 + p.2.1 * p.2.1 < ((7 * scale) / 8) * ((7 * scale) / 8) :=
            of_decide_eq_true (List.all_eq_true.mp hB3 p hp)
          change (zipperQScaleToR3 (scale : ℝ) p 0) ^ 2 +
            (zipperQScaleToR3 (scale : ℝ) p 1) ^ 2 < (7 / 8 : ℝ) ^ 2
          simp only [zipperQScaleToR3, hMkR3_0, hMkR3_1, ← hRin]
          have hpr_r : (p.1 : ℝ) * (p.1 : ℝ) + (p.2.1 : ℝ) * (p.2.1 : ℝ) <
              (((7 * scale) / 8 : ℤ) : ℝ) * (((7 * scale) / 8 : ℤ) : ℝ) := by
            exact_mod_cast hpr
          have hdiv := div_lt_div_of_pos_right hpr_r (pow_pos hScale 2)
          linarith [show ((p.1 : ℝ) / (scale : ℝ)) ^ 2 + ((p.2.1 : ℝ) / (scale : ℝ)) ^ 2 =
            ((p.1 : ℝ) * (p.1 : ℝ) + (p.2.1 : ℝ) * (p.2.1 : ℝ)) / (scale : ℝ) ^ 2 by ring,
            show ((((7 * scale) / 8 : ℤ) : ℝ) / (scale : ℝ)) ^ 2 =
            ((((7 * scale) / 8 : ℤ) : ℝ) * (((7 * scale) / 8 : ℤ) : ℝ)) / (scale : ℝ) ^ 2 by ring]
        · intro x hx y hy a b ha hb hab
          change ((a • x + b • y) 0) ^ 2 + ((a • x + b • y) 1) ^ 2 < (7 / 8 : ℝ) ^ 2
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have hx' : (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 < (7 / 8 : ℝ) ^ 2 := hx
          have hy' : (y.ofLp 0) ^ 2 + (y.ofLp 1) ^ 2 < (7 / 8 : ℝ) ^ 2 := hy
          have hPolyId : ∀ (u0 u1 v0 v1 : ℝ),
              (a * u0 + b * v0) ^ 2 + (a * u1 + b * v1) ^ 2 =
                a * (u0 ^ 2 + u1 ^ 2) + b * (v0 ^ 2 + v1 ^ 2) -
                a * b * ((u0 - v0) ^ 2 + (u1 - v1) ^ 2) := by
            intro u0 u1 v0 v1
            calc (a * u0 + b * v0) ^ 2 + (a * u1 + b * v1) ^ 2
                = (a + b) * (a * (u0 ^ 2 + u1 ^ 2) + b * (v0 ^ 2 + v1 ^ 2)) -
                  a * b * ((u0 - v0) ^ 2 + (u1 - v1) ^ 2) := by ring
              _ = a * (u0 ^ 2 + u1 ^ 2) + b * (v0 ^ 2 + v1 ^ 2) -
                  a * b * ((u0 - v0) ^ 2 + (u1 - v1) ^ 2) := by rw [hab, one_mul]
          rw [hPolyId]
          have hNonneg : 0 ≤ a * b * ((x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2) := by positivity
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · have hb1 : b = 1 := by linarith
            subst hb1; linarith
          · have := mul_lt_mul_of_pos_left hx' ha_pos
            have := mul_le_mul_of_nonneg_left hy'.le hb
            linarith [show a * (7 / 8 : ℝ) ^ 2 + b * (7 / 8 : ℝ) ^ 2 = (a + b) * (7 / 8 : ℝ) ^ 2 by ring,
              congrArg (· * (7 / 8 : ℝ) ^ 2) hab]
      refine Set.disjoint_left.mpr (fun x hxC hxT => ?_)
      have h1 : (x 0) ^ 2 + (x 1) ^ 2 < (7 / 8 : ℝ) ^ 2 := hSub hxC
      have h2 : (7 / 8 : ℝ) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2 := hxT.1
      linarith
    · rcases List.any_eq_true.mp hAv with ⟨⟨nx, ny⟩, _, hCand⟩
      have hCand' := hAnd hCand
      have hNpos_z : 0 < nx * nx + ny * ny := by
        have hne : ¬ (nx = 0 ∧ ny = 0) := by
          intro h0
          rcases h0 with ⟨rfl, rfl⟩
          have h1 := hCand'.1
          simp at h1
        rcases ne_or_eq nx 0 with hnx | rfl
        · have : 0 < nx * nx := mul_self_pos.mpr hnx
          have : 0 ≤ ny * ny := mul_self_nonneg ny
          omega
        · have hny : ny ≠ 0 := fun h => hne ⟨rfl, h⟩
          have : 0 < ny * ny := mul_self_pos.mpr hny
          omega
      let N2 : ℝ := (nx : ℝ) ^ 2 + (ny : ℝ) ^ 2
      have hN2_pos : 0 < N2 := by
        have : (0 : ℝ) < ((nx * nx + ny * ny : ℤ) : ℝ) := by exact_mod_cast hNpos_z
        dsimp only [N2]; linarith [show ((nx * nx + ny * ny : ℤ) : ℝ) = (nx : ℝ) ^ 2 + (ny : ℝ) ^ 2 by push_cast; ring]
      let psi (x : R3) : ℝ := (nx : ℝ) * x 0 + (ny : ℝ) * x 1
      have hSub : convexHull ℝ {x : R3 | x ∈ pts.map (zipperQScaleToR3 (scale : ℝ))} ⊆
          {x : R3 | 0 < psi x ∧ (9 / 8 : ℝ) ^ 2 * N2 < (psi x) ^ 2} := by
        refine convexHull_min ?_ ?_
        · rintro x hx
          rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
          have hpAll := hAnd (List.all_eq_true.mp hCand'.2 p hp)
          have hd_pos : 0 < nx * p.1 + ny * p.2.1 := of_decide_eq_true hpAll.1
          have hd_sq : (((9 * scale) / 8) * ((9 * scale) / 8)) * (nx * nx + ny * ny) <
              (nx * p.1 + ny * p.2.1) * (nx * p.1 + ny * p.2.1) := of_decide_eq_true hpAll.2
          have hpsi_eq : psi (zipperQScaleToR3 (scale : ℝ) p) =
              ((nx * p.1 + ny * p.2.1 : ℤ) : ℝ) / (scale : ℝ) := by
            simp only [psi, zipperQScaleToR3, hMkR3_0, hMkR3_1]
            push_cast; ring
          refine ⟨?_, ?_⟩
          · change 0 < psi (zipperQScaleToR3 (scale : ℝ) p)
            rw [hpsi_eq]
            exact div_pos (by exact_mod_cast hd_pos) hScale
          · change (9 / 8 : ℝ) ^ 2 * N2 < (psi (zipperQScaleToR3 (scale : ℝ) p)) ^ 2
            rw [hpsi_eq, ← hRout]
            have hd_sq_r : ((((9 * scale) / 8 : ℤ) : ℝ) ^ 2 * N2) <
                ((nx * p.1 + ny * p.2.1 : ℤ) : ℝ) ^ 2 := by
              have hcast : (((((9 * scale) / 8) * ((9 * scale) / 8)) * (nx * nx + ny * ny) : ℤ) : ℝ) <
                  (((nx * p.1 + ny * p.2.1) * (nx * p.1 + ny * p.2.1) : ℤ) : ℝ) := by
                exact_mod_cast hd_sq
              dsimp only [N2]
              linarith [show (((((9 * scale) / 8) * ((9 * scale) / 8)) * (nx * nx + ny * ny) : ℤ) : ℝ) =
                (((9 * scale) / 8 : ℤ) : ℝ) ^ 2 * ((nx : ℝ) ^ 2 + (ny : ℝ) ^ 2) by push_cast; ring,
                show (((nx * p.1 + ny * p.2.1) * (nx * p.1 + ny * p.2.1) : ℤ) : ℝ) =
                ((nx * p.1 + ny * p.2.1 : ℤ) : ℝ) ^ 2 by push_cast; ring]
            have hdiv := div_lt_div_of_pos_right hd_sq_r (pow_pos hScale 2)
            linarith [show ((((9 * scale) / 8 : ℤ) : ℝ) ^ 2 * N2) / (scale : ℝ) ^ 2 =
              ((((9 * scale) / 8 : ℤ) : ℝ) / (scale : ℝ)) ^ 2 * N2 by ring,
              show ((nx * p.1 + ny * p.2.1 : ℤ) : ℝ) ^ 2 / (scale : ℝ) ^ 2 =
              (((nx * p.1 + ny * p.2.1 : ℤ) : ℝ) / (scale : ℝ)) ^ 2 by ring]
        · intro x hx y hy a b ha hb hab
          have hx1 : 0 < psi x := hx.1
          have hx2 : (9 / 8 : ℝ) ^ 2 * N2 < (psi x) ^ 2 := hx.2
          have hy1 : 0 < psi y := hy.1
          have hy2 : (9 / 8 : ℝ) ^ 2 * N2 < (psi y) ^ 2 := hy.2
          have hpsi_lin : psi (a • x + b • y) = a * psi x + b * psi y := by
            simp only [psi, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          have hpos_comb : 0 < a * psi x + b * psi y := by
            rcases eq_or_lt_of_le ha with rfl | ha_pos
            · have hb1 : b = 1 := by linarith
              subst hb1; linarith
            · have := mul_pos ha_pos hx1
              have := mul_nonneg hb hy1.le
              linarith
          refine ⟨?_, ?_⟩
          · change 0 < psi (a • x + b • y)
            rwa [hpsi_lin]
          · change (9 / 8 : ℝ) ^ 2 * N2 < (psi (a • x + b • y)) ^ 2
            rw [hpsi_lin]
            rcases le_total (psi x) (psi y) with hxy | hyx
            · have hge : psi x ≤ a * psi x + b * psi y := by
                have := mul_le_mul_of_nonneg_left hxy hb
                linarith [show a * psi x + b * psi x = (a + b) * psi x by ring,
                  congrArg (· * psi x) hab]
              have hsq : (psi x) ^ 2 ≤ (a * psi x + b * psi y) ^ 2 := by
                nlinarith [hx1]
              linarith
            · have hge : psi y ≤ a * psi x + b * psi y := by
                have := mul_le_mul_of_nonneg_left hyx ha
                linarith [show a * psi y + b * psi y = (a + b) * psi y by ring,
                  congrArg (· * psi y) hab]
              have hsq : (psi y) ^ 2 ≤ (a * psi x + b * psi y) ^ 2 := by
                nlinarith [hy1]
              linarith
      refine Set.disjoint_left.mpr (fun x hxC hxT => ?_)
      have hxH : (9 / 8 : ℝ) ^ 2 * N2 < (psi x) ^ 2 := (hSub hxC).2
      have hxT2 : (x 0) ^ 2 + (x 1) ^ 2 ≤ (9 / 8 : ℝ) ^ 2 := hxT.2.1
      have hLag : N2 * ((x 0) ^ 2 + (x 1) ^ 2) =
          (psi x) ^ 2 + ((nx : ℝ) * x 1 - (ny : ℝ) * x 0) ^ 2 := by
        dsimp only [N2, psi]; ring
      have hNonneg : 0 ≤ ((nx : ℝ) * x 1 - (ny : ℝ) * x 0) ^ 2 := sq_nonneg _
      have hle := mul_le_mul_of_nonneg_left hxT2 hN2_pos.le
      linarith
  have hQ256Eq : q256ToR3 = zipperQScaleToR3 256 := rfl
  have hGetD_lt : ∀ {α : Type} (L : List α) (i : ℕ) (d : α) (hi : i < L.length),
      L.getD i d = L[i]'hi := by
    intro α L i d hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have hSegSimpleSound : ∀ (V : List ZipperZPt3),
      zipperCheckSegmentSimpleZ V = true → SegmentSimple (V.map q256ToR3) := by
    intro V hChk
    unfold zipperCheckSegmentSimpleZ at hChk
    have hChk' := hAnd hChk
    have hn : 3 ≤ V.length := of_decide_eq_true hChk'.1
    have hAll := List.all_eq_true.mp hChk'.2
    let VR := V.map q256ToR3
    have hLen : VR.length = V.length := List.length_map _
    refine ⟨by simp only [List.length_map]; exact hn, ?_, ?_, ?_⟩
    · intro i
      have hi : i.val < V.length := by have := i.isLt; simp only [List.length_map] at this; exact this
      have hi1 : (i.val + 1) % V.length < V.length := Nat.mod_lt _ (by omega)
      have hRow := hAnd (hAnd (hAll i.val (List.mem_range.mpr hi))).1
      have hNeZ : V[i.val]'hi ≠ V[(i.val + 1) % V.length]'hi1 := by
        intro hEq
        have h1 := hRow.1
        rw [hGetD_lt V i.val (0, 0, 0) hi, hGetD_lt V ((i.val + 1) % V.length) (0, 0, 0) hi1, hEq] at h1
        simp at h1
      intro hEqR
      simp only [List.length_map, List.getElem_map] at hEqR
      apply hNeZ
      have h0 := congrArg (fun x : R3 => x 0) hEqR
      have h1 := congrArg (fun x : R3 => x 1) hEqR
      have h2 := congrArg (fun x : R3 => x 2) hEqR
      simp only [q256ToR3, hMkR3_0, hMkR3_1, hMkR3_2] at h0 h1 h2
      have hx : (V[i.val]'hi).1 = (V[(i.val + 1) % V.length]'hi1).1 := by
        exact_mod_cast (by linarith : ((V[i.val]'hi).1 : ℝ) = ((V[(i.val + 1) % V.length]'hi1).1 : ℝ))
      have hy : (V[i.val]'hi).2.1 = (V[(i.val + 1) % V.length]'hi1).2.1 := by
        exact_mod_cast (by linarith : ((V[i.val]'hi).2.1 : ℝ) = ((V[(i.val + 1) % V.length]'hi1).2.1 : ℝ))
      have hz : (V[i.val]'hi).2.2 = (V[(i.val + 1) % V.length]'hi1).2.2 := by
        exact_mod_cast (by linarith : ((V[i.val]'hi).2.2 : ℝ) = ((V[(i.val + 1) % V.length]'hi1).2.2 : ℝ))
      exact Prod.ext hx (Prod.ext hy hz)
    · intro i
      have hi : i.val < V.length := by have := i.isLt; simp only [List.length_map] at this; exact this
      have hi1 : (i.val + 1) % V.length < V.length := Nat.mod_lt _ (by omega)
      have hi2 : (i.val + 2) % V.length < V.length := Nat.mod_lt _ (by omega)
      have hRow := hAnd (hAnd (hAll i.val (List.mem_range.mpr hi))).1
      have hAdjZ := hRow.2
      rw [hGetD_lt V i.val (0, 0, 0) hi,
          hGetD_lt V ((i.val + 1) % V.length) (0, 0, 0) hi1,
          hGetD_lt V ((i.val + 2) % V.length) (0, 0, 0) hi2] at hAdjZ
      have hRes := hAdjSegSound 256 (by norm_num) (V[i.val]'hi)
        (V[(i.val + 1) % V.length]'hi1) (V[(i.val + 2) % V.length]'hi2) hAdjZ
      simpa only [VR, List.length_map, List.getElem_map, hQ256Eq] using hRes
    · intro i j hij hij1 hji1
      have hSymPair : ∀ (a b : ℕ) (ha : a < V.length) (hb : b < V.length),
          a < b → (a + 1) % V.length ≠ b → (b + 1) % V.length ≠ a →
          Disjoint
            (segment ℝ (VR[a]'(by omega)) (VR[(a + 1) % VR.length]'(Nat.mod_lt _ (by omega))))
            (segment ℝ (VR[b]'(by omega)) (VR[(b + 1) % VR.length]'(Nat.mod_lt _ (by omega)))) := by
        intro a b ha hb hab hab1 hba1
        have hRow2 := List.all_eq_true.mp
          (hAnd (hAll a (List.mem_range.mpr ha))).2 b (List.mem_range.mpr hb)
        dsimp only at hRow2
        have hNotLt : ¬ (b < a + 2) := by
          intro hlt
          apply hab1
          rw [Nat.mod_eq_of_lt (show a + 1 < V.length by omega)]
          omega
        have hNotWrap : ¬ (a = 0 ∧ b = V.length - 1) := by
          rintro ⟨rfl, rfl⟩
          apply hba1
          rw [show V.length - 1 + 1 = V.length by omega, Nat.mod_self]
        have hCondFalse : (decide (b < a + 2) || (decide (a = 0) && decide (b = V.length - 1))) = false := by
          rw [decide_eq_false hNotLt, Bool.false_or]
          by_cases ha0 : a = 0
          · rw [decide_eq_true ha0, Bool.true_and]
            exact decide_eq_false (fun hb_eq => hNotWrap ⟨ha0, hb_eq⟩)
          · rw [decide_eq_false ha0, Bool.false_and]
        rw [hCondFalse] at hRow2
        simp only [Bool.false_eq_true, ↓reduceIte] at hRow2
        have ha1 : (a + 1) % V.length < V.length := Nat.mod_lt _ (by omega)
        have hb1 : (b + 1) % V.length < V.length := Nat.mod_lt _ (by omega)
        rw [hGetD_lt V a (0, 0, 0) ha, hGetD_lt V ((a + 1) % V.length) (0, 0, 0) ha1,
            hGetD_lt V b (0, 0, 0) hb, hGetD_lt V ((b + 1) % V.length) (0, 0, 0) hb1] at hRow2
        have hD := hPolySepSound 256 (by norm_num)
          [V[a]'ha, V[(a + 1) % V.length]'ha1] [V[b]'hb, V[(b + 1) % V.length]'hb1] hRow2
        rw [hHullPairMap, hHullPairMap] at hD
        simpa only [VR, List.length_map, List.getElem_map, hQ256Eq] using hD
      have hij1' : (i.val + 1) % V.length ≠ j.val := by simpa only [List.length_map] using hij1
      have hji1' : (j.val + 1) % V.length ≠ i.val := by simpa only [List.length_map] using hji1
      have hi_lt : i.val < V.length := by have := i.isLt; simp only [List.length_map] at this; exact this
      have hj_lt : j.val < V.length := by have := j.isLt; simp only [List.length_map] at this; exact this
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hSymPair i.val j.val hi_lt hj_lt hlt hij1' hji1'
      · exact (hSymPair j.val i.val hj_lt hi_lt hgt hji1' hij1').symm
  have hPolyAvoidSound : ∀ (V : List ZipperZPt3),
      zipperCheckPolyAvoidsTorusQ256 V = true →
      Disjoint (plPolyImage (V.map q256ToR3)) rbgTorus3 := by
    intro V hChk
    unfold zipperCheckPolyAvoidsTorusQ256 at hChk
    have hChk' := hAnd hChk
    have hn : 3 ≤ V.length := of_decide_eq_true hChk'.1
    have hAll := List.all_eq_true.mp hChk'.2
    let VR := V.map q256ToR3
    have hLen : VR.length = V.length := List.length_map _
    rw [(hClause1 VR (by omega)).1]
    refine Set.disjoint_iUnion_left.mpr (fun i => ?_)
    have hi : i.val < V.length := by have := i.isLt; simp only [VR, List.length_map] at this; exact this
    have hi1 : (i.val + 1) % V.length < V.length := Nat.mod_lt _ (by omega)
    have hRow := hAll i.val (List.mem_range.mpr hi)
    rw [hGetD_lt V i.val (0, 0, 0) hi, hGetD_lt V ((i.val + 1) % V.length) (0, 0, 0) hi1] at hRow
    have hD := hAvoidTorusSound 256 (Or.inl rfl) [V[i.val]'hi, V[(i.val + 1) % V.length]'hi1] hRow
    rw [hHullPairMap, show ((256 : ℤ) : ℝ) = 256 by norm_num] at hD
    simpa only [VR, List.length_map, List.getElem_map, hQ256Eq] using hD
  have hPolysDisjSound : ∀ (V W : List ZipperZPt3),
      3 ≤ V.length → 3 ≤ W.length → zipperCheckPolysDisjointZ V W = true →
      Disjoint (plPolyImage (V.map q256ToR3)) (plPolyImage (W.map q256ToR3)) := by
    intro V W hV hW hChk
    unfold zipperCheckPolysDisjointZ at hChk
    have hAll := List.all_eq_true.mp hChk
    let VR := V.map q256ToR3
    let WR := W.map q256ToR3
    have hLenV : VR.length = V.length := List.length_map _
    have hLenW : WR.length = W.length := List.length_map _
    rw [(hClause1 VR (by omega)).1, (hClause1 WR (by omega)).1]
    refine Set.disjoint_iUnion_left.mpr (fun i => Set.disjoint_iUnion_right.mpr (fun j => ?_))
    have hi : i.val < V.length := by have := i.isLt; simp only [VR, List.length_map] at this; exact this
    have hi1 : (i.val + 1) % V.length < V.length := Nat.mod_lt _ (by omega)
    have hj : j.val < W.length := by have := j.isLt; simp only [WR, List.length_map] at this; exact this
    have hj1 : (j.val + 1) % W.length < W.length := Nat.mod_lt _ (by omega)
    have hRow := List.all_eq_true.mp (hAll i.val (List.mem_range.mpr hi)) j.val (List.mem_range.mpr hj)
    dsimp only at hRow
    rw [hGetD_lt V i.val (0, 0, 0) hi, hGetD_lt V ((i.val + 1) % V.length) (0, 0, 0) hi1,
        hGetD_lt W j.val (0, 0, 0) hj, hGetD_lt W ((j.val + 1) % W.length) (0, 0, 0) hj1] at hRow
    have hD := hPolySepSound 256 (by norm_num)
      [V[i.val]'hi, V[(i.val + 1) % V.length]'hi1] [W[j.val]'hj, W[(j.val + 1) % W.length]'hj1] hRow
    rw [hHullPairMap, hHullPairMap] at hD
    simpa only [VR, WR, List.length_map, List.getElem_map, hQ256Eq] using hD
  have hCornerTri20 : ∀ (V : List ZipperZPt3) (m_step : ℤ),
      3 ≤ V.length → 0 < m_step → m_step ≤ 1024 →
      let VR := V.map q256ToR3
      let ε : ℝ := (m_step : ℝ) / 4096
      ∀ k : Fin VR.length,
        cornerTri VR ε k =
          convexHull ℝ {x : R3 | x ∈ (zipperCornerTriFromQ256 V m_step k.val).map (zipperQScaleToR3 1048576)} := by
    intro V m_step hV hm_pos hm_le VR ε k
    have hLen : VR.length = V.length := List.length_map _
    have hk : k.val < V.length := by omega
    have hkp : (k.val + V.length - 1) % V.length < V.length := Nat.mod_lt _ (by omega)
    have hkn : (k.val + 1) % V.length < V.length := Nat.mod_lt _ (by omega)
    have hε_pos : 0 < ε := div_pos (by exact_mod_cast hm_pos) (by norm_num)
    have hε_le : ε ≤ 1 / 4 := by
      dsimp only [ε]
      have : (m_step : ℝ) ≤ 1024 := by exact_mod_cast hm_le
      linarith
    have hPlus : plCurve VR ((k.val : ℝ) + ε) =
        zipperQScaleToR3 1048576
          (4096 * (V[k.val]'hk).1 + m_step * ((V[(k.val + 1) % V.length]'hkn).1 - (V[k.val]'hk).1),
           4096 * (V[k.val]'hk).2.1 + m_step * ((V[(k.val + 1) % V.length]'hkn).2.1 - (V[k.val]'hk).2.1),
           4096 * (V[k.val]'hk).2.2 + m_step * ((V[(k.val + 1) % V.length]'hkn).2.2 - (V[k.val]'hk).2.2)) := by
      let t := (k.val : ℝ) + ε
      have ht0 : 0 ≤ t := by dsimp only [t]; positivity
      have htn : t < (VR.length : ℝ) := by
        have hk1 : (k.val : ℝ) + 1 ≤ (VR.length : ℝ) := by exact_mod_cast k.isLt
        dsimp only [t]; linarith
      have hfl : Int.floor t = (k.val : ℤ) := by
        rw [Int.floor_eq_iff]; push_cast
        exact ⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith⟩
      obtain ⟨hk_fl, _, _, hEqC⟩ := hPlCurveIco VR (by omega) t ht0 htn
      rw [hEqC]
      have htoNat : (Int.floor t).toNat = k.val := by rw [hfl]; simp
      have hsub : t - ((Int.floor t).toNat : ℝ) = ε := by rw [htoNat]; dsimp only [t]; ring
      have hv1 : VR[(Int.floor t).toNat]'hk_fl = VR[k.val]'k.isLt := hElemIdx VR _ _ _ _ htoNat
      have hv2 : VR[((Int.floor t).toNat + 1) % VR.length]'(Nat.mod_lt _ (by omega)) =
          VR[(k.val + 1) % VR.length]'(Nat.mod_lt _ (by omega)) :=
        hElemIdx VR _ _ _ _ (by rw [htoNat])
      rw [hsub, hv1, hv2]
      simp only [VR, List.getElem_map, List.length_map]
      apply hR3_ext <;>
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, q256ToR3, zipperQScaleToR3,
          hMkR3_0, hMkR3_1, hMkR3_2] <;>
        dsimp only [ε] <;> push_cast <;> ring
    have hMinus : plCurve VR ((k.val : ℝ) - ε) =
        zipperQScaleToR3 1048576
          (4096 * (V[k.val]'hk).1 - m_step * ((V[k.val]'hk).1 - (V[(k.val + V.length - 1) % V.length]'hkp).1),
           4096 * (V[k.val]'hk).2.1 - m_step * ((V[k.val]'hk).2.1 - (V[(k.val + V.length - 1) % V.length]'hkp).2.1),
           4096 * (V[k.val]'hk).2.2 - m_step * ((V[k.val]'hk).2.2 - (V[(k.val + V.length - 1) % V.length]'hkp).2.2)) := by
      by_cases hk0 : k.val = 0
      · have hne : VR.length ≠ 0 := by omega
        have hn_pos : (0 : ℝ) < (VR.length : ℝ) := by exact_mod_cast (show 0 < VR.length by omega)
        have hfl_div : Int.floor (((k.val : ℝ) - ε) / (VR.length : ℝ)) = -1 := by
          rw [hk0, Int.floor_eq_iff]
          simp only [Nat.cast_zero, zero_sub, Int.cast_neg, Int.cast_one, neg_add_cancel]
          refine ⟨?_, ?_⟩
          · rw [neg_div, neg_le_neg_iff]
            exact div_le_one_of_le₀ (by linarith [show (3 : ℝ) ≤ (VR.length : ℝ) by exact_mod_cast (show 3 ≤ VR.length by omega)]) hn_pos.le
          · exact div_neg_of_neg_of_pos (by linarith) hn_pos
        let s0 : ℝ := (k.val : ℝ) - ε - (VR.length : ℝ) * (Int.floor (((k.val : ℝ) - ε) / (VR.length : ℝ)) : ℝ)
        let idx0 : ℕ := (Int.floor s0).toNat
        have hs_eq : s0 = ((V.length - 1 : ℕ) : ℝ) + (1 - ε) := by
          dsimp only [s0]
          rw [hfl_div, hk0, hLen, Nat.cast_sub (by omega : 1 ≤ V.length)]
          push_cast; ring
        have hfl_s : Int.floor s0 = ((V.length - 1 : ℕ) : ℤ) := by
          rw [hs_eq, Int.floor_eq_iff]; push_cast
          exact ⟨by linarith, by linarith⟩
        have hidx0 : idx0 = V.length - 1 := by
          dsimp only [idx0]; rw [hfl_s]; simp
        have hα0_eq : s0 - (idx0 : ℝ) = 1 - ε := by
          rw [hs_eq, hidx0]; ring
        have hCurve0 : plCurve VR ((k.val : ℝ) - ε) =
            (1 - (s0 - (idx0 : ℝ))) • VR[idx0 % VR.length]'(Nat.mod_lt _ (by omega)) +
              (s0 - (idx0 : ℝ)) • VR[(idx0 + 1) % VR.length]'(Nat.mod_lt _ (by omega)) := by
          unfold plCurve
          rw [dif_neg hne]
        rw [hCurve0]
        have hv1 : VR[idx0 % VR.length]'(Nat.mod_lt _ (by omega)) =
            VR[(k.val + VR.length - 1) % VR.length]'(Nat.mod_lt _ (by omega)) := by
          apply hElemIdx VR
          rw [hidx0, hk0, zero_add, hLen]
        have hv2 : VR[(idx0 + 1) % VR.length]'(Nat.mod_lt _ (by omega)) = VR[k.val]'k.isLt := by
          apply hElemIdx VR
          rw [hidx0, hk0, hLen, show V.length - 1 + 1 = V.length by omega, Nat.mod_self]
        rw [hα0_eq, hv1, hv2]
        simp only [VR, List.getElem_map, List.length_map]
        apply hR3_ext <;>
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, q256ToR3, zipperQScaleToR3,
            hMkR3_0, hMkR3_1, hMkR3_2] <;>
          dsimp only [ε] <;> push_cast <;> ring
      · let t := (k.val : ℝ) - ε
        have ht0 : 0 ≤ t := by
          have hk1 : (1 : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hk0)
          dsimp only [t]; linarith
        have htn : t < (VR.length : ℝ) := by
          have hkl : (k.val : ℝ) < (VR.length : ℝ) := by exact_mod_cast k.isLt
          dsimp only [t]; linarith
        have hfl : Int.floor t = ((k.val - 1 : ℕ) : ℤ) := by
          rw [Int.floor_eq_iff, Nat.cast_sub (Nat.pos_of_ne_zero hk0)]
          push_cast
          exact ⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith⟩
        obtain ⟨hk_fl, _, _, hEqC⟩ := hPlCurveIco VR (by omega) t ht0 htn
        rw [hEqC]
        have htoNat : (Int.floor t).toNat = k.val - 1 := by rw [hfl]; simp
        have hsub : t - ((Int.floor t).toNat : ℝ) = 1 - ε := by
          rw [htoNat, Nat.cast_sub (Nat.pos_of_ne_zero hk0)]
          dsimp only [t]; ring
        have hkp_eq : k.val - 1 = (k.val + VR.length - 1) % VR.length := by
          have hadd : k.val + VR.length - 1 = (k.val - 1) + VR.length := by omega
          rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hv1 : VR[(Int.floor t).toNat]'hk_fl =
            VR[(k.val + VR.length - 1) % VR.length]'(Nat.mod_lt _ (by omega)) :=
          hElemIdx VR _ _ _ _ (by rw [htoNat, hkp_eq])
        have hv2 : VR[((Int.floor t).toNat + 1) % VR.length]'(Nat.mod_lt _ (by omega)) =
            VR[k.val]'k.isLt := by
          apply hElemIdx VR
          rw [htoNat, show k.val - 1 + 1 = k.val by omega, Nat.mod_eq_of_lt k.isLt]
        rw [hsub, hv1, hv2]
        simp only [VR, List.getElem_map, List.length_map]
        apply hR3_ext <;>
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, q256ToR3, zipperQScaleToR3,
            hMkR3_0, hMkR3_1, hMkR3_2] <;>
          dsimp only [ε] <;> push_cast <;> ring
    have hCenter : VR[k.val]'k.isLt =
        zipperQScaleToR3 1048576
          (4096 * (V[k.val]'hk).1, 4096 * (V[k.val]'hk).2.1, 4096 * (V[k.val]'hk).2.2) := by
      simp only [VR, List.getElem_map]
      apply hR3_ext <;> simp only [q256ToR3, zipperQScaleToR3, hMkR3_0, hMkR3_1, hMkR3_2] <;>
        push_cast <;> ring
    unfold cornerTri zipperCornerTriFromQ256
    dsimp only
    rw [hGetD_lt V ((k.val + V.length - 1) % V.length) (0, 0, 0) hkp,
        hGetD_lt V k.val (0, 0, 0) hk,
        hGetD_lt V ((k.val + 1) % V.length) (0, 0, 0) hkn,
        hHullTriMap, hMinus, hCenter, hPlus]
  have hTruncSeg20 : ∀ (V : List ZipperZPt3) (m_step : ℤ),
      3 ≤ V.length → 0 < m_step → m_step ≤ 1024 →
      let VR := V.map q256ToR3
      let ε : ℝ := (m_step : ℝ) / 4096
      ∀ j : Fin VR.length,
        truncSeg VR ε j =
          convexHull ℝ {x : R3 | x ∈ (zipperTruncSegFromQ256 V m_step j.val).map (zipperQScaleToR3 1048576)} := by
    intro V m_step hV hm_pos hm_le VR ε j
    have hLen : VR.length = V.length := List.length_map _
    have hj : j.val < V.length := by omega
    have hjn : (j.val + 1) % V.length < V.length := Nat.mod_lt _ (by omega)
    have hε_pos : 0 < ε := div_pos (by exact_mod_cast hm_pos) (by norm_num)
    have hε_le : ε ≤ 1 / 4 := by
      dsimp only [ε]
      have : (m_step : ℝ) ≤ 1024 := by exact_mod_cast hm_le
      linarith
    have hP1 : plCurve VR ((j.val : ℝ) + ε) =
        zipperQScaleToR3 1048576
          (4096 * (V[j.val]'hj).1 + m_step * ((V[(j.val + 1) % V.length]'hjn).1 - (V[j.val]'hj).1),
           4096 * (V[j.val]'hj).2.1 + m_step * ((V[(j.val + 1) % V.length]'hjn).2.1 - (V[j.val]'hj).2.1),
           4096 * (V[j.val]'hj).2.2 + m_step * ((V[(j.val + 1) % V.length]'hjn).2.2 - (V[j.val]'hj).2.2)) := by
      let t := (j.val : ℝ) + ε
      have ht0 : 0 ≤ t := by dsimp only [t]; positivity
      have htn : t < (VR.length : ℝ) := by
        have hj1 : (j.val : ℝ) + 1 ≤ (VR.length : ℝ) := by exact_mod_cast j.isLt
        dsimp only [t]; linarith
      have hfl : Int.floor t = (j.val : ℤ) := by
        rw [Int.floor_eq_iff]; push_cast
        exact ⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith⟩
      obtain ⟨hj_fl, _, _, hEqC⟩ := hPlCurveIco VR (by omega) t ht0 htn
      rw [hEqC]
      have htoNat : (Int.floor t).toNat = j.val := by rw [hfl]; simp
      have hsub : t - ((Int.floor t).toNat : ℝ) = ε := by rw [htoNat]; dsimp only [t]; ring
      have hv1 : VR[(Int.floor t).toNat]'hj_fl = VR[j.val]'j.isLt := hElemIdx VR _ _ _ _ htoNat
      have hv2 : VR[((Int.floor t).toNat + 1) % VR.length]'(Nat.mod_lt _ (by omega)) =
          VR[(j.val + 1) % VR.length]'(Nat.mod_lt _ (by omega)) :=
        hElemIdx VR _ _ _ _ (by rw [htoNat])
      rw [hsub, hv1, hv2]
      simp only [VR, List.getElem_map, List.length_map]
      apply hR3_ext <;>
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, q256ToR3, zipperQScaleToR3,
          hMkR3_0, hMkR3_1, hMkR3_2] <;>
        dsimp only [ε] <;> push_cast <;> ring
    have hP2 : plCurve VR ((j.val : ℝ) + 1 - ε) =
        zipperQScaleToR3 1048576
          (4096 * (V[(j.val + 1) % V.length]'hjn).1 - m_step * ((V[(j.val + 1) % V.length]'hjn).1 - (V[j.val]'hj).1),
           4096 * (V[(j.val + 1) % V.length]'hjn).2.1 - m_step * ((V[(j.val + 1) % V.length]'hjn).2.1 - (V[j.val]'hj).2.1),
           4096 * (V[(j.val + 1) % V.length]'hjn).2.2 - m_step * ((V[(j.val + 1) % V.length]'hjn).2.2 - (V[j.val]'hj).2.2)) := by
      let t := (j.val : ℝ) + 1 - ε
      have ht0 : 0 ≤ t := by dsimp only [t]; linarith [show (0 : ℝ) ≤ (j.val : ℝ) by positivity]
      have htn : t < (VR.length : ℝ) := by
        have hj1 : (j.val : ℝ) + 1 ≤ (VR.length : ℝ) := by exact_mod_cast j.isLt
        dsimp only [t]; linarith
      have hfl : Int.floor t = (j.val : ℤ) := by
        rw [Int.floor_eq_iff]; push_cast
        exact ⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith⟩
      obtain ⟨hj_fl, _, _, hEqC⟩ := hPlCurveIco VR (by omega) t ht0 htn
      rw [hEqC]
      have htoNat : (Int.floor t).toNat = j.val := by rw [hfl]; simp
      have hsub : t - ((Int.floor t).toNat : ℝ) = 1 - ε := by rw [htoNat]; dsimp only [t]; ring
      have hv1 : VR[(Int.floor t).toNat]'hj_fl = VR[j.val]'j.isLt := hElemIdx VR _ _ _ _ htoNat
      have hv2 : VR[((Int.floor t).toNat + 1) % VR.length]'(Nat.mod_lt _ (by omega)) =
          VR[(j.val + 1) % VR.length]'(Nat.mod_lt _ (by omega)) :=
        hElemIdx VR _ _ _ _ (by rw [htoNat])
      rw [hsub, hv1, hv2]
      simp only [VR, List.getElem_map, List.length_map]
      apply hR3_ext <;>
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, q256ToR3, zipperQScaleToR3,
          hMkR3_0, hMkR3_1, hMkR3_2] <;>
        dsimp only [ε] <;> push_cast <;> ring
    unfold truncSeg zipperTruncSegFromQ256
    dsimp only
    rw [hGetD_lt V j.val (0, 0, 0) hj,
        hGetD_lt V ((j.val + 1) % V.length) (0, 0, 0) hjn,
        hHullPairMap, hP1, hP2]
  have hValidRoundSound : ∀ (V : List ZipperZPt3) (m_step : ℤ),
      zipperCheckValidRoundingFromQ256 V m_step = true →
      ValidRoundingRadius (V.map q256ToR3) ((m_step : ℝ) / 4096) := by
    intro V m_step hChk
    unfold zipperCheckValidRoundingFromQ256 at hChk
    dsimp only at hChk
    simp only [Bool.and_eq_true, and_assoc] at hChk
    rcases hChk with ⟨hV_b, hm_pos_b, hm_le_b, hAll_b⟩
    have hV : 3 ≤ V.length := of_decide_eq_true hV_b
    have hm_pos : 0 < m_step := of_decide_eq_true hm_pos_b
    have hm_le : m_step ≤ 1024 := of_decide_eq_true hm_le_b
    have hAll := List.all_eq_true.mp hAll_b
    let VR := V.map q256ToR3
    let ε : ℝ := (m_step : ℝ) / 4096
    refine ⟨by simp only [List.length_map]; exact hV, div_pos (by exact_mod_cast hm_pos) (by norm_num), ?_, ?_, ?_⟩
    · have : (m_step : ℝ) ≤ 1024 := by exact_mod_cast hm_le
      linarith
    · intro i j hij
      have hLtPair : ∀ (a b : Fin VR.length), a.val < b.val →
          Disjoint (cornerTri VR ε a) (cornerTri VR ε b) := by
        intro a b hab
        have ha : a.val < V.length := by have := a.isLt; simp only [VR, List.length_map] at this; exact this
        have hb : b.val < V.length := by have := b.isLt; simp only [VR, List.length_map] at this; exact this
        have hRow := (hAnd (hAll a.val (List.mem_range.mpr ha))).1
        have hCell := List.all_eq_true.mp hRow b.val (List.mem_range.mpr hb)
        have hNotLe : ¬ (b.val ≤ a.val) := by omega
        simp only [hNotLe, decide_false, Bool.false_eq_true, ↓reduceIte] at hCell
        let tris := (List.range V.length).map (zipperCornerTriFromQ256 V m_step)
        have hta : tris.getD a.val [] = zipperCornerTriFromQ256 V m_step a.val := by
          rw [hGetD_lt tris a.val [] (by simp [tris, ha])]
          simp [tris]
        have htb : tris.getD b.val [] = zipperCornerTriFromQ256 V m_step b.val := by
          rw [hGetD_lt tris b.val [] (by simp [tris, hb])]
          simp [tris]
        change zipperPolySepZ (tris.getD a.val []) (tris.getD b.val []) = true at hCell
        rw [hta, htb] at hCell
        rw [hCornerTri20 V m_step hV hm_pos hm_le a, hCornerTri20 V m_step hV hm_pos hm_le b]
        exact hPolySepSound 1048576 (by norm_num) _ _ hCell
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact hLtPair i j hlt
      · exact (hLtPair j i hgt).symm
    · intro k j hjk hj1k
      have hk : k.val < V.length := by have := k.isLt; simp only [List.length_map] at this; exact this
      have hj : j.val < V.length := by have := j.isLt; simp only [List.length_map] at this; exact this
      have hRow := (hAnd (hAll k.val (List.mem_range.mpr hk))).2
      have hCell := List.all_eq_true.mp hRow j.val (List.mem_range.mpr hj)
      have hj1k' : (j.val + 1) % V.length ≠ k.val := by simpa only [List.length_map] using hj1k
      have hCond : (decide (j.val = k.val) || decide ((j.val + 1) % V.length = k.val)) = false := by
        simp [hjk, hj1k']
      rw [hCond] at hCell
      simp only [Bool.false_eq_true, ↓reduceIte] at hCell
      let tris := (List.range V.length).map (zipperCornerTriFromQ256 V m_step)
      let segs := (List.range V.length).map (zipperTruncSegFromQ256 V m_step)
      have htk : tris.getD k.val [] = zipperCornerTriFromQ256 V m_step k.val := by
        rw [hGetD_lt tris k.val [] (by simp [tris, hk])]; simp [tris]
      have hsj : segs.getD j.val [] = zipperTruncSegFromQ256 V m_step j.val := by
        rw [hGetD_lt segs j.val [] (by simp [segs, hj])]; simp [segs]
      change zipperPolySepZ (tris.getD k.val []) (segs.getD j.val []) = true at hCell
      rw [htk, hsj] at hCell
      rw [hCornerTri20 V m_step hV hm_pos hm_le k, hTruncSeg20 V m_step hV hm_pos hm_le j]
      exact hPolySepSound 1048576 (by norm_num) _ _ hCell
  have hClause4 : ∀ (B G : List ZipperZPt3) (mB mG : ℤ),
      zipperCheckEndpointLinkPairQ256 B G mB mG = true →
      let BR := B.map q256ToR3
      let GR := G.map q256ToR3
      let εB : ℝ := (mB : ℝ) / 4096
      let εG : ℝ := (mG : ℝ) / 4096
      IsSimplePoly BR ∧
      IsSimplePoly GR ∧
      Disjoint (plPolyImage BR) rbgTorus3 ∧
      Disjoint (plPolyImage GR) rbgTorus3 ∧
      Disjoint (plPolyImage BR) (plPolyImage GR) ∧
      ValidRoundingRadius BR εB ∧
      ValidRoundingRadius GR εG ∧
      (∀ k : Fin BR.length, Disjoint (cornerTri BR εB k) (rbgTorus3 ∪ plPolyImage GR)) ∧
      (∀ j : Fin GR.length, Disjoint (cornerTri GR εG j) (rbgTorus3 ∪ plPolyImage BR)) ∧
      (∀ k : Fin BR.length, ∀ j : Fin GR.length, Disjoint (cornerTri BR εB k) (cornerTri GR εG j)) := by
    intro B G mB mG hChk
    unfold zipperCheckEndpointLinkPairQ256 at hChk
    dsimp only at hChk
    simp only [Bool.and_eq_true, and_assoc] at hChk
    rcases hChk with ⟨hSegB, hSegG, hAvB, hAvG, hDisjBG, hValB, hValG,
      hTriBTor, hTriGTor, hTriBEG, hTriGEB, hTriBTriG⟩
    have hSS_B := hSegSimpleSound B hSegB
    have hSS_G := hSegSimpleSound G hSegG
    have hVB_prop := hValidRoundSound B mB hValB
    have hVG_prop := hValidRoundSound G mG hValG
    let BR := B.map q256ToR3
    let GR := G.map q256ToR3
    let εB : ℝ := (mB : ℝ) / 4096
    let εG : ℝ := (mG : ℝ) / 4096
    have hB_ge3 : 3 ≤ B.length := by have := hSS_B.1; simp only [List.length_map] at this; exact this
    have hG_ge3 : 3 ≤ G.length := by have := hSS_G.1; simp only [List.length_map] at this; exact this
    have hmB_bounds : 0 < mB ∧ mB ≤ 1024 := by
      unfold zipperCheckValidRoundingFromQ256 at hValB
      dsimp only at hValB
      simp only [Bool.and_eq_true, and_assoc] at hValB
      rcases hValB with ⟨_, hm1, hm2, _⟩
      exact ⟨of_decide_eq_true hm1, of_decide_eq_true hm2⟩
    have hmG_bounds : 0 < mG ∧ mG ≤ 1024 := by
      unfold zipperCheckValidRoundingFromQ256 at hValG
      dsimp only at hValG
      simp only [Bool.and_eq_true, and_assoc] at hValG
      rcases hValG with ⟨_, hm1, hm2, _⟩
      exact ⟨of_decide_eq_true hm1, of_decide_eq_true hm2⟩
    have hScale4096 : ∀ q : ZipperZPt3,
        zipperQScaleToR3 1048576 (4096 * q.1, 4096 * q.2.1, 4096 * q.2.2) = q256ToR3 q := by
      intro q
      apply hR3_ext <;> simp only [zipperQScaleToR3, q256ToR3, hMkR3_0, hMkR3_1, hMkR3_2] <;>
        push_cast <;> ring
    have hEdge20 : ∀ (W : List ZipperZPt3) (hW3 : 3 ≤ W.length) (i : Fin (W.map q256ToR3).length),
        let W20 := zipperScaleList 4096 W
        let WR := W.map q256ToR3
        segment ℝ (WR[i.val]'i.isLt) (WR[(i.val + 1) % WR.length]'(Nat.mod_lt _ (by simp only [WR, List.length_map]; omega))) =
          convexHull ℝ {x : R3 | x ∈ [W20.getD i.val (0, 0, 0),
            W20.getD ((i.val + 1) % W.length) (0, 0, 0)].map (zipperQScaleToR3 1048576)} := by
      intro W hW3 i W20 WR
      have hi : i.val < W.length := by have := i.isLt; simp only [List.length_map] at this; exact this
      have hi1 : (i.val + 1) % W.length < W.length := Nat.mod_lt _ (by omega)
      have hW20_len : W20.length = W.length := by simp [W20, zipperScaleList]
      rw [hGetD_lt W20 i.val (0, 0, 0) (by omega),
          hGetD_lt W20 ((i.val + 1) % W.length) (0, 0, 0) (by omega),
          hHullPairMap]
      simp only [W20, zipperScaleList, List.getElem_map, hScale4096, WR, List.length_map]
    refine ⟨hClause2 BR hSS_B, hClause2 GR hSS_G,
      hPolyAvoidSound B hAvB, hPolyAvoidSound G hAvG,
      hPolysDisjSound B G hB_ge3 hG_ge3 hDisjBG,
      hVB_prop, hVG_prop, ?_, ?_, ?_⟩
    · intro k
      have hk : k.val < B.length := by have := k.isLt; simp only [BR, List.length_map] at this; exact this
      have htb_mem : zipperCornerTriFromQ256 B mB k.val ∈
          (List.range B.length).map (zipperCornerTriFromQ256 B mB) :=
        List.mem_map.mpr ⟨k.val, List.mem_range.mpr hk, rfl⟩
      rw [hCornerTri20 B mB hB_ge3 hmB_bounds.1 hmB_bounds.2 k]
      refine Set.disjoint_union_right.mpr ⟨?_, ?_⟩
      · exact hAvoidTorusSound 1048576 (Or.inr rfl) _
          (List.all_eq_true.mp hTriBTor _ htb_mem)
      · rw [(hClause1 GR (by simp only [GR, List.length_map]; exact hG_ge3)).1]
        refine Set.disjoint_iUnion_right.mpr (fun j => ?_)
        rw [hEdge20 G hG_ge3 j]
        have hj : j.val < G.length := by have := j.isLt; simp only [GR, List.length_map] at this; exact this
        have heg_mem : [(zipperScaleList 4096 G).getD j.val (0, 0, 0),
            (zipperScaleList 4096 G).getD ((j.val + 1) % G.length) (0, 0, 0)] ∈
            (List.range G.length).map (fun m => [(zipperScaleList 4096 G).getD m (0, 0, 0),
              (zipperScaleList 4096 G).getD ((m + 1) % G.length) (0, 0, 0)]) :=
          List.mem_map.mpr ⟨j.val, List.mem_range.mpr hj, rfl⟩
        exact hPolySepSound 1048576 (by norm_num) _ _
          (List.all_eq_true.mp (List.all_eq_true.mp hTriBEG _ htb_mem) _ heg_mem)
    · intro j
      have hj : j.val < G.length := by have := j.isLt; simp only [GR, List.length_map] at this; exact this
      have htg_mem : zipperCornerTriFromQ256 G mG j.val ∈
          (List.range G.length).map (zipperCornerTriFromQ256 G mG) :=
        List.mem_map.mpr ⟨j.val, List.mem_range.mpr hj, rfl⟩
      rw [hCornerTri20 G mG hG_ge3 hmG_bounds.1 hmG_bounds.2 j]
      refine Set.disjoint_union_right.mpr ⟨?_, ?_⟩
      · exact hAvoidTorusSound 1048576 (Or.inr rfl) _
          (List.all_eq_true.mp hTriGTor _ htg_mem)
      · rw [(hClause1 BR (by simp only [BR, List.length_map]; exact hB_ge3)).1]
        refine Set.disjoint_iUnion_right.mpr (fun k => ?_)
        rw [hEdge20 B hB_ge3 k]
        have hk : k.val < B.length := by have := k.isLt; simp only [BR, List.length_map] at this; exact this
        have heb_mem : [(zipperScaleList 4096 B).getD k.val (0, 0, 0),
            (zipperScaleList 4096 B).getD ((k.val + 1) % B.length) (0, 0, 0)] ∈
            (List.range B.length).map (fun m => [(zipperScaleList 4096 B).getD m (0, 0, 0),
              (zipperScaleList 4096 B).getD ((m + 1) % B.length) (0, 0, 0)]) :=
          List.mem_map.mpr ⟨k.val, List.mem_range.mpr hk, rfl⟩
        exact hPolySepSound 1048576 (by norm_num) _ _
          (List.all_eq_true.mp (List.all_eq_true.mp hTriGEB _ htg_mem) _ heb_mem)
    · intro k j
      have hk : k.val < B.length := by have := k.isLt; simp only [BR, List.length_map] at this; exact this
      have hj : j.val < G.length := by have := j.isLt; simp only [GR, List.length_map] at this; exact this
      have htb_mem : zipperCornerTriFromQ256 B mB k.val ∈
          (List.range B.length).map (zipperCornerTriFromQ256 B mB) :=
        List.mem_map.mpr ⟨k.val, List.mem_range.mpr hk, rfl⟩
      have htg_mem : zipperCornerTriFromQ256 G mG j.val ∈
          (List.range G.length).map (zipperCornerTriFromQ256 G mG) :=
        List.mem_map.mpr ⟨j.val, List.mem_range.mpr hj, rfl⟩
      rw [hCornerTri20 B mB hB_ge3 hmB_bounds.1 hmB_bounds.2 k,
          hCornerTri20 G mG hG_ge3 hmG_bounds.1 hmG_bounds.2 j]
      exact hPolySepSound 1048576 (by norm_num) _ _
        (List.all_eq_true.mp (List.all_eq_true.mp hTriBTriG _ htb_mem) _ htg_mem)
  have hReplaySound :
      ∀ (B_start G_start B_end G_end : List ZipperZPt3)
        (moves1 moves2 : List (Bool × Bool × ℕ × ZipperZPt3)),
        zipperReplayTwoPartsQ256 B_start G_start B_end G_end moves1 moves2 = true →
        Relation.ReflTransGen ZipperTwoPolyAvoidStep
          (B_start.map q256ToR3, G_start.map q256ToR3)
          (B_end.map q256ToR3, G_end.map q256ToR3) := by
    have hEdgeEq : ∀ V : List R3, 3 ≤ V.length → plPolyImage V = plEdgeUnion V :=
      fun V hV => (hClause1 V hV).1
    have hSegToSimp : ∀ V : List R3, SegmentSimple V → IsSimplePoly V := hClause2
    have hPolySep256 : ∀ S T : List ZipperZPt3, zipperPolySepZ S T = true →
        Disjoint (convexHull ℝ {x | x ∈ S.map q256ToR3}) (convexHull ℝ {y | y ∈ T.map q256ToR3}) := by
      intro S T h; rw [hQ256Eq]; exact hPolySepSound 256 (by norm_num) S T h
    have hAvTor256 : ∀ pts : List ZipperZPt3, zipperAvoidsTorusZ 256 pts = true →
        Disjoint (convexHull ℝ {x | x ∈ pts.map q256ToR3}) rbgTorus3 := by
      intro pts h
      have hD := hAvoidTorusSound 256 (Or.inl rfl) pts h
      rw [show ((256 : ℤ) : ℝ) = 256 by norm_num] at hD
      rwa [hQ256Eq]
    have hSegSimpZ := hSegSimpleSound
    have hPolyAvZ := hPolyAvoidSound
    have hPolysDisjZ := hPolysDisjSound
    have hHullPairMap : ∀ (p0 p1 : ZipperZPt3),
        convexHull ℝ {x : R3 | x ∈ [p0, p1].map q256ToR3} = segment ℝ (q256ToR3 p0) (q256ToR3 p1) :=
      hHullPairMap q256ToR3
    have hHullTriMap : ∀ (p0 p1 p2 : ZipperZPt3),
        convexHull ℝ {x : R3 | x ∈ [p0, p1, p2].map q256ToR3} =
          convexHull ℝ ({q256ToR3 p0, q256ToR3 p1, q256ToR3 p2} : Set R3) :=
      hHullTriMap q256ToR3
    have hPhi256 : ∀ (n q : ZipperZPt3),
        phiZ n (q256ToR3 q) = (zipperDotZ n q : ℝ) / 256 := by
      intro n q
      simp only [phiZ, q256ToR3, zipperDotZ, hMkR3_0, hMkR3_1, hMkR3_2]
      push_cast; ring
    have hAdjTriSound : ∀ (p_other v_sh v_b v_c : ZipperZPt3),
        zipperAdjTriSepZ p_other v_sh v_b v_c = true →
        segment ℝ (q256ToR3 p_other) (q256ToR3 v_sh) ∩
          convexHull ℝ ({q256ToR3 v_sh, q256ToR3 v_b, q256ToR3 v_c} : Set R3) ⊆
          {q256ToR3 v_sh} := by
      intro p_other v_sh v_b v_c hAdj x ⟨hxSeg, hxTri⟩
      unfold zipperAdjTriSepZ at hAdj
      dsimp only at hAdj
      rcases List.any_eq_true.mp hAdj with ⟨n, _, hn⟩
      have hn12 := hAnd hn
      have hn1 := hAnd hn12.1
      have hlt_other : phiZ n (q256ToR3 p_other) < phiZ n (q256ToR3 v_sh) := by
        rw [hPhi256, hPhi256]
        exact div_lt_div_of_pos_right (by exact_mod_cast of_decide_eq_true hn1.1) (by norm_num)
      have hle_b : phiZ n (q256ToR3 v_sh) ≤ phiZ n (q256ToR3 v_b) := by
        rw [hPhi256, hPhi256]
        exact div_le_div_of_nonneg_right (by exact_mod_cast of_decide_eq_true hn1.2) (by norm_num)
      have hle_c : phiZ n (q256ToR3 v_sh) ≤ phiZ n (q256ToR3 v_c) := by
        rw [hPhi256, hPhi256]
        exact div_le_div_of_nonneg_right (by exact_mod_cast of_decide_eq_true hn12.2) (by norm_num)
      have hTriGe : convexHull ℝ ({q256ToR3 v_sh, q256ToR3 v_b, q256ToR3 v_c} : Set R3) ⊆
          {y : R3 | phiZ n (q256ToR3 v_sh) ≤ phiZ n y} := by
        refine convexHull_min ?_ ?_
        · intro y hy
          change phiZ n (q256ToR3 v_sh) ≤ phiZ n y
          rcases hy with rfl | rfl | rfl
          · exact le_rfl
          · exact hle_b
          · exact hle_c
        · intro y₁ hy₁ y₂ hy₂ a b ha hb hab
          change phiZ n (q256ToR3 v_sh) ≤ phiZ n (a • y₁ + b • y₂)
          rw [hPhiLin]
          have h1 : phiZ n (q256ToR3 v_sh) ≤ phiZ n y₁ := hy₁
          have h2 : phiZ n (q256ToR3 v_sh) ≤ phiZ n y₂ := hy₂
          have := mul_le_mul_of_nonneg_left h1 ha
          have := mul_le_mul_of_nonneg_left h2 hb
          linarith [show a * phiZ n (q256ToR3 v_sh) + b * phiZ n (q256ToR3 v_sh) =
            (a + b) * phiZ n (q256ToR3 v_sh) by ring,
            congrArg (· * phiZ n (q256ToR3 v_sh)) hab]
      have hxGe : phiZ n (q256ToR3 v_sh) ≤ phiZ n x := hTriGe hxTri
      rw [segment_eq_image] at hxSeg
      rcases hxSeg with ⟨α, ⟨hα0, hα1⟩, rfl⟩
      rw [hPhiLin] at hxGe
      have hα_eq : α = 1 := by
        rcases eq_or_lt_of_le hα1 with rfl | hlt
        · rfl
        · exfalso
          have := mul_lt_mul_of_pos_left hlt_other (show 0 < 1 - α by linarith)
          linarith
      subst hα_eq; simp
    have hCrossNonCol : ∀ (a_pt b_pt c_pt : ZipperZPt3),
        (!(zipperCrossZ (zipperSubZ b_pt a_pt) (zipperSubZ c_pt a_pt) == (0, 0, 0))) = true →
        ¬ Collinear ℝ ({q256ToR3 a_pt, q256ToR3 b_pt, q256ToR3 c_pt} : Set R3) := by
      intro a_pt b_pt c_pt hCr hCol
      rw [collinear_iff_of_mem (by simp : q256ToR3 a_pt ∈ ({q256ToR3 a_pt, q256ToR3 b_pt, q256ToR3 c_pt} : Set R3))] at hCol
      rcases hCol with ⟨v, hv⟩
      obtain ⟨rB, hrB⟩ := hv (q256ToR3 b_pt) (by simp)
      obtain ⟨rC, hrC⟩ := hv (q256ToR3 c_pt) (by simp)
      rw [vadd_eq_add] at hrB hrC
      have hb0 : (b_pt.1 : ℝ) - (a_pt.1 : ℝ) = 256 * (rB * v 0) := by
        have := congrArg (fun x : R3 => x 0) hrB
        simp only [q256ToR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMkR3_0] at this
        linarith
      have hb1 : (b_pt.2.1 : ℝ) - (a_pt.2.1 : ℝ) = 256 * (rB * v 1) := by
        have := congrArg (fun x : R3 => x 1) hrB
        simp only [q256ToR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMkR3_1] at this
        linarith
      have hb2 : (b_pt.2.2 : ℝ) - (a_pt.2.2 : ℝ) = 256 * (rB * v 2) := by
        have := congrArg (fun x : R3 => x 2) hrB
        simp only [q256ToR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMkR3_2] at this
        linarith
      have hc0 : (c_pt.1 : ℝ) - (a_pt.1 : ℝ) = 256 * (rC * v 0) := by
        have := congrArg (fun x : R3 => x 0) hrC
        simp only [q256ToR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMkR3_0] at this
        linarith
      have hc1 : (c_pt.2.1 : ℝ) - (a_pt.2.1 : ℝ) = 256 * (rC * v 1) := by
        have := congrArg (fun x : R3 => x 1) hrC
        simp only [q256ToR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMkR3_1] at this
        linarith
      have hc2 : (c_pt.2.2 : ℝ) - (a_pt.2.2 : ℝ) = 256 * (rC * v 2) := by
        have := congrArg (fun x : R3 => x 2) hrC
        simp only [q256ToR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMkR3_2] at this
        linarith
      let cr := zipperCrossZ (zipperSubZ b_pt a_pt) (zipperSubZ c_pt a_pt)
      have hcr0 : cr.1 = 0 := by
        have hR : (cr.1 : ℝ) = 0 := by
          dsimp only [cr, zipperCrossZ, zipperSubZ]; push_cast
          linear_combination ((c_pt.2.2 : ℝ) - (a_pt.2.2 : ℝ)) * hb1 - ((c_pt.2.1 : ℝ) - (a_pt.2.1 : ℝ)) * hb2 +
            256 * rB * v 1 * hc2 - 256 * rB * v 2 * hc1
        exact_mod_cast hR
      have hcr1 : cr.2.1 = 0 := by
        have hR : (cr.2.1 : ℝ) = 0 := by
          dsimp only [cr, zipperCrossZ, zipperSubZ]; push_cast
          linear_combination ((c_pt.1 : ℝ) - (a_pt.1 : ℝ)) * hb2 - ((c_pt.2.2 : ℝ) - (a_pt.2.2 : ℝ)) * hb0 +
            256 * rB * v 2 * hc0 - 256 * rB * v 0 * hc2
        exact_mod_cast hR
      have hcr2 : cr.2.2 = 0 := by
        have hR : (cr.2.2 : ℝ) = 0 := by
          dsimp only [cr, zipperCrossZ, zipperSubZ]; push_cast
          linear_combination ((c_pt.2.1 : ℝ) - (a_pt.2.1 : ℝ)) * hb0 - ((c_pt.1 : ℝ) - (a_pt.1 : ℝ)) * hb1 +
            256 * rB * v 0 * hc1 - 256 * rB * v 1 * hc0
        exact_mod_cast hR
      have hcr_eq : cr = (0, 0, 0) := by
        rcases cr with ⟨x, y, z⟩
        dsimp only at hcr0 hcr1 hcr2
        subst hcr0 hcr1 hcr2; rfl
      change (!(cr == (0, 0, 0))) = true at hCr
      simp [hcr_eq] at hCr
    have hNonColProps : ∀ {A B C : R3}, ¬ Collinear ℝ ({A, B, C} : Set R3) →
        A ≠ B ∧ B ≠ C ∧ A ≠ C ∧
        C ∉ segment ℝ A B ∧ A ∉ segment ℝ B C ∧
        segment ℝ A B ∩ segment ℝ B C ⊆ {B} := by
      intro A B C hNC
      have hAB : A ≠ B := by
        rintro rfl; apply hNC
        exact Collinear.subset (by intro x hx; simp at hx ⊢; tauto) (collinear_pair ℝ A C)
      have hBC : B ≠ C := by
        rintro rfl; apply hNC
        exact Collinear.subset (by intro x hx; simp at hx ⊢; tauto) (collinear_pair ℝ A B)
      have hAC : A ≠ C := by
        rintro rfl; apply hNC
        exact Collinear.subset (by intro x hx; simp at hx ⊢; tauto) (collinear_pair ℝ A B)
      have hC_not_AB : C ∉ segment ℝ A B := by
        intro hMem
        rw [segment_eq_image] at hMem
        rcases hMem with ⟨θ, _, hEq⟩
        apply hNC
        rw [collinear_iff_of_mem (by simp : A ∈ ({A, B, C} : Set R3))]
        refine ⟨B - A, fun p hp => ?_⟩
        rcases hp with rfl | rfl | rfl
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp [vadd_eq_add]⟩
        · exact ⟨θ, by rw [← hEq, vadd_eq_add]; module⟩
      have hA_not_BC : A ∉ segment ℝ B C := by
        intro hMem
        rw [segment_eq_image] at hMem
        rcases hMem with ⟨θ, _, hEq⟩
        apply hNC
        rw [collinear_iff_of_mem (by simp : B ∈ ({A, B, C} : Set R3))]
        refine ⟨C - B, fun p hp => ?_⟩
        rcases hp with rfl | rfl | rfl
        · exact ⟨θ, by rw [← hEq, vadd_eq_add]; module⟩
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp [vadd_eq_add]⟩
      have hIntBC : segment ℝ A B ∩ segment ℝ B C ⊆ {B} := by
        rintro x ⟨hx1, hx2⟩
        rw [segment_eq_image] at hx1 hx2
        rcases hx1 with ⟨α, ⟨hα0, hα1⟩, rfl⟩
        rcases hx2 with ⟨β, ⟨hβ0, hβ1⟩, hEq⟩
        dsimp only at hEq
        rcases eq_or_lt_of_le hα1 with rfl | hα_lt
        · simp
        · exfalso
          have hpos : 0 < 1 - α := by linarith
          have hA_eq : A = (β / (1 - α)) • (C - B) + B := by
            have hsub : (1 - α) • (A - B) = β • (C - B) := by
              calc (1 - α) • (A - B)
                  = ((1 - α) • A + α • B) - B := by module
                _ = ((1 - β) • B + β • C) - B := by rw [← hEq]
                _ = β • (C - B) := by module
            have hsmul := congrArg (fun u : R3 => (1 - α)⁻¹ • u) hsub
            simp only [inv_smul_smul₀ hpos.ne', smul_smul] at hsmul
            calc A = (A - B) + B := by abel
              _ = ((1 - α)⁻¹ * β) • (C - B) + B := by rw [hsmul]
              _ = (β / (1 - α)) • (C - B) + B := by rw [div_eq_mul_inv, mul_comm]
          apply hNC
          rw [collinear_iff_of_mem (by simp : B ∈ ({A, B, C} : Set R3))]
          refine ⟨C - B, fun p hp => ?_⟩
          rcases hp with rfl | rfl | rfl
          · exact ⟨β / (1 - α), by rw [vadd_eq_add]; exact hA_eq⟩
          · exact ⟨0, by simp⟩
          · exact ⟨1, by simp [vadd_eq_add]⟩
      exact ⟨hAB, hBC, hAC, hC_not_AB, hA_not_BC, hIntBC⟩
    have hTriStepCore : ∀ (V_short : List ZipperZPt3) (ia : ℕ) (b_pt : ZipperZPt3) (W_other : List ZipperZPt3),
        zipperCheckTriStepQ256 V_short ia b_pt W_other = true →
        let V₁ := V_short.map q256ToR3
        let V₂ := (zipperInsertAfter ia b_pt V_short).map q256ToR3
        let W := W_other.map q256ToR3
        let avoid := rbgTorus3 ∪ plPolyImage W
        AvoidElementaryExpand avoid V₁ V₂ ∧
        ((SegmentSimple V₁ ∧ Disjoint (plPolyImage V₁) avoid) ↔
         (SegmentSimple V₂ ∧ Disjoint (plPolyImage V₂) avoid)) := by
      intro V_short ia b_pt W_other hChk V₁ V₂ W avoid
      have hSplitIns : ∀ (k : ℕ) (b : ZipperZPt3) (U : List ZipperZPt3) (hk : k + 2 ≤ U.length),
          U = U.take k ++ [U[k]'(by omega), U[k + 1]'(by omega)] ++ U.drop (k + 2) ∧
          zipperInsertAfter k b U =
            U.take k ++ [U[k]'(by omega), b, U[k + 1]'(by omega)] ++ U.drop (k + 2) := by
        intro k
        induction k with
        | zero =>
            intro b U hk
            rcases U with _ | ⟨a, _ | ⟨c, rest⟩⟩
            · simp at hk
            · simp at hk
            · exact ⟨rfl, rfl⟩
        | succ k ih =>
            intro b U hk
            rcases U with _ | ⟨v, rest⟩
            · simp at hk
            · obtain ⟨h1, h2⟩ := ih b rest (by simp at hk; omega)
              refine ⟨?_, ?_⟩
              · simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append,
                  List.getElem_cons_succ]
                exact congrArg (v :: ·) h1
              · simp only [zipperInsertAfter, List.take_succ_cons, List.drop_succ_cons,
                  List.cons_append, List.getElem_cons_succ]
                exact congrArg (v :: ·) h2
      unfold zipperCheckTriStepQ256 at hChk
      dsimp only at hChk
      simp only [Bool.and_eq_true, and_assoc] at hChk
      rcases hChk with ⟨hn_ge, hm_ge, hia_le, hCr, hAdjPrev, hAdjNext, hVTri, hWTri, hTriTor⟩
      have hn : 3 ≤ V_short.length := of_decide_eq_true hn_ge
      have hm : 3 ≤ W_other.length := of_decide_eq_true hm_ge
      have hia : ia + 2 ≤ V_short.length := of_decide_eq_true hia_le
      let n := V_short.length
      have hLen1 : V₁.length = n := List.length_map _
      obtain ⟨hU_eq, hIns_eq⟩ := hSplitIns ia b_pt V_short hia
      let L₁ : List R3 := (V_short.take ia).map q256ToR3
      let L₂ : List R3 := (V_short.drop (ia + 2)).map q256ToR3
      let A : R3 := q256ToR3 (V_short[ia]'(by omega))
      let B : R3 := q256ToR3 b_pt
      let C : R3 := q256ToR3 (V_short[ia + 1]'(by omega))
      have hV1_decomp : V₁ = L₁ ++ [A, C] ++ L₂ := by
        dsimp only [V₁, L₁, L₂, A, C]
        conv_lhs => rw [hU_eq]
        simp only [List.map_append, List.map_cons, List.map_nil]
      have hV2_decomp : V₂ = L₁ ++ [A, B, C] ++ L₂ := by
        dsimp only [V₂, L₁, L₂, A, B, C]
        rw [hIns_eq]
        simp only [List.map_append, List.map_cons, List.map_nil]
      have hL1_len : L₁.length = ia := by
        simp [L₁, List.length_take, Nat.min_eq_left (by omega : ia ≤ V_short.length)]
      have hLen2 : V₂.length = n + 1 := by
        rw [hV2_decomp]
        have h1 := congrArg List.length hV1_decomp
        simp only [List.length_append, List.length_cons, List.length_nil, hLen1] at h1 ⊢
        omega
      rw [hGetD_lt V_short ia (0, 0, 0) (by omega),
          hGetD_lt V_short (ia + 1) (0, 0, 0) (by omega)] at hCr hAdjPrev hAdjNext hVTri hWTri hTriTor
      have hNonCol : ¬ Collinear ℝ ({A, B, C} : Set R3) := hCrossNonCol _ _ _ hCr
      obtain ⟨hAB, hBC, hAC, hC_not_AB, hA_not_BC, hAB_BC⟩ := hNonColProps hNonCol
      let iprev : ℕ := (ia + n - 1) % n
      have hiprev : iprev < n := Nat.mod_lt _ (by omega)
      have hiprev_next : (iprev + 1) % n = ia := by
        dsimp only [iprev]
        rw [Nat.mod_add_mod, show ia + n - 1 + 1 = ia + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      let inext2 : ℕ := (ia + 2) % n
      have hinext2 : inext2 < n := Nat.mod_lt _ (by omega)
      rw [hGetD_lt V_short iprev (0, 0, 0) hiprev] at hAdjPrev
      rw [hGetD_lt V_short inext2 (0, 0, 0) hinext2] at hAdjNext
      let edgeOf (U : List R3) (j : ℕ) : Set R3 :=
        segment ℝ (U.getD j 0) (U.getD ((j + 1) % U.length) 0)
      have hEdgeFin : ∀ (U : List R3) (hU : 3 ≤ U.length) (i : Fin U.length),
          segment ℝ (U[i.val]'i.isLt) (U[(i.val + 1) % U.length]'(Nat.mod_lt _ (by omega))) =
            edgeOf U i.val := by
        intro U hU i
        dsimp only [edgeOf]
        rw [hGetD_lt U i.val 0 i.isLt,
            hGetD_lt U ((i.val + 1) % U.length) 0 (Nat.mod_lt _ (by omega))]
      let SegSimpleD (U : List R3) : Prop :=
        3 ≤ U.length ∧
        (∀ j < U.length, U.getD j 0 ≠ U.getD ((j + 1) % U.length) 0) ∧
        (∀ j < U.length, edgeOf U j ∩ edgeOf U ((j + 1) % U.length) ⊆ {U.getD ((j + 1) % U.length) 0}) ∧
        (∀ j₁ < U.length, ∀ j₂ < U.length,
          j₁ ≠ j₂ → (j₁ + 1) % U.length ≠ j₂ → (j₂ + 1) % U.length ≠ j₁ →
          Disjoint (edgeOf U j₁) (edgeOf U j₂))
      have hSegSimpleIff : ∀ (U : List R3), SegmentSimple U ↔ SegSimpleD U := by
        intro U
        constructor
        · rintro ⟨hU, hNe, hAdj, hDisj⟩
          refine ⟨hU, ?_, ?_, ?_⟩
          · intro j hj
            rw [hGetD_lt U j 0 hj, hGetD_lt U ((j + 1) % U.length) 0 (Nat.mod_lt _ (by omega))]
            exact hNe ⟨j, hj⟩
          · intro j hj
            have h1 := hEdgeFin U hU ⟨j, hj⟩
            have hj1 : (j + 1) % U.length < U.length := Nat.mod_lt _ (by omega)
            have h2 : edgeOf U ((j + 1) % U.length) =
                segment ℝ (U[(j + 1) % U.length]'hj1)
                  (U[(j + 2) % U.length]'(Nat.mod_lt _ (by omega))) := by
              rw [← hEdgeFin U hU ⟨(j + 1) % U.length, hj1⟩]
              have hmod : ((j + 1) % U.length + 1) % U.length = (j + 2) % U.length :=
                Nat.mod_add_mod (j + 1) U.length 1
              have hv : ∀ (a b : ℕ) (ha : a < U.length) (hb : b < U.length), a = b → U[a]'ha = U[b]'hb := by
                rintro a _ ha _ rfl; rfl
              rw [hv _ _ _ _ hmod]
            rw [← h1, h2, hGetD_lt U ((j + 1) % U.length) 0 hj1]
            exact hAdj ⟨j, hj⟩
          · intro j₁ hj₁ j₂ hj₂ hne h12 h21
            rw [← hEdgeFin U hU ⟨j₁, hj₁⟩, ← hEdgeFin U hU ⟨j₂, hj₂⟩]
            exact hDisj ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ hne h12 h21
        · rintro ⟨hU, hNe, hAdj, hDisj⟩
          refine ⟨hU, ?_, ?_, ?_⟩
          · intro i
            have h := hNe i.val i.isLt
            rwa [hGetD_lt U i.val 0 i.isLt,
                 hGetD_lt U ((i.val + 1) % U.length) 0 (Nat.mod_lt _ (by omega))] at h
          · intro i
            have h := hAdj i.val i.isLt
            have hj1 : (i.val + 1) % U.length < U.length := Nat.mod_lt _ (by omega)
            have h2 : edgeOf U ((i.val + 1) % U.length) =
                segment ℝ (U[(i.val + 1) % U.length]'hj1)
                  (U[(i.val + 2) % U.length]'(Nat.mod_lt _ (by omega))) := by
              rw [← hEdgeFin U hU ⟨(i.val + 1) % U.length, hj1⟩]
              have hmod : ((i.val + 1) % U.length + 1) % U.length = (i.val + 2) % U.length :=
                Nat.mod_add_mod (i.val + 1) U.length 1
              have hv : ∀ (a b : ℕ) (ha : a < U.length) (hb : b < U.length), a = b → U[a]'ha = U[b]'hb := by
                rintro a _ ha _ rfl; rfl
              rw [hv _ _ _ _ hmod]
            rwa [← hEdgeFin U hU i, h2, hGetD_lt U ((i.val + 1) % U.length) 0 hj1] at h
          · intro i j hij hij1 hji1
            rw [hEdgeFin U hU i, hEdgeFin U hU j]
            exact hDisj i.val i.isLt j.val j.isLt hij hij1 hji1
      have hGetD_append : ∀ (X Y : List R3) (k : ℕ),
          (X ++ Y).getD k 0 = if k < X.length then X.getD k 0 else Y.getD (k - X.length) 0 := by
        intro X
        induction X with
        | nil => intro Y k; simp
        | cons x xs ih =>
            intro Y k
            cases k with
            | zero => simp
            | succ k =>
                have hstep := ih Y k
                simp only [List.cons_append, List.length_cons, List.getD_eq_getElem?_getD,
                  List.getElem?_cons_succ, Nat.succ_lt_succ_iff, Nat.reduceSubDiff] at hstep ⊢
                exact hstep
      let T_tri : Set R3 := convexHull ℝ ({A, B, C} : Set R3)
      have hV1_getD_ia : V₁.getD ia 0 = A := by
        rw [hGetD_lt V₁ ia 0 (by omega)]; simp [V₁, A]
      have hV1_getD_ia1 : V₁.getD (ia + 1) 0 = C := by
        rw [hGetD_lt V₁ (ia + 1) 0 (by omega)]; simp [V₁, C]
      have hE1_ia : edgeOf V₁ ia = segment ℝ A C := by
        dsimp only [edgeOf]
        rw [hLen1, Nat.mod_eq_of_lt (by omega : ia + 1 < n), hV1_getD_ia, hV1_getD_ia1]
      have hE1_prev : edgeOf V₁ iprev = segment ℝ (V₁.getD iprev 0) A := by
        dsimp only [edgeOf]
        rw [hLen1, hiprev_next, hV1_getD_ia]
      have hE1_next : edgeOf V₁ (ia + 1) = segment ℝ C (V₁.getD inext2 0) := by
        dsimp only [edgeOf]
        rw [hLen1, hV1_getD_ia1]
      have hPrevInt : edgeOf V₁ iprev ∩ T_tri ⊆ {A} := by
        rw [hE1_prev, hGetD_lt V₁ iprev 0 (by omega)]
        have h := hAdjTriSound (V_short[iprev]'hiprev) (V_short[ia]'(by omega)) b_pt (V_short[ia + 1]'(by omega)) hAdjPrev
        simpa only [V₁, List.getElem_map, A, B, C, T_tri] using h
      have hNextInt : edgeOf V₁ (ia + 1) ∩ T_tri ⊆ {C} := by
        rw [hE1_next, hGetD_lt V₁ inext2 0 (by omega)]
        have h := hAdjTriSound (V_short[inext2]'hinext2) (V_short[ia + 1]'(by omega)) (V_short[ia]'(by omega)) b_pt hAdjNext
        have hSetEq : ({C, A, B} : Set R3) = ({A, B, C} : Set R3) := by ext x; simp; tauto
        rw [segment_symm ℝ C]
        simpa only [V₁, List.getElem_map, A, B, C, hSetEq, T_tri] using h
      have hNonIncDisj : ∀ (j : ℕ), j < n →
          j ≠ ia → j ≠ iprev → j ≠ ia + 1 →
          Disjoint (edgeOf V₁ j) T_tri := by
        intro j hj hj_ia hj_pr hj_nx
        have hRow := List.all_eq_true.mp hVTri j (List.mem_range.mpr hj)
        have hia1_mod : (ia + 1) % n = ia + 1 := Nat.mod_eq_of_lt (by omega)
        have hCond : (decide (j = ia) || decide (j = iprev) || decide (j = (ia + 1) % n)) = false := by
          simp [hj_ia, hj_pr, hj_nx, hia1_mod]
        change (if decide (j = ia) || decide (j = iprev) || decide (j = (ia + 1) % n) then true
          else zipperPolySepZ [V_short.getD j (0, 0, 0), V_short.getD ((j + 1) % n) (0, 0, 0)]
            [V_short[ia]'(by omega), b_pt, V_short[ia + 1]'(by omega)]) = true at hRow
        rw [hCond] at hRow
        simp only [Bool.false_eq_true, ↓reduceIte] at hRow
        have hj1 : (j + 1) % n < n := Nat.mod_lt _ (by omega)
        rw [hGetD_lt V_short j (0, 0, 0) hj, hGetD_lt V_short ((j + 1) % n) (0, 0, 0) hj1] at hRow
        have hD := hPolySep256 _ _ hRow
        rw [hHullPairMap, hHullTriMap] at hD
        dsimp only [edgeOf]
        rw [hLen1, hGetD_lt V₁ j 0 (by omega), hGetD_lt V₁ ((j + 1) % n) 0 (by omega)]
        simpa only [V₁, List.getElem_map, A, B, C, T_tri] using hD
      have hTriAvoid : Disjoint T_tri avoid := by
        refine Set.disjoint_union_right.mpr ⟨?_, ?_⟩
        · have hD := hAvTor256 [V_short[ia]'(by omega), b_pt, V_short[ia + 1]'(by omega)] hTriTor
          rwa [hHullTriMap] at hD
        · have hLenW : W.length = W_other.length := List.length_map _
          rw [hEdgeEq W (by omega)]
          refine Set.disjoint_iUnion_right.mpr (fun j => ?_)
          have hj : j.val < W_other.length := by omega
          have hj1 : (j.val + 1) % W_other.length < W_other.length := Nat.mod_lt _ (by omega)
          have hRow := List.all_eq_true.mp hWTri j.val (List.mem_range.mpr hj)
          rw [hGetD_lt W_other j.val (0, 0, 0) hj,
              hGetD_lt W_other ((j.val + 1) % W_other.length) (0, 0, 0) hj1] at hRow
          have hD := (hPolySep256 _ _ hRow).symm
          rw [hHullPairMap, hHullTriMap] at hD
          rw [hEdgeFin W (by omega) j]
          dsimp only [edgeOf]
          have hj1W : (j.val + 1) % W.length = (j.val + 1) % W_other.length := by simp [W]
          rw [hj1W, hGetD_lt W j.val 0 (by omega), hGetD_lt W ((j.val + 1) % W_other.length) 0 (by omega)]
          simpa only [W, List.getElem_map, A, B, C, T_tri] using hD
      have hPolyInt : plPolyImage V₁ ∩ T_tri = segment ℝ A C := by
        rw [hEdgeEq V₁ (by omega)]
        apply Set.Subset.antisymm
        · rintro x ⟨hxU, hxT⟩
          rcases Set.mem_iUnion.mp hxU with ⟨j, hjSeg⟩
          rw [hEdgeFin V₁ (by omega) j] at hjSeg
          have hj : j.val < n := by omega
          by_cases h1 : j.val = ia
          · rwa [h1, hE1_ia] at hjSeg
          · by_cases h2 : j.val = iprev
            · rw [h2] at hjSeg
              have hxA : x = A := hPrevInt ⟨hjSeg, hxT⟩
              rw [hxA]; exact left_mem_segment ℝ A C
            · by_cases h3 : j.val = ia + 1
              · rw [h3] at hjSeg
                have hxC : x = C := hNextInt ⟨hjSeg, hxT⟩
                rw [hxC]; exact right_mem_segment ℝ A C
              · exact False.elim (Set.disjoint_left.mp (hNonIncDisj j.val hj h1 h2 h3) hjSeg hxT)
        · intro x hxAC
          refine ⟨?_, segment_subset_convexHull (by simp) (by simp) hxAC⟩
          refine Set.mem_iUnion.mpr ⟨⟨ia, by omega⟩, ?_⟩
          rwa [hEdgeFin V₁ (by omega) ⟨ia, by omega⟩, hE1_ia]
      have hElemExp : AvoidElementaryExpand avoid V₁ V₂ :=
        ⟨L₁, A, B, C, L₂, hV1_decomp, hV2_decomp, hNonCol, hPolyInt, hTriAvoid⟩
      have hV2_le : ∀ k ≤ ia, V₂.getD k 0 = V₁.getD k 0 := by
        intro k hk
        rw [hV1_decomp, hV2_decomp, List.append_assoc, List.append_assoc]
        conv_lhs => rw [hGetD_append]
        conv_rhs => rw [hGetD_append]
        rw [hL1_len]
        rcases lt_or_eq_of_le hk with hlt | rfl
        · simp only [hlt, ↓reduceIte]
        · simp only [lt_irrefl, ↓reduceIte, Nat.sub_self]; rfl
      have hV2_ia1 : V₂.getD (ia + 1) 0 = B := by
        rw [hV2_decomp, List.append_assoc, hGetD_append, hL1_len]
        simp only [show ¬ (ia + 1 < ia) by omega, ↓reduceIte, show ia + 1 - ia = 1 by omega]
        rfl
      have hV2_ge : ∀ k, ia + 2 ≤ k → k < n + 1 → V₂.getD k 0 = V₁.getD (k - 1) 0 := by
        intro k hk_ge _
        rw [hV1_decomp, hV2_decomp, List.append_assoc, List.append_assoc]
        conv_lhs => rw [hGetD_append]
        conv_rhs => rw [hGetD_append]
        rw [hL1_len]
        have h1 : ¬ (k < ia) := by omega
        have h2 : ¬ (k - 1 < ia) := by omega
        simp only [h1, h2, ↓reduceIte]
        rcases eq_or_lt_of_le hk_ge with rfl | hk_gt
        · rw [show ia + 2 - ia = 2 by omega, show ia + 2 - 1 - ia = 1 by omega]; rfl
        · have hd1 : k - ia = (k - ia - 3) + 3 := by omega
          have hd2 : k - 1 - ia = (k - ia - 3) + 2 := by omega
          rw [hd1, hd2]; rfl
      let sig (j : ℕ) : ℕ := if j < ia then j else j + 1
      have hSigLt : ∀ j < n, j ≠ ia → sig j < n + 1 := by
        intro j hj _; dsimp only [sig]; split_ifs <;> omega
      have hSigNe : ∀ j < n, j ≠ ia → sig j ≠ ia ∧ sig j ≠ ia + 1 := by
        intro j hj hj_ia; dsimp only [sig]; split_ifs <;> omega
      have hSigInj : ∀ j₁ < n, ∀ j₂ < n, j₁ ≠ ia → j₂ ≠ ia → sig j₁ = sig j₂ → j₁ = j₂ := by
        intro j₁ _ j₂ _ _ _ hEq; dsimp only [sig] at hEq; split_ifs at hEq <;> omega
      have hSigSurj : ∀ k < n + 1, k ≠ ia → k ≠ ia + 1 →
          ∃ j : ℕ, ∃ _ : j < n, j ≠ ia ∧ sig j = k := by
        intro k hk h1 h2
        by_cases hlt : k < ia
        · exact ⟨k, by omega, by omega, by simp [sig, hlt]⟩
        · exact ⟨k - 1, by omega, by omega, by simp [sig, show ¬ (k - 1 < ia) by omega]; omega⟩
      have hV2_sig : ∀ j < n, j ≠ ia → V₂.getD (sig j) 0 = V₁.getD j 0 := by
        intro j hj hj_ia
        dsimp only [sig]
        split_ifs with hlt
        · exact hV2_le j (by omega)
        · rw [hV2_ge (j + 1) (by omega) (by omega)]; simp
      have hV2_sig_next : ∀ j < n, j ≠ ia →
          V₂.getD ((sig j + 1) % V₂.length) 0 = V₁.getD ((j + 1) % V₁.length) 0 := by
        intro j hj hj_ia
        rw [hLen2, hLen1]
        dsimp only [sig]
        split_ifs with hlt
        · rw [Nat.mod_eq_of_lt (by omega : j + 1 < n + 1), Nat.mod_eq_of_lt (by omega : j + 1 < n)]
          exact hV2_le (j + 1) (by omega)
        · by_cases hlast : j = n - 1
          · subst hlast
            rw [show n - 1 + 1 + 1 = n + 1 by omega, Nat.mod_self,
                show n - 1 + 1 = n by omega, Nat.mod_self]
            exact hV2_le 0 (by omega)
          · rw [Nat.mod_eq_of_lt (by omega : j + 1 + 1 < n + 1),
                Nat.mod_eq_of_lt (by omega : j + 1 < n)]
            exact hV2_ge (j + 2) (by omega) (by omega)
      have hE2_sig : ∀ j < n, j ≠ ia → edgeOf V₂ (sig j) = edgeOf V₁ j := by
        intro j hj hj_ia
        dsimp only [edgeOf]
        rw [hV2_sig j hj hj_ia, hV2_sig_next j hj hj_ia]
      have hSigPrevNext : (sig iprev + 1) % (n + 1) = ia := by
        dsimp only [sig, iprev]
        by_cases h0 : ia = 0
        · subst h0
          simp only [zero_add, Nat.mod_eq_of_lt (show n - 1 < n by omega), Nat.not_lt_zero, ↓reduceIte]
          rw [show n - 1 + 1 + 1 = n + 1 by omega, Nat.mod_self]
        · have hmod : (ia + n - 1) % n = ia - 1 := by
            rw [show ia + n - 1 = (ia - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]
          simp only [show ia - 1 < ia by omega, ↓reduceIte]
          rw [show ia - 1 + 1 = ia by omega, Nat.mod_eq_of_lt (by omega)]
      have hSigStep : ∀ j < n, j ≠ ia → j ≠ iprev →
          (sig j + 1) % (n + 1) = sig ((j + 1) % n) ∧ (j + 1) % n ≠ ia := by
        intro j hj hj_ia hj_pr
        have hj1_ne_ia : (j + 1) % n ≠ ia := by
          intro hEq
          apply hj_pr
          by_cases hlast : j = n - 1
          · subst hlast
            have h0 : ia = 0 := by
              rw [show n - 1 + 1 = n by omega, Nat.mod_self] at hEq; exact hEq.symm
            dsimp only [iprev]
            rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
          · rw [Nat.mod_eq_of_lt (by omega)] at hEq
            dsimp only [iprev]
            rw [← hEq, show j + 1 + n - 1 = j + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        refine ⟨?_, hj1_ne_ia⟩
        dsimp only [sig]
        split_ifs with h1 h2 h3
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        · exfalso
          have hjeq : j + 1 = ia := by
            rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
          exact hj1_ne_ia (by rw [Nat.mod_eq_of_lt (by omega), hjeq])
        · by_cases hlast : j = n - 1
          · subst hlast
            rw [show n - 1 + 1 + 1 = n + 1 by omega, Nat.mod_self,
                show n - 1 + 1 = n by omega, Nat.mod_self]
          · exfalso; rw [Nat.mod_eq_of_lt (by omega)] at h3; omega
        · by_cases hlast : j = n - 1
          · exfalso
            subst hlast
            rw [show n - 1 + 1 = n by omega, Nat.mod_self] at h3
            have hia0 : ia = 0 := by omega
            apply hj_pr
            dsimp only [iprev]
            rw [hia0, zero_add, Nat.mod_eq_of_lt (by omega)]
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hSigAdjIff : ∀ j₁ < n, ∀ j₂ < n, j₁ ≠ ia → j₂ ≠ ia →
          ((sig j₁ + 1) % (n + 1) = sig j₂ ↔ (j₁ ≠ iprev ∧ (j₁ + 1) % n = j₂)) := by
        intro j₁ hj₁ j₂ hj₂ h1 h2
        by_cases hpr : j₁ = iprev
        · subst hpr
          rw [hSigPrevNext]
          exact ⟨fun hEq => False.elim ((hSigNe j₂ hj₂ h2).1 hEq.symm), fun h => False.elim (h.1 rfl)⟩
        · obtain ⟨hSt, hj1_ne⟩ := hSigStep j₁ hj₁ h1 hpr
          rw [hSt]
          exact ⟨fun hEq => ⟨hpr, hSigInj _ (Nat.mod_lt _ (by omega)) _ hj₂ hj1_ne h2 hEq⟩,
            fun ⟨_, hEq⟩ => by rw [hEq]⟩
      have hV2_ia : V₂.getD ia 0 = A := by rw [hV2_le ia le_rfl, hV1_getD_ia]
      have hV2_ia2 : V₂.getD (ia + 2) 0 = C := by
        rw [hV2_ge (ia + 2) le_rfl (by omega), show ia + 2 - 1 = ia + 1 by omega, hV1_getD_ia1]
      have hE2_ia : edgeOf V₂ ia = segment ℝ A B := by
        dsimp only [edgeOf]
        rw [hLen2, Nat.mod_eq_of_lt (by omega : ia + 1 < n + 1), hV2_ia, hV2_ia1]
      have hE2_ia1 : edgeOf V₂ (ia + 1) = segment ℝ B C := by
        dsimp only [edgeOf]
        rw [hLen2, Nat.mod_eq_of_lt (by omega : ia + 1 + 1 < n + 1), hV2_ia1, hV2_ia2]
      rw [hSegSimpleIff V₁, hSegSimpleIff V₂]
      refine ⟨hElemExp, ⟨?_, ?_⟩⟩
      · rintro ⟨⟨_, hNe1, hAdj1, hDisj1⟩, hAv1⟩
        have hAv2 : Disjoint (plPolyImage V₂) avoid := by
          rw [hEdgeEq V₂ (by omega)]
          refine Set.disjoint_iUnion_left.mpr (fun k => ?_)
          rw [hEdgeFin V₂ (by omega) k]
          by_cases hk1 : k.val = ia
          · rw [hk1, hE2_ia]
            exact Disjoint.mono_left (segment_subset_convexHull (by simp) (by simp)) hTriAvoid
          · by_cases hk2 : k.val = ia + 1
            · rw [hk2, hE2_ia1]
              exact Disjoint.mono_left (segment_subset_convexHull (by simp) (by simp)) hTriAvoid
            · obtain ⟨j, hj, hj_ia, hkj⟩ := hSigSurj k.val (by omega) hk1 hk2
              rw [← hkj, hE2_sig j hj hj_ia]
              have hSub : edgeOf V₁ j ⊆ plPolyImage V₁ := by
                rw [hEdgeEq V₁ (by omega), ← hEdgeFin V₁ (by omega) ⟨j, by omega⟩]
                intro x hx
                exact Set.mem_iUnion.mpr ⟨⟨j, by omega⟩, hx⟩
              exact Disjoint.mono_left hSub hAv1
        refine ⟨⟨by omega, ?_, ?_, ?_⟩, hAv2⟩
        · intro k hk
          by_cases hk1 : k = ia
          · rw [hk1, hLen2, Nat.mod_eq_of_lt (by omega : ia + 1 < n + 1), hV2_ia, hV2_ia1]
            exact hAB
          · by_cases hk2 : k = ia + 1
            · rw [hk2, hLen2, Nat.mod_eq_of_lt (by omega : ia + 1 + 1 < n + 1), hV2_ia1, hV2_ia2]
              exact hBC
            · obtain ⟨j, hj, hj_ia, hkj⟩ := hSigSurj k (by omega) hk1 hk2
              rw [← hkj, hV2_sig j hj hj_ia, hV2_sig_next j hj hj_ia]
              exact hNe1 j (by omega)
        · intro k hk
          by_cases hk1 : k = ia
          · rw [hk1, hLen2, Nat.mod_eq_of_lt (by omega : ia + 1 < n + 1), hE2_ia, hE2_ia1, hV2_ia1]
            exact hAB_BC
          · by_cases hk2 : k = ia + 1
            · have hsig_nx : sig (ia + 1) = ia + 2 := by simp [sig]
              rw [hk2, hLen2, Nat.mod_eq_of_lt (by omega : ia + 1 + 1 < n + 1),
                  hE2_ia1, ← hsig_nx, hE2_sig (ia + 1) (by omega) (by omega),
                  hsig_nx, hV2_ia2]
              intro x ⟨hxBC, hxNx⟩
              exact hNextInt ⟨hxNx, segment_subset_convexHull (by simp) (by simp) hxBC⟩
            · obtain ⟨j, hj, hj_ia, hkj⟩ := hSigSurj k (by omega) hk1 hk2
              rw [← hkj, hE2_sig j hj hj_ia]
              by_cases hj_pr : j = iprev
              · subst hj_pr
                rw [hLen2, hSigPrevNext, hE2_ia, hV2_ia]
                intro x ⟨hxPr, hxAB⟩
                exact hPrevInt ⟨hxPr, segment_subset_convexHull (by simp) (by simp) hxAB⟩
              · obtain ⟨hSt, hj1_ne⟩ := hSigStep j hj hj_ia hj_pr
                let j1 := (j + 1) % n
                have hj1_lt : j1 < n := Nat.mod_lt _ (by omega)
                rw [hLen2, hSt, hE2_sig j1 hj1_lt hj1_ne, hV2_sig j1 hj1_lt hj1_ne]
                simpa only [j1, hLen1] using hAdj1 j (by omega)
        · intro k₁ hk₁ k₂ hk₂ hk_ne hk12 hk21
          have hDisjIA : ∀ m < V₂.length,
              m ≠ ia → (ia + 1) % V₂.length ≠ m → (m + 1) % V₂.length ≠ ia →
              Disjoint (segment ℝ A B) (edgeOf V₂ m) := by
            intro m hm hm_ia hia1_m hm1_ia
            have hm_ia1 : m ≠ ia + 1 := by
              rw [hLen2, Nat.mod_eq_of_lt (by omega)] at hia1_m; exact hia1_m.symm
            obtain ⟨j, hj, hj_ia, hmj⟩ := hSigSurj m (by omega) hm_ia hm_ia1
            have hj_pr : j ≠ iprev := by
              rintro rfl; apply hm1_ia; rw [← hmj, hLen2, hSigPrevNext]
            rw [← hmj, hE2_sig j hj hj_ia]
            by_cases hj_nx : j = ia + 1
            · subst hj_nx
              refine Set.disjoint_left.mpr (fun x hxAB hxNx => ?_)
              have hxC : x = C := hNextInt ⟨hxNx, segment_subset_convexHull (by simp) (by simp) hxAB⟩
              rw [hxC] at hxAB; exact hC_not_AB hxAB
            · exact (Disjoint.mono_right (segment_subset_convexHull (by simp) (by simp))
                (hNonIncDisj j hj hj_ia hj_pr hj_nx)).symm
          have hDisjIA1 : ∀ m < V₂.length,
              m ≠ ia + 1 → (ia + 1 + 1) % V₂.length ≠ m → (m + 1) % V₂.length ≠ ia + 1 →
              Disjoint (segment ℝ B C) (edgeOf V₂ m) := by
            intro m hm hm_ia1 hia2_m hm1_ia1
            have hm_ia : m ≠ ia := by
              rintro rfl; apply hm1_ia1; rw [hLen2, Nat.mod_eq_of_lt (by omega)]
            obtain ⟨j, hj, hj_ia, hmj⟩ := hSigSurj m (by omega) hm_ia hm_ia1
            have hj_nx : j ≠ ia + 1 := by
              rintro rfl; apply hia2_m
              rw [← hmj, hLen2, Nat.mod_eq_of_lt (by omega)]; simp [sig]
            rw [← hmj, hE2_sig j hj hj_ia]
            by_cases hj_pr : j = iprev
            · subst hj_pr
              refine Set.disjoint_left.mpr (fun x hxBC hxPr => ?_)
              have hxA : x = A := hPrevInt ⟨hxPr, segment_subset_convexHull (by simp) (by simp) hxBC⟩
              rw [hxA] at hxBC; exact hA_not_BC hxBC
            · exact (Disjoint.mono_right (segment_subset_convexHull (by simp) (by simp))
                (hNonIncDisj j hj hj_ia hj_pr hj_nx)).symm
          by_cases hc1 : k₁ = ia
          · rw [hc1, hE2_ia]
            exact hDisjIA k₂ hk₂ (by omega) (by rwa [← hc1]) (by rwa [← hc1])
          · by_cases hc2 : k₂ = ia
            · rw [hc2, hE2_ia]
              exact (hDisjIA k₁ hk₁ (by omega) (by rwa [← hc2]) (by rwa [← hc2])).symm
            · by_cases hc3 : k₁ = ia + 1
              · rw [hc3, hE2_ia1]
                exact hDisjIA1 k₂ hk₂ (by omega) (by rwa [← hc3]) (by rwa [← hc3])
              · by_cases hc4 : k₂ = ia + 1
                · rw [hc4, hE2_ia1]
                  exact (hDisjIA1 k₁ hk₁ (by omega) (by rwa [← hc4]) (by rwa [← hc4])).symm
                · obtain ⟨j₁, hj₁, hj₁_ia, hkj₁⟩ := hSigSurj k₁ (by omega) hc1 hc3
                  obtain ⟨j₂, hj₂, hj₂_ia, hkj₂⟩ := hSigSurj k₂ (by omega) hc2 hc4
                  rw [← hkj₁, ← hkj₂, hE2_sig j₁ hj₁ hj₁_ia, hE2_sig j₂ hj₂ hj₂_ia]
                  have hj_ne : j₁ ≠ j₂ := fun h => hk_ne (by rw [← hkj₁, ← hkj₂, h])
                  have hj12 : (j₁ + 1) % V₁.length ≠ j₂ := by
                    rw [hLen1]; intro hEq
                    have hpr : j₁ ≠ iprev := by
                      rintro rfl; exact hj₂_ia (by rw [← hEq, hiprev_next])
                    apply hk12
                    rw [← hkj₁, ← hkj₂, hLen2]
                    exact (hSigAdjIff j₁ hj₁ j₂ hj₂ hj₁_ia hj₂_ia).mpr ⟨hpr, hEq⟩
                  have hj21 : (j₂ + 1) % V₁.length ≠ j₁ := by
                    rw [hLen1]; intro hEq
                    have hpr : j₂ ≠ iprev := by
                      rintro rfl; exact hj₁_ia (by rw [← hEq, hiprev_next])
                    apply hk21
                    rw [← hkj₁, ← hkj₂, hLen2]
                    exact (hSigAdjIff j₂ hj₂ j₁ hj₁ hj₂_ia hj₁_ia).mpr ⟨hpr, hEq⟩
                  exact hDisj1 j₁ (by omega) j₂ (by omega) hj_ne hj12 hj21
      · rintro ⟨⟨_, hNe2, hAdj2, hDisj2⟩, hAv2⟩
        have hAv1 : Disjoint (plPolyImage V₁) avoid := by
          rw [hEdgeEq V₁ (by omega)]
          refine Set.disjoint_iUnion_left.mpr (fun j => ?_)
          rw [hEdgeFin V₁ (by omega) j]
          have hj : j.val < n := by omega
          by_cases hj_ia : j.val = ia
          · rw [hj_ia, hE1_ia]
            exact Disjoint.mono_left (segment_subset_convexHull (by simp) (by simp)) hTriAvoid
          · rw [← hE2_sig j.val hj hj_ia]
            have hsig_lt := hSigLt j.val hj hj_ia
            have hSub : edgeOf V₂ (sig j.val) ⊆ plPolyImage V₂ := by
              rw [hEdgeEq V₂ (by omega), ← hEdgeFin V₂ (by omega) ⟨sig j.val, by omega⟩]
              intro x hx
              exact Set.mem_iUnion.mpr ⟨⟨sig j.val, by omega⟩, hx⟩
            exact Disjoint.mono_left hSub hAv2
        refine ⟨⟨by omega, ?_, ?_, ?_⟩, hAv1⟩
        · intro j hj
          have hj_n : j < n := by omega
          by_cases hj_ia : j = ia
          · rw [hj_ia, hLen1, Nat.mod_eq_of_lt (by omega : ia + 1 < n), hV1_getD_ia, hV1_getD_ia1]
            exact hAC
          · rw [← hV2_sig j hj_n hj_ia, ← hV2_sig_next j hj_n hj_ia]
            have := hSigLt j hj_n hj_ia
            exact hNe2 (sig j) (by omega)
        · intro j hj
          have hj_n : j < n := by omega
          by_cases hj_pr : j = iprev
          · rw [hj_pr, hLen1, hiprev_next, hE1_ia, hV1_getD_ia]
            intro x ⟨hxPr, hxAC⟩
            exact hPrevInt ⟨hxPr, segment_subset_convexHull (by simp) (by simp) hxAC⟩
          · by_cases hj_ia : j = ia
            · rw [hj_ia, hLen1, Nat.mod_eq_of_lt (by omega : ia + 1 < n), hE1_ia, hV1_getD_ia1]
              intro x ⟨hxAC, hxNx⟩
              exact hNextInt ⟨hxNx, segment_subset_convexHull (by simp) (by simp) hxAC⟩
            · obtain ⟨hSt, hj1_ne⟩ := hSigStep j hj_n hj_ia hj_pr
              let j1 := (j + 1) % n
              have hj1_lt : j1 < n := Nat.mod_lt _ (by omega)
              have hsig_lt := hSigLt j hj_n hj_ia
              have h0 := hAdj2 (sig j) (by omega)
              rw [hLen2, hSt, hE2_sig j hj_n hj_ia, hE2_sig j1 hj1_lt hj1_ne,
                  hV2_sig j1 hj1_lt hj1_ne] at h0
              rw [hLen1]
              exact h0
        · intro j₁ hj₁ j₂ hj₂ hj_ne hj12 hj21
          have hj₁_n : j₁ < n := by omega
          have hj₂_n : j₂ < n := by omega
          have hDisjAC : ∀ m < V₁.length,
              m ≠ ia → (ia + 1) % V₁.length ≠ m → (m + 1) % V₁.length ≠ ia →
              Disjoint (segment ℝ A C) (edgeOf V₁ m) := by
            intro m hm hm_ia hia1_m hm1_ia
            have hm_nx : m ≠ ia + 1 := by
              rw [hLen1, Nat.mod_eq_of_lt (by omega)] at hia1_m; exact hia1_m.symm
            have hm_pr : m ≠ iprev := by
              rintro rfl; apply hm1_ia; rw [hLen1, hiprev_next]
            exact (Disjoint.mono_right (segment_subset_convexHull (by simp) (by simp))
              (hNonIncDisj m (by omega) hm_ia hm_pr hm_nx)).symm
          by_cases hc1 : j₁ = ia
          · rw [hc1, hE1_ia]
            exact hDisjAC j₂ hj₂ (by omega) (by rwa [← hc1]) (by rwa [← hc1])
          · by_cases hc2 : j₂ = ia
            · rw [hc2, hE1_ia]
              exact (hDisjAC j₁ hj₁ (by omega) (by rwa [← hc2]) (by rwa [← hc2])).symm
            · rw [← hE2_sig j₁ hj₁_n hc1, ← hE2_sig j₂ hj₂_n hc2]
              have hne_sig : sig j₁ ≠ sig j₂ :=
                fun h => hj_ne (hSigInj j₁ hj₁_n j₂ hj₂_n hc1 hc2 h)
              have h12_sig : (sig j₁ + 1) % V₂.length ≠ sig j₂ := by
                rw [hLen2]; intro hEq
                exact hj12 (by rw [hLen1]; exact ((hSigAdjIff j₁ hj₁_n j₂ hj₂_n hc1 hc2).mp hEq).2)
              have h21_sig : (sig j₂ + 1) % V₂.length ≠ sig j₁ := by
                rw [hLen2]; intro hEq
                exact hj21 (by rw [hLen1]; exact ((hSigAdjIff j₂ hj₂_n j₁ hj₁_n hc2 hc1).mp hEq).2)
              have hs1 := hSigLt j₁ hj₁_n hc1
              have hs2 := hSigLt j₂ hj₂_n hc2
              exact hDisj2 (sig j₁) (by omega) (sig j₂) (by omega) hne_sig h12_sig h21_sig
    have hClone : ∀ L : List ZipperZPt3, zipperCloneSpine L = some L := by
      intro L
      induction L with
      | nil => rfl
      | cons p rest ih =>
          rcases p with ⟨x, y, z⟩
          simp [zipperCloneSpine, ih]
    have hEraseInv : ∀ (ia : ℕ) (V : List ZipperZPt3) (hia : ia + 3 ≤ V.length),
        V = zipperInsertAfter ia (V[ia + 1]'(by omega)) (zipperEraseAfter ia V) := by
      intro ia
      induction ia with
      | zero =>
          intro V hia
          rcases V with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> try (simp at hia)
          rfl
      | succ ia ih =>
          intro V hia
          rcases V with _ | ⟨v, rest⟩
          · simp at hia
          · simp only [zipperEraseAfter, zipperInsertAfter, List.getElem_cons_succ]
            exact congrArg (v :: ·) (ih rest (by simp at hia; omega))
    have hOneMoveSound : ∀ (V W V' : List ZipperZPt3) (isExp : Bool) (ia : ℕ) (b_pt : ZipperZPt3),
        zipperApplyOneMoveQ256 V isExp ia b_pt W = some V' →
        SegmentSimple (V.map q256ToR3) →
        SegmentSimple (W.map q256ToR3) →
        Disjoint (plPolyImage (V.map q256ToR3)) rbgTorus3 →
        Disjoint (plPolyImage (W.map q256ToR3)) rbgTorus3 →
        Disjoint (plPolyImage (V.map q256ToR3)) (plPolyImage (W.map q256ToR3)) →
        SegmentSimple (V'.map q256ToR3) ∧
        Disjoint (plPolyImage (V'.map q256ToR3)) rbgTorus3 ∧
        Disjoint (plPolyImage (V'.map q256ToR3)) (plPolyImage (W.map q256ToR3)) ∧
        AvoidPLStep (rbgTorus3 ∪ plPolyImage (W.map q256ToR3)) (V.map q256ToR3) (V'.map q256ToR3) := by
      intro V W V' isExp ia b_pt hMove hSV hSW hTV hTW hVW
      unfold zipperApplyOneMoveQ256 at hMove
      cases isExp
      · simp only [Bool.false_eq_true, ↓reduceIte] at hMove
        split_ifs at hMove with hCond
        rw [hClone] at hMove
        dsimp only at hMove
        split_ifs at hMove with hTri
        injection hMove with hV'_eq
        subst hV'_eq
        have hCond12 := hAnd hCond
        have hCond1 := hAnd hCond12.1
        have hia3 : ia + 3 ≤ V.length := of_decide_eq_true hCond1.2
        have hb_eq : V[ia + 1]'(by omega) = b_pt := by
          have hbeq := hCond12.2
          rw [hGetD_lt V (ia + 1) (0, 0, 0) (by omega), beq_iff_eq] at hbeq
          exact hbeq
        have hV_ins : V = zipperInsertAfter ia b_pt (zipperEraseAfter ia V) := by
          rw [← hb_eq]; exact hEraseInv ia V hia3
        obtain ⟨hElem, hIff⟩ := hTriStepCore (zipperEraseAfter ia V) ia b_pt W hTri
        rw [← hV_ins] at hElem hIff
        have hDisjV_av : Disjoint (plPolyImage (V.map q256ToR3)) (rbgTorus3 ∪ plPolyImage (W.map q256ToR3)) :=
          Set.disjoint_union_right.mpr ⟨hTV, hVW⟩
        obtain ⟨hSV', hDisjV'_av⟩ := hIff.mpr ⟨hSV, hDisjV_av⟩
        have hDV' := Set.disjoint_union_right.mp hDisjV'_av
        exact ⟨hSV', hDV'.1, hDV'.2,
          ⟨hSegToSimp _ hSV, hSegToSimp _ hSV', hDisjV_av, hDisjV'_av,
           Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hElem))))⟩⟩
      · simp only [↓reduceIte] at hMove
        split_ifs at hMove with hCond
        rw [hClone, Option.some.injEq] at hMove
        subst hMove
        have hTri := (hAnd hCond).2
        obtain ⟨hElem, hIff⟩ := hTriStepCore V ia b_pt W hTri
        have hDisjV_av : Disjoint (plPolyImage (V.map q256ToR3)) (rbgTorus3 ∪ plPolyImage (W.map q256ToR3)) :=
          Set.disjoint_union_right.mpr ⟨hTV, hVW⟩
        obtain ⟨hSV', hDisjV'_av⟩ := hIff.mp ⟨hSV, hDisjV_av⟩
        have hDV' := Set.disjoint_union_right.mp hDisjV'_av
        exact ⟨hSV', hDV'.1, hDV'.2,
          ⟨hSegToSimp _ hSV, hSegToSimp _ hSV', hDisjV_av, hDisjV'_av,
           Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hElem))))⟩⟩
    have hReplayAppend : ∀ (m₁ m₂ : List (Bool × Bool × ℕ × ZipperZPt3)) (B₀ G₀ : List ZipperZPt3),
        zipperReplayStepsQ256 B₀ G₀ (m₁ ++ m₂) =
          match zipperReplayStepsQ256 B₀ G₀ m₁ with
          | some (B₁, G₁) => zipperReplayStepsQ256 B₁ G₁ m₂
          | none => none := by
      intro m₁
      induction m₁ with
      | nil => intro m₂ B₀ G₀; rfl
      | cons mv rest ih =>
          intro m₂ B₀ G₀
          rcases mv with ⟨isB, isExp, ia, b_pt⟩
          simp only [List.cons_append, zipperReplayStepsQ256]
          split_ifs
          · cases zipperApplyOneMoveQ256 B₀ isExp ia b_pt G₀ with
            | none => rfl
            | some B' => exact ih m₂ B' G₀
          · cases zipperApplyOneMoveQ256 G₀ isExp ia b_pt B₀ with
            | none => rfl
            | some G' => exact ih m₂ B₀ G'
    have hTreeEq : ∀ (k : ℕ) (B G : List ZipperZPt3) (moves : List (Bool × Bool × ℕ × ZipperZPt3)),
        zipperReplayTree k B G moves = zipperReplayStepsQ256 B G moves := by
      intro k
      induction k with
      | zero => intro B G moves; cases moves <;> rfl
      | succ k ih =>
          intro B G moves
          cases moves with
          | nil => rfl
          | cons mv ms =>
              unfold zipperReplayTree
              split_ifs with hle
              · rfl
              · dsimp only
                let half := (mv :: ms).length / 2
                rw [ih B G ((mv :: ms).take half)]
                conv_rhs => rw [← List.take_append_drop half (mv :: ms), hReplayAppend]
                cases zipperReplayStepsQ256 B G ((mv :: ms).take half) with
                | none => rfl
                | some p =>
                    rcases p with ⟨B_mid, G_mid⟩
                    exact ih B_mid G_mid ((mv :: ms).drop half)
    have hStepsSound : ∀ (moves : List (Bool × Bool × ℕ × ZipperZPt3)) (B G B_end G_end : List ZipperZPt3),
        zipperReplayStepsQ256 B G moves = some (B_end, G_end) →
        SegmentSimple (B.map q256ToR3) →
        SegmentSimple (G.map q256ToR3) →
        Disjoint (plPolyImage (B.map q256ToR3)) rbgTorus3 →
        Disjoint (plPolyImage (G.map q256ToR3)) rbgTorus3 →
        Disjoint (plPolyImage (B.map q256ToR3)) (plPolyImage (G.map q256ToR3)) →
        Relation.ReflTransGen ZipperTwoPolyAvoidStep
          (B.map q256ToR3, G.map q256ToR3) (B_end.map q256ToR3, G_end.map q256ToR3) := by
      intro moves
      induction moves with
      | nil =>
          intro B G B_end G_end hEq _ _ _ _ _
          simp only [zipperReplayStepsQ256, Option.some.injEq, Prod.mk.injEq] at hEq
          rcases hEq with ⟨rfl, rfl⟩
          exact Relation.ReflTransGen.refl
      | cons mv rest ih =>
          rcases mv with ⟨isB, isExp, ia, b_pt⟩
          intro B G B_end G_end hEq hSB hSG hTB hTG hBG
          simp only [zipperReplayStepsQ256] at hEq
          cases isB
          · simp only [Bool.false_eq_true, ↓reduceIte] at hEq
            cases hM : zipperApplyOneMoveQ256 G isExp ia b_pt B with
            | none => simp [hM] at hEq
            | some G' =>
                rw [hM] at hEq
                obtain ⟨hSG', hTG', hG'B, hStepG⟩ :=
                  hOneMoveSound G B G' isExp ia b_pt hM hSG hSB hTG hTB hBG.symm
                have hTwo : ZipperTwoPolyAvoidStep (B.map q256ToR3, G.map q256ToR3)
                    (B.map q256ToR3, G'.map q256ToR3) :=
                  Or.inr ⟨rfl, hSegToSimp _ hSB, hTB, hStepG⟩
                exact Relation.ReflTransGen.head hTwo
                  (ih B G' B_end G_end hEq hSB hSG' hTB hTG' hG'B.symm)
          · simp only [↓reduceIte] at hEq
            cases hM : zipperApplyOneMoveQ256 B isExp ia b_pt G with
            | none => simp [hM] at hEq
            | some B' =>
                rw [hM] at hEq
                obtain ⟨hSB', hTB', hB'G, hStepB⟩ :=
                  hOneMoveSound B G B' isExp ia b_pt hM hSB hSG hTB hTG hBG
                have hTwo : ZipperTwoPolyAvoidStep (B.map q256ToR3, G.map q256ToR3)
                    (B'.map q256ToR3, G.map q256ToR3) :=
                  Or.inl ⟨rfl, hSegToSimp _ hSG, hTG, hStepB⟩
                exact Relation.ReflTransGen.head hTwo
                  (ih B' G B_end G_end hEq hSB' hSG hTB' hTG hB'G)
    intro B_start G_start B_end G_end moves1 moves2 hFull
    unfold zipperReplayTwoPartsQ256 at hFull
    simp only [Bool.and_eq_true, and_assoc] at hFull
    rcases hFull with ⟨hSegB0, hSegG0, hAvB0, hAvG0, hDisj0, hRun⟩
    have hSB0 := hSegSimpZ B_start hSegB0
    have hSG0 := hSegSimpZ G_start hSegG0
    have hTB0 := hPolyAvZ B_start hAvB0
    have hTG0 := hPolyAvZ G_start hAvG0
    have hB0_ge3 : 3 ≤ B_start.length := by have := hSB0.1; simp only [List.length_map] at this; exact this
    have hG0_ge3 : 3 ≤ G_start.length := by have := hSG0.1; simp only [List.length_map] at this; exact this
    have hBG0 := hPolysDisjZ B_start G_start hB0_ge3 hG0_ge3 hDisj0
    rw [hTreeEq] at hRun
    cases hR1 : zipperReplayStepsQ256 B_start G_start moves1 with
    | none => simp [hR1] at hRun
    | some p_mid =>
        rcases p_mid with ⟨B_mid, G_mid⟩
        rw [hR1] at hRun
        dsimp only at hRun
        rw [hTreeEq, beq_iff_eq] at hRun
        have hTot : zipperReplayStepsQ256 B_start G_start (moves1 ++ moves2) = some (B_end, G_end) := by
          rw [hReplayAppend, hR1]
          exact hRun
        exact hStepsSound (moves1 ++ moves2) B_start G_start B_end G_end hTot hSB0 hSG0 hTB0 hTG0 hBG0
  have hFamilyToKnot : ∀ (f : ℝ → R3),
      IsSmoothKnotFamily (fun _ θ => f θ) →
      ∃ K : Knot, K.curve = f := by
    intro f hf
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => ((0 : ℝ), θ)) :=
      contDiff_const.prodMk contDiff_id
    exact ⟨{
      curve := f
      smooth := hf.1.comp h1
      periodic := hf.2.1 0 h0_mem
      injOn := hf.2.2.1 0 h0_mem
      immersion := hf.2.2.2 0 h0_mem
    }, rfl⟩
  have hMkConstKnot : ∀ (L : List R3) (n : ℕ) (ε₀ : ℝ),
      L.length = n → IsSimplePoly L → ValidRoundingRadius L ε₀ →
      ∃ K : Knot, K.curve = smoothCornerRound L ε₀ := by
    intro L n ε₀ hL hSimp hVal
    have hLen : ∀ _ : ℝ, L.length = n := fun _ => hL
    have hFam : IsSmoothKnotFamily (fun _ θ => smoothCornerRound L ε₀ θ) :=
      parametric_corner_round_knot_family n (fun _ => L) (fun _ => ε₀) hLen
        (fun i => by
          have heq :
              (fun t : ℝ => ((fun _ : ℝ => L) t)[i.val]'(by rw [hLen t]; exact i.isLt)) =
              (fun _ : ℝ => L[i.val]'(by rw [hL]; exact i.isLt)) := by
            funext _; rfl
          rw [heq]; exact contDiff_const)
        contDiff_const
        (fun _ => ⟨hVal.2.1, hVal.2.2.1⟩)
        (fun _ _ => hSimp)
        (fun _ _ => hVal)
    exact hFamilyToKnot (smoothCornerRound L ε₀) hFam
  have hMkKnot : ∀ (L : List R3) (ε₀ : ℝ),
      IsSimplePoly L → ValidRoundingRadius L ε₀ →
      ∃ K : Knot, K.curve = smoothCornerRound L ε₀ :=
    fun L ε₀ hSimp hVal => hMkConstKnot L L.length ε₀ rfl hSimp hVal
  have hTwoPolyLift :
      ∀ (B_start G_start B_end G_end : List R3)
        (εB_start εG_start εB_end εG_end : ℝ)
        (KB_start KG_start KB_end KG_end : Knot),
        Relation.ReflTransGen ZipperTwoPolyAvoidStep (B_start, G_start) (B_end, G_end) →
        ZipperValidRoundedLinkPair B_start G_start εB_start εG_start KB_start KG_start →
        ZipperValidRoundedLinkPair B_end G_end εB_end εG_end KB_end KG_end →
        RBGAnnulusChain KB_start (-2) KG_start 0 KB_end (-2) KG_end 0 := by
    intro B_start G_start B_end G_end εB_start εG_start εB_end εG_end KB_start KG_start KB_end KG_end
      hChain hStart hEnd
    have hClosedPoly : ∀ V : List R3, 3 ≤ V.length → IsClosed (plPolyImage V) :=
      fun V hV => (hClause1 V hV).2
    obtain ⟨hTRange, hTShrink, hTAvoid, _⟩ := corner_round_avoidance_and_radius_tools
    have hChain_trans : ∀ {B₁ G₁ B₂ G₂ B₃ G₃ : Knot} {b₁ g₁ b₂ g₂ b₃ g₃ : ℤ},
        RBGAnnulusChain B₁ b₁ G₁ g₁ B₂ b₂ G₂ g₂ →
        RBGAnnulusChain B₂ b₂ G₂ g₂ B₃ b₃ G₃ g₃ →
        RBGAnnulusChain B₁ b₁ G₁ g₁ B₃ b₃ G₃ g₃ := by
      intro B₁ G₁ B₂ G₂ B₃ G₃ b₁ g₁ b₂ g₂ b₃ g₃ h₁ h₂
      induction h₁ with
      | refl => exact h₂
      | step _ _ _ _ _ _ _ _ _ _ _ _ hStep _ ih =>
          exact RBGAnnulusChain.step _ _ _ _ _ _ _ _ _ _ _ _ hStep (ih h₂)
    have hClosedTorus : IsClosed rbgTorus3 := by
      have hCoord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) := fun i =>
        (continuous_apply i).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous
      have hR2 : Continuous (fun x : R3 => (x 0) ^ 2 + (x 1) ^ 2) :=
        ((hCoord 0).pow 2).add ((hCoord 1).pow 2)
      exact (isClosed_le continuous_const hR2).inter
        ((isClosed_le hR2 continuous_const).inter
          (isClosed_le (hCoord 2).abs continuous_const))
    have hClosedKnot : ∀ K : Knot, IsClosed (Set.range K.curve) := by
      intro K
      have hPerNat : ∀ (n : ℕ) (θ : ℝ), K.curve (θ + (n : ℝ) * (2 * Real.pi)) = K.curve θ := by
        intro n
        induction n with
        | zero => intro θ; simp
        | succ n ih =>
            intro θ
            push_cast
            rw [show θ + ((n : ℝ) + 1) * (2 * Real.pi) =
              (θ + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi by ring, K.periodic, ih]
      have hPerInt : ∀ (m : ℤ) (θ : ℝ), K.curve (θ + (m : ℝ) * (2 * Real.pi)) = K.curve θ := by
        intro m θ
        cases m with
        | ofNat n => exact hPerNat n θ
        | negSucc n =>
            have h1 := hPerNat (n + 1) (θ + (Int.negSucc n : ℝ) * (2 * Real.pi))
            have h2 : (θ + (Int.negSucc n : ℝ) * (2 * Real.pi)) + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) = θ := by
              push_cast; ring
            rw [h2] at h1
            exact h1.symm
      have hEqImg : Set.range K.curve = K.curve '' Set.Icc (0 : ℝ) (2 * Real.pi) := by
        apply Set.Subset.antisymm
        · rintro y ⟨θ, rfl⟩
          let p : ℝ := 2 * Real.pi
          have hp : 0 < p := by positivity
          let m : ℤ := Int.floor (θ / p)
          let θ₀ : ℝ := θ - (m : ℝ) * p
          have h0 : 0 ≤ θ₀ := by
            have hle : (m : ℝ) * p ≤ (θ / p) * p :=
              mul_le_mul_of_nonneg_right (Int.floor_le (θ / p)) hp.le
            rw [div_mul_cancel₀ θ hp.ne'] at hle
            linarith
          have h1 : θ₀ ≤ p := by
            have hlt : (θ / p) * p < ((m : ℝ) + 1) * p :=
              mul_lt_mul_of_pos_right (Int.lt_floor_add_one (θ / p)) hp
            rw [div_mul_cancel₀ θ hp.ne'] at hlt
            linarith
          refine ⟨θ₀, ⟨h0, h1⟩, ?_⟩
          have hθ : θ = θ₀ + (m : ℝ) * p := by ring
          conv_rhs => rw [hθ]
          exact (hPerInt m θ₀).symm
        · exact Set.image_subset_range _ _
      rw [hEqImg]
      exact (isCompact_Icc.image K.smooth.continuous).isClosed
    have hClosedCorners : ∀ (V : List R3) (ε : ℝ), IsClosed (⋃ k : Fin V.length, cornerTri V ε k) :=
      fun V ε => isClosed_iUnion_of_finite (fun _ => (Set.toFinite _).isClosed_convexHull ℝ)
    have hPairSymm : ∀ {B G : List R3} {εB εG : ℝ} {KB KG : Knot},
        ZipperValidRoundedLinkPair B G εB εG KB KG →
        ZipperValidRoundedLinkPair G B εG εB KG KB := by
      rintro B G εB εG KB KG ⟨hSB, hSG, hTB, hTG, hBG, hVB, hVG, hKB, hKG, hCB, hCG, hCBG⟩
      exact ⟨hSG, hSB, hTG, hTB, hBG.symm, hVG, hVB, hKG, hKB, hCG, hCB, fun j k => (hCBG k j).symm⟩
    have hRangeSub : ∀ {V : List R3} {ε : ℝ} {K : Knot},
        ValidRoundingRadius V ε → K.curve = smoothCornerRound V ε →
        Set.range K.curve ⊆ plPolyImage V ∪ ⋃ k : Fin V.length, cornerTri V ε k := by
      intro V ε K hVal hEq
      rw [hEq]
      exact hTRange V ε hVal.1 hVal.2.1 hVal.2.2.1
    have hIsoFixedImg : ∀ (Ψ : AmbientIsotopy) (S A : Set R3),
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ A, Ψ.H t x = x) →
        S ⊆ A → Ψ.H 1 '' S = S := by
      intro Ψ S A hFix hSub
      have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rwa [hFix 1 h1 x (hSub hx)]
      · intro hy
        exact ⟨y, hy, hFix 1 h1 y (hSub hy)⟩
    have hReconcileV : ∀ {V W : List R3} {ε₁ ε₂ εW : ℝ} {KV₁ KV₂ KW : Knot},
        ZipperValidRoundedLinkPair V W ε₁ εW KV₁ KW →
        ZipperValidRoundedLinkPair V W ε₂ εW KV₂ KW →
        ∃ Ψ : AmbientIsotopy,
          (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ rbgTorus3 ∪ Set.range KW.curve, Ψ.H t x = x) ∧
          Ψ.H 1 '' Set.range KV₁.curve = Set.range KV₂.curve := by
      intro V W ε₁ ε₂ εW KV₁ KV₂ KW hP1 hP2
      rcases hP1 with ⟨hSV, hSW, hTV, hTW, hVW, hVV1, hVW1, hKV1, hKW1, hCV1, hCW1, hCVW1⟩
      rcases hP2 with ⟨_, _, _, _, _, hVV2, _, hKV2, _, hCV2, _, hCVW2⟩
      let avoid := rbgTorus3 ∪ Set.range KW.curve
      have hKW_sub : Set.range KW.curve ⊆ plPolyImage W ∪ ⋃ j : Fin W.length, cornerTri W εW j :=
        hRangeSub hVW1 hKW1
      have hClosedAvoid : IsClosed avoid := hClosedTorus.union (hClosedKnot KW)
      let PV : PLKnot := ⟨V, hSV.1⟩
      have hDisjV : Disjoint (plPolyImage V) avoid := by
        refine Set.disjoint_union_right.mpr ⟨hTV, ?_⟩
        refine Disjoint.mono_right hKW_sub (Set.disjoint_union_right.mpr ⟨hVW, ?_⟩)
        exact Set.disjoint_iUnion_right.mpr (fun j =>
          (Set.disjoint_union_right.mp (hCW1 j)).2.symm)
      have hDisjC1 : ∀ k : Fin V.length, Disjoint (cornerTri V ε₁ k) avoid := by
        intro k
        have hk := Set.disjoint_union_right.mp (hCV1 k)
        refine Set.disjoint_union_right.mpr ⟨hk.1, ?_⟩
        exact Disjoint.mono_right hKW_sub (Set.disjoint_union_right.mpr
          ⟨hk.2, Set.disjoint_iUnion_right.mpr (fun j => hCVW1 k j)⟩)
      have hDisjC2 : ∀ k : Fin V.length, Disjoint (cornerTri V ε₂ k) avoid := by
        intro k
        have hk := Set.disjoint_union_right.mp (hCV2 k)
        refine Set.disjoint_union_right.mpr ⟨hk.1, ?_⟩
        exact Disjoint.mono_right hKW_sub (Set.disjoint_union_right.mpr
          ⟨hk.2, Set.disjoint_iUnion_right.mpr (fun j => hCVW2 k j)⟩)
      have hPV : PV.IsSimple := fun s t hs ht heq => hSV.2 s hs t ht heq
      exact hAvoidIso avoid hClosedAvoid PV PV hPV hPV hDisjV Relation.ReflTransGen.refl
        ε₁ ε₂ hVV1 hVV2 hDisjC1 hDisjC2 KV₁ KV₂ hKV1 hKV2
    have hLiftOneComp : ∀ {V₁ V₂ W : List R3} {εV₁ εW : ℝ} {KV₁ KW : Knot},
        ZipperValidRoundedLinkPair V₁ W εV₁ εW KV₁ KW →
        AvoidPLStep (rbgTorus3 ∪ plPolyImage W) V₁ V₂ →
        ∃ (εV₂ εW' : ℝ) (KV₂ KW' : Knot) (Ψ₁ Ψ₂ : AmbientIsotopy),
          ZipperValidRoundedLinkPair V₂ W εV₂ εW' KV₂ KW' ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ rbgTorus3 ∪ Set.range KV₁.curve, Ψ₁.H t x = x) ∧
          Ψ₁.H 1 '' Set.range KW.curve = Set.range KW'.curve ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ rbgTorus3 ∪ Set.range KW'.curve, Ψ₂.H t x = x) ∧
          Ψ₂.H 1 '' Set.range KV₁.curve = Set.range KV₂.curve := by
      intro V₁ V₂ W εV₁ εW KV₁ KW hPair hStep
      have hEnvelope : ∃ T_step : Set R3,
          IsClosed T_step ∧
          plPolyImage V₁ ⊆ T_step ∧
          plPolyImage V₂ ⊆ T_step ∧
          Disjoint T_step rbgTorus3 ∧
          Disjoint (plPolyImage W) T_step ∧
          (∀ S : Set R3, Disjoint T_step S → AvoidPLStep (rbgTorus3 ∪ S) V₁ V₂) := by
        rcases hStep with ⟨hSV1, hSV2, hDV1, hDV2, hKind⟩
        have hDV1' := Set.disjoint_union_right.mp hDV1
        have hDV2' := Set.disjoint_union_right.mp hDV2
        rcases hKind with hCyc | hRev | hSub1 | hSub2 | hExp1 | hExp2
        · refine ⟨plPolyImage V₁ ∪ plPolyImage V₂,
            (hClosedPoly V₁ hSV1.1).union (hClosedPoly V₂ hSV2.1),
            Set.subset_union_left, Set.subset_union_right,
            Set.disjoint_union_left.mpr ⟨hDV1'.1, hDV2'.1⟩,
            Set.disjoint_union_right.mpr ⟨hDV1'.2.symm, hDV2'.2.symm⟩, ?_⟩
          intro S hDS
          have hDS' := Set.disjoint_union_left.mp hDS
          exact ⟨hSV1, hSV2,
            Set.disjoint_union_right.mpr ⟨hDV1'.1, hDS'.1⟩,
            Set.disjoint_union_right.mpr ⟨hDV2'.1, hDS'.2⟩,
            Or.inl hCyc⟩
        · refine ⟨plPolyImage V₁ ∪ plPolyImage V₂,
            (hClosedPoly V₁ hSV1.1).union (hClosedPoly V₂ hSV2.1),
            Set.subset_union_left, Set.subset_union_right,
            Set.disjoint_union_left.mpr ⟨hDV1'.1, hDV2'.1⟩,
            Set.disjoint_union_right.mpr ⟨hDV1'.2.symm, hDV2'.2.symm⟩, ?_⟩
          intro S hDS
          have hDS' := Set.disjoint_union_left.mp hDS
          exact ⟨hSV1, hSV2,
            Set.disjoint_union_right.mpr ⟨hDV1'.1, hDS'.1⟩,
            Set.disjoint_union_right.mpr ⟨hDV2'.1, hDS'.2⟩,
            Or.inr (Or.inl hRev)⟩
        · refine ⟨plPolyImage V₁ ∪ plPolyImage V₂,
            (hClosedPoly V₁ hSV1.1).union (hClosedPoly V₂ hSV2.1),
            Set.subset_union_left, Set.subset_union_right,
            Set.disjoint_union_left.mpr ⟨hDV1'.1, hDV2'.1⟩,
            Set.disjoint_union_right.mpr ⟨hDV1'.2.symm, hDV2'.2.symm⟩, ?_⟩
          intro S hDS
          have hDS' := Set.disjoint_union_left.mp hDS
          exact ⟨hSV1, hSV2,
            Set.disjoint_union_right.mpr ⟨hDV1'.1, hDS'.1⟩,
            Set.disjoint_union_right.mpr ⟨hDV2'.1, hDS'.2⟩,
            Or.inr (Or.inr (Or.inl hSub1))⟩
        · refine ⟨plPolyImage V₁ ∪ plPolyImage V₂,
            (hClosedPoly V₁ hSV1.1).union (hClosedPoly V₂ hSV2.1),
            Set.subset_union_left, Set.subset_union_right,
            Set.disjoint_union_left.mpr ⟨hDV1'.1, hDV2'.1⟩,
            Set.disjoint_union_right.mpr ⟨hDV1'.2.symm, hDV2'.2.symm⟩, ?_⟩
          intro S hDS
          have hDS' := Set.disjoint_union_left.mp hDS
          exact ⟨hSV1, hSV2,
            Set.disjoint_union_right.mpr ⟨hDV1'.1, hDS'.1⟩,
            Set.disjoint_union_right.mpr ⟨hDV2'.1, hDS'.2⟩,
            Or.inr (Or.inr (Or.inr (Or.inl hSub2)))⟩
        · rcases hExp1 with ⟨L₁, A, B, C, L₂, hEq1, hEq2, hNonCol, hInt, hDTri⟩
          have hDTri' := Set.disjoint_union_right.mp hDTri
          refine ⟨(plPolyImage V₁ ∪ plPolyImage V₂) ∪ convexHull ℝ ({A, B, C} : Set R3),
            ((hClosedPoly V₁ hSV1.1).union (hClosedPoly V₂ hSV2.1)).union
              ((Set.toFinite _).isClosed_convexHull ℝ),
            Set.subset_union_of_subset_left Set.subset_union_left _,
            Set.subset_union_of_subset_left Set.subset_union_right _,
            Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr ⟨hDV1'.1, hDV2'.1⟩, hDTri'.1⟩,
            Set.disjoint_union_right.mpr
              ⟨Set.disjoint_union_right.mpr ⟨hDV1'.2.symm, hDV2'.2.symm⟩, hDTri'.2.symm⟩, ?_⟩
          intro S hDS
          have hDS12 := Set.disjoint_union_left.mp (Set.disjoint_union_left.mp hDS).1
          have hDSTri := (Set.disjoint_union_left.mp hDS).2
          exact ⟨hSV1, hSV2,
            Set.disjoint_union_right.mpr ⟨hDV1'.1, hDS12.1⟩,
            Set.disjoint_union_right.mpr ⟨hDV2'.1, hDS12.2⟩,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨L₁, A, B, C, L₂, hEq1, hEq2, hNonCol, hInt,
                Set.disjoint_union_right.mpr ⟨hDTri'.1, hDSTri⟩⟩))))⟩
        · rcases hExp2 with ⟨L₁, A, B, C, L₂, hEq2, hEq1, hNonCol, hInt, hDTri⟩
          have hDTri' := Set.disjoint_union_right.mp hDTri
          refine ⟨(plPolyImage V₁ ∪ plPolyImage V₂) ∪ convexHull ℝ ({A, B, C} : Set R3),
            ((hClosedPoly V₁ hSV1.1).union (hClosedPoly V₂ hSV2.1)).union
              ((Set.toFinite _).isClosed_convexHull ℝ),
            Set.subset_union_of_subset_left Set.subset_union_left _,
            Set.subset_union_of_subset_left Set.subset_union_right _,
            Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr ⟨hDV1'.1, hDV2'.1⟩, hDTri'.1⟩,
            Set.disjoint_union_right.mpr
              ⟨Set.disjoint_union_right.mpr ⟨hDV1'.2.symm, hDV2'.2.symm⟩, hDTri'.2.symm⟩, ?_⟩
          intro S hDS
          have hDS12 := Set.disjoint_union_left.mp (Set.disjoint_union_left.mp hDS).1
          have hDSTri := (Set.disjoint_union_left.mp hDS).2
          exact ⟨hSV1, hSV2,
            Set.disjoint_union_right.mpr ⟨hDV1'.1, hDS12.1⟩,
            Set.disjoint_union_right.mpr ⟨hDV2'.1, hDS12.2⟩,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨L₁, A, B, C, L₂, hEq2, hEq1, hNonCol, hInt,
                Set.disjoint_union_right.mpr ⟨hDTri'.1, hDSTri⟩⟩))))⟩
      obtain ⟨T_step, hClosedT, hV1_subT, hV2_subT, hDT_tor, hDW_T, hUpgrade⟩ := hEnvelope
      have hSV1 : IsSimplePoly V₁ := hStep.1
      have hSV2 : IsSimplePoly V₂ := hStep.2.1
      have hSW : IsSimplePoly W := hPair.2.1
      have hTW : Disjoint (plPolyImage W) rbgTorus3 := hPair.2.2.2.1
      let avoid_W := (rbgTorus3 ∪ T_step) ∪ ⋃ k : Fin V₁.length, cornerTri V₁ εV₁ k
      have hClosed_avoidW : IsClosed avoid_W :=
        (hClosedTorus.union hClosedT).union (hClosedCorners V₁ εV₁)
      have hDisj_W_avoidW : Disjoint (plPolyImage W) avoid_W := by
        refine Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr ⟨hTW, hDW_T⟩, ?_⟩
        exact Set.disjoint_iUnion_right.mpr (fun k =>
          (Set.disjoint_union_right.mp (hPair.2.2.2.2.2.2.2.2.2.1 k)).2.symm)
      obtain ⟨εW_mid, hValW_mid, hDisjW_mid⟩ :=
        hTAvoid avoid_W hClosed_avoidW W hSW hDisj_W_avoidW
      let εW' : ℝ := min εW εW_mid
      have hEpsW'_pos : 0 < εW' := lt_min hPair.2.2.2.2.2.2.1.2.1 hValW_mid.2.1
      obtain ⟨hValW', hSubW_old⟩ :=
        hTShrink W εW εW' hPair.2.2.2.2.2.2.1 hEpsW'_pos (min_le_left _ _)
      obtain ⟨_, hSubW_mid⟩ :=
        hTShrink W εW_mid εW' hValW_mid hEpsW'_pos (min_le_right _ _)
      obtain ⟨KW', hKW'_eq⟩ := hMkKnot W εW' hSW hValW'
      have hPairW' : ZipperValidRoundedLinkPair V₁ W εV₁ εW' KV₁ KW' := by
        refine ⟨hPair.1, hPair.2.1, hPair.2.2.1, hPair.2.2.2.1, hPair.2.2.2.2.1,
          hPair.2.2.2.2.2.1, hValW', hPair.2.2.2.2.2.2.2.1, hKW'_eq,
          hPair.2.2.2.2.2.2.2.2.2.1,
          fun j => Disjoint.mono_left (hSubW_old j) (hPair.2.2.2.2.2.2.2.2.2.2.1 j),
          fun k j => Disjoint.mono_right (hSubW_old j) (hPair.2.2.2.2.2.2.2.2.2.2.2 k j)⟩
      obtain ⟨Ψ₁, hFix₁, hImg₁⟩ :=
        hReconcileV (hPairSymm hPair) (hPairSymm hPairW')
      have hKW'_sub : Set.range KW'.curve ⊆ plPolyImage W ∪ ⋃ j : Fin W.length, cornerTri W εW' j :=
        hRangeSub hValW' hKW'_eq
      have hDisj_T_KW' : Disjoint T_step (Set.range KW'.curve) := by
        refine Disjoint.mono_right hKW'_sub (Set.disjoint_union_right.mpr ⟨hDW_T.symm, ?_⟩)
        refine Set.disjoint_iUnion_right.mpr (fun j => ?_)
        have hmid := (Set.disjoint_union_right.mp (Set.disjoint_union_right.mp (hDisjW_mid j)).1).2
        exact (Disjoint.mono_left (hSubW_mid j) hmid).symm
      have hStepKW' : AvoidPLStep (rbgTorus3 ∪ Set.range KW'.curve) V₁ V₂ :=
        hUpgrade (Set.range KW'.curve) hDisj_T_KW'
      let avoid_V2 := (rbgTorus3 ∪ plPolyImage W) ∪ ⋃ j : Fin W.length, cornerTri W εW' j
      have hClosed_avoidV2 : IsClosed avoid_V2 :=
        (hClosedTorus.union (hClosedPoly W hSW.1)).union (hClosedCorners W εW')
      have hDisj_V2_avoidV2 : Disjoint (plPolyImage V₂) avoid_V2 := by
        refine Set.disjoint_union_right.mpr ⟨hStep.2.2.2.1, ?_⟩
        refine Set.disjoint_iUnion_right.mpr (fun j => ?_)
        have hmid := (Set.disjoint_union_right.mp (Set.disjoint_union_right.mp (hDisjW_mid j)).1).2
        exact Disjoint.mono_left hV2_subT (Disjoint.mono_left (hSubW_mid j) hmid).symm
      obtain ⟨εV₂, hValV₂, hDisjV₂⟩ :=
        hTAvoid avoid_V2 hClosed_avoidV2 V₂ hSV2 hDisj_V2_avoidV2
      obtain ⟨KV₂, hKV₂_eq⟩ := hMkKnot V₂ εV₂ hSV2 hValV₂
      let avoid₂ := rbgTorus3 ∪ Set.range KW'.curve
      have hAvoid2_sub : avoid₂ ⊆ avoid_V2 := by
        intro x hx
        rcases hx with hxT | hxK
        · exact Or.inl (Or.inl hxT)
        · rcases hKW'_sub hxK with hxW | hxC
          · exact Or.inl (Or.inr hxW)
          · exact Or.inr hxC
      have hClosed_avoid2 : IsClosed avoid₂ := hClosedTorus.union (hClosedKnot KW')
      let PV₁ : PLKnot := ⟨V₁, hSV1.1⟩
      let PV₂ : PLKnot := ⟨V₂, hSV2.1⟩
      have hDisjC_V1 : ∀ k : Fin V₁.length, Disjoint (cornerTri V₁ εV₁ k) avoid₂ := by
        intro k
        refine Disjoint.mono_right hAvoid2_sub (Set.disjoint_union_right.mpr
          ⟨hPairW'.2.2.2.2.2.2.2.2.2.1 k,
           Set.disjoint_iUnion_right.mpr (fun j => hPairW'.2.2.2.2.2.2.2.2.2.2.2 k j)⟩)
      have hDisjC_V2 : ∀ k : Fin V₂.length, Disjoint (cornerTri V₂ εV₂ k) avoid₂ :=
        fun k => Disjoint.mono_right hAvoid2_sub (hDisjV₂ k)
      have hPV₁ : PV₁.IsSimple := fun s t hs ht heq => hSV1.2 s hs t ht heq
      have hPV₂ : PV₂.IsSimple := fun s t hs ht heq => hSV2.2 s hs t ht heq
      obtain ⟨Ψ₂, hFix₂, hImg₂⟩ :=
        hAvoidIso avoid₂ hClosed_avoid2 PV₁ PV₂ hPV₁ hPV₂ hStepKW'.2.2.1
          (Relation.ReflTransGen.single hStepKW') εV₁ εV₂
          hPairW'.2.2.2.2.2.1 hValV₂ hDisjC_V1 hDisjC_V2 KV₁ KV₂ hPairW'.2.2.2.2.2.2.2.1 hKV₂_eq
      have hDV2_torW := Set.disjoint_union_right.mp hStep.2.2.2.1
      have hPairOut : ZipperValidRoundedLinkPair V₂ W εV₂ εW' KV₂ KW' := by
        refine ⟨hSV2, hSW, hDV2_torW.1, hTW, hDV2_torW.2, hValV₂, hValW', hKV₂_eq, hKW'_eq,
          fun k => (Set.disjoint_union_right.mp (hDisjV₂ k)).1, ?_, ?_⟩
        · intro j
          have hmid := Set.disjoint_union_right.mp (Set.disjoint_union_right.mp (hDisjW_mid j)).1
          exact Disjoint.mono_left (hSubW_mid j)
            (Set.disjoint_union_right.mpr ⟨hmid.1, Disjoint.mono_right hV2_subT hmid.2⟩)
        · intro k j
          exact (Set.disjoint_iUnion_right.mp (Set.disjoint_union_right.mp (hDisjV₂ k)).2) j
      exact ⟨εV₂, εW', KV₂, KW', Ψ₁, Ψ₂, hPairOut, hFix₁, hImg₁, hFix₂, hImg₂⟩
    have hMakeStepB : ∀ {B₁ B₂ G : Knot} (Ψ : AmbientIsotopy),
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ rbgTorus3 ∪ Set.range G.curve, Ψ.H t x = x) →
        Ψ.H 1 '' Set.range B₁.curve = Set.range B₂.curve →
        RBGAnnulusChain B₁ (-2) G 0 B₂ (-2) G 0 := by
      intro B₁ B₂ G Ψ hFix hImgB
      have hStep : RBGAnnulusStep B₁ (-2) G 0 B₂ (-2) G 0 :=
        RBGAnnulusStep.isotopy B₁ (-2) G 0 B₂ G Ψ
          (fun t ht x hx => hFix t ht x (Or.inl hx))
          hImgB
          (hIsoFixedImg Ψ (Set.range G.curve) (rbgTorus3 ∪ Set.range G.curve) hFix Set.subset_union_right)
      exact RBGAnnulusChain.step _ _ _ _ _ _ _ _ _ _ _ _ hStep (RBGAnnulusChain.refl _ _ _ _)
    have hMakeStepG : ∀ {B G₁ G₂ : Knot} (Ψ : AmbientIsotopy),
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ rbgTorus3 ∪ Set.range B.curve, Ψ.H t x = x) →
        Ψ.H 1 '' Set.range G₁.curve = Set.range G₂.curve →
        RBGAnnulusChain B (-2) G₁ 0 B (-2) G₂ 0 := by
      intro B G₁ G₂ Ψ hFix hImgG
      have hStep : RBGAnnulusStep B (-2) G₁ 0 B (-2) G₂ 0 :=
        RBGAnnulusStep.isotopy B (-2) G₁ 0 B G₂ Ψ
          (fun t ht x hx => hFix t ht x (Or.inl hx))
          (hIsoFixedImg Ψ (Set.range B.curve) (rbgTorus3 ∪ Set.range B.curve) hFix Set.subset_union_right)
          hImgG
      exact RBGAnnulusChain.step _ _ _ _ _ _ _ _ _ _ _ _ hStep (RBGAnnulusChain.refl _ _ _ _)
    have hLiftChain : ∀ (p : List R3 × List R3),
        Relation.ReflTransGen ZipperTwoPolyAvoidStep p (B_end, G_end) →
        ∀ (εB εG : ℝ) (KB KG : Knot),
          ZipperValidRoundedLinkPair p.1 p.2 εB εG KB KG →
          ∃ (εBf εGf : ℝ) (KBf KGf : Knot),
            ZipperValidRoundedLinkPair B_end G_end εBf εGf KBf KGf ∧
            RBGAnnulusChain KB (-2) KG 0 KBf (-2) KGf 0 := by
      intro p hp
      induction hp using Relation.ReflTransGen.head_induction_on with
      | refl =>
          intro εB εG KB KG hP
          exact ⟨εB, εG, KB, KG, hP, RBGAnnulusChain.refl _ _ _ _⟩
      | head hOne _ ih =>
          intro εB εG KB KG hP
          rcases hOne with ⟨hEqG, _, _, hStepB⟩ | ⟨hEqB, _, _, hStepG⟩
          · obtain ⟨εB₂, εG', KB₂, KG', Ψ₁, Ψ₂, hP₂, hFix₁, hImg₁, hFix₂, hImg₂⟩ :=
              hLiftOneComp hP hStepB
            rw [hEqG] at hP₂
            obtain ⟨εBf, εGf, KBf, KGf, hPf, hChRest⟩ := ih εB₂ εG' KB₂ KG' hP₂
            exact ⟨εBf, εGf, KBf, KGf, hPf,
              hChain_trans (hMakeStepG Ψ₁ hFix₁ hImg₁)
                (hChain_trans (hMakeStepB Ψ₂ hFix₂ hImg₂) hChRest)⟩
          · obtain ⟨εG₂, εB', KG₂, KB', Ψ₁, Ψ₂, hP₂_sym, hFix₁, hImg₁, hFix₂, hImg₂⟩ :=
              hLiftOneComp (hPairSymm hP) hStepG
            have hP₂ := hPairSymm hP₂_sym
            rw [hEqB] at hP₂
            obtain ⟨εBf, εGf, KBf, KGf, hPf, hChRest⟩ := ih εB' εG₂ KB' KG₂ hP₂
            exact ⟨εBf, εGf, KBf, KGf, hPf,
              hChain_trans (hMakeStepB Ψ₁ hFix₁ hImg₁)
                (hChain_trans (hMakeStepG Ψ₂ hFix₂ hImg₂) hChRest)⟩
    obtain ⟨εBf, εGf, KBf, KGf, hPf, hChMain⟩ :=
      hLiftChain (B_start, G_start) hChain εB_start εG_start KB_start KG_start hStart
    let εG_min : ℝ := min εGf εG_end
    have hEpsGmin_pos : 0 < εG_min := lt_min hPf.2.2.2.2.2.2.1.2.1 hEnd.2.2.2.2.2.2.1.2.1
    obtain ⟨hValG_min, hSubGf⟩ :=
      hTShrink G_end εGf εG_min hPf.2.2.2.2.2.2.1 hEpsGmin_pos (min_le_left _ _)
    obtain ⟨_, hSubGend⟩ :=
      hTShrink G_end εG_end εG_min hEnd.2.2.2.2.2.2.1 hEpsGmin_pos (min_le_right _ _)
    obtain ⟨KG_min, hKG_min_eq⟩ := hMkKnot G_end εG_min hEnd.2.1 hValG_min
    have hP_f_min : ZipperValidRoundedLinkPair B_end G_end εBf εG_min KBf KG_min :=
      ⟨hPf.1, hPf.2.1, hPf.2.2.1, hPf.2.2.2.1, hPf.2.2.2.2.1,
       hPf.2.2.2.2.2.1, hValG_min, hPf.2.2.2.2.2.2.2.1, hKG_min_eq,
       hPf.2.2.2.2.2.2.2.2.2.1,
       fun j => Disjoint.mono_left (hSubGf j) (hPf.2.2.2.2.2.2.2.2.2.2.1 j),
       fun k j => Disjoint.mono_right (hSubGf j) (hPf.2.2.2.2.2.2.2.2.2.2.2 k j)⟩
    have hP_end_min : ZipperValidRoundedLinkPair B_end G_end εB_end εG_min KB_end KG_min :=
      ⟨hEnd.1, hEnd.2.1, hEnd.2.2.1, hEnd.2.2.2.1, hEnd.2.2.2.2.1,
       hEnd.2.2.2.2.2.1, hValG_min, hEnd.2.2.2.2.2.2.2.1, hKG_min_eq,
       hEnd.2.2.2.2.2.2.2.2.2.1,
       fun j => Disjoint.mono_left (hSubGend j) (hEnd.2.2.2.2.2.2.2.2.2.2.1 j),
       fun k j => Disjoint.mono_right (hSubGend j) (hEnd.2.2.2.2.2.2.2.2.2.2.2 k j)⟩
    obtain ⟨Ψ_r1, hFix_r1, hImg_r1⟩ := hReconcileV (hPairSymm hPf) (hPairSymm hP_f_min)
    obtain ⟨Ψ_r2, hFix_r2, hImg_r2⟩ := hReconcileV hP_f_min hP_end_min
    obtain ⟨Ψ_r3, hFix_r3, hImg_r3⟩ := hReconcileV (hPairSymm hP_end_min) (hPairSymm hEnd)
    exact hChain_trans hChMain
      (hChain_trans (hMakeStepG Ψ_r1 hFix_r1 hImg_r1)
        (hChain_trans (hMakeStepB Ψ_r2 hFix_r2 hImg_r2)
          (hMakeStepG Ψ_r3 hFix_r3 hImg_r3)))
  have hCert76 : zipperCheckEndpointLinkPairQ256 frame7BlueQ256 zipperFrame6GreenQ256 1 4 = true := by decide
  have hCert88 : zipperCheckEndpointLinkPairQ256 zipperFrame8BlueQ256 zipperFrame8GreenQ256 4 4 = true := by decide
  have hReplay : zipperReplayTwoPartsQ256 frame7BlueQ256 zipperFrame6GreenQ256
      zipperFrame8BlueQ256 zipperFrame8GreenQ256 zipperMovesPart1 zipperMovesPart2 = true := by decide
  have hB7V : frame7BlueQ256.map q256ToR3 = frame7BlueVerts := rfl
  have hG6V : zipperFrame6GreenQ256.map q256ToR3 = frame6GreenVerts := hClause3 frame6GreenQ64
  have hB8V : zipperFrame8BlueQ256.map q256ToR3 = frame8BlueVerts := hClause3 frame8BlueQ64
  have hG8V : zipperFrame8GreenQ256.map q256ToR3 = frame8GreenVerts := hClause3 frame8GreenQ64
  have hEps1 : (((1 : ℤ) : ℝ) / 4096) = (1 / 4096 : ℝ) := by norm_num
  have hEps4 : (((4 : ℤ) : ℝ) / 4096) = (1 / 1024 : ℝ) := by norm_num
  have hEnd76 :
      IsSimplePoly (frame7BlueQ256.map q256ToR3) ∧
      IsSimplePoly (zipperFrame6GreenQ256.map q256ToR3) ∧
      Disjoint (plPolyImage (frame7BlueQ256.map q256ToR3)) rbgTorus3 ∧
      Disjoint (plPolyImage (zipperFrame6GreenQ256.map q256ToR3)) rbgTorus3 ∧
      Disjoint (plPolyImage (frame7BlueQ256.map q256ToR3))
        (plPolyImage (zipperFrame6GreenQ256.map q256ToR3)) ∧
      ValidRoundingRadius (frame7BlueQ256.map q256ToR3) (((1 : ℤ) : ℝ) / 4096) ∧
      ValidRoundingRadius (zipperFrame6GreenQ256.map q256ToR3) (((4 : ℤ) : ℝ) / 4096) ∧
      (∀ k : Fin (frame7BlueQ256.map q256ToR3).length,
        Disjoint (cornerTri (frame7BlueQ256.map q256ToR3) (((1 : ℤ) : ℝ) / 4096) k)
          (rbgTorus3 ∪ plPolyImage (zipperFrame6GreenQ256.map q256ToR3))) ∧
      (∀ j : Fin (zipperFrame6GreenQ256.map q256ToR3).length,
        Disjoint (cornerTri (zipperFrame6GreenQ256.map q256ToR3) (((4 : ℤ) : ℝ) / 4096) j)
          (rbgTorus3 ∪ plPolyImage (frame7BlueQ256.map q256ToR3))) ∧
      (∀ k : Fin (frame7BlueQ256.map q256ToR3).length,
        ∀ j : Fin (zipperFrame6GreenQ256.map q256ToR3).length,
          Disjoint (cornerTri (frame7BlueQ256.map q256ToR3) (((1 : ℤ) : ℝ) / 4096) k)
            (cornerTri (zipperFrame6GreenQ256.map q256ToR3) (((4 : ℤ) : ℝ) / 4096) j)) :=
    hClause4 frame7BlueQ256 zipperFrame6GreenQ256 1 4 hCert76
  rw [hB7V, hG6V, hEps1, hEps4] at hEnd76
  rcases hEnd76 with ⟨hSB7, hSG6, hTB7, hTG6, hDisj76, hVB7, hVG6, hCB7, hCG6, hCBG76⟩
  have hEnd88 :
      IsSimplePoly (zipperFrame8BlueQ256.map q256ToR3) ∧
      IsSimplePoly (zipperFrame8GreenQ256.map q256ToR3) ∧
      Disjoint (plPolyImage (zipperFrame8BlueQ256.map q256ToR3)) rbgTorus3 ∧
      Disjoint (plPolyImage (zipperFrame8GreenQ256.map q256ToR3)) rbgTorus3 ∧
      Disjoint (plPolyImage (zipperFrame8BlueQ256.map q256ToR3))
        (plPolyImage (zipperFrame8GreenQ256.map q256ToR3)) ∧
      ValidRoundingRadius (zipperFrame8BlueQ256.map q256ToR3) (((4 : ℤ) : ℝ) / 4096) ∧
      ValidRoundingRadius (zipperFrame8GreenQ256.map q256ToR3) (((4 : ℤ) : ℝ) / 4096) ∧
      (∀ k : Fin (zipperFrame8BlueQ256.map q256ToR3).length,
        Disjoint (cornerTri (zipperFrame8BlueQ256.map q256ToR3) (((4 : ℤ) : ℝ) / 4096) k)
          (rbgTorus3 ∪ plPolyImage (zipperFrame8GreenQ256.map q256ToR3))) ∧
      (∀ j : Fin (zipperFrame8GreenQ256.map q256ToR3).length,
        Disjoint (cornerTri (zipperFrame8GreenQ256.map q256ToR3) (((4 : ℤ) : ℝ) / 4096) j)
          (rbgTorus3 ∪ plPolyImage (zipperFrame8BlueQ256.map q256ToR3))) ∧
      (∀ k : Fin (zipperFrame8BlueQ256.map q256ToR3).length,
        ∀ j : Fin (zipperFrame8GreenQ256.map q256ToR3).length,
          Disjoint (cornerTri (zipperFrame8BlueQ256.map q256ToR3) (((4 : ℤ) : ℝ) / 4096) k)
            (cornerTri (zipperFrame8GreenQ256.map q256ToR3) (((4 : ℤ) : ℝ) / 4096) j)) :=
    hClause4 zipperFrame8BlueQ256 zipperFrame8GreenQ256 4 4 hCert88
  rw [hB8V, hG8V, hEps4] at hEnd88
  rcases hEnd88 with ⟨hSB8, hSG8, hTB8, hTG8, hDisj88, hVB8, hVG8, hCB8, hCG8, hCBG88⟩
  obtain ⟨B₇, hB7_eq⟩ := hMkKnot frame7BlueVerts (1 / 4096 : ℝ) hSB7 hVB7
  obtain ⟨B₈, hB8_eq⟩ := hMkKnot frame8BlueVerts (1 / 1024 : ℝ) hSB8 hVB8
  obtain ⟨G₈, hG8_eq⟩ := hMkKnot frame8GreenVerts (1 / 1024 : ℝ) hSG8 hVG8
  have hPair76 : ZipperValidRoundedLinkPair frame7BlueVerts frame6GreenVerts
      (1 / 4096 : ℝ) (1 / 1024 : ℝ) B₇ G₆ :=
    ⟨hSB7, hSG6, hTB7, hTG6, hDisj76, hVB7, hVG6, hB7_eq, hG6, hCB7, hCG6, hCBG76⟩
  have hPair88 : ZipperValidRoundedLinkPair frame8BlueVerts frame8GreenVerts
      (1 / 1024 : ℝ) (1 / 1024 : ℝ) B₈ G₈ :=
    ⟨hSB8, hSG8, hTB8, hTG8, hDisj88, hVB8, hVG8, hB8_eq, hG8_eq, hCB8, hCG8, hCBG88⟩
  have hPolyChain : Relation.ReflTransGen ZipperTwoPolyAvoidStep
      (frame7BlueVerts, frame6GreenVerts) (frame8BlueVerts, frame8GreenVerts) := by
    have hRaw := hReplaySound frame7BlueQ256 zipperFrame6GreenQ256
      zipperFrame8BlueQ256 zipperFrame8GreenQ256 zipperMovesPart1 zipperMovesPart2 hReplay
    rwa [hB7V, hG6V, hB8V, hG8V] at hRaw
  have hRBG : RBGAnnulusChain B₇ (-2) G₆ 0 B₈ (-2) G₈ 0 :=
    hTwoPolyLift frame7BlueVerts frame6GreenVerts frame8BlueVerts frame8GreenVerts
      (1 / 4096 : ℝ) (1 / 1024 : ℝ) (1 / 1024 : ℝ) (1 / 1024 : ℝ)
      B₇ G₆ B₈ G₈ hPolyChain hPair76 hPair88
  exact ⟨B₇, B₈, G₈, hB7_eq, ⟨hB8_eq, hG8_eq⟩, hRBG⟩


theorem conway_to_frame8_annulus_chain (hAvoidIso : AvoidPLChainIsoProp) :
    ∃ B_init G_init B₈ G₈ : Knot,
      RepresentsDiagram B_init mirrorConwayDiagram ∧
      Disjoint (Set.range B_init.curve) rbgInitAvoid3 ∧
      IsStdMeridian G_init ∧
      IsFrame8Checkpoint B₈ G₈ ∧
      RBGAnnulusChain B_init 0 G_init 0 B₈ (-2) G₈ 0 :=
by
  have hChain_trans : ∀ {B₁ G₁ B₂ G₂ B₃ G₃ : Knot} {b₁ g₁ b₂ g₂ b₃ g₃ : ℤ},
      RBGAnnulusChain B₁ b₁ G₁ g₁ B₂ b₂ G₂ g₂ →
      RBGAnnulusChain B₂ b₂ G₂ g₂ B₃ b₃ G₃ g₃ →
      RBGAnnulusChain B₁ b₁ G₁ g₁ B₃ b₃ G₃ g₃ := by
    intro B₁ G₁ B₂ G₂ B₃ G₃ b₁ g₁ b₂ g₂ b₃ g₃ h₁ h₂
    induction h₁ with
    | refl => exact h₂
    | step _ _ _ _ _ _ _ _ _ _ _ _ hStep _ ih =>
        exact RBGAnnulusChain.step _ _ _ _ _ _ _ _ _ _ _ _ hStep (ih h₂)
  obtain ⟨hSimp6, hVal6, hB_avoid_rng, hB_rin_rng, hB_corr_rng, hB_rep_fn⟩ :=
    conway_b6_diagram_and_avoidance
  have hFamilyToKnot : ∀ (f : ℝ → R3),
      IsSmoothKnotFamily (fun _ θ => f θ) →
      ∃ K : Knot, K.curve = f := by
    intro f hf
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => ((0 : ℝ), θ)) :=
      contDiff_const.prodMk contDiff_id
    exact ⟨{
      curve := f
      smooth := hf.1.comp h1
      periodic := hf.2.1 0 h0_mem
      injOn := hf.2.2.1 0 h0_mem
      immersion := hf.2.2.2 0 h0_mem
    }, rfl⟩
  have hMkConstKnot : ∀ (L : List R3) (n : ℕ) (ε₀ : ℝ),
      L.length = n →
      0 < ε₀ → ε₀ ≤ 1 / 4 →
      IsSimplePoly L →
      ValidRoundingRadius L ε₀ →
      ∃ K : Knot, K.curve = smoothCornerRound L ε₀ := by
    intro L n ε₀ hL hPos hLe hSimp hVal
    have hLen : ∀ _ : ℝ, L.length = n := fun _ => hL
    have hFam : IsSmoothKnotFamily (fun _ θ => smoothCornerRound L ε₀ θ) :=
      parametric_corner_round_knot_family n
        (fun _ => L)
        (fun _ => ε₀)
        hLen
        (fun i => by
          have heq :
              (fun t : ℝ => ((fun _ : ℝ => L) t)[i.val]'(by rw [hLen t]; exact i.isLt)) =
              (fun _ : ℝ => L[i.val]'(by rw [hL]; exact i.isLt)) := by
            funext _
            rfl
          rw [heq]
          exact contDiff_const)
        contDiff_const
        (fun _ => ⟨hPos, hLe⟩)
        (fun _ _ => hSimp)
        (fun _ _ => hVal)
    exact hFamilyToKnot (smoothCornerRound L ε₀) hFam
  have hLen0 : frame6BlueVerts.length = 112 := by
    unfold frame6BlueVerts
    rw [List.length_map]
    rfl
  obtain ⟨B_init, hB6_eq⟩ :=
    hMkConstKnot frame6BlueVerts 112 (1 / 4096 : ℝ) hLen0
      (by norm_num) (by norm_num) hSimp6 hVal6
  have hB_avoid : Disjoint (Set.range B_init.curve) rbgInitAvoid3 := by
    rw [hB6_eq]; exact hB_avoid_rng
  have hB_rin : Disjoint (Set.range B_init.curve) rInTorus3 := by
    rw [hB6_eq]; exact hB_rin_rng
  have hB_corr : Disjoint (Set.range B_init.curve) meridianCorridor3 := by
    rw [hB6_eq]; exact hB_corr_rng
  have hB_diag : RepresentsDiagram B_init mirrorConwayDiagram :=
    hB_rep_fn B_init hB6_eq
  obtain ⟨G_init, G₆, hG_merid, hG6_eq, hG6_rin, hChain1⟩ :=
    std_meridian_to_frame6_isotopy hAvoidIso B_init hB_avoid hB_corr
  obtain ⟨B₇, B₈, G₈, hB7_eq, hChk8, hChain3⟩ :=
    frame7_to_frame8_zipper_chain hAvoidIso G₆ hG6_eq
  have hChain2 : RBGAnnulusChain B_init 0 G₆ 0 B₇ (-2) G₆ 0 :=
    frame6_slide_over_inner_longitude hAvoidIso B_init G₆ B₇ hB6_eq hG6_eq hB7_eq hB_rin hG6_rin
  exact ⟨B_init, G_init, B₈, G₈,
    hB_diag, hB_avoid, hG_merid, hChk8,
    hChain_trans hChain1 (hChain_trans hChain2 hChain3)⟩

