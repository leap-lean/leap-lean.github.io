import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part94

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem parabola_prism_alexander_cone_homeo : ∀ (M : ℕ), 3 ≤ M →
      let C_M : Set (ℝ × ℝ) := convexHull ℝ {p | p ∈ parabolaPoly M}
      let P_M : Set R3 := {p : R3 | (p 0, p 1) ∈ C_M ∧ p 2 ∈ Set.Icc (0 : ℝ) 1}
      ∀ (ψ_hat ψ_hat_inv : ℝ × ℝ → ℝ × ℝ),
        IsPLHomeoOn P_M P_M (liftStrip2D ψ_hat) (liftStrip2D ψ_hat_inv) →
        (∀ u ∈ polyEdgeSet2D (parabolaPoly M), ψ_hat u = u) →
        ∃ H_hat H_hat_inv : R3 → R3,
          IsPLHomeoOn P_M P_M H_hat H_hat_inv ∧
          (∀ p ∈ P_M, (H_hat p) 2 = p 2 ∧ (H_hat_inv p) 2 = p 2) ∧
          (∀ p ∈ P_M, (p 0, p 1) ∈ polyEdgeSet2D (parabolaPoly M) →
            H_hat p = p ∧ H_hat_inv p = p) ∧
          (∀ u ∈ C_M,
            H_hat (BraidClosure.mkR3 u.1 u.2 0) = liftStrip2D ψ_hat (BraidClosure.mkR3 u.1 u.2 0) ∧
            H_hat (BraidClosure.mkR3 u.1 u.2 1) = BraidClosure.mkR3 u.1 u.2 1) :=
by
  classical
  intro M hM C_M P_M ψ_hat ψ_hat_inv hPL hFix
  have hM0 : 0 < M := by omega

  have hR3_ext : ∀ {x y : R3}, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x = y := by
    intro x y h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

  have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
  have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
  have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl
  have hMkEta : ∀ p : R3, BraidClosure.mkR3 (p 0) (p 1) (p 2) = p :=
    fun _ => hR3_ext rfl rfl rfl
  have hAddApp : ∀ (p q : R3) (k : Fin 3), (p + q) k = p k + q k := fun _ _ _ => rfl
  have hSmulApp : ∀ (r : ℝ) (p : R3) (k : Fin 3), (r • p) k = r * p k := fun _ _ _ => rfl

  have hInnerMk : ∀ (w : R3) (x y z : ℝ),
      inner ℝ w (BraidClosure.mkR3 x y z) = w 0 * x + w 1 * y + w 2 * z := by
    intro w x y z
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
    change x * w 0 + y * w 1 + z * w 2 = w 0 * x + w 1 * y + w 2 * z
    ring

  have hInnerFlip3 : ∀ (a : R3) (c₀ c₁ c₂ : ℝ),
      inner ℝ (BraidClosure.mkR3 c₀ c₁ c₂) a = c₀ * a 0 + c₁ * a 1 + c₂ * a 2 := by
    intro a c₀ c₁ c₂
    rw [real_inner_comm, hInnerMk]; ring

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  let b₀ : ℝ × ℝ := (1, 5 / 3)
  let vert : ℕ → ℝ × ℝ := fun k => ((k : ℝ), (k : ℝ) ^ 2)
  let ray : ℕ → ℝ × ℝ := fun k => vert k - b₀
  let edgeNormal : ℕ → ℝ × ℝ := fun i =>
    let a := vert i
    let b := vert ((i + 1) % M)
    (b.2 - a.2, -(b.1 - a.1))
  let edgeSlack : ℕ → ℝ := fun i => det2D (ray i) (ray ((i + 1) % M))
  let neFinM : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM0⟩, Finset.mem_univ _⟩
  let gaugeTerm : Fin M → (ℝ × ℝ) → ℝ := fun i u =>
    let n := edgeNormal i.val
    (n.1 * (u.1 - b₀.1) + n.2 * (u.2 - b₀.2)) / edgeSlack i.val
  let μ : (ℝ × ℝ) → ℝ := fun u => Finset.univ.sup' neFinM (fun i => gaugeTerm i u)

  have hPolyLen : (parabolaPoly M).length = M := by
    simp [parabolaPoly]
  have hVertMemPoly : ∀ k < M, vert k ∈ parabolaPoly M := by
    intro k hk
    rw [parabolaPoly, List.mem_ofFn]
    exact ⟨⟨k, hk⟩, rfl⟩
  have hVertInCM : ∀ k < M, vert k ∈ C_M := fun k hk =>
    subset_convexHull ℝ _ (hVertMemPoly k hk)

  have hb₀_in_CM : b₀ ∈ C_M := by
    have hc0 : vert 0 ∈ C_M := hVertInCM 0 (by omega)
    have hc1 : vert 1 ∈ C_M := hVertInCM 1 (by omega)
    have hc2 : vert 2 ∈ C_M := hVertInCM 2 (by omega)
    let m12 : ℝ × ℝ := (1 / 2 : ℝ) • vert 1 + (1 / 2 : ℝ) • vert 2
    have hm12 : m12 ∈ C_M :=
      (convex_convexHull ℝ _) hc1 hc2 (by norm_num) (by norm_num) (by norm_num)
    have hb₀_comb : (1 / 3 : ℝ) • vert 0 + (2 / 3 : ℝ) • m12 = b₀ := by
      ext <;> dsimp [m12, vert, b₀] <;> norm_num
    rw [← hb₀_comb]
    exact (convex_convexHull ℝ _) hc0 hm12 (by norm_num) (by norm_num) (by norm_num)

  have hBoxCM : ∀ u ∈ C_M, |u.1| ≤ (M : ℝ) ∧ |u.2| ≤ (M : ℝ) ^ 2 := by
    have hBoxConv : Convex ℝ {u : ℝ × ℝ | |u.1| ≤ (M : ℝ) ∧ |u.2| ≤ (M : ℝ) ^ 2} := by
      intro x hx y hy α β hα hβ hαβ
      refine ⟨?_, ?_⟩
      · calc |α * x.1 + β * y.1|
            ≤ |α * x.1| + |β * y.1| := abs_add_le _ _
          _ = α * |x.1| + β * |y.1| := by rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
          _ ≤ α * (M : ℝ) + β * (M : ℝ) :=
              add_le_add (mul_le_mul_of_nonneg_left hx.1 hα) (mul_le_mul_of_nonneg_left hy.1 hβ)
          _ = (M : ℝ) := by rw [← add_mul, hαβ, one_mul]
      · calc |α * x.2 + β * y.2|
            ≤ |α * x.2| + |β * y.2| := abs_add_le _ _
          _ = α * |x.2| + β * |y.2| := by rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
          _ ≤ α * (M : ℝ) ^ 2 + β * (M : ℝ) ^ 2 :=
              add_le_add (mul_le_mul_of_nonneg_left hx.2 hα) (mul_le_mul_of_nonneg_left hy.2 hβ)
          _ = (M : ℝ) ^ 2 := by rw [← add_mul, hαβ, one_mul]
    refine convexHull_min (fun p hp => ?_) hBoxConv
    change p ∈ parabolaPoly M at hp
    rw [parabolaPoly, List.mem_ofFn] at hp
    rcases hp with ⟨k, rfl⟩
    have hk0 : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg k.val
    have hkM : (k.val : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_of_lt k.isLt
    exact ⟨by rw [abs_of_nonneg hk0]; exact hkM,
      by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith⟩

  have hSlackAndSupp : ∀ i : Fin M,
      (2 / 3 : ℝ) ≤ edgeSlack i.val ∧ ∀ k : Fin M, gaugeTerm i (vert k.val) ≤ 1 := by
    intro i
    by_cases hi : i.val + 1 < M
    · have hSlackEq : edgeSlack i.val = (i.val : ℝ) * ((i.val : ℝ) - 1) + 2 / 3 := by
        dsimp [edgeSlack, ray, vert, b₀, det2D]
        rw [Nat.mod_eq_of_lt hi, Nat.cast_add, Nat.cast_one]
        ring
      have hSlackGe : (2 / 3 : ℝ) ≤ edgeSlack i.val := by
        rw [hSlackEq]
        rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
        · rw [hi0]; norm_num
        · have hi1 : (1 : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast hipos
          nlinarith
      refine ⟨hSlackGe, fun k => ?_⟩
      have hd_pos : 0 < edgeSlack i.val := by linarith
      rw [show gaugeTerm i (vert k.val) =
          ((edgeNormal i.val).1 * ((vert k.val).1 - b₀.1) +
            (edgeNormal i.val).2 * ((vert k.val).2 - b₀.2)) / edgeSlack i.val from rfl,
        div_le_one hd_pos]
      have hDiff : (edgeNormal i.val).1 * ((vert k.val).1 - b₀.1) +
          (edgeNormal i.val).2 * ((vert k.val).2 - b₀.2) - edgeSlack i.val =
          -((k.val : ℝ) - (i.val : ℝ)) * ((k.val : ℝ) - ((i.val : ℝ) + 1)) := by
        dsimp [edgeNormal, edgeSlack, ray, vert, b₀, det2D]
        rw [Nat.mod_eq_of_lt hi, Nat.cast_add, Nat.cast_one]
        ring
      have hNonpos : -((k.val : ℝ) - (i.val : ℝ)) * ((k.val : ℝ) - ((i.val : ℝ) + 1)) ≤ 0 := by
        rcases le_or_gt k.val i.val with hle | hgt
        · have hleR : (k.val : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast hle
          nlinarith
        · have hge : i.val + 1 ≤ k.val := hgt
          have hgeR : (i.val : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast hge
          nlinarith
      linarith
    · have hiM : i.val + 1 = M := by omega
      have hi2 : (2 : ℝ) ≤ (i.val : ℝ) := by
        have : 2 ≤ i.val := by omega
        exact_mod_cast this
      have hSlackEq : edgeSlack i.val = (i.val : ℝ) * ((i.val : ℝ) - 5 / 3) := by
        dsimp [edgeSlack, ray, vert, b₀, det2D]
        rw [hiM, Nat.mod_self, Nat.cast_zero]
        ring
      have hSlackGe : (2 / 3 : ℝ) ≤ edgeSlack i.val := by
        rw [hSlackEq]; nlinarith
      refine ⟨hSlackGe, fun k => ?_⟩
      have hd_pos : 0 < edgeSlack i.val := by linarith
      rw [show gaugeTerm i (vert k.val) =
          ((edgeNormal i.val).1 * ((vert k.val).1 - b₀.1) +
            (edgeNormal i.val).2 * ((vert k.val).2 - b₀.2)) / edgeSlack i.val from rfl,
        div_le_one hd_pos]
      have hDiff : (edgeNormal i.val).1 * ((vert k.val).1 - b₀.1) +
          (edgeNormal i.val).2 * ((vert k.val).2 - b₀.2) - edgeSlack i.val =
          (i.val : ℝ) * (k.val : ℝ) * ((k.val : ℝ) - (i.val : ℝ)) := by
        dsimp [edgeNormal, edgeSlack, ray, vert, b₀, det2D]
        rw [hiM, Nat.mod_self, Nat.cast_zero]
        ring
      have hk0 : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg k.val
      have hki : (k.val : ℝ) ≤ (i.val : ℝ) := by
        have : k.val ≤ i.val := by omega
        exact_mod_cast this
      have hNonpos : (i.val : ℝ) * (k.val : ℝ) * ((k.val : ℝ) - (i.val : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) hk0) (by linarith)
      linarith

  have hSlackPos : ∀ i : Fin M, 0 < edgeSlack i.val := fun i => by
    linarith [(hSlackAndSupp i).1]

  have hCont_μ : Continuous μ := by
    have hEqFn : μ = Finset.univ.sup' neFinM gaugeTerm := by
      funext u
      refine le_antisymm ?_ ?_
      · exact Finset.sup'_le neFinM _ fun i hi => (Finset.le_sup' gaugeTerm hi) u
      · exact (Finset.sup'_le neFinM gaugeTerm
          (fun i hi w => Finset.le_sup' (fun r => gaugeTerm r w) hi)) u
    rw [hEqFn]
    refine Continuous.finset_sup' neFinM fun i _ => ?_
    exact (((continuous_const.mul (continuous_fst.sub continuous_const)).add
      (continuous_const.mul (continuous_snd.sub continuous_const))).div_const _)

  have hHomog : ∀ (lam : ℝ) (w : ℝ × ℝ), 0 ≤ lam →
      μ (b₀ + lam • (w - b₀)) = lam * μ w := by
    intro lam w hlam
    have hTerm : ∀ i : Fin M, gaugeTerm i (b₀ + lam • (w - b₀)) = lam * gaugeTerm i w := by
      intro i; dsimp [gaugeTerm]; ring
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le neFinM _ fun i hi => ?_
      rw [hTerm i]
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun r => gaugeTerm r w) hi) hlam
    · obtain ⟨i_max, hi_mem, hi_eq⟩ :=
        Finset.exists_mem_eq_sup' neFinM (fun i => gaugeTerm i w)
      change lam * Finset.univ.sup' neFinM (fun i => gaugeTerm i w) ≤ _
      rw [hi_eq, ← hTerm i_max]
      exact Finset.le_sup' (fun i => gaugeTerm i (b₀ + lam • (w - b₀))) hi_mem

  have hμ_b₀ : μ b₀ = 0 := by
    have h0 := hHomog 0 b₀ le_rfl
    have hb0_eq : b₀ + (0 : ℝ) • (b₀ - b₀) = b₀ := by simp
    rw [hb0_eq, zero_mul] at h0
    exact h0

  have hCramer : ∀ (i : Fin M) (u : ℝ × ℝ),
      u - b₀ =
        (-det2D (ray ((i.val + 1) % M)) (u - b₀) / edgeSlack i.val) • ray i.val +
          (det2D (ray i.val) (u - b₀) / edgeSlack i.val) • ray ((i.val + 1) % M) ∧
      (-det2D (ray ((i.val + 1) % M)) (u - b₀) / edgeSlack i.val) +
          (det2D (ray i.val) (u - b₀) / edgeSlack i.val) =
        gaugeTerm i u := by
    intro i u
    let j : ℕ := (i.val + 1) % M
    let d : ℝ := edgeSlack i.val
    have hd_ne : d ≠ 0 := ne_of_gt (hSlackPos i)
    refine ⟨?_, ?_⟩
    · ext
      · change u.1 - b₀.1 = (-det2D (ray j) (u - b₀) / d) * (ray i.val).1 +
            (det2D (ray i.val) (u - b₀) / d) * (ray j).1
        have hMul : d * (u.1 - b₀.1) =
            -det2D (ray j) (u - b₀) * (ray i.val).1 +
              det2D (ray i.val) (u - b₀) * (ray j).1 := by
          dsimp [d, j, edgeSlack, det2D]; ring
        calc u.1 - b₀.1 = (d * (u.1 - b₀.1)) / d := (mul_div_cancel_left₀ _ hd_ne).symm
          _ = (-det2D (ray j) (u - b₀) / d) * (ray i.val).1 +
                (det2D (ray i.val) (u - b₀) / d) * (ray j).1 := by rw [hMul]; ring
      · change u.2 - b₀.2 = (-det2D (ray j) (u - b₀) / d) * (ray i.val).2 +
            (det2D (ray i.val) (u - b₀) / d) * (ray j).2
        have hMul : d * (u.2 - b₀.2) =
            -det2D (ray j) (u - b₀) * (ray i.val).2 +
              det2D (ray i.val) (u - b₀) * (ray j).2 := by
          dsimp [d, j, edgeSlack, det2D]; ring
        calc u.2 - b₀.2 = (d * (u.2 - b₀.2)) / d := (mul_div_cancel_left₀ _ hd_ne).symm
          _ = (-det2D (ray j) (u - b₀) / d) * (ray i.val).2 +
                (det2D (ray i.val) (u - b₀) / d) * (ray j).2 := by rw [hMul]; ring
    · change (-det2D (ray j) (u - b₀) / d) + (det2D (ray i.val) (u - b₀) / d) =
        ((edgeNormal i.val).1 * (u.1 - b₀.1) + (edgeNormal i.val).2 * (u.2 - b₀.2)) / d
      have hNum : -det2D (ray j) (u - b₀) + det2D (ray i.val) (u - b₀) =
          (edgeNormal i.val).1 * (u.1 - b₀.1) + (edgeNormal i.val).2 * (u.2 - b₀.2) := by
        dsimp [j, edgeNormal, ray, det2D]; ring
      rw [← add_div, hNum]

  have hSecGauge : ∀ (i : Fin M) (u : ℝ × ℝ),
      0 ≤ det2D (ray i.val) (u - b₀) →
      det2D (ray ((i.val + 1) % M)) (u - b₀) ≤ 0 →
      μ u = gaugeTerm i u ∧ 0 ≤ gaugeTerm i u := by
    intro i u hA hB
    let j : ℕ := (i.val + 1) % M
    let d : ℝ := edgeSlack i.val
    have hd_pos : 0 < d := hSlackPos i
    let α : ℝ := -det2D (ray j) (u - b₀) / d
    let β : ℝ := det2D (ray i.val) (u - b₀) / d
    have hα : 0 ≤ α := div_nonneg (by linarith) (le_of_lt hd_pos)
    have hβ : 0 ≤ β := div_nonneg hA (le_of_lt hd_pos)
    obtain ⟨hDecomp, hSum⟩ := hCramer i u
    change u - b₀ = α • ray i.val + β • ray j at hDecomp
    change α + β = gaugeTerm i u at hSum
    have hu_eq : u = b₀ + α • ray i.val + β • ray j := by
      ext
      · have h1 : u.1 - b₀.1 = α * (ray i.val).1 + β * (ray j).1 := congrArg Prod.fst hDecomp
        change u.1 = b₀.1 + α * (ray i.val).1 + β * (ray j).1
        linarith
      · have h2 : u.2 - b₀.2 = α * (ray i.val).2 + β * (ray j).2 := congrArg Prod.snd hDecomp
        change u.2 = b₀.2 + α * (ray i.val).2 + β * (ray j).2
        linarith
    refine ⟨le_antisymm ?_ (Finset.le_sup' (fun r => gaugeTerm r u) (Finset.mem_univ i)),
      by rw [← hSum]; linarith⟩
    refine Finset.sup'_le neFinM _ fun r _ => ?_
    have hLin : gaugeTerm r u = α * gaugeTerm r (vert i.val) + β * gaugeTerm r (vert j) := by
      rw [hu_eq]
      dsimp [gaugeTerm, ray]
      ring
    have hj_lt : j < M := Nat.mod_lt _ hM0
    have h1 : gaugeTerm r (vert i.val) ≤ 1 := (hSlackAndSupp r).2 i
    have h2 : gaugeTerm r (vert j) ≤ 1 := (hSlackAndSupp r).2 ⟨j, hj_lt⟩
    rw [hLin, ← hSum]
    calc α * gaugeTerm r (vert i.val) + β * gaugeTerm r (vert j)
        ≤ α * 1 + β * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hα) (mul_le_mul_of_nonneg_left h2 hβ)
      _ = α + β := by ring

  have hSecCover : ∀ u : ℝ × ℝ, ∃ i : Fin M,
      0 ≤ det2D (ray i.val) (u - b₀) ∧ det2D (ray ((i.val + 1) % M)) (u - b₀) ≤ 0 := by
    intro u
    let s : ℕ → ℝ := fun k => det2D (ray k) (u - b₀)
    have hs012 : s 0 + s 1 + s 2 = 0 := by
      dsimp [s, ray, vert, b₀, det2D]; norm_num; ring
    rcases lt_or_ge 0 (s 0) with hs0_pos | hs0_le
    · rcases le_or_gt (s 1) 0 with hs1_le | hs1_pos
      · refine ⟨⟨0, hM0⟩, le_of_lt hs0_pos, ?_⟩
        change s ((0 + 1) % M) ≤ 0
        rw [Nat.mod_eq_of_lt (by omega : 1 < M)]
        exact hs1_le
      · refine ⟨⟨1, by omega⟩, le_of_lt hs1_pos, ?_⟩
        change s ((1 + 1) % M) ≤ 0
        rw [Nat.mod_eq_of_lt (by omega : 2 < M)]
        linarith
    · have hex_k0 : ∃ k₀ < M, 0 ≤ s k₀ := by
        rcases le_or_gt 0 (s 1) with hs1 | hs1
        · exact ⟨1, by omega, hs1⟩
        · exact ⟨2, by omega, by linarith⟩
      obtain ⟨k₀, hk₀_lt, hk₀_nonneg⟩ := hex_k0
      rcases le_or_gt 0 (s (M - 1)) with hsM_ge | hsM_lt
      · refine ⟨⟨M - 1, by omega⟩, hsM_ge, ?_⟩
        change s ((M - 1 + 1) % M) ≤ 0
        rw [show M - 1 + 1 = M by omega, Nat.mod_self]
        exact hs0_le
      · have hWalk : ∀ m : ℕ, k₀ ≤ m → s m < 0 →
            ∃ r : ℕ, k₀ ≤ r ∧ r < m ∧ 0 ≤ s r ∧ s (r + 1) ≤ 0 := by
          intro m
          induction m with
          | zero =>
            intro hk0 hm_neg
            have h0eq : k₀ = 0 := by omega
            rw [← h0eq] at hm_neg
            linarith
          | succ m ih =>
            intro hkm hm1_neg
            have hne : k₀ ≠ m + 1 := by
              intro hEq; rw [hEq] at hk₀_nonneg; linarith
            have hkm' : k₀ ≤ m := by omega
            rcases le_or_gt 0 (s m) with hsm_ge | hsm_lt
            · exact ⟨m, hkm', Nat.lt_succ_self m, hsm_ge, le_of_lt hm1_neg⟩
            · obtain ⟨r, hkr, hrm, hsr0, hsr1⟩ := ih hkm' hsm_lt
              exact ⟨r, hkr, Nat.lt_trans hrm (Nat.lt_succ_self m), hsr0, hsr1⟩
        obtain ⟨r, _, hr_lt, hsr0, hsr1⟩ := hWalk (M - 1) (by omega) hsM_lt
        refine ⟨⟨r, by omega⟩, hsr0, ?_⟩
        change s ((r + 1) % M) ≤ 0
        rw [Nat.mod_eq_of_lt (by omega : r + 1 < M)]
        exact hsr1

  have hμ_nonneg : ∀ u : ℝ × ℝ, 0 ≤ μ u := by
    intro u
    obtain ⟨i, hA, hB⟩ := hSecCover u
    obtain ⟨hEq, hGe⟩ := hSecGauge i u hA hB
    linarith

  have hCM_iff : ∀ u : ℝ × ℝ, u ∈ C_M ↔ μ u ≤ 1 := by
    intro u
    constructor
    · intro hu
      have hSubConv : Convex ℝ {w : ℝ × ℝ | μ w ≤ 1} := by
        intro x hx y hy a b ha hb hab
        change μ (a • x + b • y) ≤ 1
        refine Finset.sup'_le neFinM _ fun i _ => ?_
        have hAff : gaugeTerm i (a • x + b • y) = a * gaugeTerm i x + b * gaugeTerm i y := by
          have hb_eq : b = 1 - a := by linarith
          dsimp [gaugeTerm]
          rw [hb_eq]
          ring
        rw [hAff]
        have hix : gaugeTerm i x ≤ 1 :=
          le_trans (Finset.le_sup' (fun r => gaugeTerm r x) (Finset.mem_univ i)) hx
        have hiy : gaugeTerm i y ≤ 1 :=
          le_trans (Finset.le_sup' (fun r => gaugeTerm r y) (Finset.mem_univ i)) hy
        calc a * gaugeTerm i x + b * gaugeTerm i y
            ≤ a * 1 + b * 1 :=
              add_le_add (mul_le_mul_of_nonneg_left hix ha) (mul_le_mul_of_nonneg_left hiy hb)
          _ = 1 := by linarith
      refine convexHull_min (fun p hp => ?_) hSubConv hu
      change p ∈ parabolaPoly M at hp
      rw [parabolaPoly, List.mem_ofFn] at hp
      rcases hp with ⟨k, rfl⟩
      exact Finset.sup'_le neFinM _ fun i _ => (hSlackAndSupp i).2 k
    · intro hle
      obtain ⟨i, hA, hB⟩ := hSecCover u
      obtain ⟨hEq, _⟩ := hSecGauge i u hA hB
      let j : ℕ := (i.val + 1) % M
      let d : ℝ := edgeSlack i.val
      have hd_pos : 0 < d := hSlackPos i
      let α : ℝ := -det2D (ray j) (u - b₀) / d
      let β : ℝ := det2D (ray i.val) (u - b₀) / d
      have hα : 0 ≤ α := div_nonneg (by linarith) (le_of_lt hd_pos)
      have hβ : 0 ≤ β := div_nonneg hA (le_of_lt hd_pos)
      obtain ⟨hDecomp, hSum⟩ := hCramer i u
      change u - b₀ = α • ray i.val + β • ray j at hDecomp
      change α + β = gaugeTerm i u at hSum
      have h1_c : u.1 - b₀.1 = α * ((vert i.val).1 - b₀.1) + β * ((vert j).1 - b₀.1) :=
        congrArg Prod.fst hDecomp
      have h2_c : u.2 - b₀.2 = α * ((vert i.val).2 - b₀.2) + β * ((vert j).2 - b₀.2) :=
        congrArg Prod.snd hDecomp
      have ht_le : α + β ≤ 1 := by rw [hSum, ← hEq]; exact hle
      rcases eq_or_lt_of_le (add_nonneg hα hβ) with ht0 | ht_pos
      · have hα0 : α = 0 := by linarith
        have hβ0 : β = 0 := by linarith
        have hu_b0 : u = b₀ := by
          ext
          · rw [hα0, hβ0] at h1_c; linarith
          · rw [hα0, hβ0] at h2_c; linarith
        rw [hu_b0]; exact hb₀_in_CM
      · let t : ℝ := α + β
        have ht_ne : t ≠ 0 := ne_of_gt ht_pos
        let w : ℝ × ℝ := (α / t) • vert i.val + (β / t) • vert j
        have hw_CM : w ∈ C_M := by
          refine (convex_convexHull ℝ _) (hVertInCM i.val i.isLt)
            (hVertInCM j (Nat.mod_lt _ hM0))
            (div_nonneg hα (le_of_lt ht_pos)) (div_nonneg hβ (le_of_lt ht_pos)) ?_
          dsimp [t]; rw [← add_div, div_self ht_ne]
        have hu_comb : (1 - t) • b₀ + t • w = u := by
          ext
          · change (1 - t) * b₀.1 + t * ((α / t) * (vert i.val).1 + (β / t) * (vert j).1) = u.1
            have ht1 : t * ((α / t) * (vert i.val).1 + (β / t) * (vert j).1) =
                α * (vert i.val).1 + β * (vert j).1 := by
              rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ ht_ne,
                ← mul_assoc, mul_div_cancel₀ _ ht_ne]
            rw [ht1]; dsimp [t]; linarith
          · change (1 - t) * b₀.2 + t * ((α / t) * (vert i.val).2 + (β / t) * (vert j).2) = u.2
            have ht2 : t * ((α / t) * (vert i.val).2 + (β / t) * (vert j).2) =
                α * (vert i.val).2 + β * (vert j).2 := by
              rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ ht_ne,
                ← mul_assoc, mul_div_cancel₀ _ ht_ne]
            rw [ht2]; dsimp [t]; linarith
        rw [← hu_comb]
        exact (convex_convexHull ℝ _) hb₀_in_CM hw_CM (by dsimp [t]; linarith)
          (le_of_lt ht_pos) (by ring)

  have hEdge_iff : ∀ u : ℝ × ℝ, u ∈ polyEdgeSet2D (parabolaPoly M) ↔ μ u = 1 := by
    intro u
    constructor
    · intro hu
      unfold polyEdgeSet2D at hu
      rw [Set.mem_iUnion] at hu
      rcases hu with ⟨idx, hseg⟩
      have hidx_lt : idx.val < M := by simpa [hPolyLen] using idx.isLt
      let i : Fin M := ⟨idx.val, hidx_lt⟩
      let j : ℕ := (i.val + 1) % M
      have hseg' : u ∈ segment ℝ (vert i.val) (vert j) := by
        simpa [parabolaPoly, vert, i, j] using hseg
      rw [segment_eq_image] at hseg'
      rcases hseg' with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      dsimp only
      have hu_CM : (1 - θ) • vert i.val + θ • vert j ∈ C_M :=
        (convex_convexHull ℝ _) (hVertInCM i.val i.isLt) (hVertInCM j (Nat.mod_lt _ hM0))
          (by linarith) hθ0 (by ring)
      have hle1 : μ ((1 - θ) • vert i.val + θ • vert j) ≤ 1 := (hCM_iff _).mp hu_CM
      have hge1 : 1 ≤ μ ((1 - θ) • vert i.val + θ • vert j) := by
        refine le_trans ?_ (Finset.le_sup'
          (fun r => gaugeTerm r ((1 - θ) • vert i.val + θ • vert j)) (Finset.mem_univ i))
        have hd_ne : edgeSlack i.val ≠ 0 := ne_of_gt (hSlackPos i)
        have hNumEq :
            (edgeNormal i.val).1 * (((1 - θ) • vert i.val + θ • vert j).1 - b₀.1) +
              (edgeNormal i.val).2 * (((1 - θ) • vert i.val + θ • vert j).2 - b₀.2) =
            edgeSlack i.val := by
          dsimp [edgeNormal, edgeSlack, ray, j, det2D]; ring
        have h1 : gaugeTerm i ((1 - θ) • vert i.val + θ • vert j) = 1 := by
          change _ / edgeSlack i.val = 1
          rw [hNumEq, div_self hd_ne]
        linarith
      exact le_antisymm hle1 hge1
    · intro hμ1
      obtain ⟨i, hA, hB⟩ := hSecCover u
      obtain ⟨hEq, _⟩ := hSecGauge i u hA hB
      let j : ℕ := (i.val + 1) % M
      let d : ℝ := edgeSlack i.val
      have hd_pos : 0 < d := hSlackPos i
      let α : ℝ := -det2D (ray j) (u - b₀) / d
      let β : ℝ := det2D (ray i.val) (u - b₀) / d
      have hα : 0 ≤ α := div_nonneg (by linarith) (le_of_lt hd_pos)
      have hβ : 0 ≤ β := div_nonneg hA (le_of_lt hd_pos)
      obtain ⟨hDecomp, hSum⟩ := hCramer i u
      change u - b₀ = α • ray i.val + β • ray j at hDecomp
      change α + β = gaugeTerm i u at hSum
      have h1_c : u.1 - b₀.1 = α * ((vert i.val).1 - b₀.1) + β * ((vert j).1 - b₀.1) :=
        congrArg Prod.fst hDecomp
      have h2_c : u.2 - b₀.2 = α * ((vert i.val).2 - b₀.2) + β * ((vert j).2 - b₀.2) :=
        congrArg Prod.snd hDecomp
      dsimp [b₀] at h1_c h2_c
      have hαβ1 : α + β = 1 := by rw [hSum, ← hEq, hμ1]
      have hu_seg : u ∈ segment ℝ (vert i.val) (vert j) := by
        rw [segment_eq_image]
        refine ⟨β, ⟨hβ, by linarith⟩, ?_⟩
        dsimp only
        have hα_eq : 1 - β = α := by linarith
        rw [hα_eq]
        ext
        · change α * (vert i.val).1 + β * (vert j).1 = u.1; linarith
        · change α * (vert i.val).2 + β * (vert j).2 = u.2; linarith
      unfold polyEdgeSet2D
      rw [Set.mem_iUnion]
      refine ⟨⟨i.val, by rw [hPolyLen]; exact i.isLt⟩, ?_⟩
      simpa [parabolaPoly, vert, j] using hu_seg

  have hInt_iff : ∀ u : ℝ × ℝ, u ∈ interior C_M ↔ μ u < 1 := by
    intro u
    constructor
    · intro hu
      have hle : μ u ≤ 1 := (hCM_iff u).mp (interior_subset hu)
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exfalso
        obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu)
        let δ : ℝ := ε / (2 * (‖u - b₀‖ + 1))
        have hδ_pos : 0 < δ := div_pos hε (by positivity)
        let u' : ℝ × ℝ := b₀ + (1 + δ) • (u - b₀)
        have hu'_ball : u' ∈ Metric.ball u ε := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hdiff : u' - u = δ • (u - b₀) := by ext <;> dsimp [u'] <;> ring
          rw [hdiff, norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos)]
          have hden : 0 < 2 * (‖u - b₀‖ + 1) := by positivity
          calc δ * ‖u - b₀‖
              ≤ δ * (‖u - b₀‖ + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hδ_pos)
            _ = ε / 2 := by
                dsimp [δ]
                rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (by positivity : (‖u - b₀‖ + 1) ≠ 0)]
            _ < ε := by linarith
        have hμ_u'_le : μ u' ≤ 1 := (hCM_iff u').mp (hBall hu'_ball)
        have hμ_u'_eq : μ u' = 1 + δ := by
          dsimp [u']
          rw [hHomog (1 + δ) u (by linarith), heq, mul_one]
        linarith
    · intro hlt
      exact mem_interior.mpr ⟨{w | μ w < 1}, fun w hw => (hCM_iff w).mpr (le_of_lt hw),
        isOpen_lt hCont_μ continuous_const, hlt⟩

  have hRayDet : ∀ k m : ℕ,
      det2D (ray k) (ray m) =
        ((m : ℝ) - (k : ℝ)) * (((k : ℝ) - 1) * ((m : ℝ) - 1) + 2 / 3) := by
    intro k m
    dsimp [ray, vert, b₀, det2D]
    ring

  have hRayDet_nonneg : ∀ k m : ℕ, 1 ≤ k → k ≤ m → 0 ≤ det2D (ray k) (ray m) := by
    intro k m hk hkm
    rw [hRayDet k m]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hkmR : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
    exact mul_nonneg (by linarith) (by nlinarith)

  have hRayDet_pos : ∀ k m : ℕ, 1 ≤ k → k < m → 0 < det2D (ray k) (ray m) := by
    intro k m hk hkm
    rw [hRayDet k m]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hkmR : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hkm
    exact mul_pos (by linarith) (by nlinarith)

  have hSecDisjLt : ∀ (i i' : Fin M), i.val < i'.val → ∀ u : ℝ × ℝ,
      ¬ (0 < det2D (ray i.val) (u - b₀) ∧
          det2D (ray ((i.val + 1) % M)) (u - b₀) < 0 ∧
          0 < det2D (ray i'.val) (u - b₀) ∧
          det2D (ray ((i'.val + 1) % M)) (u - b₀) < 0) := by
    intro i i' hlt u ⟨hA, hB, hA', hB'⟩
    have hi_lt : i.val + 1 < M := by omega
    rw [Nat.mod_eq_of_lt hi_lt] at hB
    let d : ℝ := edgeSlack i.val
    let α : ℝ := -det2D (ray (i.val + 1)) (u - b₀) / d
    let β : ℝ := det2D (ray i.val) (u - b₀) / d
    have hα_pos : 0 < α := div_pos (by linarith) (hSlackPos i)
    have hβ_pos : 0 < β := div_pos hA (hSlackPos i)
    obtain ⟨hDecomp, _⟩ := hCramer i u
    rw [Nat.mod_eq_of_lt hi_lt] at hDecomp
    change u - b₀ = α • ray i.val + β • ray (i.val + 1) at hDecomp

    let j' : ℕ := (i'.val + 1) % M
    let d' : ℝ := edgeSlack i'.val
    let α' : ℝ := -det2D (ray j') (u - b₀) / d'
    let β' : ℝ := det2D (ray i'.val) (u - b₀) / d'
    have hα'_pos : 0 < α' := div_pos (by linarith) (hSlackPos i')
    have hβ'_pos : 0 < β' := div_pos hA' (hSlackPos i')
    obtain ⟨hDecomp', _⟩ := hCramer i' u
    change u - b₀ = α' • ray i'.val + β' • ray j' at hDecomp'

    rcases Nat.eq_zero_or_pos i.val with hi0 | hi_pos
    · by_cases hi'M : i'.val + 1 < M
      · have hj' : j' = i'.val + 1 := Nat.mod_eq_of_lt hi'M
        have hv1_neg : u.1 - 1 < 0 := by
          have h1 : (u - b₀).1 = α * (ray i.val).1 + β * (ray (i.val + 1)).1 :=
            congrArg Prod.fst hDecomp
          rw [hi0] at h1
          dsimp [ray, vert, b₀] at h1
          norm_num at h1
          linarith
        have hv1_pos : 0 < u.1 - 1 := by
          have h1' : (u - b₀).1 = α' * (ray i'.val).1 + β' * (ray j').1 :=
            congrArg Prod.fst hDecomp'
          rw [hj'] at h1'
          have hi'1 : (1 : ℝ) ≤ (i'.val : ℝ) := by
            have : 1 ≤ i'.val := by omega
            exact_mod_cast this
          dsimp [ray, vert, b₀] at h1'
          rw [Nat.cast_add, Nat.cast_one] at h1'
          have hnonneg1 : 0 ≤ α' * ((i'.val : ℝ) - 1) :=
            mul_nonneg (le_of_lt hα'_pos) (by linarith)
          have hpos2 : 0 < β' * ((i'.val : ℝ) + 1 - 1) :=
            mul_pos hβ'_pos (by linarith)
          linarith
        linarith
      · have hj'0 : (i'.val + 1) % M = 0 := by
          rw [show i'.val + 1 = M by omega, Nat.mod_self]
        rw [hi0] at hA
        rw [hj'0] at hB'
        linarith
    · by_cases hi'M : i'.val + 1 < M
      · have hj' : j' = i'.val + 1 := Nat.mod_eq_of_lt hi'M
        have hLinDet : det2D (ray (i.val + 1)) (u - b₀) =
            α' * det2D (ray (i.val + 1)) (ray i'.val) +
              β' * det2D (ray (i.val + 1)) (ray (i'.val + 1)) := by
          rw [hDecomp', hj']
          dsimp [det2D]; ring
        have hge1 : 0 ≤ det2D (ray (i.val + 1)) (ray i'.val) :=
          hRayDet_nonneg (i.val + 1) i'.val (by omega) (by omega)
        have hgt2 : 0 < det2D (ray (i.val + 1)) (ray (i'.val + 1)) :=
          hRayDet_pos (i.val + 1) (i'.val + 1) (by omega) (by omega)
        have hPos : 0 < det2D (ray (i.val + 1)) (u - b₀) := by
          rw [hLinDet]
          exact add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt hα'_pos) hge1)
            (mul_pos hβ'_pos hgt2)
        linarith
      · have hLinDet : det2D (ray i'.val) (u - b₀) =
            -(α * det2D (ray i.val) (ray i'.val) +
              β * det2D (ray (i.val + 1)) (ray i'.val)) := by
          rw [hDecomp]
          dsimp [det2D]; ring
        have hgt1 : 0 < det2D (ray i.val) (ray i'.val) :=
          hRayDet_pos i.val i'.val (by omega) hlt
        have hge2 : 0 ≤ det2D (ray (i.val + 1)) (ray i'.val) :=
          hRayDet_nonneg (i.val + 1) i'.val (by omega) (by omega)
        have hNeg : det2D (ray i'.val) (u - b₀) < 0 := by
          rw [hLinDet]
          linarith [add_pos_of_pos_of_nonneg (mul_pos hα_pos hgt1)
            (mul_nonneg (le_of_lt hβ_pos) hge2)]
        linarith

  have hSecDisj : ∀ (i i' : Fin M), i ≠ i' → ∀ u : ℝ × ℝ,
      ¬ (0 < det2D (ray i.val) (u - b₀) ∧
          det2D (ray ((i.val + 1) % M)) (u - b₀) < 0 ∧
          0 < det2D (ray i'.val) (u - b₀) ∧
          det2D (ray ((i'.val + 1) % M)) (u - b₀) < 0) := by
    intro i i' hij u hBoth
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact hSecDisjLt i i' hlt u hBoth
    · exact hSecDisjLt i' i hgt u ⟨hBoth.2.2.1, hBoth.2.2.2, hBoth.1, hBoth.2.1⟩

  let coneParabMap : (ℝ × ℝ → ℝ × ℝ) → R3 → R3 := fun g p =>
    let u : ℝ × ℝ := (p 0, p 1)
    let s : ℝ := p 2
    if 0 ≤ s ∧ s < 1 / 2 ∧ μ u ≤ 1 - 2 * s then
      let lam : ℝ := 1 - 2 * s
      let v : ℝ × ℝ := b₀ + lam⁻¹ • (u - b₀)
      let w : ℝ × ℝ := b₀ + lam • (g v - b₀)
      BraidClosure.mkR3 w.1 w.2 s
    else p

  have hClosed_polyCell : ∀ C : PolyCell3, IsClosed (polyCellSet C) := by
    intro C
    have hEq : polyCellSet C = ⋂ q ∈ C, {x : R3 | inner ℝ q.1 x ≤ q.2} := by
      ext x; simp [polyCellSet]
    rw [hEq]
    exact isClosed_biInter fun _ _ => isClosed_le (continuous_const.inner continuous_id) continuous_const

  have hStrictToInt : ∀ (C : PolyCell3) (x : R3),
      x ∈ polyCellSet C →
      (∀ q ∈ C, q.1 ≠ 0 → inner ℝ q.1 x < q.2) →
      x ∈ interior (polyCellSet C) := by
    intro C x hx hStrict
    let UOf : PolyCell3 → Set R3 := fun L =>
      {y : R3 | ∀ q ∈ L, (q.1 ≠ 0 → inner ℝ q.1 y < q.2) ∧ (q.1 = 0 → 0 ≤ q.2)}
    have hOpenU : ∀ L : PolyCell3, IsOpen (UOf L) := by
      intro L
      induction L with
      | nil =>
        have hUniv : UOf [] = Set.univ := by ext y; simp [UOf]
        rw [hUniv]; exact isOpen_univ
      | cons q qs ih =>
        have hCons : UOf (q :: qs) =
            {y : R3 | (q.1 ≠ 0 → inner ℝ q.1 y < q.2) ∧ (q.1 = 0 → 0 ≤ q.2)} ∩ UOf qs := by
          ext y
          simp only [UOf, Set.mem_ofPred_eq, Set.mem_inter_iff, List.mem_cons, forall_eq_or_imp]
        rw [hCons]
        refine IsOpen.inter ?_ ih
        by_cases hq0 : q.1 = 0
        · by_cases hc0 : 0 ≤ q.2
          · have hUniv : {y : R3 | (q.1 ≠ 0 → inner ℝ q.1 y < q.2) ∧ (q.1 = 0 → 0 ≤ q.2)} =
                Set.univ := by
              ext y; simp [hq0, hc0]
            rw [hUniv]; exact isOpen_univ
          · have hEmp : {y : R3 | (q.1 ≠ 0 → inner ℝ q.1 y < q.2) ∧ (q.1 = 0 → 0 ≤ q.2)} =
                ∅ := by
              ext y; simp [hq0, hc0]
            rw [hEmp]; exact isOpen_empty
        · have hLt : {y : R3 | (q.1 ≠ 0 → inner ℝ q.1 y < q.2) ∧ (q.1 = 0 → 0 ≤ q.2)} =
              {y : R3 | inner ℝ q.1 y < q.2} := by
            ext y; simp [hq0]
          rw [hLt]
          exact isOpen_lt (continuous_const.inner continuous_id) continuous_const
    refine mem_interior.mpr ⟨UOf C, ?_, hOpenU C, ?_⟩
    · intro y hy q hq
      by_cases hq0 : q.1 = 0
      · rw [hq0, inner_zero_left]
        exact (hy q hq).2 hq0
      · exact le_of_lt ((hy q hq).1 hq0)
    · intro q hq
      refine ⟨hStrict q hq, fun hq0 => ?_⟩
      have hle := hx q hq
      rwa [hq0, inner_zero_left] at hle

  have hStrictInt : ∀ (C : PolyCell3) (x : R3),
      x ∈ interior (polyCellSet C) →
      ∀ q ∈ C, q.1 ≠ 0 → inner ℝ q.1 x < q.2 := by
    intro C x hx q hq hne
    obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    have hnorm_pos : 0 < ‖q.1‖ := norm_pos_iff.mpr hne
    let δ : ℝ := ε / (2 * ‖q.1‖)
    have hδ_pos : 0 < δ := div_pos hε (by positivity)
    let x' : R3 := x + δ • q.1
    have hx'_ball : x' ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : x' - x = δ • q.1 := by dsimp [x']; abel
      rw [hdiff, norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos)]
      have hcalc : δ * ‖q.1‖ = ε / 2 := by
        dsimp [δ]
        rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (ne_of_gt hnorm_pos)]
      linarith
    have hle : inner ℝ q.1 x' ≤ q.2 := hBall hx'_ball q hq
    dsimp [x'] at hle
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_mul_norm] at hle
    have hpos_term : 0 < δ * (‖q.1‖ * ‖q.1‖) := by positivity
    linarith

  have hAppendDisjCells : ∀ {L₁ L₂ : List PolyCell3},
      (∀ i j : Fin L₁.length, i ≠ j →
        Disjoint (interior (polyCellSet (L₁[i.val]'i.isLt)))
          (interior (polyCellSet (L₁[j.val]'j.isLt)))) →
      (∀ i j : Fin L₂.length, i ≠ j →
        Disjoint (interior (polyCellSet (L₂[i.val]'i.isLt)))
          (interior (polyCellSet (L₂[j.val]'j.isLt)))) →
      (∀ C₁ ∈ L₁, ∀ C₂ ∈ L₂,
        Disjoint (interior (polyCellSet C₁)) (interior (polyCellSet C₂))) →
      ∀ i j : Fin (L₁ ++ L₂).length, i ≠ j →
        Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt))) := by
    intro L₁ L₂ hD1 hD2 hCross i j hij
    have hi_len : i.val < L₁.length + L₂.length := by simpa [List.length_append] using i.isLt
    have hj_len : j.val < L₁.length + L₂.length := by simpa [List.length_append] using j.isLt
    by_cases hi : i.val < L₁.length <;> by_cases hj : j.val < L₁.length
    · rw [List.getElem_append_left hi, List.getElem_append_left hj]
      exact hD1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
    · rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_of_not_lt hj)]
      exact hCross _ (List.getElem_mem _) _ (List.getElem_mem _)
    · rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_left hj]
      exact (hCross _ (List.getElem_mem _) _ (List.getElem_mem _)).symm
    · rw [List.getElem_append_right (Nat.le_of_not_lt hi),
          List.getElem_append_right (Nat.le_of_not_lt hj)]
      exact hD2 ⟨i.val - L₁.length, by omega⟩ ⟨j.val - L₁.length, by omega⟩
        (fun h => hij (Fin.ext (by have := Fin.mk.inj h; omega)))

  have hContUnionCells : ∀ (L : List PolyCell3) (F : R3 → R3),
      (∀ C ∈ L, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn F A (polyCellSet C)) →
      IsClosed {x : R3 | ∃ C ∈ L, x ∈ polyCellSet C} ∧
        ContinuousOn F {x : R3 | ∃ C ∈ L, x ∈ polyCellSet C} := by
    intro L F hAffL
    induction L with
    | nil =>
      have hEmp : {x : R3 | ∃ C ∈ ([] : List PolyCell3), x ∈ polyCellSet C} = ∅ := by
        ext x; simp
      rw [hEmp]
      exact ⟨isClosed_empty, continuousOn_empty F⟩
    | cons C Cs ih =>
      have hSplit : {x : R3 | ∃ D ∈ C :: Cs, x ∈ polyCellSet D} =
          polyCellSet C ∪ {x : R3 | ∃ D ∈ Cs, x ∈ polyCellSet D} := by
        ext x; simp
      obtain ⟨hClCs, hContCs⟩ := ih (fun D hD => hAffL D (List.mem_cons_of_mem C hD))
      obtain ⟨A, hA⟩ := hAffL C List.mem_cons_self
      rw [hSplit]
      exact ⟨(hClosed_polyCell C).union hClCs,
        (A.continuous_of_finiteDimensional.continuousOn.congr hA).union_of_isClosed
          hContCs (hClosed_polyCell C) hClCs⟩

  have hConePA : ∀ (g : ℝ × ℝ → ℝ × ℝ),
      IsPiecewiseAffineMapOn P_M (liftStrip2D g) →
      Set.MapsTo g C_M C_M →
      (∀ u ∈ polyEdgeSet2D (parabolaPoly M), g u = u) →
      IsPiecewiseAffineMapOn P_M (coneParabMap g) := by
    intro g hPA_g _hMaps_g hFix_g
    obtain ⟨_, cells_g, hPart_g, hAff_g⟩ := hPA_g

    let L_bad : List ℝ := cells_g.flatten.map (fun q => q.2 / (q.1 2))
    let N_bad : ℕ := L_bad.length
    let cand : ℕ → ℝ := fun m => ((m : ℝ) + 1) / ((N_bad : ℝ) + 2)
    have hDenCand : 0 < (N_bad : ℝ) + 2 := by positivity
    have hCandInj : Function.Injective cand := by
      intro m₁ m₂ hEq
      dsimp [cand] at hEq
      have h1 : (m₁ : ℝ) + 1 = (m₂ : ℝ) + 1 := by
        have hm : ((m₁ : ℝ) + 1) / ((N_bad : ℝ) + 2) * ((N_bad : ℝ) + 2) =
            ((m₂ : ℝ) + 1) / ((N_bad : ℝ) + 2) * ((N_bad : ℝ) + 2) :=
          congrArg (· * ((N_bad : ℝ) + 2)) hEq
        rwa [div_mul_cancel₀ _ (ne_of_gt hDenCand),
          div_mul_cancel₀ _ (ne_of_gt hDenCand)] at hm
      have hm_eq : (m₁ : ℝ) = (m₂ : ℝ) := by linarith
      exact Nat.cast_inj.mp hm_eq
    let S_cand : Finset ℝ := (Finset.range (N_bad + 1)).image cand
    have hCardLt : L_bad.toFinset.card < S_cand.card := by
      have h1 : L_bad.toFinset.card ≤ N_bad := List.toFinset_card_le L_bad
      have h2 : S_cand.card = N_bad + 1 := by
        dsimp [S_cand]
        rw [Finset.card_image_of_injective _ hCandInj, Finset.card_range]
      omega
    obtain ⟨s_star, hs_mem, hs_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hCardLt
    have hs_Ioo : s_star ∈ Set.Ioo (0 : ℝ) 1 := by
      dsimp [S_cand] at hs_mem
      rw [Finset.mem_image] at hs_mem
      rcases hs_mem with ⟨m, hm_range, rfl⟩
      rw [Finset.mem_range] at hm_range
      have hm_le : (m : ℝ) ≤ (N_bad : ℝ) := by
        have : m ≤ N_bad := by omega
        exact_mod_cast this
      dsimp [cand]
      exact ⟨div_pos (by positivity) hDenCand, (div_lt_one hDenCand).mpr (by linarith)⟩
    have hs_avoid : ∀ H ∈ cells_g, ∀ q ∈ H, s_star ≠ q.2 / (q.1 2) := by
      intro H hH q hq hEq
      apply hs_not_bad
      rw [List.mem_toFinset]
      exact List.mem_map.mpr ⟨q, List.mem_flatten.mpr ⟨H, hH, hq⟩, hEq.symm⟩

    let sliceLift : (ℝ × ℝ) → R3 := fun u => BraidClosure.mkR3 u.1 u.2 s_star
    have hCont_sliceLift : Continuous sliceLift := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun k => ?_)
      fin_cases k <;> dsimp [sliceLift, BraidClosure.mkR3]
      · exact continuous_fst
      · exact continuous_snd
      · exact continuous_const
    let Q : PolyCell3 → Set (ℝ × ℝ) := fun H => {u : ℝ × ℝ | sliceLift u ∈ polyCellSet H}
    have hClosed_Q : ∀ H : PolyCell3, IsClosed (Q H) :=
      fun H => (hClosed_polyCell H).preimage hCont_sliceLift
    have hQ_sub_CM : ∀ H ∈ cells_g, Q H ⊆ C_M := by
      intro H hH u hu
      have hp : sliceLift u ∈ P_M := by
        rw [hPart_g.2.2]
        exact ⟨H, hH, hu⟩
      simpa [sliceLift, hMk0, hMk1, Prod.mk.eta] using hp.1
    have hCM_cover_all : ∀ u ∈ C_M, ∃ H ∈ cells_g, u ∈ Q H := by
      intro u hu
      have hp : sliceLift u ∈ P_M :=
        ⟨by simpa [sliceLift, hMk0, hMk1, Prod.mk.eta] using hu,
          ⟨le_of_lt hs_Ioo.1, le_of_lt hs_Ioo.2⟩⟩
      rw [hPart_g.2.2] at hp
      exact hp

    have hLiftInt : ∀ H ∈ cells_g, ∀ u₀ ∈ interior (Q H),
        sliceLift u₀ ∈ interior (polyCellSet H) := by
      intro H hH u₀ hu₀
      have hu₀_Q : u₀ ∈ Q H := interior_subset hu₀
      obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu₀)
      refine hStrictToInt H (sliceLift u₀) hu₀_Q ?_
      intro q hq hw_ne
      let w : R3 := q.1
      let c : ℝ := q.2
      have hBaseLe : w 0 * u₀.1 + w 1 * u₀.2 + w 2 * s_star ≤ c := by
        simpa [sliceLift, hInnerMk, w, c] using hu₀_Q q hq
      by_cases hw01 : w 0 = 0 ∧ w 1 = 0
      · have hw2_ne : w 2 ≠ 0 := by
          intro hw2
          exact hw_ne (hR3_ext hw01.1 hw01.2 hw2)
        rw [hInnerMk, hw01.1, hw01.2]
        rw [hw01.1, hw01.2] at hBaseLe
        have hle_z : w 2 * s_star ≤ c := by linarith
        rcases lt_or_eq_of_le hle_z with hlt_z | heq_z
        · linarith
        · exfalso
          apply hs_avoid H hH q hq
          calc s_star = (w 2 * s_star) / w 2 := (mul_div_cancel_left₀ _ hw2_ne).symm
            _ = c / w 2 := by rw [heq_z]
      · have hw_sq_pos : 0 < w 0 ^ 2 + w 1 ^ 2 := by
          by_contra hle_sq
          have h0 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
          have h1 : w 1 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
          exact hw01 ⟨h0, h1⟩
        let den : ℝ := 2 * (|w 0| + |w 1| + 1)
        have hden_pos : 0 < den := by positivity
        let δ : ℝ := ε / den
        have hδ_pos : 0 < δ := div_pos hε hden_pos
        let u' : ℝ × ℝ := (u₀.1 + δ * w 0, u₀.2 + δ * w 1)
        have hu'_ball : u' ∈ Metric.ball u₀ ε := by
          rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          dsimp [u']
          rw [add_sub_cancel_left, add_sub_cancel_left,
            abs_mul, abs_mul, abs_of_pos hδ_pos]
          have hprod : δ * (|w 0| + |w 1| + 1) = ε / 2 := by
            dsimp [δ, den]
            rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (by positivity : (|w 0| + |w 1| + 1) ≠ 0)]
          refine max_lt ?_ ?_
          · calc δ * |w 0| ≤ δ * (|w 0| + |w 1| + 1) :=
                mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (w 1)]) (le_of_lt hδ_pos)
              _ < ε := by linarith
          · calc δ * |w 1| ≤ δ * (|w 0| + |w 1| + 1) :=
                mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (w 0)]) (le_of_lt hδ_pos)
              _ < ε := by linarith
        have hu'_le : w 0 * u'.1 + w 1 * u'.2 + w 2 * s_star ≤ c := by
          simpa [sliceLift, hInnerMk, w, c] using hBall hu'_ball q hq
        have hstep_pos : 0 < δ * (w 0 ^ 2 + w 1 ^ 2) := mul_pos hδ_pos hw_sq_pos
        have hExpand : w 0 * u'.1 + w 1 * u'.2 + w 2 * s_star =
            (w 0 * u₀.1 + w 1 * u₀.2 + w 2 * s_star) + δ * (w 0 ^ 2 + w 1 ^ 2) := by
          dsimp [u']; ring
        rw [hInnerMk]
        linarith

    let idxPos : List (Fin cells_g.length) :=
      (List.finRange cells_g.length).filter
        (fun idx => decide (interior (Q (cells_g[idx.val]'idx.isLt))).Nonempty)
    let idxZero : List (Fin cells_g.length) :=
      (List.finRange cells_g.length).filter
        (fun idx => !decide (interior (Q (cells_g[idx.val]'idx.isLt))).Nonempty)
    let sliceCells : List PolyCell3 := idxPos.map (fun idx => cells_g[idx.val]'idx.isLt)

    have hIdxPos_nodup : idxPos.Nodup :=
      (List.nodup_finRange cells_g.length).filter _

    have hSliceDisj2D : ∀ k₁ k₂ : Fin sliceCells.length, k₁ ≠ k₂ →
        Disjoint (interior (Q (sliceCells[k₁.val]'k₁.isLt)))
          (interior (Q (sliceCells[k₂.val]'k₂.isLt))) := by
      intro k₁ k₂ hk_ne
      rw [Set.disjoint_left]
      intro u₀ hu₁ hu₂
      have hk1_idx : k₁.val < idxPos.length := by simpa [sliceCells] using k₁.isLt
      have hk2_idx : k₂.val < idxPos.length := by simpa [sliceCells] using k₂.isLt
      let i₁ : Fin cells_g.length := idxPos[k₁.val]'hk1_idx
      let i₂ : Fin cells_g.length := idxPos[k₂.val]'hk2_idx
      have hi_ne : i₁ ≠ i₂ := by
        intro hEq
        have hk_eq : k₁.val = k₂.val :=
          (hIdxPos_nodup.getElem_inj_iff (i := k₁.val) (j := k₂.val)
            (hi := hk1_idx) (hj := hk2_idx)).mp hEq
        exact hk_ne (Fin.ext hk_eq)
      have hEq1 : sliceCells[k₁.val]'k₁.isLt = cells_g[i₁.val]'i₁.isLt := by
        simp [sliceCells, i₁]
      have hEq2 : sliceCells[k₂.val]'k₂.isLt = cells_g[i₂.val]'i₂.isLt := by
        simp [sliceCells, i₂]
      rw [hEq1] at hu₁
      rw [hEq2] at hu₂
      have h3d_1 := hLiftInt _ (List.getElem_mem _) u₀ hu₁
      have h3d_2 := hLiftInt _ (List.getElem_mem _) u₀ hu₂
      exact Set.disjoint_left.mp (hPart_g.2.1 i₁ i₂ hi_ne) h3d_1 h3d_2

    have hNowhereUnion : ∀ {E₁ E₂ : Set (ℝ × ℝ)},
        IsClosed E₁ → interior E₁ = ∅ → interior E₂ = ∅ → interior (E₁ ∪ E₂) = ∅ := by
      intro E₁ E₂ hCl₁ hI₁ hI₂
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      have hSub1 : interior (E₁ ∪ E₂) \ E₁ ⊆ interior E₂ := by
        refine interior_maximal ?_ (isOpen_interior.sdiff hCl₁)
        intro z hz
        rcases interior_subset hz.1 with hz1 | hz2
        · exact absurd hz1 hz.2
        · exact hz2
      have hInE₁ : x ∈ E₁ := by
        by_contra hx_not
        have hx_in2 : x ∈ interior E₂ := hSub1 ⟨hx, hx_not⟩
        rw [hI₂] at hx_in2
        exact hx_in2
      have hAllE₁ : interior (E₁ ∪ E₂) ⊆ interior E₁ := by
        refine interior_maximal ?_ isOpen_interior
        intro y hy
        by_contra hy_not
        have hy_in2 : y ∈ interior E₂ := hSub1 ⟨hy, hy_not⟩
        rw [hI₂] at hy_in2
        exact hy_in2
      have hx_in1 : x ∈ interior E₁ := hAllE₁ hx
      rw [hI₁] at hx_in1
      exact hx_in1

    let UIdx : List (Fin cells_g.length) → Set (ℝ × ℝ) := fun L =>
      {u : ℝ × ℝ | ∃ idx ∈ L, u ∈ Q (cells_g[idx.val]'idx.isLt)}
    have hClosed_UIdx : ∀ L : List (Fin cells_g.length), IsClosed (UIdx L) := by
      intro L
      induction L with
      | nil =>
        have hEmp : UIdx [] = ∅ := by ext u; simp [UIdx]
        rw [hEmp]; exact isClosed_empty
      | cons idx rest ih =>
        have hCons : UIdx (idx :: rest) = Q (cells_g[idx.val]'idx.isLt) ∪ UIdx rest := by
          ext u; simp [UIdx]
        rw [hCons]
        exact (hClosed_Q _).union ih

    have hIntEmpty_UZero : interior (UIdx idxZero) = ∅ := by
      have hAllEmpty : ∀ idx ∈ idxZero, interior (Q (cells_g[idx.val]'idx.isLt)) = ∅ := by
        intro idx hidx
        dsimp [idxZero] at hidx
        rw [List.mem_filter] at hidx
        rw [Bool.not_eq_true', decide_eq_false_iff_not, Set.not_nonempty_iff_eq_empty] at hidx
        exact hidx.2
      generalize idxZero = L at hAllEmpty ⊢
      induction L with
      | nil =>
        have hEmp : UIdx [] = ∅ := by ext u; simp [UIdx]
        rw [hEmp]; exact interior_empty
      | cons idx rest ih =>
        have hCons : UIdx (idx :: rest) = Q (cells_g[idx.val]'idx.isLt) ∪ UIdx rest := by
          ext u; simp [UIdx]
        rw [hCons]
        exact hNowhereUnion (hClosed_Q _) (hAllEmpty idx List.mem_cons_self)
          (ih fun j hj => hAllEmpty j (List.mem_cons_of_mem idx hj))

    let U_pos : Set (ℝ × ℝ) := {u : ℝ × ℝ | ∃ H ∈ sliceCells, u ∈ Q H}
    have hUpos_eq : U_pos = UIdx idxPos := by
      ext u; simp [U_pos, UIdx, sliceCells]
    have hClosed_Upos : IsClosed U_pos := by
      rw [hUpos_eq]; exact hClosed_UIdx idxPos

    have hUnion_CM : U_pos ∪ UIdx idxZero = C_M := by
      ext u
      constructor
      · rintro (⟨H, hH, huQ⟩ | ⟨idx, _, huQ⟩)
        · rcases List.mem_map.mp hH with ⟨idx, _, rfl⟩
          exact hQ_sub_CM _ (List.getElem_mem _) huQ
        · exact hQ_sub_CM _ (List.getElem_mem _) huQ
      · intro hu
        obtain ⟨H, hH, huQ⟩ := hCM_cover_all u hu
        rcases List.mem_iff_getElem.mp hH with ⟨k, hk, rfl⟩
        let idx : Fin cells_g.length := ⟨k, hk⟩
        have hfin : idx ∈ List.finRange cells_g.length := List.mem_finRange idx
        by_cases hne : (interior (Q (cells_g[idx.val]'idx.isLt))).Nonempty
        · left
          refine ⟨cells_g[idx.val]'idx.isLt, List.mem_map.mpr ⟨idx, ?_, rfl⟩, huQ⟩
          exact List.mem_filter.mpr ⟨hfin, decide_eq_true hne⟩
        · right
          refine ⟨idx, List.mem_filter.mpr ⟨hfin, ?_⟩, huQ⟩
          simp [hne]

    have hIntCM_sub_Upos : interior C_M ⊆ U_pos := by
      intro u hu_int
      by_contra hu_not
      have hSub : interior C_M \ U_pos ⊆ interior (UIdx idxZero) := by
        refine interior_maximal ?_ (isOpen_interior.sdiff hClosed_Upos)
        intro z hz
        have hz_CM : z ∈ U_pos ∪ UIdx idxZero := by
          rw [hUnion_CM]; exact interior_subset hz.1
        rcases hz_CM with hz1 | hz2
        · exact absurd hz1 hz.2
        · exact hz2
      have hu_in0 : u ∈ interior (UIdx idxZero) := hSub ⟨hu_int, hu_not⟩
      rw [hIntEmpty_UZero] at hu_in0
      exact hu_in0

    have hClos_sub_Upos : closure (interior C_M) ⊆ U_pos :=
      closure_minimal hIntCM_sub_Upos hClosed_Upos

    have hCM_eq_Upos : C_M = U_pos := by
      refine Set.Subset.antisymm ?_ (fun u hu => by rw [← hUnion_CM]; exact Or.inl hu)
      intro u hu
      apply hClos_sub_Upos
      rw [Metric.mem_closure_iff]
      intro ε hε
      let δ : ℝ := min (1 / 2) (ε / (2 * (‖u - b₀‖ + 1)))
      have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
      have hδ_le1 : δ ≤ 1 / 2 := min_le_left _ _
      have hδ_le2 : δ ≤ ε / (2 * (‖u - b₀‖ + 1)) := min_le_right _ _
      let t : ℝ := 1 - δ
      have ht_nonneg : 0 ≤ t := by dsimp [t]; linarith
      have ht_lt1 : t < 1 := by dsimp [t]; linarith
      let u_t : ℝ × ℝ := b₀ + t • (u - b₀)
      have hut_int : u_t ∈ interior C_M := by
        rw [hInt_iff]
        dsimp [u_t]
        rw [hHomog t u ht_nonneg]
        have hμ_u : μ u ≤ 1 := (hCM_iff u).mp hu
        calc t * μ u ≤ t * 1 := mul_le_mul_of_nonneg_left hμ_u ht_nonneg
          _ < 1 := by linarith
      refine ⟨u_t, hut_int, ?_⟩
      rw [dist_eq_norm]
      have hdiff : u - u_t = δ • (u - b₀) := by ext <;> dsimp [u_t, t] <;> ring
      rw [hdiff, norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos)]
      calc δ * ‖u - b₀‖
          ≤ (ε / (2 * (‖u - b₀‖ + 1))) * (‖u - b₀‖ + 1) :=
            mul_le_mul hδ_le2 (by linarith) (norm_nonneg _) (by positivity)
        _ = ε / 2 := by
            rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (by positivity : (‖u - b₀‖ + 1) ≠ 0)]
        _ < ε := by linarith

    have hSliceProp : ∀ H ∈ sliceCells,
        H ∈ cells_g ∧
        (interior (Q H)).Nonempty ∧
        Q H ⊆ C_M ∧
        ∃ (L_H : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (c_H : ℝ × ℝ),
          ∀ v ∈ Q H, g v = L_H v + c_H := by
      intro H hH
      rcases List.mem_map.mp hH with ⟨idx, hidx_mem, rfl⟩
      dsimp [idxPos] at hidx_mem
      rw [List.mem_filter] at hidx_mem
      have hH_mem : cells_g[idx.val]'idx.isLt ∈ cells_g := List.getElem_mem _
      have hIntNe : (interior (Q (cells_g[idx.val]'idx.isLt))).Nonempty :=
        of_decide_eq_true hidx_mem.2
      obtain ⟨A, hA⟩ := hAff_g _ hH_mem
      let e₀ : R3 := BraidClosure.mkR3 1 0 0
      let e₁ : R3 := BraidClosure.mkR3 0 1 0
      let p_base : R3 := BraidClosure.mkR3 0 0 s_star
      let L_H : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := {
        toFun := fun w =>
          (w.1 * (A.linear e₀) 0 + w.2 * (A.linear e₁) 0,
           w.1 * (A.linear e₀) 1 + w.2 * (A.linear e₁) 1)
        map_add' := fun x y => by ext <;> dsimp <;> ring
        map_smul' := fun r x => by ext <;> dsimp <;> ring
      }
      let c_H : ℝ × ℝ := ((A p_base) 0, (A p_base) 1)
      refine ⟨hH_mem, hIntNe, hQ_sub_CM _ hH_mem, L_H, c_H, ?_⟩
      intro v hv
      have hEqSlice : sliceLift v = (v.1 • e₀ + v.2 • e₁) + p_base := by
        apply hR3_ext
        · change v.1 = (v.1 * 1 + v.2 * 0) + 0; ring
        · change v.2 = (v.1 * 0 + v.2 * 1) + 0; ring
        · change s_star = (v.1 * 0 + v.2 * 0) + s_star; ring
      have hAv : A (sliceLift v) = v.1 • A.linear e₀ + v.2 • A.linear e₁ + A p_base := by
        have hvadd : A ((v.1 • e₀ + v.2 • e₁) + p_base) =
            A.linear (v.1 • e₀ + v.2 • e₁) + A p_base := by
          simpa only [vadd_eq_add] using A.map_vadd p_base (v.1 • e₀ + v.2 • e₁)
        rw [hEqSlice, hvadd, map_add, map_smul, map_smul]
      have hLiftEq : liftStrip2D g (sliceLift v) = A (sliceLift v) := hA hv
      have hv_eta : ((sliceLift v) 0, (sliceLift v) 1) = v := Prod.mk.eta
      unfold liftStrip2D at hLiftEq
      rw [hv_eta, hAv] at hLiftEq
      ext
      · exact congrArg (fun z : R3 => z 0) hLiftEq
      · exact congrArg (fun z : R3 => z 1) hLiftEq

    let pyrBotCell : PolyCell3 → PolyCell3 := fun H =>
      (BraidClosure.mkR3 0 0 (-1), 0) ::
      (BraidClosure.mkR3 0 0 1, 1 / 2) ::
      H.map (fun q =>
        let w := q.1
        let gam := q.2 - w 2 * s_star
        (BraidClosure.mkR3 (w 0) (w 1) (2 * (gam - (w 0 * b₀.1 + w 1 * b₀.2))), gam))

    let latWedgeCell : Fin M → PolyCell3 := fun i =>
      let va := ray i.val
      let vb := ray ((i.val + 1) % M)
      let n := edgeNormal i.val
      let d := edgeSlack i.val
      [(BraidClosure.mkR3 va.2 (-va.1) 0, va.2 * b₀.1 - va.1 * b₀.2),
       (BraidClosure.mkR3 (-vb.2) vb.1 0, -vb.2 * b₀.1 + vb.1 * b₀.2),
       (BraidClosure.mkR3 n.1 n.2 0, d + n.1 * b₀.1 + n.2 * b₀.2),
       (BraidClosure.mkR3 0 0 (-1), 0),
       (BraidClosure.mkR3 0 0 1, 1 / 2),
       (BraidClosure.mkR3 (-n.1) (-n.2) (-2 * d), -d - n.1 * b₀.1 - n.2 * b₀.2)]

    let topFanCell : Fin M → PolyCell3 := fun i =>
      let va := ray i.val
      let vb := ray ((i.val + 1) % M)
      let n := edgeNormal i.val
      let d := edgeSlack i.val
      [(BraidClosure.mkR3 va.2 (-va.1) 0, va.2 * b₀.1 - va.1 * b₀.2),
       (BraidClosure.mkR3 (-vb.2) vb.1 0, -vb.2 * b₀.1 + vb.1 * b₀.2),
       (BraidClosure.mkR3 n.1 n.2 0, d + n.1 * b₀.1 + n.2 * b₀.2),
       (BraidClosure.mkR3 0 0 (-1), -(1 / 2)),
       (BraidClosure.mkR3 0 0 1, 1)]

    let pyrCells : List PolyCell3 := sliceCells.map pyrBotCell
    let latCells : List PolyCell3 := (List.finRange M).map latWedgeCell
    let topCells : List PolyCell3 := (List.finRange M).map topFanCell
    let allCells : List PolyCell3 := pyrCells ++ (latCells ++ topCells)

    have hPyrMemIff : ∀ (H : PolyCell3) (x : R3),
        x ∈ polyCellSet (pyrBotCell H) ↔
          0 ≤ x 2 ∧ x 2 ≤ 1 / 2 ∧
          ∀ q ∈ H, q.1 0 * (x 0 - b₀.1) + q.1 1 * (x 1 - b₀.2) ≤
            (1 - 2 * x 2) * (q.2 - q.1 2 * s_star - q.1 0 * b₀.1 - q.1 1 * b₀.2) := by
      intro H x
      dsimp [pyrBotCell, polyCellSet]
      simp only [List.mem_cons, List.mem_map, forall_eq_or_imp, forall_exists_index,
        and_imp, forall_apply_eq_imp_iff₂]
      have h1 : inner ℝ (BraidClosure.mkR3 0 0 (-1)) x ≤ 0 ↔ 0 ≤ x 2 := by
        rw [hInnerFlip3]; constructor <;> intro h <;> linarith
      have h2 : inner ℝ (BraidClosure.mkR3 0 0 1) x ≤ 1 / 2 ↔ x 2 ≤ 1 / 2 := by
        rw [hInnerFlip3]; constructor <;> intro h <;> linarith
      rw [h1, h2]
      refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun q _ => ?_
      rw [hInnerFlip3]
      constructor <;> intro h <;> linarith

    have hPyrBelowHalfIff : ∀ (H : PolyCell3) (x : R3),
        0 ≤ x 2 → x 2 < 1 / 2 →
        (x ∈ polyCellSet (pyrBotCell H) ↔
          b₀ + (1 - 2 * x 2)⁻¹ • ((x 0, x 1) - b₀) ∈ Q H) := by
      intro H x hx0 hx_lt
      let lam : ℝ := 1 - 2 * x 2
      have hlam_pos : 0 < lam := by dsimp [lam]; linarith
      have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
      rw [hPyrMemIff]
      simp only [hx0, le_of_lt hx_lt, true_and]
      refine forall₂_congr fun q _ => ?_
      change q.1 0 * (x 0 - b₀.1) + q.1 1 * (x 1 - b₀.2) ≤
          lam * (q.2 - q.1 2 * s_star - q.1 0 * b₀.1 - q.1 1 * b₀.2) ↔
        inner ℝ q.1 (sliceLift (b₀ + lam⁻¹ • ((x 0, x 1) - b₀))) ≤ q.2
      rw [hInnerMk]
      dsimp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      constructor
      · intro hle
        have hdiv : lam⁻¹ * (q.1 0 * (x 0 - b₀.1) + q.1 1 * (x 1 - b₀.2)) ≤
            q.2 - q.1 2 * s_star - q.1 0 * b₀.1 - q.1 1 * b₀.2 := by
          have hm := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (le_of_lt hlam_pos))
          rwa [inv_mul_cancel_left₀ hlam_ne] at hm
        linarith
      · intro hle
        have h1 : lam⁻¹ * (q.1 0 * (x 0 - b₀.1) + q.1 1 * (x 1 - b₀.2)) ≤
            q.2 - q.1 2 * s_star - q.1 0 * b₀.1 - q.1 1 * b₀.2 := by linarith
        have hm := mul_le_mul_of_nonneg_left h1 (le_of_lt hlam_pos)
        rwa [mul_inv_cancel_left₀ hlam_ne] at hm

    have hPyrApexCollapse : ∀ H ∈ sliceCells, ∀ x ∈ polyCellSet (pyrBotCell H),
        x 2 = 1 / 2 → x = BraidClosure.mkR3 b₀.1 b₀.2 (1 / 2) := by
      intro H hH x hx hx2
      obtain ⟨_, ⟨u_in, hu_in_int⟩, hQ_sub, _⟩ := hSliceProp H hH
      have hu_in : u_in ∈ Q H := interior_subset hu_in_int
      have hRecRay : ∀ t : ℝ, 0 ≤ t → u_in + t • ((x 0, x 1) - b₀) ∈ C_M := by
        intro t ht
        apply hQ_sub
        intro q hq
        rw [hInnerMk]
        have hBase : q.1 0 * u_in.1 + q.1 1 * u_in.2 + q.1 2 * s_star ≤ q.2 := by
          simpa [sliceLift, hInnerMk] using hu_in q hq
        have hSlope : q.1 0 * (x 0 - b₀.1) + q.1 1 * (x 1 - b₀.2) ≤ 0 := by
          have hm := (hPyrMemIff H x).mp hx
          have hm' := hm.2.2 q hq
          have hzero : (1 - 2 * (1 / 2 : ℝ)) *
              (q.2 - q.1 2 * s_star - q.1 0 * b₀.1 - q.1 1 * b₀.2) = 0 := by ring
          rw [hx2, hzero] at hm'
          exact hm'
        have hProd : t * (q.1 0 * (x 0 - b₀.1) + q.1 1 * (x 1 - b₀.2)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos ht hSlope
        dsimp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
        linarith
      have hZeroSlope : ∀ (a d B : ℝ), 0 ≤ B → (∀ t : ℝ, 0 ≤ t → |a + t * d| ≤ B) → d = 0 := by
        intro a d B hB hBnd
        by_contra hd_ne
        have hd_pos : 0 < |d| := abs_pos.mpr hd_ne
        let t₀ : ℝ := (|a| + B + 1) / |d|
        have ht₀_pos : 0 ≤ t₀ := div_nonneg (by positivity) (le_of_lt hd_pos)
        have h1 : |a + t₀ * d| ≤ B := hBnd t₀ ht₀_pos
        have h2 : |t₀ * d| = |a| + B + 1 := by
          rw [abs_mul, abs_of_nonneg ht₀_pos]
          dsimp [t₀]
          exact div_mul_cancel₀ _ (ne_of_gt hd_pos)
        have h3 : |t₀ * d| ≤ |a + t₀ * d| + |a| := by
          calc |t₀ * d| = |(a + t₀ * d) + (-a)| := by ring_nf
            _ ≤ |a + t₀ * d| + |-a| := abs_add_le _ _
            _ = |a + t₀ * d| + |a| := by rw [abs_neg]
        linarith
      have hd0 : x 0 - b₀.1 = 0 :=
        hZeroSlope u_in.1 (x 0 - b₀.1) (M : ℝ) (Nat.cast_nonneg M)
          (fun t ht => (hBoxCM _ (hRecRay t ht)).1)
      have hd1 : x 1 - b₀.2 = 0 :=
        hZeroSlope u_in.2 (x 1 - b₀.2) ((M : ℝ) ^ 2) (sq_nonneg _)
          (fun t ht => (hBoxCM _ (hRecRay t ht)).2)
      apply hR3_ext
      · rw [hMk0]; linarith
      · rw [hMk1]; linarith
      · rw [hMk2]; exact hx2

    have hPyrProps : ∀ H ∈ sliceCells,
        (interior (polyCellSet (pyrBotCell H))).Nonempty ∧
        polyCellSet (pyrBotCell H) ⊆ P_M ∧
        (∀ x ∈ interior (polyCellSet (pyrBotCell H)),
          0 < x 2 ∧ x 2 < 1 / 2 ∧
          b₀ + (1 - 2 * x 2)⁻¹ • ((x 0, x 1) - b₀) ∈ interior (Q H) ∧
          μ (x 0, x 1) < 1 - 2 * x 2) ∧
        (∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn (coneParabMap g) A (polyCellSet (pyrBotCell H))) := by
      intro H hH
      obtain ⟨_, ⟨u₀, hu₀_int⟩, hQ_sub, L_H, c_H, hAff_H⟩ := hSliceProp H hH
      refine ⟨?_, ?_, ?_, ?_⟩
      · let Φ_safe : R3 → ℝ × ℝ := fun x =>
          let den : ℝ := max (1 / 8 : ℝ) (1 - 2 * x 2)
          b₀ + den⁻¹ • ((x 0, x 1) - b₀)
        have hCont_den : Continuous (fun x : R3 => max (1 / 8 : ℝ) (1 - 2 * x 2)) :=
          continuous_const.max (continuous_const.sub (continuous_const.mul (hCont_coord 2)))
        have hDenNe : ∀ x : R3, max (1 / 8 : ℝ) (1 - 2 * x 2) ≠ 0 := by
          intro x
          have : (1 / 8 : ℝ) ≤ max (1 / 8 : ℝ) (1 - 2 * x 2) := le_max_left _ _
          linarith
        have hCont_Φ : Continuous Φ_safe :=
          continuous_const.add ((hCont_den.inv₀ hDenNe).smul
            (((hCont_coord 0).prodMk (hCont_coord 1)).sub continuous_const))
        let V_open : Set R3 :=
          ({x : R3 | 0 < x 2} ∩ {x : R3 | x 2 < 3 / 8}) ∩ Φ_safe ⁻¹' interior (Q H)
        have hOpen_V : IsOpen V_open :=
          ((isOpen_lt continuous_const (hCont_coord 2)).inter
            (isOpen_lt (hCont_coord 2) continuous_const)).inter
            (isOpen_interior.preimage hCont_Φ)
        have hSub_V : V_open ⊆ polyCellSet (pyrBotCell H) := by
          intro x ⟨⟨hx0, hx38⟩, hx_pre⟩
          change 0 < x 2 at hx0
          change x 2 < 3 / 8 at hx38
          rw [hPyrBelowHalfIff H x (le_of_lt hx0) (by linarith)]
          have hmax_eq : max (1 / 8 : ℝ) (1 - 2 * x 2) = 1 - 2 * x 2 :=
            max_eq_right (by linarith)
          have hΦ_eq : Φ_safe x = b₀ + (1 - 2 * x 2)⁻¹ • ((x 0, x 1) - b₀) := by
            dsimp [Φ_safe]; rw [hmax_eq]
          rw [← hΦ_eq]
          exact interior_subset hx_pre
        let x_wit : R3 :=
          BraidClosure.mkR3 ((b₀.1 + u₀.1) / 2) ((b₀.2 + u₀.2) / 2) (1 / 4)
        have hx_wit_V : x_wit ∈ V_open := by
          refine ⟨⟨by change (0 : ℝ) < 1 / 4; norm_num,
            by change (1 / 4 : ℝ) < 3 / 8; norm_num⟩, ?_⟩
          change Φ_safe x_wit ∈ interior (Q H)
          have hΦ_wit : Φ_safe x_wit = u₀ := by
            dsimp [Φ_safe, x_wit]
            rw [hMk0, hMk1, hMk2]
            have hm : max (1 / 8 : ℝ) (1 - 2 * (1 / 4 : ℝ)) = 1 / 2 := by norm_num
            rw [hm]
            ext <;> dsimp <;> ring
          rwa [hΦ_wit]
        exact ⟨x_wit, mem_interior.mpr ⟨V_open, hSub_V, hOpen_V, hx_wit_V⟩⟩
      · intro x hx
        have hBounds := (hPyrMemIff H x).mp hx
        rcases lt_or_eq_of_le hBounds.2.1 with hx_lt | hx_eq
        · have hv_Q : b₀ + (1 - 2 * x 2)⁻¹ • ((x 0, x 1) - b₀) ∈ Q H :=
            (hPyrBelowHalfIff H x hBounds.1 hx_lt).mp hx
          let lam : ℝ := 1 - 2 * x 2
          have hlam_pos : 0 < lam := by dsimp [lam]; linarith
          let v : ℝ × ℝ := b₀ + lam⁻¹ • ((x 0, x 1) - b₀)
          have hv_CM : v ∈ C_M := hQ_sub hv_Q
          have hx_rec : b₀ + lam • (v - b₀) = (x 0, x 1) := by
            ext <;> dsimp [v] <;>
              rw [add_sub_cancel_left, mul_inv_cancel_left₀ (ne_of_gt hlam_pos)] <;> ring
          have hμ_x : μ (x 0, x 1) ≤ 1 := by
            rw [← hx_rec, hHomog lam v (le_of_lt hlam_pos)]
            have hμ_v : μ v ≤ 1 := (hCM_iff v).mp hv_CM
            calc lam * μ v ≤ lam * 1 := mul_le_mul_of_nonneg_left hμ_v (le_of_lt hlam_pos)
              _ ≤ 1 := by dsimp [lam]; linarith [hBounds.1]
          exact ⟨(hCM_iff _).mpr hμ_x, ⟨hBounds.1, by linarith⟩⟩
        · rw [hPyrApexCollapse H hH x hx hx_eq]
          refine ⟨by simpa [hMk0, hMk1, Prod.mk.eta] using hb₀_in_CM, ?_⟩
          rw [hMk2]; constructor <;> norm_num
      · intro x hx_int
        have hne_lo : BraidClosure.mkR3 0 0 (-1) ≠ 0 := by
          intro h0
          have : (BraidClosure.mkR3 0 0 (-1)) 2 = 0 := congrArg (fun z : R3 => z 2) h0
          norm_num [hMk2] at this
        have hne_hi : BraidClosure.mkR3 0 0 1 ≠ 0 := by
          intro h0
          have : (BraidClosure.mkR3 0 0 1) 2 = 0 := congrArg (fun z : R3 => z 2) h0
          norm_num [hMk2] at this
        have hx0_gt : 0 < x 2 := by
          have h := hStrictInt (pyrBotCell H) x hx_int (BraidClosure.mkR3 0 0 (-1), 0)
            List.mem_cons_self hne_lo
          dsimp only at h
          rw [hInnerFlip3] at h; linarith
        have hx12_lt : x 2 < 1 / 2 := by
          have h := hStrictInt (pyrBotCell H) x hx_int (BraidClosure.mkR3 0 0 1, 1 / 2)
            (List.mem_cons_of_mem _ List.mem_cons_self) hne_hi
          dsimp only at h
          rw [hInnerFlip3] at h; linarith
        let lam : ℝ := 1 - 2 * x 2
        have hlam_pos : 0 < lam := by dsimp [lam]; linarith
        have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
        let v : ℝ × ℝ := b₀ + lam⁻¹ • ((x 0, x 1) - b₀)
        obtain ⟨r, hr_pos, hBall_r⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx_int)
        have hv_intQ : v ∈ interior (Q H) := by
          refine mem_interior.mpr ⟨Metric.ball v (r / (2 * lam)), ?_, Metric.isOpen_ball,
            Metric.mem_ball_self (div_pos hr_pos (by positivity))⟩
          intro v' hv'
          rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hv'
          let x' : R3 :=
            BraidClosure.mkR3 (b₀.1 + lam * (v'.1 - b₀.1)) (b₀.2 + lam * (v'.2 - b₀.2)) (x 2)
          have hx'_ball : x' ∈ Metric.ball x r := by
            rw [Metric.mem_ball, dist_eq_norm]
            have hd0 : |(x' - x) 0| < r / 2 := by
              have heq0 : (x' - x) 0 = lam * (v'.1 - v.1) := by
                change (b₀.1 + lam * (v'.1 - b₀.1)) - x 0 =
                  lam * (v'.1 - (b₀.1 + lam⁻¹ * (x 0 - b₀.1)))
                calc (b₀.1 + lam * (v'.1 - b₀.1)) - x 0
                    = lam * v'.1 - lam * b₀.1 - (x 0 - b₀.1) := by ring
                  _ = lam * v'.1 - lam * b₀.1 - lam * (lam⁻¹ * (x 0 - b₀.1)) := by
                        rw [mul_inv_cancel_left₀ hlam_ne]
                  _ = lam * (v'.1 - (b₀.1 + lam⁻¹ * (x 0 - b₀.1))) := by ring
              rw [heq0, abs_mul, abs_of_pos hlam_pos]
              have hlt1 : |v'.1 - v.1| < r / (2 * lam) := lt_of_le_of_lt (le_max_left _ _) hv'
              have hm := mul_lt_mul_of_pos_left hlt1 hlam_pos
              have hr_rhs : lam * (r / (2 * lam)) = r / 2 := by
                rw [mul_div_assoc', mul_comm lam r, mul_div_mul_right _ _ hlam_ne]
              rwa [hr_rhs] at hm
            have hd1 : |(x' - x) 1| < r / 2 := by
              have heq1 : (x' - x) 1 = lam * (v'.2 - v.2) := by
                change (b₀.2 + lam * (v'.2 - b₀.2)) - x 1 =
                  lam * (v'.2 - (b₀.2 + lam⁻¹ * (x 1 - b₀.2)))
                calc (b₀.2 + lam * (v'.2 - b₀.2)) - x 1
                    = lam * v'.2 - lam * b₀.2 - (x 1 - b₀.2) := by ring
                  _ = lam * v'.2 - lam * b₀.2 - lam * (lam⁻¹ * (x 1 - b₀.2)) := by
                        rw [mul_inv_cancel_left₀ hlam_ne]
                  _ = lam * (v'.2 - (b₀.2 + lam⁻¹ * (x 1 - b₀.2))) := by ring
              rw [heq1, abs_mul, abs_of_pos hlam_pos]
              have hlt2 : |v'.2 - v.2| < r / (2 * lam) := lt_of_le_of_lt (le_max_right _ _) hv'
              have hm := mul_lt_mul_of_pos_left hlt2 hlam_pos
              have hr_rhs : lam * (r / (2 * lam)) = r / 2 := by
                rw [mul_div_assoc', mul_comm lam r, mul_div_mul_right _ _ hlam_ne]
              rwa [hr_rhs] at hm
            have hd2 : (x' - x) 2 = 0 := sub_self (x 2)
            have hnorm_sq : ‖x' - x‖ ^ 2 = ∑ k : Fin 3, ‖(x' - x).ofLp k‖ ^ 2 :=
              PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (x' - x)
            rw [Fin.sum_univ_three] at hnorm_sq
            have h0_sq : ‖(x' - x).ofLp 0‖ ^ 2 = |(x' - x) 0| ^ 2 := by simp [Real.norm_eq_abs]
            have h1_sq : ‖(x' - x).ofLp 1‖ ^ 2 = |(x' - x) 1| ^ 2 := by simp [Real.norm_eq_abs]
            have h2_sq : ‖(x' - x).ofLp 2‖ ^ 2 = 0 := by
              rw [show (x' - x).ofLp 2 = (x' - x) 2 from rfl, hd2]; simp
            have hsq0_le : |(x' - x) 0| ^ 2 ≤ (r / 2) ^ 2 := by
              nlinarith [abs_nonneg ((x' - x) 0)]
            have hsq1_le : |(x' - x) 1| ^ 2 ≤ (r / 2) ^ 2 := by
              nlinarith [abs_nonneg ((x' - x) 1)]
            nlinarith [norm_nonneg (x' - x)]
          have hx'_pyr : x' ∈ polyCellSet (pyrBotCell H) := hBall_r hx'_ball
          have hv'_mem := (hPyrBelowHalfIff H x' (le_of_lt hx0_gt) hx12_lt).mp hx'_pyr
          change b₀ + lam⁻¹ • ((x' 0, x' 1) - b₀) ∈ Q H at hv'_mem
          have hx'_rec : b₀ + lam⁻¹ • ((x' 0, x' 1) - b₀) = v' := by
            dsimp only [x']
            rw [hMk0, hMk1]
            ext <;> dsimp <;>
              rw [add_sub_cancel_left, inv_mul_cancel_left₀ hlam_ne] <;> ring
          rwa [hx'_rec] at hv'_mem
        have hv_intCM : v ∈ interior C_M := interior_mono hQ_sub hv_intQ
        have hμ_v_lt : μ v < 1 := (hInt_iff v).mp hv_intCM
        have hx_rec : b₀ + lam • (v - b₀) = (x 0, x 1) := by
          ext <;> dsimp [v] <;>
            rw [add_sub_cancel_left, mul_inv_cancel_left₀ hlam_ne] <;> ring
        have hμ_lt : μ (x 0, x 1) < 1 - 2 * x 2 := by
          rw [← hx_rec, hHomog lam v (le_of_lt hlam_pos)]
          calc lam * μ v < lam * 1 := mul_lt_mul_of_pos_left hμ_v_lt hlam_pos
            _ = 1 - 2 * x 2 := mul_one lam
        exact ⟨hx0_gt, hx12_lt, hv_intQ, hμ_lt⟩
      · let d_apex : ℝ × ℝ := b₀ - L_H b₀ - c_H
        let L_pyr : R3 →ₗ[ℝ] R3 := {
          toFun := fun p =>
            let lp := L_H (p 0, p 1)
            BraidClosure.mkR3 (lp.1 + 2 * p 2 * d_apex.1) (lp.2 + 2 * p 2 * d_apex.2) (p 2)
          map_add' := fun p q => by
            have hLp : L_H ((p + q) 0, (p + q) 1) = L_H (p 0, p 1) + L_H (q 0, q 1) := by
              rw [← map_add]; rfl
            apply hR3_ext
            · change (L_H ((p + q) 0, (p + q) 1)).1 + 2 * (p + q) 2 * d_apex.1 =
                ((L_H (p 0, p 1)).1 + 2 * p 2 * d_apex.1) +
                  ((L_H (q 0, q 1)).1 + 2 * q 2 * d_apex.1)
              rw [hLp, hAddApp p q 2]; dsimp; ring
            · change (L_H ((p + q) 0, (p + q) 1)).2 + 2 * (p + q) 2 * d_apex.2 =
                ((L_H (p 0, p 1)).2 + 2 * p 2 * d_apex.2) +
                  ((L_H (q 0, q 1)).2 + 2 * q 2 * d_apex.2)
              rw [hLp, hAddApp p q 2]; dsimp; ring
            · rfl
          map_smul' := fun r p => by
            have hLp : L_H ((r • p) 0, (r • p) 1) = r • L_H (p 0, p 1) := by
              rw [← map_smul]; rfl
            apply hR3_ext
            · change (L_H ((r • p) 0, (r • p) 1)).1 + 2 * (r • p) 2 * d_apex.1 =
                r * ((L_H (p 0, p 1)).1 + 2 * p 2 * d_apex.1)
              rw [hLp, hSmulApp r p 2]; dsimp; ring
            · change (L_H ((r • p) 0, (r • p) 1)).2 + 2 * (r • p) 2 * d_apex.2 =
                r * ((L_H (p 0, p 1)).2 + 2 * p 2 * d_apex.2)
              rw [hLp, hSmulApp r p 2]; dsimp; ring
            · rfl
        }
        let A_pyr : R3 →ᵃ[ℝ] R3 :=
          L_pyr.toAffineMap + AffineMap.const ℝ R3 (BraidClosure.mkR3 c_H.1 c_H.2 0)
        refine ⟨A_pyr, ?_⟩
        intro x hx
        have hBounds := (hPyrMemIff H x).mp hx
        rcases lt_or_eq_of_le hBounds.2.1 with hx_lt | hx_eq
        · let lam : ℝ := 1 - 2 * x 2
          have hlam_pos : 0 < lam := by dsimp [lam]; linarith
          have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
          let u : ℝ × ℝ := (x 0, x 1)
          let v : ℝ × ℝ := b₀ + lam⁻¹ • (u - b₀)
          have hv_Q : v ∈ Q H := (hPyrBelowHalfIff H x hBounds.1 hx_lt).mp hx
          have hx_rec : b₀ + lam • (v - b₀) = u := by
            ext <;> dsimp [v] <;>
              rw [add_sub_cancel_left, mul_inv_cancel_left₀ hlam_ne] <;> ring
          have hμ_le : μ u ≤ 1 - 2 * x 2 := by
            rw [← hx_rec, hHomog lam v (le_of_lt hlam_pos)]
            have hμ_v : μ v ≤ 1 := (hCM_iff v).mp (hQ_sub hv_Q)
            calc lam * μ v ≤ lam * 1 := mul_le_mul_of_nonneg_left hμ_v (le_of_lt hlam_pos)
              _ = 1 - 2 * x 2 := mul_one lam
          have hgv : g v = L_H b₀ + lam⁻¹ • (L_H u - L_H b₀) + c_H := by
            rw [hAff_H v hv_Q]
            dsimp [v]
            rw [map_add, map_smul, map_sub]
          have hCond : 0 ≤ x 2 ∧ x 2 < 1 / 2 ∧ μ (x 0, x 1) ≤ 1 - 2 * x 2 :=
            ⟨hBounds.1, hx_lt, hμ_le⟩
          dsimp only [coneParabMap]
          rw [ite_eq_left hCond]
          change BraidClosure.mkR3 (b₀ + lam • (g v - b₀)).1 (b₀ + lam • (g v - b₀)).2 (x 2) =
            L_pyr x + BraidClosure.mkR3 c_H.1 c_H.2 0
          rw [hgv]
          apply hR3_ext
          · change b₀.1 + lam * (((L_H b₀).1 + lam⁻¹ * ((L_H u).1 - (L_H b₀).1) + c_H.1) - b₀.1) =
              ((L_H u).1 + 2 * x 2 * (b₀.1 - (L_H b₀).1 - c_H.1)) + c_H.1
            have hcancel : lam * (((L_H b₀).1 + lam⁻¹ * ((L_H u).1 - (L_H b₀).1) + c_H.1) - b₀.1) =
                ((L_H u).1 - (L_H b₀).1) + lam * ((L_H b₀).1 + c_H.1 - b₀.1) := by
              have hsplit : ((L_H b₀).1 + lam⁻¹ * ((L_H u).1 - (L_H b₀).1) + c_H.1) - b₀.1 =
                  lam⁻¹ * ((L_H u).1 - (L_H b₀).1) + ((L_H b₀).1 + c_H.1 - b₀.1) := by ring
              rw [hsplit, mul_add, mul_inv_cancel_left₀ hlam_ne]
            rw [hcancel]; dsimp [lam]; ring
          · change b₀.2 + lam * (((L_H b₀).2 + lam⁻¹ * ((L_H u).2 - (L_H b₀).2) + c_H.2) - b₀.2) =
              ((L_H u).2 + 2 * x 2 * (b₀.2 - (L_H b₀).2 - c_H.2)) + c_H.2
            have hcancel : lam * (((L_H b₀).2 + lam⁻¹ * ((L_H u).2 - (L_H b₀).2) + c_H.2) - b₀.2) =
                ((L_H u).2 - (L_H b₀).2) + lam * ((L_H b₀).2 + c_H.2 - b₀.2) := by
              have hsplit : ((L_H b₀).2 + lam⁻¹ * ((L_H u).2 - (L_H b₀).2) + c_H.2) - b₀.2 =
                  lam⁻¹ * ((L_H u).2 - (L_H b₀).2) + ((L_H b₀).2 + c_H.2 - b₀.2) := by ring
              rw [hsplit, mul_add, mul_inv_cancel_left₀ hlam_ne]
            rw [hcancel]; dsimp [lam]; ring
          · change x 2 = x 2 + 0; ring
        · have hx_apex := hPyrApexCollapse H hH x hx hx_eq
          rw [hx_apex]
          have hNotCond : ¬ (0 ≤ (BraidClosure.mkR3 b₀.1 b₀.2 (1 / 2)) 2 ∧
              (BraidClosure.mkR3 b₀.1 b₀.2 (1 / 2)) 2 < 1 / 2 ∧
              μ ((BraidClosure.mkR3 b₀.1 b₀.2 (1 / 2)) 0,
                 (BraidClosure.mkR3 b₀.1 b₀.2 (1 / 2)) 1) ≤
                1 - 2 * (BraidClosure.mkR3 b₀.1 b₀.2 (1 / 2)) 2) := by
            rw [hMk2]; norm_num
          dsimp only [coneParabMap]
          rw [ite_eq_right hNotCond]
          change BraidClosure.mkR3 b₀.1 b₀.2 (1 / 2) =
            L_pyr (BraidClosure.mkR3 b₀.1 b₀.2 (1 / 2)) + BraidClosure.mkR3 c_H.1 c_H.2 0
          apply hR3_ext
          · change b₀.1 = ((L_H b₀).1 + 2 * (1 / 2) * (b₀.1 - (L_H b₀).1 - c_H.1)) + c_H.1; ring
          · change b₀.2 = ((L_H b₀).2 + 2 * (1 / 2) * (b₀.2 - (L_H b₀).2 - c_H.2)) + c_H.2; ring
          · change (1 / 2 : ℝ) = 1 / 2 + 0; ring

    have hSectorNormalsNe : ∀ i : Fin M,
        let va := ray i.val
        let vb := ray ((i.val + 1) % M)
        let n := edgeNormal i.val
        let d := edgeSlack i.val
        BraidClosure.mkR3 va.2 (-va.1) 0 ≠ 0 ∧
        BraidClosure.mkR3 (-vb.2) vb.1 0 ≠ 0 ∧
        BraidClosure.mkR3 n.1 n.2 0 ≠ 0 ∧
        BraidClosure.mkR3 0 0 (-1) ≠ 0 ∧
        BraidClosure.mkR3 0 0 1 ≠ 0 ∧
        BraidClosure.mkR3 (-n.1) (-n.2) (-2 * d) ≠ 0 := by
      intro i
      have hd_pos : 0 < edgeSlack i.val := hSlackPos i
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h0
        have h1 : (ray i.val).2 = 0 := congrArg (fun z : R3 => z 0) h0
        have h2 : -(ray i.val).1 = 0 := congrArg (fun z : R3 => z 1) h0
        have h1' : (ray i.val).1 = 0 := by linarith
        have hd0 : edgeSlack i.val = 0 := by
          dsimp [edgeSlack, det2D]; rw [h1, h1']; ring
        linarith
      · intro h0
        have h1 : -(ray ((i.val + 1) % M)).2 = 0 := congrArg (fun z : R3 => z 0) h0
        have h2 : (ray ((i.val + 1) % M)).1 = 0 := congrArg (fun z : R3 => z 1) h0
        have h1' : (ray ((i.val + 1) % M)).2 = 0 := by linarith
        have hd0 : edgeSlack i.val = 0 := by
          dsimp [edgeSlack, det2D]; rw [h2, h1']; ring
        linarith
      · intro h0
        have h1 : (edgeNormal i.val).1 = 0 := congrArg (fun z : R3 => z 0) h0
        have h2 : (edgeNormal i.val).2 = 0 := congrArg (fun z : R3 => z 1) h0
        have hd_eq : (edgeNormal i.val).1 * (ray i.val).1 +
            (edgeNormal i.val).2 * (ray i.val).2 = edgeSlack i.val := by
          dsimp [edgeNormal, edgeSlack, ray, det2D]; ring
        rw [h1, h2] at hd_eq
        linarith
      · intro h0
        have : (BraidClosure.mkR3 0 0 (-1)) 2 = 0 := congrArg (fun z : R3 => z 2) h0
        norm_num [hMk2] at this
      · intro h0
        have : (BraidClosure.mkR3 0 0 1) 2 = 0 := congrArg (fun z : R3 => z 2) h0
        norm_num [hMk2] at this
      · intro h0
        have : -2 * edgeSlack i.val = 0 := congrArg (fun z : R3 => z 2) h0
        linarith

    have hLatProps : ∀ i : Fin M,
        (interior (polyCellSet (latWedgeCell i))).Nonempty ∧
        polyCellSet (latWedgeCell i) ⊆ P_M ∧
        (∀ x ∈ interior (polyCellSet (latWedgeCell i)),
          0 < x 2 ∧ x 2 < 1 / 2 ∧
          0 < det2D (ray i.val) ((x 0, x 1) - b₀) ∧
          det2D (ray ((i.val + 1) % M)) ((x 0, x 1) - b₀) < 0 ∧
          1 - 2 * x 2 < μ (x 0, x 1)) ∧
        Set.EqOn (coneParabMap g) (AffineMap.id ℝ R3) (polyCellSet (latWedgeCell i)) := by
      intro i
      let va := ray i.val
      let vb := ray ((i.val + 1) % M)
      let n := edgeNormal i.val
      let d := edgeSlack i.val
      have hd_pos : 0 < d := hSlackPos i
      obtain ⟨hne1, hne2, hne3, hne4, hne5, hne6⟩ := hSectorNormalsNe i
      refine ⟨?_, ?_, ?_, ?_⟩
      · let x_w : R3 :=
          BraidClosure.mkR3 (b₀.1 + (3 / 8) * va.1 + (3 / 8) * vb.1)
            (b₀.2 + (3 / 8) * va.2 + (3 / 8) * vb.2) (1 / 4)
        have hStrict6 :
            inner ℝ (BraidClosure.mkR3 va.2 (-va.1) 0) x_w < va.2 * b₀.1 - va.1 * b₀.2 ∧
            inner ℝ (BraidClosure.mkR3 (-vb.2) vb.1 0) x_w < -vb.2 * b₀.1 + vb.1 * b₀.2 ∧
            inner ℝ (BraidClosure.mkR3 n.1 n.2 0) x_w < d + n.1 * b₀.1 + n.2 * b₀.2 ∧
            inner ℝ (BraidClosure.mkR3 0 0 (-1)) x_w < 0 ∧
            inner ℝ (BraidClosure.mkR3 0 0 1) x_w < 1 / 2 ∧
            inner ℝ (BraidClosure.mkR3 (-n.1) (-n.2) (-2 * d)) x_w <
              -d - n.1 * b₀.1 - n.2 * b₀.2 := by
          simp only [hInnerFlip3, x_w, hMk0, hMk1, hMk2]
          refine ⟨?_, ?_, ?_, by norm_num, by norm_num, ?_⟩
          · have hId : va.2 * (b₀.1 + 3 / 8 * va.1 + 3 / 8 * vb.1) +
                -va.1 * (b₀.2 + 3 / 8 * va.2 + 3 / 8 * vb.2) + 0 * (1 / 4) -
                (va.2 * b₀.1 - va.1 * b₀.2) = -(3 / 8) * d := by
              dsimp [d, va, vb, edgeSlack, det2D]; ring
            linarith
          · have hId : -vb.2 * (b₀.1 + 3 / 8 * va.1 + 3 / 8 * vb.1) +
                vb.1 * (b₀.2 + 3 / 8 * va.2 + 3 / 8 * vb.2) + 0 * (1 / 4) -
                (-vb.2 * b₀.1 + vb.1 * b₀.2) = -(3 / 8) * d := by
              dsimp [d, va, vb, edgeSlack, det2D]; ring
            linarith
          · have hId : n.1 * (b₀.1 + 3 / 8 * va.1 + 3 / 8 * vb.1) +
                n.2 * (b₀.2 + 3 / 8 * va.2 + 3 / 8 * vb.2) + 0 * (1 / 4) -
                (d + n.1 * b₀.1 + n.2 * b₀.2) = -(1 / 4) * d := by
              dsimp [d, n, va, vb, edgeNormal, edgeSlack, ray, det2D]; ring
            linarith
          · have hId : -n.1 * (b₀.1 + 3 / 8 * va.1 + 3 / 8 * vb.1) +
                -n.2 * (b₀.2 + 3 / 8 * va.2 + 3 / 8 * vb.2) + (-2 * d) * (1 / 4) -
                (-d - n.1 * b₀.1 - n.2 * b₀.2) = -(1 / 4) * d := by
              dsimp [d, n, va, vb, edgeNormal, edgeSlack, ray, det2D]; ring
            linarith
        refine ⟨x_w, hStrictToInt (latWedgeCell i) x_w ?_ ?_⟩
        · intro q hq
          simp only [latWedgeCell, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
          · exact le_of_lt hStrict6.1
          · exact le_of_lt hStrict6.2.1
          · exact le_of_lt hStrict6.2.2.1
          · exact le_of_lt hStrict6.2.2.2.1
          · exact le_of_lt hStrict6.2.2.2.2.1
          · exact le_of_lt hStrict6.2.2.2.2.2
        · intro q hq _
          simp only [latWedgeCell, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hStrict6.1
          · exact hStrict6.2.1
          · exact hStrict6.2.2.1
          · exact hStrict6.2.2.2.1
          · exact hStrict6.2.2.2.2.1
          · exact hStrict6.2.2.2.2.2
      · intro x hx
        have h1 : 0 ≤ det2D va ((x 0, x 1) - b₀) := by
          have h := hx (BraidClosure.mkR3 va.2 (-va.1) 0, va.2 * b₀.1 - va.1 * b₀.2)
            (by simp [latWedgeCell, va])
          rw [hInnerFlip3] at h; dsimp [det2D]; linarith
        have h2 : det2D vb ((x 0, x 1) - b₀) ≤ 0 := by
          have h := hx (BraidClosure.mkR3 (-vb.2) vb.1 0, -vb.2 * b₀.1 + vb.1 * b₀.2)
            (by simp [latWedgeCell, vb])
          rw [hInnerFlip3] at h; dsimp [det2D]; linarith
        have h3 : n.1 * (x 0 - b₀.1) + n.2 * (x 1 - b₀.2) ≤ d := by
          have h := hx (BraidClosure.mkR3 n.1 n.2 0, d + n.1 * b₀.1 + n.2 * b₀.2)
            (by simp [latWedgeCell, n, d])
          rw [hInnerFlip3] at h; linarith
        have h4 : 0 ≤ x 2 := by
          have h := hx (BraidClosure.mkR3 0 0 (-1), 0) (by simp [latWedgeCell])
          rw [hInnerFlip3] at h; linarith
        have h5 : x 2 ≤ 1 / 2 := by
          have h := hx (BraidClosure.mkR3 0 0 1, 1 / 2) (by simp [latWedgeCell])
          rw [hInnerFlip3] at h; linarith
        obtain ⟨hμ_eq, _⟩ := hSecGauge i (x 0, x 1) h1 h2
        have hμ_le1 : μ (x 0, x 1) ≤ 1 := by
          rw [hμ_eq]
          exact (div_le_one hd_pos).mpr h3
        exact ⟨(hCM_iff _).mpr hμ_le1, ⟨h4, by linarith⟩⟩
      · intro x hx_int
        have h1 : 0 < det2D va ((x 0, x 1) - b₀) := by
          have h := hStrictInt (latWedgeCell i) x hx_int
            (BraidClosure.mkR3 va.2 (-va.1) 0, va.2 * b₀.1 - va.1 * b₀.2)
            (by simp [latWedgeCell, va]) hne1
          rw [hInnerFlip3] at h; dsimp [det2D]; linarith
        have h2 : det2D vb ((x 0, x 1) - b₀) < 0 := by
          have h := hStrictInt (latWedgeCell i) x hx_int
            (BraidClosure.mkR3 (-vb.2) vb.1 0, -vb.2 * b₀.1 + vb.1 * b₀.2)
            (by simp [latWedgeCell, vb]) hne2
          rw [hInnerFlip3] at h; dsimp [det2D]; linarith
        have h4 : 0 < x 2 := by
          have h := hStrictInt (latWedgeCell i) x hx_int
            (BraidClosure.mkR3 0 0 (-1), 0) (by simp [latWedgeCell]) hne4
          rw [hInnerFlip3] at h; linarith
        have h5 : x 2 < 1 / 2 := by
          have h := hStrictInt (latWedgeCell i) x hx_int
            (BraidClosure.mkR3 0 0 1, 1 / 2) (by simp [latWedgeCell]) hne5
          rw [hInnerFlip3] at h; linarith
        have h6 : (1 - 2 * x 2) * d < n.1 * (x 0 - b₀.1) + n.2 * (x 1 - b₀.2) := by
          have h := hStrictInt (latWedgeCell i) x hx_int
            (BraidClosure.mkR3 (-n.1) (-n.2) (-2 * d), -d - n.1 * b₀.1 - n.2 * b₀.2)
            (by simp [latWedgeCell, n, d]) hne6
          rw [hInnerFlip3] at h; linarith
        obtain ⟨hμ_eq, _⟩ := hSecGauge i (x 0, x 1) (le_of_lt h1) (le_of_lt h2)
        have hμ_gt : 1 - 2 * x 2 < μ (x 0, x 1) := by
          rw [hμ_eq]
          exact (lt_div_iff₀ hd_pos).mpr h6
        exact ⟨h4, h5, h1, h2, hμ_gt⟩
      · intro x hx
        have h1 : 0 ≤ det2D va ((x 0, x 1) - b₀) := by
          have h := hx (BraidClosure.mkR3 va.2 (-va.1) 0, va.2 * b₀.1 - va.1 * b₀.2)
            (by simp [latWedgeCell, va])
          rw [hInnerFlip3] at h; dsimp [det2D]; linarith
        have h2 : det2D vb ((x 0, x 1) - b₀) ≤ 0 := by
          have h := hx (BraidClosure.mkR3 (-vb.2) vb.1 0, -vb.2 * b₀.1 + vb.1 * b₀.2)
            (by simp [latWedgeCell, vb])
          rw [hInnerFlip3] at h; dsimp [det2D]; linarith
        have h6 : (1 - 2 * x 2) * d ≤ n.1 * (x 0 - b₀.1) + n.2 * (x 1 - b₀.2) := by
          have h := hx (BraidClosure.mkR3 (-n.1) (-n.2) (-2 * d), -d - n.1 * b₀.1 - n.2 * b₀.2)
            (by simp [latWedgeCell, n, d])
          rw [hInnerFlip3] at h; linarith
        obtain ⟨hμ_eq, _⟩ := hSecGauge i (x 0, x 1) h1 h2
        have hμ_ge : 1 - 2 * x 2 ≤ μ (x 0, x 1) := by
          rw [hμ_eq]
          exact (le_div_iff₀ hd_pos).mpr h6
        dsimp only [coneParabMap, AffineMap.id_apply]
        by_cases hCond : 0 ≤ x 2 ∧ x 2 < 1 / 2 ∧ μ (x 0, x 1) ≤ 1 - 2 * x 2
        · rw [ite_eq_left hCond]
          let lam : ℝ := 1 - 2 * x 2
          have hlam_pos : 0 < lam := by dsimp [lam]; linarith [hCond.2.1]
          have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
          have hμ_exact : μ (x 0, x 1) = lam := le_antisymm hCond.2.2 hμ_ge
          let v : ℝ × ℝ := b₀ + lam⁻¹ • ((x 0, x 1) - b₀)
          have hx_rec : b₀ + lam • (v - b₀) = (x 0, x 1) := by
            ext <;> dsimp [v] <;>
              rw [add_sub_cancel_left, mul_inv_cancel_left₀ hlam_ne] <;> ring
          have hμ_v : μ v = 1 := by
            have hh := hHomog lam v (le_of_lt hlam_pos)
            rw [hx_rec, hμ_exact] at hh
            exact mul_left_cancel₀ hlam_ne (hh.symm.trans (mul_one lam).symm)
          have hv_edge : v ∈ polyEdgeSet2D (parabolaPoly M) := (hEdge_iff v).mpr hμ_v
          change BraidClosure.mkR3 (b₀ + lam • (g v - b₀)).1 (b₀ + lam • (g v - b₀)).2 (x 2) = x
          rw [hFix_g v hv_edge, hx_rec]
          exact hMkEta x
        · exact ite_eq_right hCond

    have hTopProps : ∀ i : Fin M,
        (interior (polyCellSet (topFanCell i))).Nonempty ∧
        polyCellSet (topFanCell i) ⊆ P_M ∧
        (∀ x ∈ interior (polyCellSet (topFanCell i)),
          1 / 2 < x 2 ∧ x 2 < 1 ∧
          0 < det2D (ray i.val) ((x 0, x 1) - b₀) ∧
          det2D (ray ((i.val + 1) % M)) ((x 0, x 1) - b₀) < 0) ∧
        Set.EqOn (coneParabMap g) (AffineMap.id ℝ R3) (polyCellSet (topFanCell i)) := by
      intro i
      let va := ray i.val
      let vb := ray ((i.val + 1) % M)
      let n := edgeNormal i.val
      let d := edgeSlack i.val
      have hd_pos : 0 < d := hSlackPos i
      obtain ⟨hne1, hne2, _hne3, hne4, hne5, _⟩ := hSectorNormalsNe i
      refine ⟨?_, ?_, ?_, ?_⟩
      · let x_w : R3 :=
          BraidClosure.mkR3 (b₀.1 + (1 / 3) * va.1 + (1 / 3) * vb.1)
            (b₀.2 + (1 / 3) * va.2 + (1 / 3) * vb.2) (3 / 4)
        have hStrict5 :
            inner ℝ (BraidClosure.mkR3 va.2 (-va.1) 0) x_w < va.2 * b₀.1 - va.1 * b₀.2 ∧
            inner ℝ (BraidClosure.mkR3 (-vb.2) vb.1 0) x_w < -vb.2 * b₀.1 + vb.1 * b₀.2 ∧
            inner ℝ (BraidClosure.mkR3 n.1 n.2 0) x_w < d + n.1 * b₀.1 + n.2 * b₀.2 ∧
            inner ℝ (BraidClosure.mkR3 0 0 (-1)) x_w < -(1 / 2) ∧
            inner ℝ (BraidClosure.mkR3 0 0 1) x_w < 1 := by
          simp only [hInnerFlip3, x_w, hMk0, hMk1, hMk2]
          refine ⟨?_, ?_, ?_, by norm_num, by norm_num⟩
          · have hId : va.2 * (b₀.1 + 1 / 3 * va.1 + 1 / 3 * vb.1) +
                -va.1 * (b₀.2 + 1 / 3 * va.2 + 1 / 3 * vb.2) + 0 * (3 / 4) -
                (va.2 * b₀.1 - va.1 * b₀.2) = -(1 / 3) * d := by
              dsimp [d, va, vb, edgeSlack, det2D]; ring
            linarith
          · have hId : -vb.2 * (b₀.1 + 1 / 3 * va.1 + 1 / 3 * vb.1) +
                vb.1 * (b₀.2 + 1 / 3 * va.2 + 1 / 3 * vb.2) + 0 * (3 / 4) -
                (-vb.2 * b₀.1 + vb.1 * b₀.2) = -(1 / 3) * d := by
              dsimp [d, va, vb, edgeSlack, det2D]; ring
            linarith
          · have hId : n.1 * (b₀.1 + 1 / 3 * va.1 + 1 / 3 * vb.1) +
                n.2 * (b₀.2 + 1 / 3 * va.2 + 1 / 3 * vb.2) + 0 * (3 / 4) -
                (d + n.1 * b₀.1 + n.2 * b₀.2) = -(1 / 3) * d := by
              dsimp [d, n, va, vb, edgeNormal, edgeSlack, ray, det2D]; ring
            linarith
        refine ⟨x_w, hStrictToInt (topFanCell i) x_w ?_ ?_⟩
        · intro q hq
          simp only [topFanCell, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl
          · exact le_of_lt hStrict5.1
          · exact le_of_lt hStrict5.2.1
          · exact le_of_lt hStrict5.2.2.1
          · exact le_of_lt hStrict5.2.2.2.1
          · exact le_of_lt hStrict5.2.2.2.2
        · intro q hq _
          simp only [topFanCell, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl
          · exact hStrict5.1
          · exact hStrict5.2.1
          · exact hStrict5.2.2.1
          · exact hStrict5.2.2.2.1
          · exact hStrict5.2.2.2.2
      · intro x hx
        have h1 : 0 ≤ det2D va ((x 0, x 1) - b₀) := by
          have h := hx (BraidClosure.mkR3 va.2 (-va.1) 0, va.2 * b₀.1 - va.1 * b₀.2)
            (by simp [topFanCell, va])
          rw [hInnerFlip3] at h; dsimp [det2D]; linarith
        have h2 : det2D vb ((x 0, x 1) - b₀) ≤ 0 := by
          have h := hx (BraidClosure.mkR3 (-vb.2) vb.1 0, -vb.2 * b₀.1 + vb.1 * b₀.2)
            (by simp [topFanCell, vb])
          rw [hInnerFlip3] at h; dsimp [det2D]; linarith
        have h3 : n.1 * (x 0 - b₀.1) + n.2 * (x 1 - b₀.2) ≤ d := by
          have h := hx (BraidClosure.mkR3 n.1 n.2 0, d + n.1 * b₀.1 + n.2 * b₀.2)
            (by simp [topFanCell, n, d])
          rw [hInnerFlip3] at h; linarith
        have h4 : 1 / 2 ≤ x 2 := by
          have h := hx (BraidClosure.mkR3 0 0 (-1), -(1 / 2)) (by simp [topFanCell])
          rw [hInnerFlip3] at h; linarith
        have h5 : x 2 ≤ 1 := by
          have h := hx (BraidClosure.mkR3 0 0 1, 1) (by simp [topFanCell])
          rw [hInnerFlip3] at h; linarith
        obtain ⟨hμ_eq, _⟩ := hSecGauge i (x 0, x 1) h1 h2
        have hμ_le1 : μ (x 0, x 1) ≤ 1 := by
          rw [hμ_eq]
          exact (div_le_one hd_pos).mpr h3
        exact ⟨(hCM_iff _).mpr hμ_le1, ⟨by linarith, h5⟩⟩
      · intro x hx_int
        have h1 : 0 < det2D va ((x 0, x 1) - b₀) := by
          have h := hStrictInt (topFanCell i) x hx_int
            (BraidClosure.mkR3 va.2 (-va.1) 0, va.2 * b₀.1 - va.1 * b₀.2)
            (by simp [topFanCell, va]) hne1
          rw [hInnerFlip3] at h; dsimp [det2D]; linarith
        have h2 : det2D vb ((x 0, x 1) - b₀) < 0 := by
          have h := hStrictInt (topFanCell i) x hx_int
            (BraidClosure.mkR3 (-vb.2) vb.1 0, -vb.2 * b₀.1 + vb.1 * b₀.2)
            (by simp [topFanCell, vb]) hne2
          rw [hInnerFlip3] at h; dsimp [det2D]; linarith
        have h4 : 1 / 2 < x 2 := by
          have h := hStrictInt (topFanCell i) x hx_int
            (BraidClosure.mkR3 0 0 (-1), -(1 / 2)) (by simp [topFanCell]) hne4
          rw [hInnerFlip3] at h; linarith
        have h5 : x 2 < 1 := by
          have h := hStrictInt (topFanCell i) x hx_int
            (BraidClosure.mkR3 0 0 1, 1) (by simp [topFanCell]) hne5
          rw [hInnerFlip3] at h; linarith
        exact ⟨h4, h5, h1, h2⟩
      · intro x hx
        have h4 : 1 / 2 ≤ x 2 := by
          have h := hx (BraidClosure.mkR3 0 0 (-1), -(1 / 2)) (by simp [topFanCell])
          rw [hInnerFlip3] at h; linarith
        dsimp only [coneParabMap, AffineMap.id_apply]
        exact ite_eq_right (fun hc => by linarith [hc.2.1])

    have hDisjPyr : ∀ a b : Fin pyrCells.length, a ≠ b →
        Disjoint (interior (polyCellSet (pyrCells[a.val]'a.isLt)))
          (interior (polyCellSet (pyrCells[b.val]'b.isLt))) := by
      intro a b hab
      rw [Set.disjoint_left]
      intro x hxa hxb
      have ha_lt : a.val < sliceCells.length := by simpa [pyrCells] using a.isLt
      have hb_lt : b.val < sliceCells.length := by simpa [pyrCells] using b.isLt
      have hEqA : pyrCells[a.val]'a.isLt = pyrBotCell (sliceCells[a.val]'ha_lt) := by
        simp [pyrCells]
      have hEqB : pyrCells[b.val]'b.isLt = pyrBotCell (sliceCells[b.val]'hb_lt) := by
        simp [pyrCells]
      rw [hEqA] at hxa
      rw [hEqB] at hxb
      have hInA := ((hPyrProps _ (List.getElem_mem _)).2.2.1 x hxa).2.2.1
      have hInB := ((hPyrProps _ (List.getElem_mem _)).2.2.1 x hxb).2.2.1
      exact Set.disjoint_left.mp
        (hSliceDisj2D ⟨a.val, ha_lt⟩ ⟨b.val, hb_lt⟩
          (fun h => hab (Fin.ext (Fin.mk.inj h)))) hInA hInB

    have hDisjLat : ∀ a b : Fin latCells.length, a ≠ b →
        Disjoint (interior (polyCellSet (latCells[a.val]'a.isLt)))
          (interior (polyCellSet (latCells[b.val]'b.isLt))) := by
      intro a b hab
      rw [Set.disjoint_left]
      intro x hxa hxb
      have ha_M : a.val < M := by simpa [latCells] using a.isLt
      have hb_M : b.val < M := by simpa [latCells] using b.isLt
      have hEqA : latCells[a.val]'a.isLt = latWedgeCell ⟨a.val, ha_M⟩ := by
        simp [latCells]
      have hEqB : latCells[b.val]'b.isLt = latWedgeCell ⟨b.val, hb_M⟩ := by
        simp [latCells]
      rw [hEqA] at hxa
      rw [hEqB] at hxb
      have hInA := (hLatProps ⟨a.val, ha_M⟩).2.2.1 x hxa
      have hInB := (hLatProps ⟨b.val, hb_M⟩).2.2.1 x hxb
      exact hSecDisj ⟨a.val, ha_M⟩ ⟨b.val, hb_M⟩
        (fun h => hab (Fin.ext (Fin.mk.inj h))) (x 0, x 1)
        ⟨hInA.2.2.1, hInA.2.2.2.1, hInB.2.2.1, hInB.2.2.2.1⟩

    have hDisjTop : ∀ a b : Fin topCells.length, a ≠ b →
        Disjoint (interior (polyCellSet (topCells[a.val]'a.isLt)))
          (interior (polyCellSet (topCells[b.val]'b.isLt))) := by
      intro a b hab
      rw [Set.disjoint_left]
      intro x hxa hxb
      have ha_M : a.val < M := by simpa [topCells] using a.isLt
      have hb_M : b.val < M := by simpa [topCells] using b.isLt
      have hEqA : topCells[a.val]'a.isLt = topFanCell ⟨a.val, ha_M⟩ := by
        simp [topCells]
      have hEqB : topCells[b.val]'b.isLt = topFanCell ⟨b.val, hb_M⟩ := by
        simp [topCells]
      rw [hEqA] at hxa
      rw [hEqB] at hxb
      have hInA := (hTopProps ⟨a.val, ha_M⟩).2.2.1 x hxa
      have hInB := (hTopProps ⟨b.val, hb_M⟩).2.2.1 x hxb
      exact hSecDisj ⟨a.val, ha_M⟩ ⟨b.val, hb_M⟩
        (fun h => hab (Fin.ext (Fin.mk.inj h))) (x 0, x 1)
        ⟨hInA.2.2.1, hInA.2.2.2, hInB.2.2.1, hInB.2.2.2⟩

    have hDisjLatTop : ∀ C₁ ∈ latCells, ∀ C₂ ∈ topCells,
        Disjoint (interior (polyCellSet C₁)) (interior (polyCellSet C₂)) := by
      intro C₁ hC₁ C₂ hC₂
      rcases List.mem_map.mp hC₁ with ⟨i₁, _, rfl⟩
      rcases List.mem_map.mp hC₂ with ⟨i₂, _, rfl⟩
      rw [Set.disjoint_left]
      intro x hx1 hx2
      have hlt := ((hLatProps i₁).2.2.1 x hx1).2.1
      have hgt := ((hTopProps i₂).2.2.1 x hx2).1
      linarith

    have hDisjPyrRest : ∀ C₁ ∈ pyrCells, ∀ C₂ ∈ latCells ++ topCells,
        Disjoint (interior (polyCellSet C₁)) (interior (polyCellSet C₂)) := by
      intro C₁ hC₁ C₂ hC₂
      rcases List.mem_map.mp hC₁ with ⟨H, hH, rfl⟩
      rw [Set.disjoint_left]
      intro x hx1 hx2
      have hP := (hPyrProps H hH).2.2.1 x hx1
      rcases List.mem_append.mp hC₂ with hLat | hTop
      · rcases List.mem_map.mp hLat with ⟨i, _, rfl⟩
        have hL := (hLatProps i).2.2.1 x hx2
        linarith [hP.2.2.2, hL.2.2.2.2]
      · rcases List.mem_map.mp hTop with ⟨i, _, rfl⟩
        have hT := (hTopProps i).2.2.1 x hx2
        linarith [hP.2.1, hT.1]

    have hCoverPM : P_M = {x : R3 | ∃ C ∈ allCells, x ∈ polyCellSet C} := by
      ext x
      constructor
      · intro ⟨hx_CM, hx0, hx1⟩
        let u : ℝ × ℝ := (x 0, x 1)
        have hμ_le1 : μ u ≤ 1 := (hCM_iff u).mp hx_CM
        obtain ⟨i, hSecA, hSecB⟩ := hSecCover u
        obtain ⟨hμ_eq, _⟩ := hSecGauge i u hSecA hSecB
        have hd_pos : 0 < edgeSlack i.val := hSlackPos i
        have hgt_le1 : gaugeTerm i u ≤ 1 := hμ_eq ▸ hμ_le1
        have hEdgeLe : (edgeNormal i.val).1 * (x 0 - b₀.1) +
            (edgeNormal i.val).2 * (x 1 - b₀.2) ≤ edgeSlack i.val :=
          (div_le_one hd_pos).mp hgt_le1
        rcases le_or_gt (1 / 2 : ℝ) (x 2) with hx_ge_half | hx_lt_half
        · refine ⟨topFanCell i, List.mem_append_right _ (List.mem_append_right _
            (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)), ?_⟩
          intro q hq
          simp only [topFanCell, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl
          · rw [hInnerFlip3]; dsimp [det2D] at hSecA; linarith
          · rw [hInnerFlip3]; dsimp [det2D] at hSecB; linarith
          · rw [hInnerFlip3]; linarith
          · rw [hInnerFlip3]; linarith
          · rw [hInnerFlip3]; linarith
        · rcases le_or_gt (1 - 2 * x 2) (μ u) with hμ_ge | hμ_lt
          · refine ⟨latWedgeCell i, List.mem_append_right _ (List.mem_append_left _
              (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)), ?_⟩
            have hgt_ge : 1 - 2 * x 2 ≤ gaugeTerm i u := hμ_eq ▸ hμ_ge
            have hConeGe : (1 - 2 * x 2) * edgeSlack i.val ≤
                (edgeNormal i.val).1 * (x 0 - b₀.1) + (edgeNormal i.val).2 * (x 1 - b₀.2) :=
              (le_div_iff₀ hd_pos).mp hgt_ge
            intro q hq
            simp only [latWedgeCell, List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
            · rw [hInnerFlip3]; dsimp [det2D] at hSecA; linarith
            · rw [hInnerFlip3]; dsimp [det2D] at hSecB; linarith
            · rw [hInnerFlip3]; linarith
            · rw [hInnerFlip3]; linarith
            · rw [hInnerFlip3]; linarith
            · rw [hInnerFlip3]; linarith
          · let lam : ℝ := 1 - 2 * x 2
            have hlam_pos : 0 < lam := by dsimp [lam]; linarith
            let v : ℝ × ℝ := b₀ + lam⁻¹ • (u - b₀)
            have hx_rec : b₀ + lam • (v - b₀) = u := by
              ext <;> dsimp [v] <;>
                rw [add_sub_cancel_left, mul_inv_cancel_left₀ (ne_of_gt hlam_pos)] <;> ring
            have hv_CM : v ∈ C_M := by
              rw [hCM_iff]
              have hh := hHomog lam v (le_of_lt hlam_pos)
              rw [hx_rec] at hh
              have hlt1 : lam * μ v < lam * 1 := by rw [← hh, mul_one]; exact hμ_lt
              exact le_of_lt (lt_of_mul_lt_mul_left hlt1 (le_of_lt hlam_pos))
            have hv_Upos : v ∈ U_pos := hCM_eq_Upos ▸ hv_CM
            rcases hv_Upos with ⟨H, hH, hv_Q⟩
            refine ⟨pyrBotCell H, List.mem_append_left _ (List.mem_map.mpr ⟨H, hH, rfl⟩), ?_⟩
            exact (hPyrBelowHalfIff H x hx0 hx_lt_half).mpr hv_Q
      · rintro ⟨C, hC, hxC⟩
        rcases List.mem_append.mp hC with hPyr | hRest
        · rcases List.mem_map.mp hPyr with ⟨H, hH, rfl⟩
          exact (hPyrProps H hH).2.1 hxC
        · rcases List.mem_append.mp hRest with hLat | hTop
          · rcases List.mem_map.mp hLat with ⟨i, _, rfl⟩
            exact (hLatProps i).2.1 hxC
          · rcases List.mem_map.mp hTop with ⟨i, _, rfl⟩
            exact (hTopProps i).2.1 hxC

    have hAllAff : ∀ C ∈ allCells,
        ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn (coneParabMap g) A (polyCellSet C) := by
      intro C hC
      rcases List.mem_append.mp hC with hPyr | hRest
      · rcases List.mem_map.mp hPyr with ⟨H, hH, rfl⟩
        exact (hPyrProps H hH).2.2.2
      · rcases List.mem_append.mp hRest with hLat | hTop
        · rcases List.mem_map.mp hLat with ⟨i, _, rfl⟩
          exact ⟨AffineMap.id ℝ R3, (hLatProps i).2.2.2⟩
        · rcases List.mem_map.mp hTop with ⟨i, _, rfl⟩
          exact ⟨AffineMap.id ℝ R3, (hTopProps i).2.2.2⟩

    have hAllIntNe : ∀ C ∈ allCells, (interior (polyCellSet C)).Nonempty := by
      intro C hC
      rcases List.mem_append.mp hC with hPyr | hRest
      · rcases List.mem_map.mp hPyr with ⟨H, hH, rfl⟩
        exact (hPyrProps H hH).1
      · rcases List.mem_append.mp hRest with hLat | hTop
        · rcases List.mem_map.mp hLat with ⟨i, _, rfl⟩
          exact (hLatProps i).1
        · rcases List.mem_map.mp hTop with ⟨i, _, rfl⟩
          exact (hTopProps i).1

    have hContCone : ContinuousOn (coneParabMap g) P_M := by
      rw [hCoverPM]
      exact (hContUnionCells allCells (coneParabMap g) hAllAff).2

    exact ⟨hContCone, allCells,
      ⟨hAllIntNe,
        hAppendDisjCells hDisjPyr (hAppendDisjCells hDisjLat hDisjTop hDisjLatTop) hDisjPyrRest,
        hCoverPM⟩,
      hAllAff⟩

  have hMaps_ψ : Set.MapsTo ψ_hat C_M C_M := by
    intro u hu
    have hp₀ : BraidClosure.mkR3 u.1 u.2 0 ∈ P_M :=
      ⟨by simpa [hMk0, hMk1, Prod.mk.eta] using hu, ⟨le_rfl, zero_le_one⟩⟩
    have h := hPL.2.2.1 hp₀
    simpa [liftStrip2D, hMk0, hMk1, Prod.mk.eta] using h.1

  have hMaps_ψinv : Set.MapsTo ψ_hat_inv C_M C_M := by
    intro u hu
    have hp₀ : BraidClosure.mkR3 u.1 u.2 0 ∈ P_M :=
      ⟨by simpa [hMk0, hMk1, Prod.mk.eta] using hu, ⟨le_rfl, zero_le_one⟩⟩
    have h := hPL.2.2.2.1 hp₀
    simpa [liftStrip2D, hMk0, hMk1, Prod.mk.eta] using h.1

  have hLeft_ψ : ∀ u ∈ C_M, ψ_hat_inv (ψ_hat u) = u := by
    intro u hu
    have hp₀ : BraidClosure.mkR3 u.1 u.2 0 ∈ P_M :=
      ⟨by simpa [hMk0, hMk1, Prod.mk.eta] using hu, ⟨le_rfl, zero_le_one⟩⟩
    have h := hPL.2.2.2.2.1 _ hp₀
    simp only [liftStrip2D, hMk0, hMk1, hMk2, Prod.mk.eta] at h
    exact Prod.ext (congrArg (fun z : R3 => z 0) h) (congrArg (fun z : R3 => z 1) h)

  have hRight_ψ : ∀ u ∈ C_M, ψ_hat (ψ_hat_inv u) = u := by
    intro u hu
    have hp₀ : BraidClosure.mkR3 u.1 u.2 0 ∈ P_M :=
      ⟨by simpa [hMk0, hMk1, Prod.mk.eta] using hu, ⟨le_rfl, zero_le_one⟩⟩
    have h := hPL.2.2.2.2.2 _ hp₀
    simp only [liftStrip2D, hMk0, hMk1, hMk2, Prod.mk.eta] at h
    exact Prod.ext (congrArg (fun z : R3 => z 0) h) (congrArg (fun z : R3 => z 1) h)

  have hFix_ψinv : ∀ u ∈ polyEdgeSet2D (parabolaPoly M), ψ_hat_inv u = u := by
    intro u hu
    have hu_CM : u ∈ C_M := (hCM_iff u).mpr (le_of_eq ((hEdge_iff u).mp hu))
    calc ψ_hat_inv u = ψ_hat_inv (ψ_hat u) := by rw [hFix u hu]
      _ = u := hLeft_ψ u hu_CM

  have hConeAlg : ∀ (g g_inv : ℝ × ℝ → ℝ × ℝ),
      Set.MapsTo g C_M C_M →
      (∀ u ∈ polyEdgeSet2D (parabolaPoly M), g u = u) →
      (∀ v ∈ C_M, g_inv (g v) = v) →
      Set.MapsTo (coneParabMap g) P_M P_M ∧
      (∀ p ∈ P_M, (coneParabMap g p) 2 = p 2) ∧
      (∀ p ∈ P_M, coneParabMap g_inv (coneParabMap g p) = p) ∧
      (∀ p ∈ P_M, (p 0, p 1) ∈ polyEdgeSet2D (parabolaPoly M) → coneParabMap g p = p) ∧
      (∀ u ∈ C_M,
        coneParabMap g (BraidClosure.mkR3 u.1 u.2 0) =
          liftStrip2D g (BraidClosure.mkR3 u.1 u.2 0) ∧
        coneParabMap g (BraidClosure.mkR3 u.1 u.2 1) = BraidClosure.mkR3 u.1 u.2 1) := by
    intro g g_inv hMg hFg hInv
    have hLvl : ∀ p : R3, (coneParabMap g p) 2 = p 2 := by
      intro p
      dsimp only [coneParabMap]
      split_ifs <;> rfl
    have hMapsAndRound : ∀ p ∈ P_M,
        coneParabMap g p ∈ P_M ∧ coneParabMap g_inv (coneParabMap g p) = p := by
      intro p ⟨hp_CM, hp0, hp1⟩
      let u : ℝ × ℝ := (p 0, p 1)
      let s : ℝ := p 2
      by_cases hc : 0 ≤ s ∧ s < 1 / 2 ∧ μ u ≤ 1 - 2 * s
      · let lam : ℝ := 1 - 2 * s
        have hlam_pos : 0 < lam := by dsimp [lam]; linarith [hc.2.1]
        have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
        let v : ℝ × ℝ := b₀ + lam⁻¹ • (u - b₀)
        have hu_rec : b₀ + lam • (v - b₀) = u := by
          ext <;> dsimp [v] <;>
            rw [add_sub_cancel_left, mul_inv_cancel_left₀ hlam_ne] <;> ring
        have hv_CM : v ∈ C_M := by
          rw [hCM_iff]
          have hh := hHomog lam v (le_of_lt hlam_pos)
          rw [hu_rec] at hh
          have hle : lam * μ v ≤ lam * 1 := by rw [← hh, mul_one]; exact hc.2.2
          exact le_of_mul_le_mul_left hle hlam_pos
        have hgv_CM : g v ∈ C_M := hMg hv_CM
        have hμ_gv : μ (g v) ≤ 1 := (hCM_iff _).mp hgv_CM
        let w : ℝ × ℝ := b₀ + lam • (g v - b₀)
        have hμ_w_le : μ w ≤ 1 - 2 * s := by
          dsimp [w]
          rw [hHomog lam (g v) (le_of_lt hlam_pos)]
          calc lam * μ (g v) ≤ lam * 1 := mul_le_mul_of_nonneg_left hμ_gv (le_of_lt hlam_pos)
            _ = 1 - 2 * s := mul_one lam
        have hμ_w_1 : μ w ≤ 1 := by linarith [hc.1]
        have hgp_eq : coneParabMap g p = BraidClosure.mkR3 w.1 w.2 s := by
          dsimp only [coneParabMap]
          exact ite_eq_left hc
        rw [hgp_eq]
        have hgp_PM : BraidClosure.mkR3 w.1 w.2 s ∈ P_M :=
          ⟨(hCM_iff _).mpr (by simpa [hMk0, hMk1, Prod.mk.eta] using hμ_w_1), ⟨hp0, hp1⟩⟩
        have hc_out : 0 ≤ (BraidClosure.mkR3 w.1 w.2 s) 2 ∧
            (BraidClosure.mkR3 w.1 w.2 s) 2 < 1 / 2 ∧
            μ ((BraidClosure.mkR3 w.1 w.2 s) 0, (BraidClosure.mkR3 w.1 w.2 s) 1) ≤
              1 - 2 * (BraidClosure.mkR3 w.1 w.2 s) 2 := by
          rw [hMk0, hMk1, hMk2, Prod.mk.eta]
          exact ⟨hc.1, hc.2.1, hμ_w_le⟩
        refine ⟨hgp_PM, ?_⟩
        dsimp only [coneParabMap]
        rw [ite_eq_left hc_out]
        rw [hMk0, hMk1, hMk2, Prod.mk.eta]
        have hw_rec : b₀ + lam⁻¹ • (w - b₀) = g v := by
          ext <;> dsimp [w] <;>
            rw [add_sub_cancel_left, inv_mul_cancel_left₀ hlam_ne] <;> ring
        change BraidClosure.mkR3
          (b₀ + lam • (g_inv (b₀ + lam⁻¹ • (w - b₀)) - b₀)).1
          (b₀ + lam • (g_inv (b₀ + lam⁻¹ • (w - b₀)) - b₀)).2 s = p
        rw [hw_rec, hInv v hv_CM, hu_rec]
        exact hMkEta p
      · have hgp_eq : coneParabMap g p = p := by
          dsimp only [coneParabMap]; exact ite_eq_right hc
        have hginv_eq : coneParabMap g_inv p = p := by
          dsimp only [coneParabMap]; exact ite_eq_right hc
        rw [hgp_eq, hginv_eq]
        exact ⟨⟨hp_CM, hp0, hp1⟩, rfl⟩
    refine ⟨fun p hp => (hMapsAndRound p hp).1, fun p _ => hLvl p,
      fun p hp => (hMapsAndRound p hp).2, ?_, ?_⟩
    · intro p _ hp_edge
      have hμ1 : μ (p 0, p 1) = 1 := (hEdge_iff _).mp hp_edge
      dsimp only [coneParabMap]
      by_cases hc : 0 ≤ p 2 ∧ p 2 < 1 / 2 ∧ μ (p 0, p 1) ≤ 1 - 2 * p 2
      · rw [ite_eq_left hc]
        have hp2_0 : p 2 = 0 := by linarith [hc.1, hc.2.2, hμ1]
        rw [hp2_0]
        have h1_val : (1 : ℝ) - 2 * 0 = 1 := by ring
        rw [h1_val, inv_one, one_smul, one_smul]
        have hb_u : b₀ + ((p 0, p 1) - b₀) = (p 0, p 1) := by ext <;> dsimp <;> ring
        rw [hb_u, hFg _ hp_edge, hb_u, ← hp2_0]
        exact hMkEta p
      · exact ite_eq_right hc
    · intro u hu
      have hμ_le1 : μ u ≤ 1 := (hCM_iff u).mp hu
      refine ⟨?_, ?_⟩
      · have hc0 : 0 ≤ (BraidClosure.mkR3 u.1 u.2 0) 2 ∧
            (BraidClosure.mkR3 u.1 u.2 0) 2 < 1 / 2 ∧
            μ ((BraidClosure.mkR3 u.1 u.2 0) 0, (BraidClosure.mkR3 u.1 u.2 0) 1) ≤
              1 - 2 * (BraidClosure.mkR3 u.1 u.2 0) 2 := by
          rw [hMk0, hMk1, hMk2, Prod.mk.eta]
          exact ⟨le_rfl, by norm_num, by linarith⟩
        dsimp only [coneParabMap]
        rw [ite_eq_left hc0]
        rw [hMk0, hMk1, hMk2, Prod.mk.eta]
        have h1_val : (1 : ℝ) - 2 * 0 = 1 := by ring
        rw [h1_val, inv_one, one_smul, one_smul]
        have hb_u : b₀ + (u - b₀) = u := by ext <;> dsimp <;> ring
        have hb_gu : b₀ + (g u - b₀) = g u := by ext <;> dsimp <;> ring
        rw [hb_u, hb_gu]
        unfold liftStrip2D
        rw [hMk0, hMk1, hMk2, Prod.mk.eta]
      · have hc1 : ¬ (0 ≤ (BraidClosure.mkR3 u.1 u.2 1) 2 ∧
            (BraidClosure.mkR3 u.1 u.2 1) 2 < 1 / 2 ∧
            μ ((BraidClosure.mkR3 u.1 u.2 1) 0, (BraidClosure.mkR3 u.1 u.2 1) 1) ≤
              1 - 2 * (BraidClosure.mkR3 u.1 u.2 1) 2) := by
          rw [hMk2]; norm_num
        dsimp only [coneParabMap]
        exact ite_eq_right hc1

  let H_hat : R3 → R3 := coneParabMap ψ_hat
  let H_hat_inv : R3 → R3 := coneParabMap ψ_hat_inv

  have hPA_H : IsPiecewiseAffineMapOn P_M H_hat :=
    hConePA ψ_hat hPL.1 hMaps_ψ hFix
  have hPA_Hinv : IsPiecewiseAffineMapOn P_M H_hat_inv :=
    hConePA ψ_hat_inv hPL.2.1 hMaps_ψinv hFix_ψinv

  obtain ⟨hMaps_H, hLvl_H, hLeft_H, hFix_H, hLids_H⟩ :=
    hConeAlg ψ_hat ψ_hat_inv hMaps_ψ hFix hLeft_ψ
  obtain ⟨hMaps_Hinv, hLvl_Hinv, hRight_H, hFix_Hinv, _⟩ :=
    hConeAlg ψ_hat_inv ψ_hat hMaps_ψinv hFix_ψinv hRight_ψ

  exact ⟨H_hat, H_hat_inv,
    ⟨hPA_H, hPA_Hinv, hMaps_H, hMaps_Hinv, hLeft_H, hRight_H⟩,
    fun p hp => ⟨hLvl_H p hp, hLvl_Hinv p hp⟩,
    fun p hp hp_e => ⟨hFix_H p hp hp_e, hFix_Hinv p hp hp_e⟩,
    hLids_H⟩


theorem unit_box_polygon_complement_regular_closed : WindingEngineSpec →
    ∀ (a₀ : ℝ) (Q_loc : List (ℝ × ℝ)) (tris_loc : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      IsSimplePoly2D Q_loc →
      PolyTriangulationData Q_loc 1 tris_loc →
      (∀ q ∈ Q_loc, a₀ < q.1 ∧ q.1 < a₀ + 1 ∧ |q.2| < 3 / 16) →
      let D_loc : Set (ℝ × ℝ) := ⋃ t ∈ tris_loc, triHull2D t
      let X_loc : Set R3 := {p : R3 | (p 0, p 1) ∈ D_loc ∧ p 2 ∈ Set.Icc (0 : ℝ) 1}
      let W_ext : Set R3 :=
        {p : R3 | p ∈ stripSlab3 a₀ (a₀ + 1) ∧ (p 0, p 1) ∉ D_loc \ polyEdgeSet2D Q_loc}
      let cells_M : List PolyCell3 :=
        [boxPolyCell (BraidClosure.mkR3 a₀ (-(3 / 16)) 0) (BraidClosure.mkR3 (a₀ + 1) (3 / 16) 1)]
      (∀ q ∈ D_loc, a₀ < q.1 ∧ q.1 < a₀ + 1 ∧ |q.2| < 3 / 16) ∧
      IsCompact (stripSlab3 a₀ (a₀ + 1)) ∧
      IsPolyCellPartition (stripSlab3 a₀ (a₀ + 1)) cells_M ∧
      W_ext ⊆ closure (interior W_ext) ∧
      Disjoint (interior X_loc) (interior W_ext) :=
by
  classical
  intro hWind a₀ Q_loc tris_loc hSimp hTri_loc hBnds D_loc X_loc W_ext cells_M

  have hR3_ext : ∀ {x y : R3}, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x = y := by
    intro x y h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

  have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
  have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
  have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl
  have hMkEta : ∀ p : R3, BraidClosure.mkR3 (p 0) (p 1) (p 2) = p :=
    fun p => hR3_ext rfl rfl rfl

  have hCont_coord : ∀ i : Fin 3, Continuous (fun p : R3 => p i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hCont_mk : Continuous (fun q : (ℝ × ℝ) × ℝ => BraidClosure.mkR3 q.1.1 q.1.2 q.2) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [BraidClosure.mkR3]
    · exact continuous_fst.fst
    · exact continuous_fst.snd
    · exact continuous_snd

  let π₀₁ : R3 → ℝ × ℝ := fun p => (p 0, p 1)
  have hCont_π01 : Continuous π₀₁ := (hCont_coord 0).prodMk (hCont_coord 1)

  let B_open : Set (ℝ × ℝ) := {q : ℝ × ℝ | a₀ < q.1 ∧ q.1 < a₀ + 1 ∧ |q.2| < 3 / 16}
  have hOpen_Bopen : IsOpen B_open :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        (isOpen_lt continuous_snd.abs continuous_const))

  have hConvStrictLo : ∀ {α β c u v : ℝ},
      0 ≤ α → 0 ≤ β → α + β = 1 → c < u → c < v → c < α * u + β * v := by
    intro α β c u v hα hβ hαβ hu hv
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · have hβ1 : β = 1 := by linarith
      rw [hβ1]
      linarith
    · calc c = (α + β) * c := by rw [hαβ, one_mul]
        _ = α * c + β * c := by ring
        _ < α * u + β * v :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hu hα_pos)
              (mul_le_mul_of_nonneg_left (le_of_lt hv) hβ)

  have hConvStrictHi : ∀ {α β d u v : ℝ},
      0 ≤ α → 0 ≤ β → α + β = 1 → u < d → v < d → α * u + β * v < d := by
    intro α β d u v hα hβ hαβ hu hv
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · have hβ1 : β = 1 := by linarith
      rw [hβ1]
      linarith
    · calc α * u + β * v
          < α * d + β * d :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hu hα_pos)
              (mul_le_mul_of_nonneg_left (le_of_lt hv) hβ)
        _ = (α + β) * d := by ring
        _ = d := by rw [hαβ, one_mul]

  have hConv_Bopen : Convex ℝ B_open := by
    intro x hx y hy α β hα hβ hαβ
    rcases abs_lt.mp hx.2.2 with ⟨hx2_lo, hx2_hi⟩
    rcases abs_lt.mp hy.2.2 with ⟨hy2_lo, hy2_hi⟩
    change a₀ < α * x.1 + β * y.1 ∧ α * x.1 + β * y.1 < a₀ + 1 ∧ |α * x.2 + β * y.2| < 3 / 16
    exact ⟨hConvStrictLo hα hβ hαβ hx.1 hy.1,
      hConvStrictHi hα hβ hαβ hx.2.1 hy.2.1,
      abs_lt.mpr ⟨hConvStrictLo hα hβ hαβ hx2_lo hy2_lo,
        hConvStrictHi hα hβ hαβ hx2_hi hy2_hi⟩⟩

  have hD_bnds : ∀ q ∈ D_loc, a₀ < q.1 ∧ q.1 < a₀ + 1 ∧ |q.2| < 3 / 16 := by
    intro q hq
    simp only [D_loc, Set.mem_iUnion] at hq
    rcases hq with ⟨t, ht, hqt⟩
    obtain ⟨ht1, ht2, ht3, _⟩ := hTri_loc.2.1 t ht
    have hVerts : ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) ⊆ B_open := by
      rintro v (rfl | rfl | rfl)
      · exact hBnds t.1 ht1
      · exact hBnds t.2.1 ht2
      · exact hBnds t.2.2 ht3
    exact convexHull_min hVerts hConv_Bopen hqt

  have hClosed_slab : IsClosed (stripSlab3 a₀ (a₀ + 1)) := by
    unfold stripSlab3
    exact (isClosed_le continuous_const (hCont_coord 0)).inter
      ((isClosed_le (hCont_coord 0) continuous_const).inter
        ((isClosed_le (hCont_coord 1).abs continuous_const).inter
          ((isClosed_le continuous_const (hCont_coord 2)).inter
            (isClosed_le (hCont_coord 2) continuous_const))))

  have hComp_slab : IsCompact (stripSlab3 a₀ (a₀ + 1)) := by
    let R_slab : ℝ := |a₀| + 3
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) R_slab) hClosed_slab ?_
    intro p hp
    rw [Metric.mem_closedBall, dist_zero_right]
    rcases hp with ⟨hp0_lo, hp0_hi, hp1_abs, hp2_lo, hp2_hi⟩
    have hp0_abs : |p 0| ≤ |a₀| + 1 :=
      abs_le.mpr ⟨by linarith [neg_abs_le a₀], by linarith [le_abs_self a₀]⟩
    have hp1_le1 : |p 1| ≤ 1 := by linarith
    have hp2_abs : |p 2| ≤ 1 := abs_le.mpr ⟨by linarith, hp2_hi⟩
    have hsq0 : |p 0| ^ 2 ≤ (|a₀| + 1) ^ 2 := by nlinarith [abs_nonneg (p 0), abs_nonneg a₀]
    have hsq1 : |p 1| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (p 1)]
    have hsq2 : |p 2| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (p 2)]
    have hnorm_sq : ‖p‖ ^ 2 = ∑ i : Fin 3, ‖p.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) p
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖p.ofLp 0‖ ^ 2 = |p 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖p.ofLp 1‖ ^ 2 = |p 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖p.ofLp 2‖ ^ 2 = |p 2| ^ 2 := by simp [Real.norm_eq_abs]
    rw [h0', h1', h2'] at hnorm_sq
    dsimp only [R_slab]
    nlinarith [norm_nonneg p, abs_nonneg a₀]

  have hInnerMk : ∀ (c₀ c₁ c₂ : ℝ) (x : R3),
      inner ℝ (BraidClosure.mkR3 c₀ c₁ c₂) x = x 0 * c₀ + x 1 * c₁ + x 2 * c₂ := by
    intro c₀ c₁ c₂ x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [BraidClosure.mkR3]

  let H_M : PolyCell3 :=
    boxPolyCell (BraidClosure.mkR3 a₀ (-(3 / 16)) 0) (BraidClosure.mkR3 (a₀ + 1) (3 / 16) 1)

  have hCellEq : polyCellSet H_M = stripSlab3 a₀ (a₀ + 1) := by
    ext x
    change (∀ p ∈ H_M, inner ℝ p.1 x ≤ p.2) ↔
      (a₀ ≤ x 0 ∧ x 0 ≤ a₀ + 1 ∧ |x 1| ≤ 3 / 16 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1)
    dsimp only [H_M, boxPolyCell]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      hMk0, hMk1, hMk2, hInnerMk]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩,
        by linarith, by linarith⟩
    · rintro ⟨h0a, h0b, h1abs, h2a, h2b⟩
      rcases abs_le.mp h1abs with ⟨h1a, h1b⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

  let U_slab : Set R3 :=
    {p : R3 | a₀ < p 0 ∧ p 0 < a₀ + 1 ∧ |p 1| < 3 / 16 ∧ 0 < p 2 ∧ p 2 < 1}
  let c_mid : R3 := BraidClosure.mkR3 (a₀ + 1 / 2) 0 (1 / 2)

  have hOpen_Uslab : IsOpen U_slab :=
    (isOpen_lt continuous_const (hCont_coord 0)).inter
      ((isOpen_lt (hCont_coord 0) continuous_const).inter
        ((isOpen_lt (hCont_coord 1).abs continuous_const).inter
          ((isOpen_lt continuous_const (hCont_coord 2)).inter
            (isOpen_lt (hCont_coord 2) continuous_const))))

  have hSub_Uslab : U_slab ⊆ stripSlab3 a₀ (a₀ + 1) := by
    intro p hp
    exact ⟨le_of_lt hp.1, le_of_lt hp.2.1, le_of_lt hp.2.2.1,
      le_of_lt hp.2.2.2.1, le_of_lt hp.2.2.2.2⟩

  have hc_mid_Uslab : c_mid ∈ U_slab := by
    change a₀ < c_mid 0 ∧ c_mid 0 < a₀ + 1 ∧ |c_mid 1| < 3 / 16 ∧ 0 < c_mid 2 ∧ c_mid 2 < 1
    dsimp only [c_mid]
    rw [hMk0, hMk1, hMk2]
    exact ⟨by linarith, by linarith, by norm_num, by norm_num, by norm_num⟩

  have hPart_slab : IsPolyCellPartition (stripSlab3 a₀ (a₀ + 1)) cells_M := by
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      dsimp only [cells_M] at hH
      have hHM : H = H_M := List.mem_singleton.mp hH
      rw [hHM, hCellEq]
      exact ⟨c_mid, mem_interior.mpr ⟨U_slab, hSub_Uslab, hOpen_Uslab, hc_mid_Uslab⟩⟩
    · intro i j hij
      have hi1 : i.val < 1 := by simpa only [cells_M, List.length_singleton] using i.isLt
      have hj1 : j.val < 1 := by simpa only [cells_M, List.length_singleton] using j.isLt
      exact absurd (Fin.ext (by omega)) hij
    · ext x
      dsimp only [cells_M]
      change x ∈ stripSlab3 a₀ (a₀ + 1) ↔ ∃ H ∈ [H_M], x ∈ polyCellSet H
      simp only [List.mem_singleton, exists_eq_left, hCellEq]

  have hComp_Dloc : IsCompact D_loc := by
    dsimp only [D_loc]
    refine (List.finite_toSet tris_loc).isCompact_biUnion (fun t _ => ?_)
    unfold triHull2D
    exact Set.Finite.isCompact_convexHull ℝ
      (((Set.finite_singleton t.2.2).insert t.2.1).insert t.1)

  have hClosed_Dloc : IsClosed D_loc := hComp_Dloc.isClosed

  let U_ext : Set R3 := U_slab ∩ (π₀₁ ⁻¹' (D_locᶜ))

  have hOpen_Uext : IsOpen U_ext :=
    hOpen_Uslab.inter (hClosed_Dloc.isOpen_compl.preimage hCont_π01)

  have hUext_sub_intW : U_ext ⊆ interior W_ext := by
    refine interior_maximal ?_ hOpen_Uext
    intro p hp
    exact ⟨hSub_Uslab hp.1, fun hm => hp.2 hm.1⟩

  have hDisj_Uext_X : Disjoint U_ext X_loc := by
    rw [Set.disjoint_left]
    intro p hpU hpX
    exact hpU.2 hpX.1

  let M : ℕ := Q_loc.length
  have hM3 : 3 ≤ M := hSimp.1
  have hM_pos : 0 < M := by omega

  have hGetEq : ∀ (k₁ k₂ : ℕ) (h₁ : k₁ < M) (h₂ : k₂ < M),
      k₁ = k₂ → Q_loc[k₁]'h₁ = Q_loc[k₂]'h₂ := by
    rintro k₁ _ h₁ h₂ rfl
    rfl

  have hComp_seg : ∀ u v : ℝ × ℝ, IsCompact (segment ℝ u v) := by
    intro u v
    rw [segment_eq_image ℝ u v]
    exact isCompact_Icc.image
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))

  have hWRay01 : ∀ x : ℝ × ℝ, wRay Q_loc x = 0 ∨ wRay Q_loc x = 1 :=
    hTri_loc.2.2.2.2.2 rfl

  have hEdge_clos : polyEdgeSet2D Q_loc ⊆ closure (D_locᶜ) := by
    unfold polyEdgeSet2D
    refine Set.iUnion_subset (fun i => ?_)
    let a : ℝ × ℝ := Q_loc[i.val]'i.isLt
    let b : ℝ × ℝ := Q_loc[(i.val + 1) % M]'(Nat.mod_lt _ hM_pos)
    change segment ℝ a b ⊆ closure (D_locᶜ)
    rw [← closure_openSegment a b]
    refine closure_minimal ?_ isClosed_closure
    intro q_α hqα
    have hab_ne : a ≠ b := hSimp.2.1 i
    let mid : ℝ × ℝ := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
    have hmid_open : mid ∈ openSegment ℝ a b :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    let e : Fin M → Set (ℝ × ℝ) := fun k =>
      segment ℝ (Q_loc[k.val]'k.isLt) (Q_loc[(k.val + 1) % M]'(Nat.mod_lt _ hM_pos))
    have hOpenDisj : ∀ x ∈ openSegment ℝ a b, ∀ j : Fin M, j ≠ i → x ∉ e j := by
      intro x hx j hji hx_ej
      have hx_ei : x ∈ e i := openSegment_subset_segment ℝ a b hx
      rcases hx with ⟨u, v, hu, hv, huv, hux⟩
      have hx_ne_a : x ≠ a := by
        intro hxa
        apply hab_ne
        have h1 : u * a.1 + v * b.1 = a.1 := by
          simpa only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, hxa] using congrArg Prod.fst hux
        have h2 : u * a.2 + v * b.2 = a.2 := by
          simpa only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, hxa] using congrArg Prod.snd hux
        have hv1 : v * (b.1 - a.1) = 0 := by
          calc v * (b.1 - a.1) = (u * a.1 + v * b.1) - (u + v) * a.1 := by ring
            _ = a.1 - 1 * a.1 := by rw [h1, huv]
            _ = 0 := by ring
        have hv2 : v * (b.2 - a.2) = 0 := by
          calc v * (b.2 - a.2) = (u * a.2 + v * b.2) - (u + v) * a.2 := by ring
            _ = a.2 - 1 * a.2 := by rw [h2, huv]
            _ = 0 := by ring
        have hb1 : b.1 - a.1 = 0 := (mul_eq_zero.mp hv1).resolve_left (ne_of_gt hv)
        have hb2 : b.2 - a.2 = 0 := (mul_eq_zero.mp hv2).resolve_left (ne_of_gt hv)
        exact Prod.ext (by linarith) (by linarith)
      have hx_ne_b : x ≠ b := by
        intro hxb
        apply hab_ne
        have h1 : u * a.1 + v * b.1 = b.1 := by
          simpa only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, hxb] using congrArg Prod.fst hux
        have h2 : u * a.2 + v * b.2 = b.2 := by
          simpa only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, hxb] using congrArg Prod.snd hux
        have hu1 : u * (a.1 - b.1) = 0 := by
          calc u * (a.1 - b.1) = (u * a.1 + v * b.1) - (u + v) * b.1 := by ring
            _ = b.1 - 1 * b.1 := by rw [h1, huv]
            _ = 0 := by ring
        have hu2 : u * (a.2 - b.2) = 0 := by
          calc u * (a.2 - b.2) = (u * a.2 + v * b.2) - (u + v) * b.2 := by ring
            _ = b.2 - 1 * b.2 := by rw [h2, huv]
            _ = 0 := by ring
        have ha1 : a.1 - b.1 = 0 := (mul_eq_zero.mp hu1).resolve_left (ne_of_gt hu)
        have ha2 : a.2 - b.2 = 0 := (mul_eq_zero.mp hu2).resolve_left (ne_of_gt hu)
        exact Prod.ext (by linarith) (by linarith)
      have hij_val : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
      by_cases h1 : (i.val + 1) % M = j.val
      · have hj2 : (j.val + 1) % M = (i.val + 2) % M := by
          rw [← h1, Nat.mod_add_mod]
        have hej_eq : e j = segment ℝ
            (Q_loc[(i.val + 1) % M]'(Nat.mod_lt _ hM_pos))
            (Q_loc[(i.val + 2) % M]'(Nat.mod_lt _ hM_pos)) := by
          dsimp only [e]
          rw [hGetEq j.val ((i.val + 1) % M) j.isLt (Nat.mod_lt _ hM_pos) h1.symm,
            hGetEq ((j.val + 1) % M) ((i.val + 2) % M) (Nat.mod_lt _ hM_pos)
              (Nat.mod_lt _ hM_pos) hj2]
        rw [hej_eq] at hx_ej
        exact hx_ne_b (Set.mem_singleton_iff.mp (hSimp.2.2.1 i ⟨hx_ei, hx_ej⟩))
      · by_cases h2 : (j.val + 1) % M = i.val
        · have hi2 : (i.val + 1) % M = (j.val + 2) % M := by
            rw [← h2, Nat.mod_add_mod]
          have hei_eq : e i = segment ℝ
              (Q_loc[(j.val + 1) % M]'(Nat.mod_lt _ hM_pos))
              (Q_loc[(j.val + 2) % M]'(Nat.mod_lt _ hM_pos)) := by
            dsimp only [e]
            rw [hGetEq i.val ((j.val + 1) % M) i.isLt (Nat.mod_lt _ hM_pos) h2.symm,
              hGetEq ((i.val + 1) % M) ((j.val + 2) % M) (Nat.mod_lt _ hM_pos)
                (Nat.mod_lt _ hM_pos) hi2]
          rw [hei_eq] at hx_ei
          have hxj1 : x = Q_loc[(j.val + 1) % M]'(Nat.mod_lt _ hM_pos) :=
            Set.mem_singleton_iff.mp (hSimp.2.2.1 j ⟨hx_ej, hx_ei⟩)
          rw [hGetEq ((j.val + 1) % M) i.val (Nat.mod_lt _ hM_pos) i.isLt h2] at hxj1
          exact hx_ne_a hxj1
        · exact Set.disjoint_left.mp (hSimp.2.2.2 i j hij_val h1 h2) hx_ei hx_ej
    let S_α : Set (ℝ × ℝ) := segment ℝ mid q_α
    have hSα_sub : S_α ⊆ openSegment ℝ a b :=
      (convex_openSegment a b).segment_subset hmid_open hqα
    let E_other : Set (ℝ × ℝ) := ⋃ j ∈ Finset.univ.erase i, e j
    have hComp_Sα : IsCompact S_α := hComp_seg mid q_α
    have hNe_Sα : S_α.Nonempty := ⟨mid, left_mem_segment ℝ mid q_α⟩
    have hComp_Eother : IsCompact E_other :=
      (Finset.univ.erase i).isCompact_biUnion (fun j _ => hComp_seg _ _)
    let j₀ : Fin M := ⟨(i.val + 1) % M, Nat.mod_lt _ hM_pos⟩
    have hj₀_ne : j₀ ≠ i := by
      intro hEq
      have hval : (i.val + 1) % M = i.val := congrArg Fin.val hEq
      by_cases hlt : i.val + 1 < M
      · rw [Nat.mod_eq_of_lt hlt] at hval
        omega
      · have hm : i.val + 1 = M := by have := i.isLt; omega
        rw [hm, Nat.mod_self] at hval
        omega
    have hNe_Eother : E_other.Nonempty := by
      refine ⟨Q_loc[j₀.val]'j₀.isLt, ?_⟩
      simp only [E_other, Set.mem_iUnion]
      exact ⟨j₀, Finset.mem_erase.mpr ⟨hj₀_ne, Finset.mem_univ j₀⟩, left_mem_segment ℝ _ _⟩
    obtain ⟨⟨x₀, y₀⟩, ⟨hx₀_S, hy₀_E⟩, hMin_dist⟩ :=
      (hComp_Sα.prod hComp_Eother).exists_isMinOn (hNe_Sα.prod hNe_Eother)
        continuous_dist.continuousOn
    have hMin_dist' : ∀ p ∈ S_α ×ˢ E_other, dist x₀ y₀ ≤ dist p.1 p.2 :=
      isMinOn_iff.mp hMin_dist
    have hx₀y₀_ne : x₀ ≠ y₀ := by
      rintro rfl
      simp only [E_other, Set.mem_iUnion] at hy₀_E
      rcases hy₀_E with ⟨j, hj_er, hxj⟩
      exact hOpenDisj x₀ (hSα_sub hx₀_S) j (Finset.ne_of_mem_erase hj_er) hxj
    let ρ : ℝ := dist x₀ y₀
    have hρ_pos : 0 < ρ := dist_pos.mpr hx₀y₀_ne
    let nL : ℝ × ℝ := (-(b.2 - a.2), b.1 - a.1)
    obtain ⟨δ₀, hδ₀_pos, hJump⟩ := hWind.2.2.2.1 Q_loc hSimp i
    have hnL1_pos : 0 < ‖nL‖ + 1 := by linarith [norm_nonneg nL]
    have hab_sq_pos : 0 < (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 := by
      by_contra hle
      apply hab_ne
      exact Prod.ext (by nlinarith) (by nlinarith)
    rw [mem_closure_iff]
    intro G hOpen_G hqG
    obtain ⟨ε, hε_pos, hBall_G⟩ := Metric.isOpen_iff.mp hOpen_G q_α hqG
    let m₁ : ℝ := min δ₀ (min (ρ / (‖nL‖ + 1)) (ε / (‖nL‖ + 1)))
    have hm₁_pos : 0 < m₁ :=
      lt_min hδ₀_pos (lt_min (div_pos hρ_pos hnL1_pos) (div_pos hε_pos hnL1_pos))
    let η : ℝ := m₁ / 2
    have hη_pos : 0 < η := half_pos hm₁_pos
    have hη_lt_m₁ : η < m₁ := by dsimp only [η]; linarith
    have hη_lt_δ₀ : η < δ₀ := lt_of_lt_of_le hη_lt_m₁ (min_le_left _ _)
    have hη_lt_ρ : η < ρ / (‖nL‖ + 1) :=
      lt_of_lt_of_le hη_lt_m₁ (le_trans (min_le_right _ _) (min_le_left _ _))
    have hη_lt_ε : η < ε / (‖nL‖ + 1) :=
      lt_of_lt_of_le hη_lt_m₁ (le_trans (min_le_right _ _) (min_le_right _ _))
    have hη_mul_ρ : η * ‖nL‖ < ρ := by
      have h := (lt_div_iff₀ hnL1_pos).mp hη_lt_ρ
      nlinarith
    have hη_mul_ε : η * ‖nL‖ < ε := by
      have h := (lt_div_iff₀ hnL1_pos).mp hη_lt_ε
      nlinarith
    obtain ⟨_, _, hw_diff⟩ := hJump η hη_pos hη_lt_δ₀
    have hw_diff' : wRay Q_loc (mid + η • nL) - wRay Q_loc (mid - η • nL) = 1 := hw_diff
    have hw_plus : wRay Q_loc (mid + η • nL) = 0 ∨ wRay Q_loc (mid + η • nL) = 1 :=
      hWRay01 (mid + η • nL)
    have hw_minus : wRay Q_loc (mid - η • nL) = 0 ∨ wRay Q_loc (mid - η • nL) = 1 :=
      hWRay01 (mid - η • nL)
    have hw_mid0 : wRay Q_loc (mid - η • nL) = 0 := by omega
    let S_shift : Set (ℝ × ℝ) := segment ℝ (mid - η • nL) (q_α - η • nL)
    have hDisj_shift : Disjoint S_shift (polyEdgeSet2D Q_loc) := by
      rw [Set.disjoint_left]
      intro w hw_shift hw_edge
      rcases hw_shift with ⟨u, v, hu, hv, huv, rfl⟩
      let r : ℝ × ℝ := u • mid + v • q_α
      have hr_Sα : r ∈ S_α := ⟨u, v, hu, hv, huv, rfl⟩
      have hw_eq : u • (mid - η • nL) + v • (q_α - η • nL) = r - η • nL := by
        dsimp only [r]
        ext <;> dsimp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
        · calc u * (mid.1 - η * nL.1) + v * (q_α.1 - η * nL.1)
              = u * mid.1 + v * q_α.1 - (u + v) * (η * nL.1) := by ring
            _ = u * mid.1 + v * q_α.1 - η * nL.1 := by rw [huv, one_mul]
        · calc u * (mid.2 - η * nL.2) + v * (q_α.2 - η * nL.2)
              = u * mid.2 + v * q_α.2 - (u + v) * (η * nL.2) := by ring
            _ = u * mid.2 + v * q_α.2 - η * nL.2 := by rw [huv, one_mul]
      rw [hw_eq] at hw_edge
      have hw_edge' : ∃ j : Fin M, r - η • nL ∈ e j := by
        simpa only [polyEdgeSet2D, e, Set.mem_iUnion] using hw_edge
      rcases hw_edge' with ⟨j, hj_mem⟩
      by_cases hji : j = i
      · rw [hji] at hj_mem
        have hr_ei : r ∈ segment ℝ a b :=
          openSegment_subset_segment ℝ a b (hSα_sub hr_Sα)
        rcases hj_mem with ⟨t₀, t₁, _, _, ht01, ht_eq⟩
        rcases hr_ei with ⟨s₀, s₁, _, _, hs01, hs_eq⟩
        have ht0 : t₀ = 1 - t₁ := by linarith
        have hs0 : s₀ = 1 - s₁ := by linarith
        have hc1 : (1 - t₁) * a.1 + t₁ * b.1 =
            (1 - s₁) * a.1 + s₁ * b.1 - η * (-(b.2 - a.2)) := by
          have h := congrArg Prod.fst ht_eq
          rw [← hs_eq, ht0, hs0] at h
          simpa only [Prod.smul_fst, Prod.fst_add, Prod.fst_sub, smul_eq_mul, nL] using h
        have hc2 : (1 - t₁) * a.2 + t₁ * b.2 =
            (1 - s₁) * a.2 + s₁ * b.2 - η * (b.1 - a.1) := by
          have h := congrArg Prod.snd ht_eq
          rw [← hs_eq, ht0, hs0] at h
          simpa only [Prod.smul_snd, Prod.snd_add, Prod.snd_sub, smul_eq_mul, nL] using h
        have h1' : (t₁ - s₁) * (b.1 - a.1) = η * (b.2 - a.2) := by
          calc (t₁ - s₁) * (b.1 - a.1)
              = ((1 - t₁) * a.1 + t₁ * b.1) - ((1 - s₁) * a.1 + s₁ * b.1) := by ring
            _ = η * (b.2 - a.2) := by rw [hc1]; ring
        have h2' : (t₁ - s₁) * (b.2 - a.2) = -η * (b.1 - a.1) := by
          calc (t₁ - s₁) * (b.2 - a.2)
              = ((1 - t₁) * a.2 + t₁ * b.2) - ((1 - s₁) * a.2 + s₁ * b.2) := by ring
            _ = -η * (b.1 - a.1) := by rw [hc2]; ring
        have hsq0 : η * ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) = 0 := by
          calc η * ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2)
              = (b.2 - a.2) * (η * (b.2 - a.2)) - (b.1 - a.1) * (-η * (b.1 - a.1)) := by ring
            _ = (b.2 - a.2) * ((t₁ - s₁) * (b.1 - a.1)) -
                  (b.1 - a.1) * ((t₁ - s₁) * (b.2 - a.2)) := by rw [← h1', ← h2']
            _ = 0 := by ring
        linarith [mul_pos hη_pos hab_sq_pos]
      · have hw_Eother : r - η • nL ∈ E_other := by
          simp only [E_other, Set.mem_iUnion]
          exact ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, hj_mem⟩
        have hdist_ge : ρ ≤ dist r (r - η • nL) :=
          hMin_dist' (r, r - η • nL) ⟨hr_Sα, hw_Eother⟩
        have hdist_eq : dist r (r - η • nL) = η * ‖nL‖ := by
          rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg (le_of_lt hη_pos)]
        linarith
    have hq_shift_mem : q_α - η • nL ∈ S_shift := right_mem_segment ℝ _ _
    have hq_not_edge : q_α - η • nL ∉ polyEdgeSet2D Q_loc :=
      Set.disjoint_left.mp hDisj_shift hq_shift_mem
    have hw_q0 : wRay Q_loc (q_α - η • nL) = 0 := by
      have hConst := hWind.2.2.1 Q_loc hM3 S_shift
        (convex_segment _ _).isPreconnected hDisj_shift
        (mid - η • nL) (left_mem_segment ℝ _ _)
        (q_α - η • nL) hq_shift_mem
      exact hConst.symm.trans hw_mid0
    have hq_not_D : q_α - η • nL ∉ D_loc := by
      intro hinD
      have h1 := (hTri_loc.2.2.2.2.1 (q_α - η • nL) hq_not_edge).1.mp hinD
      omega
    have hq_in_G : q_α - η • nL ∈ G := by
      apply hBall_G
      rw [Metric.mem_ball, dist_eq_norm, show (q_α - η • nL) - q_α = -(η • nL) by abel,
        norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hη_pos)]
      exact hη_mul_ε
    exact ⟨q_α - η • nL, hq_in_G, hq_not_D⟩

  have hW_sub_closU : W_ext ⊆ closure U_ext := by
    intro p hp
    rcases hp with ⟨hp_slab, hp_not_intD⟩
    rcases hp_slab with ⟨hp0_lo, hp0_hi, hp1_abs, hp2_lo, hp2_hi⟩
    rw [mem_closure_iff]
    intro V hOpen_V hpV
    by_cases hD : (p 0, p 1) ∈ D_loc
    · have hq_edge : (p 0, p 1) ∈ polyEdgeSet2D Q_loc := by
        by_contra hne
        exact hp_not_intD ⟨hD, hne⟩
      have hq_bnds : (p 0, p 1) ∈ B_open := hD_bnds (p 0, p 1) hD
      let ℓ : ℝ → R3 := fun t => BraidClosure.mkR3 (p 0) (p 1) t
      have hCont_ℓ : Continuous ℓ := by
        change Continuous ((fun q : (ℝ × ℝ) × ℝ => BraidClosure.mkR3 q.1.1 q.1.2 q.2) ∘
          fun t : ℝ => ((p 0, p 1), t))
        exact hCont_mk.comp (continuous_const.prodMk continuous_id)
      have hp2_pre : p 2 ∈ ℓ ⁻¹' V := by
        change BraidClosure.mkR3 (p 0) (p 1) (p 2) ∈ V
        rwa [hMkEta p]
      obtain ⟨δ_z, hδz_pos, hBall_z⟩ :=
        Metric.isOpen_iff.mp (hOpen_V.preimage hCont_ℓ) (p 2) hp2_pre
      let τ : ℝ := min (δ_z / 2) (1 / 2)
      have hτ_pos : 0 < τ := lt_min (half_pos hδz_pos) (by norm_num)
      have hτ_le1 : τ ≤ δ_z / 2 := min_le_left _ _
      have hτ_le2 : τ ≤ 1 / 2 := min_le_right _ _
      let s' : ℝ := (1 - τ) * p 2 + τ * (1 / 2)
      have hs'_gt0 : 0 < s' := by dsimp only [s']; nlinarith
      have hs'_lt1 : s' < 1 := by dsimp only [s']; nlinarith
      have hs'_ball : s' ∈ Metric.ball (p 2) δ_z := by
        rw [Metric.mem_ball, Real.dist_eq]
        have hdiff : s' - p 2 = τ * (1 / 2 - p 2) := by dsimp only [s']; ring
        rw [hdiff]
        have habs_le : |τ * (1 / 2 - p 2)| ≤ τ / 2 :=
          abs_le.mpr ⟨by nlinarith, by nlinarith⟩
        linarith
      have hℓ_in_V : ℓ s' ∈ V := hBall_z hs'_ball
      let ι : ℝ × ℝ → R3 := fun u => BraidClosure.mkR3 u.1 u.2 s'
      have hCont_ι : Continuous ι := by
        change Continuous ((fun q : (ℝ × ℝ) × ℝ => BraidClosure.mkR3 q.1.1 q.1.2 q.2) ∘
          fun u : ℝ × ℝ => (u, s'))
        exact hCont_mk.comp (continuous_id.prodMk continuous_const)
      let G : Set (ℝ × ℝ) := (ι ⁻¹' V) ∩ B_open
      have hOpen_G : IsOpen G := (hOpen_V.preimage hCont_ι).inter hOpen_Bopen
      have hq_in_G : (p 0, p 1) ∈ G := ⟨hℓ_in_V, hq_bnds⟩
      obtain ⟨u, ⟨huV, huB⟩, hu_notD⟩ :=
        mem_closure_iff.mp (hEdge_clos hq_edge) G hOpen_G hq_in_G
      refine ⟨ι u, huV, ?_, ?_⟩
      · change a₀ < (ι u) 0 ∧ (ι u) 0 < a₀ + 1 ∧ |(ι u) 1| < 3 / 16 ∧ 0 < (ι u) 2 ∧ (ι u) 2 < 1
        dsimp only [ι]
        rw [hMk0, hMk1, hMk2]
        exact ⟨huB.1, huB.2.1, huB.2.2, hs'_gt0, hs'_lt1⟩
      · change ((ι u) 0, (ι u) 1) ∉ D_loc
        dsimp only [ι]
        rw [hMk0, hMk1, Prod.mk.eta]
        exact hu_notD
    · let γ : ℝ → R3 := fun τ => (1 - τ) • p + τ • c_mid
      have hCont_γ : Continuous γ :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have hγ0 : γ 0 = p := by
        dsimp only [γ]
        simp
      let O_τ : Set ℝ := (γ ⁻¹' V) ∩ ((π₀₁ ∘ γ) ⁻¹' (D_locᶜ))
      have hOpen_Oτ : IsOpen O_τ :=
        (hOpen_V.preimage hCont_γ).inter
          (hClosed_Dloc.isOpen_compl.preimage (hCont_π01.comp hCont_γ))
      have h0_mem : (0 : ℝ) ∈ O_τ := by
        refine ⟨?_, ?_⟩
        · change γ 0 ∈ V; rwa [hγ0]
        · change π₀₁ (γ 0) ∈ D_locᶜ; rw [hγ0]; exact hD
      obtain ⟨δ, hδ_pos, hBall_O⟩ := Metric.isOpen_iff.mp hOpen_Oτ 0 h0_mem
      let τ₀ : ℝ := min (δ / 2) (1 / 2)
      have hτ₀_pos : 0 < τ₀ := lt_min (half_pos hδ_pos) (by norm_num)
      have hτ₀_le1 : τ₀ ≤ δ / 2 := min_le_left _ _
      have hτ₀_le2 : τ₀ ≤ 1 / 2 := min_le_right _ _
      have hτ₀_ball : τ₀ ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hτ₀_pos]
        linarith
      obtain ⟨hγV, hγ_notD⟩ := hBall_O hτ₀_ball
      refine ⟨γ τ₀, hγV, ?_, hγ_notD⟩
      have hc0 : (γ τ₀) 0 = (1 - τ₀) * p 0 + τ₀ * (a₀ + 1 / 2) := rfl
      have hc1 : (γ τ₀) 1 = (1 - τ₀) * p 1 + τ₀ * 0 := rfl
      have hc2 : (γ τ₀) 2 = (1 - τ₀) * p 2 + τ₀ * (1 / 2) := rfl
      rcases abs_le.mp hp1_abs with ⟨hp1_lo, hp1_hi⟩
      change a₀ < (γ τ₀) 0 ∧ (γ τ₀) 0 < a₀ + 1 ∧ |(γ τ₀) 1| < 3 / 16 ∧
        0 < (γ τ₀) 2 ∧ (γ τ₀) 2 < 1
      rw [hc0, hc1, hc2]
      exact ⟨by nlinarith, by nlinarith, abs_lt.mpr ⟨by nlinarith, by nlinarith⟩,
        by nlinarith, by nlinarith⟩

  refine ⟨hD_bnds, hComp_slab, hPart_slab,
    hW_sub_closU.trans (closure_mono hUext_sub_intW), ?_⟩
  rw [Set.disjoint_left]
  intro p hpX hpW
  have hp_clos : p ∈ closure U_ext := hW_sub_closU (interior_subset hpW)
  obtain ⟨z, hz_intX, hz_U⟩ := mem_closure_iff.mp hp_clos (interior X_loc) isOpen_interior hpX
  exact Set.disjoint_left.mp hDisj_Uext_X hz_U (interior_subset hz_intX)


theorem concordant_group_and_interior_disk_coning : PAOpenAndSubPartitionProp →
    WindingEngineSpec →
    MeistersParabolaProp →
    (∀ (w : R3) (c : ℝ), IsGlobalPA (fun x => inner ℝ w x + c)) →
    (∀ (a : ℝ) (f : R3 → ℝ), IsGlobalPA f → IsGlobalPA (fun x => a * f x)) →
    (∀ f g : R3 → ℝ, IsGlobalPA f → IsGlobalPA g →
      IsGlobalPA (fun x => f x + g x) ∧
      IsGlobalPA (fun x => f x - g x) ∧
      IsGlobalPA (fun x => max (f x) (g x)) ∧
      IsGlobalPA (fun x => min (f x) (g x))) →
    (∀ (X : Set R3) (cells_X : List PolyCell3) (f₀ f₁ f₂ : R3 → ℝ),
      IsPolyCellPartition X cells_X →
      IsGlobalPA f₀ → IsGlobalPA f₁ → IsGlobalPA f₂ →
      IsPiecewiseAffineMapOn X (fun x => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x))) →
    (∀ ψ ψ_inv φ φ_inv : ℝ × ℝ → ℝ × ℝ,
      IsZEquivStripPL2D ψ ψ_inv →
      IsZEquivStripPL2D φ φ_inv →
      IsZEquivStripPL2D (compStrip2D ψ φ) (compStrip2D φ_inv ψ_inv)) ∧
    (∀ φ φ_inv : ℝ × ℝ → ℝ × ℝ,
      IsZEquivStripPL2D φ φ_inv →
      IsZEquivStripPL2D (reflectStrip2D φ) (reflectStrip2D φ_inv)) ∧
    (∀ ψ ψ_inv : ℝ × ℝ → ℝ × ℝ,
      IsZEquivStripPL2D ψ ψ_inv →
      IsZEquivStripConcordant ψ ψ_inv →
      IsZEquivStripConcordant ψ_inv ψ) ∧
    (∀ α α_inv β β_inv : ℝ × ℝ → ℝ × ℝ,
      IsZEquivStripConcordant α α_inv →
      IsZEquivStripConcordant β β_inv →
      IsZEquivStripConcordant (compStrip2D α β) (compStrip2D β_inv α_inv)) ∧
    (∀ φ φ_inv : ℝ × ℝ → ℝ × ℝ,
      IsZEquivStripConcordant (reflectStrip2D φ) (reflectStrip2D φ_inv) →
      IsZEquivStripConcordant φ φ_inv) ∧
    (∀ (a₀ : ℝ) (Q_loc : List (ℝ × ℝ)) (tris_loc : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
        (ψ ψ_inv : ℝ × ℝ → ℝ × ℝ),
      IsSimplePoly2D Q_loc →
      PolyTriangulationData Q_loc 1 tris_loc →
      (∀ q ∈ Q_loc, a₀ < q.1 ∧ q.1 < a₀ + 1 ∧ |q.2| < 3 / 16) →
      let D_loc : Set (ℝ × ℝ) := ⋃ t ∈ tris_loc, triHull2D t
      let X_loc : Set R3 := {p : R3 | (p 0, p 1) ∈ D_loc ∧ p 2 ∈ Set.Icc (0 : ℝ) 1}
      IsPLHomeoOn X_loc X_loc (liftStrip2D ψ) (liftStrip2D ψ_inv) →
      (∀ q ∈ polyEdgeSet2D Q_loc, ψ q = q) →
      ∃ ψ_ext ψ_ext_inv : ℝ × ℝ → ℝ × ℝ,
        IsZEquivStripPL2D ψ_ext ψ_ext_inv ∧
        IsZEquivStripConcordant ψ_ext ψ_ext_inv ∧
        (∀ k : ℤ, ∀ q ∈ D_loc,
          ψ_ext (q.1 + (k : ℝ), q.2) = ((ψ q).1 + (k : ℝ), (ψ q).2)) ∧
        (∀ p : ℝ × ℝ, (∀ k : ℤ, (p.1 - (k : ℝ), p.2) ∉ D_loc) → ψ_ext p = p)) :=
by
  classical
  intro hPAOpen hWind hMeisters _hAffPA _hSmulPA _hLatPA _hMkPA
  obtain ⟨hSlabUpg, hCompPL, hReflPL, hInvConc, hCompConc, hReflConc⟩ :=
    z_equiv_strip_periodic_slab_and_group_laws hPAOpen
  refine ⟨hCompPL, hReflPL, hInvConc, hCompConc, hReflConc, ?_⟩
  intro a₀ Q_loc tris_loc ψ ψ_inv hSimp hTri_loc hBnds D_loc X_loc hPL_loc hFix_loc

  have hR3_ext : ∀ {x y : R3}, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x = y := by
    intro x y h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

  have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
  have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
  have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl
  have hMkEta : ∀ p : R3, BraidClosure.mkR3 (p 0) (p 1) (p 2) = p :=
    fun p => hR3_ext rfl rfl rfl

  have hLiftComp : ∀ (f g : ℝ × ℝ → ℝ × ℝ) (p : R3),
      liftStrip2D (fun u => f (g u)) p = liftStrip2D f (liftStrip2D g p) := by
    intro f g p
    unfold liftStrip2D
    dsimp only
    rw [hMk0, hMk1, hMk2, Prod.mk.eta]

  have hLiftId : ∀ (f : ℝ × ℝ → ℝ × ℝ) (p : R3),
      f (p 0, p 1) = (p 0, p 1) → liftStrip2D f p = p := by
    intro f p hf
    unfold liftStrip2D
    rw [hf]
    exact hMkEta p

  have hAppendPart : ∀ {X₁ X₂ : Set R3} {L₁ L₂ : List PolyCell3},
      IsPolyCellPartition X₁ L₁ →
      IsPolyCellPartition X₂ L₂ →
      Disjoint (interior X₁) (interior X₂) →
      IsPolyCellPartition (X₁ ∪ X₂) (L₁ ++ L₂) := by
    intro X₁ X₂ L₁ L₂ hP₁ hP₂ hDisjInt
    have hSub₁ : ∀ H ∈ L₁, polyCellSet H ⊆ X₁ := by
      intro H hH x hx
      rw [hP₁.2.2]
      exact ⟨H, hH, hx⟩
    have hSub₂ : ∀ H ∈ L₂, polyCellSet H ⊆ X₂ := by
      intro H hH x hx
      rw [hP₂.2.2]
      exact ⟨H, hH, hx⟩
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_append.mp hH with h1 | h2
      · exact hP₁.1 H h1
      · exact hP₂.1 H h2
    · intro i j hij
      by_cases hi : i.val < L₁.length <;> by_cases hj : j.val < L₁.length
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        rw [List.getElem_append_left hi, List.getElem_append_left hj]
        refine hP₁.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ ?_
        intro h
        exact hij (Fin.ext (Fin.mk.inj h))
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_of_not_lt hj)]
        exact hDisjInt.mono (interior_mono (hSub₁ _ (List.getElem_mem _)))
          (interior_mono (hSub₂ _ (List.getElem_mem _)))
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_left hj]
        exact hDisjInt.symm.mono (interior_mono (hSub₂ _ (List.getElem_mem _)))
          (interior_mono (hSub₁ _ (List.getElem_mem _)))
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        have hi_len : i.val < L₁.length + L₂.length := by
          simpa only [List.length_append] using i.isLt
        have hj_len : j.val < L₁.length + L₂.length := by
          simpa only [List.length_append] using j.isLt
        have hi2 : i.val - L₁.length < L₂.length := by omega
        have hj2 : j.val - L₁.length < L₂.length := by omega
        rw [List.getElem_append_right (Nat.le_of_not_lt hi),
          List.getElem_append_right (Nat.le_of_not_lt hj)]
        refine hP₂.2.1 ⟨i.val - L₁.length, hi2⟩ ⟨j.val - L₁.length, hj2⟩ ?_
        intro h
        have hval : i.val - L₁.length = j.val - L₁.length := Fin.mk.inj h
        exact hij (Fin.ext (by omega))
    · ext x
      rw [hP₁.2.2, hP₂.2.2]
      constructor
      · rintro (⟨H, hH, hx⟩ | ⟨H, hH, hx⟩)
        · exact ⟨H, List.mem_append_left _ hH, hx⟩
        · exact ⟨H, List.mem_append_right _ hH, hx⟩
      · rintro ⟨H, hH, hx⟩
        rcases List.mem_append.mp hH with h1 | h2
        · exact Or.inl ⟨H, h1, hx⟩
        · exact Or.inr ⟨H, h2, hx⟩

  have hPastePA : ∀ {X₁ X₂ : Set R3} {F F₁ F₂ : R3 → R3},
      IsClosed X₁ →
      IsClosed X₂ →
      Disjoint (interior X₁) (interior X₂) →
      IsPiecewiseAffineMapOn X₁ F₁ →
      IsPiecewiseAffineMapOn X₂ F₂ →
      Set.EqOn F F₁ X₁ →
      Set.EqOn F F₂ X₂ →
      IsPiecewiseAffineMapOn (X₁ ∪ X₂) F := by
    intro X₁ X₂ F F₁ F₂ hCl₁ hCl₂ hDisj hPA₁ hPA₂ hEq₁ hEq₂
    have hCont : ContinuousOn F (X₁ ∪ X₂) :=
      (hPA₁.1.congr hEq₁).union_of_isClosed (hPA₂.1.congr hEq₂) hCl₁ hCl₂
    obtain ⟨L₁, hP₁, hA₁⟩ := hPA₁.2
    obtain ⟨L₂, hP₂, hA₂⟩ := hPA₂.2
    refine ⟨hCont, L₁ ++ L₂, hAppendPart hP₁ hP₂ hDisj, ?_⟩
    intro H hH
    rcases List.mem_append.mp hH with h1 | h2
    · obtain ⟨A, hA⟩ := hA₁ H h1
      refine ⟨A, (hEq₁.mono ?_).trans hA⟩
      intro x hx
      rw [hP₁.2.2]
      exact ⟨H, h1, hx⟩
    · obtain ⟨A, hA⟩ := hA₂ H h2
      refine ⟨A, (hEq₂.mono ?_).trans hA⟩
      intro x hx
      rw [hP₂.2.2]
      exact ⟨H, h2, hx⟩

  let M : ℕ := Q_loc.length
  let C_M : Set (ℝ × ℝ) := convexHull ℝ {p | p ∈ parabolaPoly M}
  let P_M : Set R3 := {p : R3 | (p 0, p 1) ∈ C_M ∧ p 2 ∈ Set.Icc (0 : ℝ) 1}
  let K_M : Set R3 := {p : R3 | (p 0, p 1) ∈ C_M ∧ p 2 ∈ Set.Icc (-1 : ℝ) 2}
  let W_ext : Set R3 :=
    {p : R3 | p ∈ stripSlab3 a₀ (a₀ + 1) ∧ (p 0, p 1) ∉ D_loc \ polyEdgeSet2D Q_loc}

  have hψ_maps : ∀ q ∈ D_loc, ψ q ∈ D_loc := by
    intro q hq
    have hp : BraidClosure.mkR3 q.1 q.2 0 ∈ X_loc :=
      ⟨by change (q.1, q.2) ∈ D_loc; rwa [Prod.mk.eta], ⟨le_rfl, zero_le_one⟩⟩
    have h := hPL_loc.2.2.1 hp
    simpa only [liftStrip2D, hMk0, hMk1, Prod.mk.eta] using h.1

  have hψinv_maps : ∀ q ∈ D_loc, ψ_inv q ∈ D_loc := by
    intro q hq
    have hp : BraidClosure.mkR3 q.1 q.2 0 ∈ X_loc :=
      ⟨by change (q.1, q.2) ∈ D_loc; rwa [Prod.mk.eta], ⟨le_rfl, zero_le_one⟩⟩
    have h := hPL_loc.2.2.2.1 hp
    simpa only [liftStrip2D, hMk0, hMk1, Prod.mk.eta] using h.1

  have hψ_left : ∀ q ∈ D_loc, ψ_inv (ψ q) = q := by
    intro q hq
    have hp : BraidClosure.mkR3 q.1 q.2 0 ∈ X_loc :=
      ⟨by change (q.1, q.2) ∈ D_loc; rwa [Prod.mk.eta], ⟨le_rfl, zero_le_one⟩⟩
    have h := hPL_loc.2.2.2.2.1 _ hp
    rw [← hLiftComp ψ_inv ψ] at h
    unfold liftStrip2D at h
    dsimp only at h
    rw [hMk0, hMk1, Prod.mk.eta] at h
    exact Prod.ext (congrArg (fun x : R3 => x 0) h) (congrArg (fun x : R3 => x 1) h)

  have hψ_right : ∀ q ∈ D_loc, ψ (ψ_inv q) = q := by
    intro q hq
    have hp : BraidClosure.mkR3 q.1 q.2 0 ∈ X_loc :=
      ⟨by change (q.1, q.2) ∈ D_loc; rwa [Prod.mk.eta], ⟨le_rfl, zero_le_one⟩⟩
    have h := hPL_loc.2.2.2.2.2 _ hp
    rw [← hLiftComp ψ ψ_inv] at h
    unfold liftStrip2D at h
    dsimp only at h
    rw [hMk0, hMk1, Prod.mk.eta] at h
    exact Prod.ext (congrArg (fun x : R3 => x 0) h) (congrArg (fun x : R3 => x 1) h)

  have hFix_loc_inv : ∀ q ∈ polyEdgeSet2D Q_loc, ψ_inv q = q := by
    intro q hq
    have hqD : q ∈ D_loc := hTri_loc.2.2.2.1 hq
    calc ψ_inv q = ψ_inv (ψ q) := by rw [hFix_loc q hq]
      _ = q := hψ_left q hqD

  obtain ⟨Φ_loc, Φ_loc_inv, cells_KM, hComp_PM, hComp_Xloc, hComp_KM, hPart_KM,
      hPA_ΦKM, hInj_ΦKM, hPL_Φ, hBij_Φ, hLeft_Φ, hRight_Φ,
      hImgEdge_Φ, hSubEdge_CM, hIntImg_KM⟩ :=
    parabola_prism_chart_and_interior_image hPAOpen hWind hMeisters Q_loc tris_loc hSimp hTri_loc

  have hΦinv_maps : ∀ q ∈ D_loc, Φ_loc_inv q ∈ C_M := by
    intro q hq
    have hp : BraidClosure.mkR3 q.1 q.2 0 ∈ X_loc :=
      ⟨by change (q.1, q.2) ∈ D_loc; rwa [Prod.mk.eta], ⟨le_rfl, zero_le_one⟩⟩
    have h := hPL_Φ.2.2.2.1 hp
    simpa only [liftStrip2D, hMk0, hMk1, Prod.mk.eta] using h.1

  let ψ_hat : ℝ × ℝ → ℝ × ℝ := fun u => Φ_loc_inv (ψ (Φ_loc u))
  let ψ_hat_inv : ℝ × ℝ → ℝ × ℝ := fun u => Φ_loc_inv (ψ_inv (Φ_loc u))

  have hLift_ψhat : liftStrip2D ψ_hat =
      fun p => liftStrip2D Φ_loc_inv (liftStrip2D ψ (liftStrip2D Φ_loc p)) := by
    funext p
    dsimp only [ψ_hat]
    rw [hLiftComp Φ_loc_inv (fun u => ψ (Φ_loc u)) p, hLiftComp ψ Φ_loc p]

  have hLift_ψhat_inv : liftStrip2D ψ_hat_inv =
      fun p => liftStrip2D Φ_loc_inv (liftStrip2D ψ_inv (liftStrip2D Φ_loc p)) := by
    funext p
    dsimp only [ψ_hat_inv]
    rw [hLiftComp Φ_loc_inv (fun u => ψ_inv (Φ_loc u)) p, hLiftComp ψ_inv Φ_loc p]

  have hPA_ψhat : IsPiecewiseAffineMapOn P_M (liftStrip2D ψ_hat) := by
    rw [hLift_ψhat]
    have hStep1 : IsPiecewiseAffineMapOn P_M (fun p => liftStrip2D ψ (liftStrip2D Φ_loc p)) :=
      hPAOpen.2.1 P_M X_loc (liftStrip2D Φ_loc) (liftStrip2D ψ)
        hComp_PM hComp_Xloc hPL_Φ.2.2.1 hPL_Φ.1 hPL_loc.1
    exact hPAOpen.2.1 P_M X_loc (fun p => liftStrip2D ψ (liftStrip2D Φ_loc p))
      (liftStrip2D Φ_loc_inv) hComp_PM hComp_Xloc
      (hPL_loc.2.2.1.comp hPL_Φ.2.2.1) hStep1 hPL_Φ.2.1

  have hPA_ψhat_inv : IsPiecewiseAffineMapOn P_M (liftStrip2D ψ_hat_inv) := by
    rw [hLift_ψhat_inv]
    have hStep1 : IsPiecewiseAffineMapOn P_M (fun p => liftStrip2D ψ_inv (liftStrip2D Φ_loc p)) :=
      hPAOpen.2.1 P_M X_loc (liftStrip2D Φ_loc) (liftStrip2D ψ_inv)
        hComp_PM hComp_Xloc hPL_Φ.2.2.1 hPL_Φ.1 hPL_loc.2.1
    exact hPAOpen.2.1 P_M X_loc (fun p => liftStrip2D ψ_inv (liftStrip2D Φ_loc p))
      (liftStrip2D Φ_loc_inv) hComp_PM hComp_Xloc
      (hPL_loc.2.2.2.1.comp hPL_Φ.2.2.1) hStep1 hPL_Φ.2.1

  have hPL_ψhat : IsPLHomeoOn P_M P_M (liftStrip2D ψ_hat) (liftStrip2D ψ_hat_inv) := by
    refine ⟨hPA_ψhat, hPA_ψhat_inv, ?_, ?_, ?_, ?_⟩
    · rw [hLift_ψhat]
      exact hPL_Φ.2.2.2.1.comp (hPL_loc.2.2.1.comp hPL_Φ.2.2.1)
    · rw [hLift_ψhat_inv]
      exact hPL_Φ.2.2.2.1.comp (hPL_loc.2.2.2.1.comp hPL_Φ.2.2.1)
    · intro p hp
      rw [hLift_ψhat, hLift_ψhat_inv]
      dsimp only
      have hpX : liftStrip2D Φ_loc p ∈ X_loc := hPL_Φ.2.2.1 hp
      have hpψ : liftStrip2D ψ (liftStrip2D Φ_loc p) ∈ X_loc := hPL_loc.2.2.1 hpX
      rw [hPL_Φ.2.2.2.2.2 _ hpψ, hPL_loc.2.2.2.2.1 _ hpX, hPL_Φ.2.2.2.2.1 p hp]
    · intro p hp
      rw [hLift_ψhat, hLift_ψhat_inv]
      dsimp only
      have hpX : liftStrip2D Φ_loc p ∈ X_loc := hPL_Φ.2.2.1 hp
      have hpψ : liftStrip2D ψ_inv (liftStrip2D Φ_loc p) ∈ X_loc := hPL_loc.2.2.2.1 hpX
      rw [hPL_Φ.2.2.2.2.2 _ hpψ, hPL_loc.2.2.2.2.2 _ hpX, hPL_Φ.2.2.2.2.1 p hp]

  have hFix_ψhat : ∀ u ∈ polyEdgeSet2D (parabolaPoly M), ψ_hat u = u := by
    intro u hu
    have huC : u ∈ C_M := hSubEdge_CM hu
    have hΦu_edge : Φ_loc u ∈ polyEdgeSet2D Q_loc := by
      rw [← hImgEdge_Φ]
      exact Set.mem_image_of_mem Φ_loc hu
    dsimp only [ψ_hat]
    rw [hFix_loc (Φ_loc u) hΦu_edge]
    exact hLeft_Φ u huC

  obtain ⟨H_hat, H_hat_inv, hPL_Hhat, hLvl_Hhat, hFixEdge_Hhat, hEnd_Hhat⟩ :=
    parabola_prism_alexander_cone_homeo M hSimp.1 ψ_hat ψ_hat_inv hPL_ψhat hFix_ψhat

  let H_loc : R3 → R3 := fun p => liftStrip2D Φ_loc (H_hat (liftStrip2D Φ_loc_inv p))
  let H_loc_inv : R3 → R3 := fun p => liftStrip2D Φ_loc (H_hat_inv (liftStrip2D Φ_loc_inv p))

  have hPA_Hloc : IsPiecewiseAffineMapOn X_loc H_loc := by
    have hStep1 : IsPiecewiseAffineMapOn X_loc (fun p => H_hat (liftStrip2D Φ_loc_inv p)) :=
      hPAOpen.2.1 X_loc P_M (liftStrip2D Φ_loc_inv) H_hat
        hComp_Xloc hComp_PM hPL_Φ.2.2.2.1 hPL_Φ.2.1 hPL_Hhat.1
    exact hPAOpen.2.1 X_loc P_M (fun p => H_hat (liftStrip2D Φ_loc_inv p)) (liftStrip2D Φ_loc)
      hComp_Xloc hComp_PM (hPL_Hhat.2.2.1.comp hPL_Φ.2.2.2.1) hStep1 hPL_Φ.1

  have hPA_Hloc_inv : IsPiecewiseAffineMapOn X_loc H_loc_inv := by
    have hStep1 : IsPiecewiseAffineMapOn X_loc (fun p => H_hat_inv (liftStrip2D Φ_loc_inv p)) :=
      hPAOpen.2.1 X_loc P_M (liftStrip2D Φ_loc_inv) H_hat_inv
        hComp_Xloc hComp_PM hPL_Φ.2.2.2.1 hPL_Φ.2.1 hPL_Hhat.2.1
    exact hPAOpen.2.1 X_loc P_M (fun p => H_hat_inv (liftStrip2D Φ_loc_inv p)) (liftStrip2D Φ_loc)
      hComp_Xloc hComp_PM (hPL_Hhat.2.2.2.1.comp hPL_Φ.2.2.2.1) hStep1 hPL_Φ.1

  have hMaps_Hloc : Set.MapsTo H_loc X_loc X_loc :=
    hPL_Φ.2.2.1.comp (hPL_Hhat.2.2.1.comp hPL_Φ.2.2.2.1)

  have hMaps_Hloc_inv : Set.MapsTo H_loc_inv X_loc X_loc :=
    hPL_Φ.2.2.1.comp (hPL_Hhat.2.2.2.1.comp hPL_Φ.2.2.2.1)

  have hLeft_Hloc : ∀ p ∈ X_loc, H_loc_inv (H_loc p) = p := by
    intro p hp
    dsimp only [H_loc, H_loc_inv]
    have hpP : liftStrip2D Φ_loc_inv p ∈ P_M := hPL_Φ.2.2.2.1 hp
    have hpH : H_hat (liftStrip2D Φ_loc_inv p) ∈ P_M := hPL_Hhat.2.2.1 hpP
    rw [hPL_Φ.2.2.2.2.1 _ hpH, hPL_Hhat.2.2.2.2.1 _ hpP, hPL_Φ.2.2.2.2.2 p hp]

  have hRight_Hloc : ∀ p ∈ X_loc, H_loc (H_loc_inv p) = p := by
    intro p hp
    dsimp only [H_loc, H_loc_inv]
    have hpP : liftStrip2D Φ_loc_inv p ∈ P_M := hPL_Φ.2.2.2.1 hp
    have hpH : H_hat_inv (liftStrip2D Φ_loc_inv p) ∈ P_M := hPL_Hhat.2.2.2.1 hpP
    rw [hPL_Φ.2.2.2.2.1 _ hpH, hPL_Hhat.2.2.2.2.2 _ hpP, hPL_Φ.2.2.2.2.2 p hp]

  have hLvl_Hloc : ∀ p ∈ X_loc, (H_loc p) 2 = p 2 ∧ (H_loc_inv p) 2 = p 2 := by
    intro p hp
    have hw : liftStrip2D Φ_loc_inv p ∈ P_M := hPL_Φ.2.2.2.1 hp
    obtain ⟨h1, h2⟩ := hLvl_Hhat _ hw
    have hw2 : (liftStrip2D Φ_loc_inv p) 2 = p 2 := rfl
    refine ⟨?_, ?_⟩
    · change (H_hat (liftStrip2D Φ_loc_inv p)) 2 = p 2
      exact h1.trans hw2
    · change (H_hat_inv (liftStrip2D Φ_loc_inv p)) 2 = p 2
      exact h2.trans hw2

  have hFixEdge_Hloc : ∀ p ∈ X_loc, (p 0, p 1) ∈ polyEdgeSet2D Q_loc →
      H_loc p = p ∧ H_loc_inv p = p := by
    intro p hp hp_edge
    rw [← hImgEdge_Φ] at hp_edge
    rcases hp_edge with ⟨u₀, hu₀_edge, hu₀_eq⟩
    have hu₀_CM : u₀ ∈ C_M := hSubEdge_CM hu₀_edge
    have hΦinv_eq : Φ_loc_inv (p 0, p 1) = u₀ := by
      rw [← hu₀_eq]
      exact hLeft_Φ u₀ hu₀_CM
    let w : R3 := liftStrip2D Φ_loc_inv p
    have hw_PM : w ∈ P_M := hPL_Φ.2.2.2.1 hp
    have hw_edge : (w 0, w 1) ∈ polyEdgeSet2D (parabolaPoly M) := by
      have hw01 : (w 0, w 1) = Φ_loc_inv (p 0, p 1) := by
        dsimp only [w, liftStrip2D]
        rw [hMk0, hMk1, Prod.mk.eta]
      rwa [hw01, hΦinv_eq]
    obtain ⟨hwH, hwHinv⟩ := hFixEdge_Hhat w hw_PM hw_edge
    refine ⟨?_, ?_⟩
    · dsimp only [H_loc]
      change liftStrip2D Φ_loc (H_hat w) = p
      rw [hwH]
      exact hPL_Φ.2.2.2.2.2 p hp
    · dsimp only [H_loc_inv]
      change liftStrip2D Φ_loc (H_hat_inv w) = p
      rw [hwHinv]
      exact hPL_Φ.2.2.2.2.2 p hp

  have hEnd0_Hloc : ∀ q ∈ D_loc,
      H_loc (BraidClosure.mkR3 q.1 q.2 0) = liftStrip2D ψ (BraidClosure.mkR3 q.1 q.2 0) := by
    intro q hq
    let u : ℝ × ℝ := Φ_loc_inv q
    have hu_CM : u ∈ C_M := hΦinv_maps q hq
    have hΦu : Φ_loc u = q := hRight_Φ q hq
    have hw_eq : liftStrip2D Φ_loc_inv (BraidClosure.mkR3 q.1 q.2 0) =
        BraidClosure.mkR3 u.1 u.2 0 := by
      dsimp only [liftStrip2D]
      simp only [hMk0, hMk1, hMk2, Prod.mk.eta]
      rfl
    dsimp only [H_loc]
    rw [hw_eq, (hEnd_Hhat u hu_CM).1]
    dsimp only [liftStrip2D, ψ_hat]
    simp only [hMk0, hMk1, hMk2, Prod.mk.eta]
    rw [hΦu, hRight_Φ (ψ q) (hψ_maps q hq)]

  have hEnd1_Hloc : ∀ q ∈ D_loc,
      H_loc (BraidClosure.mkR3 q.1 q.2 1) = BraidClosure.mkR3 q.1 q.2 1 := by
    intro q hq
    let u : ℝ × ℝ := Φ_loc_inv q
    have hu_CM : u ∈ C_M := hΦinv_maps q hq
    have hΦu : Φ_loc u = q := hRight_Φ q hq
    have hw_eq : liftStrip2D Φ_loc_inv (BraidClosure.mkR3 q.1 q.2 1) =
        BraidClosure.mkR3 u.1 u.2 1 := by
      dsimp only [liftStrip2D]
      simp only [hMk0, hMk1, hMk2, Prod.mk.eta]
      rfl
    dsimp only [H_loc]
    rw [hw_eq, (hEnd_Hhat u hu_CM).2]
    dsimp only [liftStrip2D]
    simp only [hMk0, hMk1, hMk2, Prod.mk.eta]
    rw [hΦu]

  obtain ⟨hD_bnds, hComp_slab, hPart_slab, hReg_Wext, hDisj_XW⟩ :=
    unit_box_polygon_complement_regular_closed hWind a₀ Q_loc tris_loc hSimp hTri_loc hBnds

  have hSubEq : stripSlab3 a₀ (a₀ + 1) \ ((liftStrip2D Φ_loc) '' interior K_M) = W_ext := by
    rw [hIntImg_KM]
    ext p
    constructor
    · rintro ⟨hp_slab, hp_not⟩
      refine ⟨hp_slab, ?_⟩
      intro hp_in
      apply hp_not
      exact ⟨hp_in, ⟨by linarith [hp_slab.2.2.2.1], by linarith [hp_slab.2.2.2.2]⟩⟩
    · rintro ⟨hp_slab, hp_not⟩
      refine ⟨hp_slab, ?_⟩
      rintro ⟨hp_in, _⟩
      exact hp_not hp_in

  have hSub_raw := hPAOpen.2.2.2 (stripSlab3 a₀ (a₀ + 1)) K_M K_M
    [boxPolyCell (BraidClosure.mkR3 a₀ (-(3 / 16)) 0) (BraidClosure.mkR3 (a₀ + 1) (3 / 16) 1)]
    cells_KM (liftStrip2D Φ_loc)
    hComp_slab hPart_slab hComp_KM hPA_ΦKM hInj_ΦKM hComp_KM Set.Subset.rfl hPart_KM
    (by rw [hSubEq]; exact hReg_Wext)
  rw [hSubEq] at hSub_raw
  obtain ⟨hComp_Wext, cells_Wext, hPart_Wext⟩ := hSub_raw

  have hPA_id_Wext : IsPiecewiseAffineMapOn W_ext id :=
    ⟨continuousOn_id, cells_Wext, hPart_Wext, fun _ _ => ⟨AffineMap.id ℝ R3, fun _ _ => rfl⟩⟩

  have hUnion_slab : X_loc ∪ W_ext = stripSlab3 a₀ (a₀ + 1) := by
    ext p
    constructor
    · rintro (hpX | hpW)
      · obtain ⟨hlo, hhi, hz⟩ := hD_bnds (p 0, p 1) hpX.1
        exact ⟨le_of_lt hlo, le_of_lt hhi, le_of_lt hz, hpX.2.1, hpX.2.2⟩
      · exact hpW.1
    · intro hp
      by_cases hD : (p 0, p 1) ∈ D_loc
      · exact Or.inl ⟨hD, hp.2.2.2.1, hp.2.2.2.2⟩
      · exact Or.inr ⟨hp, fun hm => hD hm.1⟩

  let shVec : ℤ → R3 := fun k => BraidClosure.mkR3 (k : ℝ) 0 0
  let e₀ : R3 := BraidClosure.mkR3 1 0 0

  have hSubSh0 : ∀ (k : ℤ) (p : R3), (p - shVec k) 0 = p 0 - (k : ℝ) := fun _ _ => rfl
  have hSubSh1 : ∀ (k : ℤ) (p : R3), (p - shVec k) 1 = p 1 := fun k p => sub_zero (p 1)
  have hSubSh2 : ∀ (k : ℤ) (p : R3), (p - shVec k) 2 = p 2 := fun k p => sub_zero (p 2)
  have hAddSh0 : ∀ (k : ℤ) (p : R3), (p + shVec k) 0 = p 0 + (k : ℝ) := fun _ _ => rfl
  have hAddSh1 : ∀ (k : ℤ) (p : R3), (p + shVec k) 1 = p 1 := fun k p => add_zero (p 1)
  have hAddSh2 : ∀ (k : ℤ) (p : R3), (p + shVec k) 2 = p 2 := fun k p => add_zero (p 2)

  have hShZeroSub : ∀ p : R3, p - shVec 0 = p := by
    intro p
    apply hR3_ext
    · change p 0 - ((0 : ℤ) : ℝ) = p 0; push_cast; ring
    · exact sub_zero (p 1)
    · exact sub_zero (p 2)

  have hShZeroAdd : ∀ p : R3, p + shVec 0 = p := by
    intro p
    apply hR3_ext
    · change p 0 + ((0 : ℤ) : ℝ) = p 0; push_cast; ring
    · exact add_zero (p 1)
    · exact add_zero (p 2)

  have hShAddSub : ∀ (k : ℤ) (p : R3), (p + shVec k) - shVec k = p := by
    intro k p
    apply hR3_ext
    · change (p 0 + (k : ℝ)) - (k : ℝ) = p 0; ring
    · change (p 1 + 0) - 0 = p 1; ring
    · change (p 2 + 0) - 0 = p 2; ring

  have hShSubAdd : ∀ (k : ℤ) (p : R3), (p - shVec k) + shVec k = p := by
    intro k p
    apply hR3_ext
    · change (p 0 - (k : ℝ)) + (k : ℝ) = p 0; ring
    · change (p 1 - 0) + 0 = p 1; ring
    · change (p 2 - 0) + 0 = p 2; ring

  have hShStepSub : ∀ (k : ℤ) (p : R3), (p + e₀) - shVec (k + 1) = p - shVec k := by
    intro k p
    apply hR3_ext
    · change (p 0 + 1) - ((k + 1 : ℤ) : ℝ) = p 0 - (k : ℝ); push_cast; ring
    · change (p 1 + 0) - 0 = p 1 - 0; ring
    · change (p 2 + 0) - 0 = p 2 - 0; ring

  have hShStepAdd : ∀ (k : ℤ) (p : R3), p + shVec (k + 1) = (p + shVec k) + e₀ := by
    intro k p
    apply hR3_ext
    · change p 0 + ((k + 1 : ℤ) : ℝ) = (p 0 + (k : ℝ)) + 1; push_cast; ring
    · change p 1 + 0 = (p 1 + 0) + 0; ring
    · change p 2 + 0 = (p 2 + 0) + 0; ring

  let ψ_ext : ℝ × ℝ → ℝ × ℝ := fun p =>
    let k : ℤ := Int.floor (p.1 - a₀)
    let q : ℝ × ℝ := (p.1 - (k : ℝ), p.2)
    if q ∈ D_loc then ((ψ q).1 + (k : ℝ), (ψ q).2) else p

  let ψ_ext_inv : ℝ × ℝ → ℝ × ℝ := fun p =>
    let k : ℤ := Int.floor (p.1 - a₀)
    let q : ℝ × ℝ := (p.1 - (k : ℝ), p.2)
    if q ∈ D_loc then ((ψ_inv q).1 + (k : ℝ), (ψ_inv q).2) else p

  let H_ext : R3 → R3 := fun p =>
    let k : ℤ := Int.floor (p 0 - a₀)
    let q : R3 := p - shVec k
    if q ∈ X_loc then H_loc q + shVec k else p

  let H_ext_inv : R3 → R3 := fun p =>
    let k : ℤ := Int.floor (p 0 - a₀)
    let q : R3 := p - shVec k
    if q ∈ X_loc then H_loc_inv q + shVec k else p

  have hFloorInD : ∀ (k : ℤ), ∀ q ∈ D_loc, Int.floor ((q.1 + (k : ℝ)) - a₀) = k := by
    intro k q hq
    obtain ⟨hlo, hhi, _⟩ := hD_bnds q hq
    rw [Int.floor_eq_iff]
    exact ⟨by linarith, by linarith⟩

  have hEval_ψext_in : ∀ (k : ℤ), ∀ q ∈ D_loc,
      ψ_ext (q.1 + (k : ℝ), q.2) = ((ψ q).1 + (k : ℝ), (ψ q).2) := by
    intro k q hq
    have hfl := hFloorInD k q hq
    have hsub : (q.1 + (k : ℝ)) - (k : ℝ) = q.1 := by ring
    dsimp only [ψ_ext]
    rw [hfl, hsub, Prod.mk.eta, if_pos hq]

  have hEval_ψext_inv_in : ∀ (k : ℤ), ∀ q ∈ D_loc,
      ψ_ext_inv (q.1 + (k : ℝ), q.2) = ((ψ_inv q).1 + (k : ℝ), (ψ_inv q).2) := by
    intro k q hq
    have hfl := hFloorInD k q hq
    have hsub : (q.1 + (k : ℝ)) - (k : ℝ) = q.1 := by ring
    dsimp only [ψ_ext_inv]
    rw [hfl, hsub, Prod.mk.eta, if_pos hq]

  have hEval_ψext_out : ∀ p : ℝ × ℝ, (∀ k : ℤ, (p.1 - (k : ℝ), p.2) ∉ D_loc) → ψ_ext p = p := by
    intro p hout
    dsimp only [ψ_ext]
    exact if_neg (hout (Int.floor (p.1 - a₀)))

  have hEval_Hext_in : ∀ (k : ℤ), ∀ q ∈ X_loc,
      H_ext (q + shVec k) = H_loc q + shVec k := by
    intro k q hq
    have hfl : Int.floor ((q + shVec k) 0 - a₀) = k := hFloorInD k (q 0, q 1) hq.1
    dsimp only [H_ext]
    rw [hfl, hShAddSub k q, if_pos hq]

  have hEval_Hext_inv_in : ∀ (k : ℤ), ∀ q ∈ X_loc,
      H_ext_inv (q + shVec k) = H_loc_inv q + shVec k := by
    intro k q hq
    have hfl : Int.floor ((q + shVec k) 0 - a₀) = k := hFloorInD k (q 0, q 1) hq.1
    dsimp only [H_ext_inv]
    rw [hfl, hShAddSub k q, if_pos hq]

  have hPer_ψext : ∀ θ z : ℝ, ψ_ext (θ + 1, z) = ((ψ_ext (θ, z)).1 + 1, (ψ_ext (θ, z)).2) := by
    intro θ z
    have hfl : Int.floor ((θ + 1) - a₀) = Int.floor (θ - a₀) + 1 := by
      rw [show (θ + 1) - a₀ = (θ - a₀) + 1 by ring]
      exact Int.floor_add_one (θ - a₀)
    let k : ℤ := Int.floor (θ - a₀)
    have hsub : (θ + 1) - ((k + 1 : ℤ) : ℝ) = θ - (k : ℝ) := by push_cast; ring
    dsimp only [ψ_ext]
    rw [hfl, hsub]
    by_cases hq : (θ - (k : ℝ), z) ∈ D_loc
    · rw [if_pos hq, if_pos hq]
      refine Prod.ext ?_ rfl
      dsimp only
      push_cast
      ring
    · rw [if_neg hq, if_neg hq]

  have hPer_ψext_inv : ∀ θ z : ℝ,
      ψ_ext_inv (θ + 1, z) = ((ψ_ext_inv (θ, z)).1 + 1, (ψ_ext_inv (θ, z)).2) := by
    intro θ z
    have hfl : Int.floor ((θ + 1) - a₀) = Int.floor (θ - a₀) + 1 := by
      rw [show (θ + 1) - a₀ = (θ - a₀) + 1 by ring]
      exact Int.floor_add_one (θ - a₀)
    let k : ℤ := Int.floor (θ - a₀)
    have hsub : (θ + 1) - ((k + 1 : ℤ) : ℝ) = θ - (k : ℝ) := by push_cast; ring
    dsimp only [ψ_ext_inv]
    rw [hfl, hsub]
    by_cases hq : (θ - (k : ℝ), z) ∈ D_loc
    · rw [if_pos hq, if_pos hq]
      refine Prod.ext ?_ rfl
      dsimp only
      push_cast
      ring
    · rw [if_neg hq, if_neg hq]

  have hPer_lift_ψext : ∀ p : R3, liftStrip2D ψ_ext (p + e₀) = liftStrip2D ψ_ext p + e₀ := by
    intro p
    have hp0 : (p + e₀) 0 = p 0 + 1 := rfl
    have hp1 : (p + e₀) 1 = p 1 := add_zero (p 1)
    have hp2 : (p + e₀) 2 = p 2 := add_zero (p 2)
    unfold liftStrip2D
    rw [hp0, hp1, hp2, hPer_ψext (p 0) (p 1)]
    apply hR3_ext
    · rfl
    · exact (add_zero _).symm
    · exact (add_zero _).symm

  have hPer_lift_ψext_inv : ∀ p : R3,
      liftStrip2D ψ_ext_inv (p + e₀) = liftStrip2D ψ_ext_inv p + e₀ := by
    intro p
    have hp0 : (p + e₀) 0 = p 0 + 1 := rfl
    have hp1 : (p + e₀) 1 = p 1 := add_zero (p 1)
    have hp2 : (p + e₀) 2 = p 2 := add_zero (p 2)
    unfold liftStrip2D
    rw [hp0, hp1, hp2, hPer_ψext_inv (p 0) (p 1)]
    apply hR3_ext
    · rfl
    · exact (add_zero _).symm
    · exact (add_zero _).symm

  have hPer_Hext : ∀ p : R3, H_ext (p + e₀) = H_ext p + e₀ := by
    intro p
    have hfl : Int.floor ((p + e₀) 0 - a₀) = Int.floor (p 0 - a₀) + 1 := by
      have hp0 : (p + e₀) 0 - a₀ = (p 0 - a₀) + 1 := by
        change (p 0 + 1) - a₀ = (p 0 - a₀) + 1; ring
      rw [hp0]
      exact Int.floor_add_one (p 0 - a₀)
    let k : ℤ := Int.floor (p 0 - a₀)
    dsimp only [H_ext]
    rw [hfl, hShStepSub k p]
    by_cases hq : p - shVec k ∈ X_loc
    · rw [if_pos hq, if_pos hq, hShStepAdd k (H_loc (p - shVec k))]
    · rw [if_neg hq, if_neg hq]

  have hPer_Hext_inv : ∀ p : R3, H_ext_inv (p + e₀) = H_ext_inv p + e₀ := by
    intro p
    have hfl : Int.floor ((p + e₀) 0 - a₀) = Int.floor (p 0 - a₀) + 1 := by
      have hp0 : (p + e₀) 0 - a₀ = (p 0 - a₀) + 1 := by
        change (p 0 + 1) - a₀ = (p 0 - a₀) + 1; ring
      rw [hp0]
      exact Int.floor_add_one (p 0 - a₀)
    let k : ℤ := Int.floor (p 0 - a₀)
    dsimp only [H_ext_inv]
    rw [hfl, hShStepSub k p]
    by_cases hq : p - shVec k ∈ X_loc
    · rw [if_pos hq, if_pos hq, hShStepAdd k (H_loc_inv (p - shVec k))]
    · rw [if_neg hq, if_neg hq]

  have hEqOn_Xloc : ∀ p ∈ X_loc,
      liftStrip2D ψ_ext p = liftStrip2D ψ p ∧
      liftStrip2D ψ_ext_inv p = liftStrip2D ψ_inv p ∧
      H_ext p = H_loc p ∧
      H_ext_inv p = H_loc_inv p := by
    intro p hp
    have hψ0 : ψ_ext (p 0, p 1) = ψ (p 0, p 1) := by
      have h := hEval_ψext_in 0 (p 0, p 1) hp.1
      simpa only [Int.cast_zero, add_zero, Prod.mk.eta] using h
    have hψinv0 : ψ_ext_inv (p 0, p 1) = ψ_inv (p 0, p 1) := by
      have h := hEval_ψext_inv_in 0 (p 0, p 1) hp.1
      simpa only [Int.cast_zero, add_zero, Prod.mk.eta] using h
    have hH0 : H_ext p = H_loc p := by
      have h := hEval_Hext_in 0 p hp
      rwa [hShZeroAdd p, hShZeroAdd (H_loc p)] at h
    have hHinv0 : H_ext_inv p = H_loc_inv p := by
      have h := hEval_Hext_inv_in 0 p hp
      rwa [hShZeroAdd p, hShZeroAdd (H_loc_inv p)] at h
    refine ⟨?_, ?_, hH0, hHinv0⟩
    · unfold liftStrip2D; rw [hψ0]
    · unfold liftStrip2D; rw [hψinv0]

  have hEqOn_Wext : ∀ p ∈ W_ext,
      liftStrip2D ψ_ext p = p ∧
      liftStrip2D ψ_ext_inv p = p ∧
      H_ext p = p ∧
      H_ext_inv p = p := by
    intro p hp
    rcases lt_or_eq_of_le hp.1.2.1 with hlt | heq
    · have hfl0 : Int.floor (p 0 - a₀) = 0 := by
        rw [Int.floor_eq_iff]
        exact ⟨by push_cast; linarith [hp.1.1], by push_cast; linarith⟩
      by_cases hD : (p 0, p 1) ∈ D_loc
      · have hEdge : (p 0, p 1) ∈ polyEdgeSet2D Q_loc := by
          by_contra hnot
          exact hp.2 ⟨hD, hnot⟩
        have hpX : p ∈ X_loc := ⟨hD, hp.1.2.2.2.1, hp.1.2.2.2.2⟩
        obtain ⟨he1, he2, he3, he4⟩ := hEqOn_Xloc p hpX
        obtain ⟨hfH, hfHinv⟩ := hFixEdge_Hloc p hpX hEdge
        exact ⟨he1.trans (hLiftId ψ p (hFix_loc _ hEdge)),
          he2.trans (hLiftId ψ_inv p (hFix_loc_inv _ hEdge)),
          he3.trans hfH,
          he4.trans hfHinv⟩
      · have hnotX : p - shVec 0 ∉ X_loc := by
          rw [hShZeroSub p]
          exact fun hx => hD hx.1
        have hψ_id : ψ_ext (p 0, p 1) = (p 0, p 1) := by
          dsimp only [ψ_ext]
          rw [hfl0]
          simpa only [Int.cast_zero, sub_zero] using (if_neg hD :
            (if (p 0, p 1) ∈ D_loc then ((ψ (p 0, p 1)).1 + (0 : ℝ), (ψ (p 0, p 1)).2)
             else (p 0, p 1)) = (p 0, p 1))
        have hψinv_id : ψ_ext_inv (p 0, p 1) = (p 0, p 1) := by
          dsimp only [ψ_ext_inv]
          rw [hfl0]
          simpa only [Int.cast_zero, sub_zero] using (if_neg hD :
            (if (p 0, p 1) ∈ D_loc then ((ψ_inv (p 0, p 1)).1 + (0 : ℝ), (ψ_inv (p 0, p 1)).2)
             else (p 0, p 1)) = (p 0, p 1))
        have hH_id : H_ext p = p := by
          dsimp only [H_ext]
          rw [hfl0, if_neg hnotX]
        have hHinv_id : H_ext_inv p = p := by
          dsimp only [H_ext_inv]
          rw [hfl0, if_neg hnotX]
        exact ⟨hLiftId ψ_ext p hψ_id, hLiftId ψ_ext_inv p hψinv_id, hH_id, hHinv_id⟩
    · have hfl1 : Int.floor (p 0 - a₀) = 1 := by
        rw [heq, show (a₀ + 1) - a₀ = 1 by ring]
        exact Int.floor_one
      have hsub1 : p 0 - ((1 : ℤ) : ℝ) = a₀ := by rw [heq]; push_cast; ring
      have hnotD : (a₀, p 1) ∉ D_loc := by
        intro hin
        linarith [(hD_bnds (a₀, p 1) hin).1]
      have hnotX : p - shVec 1 ∉ X_loc := by
        intro hx
        have h01 : ((p - shVec 1) 0, (p - shVec 1) 1) = (a₀, p 1) := by
          rw [hSubSh0, hSubSh1, hsub1]
        exact hnotD (h01 ▸ hx.1)
      have hψ_id : ψ_ext (p 0, p 1) = (p 0, p 1) := by
        dsimp only [ψ_ext]
        rw [hfl1, hsub1, if_neg hnotD]
      have hψinv_id : ψ_ext_inv (p 0, p 1) = (p 0, p 1) := by
        dsimp only [ψ_ext_inv]
        rw [hfl1, hsub1, if_neg hnotD]
      have hH_id : H_ext p = p := by
        dsimp only [H_ext]
        rw [hfl1, if_neg hnotX]
      have hHinv_id : H_ext_inv p = p := by
        dsimp only [H_ext_inv]
        rw [hfl1, if_neg hnotX]
      exact ⟨hLiftId ψ_ext p hψ_id, hLiftId ψ_ext_inv p hψinv_id, hH_id, hHinv_id⟩

  have hPA_ψext_unit : IsPiecewiseAffineMapOn (stripSlab3 a₀ (a₀ + 1)) (liftStrip2D ψ_ext) := by
    rw [← hUnion_slab]
    exact hPastePA hComp_Xloc.isClosed hComp_Wext.isClosed hDisj_XW
      hPL_loc.1 hPA_id_Wext (fun p hp => (hEqOn_Xloc p hp).1) (fun p hp => (hEqOn_Wext p hp).1)

  have hPA_ψext_inv_unit :
      IsPiecewiseAffineMapOn (stripSlab3 a₀ (a₀ + 1)) (liftStrip2D ψ_ext_inv) := by
    rw [← hUnion_slab]
    exact hPastePA hComp_Xloc.isClosed hComp_Wext.isClosed hDisj_XW
      hPL_loc.2.1 hPA_id_Wext (fun p hp => (hEqOn_Xloc p hp).2.1)
      (fun p hp => (hEqOn_Wext p hp).2.1)

  have hPA_Hext_unit : IsPiecewiseAffineMapOn (stripSlab3 a₀ (a₀ + 1)) H_ext := by
    rw [← hUnion_slab]
    exact hPastePA hComp_Xloc.isClosed hComp_Wext.isClosed hDisj_XW
      hPA_Hloc hPA_id_Wext (fun p hp => (hEqOn_Xloc p hp).2.2.1)
      (fun p hp => (hEqOn_Wext p hp).2.2.1)

  have hPA_Hext_inv_unit : IsPiecewiseAffineMapOn (stripSlab3 a₀ (a₀ + 1)) H_ext_inv := by
    rw [← hUnion_slab]
    exact hPastePA hComp_Xloc.isClosed hComp_Wext.isClosed hDisj_XW
      hPA_Hloc_inv hPA_id_Wext (fun p hp => (hEqOn_Xloc p hp).2.2.2)
      (fun p hp => (hEqOn_Wext p hp).2.2.2)

  have hNotD_bdry : ∀ (x z : ℝ), |z| = 3 / 16 → (x, z) ∉ D_loc := by
    intro x z hz hin
    have hlt := (hD_bnds (x, z) hin).2.2
    dsimp only at hlt
    linarith

  have hPL_ψext : IsZEquivStripPL2D ψ_ext ψ_ext_inv := by
    refine ⟨?_, ?_, ?_, ?_, hPer_ψext, hPer_ψext_inv, ?_,
      hSlabUpg a₀ (liftStrip2D ψ_ext) hPA_ψext_unit hPer_lift_ψext 0 1 zero_lt_one,
      hSlabUpg a₀ (liftStrip2D ψ_ext_inv) hPA_ψext_inv_unit hPer_lift_ψext_inv 0 1 zero_lt_one⟩
    · intro θ z hz
      let k : ℤ := Int.floor (θ - a₀)
      dsimp only [ψ_ext]
      by_cases hq : (θ - (k : ℝ), z) ∈ D_loc
      · rw [if_pos hq]
        exact le_of_lt (hD_bnds _ (hψ_maps _ hq)).2.2
      · rw [if_neg hq]
        exact hz
    · intro θ z hz
      let k : ℤ := Int.floor (θ - a₀)
      dsimp only [ψ_ext_inv]
      by_cases hq : (θ - (k : ℝ), z) ∈ D_loc
      · rw [if_pos hq]
        exact le_of_lt (hD_bnds _ (hψinv_maps _ hq)).2.2
      · rw [if_neg hq]
        exact hz
    · intro θ z _
      let k : ℤ := Int.floor (θ - a₀)
      let q : ℝ × ℝ := (θ - (k : ℝ), z)
      by_cases hq : q ∈ D_loc
      · have h1 : ψ_ext (θ, z) = ((ψ q).1 + (k : ℝ), (ψ q).2) := by
          dsimp only [ψ_ext]
          exact if_pos hq
        rw [h1, hEval_ψext_inv_in k (ψ q) (hψ_maps q hq), hψ_left q hq]
        exact Prod.ext (by dsimp only [q]; ring) rfl
      · have h1 : ψ_ext (θ, z) = (θ, z) := by dsimp only [ψ_ext]; exact if_neg hq
        have h2 : ψ_ext_inv (θ, z) = (θ, z) := by dsimp only [ψ_ext_inv]; exact if_neg hq
        rw [h1, h2]
    · intro θ z _
      let k : ℤ := Int.floor (θ - a₀)
      let q : ℝ × ℝ := (θ - (k : ℝ), z)
      by_cases hq : q ∈ D_loc
      · have h1 : ψ_ext_inv (θ, z) = ((ψ_inv q).1 + (k : ℝ), (ψ_inv q).2) := by
          dsimp only [ψ_ext_inv]
          exact if_pos hq
        rw [h1, hEval_ψext_in k (ψ_inv q) (hψinv_maps q hq), hψ_right q hq]
        exact Prod.ext (by dsimp only [q]; ring) rfl
      · have h1 : ψ_ext_inv (θ, z) = (θ, z) := by dsimp only [ψ_ext_inv]; exact if_neg hq
        have h2 : ψ_ext (θ, z) = (θ, z) := by dsimp only [ψ_ext]; exact if_neg hq
        rw [h1, h2]
    · intro θ
      refine ⟨?_, ?_⟩
      · exact hEval_ψext_out (θ, -(3 / 16))
          (fun k => hNotD_bdry (θ - (k : ℝ)) (-(3 / 16)) (by norm_num))
      · exact hEval_ψext_out (θ, 3 / 16)
          (fun k => hNotD_bdry (θ - (k : ℝ)) (3 / 16) (by norm_num))

  have hConc_ψext : IsZEquivStripConcordant ψ_ext ψ_ext_inv := by
    refine ⟨H_ext, H_ext_inv, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      exact ⟨hSlabUpg a₀ H_ext hPA_Hext_unit hPer_Hext a b hab,
        hSlabUpg a₀ H_ext_inv hPA_Hext_inv_unit hPer_Hext_inv a b hab⟩
    · intro p hp1 hp2
      let k : ℤ := Int.floor (p 0 - a₀)
      let q : R3 := p - shVec k
      have hH_props : |(H_ext p) 1| ≤ 3 / 16 ∧ (H_ext p) 2 = p 2 ∧ H_ext_inv (H_ext p) = p := by
        by_cases hq : q ∈ X_loc
        · have hHp : H_ext p = H_loc q + shVec k := by dsimp only [H_ext]; exact if_pos hq
          have hHq_mem : H_loc q ∈ X_loc := hMaps_Hloc hq
          have h1 : |(H_ext p) 1| ≤ 3 / 16 := by
            rw [hHp, hAddSh1]
            exact le_of_lt (hD_bnds _ hHq_mem.1).2.2
          have h2 : (H_ext p) 2 = p 2 := by
            rw [hHp, hAddSh2, (hLvl_Hloc q hq).1]
            exact hSubSh2 k p
          have h3 : H_ext_inv (H_ext p) = p := by
            rw [hHp, hEval_Hext_inv_in k (H_loc q) hHq_mem, hLeft_Hloc q hq]
            exact hShSubAdd k p
          exact ⟨h1, h2, h3⟩
        · have hHp : H_ext p = p := by dsimp only [H_ext]; exact if_neg hq
          have hHinvp : H_ext_inv p = p := by dsimp only [H_ext_inv]; exact if_neg hq
          rw [hHp]
          exact ⟨hp1, rfl, hHinvp⟩
      have hHinv_props :
          |(H_ext_inv p) 1| ≤ 3 / 16 ∧ (H_ext_inv p) 2 = p 2 ∧ H_ext (H_ext_inv p) = p := by
        by_cases hq : q ∈ X_loc
        · have hHinvp : H_ext_inv p = H_loc_inv q + shVec k := by
            dsimp only [H_ext_inv]; exact if_pos hq
          have hHq_mem : H_loc_inv q ∈ X_loc := hMaps_Hloc_inv hq
          have h1 : |(H_ext_inv p) 1| ≤ 3 / 16 := by
            rw [hHinvp, hAddSh1]
            exact le_of_lt (hD_bnds _ hHq_mem.1).2.2
          have h2 : (H_ext_inv p) 2 = p 2 := by
            rw [hHinvp, hAddSh2, (hLvl_Hloc q hq).2]
            exact hSubSh2 k p
          have h3 : H_ext (H_ext_inv p) = p := by
            rw [hHinvp, hEval_Hext_in k (H_loc_inv q) hHq_mem, hRight_Hloc q hq]
            exact hShSubAdd k p
          exact ⟨h1, h2, h3⟩
        · have hHinvp : H_ext_inv p = p := by dsimp only [H_ext_inv]; exact if_neg hq
          have hHp : H_ext p = p := by dsimp only [H_ext]; exact if_neg hq
          rw [hHinvp]
          exact ⟨hp1, rfl, hHp⟩
      exact ⟨hH_props.1, hH_props.2.1, hHinv_props.1, hHinv_props.2.1,
        hH_props.2.2, hHinv_props.2.2⟩
    · intro p
      exact ⟨hPer_Hext p, hPer_Hext_inv p⟩
    · intro θ s _
      refine ⟨?_, ?_⟩
      · let p := BraidClosure.mkR3 θ (-(3 / 16)) s
        let k : ℤ := Int.floor (p 0 - a₀)
        have hnotX : p - shVec k ∉ X_loc := by
          intro hx
          have h01 : ((p - shVec k) 0, (p - shVec k) 1) = (θ - (k : ℝ), -(3 / 16)) := by
            rw [hSubSh0, hSubSh1]
            rfl
          exact hNotD_bdry (θ - (k : ℝ)) (-(3 / 16)) (by norm_num) (h01 ▸ hx.1)
        dsimp only [H_ext]
        exact if_neg hnotX
      · let p := BraidClosure.mkR3 θ (3 / 16) s
        let k : ℤ := Int.floor (p 0 - a₀)
        have hnotX : p - shVec k ∉ X_loc := by
          intro hx
          have h01 : ((p - shVec k) 0, (p - shVec k) 1) = (θ - (k : ℝ), 3 / 16) := by
            rw [hSubSh0, hSubSh1]
            rfl
          exact hNotD_bdry (θ - (k : ℝ)) (3 / 16) (by norm_num) (h01 ▸ hx.1)
        dsimp only [H_ext]
        exact if_neg hnotX
    · intro θ z _
      refine ⟨?_, ?_⟩
      · let p₀ := BraidClosure.mkR3 θ z 0
        let k : ℤ := Int.floor (θ - a₀)
        let q2 : ℝ × ℝ := (θ - (k : ℝ), z)
        have hq0_eq : p₀ - shVec k = BraidClosure.mkR3 q2.1 q2.2 0 := by
          apply hR3_ext
          · exact hSubSh0 k p₀
          · exact hSubSh1 k p₀
          · exact hSubSh2 k p₀
        have hp0_fl : Int.floor (p₀ 0 - a₀) = k := rfl
        by_cases hqD : q2 ∈ D_loc
        · have hqX : p₀ - shVec k ∈ X_loc := by
            rw [hq0_eq]
            exact ⟨by change (q2.1, q2.2) ∈ D_loc; rwa [Prod.mk.eta], ⟨le_rfl, zero_le_one⟩⟩
          have hH : H_ext p₀ = H_loc (BraidClosure.mkR3 q2.1 q2.2 0) + shVec k := by
            dsimp only [H_ext]
            rw [hp0_fl, if_pos hqX, hq0_eq]
          have hψe : ψ_ext (θ, z) = ((ψ q2).1 + (k : ℝ), (ψ q2).2) := by
            dsimp only [ψ_ext]
            exact if_pos hqD
          rw [hH, hEnd0_Hloc q2 hqD]
          dsimp only [liftStrip2D, p₀]
          simp only [hMk0, hMk1, hMk2, Prod.mk.eta]
          rw [hψe]
          apply hR3_ext
          · rfl
          · exact add_zero _
          · exact add_zero _
        · have hqX : p₀ - shVec k ∉ X_loc := by
            rw [hq0_eq]
            rintro ⟨h1, _⟩
            exact hqD (by simpa only [hMk0, hMk1, Prod.mk.eta] using h1)
          have hH : H_ext p₀ = p₀ := by
            dsimp only [H_ext]
            rw [hp0_fl, if_neg hqX]
          have hψe : ψ_ext (θ, z) = (θ, z) := by
            dsimp only [ψ_ext]
            exact if_neg hqD
          rw [hH]
          exact (hLiftId ψ_ext p₀ hψe).symm
      · let p₁ := BraidClosure.mkR3 θ z 1
        let k : ℤ := Int.floor (θ - a₀)
        let q2 : ℝ × ℝ := (θ - (k : ℝ), z)
        have hq1_eq : p₁ - shVec k = BraidClosure.mkR3 q2.1 q2.2 1 := by
          apply hR3_ext
          · exact hSubSh0 k p₁
          · exact hSubSh1 k p₁
          · exact hSubSh2 k p₁
        have hp1_fl : Int.floor (p₁ 0 - a₀) = k := rfl
        by_cases hqD : q2 ∈ D_loc
        · have hqX : p₁ - shVec k ∈ X_loc := by
            rw [hq1_eq]
            exact ⟨by change (q2.1, q2.2) ∈ D_loc; rwa [Prod.mk.eta], ⟨zero_le_one, le_rfl⟩⟩
          dsimp only [H_ext]
          rw [hp1_fl, if_pos hqX, hq1_eq, hEnd1_Hloc q2 hqD, ← hq1_eq]
          exact hShSubAdd k p₁
        · have hqX : p₁ - shVec k ∉ X_loc := by
            rw [hq1_eq]
            rintro ⟨h1, _⟩
            exact hqD (by simpa only [hMk0, hMk1, Prod.mk.eta] using h1)
          dsimp only [H_ext]
          rw [hp1_fl, if_neg hqX]

  exact ⟨ψ_ext, ψ_ext_inv, hPL_ψext, hConc_ψext, hEval_ψext_in, hEval_ψext_out⟩


theorem cap_base_and_tgt_trapezoid_simple : ∀ (c_star δ : ℝ) (A : List (ℝ × ℝ)),
      IsValidRightCapPushInput c_star δ A →
      let P_dom := capChainDomIn c_star δ A
      let P_tgt := capChainTgtIn c_star δ A
      let B := ccmBasePoly c_star δ A
      let T_tgt := ccmTgtTrapSet c_star δ A
      3 ≤ B.length ∧
      P_dom.length = B.length + 2 ∧
      P_dom.length = P_tgt.length ∧
      IsSimplePoly2D B ∧
      polyEdgeSet2D B = polyEdgeSet2D P_dom ∧
      polyChainSet2D B = polyChainSet2D P_dom ∧
      IsSimplePoly2D P_tgt ∧
      polyEdgeSet2D P_tgt ⊆ T_tgt ∧
      (∀ (hB0 : 0 < B.length) (hBL : B.length - 1 < B.length)
         (hD0 : 0 < P_dom.length) (hDL : P_dom.length - 1 < P_dom.length)
         (hT0 : 0 < P_tgt.length) (hTL : P_tgt.length - 1 < P_tgt.length),
        B[0]'hB0 = P_dom[0]'hD0 ∧
        P_tgt[0]'hT0 = P_dom[0]'hD0 ∧
        B[B.length - 1]'hBL = P_dom[P_dom.length - 1]'hDL ∧
        P_tgt[P_tgt.length - 1]'hTL = P_dom[P_dom.length - 1]'hDL ∧
        (P_dom[0]'hD0).1 = c_star - 2 * δ ∧
        (P_dom[P_dom.length - 1]'hDL).1 = c_star - 2 * δ ∧
        (P_dom[0]'hD0).2 < (P_dom[P_dom.length - 1]'hDL).2) ∧
      (∀ j : ℕ, ∀ hj : j + 1 < B.length, 0 < j →
        c_star < (B[j]'(Nat.lt_of_succ_lt hj)).1 ∧
        (B[j]'(Nat.lt_of_succ_lt hj)).1 < c_star + 1 - 3 * δ) ∧
      (∀ p ∈ B, |p.2| < 3 / 16) ∧
      (∀ j : ℕ, ∀ hj : j + 1 < P_dom.length, 0 < j →
        c_star - δ ≤ (P_dom[j]'(Nat.lt_of_succ_lt hj)).1) ∧
      (∀ j : ℕ, ∀ hj : j + 1 < P_tgt.length, 0 < j →
        (P_tgt[j]'(Nat.lt_of_succ_lt hj)).1 = c_star - δ) :=
by
  classical
  intro c_star δ A hValid P_dom P_tgt B T_tgt

  have hGetD : ∀ (L : List (ℝ × ℝ)) (i : ℕ) (hi : i < L.length),
      L.getD i (0, 0) = L[i]'hi := by
    intro L i hi
    simp [List.getD, hi]

  have hGetIdxEq : ∀ (L : List (ℝ × ℝ)) {a b : ℕ} (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    rintro L a _ ha _ rfl
    rfl

  have hGetListEq : ∀ {L₁ L₂ : List (ℝ × ℝ)} {a : ℕ} (h : L₁ = L₂)
      (h₁ : a < L₁.length) (h₂ : a < L₂.length),
      L₁[a]'h₁ = L₂[a]'h₂ := by
    rintro L₁ _ a rfl _ _
    rfl

  have hModSucc : ∀ {M x : ℕ}, x < M → (x + 1) % M = if x + 1 < M then x + 1 else 0 := by
    intro M x hx
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have heq : x + 1 = M := by omega
      rw [heq, Nat.mod_self]

  
  have hSegUnion : ∀ u w v : ℝ × ℝ, w ∈ segment ℝ u v →
      segment ℝ u w ∪ segment ℝ w v = segment ℝ u v := by
    intro u w v hw
    apply Set.Subset.antisymm
    · exact Set.union_subset
        ((convex_segment u v).segment_subset (left_mem_segment ℝ u v) hw)
        ((convex_segment u v).segment_subset hw (right_mem_segment ℝ u v))
    · rw [segment_eq_image] at hw
      rcases hw with ⟨τ, ⟨hτ0, hτ1⟩, rfl⟩
      intro x hx
      rw [segment_eq_image] at hx
      rcases hx with ⟨s, ⟨hs0, hs1⟩, rfl⟩
      rcases le_or_gt s τ with hsτ | hτs
      · rcases eq_or_lt_of_le hs0 with rfl | hs_pos
        · left
          simpa using left_mem_segment ℝ u ((1 - τ) • u + τ • v)
        · have hτ_pos : 0 < τ := lt_of_lt_of_le hs_pos hsτ
          left
          rw [segment_eq_image]
          refine ⟨s / τ, ⟨div_nonneg hs0 (le_of_lt hτ_pos), (div_le_one hτ_pos).mpr hsτ⟩, ?_⟩
          ext <;> dsimp <;> field_simp [hτ_pos.ne'] <;> ring
      · have h1τ_pos : 0 < 1 - τ := by linarith
        right
        rw [segment_eq_image]
        refine ⟨(s - τ) / (1 - τ),
          ⟨div_nonneg (by linarith) (le_of_lt h1τ_pos), (div_le_one h1τ_pos).mpr (by linarith)⟩, ?_⟩
        ext <;> dsimp <;> field_simp [h1τ_pos.ne'] <;> ring

  
  have hCollinearDrop : ∀ (L₁ L₂ : List (ℝ × ℝ)) (u w v : ℝ × ℝ),
      let Q' := L₁ ++ u :: v :: L₂
      let Q := L₁ ++ u :: w :: v :: L₂
      3 ≤ Q'.length →
      w ∈ segment ℝ u v →
      IsSimplePoly2D Q →
      IsSimplePoly2D Q' ∧
      polyEdgeSet2D Q' = polyEdgeSet2D Q ∧
      polyChainSet2D Q' = polyChainSet2D Q := by
    intro L₁ L₂ u w v Q' Q hLen3 hw hSimpQ
    let p : ℕ := L₁.length
    let N : ℕ := Q'.length
    have hN_val : N = p + L₂.length + 2 := by
      dsimp only [N, Q', p]
      simp only [List.length_append, List.length_cons]
      omega
    have hQ_len : Q.length = N + 1 := by
      dsimp only [Q]
      simp only [List.length_append, List.length_cons]
      omega
    have hp_le : p + 2 ≤ N := by omega

    have hQD_lt : ∀ i, i < p → Q'.getD i (0, 0) = Q.getD i (0, 0) := by
      intro i hi
      rw [hGetD Q' i (by omega), hGetD Q i (by omega)]
      dsimp only [Q', Q]
      have hi' : i < L₁.length := hi
      rw [List.getElem_append_left hi', List.getElem_append_left hi']

    have hQ'D_p : Q'.getD p (0, 0) = u := by
      rw [hGetD Q' p (by omega)]
      dsimp only [Q']
      rw [List.getElem_append_right (le_refl L₁.length)]
      simp

    have hQD_p : Q.getD p (0, 0) = u := by
      rw [hGetD Q p (by omega)]
      dsimp only [Q]
      rw [List.getElem_append_right (le_refl L₁.length)]
      simp

    have hQD_p1 : Q.getD (p + 1) (0, 0) = w := by
      rw [hGetD Q (p + 1) (by omega)]
      dsimp only [Q]
      rw [List.getElem_append_right (by dsimp only [p]; omega)]
      have hidx : p + 1 - L₁.length = 1 := by dsimp only [p]; omega
      exact (hGetIdxEq (u :: w :: v :: L₂) _ (by simp) hidx).trans rfl

    have hQD_p2 : Q.getD (p + 2) (0, 0) = v := by
      rw [hGetD Q (p + 2) (by omega)]
      dsimp only [Q]
      rw [List.getElem_append_right (by dsimp only [p]; omega)]
      have hidx : p + 2 - L₁.length = 2 := by dsimp only [p]; omega
      exact (hGetIdxEq (u :: w :: v :: L₂) _ (by simp) hidx).trans rfl

    have hQ'D_gt : ∀ i, p < i → i < N → Q'.getD i (0, 0) = Q.getD (i + 1) (0, 0) := by
      intro i hip hiN
      rw [hGetD Q' i hiN, hGetD Q (i + 1) (by omega)]
      dsimp only [Q', Q]
      rw [List.getElem_append_right (by dsimp only [p] at hip; omega),
        List.getElem_append_right (by dsimp only [p] at hip; omega)]
      let d : ℕ := i - L₁.length - 1
      have hd : d < (v :: L₂).length := by
        dsimp only [d]
        simp only [List.length_cons]
        omega
      have h1 : (u :: v :: L₂)[i - L₁.length]'(by simp; omega) =
          (u :: v :: L₂)[d + 1]'(by simp only [List.length_cons] at hd ⊢; omega) :=
        hGetIdxEq _ _ _ (by dsimp only [d, p] at hip ⊢; omega)
      have h2 : (u :: w :: v :: L₂)[i + 1 - L₁.length]'(by simp; omega) =
          (u :: w :: v :: L₂)[d + 1 + 1]'(by simp only [List.length_cons] at hd ⊢; omega) :=
        hGetIdxEq _ _ _ (by dsimp only [d, p] at hip ⊢; omega)
      rw [h1, h2]
      simp only [List.getElem_cons_succ]

    have hQ'D_p1 : Q'.getD (p + 1) (0, 0) = v :=
      (hQ'D_gt (p + 1) (by omega) (by omega)).trans hQD_p2

    obtain ⟨_, hNe_Q, hAdj_Q, hDisj_Q⟩ := hSimpQ

    have huv : u ≠ v := by
      have huw : u ≠ w := by
        have h := hNe_Q ⟨p, by omega⟩
        dsimp only at h
        rw [← hGetD Q p (by omega),
          ← hGetD Q ((p + 1) % Q.length) (Nat.mod_lt _ (by omega))] at h
        have hmod : (p + 1) % Q.length = p + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod, hQD_p, hQD_p1] at h
        exact h
      intro heq
      subst heq
      rw [segment_same ℝ u, Set.mem_singleton_iff] at hw
      exact huw hw.symm

    let e' : ℕ → Set (ℝ × ℝ) := fun i =>
      segment ℝ (Q'.getD i (0, 0)) (Q'.getD ((i + 1) % N) (0, 0))
    let e : ℕ → Set (ℝ × ℝ) := fun k =>
      segment ℝ (Q.getD k (0, 0)) (Q.getD ((k + 1) % (N + 1)) (0, 0))
    let fstIdx : ℕ → ℕ := fun i => if i ≤ p then i else i + 1
    let lstIdx : ℕ → ℕ := fun i => if i < p then i else i + 1

    have hfst_lt : ∀ i, i < N → fstIdx i < N + 1 := by
      intro i hi; dsimp only [fstIdx]; split_ifs <;> omega
    have hlst_lt : ∀ i, i < N → lstIdx i < N + 1 := by
      intro i hi; dsimp only [lstIdx]; split_ifs <;> omega

    have hQD_fst : ∀ i, i < N → Q.getD (fstIdx i) (0, 0) = Q'.getD i (0, 0) := by
      intro i hi
      rcases lt_trichotomy i p with hip | rfl | hip
      · have hf : fstIdx i = i := by dsimp only [fstIdx]; split_ifs <;> omega
        rw [hf, hQD_lt i hip]
      · have hf : fstIdx p = p := by dsimp only [fstIdx]; simp
        rw [hf, hQD_p, hQ'D_p]
      · have hf : fstIdx i = i + 1 := by dsimp only [fstIdx]; split_ifs <;> omega
        rw [hf, hQ'D_gt i hip hi]

    have hlst_succ : ∀ i, i < N → (lstIdx i + 1) % (N + 1) = fstIdx ((i + 1) % N) := by
      intro i hi
      rw [hModSucc (hlst_lt i hi), hModSucc hi]
      dsimp only [fstIdx, lstIdx]
      split_ifs <;> omega

    have he'_union : ∀ i, i < N → e' i = e (fstIdx i) ∪ e (lstIdx i) := by
      intro i hi
      by_cases hip : i = p
      · subst hip
        have h1 : (p + 1) % N = p + 1 := Nat.mod_eq_of_lt (by omega)
        have h2 : (p + 1) % (N + 1) = p + 1 := Nat.mod_eq_of_lt (by omega)
        have h3 : (p + 2) % (N + 1) = p + 2 := Nat.mod_eq_of_lt (by omega)
        have hf : fstIdx p = p := by dsimp only [fstIdx]; simp
        have hl : lstIdx p = p + 1 := by dsimp only [lstIdx]; simp
        dsimp only [e', e]
        rw [hf, hl, h1, h2, h3, hQ'D_p, hQ'D_p1, hQD_p, hQD_p1, hQD_p2]
        exact (hSegUnion u w v hw).symm
      · have hfl : fstIdx i = lstIdx i := by dsimp only [fstIdx, lstIdx]; split_ifs <;> omega
        rw [← hfl, Set.union_self]
        dsimp only [e', e]
        have hmod_lt : (i + 1) % N < N := Nat.mod_lt _ (by omega)
        rw [← hQD_fst i hi, ← hQD_fst ((i + 1) % N) hmod_lt, ← hlst_succ i hi, ← hfl]

    have he_seg : ∀ k : Fin Q.length,
        segment ℝ (Q[k.val]'k.isLt)
          (Q[(k.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) = e k.val := by
      rintro ⟨kv, hkv⟩
      dsimp only [e]
      rw [← hGetD Q kv hkv,
        ← hGetD Q ((kv + 1) % Q.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt hkv)), hQ_len]

    have he'_seg : ∀ i : Fin Q'.length,
        segment ℝ (Q'[i.val]'i.isLt)
          (Q'[(i.val + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) = e' i.val := by
      rintro ⟨iv, hiv⟩
      dsimp only [e']
      rw [← hGetD Q' iv hiv,
        ← hGetD Q' ((iv + 1) % Q'.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt hiv))]

    have he_seg2 : ∀ k : Fin Q.length,
        segment ℝ (Q[(k.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
          (Q[(k.val + 2) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) =
          e ((k.val + 1) % (N + 1)) := by
      rintro ⟨kv, hkv⟩
      dsimp only [e]
      rw [← hGetD Q _ (Nat.mod_lt _ (Nat.zero_lt_of_lt hkv)),
        ← hGetD Q _ (Nat.mod_lt _ (Nat.zero_lt_of_lt hkv)), hQ_len]
      congr 2
      simp [Nat.add_assoc]

    have he'_seg2 : ∀ i : Fin Q'.length,
        segment ℝ (Q'[(i.val + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
          (Q'[(i.val + 2) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
          e' ((i.val + 1) % N) := by
      rintro ⟨iv, hiv⟩
      dsimp only [e']
      rw [← hGetD Q' _ (Nat.mod_lt _ (Nat.zero_lt_of_lt hiv)),
        ← hGetD Q' _ (Nat.mod_lt _ (Nat.zero_lt_of_lt hiv))]
      congr 2
      simp [Nat.add_assoc, N]

    have hDisj_e : ∀ a b : ℕ, a < N + 1 → b < N + 1 →
        a ≠ b → (a + 1) % (N + 1) ≠ b → (b + 1) % (N + 1) ≠ a →
        Disjoint (e a) (e b) := by
      intro a b ha hb hab hab1 hba1
      have haQ : a < Q.length := by omega
      have hbQ : b < Q.length := by omega
      have h := hDisj_Q ⟨a, haQ⟩ ⟨b, hbQ⟩ hab
        (by change (a + 1) % Q.length ≠ b; rwa [hQ_len])
        (by change (b + 1) % Q.length ≠ a; rwa [hQ_len])
      rwa [he_seg ⟨a, haQ⟩, he_seg ⟨b, hbQ⟩] at h

    have hAdj_e : ∀ a : ℕ, a < N + 1 →
        e a ∩ e ((a + 1) % (N + 1)) ⊆ {Q.getD ((a + 1) % (N + 1)) (0, 0)} := by
      intro a ha
      have haQ : a < Q.length := by omega
      have h := hAdj_Q ⟨a, haQ⟩
      rw [he_seg ⟨a, haQ⟩, he_seg2 ⟨a, haQ⟩,
        ← hGetD Q ((a + 1) % Q.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt haQ))] at h
      dsimp only at h
      rwa [hQ_len] at h

    have hSimpQ' : IsSimplePoly2D Q' := by
      refine ⟨hLen3, ?_, ?_, ?_⟩
      · rintro ⟨iv, hiv⟩
        dsimp only
        rw [← hGetD Q' iv hiv,
          ← hGetD Q' ((iv + 1) % Q'.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt hiv))]
        change Q'.getD iv (0, 0) ≠ Q'.getD ((iv + 1) % N) (0, 0)
        by_cases hip : iv = p
        · rw [hip, Nat.mod_eq_of_lt (by omega : p + 1 < N), hQ'D_p, hQ'D_p1]
          exact huv
        · have hfl : fstIdx iv = lstIdx iv := by
            dsimp only [fstIdx, lstIdx]; split_ifs <;> omega
          have hmod_lt : (iv + 1) % N < N := Nat.mod_lt _ (by omega)
          rw [← hQD_fst iv hiv, ← hQD_fst ((iv + 1) % N) hmod_lt,
            ← hlst_succ iv hiv, ← hfl]
          have hfQ : fstIdx iv < Q.length := by have := hfst_lt iv hiv; omega
          have h := hNe_Q ⟨fstIdx iv, hfQ⟩
          dsimp only at h
          rw [← hGetD Q (fstIdx iv) hfQ,
            ← hGetD Q ((fstIdx iv + 1) % Q.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt hfQ)),
            hQ_len] at h
          exact h
      · rintro ⟨iv, hiv⟩
        let j : ℕ := (iv + 1) % N
        have hj : j < N := Nat.mod_lt _ (by omega)
        rw [he'_seg ⟨iv, hiv⟩, he'_seg2 ⟨iv, hiv⟩,
          ← hGetD Q' ((iv + 1) % Q'.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt hiv))]
        change e' iv ∩ e' j ⊆ {Q'.getD j (0, 0)}
        rw [he'_union iv hiv, he'_union j hj]
        rintro x ⟨hxi, hxj⟩
        have ha_mem : ∃ a, (a = fstIdx iv ∨ a = lstIdx iv) ∧ x ∈ e a := by
          rcases hxi with h | h
          · exact ⟨fstIdx iv, Or.inl rfl, h⟩
          · exact ⟨lstIdx iv, Or.inr rfl, h⟩
        have hb_mem : ∃ b, (b = fstIdx j ∨ b = lstIdx j) ∧ x ∈ e b := by
          rcases hxj with h | h
          · exact ⟨fstIdx j, Or.inl rfl, h⟩
          · exact ⟨lstIdx j, Or.inr rfl, h⟩
        rcases ha_mem with ⟨a, ha, hxa⟩
        rcases hb_mem with ⟨b, hb, hxb⟩
        have ha_lt : a < N + 1 := by
          rcases ha with rfl | rfl; exact hfst_lt _ hiv; exact hlst_lt _ hiv
        have hb_lt : b < N + 1 := by
          rcases hb with rfl | rfl; exact hfst_lt _ hj; exact hlst_lt _ hj
        by_cases hab : a = lstIdx iv ∧ b = fstIdx j
        · rcases hab with ⟨rfl, rfl⟩
          have hsub := hAdj_e (lstIdx iv) ha_lt ⟨hxa, by rwa [hlst_succ iv hiv]⟩
          rwa [hlst_succ iv hiv, hQD_fst j hj] at hsub
        · have hnonadj : a ≠ b ∧ (a + 1) % (N + 1) ≠ b ∧ (b + 1) % (N + 1) ≠ a := by
            rw [hModSucc ha_lt, hModSucc hb_lt]
            have hj_eq : j = if iv + 1 < N then iv + 1 else 0 := hModSucc hiv
            dsimp only [fstIdx, lstIdx] at ha hb hab
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> split_ifs at * <;> omega
          exact False.elim (Set.disjoint_left.mp
            (hDisj_e a b ha_lt hb_lt hnonadj.1 hnonadj.2.1 hnonadj.2.2) hxa hxb)
      · rintro ⟨iv, hiv⟩ ⟨jv, hjv⟩ hij hij1 hji1
        dsimp only at hij hij1 hji1
        rw [he'_seg ⟨iv, hiv⟩, he'_seg ⟨jv, hjv⟩, he'_union iv hiv, he'_union jv hjv]
        have hPair : ∀ a b, (a = fstIdx iv ∨ a = lstIdx iv) →
            (b = fstIdx jv ∨ b = lstIdx jv) → Disjoint (e a) (e b) := by
          intro a b ha hb
          have ha_lt : a < N + 1 := by
            rcases ha with rfl | rfl; exact hfst_lt _ hiv; exact hlst_lt _ hiv
          have hb_lt : b < N + 1 := by
            rcases hb with rfl | rfl; exact hfst_lt _ hjv; exact hlst_lt _ hjv
          have hnonadj : a ≠ b ∧ (a + 1) % (N + 1) ≠ b ∧ (b + 1) % (N + 1) ≠ a := by
            change (iv + 1) % N ≠ jv at hij1
            change (jv + 1) % N ≠ iv at hji1
            rw [hModSucc hiv] at hij1
            rw [hModSucc hjv] at hji1
            rw [hModSucc ha_lt, hModSucc hb_lt]
            dsimp only [fstIdx, lstIdx] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> split_ifs at * <;> omega
          exact hDisj_e a b ha_lt hb_lt hnonadj.1 hnonadj.2.1 hnonadj.2.2
        exact Disjoint.union_left
          (Disjoint.union_right (hPair _ _ (Or.inl rfl) (Or.inl rfl))
            (hPair _ _ (Or.inl rfl) (Or.inr rfl)))
          (Disjoint.union_right (hPair _ _ (Or.inr rfl) (Or.inl rfl))
            (hPair _ _ (Or.inr rfl) (Or.inr rfl)))

    have hEdgeEq : polyEdgeSet2D Q' = polyEdgeSet2D Q := by
      apply Set.Subset.antisymm
      · intro x hx
        rcases Set.mem_iUnion.mp hx with ⟨i, hi_mem⟩
        rw [he'_seg i, he'_union i.val i.isLt] at hi_mem
        rcases hi_mem with h1 | h2
        · have hfQ : fstIdx i.val < Q.length := by have := hfst_lt i.val i.isLt; omega
          exact Set.mem_iUnion.mpr ⟨⟨fstIdx i.val, hfQ⟩, (he_seg ⟨fstIdx i.val, hfQ⟩).symm ▸ h1⟩
        · have hlQ : lstIdx i.val < Q.length := by have := hlst_lt i.val i.isLt; omega
          exact Set.mem_iUnion.mpr ⟨⟨lstIdx i.val, hlQ⟩, (he_seg ⟨lstIdx i.val, hlQ⟩).symm ▸ h2⟩
      · intro x hx
        rcases Set.mem_iUnion.mp hx with ⟨k, hk_mem⟩
        rw [he_seg k] at hk_mem
        have hk_lt : k.val < N + 1 := by have := k.isLt; omega
        by_cases hk1 : k.val ≤ p
        · have hkN : k.val < Q'.length := by omega
          have hf : fstIdx k.val = k.val := by dsimp only [fstIdx]; simp [hk1]
          refine Set.mem_iUnion.mpr ⟨⟨k.val, hkN⟩, ?_⟩
          rw [he'_seg ⟨k.val, hkN⟩, he'_union k.val hkN, hf]
          exact Or.inl hk_mem
        · by_cases hk2 : k.val = p + 1
          · have hpN : p < Q'.length := by omega
            have hl : lstIdx p = k.val := by dsimp only [lstIdx]; simp [hk2]
            refine Set.mem_iUnion.mpr ⟨⟨p, hpN⟩, ?_⟩
            rw [he'_seg ⟨p, hpN⟩, he'_union p hpN, hl]
            exact Or.inr hk_mem
          · let i : ℕ := k.val - 1
            have hiN : i < Q'.length := by dsimp only [i]; omega
            have hf : fstIdx i = k.val := by dsimp only [fstIdx, i]; split_ifs <;> omega
            refine Set.mem_iUnion.mpr ⟨⟨i, hiN⟩, ?_⟩
            rw [he'_seg ⟨i, hiN⟩, he'_union i hiN, hf]
            exact Or.inl hk_mem

    have hChainEq : polyChainSet2D Q' = polyChainSet2D Q := by
      have he'_ch : ∀ i : Fin (Q'.length - 1),
          segment ℝ (Q'[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
            (Q'[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)) = e' i.val := by
        rintro ⟨iv, hiv⟩
        have hi1 : iv + 1 < N := Nat.add_lt_of_lt_sub hiv
        dsimp only [e']
        rw [← hGetD Q' iv (Nat.lt_of_succ_lt hi1), ← hGetD Q' (iv + 1) hi1,
          Nat.mod_eq_of_lt hi1]
      have he_ch : ∀ k : Fin (Q.length - 1),
          segment ℝ (Q[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)))
            (Q[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)) = e k.val := by
        rintro ⟨kv, hkv⟩
        have hk1 : kv + 1 < N + 1 := by omega
        dsimp only [e]
        rw [← hGetD Q kv (by omega), ← hGetD Q (kv + 1) (by omega), Nat.mod_eq_of_lt hk1]
      apply Set.Subset.antisymm
      · intro x hx
        rcases Set.mem_iUnion.mp hx with ⟨i, hi_mem⟩
        have hi_lt : i.val < N - 1 := i.isLt
        rw [he'_ch i, he'_union i.val (by omega)] at hi_mem
        rcases hi_mem with h1 | h2
        · have hf_ch : fstIdx i.val < Q.length - 1 := by
            dsimp only [fstIdx]; split_ifs <;> omega
          exact Set.mem_iUnion.mpr ⟨⟨fstIdx i.val, hf_ch⟩,
            (he_ch ⟨fstIdx i.val, hf_ch⟩).symm ▸ h1⟩
        · have hl_ch : lstIdx i.val < Q.length - 1 := by
            dsimp only [lstIdx]; split_ifs <;> omega
          exact Set.mem_iUnion.mpr ⟨⟨lstIdx i.val, hl_ch⟩,
            (he_ch ⟨lstIdx i.val, hl_ch⟩).symm ▸ h2⟩
      · intro x hx
        rcases Set.mem_iUnion.mp hx with ⟨k, hk_mem⟩
        rw [he_ch k] at hk_mem
        have hk_lt : k.val < N := by have := k.isLt; omega
        by_cases hk1 : k.val ≤ p
        · have hk_ch : k.val < Q'.length - 1 := by omega
          have hf : fstIdx k.val = k.val := by dsimp only [fstIdx]; simp [hk1]
          refine Set.mem_iUnion.mpr ⟨⟨k.val, hk_ch⟩, ?_⟩
          rw [he'_ch ⟨k.val, hk_ch⟩, he'_union k.val (by omega), hf]
          exact Or.inl hk_mem
        · by_cases hk2 : k.val = p + 1
          · have hp_ch : p < Q'.length - 1 := by omega
            have hl : lstIdx p = k.val := by dsimp only [lstIdx]; simp [hk2]
            refine Set.mem_iUnion.mpr ⟨⟨p, hp_ch⟩, ?_⟩
            rw [he'_ch ⟨p, hp_ch⟩, he'_union p (by omega), hl]
            exact Or.inr hk_mem
          · let i : ℕ := k.val - 1
            have hi_ch : i < Q'.length - 1 := by dsimp only [i]; omega
            have hf : fstIdx i = k.val := by dsimp only [fstIdx, i]; split_ifs <;> omega
            refine Set.mem_iUnion.mpr ⟨⟨i, hi_ch⟩, ?_⟩
            rw [he'_ch ⟨i, hi_ch⟩, he'_union i (by omega), hf]
            exact Or.inl hk_mem

    exact ⟨hSimpQ', hEdgeEq, hChainEq⟩

  
  obtain ⟨hδ_pos, hδ_lt, hA_len3, hA_ends, hA_int, hSimp_Pdom, hPdom_y, hPdom_ord⟩ := hValid
  have h2 : 2 ≤ A.length := by omega
  let K : ℕ := A.length - 1
  have hK2 : 2 ≤ K := by dsimp only [K]; omega
  let A₀ : ℝ × ℝ := A[0]'(by omega)
  let A₁ : ℝ × ℝ := A[1]'(by omega)
  let AKm1 : ℝ × ℝ := A[A.length - 2]'(by omega)
  let AK : ℝ × ℝ := A[A.length - 1]'(by omega)
  let m_bot : ℝ := (A₁.2 - A₀.2) / (A₁.1 - c_star)
  let m_top : ℝ := (AKm1.2 - AK.2) / (AKm1.1 - c_star)
  let E_bot : ℝ × ℝ :=
    (c_star - 2 * δ, A₀.2 - 2 * δ * (A₁.2 - A₀.2) / (A₁.1 - c_star))
  let W_bot : ℝ × ℝ :=
    (c_star - δ, A₀.2 - δ * (A₁.2 - A₀.2) / (A₁.1 - c_star))
  let W_top : ℝ × ℝ :=
    (c_star - δ, AK.2 - δ * (AKm1.2 - AK.2) / (AKm1.1 - c_star))
  let E_top : ℝ × ℝ :=
    (c_star - 2 * δ, AK.2 - 2 * δ * (AKm1.2 - AK.2) / (AKm1.1 - c_star))
  let mid : List (ℝ × ℝ) := (A.drop 1).dropLast
  let L_pts : List (ℝ × ℝ) :=
    List.ofFn (fun j : Fin (K + 1) =>
      let β : ℝ := (j.val : ℝ) / (K : ℝ)
      ((1 - β) * W_bot.1 + β * W_top.1, (1 - β) * W_bot.2 + β * W_top.2))

  have hPdom_def : P_dom = [E_bot, W_bot] ++ mid ++ [W_top, E_top] := by
    change capChainDomIn c_star δ A = _
    unfold capChainDomIn
    simp only [h2, ↓reduceDIte]
    rfl

  have hPtgt_def : P_tgt = [E_bot] ++ L_pts ++ [E_top] := by
    change capChainTgtIn c_star δ A = _
    unfold capChainTgtIn
    simp only [h2, ↓reduceDIte]
    rfl

  have hB_def : B = [E_bot] ++ mid ++ [E_top] := by
    change ccmBasePoly c_star δ A = _
    unfold ccmBasePoly
    simp only [h2, ↓reduceDIte]
    rfl

  have hTtgt_def : T_tgt = {q : ℝ × ℝ | c_star - 2 * δ ≤ q.1 ∧ q.1 ≤ c_star - δ ∧
      A₀.2 + (q.1 - c_star) * m_bot ≤ q.2 ∧
      q.2 ≤ AK.2 + (q.1 - c_star) * m_top} := by
    change ccmTgtTrapSet c_star δ A = _
    unfold ccmTgtTrapSet
    simp only [h2, ↓reduceDIte]
    rfl

  have hmid_len : mid.length = A.length - 2 := by
    dsimp only [mid]
    rw [List.length_dropLast, List.length_drop]
    omega

  have hLpts_len : L_pts.length = K + 1 := by
    dsimp only [L_pts]
    exact List.length_ofFn

  have hB_len : B.length = A.length := by
    rw [hB_def]
    simp only [List.length_append, List.length_cons, List.length_nil, hmid_len]
    omega

  have hPdom_len : P_dom.length = A.length + 2 := by
    rw [hPdom_def]
    simp only [List.length_append, List.length_cons, List.length_nil, hmid_len]
    omega

  have hPtgt_len : P_tgt.length = K + 3 := by
    rw [hPtgt_def]
    simp only [List.length_append, List.length_cons, List.length_nil, hLpts_len]
    omega

  have hB_len3 : 3 ≤ B.length := by omega
  have hPdom_lenB : P_dom.length = B.length + 2 := by omega
  have hLen_eq : P_dom.length = P_tgt.length := by dsimp only [K] at hPtgt_len; omega

  have hmid_get : ∀ r : ℕ, ∀ hr : r < mid.length,
      mid[r]'hr = A[1 + r]'(by omega) := by
    intro r hr
    dsimp only [mid]
    rw [List.getElem_dropLast, List.getElem_drop]

  have hmid_ne : mid ≠ [] := List.ne_nil_of_length_pos (by omega)

  have hmid_head : A₁ :: mid.tail = mid := by
    have hh : mid.head hmid_ne = A₁ := by
      rw [List.head_eq_getElem, hmid_get 0 (by omega)]
    simpa only [hh] using List.cons_head_tail hmid_ne

  have hmid_last : mid.dropLast ++ [AKm1] = mid := by
    have hl : mid.getLast hmid_ne = AKm1 := by
      rw [List.getLast_eq_getElem, hmid_get (mid.length - 1) (by omega)]
      exact hGetIdxEq A _ _ (by omega)
    simpa only [hl] using List.dropLast_append_getLast hmid_ne

  
  have hW_bot_seg : W_bot ∈ segment ℝ E_bot A₁ := by
    have hA1_c : c_star < A₁.1 := (hA_int 1 (by omega) (by omega)).1
    have hd1 : 0 < A₁.1 - c_star := by linarith
    have hD1 : 0 < A₁.1 - c_star + 2 * δ := by linarith
    rw [segment_eq_image]
    refine ⟨δ / (A₁.1 - c_star + 2 * δ),
      ⟨div_nonneg (le_of_lt hδ_pos) (le_of_lt hD1), (div_le_one hD1).mpr (by linarith)⟩, ?_⟩
    ext <;> dsimp [E_bot, W_bot] <;> field_simp [hd1.ne', hD1.ne'] <;> ring

  have hW_top_seg : W_top ∈ segment ℝ AKm1 E_top := by
    have hAKm1_c : c_star < AKm1.1 := (hA_int (A.length - 2) (by omega) (by omega)).1
    have hd2 : 0 < AKm1.1 - c_star := by linarith
    have hD2 : 0 < AKm1.1 - c_star + 2 * δ := by linarith
    rw [segment_eq_image]
    refine ⟨(AKm1.1 - c_star + δ) / (AKm1.1 - c_star + 2 * δ),
      ⟨div_nonneg (by linarith) (le_of_lt hD2), (div_le_one hD2).mpr (by linarith)⟩, ?_⟩
    ext <;> dsimp [E_top, W_top] <;> field_simp [hd2.ne', hD2.ne'] <;> ring

  
  let P_mid : List (ℝ × ℝ) := [E_bot] ++ mid ++ [W_top, E_top]
  have hPdom_step1 : P_dom = [] ++ E_bot :: W_bot :: A₁ :: (mid.tail ++ [W_top, E_top]) := by
    rw [hPdom_def, ← hmid_head]
    simp
  have hPmid_step1 : P_mid = [] ++ E_bot :: A₁ :: (mid.tail ++ [W_top, E_top]) := by
    dsimp only [P_mid]
    rw [← hmid_head]
    simp
  have hPmid_len3 : 3 ≤ P_mid.length := by
    dsimp only [P_mid]
    simp only [List.length_append, List.length_cons, List.length_nil, hmid_len]
    omega

  obtain ⟨hSimp_mid, hEdge_mid, hChain_mid⟩ :=
    hCollinearDrop [] (mid.tail ++ [W_top, E_top]) E_bot W_bot A₁
      (hPmid_step1 ▸ hPmid_len3) hW_bot_seg (hPdom_step1 ▸ hSimp_Pdom)
  rw [← hPmid_step1] at hSimp_mid hEdge_mid hChain_mid
  rw [← hPdom_step1] at hEdge_mid hChain_mid

  have hPmid_step2 : P_mid = (E_bot :: mid.dropLast) ++ AKm1 :: W_top :: E_top :: [] := by
    dsimp only [P_mid]
    rw [← hmid_last]
    simp [List.append_assoc]
  have hB_step2 : B = (E_bot :: mid.dropLast) ++ AKm1 :: E_top :: [] := by
    rw [hB_def, ← hmid_last]
    simp [List.append_assoc]

  obtain ⟨hSimp_B, hEdge_B_mid, hChain_B_mid⟩ :=
    hCollinearDrop (E_bot :: mid.dropLast) [] AKm1 W_top E_top
      (hB_step2 ▸ hB_len3) hW_top_seg (hPmid_step2 ▸ hSimp_mid)
  rw [← hB_step2] at hSimp_B hEdge_B_mid hChain_B_mid
  rw [← hPmid_step2] at hEdge_B_mid hChain_B_mid
  have hEdge_B : polyEdgeSet2D B = polyEdgeSet2D P_dom := hEdge_B_mid.trans hEdge_mid
  have hChain_B : polyChainSet2D B = polyChainSet2D P_dom := hChain_B_mid.trans hChain_mid

  
  have hPdom_0 : ∀ h : 0 < P_dom.length, P_dom[0]'h = E_bot := by
    intro h
    rw [hGetListEq hPdom_def h (by simp)]
    simp
  have hPdom_1 : ∀ h : 1 < P_dom.length, P_dom[1]'h = W_bot := by
    intro h
    rw [hGetListEq hPdom_def h (by simp)]
    simp
  have hPdom_L2 : ∀ h : P_dom.length - 2 < P_dom.length, P_dom[P_dom.length - 2]'h = W_top := by
    intro h
    have hlen_pre : ([E_bot, W_bot] ++ mid).length = P_dom.length - 2 := by
      simp only [List.length_append, List.length_cons, List.length_nil, hmid_len, hPdom_len]
      omega
    rw [hGetListEq hPdom_def h (by rw [List.length_append, hlen_pre]; simp),
      List.getElem_append_right (le_of_eq hlen_pre)]
    exact (@hGetIdxEq [W_top, E_top] _ 0 _ (by simp) (by omega)).trans rfl
  have hPdom_L1 : ∀ h : P_dom.length - 1 < P_dom.length, P_dom[P_dom.length - 1]'h = E_top := by
    intro h
    have hlen_pre : ([E_bot, W_bot] ++ mid).length = P_dom.length - 2 := by
      simp only [List.length_append, List.length_cons, List.length_nil, hmid_len, hPdom_len]
      omega
    rw [hGetListEq hPdom_def h (by rw [List.length_append, hlen_pre]; simp; omega),
      List.getElem_append_right (by omega)]
    exact (@hGetIdxEq [W_top, E_top] _ 1 _ (by simp) (by omega)).trans rfl

  have hB_0 : ∀ h : 0 < B.length, B[0]'h = E_bot := by
    intro h
    rw [hGetListEq hB_def h (by simp)]
    simp
  have hB_L1 : ∀ h : B.length - 1 < B.length, B[B.length - 1]'h = E_top := by
    intro h
    have hlen_pre : ([E_bot] ++ mid).length = B.length - 1 := by
      simp only [List.length_append, List.length_cons, List.length_nil, hmid_len, hB_len]
      omega
    rw [hGetListEq hB_def h (by rw [List.length_append, hlen_pre]; simp),
      List.getElem_append_right (le_of_eq hlen_pre)]
    exact (@hGetIdxEq [E_top] _ 0 _ (by simp) (by omega)).trans rfl

  have hPtgt_0 : ∀ h : 0 < P_tgt.length, P_tgt[0]'h = E_bot := by
    intro h
    rw [hGetListEq hPtgt_def h (by simp)]
    simp
  have hPtgt_L1 : ∀ h : P_tgt.length - 1 < P_tgt.length, P_tgt[P_tgt.length - 1]'h = E_top := by
    intro h
    have hlen_pre : ([E_bot] ++ L_pts).length = P_tgt.length - 1 := by
      simp only [List.length_append, List.length_cons, List.length_nil, hLpts_len, hPtgt_len]
      omega
    rw [hGetListEq hPtgt_def h (by rw [List.length_append, hlen_pre]; simp),
      List.getElem_append_right (le_of_eq hlen_pre)]
    exact (@hGetIdxEq [E_top] _ 0 _ (by simp) (by omega)).trans rfl

  change ∀ (h0 : 0 < P_dom.length) (h1 : 1 < P_dom.length)
    (h2 : P_dom.length - 2 < P_dom.length) (h3 : P_dom.length - 1 < P_dom.length),
    (P_dom[0]'h0).2 < (P_dom[P_dom.length - 1]'h3).2 ∧
    (P_dom[1]'h1).2 < (P_dom[P_dom.length - 2]'h2).2 at hPdom_ord
  obtain ⟨hE_lt, hW_lt⟩ :=
    hPdom_ord (by omega) (by omega) (by omega) (by omega)
  rw [hPdom_0, hPdom_L1] at hE_lt
  rw [hPdom_1, hPdom_L2] at hW_lt

  
  let x₀ : ℝ := c_star - 2 * δ
  let x₁ : ℝ := c_star - δ
  have hx01 : x₀ < x₁ := by dsimp only [x₀, x₁]; linarith
  let y_bot : ℝ := E_bot.2
  let y_top : ℝ := E_top.2
  let w_bot : ℝ := W_bot.2
  let w_top : ℝ := W_top.2
  have hy_lt : y_bot < y_top := hE_lt
  have hw_lt : w_bot < w_top := hW_lt
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
  let y_fn : ℕ → ℝ := fun r =>
    (1 - (r : ℝ) / (K : ℝ)) * w_bot + ((r : ℝ) / (K : ℝ)) * w_top

  have hy_fn_0 : y_fn 0 = w_bot := by simp [y_fn]
  have hy_fn_K : y_fn K = w_top := by
    dsimp only [y_fn]
    rw [div_self hK_ne]
    ring
  have hy_mono : ∀ {a b : ℕ}, a < b → y_fn a < y_fn b := by
    intro a b hab
    have hab_r : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
    have hdiff : y_fn b - y_fn a = ((b : ℝ) - (a : ℝ)) / (K : ℝ) * (w_top - w_bot) := by
      dsimp only [y_fn]; ring
    have hpos : 0 < y_fn b - y_fn a := by
      rw [hdiff]
      exact mul_pos (div_pos (by linarith) hK_pos) (by linarith)
    linarith
  have hy_mono_le : ∀ {a b : ℕ}, a ≤ b → y_fn a ≤ y_fn b := by
    intro a b hab
    rcases lt_or_eq_of_le hab with hlt | rfl
    · exact le_of_lt (hy_mono hlt)
    · exact le_rfl

  have hPtgtD_0 : P_tgt.getD 0 (0, 0) = (x₀, y_bot) := by
    rw [hGetD P_tgt 0 (by omega), hPtgt_0]
  have hPtgtD_K2 : P_tgt.getD (K + 2) (0, 0) = (x₀, y_top) := by
    rw [hGetD P_tgt (K + 2) (by omega)]
    have heq : P_tgt[K + 2]'(by omega) = P_tgt[P_tgt.length - 1]'(by omega) :=
      hGetIdxEq P_tgt _ _ (by omega)
    rw [heq, hPtgt_L1]
  have hPtgtD_mid : ∀ m : ℕ, 1 ≤ m → m ≤ K + 1 →
      P_tgt.getD m (0, 0) = (x₁, y_fn (m - 1)) := by
    intro m hm1 hm2
    rw [hGetD P_tgt m (by omega),
      hGetListEq hPtgt_def (by omega) (by simp [hLpts_len]; omega)]
    have hm_lt : m < ([E_bot] ++ L_pts).length := by simp [hLpts_len]; omega
    rw [List.getElem_append_left hm_lt,
      List.getElem_append_right (by simp; omega : [E_bot].length ≤ m)]
    dsimp only [L_pts]
    rw [List.getElem_ofFn]
    ext
    · dsimp only [W_bot, W_top, x₁]
      ring
    · dsimp only [W_bot, W_top, y_fn, w_bot, w_top]
      simp

  have hPtgtD_1 : P_tgt.getD 1 (0, 0) = (x₁, w_bot) := by
    rw [hPtgtD_mid 1 (le_rfl) (by omega), Nat.sub_self, hy_fn_0]
  have hPtgtD_K1 : P_tgt.getD (K + 1) (0, 0) = (x₁, w_top) := by
    rw [hPtgtD_mid (K + 1) (by omega) (le_rfl), Nat.add_sub_cancel, hy_fn_K]

  let e_tgt : ℕ → Set (ℝ × ℝ) := fun i =>
    segment ℝ (P_tgt.getD i (0, 0)) (P_tgt.getD ((i + 1) % (K + 3)) (0, 0))

  have he_tgt_seg : ∀ i : Fin P_tgt.length,
      segment ℝ (P_tgt[i.val]'i.isLt)
        (P_tgt[(i.val + 1) % P_tgt.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
        e_tgt i.val := by
    rintro ⟨iv, hiv⟩
    dsimp only [e_tgt]
    rw [← hGetD P_tgt iv hiv,
      ← hGetD P_tgt ((iv + 1) % P_tgt.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt hiv)),
      hPtgt_len]

  have he_tgt_seg2 : ∀ i : Fin P_tgt.length,
      segment ℝ (P_tgt[(i.val + 1) % P_tgt.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
        (P_tgt[(i.val + 2) % P_tgt.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
        e_tgt ((i.val + 1) % (K + 3)) := by
    rintro ⟨iv, hiv⟩
    dsimp only [e_tgt]
    rw [← hGetD P_tgt _ (Nat.mod_lt _ (Nat.zero_lt_of_lt hiv)),
      ← hGetD P_tgt _ (Nat.mod_lt _ (Nat.zero_lt_of_lt hiv)), hPtgt_len]
    congr 2
    simp [Nat.add_assoc]

  have hSegSlant : ∀ (yL yR : ℝ) {q : ℝ × ℝ},
      q ∈ segment ℝ (x₀, yL) (x₁, yR) →
      (q.1 = x₀ → q = (x₀, yL)) ∧ (q.1 = x₁ → q = (x₁, yR)) := by
    intro yL yR q hq
    rw [segment_eq_image] at hq
    rcases hq with ⟨α, ⟨hα0, hα1⟩, rfl⟩
    constructor
    · intro hx
      have hα_eq : α = 0 := by
        change (1 - α) * x₀ + α * x₁ = x₀ at hx
        nlinarith
      subst hα_eq
      simp
    · intro hx
      have hα_eq : α = 1 := by
        change (1 - α) * x₀ + α * x₁ = x₁ at hx
        nlinarith
      subst hα_eq
      simp

  have he_tgt_0 : e_tgt 0 = segment ℝ (x₀, y_bot) (x₁, w_bot) := by
    dsimp only [e_tgt]
    rw [Nat.mod_eq_of_lt (by omega : 1 < K + 3), hPtgtD_0, hPtgtD_1]

  have he_tgt_K1 : e_tgt (K + 1) = segment ℝ (x₀, y_top) (x₁, w_top) := by
    dsimp only [e_tgt]
    rw [Nat.mod_eq_of_lt (by omega : K + 1 + 1 < K + 3), hPtgtD_K1, hPtgtD_K2,
      segment_symm ℝ (x₁, w_top) (x₀, y_top)]

  have he_tgt_K2 : ∀ {q : ℝ × ℝ}, q ∈ e_tgt (K + 2) → q.1 = x₀ := by
    intro q hq
    dsimp only [e_tgt] at hq
    have hmod : (K + 2 + 1) % (K + 3) = 0 := Nat.mod_self (K + 3)
    rw [hmod, hPtgtD_K2, hPtgtD_0, segment_eq_image] at hq
    rcases hq with ⟨α, _, rfl⟩
    dsimp
    ring

  have he_tgt_mid : ∀ {m : ℕ}, 1 ≤ m → m ≤ K → ∀ {q : ℝ × ℝ},
      q ∈ e_tgt m → q.1 = x₁ ∧ y_fn (m - 1) ≤ q.2 ∧ q.2 ≤ y_fn m := by
    intro m hm1 hmK q hq
    dsimp only [e_tgt] at hq
    have hmod : (m + 1) % (K + 3) = m + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod, hPtgtD_mid m hm1 (by omega), hPtgtD_mid (m + 1) (by omega) (by omega),
      Nat.add_sub_cancel, segment_eq_image] at hq
    rcases hq with ⟨α, ⟨hα0, hα1⟩, rfl⟩
    have hle : y_fn (m - 1) ≤ y_fn m := hy_mono_le (by omega)
    refine ⟨by dsimp; ring, ?_, ?_⟩
    · dsimp; nlinarith
    · dsimp; nlinarith

  have hSimp_Ptgt : IsSimplePoly2D P_tgt := by
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rintro ⟨iv, hiv⟩
      dsimp only
      rw [← hGetD P_tgt iv hiv,
        ← hGetD P_tgt ((iv + 1) % P_tgt.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt hiv)),
        hPtgt_len]
      have hi : iv < K + 3 := by omega
      by_cases h0 : iv = 0
      · rw [h0, Nat.mod_eq_of_lt (by omega : 1 < K + 3), hPtgtD_0, hPtgtD_1]
        intro heq
        have := congrArg Prod.fst heq
        dsimp at this
        linarith
      · by_cases hmid : iv ≤ K
        · rw [Nat.mod_eq_of_lt (by omega : iv + 1 < K + 3),
            hPtgtD_mid iv (by omega) (by omega),
            hPtgtD_mid (iv + 1) (by omega) (by omega), Nat.add_sub_cancel]
          intro heq
          have := congrArg Prod.snd heq
          dsimp at this
          linarith [hy_mono (by omega : iv - 1 < iv)]
        · by_cases hK1 : iv = K + 1
          · rw [hK1, Nat.mod_eq_of_lt (by omega : K + 1 + 1 < K + 3), hPtgtD_K1, hPtgtD_K2]
            intro heq
            have := congrArg Prod.fst heq
            dsimp at this
            linarith
          · have hK2_eq : iv = K + 2 := by omega
            rw [hK2_eq, show (K + 2 + 1) % (K + 3) = 0 from Nat.mod_self _, hPtgtD_K2, hPtgtD_0]
            intro heq
            have := congrArg Prod.snd heq
            dsimp at this
            linarith
    · rintro ⟨iv, hiv⟩
      rw [he_tgt_seg ⟨iv, hiv⟩, he_tgt_seg2 ⟨iv, hiv⟩,
        ← hGetD P_tgt ((iv + 1) % P_tgt.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt hiv))]
      dsimp only
      rw [hPtgt_len]
      rintro q ⟨hqi, hqj⟩
      rw [Set.mem_singleton_iff]
      have hi : iv < K + 3 := by omega
      by_cases h0 : iv = 0
      · rw [h0, Nat.mod_eq_of_lt (by omega : 1 < K + 3)] at hqj ⊢
        rw [h0, he_tgt_0] at hqi
        rw [hPtgtD_1]
        exact (hSegSlant y_bot w_bot hqi).2 (he_tgt_mid le_rfl (by omega) hqj).1
      · by_cases hmid : iv < K
        · have hmod : (iv + 1) % (K + 3) = iv + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hmod] at hqj ⊢
          rw [hPtgtD_mid (iv + 1) (by omega) (by omega), Nat.add_sub_cancel]
          obtain ⟨hx, _, hhi⟩ := he_tgt_mid (by omega) (by omega) hqi
          obtain ⟨_, hlo, _⟩ := he_tgt_mid (by omega) (by omega) hqj
          rw [Nat.add_sub_cancel] at hlo
          ext
          · exact hx
          · dsimp; linarith
        · by_cases hK : iv = K
          · rw [hK, Nat.mod_eq_of_lt (by omega : K + 1 < K + 3)] at hqj ⊢
            rw [hK] at hqi
            rw [he_tgt_K1] at hqj
            rw [hPtgtD_K1]
            exact (hSegSlant y_top w_top hqj).2 (he_tgt_mid (by omega) le_rfl hqi).1
          · by_cases hK1 : iv = K + 1
            · rw [hK1, Nat.mod_eq_of_lt (by omega : K + 1 + 1 < K + 3)] at hqj ⊢
              rw [hK1, he_tgt_K1] at hqi
              rw [hPtgtD_K2]
              exact (hSegSlant y_top w_top hqi).1 (he_tgt_K2 hqj)
            · have hK2_eq : iv = K + 2 := by omega
              have hmod : (K + 2 + 1) % (K + 3) = 0 := Nat.mod_self _
              rw [hK2_eq, hmod] at hqj ⊢
              rw [hK2_eq] at hqi
              rw [he_tgt_0] at hqj
              rw [hPtgtD_0]
              exact (hSegSlant y_bot w_bot hqj).1 (he_tgt_K2 hqi)
    · have hDisjLt : ∀ {a b : ℕ}, a < b → b < K + 3 →
          (a + 1) % (K + 3) ≠ b → (b + 1) % (K + 3) ≠ a →
          Disjoint (e_tgt a) (e_tgt b) := by
        intro a b hab hb ha1 hb1
        have ha1_eq : (a + 1) % (K + 3) = a + 1 := Nat.mod_eq_of_lt (by omega)
        rw [ha1_eq] at ha1
        have hnot_wrap : ¬ (a = 0 ∧ b = K + 2) := by
          rintro ⟨rfl, rfl⟩
          exact hb1 (Nat.mod_self (K + 3))
        rw [Set.disjoint_left]
        intro q hqa hqb
        by_cases ha0 : a = 0
        · subst ha0
          rw [he_tgt_0] at hqa
          by_cases hbK : b ≤ K
          · obtain ⟨hx, hlo, _⟩ := he_tgt_mid (by omega) hbK hqb
            have hq_eq : q = (x₁, w_bot) := (hSegSlant y_bot w_bot hqa).2 hx
            have hq2 : q.2 = w_bot := congrArg Prod.snd hq_eq
            have hgt : w_bot < y_fn (b - 1) := by
              rw [← hy_fn_0]
              exact hy_mono (by omega)
            linarith
          · have hbK1 : b = K + 1 := by omega
            subst hbK1
            rw [he_tgt_K1, segment_eq_image] at hqb
            rw [segment_eq_image] at hqa
            rcases hqa with ⟨α, ⟨hα0, hα1⟩, rfl⟩
            rcases hqb with ⟨lam, ⟨hlam0, hlam1⟩, heq⟩
            have hx_eq : (1 - lam) * x₀ + lam * x₁ = (1 - α) * x₀ + α * x₁ :=
              congrArg Prod.fst heq
            have hy_eq : (1 - lam) * y_top + lam * w_top = (1 - α) * y_bot + α * w_bot :=
              congrArg Prod.snd heq
            have hlam_eq : lam = α := by nlinarith
            subst hlam_eq
            rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
            · simp at hy_eq
              linarith [hy_lt]
            · have h1 : (1 - lam) * y_bot ≤ (1 - lam) * y_top :=
                mul_le_mul_of_nonneg_left (le_of_lt hy_lt) (by linarith)
              have h2 : lam * w_bot < lam * w_top :=
                mul_lt_mul_of_pos_left hw_lt hlam_pos
              linarith
        · by_cases hbK : b ≤ K
          · obtain ⟨_, _, hhi⟩ := he_tgt_mid (by omega) (by omega) hqa
            obtain ⟨_, hlo, _⟩ := he_tgt_mid (by omega) hbK hqb
            linarith [hy_mono (by omega : a < b - 1)]
          · by_cases hbK1 : b = K + 1
            · subst hbK1
              obtain ⟨hx, _, hhi⟩ := he_tgt_mid (by omega) (by omega) hqa
              rw [he_tgt_K1] at hqb
              have hq_eq : q = (x₁, w_top) := (hSegSlant y_top w_top hqb).2 hx
              have hq2 : q.2 = w_top := congrArg Prod.snd hq_eq
              have hlt : y_fn a < w_top := by
                rw [← hy_fn_K]
                exact hy_mono (by omega)
              linarith
            · have hbK2 : b = K + 2 := by omega
              subst hbK2
              obtain ⟨hx1, _, _⟩ := he_tgt_mid (by omega) (by omega) hqa
              have hx0 : q.1 = x₀ := he_tgt_K2 hqb
              linarith
      rintro ⟨iv, hiv⟩ ⟨jv, hjv⟩ hij hij1 hji1
      dsimp only at hij hij1 hji1
      rw [he_tgt_seg ⟨iv, hiv⟩, he_tgt_seg ⟨jv, hjv⟩]
      rw [hPtgt_len] at hij1 hji1
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hDisjLt hlt (by omega) hij1 hji1
      · exact (hDisjLt hgt (by omega) hji1 hij1).symm

  
  have hConvT : Convex ℝ T_tgt := by
    rw [hTtgt_def]
    intro p hp q hq a b ha hb hab
    rcases hp with ⟨hp1, hp2, hp3, hp4⟩
    rcases hq with ⟨hq1, hq2, hq3, hq4⟩
    have hf1 : (a • p + b • q).1 = a * p.1 + b * q.1 := rfl
    have hf2 : (a • p + b • q).2 = a * p.2 + b * q.2 := rfl
    rw [Set.mem_ofPred_eq, hf1, hf2]
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc c_star - 2 * δ = (a + b) * (c_star - 2 * δ) := by rw [hab, one_mul]
        _ = a * (c_star - 2 * δ) + b * (c_star - 2 * δ) := by ring
        _ ≤ a * p.1 + b * q.1 :=
          add_le_add (mul_le_mul_of_nonneg_left hp1 ha) (mul_le_mul_of_nonneg_left hq1 hb)
    · calc a * p.1 + b * q.1
          ≤ a * (c_star - δ) + b * (c_star - δ) :=
            add_le_add (mul_le_mul_of_nonneg_left hp2 ha) (mul_le_mul_of_nonneg_left hq2 hb)
        _ = (a + b) * (c_star - δ) := by ring
        _ = c_star - δ := by rw [hab, one_mul]
    · calc A₀.2 + (a * p.1 + b * q.1 - c_star) * m_bot
          = (a + b) * A₀.2 + (a * p.1 + b * q.1 - (a + b) * c_star) * m_bot := by rw [hab]; ring
        _ = a * (A₀.2 + (p.1 - c_star) * m_bot) + b * (A₀.2 + (q.1 - c_star) * m_bot) := by ring
        _ ≤ a * p.2 + b * q.2 :=
            add_le_add (mul_le_mul_of_nonneg_left hp3 ha) (mul_le_mul_of_nonneg_left hq3 hb)
    · calc a * p.2 + b * q.2
          ≤ a * (AK.2 + (p.1 - c_star) * m_top) + b * (AK.2 + (q.1 - c_star) * m_top) :=
            add_le_add (mul_le_mul_of_nonneg_left hp4 ha) (mul_le_mul_of_nonneg_left hq4 hb)
        _ = (a + b) * AK.2 + (a * p.1 + b * q.1 - (a + b) * c_star) * m_top := by ring
        _ = AK.2 + (a * p.1 + b * q.1 - c_star) * m_top := by rw [hab]; ring

  have hLine_Ebot : A₀.2 + ((c_star - 2 * δ) - c_star) * m_bot = E_bot.2 := by
    dsimp only [E_bot, m_bot]; ring
  have hLine_Etop : AK.2 + ((c_star - 2 * δ) - c_star) * m_top = E_top.2 := by
    dsimp only [E_top, m_top]; ring
  have hLine_Wbot : A₀.2 + ((c_star - δ) - c_star) * m_bot = W_bot.2 := by
    dsimp only [W_bot, m_bot]; ring
  have hLine_Wtop : AK.2 + ((c_star - δ) - c_star) * m_top = W_top.2 := by
    dsimp only [W_top, m_top]; ring

  have hEbot_in_T : E_bot ∈ T_tgt := by
    rw [hTtgt_def]
    exact ⟨le_rfl, by dsimp [E_bot]; linarith,
      by dsimp only [E_bot]; linarith [hLine_Ebot],
      by dsimp only [E_bot]; linarith [hLine_Etop, hE_lt]⟩
  have hEtop_in_T : E_top ∈ T_tgt := by
    rw [hTtgt_def]
    exact ⟨le_rfl, by dsimp [E_top]; linarith,
      by dsimp only [E_top]; linarith [hLine_Ebot, hE_lt],
      by dsimp only [E_top]; linarith [hLine_Etop]⟩
  have hWbot_in_T : W_bot ∈ T_tgt := by
    rw [hTtgt_def]
    exact ⟨by dsimp [W_bot]; linarith, le_rfl,
      by dsimp only [W_bot]; linarith [hLine_Wbot],
      by dsimp only [W_bot]; linarith [hLine_Wtop, hW_lt]⟩
  have hWtop_in_T : W_top ∈ T_tgt := by
    rw [hTtgt_def]
    exact ⟨by dsimp [W_top]; linarith, le_rfl,
      by dsimp only [W_top]; linarith [hLine_Wbot, hW_lt],
      by dsimp only [W_top]; linarith [hLine_Wtop]⟩

  have hPtgt_vert_in_T : ∀ m : Fin P_tgt.length, P_tgt[m.val]'m.isLt ∈ T_tgt := by
    rintro ⟨mv, hmv⟩
    dsimp only
    rw [← hGetD P_tgt mv hmv]
    have hm : mv < K + 3 := by omega
    by_cases hm0 : mv = 0
    · rw [hm0, hPtgtD_0]
      exact hEbot_in_T
    · by_cases hmK1 : mv ≤ K + 1
      · rw [hPtgtD_mid mv (by omega) hmK1]
        let β : ℝ := ((mv - 1 : ℕ) : ℝ) / (K : ℝ)
        have hβ0 : 0 ≤ β := div_nonneg (Nat.cast_nonneg _) (le_of_lt hK_pos)
        have hβ1 : β ≤ 1 := (div_le_one hK_pos).mpr (by exact_mod_cast (show mv - 1 ≤ K by omega))
        have hcomb : (x₁, y_fn (mv - 1)) = (1 - β) • W_bot + β • W_top := by
          ext
          · dsimp [x₁, W_bot, W_top, β]
            ring
          · dsimp [y_fn, w_bot, w_top, W_bot, W_top, β]
        rw [hcomb]
        exact hConvT hWbot_in_T hWtop_in_T (by linarith) hβ0 (by ring)
      · have hmK2 : mv = K + 2 := by omega
        rw [hmK2, hPtgtD_K2]
        exact hEtop_in_T

  have hPtgt_sub_T : polyEdgeSet2D P_tgt ⊆ T_tgt := by
    intro q hq
    rcases Set.mem_iUnion.mp hq with ⟨i, hi_seg⟩
    exact hConvT.segment_subset (hPtgt_vert_in_T i)
      (hPtgt_vert_in_T ⟨(i.val + 1) % P_tgt.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
      hi_seg

  
  refine ⟨hB_len3, hPdom_lenB, hLen_eq, hSimp_B, hEdge_B, hChain_B,
    hSimp_Ptgt, hPtgt_sub_T, ?_, ?_, ?_, ?_, ?_⟩
  · intro hB0 hBL hD0 hDL hT0 hTL
    rw [hB_0 hB0, hPdom_0 hD0, hPtgt_0 hT0, hB_L1 hBL, hPdom_L1 hDL, hPtgt_L1 hTL]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hE_lt⟩
  · intro j hj hj0
    have hj_lt : j < ([E_bot] ++ mid).length := by
      simp only [List.length_append, List.length_cons, List.length_nil, hmid_len]
      omega
    have hBj : B[j]'(Nat.lt_of_succ_lt hj) = A[j]'(by omega) := by
      rw [hGetListEq hB_def (Nat.lt_of_succ_lt hj) (by simp [hmid_len]; omega),
        List.getElem_append_left hj_lt,
        List.getElem_append_right (by simp; omega : [E_bot].length ≤ j)]
      exact (hGetIdxEq mid _ (by omega) (by simp)).trans
        ((hmid_get (j - 1) (by omega)).trans (hGetIdxEq A _ _ (by omega)))
    rw [hBj]
    have h := hA_int j (by omega) hj0
    exact ⟨h.1, h.2.1⟩
  · intro p hp
    have hp_dom : p ∈ P_dom := by
      rw [hB_def] at hp
      rw [hPdom_def]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
      rcases hp with (rfl | hp_mid) | rfl
      · exact Or.inl (Or.inl (Or.inl rfl))
      · exact Or.inl (Or.inr hp_mid)
      · exact Or.inr (Or.inr rfl)
    exact hPdom_y p hp_dom
  · intro j hj hj0
    by_cases hj1 : j = 1
    · subst hj1
      rw [hPdom_1 (Nat.lt_of_succ_lt hj)]
    · by_cases hj_last : j = P_dom.length - 2
      · have heq : P_dom[j]'(Nat.lt_of_succ_lt hj) = P_dom[P_dom.length - 2]'(by omega) :=
          hGetIdxEq P_dom _ _ hj_last
        rw [heq, hPdom_L2]
      · have hj_lt : j < ([E_bot, W_bot] ++ mid).length := by
          simp only [List.length_append, List.length_cons, List.length_nil, hmid_len]
          omega
        have hDj : P_dom[j]'(Nat.lt_of_succ_lt hj) = A[j - 1]'(by omega) := by
          rw [hGetListEq hPdom_def (Nat.lt_of_succ_lt hj) (by simp [hmid_len]; omega),
            List.getElem_append_left hj_lt,
            List.getElem_append_right (by simp; omega : [E_bot, W_bot].length ≤ j)]
          exact (hGetIdxEq mid _ (by omega) (by simp)).trans
            ((hmid_get (j - 2) (by omega)).trans (hGetIdxEq A _ _ (by omega)))
        rw [hDj]
        have h := (hA_int (j - 1) (by omega) (by omega)).1
        linarith
  · intro j hj hj0
    rw [← hGetD P_tgt j (Nat.lt_of_succ_lt hj),
      hPtgtD_mid j hj0 (by omega)]

