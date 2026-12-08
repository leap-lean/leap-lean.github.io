import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part03

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem generic_wcore_partition_and_local_bdry_conn (_hTK : PAOrientedToolkitProp)
    (hArr : ∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid)
    (η : ℝ) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (h_tilde h_tilde_inv Φ_step : R3 → R3)
    (Y_m : Set R3) (cells_Ym : List PolyCell3)
    (p : ℝ × ℝ) (r₀ δ_r δ_col μ_r : ℝ)
    (hCont_ht : Continuous h_tilde)
    (hOpen_ht : IsOpen (h_tilde '' Set.univ))
    (hCont_inv : ContinuousOn h_tilde_inv (h_tilde '' Set.univ))
    (hLeft_ht : ∀ x : R3, h_tilde_inv (h_tilde x) = x)
    (hComp_Y : IsCompact Y_m)
    (hPart_Y : IsPolyCellPartition Y_m cells_Ym)
    (hSub_Y : Y_m ⊆ h_tilde '' Set.univ)
    (hδ_pos : 0 < δ_r) (hr₀_ge : 4 * δ_r ≤ r₀)
    (hμ_pos : 0 < μ_r) (hμ_le : 2 * μ_r ≤ δ_r)
    (hδ_col_pos : 0 < δ_col)
    (hδ_col_le : δ_col ≤ ((1 - (3 / 4 : ℝ) * η) - (1 - (3 / 4 : ℝ) * η - (7 / 4 : ℝ) * (η / 16))) / 7)
    (hRing_in_Y :
      let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
      let δ_x : ℝ := η / 16
      h_tilde '' {x : R3 | |x 0| ≤ c₁ + 2 * δ_x ∧
        r₀ - 2 * δ_r ≤ max (|x 1 - p.1|) (|x 2 - p.2|) ∧
        max (|x 1 - p.1|) (|x 2 - p.2|) ≤ r₀ + 2 * δ_r} ⊆ interior Y_m)
    (hGPA_Φ : ∀ i : Fin 3, IsGlobalPA (fun z => Φ_step z i))
    (hΦ_col :
      let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
      let δ_x : ℝ := η / 16
      ∀ x : R3, c₁ - 3 * δ_x ≤ |x 0| → |x 0| ≤ c₁ + 2 * δ_x →
        r₀ - 2 * δ_r ≤ max (|x 1 - p.1|) (|x 2 - p.2|) →
        max (|x 1 - p.1|) (|x 2 - p.2|) ≤ r₀ + 2 * δ_r →
        Φ_step (h_tilde x) = x)
    (hΦ_err : ∀ z ∈ Y_m, ∀ i : Fin 3,
      |Φ_step z i - h_tilde_inv z i| < min (δ_col / 16) (μ_r / 8)) :
    let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
    let c_a : ℝ := c₁ - (7 / 4 : ℝ) * (η / 16)
    let ℓ₂ : ℝ := c_a - (6 / 16 : ℝ) * δ_col
    let ρ_step : R3 → ℝ := fun z => max (|Φ_step z 1 - p.1|) (|Φ_step z 2 - p.2|)
    ∃ (c_shell R_box : ℝ) (planes_2 : List (R3 × ℝ)) (cells_W₀ : List PolyCell3),
      let W_core : Set R3 :=
        {z : R3 | z ∈ Y_m ∧ |Φ_step z 0| ≤ ℓ₂ ∧ |ρ_step z - r₀| ≤ c_shell}
      c_shell ∈ Set.Ioo (δ_r - (11 / 8 : ℝ) * μ_r) (δ_r - (10 / 8 : ℝ) * μ_r) ∧
      0 < R_box ∧
      Y_m ⊆ openCube3 R_box ∧
      HasCubeGridPlanes planes_2 R_box 1 ∧
      (∃ cells_G₂ : List PolyCell3, IsPolyCellPartition Set.univ cells_G₂ ∧
        (∀ H ∈ cells_G₂, (∃ w c, ∀ x ∈ polyCellSet H, |ρ_step x - r₀| = inner ℝ w x + c) ∧
          ∀ q ∈ H, q.1 ≠ 0 → q ∈ planes_2)) ∧
      (∀ ν ∈ arrRealizable planes_2 R_box, arrRank planes_2 ν = 0 →
        |ρ_step (arrBary planes_2 R_box ν) - r₀| ≠ c_shell) ∧
      W_core ⊆ interior Y_m ∧
      W_core ⊆ openCube3 R_box ∧
      W_core.Nonempty ∧
      IsCompact W_core ∧
      interior W_core =
        {z : R3 | z ∈ interior Y_m ∧ |Φ_step z 0| < ℓ₂ ∧ |ρ_step z - r₀| < c_shell} ∧
      IsPolyCellPartition W_core cells_W₀ ∧
      (∀ y ∈ W_core \ interior W_core, ∀ ρ : ℝ, 0 < ρ →
        ∃ V : Set R3,
          IsOpen V ∧ y ∈ V ∧ V ⊆ Metric.ball y ρ ∧
          (V ∩ interior W_core).Nonempty ∧ IsPreconnected (V ∩ interior W_core) ∧
          (V \ W_core).Nonempty ∧ IsPreconnected (V \ W_core)) ∧
      (∀ (W : Set R3) (lines : List (R3 × R3)),
        IsOpen W → IsPreconnected W →
        IsPreconnected (W \ {x : R3 | ∃ l ∈ lines, ∃ t : ℝ, x = l.1 + t • l.2})) :=
by
  classical
  intro c₁ c_a ℓ₂ ρ_step

  
  
  
  have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := by
    intro x y z; simp [BraidClosure.mkR3]
  have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := by
    intro x y z; simp [BraidClosure.mkR3]
  have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := by
    intro x y z; simp [BraidClosure.mkR3]
  have hR3_ext : ∀ {a b : R3}, a 0 = b 0 → a 1 = b 1 → a 2 = b 2 → a = b := by
    intro a b h0 h1 h2
    ext i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_mkR3 : ∀ {f₀ f₁ f₂ : R3 → ℝ},
      Continuous f₀ → Continuous f₁ → Continuous f₂ →
      Continuous (fun x : R3 => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)) := by
    intro f₀ f₁ f₂ hc0 hc1 hc2
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · simpa using hc0
    · simpa using hc1
    · simpa using hc2
  have hNormSq3 : ∀ u : R3, ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 := by
    intro u
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
  have hNorm_le_two_sup : ∀ (u : R3) (B : ℝ), 0 ≤ B → (∀ i : Fin 3, |u i| ≤ B) → ‖u‖ ≤ 2 * B := by
    intro u B hB hle
    have hsq : ∀ i : Fin 3, (u i) ^ 2 ≤ B ^ 2 := by
      intro i; nlinarith [abs_le.mp (hle i)]
    have hns := hNormSq3 u
    have h0 := hsq 0; have h1 := hsq 1; have h2 := hsq 2
    have hnn : 0 ≤ ‖u‖ := norm_nonneg u
    nlinarith
  have hCoord_le_norm : ∀ (u : R3) (i : Fin 3), |u i| ≤ ‖u‖ := by
    intro u i
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u i
  have hInner3 : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    change v 0 * u 0 + v 1 * u 1 + v 2 * u 2 = u 0 * v 0 + u 1 * v 1 + u 2 * v 2
    ring
  have hOpenCube : ∀ B : ℝ, IsOpen (openCube3 B) := by
    intro B
    have hEq : openCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| < B} := by
      ext x; simp [openCube3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const
  have hOpenBoxProps : ∀ a b : R3, (∀ i : Fin 3, a i < b i) →
      IsOpen (openBox3 a b) ∧
      (1 / 2 : ℝ) • (a + b) ∈ openBox3 a b ∧
      Convex ℝ (openBox3 a b) ∧
      IsPreconnected (openBox3 a b) := by
    intro a b hab
    have hOpen : IsOpen (openBox3 a b) := by
      have hEq : openBox3 a b = ⋂ i : Fin 3, ({x : R3 | a i < x i} ∩ {x : R3 | x i < b i}) := by
        ext x; simp [openBox3]
      rw [hEq]
      exact isOpen_iInter_of_finite fun i =>
        (isOpen_lt continuous_const (hCont_coord i)).inter
          (isOpen_lt (hCont_coord i) continuous_const)
    have hMid : (1 / 2 : ℝ) • (a + b) ∈ openBox3 a b := by
      intro i
      have hi := hab i
      change a i < (1 / 2 : ℝ) * (a i + b i) ∧ (1 / 2 : ℝ) * (a i + b i) < b i
      exact ⟨by linarith, by linarith⟩
    have hConv : Convex ℝ (openBox3 a b) := by
      intro x hx y hy α β hα hβ hαβ i
      have hxi := hx i
      have hyi := hy i
      change a i < α * x i + β * y i ∧ α * x i + β * y i < b i
      rcases eq_or_lt_of_le hα with rfl | hα_pos
      · have hβ1 : β = 1 := by linarith
        rw [hβ1]; simp [hyi.1, hyi.2]
      · have hlo1 : α * a i < α * x i := mul_lt_mul_of_pos_left hxi.1 hα_pos
        have hlo2 : β * a i ≤ β * y i := mul_le_mul_of_nonneg_left (le_of_lt hyi.1) hβ
        have hhi1 : α * x i < α * b i := mul_lt_mul_of_pos_left hxi.2 hα_pos
        have hhi2 : β * y i ≤ β * b i := mul_le_mul_of_nonneg_left (le_of_lt hyi.2) hβ
        have ha_eq : α * a i + β * a i = a i := by linear_combination a i * hαβ
        have hb_eq : α * b i + β * b i = b i := by linear_combination b i * hαβ
        exact ⟨by linarith, by linarith⟩
    exact ⟨hOpen, hMid, hConv, hConv.isPreconnected⟩

  have hPre_of_pair : ∀ {S : Set R3},
      (∀ a ∈ S, ∀ b ∈ S, ∃ P : Set R3, P ⊆ S ∧ IsPreconnected P ∧ a ∈ P ∧ b ∈ P) →
      IsPreconnected S := by
    intro S hPair u v hu hv hSuv ⟨a, haS, hau⟩ ⟨b, hbS, hbv⟩
    obtain ⟨P, hPS, hPreP, haP, hbP⟩ := hPair a haS b hbS
    obtain ⟨x, hxP, hxuv⟩ := hPreP u v hu hv (hPS.trans hSuv) ⟨a, haP, hau⟩ ⟨b, hbP, hbv⟩
    exact ⟨x, hPS hxP, hxuv⟩

  
  
  
  have hStrictOnInt : ∀ {S : Set R3} {x₀ : R3} {v : R3} {b : ℝ},
      x₀ ∈ interior S → v ≠ 0 →
      ((∀ x ∈ S, inner ℝ v x ≤ b) → inner ℝ v x₀ < b) ∧
      ((∀ x ∈ S, b ≤ inner ℝ v x) → b < inner ℝ v x₀) := by
    intro S x₀ v b hx₀ hv
    obtain ⟨r, hr_pos, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have ht_pos : 0 < r / (2 * ‖v‖) := div_pos hr_pos (by linarith)
    constructor
    · intro hle
      let z : R3 := x₀ + (r / (2 * ‖v‖)) • v
      have hz_mem : z ∈ S := by
        apply interior_subset; apply hBall
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (le_of_lt ht_pos)]
        have hcalc : r / (2 * ‖v‖) * ‖v‖ = r / 2 := by field_simp [ne_of_gt hv_pos]
        linarith
      have hz_le := hle z hz_mem
      have hiz : inner ℝ v z = inner ℝ v x₀ + (r / (2 * ‖v‖)) * ‖v‖ ^ 2 := by
        rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hpos_term : 0 < (r / (2 * ‖v‖)) * ‖v‖ ^ 2 := mul_pos ht_pos (pow_pos hv_pos 2)
      linarith
    · intro hge
      let z : R3 := x₀ - (r / (2 * ‖v‖)) • v
      have hz_mem : z ∈ S := by
        apply interior_subset; apply hBall
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (le_of_lt ht_pos)]
        have hcalc : r / (2 * ‖v‖) * ‖v‖ = r / 2 := by field_simp [ne_of_gt hv_pos]
        linarith
      have hz_ge := hge z hz_mem
      have hiz : inner ℝ v z = inner ℝ v x₀ - (r / (2 * ‖v‖)) * ‖v‖ ^ 2 := by
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hpos_term : 0 < (r / (2 * ‖v‖)) * ‖v‖ ^ 2 := mul_pos ht_pos (pow_pos hv_pos 2)
      linarith

  have hPolySub_of_int_and_split : ∀ {Q H : PolyCell3} {q₀ : R3},
      q₀ ∈ interior (polyCellSet Q) →
      q₀ ∈ polyCellSet H →
      (∀ q ∈ H, q.1 ≠ 0 →
        (∀ x ∈ polyCellSet Q, inner ℝ q.1 x ≤ q.2) ∨
        (∀ x ∈ polyCellSet Q, q.2 ≤ inner ℝ q.1 x)) →
      polyCellSet Q ⊆ polyCellSet H := by
    intro Q H q₀ hq₀_int hq₀_H hSplit x hxQ q hq
    by_cases hq0 : q.1 = 0
    · have h0 := hq₀_H q hq
      rw [hq0, inner_zero_left] at h0 ⊢
      exact h0
    · rcases hSplit q hq hq0 with hle | hge
      · exact hle x hxQ
      · exfalso
        have hgt : q.2 < inner ℝ q.1 q₀ := (hStrictOnInt hq₀_int hq0).2 hge
        linarith [hq₀_H q hq]

  let disInt : PolyCell3 → PolyCell3 → Prop :=
    fun H₁ H₂ => Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂))
  have hPW_iff : ∀ L : List PolyCell3,
      List.Pairwise disInt L ↔
        ∀ i j : Fin L.length, i ≠ j →
          Disjoint (interior (polyCellSet L[i])) (interior (polyCellSet L[j])) := by
    intro L
    rw [List.pairwise_iff_getElem]
    constructor
    · intro hPW i j hij
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact hPW i.val j.val i.isLt j.isLt hlt
      · exact (hPW j.val i.val j.isLt i.isLt hgt).symm
    · intro h i j hi hj hlt
      exact h ⟨i, hi⟩ ⟨j, hj⟩ (Fin.ne_of_lt hlt)

  have hSplitManyGen : ∀ (ps : List (R3 × ℝ)) (X : Set R3) (cells : List PolyCell3),
      IsPolyCellPartition X cells →
      IsPolyCellPartition X (ocSplitPolyCellsMany ps cells) ∧
      ∀ Q ∈ ocSplitPolyCellsMany ps cells,
        (∃ H ∈ cells, polyCellSet Q ⊆ polyCellSet H) ∧
        ∀ q ∈ ps, q.1 ≠ 0 →
          (∀ x ∈ polyCellSet Q, inner ℝ q.1 x ≤ q.2) ∨
          (∀ x ∈ polyCellSet Q, q.2 ≤ inner ℝ q.1 x) := by
    have hPolyAppend : ∀ H₁ H₂ : PolyCell3,
        polyCellSet (H₁ ++ H₂) = polyCellSet H₁ ∩ polyCellSet H₂ := by
      intro H₁ H₂; ext x
      simp only [polyCellSet, List.mem_append, Set.mem_setOf_eq, Set.mem_inter_iff]
      exact ⟨fun h => ⟨fun q hq => h q (Or.inl hq), fun q hq => h q (Or.inr hq)⟩,
        fun ⟨h1, h2⟩ q hq => hq.elim (h1 q) (h2 q)⟩
    have hSplitOneCell : ∀ (q : R3 × ℝ) (H : PolyCell3),
        (interior (polyCellSet H)).Nonempty →
        (∀ Q ∈ ocSplitPolyCellByPlane q H, (interior (polyCellSet Q)).Nonempty) ∧
        List.Pairwise disInt (ocSplitPolyCellByPlane q H) ∧
        polyCellSet H = {x : R3 | ∃ Q ∈ ocSplitPolyCellByPlane q H, x ∈ polyCellSet Q} ∧
        (∀ Q ∈ ocSplitPolyCellByPlane q H, polyCellSet Q ⊆ polyCellSet H ∧
          (q.1 ≠ 0 →
            (∀ x ∈ polyCellSet Q, inner ℝ q.1 x ≤ q.2) ∨
            (∀ x ∈ polyCellSet Q, q.2 ≤ inner ℝ q.1 x))) := by
      intro q H hIntH
      dsimp only [ocSplitPolyCellByPlane]
      by_cases hq0 : @decide (q.1 = 0) (Classical.propDecidable _) = true
      · have hq_zero : q.1 = 0 := @of_decide_eq_true (q.1 = 0) (Classical.propDecidable _) hq0
        rw [ite_eq_left_iff.mpr (fun h => absurd hq0 h)]
        refine ⟨?_, List.pairwise_singleton disInt H, ?_, ?_⟩
        · intro Q hQ; simp only [List.mem_singleton] at hQ; subst hQ; exact hIntH
        · ext x; simp
        · intro Q hQ; simp only [List.mem_singleton] at hQ; subst hQ
          exact ⟨Set.Subset.rfl, fun hne => absurd hq_zero hne⟩
      · have hq_ne : q.1 ≠ 0 :=
          @of_decide_eq_false (q.1 = 0) (Classical.propDecidable _) (Bool.eq_false_iff.mpr hq0)
        rw [ite_eq_right_iff.mpr (fun h => absurd h hq0)]
        let Hp : PolyCell3 := H ++ [q]
        let Hm : PolyCell3 := H ++ [(-q.1, -q.2)]
        have hHp_set : polyCellSet Hp = polyCellSet H ∩ {x : R3 | inner ℝ q.1 x ≤ q.2} := by
          rw [hPolyAppend]; ext x; simp [polyCellSet]
        have hHm_set : polyCellSet Hm = polyCellSet H ∩ {x : R3 | q.2 ≤ inner ℝ q.1 x} := by
          rw [hPolyAppend]; ext x; simp only [polyCellSet, List.mem_singleton, forall_eq,
            Set.mem_inter_iff, Set.mem_setOf_eq, inner_neg_left]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ => ⟨h1, by linarith⟩⟩
        have hCont_q : Continuous (fun x : R3 => inner ℝ q.1 x) :=
          continuous_const.inner continuous_id
        have hOpenIntLt : interior (polyCellSet H) ∩ {u : R3 | inner ℝ q.1 u < q.2} ⊆
            interior (polyCellSet Hp) :=
          interior_maximal
            (fun u hu => by
              rw [hHp_set]
              exact ⟨interior_subset hu.1, show inner ℝ q.1 u ≤ q.2 from le_of_lt hu.2⟩)
            (isOpen_interior.inter (isOpen_lt hCont_q continuous_const))
        have hOpenIntGt : interior (polyCellSet H) ∩ {u : R3 | q.2 < inner ℝ q.1 u} ⊆
            interior (polyCellSet Hm) :=
          interior_maximal
            (fun u hu => by
              rw [hHm_set]
              exact ⟨interior_subset hu.1, show q.2 ≤ inner ℝ q.1 u from le_of_lt hu.2⟩)
            (isOpen_interior.inter (isOpen_lt continuous_const hCont_q))
        have hDisj_pm : disInt Hp Hm := by
          refine Set.disjoint_left.mpr fun x hx_p hx_m => ?_
          have hlt1 : inner ℝ q.1 x < q.2 :=
            (hStrictOnInt hx_p hq_ne).1 (fun z hz => by rw [hHp_set] at hz; exact hz.2)
          have hlt2 : q.2 < inner ℝ q.1 x :=
            (hStrictOnInt hx_m hq_ne).2 (fun z hz => by rw [hHm_set] at hz; exact hz.2)
          linarith
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro Q hQ
          exact @of_decide_eq_true (interior (polyCellSet Q)).Nonempty
            (Classical.propDecidable _) (List.mem_filter.mp hQ).2
        · apply List.Pairwise.filter
          rw [List.pairwise_cons]
          exact ⟨fun Q hQ => by simp only [List.mem_singleton] at hQ; subst hQ; exact hDisj_pm,
            List.pairwise_singleton disInt Hm⟩
        · ext x
          simp only [Set.mem_setOf_eq]
          constructor
          · intro hxH
            obtain ⟨x₀, hx₀_int⟩ := hIntH
            obtain ⟨r_b, hr_b_pos, hBall₀⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀_int
            have hComboInt : ∀ t : ℝ, 0 < t → t < 1 →
                (1 - t) • x + t • x₀ ∈ interior (polyCellSet H) := by
              intro t ht0 _ht1
              let xt := (1 - t) • x + t • x₀
              refine interior_maximal ?_ Metric.isOpen_ball
                (Metric.mem_ball_self (mul_pos ht0 hr_b_pos))
              intro z hz r hr_mem
              let w : R3 := x₀ + t⁻¹ • (z - xt)
              have hw_mem : w ∈ polyCellSet H := by
                apply interior_subset; apply hBall₀
                rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
                  Real.norm_of_nonneg (le_of_lt (inv_pos.mpr ht0))]
                have hzn : ‖z - xt‖ < t * r_b := by simpa [Metric.mem_ball, dist_eq_norm] using hz
                calc t⁻¹ * ‖z - xt‖ < t⁻¹ * (t * r_b) := mul_lt_mul_of_pos_left hzn (inv_pos.mpr ht0)
                  _ = r_b := inv_mul_cancel_left₀ (ne_of_gt ht0) r_b
              have hz_eq : z = (1 - t) • x + t • w := by
                dsimp [w, xt]
                rw [smul_add, smul_smul, mul_inv_cancel₀ (ne_of_gt ht0), one_smul]
                abel
              rw [hz_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right]
              have hqx := hxH r hr_mem
              have hqw := hw_mem r hr_mem
              nlinarith
            rcases lt_trichotomy (inner ℝ q.1 x) q.2 with hlt | heq | hgt
            · let D : ℝ := |inner ℝ q.1 x₀ - inner ℝ q.1 x| + 1
              have hD_pos : 0 < D := by positivity
              let t : ℝ := min (1 / 2) ((q.2 - inner ℝ q.1 x) / (2 * D))
              have ht0 : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
              have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
              let xt := (1 - t) • x + t • x₀
              have hxt_lt : inner ℝ q.1 xt < q.2 := by
                dsimp [xt]
                rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
                have htd : t * (2 * D) ≤ q.2 - inner ℝ q.1 x :=
                  (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
                have hdiff_le : inner ℝ q.1 x₀ - inner ℝ q.1 x ≤ D := by
                  dsimp [D]; linarith [le_abs_self (inner ℝ q.1 x₀ - inner ℝ q.1 x)]
                nlinarith
              refine ⟨Hp, List.mem_filter.mpr ⟨by simp [Hp],
                @decide_eq_true _ (Classical.propDecidable _)
                  ⟨xt, hOpenIntLt ⟨hComboInt t ht0 ht1, hxt_lt⟩⟩⟩, ?_⟩
              rw [hHp_set]; exact ⟨hxH, le_of_lt hlt⟩
            · rcases lt_trichotomy (inner ℝ q.1 x₀) q.2 with hlt0 | heq0 | hgt0
              · refine ⟨Hp, List.mem_filter.mpr ⟨by simp [Hp],
                  @decide_eq_true _ (Classical.propDecidable _)
                    ⟨x₀, hOpenIntLt ⟨hx₀_int, hlt0⟩⟩⟩, ?_⟩
                rw [hHp_set]; exact ⟨hxH, le_of_eq heq⟩
              · have hv_pos : 0 < ‖q.1‖ := norm_pos_iff.mpr hq_ne
                have hs_pos : 0 < r_b / (2 * ‖q.1‖) := div_pos hr_b_pos (by linarith)
                let x' : R3 := x₀ - (r_b / (2 * ‖q.1‖)) • q.1
                have hx'_intH : x' ∈ interior (polyCellSet H) := by
                  apply hBall₀
                  rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
                    Real.norm_of_nonneg (le_of_lt hs_pos)]
                  have hcalc : r_b / (2 * ‖q.1‖) * ‖q.1‖ = r_b / 2 := by field_simp [ne_of_gt hv_pos]
                  linarith
                have hx'_lt : inner ℝ q.1 x' < q.2 := by
                  dsimp [x']
                  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, heq0]
                  have : 0 < (r_b / (2 * ‖q.1‖)) * ‖q.1‖ ^ 2 := mul_pos hs_pos (pow_pos hv_pos 2)
                  linarith
                refine ⟨Hp, List.mem_filter.mpr ⟨by simp [Hp],
                  @decide_eq_true _ (Classical.propDecidable _)
                    ⟨x', hOpenIntLt ⟨hx'_intH, hx'_lt⟩⟩⟩, ?_⟩
                rw [hHp_set]; exact ⟨hxH, le_of_eq heq⟩
              · refine ⟨Hm, List.mem_filter.mpr ⟨by simp [Hm],
                  @decide_eq_true _ (Classical.propDecidable _)
                    ⟨x₀, hOpenIntGt ⟨hx₀_int, hgt0⟩⟩⟩, ?_⟩
                rw [hHm_set]; exact ⟨hxH, le_of_eq heq.symm⟩
            · let D : ℝ := |inner ℝ q.1 x - inner ℝ q.1 x₀| + 1
              have hD_pos : 0 < D := by positivity
              let t : ℝ := min (1 / 2) ((inner ℝ q.1 x - q.2) / (2 * D))
              have ht0 : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
              have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
              let xt := (1 - t) • x + t • x₀
              have hxt_gt : q.2 < inner ℝ q.1 xt := by
                dsimp [xt]
                rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
                have htd : t * (2 * D) ≤ inner ℝ q.1 x - q.2 :=
                  (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
                have hdiff_le : inner ℝ q.1 x - inner ℝ q.1 x₀ ≤ D := by
                  dsimp [D]; linarith [le_abs_self (inner ℝ q.1 x - inner ℝ q.1 x₀)]
                nlinarith
              refine ⟨Hm, List.mem_filter.mpr ⟨by simp [Hm],
                @decide_eq_true _ (Classical.propDecidable _)
                  ⟨xt, hOpenIntGt ⟨hComboInt t ht0 ht1, hxt_gt⟩⟩⟩, ?_⟩
              rw [hHm_set]; exact ⟨hxH, le_of_lt hgt⟩
          · rintro ⟨Q, hQ, hxQ⟩
            have hmem := (List.mem_filter.mp hQ).1
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl
            · rw [hHp_set] at hxQ; exact hxQ.1
            · rw [hHm_set] at hxQ; exact hxQ.1
        · intro Q hQ
          have hmem := (List.mem_filter.mp hQ).1
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl
          · refine ⟨fun x hx => by rw [hHp_set] at hx; exact hx.1,
              fun _ => Or.inl (fun x hx => by rw [hHp_set] at hx; exact hx.2)⟩
          · refine ⟨fun x hx => by rw [hHm_set] at hx; exact hx.1,
              fun _ => Or.inr (fun x hx => by rw [hHm_set] at hx; exact hx.2)⟩
    have hSplitList : ∀ (q : R3 × ℝ) (cells : List PolyCell3),
        (∀ H ∈ cells, (interior (polyCellSet H)).Nonempty) →
        List.Pairwise disInt cells →
        (∀ Q ∈ ocSplitPolyCellsList q cells, (interior (polyCellSet Q)).Nonempty) ∧
        List.Pairwise disInt (ocSplitPolyCellsList q cells) ∧
        {x : R3 | ∃ H ∈ cells, x ∈ polyCellSet H} =
          {x : R3 | ∃ Q ∈ ocSplitPolyCellsList q cells, x ∈ polyCellSet Q} ∧
        (∀ Q ∈ ocSplitPolyCellsList q cells,
          (∃ H ∈ cells, polyCellSet Q ⊆ polyCellSet H) ∧
          (q.1 ≠ 0 →
            (∀ x ∈ polyCellSet Q, inner ℝ q.1 x ≤ q.2) ∨
            (∀ x ∈ polyCellSet Q, q.2 ≤ inner ℝ q.1 x))) := by
      intro q cells
      induction cells with
      | nil =>
        intro _ _; simp [ocSplitPolyCellsList]
      | cons H rest ih =>
        intro hInt hPW
        rw [List.pairwise_cons] at hPW
        have hOne := hSplitOneCell q H (hInt H List.mem_cons_self)
        have hRest := ih (fun H' hH' => hInt H' (List.mem_cons_of_mem _ hH')) hPW.2
        dsimp only [ocSplitPolyCellsList]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro Q hQ
          rcases List.mem_append.mp hQ with h1 | h2
          · exact hOne.1 Q h1
          · exact hRest.1 Q h2
        · rw [List.pairwise_append]
          refine ⟨hOne.2.1, hRest.2.1, fun Q₁ hQ₁ Q₂ hQ₂ => ?_⟩
          have hSub₁ := (hOne.2.2.2 Q₁ hQ₁).1
          obtain ⟨H₂, hH₂, hSub₂⟩ := (hRest.2.2.2 Q₂ hQ₂).1
          exact (hPW.1 H₂ hH₂).mono (interior_mono hSub₁) (interior_mono hSub₂)
        · ext x
          simp only [List.mem_cons, List.mem_append, Set.mem_setOf_eq]
          constructor
          · rintro ⟨H', rfl | hH', hx⟩
            · rw [hOne.2.2.1] at hx; rcases hx with ⟨Q, hQ, hxQ⟩; exact ⟨Q, Or.inl hQ, hxQ⟩
            · have hx' : x ∈ {z : R3 | ∃ H'' ∈ rest, z ∈ polyCellSet H''} := ⟨H', hH', hx⟩
              rw [hRest.2.2.1] at hx'; rcases hx' with ⟨Q, hQ, hxQ⟩; exact ⟨Q, Or.inr hQ, hxQ⟩
          · rintro ⟨Q, hQ₁ | hQ₂, hxQ⟩
            · refine ⟨H, Or.inl rfl, (hOne.2.2.2 Q hQ₁).1 hxQ⟩
            · obtain ⟨H₂, hH₂, hSub₂⟩ := (hRest.2.2.2 Q hQ₂).1
              exact ⟨H₂, Or.inr hH₂, hSub₂ hxQ⟩
        · intro Q hQ
          rcases List.mem_append.mp hQ with h1 | h2
          · exact ⟨⟨H, List.mem_cons_self, (hOne.2.2.2 Q h1).1⟩, (hOne.2.2.2 Q h1).2⟩
          · obtain ⟨⟨H₂, hH₂, hSub₂⟩, hp₂⟩ := hRest.2.2.2 Q h2
            exact ⟨⟨H₂, List.mem_cons_of_mem _ hH₂, hSub₂⟩, hp₂⟩
    intro ps
    induction ps with
    | nil =>
      intro X cells hPart
      exact ⟨hPart, fun Q hQ => ⟨⟨Q, hQ, Set.Subset.rfl⟩, fun _ hq => absurd hq List.not_mem_nil⟩⟩
    | cons q ps_rest ih =>
      intro X cells hPart
      have hStep := hSplitList q cells hPart.1 ((hPW_iff cells).mpr hPart.2.1)
      have hPart' : IsPolyCellPartition X (ocSplitPolyCellsList q cells) :=
        ⟨hStep.1, (hPW_iff _).mp hStep.2.1, hPart.2.2.trans hStep.2.2.1⟩
      obtain ⟨hPartMany, hPropsMany⟩ := ih X (ocSplitPolyCellsList q cells) hPart'
      dsimp only [ocSplitPolyCellsMany]
      refine ⟨hPartMany, fun Q hQ => ?_⟩
      obtain ⟨⟨Q₀, hQ₀, hSub₀⟩, hRestPlanes⟩ := hPropsMany Q hQ
      obtain ⟨⟨H₀, hH₀, hSubH₀⟩, hp₀⟩ := hStep.2.2.2 Q₀ hQ₀
      refine ⟨⟨H₀, hH₀, hSub₀.trans hSubH₀⟩, ?_⟩
      intro r hr hr_ne
      rcases List.mem_cons.mp hr with rfl | hr_rest
      · rcases hp₀ hr_ne with hle | hge
        · exact Or.inl (fun x hx => hle x (hSub₀ hx))
        · exact Or.inr (fun x hx => hge x (hSub₀ hx))
      · exact hRestPlanes r hr_rest hr_ne

  have hGPA_sub_const : ∀ {f : R3 → ℝ} (c : ℝ), IsGlobalPA f → IsGlobalPA (fun z => f z - c) := by
    intro f c ⟨hCont, cells, hPart, hAff⟩
    refine ⟨hCont.sub continuous_const, cells, hPart, fun H hH => ?_⟩
    obtain ⟨w, d, hd⟩ := hAff H hH
    exact ⟨w, d - c, fun x hx => by dsimp only; rw [hd x hx]; ring⟩

  have hGPA_abs : ∀ {f : R3 → ℝ}, IsGlobalPA f → IsGlobalPA (fun z => |f z|) := by
    intro f ⟨hCont, cells, hPart, hAff⟩
    let w_f : PolyCell3 → R3 := fun H => if h : H ∈ cells then (hAff H h).choose else 0
    let d_f : PolyCell3 → ℝ := fun H => if h : H ∈ cells then (hAff H h).choose_spec.choose else 0
    have hEq_f : ∀ H (hH : H ∈ cells), ∀ x ∈ polyCellSet H, f x = inner ℝ (w_f H) x + d_f H := by
      intro H hH x hx; dsimp only [w_f, d_f]; simp only [hH, ↓reduceDIte]
      exact (hAff H hH).choose_spec.choose_spec x hx
    let ps : List (R3 × ℝ) := cells.map (fun H => (w_f H, -d_f H))
    obtain ⟨hPart', hProps'⟩ := hSplitManyGen ps Set.univ cells hPart
    refine ⟨hCont.abs, ocSplitPolyCellsMany ps cells, hPart', fun Q hQ => ?_⟩
    obtain ⟨⟨H, hH, hSub⟩, hPl⟩ := hProps' Q hQ
    by_cases hw0 : w_f H = 0
    · refine ⟨0, |d_f H|, fun x hx => ?_⟩
      dsimp only
      rw [hEq_f H hH x (hSub hx), hw0, inner_zero_left, zero_add, zero_add]
    · have hp_mem : (w_f H, -d_f H) ∈ ps := List.mem_map_of_mem hH
      rcases hPl (w_f H, -d_f H) hp_mem hw0 with hle | hge
      · refine ⟨-w_f H, -d_f H, fun x hx => ?_⟩
        dsimp only
        have hfx := hEq_f H hH x (hSub hx)
        have hnp : f x ≤ 0 := by linarith [hle x hx]
        rw [abs_of_nonpos hnp, hfx, inner_neg_left]; ring
      · refine ⟨w_f H, d_f H, fun x hx => ?_⟩
        dsimp only
        have hfx := hEq_f H hH x (hSub hx)
        have hnn : 0 ≤ f x := by linarith [hge x hx]
        rw [abs_of_nonneg hnn, hfx]

  have hGPA_max : ∀ {f g : R3 → ℝ}, IsGlobalPA f → IsGlobalPA g →
      IsGlobalPA (fun z => max (f z) (g z)) := by
    intro f g ⟨hCont_f, cells_f, hPart_f, hAff_f⟩ ⟨hCont_g, cells_g, hPart_g, hAff_g⟩
    let cells₁ : List PolyCell3 := ocSplitPolyCellsMany (cells_g.flatMap id) cells_f
    obtain ⟨hPart₁, hProps₁⟩ := hSplitManyGen (cells_g.flatMap id) Set.univ cells_f hPart_f
    have hBoth₁ : ∀ Q₁ ∈ cells₁, ∃ (uf ug : R3) (bf bg : ℝ),
        ∀ x ∈ polyCellSet Q₁, f x = inner ℝ uf x + bf ∧ g x = inner ℝ ug x + bg := by
      intro Q₁ hQ₁
      obtain ⟨⟨H_f, hH_f, hSub_f⟩, hPl₁⟩ := hProps₁ Q₁ hQ₁
      obtain ⟨wf, df, hEq_f⟩ := hAff_f H_f hH_f
      obtain ⟨q₀, hq₀_int⟩ := hPart₁.1 Q₁ hQ₁
      have hq₀_univ : q₀ ∈ Set.univ := Set.mem_univ q₀
      rw [hPart_g.2.2] at hq₀_univ
      obtain ⟨H_g, hH_g, hq₀_Hg⟩ := hq₀_univ
      obtain ⟨wg, dg, hEq_g⟩ := hAff_g H_g hH_g
      have hSub_g : polyCellSet Q₁ ⊆ polyCellSet H_g :=
        hPolySub_of_int_and_split hq₀_int hq₀_Hg (fun q hq hq0 =>
          hPl₁ q (List.mem_flatMap.mpr ⟨H_g, hH_g, hq⟩) hq0)
      exact ⟨wf, wg, df, dg, fun x hx => ⟨hEq_f x (hSub_f hx), hEq_g x (hSub_g hx)⟩⟩
    let uf₁ : PolyCell3 → R3 := fun Q => if h : Q ∈ cells₁ then (hBoth₁ Q h).choose else 0
    let ug₁ : PolyCell3 → R3 := fun Q =>
      if h : Q ∈ cells₁ then (hBoth₁ Q h).choose_spec.choose else 0
    let bf₁ : PolyCell3 → ℝ := fun Q =>
      if h : Q ∈ cells₁ then (hBoth₁ Q h).choose_spec.choose_spec.choose else 0
    let bg₁ : PolyCell3 → ℝ := fun Q =>
      if h : Q ∈ cells₁ then (hBoth₁ Q h).choose_spec.choose_spec.choose_spec.choose else 0
    have hEq₁ : ∀ Q (hQ : Q ∈ cells₁), ∀ x ∈ polyCellSet Q,
        f x = inner ℝ (uf₁ Q) x + bf₁ Q ∧ g x = inner ℝ (ug₁ Q) x + bg₁ Q := by
      intro Q hQ x hx; dsimp only [uf₁, ug₁, bf₁, bg₁]; simp only [hQ, ↓reduceDIte]
      exact (hBoth₁ Q hQ).choose_spec.choose_spec.choose_spec.choose_spec x hx
    let ps₂ : List (R3 × ℝ) := cells₁.map (fun Q => (uf₁ Q - ug₁ Q, bg₁ Q - bf₁ Q))
    obtain ⟨hPart₂, hProps₂⟩ := hSplitManyGen ps₂ Set.univ cells₁ hPart₁
    refine ⟨hCont_f.max hCont_g, ocSplitPolyCellsMany ps₂ cells₁, hPart₂, fun Q₂ hQ₂ => ?_⟩
    obtain ⟨⟨Q₁, hQ₁, hSub₂⟩, hPl₂⟩ := hProps₂ Q₂ hQ₂
    by_cases hdu : uf₁ Q₁ - ug₁ Q₁ = 0
    · have hu_eq : uf₁ Q₁ = ug₁ Q₁ := sub_eq_zero.mp hdu
      rcases le_total (bf₁ Q₁) (bg₁ Q₁) with hle | hge
      · refine ⟨ug₁ Q₁, bg₁ Q₁, fun x hx => ?_⟩
        dsimp only
        obtain ⟨hfx, hgx⟩ := hEq₁ Q₁ hQ₁ x (hSub₂ hx)
        rw [max_eq_right (by rw [hfx, hgx, hu_eq]; linarith), hgx]
      · refine ⟨uf₁ Q₁, bf₁ Q₁, fun x hx => ?_⟩
        dsimp only
        obtain ⟨hfx, hgx⟩ := hEq₁ Q₁ hQ₁ x (hSub₂ hx)
        rw [max_eq_left (by rw [hfx, hgx, hu_eq]; linarith), hfx]
    · have hp_mem : (uf₁ Q₁ - ug₁ Q₁, bg₁ Q₁ - bf₁ Q₁) ∈ ps₂ := List.mem_map_of_mem hQ₁
      rcases hPl₂ _ hp_mem hdu with hle | hge
      · refine ⟨ug₁ Q₁, bg₁ Q₁, fun x hx => ?_⟩
        dsimp only
        obtain ⟨hfx, hgx⟩ := hEq₁ Q₁ hQ₁ x (hSub₂ hx)
        have h_ord : f x ≤ g x := by
          have hi := hle x hx; rw [inner_sub_left] at hi; linarith
        rw [max_eq_right h_ord, hgx]
      · refine ⟨uf₁ Q₁, bf₁ Q₁, fun x hx => ?_⟩
        dsimp only
        obtain ⟨hfx, hgx⟩ := hEq₁ Q₁ hQ₁ x (hSub₂ hx)
        have h_ord : g x ≤ f x := by
          have hi := hge x hx; rw [inner_sub_left] at hi; linarith
        rw [max_eq_left h_ord, hfx]

  
  
  
  have hInnerCross1 : ∀ a b : R3, inner ℝ (crossR3 a b) a = 0 := by
    intro a b; rw [hInner3]; dsimp [crossR3]; rw [hMk0, hMk1, hMk2]; ring
  have hInnerCross2 : ∀ a b : R3, inner ℝ (crossR3 a b) b = 0 := by
    intro a b; rw [hInner3]; dsimp [crossR3]; rw [hMk0, hMk1, hMk2]; ring
  have hCrossLagrange : ∀ a b : R3,
      ‖crossR3 a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - (inner ℝ a b) ^ 2 := by
    intro a b
    rw [hNormSq3, hNormSq3, hNormSq3, hInner3]
    dsimp [crossR3]; rw [hMk0, hMk1, hMk2]; ring
  have hTripleCross : ∀ a b c : R3,
      crossR3 (crossR3 a b) c = (inner ℝ a c) • b - (inner ℝ b c) • a := by
    intro a b c
    refine hR3_ext ?_ ?_ ?_ <;>
      { dsimp [crossR3]
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hInner3, hMk0, hMk1, hMk2]
        ring }

  have hFiniteLineCompl : ∀ (W : Set R3) (lines : List (R3 × R3)),
      IsOpen W → IsPreconnected W →
      IsPreconnected (W \ {x : R3 | ∃ l ∈ lines, ∃ t : ℝ, x = l.1 + t • l.2}) := by
    have hAvoidPlanes : ∀ (ps : List (R3 × ℝ)), (∀ q ∈ ps, q.1 ≠ 0) →
        ∀ (c : R3) (ρ : ℝ), 0 < ρ →
          ∃ (c' : R3) (ρ' : ℝ), 0 < ρ' ∧
            Metric.closedBall c' ρ' ⊆ Metric.closedBall c ρ ∧
            ∀ q ∈ ps, ∀ x ∈ Metric.closedBall c' ρ', inner ℝ q.1 x ≠ q.2 := by
      intro ps
      induction ps with
      | nil =>
        intro _ c ρ hρ
        exact ⟨c, ρ, hρ, Set.Subset.rfl, fun _ hq => absurd hq List.not_mem_nil⟩
      | cons q rest ih =>
        intro hps c ρ hρ
        have hq0 : q.1 ≠ 0 := hps q List.mem_cons_self
        have hnq_pos : 0 < ‖q.1‖ := norm_pos_iff.mpr hq0
        have hStep1 : ∃ (c₁ : R3) (ρ₁ : ℝ), 0 < ρ₁ ∧
            Metric.closedBall c₁ ρ₁ ⊆ Metric.closedBall c ρ ∧
            ∀ x ∈ Metric.closedBall c₁ ρ₁, inner ℝ q.1 x ≠ q.2 := by
          by_cases hne : inner ℝ q.1 c ≠ q.2
          · let d : ℝ := |inner ℝ q.1 c - q.2|
            have hd_pos : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hne)
            let ρ₁ : ℝ := min ρ (d / (2 * ‖q.1‖))
            have hρ₁_pos : 0 < ρ₁ := lt_min hρ (div_pos hd_pos (by linarith))
            refine ⟨c, ρ₁, hρ₁_pos, Metric.closedBall_subset_closedBall (min_le_left _ _), ?_⟩
            intro x hx hEq
            have hx_norm : ‖x - c‖ ≤ d / (2 * ‖q.1‖) := by
              rw [Metric.mem_closedBall, dist_eq_norm] at hx
              exact le_trans hx (min_le_right _ _)
            have hcs : |inner ℝ q.1 (x - c)| ≤ d / 2 := by
              calc |inner ℝ q.1 (x - c)| ≤ ‖q.1‖ * ‖x - c‖ := abs_real_inner_le_norm _ _
                _ ≤ ‖q.1‖ * (d / (2 * ‖q.1‖)) := mul_le_mul_of_nonneg_left hx_norm (le_of_lt hnq_pos)
                _ = d / 2 := by field_simp [ne_of_gt hnq_pos]
            rw [inner_sub_right, hEq, abs_sub_comm] at hcs
            dsimp [d] at hcs
            linarith
          · have heq : inner ℝ q.1 c = q.2 := not_ne_iff.mp hne
            let c₁ : R3 := c + (ρ / (2 * ‖q.1‖)) • q.1
            let ρ₁ : ℝ := ρ / 4
            have hρ₁_pos : 0 < ρ₁ := by dsimp [ρ₁]; linarith
            have hSub : Metric.closedBall c₁ ρ₁ ⊆ Metric.closedBall c ρ := by
              intro x hx
              rw [Metric.mem_closedBall, dist_eq_norm] at hx ⊢
              have htri : ‖x - c‖ ≤ ‖x - c₁‖ + ‖c₁ - c‖ := by
                simpa [sub_add_sub_cancel] using norm_add_le (x - c₁) (c₁ - c)
              have hc1_norm : ‖c₁ - c‖ = ρ / 2 := by
                dsimp [c₁]
                rw [add_sub_cancel_left, norm_smul,
                  Real.norm_of_nonneg (le_of_lt (div_pos hρ (by linarith)))]
                field_simp [ne_of_gt hnq_pos]
              dsimp [ρ₁] at hx
              linarith
            refine ⟨c₁, ρ₁, hρ₁_pos, hSub, fun x hx hEq => ?_⟩
            have hc1_val : inner ℝ q.1 c₁ = q.2 + (ρ / 2) * ‖q.1‖ := by
              dsimp [c₁]
              rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, heq]
              have : (ρ / (2 * ‖q.1‖)) * ‖q.1‖ ^ 2 = (ρ / 2) * ‖q.1‖ := by
                field_simp [ne_of_gt hnq_pos]
              linarith
            have hcs : |inner ℝ q.1 (x - c₁)| ≤ (ρ / 4) * ‖q.1‖ := by
              rw [Metric.mem_closedBall, dist_eq_norm] at hx
              calc |inner ℝ q.1 (x - c₁)| ≤ ‖q.1‖ * ‖x - c₁‖ := abs_real_inner_le_norm _ _
                _ ≤ ‖q.1‖ * (ρ / 4) := mul_le_mul_of_nonneg_left hx (le_of_lt hnq_pos)
                _ = (ρ / 4) * ‖q.1‖ := by ring
            rw [inner_sub_right, hEq, hc1_val] at hcs
            have hlo := (abs_le.mp hcs).1
            have hpos : 0 < (ρ / 4) * ‖q.1‖ := mul_pos (by linarith) hnq_pos
            linarith
        obtain ⟨c₁, ρ₁, hρ₁_pos, hSub₁, hAv₁⟩ := hStep1
        obtain ⟨c', ρ', hρ'_pos, hSub', hAv'⟩ :=
          ih (fun r hr => hps r (List.mem_cons_of_mem _ hr)) c₁ ρ₁ hρ₁_pos
        refine ⟨c', ρ', hρ'_pos, hSub'.trans hSub₁, fun r hr x hx => ?_⟩
        rcases List.mem_cons.mp hr with rfl | hrest
        · exact hAv₁ x (hSub' hx)
        · exact hAv' r hrest x hx

    have hPickAvoid : ∀ (ps : List (R3 × ℝ)), (∀ q ∈ ps, q.1 ≠ 0) →
        ∀ (c : R3) (r : ℝ), 0 < r → ∃ w ∈ Metric.ball c r, ∀ q ∈ ps, inner ℝ q.1 w ≠ q.2 := by
      intro ps hps c r hr
      obtain ⟨c', ρ', hρ'_pos, hSub, hAv⟩ := hAvoidPlanes ps hps c (r / 2) (by linarith)
      have hc'_mem : c' ∈ Metric.closedBall c' ρ' := Metric.mem_closedBall_self (le_of_lt hρ'_pos)
      exact ⟨c', Metric.closedBall_subset_ball (by linarith) (hSub hc'_mem),
        fun q hq => hAv q hq c' hc'_mem⟩

    let perpVec : R3 → R3 := fun d =>
      if d 0 = 0 ∧ d 1 = 0 then BraidClosure.mkR3 1 0 0 else BraidClosure.mkR3 (-d 1) (d 0) 0
    have hPerpProps : ∀ d : R3, perpVec d ≠ 0 ∧ inner ℝ (perpVec d) d = 0 := by
      intro d
      dsimp [perpVec]
      split_ifs with h01
      · refine ⟨?_, ?_⟩
        · intro h0
          have hc0 := congrArg (fun v : R3 => v 0) h0
          rw [hMk0] at hc0; norm_num at hc0
        · rw [hInner3, hMk0, hMk1, hMk2, h01.1]; ring
      · refine ⟨?_, ?_⟩
        · intro h0
          have hc0 := congrArg (fun v : R3 => v 0) h0
          have hc1 := congrArg (fun v : R3 => v 1) h0
          rw [hMk0] at hc0; rw [hMk1] at hc1
          simp only [PiLp.zero_apply] at hc0 hc1
          exact h01 ⟨hc1, by linarith⟩
        · rw [hInner3, hMk0, hMk1, hMk2]; ring

    intro W lines hOpenW hPreW
    let L_set : Set R3 := {x : R3 | ∃ l ∈ lines, ∃ t : ℝ, x = l.1 + t • l.2}
    have hBallMinusNe : ∀ (c : R3) (r : ℝ), 0 < r → (Metric.ball c r \ L_set).Nonempty := by
      intro c r hr
      let ps : List (R3 × ℝ) := lines.map (fun l => (perpVec l.2, inner ℝ (perpVec l.2) l.1))
      have hps : ∀ q ∈ ps, q.1 ≠ 0 := by
        intro q hq; rcases List.mem_map.mp hq with ⟨l, _, rfl⟩; exact (hPerpProps l.2).1
      obtain ⟨w, hw_ball, hw_av⟩ := hPickAvoid ps hps c r hr
      refine ⟨w, hw_ball, ?_⟩
      rintro ⟨l, hl, t, rfl⟩
      have h_eq : inner ℝ (perpVec l.2) (l.1 + t • l.2) = inner ℝ (perpVec l.2) l.1 := by
        rw [inner_add_right, real_inner_smul_right, (hPerpProps l.2).2, mul_zero, add_zero]
      exact hw_av _ (List.mem_map_of_mem hl) h_eq

    let avoidLineNormal : R3 → (R3 × R3) → R3 := fun a l =>
      let m := crossR3 (a - l.1) l.2
      if m = 0 then perpVec (a - l.1) else m
    have hAvoidNormProps : ∀ (a : R3) (l : R3 × R3), a ∉ L_set → l ∈ lines →
        let u := avoidLineNormal a l
        u ≠ 0 ∧ inner ℝ u a = inner ℝ u l.1 ∧ inner ℝ u l.2 = 0 := by
      intro a l ha_not hl
      dsimp only [avoidLineNormal]
      by_cases hm : crossR3 (a - l.1) l.2 = 0
      · rw [if_pos hm]
        have hl2_zero : l.2 = 0 := by
          by_contra hl2_ne
          have hpos : 0 < inner ℝ l.2 l.2 := real_inner_self_pos.mpr hl2_ne
          have htc := hTripleCross (a - l.1) l.2 l.2
          rw [hm] at htc
          have hc0 : crossR3 0 l.2 = 0 := by
            refine hR3_ext ?_ ?_ ?_ <;> { dsimp [crossR3]; simp [hMk0, hMk1, hMk2] }
          rw [hc0] at htc
          have hsub_eq : (inner ℝ l.2 l.2) • (a - l.1) = (inner ℝ (a - l.1) l.2) • l.2 := by
            exact (sub_eq_zero.mp htc.symm).symm
          let t : ℝ := (inner ℝ l.2 l.2)⁻¹ * inner ℝ (a - l.1) l.2
          have ha_eq : a = l.1 + t • l.2 := by
            have hsmul := congrArg (fun v : R3 => (inner ℝ l.2 l.2)⁻¹ • v) hsub_eq
            simp only [smul_smul, inv_mul_cancel₀ (ne_of_gt hpos), one_smul] at hsmul
            calc a = l.1 + (a - l.1) := by abel
              _ = l.1 + t • l.2 := congrArg (l.1 + ·) hsmul
          exact ha_not ⟨l, hl, t, ha_eq⟩
        obtain ⟨hne, horth⟩ := hPerpProps (a - l.1)
        rw [inner_sub_right] at horth
        exact ⟨hne, sub_eq_zero.mp horth, by rw [hl2_zero, inner_zero_right]⟩
      · rw [if_neg hm]
        have h1 := hInnerCross1 (a - l.1) l.2
        rw [inner_sub_right] at h1
        exact ⟨hm, sub_eq_zero.mp h1, hInnerCross2 (a - l.1) l.2⟩

    have hSegDisj : ∀ (p₀ z : R3), p₀ ∉ L_set →
        (∀ l ∈ lines, inner ℝ (avoidLineNormal p₀ l) z ≠ inner ℝ (avoidLineNormal p₀ l) l.1) →
        ∀ x ∈ segment ℝ p₀ z, x ∉ L_set := by
      intro p₀ z hp₀ hz_av x hx_seg hx_L
      rw [segment_eq_image] at hx_seg
      rcases hx_seg with ⟨θ, _hθ_mem, rfl⟩
      rcases hx_L with ⟨l, hl, t, hEq⟩
      dsimp only at hEq
      by_cases hθ0 : θ = 0
      · rw [hθ0, sub_zero, one_smul, zero_smul, add_zero] at hEq
        exact hp₀ ⟨l, hl, t, hEq⟩
      · obtain ⟨_, hua, hul2⟩ := hAvoidNormProps p₀ l hp₀ hl
        let u := avoidLineNormal p₀ l
        have h_in := congrArg (fun v : R3 => inner ℝ u v) hEq
        dsimp only [u] at h_in
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
          inner_add_right, real_inner_smul_right, hua, hul2, mul_zero, add_zero] at h_in
        have hdiff0 : θ * (inner ℝ u z - inner ℝ u l.1) = 0 := by linarith
        have huz_eq : inner ℝ u z = inner ℝ u l.1 :=
          sub_eq_zero.mp ((mul_eq_zero.mp hdiff0).resolve_left hθ0)
        exact hz_av l hl huz_eq

    have hPuncBallPre : ∀ (c : R3) (r : ℝ), 0 < r → IsPreconnected (Metric.ball c r \ L_set) := by
      intro c r hr
      refine hPre_of_pair (fun a ⟨ha_ball, ha_not⟩ b ⟨hb_ball, hb_not⟩ => ?_)
      let ps_a : List (R3 × ℝ) :=
        lines.map (fun l => (avoidLineNormal a l, inner ℝ (avoidLineNormal a l) l.1))
      let ps_b : List (R3 × ℝ) :=
        lines.map (fun l => (avoidLineNormal b l, inner ℝ (avoidLineNormal b l) l.1))
      have hps_ab : ∀ q ∈ ps_a ++ ps_b, q.1 ≠ 0 := by
        intro q hq
        rcases List.mem_append.mp hq with hqa | hqb
        · rcases List.mem_map.mp hqa with ⟨l, hl, rfl⟩
          exact (hAvoidNormProps a l ha_not hl).1
        · rcases List.mem_map.mp hqb with ⟨l, hl, rfl⟩
          exact (hAvoidNormProps b l hb_not hl).1
      obtain ⟨z, hz_ball, hz_av⟩ := hPickAvoid (ps_a ++ ps_b) hps_ab c r hr
      have hz_ava : ∀ l ∈ lines,
          inner ℝ (avoidLineNormal a l) z ≠ inner ℝ (avoidLineNormal a l) l.1 :=
        fun l hl => hz_av _ (List.mem_append_left _ (List.mem_map_of_mem hl))
      have hz_avb : ∀ l ∈ lines,
          inner ℝ (avoidLineNormal b l) z ≠ inner ℝ (avoidLineNormal b l) l.1 :=
        fun l hl => hz_av _ (List.mem_append_right _ (List.mem_map_of_mem hl))
      let P : Set R3 := segment ℝ a z ∪ segment ℝ z b
      have hP_sub : P ⊆ Metric.ball c r \ L_set := by
        rintro x (hx_az | hx_zb)
        · exact ⟨(convex_ball c r).segment_subset ha_ball hz_ball hx_az,
            hSegDisj a z ha_not hz_ava x hx_az⟩
        · have hx_bz : x ∈ segment ℝ b z := by rwa [segment_symm ℝ b z]
          exact ⟨(convex_ball c r).segment_subset hz_ball hb_ball hx_zb,
            hSegDisj b z hb_not hz_avb x hx_bz⟩
      refine ⟨P, hP_sub, ?_, Or.inl (left_mem_segment ℝ a z), Or.inr (right_mem_segment ℝ z b)⟩
      exact (convex_segment a z).isPreconnected.union z
        (right_mem_segment ℝ a z) (left_mem_segment ℝ z b) (convex_segment z b).isPreconnected

    intro O₁ O₂ hOpen₁ hOpen₂ hCov ⟨a₁, ha₁_WL, ha₁_O₁⟩ ⟨a₂, ha₂_WL, ha₂_O₂⟩
    by_contra hNoInter
    let U₁ : Set R3 := {w : R3 | ∃ r : ℝ, 0 < r ∧ Metric.ball w r ⊆ W ∧ Metric.ball w r \ L_set ⊆ O₁}
    let U₂ : Set R3 := {w : R3 | ∃ r : ℝ, 0 < r ∧ Metric.ball w r ⊆ W ∧ Metric.ball w r \ L_set ⊆ O₂}
    have hOpen_Uk : ∀ O : Set R3,
        IsOpen {w : R3 | ∃ r : ℝ, 0 < r ∧ Metric.ball w r ⊆ W ∧ Metric.ball w r \ L_set ⊆ O} := by
      intro O
      rw [Metric.isOpen_iff]
      rintro w ⟨r, hr, hBW, hBO⟩
      refine ⟨r / 2, by linarith, fun w' hw' => ⟨r / 2, by linarith, ?_, ?_⟩⟩
      · intro x hx
        apply hBW
        rw [Metric.mem_ball] at hw' hx ⊢
        linarith [dist_triangle x w' w]
      · rintro x ⟨hx, hxL⟩
        apply hBO
        refine ⟨?_, hxL⟩
        rw [Metric.mem_ball] at hw' hx ⊢
        linarith [dist_triangle x w' w]
    have hCovW : W ⊆ U₁ ∪ U₂ := by
      intro w hw
      obtain ⟨r, hr, hBW⟩ := Metric.isOpen_iff.mp hOpenW w hw
      let B' : Set R3 := Metric.ball w r \ L_set
      have hB'_cov : B' ⊆ O₁ ∪ O₂ := fun _ hx => hCov ⟨hBW hx.1, hx.2⟩
      by_cases h1 : (B' ∩ O₂).Nonempty
      · by_cases h2 : (B' ∩ O₁).Nonempty
        · obtain ⟨x, hxB', hx12⟩ := (hPuncBallPre w r hr) O₁ O₂ hOpen₁ hOpen₂ hB'_cov h2 h1
          exact False.elim (hNoInter ⟨x, ⟨hBW hxB'.1, hxB'.2⟩, hx12⟩)
        · right
          refine ⟨r, hr, hBW, fun x hx => ?_⟩
          rcases hB'_cov hx with hxO₁ | hxO₂
          · exact False.elim (h2 ⟨x, hx, hxO₁⟩)
          · exact hxO₂
      · left
        refine ⟨r, hr, hBW, fun x hx => ?_⟩
        rcases hB'_cov hx with hxO₁ | hxO₂
        · exact hxO₁
        · exact False.elim (h1 ⟨x, hx, hxO₂⟩)
    have hNe₁ : (W ∩ U₁).Nonempty := by
      obtain ⟨r₁, hr₁, hB₁⟩ := Metric.isOpen_iff.mp (hOpenW.inter hOpen₁) a₁ ⟨ha₁_WL.1, ha₁_O₁⟩
      exact ⟨a₁, ha₁_WL.1, r₁, hr₁, fun x hx => (hB₁ hx).1, fun x hx => (hB₁ hx.1).2⟩
    have hNe₂ : (W ∩ U₂).Nonempty := by
      obtain ⟨r₂, hr₂, hB₂⟩ := Metric.isOpen_iff.mp (hOpenW.inter hOpen₂) a₂ ⟨ha₂_WL.1, ha₂_O₂⟩
      exact ⟨a₂, ha₂_WL.1, r₂, hr₂, fun x hx => (hB₂ hx).1, fun x hx => (hB₂ hx.1).2⟩
    obtain ⟨w_s, _hw_W, ⟨r₁, hr₁, hBW₁, hBO₁⟩, ⟨r₂, hr₂, _, hBO₂⟩⟩ :=
      hPreW U₁ U₂ (hOpen_Uk O₁) (hOpen_Uk O₂) hCovW hNe₁ hNe₂
    obtain ⟨x_s, hx_ball, hx_notL⟩ := hBallMinusNe w_s (min r₁ r₂) (lt_min hr₁ hr₂)
    have hx_b1 : x_s ∈ Metric.ball w_s r₁ := Metric.ball_subset_ball (min_le_left _ _) hx_ball
    have hx_b2 : x_s ∈ Metric.ball w_s r₂ := Metric.ball_subset_ball (min_le_right _ _) hx_ball
    exact hNoInter ⟨x_s, ⟨hBW₁ hx_b1, hx_notL⟩, hBO₁ ⟨hx_b1, hx_notL⟩, hBO₂ ⟨hx_b2, hx_notL⟩⟩

  
  
  
  have hArrCylNhd : ∀ (planes : List (R3 × ℝ)) (R_box c : ℝ) (G : R3 → ℝ)
      (cells_G : List PolyCell3) (y : R3),
      Continuous G →
      HasCubeGridPlanes planes R_box 1 →
      IsPolyCellPartition Set.univ cells_G →
      (∀ H ∈ cells_G,
        (∃ w d, ∀ x ∈ polyCellSet H, G x = inner ℝ w x + d) ∧
        ∀ q ∈ H, q.1 ≠ 0 → q ∈ planes) →
      (∀ ν ∈ arrRealizable planes R_box, arrRank planes ν = 0 →
        G (arrBary planes R_box ν) ≠ c) →
      y ∈ openCube3 R_box →
      G y = c →
      (∃ (v_up : R3) (t_max : ℝ), 0 < t_max ∧
        ∀ t : ℝ, 0 < t → t < t_max → c < G (y + t • v_up)) ∧
      (∀ U_amb : Set R3, IsOpen U_amb → y ∈ U_amb →
        ∃ V : Set R3,
          IsOpen V ∧ y ∈ V ∧ V ⊆ U_amb ∧
          {z : R3 | z ∈ V ∧ G z < c}.Nonempty ∧
          IsPreconnected {z : R3 | z ∈ V ∧ G z < c} ∧
          {z : R3 | z ∈ V ∧ c < G z}.Nonempty ∧
          IsPreconnected {z : R3 | z ∈ V ∧ c < G z}) := by
    intro planes R_box c G cells_G y hCont_G hGrid hPart_G hCells_G hAvoid hy_box hy_val
    obtain ⟨hArr_refl, _hArr_trans, _hArr_anti, hArr_pt, hArr_memFace, hArr_subFace,
        _hArr_rk, _hArr_lt, hArr_nhd, hArr_verts0, _hArr_rest⟩ := hArr planes R_box 1 hGrid

    have hFaceSub : ∀ z ∈ closedCube3 R_box, ∀ H ∈ cells_G, z ∈ polyCellSet H →
        arrClosedFace planes R_box (arrPtSign planes z) ⊆ polyCellSet H := by
      intro z _hz_box H hH hz_H x hx_face q hq
      by_cases hq0 : q.1 = 0
      · have hz_q := hz_H q hq
        rw [hq0, inner_zero_left] at hz_q ⊢
        exact hz_q
      · have hq_in : q ∈ planes := (hCells_G H hH).2 q hq hq0
        obtain ⟨idx, hidx, hq_eq⟩ := List.mem_iff_getElem.mp hq_in
        let i : Fin planes.length := ⟨idx, hidx⟩
        have hz_le : inner ℝ (planes[i.val]'i.isLt).1 z ≤ (planes[i.val]'i.isLt).2 := by
          simpa only [i, hq_eq] using hz_H q hq
        have h_ne2 : arrPtSign planes z i ≠ 2 := by
          dsimp [arrPtSign]
          split_ifs with h1 h2
          · decide
          · decide
          · exact False.elim ((lt_or_eq_of_le hz_le).elim h1 h2)
        have hx_le := (hx_face.2 i).1 h_ne2
        simpa only [i, hq_eq] using hx_le

    have hy_closed : y ∈ closedCube3 R_box := fun j => le_of_lt (hy_box j)
    let τ_y : ArrSign planes.length := arrPtSign planes y
    have hτ_real : τ_y ∈ arrRealizable planes R_box := (hArr_pt y hy_closed).1
    have hy_rel : y ∈ arrRelInt planes R_box τ_y := (hArr_pt y hy_closed).2
    have hy_face : y ∈ arrClosedFace planes R_box τ_y :=
      (hArr_memFace τ_y hτ_real y hy_closed).mpr (hArr_refl τ_y)
    have hy_univ : y ∈ Set.univ := Set.mem_univ y
    rw [hPart_G.2.2] at hy_univ
    obtain ⟨H₀, hH₀, hy_H₀⟩ := hy_univ
    obtain ⟨⟨w₀, d₀, hG_H₀⟩, _⟩ := hCells_G H₀ hH₀
    obtain ⟨ν, hν_verts0⟩ := (hArr_verts0 τ_y hτ_real).1
    obtain ⟨hν_real, hν_rk, hν_le⟩ :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hν_verts0
    let x₀ : R3 := arrBary planes R_box ν
    have hx₀_rel : x₀ ∈ arrRelInt planes R_box ν := (hArr_verts0 ν hν_real).2.2.1
    have hx₀_face_ν : x₀ ∈ arrClosedFace planes R_box ν :=
      (hArr_memFace ν hν_real x₀ hx₀_rel.1).mpr (by rw [hx₀_rel.2]; exact hArr_refl ν)
    have hx₀_face : x₀ ∈ arrClosedFace planes R_box τ_y :=
      ((hArr_subFace ν hν_real τ_y hτ_real).mpr hν_le) hx₀_face_ν
    have hx₀_H₀ : x₀ ∈ polyCellSet H₀ := hFaceSub y hy_closed H₀ hH₀ hy_H₀ hx₀_face
    have hdiff_submod : y - x₀ ∈ arrDirSubmod planes τ_y := by
      intro i hi1
      have hy_i := hy_face.2 i
      have hx₀_i := hx₀_face.2 i
      have h12 : τ_y i ≠ 2 := by rw [hi1]; decide
      have h10 : τ_y i ≠ 0 := by rw [hi1]; decide
      have heq_y : inner ℝ (planes[i.val]'i.isLt).1 y = (planes[i.val]'i.isLt).2 :=
        le_antisymm (hy_i.1 h12) (hy_i.2 h10)
      have heq_x₀ : inner ℝ (planes[i.val]'i.isLt).1 x₀ = (planes[i.val]'i.isLt).2 :=
        le_antisymm (hx₀_i.1 h12) (hx₀_i.2 h10)
      rw [inner_sub_right, heq_y, heq_x₀, sub_self]
    have hw₀_diff_ne : inner ℝ w₀ (y - x₀) ≠ 0 := by
      intro h0
      have hGy := hG_H₀ y hy_H₀
      have hGx₀ := hG_H₀ x₀ hx₀_H₀
      have hsub : inner ℝ w₀ (y - x₀) = G y - G x₀ := by
        rw [inner_sub_right, hGy, hGx₀]; ring
      exact hAvoid ν hν_real hν_rk (by linarith [hy_val])

    let s_dir : ℝ := if 0 < inner ℝ w₀ (y - x₀) then 1 else -1
    let v_dir : R3 := s_dir • (y - x₀)
    have hv_dir_submod : v_dir ∈ arrDirSubmod planes τ_y :=
      (arrDirSubmod planes τ_y).smul_mem s_dir hdiff_submod
    have hv_dir_pos_inner : 0 < inner ℝ w₀ v_dir := by
      dsimp [v_dir, s_dir]; rw [real_inner_smul_right]
      split_ifs with hpos
      · linarith
      · have hlt : inner ℝ w₀ (y - x₀) < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hw₀_diff_ne
        linarith
    have hv_dir_ne : v_dir ≠ 0 := by
      intro h0; rw [h0, inner_zero_right] at hv_dir_pos_inner; linarith
    have hv_dir_norm_pos : 0 < ‖v_dir‖ := norm_pos_iff.mpr hv_dir_ne
    let e₃ : R3 := ‖v_dir‖⁻¹ • v_dir
    have he₃_submod : e₃ ∈ arrDirSubmod planes τ_y :=
      (arrDirSubmod planes τ_y).smul_mem ‖v_dir‖⁻¹ hv_dir_submod
    have he₃_norm : ‖e₃‖ = 1 := by
      dsimp [e₃]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hv_dir_norm_pos)),
        inv_mul_cancel₀ (ne_of_gt hv_dir_norm_pos)]
    let α : ℝ := inner ℝ w₀ e₃
    have hα_pos : 0 < α := by
      dsimp [α, e₃]; rw [real_inner_smul_right]
      exact mul_pos (inv_pos.mpr hv_dir_norm_pos) hv_dir_pos_inner

    obtain ⟨ε_box, hε_box_pos, hBall_box0⟩ :=
      Metric.isOpen_iff.mp (hOpenCube R_box) y hy_box
    obtain ⟨ε_arr, hε_arr_pos, hArr_ball, hArr_dir⟩ := hArr_nhd τ_y hτ_real y hy_rel
    let ε : ℝ := min ε_box ε_arr
    have hε_pos : 0 < ε := lt_min hε_box_pos hε_arr_pos
    have hBall_box : Metric.ball y ε ⊆ openCube3 R_box :=
      (Metric.ball_subset_ball (min_le_left _ _)).trans hBall_box0
    have hSlope : ∀ z ∈ Metric.ball y (ε / 2), ∀ t : ℝ, |t| < ε / 2 →
        G (z + t • e₃) = G z + α * t := by
      intro z hz t ht
      let z' : R3 := z + t • e₃
      have hz_eps : z ∈ Metric.ball y ε := Metric.ball_subset_ball (by linarith) hz
      have hz'_eps : z' ∈ Metric.ball y ε := by
        rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
        have htri : ‖z + t • e₃ - y‖ ≤ ‖z - y‖ + ‖t • e₃‖ := by
          simpa [sub_add_eq_add_sub] using norm_add_le (z - y) (t • e₃)
        rw [norm_smul t e₃, Real.norm_eq_abs, he₃_norm, mul_one] at htri
        linarith
      have hz_closed : z ∈ closedCube3 R_box := fun j => le_of_lt (hBall_box hz_eps j)
      have hz'_closed : z' ∈ closedCube3 R_box := fun j => le_of_lt (hBall_box hz'_eps j)
      have hz_le_arr : arrSignLe τ_y (arrPtSign planes z) :=
        hArr_ball z ⟨Metric.ball_subset_ball (min_le_right _ _) hz_eps, hz_closed⟩
      have hz'_le_arr : arrSignLe τ_y (arrPtSign planes z') :=
        hArr_ball z' ⟨Metric.ball_subset_ball (min_le_right _ _) hz'_eps, hz'_closed⟩
      have hSign_eq : arrPtSign planes z' = arrPtSign planes z := by
        ext i
        by_cases hi1 : τ_y i = 1
        · have he₃_orth : inner ℝ (planes[i.val]'i.isLt).1 e₃ = 0 := he₃_submod i hi1
          have hinner_eq : inner ℝ (planes[i.val]'i.isLt).1 z' =
              inner ℝ (planes[i.val]'i.isLt).1 z := by
            dsimp [z']; rw [inner_add_right, real_inner_smul_right _ e₃, he₃_orth, mul_zero, add_zero]
          simp only [arrPtSign, hinner_eq]
        · rw [← (hz'_le_arr i).resolve_right hi1, ← (hz_le_arr i).resolve_right hi1]
      have hz_univ : z ∈ Set.univ := Set.mem_univ z
      rw [hPart_G.2.2] at hz_univ
      obtain ⟨H, hH, hz_H⟩ := hz_univ
      obtain ⟨⟨w_H, d_H, hG_H⟩, _⟩ := hCells_G H hH
      have hσz_real : arrPtSign planes z ∈ arrRealizable planes R_box := (hArr_pt z hz_closed).1
      have hFace_z_sub_H : arrClosedFace planes R_box (arrPtSign planes z) ⊆ polyCellSet H :=
        hFaceSub z hz_closed H hH hz_H
      have hz'_H : z' ∈ polyCellSet H :=
        hFace_z_sub_H ((hArr_memFace (arrPtSign planes z) hσz_real z' hz'_closed).mpr
          (by rw [hSign_eq]; exact hArr_refl _))
      have hFace_y_sub_z : arrClosedFace planes R_box τ_y ⊆
          arrClosedFace planes R_box (arrPtSign planes z) :=
        (hArr_subFace τ_y hτ_real (arrPtSign planes z) hσz_real).mpr hz_le_arr
      have hy_H : y ∈ polyCellSet H := hFace_z_sub_H (hFace_y_sub_z hy_face)
      let y_step : R3 := y + (ε / 2) • e₃
      have hy_step_rel : y_step ∈ arrRelInt planes R_box τ_y := by
        apply hArr_dir ((ε / 2) • e₃) ((arrDirSubmod planes τ_y).smul_mem (ε / 2) he₃_submod)
        rw [norm_smul (ε / 2) e₃, Real.norm_of_nonneg (by linarith), he₃_norm, mul_one]
        linarith [min_le_right ε_box ε_arr]
      have hy_step_face : y_step ∈ arrClosedFace planes R_box τ_y :=
        (hArr_memFace τ_y hτ_real y_step hy_step_rel.1).mpr
          (by rw [hy_step_rel.2]; exact hArr_refl τ_y)
      have hy_step_H₀ : y_step ∈ polyCellSet H₀ :=
        hFaceSub y hy_closed H₀ hH₀ hy_H₀ hy_step_face
      have hy_step_H : y_step ∈ polyCellSet H := hFace_z_sub_H (hFace_y_sub_z hy_step_face)
      have hSlope_eq : inner ℝ w_H e₃ = α := by
        have h1 : G y_step - G y = (ε / 2) * inner ℝ w_H e₃ := by
          rw [hG_H y_step hy_step_H, hG_H y hy_H]
          dsimp [y_step]; rw [inner_add_right, real_inner_smul_right w_H e₃]; ring
        have h2 : G y_step - G y = (ε / 2) * α := by
          rw [hG_H₀ y_step hy_step_H₀, hG_H₀ y hy_H₀]
          dsimp [y_step, α]; rw [inner_add_right, real_inner_smul_right w₀ e₃]; ring
        exact mul_left_cancel₀ (by linarith) (h1.symm.trans h2)
      rw [hG_H z' hz'_H, hG_H z hz_H]
      dsimp [z']; rw [inner_add_right, real_inner_smul_right w_H e₃, hSlope_eq]; ring

    refine ⟨⟨e₃, ε / 2, by linarith, fun t ht0 ht_hi => ?_⟩, ?_⟩
    · have hy_b : y ∈ Metric.ball y (ε / 2) := Metric.mem_ball_self (by linarith)
      rw [hSlope y hy_b t (by rw [abs_of_pos ht0]; exact ht_hi), hy_val]
      linarith [mul_pos hα_pos ht0]
    · intro U_amb hOpen_U hy_U
      let u₀ : R3 :=
        if |e₃ 0| ≤ 1 / 2 then BraidClosure.mkR3 1 0 0 else BraidClosure.mkR3 0 1 0
      let v₁ : R3 := crossR3 e₃ u₀
      have hv₁_norm_pos : 0 < ‖v₁‖ := by
        have he₃_sq : (e₃ 0) ^ 2 + (e₃ 1) ^ 2 + (e₃ 2) ^ 2 = 1 := by
          have h := hNormSq3 e₃; rw [he₃_norm] at h; linarith
        have hv₁_sq_pos : 0 < ‖v₁‖ ^ 2 := by
          rw [hNormSq3]; dsimp [v₁, u₀, crossR3]
          split_ifs with hle
          · rw [hMk0, hMk1, hMk2, hMk0, hMk1, hMk2]
            have hsq0 : (e₃ 0) ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp hle]
            nlinarith [sq_nonneg (e₃ 1), sq_nonneg (e₃ 2)]
          · rw [hMk0, hMk1, hMk2, hMk0, hMk1, hMk2]
            rcases lt_abs.mp (lt_of_not_ge hle) with hpos | hneg <;> nlinarith [sq_nonneg (e₃ 2)]
        exact norm_pos_iff.mpr (fun h0 => by rw [h0, norm_zero] at hv₁_sq_pos; norm_num at hv₁_sq_pos)
      let e₁ : R3 := ‖v₁‖⁻¹ • v₁
      have he₁_norm : ‖e₁‖ = 1 := by
        dsimp [e₁]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hv₁_norm_pos)),
          inv_mul_cancel₀ (ne_of_gt hv₁_norm_pos)]
      have h₁₃ : inner ℝ e₁ e₃ = 0 := by
        dsimp [e₁, v₁]; rw [real_inner_smul_left, hInnerCross1, mul_zero]
      let e₂ : R3 := crossR3 e₃ e₁
      have h₁₂ : inner ℝ e₁ e₂ = 0 := by rw [real_inner_comm]; exact hInnerCross2 e₃ e₁
      have h₂₃ : inner ℝ e₂ e₃ = 0 := hInnerCross1 e₃ e₁
      have he₂_norm : ‖e₂‖ = 1 := by
        have hsq : ‖e₂‖ ^ 2 = 1 := by
          dsimp [e₂]; rw [hCrossLagrange, he₃_norm, he₁_norm, real_inner_comm e₁ e₃, h₁₃]; norm_num
        nlinarith [norm_nonneg e₂]

      let L_map : R3 →ₗ[ℝ] R3 :=
        { toFun := fun u => (u 0) • e₁ + (u 1) • e₂ + (u 2) • e₃
          map_add' := fun a b => by
            simp only [PiLp.add_apply, add_smul]; abel
          map_smul' := fun r a => by
            simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, smul_add] }
      let L_inv : R3 → R3 := fun w =>
        BraidClosure.mkR3 (inner ℝ e₁ w) (inner ℝ e₂ w) (inner ℝ e₃ w)
      have hLeft_L : ∀ u : R3, L_inv (L_map u) = u := by
        intro u
        have he11 : inner ℝ e₁ e₁ = 1 := by rw [real_inner_self_eq_norm_sq, he₁_norm]; norm_num
        have he22 : inner ℝ e₂ e₂ = 1 := by rw [real_inner_self_eq_norm_sq, he₂_norm]; norm_num
        have he33 : inner ℝ e₃ e₃ = 1 := by rw [real_inner_self_eq_norm_sq, he₃_norm]; norm_num
        have h21 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm, h₁₂]
        have h31 : inner ℝ e₃ e₁ = 0 := by rw [real_inner_comm, h₁₃]
        have h32 : inner ℝ e₃ e₂ = 0 := by rw [real_inner_comm, h₂₃]
        dsimp [L_inv, L_map]
        refine hR3_ext ?_ ?_ ?_
        · rw [hMk0, inner_add_right, inner_add_right,
            real_inner_smul_right e₁ e₁, real_inner_smul_right e₁ e₂, real_inner_smul_right e₁ e₃,
            he11, h₁₂, h₁₃]; ring
        · rw [hMk1, inner_add_right, inner_add_right,
            real_inner_smul_right e₂ e₁, real_inner_smul_right e₂ e₂, real_inner_smul_right e₂ e₃,
            h21, he22, h₂₃]; ring
        · rw [hMk2, inner_add_right, inner_add_right,
            real_inner_smul_right e₃ e₁, real_inner_smul_right e₃ e₂, real_inner_smul_right e₃ e₃,
            h31, h32, he33]; ring
      let eL : R3 ≃ₗ[ℝ] R3 :=
        LinearEquiv.ofInjectiveEndo L_map (Function.LeftInverse.injective hLeft_L)
      have hRight_L : ∀ w : R3, L_map (L_inv w) = w := by
        intro w
        have hw : L_map (eL.symm w) = w := eL.apply_symm_apply w
        calc L_map (L_inv w) = L_map (L_inv (L_map (eL.symm w))) := by rw [hw]
          _ = L_map (eL.symm w) := by rw [hLeft_L]
          _ = w := hw
      let Ψ_cyl : R3 → R3 := fun u => y + L_map u
      let Ψ_cyl_inv : R3 → R3 := fun z => L_inv (z - y)
      have hCont_Ψ : Continuous Ψ_cyl :=
        continuous_const.add (((hCont_coord 0).smul continuous_const).add
          ((hCont_coord 1).smul continuous_const) |>.add ((hCont_coord 2).smul continuous_const))
      have hCont_Ψ_inv : Continuous Ψ_cyl_inv :=
        hCont_mkR3 (continuous_const.inner (continuous_id.sub continuous_const))
          (continuous_const.inner (continuous_id.sub continuous_const))
          (continuous_const.inner (continuous_id.sub continuous_const))
      have hLeft_Ψ : ∀ u : R3, Ψ_cyl_inv (Ψ_cyl u) = u := by
        intro u; dsimp [Ψ_cyl_inv, Ψ_cyl]; rw [add_sub_cancel_left, hLeft_L]
      have hRight_Ψ : ∀ z : R3, Ψ_cyl (Ψ_cyl_inv z) = z := by
        intro z; dsimp [Ψ_cyl, Ψ_cyl_inv]; rw [hRight_L, add_sub_cancel]

      obtain ⟨r_amb, hr_amb_pos, hBall_U⟩ := Metric.isOpen_iff.mp hOpen_U y hy_U
      let η_t : ℝ := min (r_amb / 2) (ε / 2)
      have hη_t_pos : 0 < η_t := lt_min (by linarith) (by linarith)
      obtain ⟨δ_G, hδ_G_pos, hContAt_G⟩ :=
        Metric.continuousAt_iff.mp (hCont_G.continuousAt (x := y)) (α * η_t / 2)
          (div_pos (mul_pos hα_pos hη_t_pos) zero_lt_two)
      let δ_u : ℝ := (1 / 4 : ℝ) * min r_amb (min ε δ_G)
      have hδ_u_pos : 0 < δ_u := mul_pos (by norm_num) (lt_min hr_amb_pos (lt_min hε_pos hδ_G_pos))
      have h2δu_ramb : 2 * δ_u ≤ r_amb / 2 := by
        dsimp [δ_u]; linarith [min_le_left r_amb (min ε δ_G)]
      have h2δu_eps : 2 * δ_u ≤ ε / 2 := by
        dsimp [δ_u]
        linarith [le_trans (min_le_right r_amb (min ε δ_G)) (min_le_left ε δ_G)]
      have h2δu_δG : 2 * δ_u < δ_G := by
        have hle : min r_amb (min ε δ_G) ≤ δ_G :=
          le_trans (min_le_right r_amb _) (min_le_right ε δ_G)
        dsimp [δ_u]; linarith

      let B_cyl : Set R3 :=
        openBox3 (BraidClosure.mkR3 (-δ_u) (-δ_u) (-η_t)) (BraidClosure.mkR3 δ_u δ_u η_t)
      have hB_cyl_lt : ∀ i : Fin 3,
          (BraidClosure.mkR3 (-δ_u) (-δ_u) (-η_t)) i < (BraidClosure.mkR3 δ_u δ_u η_t) i := by
        intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> linarith
      have hOpen_Bcyl : IsOpen B_cyl := (hOpenBoxProps _ _ hB_cyl_lt).1
      have hB_cyl_iff : ∀ u : R3, u ∈ B_cyl ↔ |u 0| < δ_u ∧ |u 1| < δ_u ∧ |u 2| < η_t := by
        intro u
        simp only [B_cyl, openBox3, Set.mem_setOf_eq, abs_lt]
        constructor
        · intro h
          have h0 := h 0; have h1 := h 1; have h2 := h 2
          rw [hMk0, hMk0] at h0; rw [hMk1, hMk1] at h1; rw [hMk2, hMk2] at h2
          exact ⟨h0, h1, h2⟩
        · rintro ⟨h0, h1, h2⟩ i
          fin_cases i
          · change (BraidClosure.mkR3 (-δ_u) (-δ_u) (-η_t)) 0 < u 0 ∧
              u 0 < (BraidClosure.mkR3 δ_u δ_u η_t) 0
            rw [hMk0, hMk0]; exact h0
          · change (BraidClosure.mkR3 (-δ_u) (-δ_u) (-η_t)) 1 < u 1 ∧
              u 1 < (BraidClosure.mkR3 δ_u δ_u η_t) 1
            rw [hMk1, hMk1]; exact h1
          · change (BraidClosure.mkR3 (-δ_u) (-δ_u) (-η_t)) 2 < u 2 ∧
              u 2 < (BraidClosure.mkR3 δ_u δ_u η_t) 2
            rw [hMk2, hMk2]; exact h2

      let V : Set R3 := Ψ_cyl_inv ⁻¹' B_cyl
      have hOpen_V : IsOpen V := hOpen_Bcyl.preimage hCont_Ψ_inv
      have hy_V : y ∈ V := by
        change L_inv (y - y) ∈ B_cyl
        rw [sub_self, hB_cyl_iff]
        dsimp [L_inv]; rw [hMk0, hMk1, hMk2]
        simp only [inner_zero_right, abs_zero]
        exact ⟨hδ_u_pos, hδ_u_pos, hη_t_pos⟩

      let q_base : ℝ → ℝ → R3 := fun a b => y + a • e₁ + b • e₂
      let t_star : ℝ → ℝ → ℝ := fun a b => α⁻¹ * (c - G (q_base a b))
      have hBaseProps : ∀ a b : ℝ, |a| < δ_u → |b| < δ_u →
          ‖q_base a b - y‖ < 2 * δ_u ∧
          q_base a b ∈ Metric.ball y (ε / 2) ∧
          |t_star a b| < η_t / 2 := by
        intro a b ha hb
        have hsub : q_base a b - y = a • e₁ + b • e₂ := by dsimp [q_base]; abel
        have hnorm : ‖q_base a b - y‖ < 2 * δ_u := by
          rw [hsub]
          calc ‖a • e₁ + b • e₂‖ ≤ ‖a • e₁‖ + ‖b • e₂‖ := norm_add_le _ _
            _ = |a| + |b| := by
                rw [norm_smul a e₁, norm_smul b e₂, Real.norm_eq_abs, Real.norm_eq_abs,
                  he₁_norm, he₂_norm, mul_one, mul_one]
            _ < 2 * δ_u := by linarith
        have hq_ball : q_base a b ∈ Metric.ball y (ε / 2) := by
          rw [Metric.mem_ball, dist_eq_norm]; linarith
        have hG_diff : |G (q_base a b) - c| < α * η_t / 2 := by
          have hd : dist (q_base a b) y < δ_G := by rw [dist_eq_norm]; linarith
          simpa [Real.dist_eq, hy_val] using hContAt_G hd
        have ht_abs : |t_star a b| < η_t / 2 := by
          dsimp [t_star]
          rw [abs_mul α⁻¹, abs_of_pos (inv_pos.mpr hα_pos), abs_sub_comm]
          have h1 : α⁻¹ * |G (q_base a b) - c| < α⁻¹ * (α * η_t / 2) :=
            mul_lt_mul_of_pos_left hG_diff (inv_pos.mpr hα_pos)
          have h2 : α⁻¹ * (α * η_t / 2) = η_t / 2 := by field_simp [ne_of_gt hα_pos]
          linarith
        exact ⟨hnorm, hq_ball, ht_abs⟩

      have hV_sub_U : V ⊆ U_amb := by
        intro z hz
        obtain ⟨hu0, hu1, hu2⟩ := (hB_cyl_iff (Ψ_cyl_inv z)).mp hz
        let u := Ψ_cyl_inv z
        have hz_eq : z = q_base (u 0) (u 1) + (u 2) • e₃ := by
          simpa [Ψ_cyl, L_map, q_base, u, add_assoc] using (hRight_Ψ z).symm
        obtain ⟨hq_norm, _, _⟩ := hBaseProps (u 0) (u 1) hu0 hu1
        apply hBall_U
        rw [Metric.mem_ball, dist_eq_norm, hz_eq]
        have hsub : q_base (u 0) (u 1) + (u 2) • e₃ - y =
            (q_base (u 0) (u 1) - y) + (u 2) • e₃ := by abel
        rw [hsub]
        have htri := norm_add_le (q_base (u 0) (u 1) - y) ((u 2) • e₃)
        rw [norm_smul, Real.norm_eq_abs, he₃_norm, mul_one] at htri
        have hη_ramb : η_t ≤ r_amb / 2 := min_le_left _ _
        linarith

      have hG_on_Bcyl : ∀ u ∈ B_cyl, G (Ψ_cyl u) = c + α * (u 2 - t_star (u 0) (u 1)) := by
        intro u hu
        obtain ⟨hu0, hu1, hu2⟩ := (hB_cyl_iff u).mp hu
        obtain ⟨_, hq_ball, _⟩ := hBaseProps (u 0) (u 1) hu0 hu1
        have hη_eps : η_t ≤ ε / 2 := min_le_right _ _
        have hΨ_eq : Ψ_cyl u = q_base (u 0) (u 1) + (u 2) • e₃ := by
          dsimp [Ψ_cyl, L_map, q_base]; abel
        rw [hΨ_eq, hSlope (q_base (u 0) (u 1)) hq_ball (u 2) (lt_of_lt_of_le hu2 hη_eps)]
        dsimp [t_star]
        have hα_ne : α ≠ 0 := ne_of_gt hα_pos
        field_simp [hα_ne]; ring

      let D : Set R3 :=
        openBox3 (BraidClosure.mkR3 (-δ_u) (-δ_u) 0) (BraidClosure.mkR3 δ_u δ_u 1)
      have hD_lt : ∀ i : Fin 3,
          (BraidClosure.mkR3 (-δ_u) (-δ_u) 0) i < (BraidClosure.mkR3 δ_u δ_u 1) i := by
        intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> linarith
      obtain ⟨_, hMid_D, _, hPre_D⟩ := hOpenBoxProps _ _ hD_lt
      have hNe_D : D.Nonempty := ⟨_, hMid_D⟩
      have hD_iff : ∀ w : R3, w ∈ D ↔ |w 0| < δ_u ∧ |w 1| < δ_u ∧ 0 < w 2 ∧ w 2 < 1 := by
        intro w
        simp only [D, openBox3, Set.mem_setOf_eq, abs_lt]
        constructor
        · intro h
          have h0 := h 0; have h1 := h 1; have h2 := h 2
          rw [hMk0, hMk0] at h0; rw [hMk1, hMk1] at h1; rw [hMk2, hMk2] at h2
          exact ⟨h0, h1, h2.1, h2.2⟩
        · rintro ⟨h0, h1, h2a, h2b⟩ i
          fin_cases i
          · change (BraidClosure.mkR3 (-δ_u) (-δ_u) 0) 0 < w 0 ∧
              w 0 < (BraidClosure.mkR3 δ_u δ_u 1) 0
            rw [hMk0, hMk0]; exact h0
          · change (BraidClosure.mkR3 (-δ_u) (-δ_u) 0) 1 < w 1 ∧
              w 1 < (BraidClosure.mkR3 δ_u δ_u 1) 1
            rw [hMk1, hMk1]; exact h1
          · change (BraidClosure.mkR3 (-δ_u) (-δ_u) 0) 2 < w 2 ∧
              w 2 < (BraidClosure.mkR3 δ_u δ_u 1) 2
            rw [hMk2, hMk2]; exact ⟨h2a, h2b⟩

      have hCont_tstar : Continuous (fun w : R3 => t_star (w 0) (w 1)) := by
        dsimp [t_star, q_base]
        refine continuous_const.mul (continuous_const.sub (hCont_G.comp ?_))
        exact (continuous_const.add ((hCont_coord 0).smul continuous_const)).add
          ((hCont_coord 1).smul continuous_const)
      let γ_in : R3 → R3 := fun w =>
        Ψ_cyl (BraidClosure.mkR3 (w 0) (w 1)
          ((1 - w 2) * (-η_t) + w 2 * t_star (w 0) (w 1)))
      let γ_out : R3 → R3 := fun w =>
        Ψ_cyl (BraidClosure.mkR3 (w 0) (w 1)
          ((1 - w 2) * t_star (w 0) (w 1) + w 2 * η_t))
      have hCont_γ_in : Continuous γ_in :=
        hCont_Ψ.comp (hCont_mkR3 (hCont_coord 0) (hCont_coord 1)
          (((continuous_const.sub (hCont_coord 2)).mul continuous_const).add
            ((hCont_coord 2).mul hCont_tstar)))
      have hCont_γ_out : Continuous γ_out :=
        hCont_Ψ.comp (hCont_mkR3 (hCont_coord 0) (hCont_coord 1)
          (((continuous_const.sub (hCont_coord 2)).mul hCont_tstar).add
            ((hCont_coord 2).mul continuous_const)))

      have hEq_in : {z : R3 | z ∈ V ∧ G z < c} = γ_in '' D := by
        ext z
        simp only [Set.mem_setOf_eq, Set.mem_image]
        constructor
        · rintro ⟨hzV, hGz⟩
          let u := Ψ_cyl_inv z
          have huB : u ∈ B_cyl := hzV
          obtain ⟨hu0, hu1, hu2⟩ := (hB_cyl_iff u).mp huB
          obtain ⟨_, _, ht_abs⟩ := hBaseProps (u 0) (u 1) hu0 hu1
          rcases abs_lt.mp ht_abs with ⟨ht_lo, ht_hi⟩
          have hGu := hG_on_Bcyl u huB
          rw [hRight_Ψ z] at hGu
          have hu2_lt : u 2 < t_star (u 0) (u 1) := by
            by_contra hge
            have hnn : 0 ≤ α * (u 2 - t_star (u 0) (u 1)) :=
              mul_nonneg (le_of_lt hα_pos) (by linarith)
            linarith
          have hu2_gt : -η_t < u 2 := (abs_lt.mp hu2).1
          have hden_pos : 0 < t_star (u 0) (u 1) + η_t := by linarith
          let s : ℝ := (u 2 + η_t) / (t_star (u 0) (u 1) + η_t)
          let w : R3 := BraidClosure.mkR3 (u 0) (u 1) s
          have hwD : w ∈ D := by
            rw [hD_iff]; rw [hMk0, hMk1, hMk2]
            exact ⟨hu0, hu1, div_pos (by linarith) hden_pos, (div_lt_one hden_pos).mpr (by linarith)⟩
          refine ⟨w, hwD, ?_⟩
          dsimp [γ_in, w]; rw [hMk0, hMk1, hMk2]
          have hs_eq : (1 - s) * (-η_t) + s * t_star (u 0) (u 1) = u 2 := by
            dsimp [s]; field_simp [ne_of_gt hden_pos]; ring
          rw [hs_eq]
          have hmk_u : BraidClosure.mkR3 (u 0) (u 1) (u 2) = u :=
            hR3_ext (hMk0 _ _ _) (hMk1 _ _ _) (hMk2 _ _ _)
          rw [hmk_u, hRight_Ψ]
        · rintro ⟨w, hwD, rfl⟩
          obtain ⟨hw0, hw1, hw2_lo, hw2_hi⟩ := (hD_iff w).mp hwD
          obtain ⟨_, _, ht_abs⟩ := hBaseProps (w 0) (w 1) hw0 hw1
          rcases abs_lt.mp ht_abs with ⟨ht_lo, ht_hi⟩
          let z2 : ℝ := (1 - w 2) * (-η_t) + w 2 * t_star (w 0) (w 1)
          have hz2_lt : z2 < t_star (w 0) (w 1) := by
            dsimp [z2]; nlinarith
          have hz2_gt : -η_t < z2 := by
            dsimp [z2]; nlinarith
          let u : R3 := BraidClosure.mkR3 (w 0) (w 1) z2
          have huB : u ∈ B_cyl := by
            rw [hB_cyl_iff, hMk0, hMk1, hMk2]
            exact ⟨hw0, hw1, abs_lt.mpr ⟨hz2_gt, by linarith⟩⟩
          have hγ_eq : γ_in w = Ψ_cyl u := rfl
          rw [hγ_eq]
          refine ⟨by change Ψ_cyl_inv (Ψ_cyl u) ∈ B_cyl; rwa [hLeft_Ψ], ?_⟩
          rw [hG_on_Bcyl u huB, hMk0, hMk1, hMk2]
          have hneg : α * (z2 - t_star (w 0) (w 1)) < 0 :=
            mul_neg_of_pos_of_neg hα_pos (by linarith)
          linarith

      have hEq_out : {z : R3 | z ∈ V ∧ c < G z} = γ_out '' D := by
        ext z
        simp only [Set.mem_setOf_eq, Set.mem_image]
        constructor
        · rintro ⟨hzV, hGz⟩
          let u := Ψ_cyl_inv z
          have huB : u ∈ B_cyl := hzV
          obtain ⟨hu0, hu1, hu2⟩ := (hB_cyl_iff u).mp huB
          obtain ⟨_, _, ht_abs⟩ := hBaseProps (u 0) (u 1) hu0 hu1
          rcases abs_lt.mp ht_abs with ⟨ht_lo, ht_hi⟩
          have hGu := hG_on_Bcyl u huB
          rw [hRight_Ψ z] at hGu
          have hu2_gt : t_star (u 0) (u 1) < u 2 := by
            by_contra hle
            have hnp : α * (u 2 - t_star (u 0) (u 1)) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (le_of_lt hα_pos) (by linarith)
            linarith
          have hu2_lt : u 2 < η_t := (abs_lt.mp hu2).2
          have hden_pos : 0 < η_t - t_star (u 0) (u 1) := by linarith
          let s : ℝ := (u 2 - t_star (u 0) (u 1)) / (η_t - t_star (u 0) (u 1))
          let w : R3 := BraidClosure.mkR3 (u 0) (u 1) s
          have hwD : w ∈ D := by
            rw [hD_iff]; rw [hMk0, hMk1, hMk2]
            exact ⟨hu0, hu1, div_pos (by linarith) hden_pos, (div_lt_one hden_pos).mpr (by linarith)⟩
          refine ⟨w, hwD, ?_⟩
          dsimp [γ_out, w]; rw [hMk0, hMk1, hMk2]
          have hs_eq : (1 - s) * t_star (u 0) (u 1) + s * η_t = u 2 := by
            dsimp [s]; field_simp [ne_of_gt hden_pos]; ring
          rw [hs_eq]
          have hmk_u : BraidClosure.mkR3 (u 0) (u 1) (u 2) = u :=
            hR3_ext (hMk0 _ _ _) (hMk1 _ _ _) (hMk2 _ _ _)
          rw [hmk_u, hRight_Ψ]
        · rintro ⟨w, hwD, rfl⟩
          obtain ⟨hw0, hw1, hw2_lo, hw2_hi⟩ := (hD_iff w).mp hwD
          obtain ⟨_, _, ht_abs⟩ := hBaseProps (w 0) (w 1) hw0 hw1
          rcases abs_lt.mp ht_abs with ⟨ht_lo, ht_hi⟩
          let z2 : ℝ := (1 - w 2) * t_star (w 0) (w 1) + w 2 * η_t
          have hz2_gt : t_star (w 0) (w 1) < z2 := by
            dsimp [z2]; nlinarith
          have hz2_lt : z2 < η_t := by
            dsimp [z2]; nlinarith
          let u : R3 := BraidClosure.mkR3 (w 0) (w 1) z2
          have huB : u ∈ B_cyl := by
            rw [hB_cyl_iff, hMk0, hMk1, hMk2]
            exact ⟨hw0, hw1, abs_lt.mpr ⟨by linarith, hz2_lt⟩⟩
          have hγ_eq : γ_out w = Ψ_cyl u := rfl
          rw [hγ_eq]
          refine ⟨by change Ψ_cyl_inv (Ψ_cyl u) ∈ B_cyl; rwa [hLeft_Ψ], ?_⟩
          rw [hG_on_Bcyl u huB, hMk0, hMk1, hMk2]
          have hpos : 0 < α * (z2 - t_star (w 0) (w 1)) :=
            mul_pos hα_pos (by linarith)
          linarith

      refine ⟨V, hOpen_V, hy_V, hV_sub_U, ?_, ?_, ?_, ?_⟩
      · rw [hEq_in]; exact hNe_D.image γ_in
      · rw [hEq_in]; exact hPre_D.image γ_in hCont_γ_in.continuousOn
      · rw [hEq_out]; exact hNe_D.image γ_out
      · rw [hEq_out]; exact hPre_D.image γ_out hCont_γ_out.continuousOn

  
  
  
  have hSqEndWallNhd : ∀ (ℓ_w R_in R_out δ_pad : ℝ) (x_star : R3),
      0 < ℓ_w → 0 < R_in → R_in < R_out → 0 < δ_pad →
      |x_star 0| = ℓ_w →
      R_in ≤ max (|x_star 1 - p.1|) (|x_star 2 - p.2|) →
      max (|x_star 1 - p.1|) (|x_star 2 - p.2|) ≤ R_out →
      ∃ Q : Set R3,
        IsOpen Q ∧
        x_star ∈ Q ∧
        (∀ x ∈ Q, ∀ i : Fin 3, |x i - x_star i| < δ_pad) ∧
        {x : R3 | x ∈ Q ∧ |x 0| < ℓ_w ∧
          R_in < max (|x 1 - p.1|) (|x 2 - p.2|) ∧
          max (|x 1 - p.1|) (|x 2 - p.2|) < R_out}.Nonempty ∧
        IsPreconnected {x : R3 | x ∈ Q ∧ |x 0| < ℓ_w ∧
          R_in < max (|x 1 - p.1|) (|x 2 - p.2|) ∧
          max (|x 1 - p.1|) (|x 2 - p.2|) < R_out} ∧
        {x : R3 | x ∈ Q ∧ ¬ (|x 0| ≤ ℓ_w ∧
          R_in ≤ max (|x 1 - p.1|) (|x 2 - p.2|) ∧
          max (|x 1 - p.1|) (|x 2 - p.2|) ≤ R_out)}.Nonempty ∧
        IsPreconnected {x : R3 | x ∈ Q ∧ ¬ (|x 0| ≤ ℓ_w ∧
          R_in ≤ max (|x 1 - p.1|) (|x 2 - p.2|) ∧
          max (|x 1 - p.1|) (|x 2 - p.2|) ≤ R_out)} := by
    intro ℓ_w R_in R_out δ_pad x_star hℓ_pos hRin_pos hRin_lt hδp_pos hx₀_abs hx_lo hx_hi
    let w₁_s : ℝ := x_star 1 - p.1
    let w₂_s : ℝ := x_star 2 - p.2
    let posGap : ℝ → ℝ → ℝ := fun a b => if a = b then 1 else |a - b| / 2
    have hGapPos : ∀ a b : ℝ, 0 < posGap a b := by
      intro a b; dsimp [posGap]; split_ifs with h
      · norm_num
      · exact div_pos (abs_pos.mpr (sub_ne_zero.mpr h)) zero_lt_two
    have hGapLe : ∀ {a b : ℝ}, a ≠ b → posGap a b = |a - b| / 2 := by
      intro a b h; dsimp [posGap]; rw [if_neg h]

    let δ_a : ℝ := min (min (δ_pad / 2) (ℓ_w / 2)) (min ((R_out - R_in) / 2) (R_in / 2))
    let δ_b : ℝ := min (min (posGap (|w₁_s|) R_in) (posGap (|w₁_s|) R_out))
                       (min (posGap (|w₂_s|) R_in) (posGap (|w₂_s|) R_out))
    let δ : ℝ := min δ_a δ_b
    have hδ_pos : 0 < δ := lt_min
      (lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith)))
      (lt_min (lt_min (hGapPos _ _) (hGapPos _ _)) (lt_min (hGapPos _ _) (hGapPos _ _)))
    have hδ_le_a : δ ≤ δ_a := min_le_left _ _
    have hδ_le_b : δ ≤ δ_b := min_le_right _ _
    have hδ_pad : δ ≤ δ_pad / 2 :=
      le_trans hδ_le_a (le_trans (min_le_left _ _) (min_le_left _ _))
    have hδ_ℓ : δ ≤ ℓ_w / 2 :=
      le_trans hδ_le_a (le_trans (min_le_left _ _) (min_le_right _ _))
    have hδ_diff : δ ≤ (R_out - R_in) / 2 :=
      le_trans hδ_le_a (le_trans (min_le_right _ _) (min_le_left _ _))
    have hδ_Rin : δ ≤ R_in / 2 :=
      le_trans hδ_le_a (le_trans (min_le_right _ _) (min_le_right _ _))
    have hδ_w1_in : |w₁_s| ≠ R_in → δ ≤ |(|w₁_s| - R_in)| / 2 := fun h => by
      rw [← hGapLe h]
      exact le_trans hδ_le_b (le_trans (min_le_left _ _) (min_le_left _ _))
    have hδ_w1_out : |w₁_s| ≠ R_out → δ ≤ |(|w₁_s| - R_out)| / 2 := fun h => by
      rw [← hGapLe h]
      exact le_trans hδ_le_b (le_trans (min_le_left _ _) (min_le_right _ _))
    have hδ_w2_in : |w₂_s| ≠ R_in → δ ≤ |(|w₂_s| - R_in)| / 2 := fun h => by
      rw [← hGapLe h]
      exact le_trans hδ_le_b (le_trans (min_le_right _ _) (min_le_left _ _))
    have hδ_w2_out : |w₂_s| ≠ R_out → δ ≤ |(|w₂_s| - R_out)| / 2 := fun h => by
      rw [← hGapLe h]
      exact le_trans hδ_le_b (le_trans (min_le_right _ _) (min_le_right _ _))

    let qLo : R3 := BraidClosure.mkR3 (x_star 0 - δ) (x_star 1 - δ) (x_star 2 - δ)
    let qHi : R3 := BraidClosure.mkR3 (x_star 0 + δ) (x_star 1 + δ) (x_star 2 + δ)
    let Q : Set R3 := openBox3 qLo qHi
    have hQLt : ∀ i : Fin 3, qLo i < qHi i := by
      intro i; fin_cases i <;> simp [qLo, qHi, BraidClosure.mkR3] <;> linarith
    obtain ⟨hOpen_Q, _, hConv_Q, _⟩ := hOpenBoxProps qLo qHi hQLt
    have hQ_iff : ∀ x : R3, x ∈ Q ↔ ∀ i : Fin 3, |x i - x_star i| < δ := by
      intro x
      simp only [Q, openBox3, Set.mem_setOf_eq]
      constructor
      · intro hx i
        fin_cases i
        · have hi := hx 0; dsimp [qLo, qHi] at hi; rw [hMk0, hMk0] at hi
          change |x 0 - x_star 0| < δ; exact abs_lt.mpr ⟨by linarith, by linarith⟩
        · have hi := hx 1; dsimp [qLo, qHi] at hi; rw [hMk1, hMk1] at hi
          change |x 1 - x_star 1| < δ; exact abs_lt.mpr ⟨by linarith, by linarith⟩
        · have hi := hx 2; dsimp [qLo, qHi] at hi; rw [hMk2, hMk2] at hi
          change |x 2 - x_star 2| < δ; exact abs_lt.mpr ⟨by linarith, by linarith⟩
      · intro hx i
        fin_cases i
        · have hi := abs_lt.mp (hx 0); change qLo 0 < x 0 ∧ x 0 < qHi 0
          dsimp [qLo, qHi]; rw [hMk0, hMk0]; exact ⟨by linarith, by linarith⟩
        · have hi := abs_lt.mp (hx 1); change qLo 1 < x 1 ∧ x 1 < qHi 1
          dsimp [qLo, qHi]; rw [hMk1, hMk1]; exact ⟨by linarith, by linarith⟩
        · have hi := abs_lt.mp (hx 2); change qLo 2 < x 2 ∧ x 2 < qHi 2
          dsimp [qLo, qHi]; rw [hMk2, hMk2]; exact ⟨by linarith, by linarith⟩
    have hx_star_Q : x_star ∈ Q := (hQ_iff x_star).mpr (fun _ => by simp [hδ_pos])
    have hQ_pad : ∀ x ∈ Q, ∀ i : Fin 3, |x i - x_star i| < δ_pad := by
      intro x hx i
      exact lt_of_lt_of_le ((hQ_iff x).mp hx i) (by linarith)

    let s₀ : ℝ := if 0 ≤ x_star 0 then 1 else -1
    have hs₀_val : x_star 0 = s₀ * ℓ_w := by
      dsimp [s₀]; split_ifs with h
      · rw [one_mul, ← hx₀_abs, abs_of_nonneg h]
      · have hneg := abs_of_neg (lt_of_not_ge h)
        linarith [hx₀_abs]
    have hx0_sign_Q : ∀ x ∈ Q, |x 0| = s₀ * x 0 := by
      intro x hx
      have hd := abs_lt.mp ((hQ_iff x).mp hx 0)
      rw [hs₀_val] at hd
      dsimp [s₀] at hd ⊢
      split_ifs at hd ⊢ with h
      · rw [one_mul] at hd ⊢; exact abs_of_pos (by linarith)
      · have hlt : x 0 < 0 := by linarith
        rw [abs_of_neg hlt]; ring

    let a₀ : ℝ := if 0 ≤ x_star 0 then x_star 0 - δ else x_star 0
    let b₀ : ℝ := if 0 ≤ x_star 0 then x_star 0 else x_star 0 + δ
    have hab₀ : a₀ < b₀ := by dsimp [a₀, b₀]; split_ifs <;> linarith
    have hx0_in_iff : ∀ t : ℝ, (|t - x_star 0| < δ ∧ |t| < ℓ_w) ↔ (a₀ < t ∧ t < b₀) := by
      intro t
      dsimp [a₀, b₀]
      split_ifs with h
      · have hxs : x_star 0 = ℓ_w := by rwa [abs_of_nonneg h] at hx₀_abs
        rw [hxs, abs_lt, abs_lt]
        exact ⟨fun ⟨⟨h1, _⟩, ⟨_, h4⟩⟩ => ⟨by linarith, h4⟩,
          fun ⟨h1, h2⟩ => ⟨⟨by linarith, by linarith⟩, ⟨by linarith, h2⟩⟩⟩
      · have hxs : x_star 0 = -ℓ_w := by
          have := abs_of_neg (lt_of_not_ge h); linarith [hx₀_abs]
        rw [hxs, abs_lt, abs_lt]
        exact ⟨fun ⟨⟨_, h2⟩, ⟨h3, _⟩⟩ => ⟨h3, by linarith⟩,
          fun ⟨h1, h2⟩ => ⟨⟨by linarith, by linarith⟩, ⟨h1, by linarith⟩⟩⟩

    
    have hOutInterval : ∀ (xk pk : ℝ), |xk - pk| ≤ R_out →
        (|xk - pk| ≠ R_out → δ ≤ |(|xk - pk| - R_out)| / 2) →
        ∃ lo hi : ℝ, lo < hi ∧
          ∀ t : ℝ, (|t - xk| < δ ∧ |t - pk| < R_out) ↔ (lo < t ∧ t < hi) := by
      intro xk pk hle hgap
      rcases lt_or_eq_of_le hle with hlt | heq
      · have hδ_le : δ ≤ (R_out - |xk - pk|) / 2 := by
          have h := hgap (ne_of_lt hlt)
          rwa [abs_of_neg (by linarith), neg_sub] at h
        refine ⟨xk - δ, xk + δ, by linarith, fun t => ?_⟩
        rw [abs_lt]
        constructor
        · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨by linarith, by linarith⟩
        · rintro ⟨h1, h2⟩
          have hd : |t - xk| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
          have htri : |t - pk| ≤ |xk - pk| + |t - xk| := by
            calc |t - pk| = |(xk - pk) + (t - xk)| := by ring_nf
              _ ≤ |xk - pk| + |t - xk| := abs_add_le _ _
          exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
      · by_cases hnn : 0 ≤ xk - pk
        · have hwk : xk = pk + R_out := by rw [abs_of_nonneg hnn] at heq; linarith
          refine ⟨xk - δ, xk, by linarith, fun t => ?_⟩
          rw [hwk, abs_lt, abs_lt]
          exact ⟨fun ⟨⟨h1, _⟩, ⟨_, h4⟩⟩ => ⟨by linarith, by linarith⟩,
            fun ⟨h1, h2⟩ => ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
        · have hwk : xk = pk - R_out := by
            have := abs_of_neg (lt_of_not_ge hnn); linarith [heq]
          refine ⟨xk, xk + δ, by linarith, fun t => ?_⟩
          rw [hwk, abs_lt, abs_lt]
          exact ⟨fun ⟨⟨_, h2⟩, ⟨h3, _⟩⟩ => ⟨by linarith, by linarith⟩,
            fun ⟨h1, h2⟩ => ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩

    
    have hInInterval : ∀ (xk pk : ℝ), |xk - pk| = R_in →
        ∃ lo hi : ℝ, lo < hi ∧
          ∀ t : ℝ, (|t - xk| < δ ∧ R_in < |t - pk|) ↔ (lo < t ∧ t < hi) := by
      intro xk pk heq
      by_cases hnn : 0 ≤ xk - pk
      · have hwk : xk = pk + R_in := by rw [abs_of_nonneg hnn] at heq; linarith
        refine ⟨xk, xk + δ, by linarith, fun t => ?_⟩
        rw [hwk, abs_lt]
        constructor
        · rintro ⟨⟨h1, h2⟩, hgt⟩
          have ht_pos : 0 < t - pk := by linarith
          rw [abs_of_pos ht_pos] at hgt
          exact ⟨by linarith, by linarith⟩
        · rintro ⟨h1, h2⟩
          have ht_pos : 0 < t - pk := by linarith
          exact ⟨⟨by linarith, by linarith⟩, by rw [abs_of_pos ht_pos]; linarith⟩
      · have hwk : xk = pk - R_in := by
          have := abs_of_neg (lt_of_not_ge hnn); linarith [heq]
        refine ⟨xk - δ, xk, by linarith, fun t => ?_⟩
        rw [hwk, abs_lt]
        constructor
        · rintro ⟨⟨h1, h2⟩, hgt⟩
          have ht_neg : t - pk < 0 := by linarith
          rw [abs_of_neg ht_neg] at hgt
          exact ⟨by linarith, by linarith⟩
        · rintro ⟨h1, h2⟩
          have ht_neg : t - pk < 0 := by linarith
          exact ⟨⟨by linarith, by linarith⟩, by rw [abs_of_neg ht_neg]; linarith⟩

    have hOpenBoxIff : ∀ (l₀ u₀ l₁ u₁ l₂ u₂ : ℝ),
        l₀ < u₀ → l₁ < u₁ → l₂ < u₂ →
        let B := openBox3 (BraidClosure.mkR3 l₀ l₁ l₂) (BraidClosure.mkR3 u₀ u₁ u₂)
        B.Nonempty ∧ IsPreconnected B ∧
        ∀ x : R3, x ∈ B ↔ (l₀ < x 0 ∧ x 0 < u₀) ∧ (l₁ < x 1 ∧ x 1 < u₁) ∧ (l₂ < x 2 ∧ x 2 < u₂) := by
      intro l₀ u₀ l₁ u₁ l₂ u₂ h0 h1 h2
      have hlt : ∀ i : Fin 3,
          (BraidClosure.mkR3 l₀ l₁ l₂) i < (BraidClosure.mkR3 u₀ u₁ u₂) i := by
        intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> assumption
      obtain ⟨_, hMid, _, hPre⟩ := hOpenBoxProps _ _ hlt
      refine ⟨⟨_, hMid⟩, hPre, fun x => ?_⟩
      simp only [openBox3, Set.mem_setOf_eq]
      constructor
      · intro h
        have c0 := h 0; have c1 := h 1; have c2 := h 2
        rw [hMk0, hMk0] at c0; rw [hMk1, hMk1] at c1; rw [hMk2, hMk2] at c2
        exact ⟨c0, c1, c2⟩
      · rintro ⟨c0, c1, c2⟩ i
        fin_cases i
        · change (BraidClosure.mkR3 l₀ l₁ l₂) 0 < x 0 ∧ x 0 < (BraidClosure.mkR3 u₀ u₁ u₂) 0
          rw [hMk0, hMk0]; exact c0
        · change (BraidClosure.mkR3 l₀ l₁ l₂) 1 < x 1 ∧ x 1 < (BraidClosure.mkR3 u₀ u₁ u₂) 1
          rw [hMk1, hMk1]; exact c1
        · change (BraidClosure.mkR3 l₀ l₁ l₂) 2 < x 2 ∧ x 2 < (BraidClosure.mkR3 u₀ u₁ u₂) 2
          rw [hMk2, hMk2]; exact c2

    
    let S_in : Set R3 := {x : R3 | x ∈ Q ∧ |x 0| < ℓ_w ∧
      R_in < max (|x 1 - p.1|) (|x 2 - p.2|) ∧
      max (|x 1 - p.1|) (|x 2 - p.2|) < R_out}
    have hSin_props : S_in.Nonempty ∧ IsPreconnected S_in := by
      have hw1_hi : |w₁_s| ≤ R_out := le_trans (le_max_left _ _) hx_hi
      have hw2_hi : |w₂_s| ≤ R_out := le_trans (le_max_right _ _) hx_hi
      rcases lt_or_eq_of_le hx_lo with hMs_gt | hMs_eq
      · 
        have hRin_all : ∀ x ∈ Q, R_in < max (|x 1 - p.1|) (|x 2 - p.2|) := by
          intro x hxQ
          rcases lt_max_iff.mp hMs_gt with hw1_gt | hw2_gt
          · have hδ_le : δ ≤ (|w₁_s| - R_in) / 2 := by
              have h := hδ_w1_in (ne_of_gt hw1_gt)
              rwa [abs_of_pos (by linarith)] at h
            have hd1 : |x 1 - x_star 1| < δ := (hQ_iff x).mp hxQ 1
            have hrev : |w₁_s| ≤ |x 1 - p.1| + |x 1 - x_star 1| := by
              calc |w₁_s| = |(x 1 - p.1) - (x 1 - x_star 1)| := by dsimp [w₁_s]; ring_nf
                _ ≤ |x 1 - p.1| + |x 1 - x_star 1| := abs_sub _ _
            exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
          · have hδ_le : δ ≤ (|w₂_s| - R_in) / 2 := by
              have h := hδ_w2_in (ne_of_gt hw2_gt)
              rwa [abs_of_pos (by linarith)] at h
            have hd2 : |x 2 - x_star 2| < δ := (hQ_iff x).mp hxQ 2
            have hrev : |w₂_s| ≤ |x 2 - p.2| + |x 2 - x_star 2| := by
              calc |w₂_s| = |(x 2 - p.2) - (x 2 - x_star 2)| := by dsimp [w₂_s]; ring_nf
                _ ≤ |x 2 - p.2| + |x 2 - x_star 2| := abs_sub _ _
            exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
        obtain ⟨lo₁, hi₁, hlt₁, hIff₁⟩ :=
          hOutInterval (x_star 1) p.1 hw1_hi hδ_w1_out
        obtain ⟨lo₂, hi₂, hlt₂, hIff₂⟩ :=
          hOutInterval (x_star 2) p.2 hw2_hi hδ_w2_out
        obtain ⟨hNeB, hPreB, hBIff⟩ := hOpenBoxIff a₀ b₀ lo₁ hi₁ lo₂ hi₂ hab₀ hlt₁ hlt₂
        have hEqS : S_in = openBox3 (BraidClosure.mkR3 a₀ lo₁ lo₂) (BraidClosure.mkR3 b₀ hi₁ hi₂) := by
          ext x
          rw [hBIff x, ← hx0_in_iff (x 0), ← hIff₁ (x 1), ← hIff₂ (x 2)]
          simp only [S_in, Set.mem_setOf_eq, hQ_iff, max_lt_iff]
          constructor
          · rintro ⟨hq, hx0, _, hout1, hout2⟩
            exact ⟨⟨hq 0, hx0⟩, ⟨hq 1, hout1⟩, ⟨hq 2, hout2⟩⟩
          · rintro ⟨⟨hq0, hx0⟩, ⟨hq1, hout1⟩, ⟨hq2, hout2⟩⟩
            have hxQ : ∀ i : Fin 3, |x i - x_star i| < δ := by
              intro i; fin_cases i <;> assumption
            exact ⟨hxQ, hx0, hRin_all x ((hQ_iff x).mpr hxQ), hout1, hout2⟩
        rw [hEqS]; exact ⟨hNeB, hPreB⟩

      · 
        have hw1_le_in : |w₁_s| ≤ R_in := by rw [hMs_eq]; exact le_max_left _ _
        have hw2_le_in : |w₂_s| ≤ R_in := by rw [hMs_eq]; exact le_max_right _ _
        have hRout_all : ∀ x ∈ Q, max (|x 1 - p.1|) (|x 2 - p.2|) < R_out := by
          intro x hxQ
          have hd1 : |x 1 - x_star 1| < δ := (hQ_iff x).mp hxQ 1
          have hd2 : |x 2 - x_star 2| < δ := (hQ_iff x).mp hxQ 2
          have h1 : |x 1 - p.1| ≤ |w₁_s| + |x 1 - x_star 1| := by
            calc |x 1 - p.1| = |w₁_s + (x 1 - x_star 1)| := by dsimp [w₁_s]; ring_nf
              _ ≤ |w₁_s| + |x 1 - x_star 1| := abs_add_le _ _
          have h2 : |x 2 - p.2| ≤ |w₂_s| + |x 2 - x_star 2| := by
            calc |x 2 - p.2| = |w₂_s + (x 2 - x_star 2)| := by dsimp [w₂_s]; ring_nf
              _ ≤ |w₂_s| + |x 2 - x_star 2| := abs_add_le _ _
          exact max_lt (by linarith) (by linarith)
        rcases lt_or_eq_of_le hw1_le_in with hw1_lt | hw1_eq
        · 
          have hw2_eq : |w₂_s| = R_in := by
            rcases max_choice (|w₁_s|) (|w₂_s|) with hm | hm
            · exfalso; linarith [hMs_eq]
            · linarith [hMs_eq]
          have hw1_below : ∀ x ∈ Q, ¬ (R_in < |x 1 - p.1|) := by
            intro x hxQ
            have hδ_le : δ ≤ (R_in - |w₁_s|) / 2 := by
              have h := hδ_w1_in (ne_of_lt hw1_lt)
              rwa [abs_of_neg (by linarith), neg_sub] at h
            have hd1 : |x 1 - x_star 1| < δ := (hQ_iff x).mp hxQ 1
            have h1 : |x 1 - p.1| ≤ |w₁_s| + |x 1 - x_star 1| := by
              calc |x 1 - p.1| = |w₁_s + (x 1 - x_star 1)| := by dsimp [w₁_s]; ring_nf
                _ ≤ |w₁_s| + |x 1 - x_star 1| := abs_add_le _ _
            linarith
          obtain ⟨lo₂, hi₂, hlt₂, hIff₂⟩ := hInInterval (x_star 2) p.2 hw2_eq
          obtain ⟨hNeB, hPreB, hBIff⟩ :=
            hOpenBoxIff a₀ b₀ (x_star 1 - δ) (x_star 1 + δ) lo₂ hi₂ hab₀ (by linarith) hlt₂
          have hEqS : S_in = openBox3 (BraidClosure.mkR3 a₀ (x_star 1 - δ) lo₂)
              (BraidClosure.mkR3 b₀ (x_star 1 + δ) hi₂) := by
            ext x
            rw [hBIff x, ← hx0_in_iff (x 0), ← hIff₂ (x 2)]
            simp only [S_in, Set.mem_setOf_eq, hQ_iff, lt_max_iff]
            constructor
            · rintro ⟨hq, hx0, hin12, _⟩
              have hd1 := abs_lt.mp (hq 1)
              have hin2 : R_in < |x 2 - p.2| :=
                hin12.resolve_left (hw1_below x ((hQ_iff x).mpr hq))
              exact ⟨⟨hq 0, hx0⟩, ⟨by linarith, by linarith⟩, ⟨hq 2, hin2⟩⟩
            · rintro ⟨⟨hq0, hx0⟩, ⟨h1a, h1b⟩, ⟨hq2, hin2⟩⟩
              have hq1 : |x 1 - x_star 1| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
              have hxQ : ∀ i : Fin 3, |x i - x_star i| < δ := by
                intro i; fin_cases i <;> assumption
              exact ⟨hxQ, hx0, Or.inr hin2, hRout_all x ((hQ_iff x).mpr hxQ)⟩
          rw [hEqS]; exact ⟨hNeB, hPreB⟩
        · rcases lt_or_eq_of_le hw2_le_in with hw2_lt | hw2_eq
          · 
            have hw2_below : ∀ x ∈ Q, ¬ (R_in < |x 2 - p.2|) := by
              intro x hxQ
              have hδ_le : δ ≤ (R_in - |w₂_s|) / 2 := by
                have h := hδ_w2_in (ne_of_lt hw2_lt)
                rwa [abs_of_neg (by linarith), neg_sub] at h
              have hd2 : |x 2 - x_star 2| < δ := (hQ_iff x).mp hxQ 2
              have h2 : |x 2 - p.2| ≤ |w₂_s| + |x 2 - x_star 2| := by
                calc |x 2 - p.2| = |w₂_s + (x 2 - x_star 2)| := by dsimp [w₂_s]; ring_nf
                  _ ≤ |w₂_s| + |x 2 - x_star 2| := abs_add_le _ _
              linarith
            obtain ⟨lo₁, hi₁, hlt₁, hIff₁⟩ := hInInterval (x_star 1) p.1 hw1_eq
            obtain ⟨hNeB, hPreB, hBIff⟩ :=
              hOpenBoxIff a₀ b₀ lo₁ hi₁ (x_star 2 - δ) (x_star 2 + δ) hab₀ hlt₁ (by linarith)
            have hEqS : S_in = openBox3 (BraidClosure.mkR3 a₀ lo₁ (x_star 2 - δ))
                (BraidClosure.mkR3 b₀ hi₁ (x_star 2 + δ)) := by
              ext x
              rw [hBIff x, ← hx0_in_iff (x 0), ← hIff₁ (x 1)]
              simp only [S_in, Set.mem_setOf_eq, hQ_iff, lt_max_iff]
              constructor
              · rintro ⟨hq, hx0, hin12, _⟩
                have hd2 := abs_lt.mp (hq 2)
                have hin1 : R_in < |x 1 - p.1| :=
                  hin12.resolve_right (hw2_below x ((hQ_iff x).mpr hq))
                exact ⟨⟨hq 0, hx0⟩, ⟨hq 1, hin1⟩, ⟨by linarith, by linarith⟩⟩
              · rintro ⟨⟨hq0, hx0⟩, ⟨hq1, hin1⟩, ⟨h2a, h2b⟩⟩
                have hq2 : |x 2 - x_star 2| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
                have hxQ : ∀ i : Fin 3, |x i - x_star i| < δ := by
                  intro i; fin_cases i <;> assumption
                exact ⟨hxQ, hx0, Or.inl hin1, hRout_all x ((hQ_iff x).mpr hxQ)⟩
            rw [hEqS]; exact ⟨hNeB, hPreB⟩
          · 
            obtain ⟨lo₁, hi₁, hlt₁, hIff₁⟩ := hInInterval (x_star 1) p.1 hw1_eq
            obtain ⟨lo₂, hi₂, hlt₂, hIff₂⟩ := hInInterval (x_star 2) p.2 hw2_eq
            let B₁ : Set R3 := openBox3 (BraidClosure.mkR3 a₀ lo₁ (x_star 2 - δ))
              (BraidClosure.mkR3 b₀ hi₁ (x_star 2 + δ))
            let B₂ : Set R3 := openBox3 (BraidClosure.mkR3 a₀ (x_star 1 - δ) lo₂)
              (BraidClosure.mkR3 b₀ (x_star 1 + δ) hi₂)
            let B₁₂ : Set R3 := openBox3 (BraidClosure.mkR3 a₀ lo₁ lo₂)
              (BraidClosure.mkR3 b₀ hi₁ hi₂)
            obtain ⟨hNe₁, hPre₁, hIffB₁⟩ :=
              hOpenBoxIff a₀ b₀ lo₁ hi₁ (x_star 2 - δ) (x_star 2 + δ) hab₀ hlt₁ (by linarith)
            obtain ⟨_, hPre₂, hIffB₂⟩ :=
              hOpenBoxIff a₀ b₀ (x_star 1 - δ) (x_star 1 + δ) lo₂ hi₂ hab₀ (by linarith) hlt₂
            obtain ⟨⟨x_ov, hx_ov⟩, _, hIffB₁₂⟩ := hOpenBoxIff a₀ b₀ lo₁ hi₁ lo₂ hi₂ hab₀ hlt₁ hlt₂
            have hx_ov_B₁ : x_ov ∈ B₁ := by
              obtain ⟨c0, c1, c2⟩ := (hIffB₁₂ x_ov).mp hx_ov
              obtain ⟨hd2, _⟩ := (hIff₂ (x_ov 2)).mpr c2
              rcases abs_lt.mp hd2 with ⟨h2a, h2b⟩
              exact (hIffB₁ x_ov).mpr ⟨c0, c1, ⟨by linarith, by linarith⟩⟩
            have hx_ov_B₂ : x_ov ∈ B₂ := by
              obtain ⟨c0, c1, c2⟩ := (hIffB₁₂ x_ov).mp hx_ov
              obtain ⟨hd1, _⟩ := (hIff₁ (x_ov 1)).mpr c1
              rcases abs_lt.mp hd1 with ⟨h1a, h1b⟩
              exact (hIffB₂ x_ov).mpr ⟨c0, ⟨by linarith, by linarith⟩, c2⟩
            have hEqS : S_in = B₁ ∪ B₂ := by
              ext x
              simp only [S_in, B₁, B₂, Set.mem_union, hIffB₁, hIffB₂, ← hx0_in_iff (x 0),
                ← hIff₁ (x 1), ← hIff₂ (x 2), Set.mem_setOf_eq, hQ_iff, lt_max_iff]
              constructor
              · rintro ⟨hq, hx0, hin1 | hin2, _⟩
                · left
                  rcases abs_lt.mp (hq 2) with ⟨h2a, h2b⟩
                  exact ⟨⟨hq 0, hx0⟩, ⟨hq 1, hin1⟩, ⟨by linarith, by linarith⟩⟩
                · right
                  rcases abs_lt.mp (hq 1) with ⟨h1a, h1b⟩
                  exact ⟨⟨hq 0, hx0⟩, ⟨by linarith, by linarith⟩, ⟨hq 2, hin2⟩⟩
              · rintro (⟨⟨hq0, hx0⟩, ⟨hq1, hin1⟩, ⟨h2a, h2b⟩⟩ | ⟨⟨hq0, hx0⟩, ⟨h1a, h1b⟩, ⟨hq2, hin2⟩⟩)
                · have hq2 : |x 2 - x_star 2| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
                  have hxQ : ∀ i : Fin 3, |x i - x_star i| < δ := by
                    intro i; fin_cases i <;> assumption
                  exact ⟨hxQ, hx0, Or.inl hin1, hRout_all x ((hQ_iff x).mpr hxQ)⟩
                · have hq1 : |x 1 - x_star 1| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
                  have hxQ : ∀ i : Fin 3, |x i - x_star i| < δ := by
                    intro i; fin_cases i <;> assumption
                  exact ⟨hxQ, hx0, Or.inr hin2, hRout_all x ((hQ_iff x).mpr hxQ)⟩
            rw [hEqS]
            exact ⟨hNe₁.mono Set.subset_union_left, hPre₁.union x_ov hx_ov_B₁ hx_ov_B₂ hPre₂⟩

    
    let S_out : Set R3 := {x : R3 | x ∈ Q ∧ ¬ (|x 0| ≤ ℓ_w ∧
      R_in ≤ max (|x 1 - p.1|) (|x 2 - p.2|) ∧
      max (|x 1 - p.1|) (|x 2 - p.2|) ≤ R_out)}
    have hSout_props : S_out.Nonempty ∧ IsPreconnected S_out := by
      let a_cap : ℝ := if 0 ≤ x_star 0 then x_star 0 else x_star 0 - δ
      let b_cap : ℝ := if 0 ≤ x_star 0 then x_star 0 + δ else x_star 0
      have hab_cap : a_cap < b_cap := by dsimp [a_cap, b_cap]; split_ifs <;> linarith
      let C_cap : Set R3 := openBox3
        (BraidClosure.mkR3 a_cap (x_star 1 - δ) (x_star 2 - δ))
        (BraidClosure.mkR3 b_cap (x_star 1 + δ) (x_star 2 + δ))
      obtain ⟨hNe_cap, hPre_cap, hCapIff⟩ :=
        hOpenBoxIff a_cap b_cap (x_star 1 - δ) (x_star 1 + δ) (x_star 2 - δ) (x_star 2 + δ)
          hab_cap (by linarith) (by linarith)
      have hCapSub : C_cap ⊆ S_out := by
        intro x hxC
        obtain ⟨hc0, hc1, hc2⟩ := (hCapIff x).mp hxC
        have hq0_gt : |x 0 - x_star 0| < δ ∧ ℓ_w < |x 0| := by
          dsimp [a_cap, b_cap] at hc0
          split_ifs at hc0 with h
          · have hxs : x_star 0 = ℓ_w := by rwa [abs_of_nonneg h] at hx₀_abs
            rw [hxs] at hc0 ⊢
            exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩,
              by rw [abs_of_pos (by linarith)]; exact hc0.1⟩
          · have hxs : x_star 0 = -ℓ_w := by
              have := abs_of_neg (lt_of_not_ge h); linarith [hx₀_abs]
            rw [hxs] at hc0 ⊢
            exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩,
              by rw [abs_of_neg (by linarith)]; linarith⟩
        have hxQ : x ∈ Q := by
          rw [hQ_iff]; intro i; fin_cases i
          · exact hq0_gt.1
          · change |x 1 - x_star 1| < δ
            exact abs_lt.mpr ⟨by linarith [hc1.1], by linarith [hc1.2]⟩
          · change |x 2 - x_star 2| < δ
            exact abs_lt.mpr ⟨by linarith [hc2.1], by linarith [hc2.2]⟩
        exact ⟨hxQ, fun h_in => not_le_of_gt hq0_gt.2 h_in.1⟩

      let π_cap : R3 → R3 := fun x =>
        BraidClosure.mkR3 (x_star 0 + s₀ * (δ / 2)) (x 1) (x 2)
      have hπ_in_cap : ∀ x ∈ Q, π_cap x ∈ C_cap := by
        intro x hxQ
        have hq1 := abs_lt.mp ((hQ_iff x).mp hxQ 1)
        have hq2 := abs_lt.mp ((hQ_iff x).mp hxQ 2)
        rw [hCapIff]; dsimp [π_cap]; rw [hMk0, hMk1, hMk2]
        refine ⟨?_, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        dsimp [a_cap, b_cap, s₀]; split_ifs <;> exact ⟨by linarith, by linarith⟩
      have hSeg_sub : ∀ x ∈ S_out, segment ℝ x (π_cap x) ⊆ S_out := by
        rintro x ⟨hxQ, hx_nout⟩ z hz_seg
        have hπQ : π_cap x ∈ Q := (hCapSub (hπ_in_cap x hxQ)).1
        have hzQ : z ∈ Q := hConv_Q.segment_subset hxQ hπQ hz_seg
        rw [segment_eq_image] at hz_seg
        rcases hz_seg with ⟨t, ⟨ht0, ht1⟩, rfl⟩
        dsimp only at hzQ ⊢
        have hz1 : ((1 - t) • x + t • π_cap x) 1 = x 1 := by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          dsimp [π_cap]; rw [hMk1]; ring
        have hz2 : ((1 - t) • x + t • π_cap x) 2 = x 2 := by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          dsimp [π_cap]; rw [hMk2]; ring
        refine ⟨hzQ, fun ⟨hz0_le, hz_lo, hz_hi⟩ => ?_⟩
        rw [hz1, hz2] at hz_lo hz_hi
        have hx0_gt : ℓ_w < |x 0| := lt_of_not_ge (fun hle => hx_nout ⟨hle, hz_lo, hz_hi⟩)
        rw [hx0_sign_Q x hxQ] at hx0_gt
        have hz0_abs : |((1 - t) • x + t • π_cap x) 0| =
            s₀ * (((1 - t) • x + t • π_cap x) 0) := hx0_sign_Q _ hzQ
        have hs₀_sq : s₀ * s₀ = 1 := by dsimp [s₀]; split_ifs <;> norm_num
        have hz0_val : s₀ * (((1 - t) • x + t • π_cap x) 0) =
            (1 - t) * (s₀ * x 0) + t * (ℓ_w + δ / 2) := by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          dsimp [π_cap]; rw [hMk0, hs₀_val]
          calc s₀ * ((1 - t) * x 0 + t * (s₀ * ℓ_w + s₀ * (δ / 2)))
              = (1 - t) * (s₀ * x 0) + t * ((s₀ * s₀) * (ℓ_w + δ / 2)) := by ring
            _ = (1 - t) * (s₀ * x 0) + t * (ℓ_w + δ / 2) := by rw [hs₀_sq, one_mul]
        have hz0_gt : ℓ_w < |((1 - t) • x + t • π_cap x) 0| := by
          rw [hz0_abs, hz0_val]
          have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
          have hterm1 : (1 - t) * ℓ_w ≤ (1 - t) * (s₀ * x 0) :=
            mul_le_mul_of_nonneg_left (le_of_lt hx0_gt) h1t
          rcases eq_or_lt_of_le ht0 with rfl | ht_pos
          · simp only [sub_zero, one_mul, zero_mul, add_zero]; exact hx0_gt
          · have hterm2 : t * ℓ_w < t * (ℓ_w + δ / 2) :=
              mul_lt_mul_of_pos_left (by linarith [hδ_pos]) ht_pos
            linarith
        linarith

      refine ⟨hNe_cap.mono hCapSub, hPre_of_pair (fun a ha b hb => ?_)⟩
      let P₁ : Set R3 := C_cap ∪ segment ℝ a (π_cap a)
      let P : Set R3 := P₁ ∪ segment ℝ b (π_cap b)
      have hPre_P₁ : IsPreconnected P₁ :=
        hPre_cap.union (π_cap a) (hπ_in_cap a ha.1)
          (right_mem_segment ℝ a (π_cap a)) (convex_segment a (π_cap a)).isPreconnected
      have hPre_P : IsPreconnected P :=
        hPre_P₁.union (π_cap b) (Or.inl (hπ_in_cap b hb.1))
          (right_mem_segment ℝ b (π_cap b)) (convex_segment b (π_cap b)).isPreconnected
      refine ⟨P, Set.union_subset (Set.union_subset hCapSub (hSeg_sub a ha)) (hSeg_sub b hb),
        hPre_P, Or.inl (Or.inr (left_mem_segment ℝ a (π_cap a))),
        Or.inr (left_mem_segment ℝ b (π_cap b))⟩

    exact ⟨Q, hOpen_Q, hx_star_Q, hQ_pad, hSin_props.1, hSin_props.2, hSout_props.1, hSout_props.2⟩

  
  
  
  
  let δ_x : ℝ := η / 16
  have hη_pos : 0 < η := hη.1
  have hη_lt : η < 1 / 2 := hη.2
  have hδx_pos : 0 < δ_x := by dsimp [δ_x]; linarith
  have hδ_col_4 : 4 * δ_col ≤ δ_x := by
    dsimp [c₁, c_a, δ_x] at hδ_col_le ⊢; linarith
  have hCol_lo : c₁ - 3 * δ_x < ℓ₂ - δ_x := by
    dsimp [ℓ₂, c_a, c₁, δ_x] at hδ_col_4 ⊢; linarith
  have hCol_hi : ℓ₂ + δ_x < c₁ + 2 * δ_x := by
    dsimp [ℓ₂, c_a, c₁, δ_x] at hδ_col_pos ⊢; linarith
  have hc1_3_pos : 0 < c₁ - 3 * δ_x := by
    dsimp [c₁, δ_x]; linarith
  have hℓ₂_pos : 0 < ℓ₂ := by linarith
  have hr₀_pos : 0 < r₀ := by linarith
  have hc_win_lt : δ_r - (11 / 8 : ℝ) * μ_r < δ_r - (10 / 8 : ℝ) * μ_r := by linarith

  let M₂ : R3 → ℝ := fun x => max (|x 1 - p.1|) (|x 2 - p.2|)
  let G₂ : R3 → ℝ := fun z => |ρ_step z - r₀|

  have hGPA_ρ : IsGlobalPA ρ_step :=
    hGPA_max (hGPA_abs (hGPA_sub_const p.1 (hGPA_Φ 1)))
             (hGPA_abs (hGPA_sub_const p.2 (hGPA_Φ 2)))
  have hGPA_G₂ : IsGlobalPA G₂ := hGPA_abs (hGPA_sub_const r₀ hGPA_ρ)
  obtain ⟨hCont_G₂, cells_G₂, hPart_G₂, hAff_G₂⟩ := hGPA_G₂
  have hCont_Φ0 : Continuous (fun z : R3 => Φ_step z 0) := (hGPA_Φ 0).1

  have hInj_ht : Function.Injective h_tilde := Function.LeftInverse.injective hLeft_ht
  have hRight_ht : ∀ z ∈ h_tilde '' Set.univ, h_tilde (h_tilde_inv z) = z := by
    rintro z ⟨x, _, rfl⟩; rw [hLeft_ht]
  have hOpenMap_ht : ∀ U : Set R3, IsOpen U → IsOpen (h_tilde '' U) := by
    intro U hU
    have hEq : h_tilde '' U = (h_tilde '' Set.univ) ∩ h_tilde_inv ⁻¹' U := by
      ext z; constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, Set.mem_univ x, rfl⟩, by rw [Set.mem_preimage, hLeft_ht]; exact hx⟩
      · rintro ⟨hz_univ, hz_pre⟩
        exact ⟨h_tilde_inv z, hz_pre, hRight_ht z hz_univ⟩
    rw [hEq]
    exact hCont_inv.isOpen_inter_preimage hOpen_ht hU

  have hRho_diff : ∀ z ∈ Y_m, |ρ_step z - M₂ (h_tilde_inv z)| < μ_r / 8 := by
    intro z hzY
    have hd1 : |Φ_step z 1 - h_tilde_inv z 1| < μ_r / 8 :=
      lt_of_lt_of_le (hΦ_err z hzY 1) (min_le_right _ _)
    have hd2 : |Φ_step z 2 - h_tilde_inv z 2| < μ_r / 8 :=
      lt_of_lt_of_le (hΦ_err z hzY 2) (min_le_right _ _)
    have ha1 : |(|Φ_step z 1 - p.1| - |h_tilde_inv z 1 - p.1|)| < μ_r / 8 := by
      refine lt_of_le_of_lt ?_ hd1
      calc |(|Φ_step z 1 - p.1| - |h_tilde_inv z 1 - p.1|)|
          ≤ |(Φ_step z 1 - p.1) - (h_tilde_inv z 1 - p.1)| := abs_abs_sub_abs_le_abs_sub _ _
        _ = |Φ_step z 1 - h_tilde_inv z 1| := by ring_nf
    have ha2 : |(|Φ_step z 2 - p.2| - |h_tilde_inv z 2 - p.2|)| < μ_r / 8 := by
      refine lt_of_le_of_lt ?_ hd2
      calc |(|Φ_step z 2 - p.2| - |h_tilde_inv z 2 - p.2|)|
          ≤ |(Φ_step z 2 - p.2) - (h_tilde_inv z 2 - p.2)| := abs_abs_sub_abs_le_abs_sub _ _
        _ = |Φ_step z 2 - h_tilde_inv z 2| := by ring_nf
    rcases abs_lt.mp ha1 with ⟨h1a, h1b⟩
    rcases abs_lt.mp ha2 with ⟨h2a, h2b⟩
    dsimp [ρ_step, M₂]
    refine abs_lt.mpr ⟨?_, ?_⟩
    · rcases max_choice (|h_tilde_inv z 1 - p.1|) (|h_tilde_inv z 2 - p.2|) with hm | hm
      · rw [hm]; linarith [le_max_left (|Φ_step z 1 - p.1|) (|Φ_step z 2 - p.2|)]
      · rw [hm]; linarith [le_max_right (|Φ_step z 1 - p.1|) (|Φ_step z 2 - p.2|)]
    · rcases max_choice (|Φ_step z 1 - p.1|) (|Φ_step z 2 - p.2|) with hm | hm
      · rw [hm]; linarith [le_max_left (|h_tilde_inv z 1 - p.1|) (|h_tilde_inv z 2 - p.2|)]
      · rw [hm]; linarith [le_max_right (|h_tilde_inv z 1 - p.1|) (|h_tilde_inv z 2 - p.2|)]

  
  let x_ring : R3 := BraidClosure.mkR3 0 (p.1 + r₀) p.2
  let z_ring : R3 := h_tilde x_ring
  have hx_ring_M2 : M₂ x_ring = r₀ := by
    dsimp [M₂, x_ring]; rw [hMk1, hMk2, add_sub_cancel_left, sub_self,
      abs_of_pos hr₀_pos, abs_zero, max_eq_left (le_of_lt hr₀_pos)]
  have hz_ring_intY : z_ring ∈ interior Y_m := by
    apply hRing_in_Y
    refine ⟨x_ring, ⟨?_, ?_, ?_⟩, rfl⟩
    · dsimp [x_ring]; rw [hMk0, abs_zero]; linarith
    · change r₀ - 2 * δ_r ≤ M₂ x_ring; rw [hx_ring_M2]; linarith
    · change M₂ x_ring ≤ r₀ + 2 * δ_r; rw [hx_ring_M2]; linarith
  have hz_ring_Y : z_ring ∈ Y_m := interior_subset hz_ring_intY

  obtain ⟨z_max, _, hz_max⟩ :=
    hComp_Y.exists_isMaxOn ⟨z_ring, hz_ring_Y⟩ continuous_norm.continuousOn
  have hz_max_le : ∀ z ∈ Y_m, ‖z‖ ≤ ‖z_max‖ := isMaxOn_iff.mp hz_max
  let R_box : ℝ := ‖z_max‖ + 1
  have hR_box_pos : 0 < R_box := by dsimp [R_box]; linarith [norm_nonneg z_max]
  have hY_sub_box : Y_m ⊆ openCube3 R_box := by
    intro z hz i
    have h1 : |z i| ≤ ‖z‖ := hCoord_le_norm z i
    have h2 : ‖z‖ ≤ ‖z_max‖ := hz_max_le z hz
    change |z i| < ‖z_max‖ + 1
    linarith

  let planes_2 : List (R3 × ℝ) :=
    arrGridPlanes R_box 1 ++
      (cells_G₂.flatMap id).filter (fun q => @decide (q.1 ≠ 0) (Classical.propDecidable _))
  have hGrid_p2 : HasCubeGridPlanes planes_2 R_box 1 := by
    refine ⟨hR_box_pos, le_rfl, ?_, fun q hq => List.mem_append_left _ hq⟩
    intro q hq
    rcases List.mem_append.mp hq with hgrid | hfilt
    · simp only [arrGridPlanes, List.mem_flatMap, List.mem_finRange, List.mem_map,
        List.mem_range, true_and] at hgrid
      rcases hgrid with ⟨j, _, _, rfl⟩
      intro h0
      have hjj := congrArg (fun v : R3 => v j) h0
      fin_cases j <;> simp [arrAxisVec, BraidClosure.mkR3] at hjj
    · exact @of_decide_eq_true (q.1 ≠ 0) (Classical.propDecidable _) (List.mem_filter.mp hfilt).2

  have hCells_p2 : ∀ H ∈ cells_G₂,
      (∃ w c, ∀ x ∈ polyCellSet H, G₂ x = inner ℝ w x + c) ∧
      ∀ q ∈ H, q.1 ≠ 0 → q ∈ planes_2 := by
    intro H hH
    refine ⟨hAff_G₂ H hH, fun q hq hq0 => List.mem_append_right _ ?_⟩
    exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨H, hH, hq⟩,
      @decide_eq_true _ (Classical.propDecidable _) hq0⟩

  let badVals : Finset ℝ :=
    (arrRealizable planes_2 R_box).image (fun ν => G₂ (arrBary planes_2 R_box ν))
  obtain ⟨c_shell, hc_shell, hc_not_bad⟩ :=
    (Set.Ioo_infinite hc_win_lt).exists_notMem_finset badVals
  have hc_avoid : ∀ ν ∈ arrRealizable planes_2 R_box, arrRank planes_2 ν = 0 →
      G₂ (arrBary planes_2 R_box ν) ≠ c_shell := by
    intro ν hν _ hEq
    exact hc_not_bad (Finset.mem_image.mpr ⟨ν, hν, hEq⟩)
  have hc_shell_pos : 0 < c_shell := by linarith [hc_shell.1]
  have hc_shell_lt_δ : c_shell < δ_r := by linarith [hc_shell.2]

  let W_core : Set R3 := {z : R3 | z ∈ Y_m ∧ |Φ_step z 0| ≤ ℓ₂ ∧ G₂ z ≤ c_shell}

  have hColExact : ∀ z ∈ Y_m,
      ℓ₂ - δ_col / 8 ≤ |Φ_step z 0| → |Φ_step z 0| ≤ ℓ₂ + δ_col / 8 → G₂ z ≤ δ_r →
      Φ_step z = h_tilde_inv z ∧ h_tilde (Φ_step z) = z := by
    intro z hzY h0_lo h0_hi hG_le
    let x : R3 := h_tilde_inv z
    have hzx : h_tilde x = z := hRight_ht z (hSub_Y hzY)
    have hd0 : |Φ_step z 0 - x 0| < δ_col / 16 :=
      lt_of_lt_of_le (hΦ_err z hzY 0) (min_le_left _ _)
    have hdρ : |ρ_step z - M₂ x| < μ_r / 8 := hRho_diff z hzY
    have hx0_lo : c₁ - 3 * δ_x ≤ |x 0| := by
      have htri : |Φ_step z 0| ≤ |x 0| + |Φ_step z 0 - x 0| := by
        calc |Φ_step z 0| = |x 0 + (Φ_step z 0 - x 0)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      linarith
    have hx0_hi : |x 0| ≤ c₁ + 2 * δ_x := by
      have htri : |x 0| ≤ |Φ_step z 0| + |Φ_step z 0 - x 0| := by
        calc |x 0| = |Φ_step z 0 - (Φ_step z 0 - x 0)| := by ring_nf
          _ ≤ _ := abs_sub _ _
      linarith
    have hM_abs : |M₂ x - r₀| ≤ 2 * δ_r := by
      have htri : |M₂ x - r₀| ≤ |ρ_step z - M₂ x| + |ρ_step z - r₀| := by
        calc |M₂ x - r₀| = |(ρ_step z - r₀) - (ρ_step z - M₂ x)| := by ring_nf
          _ ≤ |ρ_step z - r₀| + |ρ_step z - M₂ x| := abs_sub _ _
          _ = |ρ_step z - M₂ x| + |ρ_step z - r₀| := add_comm _ _
      dsimp [G₂] at hG_le; linarith
    rcases abs_le.mp hM_abs with ⟨hM_lo, hM_hi⟩
    have hΦx : Φ_step z = x := by
      rw [← hzx]; exact hΦ_col x hx0_lo hx0_hi (by linarith) (by linarith)
    exact ⟨hΦx, by rw [hΦx, hzx]⟩

  have hW_sub_intY : W_core ⊆ interior Y_m := by
    rintro z ⟨hzY, hz0_le, hzG_le⟩
    let x : R3 := h_tilde_inv z
    have hzx : h_tilde x = z := hRight_ht z (hSub_Y hzY)
    have hd0 : |Φ_step z 0 - x 0| < δ_col / 16 :=
      lt_of_lt_of_le (hΦ_err z hzY 0) (min_le_left _ _)
    have hdρ : |ρ_step z - M₂ x| < μ_r / 8 := hRho_diff z hzY
    have hx0_hi : |x 0| ≤ c₁ + 2 * δ_x := by
      have htri : |x 0| ≤ |Φ_step z 0| + |Φ_step z 0 - x 0| := by
        calc |x 0| = |Φ_step z 0 - (Φ_step z 0 - x 0)| := by ring_nf
          _ ≤ _ := abs_sub _ _
      linarith
    have hM_abs : |M₂ x - r₀| ≤ 2 * δ_r := by
      have htri : |M₂ x - r₀| ≤ |ρ_step z - M₂ x| + |ρ_step z - r₀| := by
        calc |M₂ x - r₀| = |(ρ_step z - r₀) - (ρ_step z - M₂ x)| := by ring_nf
          _ ≤ |ρ_step z - r₀| + |ρ_step z - M₂ x| := abs_sub _ _
          _ = |ρ_step z - M₂ x| + |ρ_step z - r₀| := add_comm _ _
      dsimp [G₂] at hzG_le; linarith
    rcases abs_le.mp hM_abs with ⟨hM_lo, hM_hi⟩
    exact hRing_in_Y ⟨x, ⟨hx0_hi, by linarith, by linarith⟩, hzx⟩

  have hW_sub_box : W_core ⊆ openCube3 R_box := fun _ hz => hY_sub_box hz.1

  have hW_ne : W_core.Nonempty := by
    refine ⟨z_ring, hz_ring_Y, ?_, ?_⟩
    · have hd0 : |Φ_step z_ring 0 - x_ring 0| < δ_col / 16 := by
        have h := lt_of_lt_of_le (hΦ_err z_ring hz_ring_Y 0) (min_le_left _ _)
        dsimp [z_ring] at h; rwa [hLeft_ht] at h
      have hx0 : x_ring 0 = 0 := by dsimp [x_ring]; rw [hMk0]
      rw [hx0, sub_zero] at hd0
      linarith
    · have hdρ := hRho_diff z_ring hz_ring_Y
      dsimp [z_ring] at hdρ ⊢
      rw [hLeft_ht, hx_ring_M2] at hdρ
      dsimp [G₂]; linarith [hc_shell.1]

  have hClosed_W : IsClosed W_core := by
    have hEq : W_core = Y_m ∩ ({z : R3 | |Φ_step z 0| ≤ ℓ₂} ∩ {z : R3 | G₂ z ≤ c_shell}) := by
      ext z; rfl
    rw [hEq]
    exact hComp_Y.isClosed.inter
      ((isClosed_le hCont_Φ0.abs continuous_const).inter
        (isClosed_le hCont_G₂ continuous_const))
  have hComp_W : IsCompact W_core :=
    IsCompact.of_isClosed_subset hComp_Y hClosed_W (fun _ hz => hz.1)

  
  let U_int : Set R3 := {z : R3 | z ∈ interior Y_m ∧ |Φ_step z 0| < ℓ₂ ∧ G₂ z < c_shell}
  have hOpen_Uint : IsOpen U_int :=
    isOpen_interior.inter
      ((isOpen_lt hCont_Φ0.abs continuous_const).inter
        (isOpen_lt hCont_G₂ continuous_const))
  have hInt_W_eq : interior W_core = U_int := by
    apply Set.Subset.antisymm
    · intro z hz_int
      obtain ⟨r_z, hr_z_pos, hBall_z⟩ := Metric.isOpen_iff.mp isOpen_interior z hz_int
      have hzW : z ∈ W_core := interior_subset hz_int
      have hz_intY : z ∈ interior Y_m := hW_sub_intY hzW
      have hz_box : z ∈ openCube3 R_box := hW_sub_box hzW
      have hz_G_lt : G₂ z < c_shell := by
        rcases lt_or_eq_of_le hzW.2.2 with hlt | heq
        · exact hlt
        · exfalso
          obtain ⟨v_up, t_max, ht_max_pos, hUp⟩ :=
            (hArrCylNhd planes_2 R_box c_shell G₂ cells_G₂ z
              hCont_G₂ hGrid_p2 hPart_G₂ hCells_p2 hc_avoid hz_box heq).1
          have hden_pos : 0 < ‖v_up‖ + 1 := by linarith [norm_nonneg v_up]
          let t : ℝ := (1 / 2 : ℝ) * min t_max (r_z / (‖v_up‖ + 1))
          have ht_pos : 0 < t :=
            mul_pos (by norm_num) (lt_min ht_max_pos (div_pos hr_z_pos hden_pos))
          have ht_lt : t < t_max := by
            have := min_le_left t_max (r_z / (‖v_up‖ + 1))
            dsimp [t]; linarith
          have ht_rz : t * (‖v_up‖ + 1) < r_z := by
            have hle : t ≤ (1 / 2 : ℝ) * (r_z / (‖v_up‖ + 1)) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
            have h1 : t * (‖v_up‖ + 1) ≤ (1 / 2 : ℝ) * r_z := by
              have := mul_le_mul_of_nonneg_right hle (le_of_lt hden_pos)
              have hsimp : (1 / 2 : ℝ) * (r_z / (‖v_up‖ + 1)) * (‖v_up‖ + 1) = (1 / 2 : ℝ) * r_z := by
                field_simp [ne_of_gt hden_pos]
              rwa [hsimp] at this
            linarith
          have hz'_ball : z + t • v_up ∈ Metric.ball z r_z := by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (le_of_lt ht_pos)]
            nlinarith [norm_nonneg v_up]
          have hz'_W : z + t • v_up ∈ W_core := interior_subset (hBall_z hz'_ball)
          linarith [hz'_W.2.2, hUp t ht_pos ht_lt]
      have hz_0_lt : |Φ_step z 0| < ℓ₂ := by
        rcases lt_or_eq_of_le hzW.2.1 with hlt | heq
        · exact hlt
        · exfalso
          obtain ⟨hΦz_eq, hht_z⟩ := hColExact z hzW.1
            (by linarith [heq, hδ_col_pos]) (by linarith [heq, hδ_col_pos])
            (by linarith [hzW.2.2, hc_shell_lt_δ])
          let x : R3 := Φ_step z
          have hx_ht : h_tilde x = z := hht_z
          have hx0_abs : |x 0| = ℓ₂ := heq
          have hx_M2 : |M₂ x - r₀| ≤ c_shell := by
            have hρx : ρ_step z = M₂ x := rfl
            simpa [G₂, hρx] using hzW.2.2
          rcases abs_le.mp hx_M2 with ⟨hx_M2_lo, hx_M2_hi⟩
          obtain ⟨δ₀, hδ₀_pos, hContAt_ht⟩ :=
            Metric.continuousAt_iff.mp (hCont_ht.continuousAt (x := x)) r_z hr_z_pos
          let s : ℝ := (1 / 2 : ℝ) * min δ₀ δ_x
          have hs_pos : 0 < s := mul_pos (by norm_num) (lt_min hδ₀_pos hδx_pos)
          have hs_δ₀ : s < δ₀ := by
            have := min_le_left δ₀ δ_x; dsimp [s]; linarith
          have hs_δx : s < δ_x := by
            have := min_le_right δ₀ δ_x; dsimp [s]; linarith
          let sgn₀ : ℝ := if 0 ≤ x 0 then 1 else -1
          let x' : R3 := BraidClosure.mkR3 (x 0 + sgn₀ * s) (x 1) (x 2)
          have hsgn_sq : sgn₀ ^ 2 = 1 := by dsimp [sgn₀]; split_ifs <;> norm_num
          have hnorm_x' : ‖x' - x‖ = s := by
            have hsq : ‖x' - x‖ ^ 2 = s ^ 2 := by
              rw [hNormSq3]
              dsimp [x']
              simp only [PiLp.sub_apply, hMk0, hMk1, hMk2, sub_self, add_sub_cancel_left]
              calc (sgn₀ * s) ^ 2 + 0 ^ 2 + 0 ^ 2 = sgn₀ ^ 2 * s ^ 2 := by ring
                _ = s ^ 2 := by rw [hsgn_sq, one_mul]
            nlinarith [norm_nonneg (x' - x)]
          have hzx'_ball : h_tilde x' ∈ Metric.ball z r_z := by
            have hd : dist x' x < δ₀ := by rw [dist_eq_norm, hnorm_x']; exact hs_δ₀
            have h1 := hContAt_ht hd
            rwa [hx_ht] at h1
          have hx'0_abs : |x' 0| = ℓ₂ + s := by
            dsimp [x']; rw [hMk0]; dsimp [sgn₀]
            split_ifs with hnn
            · have hx0 : x 0 = ℓ₂ := by rwa [abs_of_nonneg hnn] at hx0_abs
              rw [hx0, one_mul, abs_of_pos (by linarith)]
            · have hx0 : x 0 = -ℓ₂ := by
                have := abs_of_neg (lt_of_not_ge hnn); linarith [hx0_abs]
              have hneg : -ℓ₂ + (-1) * s = -(ℓ₂ + s) := by ring
              rw [hx0, hneg, abs_neg, abs_of_pos (by linarith)]
          have hM2_x' : M₂ x' = M₂ x := by dsimp [M₂, x']; rw [hMk1, hMk2]
          have hΦx' : Φ_step (h_tilde x') = x' := by
            apply hΦ_col x'
            · change c₁ - 3 * δ_x ≤ |x' 0|; rw [hx'0_abs]; linarith [hCol_lo, hs_pos, hδx_pos]
            · change |x' 0| ≤ c₁ + 2 * δ_x; rw [hx'0_abs]; linarith [hCol_hi, hs_δx]
            · change r₀ - 2 * δ_r ≤ M₂ x'; rw [hM2_x']; linarith
            · change M₂ x' ≤ r₀ + 2 * δ_r; rw [hM2_x']; linarith
          have hz'_W : h_tilde x' ∈ W_core := interior_subset (hBall_z hzx'_ball)
          have hle_ℓ₂ : |Φ_step (h_tilde x') 0| ≤ ℓ₂ := hz'_W.2.1
          rw [hΦx', hx'0_abs] at hle_ℓ₂
          linarith
      exact ⟨hz_intY, hz_0_lt, hz_G_lt⟩
    · exact interior_maximal
        (fun z ⟨h1, h2, h3⟩ => ⟨interior_subset h1, le_of_lt h2, le_of_lt h3⟩) hOpen_Uint

  
  have hBdryNhd : ∀ y ∈ W_core \ interior W_core, ∀ ρ : ℝ, 0 < ρ →
      ∃ V : Set R3,
        IsOpen V ∧ y ∈ V ∧ V ⊆ Metric.ball y ρ ∧
        (V ∩ interior W_core).Nonempty ∧ IsPreconnected (V ∩ interior W_core) ∧
        (V \ W_core).Nonempty ∧ IsPreconnected (V \ W_core) := by
    intro y ⟨hy_W, hy_nint⟩ ρ hρ_pos
    have hy_intY : y ∈ interior Y_m := hW_sub_intY hy_W
    have hy_box : y ∈ openCube3 R_box := hW_sub_box hy_W
    have hy_nUint : y ∉ U_int := by rwa [← hInt_W_eq]
    rcases lt_or_eq_of_le hy_W.2.1 with hy0_lt | hy0_eq
    · 
      have hyG_eq : G₂ y = c_shell := by
        rcases lt_or_eq_of_le hy_W.2.2 with hlt | heq
        · exact False.elim (hy_nUint ⟨hy_intY, hy0_lt, hlt⟩)
        · exact heq
      let U_amb : Set R3 :=
        Metric.ball y ρ ∩ (interior Y_m ∩ {z : R3 | |Φ_step z 0| < ℓ₂})
      have hOpen_Uamb : IsOpen U_amb :=
        Metric.isOpen_ball.inter (isOpen_interior.inter (isOpen_lt hCont_Φ0.abs continuous_const))
      have hy_Uamb : y ∈ U_amb := ⟨Metric.mem_ball_self hρ_pos, hy_intY, hy0_lt⟩
      obtain ⟨V, hOpen_V, hy_V, hV_sub_Uamb, hNe_in, hPre_in, hNe_out, hPre_out⟩ :=
        (hArrCylNhd planes_2 R_box c_shell G₂ cells_G₂ y
          hCont_G₂ hGrid_p2 hPart_G₂ hCells_p2 hc_avoid hy_box hyG_eq).2
          U_amb hOpen_Uamb hy_Uamb
      have hEq_V_in : V ∩ interior W_core = {z : R3 | z ∈ V ∧ G₂ z < c_shell} := by
        rw [hInt_W_eq]; ext z
        simp only [Set.mem_inter_iff, U_int, Set.mem_setOf_eq]
        constructor
        · rintro ⟨hzV, _, _, hzG⟩; exact ⟨hzV, hzG⟩
        · rintro ⟨hzV, hzG⟩
          obtain ⟨_, hz_intY, hz0_lt⟩ := hV_sub_Uamb hzV
          exact ⟨hzV, hz_intY, hz0_lt, hzG⟩
      have hEq_V_out : V \ W_core = {z : R3 | z ∈ V ∧ c_shell < G₂ z} := by
        ext z
        simp only [Set.mem_diff, W_core, Set.mem_setOf_eq]
        constructor
        · rintro ⟨hzV, hnotW⟩
          obtain ⟨_, hz_intY, hz0_lt⟩ := hV_sub_Uamb hzV
          exact ⟨hzV, lt_of_not_ge (fun hle => hnotW ⟨interior_subset hz_intY, le_of_lt hz0_lt, hle⟩)⟩
        · rintro ⟨hzV, hzG_gt⟩
          exact ⟨hzV, fun ⟨_, _, hzG_le⟩ => not_le_of_gt hzG_gt hzG_le⟩
      refine ⟨V, hOpen_V, hy_V, fun z hz => (hV_sub_Uamb hz).1, ?_, ?_, ?_, ?_⟩
      · rw [hEq_V_in]; exact hNe_in
      · rw [hEq_V_in]; exact hPre_in
      · rw [hEq_V_out]; exact hNe_out
      · rw [hEq_V_out]; exact hPre_out

    · 
      have hyG_le : G₂ y ≤ c_shell := hy_W.2.2
      obtain ⟨hΦy_eq, hht_y⟩ := hColExact y hy_W.1
        (by linarith [hy0_eq, hδ_col_pos]) (by linarith [hy0_eq, hδ_col_pos])
        (by linarith [hyG_le, hc_shell_lt_δ])
      let x_star : R3 := Φ_step y
      have hx_star_ht : h_tilde x_star = y := hht_y
      have hx_star_0 : |x_star 0| = ℓ₂ := hy0_eq
      have hx_star_G : |M₂ x_star - r₀| ≤ c_shell := hy_W.2.2
      rcases abs_le.mp hx_star_G with ⟨hx_M_lo, hx_M_hi⟩
      let R_in : ℝ := r₀ - c_shell
      let R_out : ℝ := r₀ + c_shell
      have hRin_pos : 0 < R_in := by dsimp [R_in]; linarith
      have hRin_lt : R_in < R_out := by dsimp [R_in, R_out]; linarith
      obtain ⟨δ_ht, hδ_ht_pos, hContAt_ht⟩ :=
        Metric.continuousAt_iff.mp (hCont_ht.continuousAt (x := x_star)) ρ hρ_pos
      let δ_pad : ℝ := (1 / 4 : ℝ) * min δ_ht (min δ_x δ_r)
      have hδ_pad_pos : 0 < δ_pad :=
        mul_pos (by norm_num) (lt_min hδ_ht_pos (lt_min hδx_pos hδ_pos))
      have h2δp_ht : 2 * δ_pad < δ_ht := by
        have := min_le_left δ_ht (min δ_x δ_r); dsimp [δ_pad]; linarith
      have hδp_δx : δ_pad < δ_x := by
        have := le_trans (min_le_right δ_ht _) (min_le_left δ_x δ_r)
        dsimp [δ_pad]; linarith
      have hδp_δr : δ_pad < δ_r := by
        have := le_trans (min_le_right δ_ht _) (min_le_right δ_x δ_r)
        dsimp [δ_pad]; linarith

      obtain ⟨Q, hOpen_Q, hx_star_Q, hQ_pad, hNe_Sin, hPre_Sin, hNe_Sout, hPre_Sout⟩ :=
        hSqEndWallNhd ℓ₂ R_in R_out δ_pad x_star hℓ₂_pos hRin_pos hRin_lt hδ_pad_pos hx_star_0
          (by dsimp [R_in]; linarith) (by dsimp [R_out]; linarith)
      let V : Set R3 := h_tilde '' Q
      have hOpen_V : IsOpen V := hOpenMap_ht Q hOpen_Q
      have hy_V : y ∈ V := ⟨x_star, hx_star_Q, hx_star_ht⟩

      have hQ_props : ∀ x ∈ Q,
          h_tilde x ∈ Metric.ball y ρ ∧
          h_tilde x ∈ interior Y_m ∧
          Φ_step (h_tilde x) = x := by
        intro x hxQ
        have hnorm : ‖x - x_star‖ ≤ 2 * δ_pad :=
          hNorm_le_two_sup (x - x_star) δ_pad (le_of_lt hδ_pad_pos)
            (fun i => le_of_lt (hQ_pad x hxQ i))
        have hball : h_tilde x ∈ Metric.ball y ρ := by
          have hd : dist x x_star < δ_ht := by rw [dist_eq_norm]; linarith
          simpa [hx_star_ht] using hContAt_ht hd
        have hd0 : |(|x 0| - |x_star 0|)| < δ_pad :=
          lt_of_le_of_lt (abs_abs_sub_abs_le_abs_sub (x 0) (x_star 0)) (hQ_pad x hxQ 0)
        rw [hx_star_0] at hd0
        rcases abs_lt.mp hd0 with ⟨hx0_a, hx0_b⟩
        have hd1 : |(|x 1 - p.1| - |x_star 1 - p.1|)| < δ_pad := by
          have h := abs_abs_sub_abs_le_abs_sub (x 1 - p.1) (x_star 1 - p.1)
          have hs : (x 1 - p.1) - (x_star 1 - p.1) = x 1 - x_star 1 := by ring
          rw [hs] at h; exact lt_of_le_of_lt h (hQ_pad x hxQ 1)
        have hd2 : |(|x 2 - p.2| - |x_star 2 - p.2|)| < δ_pad := by
          have h := abs_abs_sub_abs_le_abs_sub (x 2 - p.2) (x_star 2 - p.2)
          have hs : (x 2 - p.2) - (x_star 2 - p.2) = x 2 - x_star 2 := by ring
          rw [hs] at h; exact lt_of_le_of_lt h (hQ_pad x hxQ 2)
        rcases abs_lt.mp hd1 with ⟨h1a, h1b⟩
        rcases abs_lt.mp hd2 with ⟨h2a, h2b⟩
        have hM_diff : |M₂ x - M₂ x_star| < δ_pad := by
          dsimp [M₂]; refine abs_lt.mpr ⟨?_, ?_⟩
          · rcases max_choice (|x_star 1 - p.1|) (|x_star 2 - p.2|) with hm | hm
            · rw [hm]; linarith [le_max_left (|x 1 - p.1|) (|x 2 - p.2|)]
            · rw [hm]; linarith [le_max_right (|x 1 - p.1|) (|x 2 - p.2|)]
          · rcases max_choice (|x 1 - p.1|) (|x 2 - p.2|) with hm | hm
            · rw [hm]; linarith [le_max_left (|x_star 1 - p.1|) (|x_star 2 - p.2|)]
            · rw [hm]; linarith [le_max_right (|x_star 1 - p.1|) (|x_star 2 - p.2|)]
        rcases abs_lt.mp hM_diff with ⟨hMa, hMb⟩
        have hx0_lo : c₁ - 3 * δ_x ≤ |x 0| := by linarith
        have hx0_hi : |x 0| ≤ c₁ + 2 * δ_x := by linarith
        have hMx_lo : r₀ - 2 * δ_r ≤ M₂ x := by linarith
        have hMx_hi : M₂ x ≤ r₀ + 2 * δ_r := by linarith
        exact ⟨hball, hRing_in_Y ⟨x, ⟨hx0_hi, hMx_lo, hMx_hi⟩, rfl⟩,
          hΦ_col x hx0_lo hx0_hi hMx_lo hMx_hi⟩

      let S_in : Set R3 := {x : R3 | x ∈ Q ∧ |x 0| < ℓ₂ ∧ R_in < M₂ x ∧ M₂ x < R_out}
      let S_out : Set R3 := {x : R3 | x ∈ Q ∧ ¬ (|x 0| ≤ ℓ₂ ∧ R_in ≤ M₂ x ∧ M₂ x ≤ R_out)}
      have hEq_Vin : V ∩ interior W_core = h_tilde '' S_in := by
        rw [hInt_W_eq]; ext z
        simp only [V, Set.mem_inter_iff, Set.mem_image, U_int, S_in, Set.mem_setOf_eq]
        constructor
        · rintro ⟨⟨x, hxQ, rfl⟩, _, hz0_lt, hzG_lt⟩
          obtain ⟨_, _, hΦx⟩ := hQ_props x hxQ
          have hρx : ρ_step (h_tilde x) = M₂ x := by dsimp [ρ_step, M₂]; rw [hΦx]
          dsimp [G₂] at hzG_lt; rw [hΦx] at hz0_lt; rw [hρx] at hzG_lt
          rcases abs_lt.mp hzG_lt with ⟨hg1, hg2⟩
          exact ⟨x, ⟨hxQ, hz0_lt, by dsimp [R_in]; linarith, by dsimp [R_out]; linarith⟩, rfl⟩
        · rintro ⟨x, ⟨hxQ, hx0_lt, hM_lo, hM_hi⟩, rfl⟩
          obtain ⟨_, hintY, hΦx⟩ := hQ_props x hxQ
          have hρx : ρ_step (h_tilde x) = M₂ x := by dsimp [ρ_step, M₂]; rw [hΦx]
          refine ⟨⟨x, hxQ, rfl⟩, hintY, by rwa [hΦx], ?_⟩
          dsimp [G₂]; rw [hρx]
          exact abs_lt.mpr ⟨by dsimp [R_in] at hM_lo; linarith,
            by dsimp [R_out] at hM_hi; linarith⟩

      have hEq_Vout : V \ W_core = h_tilde '' S_out := by
        ext z
        simp only [V, Set.mem_diff, Set.mem_image, W_core, S_out, Set.mem_setOf_eq]
        constructor
        · rintro ⟨⟨x, hxQ, rfl⟩, hnotW⟩
          obtain ⟨_, hintY, hΦx⟩ := hQ_props x hxQ
          have hρx : ρ_step (h_tilde x) = M₂ x := by dsimp [ρ_step, M₂]; rw [hΦx]
          refine ⟨x, ⟨hxQ, fun ⟨hx0_le, hM_lo, hM_hi⟩ => hnotW ⟨interior_subset hintY, ?_, ?_⟩⟩, rfl⟩
          · rwa [hΦx]
          · dsimp [G₂]; rw [hρx]
            exact abs_le.mpr ⟨by dsimp [R_in] at hM_lo; linarith,
              by dsimp [R_out] at hM_hi; linarith⟩
        · rintro ⟨x, ⟨hxQ, hnot_box⟩, rfl⟩
          obtain ⟨_, _, hΦx⟩ := hQ_props x hxQ
          have hρx : ρ_step (h_tilde x) = M₂ x := by dsimp [ρ_step, M₂]; rw [hΦx]
          refine ⟨⟨x, hxQ, rfl⟩, fun ⟨_, hz0_le, hzG_le⟩ => hnot_box ?_⟩
          rw [hΦx] at hz0_le
          dsimp [G₂] at hzG_le; rw [hρx] at hzG_le
          rcases abs_le.mp hzG_le with ⟨hg1, hg2⟩
          exact ⟨hz0_le, by dsimp [R_in]; linarith, by dsimp [R_out]; linarith⟩

      refine ⟨V, hOpen_V, hy_V, ?_, ?_, ?_, ?_, ?_⟩
      · rintro _ ⟨x, hxQ, rfl⟩; exact (hQ_props x hxQ).1
      · rw [hEq_Vin]; exact hNe_Sin.image h_tilde
      · rw [hEq_Vin]; exact hPre_Sin.image h_tilde hCont_ht.continuousOn
      · rw [hEq_Vout]; exact hNe_Sout.image h_tilde
      · rw [hEq_Vout]; exact hPre_Sout.image h_tilde hCont_ht.continuousOn

  
  have hReg_W : closure (interior W_core) = W_core := by
    apply Set.Subset.antisymm
    · exact hClosed_W.closure_subset_iff.mpr interior_subset
    · intro y hyW
      by_cases hy_int : y ∈ interior W_core
      · exact subset_closure hy_int
      · rw [Metric.mem_closure_iff]
        intro ε hε_pos
        obtain ⟨V, _, _, hV_ball, ⟨z, hzV, hz_int⟩, _, _, _⟩ :=
          hBdryNhd y ⟨hyW, hy_int⟩ ε hε_pos
        have hdist : dist z y < ε := hV_ball hzV
        exact ⟨z, hz_int, by rwa [dist_comm]⟩

  have hW_closedCube : W_core ⊆ closedCube3 R_box :=
    fun z hz i => le_of_lt (hW_sub_box hz i)
  obtain ⟨_, cells₀, hPart₀, hAff₀⟩ := hGPA_Φ 0
  let w₀_c : PolyCell3 → R3 := fun H => if h : H ∈ cells₀ then (hAff₀ H h).choose else 0
  let d₀_c : PolyCell3 → ℝ := fun H =>
    if h : H ∈ cells₀ then (hAff₀ H h).choose_spec.choose else 0
  have hw₀_c : ∀ H (hH : H ∈ cells₀), ∀ x ∈ polyCellSet H,
      Φ_step x 0 = inner ℝ (w₀_c H) x + d₀_c H := by
    intro H hH x hx; dsimp only [w₀_c, d₀_c]; simp only [hH, ↓reduceDIte]
    exact (hAff₀ H hH).choose_spec.choose_spec x hx
  let w₂_c : PolyCell3 → R3 := fun H => if h : H ∈ cells_G₂ then (hAff_G₂ H h).choose else 0
  let d₂_c : PolyCell3 → ℝ := fun H =>
    if h : H ∈ cells_G₂ then (hAff_G₂ H h).choose_spec.choose else 0
  have hw₂_c : ∀ H (hH : H ∈ cells_G₂), ∀ x ∈ polyCellSet H,
      G₂ x = inner ℝ (w₂_c H) x + d₂_c H := by
    intro H hH x hx; dsimp only [w₂_c, d₂_c]; simp only [hH, ↓reduceDIte]
    exact (hAff_G₂ H hH).choose_spec.choose_spec x hx

  let cutCells₀ : List PolyCell3 :=
    cells₀.map (fun H => [(w₀_c H, ℓ₂ - d₀_c H), (-w₀_c H, ℓ₂ + d₀_c H)])
  let cutCells_G₂ : List PolyCell3 :=
    cells_G₂.map (fun H => [(w₂_c H, c_shell - d₂_c H)])
  let seedCells : List PolyCell3 :=
    cells_Ym ++ cells₀ ++ cells_G₂ ++ cutCells₀ ++ cutCells_G₂

  obtain ⟨cells_W₀, hPart_W₀⟩ :=
    _hTK.2.2.2.2 W_core R_box seedCells hR_box_pos hClosed_W hW_closedCube hReg_W (by
      intro Q _hQ_ne _hQ_cube hQ_seed ⟨q₀, hq₀_intQ, hq₀_intW⟩
      have hq₀_W : q₀ ∈ W_core := interior_subset hq₀_intW
      have hq₀_Ym : q₀ ∈ Y_m := hq₀_W.1
      rw [hPart_Y.2.2] at hq₀_Ym
      obtain ⟨H_Y, hH_Y, hq₀_HY⟩ := hq₀_Ym
      have hHY_seed : H_Y ∈ seedCells :=
        List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ hH_Y)))
      have hSub_HY : polyCellSet Q ⊆ polyCellSet H_Y :=
        hPolySub_of_int_and_split hq₀_intQ hq₀_HY (hQ_seed H_Y hHY_seed)

      have hq₀_u0 : q₀ ∈ Set.univ := Set.mem_univ q₀
      rw [hPart₀.2.2] at hq₀_u0
      obtain ⟨H₀, hH₀, hq₀_H₀⟩ := hq₀_u0
      have hH₀_seed : H₀ ∈ seedCells :=
        List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_right _ hH₀)))
      have hSub_H₀ : polyCellSet Q ⊆ polyCellSet H₀ :=
        hPolySub_of_int_and_split hq₀_intQ hq₀_H₀ (hQ_seed H₀ hH₀_seed)

      let C₀ : PolyCell3 := [(w₀_c H₀, ℓ₂ - d₀_c H₀), (-w₀_c H₀, ℓ₂ + d₀_c H₀)]
      have hC₀_seed : C₀ ∈ seedCells :=
        List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hH₀))
      have hq₀_C₀ : q₀ ∈ polyCellSet C₀ := by
        have hΦ0 := hw₀_c H₀ hH₀ q₀ hq₀_H₀
        rcases abs_le.mp hq₀_W.2.1 with ⟨hlo, hhi⟩
        intro q hq
        simp only [C₀, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · linarith
        · rw [inner_neg_left]; linarith
      have hSub_C₀ : polyCellSet Q ⊆ polyCellSet C₀ :=
        hPolySub_of_int_and_split hq₀_intQ hq₀_C₀ (hQ_seed C₀ hC₀_seed)

      have hq₀_ug : q₀ ∈ Set.univ := Set.mem_univ q₀
      rw [hPart_G₂.2.2] at hq₀_ug
      obtain ⟨H_g, hH_g, hq₀_Hg⟩ := hq₀_ug
      have hHg_seed : H_g ∈ seedCells :=
        List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hH_g))
      have hSub_Hg : polyCellSet Q ⊆ polyCellSet H_g :=
        hPolySub_of_int_and_split hq₀_intQ hq₀_Hg (hQ_seed H_g hHg_seed)

      let C_g : PolyCell3 := [(w₂_c H_g, c_shell - d₂_c H_g)]
      have hCg_seed : C_g ∈ seedCells :=
        List.mem_append_right _ (List.mem_map_of_mem hH_g)
      have hq₀_Cg : q₀ ∈ polyCellSet C_g := by
        have hGg := hw₂_c H_g hH_g q₀ hq₀_Hg
        have hle := hq₀_W.2.2
        intro q hq
        simp only [C_g, List.mem_singleton] at hq; subst hq
        linarith
      have hSub_Cg : polyCellSet Q ⊆ polyCellSet C_g :=
        hPolySub_of_int_and_split hq₀_intQ hq₀_Cg (hQ_seed C_g hCg_seed)

      refine interior_mono (fun x hxQ => ⟨?_, ?_, ?_⟩)
      · rw [hPart_Y.2.2]; exact ⟨H_Y, hH_Y, hSub_HY hxQ⟩
      · have hΦx := hw₀_c H₀ hH₀ x (hSub_H₀ hxQ)
        have hc1 := hSub_C₀ hxQ (w₀_c H₀, ℓ₂ - d₀_c H₀) List.mem_cons_self
        have hc2 := hSub_C₀ hxQ (-w₀_c H₀, ℓ₂ + d₀_c H₀)
          (List.mem_cons_of_mem _ (List.mem_singleton_self _))
        dsimp only at hc1 hc2
        rw [inner_neg_left] at hc2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have hGx := hw₂_c H_g hH_g x (hSub_Hg hxQ)
        have hcg := hSub_Cg hxQ (w₂_c H_g, c_shell - d₂_c H_g) (List.mem_singleton_self _)
        dsimp only at hcg
        linarith)

  exact ⟨c_shell, R_box, planes_2, cells_W₀,
    hc_shell,
    hR_box_pos,
    hY_sub_box,
    hGrid_p2,
    ⟨cells_G₂, hPart_G₂, hCells_p2⟩,
    hc_avoid,
    hW_sub_intY,
    hW_sub_box,
    hW_ne,
    hComp_W,
    hInt_W_eq,
    hPart_W₀,
    hBdryNhd,
    hFiniteLineCompl⟩


theorem flat_triangle_arr_subdiv_sweep_euler_and_local_links (planes : List (R3 × ℝ)) (R_box : ℝ) (Δ : AnnTri3)
    (hGrid : HasCubeGridPlanes planes R_box 1)
    (hPoset : ArrPosetDiamondAndCarrierSpec planes R_box 1)
    (hEuler : ArrPolytopeAndCentralEulerSpec planes R_box)
    (hNonCol : ¬ Collinear ℝ ({Δ.1, Δ.2.1, Δ.2.2} : Set R3))
    (hInBox : annTriSet Δ ⊆ openCube3 R_box)
    (hTriBasis :
      let a := Δ.1
      let b := Δ.2.1
      let c := Δ.2.2
      let n := crossR3 (b - a) (c - a)
      let e₁ := -crossR3 n (b - a)
      let e₂ := -crossR3 n (c - b)
      let e₃ := -crossR3 n (a - c)
      0 < inner ℝ n n ∧ n ≠ 0 ∧ e₁ ≠ 0 ∧ e₂ ≠ 0 ∧ e₃ ≠ 0 ∧
      inner ℝ n e₁ = 0 ∧ inner ℝ n e₂ = 0 ∧ inner ℝ n e₃ = 0 ∧
      e₁ + e₂ + e₃ = 0 ∧
      (∀ y : R3,
        let α := -inner ℝ e₃ (y - a) / inner ℝ n n
        let β := -inner ℝ e₁ (y - a) / inner ℝ n n
        let γ := inner ℝ n (y - a) / inner ℝ n n
        y - a = α • (b - a) + β • (c - a) + γ • n ∧
        (y ∈ annTriSet Δ ↔
          inner ℝ n y = inner ℝ n a ∧
          inner ℝ e₁ y ≤ inner ℝ e₁ a ∧
          inner ℝ e₂ y ≤ inner ℝ e₂ b ∧
          inner ℝ e₃ y ≤ inner ℝ e₃ c)) ∧
      (∀ y ∈ annTriSet Δ,
        (y ∈ segment ℝ a b ↔ inner ℝ e₁ y = inner ℝ e₁ a) ∧
        (y ∈ segment ℝ b c ↔ inner ℝ e₂ y = inner ℝ e₂ b) ∧
        (y ∈ segment ℝ c a ↔ inner ℝ e₃ y = inner ℝ e₃ c)))
    (hPlanes :
      let n := crossR3 (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1)
      let e₁ := -crossR3 n (Δ.2.1 - Δ.1)
      let e₂ := -crossR3 n (Δ.2.2 - Δ.2.1)
      let e₃ := -crossR3 n (Δ.1 - Δ.2.2)
      (n, inner ℝ n Δ.1) ∈ planes ∧
      (e₁, inner ℝ e₁ Δ.1) ∈ planes ∧
      (e₂, inner ℝ e₂ Δ.2.1) ∈ planes ∧
      (e₃, inner ℝ e₃ Δ.2.2) ∈ planes) :
    let F₀ := (arrRealizable planes R_box).filter (fun σ =>
      @decide (arrRank planes σ = 0 ∧ arrBary planes R_box σ ∈ annTriSet Δ)
        (Classical.propDecidable _))
    let F₁ := (arrRealizable planes R_box).filter (fun σ =>
      @decide (arrRank planes σ = 1 ∧ arrBary planes R_box σ ∈ annTriSet Δ)
        (Classical.propDecidable _))
    let F₂ := (arrRealizable planes R_box).filter (fun σ =>
      @decide (arrRank planes σ = 2 ∧ arrBary planes R_box σ ∈ annTriSet Δ)
        (Classical.propDecidable _))
    let bdryΔ := segment ℝ Δ.1 Δ.2.1 ∪ segment ℝ Δ.2.1 Δ.2.2 ∪ segment ℝ Δ.2.2 Δ.1
    (∀ σ ∈ arrRealizable planes R_box, arrBary planes R_box σ ∈ annTriSet Δ →
      arrClosedFace planes R_box σ ⊆ annTriSet Δ ∧
      arrRank planes σ ≤ 2 ∧
      (arrBary planes R_box σ ∈ bdryΔ → arrRank planes σ ≤ 1)) ∧
    annTriSet Δ = (⋃ τ₂ ∈ F₂, arrClosedFace planes R_box τ₂) ∧
    (∀ σ ∈ F₀ ∪ F₁, ∃ τ₂ ∈ F₂, arrSignLe σ τ₂) ∧
    (∀ x ∈ ({Δ.1, Δ.2.1, Δ.2.2} : Set R3),
      ∃! ν : ArrSign planes.length, ν ∈ F₀ ∧ arrBary planes R_box ν = x) ∧
    (∀ p q : R3, (p, q) ∈ [(Δ.1, Δ.2.1), (Δ.2.1, Δ.2.2), (Δ.2.2, Δ.1)] →
      let F₀_seg := F₀.filter (fun σ =>
        @decide (arrBary planes R_box σ ∈ openSegment ℝ p q) (Classical.propDecidable _))
      let F₁_seg := F₁.filter (fun σ =>
        @decide (arrBary planes R_box σ ∈ openSegment ℝ p q) (Classical.propDecidable _))
      segment ℝ p q = (⋃ τ₁ ∈ F₁_seg, arrClosedFace planes R_box τ₁) ∧
      F₁_seg.card = F₀_seg.card + 1 ∧
      (∀ τ₀ ∈ F₀, arrBary planes R_box τ₀ ∈ segment ℝ p q →
        ∃ τ₁ ∈ F₁_seg, arrSignLe τ₀ τ₁)) ∧
    (∀ τ₁ ∈ F₁,
      (arrBary planes R_box τ₁ ∈ bdryΔ →
        (F₂.filter (fun τ₂ => @decide (arrSignLe τ₁ τ₂) (Classical.propDecidable _))).card = 1) ∧
      (arrBary planes R_box τ₁ ∉ bdryΔ →
        (F₂.filter (fun τ₂ => @decide (arrSignLe τ₁ τ₂) (Classical.propDecidable _))).card = 2)) ∧
    (∀ τ₀ ∈ F₀, ∀ τ₂_a ∈ F₂, ∀ τ₂_b ∈ F₂,
      arrSignLe τ₀ τ₂_a → arrSignLe τ₀ τ₂_b →
      Relation.ReflTransGen (fun x y =>
        x ∈ F₂ ∧ y ∈ F₂ ∧ arrSignLe τ₀ x ∧ arrSignLe τ₀ y ∧
        ∃ τ₁ ∈ F₁, arrSignLe τ₀ τ₁ ∧ arrSignLe τ₁ x ∧ arrSignLe τ₁ y) τ₂_a τ₂_b) ∧
    ((F₀.card : ℤ) - (F₁.card : ℤ) + (F₂.card : ℤ) = 1) :=
by
  rcases hPoset with ⟨h_u1, h_u2, h_u3, hPtSign, hMemFace, h_u6, h_u7, hRankMono, hLocalBall, hBaryProps, hRank0, h_urest⟩
  have hBaryRel : ∀ τ ∈ arrRealizable planes R_box, arrBary planes R_box τ ∈ arrRelInt planes R_box τ :=
    fun τ hτ => (hBaryProps τ hτ).2.2.1
  clear h_u1 h_u2 h_u3 h_u6 h_u7 h_urest hBaryProps hGrid hEuler
  have hPart1 :
      (∀ n d v : R3,
        let w := crossR3 n d
        let q := (inner ℝ n n) • d - (inner ℝ n d) • n
        inner ℝ n w = 0 ∧
        inner ℝ d w = 0 ∧
        inner ℝ w w = inner ℝ n n * inner ℝ d d - (inner ℝ n d) ^ 2 ∧
        (inner ℝ n n * inner ℝ w w) • v =
          (inner ℝ w w * inner ℝ n v) • n + (inner ℝ q v) • q + (inner ℝ n n * inner ℝ w v) • w) ∧
      (∀ (V₀ : Submodule ℝ R3) (C₀ : Set R3) (L_planes : List (R3 × ℝ)),
        C₀.Nonempty →
        Convex ℝ C₀ →
        (∀ x ∈ C₀, ∀ y ∈ C₀, x - y ∈ V₀) →
        (∀ x ∈ C₀, ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ V₀, ‖u‖ < δ → x + u ∈ C₀) →
        ∑ σ ∈ @Finset.filter _ (fun σ : ArrSign L_planes.length => ∃ y ∈ C₀, arrPtSign L_planes y = σ)
                (Classical.decPred _) Finset.univ,
          (-1 : ℤ) ^ (Module.finrank ℝ ↥(V₀ ⊓ arrDirSubmod L_planes σ)) =
          (-1 : ℤ) ^ (Module.finrank ℝ ↥V₀)) := by
    clear hNonCol hInBox hTriBasis hPlanes hPtSign hMemFace hRankMono hLocalBall hRank0 hBaryRel planes R_box Δ
    have hFin3All : ∀ (P : Fin 3 → Prop), P 0 → P 1 → P 2 → ∀ i : Fin 3, P i := by
      intro P h0 h1 h2 i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    have hFin3Cases : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    have hInner3 : ∀ x y : R3, inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
      intro x y
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    have hMkR3_0 : ∀ a b c : ℝ, BraidClosure.mkR3 a b c 0 = a := fun a b c => by simp [BraidClosure.mkR3]
    have hMkR3_1 : ∀ a b c : ℝ, BraidClosure.mkR3 a b c 1 = b := fun a b c => by simp [BraidClosure.mkR3]
    have hMkR3_2 : ∀ a b c : ℝ, BraidClosure.mkR3 a b c 2 = c := fun a b c => by simp [BraidClosure.mkR3]
    have hCrossProps : ∀ n d v : R3,
        let w := crossR3 n d
        let q := (inner ℝ n n) • d - (inner ℝ n d) • n
        inner ℝ n w = 0 ∧
        inner ℝ d w = 0 ∧
        inner ℝ w w = inner ℝ n n * inner ℝ d d - (inner ℝ n d) ^ 2 ∧
        (inner ℝ n n * inner ℝ w w) • v =
          (inner ℝ w w * inner ℝ n v) • n + (inner ℝ q v) • q + (inner ℝ n n * inner ℝ w v) • w := by
      intro n d v
      dsimp only
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [hInner3, crossR3, hMkR3_0, hMkR3_1, hMkR3_2]; ring
      · simp only [hInner3, crossR3, hMkR3_0, hMkR3_1, hMkR3_2]; ring
      · simp only [hInner3, crossR3, hMkR3_0, hMkR3_1, hMkR3_2]; ring
      · ext i
        refine hFin3All (fun k => ((inner ℝ n n * inner ℝ (crossR3 n d) (crossR3 n d)) • v) k = _) ?_ ?_ ?_ i
        · simp only [hInner3, crossR3, hMkR3_0, hMkR3_1, hMkR3_2,
            PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
        · simp only [hInner3, crossR3, hMkR3_0, hMkR3_1, hMkR3_2,
            PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
        · simp only [hInner3, crossR3, hMkR3_0, hMkR3_1, hMkR3_2,
            PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hSign0 : ∀ (L : List (R3 × ℝ)) (y : R3) (i : Fin L.length),
        arrPtSign L y i = 0 ↔ inner ℝ (L[i.val]'i.isLt).1 y < (L[i.val]'i.isLt).2 := by
      intro L y i
      dsimp [arrPtSign]
      split_ifs with h1 h2 <;> simp [h1]
    have hSign1 : ∀ (L : List (R3 × ℝ)) (y : R3) (i : Fin L.length),
        arrPtSign L y i = 1 ↔ inner ℝ (L[i.val]'i.isLt).1 y = (L[i.val]'i.isLt).2 := by
      intro L y i
      dsimp [arrPtSign]
      split_ifs with h1 h2
      · exact ⟨fun h => by exfalso; revert h; decide, fun heq => by linarith⟩
      · simp [h2]
      · exact ⟨fun h => by exfalso; revert h; decide, fun heq => False.elim (h2 heq)⟩
    have hSign2 : ∀ (L : List (R3 × ℝ)) (y : R3) (i : Fin L.length),
        arrPtSign L y i = 2 ↔ (L[i.val]'i.isLt).2 < inner ℝ (L[i.val]'i.isLt).1 y := by
      intro L y i
      dsimp [arrPtSign]
      split_ifs with h1 h2
      · exact ⟨fun h => by exfalso; revert h; decide, fun hgt => by linarith⟩
      · exact ⟨fun h => by exfalso; revert h; decide, fun hgt => by linarith⟩
      · refine ⟨fun _ => ?_, fun _ => rfl⟩
        rcases lt_trichotomy (inner ℝ (L[i.val]'i.isLt).1 y) (L[i.val]'i.isLt).2 with hlt | heq | hgt
        · exact False.elim (h1 hlt)
        · exact False.elim (h2 heq)
        · exact hgt
    have hPosList : ∀ L : List ℝ, (∀ r ∈ L, 0 < r) → ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ L, δ < r := by
      intro L hpos
      induction L with
      | nil => exact ⟨1, one_pos, by simp⟩
      | cons hd tl ih =>
        have hhd : 0 < hd := hpos hd List.mem_cons_self
        obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := ih (fun r hr => hpos r (List.mem_cons_of_mem _ hr))
        refine ⟨min (hd / 2) δ₀, lt_min (by linarith) hδ₀_pos, ?_⟩
        intro r hr
        rcases List.mem_cons.mp hr with rfl | htl
        · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
        · exact lt_of_le_of_lt (min_le_right _ _) (hδ₀ r htl)
    refine ⟨hCrossProps, ?_⟩
    intro V₀ C₀ planes hNe hConv hDiff hRelOpen
    induction planes with
    | nil =>
      rcases hNe with ⟨y₀, hy₀⟩
      let σ₀ : ArrSign [].length := arrPtSign [] y₀
      let S₀ := @Finset.filter _ (fun σ : ArrSign [].length => ∃ y ∈ C₀, arrPtSign [] y = σ)
        (Classical.decPred _) Finset.univ
      have hS₀_eq : S₀ = {σ₀} := by
        ext σ
        simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _; funext i; exact Fin.elim0 i
        · rintro rfl; exact ⟨y₀, hy₀, rfl⟩
      have hSub_eq : V₀ ⊓ arrDirSubmod [] σ₀ = V₀ := by
        ext v
        exact ⟨fun h => h.1, fun hv => ⟨hv, fun i _ => Fin.elim0 i⟩⟩
      change ∑ σ ∈ S₀, (-1 : ℤ) ^ (Module.finrank ℝ ↥(V₀ ⊓ arrDirSubmod [] σ)) = _
      rw [hS₀_eq, Finset.sum_singleton, hSub_eq]
    | cons p rest ih =>
      let relReal (L : List (R3 × ℝ)) : Finset (ArrSign L.length) :=
        @Finset.filter _ (fun σ : ArrSign L.length => ∃ y ∈ C₀, arrPtSign L y = σ)
          (Classical.decPred _) Finset.univ
      let relRk (L : List (R3 × ℝ)) (σ : ArrSign L.length) : ℕ :=
        Module.finrank ℝ ↥(V₀ ⊓ arrDirSubmod L σ)
      let tailSign : ArrSign (p :: rest).length → ArrSign rest.length :=
        fun σ' j => σ' j.succ
      have hPtTail : ∀ y : R3, tailSign (arrPtSign (p :: rest) y) = arrPtSign rest y := by
        intro y; funext j; rfl
      have hMapsTo : ∀ σ' ∈ relReal (p :: rest), tailSign σ' ∈ relReal rest := by
        intro σ' hσ'
        simp only [relReal, Finset.mem_filter, Finset.mem_univ, true_and] at hσ' ⊢
        rcases hσ' with ⟨y, hy, rfl⟩
        exact ⟨y, hy, hPtTail y⟩
      change ∑ σ' ∈ relReal (p :: rest), (-1 : ℤ) ^ (relRk (p :: rest) σ') = _
      rw [← Finset.sum_fiberwise_of_maps_to hMapsTo]
      have hFiberEq : ∀ σ ∈ relReal rest,
          (∑ σ' ∈ (relReal (p :: rest)).filter (fun σ' => tailSign σ' = σ),
            (-1 : ℤ) ^ (relRk (p :: rest) σ')) = (-1 : ℤ) ^ (relRk rest σ) := by
        intro σ hσ_mem
        have hσ_ex : ∃ y ∈ C₀, arrPtSign rest y = σ := by
          simpa only [relReal, Finset.mem_filter, Finset.mem_univ, true_and] using hσ_mem
        rcases hσ_ex with ⟨y_base, hy_base_C, hy_base_sgn⟩
        let W : Submodule ℝ R3 := V₀ ⊓ arrDirSubmod rest σ
        let d : ℕ := Module.finrank ℝ ↥W
        let C_σ : Set R3 := {y : R3 | y ∈ C₀ ∧ arrPtSign rest y = σ}
        have hy_base : y_base ∈ C_σ := ⟨hy_base_C, hy_base_sgn⟩
        have hConv_σ : Convex ℝ C_σ := by
          intro y₁ hy₁ y₂ hy₂ a b ha hb hab
          refine ⟨hConv hy₁.1 hy₂.1 ha hb hab, ?_⟩
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · have hb1 : b = 1 := by linarith
            subst hb1; simp [hy₂.2]
          · rcases eq_or_lt_of_le hb with rfl | hb_pos
            · have ha1 : a = 1 := by linarith
              subst ha1; simp [hy₁.2]
            · funext j
              have hj1 : arrPtSign rest y₁ j = σ j := congrFun hy₁.2 j
              have hj2 : arrPtSign rest y₂ j = σ j := congrFun hy₂.2 j
              have hlin : inner ℝ (rest[j.val]'j.isLt).1 (a • y₁ + b • y₂) =
                  a * inner ℝ (rest[j.val]'j.isLt).1 y₁ + b * inner ℝ (rest[j.val]'j.isLt).1 y₂ := by
                rw [inner_add_right, inner_smul_right, inner_smul_right]
              have hc_eq : (rest[j.val]'j.isLt).2 =
                  a * (rest[j.val]'j.isLt).2 + b * (rest[j.val]'j.isLt).2 := by
                calc (rest[j.val]'j.isLt).2 = (a + b) * (rest[j.val]'j.isLt).2 := by rw [hab, one_mul]
                  _ = _ := by ring
              rcases hFin3Cases (σ j) with hs0 | hs1 | hs2
              · rw [hs0] at hj1 hj2 ⊢
                have hl1 := (hSign0 rest y₁ j).mp hj1
                have hl2 := (hSign0 rest y₂ j).mp hj2
                exact (hSign0 rest _ j).mpr (by rw [hlin]; nlinarith)
              · rw [hs1] at hj1 hj2 ⊢
                have hl1 := (hSign1 rest y₁ j).mp hj1
                have hl2 := (hSign1 rest y₂ j).mp hj2
                exact (hSign1 rest _ j).mpr (by rw [hlin, hl1, hl2, ← hc_eq])
              · rw [hs2] at hj1 hj2 ⊢
                have hl1 := (hSign2 rest y₁ j).mp hj1
                have hl2 := (hSign2 rest y₂ j).mp hj2
                exact (hSign2 rest _ j).mpr (by rw [hlin]; nlinarith)
        have hDiff_σ : ∀ y₁ ∈ C_σ, ∀ y₂ ∈ C_σ, y₁ - y₂ ∈ W := by
          intro y₁ hy₁ y₂ hy₂
          refine ⟨hDiff y₁ hy₁.1 y₂ hy₂.1, ?_⟩
          intro j hj1
          have he1 := (hSign1 rest y₁ j).mp ((congrFun hy₁.2 j).trans hj1)
          have he2 := (hSign1 rest y₂ j).mp ((congrFun hy₂.2 j).trans hj1)
          rw [inner_sub_right, he1, he2, sub_self]
        have hOpen_σ : ∀ y₀ ∈ C_σ, ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ u ∈ W, ‖u‖ < δ₁ → y₀ + u ∈ C_σ := by
          intro y₀ hy₀
          obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hRelOpen y₀ hy₀.1
          let rFn (j : Fin rest.length) : Option ℝ :=
            if σ j = 1 then none
            else some (|inner ℝ (rest[j.val]'j.isLt).1 y₀ - (rest[j.val]'j.isLt).2| /
              (2 * (‖(rest[j.val]'j.isLt).1‖ + 1)))
          let radii : List ℝ := δ₀ :: (List.finRange rest.length).filterMap rFn
          have hRadiiPos : ∀ r ∈ radii, 0 < r := by
            intro r hr
            rcases List.mem_cons.mp hr with rfl | hfm
            · exact hδ₀_pos
            · rcases List.mem_filterMap.mp hfm with ⟨j, _, hj_eq⟩
              dsimp [rFn] at hj_eq
              split_ifs at hj_eq with hs1
              have hval : r = |inner ℝ (rest[j.val]'j.isLt).1 y₀ - (rest[j.val]'j.isLt).2| /
                  (2 * (‖(rest[j.val]'j.isLt).1‖ + 1)) := Option.some.inj hj_eq.symm
              rw [hval]
              have hne : inner ℝ (rest[j.val]'j.isLt).1 y₀ ≠ (rest[j.val]'j.isLt).2 := by
                intro heq
                apply hs1
                rw [← congrFun hy₀.2 j]
                exact (hSign1 rest y₀ j).mpr heq
              have hnum : 0 < |inner ℝ (rest[j.val]'j.isLt).1 y₀ - (rest[j.val]'j.isLt).2| :=
                abs_pos.mpr (sub_ne_zero.mpr hne)
              have hden : 0 < 2 * (‖(rest[j.val]'j.isLt).1‖ + 1) := by
                linarith [norm_nonneg (rest[j.val]'j.isLt).1]
              exact div_pos hnum hden
          obtain ⟨δ₁, hδ₁_pos, hδ₁_lt⟩ := hPosList radii hRadiiPos
          refine ⟨δ₁, hδ₁_pos, ?_⟩
          intro u hu hnorm
          have hu_lt0 : ‖u‖ < δ₀ := lt_trans hnorm (hδ₁_lt δ₀ List.mem_cons_self)
          refine ⟨hδ₀ u hu.1 hu_lt0, ?_⟩
          funext j
          by_cases hs1 : σ j = 1
          · have hj0 : inner ℝ (rest[j.val]'j.isLt).1 y₀ = (rest[j.val]'j.isLt).2 :=
              (hSign1 rest y₀ j).mp ((congrFun hy₀.2 j).trans hs1)
            have hju : inner ℝ (rest[j.val]'j.isLt).1 u = 0 := hu.2 j hs1
            rw [hs1]
            exact (hSign1 rest (y₀ + u) j).mpr (by rw [inner_add_right, hj0, hju, add_zero])
          · let rj := |inner ℝ (rest[j.val]'j.isLt).1 y₀ - (rest[j.val]'j.isLt).2| /
              (2 * (‖(rest[j.val]'j.isLt).1‖ + 1))
            have hrj_mem : rj ∈ radii := by
              refine List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨j, List.mem_finRange j, ?_⟩)
              simp [rFn, hs1, rj]
            have hδ₁_rj : δ₁ < rj := hδ₁_lt rj hrj_mem
            have hden_pos : 0 < 2 * (‖(rest[j.val]'j.isLt).1‖ + 1) := by
              linarith [norm_nonneg (rest[j.val]'j.isLt).1]
            have hbd1 : |inner ℝ (rest[j.val]'j.isLt).1 u| ≤ ‖(rest[j.val]'j.isLt).1‖ * ‖u‖ :=
              abs_real_inner_le_norm _ _
            have hbd2 : ‖(rest[j.val]'j.isLt).1‖ * ‖u‖ ≤ (‖(rest[j.val]'j.isLt).1‖ + 1) * δ₁ := by
              nlinarith [norm_nonneg (rest[j.val]'j.isLt).1, norm_nonneg u]
            have hbd3 : 2 * ((‖(rest[j.val]'j.isLt).1‖ + 1) * δ₁) <
                |inner ℝ (rest[j.val]'j.isLt).1 y₀ - (rest[j.val]'j.isLt).2| := by
              have hmul := (lt_div_iff₀ hden_pos).mp hδ₁_rj
              linarith
            have habs_u := abs_le.mp (le_trans hbd1 hbd2)
            rcases hFin3Cases (σ j) with hs0 | hs1' | hs2
            · rw [hs0]
              have hl0 : inner ℝ (rest[j.val]'j.isLt).1 y₀ < (rest[j.val]'j.isLt).2 :=
                (hSign0 rest y₀ j).mp ((congrFun hy₀.2 j).trans hs0)
              have habs_y : |inner ℝ (rest[j.val]'j.isLt).1 y₀ - (rest[j.val]'j.isLt).2| =
                  (rest[j.val]'j.isLt).2 - inner ℝ (rest[j.val]'j.isLt).1 y₀ := by
                rw [abs_of_neg (sub_neg.mpr hl0), neg_sub]
              rw [habs_y] at hbd3
              exact (hSign0 rest (y₀ + u) j).mpr (by rw [inner_add_right]; linarith [habs_u.2])
            · exact False.elim (hs1 hs1')
            · rw [hs2]
              have hl2 : (rest[j.val]'j.isLt).2 < inner ℝ (rest[j.val]'j.isLt).1 y₀ :=
                (hSign2 rest y₀ j).mp ((congrFun hy₀.2 j).trans hs2)
              have habs_y : |inner ℝ (rest[j.val]'j.isLt).1 y₀ - (rest[j.val]'j.isLt).2| =
                  inner ℝ (rest[j.val]'j.isLt).1 y₀ - (rest[j.val]'j.isLt).2 :=
                abs_of_pos (sub_pos.mpr hl2)
              rw [habs_y] at hbd3
              exact (hSign2 rest (y₀ + u) j).mpr (by rw [inner_add_right]; linarith [habs_u.1])
        let i0 : Fin (p :: rest).length := ⟨0, Nat.zero_lt_succ rest.length⟩
        let consSign (s : Fin 3) : ArrSign (p :: rest).length := fun i =>
          if h0 : i.val = 0 then s else σ ⟨i.val - 1, by have hi := i.isLt; simp at hi; omega⟩
        have hConsZero : ∀ s : Fin 3, consSign s i0 = s := fun s => by simp [consSign, i0]
        have hConsSucc : ∀ (s : Fin 3) (j : Fin rest.length), consSign s j.succ = σ j := by
          intro s j; simp [consSign]
        let Fib := (relReal (p :: rest)).filter (fun σ' => tailSign σ' = σ)
        have hConsTail : ∀ s : Fin 3, tailSign (consSign s) = σ := by
          intro s; funext j; exact hConsSucc s j
        have hEqCons : ∀ σ' : ArrSign (p :: rest).length,
            tailSign σ' = σ → σ' = consSign (σ' i0) := by
          intro σ' htail
          funext i
          by_cases hi0 : i.val = 0
          · have hieq : i = i0 := Fin.ext hi0
            rw [hieq, hConsZero]
          · let j : Fin rest.length := ⟨i.val - 1, by have hi := i.isLt; simp at hi; omega⟩
            have hieq : i = j.succ := Fin.ext (by dsimp [j]; omega)
            rw [hieq, hConsSucc, ← htail]
        have hConsInj : ∀ s₁ s₂ : Fin 3, consSign s₁ = consSign s₂ → s₁ = s₂ := by
          intro s₁ s₂ heq
          have h0 := congrFun heq i0
          rwa [hConsZero, hConsZero] at h0
        have hMemFib_iff : ∀ s : Fin 3,
            consSign s ∈ Fib ↔ ∃ y ∈ C_σ, arrPtSign (p :: rest) y i0 = s := by
          intro s
          simp only [Fib, relReal, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨y, hyC, hy_eq⟩, _⟩
            refine ⟨y, ⟨hyC, ?_⟩, ?_⟩
            · rw [← hPtTail y, hy_eq, hConsTail s]
            · rw [hy_eq, hConsZero]
          · rintro ⟨y, ⟨hyC, hy_rest⟩, hy0⟩
            refine ⟨⟨y, hyC, ?_⟩, hConsTail s⟩
            have h1 := hEqCons (arrPtSign (p :: rest) y) (by rw [hPtTail y, hy_rest])
            rw [hy0] at h1
            exact h1
        have hSubmod_cons : ∀ s : Fin 3,
            V₀ ⊓ arrDirSubmod (p :: rest) (consSign s) =
              W ⊓ { carrier := {v : R3 | s = 1 → inner ℝ p.1 v = 0}
                    add_mem' := fun {a b} ha hb hs => by rw [inner_add_right, ha hs, hb hs, add_zero]
                    zero_mem' := fun _ => inner_zero_right _
                    smul_mem' := fun r {a} ha hs => by rw [inner_smul_right, ha hs, mul_zero] } := by
          intro s
          ext v
          simp only [W, Submodule.mem_inf, Submodule.mem_mk, Set.mem_setOf_eq, arrDirSubmod]
          constructor
          · rintro ⟨hvV, hvD⟩
            refine ⟨⟨hvV, fun j hj => ?_⟩, fun hs => ?_⟩
            · have hj' : consSign s j.succ = 1 := by rwa [hConsSucc]
              exact hvD j.succ hj'
            · have h0' : consSign s i0 = 1 := by rwa [hConsZero]
              exact hvD i0 h0'
          · rintro ⟨⟨hvV, hvRest⟩, hv0⟩
            refine ⟨hvV, fun i hi => ?_⟩
            by_cases hi0 : i.val = 0
            · have hieq : i = i0 := Fin.ext hi0
              rw [hieq, hConsZero] at hi
              rw [hieq]; exact hv0 hi
            · let j : Fin rest.length := ⟨i.val - 1, by have hlt := i.isLt; simp at hlt; omega⟩
              have hieq : i = j.succ := Fin.ext (by dsimp [j]; omega)
              rw [hieq, hConsSucc] at hi
              rw [hieq]; exact hvRest j hi
        have hRk_ne1 : ∀ s : Fin 3, s ≠ 1 → relRk (p :: rest) (consSign s) = d := by
          intro s hs
          have hEqW : V₀ ⊓ arrDirSubmod (p :: rest) (consSign s) = W := by
            rw [hSubmod_cons s]
            ext v
            exact ⟨fun h => h.1, fun hvW => ⟨hvW, fun hs1 => False.elim (hs hs1)⟩⟩
          dsimp [relRk, d]
          rw [hEqW]
        by_cases hZeroW : ∀ u ∈ W, inner ℝ p.1 u = 0
        · have hRk_all : ∀ s : Fin 3, relRk (p :: rest) (consSign s) = d := by
            intro s
            have hEqW : V₀ ⊓ arrDirSubmod (p :: rest) (consSign s) = W := by
              rw [hSubmod_cons s]
              ext v
              exact ⟨fun h => h.1, fun hvW => ⟨hvW, fun _ => hZeroW v hvW⟩⟩
            dsimp [relRk, d]
            rw [hEqW]
          let s_base : Fin 3 := arrPtSign (p :: rest) y_base i0
          have hFib_eq : Fib = {consSign s_base} := by
            ext σ'
            simp only [Finset.mem_singleton]
            constructor
            · intro hmem
              have htail : tailSign σ' = σ := (Finset.mem_filter.mp hmem).2
              have hcons := hEqCons σ' htail
              rw [hcons] at hmem ⊢
              rcases (hMemFib_iff (σ' i0)).mp hmem with ⟨y, hy, hy0⟩
              have hdiff : y - y_base ∈ W := hDiff_σ y hy y_base hy_base
              have h0_diff : inner ℝ p.1 (y - y_base) = 0 := hZeroW _ hdiff
              have heq_in : inner ℝ p.1 y = inner ℝ p.1 y_base := by
                linarith [inner_sub_right (𝕜 := ℝ) p.1 y y_base]
              have hs_eq : arrPtSign (p :: rest) y i0 = s_base := by
                change (if inner ℝ p.1 y < p.2 then 0 else if inner ℝ p.1 y = p.2 then 1 else 2) =
                  (if inner ℝ p.1 y_base < p.2 then 0 else if inner ℝ p.1 y_base = p.2 then 1 else 2)
                rw [heq_in]
              rw [← hy0, hs_eq]
            · rintro rfl
              exact (hMemFib_iff s_base).mpr ⟨y_base, hy_base, rfl⟩
          change ∑ σ' ∈ Fib, (-1 : ℤ) ^ (relRk (p :: rest) σ') = (-1 : ℤ) ^ d
          rw [hFib_eq, Finset.sum_singleton, hRk_all s_base]
        · push_neg at hZeroW
          rcases hZeroW with ⟨u_raw, hu_raw_W, hu_raw_ne⟩
          have hExPos : ∃ u₀ ∈ W, 0 < inner ℝ p.1 u₀ := by
            rcases lt_or_gt_of_ne hu_raw_ne with hneg | hpos
            · exact ⟨-u_raw, W.neg_mem hu_raw_W, by rw [inner_neg_right]; linarith⟩
            · exact ⟨u_raw, hu_raw_W, hpos⟩
          rcases hExPos with ⟨u₀, hu₀_W, hu₀_pos⟩
          let φ : ↥W →ₗ[ℝ] ℝ := {
            toFun := fun x => inner ℝ p.1 x.1
            map_add' := fun x y => by simp [inner_add_right]
            map_smul' := fun r x => by simp [inner_smul_right]
          }
          have hφ_range : φ.range = ⊤ := by
            ext r
            simp only [Submodule.mem_top, iff_true, LinearMap.mem_range]
            refine ⟨(r / inner ℝ p.1 u₀) • ⟨u₀, hu₀_W⟩, ?_⟩
            simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, SetLike.val_smul, inner_smul_right]
            exact div_mul_cancel₀ r (ne_of_gt hu₀_pos)
          have hφ_rk_range : Module.finrank ℝ ↥φ.range = 1 := by
            rw [hφ_range, finrank_top, Module.finrank_self]
          have h_rn : Module.finrank ℝ ↥φ.range + Module.finrank ℝ ↥φ.ker = d :=
            LinearMap.finrank_range_add_finrank_ker φ
          have hd_ge1 : 1 ≤ d := by omega
          have hker_dim : Module.finrank ℝ ↥φ.ker = d - 1 := by omega
          have hMap_eq : Submodule.map W.subtype φ.ker =
              V₀ ⊓ arrDirSubmod (p :: rest) (consSign 1) := by
            rw [hSubmod_cons 1]
            ext v
            simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype,
              Submodule.mem_inf, Submodule.mem_mk, Set.mem_setOf_eq, forall_const, φ,
              LinearMap.coe_mk, AddHom.coe_mk]
            constructor
            · rintro ⟨⟨x, hxW⟩, hx0, rfl⟩
              exact ⟨hxW, hx0⟩
            · rintro ⟨hvW, hv0⟩
              exact ⟨⟨v, hvW⟩, hv0, rfl⟩
          have hRk_1 : relRk (p :: rest) (consSign 1) = d - 1 := by
            dsimp [relRk]
            rw [← hMap_eq, ← hker_dim]
            exact (Submodule.equivMapOfInjective W.subtype (Submodule.subtype_injective W) φ.ker).finrank_eq.symm
          by_cases hHit : ∃ y₁ ∈ C_σ, inner ℝ p.1 y₁ = p.2
          · rcases hHit with ⟨y₁, hy₁_C, hy₁_eq⟩
            obtain ⟨δ₁, hδ₁_pos, hδ₁_open⟩ := hOpen_σ y₁ hy₁_C
            let t : ℝ := δ₁ / (2 * (‖u₀‖ + 1))
            have ht_pos : 0 < t := div_pos hδ₁_pos (by linarith [norm_nonneg u₀])
            have htu_lt : ‖t • u₀‖ < δ₁ := by
              rw [norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
              have hden : 0 < 2 * (‖u₀‖ + 1) := by linarith [norm_nonneg u₀]
              have h1 : t * (2 * (‖u₀‖ + 1)) = δ₁ := div_mul_cancel₀ δ₁ (ne_of_gt hden)
              nlinarith [norm_nonneg u₀]
            have hym : y₁ + (-(t • u₀)) ∈ C_σ :=
              hδ₁_open _ (W.neg_mem (W.smul_mem t hu₀_W)) (by rwa [norm_neg])
            have hyp : y₁ + t • u₀ ∈ C_σ :=
              hδ₁_open _ (W.smul_mem t hu₀_W) htu_lt
            have hs0_mem : consSign 0 ∈ Fib := by
              refine (hMemFib_iff 0).mpr ⟨y₁ + (-(t • u₀)), hym, ?_⟩
              exact (hSign0 (p :: rest) _ i0).mpr (by
                change inner ℝ p.1 (y₁ + -(t • u₀)) < p.2
                rw [inner_add_right, inner_neg_right, inner_smul_right, hy₁_eq]
                nlinarith)
            have hs1_mem : consSign 1 ∈ Fib := by
              refine (hMemFib_iff 1).mpr ⟨y₁, hy₁_C, ?_⟩
              exact (hSign1 (p :: rest) _ i0).mpr hy₁_eq
            have hs2_mem : consSign 2 ∈ Fib := by
              refine (hMemFib_iff 2).mpr ⟨y₁ + t • u₀, hyp, ?_⟩
              exact (hSign2 (p :: rest) _ i0).mpr (by
                change p.2 < inner ℝ p.1 (y₁ + t • u₀)
                rw [inner_add_right, inner_smul_right, hy₁_eq]
                nlinarith)
            let c0 := consSign 0
            let c1 := consSign 1
            let c2 := consSign 2
            have hFib3 : Fib = {c0, c1, c2} := by
              ext σ'
              simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor
              · intro hmem
                have hcons := hEqCons σ' (Finset.mem_filter.mp hmem).2
                rw [hcons]
                rcases hFin3Cases (σ' i0) with h0 | h1 | h2
                · rw [h0]; left; rfl
                · rw [h1]; right; left; rfl
                · rw [h2]; right; right; rfl
              · rintro (rfl | rfl | rfl)
                · exact hs0_mem
                · exact hs1_mem
                · exact hs2_mem
            have hne01 : c0 ≠ c1 := fun h => by have := hConsInj 0 1 h; revert this; decide
            have hne02 : c0 ≠ c2 := fun h => by have := hConsInj 0 2 h; revert this; decide
            have hne12 : c1 ≠ c2 := fun h => by have := hConsInj 1 2 h; revert this; decide
            change ∑ σ' ∈ Fib, (-1 : ℤ) ^ (relRk (p :: rest) σ') = (-1 : ℤ) ^ d
            rw [hFib3,
                Finset.sum_insert (by simp [hne01, hne02]),
                Finset.sum_insert (by simp [hne12]),
                Finset.sum_singleton]
            dsimp only [c0, c1, c2]
            rw [hRk_ne1 0 (by decide), hRk_1, hRk_ne1 2 (by decide)]
            let m := d - 1
            have hd_split : d = m + 1 := (Nat.sub_add_cancel hd_ge1).symm
            change (-1 : ℤ) ^ d + ((-1 : ℤ) ^ m + (-1 : ℤ) ^ d) = (-1 : ℤ) ^ d
            rw [hd_split, pow_succ]
            ring
          · let s_base : Fin 3 := arrPtSign (p :: rest) y_base i0
            have hs_base_ne1 : s_base ≠ 1 := by
              intro hs1
              exact hHit ⟨y_base, hy_base, (hSign1 (p :: rest) y_base i0).mp hs1⟩
            have hConstSign : ∀ y ∈ C_σ, arrPtSign (p :: rest) y i0 = s_base := by
              intro y hy
              have hy_ne1 : arrPtSign (p :: rest) y i0 ≠ 1 := by
                intro hs1
                exact hHit ⟨y, hy, (hSign1 (p :: rest) y i0).mp hs1⟩
              have hNoOpp : ¬ (∃ y_lt ∈ C_σ, ∃ y_gt ∈ C_σ,
                  inner ℝ p.1 y_lt < p.2 ∧ p.2 < inner ℝ p.1 y_gt) := by
                rintro ⟨y_lt, hy_lt, y_gt, hy_gt, hlt, hgt⟩
                let a_v := inner ℝ p.1 y_lt
                let b_v := inner ℝ p.1 y_gt
                have hba : 0 < b_v - a_v := by dsimp [a_v, b_v]; linarith
                let θ : ℝ := (p.2 - a_v) / (b_v - a_v)
                have hθ0 : 0 ≤ θ := le_of_lt (div_pos (by dsimp [a_v]; linarith) hba)
                have h1θ0 : 0 ≤ 1 - θ := by
                  have hθ1 : θ < 1 := (div_lt_one hba).mpr (by dsimp [a_v, b_v]; linarith)
                  linarith
                have hym_C : (1 - θ) • y_lt + θ • y_gt ∈ C_σ :=
                  hConv_σ hy_lt hy_gt h1θ0 hθ0 (by ring)
                have hym_eq : inner ℝ p.1 ((1 - θ) • y_lt + θ • y_gt) = p.2 := by
                  rw [inner_add_right, inner_smul_right, inner_smul_right]
                  change (1 - θ) * a_v + θ * b_v = p.2
                  dsimp [θ]
                  field_simp [ne_of_gt hba]
                  ring
                exact hHit ⟨_, hym_C, hym_eq⟩
              rcases hFin3Cases (arrPtSign (p :: rest) y i0) with hy0 | hy1 | hy2 <;>
                rcases hFin3Cases s_base with hb0 | hb1 | hb2
              · exact hy0.trans hb0.symm
              · exact False.elim (hs_base_ne1 hb1)
              · exfalso
                exact hNoOpp ⟨y, hy, y_base, hy_base,
                  (hSign0 (p :: rest) y i0).mp hy0, (hSign2 (p :: rest) y_base i0).mp hb2⟩
              · exact False.elim (hy_ne1 hy1)
              · exact False.elim (hy_ne1 hy1)
              · exact False.elim (hy_ne1 hy1)
              · exfalso
                exact hNoOpp ⟨y_base, hy_base, y, hy,
                  (hSign0 (p :: rest) y_base i0).mp hb0, (hSign2 (p :: rest) y i0).mp hy2⟩
              · exact False.elim (hs_base_ne1 hb1)
              · exact hy2.trans hb2.symm
            have hFib1 : Fib = {consSign s_base} := by
              ext σ'
              simp only [Finset.mem_singleton]
              constructor
              · intro hmem
                have hcons := hEqCons σ' (Finset.mem_filter.mp hmem).2
                rw [hcons] at hmem ⊢
                rcases (hMemFib_iff (σ' i0)).mp hmem with ⟨y, hy, hy0⟩
                rw [← hy0, hConstSign y hy]
              · rintro rfl
                exact (hMemFib_iff s_base).mpr ⟨y_base, hy_base, rfl⟩
            change ∑ σ' ∈ Fib, (-1 : ℤ) ^ (relRk (p :: rest) σ') = (-1 : ℤ) ^ d
            rw [hFib1, Finset.sum_singleton, hRk_ne1 s_base hs_base_ne1]
      rw [Finset.sum_congr rfl hFiberEq, ih]
  obtain ⟨hCrossProps, hZasGen⟩ := hPart1
  have hZas : ∀ (V₀ : Submodule ℝ R3) (C₀ : Set R3),
      C₀.Nonempty → Convex ℝ C₀ →
      (∀ x ∈ C₀, ∀ y ∈ C₀, x - y ∈ V₀) →
      (∀ x ∈ C₀, ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ V₀, ‖u‖ < δ → x + u ∈ C₀) →
      ∑ σ ∈ @Finset.filter _ (fun σ : ArrSign planes.length => ∃ y ∈ C₀, arrPtSign planes y = σ)
              (Classical.decPred _) Finset.univ,
        (-1 : ℤ) ^ (Module.finrank ℝ ↥(V₀ ⊓ arrDirSubmod planes σ)) =
        (-1 : ℤ) ^ (Module.finrank ℝ ↥V₀) :=
    fun V₀ C₀ => hZasGen V₀ C₀ planes
  clear hZasGen
  have hPart2 :
      (let n := crossR3 (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1)
       Module.finrank ℝ ↥({
         carrier := {v : R3 | inner ℝ n v = 0}
         add_mem' := fun {x y} hx hy => by rw [Set.mem_setOf_eq, inner_add_right, hx, hy, add_zero]
         zero_mem' := by rw [Set.mem_setOf_eq, inner_zero_right]
         smul_mem' := fun r {x} hx => by rw [Set.mem_setOf_eq, inner_smul_right, hx, mul_zero]
       } : Submodule ℝ R3) = 2) ∧
      (let F₀ := (arrRealizable planes R_box).filter (fun σ =>
         @decide (arrRank planes σ = 0 ∧ arrBary planes R_box σ ∈ annTriSet Δ)
           (Classical.propDecidable _))
       let F₁ := (arrRealizable planes R_box).filter (fun σ =>
         @decide (arrRank planes σ = 1 ∧ arrBary planes R_box σ ∈ annTriSet Δ)
           (Classical.propDecidable _))
       let F₂ := (arrRealizable planes R_box).filter (fun σ =>
         @decide (arrRank planes σ = 2 ∧ arrBary planes R_box σ ∈ annTriSet Δ)
           (Classical.propDecidable _))
       let bdryΔ := segment ℝ Δ.1 Δ.2.1 ∪ segment ℝ Δ.2.1 Δ.2.2 ∪ segment ℝ Δ.2.2 Δ.1
       (∀ σ ∈ arrRealizable planes R_box, arrBary planes R_box σ ∈ annTriSet Δ →
         arrClosedFace planes R_box σ ⊆ annTriSet Δ ∧
         arrRank planes σ ≤ 2 ∧
         (arrBary planes R_box σ ∈ bdryΔ → arrRank planes σ ≤ 1)) ∧
       annTriSet Δ = (⋃ τ₂ ∈ F₂, arrClosedFace planes R_box τ₂) ∧
       (∀ σ ∈ F₀ ∪ F₁, ∃ τ₂ ∈ F₂, arrSignLe σ τ₂) ∧
       (∀ x ∈ ({Δ.1, Δ.2.1, Δ.2.2} : Set R3),
         ∃! ν : ArrSign planes.length, ν ∈ F₀ ∧ arrBary planes R_box ν = x) ∧
       (∀ p q : R3, (p, q) ∈ [(Δ.1, Δ.2.1), (Δ.2.1, Δ.2.2), (Δ.2.2, Δ.1)] →
         let F₀_seg := F₀.filter (fun σ =>
           @decide (arrBary planes R_box σ ∈ openSegment ℝ p q) (Classical.propDecidable _))
         let F₁_seg := F₁.filter (fun σ =>
           @decide (arrBary planes R_box σ ∈ openSegment ℝ p q) (Classical.propDecidable _))
         segment ℝ p q = (⋃ τ₁ ∈ F₁_seg, arrClosedFace planes R_box τ₁) ∧
         F₁_seg.card = F₀_seg.card + 1 ∧
         (∀ τ₀ ∈ F₀, arrBary planes R_box τ₀ ∈ segment ℝ p q →
           ∃ τ₁ ∈ F₁_seg, arrSignLe τ₀ τ₁)) ∧
       ((F₀.card : ℤ) - (F₁.card : ℤ) + (F₂.card : ℤ) = 1)) := by
    clear hRankMono hCrossProps
    let a := Δ.1
    let b := Δ.2.1
    let c := Δ.2.2
    dsimp only at hTriBasis hPlanes ⊢
    generalize he₁_def : -crossR3 (crossR3 (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1)) (Δ.2.1 - Δ.1) = e₁ at hTriBasis hPlanes
    generalize he₂_def : -crossR3 (crossR3 (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1)) (Δ.2.2 - Δ.2.1) = e₂ at hTriBasis hPlanes
    generalize he₃_def : -crossR3 (crossR3 (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1)) (Δ.1 - Δ.2.2) = e₃ at hTriBasis hPlanes
    generalize hn_def : crossR3 (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1) = n at hTriBasis hPlanes ⊢
    clear he₁_def he₂_def he₃_def hn_def
    obtain ⟨hn_pos, hn_ne, he₁_ne, he₂_ne, he₃_ne, hn_e₁, hn_e₂, hn_e₃, he_sum, hDualIff, hSegIff⟩ :=
      hTriBasis
    change 0 < inner ℝ n n at hn_pos
    change e₁ ≠ 0 at he₁_ne
    change e₂ ≠ 0 at he₂_ne
    change e₃ ≠ 0 at he₃_ne
    change inner ℝ n e₁ = 0 at hn_e₁
    change inner ℝ n e₂ = 0 at hn_e₂
    change inner ℝ n e₃ = 0 at hn_e₃
    change e₁ + e₂ + e₃ = 0 at he_sum
    have hFiltDec : ∀ {s : Finset (ArrSign planes.length)} {P : ArrSign planes.length → Prop}
        {x : ArrSign planes.length},
        x ∈ s.filter (fun y => @decide (P y) (Classical.propDecidable _)) ↔ x ∈ s ∧ P x := by
      intros; simp only [Finset.mem_filter, @decide_eq_true_eq]
    have hDecIff : ∀ (P : Prop), @decide P (Classical.propDecidable P) = true ↔ P :=
      fun P => iff_of_eq (@decide_eq_true_eq P (Classical.propDecidable P))
    have hSign0 : ∀ (y : R3) (i : Fin planes.length),
        arrPtSign planes y i = 0 ↔ inner ℝ (planes[i.val]'i.isLt).1 y < (planes[i.val]'i.isLt).2 := by
      intro y i; dsimp [arrPtSign]; split_ifs with h1 h2 <;> simp [h1]
    have hSign1 : ∀ (y : R3) (i : Fin planes.length),
        arrPtSign planes y i = 1 ↔ inner ℝ (planes[i.val]'i.isLt).1 y = (planes[i.val]'i.isLt).2 := by
      intro y i; dsimp [arrPtSign]; split_ifs with h1 h2
      · exact ⟨fun h => by exfalso; revert h; decide, fun heq => by linarith⟩
      · simp [h2]
      · exact ⟨fun h => by exfalso; revert h; decide, fun heq => False.elim (h2 heq)⟩
    have hSign2 : ∀ (y : R3) (i : Fin planes.length),
        arrPtSign planes y i = 2 ↔ (planes[i.val]'i.isLt).2 < inner ℝ (planes[i.val]'i.isLt).1 y := by
      intro y i; dsimp [arrPtSign]; split_ifs with h1 h2
      · exact ⟨fun h => by exfalso; revert h; decide, fun hgt => by linarith⟩
      · exact ⟨fun h => by exfalso; revert h; decide, fun hgt => by linarith⟩
      · refine ⟨fun _ => ?_, fun _ => rfl⟩
        rcases lt_trichotomy (inner ℝ (planes[i.val]'i.isLt).1 y) (planes[i.val]'i.isLt).2 with hlt | heq | hgt
        · exact False.elim (h1 hlt)
        · exact False.elim (h2 heq)
        · exact hgt
    have hPosList : ∀ L : List ℝ, (∀ r ∈ L, 0 < r) → ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ L, δ < r := by
      intro L hpos
      induction L with
      | nil => exact ⟨1, one_pos, by simp⟩
      | cons hd tl ih =>
        obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := ih (fun r hr => hpos r (List.mem_cons_of_mem _ hr))
        refine ⟨min (hd / 2) δ₀, lt_min (by linarith [hpos hd List.mem_cons_self]) hδ₀_pos, ?_⟩
        intro r hr
        rcases List.mem_cons.mp hr with rfl | htl
        · exact lt_of_le_of_lt (min_le_left _ _) (by linarith [hpos r List.mem_cons_self])
        · exact lt_of_le_of_lt (min_le_right _ _) (hδ₀ r htl)
    have hOpenSubClosed : openCube3 R_box ⊆ closedCube3 R_box :=
      fun _ hx i => le_of_lt (hx i)
    have hTriSubClosed : annTriSet Δ ⊆ closedCube3 R_box :=
      hInBox.trans hOpenSubClosed
    have ha_tri : a ∈ annTriSet Δ := subset_convexHull ℝ ({a, b, c} : Set R3) (by simp)
    have hb_tri : b ∈ annTriSet Δ := subset_convexHull ℝ ({a, b, c} : Set R3) (by simp)
    have hc_tri : c ∈ annTriSet Δ := subset_convexHull ℝ ({a, b, c} : Set R3) (by simp)
    have hab : a ≠ b := by
      intro heq; apply hNonCol
      have hset : ({a, b, c} : Set R3) = {a, c} := by ext x; simp [heq]
      change Collinear ℝ ({a, b, c} : Set R3)
      rw [hset]; exact collinear_pair ℝ a c
    have hbc : b ≠ c := by
      intro heq; apply hNonCol
      have hset : ({a, b, c} : Set R3) = {a, b} := by ext x; simp [heq]
      change Collinear ℝ ({a, b, c} : Set R3)
      rw [hset]; exact collinear_pair ℝ a b
    have hca : c ≠ a := by
      intro heq; apply hNonCol
      have hset : ({a, b, c} : Set R3) = {a, b} := by ext x; simp [heq]; tauto
      change Collinear ℝ ({a, b, c} : Set R3)
      rw [hset]; exact collinear_pair ℝ a b
    have hc_not_ab : c ∉ segment ℝ a b := by
      intro hseg; rw [segment_eq_image] at hseg; rcases hseg with ⟨t, _, hct⟩
      apply hNonCol
      change Collinear ℝ ({a, b, c} : Set R3)
      rw [collinear_iff_of_mem (Set.mem_insert a _)]
      refine ⟨b - a, ?_⟩
      rintro p (rfl | rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · refine ⟨t, ?_⟩; dsimp only at hct; rw [← hct, vadd_eq_add]; module
    have ha_not_bc : a ∉ segment ℝ b c := by
      intro hseg; rw [segment_eq_image] at hseg; rcases hseg with ⟨t, _, hat⟩
      apply hNonCol
      change Collinear ℝ ({a, b, c} : Set R3)
      rw [collinear_iff_of_mem (Set.mem_insert_of_mem a (Set.mem_insert b _))]
      refine ⟨c - b, ?_⟩
      rintro p (rfl | rfl | rfl)
      · refine ⟨t, ?_⟩; dsimp only at hat; rw [← hat, vadd_eq_add]; module
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
    have hb_not_ca : b ∉ segment ℝ c a := by
      intro hseg; rw [segment_eq_image] at hseg; rcases hseg with ⟨t, _, hbt⟩
      apply hNonCol
      change Collinear ℝ ({a, b, c} : Set R3)
      rw [collinear_iff_of_mem (Set.mem_insert_of_mem a (Set.mem_insert_of_mem b (Set.mem_singleton c)))]
      refine ⟨a - c, ?_⟩
      rintro p (rfl | rfl | rfl)
      · exact ⟨1, by simp⟩
      · refine ⟨t, ?_⟩; dsimp only at hbt; rw [← hbt, vadd_eq_add]; module
      · exact ⟨0, by simp⟩
    have hn_b : inner ℝ n b = inner ℝ n a := ((hDualIff b).2.mp hb_tri).1
    have hn_c : inner ℝ n c = inner ℝ n a := ((hDualIff c).2.mp hc_tri).1
    have hn_ba : inner ℝ n (b - a) = 0 := by rw [inner_sub_right, hn_b, sub_self]
    have hn_ca : inner ℝ n (c - a) = 0 := by rw [inner_sub_right, hn_c, sub_self]
    have hn_cb : inner ℝ n (c - b) = 0 := by rw [inner_sub_right, hn_c, hn_b, sub_self]
    have hn_ac : inner ℝ n (a - c) = 0 := by rw [inner_sub_right, hn_c, sub_self]
    have he₁_b : inner ℝ e₁ b = inner ℝ e₁ a := (hSegIff b hb_tri).1.mp (right_mem_segment ℝ a b)
    have he₂_c : inner ℝ e₂ c = inner ℝ e₂ b := (hSegIff c hc_tri).2.1.mp (right_mem_segment ℝ b c)
    have he₃_a : inner ℝ e₃ a = inner ℝ e₃ c := (hSegIff a ha_tri).2.2.mp (right_mem_segment ℝ c a)
    have he₁_ba : inner ℝ e₁ (b - a) = 0 := by rw [inner_sub_right, he₁_b, sub_self]
    have he₂_cb : inner ℝ e₂ (c - b) = 0 := by rw [inner_sub_right, he₂_c, sub_self]
    have he₃_ac : inner ℝ e₃ (a - c) = 0 := by rw [inner_sub_right, he₃_a, sub_self]
    have he₃_ca : inner ℝ e₃ (c - a) = 0 := by rw [inner_sub_right, he₃_a, sub_self]
    have he₁_c_lt : inner ℝ e₁ c < inner ℝ e₁ a :=
      lt_of_le_of_ne ((hDualIff c).2.mp hc_tri).2.1 (fun heq => hc_not_ab ((hSegIff c hc_tri).1.mpr heq))
    have he₂_a_lt : inner ℝ e₂ a < inner ℝ e₂ b :=
      lt_of_le_of_ne ((hDualIff a).2.mp ha_tri).2.2.1 (fun heq => ha_not_bc ((hSegIff a ha_tri).2.1.mpr heq))
    have he₃_b_lt : inner ℝ e₃ b < inner ℝ e₃ c :=
      lt_of_le_of_ne ((hDualIff b).2.mp hb_tri).2.2.2 (fun heq => hb_not_ca ((hSegIff b hb_tri).2.2.mpr heq))
    have hVecExp : ∀ v : R3,
        v = (-inner ℝ e₃ v / inner ℝ n n) • (b - a) +
            (-inner ℝ e₁ v / inner ℝ n n) • (c - a) +
            (inner ℝ n v / inner ℝ n n) • n := by
      intro v
      have hexp := (hDualIff (a + v)).1
      have hsub : (a + v) - Δ.1 = v := add_sub_cancel_left Δ.1 v
      dsimp only [a, b, c]
      simpa only [hsub] using hexp
    have he₃_ba : inner ℝ e₃ (b - a) = -inner ℝ n n := by
      have h := hVecExp (b - a)
      simp only [he₁_ba, hn_ba, neg_zero, zero_div, zero_smul, add_zero, zero_add] at h
      have hsmul : (1 + inner ℝ e₃ (b - a) / inner ℝ n n) • (b - a) = 0 := by
        calc (1 + inner ℝ e₃ (b - a) / inner ℝ n n) • (b - a)
            = (b - a) - (-inner ℝ e₃ (b - a) / inner ℝ n n) • (b - a) := by
              rw [add_smul, one_smul]; ring_nf; module
          _ = 0 := sub_eq_zero.mpr h
      have hsc : 1 + inner ℝ e₃ (b - a) / inner ℝ n n = 0 :=
        (smul_eq_zero.mp hsmul).resolve_right (sub_ne_zero.mpr hab.symm)
      have hmul := congrArg (· * inner ℝ n n) hsc
      rw [add_mul, one_mul, zero_mul, div_mul_cancel₀ _ (ne_of_gt hn_pos)] at hmul
      linarith
    have he₁_ca : inner ℝ e₁ (c - a) = -inner ℝ n n := by
      have h := hVecExp (c - a)
      simp only [he₃_ca, hn_ca, neg_zero, zero_div, zero_smul, zero_add, add_zero] at h
      have hsmul : (1 + inner ℝ e₁ (c - a) / inner ℝ n n) • (c - a) = 0 := by
        calc (1 + inner ℝ e₁ (c - a) / inner ℝ n n) • (c - a)
            = (c - a) - (-inner ℝ e₁ (c - a) / inner ℝ n n) • (c - a) := by
              rw [add_smul, one_smul]; ring_nf; module
          _ = 0 := sub_eq_zero.mpr h
      have hsc : 1 + inner ℝ e₁ (c - a) / inner ℝ n n = 0 :=
        (smul_eq_zero.mp hsmul).resolve_right (sub_ne_zero.mpr hca)
      have hmul := congrArg (· * inner ℝ n n) hsc
      rw [add_mul, one_mul, zero_mul, div_mul_cancel₀ _ (ne_of_gt hn_pos)] at hmul
      linarith
    let V_Δ : Submodule ℝ R3 := {
      carrier := {v : R3 | inner ℝ n v = 0}
      add_mem' := fun {x y} hx hy => by rw [Set.mem_setOf_eq, inner_add_right, hx, hy, add_zero]
      zero_mem' := by rw [Set.mem_setOf_eq, inner_zero_right]
      smul_mem' := fun r {x} hx => by rw [Set.mem_setOf_eq, inner_smul_right, hx, mul_zero]
    }
    have hFinrank_VΔ : Module.finrank ℝ ↥V_Δ = 2 := by
      let ev : (ℝ × ℝ) ≃ₗ[ℝ] ↥V_Δ := {
        toFun := fun p => ⟨p.1 • (b - a) + p.2 • (c - a), by
          change inner ℝ n (p.1 • (b - a) + p.2 • (c - a)) = 0
          rw [inner_add_right, inner_smul_right, inner_smul_right, hn_ba, hn_ca]
          ring⟩
        map_add' := fun p q => by ext1; simp [add_smul]; abel
        map_smul' := fun r p => by ext1; simp [smul_add, mul_smul]
        invFun := fun v => (-inner ℝ e₃ v.1 / inner ℝ n n, -inner ℝ e₁ v.1 / inner ℝ n n)
        left_inv := fun ⟨α, β⟩ => by
          ext <;> dsimp only
          · rw [inner_add_right, inner_smul_right, inner_smul_right, he₃_ba, he₃_ca]
            field_simp [ne_of_gt hn_pos]; ring
          · rw [inner_add_right, inner_smul_right, inner_smul_right, he₁_ba, he₁_ca]
            field_simp [ne_of_gt hn_pos]; ring
        right_inv := fun ⟨v, hv⟩ => by
          ext1; dsimp only
          have hexp := hVecExp v
          have hv0 : inner ℝ n v = 0 := hv
          rw [hv0, zero_div, zero_smul, add_zero] at hexp
          exact hexp.symm
      }
      rw [← ev.finrank_eq, Module.finrank_prod, Module.finrank_self]
    have hSideSubmod : ∀ (p q e_s : R3),
        p ≠ q → inner ℝ n (q - p) = 0 → inner ℝ e_s (q - p) = 0 →
        inner ℝ n e_s = 0 → e_s ≠ 0 →
        let W_s : Submodule ℝ R3 := {
          carrier := {v : R3 | inner ℝ n v = 0 ∧ inner ℝ e_s v = 0}
          add_mem' := fun {x y} hx hy =>
            ⟨by rw [inner_add_right, hx.1, hy.1, add_zero],
             by rw [inner_add_right, hx.2, hy.2, add_zero]⟩
          zero_mem' := ⟨inner_zero_right _, inner_zero_right _⟩
          smul_mem' := fun r {x} hx =>
            ⟨by rw [inner_smul_right, hx.1, mul_zero],
             by rw [inner_smul_right, hx.2, mul_zero]⟩
        }
        W_s = ℝ ∙ (q - p) ∧ Module.finrank ℝ ↥W_s = 1 := by
      intro p q e_s hpq hn_qp hes_qp hn_es hes_ne
      intro W_s
      let ψ : ↥V_Δ →ₗ[ℝ] ℝ := {
        toFun := fun x => inner ℝ e_s x.1
        map_add' := fun x y => by simp [inner_add_right]
        map_smul' := fun r x => by simp [inner_smul_right]
      }
      have hes_pos : 0 < inner ℝ e_s e_s :=
        lt_of_le_of_ne real_inner_self_nonneg (fun h => hes_ne (inner_self_eq_zero.mp h.symm))
      have hψ_range : ψ.range = ⊤ := by
        ext r
        simp only [Submodule.mem_top, iff_true, LinearMap.mem_range]
        refine ⟨(r / inner ℝ e_s e_s) • ⟨e_s, hn_es⟩, ?_⟩
        simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, SetLike.val_smul, inner_smul_right]
        exact div_mul_cancel₀ r (ne_of_gt hes_pos)
      have hψ_rk : Module.finrank ℝ ↥ψ.range = 1 := by
        rw [hψ_range, finrank_top, Module.finrank_self]
      have h_rn : Module.finrank ℝ ↥ψ.range + Module.finrank ℝ ↥ψ.ker = Module.finrank ℝ ↥V_Δ :=
        LinearMap.finrank_range_add_finrank_ker ψ
      have hker_rk : Module.finrank ℝ ↥ψ.ker = 1 := by omega
      have hMap_eq : Submodule.map V_Δ.subtype ψ.ker = W_s := by
        ext v
        simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype,
          W_s, V_Δ, Submodule.mem_mk, Set.mem_setOf_eq, ψ, LinearMap.coe_mk, AddHom.coe_mk]
        constructor
        · rintro ⟨⟨x, hx⟩, hx0, rfl⟩; exact ⟨hx, hx0⟩
        · rintro ⟨hvn, hves⟩; exact ⟨⟨v, hvn⟩, hves, rfl⟩
      have hWs_rk : Module.finrank ℝ ↥W_s = 1 := by
        rw [← hMap_eq, ← hker_rk]
        exact (Submodule.equivMapOfInjective V_Δ.subtype (Submodule.subtype_injective V_Δ) ψ.ker).finrank_eq.symm
      have hSpan_le : (ℝ ∙ (q - p)) ≤ W_s := by
        rw [Submodule.span_singleton_le_iff_mem]
        exact ⟨hn_qp, hes_qp⟩
      have hSpan_rk : Module.finrank ℝ ↥(ℝ ∙ (q - p)) = 1 :=
        finrank_span_singleton (sub_ne_zero.mpr hpq.symm)
      have hEq_span : (ℝ ∙ (q - p)) = W_s :=
        Submodule.eq_of_le_of_finrank_eq hSpan_le (hSpan_rk.trans hWs_rk.symm)
      exact ⟨hEq_span.symm, hWs_rk⟩
    obtain ⟨in_idx, hin_lt, hin_eq⟩ := List.mem_iff_getElem.mp hPlanes.1
    obtain ⟨i1_idx, hi1_lt, hi1_eq⟩ := List.mem_iff_getElem.mp hPlanes.2.1
    obtain ⟨i2_idx, hi2_lt, hi2_eq⟩ := List.mem_iff_getElem.mp hPlanes.2.2.1
    obtain ⟨i3_idx, hi3_lt, hi3_eq⟩ := List.mem_iff_getElem.mp hPlanes.2.2.2
    let i_n : Fin planes.length := ⟨in_idx, hin_lt⟩
    let i_1 : Fin planes.length := ⟨i1_idx, hi1_lt⟩
    let i_2 : Fin planes.length := ⟨i2_idx, hi2_lt⟩
    let i_3 : Fin planes.length := ⟨i3_idx, hi3_lt⟩
    have hpi_n : planes[i_n.val]'i_n.isLt = (n, inner ℝ n a) := hin_eq
    have hpi_1 : planes[i_1.val]'i_1.isLt = (e₁, inner ℝ e₁ a) := hi1_eq
    have hpi_2 : planes[i_2.val]'i_2.isLt = (e₂, inner ℝ e₂ b) := hi2_eq
    have hpi_3 : planes[i_3.val]'i_3.isLt = (e₃, inner ℝ e₃ c) := hi3_eq
    have hTriOfSameSign : ∀ {y z : R3}, y ∈ annTriSet Δ →
        arrPtSign planes z = arrPtSign planes y → z ∈ annTriSet Δ := by
      intro y z hy hEq
      obtain ⟨hny, he1y, he2y, he3y⟩ := (hDualIff y).2.mp hy
      have hsn : arrPtSign planes z i_n = 1 := by
        rw [congrFun hEq i_n]
        exact (hSign1 y i_n).mpr (by simpa [hpi_n] using hny)
      have hs1 : arrPtSign planes z i_1 ≠ 2 := by
        rw [congrFun hEq i_1]; intro h2
        have hgt := (hSign2 y i_1).mp h2; rw [hpi_1] at hgt; linarith
      have hs2 : arrPtSign planes z i_2 ≠ 2 := by
        rw [congrFun hEq i_2]; intro h2
        have hgt := (hSign2 y i_2).mp h2; rw [hpi_2] at hgt; linarith
      have hs3 : arrPtSign planes z i_3 ≠ 2 := by
        rw [congrFun hEq i_3]; intro h2
        have hgt := (hSign2 y i_3).mp h2; rw [hpi_3] at hgt; linarith
      refine (hDualIff z).2.mpr ⟨?_, ?_, ?_, ?_⟩
      · have := (hSign1 z i_n).mp hsn; rwa [hpi_n] at this
      · by_contra hgt; push_neg at hgt
        exact hs1 ((hSign2 z i_1).mpr (by rw [hpi_1]; exact hgt))
      · by_contra hgt; push_neg at hgt
        exact hs2 ((hSign2 z i_2).mpr (by rw [hpi_2]; exact hgt))
      · by_contra hgt; push_neg at hgt
        exact hs3 ((hSign2 z i_3).mpr (by rw [hpi_3]; exact hgt))
    let bdryΔ := segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c a
    have hSegSubTri : ∀ p ∈ annTriSet Δ, ∀ q ∈ annTriSet Δ, segment ℝ p q ⊆ annTriSet Δ := by
      intro p hp q hq z hz
      rw [segment_eq_image] at hz
      rcases hz with ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact (convex_convexHull ℝ ({a, b, c} : Set R3)) hp hq (by linarith) ht0 (by ring)
    have hC1 : ∀ σ ∈ arrRealizable planes R_box, arrBary planes R_box σ ∈ annTriSet Δ →
        arrClosedFace planes R_box σ ⊆ annTriSet Δ ∧
        arrRank planes σ ≤ 2 ∧
        (arrBary planes R_box σ ∈ bdryΔ → arrRank planes σ ≤ 1) := by
      intro σ hσ hb_tri'
      let z := arrBary planes R_box σ
      have hz_rel : z ∈ arrRelInt planes R_box σ := hBaryRel σ hσ
      obtain ⟨hnz, he1z, he2z, he3z⟩ := (hDualIff z).2.mp hb_tri'
      have hσ_n : σ i_n = 1 := by
        rw [← hz_rel.2]; exact (hSign1 z i_n).mpr (by simpa [hpi_n] using hnz)
      have hσ_1 : σ i_1 ≠ 2 := by
        rw [← hz_rel.2]; intro h2
        have hgt := (hSign2 z i_1).mp h2; rw [hpi_1] at hgt; linarith
      have hσ_2 : σ i_2 ≠ 2 := by
        rw [← hz_rel.2]; intro h2
        have hgt := (hSign2 z i_2).mp h2; rw [hpi_2] at hgt; linarith
      have hσ_3 : σ i_3 ≠ 2 := by
        rw [← hz_rel.2]; intro h2
        have hgt := (hSign2 z i_3).mp h2; rw [hpi_3] at hgt; linarith
      have hFaceSub : arrClosedFace planes R_box σ ⊆ annTriSet Δ := by
        intro x hx
        have hxn := hx.2 i_n
        have hx1 := hx.2 i_1
        have hx2 := hx.2 i_2
        have hx3 := hx.2 i_3
        rw [hpi_n] at hxn; rw [hpi_1] at hx1; rw [hpi_2] at hx2; rw [hpi_3] at hx3
        refine (hDualIff x).2.mpr ⟨?_, hx1.1 hσ_1, hx2.1 hσ_2, hx3.1 hσ_3⟩
        exact le_antisymm (hxn.1 (by rw [hσ_n]; decide)) (hxn.2 (by rw [hσ_n]; decide))
      have hDirLeVΔ : arrDirSubmod planes σ ≤ V_Δ := by
        intro v hv
        have hvn := hv i_n hσ_n
        rwa [hpi_n] at hvn
      have hRkLe2 : arrRank planes σ ≤ 2 := by
        dsimp [arrRank]
        rw [← hFinrank_VΔ]
        exact Submodule.finrank_mono hDirLeVΔ
      refine ⟨hFaceSub, hRkLe2, ?_⟩
      intro hz_bdry
      rcases hz_bdry with (hz_ab | hz_bc) | hz_ca
      · obtain ⟨_, hW_rk⟩ := hSideSubmod a b e₁ hab hn_ba he₁_ba hn_e₁ he₁_ne
        have hσ1_eq : σ i_1 = 1 := by
          rw [← hz_rel.2]
          exact (hSign1 z i_1).mpr (by rw [hpi_1]; exact (hSegIff z hb_tri').1.mp hz_ab)
        dsimp [arrRank]; rw [← hW_rk]
        refine Submodule.finrank_mono (fun v hv => ⟨hDirLeVΔ hv, ?_⟩)
        have hv1 := hv i_1 hσ1_eq; rwa [hpi_1] at hv1
      · obtain ⟨_, hW_rk⟩ := hSideSubmod b c e₂ hbc hn_cb he₂_cb hn_e₂ he₂_ne
        have hσ2_eq : σ i_2 = 1 := by
          rw [← hz_rel.2]
          exact (hSign1 z i_2).mpr (by rw [hpi_2]; exact (hSegIff z hb_tri').2.1.mp hz_bc)
        dsimp [arrRank]; rw [← hW_rk]
        refine Submodule.finrank_mono (fun v hv => ⟨hDirLeVΔ hv, ?_⟩)
        have hv2 := hv i_2 hσ2_eq; rwa [hpi_2] at hv2
      · obtain ⟨_, hW_rk⟩ := hSideSubmod c a e₃ hca hn_ac he₃_ac hn_e₃ he₃_ne
        have hσ3_eq : σ i_3 = 1 := by
          rw [← hz_rel.2]
          exact (hSign1 z i_3).mpr (by rw [hpi_3]; exact (hSegIff z hb_tri').2.2.mp hz_ca)
        dsimp [arrRank]; rw [← hW_rk]
        refine Submodule.finrank_mono (fun v hv => ⟨hDirLeVΔ hv, ?_⟩)
        have hv3 := hv i_3 hσ3_eq; rwa [hpi_3] at hv3
    let F₀ := (arrRealizable planes R_box).filter (fun σ =>
      @decide (arrRank planes σ = 0 ∧ arrBary planes R_box σ ∈ annTriSet Δ)
        (Classical.propDecidable _))
    let F₁ := (arrRealizable planes R_box).filter (fun σ =>
      @decide (arrRank planes σ = 1 ∧ arrBary planes R_box σ ∈ annTriSet Δ)
        (Classical.propDecidable _))
    let F₂ := (arrRealizable planes R_box).filter (fun σ =>
      @decide (arrRank planes σ = 2 ∧ arrBary planes R_box σ ∈ annTriSet Δ)
        (Classical.propDecidable _))
    have hCornerRk0 : ∀ x ∈ ({a, b, c} : Set R3),
        arrPtSign planes x ∈ F₀ ∧ arrBary planes R_box (arrPtSign planes x) = x := by
      intro x hx
      have hx_tri : x ∈ annTriSet Δ := subset_convexHull ℝ ({a, b, c} : Set R3) hx
      have hx_cl : x ∈ closedCube3 R_box := hTriSubClosed hx_tri
      obtain ⟨hν_real, hx_rel⟩ := hPtSign x hx_cl
      let ν := arrPtSign planes x
      have hν_n : ν i_n = 1 := (hSign1 x i_n).mpr (by simpa [hpi_n] using ((hDualIff x).2.mp hx_tri).1)
      have hSubBot : arrDirSubmod planes ν = ⊥ := by
        ext v
        simp only [Submodule.mem_bot]
        constructor
        · intro hv
          have hvn : inner ℝ n v = 0 := by have := hv i_n hν_n; rwa [hpi_n] at this
          have hve13 : inner ℝ e₁ v = 0 ∧ inner ℝ e₃ v = 0 := by
            rcases hx with rfl | rfl | rfl
            · have h1 : ν i_1 = 1 := (hSign1 a i_1).mpr (by simp [hpi_1])
              have h3 : ν i_3 = 1 := (hSign1 a i_3).mpr (by simpa [hpi_3] using he₃_a)
              exact ⟨by simpa [hpi_1] using hv i_1 h1, by simpa [hpi_3] using hv i_3 h3⟩
            · have h1 : ν i_1 = 1 := (hSign1 b i_1).mpr (by simpa [hpi_1] using he₁_b)
              have h2 : ν i_2 = 1 := (hSign1 b i_2).mpr (by simp [hpi_2])
              have hv1 : inner ℝ e₁ v = 0 := by simpa [hpi_1] using hv i_1 h1
              have hv2 : inner ℝ e₂ v = 0 := by simpa [hpi_2] using hv i_2 h2
              have hvsum : inner ℝ (e₁ + e₂ + e₃) v = 0 := by rw [he_sum, inner_zero_left]
              rw [inner_add_left, inner_add_left, hv1, hv2] at hvsum
              exact ⟨hv1, by linarith⟩
            · have h2 : ν i_2 = 1 := (hSign1 c i_2).mpr (by simpa [hpi_2] using he₂_c)
              have h3 : ν i_3 = 1 := (hSign1 c i_3).mpr (by simp [hpi_3])
              have hv2 : inner ℝ e₂ v = 0 := by simpa [hpi_2] using hv i_2 h2
              have hv3 : inner ℝ e₃ v = 0 := by simpa [hpi_3] using hv i_3 h3
              have hvsum : inner ℝ (e₁ + e₂ + e₃) v = 0 := by rw [he_sum, inner_zero_left]
              rw [inner_add_left, inner_add_left, hv2, hv3] at hvsum
              exact ⟨by linarith, hv3⟩
          have hexp := hVecExp v
          simp only [hve13.1, hve13.2, hvn, neg_zero, zero_div, zero_smul, add_zero, zero_add] at hexp
          exact hexp
        · rintro rfl; exact (arrDirSubmod planes ν).zero_mem
      have hν_rk0 : arrRank planes ν = 0 := by dsimp [arrRank]; rw [hSubBot, finrank_bot]
      have hb_eq : arrBary planes R_box ν = x := by
        have hrel_sing := (hRank0 ν hν_real hν_rk0).1
        rw [hrel_sing] at hx_rel
        exact (Set.mem_singleton_iff.mp hx_rel).symm
      refine ⟨hFiltDec.mpr ⟨hν_real, hν_rk0, by rwa [hb_eq]⟩, hb_eq⟩
    have hC4 : ∀ x ∈ ({a, b, c} : Set R3),
        ∃! ν : ArrSign planes.length, ν ∈ F₀ ∧ arrBary planes R_box ν = x := by
      intro x hx
      obtain ⟨hν_in, hν_bary⟩ := hCornerRk0 x hx
      refine ⟨arrPtSign planes x, ⟨hν_in, hν_bary⟩, ?_⟩
      rintro ν' ⟨hν'_F0, hν'_bary⟩
      have hν'_real : ν' ∈ arrRealizable planes R_box := (Finset.mem_filter.mp hν'_F0).1
      have hrel' := hBaryRel ν' hν'_real
      rw [hν'_bary] at hrel'
      exact hrel'.2.symm
    let T_open : Set R3 := {y : R3 |
      inner ℝ n y = inner ℝ n a ∧
      inner ℝ e₁ y < inner ℝ e₁ a ∧
      inner ℝ e₂ y < inner ℝ e₂ b ∧
      inner ℝ e₃ y < inner ℝ e₃ c}
    have hTopen_iff : ∀ y : R3, y ∈ T_open ↔ y ∈ annTriSet Δ ∧ y ∉ bdryΔ := by
      intro y
      constructor
      · rintro ⟨hny, he1, he2, he3⟩
        have hy_tri : y ∈ annTriSet Δ :=
          (hDualIff y).2.mpr ⟨hny, le_of_lt he1, le_of_lt he2, le_of_lt he3⟩
        refine ⟨hy_tri, ?_⟩
        rintro ((hab' | hbc') | hca')
        · linarith [(hSegIff y hy_tri).1.mp hab']
        · linarith [(hSegIff y hy_tri).2.1.mp hbc']
        · linarith [(hSegIff y hy_tri).2.2.mp hca']
      · rintro ⟨hy_tri, hy_nb⟩
        obtain ⟨hny, he1, he2, he3⟩ := (hDualIff y).2.mp hy_tri
        refine ⟨hny, ?_, ?_, ?_⟩
        · exact lt_of_le_of_ne he1 (fun h => hy_nb (Or.inl (Or.inl ((hSegIff y hy_tri).1.mpr h))))
        · exact lt_of_le_of_ne he2 (fun h => hy_nb (Or.inl (Or.inr ((hSegIff y hy_tri).2.1.mpr h))))
        · exact lt_of_le_of_ne he3 (fun h => hy_nb (Or.inr ((hSegIff y hy_tri).2.2.mpr h)))
    let m_Δ : R3 := (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c
    have hmΔ_open : m_Δ ∈ T_open := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp [m_Δ]
        rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
            hn_b, hn_c]; ring
      · dsimp [m_Δ]
        rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
            he₁_b]; linarith
      · dsimp [m_Δ]
        rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
            he₂_c]; linarith
      · dsimp [m_Δ]
        rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
            he₃_a]; linarith
    have hC3 : ∀ σ ∈ F₀ ∪ F₁, ∃ τ₂ ∈ F₂, arrSignLe σ τ₂ := by
      intro σ hσ_mem
      have hσ_real_tri : σ ∈ arrRealizable planes R_box ∧ arrBary planes R_box σ ∈ annTriSet Δ := by
        rcases Finset.mem_union.mp hσ_mem with h0 | h1
        · obtain ⟨hr, _, hbt⟩ := hFiltDec.mp h0; exact ⟨hr, hbt⟩
        · obtain ⟨hr, _, hbt⟩ := hFiltDec.mp h1; exact ⟨hr, hbt⟩
      rcases hσ_real_tri with ⟨hσ_real, hz_tri⟩
      obtain ⟨z, hz_eq⟩ : ∃ z : R3, arrBary planes R_box σ = z := ⟨_, rfl⟩
      have hz_rel : z ∈ arrRelInt planes R_box σ := hz_eq ▸ hBaryRel σ hσ_real
      rw [hz_eq] at hz_tri
      clear hz_eq
      obtain ⟨ε₀, hε₀_pos, hε₀_le, _⟩ := hLocalBall σ hσ_real z hz_rel
      have hz₁_ex : ∃ z₁ : R3, z₁ ∈ T_open ∧ ‖z₁ - z‖ < ε₀ / 2 := by
        let t₀ : ℝ := min (1 / 2) (ε₀ / (4 * (‖m_Δ - z‖ + 1)))
        have ht₀_pos : 0 < t₀ := lt_min (by norm_num) (div_pos hε₀_pos (by linarith [norm_nonneg (m_Δ - z)]))
        have ht₀_le : t₀ ≤ 1 / 2 := min_le_left _ _
        let z₁ : R3 := (1 - t₀) • z + t₀ • m_Δ
        refine ⟨z₁, ?_, ?_⟩
        · obtain ⟨hnz, he1z, he2z, he3z⟩ := (hDualIff z).2.mp hz_tri
          obtain ⟨hnm, he1m, he2m, he3m⟩ := hmΔ_open
          refine ⟨?_, ?_, ?_, ?_⟩
          · dsimp [z₁]; rw [inner_add_right, inner_smul_right, inner_smul_right, hnz, hnm]; ring
          · dsimp [z₁]; rw [inner_add_right, inner_smul_right, inner_smul_right]; nlinarith
          · dsimp [z₁]; rw [inner_add_right, inner_smul_right, inner_smul_right]; nlinarith
          · dsimp [z₁]; rw [inner_add_right, inner_smul_right, inner_smul_right]; nlinarith
        · have hdiff : z₁ - z = t₀ • (m_Δ - z) := by dsimp [z₁]; module
          rw [hdiff, norm_smul, Real.norm_of_nonneg (le_of_lt ht₀_pos)]
          have ht_bound : t₀ ≤ ε₀ / (4 * (‖m_Δ - z‖ + 1)) := min_le_right _ _
          have hden : 0 < 4 * (‖m_Δ - z‖ + 1) := by linarith [norm_nonneg (m_Δ - z)]
          have hmul : t₀ * (4 * (‖m_Δ - z‖ + 1)) ≤ ε₀ := (le_div_iff₀ hden).mp ht_bound
          nlinarith [norm_nonneg (m_Δ - z)]
      obtain ⟨z₁, hz₁_open, hz₁_dist⟩ := hz₁_ex
      have hu₀_ex : ∃ u₀ : R3, inner ℝ n u₀ = 0 ∧
          (∀ i : Fin planes.length,
            inner ℝ (planes[i.val]'i.isLt).1 u₀ = 0 →
            inner ℝ (planes[i.val]'i.isLt).1 (b - a) = 0 ∧
            inner ℝ (planes[i.val]'i.isLt).1 (c - a) = 0) := by
        let termM (i : Fin planes.length) : ℝ :=
          let w := (planes[i.val]'i.isLt).1
          if inner ℝ w (c - a) = 0 then 0 else |inner ℝ w (b - a)| / |inner ℝ w (c - a)|
        let M : ℝ := 1 + ∑ i : Fin planes.length, termM i
        let u₀ : R3 := (b - a) + M • (c - a)
        refine ⟨u₀, ?_, ?_⟩
        · dsimp [u₀]; rw [inner_add_right, inner_smul_right, hn_ba, hn_ca]; ring
        · intro i h0
          let w := (planes[i.val]'i.isLt).1
          have hexp : inner ℝ w u₀ = inner ℝ w (b - a) + M * inner ℝ w (c - a) := by
            dsimp [u₀, w]; rw [inner_add_right, inner_smul_right]
          change inner ℝ w u₀ = 0 at h0
          rw [hexp] at h0
          by_cases hB : inner ℝ w (c - a) = 0
          · rw [hB, mul_zero, add_zero] at h0
            exact ⟨h0, hB⟩
          · exfalso
            have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin planes.length)), 0 ≤ termM j := by
              intro j _
              dsimp [termM]; split_ifs
              · exact le_rfl
              · exact div_nonneg (abs_nonneg _) (abs_nonneg _)
            have hsingle : termM i ≤ ∑ j : Fin planes.length, termM j :=
              Finset.single_le_sum hnonneg (Finset.mem_univ i)
            have hterm_eq : termM i = |inner ℝ w (b - a)| / |inner ℝ w (c - a)| := by
              dsimp [termM, w]; rw [if_neg hB]
            have hM_gt : |inner ℝ w (b - a)| / |inner ℝ w (c - a)| < M := by
              dsimp [M]; linarith
            have habsB_pos : 0 < |inner ℝ w (c - a)| := abs_pos.mpr hB
            have hmul_gt : |inner ℝ w (b - a)| < M * |inner ℝ w (c - a)| :=
              (div_lt_iff₀ habsB_pos).mp hM_gt
            have hM_pos : 0 < M := lt_of_le_of_lt (div_nonneg (abs_nonneg _) (le_of_lt habsB_pos)) hM_gt
            have habs_eq : |M * inner ℝ w (c - a)| = |inner ℝ w (b - a)| := by
              have hneg : M * inner ℝ w (c - a) = -inner ℝ w (b - a) := by linarith
              rw [hneg, abs_neg]
            rw [abs_mul, abs_of_pos hM_pos] at habs_eq
            linarith
      obtain ⟨u₀, hu₀_n, hu₀_nonpar⟩ := hu₀_ex
      let g1 := inner ℝ e₁ a - inner ℝ e₁ z₁
      let g2 := inner ℝ e₂ b - inner ℝ e₂ z₁
      let g3 := inner ℝ e₃ c - inner ℝ e₃ z₁
      let rBall := (ε₀ / 2) / (‖u₀‖ + 1)
      let r1 := g1 / (2 * (‖e₁‖ * ‖u₀‖ + 1))
      let r2 := g2 / (2 * (‖e₂‖ * ‖u₀‖ + 1))
      let r3 := g3 / (2 * (‖e₃‖ * ‖u₀‖ + 1))
      let rPlane (i : Fin planes.length) : Option ℝ :=
        let p_i := planes[i.val]'i.isLt
        let Ci := inner ℝ p_i.1 z₁ - p_i.2
        let Di := inner ℝ p_i.1 u₀
        if @decide (Ci ≠ 0 ∧ Di ≠ 0) (Classical.propDecidable _) then
          some (|Ci| / (2 * |Di|))
        else none
      let radii : List ℝ := rBall :: r1 :: r2 :: r3 :: (List.finRange planes.length).filterMap rPlane
      have hRadiiPos : ∀ r ∈ radii, 0 < r := by
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr1
        · exact div_pos (by linarith) (by linarith [norm_nonneg u₀])
        · rcases List.mem_cons.mp hr1 with rfl | hr2
          · exact div_pos (by dsimp [g1]; linarith [hz₁_open.2.1])
              (by nlinarith [norm_nonneg e₁, norm_nonneg u₀])
          · rcases List.mem_cons.mp hr2 with rfl | hr3
            · exact div_pos (by dsimp [g2]; linarith [hz₁_open.2.2.1])
                (by nlinarith [norm_nonneg e₂, norm_nonneg u₀])
            · rcases List.mem_cons.mp hr3 with rfl | hfm
              · exact div_pos (by dsimp [g3]; linarith [hz₁_open.2.2.2])
                  (by nlinarith [norm_nonneg e₃, norm_nonneg u₀])
              · rcases List.mem_filterMap.mp hfm with ⟨i, _, hi_eq⟩
                dsimp [rPlane] at hi_eq
                split_ifs at hi_eq with hcd
                have hcd' := (hDecIff _).mp hcd
                rw [← Option.some.inj hi_eq]
                exact div_pos (abs_pos.mpr hcd'.1) (mul_pos two_pos (abs_pos.mpr hcd'.2))
      obtain ⟨s_star, hs_pos, hs_lt⟩ := hPosList radii hRadiiPos
      let y_star : R3 := z₁ + s_star • u₀
      have hy_open : y_star ∈ T_open := by
        have hs1 : s_star < r1 := hs_lt r1 (by simp [radii])
        have hs2 : s_star < r2 := hs_lt r2 (by simp [radii])
        have hs3 : s_star < r3 := hs_lt r3 (by simp [radii])
        have hb_k : ∀ (e_k : R3) (gk : ℝ),
            s_star < gk / (2 * (‖e_k‖ * ‖u₀‖ + 1)) →
            inner ℝ e_k (s_star • u₀) < gk := by
          intro e_k gk hsk
          have hden : 0 < 2 * (‖e_k‖ * ‖u₀‖ + 1) := by nlinarith [norm_nonneg e_k, norm_nonneg u₀]
          have hmul := (lt_div_iff₀ hden).mp hsk
          have hle1 : inner ℝ e_k (s_star • u₀) ≤ |inner ℝ e_k (s_star • u₀)| := le_abs_self _
          have hle2 : |inner ℝ e_k (s_star • u₀)| ≤ ‖e_k‖ * ‖s_star • u₀‖ := abs_real_inner_le_norm _ _
          rw [norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)] at hle2
          have hgk_pos : 0 < gk := lt_of_le_of_lt (by nlinarith [norm_nonneg e_k, norm_nonneg u₀]) hmul
          nlinarith [norm_nonneg e_k, norm_nonneg u₀]
        refine ⟨?_, ?_, ?_, ?_⟩
        · dsimp [y_star]; rw [inner_add_right, inner_smul_right, hz₁_open.1, hu₀_n]; ring
        · dsimp [y_star]; rw [inner_add_right]; linarith [hb_k e₁ g1 hs1]
        · dsimp [y_star]; rw [inner_add_right]; linarith [hb_k e₂ g2 hs2]
        · dsimp [y_star]; rw [inner_add_right]; linarith [hb_k e₃ g3 hs3]
      have hy_tri : y_star ∈ annTriSet Δ := ((hTopen_iff y_star).mp hy_open).1
      have hy_ball : y_star ∈ Metric.ball z ε₀ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : y_star - z = (z₁ - z) + s_star • u₀ := by dsimp [y_star]; abel
        have hs_b : s_star < rBall := hs_lt rBall (by simp [radii])
        have hden : 0 < ‖u₀‖ + 1 := by linarith [norm_nonneg u₀]
        have hmul := (lt_div_iff₀ hden).mp hs_b
        have hsu : ‖s_star • u₀‖ < ε₀ / 2 := by
          rw [norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]; nlinarith [norm_nonneg u₀]
        calc ‖y_star - z‖ ≤ ‖z₁ - z‖ + ‖s_star • u₀‖ := by rw [hsub]; exact norm_add_le _ _
          _ < ε₀ / 2 + ε₀ / 2 := add_lt_add hz₁_dist hsu
          _ = ε₀ := by ring
      let τ₂ := arrPtSign planes y_star
      have hy_cl : y_star ∈ closedCube3 R_box := hTriSubClosed hy_tri
      obtain ⟨hτ₂_real, _⟩ := hPtSign y_star hy_cl
      have hle_στ₂ : arrSignLe σ τ₂ := hε₀_le y_star ⟨hy_ball, hy_cl⟩
      have hb₂_tri : arrBary planes R_box τ₂ ∈ annTriSet Δ :=
        hTriOfSameSign hy_tri (hBaryRel τ₂ hτ₂_real).2
      have hVΔ_le : V_Δ ≤ arrDirSubmod planes τ₂ := by
        intro v hv i hi1
        have heq_y : inner ℝ (planes[i.val]'i.isLt).1 y_star = (planes[i.val]'i.isLt).2 :=
          (hSign1 y_star i).mp hi1
        let p_i := planes[i.val]'i.isLt
        let Ci := inner ℝ p_i.1 z₁ - p_i.2
        let Di := inner ℝ p_i.1 u₀
        have hlin : Ci + s_star * Di = 0 := by
          dsimp [Ci, Di, p_i]; dsimp [y_star] at heq_y
          rw [inner_add_right, inner_smul_right] at heq_y; linarith
        have hDi0 : Di = 0 := by
          by_contra hDi_ne
          by_cases hCi0 : Ci = 0
          · rw [hCi0, zero_add] at hlin
            exact hDi_ne ((mul_eq_zero.mp hlin).resolve_left (ne_of_gt hs_pos))
          · have hmem : |Ci| / (2 * |Di|) ∈ radii := by
              refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_filterMap.mpr ⟨i, List.mem_finRange i, ?_⟩))))
              dsimp [rPlane]
              rw [if_pos ((hDecIff _).mpr ⟨hCi0, hDi_ne⟩)]
            have hs_i := hs_lt _ hmem
            have hden : 0 < 2 * |Di| := mul_pos two_pos (abs_pos.mpr hDi_ne)
            have hmul := (lt_div_iff₀ hden).mp hs_i
            have habs_eq : |Ci| = s_star * |Di| := by
              have hc_neg : Ci = -(s_star * Di) := by linarith
              rw [hc_neg, abs_neg, abs_mul, abs_of_pos hs_pos]
            linarith [abs_pos.mpr hCi0]
        obtain ⟨hA0, hB0⟩ := hu₀_nonpar i hDi0
        have hexp := hVecExp v
        have hvn : inner ℝ n v = 0 := hv
        rw [hvn, zero_div, zero_smul, add_zero] at hexp
        rw [hexp, inner_add_right, inner_smul_right, inner_smul_right, hA0, hB0]
        ring
      have hτ₂_rk2 : arrRank planes τ₂ = 2 := by
        have hle2 := (hC1 τ₂ hτ₂_real hb₂_tri).2.1
        have hge2 : 2 ≤ arrRank planes τ₂ := by
          dsimp [arrRank]; rw [← hFinrank_VΔ]; exact Submodule.finrank_mono hVΔ_le
        omega
      exact ⟨τ₂, hFiltDec.mpr ⟨hτ₂_real, hτ₂_rk2, hb₂_tri⟩, hle_στ₂⟩
    have hC2 : annTriSet Δ = ⋃ τ₂ ∈ F₂, arrClosedFace planes R_box τ₂ := by
      apply Set.Subset.antisymm
      · intro x hx
        have hx_cl : x ∈ closedCube3 R_box := hTriSubClosed hx
        obtain ⟨hσ_real, _⟩ := hPtSign x hx_cl
        let σ := arrPtSign planes x
        have hb_tri' : arrBary planes R_box σ ∈ annTriSet Δ :=
          hTriOfSameSign hx (hBaryRel σ hσ_real).2
        have hrk_le : arrRank planes σ ≤ 2 := (hC1 σ hσ_real hb_tri').2.1
        by_cases hrk2 : arrRank planes σ = 2
        · have hσ_F2 : σ ∈ F₂ := hFiltDec.mpr ⟨hσ_real, hrk2, hb_tri'⟩
          exact Set.mem_biUnion hσ_F2 ((hMemFace σ hσ_real x hx_cl).mpr (fun _ => Or.inl rfl))
        · have hσ_01 : σ ∈ F₀ ∪ F₁ := by
            have h01 : arrRank planes σ = 0 ∨ arrRank planes σ = 1 := by omega
            rcases h01 with h0 | h1
            · exact Finset.mem_union_left _ (hFiltDec.mpr ⟨hσ_real, h0, hb_tri'⟩)
            · exact Finset.mem_union_right _ (hFiltDec.mpr ⟨hσ_real, h1, hb_tri'⟩)
          obtain ⟨τ₂, hτ₂_F2, hle⟩ := hC3 σ hσ_01
          have hτ₂_real : τ₂ ∈ arrRealizable planes R_box := (hFiltDec.mp hτ₂_F2).1
          exact Set.mem_biUnion hτ₂_F2 ((hMemFace τ₂ hτ₂_real x hx_cl).mpr hle)
      · refine Set.iUnion₂_subset (fun τ₂ hτ₂ => ?_)
        obtain ⟨hτ₂_real, _, hbt⟩ := hFiltDec.mp hτ₂
        exact (hC1 τ₂ hτ₂_real hbt).1
    clear hc_not_ab ha_not_bc hb_not_ca hVecExp he₃_ba he₁_ca
    have hSideMaster : ∀ (p q e_own e_p e_q : R3) (rhs_own rhs_p rhs_q : ℝ)
        (i_own i_p i_q : Fin planes.length),
        p ≠ q →
        p ∈ ({a, b, c} : Set R3) → q ∈ ({a, b, c} : Set R3) →
        segment ℝ p q ⊆ bdryΔ →
        (∀ y ∈ annTriSet Δ, y ∈ segment ℝ p q ↔ inner ℝ e_own y = rhs_own) →
        planes[i_own.val]'i_own.isLt = (e_own, rhs_own) →
        planes[i_p.val]'i_p.isLt = (e_p, rhs_p) →
        planes[i_q.val]'i_q.isLt = (e_q, rhs_q) →
        inner ℝ n e_own = 0 → e_own ≠ 0 →
        inner ℝ e_own p = rhs_own → inner ℝ e_own q = rhs_own →
        inner ℝ e_p p < rhs_p → inner ℝ e_p q = rhs_p →
        inner ℝ e_q p = rhs_q → inner ℝ e_q q < rhs_q →
        (∀ x : R3, inner ℝ n x = inner ℝ n a →
          inner ℝ e_own x ≤ rhs_own → inner ℝ e_p x ≤ rhs_p → inner ℝ e_q x ≤ rhs_q →
          x ∈ annTriSet Δ) →
        let F₀_seg := F₀.filter (fun σ =>
          @decide (arrBary planes R_box σ ∈ openSegment ℝ p q) (Classical.propDecidable _))
        let F₁_seg := F₁.filter (fun σ =>
          @decide (arrBary planes R_box σ ∈ openSegment ℝ p q) (Classical.propDecidable _))
        (∀ y : R3, y ∈ openSegment ℝ p q ↔
          y ∈ annTriSet Δ ∧ inner ℝ e_own y = rhs_own ∧
          inner ℝ e_p y < rhs_p ∧ inner ℝ e_q y < rhs_q) ∧
        segment ℝ p q = (⋃ τ₁ ∈ F₁_seg, arrClosedFace planes R_box τ₁) ∧
        F₁_seg.card = F₀_seg.card + 1 ∧
        (∀ τ₀ ∈ F₀, arrBary planes R_box τ₀ ∈ segment ℝ p q →
          ∃ τ₁ ∈ F₁_seg, arrSignLe τ₀ τ₁) := by
      intro p q e_own e_p e_q rhs_own rhs_p rhs_q i_own i_p i_q
        hpq hp_vtx hq_vtx hseg_bdry hseg_iff hpi_own hpi_p hpi_q
        hn_eown heown_ne heown_p heown_q hep_p hep_q heq_p heq_q hTriPerm
      intro F₀_seg F₁_seg
      have hp_tri : p ∈ annTriSet Δ := subset_convexHull ℝ ({a, b, c} : Set R3) hp_vtx
      have hq_tri : q ∈ annTriSet Δ := subset_convexHull ℝ ({a, b, c} : Set R3) hq_vtx
      have hOpenSeg_iff : ∀ y : R3, y ∈ openSegment ℝ p q ↔
          y ∈ annTriSet Δ ∧ inner ℝ e_own y = rhs_own ∧
          inner ℝ e_p y < rhs_p ∧ inner ℝ e_q y < rhs_q := by
        intro y
        constructor
        · intro hy_op
          rw [openSegment_eq_image] at hy_op
          rcases hy_op with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
          dsimp only
          have hy_tri : (1 - θ) • p + θ • q ∈ annTriSet Δ :=
            (convex_convexHull ℝ ({a, b, c} : Set R3)) hp_tri hq_tri (by linarith) (le_of_lt hθ0) (by ring)
          refine ⟨hy_tri, ?_, ?_, ?_⟩
          · rw [inner_add_right, inner_smul_right, inner_smul_right, heown_p, heown_q]; ring
          · rw [inner_add_right, inner_smul_right, inner_smul_right, hep_q]; nlinarith
          · rw [inner_add_right, inner_smul_right, inner_smul_right, heq_p]; nlinarith
        · rintro ⟨hy_tri, hy_own, hy_p, hy_q⟩
          have hy_seg : y ∈ segment ℝ p q := (hseg_iff y hy_tri).mpr hy_own
          rw [segment_eq_image] at hy_seg
          rcases hy_seg with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
          dsimp only at hy_p hy_q ⊢
          have hθ_ne0 : θ ≠ 0 := by
            intro h0; subst h0; simp [heq_p] at hy_q
          have hθ_ne1 : θ ≠ 1 := by
            intro h1; subst h1; simp [hep_q] at hy_p
          rw [openSegment_eq_image]
          exact ⟨θ, ⟨lt_of_le_of_ne hθ0 hθ_ne0.symm, lt_of_le_of_ne hθ1 hθ_ne1⟩, rfl⟩
      have hOpenSegSameSign : ∀ {y z : R3}, y ∈ openSegment ℝ p q →
          arrPtSign planes z = arrPtSign planes y → z ∈ openSegment ℝ p q := by
        intro y z hy hEq
        obtain ⟨hy_tri, hy_own, hy_p, hy_q⟩ := (hOpenSeg_iff y).mp hy
        have hny : inner ℝ n y = inner ℝ n a := ((hDualIff y).2.mp hy_tri).1
        have hsn : arrPtSign planes z i_n = 1 := by
          rw [congrFun hEq i_n]; exact (hSign1 y i_n).mpr (by simpa [hpi_n] using hny)
        have hs_own : arrPtSign planes z i_own = 1 := by
          rw [congrFun hEq i_own]; exact (hSign1 y i_own).mpr (by simpa [hpi_own] using hy_own)
        have hs_p : arrPtSign planes z i_p = 0 := by
          rw [congrFun hEq i_p]; exact (hSign0 y i_p).mpr (by simpa [hpi_p] using hy_p)
        have hs_q : arrPtSign planes z i_q = 0 := by
          rw [congrFun hEq i_q]; exact (hSign0 y i_q).mpr (by simpa [hpi_q] using hy_q)
        have hnz : inner ℝ n z = inner ℝ n a := by
          simpa [hpi_n] using (hSign1 z i_n).mp hsn
        have hz_own : inner ℝ e_own z = rhs_own := by
          simpa [hpi_own] using (hSign1 z i_own).mp hs_own
        have hz_p : inner ℝ e_p z < rhs_p := by
          simpa [hpi_p] using (hSign0 z i_p).mp hs_p
        have hz_q : inner ℝ e_q z < rhs_q := by
          simpa [hpi_q] using (hSign0 z i_q).mp hs_q
        have hz_tri : z ∈ annTriSet Δ :=
          hTriPerm z hnz (le_of_eq hz_own) (le_of_lt hz_p) (le_of_lt hz_q)
        exact (hOpenSeg_iff z).mpr ⟨hz_tri, hz_own, hz_p, hz_q⟩
      have hC5_3 : ∀ τ₀ ∈ F₀, arrBary planes R_box τ₀ ∈ segment ℝ p q →
          ∃ τ₁ ∈ F₁_seg, arrSignLe τ₀ τ₁ := by
        intro τ₀ hτ₀_F0 hz_seg
        have hτ₀_real : τ₀ ∈ arrRealizable planes R_box := (Finset.mem_filter.mp hτ₀_F0).1
        obtain ⟨z, hz_eq⟩ : ∃ z : R3, arrBary planes R_box τ₀ = z := ⟨_, rfl⟩
        have hz_rel : z ∈ arrRelInt planes R_box τ₀ := hz_eq ▸ hBaryRel τ₀ hτ₀_real
        rw [hz_eq] at hz_seg
        clear hz_eq
        obtain ⟨ε₀, hε₀_pos, hε₀_le, _⟩ := hLocalBall τ₀ hτ₀_real z hz_rel
        rw [segment_eq_image] at hz_seg
        rcases hz_seg with ⟨α_z, ⟨hαz0, hαz1⟩, hz_eq_α⟩
        dsimp only at hz_eq_α
        have hz₁_ex : ∃ (θ₁ : ℝ) (z₁ : R3), 0 < θ₁ ∧ θ₁ < 1 ∧
            z₁ = (1 - θ₁) • p + θ₁ • q ∧ ‖z₁ - z‖ < ε₀ / 2 := by
          let m_pq : R3 := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q
          let t₀ : ℝ := min (1 / 2) (ε₀ / (4 * (‖m_pq - z‖ + 1)))
          have ht₀_pos : 0 < t₀ :=
            lt_min (by norm_num) (div_pos hε₀_pos (by linarith [norm_nonneg (m_pq - z)]))
          have ht₀_le : t₀ ≤ 1 / 2 := min_le_left _ _
          let θ₁ : ℝ := (1 - t₀) * α_z + t₀ / 2
          have hθ₁_gt0 : 0 < θ₁ := by dsimp [θ₁]; nlinarith
          have hθ₁_lt1 : θ₁ < 1 := by dsimp [θ₁]; nlinarith
          let z₁ : R3 := (1 - θ₁) • p + θ₁ • q
          have hz₁_eq : z₁ = (1 - t₀) • z + t₀ • m_pq := by
            dsimp [z₁, θ₁, m_pq]
            rw [← hz_eq_α]
            module
          refine ⟨θ₁, z₁, hθ₁_gt0, hθ₁_lt1, rfl, ?_⟩
          have hdiff : z₁ - z = t₀ • (m_pq - z) := by rw [hz₁_eq]; module
          rw [hdiff, norm_smul, Real.norm_of_nonneg (le_of_lt ht₀_pos)]
          have ht_bd : t₀ ≤ ε₀ / (4 * (‖m_pq - z‖ + 1)) := min_le_right _ _
          have hden : 0 < 4 * (‖m_pq - z‖ + 1) := by linarith [norm_nonneg (m_pq - z)]
          have hmul := (le_div_iff₀ hden).mp ht_bd
          nlinarith [norm_nonneg (m_pq - z)]
        obtain ⟨θ₁, z₁, hθ₁_gt0, hθ₁_lt1, hz₁_def, hz₁_dist⟩ := hz₁_ex
        let rSeg := (1 - θ₁) / 2
        let rBall := (ε₀ / 2) / (‖q - p‖ + 1)
        let rPlane (i : Fin planes.length) : Option ℝ :=
          let p_i := planes[i.val]'i.isLt
          let Ci := inner ℝ p_i.1 z₁ - p_i.2
          let Di := inner ℝ p_i.1 (q - p)
          if @decide (Ci ≠ 0 ∧ Di ≠ 0) (Classical.propDecidable _) then
            some (|Ci| / (2 * |Di|))
          else none
        let radii : List ℝ := rSeg :: rBall :: (List.finRange planes.length).filterMap rPlane
        have hRadiiPos : ∀ r ∈ radii, 0 < r := by
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hr1
          · dsimp [rSeg]; linarith
          · rcases List.mem_cons.mp hr1 with rfl | hfm
            · exact div_pos (by linarith) (by linarith [norm_nonneg (q - p)])
            · rcases List.mem_filterMap.mp hfm with ⟨i, _, hi_eq⟩
              dsimp [rPlane] at hi_eq
              split_ifs at hi_eq with hcd
              have hcd' := (hDecIff _).mp hcd
              rw [← Option.some.inj hi_eq]
              exact div_pos (abs_pos.mpr hcd'.1) (mul_pos two_pos (abs_pos.mpr hcd'.2))
        obtain ⟨s_star, hs_pos, hs_lt⟩ := hPosList radii hRadiiPos
        let y_star : R3 := z₁ + s_star • (q - p)
        have hy_open : y_star ∈ openSegment ℝ p q := by
          have hs_seg : s_star < (1 - θ₁) / 2 := hs_lt rSeg (by simp [radii, rSeg])
          rw [openSegment_eq_image]
          refine ⟨θ₁ + s_star, ⟨by linarith, by linarith⟩, ?_⟩
          dsimp [y_star]; rw [hz₁_def]; module
        have hy_ball : y_star ∈ Metric.ball z ε₀ := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub : y_star - z = (z₁ - z) + s_star • (q - p) := by dsimp [y_star]; abel
          have hs_b : s_star < rBall := hs_lt rBall (by simp [radii])
          have hden : 0 < ‖q - p‖ + 1 := by linarith [norm_nonneg (q - p)]
          have hmul := (lt_div_iff₀ hden).mp hs_b
          have hsu : ‖s_star • (q - p)‖ < ε₀ / 2 := by
            rw [norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]; nlinarith [norm_nonneg (q - p)]
          calc ‖y_star - z‖ ≤ ‖z₁ - z‖ + ‖s_star • (q - p)‖ := by rw [hsub]; exact norm_add_le _ _
            _ < ε₀ / 2 + ε₀ / 2 := add_lt_add hz₁_dist hsu
            _ = ε₀ := by ring
        have hy_cl : y_star ∈ closedCube3 R_box :=
          hTriSubClosed ((hOpenSeg_iff y_star).mp hy_open).1
        let τ₁ := arrPtSign planes y_star
        obtain ⟨hτ₁_real, _⟩ := hPtSign y_star hy_cl
        have hle : arrSignLe τ₀ τ₁ := hε₀_le y_star ⟨hy_ball, hy_cl⟩
        have hb₁_open : arrBary planes R_box τ₁ ∈ openSegment ℝ p q :=
          hOpenSegSameSign hy_open (hBaryRel τ₁ hτ₁_real).2
        have hqp_in : q - p ∈ arrDirSubmod planes τ₁ := by
          intro i hi1
          have heq_y : inner ℝ (planes[i.val]'i.isLt).1 y_star = (planes[i.val]'i.isLt).2 :=
            (hSign1 y_star i).mp hi1
          let p_i := planes[i.val]'i.isLt
          let Ci := inner ℝ p_i.1 z₁ - p_i.2
          let Di := inner ℝ p_i.1 (q - p)
          have hlin : Ci + s_star * Di = 0 := by
            dsimp [Ci, Di, p_i]; dsimp [y_star] at heq_y
            rw [inner_add_right, inner_smul_right] at heq_y; linarith
          by_contra hDi_ne
          by_cases hCi0 : Ci = 0
          · rw [hCi0, zero_add] at hlin
            exact hDi_ne ((mul_eq_zero.mp hlin).resolve_left (ne_of_gt hs_pos))
          · have hmem : |Ci| / (2 * |Di|) ∈ radii := by
              refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_filterMap.mpr ⟨i, List.mem_finRange i, ?_⟩))
              dsimp [rPlane]
              rw [if_pos ((hDecIff _).mpr ⟨hCi0, hDi_ne⟩)]
            have hs_i := hs_lt _ hmem
            have hden : 0 < 2 * |Di| := mul_pos two_pos (abs_pos.mpr hDi_ne)
            have hmul := (lt_div_iff₀ hden).mp hs_i
            have habs_eq : |Ci| = s_star * |Di| := by
              have hc_neg : Ci = -(s_star * Di) := by linarith
              rw [hc_neg, abs_neg, abs_mul, abs_of_pos hs_pos]
            linarith [abs_pos.mpr hCi0]
        have hτ₁_rk1 : arrRank planes τ₁ = 1 := by
          have hb₁_tri : arrBary planes R_box τ₁ ∈ annTriSet Δ := ((hOpenSeg_iff _).mp hb₁_open).1
          have hb₁_bdry : arrBary planes R_box τ₁ ∈ bdryΔ :=
            hseg_bdry (openSegment_subset_segment ℝ p q hb₁_open)
          have hle1 : arrRank planes τ₁ ≤ 1 := (hC1 τ₁ hτ₁_real hb₁_tri).2.2 hb₁_bdry
          have hge1 : 1 ≤ arrRank planes τ₁ := by
            dsimp [arrRank]
            rw [← finrank_span_singleton (K := ℝ) (sub_ne_zero.mpr hpq.symm)]
            refine Submodule.finrank_mono ?_
            rw [Submodule.span_singleton_le_iff_mem]
            exact hqp_in
          omega
        have hτ₁_F1 : τ₁ ∈ F₁ :=
          hFiltDec.mpr ⟨hτ₁_real, hτ₁_rk1, ((hOpenSeg_iff _).mp hb₁_open).1⟩
        exact ⟨τ₁, hFiltDec.mpr ⟨hτ₁_F1, hb₁_open⟩, hle⟩
      have hC5_1 : segment ℝ p q = ⋃ τ₁ ∈ F₁_seg, arrClosedFace planes R_box τ₁ := by
        apply Set.Subset.antisymm
        · intro x hx
          have hx_tri : x ∈ annTriSet Δ := hSegSubTri p hp_tri q hq_tri hx
          have hx_cl : x ∈ closedCube3 R_box := hTriSubClosed hx_tri
          obtain ⟨hσ_real, _⟩ := hPtSign x hx_cl
          let σ := arrPtSign planes x
          rw [segment_eq_image] at hx
          rcases hx with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
          dsimp only at hx_tri hx_cl hσ_real ⊢
          rcases eq_or_lt_of_le hθ0 with rfl | hθ0_pos
          · simp only [sub_zero, one_smul, zero_smul, add_zero] at hx_cl ⊢
            obtain ⟨hp_F0, hp_bary⟩ := hCornerRk0 p hp_vtx
            obtain ⟨τ₁, hτ₁_seg, hle⟩ := hC5_3 (arrPtSign planes p) hp_F0
              (by rw [hp_bary]; exact left_mem_segment ℝ p q)
            have hτ₁_real : τ₁ ∈ arrRealizable planes R_box :=
              (hFiltDec.mp (hFiltDec.mp hτ₁_seg).1).1
            exact Set.mem_biUnion hτ₁_seg ((hMemFace τ₁ hτ₁_real p hx_cl).mpr hle)
          · rcases eq_or_lt_of_le hθ1 with rfl | hθ1_lt
            · simp only [sub_self, zero_smul, one_smul, zero_add] at hx_cl ⊢
              obtain ⟨hq_F0, hq_bary⟩ := hCornerRk0 q hq_vtx
              obtain ⟨τ₁, hτ₁_seg, hle⟩ := hC5_3 (arrPtSign planes q) hq_F0
                (by rw [hq_bary]; exact right_mem_segment ℝ p q)
              have hτ₁_real : τ₁ ∈ arrRealizable planes R_box :=
                (hFiltDec.mp (hFiltDec.mp hτ₁_seg).1).1
              exact Set.mem_biUnion hτ₁_seg ((hMemFace τ₁ hτ₁_real q hx_cl).mpr hle)
            · have hx_open : (1 - θ) • p + θ • q ∈ openSegment ℝ p q := by
                rw [openSegment_eq_image]; exact ⟨θ, ⟨hθ0_pos, hθ1_lt⟩, rfl⟩
              have hb_open : arrBary planes R_box σ ∈ openSegment ℝ p q :=
                hOpenSegSameSign hx_open (hBaryRel σ hσ_real).2
              have hb_tri' : arrBary planes R_box σ ∈ annTriSet Δ := ((hOpenSeg_iff _).mp hb_open).1
              have hrk_le1 : arrRank planes σ ≤ 1 :=
                (hC1 σ hσ_real hb_tri').2.2 (hseg_bdry (openSegment_subset_segment ℝ p q hb_open))
              by_cases hrk1 : arrRank planes σ = 1
              · have hσ_F1 : σ ∈ F₁ := hFiltDec.mpr ⟨hσ_real, hrk1, hb_tri'⟩
                have hσ_seg : σ ∈ F₁_seg := hFiltDec.mpr ⟨hσ_F1, hb_open⟩
                exact Set.mem_biUnion hσ_seg ((hMemFace σ hσ_real _ hx_cl).mpr (fun _ => Or.inl rfl))
              · have hrk0 : arrRank planes σ = 0 := by omega
                have hσ_F0 : σ ∈ F₀ := hFiltDec.mpr ⟨hσ_real, hrk0, hb_tri'⟩
                obtain ⟨τ₁, hτ₁_seg, hle⟩ := hC5_3 σ hσ_F0 (openSegment_subset_segment ℝ p q hb_open)
                have hτ₁_real : τ₁ ∈ arrRealizable planes R_box :=
                  (hFiltDec.mp (hFiltDec.mp hτ₁_seg).1).1
                exact Set.mem_biUnion hτ₁_seg ((hMemFace τ₁ hτ₁_real _ hx_cl).mpr hle)
        · refine Set.iUnion₂_subset (fun τ₁ hτ₁ x hx => ?_)
          obtain ⟨hτ₁_F1, hb_open⟩ := hFiltDec.mp hτ₁
          obtain ⟨hτ₁_real, _, hb_tri'⟩ := hFiltDec.mp hτ₁_F1
          have hx_tri : x ∈ annTriSet Δ := (hC1 τ₁ hτ₁_real hb_tri').1 hx
          have hτ₁_own : τ₁ i_own = 1 := by
            rw [← (hBaryRel τ₁ hτ₁_real).2]
            exact (hSign1 _ i_own).mpr (by simpa [hpi_own] using ((hOpenSeg_iff _).mp hb_open).2.1)
          have hx_own := hx.2 i_own
          rw [hpi_own] at hx_own
          exact (hseg_iff x hx_tri).mpr
            (le_antisymm (hx_own.1 (by rw [hτ₁_own]; decide)) (hx_own.2 (by rw [hτ₁_own]; decide)))
      have hn_qp : inner ℝ n (q - p) = 0 := by
        rw [inner_sub_right, ((hDualIff q).2.mp hq_tri).1, ((hDualIff p).2.mp hp_tri).1, sub_self]
      have heown_qp : inner ℝ e_own (q - p) = 0 := by
        rw [inner_sub_right, heown_q, heown_p, sub_self]
      obtain ⟨hW_span, hW_rk1⟩ := hSideSubmod p q e_own hpq hn_qp heown_qp hn_eown heown_ne
      let V_pq : Submodule ℝ R3 := ℝ ∙ (q - p)
      have hVpq_rk1 : Module.finrank ℝ ↥V_pq = 1 := finrank_span_singleton (sub_ne_zero.mpr hpq.symm)
      have hOpenSeg_ne : (openSegment ℝ p q).Nonempty := by
        refine ⟨(1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q, ?_⟩
        rw [openSegment_eq_image]
        exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      have hOpenSeg_diff : ∀ x ∈ openSegment ℝ p q, ∀ y ∈ openSegment ℝ p q, x - y ∈ V_pq := by
        intro x hx y hy
        rw [openSegment_eq_image] at hx hy
        rcases hx with ⟨θ₁, _, rfl⟩
        rcases hy with ⟨θ₂, _, rfl⟩
        rw [Submodule.mem_span_singleton]
        exact ⟨θ₁ - θ₂, by dsimp only; module⟩
      have hOpenSeg_relOpen : ∀ x ∈ openSegment ℝ p q,
          ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ V_pq, ‖u‖ < δ → x + u ∈ openSegment ℝ p q := by
        intro x hx
        rw [openSegment_eq_image] at hx
        rcases hx with ⟨θ₀, ⟨hθ₀_0, hθ₀_1⟩, rfl⟩
        dsimp only
        have hqp_pos : 0 < ‖q - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq.symm)
        let δ : ℝ := min θ₀ (1 - θ₀) * ‖q - p‖ / 2
        have hδ_pos : 0 < δ :=
          div_pos (mul_pos (lt_min hθ₀_0 (by linarith)) hqp_pos) two_pos
        refine ⟨δ, hδ_pos, ?_⟩
        intro u hu hnorm
        rcases Submodule.mem_span_singleton.mp hu with ⟨t, rfl⟩
        rw [norm_smul, Real.norm_eq_abs] at hnorm
        have habs_t : |t| < min θ₀ (1 - θ₀) / 2 := by
          have h1 : |t| * ‖q - p‖ < (min θ₀ (1 - θ₀) / 2) * ‖q - p‖ := by
            dsimp [δ] at hnorm; linarith
          exact lt_of_mul_lt_mul_right h1 (le_of_lt hqp_pos)
        obtain ⟨ht_lo, ht_hi⟩ := abs_lt.mp habs_t
        have hm1 : min θ₀ (1 - θ₀) ≤ θ₀ := min_le_left _ _
        have hm2 : min θ₀ (1 - θ₀) ≤ 1 - θ₀ := min_le_right _ _
        rw [openSegment_eq_image]
        exact ⟨θ₀ + t, ⟨by linarith, by linarith⟩, by dsimp only; module⟩
      have hZas_pq := hZas V_pq (openSegment ℝ p q)
        hOpenSeg_ne (convex_openSegment p q) hOpenSeg_diff hOpenSeg_relOpen
      let relSeg := @Finset.filter _
        (fun σ : ArrSign planes.length => ∃ y ∈ openSegment ℝ p q, arrPtSign planes y = σ)
        (Classical.decPred _) Finset.univ
      have hRelSeg_eq : relSeg = F₀_seg ∪ F₁_seg := by
        ext σ
        simp only [relSeg, F₀_seg, F₁_seg, F₀, F₁, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and, @decide_eq_true_eq]
        constructor
        · rintro ⟨y, hy_op, rfl⟩
          have hy_tri : y ∈ annTriSet Δ := ((hOpenSeg_iff y).mp hy_op).1
          obtain ⟨hreal, _⟩ := hPtSign y (hTriSubClosed hy_tri)
          have hb_op : arrBary planes R_box (arrPtSign planes y) ∈ openSegment ℝ p q :=
            hOpenSegSameSign hy_op (hBaryRel _ hreal).2
          have hb_tri' : arrBary planes R_box (arrPtSign planes y) ∈ annTriSet Δ :=
            ((hOpenSeg_iff _).mp hb_op).1
          have hrk_le1 : arrRank planes (arrPtSign planes y) ≤ 1 :=
            (hC1 _ hreal hb_tri').2.2 (hseg_bdry (openSegment_subset_segment ℝ p q hb_op))
          have h01 : arrRank planes (arrPtSign planes y) = 0 ∨
              arrRank planes (arrPtSign planes y) = 1 := by omega
          rcases h01 with h0 | h1
          · exact Or.inl ⟨⟨hreal, h0, hb_tri'⟩, hb_op⟩
          · exact Or.inr ⟨⟨hreal, h1, hb_tri'⟩, hb_op⟩
        · rintro (⟨⟨hreal, _, _⟩, hb_op⟩ | ⟨⟨hreal, _, _⟩, hb_op⟩)
          · exact ⟨arrBary planes R_box σ, hb_op, (hBaryRel σ hreal).2⟩
          · exact ⟨arrBary planes R_box σ, hb_op, (hBaryRel σ hreal).2⟩
      have hDisj_seg : Disjoint F₀_seg F₁_seg := by
        rw [Finset.disjoint_left]
        intro σ h0 h1
        have hr0 : arrRank planes σ = 0 :=
          (hFiltDec.mp (hFiltDec.mp h0).1).2.1
        have hr1 : arrRank planes σ = 1 :=
          (hFiltDec.mp (hFiltDec.mp h1).1).2.1
        omega
      have hRelRk_pq : ∀ σ ∈ F₀_seg ∪ F₁_seg,
          Module.finrank ℝ ↥(V_pq ⊓ arrDirSubmod planes σ) = arrRank planes σ := by
        intro σ hσ_u
        have hreal_op : σ ∈ arrRealizable planes R_box ∧
            arrBary planes R_box σ ∈ openSegment ℝ p q := by
          rcases Finset.mem_union.mp hσ_u with h0 | h1
          · obtain ⟨hF, ho⟩ := hFiltDec.mp h0
            exact ⟨(hFiltDec.mp hF).1, ho⟩
          · obtain ⟨hF, ho⟩ := hFiltDec.mp h1
            exact ⟨(hFiltDec.mp hF).1, ho⟩
        obtain ⟨hreal, hb_op⟩ := hreal_op
        obtain ⟨hb_tri', hb_own, _, _⟩ := (hOpenSeg_iff _).mp hb_op
        have hσ_n : σ i_n = 1 := by
          rw [← (hBaryRel σ hreal).2]
          exact (hSign1 _ i_n).mpr (by rw [hpi_n]; exact ((hDualIff _).2.mp hb_tri').1)
        have hσ_own : σ i_own = 1 := by
          rw [← (hBaryRel σ hreal).2]
          exact (hSign1 _ i_own).mpr (by rw [hpi_own]; exact hb_own)
        have hSub_le : arrDirSubmod planes σ ≤ V_pq := by
          dsimp [V_pq]
          rw [← hW_span]
          intro v hv
          exact ⟨by have := hv i_n hσ_n; rwa [hpi_n] at this,
                 by have := hv i_own hσ_own; rwa [hpi_own] at this⟩
        rw [inf_of_le_right hSub_le]
        rfl
      change ∑ σ ∈ relSeg, (-1 : ℤ) ^ (Module.finrank ℝ ↥(V_pq ⊓ arrDirSubmod planes σ)) =
        (-1 : ℤ) ^ (Module.finrank ℝ ↥V_pq) at hZas_pq
      rw [hRelSeg_eq, hVpq_rk1,
          Finset.sum_congr rfl (fun σ hσ => by rw [hRelRk_pq σ hσ]),
          Finset.sum_union hDisj_seg] at hZas_pq
      have hSum0 : (∑ σ ∈ F₀_seg, (-1 : ℤ) ^ (arrRank planes σ)) = (F₀_seg.card : ℤ) := by
        have hc : ∀ σ ∈ F₀_seg, (-1 : ℤ) ^ (arrRank planes σ) = 1 := by
          intro σ hσ
          have hr0 : arrRank planes σ = 0 :=
            (hFiltDec.mp (hFiltDec.mp hσ).1).2.1
          rw [hr0]; norm_num
        rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hSum1 : (∑ σ ∈ F₁_seg, (-1 : ℤ) ^ (arrRank planes σ)) = -(F₁_seg.card : ℤ) := by
        have hc : ∀ σ ∈ F₁_seg, (-1 : ℤ) ^ (arrRank planes σ) = -1 := by
          intro σ hσ
          have hr1 : arrRank planes σ = 1 :=
            (hFiltDec.mp (hFiltDec.mp hσ).1).2.1
          rw [hr1]; norm_num
        rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]; ring
      rw [hSum0, hSum1] at hZas_pq
      have hCard_eq : F₁_seg.card = F₀_seg.card + 1 := by omega
      exact ⟨hOpenSeg_iff, hC5_1, hCard_eq, hC5_3⟩
    obtain ⟨hOpen_ab, hCov_ab, hCard_ab, hUp_ab⟩ :=
      hSideMaster a b e₁ e₂ e₃ (inner ℝ e₁ a) (inner ℝ e₂ b) (inner ℝ e₃ c) i_1 i_2 i_3
        hab (by simp) (by simp) (fun _ hx => Or.inl (Or.inl hx))
        (fun y hy => (hSegIff y hy).1) hpi_1 hpi_2 hpi_3 hn_e₁ he₁_ne
        rfl he₁_b he₂_a_lt rfl he₃_a he₃_b_lt
        (fun x hnx h1 h2 h3 => (hDualIff x).2.mpr ⟨hnx, h1, h2, h3⟩)
    obtain ⟨hOpen_bc, hCov_bc, hCard_bc, hUp_bc⟩ :=
      hSideMaster b c e₂ e₃ e₁ (inner ℝ e₂ b) (inner ℝ e₃ c) (inner ℝ e₁ a) i_2 i_3 i_1
        hbc (by simp) (by simp) (fun _ hx => Or.inl (Or.inr hx))
        (fun y hy => (hSegIff y hy).2.1) hpi_2 hpi_3 hpi_1 hn_e₂ he₂_ne
        rfl he₂_c he₃_b_lt rfl he₁_b he₁_c_lt
        (fun x hnx h2 h3 h1 => (hDualIff x).2.mpr ⟨hnx, h1, h2, h3⟩)
    obtain ⟨hOpen_ca, hCov_ca, hCard_ca, hUp_ca⟩ :=
      hSideMaster c a e₃ e₁ e₂ (inner ℝ e₃ c) (inner ℝ e₁ a) (inner ℝ e₂ b) i_3 i_1 i_2
        hca (by simp) (by simp) (fun _ hx => Or.inr hx)
        (fun y hy => (hSegIff y hy).2.2) hpi_3 hpi_1 hpi_2 hn_e₃ he₃_ne
        rfl he₃_a he₁_c_lt rfl he₂_c he₂_a_lt
        (fun x hnx h3 h1 h2 => (hDualIff x).2.mpr ⟨hnx, h1, h2, h3⟩)
    have hC5 : ∀ p q : R3, (p, q) ∈ [(a, b), (b, c), (c, a)] →
        let F₀_seg := F₀.filter (fun σ =>
          @decide (arrBary planes R_box σ ∈ openSegment ℝ p q) (Classical.propDecidable _))
        let F₁_seg := F₁.filter (fun σ =>
          @decide (arrBary planes R_box σ ∈ openSegment ℝ p q) (Classical.propDecidable _))
        segment ℝ p q = (⋃ τ₁ ∈ F₁_seg, arrClosedFace planes R_box τ₁) ∧
        F₁_seg.card = F₀_seg.card + 1 ∧
        (∀ τ₀ ∈ F₀, arrBary planes R_box τ₀ ∈ segment ℝ p q →
          ∃ τ₁ ∈ F₁_seg, arrSignLe τ₀ τ₁) := by
      intro p q hpq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
      rcases hpq with h | h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨hCov_ab, hCard_ab, hUp_ab⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨hCov_bc, hCard_bc, hUp_bc⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨hCov_ca, hCard_ca, hUp_ca⟩
    clear hSideSubmod hSideMaster hCov_ab hUp_ab hCov_bc hUp_bc hCov_ca hUp_ca
    have hTopenSameSign : ∀ {y z : R3}, y ∈ T_open →
        arrPtSign planes z = arrPtSign planes y → z ∈ T_open := by
      intro y z hy hEq
      obtain ⟨hny, h1y, h2y, h3y⟩ := hy
      have hsn : arrPtSign planes z i_n = 1 := by
        rw [congrFun hEq i_n]; exact (hSign1 y i_n).mpr (by simpa [hpi_n] using hny)
      have hs1 : arrPtSign planes z i_1 = 0 := by
        rw [congrFun hEq i_1]; exact (hSign0 y i_1).mpr (by simpa [hpi_1] using h1y)
      have hs2 : arrPtSign planes z i_2 = 0 := by
        rw [congrFun hEq i_2]; exact (hSign0 y i_2).mpr (by simpa [hpi_2] using h2y)
      have hs3 : arrPtSign planes z i_3 = 0 := by
        rw [congrFun hEq i_3]; exact (hSign0 y i_3).mpr (by simpa [hpi_3] using h3y)
      exact ⟨by simpa [hpi_n] using (hSign1 z i_n).mp hsn,
             by simpa [hpi_1] using (hSign0 z i_1).mp hs1,
             by simpa [hpi_2] using (hSign0 z i_2).mp hs2,
             by simpa [hpi_3] using (hSign0 z i_3).mp hs3⟩
    have hTopen_conv : Convex ℝ T_open := by
      intro x hx y hy α β hα hβ hαβ
      rcases eq_or_lt_of_le hα with rfl | hα_pos
      · have hβ1 : β = 1 := by linarith
        subst hβ1; simp [hy]
      · rcases eq_or_lt_of_le hβ with rfl | hβ_pos
        · have hα1 : α = 1 := by linarith
          subst hα1; simp [hx]
        · refine ⟨?_, ?_, ?_, ?_⟩
          · rw [inner_add_right, inner_smul_right, inner_smul_right, hx.1, hy.1]
            calc α * inner ℝ n a + β * inner ℝ n a = (α + β) * inner ℝ n a := by ring
              _ = inner ℝ n a := by rw [hαβ, one_mul]
          · rw [inner_add_right, inner_smul_right, inner_smul_right]
            calc α * inner ℝ e₁ x + β * inner ℝ e₁ y
                < α * inner ℝ e₁ a + β * inner ℝ e₁ a := by nlinarith [hx.2.1, hy.2.1]
              _ = inner ℝ e₁ a := by rw [← add_mul, hαβ, one_mul]
          · rw [inner_add_right, inner_smul_right, inner_smul_right]
            calc α * inner ℝ e₂ x + β * inner ℝ e₂ y
                < α * inner ℝ e₂ b + β * inner ℝ e₂ b := by nlinarith [hx.2.2.1, hy.2.2.1]
              _ = inner ℝ e₂ b := by rw [← add_mul, hαβ, one_mul]
          · rw [inner_add_right, inner_smul_right, inner_smul_right]
            calc α * inner ℝ e₃ x + β * inner ℝ e₃ y
                < α * inner ℝ e₃ c + β * inner ℝ e₃ c := by nlinarith [hx.2.2.2, hy.2.2.2]
              _ = inner ℝ e₃ c := by rw [← add_mul, hαβ, one_mul]
    have hTopen_diff : ∀ x ∈ T_open, ∀ y ∈ T_open, x - y ∈ V_Δ := by
      intro x hx y hy
      change inner ℝ n (x - y) = 0
      rw [inner_sub_right, hx.1, hy.1, sub_self]
    have hTopen_relOpen : ∀ x ∈ T_open,
        ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ V_Δ, ‖u‖ < δ → x + u ∈ T_open := by
      intro x hx
      let r1 := (inner ℝ e₁ a - inner ℝ e₁ x) / (2 * (‖e₁‖ + 1))
      let r2 := (inner ℝ e₂ b - inner ℝ e₂ x) / (2 * (‖e₂‖ + 1))
      let r3 := (inner ℝ e₃ c - inner ℝ e₃ x) / (2 * (‖e₃‖ + 1))
      have hr1 : 0 < r1 := div_pos (by linarith [hx.2.1]) (by linarith [norm_nonneg e₁])
      have hr2 : 0 < r2 := div_pos (by linarith [hx.2.2.1]) (by linarith [norm_nonneg e₂])
      have hr3 : 0 < r3 := div_pos (by linarith [hx.2.2.2]) (by linarith [norm_nonneg e₃])
      refine ⟨min (min r1 r2) r3, lt_min (lt_min hr1 hr2) hr3, ?_⟩
      intro u hu hnorm
      have hu1 : ‖u‖ < r1 := lt_of_lt_of_le hnorm ((min_le_left _ _).trans (min_le_left _ _))
      have hu2 : ‖u‖ < r2 := lt_of_lt_of_le hnorm ((min_le_left _ _).trans (min_le_right _ _))
      have hu3 : ‖u‖ < r3 := lt_of_lt_of_le hnorm (min_le_right _ _)
      have hstep : ∀ (ek : R3) (rhs : ℝ), inner ℝ ek x < rhs →
          ‖u‖ < (rhs - inner ℝ ek x) / (2 * (‖ek‖ + 1)) →
          inner ℝ ek (x + u) < rhs := by
        intro ek rhs hlt hu_r
        have hden : 0 < 2 * (‖ek‖ + 1) := by linarith [norm_nonneg ek]
        have hmul := (lt_div_iff₀ hden).mp hu_r
        have hbd1 : inner ℝ ek u ≤ |inner ℝ ek u| := le_abs_self _
        have hbd2 : |inner ℝ ek u| ≤ ‖ek‖ * ‖u‖ := abs_real_inner_le_norm _ _
        rw [inner_add_right]
        nlinarith [norm_nonneg ek, norm_nonneg u]
      have hun : inner ℝ n u = 0 := hu
      refine ⟨by rw [inner_add_right, hx.1, hun, add_zero],
        hstep e₁ _ hx.2.1 hu1, hstep e₂ _ hx.2.2.1 hu2, hstep e₃ _ hx.2.2.2 hu3⟩
    have hZas_T := hZas V_Δ T_open ⟨m_Δ, hmΔ_open⟩ hTopen_conv hTopen_diff hTopen_relOpen
    let F₀_int := F₀.filter (fun σ =>
      @decide (arrBary planes R_box σ ∈ T_open) (Classical.propDecidable _))
    let F₁_int := F₁.filter (fun σ =>
      @decide (arrBary planes R_box σ ∈ T_open) (Classical.propDecidable _))
    let relT := @Finset.filter _
      (fun σ : ArrSign planes.length => ∃ y ∈ T_open, arrPtSign planes y = σ)
      (Classical.decPred _) Finset.univ
    have hF2_in_Topen : ∀ τ₂ ∈ F₂, arrBary planes R_box τ₂ ∈ T_open := by
      intro τ₂ hτ₂
      obtain ⟨hreal, hrk2, hb_tri'⟩ := hFiltDec.mp hτ₂
      refine (hTopen_iff _).mpr ⟨hb_tri', fun hbd => ?_⟩
      have hle1 := (hC1 τ₂ hreal hb_tri').2.2 hbd
      omega
    have hRelT_eq : relT = (F₀_int ∪ F₁_int) ∪ F₂ := by
      ext σ
      simp only [relT, F₀_int, F₁_int, F₀, F₁, F₂, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, @decide_eq_true_eq]
      constructor
      · rintro ⟨y, hy_T, rfl⟩
        have hy_tri : y ∈ annTriSet Δ := ((hTopen_iff y).mp hy_T).1
        obtain ⟨hreal, _⟩ := hPtSign y (hTriSubClosed hy_tri)
        have hb_T : arrBary planes R_box (arrPtSign planes y) ∈ T_open :=
          hTopenSameSign hy_T (hBaryRel _ hreal).2
        have hb_tri' : arrBary planes R_box (arrPtSign planes y) ∈ annTriSet Δ :=
          ((hTopen_iff _).mp hb_T).1
        have hrk_le2 : arrRank planes (arrPtSign planes y) ≤ 2 := (hC1 _ hreal hb_tri').2.1
        have h012 : arrRank planes (arrPtSign planes y) = 0 ∨
            arrRank planes (arrPtSign planes y) = 1 ∨
            arrRank planes (arrPtSign planes y) = 2 := by omega
        rcases h012 with h0 | h1 | h2
        · exact Or.inl (Or.inl ⟨⟨hreal, h0, hb_tri'⟩, hb_T⟩)
        · exact Or.inl (Or.inr ⟨⟨hreal, h1, hb_tri'⟩, hb_T⟩)
        · exact Or.inr ⟨hreal, h2, hb_tri'⟩
      · rintro ((⟨⟨hreal, _, _⟩, hb_T⟩ | ⟨⟨hreal, _, _⟩, hb_T⟩) | ⟨hreal, hrk2, hb_tri'⟩)
        · exact ⟨arrBary planes R_box σ, hb_T, (hBaryRel σ hreal).2⟩
        · exact ⟨arrBary planes R_box σ, hb_T, (hBaryRel σ hreal).2⟩
        · have hσ_F2 : σ ∈ F₂ := hFiltDec.mpr ⟨hreal, hrk2, hb_tri'⟩
          exact ⟨arrBary planes R_box σ, hF2_in_Topen σ hσ_F2, (hBaryRel σ hreal).2⟩
    have hRelRk_T : ∀ σ ∈ (F₀_int ∪ F₁_int) ∪ F₂,
        Module.finrank ℝ ↥(V_Δ ⊓ arrDirSubmod planes σ) = arrRank planes σ := by
      intro σ hσ_u
      have hreal_tri : σ ∈ arrRealizable planes R_box ∧ arrBary planes R_box σ ∈ annTriSet Δ := by
        rcases Finset.mem_union.mp hσ_u with h01 | h2
        · rcases Finset.mem_union.mp h01 with h0 | h1
          · obtain ⟨hr, _, hbt⟩ := hFiltDec.mp (hFiltDec.mp h0).1; exact ⟨hr, hbt⟩
          · obtain ⟨hr, _, hbt⟩ := hFiltDec.mp (hFiltDec.mp h1).1; exact ⟨hr, hbt⟩
        · obtain ⟨hr, _, hbt⟩ := hFiltDec.mp h2; exact ⟨hr, hbt⟩
      rcases hreal_tri with ⟨hreal, hb_tri'⟩
      have hσ_n : σ i_n = 1 := by
        rw [← (hBaryRel σ hreal).2]
        exact (hSign1 _ i_n).mpr (by rw [hpi_n]; exact ((hDualIff _).2.mp hb_tri').1)
      have hSub_le : arrDirSubmod planes σ ≤ V_Δ := fun v hv => by
        change inner ℝ n v = 0
        have hvn := hv i_n hσ_n; rwa [hpi_n] at hvn
      rw [inf_of_le_right hSub_le]; rfl
    have hDisj_01_int : Disjoint F₀_int F₁_int := by
      rw [Finset.disjoint_left]; intro σ h0 h1
      have hr0 := (hFiltDec.mp (hFiltDec.mp h0).1).2.1
      have hr1 := (hFiltDec.mp (hFiltDec.mp h1).1).2.1
      omega
    have hDisj_01_2 : Disjoint (F₀_int ∪ F₁_int) F₂ := by
      rw [Finset.disjoint_left]; intro σ h01 h2
      have hr2 := (hFiltDec.mp h2).2.1
      rcases Finset.mem_union.mp h01 with h0 | h1
      · have hr0 := (hFiltDec.mp (hFiltDec.mp h0).1).2.1
        omega
      · have hr1 := (hFiltDec.mp (hFiltDec.mp h1).1).2.1
        omega
    change ∑ σ ∈ relT, (-1 : ℤ) ^ (Module.finrank ℝ ↥(V_Δ ⊓ arrDirSubmod planes σ)) =
      (-1 : ℤ) ^ (Module.finrank ℝ ↥V_Δ) at hZas_T
    rw [hRelT_eq, hFinrank_VΔ,
        Finset.sum_congr rfl (fun σ hσ => by rw [hRelRk_T σ hσ]),
        Finset.sum_union hDisj_01_2, Finset.sum_union hDisj_01_int] at hZas_T
    have hSumT0 : (∑ σ ∈ F₀_int, (-1 : ℤ) ^ (arrRank planes σ)) = (F₀_int.card : ℤ) := by
      have hc : ∀ σ ∈ F₀_int, (-1 : ℤ) ^ (arrRank planes σ) = 1 := fun σ hσ => by
        rw [(hFiltDec.mp (hFiltDec.mp hσ).1).2.1]; norm_num
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hSumT1 : (∑ σ ∈ F₁_int, (-1 : ℤ) ^ (arrRank planes σ)) = -(F₁_int.card : ℤ) := by
      have hc : ∀ σ ∈ F₁_int, (-1 : ℤ) ^ (arrRank planes σ) = -1 := fun σ hσ => by
        rw [(hFiltDec.mp (hFiltDec.mp hσ).1).2.1]; norm_num
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]; ring
    have hSumT2 : (∑ σ ∈ F₂, (-1 : ℤ) ^ (arrRank planes σ)) = (F₂.card : ℤ) := by
      have hc : ∀ σ ∈ F₂, (-1 : ℤ) ^ (arrRank planes σ) = 1 := fun σ hσ => by
        rw [(hFiltDec.mp hσ).2.1]; norm_num
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hSumT0, hSumT1, hSumT2] at hZas_T
    have hSevenStrata : ∀ y ∈ annTriSet Δ,
        y = a ∨ y = b ∨ y = c ∨
        y ∈ openSegment ℝ a b ∨ y ∈ openSegment ℝ b c ∨ y ∈ openSegment ℝ c a ∨
        y ∈ T_open := by
      intro y hy
      obtain ⟨hny, h1, h2, h3⟩ := (hDualIff y).2.mp hy
      rcases eq_or_lt_of_le h1 with heq1 | hlt1 <;>
        rcases eq_or_lt_of_le h2 with heq2 | hlt2 <;>
        rcases eq_or_lt_of_le h3 with heq3 | hlt3
      · exfalso
        have hy_ab : y ∈ segment ℝ a b := (hSegIff y hy).1.mpr heq1
        rw [segment_eq_image] at hy_ab
        rcases hy_ab with ⟨θ, _, rfl⟩
        dsimp only at heq2 heq3
        rw [inner_add_right, inner_smul_right, inner_smul_right] at heq2 heq3
        have hθ1 : θ = 1 := by nlinarith [he₂_a_lt]
        rw [hθ1] at heq3; linarith [he₃_b_lt]
      · right; left
        have hy_ab : y ∈ segment ℝ a b := (hSegIff y hy).1.mpr heq1
        rw [segment_eq_image] at hy_ab
        rcases hy_ab with ⟨θ, _, rfl⟩
        dsimp only at heq2 ⊢
        rw [inner_add_right, inner_smul_right, inner_smul_right] at heq2
        have hθ1 : θ = 1 := by nlinarith [he₂_a_lt]
        rw [hθ1]; simp
      · left
        have hy_ab : y ∈ segment ℝ a b := (hSegIff y hy).1.mpr heq1
        rw [segment_eq_image] at hy_ab
        rcases hy_ab with ⟨θ, _, rfl⟩
        dsimp only at heq3 ⊢
        rw [inner_add_right, inner_smul_right, inner_smul_right, he₃_a] at heq3
        have hθ0 : θ = 0 := by nlinarith [he₃_b_lt]
        rw [hθ0]; simp
      · right; right; right; left
        exact (hOpen_ab y).mpr ⟨hy, heq1, hlt2, hlt3⟩
      · right; right; left
        have hy_bc : y ∈ segment ℝ b c := (hSegIff y hy).2.1.mpr heq2
        rw [segment_eq_image] at hy_bc
        rcases hy_bc with ⟨θ, _, rfl⟩
        dsimp only at heq3 ⊢
        rw [inner_add_right, inner_smul_right, inner_smul_right] at heq3
        have hθ1 : θ = 1 := by nlinarith [he₃_b_lt]
        rw [hθ1]; simp
      · right; right; right; right; left
        exact (hOpen_bc y).mpr ⟨hy, heq2, hlt3, hlt1⟩
      · right; right; right; right; right; left
        exact (hOpen_ca y).mpr ⟨hy, heq3, hlt1, hlt2⟩
      · right; right; right; right; right; right
        exact ⟨hny, hlt1, hlt2, hlt3⟩
    let ν_a := arrPtSign planes a
    let ν_b := arrPtSign planes b
    let ν_c := arrPtSign planes c
    let F_cor : Finset (ArrSign planes.length) := {ν_a, ν_b, ν_c}
    let F₀_ab := F₀.filter (fun σ => @decide (arrBary planes R_box σ ∈ openSegment ℝ a b) (Classical.propDecidable _))
    let F₀_bc := F₀.filter (fun σ => @decide (arrBary planes R_box σ ∈ openSegment ℝ b c) (Classical.propDecidable _))
    let F₀_ca := F₀.filter (fun σ => @decide (arrBary planes R_box σ ∈ openSegment ℝ c a) (Classical.propDecidable _))
    let F₁_ab := F₁.filter (fun σ => @decide (arrBary planes R_box σ ∈ openSegment ℝ a b) (Classical.propDecidable _))
    let F₁_bc := F₁.filter (fun σ => @decide (arrBary planes R_box σ ∈ openSegment ℝ b c) (Classical.propDecidable _))
    let F₁_ca := F₁.filter (fun σ => @decide (arrBary planes R_box σ ∈ openSegment ℝ c a) (Classical.propDecidable _))
    obtain ⟨hνa_F0, hνa_b⟩ := hCornerRk0 a (by simp)
    obtain ⟨hνb_F0, hνb_b⟩ := hCornerRk0 b (by simp)
    obtain ⟨hνc_F0, hνc_b⟩ := hCornerRk0 c (by simp)
    have hCor_card : F_cor.card = 3 := by
      have hnab : ν_a ≠ ν_b := fun h => hab (by rw [← hνa_b, ← hνb_b]; exact congrArg (arrBary planes R_box) h)
      have hnbc : ν_b ≠ ν_c := fun h => hbc (by rw [← hνb_b, ← hνc_b]; exact congrArg (arrBary planes R_box) h)
      have hnca : ν_a ≠ ν_c := fun h => hca.symm (by rw [← hνa_b, ← hνc_b]; exact congrArg (arrBary planes R_box) h)
      dsimp [F_cor]
      rw [Finset.card_insert_of_notMem (by simp [hnab, hnca]), Finset.card_pair hnbc]
    have hBaryDisj : ∀ {y : R3},
        ¬ (y ∈ ({a, b, c} : Set R3) ∧ (y ∈ openSegment ℝ a b ∨ y ∈ openSegment ℝ b c ∨ y ∈ openSegment ℝ c a ∨ y ∈ T_open)) ∧
        ¬ (y ∈ openSegment ℝ a b ∧ (y ∈ openSegment ℝ b c ∨ y ∈ openSegment ℝ c a ∨ y ∈ T_open)) ∧
        ¬ (y ∈ openSegment ℝ b c ∧ (y ∈ openSegment ℝ c a ∨ y ∈ T_open)) ∧
        ¬ (y ∈ openSegment ℝ c a ∧ y ∈ T_open) := by
      intro y
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro ⟨hv, hrest⟩
        rcases hv with rfl | rfl | rfl
        · rcases hrest with ho | ho | ho | hT
          · linarith [((hOpen_ab a).mp ho).2.2.2, he₃_a]
          · linarith [((hOpen_bc a).mp ho).2.1, he₂_a_lt]
          · linarith [((hOpen_ca a).mp ho).2.2.1]
          · linarith [hT.2.1]
        · rcases hrest with ho | ho | ho | hT
          · linarith [((hOpen_ab b).mp ho).2.2.1]
          · linarith [((hOpen_bc b).mp ho).2.2.2, he₁_b]
          · linarith [((hOpen_ca b).mp ho).2.1, he₃_b_lt]
          · linarith [hT.2.2.1]
        · rcases hrest with ho | ho | ho | hT
          · linarith [((hOpen_ab c).mp ho).2.1, he₁_c_lt]
          · linarith [((hOpen_bc c).mp ho).2.2.1]
          · linarith [((hOpen_ca c).mp ho).2.2.2, he₂_c]
          · linarith [hT.2.2.2]
      · rintro ⟨ho1, ho2 | ho3 | hT⟩
        · linarith [((hOpen_ab y).mp ho1).2.2.1, ((hOpen_bc y).mp ho2).2.1]
        · linarith [((hOpen_ab y).mp ho1).2.2.2, ((hOpen_ca y).mp ho3).2.1]
        · linarith [((hOpen_ab y).mp ho1).2.1, hT.2.1]
      · rintro ⟨ho2, ho3 | hT⟩
        · linarith [((hOpen_bc y).mp ho2).2.2.1, ((hOpen_ca y).mp ho3).2.1]
        · linarith [((hOpen_bc y).mp ho2).2.1, hT.2.2.1]
      · rintro ⟨ho3, hT⟩
        linarith [((hOpen_ca y).mp ho3).2.1, hT.2.2.2]
    have hF0_part : F₀ = (((F_cor ∪ F₀_ab) ∪ F₀_bc) ∪ F₀_ca) ∪ F₀_int := by
      ext σ
      simp only [F_cor, F₀_ab, F₀_bc, F₀_ca, F₀_int, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_filter, @decide_eq_true_eq]
      constructor
      · intro hσ
        obtain ⟨hreal, _, hb_tri'⟩ := hFiltDec.mp hσ
        rcases hSevenStrata _ hb_tri' with hb | hb | hb | ho1 | ho2 | ho3 | hT
        · have hrel := hBaryRel σ hreal; rw [hb] at hrel
          left; left; left; left; left; exact hrel.2.symm
        · have hrel := hBaryRel σ hreal; rw [hb] at hrel
          left; left; left; left; right; left; exact hrel.2.symm
        · have hrel := hBaryRel σ hreal; rw [hb] at hrel
          left; left; left; left; right; right; exact hrel.2.symm
        · left; left; left; right; exact ⟨hσ, ho1⟩
        · left; left; right; exact ⟨hσ, ho2⟩
        · left; right; exact ⟨hσ, ho3⟩
        · right; exact ⟨hσ, hT⟩
      · rintro (((((rfl | rfl | rfl) | ⟨hσ, _⟩) | ⟨hσ, _⟩) | ⟨hσ, _⟩) | ⟨hσ, _⟩)
        · exact hνa_F0
        · exact hνb_F0
        · exact hνc_F0
        · exact hσ
        · exact hσ
        · exact hσ
        · exact hσ
    have hF0_card : F₀.card = 3 + F₀_ab.card + F₀_bc.card + F₀_ca.card + F₀_int.card := by
      have hInCorBary : ∀ σ ∈ F_cor, arrBary planes R_box σ ∈ ({a, b, c} : Set R3) := by
        rintro σ hσ; simp only [F_cor, Finset.mem_insert, Finset.mem_singleton] at hσ
        rcases hσ with rfl | rfl | rfl <;> simp [ν_a, ν_b, ν_c, hνa_b, hνb_b, hνc_b]
      have hd1 : Disjoint F_cor F₀_ab := Finset.disjoint_left.mpr fun σ hc1 ho =>
        hBaryDisj.1 ⟨hInCorBary σ hc1, Or.inl (hFiltDec.mp ho).2⟩
      have hd2 : Disjoint (F_cor ∪ F₀_ab) F₀_bc := Finset.disjoint_left.mpr fun σ hu ho2 => by
        have hb2 := (hFiltDec.mp ho2).2
        rcases Finset.mem_union.mp hu with hc1 | ho1
        · exact hBaryDisj.1 ⟨hInCorBary σ hc1, Or.inr (Or.inl hb2)⟩
        · exact hBaryDisj.2.1 ⟨(hFiltDec.mp ho1).2, Or.inl hb2⟩
      have hd3 : Disjoint ((F_cor ∪ F₀_ab) ∪ F₀_bc) F₀_ca := Finset.disjoint_left.mpr fun σ hu ho3 => by
        have hb3 := (hFiltDec.mp ho3).2
        rcases Finset.mem_union.mp hu with hu' | ho2
        · rcases Finset.mem_union.mp hu' with hc1 | ho1
          · exact hBaryDisj.1 ⟨hInCorBary σ hc1, Or.inr (Or.inr (Or.inl hb3))⟩
          · exact hBaryDisj.2.1 ⟨(hFiltDec.mp ho1).2, Or.inr (Or.inl hb3)⟩
        · exact hBaryDisj.2.2.1 ⟨(hFiltDec.mp ho2).2, Or.inl hb3⟩
      have hd4 : Disjoint (((F_cor ∪ F₀_ab) ∪ F₀_bc) ∪ F₀_ca) F₀_int :=
        Finset.disjoint_left.mpr fun σ hu hT => by
          have hbT := (hFiltDec.mp hT).2
          rcases Finset.mem_union.mp hu with hu' | ho3
          · rcases Finset.mem_union.mp hu' with hu'' | ho2
            · rcases Finset.mem_union.mp hu'' with hc1 | ho1
              · exact hBaryDisj.1 ⟨hInCorBary σ hc1, Or.inr (Or.inr (Or.inr hbT))⟩
              · exact hBaryDisj.2.1 ⟨(hFiltDec.mp ho1).2, Or.inr (Or.inr hbT)⟩
            · exact hBaryDisj.2.2.1 ⟨(hFiltDec.mp ho2).2, Or.inr hbT⟩
          · exact hBaryDisj.2.2.2 ⟨(hFiltDec.mp ho3).2, hbT⟩
      rw [hF0_part, Finset.card_union_of_disjoint hd4, Finset.card_union_of_disjoint hd3,
          Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hCor_card]
    have hF1_part : F₁ = ((F₁_ab ∪ F₁_bc) ∪ F₁_ca) ∪ F₁_int := by
      ext σ
      simp only [F₁_ab, F₁_bc, F₁_ca, F₁_int, Finset.mem_union, Finset.mem_filter, @decide_eq_true_eq]
      constructor
      · intro hσ
        obtain ⟨hreal, hrk1, hb_tri'⟩ := hFiltDec.mp hσ
        have hnot_cor : ∀ x ∈ ({a, b, c} : Set R3), arrBary planes R_box σ ≠ x := by
          intro x hx heq
          have hrel := hBaryRel σ hreal; rw [heq] at hrel
          have h0_in := (hCornerRk0 x hx).1
          have hrk0 := (hFiltDec.mp h0_in).2.1
          rw [hrel.2] at hrk0; omega
        rcases hSevenStrata _ hb_tri' with hb | hb | hb | ho1 | ho2 | ho3 | hT
        · exact False.elim (hnot_cor a (by simp) hb)
        · exact False.elim (hnot_cor b (by simp) hb)
        · exact False.elim (hnot_cor c (by simp) hb)
        · left; left; left; exact ⟨hσ, ho1⟩
        · left; left; right; exact ⟨hσ, ho2⟩
        · left; right; exact ⟨hσ, ho3⟩
        · right; exact ⟨hσ, hT⟩
      · rintro (((⟨hσ, _⟩ | ⟨hσ, _⟩) | ⟨hσ, _⟩) | ⟨hσ, _⟩) <;> exact hσ
    have hF1_card : F₁.card = F₁_ab.card + F₁_bc.card + F₁_ca.card + F₁_int.card := by
      have hd1 : Disjoint F₁_ab F₁_bc := Finset.disjoint_left.mpr fun σ ho1 ho2 =>
        hBaryDisj.2.1 ⟨(hFiltDec.mp ho1).2, Or.inl (hFiltDec.mp ho2).2⟩
      have hd2 : Disjoint (F₁_ab ∪ F₁_bc) F₁_ca := Finset.disjoint_left.mpr fun σ hu ho3 => by
        have hb3 := (hFiltDec.mp ho3).2
        rcases Finset.mem_union.mp hu with ho1 | ho2
        · exact hBaryDisj.2.1 ⟨(hFiltDec.mp ho1).2, Or.inr (Or.inl hb3)⟩
        · exact hBaryDisj.2.2.1 ⟨(hFiltDec.mp ho2).2, Or.inl hb3⟩
      have hd3 : Disjoint ((F₁_ab ∪ F₁_bc) ∪ F₁_ca) F₁_int := Finset.disjoint_left.mpr fun σ hu hT => by
        have hbT := (hFiltDec.mp hT).2
        rcases Finset.mem_union.mp hu with hu' | ho3
        · rcases Finset.mem_union.mp hu' with ho1 | ho2
          · exact hBaryDisj.2.1 ⟨(hFiltDec.mp ho1).2, Or.inr (Or.inr hbT)⟩
          · exact hBaryDisj.2.2.1 ⟨(hFiltDec.mp ho2).2, Or.inr hbT⟩
        · exact hBaryDisj.2.2.2 ⟨(hFiltDec.mp ho3).2, hbT⟩
      rw [hF1_part, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
          Finset.card_union_of_disjoint hd1]
    have hC8 : (F₀.card : ℤ) - (F₁.card : ℤ) + (F₂.card : ℤ) = 1 := by
      change F₁_ab.card = F₀_ab.card + 1 at hCard_ab
      change F₁_bc.card = F₀_bc.card + 1 at hCard_bc
      change F₁_ca.card = F₀_ca.card + 1 at hCard_ca
      have hZ : (F₀_int.card : ℤ) + -(F₁_int.card : ℤ) + (F₂.card : ℤ) = 1 := by
        simpa using hZas_T
      omega
    exact ⟨hFinrank_VΔ, ⟨hC1, hC2, hC3, hC4, hC5, hC8⟩⟩
  obtain ⟨hFinrank_VΔ, hC1, hC2, hC3, hC4, hC5, hC8⟩ := hPart2
  clear hMemFace hNonCol hZas
  have hPart3 :
      let F₀ := (arrRealizable planes R_box).filter (fun σ =>
        @decide (arrRank planes σ = 0 ∧ arrBary planes R_box σ ∈ annTriSet Δ)
          (Classical.propDecidable _))
      let F₁ := (arrRealizable planes R_box).filter (fun σ =>
        @decide (arrRank planes σ = 1 ∧ arrBary planes R_box σ ∈ annTriSet Δ)
          (Classical.propDecidable _))
      let F₂ := (arrRealizable planes R_box).filter (fun σ =>
        @decide (arrRank planes σ = 2 ∧ arrBary planes R_box σ ∈ annTriSet Δ)
          (Classical.propDecidable _))
      let bdryΔ := segment ℝ Δ.1 Δ.2.1 ∪ segment ℝ Δ.2.1 Δ.2.2 ∪ segment ℝ Δ.2.2 Δ.1
      (∀ τ₁ ∈ F₁,
        (arrBary planes R_box τ₁ ∈ bdryΔ →
          (F₂.filter (fun τ₂ => @decide (arrSignLe τ₁ τ₂) (Classical.propDecidable _))).card = 1) ∧
        (arrBary planes R_box τ₁ ∉ bdryΔ →
          (F₂.filter (fun τ₂ => @decide (arrSignLe τ₁ τ₂) (Classical.propDecidable _))).card = 2)) ∧
      (∀ τ₀ ∈ F₀, ∀ τ₂_a ∈ F₂, ∀ τ₂_b ∈ F₂,
        arrSignLe τ₀ τ₂_a → arrSignLe τ₀ τ₂_b →
        Relation.ReflTransGen (fun x y =>
          x ∈ F₂ ∧ y ∈ F₂ ∧ arrSignLe τ₀ x ∧ arrSignLe τ₀ y ∧
          ∃ τ₁ ∈ F₁, arrSignLe τ₀ τ₁ ∧ arrSignLe τ₁ x ∧ arrSignLe τ₁ y) τ₂_a τ₂_b) := by
    clear hC2 hC4 hC5 hC8
    have hFin3Cases : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    let a := Δ.1
    let b := Δ.2.1
    let c := Δ.2.2
    dsimp only at hTriBasis hPlanes hFinrank_VΔ
    generalize he₁_def : -crossR3 (crossR3 (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1)) (Δ.2.1 - Δ.1) = e₁ at hTriBasis hPlanes
    generalize he₂_def : -crossR3 (crossR3 (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1)) (Δ.2.2 - Δ.2.1) = e₂ at hTriBasis hPlanes
    generalize he₃_def : -crossR3 (crossR3 (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1)) (Δ.1 - Δ.2.2) = e₃ at hTriBasis hPlanes
    generalize hn_def : crossR3 (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1) = n at hTriBasis hPlanes hFinrank_VΔ
    clear he₁_def he₂_def he₃_def hn_def
    obtain ⟨hn_pos, hn_ne, he₁_ne, he₂_ne, he₃_ne, hn_e₁, hn_e₂, hn_e₃, _, hDualIff, hSegIff⟩ :=
      hTriBasis
    change 0 < inner ℝ n n at hn_pos
    change e₁ ≠ 0 at he₁_ne
    change e₂ ≠ 0 at he₂_ne
    change e₃ ≠ 0 at he₃_ne
    change inner ℝ n e₁ = 0 at hn_e₁
    change inner ℝ n e₂ = 0 at hn_e₂
    change inner ℝ n e₃ = 0 at hn_e₃
    have hFiltDec : ∀ {s : Finset (ArrSign planes.length)} {P : ArrSign planes.length → Prop}
        {x : ArrSign planes.length},
        x ∈ s.filter (fun y => @decide (P y) (Classical.propDecidable _)) ↔ x ∈ s ∧ P x := by
      intros; simp only [Finset.mem_filter, @decide_eq_true_eq]
    have hDecIff : ∀ (P : Prop), @decide P (Classical.propDecidable P) = true ↔ P :=
      fun P => iff_of_eq (@decide_eq_true_eq P (Classical.propDecidable P))
    have hSign0 : ∀ (y : R3) (i : Fin planes.length),
        arrPtSign planes y i = 0 ↔ inner ℝ (planes[i.val]'i.isLt).1 y < (planes[i.val]'i.isLt).2 := by
      intro y i; dsimp [arrPtSign]; split_ifs with h1 h2 <;> simp [h1]
    have hSign1 : ∀ (y : R3) (i : Fin planes.length),
        arrPtSign planes y i = 1 ↔ inner ℝ (planes[i.val]'i.isLt).1 y = (planes[i.val]'i.isLt).2 := by
      intro y i; dsimp [arrPtSign]; split_ifs with h1 h2
      · exact ⟨fun h => by exfalso; revert h; decide, fun heq => by linarith⟩
      · simp [h2]
      · exact ⟨fun h => by exfalso; revert h; decide, fun heq => False.elim (h2 heq)⟩
    have hSign2 : ∀ (y : R3) (i : Fin planes.length),
        arrPtSign planes y i = 2 ↔ (planes[i.val]'i.isLt).2 < inner ℝ (planes[i.val]'i.isLt).1 y := by
      intro y i; dsimp [arrPtSign]; split_ifs with h1 h2
      · exact ⟨fun h => by exfalso; revert h; decide, fun hgt => by linarith⟩
      · exact ⟨fun h => by exfalso; revert h; decide, fun hgt => by linarith⟩
      · refine ⟨fun _ => ?_, fun _ => rfl⟩
        rcases lt_trichotomy (inner ℝ (planes[i.val]'i.isLt).1 y) (planes[i.val]'i.isLt).2 with hlt | heq | hgt
        · exact False.elim (h1 hlt)
        · exact False.elim (h2 heq)
        · exact hgt
    have hOpenSubClosed : openCube3 R_box ⊆ closedCube3 R_box :=
      fun _ hx i => le_of_lt (hx i)
    have hTriSubClosed : annTriSet Δ ⊆ closedCube3 R_box :=
      hInBox.trans hOpenSubClosed
    obtain ⟨in_idx, hin_lt, hin_eq⟩ := List.mem_iff_getElem.mp hPlanes.1
    obtain ⟨i1_idx, hi1_lt, hi1_eq⟩ := List.mem_iff_getElem.mp hPlanes.2.1
    obtain ⟨i2_idx, hi2_lt, hi2_eq⟩ := List.mem_iff_getElem.mp hPlanes.2.2.1
    obtain ⟨i3_idx, hi3_lt, hi3_eq⟩ := List.mem_iff_getElem.mp hPlanes.2.2.2
    let i_n : Fin planes.length := ⟨in_idx, hin_lt⟩
    let i_1 : Fin planes.length := ⟨i1_idx, hi1_lt⟩
    let i_2 : Fin planes.length := ⟨i2_idx, hi2_lt⟩
    let i_3 : Fin planes.length := ⟨i3_idx, hi3_lt⟩
    have hpi_n : planes[i_n.val]'i_n.isLt = (n, inner ℝ n a) := hin_eq
    have hpi_1 : planes[i_1.val]'i_1.isLt = (e₁, inner ℝ e₁ a) := hi1_eq
    have hpi_2 : planes[i_2.val]'i_2.isLt = (e₂, inner ℝ e₂ b) := hi2_eq
    have hpi_3 : planes[i_3.val]'i_3.isLt = (e₃, inner ℝ e₃ c) := hi3_eq
    let V_Δ : Submodule ℝ R3 := {
      carrier := {v : R3 | inner ℝ n v = 0}
      add_mem' := fun {x y} hx hy => by rw [Set.mem_setOf_eq, inner_add_right, hx, hy, add_zero]
      zero_mem' := by rw [Set.mem_setOf_eq, inner_zero_right]
      smul_mem' := fun r {x} hx => by rw [Set.mem_setOf_eq, inner_smul_right, hx, mul_zero]
    }
    change Module.finrank ℝ ↥V_Δ = 2 at hFinrank_VΔ
    let bdryΔ := segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c a
    let T_open : Set R3 := {y : R3 |
      inner ℝ n y = inner ℝ n a ∧
      inner ℝ e₁ y < inner ℝ e₁ a ∧
      inner ℝ e₂ y < inner ℝ e₂ b ∧
      inner ℝ e₃ y < inner ℝ e₃ c}
    have hTopen_iff : ∀ y : R3, y ∈ T_open ↔ y ∈ annTriSet Δ ∧ y ∉ bdryΔ := by
      intro y
      constructor
      · rintro ⟨hny, he1, he2, he3⟩
        have hy_tri : y ∈ annTriSet Δ :=
          (hDualIff y).2.mpr ⟨hny, le_of_lt he1, le_of_lt he2, le_of_lt he3⟩
        refine ⟨hy_tri, ?_⟩
        rintro ((hab' | hbc') | hca')
        · linarith [(hSegIff y hy_tri).1.mp hab']
        · linarith [(hSegIff y hy_tri).2.1.mp hbc']
        · linarith [(hSegIff y hy_tri).2.2.mp hca']
      · rintro ⟨hy_tri, hy_nb⟩
        obtain ⟨hny, he1, he2, he3⟩ := (hDualIff y).2.mp hy_tri
        refine ⟨hny, ?_, ?_, ?_⟩
        · exact lt_of_le_of_ne he1 (fun h => hy_nb (Or.inl (Or.inl ((hSegIff y hy_tri).1.mpr h))))
        · exact lt_of_le_of_ne he2 (fun h => hy_nb (Or.inl (Or.inr ((hSegIff y hy_tri).2.1.mpr h))))
        · exact lt_of_le_of_ne he3 (fun h => hy_nb (Or.inr ((hSegIff y hy_tri).2.2.mpr h)))
    have hTriOfSameSign : ∀ {y z : R3}, y ∈ annTriSet Δ →
        arrPtSign planes z = arrPtSign planes y → z ∈ annTriSet Δ := by
      intro y z hy hEq
      obtain ⟨hny, he1y, he2y, he3y⟩ := (hDualIff y).2.mp hy
      have hsn : arrPtSign planes z i_n = 1 := by
        rw [congrFun hEq i_n]; exact (hSign1 y i_n).mpr (by simpa [hpi_n] using hny)
      have hs1 : arrPtSign planes z i_1 ≠ 2 := by
        rw [congrFun hEq i_1]; intro h2
        have hgt := (hSign2 y i_1).mp h2; rw [hpi_1] at hgt; linarith
      have hs2 : arrPtSign planes z i_2 ≠ 2 := by
        rw [congrFun hEq i_2]; intro h2
        have hgt := (hSign2 y i_2).mp h2; rw [hpi_2] at hgt; linarith
      have hs3 : arrPtSign planes z i_3 ≠ 2 := by
        rw [congrFun hEq i_3]; intro h2
        have hgt := (hSign2 y i_3).mp h2; rw [hpi_3] at hgt; linarith
      refine (hDualIff z).2.mpr ⟨?_, ?_, ?_, ?_⟩
      · have := (hSign1 z i_n).mp hsn; rwa [hpi_n] at this
      · by_contra hgt; push_neg at hgt
        exact hs1 ((hSign2 z i_1).mpr (by rw [hpi_1]; exact hgt))
      · by_contra hgt; push_neg at hgt
        exact hs2 ((hSign2 z i_2).mpr (by rw [hpi_2]; exact hgt))
      · by_contra hgt; push_neg at hgt
        exact hs3 ((hSign2 z i_3).mpr (by rw [hpi_3]; exact hgt))
    have hTopen_conv : Convex ℝ T_open := by
      intro x hx y hy α β hα hβ hαβ
      rcases eq_or_lt_of_le hα with rfl | hα_pos
      · have hβ1 : β = 1 := by linarith
        subst hβ1; simp [hy]
      · rcases eq_or_lt_of_le hβ with rfl | hβ_pos
        · have hα1 : a = a ∧ α = 1 := ⟨rfl, by linarith⟩
          rw [hα1.2]; simp [hx]
        · refine ⟨?_, ?_, ?_, ?_⟩
          · rw [inner_add_right, inner_smul_right, inner_smul_right, hx.1, hy.1]
            calc α * inner ℝ n a + β * inner ℝ n a = (α + β) * inner ℝ n a := by ring
              _ = inner ℝ n a := by rw [hαβ, one_mul]
          · rw [inner_add_right, inner_smul_right, inner_smul_right]
            calc α * inner ℝ e₁ x + β * inner ℝ e₁ y
                < α * inner ℝ e₁ a + β * inner ℝ e₁ a := by nlinarith [hx.2.1, hy.2.1]
              _ = inner ℝ e₁ a := by rw [← add_mul, hαβ, one_mul]
          · rw [inner_add_right, inner_smul_right, inner_smul_right]
            calc α * inner ℝ e₂ x + β * inner ℝ e₂ y
                < α * inner ℝ e₂ b + β * inner ℝ e₂ b := by nlinarith [hx.2.2.1, hy.2.2.1]
              _ = inner ℝ e₂ b := by rw [← add_mul, hαβ, one_mul]
          · rw [inner_add_right, inner_smul_right, inner_smul_right]
            calc α * inner ℝ e₃ x + β * inner ℝ e₃ y
                < α * inner ℝ e₃ c + β * inner ℝ e₃ c := by nlinarith [hx.2.2.2, hy.2.2.2]
              _ = inner ℝ e₃ c := by rw [← add_mul, hαβ, one_mul]
    let F₀ := (arrRealizable planes R_box).filter (fun σ =>
      @decide (arrRank planes σ = 0 ∧ arrBary planes R_box σ ∈ annTriSet Δ)
        (Classical.propDecidable _))
    let F₁ := (arrRealizable planes R_box).filter (fun σ =>
      @decide (arrRank planes σ = 1 ∧ arrBary planes R_box σ ∈ annTriSet Δ)
        (Classical.propDecidable _))
    let F₂ := (arrRealizable planes R_box).filter (fun σ =>
      @decide (arrRank planes σ = 2 ∧ arrBary planes R_box σ ∈ annTriSet Δ)
        (Classical.propDecidable _))
    have hF2_dir : ∀ τ₂ ∈ F₂, arrDirSubmod planes τ₂ = V_Δ := by
      intro τ₂ hτ₂
      obtain ⟨hreal, hrk2, hb_tri'⟩ := hFiltDec.mp hτ₂
      have hσ_n : τ₂ i_n = 1 := by
        rw [← (hBaryRel τ₂ hreal).2]
        exact (hSign1 _ i_n).mpr (by rw [hpi_n]; exact ((hDualIff _).2.mp hb_tri').1)
      have hle : arrDirSubmod planes τ₂ ≤ V_Δ := fun v hv => by
        change inner ℝ n v = 0
        have hvn := hv i_n hσ_n; rwa [hpi_n] at hvn
      exact Submodule.eq_of_le_of_finrank_eq hle (hrk2.trans hFinrank_VΔ.symm)
    have hOpenChord : ∀ {σ τ : ArrSign planes.length} {p q : R3} {t : ℝ},
        arrSignLe σ τ → arrPtSign planes p = σ → arrPtSign planes q = τ →
        0 < t → t < 1 → arrPtSign planes ((1 - t) • p + t • q) = τ := by
      intro σ τ p q t hle hp hq ht0 ht1
      funext i
      let p_i := planes[i.val]'i.isLt
      have hlin : inner ℝ p_i.1 ((1 - t) • p + t • q) =
          (1 - t) * inner ℝ p_i.1 p + t * inner ℝ p_i.1 q := by
        rw [inner_add_right, inner_smul_right, inner_smul_right]
      have hpi_s : arrPtSign planes p i = σ i := congrFun hp i
      have hqi_s : arrPtSign planes q i = τ i := congrFun hq i
      rcases hle i with hsame | hs1
      · rw [hsame] at hpi_s
        rcases hFin3Cases (τ i) with h0 | h1 | h2
        · rw [h0] at hpi_s hqi_s ⊢
          have hl1 := (hSign0 p i).mp hpi_s
          have hl2 := (hSign0 q i).mp hqi_s
          exact (hSign0 _ i).mpr (by change inner ℝ p_i.1 _ < p_i.2; rw [hlin]; nlinarith)
        · rw [h1] at hpi_s hqi_s ⊢
          have hl1 := (hSign1 p i).mp hpi_s
          have hl2 := (hSign1 q i).mp hqi_s
          exact (hSign1 _ i).mpr (by
            change inner ℝ p_i.1 _ = p_i.2
            rw [hlin, hl1, hl2]; ring)
        · rw [h2] at hpi_s hqi_s ⊢
          have hl1 := (hSign2 p i).mp hpi_s
          have hl2 := (hSign2 q i).mp hqi_s
          exact (hSign2 _ i).mpr (by change p_i.2 < inner ℝ p_i.1 _; rw [hlin]; nlinarith)
      · rw [hs1] at hpi_s
        have hlp : inner ℝ p_i.1 p = p_i.2 := (hSign1 p i).mp hpi_s
        rcases hFin3Cases (τ i) with h0 | h1 | h2
        · rw [h0] at hqi_s ⊢
          have hlq := (hSign0 q i).mp hqi_s
          exact (hSign0 _ i).mpr (by change inner ℝ p_i.1 _ < p_i.2; rw [hlin, hlp]; nlinarith)
        · rw [h1] at hqi_s ⊢
          have hlq := (hSign1 q i).mp hqi_s
          exact (hSign1 _ i).mpr (by change inner ℝ p_i.1 _ = p_i.2; rw [hlin, hlp, hlq]; ring)
        · rw [h2] at hqi_s ⊢
          have hlq := (hSign2 q i).mp hqi_s
          exact (hSign2 _ i).mpr (by change p_i.2 < inner ℝ p_i.1 _; rw [hlin, hlp]; nlinarith)
    have hCrossInPlane : ∀ d : R3, inner ℝ n d = 0 → d ≠ 0 →
        let w := crossR3 n d
        inner ℝ n w = 0 ∧
        inner ℝ d w = 0 ∧
        0 < inner ℝ w w ∧
        (∀ v : R3, inner ℝ n v = 0 →
          inner ℝ w w • v = (inner ℝ n n * inner ℝ d v) • d + (inner ℝ w v) • w) := by
      intro d hnd hd_ne
      intro w
      obtain ⟨hnw, hdw, hww, _⟩ := hCrossProps n d 0
      change inner ℝ n w = 0 at hnw
      change inner ℝ d w = 0 at hdw
      change inner ℝ w w = inner ℝ n n * inner ℝ d d - (inner ℝ n d) ^ 2 at hww
      have hdd_pos : 0 < inner ℝ d d :=
        lt_of_le_of_ne real_inner_self_nonneg (fun h => hd_ne (inner_self_eq_zero.mp h.symm))
      have hww_pos : 0 < inner ℝ w w := by
        rw [hww, hnd]; nlinarith
      refine ⟨hnw, hdw, hww_pos, ?_⟩
      intro v hnv
      have h4 := (hCrossProps n d v).2.2.2
      change (inner ℝ n n * inner ℝ w w) • v =
        (inner ℝ w w * inner ℝ n v) • n +
        inner ℝ ((inner ℝ n n) • d - (inner ℝ n d) • n) v • ((inner ℝ n n) • d - (inner ℝ n d) • n) +
        (inner ℝ n n * inner ℝ w v) • w at h4
      rw [hnd, hnv, mul_zero, zero_smul, zero_add, sub_zero, inner_smul_left, RCLike.conj_to_real] at h4
      have h5 : (inner ℝ n n) • (inner ℝ w w • v) =
          (inner ℝ n n) • ((inner ℝ n n * inner ℝ d v) • d + (inner ℝ w v) • w) := by
        rw [smul_smul, h4, smul_add, smul_smul, smul_smul, smul_smul]
        congr 2 <;> ring
      have h6 := congrArg ((inner ℝ n n)⁻¹ • ·) h5
      rwa [inv_smul_smul₀ (ne_of_gt hn_pos), inv_smul_smul₀ (ne_of_gt hn_pos)] at h6
    clear hCrossProps
    have hC6 : ∀ τ₁ ∈ F₁,
        (arrBary planes R_box τ₁ ∈ bdryΔ →
          (F₂.filter (fun τ₂ => @decide (arrSignLe τ₁ τ₂) (Classical.propDecidable _))).card = 1) ∧
        (arrBary planes R_box τ₁ ∉ bdryΔ →
          (F₂.filter (fun τ₂ => @decide (arrSignLe τ₁ τ₂) (Classical.propDecidable _))).card = 2) := by
      intro τ₁ hτ₁_F1
      obtain ⟨hτ₁_real, hτ₁_rk1, hp₁_tri⟩ := hFiltDec.mp hτ₁_F1
      obtain ⟨p₁, hp₁_eq⟩ : ∃ p₁ : R3, arrBary planes R_box τ₁ = p₁ := ⟨_, rfl⟩
      have hp₁_rel : p₁ ∈ arrRelInt planes R_box τ₁ := hp₁_eq ▸ hBaryRel τ₁ hτ₁_real
      rw [hp₁_eq] at hp₁_tri ⊢
      clear hp₁_eq
      have hτ₁_n : τ₁ i_n = 1 := by
        rw [← hp₁_rel.2]
        exact (hSign1 p₁ i_n).mpr (by rw [hpi_n]; exact ((hDualIff p₁).2.mp hp₁_tri).1)
      obtain ⟨⟨d₁, hd₁_sub⟩, hd₁_sub_ne, hd₁_span⟩ := finrank_eq_one_iff'.mp hτ₁_rk1
      have hd₁_ne : d₁ ≠ 0 := fun h0 => hd₁_sub_ne (Subtype.ext h0)
      have hd₁_n : inner ℝ n d₁ = 0 := by have := hd₁_sub i_n hτ₁_n; rwa [hpi_n] at this
      obtain ⟨hn_wp, hd₁_wp, hwp_pos, hExp_wp⟩ := hCrossInPlane d₁ hd₁_n hd₁_ne
      generalize hwp_eq : crossR3 n d₁ = w_p at hn_wp hd₁_wp hwp_pos hExp_wp
      clear hwp_eq
      obtain ⟨ε₁, hε₁_pos, hε₁_le, _⟩ := hLocalBall τ₁ hτ₁_real p₁ hp₁_rel
      have hs₀_ex : ∃ s₀ : ℝ, 0 < s₀ ∧
          (∀ c_s : ℝ, |c_s| < s₀ →
            p₁ + c_s • w_p ∈ Metric.ball p₁ ε₁ ∧ p₁ + c_s • w_p ∈ openCube3 R_box) ∧
          (p₁ ∈ T_open →
            s₀ ≤ min (min ((inner ℝ e₁ a - inner ℝ e₁ p₁) / (2 * (‖e₁‖ * ‖w_p‖ + 1)))
                          ((inner ℝ e₂ b - inner ℝ e₂ p₁) / (2 * (‖e₂‖ * ‖w_p‖ + 1))))
                     ((inner ℝ e₃ c - inner ℝ e₃ p₁) / (2 * (‖e₃‖ * ‖w_p‖ + 1)))) := by
        have hp₁_openBox : p₁ ∈ openCube3 R_box := hInBox hp₁_tri
        let gap_box : ℝ := min (min (R_box - |p₁ 0|) (R_box - |p₁ 1|)) (R_box - |p₁ 2|)
        have hgap_pos : 0 < gap_box :=
          lt_min (lt_min (by linarith [hp₁_openBox 0]) (by linarith [hp₁_openBox 1]))
            (by linarith [hp₁_openBox 2])
        let r_base : ℝ := min (ε₁ / (2 * (‖w_p‖ + 1))) (gap_box / (2 * (‖w_p‖ + 1)))
        have hr_base_pos : 0 < r_base :=
          lt_min (div_pos hε₁_pos (by linarith [norm_nonneg w_p]))
            (div_pos hgap_pos (by linarith [norm_nonneg w_p]))
        let s₀ : ℝ :=
          if @decide (p₁ ∈ T_open) (Classical.propDecidable _) then
            min r_base
              (min (min ((inner ℝ e₁ a - inner ℝ e₁ p₁) / (2 * (‖e₁‖ * ‖w_p‖ + 1)))
                        ((inner ℝ e₂ b - inner ℝ e₂ p₁) / (2 * (‖e₂‖ * ‖w_p‖ + 1))))
                   ((inner ℝ e₃ c - inner ℝ e₃ p₁) / (2 * (‖e₃‖ * ‖w_p‖ + 1))))
          else r_base
        have hs₀_pos : 0 < s₀ := by
          dsimp [s₀]; split_ifs with hT
          · have hpT : p₁ ∈ T_open := (hDecIff _).mp hT
            exact lt_min hr_base_pos (lt_min (lt_min
              (div_pos (by linarith [hpT.2.1]) (by nlinarith [norm_nonneg e₁, norm_nonneg w_p]))
              (div_pos (by linarith [hpT.2.2.1]) (by nlinarith [norm_nonneg e₂, norm_nonneg w_p])))
              (div_pos (by linarith [hpT.2.2.2]) (by nlinarith [norm_nonneg e₃, norm_nonneg w_p])))
          · exact hr_base_pos
        have hs₀_le_base : s₀ ≤ r_base := by
          dsimp [s₀]; split_ifs
          · exact min_le_left _ _
          · exact le_rfl
        refine ⟨s₀, hs₀_pos, ?_, ?_⟩
        · intro c_s hcs
          have hcs_base : |c_s| < r_base := lt_of_lt_of_le hcs hs₀_le_base
          have hden : 0 < 2 * (‖w_p‖ + 1) := by linarith [norm_nonneg w_p]
          have hmul1 : |c_s| * (2 * (‖w_p‖ + 1)) < ε₁ :=
            (lt_div_iff₀ hden).mp (lt_of_lt_of_le hcs_base (min_le_left _ _))
          have hmul2 : |c_s| * (2 * (‖w_p‖ + 1)) < gap_box :=
            (lt_div_iff₀ hden).mp (lt_of_lt_of_le hcs_base (min_le_right _ _))
          have hnorm_cw : ‖c_s • w_p‖ ≤ |c_s| * ‖w_p‖ := by
            rw [norm_smul, Real.norm_eq_abs]
          refine ⟨?_, ?_⟩
          · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
            nlinarith [abs_nonneg c_s, norm_nonneg w_p]
          · intro j
            have hcw_gap : ‖c_s • w_p‖ < gap_box := by nlinarith [abs_nonneg c_s, norm_nonneg w_p]
            have hg0 : gap_box ≤ R_box - |p₁ 0| := (min_le_left _ _).trans (min_le_left _ _)
            have hg1 : gap_box ≤ R_box - |p₁ 1| := (min_le_left _ _).trans (min_le_right _ _)
            have hg2 : gap_box ≤ R_box - |p₁ 2| := min_le_right _ _
            change |p₁ j + (c_s • w_p) j| < R_box
            fin_cases j
            · change |p₁ 0 + (c_s • w_p) 0| < R_box
              have hc0 : |(c_s • w_p) 0| ≤ ‖c_s • w_p‖ := by
                simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (c_s • w_p) 0
              linarith [abs_add_le (p₁ 0) ((c_s • w_p) 0)]
            · change |p₁ 1 + (c_s • w_p) 1| < R_box
              have hc1 : |(c_s • w_p) 1| ≤ ‖c_s • w_p‖ := by
                simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (c_s • w_p) 1
              linarith [abs_add_le (p₁ 1) ((c_s • w_p) 1)]
            · change |p₁ 2 + (c_s • w_p) 2| < R_box
              have hc2 : |(c_s • w_p) 2| ≤ ‖c_s • w_p‖ := by
                simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (c_s • w_p) 2
              linarith [abs_add_le (p₁ 2) ((c_s • w_p) 2)]
        · intro hpT
          dsimp [s₀]
          rw [if_pos ((hDecIff _).mpr hpT)]
          exact min_le_right _ _
      obtain ⟨s₀, hs₀_pos, hInBallBox, hs₀_T_fn⟩ := hs₀_ex
      let s_mid : ℝ := s₀ / 2
      have hsmid_pos : 0 < s_mid := by dsimp [s_mid]; linarith
      have hsmid_lt : s_mid < s₀ := by dsimp [s_mid]; linarith
      let τ_plus := arrPtSign planes (p₁ + s_mid • w_p)
      let τ_minus := arrPtSign planes (p₁ + (-s_mid) • w_p)
      have hRayConst : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
          ∀ s ∈ Set.Ioo (0 : ℝ) s₀,
            arrPtSign planes (p₁ + (sgn * s) • w_p) =
              arrPtSign planes (p₁ + (sgn * s_mid) • w_p) := by
        intro sgn hsgn s ⟨hs0, hs1⟩
        have habs_sgn : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
        have h1 := hInBallBox (sgn * s) (by rw [abs_mul, habs_sgn, one_mul, abs_of_pos hs0]; exact hs1)
        have h2 := hInBallBox (sgn * s_mid)
          (by rw [abs_mul, habs_sgn, one_mul, abs_of_pos hsmid_pos]; exact hsmid_lt)
        have hle_s := hε₁_le _ ⟨h1.1, hOpenSubClosed h1.2⟩
        have hle_m := hε₁_le _ ⟨h2.1, hOpenSubClosed h2.2⟩
        funext i
        by_cases hi1 : τ₁ i = 1
        · let p_i := planes[i.val]'i.isLt
          have hp1_eq : inner ℝ p_i.1 p₁ = p_i.2 :=
            (hSign1 p₁ i).mp ((congrFun hp₁_rel.2 i).trans hi1)
          have hval : ∀ r : ℝ, inner ℝ p_i.1 (p₁ + (sgn * r) • w_p) =
              p_i.2 + r * (sgn * inner ℝ p_i.1 w_p) := by
            intro r; rw [inner_add_right, inner_smul_right, hp1_eq]; ring
          rcases lt_trichotomy (sgn * inner ℝ p_i.1 w_p) 0 with hlt | heq | hgt
          · have ha := (hSign0 (p₁ + (sgn * s) • w_p) i).mpr
              (by change inner ℝ p_i.1 _ < p_i.2; rw [hval]; linarith [mul_neg_of_pos_of_neg hs0 hlt])
            have hb := (hSign0 (p₁ + (sgn * s_mid) • w_p) i).mpr
              (by change inner ℝ p_i.1 _ < p_i.2; rw [hval]; linarith [mul_neg_of_pos_of_neg hsmid_pos hlt])
            exact ha.trans hb.symm
          · have ha := (hSign1 (p₁ + (sgn * s) • w_p) i).mpr
              (by change inner ℝ p_i.1 _ = p_i.2; rw [hval, heq]; ring)
            have hb := (hSign1 (p₁ + (sgn * s_mid) • w_p) i).mpr
              (by change inner ℝ p_i.1 _ = p_i.2; rw [hval, heq]; ring)
            exact ha.trans hb.symm
          · have ha := (hSign2 (p₁ + (sgn * s) • w_p) i).mpr
              (by change p_i.2 < inner ℝ p_i.1 _; rw [hval]; linarith [mul_pos hs0 hgt])
            have hb := (hSign2 (p₁ + (sgn * s_mid) • w_p) i).mpr
              (by change p_i.2 < inner ℝ p_i.1 _; rw [hval]; linarith [mul_pos hsmid_pos hgt])
            exact ha.trans hb.symm
        · have ha : τ₁ i = arrPtSign planes (p₁ + (sgn * s) • w_p) i :=
            (hle_s i).resolve_right hi1
          have hb : τ₁ i = arrPtSign planes (p₁ + (sgn * s_mid) • w_p) i :=
            (hle_m i).resolve_right hi1
          exact ha.symm.trans hb
      have hPlus_ne_Minus : τ_plus ≠ τ_minus := by
        have hNotIn : w_p ∉ arrDirSubmod planes τ₁ := by
          intro hwp_in
          rcases hd₁_span ⟨w_p, hwp_in⟩ with ⟨c_val, hc_eq⟩
          have hc_val : c_val • d₁ = w_p := congrArg Subtype.val hc_eq
          have h0 : inner ℝ w_p w_p = 0 := by
            calc inner ℝ w_p w_p = inner ℝ (c_val • d₁) w_p := by rw [hc_val]
              _ = c_val * inner ℝ d₁ w_p := inner_smul_left _ _ _
              _ = 0 := by rw [hd₁_wp, mul_zero]
          linarith
        have hExIdx : ∃ i : Fin planes.length, τ₁ i = 1 ∧
            inner ℝ (planes[i.val]'i.isLt).1 w_p ≠ 0 := by
          by_contra hAll; push_neg at hAll
          exact hNotIn hAll
        rcases hExIdx with ⟨i_star, hi_star1, hi_star_ne⟩
        intro hEq_pm
        have h_at := congrFun hEq_pm i_star
        let p_is := planes[i_star.val]'i_star.isLt
        have hp_is : inner ℝ p_is.1 p₁ = p_is.2 :=
          (hSign1 p₁ i_star).mp ((congrFun hp₁_rel.2 i_star).trans hi_star1)
        have hnsmid_lt : -s_mid < 0 := by linarith
        rcases lt_or_gt_of_ne hi_star_ne with hneg | hpos
        · have h0 : τ_plus i_star = 0 := (hSign0 _ i_star).mpr
            (by change inner ℝ p_is.1 (p₁ + s_mid • w_p) < p_is.2
                rw [inner_add_right, inner_smul_right, hp_is]
                linarith [mul_neg_of_pos_of_neg hsmid_pos hneg])
          have h2 : τ_minus i_star = 2 := (hSign2 _ i_star).mpr
            (by change p_is.2 < inner ℝ p_is.1 (p₁ + (-s_mid) • w_p)
                rw [inner_add_right, inner_smul_right, hp_is]
                linarith [mul_pos_of_neg_of_neg hnsmid_lt hneg])
          rw [h0, h2] at h_at; revert h_at; decide
        · have h2 : τ_plus i_star = 2 := (hSign2 _ i_star).mpr
            (by change p_is.2 < inner ℝ p_is.1 (p₁ + s_mid • w_p)
                rw [inner_add_right, inner_smul_right, hp_is]
                linarith [mul_pos hsmid_pos hpos])
          have h0 : τ_minus i_star = 0 := (hSign0 _ i_star).mpr
            (by change inner ℝ p_is.1 (p₁ + (-s_mid) • w_p) < p_is.2
                rw [inner_add_right, inner_smul_right, hp_is]
                linarith [mul_neg_of_neg_of_pos hnsmid_lt hpos])
          rw [h2, h0] at h_at; revert h_at; decide
      have hDir_pm : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
          V_Δ ≤ arrDirSubmod planes (arrPtSign planes (p₁ + (sgn * s_mid) • w_p)) := by
        intro sgn hsgn v hv i hi1
        have habs_sgn : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
        have hbb := hInBallBox (sgn * s_mid)
          (by rw [abs_mul, habs_sgn, one_mul, abs_of_pos hsmid_pos]; exact hsmid_lt)
        have hle_m := hε₁_le _ ⟨hbb.1, hOpenSubClosed hbb.2⟩
        have hτ1_i : τ₁ i = 1 := by
          rcases hle_m i with hsame | h1
          · exact hsame.trans hi1
          · exact h1
        let p_i := planes[i.val]'i.isLt
        have hp1_eq : inner ℝ p_i.1 p₁ = p_i.2 :=
          (hSign1 p₁ i).mp ((congrFun hp₁_rel.2 i).trans hτ1_i)
        have hmid_eq : inner ℝ p_i.1 (p₁ + (sgn * s_mid) • w_p) = p_i.2 :=
          (hSign1 _ i).mp hi1
        rw [inner_add_right, inner_smul_right, hp1_eq] at hmid_eq
        have hsgn_ne : sgn * s_mid ≠ 0 := by
          rcases hsgn with rfl | rfl <;> linarith
        have hwp_0 : inner ℝ p_i.1 w_p = 0 := by
          have hprod : (sgn * s_mid) * inner ℝ p_i.1 w_p = 0 := by linarith
          exact (mul_eq_zero.mp hprod).resolve_left hsgn_ne
        have hd1_0 : inner ℝ p_i.1 d₁ = 0 := hd₁_sub i hτ1_i
        have hexp := hExp_wp v hv
        have hin := congrArg (inner ℝ p_i.1) hexp
        rw [inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right, hd1_0, hwp_0] at hin
        have hprod0 : inner ℝ w_p w_p * inner ℝ p_i.1 v = 0 := by linarith
        exact (mul_eq_zero.mp hprod0).resolve_left (ne_of_gt hwp_pos)
      let S_above := F₂.filter (fun τ₂ => @decide (arrSignLe τ₁ τ₂) (Classical.propDecidable _))
      have hClassAbove : ∀ τ₂ ∈ S_above, τ₂ = τ_plus ∨ τ₂ = τ_minus := by
        intro τ₂ hτ₂_S
        obtain ⟨hτ₂_F2, hle_12⟩ := hFiltDec.mp hτ₂_S
        obtain ⟨hτ₂_real, hτ₂_rk2, hq_tri⟩ := hFiltDec.mp hτ₂_F2
        obtain ⟨q, hq_eq⟩ : ∃ q : R3, arrBary planes R_box τ₂ = q := ⟨_, rfl⟩
        have hq_rel : q ∈ arrRelInt planes R_box τ₂ := hq_eq ▸ hBaryRel τ₂ hτ₂_real
        rw [hq_eq] at hq_tri
        clear hq_eq
        have hqp_n : inner ℝ n (q - p₁) = 0 := by
          rw [inner_sub_right, ((hDualIff q).2.mp hq_tri).1, ((hDualIff p₁).2.mp hp₁_tri).1, sub_self]
        have hqp_ex : ∃ c_d μ : ℝ, q - p₁ = c_d • d₁ + μ • w_p := by
          let c_d : ℝ := (inner ℝ n n * inner ℝ d₁ (q - p₁)) / inner ℝ w_p w_p
          let μ : ℝ := inner ℝ w_p (q - p₁) / inner ℝ w_p w_p
          refine ⟨c_d, μ, ?_⟩
          have hexp := hExp_wp (q - p₁) hqp_n
          have hsc := congrArg ((inner ℝ w_p w_p)⁻¹ • ·) hexp
          rw [inv_smul_smul₀ (ne_of_gt hwp_pos), smul_add, smul_smul, smul_smul] at hsc
          rw [hsc]; dsimp [c_d, μ]
          congr 2 <;> ring
        obtain ⟨c_d, μ, hqp_decomp⟩ := hqp_ex
        have hμ_ne : μ ≠ 0 := by
          intro hμ0
          have hne_12 : τ₁ ≠ τ₂ := fun h => by rw [h] at hτ₁_rk1; omega
          have hExDiff : ∃ j : Fin planes.length, τ₁ j = 1 ∧ τ₂ j ≠ 1 := by
            by_contra hAll; push_neg at hAll
            apply hne_12; funext j
            rcases hle_12 j with hsame | h1
            · exact hsame
            · exact h1.trans (hAll j h1).symm
          rcases hExDiff with ⟨j, hj1, hj2_ne⟩
          have hqp_d1 : q - p₁ = c_d • d₁ := by rw [hqp_decomp, hμ0, zero_smul, add_zero]
          have hqj : inner ℝ (planes[j.val]'j.isLt).1 q = (planes[j.val]'j.isLt).2 := by
            have hpj : inner ℝ (planes[j.val]'j.isLt).1 p₁ = (planes[j.val]'j.isLt).2 :=
              (hSign1 p₁ j).mp ((congrFun hp₁_rel.2 j).trans hj1)
            have hdj : inner ℝ (planes[j.val]'j.isLt).1 d₁ = 0 := hd₁_sub j hj1
            have hsub : q = p₁ + (q - p₁) := by abel
            rw [hsub, hqp_d1, inner_add_right, inner_smul_right, hpj, hdj, mul_zero, add_zero]
          apply hj2_ne
          rw [← hq_rel.2]
          exact (hSign1 q j).mpr hqj
        let t : ℝ := min (1 / 2) (s₀ / (2 * |μ|))
        have ht_pos : 0 < t :=
          lt_min (by norm_num) (div_pos hs₀_pos (mul_pos two_pos (abs_pos.mpr hμ_ne)))
        have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        have htμ_lt : t * |μ| < s₀ := by
          have hle_r : t ≤ s₀ / (2 * |μ|) := min_le_right _ _
          have hden : 0 < 2 * |μ| := mul_pos two_pos (abs_pos.mpr hμ_ne)
          have hmul := (le_div_iff₀ hden).mp hle_r
          nlinarith [abs_pos.mpr hμ_ne]
        let y_t : R3 := (1 - t) • p₁ + t • q
        have hyt_sgn : arrPtSign planes y_t = τ₂ :=
          hOpenChord hle_12 hp₁_rel.2 hq_rel.2 ht_pos ht_lt1
        have hyt_eq : y_t = (p₁ + (t * μ) • w_p) + (t * c_d) • d₁ := by
          have h1 : y_t = p₁ + t • (q - p₁) := by dsimp [y_t]; module
          rw [h1, hqp_decomp]; module
        have hAgreePt : arrPtSign planes y_t = arrPtSign planes (p₁ + (t * μ) • w_p) := by
          have hbb := hInBallBox (t * μ) (by rw [abs_mul, abs_of_pos ht_pos]; exact htμ_lt)
          have hle_tm := hε₁_le _ ⟨hbb.1, hOpenSubClosed hbb.2⟩
          funext i
          by_cases hi1 : τ₁ i = 1
          · have hd_i0 : inner ℝ (planes[i.val]'i.isLt).1 d₁ = 0 := hd₁_sub i hi1
            have hin_eq : inner ℝ (planes[i.val]'i.isLt).1 y_t =
                inner ℝ (planes[i.val]'i.isLt).1 (p₁ + (t * μ) • w_p) := by
              rw [hyt_eq, inner_add_right, inner_smul_right, hd_i0, mul_zero, add_zero]
            dsimp [arrPtSign]; rw [hin_eq]
          · rw [hyt_sgn]
            have ha : τ₁ i = τ₂ i := (hle_12 i).resolve_right hi1
            have hb : τ₁ i = arrPtSign planes (p₁ + (t * μ) • w_p) i :=
              (hle_tm i).resolve_right hi1
            exact ha.symm.trans hb
        rcases lt_or_gt_of_ne hμ_ne with hμ_neg | hμ_pos
        · right
          have h_s : t * (-μ) ∈ Set.Ioo (0 : ℝ) s₀ := by
            refine ⟨mul_pos ht_pos (by linarith), ?_⟩
            have habs : |μ| = -μ := abs_of_neg hμ_neg
            rwa [← habs]
          have hray := hRayConst (-1) (Or.inr rfl) (t * (-μ)) h_s
          have h_alg1 : (-1 : ℝ) * (t * (-μ)) = t * μ := by ring
          have h_alg2 : (-1 : ℝ) * s_mid = -s_mid := by ring
          rw [h_alg1, h_alg2] at hray
          exact hyt_sgn.symm.trans (hAgreePt.trans hray)
        · left
          have h_s : t * μ ∈ Set.Ioo (0 : ℝ) s₀ := by
            refine ⟨mul_pos ht_pos hμ_pos, ?_⟩
            have habs : |μ| = μ := abs_of_pos hμ_pos
            rwa [← habs]
          have hray := hRayConst 1 (Or.inl rfl) (t * μ) h_s
          rw [one_mul, one_mul] at hray
          exact hyt_sgn.symm.trans (hAgreePt.trans hray)
      refine ⟨?_, ?_⟩
      · intro hp₁_bdry
        obtain ⟨τ_ex, hτ_ex_F2, hle_ex⟩ := hC3 τ₁ (Finset.mem_union_right _ hτ₁_F1)
        have hτ_ex_S : τ_ex ∈ S_above := hFiltDec.mpr ⟨hτ_ex_F2, hle_ex⟩
        have hNotBoth : ¬ (τ_plus ∈ S_above ∧ τ_minus ∈ S_above) := by
          rintro ⟨hp_S, hm_S⟩
          obtain ⟨hp_real, _, hp_tri_b⟩ := hFiltDec.mp (hFiltDec.mp hp_S).1
          obtain ⟨hm_real, _, hm_tri_b⟩ := hFiltDec.mp (hFiltDec.mp hm_S).1
          have hSideOut : ∀ (ek : R3) (rhs : ℝ) (ik : Fin planes.length),
              planes[ik.val]'ik.isLt = (ek, rhs) →
              inner ℝ n ek = 0 → ek ≠ 0 → inner ℝ ek p₁ = rhs →
              (∀ y ∈ annTriSet Δ, inner ℝ ek y ≤ rhs) → False := by
            intro ek rhs ik hpik hnek hek_ne hek_p1 hle_tri
            have hτ1_ik : τ₁ ik = 1 := by
              rw [← hp₁_rel.2]
              exact (hSign1 p₁ ik).mpr (by rw [hpik]; exact hek_p1)
            have hek_d1 : inner ℝ ek d₁ = 0 := by
              have := hd₁_sub ik hτ1_ik; rwa [hpik] at this
            have hd1_ek : inner ℝ d₁ ek = 0 := by rwa [real_inner_comm]
            have hexp_ek := hExp_wp ek hnek
            rw [hd1_ek, mul_zero, zero_smul, zero_add] at hexp_ek
            have hwp_ek_ne : inner ℝ w_p ek ≠ 0 := by
              intro h0
              rw [h0, zero_smul] at hexp_ek
              exact hek_ne ((smul_eq_zero.mp hexp_ek).resolve_left (ne_of_gt hwp_pos))
            have hek_wp_ne : inner ℝ ek w_p ≠ 0 := by rwa [real_inner_comm]
            rcases lt_or_gt_of_ne hek_wp_ne with hneg | hpos
            · have h2 : τ_minus ik = 2 := (hSign2 _ ik).mpr (by
                rw [hpik]
                change rhs < inner ℝ ek (p₁ + (-s_mid) • w_p)
                rw [inner_add_right, inner_smul_right, hek_p1]; nlinarith)
              have hbm_rel := hBaryRel τ_minus hm_real
              rw [← hbm_rel.2] at h2
              have hgt := (hSign2 _ ik).mp h2
              rw [hpik] at hgt
              linarith [hle_tri _ hm_tri_b]
            · have h2 : τ_plus ik = 2 := (hSign2 _ ik).mpr (by
                rw [hpik]
                change rhs < inner ℝ ek (p₁ + s_mid • w_p)
                rw [inner_add_right, inner_smul_right, hek_p1]; nlinarith)
              have hbp_rel := hBaryRel τ_plus hp_real
              rw [← hbp_rel.2] at h2
              have hgt := (hSign2 _ ik).mp h2
              rw [hpik] at hgt
              linarith [hle_tri _ hp_tri_b]
          rcases hp₁_bdry with (hab' | hbc') | hca'
          · exact hSideOut e₁ (inner ℝ e₁ a) i_1 hpi_1 hn_e₁ he₁_ne
              ((hSegIff p₁ hp₁_tri).1.mp hab') (fun y hy => ((hDualIff y).2.mp hy).2.1)
          · exact hSideOut e₂ (inner ℝ e₂ b) i_2 hpi_2 hn_e₂ he₂_ne
              ((hSegIff p₁ hp₁_tri).2.1.mp hbc') (fun y hy => ((hDualIff y).2.mp hy).2.2.1)
          · exact hSideOut e₃ (inner ℝ e₃ c) i_3 hpi_3 hn_e₃ he₃_ne
              ((hSegIff p₁ hp₁_tri).2.2.mp hca') (fun y hy => ((hDualIff y).2.mp hy).2.2.2)
        have hS_sing : S_above = {τ_ex} := by
          ext τ'
          simp only [Finset.mem_singleton]
          constructor
          · intro hτ'_S
            rcases hClassAbove τ' hτ'_S with rfl | rfl <;>
              rcases hClassAbove τ_ex hτ_ex_S with h1 | h2
            · exact h1.symm
            · exact False.elim (hNotBoth ⟨hτ'_S, h2 ▸ hτ_ex_S⟩)
            · exact False.elim (hNotBoth ⟨h1 ▸ hτ_ex_S, hτ'_S⟩)
            · exact h2.symm
          · rintro rfl; exact hτ_ex_S
        change S_above.card = 1
        rw [hS_sing, Finset.card_singleton]
      · intro hp₁_not_bdry
        have hp₁_T : p₁ ∈ T_open := (hTopen_iff p₁).mpr ⟨hp₁_tri, hp₁_not_bdry⟩
        have hs₀_le_tri := hs₀_T_fn hp₁_T
        have hInS : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
            arrPtSign planes (p₁ + (sgn * s_mid) • w_p) ∈ S_above := by
          intro sgn hsgn
          have habs_sgn : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
          have habs_cs : |sgn * s_mid| < s₀ := by
            rw [abs_mul, habs_sgn, one_mul, abs_of_pos hsmid_pos]; exact hsmid_lt
          have hbb := hInBallBox (sgn * s_mid) habs_cs
          have hy_T : p₁ + (sgn * s_mid) • w_p ∈ T_open := by
            have hk_lt : ∀ (ek : R3) (rhs : ℝ),
                |sgn * s_mid| < (rhs - inner ℝ ek p₁) / (2 * (‖ek‖ * ‖w_p‖ + 1)) →
                inner ℝ ek (p₁ + (sgn * s_mid) • w_p) < rhs := by
              intro ek rhs hlt
              have hden : 0 < 2 * (‖ek‖ * ‖w_p‖ + 1) := by nlinarith [norm_nonneg ek, norm_nonneg w_p]
              have hmul := (lt_div_iff₀ hden).mp hlt
              have hbd1 : inner ℝ ek ((sgn * s_mid) • w_p) ≤ |inner ℝ ek ((sgn * s_mid) • w_p)| :=
                le_abs_self _
              have hbd2 : |inner ℝ ek ((sgn * s_mid) • w_p)| ≤ ‖ek‖ * ‖(sgn * s_mid) • w_p‖ :=
                abs_real_inner_le_norm _ _
              rw [norm_smul, Real.norm_eq_abs] at hbd2
              rw [inner_add_right]
              nlinarith [norm_nonneg ek, norm_nonneg w_p, abs_nonneg (sgn * s_mid)]
            refine ⟨by rw [inner_add_right, inner_smul_right, hp₁_T.1, hn_wp, mul_zero, add_zero],
              hk_lt e₁ _ (lt_of_lt_of_le habs_cs (hs₀_le_tri.trans ((min_le_left _ _).trans (min_le_left _ _)))),
              hk_lt e₂ _ (lt_of_lt_of_le habs_cs (hs₀_le_tri.trans ((min_le_left _ _).trans (min_le_right _ _)))),
              hk_lt e₃ _ (lt_of_lt_of_le habs_cs (hs₀_le_tri.trans (min_le_right _ _)))⟩
          have hy_tri : p₁ + (sgn * s_mid) • w_p ∈ annTriSet Δ := ((hTopen_iff _).mp hy_T).1
          have hy_cl : p₁ + (sgn * s_mid) • w_p ∈ closedCube3 R_box := hOpenSubClosed hbb.2
          obtain ⟨hτ_real, _⟩ := hPtSign _ hy_cl
          let τ_s := arrPtSign planes (p₁ + (sgn * s_mid) • w_p)
          have hle_s : arrSignLe τ₁ τ_s := hε₁_le _ ⟨hbb.1, hy_cl⟩
          have hb_tri' : arrBary planes R_box τ_s ∈ annTriSet Δ :=
            hTriOfSameSign hy_tri (hBaryRel τ_s hτ_real).2
          have hrk2 : arrRank planes τ_s = 2 := by
            have hle2 := (hC1 τ_s hτ_real hb_tri').2.1
            have hge2 : 2 ≤ arrRank planes τ_s := by
              dsimp [arrRank]; rw [← hFinrank_VΔ]
              exact Submodule.finrank_mono (hDir_pm sgn hsgn)
            omega
          exact hFiltDec.mpr ⟨hFiltDec.mpr ⟨hτ_real, hrk2, hb_tri'⟩, hle_s⟩
        have hp_in : τ_plus ∈ S_above := by
          simpa only [τ_plus, one_mul] using hInS 1 (Or.inl rfl)
        have hm_in : τ_minus ∈ S_above := by
          simpa only [τ_minus, neg_one_mul] using hInS (-1) (Or.inr rfl)
        have hS_pair : S_above = {τ_plus, τ_minus} := by
          ext τ'
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨hClassAbove τ', fun h => by rcases h with rfl | rfl; exact hp_in; exact hm_in⟩
        change S_above.card = 2
        rw [hS_pair, Finset.card_pair hPlus_ne_Minus]
    have hC7 : ∀ τ₀ ∈ F₀, ∀ τ₂_a ∈ F₂, ∀ τ₂_b ∈ F₂,
        arrSignLe τ₀ τ₂_a → arrSignLe τ₀ τ₂_b →
        Relation.ReflTransGen (fun x y =>
          x ∈ F₂ ∧ y ∈ F₂ ∧ arrSignLe τ₀ x ∧ arrSignLe τ₀ y ∧
          ∃ τ₁ ∈ F₁, arrSignLe τ₀ τ₁ ∧ arrSignLe τ₁ x ∧ arrSignLe τ₁ y) τ₂_a τ₂_b := by
      clear hC6
      intro τ₀ hτ₀_F0 τ₂_a hτ₂a_F2 τ₂_b hτ₂b_F2 hle_0a hle_0b
      obtain ⟨hτ₀_real, hτ₀_rk0, hp₀_tri⟩ := hFiltDec.mp hτ₀_F0
      obtain ⟨p₀, hp₀_eq⟩ : ∃ p₀ : R3, arrBary planes R_box τ₀ = p₀ := ⟨_, rfl⟩
      have hp₀_rel : p₀ ∈ arrRelInt planes R_box τ₀ := hp₀_eq ▸ hBaryRel τ₀ hτ₀_real
      have hp₀_sing : arrRelInt planes R_box τ₀ = {p₀} := hp₀_eq ▸ (hRank0 τ₀ hτ₀_real hτ₀_rk0).1
      rw [hp₀_eq] at hp₀_tri
      clear hp₀_eq
      obtain ⟨ε₀, hε₀_pos, hε₀_le, _⟩ := hLocalBall τ₀ hτ₀_real p₀ hp₀_rel
      let U₀ : Set R3 := Metric.ball p₀ ε₀ ∩ T_open
      have hU₀_conv : Convex ℝ U₀ := (convex_ball p₀ ε₀).inter hTopen_conv
      have hU₀_pts : ∀ y ∈ U₀, y ≠ p₀ →
          arrPtSign planes y ∈ arrRealizable planes R_box ∧
          arrSignLe τ₀ (arrPtSign planes y) ∧
          arrBary planes R_box (arrPtSign planes y) ∈ annTriSet Δ ∧
          (arrPtSign planes y ∈ F₁ ∨ arrPtSign planes y ∈ F₂) := by
        intro y hy hy_ne
        have hy_tri : y ∈ annTriSet Δ := ((hTopen_iff y).mp hy.2).1
        have hy_cl : y ∈ closedCube3 R_box := hTriSubClosed hy_tri
        obtain ⟨hσ_real, hy_rel⟩ := hPtSign y hy_cl
        let σ := arrPtSign planes y
        have hle_0σ : arrSignLe τ₀ σ := hε₀_le y ⟨hy.1, hy_cl⟩
        have hb_tri' : arrBary planes R_box σ ∈ annTriSet Δ :=
          hTriOfSameSign hy_tri (hBaryRel σ hσ_real).2
        have hrk_le2 : arrRank planes σ ≤ 2 := (hC1 σ hσ_real hb_tri').2.1
        have hrk_ne0 : arrRank planes σ ≠ 0 := by
          intro hr0
          have hσ_eq : τ₀ = σ := by
            by_contra hne
            have hlt := hRankMono τ₀ hτ₀_real σ hσ_real ⟨hle_0σ, hne⟩
            omega
          have hy_rel0 : y ∈ arrRelInt planes R_box τ₀ := by
            rw [hσ_eq]; exact hy_rel
          rw [hp₀_sing] at hy_rel0
          exact hy_ne (Set.mem_singleton_iff.mp hy_rel0)
        refine ⟨hσ_real, hle_0σ, hb_tri', ?_⟩
        have h12 : arrRank planes σ = 1 ∨ arrRank planes σ = 2 := by omega
        rcases h12 with h1 | h2
        · exact Or.inl (hFiltDec.mpr ⟨hσ_real, h1, hb_tri'⟩)
        · exact Or.inr (hFiltDec.mpr ⟨hσ_real, h2, hb_tri'⟩)
      let Step (x y : ArrSign planes.length) : Prop :=
        x ∈ F₂ ∧ y ∈ F₂ ∧ arrSignLe τ₀ x ∧ arrSignLe τ₀ y ∧
        ∃ τ₁ ∈ F₁, arrSignLe τ₀ τ₁ ∧ arrSignLe τ₁ x ∧ arrSignLe τ₁ y
      let J_set (q₁ q₂ : R3) : Finset (Fin planes.length) :=
        Finset.univ.filter (fun i => arrPtSign planes q₁ i ≠ arrPtSign planes q₂ i)
      have hSegWalk : ∀ (k : ℕ) (q₁ q₂ : R3),
          q₁ ∈ U₀ → q₂ ∈ U₀ → segment ℝ q₁ q₂ ⊆ U₀ \ {p₀} →
          arrPtSign planes q₁ ∈ F₂ → arrPtSign planes q₂ ∈ F₂ →
          (J_set q₁ q₂).card = k →
          Relation.ReflTransGen Step (arrPtSign planes q₁) (arrPtSign planes q₂) := by
        intro k
        induction k using Nat.strong_induction_on with
        | h k ih =>
          intro q₁ q₂ hq₁ hq₂ hseg_sub hτ1_F2 hτ2_F2 hcard_k
          let τ_q1 := arrPtSign planes q₁
          let τ_q2 := arrPtSign planes q₂
          by_cases hJ_ne : (J_set q₁ q₂).Nonempty
          · have hdiff_VΔ : q₂ - q₁ ∈ V_Δ := by
              change inner ℝ n (q₂ - q₁) = 0
              rw [inner_sub_right, hq₂.2.1, hq₁.2.1, sub_self]
            have hDir1 : arrDirSubmod planes τ_q1 = V_Δ := hF2_dir τ_q1 hτ1_F2
            have hDir2 : arrDirSubmod planes τ_q2 = V_Δ := hF2_dir τ_q2 hτ2_F2
            let root_t (i : Fin planes.length) : ℝ :=
              let p_i := planes[i.val]'i.isLt
              (p_i.2 - inner ℝ p_i.1 q₁) / inner ℝ p_i.1 (q₂ - q₁)
            let pt (t : ℝ) : R3 := (1 - t) • q₁ + t • q₂
            have hRootProps : ∀ i ∈ J_set q₁ q₂,
                τ_q1 i ≠ 1 ∧ τ_q2 i ≠ 1 ∧
                inner ℝ (planes[i.val]'i.isLt).1 (q₂ - q₁) ≠ 0 ∧
                root_t i ∈ Set.Ioo (0 : ℝ) 1 ∧
                (∀ t : ℝ, t < root_t i → arrPtSign planes (pt t) i = τ_q1 i) ∧
                arrPtSign planes (pt (root_t i)) i = 1 ∧
                (∀ t : ℝ, root_t i < t → arrPtSign planes (pt t) i = τ_q2 i) := by
              intro i hiJ
              have hne_i : τ_q1 i ≠ τ_q2 i := (Finset.mem_filter.mp hiJ).2
              let p_i := planes[i.val]'i.isLt
              have hn1 : τ_q1 i ≠ 1 := by
                intro h1
                have hq1_eq : inner ℝ p_i.1 q₁ = p_i.2 := (hSign1 q₁ i).mp h1
                have hqp_0 : inner ℝ p_i.1 (q₂ - q₁) = 0 := by
                  have hm : q₂ - q₁ ∈ arrDirSubmod planes τ_q1 := hDir1.symm ▸ hdiff_VΔ
                  exact hm i h1
                have hq2_eq : inner ℝ p_i.1 q₂ = p_i.2 := by
                  have : q₂ = q₁ + (q₂ - q₁) := by abel
                  rw [this, inner_add_right, hq1_eq, hqp_0, add_zero]
                exact hne_i (h1.trans ((hSign1 q₂ i).mpr hq2_eq).symm)
              have hn2 : τ_q2 i ≠ 1 := by
                intro h2
                have hq2_eq : inner ℝ p_i.1 q₂ = p_i.2 := (hSign1 q₂ i).mp h2
                have hqp_0 : inner ℝ p_i.1 (q₂ - q₁) = 0 := by
                  have hm : q₂ - q₁ ∈ arrDirSubmod planes τ_q2 := hDir2.symm ▸ hdiff_VΔ
                  exact hm i h2
                have hq1_eq : inner ℝ p_i.1 q₁ = p_i.2 := by
                  have : q₁ = q₂ - (q₂ - q₁) := by abel
                  rw [this, inner_sub_right, hq2_eq, hqp_0, sub_zero]
                exact hne_i (((hSign1 q₁ i).mpr hq1_eq).trans h2.symm)
              let di := inner ℝ p_i.1 (q₂ - q₁)
              have hdi_eq : di = inner ℝ p_i.1 q₂ - inner ℝ p_i.1 q₁ := inner_sub_right _ _ _
              have hSplit02 : (τ_q1 i = 0 ∧ τ_q2 i = 2) ∨ (τ_q1 i = 2 ∧ τ_q2 i = 0) := by
                rcases hFin3Cases (τ_q1 i) with a0 | a1 | a2 <;>
                  rcases hFin3Cases (τ_q2 i) with b0 | b1 | b2
                · exact False.elim (hne_i (a0.trans b0.symm))
                · exact False.elim (hn2 b1)
                · exact Or.inl ⟨a0, b2⟩
                · exact False.elim (hn1 a1)
                · exact False.elim (hn1 a1)
                · exact False.elim (hn1 a1)
                · exact Or.inr ⟨a2, b0⟩
                · exact False.elim (hn2 b1)
                · exact False.elim (hne_i (a2.trans b2.symm))
              have hdi_ne : di ≠ 0 := by
                rcases hSplit02 with ⟨h0, h2⟩ | ⟨h2, h0⟩
                · have l1 := (hSign0 q₁ i).mp h0; have l2 := (hSign2 q₂ i).mp h2
                  change inner ℝ p_i.1 q₁ < p_i.2 at l1; change p_i.2 < inner ℝ p_i.1 q₂ at l2
                  linarith [hdi_eq]
                · have l1 := (hSign2 q₁ i).mp h2; have l2 := (hSign0 q₂ i).mp h0
                  change p_i.2 < inner ℝ p_i.1 q₁ at l1; change inner ℝ p_i.1 q₂ < p_i.2 at l2
                  linarith [hdi_eq]
              have hrt_ioo : root_t i ∈ Set.Ioo (0 : ℝ) 1 := by
                dsimp [root_t]
                change 0 < (p_i.2 - inner ℝ p_i.1 q₁) / di ∧ (p_i.2 - inner ℝ p_i.1 q₁) / di < 1
                rcases hSplit02 with ⟨h0, h2⟩ | ⟨h2, h0⟩
                · have l1 := (hSign0 q₁ i).mp h0; have l2 := (hSign2 q₂ i).mp h2
                  change inner ℝ p_i.1 q₁ < p_i.2 at l1; change p_i.2 < inner ℝ p_i.1 q₂ at l2
                  have hdp : 0 < di := by linarith [hdi_eq]
                  exact ⟨div_pos (by linarith) hdp, (div_lt_one hdp).mpr (by linarith [hdi_eq])⟩
                · have l1 := (hSign2 q₁ i).mp h2; have l2 := (hSign0 q₂ i).mp h0
                  change p_i.2 < inner ℝ p_i.1 q₁ at l1; change inner ℝ p_i.1 q₂ < p_i.2 at l2
                  have hdn : di < 0 := by linarith [hdi_eq]
                  exact ⟨div_pos_of_neg_of_neg (by linarith) hdn,
                    (div_lt_one_of_neg hdn).mpr (by linarith [hdi_eq])⟩
              have hFactor : ∀ t : ℝ, inner ℝ p_i.1 (pt t) - p_i.2 = di * (t - root_t i) := by
                intro t
                have hpt : pt t = q₁ + t • (q₂ - q₁) := by dsimp [pt]; module
                rw [hpt, inner_add_right, inner_smul_right]
                change inner ℝ p_i.1 q₁ + t * di - p_i.2 = di * (t - (p_i.2 - inner ℝ p_i.1 q₁) / di)
                field_simp [hdi_ne]; ring
              refine ⟨hn1, hn2, hdi_ne, hrt_ioo, ?_, ?_, ?_⟩
              · intro t ht_lt
                rcases hSplit02 with ⟨h0, h2⟩ | ⟨h2, h0⟩
                · have l1 := (hSign0 q₁ i).mp h0; have l2 := (hSign2 q₂ i).mp h2
                  change inner ℝ p_i.1 q₁ < p_i.2 at l1; change p_i.2 < inner ℝ p_i.1 q₂ at l2
                  have hdp : 0 < di := by linarith [hdi_eq]
                  rw [h0]; exact (hSign0 (pt t) i).mpr
                    (by change inner ℝ p_i.1 (pt t) < p_i.2; nlinarith [hFactor t])
                · have l1 := (hSign2 q₁ i).mp h2; have l2 := (hSign0 q₂ i).mp h0
                  change p_i.2 < inner ℝ p_i.1 q₁ at l1; change inner ℝ p_i.1 q₂ < p_i.2 at l2
                  have hdn : di < 0 := by linarith [hdi_eq]
                  rw [h2]; exact (hSign2 (pt t) i).mpr
                    (by change p_i.2 < inner ℝ p_i.1 (pt t); nlinarith [hFactor t])
              · exact (hSign1 (pt (root_t i)) i).mpr (by
                  change inner ℝ p_i.1 (pt (root_t i)) = p_i.2
                  have hf := hFactor (root_t i); rw [sub_self, mul_zero] at hf; linarith)
              · intro t ht_gt
                rcases hSplit02 with ⟨h0, h2⟩ | ⟨h2, h0⟩
                · have l1 := (hSign0 q₁ i).mp h0; have l2 := (hSign2 q₂ i).mp h2
                  change inner ℝ p_i.1 q₁ < p_i.2 at l1; change p_i.2 < inner ℝ p_i.1 q₂ at l2
                  have hdp : 0 < di := by linarith [hdi_eq]
                  rw [h2]; exact (hSign2 (pt t) i).mpr
                    (by change p_i.2 < inner ℝ p_i.1 (pt t); nlinarith [hFactor t])
                · have l1 := (hSign2 q₁ i).mp h2; have l2 := (hSign0 q₂ i).mp h0
                  change p_i.2 < inner ℝ p_i.1 q₁ at l1; change inner ℝ p_i.1 q₂ < p_i.2 at l2
                  have hdn : di < 0 := by linarith [hdi_eq]
                  rw [h0]; exact (hSign0 (pt t) i).mpr
                    (by change inner ℝ p_i.1 (pt t) < p_i.2; nlinarith [hFactor t])
            have hSameOutsideJ : ∀ j : Fin planes.length, j ∉ J_set q₁ q₂ →
                ∀ t ∈ Set.Ioo (0 : ℝ) 1, arrPtSign planes (pt t) j = τ_q1 j := by
              intro j hj_not t ⟨ht0, ht1⟩
              have hsame : τ_q1 j = τ_q2 j := by
                by_contra hne
                exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
              let p_j := planes[j.val]'j.isLt
              have hlin : inner ℝ p_j.1 (pt t) = (1 - t) * inner ℝ p_j.1 q₁ + t * inner ℝ p_j.1 q₂ := by
                dsimp [pt]; rw [inner_add_right, inner_smul_right, inner_smul_right]
              rcases hFin3Cases (τ_q1 j) with h0 | h1 | h2
              · have l1 := (hSign0 q₁ j).mp h0
                have l2 := (hSign0 q₂ j).mp (hsame.symm.trans h0)
                rw [h0]; exact (hSign0 (pt t) j).mpr (by change inner ℝ p_j.1 _ < p_j.2; rw [hlin]; nlinarith)
              · have l1 := (hSign1 q₁ j).mp h1
                have l2 := (hSign1 q₂ j).mp (hsame.symm.trans h1)
                rw [h1]; exact (hSign1 (pt t) j).mpr
                  (by change inner ℝ p_j.1 _ = p_j.2; rw [hlin, l1, l2]; ring)
              · have l1 := (hSign2 q₁ j).mp h2
                have l2 := (hSign2 q₂ j).mp (hsame.symm.trans h2)
                rw [h2]; exact (hSign2 (pt t) j).mpr (by change p_j.2 < inner ℝ p_j.1 _; rw [hlin]; nlinarith)
            obtain ⟨i_min, hi_min_J, hi_min_le⟩ := Finset.exists_min_image (J_set q₁ q₂) root_t hJ_ne
            let t_star : ℝ := root_t i_min
            have ht_star_ioo : t_star ∈ Set.Ioo (0 : ℝ) 1 := (hRootProps i_min hi_min_J).2.2.2.1
            let J_gt := (J_set q₁ q₂).filter (fun j => t_star < root_t j)
            have ht_next_ex : ∃ t_next : ℝ, t_star < t_next ∧ t_next ≤ 1 ∧
                ∀ j ∈ J_gt, t_next ≤ root_t j := by
              by_cases hgt : J_gt.Nonempty
              · let j_m := Classical.choose (Finset.exists_min_image J_gt root_t hgt)
                obtain ⟨hjm_in, hjm_min⟩ := Classical.choose_spec (Finset.exists_min_image J_gt root_t hgt)
                rcases Finset.mem_filter.mp hjm_in with ⟨hjm_J, hjm_gt⟩
                exact ⟨root_t j_m, hjm_gt, le_of_lt (hRootProps j_m hjm_J).2.2.2.1.2, hjm_min⟩
              · exact ⟨1, ht_star_ioo.2, le_rfl, fun j hj => False.elim (hgt ⟨j, hj⟩)⟩
            obtain ⟨t_next, ht_star_lt_next⟩ := ht_next_ex
            let t_plus : ℝ := (t_star + t_next) / 2
            have ht_plus_bounds : t_star < t_plus ∧ t_plus < t_next :=
              ⟨by dsimp [t_plus]; linarith [ht_star_lt_next.1],
               by dsimp [t_plus]; linarith [ht_star_lt_next.1]⟩
            have ht_plus_ioo : t_plus ∈ Set.Ioo (0 : ℝ) 1 :=
              ⟨lt_trans ht_star_ioo.1 ht_plus_bounds.1,
               lt_of_lt_of_le ht_plus_bounds.2 ht_star_lt_next.2.1⟩
            let z_star : R3 := pt t_star
            let q_plus : R3 := pt t_plus
            have hz_seg : z_star ∈ segment ℝ q₁ q₂ := by
              rw [segment_eq_image]
              exact ⟨t_star, ⟨le_of_lt ht_star_ioo.1, le_of_lt ht_star_ioo.2⟩, rfl⟩
            have hqp_seg : q_plus ∈ segment ℝ q₁ q₂ := by
              rw [segment_eq_image]
              exact ⟨t_plus, ⟨le_of_lt ht_plus_ioo.1, le_of_lt ht_plus_ioo.2⟩, rfl⟩
            have hz_U0 : z_star ∈ U₀ ∧ z_star ≠ p₀ := by
              have hm := hseg_sub hz_seg
              exact ⟨hm.1, fun h => hm.2 (Set.mem_singleton_iff.mpr h)⟩
            have hqp_U0 : q_plus ∈ U₀ ∧ q_plus ≠ p₀ := by
              have hm := hseg_sub hqp_seg
              exact ⟨hm.1, fun h => hm.2 (Set.mem_singleton_iff.mpr h)⟩
            let σ_star := arrPtSign planes z_star
            let τ_plus := arrPtSign planes q_plus
            have hCoordJ : ∀ j : Fin planes.length,
                (j ∉ J_set q₁ q₂ → σ_star j = τ_q1 j ∧ τ_plus j = τ_q1 j ∧ τ_q1 j = τ_q2 j) ∧
                (j ∈ J_set q₁ q₂ → root_t j = t_star → σ_star j = 1 ∧ τ_plus j = τ_q2 j) ∧
                (j ∈ J_set q₁ q₂ → t_star < root_t j → σ_star j = τ_q1 j ∧ τ_plus j = τ_q1 j) := by
              intro j
              refine ⟨?_, ?_, ?_⟩
              · intro hj_not
                have hsame : τ_q1 j = τ_q2 j := by
                  by_contra hne; exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
                exact ⟨hSameOutsideJ j hj_not t_star ht_star_ioo,
                       hSameOutsideJ j hj_not t_plus ht_plus_ioo, hsame⟩
              · intro hj_in hrt_eq
                obtain ⟨_, _, _, _, _, h_eq1, h_gt⟩ := hRootProps j hj_in
                exact ⟨by dsimp [σ_star, z_star]; rw [← hrt_eq]; exact h_eq1,
                       h_gt t_plus (hrt_eq ▸ ht_plus_bounds.1)⟩
              · intro hj_in hrt_gt
                obtain ⟨_, _, _, _, h_lt, _, _⟩ := hRootProps j hj_in
                have hj_Jgt : j ∈ J_gt := Finset.mem_filter.mpr ⟨hj_in, hrt_gt⟩
                have ht_plus_lt_j : t_plus < root_t j :=
                  lt_of_lt_of_le ht_plus_bounds.2 (ht_star_lt_next.2.2 j hj_Jgt)
                exact ⟨h_lt t_star hrt_gt, h_lt t_plus ht_plus_lt_j⟩
            obtain ⟨hqp_real, hle_0_tp, hb_tp_tri, _⟩ := hU₀_pts q_plus hqp_U0.1 hqp_U0.2
            have hτ_plus_F2 : τ_plus ∈ F₂ := by
              have hV_le : V_Δ ≤ arrDirSubmod planes τ_plus := by
                rw [← hDir1]
                intro v hv j hj_tp1
                have hj_notJ : j ∉ J_set q₁ q₂ := by
                  intro hj_in
                  have hmin_le : t_star ≤ root_t j := hi_min_le j hj_in
                  rcases eq_or_lt_of_le hmin_le with heq | hlt
                  · have htp2 := ((hCoordJ j).2.1 hj_in heq.symm).2
                    exact (hRootProps j hj_in).2.1 (htp2.symm.trans hj_tp1)
                  · have htp1 := ((hCoordJ j).2.2 hj_in hlt).2
                    exact (hRootProps j hj_in).1 (htp1.symm.trans hj_tp1)
                have htp_eq1 := ((hCoordJ j).1 hj_notJ).2.1
                exact hv j (htp_eq1.symm.trans hj_tp1)
              have hle2 := (hC1 τ_plus hqp_real hb_tp_tri).2.1
              have hge2 : 2 ≤ arrRank planes τ_plus := by
                dsimp [arrRank]; rw [← hFinrank_VΔ]; exact Submodule.finrank_mono hV_le
              exact hFiltDec.mpr ⟨hqp_real, by omega, hb_tp_tri⟩
            obtain ⟨_, hle_0_zs, _, hzs_12⟩ := hU₀_pts z_star hz_U0.1 hz_U0.2
            have hσ_star_F1 : σ_star ∈ F₁ := by
              rcases hzs_12 with h1 | h2
              · exact h1
              · exfalso
                have hDir_zs : arrDirSubmod planes σ_star = V_Δ := hF2_dir σ_star h2
                have hzs_imin1 : σ_star i_min = 1 :=
                  ((hCoordJ i_min).2.1 hi_min_J rfl).1
                have hqp_in_zs : q₂ - q₁ ∈ arrDirSubmod planes σ_star := hDir_zs.symm ▸ hdiff_VΔ
                exact (hRootProps i_min hi_min_J).2.2.1 (hqp_in_zs i_min hzs_imin1)
            have hle_zs_1 : arrSignLe σ_star τ_q1 := by
              intro j
              by_cases hj_in : j ∈ J_set q₁ q₂
              · rcases eq_or_lt_of_le (hi_min_le j hj_in) with heq | hlt
                · exact Or.inr (((hCoordJ j).2.1 hj_in heq.symm).1)
                · exact Or.inl (((hCoordJ j).2.2 hj_in hlt).1)
              · exact Or.inl (((hCoordJ j).1 hj_in).1)
            have hle_zs_tp : arrSignLe σ_star τ_plus := by
              intro j
              by_cases hj_in : j ∈ J_set q₁ q₂
              · rcases eq_or_lt_of_le (hi_min_le j hj_in) with heq | hlt
                · exact Or.inr (((hCoordJ j).2.1 hj_in heq.symm).1)
                · obtain ⟨hs1, hs2⟩ := (hCoordJ j).2.2 hj_in hlt
                  exact Or.inl (hs1.trans hs2.symm)
              · obtain ⟨hs1, hs2, _⟩ := (hCoordJ j).1 hj_in
                exact Or.inl (hs1.trans hs2.symm)
            have hle_0_t1 : arrSignLe τ₀ τ_q1 := by
              have hq1_ne : q₁ ≠ p₀ := fun h =>
                (hseg_sub (left_mem_segment ℝ q₁ q₂)).2 (Set.mem_singleton_iff.mpr h)
              exact (hU₀_pts q₁ hq₁ hq1_ne).2.1
            have hStep1 : Step τ_q1 τ_plus :=
              ⟨hτ1_F2, hτ_plus_F2, hle_0_t1, hle_0_tp,
               σ_star, hσ_star_F1, hle_0_zs, hle_zs_1, hle_zs_tp⟩
            have hSubSeg : segment ℝ q_plus q₂ ⊆ U₀ \ {p₀} :=
              ((convex_segment q₁ q₂).segment_subset hqp_seg (right_mem_segment ℝ q₁ q₂)).trans hseg_sub
            have hJ_ssub : J_set q_plus q₂ ⊂ J_set q₁ q₂ := by
              rw [Finset.ssubset_iff_of_subset]
              · refine ⟨i_min, hi_min_J, ?_⟩
                simp only [J_set, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
                exact ((hCoordJ i_min).2.1 hi_min_J rfl).2
              · intro j hj_new
                have hne_new : τ_plus j ≠ τ_q2 j := (Finset.mem_filter.mp hj_new).2
                by_contra hj_not
                obtain ⟨_, htp1, h12⟩ := (hCoordJ j).1 hj_not
                exact hne_new (htp1.trans h12)
            have hcard_lt : (J_set q_plus q₂).card < k := by
              rw [← hcard_k]; exact Finset.card_lt_card hJ_ssub
            exact Relation.ReflTransGen.head hStep1
              (ih (J_set q_plus q₂).card hcard_lt q_plus q₂ hqp_U0.1 hq₂ hSubSeg hτ_plus_F2 hτ2_F2 rfl)
          · rw [Finset.not_nonempty_iff_eq_empty] at hJ_ne
            have hEq12 : τ_q1 = τ_q2 := by
              funext i
              by_contra hne
              have hi : i ∈ J_set q₁ q₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
              rw [hJ_ne] at hi; exact Finset.notMem_empty i hi
            change Relation.ReflTransGen Step τ_q1 τ_q2
            rw [hEq12]
      have hPlaceInU0 : ∀ τ₂ ∈ F₂, arrSignLe τ₀ τ₂ →
          ∃ q ∈ U₀, q ≠ p₀ ∧ arrPtSign planes q = τ₂ := by
        intro τ₂ hτ₂_F2 hle_02
        obtain ⟨hτ₂_real, hτ₂_rk2, hb₂_tri⟩ := hFiltDec.mp hτ₂_F2
        obtain ⟨b₂, hb₂_eq⟩ : ∃ b₂ : R3, arrBary planes R_box τ₂ = b₂ := ⟨_, rfl⟩
        have hb₂_rel : b₂ ∈ arrRelInt planes R_box τ₂ := hb₂_eq ▸ hBaryRel τ₂ hτ₂_real
        have hle1_fn : b₂ ∈ bdryΔ → arrRank planes τ₂ ≤ 1 := hb₂_eq ▸ (hC1 τ₂ hτ₂_real hb₂_tri).2.2
        rw [hb₂_eq] at hb₂_tri
        clear hb₂_eq
        have hb₂_T : b₂ ∈ T_open := by
          refine (hTopen_iff b₂).mpr ⟨hb₂_tri, fun hbd => ?_⟩
          have hle1 := hle1_fn hbd
          omega
        have hb₂_ne : b₂ ≠ p₀ := by
          intro heq
          have hs_eq : τ₂ = τ₀ := hb₂_rel.2.symm.trans (heq ▸ hp₀_rel.2)
          rw [hs_eq] at hτ₂_rk2; omega
        let t_s : ℝ := min (1 / 2) (ε₀ / (2 * (‖b₂ - p₀‖ + 1)))
        have hts_pos : 0 < t_s :=
          lt_min (by norm_num) (div_pos hε₀_pos (by linarith [norm_nonneg (b₂ - p₀)]))
        have hts_lt1 : t_s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        let q : R3 := (1 - t_s) • p₀ + t_s • b₂
        have hq_diff : q - p₀ = t_s • (b₂ - p₀) := by dsimp [q]; module
        have hq_ne : q ≠ p₀ := by
          intro heq
          have h0 : t_s • (b₂ - p₀) = 0 := by rw [← hq_diff, heq, sub_self]
          exact hb₂_ne (sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left (ne_of_gt hts_pos)))
        have hq_ball : q ∈ Metric.ball p₀ ε₀ := by
          rw [Metric.mem_ball, dist_eq_norm, hq_diff, norm_smul, Real.norm_of_nonneg (le_of_lt hts_pos)]
          have hbd : t_s ≤ ε₀ / (2 * (‖b₂ - p₀‖ + 1)) := min_le_right _ _
          have hden : 0 < 2 * (‖b₂ - p₀‖ + 1) := by linarith [norm_nonneg (b₂ - p₀)]
          have hmul := (le_div_iff₀ hden).mp hbd
          nlinarith [norm_nonneg (b₂ - p₀)]
        have hq_T : q ∈ T_open := by
          obtain ⟨hnp, he1p, he2p, he3p⟩ := (hDualIff p₀).2.mp hp₀_tri
          refine ⟨?_, ?_, ?_, ?_⟩
          · dsimp [q]; rw [inner_add_right, inner_smul_right, inner_smul_right, hnp, hb₂_T.1]; ring
          · dsimp [q]; rw [inner_add_right, inner_smul_right, inner_smul_right]; nlinarith [hb₂_T.2.1]
          · dsimp [q]; rw [inner_add_right, inner_smul_right, inner_smul_right]; nlinarith [hb₂_T.2.2.1]
          · dsimp [q]; rw [inner_add_right, inner_smul_right, inner_smul_right]; nlinarith [hb₂_T.2.2.2]
        exact ⟨q, ⟨hq_ball, hq_T⟩, hq_ne, hOpenChord hle_02 hp₀_rel.2 hb₂_rel.2 hts_pos hts_lt1⟩
      obtain ⟨q_a, hqa_U0, hqa_ne, hqa_sgn⟩ := hPlaceInU0 τ₂_a hτ₂a_F2 hle_0a
      obtain ⟨q_b, hqb_U0, hqb_ne, hqb_sgn⟩ := hPlaceInU0 τ₂_b hτ₂b_F2 hle_0b
      by_cases hp0_on_seg : p₀ ∈ segment ℝ q_a q_b
      · have hp₀_U0 : p₀ ∈ U₀ := hU₀_conv.segment_subset hqa_U0 hqb_U0 hp0_on_seg
        have hp₀_T : p₀ ∈ T_open := hp₀_U0.2
        rw [segment_eq_image] at hp0_on_seg
        rcases hp0_on_seg with ⟨θ, ⟨hθ0, hθ1⟩, hp0_eq_θ⟩
        dsimp only at hp0_eq_θ
        have hθ_pos : 0 < θ := lt_of_le_of_ne hθ0 (fun h0 => by
          subst h0; simp at hp0_eq_θ; exact hqa_ne hp0_eq_θ)
        have hqa_diff_n : inner ℝ n (q_a - p₀) = 0 := by
          rw [inner_sub_right, hqa_U0.2.1, hp₀_T.1, sub_self]
        obtain ⟨hn_w₀, hqa_w₀_r, hw₀_pos, _⟩ :=
          hCrossInPlane (q_a - p₀) hqa_diff_n (sub_ne_zero.mpr hqa_ne)
        generalize hw₀_eq : crossR3 n (q_a - p₀) = w₀ at hn_w₀ hqa_w₀_r hw₀_pos
        clear hw₀_eq
        have hw₀_qa : inner ℝ w₀ (q_a - p₀) = 0 := by rwa [real_inner_comm]
        have hw₀_qb : inner ℝ w₀ (q_b - p₀) = 0 := by
          have hcomb : (1 - θ) • (q_a - p₀) + θ • (q_b - p₀) = 0 := by
            calc (1 - θ) • (q_a - p₀) + θ • (q_b - p₀)
                = ((1 - θ) • q_a + θ • q_b) - p₀ := by module
              _ = 0 := by rw [hp0_eq_θ, sub_self]
          have hin := congrArg (inner ℝ w₀) hcomb
          rw [inner_add_right, inner_smul_right, inner_smul_right, hw₀_qa, inner_zero_right] at hin
          have hprod : θ * inner ℝ w₀ (q_b - p₀) = 0 := by linarith
          exact (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hθ_pos)
        have hx₀_ex : ∃ x₀ : R3, ‖x₀ - p₀‖ < ε₀ / 2 ∧ x₀ ∈ T_open ∧ x₀ ∈ U₀ ∧
            0 < inner ℝ w₀ (x₀ - p₀) ∧ x₀ ≠ p₀ := by
          let r0_b := (ε₀ / 2) / (‖w₀‖ + 1)
          let r0_1 := (inner ℝ e₁ a - inner ℝ e₁ p₀) / (2 * (‖e₁‖ * ‖w₀‖ + 1))
          let r0_2 := (inner ℝ e₂ b - inner ℝ e₂ p₀) / (2 * (‖e₂‖ * ‖w₀‖ + 1))
          let r0_3 := (inner ℝ e₃ c - inner ℝ e₃ p₀) / (2 * (‖e₃‖ * ‖w₀‖ + 1))
          let η : ℝ := min (min r0_b r0_1) (min r0_2 r0_3)
          have hη_pos : 0 < η := lt_min
            (lt_min (div_pos (by linarith) (by linarith [norm_nonneg w₀]))
                    (div_pos (by linarith [hp₀_T.2.1]) (by nlinarith [norm_nonneg e₁, norm_nonneg w₀])))
            (lt_min (div_pos (by linarith [hp₀_T.2.2.1]) (by nlinarith [norm_nonneg e₂, norm_nonneg w₀]))
                    (div_pos (by linarith [hp₀_T.2.2.2]) (by nlinarith [norm_nonneg e₃, norm_nonneg w₀])))
          let x₀ : R3 := p₀ + η • w₀
          have hx₀_dist : ‖x₀ - p₀‖ < ε₀ / 2 := by
            have hsub : x₀ - p₀ = η • w₀ := add_sub_cancel_left p₀ _
            rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt hη_pos)]
            have hle_b : η ≤ r0_b := (min_le_left _ _).trans (min_le_left _ _)
            have hden : 0 < ‖w₀‖ + 1 := by linarith [norm_nonneg w₀]
            have hmul := (le_div_iff₀ hden).mp hle_b
            nlinarith [norm_nonneg w₀]
          have hx₀_T : x₀ ∈ T_open := by
            have hk : ∀ (ek : R3) (rhs : ℝ), inner ℝ ek p₀ < rhs →
                η ≤ (rhs - inner ℝ ek p₀) / (2 * (‖ek‖ * ‖w₀‖ + 1)) →
                inner ℝ ek x₀ < rhs := by
              intro ek rhs hlt hη_le
              have hden : 0 < 2 * (‖ek‖ * ‖w₀‖ + 1) := by nlinarith [norm_nonneg ek, norm_nonneg w₀]
              have hmul := (le_div_iff₀ hden).mp hη_le
              have hbd1 : inner ℝ ek (η • w₀) ≤ |inner ℝ ek (η • w₀)| := le_abs_self _
              have hbd2 : |inner ℝ ek (η • w₀)| ≤ ‖ek‖ * ‖η • w₀‖ := abs_real_inner_le_norm _ _
              rw [norm_smul, Real.norm_of_nonneg (le_of_lt hη_pos)] at hbd2
              dsimp [x₀]; rw [inner_add_right]
              nlinarith [norm_nonneg ek, norm_nonneg w₀]
            refine ⟨by dsimp [x₀]; rw [inner_add_right, inner_smul_right, hp₀_T.1, hn_w₀, mul_zero, add_zero],
              hk e₁ _ hp₀_T.2.1 ((min_le_left _ _).trans (min_le_right _ _)),
              hk e₂ _ hp₀_T.2.2.1 ((min_le_right _ _).trans (min_le_left _ _)),
              hk e₃ _ hp₀_T.2.2.2 ((min_le_right _ _).trans (min_le_right _ _))⟩
          have hx₀_U0 : x₀ ∈ U₀ :=
            ⟨Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith), hx₀_T⟩
          have hx₀_w₀_pos : 0 < inner ℝ w₀ (x₀ - p₀) := by
            have hsub : x₀ - p₀ = η • w₀ := add_sub_cancel_left p₀ _
            rw [hsub, inner_smul_right]; exact mul_pos hη_pos hw₀_pos
          have hx₀_ne : x₀ ≠ p₀ := fun h => by
            rw [h, sub_self, inner_zero_right] at hx₀_w₀_pos; linarith
          exact ⟨x₀, hx₀_dist, hx₀_T, hx₀_U0, hx₀_w₀_pos, hx₀_ne⟩
        obtain ⟨x₀, hx₀_dist, hx₀_T, hx₀_U0, hx₀_w₀_pos, hx₀_ne⟩ := hx₀_ex
        have hExMid : ∃ q_mid ∈ U₀,
            arrPtSign planes q_mid ∈ F₂ ∧ 0 < inner ℝ w₀ (q_mid - p₀) := by
          obtain ⟨_, _, _, hx0_12⟩ := hU₀_pts x₀ hx₀_U0 hx₀_ne
          rcases hx0_12 with hx0_F1 | hx0_F2
          · obtain ⟨τ₂_m, hτ₂m_F2, hle_xm⟩ := hC3 (arrPtSign planes x₀) (Finset.mem_union_right _ hx0_F1)
            obtain ⟨hτ₂m_real, hτ₂m_rk2, hbm_tri⟩ := hFiltDec.mp hτ₂m_F2
            let b_m := arrBary planes R_box τ₂_m
            have hbm_rel : b_m ∈ arrRelInt planes R_box τ₂_m := hBaryRel τ₂_m hτ₂m_real
            have hbm_T : b_m ∈ T_open := by
              refine (hTopen_iff b_m).mpr ⟨hbm_tri, fun hbd => ?_⟩
              have hle1 := (hC1 τ₂_m hτ₂m_real hbm_tri).2.2 hbd; omega
            let s_m : ℝ := min (1 / 2)
              (min ((ε₀ / 2) / (‖b_m - x₀‖ + 1))
                   ((inner ℝ w₀ (x₀ - p₀) / 2) / (|inner ℝ w₀ (b_m - x₀)| + 1)))
            have hsm_pos : 0 < s_m := lt_min (by norm_num) (lt_min
              (div_pos (by linarith) (by linarith [norm_nonneg (b_m - x₀)]))
              (div_pos (by linarith) (by linarith [abs_nonneg (inner ℝ w₀ (b_m - x₀))])))
            have hsm_lt1 : s_m < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
            let q_mid : R3 := (1 - s_m) • x₀ + s_m • b_m
            have hqm_T : q_mid ∈ T_open :=
              hTopen_conv hx₀_T hbm_T (by linarith) (le_of_lt hsm_pos) (by ring)
            have hqm_ball : q_mid ∈ Metric.ball p₀ ε₀ := by
              rw [Metric.mem_ball, dist_eq_norm]
              have hsub : q_mid - p₀ = (x₀ - p₀) + s_m • (b_m - x₀) := by dsimp [q_mid]; module
              have hle_b : s_m ≤ (ε₀ / 2) / (‖b_m - x₀‖ + 1) :=
                (min_le_right _ _).trans (min_le_left _ _)
              have hden : 0 < ‖b_m - x₀‖ + 1 := by linarith [norm_nonneg (b_m - x₀)]
              have hmul := (le_div_iff₀ hden).mp hle_b
              have hsm_n : ‖s_m • (b_m - x₀)‖ < ε₀ / 2 := by
                rw [norm_smul, Real.norm_of_nonneg (le_of_lt hsm_pos)]; nlinarith [norm_nonneg (b_m - x₀)]
              calc ‖q_mid - p₀‖ ≤ ‖x₀ - p₀‖ + ‖s_m • (b_m - x₀)‖ := by rw [hsub]; exact norm_add_le _ _
                _ < ε₀ / 2 + ε₀ / 2 := add_lt_add hx₀_dist hsm_n
                _ = ε₀ := by ring
            have hqm_w₀ : 0 < inner ℝ w₀ (q_mid - p₀) := by
              have hsub : q_mid - p₀ = (x₀ - p₀) + s_m • (b_m - x₀) := by dsimp [q_mid]; module
              have hle_w : s_m ≤ (inner ℝ w₀ (x₀ - p₀) / 2) / (|inner ℝ w₀ (b_m - x₀)| + 1) :=
                (min_le_right _ _).trans (min_le_right _ _)
              have hden : 0 < |inner ℝ w₀ (b_m - x₀)| + 1 :=
                by linarith [abs_nonneg (inner ℝ w₀ (b_m - x₀))]
              have hmul := (le_div_iff₀ hden).mp hle_w
              have habs_lo := neg_abs_le (inner ℝ w₀ (b_m - x₀))
              rw [hsub, inner_add_right, inner_smul_right]
              nlinarith [abs_nonneg (inner ℝ w₀ (b_m - x₀))]
            have hqm_sgn : arrPtSign planes q_mid = τ₂_m :=
              hOpenChord hle_xm rfl hbm_rel.2 hsm_pos hsm_lt1
            exact ⟨q_mid, ⟨hqm_ball, hqm_T⟩, hqm_sgn ▸ hτ₂m_F2, hqm_w₀⟩
          · exact ⟨x₀, hx₀_U0, hx0_F2, hx₀_w₀_pos⟩
        obtain ⟨q_mid, hqm_U0, hqm_F2, hqm_w₀⟩ := hExMid
        have hSeg1_off : segment ℝ q_a q_mid ⊆ U₀ \ {p₀} := by
          intro z hz
          refine ⟨hU₀_conv.segment_subset hqa_U0 hqm_U0 hz, ?_⟩
          rw [Set.mem_singleton_iff]
          intro hzp
          rw [segment_eq_image] at hz
          rcases hz with ⟨s, ⟨hs0, hs1⟩, rfl⟩
          dsimp only at hzp
          rcases eq_or_lt_of_le hs0 with rfl | hs_pos
          · simp only [sub_zero, one_smul, zero_smul, add_zero] at hzp
            exact hqa_ne hzp
          · have hsub : ((1 - s) • q_a + s • q_mid) - p₀ =
                (1 - s) • (q_a - p₀) + s • (q_mid - p₀) := by module
            have hin := congrArg (inner ℝ w₀) hsub
            rw [hzp, sub_self, inner_zero_right, inner_add_right, inner_smul_right,
                inner_smul_right, hw₀_qa, mul_zero, zero_add] at hin
            linarith [mul_pos hs_pos hqm_w₀]
        have hSeg2_off : segment ℝ q_mid q_b ⊆ U₀ \ {p₀} := by
          intro z hz
          refine ⟨hU₀_conv.segment_subset hqm_U0 hqb_U0 hz, ?_⟩
          rw [Set.mem_singleton_iff]
          intro hzp
          rw [segment_eq_image] at hz
          rcases hz with ⟨s, ⟨hs0, hs1⟩, rfl⟩
          dsimp only at hzp
          rcases eq_or_lt_of_le hs1 with rfl | hs_lt1
          · simp only [sub_self, zero_smul, one_smul, zero_add] at hzp
            exact hqb_ne hzp
          · have hsub : ((1 - s) • q_mid + s • q_b) - p₀ =
                (1 - s) • (q_mid - p₀) + s • (q_b - p₀) := by module
            have hin := congrArg (inner ℝ w₀) hsub
            rw [hzp, sub_self, inner_zero_right, inner_add_right, inner_smul_right,
                inner_smul_right, hw₀_qb, mul_zero, add_zero] at hin
            linarith [mul_pos (sub_pos.mpr hs_lt1) hqm_w₀]
        have hW1 := hSegWalk (J_set q_a q_mid).card q_a q_mid hqa_U0 hqm_U0 hSeg1_off
          (hqa_sgn ▸ hτ₂a_F2) hqm_F2 rfl
        have hW2 := hSegWalk (J_set q_mid q_b).card q_mid q_b hqm_U0 hqb_U0 hSeg2_off
          hqm_F2 (hqb_sgn ▸ hτ₂b_F2) rfl
        rw [hqa_sgn] at hW1; rw [hqb_sgn] at hW2
        exact Relation.ReflTransGen.trans hW1 hW2
      · have hSeg_off : segment ℝ q_a q_b ⊆ U₀ \ {p₀} := by
          intro z hz
          refine ⟨hU₀_conv.segment_subset hqa_U0 hqb_U0 hz, ?_⟩
          rw [Set.mem_singleton_iff]
          intro hzp; subst hzp; exact hp0_on_seg hz
        have hW := hSegWalk (J_set q_a q_b).card q_a q_b hqa_U0 hqb_U0 hSeg_off
          (hqa_sgn ▸ hτ₂a_F2) (hqb_sgn ▸ hτ₂b_F2) rfl
        rwa [hqa_sgn, hqb_sgn] at hW
    exact ⟨hC6, hC7⟩
  obtain ⟨hC6, hC7⟩ := hPart3
  exact ⟨hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8⟩

