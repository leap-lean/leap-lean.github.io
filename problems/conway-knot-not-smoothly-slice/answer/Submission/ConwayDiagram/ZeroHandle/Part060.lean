import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part08

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem pecs_band_man3_stars_and_ortho_slice : ∀ (M : ZHCombMan3) (B_in B_out : Set (Fin M.n → ℝ)) (u : Fin M.n → ℝ) (c_star ε_star : ℝ),
      0 < ε_star →
      IsPECSStarAffineMan3 M →
      IsClosed B_in →
      IsClosed B_out →
      Disjoint B_in B_out →
      B_in ∪ B_out = M.bdryCarrier →
      (∀ w ∈ B_in, pecsLinEval u w < c_star - 2 * ε_star) →
      (∀ w ∈ B_out, c_star + 2 * ε_star < pecsLinEval u w) →
      (∀ v : Fin M.n, u v ∉ Set.Icc (c_star - 2 * ε_star) (c_star + 2 * ε_star)) →
      let N_sl := pecsBandMan M u c_star ε_star
      let π_sl := pecsBandProj M u c_star ε_star
      let R := (pecsBandCrossEdges M u c_star ε_star).length
      let C := pecsBandCutFin M u c_star ε_star
      let O := pecsBandOrigFin M u c_star ε_star
      N_sl.tets ≠ [] →
      (N_sl.tets.map zhTetFinset).Nodup →
      (∀ t' ∈ N_sl.tets, (zhTetFinset t').card = 4) →
      (∀ v' : Fin N_sl.n, ∃ t' ∈ N_sl.tets, v' ∈ zhTetFinset t') →
      (∀ t' ∈ N_sl.tets, ∃ t ∈ M.tets, pecsTetRefinesPos π_sl t' t) →
      Set.InjOn π_sl N_sl.carrier →
      π_sl '' N_sl.carrier = M.carrier →
      (∀ t ∈ M.tets, ∀ f ⊆ zhTetFinset t, f.card = 3 →
        ((∀ v ∈ f, u v < c_star - 2 * ε_star) ∨ (∀ v ∈ f, c_star + 2 * ε_star < u v)) →
        ∃ t' ∈ N_sl.tets, f.image O ⊆ zhTetFinset t') →
      IsSSBCCombStarAffineMan3 N_sl ∧
      π_sl '' N_sl.bdryCarrier = M.bdryCarrier ∧
      (∀ r : Fin R, ∀ m : Fin 5, m.val ∈ ({1, 2, 3} : Set ℕ) →
        ∃ slicePos : Fin N_sl.n → R3,
          let sliceMap : (Fin N_sl.n → ℝ) → R3 := fun w => ∑ i : Fin N_sl.n, w i • slicePos i
          slicePos (C r m) = 0 ∧
          Set.InjOn sliceMap (N_sl.closedStar (C r m)) ∧
          (∀ w ∈ N_sl.closedStar (C r m),
            (sliceMap w) 2 = (pecsLinEval u (π_sl w) - c_star) / ε_star - ((m.val : ℝ) - 2)) ∧
          (∃ ε > 0, Metric.ball (0 : R3) ε ⊆ sliceMap '' N_sl.closedStar (C r m))) :=
by
  intro M B_in B_out u c_star ε_star
    hε hPECS_M hClosed_Bin hClosed_Bout hDisj_B hUnion_B hEval_Bin hEval_Bout hVert_avoid

  
  have hSingle_nn : ∀ {n₀ : ℕ} (v i : Fin n₀),
      (0 : ℝ) ≤ (Pi.single v (1 : ℝ) : Fin n₀ → ℝ) i := by
    intro n₀ v i
    by_cases h : i = v
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]

  have hSingle_sum : ∀ {n₀ : ℕ} (v : Fin n₀),
      ∑ i : Fin n₀, (Pi.single v (1 : ℝ) : Fin n₀ → ℝ) i = 1 := by
    intro n₀ v
    rw [Finset.sum_eq_single v]
    · simp
    · intro i _ hiv; simp [Pi.single_eq_of_ne hiv]
    · intro hv; exact absurd (Finset.mem_univ v) hv

  have hSimp_single : ∀ {n₀ : ℕ} {s : Finset (Fin n₀)} {v : Fin n₀},
      v ∈ s → (Pi.single v (1 : ℝ) : Fin n₀ → ℝ) ∈ zhSimplexCarrier n₀ s := by
    intro n₀ s v hv
    refine ⟨hSingle_nn v, hSingle_sum v, ?_⟩
    intro i hi
    have hne : i ≠ v := fun heq => hi (heq ▸ hv)
    simp [Pi.single_eq_of_ne hne]

  have hDecomp_vec : ∀ {m₁ : ℕ} (w : Fin m₁ → ℝ),
      w = ∑ i : Fin m₁, w i • Pi.single i (1 : ℝ) := by
    intro m₁ w
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj

  have hSimp_mono : ∀ {n₀ : ℕ} {s₁ s₂ : Finset (Fin n₀)},
      s₁ ⊆ s₂ → zhSimplexCarrier n₀ s₁ ⊆ zhSimplexCarrier n₀ s₂ := by
    intro n₀ s₁ s₂ hsub w hw
    exact ⟨hw.1, hw.2.1, fun i hi => hw.2.2 i (fun his₁ => hi (hsub his₁))⟩

  have hSimp_convex : ∀ (n₀ : ℕ) (s : Finset (Fin n₀)), Convex ℝ (zhSimplexCarrier n₀ s) := by
    intro n₀ s x hx y hy a b ha hb hab
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hx.2.1, hy.2.1]
      linarith
    · intro i hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.2.2 i hi, hy.2.2 i hi, mul_zero,
        add_zero]

  have hSimp_compact : ∀ (n₀ : ℕ) (s : Finset (Fin n₀)), IsCompact (zhSimplexCarrier n₀ s) := by
    intro n₀ s
    have hBox : IsCompact (Set.pi Set.univ (fun _ : Fin n₀ => Set.Icc (0 : ℝ) 1)) :=
      isCompact_univ_pi (fun _ => isCompact_Icc)
    have hClosed : IsClosed (zhSimplexCarrier n₀ s) := by
      have hEq : zhSimplexCarrier n₀ s =
          (⋂ i : Fin n₀, {w : Fin n₀ → ℝ | 0 ≤ w i}) ∩
          {w : Fin n₀ → ℝ | ∑ i : Fin n₀, w i = 1} ∩
          (⋂ i : Fin n₀, ⋂ (_ : i ∉ s), {w : Fin n₀ → ℝ | w i = 0}) := by
        ext w
        simp only [zhSimplexCarrier, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
        tauto
      rw [hEq]
      exact ((isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))).inter
        (isClosed_eq (continuous_finset_sum _ (fun i _ => continuous_apply i))
          continuous_const)).inter
        (isClosed_iInter (fun i =>
          isClosed_iInter (fun _ => isClosed_eq (continuous_apply i) continuous_const)))
    refine IsCompact.of_isClosed_subset hBox hClosed ?_
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    calc w i ≤ ∑ j : Fin n₀, w j :=
          Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
      _ = 1 := hw.2.1

  have hStar_compact : ∀ (K : ZHCombMan3) (v : Fin K.n), IsCompact (K.closedStar v) := by
    intro K v
    let stTets := (K.tets.filter (fun t => decide (v ∈ zhTetFinset t))).toFinset
    have hEq : K.closedStar v = ⋃ t ∈ stTets, zhSimplexCarrier K.n (zhTetFinset t) := by
      ext w
      simp only [ZHCombMan3.closedStar, Set.mem_setOf_eq, Set.mem_iUnion, stTets,
        List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun ⟨t, ht, hv, hw⟩ => ⟨t, ⟨ht, hv⟩, hw⟩,
             fun ⟨t, ⟨ht, hv⟩, hw⟩ => ⟨t, ht, hv, hw⟩⟩
    rw [hEq]
    exact stTets.finite_toSet.isCompact_biUnion (fun t _ => hSimp_compact K.n (zhTetFinset t))

  have hBdry_sub_carr : ∀ K : ZHCombMan3, K.bdryCarrier ⊆ K.carrier := by
    rintro K w ⟨f, ⟨_, hlen1⟩, hw_f⟩
    cases hL : K.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) with
    | nil => rw [hL] at hlen1; simp at hlen1
    | cons t ts =>
      have ht_mem : t ∈ K.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) := by
        rw [hL]; exact List.mem_cons_self
      rw [List.mem_filter] at ht_mem
      have hf_sub : f ⊆ zhTetFinset t := of_decide_eq_true ht_mem.2
      exact ⟨t, ht_mem.1, hSimp_mono hf_sub hw_f⟩

  have hStar_sub_carr : ∀ (K : ZHCombMan3) (v : Fin K.n), K.closedStar v ⊆ K.carrier := by
    rintro K v w ⟨t, ht, _, hw⟩
    exact ⟨t, ht, hw⟩

  have hLinEval_single : ∀ x : Fin M.n, pecsLinEval u (Pi.single x (1 : ℝ)) = u x := by
    intro x
    dsimp [pecsLinEval]
    rw [Finset.sum_eq_single x]
    · simp
    · intro i _ hix; simp [Pi.single_eq_of_ne hix]
    · intro hx; exact absurd (Finset.mem_univ x) hx

  have hLinEval_linear : ∀ (α β : ℝ) (x y : Fin M.n → ℝ),
      pecsLinEval u (α • x + β • y) = α * pecsLinEval u x + β * pecsLinEval u y := by
    intro α β x y
    dsimp only [pecsLinEval]
    calc ∑ i : Fin M.n, u i * (α • x + β • y) i
        = ∑ i : Fin M.n, (α * (u i * x i) + β * (u i * y i)) :=
          Finset.sum_congr rfl (fun i _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
      _ = α * (∑ i : Fin M.n, u i * x i) + β * (∑ i : Fin M.n, u i * y i) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

  have hCard4_distinct : ∀ {n₀ : ℕ} (t : Fin n₀ × Fin n₀ × Fin n₀ × Fin n₀),
      (zhTetFinset t).card = 4 →
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by
    rintro n₀ ⟨a, b, c, d⟩ h4
    dsimp only [zhTetFinset] at h4 ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq
    · have hsub : ({a, c, d} : Finset (Fin n₀)) = {a, a, c, d} := by ext x; simp
      rw [← hsub] at h4
      have hle : ({a, c, d} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({a, b, d} : Finset (Fin n₀)) = {a, b, a, d} := by ext x; simp; tauto
      rw [← hsub] at h4
      have hle : ({a, b, d} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({a, b, c} : Finset (Fin n₀)) = {a, b, c, a} := by ext x; simp; tauto
      rw [← hsub] at h4
      have hle : ({a, b, c} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({a, b, d} : Finset (Fin n₀)) = {a, b, b, d} := by ext x; simp
      rw [← hsub] at h4
      have hle : ({a, b, d} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({a, b, c} : Finset (Fin n₀)) = {a, b, c, b} := by ext x; simp; tauto
      rw [← hsub] at h4
      have hle : ({a, b, c} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({a, b, c} : Finset (Fin n₀)) = {a, b, c, c} := by ext x; simp
      rw [← hsub] at h4
      have hle : ({a, b, c} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega

  
  have hFaceExhaust : ∀ {n₀ : ℕ} (t : Fin n₀ × Fin n₀ × Fin n₀ × Fin n₀) (a b c : Fin n₀),
      a ≠ b → a ≠ c → b ≠ c →
      a ∈ zhTetFinset t → b ∈ zhTetFinset t → c ∈ zhTetFinset t →
      zhTetHasOrientedFace t a b c = true ∨ zhTetHasOrientedFace t a c b = true := by
    rintro n₀ ⟨v₀, v₁, v₂, v₃⟩ a b c hab hac hbc ha hb hc
    simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at ha hb hc
    rcases ha with rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl
    all_goals (try exact absurd rfl hab)
    all_goals (try exact absurd rfl hac)
    all_goals (try exact absurd rfl hbc)
    all_goals simp [zhTetHasOrientedFace, zhEvenCycle3]

  let mkLinR3 : ∀ {n₀ : ℕ} (pos : Fin n₀ → R3), (Fin n₀ → ℝ) →ₗ[ℝ] R3 := fun pos =>
    { toFun := fun w => ∑ i, w i • pos i
      map_add' := fun x y => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }

  have hMkLin_single : ∀ {n₀ : ℕ} (pos : Fin n₀ → R3) (v : Fin n₀),
      mkLinR3 pos (Pi.single v (1 : ℝ)) = pos v := by
    intro n₀ pos v
    change ∑ i : Fin n₀, (Pi.single v (1 : ℝ) : Fin n₀ → ℝ) i • pos i = pos v
    rw [Finset.sum_eq_single v]
    · simp
    · intro i _ hiv; simp [Pi.single_eq_of_ne hiv]
    · intro hv; exact absurd (Finset.mem_univ v) hv

  have hMkLin_pull : ∀ {n₁ : ℕ} (π : (Fin n₁ → ℝ) →ₗ[ℝ] (Fin M.n → ℝ))
      (L : (Fin M.n → ℝ) →ₗ[ℝ] R3) (w : Fin n₁ → ℝ),
      mkLinR3 (fun i : Fin n₁ => L (π (Pi.single i (1 : ℝ)))) w = L (π w) := by
    intro n₁ π L w
    change ∑ i : Fin n₁, w i • L (π (Pi.single i (1 : ℝ))) = L (π w)
    conv_rhs => rw [hDecomp_vec w]
    rw [map_sum, map_sum]
    exact (Finset.sum_congr rfl (fun i _ => by rw [map_smul, map_smul])).symm

  have hFourthVert : ∀ {α : Type} [DecidableEq α] {T S : Finset α},
      S ⊆ T → T.card = 4 → S.card = 3 → ∃ d ∈ T, d ∉ S ∧ T = insert d S := by
    intro α _ T S hST hT4 hS3
    have hsd : (T \ S).card + S.card = T.card := Finset.card_sdiff_add_card_eq_card hST
    have h1 : (T \ S).card = 1 := by omega
    obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp h1
    have hd_mem : d ∈ T \ S := by rw [hd_eq]; simp
    rcases Finset.mem_sdiff.mp hd_mem with ⟨hdT, hdnS⟩
    refine ⟨d, hdT, hdnS, ?_⟩
    ext x
    constructor
    · intro hxT
      by_cases hxS : x ∈ S
      · exact Finset.mem_insert_of_mem hxS
      · have hx_sd : x ∈ T \ S := Finset.mem_sdiff.mpr ⟨hxT, hxS⟩
        rw [hd_eq] at hx_sd
        exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hx_sd))
    · intro hx
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact hdT
      · exact hST hxS

  have hAvoidCompact : ∀ {E : Type} [MetricSpace E] {K : Set E} {x₀ : E},
      IsCompact K → x₀ ∉ K → ∃ δ > 0, ∀ y : E, dist y x₀ < δ → y ∉ K := by
    intro E _ K x₀ hK hx₀
    obtain ⟨δ, hδ_pos, hBall⟩ := Metric.isOpen_iff.mp hK.isClosed.isOpen_compl x₀ hx₀
    exact ⟨δ, hδ_pos, fun y hy => hBall hy⟩

  have hFaceDet : ∀ {n₀ : ℕ} (P : Fin n₀ → R3)
      (t : Fin n₀ × Fin n₀ × Fin n₀ × Fin n₀) (a b c d : Fin n₀),
      d ∈ zhTetFinset t →
      d ≠ a → d ≠ b → d ≠ c →
      zhTetHasOrientedFace t a b c = true →
      det3Vec (P t.2.1 - P t.1) (P t.2.2.1 - P t.1) (P t.2.2.2 - P t.1) =
        - det3Vec (P b - P a) (P c - P a) (P d - P a) := by
    rintro n₀ P ⟨x₀, x₁, x₂, x₃⟩ a b c d hd hda hdb hdc hori
    simp only [zhTetHasOrientedFace, zhEvenCycle3, Bool.or_eq_true, decide_eq_true_eq] at hori
    simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hori with (((⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) |
                       (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)) |
                      (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)) |
                     (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    all_goals {
      rcases hd with rfl | rfl | rfl | rfl
      all_goals (try exact absurd rfl hda)
      all_goals (try exact absurd rfl hdb)
      all_goals (try exact absurd rfl hdc)
      all_goals (simp only [det3Vec, PiLp.sub_apply]; ring)
    }

  
  have hOri_props : ∀ {n₀ : ℕ} (t : Fin n₀ × Fin n₀ × Fin n₀ × Fin n₀) (a b c : Fin n₀),
      (zhTetFinset t).card = 4 →
      zhTetHasOrientedFace t a b c = true →
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t ∧ c ∈ zhTetFinset t := by
    intro n₀ t a b c h4 hori
    obtain ⟨h12, h13, h14, h23, h24, h34⟩ := hCard4_distinct t h4
    rcases t with ⟨v₀, v₁, v₂, v₃⟩
    dsimp only at h12 h13 h14 h23 h24 h34
    simp only [zhTetHasOrientedFace, zhEvenCycle3, Bool.or_eq_true, decide_eq_true_eq] at hori
    rcases hori with (((⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) |
                       (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)) |
                      (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)) |
                     (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    all_goals {
      refine ⟨?_, ?_, ?_, by simp [zhTetFinset], by simp [zhTetFinset], by simp [zhTetFinset]⟩
      all_goals (intro h; first
        | exact h12 h | exact h12 h.symm
        | exact h13 h | exact h13 h.symm
        | exact h14 h | exact h14 h.symm
        | exact h23 h | exact h23 h.symm
        | exact h24 h | exact h24 h.symm
        | exact h34 h | exact h34 h.symm)
    }

  have hComb4 : ∀ {n₀ : ℕ} {s : Finset (Fin n₀)} (x₀ x₁ x₂ x₃ : Fin n₀) (c₀ c₁ c₂ c₃ : ℝ),
      ({x₀, x₁, x₂, x₃} : Finset (Fin n₀)) ⊆ s →
      0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ c₃ →
      c₀ + c₁ + c₂ + c₃ = 1 →
      (c₀ • Pi.single x₀ (1 : ℝ) + c₁ • Pi.single x₁ (1 : ℝ) +
       c₂ • Pi.single x₂ (1 : ℝ) + c₃ • Pi.single x₃ (1 : ℝ)) ∈ zhSimplexCarrier n₀ s := by
    intro n₀ s x₀ x₁ x₂ x₃ c₀ c₁ c₂ c₃ hsub hc₀ hc₁ hc₂ hc₃ hsum
    apply hSimp_mono hsub
    refine ⟨?_, ?_, ?_⟩
    · intro i
      exact add_nonneg (add_nonneg (add_nonneg
        (mul_nonneg hc₀ (hSingle_nn x₀ i))
        (mul_nonneg hc₁ (hSingle_nn x₁ i)))
        (mul_nonneg hc₂ (hSingle_nn x₂ i)))
        (mul_nonneg hc₃ (hSingle_nn x₃ i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hSingle_sum]
      linarith
    · intro i hi
      have h0 : i ≠ x₀ := fun h => hi (by simp [h])
      have h1 : i ≠ x₁ := fun h => hi (by simp [h])
      have h2 : i ≠ x₂ := fun h => hi (by simp [h])
      have h3 : i ≠ x₃ := fun h => hi (by simp [h])
      simp [Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h1,
        Pi.single_eq_of_ne h2, Pi.single_eq_of_ne h3]

  have hCramer3 : ∀ (U V W₁ W₂ : R3),
      det3Vec U V W₁ ≠ 0 →
      W₂ = (det3Vec W₂ V W₁ / det3Vec U V W₁) • U +
           (det3Vec U W₂ W₁ / det3Vec U V W₁) • V +
           (det3Vec U V W₂ / det3Vec U V W₁) • W₁ := by
    intro U V W₁ W₂ hδ₁
    ext k
    fin_cases k
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hδ₁]
      change W₂ 0 * det3Vec U V W₁ =
        det3Vec W₂ V W₁ * U 0 + det3Vec U W₂ W₁ * V 0 + det3Vec U V W₂ * W₁ 0
      dsimp [det3Vec]; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hδ₁]
      change W₂ 1 * det3Vec U V W₁ =
        det3Vec W₂ V W₁ * U 1 + det3Vec U W₂ W₁ * V 1 + det3Vec U V W₂ * W₁ 1
      dsimp [det3Vec]; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hδ₁]
      change W₂ 2 * det3Vec U V W₁ =
        det3Vec W₂ V W₁ * U 2 + det3Vec U W₂ W₁ * V 2 + det3Vec U V W₂ * W₁ 2
      dsimp [det3Vec]; ring

  have hSameSideClash : ∀ {n₀ : ℕ} (L : (Fin n₀ → ℝ) →ₗ[ℝ] R3)
      (s₁ s₂ : Finset (Fin n₀)) (a b c d₁ d₂ : Fin n₀),
      ({a, b, c, d₁} : Finset (Fin n₀)) ⊆ s₁ →
      ({a, b, c, d₂} : Finset (Fin n₀)) ⊆ s₂ →
      d₂ ≠ a → d₂ ≠ b → d₂ ≠ c → d₂ ≠ d₁ →
      Set.InjOn L (zhSimplexCarrier n₀ s₁ ∪ zhSimplexCarrier n₀ s₂) →
      ¬ (0 < det3Vec (L (Pi.single b 1) - L (Pi.single a 1))
                     (L (Pi.single c 1) - L (Pi.single a 1))
                     (L (Pi.single d₁ 1) - L (Pi.single a 1)) *
             det3Vec (L (Pi.single b 1) - L (Pi.single a 1))
                     (L (Pi.single c 1) - L (Pi.single a 1))
                     (L (Pi.single d₂ 1) - L (Pi.single a 1))) := by
    intro n₀ L s₁ s₂ a b c d₁ d₂ hsub₁ hsub₂ hd₂a hd₂b hd₂c hd₂d₁ hInjL hPosProd
    let P : Fin n₀ → R3 := fun v => L (Pi.single v (1 : ℝ))
    let U : R3 := P b - P a
    let V : R3 := P c - P a
    let W₁ : R3 := P d₁ - P a
    let W₂ : R3 := P d₂ - P a
    change 0 < det3Vec U V W₁ * det3Vec U V W₂ at hPosProd
    let δ₁ : ℝ := det3Vec U V W₁
    let δ₂ : ℝ := det3Vec U V W₂
    have hδ₁_ne : det3Vec U V W₁ ≠ 0 :=
      fun h0 => by rw [h0, zero_mul] at hPosProd; linarith
    have hCram := hCramer3 U V W₁ W₂ hδ₁_ne
    let lam_b : ℝ := det3Vec W₂ V W₁ / δ₁
    let lam_c : ℝ := det3Vec U W₂ W₁ / δ₁
    let lam_1 : ℝ := δ₂ / δ₁
    change W₂ = lam_b • U + lam_c • V + lam_1 • W₁ at hCram
    have hlam1_pos : 0 < lam_1 := by
      have hsq : 0 < δ₁ ^ 2 := sq_pos_of_ne_zero hδ₁_ne
      have hid : lam_1 * δ₁ ^ 2 = δ₁ * δ₂ := by
        dsimp [lam_1, δ₁, δ₂]; field_simp [hδ₁_ne]
      nlinarith [hPosProd, hsq, hid]
    let D_c : ℝ := 8 * (1 + |lam_b| + |lam_c| + lam_1)
    have hDc_pos : 0 < D_c := by
      dsimp [D_c]; linarith [abs_nonneg lam_b, abs_nonneg lam_c, hlam1_pos]
    let ε_c : ℝ := 1 / D_c
    have hεc_pos : 0 < ε_c := one_div_pos.mpr hDc_pos
    have hεc_mul : ε_c * D_c = 1 := one_div_mul_cancel (ne_of_gt hDc_pos)
    have hεc_le : ε_c ≤ 1 / 8 := by
      dsimp [D_c] at hεc_mul
      nlinarith [abs_nonneg lam_b, abs_nonneg lam_c, hlam1_pos, hεc_pos]
    have hbd_b : |ε_c * lam_b| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_pos hεc_pos]
      dsimp [D_c] at hεc_mul
      nlinarith [abs_nonneg lam_b, abs_nonneg lam_c, hlam1_pos]
    have hbd_c : |ε_c * lam_c| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_pos hεc_pos]
      dsimp [D_c] at hεc_mul
      nlinarith [abs_nonneg lam_b, abs_nonneg lam_c, hlam1_pos]
    have hbd_sum : |ε_c * (lam_b + lam_c + lam_1)| ≤ 1 / 8 := by
      have htri : |lam_b + lam_c + lam_1| ≤ |lam_b| + |lam_c| + lam_1 := by
        have h1 := abs_add_le (lam_b + lam_c) lam_1
        have h2 := abs_add_le lam_b lam_c
        linarith [abs_of_pos hlam1_pos]
      calc |ε_c * (lam_b + lam_c + lam_1)|
          = ε_c * |lam_b + lam_c + lam_1| := by rw [abs_mul, abs_of_pos hεc_pos]
        _ ≤ ε_c * (|lam_b| + |lam_c| + lam_1) := mul_le_mul_of_nonneg_left htri (le_of_lt hεc_pos)
        _ ≤ 1 / 8 := by dsimp [D_c] at hεc_mul; nlinarith [abs_nonneg lam_b, abs_nonneg lam_c, hlam1_pos]
    let c_base : ℝ := (1 - ε_c) / 3
    let z₂ : Fin n₀ → ℝ :=
      c_base • Pi.single a (1 : ℝ) + c_base • Pi.single b (1 : ℝ) +
      c_base • Pi.single c (1 : ℝ) + ε_c • Pi.single d₂ (1 : ℝ)
    let z₁ : Fin n₀ → ℝ :=
      (c_base + ε_c - ε_c * (lam_b + lam_c + lam_1)) • Pi.single a (1 : ℝ) +
      (c_base + ε_c * lam_b) • Pi.single b (1 : ℝ) +
      (c_base + ε_c * lam_c) • Pi.single c (1 : ℝ) +
      (ε_c * lam_1) • Pi.single d₁ (1 : ℝ)
    have hz₂_mem : z₂ ∈ zhSimplexCarrier n₀ s₂ :=
      hComb4 a b c d₂ c_base c_base c_base ε_c hsub₂
        (by dsimp [c_base]; linarith) (by dsimp [c_base]; linarith)
        (by dsimp [c_base]; linarith) (le_of_lt hεc_pos)
        (by dsimp [c_base]; ring)
    have hz₁_mem : z₁ ∈ zhSimplexCarrier n₀ s₁ :=
      hComb4 a b c d₁
        (c_base + ε_c - ε_c * (lam_b + lam_c + lam_1))
        (c_base + ε_c * lam_b)
        (c_base + ε_c * lam_c)
        (ε_c * lam_1)
        hsub₁
        (by dsimp [c_base]; linarith [(abs_le.mp hbd_sum).2])
        (by dsimp [c_base]; linarith [(abs_le.mp hbd_b).1])
        (by dsimp [c_base]; linarith [(abs_le.mp hbd_c).1])
        (le_of_lt (mul_pos hεc_pos hlam1_pos))
        (by dsimp [c_base]; ring)
    have hL_eq : L z₁ = L z₂ := by
      dsimp [z₁, z₂]
      simp only [map_add, map_smul]
      change (c_base + ε_c - ε_c * (lam_b + lam_c + lam_1)) • P a +
             (c_base + ε_c * lam_b) • P b +
             (c_base + ε_c * lam_c) • P c +
             (ε_c * lam_1) • P d₁ =
             c_base • P a + c_base • P b + c_base • P c + ε_c • P d₂
      have hPd₂ : P d₂ = P a + (lam_b • U + lam_c • V + lam_1 • W₁) := by
        have hw : W₂ = P d₂ - P a := rfl
        rw [← hCram, hw]; abel
      rw [hPd₂]
      dsimp [U, V, W₁]
      ext k
      fin_cases k <;> {
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      }
    have hz_eq : z₁ = z₂ := hInjL (Or.inl hz₁_mem) (Or.inr hz₂_mem) hL_eq
    have hd₂_val := congrFun hz_eq d₂
    dsimp [z₁, z₂] at hd₂_val
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne hd₂a, Pi.single_eq_of_ne hd₂b,
      Pi.single_eq_of_ne hd₂c, Pi.single_eq_of_ne hd₂d₁] at hd₂_val
    linarith [hεc_pos]

  
  have hGenFacesBdry : ∀ (N_sl : ZHCombMan3)
      (π_sl : (Fin N_sl.n → ℝ) →ₗ[ℝ] (Fin M.n → ℝ))
      (O' : Fin M.n → Fin N_sl.n),
      Function.Injective O' →
      (∀ v : Fin M.n, π_sl (Pi.single (O' v) (1 : ℝ)) = Pi.single v (1 : ℝ)) →
      (N_sl.tets.map zhTetFinset).Nodup →
      (∀ t' ∈ N_sl.tets, (zhTetFinset t').card = 4) →
      (∀ t' ∈ N_sl.tets, ∃ t ∈ M.tets, pecsTetRefinesPos π_sl t' t) →
      Set.InjOn π_sl N_sl.carrier →
      π_sl '' N_sl.carrier = M.carrier →
      (∀ t ∈ M.tets, ∀ f ⊆ zhTetFinset t, f.card = 3 →
        ((∀ v ∈ f, u v < c_star - 2 * ε_star) ∨ (∀ v ∈ f, c_star + 2 * ε_star < u v)) →
        ∃ t' ∈ N_sl.tets, f.image O' ⊆ zhTetFinset t') →
      (∀ t₁' ∈ N_sl.tets, ∀ t₂' ∈ N_sl.tets, t₁' ≠ t₂' → ∀ a b c : Fin N_sl.n,
        ¬ (zhTetHasOrientedFace t₁' a b c = true ∧ zhTetHasOrientedFace t₂' a b c = true)) ∧
      (∀ f : Finset (Fin N_sl.n), f.card = 3 →
        (∃ t' ∈ N_sl.tets, f ⊆ zhTetFinset t') →
        (N_sl.tets.filter (fun t' => decide (f ⊆ zhTetFinset t'))).length = 1 ∨
        (N_sl.tets.filter (fun t' => decide (f ⊆ zhTetFinset t'))).length = 2) ∧
      π_sl '' N_sl.bdryCarrier = M.bdryCarrier := by
    intro N_sl π_sl O' hO'_inj hπ_O hN_nodup hN_card4 hRef hInj hImg hUnsplitFace

    have hFaceDim : ∀ (f' : Finset (Fin N_sl.n)) (S : Finset (Fin M.n)),
        f'.card = 3 →
        zhSimplexCarrier N_sl.n f' ⊆ N_sl.carrier →
        π_sl '' zhSimplexCarrier N_sl.n f' ⊆ zhSimplexCarrier M.n S →
        3 ≤ S.card := by
      intro f' S hf'3 hSub_carr hImg_sub
      obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hf'3
      have hx_f : (Pi.single x (1 : ℝ) : Fin N_sl.n → ℝ) ∈ zhSimplexCarrier N_sl.n {x, y, z} :=
        hSimp_single (by simp)
      have hy_f : (Pi.single y (1 : ℝ) : Fin N_sl.n → ℝ) ∈ zhSimplexCarrier N_sl.n {x, y, z} :=
        hSimp_single (by simp)
      have hz_f : (Pi.single z (1 : ℝ) : Fin N_sl.n → ℝ) ∈ zhSimplexCarrier N_sl.n {x, y, z} :=
        hSimp_single (by simp)
      have hwx : π_sl (Pi.single x 1) ∈ zhSimplexCarrier M.n S := hImg_sub ⟨_, hx_f, rfl⟩
      have hwy : π_sl (Pi.single y 1) ∈ zhSimplexCarrier M.n S := hImg_sub ⟨_, hy_f, rfl⟩
      have hwz : π_sl (Pi.single z 1) ∈ zhSimplexCarrier M.n S := hImg_sub ⟨_, hz_f, rfl⟩
      by_contra hlt3
      have hle2 : S.card ≤ 2 := by omega
      interval_cases hSc : S.card
      · have hS_emp : S = ∅ := Finset.card_eq_zero.mp hSc
        rw [hS_emp] at hwx
        have hsum0 : ∑ i : Fin M.n, (π_sl (Pi.single x 1)) i = 0 :=
          Finset.sum_eq_zero (fun i _ => hwx.2.2 i (by simp))
        linarith [hwx.2.1]
      · obtain ⟨v₀, rfl⟩ := Finset.card_eq_one.mp hSc
        have hUniq1 : ∀ u₁ ∈ zhSimplexCarrier M.n {v₀}, u₁ = Pi.single v₀ (1 : ℝ) := by
          intro u₁ hu₁
          have hu_v0 : u₁ v₀ = 1 := by
            rw [← hu₁.2.1, Finset.sum_eq_single v₀]
            · intro i _ hiv; exact hu₁.2.2 i (by simp [hiv])
            · intro hv; exact absurd (Finset.mem_univ v₀) hv
          ext i
          by_cases hi : i = v₀
          · subst hi; simp [hu_v0]
          · rw [hu₁.2.2 i (by simp [hi]), Pi.single_eq_of_ne hi]
        have hπ_eq : π_sl (Pi.single x 1) = π_sl (Pi.single y 1) :=
          (hUniq1 _ hwx).trans (hUniq1 _ hwy).symm
        have hxy_eq : (Pi.single x (1 : ℝ) : Fin N_sl.n → ℝ) = Pi.single y 1 :=
          hInj (hSub_carr hx_f) (hSub_carr hy_f) hπ_eq
        have h10 := congrFun hxy_eq x
        simp [Pi.single_eq_of_ne hxy] at h10
      · obtain ⟨v₀, v₁, hv01, rfl⟩ := Finset.card_eq_two.mp hSc
        have hUniq2 : ∀ u₁ ∈ zhSimplexCarrier M.n {v₀, v₁},
            ∀ u₂ ∈ zhSimplexCarrier M.n {v₀, v₁}, u₁ v₁ = u₂ v₁ → u₁ = u₂ := by
          intro u₁ hu₁ u₂ hu₂ hv1_eq
          have hsum_pair : ∀ u₀ ∈ zhSimplexCarrier M.n {v₀, v₁}, u₀ v₀ + u₀ v₁ = 1 := by
            intro u₀ hu₀
            rw [← Finset.sum_pair hv01]
            calc ∑ i ∈ ({v₀, v₁} : Finset (Fin M.n)), u₀ i
                = ∑ i : Fin M.n, u₀ i :=
                  Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hu₀.2.2 i hi)
              _ = 1 := hu₀.2.1
          have h1 := hsum_pair u₁ hu₁
          have h2 := hsum_pair u₂ hu₂
          ext i
          by_cases hi0 : i = v₀
          · subst hi0; linarith
          · by_cases hi1 : i = v₁
            · subst hi1; exact hv1_eq
            · have hni : i ∉ ({v₀, v₁} : Finset (Fin M.n)) := by simp [hi0, hi1]
              rw [hu₁.2.2 i hni, hu₂.2.2 i hni]
        let wx := π_sl (Pi.single x 1)
        let wy := π_sl (Pi.single y 1)
        let wz := π_sl (Pi.single z 1)
        let d_y : ℝ := wy v₁ - wx v₁
        let d_z : ℝ := wz v₁ - wx v₁
        let α_y : ℝ := if d_y = 0 then 1 else -d_z
        let α_z : ℝ := if d_y = 0 then 0 else d_y
        have hα_orth : α_y * d_y + α_z * d_z = 0 := by
          dsimp [α_y, α_z]
          by_cases hdy : d_y = 0
          · simp [hdy]
          · simp [hdy]; ring
        have hα_ne : α_y ≠ 0 ∨ α_z ≠ 0 := by
          dsimp [α_y, α_z]
          by_cases hdy : d_y = 0
          · left; simp [hdy]
          · right; simp [hdy]
        let denom : ℝ := 6 * (1 + |α_y| + |α_z|)
        have hdenom_pos : 0 < denom := by
          dsimp [denom]; linarith [abs_nonneg α_y, abs_nonneg α_z]
        let ε_p : ℝ := 1 / denom
        have hε_pos : 0 < ε_p := one_div_pos.mpr hdenom_pos
        have hε_mul : ε_p * denom = 1 := one_div_mul_cancel (ne_of_gt hdenom_pos)
        have hbd_y : |ε_p * α_y| ≤ 1 / 6 := by
          rw [abs_mul, abs_of_pos hε_pos]
          dsimp [denom] at hε_mul
          nlinarith [abs_nonneg α_y, abs_nonneg α_z]
        have hbd_z : |ε_p * α_z| ≤ 1 / 6 := by
          rw [abs_mul, abs_of_pos hε_pos]
          dsimp [denom] at hε_mul
          nlinarith [abs_nonneg α_y, abs_nonneg α_z]
        have hbd_yz : |ε_p * (α_y + α_z)| ≤ 1 / 6 := by
          calc |ε_p * (α_y + α_z)|
              = |ε_p * α_y + ε_p * α_z| := by ring_nf
            _ ≤ |ε_p * α_y| + |ε_p * α_z| := abs_add_le _ _
            _ = ε_p * (|α_y| + |α_z|) := by
                rw [abs_mul, abs_mul, abs_of_pos hε_pos]; ring
            _ ≤ 1 / 6 := by dsimp [denom] at hε_mul; nlinarith [abs_nonneg α_y, abs_nonneg α_z]
        let mkComb : ℝ → ℝ → ℝ → (Fin N_sl.n → ℝ) := fun a b c =>
          a • Pi.single x (1 : ℝ) + b • Pi.single y (1 : ℝ) + c • Pi.single z (1 : ℝ)
        have hComb_mem : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 1 →
            mkComb a b c ∈ zhSimplexCarrier N_sl.n {x, y, z} := by
          intro a b c ha hb hc habc
          refine ⟨?_, ?_, ?_⟩
          · intro i
            dsimp [mkComb]
            exact add_nonneg (add_nonneg (mul_nonneg ha (hSingle_nn x i))
              (mul_nonneg hb (hSingle_nn y i))) (mul_nonneg hc (hSingle_nn z i))
          · dsimp [mkComb]
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hSingle_sum]
            linarith
          · intro i hi
            have hix : i ≠ x := fun h => hi (by simp [h])
            have hiy : i ≠ y := fun h => hi (by simp [h])
            have hiz : i ≠ z := fun h => hi (by simp [h])
            dsimp [mkComb]
            simp [Pi.single_eq_of_ne hix, Pi.single_eq_of_ne hiy, Pi.single_eq_of_ne hiz]
        let p₁ := mkComb (1 / 3) (1 / 3) (1 / 3)
        let p₂ := mkComb (1 / 3 - ε_p * (α_y + α_z)) (1 / 3 + ε_p * α_y) (1 / 3 + ε_p * α_z)
        have hp₁_mem : p₁ ∈ zhSimplexCarrier N_sl.n {x, y, z} :=
          hComb_mem _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have hp₂_mem : p₂ ∈ zhSimplexCarrier N_sl.n {x, y, z} :=
          hComb_mem _ _ _
            (by linarith [(abs_le.mp hbd_yz).2])
            (by linarith [(abs_le.mp hbd_y).1])
            (by linarith [(abs_le.mp hbd_z).1])
            (by ring)
        have hπp₁ : π_sl p₁ ∈ zhSimplexCarrier M.n {v₀, v₁} := hImg_sub ⟨p₁, hp₁_mem, rfl⟩
        have hπp₂ : π_sl p₂ ∈ zhSimplexCarrier M.n {v₀, v₁} := hImg_sub ⟨p₂, hp₂_mem, rfl⟩
        have hv1_eq : (π_sl p₁) v₁ = (π_sl p₂) v₁ := by
          dsimp [p₁, p₂, mkComb]
          simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          change (1 / 3 : ℝ) * wx v₁ + (1 / 3 : ℝ) * wy v₁ + (1 / 3 : ℝ) * wz v₁ =
            (1 / 3 - ε_p * (α_y + α_z)) * wx v₁ + (1 / 3 + ε_p * α_y) * wy v₁ +
              (1 / 3 + ε_p * α_z) * wz v₁
          have hlin : (1 / 3 - ε_p * (α_y + α_z)) * wx v₁ + (1 / 3 + ε_p * α_y) * wy v₁ +
              (1 / 3 + ε_p * α_z) * wz v₁ -
              ((1 / 3 : ℝ) * wx v₁ + (1 / 3 : ℝ) * wy v₁ + (1 / 3 : ℝ) * wz v₁) =
              ε_p * (α_y * d_y + α_z * d_z) := by
            dsimp [d_y, d_z]; ring
          rw [hα_orth, mul_zero] at hlin
          linarith
        have hπ_eq : π_sl p₁ = π_sl p₂ := hUniq2 _ hπp₁ _ hπp₂ hv1_eq
        have hp_eq : p₁ = p₂ := hInj (hSub_carr hp₁_mem) (hSub_carr hp₂_mem) hπ_eq
        have hy_val := congrFun hp_eq y
        have hz_val := congrFun hp_eq z
        dsimp [p₁, p₂, mkComb] at hy_val hz_val
        simp only [Pi.single_eq_same,
          Pi.single_eq_of_ne hxy.symm, Pi.single_eq_of_ne hyz,
          Pi.single_eq_of_ne hxz.symm, Pi.single_eq_of_ne hyz.symm] at hy_val hz_val
        have hαy0 : α_y = 0 := by nlinarith
        have hαz0 : α_z = 0 := by nlinarith
        rcases hα_ne with h1 | h2
        · exact h1 hαy0
        · exact h2 hαz0

    have hChain : ∀ (L : (Fin M.n → ℝ) →ₗ[ℝ] R3)
        (t' : Fin N_sl.n × Fin N_sl.n × Fin N_sl.n × Fin N_sl.n)
        (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n),
        (zhTetFinset t).card = 4 →
        π_sl '' zhSimplexCarrier N_sl.n (zhTetFinset t') ⊆ zhSimplexCarrier M.n (zhTetFinset t) →
        det3Vec (L (π_sl (Pi.single t'.2.1 1)) - L (π_sl (Pi.single t'.1 1)))
                (L (π_sl (Pi.single t'.2.2.1 1)) - L (π_sl (Pi.single t'.1 1)))
                (L (π_sl (Pi.single t'.2.2.2 1)) - L (π_sl (Pi.single t'.1 1))) =
          det3Vec (L (Pi.single t.2.1 1) - L (Pi.single t.1 1))
                  (L (Pi.single t.2.2.1 1) - L (Pi.single t.1 1))
                  (L (Pi.single t.2.2.2 1) - L (Pi.single t.1 1)) *
          det3Vec (BraidClosure.mkR3 (π_sl (Pi.single t'.2.1 1) t.2.1)
                                     (π_sl (Pi.single t'.2.1 1) t.2.2.1)
                                     (π_sl (Pi.single t'.2.1 1) t.2.2.2) -
                   BraidClosure.mkR3 (π_sl (Pi.single t'.1 1) t.2.1)
                                     (π_sl (Pi.single t'.1 1) t.2.2.1)
                                     (π_sl (Pi.single t'.1 1) t.2.2.2))
                  (BraidClosure.mkR3 (π_sl (Pi.single t'.2.2.1 1) t.2.1)
                                     (π_sl (Pi.single t'.2.2.1 1) t.2.2.1)
                                     (π_sl (Pi.single t'.2.2.1 1) t.2.2.2) -
                   BraidClosure.mkR3 (π_sl (Pi.single t'.1 1) t.2.1)
                                     (π_sl (Pi.single t'.1 1) t.2.2.1)
                                     (π_sl (Pi.single t'.1 1) t.2.2.2))
                  (BraidClosure.mkR3 (π_sl (Pi.single t'.2.2.2 1) t.2.1)
                                     (π_sl (Pi.single t'.2.2.2 1) t.2.2.1)
                                     (π_sl (Pi.single t'.2.2.2 1) t.2.2.2) -
                   BraidClosure.mkR3 (π_sl (Pi.single t'.1 1) t.2.1)
                                     (π_sl (Pi.single t'.1 1) t.2.2.1)
                                     (π_sl (Pi.single t'.1 1) t.2.2.2)) := by
      intro L t' t h4 hSub
      obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hCard4_distinct t h4
      let P₀ : Fin M.n → R3 := fun v => L (Pi.single v (1 : ℝ))
      let P' : Fin N_sl.n → R3 := fun z => L (π_sl (Pi.single z (1 : ℝ)))
      let p_t : (Fin M.n → ℝ) → R3 :=
        fun w => BraidClosure.mkR3 (w t.2.1) (w t.2.2.1) (w t.2.2.2)
      let Q : Fin N_sl.n → R3 := fun z => p_t (π_sl (Pi.single z (1 : ℝ)))
      have hw_exp : ∀ w ∈ zhSimplexCarrier M.n (zhTetFinset t),
          L w - P₀ t.1 =
            w t.2.1 • (P₀ t.2.1 - P₀ t.1) +
            w t.2.2.1 • (P₀ t.2.2.1 - P₀ t.1) +
            w t.2.2.2 • (P₀ t.2.2.2 - P₀ t.1) := by
        intro w hw
        have hsum4 : w t.1 + w t.2.1 + w t.2.2.1 + w t.2.2.2 = 1 := by
          have h1 : ∑ i : Fin M.n, w i = ∑ i ∈ zhTetFinset t, w i :=
            (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hw.2.2 i hi)).symm
          rw [hw.2.1] at h1
          dsimp [zhTetFinset] at h1
          have hm1 : t.1 ∉ ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin M.n)) := by simp [h01, h02, h03]
          have hm2 : t.2.1 ∉ ({t.2.2.1, t.2.2.2} : Finset (Fin M.n)) := by simp [h12, h13]
          have hm3 : t.2.2.1 ∉ ({t.2.2.2} : Finset (Fin M.n)) := by simp [h23]
          rw [Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_insert hm3,
            Finset.sum_singleton] at h1
          linarith
        have hvec : w - Pi.single t.1 (1 : ℝ) =
            w t.2.1 • (Pi.single t.2.1 (1 : ℝ) - Pi.single t.1 (1 : ℝ)) +
            w t.2.2.1 • (Pi.single t.2.2.1 (1 : ℝ) - Pi.single t.1 (1 : ℝ)) +
            w t.2.2.2 • (Pi.single t.2.2.2 (1 : ℝ) - Pi.single t.1 (1 : ℝ)) := by
          ext i
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hi0 : i = t.1
          · rw [hi0]
            simp [Pi.single_eq_of_ne h01, Pi.single_eq_of_ne h02, Pi.single_eq_of_ne h03]
            linarith
          · by_cases hi1 : i = t.2.1
            · rw [hi1]
              simp [Pi.single_eq_of_ne h01.symm, Pi.single_eq_of_ne h12, Pi.single_eq_of_ne h13]
            · by_cases hi2 : i = t.2.2.1
              · rw [hi2]
                simp [Pi.single_eq_of_ne h02.symm, Pi.single_eq_of_ne h12.symm, Pi.single_eq_of_ne h23]
              · by_cases hi3 : i = t.2.2.2
                · rw [hi3]
                  simp [Pi.single_eq_of_ne h03.symm, Pi.single_eq_of_ne h13.symm, Pi.single_eq_of_ne h23.symm]
                · have hni : i ∉ zhTetFinset t := by
                    dsimp [zhTetFinset]; simp [hi0, hi1, hi2, hi3]
                  have hw0 : w i = 0 := hw.2.2 i hni
                  rw [hw0]
                  simp [Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hi1,
                    Pi.single_eq_of_ne hi2, Pi.single_eq_of_ne hi3]
        have hLvec := congrArg L hvec
        simp only [map_sub, map_add, map_smul] at hLvec
        exact hLvec
      have hP'_diff : ∀ z ∈ zhTetFinset t',
          P' z - P' t'.1 =
            (Q z - Q t'.1) 0 • (P₀ t.2.1 - P₀ t.1) +
            (Q z - Q t'.1) 1 • (P₀ t.2.2.1 - P₀ t.1) +
            (Q z - Q t'.1) 2 • (P₀ t.2.2.2 - P₀ t.1) := by
        intro z hz
        have hw_z : π_sl (Pi.single z 1) ∈ zhSimplexCarrier M.n (zhTetFinset t) :=
          hSub ⟨_, hSimp_single hz, rfl⟩
        have hw_0 : π_sl (Pi.single t'.1 1) ∈ zhSimplexCarrier M.n (zhTetFinset t) :=
          hSub ⟨_, hSimp_single (by simp [zhTetFinset]), rfl⟩
        have hz_eq := hw_exp _ hw_z
        have h0_eq := hw_exp _ hw_0
        have hsub_eq : P' z - P' t'.1 = (L (π_sl (Pi.single z 1)) - P₀ t.1) -
            (L (π_sl (Pi.single t'.1 1)) - P₀ t.1) := by dsimp [P']; abel
        rw [hsub_eq, hz_eq, h0_eq]
        dsimp [Q, p_t, BraidClosure.mkR3]
        ext k
        fin_cases k <;> {
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        }
      change det3Vec (P' t'.2.1 - P' t'.1) (P' t'.2.2.1 - P' t'.1) (P' t'.2.2.2 - P' t'.1) =
        det3Vec (P₀ t.2.1 - P₀ t.1) (P₀ t.2.2.1 - P₀ t.1) (P₀ t.2.2.2 - P₀ t.1) *
        det3Vec (Q t'.2.1 - Q t'.1) (Q t'.2.2.1 - Q t'.1) (Q t'.2.2.2 - Q t'.1)
      rw [hP'_diff t'.2.1 (by simp [zhTetFinset]),
          hP'_diff t'.2.2.1 (by simp [zhTetFinset]),
          hP'_diff t'.2.2.2 (by simp [zhTetFinset])]
      simp only [det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring

    have hNoClash_sl : ∀ t₁' ∈ N_sl.tets, ∀ t₂' ∈ N_sl.tets, t₁' ≠ t₂' → ∀ a b c : Fin N_sl.n,
        ¬ (zhTetHasOrientedFace t₁' a b c = true ∧ zhTetHasOrientedFace t₂' a b c = true) := by
      intro t₁' ht₁' t₂' ht₂' ht12' a b c ⟨o1, o2⟩
      obtain ⟨hab, hac, hbc, ha1, hb1, hc1⟩ := hOri_props t₁' a b c (hN_card4 t₁' ht₁') o1
      obtain ⟨_, _, _, ha2, hb2, hc2⟩ := hOri_props t₂' a b c (hN_card4 t₂' ht₂') o2
      let f' : Finset (Fin N_sl.n) := {a, b, c}
      have hf'3 : f'.card = 3 := Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
      have hf'_sub₁ : f' ⊆ zhTetFinset t₁' := by
        intro x hx; simp only [f', Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hf'_sub₂ : f' ⊆ zhTetFinset t₂' := by
        intro x hx; simp only [f', Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      obtain ⟨d₁', hd₁'_in, hd₁'_nin, ht₁'_set⟩ :=
        hFourthVert hf'_sub₁ (hN_card4 t₁' ht₁') hf'3
      obtain ⟨d₂', hd₂'_in, hd₂'_nin, ht₂'_set⟩ :=
        hFourthVert hf'_sub₂ (hN_card4 t₂' ht₂') hf'3
      have hd12'_ne : d₁' ≠ d₂' := by
        intro hd_eq
        have hset_eq : zhTetFinset t₁' = zhTetFinset t₂' := by
          rw [ht₁'_set, ht₂'_set, hd_eq]
        exact ht12' ((List.inj_on_of_nodup_map hN_nodup) ht₁' ht₂' hset_eq)
      have hd₁'_ne : d₁' ≠ a ∧ d₁' ≠ b ∧ d₁' ≠ c :=
        ⟨fun h => hd₁'_nin (by simp [f', h]),
         fun h => hd₁'_nin (by simp [f', h]),
         fun h => hd₁'_nin (by simp [f', h])⟩
      have hd₂'_ne : d₂' ≠ a ∧ d₂' ≠ b ∧ d₂' ≠ c :=
        ⟨fun h => hd₂'_nin (by simp [f', h]),
         fun h => hd₂'_nin (by simp [f', h]),
         fun h => hd₂'_nin (by simp [f', h])⟩
      have hsub_d₁' : ({a, b, c, d₁'} : Finset (Fin N_sl.n)) ⊆ zhTetFinset t₁' := by
        rw [ht₁'_set]; intro z hz; simp [f'] at hz ⊢; tauto
      have hsub_d₂' : ({a, b, c, d₂'} : Finset (Fin N_sl.n)) ⊆ zhTetFinset t₂' := by
        rw [ht₂'_set]; intro z hz; simp [f'] at hz ⊢; tauto
      obtain ⟨t₁, ht₁_mem, hRef₁⟩ := hRef t₁' ht₁'
      obtain ⟨t₂, ht₂_mem, hRef₂⟩ := hRef t₂' ht₂'
      by_cases ht12 : t₁ = t₂
      · 
        subst ht12
        let L_p : (Fin M.n → ℝ) →ₗ[ℝ] R3 :=
          { toFun := fun w => BraidClosure.mkR3 (w t₁.2.1) (w t₁.2.2.1) (w t₁.2.2.2)
            map_add' := fun x y => by
              ext k; fin_cases k <;> rfl
            map_smul' := fun r x => by
              ext k; fin_cases k <;> rfl }
        have hLp_inj : Set.InjOn L_p (zhSimplexCarrier M.n (zhTetFinset t₁)) := by
          intro w₁ hw₁ w₂ hw₂ heq
          obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hCard4_distinct t₁ (hPECS_M.1.2.2.1 t₁ ht₁_mem)
          have hc1 : w₁ t₁.2.1 = w₂ t₁.2.1 := by
            simpa [L_p, BraidClosure.mkR3] using congrArg (fun p : R3 => p 0) heq
          have hc2 : w₁ t₁.2.2.1 = w₂ t₁.2.2.1 := by
            simpa [L_p, BraidClosure.mkR3] using congrArg (fun p : R3 => p 1) heq
          have hc3 : w₁ t₁.2.2.2 = w₂ t₁.2.2.2 := by
            simpa [L_p, BraidClosure.mkR3] using congrArg (fun p : R3 => p 2) heq
          have hsum4_eq : ∀ w ∈ zhSimplexCarrier M.n (zhTetFinset t₁),
              w t₁.1 + w t₁.2.1 + w t₁.2.2.1 + w t₁.2.2.2 = 1 := by
            intro w hw
            have h1 : ∑ i : Fin M.n, w i = ∑ i ∈ zhTetFinset t₁, w i :=
              (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hw.2.2 i hi)).symm
            rw [hw.2.1] at h1
            dsimp [zhTetFinset] at h1
            have hm1 : t₁.1 ∉ ({t₁.2.1, t₁.2.2.1, t₁.2.2.2} : Finset (Fin M.n)) := by simp [h01, h02, h03]
            have hm2 : t₁.2.1 ∉ ({t₁.2.2.1, t₁.2.2.2} : Finset (Fin M.n)) := by simp [h12, h13]
            have hm3 : t₁.2.2.1 ∉ ({t₁.2.2.2} : Finset (Fin M.n)) := by simp [h23]
            rw [Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_insert hm3,
              Finset.sum_singleton] at h1
            linarith
          have hs1 := hsum4_eq w₁ hw₁
          have hs2 := hsum4_eq w₂ hw₂
          have hc0 : w₁ t₁.1 = w₂ t₁.1 := by linarith
          ext i
          by_cases hi0 : i = t₁.1
          · rw [hi0, hc0]
          · by_cases hi1 : i = t₁.2.1
            · rw [hi1, hc1]
            · by_cases hi2 : i = t₁.2.2.1
              · rw [hi2, hc2]
              · by_cases hi3 : i = t₁.2.2.2
                · rw [hi3, hc3]
                · have hni : i ∉ zhTetFinset t₁ := by
                    dsimp [zhTetFinset]; simp [hi0, hi1, hi2, hi3]
                  rw [hw₁.2.2 i hni, hw₂.2.2 i hni]
        let L' : (Fin N_sl.n → ℝ) →ₗ[ℝ] R3 := L_p.comp π_sl
        let P' : Fin N_sl.n → R3 := fun z => L' (Pi.single z (1 : ℝ))
        have hJac₁ : 0 < det3Vec (P' t₁'.2.1 - P' t₁'.1)
            (P' t₁'.2.2.1 - P' t₁'.1) (P' t₁'.2.2.2 - P' t₁'.1) := hRef₁.2
        have hJac₂ : 0 < det3Vec (P' t₂'.2.1 - P' t₂'.1)
            (P' t₂'.2.2.1 - P' t₂'.1) (P' t₂'.2.2.2 - P' t₂'.1) := hRef₂.2
        have hDf₁ := hFaceDet P' t₁' a b c d₁' hd₁'_in hd₁'_ne.1 hd₁'_ne.2.1 hd₁'_ne.2.2 o1
        have hDf₂ := hFaceDet P' t₂' a b c d₂' hd₂'_in hd₂'_ne.1 hd₂'_ne.2.1 hd₂'_ne.2.2 o2
        rw [hDf₁] at hJac₁
        rw [hDf₂] at hJac₂
        have hInj_L' : Set.InjOn L'
            (zhSimplexCarrier N_sl.n (zhTetFinset t₁') ∪ zhSimplexCarrier N_sl.n (zhTetFinset t₂')) := by
          intro x hx y hy heq
          have hx_t₁ : π_sl x ∈ zhSimplexCarrier M.n (zhTetFinset t₁) := by
            rcases hx with h | h; exact hRef₁.1 ⟨x, h, rfl⟩; exact hRef₂.1 ⟨x, h, rfl⟩
          have hy_t₁ : π_sl y ∈ zhSimplexCarrier M.n (zhTetFinset t₁) := by
            rcases hy with h | h; exact hRef₁.1 ⟨y, h, rfl⟩; exact hRef₂.1 ⟨y, h, rfl⟩
          have hπ_eq : π_sl x = π_sl y := hLp_inj hx_t₁ hy_t₁ heq
          have hx_c : x ∈ N_sl.carrier := by
            rcases hx with h | h; exact ⟨t₁', ht₁', h⟩; exact ⟨t₂', ht₂', h⟩
          have hy_c : y ∈ N_sl.carrier := by
            rcases hy with h | h; exact ⟨t₁', ht₁', h⟩; exact ⟨t₂', ht₂', h⟩
          exact hInj hx_c hy_c hπ_eq
        exact hSameSideClash L' (zhTetFinset t₁') (zhTetFinset t₂') a b c d₁' d₂'
          hsub_d₁' hsub_d₂' hd₂'_ne.1 hd₂'_ne.2.1 hd₂'_ne.2.2 hd12'_ne.symm hInj_L'
          (mul_pos_of_neg_of_neg (by linarith) (by linarith))
      · 
        let S : Finset (Fin M.n) := zhTetFinset t₁ ∩ zhTetFinset t₂
        have hf'_carr : zhSimplexCarrier N_sl.n f' ⊆ N_sl.carrier :=
          fun z hz => ⟨t₁', ht₁', hSimp_mono hf'_sub₁ hz⟩
        have hf'_maps_S : π_sl '' zhSimplexCarrier N_sl.n f' ⊆ zhSimplexCarrier M.n S := by
          rintro _ ⟨z, hz, rfl⟩
          have hw1 : π_sl z ∈ zhSimplexCarrier M.n (zhTetFinset t₁) :=
            hRef₁.1 ⟨z, hSimp_mono hf'_sub₁ hz, rfl⟩
          have hw2 : π_sl z ∈ zhSimplexCarrier M.n (zhTetFinset t₂) :=
            hRef₂.1 ⟨z, hSimp_mono hf'_sub₂ hz, rfl⟩
          refine ⟨hw1.1, hw1.2.1, ?_⟩
          intro i hi
          by_cases hi1 : i ∈ zhTetFinset t₁
          · have hi2 : i ∉ zhTetFinset t₂ := fun h2 => hi (Finset.mem_inter.mpr ⟨hi1, h2⟩)
            exact hw2.2.2 i hi2
          · exact hw1.2.2 i hi1
        have hS_ge3 : 3 ≤ S.card := hFaceDim f' S hf'3 hf'_carr hf'_maps_S
        have hS_sub₁ : S ⊆ zhTetFinset t₁ := Finset.inter_subset_left
        have hS_sub₂ : S ⊆ zhTetFinset t₂ := Finset.inter_subset_right
        have hS_le4 : S.card ≤ 4 := by
          calc S.card ≤ (zhTetFinset t₁).card := Finset.card_le_card hS_sub₁
            _ = 4 := hPECS_M.1.2.2.1 t₁ ht₁_mem
        have hS_ne4 : S.card ≠ 4 := by
          intro h4
          have heq1 : S = zhTetFinset t₁ :=
            Finset.eq_of_subset_of_card_le hS_sub₁ (by rw [h4, hPECS_M.1.2.2.1 t₁ ht₁_mem])
          have heq2 : S = zhTetFinset t₂ :=
            Finset.eq_of_subset_of_card_le hS_sub₂ (by rw [h4, hPECS_M.1.2.2.1 t₂ ht₂_mem])
          exact ht12 ((List.inj_on_of_nodup_map hPECS_M.1.2.1) ht₁_mem ht₂_mem (heq1.symm.trans heq2))
        have hS_card3 : S.card = 3 := by omega
        obtain ⟨x₀, y₀, z₀, hxy₀, hxz₀, hyz₀, hS_eq⟩ := Finset.card_eq_three.mp hS_card3
        obtain ⟨u₁, hu₁_in, hu₁_nin_S, _⟩ :=
          hFourthVert hS_sub₁ (hPECS_M.1.2.2.1 t₁ ht₁_mem) hS_card3
        obtain ⟨u₂, hu₂_in, hu₂_nin_S, _⟩ :=
          hFourthVert hS_sub₂ (hPECS_M.1.2.2.1 t₂ ht₂_mem) hS_card3
        have hu₁_nin_t₂ : u₁ ∉ zhTetFinset t₂ :=
          fun h2 => hu₁_nin_S (Finset.mem_inter.mpr ⟨hu₁_in, h2⟩)
        have hu₂_nin_t₁ : u₂ ∉ zhTetFinset t₁ :=
          fun h1 => hu₂_nin_S (Finset.mem_inter.mpr ⟨h1, hu₂_in⟩)
        have hu12_ne : u₁ ≠ u₂ := fun h => hu₂_nin_t₁ (h ▸ hu₁_in)
        have hOppClash : ∀ (v₁ v₂ : Fin M.n),
            x₀ ≠ v₁ → x₀ ≠ v₂ → v₁ ≠ v₂ →
            S = {x₀, v₁, v₂} →
            zhTetHasOrientedFace t₁ x₀ v₁ v₂ = true →
            zhTetHasOrientedFace t₂ x₀ v₂ v₁ = true → False := by
          intro v₁ v₂ hxv₁ hxv₂ hv12' hS_v om1 om2
          have hu₁_ne : u₁ ≠ x₀ ∧ u₁ ≠ v₁ ∧ u₁ ≠ v₂ := by
            have hn := hu₁_nin_S; rw [hS_v] at hn
            exact ⟨fun h => hn (by simp [h]), fun h => hn (by simp [h]), fun h => hn (by simp [h])⟩
          have hu₂_ne : u₂ ≠ x₀ ∧ u₂ ≠ v₁ ∧ u₂ ≠ v₂ := by
            have hn := hu₂_nin_S; rw [hS_v] at hn
            exact ⟨fun h => hn (by simp [h]), fun h => hn (by simp [h]), fun h => hn (by simp [h])⟩
          let E : (Fin M.n → ℝ) →ₗ[ℝ] R3 :=
            { toFun := fun w => BraidClosure.mkR3 (w v₁) (w v₂) (- w u₁ + w u₂)
              map_add' := fun x y => by
                ext k; fin_cases k
                · rfl
                · rfl
                · dsimp [BraidClosure.mkR3]; ring
              map_smul' := fun r x => by
                ext k; fin_cases k
                · rfl
                · rfl
                · dsimp [BraidClosure.mkR3]; ring }
          let P₀ : Fin M.n → R3 := fun v => E (Pi.single v (1 : ℝ))
          let P' : Fin N_sl.n → R3 := fun z => E (π_sl (Pi.single z (1 : ℝ)))
          have hPx₀ : P₀ x₀ = BraidClosure.mkR3 0 0 0 := by
            dsimp [P₀, E]
            rw [Pi.single_eq_of_ne hxv₁.symm, Pi.single_eq_of_ne hxv₂.symm,
                Pi.single_eq_of_ne hu₁_ne.1, Pi.single_eq_of_ne hu₂_ne.1]
            norm_num
          have hPv₁ : P₀ v₁ = BraidClosure.mkR3 1 0 0 := by
            dsimp [P₀, E]
            rw [Pi.single_eq_same, Pi.single_eq_of_ne hv12'.symm,
                Pi.single_eq_of_ne hu₁_ne.2.1, Pi.single_eq_of_ne hu₂_ne.2.1]
            norm_num
          have hPv₂ : P₀ v₂ = BraidClosure.mkR3 0 1 0 := by
            dsimp [P₀, E]
            rw [Pi.single_eq_of_ne hv12', Pi.single_eq_same,
                Pi.single_eq_of_ne hu₁_ne.2.2, Pi.single_eq_of_ne hu₂_ne.2.2]
            norm_num
          have hPu₁ : P₀ u₁ = BraidClosure.mkR3 0 0 (-1) := by
            dsimp [P₀, E]
            rw [Pi.single_eq_of_ne hu₁_ne.2.1.symm, Pi.single_eq_of_ne hu₁_ne.2.2.symm,
                Pi.single_eq_same, Pi.single_eq_of_ne hu12_ne.symm]
            norm_num
          have hPu₂ : P₀ u₂ = BraidClosure.mkR3 0 0 1 := by
            dsimp [P₀, E]
            rw [Pi.single_eq_of_ne hu₂_ne.2.1.symm, Pi.single_eq_of_ne hu₂_ne.2.2.symm,
                Pi.single_eq_of_ne hu12_ne, Pi.single_eq_same]
            norm_num
          have hDetE₁ : det3Vec (P₀ t₁.2.1 - P₀ t₁.1)
              (P₀ t₁.2.2.1 - P₀ t₁.1) (P₀ t₁.2.2.2 - P₀ t₁.1) = 1 := by
            rw [hFaceDet P₀ t₁ x₀ v₁ v₂ u₁ hu₁_in hu₁_ne.1 hu₁_ne.2.1 hu₁_ne.2.2 om1,
                hPx₀, hPv₁, hPv₂, hPu₁]
            dsimp [det3Vec, BraidClosure.mkR3]
            norm_num
          have hDetE₂ : det3Vec (P₀ t₂.2.1 - P₀ t₂.1)
              (P₀ t₂.2.2.1 - P₀ t₂.1) (P₀ t₂.2.2.2 - P₀ t₂.1) = 1 := by
            rw [hFaceDet P₀ t₂ x₀ v₂ v₁ u₂ hu₂_in hu₂_ne.1 hu₂_ne.2.2 hu₂_ne.2.1 om2,
                hPx₀, hPv₁, hPv₂, hPu₂]
            dsimp [det3Vec, BraidClosure.mkR3]
            norm_num
          have hCh₁ := hChain E t₁' t₁ (hPECS_M.1.2.2.1 t₁ ht₁_mem) hRef₁.1
          have hCh₂ := hChain E t₂' t₂ (hPECS_M.1.2.2.1 t₂ ht₂_mem) hRef₂.1
          change det3Vec (P' t₁'.2.1 - P' t₁'.1) (P' t₁'.2.2.1 - P' t₁'.1) (P' t₁'.2.2.2 - P' t₁'.1) =
            det3Vec (P₀ t₁.2.1 - P₀ t₁.1) (P₀ t₁.2.2.1 - P₀ t₁.1) (P₀ t₁.2.2.2 - P₀ t₁.1) * _ at hCh₁
          change det3Vec (P' t₂'.2.1 - P' t₂'.1) (P' t₂'.2.2.1 - P' t₂'.1) (P' t₂'.2.2.2 - P' t₂'.1) =
            det3Vec (P₀ t₂.2.1 - P₀ t₂.1) (P₀ t₂.2.2.1 - P₀ t₂.1) (P₀ t₂.2.2.2 - P₀ t₂.1) * _ at hCh₂
          rw [hDetE₁, one_mul] at hCh₁
          rw [hDetE₂, one_mul] at hCh₂
          have hPos₁ : 0 < det3Vec (P' t₁'.2.1 - P' t₁'.1)
              (P' t₁'.2.2.1 - P' t₁'.1) (P' t₁'.2.2.2 - P' t₁'.1) := by
            rw [hCh₁]; exact hRef₁.2
          have hPos₂ : 0 < det3Vec (P' t₂'.2.1 - P' t₂'.1)
              (P' t₂'.2.2.1 - P' t₂'.1) (P' t₂'.2.2.2 - P' t₂'.1) := by
            rw [hCh₂]; exact hRef₂.2
          rw [hFaceDet P' t₁' a b c d₁' hd₁'_in hd₁'_ne.1 hd₁'_ne.2.1 hd₁'_ne.2.2 o1] at hPos₁
          rw [hFaceDet P' t₂' a b c d₂' hd₂'_in hd₂'_ne.1 hd₂'_ne.2.1 hd₂'_ne.2.2 o2] at hPos₂
          have hP'2_S : ∀ z ∈ f', (P' z) 2 = 0 := by
            intro z hz
            have hwS : π_sl (Pi.single z 1) ∈ zhSimplexCarrier M.n S :=
              hf'_maps_S ⟨_, hSimp_single hz, rfl⟩
            change - (π_sl (Pi.single z 1) u₁) + (π_sl (Pi.single z 1) u₂) = 0
            rw [hwS.2.2 u₁ hu₁_nin_S, hwS.2.2 u₂ hu₂_nin_S]; ring
          have hPa2 : (P' a) 2 = 0 := hP'2_S a (by simp [f'])
          have hPb2 : (P' b) 2 = 0 := hP'2_S b (by simp [f'])
          have hPc2 : (P' c) 2 = 0 := hP'2_S c (by simp [f'])
          let w₁ := π_sl (Pi.single d₁' (1 : ℝ))
          let w₂ := π_sl (Pi.single d₂' (1 : ℝ))
          have hw₁_t₁ : w₁ ∈ zhSimplexCarrier M.n (zhTetFinset t₁) :=
            hRef₁.1 ⟨_, hSimp_single hd₁'_in, rfl⟩
          have hw₂_t₂ : w₂ ∈ zhSimplexCarrier M.n (zhTetFinset t₂) :=
            hRef₂.1 ⟨_, hSimp_single hd₂'_in, rfl⟩
          have hPd1_2 : (P' d₁') 2 = - w₁ u₁ := by
            change - w₁ u₁ + w₁ u₂ = - w₁ u₁
            rw [hw₁_t₁.2.2 u₂ hu₂_nin_t₁]; ring
          have hPd2_2 : (P' d₂') 2 = w₂ u₂ := by
            change - w₂ u₁ + w₂ u₂ = w₂ u₂
            rw [hw₂_t₂.2.2 u₁ hu₁_nin_t₂]; ring
          let J₂ : ℝ := ((P' b) 0 - (P' a) 0) * ((P' c) 1 - (P' a) 1) -
                        ((P' b) 1 - (P' a) 1) * ((P' c) 0 - (P' a) 0)
          have hEval₁ : - det3Vec (P' b - P' a) (P' c - P' a) (P' d₁' - P' a) =
              J₂ * w₁ u₁ := by
            dsimp [det3Vec, J₂]
            rw [hPa2, hPb2, hPc2, hPd1_2]
            ring
          have hEval₂ : - det3Vec (P' b - P' a) (P' c - P' a) (P' d₂' - P' a) =
              - (J₂ * w₂ u₂) := by
            dsimp [det3Vec, J₂]
            rw [hPa2, hPb2, hPc2, hPd2_2]
            ring
          rw [hEval₁] at hPos₁
          rw [hEval₂] at hPos₂
          have hprod_pos : 0 < (J₂ * w₁ u₁) * (-(J₂ * w₂ u₂)) := mul_pos hPos₁ hPos₂
          have hprod_le : (J₂ * w₁ u₁) * (-(J₂ * w₂ u₂)) ≤ 0 := by
            have hnn : 0 ≤ J₂ ^ 2 * (w₁ u₁ * w₂ u₂) :=
              mul_nonneg (sq_nonneg J₂) (mul_nonneg (hw₁_t₁.1 u₁) (hw₂_t₂.1 u₂))
            linarith [show (J₂ * w₁ u₁) * (-(J₂ * w₂ u₂)) = - (J₂ ^ 2 * (w₁ u₁ * w₂ u₂)) by ring]
          linarith
        have hOriM₁ := hFaceExhaust t₁ x₀ y₀ z₀ hxy₀ hxz₀ hyz₀
          (hS_sub₁ (by rw [hS_eq]; simp))
          (hS_sub₁ (by rw [hS_eq]; simp))
          (hS_sub₁ (by rw [hS_eq]; simp))
        have hOriM₂ := hFaceExhaust t₂ x₀ y₀ z₀ hxy₀ hxz₀ hyz₀
          (hS_sub₂ (by rw [hS_eq]; simp))
          (hS_sub₂ (by rw [hS_eq]; simp))
          (hS_sub₂ (by rw [hS_eq]; simp))
        rcases hOriM₁ with om1 | om1 <;> rcases hOriM₂ with om2 | om2
        · exact hPECS_M.1.2.2.2.2.2.1 t₁ ht₁_mem t₂ ht₂_mem ht12 x₀ y₀ z₀ ⟨om1, om2⟩
        · exact hOppClash y₀ z₀ hxy₀ hxz₀ hyz₀ hS_eq om1 om2
        · have hS_swap : S = {x₀, z₀, y₀} := by rw [hS_eq]; ext v; simp; tauto
          exact hOppClash z₀ y₀ hxz₀ hxy₀ hyz₀.symm hS_swap om1 om2
        · exact hPECS_M.1.2.2.2.2.2.1 t₁ ht₁_mem t₂ ht₂_mem ht12 x₀ z₀ y₀ ⟨om1, om2⟩

    have hFaceMult_sl : ∀ f : Finset (Fin N_sl.n), f.card = 3 →
        (∃ t' ∈ N_sl.tets, f ⊆ zhTetFinset t') →
        (N_sl.tets.filter (fun t' => decide (f ⊆ zhTetFinset t'))).length = 1 ∨
        (N_sl.tets.filter (fun t' => decide (f ⊆ zhTetFinset t'))).length = 2 := by
      intro f hf3 ⟨t'₀, ht'₀, hf_sub₀⟩
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hf3
      let flt := N_sl.tets.filter (fun t' => decide (({a, b, c} : Finset (Fin N_sl.n)) ⊆ zhTetFinset t'))
      have hTets_nodup : N_sl.tets.Nodup := List.Nodup.of_map zhTetFinset hN_nodup
      have hFlt_nodup : flt.Nodup := hTets_nodup.filter _
      have ht0_flt : t'₀ ∈ flt := List.mem_filter.mpr ⟨ht'₀, decide_eq_true hf_sub₀⟩
      have hSub_tets : ∀ t' ∈ flt, t' ∈ N_sl.tets := fun t' ht' => (List.mem_filter.mp ht').1
      have hMem_ori : ∀ t' ∈ flt,
          zhTetHasOrientedFace t' a b c = true ∨ zhTetHasOrientedFace t' a c b = true := by
        intro t' ht'
        have hsub : ({a, b, c} : Finset (Fin N_sl.n)) ⊆ zhTetFinset t' :=
          of_decide_eq_true (List.mem_filter.mp ht').2
        exact hFaceExhaust t' a b c hab hac hbc
          (hsub (by simp)) (hsub (by simp)) (hsub (by simp))
      change flt.length = 1 ∨ flt.length = 2
      exact match flt, ht0_flt, hFlt_nodup, hSub_tets, hMem_ori with
      | [], ht0, _, _, _ => nomatch ht0
      | [_], _, _, _, _ => Or.inl rfl
      | [_, _], _, _, _, _ => Or.inr rfl
      | t₁ :: t₂ :: t₃ :: rest, _, hnd, hsubT, hori => False.elim <| by
          have h12 : t₁ ≠ t₂ := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
          have h13 : t₁ ≠ t₃ := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
          have h23 : t₂ ≠ t₃ := fun h =>
            (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp [h])
          have ht1_mem : t₁ ∈ N_sl.tets := hsubT t₁ (by simp)
          have ht2_mem : t₂ ∈ N_sl.tets := hsubT t₂ (by simp)
          have ht3_mem : t₃ ∈ N_sl.tets := hsubT t₃ (by simp)
          rcases hori t₁ (by simp) with o1 | o1 <;>
          rcases hori t₂ (by simp) with o2 | o2 <;>
          rcases hori t₃ (by simp) with o3 | o3
          · exact hNoClash_sl t₁ ht1_mem t₂ ht2_mem h12 a b c ⟨o1, o2⟩
          · exact hNoClash_sl t₁ ht1_mem t₂ ht2_mem h12 a b c ⟨o1, o2⟩
          · exact hNoClash_sl t₁ ht1_mem t₃ ht3_mem h13 a b c ⟨o1, o3⟩
          · exact hNoClash_sl t₂ ht2_mem t₃ ht3_mem h23 a c b ⟨o2, o3⟩
          · exact hNoClash_sl t₂ ht2_mem t₃ ht3_mem h23 a b c ⟨o2, o3⟩
          · exact hNoClash_sl t₁ ht1_mem t₃ ht3_mem h13 a c b ⟨o1, o3⟩
          · exact hNoClash_sl t₁ ht1_mem t₂ ht2_mem h12 a c b ⟨o1, o2⟩
          · exact hNoClash_sl t₁ ht1_mem t₂ ht2_mem h12 a c b ⟨o1, o2⟩

    refine ⟨hNoClash_sl, hFaceMult_sl, ?_⟩
    apply Set.Subset.antisymm
    · 
      rintro _ ⟨z, ⟨f', ⟨hf'3, hflt1⟩, hz_f'⟩, rfl⟩
      let flt := N_sl.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))
      have hflt_len : flt.length = 1 := hflt1
      obtain ⟨t'₀, hflt_eq⟩ := List.length_eq_one_iff.mp hflt_len
      have ht'₀_in_flt : t'₀ ∈ flt := by rw [hflt_eq]; simp
      have ht'₀_mem : t'₀ ∈ N_sl.tets := (List.mem_filter.mp ht'₀_in_flt).1
      have hf'_sub_t'₀ : f' ⊆ zhTetFinset t'₀ := of_decide_eq_true (List.mem_filter.mp ht'₀_in_flt).2
      have ht'₀_uniq : ∀ t' ∈ N_sl.tets, f' ⊆ zhTetFinset t' → t' = t'₀ := by
        intro t' ht' hsub
        have hmem : t' ∈ flt := List.mem_filter.mpr ⟨ht', decide_eq_true hsub⟩
        rw [hflt_eq] at hmem
        exact List.mem_singleton.mp hmem
      obtain ⟨t₀, ht₀_mem, hRef₀⟩ := hRef t'₀ ht'₀_mem
      obtain ⟨d'₀, hd'₀_in, hd'₀_nin, ht'₀_set⟩ :=
        hFourthVert hf'_sub_t'₀ (hN_card4 t'₀ ht'₀_mem) hf'3
      obtain ⟨a', b', c', hab', hac', hbc', hf'_eq⟩ := Finset.card_eq_three.mp hf'3
      let b_f : Fin N_sl.n → ℝ :=
        (1 / 3 : ℝ) • Pi.single a' (1 : ℝ) +
        (1 / 3 : ℝ) • Pi.single b' (1 : ℝ) +
        (1 / 3 : ℝ) • Pi.single c' (1 : ℝ)
      have hb_f_mem : b_f ∈ zhSimplexCarrier N_sl.n f' := by
        rw [hf'_eq]
        refine ⟨?_, ?_, ?_⟩
        · intro i
          dsimp [b_f]
          exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (hSingle_nn a' i))
            (mul_nonneg (by norm_num) (hSingle_nn b' i)))
            (mul_nonneg (by norm_num) (hSingle_nn c' i))
        · dsimp [b_f]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hSingle_sum]
          norm_num
        · intro i hi
          have hia : i ≠ a' := fun h => hi (by simp [h])
          have hib : i ≠ b' := fun h => hi (by simp [h])
          have hic : i ≠ c' := fun h => hi (by simp [h])
          dsimp [b_f]
          simp [Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hib, Pi.single_eq_of_ne hic]
      have hb_f_pos : ∀ x' ∈ f', 0 < b_f x' := by
        intro x' hx'
        rw [hf'_eq] at hx'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
        rcases hx' with rfl | rfl | rfl
        · dsimp [b_f]
          simp [Pi.single_eq_of_ne hab', Pi.single_eq_of_ne hac']
        · dsimp [b_f]
          simp [Pi.single_eq_of_ne hab'.symm, Pi.single_eq_of_ne hbc']
        · dsimp [b_f]
          simp [Pi.single_eq_of_ne hac'.symm, Pi.single_eq_of_ne hbc'.symm]
      have hb_f_t'₀ : b_f ∈ zhSimplexCarrier N_sl.n (zhTetFinset t'₀) :=
        hSimp_mono hf'_sub_t'₀ hb_f_mem
      have hb_f_carr : b_f ∈ N_sl.carrier := ⟨t'₀, ht'₀_mem, hb_f_t'₀⟩
      let w_b : Fin M.n → ℝ := π_sl b_f
      have hw_b_t₀ : w_b ∈ zhSimplexCarrier M.n (zhTetFinset t₀) :=
        hRef₀.1 ⟨b_f, hb_f_t'₀, rfl⟩
      let otherTets := (N_sl.tets.filter (fun t' => decide (t' ≠ t'₀))).toFinset
      let K_other : Set (Fin N_sl.n → ℝ) :=
        ⋃ t' ∈ otherTets, zhSimplexCarrier N_sl.n (zhTetFinset t')
      have hK_other_comp : IsCompact (π_sl '' K_other) :=
        (otherTets.finite_toSet.isCompact_biUnion
          (fun t' _ => hSimp_compact N_sl.n (zhTetFinset t'))).image
          π_sl.continuous_of_finiteDimensional
      have hwb_nin_other : w_b ∉ π_sl '' K_other := by
        rintro ⟨z_o, hz_o, hπ_eq⟩
        have hz_o_carr : z_o ∈ N_sl.carrier := by
          rcases Set.mem_iUnion₂.mp hz_o with ⟨t', ht'_ot, hz_t'⟩
          exact ⟨t', (List.mem_filter.mp (List.mem_toFinset.mp ht'_ot)).1, hz_t'⟩
        have hzo_eq : z_o = b_f := hInj hz_o_carr hb_f_carr hπ_eq
        rw [hzo_eq] at hz_o
        rcases Set.mem_iUnion₂.mp hz_o with ⟨t', ht'_ot, hb_t'⟩
        rcases List.mem_filter.mp (List.mem_toFinset.mp ht'_ot) with ⟨ht'_mem, ht'_ne_dec⟩
        have ht'_ne : t' ≠ t'₀ := of_decide_eq_true ht'_ne_dec
        have hf'_sub_t' : f' ⊆ zhTetFinset t' := by
          intro x' hx'
          by_contra hnx'
          have h0 := hb_t'.2.2 x' hnx'
          linarith [hb_f_pos x' hx']
        exact ht'_ne (ht'₀_uniq t' ht'_mem hf'_sub_t')
      obtain ⟨δ, hδ_pos, hδ_avoid⟩ := hAvoidCompact hK_other_comp hwb_nin_other
      have hBall_in_t'₀ : ∀ w ∈ M.carrier, dist w w_b < δ →
          w ∈ π_sl '' zhSimplexCarrier N_sl.n (zhTetFinset t'₀) := by
        intro w hw hdist
        have hw_img : w ∈ π_sl '' N_sl.carrier := by rwa [hImg]
        rcases hw_img with ⟨z', ⟨t', ht'_mem, hz'_t'⟩, rfl⟩
        by_cases heq : t' = t'₀
        · subst heq; exact ⟨z', hz'_t', rfl⟩
        · exfalso
          have hz'_other : z' ∈ K_other :=
            Set.mem_iUnion₂.mpr ⟨t',
              List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ht'_mem, decide_eq_true heq⟩), hz'_t'⟩
          exact hδ_avoid (π_sl z') hdist ⟨z', hz'_other, rfl⟩
      let S_b : Finset (Fin M.n) := (zhTetFinset t₀).filter (fun v => decide (0 < w_b v))
      have hSb_sub_t₀ : S_b ⊆ zhTetFinset t₀ := Finset.filter_subset _ _
      have hwb_in_Sb : w_b ∈ zhSimplexCarrier M.n S_b := by
        refine ⟨hw_b_t₀.1, hw_b_t₀.2.1, ?_⟩
        intro i hi
        by_cases hit : i ∈ zhTetFinset t₀
        · have hn_pos : ¬ (0 < w_b i) := by
            intro hpos
            exact hi (Finset.mem_filter.mpr ⟨hit, decide_eq_true hpos⟩)
          linarith [hw_b_t₀.1 i]
        · exact hw_b_t₀.2.2 i hit
      have hf'_maps_Sb : π_sl '' zhSimplexCarrier N_sl.n f' ⊆ zhSimplexCarrier M.n S_b := by
        rintro _ ⟨z', hz'_f', rfl⟩
        have hz'_t'₀ : z' ∈ zhSimplexCarrier N_sl.n (zhTetFinset t'₀) :=
          hSimp_mono hf'_sub_t'₀ hz'_f'
        have hπz'_t₀ : π_sl z' ∈ zhSimplexCarrier M.n (zhTetFinset t₀) :=
          hRef₀.1 ⟨z', hz'_t'₀, rfl⟩
        refine ⟨hπz'_t₀.1, hπz'_t₀.2.1, ?_⟩
        intro v hv_nSb
        have hwa_t₀ : π_sl (Pi.single a' 1) ∈ zhSimplexCarrier M.n (zhTetFinset t₀) :=
          hRef₀.1 ⟨_, hSimp_single (hf'_sub_t'₀ (by rw [hf'_eq]; simp)), rfl⟩
        have hwb'_t₀ : π_sl (Pi.single b' 1) ∈ zhSimplexCarrier M.n (zhTetFinset t₀) :=
          hRef₀.1 ⟨_, hSimp_single (hf'_sub_t'₀ (by rw [hf'_eq]; simp)), rfl⟩
        have hwc_t₀ : π_sl (Pi.single c' 1) ∈ zhSimplexCarrier M.n (zhTetFinset t₀) :=
          hRef₀.1 ⟨_, hSimp_single (hf'_sub_t'₀ (by rw [hf'_eq]; simp)), rfl⟩
        have hwb_v0 : w_b v = 0 := hwb_in_Sb.2.2 v hv_nSb
        have hwb_expand : w_b v =
            (1 / 3 : ℝ) * (π_sl (Pi.single a' 1)) v +
            (1 / 3 : ℝ) * (π_sl (Pi.single b' 1)) v +
            (1 / 3 : ℝ) * (π_sl (Pi.single c' 1)) v := by
          dsimp [w_b, b_f]
          simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have ha_v0 : (π_sl (Pi.single a' 1)) v = 0 := by
          linarith [hwa_t₀.1 v, hwb'_t₀.1 v, hwc_t₀.1 v, hwb_v0, hwb_expand]
        have hb_v0 : (π_sl (Pi.single b' 1)) v = 0 := by
          linarith [hwa_t₀.1 v, hwb'_t₀.1 v, hwc_t₀.1 v, hwb_v0, hwb_expand]
        have hc_v0 : (π_sl (Pi.single c' 1)) v = 0 := by
          linarith [hwa_t₀.1 v, hwb'_t₀.1 v, hwc_t₀.1 v, hwb_v0, hwb_expand]
        have hz'_decomp : z' = ∑ i ∈ f', z' i • Pi.single i (1 : ℝ) := by
          conv_lhs => rw [hDecomp_vec z']
          symm
          refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)
          rw [hz'_f'.2.2 i hi, zero_smul]
        conv_lhs => rw [hz'_decomp]
        rw [map_sum]
        simp only [Finset.sum_apply]
        refine Finset.sum_eq_zero (fun x' hx' => ?_)
        rw [map_smul, Pi.smul_apply, smul_eq_mul]
        rw [hf'_eq] at hx'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
        rcases hx' with rfl | rfl | rfl
        · rw [ha_v0, mul_zero]
        · rw [hb_v0, mul_zero]
        · rw [hc_v0, mul_zero]
      have hf'_sub_carr : zhSimplexCarrier N_sl.n f' ⊆ N_sl.carrier := by
        intro z' hz'
        exact ⟨t'₀, ht'₀_mem, hSimp_mono hf'_sub_t'₀ hz'⟩
      have hSb_ge3 : 3 ≤ S_b.card := hFaceDim f' S_b hf'3 hf'_sub_carr hf'_maps_Sb
      have hSb_le4 : S_b.card ≤ 4 := by
        calc S_b.card ≤ (zhTetFinset t₀).card := Finset.card_le_card hSb_sub_t₀
          _ = 4 := hPECS_M.1.2.2.1 t₀ ht₀_mem
      have hSb_ne4 : S_b.card ≠ 4 := by
        intro hSb4
        have hSb_eq : S_b = zhTetFinset t₀ :=
          Finset.eq_of_subset_of_card_le hSb_sub_t₀ (by rw [hSb4, hPECS_M.1.2.2.1 t₀ ht₀_mem])
        have ht₀_ne : (zhTetFinset t₀).Nonempty :=
          Finset.card_pos.mp (by rw [hPECS_M.1.2.2.1 t₀ ht₀_mem]; norm_num)
        let μ₀ : ℝ := (zhTetFinset t₀).inf' ht₀_ne w_b
        have hμ₀_pos : 0 < μ₀ := by
          rw [Finset.lt_inf'_iff]
          intro v hv
          rw [← hSb_eq] at hv
          exact of_decide_eq_true (Finset.mem_filter.mp hv).2
        have hμ₀_le : ∀ v ∈ zhTetFinset t₀, μ₀ ≤ w_b v :=
          fun v hv => Finset.inf'_le w_b hv
        let w_d : Fin M.n → ℝ := π_sl (Pi.single d'₀ (1 : ℝ))
        have hw_d_t₀ : w_d ∈ zhSimplexCarrier M.n (zhTetFinset t₀) :=
          hRef₀.1 ⟨_, hSimp_single hd'₀_in, rfl⟩
        let η : ℝ := min (μ₀ / 2) (δ / (2 * (‖w_b - w_d‖ + 1)))
        have hdenom_pos : 0 < 2 * (‖w_b - w_d‖ + 1) := by linarith [norm_nonneg (w_b - w_d)]
        have hη_pos : 0 < η := lt_min (by linarith) (div_pos hδ_pos hdenom_pos)
        have hη_le_μ : η ≤ μ₀ / 2 := min_le_left _ _
        have hη_le_d : η ≤ δ / (2 * (‖w_b - w_d‖ + 1)) := min_le_right _ _
        let w_η : Fin M.n → ℝ := w_b + η • (w_b - w_d)
        have hw_η_t₀ : w_η ∈ zhSimplexCarrier M.n (zhTetFinset t₀) := by
          refine ⟨?_, ?_, ?_⟩
          · intro v
            by_cases hv : v ∈ zhTetFinset t₀
            · have hwd_le1 : w_d v ≤ 1 := by
                calc w_d v ≤ ∑ i : Fin M.n, w_d i :=
                      Finset.single_le_sum (fun i _ => hw_d_t₀.1 i) (Finset.mem_univ v)
                  _ = 1 := hw_d_t₀.2.1
              have hwb_ge : μ₀ ≤ w_b v := hμ₀_le v hv
              change 0 ≤ w_b v + η * (w_b v - w_d v)
              nlinarith
            · dsimp [w_η]
              simp [hw_b_t₀.2.2 v hv, hw_d_t₀.2.2 v hv]
          · dsimp [w_η]
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              hw_b_t₀.2.1, hw_d_t₀.2.1]
            ring
          · intro v hv
            dsimp [w_η]
            simp [hw_b_t₀.2.2 v hv, hw_d_t₀.2.2 v hv]
        have hdist_η : dist w_η w_b < δ := by
          rw [dist_eq_norm]
          have hsub : w_η - w_b = η • (w_b - w_d) := by dsimp [w_η]; abel
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos]
          have hmul : η * (2 * (‖w_b - w_d‖ + 1)) ≤ δ :=
            (le_div_iff₀ hdenom_pos).mp hη_le_d
          nlinarith [norm_nonneg (w_b - w_d)]
        obtain ⟨z_η, hz_η_t'₀, hπ_zη⟩ := hBall_in_t'₀ w_η ⟨t₀, ht₀_mem, hw_η_t₀⟩ hdist_η
        let z_mid : Fin N_sl.n → ℝ :=
          (3 / 4 : ℝ) • b_f + (1 / 4 : ℝ) • Pi.single d'₀ (1 : ℝ)
        have hz_mid_t'₀ : z_mid ∈ zhSimplexCarrier N_sl.n (zhTetFinset t'₀) := by
          have hd_t'₀ : (Pi.single d'₀ (1 : ℝ) : Fin N_sl.n → ℝ) ∈
              zhSimplexCarrier N_sl.n (zhTetFinset t'₀) := hSimp_single hd'₀_in
          exact hSimp_convex N_sl.n (zhTetFinset t'₀) hb_f_t'₀ hd_t'₀
            (by norm_num) (by norm_num) (by norm_num)
        let lam : ℝ := 1 / (8 * (1 + η))
        have hlam_pos : 0 < lam := by dsimp [lam]; positivity
        have hlam_lt : lam < 1 / 8 := by
          dsimp [lam]
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          linarith
        let q_η : Fin N_sl.n → ℝ := b_f + η • (b_f - Pi.single d'₀ (1 : ℝ))
        let u₁ : Fin N_sl.n → ℝ := (1 - lam) • z_mid + lam • z_η
        let u₂ : Fin N_sl.n → ℝ := (1 - lam) • z_mid + lam • q_η
        have hu₁_t'₀ : u₁ ∈ zhSimplexCarrier N_sl.n (zhTetFinset t'₀) :=
          hSimp_convex N_sl.n (zhTetFinset t'₀) hz_mid_t'₀ hz_η_t'₀
            (by linarith) (le_of_lt hlam_pos) (by ring)
        have hu₂_t'₀ : u₂ ∈ zhSimplexCarrier N_sl.n (zhTetFinset t'₀) := by
          refine ⟨?_, ?_, ?_⟩
          · intro i
            by_cases hid : i = d'₀
            · rw [hid]
              have hbf_d0 : b_f d'₀ = 0 := hb_f_mem.2.2 d'₀ hd'₀_nin
              have hlam_η : lam * η < 1 / 8 := by
                dsimp [lam]
                rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
                linarith
              change 0 ≤ (1 - lam) * ((3 / 4 : ℝ) * b_f d'₀ +
                (1 / 4 : ℝ) * (Pi.single d'₀ (1 : ℝ) : Fin N_sl.n → ℝ) d'₀) +
                lam * (b_f d'₀ + η * (b_f d'₀ - (Pi.single d'₀ (1 : ℝ) : Fin N_sl.n → ℝ) d'₀))
              rw [hbf_d0, Pi.single_eq_same]
              linarith
            · have hbf_nn : 0 ≤ b_f i := hb_f_t'₀.1 i
              change 0 ≤ (1 - lam) * ((3 / 4 : ℝ) * b_f i +
                (1 / 4 : ℝ) * (Pi.single d'₀ (1 : ℝ) : Fin N_sl.n → ℝ) i) +
                lam * (b_f i + η * (b_f i - (Pi.single d'₀ (1 : ℝ) : Fin N_sl.n → ℝ) i))
              rw [Pi.single_eq_of_ne hid]
              have hterm1 : 0 ≤ (1 - lam) * ((3 / 4 : ℝ) * b_f i + (1 / 4 : ℝ) * 0) :=
                mul_nonneg (by linarith) (by linarith)
              have hterm2_in : 0 ≤ b_f i + η * (b_f i - 0) := by nlinarith
              have hterm2 : 0 ≤ lam * (b_f i + η * (b_f i - 0)) :=
                mul_nonneg (le_of_lt hlam_pos) hterm2_in
              linarith
          · dsimp [u₂, q_η]
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              hz_mid_t'₀.2.1, hb_f_t'₀.2.1, hSingle_sum]
            ring
          · intro i hi
            have hid : i ≠ d'₀ := fun h => hi (h ▸ hd'₀_in)
            dsimp [u₂, q_η]
            simp [hz_mid_t'₀.2.2 i hi, hb_f_t'₀.2.2 i hi, Pi.single_eq_of_ne hid]
        have hπ_qη : π_sl q_η = w_η := by
          dsimp [q_η, w_η, w_b, w_d]
          simp only [map_add, map_smul, map_sub]
        have hπ_u_eq : π_sl u₁ = π_sl u₂ := by
          dsimp [u₁, u₂]
          simp only [map_add, map_smul, hπ_zη, hπ_qη]
        have hu_eq : u₁ = u₂ :=
          hInj ⟨t'₀, ht'₀_mem, hu₁_t'₀⟩ ⟨t'₀, ht'₀_mem, hu₂_t'₀⟩ hπ_u_eq
        have hd_val := congrFun hu_eq d'₀
        have hbf_d0 : b_f d'₀ = 0 := hb_f_mem.2.2 d'₀ hd'₀_nin
        dsimp [u₁, u₂, q_η] at hd_val
        simp only [hbf_d0, Pi.single_eq_same] at hd_val
        have hzη_neg : z_η d'₀ = -η := by nlinarith
        linarith [hz_η_t'₀.1 d'₀, hzη_neg, hη_pos]
      have hSb_card3 : S_b.card = 3 := by omega
      have hSb_bdry : M.isBdryFace S_b := by
        refine ⟨hSb_card3, ?_⟩
        have hMult_M := hPECS_M.1.2.2.2.2.1 S_b hSb_card3 ⟨t₀, ht₀_mem, hSb_sub_t₀⟩
        rcases hMult_M with h1 | h2
        · exact h1
        · exfalso
          let fltM := M.tets.filter (fun t => decide (S_b ⊆ zhTetFinset t))
          have hlen2 : fltM.length = 2 := h2
          obtain ⟨t_a, t_b, hfltM_eq⟩ := List.length_eq_two.mp hlen2
          have hTetsM_nodup : M.tets.Nodup := List.Nodup.of_map zhTetFinset hPECS_M.1.2.1
          have hfltM_nodup : fltM.Nodup := hTetsM_nodup.filter _
          rw [hfltM_eq] at hfltM_nodup
          have htab_ne : t_a ≠ t_b := (List.nodup_cons.mp hfltM_nodup).1 ∘ List.mem_singleton.mpr
          have ht₀_in_fltM : t₀ ∈ fltM :=
            List.mem_filter.mpr ⟨ht₀_mem, decide_eq_true hSb_sub_t₀⟩
          rw [hfltM_eq] at ht₀_in_fltM
          have hex_t₂ : ∃ t₂ ∈ M.tets, t₂ ≠ t₀ ∧ S_b ⊆ zhTetFinset t₂ := by
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht₀_in_fltM
            rcases ht₀_in_fltM with rfl | rfl
            · have htb_flt : t_b ∈ fltM := by rw [hfltM_eq]; simp
              exact ⟨t_b, (List.mem_filter.mp htb_flt).1, htab_ne.symm,
                of_decide_eq_true (List.mem_filter.mp htb_flt).2⟩
            · have hta_flt : t_a ∈ fltM := by rw [hfltM_eq]; simp
              exact ⟨t_a, (List.mem_filter.mp hta_flt).1, htab_ne,
                of_decide_eq_true (List.mem_filter.mp hta_flt).2⟩
          obtain ⟨t₂, ht₂_mem, ht₂_ne, hSb_sub_t₂⟩ := hex_t₂
          obtain ⟨v₂, hv₂_in, hv₂_nin_Sb, ht₂_set⟩ :=
            hFourthVert hSb_sub_t₂ (hPECS_M.1.2.2.1 t₂ ht₂_mem) hSb_card3
          have hv₂_nin_t₀ : v₂ ∉ zhTetFinset t₀ := by
            intro hv₂_t₀
            have hins_sub : insert v₂ S_b ⊆ zhTetFinset t₀ :=
              Finset.insert_subset_iff.mpr ⟨hv₂_t₀, hSb_sub_t₀⟩
            have hins_eq : insert v₂ S_b = zhTetFinset t₀ :=
              Finset.eq_of_subset_of_card_le hins_sub
                (by rw [← ht₂_set, hPECS_M.1.2.2.1 t₂ ht₂_mem, hPECS_M.1.2.2.1 t₀ ht₀_mem])
            have hset_eq : zhTetFinset t₂ = zhTetFinset t₀ := ht₂_set.trans hins_eq
            have hinj_M := List.inj_on_of_nodup_map hPECS_M.1.2.1
            exact ht₂_ne (hinj_M ht₂_mem ht₀_mem hset_eq)
          let e_v₂ : Fin M.n → ℝ := Pi.single v₂ (1 : ℝ)
          let denom₂ : ℝ := 2 * (‖e_v₂ - w_b‖ + 1)
          have hdenom₂_pos : 0 < denom₂ := by dsimp [denom₂]; linarith [norm_nonneg (e_v₂ - w_b)]
          let η₂ : ℝ := min (1 / 2) (δ / denom₂)
          have hη₂_pos : 0 < η₂ := lt_min (by norm_num) (div_pos hδ_pos hdenom₂_pos)
          have hη₂_le_half : η₂ ≤ 1 / 2 := min_le_left _ _
          have hη₂_le_d : η₂ ≤ δ / denom₂ := min_le_right _ _
          let w'_η : Fin M.n → ℝ := (1 - η₂) • w_b + η₂ • e_v₂
          have hw'_η_t₂ : w'_η ∈ zhSimplexCarrier M.n (zhTetFinset t₂) :=
            hSimp_convex M.n (zhTetFinset t₂)
              (hSimp_mono hSb_sub_t₂ hwb_in_Sb)
              (hSimp_single hv₂_in)
              (by linarith) (le_of_lt hη₂_pos) (by ring)
          have hdist₂ : dist w'_η w_b < δ := by
            rw [dist_eq_norm]
            have hsub : w'_η - w_b = η₂ • (e_v₂ - w_b) := by
              ext i
              change (1 - η₂) * w_b i + η₂ * e_v₂ i - w_b i = η₂ * (e_v₂ i - w_b i)
              ring
            rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hη₂_pos]
            have hmul : η₂ * denom₂ ≤ δ := (le_div_iff₀ hdenom₂_pos).mp hη₂_le_d
            dsimp [denom₂] at hmul
            nlinarith [norm_nonneg (e_v₂ - w_b)]
          obtain ⟨z₂', hz₂'_t'₀, hπ_z₂'⟩ := hBall_in_t'₀ w'_η ⟨t₂, ht₂_mem, hw'_η_t₂⟩ hdist₂
          have hw'_η_t₀ : w'_η ∈ zhSimplexCarrier M.n (zhTetFinset t₀) :=
            hRef₀.1 ⟨z₂', hz₂'_t'₀, hπ_z₂'⟩
          have hv₂_zero : w'_η v₂ = 0 := hw'_η_t₀.2.2 v₂ hv₂_nin_t₀
          dsimp [w'_η, e_v₂] at hv₂_zero
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            hw_b_t₀.2.2 v₂ hv₂_nin_t₀, mul_zero, zero_add, Pi.single_eq_same, mul_one] at hv₂_zero
          linarith
      exact ⟨S_b, hSb_bdry, hf'_maps_Sb ⟨z, hz_f', rfl⟩⟩
    · 
      rintro w ⟨f₀, ⟨hf₀3, hfltM1⟩, hw_f₀⟩
      let fltM := M.tets.filter (fun t => decide (f₀ ⊆ zhTetFinset t))
      have hfltM_len : fltM.length = 1 := hfltM1
      obtain ⟨t₀, hfltM_eq⟩ := List.length_eq_one_iff.mp hfltM_len
      have ht₀_fltM : t₀ ∈ fltM := by rw [hfltM_eq]; simp
      have ht₀_mem : t₀ ∈ M.tets := (List.mem_filter.mp ht₀_fltM).1
      have hf₀_sub_t₀ : f₀ ⊆ zhTetFinset t₀ := of_decide_eq_true (List.mem_filter.mp ht₀_fltM).2
      have ht₀_uniq : ∀ t ∈ M.tets, f₀ ⊆ zhTetFinset t → t = t₀ := by
        intro t ht hsub
        have hm : t ∈ fltM := List.mem_filter.mpr ⟨ht, decide_eq_true hsub⟩
        rw [hfltM_eq] at hm
        exact List.mem_singleton.mp hm
      
      have hf₀_sub_bdry : zhSimplexCarrier M.n f₀ ⊆ B_in ∪ B_out := by
        rw [hUnion_B]
        intro x hx
        exact ⟨f₀, ⟨hf₀3, hfltM1⟩, hx⟩
      have hf₀_preconn : IsPreconnected (zhSimplexCarrier M.n f₀) :=
        (hSimp_convex M.n f₀).isPreconnected
      have hInter_emp : zhSimplexCarrier M.n f₀ ∩ (B_in ∩ B_out) = ∅ := by
        rw [Disjoint.inter_eq hDisj_B, Set.inter_empty]
      have hMono_side : (∀ v ∈ f₀, u v < c_star - 2 * ε_star) ∨
          (∀ v ∈ f₀, c_star + 2 * ε_star < u v) := by
        rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hf₀_preconn)
            B_in B_out hClosed_Bin hClosed_Bout hf₀_sub_bdry hInter_emp with hSubIn | hSubOut
        · left
          intro v hv
          rw [← hLinEval_single v]
          exact hEval_Bin _ (hSubIn (hSimp_single hv))
        · right
          intro v hv
          rw [← hLinEval_single v]
          exact hEval_Bout _ (hSubOut (hSimp_single hv))
      obtain ⟨t'₀, ht'₀_mem, hf'₀_sub_t'₀⟩ :=
        hUnsplitFace t₀ ht₀_mem f₀ hf₀_sub_t₀ hf₀3 hMono_side
      let f'₀ : Finset (Fin N_sl.n) := f₀.image O'
      have hf'₀_sub_t'₀' : f'₀ ⊆ zhTetFinset t'₀ := hf'₀_sub_t'₀
      have hf'₀_card3 : f'₀.card = 3 := by
        dsimp [f'₀]
        rw [Finset.card_image_of_injective _ hO'_inj]
        exact hf₀3
      
      let z_w : Fin N_sl.n → ℝ := ∑ v ∈ f₀, w v • Pi.single (O' v) (1 : ℝ)
      have hzw_mem : z_w ∈ zhSimplexCarrier N_sl.n f'₀ := by
        have hsum_f₀ : ∑ v ∈ f₀, w v = 1 := by
          calc ∑ v ∈ f₀, w v
              = ∑ v : Fin M.n, w v :=
                Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => hw_f₀.2.2 v hv)
            _ = 1 := hw_f₀.2.1
        refine ⟨?_, ?_, ?_⟩
        · intro i
          dsimp [z_w]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact Finset.sum_nonneg (fun v _ => mul_nonneg (hw_f₀.1 v) (hSingle_nn (O' v) i))
        · dsimp [z_w]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_comm]
          calc ∑ v ∈ f₀, ∑ i : Fin N_sl.n, w v * (Pi.single (O' v) (1 : ℝ) : Fin N_sl.n → ℝ) i
              = ∑ v ∈ f₀, w v * ∑ i : Fin N_sl.n, (Pi.single (O' v) (1 : ℝ) : Fin N_sl.n → ℝ) i :=
                Finset.sum_congr rfl (fun v _ => (Finset.mul_sum _ _ _).symm)
            _ = ∑ v ∈ f₀, w v := by simp only [hSingle_sum, mul_one]
            _ = 1 := hsum_f₀
        · intro i hi
          dsimp [z_w]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_eq_zero (fun v hv => ?_)
          have hne : i ≠ O' v := fun h => hi (h ▸ Finset.mem_image_of_mem O' hv)
          simp [Pi.single_eq_of_ne hne]
      have hπ_zw : π_sl z_w = w := by
        dsimp [z_w]
        rw [map_sum]
        calc ∑ v ∈ f₀, π_sl (w v • Pi.single (O' v) (1 : ℝ))
            = ∑ v ∈ f₀, w v • Pi.single v (1 : ℝ) :=
              Finset.sum_congr rfl (fun v _ => by rw [map_smul, hπ_O v])
          _ = ∑ v : Fin M.n, w v • Pi.single v (1 : ℝ) :=
              Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => by
                rw [hw_f₀.2.2 v hv, zero_smul])
          _ = w := (hDecomp_vec w).symm
      
      have hf'₀_bdry : N_sl.isBdryFace f'₀ := by
        refine ⟨hf'₀_card3, ?_⟩
        rcases hFaceMult_sl f'₀ hf'₀_card3 ⟨t'₀, ht'₀_mem, hf'₀_sub_t'₀'⟩ with h1 | h2
        · exact h1
        · exfalso
          let flt' := N_sl.tets.filter (fun t' => decide (f'₀ ⊆ zhTetFinset t'))
          have hlen2 : flt'.length = 2 := h2
          obtain ⟨ta', tb', hflt'_eq⟩ := List.length_eq_two.mp hlen2
          have hTets_nodup : N_sl.tets.Nodup := List.Nodup.of_map zhTetFinset hN_nodup
          have hflt'_nodup : flt'.Nodup := hTets_nodup.filter _
          rw [hflt'_eq] at hflt'_nodup
          have htab'_ne : ta' ≠ tb' := (List.nodup_cons.mp hflt'_nodup).1 ∘ List.mem_singleton.mpr
          have ht'₀_in_flt' : t'₀ ∈ flt' :=
            List.mem_filter.mpr ⟨ht'₀_mem, decide_eq_true hf'₀_sub_t'₀'⟩
          rw [hflt'_eq] at ht'₀_in_flt'
          have hex_t'₁ : ∃ t'₁ ∈ N_sl.tets, t'₁ ≠ t'₀ ∧ f'₀ ⊆ zhTetFinset t'₁ := by
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht'₀_in_flt'
            rcases ht'₀_in_flt' with rfl | rfl
            · have htb_m : tb' ∈ flt' := by rw [hflt'_eq]; simp
              exact ⟨tb', (List.mem_filter.mp htb_m).1, htab'_ne.symm,
                of_decide_eq_true (List.mem_filter.mp htb_m).2⟩
            · have hta_m : ta' ∈ flt' := by rw [hflt'_eq]; simp
              exact ⟨ta', (List.mem_filter.mp hta_m).1, htab'_ne,
                of_decide_eq_true (List.mem_filter.mp hta_m).2⟩
          obtain ⟨t'₁, ht'₁_mem, ht'₁_ne, hf'₀_sub_t'₁⟩ := hex_t'₁
          have hRef_to_t₀ : ∀ t' ∈ N_sl.tets, f'₀ ⊆ zhTetFinset t' →
              pecsTetRefinesPos π_sl t' t₀ := by
            intro t' ht' hsub'
            obtain ⟨t_c, ht_c_mem, hRef_c⟩ := hRef t' ht'
            have hf₀_sub_tc : f₀ ⊆ zhTetFinset t_c := by
              intro v hv
              have hOv_in : O' v ∈ zhTetFinset t' := hsub' (Finset.mem_image_of_mem O' hv)
              have hev_tc : Pi.single v (1 : ℝ) ∈ zhSimplexCarrier M.n (zhTetFinset t_c) := by
                rw [← hπ_O v]
                exact hRef_c.1 ⟨_, hSimp_single hOv_in, rfl⟩
              by_contra hnv
              have h10 := hev_tc.2.2 v hnv
              simp at h10
            have htc_eq : t_c = t₀ := ht₀_uniq t_c ht_c_mem hf₀_sub_tc
            rwa [htc_eq] at hRef_c
          have hPos₀ : pecsTetRefinesPos π_sl t'₀ t₀ := hRef_to_t₀ t'₀ ht'₀_mem hf'₀_sub_t'₀'
          have hPos₁ : pecsTetRefinesPos π_sl t'₁ t₀ := hRef_to_t₀ t'₁ ht'₁_mem hf'₀_sub_t'₁
          obtain ⟨v₀, v₁, v₂, hv01, hv02, hv12, hf₀_eq⟩ := Finset.card_eq_three.mp hf₀3
          obtain ⟨y₀, hy₀_in, hy₀_nin, ht₀_set⟩ :=
            hFourthVert hf₀_sub_t₀ (hPECS_M.1.2.2.1 t₀ ht₀_mem) hf₀3
          have hf'₀_eq : f'₀ = {O' v₀, O' v₁, O' v₂} := by
            dsimp [f'₀]
            rw [hf₀_eq]
            simp
          let a' := O' v₀
          let b' := O' v₁
          let c' := O' v₂
          have hab'_ne : a' ≠ b' := fun h => hv01 (hO'_inj h)
          have hac'_ne : a' ≠ c' := fun h => hv02 (hO'_inj h)
          have hbc'_ne : b' ≠ c' := fun h => hv12 (hO'_inj h)
          obtain ⟨d'₀, hd'₀_in, hd'₀_nin, _⟩ :=
            hFourthVert hf'₀_sub_t'₀' (hN_card4 t'₀ ht'₀_mem) hf'₀_card3
          obtain ⟨d'₁, hd'₁_in, hd'₁_nin, _⟩ :=
            hFourthVert hf'₀_sub_t'₁ (hN_card4 t'₁ ht'₁_mem) hf'₀_card3
          have hd'₀_ne : d'₀ ≠ a' ∧ d'₀ ≠ b' ∧ d'₀ ≠ c' := by
            rw [hf'₀_eq] at hd'₀_nin
            exact ⟨fun h => hd'₀_nin (by simp [h, a']),
                   fun h => hd'₀_nin (by simp [h, b']),
                   fun h => hd'₀_nin (by simp [h, c'])⟩
          have hd'₁_ne : d'₁ ≠ a' ∧ d'₁ ≠ b' ∧ d'₁ ≠ c' := by
            rw [hf'₀_eq] at hd'₁_nin
            exact ⟨fun h => hd'₁_nin (by simp [h, a']),
                   fun h => hd'₁_nin (by simp [h, b']),
                   fun h => hd'₁_nin (by simp [h, c'])⟩
          let p_t₀ : (Fin M.n → ℝ) → R3 :=
            fun x => BraidClosure.mkR3 (x t₀.2.1) (x t₀.2.2.1) (x t₀.2.2.2)
          let P : Fin N_sl.n → R3 := fun z => p_t₀ (π_sl (Pi.single z (1 : ℝ)))
          have hJac₀ : 0 < det3Vec (P t'₀.2.1 - P t'₀.1) (P t'₀.2.2.1 - P t'₀.1)
              (P t'₀.2.2.2 - P t'₀.1) := hPos₀.2
          have hJac₁ : 0 < det3Vec (P t'₁.2.1 - P t'₁.1) (P t'₁.2.2.1 - P t'₁.1)
              (P t'₁.2.2.2 - P t'₁.1) := hPos₁.2
          have hOri₀ : zhTetHasOrientedFace t'₀ a' b' c' = true ∨
              zhTetHasOrientedFace t'₀ a' c' b' = true :=
            hFaceExhaust t'₀ a' b' c' hab'_ne hac'_ne hbc'_ne
              (hf'₀_sub_t'₀' (by rw [hf'₀_eq]; simp [a']))
              (hf'₀_sub_t'₀' (by rw [hf'₀_eq]; simp [b']))
              (hf'₀_sub_t'₀' (by rw [hf'₀_eq]; simp [c']))
          have hOri₁ : zhTetHasOrientedFace t'₁ a' b' c' = true ∨
              zhTetHasOrientedFace t'₁ a' c' b' = true :=
            hFaceExhaust t'₁ a' b' c' hab'_ne hac'_ne hbc'_ne
              (hf'₀_sub_t'₁ (by rw [hf'₀_eq]; simp [a']))
              (hf'₀_sub_t'₁ (by rw [hf'₀_eq]; simp [b']))
              (hf'₀_sub_t'₁ (by rw [hf'₀_eq]; simp [c']))
          have hSwap_det : ∀ x : R3,
              - det3Vec (P c' - P a') (P b' - P a') x = det3Vec (P b' - P a') (P c' - P a') x := by
            intro x; simp only [det3Vec]; ring
          have hProd_neg :
              det3Vec (P b' - P a') (P c' - P a') (P d'₀ - P a') *
              det3Vec (P b' - P a') (P c' - P a') (P d'₁ - P a') < 0 := by
            rcases hOri₀ with o0 | o0 <;> rcases hOri₁ with o1 | o1
            · exfalso; exact hNoClash_sl t'₀ ht'₀_mem t'₁ ht'₁_mem ht'₁_ne.symm a' b' c' ⟨o0, o1⟩
            · have hD0 := hFaceDet P t'₀ a' b' c' d'₀ hd'₀_in hd'₀_ne.1 hd'₀_ne.2.1 hd'₀_ne.2.2 o0
              have hD1 := hFaceDet P t'₁ a' c' b' d'₁ hd'₁_in hd'₁_ne.1 hd'₁_ne.2.2 hd'₁_ne.2.1 o1
              rw [hSwap_det] at hD1
              rw [hD0] at hJac₀
              rw [hD1] at hJac₁
              nlinarith
            · have hD0 := hFaceDet P t'₀ a' c' b' d'₀ hd'₀_in hd'₀_ne.1 hd'₀_ne.2.2 hd'₀_ne.2.1 o0
              have hD1 := hFaceDet P t'₁ a' b' c' d'₁ hd'₁_in hd'₁_ne.1 hd'₁_ne.2.1 hd'₁_ne.2.2 o1
              rw [hSwap_det] at hD0
              rw [hD0] at hJac₀
              rw [hD1] at hJac₁
              nlinarith
            · exfalso; exact hNoClash_sl t'₀ ht'₀_mem t'₁ ht'₁_mem ht'₁_ne.symm a' c' b' ⟨o0, o1⟩
          
          let Y₀ : R3 := p_t₀ (Pi.single y₀ (1 : ℝ)) - p_t₀ (Pi.single v₀ (1 : ℝ))
          have hFactor : ∀ d' : Fin N_sl.n,
              π_sl (Pi.single d' (1 : ℝ)) ∈ zhSimplexCarrier M.n (zhTetFinset t₀) →
              det3Vec (P b' - P a') (P c' - P a') (P d' - P a') =
                (π_sl (Pi.single d' (1 : ℝ)) y₀) *
                  det3Vec (P b' - P a') (P c' - P a') Y₀ := by
            intro d' hd'_t₀
            let zd := π_sl (Pi.single d' (1 : ℝ))
            have hy₀_ne : y₀ ≠ v₀ ∧ y₀ ≠ v₁ ∧ y₀ ≠ v₂ := by
              rw [hf₀_eq] at hy₀_nin
              exact ⟨fun h => hy₀_nin (by simp [h]),
                     fun h => hy₀_nin (by simp [h]),
                     fun h => hy₀_nin (by simp [h])⟩
            have hzd_sum : zd y₀ + zd v₀ + zd v₁ + zd v₂ = 1 := by
              have h1 : ∑ i : Fin M.n, zd i = ∑ i ∈ zhTetFinset t₀, zd i :=
                (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hd'_t₀.2.2 i hi)).symm
              rw [hd'_t₀.2.1, ht₀_set, hf₀_eq] at h1
              have hm1 : y₀ ∉ ({v₀, v₁, v₂} : Finset (Fin M.n)) := by
                simp [hy₀_ne.1, hy₀_ne.2.1, hy₀_ne.2.2]
              have hm2 : v₀ ∉ ({v₁, v₂} : Finset (Fin M.n)) := by simp [hv01, hv02]
              have hm3 : v₁ ∉ ({v₂} : Finset (Fin M.n)) := by simp [hv12]
              rw [Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_insert hm3,
                Finset.sum_singleton] at h1
              linarith
            have hzd_diff : zd - Pi.single v₀ (1 : ℝ) =
                zd v₁ • (Pi.single v₁ (1 : ℝ) - Pi.single v₀ (1 : ℝ)) +
                zd v₂ • (Pi.single v₂ (1 : ℝ) - Pi.single v₀ (1 : ℝ)) +
                zd y₀ • (Pi.single y₀ (1 : ℝ) - Pi.single v₀ (1 : ℝ)) := by
              ext i
              simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              by_cases hiv0 : i = v₀
              · subst hiv0
                simp [Pi.single_eq_of_ne hv01, Pi.single_eq_of_ne hv02,
                  Pi.single_eq_of_ne hy₀_ne.1.symm]
                linarith
              · by_cases hiv1 : i = v₁
                · subst hiv1
                  simp [Pi.single_eq_of_ne hv01.symm, Pi.single_eq_of_ne hv12,
                    Pi.single_eq_of_ne hy₀_ne.2.1.symm]
                · by_cases hiv2 : i = v₂
                  · subst hiv2
                    simp [Pi.single_eq_of_ne hv02.symm, Pi.single_eq_of_ne hv12.symm,
                      Pi.single_eq_of_ne hy₀_ne.2.2.symm]
                  · by_cases hiy0 : i = y₀
                    · subst hiy0
                      simp [Pi.single_eq_of_ne hy₀_ne.1, Pi.single_eq_of_ne hy₀_ne.2.1,
                        Pi.single_eq_of_ne hy₀_ne.2.2]
                    · have hni : i ∉ zhTetFinset t₀ := by
                        rw [ht₀_set, hf₀_eq]
                        simp [hiv0, hiv1, hiv2, hiy0]
                      have hzd0 : zd i = 0 := hd'_t₀.2.2 i hni
                      rw [hzd0]
                      simp [Pi.single_eq_of_ne hiv0, Pi.single_eq_of_ne hiv1,
                        Pi.single_eq_of_ne hiv2, Pi.single_eq_of_ne hiy0]
            have hPa : P a' = p_t₀ (Pi.single v₀ 1) := by dsimp [P, a']; rw [hπ_O v₀]
            have hPb : P b' = p_t₀ (Pi.single v₁ 1) := by dsimp [P, b']; rw [hπ_O v₁]
            have hPc : P c' = p_t₀ (Pi.single v₂ 1) := by dsimp [P, c']; rw [hπ_O v₂]
            have hPd_sub : P d' - P a' =
                zd v₁ • (P b' - P a') + zd v₂ • (P c' - P a') + zd y₀ • Y₀ := by
              rw [hPa, hPb, hPc]
              change p_t₀ zd - p_t₀ (Pi.single v₀ 1) =
                zd v₁ • (p_t₀ (Pi.single v₁ 1) - p_t₀ (Pi.single v₀ 1)) +
                zd v₂ • (p_t₀ (Pi.single v₂ 1) - p_t₀ (Pi.single v₀ 1)) +
                zd y₀ • (p_t₀ (Pi.single y₀ 1) - p_t₀ (Pi.single v₀ 1))
              ext k
              fin_cases k
              · exact congrFun hzd_diff t₀.2.1
              · exact congrFun hzd_diff t₀.2.2.1
              · exact congrFun hzd_diff t₀.2.2.2
            rw [hPd_sub]
            simp only [det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            ring
          have hzd₀_t₀ : π_sl (Pi.single d'₀ (1 : ℝ)) ∈ zhSimplexCarrier M.n (zhTetFinset t₀) :=
            hPos₀.1 ⟨_, hSimp_single hd'₀_in, rfl⟩
          have hzd₁_t₀ : π_sl (Pi.single d'₁ (1 : ℝ)) ∈ zhSimplexCarrier M.n (zhTetFinset t₀) :=
            hPos₁.1 ⟨_, hSimp_single hd'₁_in, rfl⟩
          rw [hFactor d'₀ hzd₀_t₀, hFactor d'₁ hzd₁_t₀] at hProd_neg
          have hnn0 : 0 ≤ π_sl (Pi.single d'₀ (1 : ℝ)) y₀ := hzd₀_t₀.1 y₀
          have hnn1 : 0 ≤ π_sl (Pi.single d'₁ (1 : ℝ)) y₀ := hzd₁_t₀.1 y₀
          have hprod_nn : 0 ≤ (π_sl (Pi.single d'₀ (1 : ℝ)) y₀ *
              det3Vec (P b' - P a') (P c' - P a') Y₀) *
              (π_sl (Pi.single d'₁ (1 : ℝ)) y₀ *
              det3Vec (P b' - P a') (P c' - P a') Y₀) := by
            calc (0 : ℝ)
                ≤ (π_sl (Pi.single d'₀ (1 : ℝ)) y₀ * π_sl (Pi.single d'₁ (1 : ℝ)) y₀) *
                    (det3Vec (P b' - P a') (P c' - P a') Y₀) ^ 2 :=
                  mul_nonneg (mul_nonneg hnn0 hnn1) (sq_nonneg _)
              _ = _ := by ring
          linarith
      exact ⟨z_w, ⟨f'₀, hf'₀_bdry, hzw_mem⟩, hπ_zw⟩

  
  have hOrigStar : ∀ (N_sl : ZHCombMan3)
      (π_sl : (Fin N_sl.n → ℝ) →ₗ[ℝ] (Fin M.n → ℝ)),
      (∀ v' : Fin N_sl.n, ∃ t' ∈ N_sl.tets, v' ∈ zhTetFinset t') →
      (∀ t' ∈ N_sl.tets, ∃ t ∈ M.tets, pecsTetRefinesPos π_sl t' t) →
      Set.InjOn π_sl N_sl.carrier →
      π_sl '' N_sl.carrier = M.carrier →
      π_sl '' N_sl.bdryCarrier = M.bdryCarrier →
      ∀ (z_v : Fin N_sl.n) (v₀ : Fin M.n),
      π_sl (Pi.single z_v (1 : ℝ)) = Pi.single v₀ (1 : ℝ) →
      ∃ starPos : Fin N_sl.n → R3,
        let starMap : (Fin N_sl.n → ℝ) → R3 := fun w => ∑ i : Fin N_sl.n, w i • starPos i
        starPos z_v = 0 ∧
        Set.InjOn starMap (N_sl.closedStar z_v) ∧
        ((∀ f : Finset (Fin N_sl.n), N_sl.isBdryFace f → z_v ∉ f) →
          ∃ ε > 0, Metric.ball (0 : R3) ε ⊆ starMap '' N_sl.closedStar z_v) ∧
        ((∃ f : Finset (Fin N_sl.n), N_sl.isBdryFace f ∧ z_v ∈ f) →
          (∀ w ∈ N_sl.closedStar z_v, 0 ≤ (starMap w) 2) ∧
          (∀ w ∈ N_sl.closedStar z_v, (starMap w) 2 = 0 ↔ w ∈ N_sl.bdryCarrier) ∧
          ∃ ε > 0, {x : R3 | ‖x‖ < ε ∧ 0 ≤ x 2} ⊆ starMap '' N_sl.closedStar z_v) := by
    intro N_sl π_sl hN_no_orphan hRef hInj hImg hBdry z_v v₀ hπ_zv
    obtain ⟨starPos₀, hv₀_zero, hInj₀, hInt₀, hBdry₀⟩ := hPECS_M.2 v₀
    let L₀ : (Fin M.n → ℝ) →ₗ[ℝ] R3 := mkLinR3 starPos₀
    let starPos : Fin N_sl.n → R3 := fun i => L₀ (π_sl (Pi.single i (1 : ℝ)))
    have hMap_eq : ∀ w' : Fin N_sl.n → ℝ,
        (∑ i : Fin N_sl.n, w' i • starPos i) = L₀ (π_sl w') :=
      hMkLin_pull π_sl L₀
    have hzv_zero : starPos z_v = 0 := by
      dsimp [starPos, L₀]
      rw [hπ_zv, hMkLin_single, hv₀_zero]
    have hMaps_star : Set.MapsTo π_sl (N_sl.closedStar z_v) (M.closedStar v₀) := by
      rintro w' ⟨t', ht'_mem, hzv_in, hw'_t'⟩
      obtain ⟨t, ht_mem, hRef_t⟩ := hRef t' ht'_mem
      have hev₀_t : Pi.single v₀ (1 : ℝ) ∈ zhSimplexCarrier M.n (zhTetFinset t) := by
        rw [← hπ_zv]
        exact hRef_t.1 ⟨_, hSimp_single hzv_in, rfl⟩
      have hv₀_in_t : v₀ ∈ zhTetFinset t := by
        by_contra hnv₀
        have h10 := hev₀_t.2.2 v₀ hnv₀
        simp at h10
      exact ⟨t, ht_mem, hv₀_in_t, hRef_t.1 ⟨w', hw'_t', rfl⟩⟩
    have hInj_star : Set.InjOn (fun w : Fin N_sl.n → ℝ => ∑ i : Fin N_sl.n, w i • starPos i)
        (N_sl.closedStar z_v) := by
      intro w₁ hw₁ w₂ hw₂ heq
      dsimp only at heq
      rw [hMap_eq w₁, hMap_eq w₂] at heq
      have hπ_eq : π_sl w₁ = π_sl w₂ := hInj₀ (hMaps_star hw₁) (hMaps_star hw₂) heq
      exact hInj (hStar_sub_carr N_sl z_v hw₁) (hStar_sub_carr N_sl z_v hw₂) hπ_eq
    
    let nonStarTets := (N_sl.tets.filter (fun t' => decide (z_v ∉ zhTetFinset t'))).toFinset
    let K_non : Set (Fin N_sl.n → ℝ) :=
      ⋃ t' ∈ nonStarTets, zhSimplexCarrier N_sl.n (zhTetFinset t')
    let C_bad : Set (Fin M.n → ℝ) := (π_sl '' K_non) ∩ M.closedStar v₀
    have hComp_Lbad : IsCompact (L₀ '' C_bad) := by
      have hComp_Knon : IsCompact K_non :=
        nonStarTets.finite_toSet.isCompact_biUnion
          (fun t' _ => hSimp_compact N_sl.n (zhTetFinset t'))
      have hComp_Cbad : IsCompact C_bad :=
        (hComp_Knon.image π_sl.continuous_of_finiteDimensional).inter_right
          (hStar_compact M v₀).isClosed
      exact hComp_Cbad.image L₀.continuous_of_finiteDimensional
    have hzv_carr : (Pi.single z_v (1 : ℝ) : Fin N_sl.n → ℝ) ∈ N_sl.carrier := by
      obtain ⟨t'₀, ht'₀, hzv₀⟩ := hN_no_orphan z_v
      exact ⟨t'₀, ht'₀, hSimp_single hzv₀⟩
    have hv₀_star : (Pi.single v₀ (1 : ℝ) : Fin M.n → ℝ) ∈ M.closedStar v₀ := by
      obtain ⟨t₀, ht₀, hv₀_in⟩ := hPECS_M.1.2.2.2.1 v₀
      exact ⟨t₀, ht₀, hv₀_in, hSimp_single hv₀_in⟩
    have hZero_nin_bad : (0 : R3) ∉ L₀ '' C_bad := by
      rintro ⟨w, ⟨⟨z', hz'_non, rfl⟩, hw_star₀⟩, hL0⟩
      have hL0_v₀ : L₀ (Pi.single v₀ (1 : ℝ)) = 0 := by
        dsimp [L₀]; rw [hMkLin_single, hv₀_zero]
      have hπ_eq : π_sl z' = Pi.single v₀ (1 : ℝ) :=
        hInj₀ hw_star₀ hv₀_star (hL0.trans hL0_v₀.symm)
      have hz'_carr : z' ∈ N_sl.carrier := by
        rcases Set.mem_iUnion₂.mp hz'_non with ⟨t', ht'_ns, hz'_t'⟩
        exact ⟨t', (List.mem_filter.mp (List.mem_toFinset.mp ht'_ns)).1, hz'_t'⟩
      have hz'_eq : z' = Pi.single z_v (1 : ℝ) :=
        hInj hz'_carr hzv_carr (hπ_eq.trans hπ_zv.symm)
      rw [hz'_eq] at hz'_non
      rcases Set.mem_iUnion₂.mp hz'_non with ⟨t', ht'_ns, hzv_t'⟩
      have hnzv : z_v ∉ zhTetFinset t' :=
        of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp ht'_ns)).2
      have h10 := hzv_t'.2.2 z_v hnzv
      simp at h10
    obtain ⟨δ_bad, hδ_bad_pos, hδ_bad⟩ := hAvoidCompact hComp_Lbad hZero_nin_bad
    have hLift_star : ∀ w ∈ M.closedStar v₀, dist (L₀ w) 0 < δ_bad →
        ∃ w' ∈ N_sl.closedStar z_v, (∑ i : Fin N_sl.n, w' i • starPos i) = L₀ w := by
      intro w hw_st₀ hdist
      have hw_nin_bad : w ∉ C_bad := fun hmem => hδ_bad (L₀ w) hdist ⟨w, hmem, rfl⟩
      have hw_carr : w ∈ π_sl '' N_sl.carrier := by
        rw [hImg]; exact hStar_sub_carr M v₀ hw_st₀
      rcases hw_carr with ⟨w', ⟨t', ht'_mem, hw'_t'⟩, rfl⟩
      by_cases hzv_in : z_v ∈ zhTetFinset t'
      · refine ⟨w', ⟨t', ht'_mem, hzv_in, hw'_t'⟩, hMap_eq w'⟩
      · exfalso
        have hw'_non : w' ∈ K_non :=
          Set.mem_iUnion₂.mpr ⟨t',
            List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ht'_mem, decide_eq_true hzv_in⟩), hw'_t'⟩
        exact hw_nin_bad ⟨⟨w', hw'_non, rfl⟩, hw_st₀⟩
    have hBdry_iff : (∃ f : Finset (Fin N_sl.n), N_sl.isBdryFace f ∧ z_v ∈ f) ↔
        (∃ f_M : Finset (Fin M.n), M.isBdryFace f_M ∧ v₀ ∈ f_M) := by
      constructor
      · rintro ⟨f, hf_b, hzv_f⟩
        have hzv_bdry : (Pi.single z_v (1 : ℝ) : Fin N_sl.n → ℝ) ∈ N_sl.bdryCarrier :=
          ⟨f, hf_b, hSimp_single hzv_f⟩
        have hv₀_bdry : (Pi.single v₀ (1 : ℝ) : Fin M.n → ℝ) ∈ M.bdryCarrier := by
          rw [← hBdry, ← hπ_zv]
          exact ⟨_, hzv_bdry, rfl⟩
        rcases hv₀_bdry with ⟨f_M, hfM_b, hv₀_fM⟩
        refine ⟨f_M, hfM_b, ?_⟩
        by_contra hnv₀
        have h10 := hv₀_fM.2.2 v₀ hnv₀
        simp at h10
      · rintro ⟨f_M, hfM_b, hv₀_fM⟩
        have hv₀_bdry : (Pi.single v₀ (1 : ℝ) : Fin M.n → ℝ) ∈ π_sl '' N_sl.bdryCarrier := by
          rw [hBdry]
          exact ⟨f_M, hfM_b, hSimp_single hv₀_fM⟩
        rcases hv₀_bdry with ⟨z', hz'_bdry, hπ_z'⟩
        have hz'_eq : z' = Pi.single z_v (1 : ℝ) :=
          hInj (hBdry_sub_carr N_sl hz'_bdry) hzv_carr (hπ_z'.trans hπ_zv.symm)
        rw [hz'_eq] at hz'_bdry
        rcases hz'_bdry with ⟨f, hf_b, hzv_f⟩
        refine ⟨f, hf_b, ?_⟩
        by_contra hnzv
        have h10 := hzv_f.2.2 z_v hnzv
        simp at h10
    refine ⟨starPos, hzv_zero, hInj_star, ?_, ?_⟩
    · intro hNotBdry
      have hNotBdryM : ∀ f_M : Finset (Fin M.n), M.isBdryFace f_M → v₀ ∉ f_M := by
        intro f_M hfM hv₀_in
        rcases hBdry_iff.mpr ⟨f_M, hfM, hv₀_in⟩ with ⟨f, hf, hzv_f⟩
        exact hNotBdry f hf hzv_f
      obtain ⟨ε₀, hε₀_pos, hBall₀⟩ := hInt₀ hNotBdryM
      refine ⟨min ε₀ δ_bad, lt_min hε₀_pos hδ_bad_pos, ?_⟩
      intro x hx
      have hx_ε₀ : x ∈ Metric.ball (0 : R3) ε₀ :=
        Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_left _ _))
      have hx_δ : dist x 0 < δ_bad :=
        lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_right _ _)
      obtain ⟨w, hw_st₀, hLw⟩ := hBall₀ hx_ε₀
      have hLw_eq : L₀ w = x := hLw
      rw [← hLw_eq] at hx_δ ⊢
      obtain ⟨w', hw'_st, hmap_w'⟩ := hLift_star w hw_st₀ hx_δ
      exact ⟨w', hw'_st, hmap_w'⟩
    · intro hIsBdry
      obtain ⟨hNonneg₀, hZeroIff₀, ε₀, hε₀_pos, hHalf₀⟩ := hBdry₀ (hBdry_iff.mp hIsBdry)
      refine ⟨?_, ?_, min ε₀ δ_bad, lt_min hε₀_pos hδ_bad_pos, ?_⟩
      · intro w' hw'
        dsimp only
        rw [hMap_eq w']
        exact hNonneg₀ (π_sl w') (hMaps_star hw')
      · intro w' hw'
        dsimp only
        rw [hMap_eq w']
        refine (hZeroIff₀ (π_sl w') (hMaps_star hw')).trans ?_
        constructor
        · intro hπ_bdry
          rw [← hBdry] at hπ_bdry
          rcases hπ_bdry with ⟨z', hz'_bdry, hπ_eq⟩
          have hz'_eq : w' = z' :=
            hInj (hStar_sub_carr N_sl z_v hw') (hBdry_sub_carr N_sl hz'_bdry) hπ_eq.symm
          rwa [hz'_eq]
        · intro hw'_bdry
          rw [← hBdry]
          exact ⟨w', hw'_bdry, rfl⟩
      · rintro x ⟨hx_norm, hx2_nn⟩
        have hx_ε₀ : ‖x‖ < ε₀ := lt_of_lt_of_le hx_norm (min_le_left _ _)
        have hx_δ : dist x 0 < δ_bad := by
          rw [dist_zero_right]
          exact lt_of_lt_of_le hx_norm (min_le_right _ _)
        obtain ⟨w, hw_st₀, hLw⟩ := hHalf₀ ⟨hx_ε₀, hx2_nn⟩
        have hLw_eq : L₀ w = x := hLw
        rw [← hLw_eq] at hx_δ ⊢
        obtain ⟨w', hw'_st, hmap_w'⟩ := hLift_star w hw_st₀ hx_δ
        exact ⟨w', hw'_st, hmap_w'⟩

  
  let dot3 : R3 → R3 → ℝ := fun x y => x 0 * y 0 + x 1 * y 1 + x 2 * y 2
  let normSq3 : R3 → ℝ := fun x => x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
  have hR3_sum_coord : ∀ {m₀ : ℕ} (s : Finset (Fin m₀)) (f : Fin m₀ → R3) (k : Fin 3),
      (∑ x ∈ s, f x) k = ∑ x ∈ s, (f x) k := by
    intro m₀ s f k
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      change (f a) k + (∑ x ∈ s, f x) k = (f a) k + ∑ x ∈ s, (f x) k
      rw [ih]

  have hEdgeOrtho : ∀ (N_sl : ZHCombMan3)
      (π_sl : (Fin N_sl.n → ℝ) →ₗ[ℝ] (Fin M.n → ℝ)),
      (∀ v' : Fin N_sl.n, ∃ t' ∈ N_sl.tets, v' ∈ zhTetFinset t') →
      (∀ t' ∈ N_sl.tets, ∃ t ∈ M.tets, pecsTetRefinesPos π_sl t' t) →
      Set.InjOn π_sl N_sl.carrier →
      π_sl '' N_sl.carrier = M.carrier →
      ∀ (z_v : Fin N_sl.n) (a₀ b₀ : Fin M.n) (c_lvl : ℝ),
      u a₀ < c_lvl →
      c_lvl < u b₀ →
      π_sl (Pi.single z_v (1 : ℝ)) =
        ((u b₀ - c_lvl) / (u b₀ - u a₀)) • Pi.single a₀ (1 : ℝ) +
        ((c_lvl - u a₀) / (u b₀ - u a₀)) • Pi.single b₀ (1 : ℝ) →
      π_sl (Pi.single z_v (1 : ℝ)) ∉ M.bdryCarrier →
      ∃ slicePos : Fin N_sl.n → R3,
        let sliceMap : (Fin N_sl.n → ℝ) → R3 := fun w => ∑ i : Fin N_sl.n, w i • slicePos i
        slicePos z_v = 0 ∧
        Set.InjOn sliceMap (N_sl.closedStar z_v) ∧
        (∀ w ∈ N_sl.closedStar z_v,
          (sliceMap w) 2 = (pecsLinEval u (π_sl w) - c_lvl) / ε_star) ∧
        (∃ ε > 0, Metric.ball (0 : R3) ε ⊆ sliceMap '' N_sl.closedStar z_v) := by
    intro N_sl π_sl hN_no_orphan hRef hInj hImg z_v a₀ b₀ c_lvl hu_a hu_b hπ_zv hwM_not_bdry
    let Δu : ℝ := u b₀ - u a₀
    have hΔu_pos : 0 < Δu := by dsimp [Δu]; linarith
    have hΔu_ne : Δu ≠ 0 := ne_of_gt hΔu_pos
    have hsub_ne : u b₀ - u a₀ ≠ 0 := hΔu_ne
    have hab_ne : a₀ ≠ b₀ := fun heq => by subst heq; linarith
    let lam_a : ℝ := (u b₀ - c_lvl) / Δu
    let lam_b : ℝ := (c_lvl - u a₀) / Δu
    have hlam_a_pos : 0 < lam_a := div_pos (by linarith) hΔu_pos
    have hlam_b_pos : 0 < lam_b := div_pos (by linarith) hΔu_pos
    have hlam_sum : lam_a + lam_b = 1 := by
      dsimp [lam_a, lam_b, Δu]; field_simp [hsub_ne]; ring
    let w_M : Fin M.n → ℝ := π_sl (Pi.single z_v (1 : ℝ))
    have hwM_eq : w_M = lam_a • Pi.single a₀ (1 : ℝ) + lam_b • Pi.single b₀ (1 : ℝ) := hπ_zv
    have hwM_a : w_M a₀ = lam_a := by
      rw [hwM_eq]
      simp [Pi.single_eq_of_ne hab_ne]
    have hwM_b : w_M b₀ = lam_b := by
      rw [hwM_eq]
      simp [Pi.single_eq_of_ne hab_ne.symm]
    
    have hTet_edge : ∀ t' ∈ N_sl.tets, z_v ∈ zhTetFinset t' →
        ∃ t ∈ M.tets, a₀ ∈ zhTetFinset t ∧ b₀ ∈ zhTetFinset t ∧
          π_sl '' zhSimplexCarrier N_sl.n (zhTetFinset t') ⊆
            zhSimplexCarrier M.n (zhTetFinset t) := by
      intro t' ht' hzv_t'
      obtain ⟨t, ht, hRef_t⟩ := hRef t' ht'
      have hwM_t : w_M ∈ zhSimplexCarrier M.n (zhTetFinset t) :=
        hRef_t.1 ⟨_, hSimp_single hzv_t', rfl⟩
      have ha_in : a₀ ∈ zhTetFinset t := by
        by_contra hna
        have h0 := hwM_t.2.2 a₀ hna
        linarith [hwM_a, hlam_a_pos]
      have hb_in : b₀ ∈ zhTetFinset t := by
        by_contra hnb
        have h0 := hwM_t.2.2 b₀ hnb
        linarith [hwM_b, hlam_b_pos]
      exact ⟨t, ht, ha_in, hb_in, hRef_t.1⟩
    obtain ⟨t'₀, ht'₀_mem, hzv_t'₀⟩ := hN_no_orphan z_v
    obtain ⟨t₀, ht₀_mem, ha₀_in_t₀, hb₀_in_t₀, _⟩ := hTet_edge t'₀ ht'₀_mem hzv_t'₀
    have hwM_star_a : w_M ∈ M.closedStar a₀ := by
      refine ⟨t₀, ht₀_mem, ha₀_in_t₀, ?_⟩
      rw [hwM_eq]
      exact hSimp_convex M.n (zhTetFinset t₀)
        (hSimp_single ha₀_in_t₀) (hSimp_single hb₀_in_t₀)
        (le_of_lt hlam_a_pos) (le_of_lt hlam_b_pos) hlam_sum
    
    obtain ⟨starPos_a, ha0_zero, hInj_a, hInt_a, hBdry_a⟩ := hPECS_M.2 a₀
    let L_a : (Fin M.n → ℝ) →ₗ[ℝ] R3 := mkLinR3 starPos_a
    let Q_b : R3 := starPos_a b₀
    have hLa_a : L_a (Pi.single a₀ (1 : ℝ)) = 0 := by
      dsimp [L_a]; rw [hMkLin_single, ha0_zero]
    have hLa_b : L_a (Pi.single b₀ (1 : ℝ)) = Q_b := by
      dsimp [L_a, Q_b]; rw [hMkLin_single]
    have hQb_ne : Q_b ≠ 0 := by
      intro hQb0
      have hea_st : (Pi.single a₀ (1 : ℝ) : Fin M.n → ℝ) ∈ M.closedStar a₀ :=
        ⟨t₀, ht₀_mem, ha₀_in_t₀, hSimp_single ha₀_in_t₀⟩
      have heb_st : (Pi.single b₀ (1 : ℝ) : Fin M.n → ℝ) ∈ M.closedStar a₀ :=
        ⟨t₀, ht₀_mem, ha₀_in_t₀, hSimp_single hb₀_in_t₀⟩
      have hLa_eq : L_a (Pi.single a₀ 1) = L_a (Pi.single b₀ 1) := by
        rw [hLa_a, hLa_b, hQb0]
      have heq_ab := hInj_a hea_st heb_st hLa_eq
      have h01 := congrFun heq_ab b₀
      simp [Pi.single_eq_of_ne hab_ne.symm] at h01
    have hnsQb_pos : 0 < normSq3 Q_b := by
      by_contra hle
      have h0 : Q_b 0 = 0 := by dsimp [normSq3] at hle; nlinarith [sq_nonneg (Q_b 1), sq_nonneg (Q_b 2)]
      have h1 : Q_b 1 = 0 := by dsimp [normSq3] at hle; nlinarith [sq_nonneg (Q_b 0), sq_nonneg (Q_b 2)]
      have h2 : Q_b 2 = 0 := by dsimp [normSq3] at hle; nlinarith [sq_nonneg (Q_b 0), sq_nonneg (Q_b 1)]
      apply hQb_ne
      ext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    have hnsQb_ne : normSq3 Q_b ≠ 0 := ne_of_gt hnsQb_pos
    have hFrame_ex : ∃ u₁ u₂ : R3,
        0 < normSq3 u₁ ∧ 0 < normSq3 u₂ ∧
        dot3 u₁ Q_b = 0 ∧ dot3 u₂ Q_b = 0 ∧ dot3 u₁ u₂ = 0 ∧
        dot3 u₁ u₁ = normSq3 u₁ ∧ dot3 u₂ u₂ = normSq3 u₂ ∧
        ∀ x : R3,
          (dot3 Q_b x / normSq3 Q_b) • Q_b +
          (dot3 u₁ x / normSq3 u₁) • u₁ +
          (dot3 u₂ x / normSq3 u₂) • u₂ = x := by
      by_cases hVert : Q_b 0 = 0 ∧ Q_b 1 = 0
      · rcases hVert with ⟨hq0, hq1⟩
        have hq2_ne : Q_b 2 ≠ 0 := by
          intro hq2
          dsimp [normSq3] at hnsQb_pos
          rw [hq0, hq1, hq2] at hnsQb_pos
          norm_num at hnsQb_pos
        let u₁ : R3 := BraidClosure.mkR3 1 0 0
        let u₂ : R3 := BraidClosure.mkR3 0 1 0
        refine ⟨u₁, u₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp [normSq3, u₁, BraidClosure.mkR3]; norm_num
        · dsimp [normSq3, u₂, BraidClosure.mkR3]; norm_num
        · dsimp [dot3, u₁, BraidClosure.mkR3]; simp [hq0]
        · dsimp [dot3, u₂, BraidClosure.mkR3]; simp [hq1]
        · dsimp [dot3, u₁, u₂, BraidClosure.mkR3]; norm_num
        · dsimp [dot3, normSq3, u₁, BraidClosure.mkR3]; ring
        · dsimp [dot3, normSq3, u₂, BraidClosure.mkR3]; ring
        · intro x
          ext k
          fin_cases k
          · dsimp [dot3, normSq3, u₁, u₂, BraidClosure.mkR3]
            simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hq0]
          · dsimp [dot3, normSq3, u₁, u₂, BraidClosure.mkR3]
            simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hq1]
          · dsimp [dot3, normSq3, u₁, u₂, BraidClosure.mkR3]
            simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Fin.mk_one, one_ne_zero,
              Fin.reduceFinMk, Nat.reduceEqDiff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              hq0, hq1]
            field_simp [hq2_ne]
            ring
      · let s_xy : ℝ := Q_b 0 ^ 2 + Q_b 1 ^ 2
        have hs_xy_pos : 0 < s_xy := by
          by_contra hle
          have h0 : Q_b 0 = 0 := by dsimp [s_xy] at hle; nlinarith [sq_nonneg (Q_b 1)]
          have h1 : Q_b 1 = 0 := by dsimp [s_xy] at hle; nlinarith [sq_nonneg (Q_b 0)]
          exact hVert ⟨h0, h1⟩
        have hs_xy_ne : s_xy ≠ 0 := ne_of_gt hs_xy_pos
        let u₁ : R3 := BraidClosure.mkR3 (- Q_b 1) (Q_b 0) 0
        let u₂ : R3 := BraidClosure.mkR3 (- Q_b 0 * Q_b 2) (- Q_b 1 * Q_b 2) s_xy
        have hns1 : normSq3 u₁ = s_xy := by
          dsimp [normSq3, u₁, s_xy, BraidClosure.mkR3]; ring
        have hns2 : normSq3 u₂ = s_xy * normSq3 Q_b := by
          dsimp [normSq3, u₂, s_xy, BraidClosure.mkR3]; ring
        refine ⟨u₁, u₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hns1]; exact hs_xy_pos
        · rw [hns2]; exact mul_pos hs_xy_pos hnsQb_pos
        · dsimp [dot3, u₁, BraidClosure.mkR3]; ring
        · dsimp [dot3, u₂, s_xy, BraidClosure.mkR3]; ring
        · dsimp [dot3, u₁, u₂, BraidClosure.mkR3]; ring
        · dsimp [dot3, normSq3, u₁, BraidClosure.mkR3]; ring
        · dsimp [dot3, normSq3, u₂, BraidClosure.mkR3]; ring
        · intro x
          rw [hns1, hns2]
          ext k
          fin_cases k <;> {
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            dsimp [u₁, u₂, dot3, BraidClosure.mkR3]
            field_simp [hnsQb_ne, hs_xy_ne]
            dsimp [s_xy, normSq3]
            ring
          }
    obtain ⟨u₁, u₂, hns1_pos, hns2_pos, hu1_Qb, hu2_Qb, hu1_u2, hu1_self, hu2_self, hFrame_decomp⟩ :=
      hFrame_ex
    have hns1_ne : normSq3 u₁ ≠ 0 := ne_of_gt hns1_pos
    have hns2_ne : normSq3 u₂ ≠ 0 := ne_of_gt hns2_pos
    have hdot3_add : ∀ (v x y : R3), dot3 v (x + y) = dot3 v x + dot3 v y := by
      intro v x y; dsimp [dot3]; ring
    have hdot3_sub : ∀ (v x y : R3), dot3 v (x - y) = dot3 v x - dot3 v y := by
      intro v x y; dsimp [dot3]; ring
    have hdot3_smul : ∀ (v : R3) (c : ℝ) (x : R3), dot3 v (c • x) = c * dot3 v x := by
      intro v c x; dsimp [dot3]; ring
    
    let g_pos : Fin M.n → R3 := fun x =>
      BraidClosure.mkR3
        (dot3 u₁ (starPos_a x))
        (dot3 u₂ (starPos_a x))
        ((u x - c_lvl) / ε_star)
    let G_raw : (Fin M.n → ℝ) →ₗ[ℝ] R3 := mkLinR3 g_pos
    let slicePos : Fin N_sl.n → R3 := fun i => G_raw (π_sl (Pi.single i (1 : ℝ)))
    have hSlice_eq : ∀ w' : Fin N_sl.n → ℝ,
        (∑ i : Fin N_sl.n, w' i • slicePos i) = G_raw (π_sl w') :=
      hMkLin_pull π_sl G_raw
    have hGraw_coords : ∀ z : Fin M.n → ℝ,
        (G_raw z) 0 = dot3 u₁ (L_a z) ∧
        (G_raw z) 1 = dot3 u₂ (L_a z) ∧
        (G_raw z) 2 = (pecsLinEval u z - (∑ x : Fin M.n, z x) * c_lvl) / ε_star := by
      intro z
      have hLa_sum : L_a z = ∑ x : Fin M.n, z x • starPos_a x := rfl
      have hdot_sum : ∀ v : R3, dot3 v (L_a z) = ∑ x : Fin M.n, z x * dot3 v (starPos_a x) := by
        intro v
        rw [hLa_sum]
        dsimp only [dot3]
        rw [hR3_sum_coord, hR3_sum_coord, hR3_sum_coord]
        calc v 0 * (∑ x : Fin M.n, (z x • starPos_a x) 0) +
               v 1 * (∑ x : Fin M.n, (z x • starPos_a x) 1) +
               v 2 * (∑ x : Fin M.n, (z x • starPos_a x) 2)
            = (∑ x : Fin M.n, v 0 * (z x * starPos_a x 0)) +
              (∑ x : Fin M.n, v 1 * (z x * starPos_a x 1)) +
              (∑ x : Fin M.n, v 2 * (z x * starPos_a x 2)) := by
                rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; rfl
          _ = ∑ x : Fin M.n, z x * (v 0 * starPos_a x 0 + v 1 * starPos_a x 1 + v 2 * starPos_a x 2) := by
                rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl (fun x _ => by ring)
      refine ⟨?_, ?_, ?_⟩
      · rw [hdot_sum u₁]
        change (∑ x : Fin M.n, z x • g_pos x) 0 = _
        rw [hR3_sum_coord]
        exact Finset.sum_congr rfl (fun _ _ => rfl)
      · rw [hdot_sum u₂]
        change (∑ x : Fin M.n, z x • g_pos x) 1 = _
        rw [hR3_sum_coord]
        exact Finset.sum_congr rfl (fun _ _ => rfl)
      · change (∑ x : Fin M.n, z x • g_pos x) 2 = _
        rw [hR3_sum_coord]
        have hstep : ∑ x : Fin M.n, (z x • g_pos x) 2 =
            ∑ x : Fin M.n, (u x * z x - z x * c_lvl) / ε_star :=
          Finset.sum_congr rfl (fun x _ => by
            change z x * ((u x - c_lvl) / ε_star) = (u x * z x - z x * c_lvl) / ε_star
            ring)
        rw [hstep, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul]
        rfl
    have hSlice_zv_zero : slicePos z_v = 0 := by
      dsimp [slicePos]
      change G_raw w_M = 0
      obtain ⟨hc0, hc1, hc2⟩ := hGraw_coords w_M
      have hLa_wM : L_a w_M = lam_b • Q_b := by
        rw [hwM_eq, map_add, map_smul, map_smul, hLa_a, hLa_b, smul_zero, zero_add]
      have hsum_wM : ∑ x : Fin M.n, w_M x = 1 := by
        rw [hwM_eq]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hSingle_sum]
        linarith
      have heval_wM : pecsLinEval u w_M = c_lvl := by
        rw [hwM_eq, hLinEval_linear, hLinEval_single, hLinEval_single]
        dsimp [lam_a, lam_b, Δu]
        field_simp [hsub_ne]
        ring
      ext k
      fin_cases k
      · simp only [Fin.zero_eta, Fin.isValue, PiLp.zero_apply]
        rw [hc0, hLa_wM, hdot3_smul, hu1_Qb, mul_zero]
      · simp only [Fin.mk_one, Fin.isValue, PiLp.zero_apply]
        rw [hc1, hLa_wM, hdot3_smul, hu2_Qb, mul_zero]
      · simp only [Fin.reduceFinMk, Fin.isValue, PiLp.zero_apply]
        rw [hc2, heval_wM, hsum_wM, one_mul, sub_self, zero_div]
    have hSlice_z2 : ∀ w' ∈ N_sl.closedStar z_v,
        (∑ i : Fin N_sl.n, w' i • slicePos i) 2 = (pecsLinEval u (π_sl w') - c_lvl) / ε_star := by
      rintro w' ⟨t', ht', hzv_t', hw'_t'⟩
      obtain ⟨t, _, _, _, hRef_t'⟩ := hTet_edge t' ht' hzv_t'
      have hπw'_t : π_sl w' ∈ zhSimplexCarrier M.n (zhTetFinset t) := hRef_t' ⟨w', hw'_t', rfl⟩
      rw [hSlice_eq w', (hGraw_coords (π_sl w')).2.2, hπw'_t.2.1, one_mul]
    
    let restSet : Finset (Fin M.n) := (Finset.univ.erase a₀).erase b₀
    have hmem_rest : ∀ x : Fin M.n, x ∈ restSet ↔ x ≠ b₀ ∧ x ≠ a₀ := by
      intro x; simp [restSet]
    have hSum_split_ab : ∀ f : Fin M.n → ℝ,
        ∑ x : Fin M.n, f x = f a₀ + f b₀ + ∑ x ∈ restSet, f x := by
      intro f
      have h1 : ∑ x : Fin M.n, f x = f a₀ + ∑ x ∈ Finset.univ.erase a₀, f x :=
        (Finset.add_sum_erase Finset.univ f (Finset.mem_univ a₀)).symm
      have hb_in_er : b₀ ∈ (Finset.univ : Finset (Fin M.n)).erase a₀ :=
        Finset.mem_erase.mpr ⟨hab_ne.symm, Finset.mem_univ b₀⟩
      have h2 : ∑ x ∈ Finset.univ.erase a₀, f x = f b₀ + ∑ x ∈ restSet, f x :=
        (Finset.add_sum_erase _ f hb_in_er).symm
      rw [h1, h2, add_assoc]
    
    have hSlice_inj : Set.InjOn (fun w : Fin N_sl.n → ℝ => ∑ i : Fin N_sl.n, w i • slicePos i)
        (N_sl.closedStar z_v) := by
      intro w'₁ hw'₁ w'₂ hw'₂ heq_sl
      dsimp only at heq_sl
      rw [hSlice_eq w'₁, hSlice_eq w'₂] at heq_sl
      rcases hw'₁ with ⟨t'₁, ht'₁, hzv₁, hw'₁_t⟩
      rcases hw'₂ with ⟨t'₂, ht'₂, hzv₂, hw'₂_t⟩
      obtain ⟨T₁, hT₁_mem, ha_T₁, hb_T₁, hRef₁⟩ := hTet_edge t'₁ ht'₁ hzv₁
      obtain ⟨T₂, hT₂_mem, ha_T₂, hb_T₂, hRef₂⟩ := hTet_edge t'₂ ht'₂ hzv₂
      let z₁ : Fin M.n → ℝ := π_sl w'₁
      let z₂ : Fin M.n → ℝ := π_sl w'₂
      have hz₁_T₁ : z₁ ∈ zhSimplexCarrier M.n (zhTetFinset T₁) := hRef₁ ⟨w'₁, hw'₁_t, rfl⟩
      have hz₂_T₂ : z₂ ∈ zhSimplexCarrier M.n (zhTetFinset T₂) := hRef₂ ⟨w'₂, hw'₂_t, rfl⟩
      let r₁ : Fin M.n → ℝ := fun x => if x ∈ restSet then z₁ x else 0
      let r₂ : Fin M.n → ℝ := fun x => if x ∈ restSet then z₂ x else 0
      let S₁ : ℝ := ∑ x ∈ restSet, z₁ x
      let S₂ : ℝ := ∑ x ∈ restSet, z₂ x
      have hz₁_split : z₁ = z₁ a₀ • Pi.single a₀ (1 : ℝ) + z₁ b₀ • Pi.single b₀ (1 : ℝ) + r₁ := by
        ext x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hxa : x = a₀
        · rw [hxa]
          dsimp [r₁]
          rw [if_neg (by simp [hmem_rest])]
          simp [Pi.single_eq_of_ne hab_ne]
        · by_cases hxb : x = b₀
          · rw [hxb]
            dsimp [r₁]
            rw [if_neg (by simp [hmem_rest])]
            simp [Pi.single_eq_of_ne hab_ne.symm]
          · have hxr : x ∈ restSet := (hmem_rest x).mpr ⟨hxb, hxa⟩
            simp [Pi.single_eq_of_ne hxa, Pi.single_eq_of_ne hxb, r₁, hxr]
      have hz₂_split : z₂ = z₂ a₀ • Pi.single a₀ (1 : ℝ) + z₂ b₀ • Pi.single b₀ (1 : ℝ) + r₂ := by
        ext x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hxa : x = a₀
        · rw [hxa]
          dsimp [r₂]
          rw [if_neg (by simp [hmem_rest])]
          simp [Pi.single_eq_of_ne hab_ne]
        · by_cases hxb : x = b₀
          · rw [hxb]
            dsimp [r₂]
            rw [if_neg (by simp [hmem_rest])]
            simp [Pi.single_eq_of_ne hab_ne.symm]
          · have hxr : x ∈ restSet := (hmem_rest x).mpr ⟨hxb, hxa⟩
            simp [Pi.single_eq_of_ne hxa, Pi.single_eq_of_ne hxb, r₂, hxr]
      have hS₁_nn : 0 ≤ S₁ := Finset.sum_nonneg (fun x _ => hz₁_T₁.1 x)
      have hS₂_nn : 0 ≤ S₂ := Finset.sum_nonneg (fun x _ => hz₂_T₂.1 x)
      have hz₁_sum1 : z₁ a₀ + z₁ b₀ + S₁ = 1 := by
        rw [← hSum_split_ab z₁]; exact hz₁_T₁.2.1
      have hz₂_sum1 : z₂ a₀ + z₂ b₀ + S₂ = 1 := by
        rw [← hSum_split_ab z₂]; exact hz₂_T₂.2.1
      have hS₁_le1 : S₁ ≤ 1 := by linarith [hz₁_T₁.1 a₀, hz₁_T₁.1 b₀]
      have hS₂_le1 : S₂ ≤ 1 := by linarith [hz₂_T₂.1 a₀, hz₂_T₂.1 b₀]
      have hLa_z₁ : L_a z₁ = z₁ b₀ • Q_b + L_a r₁ := by
        conv_lhs => rw [hz₁_split]
        rw [map_add, map_add, map_smul, map_smul, hLa_a, hLa_b, smul_zero, zero_add]
      have hLa_z₂ : L_a z₂ = z₂ b₀ • Q_b + L_a r₂ := by
        conv_lhs => rw [hz₂_split]
        rw [map_add, map_add, map_smul, map_smul, hLa_a, hLa_b, smul_zero, zero_add]
      have hEq0 : (G_raw z₁) 0 = (G_raw z₂) 0 := congrArg (fun p : R3 => p 0) heq_sl
      have hEq1 : (G_raw z₁) 1 = (G_raw z₂) 1 := congrArg (fun p : R3 => p 1) heq_sl
      have hEq2 : (G_raw z₁) 2 = (G_raw z₂) 2 := congrArg (fun p : R3 => p 2) heq_sl
      rw [(hGraw_coords z₁).1, (hGraw_coords z₂).1, hLa_z₁, hLa_z₂] at hEq0
      simp only [hdot3_add, hdot3_smul, hu1_Qb, mul_zero, zero_add] at hEq0
      rw [(hGraw_coords z₁).2.1, (hGraw_coords z₂).2.1, hLa_z₁, hLa_z₂] at hEq1
      simp only [hdot3_add, hdot3_smul, hu2_Qb, mul_zero, zero_add] at hEq1
      have hdu1_diff : dot3 u₁ (L_a r₁ - L_a r₂) = 0 := by rw [hdot3_sub, hEq0, sub_self]
      have hdu2_diff : dot3 u₂ (L_a r₁ - L_a r₂) = 0 := by rw [hdot3_sub, hEq1, sub_self]
      let k_sc : ℝ := dot3 Q_b (L_a r₁ - L_a r₂) / normSq3 Q_b
      have hDiff_col : L_a r₁ - L_a r₂ = k_sc • Q_b := by
        have hF := hFrame_decomp (L_a r₁ - L_a r₂)
        simp only [hdu1_diff, hdu2_diff, zero_div, zero_smul, add_zero] at hF
        exact hF.symm
      have hLa_r₁_eq : L_a r₁ = k_sc • Q_b + L_a r₂ := eq_add_of_sub_eq hDiff_col
      let lam : ℝ := 1 / (4 * (1 + |k_sc|))
      have hlam_pos : 0 < lam := by dsimp [lam]; positivity
      have hlam_le : lam ≤ 1 / 4 := by
        dsimp [lam]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith [abs_nonneg k_sc])
      have hlam_k_abs : |lam * k_sc| < 1 / 4 := by
        rw [abs_mul, abs_of_pos hlam_pos]
        dsimp [lam]
        rw [one_div_mul_eq_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith [abs_nonneg k_sc]
      let z_til₁ : Fin M.n → ℝ :=
        (1 / 2 - lam * S₁ + lam * k_sc) • Pi.single a₀ (1 : ℝ) +
        (1 / 2 - lam * k_sc) • Pi.single b₀ (1 : ℝ) + lam • r₁
      let z_til₂ : Fin M.n → ℝ :=
        (1 / 2 - lam * S₂) • Pi.single a₀ (1 : ℝ) +
        (1 / 2 : ℝ) • Pi.single b₀ (1 : ℝ) + lam • r₂
      have hr₁_sum : ∑ x : Fin M.n, r₁ x = S₁ := by
        rw [hSum_split_ab r₁]
        have hna : a₀ ∉ restSet := by simp [hmem_rest]
        have hnb : b₀ ∉ restSet := by simp [hmem_rest]
        simp only [r₁, hna, hnb, ↓reduceIte, zero_add]
        exact Finset.sum_congr rfl (fun x hx => if_pos hx)
      have hr₂_sum : ∑ x : Fin M.n, r₂ x = S₂ := by
        rw [hSum_split_ab r₂]
        have hna : a₀ ∉ restSet := by simp [hmem_rest]
        have hnb : b₀ ∉ restSet := by simp [hmem_rest]
        simp only [r₂, hna, hnb, ↓reduceIte, zero_add]
        exact Finset.sum_congr rfl (fun x hx => if_pos hx)
      have hztil₁_T₁ : z_til₁ ∈ zhSimplexCarrier M.n (zhTetFinset T₁) := by
        refine ⟨?_, ?_, ?_⟩
        · intro i
          dsimp [z_til₁]
          have ha_coef : 0 ≤ 1 / 2 - lam * S₁ + lam * k_sc := by
            have hk_lo := (abs_lt.mp hlam_k_abs).1
            nlinarith [hS₁_le1, hlam_le, hlam_pos]
          have hb_coef : 0 ≤ 1 / 2 - lam * k_sc := by
            have hk_hi := (abs_lt.mp hlam_k_abs).2
            linarith
          have hr_nn : 0 ≤ r₁ i := by dsimp [r₁]; split_ifs; exact hz₁_T₁.1 i; norm_num
          exact add_nonneg (add_nonneg (mul_nonneg ha_coef (hSingle_nn a₀ i))
            (mul_nonneg hb_coef (hSingle_nn b₀ i))) (mul_nonneg (le_of_lt hlam_pos) hr_nn)
        · dsimp [z_til₁]
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hSingle_sum, hr₁_sum]
          ring
        · intro i hi
          have hia : i ≠ a₀ := fun h => hi (h ▸ ha_T₁)
          have hib : i ≠ b₀ := fun h => hi (h ▸ hb_T₁)
          have hri : r₁ i = 0 := by dsimp [r₁]; split_ifs; exact hz₁_T₁.2.2 i hi; rfl
          dsimp [z_til₁]
          simp [Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hib, hri]
      have hztil₂_T₂ : z_til₂ ∈ zhSimplexCarrier M.n (zhTetFinset T₂) := by
        refine ⟨?_, ?_, ?_⟩
        · intro i
          dsimp [z_til₂]
          have ha_coef : 0 ≤ 1 / 2 - lam * S₂ := by nlinarith [hS₂_le1, hlam_le, hlam_pos]
          have hr_nn : 0 ≤ r₂ i := by dsimp [r₂]; split_ifs; exact hz₂_T₂.1 i; norm_num
          exact add_nonneg (add_nonneg (mul_nonneg ha_coef (hSingle_nn a₀ i))
            (mul_nonneg (by norm_num) (hSingle_nn b₀ i))) (mul_nonneg (le_of_lt hlam_pos) hr_nn)
        · dsimp [z_til₂]
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hSingle_sum, hr₂_sum]
          ring
        · intro i hi
          have hia : i ≠ a₀ := fun h => hi (h ▸ ha_T₂)
          have hib : i ≠ b₀ := fun h => hi (h ▸ hb_T₂)
          have hri : r₂ i = 0 := by dsimp [r₂]; split_ifs; exact hz₂_T₂.2.2 i hi; rfl
          dsimp [z_til₂]
          simp [Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hib, hri]
      have hLa_ztil : L_a z_til₁ = L_a z_til₂ := by
        dsimp [z_til₁, z_til₂]
        simp only [map_add, map_smul, hLa_a, hLa_b, smul_zero, zero_add]
        rw [hLa_r₁_eq, smul_add, smul_smul, ← add_assoc, ← add_smul]
        congr 2
        ring
      have hztil_eq : z_til₁ = z_til₂ :=
        hInj_a ⟨T₁, hT₁_mem, ha_T₁, hztil₁_T₁⟩ ⟨T₂, hT₂_mem, ha_T₂, hztil₂_T₂⟩ hLa_ztil
      have hrest_eq : ∀ x ∈ restSet, z₁ x = z₂ x := by
        intro x hx
        rcases (hmem_rest x).mp hx with ⟨hxb, hxa⟩
        have hx_val := congrFun hztil_eq x
        dsimp [z_til₁, z_til₂, r₁, r₂] at hx_val
        simp only [Pi.single_eq_of_ne hxa, Pi.single_eq_of_ne hxb, hx, ↓reduceIte] at hx_val
        nlinarith
      have hS_eq : S₁ = S₂ := Finset.sum_congr rfl hrest_eq
      have hr_eq : r₁ = r₂ := by
        ext x; dsimp [r₁, r₂]; split_ifs with hx; exact hrest_eq x hx; rfl
      
      rw [(hGraw_coords z₁).2.2, (hGraw_coords z₂).2.2,
          hz₁_T₁.2.1, hz₂_T₂.2.1, one_mul] at hEq2
      have heval_eq : pecsLinEval u z₁ = pecsLinEval u z₂ := by
        have hmul := congrArg (· * ε_star) hEq2
        change ((pecsLinEval u z₁ - c_lvl) / ε_star) * ε_star =
          ((pecsLinEval u z₂ - c_lvl) / ε_star) * ε_star at hmul
        rw [div_mul_cancel₀ _ (ne_of_gt hε), div_mul_cancel₀ _ (ne_of_gt hε)] at hmul
        linarith
      have heval_decomp : ∀ z : Fin M.n → ℝ,
          pecsLinEval u z =
            u a₀ * z a₀ + u b₀ * z b₀ + ∑ x ∈ restSet, u x * z x :=
        fun z => hSum_split_ab (fun x => u x * z x)
      rw [heval_decomp z₁, heval_decomp z₂,
          Finset.sum_congr rfl (fun x hx => by rw [hrest_eq x hx])] at heval_eq
      have hza_eq' : z₁ a₀ = z₂ a₀ - (z₁ b₀ - z₂ b₀) := by
        linarith [hz₁_sum1, hz₂_sum1, hS_eq]
      rw [hza_eq'] at heval_eq
      have hzb_diff : (z₁ b₀ - z₂ b₀) * Δu = 0 := by
        have halg : (z₁ b₀ - z₂ b₀) * Δu =
            (u a₀ * (z₂ a₀ - (z₁ b₀ - z₂ b₀)) + u b₀ * z₁ b₀ + ∑ x ∈ restSet, u x * z₂ x) -
            (u a₀ * z₂ a₀ + u b₀ * z₂ b₀ + ∑ x ∈ restSet, u x * z₂ x) := by
          dsimp [Δu]; ring
        rw [halg, heval_eq, sub_self]
      have hzb_eq : z₁ b₀ = z₂ b₀ := by
        rcases mul_eq_zero.mp hzb_diff with h0 | h0
        · linarith
        · exfalso; exact hΔu_ne h0
      have hza_eq : z₁ a₀ = z₂ a₀ := by linarith
      have hz_eq : z₁ = z₂ := by rw [hz₁_split, hz₂_split, hza_eq, hzb_eq, hr_eq]
      exact hInj ⟨t'₁, ht'₁, hw'₁_t⟩ ⟨t'₂, ht'₂, hw'₂_t⟩ hz_eq
    
    have hBall_lam0 : ∃ (lam0 r_avail : ℝ),
        0 < lam0 ∧ lam0 ≤ 1 / 2 ∧ 0 < r_avail ∧
        Metric.ball (lam0 • Q_b) r_avail ⊆ L_a '' M.closedStar a₀ := by
      by_cases hBdry_a₀ : ∃ f_M : Finset (Fin M.n), M.isBdryFace f_M ∧ a₀ ∈ f_M
      · obtain ⟨hNonneg_a, hZeroIff_a, ε_a, hε_a_pos, hHalf_a⟩ := hBdry_a hBdry_a₀
        have hLa_wM : L_a w_M = lam_b • Q_b := by
          rw [hwM_eq, map_add, map_smul, map_smul, hLa_a, hLa_b, smul_zero, zero_add]
        have hwM_z2_nn : 0 ≤ (L_a w_M) 2 := hNonneg_a w_M hwM_star_a
        have hwM_z2_ne : (L_a w_M) 2 ≠ 0 :=
          fun h0 => hwM_not_bdry ((hZeroIff_a w_M hwM_star_a).mp h0)
        have hwM_z2_pos : 0 < (L_a w_M) 2 := lt_of_le_of_ne hwM_z2_nn hwM_z2_ne.symm
        rw [hLa_wM, PiLp.smul_apply, smul_eq_mul] at hwM_z2_pos
        have hQb2_pos : 0 < Q_b 2 := by nlinarith [hlam_b_pos]
        let denom_Q : ℝ := 4 * (‖Q_b‖ + 1)
        have hdenom_Q_pos : 0 < denom_Q := by dsimp [denom_Q]; linarith [norm_nonneg Q_b]
        let lam0 : ℝ := min (1 / 2) (ε_a / denom_Q)
        have hlam0_pos : 0 < lam0 := lt_min (by norm_num) (div_pos hε_a_pos hdenom_Q_pos)
        have hlam0_le : lam0 ≤ 1 / 2 := min_le_left _ _
        have hlam0_norm : ‖lam0 • Q_b‖ < ε_a / 4 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam0_pos]
          have hle_div : lam0 ≤ ε_a / denom_Q := min_le_right _ _
          have hmul : lam0 * denom_Q ≤ ε_a := (le_div_iff₀ hdenom_Q_pos).mp hle_div
          dsimp [denom_Q] at hmul
          nlinarith [norm_nonneg Q_b, hlam0_pos]
        let r_avail : ℝ := min (ε_a / 2) (lam0 * Q_b 2 / 2)
        have hr_avail_pos : 0 < r_avail :=
          lt_min (by linarith) (div_pos (mul_pos hlam0_pos hQb2_pos) (by norm_num))
        refine ⟨lam0, r_avail, hlam0_pos, hlam0_le, hr_avail_pos, ?_⟩
        intro x hx
        have hdist_x : ‖x - lam0 • Q_b‖ < r_avail := by
          rwa [← dist_eq_norm, ← Metric.mem_ball]
        apply hHalf_a
        refine ⟨?_, ?_⟩
        · calc ‖x‖ = ‖(x - lam0 • Q_b) + lam0 • Q_b‖ := by abel_nf
            _ ≤ ‖x - lam0 • Q_b‖ + ‖lam0 • Q_b‖ := norm_add_le _ _
            _ < ε_a / 2 + ε_a / 4 :=
              add_lt_add (lt_of_lt_of_le hdist_x (min_le_left _ _)) hlam0_norm
            _ < ε_a := by linarith
        · have hcoord2 : |(x - lam0 • Q_b) 2| ≤ ‖x - lam0 • Q_b‖ := by
            simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (x - lam0 • Q_b) 2
          have hlt2 : |(x - lam0 • Q_b) 2| < lam0 * Q_b 2 / 2 :=
            lt_of_le_of_lt hcoord2 (lt_of_lt_of_le hdist_x (min_le_right _ _))
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hlt2
          nlinarith [(abs_lt.mp hlt2).1, hlam0_pos, hQb2_pos]
      · have hNotBdry_a₀ : ∀ f_M : Finset (Fin M.n), M.isBdryFace f_M → a₀ ∉ f_M :=
          fun f_M hfM ha_in => hBdry_a₀ ⟨f_M, hfM, ha_in⟩
        obtain ⟨ε_a, hε_a_pos, hIntBall⟩ := hInt_a hNotBdry_a₀
        let denom_Q : ℝ := 4 * (‖Q_b‖ + 1)
        have hdenom_Q_pos : 0 < denom_Q := by dsimp [denom_Q]; linarith [norm_nonneg Q_b]
        let lam0 : ℝ := min (1 / 2) (ε_a / denom_Q)
        have hlam0_pos : 0 < lam0 := lt_min (by norm_num) (div_pos hε_a_pos hdenom_Q_pos)
        have hlam0_le : lam0 ≤ 1 / 2 := min_le_left _ _
        have hlam0_norm : ‖lam0 • Q_b‖ < ε_a / 4 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam0_pos]
          have hmul : lam0 * denom_Q ≤ ε_a := (le_div_iff₀ hdenom_Q_pos).mp (min_le_right _ _)
          dsimp [denom_Q] at hmul
          nlinarith [norm_nonneg Q_b, hlam0_pos]
        refine ⟨lam0, ε_a / 2, hlam0_pos, hlam0_le, by linarith, ?_⟩
        intro x hx
        have hdist_x : ‖x - lam0 • Q_b‖ < ε_a / 2 := by
          rwa [← dist_eq_norm, ← Metric.mem_ball]
        apply hIntBall
        rw [Metric.mem_ball, dist_zero_right]
        calc ‖x‖ = ‖(x - lam0 • Q_b) + lam0 • Q_b‖ := by abel_nf
          _ ≤ ‖x - lam0 • Q_b‖ + ‖lam0 • Q_b‖ := norm_add_le _ _
          _ < ε_a / 2 + ε_a / 4 := add_lt_add hdist_x hlam0_norm
          _ < ε_a := by linarith
    obtain ⟨lam0, r_avail, hlam0_pos, hlam0_le, hr_avail_pos, hBall_avail⟩ := hBall_lam0
    
    let nonStarTets := (N_sl.tets.filter (fun t' => decide (z_v ∉ zhTetFinset t'))).toFinset
    let K_non : Set (Fin N_sl.n → ℝ) :=
      ⋃ t' ∈ nonStarTets, zhSimplexCarrier N_sl.n (zhTetFinset t')
    have hComp_πnon : IsCompact (π_sl '' K_non) :=
      (nonStarTets.finite_toSet.isCompact_biUnion
        (fun t' _ => hSimp_compact N_sl.n (zhTetFinset t'))).image
        π_sl.continuous_of_finiteDimensional
    have hwM_nin_non : w_M ∉ π_sl '' K_non := by
      rintro ⟨z', hz'_non, hπ_eq⟩
      have hz'_carr : z' ∈ N_sl.carrier := by
        rcases Set.mem_iUnion₂.mp hz'_non with ⟨t', ht'_ns, hz'_t'⟩
        exact ⟨t', (List.mem_filter.mp (List.mem_toFinset.mp ht'_ns)).1, hz'_t'⟩
      have hzv_carr : (Pi.single z_v (1 : ℝ) : Fin N_sl.n → ℝ) ∈ N_sl.carrier :=
        ⟨t'₀, ht'₀_mem, hSimp_single hzv_t'₀⟩
      have hz'_eq : z' = Pi.single z_v (1 : ℝ) := hInj hz'_carr hzv_carr hπ_eq
      rw [hz'_eq] at hz'_non
      rcases Set.mem_iUnion₂.mp hz'_non with ⟨t', ht'_ns, hzv_t'⟩
      have hnzv : z_v ∉ zhTetFinset t' :=
        of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp ht'_ns)).2
      have h10 := hzv_t'.2.2 z_v hnzv
      simp at h10
    obtain ⟨δ_star, hδ_star_pos, hδ_star_avoid⟩ := hAvoidCompact hComp_πnon hwM_nin_non
    have hLift_wM : ∀ w ∈ M.carrier, ‖w - w_M‖ < δ_star →
        ∃ w' ∈ N_sl.closedStar z_v, π_sl w' = w := by
      intro w hw_carr hnorm_lt
      have hw_img : w ∈ π_sl '' N_sl.carrier := by rwa [hImg]
      rcases hw_img with ⟨w', ⟨t', ht'_mem, hw'_t'⟩, rfl⟩
      by_cases hzv_in : z_v ∈ zhTetFinset t'
      · exact ⟨w', ⟨t', ht'_mem, hzv_in, hw'_t'⟩, rfl⟩
      · exfalso
        have hw'_non : w' ∈ K_non :=
          Set.mem_iUnion₂.mpr ⟨t',
            List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ht'_mem, decide_eq_true hzv_in⟩), hw'_t'⟩
        exact hδ_star_avoid (π_sl w') (by rwa [dist_eq_norm]) ⟨w', hw'_non, rfl⟩
    
    let μ_star : ℝ := min lam_a lam_b
    have hμ_star_pos : 0 < μ_star := lt_min hlam_a_pos hlam_b_pos
    let ν_star : ℝ := min μ_star δ_star
    have hν_star_pos : 0 < ν_star := lt_min hμ_star_pos hδ_star_pos
    let M_diff : ℝ := 1 + ∑ x : Fin M.n, |u x - u a₀|
    have hM_diff_pos : 0 < M_diff := by
      dsimp [M_diff]
      have hsum_nn : 0 ≤ ∑ x : Fin M.n, |u x - u a₀| :=
        Finset.sum_nonneg (fun x _ => abs_nonneg (u x - u a₀))
      linarith
    let ρ : ℝ := min (lam0 / 2) (min (ν_star / 8) (ν_star * Δu / (8 * M_diff)))
    have hρ_pos : 0 < ρ :=
      lt_min (by linarith) (lt_min (by linarith)
        (div_pos (mul_pos hν_star_pos hΔu_pos) (by positivity)))
    let K_bad0 : Set (Fin M.n → ℝ) :=
      M.closedStar a₀ ∩
        ({w : Fin M.n → ℝ | ρ ≤ |w b₀ - lam0|} ∪
         {w : Fin M.n → ℝ | ρ ≤ ∑ x ∈ restSet, w x})
    have hComp_Lbad0 : IsCompact (L_a '' K_bad0) := by
      have hCl1 : IsClosed {w : Fin M.n → ℝ | ρ ≤ |w b₀ - lam0|} :=
        isClosed_le continuous_const (((continuous_apply b₀).sub continuous_const).abs)
      have hCl2 : IsClosed {w : Fin M.n → ℝ | ρ ≤ ∑ x ∈ restSet, w x} :=
        isClosed_le continuous_const (continuous_finset_sum _ (fun x _ => continuous_apply x))
      exact ((hStar_compact M a₀).inter_right (hCl1.union hCl2)).image
        L_a.continuous_of_finiteDimensional
    let w_0pt : Fin M.n → ℝ := (1 - lam0) • Pi.single a₀ (1 : ℝ) + lam0 • Pi.single b₀ (1 : ℝ)
    have hw_0pt_star : w_0pt ∈ M.closedStar a₀ :=
      ⟨t₀, ht₀_mem, ha₀_in_t₀, hSimp_convex M.n (zhTetFinset t₀)
        (hSimp_single ha₀_in_t₀) (hSimp_single hb₀_in_t₀)
        (by linarith) (le_of_lt hlam0_pos) (by ring)⟩
    have hLa_0pt : L_a w_0pt = lam0 • Q_b := by
      dsimp [w_0pt]; rw [map_add, map_smul, map_smul, hLa_a, hLa_b, smul_zero, zero_add]
    have hlam0Qb_nin : lam0 • Q_b ∉ L_a '' K_bad0 := by
      rintro ⟨w, ⟨hw_st, hw_bad⟩, hLw⟩
      have hw_eq : w = w_0pt := hInj_a hw_st hw_0pt_star (hLw.trans hLa_0pt.symm)
      rw [hw_eq] at hw_bad
      rcases hw_bad with h1 | h2
      · change ρ ≤ |w_0pt b₀ - lam0| at h1
        have hwb0 : w_0pt b₀ = lam0 := by
          dsimp [w_0pt]; simp [Pi.single_eq_of_ne hab_ne.symm]
        rw [hwb0, sub_self, abs_zero] at h1
        linarith
      · change ρ ≤ ∑ x ∈ restSet, w_0pt x at h2
        have hrest0 : ∑ x ∈ restSet, w_0pt x = 0 := by
          refine Finset.sum_eq_zero (fun x hx => ?_)
          rcases (hmem_rest x).mp hx with ⟨hxb, hxa⟩
          dsimp [w_0pt]
          simp [Pi.single_eq_of_ne hxa, Pi.single_eq_of_ne hxb]
        rw [hrest0] at h2
        linarith
    obtain ⟨r_raw, hr_raw_pos, hr_raw_avoid⟩ := hAvoidCompact hComp_Lbad0 hlam0Qb_nin
    
    let r₀ : ℝ := min r_raw r_avail
    have hr₀_pos : 0 < r₀ := lt_min hr_raw_pos hr_avail_pos
    let C_frame : ℝ := 1 + ‖u₁‖ / normSq3 u₁ + ‖u₂‖ / normSq3 u₂
    have hC_frame_pos : 0 < C_frame := by
      dsimp [C_frame]
      have h1 : 0 ≤ ‖u₁‖ / normSq3 u₁ := div_nonneg (norm_nonneg u₁) (le_of_lt hns1_pos)
      have h2 : 0 ≤ ‖u₂‖ / normSq3 u₂ := div_nonneg (norm_nonneg u₂) (le_of_lt hns2_pos)
      linarith
    let ε' : ℝ := min (r₀ / (2 * C_frame)) (ν_star * Δu / (8 * ε_star))
    have hε'_pos : 0 < ε' :=
      lt_min (div_pos hr₀_pos (by positivity))
        (div_pos (mul_pos hν_star_pos hΔu_pos) (by positivity))
    refine ⟨slicePos, hSlice_zv_zero, hSlice_inj, hSlice_z2, ε', hε'_pos, ?_⟩
    intro y hy
    have hy_norm : ‖y‖ < ε' := by rwa [Metric.mem_ball, dist_zero_right] at hy
    have hy_coord : ∀ j : Fin 3, |y j| < ε' := by
      intro j
      have hj : |y j| ≤ ‖y‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y j
      exact lt_of_le_of_lt hj hy_norm
    let x_perp : R3 :=
      lam0 • Q_b + (y 0 / normSq3 u₁) • u₁ + (y 1 / normSq3 u₂) • u₂
    have hdist_xperp : dist x_perp (lam0 • Q_b) < r₀ := by
      rw [dist_eq_norm]
      have hsub : x_perp - lam0 • Q_b = (y 0 / normSq3 u₁) • u₁ + (y 1 / normSq3 u₂) • u₂ := by
        dsimp [x_perp]; abel
      rw [hsub]
      have h1 : ‖(y 0 / normSq3 u₁) • u₁‖ ≤ ε' * (‖u₁‖ / normSq3 u₁) := by
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hns1_pos]
        calc (|y 0| / normSq3 u₁) * ‖u₁‖
            = |y 0| * (‖u₁‖ / normSq3 u₁) := by ring
          _ ≤ ε' * (‖u₁‖ / normSq3 u₁) :=
            mul_le_mul_of_nonneg_right (le_of_lt (hy_coord 0))
              (div_nonneg (norm_nonneg u₁) (le_of_lt hns1_pos))
      have h2 : ‖(y 1 / normSq3 u₂) • u₂‖ ≤ ε' * (‖u₂‖ / normSq3 u₂) := by
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hns2_pos]
        calc (|y 1| / normSq3 u₂) * ‖u₂‖
            = |y 1| * (‖u₂‖ / normSq3 u₂) := by ring
          _ ≤ ε' * (‖u₂‖ / normSq3 u₂) :=
            mul_le_mul_of_nonneg_right (le_of_lt (hy_coord 1))
              (div_nonneg (norm_nonneg u₂) (le_of_lt hns2_pos))
      have hε'_le : ε' * (2 * C_frame) ≤ r₀ :=
        (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
      calc ‖(y 0 / normSq3 u₁) • u₁ + (y 1 / normSq3 u₂) • u₂‖
          ≤ ‖(y 0 / normSq3 u₁) • u₁‖ + ‖(y 1 / normSq3 u₂) • u₂‖ := norm_add_le _ _
        _ ≤ ε' * (‖u₁‖ / normSq3 u₁) + ε' * (‖u₂‖ / normSq3 u₂) := add_le_add h1 h2
        _ < ε' * C_frame := by dsimp [C_frame]; linarith
        _ < r₀ := by nlinarith
    have hxperp_avail : x_perp ∈ L_a '' M.closedStar a₀ :=
      hBall_avail (Metric.mem_ball.mpr (lt_of_lt_of_le hdist_xperp (min_le_right _ _)))
    have hxperp_not_bad : x_perp ∉ L_a '' K_bad0 :=
      hr_raw_avoid x_perp (lt_of_lt_of_le hdist_xperp (min_le_left _ _))
    obtain ⟨w_base, hw_base_st, hLa_wbase⟩ := hxperp_avail
    have hw_base_not_bad : w_base ∉ K_bad0 :=
      fun hmem => hxperp_not_bad ⟨w_base, hmem, hLa_wbase⟩
    have hwbase_b_close : |w_base b₀ - lam0| < ρ := by
      by_contra hge
      exact hw_base_not_bad ⟨hw_base_st, Or.inl (le_of_not_gt hge)⟩
    let S_rest : ℝ := ∑ x ∈ restSet, w_base x
    have hS_rest_lt : S_rest < ρ := by
      by_contra hge
      exact hw_base_not_bad ⟨hw_base_st, Or.inr (le_of_not_gt hge)⟩
    have hρ_le1 : ρ ≤ lam0 / 2 := min_le_left _ _
    have hρ_le2 : ρ ≤ ν_star / 8 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hρ_le3 : ρ ≤ ν_star * Δu / (8 * M_diff) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have hwbase_b_pos : 0 < w_base b₀ := by
      linarith [(abs_lt.mp hwbase_b_close).1, hρ_le1, hlam0_pos]
    rcases hw_base_st with ⟨T, hT_mem, ha_in_T, hw_base_T⟩
    have hb_in_T : b₀ ∈ zhTetFinset T := by
      by_contra hnb
      linarith [hw_base_T.2.2 b₀ hnb, hwbase_b_pos]
    have hS_rest_nn : 0 ≤ S_rest := Finset.sum_nonneg (fun x _ => hw_base_T.1 x)
    have hwbase_sum : w_base a₀ + w_base b₀ + S_rest = 1 := by
      rw [← hSum_split_ab w_base]; exact hw_base_T.2.1
    
    let R_u : ℝ := ∑ x ∈ restSet, w_base x * (u x - u a₀)
    have hRu_abs : |R_u| < ν_star * Δu / 8 := by
      have hterm_le : ∀ x ∈ restSet, |w_base x * (u x - u a₀)| ≤ w_base x * M_diff := by
        intro x _
        rw [abs_mul, abs_of_nonneg (hw_base_T.1 x)]
        apply mul_le_mul_of_nonneg_left _ (hw_base_T.1 x)
        have hsingle : |u x - u a₀| ≤ ∑ j : Fin M.n, |u j - u a₀| :=
          Finset.single_le_sum (fun j _ => abs_nonneg (u j - u a₀)) (Finset.mem_univ x)
        dsimp [M_diff]
        linarith
      have hρM : ρ * (8 * M_diff) ≤ ν_star * Δu :=
        (le_div_iff₀ (by positivity)).mp hρ_le3
      calc |R_u|
          ≤ ∑ x ∈ restSet, |w_base x * (u x - u a₀)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x ∈ restSet, w_base x * M_diff := Finset.sum_le_sum hterm_le
        _ = S_rest * M_diff := (Finset.sum_mul _ _ _).symm
        _ < ρ * M_diff := mul_lt_mul_of_pos_right hS_rest_lt hM_diff_pos
        _ ≤ ν_star * Δu / 8 := by linarith
    have hy2_scaled : |ε_star * y 2| < ν_star * Δu / 8 := by
      rw [abs_mul, abs_of_pos hε]
      have hε'_le2 : ε' * (8 * ε_star) ≤ ν_star * Δu :=
        (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
      have hlt : ε_star * |y 2| < ε_star * ε' := mul_lt_mul_of_pos_left (hy_coord 2) hε
      linarith
    let β : ℝ := lam_b + (ε_star * y 2 - R_u) / Δu
    have hβ_diff : |β - lam_b| < ν_star / 4 := by
      have hsub : β - lam_b = (ε_star * y 2 - R_u) / Δu := by dsimp [β]; ring
      rw [hsub, abs_div, abs_of_pos hΔu_pos, div_lt_iff₀ hΔu_pos]
      have htri : |ε_star * y 2 - R_u| ≤ |ε_star * y 2| + |R_u| := abs_sub _ _
      linarith
    let s_sh : ℝ := β - w_base b₀
    let w_sh : Fin M.n → ℝ :=
      w_base + s_sh • (Pi.single b₀ (1 : ℝ) - Pi.single a₀ (1 : ℝ))
    have hw_sh_b : w_sh b₀ = β := by
      dsimp [w_sh, s_sh]
      simp [Pi.single_eq_of_ne hab_ne.symm]
    have hw_sh_a : w_sh a₀ = lam_a - S_rest - (β - lam_b) := by
      dsimp [w_sh, s_sh]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne hab_ne, Pi.single_eq_same]
      linarith [hwbase_sum, hlam_sum]
    have hw_sh_rest : ∀ x ∈ restSet, w_sh x = w_base x := by
      intro x hx
      rcases (hmem_rest x).mp hx with ⟨hxb, hxa⟩
      dsimp [w_sh]
      simp [Pi.single_eq_of_ne hxb, Pi.single_eq_of_ne hxa]
    have hν_le_μ : ν_star ≤ μ_star := min_le_left _ _
    have hν_le_δ : ν_star ≤ δ_star := min_le_right _ _
    have hμ_le_a : μ_star ≤ lam_a := min_le_left _ _
    have hμ_le_b : μ_star ≤ lam_b := min_le_right _ _
    have hw_sh_T : w_sh ∈ zhSimplexCarrier M.n (zhTetFinset T) := by
      refine ⟨?_, ?_, ?_⟩
      · intro i
        by_cases hia : i = a₀
        · subst hia
          rw [hw_sh_a]
          linarith [(abs_lt.mp hβ_diff).2, hS_rest_lt, hρ_le2, hν_le_μ, hμ_le_a, hμ_star_pos]
        · by_cases hib : i = b₀
          · subst hib
            rw [hw_sh_b]
            linarith [(abs_lt.mp hβ_diff).1, hν_le_μ, hμ_le_b, hμ_star_pos]
          · rw [hw_sh_rest i ((hmem_rest i).mpr ⟨hib, hia⟩)]
            exact hw_base_T.1 i
      · dsimp [w_sh]
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          hw_base_T.2.1, hSingle_sum]
        ring
      · intro i hi
        have hia : i ≠ a₀ := fun h => hi (h ▸ ha_in_T)
        have hib : i ≠ b₀ := fun h => hi (h ▸ hb_in_T)
        rw [hw_sh_rest i ((hmem_rest i).mpr ⟨hib, hia⟩)]
        exact hw_base_T.2.2 i hi
    have hw_sh_close : ‖w_sh - w_M‖ < δ_star := by
      rw [pi_norm_lt_iff hδ_star_pos]
      intro i
      rw [Pi.sub_apply, Real.norm_eq_abs]
      by_cases hia : i = a₀
      · subst hia
        rw [hw_sh_a, hwM_a]
        have hsub : lam_a - S_rest - (β - lam_b) - lam_a = -(S_rest + (β - lam_b)) := by ring
        rw [hsub, abs_neg]
        calc |S_rest + (β - lam_b)|
            ≤ |S_rest| + |β - lam_b| := abs_add_le _ _
          _ = S_rest + |β - lam_b| := by rw [abs_of_nonneg hS_rest_nn]
          _ < ν_star / 8 + ν_star / 4 := add_lt_add (lt_of_lt_of_le hS_rest_lt hρ_le2) hβ_diff
          _ < δ_star := by linarith
      · by_cases hib : i = b₀
        · subst hib
          rw [hw_sh_b, hwM_b]
          linarith
        · have hir : i ∈ restSet := (hmem_rest i).mpr ⟨hib, hia⟩
          have hwM_i0 : w_M i = 0 := by
            rw [hwM_eq]
            simp [Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hib]
          rw [hw_sh_rest i hir, hwM_i0, sub_zero, abs_of_nonneg (hw_base_T.1 i)]
          have hle_S : w_base i ≤ S_rest :=
            Finset.single_le_sum (fun x _ => hw_base_T.1 x) hir
          linarith [hle_S, hS_rest_lt, hρ_le2, hν_le_δ, hν_star_pos]
    obtain ⟨w', hw'_st, hπ_w'⟩ := hLift_wM w_sh ⟨T, hT_mem, hw_sh_T⟩ hw_sh_close
    refine ⟨w', hw'_st, ?_⟩
    dsimp only
    rw [hSlice_eq w', hπ_w']
    obtain ⟨hc0, hc1, hc2⟩ := hGraw_coords w_sh
    have hLa_wsh : L_a w_sh = x_perp + s_sh • Q_b := by
      dsimp [w_sh]
      rw [map_add, map_smul, map_sub, hLa_wbase, hLa_b, hLa_a, sub_zero]
    have heval_wsh : pecsLinEval u w_sh = c_lvl + ε_star * y 2 := by
      have h1 := hSum_split_ab (fun x => u x * w_sh x)
      change pecsLinEval u w_sh = _ at h1
      have hrest_eq_u : ∑ x ∈ restSet, u x * w_sh x =
          u a₀ * S_rest + R_u := by
        calc ∑ x ∈ restSet, u x * w_sh x
            = ∑ x ∈ restSet, (u a₀ * w_base x + w_base x * (u x - u a₀)) :=
              Finset.sum_congr rfl (fun x hx => by rw [hw_sh_rest x hx]; ring)
          _ = u a₀ * S_rest + R_u := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hwsh_sum1 : w_sh a₀ + w_sh b₀ + S_rest = 1 := by
        dsimp [S_rest]
        rw [← Finset.sum_congr rfl hw_sh_rest, ← hSum_split_ab w_sh]
        exact hw_sh_T.2.1
      have hwa_form : w_sh a₀ = 1 - β - S_rest := by linarith [hw_sh_b, hwsh_sum1]
      rw [h1, hwa_form, hw_sh_b, hrest_eq_u]
      have halg : u a₀ * (1 - β - S_rest) + u b₀ * β + (u a₀ * S_rest + R_u) =
          u a₀ + β * Δu + R_u := by dsimp [Δu]; ring
      rw [halg]
      have hβ_mul : β * Δu = (c_lvl - u a₀) + (ε_star * y 2 - R_u) := by
        dsimp [β, lam_b]
        field_simp [hΔu_ne]
      linarith
    ext k
    fin_cases k
    · change (G_raw w_sh) 0 = y 0
      rw [hc0, hLa_wsh]
      dsimp [x_perp]
      rw [hdot3_add, hdot3_add, hdot3_add, hdot3_smul, hdot3_smul, hdot3_smul, hdot3_smul,
          hu1_Qb, hu1_u2, hu1_self]
      field_simp [hns1_ne]
      ring
    · change (G_raw w_sh) 1 = y 1
      rw [hc1, hLa_wsh]
      dsimp [x_perp]
      rw [hdot3_add, hdot3_add, hdot3_add, hdot3_smul, hdot3_smul, hdot3_smul, hdot3_smul,
          hu2_Qb, show dot3 u₂ u₁ = 0 by dsimp [dot3] at hu1_u2 ⊢; linarith, hu2_self]
      field_simp [hns2_ne]
      ring
    · change (G_raw w_sh) 2 = y 2
      rw [hc2, heval_wsh, hw_sh_T.2.1, one_mul]
      field_simp [ne_of_gt hε]
      ring

  
  intro N_sl π_sl R C O
    hN_ne hN_nodup hN_card4 hN_no_orphan hRef hInj hImg hUnsplitFace

  let O' : Fin M.n → Fin N_sl.n := O
  let C' : Fin R → Fin 5 → Fin N_sl.n := C

  have hO'_inj : Function.Injective O' := by
    intro v₁ v₂ heq
    have hval : (O' v₁).val = (O' v₂).val := congrArg Fin.val heq
    dsimp [O', O, pecsBandOrigFin] at hval
    exact Fin.ext (by omega)

  have hπ_single : ∀ z : Fin N_sl.n,
      π_sl (Pi.single z (1 : ℝ)) = pecsBandVertImg M u c_star ε_star z := by
    intro z
    let z' : Fin (pecsBandNumVerts M u c_star ε_star) := z
    change (Fintype.linearCombination ℝ (pecsBandVertImg M u c_star ε_star))
        (Pi.single z' (1 : ℝ)) = pecsBandVertImg M u c_star ε_star z'
    rw [Fintype.linearCombination_apply, Finset.sum_eq_single z']
    · simp
    · intro i _ hiz; simp [Pi.single_eq_of_ne hiz]
    · intro hz; exact absurd (Finset.mem_univ z') hz

  have hπ_O : ∀ v : Fin M.n, π_sl (Pi.single (O' v) (1 : ℝ)) = Pi.single v (1 : ℝ) := by
    intro v
    rw [hπ_single (O' v)]
    have hnlt : ¬ (O' v).val < 5 * (pecsBandCrossEdges M u c_star ε_star).length := by
      dsimp [O', O, pecsBandOrigFin]; omega
    dsimp [pecsBandVertImg]
    rw [dif_neg hnlt]
    congr 1
    ext
    dsimp [O', O, pecsBandOrigFin]
    omega

  have hCross_bounds : ∀ r : Fin R,
      let ab := (pecsBandCrossEdges M u c_star ε_star)[r.val]'r.isLt
      u ab.1 < c_star - 2 * ε_star ∧ c_star + 2 * ε_star < u ab.2 := by
    intro r
    let ab := (pecsBandCrossEdges M u c_star ε_star)[r.val]'r.isLt
    have hab_mem : ab ∈ pecsBandCrossEdges M u c_star ε_star := List.getElem_mem r.isLt
    dsimp [pecsBandCrossEdges] at hab_mem
    have hab_prop := @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hab_mem).2
    exact ⟨hab_prop.1, hab_prop.2.1⟩

  have hπ_C : ∀ (r : Fin R) (m : Fin 5),
      let ab := (pecsBandCrossEdges M u c_star ε_star)[r.val]'r.isLt
      let c_m : ℝ := c_star + ((m.val : ℝ) - 2) * ε_star
      π_sl (Pi.single (C' r m) (1 : ℝ)) =
        ((u ab.2 - c_m) / (u ab.2 - u ab.1)) • Pi.single ab.1 (1 : ℝ) +
        ((c_m - u ab.1) / (u ab.2 - u ab.1)) • Pi.single ab.2 (1 : ℝ) := by
    intro r m
    rw [hπ_single (C' r m)]
    have hlt : (C' r m).val < 5 * (pecsBandCrossEdges M u c_star ε_star).length := by
      have hr := r.isLt
      have hm := m.isLt
      dsimp [C', C, pecsBandCutFin, R] at hr hm ⊢
      omega
    dsimp [pecsBandVertImg]
    rw [dif_pos hlt]
    have hdiv : (C' r m).val / 5 = r.val := by
      have hm := m.isLt; dsimp [C', C, pecsBandCutFin] at hm ⊢; omega
    have hmod : (C' r m).val % 5 = m.val := by
      have hm := m.isLt; dsimp [C', C, pecsBandCutFin] at hm ⊢; omega
    simp only [hdiv, hmod]

  have hC_level_bounds : ∀ (r : Fin R) (m : Fin 5),
      let ab := (pecsBandCrossEdges M u c_star ε_star)[r.val]'r.isLt
      let c_m : ℝ := c_star + ((m.val : ℝ) - 2) * ε_star
      c_star - 2 * ε_star ≤ c_m ∧ c_m ≤ c_star + 2 * ε_star ∧
      u ab.1 < c_m ∧ c_m < u ab.2 ∧
      π_sl (Pi.single (C' r m) (1 : ℝ)) ∉ M.bdryCarrier := by
    intro r m
    let ab := (pecsBandCrossEdges M u c_star ε_star)[r.val]'r.isLt
    let c_m : ℝ := c_star + ((m.val : ℝ) - 2) * ε_star
    have hab := hCross_bounds r
    change u ab.1 < c_star - 2 * ε_star ∧ c_star + 2 * ε_star < u ab.2 at hab
    have hm_le : m.val ≤ 4 := by omega
    have hm_nn : (0 : ℝ) ≤ (m.val : ℝ) := Nat.cast_nonneg m.val
    have hm_r4 : (m.val : ℝ) ≤ 4 := by exact_mod_cast hm_le
    have hcm_lo : c_star - 2 * ε_star ≤ c_m := by
      dsimp [c_m]; nlinarith
    have hcm_hi : c_m ≤ c_star + 2 * ε_star := by
      dsimp [c_m]; nlinarith
    have hu_lo : u ab.1 < c_m := lt_of_lt_of_le hab.1 hcm_lo
    have hu_hi : c_m < u ab.2 := lt_of_le_of_lt hcm_hi hab.2
    refine ⟨hcm_lo, hcm_hi, hu_lo, hu_hi, ?_⟩
    intro hmem_bdry
    have hne : u ab.2 - u ab.1 ≠ 0 := by linarith
    have heval : pecsLinEval u (π_sl (Pi.single (C' r m) (1 : ℝ))) = c_m := by
      rw [hπ_C r m, hLinEval_linear, hLinEval_single, hLinEval_single]
      dsimp [ab, c_m] at hne ⊢
      field_simp [hne]
      ring
    rw [← hUnion_B] at hmem_bdry
    rcases hmem_bdry with hBin | hBout
    · have h1 := hEval_Bin _ hBin
      linarith
    · have h2 := hEval_Bout _ hBout
      linarith

  obtain ⟨hNoClash_sl, hFaceMult_sl, hBdry⟩ :=
    hGenFacesBdry N_sl π_sl O' hO'_inj hπ_O hN_nodup hN_card4 hRef hInj hImg hUnsplitFace

  have hCutSliceAll : ∀ (r : Fin R) (m : Fin 5),
      ∃ slicePos : Fin N_sl.n → R3,
        let sliceMap : (Fin N_sl.n → ℝ) → R3 := fun w => ∑ i : Fin N_sl.n, w i • slicePos i
        slicePos (C' r m) = 0 ∧
        Set.InjOn sliceMap (N_sl.closedStar (C' r m)) ∧
        (∀ w ∈ N_sl.closedStar (C' r m),
          (sliceMap w) 2 = (pecsLinEval u (π_sl w) - c_star) / ε_star - ((m.val : ℝ) - 2)) ∧
        (∃ ε > 0, Metric.ball (0 : R3) ε ⊆ sliceMap '' N_sl.closedStar (C' r m)) := by
    intro r m
    let ab := (pecsBandCrossEdges M u c_star ε_star)[r.val]'r.isLt
    let c_m : ℝ := c_star + ((m.val : ℝ) - 2) * ε_star
    obtain ⟨_, _, hu_a, hu_b, hnot_bdry⟩ := hC_level_bounds r m
    obtain ⟨slicePos, hsp0, hsp_inj, hsp_z2, hsp_ball⟩ :=
      hEdgeOrtho N_sl π_sl hN_no_orphan hRef hInj hImg
        (C' r m) ab.1 ab.2 c_m hu_a hu_b (hπ_C r m) hnot_bdry
    refine ⟨slicePos, hsp0, hsp_inj, ?_, hsp_ball⟩
    intro w hw
    rw [hsp_z2 w hw]
    dsimp [c_m]
    field_simp [ne_of_gt hε]
    ring

  refine ⟨?_, hBdry, ?_⟩
  · 
    refine ⟨hN_ne, hN_nodup, hN_card4, hN_no_orphan, hFaceMult_sl, hNoClash_sl, ?_⟩
    intro v'
    by_cases hv' : v'.val < 5 * R
    · have hr : v'.val / 5 < R := by omega
      have hm : v'.val % 5 < 5 := by omega
      let r₀ : Fin R := ⟨v'.val / 5, hr⟩
      let m₀ : Fin 5 := ⟨v'.val % 5, hm⟩
      have hv'_eq : v' = C' r₀ m₀ := by
        ext
        dsimp [C', C, pecsBandCutFin, r₀, m₀]
        omega
      rw [hv'_eq]
      obtain ⟨slicePos, hsp0, hsp_inj, _, hsp_ball⟩ := hCutSliceAll r₀ m₀
      have hC_not_bdryN : ∀ f : Finset (Fin N_sl.n), N_sl.isBdryFace f → C' r₀ m₀ ∉ f := by
        intro f hf hC_in_f
        have hmem_N : (Pi.single (C' r₀ m₀) (1 : ℝ) : Fin N_sl.n → ℝ) ∈ N_sl.bdryCarrier :=
          ⟨f, hf, hSimp_single hC_in_f⟩
        have hmem_M : π_sl (Pi.single (C' r₀ m₀) (1 : ℝ)) ∈ M.bdryCarrier := by
          rw [← hBdry]
          exact ⟨_, hmem_N, rfl⟩
        exact (hC_level_bounds r₀ m₀).2.2.2.2 hmem_M
      refine ⟨slicePos, hsp0, hsp_inj, fun _ => hsp_ball, ?_⟩
      rintro ⟨f, hf, hC_in_f⟩
      exact False.elim (hC_not_bdryN f hf hC_in_f)
    · have hv_lt : v'.val - 5 * R < M.n := by
        have hlt := v'.isLt
        dsimp [N_sl, pecsBandMan, pecsBandNumVerts, R] at hv' hlt
        omega
      let v₀ : Fin M.n := ⟨v'.val - 5 * R, hv_lt⟩
      have hv'_eq : v' = O' v₀ := by
        ext
        dsimp [O', O, pecsBandOrigFin, v₀, R]
        omega
      rw [hv'_eq]
      exact hOrigStar N_sl π_sl hN_no_orphan hRef hInj hImg hBdry (O' v₀) v₀ (hπ_O v₀)
  · 
    intro r m _
    exact hCutSliceAll r m


theorem pecs_band_global_bic_pa_and_prism_bij : ∀ (M : ZHCombMan3) (u : Fin M.n → ℝ) (c_star ε_star : ℝ)
      (n_S : ℕ) (ι_S : Fin n_S → Fin (pecsBandMan M u c_star ε_star).n),
      0 < ε_star →
      Function.Injective ι_S →
      (∀ w : Fin n_S, ∃ r : Fin (pecsBandCrossEdges M u c_star ε_star).length,
        ι_S w = pecsBandCutFin M u c_star ε_star r 2) →
      let N_sl := pecsBandMan M u c_star ε_star
      let π_sl := pecsBandProj M u c_star ε_star
      let R := (pecsBandCrossEdges M u c_star ε_star).length
      let C := pecsBandCutFin M u c_star ε_star
      let bic := pecsBandGlobalBic M u c_star ε_star ι_S
      Continuous bic ∧
      (∀ u_s : Fin n_S → ℝ, (∀ i : Fin n_S, 0 ≤ u_s i) → ∑ i : Fin n_S, u_s i = 1 →
        (bic (u_s, 0) = pbtcPushLinear ι_S u_s ∧
         ∀ s ∈ Set.Icc (-2 : ℝ) 2,
           pecsLinEval u (π_sl (bic (u_s, s))) = c_star + s * ε_star ∧
           (∀ r : Fin R, ∑ m : Fin 5, (bic (u_s, s)) (C r m) = (pbtcPushLinear ι_S u_s) (C r 2)) ∧
           ∑ r : Fin R, ∑ m : Fin 5, ((m.val : ℝ) - 2) * (bic (u_s, s)) (C r m) = s)) ∧
      (∀ f : Fin n_S × Fin n_S × Fin n_S, ∀ r₀ r₁ r₂ : Fin R,
        (pbtcTriFinset f).card = 3 →
        r₀ < r₁ → r₁ < r₂ →
        (pbtcTriFinset f).image ι_S = {C r₀ 2, C r₁ 2, C r₂ 2} →
        IsZHChartPAOn (pecsStdTriPrism3 (-2) 2) (fun x => bic (pecsStdTriEmbed n_S f x, x 2)) ∧
        ∀ m : Fin 4, ∀ posPar : Bool,
          bic '' (zhSimplexCarrier n_S (pbtcTriFinset f) ×ˢ
              Set.Icc ((m.val : ℝ) - 2) ((m.val : ℝ) - 1)) =
            ⋃ tp ∈ kstPrism3
              (C r₀ ⟨m.val, by omega⟩, C r₁ ⟨m.val, by omega⟩, C r₂ ⟨m.val, by omega⟩)
              (C r₀ ⟨m.val + 1, by omega⟩, C r₁ ⟨m.val + 1, by omega⟩, C r₂ ⟨m.val + 1, by omega⟩)
              posPar, zhSimplexCarrier N_sl.n (zhTetFinset tp)) :=
by
  intro M u c_star ε_star n_S ι_S hε hInj_ι hVert
  dsimp only
  let Nv : ℕ := (pecsBandMan M u c_star ε_star).n
  let π_sl : (Fin Nv → ℝ) →ₗ[ℝ] (Fin M.n → ℝ) := pecsBandProj M u c_star ε_star
  let R : ℕ := (pecsBandCrossEdges M u c_star ε_star).length
  let bic : (Fin n_S → ℝ) × ℝ → (Fin Nv → ℝ) := pecsBandGlobalBic M u c_star ε_star ι_S
  obtain ⟨C, hC_fun, hC_val⟩ : ∃ C : Fin R → Fin 5 → Fin Nv,
      C = pecsBandCutFin M u c_star ε_star ∧
      (∀ (r : Fin R) (m : Fin 5), (C r m).val = 5 * r.val + m.val) :=
    ⟨pecsBandCutFin M u c_star ε_star, rfl, fun _ _ => rfl⟩
  have hVertC : ∀ w : Fin n_S, ∃ r : Fin R, ι_S w = C r 2 := by
    cases hC_fun
    exact hVert

  have hBic_def : ∀ (u_s : Fin n_S → ℝ) (s : ℝ),
      bic (u_s, s) =
        let z₀ := pbtcPushLinear ι_S u_s
        let γ : Fin R → ℝ := fun r => z₀ (C r 2)
        let tailSum : Fin R → ℝ := fun r => ∑ i ∈ Finset.univ.filter (fun i : Fin R => r < i), γ i
        (∑ r : Fin R, γ r • (Pi.single (C r 0) (1 : ℝ) : Fin Nv → ℝ)) +
        ∑ m : Fin 4, ∑ r : Fin R,
          (max (0 : ℝ) (min (γ r) (max 0 (min 1 (s - ((m.val : ℝ) - 2))) - tailSum r))) •
            ((Pi.single (C r ⟨m.val + 1, by omega⟩) (1 : ℝ) : Fin Nv → ℝ) -
             (Pi.single (C r ⟨m.val, by omega⟩) (1 : ℝ) : Fin Nv → ℝ)) := by
    cases hC_fun
    intro u_s s
    rfl

  
  
  
  have hC_inj : ∀ {r₁ r₂ : Fin R} {m₁ m₂ : Fin 5},
      C r₁ m₁ = C r₂ m₂ ↔ r₁ = r₂ ∧ m₁ = m₂ := by
    intro r₁ r₂ m₁ m₂
    constructor
    · intro h
      have hval : 5 * r₁.val + m₁.val = 5 * r₂.val + m₂.val := by
        rw [← hC_val r₁ m₁, ← hC_val r₂ m₂, h]
      have hm1 := m₁.isLt
      have hm2 := m₂.isLt
      exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    · rintro ⟨rfl, rfl⟩; rfl

  have hC2_inj : ∀ {r₁ r₂ : Fin R}, C r₁ 2 = C r₂ 2 ↔ r₁ = r₂ := by
    intro r₁ r₂
    simp [hC_inj]

  have hSingle_nn : ∀ {n₀ : ℕ} (v i : Fin n₀),
      (0 : ℝ) ≤ (Pi.single v (1 : ℝ) : Fin n₀ → ℝ) i := by
    intro n₀ v i
    by_cases h : i = v
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]

  have hSingle_sum : ∀ {n₀ : ℕ} (v : Fin n₀),
      ∑ i : Fin n₀, (Pi.single v (1 : ℝ) : Fin n₀ → ℝ) i = 1 := by
    intro n₀ v
    rw [Finset.sum_eq_single v]
    · simp
    · intro i _ hiv; simp [Pi.single_eq_of_ne hiv]
    · intro hv; exact absurd (Finset.mem_univ v) hv

  have hPush_single : ∀ w : Fin n_S,
      pbtcPushLinear ι_S (Pi.single w (1 : ℝ)) = Pi.single (ι_S w) (1 : ℝ) := by
    intro w
    dsimp only [pbtcPushLinear, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single w]
    · simp
    · intro i _ hiw; simp [Pi.single_eq_of_ne hiw]
    · intro hw; exact absurd (Finset.mem_univ w) hw

  have hPush_apply_ι : ∀ (u_s : Fin n_S → ℝ) (w : Fin n_S),
      (pbtcPushLinear ι_S u_s) (ι_S w) = u_s w := by
    intro u_s w
    dsimp only [pbtcPushLinear, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single w]
    · simp
    · intro i _ hiw
      have hne : ι_S w ≠ ι_S i := fun h => hiw (hInj_ι h.symm)
      simp [Pi.single_eq_of_ne hne]
    · intro hw; exact absurd (Finset.mem_univ w) hw

  
  
  
  have hCont_bic : Continuous bic := by
    have hEq : bic = fun q : (Fin n_S → ℝ) × ℝ =>
        let z₀ := pbtcPushLinear ι_S q.1
        let γ : Fin R → ℝ := fun r => z₀ (C r 2)
        let tailSum : Fin R → ℝ := fun r => ∑ i ∈ Finset.univ.filter (fun i : Fin R => r < i), γ i
        (∑ r : Fin R, γ r • (Pi.single (C r 0) (1 : ℝ) : Fin Nv → ℝ)) +
        ∑ m : Fin 4, ∑ r : Fin R,
          (max (0 : ℝ) (min (γ r) (max 0 (min 1 (q.2 - ((m.val : ℝ) - 2))) - tailSum r))) •
            ((Pi.single (C r ⟨m.val + 1, by omega⟩) (1 : ℝ) : Fin Nv → ℝ) -
             (Pi.single (C r ⟨m.val, by omega⟩) (1 : ℝ) : Fin Nv → ℝ)) := by
      funext ⟨u_s, s⟩
      exact hBic_def u_s s
    rw [hEq]
    dsimp only
    have hCont_z0 : Continuous (fun q : (Fin n_S → ℝ) × ℝ => pbtcPushLinear ι_S q.1) :=
      (pbtcPushLinear ι_S).continuous_of_finiteDimensional.comp continuous_fst
    have hCont_gamma : ∀ r : Fin R,
        Continuous (fun q : (Fin n_S → ℝ) × ℝ => (pbtcPushLinear ι_S q.1) (C r 2)) :=
      fun r => (continuous_apply (C r 2)).comp hCont_z0
    have hCont_tail : ∀ r : Fin R,
        Continuous (fun q : (Fin n_S → ℝ) × ℝ =>
          ∑ i ∈ Finset.univ.filter (fun i : Fin R => r < i),
            (pbtcPushLinear ι_S q.1) (C i 2)) :=
      fun r => continuous_finsetSum _ (fun i _ => hCont_gamma i)
    refine Continuous.add ?_ ?_
    · exact continuous_finsetSum _ (fun r _ => (hCont_gamma r).smul continuous_const)
    · refine continuous_finsetSum _ (fun m _ => continuous_finsetSum _ (fun r _ => ?_))
      have hCont_tm : Continuous (fun q : (Fin n_S → ℝ) × ℝ =>
          max (0 : ℝ) (min 1 (q.2 - ((m.val : ℝ) - 2)))) :=
        continuous_const.max (continuous_const.min (continuous_snd.sub continuous_const))
      exact (continuous_const.max ((hCont_gamma r).min (hCont_tm.sub (hCont_tail r)))).smul
        continuous_const

  
  
  
  have hMinDiff : ∀ {g a t : ℝ}, 0 ≤ g →
      max (0 : ℝ) (min g (t - a)) = min (a + g) t - min a t := by
    intro g a t hg
    rcases le_total t a with hta | hat
    · rw [min_eq_right (by linarith), max_eq_left (by linarith),
          min_eq_right (by linarith), min_eq_right hta, sub_self]
    · rcases le_total t (a + g) with htag | hagt
      · rw [min_eq_right (by linarith), max_eq_right (by linarith),
            min_eq_right htag, min_eq_left hat]
      · rw [min_eq_left (by linarith), max_eq_right hg,
            min_eq_left hagt, min_eq_left hat]
        ring

  have hEval_cut_single : ∀ (r : Fin R) (m : Fin 5),
      pecsLinEval u (π_sl (Pi.single (C r m) (1 : ℝ))) =
        c_star + ((m.val : ℝ) - 2) * ε_star := by
    cases hC_fun
    intro r m
    let v' : Fin (pecsBandNumVerts M u c_star ε_star) := pecsBandCutFin M u c_star ε_star r m
    have hπ_single : π_sl (Pi.single (pecsBandCutFin M u c_star ε_star r m) (1 : ℝ)) =
        pecsBandVertImg M u c_star ε_star v' := by
      change (Fintype.linearCombination ℝ (pecsBandVertImg M u c_star ε_star))
          (Pi.single v' (1 : ℝ)) = pecsBandVertImg M u c_star ε_star v'
      rw [Fintype.linearCombination_apply, Finset.sum_eq_single v']
      · simp
      · intro i _ hiv; simp [Pi.single_eq_of_ne hiv]
      · intro hv'; exact absurd (Finset.mem_univ v') hv'
    rw [hπ_single]
    dsimp only [pecsBandVertImg]
    have hr_lt : r.val < (pecsBandCrossEdges M u c_star ε_star).length := r.isLt
    have hm_lt : m.val < 5 := m.isLt
    have hv_lt : v'.val < 5 * (pecsBandCrossEdges M u c_star ε_star).length := by
      change 5 * r.val + m.val < 5 * (pecsBandCrossEdges M u c_star ε_star).length
      omega
    rw [dif_pos hv_lt]
    have hmod : v'.val % 5 = m.val := by
      change (5 * r.val + m.val) % 5 = m.val
      omega
    have hr_idx : v'.val / 5 < (pecsBandCrossEdges M u c_star ε_star).length := by omega
    let ab := (pecsBandCrossEdges M u c_star ε_star)[v'.val / 5]'hr_idx
    have hab_mem : ab ∈ pecsBandCrossEdges M u c_star ε_star := List.getElem_mem hr_idx
    have hab_prop :=
      @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hab_mem).2
    have hne : u ab.2 - u ab.1 ≠ 0 := by linarith [hab_prop.1, hab_prop.2.1]
    have hLin_comb : ∀ (a b : ℝ) (x y : Fin M.n),
        pecsLinEval u (a • (Pi.single x (1 : ℝ) : Fin M.n → ℝ) +
          b • (Pi.single y (1 : ℝ) : Fin M.n → ℝ)) = a * u x + b * u y := by
      intro a b x y
      have hLin_s : ∀ v : Fin M.n, pecsLinEval u (Pi.single v (1 : ℝ)) = u v := by
        intro v
        dsimp only [pecsLinEval]
        rw [Finset.sum_eq_single v]
        · simp
        · intro i _ hiv; simp [Pi.single_eq_of_ne hiv]
        · intro hv; exact absurd (Finset.mem_univ v) hv
      have h1 : pecsLinEval u (a • (Pi.single x (1 : ℝ) : Fin M.n → ℝ) +
          b • (Pi.single y (1 : ℝ) : Fin M.n → ℝ)) =
          a * pecsLinEval u (Pi.single x (1 : ℝ)) + b * pecsLinEval u (Pi.single y (1 : ℝ)) := by
        dsimp only [pecsLinEval]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [h1, hLin_s x, hLin_s y]
    change pecsLinEval u
      (((u ab.2 - (c_star + ((((v'.val % 5 : ℕ) : ℝ) - 2) * ε_star))) / (u ab.2 - u ab.1)) •
          (Pi.single ab.1 (1 : ℝ) : Fin M.n → ℝ) +
       (((c_star + ((((v'.val % 5 : ℕ) : ℝ) - 2) * ε_star)) - u ab.1) / (u ab.2 - u ab.1)) •
          (Pi.single ab.2 (1 : ℝ) : Fin M.n → ℝ)) =
      c_star + ((m.val : ℝ) - 2) * ε_star
    rw [hLin_comb, hmod]
    field_simp [hne]
    ring

  have hEval_bic : ∀ u_s : Fin n_S → ℝ, (∀ i : Fin n_S, 0 ≤ u_s i) → ∑ i : Fin n_S, u_s i = 1 →
      (bic (u_s, 0) = pbtcPushLinear ι_S u_s ∧
       ∀ s ∈ Set.Icc (-2 : ℝ) 2,
         pecsLinEval u (π_sl (bic (u_s, s))) = c_star + s * ε_star ∧
         (∀ r : Fin R, ∑ m : Fin 5, (bic (u_s, s)) (C r m) = (pbtcPushLinear ι_S u_s) (C r 2)) ∧
         ∑ r : Fin R, ∑ m : Fin 5, ((m.val : ℝ) - 2) * (bic (u_s, s)) (C r m) = s) := by
    intro u_s hu_nn hu_sum
    let z₀ : Fin Nv → ℝ := pbtcPushLinear ι_S u_s
    let γ : Fin R → ℝ := fun r => z₀ (C r 2)
    let tailSum : Fin R → ℝ := fun r => ∑ i ∈ Finset.univ.filter (fun i : Fin R => r < i), γ i
    have hγ_nn : ∀ r : Fin R, 0 ≤ γ r := by
      intro r
      dsimp only [γ, z₀, pbtcPushLinear, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_nonneg (fun i _ => mul_nonneg (hu_nn i) (hSingle_nn (ι_S i) (C r 2)))
    have hγ_sum : ∑ r : Fin R, γ r = 1 := by
      calc ∑ r : Fin R, γ r
          = ∑ r : Fin R, ∑ i : Fin n_S, u_s i * (Pi.single (ι_S i) (1 : ℝ) : Fin Nv → ℝ) (C r 2) := by
              refine Finset.sum_congr rfl (fun r _ => ?_)
              dsimp only [γ, z₀, pbtcPushLinear, LinearMap.coe_mk, AddHom.coe_mk]
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        _ = ∑ i : Fin n_S, ∑ r : Fin R, u_s i * (Pi.single (ι_S i) (1 : ℝ) : Fin Nv → ℝ) (C r 2) :=
              Finset.sum_comm
        _ = ∑ i : Fin n_S, u_s i * ∑ r : Fin R, (Pi.single (ι_S i) (1 : ℝ) : Fin Nv → ℝ) (C r 2) :=
              Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)
        _ = ∑ i : Fin n_S, u_s i * 1 := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              obtain ⟨r_i, hr_i⟩ := hVertC i
              rw [hr_i, Finset.sum_eq_single r_i]
              · simp
              · intro r _ hri
                have hne : C r 2 ≠ C r_i 2 := fun h => hri (hC2_inj.mp h)
                simp [Pi.single_eq_of_ne hne]
              · intro habs; exact absurd (Finset.mem_univ r_i) habs
        _ = 1 := by simp [hu_sum]
    let S : ℕ → ℝ := fun k => ∑ i ∈ Finset.univ.filter (fun i : Fin R => k ≤ i.val), γ i
    have hS0 : S 0 = 1 := by
      dsimp only [S]
      rw [Finset.filter_true_of_mem (fun i _ => Nat.zero_le i.val), hγ_sum]
    have hSR : S R = 0 := by
      dsimp only [S]
      rw [Finset.filter_false_of_mem (fun i _ => not_le_of_gt i.isLt), Finset.sum_empty]
    have hS_tail : ∀ r : Fin R, tailSum r = S (r.val + 1) := by
      intro r
      dsimp only [tailSum, S]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      omega
    have hS_step : ∀ r : Fin R, S r.val = tailSum r + γ r := by
      intro r
      rw [hS_tail r]
      dsimp only [S]
      have hfilt : Finset.univ.filter (fun i : Fin R => r.val ≤ i.val) =
          insert r (Finset.univ.filter (fun i : Fin R => r.val + 1 ≤ i.val)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnmem : r ∉ Finset.univ.filter (fun i : Fin R => r.val + 1 ≤ i.val) := by
        simp
      rw [hfilt, Finset.sum_insert hnmem, add_comm]
    have hTail_nn : ∀ r : Fin R, 0 ≤ tailSum r :=
      fun r => Finset.sum_nonneg (fun i _ => hγ_nn i)
    have hS_le1 : ∀ r : Fin R, tailSum r + γ r ≤ 1 := by
      intro r
      rw [← hS_step r, ← hγ_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i _ _ => hγ_nn i)
    have hTelescope : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        ∑ r : Fin R, max (0 : ℝ) (min (γ r) (t - tailSum r)) = t := by
      intro t ht0 ht1
      have hcongr : ∑ r : Fin R, max (0 : ℝ) (min (γ r) (t - tailSum r)) =
          ∑ r : Fin R, (min (S r.val) t - min (S (r.val + 1)) t) := by
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [hMinDiff (hγ_nn r), ← hS_step r, hS_tail r]
      rw [hcongr, Fin.sum_univ_eq_sum_range (fun k => min (S k) t - min (S (k + 1)) t) R,
          Finset.sum_range_sub' (fun k => min (S k) t) R, hS0, hSR,
          min_eq_right ht1, min_eq_left ht0, sub_zero]
    have hBic_lin : ∀ (s : ℝ) (L : (Fin Nv → ℝ) →ₗ[ℝ] ℝ),
        L (bic (u_s, s)) =
          ∑ r : Fin R, γ r * L (Pi.single (C r 0) (1 : ℝ)) +
          ∑ m : Fin 4, ∑ r : Fin R,
            max (0 : ℝ) (min (γ r) (max 0 (min 1 (s - ((m.val : ℝ) - 2))) - tailSum r)) *
              (L (Pi.single (C r ⟨m.val + 1, by omega⟩) (1 : ℝ)) -
               L (Pi.single (C r ⟨m.val, by omega⟩) (1 : ℝ))) := by
      intro s L
      rw [hBic_def u_s s]
      dsimp only
      simp only [map_add, map_sum, map_smul, map_sub, smul_eq_mul]
      rfl

    refine ⟨?_, ?_⟩
    · 
      rw [hBic_def u_s 0]
      dsimp only
      rw [Fin.sum_univ_four]
      have ht0 : max (0 : ℝ) (min 1 ((0 : ℝ) - (((0 : Fin 4).val : ℝ) - 2))) = 1 := by norm_num
      have ht1 : max (0 : ℝ) (min 1 ((0 : ℝ) - (((1 : Fin 4).val : ℝ) - 2))) = 1 := by norm_num
      have ht2 : max (0 : ℝ) (min 1 ((0 : ℝ) - (((2 : Fin 4).val : ℝ) - 2))) = 0 := by norm_num
      have ht3 : max (0 : ℝ) (min 1 ((0 : ℝ) - (((3 : Fin 4).val : ℝ) - 2))) = 0 := by norm_num
      rw [ht0, ht1, ht2, ht3]
      have hd1 : ∀ r : Fin R, max (0 : ℝ) (min (γ r) (1 - tailSum r)) = γ r := by
        intro r
        rw [min_eq_left (by linarith [hS_le1 r]), max_eq_right (hγ_nn r)]
      have hd0 : ∀ r : Fin R, max (0 : ℝ) (min (γ r) (0 - tailSum r)) = 0 := by
        intro r
        rw [min_eq_right (by linarith [hTail_nn r, hγ_nn r]),
            max_eq_left (by linarith [hTail_nn r])]
      have hsum_eq :
          (∑ r : Fin R, γ r • (Pi.single (C r 0) (1 : ℝ) : Fin Nv → ℝ)) +
          ((∑ r : Fin R, max (0 : ℝ) (min (γ r) (1 - tailSum r)) •
              ((Pi.single (C r 1) (1 : ℝ) : Fin Nv → ℝ) - Pi.single (C r 0) (1 : ℝ))) +
           (∑ r : Fin R, max (0 : ℝ) (min (γ r) (1 - tailSum r)) •
              ((Pi.single (C r 2) (1 : ℝ) : Fin Nv → ℝ) - Pi.single (C r 1) (1 : ℝ))) +
           (∑ r : Fin R, max (0 : ℝ) (min (γ r) (0 - tailSum r)) •
              ((Pi.single (C r 3) (1 : ℝ) : Fin Nv → ℝ) - Pi.single (C r 2) (1 : ℝ))) +
           (∑ r : Fin R, max (0 : ℝ) (min (γ r) (0 - tailSum r)) •
              ((Pi.single (C r 4) (1 : ℝ) : Fin Nv → ℝ) - Pi.single (C r 3) (1 : ℝ)))) =
          ∑ r : Fin R, γ r • (Pi.single (C r 2) (1 : ℝ) : Fin Nv → ℝ) := by
        simp only [hd1, hd0, zero_smul, Finset.sum_const_zero, add_zero]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        ext v
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      change ((∑ r : Fin R, γ r • (Pi.single (C r 0) (1 : ℝ) : Fin Nv → ℝ)) +
          ((∑ r : Fin R, max (0 : ℝ) (min (γ r) (1 - tailSum r)) •
              ((Pi.single (C r 1) (1 : ℝ) : Fin Nv → ℝ) - Pi.single (C r 0) (1 : ℝ))) +
           (∑ r : Fin R, max (0 : ℝ) (min (γ r) (1 - tailSum r)) •
              ((Pi.single (C r 2) (1 : ℝ) : Fin Nv → ℝ) - Pi.single (C r 1) (1 : ℝ))) +
           (∑ r : Fin R, max (0 : ℝ) (min (γ r) (0 - tailSum r)) •
              ((Pi.single (C r 3) (1 : ℝ) : Fin Nv → ℝ) - Pi.single (C r 2) (1 : ℝ))) +
           (∑ r : Fin R, max (0 : ℝ) (min (γ r) (0 - tailSum r)) •
              ((Pi.single (C r 4) (1 : ℝ) : Fin Nv → ℝ) - Pi.single (C r 3) (1 : ℝ))))) = z₀
      rw [hsum_eq]
      ext v
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hv : ∃ r₀ : Fin R, v = C r₀ 2
      · rcases hv with ⟨r₀, rfl⟩
        rw [Finset.sum_eq_single r₀]
        · simp [γ]
        · intro r _ hrr₀
          have hne : C r₀ 2 ≠ C r 2 := fun h => hrr₀ (hC2_inj.mp h.symm)
          simp [Pi.single_eq_of_ne hne]
        · intro habs; exact absurd (Finset.mem_univ r₀) habs
      · push_neg at hv
        have hlhs : ∑ r : Fin R, γ r * (Pi.single (C r 2) (1 : ℝ) : Fin Nv → ℝ) v = 0 :=
          Finset.sum_eq_zero (fun r _ => by simp [Pi.single_eq_of_ne (hv r)])
        have hrhs : z₀ v = 0 := by
          dsimp only [z₀, pbtcPushLinear, LinearMap.coe_mk, AddHom.coe_mk]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_eq_zero (fun i _ => ?_)
          obtain ⟨r_i, hr_i⟩ := hVertC i
          rw [hr_i]
          simp [Pi.single_eq_of_ne (hv r_i)]
        rw [hlhs, hrhs]
    · 
      intro s hs
      have htm_bounds : ∀ m : Fin 4,
          0 ≤ max (0 : ℝ) (min 1 (s - ((m.val : ℝ) - 2))) ∧
          max (0 : ℝ) (min 1 (s - ((m.val : ℝ) - 2))) ≤ 1 := by
        intro m
        refine ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      have hClamp4_sum :
          ∑ m : Fin 4, max (0 : ℝ) (min 1 (s - ((m.val : ℝ) - 2))) = s + 2 := by
        rw [Fin.sum_univ_four]
        simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 4).val = 3 from rfl, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
        rcases le_total s (-1) with hs1 | hs1
        · rw [min_eq_right (by linarith [hs.2]), max_eq_right (by linarith [hs.1]),
              min_eq_right (by linarith), max_eq_left (by linarith),
              min_eq_right (by linarith), max_eq_left (by linarith),
              min_eq_right (by linarith), max_eq_left (by linarith)]
          ring
        · rcases le_total s 0 with hs0 | hs0
          · rw [min_eq_left (by linarith), max_eq_right (by norm_num),
                min_eq_right (by linarith), max_eq_right (by linarith),
                min_eq_right (by linarith), max_eq_left (by linarith),
                min_eq_right (by linarith), max_eq_left (by linarith)]
            ring
          · rcases le_total s 1 with hsp1 | hsp1
            · rw [min_eq_left (by linarith), max_eq_right (by norm_num),
                  min_eq_left (by linarith), max_eq_right (by norm_num),
                  min_eq_right (by linarith), max_eq_right (by linarith),
                  min_eq_right (by linarith), max_eq_left (by linarith)]
              ring
            · rw [min_eq_left (by linarith), max_eq_right (by norm_num),
                  min_eq_left (by linarith), max_eq_right (by norm_num),
                  min_eq_left (by linarith), max_eq_right (by norm_num),
                  min_eq_right (by linarith [hs.2]), max_eq_right (by linarith)]
              ring
      have hDelta_tot :
          ∑ m : Fin 4, ∑ r : Fin R,
            max (0 : ℝ) (min (γ r) (max 0 (min 1 (s - ((m.val : ℝ) - 2))) - tailSum r)) =
          s + 2 := by
        calc ∑ m : Fin 4, ∑ r : Fin R,
              max (0 : ℝ) (min (γ r) (max 0 (min 1 (s - ((m.val : ℝ) - 2))) - tailSum r))
            = ∑ m : Fin 4, max (0 : ℝ) (min 1 (s - ((m.val : ℝ) - 2))) :=
              Finset.sum_congr rfl (fun m _ => hTelescope _ (htm_bounds m).1 (htm_bounds m).2)
          _ = s + 2 := hClamp4_sum

      refine ⟨?_, ?_, ?_⟩
      · 
        let L_ev : (Fin Nv → ℝ) →ₗ[ℝ] ℝ :=
          { toFun := fun z => pecsLinEval u (π_sl z)
            map_add' := fun x y => by
              dsimp only [pecsLinEval]
              rw [map_add]
              simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
            map_smul' := fun c x => by
              dsimp only [pecsLinEval]
              rw [map_smul]
              simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
              exact Finset.sum_congr rfl (fun i _ => by ring) }
        change L_ev (bic (u_s, s)) = c_star + s * ε_star
        rw [hBic_lin s L_ev]
        have hL0 : ∀ r : Fin R,
            L_ev (Pi.single (C r 0) (1 : ℝ)) = c_star - 2 * ε_star := by
          intro r
          have h := hEval_cut_single r 0
          change L_ev (Pi.single (C r 0) (1 : ℝ)) = c_star + (((0 : Fin 5).val : ℝ) - 2) * ε_star at h
          simp only [Fin.val_zero, Nat.cast_zero] at h
          linarith
        have hLdiff : ∀ (r : Fin R) (m : Fin 4),
            L_ev (Pi.single (C r ⟨m.val + 1, by omega⟩) (1 : ℝ)) -
              L_ev (Pi.single (C r ⟨m.val, by omega⟩) (1 : ℝ)) = ε_star := by
          intro r m
          have h1 := hEval_cut_single r ⟨m.val + 1, by omega⟩
          have h2 := hEval_cut_single r ⟨m.val, by omega⟩
          change L_ev _ = _ at h1 h2
          rw [h1, h2]
          simp only [Nat.cast_add, Nat.cast_one]
          ring
        simp only [hL0, hLdiff]
        rw [← Finset.sum_mul, hγ_sum]
        have hsum_eps :
            ∑ m : Fin 4, ∑ r : Fin R,
              max (0 : ℝ) (min (γ r) (max 0 (min 1 (s - ((m.val : ℝ) - 2))) - tailSum r)) *
                ε_star =
            (∑ m : Fin 4, ∑ r : Fin R,
              max (0 : ℝ) (min (γ r) (max 0 (min 1 (s - ((m.val : ℝ) - 2))) - tailSum r))) *
              ε_star := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl (fun m _ => (Finset.sum_mul _ _ _).symm)
        rw [hsum_eps, hDelta_tot]
        ring
      · 
        intro r₀
        let L_col : (Fin Nv → ℝ) →ₗ[ℝ] ℝ :=
          { toFun := fun z => ∑ m : Fin 5, z (C r₀ m)
            map_add' := fun x y => by simp [Finset.sum_add_distrib]
            map_smul' := fun c x => by simp [Finset.mul_sum] }
        have hLcol_single : ∀ (r : Fin R) (k : Fin 5),
            L_col (Pi.single (C r k) (1 : ℝ)) = if r = r₀ then 1 else 0 := by
          intro r k
          dsimp only [L_col, LinearMap.coe_mk, AddHom.coe_mk]
          by_cases hrr : r = r₀
          · subst hrr
            rw [if_pos rfl, Finset.sum_eq_single k]
            · simp
            · intro m _ hmk
              have hne : C r m ≠ C r k := fun h => hmk (hC_inj.mp h).2
              simp [Pi.single_eq_of_ne hne]
            · intro habs; exact absurd (Finset.mem_univ k) habs
          · rw [if_neg hrr]
            refine Finset.sum_eq_zero (fun m _ => ?_)
            have hne : C r₀ m ≠ C r k := fun h => hrr (hC_inj.mp h).1.symm
            simp [Pi.single_eq_of_ne hne]
        change L_col (bic (u_s, s)) = z₀ (C r₀ 2)
        rw [hBic_lin s L_col]
        simp only [hLcol_single, sub_self, mul_zero, Finset.sum_const_zero, add_zero]
        rw [Finset.sum_eq_single r₀]
        · simp [γ]
        · intro r _ hrr₀; simp [hrr₀]
        · intro habs; exact absurd (Finset.mem_univ r₀) habs
      · 
        let L_ht : (Fin Nv → ℝ) →ₗ[ℝ] ℝ :=
          { toFun := fun z => ∑ r : Fin R, ∑ m : Fin 5, ((m.val : ℝ) - 2) * z (C r m)
            map_add' := fun x y => by
              simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
            map_smul' := fun c x => by
              simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
              exact Finset.sum_congr rfl (fun r _ =>
                Finset.sum_congr rfl (fun m _ => by ring)) }
        have hLht_single : ∀ (r : Fin R) (k : Fin 5),
            L_ht (Pi.single (C r k) (1 : ℝ)) = (k.val : ℝ) - 2 := by
          intro r k
          dsimp only [L_ht, LinearMap.coe_mk, AddHom.coe_mk]
          rw [Finset.sum_eq_single r]
          · rw [Finset.sum_eq_single k]
            · simp
            · intro m _ hmk
              have hne : C r m ≠ C r k := fun h => hmk (hC_inj.mp h).2
              simp [Pi.single_eq_of_ne hne]
            · intro habs; exact absurd (Finset.mem_univ k) habs
          · intro r' _ hrr'
            refine Finset.sum_eq_zero (fun m _ => ?_)
            have hne : C r' m ≠ C r k := fun h => hrr' (hC_inj.mp h).1
            simp [Pi.single_eq_of_ne hne]
          · intro habs; exact absurd (Finset.mem_univ r) habs
        change L_ht (bic (u_s, s)) = s
        rw [hBic_lin s L_ht]
        simp only [hLht_single]
        have h0_val : (((0 : Fin 5).val : ℝ) - 2) = -2 := by norm_num
        have hdiff_one : ∀ m : Fin 4,
            ((((⟨m.val + 1, by omega⟩ : Fin 5).val : ℝ) - 2) -
             (((⟨m.val, by omega⟩ : Fin 5).val : ℝ) - 2)) = 1 := by
          intro m
          simp only [Nat.cast_add, Nat.cast_one]
          ring
        simp only [h0_val, hdiff_one, mul_one]
        rw [← Finset.sum_mul, hγ_sum, hDelta_tot]
        ring

  
  
  
  have hInner3 : ∀ p x : R3, inner ℝ p x = p 0 * x 0 + p 1 * x 1 + p 2 * x 2 := by
    intro p x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp
    ring

  have hPrismAll : ∀ f : Fin n_S × Fin n_S × Fin n_S, ∀ r₀ r₁ r₂ : Fin R,
      (pbtcTriFinset f).card = 3 →
      r₀ < r₁ → r₁ < r₂ →
      (pbtcTriFinset f).image ι_S = {C r₀ 2, C r₁ 2, C r₂ 2} →
      IsZHChartPAOn (pecsStdTriPrism3 (-2) 2) (fun x => bic (pecsStdTriEmbed n_S f x, x 2)) ∧
      ∀ m : Fin 4, ∀ posPar : Bool,
        bic '' (zhSimplexCarrier n_S (pbtcTriFinset f) ×ˢ
            Set.Icc ((m.val : ℝ) - 2) ((m.val : ℝ) - 1)) =
          ⋃ tp ∈ kstPrism3
            (C r₀ ⟨m.val, by omega⟩, C r₁ ⟨m.val, by omega⟩, C r₂ ⟨m.val, by omega⟩)
            (C r₀ ⟨m.val + 1, by omega⟩, C r₁ ⟨m.val + 1, by omega⟩, C r₂ ⟨m.val + 1, by omega⟩)
            posPar, zhSimplexCarrier Nv (zhTetFinset tp) := by
    intro f r₀ r₁ r₂ hf_card hr01 hr12 hImg
    have hr02 : r₀ < r₂ := lt_trans hr01 hr12
    have hne01 : r₀ ≠ r₁ := ne_of_lt hr01
    have hne12 : r₁ ≠ r₂ := ne_of_lt hr12
    have hne02 : r₀ ≠ r₂ := ne_of_lt hr02

    
    have hf_dist : f.1 ≠ f.2.1 ∧ f.1 ≠ f.2.2 ∧ f.2.1 ≠ f.2.2 := by
      rcases f with ⟨a, b, c⟩
      dsimp only [pbtcTriFinset] at hf_card ⊢
      refine ⟨?_, ?_, ?_⟩ <;> intro heq <;> subst heq
      · have hsub : ({a, c} : Finset (Fin n_S)) = {a, a, c} := by ext x; simp
        rw [← hsub] at hf_card
        have hle := Finset.card_insert_le a ({c} : Finset (Fin n_S))
        simp at hle; omega
      · have hsub : ({a, b} : Finset (Fin n_S)) = {a, b, a} := by ext x; simp; tauto
        rw [← hsub] at hf_card
        have hle := Finset.card_insert_le a ({b} : Finset (Fin n_S))
        simp at hle; omega
      · have hsub : ({a, b} : Finset (Fin n_S)) = {a, b, b} := by ext x; simp
        rw [← hsub] at hf_card
        have hle := Finset.card_insert_le a ({b} : Finset (Fin n_S))
        simp at hle; omega

    
    have hColCollapse : ∀ (g τ s : ℝ) (m : Fin 4) (e : Fin 5 → (Fin Nv → ℝ)),
        0 ≤ g → 0 ≤ τ → g + τ ≤ 1 →
        (m.val : ℝ) - 2 ≤ s → s ≤ (m.val : ℝ) - 1 →
        let d := max (0 : ℝ) (min g (s - ((m.val : ℝ) - 2) - τ))
        g • e 0 + ∑ k : Fin 4,
          max (0 : ℝ) (min g (max 0 (min 1 (s - ((k.val : ℝ) - 2))) - τ)) •
            (e ⟨k.val + 1, by omega⟩ - e ⟨k.val, by omega⟩) =
        (g - d) • e ⟨m.val, by omega⟩ + d • e ⟨m.val + 1, by omega⟩ := by
      intro g τ s m e hg hτ hgτ hs_lo hs_hi
      have h_at1 : max (0 : ℝ) (min g (1 - τ)) = g := by
        rw [min_eq_left (by linarith), max_eq_right hg]
      have h_at0 : max (0 : ℝ) (min g (0 - τ)) = 0 := by
        rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      have hm_clamp : max (0 : ℝ) (min 1 (s - ((m.val : ℝ) - 2))) = s - ((m.val : ℝ) - 2) := by
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      have h_lt : ∀ k : Fin 4, k.val < m.val →
          max (0 : ℝ) (min g (max 0 (min 1 (s - ((k.val : ℝ) - 2))) - τ)) = g := by
        intro k hk
        have hkm : (k.val : ℝ) + 1 ≤ (m.val : ℝ) := by exact_mod_cast hk
        have hc1 : max (0 : ℝ) (min 1 (s - ((k.val : ℝ) - 2))) = 1 := by
          rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
        rw [hc1, h_at1]
      have h_gt : ∀ k : Fin 4, m.val < k.val →
          max (0 : ℝ) (min g (max 0 (min 1 (s - ((k.val : ℝ) - 2))) - τ)) = 0 := by
        intro k hk
        have hmk : (m.val : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast hk
        have hc0 : max (0 : ℝ) (min 1 (s - ((k.val : ℝ) - 2))) = 0 := by
          rw [min_eq_right (by linarith), max_eq_left (by linarith)]
        rw [hc0, h_at0]
      dsimp only
      rw [Fin.sum_univ_four]
      have hf0 : ∀ h, (⟨0, h⟩ : Fin 5) = 0 := fun _ => rfl
      have hf1 : ∀ h, (⟨1, h⟩ : Fin 5) = 1 := fun _ => rfl
      have hf2 : ∀ h, (⟨2, h⟩ : Fin 5) = 2 := fun _ => rfl
      have hf3 : ∀ h, (⟨3, h⟩ : Fin 5) = 3 := fun _ => rfl
      have hf4 : ∀ h, (⟨4, h⟩ : Fin 5) = 4 := fun _ => rfl
      fin_cases m <;> dsimp only at hm_clamp h_lt h_gt ⊢
      · rw [h_gt 1 (by decide), h_gt 2 (by decide), h_gt 3 (by decide)]
        simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 4).val = 3 from rfl, hm_clamp, Nat.zero_add,
          show 1 + 1 = 2 from rfl, show 2 + 1 = 3 from rfl, show 3 + 1 = 4 from rfl,
          hf0, hf1, hf2, hf3, hf4]
        ext v; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zero_smul, Pi.zero_apply]; ring
      · rw [h_lt 0 (by decide), h_gt 2 (by decide), h_gt 3 (by decide)]
        simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 4).val = 3 from rfl, hm_clamp, Nat.zero_add,
          show 1 + 1 = 2 from rfl, show 2 + 1 = 3 from rfl, show 3 + 1 = 4 from rfl,
          hf0, hf1, hf2, hf3, hf4]
        ext v; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zero_smul, Pi.zero_apply]; ring
      · rw [h_lt 0 (by decide), h_lt 1 (by decide), h_gt 3 (by decide)]
        simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 4).val = 3 from rfl, hm_clamp, Nat.zero_add,
          show 1 + 1 = 2 from rfl, show 2 + 1 = 3 from rfl, show 3 + 1 = 4 from rfl,
          hf0, hf1, hf2, hf3, hf4]
        ext v; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zero_smul, Pi.zero_apply]; ring
      · rw [h_lt 0 (by decide), h_lt 1 (by decide), h_lt 2 (by decide)]
        simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 4).val = 3 from rfl, hm_clamp, Nat.zero_add,
          show 1 + 1 = 2 from rfl, show 2 + 1 = 3 from rfl, show 3 + 1 = 4 from rfl,
          hf0, hf1, hf2, hf3, hf4]
        ext v; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

    
    have hStair : ∀ (u_s : Fin n_S → ℝ) (m : Fin 4) (s : ℝ),
        (∀ i : Fin n_S, i ∉ pbtcTriFinset f → u_s i = 0) →
        let g₀ := (pbtcPushLinear ι_S u_s) (C r₀ 2)
        let g₁ := (pbtcPushLinear ι_S u_s) (C r₁ 2)
        let g₂ := (pbtcPushLinear ι_S u_s) (C r₂ 2)
        let km : ℝ := (m.val : ℝ) - 2
        let t : ℝ := s - km
        let B₀ := C r₀ ⟨m.val, by omega⟩
        let B₁ := C r₁ ⟨m.val, by omega⟩
        let B₂ := C r₂ ⟨m.val, by omega⟩
        let T₀ := C r₀ ⟨m.val + 1, by omega⟩
        let T₁ := C r₁ ⟨m.val + 1, by omega⟩
        let T₂ := C r₂ ⟨m.val + 1, by omega⟩
        0 ≤ g₀ → 0 ≤ g₁ → 0 ≤ g₂ → g₀ + g₁ + g₂ = 1 →
        km ≤ s → s ≤ (m.val : ℝ) - 1 →
        (t ≤ g₂ →
          bic (u_s, s) =
            g₀ • (Pi.single B₀ (1 : ℝ) : Fin Nv → ℝ) +
            g₁ • (Pi.single B₁ (1 : ℝ) : Fin Nv → ℝ) +
            (g₂ - t) • (Pi.single B₂ (1 : ℝ) : Fin Nv → ℝ) +
            t • (Pi.single T₂ (1 : ℝ) : Fin Nv → ℝ)) ∧
        (g₂ ≤ t → t ≤ g₁ + g₂ →
          bic (u_s, s) =
            g₀ • (Pi.single B₀ (1 : ℝ) : Fin Nv → ℝ) +
            (g₁ + g₂ - t) • (Pi.single B₁ (1 : ℝ) : Fin Nv → ℝ) +
            (t - g₂) • (Pi.single T₁ (1 : ℝ) : Fin Nv → ℝ) +
            g₂ • (Pi.single T₂ (1 : ℝ) : Fin Nv → ℝ)) ∧
        (g₁ + g₂ ≤ t →
          bic (u_s, s) =
            (1 - t) • (Pi.single B₀ (1 : ℝ) : Fin Nv → ℝ) +
            (t - g₁ - g₂) • (Pi.single T₀ (1 : ℝ) : Fin Nv → ℝ) +
            g₁ • (Pi.single T₁ (1 : ℝ) : Fin Nv → ℝ) +
            g₂ • (Pi.single T₂ (1 : ℝ) : Fin Nv → ℝ)) := by
      intro u_s m s hu_supp g₀ g₁ g₂ km t B₀ B₁ B₂ T₀ T₁ T₂ hg₀ hg₁ hg₂ hg_sum hs_lo hs_hi
      let z₀ : Fin Nv → ℝ := pbtcPushLinear ι_S u_s
      let S₃ : Finset (Fin R) := {r₀, r₁, r₂}
      have hγ_out : ∀ r : Fin R, r ∉ S₃ → z₀ (C r 2) = 0 := by
        intro r hr
        dsimp only [z₀, pbtcPushLinear, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero (fun i _ => ?_)
        by_cases hi : i ∈ pbtcTriFinset f
        · have hmem : ι_S i ∈ ({C r₀ 2, C r₁ 2, C r₂ 2} : Finset (Fin Nv)) := by
            rw [← hImg]; exact Finset.mem_image_of_mem ι_S hi
          have hne : C r 2 ≠ ι_S i := by
            intro heq
            rw [← heq] at hmem
            simp only [Finset.mem_insert, Finset.mem_singleton, hC2_inj] at hmem
            apply hr
            dsimp only [S₃]
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact hmem
          simp [Pi.single_eq_of_ne hne]
        · rw [hu_supp i hi, zero_mul]
      let tailSum : Fin R → ℝ := fun r => ∑ i ∈ Finset.univ.filter (fun i : Fin R => r < i), z₀ (C i 2)
      have hTail_sub : ∀ r : Fin R,
          tailSum r = ∑ i ∈ S₃.filter (fun i : Fin R => r < i), z₀ (C i 2) := by
        intro r
        symm
        refine Finset.sum_subset
          (Finset.filter_subset_filter _ (Finset.subset_univ S₃)) (fun i hi hni => ?_)
        have hlt : r < i := (Finset.mem_filter.mp hi).2
        have hni_S3 : i ∉ S₃ := fun his => hni (Finset.mem_filter.mpr ⟨his, hlt⟩)
        exact hγ_out i hni_S3
      have hTail2 : tailSum r₂ = 0 := by
        rw [hTail_sub r₂]
        have hemp : S₃.filter (fun i : Fin R => r₂ < i) = ∅ := by
          ext i
          simp only [S₃, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, h⟩
            · exact absurd h (not_lt_of_gt hr02)
            · exact absurd h (not_lt_of_gt hr12)
            · exact absurd h (lt_irrefl _)
          · intro h; exact False.elim (Finset.notMem_empty i h)
        rw [hemp, Finset.sum_empty]
      have hTail1 : tailSum r₁ = g₂ := by
        rw [hTail_sub r₁]
        have hfilt : S₃.filter (fun i : Fin R => r₁ < i) = {r₂} := by
          ext i
          simp only [S₃, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, h⟩
            · exact absurd h (not_lt_of_gt hr01)
            · exact absurd h (lt_irrefl _)
            · rfl
          · rintro rfl; exact ⟨Or.inr (Or.inr rfl), hr12⟩
        rw [hfilt, Finset.sum_singleton]
      have hTail0 : tailSum r₀ = g₁ + g₂ := by
        rw [hTail_sub r₀]
        have hfilt : S₃.filter (fun i : Fin R => r₀ < i) = {r₁, r₂} := by
          ext i
          simp only [S₃, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, h⟩
            · exact absurd h (lt_irrefl _)
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inl rfl), hr01⟩
            · exact ⟨Or.inr (Or.inr rfl), hr02⟩
        rw [hfilt, Finset.sum_pair hne12]

      let d₀ := max (0 : ℝ) (min g₀ (t - (g₁ + g₂)))
      let d₁ := max (0 : ℝ) (min g₁ (t - g₂))
      let d₂ := max (0 : ℝ) (min g₂ t)
      have hBic_3col : bic (u_s, s) =
          ((g₀ - d₀) • (Pi.single B₀ (1 : ℝ) : Fin Nv → ℝ) + d₀ • (Pi.single T₀ (1 : ℝ) : Fin Nv → ℝ)) +
          ((g₁ - d₁) • (Pi.single B₁ (1 : ℝ) : Fin Nv → ℝ) + d₁ • (Pi.single T₁ (1 : ℝ) : Fin Nv → ℝ)) +
          ((g₂ - d₂) • (Pi.single B₂ (1 : ℝ) : Fin Nv → ℝ) + d₂ • (Pi.single T₂ (1 : ℝ) : Fin Nv → ℝ)) := by
        rw [hBic_def u_s s]
        dsimp only
        rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 4))), ← Finset.sum_add_distrib]
        have hsub_S3 :
            ∑ r : Fin R,
              (z₀ (C r 2) • (Pi.single (C r 0) (1 : ℝ) : Fin Nv → ℝ) +
               ∑ k : Fin 4,
                 max (0 : ℝ) (min (z₀ (C r 2))
                   (max 0 (min 1 (s - ((k.val : ℝ) - 2))) - tailSum r)) •
                   ((Pi.single (C r ⟨k.val + 1, by omega⟩) (1 : ℝ) : Fin Nv → ℝ) -
                    (Pi.single (C r ⟨k.val, by omega⟩) (1 : ℝ) : Fin Nv → ℝ))) =
            ∑ r ∈ S₃,
              (z₀ (C r 2) • (Pi.single (C r 0) (1 : ℝ) : Fin Nv → ℝ) +
               ∑ k : Fin 4,
                 max (0 : ℝ) (min (z₀ (C r 2))
                   (max 0 (min 1 (s - ((k.val : ℝ) - 2))) - tailSum r)) •
                   ((Pi.single (C r ⟨k.val + 1, by omega⟩) (1 : ℝ) : Fin Nv → ℝ) -
                    (Pi.single (C r ⟨k.val, by omega⟩) (1 : ℝ) : Fin Nv → ℝ))) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ S₃) (fun r _ hr => ?_)
          rw [hγ_out r hr, zero_smul, zero_add]
          refine Finset.sum_eq_zero (fun k _ => ?_)
          rw [max_eq_left (min_le_left 0 _), zero_smul]
        rw [hsub_S3]
        have hn0 : r₀ ∉ ({r₁, r₂} : Finset (Fin R)) := by simp [hne01, hne02]
        have hn1 : r₁ ∉ ({r₂} : Finset (Fin R)) := by simp [hne12]
        dsimp only [S₃]
        rw [Finset.sum_insert hn0, Finset.sum_insert hn1, Finset.sum_singleton]
        change (g₀ • _ + ∑ k : Fin 4, max 0 (min g₀ (_ - tailSum r₀)) • _) +
          ((g₁ • _ + ∑ k : Fin 4, max 0 (min g₁ (_ - tailSum r₁)) • _) +
           (g₂ • _ + ∑ k : Fin 4, max 0 (min g₂ (_ - tailSum r₂)) • _)) = _
        rw [hTail0, hTail1, hTail2]
        have hc0 := hColCollapse g₀ (g₁ + g₂) s m (fun k => Pi.single (C r₀ k) (1 : ℝ))
          hg₀ (by linarith) (by linarith) hs_lo hs_hi
        have hc1 := hColCollapse g₁ g₂ s m (fun k => Pi.single (C r₁ k) (1 : ℝ))
          hg₁ hg₂ (by linarith) hs_lo hs_hi
        have hc2 := hColCollapse g₂ 0 s m (fun k => Pi.single (C r₂ k) (1 : ℝ))
          hg₂ (by norm_num) (by linarith) hs_lo hs_hi
        dsimp only at hc0 hc1 hc2
        rw [hc0, hc1, hc2]
        have hd2_eq : max (0 : ℝ) (min g₂ (s - ((m.val : ℝ) - 2) - 0)) = d₂ := by
          dsimp only [d₂, t, km]
          rw [sub_zero]
        rw [hd2_eq]
        dsimp only [d₀, d₁, t, km, B₀, B₁, B₂, T₀, T₁, T₂]
        abel

      have ht0 : 0 ≤ t := by dsimp [t, km]; linarith
      have ht1 : t ≤ 1 := by dsimp [t, km]; linarith
      refine ⟨?_, ?_, ?_⟩
      · intro h_c0
        rw [hBic_3col]
        have hd₂ : d₂ = t := by
          dsimp [d₂]; rw [min_eq_right h_c0, max_eq_right ht0]
        have hd₁ : d₁ = 0 := by
          dsimp [d₁]; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
        have hd₀ : d₀ = 0 := by
          dsimp [d₀]; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
        rw [hd₀, hd₁, hd₂]
        ext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      · intro h_c1a h_c1b
        rw [hBic_3col]
        have hd₂ : d₂ = g₂ := by
          dsimp [d₂]; rw [min_eq_left h_c1a, max_eq_right hg₂]
        have hd₁ : d₁ = t - g₂ := by
          dsimp [d₁]; rw [min_eq_right (by linarith), max_eq_right (by linarith)]
        have hd₀ : d₀ = 0 := by
          dsimp [d₀]; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
        rw [hd₀, hd₁, hd₂]
        ext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      · intro h_c2
        rw [hBic_3col]
        have hd₂ : d₂ = g₂ := by
          dsimp [d₂]; rw [min_eq_left (by linarith), max_eq_right hg₂]
        have hd₁ : d₁ = g₁ := by
          dsimp [d₁]; rw [min_eq_left (by linarith), max_eq_right hg₁]
        have hd₀ : d₀ = t - (g₁ + g₂) := by
          dsimp [d₀]; rw [min_eq_right (by linarith), max_eq_right (by linarith)]
        rw [hd₀, hd₁, hd₂, show g₀ - (t - (g₁ + g₂)) = 1 - t by linarith]
        ext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

    
    have hTriSimp_g : ∀ u_s ∈ zhSimplexCarrier n_S (pbtcTriFinset f),
        let g₀ := (pbtcPushLinear ι_S u_s) (C r₀ 2)
        let g₁ := (pbtcPushLinear ι_S u_s) (C r₁ 2)
        let g₂ := (pbtcPushLinear ι_S u_s) (C r₂ 2)
        0 ≤ g₀ ∧ 0 ≤ g₁ ∧ 0 ≤ g₂ ∧ g₀ + g₁ + g₂ = 1 := by
      intro u_s hu_s g₀ g₁ g₂
      have hg_nn : ∀ r : Fin R, 0 ≤ (pbtcPushLinear ι_S u_s) (C r 2) := by
        intro r
        dsimp only [pbtcPushLinear, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_nonneg (fun i _ => mul_nonneg (hu_s.1 i) (hSingle_nn _ _))
      refine ⟨hg_nn r₀, hg_nn r₁, hg_nn r₂, ?_⟩
      have hn0 : C r₀ 2 ∉ ({C r₁ 2, C r₂ 2} : Finset (Fin Nv)) := by
        simp [hC2_inj, hne01, hne02]
      have hn1 : C r₁ 2 ∉ ({C r₂ 2} : Finset (Fin Nv)) := by
        simp [hC2_inj, hne12]
      have hsum_img :
          ∑ v ∈ ({C r₀ 2, C r₁ 2, C r₂ 2} : Finset (Fin Nv)), (pbtcPushLinear ι_S u_s) v =
          g₀ + g₁ + g₂ := by
        rw [Finset.sum_insert hn0, Finset.sum_insert hn1, Finset.sum_singleton]
        dsimp only [g₀, g₁, g₂]
        ring
      rw [← hsum_img, ← hImg, Finset.sum_image (fun _ _ _ _ h => hInj_ι h)]
      calc ∑ w ∈ pbtcTriFinset f, (pbtcPushLinear ι_S u_s) (ι_S w)
          = ∑ w ∈ pbtcTriFinset f, u_s w :=
            Finset.sum_congr rfl (fun w _ => hPush_apply_ι u_s w)
        _ = ∑ w : Fin n_S, u_s w :=
            Finset.sum_subset (Finset.subset_univ _) (fun w _ hw => hu_s.2.2 w hw)
        _ = 1 := hu_s.2.1

    
    have hConv4_mem : ∀ (a b c d : Fin Nv) (α β γ δ : ℝ),
        0 ≤ α → 0 ≤ β → 0 ≤ γ → 0 ≤ δ → α + β + γ + δ = 1 →
        α • (Pi.single a (1 : ℝ) : Fin Nv → ℝ) + β • (Pi.single b (1 : ℝ) : Fin Nv → ℝ) +
          γ • (Pi.single c (1 : ℝ) : Fin Nv → ℝ) + δ • (Pi.single d (1 : ℝ) : Fin Nv → ℝ) ∈
          zhSimplexCarrier Nv {a, b, c, d} := by
      intro a b c d α β γ δ hα hβ hγ hδ hsum
      refine ⟨?_, ?_, ?_⟩
      · intro i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have := hSingle_nn a i; have := hSingle_nn b i
        have := hSingle_nn c i; have := hSingle_nn d i
        positivity
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hSingle_sum, mul_one]
        exact hsum
      · intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rcases hi with ⟨hia, hib, hic, hid⟩
        simp [Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hib,
              Pi.single_eq_of_ne hic, Pi.single_eq_of_ne hid]

    
    have hEmbed_supp : ∀ (x : R3) (i : Fin n_S),
        i ∉ pbtcTriFinset f → pecsStdTriEmbed n_S f x i = 0 := by
      intro x i hi
      dsimp only [pbtcTriFinset] at hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rcases hi with ⟨hi1, hi2, hi3⟩
      dsimp only [pecsStdTriEmbed]
      simp [Pi.single_eq_of_ne hi1, Pi.single_eq_of_ne hi2, Pi.single_eq_of_ne hi3]

    have hEmbed_simp : ∀ x : R3, 0 ≤ x 0 → 0 ≤ x 1 → x 0 + x 1 ≤ 1 →
        pecsStdTriEmbed n_S f x ∈ zhSimplexCarrier n_S (pbtcTriFinset f) := by
      intro x hx0 hx1 hx01
      refine ⟨?_, ?_, hEmbed_supp x⟩
      · intro i
        dsimp only [pecsStdTriEmbed]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have h10 : 0 ≤ 1 - x 0 - x 1 := by linarith
        have := hSingle_nn f.1 i; have := hSingle_nn f.2.1 i; have := hSingle_nn f.2.2 i
        positivity
      · dsimp only [pecsStdTriEmbed]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hSingle_sum, mul_one]
        ring

    
    
    
    have hChartPA : IsZHChartPAOn (pecsStdTriPrism3 (-2) 2)
        (fun x => bic (pecsStdTriEmbed n_S f x, x 2)) := by
      let ψ : R3 → (Fin Nv → ℝ) := fun x => bic (pecsStdTriEmbed n_S f x, x 2)
      have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
        fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
      have hCont_emb : Continuous (pecsStdTriEmbed n_S f) := by
        unfold pecsStdTriEmbed
        exact ((((continuous_const.sub (hCont_coord 0)).sub (hCont_coord 1)).smul continuous_const).add
          ((hCont_coord 0).smul continuous_const)).add
          ((hCont_coord 1).smul continuous_const)
      have hCont_ψ : Continuous ψ :=
        hCont_bic.comp (hCont_emb.prodMk (hCont_coord 2))

      
      let vtx2 : Fin 3 → Fin Nv := ![C r₀ 2, C r₁ 2, C r₂ 2]
      let δ₀ : Fin 3 → ℝ := fun j => (Pi.single (ι_S f.1) (1 : ℝ) : Fin Nv → ℝ) (vtx2 j)
      let δ₁ : Fin 3 → ℝ := fun j => (Pi.single (ι_S f.2.1) (1 : ℝ) : Fin Nv → ℝ) (vtx2 j)
      let δ₂ : Fin 3 → ℝ := fun j => (Pi.single (ι_S f.2.2) (1 : ℝ) : Fin Nv → ℝ) (vtx2 j)
      let n_vec : Fin 3 → R3 :=
        fun j => BraidClosure.mkR3 (δ₁ j - δ₀ j) (δ₂ j - δ₀ j) 0
      let b_val : Fin 3 → ℝ := fun j => δ₀ j

      have hg_affine : ∀ (j : Fin 3) (x : R3),
          (pbtcPushLinear ι_S (pecsStdTriEmbed n_S f x)) (vtx2 j) =
            inner ℝ (n_vec j) x + b_val j := by
        intro j x
        have hpush : pbtcPushLinear ι_S (pecsStdTriEmbed n_S f x) =
            (1 - x 0 - x 1) • (Pi.single (ι_S f.1) (1 : ℝ) : Fin Nv → ℝ) +
            x 0 • (Pi.single (ι_S f.2.1) (1 : ℝ) : Fin Nv → ℝ) +
            x 1 • (Pi.single (ι_S f.2.2) (1 : ℝ) : Fin Nv → ℝ) := by
          dsimp only [pecsStdTriEmbed]
          simp only [map_add, map_smul, hPush_single]
        rw [hpush, hInner3]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, n_vec, b_val, δ₀, δ₁, δ₂,
          BraidClosure.mkR3]
        norm_num
        ring

      have hδ_sum1 : ∀ j : Fin 3, δ₀ j + δ₁ j + δ₂ j = 1 := by
        intro j
        have hvj_mem : vtx2 j ∈ (pbtcTriFinset f).image ι_S := by
          rw [hImg]
          fin_cases j <;> simp [vtx2]
        rcases Finset.mem_image.mp hvj_mem with ⟨w_j, hw_j, hι_wj⟩
        have hn_f1 : f.1 ∉ ({f.2.1, f.2.2} : Finset (Fin n_S)) := by
          simp [hf_dist.1, hf_dist.2.1]
        have hn_f2 : f.2.1 ∉ ({f.2.2} : Finset (Fin n_S)) := by
          simp [hf_dist.2.2]
        have hsum_f : ∑ w ∈ pbtcTriFinset f, (Pi.single (ι_S w) (1 : ℝ) : Fin Nv → ℝ) (vtx2 j) =
            δ₀ j + δ₁ j + δ₂ j := by
          dsimp only [pbtcTriFinset]
          rw [Finset.sum_insert hn_f1, Finset.sum_insert hn_f2, Finset.sum_singleton]
          dsimp only [δ₀, δ₁, δ₂]
          ring
        rw [← hsum_f, Finset.sum_eq_single w_j]
        · rw [hι_wj]; simp
        · intro w _ hne
          have hne_ι : vtx2 j ≠ ι_S w := by
            rw [← hι_wj]
            exact fun h => hne (hInj_ι h.symm)
          simp [Pi.single_eq_of_ne hne_ι]
        · intro habs; exact absurd hw_j habs

      have hg_bary : ∀ (j : Fin 3) (z : ℝ),
          inner ℝ (n_vec j) (BraidClosure.mkR3 (1 / 3) (1 / 3) z) + b_val j = 1 / 3 := by
        intro j z
        rw [hInner3]
        simp only [n_vec, b_val, BraidClosure.mkR3]
        norm_num
        linarith [hδ_sum1 j]

      let n₀ := n_vec 0; let n₁ := n_vec 1; let n₂ := n_vec 2
      let b₀ := b_val 0; let b₁ := b_val 1; let b₂ := b_val 2
      let e₀ : R3 := BraidClosure.mkR3 1 0 0
      let e₁ : R3 := BraidClosure.mkR3 0 1 0
      let e₂ : R3 := BraidClosure.mkR3 0 0 1

      have he₀ : ∀ x : R3, inner ℝ e₀ x = x 0 := by
        intro x; rw [hInner3]; simp [e₀, BraidClosure.mkR3]
      have he₁ : ∀ x : R3, inner ℝ e₁ x = x 1 := by
        intro x; rw [hInner3]; simp [e₁, BraidClosure.mkR3]
      have he₂ : ∀ x : R3, inner ℝ e₂ x = x 2 := by
        intro x; rw [hInner3]; simp [e₂, BraidClosure.mkR3]
      have hn_e₂ : ∀ j : Fin 3, inner ℝ (n_vec j) e₂ = 0 := by
        intro j; rw [real_inner_comm, he₂]; simp [n_vec, BraidClosure.mkR3]
      have he₂_e₂ : inner ℝ e₂ e₂ = 1 := by
        rw [he₂]; simp [e₂, BraidClosure.mkR3]
      have hnorm_e₂ : ‖e₂‖ = 1 := by
        have hsq : ‖e₂‖ ^ 2 = ∑ i : Fin 3, ‖e₂.ofLp i‖ ^ 2 :=
          PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) e₂
        rw [Fin.sum_univ_three] at hsq
        have h0' : ‖e₂.ofLp 0‖ ^ 2 = 0 := by simp [e₂, BraidClosure.mkR3]
        have h1' : ‖e₂.ofLp 1‖ ^ 2 = 0 := by simp [e₂, BraidClosure.mkR3]
        have h2' : ‖e₂.ofLp 2‖ ^ 2 = 1 := by simp [e₂, BraidClosure.mkR3]
        rw [h0', h1', h2'] at hsq
        nlinarith [norm_nonneg e₂]

      let baseH : PolyCell3 := [(-e₀, 0), (-e₁, 0), (e₀ + e₁, 1)]
      let cellOf : Fin 4 → Fin 3 → PolyCell3 := fun m c =>
        let km : ℝ := (m.val : ℝ) - 2
        if c.val = 0 then
          baseH ++ [(-e₂, -km), (e₂ - n₂, km + b₂)]
        else if c.val = 1 then
          baseH ++ [(n₂ - e₂, -km - b₂), (e₂ - n₁ - n₂, km + b₁ + b₂)]
        else
          baseH ++ [(n₁ + n₂ - e₂, -km - b₁ - b₂), (e₂, km + 1)]
      let cells : List PolyCell3 :=
        List.ofFn (fun idx : Fin 12 => cellOf ⟨idx.val / 3, by omega⟩ ⟨idx.val % 3, by omega⟩)
      have hCell_mem_cases : ∀ H ∈ cells, ∃ (m : Fin 4) (c : Fin 3), H = cellOf m c := by
        intro H hH
        rcases List.mem_ofFn.mp hH with ⟨idx, rfl⟩
        exact ⟨⟨idx.val / 3, by omega⟩, ⟨idx.val % 3, by omega⟩, rfl⟩

      
      have hStrict_sub_int : ∀ H : PolyCell3,
          {x : R3 | ∀ p ∈ H, inner ℝ p.1 x < p.2} ⊆ interior (polyCellSet H) := by
        intro H
        have hOpen : IsOpen {x : R3 | ∀ p ∈ H, inner ℝ p.1 x < p.2} := by
          induction H with
          | nil =>
              have hEq : {x : R3 | ∀ p ∈ ([] : PolyCell3), inner ℝ p.1 x < p.2} = Set.univ := by
                ext x; simp
              rw [hEq]; exact isOpen_univ
          | cons p ps ih =>
              have hEq : {x : R3 | ∀ q ∈ p :: ps, inner ℝ q.1 x < q.2} =
                  {x : R3 | inner ℝ p.1 x < p.2} ∩
                  {x : R3 | ∀ q ∈ ps, inner ℝ q.1 x < q.2} := by
                ext x; simp
              rw [hEq]
              exact (isOpen_lt (continuous_const.inner continuous_id) continuous_const).inter ih
        exact interior_maximal (fun x hx p hp => le_of_lt (hx p hp)) hOpen

      
      have hVertPerturb : ∀ {H : PolyCell3} {x : R3} (p : R3 × ℝ),
          x ∈ interior (polyCellSet H) →
          p ∈ H →
          (inner ℝ p.1 e₂ = 1 ∨ inner ℝ p.1 e₂ = -1) →
          inner ℝ p.1 x < p.2 := by
        intro H x p hx hp hpe₂
        obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
        let σ : ℝ := inner ℝ p.1 e₂ * (δ / 2)
        let y : R3 := x + σ • e₂
        have hσ_abs : |σ| = δ / 2 := by
          dsimp only [σ]
          rcases hpe₂ with h1 | hm1
          · rw [h1, one_mul, abs_of_pos (by linarith : 0 < δ / 2)]
          · rw [hm1, neg_one_mul, abs_neg, abs_of_pos (by linarith : 0 < δ / 2)]
        have hy_ball : y ∈ Metric.ball x δ := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub : y - x = σ • e₂ := by dsimp only [y]; abel
          rw [hsub, norm_smul, Real.norm_eq_abs, hσ_abs, hnorm_e₂, mul_one]
          linarith
        have hy_le : inner ℝ p.1 y ≤ p.2 := hball hy_ball p hp
        have hy_in : inner ℝ p.1 y = inner ℝ p.1 x + δ / 2 := by
          dsimp only [y, σ]
          rw [inner_add_right, inner_smul_right]
          rcases hpe₂ with h1 | hm1
          · rw [h1]; ring
          · rw [hm1]; ring
        linarith

      
      have hBaseH_iff : ∀ x : R3,
          (∀ p ∈ baseH, inner ℝ p.1 x ≤ p.2) ↔ (0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1) := by
        intro x
        simp only [baseH, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
          inner_neg_left, inner_add_left, he₀, he₁]
        constructor
        · rintro ⟨h0, h1, h2⟩; exact ⟨by linarith, by linarith, h2⟩
        · rintro ⟨h0, h1, h2⟩; exact ⟨by linarith, by linarith, h2⟩

      have hg_base_props : ∀ x : R3, 0 ≤ x 0 → 0 ≤ x 1 → x 0 + x 1 ≤ 1 →
          0 ≤ inner ℝ n₀ x + b₀ ∧
          0 ≤ inner ℝ n₁ x + b₁ ∧
          0 ≤ inner ℝ n₂ x + b₂ ∧
          (inner ℝ n₀ x + b₀) + (inner ℝ n₁ x + b₁) + (inner ℝ n₂ x + b₂) = 1 := by
        intro x hx0 hx1 hx01
        have h := hTriSimp_g (pecsStdTriEmbed n_S f x) (hEmbed_simp x hx0 hx1 hx01)
        dsimp only at h
        have h0 := hg_affine 0 x
        have h1 := hg_affine 1 x
        have h2 := hg_affine 2 x
        dsimp only [vtx2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0 h1 h2
        have h2' : (pbtcPushLinear ι_S (pecsStdTriEmbed n_S f x)) (C r₂ 2) =
            inner ℝ n₂ x + b₂ := hg_affine 2 x
        rw [h0, h1, h2'] at h
        exact h

      
      have hCellInt_bounds : ∀ (m : Fin 4) (c : Fin 3) (x : R3),
          x ∈ interior (polyCellSet (cellOf m c)) →
          let km : ℝ := (m.val : ℝ) - 2
          let t : ℝ := x 2 - km
          let g₁ : ℝ := inner ℝ n₁ x + b₁
          let g₂ : ℝ := inner ℝ n₂ x + b₂
          0 ≤ g₁ ∧ 0 ≤ g₂ ∧ g₁ + g₂ ≤ 1 ∧ km < x 2 ∧ x 2 < km + 1 ∧
          (c.val = 0 → t < g₂) ∧
          (c.val = 1 → g₂ < t ∧ t < g₁ + g₂) ∧
          (c.val = 2 → g₁ + g₂ < t) := by
        intro m c x hx
        have hx_cell : x ∈ polyCellSet (cellOf m c) := interior_subset hx
        have hx_base : 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 := by
          rw [← hBaseH_iff x]
          intro p hp
          apply hx_cell p
          fin_cases c <;> simp [cellOf, hp]
        obtain ⟨hg0, hg1, hg2, hgsum⟩ := hg_base_props x hx_base.1 hx_base.2.1 hx_base.2.2
        have hg12_le1 : (inner ℝ n₁ x + b₁) + (inner ℝ n₂ x + b₂) ≤ 1 := by linarith
        fin_cases c
        · 
          dsimp only
          have hp1 : (-e₂, -((m.val : ℝ) - 2)) ∈ cellOf m 0 := by simp [cellOf]
          have hp2 : (e₂ - n₂, ((m.val : ℝ) - 2) + b₂) ∈ cellOf m 0 := by simp [cellOf]
          have hs1 : inner ℝ (-e₂) x < -((m.val : ℝ) - 2) :=
            hVertPerturb _ hx hp1 (Or.inr (by rw [inner_neg_left, he₂_e₂]))
          have hs2 : inner ℝ (e₂ - n₂) x < ((m.val : ℝ) - 2) + b₂ :=
            hVertPerturb _ hx hp2 (Or.inl (by
              rw [inner_sub_left, he₂_e₂, hn_e₂ 2, sub_zero]))
          rw [inner_neg_left, he₂] at hs1
          rw [inner_sub_left, he₂] at hs2
          refine ⟨hg1, hg2, hg12_le1, by linarith, by linarith, ?_, ?_, ?_⟩
          · intro _; linarith
          · intro h; omega
          · intro h; omega
        · 
          dsimp only
          have hp1 : (n₂ - e₂, -((m.val : ℝ) - 2) - b₂) ∈ cellOf m 1 := by simp [cellOf]
          have hp2 : (e₂ - n₁ - n₂, ((m.val : ℝ) - 2) + b₁ + b₂) ∈ cellOf m 1 := by simp [cellOf]
          have hs1 : inner ℝ (n₂ - e₂) x < -((m.val : ℝ) - 2) - b₂ :=
            hVertPerturb _ hx hp1 (Or.inr (by
              rw [inner_sub_left, hn_e₂ 2, he₂_e₂, zero_sub]))
          have hs2 : inner ℝ (e₂ - n₁ - n₂) x < ((m.val : ℝ) - 2) + b₁ + b₂ :=
            hVertPerturb _ hx hp2 (Or.inl (by
              rw [inner_sub_left, inner_sub_left, he₂_e₂, hn_e₂ 1, hn_e₂ 2]; ring))
          rw [inner_sub_left, he₂] at hs1
          rw [inner_sub_left, inner_sub_left, he₂] at hs2
          refine ⟨hg1, hg2, hg12_le1, by linarith, by linarith, ?_, ?_, ?_⟩
          · intro h; omega
          · intro _; exact ⟨by linarith, by linarith⟩
          · intro h; omega
        · 
          dsimp only
          have hp1 : (n₁ + n₂ - e₂, -((m.val : ℝ) - 2) - b₁ - b₂) ∈ cellOf m 2 := by simp [cellOf]
          have hp2 : (e₂, ((m.val : ℝ) - 2) + 1) ∈ cellOf m 2 := by simp [cellOf]
          have hs1 : inner ℝ (n₁ + n₂ - e₂) x < -((m.val : ℝ) - 2) - b₁ - b₂ :=
            hVertPerturb _ hx hp1 (Or.inr (by
              rw [inner_sub_left, inner_add_left, hn_e₂ 1, hn_e₂ 2, he₂_e₂]; ring))
          have hs2 : inner ℝ e₂ x < ((m.val : ℝ) - 2) + 1 :=
            hVertPerturb _ hx hp2 (Or.inl he₂_e₂)
          rw [inner_sub_left, inner_add_left, he₂] at hs1
          rw [he₂] at hs2
          refine ⟨hg1, hg2, hg12_le1, by linarith, by linarith, ?_, ?_, ?_⟩
          · intro h; omega
          · intro h; omega
          · intro _; linarith

      
      have hPart : IsPolyCellPartition (pecsStdTriPrism3 (-2) 2) cells := by
        refine ⟨?_, ?_, ?_⟩
        · 
          intro H hH
          rcases hCell_mem_cases H hH with ⟨m, c, rfl⟩
          let km : ℝ := (m.val : ℝ) - 2
          let τ : ℝ := if c.val = 0 then 1 / 6 else if c.val = 1 then 1 / 2 else 5 / 6
          let xw : R3 := BraidClosure.mkR3 (1 / 3) (1 / 3) (km + τ)
          refine ⟨xw, hStrict_sub_int _ ?_⟩
          have hxw0 : xw 0 = 1 / 3 := by simp [xw, BraidClosure.mkR3]
          have hxw1 : xw 1 = 1 / 3 := by simp [xw, BraidClosure.mkR3]
          have hxw2 : xw 2 = km + τ := by simp [xw, BraidClosure.mkR3]
          have hbase_lt : ∀ p ∈ baseH, inner ℝ p.1 xw < p.2 := by
            intro p hp
            simp only [baseH, List.mem_cons, List.mem_nil_iff, or_false] at hp
            rcases hp with rfl | rfl | rfl
            · rw [inner_neg_left, he₀, hxw0]; norm_num
            · rw [inner_neg_left, he₁, hxw1]; norm_num
            · rw [inner_add_left, he₀, he₁, hxw0, hxw1]; norm_num
          have hn1_xw : inner ℝ n₁ xw + b₁ = 1 / 3 := hg_bary 1 (km + τ)
          have hn2_xw : inner ℝ n₂ xw + b₂ = 1 / 3 := hg_bary 2 (km + τ)
          fin_cases c
          · intro p hp
            change p ∈ baseH ++ [(-e₂, -km), (e₂ - n₂, km + b₂)] at hp
            simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hp
            have hτ : τ = 1 / 6 := rfl
            rcases hp with hp_b | (rfl | rfl)
            · exact hbase_lt p hp_b
            · rw [inner_neg_left, he₂, hxw2, hτ]; linarith
            · rw [inner_sub_left, he₂, hxw2, hτ]; linarith [hn2_xw]
          · intro p hp
            change p ∈ baseH ++ [(n₂ - e₂, -km - b₂), (e₂ - n₁ - n₂, km + b₁ + b₂)] at hp
            simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hp
            have hτ : τ = 1 / 2 := rfl
            rcases hp with hp_b | (rfl | rfl)
            · exact hbase_lt p hp_b
            · rw [inner_sub_left, he₂, hxw2, hτ]; linarith [hn2_xw]
            · rw [inner_sub_left, inner_sub_left, he₂, hxw2, hτ]; linarith [hn1_xw, hn2_xw]
          · intro p hp
            change p ∈ baseH ++ [(n₁ + n₂ - e₂, -km - b₁ - b₂), (e₂, km + 1)] at hp
            simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hp
            have hτ : τ = 5 / 6 := rfl
            rcases hp with hp_b | (rfl | rfl)
            · exact hbase_lt p hp_b
            · rw [inner_sub_left, inner_add_left, he₂, hxw2, hτ]; linarith [hn1_xw, hn2_xw]
            · rw [he₂, hxw2, hτ]; linarith

        · 
          intro i j hij
          rw [Set.disjoint_left]
          intro x hxi hxj
          obtain ⟨m₁, c₁, hm₁_val, hc₁_val, hcell_i⟩ :
              ∃ (m₁ : Fin 4) (c₁ : Fin 3),
                m₁.val = i.val / 3 ∧ c₁.val = i.val % 3 ∧ cells[i] = cellOf m₁ c₁ := by
            have hi_lt : i.val < 12 := by simpa [cells] using i.isLt
            refine ⟨⟨i.val / 3, by omega⟩, ⟨i.val % 3, by omega⟩, rfl, rfl, ?_⟩
            rw [Fin.getElem_fin]
            dsimp only [cells]
            rw [List.getElem_ofFn]
          obtain ⟨m₂, c₂, hm₂_val, hc₂_val, hcell_j⟩ :
              ∃ (m₂ : Fin 4) (c₂ : Fin 3),
                m₂.val = j.val / 3 ∧ c₂.val = j.val % 3 ∧ cells[j] = cellOf m₂ c₂ := by
            have hj_lt : j.val < 12 := by simpa [cells] using j.isLt
            refine ⟨⟨j.val / 3, by omega⟩, ⟨j.val % 3, by omega⟩, rfl, rfl, ?_⟩
            rw [Fin.getElem_fin]
            dsimp only [cells]
            rw [List.getElem_ofFn]
          rw [hcell_i] at hxi
          rw [hcell_j] at hxj
          have hbi := hCellInt_bounds m₁ c₁ x hxi
          have hbj := hCellInt_bounds m₂ c₂ x hxj
          dsimp only at hbi hbj
          by_cases hm : m₁ = m₂
          · have hc_ne : c₁ ≠ c₂ := by
              intro hc
              have hm_eq : i.val / 3 = j.val / 3 := by
                rw [← hm₁_val, ← hm₂_val, hm]
              have hc_eq : i.val % 3 = j.val % 3 := by
                rw [← hc₁_val, ← hc₂_val, hc]
              exact hij (Fin.ext (by omega))
            subst hm
            fin_cases c₁ <;> fin_cases c₂
            · exact hc_ne rfl
            · linarith [hbi.2.2.2.2.2.1 rfl, (hbj.2.2.2.2.2.2.1 rfl).1]
            · linarith [hbi.2.2.2.2.2.1 rfl, hbj.2.2.2.2.2.2.2 rfl, hbi.1]
            · linarith [(hbi.2.2.2.2.2.2.1 rfl).1, hbj.2.2.2.2.2.1 rfl]
            · exact hc_ne rfl
            · linarith [(hbi.2.2.2.2.2.2.1 rfl).2, hbj.2.2.2.2.2.2.2 rfl]
            · linarith [hbi.2.2.2.2.2.2.2 rfl, hbj.2.2.2.2.2.1 rfl, hbi.1]
            · linarith [hbi.2.2.2.2.2.2.2 rfl, (hbj.2.2.2.2.2.2.1 rfl).2]
            · exact hc_ne rfl
          · rcases lt_or_gt_of_ne (fun h => hm (Fin.ext h)) with hlt | hgt
            · have hm12 : (m₁.val : ℝ) + 1 ≤ (m₂.val : ℝ) := by exact_mod_cast hlt
              linarith [hbi.2.2.2.2.1, hbj.2.2.2.1]
            · have hm21 : (m₂.val : ℝ) + 1 ≤ (m₁.val : ℝ) := by exact_mod_cast hgt
              linarith [hbj.2.2.2.2.1, hbi.2.2.2.1]

        · 
          have hCell_mem : ∀ (m : Fin 4) (c : Fin 3), cellOf m c ∈ cells := by
            intro m c
            rw [List.mem_ofFn]
            refine ⟨⟨3 * m.val + c.val, by omega⟩, ?_⟩
            have hd : (3 * m.val + c.val) / 3 = m.val := by omega
            have hr : (3 * m.val + c.val) % 3 = c.val := by omega
            dsimp only
            congr 1 <;> exact Fin.ext (by assumption)
          ext x
          constructor
          · intro hx
            rcases hx with ⟨hx0, hx1, hx01, hx2_lo, hx2_hi⟩
            obtain ⟨hg0, hg1, hg2, hgsum⟩ := hg_base_props x hx0 hx1 hx01
            have hbase : ∀ p ∈ baseH, inner ℝ p.1 x ≤ p.2 := (hBaseH_iff x).mpr ⟨hx0, hx1, hx01⟩
            have hex_m : ∃ m : Fin 4, (m.val : ℝ) - 2 ≤ x 2 ∧ x 2 ≤ (m.val : ℝ) - 1 := by
              rcases le_total (x 2) (-1) with h1 | h1
              · exact ⟨0, by norm_num; linarith, by norm_num; linarith⟩
              · rcases le_total (x 2) 0 with h2 | h2
                · exact ⟨1, by norm_num; linarith, by norm_num; linarith⟩
                · rcases le_total (x 2) 1 with h3 | h3
                  · exact ⟨2, by norm_num; linarith, by norm_num; linarith⟩
                  · exact ⟨3, by norm_num; linarith, by norm_num; linarith⟩
            obtain ⟨m, hm_lo, hm_hi⟩ := hex_m
            let km : ℝ := (m.val : ℝ) - 2
            let t : ℝ := x 2 - km
            rcases le_total t (inner ℝ n₂ x + b₂) with hc0 | hc0
            · refine ⟨cellOf m 0, hCell_mem m 0, ?_⟩
              intro p hp
              change p ∈ baseH ++ [(-e₂, -km), (e₂ - n₂, km + b₂)] at hp
              simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hp
              rcases hp with hpb | (rfl | rfl)
              · exact hbase p hpb
              · rw [inner_neg_left, he₂]; linarith
              · rw [inner_sub_left, he₂]; dsimp [t, km] at hc0; linarith
            · rcases le_total t ((inner ℝ n₁ x + b₁) + (inner ℝ n₂ x + b₂)) with hc1 | hc1
              · refine ⟨cellOf m 1, hCell_mem m 1, ?_⟩
                intro p hp
                change p ∈ baseH ++ [(n₂ - e₂, -km - b₂), (e₂ - n₁ - n₂, km + b₁ + b₂)] at hp
                simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hp
                rcases hp with hpb | (rfl | rfl)
                · exact hbase p hpb
                · rw [inner_sub_left, he₂]; dsimp [t, km] at hc0; linarith
                · rw [inner_sub_left, inner_sub_left, he₂]; dsimp [t, km] at hc1; linarith
              · refine ⟨cellOf m 2, hCell_mem m 2, ?_⟩
                intro p hp
                change p ∈ baseH ++ [(n₁ + n₂ - e₂, -km - b₁ - b₂), (e₂, km + 1)] at hp
                simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hp
                rcases hp with hpb | (rfl | rfl)
                · exact hbase p hpb
                · rw [inner_sub_left, inner_add_left, he₂]; dsimp [t, km] at hc1; linarith
                · rw [he₂]; dsimp [km]; linarith
          · rintro ⟨H, hH, hxH⟩
            rcases hCell_mem_cases H hH with ⟨m, c, rfl⟩
            have hx_base : 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 := by
              rw [← hBaseH_iff x]
              intro p hp
              apply hxH p
              fin_cases c <;> simp [cellOf, hp]
            obtain ⟨hg0, hg1, hg2, hgsum⟩ := hg_base_props x hx_base.1 hx_base.2.1 hx_base.2.2
            have hm_lo_glob : (-2 : ℝ) ≤ (m.val : ℝ) - 2 := by
              have : (0 : ℝ) ≤ (m.val : ℝ) := Nat.cast_nonneg _
              linarith
            have hm_hi_glob : (m.val : ℝ) - 1 ≤ 2 := by
              have : (m.val : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ m.isLt
              linarith
            have hkm_bounds : (m.val : ℝ) - 2 ≤ x 2 ∧ x 2 ≤ (m.val : ℝ) - 1 := by
              let km : ℝ := (m.val : ℝ) - 2
              fin_cases c
              · have hp1 : inner ℝ (-e₂) x ≤ -km := hxH (-e₂, -km) (by simp [cellOf, km])
                have hp2 : inner ℝ (e₂ - n₂) x ≤ km + b₂ := hxH (e₂ - n₂, km + b₂) (by simp [cellOf, km])
                rw [inner_neg_left, he₂] at hp1
                rw [inner_sub_left, he₂] at hp2
                exact ⟨by dsimp [km] at hp1; linarith, by dsimp [km] at hp2; linarith⟩
              · have hp1 : inner ℝ (n₂ - e₂) x ≤ -km - b₂ :=
                  hxH (n₂ - e₂, -km - b₂) (by simp [cellOf, km])
                have hp2 : inner ℝ (e₂ - n₁ - n₂) x ≤ km + b₁ + b₂ :=
                  hxH (e₂ - n₁ - n₂, km + b₁ + b₂) (by simp [cellOf, km])
                rw [inner_sub_left, he₂] at hp1
                rw [inner_sub_left, inner_sub_left, he₂] at hp2
                exact ⟨by dsimp [km] at hp1; linarith, by dsimp [km] at hp2; linarith⟩
              · have hp1 : inner ℝ (n₁ + n₂ - e₂) x ≤ -km - b₁ - b₂ :=
                  hxH (n₁ + n₂ - e₂, -km - b₁ - b₂) (by simp [cellOf, km])
                have hp2 : inner ℝ e₂ x ≤ km + 1 := hxH (e₂, km + 1) (by simp [cellOf, km])
                rw [inner_sub_left, inner_add_left, he₂] at hp1
                rw [he₂] at hp2
                exact ⟨by dsimp [km] at hp1; linarith, by dsimp [km] at hp2; linarith⟩
            exact ⟨hx_base.1, hx_base.2.1, hx_base.2.2,
              by linarith [hkm_bounds.1], by linarith [hkm_bounds.2]⟩

      
      let mkAff4 : R3 → ℝ → Fin Nv → R3 → ℝ → Fin Nv →
          R3 → ℝ → Fin Nv → R3 → ℝ → Fin Nv → (R3 →ᵃ[ℝ] (Fin Nv → ℝ)) :=
        fun w₀ d₀ v₀ w₁ d₁ v₁ w₂ d₂ v₂ w₃ d₃ v₃ =>
          { toFun := fun x =>
              (inner ℝ w₀ x + d₀) • (Pi.single v₀ (1 : ℝ) : Fin Nv → ℝ) +
              (inner ℝ w₁ x + d₁) • (Pi.single v₁ (1 : ℝ) : Fin Nv → ℝ) +
              (inner ℝ w₂ x + d₂) • (Pi.single v₂ (1 : ℝ) : Fin Nv → ℝ) +
              (inner ℝ w₃ x + d₃) • (Pi.single v₃ (1 : ℝ) : Fin Nv → ℝ)
            linear :=
              { toFun := fun u =>
                  (inner ℝ w₀ u) • (Pi.single v₀ (1 : ℝ) : Fin Nv → ℝ) +
                  (inner ℝ w₁ u) • (Pi.single v₁ (1 : ℝ) : Fin Nv → ℝ) +
                  (inner ℝ w₂ u) • (Pi.single v₂ (1 : ℝ) : Fin Nv → ℝ) +
                  (inner ℝ w₃ u) • (Pi.single v₃ (1 : ℝ) : Fin Nv → ℝ)
                map_add' := fun u₁ u₂ => by
                  simp only [inner_add_right, add_smul]; abel
                map_smul' := fun c u => by
                  simp only [inner_smul_right, RingHom.id_apply, mul_smul, smul_add] }
            map_vadd' := fun p u => by
              ext j
              simp only [vadd_eq_add, inner_add_right, LinearMap.coe_mk, AddHom.coe_mk,
                Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              ring }

      refine ⟨hCont_ψ.continuousOn, cells, hPart, ?_⟩
      intro H hH
      rcases hCell_mem_cases H hH with ⟨m, c, rfl⟩
      let km : ℝ := (m.val : ℝ) - 2
      let B₀ := C r₀ ⟨m.val, by omega⟩
      let B₁ := C r₁ ⟨m.val, by omega⟩
      let B₂ := C r₂ ⟨m.val, by omega⟩
      let T₀ := C r₀ ⟨m.val + 1, by omega⟩
      let T₁ := C r₁ ⟨m.val + 1, by omega⟩
      let T₂ := C r₂ ⟨m.val + 1, by omega⟩
      fin_cases c
      · refine ⟨mkAff4 n₀ b₀ B₀ n₁ b₁ B₁ (n₂ - e₂) (b₂ + km) B₂ e₂ (-km) T₂, ?_⟩
        intro x hx
        have hx_base : 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 :=
          (hBaseH_iff x).mp (fun p hp => hx p (by simp [cellOf, hp]))
        have hp1 : inner ℝ (-e₂) x ≤ -km := hx (-e₂, -km) (by simp [cellOf, km])
        have hp2 : inner ℝ (e₂ - n₂) x ≤ km + b₂ := hx (e₂ - n₂, km + b₂) (by simp [cellOf, km])
        rw [inner_neg_left, he₂] at hp1
        rw [inner_sub_left, he₂] at hp2
        obtain ⟨hg0, hg1, hg2, hgsum⟩ := hg_base_props x hx_base.1 hx_base.2.1 hx_base.2.2
        have hst := hStair (pecsStdTriEmbed n_S f x) m (x 2) (hEmbed_supp x)
        dsimp only at hst
        have h0 : (pbtcPushLinear ι_S (pecsStdTriEmbed n_S f x)) (C r₀ 2) = inner ℝ n₀ x + b₀ :=
          hg_affine 0 x
        have h1 : (pbtcPushLinear ι_S (pecsStdTriEmbed n_S f x)) (C r₁ 2) = inner ℝ n₁ x + b₁ :=
          hg_affine 1 x
        have h2 : (pbtcPushLinear ι_S (pecsStdTriEmbed n_S f x)) (C r₂ 2) = inner ℝ n₂ x + b₂ :=
          hg_affine 2 x
        rw [h0, h1, h2] at hst
        have heq := (hst hg0 hg1 hg2 hgsum (by dsimp [km] at hp1 ⊢; linarith)
          (by dsimp [km] at hp2 ⊢; linarith)).1 (by dsimp [km] at hp2 ⊢; linarith)
        dsimp only [ψ]
        rw [heq]
        change _ =
          ((inner ℝ n₀ x + b₀) • (Pi.single B₀ (1 : ℝ) : Fin Nv → ℝ) +
           (inner ℝ n₁ x + b₁) • (Pi.single B₁ (1 : ℝ) : Fin Nv → ℝ) +
           (inner ℝ (n₂ - e₂) x + (b₂ + km)) • (Pi.single B₂ (1 : ℝ) : Fin Nv → ℝ) +
           (inner ℝ e₂ x + (-km)) • (Pi.single T₂ (1 : ℝ) : Fin Nv → ℝ))
        dsimp only [B₀, B₁, B₂, T₂, km]
        ext v
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, inner_sub_left, he₂]
        ring
      · refine ⟨mkAff4 n₀ b₀ B₀ (n₁ + n₂ - e₂) (b₁ + b₂ + km) B₁
            (e₂ - n₂) (-km - b₂) T₁ n₂ b₂ T₂, ?_⟩
        intro x hx
        have hx_base : 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 :=
          (hBaseH_iff x).mp (fun p hp => hx p (by simp [cellOf, hp]))
        have hp1 : inner ℝ (n₂ - e₂) x ≤ -km - b₂ := hx (n₂ - e₂, -km - b₂) (by simp [cellOf, km])
        have hp2 : inner ℝ (e₂ - n₁ - n₂) x ≤ km + b₁ + b₂ :=
          hx (e₂ - n₁ - n₂, km + b₁ + b₂) (by simp [cellOf, km])
        rw [inner_sub_left, he₂] at hp1
        rw [inner_sub_left, inner_sub_left, he₂] at hp2
        obtain ⟨hg0, hg1, hg2, hgsum⟩ := hg_base_props x hx_base.1 hx_base.2.1 hx_base.2.2
        have hst := hStair (pecsStdTriEmbed n_S f x) m (x 2) (hEmbed_supp x)
        dsimp only at hst
        have h0 : (pbtcPushLinear ι_S (pecsStdTriEmbed n_S f x)) (C r₀ 2) = inner ℝ n₀ x + b₀ :=
          hg_affine 0 x
        have h1 : (pbtcPushLinear ι_S (pecsStdTriEmbed n_S f x)) (C r₁ 2) = inner ℝ n₁ x + b₁ :=
          hg_affine 1 x
        have h2 : (pbtcPushLinear ι_S (pecsStdTriEmbed n_S f x)) (C r₂ 2) = inner ℝ n₂ x + b₂ :=
          hg_affine 2 x
        rw [h0, h1, h2] at hst
        have heq := (hst hg0 hg1 hg2 hgsum (by dsimp [km] at hp1 ⊢; linarith)
          (by dsimp [km] at hp2 ⊢; linarith)).2.1
          (by dsimp [km] at hp1 ⊢; linarith) (by dsimp [km] at hp2 ⊢; linarith)
        dsimp only [ψ]
        rw [heq]
        change _ =
          ((inner ℝ n₀ x + b₀) • (Pi.single B₀ (1 : ℝ) : Fin Nv → ℝ) +
           (inner ℝ (n₁ + n₂ - e₂) x + (b₁ + b₂ + km)) • (Pi.single B₁ (1 : ℝ) : Fin Nv → ℝ) +
           (inner ℝ (e₂ - n₂) x + (-km - b₂)) • (Pi.single T₁ (1 : ℝ) : Fin Nv → ℝ) +
           (inner ℝ n₂ x + b₂) • (Pi.single T₂ (1 : ℝ) : Fin Nv → ℝ))
        dsimp only [B₀, B₁, T₁, T₂, km]
        ext v
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, inner_sub_left, inner_add_left, he₂]
        ring
      · refine ⟨mkAff4 (-e₂) (1 + km) B₀ (e₂ - n₁ - n₂) (-km - b₁ - b₂) T₀
            n₁ b₁ T₁ n₂ b₂ T₂, ?_⟩
        intro x hx
        have hx_base : 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 :=
          (hBaseH_iff x).mp (fun p hp => hx p (by simp [cellOf, hp]))
        have hp1 : inner ℝ (n₁ + n₂ - e₂) x ≤ -km - b₁ - b₂ :=
          hx (n₁ + n₂ - e₂, -km - b₁ - b₂) (by simp [cellOf, km])
        have hp2 : inner ℝ e₂ x ≤ km + 1 := hx (e₂, km + 1) (by simp [cellOf, km])
        rw [inner_sub_left, inner_add_left, he₂] at hp1
        rw [he₂] at hp2
        obtain ⟨hg0, hg1, hg2, hgsum⟩ := hg_base_props x hx_base.1 hx_base.2.1 hx_base.2.2
        have hst := hStair (pecsStdTriEmbed n_S f x) m (x 2) (hEmbed_supp x)
        dsimp only at hst
        have h0 : (pbtcPushLinear ι_S (pecsStdTriEmbed n_S f x)) (C r₀ 2) = inner ℝ n₀ x + b₀ :=
          hg_affine 0 x
        have h1 : (pbtcPushLinear ι_S (pecsStdTriEmbed n_S f x)) (C r₁ 2) = inner ℝ n₁ x + b₁ :=
          hg_affine 1 x
        have h2 : (pbtcPushLinear ι_S (pecsStdTriEmbed n_S f x)) (C r₂ 2) = inner ℝ n₂ x + b₂ :=
          hg_affine 2 x
        rw [h0, h1, h2] at hst
        have heq := (hst hg0 hg1 hg2 hgsum (by dsimp [km] at hp1 ⊢; linarith)
          (by dsimp [km] at hp2 ⊢; linarith)).2.2 (by dsimp [km] at hp1 ⊢; linarith)
        dsimp only [ψ]
        rw [heq]
        change _ =
          ((inner ℝ (-e₂) x + (1 + km)) • (Pi.single B₀ (1 : ℝ) : Fin Nv → ℝ) +
           (inner ℝ (e₂ - n₁ - n₂) x + (-km - b₁ - b₂)) • (Pi.single T₀ (1 : ℝ) : Fin Nv → ℝ) +
           (inner ℝ n₁ x + b₁) • (Pi.single T₁ (1 : ℝ) : Fin Nv → ℝ) +
           (inner ℝ n₂ x + b₂) • (Pi.single T₂ (1 : ℝ) : Fin Nv → ℝ))
        dsimp only [B₀, T₀, T₁, T₂, km]
        ext v
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, inner_sub_left, inner_neg_left, he₂]
        ring

    
    
    
    have hOrientTetFinset : ∀ (tet : Fin Nv × Fin Nv × Fin Nv × Fin Nv) (b : Bool),
        zhTetFinset (kstOrientFix tet b) = zhTetFinset tet := by
      intro tet b
      cases b <;> { ext v; simp [kstOrientFix, zhTetFinset]; try tauto }

    have hPrismBij : ∀ m : Fin 4, ∀ posPar : Bool,
        bic '' (zhSimplexCarrier n_S (pbtcTriFinset f) ×ˢ
            Set.Icc ((m.val : ℝ) - 2) ((m.val : ℝ) - 1)) =
          ⋃ tp ∈ kstPrism3
            (C r₀ ⟨m.val, by omega⟩, C r₁ ⟨m.val, by omega⟩, C r₂ ⟨m.val, by omega⟩)
            (C r₀ ⟨m.val + 1, by omega⟩, C r₁ ⟨m.val + 1, by omega⟩, C r₂ ⟨m.val + 1, by omega⟩)
            posPar, zhSimplexCarrier Nv (zhTetFinset tp) := by
      intro m posPar
      let B₀ := C r₀ ⟨m.val, by omega⟩
      let B₁ := C r₁ ⟨m.val, by omega⟩
      let B₂ := C r₂ ⟨m.val, by omega⟩
      let T₀ := C r₀ ⟨m.val + 1, by omega⟩
      let T₁ := C r₁ ⟨m.val + 1, by omega⟩
      let T₂ := C r₂ ⟨m.val + 1, by omega⟩
      let km : ℝ := (m.val : ℝ) - 2
      ext z
      constructor
      · 
        rintro ⟨⟨u_s, s⟩, ⟨hu_s, hs⟩, rfl⟩
        obtain ⟨hg0, hg1, hg2, hgsum⟩ := hTriSimp_g u_s hu_s
        have hst := hStair u_s m s hu_s.2.2 hg0 hg1 hg2 hgsum hs.1 hs.2
        let t : ℝ := s - km
        have ht0 : 0 ≤ t := by dsimp [t, km]; linarith [hs.1]
        have ht1 : t ≤ 1 := by dsimp [t, km]; linarith [hs.2]
        rcases le_total t ((pbtcPushLinear ι_S u_s) (C r₂ 2)) with hc0 | hc0
        · rw [Set.mem_iUnion₂]
          refine ⟨kstOrientFix (B₀, B₁, B₂, T₂) posPar, by simp [kstPrism3, B₀, B₁, B₂, T₂], ?_⟩
          rw [hOrientTetFinset, hst.1 hc0]
          exact hConv4_mem B₀ B₁ B₂ T₂ _ _ _ _ hg0 hg1 (by linarith) ht0 (by linarith)
        · rcases le_total t ((pbtcPushLinear ι_S u_s) (C r₁ 2) +
              (pbtcPushLinear ι_S u_s) (C r₂ 2)) with hc1 | hc1
          · rw [Set.mem_iUnion₂]
            refine ⟨kstOrientFix (B₀, B₁, T₂, T₁) posPar, by simp [kstPrism3, B₀, B₁, T₁, T₂], ?_⟩
            rw [hOrientTetFinset, hst.2.1 hc0 hc1]
            have hset_eq : ({B₀, B₁, T₂, T₁} : Finset (Fin Nv)) = {B₀, B₁, T₁, T₂} := by
              ext v; simp; tauto
            dsimp only [zhTetFinset]
            rw [hset_eq]
            exact hConv4_mem B₀ B₁ T₁ T₂ _ _ _ _ hg0 (by linarith) (by linarith) hg2 (by linarith)
          · rw [Set.mem_iUnion₂]
            refine ⟨kstOrientFix (B₀, T₀, T₁, T₂) posPar, by simp [kstPrism3, B₀, T₀, T₁, T₂], ?_⟩
            rw [hOrientTetFinset, hst.2.2 hc1]
            exact hConv4_mem B₀ T₀ T₁ T₂ _ _ _ _ (by linarith) (by linarith) hg1 hg2 (by linarith)
      · 
        intro hz
        rw [Set.mem_iUnion₂] at hz
        rcases hz with ⟨tp, htp_mem, hz_tp⟩
        have hw0_ex : C r₀ 2 ∈ (pbtcTriFinset f).image ι_S := by rw [hImg]; simp
        have hw1_ex : C r₁ 2 ∈ (pbtcTriFinset f).image ι_S := by rw [hImg]; simp
        have hw2_ex : C r₂ 2 ∈ (pbtcTriFinset f).image ι_S := by rw [hImg]; simp
        rcases Finset.mem_image.mp hw0_ex with ⟨w₀, hw₀_f, hι_w0⟩
        rcases Finset.mem_image.mp hw1_ex with ⟨w₁, hw₁_f, hι_w1⟩
        rcases Finset.mem_image.mp hw2_ex with ⟨w₂, hw₂_f, hι_w2⟩
        let S₆ : Finset (Fin Nv) := {B₀, B₁, B₂, T₀, T₁, T₂}
        have htp_cases : zhTetFinset tp = {B₀, B₁, B₂, T₂} ∨
            zhTetFinset tp = {B₀, B₁, T₂, T₁} ∨
            zhTetFinset tp = {B₀, T₀, T₁, T₂} := by
          simp only [kstPrism3, List.mem_cons, List.mem_nil_iff, or_false] at htp_mem
          rcases htp_mem with rfl | rfl | rfl
          · left; rw [hOrientTetFinset]; rfl
          · right; left; rw [hOrientTetFinset]; rfl
          · right; right; rw [hOrientTetFinset]; rfl
        have htp_sub_S6 : zhTetFinset tp ⊆ S₆ := by
          intro v hv
          rcases htp_cases with h | h | h <;> rw [h] at hv <;> {
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            simp only [S₆, Finset.mem_insert, Finset.mem_singleton]
            tauto
          }
        have hm_ne : (⟨m.val, by omega⟩ : Fin 5) ≠ ⟨m.val + 1, by omega⟩ := by
          intro h
          have hval : m.val = m.val + 1 := congrArg Fin.val h
          omega
        have hnB0 : B₀ ∉ ({B₁, B₂, T₀, T₁, T₂} : Finset (Fin Nv)) := by
          simp [B₀, B₁, B₂, T₀, T₁, T₂, hC_inj, hne01, hne02, hm_ne]
        have hnB1 : B₁ ∉ ({B₂, T₀, T₁, T₂} : Finset (Fin Nv)) := by
          simp [B₁, B₂, T₀, T₁, T₂, hC_inj, hne12, hne01.symm, hm_ne]
        have hnB2 : B₂ ∉ ({T₀, T₁, T₂} : Finset (Fin Nv)) := by
          simp [B₂, T₀, T₁, T₂, hC_inj, hm_ne]
        have hnT0 : T₀ ∉ ({T₁, T₂} : Finset (Fin Nv)) := by
          simp [T₀, T₁, T₂, hC_inj, hne01, hne02]
        have hnT1 : T₁ ∉ ({T₂} : Finset (Fin Nv)) := by
          simp [T₁, T₂, hC_inj, hne12]
        have hz_sum6 : z B₀ + z B₁ + z B₂ + z T₀ + z T₁ + z T₂ = 1 := by
          have h1 : ∑ v ∈ S₆, z v = ∑ v : Fin Nv, z v :=
            Finset.sum_subset (Finset.subset_univ S₆)
              (fun v _ hv => hz_tp.2.2 v (fun hvt => hv (htp_sub_S6 hvt)))
          rw [hz_tp.2.1] at h1
          dsimp only [S₆] at h1
          rw [Finset.sum_insert hnB0, Finset.sum_insert hnB1, Finset.sum_insert hnB2,
              Finset.sum_insert hnT0, Finset.sum_insert hnT1, Finset.sum_singleton] at h1
          linarith
        have hz_decomp : z =
            z B₀ • (Pi.single B₀ (1 : ℝ) : Fin Nv → ℝ) +
            z B₁ • (Pi.single B₁ (1 : ℝ) : Fin Nv → ℝ) +
            z B₂ • (Pi.single B₂ (1 : ℝ) : Fin Nv → ℝ) +
            z T₀ • (Pi.single T₀ (1 : ℝ) : Fin Nv → ℝ) +
            z T₁ • (Pi.single T₁ (1 : ℝ) : Fin Nv → ℝ) +
            z T₂ • (Pi.single T₂ (1 : ℝ) : Fin Nv → ℝ) := by
          ext i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hi0 : i = B₀
          · subst hi0
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnB0
            simp [Pi.single_eq_of_ne hnB0.1, Pi.single_eq_of_ne hnB0.2.1,
              Pi.single_eq_of_ne hnB0.2.2.1, Pi.single_eq_of_ne hnB0.2.2.2.1,
              Pi.single_eq_of_ne hnB0.2.2.2.2]
          · by_cases hi1 : i = B₁
            · subst hi1
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnB1
              simp [Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hnB1.1,
                Pi.single_eq_of_ne hnB1.2.1, Pi.single_eq_of_ne hnB1.2.2.1,
                Pi.single_eq_of_ne hnB1.2.2.2]
            · by_cases hi2 : i = B₂
              · subst hi2
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnB2
                simp [Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hi1,
                  Pi.single_eq_of_ne hnB2.1, Pi.single_eq_of_ne hnB2.2.1,
                  Pi.single_eq_of_ne hnB2.2.2]
              · by_cases hi3 : i = T₀
                · subst hi3
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnT0
                  simp [Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hi1,
                    Pi.single_eq_of_ne hi2, Pi.single_eq_of_ne hnT0.1,
                    Pi.single_eq_of_ne hnT0.2]
                · by_cases hi4 : i = T₁
                  · subst hi4
                    simp only [Finset.mem_singleton] at hnT1
                    simp [Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hi1,
                      Pi.single_eq_of_ne hi2, Pi.single_eq_of_ne hi3,
                      Pi.single_eq_of_ne hnT1]
                  · by_cases hi5 : i = T₂
                    · subst hi5
                      simp [Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hi1,
                        Pi.single_eq_of_ne hi2, Pi.single_eq_of_ne hi3,
                        Pi.single_eq_of_ne hi4]
                    · have hni_S6 : i ∉ S₆ := by
                        simp [S₆, hi0, hi1, hi2, hi3, hi4, hi5]
                      rw [hz_tp.2.2 i (fun h => hni_S6 (htp_sub_S6 h))]
                      simp [Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hi1,
                        Pi.single_eq_of_ne hi2, Pi.single_eq_of_ne hi3,
                        Pi.single_eq_of_ne hi4, Pi.single_eq_of_ne hi5]

        let g₀ := z B₀ + z T₀
        let g₁ := z B₁ + z T₁
        let g₂ := z B₂ + z T₂
        let t := z T₀ + z T₁ + z T₂
        let s := km + t
        let u_s : Fin n_S → ℝ :=
          g₀ • (Pi.single w₀ (1 : ℝ) : Fin n_S → ℝ) +
          g₁ • (Pi.single w₁ (1 : ℝ) : Fin n_S → ℝ) +
          g₂ • (Pi.single w₂ (1 : ℝ) : Fin n_S → ℝ)
        have hg0_nn : 0 ≤ g₀ := add_nonneg (hz_tp.1 B₀) (hz_tp.1 T₀)
        have hg1_nn : 0 ≤ g₁ := add_nonneg (hz_tp.1 B₁) (hz_tp.1 T₁)
        have hg2_nn : 0 ≤ g₂ := add_nonneg (hz_tp.1 B₂) (hz_tp.1 T₂)
        have hg_sum : g₀ + g₁ + g₂ = 1 := by dsimp only [g₀, g₁, g₂]; linarith
        have ht_nn : 0 ≤ t := add_nonneg (add_nonneg (hz_tp.1 T₀) (hz_tp.1 T₁)) (hz_tp.1 T₂)
        have ht_le1 : t ≤ 1 := by
          dsimp only [t]; linarith [hz_tp.1 B₀, hz_tp.1 B₁, hz_tp.1 B₂, hz_sum6]
        have hu_s_mem : u_s ∈ zhSimplexCarrier n_S (pbtcTriFinset f) := by
          refine ⟨?_, ?_, ?_⟩
          · intro i
            dsimp only [u_s]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have := hSingle_nn w₀ i; have := hSingle_nn w₁ i; have := hSingle_nn w₂ i
            positivity
          · dsimp only [u_s]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum, hSingle_sum, mul_one]
            exact hg_sum
          · intro i hi
            have hi0 : i ≠ w₀ := fun h => hi (h ▸ hw₀_f)
            have hi1 : i ≠ w₁ := fun h => hi (h ▸ hw₁_f)
            have hi2 : i ≠ w₂ := fun h => hi (h ▸ hw₂_f)
            dsimp only [u_s]
            simp [Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hi1, Pi.single_eq_of_ne hi2]
        have hs_mem : s ∈ Set.Icc ((m.val : ℝ) - 2) ((m.val : ℝ) - 1) := by
          refine ⟨by dsimp only [s, km]; linarith, by dsimp only [s, km]; linarith⟩
        have hpush_us : pbtcPushLinear ι_S u_s =
            g₀ • (Pi.single (C r₀ 2) (1 : ℝ) : Fin Nv → ℝ) +
            g₁ • (Pi.single (C r₁ 2) (1 : ℝ) : Fin Nv → ℝ) +
            g₂ • (Pi.single (C r₂ 2) (1 : ℝ) : Fin Nv → ℝ) := by
          dsimp only [u_s]
          simp only [map_add, map_smul, hPush_single, hι_w0, hι_w1, hι_w2]
        have hpush_g0 : (pbtcPushLinear ι_S u_s) (C r₀ 2) = g₀ := by
          rw [hpush_us]
          have h01 : C r₀ 2 ≠ C r₁ 2 := fun h => hne01 (hC2_inj.mp h)
          have h02 : C r₀ 2 ≠ C r₂ 2 := fun h => hne02 (hC2_inj.mp h)
          simp [Pi.single_eq_of_ne h01, Pi.single_eq_of_ne h02]
        have hpush_g1 : (pbtcPushLinear ι_S u_s) (C r₁ 2) = g₁ := by
          rw [hpush_us]
          have h10 : C r₁ 2 ≠ C r₀ 2 := fun h => hne01 (hC2_inj.mp h.symm)
          have h12 : C r₁ 2 ≠ C r₂ 2 := fun h => hne12 (hC2_inj.mp h)
          simp [Pi.single_eq_of_ne h10, Pi.single_eq_of_ne h12]
        have hpush_g2 : (pbtcPushLinear ι_S u_s) (C r₂ 2) = g₂ := by
          rw [hpush_us]
          have h20 : C r₂ 2 ≠ C r₀ 2 := fun h => hne02 (hC2_inj.mp h.symm)
          have h21 : C r₂ 2 ≠ C r₁ 2 := fun h => hne12 (hC2_inj.mp h.symm)
          simp [Pi.single_eq_of_ne h20, Pi.single_eq_of_ne h21]
        have hst := hStair u_s m s hu_s_mem.2.2
        dsimp only at hst
        rw [hpush_g0, hpush_g1, hpush_g2] at hst
        have hst' := hst hg0_nn hg1_nn hg2_nn hg_sum hs_mem.1 hs_mem.2
        have hs_sub : s - ((m.val : ℝ) - 2) = t := by dsimp only [s, km]; ring
        rw [hs_sub] at hst'

        refine ⟨(u_s, s), ⟨hu_s_mem, hs_mem⟩, ?_⟩
        rcases htp_cases with htet0 | htet1 | htet2
        · 
          have hzT0 : z T₀ = 0 := hz_tp.2.2 T₀ (by
            rw [htet0]; simp [B₀, B₁, B₂, T₀, T₂, hC_inj, hm_ne.symm, hne02])
          have hzT1 : z T₁ = 0 := hz_tp.2.2 T₁ (by
            rw [htet0]; simp [B₀, B₁, B₂, T₁, T₂, hC_inj, hm_ne.symm, hne12])
          rw [hst'.1 (by dsimp only [t, g₂]; linarith [hz_tp.1 B₂]), hz_decomp]
          ext v
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, g₀, g₁, g₂, t, hzT0, hzT1]
          ring
        · 
          have hzT0 : z T₀ = 0 := hz_tp.2.2 T₀ (by
            rw [htet1]; simp [B₀, B₁, T₀, T₁, T₂, hC_inj, hm_ne.symm, hne01, hne02])
          have hzB2 : z B₂ = 0 := hz_tp.2.2 B₂ (by
            rw [htet1]; simp [B₀, B₁, B₂, T₁, T₂, hC_inj, hm_ne, hne02.symm, hne12.symm])
          rw [hst'.2.1 (by dsimp only [t, g₂]; linarith [hz_tp.1 T₁])
                (by dsimp only [t, g₁, g₂]; linarith [hz_tp.1 B₁]), hz_decomp]
          ext v
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, g₀, g₁, g₂, t, hzT0, hzB2]
          ring
        · 
          have hzB1 : z B₁ = 0 := hz_tp.2.2 B₁ (by
            rw [htet2]; simp [B₀, B₁, T₀, T₁, T₂, hC_inj, hm_ne, hne01.symm])
          have hzB2 : z B₂ = 0 := hz_tp.2.2 B₂ (by
            rw [htet2]; simp [B₀, B₂, T₀, T₁, T₂, hC_inj, hm_ne, hne02.symm])
          rw [hst'.2.2 (by dsimp only [t, g₁, g₂]; linarith [hz_tp.1 T₀]), hz_decomp]
          have h1mt : 1 - t = z B₀ := by dsimp only [t]; linarith [hz_sum6]
          ext v
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, g₁, g₂, h1mt, hzB1, hzB2]
          dsimp only [t]
          ring

    exact ⟨hChartPA, hPrismBij⟩

  cases hC_fun
  exact ⟨hCont_bic, hEval_bic, hPrismAll⟩


theorem pecs_band_monochromatic_bicollar_and_subcomplex : ∀ (M : ZHCombMan3) (B_in B_out : Set (Fin M.n → ℝ)) (u : Fin M.n → ℝ) (c_star ε_star : ℝ)
      (m₀ : ℕ) (S_fam_c : Fin m₀ → PBTCCombSurf2)
      (ι_fam_c : (j : Fin m₀) → Fin (S_fam_c j).n → Fin (pecsBandMan M u c_star ε_star).n),
      0 < ε_star →
      IsClosed B_in →
      IsClosed B_out →
      Disjoint B_in B_out →
      B_in ∪ B_out = M.bdryCarrier →
      (∀ w ∈ B_in, pecsLinEval u w < c_star - 2 * ε_star) →
      (∀ w ∈ B_out, c_star + 2 * ε_star < pecsLinEval u w) →
      (∀ v : Fin M.n, u v ∉ Set.Icc (c_star - 2 * ε_star) (c_star + 2 * ε_star)) →
      let N_sl := pecsBandMan M u c_star ε_star
      let π_sl := pecsBandProj M u c_star ε_star
      let R := (pecsBandCrossEdges M u c_star ε_star).length
      let C := pecsBandCutFin M u c_star ε_star
      let O := pecsBandOrigFin M u c_star ε_star
      let bic_fam_c : (j : Fin m₀) → (Fin (S_fam_c j).n → ℝ) × ℝ → (Fin N_sl.n → ℝ) :=
        fun j => pecsBandGlobalBic M u c_star ε_star (ι_fam_c j)
      Set.InjOn π_sl N_sl.carrier →
      π_sl '' N_sl.bdryCarrier = M.bdryCarrier →
      (∀ t' ∈ N_sl.tets, ∀ m : Fin 5,
        let c_m := c_star + ((m.val : ℝ) - 2) * ε_star
        ((∀ v' ∈ zhTetFinset t', pecsLinEval u (π_sl (Pi.single v' 1)) ≤ c_m) ∨
         (∀ v' ∈ zhTetFinset t', c_m ≤ pecsLinEval u (π_sl (Pi.single v' 1)))) ∧
        ¬ (∀ v' ∈ zhTetFinset t', pecsLinEval u (π_sl (Pi.single v' 1)) = c_m)) →
      (∀ t' ∈ N_sl.tets, ∀ v : Fin M.n, O v ∈ zhTetFinset t' →
        (u v < c_star - 2 * ε_star ∧
          ∀ v' ∈ zhTetFinset t', pecsLinEval u (π_sl (Pi.single v' 1)) ≤ c_star - 2 * ε_star) ∨
        (c_star + 2 * ε_star < u v ∧
          ∀ v' ∈ zhTetFinset t', c_star + 2 * ε_star ≤ pecsLinEval u (π_sl (Pi.single v' 1)))) →
      (∀ t' ∈ N_sl.tets, ∀ r₁ r₂ : Fin R, ∀ m₁ m₂ : Fin 5,
        C r₁ m₁ ∈ zhTetFinset t' → C r₂ m₂ ∈ zhTetFinset t' →
        ∃ s₁ s₂ : Finset (Fin N_sl.n),
          s₁.card = 3 ∧ s₂.card = 3 ∧
          (∃ t₁ ∈ N_sl.tets, s₁ ⊆ zhTetFinset t₁) ∧
          (∃ t₂ ∈ N_sl.tets, s₂ ⊆ zhTetFinset t₂) ∧
          (∀ x ∈ s₁ ∪ s₂, pecsLinEval u (π_sl (Pi.single x 1)) = c_star) ∧
          C r₁ 2 ∈ s₁ ∧ C r₂ 2 ∈ s₂ ∧ (s₁ ∩ s₂).Nonempty) →
      (∀ s₀_tri : Finset (Fin N_sl.n),
        s₀_tri.card = 3 →
        (∃ t₀ ∈ N_sl.tets, s₀_tri ⊆ zhTetFinset t₀) →
        (∀ x ∈ s₀_tri, pecsLinEval u (π_sl (Pi.single x 1)) = c_star) →
        ∃ r₀ r₁ r₂ : Fin R,
          r₀ < r₁ ∧ r₁ < r₂ ∧ s₀_tri = {C r₀ 2, C r₁ 2, C r₂ 2} ∧
          ∀ m : Fin 4, ∃ posPar : Bool,
            ∀ tp ∈ kstPrism3
              (C r₀ ⟨m.val, by omega⟩, C r₁ ⟨m.val, by omega⟩, C r₂ ⟨m.val, by omega⟩)
              (C r₀ ⟨m.val + 1, by omega⟩, C r₁ ⟨m.val + 1, by omega⟩, C r₂ ⟨m.val + 1, by omega⟩)
              posPar, tp ∈ N_sl.tets) →
      (∀ z ∈ N_sl.carrier, (∀ v : Fin M.n, z (O v) = 0) →
        ∃ r₀ r₁ r₂ : Fin R, ∃ m : Fin 4, ∃ posPar : Bool,
          r₀ < r₁ ∧ r₁ < r₂ ∧
          (∃ t₀ ∈ N_sl.tets, ({C r₀ 2, C r₁ 2, C r₂ 2} : Finset (Fin N_sl.n)) ⊆ zhTetFinset t₀) ∧
          ∃ tp ∈ kstPrism3
            (C r₀ ⟨m.val, by omega⟩, C r₁ ⟨m.val, by omega⟩, C r₂ ⟨m.val, by omega⟩)
            (C r₀ ⟨m.val + 1, by omega⟩, C r₁ ⟨m.val + 1, by omega⟩, C r₂ ⟨m.val + 1, by omega⟩)
            posPar, z ∈ zhSimplexCarrier N_sl.n (zhTetFinset tp)) →
      (∀ r : Fin R, ∀ m : Fin 5, m.val ∈ ({1, 2, 3} : Set ℕ) →
        ∃ slicePos : Fin N_sl.n → R3,
          let sliceMap : (Fin N_sl.n → ℝ) → R3 := fun w => ∑ i : Fin N_sl.n, w i • slicePos i
          slicePos (C r m) = 0 ∧
          Set.InjOn sliceMap (N_sl.closedStar (C r m)) ∧
          (∀ w ∈ N_sl.closedStar (C r m),
            (sliceMap w) 2 = (pecsLinEval u (π_sl w) - c_star) / ε_star - ((m.val : ℝ) - 2)) ∧
          (∃ ε > 0, Metric.ball (0 : R3) ε ⊆ sliceMap '' N_sl.closedStar (C r m))) →
      IsSSBCExtractedSurfFam N_sl {z ∈ N_sl.carrier | pecsLinEval u (π_sl z) = c_star}
        m₀ S_fam_c ι_fam_c →
      (∀ j : Fin m₀,
        Continuous (bic_fam_c j) ∧
        (∀ u_s ∈ (S_fam_c j).carrier,
          bic_fam_c j (u_s, 0) = pbtcPushLinear (ι_fam_c j) u_s ∧
          ∀ s ∈ Set.Icc (-2 : ℝ) 2,
            pecsLinEval u (π_sl (bic_fam_c j (u_s, s))) = c_star + s * ε_star ∧
            (∀ r : Fin R,
              ∑ m : Fin 5, (bic_fam_c j (u_s, s)) (C r m) = (pbtcPushLinear (ι_fam_c j) u_s) (C r 2)) ∧
            ∑ r : Fin R, ∑ m : Fin 5, ((m.val : ℝ) - 2) * (bic_fam_c j (u_s, s)) (C r m) = s) ∧
        (∀ f ∈ (S_fam_c j).tris,
          IsZHChartPAOn (pecsStdTriPrism3 (-2) 2)
            (fun x => bic_fam_c j (pecsStdTriEmbed (S_fam_c j).n f x, x 2))) ∧
        (∀ f ∈ (S_fam_c j).tris, ∀ r₀ r₁ r₂ : Fin R, ∀ m : Fin 4, ∀ posPar : Bool,
          r₀ < r₁ → r₁ < r₂ →
          (pbtcTriFinset f).image (ι_fam_c j) = {C r₀ 2, C r₁ 2, C r₂ 2} →
          bic_fam_c j '' (zhSimplexCarrier (S_fam_c j).n (pbtcTriFinset f) ×ˢ
              Set.Icc ((m.val : ℝ) - 2) ((m.val : ℝ) - 1)) =
            ⋃ tp ∈ kstPrism3
              (C r₀ ⟨m.val, by omega⟩, C r₁ ⟨m.val, by omega⟩, C r₂ ⟨m.val, by omega⟩)
              (C r₀ ⟨m.val + 1, by omega⟩, C r₁ ⟨m.val + 1, by omega⟩, C r₂ ⟨m.val + 1, by omega⟩)
              posPar, zhSimplexCarrier N_sl.n (zhTetFinset tp))) →
      ∃ U_in_c U_out_c : Set (Fin N_sl.n → ℝ),
        IsPECSSepBicollaredSurf N_sl (π_sl ⁻¹' B_in ∩ N_sl.carrier)
          (π_sl ⁻¹' B_out ∩ N_sl.carrier) m₀ S_fam_c ι_fam_c bic_fam_c U_in_c U_out_c ∧
        (∀ j : Fin m₀, ∀ s₀ ∈ ({(-1 : ℝ), 0, 1} : Set ℝ),
          ∀ t_sl ∈ N_sl.tets, ∀ σ ⊆ zhTetFinset t_sl, σ.Nonempty →
            ({z ∈ zhSimplexCarrier N_sl.n σ | ∀ v ∈ σ, 0 < z v} ∩
              bic_fam_c j '' ((S_fam_c j).carrier ×ˢ {s₀})).Nonempty →
            zhSimplexCarrier N_sl.n σ ⊆ bic_fam_c j '' ((S_fam_c j).carrier ×ˢ {s₀})) :=
by
  intro M B_in B_out u c_star ε_star m₀ S_fam_c ι_fam_c
    hε hClosed_Bin hClosed_Bout hDisj_B hUnion_B hEval_Bin hEval_Bout hVert_avoid
    N_sl π_sl R C O bic_fam_c
    hInj hBdry hSignDef hOrigIso hLink2 hTri2Prism hCollarCover hOrthoSlice hExt hBicFam

  have hε_ne : ε_star ≠ 0 := ne_of_gt hε
  let h_sl : (Fin N_sl.n → ℝ) → ℝ := fun z => (pecsLinEval u (π_sl z) - c_star) / ε_star
  let val_v : Fin N_sl.n → ℝ := fun v' => pecsLinEval u (π_sl (Pi.single v' (1 : ℝ)))

  have hHsl_eq_iff : ∀ (z : Fin N_sl.n → ℝ) (s : ℝ),
      h_sl z = s ↔ pecsLinEval u (π_sl z) = c_star + s * ε_star := by
    intro z s
    dsimp only [h_sl]
    constructor
    · intro h
      have hmul : ((pecsLinEval u (π_sl z) - c_star) / ε_star) * ε_star = s * ε_star :=
        congrArg (· * ε_star) h
      rw [div_mul_cancel₀ _ hε_ne] at hmul
      linarith
    · intro h
      rw [h, add_sub_cancel_left, mul_div_cancel_right₀ s hε_ne]

  have hHsl_le_iff : ∀ (z : Fin N_sl.n → ℝ) (s : ℝ),
      h_sl z ≤ s ↔ pecsLinEval u (π_sl z) ≤ c_star + s * ε_star := by
    intro z s
    dsimp only [h_sl]
    rw [div_le_iff₀ hε]
    constructor <;> intro h <;> linarith

  have hLe_hsl_iff : ∀ (z : Fin N_sl.n → ℝ) (s : ℝ),
      s ≤ h_sl z ↔ c_star + s * ε_star ≤ pecsLinEval u (π_sl z) := by
    intro z s
    dsimp only [h_sl]
    rw [le_div_iff₀ hε]
    constructor <;> intro h <;> linarith

  
  have hVertDich : ∀ v' : Fin N_sl.n,
      (∃ r : Fin R, ∃ m : Fin 5, v' = C r m) ∨ (∃ v : Fin M.n, v' = O v) := by
    intro v'
    by_cases hv : v'.val < 5 * R
    · left
      refine ⟨⟨v'.val / 5, by omega⟩, ⟨v'.val % 5, by omega⟩, ?_⟩
      ext
      dsimp only [C, pecsBandCutFin]
      omega
    · right
      have hv_lt : v'.val < 5 * R + M.n := v'.isLt
      refine ⟨⟨v'.val - 5 * R, by omega⟩, ?_⟩
      ext
      dsimp only [O, pecsBandOrigFin, R]
      omega

  have hC_inj : ∀ {r₁ r₂ : Fin R} {m₁ m₂ : Fin 5},
      C r₁ m₁ = C r₂ m₂ → r₁ = r₂ ∧ m₁ = m₂ := by
    intro r₁ r₂ m₁ m₂ heq
    have hval : 5 * r₁.val + m₁.val = 5 * r₂.val + m₂.val := congrArg Fin.val heq
    have hm1 := m₁.isLt
    have hm2 := m₂.isLt
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

  have hC_ne_O : ∀ (r : Fin R) (m : Fin 5) (v : Fin M.n), C r m ≠ O v := by
    intro r m v heq
    have hval : 5 * r.val + m.val = 5 * R + v.val := congrArg Fin.val heq
    have hr := r.isLt
    have hm := m.isLt
    omega

  have hSingle_nn : ∀ {n₀ : ℕ} (v i : Fin n₀),
      (0 : ℝ) ≤ (Pi.single v (1 : ℝ) : Fin n₀ → ℝ) i := by
    intro n₀ v i
    by_cases h : i = v
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]

  have hSingle_sum : ∀ {n₀ : ℕ} (v : Fin n₀),
      ∑ i : Fin n₀, (Pi.single v (1 : ℝ) : Fin n₀ → ℝ) i = 1 := by
    intro n₀ v
    rw [Finset.sum_eq_single v]
    · simp
    · intro i _ hiv; simp [Pi.single_eq_of_ne hiv]
    · intro hv; exact absurd (Finset.mem_univ v) hv

  have hSimp_single : ∀ {n₀ : ℕ} {s : Finset (Fin n₀)} {v : Fin n₀},
      v ∈ s → (Pi.single v (1 : ℝ) : Fin n₀ → ℝ) ∈ zhSimplexCarrier n₀ s := by
    intro n₀ s v hv
    refine ⟨hSingle_nn v, hSingle_sum v, ?_⟩
    intro i hi
    have hne : i ≠ v := fun heq => hi (heq ▸ hv)
    simp [Pi.single_eq_of_ne hne]

  have hDecomp_vec : ∀ {m₁ : ℕ} (w : Fin m₁ → ℝ),
      w = ∑ i : Fin m₁, w i • Pi.single i (1 : ℝ) := by
    intro m₁ w
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj

  have hLinEval_comp : ∀ (w : Fin N_sl.n → ℝ),
      pecsLinEval val_v w = pecsLinEval u (π_sl w) := by
    intro w
    have hπw : π_sl w = ∑ j : Fin N_sl.n, w j • π_sl (Pi.single j (1 : ℝ)) := by
      conv_lhs => rw [hDecomp_vec w]
      rw [map_sum]
      exact Finset.sum_congr rfl (fun j _ => map_smul π_sl (w j) _)
    dsimp only [pecsLinEval, val_v]
    rw [hπw]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc ∑ j : Fin N_sl.n, (∑ i : Fin M.n, u i * (π_sl (Pi.single j 1)) i) * w j
        = ∑ j : Fin N_sl.n, ∑ i : Fin M.n, u i * (w j * (π_sl (Pi.single j 1)) i) :=
          Finset.sum_congr rfl (fun j _ => by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl (fun i _ => by ring))
      _ = ∑ i : Fin M.n, ∑ j : Fin N_sl.n, u i * (w j * (π_sl (Pi.single j 1)) i) := Finset.sum_comm
      _ = ∑ i : Fin M.n, u i * ∑ j : Fin N_sl.n, w j * (π_sl (Pi.single j 1)) i :=
          Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)

  have hLinEval_single : ∀ x : Fin M.n, pecsLinEval u (Pi.single x (1 : ℝ)) = u x := by
    intro x
    dsimp [pecsLinEval]
    rw [Finset.sum_eq_single x]
    · simp
    · intro i _ hix; simp [Pi.single_eq_of_ne hix]
    · intro hx; exact absurd (Finset.mem_univ x) hx

  have hLinEval_linear : ∀ (α β : ℝ) (x y : Fin M.n → ℝ),
      pecsLinEval u (α • x + β • y) = α * pecsLinEval u x + β * pecsLinEval u y := by
    intro α β x y
    dsimp only [pecsLinEval]
    calc ∑ i : Fin M.n, u i * (α • x + β • y) i
        = ∑ i : Fin M.n, (α * (u i * x i) + β * (u i * y i)) :=
          Finset.sum_congr rfl (fun i _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
      _ = α * (∑ i : Fin M.n, u i * x i) + β * (∑ i : Fin M.n, u i * y i) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

  have hπ_single : ∀ v' : Fin N_sl.n,
      π_sl (Pi.single v' (1 : ℝ)) = pecsBandVertImg M u c_star ε_star v' := by
    intro v'
    let z : Fin (pecsBandNumVerts M u c_star ε_star) := v'
    change (Fintype.linearCombination ℝ (pecsBandVertImg M u c_star ε_star))
        (Pi.single z (1 : ℝ)) = pecsBandVertImg M u c_star ε_star z
    rw [Fintype.linearCombination_apply, Finset.sum_eq_single z]
    · simp
    · intro i _ hiz; simp [Pi.single_eq_of_ne hiz]
    · intro hz; exact absurd (Finset.mem_univ z) hz

  have hVal_C : ∀ (r : Fin R) (m : Fin 5),
      val_v (C r m) = c_star + ((m.val : ℝ) - 2) * ε_star := by
    intro r m
    dsimp only [val_v]
    rw [hπ_single (C r m)]
    dsimp only [pecsBandVertImg]
    have hv_lt : (C r m).val < 5 * (pecsBandCrossEdges M u c_star ε_star).length := by
      have hr := r.isLt
      have hm := m.isLt
      dsimp only [C, pecsBandCutFin, R] at hr ⊢
      omega
    rw [dif_pos hv_lt]
    have hmod_eq : (C r m).val % 5 = m.val := by
      have hm := m.isLt
      dsimp only [C, pecsBandCutFin]
      omega
    have hr_lt : (C r m).val / 5 < (pecsBandCrossEdges M u c_star ε_star).length := by omega
    let ab := (pecsBandCrossEdges M u c_star ε_star)[(C r m).val / 5]'hr_lt
    have hab_mem : ab ∈ pecsBandCrossEdges M u c_star ε_star := List.getElem_mem hr_lt
    dsimp [pecsBandCrossEdges] at hab_mem
    have hab_prop := @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hab_mem).2
    have hne : u ab.2 - u ab.1 ≠ 0 := by linarith [hab_prop.1, hab_prop.2.1, hε]
    rw [hLinEval_linear, hLinEval_single, hLinEval_single]
    let c_m : ℝ := c_star + ((((C r m).val % 5 : ℕ) : ℝ) - 2) * ε_star
    change ((u ab.2 - c_m) / (u ab.2 - u ab.1)) * u ab.1 +
        ((c_m - u ab.1) / (u ab.2 - u ab.1)) * u ab.2 = _
    have hcm_eq : ((u ab.2 - c_m) / (u ab.2 - u ab.1)) * u ab.1 +
        ((c_m - u ab.1) / (u ab.2 - u ab.1)) * u ab.2 = c_m := by
      field_simp [hne]
      ring
    rw [hcm_eq]
    dsimp only [c_m]
    rw [hmod_eq]

  have hHsl_C : ∀ (r : Fin R) (m : Fin 5),
      h_sl (Pi.single (C r m) (1 : ℝ)) = (m.val : ℝ) - 2 :=
    fun r m => (hHsl_eq_iff (Pi.single (C r m) 1) ((m.val : ℝ) - 2)).mpr (hVal_C r m)

  have hVal_O : ∀ v : Fin M.n, val_v (O v) = u v := by
    intro v
    dsimp only [val_v]
    rw [hπ_single (O v)]
    dsimp only [pecsBandVertImg]
    have hv_nlt : ¬ ((O v).val < 5 * (pecsBandCrossEdges M u c_star ε_star).length) := by
      dsimp only [O, pecsBandOrigFin]
      omega
    rw [dif_neg hv_nlt, hLinEval_single]
    congr 1
    ext
    dsimp only [O, pecsBandOrigFin]
    omega

  have hCutLevelIff : ∀ (v' : Fin N_sl.n) (m₀' : Fin 5),
      val_v v' = c_star + ((m₀'.val : ℝ) - 2) * ε_star ↔ ∃ r : Fin R, v' = C r m₀' := by
    intro v' m₀'
    constructor
    · intro hval
      rcases hVertDich v' with ⟨r, m, rfl⟩ | ⟨v, rfl⟩
      · rw [hVal_C r m] at hval
        have hmul : (((m.val : ℝ) - 2) - ((m₀'.val : ℝ) - 2)) * ε_star = 0 := by linarith
        have hsub := (mul_eq_zero.mp hmul).resolve_right hε_ne
        have hcast : (m.val : ℝ) = (m₀'.val : ℝ) := by linarith
        have hm_eq : m = m₀' := Fin.ext (Nat.cast_injective hcast)
        exact ⟨r, hm_eq ▸ rfl⟩
      · rw [hVal_O v] at hval
        exfalso
        have hm_lo : (0 : ℝ) ≤ (m₀'.val : ℝ) := Nat.cast_nonneg _
        have hm_hi : (m₀'.val : ℝ) ≤ 4 := by
          have hlt : m₀'.val ≤ 4 := by omega
          exact_mod_cast hlt
        exact hVert_avoid v ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨r, rfl⟩
      exact hVal_C r m₀'

  have hSimp_sum_eq_one : ∀ {n₀ : ℕ} {s : Finset (Fin n₀)} {w : Fin n₀ → ℝ},
      w ∈ zhSimplexCarrier n₀ s → ∑ j ∈ s, w j = 1 := by
    intro n₀ s w hw
    rw [← hw.2.1]
    exact Finset.sum_subset (Finset.subset_univ s) (fun j _ hj => hw.2.2 j hj)

  have hSimp_eval_diff : ∀ (s : Finset (Fin N_sl.n)) (w : Fin N_sl.n → ℝ) (c : ℝ),
      w ∈ zhSimplexCarrier N_sl.n s →
      pecsLinEval u (π_sl w) - c = ∑ j ∈ s, (val_v j - c) * w j := by
    intro s w c hw
    rw [← hLinEval_comp w]
    change (∑ j : Fin N_sl.n, val_v j * w j) - c = _
    have hsum1 : ∑ j : Fin N_sl.n, val_v j * w j = ∑ j ∈ s, val_v j * w j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ s) (fun j _ hj => ?_)
      rw [hw.2.2 j hj, mul_zero]
    have hsum2 : ∑ j ∈ s, w j = 1 := hSimp_sum_eq_one hw
    rw [hsum1]
    calc (∑ j ∈ s, val_v j * w j) - c
        = (∑ j ∈ s, val_v j * w j) - c * (∑ j ∈ s, w j) := by rw [hsum2, mul_one]
      _ = ∑ j ∈ s, (val_v j - c) * w j := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl (fun j _ => by ring)

  have hSimp_hsl : ∀ (s : Finset (Fin N_sl.n)) (w : Fin N_sl.n → ℝ),
      w ∈ zhSimplexCarrier N_sl.n s →
      h_sl w = ∑ j ∈ s, h_sl (Pi.single j (1 : ℝ)) * w j := by
    intro s w hw
    dsimp only [h_sl]
    rw [hSimp_eval_diff s w c_star hw, Finset.sum_div]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    dsimp only [val_v]
    ring

  have hPush_single : ∀ {n_S : ℕ} (ι : Fin n_S → Fin N_sl.n) (w : Fin n_S),
      pbtcPushLinear ι (Pi.single w (1 : ℝ)) = Pi.single (ι w) (1 : ℝ) := by
    intro n_S ι w
    dsimp [pbtcPushLinear]
    rw [Finset.sum_eq_single w]
    · simp
    · intro i _ hiw; simp [Pi.single_eq_of_ne hiw]
    · intro hw'; exact absurd (Finset.mem_univ w) hw'

  have hPush_apply_inj : ∀ {n_S : ℕ} {ι : Fin n_S → Fin N_sl.n},
      Function.Injective ι →
      ∀ (u_s : Fin n_S → ℝ) (w : Fin n_S), (pbtcPushLinear ι u_s) (ι w) = u_s w := by
    intro n_S ι hι u_s w
    dsimp [pbtcPushLinear]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single w]
    · simp
    · intro i _ hiw
      have hne : ι w ≠ ι i := fun h => hiw (hι h.symm)
      simp [Pi.single_eq_of_ne hne]
    · intro hw'; exact absurd (Finset.mem_univ w) hw'

  have hOrientFix_finset : ∀ {N₀ : ℕ} (tet : Fin N₀ × Fin N₀ × Fin N₀ × Fin N₀) (posPar : Bool),
      zhTetFinset (kstOrientFix tet posPar) = zhTetFinset tet := by
    intro N₀ tet posPar
    cases posPar <;> ext x <;> simp [kstOrientFix, zhTetFinset] <;> tauto

  have hPrism_sub : ∀ {N₀ : ℕ} (B T : Fin N₀ × Fin N₀ × Fin N₀) (posPar : Bool)
      {tp : Fin N₀ × Fin N₀ × Fin N₀ × Fin N₀},
      tp ∈ kstPrism3 B T posPar →
      ∀ x ∈ zhTetFinset tp,
        x = B.1 ∨ x = B.2.1 ∨ x = B.2.2 ∨ x = T.1 ∨ x = T.2.1 ∨ x = T.2.2 := by
    intro N₀ B T posPar tp htp x hx
    simp only [kstPrism3, List.mem_cons] at htp
    rcases htp with rfl | rfl | rfl | hnil
    · rw [hOrientFix_finset] at hx
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx
      tauto
    · rw [hOrientFix_finset] at hx
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx
      tauto
    · rw [hOrientFix_finset] at hx
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx
      tauto
    · cases hnil

  have hMemTri3_iff : ∀ {a b c x : Fin N_sl.n},
      x ∈ ({a, b, c} : Finset (Fin N_sl.n)) ↔ x = a ∨ x = b ∨ x = c := by
    intro a b c x
    simp only [Finset.mem_insert, Finset.mem_singleton]

  have hTriCard3 : ∀ {r₀ r₁ r₂ : Fin R}, r₀ < r₁ → r₁ < r₂ →
      ({C r₀ 2, C r₁ 2, C r₂ 2} : Finset (Fin N_sl.n)).card = 3 := by
    intro r₀ r₁ r₂ hr01 hr12
    let x₀ : Fin N_sl.n := C r₀ 2
    let x₁ : Fin N_sl.n := C r₁ 2
    let x₂ : Fin N_sl.n := C r₂ 2
    have h01 : x₀ ≠ x₁ := fun h => (ne_of_lt hr01) (hC_inj h).1
    have h02 : x₀ ≠ x₂ := fun h => (ne_of_lt (lt_trans hr01 hr12)) (hC_inj h).1
    have h12 : x₁ ≠ x₂ := fun h => (ne_of_lt hr12) (hC_inj h).1
    have hn0 : x₀ ∉ ({x₁, x₂} : Finset (Fin N_sl.n)) := by simp [h01, h02]
    have hn1 : x₁ ∉ ({x₂} : Finset (Fin N_sl.n)) := by simp [h12]
    change ({x₀, x₁, x₂} : Finset (Fin N_sl.n)).card = 3
    rw [Finset.card_insert_of_notMem hn0, Finset.card_insert_of_notMem hn1, Finset.card_singleton]

  
  have hSimp_compact : ∀ (n₀ : ℕ) (s : Finset (Fin n₀)), IsCompact (zhSimplexCarrier n₀ s) := by
    intro n₀ s
    have hBox : IsCompact (Set.pi Set.univ (fun _ : Fin n₀ => Set.Icc (0 : ℝ) 1)) :=
      isCompact_univ_pi (fun _ => isCompact_Icc)
    have hClosed : IsClosed (zhSimplexCarrier n₀ s) := by
      have hEq : zhSimplexCarrier n₀ s =
          (⋂ i : Fin n₀, {w : Fin n₀ → ℝ | 0 ≤ w i}) ∩
          {w : Fin n₀ → ℝ | ∑ i : Fin n₀, w i = 1} ∩
          (⋂ i : Fin n₀, ⋂ (_ : i ∉ s), {w : Fin n₀ → ℝ | w i = 0}) := by
        ext w
        simp only [zhSimplexCarrier, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
        tauto
      rw [hEq]
      exact ((isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))).inter
        (isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i))
          continuous_const)).inter
        (isClosed_iInter (fun i =>
          isClosed_iInter (fun _ => isClosed_eq (continuous_apply i) continuous_const)))
    refine IsCompact.of_isClosed_subset hBox hClosed ?_
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    calc w i ≤ ∑ j : Fin n₀, w j :=
          Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
      _ = 1 := hw.2.1

  have hCarr_compact : IsCompact N_sl.carrier := by
    have hEq : N_sl.carrier = ⋃ t ∈ N_sl.tets.toFinset, zhSimplexCarrier N_sl.n (zhTetFinset t) := by
      ext w
      simp [ZHCombMan3.carrier]
    rw [hEq]
    exact N_sl.tets.toFinset.finite_toSet.isCompact_biUnion
      (fun t _ => hSimp_compact N_sl.n (zhTetFinset t))

  have hCarr_closed : IsClosed N_sl.carrier := hCarr_compact.isClosed

  have hSurf_compact : ∀ j : Fin m₀, IsCompact (S_fam_c j).carrier := by
    intro j
    have hEq : (S_fam_c j).carrier =
        ⋃ f ∈ (S_fam_c j).tris.toFinset, zhSimplexCarrier (S_fam_c j).n (pbtcTriFinset f) := by
      ext w
      simp [PBTCCombSurf2.carrier]
    rw [hEq]
    exact (S_fam_c j).tris.toFinset.finite_toSet.isCompact_biUnion
      (fun f _ => hSimp_compact (S_fam_c j).n (pbtcTriFinset f))

  have hCollar_closed : ∀ j : Fin m₀,
      IsClosed (bic_fam_c j '' ((S_fam_c j).carrier ×ˢ Set.Icc (-2 : ℝ) 2)) :=
    fun j => (((hSurf_compact j).prod isCompact_Icc).image (hBicFam j).1).isClosed

  have hCont_π : Continuous π_sl := π_sl.continuous_of_finiteDimensional

  have hCont_eval : Continuous (fun z : Fin N_sl.n → ℝ => pecsLinEval u (π_sl z)) := by
    dsimp [pecsLinEval]
    exact continuous_finsetSum _ (fun i _ =>
      continuous_const.mul ((continuous_apply i).comp hCont_π))

  have hCont_hsl : Continuous h_sl :=
    (hCont_eval.sub continuous_const).div_const ε_star

  
  have hFaceConst : ∀ {t' : Fin N_sl.n × Fin N_sl.n × Fin N_sl.n × Fin N_sl.n},
      t' ∈ N_sl.tets →
      ∀ {σ : Finset (Fin N_sl.n)}, σ ⊆ zhTetFinset t' →
      ∀ (m : Fin 5) {w₀ : Fin N_sl.n → ℝ},
        w₀ ∈ zhSimplexCarrier N_sl.n σ →
        (∀ v' ∈ σ, 0 < w₀ v') →
        pecsLinEval u (π_sl w₀) = c_star + ((m.val : ℝ) - 2) * ε_star →
        ∀ v' ∈ σ, val_v v' = c_star + ((m.val : ℝ) - 2) * ε_star := by
    intro t' ht' σ hσ_sub m w₀ hw₀_simp hw₀_pos hw₀_eval v' hv'
    let c_m : ℝ := c_star + ((m.val : ℝ) - 2) * ε_star
    have hSign_m := hSignDef t' ht' m
    dsimp only at hSign_m
    have hdiff0 : ∑ j ∈ σ, (val_v j - c_m) * w₀ j = 0 := by
      have h := hSimp_eval_diff σ w₀ c_m hw₀_simp
      linarith [hw₀_eval]
    have hv'_tet : v' ∈ zhTetFinset t' := hσ_sub hv'
    have hw₀_v' : 0 < w₀ v' := hw₀_pos v' hv'
    rcases hSign_m.1 with hLe | hGe
    · have hsum_neg : ∑ j ∈ σ, (c_m - val_v j) * w₀ j = 0 := by
        calc ∑ j ∈ σ, (c_m - val_v j) * w₀ j
            = - ∑ j ∈ σ, (val_v j - c_m) * w₀ j := by
              rw [← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl (fun j _ => by ring)
          _ = 0 := by rw [hdiff0, neg_zero]
      have hterm_le : (c_m - val_v v') * w₀ v' ≤ 0 := by
        rw [← hsum_neg]
        exact Finset.single_le_sum
          (f := fun j => (c_m - val_v j) * w₀ j)
          (fun j hj => mul_nonneg (by linarith [hLe j (hσ_sub hj)]) (hw₀_simp.1 j)) hv'
      nlinarith [hLe v' hv'_tet]
    · have hterm_le : (val_v v' - c_m) * w₀ v' ≤ 0 := by
        rw [← hdiff0]
        exact Finset.single_le_sum
          (f := fun j => (val_v j - c_m) * w₀ j)
          (fun j hj => mul_nonneg (by linarith [hGe j (hσ_sub hj)]) (hw₀_simp.1 j)) hv'
      nlinarith [hGe v' hv'_tet]

  
  let Sigma_set : Set (Fin N_sl.n → ℝ) := {z ∈ N_sl.carrier | pecsLinEval u (π_sl z) = c_star}
  let V₀ : Fin m₀ → Set (Fin R) :=
    fun j => {r : Fin R | ∃ w : Fin (S_fam_c j).n, ι_fam_c j w = C r 2}
  let V_cut : Fin m₀ → Set (Fin N_sl.n) :=
    fun j => {v' : Fin N_sl.n | ∃ r : Fin R, ∃ m : Fin 5, r ∈ V₀ j ∧ v' = C r m}

  have hSurfVertMem : ∀ (j : Fin m₀) (w : Fin (S_fam_c j).n),
      (Pi.single (ι_fam_c j w) (1 : ℝ) : Fin N_sl.n → ℝ) ∈
        pbtcPushLinear (ι_fam_c j) '' (S_fam_c j).carrier := by
    intro j w
    obtain ⟨f, hf_mem, hw_mem⟩ := (hExt.1 j).1.2.2.2.1 w
    have hw_carr : (Pi.single w (1 : ℝ) : Fin (S_fam_c j).n → ℝ) ∈ (S_fam_c j).carrier :=
      ⟨f, hf_mem, hSimp_single hw_mem⟩
    exact ⟨Pi.single w (1 : ℝ), hw_carr, hPush_single (ι_fam_c j) w⟩

  have hSurfVertSigma : ∀ (j : Fin m₀) (w : Fin (S_fam_c j).n),
      val_v (ι_fam_c j w) = c_star := by
    intro j w
    have hMem_sig : (Pi.single (ι_fam_c j w) (1 : ℝ) : Fin N_sl.n → ℝ) ∈ Sigma_set := by
      dsimp only [Sigma_set]
      rw [← hExt.2.2.1]
      exact Set.mem_iUnion.mpr ⟨j, hSurfVertMem j w⟩
    exact hMem_sig.2

  have hSurfVertCut : ∀ (j : Fin m₀) (w : Fin (S_fam_c j).n),
      ∃ r : Fin R, ι_fam_c j w = C r 2 := by
    intro j w
    have hc2 : c_star = c_star + (((2 : Fin 5).val : ℝ) - 2) * ε_star := by norm_num
    have hval := hSurfVertSigma j w
    rw [hc2] at hval
    exact (hCutLevelIff (ι_fam_c j w) 2).mp hval

  have hV0_disj : ∀ {j₁ j₂ : Fin m₀} {r : Fin R}, r ∈ V₀ j₁ → r ∈ V₀ j₂ → j₁ = j₂ := by
    intro j₁ j₂ r ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
    by_contra hne
    have hm₁ : (Pi.single (C r 2) (1 : ℝ) : Fin N_sl.n → ℝ) ∈
        pbtcPushLinear (ι_fam_c j₁) '' (S_fam_c j₁).carrier := by
      rw [← hw₁]; exact hSurfVertMem j₁ w₁
    have hm₂ : (Pi.single (C r 2) (1 : ℝ) : Fin N_sl.n → ℝ) ∈
        pbtcPushLinear (ι_fam_c j₂) '' (S_fam_c j₂).carrier := by
      rw [← hw₂]; exact hSurfVertMem j₂ w₂
    exact Set.disjoint_left.mp (hExt.2.1 j₁ j₂ hne) hm₁ hm₂

  have hVcut_disj : ∀ {j₁ j₂ : Fin m₀} {v' : Fin N_sl.n},
      v' ∈ V_cut j₁ → v' ∈ V_cut j₂ → j₁ = j₂ := by
    intro j₁ j₂ v' ⟨r₁, m₁, hr₁, hv₁⟩ ⟨r₂, m₂, hr₂, hv₂⟩
    have hr_eq : r₁ = r₂ := (hC_inj (hv₁.symm.trans hv₂)).1
    exact hV0_disj hr₁ (hr_eq ▸ hr₂)

  have hV0_of_image : ∀ {j : Fin m₀} {f : Fin (S_fam_c j).n × Fin (S_fam_c j).n × Fin (S_fam_c j).n}
      {s : Finset (Fin N_sl.n)} {r : Fin R},
      (pbtcTriFinset f).image (ι_fam_c j) = s → C r 2 ∈ s → r ∈ V₀ j := by
    intro j f s r heq hmem
    rw [← heq] at hmem
    rcases Finset.mem_image.mp hmem with ⟨w, _, hw_eq⟩
    exact ⟨w, hw_eq⟩

  have hLvl0Tri : ∀ (s : Finset (Fin N_sl.n)),
      s.card = 3 →
      (∃ t ∈ N_sl.tets, s ⊆ zhTetFinset t) →
      (∀ x ∈ s, val_v x = c_star) →
      ∃ (j : Fin m₀) (f : Fin (S_fam_c j).n × Fin (S_fam_c j).n × Fin (S_fam_c j).n),
        f ∈ (S_fam_c j).tris ∧ (pbtcTriFinset f).image (ι_fam_c j) = s := by
    intro s hcard ht hval
    have hs_sig : zhSimplexCarrier N_sl.n s ⊆ Sigma_set := by
      intro w hw
      rcases ht with ⟨t, ht_mem, hs_sub⟩
      have hw_tet : w ∈ zhSimplexCarrier N_sl.n (zhTetFinset t) :=
        ⟨hw.1, hw.2.1, fun i hi => hw.2.2 i (fun his => hi (hs_sub his))⟩
      refine ⟨⟨t, ht_mem, hw_tet⟩, ?_⟩
      have hdiff := hSimp_eval_diff s w c_star hw
      have hsum0 : ∑ j ∈ s, (val_v j - c_star) * w j = 0 :=
        Finset.sum_eq_zero (fun j hj => by rw [hval j hj, sub_self, zero_mul])
      linarith
    have hmem_flat := (hExt.2.2.2 s).mpr ⟨hcard, ht, hs_sig⟩
    rcases List.mem_flatMap.mp hmem_flat with ⟨j, _, hmem_map⟩
    rcases List.mem_map.mp hmem_map with ⟨f, hf_mem, hf_eq⟩
    exact ⟨j, f, hf_mem, hf_eq⟩

  have hMonoTet : ∀ {t' : Fin N_sl.n × Fin N_sl.n × Fin N_sl.n × Fin N_sl.n},
      t' ∈ N_sl.tets →
      ∀ {r₁ r₂ : Fin R} {m₁ m₂ : Fin 5} {j : Fin m₀},
        C r₁ m₁ ∈ zhTetFinset t' → C r₂ m₂ ∈ zhTetFinset t' → r₁ ∈ V₀ j → r₂ ∈ V₀ j := by
    intro t' ht' r₁ r₂ m₁ m₂ j h1 h2 hr1_j
    obtain ⟨s₁, s₂, hc1, hc2, ht1, ht2, hval12, hmem1, hmem2, ⟨x₀, hx₀⟩⟩ :=
      hLink2 t' ht' r₁ r₂ m₁ m₂ h1 h2
    have hval1 : ∀ x ∈ s₁, val_v x = c_star :=
      fun x hx => hval12 x (Finset.mem_union_left s₂ hx)
    have hval2 : ∀ x ∈ s₂, val_v x = c_star :=
      fun x hx => hval12 x (Finset.mem_union_right s₁ hx)
    obtain ⟨j₁, f₁, _, hs₁_eq⟩ := hLvl0Tri s₁ hc1 ht1 hval1
    obtain ⟨j₂, f₂, _, hs₂_eq⟩ := hLvl0Tri s₂ hc2 ht2 hval2
    have hx₀_s₁ : x₀ ∈ s₁ := (Finset.mem_inter.mp hx₀).1
    have hx₀_s₂ : x₀ ∈ s₂ := (Finset.mem_inter.mp hx₀).2
    have hc2_eq : c_star = c_star + (((2 : Fin 5).val : ℝ) - 2) * ε_star := by norm_num
    have hx₀_val : val_v x₀ = c_star + (((2 : Fin 5).val : ℝ) - 2) * ε_star := by
      rw [← hc2_eq]; exact hval1 x₀ hx₀_s₁
    obtain ⟨r₀, rfl⟩ := (hCutLevelIff x₀ 2).mp hx₀_val
    have hr₀_1 : r₀ ∈ V₀ j₁ := hV0_of_image hs₁_eq hx₀_s₁
    have hr₀_2 : r₀ ∈ V₀ j₂ := hV0_of_image hs₂_eq hx₀_s₂
    have hj12 : j₁ = j₂ := hV0_disj hr₀_1 hr₀_2
    have hr1_j1 : r₁ ∈ V₀ j₁ := hV0_of_image hs₁_eq hmem1
    have hjj1 : j = j₁ := hV0_disj hr1_j hr1_j1
    have hr2_j2 : r₂ ∈ V₀ j₂ := hV0_of_image hs₂_eq hmem2
    rwa [hjj1, hj12]

  
  have hOrigZeroBand : ∀ {z : Fin N_sl.n → ℝ},
      z ∈ N_sl.carrier → h_sl z ∈ Set.Icc (-2 : ℝ) 2 → ∀ v : Fin M.n, z (O v) = 0 := by
    intro z ⟨t', ht', hz_simp⟩ ⟨hh_lo, hh_hi⟩ v
    have heval_lo : c_star - 2 * ε_star ≤ pecsLinEval u (π_sl z) := by
      have := (hLe_hsl_iff z (-2)).mp hh_lo
      linarith
    have heval_hi : pecsLinEval u (π_sl z) ≤ c_star + 2 * ε_star := by
      have := (hHsl_le_iff z 2).mp hh_hi
      linarith
    by_cases hmem : O v ∈ zhTetFinset t'
    · by_contra hne
      have hz_pos : 0 < z (O v) := lt_of_le_of_ne (hz_simp.1 (O v)) (Ne.symm hne)
      rcases hOrigIso t' ht' v hmem with ⟨huv_lt, hAll_le⟩ | ⟨huv_gt, hAll_ge⟩
      · have hdiff := hSimp_eval_diff (zhTetFinset t') z (c_star - 2 * ε_star) hz_simp
        have hsum_neg : ∑ j ∈ zhTetFinset t', ((c_star - 2 * ε_star) - val_v j) * z j =
            (c_star - 2 * ε_star) - pecsLinEval u (π_sl z) := by
          calc ∑ j ∈ zhTetFinset t', ((c_star - 2 * ε_star) - val_v j) * z j
              = - ∑ j ∈ zhTetFinset t', (val_v j - (c_star - 2 * ε_star)) * z j := by
                rw [← Finset.sum_neg_distrib]
                exact Finset.sum_congr rfl (fun j _ => by ring)
            _ = (c_star - 2 * ε_star) - pecsLinEval u (π_sl z) := by linarith
        have hsingle : ((c_star - 2 * ε_star) - val_v (O v)) * z (O v) ≤
            (c_star - 2 * ε_star) - pecsLinEval u (π_sl z) := by
          rw [← hsum_neg]
          exact Finset.single_le_sum
            (f := fun j => ((c_star - 2 * ε_star) - val_v j) * z j)
            (fun j hj => mul_nonneg (by linarith [hAll_le j hj]) (hz_simp.1 j)) hmem
        rw [hVal_O v] at hsingle
        have hpos_prod : 0 < ((c_star - 2 * ε_star) - u v) * z (O v) :=
          mul_pos (by linarith) hz_pos
        linarith
      · have hdiff := hSimp_eval_diff (zhTetFinset t') z (c_star + 2 * ε_star) hz_simp
        have hsingle : (val_v (O v) - (c_star + 2 * ε_star)) * z (O v) ≤
            pecsLinEval u (π_sl z) - (c_star + 2 * ε_star) := by
          rw [hdiff]
          exact Finset.single_le_sum
            (f := fun j => (val_v j - (c_star + 2 * ε_star)) * z j)
            (fun j hj => mul_nonneg (by linarith [hAll_ge j hj]) (hz_simp.1 j)) hmem
        rw [hVal_O v] at hsingle
        have hpos_prod : 0 < (u v - (c_star + 2 * ε_star)) * z (O v) :=
          mul_pos (by linarith) hz_pos
        linarith
    · exact hz_simp.2.2 (O v) hmem

  have hSlabChoice : ∀ s ∈ Set.Icc (-2 : ℝ) 2,
      ∃ m : Fin 4, s ∈ Set.Icc ((m.val : ℝ) - 2) ((m.val : ℝ) - 1) := by
    intro s ⟨hlo, hhi⟩
    by_cases hs1 : s ≤ -1
    · exact ⟨⟨0, by omega⟩, by dsimp only; norm_num; linarith, by dsimp only; norm_num; linarith⟩
    · by_cases hs2 : s ≤ 0
      · exact ⟨⟨1, by omega⟩, by dsimp only; norm_num; linarith, by dsimp only; norm_num; linarith⟩
      · by_cases hs3 : s ≤ 1
        · exact ⟨⟨2, by omega⟩, by dsimp only; norm_num; linarith, by dsimp only; norm_num; linarith⟩
        · exact ⟨⟨3, by omega⟩, by dsimp only; norm_num; linarith, by dsimp only; norm_num; linarith⟩

  have hPrismVertsVcut : ∀ {j : Fin m₀} {r₀ r₁ r₂ : Fin R} (m : Fin 4) (posPar : Bool)
      {tp : Fin N_sl.n × Fin N_sl.n × Fin N_sl.n × Fin N_sl.n},
      r₀ ∈ V₀ j → r₁ ∈ V₀ j → r₂ ∈ V₀ j →
      tp ∈ kstPrism3
        (C r₀ ⟨m.val, by omega⟩, C r₁ ⟨m.val, by omega⟩, C r₂ ⟨m.val, by omega⟩)
        (C r₀ ⟨m.val + 1, by omega⟩, C r₁ ⟨m.val + 1, by omega⟩, C r₂ ⟨m.val + 1, by omega⟩)
        posPar →
      ∀ v' ∈ zhTetFinset tp, v' ∈ V_cut j := by
    intro j r₀ r₁ r₂ m posPar tp hr₀ hr₁ hr₂ htp v' hv'
    rcases hPrism_sub _ _ posPar htp v' hv' with h | h | h | h | h | h
    · exact ⟨r₀, ⟨m.val, by omega⟩, hr₀, h⟩
    · exact ⟨r₁, ⟨m.val, by omega⟩, hr₁, h⟩
    · exact ⟨r₂, ⟨m.val, by omega⟩, hr₂, h⟩
    · exact ⟨r₀, ⟨m.val + 1, by omega⟩, hr₀, h⟩
    · exact ⟨r₁, ⟨m.val + 1, by omega⟩, hr₁, h⟩
    · exact ⟨r₂, ⟨m.val + 1, by omega⟩, hr₂, h⟩

  have hBicMemIff : ∀ (j : Fin m₀) {I : Set ℝ}, I ⊆ Set.Icc (-2 : ℝ) 2 →
      ∀ z : Fin N_sl.n → ℝ,
        z ∈ bic_fam_c j '' ((S_fam_c j).carrier ×ˢ I) ↔
          z ∈ N_sl.carrier ∧ (∀ v' : Fin N_sl.n, z v' ≠ 0 → v' ∈ V_cut j) ∧ h_sl z ∈ I := by
    intro j I hI z
    constructor
    · rintro ⟨⟨u_s, s⟩, ⟨hu_s, hs_I⟩, rfl⟩
      have hs_icc : s ∈ Set.Icc (-2 : ℝ) 2 := hI hs_I
      have heval : pecsLinEval u (π_sl (bic_fam_c j (u_s, s))) = c_star + s * ε_star :=
        (((hBicFam j).2.1 u_s hu_s).2 s hs_icc).1
      have hhsl_eq : h_sl (bic_fam_c j (u_s, s)) = s :=
        (hHsl_eq_iff (bic_fam_c j (u_s, s)) s).mpr heval
      rcases hu_s with ⟨f, hf_mem, hu_simp⟩
      let s₀ : Finset (Fin N_sl.n) := (pbtcTriFinset f).image (ι_fam_c j)
      have hs₀_card : s₀.card = 3 := by
        dsimp only [s₀]
        rw [Finset.card_image_of_injective _ (hExt.1 j).2.2.1]
        exact (hExt.1 j).1.2.2.1 f hf_mem
      have hs₀_tet : ∃ t₀ ∈ N_sl.tets, s₀ ⊆ zhTetFinset t₀ := (hExt.1 j).2.2.2 f hf_mem
      have hs₀_val : ∀ x ∈ s₀, val_v x = c_star := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨w, _, rfl⟩
        exact hSurfVertSigma j w
      obtain ⟨r₀, r₁, r₂, hr01, hr12, hs₀_eq, hPrism_m⟩ :=
        hTri2Prism s₀ hs₀_card hs₀_tet hs₀_val
      have hr₀_j : r₀ ∈ V₀ j := hV0_of_image hs₀_eq (hMemTri3_iff.mpr (Or.inl rfl))
      have hr₁_j : r₁ ∈ V₀ j := hV0_of_image hs₀_eq (hMemTri3_iff.mpr (Or.inr (Or.inl rfl)))
      have hr₂_j : r₂ ∈ V₀ j := hV0_of_image hs₀_eq (hMemTri3_iff.mpr (Or.inr (Or.inr rfl)))
      obtain ⟨m, hs_slab⟩ := hSlabChoice s hs_icc
      obtain ⟨posPar, htp_tets⟩ := hPrism_m m
      have hz_img : bic_fam_c j (u_s, s) ∈
          bic_fam_c j '' (zhSimplexCarrier (S_fam_c j).n (pbtcTriFinset f) ×ˢ
            Set.Icc ((m.val : ℝ) - 2) ((m.val : ℝ) - 1)) :=
        ⟨(u_s, s), ⟨hu_simp, hs_slab⟩, rfl⟩
      rw [(hBicFam j).2.2.2 f hf_mem r₀ r₁ r₂ m posPar hr01 hr12 hs₀_eq] at hz_img
      simp only [Set.mem_iUnion] at hz_img
      rcases hz_img with ⟨tp, htp_mem, hz_tp⟩
      refine ⟨⟨tp, htp_tets tp htp_mem, hz_tp⟩, ?_, by rw [hhsl_eq]; exact hs_I⟩
      intro v' hzv'
      have hv'_tp : v' ∈ zhTetFinset tp := by
        by_contra hnot
        exact hzv' (hz_tp.2.2 v' hnot)
      exact hPrismVertsVcut m posPar hr₀_j hr₁_j hr₂_j htp_mem v' hv'_tp
    · rintro ⟨hz_carr, hz_supp, hz_I⟩
      have hz_O : ∀ v : Fin M.n, z (O v) = 0 := hOrigZeroBand hz_carr (hI hz_I)
      obtain ⟨r₀, r₁, r₂, m, posPar, hr01, hr12, ht₀, tp, htp_mem, hz_tp⟩ :=
        hCollarCover z hz_carr hz_O
      let s₀ : Finset (Fin N_sl.n) := {C r₀ 2, C r₁ 2, C r₂ 2}
      have hs₀_card : s₀.card = 3 := hTriCard3 hr01 hr12
      have hs₀_val : ∀ x ∈ s₀, val_v x = c_star := by
        intro x hx
        rcases hMemTri3_iff.mp hx with rfl | rfl | rfl <;>
          · rw [hVal_C _ 2]; norm_num
      obtain ⟨j', f, hf_mem, hs₀_eq⟩ := hLvl0Tri s₀ hs₀_card ht₀ hs₀_val
      have hr₀_j' : r₀ ∈ V₀ j' := hV0_of_image hs₀_eq (hMemTri3_iff.mpr (Or.inl rfl))
      have hr₁_j' : r₁ ∈ V₀ j' := hV0_of_image hs₀_eq (hMemTri3_iff.mpr (Or.inr (Or.inl rfl)))
      have hr₂_j' : r₂ ∈ V₀ j' := hV0_of_image hs₀_eq (hMemTri3_iff.mpr (Or.inr (Or.inr rfl)))
      have hsum_ne : ∑ v' : Fin N_sl.n, z v' ≠ 0 := by rw [hz_tp.2.1]; norm_num
      obtain ⟨v'₀, _, hzv'₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
      have hv'₀_tp : v'₀ ∈ zhTetFinset tp := by
        by_contra hnot
        exact hzv'₀ (hz_tp.2.2 v'₀ hnot)
      have hv'₀_j' : v'₀ ∈ V_cut j' :=
        hPrismVertsVcut m posPar hr₀_j' hr₁_j' hr₂_j' htp_mem v'₀ hv'₀_tp
      have hv'₀_j : v'₀ ∈ V_cut j := hz_supp v'₀ hzv'₀
      have hjj' : j' = j := hVcut_disj hv'₀_j' hv'₀_j
      subst hjj'
      have hz_union : z ∈ ⋃ tp' ∈ kstPrism3
          (C r₀ ⟨m.val, by omega⟩, C r₁ ⟨m.val, by omega⟩, C r₂ ⟨m.val, by omega⟩)
          (C r₀ ⟨m.val + 1, by omega⟩, C r₁ ⟨m.val + 1, by omega⟩, C r₂ ⟨m.val + 1, by omega⟩)
          posPar, zhSimplexCarrier N_sl.n (zhTetFinset tp') :=
        Set.mem_iUnion.mpr ⟨tp, Set.mem_iUnion.mpr ⟨htp_mem, hz_tp⟩⟩
      rw [← (hBicFam j').2.2.2 f hf_mem r₀ r₁ r₂ m posPar hr01 hr12 hs₀_eq] at hz_union
      rcases hz_union with ⟨⟨u_s, s⟩, ⟨hu_simp, hs_slab⟩, hbic_eq⟩
      have hu_carr : u_s ∈ (S_fam_c j').carrier := ⟨f, hf_mem, hu_simp⟩
      have hs_icc : s ∈ Set.Icc (-2 : ℝ) 2 := by
        have hm_lo : (0 : ℝ) ≤ (m.val : ℝ) := Nat.cast_nonneg _
        have hm_hi : (m.val : ℝ) ≤ 3 := by
          have hlt : m.val ≤ 3 := by omega
          exact_mod_cast hlt
        exact ⟨by linarith [hs_slab.1], by linarith [hs_slab.2]⟩
      have heval := (((hBicFam j').2.1 u_s hu_carr).2 s hs_icc).1
      rw [hbic_eq] at heval
      have hs_eq : h_sl z = s := (hHsl_eq_iff z s).mpr heval
      exact ⟨(u_s, s), ⟨hu_carr, hs_eq ▸ hz_I⟩, hbic_eq⟩

  have hBandCover : ∀ {I : Set ℝ}, I ⊆ Set.Icc (-2 : ℝ) 2 →
      ∀ {z : Fin N_sl.n → ℝ}, z ∈ N_sl.carrier → h_sl z ∈ I →
        ∃ j : Fin m₀, z ∈ bic_fam_c j '' ((S_fam_c j).carrier ×ˢ I) := by
    intro I hI z hz_carr hz_I
    have hz_O : ∀ v : Fin M.n, z (O v) = 0 := hOrigZeroBand hz_carr (hI hz_I)
    obtain ⟨r₀, r₁, r₂, m, posPar, hr01, hr12, ht₀, tp, htp_mem, hz_tp⟩ :=
      hCollarCover z hz_carr hz_O
    let s₀ : Finset (Fin N_sl.n) := {C r₀ 2, C r₁ 2, C r₂ 2}
    have hs₀_card : s₀.card = 3 := hTriCard3 hr01 hr12
    have hs₀_val : ∀ x ∈ s₀, val_v x = c_star := by
      intro x hx
      rcases hMemTri3_iff.mp hx with rfl | rfl | rfl <;>
        · rw [hVal_C _ 2]; norm_num
    obtain ⟨j, f, _, hs₀_eq⟩ := hLvl0Tri s₀ hs₀_card ht₀ hs₀_val
    have hr₀_j : r₀ ∈ V₀ j := hV0_of_image hs₀_eq (hMemTri3_iff.mpr (Or.inl rfl))
    have hr₁_j : r₁ ∈ V₀ j := hV0_of_image hs₀_eq (hMemTri3_iff.mpr (Or.inr (Or.inl rfl)))
    have hr₂_j : r₂ ∈ V₀ j := hV0_of_image hs₀_eq (hMemTri3_iff.mpr (Or.inr (Or.inr rfl)))
    refine ⟨j, (hBicMemIff j hI z).mpr ⟨hz_carr, ?_, hz_I⟩⟩
    intro v' hzv'
    have hv'_tp : v' ∈ zhTetFinset tp := by
      by_contra hnot
      exact hzv' (hz_tp.2.2 v' hnot)
    exact hPrismVertsVcut m posPar hr₀_j hr₁_j hr₂_j htp_mem v' hv'_tp

  
  let O_in : Set (Fin N_sl.n → ℝ) := {z | pecsLinEval u (π_sl z) < c_star}
  let O_out : Set (Fin N_sl.n → ℝ) := {z | c_star < pecsLinEval u (π_sl z)}
  let U_in_c : Set (Fin N_sl.n → ℝ) := O_in ∩ N_sl.carrier
  let U_out_c : Set (Fin N_sl.n → ℝ) := O_out ∩ N_sl.carrier

  have hBdry_sub_carr : N_sl.bdryCarrier ⊆ N_sl.carrier := by
    rintro z ⟨f, ⟨_, hlen⟩, hz_f⟩
    have hpos : 0 < (N_sl.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length := by
      omega
    obtain ⟨t, ht_filt⟩ := List.exists_mem_of_length_pos hpos
    rcases List.mem_filter.mp ht_filt with ⟨ht_mem, hdec⟩
    have hf_sub : f ⊆ zhTetFinset t := of_decide_eq_true hdec
    exact ⟨t, ht_mem, ⟨hz_f.1, hz_f.2.1, fun i hi => hz_f.2.2 i (fun hif => hi (hf_sub hif))⟩⟩

  have hCollar_disj : ∀ (j₁ j₂ : Fin m₀), j₁ ≠ j₂ →
      Disjoint (bic_fam_c j₁ '' ((S_fam_c j₁).carrier ×ˢ Set.Icc (-2 : ℝ) 2))
               (bic_fam_c j₂ '' ((S_fam_c j₂).carrier ×ˢ Set.Icc (-2 : ℝ) 2)) := by
    intro j₁ j₂ hne
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨⟨_, _, hz_simp⟩, hsupp₁, _⟩ := (hBicMemIff j₁ Set.Subset.rfl z).mp hz₁
    obtain ⟨_, hsupp₂, _⟩ := (hBicMemIff j₂ Set.Subset.rfl z).mp hz₂
    have hsum_ne : ∑ v' : Fin N_sl.n, z v' ≠ 0 := by rw [hz_simp.2.1]; norm_num
    obtain ⟨v'₀, _, hzv'₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    exact hne (hVcut_disj (hsupp₁ v'₀ hzv'₀) (hsupp₂ v'₀ hzv'₀))

  have hLevel3Choice : ∀ s₀ ∈ ({(-1 : ℝ), 0, 1} : Set ℝ),
      (-1 ≤ s₀ ∧ s₀ ≤ 1) ∧
      ∃ m_s : Fin 5, m_s.val ∈ ({1, 2, 3} : Set ℕ) ∧
        1 ≤ m_s.val ∧ m_s.val ≤ 3 ∧ ((m_s.val : ℝ) - 2) = s₀ := by
    intro s₀ hs₀
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs₀
    rcases hs₀ with rfl | rfl | rfl
    · refine ⟨⟨by norm_num, by norm_num⟩, ⟨1, by omega⟩, ?_, by dsimp; omega, by dsimp; omega, by dsimp; norm_num⟩
      simp
    · refine ⟨⟨by norm_num, by norm_num⟩, ⟨2, by omega⟩, ?_, by dsimp; omega, by dsimp; omega, by dsimp; norm_num⟩
      simp
    · refine ⟨⟨by norm_num, by norm_num⟩, ⟨3, by omega⟩, ?_, by dsimp; omega, by dsimp; omega, by dsimp; norm_num⟩
      simp

  have hOpenBicIso : ∀ (j : Fin m₀) (r_b : ℝ), r_b ≤ 2 →
      ∃ O_bic : Set (Fin N_sl.n → ℝ), IsOpen O_bic ∧
        O_bic ∩ N_sl.carrier = bic_fam_c j '' ((S_fam_c j).carrier ×ˢ Set.Ioo (-r_b) r_b) := by
    intro j r_b hrb_le2
    have hIoo_sub : Set.Ioo (-r_b) r_b ⊆ Set.Icc (-2 : ℝ) 2 :=
      fun _ hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    let O_bic : Set (Fin N_sl.n → ℝ) :=
      ({z : Fin N_sl.n → ℝ | -r_b < h_sl z} ∩ {z : Fin N_sl.n → ℝ | h_sl z < r_b}) \
        ⋃ j' ∈ (Finset.univ : Finset (Fin m₀)).erase j,
          bic_fam_c j' '' ((S_fam_c j').carrier ×ˢ Set.Icc (-2 : ℝ) 2)
    have hOpen : IsOpen O_bic :=
      ((isOpen_lt continuous_const hCont_hsl).inter (isOpen_lt hCont_hsl continuous_const)).sdiff
        (isClosed_biUnion_finset (fun j' _ => hCollar_closed j'))
    refine ⟨O_bic, hOpen, ?_⟩
    ext z
    constructor
    · rintro ⟨⟨⟨hlo, hhi⟩, hnot_other⟩, hz_carr⟩
      obtain ⟨j₀, hz_j₀⟩ := hBandCover hIoo_sub hz_carr ⟨hlo, hhi⟩
      by_cases hjj₀ : j₀ = j
      · rwa [← hjj₀]
      · exfalso
        apply hnot_other
        refine Set.mem_iUnion.mpr ⟨j₀, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
        · exact Finset.mem_erase.mpr ⟨hjj₀, Finset.mem_univ j₀⟩
        · exact Set.image_mono (Set.prod_mono_right hIoo_sub) hz_j₀
    · intro hz_bic
      have hz_props := (hBicMemIff j hIoo_sub z).mp hz_bic
      refine ⟨⟨hz_props.2.2, ?_⟩, hz_props.1⟩
      intro hmem_other
      simp only [Set.mem_iUnion] at hmem_other
      rcases hmem_other with ⟨j', hj'_er, hz_j'⟩
      have hne : j' ≠ j := (Finset.mem_erase.mp hj'_er).1
      have hz_j_icc : z ∈ bic_fam_c j '' ((S_fam_c j).carrier ×ˢ Set.Icc (-2 : ℝ) 2) :=
        Set.image_mono (Set.prod_mono_right hIoo_sub) hz_bic
      exact Set.disjoint_left.mp (hCollar_disj j j' hne.symm) hz_j_icc hz_j'

  have hSep_c : IsPECSSepBicollaredSurf N_sl (π_sl ⁻¹' B_in ∩ N_sl.carrier)
      (π_sl ⁻¹' B_out ∩ N_sl.carrier) m₀ S_fam_c ι_fam_c bic_fam_c U_in_c U_out_c := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hCollar_disj, ?_⟩
    
    · exact (hClosed_Bin.preimage hCont_π).inter hCarr_closed
    
    · exact (hClosed_Bout.preimage hCont_π).inter hCarr_closed
    
    · rw [Set.disjoint_left]
      intro z hz₁ hz₂
      exact Set.disjoint_left.mp hDisj_B hz₁.1 hz₂.1
    
    · ext z
      constructor
      · intro hz_u
        have hzc : z ∈ N_sl.carrier ∧ π_sl z ∈ B_in ∪ B_out := by
          rcases hz_u with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h2, Or.inl h1⟩
          · exact ⟨h2, Or.inr h1⟩
        rcases hzc with ⟨hzc, hπz⟩
        rw [hUnion_B, ← hBdry] at hπz
        rcases hπz with ⟨z₂, hz₂_b, heq⟩
        have hz_eq : z = z₂ := hInj hzc (hBdry_sub_carr hz₂_b) heq.symm
        rwa [hz_eq]
      · intro hz_b
        have hzc : z ∈ N_sl.carrier := hBdry_sub_carr hz_b
        have hπz : π_sl z ∈ M.bdryCarrier := by rw [← hBdry]; exact ⟨z, hz_b, rfl⟩
        rw [← hUnion_B] at hπz
        rcases hπz with h_in | h_out
        · exact Or.inl ⟨h_in, hzc⟩
        · exact Or.inr ⟨h_out, hzc⟩
    
    · exact ⟨O_in, O_out, isOpen_lt hCont_eval continuous_const,
        isOpen_lt continuous_const hCont_eval, rfl, rfl⟩
    
    · rw [Set.disjoint_left]
      intro z hz₁ hz₂
      have hlt1 : pecsLinEval u (π_sl z) < c_star := hz₁.1
      have hlt2 : c_star < pecsLinEval u (π_sl z) := hz₂.1
      linarith
    
    · rw [hExt.2.2.1]
      ext z
      simp only [U_in_c, U_out_c, O_in, O_out, Sigma_set, Set.mem_diff, Set.mem_setOf_eq,
        Set.mem_union, Set.mem_inter_iff]
      constructor
      · rintro ⟨hzc, hnot⟩
        have hne : pecsLinEval u (π_sl z) ≠ c_star := fun heq => hnot ⟨hzc, heq⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hlt, hzc⟩
        · exact Or.inr ⟨hgt, hzc⟩
      · rintro (⟨hlt, hzc⟩ | ⟨hgt, hzc⟩)
        · exact ⟨hzc, fun ⟨_, heq⟩ => (ne_of_lt hlt) heq⟩
        · exact ⟨hzc, fun ⟨_, heq⟩ => (ne_of_gt hgt) heq⟩
    
    · rintro z ⟨hz_in, hzc⟩
      refine ⟨?_, hzc⟩
      change pecsLinEval u (π_sl z) < c_star
      linarith [hEval_Bin (π_sl z) hz_in, hε]
    
    · rintro z ⟨hz_out, hzc⟩
      refine ⟨?_, hzc⟩
      change c_star < pecsLinEval u (π_sl z)
      linarith [hEval_Bout (π_sl z) hz_out, hε]
    
    · intro j
      refine ⟨(hExt.1 j).1, (hExt.1 j).2.1, (hExt.1 j).2.2.1, (hExt.1 j).2.2.2,
        (hBicFam j).1.continuousOn, ?_, ?_,
        fun u_s hu_s => ((hBicFam j).2.1 u_s hu_s).1,
        hOpenBicIso j 1 (by norm_num), hOpenBicIso j 2 (by norm_num),
        (hBicFam j).2.2.1, ?_⟩
      
      · rintro ⟨u₁, s₁⟩ ⟨hu₁, hs₁⟩ ⟨u₂, s₂⟩ ⟨hu₂, hs₂⟩ heq
        have hs₁_rec := (((hBicFam j).2.1 u₁ hu₁).2 s₁ hs₁).2.2
        have hs₂_rec := (((hBicFam j).2.1 u₂ hu₂).2 s₂ hs₂).2.2
        have hs_eq : s₁ = s₂ := by rw [← hs₁_rec, ← hs₂_rec, heq]
        have hu_eq : u₁ = u₂ := by
          funext w
          obtain ⟨r_w, hr_w⟩ := hSurfVertCut j w
          have h1 := (((hBicFam j).2.1 u₁ hu₁).2 s₁ hs₁).2.1 r_w
          have h2 := (((hBicFam j).2.1 u₂ hu₂).2 s₂ hs₂).2.1 r_w
          have hp1 : (pbtcPushLinear (ι_fam_c j) u₁) (C r_w 2) = u₁ w := by
            rw [← hr_w]; exact hPush_apply_inj (hExt.1 j).2.2.1 u₁ w
          have hp2 : (pbtcPushLinear (ι_fam_c j) u₂) (C r_w 2) = u₂ w := by
            rw [← hr_w]; exact hPush_apply_inj (hExt.1 j).2.2.1 u₂ w
          rw [← hp1, ← h1, heq, h2, hp2]
        exact Prod.ext hu_eq hs_eq
      
      · rintro ⟨u_s, s⟩ ⟨hu_s, hs⟩
        have hz_bic : bic_fam_c j (u_s, s) ∈
            bic_fam_c j '' ((S_fam_c j).carrier ×ˢ Set.Icc (-2 : ℝ) 2) :=
          ⟨(u_s, s), ⟨hu_s, hs⟩, rfl⟩
        have hz_carr : bic_fam_c j (u_s, s) ∈ N_sl.carrier :=
          ((hBicMemIff j Set.Subset.rfl _).mp hz_bic).1
        refine ⟨hz_carr, fun hz_bdry => ?_⟩
        have hπ_bdry : π_sl (bic_fam_c j (u_s, s)) ∈ M.bdryCarrier := by
          rw [← hBdry]; exact ⟨bic_fam_c j (u_s, s), hz_bdry, rfl⟩
        rw [← hUnion_B] at hπ_bdry
        have heval := (((hBicFam j).2.1 u_s hu_s).2 s hs).1
        have hs_lo : -2 * ε_star ≤ s * ε_star := by nlinarith [hs.1, hε]
        have hs_hi : s * ε_star ≤ 2 * ε_star := by nlinarith [hs.2, hε]
        rcases hπ_bdry with hBin | hBout
        · linarith [hEval_Bin _ hBin]
        · linarith [hEval_Bout _ hBout]
      
      · intro s₀ hs₀
        obtain ⟨⟨hs₀_lo, hs₀_hi⟩, m_s, hm_s_set, hm_s_ge1, hm_s_le3, hm_s_eq⟩ :=
          hLevel3Choice s₀ hs₀
        have hSing_sub : ({s₀} : Set ℝ) ⊆ Set.Icc (-2 : ℝ) 2 := by
          intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact ⟨by linarith, by linarith⟩
        have hBand_sub : Set.Icc (s₀ - 1) (s₀ + 1) ⊆ Set.Icc (-2 : ℝ) 2 :=
          fun _ hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hHalf_sub : Set.Icc s₀ (s₀ + 1) ⊆ Set.Icc (-2 : ℝ) 2 :=
          fun _ hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
        refine ⟨?_, ?_⟩
        
        · intro t ht
          rw [Set.disjoint_left]
          intro w ⟨hw_simp, hw_pos⟩ hw_bic
          have hw_h : h_sl w = s₀ :=
            Set.mem_singleton_iff.mp ((hBicMemIff j hSing_sub w).mp hw_bic).2.2
          have hw_eval : pecsLinEval u (π_sl w) = c_star + ((m_s.val : ℝ) - 2) * ε_star := by
            rw [hm_s_eq]; exact (hHsl_eq_iff w s₀).mp hw_h
          exact (hSignDef t ht m_s).2
            (hFaceConst ht (Finset.Subset.refl _) m_s hw_simp hw_pos hw_eval)
        
        · intro v hv_bic
          obtain ⟨_, hv_supp, hv_h⟩ := (hBicMemIff j hSing_sub (Pi.single v 1)).mp hv_bic
          have hv_h_eq : h_sl (Pi.single v (1 : ℝ)) = s₀ := Set.mem_singleton_iff.mp hv_h
          have hv_ne0 : (Pi.single v (1 : ℝ) : Fin N_sl.n → ℝ) v ≠ 0 := by simp
          obtain ⟨r, m', hr_j, hv_eq⟩ := hv_supp v hv_ne0
          have hm'_eq : m' = m_s := by
            have hhC := hHsl_C r m'
            rw [hv_eq] at hv_h_eq
            have hcast : (m'.val : ℝ) = (m_s.val : ℝ) := by linarith
            exact Fin.ext (Nat.cast_injective hcast)
          have hv_ms : v = C r m_s := hv_eq.trans (hm'_eq ▸ rfl)
          rw [hv_ms]
          have hStarProps : ∀ w ∈ N_sl.closedStar (C r m_s),
              w ∈ N_sl.carrier ∧
              (∀ v' : Fin N_sl.n, w v' ≠ 0 → v' ∈ V_cut j) ∧
              s₀ - 1 ≤ h_sl w ∧ h_sl w ≤ s₀ + 1 := by
            rintro w ⟨t', ht', hv_tet, hw_simp⟩
            have hw_carr : w ∈ N_sl.carrier := ⟨t', ht', hw_simp⟩
            have hNoOrig : ∀ v_M : Fin M.n, O v_M ∉ zhTetFinset t' := by
              intro v_M hO_tet
              have hval_C : val_v (C r m_s) = c_star + s₀ * ε_star := by
                rw [hVal_C r m_s, hm_s_eq]
              rcases hOrigIso t' ht' v_M hO_tet with ⟨_, hAll_le⟩ | ⟨_, hAll_ge⟩
              · have hle := hAll_le (C r m_s) hv_tet
                change val_v (C r m_s) ≤ c_star - 2 * ε_star at hle
                nlinarith [hε]
              · have hge := hAll_ge (C r m_s) hv_tet
                change c_star + 2 * ε_star ≤ val_v (C r m_s) at hge
                nlinarith [hε]
            have hw_supp : ∀ v' : Fin N_sl.n, w v' ≠ 0 → v' ∈ V_cut j := by
              intro v' hwv'
              have hv'_tet : v' ∈ zhTetFinset t' := by
                by_contra hnot
                exact hwv' (hw_simp.2.2 v' hnot)
              rcases hVertDich v' with ⟨r', m', rfl⟩ | ⟨v_M, rfl⟩
              · exact ⟨r', m', hMonoTet ht' hv_tet hv'_tet hr_j, rfl⟩
              · exact absurd hv'_tet (hNoOrig v_M)
            let m_lo : Fin 5 := ⟨m_s.val - 1, by omega⟩
            have hm_lo_eq : ((m_lo.val : ℝ) - 2) = s₀ - 1 := by
              dsimp only [m_lo]
              rw [Nat.cast_sub hm_s_ge1]
              norm_num
              linarith
            have hGe_lo : ∀ v' ∈ zhTetFinset t',
                c_star + ((m_lo.val : ℝ) - 2) * ε_star ≤ val_v v' := by
              have hSign_lo := (hSignDef t' ht' m_lo).1
              rcases hSign_lo with hLe | hGe
              · exfalso
                have hle_C := hLe (C r m_s) hv_tet
                change val_v (C r m_s) ≤ _ at hle_C
                rw [hVal_C r m_s, hm_s_eq, hm_lo_eq] at hle_C
                linarith [hε]
              · exact hGe
            have hw_lo : s₀ - 1 ≤ h_sl w := by
              rw [hSimp_hsl (zhTetFinset t') w hw_simp]
              calc s₀ - 1
                  = (s₀ - 1) * ∑ v' ∈ zhTetFinset t', w v' := by
                      rw [hSimp_sum_eq_one hw_simp, mul_one]
                _ = ∑ v' ∈ zhTetFinset t', (s₀ - 1) * w v' := Finset.mul_sum _ _ _
                _ ≤ ∑ v' ∈ zhTetFinset t', h_sl (Pi.single v' (1 : ℝ)) * w v' := by
                    refine Finset.sum_le_sum (fun v' hv' => mul_le_mul_of_nonneg_right ?_ (hw_simp.1 v'))
                    rw [hLe_hsl_iff, ← hm_lo_eq]
                    exact hGe_lo v' hv'
            let m_hi : Fin 5 := ⟨m_s.val + 1, by omega⟩
            have hm_hi_eq : ((m_hi.val : ℝ) - 2) = s₀ + 1 := by
              dsimp only [m_hi]
              push_cast
              linarith
            have hLe_hi : ∀ v' ∈ zhTetFinset t',
                val_v v' ≤ c_star + ((m_hi.val : ℝ) - 2) * ε_star := by
              have hSign_hi := (hSignDef t' ht' m_hi).1
              rcases hSign_hi with hLe | hGe
              · exact hLe
              · exfalso
                have hge_C := hGe (C r m_s) hv_tet
                change _ ≤ val_v (C r m_s) at hge_C
                rw [hVal_C r m_s, hm_s_eq, hm_hi_eq] at hge_C
                linarith [hε]
            have hw_hi : h_sl w ≤ s₀ + 1 := by
              rw [hSimp_hsl (zhTetFinset t') w hw_simp]
              calc ∑ v' ∈ zhTetFinset t', h_sl (Pi.single v' (1 : ℝ)) * w v'
                  ≤ ∑ v' ∈ zhTetFinset t', (s₀ + 1) * w v' := by
                    refine Finset.sum_le_sum (fun v' hv' => mul_le_mul_of_nonneg_right ?_ (hw_simp.1 v'))
                    rw [hHsl_le_iff, ← hm_hi_eq]
                    exact hLe_hi v' hv'
                _ = (s₀ + 1) * ∑ v' ∈ zhTetFinset t', w v' := (Finset.mul_sum _ _ _).symm
                _ = s₀ + 1 := by rw [hSimp_sum_eq_one hw_simp, mul_one]
            exact ⟨hw_carr, hw_supp, hw_lo, hw_hi⟩
          refine ⟨?_, ?_⟩
          · intro w hw
            obtain ⟨hw_carr, hw_supp, hw_lo, hw_hi⟩ := hStarProps w hw
            exact (hBicMemIff j hBand_sub w).mpr ⟨hw_carr, hw_supp, hw_lo, hw_hi⟩
          · obtain ⟨slicePos, hsp0, hsp_inj, hsp_z, hsp_ball⟩ :=
              hOrthoSlice r m_s hm_s_set
            refine ⟨slicePos, hsp0, hsp_inj, ?_, ?_, hsp_ball⟩
            · intro w hw
              obtain ⟨hw_carr, hw_supp, _, _⟩ := hStarProps w hw
              have hz_eq : (∑ i : Fin N_sl.n, w i • slicePos i) 2 = h_sl w - s₀ := by
                rw [hsp_z w hw, hm_s_eq]
              rw [hz_eq, hBicMemIff j hSing_sub w]
              constructor
              · intro h0
                exact ⟨hw_carr, hw_supp, Set.mem_singleton_iff.mpr (by linarith)⟩
              · rintro ⟨_, _, hh_mem⟩
                have hh_eq : h_sl w = s₀ := Set.mem_singleton_iff.mp hh_mem
                linarith
            · intro w hw
              obtain ⟨hw_carr, hw_supp, _, hw_hi⟩ := hStarProps w hw
              have hz_eq : (∑ i : Fin N_sl.n, w i • slicePos i) 2 = h_sl w - s₀ := by
                rw [hsp_z w hw, hm_s_eq]
              rw [hz_eq, hBicMemIff j hHalf_sub w]
              constructor
              · intro hge0
                exact ⟨hw_carr, hw_supp, by linarith, hw_hi⟩
              · rintro ⟨_, _, hh_lo, _⟩
                linarith
    
    · intro j
      left
      intro u_s hu_s
      constructor
      · intro s ⟨hs_lo, hs_lt0⟩
        have hs_icc : s ∈ Set.Icc (-2 : ℝ) 2 := ⟨hs_lo, by linarith⟩
        have hz_bic : bic_fam_c j (u_s, s) ∈
            bic_fam_c j '' ((S_fam_c j).carrier ×ˢ Set.Icc (-2 : ℝ) 2) :=
          ⟨(u_s, s), ⟨hu_s, hs_icc⟩, rfl⟩
        have hz_carr : bic_fam_c j (u_s, s) ∈ N_sl.carrier :=
          ((hBicMemIff j Set.Subset.rfl _).mp hz_bic).1
        have heval := (((hBicFam j).2.1 u_s hu_s).2 s hs_icc).1
        exact ⟨show pecsLinEval u (π_sl (bic_fam_c j (u_s, s))) < c_star by nlinarith [hε], hz_carr⟩
      · intro s ⟨hs_gt0, hs_hi⟩
        have hs_icc : s ∈ Set.Icc (-2 : ℝ) 2 := ⟨by linarith, hs_hi⟩
        have hz_bic : bic_fam_c j (u_s, s) ∈
            bic_fam_c j '' ((S_fam_c j).carrier ×ˢ Set.Icc (-2 : ℝ) 2) :=
          ⟨(u_s, s), ⟨hu_s, hs_icc⟩, rfl⟩
        have hz_carr : bic_fam_c j (u_s, s) ∈ N_sl.carrier :=
          ((hBicMemIff j Set.Subset.rfl _).mp hz_bic).1
        have heval := (((hBicFam j).2.1 u_s hu_s).2 s hs_icc).1
        exact ⟨show c_star < pecsLinEval u (π_sl (bic_fam_c j (u_s, s))) by nlinarith [hε], hz_carr⟩

  
  have hSubcomp_c : ∀ j : Fin m₀, ∀ s₀ ∈ ({(-1 : ℝ), 0, 1} : Set ℝ),
      ∀ t_sl ∈ N_sl.tets, ∀ σ ⊆ zhTetFinset t_sl, σ.Nonempty →
        ({z ∈ zhSimplexCarrier N_sl.n σ | ∀ v ∈ σ, 0 < z v} ∩
          bic_fam_c j '' ((S_fam_c j).carrier ×ˢ {s₀})).Nonempty →
        zhSimplexCarrier N_sl.n σ ⊆ bic_fam_c j '' ((S_fam_c j).carrier ×ˢ {s₀}) := by
    intro j s₀ hs₀ t_sl ht_sl σ hσ_sub _ ⟨z₀, ⟨hz₀_simp, hz₀_pos⟩, hz₀_bic⟩
    obtain ⟨⟨hs₀_lo, hs₀_hi⟩, m_s, _, _, _, hm_s_eq⟩ := hLevel3Choice s₀ hs₀
    have hSing_sub : ({s₀} : Set ℝ) ⊆ Set.Icc (-2 : ℝ) 2 := by
      intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact ⟨by linarith, by linarith⟩
    obtain ⟨_, hz₀_supp, hz₀_h⟩ := (hBicMemIff j hSing_sub z₀).mp hz₀_bic
    have hz₀_h_eq : h_sl z₀ = s₀ := Set.mem_singleton_iff.mp hz₀_h
    have hz₀_eval : pecsLinEval u (π_sl z₀) = c_star + ((m_s.val : ℝ) - 2) * ε_star := by
      rw [hm_s_eq]; exact (hHsl_eq_iff z₀ s₀).mp hz₀_h_eq
    have hσ_vcut : ∀ v' ∈ σ, v' ∈ V_cut j :=
      fun v' hv' => hz₀_supp v' (ne_of_gt (hz₀_pos v' hv'))
    have hσ_hsl : ∀ v' ∈ σ, h_sl (Pi.single v' (1 : ℝ)) = s₀ := by
      intro v' hv'
      have hval := hFaceConst ht_sl hσ_sub m_s hz₀_simp hz₀_pos hz₀_eval v' hv'
      rw [hm_s_eq] at hval
      exact (hHsl_eq_iff (Pi.single v' 1) s₀).mpr hval
    intro w hw_simp
    have hw_carr : w ∈ N_sl.carrier :=
      ⟨t_sl, ht_sl, ⟨hw_simp.1, hw_simp.2.1,
        fun i hi => hw_simp.2.2 i (fun his => hi (hσ_sub his))⟩⟩
    have hw_supp : ∀ v' : Fin N_sl.n, w v' ≠ 0 → v' ∈ V_cut j := by
      intro v' hwv'
      have hv'_σ : v' ∈ σ := by
        by_contra hnot
        exact hwv' (hw_simp.2.2 v' hnot)
      exact hσ_vcut v' hv'_σ
    have hw_h : h_sl w = s₀ := by
      rw [hSimp_hsl σ w hw_simp]
      calc ∑ v' ∈ σ, h_sl (Pi.single v' (1 : ℝ)) * w v'
          = ∑ v' ∈ σ, s₀ * w v' :=
            Finset.sum_congr rfl (fun v' hv' => by rw [hσ_hsl v' hv'])
        _ = s₀ * ∑ v' ∈ σ, w v' := (Finset.mul_sum _ _ _).symm
        _ = s₀ := by rw [hSimp_sum_eq_one hw_simp, mul_one]
    exact (hBicMemIff j hSing_sub w).mpr ⟨hw_carr, hw_supp, Set.mem_singleton_iff.mpr hw_h⟩

  exact ⟨U_in_c, U_out_c, hSep_c, hSubcomp_c⟩

