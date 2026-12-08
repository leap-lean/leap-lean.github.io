import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part067

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem fc1t_single_tet_bisect_normal_tri_and_flanking : ∀ (n₀ m : ℕ)
      (σ₀ : Fin n₀ → ℤ)
      (e_fn : Fin m → Fin n₀ × Fin n₀)
      (t : Fin n₀ × Fin n₀ × Fin n₀ × Fin n₀),
      (∀ v : Fin n₀, σ₀ v = -1 ∨ σ₀ v = 1) →
      (∀ i j : Fin m, fc1tPairFinset (e_fn i) = fc1tPairFinset (e_fn j) → i = j) →
      (∀ j : Fin m, (e_fn j).1 ≠ (e_fn j).2 ∧ σ₀ (e_fn j).1 ≠ σ₀ (e_fn j).2) →
      let localTets := fc1tIterTets m [t] e_fn
      let X₀ := fc1tSliceVerts n₀ m
      let σ_side := fc1tSideSign m σ₀
      ((∀ j : Fin m, ¬ (fc1tPairFinset (e_fn j) ⊆ zhTetFinset t)) →
        (∀ τ ∈ localTets, ¬ (zhTetFinset τ ⊆ X₀) ∧ zhTetFinset τ ∩ X₀ = ∅) ∧
        (∀ f : Finset (Fin (n₀ + m)), ¬ IsFC1tTetNormalTri e_fn t f)) ∧
      ((zhTetFinset t).card = 4 →
        (∃ j : Fin m, fc1tPairFinset (e_fn j) ⊆ zhTetFinset t) →
        (∀ u ∈ zhTetFinset t, ∀ v ∈ zhTetFinset t,
          (∃ j : Fin m, fc1tPairFinset (e_fn j) = {u, v}) ↔ σ₀ u ≠ σ₀ v) →
        (∀ τ ∈ localTets,
          ¬ (zhTetFinset τ ⊆ X₀) ∧
          (∀ v ∈ zhTetFinset τ, v ∉ X₀ → (σ_side v = -1 ∨ σ_side v = 1)) ∧
          ¬ ((∃ u ∈ zhTetFinset τ, σ_side u = -1) ∧ (∃ w ∈ zhTetFinset τ, σ_side w = 1))) ∧
        (∀ f : Finset (Fin (n₀ + m)),
          (f.card = 3 ∧ f ⊆ X₀ ∧ ∃ τ ∈ localTets, f ⊆ zhTetFinset τ) ↔
            IsFC1tTetNormalTri e_fn t f) ∧
        (∀ e : Finset (Fin (n₀ + m)), e.card = 2 → e ⊆ X₀ →
          (∃ τ ∈ localTets, e ⊆ zhTetFinset τ) →
          ∃ f : Finset (Fin (n₀ + m)), IsFC1tTetNormalTri e_fn t f ∧ e ⊆ f) ∧
        (∀ f : Finset (Fin (n₀ + m)), IsFC1tTetNormalTri e_fn t f →
          (∃ τ_neg ∈ localTets, f ⊆ zhTetFinset τ_neg ∧
            ∀ u ∈ zhTetFinset τ_neg \ f, σ_side u = -1) ∧
          (∃ τ_pos ∈ localTets, f ⊆ zhTetFinset τ_pos ∧
            ∀ u ∈ zhTetFinset τ_pos \ f, σ_side u = 1))) :=
by
  intro n₀ m σ₀ e_fn t hσ₀ he_inj he_valid
  dsimp only
  let localTets := fc1tIterTets m [t] e_fn
  let X₀ := fc1tSliceVerts n₀ m
  let σ_side := fc1tSideSign m σ₀

  
  have hMapTet4 : ∀ {m₁ m₂ : ℕ} (g : Fin m₁ → Fin m₂)
      (q : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁),
      zhTetFinset (fc1iMapTet4 g q) = (zhTetFinset q).image g := by
    intro m₁ m₂ g q
    ext x
    simp [zhTetFinset, fc1iMapTet4, eq_comm]

  have hCast0_mem : ∀ (r : ℕ) (V : Finset (Fin n₀)) (J : Finset (Fin m)) (u : Fin n₀),
      @fc1tCast0 n₀ r u ∈ fc1tsSimplexAt r V J ↔ u ∈ V := by
    intro r V J u
    simp only [fc1tsSimplexAt, Finset.mem_union, Finset.mem_image, fc1tsMidSet,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨u', hu', hEq⟩ | ⟨j, _, hj⟩)
      · have hval : (@fc1tCast0 n₀ r u').val = (@fc1tCast0 n₀ r u).val := congrArg Fin.val hEq
        have hu_eq : u' = u := Fin.ext hval
        exact hu_eq ▸ hu'
      · have hu_lt : (@fc1tCast0 n₀ r u).val < n₀ := u.isLt
        omega
    · intro hu
      exact Or.inl ⟨u, hu, rfl⟩

  have hMid_castSucc : ∀ (r : ℕ) (J : Finset (Fin m)),
      (∀ j ∈ J, j.val < r) →
      (fc1tsMidSet n₀ r J).image Fin.castSucc = fc1tsMidSet n₀ (r + 1) J := by
    intro r J hJ_lt
    ext v'
    simp only [Finset.mem_image, fc1tsMidSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, ⟨j, hj, hv⟩, rfl⟩
      exact ⟨j, hj, hv⟩
    · rintro ⟨j, hj, hv'⟩
      have hj_r : j.val < r := hJ_lt j hj
      refine ⟨⟨v'.val, by omega⟩, ⟨j, hj, hv'⟩, ?_⟩
      ext
      rfl

  have hSimplex_castSucc : ∀ (r : ℕ) (V : Finset (Fin n₀)) (J : Finset (Fin m)),
      (∀ j ∈ J, j.val < r) →
      (fc1tsSimplexAt r V J).image Fin.castSucc = fc1tsSimplexAt (r + 1) V J := by
    intro r V J hJ_lt
    simp only [fc1tsSimplexAt, Finset.image_union, Finset.image_image]
    have h1 : Fin.castSucc ∘ (@fc1tCast0 n₀ r) = @fc1tCast0 n₀ (r + 1) := by
      funext u
      ext
      rfl
    rw [h1, hMid_castSucc r J hJ_lt]

  have hSimplex_repVert : ∀ (r : ℕ) (hr1 : r + 1 ≤ m) (V : Finset (Fin n₀))
      (J : Finset (Fin m)) (q : Fin n₀),
      (∀ j ∈ J, j.val < r) → q ∈ V →
      (fc1tsSimplexAt r V J).image (fc1iRepVert (@fc1tCast0 n₀ r q)) =
        fc1tsSimplexAt (r + 1) (V.erase q) (insert ⟨r, Nat.lt_of_succ_le hr1⟩ J) := by
    intro r hr1 V J q hJ_lt hq
    let j_r : Fin m := ⟨r, Nat.lt_of_succ_le hr1⟩
    have hV_eq : V = insert q (V.erase q) := (Finset.insert_erase hq).symm
    have hLHS : fc1tsSimplexAt r V J =
        insert (@fc1tCast0 n₀ r q)
          ((V.erase q).image (@fc1tCast0 n₀ r) ∪ fc1tsMidSet n₀ r J) := by
      unfold fc1tsSimplexAt
      conv_lhs => rw [hV_eq]
      rw [Finset.image_insert, Finset.insert_union]
    rw [hLHS, Finset.image_insert, Finset.image_union, Finset.image_image]
    have hHead : fc1iRepVert (@fc1tCast0 n₀ r q) (@fc1tCast0 n₀ r q) = Fin.last (n₀ + r) := by
      simp [fc1iRepVert]
    have hEraseImg : (V.erase q).image (fc1iRepVert (@fc1tCast0 n₀ r q) ∘ @fc1tCast0 n₀ r) =
        (V.erase q).image (@fc1tCast0 n₀ (r + 1)) := by
      refine Finset.image_congr fun u hu => ?_
      have hu_ne : u ≠ q := (Finset.mem_erase.mp hu).1
      have hcast_ne : @fc1tCast0 n₀ r u ≠ @fc1tCast0 n₀ r q := by
        intro hEq
        have hval : (@fc1tCast0 n₀ r u).val = (@fc1tCast0 n₀ r q).val := congrArg Fin.val hEq
        exact hu_ne (Fin.ext hval)
      simp only [Function.comp_apply, fc1iRepVert, hcast_ne, ↓reduceIte]
      ext
      rfl
    have hMidImg : (fc1tsMidSet n₀ r J).image (fc1iRepVert (@fc1tCast0 n₀ r q)) =
        fc1tsMidSet n₀ (r + 1) J := by
      have hCongr : (fc1tsMidSet n₀ r J).image (fc1iRepVert (@fc1tCast0 n₀ r q)) =
          (fc1tsMidSet n₀ r J).image Fin.castSucc := by
        refine Finset.image_congr fun x hx => ?_
        have hx' : x ∈ fc1tsMidSet n₀ r J := Finset.mem_coe.mp hx
        simp only [fc1tsMidSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
        rcases hx' with ⟨j, _, hxj⟩
        have hx_ne : x ≠ @fc1tCast0 n₀ r q := by
          intro hEq
          have hval : x.val = (@fc1tCast0 n₀ r q).val := congrArg Fin.val hEq
          have hq_lt : (@fc1tCast0 n₀ r q).val < n₀ := q.isLt
          omega
        simp only [fc1iRepVert, hx_ne, ↓reduceIte]
      rw [hCongr, hMid_castSucc r J hJ_lt]
    have hMidIns : insert (Fin.last (n₀ + r)) (fc1tsMidSet n₀ (r + 1) J) =
        fc1tsMidSet n₀ (r + 1) (insert j_r J) := by
      ext v'
      simp only [Finset.mem_insert, fc1tsMidSet, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | ⟨j, hj, hv'⟩)
        · exact ⟨j_r, Or.inl rfl, rfl⟩
        · exact ⟨j, Or.inr hj, hv'⟩
      · rintro ⟨j, rfl | hj, hv'⟩
        · left
          ext
          exact hv'
        · exact Or.inr ⟨j, hj, hv'⟩
    rw [hHead, hEraseImg, hMidImg]
    unfold fc1tsSimplexAt
    rw [← hMidIns, Finset.union_insert]

  have hSymJ_lt : ∀ (r : ℕ) (hr : r ≤ m) (vj : Finset (Fin n₀) × Finset (Fin m)),
      vj ∈ fc1tsSymFrom e_fn 0 [(zhTetFinset t, ∅)] r hr → ∀ j ∈ vj.2, j.val < r := by
    intro r
    induction r with
    | zero =>
      intro hr vj hvj j hj
      simp only [fc1tsSymFrom, List.mem_singleton] at hvj
      subst hvj
      exact absurd hj (Finset.notMem_empty j)
    | succ r ihr =>
      intro hr1 vj hvj j hj
      simp only [fc1tsSymFrom, Nat.not_lt_zero, ↓reduceIte, fc1tsSymStep, List.mem_flatMap] at hvj
      rcases hvj with ⟨vj₀, hvj₀, hvj_step⟩
      have hprev := ihr (Nat.le_of_succ_le hr1) vj₀ hvj₀
      by_cases hHit : (e_fn ⟨r, Nat.lt_of_succ_le hr1⟩).1 ∈ vj₀.1 ∧
          (e_fn ⟨r, Nat.lt_of_succ_le hr1⟩).2 ∈ vj₀.1
      · simp only [hHit, and_self, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hvj_step
        rcases hvj_step with rfl | rfl <;>
        · rcases Finset.mem_insert.mp hj with rfl | hj₀
          · exact Nat.lt_succ_self r
          · exact Nat.lt_succ_of_lt (hprev j hj₀)
      · simp only [hHit, ↓reduceIte, List.mem_singleton] at hvj_step
        subst hvj_step
        exact Nat.lt_succ_of_lt (hprev j hj)

  let e_pref : ∀ (r : ℕ), r ≤ m → (Fin r → Fin n₀ × Fin n₀) :=
    fun r hr j => e_fn ⟨j.val, Nat.lt_of_lt_of_le j.isLt hr⟩

  have hPrefBridge : ∀ (r : ℕ) (hr : r ≤ m),
      (fc1tIterTets r [t] (e_pref r hr)).map zhTetFinset =
        (fc1tsSymFrom e_fn 0 [(zhTetFinset t, ∅)] r hr).map
          (fun vj => fc1tsSimplexAt r vj.1 vj.2) := by
    intro r
    induction r with
    | zero =>
      intro hr
      simp only [fc1tIterTets, fc1tsSymFrom, List.map_cons, List.map_nil, fc1tsSimplexAt]
      congr 1
      have hCastId : (@fc1tCast0 n₀ 0) = id := by
        funext u
        ext
        rfl
      have hMid0 : fc1tsMidSet n₀ 0 (∅ : Finset (Fin m)) = ∅ := by
        ext v
        simp [fc1tsMidSet]
      rw [hCastId, Finset.image_id, hMid0, Finset.union_empty]
    | succ r ihr =>
      intro hr1
      let hr : r ≤ m := Nat.le_of_succ_le hr1
      let j_r : Fin m := ⟨r, Nat.lt_of_succ_le hr1⟩
      let p : Fin n₀ × Fin n₀ := e_fn j_r
      have he_prev : (fun j : Fin r => e_pref (r + 1) hr1 j.castSucc) = e_pref r hr := rfl
      have he_last : e_pref (r + 1) hr1 (Fin.last r) = p := rfl
      dsimp only [fc1tIterTets]
      rw [he_prev, he_last]
      unfold fc1tBisectTets
      rw [List.map_flatMap]
      let stepSet : Finset (Fin (n₀ + r)) → List (Finset (Fin (n₀ + (r + 1)))) :=
        fun S =>
          if @fc1tCast0 n₀ r p.1 ∈ S ∧ @fc1tCast0 n₀ r p.2 ∈ S then
            [S.image (fc1iRepVert (@fc1tCast0 n₀ r p.2)),
             S.image (fc1iRepVert (@fc1tCast0 n₀ r p.1))]
          else
            [S.image Fin.castSucc]
      have hStepTet : ∀ τ : Fin (n₀ + r) × Fin (n₀ + r) × Fin (n₀ + r) × Fin (n₀ + r),
          (if @fc1tCast0 n₀ r p.1 ∈ zhTetFinset τ ∧ @fc1tCast0 n₀ r p.2 ∈ zhTetFinset τ then
            [fc1iMapTet4 (fc1iRepVert (@fc1tCast0 n₀ r p.2)) τ,
             fc1iMapTet4 (fc1iRepVert (@fc1tCast0 n₀ r p.1)) τ]
          else
            [fc1iMapTet4 Fin.castSucc τ]).map zhTetFinset =
          stepSet (zhTetFinset τ) := by
        intro τ
        dsimp only [stepSet]
        split_ifs <;> simp [hMapTet4]
      simp_rw [hStepTet]
      have hFlatMap : ∀ {α β γ : Type} (L : List α) (f : α → β) (g : β → List γ),
          L.flatMap (fun a => g (f a)) = (L.map f).flatMap g := by
        intro α β γ L f g
        induction L with
        | nil => rfl
        | cons hd tl ih => simp only [List.map_cons, List.flatMap_cons, ih]
      rw [hFlatMap, ihr hr, ← hFlatMap]
      simp only [fc1tsSymFrom, Nat.not_lt_zero, ↓reduceIte, fc1tsSymStep, List.map_flatMap]
      refine List.flatMap_congr fun vj hvj => ?_
      dsimp only [stepSet]
      have hJ_lt := hSymJ_lt r hr vj hvj
      have hp1 : @fc1tCast0 n₀ r p.1 ∈ fc1tsSimplexAt r vj.1 vj.2 ↔ p.1 ∈ vj.1 :=
        hCast0_mem r vj.1 vj.2 p.1
      have hp2 : @fc1tCast0 n₀ r p.2 ∈ fc1tsSimplexAt r vj.1 vj.2 ↔ p.2 ∈ vj.1 :=
        hCast0_mem r vj.1 vj.2 p.2
      by_cases hHit : p.1 ∈ vj.1 ∧ p.2 ∈ vj.1
      · have hHit' : @fc1tCast0 n₀ r p.1 ∈ fc1tsSimplexAt r vj.1 vj.2 ∧
            @fc1tCast0 n₀ r p.2 ∈ fc1tsSimplexAt r vj.1 vj.2 :=
          ⟨hp1.mpr hHit.1, hp2.mpr hHit.2⟩
        rw [if_pos hHit', if_pos hHit, List.map_cons, List.map_cons, List.map_nil,
            hSimplex_repVert r hr1 vj.1 vj.2 p.2 hJ_lt hHit.2,
            hSimplex_repVert r hr1 vj.1 vj.2 p.1 hJ_lt hHit.1]
      · have hHit' : ¬ (@fc1tCast0 n₀ r p.1 ∈ fc1tsSimplexAt r vj.1 vj.2 ∧
            @fc1tCast0 n₀ r p.2 ∈ fc1tsSimplexAt r vj.1 vj.2) :=
          fun h => hHit ⟨hp1.mp h.1, hp2.mp h.2⟩
        rw [if_neg hHit', if_neg hHit, List.map_cons, List.map_nil,
            hSimplex_castSucc r vj.1 vj.2 hJ_lt]

  have hBridge : localTets.map zhTetFinset =
      (fc1tsSymFrom e_fn 0 [(zhTetFinset t, ∅)] m le_rfl).map
        (fun vj => vj.1.image (@fc1tCast0 n₀ m) ∪ vj.2.image (fc1tMidVert n₀)) := by
    have he_m : e_pref m le_rfl = e_fn := rfl
    have h0 := hPrefBridge m le_rfl
    rw [he_m] at h0
    dsimp only [localTets]
    rw [h0]
    refine List.map_congr_left fun vj _ => ?_
    unfold fc1tsSimplexAt
    congr 1
    ext v
    simp only [fc1tsMidSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨j, hj, hv⟩
      refine ⟨j, hj, ?_⟩
      ext
      exact hv.symm
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, hj, rfl⟩

  have hInactPref : ∀ (r : ℕ) (hr : r ≤ m),
      (∀ j : Fin m, j.val < r → ¬ (fc1tPairFinset (e_fn j) ⊆ zhTetFinset t)) →
      fc1tsSymFrom e_fn 0 [(zhTetFinset t, ∅)] r hr = [(zhTetFinset t, ∅)] := by
    intro r
    induction r with
    | zero =>
      intro _ _
      rfl
    | succ r ihr =>
      intro hr1 hno
      simp only [fc1tsSymFrom, Nat.not_lt_zero, ↓reduceIte]
      rw [ihr (Nat.le_of_succ_le hr1) (fun j hj => hno j (Nat.lt_succ_of_lt hj))]
      let j_r : Fin m := ⟨r, Nat.lt_of_succ_le hr1⟩
      have hno_r : ¬ (fc1tPairFinset (e_fn j_r) ⊆ zhTetFinset t) :=
        hno j_r (Nat.lt_succ_self r)
      have hnot_and : ¬ ((e_fn j_r).1 ∈ zhTetFinset t ∧ (e_fn j_r).2 ∈ zhTetFinset t) := by
        rintro ⟨h1, h2⟩
        apply hno_r
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact h1
        · exact (Finset.mem_singleton.mp hx') ▸ h2
      simp only [fc1tsSymStep, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      change (if (e_fn j_r).1 ∈ zhTetFinset t ∧ (e_fn j_r).2 ∈ zhTetFinset t then _ else _) = _
      rw [if_neg hnot_and]

  have hSymAtR0 : ∀ (r₀ : ℕ) (hr₀ : r₀ ≤ m) (init : List (Finset (Fin n₀) × Finset (Fin m))),
      fc1tsSymFrom e_fn r₀ init r₀ hr₀ = init := by
    intro r₀ hr₀ init
    cases r₀ with
    | zero => rfl
    | succ k => simp [fc1tsSymFrom]

  have hSymAppend : ∀ (r₀ : ℕ) (A B : List (Finset (Fin n₀) × Finset (Fin m)))
      (r : ℕ) (hr : r ≤ m),
      fc1tsSymFrom e_fn r₀ (A ++ B) r hr =
        fc1tsSymFrom e_fn r₀ A r hr ++ fc1tsSymFrom e_fn r₀ B r hr := by
    intro r₀ A B r
    induction r with
    | zero =>
      intro _
      rfl
    | succ r ihr =>
      intro hr1
      dsimp only [fc1tsSymFrom]
      split_ifs with hlt
      · rfl
      · unfold fc1tsSymStep
        rw [ihr (Nat.le_of_succ_le hr1), List.flatMap_append]

  have hSymCut : ∀ (r₀ : ℕ) (hr₀ : r₀ ≤ m) (r : ℕ) (hr : r ≤ m),
      r₀ ≤ r →
      fc1tsSymFrom e_fn 0 [(zhTetFinset t, ∅)] r hr =
        fc1tsSymFrom e_fn r₀ (fc1tsSymFrom e_fn 0 [(zhTetFinset t, ∅)] r₀ hr₀) r hr := by
    intro r₀ hr₀ r
    induction r with
    | zero =>
      intro hr hle
      have hr0_eq : r₀ = 0 := Nat.eq_zero_of_le_zero hle
      subst hr0_eq
      rfl
    | succ k ihk =>
      intro hr1 hle
      rcases Nat.of_le_succ hle with hle_k | rfl
      · have hnk0 : ¬ (k < 0) := Nat.not_lt_zero k
        have hnkr0 : ¬ (k < r₀) := Nat.not_lt.mpr hle_k
        simp only [fc1tsSymFrom, hnk0, hnkr0, ↓reduceIte]
        rw [ihk (Nat.le_of_succ_le hr1) hle_k]
      · symm
        exact hSymAtR0 (k + 1) hr1 _

  
  have hStarPkt : ∀ (r₀ : ℕ) (hr₀ : r₀ ≤ m) (apex : Fin n₀) (W_rem : Finset (Fin n₀))
      (J_fixed : Finset (Fin m)) (idx : Fin n₀ → Fin m),
      apex ∉ W_rem →
      W_rem.Nonempty →
      1 + W_rem.card + J_fixed.card = 4 →
      (∀ j ∈ J_fixed, j.val < r₀) →
      (∀ w ∈ W_rem, σ₀ w = -σ₀ apex) →
      (∀ w ∈ W_rem, r₀ ≤ (idx w).val ∧ fc1tPairFinset (e_fn (idx w)) = {apex, w}) →
      let L_pkt := fc1tsSymFrom e_fn r₀ [(insert apex W_rem, J_fixed)] m le_rfl
      let F_J := J_fixed ∪ W_rem.image idx
      F_J.card = 3 ∧
      (∀ vj ∈ L_pkt,
        vj.1.Nonempty ∧
        ((∀ u ∈ vj.1, σ₀ u = σ₀ apex) ∨ (∀ u ∈ vj.1, σ₀ u = -σ₀ apex)) ∧
        vj.2 ⊆ F_J) ∧
      ({apex}, F_J) ∈ L_pkt ∧
      (∃ w_max ∈ W_rem, ({w_max}, F_J) ∈ L_pkt) := by
    intro r₀ hr₀ apex W_rem J_fixed idx hApex_notMem hW_ne hCardSum hJ_lt hW_sign hIdx
    dsimp only
    let L_pkt := fc1tsSymFrom e_fn r₀ [(insert apex W_rem, J_fixed)] m le_rfl
    let F_J := J_fixed ∪ W_rem.image idx

    have hIdx_inj : Set.InjOn idx ↑W_rem := by
      intro w₁ hw₁ w₂ hw₂ hEq
      have hp1 : fc1tPairFinset (e_fn (idx w₁)) = {apex, w₁} := (hIdx w₁ hw₁).2
      have hp2 : fc1tPairFinset (e_fn (idx w₂)) = {apex, w₂} := (hIdx w₂ hw₂).2
      have hPairEq : ({apex, w₁} : Finset (Fin n₀)) = {apex, w₂} := by
        rw [← hp1, hEq, hp2]
      have hw₁_mem : w₁ ∈ ({apex, w₂} : Finset (Fin n₀)) := by
        rw [← hPairEq]
        simp
      rcases Finset.mem_insert.mp hw₁_mem with rfl | hw₁_eq
      · exact False.elim (hApex_notMem hw₁)
      · exact Finset.mem_singleton.mp hw₁_eq

    have hNoWCross : ∀ j : Fin m, ¬ ((e_fn j).1 ∈ W_rem ∧ (e_fn j).2 ∈ W_rem) := by
      rintro j ⟨h1, h2⟩
      have hs1 : σ₀ (e_fn j).1 = -σ₀ apex := hW_sign _ h1
      have hs2 : σ₀ (e_fn j).2 = -σ₀ apex := hW_sign _ h2
      exact (he_valid j).2 (hs1.trans hs2.symm)

    let Done : ℕ → Finset (Fin n₀) := fun r => W_rem.filter (fun w => (idx w).val < r)
    let vj_act : ℕ → Finset (Fin n₀) × Finset (Fin m) :=
      fun r => (insert apex (W_rem \ Done r), J_fixed ∪ (Done r).image idx)
    let vj_peel : Fin n₀ → Finset (Fin n₀) × Finset (Fin m) :=
      fun w => (W_rem \ Done (idx w).val, J_fixed ∪ (insert w (Done (idx w).val)).image idx)

    have hDone_r0 : Done r₀ = ∅ := by
      ext w
      simp only [Done, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hw
      have hge := (hIdx w hw).1
      omega

    have hInv : ∀ (r : ℕ) (hr : r ≤ m),
        r₀ ≤ r →
        ∀ vj : Finset (Fin n₀) × Finset (Fin m),
          vj ∈ fc1tsSymFrom e_fn r₀ [(insert apex W_rem, J_fixed)] r hr ↔
            (vj = vj_act r ∨ ∃ w ∈ Done r, vj = vj_peel w) := by
      intro r
      induction r with
      | zero =>
        intro hr hle vj
        have hr0_eq : r₀ = 0 := Nat.eq_zero_of_le_zero hle
        subst hr0_eq
        simp [fc1tsSymFrom, vj_act, hDone_r0]
      | succ k ihk =>
        intro hr1 hle vj
        rcases Nat.of_le_succ hle with hle_k | rfl
        · have hnkr0 : ¬ (k < r₀) := Nat.not_lt.mpr hle_k
          let hk : k ≤ m := Nat.le_of_succ_le hr1
          let j_k : Fin m := ⟨k, Nat.lt_of_succ_le hr1⟩
          let p : Fin n₀ × Fin n₀ := e_fn j_k
          let stepFn : Finset (Fin n₀) × Finset (Fin m) →
              List (Finset (Fin n₀) × Finset (Fin m)) :=
            fun vj₀ =>
              if p.1 ∈ vj₀.1 ∧ p.2 ∈ vj₀.1 then
                [(vj₀.1.erase p.2, insert j_k vj₀.2), (vj₀.1.erase p.1, insert j_k vj₀.2)]
              else
                [vj₀]
          have hL_step : vj ∈ fc1tsSymFrom e_fn r₀ [(insert apex W_rem, J_fixed)] (k + 1) hr1 ↔
              ∃ vj₀ ∈ fc1tsSymFrom e_fn r₀ [(insert apex W_rem, J_fixed)] k hk,
                vj ∈ stepFn vj₀ := by
            dsimp only [fc1tsSymFrom]
            rw [if_neg hnkr0]
            exact List.mem_flatMap
          rw [hL_step]
          have hPeelFixed : ∀ w ∈ Done k, stepFn (vj_peel w) = [vj_peel w] := by
            intro w _
            have hSub : (vj_peel w).1 ⊆ W_rem := Finset.sdiff_subset
            have hNotHit : ¬ (p.1 ∈ (vj_peel w).1 ∧ p.2 ∈ (vj_peel w).1) :=
              fun h => hNoWCross j_k ⟨hSub h.1, hSub h.2⟩
            simp only [stepFn, hNotHit, ↓reduceIte]
          have hPrevSplit : (∃ vj₀ ∈ fc1tsSymFrom e_fn r₀ [(insert apex W_rem, J_fixed)] k hk,
                vj ∈ stepFn vj₀) ↔
              (vj ∈ stepFn (vj_act k) ∨ ∃ w ∈ Done k, vj = vj_peel w) := by
            constructor
            · rintro ⟨vj₀, hvj₀, hvj_in⟩
              rcases (ihk hk hle_k vj₀).mp hvj₀ with rfl | ⟨w, hw, rfl⟩
              · exact Or.inl hvj_in
              · rw [hPeelFixed w hw, List.mem_singleton] at hvj_in
                exact Or.inr ⟨w, hw, hvj_in⟩
            · rintro (hvj_act | ⟨w, hw, rfl⟩)
              · exact ⟨vj_act k, (ihk hk hle_k (vj_act k)).mpr (Or.inl rfl), hvj_act⟩
              · refine ⟨vj_peel w, (ihk hk hle_k (vj_peel w)).mpr (Or.inr ⟨w, hw, rfl⟩), ?_⟩
                rw [hPeelFixed w hw, List.mem_singleton]
          rw [hPrevSplit]
          by_cases hHit : p.1 ∈ (vj_act k).1 ∧ p.2 ∈ (vj_act k).1
          · have hExtract : ∃ w₀ ∈ W_rem \ Done k,
                (p.1 = apex ∧ p.2 = w₀) ∨ (p.1 = w₀ ∧ p.2 = apex) := by
              rcases Finset.mem_insert.mp hHit.1 with hp1_a | hp1_w
              · rcases Finset.mem_insert.mp hHit.2 with hp2_a | hp2_w
                · exact False.elim ((he_valid j_k).1 (hp1_a.trans hp2_a.symm))
                · exact ⟨p.2, hp2_w, Or.inl ⟨hp1_a, rfl⟩⟩
              · rcases Finset.mem_insert.mp hHit.2 with hp2_a | hp2_w
                · exact ⟨p.1, hp1_w, Or.inr ⟨rfl, hp2_a⟩⟩
                · exact False.elim (hNoWCross j_k
                    ⟨(Finset.mem_sdiff.mp hp1_w).1, (Finset.mem_sdiff.mp hp2_w).1⟩)
            rcases hExtract with ⟨w₀, hw₀_sdiff, hOrd⟩
            obtain ⟨hw₀_W, hw₀_notDone⟩ := Finset.mem_sdiff.mp hw₀_sdiff
            have hw₀_ne_apex : w₀ ≠ apex := fun hEq => hApex_notMem (hEq ▸ hw₀_W)
            have hPair_jk : fc1tPairFinset (e_fn j_k) = {apex, w₀} := by
              change ({p.1, p.2} : Finset (Fin n₀)) = {apex, w₀}
              rcases hOrd with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
              · rw [hp1, hp2]
              · rw [hp1, hp2, Finset.pair_comm]
            have hjk_eq : j_k = idx w₀ :=
              he_inj j_k (idx w₀) (hPair_jk.trans (hIdx w₀ hw₀_W).2.symm)
            have hidx_val : (idx w₀).val = k := by
              have h := congrArg Fin.val hjk_eq
              exact h.symm
            have hDone_succ : Done (k + 1) = insert w₀ (Done k) := by
              ext w
              simp only [Done, Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨hw_W, hw_lt⟩
                have hcases : (idx w).val = k ∨ (idx w).val < k := by omega
                rcases hcases with hw_eqk | hw_ltk
                · left
                  have hidx_w : idx w = idx w₀ := Fin.ext (hw_eqk.trans hidx_val.symm)
                  exact hIdx_inj hw_W hw₀_W hidx_w
                · exact Or.inr ⟨hw_W, hw_ltk⟩
              · rintro (rfl | ⟨hw_W, hw_ltk⟩)
                · exact ⟨hw₀_W, by omega⟩
                · exact ⟨hw_W, Nat.lt_succ_of_lt hw_ltk⟩
            have hPair_act : ((vj_act k).1.erase w₀, insert j_k (vj_act k).2) = vj_act (k + 1) := by
              ext x
              · simp only [vj_act, hDone_succ, Finset.mem_erase, Finset.mem_insert,
                  Finset.mem_sdiff]
                constructor
                · rintro ⟨hne, rfl | ⟨hxW, hxD⟩⟩
                  · exact Or.inl rfl
                  · exact Or.inr ⟨hxW, fun h => h.elim hne hxD⟩
                · rintro (rfl | ⟨hxW, hxNot⟩)
                  · exact ⟨hw₀_ne_apex.symm, Or.inl rfl⟩
                  · exact ⟨fun h => hxNot (Or.inl h), Or.inr ⟨hxW, fun h => hxNot (Or.inr h)⟩⟩
              · simp only [vj_act, hDone_succ, hjk_eq, Finset.image_insert, Finset.union_insert]
            have hPair_peel : ((vj_act k).1.erase apex, insert j_k (vj_act k).2) = vj_peel w₀ := by
              have hapex_not_sdiff : apex ∉ W_rem \ Done k :=
                fun h => hApex_notMem (Finset.mem_sdiff.mp h).1
              ext x
              · simp only [vj_act, vj_peel, hidx_val, Finset.erase_insert hapex_not_sdiff]
              · simp only [vj_act, vj_peel, hidx_val, hjk_eq, Finset.image_insert,
                  Finset.union_insert]
            have hStepMem : vj ∈ stepFn (vj_act k) ↔ (vj = vj_act (k + 1) ∨ vj = vj_peel w₀) := by
              simp only [stepFn, hHit, and_self, ↓reduceIte, List.mem_cons, List.not_mem_nil,
                or_false]
              rcases hOrd with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
              · rw [hp1, hp2, hPair_act, hPair_peel]
              · rw [hp1, hp2, hPair_peel, hPair_act, or_comm]
            rw [hStepMem, hDone_succ]
            constructor
            · rintro ((rfl | rfl) | ⟨w, hw, rfl⟩)
              · exact Or.inl rfl
              · exact Or.inr ⟨w₀, Finset.mem_insert_self _ _, rfl⟩
              · exact Or.inr ⟨w, Finset.mem_insert_of_mem hw, rfl⟩
            · rintro (rfl | ⟨w, hw_ins, rfl⟩)
              · exact Or.inl (Or.inl rfl)
              · rcases Finset.mem_insert.mp hw_ins with rfl | hw
                · exact Or.inl (Or.inr rfl)
                · exact Or.inr ⟨w, hw, rfl⟩
          · have hStepNo : vj ∈ stepFn (vj_act k) ↔ vj = vj_act k := by
              simp only [stepFn, hHit, ↓reduceIte, List.mem_singleton]
            have hDone_same : Done (k + 1) = Done k := by
              ext w
              simp only [Done, Finset.mem_filter]
              constructor
              · rintro ⟨hw_W, hw_lt⟩
                refine ⟨hw_W, ?_⟩
                by_contra hnot_lt
                have hval_eq : (idx w).val = k := by omega
                have hidx_eq : idx w = j_k := Fin.ext hval_eq
                have hw_notDone : w ∉ Done k := by
                  simp [Done, hval_eq]
                have hw_inV : w ∈ (vj_act k).1 :=
                  Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hw_W, hw_notDone⟩)
                have hapex_inV : apex ∈ (vj_act k).1 := Finset.mem_insert_self _ _
                have hPair_eq : ({p.1, p.2} : Finset (Fin n₀)) = {apex, w} := by
                  change fc1tPairFinset (e_fn j_k) = {apex, w}
                  rw [← hidx_eq]
                  exact (hIdx w hw_W).2
                have hp1_in : p.1 ∈ ({apex, w} : Finset (Fin n₀)) := by
                  rw [← hPair_eq]; simp
                have hp2_in : p.2 ∈ ({apex, w} : Finset (Fin n₀)) := by
                  rw [← hPair_eq]; simp
                have hSubV : ({apex, w} : Finset (Fin n₀)) ⊆ (vj_act k).1 := by
                  intro z hz
                  rcases Finset.mem_insert.mp hz with rfl | hz'
                  · exact hapex_inV
                  · exact (Finset.mem_singleton.mp hz') ▸ hw_inV
                exact hHit ⟨hSubV hp1_in, hSubV hp2_in⟩
              · rintro ⟨hw_W, hw_ltk⟩
                exact ⟨hw_W, Nat.lt_succ_of_lt hw_ltk⟩
            have hAct_same : vj_act (k + 1) = vj_act k := by
              simp only [vj_act, hDone_same]
            rw [hStepNo, hDone_same, hAct_same]
        · rw [hSymAtR0 (k + 1) hr1]
          simp [vj_act, hDone_r0]

    have hDone_m : Done m = W_rem := by
      ext w
      simp only [Done, Finset.mem_filter, and_iff_left_iff_imp]
      intro _
      exact (idx w).isLt

    have hDisj_FJ : Disjoint J_fixed (W_rem.image idx) := by
      rw [Finset.disjoint_left]
      intro j hj_fix hj_img
      rcases Finset.mem_image.mp hj_img with ⟨w, hw, rfl⟩
      have h1 := hJ_lt (idx w) hj_fix
      have h2 := (hIdx w hw).1
      omega

    have hFJ_card : F_J.card = 3 := by
      dsimp only [F_J]
      rw [Finset.card_union_of_disjoint hDisj_FJ, Finset.card_image_of_injOn hIdx_inj]
      omega

    have hApex_mem : ({apex}, F_J) ∈ L_pkt := by
      have hAct_m : vj_act m = ({apex}, F_J) := by
        dsimp only [vj_act, F_J]
        rw [hDone_m, sdiff_self]
        rfl
      rw [← hAct_m]
      exact (hInv m le_rfl hr₀ (vj_act m)).mpr (Or.inl rfl)

    have hPkt_props : ∀ vj ∈ L_pkt,
        vj.1.Nonempty ∧
        ((∀ u ∈ vj.1, σ₀ u = σ₀ apex) ∨ (∀ u ∈ vj.1, σ₀ u = -σ₀ apex)) ∧
        vj.2 ⊆ F_J := by
      intro vj hvj
      rcases (hInv m le_rfl hr₀ vj).mp hvj with rfl | ⟨w, hw_Done, rfl⟩
      · dsimp only [vj_act]
        rw [hDone_m]
        refine ⟨⟨apex, Finset.mem_insert_self _ _⟩, Or.inl ?_, Finset.Subset.rfl⟩
        intro u hu
        rw [sdiff_self] at hu
        rw [Finset.mem_singleton.mp hu]
      · have hw_W : w ∈ W_rem := (Finset.mem_filter.mp hw_Done).1
        have hw_in_peel : w ∈ (vj_peel w).1 := by
          simp [vj_peel, Done, hw_W]
        refine ⟨⟨w, hw_in_peel⟩, Or.inr ?_, ?_⟩
        · intro u hu
          exact hW_sign u (Finset.mem_sdiff.mp hu).1
        · intro j hj
          rcases Finset.mem_union.mp hj with hj_fix | hj_img
          · exact Finset.mem_union_left _ hj_fix
          · refine Finset.mem_union_right _ ?_
            rcases Finset.mem_image.mp hj_img with ⟨u, hu_ins, rfl⟩
            refine Finset.mem_image_of_mem idx ?_
            rcases Finset.mem_insert.mp hu_ins with rfl | hu_d
            · exact hw_W
            · exact (Finset.mem_filter.mp hu_d).1

    obtain ⟨w_max, hw_max_W, hw_max_le⟩ :=
      Finset.exists_max_image W_rem (fun w => (idx w).val) hW_ne
    have hPeel_wmax : vj_peel w_max = ({w_max}, F_J) := by
      have hSdiff_eq : W_rem \ Done (idx w_max).val = {w_max} := by
        ext w'
        simp only [Done, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hw'_W, hnot⟩
          have hle : (idx w').val ≤ (idx w_max).val := hw_max_le w' hw'_W
          have hge : ¬ ((idx w').val < (idx w_max).val) := fun hlt => hnot ⟨hw'_W, hlt⟩
          have hval_eq : (idx w').val = (idx w_max).val := by omega
          exact hIdx_inj hw'_W hw_max_W (Fin.ext hval_eq)
        · rintro rfl
          exact ⟨hw_max_W, fun h => Nat.lt_irrefl _ h.2⟩
      have hIns_eq : insert w_max (Done (idx w_max).val) = W_rem := by
        ext w'
        simp only [Done, Finset.mem_insert, Finset.mem_filter]
        constructor
        · rintro (rfl | ⟨hw'_W, _⟩)
          · exact hw_max_W
          · exact hw'_W
        · intro hw'_W
          by_cases heq : w' = w_max
          · exact Or.inl heq
          · right
            refine ⟨hw'_W, ?_⟩
            have hle : (idx w').val ≤ (idx w_max).val := hw_max_le w' hw'_W
            have hne_val : (idx w').val ≠ (idx w_max).val :=
              fun hv => heq (hIdx_inj hw'_W hw_max_W (Fin.ext hv))
            omega
      dsimp only [vj_peel, F_J]
      rw [hSdiff_eq, hIns_eq]
    have hw_max_mem : ({w_max}, F_J) ∈ L_pkt := by
      rw [← hPeel_wmax]
      refine (hInv m le_rfl hr₀ (vj_peel w_max)).mpr (Or.inr ⟨w_max, ?_, rfl⟩)
      rw [hDone_m]
      exact hw_max_W

    exact ⟨hFJ_card, hPkt_props, hApex_mem, ⟨w_max, hw_max_W, hw_max_mem⟩⟩

  
  have hCast0_notX0 : ∀ u : Fin n₀, @fc1tCast0 n₀ m u ∉ X₀ := by
    intro u
    simp only [X₀, fc1tSliceVerts, Finset.mem_filter, Finset.mem_univ, true_and, fc1tCast0]
    have hlt := u.isLt
    omega

  have hCast0_sign : ∀ u : Fin n₀, σ_side (@fc1tCast0 n₀ m u) = σ₀ u := by
    intro u
    simp only [σ_side, fc1tSideSign, fc1tCast0, u.isLt, ↓reduceDIte]

  have hMid_X0 : ∀ j : Fin m, fc1tMidVert n₀ j ∈ X₀ := by
    intro j
    simp only [X₀, fc1tSliceVerts, Finset.mem_filter, Finset.mem_univ, true_and, fc1tMidVert]
    omega

  have hMid_sign : ∀ j : Fin m, σ_side (fc1tMidVert n₀ j) = 0 := by
    intro j
    have hnot : ¬ ((fc1tMidVert n₀ j).val < n₀) := by
      simp only [fc1tMidVert]
      omega
    simp only [σ_side, fc1tSideSign, hnot, ↓reduceDIte]

  have hMid_inj : Function.Injective (fc1tMidVert n₀ : Fin m → Fin (n₀ + m)) := by
    intro i j hEq
    have hv : n₀ + i.val = n₀ + j.val := congrArg Fin.val hEq
    exact Fin.ext (Nat.add_left_cancel hv)

  constructor
  · 
    intro hInact
    have hMap_inact : localTets.map zhTetFinset = [(zhTetFinset t).image (@fc1tCast0 n₀ m)] := by
      rw [hBridge, hInactPref m le_rfl (fun j _ => hInact j)]
      simp
    constructor
    · intro τ hτ
      have hτ_set : zhTetFinset τ = (zhTetFinset t).image (@fc1tCast0 n₀ m) := by
        have hmem : zhTetFinset τ ∈ localTets.map zhTetFinset := List.mem_map_of_mem hτ
        rw [hMap_inact, List.mem_singleton] at hmem
        exact hmem
      have hEmpty : zhTetFinset τ ∩ X₀ = ∅ := by
        ext x
        simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
        rw [hτ_set]
        rintro hx
        rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
        exact hCast0_notX0 u
      have hNotSub : ¬ (zhTetFinset τ ⊆ X₀) := by
        intro hSub
        have ht1_mem : @fc1tCast0 n₀ m t.1 ∈ zhTetFinset τ := by
          rw [hτ_set]
          exact Finset.mem_image_of_mem _ (by simp [zhTetFinset])
        exact hCast0_notX0 t.1 (hSub ht1_mem)
      exact ⟨hNotSub, hEmpty⟩
    · intro f hf
      obtain ⟨hf_card, hf_sub, _⟩ := hf
      obtain ⟨x, hx⟩ : f.Nonempty := Finset.card_pos.mp (by omega)
      have hx_img := hf_sub hx
      rcases Finset.mem_image.mp hx_img with ⟨j, hj_Jt, _⟩
      exact hInact j (Finset.mem_filter.mp hj_Jt).2

  · 
    intro hcard4 hex ht_complete
    let P_m := fc1tsSymFrom e_fn 0 [(zhTetFinset t, ∅)] m le_rfl
    let symSet : Finset (Fin n₀) × Finset (Fin m) → Finset (Fin (n₀ + m)) :=
      fun vj => vj.1.image (@fc1tCast0 n₀ m) ∪ vj.2.image (fc1tMidVert n₀)

    have hTau_to_Pm : ∀ τ ∈ localTets, ∃ vj ∈ P_m, symSet vj = zhTetFinset τ := by
      intro τ hτ
      have hmem : zhTetFinset τ ∈ localTets.map zhTetFinset := List.mem_map_of_mem hτ
      rw [hBridge] at hmem
      exact List.mem_map.mp hmem

    have hPm_to_Tau : ∀ vj ∈ P_m, ∃ τ ∈ localTets, zhTetFinset τ = symSet vj := by
      intro vj hvj
      have hmem : symSet vj ∈ P_m.map symSet := List.mem_map_of_mem hvj
      have hEq : localTets.map zhTetFinset = P_m.map symSet := hBridge
      rw [← hEq] at hmem
      rcases List.mem_map.mp hmem with ⟨τ, hτ, hτ_eq⟩
      exact ⟨τ, hτ, hτ_eq⟩

    
    have hReadPkt : ∀ (L_pkt : List (Finset (Fin n₀) × Finset (Fin m)))
        (apex : Fin n₀) (W_rem : Finset (Fin n₀)) (F_J : Finset (Fin m))
        (F : Finset (Fin (n₀ + m))),
        F = F_J.image (fc1tMidVert n₀) →
        (∀ vj ∈ L_pkt, vj ∈ P_m) →
        F_J.card = 3 →
        (∀ w ∈ W_rem, σ₀ w = -σ₀ apex) →
        (∀ vj ∈ L_pkt,
          vj.1.Nonempty ∧
          ((∀ u ∈ vj.1, σ₀ u = σ₀ apex) ∨ (∀ u ∈ vj.1, σ₀ u = -σ₀ apex)) ∧
          vj.2 ⊆ F_J) →
        ({apex}, F_J) ∈ L_pkt →
        (∃ w_max ∈ W_rem, ({w_max}, F_J) ∈ L_pkt) →
        F.card = 3 ∧
        F ⊆ X₀ ∧
        (∃ τ ∈ localTets, F ⊆ zhTetFinset τ) ∧
        (∀ vj ∈ L_pkt,
          ¬ (symSet vj ⊆ X₀) ∧
          (∀ v ∈ symSet vj, v ∉ X₀ → (σ_side v = -1 ∨ σ_side v = 1)) ∧
          ¬ ((∃ u ∈ symSet vj, σ_side u = -1) ∧ (∃ w ∈ symSet vj, σ_side w = 1)) ∧
          symSet vj ∩ X₀ ⊆ F) ∧
        (∃ τ_neg ∈ localTets, F ⊆ zhTetFinset τ_neg ∧
          ∀ u ∈ zhTetFinset τ_neg \ F, σ_side u = -1) ∧
        (∃ τ_pos ∈ localTets, F ⊆ zhTetFinset τ_pos ∧
          ∀ u ∈ zhTetFinset τ_pos \ F, σ_side u = 1) := by
      intro L_pkt apex W_rem F_J F hF_def hSubPm hFJ_card hW_sign hPkt hApexMem hWmaxMem
      subst hF_def
      have hF_card : (F_J.image (fc1tMidVert n₀)).card = 3 := by
        rw [Finset.card_image_of_injective _ hMid_inj]
        exact hFJ_card
      have hF_subX0 : F_J.image (fc1tMidVert n₀) ⊆ X₀ := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        exact hMid_X0 j
      obtain ⟨τ_a, hτ_a_mem, hτ_a_set⟩ := hPm_to_Tau ({apex}, F_J) (hSubPm _ hApexMem)
      have hF_sub_a : F_J.image (fc1tMidVert n₀) ⊆ zhTetFinset τ_a := by
        rw [hτ_a_set]
        exact Finset.subset_union_right
      have hSign_a : ∀ x ∈ zhTetFinset τ_a \ F_J.image (fc1tMidVert n₀), σ_side x = σ₀ apex := by
        intro x hx
        rw [hτ_a_set] at hx
        obtain ⟨hx_un, hx_notF⟩ := Finset.mem_sdiff.mp hx
        rcases Finset.mem_union.mp hx_un with hx_c | hx_m
        · simp only [Finset.image_singleton, Finset.mem_singleton] at hx_c
          rw [hx_c, hCast0_sign]
        · exact False.elim (hx_notF hx_m)
      obtain ⟨w_max, hw_max_W, hw_max_pkt⟩ := hWmaxMem
      obtain ⟨τ_w, hτ_w_mem, hτ_w_set⟩ := hPm_to_Tau ({w_max}, F_J) (hSubPm _ hw_max_pkt)
      have hF_sub_w : F_J.image (fc1tMidVert n₀) ⊆ zhTetFinset τ_w := by
        rw [hτ_w_set]
        exact Finset.subset_union_right
      have hSign_w : ∀ x ∈ zhTetFinset τ_w \ F_J.image (fc1tMidVert n₀), σ_side x = -σ₀ apex := by
        intro x hx
        rw [hτ_w_set] at hx
        obtain ⟨hx_un, hx_notF⟩ := Finset.mem_sdiff.mp hx
        rcases Finset.mem_union.mp hx_un with hx_c | hx_m
        · simp only [Finset.image_singleton, Finset.mem_singleton] at hx_c
          rw [hx_c, hCast0_sign, hW_sign w_max hw_max_W]
        · exact False.elim (hx_notF hx_m)
      have hFlank : (∃ τ_neg ∈ localTets, F_J.image (fc1tMidVert n₀) ⊆ zhTetFinset τ_neg ∧
            ∀ u ∈ zhTetFinset τ_neg \ F_J.image (fc1tMidVert n₀), σ_side u = -1) ∧
          (∃ τ_pos ∈ localTets, F_J.image (fc1tMidVert n₀) ⊆ zhTetFinset τ_pos ∧
            ∀ u ∈ zhTetFinset τ_pos \ F_J.image (fc1tMidVert n₀), σ_side u = 1) := by
        rcases hσ₀ apex with h_neg | h_pos
        · refine ⟨⟨τ_a, hτ_a_mem, hF_sub_a, fun u hu => (hSign_a u hu).trans h_neg⟩,
                  ⟨τ_w, hτ_w_mem, hF_sub_w, fun u hu => ?_⟩⟩
          rw [hSign_w u hu, h_neg]
          omega
        · refine ⟨⟨τ_w, hτ_w_mem, hF_sub_w, fun u hu => ?_⟩,
                  ⟨τ_a, hτ_a_mem, hF_sub_a, fun u hu => (hSign_a u hu).trans h_pos⟩⟩
          rw [hSign_w u hu, h_pos]
      refine ⟨hF_card, hF_subX0, ⟨τ_a, hτ_a_mem, hF_sub_a⟩, ?_, hFlank⟩
      intro vj hvj
      obtain ⟨⟨u₀, hu₀⟩, hMono, hJ_sub⟩ := hPkt vj hvj
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hSub
        have hmem : @fc1tCast0 n₀ m u₀ ∈ symSet vj :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu₀)
        exact hCast0_notX0 u₀ (hSub hmem)
      · intro v hv hv_notX0
        rcases Finset.mem_union.mp hv with hv_c | hv_m
        · rcases Finset.mem_image.mp hv_c with ⟨u, _, rfl⟩
          rw [hCast0_sign]
          exact hσ₀ u
        · rcases Finset.mem_image.mp hv_m with ⟨j, _, rfl⟩
          exact False.elim (hv_notX0 (hMid_X0 j))
      · rintro ⟨⟨u, hu_S, hu_neg⟩, ⟨w, hw_S, hw_pos⟩⟩
        have hu_orig : ∃ u' ∈ vj.1, σ₀ u' = -1 := by
          rcases Finset.mem_union.mp hu_S with hu_c | hu_m
          · rcases Finset.mem_image.mp hu_c with ⟨u', hu'_mem, rfl⟩
            rw [hCast0_sign] at hu_neg
            exact ⟨u', hu'_mem, hu_neg⟩
          · rcases Finset.mem_image.mp hu_m with ⟨j, _, rfl⟩
            rw [hMid_sign] at hu_neg
            omega
        have hw_orig : ∃ w' ∈ vj.1, σ₀ w' = 1 := by
          rcases Finset.mem_union.mp hw_S with hw_c | hw_m
          · rcases Finset.mem_image.mp hw_c with ⟨w', hw'_mem, rfl⟩
            rw [hCast0_sign] at hw_pos
            exact ⟨w', hw'_mem, hw_pos⟩
          · rcases Finset.mem_image.mp hw_m with ⟨j, _, rfl⟩
            rw [hMid_sign] at hw_pos
            omega
        rcases hu_orig with ⟨u', hu'_mem, hu'_eq⟩
        rcases hw_orig with ⟨w', hw'_mem, hw'_eq⟩
        rcases hMono with hAll | hAll
        · have h1 := hAll u' hu'_mem
          have h2 := hAll w' hw'_mem
          omega
        · have h1 := hAll u' hu'_mem
          have h2 := hAll w' hw'_mem
          omega
      · intro v hv
        obtain ⟨hv_S, hv_X0⟩ := Finset.mem_inter.mp hv
        rcases Finset.mem_union.mp hv_S with hv_c | hv_m
        · rcases Finset.mem_image.mp hv_c with ⟨u, _, rfl⟩
          exact False.elim (hCast0_notX0 u hv_X0)
        · exact Finset.image_subset_image hJ_sub hv_m

    
    let S_t := zhTetFinset t
    let J_t := Finset.univ.filter (fun j : Fin m => fc1tPairFinset (e_fn j) ⊆ S_t)
    let S_neg := S_t.filter (fun u => σ₀ u = -1)
    let S_pos := S_t.filter (fun u => σ₀ u = 1)

    have hSpos_eq : S_pos = S_t.filter (fun u => ¬ (σ₀ u = -1)) := by
      refine Finset.filter_congr fun u _ => ?_
      rcases hσ₀ u with h | h <;> omega

    have hDisj_sign : Disjoint S_neg S_pos := by
      rw [hSpos_eq]
      exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1

    have hUnion_sign : S_neg ∪ S_pos = S_t := by
      rw [hSpos_eq]
      exact Finset.filter_union_filter_not_eq _ S_t

    have hCard_sign : S_neg.card + S_pos.card = 4 := by
      rw [← Finset.card_union_of_disjoint hDisj_sign, hUnion_sign]
      exact hcard4

    obtain ⟨j₀, hj₀_sub⟩ := hex
    have hp0_1 : (e_fn j₀).1 ∈ S_t :=
      hj₀_sub (Finset.mem_insert_self _ _)
    have hp0_2 : (e_fn j₀).2 ∈ S_t :=
      hj₀_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hNeg_pos : 0 < S_neg.card := by
      refine Finset.card_pos.mpr ?_
      rcases hσ₀ (e_fn j₀).1 with h1 | h1
      · exact ⟨(e_fn j₀).1, Finset.mem_filter.mpr ⟨hp0_1, h1⟩⟩
      · rcases hσ₀ (e_fn j₀).2 with h2 | h2
        · exact ⟨(e_fn j₀).2, Finset.mem_filter.mpr ⟨hp0_2, h2⟩⟩
        · exact False.elim ((he_valid j₀).2 (h1.trans h2.symm))
    have hPos_pos : 0 < S_pos.card := by
      refine Finset.card_pos.mpr ?_
      rcases hσ₀ (e_fn j₀).1 with h1 | h1
      · rcases hσ₀ (e_fn j₀).2 with h2 | h2
        · exact False.elim ((he_valid j₀).2 (h1.trans h2.symm))
        · exact ⟨(e_fn j₀).2, Finset.mem_filter.mpr ⟨hp0_2, h2⟩⟩
      · exact ⟨(e_fn j₀).1, Finset.mem_filter.mpr ⟨hp0_1, h1⟩⟩

    have hDich : (S_neg.card = 1 ∨ S_pos.card = 1) ∨ (S_neg.card = 2 ∧ S_pos.card = 2) := by
      omega

    rcases hDich with hReg1 | ⟨hNeg2, hPos2⟩
    · 
      have hex_v0 : ∃ v₀ ∈ S_t, ∀ w ∈ S_t.erase v₀, σ₀ w = -σ₀ v₀ := by
        rcases hReg1 with h1 | h1
        · obtain ⟨v₀, hv₀_eq⟩ := Finset.card_eq_one.mp h1
          have hv₀_neg : v₀ ∈ S_neg := hv₀_eq ▸ Finset.mem_singleton_self v₀
          obtain ⟨hv₀_St, hv₀_s⟩ := Finset.mem_filter.mp hv₀_neg
          refine ⟨v₀, hv₀_St, fun w hw => ?_⟩
          obtain ⟨hw_ne, hw_St⟩ := Finset.mem_erase.mp hw
          rcases hσ₀ w with hw_s | hw_s
          · have hw_neg : w ∈ S_neg := Finset.mem_filter.mpr ⟨hw_St, hw_s⟩
            rw [hv₀_eq, Finset.mem_singleton] at hw_neg
            exact False.elim (hw_ne hw_neg)
          · omega
        · obtain ⟨v₀, hv₀_eq⟩ := Finset.card_eq_one.mp h1
          have hv₀_pos : v₀ ∈ S_pos := hv₀_eq ▸ Finset.mem_singleton_self v₀
          obtain ⟨hv₀_St, hv₀_s⟩ := Finset.mem_filter.mp hv₀_pos
          refine ⟨v₀, hv₀_St, fun w hw => ?_⟩
          obtain ⟨hw_ne, hw_St⟩ := Finset.mem_erase.mp hw
          rcases hσ₀ w with hw_s | hw_s
          · omega
          · have hw_pos : w ∈ S_pos := Finset.mem_filter.mpr ⟨hw_St, hw_s⟩
            rw [hv₀_eq, Finset.mem_singleton] at hw_pos
            exact False.elim (hw_ne hw_pos)

      obtain ⟨v₀, hv₀_St, hW3_sign⟩ := hex_v0
      let W₃ := S_t.erase v₀
      have hSt_ins : S_t = insert v₀ W₃ := (Finset.insert_erase hv₀_St).symm
      have hv₀_notW3 : v₀ ∉ W₃ := Finset.notMem_erase v₀ S_t
      have hW3_card : W₃.card = 3 := by
        dsimp only [W₃]
        rw [Finset.card_erase_of_mem hv₀_St, hcard4]
      have hW3_ne : W₃.Nonempty := Finset.card_pos.mp (by omega)

      let idx : Fin n₀ → Fin m := fun w =>
        @dite _ (∃ j : Fin m, fc1tPairFinset (e_fn j) = {v₀, w})
          (Classical.propDecidable _) (fun hw => Classical.choose hw) (fun _ => j₀)

      have hIdx_W3 : ∀ w ∈ W₃, 0 ≤ (idx w).val ∧ fc1tPairFinset (e_fn (idx w)) = {v₀, w} := by
        intro w hw
        refine ⟨Nat.zero_le _, ?_⟩
        have hw_St : w ∈ S_t := Finset.mem_of_mem_erase (hw : w ∈ S_t.erase v₀)
        have hws : σ₀ w = -σ₀ v₀ := hW3_sign w hw
        have hne_s : σ₀ v₀ ≠ σ₀ w := by
          rcases hσ₀ v₀ with h | h <;> omega
        have hex_w : ∃ j : Fin m, fc1tPairFinset (e_fn j) = {v₀, w} :=
          (ht_complete v₀ hv₀_St w hw_St).mpr hne_s
        dsimp only [idx]
        rw [@dif_pos _ (Classical.propDecidable _) hex_w]
        exact Classical.choose_spec hex_w

      let F_J0 : Finset (Fin m) := (∅ : Finset (Fin m)) ∪ W₃.image idx
      let F₀ : Finset (Fin (n₀ + m)) := F_J0.image (fc1tMidVert n₀)

      have hJt_eq : J_t = F_J0 := by
        ext j
        change j ∈ Finset.univ.filter (fun j : Fin m => fc1tPairFinset (e_fn j) ⊆ S_t) ↔
          j ∈ (∅ : Finset (Fin m)) ∪ W₃.image idx
        simp only [Finset.empty_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image]
        constructor
        · intro hj_sub
          have hx_St : (e_fn j).1 ∈ insert v₀ W₃ := by
            rw [← hSt_ins]
            exact hj_sub (Finset.mem_insert_self _ _)
          have hy_St : (e_fn j).2 ∈ insert v₀ W₃ := by
            rw [← hSt_ins]
            exact hj_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          rcases Finset.mem_insert.mp hx_St with hx_v0 | hx_W3
          · rcases Finset.mem_insert.mp hy_St with hy_v0 | hy_W3
            · exact False.elim ((he_valid j).1 (hx_v0.trans hy_v0.symm))
            · refine ⟨(e_fn j).2, hy_W3, (he_inj _ _ ?_).symm⟩
              rw [(hIdx_W3 _ hy_W3).2]
              change ({(e_fn j).1, (e_fn j).2} : Finset (Fin n₀)) = _
              rw [hx_v0]
          · rcases Finset.mem_insert.mp hy_St with hy_v0 | hy_W3
            · refine ⟨(e_fn j).1, hx_W3, (he_inj _ _ ?_).symm⟩
              rw [(hIdx_W3 _ hx_W3).2]
              change ({(e_fn j).1, (e_fn j).2} : Finset (Fin n₀)) = _
              rw [hy_v0, Finset.pair_comm]
            · have hs1 := hW3_sign _ hx_W3
              have hs2 := hW3_sign _ hy_W3
              exact False.elim ((he_valid j).2 (hs1.trans hs2.symm))
        · rintro ⟨w, hw, rfl⟩
          rw [(hIdx_W3 w hw).2]
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact hv₀_St
          · have hw' : u ∈ W₃ := (Finset.mem_singleton.mp hu') ▸ hw
            exact Finset.mem_of_mem_erase (hw' : u ∈ S_t.erase v₀)

      have hPm_eq : P_m = fc1tsSymFrom e_fn 0 [(insert v₀ W₃, ∅)] m le_rfl := by
        change fc1tsSymFrom e_fn 0 [(S_t, ∅)] m le_rfl = _
        rw [← hSt_ins]

      obtain ⟨hFJ0_card, hPkt0, hApex0, hWmax0⟩ :=
        hStarPkt 0 (Nat.zero_le m) v₀ W₃ ∅ idx hv₀_notW3 hW3_ne
          (by simp [hW3_card]) (fun j hj => absurd hj (Finset.notMem_empty j)) hW3_sign hIdx_W3

      obtain ⟨hF0_card, hF0_X0, hF0_tau, hVj0, hNeg0, hPos0⟩ :=
        hReadPkt (fc1tsSymFrom e_fn 0 [(insert v₀ W₃, ∅)] m le_rfl) v₀ W₃ F_J0 F₀ rfl
          (fun vj hvj => hPm_eq.symm ▸ hvj) hFJ0_card hW3_sign hPkt0 hApex0 hWmax0

      have hNorm0_iff : ∀ f : Finset (Fin (n₀ + m)), IsFC1tTetNormalTri e_fn t f ↔ f = F₀ := by
        intro f
        simp only [IsFC1tTetNormalTri]
        change (f.card = 3 ∧ f ⊆ J_t.image (fc1tMidVert n₀) ∧ _) ↔ f = F₀
        rw [hJt_eq]
        constructor
        · rintro ⟨hf_c, hf_sub, _⟩
          have hf_sub' : f ⊆ F₀ := hf_sub
          exact Finset.eq_of_subset_of_card_le hf_sub' (by rw [hF0_card, hf_c])
        · rintro rfl
          refine ⟨hF0_card, Finset.Subset.rfl, fun j_min hj_min _ j_opp hj_opp _ x hx => ?_⟩
          have hj_min' : j_min ∈ F_J0 := hJt_eq ▸ hj_min
          have hj_opp' : j_opp ∈ F_J0 := hJt_eq ▸ hj_opp
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_image_of_mem _ hj_min'
          · rw [Finset.mem_singleton.mp hx']
            exact Finset.mem_image_of_mem _ hj_opp'

      refine ⟨?_, ?_, ?_, ?_⟩
      · intro τ hτ
        obtain ⟨vj, hvj_Pm, hvj_eq⟩ := hTau_to_Pm τ hτ
        rw [hPm_eq] at hvj_Pm
        obtain ⟨h1, h2, h3, _⟩ := hVj0 vj hvj_Pm
        rw [hvj_eq] at h1 h2 h3
        exact ⟨h1, h2, h3⟩
      · intro f
        rw [hNorm0_iff f]
        constructor
        · rintro ⟨hf_c, hf_X0, τ, hτ, hf_sub⟩
          obtain ⟨vj, hvj_Pm, hvj_eq⟩ := hTau_to_Pm τ hτ
          rw [hPm_eq] at hvj_Pm
          have hSubInter : f ⊆ symSet vj ∩ X₀ :=
            Finset.subset_inter (hvj_eq.symm ▸ hf_sub) hf_X0
          have hSubF0 : f ⊆ F₀ := hSubInter.trans (hVj0 vj hvj_Pm).2.2.2
          exact Finset.eq_of_subset_of_card_le hSubF0 (by rw [hF0_card, hf_c])
        · rintro rfl
          exact ⟨hF0_card, hF0_X0, hF0_tau⟩
      · rintro e _ he_X0 ⟨τ, hτ, he_sub⟩
        obtain ⟨vj, hvj_Pm, hvj_eq⟩ := hTau_to_Pm τ hτ
        rw [hPm_eq] at hvj_Pm
        have hSubInter : e ⊆ symSet vj ∩ X₀ :=
          Finset.subset_inter (hvj_eq.symm ▸ he_sub) he_X0
        exact ⟨F₀, (hNorm0_iff F₀).mpr rfl, hSubInter.trans (hVj0 vj hvj_Pm).2.2.2⟩
      · intro f hf
        rw [(hNorm0_iff f).mp hf]
        exact ⟨hNeg0, hPos0⟩

    · 
      have hj0_Jt : j₀ ∈ J_t := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀_sub⟩
      let j_first : Fin m := J_t.min' ⟨j₀, hj0_Jt⟩
      have hj_first_Jt : j_first ∈ J_t := Finset.min'_mem J_t ⟨j₀, hj0_Jt⟩
      have hj_first_sub : fc1tPairFinset (e_fn j_first) ⊆ S_t :=
        (Finset.mem_filter.mp hj_first_Jt).2
      have hj_before : ∀ j : Fin m, j.val < j_first.val →
          ¬ (fc1tPairFinset (e_fn j) ⊆ zhTetFinset t) := by
        intro j hj_lt hj_sub
        have hj_in : j ∈ J_t := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_sub⟩
        have hle : j_first ≤ j := Finset.min'_le J_t j hj_in
        exact absurd (Fin.le_iff_val_le_val.mp hle) (by omega)

      let a₀ : Fin n₀ := (e_fn j_first).1
      let b₀ : Fin n₀ := (e_fn j_first).2
      have ha₀_St : a₀ ∈ S_t := hj_first_sub (Finset.mem_insert_self _ _)
      have hb₀_St : b₀ ∈ S_t :=
        hj_first_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hab₀_ne : a₀ ≠ b₀ := (he_valid j_first).1
      have hab₀_sne : σ₀ a₀ ≠ σ₀ b₀ := (he_valid j_first).2
      have hb₀_sign : σ₀ b₀ = -σ₀ a₀ := by
        rcases hσ₀ a₀ with ha | ha <;> rcases hσ₀ b₀ with hb | hb <;> omega

      let W₁ : Finset (Fin n₀) := S_t.filter (fun u => σ₀ u = σ₀ a₀)
      let W₂ : Finset (Fin n₀) := S_t.filter (fun u => σ₀ u = σ₀ b₀)

      have hW1_card : W₁.card = 2 := by
        rcases hσ₀ a₀ with ha | ha
        · have hEq : W₁ = S_neg := Finset.filter_congr fun u _ => by rw [ha]
          rw [hEq, hNeg2]
        · have hEq : W₁ = S_pos := Finset.filter_congr fun u _ => by rw [ha]
          rw [hEq, hPos2]
      have hW2_card : W₂.card = 2 := by
        rcases hσ₀ b₀ with hb | hb
        · have hEq : W₂ = S_neg := Finset.filter_congr fun u _ => by rw [hb]
          rw [hEq, hNeg2]
        · have hEq : W₂ = S_pos := Finset.filter_congr fun u _ => by rw [hb]
          rw [hEq, hPos2]

      have ha₀_W1 : a₀ ∈ W₁ := Finset.mem_filter.mpr ⟨ha₀_St, rfl⟩
      have hb₀_W2 : b₀ ∈ W₂ := Finset.mem_filter.mpr ⟨hb₀_St, rfl⟩

      have hErase_a0_card : (W₁.erase a₀).card = 1 := by
        rw [Finset.card_erase_of_mem ha₀_W1, hW1_card]
      obtain ⟨a₁, ha₁_erase_eq⟩ := Finset.card_eq_one.mp hErase_a0_card
      have ha₁_mem_erase : a₁ ∈ W₁.erase a₀ := ha₁_erase_eq ▸ Finset.mem_singleton_self a₁
      obtain ⟨ha₁_ne_a₀, ha₁_W1⟩ := Finset.mem_erase.mp ha₁_mem_erase
      obtain ⟨ha₁_St, ha₁_sign⟩ := Finset.mem_filter.mp ha₁_W1
      have hW1_pair : W₁ = {a₀, a₁} := by
        rw [← Finset.insert_erase ha₀_W1, ha₁_erase_eq]

      have hErase_b0_card : (W₂.erase b₀).card = 1 := by
        rw [Finset.card_erase_of_mem hb₀_W2, hW2_card]
      obtain ⟨b₁, hb₁_erase_eq⟩ := Finset.card_eq_one.mp hErase_b0_card
      have hb₁_mem_erase : b₁ ∈ W₂.erase b₀ := hb₁_erase_eq ▸ Finset.mem_singleton_self b₁
      obtain ⟨hb₁_ne_b₀, hb₁_W2⟩ := Finset.mem_erase.mp hb₁_mem_erase
      obtain ⟨hb₁_St, hb₁_sign⟩ := Finset.mem_filter.mp hb₁_W2
      have hW2_pair : W₂ = {b₀, b₁} := by
        rw [← Finset.insert_erase hb₀_W2, hb₁_erase_eq]

      have ha₀_ne_b₁ : a₀ ≠ b₁ := fun h => hab₀_sne (hb₁_sign ▸ congrArg σ₀ h)
      have ha₁_ne_b₀ : a₁ ≠ b₀ := fun h => hab₀_sne (ha₁_sign ▸ congrArg σ₀ h)
      have ha₁_ne_b₁ : a₁ ≠ b₁ := fun h => hab₀_sne (ha₁_sign ▸ hb₁_sign ▸ congrArg σ₀ h)

      have hSt_four : S_t = {a₀, a₁, b₀, b₁} := by
        ext u
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hu
          have hsign_or : σ₀ u = σ₀ a₀ ∨ σ₀ u = σ₀ b₀ := by
            rcases hσ₀ u with hu_s | hu_s <;> rcases hσ₀ a₀ with ha_s | ha_s <;> omega
          rcases hsign_or with hs_a | hs_b
          · have hu_W1 : u ∈ W₁ := Finset.mem_filter.mpr ⟨hu, hs_a⟩
            rw [hW1_pair] at hu_W1
            rcases Finset.mem_insert.mp hu_W1 with rfl | hu'
            · exact Or.inl rfl
            · exact Or.inr (Or.inl (Finset.mem_singleton.mp hu'))
          · have hu_W2 : u ∈ W₂ := Finset.mem_filter.mpr ⟨hu, hs_b⟩
            rw [hW2_pair] at hu_W2
            rcases Finset.mem_insert.mp hu_W2 with rfl | hu'
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp hu')))
        · rintro (rfl | rfl | rfl | rfl)
          · exact ha₀_St
          · exact ha₁_St
          · exact hb₀_St
          · exact hb₁_St

      have hErase_b0_St : S_t.erase b₀ = insert b₁ W₁ := by
        ext u
        rw [hSt_four, hW1_pair]
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, rfl | rfl | rfl | rfl⟩
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact False.elim (hne rfl)
          · exact Or.inl rfl
        · rintro (rfl | rfl | rfl)
          · exact ⟨hb₁_ne_b₀, Or.inr (Or.inr (Or.inr rfl))⟩
          · exact ⟨hab₀_ne, Or.inl rfl⟩
          · exact ⟨ha₁_ne_b₀, Or.inr (Or.inl rfl)⟩

      have hErase_a0_St : S_t.erase a₀ = insert a₁ W₂ := by
        ext u
        rw [hSt_four, hW2_pair]
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, rfl | rfl | rfl | rfl⟩
          · exact False.elim (hne rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl)
          · exact ⟨ha₁_ne_a₀, Or.inr (Or.inl rfl)⟩
          · exact ⟨hab₀_ne.symm, Or.inr (Or.inr (Or.inl rfl))⟩
          · exact ⟨ha₀_ne_b₁.symm, Or.inr (Or.inr (Or.inr rfl))⟩

      have hStep_first : fc1tsSymStep j_first (e_fn j_first) [(S_t, ∅)] =
          [(insert b₁ W₁, {j_first}), (insert a₁ W₂, {j_first})] := by
        have hHit : (e_fn j_first).1 ∈ S_t ∧ (e_fn j_first).2 ∈ S_t := ⟨ha₀_St, hb₀_St⟩
        have hSing : (insert j_first ∅ : Finset (Fin m)) = {j_first} := by
          ext x
          simp
        simp only [fc1tsSymStep, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          hHit, and_self, ↓reduceIte]
        change [(S_t.erase b₀, insert j_first ∅), (S_t.erase a₀, insert j_first ∅)] = _
        rw [hErase_b0_St, hErase_a0_St, hSing]

      obtain ⟨j_opp, hj_opp_pair⟩ :=
        (ht_complete b₁ hb₁_St a₁ ha₁_St).mpr (by rw [hb₁_sign, ha₁_sign]; exact hab₀_sne.symm)
      obtain ⟨j_ab, hj_ab_pair⟩ :=
        (ht_complete b₁ hb₁_St a₀ ha₀_St).mpr (by rw [hb₁_sign]; exact hab₀_sne.symm)
      obtain ⟨j_ba, hj_ba_pair⟩ :=
        (ht_complete a₁ ha₁_St b₀ hb₀_St).mpr (by rw [ha₁_sign]; exact hab₀_sne)

      have hj_first_pair : fc1tPairFinset (e_fn j_first) = {a₀, b₀} := rfl

      have hj_opp_Jt : j_opp ∈ J_t := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hj_opp_pair]
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact hb₁_St
        · exact (Finset.mem_singleton.mp hu') ▸ ha₁_St
      have hj_ab_Jt : j_ab ∈ J_t := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hj_ab_pair]
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact hb₁_St
        · exact (Finset.mem_singleton.mp hu') ▸ ha₀_St
      have hj_ba_Jt : j_ba ∈ J_t := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hj_ba_pair]
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact ha₁_St
        · exact (Finset.mem_singleton.mp hu') ▸ hb₀_St

      have hne_fo : j_first ≠ j_opp := by
        intro hEq
        have hP : ({a₀, b₀} : Finset (Fin n₀)) = {b₁, a₁} := by
          rw [← hj_first_pair, hEq, hj_opp_pair]
        have hm : a₀ ∈ ({b₁, a₁} : Finset (Fin n₀)) := by rw [← hP]; simp
        rcases Finset.mem_insert.mp hm with h | h
        · exact ha₀_ne_b₁ h
        · exact ha₁_ne_a₀ (Finset.mem_singleton.mp h).symm
      have hne_fab : j_first ≠ j_ab := by
        intro hEq
        have hP : ({a₀, b₀} : Finset (Fin n₀)) = {b₁, a₀} := by
          rw [← hj_first_pair, hEq, hj_ab_pair]
        have hm : b₀ ∈ ({b₁, a₀} : Finset (Fin n₀)) := by rw [← hP]; simp
        rcases Finset.mem_insert.mp hm with h | h
        · exact hb₁_ne_b₀ h.symm
        · exact hab₀_ne (Finset.mem_singleton.mp h).symm
      have hne_fba : j_first ≠ j_ba := by
        intro hEq
        have hP : ({a₀, b₀} : Finset (Fin n₀)) = {a₁, b₀} := by
          rw [← hj_first_pair, hEq, hj_ba_pair]
        have hm : a₀ ∈ ({a₁, b₀} : Finset (Fin n₀)) := by rw [← hP]; simp
        rcases Finset.mem_insert.mp hm with h | h
        · exact ha₁_ne_a₀ h.symm
        · exact hab₀_ne (Finset.mem_singleton.mp h)
      have hne_abo : j_ab ≠ j_opp := by
        intro hEq
        have hP : ({b₁, a₀} : Finset (Fin n₀)) = {b₁, a₁} := by
          rw [← hj_ab_pair, hEq, hj_opp_pair]
        have hm : a₀ ∈ ({b₁, a₁} : Finset (Fin n₀)) := by rw [← hP]; simp
        rcases Finset.mem_insert.mp hm with h | h
        · exact ha₀_ne_b₁ h
        · exact ha₁_ne_a₀ (Finset.mem_singleton.mp h).symm
      have hne_bao : j_ba ≠ j_opp := by
        intro hEq
        have hP : ({a₁, b₀} : Finset (Fin n₀)) = {b₁, a₁} := by
          rw [← hj_ba_pair, hEq, hj_opp_pair]
        have hm : b₀ ∈ ({b₁, a₁} : Finset (Fin n₀)) := by rw [← hP]; simp
        rcases Finset.mem_insert.mp hm with h | h
        · exact hb₁_ne_b₀ h.symm
        · exact ha₁_ne_b₀ (Finset.mem_singleton.mp h).symm
      have hne_abba : j_ab ≠ j_ba := by
        intro hEq
        have hP : ({b₁, a₀} : Finset (Fin n₀)) = {a₁, b₀} := by
          rw [← hj_ab_pair, hEq, hj_ba_pair]
        have hm : a₀ ∈ ({a₁, b₀} : Finset (Fin n₀)) := by rw [← hP]; simp
        rcases Finset.mem_insert.mp hm with h | h
        · exact ha₁_ne_a₀ h.symm
        · exact hab₀_ne (Finset.mem_singleton.mp h)

      let r₀ : ℕ := j_first.val + 1
      have hr₀ : r₀ ≤ m := j_first.isLt

      have hlt_opp : r₀ ≤ j_opp.val := by
        have hle := Fin.le_iff_val_le_val.mp (Finset.min'_le J_t j_opp hj_opp_Jt)
        have hne : j_first.val ≠ j_opp.val := fun hv => hne_fo (Fin.ext hv)
        omega
      have hlt_ab : r₀ ≤ j_ab.val := by
        have hle := Fin.le_iff_val_le_val.mp (Finset.min'_le J_t j_ab hj_ab_Jt)
        have hne : j_first.val ≠ j_ab.val := fun hv => hne_fab (Fin.ext hv)
        omega
      have hlt_ba : r₀ ≤ j_ba.val := by
        have hle := Fin.le_iff_val_le_val.mp (Finset.min'_le J_t j_ba hj_ba_Jt)
        have hne : j_first.val ≠ j_ba.val := fun hv => hne_fba (Fin.ext hv)
        omega

      let idx₁ : Fin n₀ → Fin m := fun w => if w = a₀ then j_ab else j_opp
      let idx₂ : Fin n₀ → Fin m := fun w => if w = b₀ then j_ba else j_opp

      have hIdx1 : ∀ w ∈ W₁, r₀ ≤ (idx₁ w).val ∧ fc1tPairFinset (e_fn (idx₁ w)) = {b₁, w} := by
        intro w hw
        rw [hW1_pair] at hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · simp only [idx₁, ↓reduceIte]
          exact ⟨hlt_ab, hj_ab_pair⟩
        · rw [Finset.mem_singleton.mp hw']
          simp only [idx₁, ha₁_ne_a₀, ↓reduceIte]
          exact ⟨hlt_opp, hj_opp_pair⟩

      have hIdx2 : ∀ w ∈ W₂, r₀ ≤ (idx₂ w).val ∧ fc1tPairFinset (e_fn (idx₂ w)) = {a₁, w} := by
        intro w hw
        rw [hW2_pair] at hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · simp only [idx₂, ↓reduceIte]
          exact ⟨hlt_ba, hj_ba_pair⟩
        · rw [Finset.mem_singleton.mp hw']
          simp only [idx₂, hb₁_ne_b₀, ↓reduceIte]
          exact ⟨hlt_opp, hj_opp_pair.trans (Finset.pair_comm b₁ a₁)⟩

      have hb₁_notW1 : b₁ ∉ W₁ := by
        rw [hW1_pair]
        simp [ha₀_ne_b₁.symm, ha₁_ne_b₁.symm]
      have ha₁_notW2 : a₁ ∉ W₂ := by
        rw [hW2_pair]
        simp [ha₁_ne_b₀, ha₁_ne_b₁]

      have hW1_sign : ∀ w ∈ W₁, σ₀ w = -σ₀ b₁ := by
        intro w hw
        have h1 := (Finset.mem_filter.mp hw).2
        rw [h1, hb₁_sign, hb₀_sign, neg_neg]
      have hW2_sign : ∀ w ∈ W₂, σ₀ w = -σ₀ a₁ := by
        intro w hw
        have h1 := (Finset.mem_filter.mp hw).2
        rw [h1, ha₁_sign, hb₀_sign]

      let L_pkt1 := fc1tsSymFrom e_fn r₀ [(insert b₁ W₁, {j_first})] m le_rfl
      let L_pkt2 := fc1tsSymFrom e_fn r₀ [(insert a₁ W₂, {j_first})] m le_rfl
      let F_J1 : Finset (Fin m) := ({j_first} : Finset (Fin m)) ∪ W₁.image idx₁
      let F_J2 : Finset (Fin m) := ({j_first} : Finset (Fin m)) ∪ W₂.image idx₂
      let F₁ : Finset (Fin (n₀ + m)) := F_J1.image (fc1tMidVert n₀)
      let F₂ : Finset (Fin (n₀ + m)) := F_J2.image (fc1tMidVert n₀)

      have hPm_split : P_m = L_pkt1 ++ L_pkt2 := by
        have hAtR0 : fc1tsSymFrom e_fn 0 [(S_t, ∅)] r₀ hr₀ =
            [(insert b₁ W₁, {j_first})] ++ [(insert a₁ W₂, {j_first})] := by
          dsimp only [r₀, fc1tsSymFrom]
          simp only [Nat.not_lt_zero, ↓reduceIte]
          have hfin_eq : (⟨j_first.val, Nat.lt_of_succ_le hr₀⟩ : Fin m) = j_first := rfl
          rw [hfin_eq, hInactPref j_first.val (Nat.le_of_succ_le hr₀) hj_before, hStep_first]
          rfl
        dsimp only [P_m, L_pkt1, L_pkt2]
        rw [hSymCut r₀ hr₀ m le_rfl hr₀]
        change fc1tsSymFrom e_fn r₀ (fc1tsSymFrom e_fn 0 [(S_t, ∅)] r₀ hr₀) m le_rfl = _
        rw [hAtR0, hSymAppend]

      obtain ⟨hFJ1_card, hPkt1, hApex1, hWmax1⟩ :=
        hStarPkt r₀ hr₀ b₁ W₁ {j_first} idx₁ hb₁_notW1 ⟨a₀, ha₀_W1⟩
          (by simp [hW1_card])
          (fun j hj => by rw [Finset.mem_singleton.mp hj]; exact Nat.lt_succ_self _)
          hW1_sign hIdx1

      obtain ⟨hFJ2_card, hPkt2, hApex2, hWmax2⟩ :=
        hStarPkt r₀ hr₀ a₁ W₂ {j_first} idx₂ ha₁_notW2 ⟨b₀, hb₀_W2⟩
          (by simp [hW2_card])
          (fun j hj => by rw [Finset.mem_singleton.mp hj]; exact Nat.lt_succ_self _)
          hW2_sign hIdx2

      obtain ⟨hF1_card, hF1_X0, hF1_tau, hVj1, hNeg1, hPos1⟩ :=
        hReadPkt L_pkt1 b₁ W₁ F_J1 F₁ rfl
          (fun vj hvj => hPm_split.symm ▸ List.mem_append_left _ hvj)
          hFJ1_card hW1_sign hPkt1 hApex1 hWmax1

      obtain ⟨hF2_card, hF2_X0, hF2_tau, hVj2, hNeg2_fl, hPos2_fl⟩ :=
        hReadPkt L_pkt2 a₁ W₂ F_J2 F₂ rfl
          (fun vj hvj => hPm_split.symm ▸ List.mem_append_right _ hvj)
          hFJ2_card hW2_sign hPkt2 hApex2 hWmax2

      have hJt_four : J_t = {j_first, j_opp, j_ab, j_ba} := by
        ext j
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hj
          have hj_sub : fc1tPairFinset (e_fn j) ⊆ S_t := (Finset.mem_filter.mp hj).2
          have hx : (e_fn j).1 ∈ S_t := hj_sub (Finset.mem_insert_self _ _)
          have hy : (e_fn j).2 ∈ S_t :=
            hj_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          rw [hSt_four] at hx hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          have hPair_cases : fc1tPairFinset (e_fn j) = {a₀, b₀} ∨
              fc1tPairFinset (e_fn j) = {b₁, a₁} ∨
              fc1tPairFinset (e_fn j) = {b₁, a₀} ∨
              fc1tPairFinset (e_fn j) = {a₁, b₀} := by
            unfold fc1tPairFinset
            rcases hx with hx0 | hx1 | hx2 | hx3 <;>
            rcases hy with hy0 | hy1 | hy2 | hy3
            · exact False.elim ((he_valid j).1 (hx0.trans hy0.symm))
            · exact False.elim ((he_valid j).2 (by rw [hx0, hy1, ha₁_sign]))
            · rw [hx0, hy2]; exact Or.inl rfl
            · rw [hx0, hy3, Finset.pair_comm a₀ b₁]; exact Or.inr (Or.inr (Or.inl rfl))
            · exact False.elim ((he_valid j).2 (by rw [hx1, hy0, ha₁_sign]))
            · exact False.elim ((he_valid j).1 (hx1.trans hy1.symm))
            · rw [hx1, hy2]; exact Or.inr (Or.inr (Or.inr rfl))
            · rw [hx1, hy3, Finset.pair_comm a₁ b₁]; exact Or.inr (Or.inl rfl)
            · rw [hx2, hy0, Finset.pair_comm b₀ a₀]; exact Or.inl rfl
            · rw [hx2, hy1, Finset.pair_comm b₀ a₁]; exact Or.inr (Or.inr (Or.inr rfl))
            · exact False.elim ((he_valid j).1 (hx2.trans hy2.symm))
            · exact False.elim ((he_valid j).2 (by rw [hx2, hy3, hb₁_sign]))
            · rw [hx3, hy0]; exact Or.inr (Or.inr (Or.inl rfl))
            · rw [hx3, hy1]; exact Or.inr (Or.inl rfl)
            · exact False.elim ((he_valid j).2 (by rw [hx3, hy2, hb₁_sign]))
            · exact False.elim ((he_valid j).1 (hx3.trans hy3.symm))
          rcases hPair_cases with hp | hp | hp | hp
          · exact Or.inl (he_inj _ _ (hp.trans hj_first_pair.symm))
          · exact Or.inr (Or.inl (he_inj _ _ (hp.trans hj_opp_pair.symm)))
          · exact Or.inr (Or.inr (Or.inl (he_inj _ _ (hp.trans hj_ab_pair.symm))))
          · exact Or.inr (Or.inr (Or.inr (he_inj _ _ (hp.trans hj_ba_pair.symm))))
        · rintro (rfl | rfl | rfl | rfl)
          · exact hj_first_Jt
          · exact hj_opp_Jt
          · exact hj_ab_Jt
          · exact hj_ba_Jt

      have hOpp_sdiff : fc1tPairFinset (e_fn j_opp) = S_t \ fc1tPairFinset (e_fn j_first) := by
        rw [hj_opp_pair, hj_first_pair, hSt_four]
        ext u
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inr (Or.inr rfl)), fun h => h.elim ha₀_ne_b₁.symm hb₁_ne_b₀⟩
          · exact ⟨Or.inr (Or.inl rfl), fun h => h.elim ha₁_ne_a₀ ha₁_ne_b₀⟩
        · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩
          · exact False.elim (hnot (Or.inl rfl))
          · exact Or.inr rfl
          · exact False.elim (hnot (Or.inr rfl))
          · exact Or.inl rfl

      let m_first := fc1tMidVert n₀ j_first
      let m_opp := fc1tMidVert n₀ j_opp
      let m_ab := fc1tMidVert n₀ j_ab
      let m_ba := fc1tMidVert n₀ j_ba

      have hFJ1_triple : F_J1 = {j_first, j_ab, j_opp} := by
        dsimp only [F_J1]
        rw [hW1_pair]
        ext j
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.image_insert,
          Finset.image_singleton, Finset.mem_insert, idx₁, ↓reduceIte, ha₁_ne_a₀]
      have hFJ2_triple : F_J2 = {j_first, j_ba, j_opp} := by
        dsimp only [F_J2]
        rw [hW2_pair]
        ext j
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.image_insert,
          Finset.image_singleton, Finset.mem_insert, idx₂, ↓reduceIte, hb₁_ne_b₀]
      have hF1_triple : F₁ = {m_first, m_ab, m_opp} := by
        dsimp only [F₁, m_first, m_ab, m_opp]
        rw [hFJ1_triple]
        simp
      have hF2_triple : F₂ = {m_first, m_ba, m_opp} := by
        dsimp only [F₂, m_first, m_ba, m_opp]
        rw [hFJ2_triple]
        simp

      have hNorm2_iff : ∀ f : Finset (Fin (n₀ + m)),
          IsFC1tTetNormalTri e_fn t f ↔ (f = F₁ ∨ f = F₂) := by
        intro f
        simp only [IsFC1tTetNormalTri]
        change (f.card = 3 ∧ f ⊆ J_t.image (fc1tMidVert n₀) ∧ _) ↔ _
        constructor
        · rintro ⟨hf_c, hf_sub, hf_diag⟩
          have hDiag : ({m_first, m_opp} : Finset (Fin (n₀ + m))) ⊆ f :=
            hf_diag j_first hj_first_Jt (fun j' hj' => Finset.min'_le J_t j' hj')
              j_opp hj_opp_Jt hOpp_sdiff
          have hm_first_f : m_first ∈ f := hDiag (Finset.mem_insert_self _ _)
          have hm_opp_f : m_opp ∈ f :=
            hDiag (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          have hm_ne_fo : m_opp ≠ m_first := fun h => hne_fo (hMid_inj h).symm
          have hm_opp_er1 : m_opp ∈ f.erase m_first :=
            Finset.mem_erase.mpr ⟨hm_ne_fo, hm_opp_f⟩
          have hcard_er2 : ((f.erase m_first).erase m_opp).card = 1 := by
            rw [Finset.card_erase_of_mem hm_opp_er1, Finset.card_erase_of_mem hm_first_f, hf_c]
          obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hcard_er2
          have hz_mem_er2 : z ∈ (f.erase m_first).erase m_opp :=
            hz_eq ▸ Finset.mem_singleton_self z
          obtain ⟨hz_ne_opp, hz_er1⟩ := Finset.mem_erase.mp hz_mem_er2
          obtain ⟨hz_ne_first, hz_f⟩ := Finset.mem_erase.mp hz_er1
          have hf_eq_z : f = {m_first, z, m_opp} := by
            have h1 : f.erase m_first = insert m_opp {z} := by
              rw [← hz_eq, Finset.insert_erase hm_opp_er1]
            have h2 : f = insert m_first (insert m_opp {z}) := by
              rw [← h1, Finset.insert_erase hm_first_f]
            rw [h2]
            ext x
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (rfl | rfl | rfl)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr rfl)
              · exact Or.inr (Or.inl rfl)
            · rintro (rfl | rfl | rfl)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr rfl)
              · exact Or.inr (Or.inl rfl)
          have hz_4 : z ∈ ({m_first, m_opp, m_ab, m_ba} : Finset (Fin (n₀ + m))) := by
            have hz_img := hf_sub hz_f
            rw [hJt_four] at hz_img
            simpa only [Finset.image_insert, Finset.image_singleton] using hz_img
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_4
          rcases hz_4 with rfl | rfl | rfl | rfl
          · exact False.elim (hz_ne_first rfl)
          · exact False.elim (hz_ne_opp rfl)
          · left
            rw [hf_eq_z, hF1_triple]
          · right
            rw [hf_eq_z, hF2_triple]
        · intro hf_or
          have hDiag_sub : ({m_first, m_opp} : Finset (Fin (n₀ + m))) ⊆ f ∧
              f.card = 3 ∧ f ⊆ J_t.image (fc1tMidVert n₀) := by
            rcases hf_or with rfl | rfl
            · refine ⟨?_, hF1_card, ?_⟩
              · rw [hF1_triple]
                intro x hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                rcases hx with rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inr rfl)
              · rw [hF1_triple, hJt_four]
                intro x hx
                simp only [Finset.image_insert, Finset.image_singleton,
                  Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                rcases hx with rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inr (Or.inl rfl)
            · refine ⟨?_, hF2_card, ?_⟩
              · rw [hF2_triple]
                intro x hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                rcases hx with rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inr rfl)
              · rw [hF2_triple, hJt_four]
                intro x hx
                simp only [Finset.image_insert, Finset.image_singleton,
                  Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                rcases hx with rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inr (Or.inr rfl))
                · exact Or.inr (Or.inl rfl)
          refine ⟨hDiag_sub.2.1, hDiag_sub.2.2, ?_⟩
          intro j_min hj_min hmin_le j_opp' _ hj_opp'_eq
          have hj_min_eq : j_min = j_first :=
            le_antisymm (hmin_le j_first hj_first_Jt) (Finset.min'_le J_t j_min hj_min)
          subst hj_min_eq
          have hj_opp'_eq2 : j_opp' = j_opp :=
            he_inj j_opp' j_opp (hj_opp'_eq.trans hOpp_sdiff.symm)
          subst hj_opp'_eq2
          exact hDiag_sub.1

      refine ⟨?_, ?_, ?_, ?_⟩
      · intro τ hτ
        obtain ⟨vj, hvj_Pm, hvj_eq⟩ := hTau_to_Pm τ hτ
        rw [hPm_split, List.mem_append] at hvj_Pm
        rcases hvj_Pm with hvj1 | hvj2
        · obtain ⟨h1, h2, h3, _⟩ := hVj1 vj hvj1
          rw [hvj_eq] at h1 h2 h3
          exact ⟨h1, h2, h3⟩
        · obtain ⟨h1, h2, h3, _⟩ := hVj2 vj hvj2
          rw [hvj_eq] at h1 h2 h3
          exact ⟨h1, h2, h3⟩
      · intro f
        rw [hNorm2_iff f]
        constructor
        · rintro ⟨hf_c, hf_X0, τ, hτ, hf_sub⟩
          obtain ⟨vj, hvj_Pm, hvj_eq⟩ := hTau_to_Pm τ hτ
          have hSubInter : f ⊆ symSet vj ∩ X₀ :=
            Finset.subset_inter (hvj_eq.symm ▸ hf_sub) hf_X0
          rw [hPm_split, List.mem_append] at hvj_Pm
          rcases hvj_Pm with hvj1 | hvj2
          · left
            exact Finset.eq_of_subset_of_card_le
              (hSubInter.trans (hVj1 vj hvj1).2.2.2) (by rw [hF1_card, hf_c])
          · right
            exact Finset.eq_of_subset_of_card_le
              (hSubInter.trans (hVj2 vj hvj2).2.2.2) (by rw [hF2_card, hf_c])
        · rintro (rfl | rfl)
          · exact ⟨hF1_card, hF1_X0, hF1_tau⟩
          · exact ⟨hF2_card, hF2_X0, hF2_tau⟩
      · rintro e _ he_X0 ⟨τ, hτ, he_sub⟩
        obtain ⟨vj, hvj_Pm, hvj_eq⟩ := hTau_to_Pm τ hτ
        have hSubInter : e ⊆ symSet vj ∩ X₀ :=
          Finset.subset_inter (hvj_eq.symm ▸ he_sub) he_X0
        rw [hPm_split, List.mem_append] at hvj_Pm
        rcases hvj_Pm with hvj1 | hvj2
        · exact ⟨F₁, (hNorm2_iff F₁).mpr (Or.inl rfl), hSubInter.trans (hVj1 vj hvj1).2.2.2⟩
        · exact ⟨F₂, (hNorm2_iff F₂).mpr (Or.inr rfl), hSubInter.trans (hVj2 vj hvj2).2.2.2⟩
      · intro f hf
        rcases (hNorm2_iff f).mp hf with rfl | rfl
        · exact ⟨hNeg1, hPos1⟩
        · exact ⟨hNeg2_fl, hPos2_fl⟩


theorem fc1t_normal_tris_verts_and_edge_mult_two : ∀ (K₀ : ZHCombMan3)
      (σ₀ : Fin K₀.n → ℤ)
      (m : ℕ)
      (e_fn : Fin m → Fin K₀.n × Fin K₀.n)
      (tris : List (Finset (Fin (K₀.n + m)))),
      IsFC1CombMan3 K₀ →
      0 < m →
      (∀ v : Fin K₀.n, σ₀ v = -1 ∨ σ₀ v = 1) →
      (∀ i j : Fin m, fc1tPairFinset (e_fn i) = fc1tPairFinset (e_fn j) → i = j) →
      (∀ j : Fin m,
        (e_fn j).1 ≠ (e_fn j).2 ∧
        σ₀ (e_fn j).1 ≠ σ₀ (e_fn j).2 ∧
        ∃ t ∈ K₀.tets, (e_fn j).1 ∈ zhTetFinset t ∧ (e_fn j).2 ∈ zhTetFinset t) →
      (∀ t ∈ K₀.tets,
        (∃ j : Fin m, fc1tPairFinset (e_fn j) ⊆ zhTetFinset t) →
        (∀ u ∈ zhTetFinset t, ∀ v ∈ zhTetFinset t,
          (∃ j : Fin m, fc1tPairFinset (e_fn j) = {u, v}) ↔ σ₀ u ≠ σ₀ v) ∧
        (∀ v ∈ zhTetFinset t, ∀ f : Finset (Fin K₀.n), K₀.isBdryFace f → v ∉ f)) →
      tris.Nodup →
      (∀ f : Finset (Fin (K₀.n + m)),
        f ∈ tris ↔ ∃ t ∈ K₀.tets, IsFC1tTetNormalTri e_fn t f) →
      surf2Verts (K₀.n + m) tris = fc1tSliceVerts K₀.n m ∧
      tris ≠ [] ∧
      (∀ f ∈ tris, f.card = 3) ∧
      (∀ e ∈ surf2Edges (K₀.n + m) tris,
        (tris.filter (fun f => decide (e ⊆ f))).length = 2) :=
by
  intro K₀ σ₀ m e_fn tris hFC1 hm hσ₀ he_inj he_valid ht_active hTrisNodup hTris_iff
  have hTetNodupMap : (K₀.tets.map zhTetFinset).Nodup := hFC1.2.1
  have hTetCard4 : ∀ t ∈ K₀.tets, (zhTetFinset t).card = 4 := hFC1.2.2.1
  have hFace12 : ∀ f : Finset (Fin K₀.n), f.card = 3 → (∃ t ∈ K₀.tets, f ⊆ zhTetFinset t) →
      (K₀.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 ∨
      (K₀.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2 := hFC1.2.2.2.2.1
  have hMid_inj : Function.Injective (fc1tMidVert K₀.n (m := m)) := by
    intro i j h
    have hval : (fc1tMidVert K₀.n i).val = (fc1tMidVert K₀.n j).val := congrArg Fin.val h
    dsimp [fc1tMidVert] at hval
    exact Fin.ext (by omega)
  have hMid_slice : ∀ j : Fin m, fc1tMidVert K₀.n j ∈ fc1tSliceVerts K₀.n m := by
    intro j
    dsimp [fc1tSliceVerts, fc1tMidVert]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right K₀.n j.val⟩
  have hSlice_iff : ∀ v : Fin (K₀.n + m),
      v ∈ fc1tSliceVerts K₀.n m ↔ ∃ j : Fin m, v = fc1tMidVert K₀.n j := by
    intro v
    constructor
    · intro hv
      have hv_ge : K₀.n ≤ v.val := (Finset.mem_filter.mp hv).2
      refine ⟨⟨v.val - K₀.n, Nat.sub_lt_left_of_lt_add hv_ge v.isLt⟩, ?_⟩
      ext
      dsimp [fc1tMidVert]
      omega
    · rintro ⟨j, rfl⟩
      exact hMid_slice j
  have hPair_card2 : ∀ j : Fin m, (fc1tPairFinset (e_fn j)).card = 2 :=
    fun j => Finset.card_pair (he_valid j).1
  let suppOf : Fin (K₀.n + m) → Finset (Fin K₀.n) := fun x =>
    if h : x.val < K₀.n then {⟨x.val, h⟩}
    else fc1tPairFinset (e_fn ⟨x.val - K₀.n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) x.isLt⟩)
  have hSupp_mid : ∀ j : Fin m, suppOf (fc1tMidVert K₀.n j) = fc1tPairFinset (e_fn j) := by
    intro j
    have hnot : ¬ (fc1tMidVert K₀.n j).val < K₀.n := by
      dsimp [fc1tMidVert]
      omega
    dsimp only [suppOf]
    simp only [hnot, ↓reduceDIte]
    apply congrArg (fun k : Fin m => fc1tPairFinset (e_fn k))
    ext
    dsimp [fc1tMidVert]
    omega
  have hSupp_injOn : Set.InjOn suppOf (fc1tSliceVerts K₀.n m : Set (Fin (K₀.n + m))) := by
    intro x₁ hx₁ x₂ hx₂ hEq
    obtain ⟨j₁, rfl⟩ := (hSlice_iff x₁).mp hx₁
    obtain ⟨j₂, rfl⟩ := (hSlice_iff x₂).mp hx₂
    rw [hSupp_mid, hSupp_mid] at hEq
    exact congrArg (fc1tMidVert K₀.n) (he_inj j₁ j₂ hEq)
  let φ : Fin m → Fin K₀.n × Fin K₀.n := fun j =>
    if σ₀ (e_fn j).1 = -1 then e_fn j else ((e_fn j).2, (e_fn j).1)
  have hφ_pair : ∀ j : Fin m,
      ({(φ j).1, (φ j).2} : Finset (Fin K₀.n)) = fc1tPairFinset (e_fn j) := by
    intro j
    dsimp only [φ, fc1tPairFinset]
    split_ifs
    · rfl
    · exact Finset.pair_comm (e_fn j).2 (e_fn j).1
  have hφ_signs : ∀ j : Fin m, σ₀ (φ j).1 = -1 ∧ σ₀ (φ j).2 = 1 := by
    intro j
    have hne_s := (he_valid j).2.1
    have hs1 := hσ₀ (e_fn j).1
    have hs2 := hσ₀ (e_fn j).2
    dsimp [φ]
    split_ifs with h1
    · exact ⟨h1, by omega⟩
    · dsimp only
      exact ⟨by omega, by omega⟩
  have hφ_inj : Function.Injective φ := by
    intro j₁ j₂ hEq
    apply he_inj
    rw [← hφ_pair j₁, ← hφ_pair j₂, hEq]
  have hParent_eq : ∀ t ∈ K₀.tets, ∀ f : Finset (Fin (K₀.n + m)),
      IsFC1tTetNormalTri e_fn t f → f.biUnion suppOf = zhTetFinset t := by
    intro t ht f hf
    rcases hf with ⟨hf_card, hf_sub, _⟩
    have hf_slice : f ⊆ fc1tSliceVerts K₀.n m := by
      intro x hx
      rcases Finset.mem_image.mp (hf_sub hx) with ⟨j, _, rfl⟩
      exact hMid_slice j
    let U_f : Finset (Fin K₀.n) := f.biUnion suppOf
    have hU_sub : U_f ⊆ zhTetFinset t := by
      refine Finset.biUnion_subset.mpr ?_
      intro x hx
      rcases Finset.mem_image.mp (hf_sub hx) with ⟨j, hj_Jt, rfl⟩
      rw [hSupp_mid]
      exact (Finset.mem_filter.mp hj_Jt).2
    have hU_le4 : U_f.card ≤ 4 := by
      have hle := Finset.card_le_card hU_sub
      rw [hTetCard4 t ht] at hle
      exact hle
    let ℰ : Finset (Finset (Fin K₀.n)) := f.image suppOf
    have hℰ_card : ℰ.card = 3 := by
      rw [Finset.card_image_of_injOn (hSupp_injOn.mono hf_slice), hf_card]
    have hℰ_pow : ℰ ⊆ U_f.powersetCard 2 := by
      intro E hE
      rcases Finset.mem_image.mp hE with ⟨x, hx_f, rfl⟩
      obtain ⟨j, hx_eq⟩ := (hSlice_iff x).mp (hf_slice hx_f)
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_biUnion_of_mem suppOf hx_f, ?_⟩
      rw [hx_eq, hSupp_mid]
      exact hPair_card2 j
    have hℰ_opp : ∀ E ∈ ℰ, ∀ u ∈ E, ∀ v ∈ E, u ≠ v → σ₀ u ≠ σ₀ v := by
      intro E hE u hu v hv huv
      rcases Finset.mem_image.mp hE with ⟨x, hx_f, rfl⟩
      obtain ⟨j, rfl⟩ := (hSlice_iff x).mp (hf_slice hx_f)
      rw [hSupp_mid] at hu hv
      dsimp [fc1tPairFinset] at hu hv
      rcases Finset.mem_insert.mp hu with rfl | hu2 <;>
        rcases Finset.mem_insert.mp hv with rfl | hv2
      · exact absurd rfl huv
      · rw [Finset.mem_singleton.mp hv2]
        exact (he_valid j).2.1
      · rw [Finset.mem_singleton.mp hu2]
        exact (he_valid j).2.1.symm
      · exfalso
        exact huv ((Finset.mem_singleton.mp hu2).trans (Finset.mem_singleton.mp hv2).symm)
    have hchoose : 3 ≤ Nat.choose U_f.card 2 := by
      have hle := Finset.card_le_card hℰ_pow
      rw [hℰ_card, Finset.card_powersetCard] at hle
      exact hle
    have hU_eq4 : U_f.card = 4 := by
      by_contra hne4
      have hlt4 : U_f.card = 0 ∨ U_f.card = 1 ∨ U_f.card = 2 ∨ U_f.card = 3 := by omega
      rcases hlt4 with h0 | h1 | h2 | h3
      · rw [h0] at hchoose; revert hchoose; decide
      · rw [h1] at hchoose; revert hchoose; decide
      · rw [h2] at hchoose; revert hchoose; decide
      · have hpow_card : (U_f.powersetCard 2).card = 3 := by
          rw [Finset.card_powersetCard, h3]
          decide
        have hℰ_eq : ℰ = U_f.powersetCard 2 :=
          Finset.eq_of_subset_of_card_le hℰ_pow (by omega)
        obtain ⟨u, v, w, huv, huw, hvw, hU_uvw⟩ := Finset.card_eq_three.mp h3
        have h_uv : ({u, v} : Finset (Fin K₀.n)) ∈ ℰ := by
          rw [hℰ_eq, Finset.mem_powersetCard, hU_uvw]
          refine ⟨?_, Finset.card_pair huv⟩
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          tauto
        have h_vw : ({v, w} : Finset (Fin K₀.n)) ∈ ℰ := by
          rw [hℰ_eq, Finset.mem_powersetCard, hU_uvw]
          refine ⟨?_, Finset.card_pair hvw⟩
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          tauto
        have h_uw : ({u, w} : Finset (Fin K₀.n)) ∈ ℰ := by
          rw [hℰ_eq, Finset.mem_powersetCard, hU_uvw]
          refine ⟨?_, Finset.card_pair huw⟩
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          tauto
        have hs_uv : σ₀ u ≠ σ₀ v :=
          hℰ_opp {u, v} h_uv u (Finset.mem_insert_self u _)
            v (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) huv
        have hs_vw : σ₀ v ≠ σ₀ w :=
          hℰ_opp {v, w} h_vw v (Finset.mem_insert_self v _)
            w (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)) hvw
        have hs_uw : σ₀ u ≠ σ₀ w :=
          hℰ_opp {u, w} h_uw u (Finset.mem_insert_self u _)
            w (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)) huw
        rcases hσ₀ u with hu_s | hu_s <;>
          rcases hσ₀ v with hv_s | hv_s <;>
          rcases hσ₀ w with hw_s | hw_s <;>
          omega
    exact Finset.eq_of_subset_of_card_le hU_sub (by rw [hTetCard4 t ht, hU_eq4])
  have hParent_unique : ∀ {t₁ t₂ : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n}
      {f : Finset (Fin (K₀.n + m))},
      t₁ ∈ K₀.tets → t₂ ∈ K₀.tets →
      IsFC1tTetNormalTri e_fn t₁ f → IsFC1tTetNormalTri e_fn t₂ f → t₁ = t₂ := by
    intro t₁ t₂ f ht₁ ht₂ hf₁ hf₂
    apply List.inj_on_of_nodup_map hTetNodupMap ht₁ ht₂
    rw [← hParent_eq t₁ ht₁ f hf₁, ← hParent_eq t₂ ht₂ f hf₂]
  have hActiveCard : ∀ t ∈ K₀.tets,
      (∃ j : Fin m, fc1tPairFinset (e_fn j) ⊆ zhTetFinset t) →
      let S_t := zhTetFinset t
      let J_t := Finset.univ.filter (fun j : Fin m => fc1tPairFinset (e_fn j) ⊆ S_t)
      let S_neg := S_t.filter (fun u => σ₀ u = -1)
      let S_pos := S_t.filter (fun u => σ₀ u = 1)
      S_neg.card + S_pos.card = 4 ∧
      (J_t.card = 3 ∨ J_t.card = 4) ∧
      (J_t.card = 4 ↔ S_neg.card = 2 ∧ S_pos.card = 2) := by
    intro t ht hex
    dsimp only
    let S_t := zhTetFinset t
    let J_t := Finset.univ.filter (fun j : Fin m => fc1tPairFinset (e_fn j) ⊆ S_t)
    let S_neg := S_t.filter (fun u => σ₀ u = -1)
    let S_pos := S_t.filter (fun u => σ₀ u = 1)
    have hiff_t := (ht_active t ht hex).1
    have hUnion : S_neg ∪ S_pos = S_t := by
      ext u
      simp only [S_neg, S_pos, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
      · intro hu
        rcases hσ₀ u with hneg | hpos
        · exact Or.inl ⟨hu, hneg⟩
        · exact Or.inr ⟨hu, hpos⟩
    have hDisj : Disjoint S_neg S_pos :=
      Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
    have hSum : S_neg.card + S_pos.card = 4 := by
      rw [← Finset.card_union_of_disjoint hDisj, hUnion]
      exact hTetCard4 t ht
    obtain ⟨j₀, hj₀⟩ := hex
    have hφ0_sub : ({(φ j₀).1, (φ j₀).2} : Finset (Fin K₀.n)) ⊆ S_t := by
      rwa [hφ_pair j₀]
    have hNegPos : 1 ≤ S_neg.card ∧ 1 ≤ S_pos.card := by
      have hm1 : (φ j₀).1 ∈ S_neg :=
        Finset.mem_filter.mpr ⟨hφ0_sub (Finset.mem_insert_self _ _), (hφ_signs j₀).1⟩
      have hm2 : (φ j₀).2 ∈ S_pos :=
        Finset.mem_filter.mpr
          ⟨hφ0_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), (hφ_signs j₀).2⟩
      exact ⟨Finset.card_pos.mpr ⟨_, hm1⟩, Finset.card_pos.mpr ⟨_, hm2⟩⟩
    have hBij : J_t.card = S_neg.card * S_pos.card := by
      rw [← Finset.card_product S_neg S_pos]
      refine Finset.card_bij (fun j _ => φ j) ?_ ?_ ?_
      · intro j hj
        have hj_sub : ({(φ j).1, (φ j).2} : Finset (Fin K₀.n)) ⊆ S_t := by
          rw [hφ_pair j]
          exact (Finset.mem_filter.mp hj).2
        exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨hj_sub (Finset.mem_insert_self _ _), (hφ_signs j).1⟩,
           Finset.mem_filter.mpr
             ⟨hj_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), (hφ_signs j).2⟩⟩
      · intro j₁ _ j₂ _ hEq
        exact hφ_inj hEq
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        obtain ⟨hp1_St, hp1_s⟩ := Finset.mem_filter.mp hp1
        obtain ⟨hp2_St, hp2_s⟩ := Finset.mem_filter.mp hp2
        obtain ⟨j, hj_pair⟩ := (hiff_t p.1 hp1_St p.2 hp2_St).mpr (by omega)
        have hj_Jt : j ∈ J_t := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
          rw [hj_pair]
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hp1_St
          · rwa [Finset.mem_singleton.mp hz']
        refine ⟨j, hj_Jt, ?_⟩
        have hpair_eq : ({(φ j).1, (φ j).2} : Finset (Fin K₀.n)) = {p.1, p.2} :=
          (hφ_pair j).trans hj_pair
        have hm1 : (φ j).1 ∈ ({p.1, p.2} : Finset (Fin K₀.n)) := by
          rw [← hpair_eq]
          exact Finset.mem_insert_self _ _
        have hm2 : (φ j).2 ∈ ({p.1, p.2} : Finset (Fin K₀.n)) := by
          rw [← hpair_eq]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have heq1 : (φ j).1 = p.1 := by
          rcases Finset.mem_insert.mp hm1 with h | h
          · exact h
          · exfalso
            have h' := Finset.mem_singleton.mp h
            have hs := (hφ_signs j).1
            rw [h'] at hs
            omega
        have heq2 : (φ j).2 = p.2 := by
          rcases Finset.mem_insert.mp hm2 with h | h
          · exfalso
            have hs := (hφ_signs j).2
            rw [h] at hs
            omega
          · exact Finset.mem_singleton.mp h
        exact Prod.ext heq1 heq2
    have hCases : S_neg.card = 1 ∨ S_neg.card = 2 ∨ S_neg.card = 3 := by omega
    refine ⟨hSum, ?_⟩
    rcases hCases with hc1 | hc2 | hc3
    · have hp3 : S_pos.card = 3 := by omega
      rw [hBij, hc1, hp3]
      omega
    · have hp2 : S_pos.card = 2 := by omega
      rw [hBij, hc2, hp2]
      omega
    · have hp1 : S_pos.card = 1 := by omega
      rw [hBij, hc3, hp1]
      omega
  have hBranch3 : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n),
      let J_t := Finset.univ.filter (fun j : Fin m => fc1tPairFinset (e_fn j) ⊆ zhTetFinset t)
      J_t.card = 3 →
      ∀ f : Finset (Fin (K₀.n + m)),
        IsFC1tTetNormalTri e_fn t f ↔ f = J_t.image (fc1tMidVert K₀.n) := by
    intro t
    dsimp only
    intro hJ3 f
    let J_t := Finset.univ.filter (fun j : Fin m => fc1tPairFinset (e_fn j) ⊆ zhTetFinset t)
    let M_t := J_t.image (fc1tMidVert K₀.n)
    have hM_card : M_t.card = 3 := by
      rw [Finset.card_image_of_injective J_t hMid_inj]
      exact hJ3
    constructor
    · intro hf
      exact Finset.eq_of_subset_of_card_le hf.2.1 (by rw [hM_card, hf.1])
    · rintro rfl
      refine ⟨hM_card, Finset.Subset.rfl, ?_⟩
      intro j_min hj_min _ j_opp hj_opp _ z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_image_of_mem _ hj_min
      · rw [Finset.mem_singleton.mp hz']
        exact Finset.mem_image_of_mem _ hj_opp
  have hBranch4 : ∀ t ∈ K₀.tets,
      let S_t := zhTetFinset t
      let J_t := Finset.univ.filter (fun j : Fin m => fc1tPairFinset (e_fn j) ⊆ S_t)
      let M_t := J_t.image (fc1tMidVert K₀.n)
      J_t.card = 4 →
      (∀ j ∈ J_t, ∃ j' ∈ J_t,
        fc1tPairFinset (e_fn j') = S_t \ fc1tPairFinset (e_fn j) ∧
        j' ≠ j ∧
        (fc1tPairFinset (e_fn j) ∪ fc1tPairFinset (e_fn j')).card = 4) ∧
      ∃ (j_min j_opp : Fin m) (m_a m_b : Fin (K₀.n + m)),
        let D_t : Finset (Fin (K₀.n + m)) := {fc1tMidVert K₀.n j_min, fc1tMidVert K₀.n j_opp}
        j_min ∈ J_t ∧
        j_opp ∈ J_t ∧
        j_opp ≠ j_min ∧
        fc1tPairFinset (e_fn j_opp) = S_t \ fc1tPairFinset (e_fn j_min) ∧
        D_t.card = 2 ∧
        D_t ⊆ M_t ∧
        M_t \ D_t = {m_a, m_b} ∧
        insert m_a D_t ≠ insert m_b D_t ∧
        (∀ f : Finset (Fin (K₀.n + m)),
          IsFC1tTetNormalTri e_fn t f ↔ f.card = 3 ∧ f ⊆ M_t ∧ D_t ⊆ f) ∧
        (∀ f : Finset (Fin (K₀.n + m)),
          IsFC1tTetNormalTri e_fn t f ↔ f = insert m_a D_t ∨ f = insert m_b D_t) := by
    intro t ht
    dsimp only
    intro hJ4
    let S_t := zhTetFinset t
    let J_t := Finset.univ.filter (fun j : Fin m => fc1tPairFinset (e_fn j) ⊆ S_t)
    let M_t := J_t.image (fc1tMidVert K₀.n)
    let S_neg := S_t.filter (fun u => σ₀ u = -1)
    let S_pos := S_t.filter (fun u => σ₀ u = 1)
    have hJ4' : J_t.card = 4 := hJ4
    have hJt_ne : J_t.Nonempty := Finset.card_pos.mp (by omega)
    have hex : ∃ j : Fin m, fc1tPairFinset (e_fn j) ⊆ S_t :=
      ⟨hJt_ne.choose, (Finset.mem_filter.mp hJt_ne.choose_spec).2⟩
    have hiff_t := (ht_active t ht hex).1
    obtain ⟨hNeg2, hPos2⟩ := (hActiveCard t ht hex).2.2.mp hJ4
    have hOpp_exists : ∀ j ∈ J_t, ∃ j' ∈ J_t,
        fc1tPairFinset (e_fn j') = S_t \ fc1tPairFinset (e_fn j) ∧
        j' ≠ j ∧
        (fc1tPairFinset (e_fn j) ∪ fc1tPairFinset (e_fn j')).card = 4 := by
      intro j hj
      let E := fc1tPairFinset (e_fn j)
      have hE_sub : E ⊆ S_t := (Finset.mem_filter.mp hj).2
      have hE_card : E.card = 2 := hPair_card2 j
      have hSdiff_card : (S_t \ E).card = 2 := by
        rw [Finset.card_sdiff_of_subset hE_sub, hTetCard4 t ht, hE_card]
      obtain ⟨c, d, hcd, hcd_eq⟩ := Finset.card_eq_two.mp hSdiff_card
      have hc_mem : c ∈ S_t \ E := hcd_eq ▸ Finset.mem_insert_self c _
      have hd_mem : d ∈ S_t \ E :=
        hcd_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d)
      have hc_St : c ∈ S_t := (Finset.mem_sdiff.mp hc_mem).1
      have hd_St : d ∈ S_t := (Finset.mem_sdiff.mp hd_mem).1
      have hφ_sub : ({(φ j).1, (φ j).2} : Finset (Fin K₀.n)) = E := hφ_pair j
      have hcd_sign : σ₀ c ≠ σ₀ d := by
        intro hEqS
        rcases hσ₀ c with hc_neg | hc_pos
        · have hd_neg : σ₀ d = -1 := by omega
          let u₀ := (φ j).1
          have hu₀_E : u₀ ∈ E := hφ_sub ▸ Finset.mem_insert_self _ _
          have hu₀_not_cd : u₀ ∉ ({c, d} : Finset (Fin K₀.n)) := by
            rw [← hcd_eq]
            exact fun h => (Finset.mem_sdiff.mp h).2 hu₀_E
          have h3_sub : insert u₀ ({c, d} : Finset (Fin K₀.n)) ⊆ S_neg := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact Finset.mem_filter.mpr ⟨hE_sub hu₀_E, (hφ_signs j).1⟩
            · rcases Finset.mem_insert.mp hz' with rfl | hz''
              · exact Finset.mem_filter.mpr ⟨hc_St, hc_neg⟩
              · rw [Finset.mem_singleton.mp hz'']
                exact Finset.mem_filter.mpr ⟨hd_St, hd_neg⟩
          have hle := Finset.card_le_card h3_sub
          rw [Finset.card_insert_of_notMem hu₀_not_cd, Finset.card_pair hcd, hNeg2] at hle
          omega
        · have hd_pos : σ₀ d = 1 := by omega
          let v₀ := (φ j).2
          have hv₀_E : v₀ ∈ E :=
            hφ_sub ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          have hv₀_not_cd : v₀ ∉ ({c, d} : Finset (Fin K₀.n)) := by
            rw [← hcd_eq]
            exact fun h => (Finset.mem_sdiff.mp h).2 hv₀_E
          have h3_sub : insert v₀ ({c, d} : Finset (Fin K₀.n)) ⊆ S_pos := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact Finset.mem_filter.mpr ⟨hE_sub hv₀_E, (hφ_signs j).2⟩
            · rcases Finset.mem_insert.mp hz' with rfl | hz''
              · exact Finset.mem_filter.mpr ⟨hc_St, hc_pos⟩
              · rw [Finset.mem_singleton.mp hz'']
                exact Finset.mem_filter.mpr ⟨hd_St, hd_pos⟩
          have hle := Finset.card_le_card h3_sub
          rw [Finset.card_insert_of_notMem hv₀_not_cd, Finset.card_pair hcd, hPos2] at hle
          omega
      obtain ⟨j', hj'_pair⟩ := (hiff_t c hc_St d hd_St).mpr hcd_sign
      have hj'_sdiff : fc1tPairFinset (e_fn j') = S_t \ E := hj'_pair.trans hcd_eq.symm
      have hj'_Jt : j' ∈ J_t :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j', hj'_sdiff ▸ Finset.sdiff_subset⟩
      have hu_card : (E ∪ fc1tPairFinset (e_fn j')).card = 4 := by
        rw [hj'_sdiff, Finset.union_sdiff_of_subset hE_sub]
        exact hTetCard4 t ht
      have hj'_ne : j' ≠ j := by
        intro hEqJ
        rw [hEqJ, Finset.union_idempotent, hE_card] at hu_card
        omega
      exact ⟨j', hj'_Jt, hj'_sdiff, hj'_ne, hu_card⟩
    let j_min := J_t.min' hJt_ne
    have hj_min : j_min ∈ J_t := Finset.min'_mem J_t hJt_ne
    obtain ⟨j_opp, hj_opp, hOpp_eq, hj_opp_ne, _⟩ := hOpp_exists j_min hj_min
    let D_t : Finset (Fin (K₀.n + m)) := {fc1tMidVert K₀.n j_min, fc1tMidVert K₀.n j_opp}
    have hDt_card : D_t.card = 2 :=
      Finset.card_pair (fun h => hj_opp_ne (hMid_inj h).symm)
    have hDt_sub : D_t ⊆ M_t := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_image_of_mem _ hj_min
      · rw [Finset.mem_singleton.mp hz']
        exact Finset.mem_image_of_mem _ hj_opp
    have hMt_card : M_t.card = 4 := by
      rw [Finset.card_image_of_injective J_t hMid_inj]
      exact hJ4
    have hMt_sdiff_card : (M_t \ D_t).card = 2 := by
      rw [Finset.card_sdiff_of_subset hDt_sub, hMt_card, hDt_card]
    obtain ⟨m_a, m_b, hma_ne_mb, hMt_sdiff⟩ := Finset.card_eq_two.mp hMt_sdiff_card
    have hma_mem : m_a ∈ M_t \ D_t := hMt_sdiff ▸ Finset.mem_insert_self m_a _
    have hmb_mem : m_b ∈ M_t \ D_t :=
      hMt_sdiff ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self m_b)
    have hma_Mt : m_a ∈ M_t := (Finset.mem_sdiff.mp hma_mem).1
    have hma_not_Dt : m_a ∉ D_t := (Finset.mem_sdiff.mp hma_mem).2
    have hmb_Mt : m_b ∈ M_t := (Finset.mem_sdiff.mp hmb_mem).1
    have hmb_not_Dt : m_b ∉ D_t := (Finset.mem_sdiff.mp hmb_mem).2
    have hIns_ne : insert m_a D_t ≠ insert m_b D_t := by
      intro hEq
      have hmem : m_a ∈ insert m_b D_t := hEq ▸ Finset.mem_insert_self m_a D_t
      rcases Finset.mem_insert.mp hmem with h | h
      · exact hma_ne_mb h
      · exact hma_not_Dt h
    have hNorm_D : ∀ f : Finset (Fin (K₀.n + m)),
        IsFC1tTetNormalTri e_fn t f ↔ f.card = 3 ∧ f ⊆ M_t ∧ D_t ⊆ f := by
      intro f
      constructor
      · rintro ⟨hc, hsub, hdiag⟩
        exact ⟨hc, hsub, hdiag j_min hj_min (fun j' hj' => J_t.min'_le j' hj') j_opp hj_opp hOpp_eq⟩
      · rintro ⟨hc, hsub, hDt_f⟩
        refine ⟨hc, hsub, ?_⟩
        intro j₁ hj₁ hj₁_le j₂ _ hj₂_eq
        have hj₁_eq : j₁ = j_min := le_antisymm (hj₁_le j_min hj_min) (J_t.min'_le j₁ hj₁)
        subst hj₁_eq
        have hj₂_eq' : j₂ = j_opp := he_inj j₂ j_opp (hj₂_eq.trans hOpp_eq.symm)
        subst hj₂_eq'
        exact hDt_f
    have hNorm_pair : ∀ f : Finset (Fin (K₀.n + m)),
        IsFC1tTetNormalTri e_fn t f ↔ f = insert m_a D_t ∨ f = insert m_b D_t := by
      intro f
      rw [hNorm_D]
      constructor
      · rintro ⟨hf_c3, hf_Mt, hDt_f⟩
        have hfd1 : (f \ D_t).card = 1 := by
          rw [Finset.card_sdiff_of_subset hDt_f, hf_c3, hDt_card]
        obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hfd1
        have hx_fd : x ∈ f \ D_t := hx_eq ▸ Finset.mem_singleton_self x
        have hx_ab : x ∈ ({m_a, m_b} : Finset (Fin (K₀.n + m))) := by
          rw [← hMt_sdiff]
          exact Finset.mem_sdiff.mpr
            ⟨hf_Mt (Finset.mem_sdiff.mp hx_fd).1, (Finset.mem_sdiff.mp hx_fd).2⟩
        have hf_ins : f = insert x D_t := by
          calc f = (f \ D_t) ∪ D_t := (Finset.sdiff_union_of_subset hDt_f).symm
            _ = {x} ∪ D_t := by rw [hx_eq]
            _ = insert x D_t := Finset.singleton_union x D_t
        rcases Finset.mem_insert.mp hx_ab with rfl | hx_b
        · exact Or.inl hf_ins
        · rw [Finset.mem_singleton.mp hx_b] at hf_ins
          exact Or.inr hf_ins
      · rintro (rfl | rfl)
        · refine ⟨?_, ?_, Finset.subset_insert m_a D_t⟩
          · rw [Finset.card_insert_of_notMem hma_not_Dt, hDt_card]
          · intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hma_Mt
            · exact hDt_sub hz'
        · refine ⟨?_, ?_, Finset.subset_insert m_b D_t⟩
          · rw [Finset.card_insert_of_notMem hmb_not_Dt, hDt_card]
          · intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hmb_Mt
            · exact hDt_sub hz'
    exact ⟨hOpp_exists, j_min, j_opp, m_a, m_b,
      hj_min, hj_opp, hj_opp_ne, hOpp_eq, hDt_card, hDt_sub, hMt_sdiff, hIns_ne,
      hNorm_D, hNorm_pair⟩
  have hTrisCard3 : ∀ f ∈ tris, f.card = 3 := by
    intro f hf
    obtain ⟨t, _, hf_norm⟩ := (hTris_iff f).mp hf
    exact hf_norm.1
  have hMid_in_tri : ∀ j₀ : Fin m, ∃ f ∈ tris, fc1tMidVert K₀.n j₀ ∈ f := by
    intro j₀
    obtain ⟨t, ht, ha_t, hb_t⟩ := (he_valid j₀).2.2
    have hj₀_sub : fc1tPairFinset (e_fn j₀) ⊆ zhTetFinset t := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact ha_t
      · rwa [Finset.mem_singleton.mp hz']
    let J_t := Finset.univ.filter (fun j : Fin m => fc1tPairFinset (e_fn j) ⊆ zhTetFinset t)
    let M_t := J_t.image (fc1tMidVert K₀.n)
    have hj₀_Jt : j₀ ∈ J_t := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀_sub⟩
    have hx₀_Mt : fc1tMidVert K₀.n j₀ ∈ M_t := Finset.mem_image_of_mem _ hj₀_Jt
    rcases (hActiveCard t ht ⟨j₀, hj₀_sub⟩).2.1 with hJ3 | hJ4
    · refine ⟨M_t, (hTris_iff M_t).mpr ⟨t, ht, (hBranch3 t hJ3 M_t).mpr rfl⟩, hx₀_Mt⟩
    · obtain ⟨_, j_min, j_opp, m_a, m_b, _, _, _, _, _, _, hMt_sdiff, _, _, hNorm_pair⟩ :=
        hBranch4 t ht hJ4
      let D_t : Finset (Fin (K₀.n + m)) := {fc1tMidVert K₀.n j_min, fc1tMidVert K₀.n j_opp}
      by_cases hx_Dt : fc1tMidVert K₀.n j₀ ∈ D_t
      · refine ⟨insert m_a D_t,
          (hTris_iff _).mpr ⟨t, ht, (hNorm_pair _).mpr (Or.inl rfl)⟩,
          Finset.mem_insert_of_mem hx_Dt⟩
      · have hx_ab : fc1tMidVert K₀.n j₀ ∈ ({m_a, m_b} : Finset (Fin (K₀.n + m))) := by
          rw [← hMt_sdiff]
          exact Finset.mem_sdiff.mpr ⟨hx₀_Mt, hx_Dt⟩
        rcases Finset.mem_insert.mp hx_ab with hx_a | hx_b
        · refine ⟨insert m_a D_t,
            (hTris_iff _).mpr ⟨t, ht, (hNorm_pair _).mpr (Or.inl rfl)⟩, ?_⟩
          rw [hx_a]
          exact Finset.mem_insert_self m_a D_t
        · refine ⟨insert m_b D_t,
            (hTris_iff _).mpr ⟨t, ht, (hNorm_pair _).mpr (Or.inr rfl)⟩, ?_⟩
          rw [Finset.mem_singleton.mp hx_b]
          exact Finset.mem_insert_self m_b D_t
  have hSurfVerts : surf2Verts (K₀.n + m) tris = fc1tSliceVerts K₀.n m := by
    ext v
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨f, hf_tris, hv_f⟩
      obtain ⟨t, _, hf_norm⟩ := (hTris_iff f).mp hf_tris
      rcases Finset.mem_image.mp (hf_norm.2.1 hv_f) with ⟨j, _, rfl⟩
      exact hMid_slice j
    · intro hv
      obtain ⟨j₀, rfl⟩ := (hSlice_iff v).mp hv
      exact hMid_in_tri j₀
  have hTrisNe : tris ≠ [] := by
    intro hEmpty
    obtain ⟨f, hf_tris, _⟩ := hMid_in_tri ⟨0, hm⟩
    rw [hEmpty] at hf_tris
    cases hf_tris
  refine ⟨hSurfVerts, hTrisNe, hTrisCard3, ?_⟩
  intro e he
  let F_inc : Finset (Finset (Fin (K₀.n + m))) :=
    (tris.filter (fun f => decide (e ⊆ f))).toFinset
  have hLen_eq_card : (tris.filter (fun f => decide (e ⊆ f))).length = F_inc.card :=
    (List.toFinset_card_of_nodup (hTrisNodup.filter _)).symm
  have hMem_Finc : ∀ f : Finset (Fin (K₀.n + m)), f ∈ F_inc ↔ f ∈ tris ∧ e ⊆ f := by
    intro f
    simp only [F_inc, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  rw [hLen_eq_card]
  obtain ⟨he_card, f₀, hf₀_tris, he_f₀⟩ := (Finset.mem_filter.mp he).2
  obtain ⟨t₀', ht₀', hf₀_norm⟩ := (hTris_iff f₀).mp hf₀_tris
  let J₀ := Finset.univ.filter (fun j : Fin m => fc1tPairFinset (e_fn j) ⊆ zhTetFinset t₀')
  obtain ⟨x₁, x₂, hx₁₂, he_x⟩ := Finset.card_eq_two.mp he_card
  have hx₁_f₀ : x₁ ∈ f₀ := he_f₀ (he_x ▸ Finset.mem_insert_self x₁ _)
  have hx₂_f₀ : x₂ ∈ f₀ :=
    he_f₀ (he_x ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x₂))
  obtain ⟨j₁, hj₁_J₀, hx₁_eq⟩ := Finset.mem_image.mp (hf₀_norm.2.1 hx₁_f₀)
  obtain ⟨j₂, hj₂_J₀, hx₂_eq⟩ := Finset.mem_image.mp (hf₀_norm.2.1 hx₂_f₀)
  have hj₁₂_ne : j₁ ≠ j₂ := by
    intro hEq
    apply hx₁₂
    rw [← hx₁_eq, ← hx₂_eq, hEq]
  have he_mids : e = {fc1tMidVert K₀.n j₁, fc1tMidVert K₀.n j₂} := by
    rw [he_x, ← hx₁_eq, ← hx₂_eq]
  have hex₀ : ∃ j : Fin m, fc1tPairFinset (e_fn j) ⊆ zhTetFinset t₀' :=
    ⟨j₁, (Finset.mem_filter.mp hj₁_J₀).2⟩
  let A₁ : Finset (Fin K₀.n) := fc1tPairFinset (e_fn j₁)
  let A₂ : Finset (Fin K₀.n) := fc1tPairFinset (e_fn j₂)
  let E₂ : Finset (Fin K₀.n) := e.biUnion suppOf
  have hE₂_union : E₂ = A₁ ∪ A₂ := by
    dsimp only [E₂, A₁, A₂]
    rw [he_mids, Finset.biUnion_insert, Finset.singleton_biUnion, hSupp_mid, hSupp_mid]
  have hE₂_sub_parent : ∀ t ∈ K₀.tets, ∀ f : Finset (Fin (K₀.n + m)),
      IsFC1tTetNormalTri e_fn t f → e ⊆ f → E₂ ⊆ zhTetFinset t := by
    intro t ht f hf_norm he_f
    rw [← hParent_eq t ht f hf_norm]
    exact Finset.biUnion_subset_biUnion_of_subset_left suppOf he_f
  have hE₂_sub_t₀' : E₂ ⊆ zhTetFinset t₀' := hE₂_sub_parent t₀' ht₀' f₀ hf₀_norm he_f₀
  have hE₂_le4 : E₂.card ≤ 4 := by
    have hle := Finset.card_le_card hE₂_sub_t₀'
    rw [hTetCard4 t₀' ht₀'] at hle
    exact hle
  have hA₁_sub_E₂ : A₁ ⊆ E₂ := hE₂_union ▸ Finset.subset_union_left
  have hA₂_sub_E₂ : A₂ ⊆ E₂ := hE₂_union ▸ Finset.subset_union_right
  have hE₂_ge2 : 2 ≤ E₂.card := by
    have hle := Finset.card_le_card hA₁_sub_E₂
    rwa [hPair_card2 j₁] at hle
  have hE₂_ne2 : E₂.card ≠ 2 := by
    intro h2
    have h1_eq : A₁ = E₂ := Finset.eq_of_subset_of_card_le hA₁_sub_E₂ (by rw [h2, hPair_card2 j₁])
    have h2_eq : A₂ = E₂ := Finset.eq_of_subset_of_card_le hA₂_sub_E₂ (by rw [h2, hPair_card2 j₂])
    exact hj₁₂_ne (he_inj j₁ j₂ (h1_eq.trans h2_eq.symm))
  have hE₂_dich : E₂.card = 3 ∨ E₂.card = 4 := by omega
  rcases hE₂_dich with hE₂_3 | hE₂_4
  · have hUnique_E3 : ∀ t ∈ K₀.tets, E₂ ⊆ zhTetFinset t →
        ∃ f_t : Finset (Fin (K₀.n + m)),
          (IsFC1tTetNormalTri e_fn t f_t ∧ e ⊆ f_t) ∧
          ∀ f : Finset (Fin (K₀.n + m)), IsFC1tTetNormalTri e_fn t f → e ⊆ f → f = f_t := by
      intro t ht hE₂_t
      let S_t := zhTetFinset t
      let J_t := Finset.univ.filter (fun j : Fin m => fc1tPairFinset (e_fn j) ⊆ S_t)
      let M_t := J_t.image (fc1tMidVert K₀.n)
      have hj₁_Jt : j₁ ∈ J_t :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hA₁_sub_E₂.trans hE₂_t⟩
      have hj₂_Jt : j₂ ∈ J_t :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, hA₂_sub_E₂.trans hE₂_t⟩
      have he_Mt : e ⊆ M_t := by
        rw [he_mids]
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_image_of_mem _ hj₁_Jt
        · rw [Finset.mem_singleton.mp hz']
          exact Finset.mem_image_of_mem _ hj₂_Jt
      rcases (hActiveCard t ht ⟨j₁, hA₁_sub_E₂.trans hE₂_t⟩).2.1 with hJ3 | hJ4
      · refine ⟨M_t, ⟨(hBranch3 t hJ3 M_t).mpr rfl, he_Mt⟩, ?_⟩
        intro f hf_norm _
        exact (hBranch3 t hJ3 f).mp hf_norm
      · obtain ⟨hOpp_exists, j_min, j_opp, _, _, hj_min, _, hj_opp_ne, hOpp_eq,
            hDt_card, hDt_sub, _, _, hNorm_D, _⟩ := hBranch4 t ht hJ4
        let D_t : Finset (Fin (K₀.n + m)) := {fc1tMidVert K₀.n j_min, fc1tMidVert K₀.n j_opp}
        have he_ne_Dt : e ≠ D_t := by
          intro hEq
          have hDt_bi : D_t.biUnion suppOf = S_t := by
            dsimp only [D_t]
            rw [Finset.biUnion_insert, Finset.singleton_biUnion, hSupp_mid, hSupp_mid, hOpp_eq]
            exact Finset.union_sdiff_of_subset (Finset.mem_filter.mp hj_min).2
          have hc4 : (e.biUnion suppOf).card = 4 := by
            rw [hEq, hDt_bi]
            exact hTetCard4 t ht
          exact absurd hc4 (by change E₂.card ≠ 4; omega)
        have hNotDisj : ¬ Disjoint e D_t := by
          intro hDisj
          have hj₁_nmin : j₁ ≠ j_min := fun h =>
            Finset.disjoint_left.mp hDisj
              (he_mids ▸ Finset.mem_insert_self _ _)
              (h ▸ Finset.mem_insert_self _ _)
          have hj₁_nopp : j₁ ≠ j_opp := fun h =>
            Finset.disjoint_left.mp hDisj
              (he_mids ▸ Finset.mem_insert_self _ _)
              (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          have hj₂_nmin : j₂ ≠ j_min := fun h =>
            Finset.disjoint_left.mp hDisj
              (he_mids ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
              (h ▸ Finset.mem_insert_self _ _)
          have hj₂_nopp : j₂ ≠ j_opp := fun h =>
            Finset.disjoint_left.mp hDisj
              (he_mids ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
              (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          obtain ⟨j₁', hj₁'_Jt, hj₁'_sdiff, hj₁'_ne1, hj₁'_u4⟩ := hOpp_exists j₁ hj₁_Jt
          have hj₁'_ne2 : j₁' ≠ j₂ := by
            intro hEq
            rw [hEq] at hj₁'_u4
            change (A₁ ∪ A₂).card = 4 at hj₁'_u4
            rw [← hE₂_union] at hj₁'_u4
            omega
          have hj₁'_nmin : j₁' ≠ j_min := by
            intro hEq
            rw [hEq] at hj₁'_sdiff
            have hA₁_opp : fc1tPairFinset (e_fn j_opp) = A₁ := by
              rw [hOpp_eq, hj₁'_sdiff]
              exact Finset.sdiff_sdiff_eq_self (hA₁_sub_E₂.trans hE₂_t)
            exact hj₁_nopp (he_inj j_opp j₁ hA₁_opp).symm
          have hj₁'_nopp : j₁' ≠ j_opp := by
            intro hEq
            rw [hEq, hOpp_eq] at hj₁'_sdiff
            have hA₁_min : A₁ = fc1tPairFinset (e_fn j_min) := by
              calc A₁ = S_t \ (S_t \ A₁) :=
                    (Finset.sdiff_sdiff_eq_self (hA₁_sub_E₂.trans hE₂_t)).symm
                _ = S_t \ (S_t \ fc1tPairFinset (e_fn j_min)) := by rw [← hj₁'_sdiff]
                _ = fc1tPairFinset (e_fn j_min) :=
                    Finset.sdiff_sdiff_eq_self (Finset.mem_filter.mp hj_min).2
            exact hj₁_nmin (he_inj j₁ j_min hA₁_min)
          let S₂ : Finset (Fin m) := {j_min, j_opp}
          let S₃ : Finset (Fin m) := insert j₂ S₂
          let S₄ : Finset (Fin m) := insert j₁ S₃
          let S₅ : Finset (Fin m) := insert j₁' S₄
          have hS₅_sub : S₅ ⊆ J_t := by
            intro k hk
            rcases Finset.mem_insert.mp hk with rfl | hk4
            · exact hj₁'_Jt
            · rcases Finset.mem_insert.mp hk4 with rfl | hk3
              · exact hj₁_Jt
              · rcases Finset.mem_insert.mp hk3 with rfl | hk2
                · exact hj₂_Jt
                · rcases Finset.mem_insert.mp hk2 with rfl | hk1
                  · exact hj_min
                  · rw [Finset.mem_singleton.mp hk1]
                    exact (Finset.mem_filter.mpr ⟨Finset.mem_univ j_opp,
                      hOpp_eq ▸ Finset.sdiff_subset⟩)
          have hj₂_not_S₂ : j₂ ∉ S₂ := by
            simp only [S₂, Finset.mem_insert, Finset.mem_singleton]
            tauto
          have hj₁_not_S₃ : j₁ ∉ S₃ := by
            simp only [S₃, S₂, Finset.mem_insert, Finset.mem_singleton]
            tauto
          have hj₁'_not_S₄ : j₁' ∉ S₄ := by
            simp only [S₄, S₃, S₂, Finset.mem_insert, Finset.mem_singleton]
            tauto
          have hS₅_card : S₅.card = 5 := by
            dsimp only [S₅, S₄, S₃, S₂]
            rw [Finset.card_insert_of_notMem hj₁'_not_S₄,
                Finset.card_insert_of_notMem hj₁_not_S₃,
                Finset.card_insert_of_notMem hj₂_not_S₂,
                Finset.card_pair hj_opp_ne.symm]
          have hle := Finset.card_le_card hS₅_sub
          rw [hS₅_card, hJ4] at hle
          omega
        have hDt_card' : D_t.card = 2 := hDt_card
        have hInter_pos : 1 ≤ (e ∩ D_t).card := by
          rw [Finset.disjoint_iff_inter_eq_empty] at hNotDisj
          exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hNotDisj)
        have hInter_ne2 : ¬ 2 ≤ (e ∩ D_t).card := by
          intro hge2
          have hInter_eq : e ∩ D_t = e :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
          have he_sub_Dt : e ⊆ D_t := by
            rw [← hInter_eq]
            exact Finset.inter_subset_right
          exact he_ne_Dt (Finset.eq_of_subset_of_card_le he_sub_Dt (by omega))
        have hUnion_card3 : (e ∪ D_t).card = 3 := by
          have hu := Finset.card_union_add_card_inter e D_t
          omega
        refine ⟨e ∪ D_t,
          ⟨(hNorm_D _).mpr ⟨hUnion_card3, Finset.union_subset he_Mt hDt_sub,
              Finset.subset_union_right⟩,
           Finset.subset_union_left⟩, ?_⟩
        intro f hf_norm he_f
        obtain ⟨hf_c3, _, hDt_f⟩ := (hNorm_D f).mp hf_norm
        exact (Finset.eq_of_subset_of_card_le (Finset.union_subset he_f hDt_f)
          (by rw [hf_c3, hUnion_card3])).symm
    obtain ⟨v₀, hv₀_E₂⟩ := Finset.card_pos.mp (show 0 < E₂.card by omega)
    have hNotBdry : ¬ K₀.isBdryFace E₂ :=
      fun hb => (ht_active t₀' ht₀' hex₀).2 v₀ (hE₂_sub_t₀' hv₀_E₂) E₂ hb hv₀_E₂
    have hLen2 : (K₀.tets.filter (fun t => decide (E₂ ⊆ zhTetFinset t))).length = 2 := by
      rcases hFace12 E₂ hE₂_3 ⟨t₀', ht₀', hE₂_sub_t₀'⟩ with h1 | h2
      · exfalso
        exact hNotBdry ⟨hE₂_3, h1⟩
      · exact h2
    obtain ⟨t₁, t₂, hFlt⟩ := List.length_eq_two.mp hLen2
    have hNodup_pair : ([t₁, t₂]).Nodup := by
      rw [← hFlt]
      exact (List.Nodup.of_map zhTetFinset hTetNodupMap).filter _
    have ht₁₂_ne : t₁ ≠ t₂ := by
      have hnot := (List.nodup_cons.mp hNodup_pair).1
      exact fun h => hnot (List.mem_singleton.mpr h)
    have hMem_t₁₂ : ∀ t, (t ∈ K₀.tets ∧ E₂ ⊆ zhTetFinset t) ↔ (t = t₁ ∨ t = t₂) := by
      intro t
      have hm : (t ∈ K₀.tets ∧ E₂ ⊆ zhTetFinset t) ↔
          t ∈ K₀.tets.filter (fun t' => decide (E₂ ⊆ zhTetFinset t')) := by
        simp only [List.mem_filter, decide_eq_true_eq]
      rw [hm, hFlt]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
    obtain ⟨ht₁, hE₂_t₁⟩ := (hMem_t₁₂ t₁).mpr (Or.inl rfl)
    obtain ⟨ht₂, hE₂_t₂⟩ := (hMem_t₁₂ t₂).mpr (Or.inr rfl)
    obtain ⟨f₁, ⟨hf₁_norm, he_f₁⟩, hf₁_uniq⟩ := hUnique_E3 t₁ ht₁ hE₂_t₁
    obtain ⟨f₂, ⟨hf₂_norm, he_f₂⟩, hf₂_uniq⟩ := hUnique_E3 t₂ ht₂ hE₂_t₂
    have hf₁₂_ne : f₁ ≠ f₂ := by
      intro hEq
      exact ht₁₂_ne (hParent_unique ht₁ ht₂ hf₁_norm (hEq ▸ hf₂_norm))
    have hFinc_eq : F_inc = {f₁, f₂} := by
      ext f
      rw [hMem_Finc]
      constructor
      · rintro ⟨hf_tris, he_f⟩
        obtain ⟨t, ht, hf_norm⟩ := (hTris_iff f).mp hf_tris
        have hE₂_t := hE₂_sub_parent t ht f hf_norm he_f
        rcases (hMem_t₁₂ t).mp ⟨ht, hE₂_t⟩ with rfl | rfl
        · rw [hf₁_uniq f hf_norm he_f]
          exact Finset.mem_insert_self f₁ _
        · rw [hf₂_uniq f hf_norm he_f]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self f₂)
      · intro hf_mem
        rcases Finset.mem_insert.mp hf_mem with hf₁ | hf₂
        · rw [hf₁]
          exact ⟨(hTris_iff f₁).mpr ⟨t₁, ht₁, hf₁_norm⟩, he_f₁⟩
        · rw [Finset.mem_singleton.mp hf₂]
          exact ⟨(hTris_iff f₂).mpr ⟨t₂, ht₂, hf₂_norm⟩, he_f₂⟩
    rw [hFinc_eq]
    exact Finset.card_pair hf₁₂_ne
  · let S₀ := zhTetFinset t₀'
    have hE₂_S₀ : E₂ = S₀ :=
      Finset.eq_of_subset_of_card_le hE₂_sub_t₀' (by rw [hTetCard4 t₀' ht₀', hE₂_4])
    have hInter0 : (A₁ ∩ A₂).card = 0 := by
      have hu := Finset.card_union_add_card_inter A₁ A₂
      rw [← hE₂_union, hE₂_4, hPair_card2 j₁, hPair_card2 j₂] at hu
      omega
    have hDisj_A : Disjoint A₁ A₂ :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hInter0)
    have hA₂_sdiff : A₂ = S₀ \ A₁ := by
      rw [← hE₂_S₀, hE₂_union]
      exact (Finset.union_sdiff_cancel_left hDisj_A).symm
    have hA₁_sdiff : A₁ = S₀ \ A₂ := by
      rw [← hE₂_S₀, hE₂_union]
      exact (Finset.union_sdiff_cancel_right hDisj_A).symm
    let S_neg₀ := S₀.filter (fun u => σ₀ u = -1)
    let S_pos₀ := S₀.filter (fun u => σ₀ u = 1)
    have hφ1_A₁ : ({(φ j₁).1, (φ j₁).2} : Finset (Fin K₀.n)) = A₁ := hφ_pair j₁
    have hφ2_A₂ : ({(φ j₂).1, (φ j₂).2} : Finset (Fin K₀.n)) = A₂ := hφ_pair j₂
    have hNeg₀_ge2 : 2 ≤ S_neg₀.card := by
      have hu1_A₁ : (φ j₁).1 ∈ A₁ := hφ1_A₁ ▸ Finset.mem_insert_self _ _
      have hu2_A₂ : (φ j₂).1 ∈ A₂ := hφ2_A₂ ▸ Finset.mem_insert_self _ _
      have hne_u : (φ j₁).1 ≠ (φ j₂).1 :=
        fun h => Finset.disjoint_left.mp hDisj_A hu1_A₁ (h ▸ hu2_A₂)
      have hsub : ({(φ j₁).1, (φ j₂).1} : Finset (Fin K₀.n)) ⊆ S_neg₀ := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_filter.mpr
            ⟨(hA₁_sub_E₂.trans hE₂_sub_t₀') hu1_A₁, (hφ_signs j₁).1⟩
        · rw [Finset.mem_singleton.mp hz']
          exact Finset.mem_filter.mpr
            ⟨(hA₂_sub_E₂.trans hE₂_sub_t₀') hu2_A₂, (hφ_signs j₂).1⟩
      have hle := Finset.card_le_card hsub
      rwa [Finset.card_pair hne_u] at hle
    have hPos₀_ge2 : 2 ≤ S_pos₀.card := by
      have hv1_A₁ : (φ j₁).2 ∈ A₁ :=
        hφ1_A₁ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hv2_A₂ : (φ j₂).2 ∈ A₂ :=
        hφ2_A₂ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hne_v : (φ j₁).2 ≠ (φ j₂).2 :=
        fun h => Finset.disjoint_left.mp hDisj_A hv1_A₁ (h ▸ hv2_A₂)
      have hsub : ({(φ j₁).2, (φ j₂).2} : Finset (Fin K₀.n)) ⊆ S_pos₀ := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_filter.mpr
            ⟨(hA₁_sub_E₂.trans hE₂_sub_t₀') hv1_A₁, (hφ_signs j₁).2⟩
        · rw [Finset.mem_singleton.mp hz']
          exact Finset.mem_filter.mpr
            ⟨(hA₂_sub_E₂.trans hE₂_sub_t₀') hv2_A₂, (hφ_signs j₂).2⟩
      have hle := Finset.card_le_card hsub
      rwa [Finset.card_pair hne_v] at hle
    have hAct₀ := hActiveCard t₀' ht₀' hex₀
    have hSum₀ : S_neg₀.card + S_pos₀.card = 4 := hAct₀.1
    have hNeg₀_eq2 : S_neg₀.card = 2 := by omega
    have hPos₀_eq2 : S_pos₀.card = 2 := by omega
    have hJ₀_card4 : J₀.card = 4 :=
      hAct₀.2.2.mpr ⟨hNeg₀_eq2, hPos₀_eq2⟩
    obtain ⟨_, j_min, j_opp, m_a, m_b, hj_min, _, _, hOpp_eq,
        hDt_card, _, _, hIns_ne, hNorm_D₀, hNorm_pair₀⟩ := hBranch4 t₀' ht₀' hJ₀_card4
    let D_t : Finset (Fin (K₀.n + m)) := {fc1tMidVert K₀.n j_min, fc1tMidVert K₀.n j_opp}
    have hDt_card' : D_t.card = 2 := hDt_card
    have hSwapOpp : ∀ {a b : Fin m},
        fc1tPairFinset (e_fn b) = S₀ \ fc1tPairFinset (e_fn a) →
        (a = j_min → b = j_opp) ∧ (a = j_opp → b = j_min) := by
      intro a b hb_eq
      constructor
      · rintro rfl
        exact he_inj b j_opp (hb_eq.trans hOpp_eq.symm)
      · rintro rfl
        apply he_inj
        rw [hb_eq, hOpp_eq]
        exact Finset.sdiff_sdiff_eq_self (Finset.mem_filter.mp hj_min).2
    obtain ⟨hf₀_c3, _, hDt_f₀⟩ := (hNorm_D₀ f₀).mp hf₀_norm
    have hUnion_le3 : (e ∪ D_t).card ≤ 3 := by
      have hle := Finset.card_le_card (Finset.union_subset he_f₀ hDt_f₀)
      rwa [hf₀_c3] at hle
    have hInter_ge1 : 1 ≤ (e ∩ D_t).card := by
      have hu := Finset.card_union_add_card_inter e D_t
      omega
    obtain ⟨z, hz_inter⟩ := Finset.card_pos.mp (show 0 < (e ∩ D_t).card by omega)
    have hz_e : z ∈ e := (Finset.mem_inter.mp hz_inter).1
    have hz_Dt : z ∈ D_t := (Finset.mem_inter.mp hz_inter).2
    have he_eq_Dt : e = D_t := by
      rw [he_mids] at hz_e ⊢
      rcases Finset.mem_insert.mp hz_e with rfl | hz_e2
      · rcases Finset.mem_insert.mp hz_Dt with hz_min | hz_opp
        · have hj₁_eq : j₁ = j_min := hMid_inj hz_min
          have hj₂_eq : j₂ = j_opp := (hSwapOpp hA₂_sdiff).1 hj₁_eq
          rw [hj₁_eq, hj₂_eq]
        · have hj₁_eq : j₁ = j_opp := hMid_inj (Finset.mem_singleton.mp hz_opp)
          have hj₂_eq : j₂ = j_min := (hSwapOpp hA₂_sdiff).2 hj₁_eq
          rw [hj₁_eq, hj₂_eq]
          exact Finset.pair_comm _ _
      · rw [Finset.mem_singleton.mp hz_e2] at hz_Dt
        rcases Finset.mem_insert.mp hz_Dt with hz_min | hz_opp
        · have hj₂_eq : j₂ = j_min := hMid_inj hz_min
          have hj₁_eq : j₁ = j_opp := (hSwapOpp hA₁_sdiff).1 hj₂_eq
          rw [hj₁_eq, hj₂_eq]
          exact Finset.pair_comm _ _
        · have hj₂_eq : j₂ = j_opp := hMid_inj (Finset.mem_singleton.mp hz_opp)
          have hj₁_eq : j₁ = j_min := (hSwapOpp hA₁_sdiff).2 hj₂_eq
          rw [hj₁_eq, hj₂_eq]
    have hFinc_eq : F_inc = {insert m_a D_t, insert m_b D_t} := by
      ext f
      rw [hMem_Finc]
      constructor
      · rintro ⟨hf_tris, he_f⟩
        obtain ⟨t, ht, hf_norm⟩ := (hTris_iff f).mp hf_tris
        have hS₀_sub : S₀ ⊆ zhTetFinset t :=
          hE₂_S₀ ▸ hE₂_sub_parent t ht f hf_norm he_f
        have hS₀_eq : zhTetFinset t = S₀ :=
          (Finset.eq_of_subset_of_card_le hS₀_sub
            (by rw [hTetCard4 t ht, hTetCard4 t₀' ht₀'])).symm
        have ht_eq : t = t₀' :=
          List.inj_on_of_nodup_map hTetNodupMap ht ht₀' hS₀_eq
        subst ht_eq
        rcases (hNorm_pair₀ f).mp hf_norm with rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · intro hf_mem
        rcases Finset.mem_insert.mp hf_mem with hfa | hfb
        · rw [hfa]
          exact ⟨(hTris_iff _).mpr ⟨t₀', ht₀', (hNorm_pair₀ _).mpr (Or.inl rfl)⟩,
            he_eq_Dt ▸ Finset.subset_insert m_a D_t⟩
        · rw [Finset.mem_singleton.mp hfb]
          exact ⟨(hTris_iff _).mpr ⟨t₀', ht₀', (hNorm_pair₀ _).mpr (Or.inr rfl)⟩,
            he_eq_Dt ▸ Finset.subset_insert m_b D_t⟩
    rw [hFinc_eq]
    exact Finset.card_pair hIns_ne


theorem fc1t_normal_tris_midvert_link_subdiv : ∀ (K₀ : ZHCombMan3)
      (σ₀ : Fin K₀.n → ℤ)
      (m : ℕ)
      (e_fn : Fin m → Fin K₀.n × Fin K₀.n)
      (tris : List (Finset (Fin (K₀.n + m)))),
      (∀ t ∈ K₀.tets, (zhTetFinset t).card = 4) →
      (∀ v : Fin K₀.n, σ₀ v = -1 ∨ σ₀ v = 1) →
      (∀ i j : Fin m, fc1tPairFinset (e_fn i) = fc1tPairFinset (e_fn j) → i = j) →
      (∀ j : Fin m,
        (e_fn j).1 ≠ (e_fn j).2 ∧
        σ₀ (e_fn j).1 ≠ σ₀ (e_fn j).2 ∧
        ∃ t ∈ K₀.tets, (e_fn j).1 ∈ zhTetFinset t ∧ (e_fn j).2 ∈ zhTetFinset t) →
      (∀ t ∈ K₀.tets,
        (∃ j : Fin m, fc1tPairFinset (e_fn j) ⊆ zhTetFinset t) →
        ∀ u ∈ zhTetFinset t, ∀ v ∈ zhTetFinset t,
          (∃ j : Fin m, fc1tPairFinset (e_fn j) = {u, v}) ↔ σ₀ u ≠ σ₀ v) →
      tris.Nodup →
      (∀ f : Finset (Fin (K₀.n + m)),
        f ∈ tris ↔ ∃ t ∈ K₀.tets, IsFC1tTetNormalTri e_fn t f) →
      ∀ j : Fin m,
        let a := (e_fn j).1
        let b := (e_fn j).2
        let C_ab := (K₀.tets.filter (fun t => decide (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {a, b})
        let V_ab := Finset.univ.filter (fun u => ∃ s ∈ C_ab, u ∈ s)
        let lkEdges := (tris.filter (fun f => decide (fc1tMidVert K₀.n j ∈ f))).map
          (fun f => f \ {fc1tMidVert K₀.n j})
        lkEdges.Nodup ∧
        ∃ (μ : Fin K₀.n → Fin (K₀.n + m))
          (sub : Finset (Fin K₀.n) → Option (Fin (K₀.n + m))),
          Function.Injective μ ∧
          (∀ s ∈ C_ab, ∀ w, sub s = some w → ∀ u ∈ V_ab, w ≠ μ u) ∧
          (∀ s₁ ∈ C_ab, ∀ s₂ ∈ C_ab, ∀ w, sub s₁ = some w → sub s₂ = some w → s₁ = s₂) ∧
          (∀ e : Finset (Fin (K₀.n + m)),
            e ∈ lkEdges ↔
              ∃ s ∈ C_ab,
                (sub s = none ∧ e = s.image μ) ∨
                (∃ w, sub s = some w ∧ ∃ u ∈ s, e = {μ u, w})) :=
by
  intro K₀ σ₀ m e_fn tris hCard4 hσ₀ he_inj he_valid ht_active hTrisNodup hTris_iff j
  intro a b C_ab V_ab lkEdges
  let m_j : Fin (K₀.n + m) := fc1tMidVert K₀.n j
  have hab_ne : a ≠ b := (he_valid j).1
  have hσ_ab : σ₀ a ≠ σ₀ b := (he_valid j).2.1
  have hPair_j : fc1tPairFinset (e_fn j) = {a, b} := rfl
  
  have hNodup_lkEdges : lkEdges.Nodup := by
    refine List.Nodup.map_on ?_ (hTrisNodup.filter _)
    intro f₁ hf₁ f₂ hf₂ hEq
    have hm₁ : m_j ∈ f₁ := of_decide_eq_true (List.mem_filter.mp hf₁).2
    have hm₂ : m_j ∈ f₂ := of_decide_eq_true (List.mem_filter.mp hf₂).2
    rw [Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase] at hEq
    calc f₁ = insert m_j (f₁.erase m_j) := (Finset.insert_erase hm₁).symm
      _ = insert m_j (f₂.erase m_j) := by rw [hEq]
      _ = f₂ := Finset.insert_erase hm₂
  have hMem_lkEdges : ∀ e : Finset (Fin (K₀.n + m)),
      e ∈ lkEdges ↔ ∃ f ∈ tris, m_j ∈ f ∧ f \ {m_j} = e := by
    intro e
    simp only [lkEdges, m_j, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨f, ⟨hf, hm⟩, hfe⟩
      exact ⟨f, hf, hm, hfe⟩
    · rintro ⟨f, hf, hm, hfe⟩
      exact ⟨f, ⟨hf, hm⟩, hfe⟩
  have hMem_Cab : ∀ s : Finset (Fin K₀.n),
      s ∈ C_ab ↔ ∃ t ∈ K₀.tets, (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) ∧
        zhTetFinset t \ {a, b} = s := by
    intro s
    simp only [C_ab, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨t, ⟨ht, hab⟩, hts⟩
      exact ⟨t, ht, hab, hts⟩
    · rintro ⟨t, ht, hab, hts⟩
      exact ⟨t, ⟨ht, hab⟩, hts⟩
  have hMem_Vab : ∀ u : Fin K₀.n, u ∈ V_ab ↔ ∃ s ∈ C_ab, u ∈ s := by
    intro u
    simp only [V_ab, Finset.mem_filter, Finset.mem_univ, true_and]
  let J_of : (Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) → Finset (Fin m) :=
    fun t => Finset.univ.filter (fun j' : Fin m => fc1tPairFinset (e_fn j') ⊆ zhTetFinset t)
  have hMem_Jof : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (j' : Fin m),
      j' ∈ J_of t ↔ fc1tPairFinset (e_fn j') ⊆ zhTetFinset t := by
    intro t j'
    simp only [J_of, Finset.mem_filter, Finset.mem_univ, true_and]
  have hNorm_iff : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n)
      (f : Finset (Fin (K₀.n + m))),
      IsFC1tTetNormalTri e_fn t f ↔
        f.card = 3 ∧
        f ⊆ (J_of t).image (fc1tMidVert K₀.n) ∧
        ∀ j_min ∈ J_of t, (∀ j' ∈ J_of t, j_min ≤ j') →
          ∀ j_opp ∈ J_of t,
            fc1tPairFinset (e_fn j_opp) = zhTetFinset t \ fc1tPairFinset (e_fn j_min) →
            ({fc1tMidVert K₀.n j_min, fc1tMidVert K₀.n j_opp} : Finset (Fin (K₀.n + m))) ⊆ f := by
    intro t f
    rfl
  classical
  
  have hMid_inj : Function.Injective (fc1tMidVert K₀.n (m := m)) := by
    intro i₁ i₂ h
    have hv := congrArg Fin.val h
    dsimp only [fc1tMidVert] at hv
    exact Fin.ext (by omega)
  have hCast_ne_mid : ∀ (u : Fin K₀.n) (i : Fin m), Fin.castAdd m u ≠ fc1tMidVert K₀.n i := by
    intro u i h
    have hv := congrArg Fin.val h
    rw [Fin.val_castAdd] at hv
    dsimp only [fc1tMidVert] at hv
    have hu_lt := u.isLt
    omega
  have hErase_insert_sdiff : ∀ {E : Finset (Fin (K₀.n + m))},
      m_j ∉ E → (insert m_j E) \ {m_j} = E := by
    intro E hm
    rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert hm]
  have hInsert_ab : ∀ {S : Finset (Fin K₀.n)},
      a ∈ S → b ∈ S → insert a (insert b (S \ {a, b})) = S := by
    intro S ha hb
    ext x
    simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | ⟨hx, _⟩)
      · exact ha
      · exact hb
      · exact hx
    · intro hx
      by_cases hxa : x = a
      · exact Or.inl hxa
      · by_cases hxb : x = b
        · exact Or.inr (Or.inl hxb)
        · exact Or.inr (Or.inr ⟨hx, not_or.mpr ⟨hxa, hxb⟩⟩)
  have hab_sub : ∀ {t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n},
      a ∈ zhTetFinset t → b ∈ zhTetFinset t → fc1tPairFinset (e_fn j) ⊆ zhTetFinset t := by
    intro t ha hb x hx
    rw [hPair_j, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  have hQuadSdiff : ∀ (x₁ x₂ y₁ y₂ : Fin K₀.n),
      x₁ ≠ y₁ → x₁ ≠ y₂ → x₂ ≠ y₁ → x₂ ≠ y₂ →
      ({x₁, x₂, y₁, y₂} : Finset (Fin K₀.n)) \ {x₁, x₂} = {y₁, y₂} := by
    intro x₁ x₂ y₁ y₂ h11 h12 h21 h22
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩
      · exact False.elim (hnot (Or.inl rfl))
      · exact False.elim (hnot (Or.inr rfl))
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), not_or.mpr ⟨h11.symm, h21.symm⟩⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), not_or.mpr ⟨h12.symm, h22.symm⟩⟩
  
  let tgtEdge : Fin K₀.n → Finset (Fin K₀.n) :=
    fun u => if σ₀ u ≠ σ₀ a then {a, u} else {b, u}
  have hNot_ab_of_Cab : ∀ {s : Finset (Fin K₀.n)}, s ∈ C_ab → a ∉ s ∧ b ∉ s := by
    intro s hs
    obtain ⟨t, _, _, hs_eq⟩ := (hMem_Cab s).mp hs
    rw [← hs_eq]
    refine ⟨fun ha_in => ?_, fun hb_in => ?_⟩
    · exact (Finset.mem_sdiff.mp ha_in).2 (Finset.mem_insert_self a {b})
    · exact (Finset.mem_sdiff.mp hb_in).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  have hNot_ab_of_Vab : ∀ {u : Fin K₀.n}, u ∈ V_ab → u ≠ a ∧ u ≠ b := by
    intro u hu
    obtain ⟨s, hs, hus⟩ := (hMem_Vab u).mp hu
    obtain ⟨hna, hnb⟩ := hNot_ab_of_Cab hs
    exact ⟨fun h => hna (h ▸ hus), fun h => hnb (h ▸ hus)⟩
  have hex_u : ∀ u ∈ V_ab, ∃ i_u : Fin m, fc1tPairFinset (e_fn i_u) = tgtEdge u := by
    intro u hu
    obtain ⟨s, hs, hus⟩ := (hMem_Vab u).mp hu
    obtain ⟨t, ht, ⟨ha, hb⟩, hs_eq⟩ := (hMem_Cab s).mp hs
    rw [← hs_eq] at hus
    have hu_t : u ∈ zhTetFinset t := (Finset.mem_sdiff.mp hus).1
    have hAct := ht_active t ht ⟨j, hab_sub ha hb⟩
    by_cases hσ : σ₀ u ≠ σ₀ a
    · dsimp only [tgtEdge]
      rw [if_pos hσ]
      exact (hAct a ha u hu_t).mpr hσ.symm
    · dsimp only [tgtEdge]
      rw [if_neg hσ]
      have hσ_eq : σ₀ u = σ₀ a := not_ne_iff.mp hσ
      have hσ_bu : σ₀ b ≠ σ₀ u := fun h => hσ_ab (hσ_eq.symm.trans h.symm)
      exact (hAct b hb u hu_t).mpr hσ_bu
  let μ : Fin K₀.n → Fin (K₀.n + m) :=
    fun u => if hu : u ∈ V_ab then fc1tMidVert K₀.n (Classical.choose (hex_u u hu))
             else Fin.castAdd m u
  have hμ_spec : ∀ u ∈ V_ab, ∃ i_u : Fin m,
      μ u = fc1tMidVert K₀.n i_u ∧ fc1tPairFinset (e_fn i_u) = tgtEdge u := by
    intro u hu
    refine ⟨Classical.choose (hex_u u hu), ?_, Classical.choose_spec (hex_u u hu)⟩
    dsimp only [μ]
    rw [dif_pos hu]
  have hTgt_sdiff : ∀ {u : Fin K₀.n}, u ≠ a → u ≠ b → tgtEdge u \ {a, b} = {u} := by
    intro u hua hub
    dsimp only [tgtEdge]
    by_cases hσ : σ₀ u ≠ σ₀ a
    · rw [if_pos hσ]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hnot⟩
        · exact False.elim (hnot (Or.inl rfl))
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, not_or.mpr ⟨hua, hub⟩⟩
    · rw [if_neg hσ]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hnot⟩
        · exact False.elim (hnot (Or.inr rfl))
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, not_or.mpr ⟨hua, hub⟩⟩
  have hμ_inj : Function.Injective μ := by
    intro u₁ u₂ hEq
    by_cases hu₁ : u₁ ∈ V_ab <;> by_cases hu₂ : u₂ ∈ V_ab
    · obtain ⟨i₁, hμ₁, hi₁⟩ := hμ_spec u₁ hu₁
      obtain ⟨i₂, hμ₂, hi₂⟩ := hμ_spec u₂ hu₂
      rw [hμ₁, hμ₂] at hEq
      have hi_eq : i₁ = i₂ := hMid_inj hEq
      have htgt_eq : tgtEdge u₁ = tgtEdge u₂ := by rw [← hi₁, hi_eq, hi₂]
      obtain ⟨hu₁a, hu₁b⟩ := hNot_ab_of_Vab hu₁
      obtain ⟨hu₂a, hu₂b⟩ := hNot_ab_of_Vab hu₂
      have hSing : ({u₁} : Finset (Fin K₀.n)) = {u₂} := by
        rw [← hTgt_sdiff hu₁a hu₁b, htgt_eq, hTgt_sdiff hu₂a hu₂b]
      exact Finset.singleton_injective hSing
    · dsimp only [μ] at hEq
      rw [dif_pos hu₁, dif_neg hu₂] at hEq
      exact False.elim (hCast_ne_mid u₂ _ hEq.symm)
    · dsimp only [μ] at hEq
      rw [dif_neg hu₁, dif_pos hu₂] at hEq
      exact False.elim (hCast_ne_mid u₁ _ hEq)
    · dsimp only [μ] at hEq
      rw [dif_neg hu₁, dif_neg hu₂] at hEq
      have hv := congrArg Fin.val hEq
      rw [Fin.val_castAdd, Fin.val_castAdd] at hv
      exact Fin.ext hv
  let P_sub : Finset (Fin K₀.n) → Prop := fun s =>
    s ∈ C_ab ∧ ∃ k : Fin m, fc1tPairFinset (e_fn k) = s ∧
      ∀ j' : Fin m, fc1tPairFinset (e_fn j') ⊆ insert a (insert b s) → (j ≤ j' ∨ k ≤ j')
  let sub : Finset (Fin K₀.n) → Option (Fin (K₀.n + m)) :=
    fun s => if hs : P_sub s then some (fc1tMidVert K₀.n (Classical.choose hs.2)) else none
  have hsub_some_iff : ∀ {s : Finset (Fin K₀.n)}, s ∈ C_ab → ∀ w : Fin (K₀.n + m),
      sub s = some w ↔ ∃ k : Fin m, w = fc1tMidVert K₀.n k ∧ fc1tPairFinset (e_fn k) = s ∧
        ∀ j' : Fin m, fc1tPairFinset (e_fn j') ⊆ insert a (insert b s) → (j ≤ j' ∨ k ≤ j') := by
    intro s hs_Cab w
    constructor
    · intro h
      dsimp only [sub] at h
      by_cases hs : P_sub s
      · rw [dif_pos hs] at h
        have hw : fc1tMidVert K₀.n (Classical.choose hs.2) = w := Option.some.inj h
        obtain ⟨hk_s, hk_min⟩ := Classical.choose_spec hs.2
        exact ⟨Classical.choose hs.2, hw.symm, hk_s, hk_min⟩
      · rw [dif_neg hs] at h
        cases h
    · rintro ⟨k, rfl, hk_s, hk_min⟩
      have hs : P_sub s := ⟨hs_Cab, k, hk_s, hk_min⟩
      dsimp only [sub]
      rw [dif_pos hs]
      have hk_eq : Classical.choose hs.2 = k :=
        he_inj _ _ ((Classical.choose_spec hs.2).1.trans hk_s.symm)
      rw [hk_eq]
  have hsub_disj : ∀ s ∈ C_ab, ∀ w, sub s = some w → ∀ u ∈ V_ab, w ≠ μ u := by
    intro s hs_Cab w hsub u hu hEq
    obtain ⟨k, hw, hk_s, _⟩ := (hsub_some_iff hs_Cab w).mp hsub
    obtain ⟨i_u, hμ_u, hi_u⟩ := hμ_spec u hu
    rw [hw, hμ_u] at hEq
    have hk_eq : k = i_u := hMid_inj hEq
    have hs_tgt : s = tgtEdge u := by rw [← hk_s, hk_eq, hi_u]
    obtain ⟨hna, hnb⟩ := hNot_ab_of_Cab hs_Cab
    dsimp only [tgtEdge] at hs_tgt
    by_cases hσ : σ₀ u ≠ σ₀ a
    · rw [if_pos hσ] at hs_tgt
      exact hna (hs_tgt ▸ Finset.mem_insert_self a {u})
    · rw [if_neg hσ] at hs_tgt
      exact hnb (hs_tgt ▸ Finset.mem_insert_self b {u})
  have hsub_inj : ∀ s₁ ∈ C_ab, ∀ s₂ ∈ C_ab, ∀ w,
      sub s₁ = some w → sub s₂ = some w → s₁ = s₂ := by
    intro s₁ hs₁ s₂ hs₂ w h₁ h₂
    obtain ⟨k₁, hw₁, hk₁_s, _⟩ := (hsub_some_iff hs₁ w).mp h₁
    obtain ⟨k₂, hw₂, hk₂_s, _⟩ := (hsub_some_iff hs₂ w).mp h₂
    have hk_eq : k₁ = k₂ := hMid_inj (hw₁.symm.trans hw₂)
    rw [← hk₁_s, hk_eq, hk₂_s]
  
  have hTet_dichotomy : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n),
      t ∈ K₀.tets → a ∈ zhTetFinset t → b ∈ zhTetFinset t →
      let s := zhTetFinset t \ {a, b}
      (∀ w : Fin (K₀.n + m), sub s = some w →
        (∀ u ∈ s, m_j ∉ ({μ u, w} : Finset (Fin (K₀.n + m)))) ∧
        (∀ f : Finset (Fin (K₀.n + m)),
          (IsFC1tTetNormalTri e_fn t f ∧ m_j ∈ f) ↔
            ∃ u ∈ s, f = insert m_j ({μ u, w} : Finset (Fin (K₀.n + m))))) ∧
      (sub s = none →
        m_j ∉ s.image μ ∧
        (∀ f : Finset (Fin (K₀.n + m)),
          (IsFC1tTetNormalTri e_fn t f ∧ m_j ∈ f) ↔
            f = insert m_j (s.image μ))) := by
    intro t ht ha hb s
    have hs_Cab : s ∈ C_ab := (hMem_Cab s).mpr ⟨t, ht, ⟨ha, hb⟩, rfl⟩
    have hIns_s : insert a (insert b s) = zhTetFinset t := hInsert_ab ha hb
    have hs_card : s.card = 2 := by
      have hab_sub_t : ({a, b} : Finset (Fin K₀.n)) ⊆ zhTetFinset t := hab_sub ha hb
      have hab_card : ({a, b} : Finset (Fin K₀.n)).card = 2 := Finset.card_pair hab_ne
      have h4 : (zhTetFinset t).card = 4 := hCard4 t ht
      dsimp only [s]
      rw [Finset.card_sdiff_of_subset hab_sub_t, h4, hab_card]
    obtain ⟨c, d, hcd, hs_cd⟩ := Finset.card_eq_two.mp hs_card
    have hc_s : c ∈ s := by rw [hs_cd]; exact Finset.mem_insert_self c {d}
    have hd_s : d ∈ s := by rw [hs_cd]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self d)
    have hc_Vab : c ∈ V_ab := (hMem_Vab c).mpr ⟨s, hs_Cab, hc_s⟩
    have hd_Vab : d ∈ V_ab := (hMem_Vab d).mpr ⟨s, hs_Cab, hd_s⟩
    obtain ⟨hca, hcb⟩ := hNot_ab_of_Vab hc_Vab
    obtain ⟨hda, hdb⟩ := hNot_ab_of_Vab hd_Vab
    have hc_t : c ∈ zhTetFinset t := (Finset.mem_sdiff.mp hc_s).1
    have hd_t : d ∈ zhTetFinset t := (Finset.mem_sdiff.mp hd_s).1
    have hSt_eq : zhTetFinset t = {a, b, c, d} := by
      rw [← hIns_s, hs_cd]
    have hs_img : s.image μ = {μ c, μ d} := by
      rw [hs_cd, Finset.image_insert, Finset.image_singleton]
    obtain ⟨i_c, hμ_c, hi_c⟩ := hμ_spec c hc_Vab
    obtain ⟨i_d, hμ_d, hi_d⟩ := hμ_spec d hd_Vab
    have hu_in_tgt : ∀ u : Fin K₀.n, u ∈ tgtEdge u := by
      intro u
      dsimp only [tgtEdge]
      split_ifs <;> exact Finset.mem_insert_of_mem (Finset.mem_singleton_self u)
    have htgt_sub_t : ∀ {u : Fin K₀.n}, u ∈ zhTetFinset t → tgtEdge u ⊆ zhTetFinset t := by
      intro u hu_t x hx
      dsimp only [tgtEdge] at hx
      by_cases hσ : σ₀ u ≠ σ₀ a
      · rw [if_pos hσ] at hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ha
        · exact hu_t
      · rw [if_neg hσ] at hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hb
        · exact hu_t
    have hj_ne_ic : j ≠ i_c := by
      intro hEq
      have hPairEq : ({a, b} : Finset (Fin K₀.n)) = tgtEdge c := by
        rw [← hPair_j, hEq, hi_c]
      have hc_ab : c ∈ ({a, b} : Finset (Fin K₀.n)) := hPairEq.symm ▸ hu_in_tgt c
      rw [Finset.mem_insert, Finset.mem_singleton] at hc_ab
      rcases hc_ab with rfl | rfl
      · exact hca rfl
      · exact hcb rfl
    have hj_ne_id : j ≠ i_d := by
      intro hEq
      have hPairEq : ({a, b} : Finset (Fin K₀.n)) = tgtEdge d := by
        rw [← hPair_j, hEq, hi_d]
      have hd_ab : d ∈ ({a, b} : Finset (Fin K₀.n)) := hPairEq.symm ▸ hu_in_tgt d
      rw [Finset.mem_insert, Finset.mem_singleton] at hd_ab
      rcases hd_ab with rfl | rfl
      · exact hda rfl
      · exact hdb rfl
    have hmj_ne_μc : m_j ≠ μ c := by
      rw [hμ_c]
      exact fun h => hj_ne_ic (hMid_inj h)
    have hmj_ne_μd : m_j ≠ μ d := by
      rw [hμ_d]
      exact fun h => hj_ne_id (hMid_inj h)
    have hμc_ne_μd : μ c ≠ μ d := fun h => hcd (hμ_inj h)
    have hmj_not_img : m_j ∉ s.image μ := by
      rw [hs_img, Finset.mem_insert, Finset.mem_singleton]
      exact not_or.mpr ⟨hmj_ne_μc, hmj_ne_μd⟩
    have hCard_ins_img : (insert m_j (s.image μ)).card = 3 := by
      rw [Finset.card_insert_of_notMem hmj_not_img, hs_img, Finset.card_pair hμc_ne_μd]
    have hj_Jt : j ∈ J_of t := (hMem_Jof t j).mpr (hab_sub ha hb)
    have hic_Jt : i_c ∈ J_of t := (hMem_Jof t i_c).mpr (hi_c ▸ htgt_sub_t hc_t)
    have hid_Jt : i_d ∈ J_of t := (hMem_Jof t i_d).mpr (hi_d ▸ htgt_sub_t hd_t)
    
    have hMixed_edge : ∀ (j' : Fin m) (x u : Fin K₀.n),
        fc1tPairFinset (e_fn j') = {x, u} →
        σ₀ x ≠ σ₀ u →
        (x = a ∨ x = b) →
        (u = c ∨ u = d) →
        j' = i_c ∨ j' = i_d := by
      intro j' x u hPair hσ_xu hx_ab hu_cd
      have hPair_tgt : fc1tPairFinset (e_fn j') = tgtEdge u := by
        rw [hPair]
        dsimp only [tgtEdge]
        rcases hx_ab with rfl | rfl
        · rw [if_pos hσ_xu.symm]
        · have hσ_ua : ¬ (σ₀ u ≠ σ₀ a) := by
            intro hne
            rcases hσ₀ a with ha_s | ha_s <;>
              rcases hσ₀ b with hb_s | hb_s <;>
              rcases hσ₀ u with hu_s | hu_s <;>
              omega
          rw [if_neg hσ_ua]
      rcases hu_cd with rfl | rfl
      · exact Or.inl (he_inj _ _ (hPair_tgt.trans hi_c.symm))
      · exact Or.inr (he_inj _ _ (hPair_tgt.trans hi_d.symm))
    have hJt_class : ∀ j' ∈ J_of t,
        j' = j ∨ j' = i_c ∨ j' = i_d ∨ fc1tPairFinset (e_fn j') = s := by
      intro j' hj'
      have hSub : fc1tPairFinset (e_fn j') ⊆ {a, b, c, d} :=
        hSt_eq ▸ (hMem_Jof t j').mp hj'
      let p := (e_fn j').1
      let q := (e_fn j').2
      have hpq_ne : p ≠ q := (he_valid j').1
      have hσ_pq : σ₀ p ≠ σ₀ q := (he_valid j').2.1
      have hPair_pq : fc1tPairFinset (e_fn j') = {p, q} := rfl
      have hp_mem : p ∈ ({a, b, c, d} : Finset (Fin K₀.n)) :=
        hSub (by rw [hPair_pq]; exact Finset.mem_insert_self p {q})
      have hq_mem : q ∈ ({a, b, c, d} : Finset (Fin K₀.n)) :=
        hSub (by rw [hPair_pq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem hq_mem
      have hp_split : (p = a ∨ p = b) ∨ (p = c ∨ p = d) := by tauto
      have hq_split : (q = a ∨ q = b) ∨ (q = c ∨ q = d) := by tauto
      rcases hp_split with hp_ab | hp_cd <;> rcases hq_split with hq_ab | hq_cd
      · have hpq_ab : ({p, q} : Finset (Fin K₀.n)) = {a, b} := by
          rcases hp_ab with hp | hp <;> rcases hq_ab with hq | hq
          · exact False.elim (hpq_ne (hp.trans hq.symm))
          · rw [hp, hq]
          · rw [hp, hq, Finset.pair_comm]
          · exact False.elim (hpq_ne (hp.trans hq.symm))
        exact Or.inl (he_inj _ _ (by rw [hPair_pq, hpq_ab, ← hPair_j]))
      · rcases hMixed_edge j' p q hPair_pq hσ_pq hp_ab hq_cd with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      · have hPair_qp : fc1tPairFinset (e_fn j') = {q, p} := by
          rw [hPair_pq, Finset.pair_comm]
        rcases hMixed_edge j' q p hPair_qp hσ_pq.symm hq_ab hp_cd with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      · have hpq_cd : ({p, q} : Finset (Fin K₀.n)) = s := by
          rw [hs_cd]
          rcases hp_cd with hp | hp <;> rcases hq_cd with hq | hq
          · exact False.elim (hpq_ne (hp.trans hq.symm))
          · rw [hp, hq]
          · rw [hp, hq, Finset.pair_comm]
          · exact False.elim (hpq_ne (hp.trans hq.symm))
        exact Or.inr (Or.inr (Or.inr (by rw [hPair_pq, hpq_cd])))
    constructor
    · 
      intro w hsub
      obtain ⟨k, hw_eq, hk_s, hk_min₀⟩ := (hsub_some_iff hs_Cab w).mp hsub
      have hk_min : ∀ j' ∈ J_of t, j ≤ j' ∨ k ≤ j' := by
        intro j' hj'
        exact hk_min₀ j' (by rw [hIns_s]; exact (hMem_Jof t j').mp hj')
      have hk_Jt : k ∈ J_of t := by
        rw [hMem_Jof, hk_s]
        exact Finset.sdiff_subset
      have hk_ne_j : k ≠ j := by
        intro hEq
        have ha_s : a ∈ s := by
          rw [← hk_s, hEq, hPair_j]
          exact Finset.mem_insert_self a {b}
        exact (hNot_ab_of_Cab hs_Cab).1 ha_s
      have hmj_ne_w : m_j ≠ w := by
        rw [hw_eq]
        exact fun h => hk_ne_j (hMid_inj h).symm
      have hmj_not_uw : ∀ u ∈ s, m_j ∉ ({μ u, w} : Finset (Fin (K₀.n + m))) := by
        intro u hu_s
        rw [hs_cd, Finset.mem_insert, Finset.mem_singleton] at hu_s
        rw [Finset.mem_insert, Finset.mem_singleton]
        rcases hu_s with rfl | rfl
        · exact not_or.mpr ⟨hmj_ne_μc, hmj_ne_w⟩
        · exact not_or.mpr ⟨hmj_ne_μd, hmj_ne_w⟩
      have hMin_jk : ∀ j₀ ∈ J_of t, (∀ j' ∈ J_of t, j₀ ≤ j') → j₀ = j ∨ j₀ = k := by
        intro j₀ hj₀ hj₀_le
        rcases hk_min j₀ hj₀ with hj_le | hk_le
        · exact Or.inl (le_antisymm (hj₀_le j hj_Jt) hj_le)
        · exact Or.inr (le_antisymm (hj₀_le k hk_Jt) hk_le)
      have hOpp_jk : fc1tPairFinset (e_fn k) = zhTetFinset t \ fc1tPairFinset (e_fn j) := by
        rw [hk_s, hPair_j]
      have hOpp_kj : fc1tPairFinset (e_fn j) = zhTetFinset t \ fc1tPairFinset (e_fn k) := by
        rw [hPair_j, hk_s, hs_cd, hSt_eq]
        have hPerm : ({a, b, c, d} : Finset (Fin K₀.n)) = {c, d, a, b} := by
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        rw [hPerm]
        exact (hQuadSdiff c d a b hca hcb hda hdb).symm
      have hImg_Jt : (J_of t).image (fc1tMidVert K₀.n) = {m_j, w, μ c, μ d} := by
        ext x
        simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨j', hj', rfl⟩
          rcases hJt_class j' hj' with rfl | rfl | rfl | hj'_s
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inl hμ_c.symm))
          · exact Or.inr (Or.inr (Or.inr hμ_d.symm))
          · have hj'_k : j' = k := he_inj _ _ (hj'_s.trans hk_s.symm)
            rw [hj'_k, ← hw_eq]
            exact Or.inr (Or.inl rfl)
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨j, hj_Jt, rfl⟩
          · exact ⟨k, hk_Jt, hw_eq.symm⟩
          · exact ⟨i_c, hic_Jt, hμ_c.symm⟩
          · exact ⟨i_d, hid_Jt, hμ_d.symm⟩
      refine ⟨hmj_not_uw, fun f => ?_⟩
      rw [hNorm_iff]
      constructor
      · rintro ⟨⟨hf_card, hf_sub, hf_diag⟩, hm_j⟩
        let j_min := (J_of t).min' ⟨j, hj_Jt⟩
        have hj_min_mem : j_min ∈ J_of t := Finset.min'_mem (J_of t) ⟨j, hj_Jt⟩
        have hj_min_le : ∀ j' ∈ J_of t, j_min ≤ j' := fun j' hj' => Finset.min'_le _ j' hj'
        have hw_f : w ∈ f := by
          rcases hMin_jk j_min hj_min_mem hj_min_le with hmin_j | hmin_k
          · have hSub_diag := hf_diag j hj_Jt (hmin_j ▸ hj_min_le) k hk_Jt hOpp_jk
            rw [← hw_eq] at hSub_diag
            exact hSub_diag (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          · have hSub_diag := hf_diag k hk_Jt (hmin_k ▸ hj_min_le) j hj_Jt hOpp_kj
            rw [← hw_eq] at hSub_diag
            exact hSub_diag (Finset.mem_insert_self _ _)
        have hmw_sub : ({m_j, w} : Finset (Fin (K₀.n + m))) ⊆ f := by
          intro x hx
          rw [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hm_j
          · exact hw_f
        have hCard_sdiff : (f \ {m_j, w}).card = 1 := by
          rw [Finset.card_sdiff_of_subset hmw_sub, hf_card, Finset.card_pair hmj_ne_w]
        obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hCard_sdiff
        have hz_mem : z ∈ f \ {m_j, w} := by rw [hz_eq]; exact Finset.mem_singleton_self z
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hz_mem
        obtain ⟨hz_f, hz_not_mw⟩ := hz_mem
        have hz_quad : z ∈ ({m_j, w, μ c, μ d} : Finset (Fin (K₀.n + m))) :=
          hImg_Jt ▸ hf_sub hz_f
        rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hz_quad
        have hf_reconstruct : f = insert m_j {z, w} := by
          have hUni : (f \ {m_j, w}) ∪ {m_j, w} = f := Finset.sdiff_union_of_subset hmw_sub
          rw [← hUni, hz_eq]
          ext x
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          tauto
        rcases hz_quad with rfl | rfl | rfl | rfl
        · exact False.elim (hz_not_mw (Or.inl rfl))
        · exact False.elim (hz_not_mw (Or.inr rfl))
        · exact ⟨c, hc_s, hf_reconstruct⟩
        · exact ⟨d, hd_s, hf_reconstruct⟩
      · rintro ⟨u, hu_s, rfl⟩
        have hu_Vab : u ∈ V_ab := (hMem_Vab u).mpr ⟨s, hs_Cab, hu_s⟩
        have hμu_ne_w : μ u ≠ w := (hsub_disj s hs_Cab w hsub u hu_Vab).symm
        have hf_card : (insert m_j ({μ u, w} : Finset (Fin (K₀.n + m)))).card = 3 := by
          rw [Finset.card_insert_of_notMem (hmj_not_uw u hu_s), Finset.card_pair hμu_ne_w]
        have hf_sub : insert m_j ({μ u, w} : Finset (Fin (K₀.n + m))) ⊆
            (J_of t).image (fc1tMidVert K₀.n) := by
          rw [hImg_Jt]
          have hu_cd : u = c ∨ u = d := by
            rw [hs_cd, Finset.mem_insert, Finset.mem_singleton] at hu_s
            exact hu_s
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hu_cd with rfl | rfl <;> tauto
        refine ⟨⟨hf_card, hf_sub, ?_⟩, Finset.mem_insert_self _ _⟩
        intro j₀ hj₀ hj₀_le j_opp _ hopp
        rcases hMin_jk j₀ hj₀ hj₀_le with rfl | rfl
        · have hopp_eq : j_opp = k := he_inj _ _ (hopp.trans hOpp_jk.symm)
          rw [hopp_eq, ← hw_eq]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          tauto
        · have hopp_eq : j_opp = j := he_inj _ _ (hopp.trans hOpp_kj.symm)
          rw [hopp_eq, ← hw_eq]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          tauto
    · 
      intro hnone
      have hNoSub : ¬ ∃ k : Fin m, fc1tPairFinset (e_fn k) = s ∧
          ∀ j' ∈ J_of t, j ≤ j' ∨ k ≤ j' := by
        rintro ⟨k, hk_s, hk_min⟩
        have hSome : sub s = some (fc1tMidVert K₀.n k) := by
          refine (hsub_some_iff hs_Cab (fc1tMidVert K₀.n k)).mpr ⟨k, rfl, hk_s, ?_⟩
          intro j' hj'
          exact hk_min j' ((hMem_Jof t j').mpr (hIns_s ▸ hj'))
        rw [hnone] at hSome
        cases hSome
      refine ⟨hmj_not_img, fun f => ?_⟩
      rw [hNorm_iff]
      by_cases hσ_cd : σ₀ c = σ₀ d
      · 
        have hNo_s_edge : ∀ j' : Fin m, fc1tPairFinset (e_fn j') ≠ s := by
          intro j' hEq
          have hp_in : (e_fn j').1 ∈ ({c, d} : Finset (Fin K₀.n)) := by
            rw [← hs_cd, ← hEq]
            exact Finset.mem_insert_self _ _
          have hq_in : (e_fn j').2 ∈ ({c, d} : Finset (Fin K₀.n)) := by
            rw [← hs_cd, ← hEq]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          rw [Finset.mem_insert, Finset.mem_singleton] at hp_in hq_in
          have hσ_pq : σ₀ (e_fn j').1 ≠ σ₀ (e_fn j').2 := (he_valid j').2.1
          rcases hp_in with hp | hp <;> rcases hq_in with hq | hq
          · exact hσ_pq (by rw [hp, hq])
          · exact hσ_pq (by rw [hp, hq]; exact hσ_cd)
          · exact hσ_pq (by rw [hp, hq]; exact hσ_cd.symm)
          · exact hσ_pq (by rw [hp, hq])
        have hImg_Jt : (J_of t).image (fc1tMidVert K₀.n) = insert m_j (s.image μ) := by
          rw [hs_img]
          ext x
          simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨j', hj', rfl⟩
            rcases hJt_class j' hj' with rfl | rfl | rfl | hj'_s
            · exact Or.inl rfl
            · exact Or.inr (Or.inl hμ_c.symm)
            · exact Or.inr (Or.inr hμ_d.symm)
            · exact False.elim (hNo_s_edge j' hj'_s)
          · rintro (rfl | rfl | rfl)
            · exact ⟨j, hj_Jt, rfl⟩
            · exact ⟨i_c, hic_Jt, hμ_c.symm⟩
            · exact ⟨i_d, hid_Jt, hμ_d.symm⟩
        constructor
        · rintro ⟨⟨hf_card, hf_sub, _⟩, _⟩
          rw [hImg_Jt] at hf_sub
          exact Finset.eq_of_subset_of_card_le hf_sub (by omega)
        · rintro rfl
          refine ⟨⟨hCard_ins_img, hImg_Jt.symm.subset, ?_⟩, Finset.mem_insert_self _ _⟩
          intro j₀ hj₀ _ j_opp hj_opp _ x hx
          rw [← hImg_Jt]
          rw [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_image_of_mem _ hj₀
          · exact Finset.mem_image_of_mem _ hj_opp
      · 
        obtain ⟨k, hk_cd⟩ := (ht_active t ht ⟨j, hab_sub ha hb⟩ c hc_t d hd_t).mpr hσ_cd
        have hk_s : fc1tPairFinset (e_fn k) = s := by rw [hk_cd, hs_cd]
        have hMin_cd : ∀ j₀ ∈ J_of t, (∀ j' ∈ J_of t, j₀ ≤ j') → j₀ = i_c ∨ j₀ = i_d := by
          intro j₀ hj₀ hj₀_le
          rcases hJt_class j₀ hj₀ with rfl | rfl | rfl | hj₀_s
          · exact False.elim (hNoSub ⟨k, hk_s, fun j' hj' => Or.inl (hj₀_le j' hj')⟩)
          · exact Or.inl rfl
          · exact Or.inr rfl
          · have hj₀_k : j₀ = k := he_inj _ _ (hj₀_s.trans hk_s.symm)
            exact False.elim (hNoSub ⟨k, hk_s, fun j' hj' => Or.inr (hj₀_k ▸ hj₀_le j' hj')⟩)
        have hOpp_cd_dc :
            fc1tPairFinset (e_fn i_d) = zhTetFinset t \ fc1tPairFinset (e_fn i_c) ∧
            fc1tPairFinset (e_fn i_c) = zhTetFinset t \ fc1tPairFinset (e_fn i_d) := by
          rw [hi_c, hi_d, hSt_eq]
          dsimp only [tgtEdge]
          by_cases hσ_ca : σ₀ c ≠ σ₀ a
          · have hσ_da : ¬ (σ₀ d ≠ σ₀ a) := by
              intro hne
              rcases hσ₀ a with ha_s | ha_s <;>
                rcases hσ₀ c with hc_s' | hc_s' <;>
                rcases hσ₀ d with hd_s' | hd_s' <;>
                omega
            rw [if_pos hσ_ca, if_neg hσ_da]
            have hPerm1 : ({a, b, c, d} : Finset (Fin K₀.n)) = {a, c, b, d} := by
              ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
            have hPerm2 : ({a, b, c, d} : Finset (Fin K₀.n)) = {b, d, a, c} := by
              ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
            refine ⟨?_, ?_⟩
            · rw [hPerm1]
              exact (hQuadSdiff a c b d hab_ne hda.symm hcb hcd).symm
            · rw [hPerm2]
              exact (hQuadSdiff b d a c hab_ne.symm hcb.symm hda hcd.symm).symm
          · have hσ_da : σ₀ d ≠ σ₀ a := by
              have hσ_eq : σ₀ c = σ₀ a := not_ne_iff.mp hσ_ca
              intro hEq
              exact hσ_cd (hσ_eq.trans hEq.symm)
            rw [if_neg hσ_ca, if_pos hσ_da]
            have hPerm1 : ({a, b, c, d} : Finset (Fin K₀.n)) = {b, c, a, d} := by
              ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
            have hPerm2 : ({a, b, c, d} : Finset (Fin K₀.n)) = {a, d, b, c} := by
              ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
            refine ⟨?_, ?_⟩
            · rw [hPerm1]
              exact (hQuadSdiff b c a d hab_ne.symm hdb.symm hca hcd).symm
            · rw [hPerm2]
              exact (hQuadSdiff a d b c hab_ne hca.symm hdb hcd.symm).symm
        constructor
        · rintro ⟨⟨hf_card, _, hf_diag⟩, hm_j⟩
          let j_min := (J_of t).min' ⟨j, hj_Jt⟩
          have hj_min_mem : j_min ∈ J_of t := Finset.min'_mem (J_of t) ⟨j, hj_Jt⟩
          have hj_min_le : ∀ j' ∈ J_of t, j_min ≤ j' := fun j' hj' => Finset.min'_le _ j' hj'
          have hSub_cd : s.image μ ⊆ f := by
            rw [hs_img]
            rcases hMin_cd j_min hj_min_mem hj_min_le with hmin_c | hmin_d
            · have hSub_diag := hf_diag i_c hic_Jt (hmin_c ▸ hj_min_le) i_d hid_Jt hOpp_cd_dc.1
              rwa [← hμ_c, ← hμ_d] at hSub_diag
            · have hSub_diag := hf_diag i_d hid_Jt (hmin_d ▸ hj_min_le) i_c hic_Jt hOpp_cd_dc.2
              rw [← hμ_d, ← hμ_c, Finset.pair_comm] at hSub_diag
              exact hSub_diag
          have hSub_ins : insert m_j (s.image μ) ⊆ f :=
            Finset.insert_subset_iff.mpr ⟨hm_j, hSub_cd⟩
          exact (Finset.eq_of_subset_of_card_le hSub_ins (by omega)).symm
        · rintro rfl
          have hf_sub : insert m_j (s.image μ) ⊆ (J_of t).image (fc1tMidVert K₀.n) := by
            rw [hs_img]
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact Finset.mem_image_of_mem _ hj_Jt
            · exact hμ_c ▸ Finset.mem_image_of_mem _ hic_Jt
            · exact hμ_d ▸ Finset.mem_image_of_mem _ hid_Jt
          refine ⟨⟨hCard_ins_img, hf_sub, ?_⟩, Finset.mem_insert_self _ _⟩
          intro j₀ hj₀ hj₀_le j_opp _ hopp
          rw [hs_img]
          rcases hMin_cd j₀ hj₀ hj₀_le with rfl | rfl
          · have hopp_eq : j_opp = i_d := he_inj _ _ (hopp.trans hOpp_cd_dc.1.symm)
            rw [hopp_eq, ← hμ_c, ← hμ_d]
            exact Finset.subset_insert _ _
          · have hopp_eq : j_opp = i_c := he_inj _ _ (hopp.trans hOpp_cd_dc.2.symm)
            rw [hopp_eq, ← hμ_d, ← hμ_c, Finset.pair_comm]
            exact Finset.subset_insert _ _
  
  refine ⟨hNodup_lkEdges, μ, sub, hμ_inj, hsub_disj, hsub_inj, ?_⟩
  intro e
  rw [hMem_lkEdges]
  constructor
  · rintro ⟨f, hf_tris, hm_j, rfl⟩
    obtain ⟨t, ht, hf_norm⟩ := (hTris_iff f).mp hf_tris
    have hj_Jt : j ∈ J_of t := by
      have hm_img : m_j ∈ (J_of t).image (fc1tMidVert K₀.n) :=
        ((hNorm_iff t f).mp hf_norm).2.1 hm_j
      obtain ⟨j', hj', hj'_eq⟩ := Finset.mem_image.mp hm_img
      have hj'_j : j' = j := hMid_inj hj'_eq
      exact hj'_j ▸ hj'
    have hab_t : fc1tPairFinset (e_fn j) ⊆ zhTetFinset t := (hMem_Jof t j).mp hj_Jt
    have ha : a ∈ zhTetFinset t := hab_t (by rw [hPair_j]; exact Finset.mem_insert_self a {b})
    have hb : b ∈ zhTetFinset t :=
      hab_t (by rw [hPair_j]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    let s := zhTetFinset t \ {a, b}
    have hs_Cab : s ∈ C_ab := (hMem_Cab s).mpr ⟨t, ht, ⟨ha, hb⟩, rfl⟩
    obtain ⟨hSomeBranch, hNoneBranch⟩ := hTet_dichotomy t ht ha hb
    refine ⟨s, hs_Cab, ?_⟩
    cases hsub : sub s with
    | none =>
      obtain ⟨hmj_not_img, hf_iff⟩ := hNoneBranch hsub
      have hf_eq : f = insert m_j (s.image μ) := (hf_iff f).mp ⟨hf_norm, hm_j⟩
      left
      exact ⟨rfl, by rw [hf_eq, hErase_insert_sdiff hmj_not_img]⟩
    | some w =>
      obtain ⟨hmj_not_uw, hf_iff⟩ := hSomeBranch w hsub
      obtain ⟨u, hu_s, hf_eq⟩ := (hf_iff f).mp ⟨hf_norm, hm_j⟩
      right
      exact ⟨w, rfl, u, hu_s, by rw [hf_eq, hErase_insert_sdiff (hmj_not_uw u hu_s)]⟩
  · rintro ⟨s, hs_Cab, hDisj⟩
    obtain ⟨t, ht, ⟨ha, hb⟩, rfl⟩ := (hMem_Cab s).mp hs_Cab
    obtain ⟨hSomeBranch, hNoneBranch⟩ := hTet_dichotomy t ht ha hb
    rcases hDisj with ⟨hnone, rfl⟩ | ⟨w, hsome, u, hu_s, rfl⟩
    · obtain ⟨hmj_not_img, hf_iff⟩ := hNoneBranch hnone
      let f := insert m_j ((zhTetFinset t \ {a, b}).image μ)
      have hf_norm : IsFC1tTetNormalTri e_fn t f := ((hf_iff f).mpr rfl).1
      exact ⟨f, (hTris_iff f).mpr ⟨t, ht, hf_norm⟩, Finset.mem_insert_self _ _,
        hErase_insert_sdiff hmj_not_img⟩
    · obtain ⟨hmj_not_uw, hf_iff⟩ := hSomeBranch w hsome
      let f := insert m_j ({μ u, w} : Finset (Fin (K₀.n + m)))
      have hf_norm : IsFC1tTetNormalTri e_fn t f := ((hf_iff f).mpr ⟨u, hu_s, rfl⟩).1
      exact ⟨f, (hTris_iff f).mpr ⟨t, ht, hf_norm⟩, Finset.mem_insert_self _ _,
        hErase_insert_sdiff (hmj_not_uw u hu_s)⟩


theorem fc1t_tet_slice_classification_and_two_sided : ∀ (K₀ : ZHCombMan3)
      (σ₀ : Fin K₀.n → ℤ)
      (m : ℕ)
      (e_fn : Fin m → Fin K₀.n × Fin K₀.n),
      IsFC1CombMan3 K₀ →
      0 < m →
      (∀ v : Fin K₀.n, σ₀ v = -1 ∨ σ₀ v = 1) →
      (∀ i j : Fin m, fc1tPairFinset (e_fn i) = fc1tPairFinset (e_fn j) → i = j) →
      (∀ j : Fin m,
        (e_fn j).1 ≠ (e_fn j).2 ∧
        σ₀ (e_fn j).1 ≠ σ₀ (e_fn j).2 ∧
        ∃ t ∈ K₀.tets, (e_fn j).1 ∈ zhTetFinset t ∧ (e_fn j).2 ∈ zhTetFinset t) →
      (∀ t ∈ K₀.tets,
        (∃ j : Fin m, fc1tPairFinset (e_fn j) ⊆ zhTetFinset t) →
        (∀ u ∈ zhTetFinset t, ∀ v ∈ zhTetFinset t,
          (∃ j : Fin m, fc1tPairFinset (e_fn j) = {u, v}) ↔ σ₀ u ≠ σ₀ v) ∧
        (∀ v ∈ zhTetFinset t, ∀ f : Finset (Fin K₀.n), K₀.isBdryFace f → v ∉ f)) →
      let K := fc1tIterMan K₀ m e_fn
      let X₀ := fc1tSliceVerts K₀.n m
      let σ_side := fc1tSideSign m σ₀
      let tris := fc1SurfTris K X₀
      surf2Verts K.n tris = X₀ ∧
      (∀ t ∈ K.tets, ¬ (zhTetFinset t ⊆ X₀)) ∧
      (∀ e : Finset (Fin K.n), e.card = 2 → e ⊆ X₀ →
        (∃ t ∈ K.tets, e ⊆ zhTetFinset t) → e ∈ surf2Edges K.n tris) ∧
      (∀ t ∈ K.tets, (zhTetFinset t ∩ X₀).Nonempty →
        ∀ v ∈ zhTetFinset t, v ∉ X₀ → (σ_side v = -1 ∨ σ_side v = 1)) ∧
      (∀ t ∈ K.tets, (zhTetFinset t ∩ X₀).Nonempty →
        ¬ ((∃ u ∈ zhTetFinset t, σ_side u = -1) ∧ (∃ w ∈ zhTetFinset t, σ_side w = 1))) ∧
      (∀ f ∈ tris,
        (∃ t_neg ∈ K.tets, f ⊆ zhTetFinset t_neg ∧
          ∀ u ∈ zhTetFinset t_neg \ f, σ_side u = -1) ∧
        (∃ t_pos ∈ K.tets, f ⊆ zhTetFinset t_pos ∧
          ∀ u ∈ zhTetFinset t_pos \ f, σ_side u = 1)) ∧
      tris ≠ [] ∧
      tris.Nodup ∧
      (∀ f ∈ tris, f.card = 3) ∧
      (∀ e ∈ surf2Edges K.n tris, (tris.filter (fun f => decide (e ⊆ f))).length = 2) ∧
      (∀ j : Fin m,
        let a := (e_fn j).1
        let b := (e_fn j).2
        let C_ab := (K₀.tets.filter (fun t => decide (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {a, b})
        let V_ab := Finset.univ.filter (fun u => ∃ s ∈ C_ab, u ∈ s)
        let lkEdges := (tris.filter (fun f => decide (fc1tMidVert K₀.n j ∈ f))).map
          (fun f => f \ {fc1tMidVert K₀.n j})
        lkEdges.Nodup ∧
        ∃ (μ : Fin K₀.n → Fin (K₀.n + m))
          (sub : Finset (Fin K₀.n) → Option (Fin (K₀.n + m))),
          Function.Injective μ ∧
          (∀ s ∈ C_ab, ∀ w, sub s = some w → ∀ u ∈ V_ab, w ≠ μ u) ∧
          (∀ s₁ ∈ C_ab, ∀ s₂ ∈ C_ab, ∀ w, sub s₁ = some w → sub s₂ = some w → s₁ = s₂) ∧
          (∀ e : Finset (Fin (K₀.n + m)),
            e ∈ lkEdges ↔
              ∃ s ∈ C_ab,
                (sub s = none ∧ e = s.image μ) ∨
                (∃ w, sub s = some w ∧ ∃ u ∈ s, e = {μ u, w}))) :=
by
  intro K₀ σ₀ m e_fn hFC1 hm hσ₀ he_inj he_valid ht_active
  dsimp only
  let K : ZHCombMan3 := fc1tIterMan K₀ m e_fn
  let X₀ : Finset (Fin (K₀.n + m)) := fc1tSliceVerts K₀.n m
  let σ_side : Fin (K₀.n + m) → ℤ := fc1tSideSign m σ₀
  let tris : List (Finset (Fin (K₀.n + m))) := fc1SurfTris K X₀
  have hFlatAssoc : ∀ {α β γ : Type} (L : List α) (g₁ : α → List β) (g₂ : β → List γ),
      (L.flatMap g₁).flatMap g₂ = L.flatMap (fun x => (g₁ x).flatMap g₂) := by
    intro α β γ L g₁ g₂
    induction L with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.flatMap_cons, List.flatMap_append, ih]
  have hIter_flatMap : ∀ {n₀ : ℕ} (r : ℕ)
      (tets₀ : List (Fin n₀ × Fin n₀ × Fin n₀ × Fin n₀))
      (e_r : Fin r → Fin n₀ × Fin n₀),
      fc1tIterTets r tets₀ e_r = tets₀.flatMap (fun t => fc1tIterTets r [t] e_r) := by
    intro n₀ r
    induction r with
    | zero =>
      intro tets₀ e_r
      induction tets₀ with
      | nil => rfl
      | cons hd tl iht =>
        change hd :: tl = hd :: tl.flatMap (fun t => fc1tIterTets 0 [t] e_r)
        exact congrArg (List.cons hd) iht
    | succ r ihr =>
      intro tets₀ e_r
      dsimp only [fc1tIterTets, fc1tBisectTets]
      rw [ihr tets₀ (fun j => e_r j.castSucc), hFlatAssoc]
  have hMem_Ktets : ∀ τ : Fin (K₀.n + m) × Fin (K₀.n + m) × Fin (K₀.n + m) × Fin (K₀.n + m),
      τ ∈ K.tets ↔ ∃ t ∈ K₀.tets, τ ∈ fc1tIterTets m [t] e_fn := by
    intro τ
    change τ ∈ fc1tIterTets m K₀.tets e_fn ↔ _
    rw [hIter_flatMap m K₀.tets e_fn, List.mem_flatMap]
  have hs2 := fun (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) =>
    fc1t_single_tet_bisect_normal_tri_and_flanking K₀.n m σ₀ e_fn t hσ₀ he_inj
      (fun j => ⟨(he_valid j).1, (he_valid j).2.1⟩)
  have hActive_of_inter : ∀ {t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n}
      {τ : Fin (K₀.n + m) × Fin (K₀.n + m) × Fin (K₀.n + m) × Fin (K₀.n + m)},
      τ ∈ fc1tIterTets m [t] e_fn →
      (zhTetFinset τ ∩ X₀).Nonempty →
      ∃ j : Fin m, fc1tPairFinset (e_fn j) ⊆ zhTetFinset t := by
    intro t τ hτ hne
    by_contra hno
    have hEmpty : zhTetFinset τ ∩ X₀ = ∅ :=
      (((hs2 t).1 (fun j hj => hno ⟨j, hj⟩)).1 τ hτ).2
    rw [hEmpty] at hne
    exact Finset.not_nonempty_empty hne
  have hActive_of_norm : ∀ {t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n}
      {f : Finset (Fin (K₀.n + m))},
      IsFC1tTetNormalTri e_fn t f →
      ∃ j : Fin m, fc1tPairFinset (e_fn j) ⊆ zhTetFinset t := by
    intro t f hf
    by_contra hno
    exact ((hs2 t).1 (fun j hj => hno ⟨j, hj⟩)).2 f hf
  have hTrisNodup : tris.Nodup := by
    dsimp only [tris, fc1SurfTris]
    exact (Finset.nodup_toList _).filter _
  have hTris_iff : ∀ f : Finset (Fin (K₀.n + m)),
      f ∈ tris ↔ ∃ t ∈ K₀.tets, IsFC1tTetNormalTri e_fn t f := by
    intro f
    dsimp only [tris, fc1SurfTris]
    rw [List.mem_filter, Finset.mem_toList, Finset.mem_powersetCard, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hf_X0, hf_card⟩, τ, hτ_K, hf_τ⟩
      obtain ⟨t, ht, hτ_loc⟩ := (hMem_Ktets τ).mp hτ_K
      obtain ⟨x, hx⟩ : f.Nonempty := Finset.card_pos.mp (by omega)
      have hne : (zhTetFinset τ ∩ X₀).Nonempty :=
        ⟨x, Finset.mem_inter.mpr ⟨hf_τ hx, hf_X0 hx⟩⟩
      have hex := hActive_of_inter hτ_loc hne
      have hAct := (hs2 t).2 (hFC1.2.2.1 t ht) hex (ht_active t ht hex).1
      exact ⟨t, ht, (hAct.2.1 f).mp ⟨hf_card, hf_X0, τ, hτ_loc, hf_τ⟩⟩
    · rintro ⟨t, ht, hf_norm⟩
      have hex := hActive_of_norm hf_norm
      have hAct := (hs2 t).2 (hFC1.2.2.1 t ht) hex (ht_active t ht hex).1
      obtain ⟨hf_card, hf_X0, τ, hτ_loc, hf_τ⟩ := (hAct.2.1 f).mpr hf_norm
      exact ⟨⟨hf_X0, hf_card⟩, τ, (hMem_Ktets τ).mpr ⟨t, ht, hτ_loc⟩, hf_τ⟩
  obtain ⟨hSurfVerts, hTrisNe, hTrisCard3, hEdgeMult2⟩ :=
    fc1t_normal_tris_verts_and_edge_mult_two K₀ σ₀ m e_fn tris
      hFC1 hm hσ₀ he_inj he_valid ht_active hTrisNodup hTris_iff
  have hLinkAll :=
    fc1t_normal_tris_midvert_link_subdiv K₀ σ₀ m e_fn tris
      hFC1.2.2.1 hσ₀ he_inj he_valid (fun t ht hex => (ht_active t ht hex).1)
      hTrisNodup hTris_iff
  refine ⟨hSurfVerts, ?_, ?_, ?_, ?_, ?_, hTrisNe, hTrisNodup, hTrisCard3, hEdgeMult2, hLinkAll⟩
  · intro τ hτ_K
    obtain ⟨t, ht, hτ_loc⟩ := (hMem_Ktets τ).mp hτ_K
    by_cases hex : ∃ j : Fin m, fc1tPairFinset (e_fn j) ⊆ zhTetFinset t
    · exact (((hs2 t).2 (hFC1.2.2.1 t ht) hex (ht_active t ht hex).1).1 τ hτ_loc).1
    · exact (((hs2 t).1 (fun j hj => hex ⟨j, hj⟩)).1 τ hτ_loc).1
  · rintro e he_card he_X0 ⟨τ, hτ_K, he_τ⟩
    obtain ⟨t, ht, hτ_loc⟩ := (hMem_Ktets τ).mp hτ_K
    obtain ⟨x, hx⟩ : e.Nonempty := Finset.card_pos.mp (by omega)
    have hne : (zhTetFinset τ ∩ X₀).Nonempty :=
      ⟨x, Finset.mem_inter.mpr ⟨he_τ hx, he_X0 hx⟩⟩
    have hex := hActive_of_inter hτ_loc hne
    have hAct := (hs2 t).2 (hFC1.2.2.1 t ht) hex (ht_active t ht hex).1
    obtain ⟨f, hf_norm, he_f⟩ := hAct.2.2.1 e he_card he_X0 ⟨τ, hτ_loc, he_τ⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, he_card, f, (hTris_iff f).mpr ⟨t, ht, hf_norm⟩, he_f⟩
  · intro τ hτ_K hne
    obtain ⟨t, ht, hτ_loc⟩ := (hMem_Ktets τ).mp hτ_K
    have hex := hActive_of_inter hτ_loc hne
    exact (((hs2 t).2 (hFC1.2.2.1 t ht) hex (ht_active t ht hex).1).1 τ hτ_loc).2.1
  · intro τ hτ_K hne
    obtain ⟨t, ht, hτ_loc⟩ := (hMem_Ktets τ).mp hτ_K
    have hex := hActive_of_inter hτ_loc hne
    exact (((hs2 t).2 (hFC1.2.2.1 t ht) hex (ht_active t ht hex).1).1 τ hτ_loc).2.2
  · intro f hf_tris
    obtain ⟨t, ht, hf_norm⟩ := (hTris_iff f).mp hf_tris
    have hex := hActive_of_norm hf_norm
    obtain ⟨⟨τ_neg, hτ_neg_loc, hf_neg, hsign_neg⟩, ⟨τ_pos, hτ_pos_loc, hf_pos, hsign_pos⟩⟩ :=
      ((hs2 t).2 (hFC1.2.2.1 t ht) hex (ht_active t ht hex).1).2.2.2 f hf_norm
    exact ⟨⟨τ_neg, (hMem_Ktets τ_neg).mpr ⟨t, ht, hτ_neg_loc⟩, hf_neg, hsign_neg⟩,
           ⟨τ_pos, (hMem_Ktets τ_pos).mpr ⟨t, ht, hτ_pos_loc⟩, hf_pos, hsign_pos⟩⟩


theorem fc1t_two_regular_cycle_subdiv_closed_surf : ∀ (N₀ N₁ : ℕ)
      (C₀ : List (Finset (Fin N₀)))
      (lkEdges : List (Finset (Fin N₁)))
      (μ : Fin N₀ → Fin N₁)
      (sub : Finset (Fin N₀) → Option (Fin N₁)),
      let V₀ := Finset.univ.filter (fun u => ∃ s ∈ C₀, u ∈ s)
      let lkVerts := Finset.univ.filter (fun v => ∃ e ∈ lkEdges, v ∈ e)
      C₀.Nodup →
      (∀ s ∈ C₀, s.card = 2) →
      IsSimpleGraphConn V₀ C₀ →
      (∀ u ∈ V₀, (C₀.filter (fun s => decide (u ∈ s))).length = 2) →
      lkEdges.Nodup →
      Function.Injective μ →
      (∀ s ∈ C₀, ∀ w, sub s = some w → ∀ u ∈ V₀, w ≠ μ u) →
      (∀ s₁ ∈ C₀, ∀ s₂ ∈ C₀, ∀ w, sub s₁ = some w → sub s₂ = some w → s₁ = s₂) →
      (∀ e : Finset (Fin N₁),
        e ∈ lkEdges ↔
          ∃ s ∈ C₀,
            (sub s = none ∧ e = s.image μ) ∨
            (∃ w, sub s = some w ∧ ∃ u ∈ s, e = {μ u, w})) →
      IsSimpleGraphConn lkVerts lkEdges ∧
      ∀ v ∈ lkVerts, (lkEdges.filter (fun e => decide (v ∈ e))).length = 2 :=
by
  intro N₀ N₁ C₀ lkEdges μ sub V₀ lkVerts hC₀_nodup hC₀_card2 hC₀_conn hC₀_deg2
    hlk_nodup hμ_inj hsub_disj hsub_inj hlk_iff
  have hPairCancel : ∀ {a x y : Fin N₁},
      ({a, x} : Finset (Fin N₁)) = {a, y} → x = y := by
    intro a x y h
    have hx : x ∈ ({a, y} : Finset (Fin N₁)) := by
      rw [← h]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self x)
    rcases Finset.mem_insert.mp hx with hx_a | hx_y
    · rw [hx_a] at h ⊢
      have hy : y ∈ ({a, a} : Finset (Fin N₁)) := by
        rw [h]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
      rcases Finset.mem_insert.mp hy with hy_a | hy_a
      · exact hy_a.symm
      · exact (Finset.mem_singleton.mp hy_a).symm
    · exact Finset.mem_singleton.mp hx_y
  have hMemV₀ : ∀ {s : Finset (Fin N₀)} {u : Fin N₀}, s ∈ C₀ → u ∈ s → u ∈ V₀ := by
    intro s u hs hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, s, hs, hu⟩
  have hOtherEnd : ∀ {s : Finset (Fin N₀)} {u₀ : Fin N₀},
      s ∈ C₀ → u₀ ∈ s → ∃ d ∈ V₀, s = {u₀, d} := by
    intro s u₀ hs hu₀
    obtain ⟨c, d, _, hs_eq⟩ := Finset.card_eq_two.mp (hC₀_card2 s hs)
    have hc_s : c ∈ s := hs_eq ▸ Finset.mem_insert_self c {d}
    have hd_s : d ∈ s := hs_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d)
    have hu₀_cd : u₀ ∈ ({c, d} : Finset (Fin N₀)) := hs_eq ▸ hu₀
    rcases Finset.mem_insert.mp hu₀_cd with hu_c | hu_d
    · exact ⟨d, hMemV₀ hs hd_s, by rw [hs_eq, hu_c]⟩
    · have hu_d' : u₀ = d := Finset.mem_singleton.mp hu_d
      exact ⟨c, hMemV₀ hs hc_s, by rw [hs_eq, hu_d', Finset.pair_comm]⟩
  have hImagePair : ∀ (x y : Fin N₀),
      ({x, y} : Finset (Fin N₀)).image μ = {μ x, μ y} := by
    intro x y
    rw [Finset.image_insert, Finset.image_singleton]
  have hEdgeNone : ∀ {s : Finset (Fin N₀)}, s ∈ C₀ → sub s = none → s.image μ ∈ lkEdges := by
    intro s hs hnone
    exact (hlk_iff (s.image μ)).mpr ⟨s, hs, Or.inl ⟨hnone, rfl⟩⟩
  have hEdgeSome : ∀ {s : Finset (Fin N₀)} {w : Fin N₁} {u : Fin N₀},
      s ∈ C₀ → sub s = some w → u ∈ s → ({μ u, w} : Finset (Fin N₁)) ∈ lkEdges := by
    intro s w u hs hsome hu
    exact (hlk_iff {μ u, w}).mpr ⟨s, hs, Or.inr ⟨w, hsome, u, hu, rfl⟩⟩
  have hlkVerts_iff : ∀ v : Fin N₁,
      v ∈ lkVerts ↔ (∃ u ∈ V₀, v = μ u) ∨ (∃ s ∈ C₀, sub s = some v) := by
    intro v
    constructor
    · intro hv
      obtain ⟨e, he, hv_e⟩ := (Finset.mem_filter.mp hv).2
      obtain ⟨s, hs, hbranch⟩ := (hlk_iff e).mp he
      rcases hbranch with ⟨_, rfl⟩ | ⟨w, hsome, u, hu, rfl⟩
      · obtain ⟨u, hu, hμu⟩ := Finset.mem_image.mp hv_e
        exact Or.inl ⟨u, hMemV₀ hs hu, hμu.symm⟩
      · rcases Finset.mem_insert.mp hv_e with hv_u | hv_w
        · exact Or.inl ⟨u, hMemV₀ hs hu, hv_u⟩
        · have hv_w' : v = w := Finset.mem_singleton.mp hv_w
          exact Or.inr ⟨s, hs, by rwa [hv_w']⟩
    · rintro (⟨u, hu_V₀, rfl⟩ | ⟨s, hs, hsome⟩)
      · obtain ⟨s, hs, hu_s⟩ := (Finset.mem_filter.mp hu_V₀).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        cases hsub : sub s with
        | none =>
          exact ⟨s.image μ, hEdgeNone hs hsub, Finset.mem_image_of_mem μ hu_s⟩
        | some w =>
          exact ⟨{μ u, w}, hEdgeSome hs hsub hu_s, Finset.mem_insert_self _ _⟩
      · obtain ⟨c, d, _, hs_eq⟩ := Finset.card_eq_two.mp (hC₀_card2 s hs)
        have hc_s : c ∈ s := hs_eq ▸ Finset.mem_insert_self c {d}
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact ⟨{μ c, v}, hEdgeSome hs hsome hc_s,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩
  let Adj₀ : Fin N₀ → Fin N₀ → Prop := fun a b => ∃ s ∈ C₀, a ∈ s ∧ b ∈ s
  let Adj₁ : Fin N₁ → Fin N₁ → Prop := fun x y => ∃ e ∈ lkEdges, x ∈ e ∧ y ∈ e
  obtain ⟨hV₀_ne, hV₀_path⟩ := hC₀_conn
  have hSymm₁ : ∀ {x y : Fin N₁},
      Relation.ReflTransGen Adj₁ x y → Relation.ReflTransGen Adj₁ y x := by
    intro x y hp
    refine Relation.ReflTransGen.head_induction_on hp Relation.ReflTransGen.refl ?_
    exact @fun a c ⟨e, he, ha, hc⟩ _ ih => Relation.ReflTransGen.tail ih ⟨e, he, hc, ha⟩
  have hLiftStep : ∀ {a b : Fin N₀},
      Adj₀ a b → Relation.ReflTransGen Adj₁ (μ a) (μ b) := by
    rintro a b ⟨s, hs, ha, hb⟩
    cases hsub : sub s with
    | none =>
      exact Relation.ReflTransGen.single
        ⟨s.image μ, hEdgeNone hs hsub, Finset.mem_image_of_mem μ ha, Finset.mem_image_of_mem μ hb⟩
    | some w =>
      have h1 : Relation.ReflTransGen Adj₁ (μ a) w :=
        Relation.ReflTransGen.single ⟨{μ a, w}, hEdgeSome hs hsub ha,
          Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self w)⟩
      have h2 : Relation.ReflTransGen Adj₁ w (μ b) :=
        Relation.ReflTransGen.single ⟨{μ b, w}, hEdgeSome hs hsub hb,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self w), Finset.mem_insert_self _ _⟩
      exact h1.trans h2
  have hLiftPath : ∀ {a b : Fin N₀},
      Relation.ReflTransGen Adj₀ a b → Relation.ReflTransGen Adj₁ (μ a) (μ b) := by
    intro a b hp
    refine Relation.ReflTransGen.head_induction_on hp Relation.ReflTransGen.refl ?_
    exact @fun x z hstep _ ih => (hLiftStep hstep).trans ih
  have hAnchor : ∀ v ∈ lkVerts, ∃ u ∈ V₀, Relation.ReflTransGen Adj₁ v (μ u) := by
    intro v hv
    rcases (hlkVerts_iff v).mp hv with ⟨u, hu, rfl⟩ | ⟨s, hs, hsome⟩
    · exact ⟨u, hu, Relation.ReflTransGen.refl⟩
    · obtain ⟨c, d, _, hs_eq⟩ := Finset.card_eq_two.mp (hC₀_card2 s hs)
      have hc_s : c ∈ s := hs_eq ▸ Finset.mem_insert_self c {d}
      exact ⟨c, hMemV₀ hs hc_s, Relation.ReflTransGen.single
        ⟨{μ c, v}, hEdgeSome hs hsome hc_s,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self v), Finset.mem_insert_self _ _⟩⟩
  have hConn : IsSimpleGraphConn lkVerts lkEdges := by
    refine ⟨?_, ?_⟩
    · obtain ⟨u₀, hu₀⟩ := hV₀_ne
      exact ⟨μ u₀, (hlkVerts_iff (μ u₀)).mpr (Or.inl ⟨u₀, hu₀, rfl⟩)⟩
    · intro v₁ hv₁ v₂ hv₂
      obtain ⟨u₁, hu₁, hp₁⟩ := hAnchor v₁ hv₁
      obtain ⟨u₂, hu₂, hp₂⟩ := hAnchor v₂ hv₂
      exact hp₁.trans ((hLiftPath (hV₀_path u₁ hu₁ u₂ hu₂)).trans (hSymm₁ hp₂))
  let S_inc : Fin N₀ → Finset (Finset (Fin N₀)) :=
    fun u₀ => (C₀.filter (fun s => decide (u₀ ∈ s))).toFinset
  let E_inc : Fin N₁ → Finset (Finset (Fin N₁)) :=
    fun v => (lkEdges.filter (fun e => decide (v ∈ e))).toFinset
  have hS_mem : ∀ (u₀ : Fin N₀) (s : Finset (Fin N₀)),
      s ∈ S_inc u₀ ↔ s ∈ C₀ ∧ u₀ ∈ s := by
    intro u₀ s
    simp only [S_inc, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  have hE_mem : ∀ (v : Fin N₁) (e : Finset (Fin N₁)),
      e ∈ E_inc v ↔ e ∈ lkEdges ∧ v ∈ e := by
    intro v e
    simp only [E_inc, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  have hS_card : ∀ u₀ ∈ V₀, (S_inc u₀).card = 2 := by
    intro u₀ hu₀
    dsimp only [S_inc]
    rw [List.toFinset_card_of_nodup (hC₀_nodup.filter _)]
    exact hC₀_deg2 u₀ hu₀
  have hE_len : ∀ v : Fin N₁,
      (lkEdges.filter (fun e => decide (v ∈ e))).length = (E_inc v).card := by
    intro v
    dsimp only [E_inc]
    exact (List.toFinset_card_of_nodup (hlk_nodup.filter _)).symm
  have hDegMu : ∀ u₀ ∈ V₀, (E_inc (μ u₀)).card = 2 := by
    intro u₀ hu₀
    let φ : Finset (Fin N₀) → Finset (Fin N₁) := fun s =>
      match sub s with
      | none => s.image μ
      | some w => {μ u₀, w}
    have hbij : (S_inc u₀).card = (E_inc (μ u₀)).card := by
      refine Finset.card_bij (fun s _ => φ s) ?_ ?_ ?_
      · intro s hs_inc
        obtain ⟨hs, hu₀_s⟩ := (hS_mem u₀ s).mp hs_inc
        rw [hE_mem]
        dsimp only [φ]
        cases hsub : sub s with
        | none =>
          exact ⟨hEdgeNone hs hsub, Finset.mem_image_of_mem μ hu₀_s⟩
        | some w =>
          exact ⟨hEdgeSome hs hsub hu₀_s, Finset.mem_insert_self _ _⟩
      · intro s₁ hs₁_inc s₂ hs₂_inc
        obtain ⟨hs₁, hu₀_s₁⟩ := (hS_mem u₀ s₁).mp hs₁_inc
        obtain ⟨hs₂, hu₀_s₂⟩ := (hS_mem u₀ s₂).mp hs₂_inc
        dsimp only [φ]
        cases hsub₁ : sub s₁ <;> cases hsub₂ : sub s₂ <;> dsimp only <;> intro hEq
        · exact Finset.image_injective hμ_inj hEq
        · exfalso
          obtain ⟨d₁, hd₁_V₀, hs₁_eq⟩ := hOtherEnd hs₁ hu₀_s₁
          rw [hs₁_eq, hImagePair] at hEq
          have hw₂ : μ d₁ = _ := hPairCancel hEq
          exact hsub_disj s₂ hs₂ _ hsub₂ d₁ hd₁_V₀ hw₂.symm
        · exfalso
          obtain ⟨d₂, hd₂_V₀, hs₂_eq⟩ := hOtherEnd hs₂ hu₀_s₂
          rw [hs₂_eq, hImagePair] at hEq
          have hw₁ : _ = μ d₂ := hPairCancel hEq
          exact hsub_disj s₁ hs₁ _ hsub₁ d₂ hd₂_V₀ hw₁
        · have hw₁₂ := hPairCancel hEq
          exact hsub_inj s₁ hs₁ s₂ hs₂ _ hsub₁ (by rwa [hw₁₂])
      · intro e he_inc
        obtain ⟨he, hμu₀_e⟩ := (hE_mem (μ u₀) e).mp he_inc
        obtain ⟨s, hs, hbranch⟩ := (hlk_iff e).mp he
        rcases hbranch with ⟨hnone, rfl⟩ | ⟨w, hsome, u, hu_s, rfl⟩
        · obtain ⟨u, hu_s, hμu⟩ := Finset.mem_image.mp hμu₀_e
          have hu_eq : u = u₀ := hμ_inj hμu
          have hu₀_s : u₀ ∈ s := by rwa [← hu_eq]
          refine ⟨s, (hS_mem u₀ s).mpr ⟨hs, hu₀_s⟩, ?_⟩
          dsimp only [φ]
          rw [hnone]
        · rcases Finset.mem_insert.mp hμu₀_e with hμ_eq | hμ_w
          · have hu_eq : u₀ = u := hμ_inj hμ_eq
            have hu₀_s : u₀ ∈ s := by rwa [hu_eq]
            refine ⟨s, (hS_mem u₀ s).mpr ⟨hs, hu₀_s⟩, ?_⟩
            dsimp only [φ]
            rw [hsome, hu_eq]
          · exfalso
            have hμ_w' : μ u₀ = w := Finset.mem_singleton.mp hμ_w
            exact hsub_disj s hs w hsome u₀ hu₀ hμ_w'.symm
    rw [← hbij]
    exact hS_card u₀ hu₀
  have hDegSub : ∀ (s₀ : Finset (Fin N₀)) (w₀ : Fin N₁),
      s₀ ∈ C₀ → sub s₀ = some w₀ → (E_inc w₀).card = 2 := by
    intro s₀ w₀ hs₀ hsub₀
    obtain ⟨c, d, hcd, hs₀_eq⟩ := Finset.card_eq_two.mp (hC₀_card2 s₀ hs₀)
    have hc_s₀ : c ∈ s₀ := hs₀_eq ▸ Finset.mem_insert_self c {d}
    have hd_s₀ : d ∈ s₀ := hs₀_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d)
    have hE_eq : E_inc w₀ = {{μ c, w₀}, {μ d, w₀}} := by
      ext e
      rw [hE_mem, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨he, hw₀_e⟩
        obtain ⟨s, hs, hbranch⟩ := (hlk_iff e).mp he
        rcases hbranch with ⟨_, rfl⟩ | ⟨w, hsome, u, hu_s, rfl⟩
        · exfalso
          obtain ⟨u, hu_s, hμu⟩ := Finset.mem_image.mp hw₀_e
          exact hsub_disj s₀ hs₀ w₀ hsub₀ u (hMemV₀ hs hu_s) hμu.symm
        · rcases Finset.mem_insert.mp hw₀_e with hw₀_u | hw₀_w
          · exfalso
            exact hsub_disj s₀ hs₀ w₀ hsub₀ u (hMemV₀ hs hu_s) hw₀_u
          · have hw_eq : w₀ = w := Finset.mem_singleton.mp hw₀_w
            have hsome' : sub s = some w₀ := by rwa [hw_eq]
            have hs_eq : s = s₀ := hsub_inj s hs s₀ hs₀ w₀ hsome' hsub₀
            have hu_cd : u ∈ ({c, d} : Finset (Fin N₀)) := by rwa [← hs₀_eq, ← hs_eq]
            rw [← hw_eq]
            rcases Finset.mem_insert.mp hu_cd with hu_c | hu_d
            · rw [hu_c]
              exact Or.inl rfl
            · rw [Finset.mem_singleton.mp hu_d]
              exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨hEdgeSome hs₀ hsub₀ hc_s₀,
            Finset.mem_insert_of_mem (Finset.mem_singleton_self w₀)⟩
        · exact ⟨hEdgeSome hs₀ hsub₀ hd_s₀,
            Finset.mem_insert_of_mem (Finset.mem_singleton_self w₀)⟩
    have hne_pair : ({μ c, w₀} : Finset (Fin N₁)) ≠ {μ d, w₀} := by
      intro hEq
      rw [Finset.pair_comm (μ c) w₀, Finset.pair_comm (μ d) w₀] at hEq
      exact hcd (hμ_inj (hPairCancel hEq))
    rw [hE_eq]
    exact Finset.card_pair hne_pair
  refine ⟨hConn, ?_⟩
  intro v hv
  rw [hE_len v]
  rcases (hlkVerts_iff v).mp hv with ⟨u₀, hu₀, rfl⟩ | ⟨s₀, hs₀, hsub₀⟩
  · exact hDegMu u₀ hu₀
  · exact hDegSub s₀ v hs₀ hsub₀


theorem fc1_transverse_level_bisection_and_slice_state : FC1iMidBisectSpec →
    ∀ (W₁₁ K₀ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι_K₀ : (Fin K₀.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus_K₀ : Finset (Fin K₀.n))
      (θ₀ : Fin K₀.n → AddCircle (1 : ℝ))
      (W₀ : List (Fin K₀.n))
      (L : Fin (W₀.length + 1) → ℝ),
      IsFC1iManifoldShell W₁₁ t₀ K₀ ι_K₀ f_minus_K₀ →
      (∀ t ∈ K₀.tets, ∀ u ∈ zhTetFinset t, ∀ v ∈ zhTetFinset t,
        fc1iCircleClose (1 / 32) (θ₀ u) (θ₀ v)) →
      (∀ t ∈ K₀.tets,
        (∃ v ∈ zhTetFinset t, ∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ v ∈ f) →
        ∀ u ∈ zhTetFinset t, θ₀ u = 0) →
      (∀ t ∈ K₀.tets,
        ¬ Disjoint (ι_K₀ '' zhSimplexCarrier K₀.n (zhTetFinset t))
            (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (3 / 8)) →
        ∀ u ∈ zhTetFinset t, θ₀ u = 0) →
      3 ≤ W₀.length →
      (∀ k : Fin W₀.length,
        ∃ t ∈ K₀.tets,
          ({W₀[k.val]'k.isLt,
            W₀[(k.val + 1) % W₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
              Finset (Fin K₀.n)) ⊆ zhTetFinset t) →
      (∀ k : Fin W₀.length,
        QuotientAddGroup.mk (L k.castSucc) = θ₀ (W₀[k.val]'k.isLt)) →
      (∀ h0 : 0 < W₀.length,
        QuotientAddGroup.mk (L (Fin.last W₀.length)) = θ₀ (W₀[0]'h0)) →
      (∀ k : Fin W₀.length, |L k.succ - L k.castSucc| < 1 / 8) →
      L (Fin.last W₀.length) = L 0 + 1 →
      ∃ (K : ZHCombMan3)
        (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (f_minus_K : Finset (Fin K.n))
        (X₀ : Finset (Fin K.n))
        (σ_side : Fin K.n → ℤ)
        (W_loop : List (Fin K.n)),
        IsFC1SliceState W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop :=
by
  intro hBisect W₁₁ K₀ t₀ ι_K₀ f_minus_K₀ θ₀ W₀ L
    hShell_K0 hθ0_close hθ0_bdry hθ0_buf
    hLen_W0 hEdges_W0 hLift_W0 hLift_last hStep_L hWind_L
  obtain ⟨σ₀, m, e_fn, hCross, hOddW0⟩ :=
    fc1t_regular_value_and_crossing_data W₁₁ K₀ t₀ ι_K₀ θ₀ W₀ L
      hθ0_close hθ0_bdry hθ0_buf hLen_W0 hEdges_W0 hLift_W0 hLift_last hStep_L hWind_L
  let K : ZHCombMan3 := fc1tIterMan K₀ m e_fn
  let ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ) := fc1tIterIncl m ι_K₀ e_fn
  let f_minus_K : Finset (Fin K.n) := f_minus_K₀.image fc1tCast0
  let X₀ : Finset (Fin K.n) := fc1tSliceVerts K₀.n m
  let σ_side : Fin K.n → ℤ := fc1tSideSign m σ₀
  let W_loop : List (Fin K.n) := fc1tSubdivWalk W₀ e_fn
  obtain ⟨hShell_K, hClear, hZero_iff, hLen_Wloop, hEdges_Wloop, hCrossMod2⟩ :=
    fc1t_iter_bisect_shell_and_walk_parity hBisect W₁₁ K₀ t₀ ι_K₀ f_minus_K₀ σ₀ m e_fn W₀
      hShell_K0 hCross hLen_W0 hEdges_W0 hOddW0
  rcases hCross with ⟨hm_pos, hσ0_pm, he_inj, he_valid, ht_active⟩
  obtain ⟨hSurfVerts, hNoSub, hChord, hSignPM, hSignPure, hFlank,
      hTrisNe, hTrisNodup, hTrisCard3, hEdgeMult2, hLinkAll⟩ :=
    fc1t_tet_slice_classification_and_two_sided K₀ σ₀ m e_fn
      hShell_K0.1 hm_pos hσ0_pm he_inj he_valid
      (fun t ht hex => ⟨(ht_active t ht hex).1, (ht_active t ht hex).2.2⟩)
  have hClosedSurf : IsClosedCombSurf2 K.n (fc1SurfTris K X₀) := by
    refine ⟨hTrisNe, hTrisNodup, hTrisCard3, hEdgeMult2, ?_⟩
    intro v hv_surf
    have hv_X0 : v ∈ X₀ := by
      change v ∈ surf2Verts K.n (fc1SurfTris K X₀) at hv_surf
      rwa [hSurfVerts] at hv_surf
    have hv_ge : K₀.n ≤ v.val := (Finset.mem_filter.mp hv_X0).2
    have hv_lt : v.val < K₀.n + m := v.isLt
    let j : Fin m := ⟨v.val - K₀.n, Nat.sub_lt_left_of_lt_add hv_ge hv_lt⟩
    have hv_eq : v = fc1tMidVert K₀.n j := by
      ext
      dsimp [fc1tMidVert, j]
      omega
    rw [hv_eq]
    let a : Fin K₀.n := (e_fn j).1
    let b : Fin K₀.n := (e_fn j).2
    obtain ⟨hab_ne, _, t_ab, ht_ab, ha_tab, hb_tab⟩ := he_valid j
    have hsub_ab : fc1tPairFinset (e_fn j) ⊆ zhTetFinset t_ab := by
      intro x hx
      change x ∈ ({a, b} : Finset (Fin K₀.n)) at hx
      rcases Finset.mem_insert.mp hx with rfl | hx_b
      · exact ha_tab
      · rw [Finset.mem_singleton.mp hx_b]
        exact hb_tab
    have ha_no_bdry : ∀ f : Finset (Fin K₀.n), K₀.isBdryFace f → a ∉ f :=
      (ht_active t_ab ht_ab ⟨j, hsub_ab⟩).2.2 a ha_tab
    let lkTris_a : List (Finset (Fin K₀.n)) :=
      (K₀.tets.filter (fun t => decide (a ∈ zhTetFinset t))).map
        (fun t => zhTetFinset t \ {a})
    have hClosed_lkA : IsClosedCombSurf2 K₀.n lkTris_a :=
      ((hShell_K0.1.2.2.2.2.2.2 a).1 ha_no_bdry).1
    rcases hClosed_lkA with ⟨_, hlkA_nodup, hlkA_card3, _, hlkA_vert⟩
    have hb_vert : b ∈ surf2Verts K₀.n lkTris_a := by
      rw [surf2Verts, Finset.mem_filter]
      refine ⟨Finset.mem_univ b, zhTetFinset t_ab \ {a}, ?_, ?_⟩
      · exact List.mem_map.mpr
          ⟨t_ab, List.mem_filter.mpr ⟨ht_ab, decide_eq_true ha_tab⟩, rfl⟩
      · exact Finset.mem_sdiff.mpr ⟨hb_tab, fun h => hab_ne.symm (Finset.mem_singleton.mp h)⟩
    obtain ⟨hConn_lkAB, hDeg2_lkAB⟩ := hlkA_vert b hb_vert
    let C_ab : List (Finset (Fin K₀.n)) :=
      (K₀.tets.filter (fun t => decide (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t))).map
        (fun t => zhTetFinset t \ {a, b})
    have hEq_Cab :
        ((lkTris_a.filter (fun f => decide (b ∈ f))).map (fun f => f \ {b})) = C_ab := by
      dsimp [lkTris_a, C_ab]
      rw [List.filter_map, List.map_map, List.filter_filter]
      have hpred :
          (fun t =>
            ((fun f => decide (b ∈ f)) ∘ fun t => zhTetFinset t \ {a}) t &&
              decide (a ∈ zhTetFinset t)) =
          (fun t => decide (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t)) := by
        funext t
        simp only [Function.comp_apply]
        by_cases ha_m : a ∈ zhTetFinset t <;> by_cases hb_m : b ∈ zhTetFinset t
        · have hb_sd : b ∈ zhTetFinset t \ {a} :=
            Finset.mem_sdiff.mpr ⟨hb_m, fun h => hab_ne.symm (Finset.mem_singleton.mp h)⟩
          simp [ha_m, hb_m, hb_sd]
        · have hb_nsd : b ∉ zhTetFinset t \ {a} :=
            fun h => hb_m (Finset.mem_sdiff.mp h).1
          simp [ha_m, hb_m, hb_nsd]
        · simp [ha_m, hb_m]
        · simp [ha_m, hb_m]
      have hfn :
          ((fun f : Finset (Fin K₀.n) => f \ {b}) ∘ fun t => zhTetFinset t \ {a}) =
          (fun t => zhTetFinset t \ {a, b}) := by
        funext t
        ext x
        simp only [Function.comp_apply, Finset.mem_sdiff, Finset.mem_singleton,
          Finset.mem_insert, not_or]
        exact and_assoc
      rw [hpred, hfn]
    have hCab_nodup : C_ab.Nodup := by
      rw [← hEq_Cab]
      refine List.Nodup.map_on ?_ (hlkA_nodup.filter _)
      intro f₁ hf₁ f₂ hf₂ hEq
      have hb₁ : b ∈ f₁ := of_decide_eq_true (List.mem_filter.mp hf₁).2
      have hb₂ : b ∈ f₂ := of_decide_eq_true (List.mem_filter.mp hf₂).2
      ext x
      by_cases hxb : x = b
      · subst hxb
        exact iff_of_true hb₁ hb₂
      · constructor
        · intro hx₁
          have hx_sd : x ∈ f₁ \ {b} :=
            Finset.mem_sdiff.mpr ⟨hx₁, fun h => hxb (Finset.mem_singleton.mp h)⟩
          rw [hEq] at hx_sd
          exact (Finset.mem_sdiff.mp hx_sd).1
        · intro hx₂
          have hx_sd : x ∈ f₂ \ {b} :=
            Finset.mem_sdiff.mpr ⟨hx₂, fun h => hxb (Finset.mem_singleton.mp h)⟩
          rw [← hEq] at hx_sd
          exact (Finset.mem_sdiff.mp hx_sd).1
    have hCab_card2 : ∀ s ∈ C_ab, s.card = 2 := by
      rw [← hEq_Cab]
      intro s hs
      rcases List.mem_map.mp hs with ⟨f, hf_flt, rfl⟩
      obtain ⟨hf_mem, hb_dec⟩ := List.mem_filter.mp hf_flt
      have hb_f : b ∈ f := of_decide_eq_true hb_dec
      have hf_c3 : f.card = 3 := hlkA_card3 f hf_mem
      rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hb_f, hf_c3]
    rw [hEq_Cab] at hConn_lkAB hDeg2_lkAB
    obtain ⟨hlk_nodup, μ, sub, hμ_inj, hsub_disj, hsub_inj, hlk_iff⟩ := hLinkAll j
    exact fc1t_two_regular_cycle_subdiv_closed_surf K₀.n K.n C_ab
      (((fc1SurfTris K X₀).filter (fun f => decide (fc1tMidVert K₀.n j ∈ f))).map
        (fun f => f \ {fc1tMidVert K₀.n j}))
      μ sub hCab_nodup hCab_card2 hConn_lkAB hDeg2_lkAB
      hlk_nodup hμ_inj hsub_disj hsub_inj hlk_iff
  rcases hShell_K with ⟨hFC1_K, hPre_K, hInj_K, hImg_K, hBdry_K,
    hf_minus_bdry, hf_minus_sub, hf_minus_img, hAm_K⟩
  exact ⟨K, ι_K, f_minus_K, X₀, σ_side, W_loop,
    hFC1_K, hPre_K, hInj_K, hImg_K, hBdry_K,
    hf_minus_bdry, hf_minus_sub, hf_minus_img, hAm_K,
    hClosedSurf, hSurfVerts, hNoSub, hChord, hClear,
    hZero_iff, hSignPM, hSignPure, hFlank,
    hLen_Wloop, hEdges_Wloop, hCrossMod2⟩


theorem fc1_refine_and_extract_initial_slice : ∀ (W₁₁ M₀ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₀ : (Fin M₀.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus₀ : Finset (Fin M₀.n))
      (Φ₁₁ : (Fin W₁₁.n → ℝ) → Torus3)
      (Φ₁₁_inv : Torus3 → (Fin W₁₁.n → ℝ))
      (φ₀ : (Fin W₁₁.n → ℝ) → Torus3)
      (H₀ : ℝ × (Fin W₁₁.n → ℝ) → Torus3),
      IsZHOrientablePLMan3 W₁₁ →
      W₁₁.bdryCarrier = ∅ →
      IsPreconnected W₁₁.carrier →
      t₀ ∈ W₁₁.tets →
      IsFC1CombMan3 M₀ →
      IsPreconnected M₀.carrier →
      Set.InjOn ι₀ M₀.carrier →
      ι₀ '' M₀.carrier = W₁₁.carrier \ (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4)) →
      ι₀ '' M₀.bdryCarrier = zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet (1 / 4) →
      M₀.isBdryFace f_minus₀ →
      zhSimplexCarrier M₀.n f_minus₀ ⊆ M₀.bdryCarrier →
      ι₀ '' zhSimplexCarrier M₀.n f_minus₀ =
        zhStdTetEmbed W₁₁.n t₀ '' convexHull ℝ
          {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2} →
      (∃ A_m : R3 →ᵃ[ℝ] (Fin M₀.n → ℝ),
        ∀ u ∈ convexHull ℝ {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2},
          A_m u ∈ zhSimplexCarrier M₀.n f_minus₀ ∧
          ι₀ (A_m u) = zhStdTetEmbed W₁₁.n t₀ u) →
      ContinuousOn Φ₁₁ W₁₁.carrier →
      Continuous Φ₁₁_inv →
      Set.MapsTo Φ₁₁_inv Set.univ W₁₁.carrier →
      (∀ w ∈ W₁₁.carrier, Φ₁₁_inv (Φ₁₁ w) = w) →
      (∀ p : Torus3, Φ₁₁ (Φ₁₁_inv p) = p) →
      Φ₁₁ (zhTetBaryComb W₁₁.n t₀ (fun _ => 1 / 4)) = 0 →
      ContinuousOn φ₀ W₁₁.carrier →
      ContinuousOn H₀ (Set.Icc (0 : ℝ) 1 ×ˢ W₁₁.carrier) →
      (∀ w ∈ W₁₁.carrier, H₀ (0, w) = Φ₁₁ w ∧ H₀ (1, w) = φ₀ w) →
      (∀ u ∈ wtClosedHomTet (1 / 2), φ₀ (zhStdTetEmbed W₁₁.n t₀ u) = 0) →
      ∃ (K : ZHCombMan3)
        (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (f_minus_K : Finset (Fin K.n))
        (X₀ : Finset (Fin K.n))
        (σ_side : Fin K.n → ℤ)
        (W_loop : List (Fin K.n)),
        IsFC1SliceState W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop :=
by
  classical
  intro W₁₁ M₀ t₀ ι₀ f_minus₀ Φ₁₁ Φ₁₁_inv φ₀ H₀
    hMan_W11 _hBdry_W11 _hPre_W11 ht0
    hFC1_M0 hPre_M0 hInj_ι0 hImg_M0 hBdry_M0
    hf_minus0_bdry hf_minus0_sub hf_minus0_img hAm0
    hCont_Φ11 hCont_Φ11inv hMaps_Φ11inv hLeft_Φ11 hRight_Φ11 _hΦ11_bary
    hCont_φ0 hCont_H0 hH0_ends hφ0_zero
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hShell0 : IsFC1iManifoldShell W₁₁ t₀ M₀ ι₀ f_minus₀ :=
    ⟨hFC1_M0, hPre_M0, hInj_ι0, hImg_M0, hBdry_M0,
     hf_minus0_bdry, hf_minus0_sub, hf_minus0_img, hAm0⟩
  have hW11_eq_univ : W₁₁.carrier = Φ₁₁_inv '' Set.univ := by
    ext w
    constructor
    · intro hw
      exact ⟨Φ₁₁ w, Set.mem_univ _, hLeft_Φ11 w hw⟩
    · rintro ⟨p, hp, rfl⟩
      exact hMaps_Φ11inv hp
  have hComp_W11 : IsCompact W₁₁.carrier := by
    rw [hW11_eq_univ]
    exact isCompact_univ.image hCont_Φ11inv
  let q1 : ℝ → AddCircle (1 : ℝ) := QuotientAddGroup.mk
  have hc1 : IsCoveringMap q1 := AddCircle.isCoveringMap_coe (1 : ℝ)
  let U_32 : Set (AddCircle (1 : ℝ)) := q1 '' Set.Ioo (-(1 / 32 : ℝ)) (1 / 32)
  have hOpen_U32 : IsOpen U_32 := hc1.isOpenMap _ isOpen_Ioo
  have h0_mem_U32 : (0 : AddCircle (1 : ℝ)) ∈ U_32 :=
    ⟨0, ⟨by norm_num, by norm_num⟩, QuotientAddGroup.mk_zero _⟩
  have : CompactSpace ↥W₁₁.carrier := isCompact_iff_compactSpace.mp hComp_W11
  let φ₀_sub : ↥W₁₁.carrier → AddCircle (1 : ℝ) := fun x => (φ₀ x.1).1
  have hCont_φ0_sub : Continuous φ₀_sub := continuous_fst.comp hCont_φ0.domRestrict
  let f_sub : ↥W₁₁.carrier × ↥W₁₁.carrier → AddCircle (1 : ℝ) :=
    fun p => φ₀_sub p.1 - φ₀_sub p.2
  have hCont_fsub : Continuous f_sub :=
    (hCont_φ0_sub.comp continuous_fst).sub (hCont_φ0_sub.comp continuous_snd)
  let K_bad : Set (↥W₁₁.carrier × ↥W₁₁.carrier) := f_sub ⁻¹' U_32ᶜ
  have hComp_Kbad : IsCompact K_bad :=
    (hOpen_U32.isClosed_compl.preimage hCont_fsub).isCompact
  have hExists_δ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 64 ∧
      ∀ w₁ ∈ W₁₁.carrier, ∀ w₂ ∈ W₁₁.carrier,
        ‖w₁ - w₂‖ < δ → fc1iCircleClose (1 / 32) (φ₀ w₁).1 (φ₀ w₂).1 := by
    by_cases hne : K_bad.Nonempty
    · have hCont_norm : ContinuousOn
          (fun p : ↥W₁₁.carrier × ↥W₁₁.carrier => ‖p.1.1 - p.2.1‖) K_bad :=
        ((continuous_subtype_val.comp continuous_fst).sub
          (continuous_subtype_val.comp continuous_snd)).norm.continuousOn
      obtain ⟨p_min, hp_min_mem, hp_min⟩ := hComp_Kbad.exists_isMinOn hne hCont_norm
      have hp_min' : ∀ p ∈ K_bad, ‖p_min.1.1 - p_min.2.1‖ ≤ ‖p.1.1 - p.2.1‖ :=
        isMinOn_iff.mp hp_min
      have hp_ne : p_min.1.1 ≠ p_min.2.1 := by
        intro hEq
        have hSubEq : p_min.1 = p_min.2 := Subtype.ext hEq
        have hZero : f_sub p_min = 0 := by
          dsimp [f_sub]
          rw [hSubEq, sub_self]
        have hnot : f_sub p_min ∉ U_32 := hp_min_mem
        exact hnot (hZero.symm ▸ h0_mem_U32)
      have hPos_min : 0 < ‖p_min.1.1 - p_min.2.1‖ := norm_sub_pos_iff.mpr hp_ne
      refine ⟨min (‖p_min.1.1 - p_min.2.1‖ / 2) (1 / 64),
        lt_min (by linarith) (by norm_num), min_le_right _ _, ?_⟩
      intro w₁ hw₁ w₂ hw₂ hlt
      have hlt_min : ‖w₁ - w₂‖ < ‖p_min.1.1 - p_min.2.1‖ :=
        lt_of_lt_of_le hlt (le_trans (min_le_left _ _) (by linarith))
      have hmem_U32 : (φ₀ w₁).1 - (φ₀ w₂).1 ∈ U_32 := by
        by_contra hnot
        have hbad : ((⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩) : ↥W₁₁.carrier × ↥W₁₁.carrier) ∈ K_bad := hnot
        have hle := hp_min' (⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩) hbad
        dsimp at hle
        linarith
      rcases hmem_U32 with ⟨d, hd, hEq⟩
      exact ⟨d, abs_lt.mpr hd, hEq.symm⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨1 / 64, by norm_num, le_rfl, ?_⟩
      intro w₁ hw₁ w₂ hw₂ _
      have hmem_U32 : (φ₀ w₁).1 - (φ₀ w₂).1 ∈ U_32 := by
        by_contra hnot
        have hbad : ((⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩) : ↥W₁₁.carrier × ↥W₁₁.carrier) ∈ K_bad := hnot
        rw [hne] at hbad
        exact hbad
      rcases hmem_U32 with ⟨d, hd, hEq⟩
      exact ⟨d, abs_lt.mpr hd, hEq.symm⟩
  obtain ⟨δ, hδ_pos, hδ_le, hδ_close⟩ := hExists_δ
  have hBisect : FC1iMidBisectSpec := fc1_interior_edge_mid_bisect_invariants
  obtain ⟨K₀, ι_K₀, f_minus_K₀, hShell_K0, hBdry11_32, hMesh_K0, hBuf7_16⟩ :=
    fc1_two_stage_mesh_and_bdry_isolation hBisect W₁₁ M₀ t₀ ι₀ f_minus₀ δ
      hMan_W11 ht0 hShell0 hδ_pos hδ_le
  have hHomTet_mono : ∀ {α₁ α₂ : ℝ}, 0 ≤ α₁ → α₁ ≤ α₂ → 0 < α₂ →
      wtClosedHomTet α₁ ⊆ wtClosedHomTet α₂ := by
    intro α₁ α₂ hα₁ hle hα₂ u hu
    rcases hu with ⟨v, hv, rfl⟩
    let c₁ : ℝ := (α₂ - α₁) / α₂
    let c₂ : ℝ := α₁ / α₂
    have hc₁ : 0 ≤ c₁ := div_nonneg (by linarith) (le_of_lt hα₂)
    have hc₂ : 0 ≤ c₂ := div_nonneg hα₁ (le_of_lt hα₂)
    let v' : R3 := c₁ • wtBary3 + c₂ • v
    have hb0 : wtBary3 0 = 1 / 4 := rfl
    have hb1 : wtBary3 1 = 1 / 4 := rfl
    have hb2 : wtBary3 2 = 1 / 4 := rfl
    have hv' : v' ∈ stdTetSet3 := by
      rcases hv with ⟨hv0, hv1, hv2, hvsum⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [v', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb0]
        nlinarith
      · simp only [v', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb1]
        nlinarith
      · simp only [v', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb2]
        nlinarith
      · simp only [v', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb0, hb1, hb2]
        have hc_sum : c₁ + c₂ = 1 := by
          dsimp [c₁, c₂]
          have hne : α₂ ≠ 0 := ne_of_gt hα₂
          field_simp [hne]
          ring
        have hmul : c₂ * (v 0 + v 1 + v 2) ≤ c₂ * 1 :=
          mul_le_mul_of_nonneg_left hvsum hc₂
        linarith
    refine ⟨v', hv', ?_⟩
    ext i
    simp only [v', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    dsimp [c₁, c₂]
    have hne : α₂ ≠ 0 := ne_of_gt hα₂
    field_simp [hne]
    ring
  have hSub_1132_12 : wtClosedHomTet (11 / 32) ⊆ wtClosedHomTet (1 / 2) :=
    hHomTet_mono (by norm_num) (by norm_num) (by norm_num)
  have hSub_38_716 : wtClosedHomTet (3 / 8) ⊆ wtClosedHomTet (7 / 16) :=
    hHomTet_mono (by norm_num) (by norm_num) (by norm_num)
  have hImg_K0_sub_W11 : ∀ w ∈ K₀.carrier, ι_K₀ w ∈ W₁₁.carrier := by
    intro w hw
    have himg : ι_K₀ w ∈ ι_K₀ '' K₀.carrier := Set.mem_image_of_mem ι_K₀ hw
    rw [hShell_K0.2.2.2.1] at himg
    exact himg.1
  have hZero_on_12 : ∀ p ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (1 / 2),
      (φ₀ p).1 = 0 := by
    rintro p ⟨u, hu, rfl⟩
    rw [hφ0_zero u hu]
    rfl
  have hVar_K0 : ∀ t ∈ K₀.tets,
      ∀ w₁ ∈ zhSimplexCarrier K₀.n (zhTetFinset t),
      ∀ w₂ ∈ zhSimplexCarrier K₀.n (zhTetFinset t),
        fc1iCircleClose (1 / 32) (φ₀ (ι_K₀ w₁)).1 (φ₀ (ι_K₀ w₂)).1 := by
    intro t ht w₁ hw₁ w₂ hw₂
    by_cases hTouch : ∃ v ∈ zhTetFinset t, ∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ v ∈ f
    · have hsub12 : ι_K₀ '' zhSimplexCarrier K₀.n (zhTetFinset t) ⊆
          zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (1 / 2) :=
        (hBdry11_32 t ht hTouch).trans (Set.image_mono hSub_1132_12)
      have hz1 : (φ₀ (ι_K₀ w₁)).1 = 0 := hZero_on_12 _ (hsub12 (Set.mem_image_of_mem _ hw₁))
      have hz2 : (φ₀ (ι_K₀ w₂)).1 = 0 := hZero_on_12 _ (hsub12 (Set.mem_image_of_mem _ hw₂))
      refine ⟨0, by norm_num, ?_⟩
      rw [hz1, hz2, sub_self, QuotientAddGroup.mk_zero]
    · have hNoTouch : ∀ v ∈ zhTetFinset t, ∀ f : Finset (Fin K₀.n), K₀.isBdryFace f → v ∉ f := by
        intro v hv f hf hvf
        exact hTouch ⟨v, hv, f, hf, hvf⟩
      have hlt : ‖ι_K₀ w₁ - ι_K₀ w₂‖ < δ := hMesh_K0 t ht hNoTouch w₁ hw₁ w₂ hw₂
      exact hδ_close (ι_K₀ w₁) (hImg_K0_sub_W11 w₁ ⟨t, ht, hw₁⟩)
        (ι_K₀ w₂) (hImg_K0_sub_W11 w₂ ⟨t, ht, hw₂⟩) hlt
  obtain ⟨W₀, L, hLen_W0, hEdges_W0, hLift_W0, hLift_last, hStep_L, hWind_L⟩ :=
    fc1_winding_edge_walk_extraction W₁₁ K₀ t₀ ι_K₀ f_minus_K₀ Φ₁₁ Φ₁₁_inv φ₀ H₀
      hMan_W11 ht0 hShell_K0
      hCont_Φ11 hCont_Φ11inv hMaps_Φ11inv hLeft_Φ11 hRight_Φ11
      hCont_φ0 hCont_H0 hH0_ends hφ0_zero
      hVar_K0 hBuf7_16
  let θ₀ : Fin K₀.n → AddCircle (1 : ℝ) :=
    fun v => (φ₀ (ι_K₀ (Pi.single v 1))).1
  have hVert_mem : ∀ {t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n} {u : Fin K₀.n},
      u ∈ zhTetFinset t → Pi.single u (1 : ℝ) ∈ zhSimplexCarrier K₀.n (zhTetFinset t) := by
    intro t u hu
    refine ⟨?_, ?_, ?_⟩
    · intro i
      by_cases hiu : i = u
      · subst hiu; simp
      · simp [hiu]
    · rw [Finset.sum_eq_single u]
      · simp
      · intro b _ hbu
        exact Pi.single_eq_of_ne hbu 1
      · intro hu_univ
        exact absurd (Finset.mem_univ u) hu_univ
    · intro i hi
      have hne : i ≠ u := fun hEq => hi (hEq ▸ hu)
      exact Pi.single_eq_of_ne hne 1
  have hθ0_close : ∀ t ∈ K₀.tets, ∀ u ∈ zhTetFinset t, ∀ v ∈ zhTetFinset t,
      fc1iCircleClose (1 / 32) (θ₀ u) (θ₀ v) := by
    intro t ht u hu v hv
    exact hVar_K0 t ht (Pi.single u 1) (hVert_mem hu) (Pi.single v 1) (hVert_mem hv)
  have hθ0_bdry : ∀ t ∈ K₀.tets,
      (∃ v ∈ zhTetFinset t, ∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ v ∈ f) →
      ∀ u ∈ zhTetFinset t, θ₀ u = 0 := by
    intro t ht hTouch u hu
    have hsub12 : ι_K₀ '' zhSimplexCarrier K₀.n (zhTetFinset t) ⊆
        zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (1 / 2) :=
      (hBdry11_32 t ht hTouch).trans (Set.image_mono hSub_1132_12)
    exact hZero_on_12 _ (hsub12 (Set.mem_image_of_mem _ (hVert_mem hu)))
  have hθ0_buf : ∀ t ∈ K₀.tets,
      ¬ Disjoint (ι_K₀ '' zhSimplexCarrier K₀.n (zhTetFinset t))
          (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (3 / 8)) →
      ∀ u ∈ zhTetFinset t, θ₀ u = 0 := by
    intro t ht hNotDisj38 u hu
    have hNotDisj716 : ¬ Disjoint (ι_K₀ '' zhSimplexCarrier K₀.n (zhTetFinset t))
        (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (7 / 16)) := by
      intro hDisj716
      exact hNotDisj38 (hDisj716.mono_right (Set.image_mono hSub_38_716))
    exact hZero_on_12 _ (hBuf7_16 t ht hNotDisj716 (Set.mem_image_of_mem _ (hVert_mem hu)))
  exact fc1_transverse_level_bisection_and_slice_state hBisect W₁₁ K₀ t₀ ι_K₀ f_minus_K₀
    θ₀ W₀ L hShell_K0 hθ0_close hθ0_bdry hθ0_buf
    hLen_W0 hEdges_W0 hLift_W0 hLift_last hStep_L hWind_L


theorem fc1s_stage1_bdry_isolation_and_slice_invariance : FC1iMidBisectSpec →
    ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K : ZHCombMan3)
      (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus_K : Finset (Fin K.n))
      (X₀ : Finset (Fin K.n))
      (σ_side : Fin K.n → ℤ)
      (W_loop : List (Fin K.n)),
      IsZHOrientablePLMan3 W₁₁ →
      W₁₁.bdryCarrier = ∅ →
      t₀ ∈ W₁₁.tets →
      IsFC1SliceState W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop →
      HasFC1CompressibleComp W₁₁ K ι_K X₀ →
      ∃ (K₁ : ZHCombMan3)
        (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (f_minus₁ : Finset (Fin K₁.n))
        (X₀₁ : Finset (Fin K₁.n))
        (σ₁ : Fin K₁.n → ℤ)
        (W₁ : List (Fin K₁.n)),
        IsFC1SliceState W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ ∧
        HasFC1CompressibleComp W₁₁ K₁ ι₁ X₀₁ ∧
        fc1GenusSqSum K₁ X₀₁ = fc1GenusSqSum K X₀ ∧
        FC1SBdryStarIsolated W₁₁ t₀ K₁ ι₁ :=
by
  classical
  
  have hHomTet :
      ∀ (W₁₁ K : ZHCombMan3)
        (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
        (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (f_minus_K : Finset (Fin K.n)),
        IsZHOrientablePLMan3 W₁₁ →
        t₀ ∈ W₁₁.tets →
        IsFC1iManifoldShell W₁₁ t₀ K ι_K f_minus_K →
        (∀ u : Fin K.n, ∀ q ∈ zhTetFinset t₀, 0 ≤ (ι_K (Pi.single u 1)) q) ∧
        (∀ v : Fin K.n, (∃ f : Finset (Fin K.n), K.isBdryFace f ∧ v ∈ f) →
          ∀ q ∈ zhTetFinset t₀, 3 / 16 ≤ (ι_K (Pi.single v 1)) q) ∧
        (∀ t ∈ K.tets,
          (∀ z ∈ zhTetFinset t, ∀ q ∈ zhTetFinset t₀, 21 / 128 ≤ (ι_K (Pi.single z 1)) q) →
          ι_K '' zhSimplexCarrier K.n (zhTetFinset t) ⊆
            zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (11 / 32)) := by
    intro W₁₁ K t₀ ι_K f_minus_K hMan ht₀ hShell
    let q₀ : Fin W₁₁.n := t₀.1
    let q₁ : Fin W₁₁.n := t₀.2.1
    let q₂ : Fin W₁₁.n := t₀.2.2.1
    let q₃ : Fin W₁₁.n := t₀.2.2.2
    have hcard4 : (zhTetFinset t₀).card = 4 := hMan.2.2.1 t₀ ht₀
    have hcard3_le : ∀ a b c : Fin W₁₁.n, ({a, b, c} : Finset (Fin W₁₁.n)).card ≤ 3 := by
      intro a b c
      calc ({a, b, c} : Finset (Fin W₁₁.n)).card
          ≤ ({b, c} : Finset (Fin W₁₁.n)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({c} : Finset (Fin W₁₁.n)).card + 1 + 1 :=
            Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ = 3 := by simp
    have hq01 : q₀ ≠ q₁ := by
      intro h
      have hsub : zhTetFinset t₀ ⊆ {q₁, q₂, q₃} := by
        intro x hx; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        dsimp [q₀, q₁, q₂, q₃] at h ⊢
        rcases hx with rfl | rfl | rfl | rfl
        · exact Or.inl h
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      have := le_trans (Finset.card_le_card hsub) (hcard3_le q₁ q₂ q₃); omega
    have hq02 : q₀ ≠ q₂ := by
      intro h
      have hsub : zhTetFinset t₀ ⊆ {q₁, q₂, q₃} := by
        intro x hx; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        dsimp [q₀, q₁, q₂, q₃] at h ⊢
        rcases hx with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl h)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      have := le_trans (Finset.card_le_card hsub) (hcard3_le q₁ q₂ q₃); omega
    have hq03 : q₀ ≠ q₃ := by
      intro h
      have hsub : zhTetFinset t₀ ⊆ {q₁, q₂, q₃} := by
        intro x hx; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        dsimp [q₀, q₁, q₂, q₃] at h ⊢
        rcases hx with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr h)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      have := le_trans (Finset.card_le_card hsub) (hcard3_le q₁ q₂ q₃); omega
    have hq12 : q₁ ≠ q₂ := by
      intro h
      have hsub : zhTetFinset t₀ ⊆ {q₀, q₂, q₃} := by
        intro x hx; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        dsimp [q₀, q₁, q₂, q₃] at h ⊢
        rcases hx with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      have := le_trans (Finset.card_le_card hsub) (hcard3_le q₀ q₂ q₃); omega
    have hq13 : q₁ ≠ q₃ := by
      intro h
      have hsub : zhTetFinset t₀ ⊆ {q₀, q₂, q₃} := by
        intro x hx; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        dsimp [q₀, q₁, q₂, q₃] at h ⊢
        rcases hx with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      have := le_trans (Finset.card_le_card hsub) (hcard3_le q₀ q₂ q₃); omega
    have hq23 : q₂ ≠ q₃ := by
      intro h
      have hsub : zhTetFinset t₀ ⊆ {q₀, q₁, q₃} := by
        intro x hx; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        dsimp [q₀, q₁, q₂, q₃] at h ⊢
        rcases hx with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inr rfl)
      have := le_trans (Finset.card_le_card hsub) (hcard3_le q₀ q₁ q₃); omega
    have hEmbedEval : ∀ u : R3,
        zhStdTetEmbed W₁₁.n t₀ u q₀ = 1 - u 0 - u 1 - u 2 ∧
        zhStdTetEmbed W₁₁.n t₀ u q₁ = u 0 ∧
        zhStdTetEmbed W₁₁.n t₀ u q₂ = u 1 ∧
        zhStdTetEmbed W₁₁.n t₀ u q₃ = u 2 ∧
        (∀ i : Fin W₁₁.n, i ∉ zhTetFinset t₀ → zhStdTetEmbed W₁₁.n t₀ u i = 0) := by
      intro u
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [zhStdTetEmbed, zhTetBaryComb, q₀, q₁, q₂, q₃,
          Pi.single_eq_same, Pi.single_eq_of_ne hq01, Pi.single_eq_of_ne hq02, Pi.single_eq_of_ne hq03]
      · simp [zhStdTetEmbed, zhTetBaryComb, q₀, q₁, q₂, q₃,
          Pi.single_eq_same, Pi.single_eq_of_ne hq01.symm, Pi.single_eq_of_ne hq12, Pi.single_eq_of_ne hq13]
      · simp [zhStdTetEmbed, zhTetBaryComb, q₀, q₁, q₂, q₃,
          Pi.single_eq_same, Pi.single_eq_of_ne hq02.symm, Pi.single_eq_of_ne hq12.symm, Pi.single_eq_of_ne hq23]
      · simp [zhStdTetEmbed, zhTetBaryComb, q₀, q₁, q₂, q₃,
          Pi.single_eq_same, Pi.single_eq_of_ne hq03.symm, Pi.single_eq_of_ne hq13.symm, Pi.single_eq_of_ne hq23.symm]
      · intro i hi
        have hi0 : i ≠ q₀ := fun h => hi (by simp [zhTetFinset, q₀, h])
        have hi1 : i ≠ q₁ := fun h => hi (by simp [zhTetFinset, q₁, h])
        have hi2 : i ≠ q₂ := fun h => hi (by simp [zhTetFinset, q₂, h])
        have hi3 : i ≠ q₃ := fun h => hi (by simp [zhTetFinset, q₃, h])
        simp [zhStdTetEmbed, zhTetBaryComb, q₀, q₁, q₂, q₃,
          Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hi1, Pi.single_eq_of_ne hi2, Pi.single_eq_of_ne hi3]
    have hSingleSimp : ∀ (s : Finset (Fin K.n)) (v : Fin K.n),
        v ∈ s → Pi.single v (1 : ℝ) ∈ zhSimplexCarrier K.n s := by
      intro s v hvs
      refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
      · by_cases h : i = v <;> simp [h]
      · simp
      · refine Pi.single_eq_of_ne ?_ 1
        intro h; subst h; exact hi hvs
    have hImgInW11 : ∀ w ∈ K.carrier, ι_K w ∈ W₁₁.carrier := by
      intro w hw
      have hmem : ι_K w ∈ ι_K '' K.carrier := Set.mem_image_of_mem ι_K hw
      rw [hShell.2.2.2.1] at hmem
      exact hmem.1
    refine ⟨?_, ?_, ?_⟩
    · intro u q _
      obtain ⟨t, ht, hu_t⟩ := hShell.1.2.2.2.1 u
      obtain ⟨_, _, hnn, _, _⟩ := hImgInW11 (Pi.single u 1) ⟨t, ht, hSingleSimp (zhTetFinset t) u hu_t⟩
      exact hnn q
    · rintro v ⟨f, hf_bdry, hv_f⟩ q hq
      have hmem_bdry : ι_K (Pi.single v 1) ∈ ι_K '' K.bdryCarrier :=
        Set.mem_image_of_mem ι_K ⟨f, hf_bdry, hSingleSimp f v hv_f⟩
      rw [hShell.2.2.2.2.1] at hmem_bdry
      rcases hmem_bdry with ⟨u, ⟨⟨y, hy_tet, rfl⟩, _⟩, hu_eq⟩
      rcases hy_tet with ⟨hy0, hy1, hy2, hysum⟩
      set u_pt : R3 := (1 - 1 / 4 : ℝ) • wtBary3 + (1 / 4 : ℝ) • y
      have hu0 : u_pt 0 = 3 / 16 + (1 / 4 : ℝ) * y 0 := by
        dsimp [u_pt, wtBary3, BraidClosure.mkR3]; ring
      have hu1 : u_pt 1 = 3 / 16 + (1 / 4 : ℝ) * y 1 := by
        dsimp [u_pt, wtBary3, BraidClosure.mkR3]; ring
      have hu2 : u_pt 2 = 3 / 16 + (1 / 4 : ℝ) * y 2 := by
        dsimp [u_pt, wtBary3, BraidClosure.mkR3]; ring
      obtain ⟨he0, he1, he2, he3, _⟩ := hEmbedEval u_pt
      rw [← hu_eq]
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · change 3 / 16 ≤ zhStdTetEmbed W₁₁.n t₀ u_pt q₀; rw [he0]; linarith
      · change 3 / 16 ≤ zhStdTetEmbed W₁₁.n t₀ u_pt q₁; rw [he1]; linarith
      · change 3 / 16 ≤ zhStdTetEmbed W₁₁.n t₀ u_pt q₂; rw [he2]; linarith
      · change 3 / 16 ≤ zhStdTetEmbed W₁₁.n t₀ u_pt q₃; rw [he3]; linarith
    · rintro t ht hZ _ ⟨w, hw, rfl⟩
      set p : Fin W₁₁.n → ℝ := ι_K w
      have hw_decomp : w = ∑ z ∈ zhTetFinset t, w z • Pi.single z (1 : ℝ) := by
        ext i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hi : i ∈ zhTetFinset t
        · rw [Finset.sum_eq_single i]
          · simp
          · intro z _ hzi; simp [Pi.single_eq_of_ne hzi.symm]
          · intro hni; exact absurd hi hni
        · rw [Finset.sum_eq_zero]
          · exact hw.2.2 i hi
          · intro z hz
            have hne : i ≠ z := fun h => hi (h ▸ hz)
            simp [Pi.single_eq_of_ne hne]
      have hw_sum : ∑ z ∈ zhTetFinset t, w z = 1 := by
        rw [Finset.sum_subset (Finset.subset_univ _) (fun z _ hz => hw.2.2 z hz)]
        exact hw.2.1
      have hp_eq : p = ∑ z ∈ zhTetFinset t, w z • ι_K (Pi.single z 1) := by
        dsimp [p]
        conv_lhs => rw [hw_decomp]
        simp only [map_sum, map_smul]
      have hp_ge : ∀ q ∈ zhTetFinset t₀, 21 / 128 ≤ p q := by
        intro q hq
        rw [hp_eq]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        calc (21 / 128 : ℝ)
            = (∑ z ∈ zhTetFinset t, w z) * (21 / 128) := by rw [hw_sum, one_mul]
          _ = ∑ z ∈ zhTetFinset t, w z * (21 / 128) := Finset.sum_mul _ _ _
          _ ≤ ∑ z ∈ zhTetFinset t, w z * (ι_K (Pi.single z 1)) q :=
              Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hZ z hz q hq) (hw.1 z)
      obtain ⟨t', ht', _, hp_sum_univ, hp_supp⟩ := hImgInW11 w ⟨t, ht, hw⟩
      have hSub_t0 : zhTetFinset t₀ ⊆ zhTetFinset t' := by
        intro q hq
        by_contra hnq
        have h0 := hp_supp q hnq
        have hge := hp_ge q hq
        linarith
      have hcard_t' : (zhTetFinset t').card = 4 := hMan.2.2.1 t' ht'
      have hEq_tet : zhTetFinset t₀ = zhTetFinset t' :=
        Finset.eq_of_subset_of_card_le hSub_t0 (by omega)
      have hp_out : ∀ i : Fin W₁₁.n, i ∉ zhTetFinset t₀ → p i = 0 := by
        intro i hi; rw [hEq_tet] at hi; exact hp_supp i hi
      have hp_sum4 : p q₀ + p q₁ + p q₂ + p q₃ = 1 := by
        have hsum_t0 : ∑ i ∈ zhTetFinset t₀, p i = 1 := by
          rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hp_out i hi)]
          exact hp_sum_univ
        change ∑ i ∈ ({q₀, q₁, q₂, q₃} : Finset (Fin W₁₁.n)), p i = 1 at hsum_t0
        have hn0 : q₀ ∉ ({q₁, q₂, q₃} : Finset (Fin W₁₁.n)) := by simp [hq01, hq02, hq03]
        have hn1 : q₁ ∉ ({q₂, q₃} : Finset (Fin W₁₁.n)) := by simp [hq12, hq13]
        have hn2 : q₂ ∉ ({q₃} : Finset (Fin W₁₁.n)) := by simp [hq23]
        rw [Finset.sum_insert hn0, Finset.sum_insert hn1, Finset.sum_insert hn2,
            Finset.sum_singleton] at hsum_t0
        linarith
      have hp0_ge : 21 / 128 ≤ p q₀ := hp_ge q₀ (by simp [zhTetFinset, q₀])
      have hp1_ge : 21 / 128 ≤ p q₁ := hp_ge q₁ (by simp [zhTetFinset, q₁])
      have hp2_ge : 21 / 128 ≤ p q₂ := hp_ge q₂ (by simp [zhTetFinset, q₂])
      have hp3_ge : 21 / 128 ≤ p q₃ := hp_ge q₃ (by simp [zhTetFinset, q₃])
      let v_pt : R3 := BraidClosure.mkR3
        ((p q₁ - 21 / 128) / (11 / 32))
        ((p q₂ - 21 / 128) / (11 / 32))
        ((p q₃ - 21 / 128) / (11 / 32))
      have hv_tet : v_pt ∈ stdTetSet3 := by
        have hv0 : v_pt 0 = (p q₁ - 21 / 128) / (11 / 32) := rfl
        have hv1 : v_pt 1 = (p q₂ - 21 / 128) / (11 / 32) := rfl
        have hv2 : v_pt 2 = (p q₃ - 21 / 128) / (11 / 32) := rfl
        refine ⟨by rw [hv0]; linarith, by rw [hv1]; linarith, by rw [hv2]; linarith, ?_⟩
        rw [hv0, hv1, hv2]
        linarith
      let u_pt : R3 := (1 - 11 / 32 : ℝ) • wtBary3 + (11 / 32 : ℝ) • v_pt
      have hu_mem : u_pt ∈ wtClosedHomTet (11 / 32) := ⟨v_pt, hv_tet, rfl⟩
      refine ⟨u_pt, hu_mem, ?_⟩
      have hu0 : u_pt 0 = p q₁ := by
        dsimp [u_pt, wtBary3, v_pt, BraidClosure.mkR3]; ring
      have hu1 : u_pt 1 = p q₂ := by
        dsimp [u_pt, wtBary3, v_pt, BraidClosure.mkR3]; ring
      have hu2 : u_pt 2 = p q₃ := by
        dsimp [u_pt, wtBary3, v_pt, BraidClosure.mkR3]; ring
      obtain ⟨he0, he1, he2, he3, he_out⟩ := hEmbedEval u_pt
      ext i
      by_cases hi0 : i = q₀
      · rw [hi0, he0, hu0, hu1, hu2]; linarith
      · by_cases hi1 : i = q₁
        · rw [hi1, he1, hu0]
        · by_cases hi2 : i = q₂
          · rw [hi2, he2, hu1]
          · by_cases hi3 : i = q₃
            · rw [hi3, he3, hu2]
            · have hi_not : i ∉ zhTetFinset t₀ := by
                simp [zhTetFinset, q₀, q₁, q₂, q₃, hi0, hi1, hi2, hi3]
              rw [he_out i hi_not, hp_out i hi_not]
  
  have hWalkReroute :
      ∀ (K : ZHCombMan3) (X₀ : Finset (Fin K.n)) (σ_side : Fin K.n → ℤ)
        (W_loop : List (Fin K.n)) (v₀ u₀ : Fin K.n),
        v₀ ≠ u₀ →
        v₀ ∉ X₀ →
        u₀ ∉ X₀ →
        (∃ t ∈ K.tets, v₀ ∈ zhTetFinset t ∧ u₀ ∈ zhTetFinset t) →
        3 ≤ W_loop.length →
        (∀ k : Fin W_loop.length,
          let u := W_loop[k.val]'k.isLt
          let v := W_loop[(k.val + 1) % W_loop.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
          (∃ t ∈ K.tets, ({u, v} : Finset (Fin K.n)) ⊆ zhTetFinset t) ∧
          ¬ (u ∈ X₀ ∧ v ∈ X₀)) →
        fc1WalkCrossMod2 X₀ σ_side W_loop = 1 →
        let K' := fc1iMidBisect K v₀ u₀
        let X₀' := X₀.image Fin.castSucc
        let σ' := Fin.lastCases (1 : ℤ) σ_side
        ∃ W' : List (Fin (K.n + 1)),
          3 ≤ W'.length ∧
          (∀ k : Fin W'.length,
            let u := W'[k.val]'k.isLt
            let v := W'[(k.val + 1) % W'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
            (∃ t' ∈ K'.tets, ({u, v} : Finset (Fin K'.n)) ⊆ zhTetFinset t') ∧
            ¬ (u ∈ X₀' ∧ v ∈ X₀')) ∧
          fc1WalkCrossMod2 X₀' σ' W' = 1 := by
    intro K X₀ σ_side W_loop v₀ u₀ hv₀_ne hv₀_notX hu₀_notX hEdge hLen₀ hSteps₀ hCross₀
    let K' := fc1iMidBisect K v₀ u₀
    let tets' : List (Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)) := K'.tets
    let X₀' : Finset (Fin (K.n + 1)) := X₀.image Fin.castSucc
    let σ' : Fin (K.n + 1) → ℤ := Fin.lastCases (1 : ℤ) σ_side
    let a' : Fin (K.n + 1) := Fin.castSucc v₀
    let b' : Fin (K.n + 1) := Fin.castSucc u₀
    let m : Fin (K.n + 1) := Fin.last K.n
    let E_tgt : Finset (Fin (K.n + 1)) := {a', b'}
    have getElem_eq_of_eq : ∀ {α : Type} (xs : List α) {i j : ℕ}
        (hi : i < xs.length) (hj : j < xs.length), i = j → xs[i]'hi = xs[j]'hj := by
      intro α xs i j hi hj hij
      subst hij
      rfl
    have hMapTetFinset : ∀ {m₁ m₂ : ℕ} (g : Fin m₁ → Fin m₂)
        (t : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁),
        zhTetFinset (fc1iMapTet4 g t) = (zhTetFinset t).image g := by
      intro m₁ m₂ g t
      ext z
      simp only [zhTetFinset, fc1iMapTet4, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨t.1, Or.inl rfl, rfl⟩
        · exact ⟨t.2.1, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨t.2.2.1, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
        · exact ⟨t.2.2.2, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
      · rintro ⟨x, rfl | rfl | rfl | rfl, rfl⟩ <;> simp
    have hm_notX : m ∉ X₀' := by
      simp only [X₀', m, Finset.mem_image]
      rintro ⟨x, _, hx⟩
      exact Fin.castSucc_ne_last x hx
    have hEtgt_notX : ∀ z ∈ E_tgt, z ∉ X₀' := by
      intro z hz hx
      simp only [E_tgt, a', b', Finset.mem_insert, Finset.mem_singleton] at hz
      simp only [X₀', Finset.mem_image] at hx
      rcases hx with ⟨x, hxX, hxeq⟩
      rcases hz with rfl | rfl
      · exact hv₀_notX (Fin.castSucc_inj.mp hxeq ▸ hxX)
      · exact hu₀_notX (Fin.castSucc_inj.mp hxeq ▸ hxX)
    have hm_not_Etgt : m ∉ E_tgt := by
      simp only [E_tgt, a', b', m, Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · exact Fin.castSucc_ne_last v₀ h.symm
      · exact Fin.castSucc_ne_last u₀ h.symm
    have hMidEdges : ∀ z ∈ E_tgt,
        (∃ t' ∈ tets', ({z, m} : Finset (Fin (K.n + 1))) ⊆ zhTetFinset t') ∧
        (∃ t' ∈ tets', ({m, z} : Finset (Fin (K.n + 1))) ⊆ zhTetFinset t') := by
      obtain ⟨t_e, ht_e, hv₀_te, hu₀_te⟩ := hEdge
      have hSuff : ∀ z ∈ E_tgt,
          ∃ t' ∈ tets', ({z, m} : Finset (Fin (K.n + 1))) ⊆ zhTetFinset t' := by
        intro z hz
        simp only [E_tgt, a', b', Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · refine ⟨fc1iMapTet4 (fc1iRepVert u₀) t_e, ?_, ?_⟩
          · dsimp [tets', K', fc1iMidBisect]
            exact List.mem_flatMap.mpr ⟨t_e, ht_e, by simp [hv₀_te, hu₀_te]⟩
          · rw [hMapTetFinset]
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact Finset.mem_image.mpr ⟨v₀, hv₀_te, by simp [fc1iRepVert, hv₀_ne]⟩
            · exact Finset.mem_image.mpr ⟨u₀, hu₀_te, by simp [fc1iRepVert, m]⟩
        · refine ⟨fc1iMapTet4 (fc1iRepVert v₀) t_e, ?_, ?_⟩
          · dsimp [tets', K', fc1iMidBisect]
            exact List.mem_flatMap.mpr ⟨t_e, ht_e, by simp [hv₀_te, hu₀_te]⟩
          · rw [hMapTetFinset]
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact Finset.mem_image.mpr ⟨u₀, hu₀_te, by simp [fc1iRepVert, hv₀_ne.symm]⟩
            · exact Finset.mem_image.mpr ⟨v₀, hv₀_te, by simp [fc1iRepVert, m]⟩
      intro z hz
      obtain ⟨t', ht', hsub⟩ := hSuff z hz
      exact ⟨⟨t', ht', hsub⟩, ⟨t', ht', by rwa [Finset.pair_comm]⟩⟩
    have hLiftNonBad : ∀ u v : Fin K.n,
        (∃ t ∈ K.tets, ({u, v} : Finset (Fin K.n)) ⊆ zhTetFinset t) →
        ({Fin.castSucc u, Fin.castSucc v} : Finset (Fin (K.n + 1))) ≠ E_tgt →
        ∃ t' ∈ tets', ({Fin.castSucc u, Fin.castSucc v} : Finset (Fin (K.n + 1))) ⊆ zhTetFinset t' := by
      rintro u v ⟨t, ht, huv_t⟩ hne_tgt
      have hu_t : u ∈ zhTetFinset t := huv_t (Finset.mem_insert_self u {v})
      have hv_t : v ∈ zhTetFinset t := huv_t (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
      by_cases hvu_t : v₀ ∈ zhTetFinset t ∧ u₀ ∈ zhTetFinset t
      · by_cases h_no_u0 : u ≠ u₀ ∧ v ≠ u₀
        · refine ⟨fc1iMapTet4 (fc1iRepVert u₀) t, ?_, ?_⟩
          · dsimp [tets', K', fc1iMidBisect]
            exact List.mem_flatMap.mpr ⟨t, ht, by simp [hvu_t]⟩
          · rw [hMapTetFinset]
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact Finset.mem_image.mpr ⟨u, hu_t, by simp [fc1iRepVert, h_no_u0.1]⟩
            · exact Finset.mem_image.mpr ⟨v, hv_t, by simp [fc1iRepVert, h_no_u0.2]⟩
        · have h_has_u0 : u = u₀ ∨ v = u₀ := by tauto
          have h_no_v0 : u ≠ v₀ ∧ v ≠ v₀ := by
            refine ⟨fun hu_v0 => ?_, fun hv_v0 => ?_⟩
            · rcases h_has_u0 with hu_u0 | hv_u0
              · exact hv₀_ne (hu_v0.symm.trans hu_u0)
              · exact hne_tgt (by simp [E_tgt, a', b', hu_v0, hv_u0])
            · rcases h_has_u0 with hu_u0 | hv_u0
              · exact hne_tgt (by rw [Finset.pair_comm]; simp [E_tgt, a', b', hv_v0, hu_u0])
              · exact hv₀_ne (hv_v0.symm.trans hv_u0)
          refine ⟨fc1iMapTet4 (fc1iRepVert v₀) t, ?_, ?_⟩
          · dsimp [tets', K', fc1iMidBisect]
            exact List.mem_flatMap.mpr ⟨t, ht, by simp [hvu_t]⟩
          · rw [hMapTetFinset]
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact Finset.mem_image.mpr ⟨u, hu_t, by simp [fc1iRepVert, h_no_v0.1]⟩
            · exact Finset.mem_image.mpr ⟨v, hv_t, by simp [fc1iRepVert, h_no_v0.2]⟩
      · refine ⟨fc1iMapTet4 Fin.castSucc t, ?_, ?_⟩
        · dsimp [tets', K', fc1iMidBisect]
          exact List.mem_flatMap.mpr ⟨t, ht, by simp [hvu_t]⟩
        · rw [hMapTetFinset]
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact Finset.mem_image_of_mem _ hu_t
          · exact Finset.mem_image_of_mem _ hv_t
    let isBad : ∀ W : List (Fin (K.n + 1)), Fin W.length → Prop := fun W k =>
      ({W[k.val]'k.isLt,
        W[(k.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
          Finset (Fin (K.n + 1))) = E_tgt
    let badSet : ∀ W : List (Fin (K.n + 1)), Finset (Fin W.length) := fun W =>
      Finset.univ.filter (isBad W)
    let isCross : ∀ W : List (Fin (K.n + 1)), Fin W.length → Prop := fun W k =>
      let L := W.length
      W[k.val]'k.isLt ∈ X₀' ∧
        σ' (W[(k.val + L - 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) *
          σ' (W[(k.val + 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) = -1
    let crossSet : ∀ W : List (Fin (K.n + 1)), Finset (Fin W.length) := fun W =>
      Finset.univ.filter (isCross W)
    have hCrossEqCard : ∀ {n_w : ℕ} (X_w : Finset (Fin n_w)) (σ_w : Fin n_w → ℤ)
        (W : List (Fin n_w)),
        fc1WalkCrossMod2 X_w σ_w W =
          ((Finset.univ.filter (fun k : Fin W.length =>
            let L := W.length
            W[k.val]'k.isLt ∈ X_w ∧
              σ_w (W[(k.val + L - 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) *
                σ_w (W[(k.val + 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) = -1)).card :
            ZMod 2) := by
      intro n_w X_w σ_w W
      unfold fc1WalkCrossMod2
      refine congrArg Nat.cast ?_
      let fl := (List.finRange W.length).filter (fun k =>
        let L := W.length
        let prev := W[(k.val + L - 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        let cur  := W[k.val]'k.isLt
        let next := W[(k.val + 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        decide (cur ∈ X_w ∧ σ_w prev * σ_w next = -1))
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange W.length).filter _)]
      refine congrArg Finset.card ?_
      ext k
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ]
    have hMemImageInj : ∀ {α β : Type} [DecidableEq β] (f : α → β),
        Function.Injective f → ∀ (s : Finset α) (x : α), f x ∈ s.image f ↔ x ∈ s := by
      intro α β _ f hf s x
      simp only [Finset.mem_image]
      exact ⟨fun ⟨y, hy, hEq⟩ => hf hEq ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
    let ValidRelaxed : List (Fin (K.n + 1)) → Prop := fun W =>
      3 ≤ W.length ∧
      (∀ k : Fin W.length,
        let u := W[k.val]'k.isLt
        let v := W[(k.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        (isBad W k ∨ ∃ t' ∈ tets', ({u, v} : Finset (Fin (K.n + 1))) ⊆ zhTetFinset t') ∧
        ¬ (u ∈ X₀' ∧ v ∈ X₀')) ∧
      fc1WalkCrossMod2 X₀' σ' W = 1
    let W₀ : List (Fin (K.n + 1)) := W_loop.map Fin.castSucc
    have hW₀_len : W₀.length = W_loop.length := List.length_map _
    have hValid₀ : ValidRelaxed W₀ := by
      refine ⟨by rw [hW₀_len]; exact hLen₀, ?_, ?_⟩
      · intro k
        let k₀ : Fin W_loop.length := ⟨k.val, by omega⟩
        obtain ⟨hTet_k, hNotX_k⟩ := hSteps₀ k₀
        have hu_eq : W₀[k.val]'k.isLt = Fin.castSucc (W_loop[k₀.val]'k₀.isLt) := by
          simp [W₀, k₀]
        have hv_eq : W₀[(k.val + 1) % W₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
            Fin.castSucc (W_loop[(k₀.val + 1) % W_loop.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₀.isLt))) := by
          have hidx : (k.val + 1) % W₀.length = (k₀.val + 1) % W_loop.length :=
            congrArg ((k.val + 1) % ·) hW₀_len
          have hb2 : (k₀.val + 1) % W_loop.length < W₀.length := by
            have := Nat.mod_lt (k₀.val + 1) (Nat.zero_lt_of_lt k₀.isLt); omega
          rw [getElem_eq_of_eq W₀ _ hb2 hidx]
          simp [W₀]
        refine ⟨?_, ?_⟩
        · by_cases hb : isBad W₀ k
          · exact Or.inl hb
          · right
            have hne_tgt : ({Fin.castSucc (W_loop[k₀.val]'k₀.isLt),
                Fin.castSucc (W_loop[(k₀.val + 1) % W_loop.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₀.isLt)))} :
                  Finset (Fin (K.n + 1))) ≠ E_tgt := by
              intro heq; apply hb; dsimp [isBad]; rwa [hu_eq, hv_eq]
            change ∃ t' ∈ tets',
              ({W₀[k.val]'k.isLt, W₀[(k.val + 1) % W₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
                Finset (Fin (K.n + 1))) ⊆ zhTetFinset t'
            rw [hu_eq, hv_eq]
            exact hLiftNonBad _ _ hTet_k hne_tgt
        · rw [hu_eq, hv_eq]
          rintro ⟨hx1, hx2⟩
          simp only [X₀', Finset.mem_image, Fin.castSucc_inj, exists_eq_right] at hx1 hx2
          exact hNotX_k ⟨hx1, hx2⟩
      · rw [hCrossEqCard X₀' σ' W₀, ← hCross₀, hCrossEqCard X₀ σ_side W_loop]
        refine congrArg Nat.cast ?_
        let emb0 : Fin W_loop.length → Fin W₀.length := fun j => ⟨j.val, by omega⟩
        have hemb0_inj : Function.Injective emb0 := fun j₁ j₂ h => Fin.ext (Fin.mk.inj h)
        have hSetEq : Finset.univ.filter (fun k : Fin W₀.length =>
              let L := W₀.length
              W₀[k.val]'k.isLt ∈ X₀' ∧
                σ' (W₀[(k.val + L - 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) *
                  σ' (W₀[(k.val + 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) = -1) =
            (Finset.univ.filter (fun j : Fin W_loop.length =>
              let L := W_loop.length
              W_loop[j.val]'j.isLt ∈ X₀ ∧
                σ_side (W_loop[(j.val + L - 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) *
                  σ_side (W_loop[(j.val + 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) = -1)).image emb0 := by
          ext k
          let j : Fin W_loop.length := ⟨k.val, by omega⟩
          have hkj : emb0 j = k := Fin.ext rfl
          rw [← hkj, hMemImageInj emb0 hemb0_inj]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hcur : W₀[(emb0 j).val]'(emb0 j).isLt = Fin.castSucc (W_loop[j.val]'j.isLt) := by
            simp [W₀, emb0]
          have hprev : W₀[((emb0 j).val + W₀.length - 1) % W₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt (emb0 j).isLt)) =
              Fin.castSucc (W_loop[(j.val + W_loop.length - 1) % W_loop.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) := by
            have hidx : ((emb0 j).val + W₀.length - 1) % W₀.length =
                (j.val + W_loop.length - 1) % W_loop.length :=
              congrArg (fun M => (j.val + M - 1) % M) hW₀_len
            have hb2 : (j.val + W_loop.length - 1) % W_loop.length < W₀.length := by
              have := Nat.mod_lt (j.val + W_loop.length - 1) (Nat.zero_lt_of_lt j.isLt); omega
            rw [getElem_eq_of_eq W₀ _ hb2 hidx]
            simp [W₀]
          have hnext : W₀[((emb0 j).val + 1) % W₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt (emb0 j).isLt)) =
              Fin.castSucc (W_loop[(j.val + 1) % W_loop.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) := by
            have hidx : ((emb0 j).val + 1) % W₀.length = (j.val + 1) % W_loop.length :=
              congrArg ((j.val + 1) % ·) hW₀_len
            have hb2 : (j.val + 1) % W_loop.length < W₀.length := by
              have := Nat.mod_lt (j.val + 1) (Nat.zero_lt_of_lt j.isLt); omega
            rw [getElem_eq_of_eq W₀ _ hb2 hidx]
            simp [W₀]
          rw [hcur, hprev, hnext]
          simp [X₀', σ', Fin.lastCases_castSucc, Fin.castSucc_inj]
        rw [hSetEq, Finset.card_image_of_injective _ hemb0_inj]
    have hRot : ∀ (W : List (Fin (K.n + 1))) (r : ℕ) (hVW : ValidRelaxed W) (hr_lt : r < W.length),
        let U := W.drop r ++ W.take r
        ValidRelaxed U ∧
        (badSet U).card = (badSet W).card ∧
        (∀ (k₀ : Fin W.length), k₀ ∈ badSet W → r = (k₀.val + 1) % W.length →
          ⟨U.length - 1, Nat.sub_lt (by
            have := hVW.1; rw [List.length_append, List.length_drop, List.length_take]; omega)
            Nat.zero_lt_one⟩ ∈ badSet U) := by
      intro W r hVW hr_lt U
      have hL3 : 3 ≤ W.length := hVW.1
      have hL_pos : 0 < W.length := by omega
      have hU_len : U.length = W.length := by
        dsimp [U]; rw [List.length_append, List.length_drop, List.length_take]; omega
      have hU_get : ∀ (i : ℕ) (hi : i < U.length),
          U[i]'hi = W[(i + r) % W.length]'(Nat.mod_lt _ hL_pos) := by
        intro i hi
        have hiW : i < W.length := by omega
        dsimp only [U]
        by_cases hlt : i < (W.drop r).length
        · rw [List.getElem_append_left hlt, List.getElem_drop]
          have hlt' : i < W.length - r := by simpa [List.length_drop] using hlt
          refine getElem_eq_of_eq W _ _ ?_
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        · rw [List.getElem_append_right (Nat.le_of_not_lt hlt), List.getElem_take]
          have hge' : W.length - r ≤ i := by
            have := Nat.le_of_not_lt hlt; rwa [List.length_drop] at this
          refine getElem_eq_of_eq W _ _ ?_
          have hadd : i + r = (i - (W.length - r)) + W.length := by omega
          have hsub_eq : i - (W.drop r).length = i - (W.length - r) := by rw [List.length_drop]
          rw [hsub_eq, hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      let φ : Fin U.length → Fin W.length := fun i => ⟨(i.val + r) % W.length, Nat.mod_lt _ hL_pos⟩
      let ψ : Fin W.length → Fin U.length := fun k =>
        ⟨(k.val + (W.length - r)) % W.length, by rw [hU_len]; exact Nat.mod_lt _ hL_pos⟩
      have hψφ : ∀ i : Fin U.length, ψ (φ i) = i := by
        intro i; apply Fin.ext; dsimp [φ, ψ]
        have hiW : i.val < W.length := by omega
        rw [Nat.mod_add_mod, show i.val + r + (W.length - r) = i.val + W.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hiW]
      have hφψ : ∀ k : Fin W.length, φ (ψ k) = k := by
        intro k; apply Fin.ext; dsimp [φ, ψ]
        rw [Nat.mod_add_mod, show k.val + (W.length - r) + r = k.val + W.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
      have hφ_inj : Function.Injective φ := Function.LeftInverse.injective hψφ
      have hNextEq : ∀ i : Fin U.length,
          U[(i.val + 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          W[((φ i).val + 1) % W.length]'(Nat.mod_lt _ hL_pos) := by
        intro i
        rw [hU_get]
        refine getElem_eq_of_eq W _ _ ?_
        dsimp [φ]
        have hmU : (i.val + 1) % U.length = (i.val + 1) % W.length :=
          congrArg ((i.val + 1) % ·) hU_len
        rw [hmU, Nat.mod_add_mod, Nat.mod_add_mod, show i.val + 1 + r = i.val + r + 1 by omega]
      have hPrevEq : ∀ i : Fin U.length,
          U[(i.val + U.length - 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          W[((φ i).val + W.length - 1) % W.length]'(Nat.mod_lt _ hL_pos) := by
        intro i
        rw [hU_get]
        refine getElem_eq_of_eq W _ _ ?_
        dsimp [φ]
        have hmU : (i.val + U.length - 1) % U.length = (i.val + W.length - 1) % W.length :=
          congrArg (fun M => (i.val + M - 1) % M) hU_len
        rw [hmU,
            show i.val + W.length - 1 = i.val + (W.length - 1) by omega,
            show (i.val + r) % W.length + W.length - 1 = (i.val + r) % W.length + (W.length - 1) by omega,
            Nat.mod_add_mod, Nat.mod_add_mod,
            show i.val + (W.length - 1) + r = i.val + r + (W.length - 1) by omega]
      have hCurEq : ∀ i : Fin U.length, U[i.val]'i.isLt = W[(φ i).val]'(φ i).isLt :=
        fun i => hU_get i.val i.isLt
      have hBadIff : ∀ i : Fin U.length, isBad U i ↔ isBad W (φ i) := by
        intro i; dsimp [isBad]; rw [hCurEq i, hNextEq i]
      have hCrossIff : ∀ i : Fin U.length, isCross U i ↔ isCross W (φ i) := by
        intro i; dsimp [isCross]; rw [hCurEq i, hPrevEq i, hNextEq i]
      have hBadCard : (badSet U).card = (badSet W).card := by
        have hImg : badSet W = (badSet U).image φ := by
          ext k
          rw [← hφψ k, hMemImageInj φ hφ_inj]
          simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and]
          exact (hBadIff (ψ k)).symm
        rw [hImg, Finset.card_image_of_injective _ hφ_inj]
      have hCrossCard : (crossSet U).card = (crossSet W).card := by
        have hImg : crossSet W = (crossSet U).image φ := by
          ext k
          rw [← hφψ k, hMemImageInj φ hφ_inj]
          simp only [crossSet, Finset.mem_filter, Finset.mem_univ, true_and]
          exact (hCrossIff (ψ k)).symm
        rw [hImg, Finset.card_image_of_injective _ hφ_inj]
      refine ⟨⟨by rw [hU_len]; exact hL3, ?_, ?_⟩, hBadCard, ?_⟩
      · intro i
        obtain ⟨h1, h2⟩ := hVW.2.1 (φ i)
        dsimp at h1 h2 ⊢
        rw [hCurEq i, hNextEq i, hBadIff i]
        exact ⟨h1, h2⟩
      · rw [hCrossEqCard X₀' σ' U, ← hVW.2.2, hCrossEqCard X₀' σ' W]
        change ((crossSet U).card : ZMod 2) = ((crossSet W).card : ZMod 2)
        rw [hCrossCard]
      · intro k₀ hk₀ hr_eq
        simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk₀ ⊢
        rw [hBadIff]
        have hφ_last : φ ⟨U.length - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ = k₀ := by
          apply Fin.ext; dsimp [φ]
          rw [hU_len, hr_eq, Nat.add_comm (W.length - 1), Nat.mod_add_mod,
              show k₀.val + 1 + (W.length - 1) = k₀.val + W.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt k₀.isLt]
        rwa [hφ_last]
    have hSnoc : ∀ (U : List (Fin (K.n + 1))) (hVU : ValidRelaxed U),
        ⟨U.length - 1, Nat.sub_lt (by linarith [hVU.1]) Nat.zero_lt_one⟩ ∈ badSet U →
        ValidRelaxed (U ++ [m]) ∧ (badSet (U ++ [m])).card < (badSet U).card := by
      intro U hVU hEndBad
      set L := U.length
      have hL3 : 3 ≤ L := hVU.1
      have hL_pos : 0 < L := by omega
      let lastU : Fin L := ⟨L - 1, by omega⟩
      change lastU ∈ badSet U at hEndBad
      have hEndPair : ({U[L - 1]'(by omega), U[0]'hL_pos} : Finset (Fin (K.n + 1))) = E_tgt := by
        have hb : isBad U lastU := (Finset.mem_filter.mp hEndBad).2
        dsimp [isBad, lastU] at hb
        have hmod0 : (L - 1 + 1) % L = 0 := by
          rw [show L - 1 + 1 = L by omega, Nat.mod_self]
        rwa [getElem_eq_of_eq U _ hL_pos hmod0] at hb
      have hU_last_mem : U[L - 1]'(by omega) ∈ E_tgt := by
        rw [← hEndPair]; exact Finset.mem_insert_self _ _
      have hU_0_mem : U[0]'hL_pos ∈ E_tgt := by
        rw [← hEndPair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hU_last_notX : U[L - 1]'(by omega) ∉ X₀' := hEtgt_notX _ hU_last_mem
      have hU_0_notX : U[0]'hL_pos ∉ X₀' := hEtgt_notX _ hU_0_mem
      let U' := U ++ [m]
      have hU'_len : U'.length = L + 1 := by simp [U', L]
      have hU'_left : ∀ (i : ℕ) (hi : i < L),
          U'[i]'(by omega) = U[i]'hi :=
        fun i hi => List.getElem_append_left hi
      have hU'_last : ∀ (hL : L < U'.length), U'[L]'hL = m := by
        intro hL
        dsimp [U']
        rw [List.getElem_append_right (le_refl L)]
        simp [L]
      let embIdx : Fin L → Fin U'.length := fun j => ⟨j.val, by omega⟩
      have hemb_inj : Function.Injective embIdx := fun j₁ j₂ h => Fin.ext (Fin.mk.inj h)
      have hSteps_and_Bad :
          (∀ k : Fin U'.length,
            let u := U'[k.val]'k.isLt
            let v := U'[(k.val + 1) % U'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
            ((isBad U' k ∨ ∃ t' ∈ tets', ({u, v} : Finset (Fin (K.n + 1))) ⊆ zhTetFinset t') ∧
             ¬ (u ∈ X₀' ∧ v ∈ X₀')) ∧
            (isBad U' k → ∃ hk_lt1 : k.val < L - 1, isBad U ⟨k.val, by omega⟩)) := by
        intro k
        have hk_bound : k.val < L + 1 := by omega
        by_cases hkL : k.val = L
        · have hu_eq : U'[k.val]'k.isLt = m := by
            rw [getElem_eq_of_eq U' k.isLt (by omega) hkL, hU'_last]
          have hv_eq : U'[(k.val + 1) % U'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) = U[0]'hL_pos := by
            have hmod : (k.val + 1) % U'.length = 0 := by
              rw [show k.val + 1 = U'.length by omega, Nat.mod_self]
            rw [getElem_eq_of_eq U' _ (by omega) hmod, hU'_left 0 hL_pos]
          have hnb : ¬ isBad U' k := by
            dsimp [isBad]; rw [hu_eq, hv_eq]; intro heq
            exact hm_not_Etgt (heq ▸ Finset.mem_insert_self m _)
          refine ⟨⟨Or.inr ?_, ?_⟩, fun hb => absurd hb hnb⟩
          · rw [hu_eq, hv_eq]; exact (hMidEdges _ hU_0_mem).2
          · rw [hu_eq]; rintro ⟨hmX, _⟩; exact hm_notX hmX
        · by_cases hkL1 : k.val = L - 1
          · have hu_eq : U'[k.val]'k.isLt = U[L - 1]'(by omega) := by
              rw [getElem_eq_of_eq U' k.isLt (by omega) hkL1, hU'_left (L - 1) (by omega)]
            have hv_eq : U'[(k.val + 1) % U'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) = m := by
              have hmod : (k.val + 1) % U'.length = L := by
                rw [Nat.mod_eq_of_lt (by omega)]; omega
              rw [getElem_eq_of_eq U' _ (by omega) hmod, hU'_last]
            have hnb : ¬ isBad U' k := by
              dsimp [isBad]; rw [hu_eq, hv_eq]; intro heq
              exact hm_not_Etgt (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self m))
            refine ⟨⟨Or.inr ?_, ?_⟩, fun hb => absurd hb hnb⟩
            · rw [hu_eq, hv_eq]; exact (hMidEdges _ hU_last_mem).1
            · rw [hv_eq]; rintro ⟨_, hmX⟩; exact hm_notX hmX
          · have hk_lt1 : k.val < L - 1 := by omega
            let j : Fin L := ⟨k.val, by omega⟩
            have hu_eq : U'[k.val]'k.isLt = U[j.val]'j.isLt := hU'_left k.val j.isLt
            have hv_eq : U'[(k.val + 1) % U'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
                U[(j.val + 1) % L]'(Nat.mod_lt _ hL_pos) := by
              have hmodU' : (k.val + 1) % U'.length = k.val + 1 := Nat.mod_eq_of_lt (by omega)
              have hmodU : (j.val + 1) % L = k.val + 1 := Nat.mod_eq_of_lt (by dsimp [j]; omega)
              rw [getElem_eq_of_eq U' _ (by omega) hmodU',
                  getElem_eq_of_eq U _ (by omega) hmodU,
                  hU'_left (k.val + 1) (by omega)]
            have hBadEq : isBad U' k ↔ isBad U j := by dsimp [isBad]; rw [hu_eq, hv_eq]
            obtain ⟨h1, h2⟩ := hVU.2.1 j
            refine ⟨⟨?_, ?_⟩, fun hb => ⟨hk_lt1, hBadEq.mp hb⟩⟩
            · rcases h1 with hb | htet
              · exact Or.inl (hBadEq.mpr hb)
              · right; rwa [hu_eq, hv_eq]
            · rwa [hu_eq, hv_eq]
      have hBadDrop : (badSet U').card < (badSet U).card := by
        have hSub : badSet U' ⊆ ((badSet U).erase lastU).image embIdx := by
          intro k hk
          have hb : isBad U' k := (Finset.mem_filter.mp hk).2
          obtain ⟨hk_lt1, hb_j⟩ := (hSteps_and_Bad k).2 hb
          let j : Fin L := ⟨k.val, by omega⟩
          refine Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨?_, ?_⟩, Fin.ext rfl⟩
          · intro heq; have : k.val = L - 1 := congrArg Fin.val heq; omega
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hb_j⟩
        calc (badSet U').card
            ≤ (((badSet U).erase lastU).image embIdx).card := Finset.card_le_card hSub
          _ = ((badSet U).erase lastU).card := Finset.card_image_of_injective _ hemb_inj
          _ < (badSet U).card := Finset.card_erase_lt_of_mem hEndBad
      have hCrossSame : (crossSet U').card = (crossSet U).card := by
        have hImg : crossSet U' = (crossSet U).image embIdx := by
          ext k
          have hk_bound : k.val < L + 1 := by omega
          by_cases hkL : k.val = L
          · constructor
            · intro hk
              exfalso
              have hc := (Finset.mem_filter.mp hk).2.1
              rw [getElem_eq_of_eq U' k.isLt (by omega) hkL, hU'_last] at hc
              exact hm_notX hc
            · intro hk
              rcases Finset.mem_image.mp hk with ⟨j, _, hj_eq⟩
              have : j.val = L := (congrArg Fin.val hj_eq).trans hkL
              omega
          · let j : Fin L := ⟨k.val, by omega⟩
            have hkj : embIdx j = k := Fin.ext rfl
            rw [← hkj, hMemImageInj embIdx hemb_inj]
            simp only [crossSet, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hj0 : j.val = 0
            · have hcur0 : U'[(embIdx j).val]'(embIdx j).isLt ∉ X₀' := by
                rw [getElem_eq_of_eq U' _ (by omega) hj0, hU'_left 0 hL_pos]
                exact hU_0_notX
              have hcur0_U : U[j.val]'j.isLt ∉ X₀' := by
                rw [getElem_eq_of_eq U _ hL_pos hj0]; exact hU_0_notX
              dsimp [isCross]; constructor <;> rintro ⟨hc, _⟩
              · exact absurd hc hcur0
              · exact absurd hc hcur0_U
            · by_cases hjL1 : j.val = L - 1
              · have hcurL1 : U'[(embIdx j).val]'(embIdx j).isLt ∉ X₀' := by
                  rw [getElem_eq_of_eq U' _ (by omega) hjL1, hU'_left (L - 1) (by omega)]
                  exact hU_last_notX
                have hcurL1_U : U[j.val]'j.isLt ∉ X₀' := by
                  rw [getElem_eq_of_eq U _ (by omega) hjL1]; exact hU_last_notX
                dsimp [isCross]; constructor <;> rintro ⟨hc, _⟩
                · exact absurd hc hcurL1
                · exact absurd hc hcurL1_U
              · have hj_mid : 0 < j.val ∧ j.val < L - 1 := ⟨by omega, by omega⟩
                have hcur_eq : U'[(embIdx j).val]'(embIdx j).isLt = U[j.val]'j.isLt :=
                  hU'_left j.val j.isLt
                have hnext_eq : U'[((embIdx j).val + 1) % U'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt (embIdx j).isLt)) =
                    U[(j.val + 1) % L]'(Nat.mod_lt _ hL_pos) := by
                  have hm1 : ((embIdx j).val + 1) % U'.length = j.val + 1 :=
                    Nat.mod_eq_of_lt (by dsimp [embIdx]; omega)
                  have hm2 : (j.val + 1) % L = j.val + 1 := Nat.mod_eq_of_lt (by omega)
                  rw [getElem_eq_of_eq U' _ (by omega) hm1,
                      getElem_eq_of_eq U _ (by omega) hm2,
                      hU'_left (j.val + 1) (by omega)]
                have hprev_eq : U'[((embIdx j).val + U'.length - 1) % U'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt (embIdx j).isLt)) =
                    U[(j.val + L - 1) % L]'(Nat.mod_lt _ hL_pos) := by
                  have hm1 : ((embIdx j).val + U'.length - 1) % U'.length = j.val - 1 := by
                    have hadd : (embIdx j).val + U'.length - 1 = (j.val - 1) + U'.length := by
                      dsimp [embIdx]; omega
                    rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  have hm2 : (j.val + L - 1) % L = j.val - 1 := by
                    rw [show j.val + L - 1 = (j.val - 1) + L by omega,
                        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  rw [getElem_eq_of_eq U' _ (by omega) hm1,
                      getElem_eq_of_eq U _ (by omega) hm2,
                      hU'_left (j.val - 1) (by omega)]
                dsimp [isCross]
                rw [hcur_eq, hprev_eq, hnext_eq]
        rw [hImg, Finset.card_image_of_injective _ hemb_inj]
      change ValidRelaxed U' ∧ (badSet U').card < (badSet U).card
      refine ⟨⟨by omega, fun k => (hSteps_and_Bad k).1, ?_⟩, hBadDrop⟩
      rw [hCrossEqCard X₀' σ' U', ← hVU.2.2, hCrossEqCard X₀' σ' U]
      change ((crossSet U').card : ZMod 2) = ((crossSet U).card : ZMod 2)
      rw [hCrossSame]
    have hElim : ∀ (c : ℕ) (W : List (Fin (K.n + 1))),
        ValidRelaxed W → (badSet W).card = c →
        ∃ W' : List (Fin (K.n + 1)),
          3 ≤ W'.length ∧
          (∀ k : Fin W'.length,
            let u := W'[k.val]'k.isLt
            let v := W'[(k.val + 1) % W'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
            (∃ t' ∈ K'.tets, ({u, v} : Finset (Fin K'.n)) ⊆ zhTetFinset t') ∧
            ¬ (u ∈ X₀' ∧ v ∈ X₀')) ∧
          fc1WalkCrossMod2 X₀' σ' W' = 1 := by
      intro c
      refine Nat.strongRecOn c (fun c ih W hVW hc => ?_)
      by_cases hne : (badSet W).Nonempty
      · obtain ⟨k₀, hk₀⟩ := hne
        have hL_pos : 0 < W.length := by linarith [hVW.1]
        let r : ℕ := (k₀.val + 1) % W.length
        have hr_lt : r < W.length := Nat.mod_lt _ hL_pos
        let U := W.drop r ++ W.take r
        obtain ⟨hVU, hCardU, hEndU⟩ := hRot W r hVW hr_lt
        change ValidRelaxed U at hVU
        change (badSet U).card = (badSet W).card at hCardU
        have hEndMem : ⟨U.length - 1, Nat.sub_lt (by linarith [hVU.1]) Nat.zero_lt_one⟩ ∈ badSet U :=
          hEndU k₀ hk₀ rfl
        obtain ⟨hVU', hDrop⟩ := hSnoc U hVU hEndMem
        have hLt_c : (badSet (U ++ [m])).card < c := by omega
        exact ih _ hLt_c (U ++ [m]) hVU' rfl
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        refine ⟨W, hVW.1, fun k => ?_, hVW.2.2⟩
        obtain ⟨h1, h2⟩ := hVW.2.1 k
        rcases h1 with hbad | htet
        · exfalso
          have hmem : k ∈ badSet W := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hbad⟩
          rw [hne] at hmem
          exact Finset.notMem_empty k hmem
        · exact ⟨htet, h2⟩
    exact hElim (badSet W₀).card W₀ hValid₀ rfl
  
  have hSurfInv :
      FC1iMidBisectSpec →
      ∀ (W₁₁ : ZHCombMan3)
        (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
        (K : ZHCombMan3)
        (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (f_minus_K : Finset (Fin K.n))
        (X₀ : Finset (Fin K.n))
        (σ_side : Fin K.n → ℤ)
        (W_loop : List (Fin K.n))
        (v₀ u₀ : Fin K.n)
        (W' : List (Fin (K.n + 1))),
        IsFC1SliceState W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop →
        HasFC1CompressibleComp W₁₁ K ι_K X₀ →
        (∃ f : Finset (Fin K.n), K.isBdryFace f ∧ v₀ ∈ f) →
        (∀ f : Finset (Fin K.n), K.isBdryFace f → u₀ ∉ f) →
        (∃ t ∈ K.tets, v₀ ∈ zhTetFinset t ∧ u₀ ∈ zhTetFinset t) →
        let K' := fc1iMidBisect K v₀ u₀
        let ι' := fc1iMidIncl ι_K v₀ u₀
        let f_minus' := f_minus_K.image Fin.castSucc
        let X₀' := X₀.image Fin.castSucc
        let σ' := Fin.lastCases (1 : ℤ) σ_side
        3 ≤ W'.length →
        (∀ k : Fin W'.length,
          let u := W'[k.val]'k.isLt
          let v := W'[(k.val + 1) % W'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
          (∃ t' ∈ K'.tets, ({u, v} : Finset (Fin K'.n)) ⊆ zhTetFinset t') ∧
          ¬ (u ∈ X₀' ∧ v ∈ X₀')) →
        fc1WalkCrossMod2 X₀' σ' W' = 1 →
        IsFC1SliceState W₁₁ t₀ K' ι' f_minus' X₀' σ' W' ∧
        HasFC1CompressibleComp W₁₁ K' ι' X₀' ∧
        fc1GenusSqSum K' X₀' = fc1GenusSqSum K X₀ := by
    intro hBisect W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop v₀ u₀ W'
      hState hComp hv₀ hu₀ hEdge _K'_orig ι' f_minus' X₀' σ' hW'_len hW'_steps hW'_cross
    let tets' : List (Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)) :=
      (fc1iMidBisect K v₀ u₀).tets
    let K' : ZHCombMan3 := { n := K.n + 1, tets := tets' }
    change (∀ k : Fin W'.length,
      let u := W'[k.val]'k.isLt
      let v := W'[(k.val + 1) % W'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
      (∃ t' ∈ K'.tets, ({u, v} : Finset (Fin K'.n)) ⊆ zhTetFinset t') ∧
      ¬ (u ∈ X₀' ∧ v ∈ X₀')) at hW'_steps
    change IsFC1SliceState W₁₁ t₀ K' ι' f_minus' X₀' σ' W' ∧
      HasFC1CompressibleComp W₁₁ K' ι' X₀' ∧
      fc1GenusSqSum K' X₀' = fc1GenusSqSum K X₀
    rcases hState with ⟨hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8, hC9,
      hC10, hC11, hC12, hC13, hC14, hC15, hC16, hC17, hC18, _hC19, _hC20, _hC21⟩
    have hShell : IsFC1iManifoldShell W₁₁ t₀ K ι_K f_minus_K :=
      ⟨hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8, hC9⟩
    have hv₀_ne : v₀ ≠ u₀ := by
      rintro rfl; obtain ⟨f, hf, hvf⟩ := hv₀; exact hu₀ f hf hvf
    have hNotBdry : ∀ f : Finset (Fin K.n), K.isBdryFace f → ¬ (v₀ ∈ f ∧ u₀ ∈ f) := by
      rintro f hf ⟨_, huf⟩; exact hu₀ f hf huf
    obtain ⟨hShell', hBdryIff, _hInclOld, _hInclMid⟩ :=
      hBisect W₁₁ t₀ K ι_K f_minus_K v₀ u₀ hShell hv₀_ne hEdge hNotBdry
    change IsFC1iManifoldShell W₁₁ t₀ K' ι' f_minus' at hShell'
    change ∀ f' : Finset (Fin (K.n + 1)),
      K'.isBdryFace f' ↔ ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ f' = f.image Fin.castSucc at hBdryIff
    rcases hShell' with ⟨hC1', hC2', hC3', hC4', hC5', hC6', hC7', hC8', hC9'⟩
    have hInj_cast : Function.Injective (Fin.castSucc : Fin K.n → Fin (K.n + 1)) :=
      Fin.castSucc_injective K.n
    let φ_f : Finset (Fin K.n) → Finset (Fin (K.n + 1)) := fun s => s.image Fin.castSucc
    have hInj_φ : Function.Injective φ_f := Finset.image_injective hInj_cast
    have hMem_φ : ∀ (s : Finset (Fin K.n)) (x : Fin K.n), Fin.castSucc x ∈ φ_f s ↔ x ∈ s := by
      intro s x; simp [φ_f, Fin.castSucc_inj]
    have hLast_not_φ : ∀ s : Finset (Fin K.n), Fin.last K.n ∉ φ_f s := by
      intro s h
      rcases Finset.mem_image.mp h with ⟨x, _, hx⟩
      exact Fin.castSucc_ne_last x hx
    have hSub_φ : ∀ (s₁ s₂ : Finset (Fin K.n)), φ_f s₁ ⊆ φ_f s₂ ↔ s₁ ⊆ s₂ :=
      fun s₁ s₂ => Finset.image_subset_image_iff hInj_cast
    have hMapTetFinset : ∀ {m₁ m₂ : ℕ} (g : Fin m₁ → Fin m₂)
        (t : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁),
        zhTetFinset (fc1iMapTet4 g t) = (zhTetFinset t).image g := by
      intro m₁ m₂ g t
      ext z
      simp only [zhTetFinset, fc1iMapTet4, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨t.1, Or.inl rfl, rfl⟩
        · exact ⟨t.2.1, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨t.2.2.1, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
        · exact ⟨t.2.2.2, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
      · rintro ⟨x, rfl | rfl | rfl | rfl, rfl⟩ <;> simp
    have hMapTetFinsetK' : ∀ (g : Fin K.n → Fin (K.n + 1))
        (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
        @zhTetFinset K'.n (fc1iMapTet4 g t) = (zhTetFinset t).image g :=
      fun g t => hMapTetFinset g t
    have hTetFwd : ∀ t ∈ K.tets, (zhTetFinset t ∩ X₀).Nonempty →
        fc1iMapTet4 Fin.castSucc t ∈ K'.tets := by
      intro t ht hne
      obtain ⟨f_b, hf_b, hv₀_fb⟩ := hv₀
      have hv₀_not_t : v₀ ∉ zhTetFinset t := fun hv_t =>
        (hC14 t ht hne).2 v₀ hv_t f_b hf_b hv₀_fb
      have hn : ¬ (v₀ ∈ zhTetFinset t ∧ u₀ ∈ zhTetFinset t) := fun h => hv₀_not_t h.1
      dsimp [K', tets', fc1iMidBisect]
      exact List.mem_flatMap.mpr ⟨t, ht, by simp [hn]⟩
    have hTetBwd : ∀ t' ∈ K'.tets, (zhTetFinset t' ∩ X₀').Nonempty →
        ∃ t ∈ K.tets, (zhTetFinset t ∩ X₀).Nonempty ∧ t' = fc1iMapTet4 Fin.castSucc t := by
      intro t' ht' ⟨x', hx'_mem⟩
      obtain ⟨hx'_t', hx'_X0'⟩ := Finset.mem_inter.mp hx'_mem
      rcases Finset.mem_image.mp hx'_X0' with ⟨x, hx_X0, rfl⟩
      dsimp [K', tets', fc1iMidBisect] at ht'
      rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_in⟩
      by_cases hvu : v₀ ∈ zhTetFinset t ∧ u₀ ∈ zhTetFinset t
      · exfalso
        simp only [hvu, and_self, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht'_in
        have hx_t : x ∈ zhTetFinset t := by
          rcases ht'_in with rfl | rfl <;> {
            rw [hMapTetFinsetK'] at hx'_t'
            rcases Finset.mem_image.mp hx'_t' with ⟨w, hw_t, hw_eq⟩
            dsimp [fc1iRepVert] at hw_eq
            split_ifs at hw_eq with hwt
            · exact absurd hw_eq.symm (Fin.castSucc_ne_last x)
            · exact Fin.castSucc_inj.mp hw_eq ▸ hw_t
          }
        obtain ⟨f_b, hf_b, hv₀_fb⟩ := hv₀
        exact (hC14 t ht ⟨x, Finset.mem_inter.mpr ⟨hx_t, hx_X0⟩⟩).2 v₀ hvu.1 f_b hf_b hv₀_fb
      · simp only [hvu, ↓reduceIte, List.mem_singleton] at ht'_in
        subst ht'_in
        rw [hMapTetFinsetK'] at hx'_t'
        have hx_t : x ∈ zhTetFinset t := (hMem_φ (zhTetFinset t) x).mp hx'_t'
        exact ⟨t, ht, ⟨x, Finset.mem_inter.mpr ⟨hx_t, hx_X0⟩⟩, rfl⟩
    let tris := fc1SurfTris K X₀
    let tris' := fc1SurfTris K' X₀'
    have hNodup_tris : tris.Nodup := (Finset.nodup_toList _).filter _
    have hNodup_tris' : tris'.Nodup := (Finset.nodup_toList _).filter _
    have hPerm : List.Perm tris' (tris.map φ_f) := by
      rw [List.perm_ext_iff_of_nodup hNodup_tris' (hNodup_tris.map hInj_φ)]
      intro f'
      simp only [tris', tris, fc1SurfTris, List.mem_filter, Finset.mem_toList,
        Finset.mem_powersetCard, decide_eq_true_eq, List.mem_map]
      constructor
      · rintro ⟨⟨hf'_sub, hf'_card⟩, t', ht', hf'_t'⟩
        obtain ⟨f, hf_sub, rfl⟩ := Finset.subset_image_iff.mp hf'_sub
        have hf_card : f.card = 3 := by
          rwa [Finset.card_image_of_injective f hInj_cast] at hf'_card
        obtain ⟨z, hz_f⟩ := Finset.card_pos.mp (by omega : 0 < f.card)
        have hne' : (zhTetFinset t' ∩ X₀').Nonempty :=
          ⟨Fin.castSucc z, Finset.mem_inter.mpr
            ⟨hf'_t' (Finset.mem_image_of_mem _ hz_f), hf'_sub (Finset.mem_image_of_mem _ hz_f)⟩⟩
        obtain ⟨t, ht, _, rfl⟩ := hTetBwd t' ht' hne'
        rw [hMapTetFinsetK'] at hf'_t'
        have hf_t : f ⊆ zhTetFinset t := (hSub_φ f (zhTetFinset t)).mp hf'_t'
        exact ⟨f, ⟨⟨hf_sub, hf_card⟩, t, ht, hf_t⟩, rfl⟩
      · rintro ⟨f, ⟨⟨hf_sub, hf_card⟩, t, ht, hf_t⟩, rfl⟩
        obtain ⟨z, hz_f⟩ := Finset.card_pos.mp (by omega : 0 < f.card)
        have hne : (zhTetFinset t ∩ X₀).Nonempty :=
          ⟨z, Finset.mem_inter.mpr ⟨hf_t hz_f, hf_sub hz_f⟩⟩
        refine ⟨⟨Finset.image_subset_image hf_sub,
          (Finset.card_image_of_injective f hInj_cast).trans hf_card⟩,
          fc1iMapTet4 Fin.castSucc t, hTetFwd t ht hne, ?_⟩
        rw [hMapTetFinsetK']
        exact Finset.image_subset_image hf_t
    have hPermVerts : ∀ (L₁ : List (Finset (Fin K.n))) (L₂ : List (Finset (Fin (K.n + 1)))),
        List.Perm L₂ (L₁.map φ_f) →
        surf2Verts (K.n + 1) L₂ = (surf2Verts K.n L₁).image Fin.castSucc := by
      intro L₁ L₂ hP
      ext v'
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and, hP.mem_iff,
        List.mem_map, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨f, hf, rfl⟩, hv'⟩
        rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
        exact ⟨v, ⟨f, hf, hv⟩, rfl⟩
      · rintro ⟨v, ⟨f, hf, hv⟩, rfl⟩
        exact ⟨φ_f f, ⟨f, hf, rfl⟩, Finset.mem_image_of_mem _ hv⟩
    have hPermEdges : ∀ (L₁ : List (Finset (Fin K.n))) (L₂ : List (Finset (Fin (K.n + 1)))),
        List.Perm L₂ (L₁.map φ_f) →
        surf2Edges (K.n + 1) L₂ = (surf2Edges K.n L₁).image φ_f := by
      intro L₁ L₂ hP
      ext e'
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and, hP.mem_iff,
        List.mem_map, Finset.mem_image]
      constructor
      · rintro ⟨he'_card, _, ⟨f, hf, rfl⟩, he'_sub⟩
        obtain ⟨e, he_sub, rfl⟩ := Finset.subset_image_iff.mp he'_sub
        have he_card : e.card = 2 := by
          rwa [Finset.card_image_of_injective e hInj_cast] at he'_card
        exact ⟨e, ⟨he_card, f, hf, he_sub⟩, rfl⟩
      · rintro ⟨e, ⟨he_card, f, hf, he_sub⟩, rfl⟩
        exact ⟨(Finset.card_image_of_injective e hInj_cast).trans he_card,
          φ_f f, ⟨f, hf, rfl⟩, Finset.image_subset_image he_sub⟩
    have hSurfVerts' : surf2Verts K'.n tris' = X₀' := by
      change surf2Verts (K.n + 1) tris' = X₀'
      rw [hPermVerts tris tris' hPerm, hC11]
    have hSurfEdges' : surf2Edges K'.n tris' = (surf2Edges K.n tris).image φ_f :=
      hPermEdges tris tris' hPerm
    have hC10' : IsClosedCombSurf2 K'.n tris' := by
      change IsClosedCombSurf2 (K.n + 1) tris'
      refine ⟨?_, hNodup_tris', ?_, ?_, ?_⟩
      · intro hnil
        rw [hnil] at hPerm
        have hmap_nil : tris.map φ_f = [] := hPerm.nil_eq.symm
        exact hC10.1 (List.map_eq_nil_iff.mp hmap_nil)
      · intro f' hf'
        rcases List.mem_map.mp (hPerm.mem_iff.mp hf') with ⟨f, hf, rfl⟩
        exact (Finset.card_image_of_injective f hInj_cast).trans (hC10.2.2.1 f hf)
      · intro e' he'
        change e' ∈ surf2Edges K'.n tris' at he'
        rw [hSurfEdges'] at he'
        rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
        rw [(hPerm.filter (fun f' => decide (φ_f e ⊆ f'))).length_eq, List.filter_map, List.length_map]
        have hPredEq : (fun f : Finset (Fin K.n) => decide (φ_f e ⊆ φ_f f)) =
            (fun f : Finset (Fin K.n) => decide (e ⊆ f)) := by
          funext f; simp [hSub_φ]
        change (tris.filter (fun f => decide (φ_f e ⊆ φ_f f))).length = 2
        rw [hPredEq]
        exact hC10.2.2.2.1 e he
      · intro v' hv'
        have hv'_img : v' ∈ (surf2Verts K.n tris).image Fin.castSucc := by
          rwa [← hPermVerts tris tris' hPerm]
        rcases Finset.mem_image.mp hv'_img with ⟨v, hv, rfl⟩
        obtain ⟨hLkConn, hLkDeg⟩ := hC10.2.2.2.2 v hv
        let lkEdges := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        let lkEdges' := (tris'.filter (fun f' => decide (Fin.castSucc v ∈ f'))).map
          (fun f' => f' \ {Fin.castSucc v})
        let lkVerts' := Finset.univ.filter (fun u' => ∃ s' ∈ lkEdges', u' ∈ s')
        have hPermLk : List.Perm lkEdges' (lkEdges.map φ_f) := by
          have hP1 : List.Perm (tris'.filter (fun f' => decide (Fin.castSucc v ∈ f')))
              ((tris.map φ_f).filter (fun f' => decide (Fin.castSucc v ∈ f'))) :=
            hPerm.filter _
          rw [List.filter_map] at hP1
          have hPredV : ((fun f' => decide (Fin.castSucc v ∈ f')) ∘ φ_f) =
              (fun f => decide (v ∈ f)) := by
            funext f; simp [Function.comp, hMem_φ]
          rw [hPredV] at hP1
          have hP2 := hP1.map (fun f' : Finset (Fin (K.n + 1)) => f' \ {Fin.castSucc v})
          rw [List.map_map] at hP2
          have hFnEq : ((fun f' : Finset (Fin (K.n + 1)) => f' \ {Fin.castSucc v}) ∘ φ_f) =
              (φ_f ∘ fun f : Finset (Fin K.n) => f \ {v}) := by
            funext f
            dsimp [Function.comp, φ_f]
            rw [← Finset.image_singleton, ← Finset.image_sdiff _ _ hInj_cast]
          rw [hFnEq, ← List.map_map] at hP2
          exact hP2
        have hLkVertsEq : lkVerts' = lkVerts.image Fin.castSucc :=
          hPermVerts lkEdges lkEdges' hPermLk
        change IsSimpleGraphConn lkVerts' lkEdges' ∧
          ∀ u' ∈ lkVerts', (lkEdges'.filter (fun s => decide (u' ∈ s))).length = 2
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [hLkVertsEq]; exact hLkConn.1.image Fin.castSucc
        · intro u₁' hu₁' u₂' hu₂'
          rw [hLkVertsEq] at hu₁' hu₂'
          rcases Finset.mem_image.mp hu₁' with ⟨u₁, hu₁, rfl⟩
          rcases Finset.mem_image.mp hu₂' with ⟨u₂, hu₂, rfl⟩
          have hRel := hLkConn.2 u₁ hu₁ u₂ hu₂
          clear hu₁' hu₁ hu₂' hu₂
          induction hRel with
          | refl => exact .refl
          | tail _ hab ih =>
            rcases hab with ⟨c, hc, hac, hbc⟩
            exact ih.tail ⟨φ_f c, hPermLk.mem_iff.mpr (List.mem_map_of_mem hc),
              Finset.mem_image_of_mem _ hac, Finset.mem_image_of_mem _ hbc⟩
        · intro u' hu'
          rw [hLkVertsEq] at hu'
          rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
          rw [(hPermLk.filter (fun s' => decide (Fin.castSucc u ∈ s'))).length_eq,
              List.filter_map, List.length_map]
          have hPredU : ((fun s' => decide (Fin.castSucc u ∈ s')) ∘ φ_f) =
              (fun s => decide (u ∈ s)) := by
            funext s; simp [Function.comp, hMem_φ]
          rw [hPredU]
          exact hLkDeg u hu
    have hC12' : ∀ t' ∈ K'.tets, ¬ (zhTetFinset t' ⊆ X₀') := by
      intro t' ht' hsub'
      have ht1_mem : t'.1 ∈ zhTetFinset t' := by simp [zhTetFinset]
      have hne' : (zhTetFinset t' ∩ X₀').Nonempty :=
        ⟨t'.1, Finset.mem_inter.mpr ⟨ht1_mem, hsub' ht1_mem⟩⟩
      obtain ⟨t, ht, _, rfl⟩ := hTetBwd t' ht' hne'
      rw [hMapTetFinsetK'] at hsub'
      exact hC12 t ht ((hSub_φ (zhTetFinset t) X₀).mp hsub')
    have hC13' : ∀ e' : Finset (Fin K'.n), e'.card = 2 → e' ⊆ X₀' →
        (∃ t' ∈ K'.tets, e' ⊆ zhTetFinset t') → e' ∈ surf2Edges K'.n tris' := by
      rintro e' he'_card he'_X0 ⟨t', ht', he'_t'⟩
      obtain ⟨e, he_X0, rfl⟩ := Finset.subset_image_iff.mp he'_X0
      have he_card : e.card = 2 := by
        rwa [Finset.card_image_of_injective e hInj_cast] at he'_card
      obtain ⟨z, hz_e⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
      have hne' : (zhTetFinset t' ∩ X₀').Nonempty :=
        ⟨Fin.castSucc z, Finset.mem_inter.mpr
          ⟨he'_t' (Finset.mem_image_of_mem _ hz_e), he'_X0 (Finset.mem_image_of_mem _ hz_e)⟩⟩
      obtain ⟨t, ht, _, rfl⟩ := hTetBwd t' ht' hne'
      rw [hMapTetFinsetK'] at he'_t'
      have he_t : e ⊆ zhTetFinset t := (hSub_φ e (zhTetFinset t)).mp he'_t'
      rw [hSurfEdges']
      exact Finset.mem_image_of_mem φ_f (hC13 e he_card he_X0 ⟨t, ht, he_t⟩)
    let E_cast : (Fin K.n → ℝ) → (Fin (K.n + 1) → ℝ) := fun w => Fin.lastCases (0 : ℝ) w
    let P_cast : (Fin (K.n + 1) → ℝ) → (Fin K.n → ℝ) := fun w' i => w' (Fin.castSucc i)
    have hι_P : ∀ w' : Fin (K.n + 1) → ℝ, w' (Fin.last K.n) = 0 → ι' w' = ι_K (P_cast w') := by
      intro w' hw'_last
      dsimp [ι', fc1iMidIncl, P_cast]
      rw [hw'_last, zero_smul, add_zero]
      simp only [← map_smul, ← map_sum]
      congr 1
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hC14' : ∀ t' ∈ K'.tets, (zhTetFinset t' ∩ X₀').Nonempty →
        Disjoint (ι' '' zhSimplexCarrier K'.n (zhTetFinset t'))
          (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (3 / 8)) ∧
        ∀ v' ∈ zhTetFinset t', ∀ f' : Finset (Fin K'.n), K'.isBdryFace f' → v' ∉ f' := by
      intro t' ht' hne'
      obtain ⟨t, ht, hne, rfl⟩ := hTetBwd t' ht' hne'
      obtain ⟨hDisj_t, hNoBdry_t⟩ := hC14 t ht hne
      refine ⟨Disjoint.mono_left ?_ hDisj_t, ?_⟩
      · rintro _ ⟨w', hw', rfl⟩
        have hw'_last : w' (Fin.last K.n) = 0 := by
          refine hw'.2.2 (Fin.last K.n) ?_
          rw [hMapTetFinsetK']; exact hLast_not_φ (zhTetFinset t)
        have hP_mem : P_cast w' ∈ zhSimplexCarrier K.n (zhTetFinset t) := by
          refine ⟨fun i => hw'.1 (Fin.castSucc i), ?_, fun i hi => ?_⟩
          · have hsum := hw'.2.1
            change ∑ j : Fin (K.n + 1), w' j = 1 at hsum
            rw [Fin.sum_univ_castSucc, hw'_last, add_zero] at hsum
            exact hsum
          · refine hw'.2.2 (Fin.castSucc i) ?_
            rw [hMapTetFinsetK']; intro h; exact hi ((hMem_φ _ i).mp h)
        exact ⟨P_cast w', hP_mem, (hι_P w' hw'_last).symm⟩
      · intro v' hv' f' hf' hv'_f'
        rw [hMapTetFinsetK'] at hv'
        rcases Finset.mem_image.mp hv' with ⟨v, hv_t, rfl⟩
        obtain ⟨f, hf, rfl⟩ := (hBdryIff f').mp hf'
        exact hNoBdry_t v hv_t f hf ((hMem_φ f v).mp hv'_f')
    have hC15' : ∀ v' : Fin K'.n, σ' v' = 0 ↔ v' ∈ X₀' := by
      intro v'
      refine Fin.lastCases ?_ (fun v => ?_) v'
      · dsimp [σ']; rw [Fin.lastCases_last]
        exact ⟨fun h => absurd h one_ne_zero, fun h => absurd h (hLast_not_φ X₀)⟩
      · dsimp [σ']; rw [Fin.lastCases_castSucc, hC15 v]
        exact (hMem_φ X₀ v).symm
    have hC16' : ∀ t' ∈ K'.tets, (zhTetFinset t' ∩ X₀').Nonempty →
        ∀ v' ∈ zhTetFinset t', v' ∉ X₀' → (σ' v' = -1 ∨ σ' v' = 1) := by
      intro t' ht' hne' v' hv' hv'_notX
      obtain ⟨t, ht, hne, rfl⟩ := hTetBwd t' ht' hne'
      rw [hMapTetFinsetK'] at hv'
      rcases Finset.mem_image.mp hv' with ⟨v, hv_t, rfl⟩
      have hv_notX : v ∉ X₀ := fun h => hv'_notX (Finset.mem_image_of_mem _ h)
      dsimp [σ']; rw [Fin.lastCases_castSucc]
      exact hC16 t ht hne v hv_t hv_notX
    have hC17' : ∀ t' ∈ K'.tets, (zhTetFinset t' ∩ X₀').Nonempty →
        ¬ ((∃ u' ∈ zhTetFinset t', σ' u' = -1) ∧ (∃ w' ∈ zhTetFinset t', σ' w' = 1)) := by
      rintro t' ht' hne' ⟨⟨u', hu', hσu⟩, ⟨w', hw', hσw⟩⟩
      obtain ⟨t, ht, hne, rfl⟩ := hTetBwd t' ht' hne'
      rw [hMapTetFinsetK'] at hu' hw'
      rcases Finset.mem_image.mp hu' with ⟨u, hu_t, rfl⟩
      rcases Finset.mem_image.mp hw' with ⟨w, hw_t, rfl⟩
      dsimp [σ'] at hσu hσw
      rw [Fin.lastCases_castSucc] at hσu hσw
      exact hC17 t ht hne ⟨⟨u, hu_t, hσu⟩, ⟨w, hw_t, hσw⟩⟩
    have hC18' : ∀ f' ∈ tris',
        (∃ t_neg ∈ K'.tets, f' ⊆ zhTetFinset t_neg ∧
          ∀ u' ∈ zhTetFinset t_neg \ f', σ' u' = -1) ∧
        (∃ t_pos ∈ K'.tets, f' ⊆ zhTetFinset t_pos ∧
          ∀ u' ∈ zhTetFinset t_pos \ f', σ' u' = 1) := by
      intro f' hf'
      rcases List.mem_map.mp (hPerm.mem_iff.mp hf') with ⟨f, hf, rfl⟩
      have hf_sub_X0 : f ⊆ X₀ := by
        have hf_mem : f ∈ (X₀.powersetCard 3).toList := (List.mem_filter.mp hf).1
        exact (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hf_mem)).1
      have hf_card : f.card = 3 := hC10.2.2.1 f hf
      obtain ⟨z, hz_f⟩ := Finset.card_pos.mp (by omega : 0 < f.card)
      obtain ⟨⟨t_neg, ht_neg, hf_neg, hσ_neg⟩, ⟨t_pos, ht_pos, hf_pos, hσ_pos⟩⟩ := hC18 f hf
      have hne_neg : (zhTetFinset t_neg ∩ X₀).Nonempty :=
        ⟨z, Finset.mem_inter.mpr ⟨hf_neg hz_f, hf_sub_X0 hz_f⟩⟩
      have hne_pos : (zhTetFinset t_pos ∩ X₀).Nonempty :=
        ⟨z, Finset.mem_inter.mpr ⟨hf_pos hz_f, hf_sub_X0 hz_f⟩⟩
      refine ⟨⟨fc1iMapTet4 Fin.castSucc t_neg, hTetFwd t_neg ht_neg hne_neg, ?_, ?_⟩,
              ⟨fc1iMapTet4 Fin.castSucc t_pos, hTetFwd t_pos ht_pos hne_pos, ?_, ?_⟩⟩
      · rw [hMapTetFinsetK']; exact Finset.image_subset_image hf_neg
      · intro u' hu'
        rw [hMapTetFinsetK'] at hu'
        change u' ∈ φ_f (zhTetFinset t_neg) \ φ_f f at hu'
        rw [← Finset.image_sdiff _ _ hInj_cast] at hu'
        rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
        dsimp [σ']; rw [Fin.lastCases_castSucc]; exact hσ_neg u hu
      · rw [hMapTetFinsetK']; exact Finset.image_subset_image hf_pos
      · intro u' hu'
        rw [hMapTetFinsetK'] at hu'
        change u' ∈ φ_f (zhTetFinset t_pos) \ φ_f f at hu'
        rw [← Finset.image_sdiff _ _ hInj_cast] at hu'
        rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
        dsimp [σ']; rw [Fin.lastCases_castSucc]; exact hσ_pos u hu
    have hState' : IsFC1SliceState W₁₁ t₀ K' ι' f_minus' X₀' σ' W' :=
      ⟨hC1', hC2', hC3', hC4', hC5', hC6', hC7', hC8', hC9',
       hC10', hSurfVerts', hC12', hC13', hC14', hC15', hC16', hC17', hC18',
       hW'_len, hW'_steps, hW'_cross⟩
    have hAdj_mem : ∀ x' y' : Fin (K.n + 1), fc1SurfAdj tris' x' y' → x' ∈ X₀' ∧ y' ∈ X₀' := by
      rintro x' y' ⟨f', hf', hx', hy'⟩
      have hf'_sub : f' ⊆ X₀' :=
        (Finset.mem_powersetCard.mp (Finset.mem_toList.mp (List.mem_filter.mp hf').1)).1
      exact ⟨hf'_sub hx', hf'_sub hy'⟩
    have hAdj_iff : ∀ a b : Fin K.n,
        fc1SurfAdj tris' (Fin.castSucc a) (Fin.castSucc b) ↔ fc1SurfAdj tris a b := by
      intro a b
      simp only [fc1SurfAdj, hPerm.mem_iff, List.mem_map]
      constructor
      · rintro ⟨_, ⟨f, hf, rfl⟩, ha, hb⟩
        exact ⟨f, hf, (hMem_φ f a).mp ha, (hMem_φ f b).mp hb⟩
      · rintro ⟨f, hf, ha, hb⟩
        exact ⟨φ_f f, ⟨f, hf, rfl⟩, (hMem_φ f a).mpr ha, (hMem_φ f b).mpr hb⟩
    have hRTG_bwd : ∀ {a b : Fin K.n},
        Relation.ReflTransGen (fc1SurfAdj tris) a b →
        Relation.ReflTransGen (fc1SurfAdj tris') (Fin.castSucc a) (Fin.castSucc b) := by
      intro a b h
      induction h with
      | refl => exact .refl
      | tail _ hab ih => exact ih.tail ((hAdj_iff _ _).mpr hab)
    have hRTG_fwd_aux : ∀ (a : Fin K.n) (y' : Fin (K.n + 1)),
        Relation.ReflTransGen (fc1SurfAdj tris') (Fin.castSucc a) y' →
        ∀ (b : Fin K.n), y' = Fin.castSucc b →
        Relation.ReflTransGen (fc1SurfAdj tris) a b := by
      intro a y' h
      induction h with
      | refl =>
        intro b hy
        exact Fin.castSucc_inj.mp hy.symm ▸ .refl
      | @tail z' w' _ hzw ih =>
        intro b hw
        obtain ⟨hz'_X0, _⟩ := hAdj_mem z' w' hzw
        rcases Finset.mem_image.mp hz'_X0 with ⟨z, _, rfl⟩
        rw [hw] at hzw
        exact (ih z rfl).tail ((hAdj_iff z b).mp hzw)
    have hCompVertsEq : ∀ v : Fin K.n,
        fc1CompVerts K' X₀' (Fin.castSucc v) = φ_f (fc1CompVerts K X₀ v) := by
      intro v
      ext u'
      simp only [fc1CompVerts, Finset.mem_filter, φ_f, Finset.mem_image]
      constructor
      · rintro ⟨hu'_X0, hrel'⟩
        rcases Finset.mem_image.mp hu'_X0 with ⟨u, hu_X0, rfl⟩
        exact ⟨u, ⟨hu_X0, hRTG_fwd_aux v _ hrel' u rfl⟩, rfl⟩
      · rintro ⟨u, ⟨hu_X0, hrel⟩, rfl⟩
        exact ⟨Finset.mem_image_of_mem _ hu_X0, hRTG_bwd hrel⟩
    have hSurfCompsEq : fc1SurfComps K' X₀' = (fc1SurfComps K X₀).image φ_f := by
      ext C'
      simp only [fc1SurfComps, Finset.mem_image]
      constructor
      · rintro ⟨v', hv', rfl⟩
        rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
        exact ⟨fc1CompVerts K X₀ v, ⟨v, hv, rfl⟩, (hCompVertsEq v).symm⟩
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨Fin.castSucc v, Finset.mem_image_of_mem _ hv, hCompVertsEq v⟩
    have hPermTrisC : ∀ C : Finset (Fin K.n),
        List.Perm (tris'.filter (fun f' => decide (f' ⊆ φ_f C)))
          ((tris.filter (fun f => decide (f ⊆ C))).map φ_f) := by
      intro C
      have hP1 := hPerm.filter (fun f' => decide (f' ⊆ φ_f C))
      rw [List.filter_map] at hP1
      have hPredC : ((fun f' => decide (f' ⊆ φ_f C)) ∘ φ_f) = (fun f => decide (f ⊆ C)) := by
        funext f; simp [Function.comp, hSub_φ]
      rwa [hPredC] at hP1
    have hCompGenusEq : ∀ C : Finset (Fin K.n),
        fc1CompGenus K' X₀' (φ_f C) = fc1CompGenus K X₀ C := by
      intro C
      dsimp only [fc1CompGenus]
      have hPC := hPermTrisC C
      have hLenEq : ((fc1SurfTris K' X₀').filter (fun f' => decide (f' ⊆ φ_f C))).length =
          ((fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C))).length := by
        change (tris'.filter _).length = (tris.filter _).length
        rw [hPC.length_eq, List.length_map]
      have hEdgesCardEq :
          (surf2Edges K'.n ((fc1SurfTris K' X₀').filter (fun f' => decide (f' ⊆ φ_f C)))).card =
          (surf2Edges K.n ((fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C)))).card := by
        change (surf2Edges (K.n + 1) (tris'.filter _)).card = (surf2Edges K.n (tris.filter _)).card
        rw [hPermEdges _ _ hPC, Finset.card_image_of_injective _ hInj_φ]
      have hCardC : (φ_f C).card = C.card := Finset.card_image_of_injective C hInj_cast
      rw [hCardC, hEdgesCardEq, hLenEq]
    have hGenusSqEq : fc1GenusSqSum K' X₀' = fc1GenusSqSum K X₀ := by
      unfold fc1GenusSqSum
      rw [hSurfCompsEq, Finset.sum_image (fun C₁ _ C₂ _ h => hInj_φ h)]
      exact Finset.sum_congr rfl fun C _ => by rw [hCompGenusEq C]
    have hComp' : HasFC1CompressibleComp W₁₁ K' ι' X₀' := by
      obtain ⟨C, hC_mem, γ, hCont_γ, hLoop_γ, hMaps_γ, hNotNull_γ, hNullW_γ⟩ := hComp
      have hCont_E : Continuous E_cast := by
        refine continuous_pi (fun j => Fin.lastCases ?_ (fun i => ?_) j)
        · simp only [E_cast, Fin.lastCases_last]; exact continuous_const
        · simp only [E_cast, Fin.lastCases_castSucc]; exact continuous_apply i
      have hCont_P : Continuous P_cast :=
        continuous_pi (fun i => continuous_apply (Fin.castSucc i))
      have hPE : ∀ w : Fin K.n → ℝ, P_cast (E_cast w) = w := by
        intro w; funext i; simp [P_cast, E_cast, Fin.lastCases_castSucc]
      have hιE : ∀ w : Fin K.n → ℝ, ι' (E_cast w) = ι_K w := by
        intro w
        have hlast : E_cast w (Fin.last K.n) = 0 := by simp [E_cast, Fin.lastCases_last]
        rw [hι_P (E_cast w) hlast, hPE w]
      let trisC := tris.filter (fun f => decide (f ⊆ C))
      let trisC' := tris'.filter (fun f' => decide (f' ⊆ φ_f C))
      let S_C := surf2Carrier K.n trisC
      let S_C' := surf2Carrier K'.n trisC'
      have hPC := hPermTrisC C
      have hMaps_E : Set.MapsTo E_cast S_C S_C' := by
        rintro w ⟨f, hf_C, hw_nn, hw_sum, hw_supp⟩
        refine ⟨φ_f f, hPC.mem_iff.mpr (List.mem_map_of_mem hf_C), ?_, ?_, ?_⟩
        · intro j
          refine Fin.lastCases ?_ (fun i => ?_) j
          · simp [E_cast, Fin.lastCases_last]
          · simp [E_cast, Fin.lastCases_castSucc, hw_nn i]
        · change ∑ j : Fin (K.n + 1), E_cast w j = 1
          rw [Fin.sum_univ_castSucc]
          simp [E_cast, Fin.lastCases_castSucc, Fin.lastCases_last, hw_sum]
        · intro j
          refine Fin.lastCases ?_ (fun i => ?_) j
          · intro _; simp [E_cast, Fin.lastCases_last]
          · intro hj
            simp only [E_cast, Fin.lastCases_castSucc]
            exact hw_supp i (fun hif => hj (Finset.mem_image_of_mem _ hif))
      have hMaps_P : Set.MapsTo P_cast S_C' S_C := by
        rintro w' ⟨f', hf'_C', hw'_nn, hw'_sum, hw'_supp⟩
        rcases List.mem_map.mp (hPC.mem_iff.mp hf'_C') with ⟨f, hf_C, rfl⟩
        have hw'_last : w' (Fin.last K.n) = 0 := hw'_supp (Fin.last K.n) (hLast_not_φ f)
        refine ⟨f, hf_C, fun i => hw'_nn (Fin.castSucc i), ?_, fun i hi => ?_⟩
        · change ∑ j : Fin (K.n + 1), w' j = 1 at hw'_sum
          rw [Fin.sum_univ_castSucc, hw'_last, add_zero] at hw'_sum
          exact hw'_sum
        · exact hw'_supp (Fin.castSucc i) (fun h => hi ((hMem_φ f i).mp h))
      refine ⟨φ_f C, ?_, E_cast ∘ γ, hCont_E.comp_continuousOn hCont_γ,
        congrArg E_cast hLoop_γ, hMaps_E.comp hMaps_γ, ?_, ?_⟩
      · rw [hSurfCompsEq]; exact Finset.mem_image_of_mem φ_f hC_mem
      · rintro ⟨H', p₀', hp₀', hCont_H', hMem_H', hPer_H', hEnds_H'⟩
        apply hNotNull_γ
        refine ⟨P_cast ∘ H', P_cast p₀', hMaps_P hp₀', hCont_P.comp_continuousOn hCont_H',
          fun s hs t ht => hMaps_P (hMem_H' s hs t ht),
          fun s hs => congrArg P_cast (hPer_H' s hs),
          fun t ht => ⟨?_, congrArg P_cast (hEnds_H' t ht).2⟩⟩
        change P_cast (H' (0, t)) = γ t
        rw [(hEnds_H' t ht).1]
        exact hPE (γ t)
      · have hCompEq : ι' ∘ (E_cast ∘ γ) = ι_K ∘ γ := by
          funext t; exact hιE (γ t)
        rwa [hCompEq]
    exact ⟨hState', hComp', hGenusSqEq⟩
  
  have hThreeSweep :
      FC1iMidBisectSpec →
      ∀ (W₁₁ M₀ : ZHCombMan3)
        (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
        (ι₀ : (Fin M₀.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (f_minus₀ : Finset (Fin M₀.n))
        (P : ∀ (M : ZHCombMan3), ((Fin M.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ)) → Finset (Fin M.n) → Prop),
        IsFC1iManifoldShell W₁₁ t₀ M₀ ι₀ f_minus₀ →
        P M₀ ι₀ f_minus₀ →
        (∀ u : Fin M₀.n, ∀ q ∈ zhTetFinset t₀, 0 ≤ (ι₀ (Pi.single u 1)) q) →
        (∀ v : Fin M₀.n, (∃ f : Finset (Fin M₀.n), M₀.isBdryFace f ∧ v ∈ f) →
          ∀ q ∈ zhTetFinset t₀, 3 / 16 ≤ (ι₀ (Pi.single v 1)) q) →
        (∀ (M : ZHCombMan3) (ι_M : (Fin M.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
           (f_M : Finset (Fin M.n)) (v₀ u₀ : Fin M.n),
          IsFC1iManifoldShell W₁₁ t₀ M ι_M f_M →
          P M ι_M f_M →
          (∃ f : Finset (Fin M.n), M.isBdryFace f ∧ v₀ ∈ f) →
          (∀ f : Finset (Fin M.n), M.isBdryFace f → u₀ ∉ f) →
          (∃ t ∈ M.tets, v₀ ∈ zhTetFinset t ∧ u₀ ∈ zhTetFinset t) →
          P (fc1iMidBisect M v₀ u₀) (fc1iMidIncl ι_M v₀ u₀) (f_M.image Fin.castSucc)) →
        ∃ (K₁ : ZHCombMan3)
          (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
          (f_minus₁ : Finset (Fin K₁.n)),
          IsFC1iManifoldShell W₁₁ t₀ K₁ ι₁ f_minus₁ ∧
          P K₁ ι₁ f_minus₁ ∧
          (∀ t ∈ K₁.tets,
            (∃ v ∈ zhTetFinset t, ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ v ∈ f) →
            ∀ z ∈ zhTetFinset t, ∀ q ∈ zhTetFinset t₀, 21 / 128 ≤ (ι₁ (Pi.single z 1)) q) := by
    intro hBisect W₁₁ M₀ t₀ ι₀ f_minus₀ P hShell₀ hP₀ hNonneg₀ hBdry₀ hP_step
    let isBV : ∀ (M : ZHCombMan3), Fin M.n → Prop := fun M v =>
      ∃ f : Finset (Fin M.n), M.isBdryFace f ∧ v ∈ f
    have hMapTetFinset : ∀ {m₁ m₂ : ℕ} (g : Fin m₁ → Fin m₂)
        (t : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁),
        zhTetFinset (fc1iMapTet4 g t) = (zhTetFinset t).image g := by
      intro m₁ m₂ g t
      ext z
      simp only [zhTetFinset, fc1iMapTet4, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨t.1, Or.inl rfl, rfl⟩
        · exact ⟨t.2.1, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨t.2.2.1, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
        · exact ⟨t.2.2.2, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
      · rintro ⟨x, rfl | rfl | rfl | rfl, rfl⟩ <;> simp
    have hBisectHelpers : ∀ (M : ZHCombMan3) (a b : Fin M.n),
        a ≠ b →
        let M' := fc1iMidBisect M a b
        (∀ f' : Finset (Fin (M.n + 1)),
          M'.isBdryFace f' ↔ ∃ f : Finset (Fin M.n), M.isBdryFace f ∧ f' = f.image Fin.castSucc) →
        (∀ i : Fin M.n, isBV M' (Fin.castSucc i) ↔ isBV M i) ∧
        ¬ isBV M' (Fin.last M.n) ∧
        (∀ τ ∈ M'.tets,
          ¬ (Fin.castSucc a ∈ zhTetFinset τ ∧ Fin.castSucc b ∈ zhTetFinset τ) ∧
          ∃ t ∈ M.tets, ∀ x : Fin M.n, Fin.castSucc x ∈ zhTetFinset τ → x ∈ zhTetFinset t) := by
      intro M a b hab _M'_orig hBdryIff
      let tetsM' : List (Fin (M.n + 1) × Fin (M.n + 1) × Fin (M.n + 1) × Fin (M.n + 1)) :=
        (fc1iMidBisect M a b).tets
      let M' : ZHCombMan3 := { n := M.n + 1, tets := tetsM' }
      change ∀ f' : Finset (Fin (M.n + 1)),
        M'.isBdryFace f' ↔ ∃ f : Finset (Fin M.n), M.isBdryFace f ∧ f' = f.image Fin.castSucc at hBdryIff
      change (∀ i : Fin M.n, isBV M' (Fin.castSucc i) ↔ isBV M i) ∧
        ¬ isBV M' (Fin.last M.n) ∧
        (∀ τ ∈ M'.tets,
          ¬ (Fin.castSucc a ∈ zhTetFinset τ ∧ Fin.castSucc b ∈ zhTetFinset τ) ∧
          ∃ t ∈ M.tets, ∀ x : Fin M.n, Fin.castSucc x ∈ zhTetFinset τ → x ∈ zhTetFinset t)
      refine ⟨?_, ?_, ?_⟩
      · intro i
        constructor
        · rintro ⟨f', hf', hi'⟩
          obtain ⟨f, hf, rfl⟩ := (hBdryIff f').mp hf'
          rcases Finset.mem_image.mp hi' with ⟨j, hj, hji⟩
          exact ⟨f, hf, Fin.castSucc_inj.mp hji ▸ hj⟩
        · rintro ⟨f, hf, hi⟩
          exact ⟨f.image Fin.castSucc, (hBdryIff _).mpr ⟨f, hf, rfl⟩, Finset.mem_image_of_mem _ hi⟩
      · rintro ⟨f', hf', hlast⟩
        obtain ⟨f, _, rfl⟩ := (hBdryIff f').mp hf'
        rcases Finset.mem_image.mp hlast with ⟨j, _, hj⟩
        exact Fin.castSucc_ne_last j hj
      · intro τ hτ
        dsimp [M', tetsM', fc1iMidBisect] at hτ
        rcases List.mem_flatMap.mp hτ with ⟨t, ht, hτ_in⟩
        by_cases hab_t : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t
        · simp only [hab_t, and_self, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hτ_in
          rcases hτ_in with rfl | rfl
          · refine ⟨?_, t, ht, ?_⟩
            · rintro ⟨_, hb_in⟩
              rw [hMapTetFinset] at hb_in
              rcases Finset.mem_image.mp hb_in with ⟨w, _, hw⟩
              dsimp [fc1iRepVert] at hw
              split_ifs at hw with hwb
              · exact Fin.castSucc_ne_last b hw.symm
              · exact hwb (Fin.castSucc_inj.mp hw)
            · intro x hx
              rw [hMapTetFinset] at hx
              rcases Finset.mem_image.mp hx with ⟨w, hw_t, hw⟩
              dsimp [fc1iRepVert] at hw
              split_ifs at hw with hwb
              · exact absurd hw.symm (Fin.castSucc_ne_last x)
              · exact Fin.castSucc_inj.mp hw ▸ hw_t
          · refine ⟨?_, t, ht, ?_⟩
            · rintro ⟨ha_in, _⟩
              rw [hMapTetFinset] at ha_in
              rcases Finset.mem_image.mp ha_in with ⟨w, _, hw⟩
              dsimp [fc1iRepVert] at hw
              split_ifs at hw with hwa
              · exact Fin.castSucc_ne_last a hw.symm
              · exact hwa (Fin.castSucc_inj.mp hw)
            · intro x hx
              rw [hMapTetFinset] at hx
              rcases Finset.mem_image.mp hx with ⟨w, hw_t, hw⟩
              dsimp [fc1iRepVert] at hw
              split_ifs at hw with hwa
              · exact absurd hw.symm (Fin.castSucc_ne_last x)
              · exact Fin.castSucc_inj.mp hw ▸ hw_t
        · simp only [hab_t, ↓reduceIte, List.mem_singleton] at hτ_in
          subst hτ_in
          refine ⟨?_, t, ht, ?_⟩
          · rintro ⟨ha_in, hb_in⟩
            rw [hMapTetFinset] at ha_in hb_in
            rcases Finset.mem_image.mp ha_in with ⟨wa, hwa_t, hwa⟩
            rcases Finset.mem_image.mp hb_in with ⟨wb, hwb_t, hwb⟩
            exact hab_t ⟨Fin.castSucc_inj.mp hwa ▸ hwa_t, Fin.castSucc_inj.mp hwb ▸ hwb_t⟩
          · intro x hx
            rw [hMapTetFinset] at hx
            rcases Finset.mem_image.mp hx with ⟨w, hw_t, hw⟩
            exact Fin.castSucc_inj.mp hw ▸ hw_t
    let E_slow : ℝ → ∀ (M : ZHCombMan3), ((Fin M.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ)) →
        Finset (Fin M.n × Fin M.n) := fun β' M ι_M =>
      Finset.univ.filter (fun p =>
        (∃ t ∈ M.tets, p.1 ∈ zhTetFinset t ∧ p.2 ∈ zhTetFinset t) ∧
        isBV M p.1 ∧
        ¬ isBV M p.2 ∧
        ¬ (∀ q ∈ zhTetFinset t₀, β' ≤ (ι_M (Pi.single p.2 1)) q))
    have hSweep : ∀ (β : ℝ), β ≤ 3 / 16 →
        let β' := (3 / 16 + β) / 2
        ∀ (k : ℕ) (M : ZHCombMan3) (ι_M : (Fin M.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
          (f_M : Finset (Fin M.n)),
          (E_slow β' M ι_M).card = k →
          IsFC1iManifoldShell W₁₁ t₀ M ι_M f_M →
          P M ι_M f_M →
          (∀ v : Fin M.n, isBV M v → ∀ q ∈ zhTetFinset t₀, 3 / 16 ≤ (ι_M (Pi.single v 1)) q) →
          (∀ t ∈ M.tets, (∃ v ∈ zhTetFinset t, isBV M v) →
            ∀ u ∈ zhTetFinset t, ¬ isBV M u →
            ∀ q ∈ zhTetFinset t₀, β ≤ (ι_M (Pi.single u 1)) q) →
          ∃ (M_r : ZHCombMan3) (ι_r : (Fin M_r.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
            (f_r : Finset (Fin M_r.n)),
            IsFC1iManifoldShell W₁₁ t₀ M_r ι_r f_r ∧
            P M_r ι_r f_r ∧
            (∀ v : Fin M_r.n, isBV M_r v → ∀ q ∈ zhTetFinset t₀, 3 / 16 ≤ (ι_r (Pi.single v 1)) q) ∧
            (∀ t ∈ M_r.tets, (∃ v ∈ zhTetFinset t, isBV M_r v) →
              ∀ u ∈ zhTetFinset t, ¬ isBV M_r u →
              ∀ q ∈ zhTetFinset t₀, β' ≤ (ι_r (Pi.single u 1)) q) := by
      intro β hβ_hi β' k
      have hβ_le_β' : β ≤ β' := by dsimp [β']; linarith
      refine Nat.strongRecOn k (fun k ih M ι_M f_M hk hShell hP hI3 hI4 => ?_)
      by_cases hne : (E_slow β' M ι_M).Nonempty
      · obtain ⟨⟨v₀, u₀⟩, hmem⟩ := hne
        obtain ⟨hEdge, hv₀, hu₀, _⟩ := (Finset.mem_filter.mp hmem).2
        have hu₀' : ∀ f : Finset (Fin M.n), M.isBdryFace f → u₀ ∉ f :=
          fun f hf huf => hu₀ ⟨f, hf, huf⟩
        have hv₀_ne : v₀ ≠ u₀ := fun h => hu₀ (h ▸ hv₀)
        have hNotBdry : ∀ f : Finset (Fin M.n), M.isBdryFace f → ¬ (v₀ ∈ f ∧ u₀ ∈ f) :=
          fun f hf ⟨_, huf⟩ => hu₀ ⟨f, hf, huf⟩
        obtain ⟨hShell', hBdryIff, hInclOld, hInclMid⟩ :=
          hBisect W₁₁ t₀ M ι_M f_M v₀ u₀ hShell hv₀_ne hEdge hNotBdry
        let M' := fc1iMidBisect M v₀ u₀
        let ι' := fc1iMidIncl ι_M v₀ u₀
        let f_M' := f_M.image Fin.castSucc
        have hP' : P M' ι' f_M' := hP_step M ι_M f_M v₀ u₀ hShell hP hv₀ hu₀' hEdge
        obtain ⟨hBVIff, hBVLast, hTetProps⟩ := hBisectHelpers M v₀ u₀ hv₀_ne hBdryIff
        have hI3' : ∀ v' : Fin M'.n, isBV M' v' →
            ∀ q ∈ zhTetFinset t₀, 3 / 16 ≤ (ι' (Pi.single v' 1)) q := by
          intro v'
          refine Fin.lastCases ?_ (fun v => ?_) v'
          · intro hbv; exact absurd hbv hBVLast
          · intro hbv q hq
            have hbv_v : isBV M v := (hBVIff v).mp hbv
            change 3 / 16 ≤ (fc1iMidIncl ι_M v₀ u₀ (Pi.single (Fin.castSucc v) 1)) q
            rw [hInclOld v]
            exact hI3 v hbv_v q hq
        have hMid : ∀ q ∈ zhTetFinset t₀, β' ≤ (ι' (Pi.single (Fin.last M.n) 1)) q := by
          intro q hq
          obtain ⟨t_e, ht_e, hv₀_te, hu₀_te⟩ := hEdge
          have h1 : 3 / 16 ≤ (ι_M (Pi.single v₀ 1)) q := hI3 v₀ hv₀ q hq
          have h2 : β ≤ (ι_M (Pi.single u₀ 1)) q := hI4 t_e ht_e ⟨v₀, hv₀_te, hv₀⟩ u₀ hu₀_te hu₀ q hq
          change β' ≤ (fc1iMidIncl ι_M v₀ u₀ (Pi.single (Fin.last M.n) 1)) q
          rw [hInclMid]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          dsimp [β']
          linarith
        have hI4' : ∀ τ ∈ M'.tets, (∃ v' ∈ zhTetFinset τ, isBV M' v') →
            ∀ u' ∈ zhTetFinset τ, ¬ isBV M' u' →
            ∀ q ∈ zhTetFinset t₀, β ≤ (ι' (Pi.single u' 1)) q := by
          rintro τ hτ ⟨v', hv'_τ, hv'_bv⟩ u' hu'_τ hu'_nbv q hq
          obtain ⟨_, t, ht, hOld_τ⟩ := hTetProps τ hτ
          have hv_ex : ∃ v ∈ zhTetFinset t, isBV M v := by
            revert hv'_τ hv'_bv
            refine Fin.lastCases ?_ (fun v hv_τ hv_bv => ?_) v'
            · intro _ hbv; exact absurd hbv hBVLast
            · exact ⟨v, hOld_τ v hv_τ, (hBVIff v).mp hv_bv⟩
          revert hu'_τ hu'_nbv
          refine Fin.lastCases ?_ (fun u hu_τ hu_nbv => ?_) u'
          · intro _ _
            exact le_trans hβ_le_β' (hMid q hq)
          · have hu_nbv_M : ¬ isBV M u := fun h => hu_nbv ((hBVIff u).mpr h)
            change β ≤ (fc1iMidIncl ι_M v₀ u₀ (Pi.single (Fin.castSucc u) 1)) q
            rw [hInclOld u]
            exact hI4 t ht hv_ex u (hOld_τ u hu_τ) hu_nbv_M q hq
        have hCardLt : (E_slow β' M' ι').card < k := by
          let embP : Fin M.n × Fin M.n → Fin M'.n × Fin M'.n :=
            fun p => (Fin.castSucc p.1, Fin.castSucc p.2)
          have hembP_inj : Function.Injective embP := by
            rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
            rcases Prod.mk.inj h with ⟨h1, h2⟩
            exact Prod.ext (Fin.castSucc_inj.mp h1) (Fin.castSucc_inj.mp h2)
          have hSub : E_slow β' M' ι' ⊆ ((E_slow β' M ι_M).erase (v₀, u₀)).image embP := by
            rintro ⟨v', u'⟩ hp'
            obtain ⟨⟨τ, hτ, hv'_τ, hu'_τ⟩, hv'_bv, hu'_nbv, hNot_u'⟩ := (Finset.mem_filter.mp hp').2
            obtain ⟨hKill_τ, t, ht, hOld_τ⟩ := hTetProps τ hτ
            have hv_eq : ∃ v : Fin M.n, v' = Fin.castSucc v := by
              revert hv'_bv
              refine Fin.lastCases (fun hbv => absurd hbv hBVLast) (fun v _ => ⟨v, rfl⟩) v'
            have hu_eq : ∃ u : Fin M.n, u' = Fin.castSucc u := by
              revert hNot_u'
              refine Fin.lastCases (fun hNot => absurd hMid hNot) (fun u _ => ⟨u, rfl⟩) u'
            obtain ⟨v, rfl⟩ := hv_eq
            obtain ⟨u, rfl⟩ := hu_eq
            have hne_pair : (v, u) ≠ (v₀, u₀) := by
              intro heq
              rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
              exact hKill_τ ⟨hv'_τ, hu'_τ⟩
            have hNot_u : ¬ (∀ q ∈ zhTetFinset t₀, β' ≤ (ι_M (Pi.single u 1)) q) := by
              intro hall; apply hNot_u'; intro q hq
              change β' ≤ (fc1iMidIncl ι_M v₀ u₀ (Pi.single (Fin.castSucc u) 1)) q
              rw [hInclOld u]
              exact hall q hq
            refine Finset.mem_image.mpr ⟨(v, u), Finset.mem_erase.mpr ⟨hne_pair, ?_⟩, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ⟨t, ht, hOld_τ v hv'_τ, hOld_τ u hu'_τ⟩,
              (hBVIff v).mp hv'_bv,
              fun h => hu'_nbv ((hBVIff u).mpr h),
              hNot_u⟩
          rw [← hk]
          calc (E_slow β' M' ι').card
              ≤ (((E_slow β' M ι_M).erase (v₀, u₀)).image embP).card := Finset.card_le_card hSub
            _ = ((E_slow β' M ι_M).erase (v₀, u₀)).card := Finset.card_image_of_injective _ hembP_inj
            _ < (E_slow β' M ι_M).card := Finset.card_erase_lt_of_mem hmem
        exact ih (E_slow β' M' ι').card hCardLt M' ι' f_M' rfl hShell' hP' hI3' hI4'
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        refine ⟨M, ι_M, f_M, hShell, hP, hI3, ?_⟩
        rintro t ht ⟨v, hv_t, hv_bv⟩ u hu_t hu_nbv
        by_contra hNot
        have hmem : (v, u) ∈ E_slow β' M ι_M :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨t, ht, hv_t, hu_t⟩, hv_bv, hu_nbv, hNot⟩
        rw [hne] at hmem
        exact Finset.notMem_empty _ hmem
    obtain ⟨M₁, ι₁', f₁', hShell₁, hP₁, hI3₁, hI4₁⟩ :=
      hSweep 0 (by norm_num) _ M₀ ι₀ f_minus₀ rfl hShell₀ hP₀ hBdry₀
        (fun t _ _ u _ _ q hq => hNonneg₀ u q hq)
    have hI4₁' : ∀ t ∈ M₁.tets, (∃ v ∈ zhTetFinset t, isBV M₁ v) →
        ∀ u ∈ zhTetFinset t, ¬ isBV M₁ u →
        ∀ q ∈ zhTetFinset t₀, 3 / 32 ≤ (ι₁' (Pi.single u 1)) q := by
      intro t ht hv u hu hnbv q hq
      have h := hI4₁ t ht hv u hu hnbv q hq
      linarith
    obtain ⟨M₂, ι₂', f₂', hShell₂, hP₂, hI3₂, hI4₂⟩ :=
      hSweep (3 / 32) (by norm_num) _ M₁ ι₁' f₁' rfl hShell₁ hP₁ hI3₁ hI4₁'
    have hI4₂' : ∀ t ∈ M₂.tets, (∃ v ∈ zhTetFinset t, isBV M₂ v) →
        ∀ u ∈ zhTetFinset t, ¬ isBV M₂ u →
        ∀ q ∈ zhTetFinset t₀, 9 / 64 ≤ (ι₂' (Pi.single u 1)) q := by
      intro t ht hv u hu hnbv q hq
      have h := hI4₂ t ht hv u hu hnbv q hq
      linarith
    obtain ⟨K₁, ι₁, f_minus₁, hShell₃, hP₃, hI3₃, hI4₃⟩ :=
      hSweep (9 / 64) (by norm_num) _ M₂ ι₂' f₂' rfl hShell₂ hP₂ hI3₂ hI4₂'
    refine ⟨K₁, ι₁, f_minus₁, hShell₃, hP₃, ?_⟩
    intro t ht hv_ex z hz_t q hq
    by_cases hbz : isBV K₁ z
    · have h := hI3₃ z hbz q hq
      linarith
    · have h := hI4₃ t ht hv_ex z hz_t hbz q hq
      linarith
  
  intro hBisect W₁₁ t₀ K₀ ι_K₀ f_minus_K₀ X₀_init σ_init W_init hMan _hBdryEmpty ht₀ hState₀ hComp₀
  have hShell₀ : IsFC1iManifoldShell W₁₁ t₀ K₀ ι_K₀ f_minus_K₀ := by
    have hCopy := hState₀
    rcases hCopy with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  obtain ⟨hNonneg₀, hBdry₀, _⟩ := hHomTet W₁₁ K₀ t₀ ι_K₀ f_minus_K₀ hMan ht₀ hShell₀
  let P : ∀ (M : ZHCombMan3), ((Fin M.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ)) → Finset (Fin M.n) → Prop :=
    fun M ι_M f_M =>
      ∃ (X_M : Finset (Fin M.n)) (σ_M : Fin M.n → ℤ) (W_M : List (Fin M.n)),
        IsFC1SliceState W₁₁ t₀ M ι_M f_M X_M σ_M W_M ∧
        HasFC1CompressibleComp W₁₁ M ι_M X_M ∧
        fc1GenusSqSum M X_M = fc1GenusSqSum K₀ X₀_init
  have hP₀ : P K₀ ι_K₀ f_minus_K₀ := ⟨X₀_init, σ_init, W_init, hState₀, hComp₀, rfl⟩
  have hP_step : ∀ (M : ZHCombMan3) (ι_M : (Fin M.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_M : Finset (Fin M.n)) (v₀ u₀ : Fin M.n),
      IsFC1iManifoldShell W₁₁ t₀ M ι_M f_M →
      P M ι_M f_M →
      (∃ f : Finset (Fin M.n), M.isBdryFace f ∧ v₀ ∈ f) →
      (∀ f : Finset (Fin M.n), M.isBdryFace f → u₀ ∉ f) →
      (∃ t ∈ M.tets, v₀ ∈ zhTetFinset t ∧ u₀ ∈ zhTetFinset t) →
      P (fc1iMidBisect M v₀ u₀) (fc1iMidIncl ι_M v₀ u₀) (f_M.image Fin.castSucc) := by
    intro M ι_M f_M v₀ u₀ _hShell_M hPM hv₀ hu₀ hEdge
    obtain ⟨X_M, σ_M, W_M, hState_M, hComp_M, hGenus_M⟩ := hPM
    have hv₀_ne : v₀ ≠ u₀ := by
      rintro rfl; obtain ⟨f, hf, hvf⟩ := hv₀; exact hu₀ f hf hvf
    obtain ⟨t_e, ht_e, hv₀_te, hu₀_te⟩ := id hEdge
    obtain ⟨f_b, hf_b, hv₀_fb⟩ := id hv₀
    have hStateCopy := hState_M
    rcases hStateCopy with
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hC14_M, _, _, _, _, hLen_M, hSteps_M, hCross_M⟩
    have hv₀_notX : v₀ ∉ X_M := fun hvX =>
      (hC14_M t_e ht_e ⟨v₀, Finset.mem_inter.mpr ⟨hv₀_te, hvX⟩⟩).2 v₀ hv₀_te f_b hf_b hv₀_fb
    have hu₀_notX : u₀ ∉ X_M := fun huX =>
      (hC14_M t_e ht_e ⟨u₀, Finset.mem_inter.mpr ⟨hu₀_te, huX⟩⟩).2 v₀ hv₀_te f_b hf_b hv₀_fb
    obtain ⟨W', hW'_len, hW'_steps, hW'_cross⟩ :=
      hWalkReroute M X_M σ_M W_M v₀ u₀ hv₀_ne hv₀_notX hu₀_notX hEdge hLen_M hSteps_M hCross_M
    obtain ⟨hState', hComp', hGenus'⟩ :=
      hSurfInv hBisect W₁₁ t₀ M ι_M f_M X_M σ_M W_M v₀ u₀ W'
        hState_M hComp_M hv₀ hu₀ hEdge hW'_len hW'_steps hW'_cross
    let X_M' : Finset (Fin (M.n + 1)) := X_M.image Fin.castSucc
    let σ_M' : Fin (M.n + 1) → ℤ := Fin.lastCases (1 : ℤ) σ_M
    exact ⟨X_M', σ_M', W', hState', hComp', hGenus'.trans hGenus_M⟩
  obtain ⟨K₁, ι₁, f_minus₁, hShell₁, hPK₁, hAll21⟩ :=
    hThreeSweep hBisect W₁₁ K₀ t₀ ι_K₀ f_minus_K₀ P hShell₀ hP₀ hNonneg₀ hBdry₀ hP_step
  obtain ⟨X₀₁, σ₁, W₁, hState₁, hComp₁, hGenus₁⟩ := hPK₁
  obtain ⟨_, _, hStarBound₁⟩ := hHomTet W₁₁ K₁ t₀ ι₁ f_minus₁ hMan ht₀ hShell₁
  have hIsolated₁ : FC1SBdryStarIsolated W₁₁ t₀ K₁ ι₁ :=
    fun t ht hv_ex => hStarBound₁ t ht (hAll21 t ht hv_ex)
  exact ⟨K₁, ι₁, f_minus₁, X₀₁, σ₁, W₁, hState₁, hComp₁, hGenus₁, hIsolated₁⟩

