import ChallengeDeps
import Mathlib
import Submission.Defs.PiccirilloComputation.Part01

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem kh_homotopy_cat_foundations : TrieAndFracSpec → BipartiteCobordismSpec → KhHomotopyCatSpec :=
by
  intro _hTF hCob
  have hSubBip := hCob.2.1
  let mOf (T : KhTangleComplex) (h : ℤ) (i : ℕ) : KhMatching :=
    ((khGetObjs T h).getD i ([], 0)).1
  let qOf (T : KhTangleComplex) (h : ℤ) (i : ℕ) : ℤ :=
    ((khGetObjs T h).getD i ([], 0)).2

  have h_list_sum_range : ∀ (N : ℕ) (φ : ℕ → ℚ),
      ((List.range N).map φ).sum = ∑ k ∈ Finset.range N, φ k := by
    intro N φ
    induction N with
    | zero => simp
    | succ N ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
        simp

  let wt (M0 : KhMatching) (m01 : ℕ) (M1 : KhMatching) (m12 : ℕ)
      (M2 : KhMatching) (m02 : ℕ) : ℚ :=
    (((khComposeBasis M0 m01 M1 m12 M2).filter (fun p => Nat.beq p.1 m02)).map
      (fun p => (p.2 : ℚ))).sum

  have h_cobCompQ_eq : ∀ (M0 M1 M2 : KhMatching) (f g : ℕ → ℚ) (m02 : ℕ),
      cobCompQ M0 M1 M2 f g m02 =
        ∑ m01 ∈ Finset.range (1 <<< (khCyclesOfMatchings M0 M1).length),
          ∑ m12 ∈ Finset.range (1 <<< (khCyclesOfMatchings M1 M2).length),
            f m01 * g m12 * wt M0 m01 M1 m12 M2 m02 := by
    intro M0 M1 M2 f g m02
    unfold cobCompQ
    rw [h_list_sum_range]
    refine Finset.sum_congr rfl (fun m01 _ => ?_)
    exact h_list_sum_range _ _

  have h_comp_zero_left : ∀ (M0 M1 M2 : KhMatching) (g : ℕ → ℚ) (m : ℕ),
      cobCompQ M0 M1 M2 (fun _ => 0) g m = 0 := by
    intro M0 M1 M2 g m
    simp only [h_cobCompQ_eq, zero_mul, Finset.sum_const_zero]

  have h_comp_zero_right : ∀ (M0 M1 M2 : KhMatching) (f : ℕ → ℚ) (m : ℕ),
      cobCompQ M0 M1 M2 f (fun _ => 0) m = 0 := by
    intro M0 M1 M2 f m
    simp only [h_cobCompQ_eq, mul_zero, zero_mul, Finset.sum_const_zero]

  have h_comp_zero_right_fn : ∀ (M0 M1 M2 : KhMatching) (f : ℕ → ℚ),
      cobCompQ M0 M1 M2 f (fun _ => 0) = fun _ => 0 :=
    fun M0 M1 M2 f => funext (h_comp_zero_right M0 M1 M2 f)

  have h_comp_add_left : ∀ (M0 M1 M2 : KhMatching) (f₁ f₂ g : ℕ → ℚ) (m : ℕ),
      cobCompQ M0 M1 M2 (fun x => f₁ x + f₂ x) g m =
        cobCompQ M0 M1 M2 f₁ g m + cobCompQ M0 M1 M2 f₂ g m := by
    intro M0 M1 M2 f₁ f₂ g m
    simp only [h_cobCompQ_eq]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun m01 _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun m12 _ => ?_)
    ring

  have h_comp_add_right : ∀ (M0 M1 M2 : KhMatching) (f g₁ g₂ : ℕ → ℚ) (m : ℕ),
      cobCompQ M0 M1 M2 f (fun x => g₁ x + g₂ x) m =
        cobCompQ M0 M1 M2 f g₁ m + cobCompQ M0 M1 M2 f g₂ m := by
    intro M0 M1 M2 f g₁ g₂ m
    simp only [h_cobCompQ_eq]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun m01 _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun m12 _ => ?_)
    ring

  have h_comp_add_right_fn : ∀ (M0 M1 M2 : KhMatching) (f g₁ g₂ : ℕ → ℚ),
      cobCompQ M0 M1 M2 f (fun x => g₁ x + g₂ x) =
        fun m => cobCompQ M0 M1 M2 f g₁ m + cobCompQ M0 M1 M2 f g₂ m :=
    fun M0 M1 M2 f g₁ g₂ => funext (h_comp_add_right M0 M1 M2 f g₁ g₂)

  have h_comp_sub_left : ∀ (M0 M1 M2 : KhMatching) (f₁ f₂ g : ℕ → ℚ) (m : ℕ),
      cobCompQ M0 M1 M2 (fun x => f₁ x - f₂ x) g m =
        cobCompQ M0 M1 M2 f₁ g m - cobCompQ M0 M1 M2 f₂ g m := by
    intro M0 M1 M2 f₁ f₂ g m
    simp only [h_cobCompQ_eq]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun m01 _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun m12 _ => ?_)
    ring

  have h_comp_sub_right : ∀ (M0 M1 M2 : KhMatching) (f g₁ g₂ : ℕ → ℚ) (m : ℕ),
      cobCompQ M0 M1 M2 f (fun x => g₁ x - g₂ x) m =
        cobCompQ M0 M1 M2 f g₁ m - cobCompQ M0 M1 M2 f g₂ m := by
    intro M0 M1 M2 f g₁ g₂ m
    simp only [h_cobCompQ_eq]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun m01 _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun m12 _ => ?_)
    ring

  have h_comp_sub_right_fn : ∀ (M0 M1 M2 : KhMatching) (f g₁ g₂ : ℕ → ℚ),
      cobCompQ M0 M1 M2 f (fun x => g₁ x - g₂ x) =
        fun m => cobCompQ M0 M1 M2 f g₁ m - cobCompQ M0 M1 M2 f g₂ m :=
    fun M0 M1 M2 f g₁ g₂ => funext (h_comp_sub_right M0 M1 M2 f g₁ g₂)

  have h_comp_sum_left : ∀ (M0 M1 M2 : KhMatching) (s : Finset ℕ)
      (Φ : ℕ → ℕ → ℚ) (g : ℕ → ℚ) (m : ℕ),
      cobCompQ M0 M1 M2 (fun x => ∑ a ∈ s, Φ a x) g m =
        ∑ a ∈ s, cobCompQ M0 M1 M2 (Φ a) g m := by
    intro M0 M1 M2 s Φ g m
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact h_comp_zero_left M0 M1 M2 g m
    | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        rw [h_comp_add_left, ih]

  have h_comp_sum_right : ∀ (M0 M1 M2 : KhMatching) (f : ℕ → ℚ) (s : Finset ℕ)
      (Ψ : ℕ → ℕ → ℚ) (m : ℕ),
      cobCompQ M0 M1 M2 f (fun x => ∑ b ∈ s, Ψ b x) m =
        ∑ b ∈ s, cobCompQ M0 M1 M2 f (Ψ b) m := by
    intro M0 M1 M2 f s Ψ m
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact h_comp_zero_right M0 M1 M2 f m
    | @insert b s hb ih =>
        simp only [Finset.sum_insert hb]
        rw [h_comp_add_right, ih]

  have h_comp_sum_left_fn : ∀ (M0 M1 M2 : KhMatching) (s : Finset ℕ)
      (Φ : ℕ → ℕ → ℚ) (g : ℕ → ℚ),
      cobCompQ M0 M1 M2 (fun x => ∑ a ∈ s, Φ a x) g =
        fun m => ∑ a ∈ s, cobCompQ M0 M1 M2 (Φ a) g m :=
    fun M0 M1 M2 s Φ g => funext (h_comp_sum_left M0 M1 M2 s Φ g)

  have h_comp_sum_right_fn : ∀ (M0 M1 M2 : KhMatching) (f : ℕ → ℚ) (s : Finset ℕ)
      (Ψ : ℕ → ℕ → ℚ),
      cobCompQ M0 M1 M2 f (fun x => ∑ b ∈ s, Ψ b x) =
        fun m => ∑ b ∈ s, cobCompQ M0 M1 M2 f (Ψ b) m :=
    fun M0 M1 M2 f s Ψ => funext (h_comp_sum_right M0 M1 M2 f s Ψ)

  have h_deg_zero : ∀ (B : List ℕ) (M0 M1 : KhMatching) (q0 q1 : ℤ),
      IsDegZeroCob B M0 M1 q0 q1 (fun _ => 0) := by
    intro B M0 M1 q0 q1 m hm
    exact absurd rfl hm

  have h_deg_add : ∀ (B : List ℕ) (M0 M1 : KhMatching) (q0 q1 : ℤ) (f g : ℕ → ℚ),
      IsDegZeroCob B M0 M1 q0 q1 f →
      IsDegZeroCob B M0 M1 q0 q1 g →
      IsDegZeroCob B M0 M1 q0 q1 (fun m => f m + g m) := by
    intro B M0 M1 q0 q1 f g hf hg m hm
    by_cases hfm : f m = 0
    · have hgm : g m ≠ 0 := by
        intro h0
        apply hm
        dsimp only
        rw [hfm, h0, add_zero]
      exact hg m hgm
    · exact hf m hfm

  have h_deg_sum : ∀ (B : List ℕ) (M0 M1 : KhMatching) (q0 q1 : ℤ)
      (s : Finset ℕ) (Φ : ℕ → ℕ → ℚ),
      (∀ a ∈ s, IsDegZeroCob B M0 M1 q0 q1 (Φ a)) →
      IsDegZeroCob B M0 M1 q0 q1 (fun m => ∑ a ∈ s, Φ a m) := by
    intro B M0 M1 q0 q1 s Φ
    induction s using Finset.induction_on with
    | empty =>
        intro _
        simp only [Finset.sum_empty]
        exact h_deg_zero B M0 M1 q0 q1
    | @insert a s ha ih =>
        intro hΦ
        simp only [Finset.sum_insert ha]
        exact h_deg_add B M0 M1 q0 q1 (Φ a) (fun m => ∑ x ∈ s, Φ x m)
          (hΦ a (Finset.mem_insert_self a s))
          (ih (fun x hx => hΦ x (Finset.mem_insert_of_mem hx)))

  have h_obj_bip : ∀ (B : List ℕ) (col : ℕ → Bool) (T : KhTangleComplex),
      ValidTangleComplex B col T →
      ∀ (h : ℤ) (i : ℕ), i < (khGetObjs T h).length →
        IsBipartiteMatching B col (mOf T h i) := by
    intro B col T hV h i hi
    have hget : (khGetObjs T h).getD i ([], 0) = (khGetObjs T h)[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    dsimp only [mOf]
    rw [hget]
    exact hV.2.2.2.2.1 h (khGetObjs T h)[i] (List.getElem_mem hi)

  have h_diff_deg : ∀ (B : List ℕ) (col : ℕ → Bool) (T : KhTangleComplex),
      ValidTangleComplex B col T →
      ∀ (h : ℤ) (s t : ℕ),
        IsDegZeroCob B (mOf T h s) (mOf T (h + 1) t) (qOf T h s) (qOf T (h + 1) t)
          (tangleDiffEntry T h s t) := by
    intro B col T hV h s t
    unfold tangleDiffEntry
    cases hfind : (khGetDiff T h).find? (fun e => Nat.beq e.1.1 s && Nat.beq e.1.2 t) with
    | none =>
        exact h_deg_zero B _ _ _ _
    | some e =>
        rcases e with ⟨⟨es, et⟩, lc⟩
        dsimp only
        have hmem : ((es, et), lc) ∈ khGetDiff T h := List.mem_of_find?_eq_some hfind
        have hpred := List.find?_some hfind
        dsimp only at hpred
        obtain ⟨hes_b, het_b⟩ := (Bool.and_eq_true _ _).mp hpred
        have hes : es = s := Nat.eq_of_beq_eq_true hes_b
        have het : et = t := Nat.eq_of_beq_eq_true het_b
        subst hes; subst het
        exact ((hV.2.2.2.2.2 h).2.1 ((es, et), lc) hmem).2.2.2.2.2

  have h_id_left : ∀ (B : List ℕ) (col : ℕ → Bool), IsBipartiteFrontier B col →
      ∀ (M0 M1 : KhMatching) (q0 q1 : ℤ) (f : ℕ → ℚ),
        IsBipartiteMatching B col M0 → IsBipartiteMatching B col M1 →
        IsDegZeroCob B M0 M1 q0 q1 f →
        cobCompQ M0 M0 M1 cobIdQ f = f := by
    intro B col hBip M0 M1 q0 q1 f hM0 hM1 hf
    exact ((hCob.2.2.1 B col hBip).2.2.2.1 M0 M1 f hM0 hM1 (fun m hm => (hf m hm).1)).1

  have h_id_right : ∀ (B : List ℕ) (col : ℕ → Bool), IsBipartiteFrontier B col →
      ∀ (M0 M1 : KhMatching) (q0 q1 : ℤ) (f : ℕ → ℚ),
        IsBipartiteMatching B col M0 → IsBipartiteMatching B col M1 →
        IsDegZeroCob B M0 M1 q0 q1 f →
        cobCompQ M0 M1 M1 f cobIdQ = f := by
    intro B col hBip M0 M1 q0 q1 f hM0 hM1 hf
    exact ((hCob.2.2.1 B col hBip).2.2.2.1 M0 M1 f hM0 hM1 (fun m hm => (hf m hm).1)).2

  have hClause1 : ∀ cs : List Bool, IsSubCheckerboard [] cs →
      ValidTangleComplex (subFrontier []) (subFrontierCol [] cs) khEmptyTangle := by
    intro cs hSub
    have h_empty_diff : ∀ h : ℤ, khGetDiff khEmptyTangle h = [] := by
      intro h
      unfold khGetDiff khEmptyTangle
      dsimp only [List.find?]
      cases khIntEq 0 h <;> rfl
    have h_empty_entry : ∀ (h : ℤ) (s t : ℕ),
        tangleDiffEntry khEmptyTangle h s t = fun _ => 0 := by
      intro h s t
      unfold tangleDiffEntry
      rw [h_empty_diff h]
      rfl
    refine ⟨rfl, hSubBip [] cs hSub, List.pairwise_singleton _ _, ?_, ?_, ?_⟩
    · intro d hd
      rw [khEmptyTangle] at hd
      rcases List.mem_singleton.mp hd with rfl
      simp
    · intro h obj hobj
      unfold khGetObjs khEmptyTangle at hobj
      dsimp only [List.find?] at hobj
      cases h0 : khIntEq 0 h
      · rw [h0] at hobj
        nomatch hobj
      · rw [h0] at hobj
        rcases List.mem_singleton.mp hobj with rfl
        exact ⟨rfl, rfl, fun _ hp => nomatch hp⟩
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · rw [h_empty_diff h]
        simp
      · intro e he
        rw [h_empty_diff h] at he
        nomatch he
      · intro i _ k _ m
        rw [h_list_sum_range]
        apply Finset.sum_eq_zero
        intro j _
        rw [h_empty_entry h i j, h_comp_zero_left]

  have hClause3 : ∀ (B : List ℕ) (col : ℕ → Bool) (T₁ T₂ : KhTangleComplex),
      ValidTangleComplex B col T₁ → ValidTangleComplex B col T₂ →
      (∀ h : ℤ, khGetObjs T₁ h = khGetObjs T₂ h) →
      (∀ h : ℤ, ∀ i j : ℕ, tangleDiffEntry T₁ h i j = tangleDiffEntry T₂ h i j) →
      TangleHomotopyEquiv B col T₁ T₂ := by
    intro B col T₁ T₂ hV₁ hV₂ hObjs hDiff
    let idMat : ℤ → ℕ → ℕ → ℕ → ℚ := fun _ a b => if a = b then cobIdQ else fun _ => 0
    let zeroMat : ℤ → ℕ → ℕ → ℕ → ℚ := fun _ _ _ _ => 0
    have h_idMat_deg : ∀ (T_A T_B : KhTangleComplex),
        ValidTangleComplex B col T_A →
        (∀ h : ℤ, khGetObjs T_A h = khGetObjs T_B h) →
        ∀ (h : ℤ), ∀ i < (khGetObjs T_A h).length, ∀ j < (khGetObjs T_B h).length,
          IsDegZeroCob B (mOf T_A h i) (mOf T_B h j) (qOf T_A h i) (qOf T_B h j)
            (idMat h i j) := by
      intro T_A T_B hVA hO h i hi j _
      by_cases hij : i = j
      · subst hij
        dsimp only [idMat, mOf, qOf]
        simp only [↓reduceIte]
        rw [← hO h]
        exact (hCob.2.2.1 B col hVA.2.1).2.2.1 (mOf T_A h i) (qOf T_A h i)
          (h_obj_bip B col T_A hVA h i hi)
      · dsimp only [idMat]
        simp only [hij, ↓reduceIte]
        exact h_deg_zero B _ _ _ _
    have h_idMat_chain : ∀ (T_A T_B : KhTangleComplex),
        ValidTangleComplex B col T_A → ValidTangleComplex B col T_B →
        (∀ h : ℤ, khGetObjs T_A h = khGetObjs T_B h) →
        (∀ h : ℤ, ∀ i j : ℕ, tangleDiffEntry T_A h i j = tangleDiffEntry T_B h i j) →
        ∀ (h : ℤ), ∀ i < (khGetObjs T_A h).length, ∀ j' < (khGetObjs T_B (h + 1)).length,
          ∀ m : ℕ,
            ((List.range (khGetObjs T_B h).length).map (fun j =>
              cobCompQ (mOf T_A h i) (mOf T_B h j) (mOf T_B (h + 1) j')
                (idMat h i j) (tangleDiffEntry T_B h j j') m)).sum =
            ((List.range (khGetObjs T_A (h + 1)).length).map (fun i' =>
              cobCompQ (mOf T_A h i) (mOf T_A (h + 1) i') (mOf T_B (h + 1) j')
                (tangleDiffEntry T_A h i i') (idMat (h + 1) i' j') m)).sum := by
      intro T_A T_B hVA hVB hO hD h i hi j' hj' m
      have hiB : i < (khGetObjs T_B h).length := by rwa [← hO h]
      have hj'A : j' < (khGetObjs T_A (h + 1)).length := by rwa [hO (h + 1)]
      rw [h_list_sum_range, h_list_sum_range]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j']
        · have hmA : mOf T_A h i = mOf T_B h i := by dsimp only [mOf]; rw [hO h]
          have hmB : mOf T_B (h + 1) j' = mOf T_A (h + 1) j' := by
            dsimp only [mOf]; rw [hO (h + 1)]
          dsimp only [idMat]
          simp only [↓reduceIte]
          have hL :
              cobCompQ (mOf T_A h i) (mOf T_B h i) (mOf T_B (h + 1) j')
                cobIdQ (tangleDiffEntry T_B h i j') m =
              tangleDiffEntry T_B h i j' m := by
            rw [hmA]
            exact congrFun (h_id_left B col hVB.2.1 (mOf T_B h i) (mOf T_B (h + 1) j')
              (qOf T_B h i) (qOf T_B (h + 1) j') (tangleDiffEntry T_B h i j')
              (h_obj_bip B col T_B hVB h i hiB)
              (h_obj_bip B col T_B hVB (h + 1) j' hj')
              (h_diff_deg B col T_B hVB h i j')) m
          have hR :
              cobCompQ (mOf T_A h i) (mOf T_A (h + 1) j') (mOf T_B (h + 1) j')
                (tangleDiffEntry T_A h i j') cobIdQ m =
              tangleDiffEntry T_A h i j' m := by
            rw [hmB]
            exact congrFun (h_id_right B col hVA.2.1 (mOf T_A h i) (mOf T_A (h + 1) j')
              (qOf T_A h i) (qOf T_A (h + 1) j') (tangleDiffEntry T_A h i j')
              (h_obj_bip B col T_A hVA h i hi)
              (h_obj_bip B col T_A hVA (h + 1) j' hj'A)
              (h_diff_deg B col T_A hVA h i j')) m
          rw [hL, hR, hD h i j']
        · intro i' _ hne
          dsimp only [idMat]
          simp only [hne, ↓reduceIte]
          rw [h_comp_zero_right]
        · intro hnot
          exact absurd (Finset.mem_range.mpr hj'A) hnot
      · intro j _ hne
        dsimp only [idMat]
        simp only [Ne.symm hne, ↓reduceIte]
        rw [h_comp_zero_left]
      · intro hnot
        exact absurd (Finset.mem_range.mpr hiB) hnot
    have h_idMat_htpy : ∀ (T_A T_B : KhTangleComplex),
        ValidTangleComplex B col T_A →
        (∀ h : ℤ, khGetObjs T_A h = khGetObjs T_B h) →
        ∀ (h : ℤ), ∀ i < (khGetObjs T_A h).length, ∀ i' < (khGetObjs T_A h).length,
          ∀ m : ℕ,
            (if i = i' then cobIdQ m else 0) -
              ((List.range (khGetObjs T_B h).length).map (fun j =>
                cobCompQ (mOf T_A h i) (mOf T_B h j) (mOf T_A h i')
                  (idMat h i j) (idMat h j i') m)).sum =
            ((List.range (khGetObjs T_A (h - 1)).length).map (fun k =>
              cobCompQ (mOf T_A h i) (mOf T_A (h - 1) k) (mOf T_A h i')
                (zeroMat h i k) (tangleDiffEntry T_A (h - 1) k i') m)).sum +
            ((List.range (khGetObjs T_A (h + 1)).length).map (fun k =>
              cobCompQ (mOf T_A h i) (mOf T_A (h + 1) k) (mOf T_A h i')
                (tangleDiffEntry T_A h i k) (zeroMat (h + 1) k i') m)).sum := by
      intro T_A T_B hVA hO h i hi i' _ m
      have hiB : i < (khGetObjs T_B h).length := by rwa [← hO h]
      rw [h_list_sum_range, h_list_sum_range, h_list_sum_range]
      have hR1 : (∑ k ∈ Finset.range (khGetObjs T_A (h - 1)).length,
          cobCompQ (mOf T_A h i) (mOf T_A (h - 1) k) (mOf T_A h i')
            (zeroMat h i k) (tangleDiffEntry T_A (h - 1) k i') m) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        exact h_comp_zero_left _ _ _ _ m
      have hR2 : (∑ k ∈ Finset.range (khGetObjs T_A (h + 1)).length,
          cobCompQ (mOf T_A h i) (mOf T_A (h + 1) k) (mOf T_A h i')
            (tangleDiffEntry T_A h i k) (zeroMat (h + 1) k i') m) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        exact h_comp_zero_right _ _ _ _ m
      rw [hR1, hR2, add_zero]
      rw [Finset.sum_eq_single i]
      · have hmB : mOf T_B h i = mOf T_A h i := by dsimp only [mOf]; rw [hO h]
        rw [hmB]
        by_cases hii' : i = i'
        · subst hii'
          dsimp only [idMat]
          simp only [↓reduceIte]
          have hM := h_obj_bip B col T_A hVA h i hi
          have hIdD := (hCob.2.2.1 B col hVA.2.1).2.2.1 (mOf T_A h i) (qOf T_A h i) hM
          have hIdC := congrFun (h_id_left B col hVA.2.1 (mOf T_A h i) (mOf T_A h i)
            (qOf T_A h i) (qOf T_A h i) cobIdQ hM hM hIdD) m
          rw [hIdC, sub_self]
        · dsimp only [idMat]
          simp only [hii', ↓reduceIte]
          rw [h_comp_zero_right, sub_zero]
      · intro j _ hne
        dsimp only [idMat]
        simp only [Ne.symm hne, ↓reduceIte]
        rw [h_comp_zero_left]
      · intro hnot
        exact absurd (Finset.mem_range.mpr hiB) hnot
    refine ⟨hV₁, hV₂, idMat, idMat, zeroMat, zeroMat,
      h_idMat_deg T₁ T₂ hV₁ hObjs,
      h_idMat_deg T₂ T₁ hV₂ (fun h => (hObjs h).symm),
      fun _ _ _ _ _ => h_deg_zero B _ _ _ _,
      fun _ _ _ _ _ => h_deg_zero B _ _ _ _,
      h_idMat_chain T₁ T₂ hV₁ hV₂ hObjs hDiff,
      h_idMat_chain T₂ T₁ hV₂ hV₁ (fun h => (hObjs h).symm) (fun h i j => (hDiff h i j).symm),
      h_idMat_htpy T₁ T₂ hV₁ hObjs,
      h_idMat_htpy T₂ T₁ hV₂ (fun h => (hObjs h).symm)⟩

  have hClause2 : ∀ (B : List ℕ) (col : ℕ → Bool) (T : KhTangleComplex),
      ValidTangleComplex B col T → TangleHomotopyEquiv B col T T :=
    fun B col T hV => hClause3 B col T T hV hV (fun _ => rfl) (fun _ _ _ => rfl)

  let compMap (T_A T_B T_C : KhTangleComplex)
      (U V : ℤ → ℕ → ℕ → ℕ → ℚ) : ℤ → ℕ → ℕ → ℕ → ℚ :=
    fun h i l m =>
      ∑ j ∈ Finset.range (khGetObjs T_B h).length,
        cobCompQ (mOf T_A h i) (mOf T_B h j) (mOf T_C h l) (U h i j) (V h j l) m

  let compHtpy (T_A T_B : KhTangleComplex)
      (U G_BA H_A H_B : ℤ → ℕ → ℕ → ℕ → ℚ) : ℤ → ℕ → ℕ → ℕ → ℚ :=
    fun h i i' m =>
      H_A h i i' m +
        ∑ j ∈ Finset.range (khGetObjs T_B h).length,
          ∑ j' ∈ Finset.range (khGetObjs T_B (h - 1)).length,
            cobCompQ (mOf T_A h i) (mOf T_B (h - 1) j') (mOf T_A (h - 1) i')
              (cobCompQ (mOf T_A h i) (mOf T_B h j) (mOf T_B (h - 1) j')
                (U h i j) (H_B h j j'))
              (G_BA (h - 1) j' i') m

  have h_half_trans : ∀ (B : List ℕ) (col : ℕ → Bool) (T_A T_B T_C : KhTangleComplex)
      (U₁ V₁ W₁ U₂ V₂ W₂ : ℤ → ℕ → ℕ → ℕ → ℚ),
      ValidTangleComplex B col T_A →
      ValidTangleComplex B col T_B →
      ValidTangleComplex B col T_C →
      (∀ h : ℤ, ∀ i < (khGetObjs T_A h).length, ∀ j < (khGetObjs T_B h).length,
        IsDegZeroCob B (mOf T_A h i) (mOf T_B h j) (qOf T_A h i) (qOf T_B h j) (U₁ h i j)) →
      (∀ h : ℤ, ∀ j < (khGetObjs T_B h).length, ∀ i < (khGetObjs T_A h).length,
        IsDegZeroCob B (mOf T_B h j) (mOf T_A h i) (qOf T_B h j) (qOf T_A h i) (V₁ h j i)) →
      (∀ h : ℤ, ∀ i < (khGetObjs T_A h).length, ∀ i' < (khGetObjs T_A (h - 1)).length,
        IsDegZeroCob B (mOf T_A h i) (mOf T_A (h - 1) i') (qOf T_A h i) (qOf T_A (h - 1) i')
          (W₁ h i i')) →
      (∀ h : ℤ, ∀ j < (khGetObjs T_B h).length, ∀ l < (khGetObjs T_C h).length,
        IsDegZeroCob B (mOf T_B h j) (mOf T_C h l) (qOf T_B h j) (qOf T_C h l) (U₂ h j l)) →
      (∀ h : ℤ, ∀ j < (khGetObjs T_B h).length, ∀ j' < (khGetObjs T_B (h - 1)).length,
        IsDegZeroCob B (mOf T_B h j) (mOf T_B (h - 1) j') (qOf T_B h j) (qOf T_B (h - 1) j')
          (W₂ h j j')) →
      (∀ h : ℤ, ∀ i < (khGetObjs T_A h).length, ∀ j' < (khGetObjs T_B (h + 1)).length, ∀ m : ℕ,
        ((List.range (khGetObjs T_B h).length).map (fun j =>
          cobCompQ (mOf T_A h i) (mOf T_B h j) (mOf T_B (h + 1) j')
            (U₁ h i j) (tangleDiffEntry T_B h j j') m)).sum =
        ((List.range (khGetObjs T_A (h + 1)).length).map (fun i' =>
          cobCompQ (mOf T_A h i) (mOf T_A (h + 1) i') (mOf T_B (h + 1) j')
            (tangleDiffEntry T_A h i i') (U₁ (h + 1) i' j') m)).sum) →
      (∀ h : ℤ, ∀ j < (khGetObjs T_B h).length, ∀ i' < (khGetObjs T_A (h + 1)).length, ∀ m : ℕ,
        ((List.range (khGetObjs T_A h).length).map (fun i =>
          cobCompQ (mOf T_B h j) (mOf T_A h i) (mOf T_A (h + 1) i')
            (V₁ h j i) (tangleDiffEntry T_A h i i') m)).sum =
        ((List.range (khGetObjs T_B (h + 1)).length).map (fun j' =>
          cobCompQ (mOf T_B h j) (mOf T_B (h + 1) j') (mOf T_A (h + 1) i')
            (tangleDiffEntry T_B h j j') (V₁ (h + 1) j' i') m)).sum) →
      (∀ h : ℤ, ∀ j < (khGetObjs T_B h).length, ∀ l' < (khGetObjs T_C (h + 1)).length, ∀ m : ℕ,
        ((List.range (khGetObjs T_C h).length).map (fun l =>
          cobCompQ (mOf T_B h j) (mOf T_C h l) (mOf T_C (h + 1) l')
            (U₂ h j l) (tangleDiffEntry T_C h l l') m)).sum =
        ((List.range (khGetObjs T_B (h + 1)).length).map (fun j' =>
          cobCompQ (mOf T_B h j) (mOf T_B (h + 1) j') (mOf T_C (h + 1) l')
            (tangleDiffEntry T_B h j j') (U₂ (h + 1) j' l') m)).sum) →
      (∀ h : ℤ, ∀ i < (khGetObjs T_A h).length, ∀ i' < (khGetObjs T_A h).length, ∀ m : ℕ,
        (if i = i' then cobIdQ m else 0) -
          ((List.range (khGetObjs T_B h).length).map (fun j =>
            cobCompQ (mOf T_A h i) (mOf T_B h j) (mOf T_A h i') (U₁ h i j) (V₁ h j i') m)).sum =
        ((List.range (khGetObjs T_A (h - 1)).length).map (fun k =>
          cobCompQ (mOf T_A h i) (mOf T_A (h - 1) k) (mOf T_A h i')
            (W₁ h i k) (tangleDiffEntry T_A (h - 1) k i') m)).sum +
        ((List.range (khGetObjs T_A (h + 1)).length).map (fun k =>
          cobCompQ (mOf T_A h i) (mOf T_A (h + 1) k) (mOf T_A h i')
            (tangleDiffEntry T_A h i k) (W₁ (h + 1) k i') m)).sum) →
      (∀ h : ℤ, ∀ j < (khGetObjs T_B h).length, ∀ j' < (khGetObjs T_B h).length, ∀ m : ℕ,
        (if j = j' then cobIdQ m else 0) -
          ((List.range (khGetObjs T_C h).length).map (fun l =>
            cobCompQ (mOf T_B h j) (mOf T_C h l) (mOf T_B h j') (U₂ h j l) (V₂ h l j') m)).sum =
        ((List.range (khGetObjs T_B (h - 1)).length).map (fun k =>
          cobCompQ (mOf T_B h j) (mOf T_B (h - 1) k) (mOf T_B h j')
            (W₂ h j k) (tangleDiffEntry T_B (h - 1) k j') m)).sum +
        ((List.range (khGetObjs T_B (h + 1)).length).map (fun k =>
          cobCompQ (mOf T_B h j) (mOf T_B (h + 1) k) (mOf T_B h j')
            (tangleDiffEntry T_B h j k) (W₂ (h + 1) k j') m)).sum) →
      let F_AC := compMap T_A T_B T_C U₁ U₂
      let G_CA := compMap T_C T_B T_A V₂ V₁
      let H_AC := compHtpy T_A T_B U₁ V₁ W₁ W₂
      (∀ h : ℤ, ∀ i < (khGetObjs T_A h).length, ∀ l < (khGetObjs T_C h).length,
        IsDegZeroCob B (mOf T_A h i) (mOf T_C h l) (qOf T_A h i) (qOf T_C h l) (F_AC h i l)) ∧
      (∀ h : ℤ, ∀ i < (khGetObjs T_A h).length, ∀ i' < (khGetObjs T_A (h - 1)).length,
        IsDegZeroCob B (mOf T_A h i) (mOf T_A (h - 1) i') (qOf T_A h i) (qOf T_A (h - 1) i')
          (H_AC h i i')) ∧
      (∀ h : ℤ, ∀ i < (khGetObjs T_A h).length, ∀ l' < (khGetObjs T_C (h + 1)).length, ∀ m : ℕ,
        ((List.range (khGetObjs T_C h).length).map (fun l =>
          cobCompQ (mOf T_A h i) (mOf T_C h l) (mOf T_C (h + 1) l')
            (F_AC h i l) (tangleDiffEntry T_C h l l') m)).sum =
        ((List.range (khGetObjs T_A (h + 1)).length).map (fun i' =>
          cobCompQ (mOf T_A h i) (mOf T_A (h + 1) i') (mOf T_C (h + 1) l')
            (tangleDiffEntry T_A h i i') (F_AC (h + 1) i' l') m)).sum) ∧
      (∀ h : ℤ, ∀ i < (khGetObjs T_A h).length, ∀ i' < (khGetObjs T_A h).length, ∀ m : ℕ,
        (if i = i' then cobIdQ m else 0) -
          ((List.range (khGetObjs T_C h).length).map (fun l =>
            cobCompQ (mOf T_A h i) (mOf T_C h l) (mOf T_A h i')
              (F_AC h i l) (G_CA h l i') m)).sum =
        ((List.range (khGetObjs T_A (h - 1)).length).map (fun k =>
          cobCompQ (mOf T_A h i) (mOf T_A (h - 1) k) (mOf T_A h i')
            (H_AC h i k) (tangleDiffEntry T_A (h - 1) k i') m)).sum +
        ((List.range (khGetObjs T_A (h + 1)).length).map (fun k =>
          cobCompQ (mOf T_A h i) (mOf T_A (h + 1) k) (mOf T_A h i')
            (tangleDiffEntry T_A h i k) (H_AC (h + 1) k i') m)).sum) := by
    intro B col T_A T_B T_C U₁ V₁ W₁ U₂ V₂ W₂ hVA hVB hVC
      hU₁_deg hV₁_deg hW₁_deg hU₂_deg hW₂_deg
      hU₁_ch hV₁_ch hU₂_ch hW₁_htpy hW₂_htpy
    have hBip : IsBipartiteFrontier B col := hVA.2.1
    have hCompDeg := (hCob.2.2.1 B col hBip).2.2.2.2.2.1
    have hCompAssoc := (hCob.2.2.1 B col hBip).2.2.2.2.2.2.1
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h i hi l hl
      dsimp only [compMap]
      apply h_deg_sum
      intro j hj_mem
      have hj : j < (khGetObjs T_B h).length := Finset.mem_range.mp hj_mem
      exact hCompDeg (mOf T_A h i) (mOf T_B h j) (mOf T_C h l)
        (qOf T_A h i) (qOf T_B h j) (qOf T_C h l) (U₁ h i j) (U₂ h j l)
        (h_obj_bip B col T_A hVA h i hi)
        (h_obj_bip B col T_B hVB h j hj)
        (h_obj_bip B col T_C hVC h l hl)
        (hU₁_deg h i hi j hj) (hU₂_deg h j hj l hl)
    · intro h i hi i' hi'
      dsimp only [compHtpy]
      apply h_deg_add
      · exact hW₁_deg h i hi i' hi'
      · apply h_deg_sum
        intro j hj_mem
        have hj : j < (khGetObjs T_B h).length := Finset.mem_range.mp hj_mem
        apply h_deg_sum
        intro j' hj'_mem
        have hj' : j' < (khGetObjs T_B (h - 1)).length := Finset.mem_range.mp hj'_mem
        have h12 : IsDegZeroCob B (mOf T_A h i) (mOf T_B (h - 1) j')
            (qOf T_A h i) (qOf T_B (h - 1) j')
            (cobCompQ (mOf T_A h i) (mOf T_B h j) (mOf T_B (h - 1) j')
              (U₁ h i j) (W₂ h j j')) :=
          hCompDeg _ _ _ _ _ _ _ _
            (h_obj_bip B col T_A hVA h i hi)
            (h_obj_bip B col T_B hVB h j hj)
            (h_obj_bip B col T_B hVB (h - 1) j' hj')
            (hU₁_deg h i hi j hj) (hW₂_deg h j hj j' hj')
        exact hCompDeg _ _ _ _ _ _ _ _
          (h_obj_bip B col T_A hVA h i hi)
          (h_obj_bip B col T_B hVB (h - 1) j' hj')
          (h_obj_bip B col T_A hVA (h - 1) i' hi')
          h12 (hV₁_deg (h - 1) j' hj' i' hi')
    · intro h i hi l' hl' m
      rw [h_list_sum_range, h_list_sum_range]
      have hMi := h_obj_bip B col T_A hVA h i hi
      have hMl' := h_obj_bip B col T_C hVC (h + 1) l' hl'
      calc
        (∑ l ∈ Finset.range (khGetObjs T_C h).length,
          cobCompQ (mOf T_A h i) (mOf T_C h l) (mOf T_C (h + 1) l')
            (compMap T_A T_B T_C U₁ U₂ h i l) (tangleDiffEntry T_C h l l') m)
          = ∑ l ∈ Finset.range (khGetObjs T_C h).length,
              ∑ j ∈ Finset.range (khGetObjs T_B h).length,
                cobCompQ (mOf T_A h i) (mOf T_B h j) (mOf T_C (h + 1) l')
                  (U₁ h i j)
                  (cobCompQ (mOf T_B h j) (mOf T_C h l) (mOf T_C (h + 1) l')
                    (U₂ h j l) (tangleDiffEntry T_C h l l')) m := by
              refine Finset.sum_congr rfl (fun l hl_mem => ?_)
              have hl : l < (khGetObjs T_C h).length := Finset.mem_range.mp hl_mem
              dsimp only [compMap]
              rw [h_comp_sum_left]
              refine Finset.sum_congr rfl (fun j hj_mem => ?_)
              have hj : j < (khGetObjs T_B h).length := Finset.mem_range.mp hj_mem
              exact congrFun (hCompAssoc _ _ _ _ _ _ _ hMi
                (h_obj_bip B col T_B hVB h j hj)
                (h_obj_bip B col T_C hVC h l hl) hMl') m
        _ = ∑ j ∈ Finset.range (khGetObjs T_B h).length,
              cobCompQ (mOf T_A h i) (mOf T_B h j) (mOf T_C (h + 1) l')
                (U₁ h i j)
                (fun m' => ∑ j' ∈ Finset.range (khGetObjs T_B (h + 1)).length,
                  cobCompQ (mOf T_B h j) (mOf T_B (h + 1) j') (mOf T_C (h + 1) l')
                    (tangleDiffEntry T_B h j j') (U₂ (h + 1) j' l') m') m := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun j hj_mem => ?_)
              have hj : j < (khGetObjs T_B h).length := Finset.mem_range.mp hj_mem
              rw [← h_comp_sum_right]
              have h_inner :
                  (fun m' => ∑ l ∈ Finset.range (khGetObjs T_C h).length,
                    cobCompQ (mOf T_B h j) (mOf T_C h l) (mOf T_C (h + 1) l')
                      (U₂ h j l) (tangleDiffEntry T_C h l l') m') =
                  (fun m' => ∑ j' ∈ Finset.range (khGetObjs T_B (h + 1)).length,
                    cobCompQ (mOf T_B h j) (mOf T_B (h + 1) j') (mOf T_C (h + 1) l')
                      (tangleDiffEntry T_B h j j') (U₂ (h + 1) j' l') m') := by
                ext m'
                rw [← h_list_sum_range, ← h_list_sum_range]
                exact hU₂_ch h j hj l' hl' m'
              rw [h_inner]
        _ = ∑ j' ∈ Finset.range (khGetObjs T_B (h + 1)).length,
              cobCompQ (mOf T_A h i) (mOf T_B (h + 1) j') (mOf T_C (h + 1) l')
                (fun m' => ∑ i' ∈ Finset.range (khGetObjs T_A (h + 1)).length,
                  cobCompQ (mOf T_A h i) (mOf T_A (h + 1) i') (mOf T_B (h + 1) j')
                    (tangleDiffEntry T_A h i i') (U₁ (h + 1) i' j') m')
                (U₂ (h + 1) j' l') m := by
              have h_step : ∀ j ∈ Finset.range (khGetObjs T_B h).length,
                  cobCompQ (mOf T_A h i) (mOf T_B h j) (mOf T_C (h + 1) l')
                    (U₁ h i j)
                    (fun m' => ∑ j' ∈ Finset.range (khGetObjs T_B (h + 1)).length,
                      cobCompQ (mOf T_B h j) (mOf T_B (h + 1) j') (mOf T_C (h + 1) l')
                        (tangleDiffEntry T_B h j j') (U₂ (h + 1) j' l') m') m =
                  ∑ j' ∈ Finset.range (khGetObjs T_B (h + 1)).length,
                    cobCompQ (mOf T_A h i) (mOf T_B (h + 1) j') (mOf T_C (h + 1) l')
                      (cobCompQ (mOf T_A h i) (mOf T_B h j) (mOf T_B (h + 1) j')
                        (U₁ h i j) (tangleDiffEntry T_B h j j'))
                      (U₂ (h + 1) j' l') m := by
                intro j hj_mem
                have hj : j < (khGetObjs T_B h).length := Finset.mem_range.mp hj_mem
                rw [h_comp_sum_right]
                refine Finset.sum_congr rfl (fun j' hj'_mem => ?_)
                have hj' : j' < (khGetObjs T_B (h + 1)).length := Finset.mem_range.mp hj'_mem
                exact congrFun (hCompAssoc _ _ _ _ _ _ _ hMi
                  (h_obj_bip B col T_B hVB h j hj)
                  (h_obj_bip B col T_B hVB (h + 1) j' hj') hMl').symm m
              rw [Finset.sum_congr rfl h_step, Finset.sum_comm]
              refine Finset.sum_congr rfl (fun j' hj'_mem => ?_)
              have hj' : j' < (khGetObjs T_B (h + 1)).length := Finset.mem_range.mp hj'_mem
              rw [← h_comp_sum_left]
              have h_inner :
                  (fun m' => ∑ j ∈ Finset.range (khGetObjs T_B h).length,
                    cobCompQ (mOf T_A h i) (mOf T_B h j) (mOf T_B (h + 1) j')
                      (U₁ h i j) (tangleDiffEntry T_B h j j') m') =
                  (fun m' => ∑ i' ∈ Finset.range (khGetObjs T_A (h + 1)).length,
                    cobCompQ (mOf T_A h i) (mOf T_A (h + 1) i') (mOf T_B (h + 1) j')
                      (tangleDiffEntry T_A h i i') (U₁ (h + 1) i' j') m') := by
                ext m'
                rw [← h_list_sum_range, ← h_list_sum_range]
                exact hU₁_ch h i hi j' hj' m'
              rw [h_inner]
        _ = ∑ i' ∈ Finset.range (khGetObjs T_A (h + 1)).length,
              cobCompQ (mOf T_A h i) (mOf T_A (h + 1) i') (mOf T_C (h + 1) l')
                (tangleDiffEntry T_A h i i')
                (compMap T_A T_B T_C U₁ U₂ (h + 1) i' l') m := by
              have h_step : ∀ j' ∈ Finset.range (khGetObjs T_B (h + 1)).length,
                  cobCompQ (mOf T_A h i) (mOf T_B (h + 1) j') (mOf T_C (h + 1) l')
                    (fun m' => ∑ i' ∈ Finset.range (khGetObjs T_A (h + 1)).length,
                      cobCompQ (mOf T_A h i) (mOf T_A (h + 1) i') (mOf T_B (h + 1) j')
                        (tangleDiffEntry T_A h i i') (U₁ (h + 1) i' j') m')
                    (U₂ (h + 1) j' l') m =
                  ∑ i' ∈ Finset.range (khGetObjs T_A (h + 1)).length,
                    cobCompQ (mOf T_A h i) (mOf T_A (h + 1) i') (mOf T_C (h + 1) l')
                      (tangleDiffEntry T_A h i i')
                      (cobCompQ (mOf T_A (h + 1) i') (mOf T_B (h + 1) j') (mOf T_C (h + 1) l')
                        (U₁ (h + 1) i' j') (U₂ (h + 1) j' l')) m := by
                intro j' hj'_mem
                have hj' : j' < (khGetObjs T_B (h + 1)).length := Finset.mem_range.mp hj'_mem
                rw [h_comp_sum_left]
                refine Finset.sum_congr rfl (fun i' hi'_mem => ?_)
                have hi' : i' < (khGetObjs T_A (h + 1)).length := Finset.mem_range.mp hi'_mem
                exact congrFun (hCompAssoc _ _ _ _ _ _ _ hMi
                  (h_obj_bip B col T_A hVA (h + 1) i' hi')
                  (h_obj_bip B col T_B hVB (h + 1) j' hj') hMl') m
              rw [Finset.sum_congr rfl h_step, Finset.sum_comm]
              refine Finset.sum_congr rfl (fun i' _ => ?_)
              dsimp only [compMap]
              rw [h_comp_sum_right]
    · intro h i hi i' hi' m
      rw [h_list_sum_range, h_list_sum_range, h_list_sum_range]
      have hMi := h_obj_bip B col T_A hVA h i hi
      have hMi' := h_obj_bip B col T_A hVA h i' hi'

      have hTermA :
          (∑ k ∈ Finset.range (khGetObjs T_A (h - 1)).length,
            cobCompQ (mOf T_A h i) (mOf T_A (h - 1) k) (mOf T_A h i')
              (compHtpy T_A T_B U₁ V₁ W₁ W₂ h i k) (tangleDiffEntry T_A (h - 1) k i') m) =
          (∑ k ∈ Finset.range (khGetObjs T_A (h - 1)).length,
            cobCompQ (mOf T_A h i) (mOf T_A (h - 1) k) (mOf T_A h i')
              (W₁ h i k) (tangleDiffEntry T_A (h - 1) k i') m) +
          (∑ j ∈ Finset.range (khGetObjs T_B h).length,
            ∑ j_mid ∈ Finset.range (khGetObjs T_B h).length,
              cobCompQ (mOf T_A h i) (mOf T_B h j_mid) (mOf T_A h i')
                (cobCompQ (mOf T_A h i) (mOf T_B h j) (mOf T_B h j_mid)
                  (U₁ h i j)
                  (fun m' => ∑ j' ∈ Finset.range (khGetObjs T_B (h - 1)).length,
                    cobCompQ (mOf T_B h j) (mOf T_B (h - 1) j') (mOf T_B h j_mid)
                      (W₂ h j j') (tangleDiffEntry T_B (h - 1) j' j_mid) m'))
                (V₁ h j_mid i') m) := by
        have h_splitA : ∀ k ∈ Finset.range (khGetObjs T_A (h - 1)).length,
            cobCompQ (mOf T_A h i) (mOf T_A (h - 1) k) (mOf T_A h i')
              (compHtpy T_A T_B U₁ V₁ W₁ W₂ h i k) (tangleDiffEntry T_A (h - 1) k i') m =
            cobCompQ (mOf T_A h i) (mOf T_A (h - 1) k) (mOf T_A h i')
              (W₁ h i k) (tangleDiffEntry T_A (h - 1) k i') m +
            ∑ j ∈ Finset.range (khGetObjs T_B h).length,
              ∑ j' ∈ Finset.range (khGetObjs T_B (h - 1)).length,
                cobCompQ (mOf T_A h i) (mOf T_B (h - 1) j') (mOf T_A h i')
                  (cobCompQ (mOf T_A h i) (mOf T_B h j) (mOf T_B (h - 1) j')
                    (U₁ h i j) (W₂ h j j'))
                  (cobCompQ (mOf T_B (h - 1) j') (mOf T_A (h - 1) k) (mOf T_A h i')
                    (V₁ (h - 1) j' k) (tangleDiffEntry T_A (h - 1) k i')) m := by
          intro k hk_mem
          have hk : k < (khGetObjs T_A (h - 1)).length := Finset.mem_range.mp hk_mem
          dsimp only [compHtpy]
          rw [h_comp_add_left]
          refine congrArg (_ + ·) ?_
          rw [h_comp_sum_left]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [h_comp_sum_left]
          refine Finset.sum_congr rfl (fun j' hj'_mem => ?_)
          have hj' : j' < (khGetObjs T_B (h - 1)).length := Finset.mem_range.mp hj'_mem
          exact congrFun (hCompAssoc _ _ _ _ _ _ _ hMi
            (h_obj_bip B col T_B hVB (h - 1) j' hj')
            (h_obj_bip B col T_A hVA (h - 1) k hk) hMi') m
        rw [Finset.sum_congr rfl h_splitA, Finset.sum_add_distrib]
        refine congrArg (_ + ·) ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j hj_mem => ?_)
        have hj : j < (khGetObjs T_B h).length := Finset.mem_range.mp hj_mem
        have hMj := h_obj_bip B col T_B hVB h j hj
        rw [Finset.sum_comm]
        have h_j' : ∀ j' ∈ Finset.range (khGetObjs T_B (h - 1)).length,
            (∑ k ∈ Finset.range (khGetObjs T_A (h - 1)).length,
              cobCompQ (mOf T_A h i) (mOf T_B (h - 1) j') (mOf T_A h i')
                (cobCompQ (mOf T_A h i) (mOf T_B h j) (mOf T_B (h - 1) j')
                  (U₁ h i j) (W₂ h j j'))
                (cobCompQ (mOf T_B (h - 1) j') (mOf T_A (h - 1) k) (mOf T_A h i')
                  (V₁ (h - 1) j' k) (tangleDiffEntry T_A (h - 1) k i')) m) =
            ∑ j_mid ∈ Finset.range (khGetObjs T_B h).length,
              cobCompQ (mOf T_A h i) (mOf T_B h j_mid) (mOf T_A h i')
                (cobCompQ (mOf T_A h i) (mOf T_B h j) (mOf T_B h j_mid)
                  (U₁ h i j)
                  (cobCompQ (mOf T_B h j) (mOf T_B (h - 1) j') (mOf T_B h j_mid)
                    (W₂ h j j') (tangleDiffEntry T_B (h - 1) j' j_mid)))
                (V₁ h j_mid i') m := by
          intro j' hj'_mem
          have hj' : j' < (khGetObjs T_B (h - 1)).length := Finset.mem_range.mp hj'_mem
          have hMj' := h_obj_bip B col T_B hVB (h - 1) j' hj'
          rw [← h_comp_sum_right]
          have hv1 := hV₁_ch (h - 1) j' hj'
          rw [sub_add_cancel] at hv1
          have h_inner :
              (fun m' => ∑ k ∈ Finset.range (khGetObjs T_A (h - 1)).length,
                cobCompQ (mOf T_B (h - 1) j') (mOf T_A (h - 1) k) (mOf T_A h i')
                  (V₁ (h - 1) j' k) (tangleDiffEntry T_A (h - 1) k i') m') =
              (fun m' => ∑ j_mid ∈ Finset.range (khGetObjs T_B h).length,
                cobCompQ (mOf T_B (h - 1) j') (mOf T_B h j_mid) (mOf T_A h i')
                  (tangleDiffEntry T_B (h - 1) j' j_mid) (V₁ h j_mid i') m') := by
            ext m'
            rw [← h_list_sum_range, ← h_list_sum_range]
            exact hv1 i' hi' m'
          rw [h_inner, h_comp_sum_right]
          refine Finset.sum_congr rfl (fun j_mid hj_mid_mem => ?_)
          have hj_mid : j_mid < (khGetObjs T_B h).length := Finset.mem_range.mp hj_mid_mem
          have hMj_mid := h_obj_bip B col T_B hVB h j_mid hj_mid
          have ha1 := (hCompAssoc _ _ _ _
            (cobCompQ (mOf T_A h i) (mOf T_B h j) (mOf T_B (h - 1) j') (U₁ h i j) (W₂ h j j'))
            (tangleDiffEntry T_B (h - 1) j' j_mid) (V₁ h j_mid i')
            hMi hMj' hMj_mid hMi').symm
          have ha2 := hCompAssoc _ _ _ _
            (U₁ h i j) (W₂ h j j') (tangleDiffEntry T_B (h - 1) j' j_mid)
            hMi hMj hMj' hMj_mid
          rw [congrFun ha1 m, ha2]
        rw [Finset.sum_congr rfl h_j', Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j_mid _ => ?_)
        rw [h_comp_sum_right_fn, h_comp_sum_left]

      have hTermB :
          (∑ k ∈ Finset.range (khGetObjs T_A (h + 1)).length,
            cobCompQ (mOf T_A h i) (mOf T_A (h + 1) k) (mOf T_A h i')
              (tangleDiffEntry T_A h i k) (compHtpy T_A T_B U₁ V₁ W₁ W₂ (h + 1) k i') m) =
          (∑ k ∈ Finset.range (khGetObjs T_A (h + 1)).length,
            cobCompQ (mOf T_A h i) (mOf T_A (h + 1) k) (mOf T_A h i')
              (tangleDiffEntry T_A h i k) (W₁ (h + 1) k i') m) +
          (∑ j ∈ Finset.range (khGetObjs T_B h).length,
            ∑ j_mid ∈ Finset.range (khGetObjs T_B h).length,
              cobCompQ (mOf T_A h i) (mOf T_B h j_mid) (mOf T_A h i')
                (cobCompQ (mOf T_A h i) (mOf T_B h j) (mOf T_B h j_mid)
                  (U₁ h i j)
                  (fun m' => ∑ j'' ∈ Finset.range (khGetObjs T_B (h + 1)).length,
                    cobCompQ (mOf T_B h j) (mOf T_B (h + 1) j'') (mOf T_B h j_mid)
                      (tangleDiffEntry T_B h j j'') (W₂ (h + 1) j'' j_mid) m'))
                (V₁ h j_mid i') m) := by
        have h_splitB : ∀ k ∈ Finset.range (khGetObjs T_A (h + 1)).length,
            cobCompQ (mOf T_A h i) (mOf T_A (h + 1) k) (mOf T_A h i')
              (tangleDiffEntry T_A h i k) (compHtpy T_A T_B U₁ V₁ W₁ W₂ (h + 1) k i') m =
            cobCompQ (mOf T_A h i) (mOf T_A (h + 1) k) (mOf T_A h i')
              (tangleDiffEntry T_A h i k) (W₁ (h + 1) k i') m +
            ∑ j'' ∈ Finset.range (khGetObjs T_B (h + 1)).length,
              ∑ j_mid ∈ Finset.range (khGetObjs T_B h).length,
                cobCompQ (mOf T_A h i) (mOf T_B h j_mid) (mOf T_A h i')
                  (cobCompQ (mOf T_A h i) (mOf T_B (h + 1) j'') (mOf T_B h j_mid)
                    (cobCompQ (mOf T_A h i) (mOf T_A (h + 1) k) (mOf T_B (h + 1) j'')
                      (tangleDiffEntry T_A h i k) (U₁ (h + 1) k j''))
                    (W₂ (h + 1) j'' j_mid))
                  (V₁ h j_mid i') m := by
          intro k hk_mem
          have hk : k < (khGetObjs T_A (h + 1)).length := Finset.mem_range.mp hk_mem
          have hMk := h_obj_bip B col T_A hVA (h + 1) k hk
          have h_htpy_simp : compHtpy T_A T_B U₁ V₁ W₁ W₂ (h + 1) k i' =
              fun m' => W₁ (h + 1) k i' m' +
                ∑ j'' ∈ Finset.range (khGetObjs T_B (h + 1)).length,
                  ∑ j_mid ∈ Finset.range (khGetObjs T_B h).length,
                    cobCompQ (mOf T_A (h + 1) k) (mOf T_B h j_mid) (mOf T_A h i')
                      (cobCompQ (mOf T_A (h + 1) k) (mOf T_B (h + 1) j'') (mOf T_B h j_mid)
                        (U₁ (h + 1) k j'') (W₂ (h + 1) j'' j_mid))
                      (V₁ h j_mid i') m' := by
            ext m'
            dsimp only [compHtpy]
            rw [add_sub_cancel_right]
          rw [h_htpy_simp, h_comp_add_right]
          refine congrArg (_ + ·) ?_
          rw [h_comp_sum_right]
          refine Finset.sum_congr rfl (fun j'' hj''_mem => ?_)
          have hj'' : j'' < (khGetObjs T_B (h + 1)).length := Finset.mem_range.mp hj''_mem
          have hMj'' := h_obj_bip B col T_B hVB (h + 1) j'' hj''
          rw [h_comp_sum_right]
          refine Finset.sum_congr rfl (fun j_mid hj_mid_mem => ?_)
          have hj_mid : j_mid < (khGetObjs T_B h).length := Finset.mem_range.mp hj_mid_mem
          have hMj_mid := h_obj_bip B col T_B hVB h j_mid hj_mid
          have hb1 := (hCompAssoc _ _ _ _
            (tangleDiffEntry T_A h i k)
            (cobCompQ (mOf T_A (h + 1) k) (mOf T_B (h + 1) j'') (mOf T_B h j_mid)
              (U₁ (h + 1) k j'') (W₂ (h + 1) j'' j_mid))
            (V₁ h j_mid i')
            hMi hMk hMj_mid hMi').symm
          have hb2 := (hCompAssoc _ _ _ _
            (tangleDiffEntry T_A h i k) (U₁ (h + 1) k j'') (W₂ (h + 1) j'' j_mid)
            hMi hMk hMj'' hMj_mid).symm
          rw [congrFun hb1 m, hb2]
        rw [Finset.sum_congr rfl h_splitB, Finset.sum_add_distrib]
        refine congrArg (_ + ·) ?_
        rw [Finset.sum_comm]
        have h_j'' : ∀ j'' ∈ Finset.range (khGetObjs T_B (h + 1)).length,
            (∑ k ∈ Finset.range (khGetObjs T_A (h + 1)).length,
              ∑ j_mid ∈ Finset.range (khGetObjs T_B h).length,
                cobCompQ (mOf T_A h i) (mOf T_B h j_mid) (mOf T_A h i')
                  (cobCompQ (mOf T_A h i) (mOf T_B (h + 1) j'') (mOf T_B h j_mid)
                    (cobCompQ (mOf T_A h i) (mOf T_A (h + 1) k) (mOf T_B (h + 1) j'')
                      (tangleDiffEntry T_A h i k) (U₁ (h + 1) k j''))
                    (W₂ (h + 1) j'' j_mid))
                  (V₁ h j_mid i') m) =
            ∑ j ∈ Finset.range (khGetObjs T_B h).length,
              ∑ j_mid ∈ Finset.range (khGetObjs T_B h).length,
                cobCompQ (mOf T_A h i) (mOf T_B h j_mid) (mOf T_A h i')
                  (cobCompQ (mOf T_A h i) (mOf T_B h j) (mOf T_B h j_mid)
                    (U₁ h i j)
                    (cobCompQ (mOf T_B h j) (mOf T_B (h + 1) j'') (mOf T_B h j_mid)
                      (tangleDiffEntry T_B h j j'') (W₂ (h + 1) j'' j_mid)))
                  (V₁ h j_mid i') m := by
          intro j'' hj''_mem
          have hj'' : j'' < (khGetObjs T_B (h + 1)).length := Finset.mem_range.mp hj''_mem
          have hMj'' := h_obj_bip B col T_B hVB (h + 1) j'' hj''
          rw [Finset.sum_comm]
          have h_jmid : ∀ j_mid ∈ Finset.range (khGetObjs T_B h).length,
              (∑ k ∈ Finset.range (khGetObjs T_A (h + 1)).length,
                cobCompQ (mOf T_A h i) (mOf T_B h j_mid) (mOf T_A h i')
                  (cobCompQ (mOf T_A h i) (mOf T_B (h + 1) j'') (mOf T_B h j_mid)
                    (cobCompQ (mOf T_A h i) (mOf T_A (h + 1) k) (mOf T_B (h + 1) j'')
                      (tangleDiffEntry T_A h i k) (U₁ (h + 1) k j''))
                    (W₂ (h + 1) j'' j_mid))
                  (V₁ h j_mid i') m) =
              ∑ j ∈ Finset.range (khGetObjs T_B h).length,
                cobCompQ (mOf T_A h i) (mOf T_B h j_mid) (mOf T_A h i')
                  (cobCompQ (mOf T_A h i) (mOf T_B h j) (mOf T_B h j_mid)
                    (U₁ h i j)
                    (cobCompQ (mOf T_B h j) (mOf T_B (h + 1) j'') (mOf T_B h j_mid)
                      (tangleDiffEntry T_B h j j'') (W₂ (h + 1) j'' j_mid)))
                  (V₁ h j_mid i') m := by
            intro j_mid hj_mid_mem
            have hj_mid : j_mid < (khGetObjs T_B h).length := Finset.mem_range.mp hj_mid_mem
            have hMj_mid := h_obj_bip B col T_B hVB h j_mid hj_mid
            rw [← h_comp_sum_left, ← h_comp_sum_left_fn]
            have h_inner :
                (fun m' => ∑ k ∈ Finset.range (khGetObjs T_A (h + 1)).length,
                  cobCompQ (mOf T_A h i) (mOf T_A (h + 1) k) (mOf T_B (h + 1) j'')
                    (tangleDiffEntry T_A h i k) (U₁ (h + 1) k j'') m') =
                (fun m' => ∑ j ∈ Finset.range (khGetObjs T_B h).length,
                  cobCompQ (mOf T_A h i) (mOf T_B h j) (mOf T_B (h + 1) j'')
                    (U₁ h i j) (tangleDiffEntry T_B h j j'') m') := by
              ext m'
              rw [← h_list_sum_range, ← h_list_sum_range]
              exact (hU₁_ch h i hi j'' hj'' m').symm
            rw [h_inner, h_comp_sum_left_fn, h_comp_sum_left]
            refine Finset.sum_congr rfl (fun j hj_mem => ?_)
            have hj : j < (khGetObjs T_B h).length := Finset.mem_range.mp hj_mem
            have hMj := h_obj_bip B col T_B hVB h j hj
            rw [hCompAssoc _ _ _ _ (U₁ h i j) (tangleDiffEntry T_B h j j'')
              (W₂ (h + 1) j'' j_mid) hMi hMj hMj'' hMj_mid]
          rw [Finset.sum_congr rfl h_jmid, Finset.sum_comm]
        rw [Finset.sum_congr rfl h_j'', Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j_mid _ => ?_)
        rw [h_comp_sum_right_fn, h_comp_sum_left]

      rw [hTermA, hTermB]
      have hA1B1 :
          (∑ k ∈ Finset.range (khGetObjs T_A (h - 1)).length,
            cobCompQ (mOf T_A h i) (mOf T_A (h - 1) k) (mOf T_A h i')
              (W₁ h i k) (tangleDiffEntry T_A (h - 1) k i') m) +
          (∑ k ∈ Finset.range (khGetObjs T_A (h + 1)).length,
            cobCompQ (mOf T_A h i) (mOf T_A (h + 1) k) (mOf T_A h i')
              (tangleDiffEntry T_A h i k) (W₁ (h + 1) k i') m) =
          (if i = i' then cobIdQ m else 0) -
            ∑ j ∈ Finset.range (khGetObjs T_B h).length,
              cobCompQ (mOf T_A h i) (mOf T_B h j) (mOf T_A h i') (U₁ h i j) (V₁ h j i') m := by
        rw [← h_list_sum_range, ← h_list_sum_range, ← h_list_sum_range]
        exact (hW₁_htpy h i hi i' hi' m).symm

      have hA2B2 :
          (∑ j ∈ Finset.range (khGetObjs T_B h).length,
            ∑ j_mid ∈ Finset.range (khGetObjs T_B h).length,
              cobCompQ (mOf T_A h i) (mOf T_B h j_mid) (mOf T_A h i')
                (cobCompQ (mOf T_A h i) (mOf T_B h j) (mOf T_B h j_mid)
                  (U₁ h i j)
                  (fun m' => ∑ j' ∈ Finset.range (khGetObjs T_B (h - 1)).length,
                    cobCompQ (mOf T_B h j) (mOf T_B (h - 1) j') (mOf T_B h j_mid)
                      (W₂ h j j') (tangleDiffEntry T_B (h - 1) j' j_mid) m'))
                (V₁ h j_mid i') m) +
          (∑ j ∈ Finset.range (khGetObjs T_B h).length,
            ∑ j_mid ∈ Finset.range (khGetObjs T_B h).length,
              cobCompQ (mOf T_A h i) (mOf T_B h j_mid) (mOf T_A h i')
                (cobCompQ (mOf T_A h i) (mOf T_B h j) (mOf T_B h j_mid)
                  (U₁ h i j)
                  (fun m' => ∑ j'' ∈ Finset.range (khGetObjs T_B (h + 1)).length,
                    cobCompQ (mOf T_B h j) (mOf T_B (h + 1) j'') (mOf T_B h j_mid)
                      (tangleDiffEntry T_B h j j'') (W₂ (h + 1) j'' j_mid) m'))
                (V₁ h j_mid i') m) =
          (∑ j ∈ Finset.range (khGetObjs T_B h).length,
            cobCompQ (mOf T_A h i) (mOf T_B h j) (mOf T_A h i') (U₁ h i j) (V₁ h j i') m) -
          (∑ l ∈ Finset.range (khGetObjs T_C h).length,
            cobCompQ (mOf T_A h i) (mOf T_C h l) (mOf T_A h i')
              (compMap T_A T_B T_C U₁ U₂ h i l) (compMap T_C T_B T_A V₂ V₁ h l i') m) := by
        rw [← Finset.sum_add_distrib]
        have h_merge : ∀ j ∈ Finset.range (khGetObjs T_B h).length,
            (∑ j_mid ∈ Finset.range (khGetObjs T_B h).length,
              cobCompQ (mOf T_A h i) (mOf T_B h j_mid) (mOf T_A h i')
                (cobCompQ (mOf T_A h i) (mOf T_B h j) (mOf T_B h j_mid)
                  (U₁ h i j)
                  (fun m' => ∑ j' ∈ Finset.range (khGetObjs T_B (h - 1)).length,
                    cobCompQ (mOf T_B h j) (mOf T_B (h - 1) j') (mOf T_B h j_mid)
                      (W₂ h j j') (tangleDiffEntry T_B (h - 1) j' j_mid) m'))
                (V₁ h j_mid i') m) +
            (∑ j_mid ∈ Finset.range (khGetObjs T_B h).length,
              cobCompQ (mOf T_A h i) (mOf T_B h j_mid) (mOf T_A h i')
                (cobCompQ (mOf T_A h i) (mOf T_B h j) (mOf T_B h j_mid)
                  (U₁ h i j)
                  (fun m' => ∑ j'' ∈ Finset.range (khGetObjs T_B (h + 1)).length,
                    cobCompQ (mOf T_B h j) (mOf T_B (h + 1) j'') (mOf T_B h j_mid)
                      (tangleDiffEntry T_B h j j'') (W₂ (h + 1) j'' j_mid) m'))
                (V₁ h j_mid i') m) =
            cobCompQ (mOf T_A h i) (mOf T_B h j) (mOf T_A h i') (U₁ h i j) (V₁ h j i') m -
            ∑ j_mid ∈ Finset.range (khGetObjs T_B h).length,
              ∑ l ∈ Finset.range (khGetObjs T_C h).length,
                cobCompQ (mOf T_A h i) (mOf T_C h l) (mOf T_A h i')
                  (cobCompQ (mOf T_A h i) (mOf T_B h j) (mOf T_C h l) (U₁ h i j) (U₂ h j l))
                  (cobCompQ (mOf T_C h l) (mOf T_B h j_mid) (mOf T_A h i')
                    (V₂ h l j_mid) (V₁ h j_mid i')) m := by
          intro j hj_mem
          have hj : j < (khGetObjs T_B h).length := Finset.mem_range.mp hj_mem
          have hMj := h_obj_bip B col T_B hVB h j hj
          rw [← Finset.sum_add_distrib]
          have h_each : ∀ j_mid ∈ Finset.range (khGetObjs T_B h).length,
              cobCompQ (mOf T_A h i) (mOf T_B h j_mid) (mOf T_A h i')
                (cobCompQ (mOf T_A h i) (mOf T_B h j) (mOf T_B h j_mid)
                  (U₁ h i j)
                  (fun m' => ∑ j' ∈ Finset.range (khGetObjs T_B (h - 1)).length,
                    cobCompQ (mOf T_B h j) (mOf T_B (h - 1) j') (mOf T_B h j_mid)
                      (W₂ h j j') (tangleDiffEntry T_B (h - 1) j' j_mid) m'))
                (V₁ h j_mid i') m +
              cobCompQ (mOf T_A h i) (mOf T_B h j_mid) (mOf T_A h i')
                (cobCompQ (mOf T_A h i) (mOf T_B h j) (mOf T_B h j_mid)
                  (U₁ h i j)
                  (fun m' => ∑ j'' ∈ Finset.range (khGetObjs T_B (h + 1)).length,
                    cobCompQ (mOf T_B h j) (mOf T_B (h + 1) j'') (mOf T_B h j_mid)
                      (tangleDiffEntry T_B h j j'') (W₂ (h + 1) j'' j_mid) m'))
                (V₁ h j_mid i') m =
              cobCompQ (mOf T_A h i) (mOf T_B h j_mid) (mOf T_A h i')
                (cobCompQ (mOf T_A h i) (mOf T_B h j) (mOf T_B h j_mid)
                  (U₁ h i j) (if j = j_mid then cobIdQ else fun _ => 0))
                (V₁ h j_mid i') m -
              ∑ l ∈ Finset.range (khGetObjs T_C h).length,
                cobCompQ (mOf T_A h i) (mOf T_C h l) (mOf T_A h i')
                  (cobCompQ (mOf T_A h i) (mOf T_B h j) (mOf T_C h l) (U₁ h i j) (U₂ h j l))
                  (cobCompQ (mOf T_C h l) (mOf T_B h j_mid) (mOf T_A h i')
                    (V₂ h l j_mid) (V₁ h j_mid i')) m := by
            intro j_mid hj_mid_mem
            have hj_mid : j_mid < (khGetObjs T_B h).length := Finset.mem_range.mp hj_mid_mem
            have hMj_mid := h_obj_bip B col T_B hVB h j_mid hj_mid
            rw [← h_comp_add_left, ← h_comp_add_right_fn]
            have h_w2 :
                (fun m' =>
                  (∑ j' ∈ Finset.range (khGetObjs T_B (h - 1)).length,
                    cobCompQ (mOf T_B h j) (mOf T_B (h - 1) j') (mOf T_B h j_mid)
                      (W₂ h j j') (tangleDiffEntry T_B (h - 1) j' j_mid) m') +
                  (∑ j'' ∈ Finset.range (khGetObjs T_B (h + 1)).length,
                    cobCompQ (mOf T_B h j) (mOf T_B (h + 1) j'') (mOf T_B h j_mid)
                      (tangleDiffEntry T_B h j j'') (W₂ (h + 1) j'' j_mid) m')) =
                (fun m' =>
                  (if j = j_mid then cobIdQ else fun _ => 0) m' -
                  ∑ l ∈ Finset.range (khGetObjs T_C h).length,
                    cobCompQ (mOf T_B h j) (mOf T_C h l) (mOf T_B h j_mid)
                      (U₂ h j l) (V₂ h l j_mid) m') := by
              ext m'
              rw [← h_list_sum_range, ← h_list_sum_range, ← h_list_sum_range]
              have hw := (hW₂_htpy h j hj j_mid hj_mid m').symm
              rw [hw]
              by_cases hjj : j = j_mid <;> simp [hjj]
            rw [h_w2, h_comp_sub_right_fn, h_comp_sub_left]
            refine congrArg (_ - ·) ?_
            rw [h_comp_sum_right_fn, h_comp_sum_left]
            refine Finset.sum_congr rfl (fun l hl_mem => ?_)
            have hl : l < (khGetObjs T_C h).length := Finset.mem_range.mp hl_mem
            have hMl := h_obj_bip B col T_C hVC h l hl
            have hq1 := (hCompAssoc _ _ _ _ (U₁ h i j) (U₂ h j l) (V₂ h l j_mid)
              hMi hMj hMl hMj_mid).symm
            have hq2 := hCompAssoc _ _ _ _
              (cobCompQ (mOf T_A h i) (mOf T_B h j) (mOf T_C h l) (U₁ h i j) (U₂ h j l))
              (V₂ h l j_mid) (V₁ h j_mid i')
              hMi hMl hMj_mid hMi'
            rw [hq1, congrFun hq2 m]
          rw [Finset.sum_congr rfl h_each, Finset.sum_sub_distrib]
          refine congrArg (· - _) ?_
          rw [Finset.sum_eq_single j]
          · simp only [↓reduceIte]
            have hIdR := h_id_right B col hBip (mOf T_A h i) (mOf T_B h j)
              (qOf T_A h i) (qOf T_B h j) (U₁ h i j) hMi hMj (hU₁_deg h i hi j hj)
            rw [hIdR]
          · intro j_mid _ hne
            simp only [Ne.symm hne, ↓reduceIte]
            rw [h_comp_zero_right_fn, h_comp_zero_left]
          · intro hnot
            exact absurd hj_mem hnot
        rw [Finset.sum_congr rfl h_merge, Finset.sum_sub_distrib]
        refine congrArg (_ - ·) ?_
        have h_quad :
            (∑ j ∈ Finset.range (khGetObjs T_B h).length,
              ∑ j_mid ∈ Finset.range (khGetObjs T_B h).length,
                ∑ l ∈ Finset.range (khGetObjs T_C h).length,
                  cobCompQ (mOf T_A h i) (mOf T_C h l) (mOf T_A h i')
                    (cobCompQ (mOf T_A h i) (mOf T_B h j) (mOf T_C h l) (U₁ h i j) (U₂ h j l))
                    (cobCompQ (mOf T_C h l) (mOf T_B h j_mid) (mOf T_A h i')
                      (V₂ h l j_mid) (V₁ h j_mid i')) m) =
            ∑ l ∈ Finset.range (khGetObjs T_C h).length,
              cobCompQ (mOf T_A h i) (mOf T_C h l) (mOf T_A h i')
                (compMap T_A T_B T_C U₁ U₂ h i l) (compMap T_C T_B T_A V₂ V₁ h l i') m := by
          trans (∑ j ∈ Finset.range (khGetObjs T_B h).length,
            ∑ l ∈ Finset.range (khGetObjs T_C h).length,
              cobCompQ (mOf T_A h i) (mOf T_C h l) (mOf T_A h i')
                (cobCompQ (mOf T_A h i) (mOf T_B h j) (mOf T_C h l) (U₁ h i j) (U₂ h j l))
                (compMap T_C T_B T_A V₂ V₁ h l i') m)
          · refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun l _ => ?_)
            dsimp only [compMap]
            rw [h_comp_sum_right]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun l _ => ?_)
            dsimp only [compMap]
            rw [h_comp_sum_left]
        exact h_quad

      rw [add_add_add_comm, hA1B1, hA2B2, sub_add_sub_cancel]

  have hClause4 : ∀ (B : List ℕ) (col : ℕ → Bool) (T₁ T₂ T₃ : KhTangleComplex),
      TangleHomotopyEquiv B col T₁ T₂ →
      TangleHomotopyEquiv B col T₂ T₃ →
      TangleHomotopyEquiv B col T₁ T₃ := by
    intro B col T₁ T₂ T₃ hEq₁₂ hEq₂₃
    obtain ⟨hV₁, hV₂, F₁, G₁, H₁, K₁,
      hF₁_deg, hG₁_deg, hH₁_deg, hK₁_deg,
      hF₁_ch, hG₁_ch, hH₁_ht, hK₁_ht⟩ := hEq₁₂
    obtain ⟨_, hV₃, F₂, G₂, H₂, K₂,
      hF₂_deg, hG₂_deg, hH₂_deg, hK₂_deg,
      hF₂_ch, hG₂_ch, hH₂_ht, hK₂_ht⟩ := hEq₂₃
    obtain ⟨hF₁₃_deg, hH₁₃_deg, hF₁₃_ch, hH₁₃_ht⟩ :=
      h_half_trans B col T₁ T₂ T₃ F₁ G₁ H₁ F₂ G₂ H₂ hV₁ hV₂ hV₃
        hF₁_deg hG₁_deg hH₁_deg hF₂_deg hH₂_deg
        hF₁_ch hG₁_ch hF₂_ch hH₁_ht hH₂_ht
    obtain ⟨hG₃₁_deg, hK₃₁_deg, hG₃₁_ch, hK₃₁_ht⟩ :=
      h_half_trans B col T₃ T₂ T₁ G₂ F₂ K₂ G₁ F₁ K₁ hV₃ hV₂ hV₁
        hG₂_deg hF₂_deg hK₂_deg hG₁_deg hK₁_deg
        hG₂_ch hF₂_ch hG₁_ch hK₂_ht hK₁_ht
    exact ⟨hV₁, hV₃,
      compMap T₁ T₂ T₃ F₁ F₂,
      compMap T₃ T₂ T₁ G₂ G₁,
      compHtpy T₁ T₂ F₁ G₁ H₁ H₂,
      compHtpy T₃ T₂ G₂ F₂ K₂ K₁,
      hF₁₃_deg, hG₃₁_deg, hH₁₃_deg, hK₃₁_deg,
      hF₁₃_ch, hG₃₁_ch, hH₁₃_ht, hK₃₁_ht⟩

  exact ⟨hClause1, hClause2, hClause3, hClause4⟩


theorem kh_elim_subcomplex_and_init_spec : TrieAndFracSpec → BipartiteCobordismSpec → KhHomotopyCatSpec →
    ∀ (B : List ℕ) (col : ℕ → Bool) (T : KhTangleComplex) (h : ℤ),
      ValidTangleComplex B col T →
      (let oH := khGetObjs T h
       let oH1 := khGetObjs T (h + 1)
       let dH := khGetDiff T h
       let nS := oH.length
       let nT := oH1.length
       let (ms, idL1, idL2) := khInternMatchings oH oH1
       let mTable := (List.range ms.length).foldl (fun tr i => khTrieSet tr i (ms[i]?)) .empty
       let idH := (List.range nS).foldl (fun tr s => khTrieSet tr s (idL1[s]?)) .empty
       let idH1 := (List.range nT).foldl (fun tr t => khTrieSet tr t (idL2[t]?)) .empty
       let aliveS0 := (List.range nS).foldl (fun tr s => khTrieSet tr s (some true)) .empty
       let aliveT0 := (List.range nT).foldl (fun tr t => khTrieSet tr t (some true)) .empty
       let (out0, in0) := dH.foldl (fun (oAcc, iAcc) ((s, t), lc) =>
         if lc.isEmpty then (oAcc, iAcc)
         else (khTrieSet2 oAcc s t (some lc), khTrieSet2 iAcc t s (some lc))) (.empty, .empty)
       (∀ s < nS, ∃ mid,
         khTrieGet idH s = some (mid, (oH.getD s ([], 0)).2) ∧
         khTrieGet mTable mid = some (oH.getD s ([], 0)).1) ∧
       (∀ t < nT, ∃ mid,
         khTrieGet idH1 t = some (mid, (oH1.getD t ([], 0)).2) ∧
         khTrieGet mTable mid = some (oH1.getD t ([], 0)).1) ∧
       ElimTrieState B T h aliveS0 aliveT0 out0 in0 ∧
       TangleHomotopyEquiv B col (khBuildElimSubComplex T h aliveS0 aliveT0 out0) T) ∧
      (∀ (aliveS aliveT : KhNatTrie Bool) (outF inT : KhNatTrie (KhNatTrie KhCobLinComb)),
        ElimTrieState B T h aliveS aliveT outF inT →
        let T_sub := khBuildElimSubComplex T h aliveS aliveT outF
        let survS := (List.range (khGetObjs T h).length).filter (fun s => (khTrieGet aliveS s).getD false)
        let survT := (List.range (khGetObjs T (h + 1)).length).filter (fun t => (khTrieGet aliveT t).getD false)
        ValidTanglePreComplex B col T_sub ∧
        khGetObjs T_sub h = survS.map (fun s => (khGetObjs T h).getD s ([], 0)) ∧
        khGetObjs T_sub (h + 1) = survT.map (fun t => (khGetObjs T (h + 1)).getD t ([], 0)) ∧
        (∀ a : ℤ, a ≠ h → a ≠ h + 1 → khGetObjs T_sub a = khGetObjs T a) ∧
        (∀ i < survS.length, ∀ j < survT.length,
          tangleDiffEntry T_sub h i j = evalOutTrie outF (survS.getD i 0) (survT.getD j 0)) ∧
        (∀ a < (khGetObjs T (h - 1)).length, ∀ i < survS.length,
          tangleDiffEntry T_sub (h - 1) a i = tangleDiffEntry T (h - 1) a (survS.getD i 0)) ∧
        (∀ j < survT.length, ∀ b < (khGetObjs T (h + 2)).length,
          tangleDiffEntry T_sub (h + 1) j b = tangleDiffEntry T (h + 1) (survT.getD j 0) b) ∧
        (∀ k : ℤ, k ≠ h - 1 → k ≠ h → k ≠ h + 1 → ∀ a b : ℕ,
          tangleDiffEntry T_sub k a b = tangleDiffEntry T k a b)) :=
by
  intro hTF hCob hCat B col T h hValid
  have hCanEmp : ∀ {α : Type}, IsCanonicalTrie (.empty : KhNatTrie α) := @hTF.1
  have hCanSet : ∀ {α : Type} (t : KhNatTrie α) (k : ℕ) (val : Option α),
      IsCanonicalTrie t → IsCanonicalTrie (khTrieSet t k val) := @hTF.2.1
  have hCan2Emp : ∀ {α : Type}, IsCanonicalTrie2 (.empty : KhNatTrie (KhNatTrie α)) := @hTF.2.2.1
  have hCan2Set : ∀ {α : Type} (t : KhNatTrie (KhNatTrie α)) (k1 k2 : ℕ) (val : Option α),
      IsCanonicalTrie2 t → IsCanonicalTrie2 (khTrieSet2 t k1 k2 val) := @hTF.2.2.2.1
  have hGetSet : ∀ {α : Type} (t : KhNatTrie α) (k : ℕ) (val : Option α) (k' : ℕ),
      khTrieGet (khTrieSet t k val) k' = if k' = k then val else khTrieGet t k' := @hTF.2.2.2.2.1
  have hGet2Set2 : ∀ {α : Type} (t : KhNatTrie (KhNatTrie α)) (k1 k2 : ℕ) (val : Option α) (k1' k2' : ℕ),
      khTrieGet2 (khTrieSet2 t k1 k2 val) k1' k2' =
        if k1' = k1 ∧ k2' = k2 then val else khTrieGet2 t k1' k2' := @hTF.2.2.2.2.2.1
  have hToListSpec : ∀ {α : Type} (t : KhNatTrie α), IsCanonicalTrie t →
      ((khTrieToList t).map Prod.fst).Nodup ∧
      (∀ k x, (k, x) ∈ khTrieToList t ↔ khTrieGet t k = some x) := @hTF.2.2.2.2.2.2.2.2.2.2.1
  have hIntLe : ∀ a b : ℤ, khIntLe a b = true ↔ a ≤ b := hTF.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hIntEq : ∀ a b : ℤ, khIntEq a b = true ↔ a = b := hTF.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMatchEq : ∀ M0 M1 : KhMatching, khMatchingEq M0 M1 = true ↔ M0 = M1 := hCob.1
  have hExtEquiv := hCat.2.2.1

  
  have h_getD_mem_nat : ∀ (xs : List ℕ) (i : ℕ), i < xs.length → xs.getD i 0 ∈ xs := by
    intro xs i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi

  have h_getD_mem_obj : ∀ (xs : List (KhMatching × ℤ)) (i : ℕ),
      i < xs.length → xs.getD i ([], 0) ∈ xs := by
    intro xs i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi

  have h_getD_map_obj : ∀ (xs : List ℕ) (f : ℕ → KhMatching × ℤ) (i : ℕ),
      i < xs.length → (xs.map f).getD i ([], 0) = f (xs.getD i 0) := by
    intro xs f i hi
    have hi_map : i < (xs.map f).length := by simpa using hi
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi_map, List.getElem?_eq_getElem hi]
    simp

  have h_pw_filterMap_nodup : ∀ {α β : Type} (R : α → α → Prop) (l : List α) (f : α → Option β),
      List.Pairwise R l →
      (∀ x y z, R x y → f x = some z → f y = some z → False) →
      (l.filterMap f).Nodup := by
    intro α β R l f hpw hinj
    induction hpw with
    | nil => simp
    | @cons a as ha_rel _ ih =>
        simp only [List.filterMap_cons]
        cases hfa : f a with
        | none => exact ih
        | some b =>
            rw [List.nodup_cons]
            refine ⟨?_, ih⟩
            rw [List.mem_filterMap]
            rintro ⟨y, hy, hfy⟩
            exact hinj a y b (ha_rel y hy) hfa hfy

  have h_pw_flatMap_nodup : ∀ {α β : Type} (R : α → α → Prop) (l : List α) (f : α → List β),
      List.Pairwise R l →
      (∀ x ∈ l, (f x).Nodup) →
      (∀ x y z, R x y → z ∈ f x → z ∈ f y → False) →
      (l.flatMap f).Nodup := by
    intro α β R l f hpw hnd hdisj
    induction hpw with
    | nil => simp
    | @cons a as ha_rel _ ih =>
        simp only [List.flatMap_cons]
        rw [List.nodup_append]
        refine ⟨hnd a List.mem_cons_self, ih (fun x hx => hnd x (List.mem_cons_of_mem a hx)), ?_⟩
        intro z hz1 b hz2 hzb
        subst hzb
        rw [List.mem_flatMap] at hz2
        obtain ⟨y, hy, hzy⟩ := hz2
        exact hdisj a y z (ha_rel y hy) hz1 hzy

  let ValidEdgesLocal (objs0 objs1 : List (KhMatching × ℤ))
      (diff : List ((ℕ × ℕ) × KhCobLinComb)) : Prop :=
    (diff.map Prod.fst).Nodup ∧
    (∀ e ∈ diff,
      e.1.1 < objs0.length ∧
      e.1.2 < objs1.length ∧
      e.2 ≠ [] ∧
      (e.2.map Prod.fst).Nodup ∧
      (∀ mv ∈ e.2, IsWfFrac mv.2 ∧ khFracIsZero mv.2 = false) ∧
      IsDegZeroCob B
        (objs0.getD e.1.1 ([], 0)).1
        (objs1.getD e.1.2 ([], 0)).1
        (objs0.getD e.1.1 ([], 0)).2
        (objs1.getD e.1.2 ([], 0)).2
        (evalCobLc e.2))

  let evalDiffLocal (diff : List ((ℕ × ℕ) × KhCobLinComb)) (s t : ℕ) : ℕ → ℚ :=
    match diff.find? (fun e => Nat.beq e.1.1 s && Nat.beq e.1.2 t) with
    | some (_, lc) => evalCobLc lc
    | none => fun _ => 0

  have h_nodup_find_some : ∀ (diff : List ((ℕ × ℕ) × KhCobLinComb)) (u v : ℕ) (lc : KhCobLinComb),
      (diff.map Prod.fst).Nodup → ((u, v), lc) ∈ diff →
      diff.find? (fun e => Nat.beq e.1.1 u && Nat.beq e.1.2 v) = some ((u, v), lc) := by
    intro diff u v lc hnd hmem
    have hpw : List.Pairwise (fun e1 e2 : (ℕ × ℕ) × KhCobLinComb => e1.1 ≠ e2.1) diff :=
      List.pairwise_map.mp hnd
    have h_key_inj : ∀ e1 ∈ diff, ∀ e2 ∈ diff, e1.1 = e2.1 → e1 = e2 := by
      clear hnd hmem
      induction hpw with
      | nil => intro _ h1; cases h1
      | @cons a as ha_ne _ ih =>
          intro e1 he1 e2 he2 heq
          rcases List.mem_cons.mp he1 with rfl | he1' <;>
            rcases List.mem_cons.mp he2 with rfl | he2'
          · rfl
          · exact absurd heq (ha_ne e2 he2')
          · exact absurd heq.symm (ha_ne e1 he1')
          · exact ih e1 he1' e2 he2' heq
    cases hf : diff.find? (fun e => Nat.beq e.1.1 u && Nat.beq e.1.2 v) with
    | none =>
        have hnone := List.find?_eq_none.mp hf ((u, v), lc) hmem
        simp at hnone
    | some e =>
        have he_mem := List.mem_of_find?_eq_some hf
        have he_pred := List.find?_some hf
        rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at he_pred
        have he1 : e.1 = (u, v) := Prod.ext he_pred.1 he_pred.2
        exact congrArg some (h_key_inj e he_mem ((u, v), lc) hmem he1)

  have h_find_none_of_not_mem : ∀ (diff : List ((ℕ × ℕ) × KhCobLinComb)) (u v : ℕ),
      (∀ lc, ((u, v), lc) ∉ diff) →
      diff.find? (fun e => Nat.beq e.1.1 u && Nat.beq e.1.2 v) = none := by
    intro diff u v hnot
    rw [List.find?_eq_none]
    rintro ⟨⟨u', v'⟩, lc⟩ hmem hpred
    rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at hpred
    rcases hpred with ⟨rfl, rfl⟩
    exact hnot lc hmem

  
  have h_ins_mem : ∀ (d : KhTangleDeg) (xs : List KhTangleDeg) (z : KhTangleDeg),
      z ∈ khInsertDeg d xs ↔ z = d ∨ z ∈ xs := by
    intro d xs
    induction xs with
    | nil =>
        intro z
        simp [khInsertDeg]
    | cons x rest ih =>
        intro z
        unfold khInsertDeg
        cases khIntLe d.h x.h
        · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]
          exact or_left_comm
        · simp only [↓reduceIte, List.mem_cons]

  have h_ins_pw : ∀ (d : KhTangleDeg) (xs : List KhTangleDeg),
      List.Pairwise (fun d1 d2 => d1.h < d2.h) xs →
      (∀ x ∈ xs, x.h ≠ d.h) →
      List.Pairwise (fun d1 d2 => d1.h < d2.h) (khInsertDeg d xs) := by
    intro d xs
    induction xs with
    | nil =>
        intro _ _
        simp [khInsertDeg]
    | cons x rest ih =>
        intro hpw hne_all
        rw [List.pairwise_cons] at hpw
        obtain ⟨hx_lt, hrest_pw⟩ := hpw
        have hx_ne : x.h ≠ d.h := hne_all x List.mem_cons_self
        have hrest_ne : ∀ y ∈ rest, y.h ≠ d.h :=
          fun y hy => hne_all y (List.mem_cons_of_mem x hy)
        unfold khInsertDeg
        cases hle : khIntLe d.h x.h
        · have hnle : ¬(d.h ≤ x.h) := by rw [← hIntLe]; simp [hle]
          have hlt : x.h < d.h := by omega
          simp only [Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
          refine ⟨?_, ih hrest_pw hrest_ne⟩
          intro z hz
          rcases (h_ins_mem d rest z).mp hz with rfl | hz_rest
          · exact hlt
          · exact hx_lt z hz_rest
        · have hle' : d.h ≤ x.h := (hIntLe _ _).mp hle
          have hlt : d.h < x.h := by omega
          simp only [↓reduceIte, List.pairwise_cons]
          refine ⟨?_, hx_lt, hrest_pw⟩
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz_rest
          · exact hlt
          · exact lt_trans hlt (hx_lt z hz_rest)

  have h_pw_deg_eq : ∀ (xs : List KhTangleDeg),
      List.Pairwise (fun d1 d2 => d1.h < d2.h) xs →
      ∀ d1 ∈ xs, ∀ d2 ∈ xs, d1.h = d2.h → d1 = d2 := by
    intro xs hpw
    induction hpw with
    | nil => intro _ h1; cases h1
    | @cons x rest hx_lt _ ih =>
        intro d1 hd1 d2 hd2 heq
        rcases List.mem_cons.mp hd1 with rfl | hd1' <;>
          rcases List.mem_cons.mp hd2 with rfl | hd2'
        · rfl
        · have := hx_lt d2 hd2'; omega
        · have := hx_lt d1 hd1'; omega
        · exact ih d1 hd1' d2 hd2' heq

  have h_deg_find_some : ∀ (xs : List KhTangleDeg) (d : KhTangleDeg) (a : ℤ),
      List.Pairwise (fun d1 d2 => d1.h < d2.h) xs →
      d ∈ xs → d.h = a →
      xs.find? (fun x => khIntEq x.h a) = some d := by
    intro xs d a hpw hd hda
    cases hf : xs.find? (fun x => khIntEq x.h a) with
    | none =>
        have hnone := List.find?_eq_none.mp hf d hd
        rw [hIntEq] at hnone
        exact absurd hda hnone
    | some d' =>
        have hd'_mem := List.mem_of_find?_eq_some hf
        have hd'_pred := List.find?_some hf
        have hd'_eq := (hIntEq _ _).mp hd'_pred
        exact congrArg some (h_pw_deg_eq xs hpw d' hd'_mem d hd (hd'_eq.trans hda.symm))

  have h_deg_find_none : ∀ (xs : List KhTangleDeg) (a : ℤ),
      (∀ d ∈ xs, d.h ≠ a) →
      xs.find? (fun x => khIntEq x.h a) = none := by
    intro xs a hall
    rw [List.find?_eq_none]
    intro d hd
    rw [hIntEq]
    exact hall d hd

  have h_deg_find_congr : ∀ (xs1 xs2 : List KhTangleDeg) (a : ℤ),
      List.Pairwise (fun d1 d2 => d1.h < d2.h) xs1 →
      List.Pairwise (fun d1 d2 => d1.h < d2.h) xs2 →
      (∀ d, (d ∈ xs1 ∧ d.h = a) ↔ (d ∈ xs2 ∧ d.h = a)) →
      xs1.find? (fun x => khIntEq x.h a) = xs2.find? (fun x => khIntEq x.h a) := by
    intro xs1 xs2 a hpw1 hpw2 hiff
    cases hf1 : xs1.find? (fun x => khIntEq x.h a) with
    | none =>
        symm
        apply h_deg_find_none
        intro d hd2 hda
        obtain ⟨hd1, _⟩ := (hiff d).mpr ⟨hd2, hda⟩
        have hnone := List.find?_eq_none.mp hf1 d hd1
        rw [hIntEq] at hnone
        exact hnone hda
    | some d =>
        have hd1 := List.mem_of_find?_eq_some hf1
        have hd1_pred := List.find?_some hf1
        have hda := (hIntEq _ _).mp hd1_pred
        obtain ⟨hd2, _⟩ := (hiff d).mp ⟨hd1, hda⟩
        exact (h_deg_find_some xs2 d a hpw2 hd2 hda).symm

  have h_set_deg : ∀ (degs : List KhTangleDeg) (k : ℤ)
      (objs : List (KhMatching × ℤ)) (diff : List ((ℕ × ℕ) × KhCobLinComb)),
      List.Pairwise (fun d1 d2 => d1.h < d2.h) degs →
      (∀ d ∈ degs, ¬(d.objs.isEmpty = true ∧ d.diff.isEmpty = true)) →
      let degs' := khSetDeg degs k objs diff
      List.Pairwise (fun d1 d2 => d1.h < d2.h) degs' ∧
      (∀ d ∈ degs', ¬(d.objs.isEmpty = true ∧ d.diff.isEmpty = true)) ∧
      (∀ (F : List ℕ) (a : ℤ),
        khGetObjs { frontier := F, degs := degs' } a =
          if a = k then objs else khGetObjs { frontier := F, degs := degs } a) ∧
      (∀ (F : List ℕ) (a : ℤ),
        khGetDiff { frontier := F, degs := degs' } a =
          if a = k then diff else khGetDiff { frontier := F, degs := degs } a) := by
    intro degs k objs diff hpw hne
    let filtered := degs.filter (fun d => !khIntEq d.h k)
    have hpw_filt : List.Pairwise (fun d1 d2 => d1.h < d2.h) filtered := hpw.filter _
    have hmem_filt : ∀ d : KhTangleDeg, d ∈ filtered ↔ d ∈ degs ∧ d.h ≠ k := by
      intro d
      simp only [filtered, List.mem_filter, Bool.not_eq_true', Bool.eq_false_iff, Ne, hIntEq]
    dsimp only
    unfold khSetDeg
    change List.Pairwise _ (if objs.isEmpty && diff.isEmpty then filtered
        else khInsertDeg (KhTangleDeg.mk k objs diff) filtered) ∧ _
    cases hEmp : (objs.isEmpty && diff.isEmpty)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      let dNew := KhTangleDeg.mk k objs diff
      have hpw' : List.Pairwise (fun d1 d2 => d1.h < d2.h) (khInsertDeg dNew filtered) :=
        h_ins_pw dNew filtered hpw_filt (fun x hx => ((hmem_filt x).mp hx).2)
      refine ⟨hpw', ?_, ?_, ?_⟩
      · intro d hd
        rcases (h_ins_mem dNew filtered d).mp hd with rfl | hd_filt
        · rintro ⟨ho, hdf⟩
          dsimp [dNew] at ho hdf
          rw [ho, hdf] at hEmp
          cases hEmp
        · exact hne d (((hmem_filt d).mp hd_filt).1)
      · intro F a
        by_cases hak : a = k
        · subst hak
          simp only [↓reduceIte, khGetObjs]
          rw [h_deg_find_some (khInsertDeg dNew filtered) dNew a hpw'
              ((h_ins_mem dNew filtered dNew).mpr (Or.inl rfl)) rfl]
        · simp only [hak, ↓reduceIte, khGetObjs]
          rw [h_deg_find_congr (khInsertDeg dNew filtered) degs a hpw' hpw]
          intro d
          rw [h_ins_mem, hmem_filt]
          constructor
          · rintro ⟨rfl | ⟨hd_in, _⟩, hda⟩
            · exact absurd hda.symm hak
            · exact ⟨hd_in, hda⟩
          · rintro ⟨hd_in, hda⟩
            exact ⟨Or.inr ⟨hd_in, fun hdk => hak (hda.symm.trans hdk)⟩, hda⟩
      · intro F a
        by_cases hak : a = k
        · subst hak
          simp only [↓reduceIte, khGetDiff]
          rw [h_deg_find_some (khInsertDeg dNew filtered) dNew a hpw'
              ((h_ins_mem dNew filtered dNew).mpr (Or.inl rfl)) rfl]
        · simp only [hak, ↓reduceIte, khGetDiff]
          rw [h_deg_find_congr (khInsertDeg dNew filtered) degs a hpw' hpw]
          intro d
          rw [h_ins_mem, hmem_filt]
          constructor
          · rintro ⟨rfl | ⟨hd_in, _⟩, hda⟩
            · exact absurd hda.symm hak
            · exact ⟨hd_in, hda⟩
          · rintro ⟨hd_in, hda⟩
            exact ⟨Or.inr ⟨hd_in, fun hdk => hak (hda.symm.trans hdk)⟩, hda⟩
    · simp only [↓reduceIte]
      rw [Bool.and_eq_true, List.isEmpty_iff, List.isEmpty_iff] at hEmp
      rcases hEmp with ⟨rfl, rfl⟩
      refine ⟨hpw_filt, ?_, ?_, ?_⟩
      · intro d hd
        exact hne d (((hmem_filt d).mp hd).1)
      · intro F a
        by_cases hak : a = k
        · subst hak
          simp only [↓reduceIte, khGetObjs]
          rw [h_deg_find_none filtered a (fun d hd => ((hmem_filt d).mp hd).2)]
        · simp only [hak, ↓reduceIte, khGetObjs]
          rw [h_deg_find_congr filtered degs a hpw_filt hpw]
          intro d
          rw [hmem_filt]
          exact ⟨fun ⟨ ⟨hd_in, _⟩, hda⟩ => ⟨hd_in, hda⟩,
                 fun ⟨hd_in, hda⟩ => ⟨⟨hd_in, fun hdk => hak (hda.symm.trans hdk)⟩, hda⟩⟩
      · intro F a
        by_cases hak : a = k
        · subst hak
          simp only [↓reduceIte, khGetDiff]
          rw [h_deg_find_none filtered a (fun d hd => ((hmem_filt d).mp hd).2)]
        · simp only [hak, ↓reduceIte, khGetDiff]
          rw [h_deg_find_congr filtered degs a hpw_filt hpw]
          intro d
          rw [hmem_filt]
          exact ⟨fun ⟨⟨hd_in, _⟩, hda⟩ => ⟨hd_in, hda⟩,
                 fun ⟨hd_in, hda⟩ => ⟨⟨hd_in, fun hdk => hak (hda.symm.trans hdk)⟩, hda⟩⟩

  
  have h_surv_fold : ∀ (objs : List (KhMatching × ℤ)) (alive : KhNatTrie Bool) (k : ℕ),
      k ≤ objs.length →
      let pred : ℕ → Bool := fun s => (khTrieGet alive s).getD false
      let surv := (List.range k).filter pred
      let res := (List.range k).foldl (fun (mp, lst) s =>
        if (khTrieGet alive s).getD false then
          match objs[s]? with
          | some obj => (khTrieSet mp s (some lst.length), obj :: lst)
          | none => (mp, lst)
        else (mp, lst)) (.empty, [])
      res.2.reverse = surv.map (fun s => objs.getD s ([], 0)) ∧
      (∀ i < surv.length, khTrieGet res.1 (surv.getD i 0) = some i) ∧
      (∀ s ns : ℕ, khTrieGet res.1 s = some ns → ns < surv.length ∧ surv.getD ns 0 = s) := by
    intro objs alive k
    induction k with
    | zero =>
        intro _
        dsimp only
        refine ⟨rfl, ?_, ?_⟩
        · intro i hi; simp at hi
        · intro s ns hget; simp [khTrieGet] at hget
    | succ k ih =>
        intro hk1
        have hk : k < objs.length := by omega
        obtain ⟨ih_rev, ih_get, ih_inv⟩ := ih (by omega)
        let pred : ℕ → Bool := fun s => (khTrieGet alive s).getD false
        let surv_k := (List.range k).filter pred
        let stepFn : (KhNatTrie ℕ × List (KhMatching × ℤ)) → ℕ → (KhNatTrie ℕ × List (KhMatching × ℤ)) :=
          fun (mp, lst) s =>
            if (khTrieGet alive s).getD false then
              match objs[s]? with
              | some obj => (khTrieSet mp s (some lst.length), obj :: lst)
              | none => (mp, lst)
            else (mp, lst)
        let res_k := (List.range k).foldl stepFn (.empty, [])
        change res_k.2.reverse = surv_k.map (fun s => objs.getD s ([], 0)) at ih_rev
        change ∀ i < surv_k.length, khTrieGet res_k.1 (surv_k.getD i 0) = some i at ih_get
        change ∀ s ns : ℕ, khTrieGet res_k.1 s = some ns → ns < surv_k.length ∧ surv_k.getD ns 0 = s at ih_inv
        have h_len_rev : res_k.2.length = surv_k.length := by
          have := congrArg List.length ih_rev
          simpa using this
        have h_lt_k : ∀ i < surv_k.length, surv_k.getD i 0 < k := by
          intro i hi
          have hmem := h_getD_mem_nat surv_k i hi
          exact List.mem_range.mp (List.mem_filter.mp hmem).1
        dsimp only
        rw [List.range_succ, List.filter_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
        change (stepFn res_k k).2.reverse = (surv_k ++ List.filter pred [k]).map _ ∧
          (∀ i < (surv_k ++ List.filter pred [k]).length,
            khTrieGet (stepFn res_k k).1 ((surv_k ++ List.filter pred [k]).getD i 0) = some i) ∧
          (∀ s ns : ℕ, khTrieGet (stepFn res_k k).1 s = some ns →
            ns < (surv_k ++ List.filter pred [k]).length ∧
            (surv_k ++ List.filter pred [k]).getD ns 0 = s)
        rcases hres : res_k with ⟨mp_k, rev_k⟩
        rw [hres] at ih_rev ih_get ih_inv h_len_rev
        dsimp only at ih_rev ih_get ih_inv h_len_rev
        cases hpk : (khTrieGet alive k).getD false
        · have hpk' : pred k = false := hpk
          simp only [stepFn, List.filter_cons, List.filter_nil, hpk, hpk', Bool.false_eq_true,
            ↓reduceIte, List.append_nil]
          exact ⟨ih_rev, ih_get, ih_inv⟩
        · have hpk' : pred k = true := hpk
          have hobjs_k : objs[k]? = some (objs.getD k ([], 0)) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
          simp only [stepFn, List.filter_cons, List.filter_nil, hpk, hpk', ↓reduceIte, hobjs_k, h_len_rev]
          refine ⟨?_, ?_, ?_⟩
          · rw [List.reverse_cons, ih_rev, List.map_append, List.map_singleton]
          · intro i hi
            rw [List.length_append, List.length_singleton] at hi
            by_cases hi_lt : i < surv_k.length
            · have h_gd : (surv_k ++ [k]).getD i 0 = surv_k.getD i 0 := by
                rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                    List.getElem?_append_left hi_lt]
              have h_neq : surv_k.getD i 0 ≠ k := Nat.ne_of_lt (h_lt_k i hi_lt)
              rw [h_gd, hGetSet, if_neg h_neq]
              exact ih_get i hi_lt
            · have hi_eq : i = surv_k.length := by omega
              subst hi_eq
              have h_gd : (surv_k ++ [k]).getD surv_k.length 0 = k := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self]
                rfl
              rw [h_gd, hGetSet, if_pos rfl]
          · intro s ns hget
            rw [hGetSet] at hget
            by_cases hsk : s = k
            · subst hsk
              rw [if_pos rfl] at hget
              injection hget with hns
              subst hns
              refine ⟨by simp, ?_⟩
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self]
              rfl
            · rw [if_neg hsk] at hget
              obtain ⟨hns_lt, hns_gd⟩ := ih_inv s ns hget
              refine ⟨by simp; omega, ?_⟩
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hns_lt,
                  ← List.getD_eq_getElem?_getD]
              exact hns_gd

  have hConj2 : ∀ (aliveS aliveT : KhNatTrie Bool) (outF inT : KhNatTrie (KhNatTrie KhCobLinComb)),
      ElimTrieState B T h aliveS aliveT outF inT →
      let T_sub := khBuildElimSubComplex T h aliveS aliveT outF
      let survS := (List.range (khGetObjs T h).length).filter (fun s => (khTrieGet aliveS s).getD false)
      let survT := (List.range (khGetObjs T (h + 1)).length).filter (fun t => (khTrieGet aliveT t).getD false)
      ValidTanglePreComplex B col T_sub ∧
      khGetObjs T_sub h = survS.map (fun s => (khGetObjs T h).getD s ([], 0)) ∧
      khGetObjs T_sub (h + 1) = survT.map (fun t => (khGetObjs T (h + 1)).getD t ([], 0)) ∧
      (∀ a : ℤ, a ≠ h → a ≠ h + 1 → khGetObjs T_sub a = khGetObjs T a) ∧
      (∀ i < survS.length, ∀ j < survT.length,
        tangleDiffEntry T_sub h i j = evalOutTrie outF (survS.getD i 0) (survT.getD j 0)) ∧
      (∀ a < (khGetObjs T (h - 1)).length, ∀ i < survS.length,
        tangleDiffEntry T_sub (h - 1) a i = tangleDiffEntry T (h - 1) a (survS.getD i 0)) ∧
      (∀ j < survT.length, ∀ b < (khGetObjs T (h + 2)).length,
        tangleDiffEntry T_sub (h + 1) j b = tangleDiffEntry T (h + 1) (survT.getD j 0) b) ∧
      (∀ k : ℤ, k ≠ h - 1 → k ≠ h → k ≠ h + 1 → ∀ a b : ℕ,
        tangleDiffEntry T_sub k a b = tangleDiffEntry T k a b) := by
    intro aliveS aliveT outF inT hSt
    dsimp only
    let oH := khGetObjs T h
    let oH1 := khGetObjs T (h + 1)
    let nS := oH.length
    let nT := oH1.length
    let survS := (List.range nS).filter (fun s => (khTrieGet aliveS s).getD false)
    let survT := (List.range nT).filter (fun t => (khTrieGet aliveT t).getD false)
    let sFold := (List.range nS).foldl (fun (mp, lst) s =>
      if (khTrieGet aliveS s).getD false then
        match oH[s]? with
        | some obj => (khTrieSet mp s (some lst.length), obj :: lst)
        | none => (mp, lst)
      else (mp, lst)) (.empty, [])
    let sMap := sFold.1
    let newOH := sFold.2.reverse
    let tFold := (List.range nT).foldl (fun (mp, lst) t =>
      if (khTrieGet aliveT t).getD false then
        match oH1[t]? with
        | some obj => (khTrieSet mp t (some lst.length), obj :: lst)
        | none => (mp, lst)
      else (mp, lst)) (.empty, [])
    let tMap := tFold.1
    let newOH1 := tFold.2.reverse
    let newDH := (khTrieToList outF).flatMap (fun (s, rTrie) =>
      match khTrieGet sMap s with
      | none => []
      | some ns =>
          (khTrieToList rTrie).filterMap (fun (t, lc) =>
            match khTrieGet tMap t with
            | some nt => if lc.isEmpty then none else some ((ns, nt), lc)
            | none => none))
    let dHm1 := (khGetDiff T (h - 1)).filterMap (fun ((a, b), lc) =>
      (khTrieGet sMap b).map (fun nb => ((a, nb), lc)))
    let dHp1 := (khGetDiff T (h + 1)).filterMap (fun ((a, b), lc) =>
      (khTrieGet tMap a).map (fun na => ((na, b), lc)))
    let degs1 := khSetDeg T.degs (h - 1) (khGetObjs T (h - 1)) dHm1
    let degs2 := khSetDeg degs1 h newOH newDH
    let degs3 := khSetDeg degs2 (h + 1) newOH1 dHp1
    let T_sub : KhTangleComplex := { T with degs := degs3 }

    obtain ⟨hNewOH_eq, hsMap_get, hsMap_inv⟩ := h_surv_fold oH aliveS nS (le_refl _)
    obtain ⟨hNewOH1_eq, htMap_get, htMap_inv⟩ := h_surv_fold oH1 aliveT nT (le_refl _)
    change newOH = survS.map (fun s => oH.getD s ([], 0)) at hNewOH_eq
    change ∀ i < survS.length, khTrieGet sMap (survS.getD i 0) = some i at hsMap_get
    change ∀ s ns : ℕ, khTrieGet sMap s = some ns → ns < survS.length ∧ survS.getD ns 0 = s at hsMap_inv
    change newOH1 = survT.map (fun t => oH1.getD t ([], 0)) at hNewOH1_eq
    change ∀ j < survT.length, khTrieGet tMap (survT.getD j 0) = some j at htMap_get
    change ∀ t nt : ℕ, khTrieGet tMap t = some nt → nt < survT.length ∧ survT.getD nt 0 = t at htMap_inv

    obtain ⟨_, _, _, _, hCan2Out, _, _, hOutSpec⟩ := hSt

    
    have h_newDH_mem : ∀ e : (ℕ × ℕ) × KhCobLinComb,
        e ∈ newDH ↔ ∃ s t ns nt lc,
          e = ((ns, nt), lc) ∧
          khTrieGet sMap s = some ns ∧
          khTrieGet tMap t = some nt ∧
          khTrieGet2 outF s t = some lc := by
      intro e
      constructor
      · intro he
        rw [List.mem_flatMap] at he
        obtain ⟨⟨s, rTrie⟩, hs_in, he_row⟩ := he
        have hs_get : khTrieGet outF s = some rTrie :=
          ((hToListSpec outF hCan2Out.1).2 s rTrie).mp hs_in
        have hCan_r : IsCanonicalTrie rTrie := (hCan2Out.2 s rTrie hs_get).1
        dsimp only at he_row
        cases hsMap : khTrieGet sMap s with
        | none =>
            rw [hsMap] at he_row
            cases he_row
        | some ns =>
            rw [hsMap] at he_row
            dsimp only at he_row
            rw [List.mem_filterMap] at he_row
            obtain ⟨⟨t, lc⟩, ht_in, he_col⟩ := he_row
            dsimp only at he_col
            have ht_get : khTrieGet rTrie t = some lc :=
              ((hToListSpec rTrie hCan_r).2 t lc).mp ht_in
            have hout_get : khTrieGet2 outF s t = some lc := by
              unfold khTrieGet2
              rw [hs_get]
              exact ht_get
            cases htMap : khTrieGet tMap t with
            | none =>
                rw [htMap] at he_col
                cases he_col
            | some nt =>
                rw [htMap] at he_col
                cases hlc_emp : lc.isEmpty
                · rw [hlc_emp] at he_col
                  injection he_col with he_eq
                  exact ⟨s, t, ns, nt, lc, he_eq.symm, hsMap, htMap, hout_get⟩
                · rw [hlc_emp] at he_col
                  cases he_col
      · rintro ⟨s, t, ns, nt, lc, rfl, hsMap, htMap, hout_get⟩
        have hlc_ne : lc ≠ [] := (hOutSpec s t lc hout_get).2.2.1
        have hlc_emp : lc.isEmpty = false := by
          cases hb : lc.isEmpty
          · rfl
          · exact absurd (List.isEmpty_iff.mp hb) hlc_ne
        unfold khTrieGet2 at hout_get
        cases hs_get : khTrieGet outF s with
        | none =>
            rw [hs_get] at hout_get
            cases hout_get
        | some rTrie =>
            rw [hs_get] at hout_get
            have hs_in : (s, rTrie) ∈ khTrieToList outF :=
              ((hToListSpec outF hCan2Out.1).2 s rTrie).mpr hs_get
            have hCan_r : IsCanonicalTrie rTrie := (hCan2Out.2 s rTrie hs_get).1
            have ht_in : (t, lc) ∈ khTrieToList rTrie :=
              ((hToListSpec rTrie hCan_r).2 t lc).mpr hout_get
            rw [List.mem_flatMap]
            refine ⟨(s, rTrie), hs_in, ?_⟩
            dsimp only
            rw [hsMap]
            dsimp only
            rw [List.mem_filterMap]
            exact ⟨(t, lc), ht_in, by simp [htMap, hlc_emp]⟩

    
    have h_newDH_nodup : (newDH.map Prod.fst).Nodup := by
      dsimp only [newDH]
      rw [List.map_flatMap]
      have hpw_out : List.Pairwise (fun p1 p2 : ℕ × KhNatTrie KhCobLinComb => p1.1 ≠ p2.1)
          (khTrieToList outF) :=
        List.pairwise_map.mp (hToListSpec outF hCan2Out.1).1
      apply h_pw_flatMap_nodup _ (khTrieToList outF) _ hpw_out
      · rintro ⟨s, rTrie⟩ hs_in
        have hs_get : khTrieGet outF s = some rTrie :=
          ((hToListSpec outF hCan2Out.1).2 s rTrie).mp hs_in
        have hCan_r : IsCanonicalTrie rTrie := (hCan2Out.2 s rTrie hs_get).1
        have hpw_r : List.Pairwise (fun q1 q2 : ℕ × KhCobLinComb => q1.1 ≠ q2.1)
            (khTrieToList rTrie) :=
          List.pairwise_map.mp (hToListSpec rTrie hCan_r).1
        dsimp only
        cases hsMap : khTrieGet sMap s with
        | none => simp
        | some ns =>
            dsimp only
            rw [List.map_filterMap]
            apply h_pw_filterMap_nodup _ (khTrieToList rTrie) _ hpw_r
            rintro ⟨t1, lc1⟩ ⟨t2, lc2⟩ z ht_ne hf1 hf2
            dsimp only at ht_ne hf1 hf2
            cases ht1 : khTrieGet tMap t1 <;> rw [ht1] at hf1
            · cases hf1
            · rename_i nt1
              cases ht2 : khTrieGet tMap t2 <;> rw [ht2] at hf2
              · cases hf2
              · rename_i nt2
                cases hlc1 : lc1.isEmpty <;> rw [hlc1] at hf1
                · cases hlc2 : lc2.isEmpty <;> rw [hlc2] at hf2
                  · simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq] at hf1 hf2
                    have hnt_eq : nt1 = nt2 := (Prod.mk.inj (hf1.trans hf2.symm)).2
                    subst hnt_eq
                    have ht1_eq := (htMap_inv t1 nt1 ht1).2
                    have ht2_eq := (htMap_inv t2 nt1 ht2).2
                    exact ht_ne (ht1_eq.symm.trans ht2_eq)
                  · simp at hf2
                · simp at hf1
      · rintro ⟨s1, r1⟩ ⟨s2, r2⟩ z hs_ne hz1 hz2
        dsimp only at hs_ne hz1 hz2
        cases hs1 : khTrieGet sMap s1 <;> rw [hs1] at hz1
        · cases hz1
        · rename_i ns1
          cases hs2 : khTrieGet sMap s2 <;> rw [hs2] at hz2
          · cases hz2
          · rename_i ns2
            dsimp only at hz1 hz2
            rw [List.mem_map] at hz1 hz2
            obtain ⟨e1, he1_in, rfl⟩ := hz1
            obtain ⟨e2, he2_in, he2_eq⟩ := hz2
            rw [List.mem_filterMap] at he1_in he2_in
            obtain ⟨⟨t1, lc1⟩, _, hf1⟩ := he1_in
            obtain ⟨⟨t2, lc2⟩, _, hf2⟩ := he2_in
            dsimp only at hf1 hf2
            cases ht1 : khTrieGet tMap t1 <;> rw [ht1] at hf1
            · cases hf1
            · cases hlc1 : lc1.isEmpty <;> rw [hlc1] at hf1
              · cases ht2 : khTrieGet tMap t2 <;> rw [ht2] at hf2
                · cases hf2
                · cases hlc2 : lc2.isEmpty <;> rw [hlc2] at hf2
                  · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hf1 hf2
                    subst hf1; subst hf2
                    have hns_eq : ns2 = ns1 := (Prod.mk.inj he2_eq).1
                    rw [hns_eq] at hs2
                    have hs1_eq := (hsMap_inv s1 ns1 hs1).2
                    have hs2_eq := (hsMap_inv s2 ns1 hs2).2
                    exact hs_ne (hs1_eq.symm.trans hs2_eq)
                  · simp at hf2
              · simp at hf1

    have h_valid_newDH : ValidEdgesLocal newOH newOH1 newDH := by
      refine ⟨h_newDH_nodup, ?_⟩
      intro e he
      obtain ⟨s, t, ns, nt, lc, rfl, hsMap, htMap, hout_get⟩ := (h_newDH_mem e).mp he
      obtain ⟨hns_lt, hns_gd⟩ := hsMap_inv s ns hsMap
      obtain ⟨hnt_lt, hnt_gd⟩ := htMap_inv t nt htMap
      obtain ⟨_, _, hlc_ne, hlc_nd, hlc_wf, hlc_cob⟩ := hOutSpec s t lc hout_get
      have hlen_OH : newOH.length = survS.length := by rw [hNewOH_eq, List.length_map]
      have hlen_OH1 : newOH1.length = survT.length := by rw [hNewOH1_eq, List.length_map]
      have hgd_OH : newOH.getD ns ([], 0) = oH.getD s ([], 0) := by
        rw [hNewOH_eq, h_getD_map_obj survS _ ns hns_lt, hns_gd]
      have hgd_OH1 : newOH1.getD nt ([], 0) = oH1.getD t ([], 0) := by
        rw [hNewOH1_eq, h_getD_map_obj survT _ nt hnt_lt, hnt_gd]
      dsimp only
      refine ⟨by omega, by omega, hlc_ne, hlc_nd, hlc_wf, ?_⟩
      rw [hgd_OH, hgd_OH1]
      exact hlc_cob

    have h_eval_newDH : ∀ i < survS.length, ∀ j < survT.length,
        evalDiffLocal newDH i j = evalOutTrie outF (survS.getD i 0) (survT.getD j 0) := by
      intro i hi j hj
      let s := survS.getD i 0
      let t := survT.getD j 0
      have hs_get : khTrieGet sMap s = some i := hsMap_get i hi
      have ht_get : khTrieGet tMap t = some j := htMap_get j hj
      ext m
      dsimp only [evalDiffLocal, evalOutTrie]
      cases hout : khTrieGet2 outF s t with
      | none =>
          have hnot : ∀ lc, ((i, j), lc) ∉ newDH := by
            intro lc hmem
            obtain ⟨s', t', ns', nt', lc', heq, hs', ht', hout'⟩ := (h_newDH_mem _).mp hmem
            injection heq with hp hlc_eq
            injection hp with hns' hnt'
            subst hns'; subst hnt'
            have hs'_eq : s' = s := (hsMap_inv s' i hs').2.symm
            have ht'_eq : t' = t := (htMap_inv t' j ht').2.symm
            subst hs'_eq; subst ht'_eq
            rw [hout] at hout'
            cases hout'
          rw [h_find_none_of_not_mem newDH i j hnot]
      | some lc =>
          have hmem : ((i, j), lc) ∈ newDH :=
            (h_newDH_mem _).mpr ⟨s, t, i, j, lc, rfl, hs_get, ht_get, hout⟩
          rw [h_nodup_find_some newDH i j lc h_newDH_nodup hmem]

    
    have h_dHm1_nodup : (dHm1.map Prod.fst).Nodup := by
      dsimp only [dHm1]
      rw [List.map_filterMap]
      have hpw_hm1 : List.Pairwise (fun e1 e2 : (ℕ × ℕ) × KhCobLinComb => e1.1 ≠ e2.1)
          (khGetDiff T (h - 1)) :=
        List.pairwise_map.mp (hValid.2.2.2.2.2 (h - 1)).1
      apply h_pw_filterMap_nodup _ (khGetDiff T (h - 1)) _ hpw_hm1
      rintro ⟨⟨a1, b1⟩, lc1⟩ ⟨⟨a2, b2⟩, lc2⟩ z hne hf1 hf2
      dsimp only at hne hf1 hf2
      cases hb1 : khTrieGet sMap b1 <;> simp [hb1] at hf1
      rename_i nb1
      cases hb2 : khTrieGet sMap b2 <;> simp [hb2] at hf2
      rename_i nb2
      have ha_eq : a1 = a2 := (Prod.mk.inj (hf1.trans hf2.symm)).1
      have hnb_eq : nb1 = nb2 := (Prod.mk.inj (hf1.trans hf2.symm)).2
      subst ha_eq; subst hnb_eq
      have hb1_eq := (hsMap_inv b1 nb1 hb1).2
      have hb2_eq := (hsMap_inv b2 nb1 hb2).2
      exact hne (Prod.ext rfl (hb1_eq.symm.trans hb2_eq))

    have h_valid_dHm1 : ValidEdgesLocal (khGetObjs T (h - 1)) newOH dHm1 := by
      refine ⟨h_dHm1_nodup, ?_⟩
      intro e he
      rw [List.mem_filterMap] at he
      obtain ⟨⟨⟨a, b⟩, lc⟩, he_orig, hmap⟩ := he
      dsimp only at hmap
      cases hb : khTrieGet sMap b with
      | none => rw [hb] at hmap; cases hmap
      | some nb =>
          rw [hb] at hmap
          injection hmap with he_eq
          subst he_eq
          obtain ⟨hnb_lt, hnb_gd⟩ := hsMap_inv b nb hb
          have hEdge := (hValid.2.2.2.2.2 (h - 1)).2.1 ((a, b), lc) he_orig
          have h_hm1_p1 : h - 1 + 1 = h := sub_add_cancel h 1
          rw [h_hm1_p1] at hEdge
          have hlen_OH : newOH.length = survS.length := by rw [hNewOH_eq, List.length_map]
          have hgd_OH : newOH.getD nb ([], 0) = oH.getD b ([], 0) := by
            rw [hNewOH_eq, h_getD_map_obj survS _ nb hnb_lt, hnb_gd]
          dsimp only at hEdge ⊢
          refine ⟨hEdge.1, by omega, hEdge.2.2.1, hEdge.2.2.2.1, hEdge.2.2.2.2.1, ?_⟩
          rw [hgd_OH]
          exact hEdge.2.2.2.2.2

    have h_eval_dHm1 : ∀ a < (khGetObjs T (h - 1)).length, ∀ i < survS.length,
        evalDiffLocal dHm1 a i = evalDiffLocal (khGetDiff T (h - 1)) a (survS.getD i 0) := by
      intro a _ i hi
      let b := survS.getD i 0
      have hs_get : khTrieGet sMap b = some i := hsMap_get i hi
      have hmem_iff : ∀ lc : KhCobLinComb,
          ((a, i), lc) ∈ dHm1 ↔ ((a, b), lc) ∈ khGetDiff T (h - 1) := by
        intro lc
        dsimp only [dHm1]
        rw [List.mem_filterMap]
        constructor
        · rintro ⟨⟨⟨a', b'⟩, lc'⟩, hmem, hmap⟩
          dsimp only at hmap
          cases hb' : khTrieGet sMap b' with
          | none => rw [hb'] at hmap; cases hmap
          | some nb' =>
              rw [hb'] at hmap
              injection hmap with heq
              injection heq with hp hlc_eq
              injection hp with ha_eq hnb_eq
              have hb'_eq : b' = b := by
                have h1 := (hsMap_inv b' nb' hb').2
                rw [hnb_eq] at h1
                exact h1.symm
              rw [ha_eq, hb'_eq, hlc_eq] at hmem
              exact hmem
        · intro hmem
          exact ⟨((a, b), lc), hmem, by simp [hs_get]⟩
      dsimp only [evalDiffLocal]
      cases hf : (khGetDiff T (h - 1)).find? (fun e => Nat.beq e.1.1 a && Nat.beq e.1.2 b) with
      | none =>
          have hnot : ∀ lc, ((a, i), lc) ∉ dHm1 := by
            intro lc hmem
            have hmem' := (hmem_iff lc).mp hmem
            have hnone := List.find?_eq_none.mp hf ((a, b), lc) hmem'
            simp at hnone
          rw [h_find_none_of_not_mem dHm1 a i hnot]
      | some e =>
          rcases e with ⟨⟨a', b'⟩, lc⟩
          have he_mem := List.mem_of_find?_eq_some hf
          have he_pred := List.find?_some hf
          rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at he_pred
          rcases he_pred with ⟨rfl, rfl⟩
          have hmem_sub := (hmem_iff lc).mpr he_mem
          rw [h_nodup_find_some dHm1 a' i lc h_dHm1_nodup hmem_sub]

    
    have h_dHp1_nodup : (dHp1.map Prod.fst).Nodup := by
      dsimp only [dHp1]
      rw [List.map_filterMap]
      have hpw_hp1 : List.Pairwise (fun e1 e2 : (ℕ × ℕ) × KhCobLinComb => e1.1 ≠ e2.1)
          (khGetDiff T (h + 1)) :=
        List.pairwise_map.mp (hValid.2.2.2.2.2 (h + 1)).1
      apply h_pw_filterMap_nodup _ (khGetDiff T (h + 1)) _ hpw_hp1
      rintro ⟨⟨a1, b1⟩, lc1⟩ ⟨⟨a2, b2⟩, lc2⟩ z hne hf1 hf2
      dsimp only at hne hf1 hf2
      cases ha1 : khTrieGet tMap a1 <;> simp [ha1] at hf1
      rename_i na1
      cases ha2 : khTrieGet tMap a2 <;> simp [ha2] at hf2
      rename_i na2
      have hna_eq : na1 = na2 := (Prod.mk.inj (hf1.trans hf2.symm)).1
      have hb_eq : b1 = b2 := (Prod.mk.inj (hf1.trans hf2.symm)).2
      subst hna_eq; subst hb_eq
      have ha1_eq := (htMap_inv a1 na1 ha1).2
      have ha2_eq := (htMap_inv a2 na1 ha2).2
      exact hne (Prod.ext (ha1_eq.symm.trans ha2_eq) rfl)

    have h_valid_dHp1 : ValidEdgesLocal newOH1 (khGetObjs T (h + 2)) dHp1 := by
      refine ⟨h_dHp1_nodup, ?_⟩
      intro e he
      rw [List.mem_filterMap] at he
      obtain ⟨⟨⟨a, b⟩, lc⟩, he_orig, hmap⟩ := he
      dsimp only at hmap
      cases ha : khTrieGet tMap a with
      | none => rw [ha] at hmap; cases hmap
      | some na =>
          rw [ha] at hmap
          injection hmap with he_eq
          subst he_eq
          obtain ⟨hna_lt, hna_gd⟩ := htMap_inv a na ha
          have hEdge := (hValid.2.2.2.2.2 (h + 1)).2.1 ((a, b), lc) he_orig
          have h_hp1_p1 : h + 1 + 1 = h + 2 := by omega
          rw [h_hp1_p1] at hEdge
          have hlen_OH1 : newOH1.length = survT.length := by rw [hNewOH1_eq, List.length_map]
          have hgd_OH1 : newOH1.getD na ([], 0) = oH1.getD a ([], 0) := by
            rw [hNewOH1_eq, h_getD_map_obj survT _ na hna_lt, hna_gd]
          dsimp only at hEdge ⊢
          refine ⟨by omega, hEdge.2.1, hEdge.2.2.1, hEdge.2.2.2.1, hEdge.2.2.2.2.1, ?_⟩
          rw [hgd_OH1]
          exact hEdge.2.2.2.2.2

    have h_eval_dHp1 : ∀ j < survT.length, ∀ b < (khGetObjs T (h + 2)).length,
        evalDiffLocal dHp1 j b = evalDiffLocal (khGetDiff T (h + 1)) (survT.getD j 0) b := by
      intro j hj b _
      let a := survT.getD j 0
      have ht_get : khTrieGet tMap a = some j := htMap_get j hj
      have hmem_iff : ∀ lc : KhCobLinComb,
          ((j, b), lc) ∈ dHp1 ↔ ((a, b), lc) ∈ khGetDiff T (h + 1) := by
        intro lc
        dsimp only [dHp1]
        rw [List.mem_filterMap]
        constructor
        · rintro ⟨⟨⟨a', b'⟩, lc'⟩, hmem, hmap⟩
          dsimp only at hmap
          cases ha' : khTrieGet tMap a' with
          | none => rw [ha'] at hmap; cases hmap
          | some na' =>
              rw [ha'] at hmap
              injection hmap with heq
              injection heq with hp hlc_eq
              injection hp with hna_eq hb_eq
              have ha'_eq : a' = a := by
                have h1 := (htMap_inv a' na' ha').2
                rw [hna_eq] at h1
                exact h1.symm
              rw [ha'_eq, hb_eq, hlc_eq] at hmem
              exact hmem
        · intro hmem
          exact ⟨((a, b), lc), hmem, by simp [ht_get]⟩
      dsimp only [evalDiffLocal]
      cases hf : (khGetDiff T (h + 1)).find? (fun e => Nat.beq e.1.1 a && Nat.beq e.1.2 b) with
      | none =>
          have hnot : ∀ lc, ((j, b), lc) ∉ dHp1 := by
            intro lc hmem
            have hmem' := (hmem_iff lc).mp hmem
            have hnone := List.find?_eq_none.mp hf ((a, b), lc) hmem'
            simp at hnone
          rw [h_find_none_of_not_mem dHp1 j b hnot]
      | some e =>
          rcases e with ⟨⟨a', b'⟩, lc⟩
          have he_mem := List.mem_of_find?_eq_some hf
          have he_pred := List.find?_some hf
          rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at he_pred
          rcases he_pred with ⟨rfl, rfl⟩
          have hmem_sub := (hmem_iff lc).mpr he_mem
          rw [h_nodup_find_some dHp1 j b' lc h_dHp1_nodup hmem_sub]

    
    obtain ⟨hpw1, hne1, hObjs1, hDiff1⟩ :=
      h_set_deg T.degs (h - 1) (khGetObjs T (h - 1)) dHm1 hValid.2.2.1 hValid.2.2.2.1
    obtain ⟨hpw2, hne2, hObjs2, hDiff2⟩ :=
      h_set_deg degs1 h newOH newDH hpw1 hne1
    obtain ⟨hpw3, hne3, hObjs3, hDiff3⟩ :=
      h_set_deg degs2 (h + 1) newOH1 dHp1 hpw2 hne2

    have hT_eta : ({ frontier := T.frontier, degs := T.degs } : KhTangleComplex) = T := by
      cases T; rfl

    have hSub_objs_h : khGetObjs T_sub h = newOH := by
      change khGetObjs { frontier := T.frontier, degs := degs3 } h = newOH
      rw [hObjs3, if_neg (by omega), hObjs2, if_pos rfl]

    have hSub_objs_h1 : khGetObjs T_sub (h + 1) = newOH1 := by
      change khGetObjs { frontier := T.frontier, degs := degs3 } (h + 1) = newOH1
      rw [hObjs3, if_pos rfl]

    have hSub_objs_oth : ∀ a : ℤ, a ≠ h → a ≠ h + 1 → khGetObjs T_sub a = khGetObjs T a := by
      intro a ha1 ha2
      change khGetObjs { frontier := T.frontier, degs := degs3 } a = khGetObjs T a
      rw [hObjs3, if_neg ha2, hObjs2, if_neg ha1, hObjs1, hT_eta]
      split_ifs with hahm1
      · subst hahm1; rfl
      · rfl

    have hSub_diff_hm1 : khGetDiff T_sub (h - 1) = dHm1 := by
      change khGetDiff { frontier := T.frontier, degs := degs3 } (h - 1) = dHm1
      rw [hDiff3, if_neg (by omega), hDiff2, if_neg (by omega), hDiff1, if_pos rfl]

    have hSub_diff_h : khGetDiff T_sub h = newDH := by
      change khGetDiff { frontier := T.frontier, degs := degs3 } h = newDH
      rw [hDiff3, if_neg (by omega), hDiff2, if_pos rfl]

    have hSub_diff_hp1 : khGetDiff T_sub (h + 1) = dHp1 := by
      change khGetDiff { frontier := T.frontier, degs := degs3 } (h + 1) = dHp1
      rw [hDiff3, if_pos rfl]

    have hSub_diff_oth : ∀ k : ℤ, k ≠ h - 1 → k ≠ h → k ≠ h + 1 →
        khGetDiff T_sub k = khGetDiff T k := by
      intro k hk1 hk2 hk3
      change khGetDiff { frontier := T.frontier, degs := degs3 } k = khGetDiff T k
      rw [hDiff3, if_neg hk3, hDiff2, if_neg hk2, hDiff1, if_neg hk1, hT_eta]

    have hPreValid : ValidTanglePreComplex B col T_sub := by
      refine ⟨hValid.1, hValid.2.1, hpw3, hne3, ?_, ?_⟩
      · intro k obj hobj
        by_cases hkh : k = h
        · subst hkh
          rw [hSub_objs_h, hNewOH_eq, List.mem_map] at hobj
          obtain ⟨s, hs_surv, rfl⟩ := hobj
          have hs_lt : s < nS := List.mem_range.mp (List.mem_filter.mp hs_surv).1
          exact hValid.2.2.2.2.1 k _ (h_getD_mem_obj oH s hs_lt)
        · by_cases hkh1 : k = h + 1
          · subst hkh1
            rw [hSub_objs_h1, hNewOH1_eq, List.mem_map] at hobj
            obtain ⟨t, ht_surv, rfl⟩ := hobj
            have ht_lt : t < nT := List.mem_range.mp (List.mem_filter.mp ht_surv).1
            exact hValid.2.2.2.2.1 (h + 1) _ (h_getD_mem_obj oH1 t ht_lt)
          · rw [hSub_objs_oth k hkh hkh1] at hobj
            exact hValid.2.2.2.2.1 k obj hobj
      · intro k
        change ValidEdgesLocal (khGetObjs T_sub k) (khGetObjs T_sub (k + 1)) (khGetDiff T_sub k)
        by_cases hk1 : k = h - 1
        · subst hk1
          have h_hm1_p1 : h - 1 + 1 = h := sub_add_cancel h 1
          rw [h_hm1_p1, hSub_objs_oth (h - 1) (by omega) (by omega), hSub_objs_h, hSub_diff_hm1]
          exact h_valid_dHm1
        · by_cases hk2 : k = h
          · subst hk2
            rw [hSub_objs_h, hSub_objs_h1, hSub_diff_h]
            exact h_valid_newDH
          · by_cases hk3 : k = h + 1
            · subst hk3
              have h_hp1_p1 : h + 1 + 1 = h + 2 := by omega
              rw [h_hp1_p1, hSub_objs_h1, hSub_objs_oth (h + 2) (by omega) (by omega), hSub_diff_hp1]
              exact h_valid_dHp1
            · rw [hSub_objs_oth k hk2 hk3,
                  hSub_objs_oth (k + 1) (by omega) (by omega),
                  hSub_diff_oth k hk1 hk2 hk3]
              exact ⟨(hValid.2.2.2.2.2 k).1, (hValid.2.2.2.2.2 k).2.1⟩

    change ValidTanglePreComplex B col T_sub ∧
      khGetObjs T_sub h = survS.map (fun s => oH.getD s ([], 0)) ∧
      khGetObjs T_sub (h + 1) = survT.map (fun t => oH1.getD t ([], 0)) ∧
      (∀ a : ℤ, a ≠ h → a ≠ h + 1 → khGetObjs T_sub a = khGetObjs T a) ∧
      (∀ i < survS.length, ∀ j < survT.length,
        tangleDiffEntry T_sub h i j = evalOutTrie outF (survS.getD i 0) (survT.getD j 0)) ∧
      (∀ a < (khGetObjs T (h - 1)).length, ∀ i < survS.length,
        tangleDiffEntry T_sub (h - 1) a i = tangleDiffEntry T (h - 1) a (survS.getD i 0)) ∧
      (∀ j < survT.length, ∀ b < (khGetObjs T (h + 2)).length,
        tangleDiffEntry T_sub (h + 1) j b = tangleDiffEntry T (h + 1) (survT.getD j 0) b) ∧
      (∀ k : ℤ, k ≠ h - 1 → k ≠ h → k ≠ h + 1 → ∀ a b : ℕ,
        tangleDiffEntry T_sub k a b = tangleDiffEntry T k a b)
    refine ⟨hPreValid, hSub_objs_h.trans hNewOH_eq, hSub_objs_h1.trans hNewOH1_eq,
      hSub_objs_oth, ?_, ?_, ?_, ?_⟩
    · intro i hi j hj
      change evalDiffLocal (khGetDiff T_sub h) i j = _
      rw [hSub_diff_h]
      exact h_eval_newDH i hi j hj
    · intro a ha i hi
      change evalDiffLocal (khGetDiff T_sub (h - 1)) a i = evalDiffLocal (khGetDiff T (h - 1)) a _
      rw [hSub_diff_hm1]
      exact h_eval_dHm1 a ha i hi
    · intro j hj b hb
      change evalDiffLocal (khGetDiff T_sub (h + 1)) j b = evalDiffLocal (khGetDiff T (h + 1)) _ b
      rw [hSub_diff_hp1]
      exact h_eval_dHp1 j hj b hb
    · intro k hk1 hk2 hk3 a b
      unfold tangleDiffEntry
      rw [hSub_diff_oth k hk1 hk2 hk3]

  
  have h_fold_range_trie : ∀ {α : Type} (N : ℕ) (f : ℕ → Option α),
      let tr := (List.range N).foldl (fun acc i => khTrieSet acc i (f i)) .empty
      IsCanonicalTrie tr ∧ ∀ k : ℕ, khTrieGet tr k = if k < N then f k else none := by
    intro α N f
    induction N with
    | zero =>
        dsimp only [List.range_zero, List.foldl_nil]
        exact ⟨hCanEmp, fun k => by simp [khTrieGet]⟩
    | succ N ih =>
        dsimp only
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        refine ⟨hCanSet _ N (f N) ih.1, ?_⟩
        intro k
        rw [hGetSet, ih.2 k]
        by_cases hkN : k = N
        · subst hkN
          simp
        · have hlt_iff : (k < N) ↔ (k < N + 1) := by omega
          simp [hkN, hlt_iff]

  let addM := fun (ms : List KhMatching) (M : KhMatching) =>
    match (List.range ms.length).find? (fun i => khMatchingEq (ms.getD i []) M) with
    | some i => (ms, i)
    | none => (ms ++ [M], ms.length)

  have h_addM : ∀ (ms : List KhMatching) (M : KhMatching),
      let res := addM ms M
      ms.length ≤ res.1.length ∧
      (∀ j < ms.length, res.1[j]? = ms[j]?) ∧
      res.2 < res.1.length ∧
      res.1[res.2]? = some M := by
    intro ms M
    dsimp only [addM]
    cases hf : (List.range ms.length).find? (fun i => khMatchingEq (ms.getD i []) M) with
    | none =>
        dsimp only
        refine ⟨by simp, fun j hj => List.getElem?_append_left hj, by simp, ?_⟩
        rw [List.getElem?_append_right (le_refl _), Nat.sub_self]
        rfl
    | some i =>
        dsimp only
        have hi_lt : i < ms.length := List.mem_range.mp (List.mem_of_find?_eq_some hf)
        have hi_pred := List.find?_some hf
        have hi_eq : ms.getD i [] = M := (hMatchEq _ _).mp hi_pred
        refine ⟨le_refl _, fun _ _ => rfl, hi_lt, ?_⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt, Option.getD_some] at hi_eq
        rw [List.getElem?_eq_getElem hi_lt, hi_eq]

  let internStep : (List KhMatching × List (ℕ × ℤ)) → (KhMatching × ℤ) →
      (List KhMatching × List (ℕ × ℤ)) :=
    fun (ms, acc) (M, q) =>
      let (ms', i) := addM ms M
      (ms', (i, q) :: acc)

  have h_intern_fold : ∀ (objs : List (KhMatching × ℤ)) (ms0 : List KhMatching),
      let out := objs.foldl internStep (ms0, [])
      let idOut := out.2.reverse
      ms0.length ≤ out.1.length ∧
      (∀ j < ms0.length, out.1[j]? = ms0[j]?) ∧
      idOut.length = objs.length ∧
      (∀ k < objs.length, ∃ mid,
        idOut[k]? = some (mid, (objs.getD k ([], 0)).2) ∧
        mid < out.1.length ∧
        out.1[mid]? = some (objs.getD k ([], 0)).1) := by
    intro objs ms0
    induction objs using List.reverseRecOn with
    | nil =>
        dsimp only [List.foldl_nil, List.reverse_nil, List.length_nil]
        refine ⟨le_refl _, fun _ _ => rfl, rfl, ?_⟩
        intro k hk; simp at hk
    | append_singleton ys y ih =>
        obtain ⟨ih_len, ih_pre, ih_idlen, ih_spec⟩ := ih
        change ms0.length ≤ (ys.foldl internStep (ms0, [])).1.length at ih_len
        change ∀ j < ms0.length, (ys.foldl internStep (ms0, [])).1[j]? = ms0[j]? at ih_pre
        change (ys.foldl internStep (ms0, [])).2.reverse.length = ys.length at ih_idlen
        change ∀ k < ys.length, ∃ mid,
          (ys.foldl internStep (ms0, [])).2.reverse[k]? = some (mid, (ys.getD k ([], 0)).2) ∧
          mid < (ys.foldl internStep (ms0, [])).1.length ∧
          (ys.foldl internStep (ms0, [])).1[mid]? = some (ys.getD k ([], 0)).1 at ih_spec
        change ms0.length ≤ ((ys ++ [y]).foldl internStep (ms0, [])).1.length ∧
          (∀ j < ms0.length, ((ys ++ [y]).foldl internStep (ms0, [])).1[j]? = ms0[j]?) ∧
          ((ys ++ [y]).foldl internStep (ms0, [])).2.reverse.length = (ys ++ [y]).length ∧
          (∀ k < (ys ++ [y]).length, ∃ mid,
            ((ys ++ [y]).foldl internStep (ms0, [])).2.reverse[k]? =
              some (mid, ((ys ++ [y]).getD k ([], 0)).2) ∧
            mid < ((ys ++ [y]).foldl internStep (ms0, [])).1.length ∧
            ((ys ++ [y]).foldl internStep (ms0, [])).1[mid]? =
              some ((ys ++ [y]).getD k ([], 0)).1)
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        rcases hprev : ys.foldl internStep (ms0, []) with ⟨msP, revP⟩
        rw [hprev] at ih_len ih_pre ih_idlen ih_spec
        dsimp only at ih_len ih_pre ih_idlen ih_spec
        rcases y with ⟨My, qy⟩
        obtain ⟨hAdd_len, hAdd_pre, hAdd_lt, hAdd_get⟩ := h_addM msP My
        dsimp only [internStep]
        refine ⟨le_trans ih_len hAdd_len, ?_, ?_, ?_⟩
        · intro j hj
          rw [hAdd_pre j (lt_of_lt_of_le hj ih_len)]
          exact ih_pre j hj
        · rw [List.reverse_cons, List.length_append, List.length_singleton, ih_idlen,
              List.length_append, List.length_singleton]
        · intro k hk
          rw [List.length_append, List.length_singleton] at hk
          rw [List.reverse_cons]
          by_cases hk_lt : k < ys.length
          · obtain ⟨mid, hmid_id, hmid_lt, hmid_ms⟩ := ih_spec k hk_lt
            have hk_rev : k < revP.reverse.length := by rw [ih_idlen]; exact hk_lt
            have hgd_ys : (ys ++ [(My, qy)]).getD k ([], 0) = ys.getD k ([], 0) := by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                  List.getElem?_append_left hk_lt]
            refine ⟨mid, ?_, lt_of_lt_of_le hmid_lt hAdd_len, ?_⟩
            · rw [List.getElem?_append_left hk_rev, hgd_ys]
              exact hmid_id
            · rw [hAdd_pre mid hmid_lt, hgd_ys]
              exact hmid_ms
          · have hk_eq : k = ys.length := by omega
            subst hk_eq
            have hgd_end : (ys ++ [(My, qy)]).getD ys.length ([], 0) = (My, qy) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self]
              rfl
            refine ⟨(addM msP My).2, ?_, hAdd_lt, ?_⟩
            · rw [List.getElem?_append_right (le_of_eq ih_idlen), ih_idlen, Nat.sub_self, hgd_end]
              rfl
            · rw [hgd_end]
              exact hAdd_get

  let edgeStep : (KhNatTrie (KhNatTrie KhCobLinComb) × KhNatTrie (KhNatTrie KhCobLinComb)) →
      ((ℕ × ℕ) × KhCobLinComb) →
      (KhNatTrie (KhNatTrie KhCobLinComb) × KhNatTrie (KhNatTrie KhCobLinComb)) :=
    fun (oAcc, iAcc) ((s, t), lc) =>
      if lc.isEmpty then (oAcc, iAcc)
      else (khTrieSet2 oAcc s t (some lc), khTrieSet2 iAcc t s (some lc))

  have h_edge_fold : ∀ (es : List ((ℕ × ℕ) × KhCobLinComb)),
      (es.map Prod.fst).Nodup →
      (∀ e ∈ es, e.2 ≠ []) →
      let res := es.foldl edgeStep (.empty, .empty)
      IsCanonicalTrie2 res.1 ∧
      IsCanonicalTrie2 res.2 ∧
      (∀ s t : ℕ, khTrieGet2 res.2 t s = khTrieGet2 res.1 s t) ∧
      (∀ s t : ℕ, khTrieGet2 res.1 s t =
        (es.find? (fun e => Nat.beq e.1.1 s && Nat.beq e.1.2 t)).map Prod.snd) := by
    intro es
    induction es using List.reverseRecOn with
    | nil =>
        intro _ _
        dsimp only [List.foldl_nil]
        exact ⟨hCan2Emp, hCan2Emp, fun _ _ => rfl, fun _ _ => rfl⟩
    | append_singleton ys y ih =>
        intro hnd hne
        rcases y with ⟨⟨s1, t1⟩, lc1⟩
        rw [List.map_append, List.map_singleton, List.nodup_append] at hnd
        obtain ⟨hnd_ys, _, hdisj⟩ := hnd
        have hlc1_ne : lc1 ≠ [] := hne ((s1, t1), lc1) (by simp)
        have hlc1_emp : lc1.isEmpty = false := by
          cases hb : lc1.isEmpty
          · rfl
          · exact absurd (List.isEmpty_iff.mp hb) hlc1_ne
        obtain ⟨ih_c1, ih_c2, ih_sym, ih_get⟩ :=
          ih hnd_ys (fun e he => hne e (List.mem_append_left _ he))
        change IsCanonicalTrie2 (ys.foldl edgeStep (.empty, .empty)).1 at ih_c1
        change IsCanonicalTrie2 (ys.foldl edgeStep (.empty, .empty)).2 at ih_c2
        change ∀ s t : ℕ, khTrieGet2 (ys.foldl edgeStep (.empty, .empty)).2 t s =
          khTrieGet2 (ys.foldl edgeStep (.empty, .empty)).1 s t at ih_sym
        change ∀ s t : ℕ, khTrieGet2 (ys.foldl edgeStep (.empty, .empty)).1 s t =
          (ys.find? (fun e => Nat.beq e.1.1 s && Nat.beq e.1.2 t)).map Prod.snd at ih_get
        change IsCanonicalTrie2 ((ys ++ [((s1, t1), lc1)]).foldl edgeStep (.empty, .empty)).1 ∧
          IsCanonicalTrie2 ((ys ++ [((s1, t1), lc1)]).foldl edgeStep (.empty, .empty)).2 ∧
          (∀ s t : ℕ,
            khTrieGet2 ((ys ++ [((s1, t1), lc1)]).foldl edgeStep (.empty, .empty)).2 t s =
              khTrieGet2 ((ys ++ [((s1, t1), lc1)]).foldl edgeStep (.empty, .empty)).1 s t) ∧
          (∀ s t : ℕ,
            khTrieGet2 ((ys ++ [((s1, t1), lc1)]).foldl edgeStep (.empty, .empty)).1 s t =
              ((ys ++ [((s1, t1), lc1)]).find?
                (fun e => Nat.beq e.1.1 s && Nat.beq e.1.2 t)).map Prod.snd)
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        rcases hprev : ys.foldl edgeStep (.empty, .empty) with ⟨oP, iP⟩
        rw [hprev] at ih_c1 ih_c2 ih_sym ih_get
        dsimp only [edgeStep]
        rw [hlc1_emp]
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨hCan2Set oP s1 t1 (some lc1) ih_c1,
                hCan2Set iP t1 s1 (some lc1) ih_c2, ?_, ?_⟩
        · intro s t
          rw [hGet2Set2, hGet2Set2, ih_sym s t]
          by_cases hst : s = s1 ∧ t = t1
          · rcases hst with ⟨rfl, rfl⟩; simp
          · have hts : ¬(t = t1 ∧ s = s1) := fun ⟨ht, hs⟩ => hst ⟨hs, ht⟩
            simp [hst, hts]
        · intro s t
          rw [hGet2Set2, List.find?_append]
          by_cases hst : s = s1 ∧ t = t1
          · rcases hst with ⟨rfl, rfl⟩
            have hys_none : ys.find? (fun e => Nat.beq e.1.1 s && Nat.beq e.1.2 t) = none := by
              rw [List.find?_eq_none]
              intro e he hpred
              rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at hpred
              exact hdisj e.1 (List.mem_map_of_mem he) (s, t) List.mem_cons_self
                (Prod.ext hpred.1 hpred.2)
            rw [if_pos ⟨rfl, rfl⟩, hys_none]
            simp
          · have htail_none :
                [((s1, t1), lc1)].find? (fun e => Nat.beq e.1.1 s && Nat.beq e.1.2 t) = none := by
              rw [List.find?_eq_none]
              intro e he hpred
              simp only [List.mem_singleton] at he
              subst he
              rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at hpred
              exact hst ⟨hpred.1.symm, hpred.2.symm⟩
            rw [if_neg hst, htail_none, Option.or_none]
            exact ih_get s t

  
  dsimp only
  let oH := khGetObjs T h
  let oH1 := khGetObjs T (h + 1)
  let dH := khGetDiff T h
  let nS := oH.length
  let nT := oH1.length
  let intern := khInternMatchings oH oH1
  let ms := intern.1
  let idL1 := intern.2.1
  let idL2 := intern.2.2
  let mTable := (List.range ms.length).foldl (fun tr i => khTrieSet tr i (ms[i]?)) .empty
  let idH := (List.range nS).foldl (fun tr s => khTrieSet tr s (idL1[s]?)) .empty
  let idH1 := (List.range nT).foldl (fun tr t => khTrieSet tr t (idL2[t]?)) .empty
  let aliveS0 := (List.range nS).foldl (fun tr s => khTrieSet tr s (some true)) .empty
  let aliveT0 := (List.range nT).foldl (fun tr t => khTrieSet tr t (some true)) .empty
  let initTries := dH.foldl edgeStep (.empty, .empty)
  let out0 := initTries.1
  let in0 := initTries.2

  obtain ⟨_, hGet_mTable⟩ := h_fold_range_trie ms.length (fun i => ms[i]?)
  obtain ⟨_, hGet_idH⟩ := h_fold_range_trie nS (fun s => idL1[s]?)
  obtain ⟨_, hGet_idH1⟩ := h_fold_range_trie nT (fun t => idL2[t]?)
  obtain ⟨hCan_aliveS0, hGet_aliveS0⟩ := h_fold_range_trie nS (fun _ => some true)
  obtain ⟨hCan_aliveT0, hGet_aliveT0⟩ := h_fold_range_trie nT (fun _ => some true)

  let out1 := oH.foldl internStep ([], [])
  let out2 := oH1.foldl internStep (out1.1, [])
  have hIntern_eq : intern = (out2.1, out1.2.reverse, out2.2.reverse) := rfl
  obtain ⟨_, _, _, hSpec1⟩ := h_intern_fold oH []
  obtain ⟨hLen12, hPre12, _, hSpec2⟩ := h_intern_fold oH1 out1.1

  have hIdH : ∀ s < nS, ∃ mid,
      khTrieGet idH s = some (mid, (oH.getD s ([], 0)).2) ∧
      khTrieGet mTable mid = some (oH.getD s ([], 0)).1 := by
    intro s hs
    obtain ⟨mid, hmid_id, hmid_lt1, hmid_ms1⟩ := hSpec1 s hs
    have hmid_lt2 : mid < ms.length := lt_of_lt_of_le hmid_lt1 hLen12
    refine ⟨mid, ?_, ?_⟩
    · change khTrieGet ((List.range nS).foldl _ .empty) s = _
      rw [hGet_idH s, if_pos hs]
      exact hmid_id
    · change khTrieGet ((List.range ms.length).foldl _ .empty) mid = _
      rw [hGet_mTable mid, if_pos hmid_lt2]
      change out2.1[mid]? = _
      rw [hPre12 mid hmid_lt1]
      exact hmid_ms1

  have hIdH1 : ∀ t < nT, ∃ mid,
      khTrieGet idH1 t = some (mid, (oH1.getD t ([], 0)).2) ∧
      khTrieGet mTable mid = some (oH1.getD t ([], 0)).1 := by
    intro t ht
    obtain ⟨mid, hmid_id, hmid_lt2, hmid_ms2⟩ := hSpec2 t ht
    have hmid_lt_ms : mid < ms.length := hmid_lt2
    refine ⟨mid, ?_, ?_⟩
    · change khTrieGet ((List.range nT).foldl _ .empty) t = _
      rw [hGet_idH1 t, if_pos ht]
      exact hmid_id
    · change khTrieGet ((List.range ms.length).foldl _ .empty) mid = _
      rw [hGet_mTable mid, if_pos hmid_lt_ms]
      exact hmid_ms2

  obtain ⟨hCan2_out0, hCan2_in0, hSym_0, hGet_out0⟩ :=
    h_edge_fold dH (hValid.2.2.2.2.2 h).1 (fun e he => ((hValid.2.2.2.2.2 h).2.1 e he).2.2.1)

  have hInitState : ElimTrieState B T h aliveS0 aliveT0 out0 in0 := by
    refine ⟨hCan_aliveS0, hCan_aliveT0, ?_, ?_, hCan2_out0, hCan2_in0, hSym_0, ?_⟩
    · intro s b hs
      change khTrieGet ((List.range nS).foldl _ .empty) s = some b at hs
      rw [hGet_aliveS0 s] at hs
      split_ifs at hs with hslt
      · injection hs with hb; exact ⟨hslt, hb.symm⟩
    · intro t b ht
      change khTrieGet ((List.range nT).foldl _ .empty) t = some b at ht
      rw [hGet_aliveT0 t] at ht
      split_ifs at ht with htlt
      · injection ht with hb; exact ⟨htlt, hb.symm⟩
    · intro s t lc hout
      change khTrieGet2 initTries.1 s t = some lc at hout
      rw [hGet_out0 s t] at hout
      cases hf : dH.find? (fun e => Nat.beq e.1.1 s && Nat.beq e.1.2 t) with
      | none => rw [hf] at hout; simp at hout
      | some e =>
          rw [hf] at hout
          simp only [Option.map_some, Option.some.injEq] at hout
          subst hout
          have he_mem := List.mem_of_find?_eq_some hf
          have he_pred := List.find?_some hf
          rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at he_pred
          have hEdge := (hValid.2.2.2.2.2 h).2.1 e he_mem
          rw [he_pred.1, he_pred.2] at hEdge
          refine ⟨?_, ?_, hEdge.2.2.1, hEdge.2.2.2.1, hEdge.2.2.2.2.1, hEdge.2.2.2.2.2⟩
          · change khTrieGet ((List.range nS).foldl _ .empty) s = some true
            rw [hGet_aliveS0 s, if_pos hEdge.1]
          · change khTrieGet ((List.range nT).foldl _ .empty) t = some true
            rw [hGet_aliveT0 t, if_pos hEdge.2.1]

  have hEvalOut0 : ∀ s t : ℕ, evalOutTrie out0 s t = tangleDiffEntry T h s t := by
    intro s t
    ext m
    dsimp only [evalOutTrie, tangleDiffEntry]
    change (match khTrieGet2 initTries.1 s t with | some lc => evalCobLc lc m | none => 0) = _
    rw [hGet_out0 s t]
    cases dH.find? (fun e => Nat.beq e.1.1 s && Nat.beq e.1.2 t) <;> rfl

  
  let T_init := khBuildElimSubComplex T h aliveS0 aliveT0 out0
  obtain ⟨hPre_init, hObjs_init_h, hObjs_init_h1, hObjs_init_oth,
    hDiff_init_h, hDiff_init_hm1, hDiff_init_hp1, hDiff_init_oth⟩ :=
    hConj2 aliveS0 aliveT0 out0 in0 hInitState

  have hSurvS0_eq :
      (List.range nS).filter (fun s => (khTrieGet aliveS0 s).getD false) = List.range nS := by
    apply List.filter_eq_self.mpr
    intro s hs
    have hslt : s < nS := List.mem_range.mp hs
    change (khTrieGet ((List.range nS).foldl _ .empty) s).getD false = true
    rw [hGet_aliveS0 s, if_pos hslt]
    rfl

  have hSurvT0_eq :
      (List.range nT).filter (fun t => (khTrieGet aliveT0 t).getD false) = List.range nT := by
    apply List.filter_eq_self.mpr
    intro t ht
    have htlt : t < nT := List.mem_range.mp ht
    change (khTrieGet ((List.range nT).foldl _ .empty) t).getD false = true
    rw [hGet_aliveT0 t, if_pos htlt]
    rfl

  have h_range_getD : ∀ (N i : ℕ), i < N → (List.range N).getD i 0 = i := by
    intro N i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_range hi, Option.getD_some]

  have h_map_range : ∀ (L : List (KhMatching × ℤ)),
      (List.range L.length).map (fun s => L.getD s ([], 0)) = L := by
    intro L
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]

  have hObjsInit : ∀ a : ℤ, khGetObjs T_init a = khGetObjs T a := by
    intro a
    by_cases hah : a = h
    · subst hah
      change khGetObjs T_init a = oH
      rw [hObjs_init_h]
      change ((List.range nS).filter (fun s => (khTrieGet aliveS0 s).getD false)).map _ = oH
      rw [hSurvS0_eq]
      exact h_map_range oH
    · by_cases hah1 : a = h + 1
      · subst hah1
        change khGetObjs T_init (h + 1) = oH1
        rw [hObjs_init_h1]
        change ((List.range nT).filter (fun t => (khTrieGet aliveT0 t).getD false)).map _ = oH1
        rw [hSurvT0_eq]
        exact h_map_range oH1
      · exact hObjs_init_oth a hah hah1

  have h_oob_zero : ∀ (X : KhTangleComplex), ValidTanglePreComplex B col X →
      ∀ (k : ℤ) (a b : ℕ),
        ¬(a < (khGetObjs X k).length ∧ b < (khGetObjs X (k + 1)).length) →
        tangleDiffEntry X k a b = fun _ => 0 := by
    intro X hPreX k a b h_oob
    unfold tangleDiffEntry
    cases hf : (khGetDiff X k).find? (fun e => Nat.beq e.1.1 a && Nat.beq e.1.2 b) with
    | none => rfl
    | some e =>
        have he_mem := List.mem_of_find?_eq_some hf
        have he_pred := List.find?_some hf
        rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at he_pred
        have hBnd := (hPreX.2.2.2.2.2 k).2 e he_mem
        rw [he_pred.1, he_pred.2] at hBnd
        exact absurd ⟨hBnd.1, hBnd.2.1⟩ h_oob

  have hPre_T : ValidTanglePreComplex B col T :=
    ⟨hValid.1, hValid.2.1, hValid.2.2.1, hValid.2.2.2.1, hValid.2.2.2.2.1,
      fun k => ⟨(hValid.2.2.2.2.2 k).1, (hValid.2.2.2.2.2 k).2.1⟩⟩

  have hDiffInit : ∀ (k : ℤ) (a b : ℕ),
      tangleDiffEntry T_init k a b = tangleDiffEntry T k a b := by
    intro k a b
    by_cases h_in : a < (khGetObjs T k).length ∧ b < (khGetObjs T (k + 1)).length
    · obtain ⟨ha, hb⟩ := h_in
      by_cases hk1 : k = h - 1
      · subst hk1
        have h_hm1_p1 : h - 1 + 1 = h := sub_add_cancel h 1
        rw [h_hm1_p1] at hb
        have hb_surv : b < ((List.range nS).filter (fun s => (khTrieGet aliveS0 s).getD false)).length := by
          rw [hSurvS0_eq, List.length_range]
          exact hb
        have hEq := hDiff_init_hm1 a ha b hb_surv
        change tangleDiffEntry T_init (h - 1) a b =
          tangleDiffEntry T (h - 1) a (((List.range nS).filter _).getD b 0) at hEq
        rw [hEq, hSurvS0_eq, h_range_getD nS b hb]
      · by_cases hk2 : k = h
        · subst hk2
          have ha_surv : a < ((List.range nS).filter (fun s => (khTrieGet aliveS0 s).getD false)).length := by
            rw [hSurvS0_eq, List.length_range]
            exact ha
          have hb_surv : b < ((List.range nT).filter (fun t => (khTrieGet aliveT0 t).getD false)).length := by
            rw [hSurvT0_eq, List.length_range]
            exact hb
          have hEq := hDiff_init_h a ha_surv b hb_surv
          change tangleDiffEntry T_init k a b =
            evalOutTrie out0 (((List.range nS).filter _).getD a 0)
              (((List.range nT).filter _).getD b 0) at hEq
          rw [hEq, hSurvS0_eq, hSurvT0_eq, h_range_getD nS a ha, h_range_getD nT b hb,
              hEvalOut0 a b]
        · by_cases hk3 : k = h + 1
          · subst hk3
            have h_hp1_p1 : h + 1 + 1 = h + 2 := by omega
            rw [h_hp1_p1] at hb
            have ha_surv : a < ((List.range nT).filter (fun t => (khTrieGet aliveT0 t).getD false)).length := by
              rw [hSurvT0_eq, List.length_range]
              exact ha
            have hEq := hDiff_init_hp1 a ha_surv b hb
            change tangleDiffEntry T_init (h + 1) a b =
              tangleDiffEntry T (h + 1) (((List.range nT).filter _).getD a 0) b at hEq
            rw [hEq, hSurvT0_eq, h_range_getD nT a ha]
          · exact hDiff_init_oth k hk1 hk2 hk3 a b
    · have h_in_init : ¬(a < (khGetObjs T_init k).length ∧ b < (khGetObjs T_init (k + 1)).length) := by
        rwa [hObjsInit k, hObjsInit (k + 1)]
      rw [h_oob_zero T_init hPre_init k a b h_in_init,
          h_oob_zero T hPre_T k a b h_in]

  have hValid_init : ValidTangleComplex B col T_init := by
    refine ⟨hPre_init.1, hPre_init.2.1, hPre_init.2.2.1, hPre_init.2.2.2.1, hPre_init.2.2.2.2.1, ?_⟩
    intro k
    refine ⟨(hPre_init.2.2.2.2.2 k).1, (hPre_init.2.2.2.2.2 k).2, ?_⟩
    intro i hi r hr m
    rw [hObjsInit k] at hi
    rw [hObjsInit (k + 2)] at hr
    simp only [hObjsInit, hDiffInit]
    exact (hValid.2.2.2.2.2 k).2.2 i hi r hr m

  have hInitEquiv : TangleHomotopyEquiv B col T_init T :=
    hExtEquiv B col T_init T hValid_init hValid hObjsInit hDiffInit

  exact ⟨⟨hIdH, hIdH1, hInitState, hInitEquiv⟩, hConj2⟩


theorem kh_elim_loop_trie_chain : TrieAndFracSpec → BipartiteCobordismSpec →
    ∀ (B : List ℕ) (col : ℕ → Bool) (T : KhTangleComplex) (h : ℤ)
      (mTable : KhNatTrie KhMatching) (idH idH1 : KhNatTrie (ℕ × ℤ))
      (fuel : ℕ) (candS : List ℕ) (aliveS aliveT : KhNatTrie Bool)
      (outF inT : KhNatTrie (KhNatTrie KhCobLinComb)),
      ValidTangleComplex B col T →
      (∀ s < (khGetObjs T h).length,
        ∃ mid, khTrieGet idH s = some (mid, ((khGetObjs T h).getD s ([], 0)).2) ∧
          khTrieGet mTable mid = some ((khGetObjs T h).getD s ([], 0)).1) →
      (∀ t < (khGetObjs T (h + 1)).length,
        ∃ mid, khTrieGet idH1 t = some (mid, ((khGetObjs T (h + 1)).getD t ([], 0)).2) ∧
          khTrieGet mTable mid = some ((khGetObjs T (h + 1)).getD t ([], 0)).1) →
      ElimTrieState B T h aliveS aliveT outF inT →
      Relation.ReflTransGen (IsSchurTrieStep B T h) (aliveS, aliveT, outF)
        (khElimLoopFast5 mTable idH idH1 fuel candS aliveS aliveT outF inT .empty) :=
by
  intro hTF hCob B col T h mTable idH idH1 fuel candS aliveS aliveT outF inT hValid hIdH hIdH1 hState
  rcases hTF with
    ⟨hTF_emp1, hTF_set1, _hTF_emp2, hTF_set2, hTF_get1, hTF_get2, _hTF_get4, hTF_get5,
     _hTF_isEmpGet, _hTF_isEmpIff, hTF_toList, _hTF_encInj, _hTF_intLe, hTF_intEq,
     _hTF_intNonneg, _hTF_intEven, hTF_pop0, _hTF_popLen,
     hTF_wf0, hTF_wf1, _hTF_wfm1, _hTF_wfNat, _hTF_wfNorm,
     hTF_isZero, hTF_rat0, hTF_rat1, _hTF_ratm1, _hTF_ratNat,
     _hTF_add, hTF_mul, hTF_neg, hTF_inv, hTF_evalToList, hTF_addLc, hTF_addNat⟩
  have hBip : IsBipartiteFrontier B col := hValid.2.1
  have hValidObjs : ∀ k : ℤ, ∀ obj ∈ khGetObjs T k, IsBipartiteMatching B col obj.1 :=
    hValid.2.2.2.2.1
  have hSelfCycs : ∀ M : KhMatching, IsBipartiteMatching B col M →
      (khCyclesOfMatchings M M).length = B.length / 2 :=
    (hCob.2.2.1 B col hBip).2.1
  have hCompDeg0 : ∀ (M0 M1 M2 : KhMatching) (q0 q1 q2 : ℤ) (f g : ℕ → ℚ),
      IsBipartiteMatching B col M0 → IsBipartiteMatching B col M1 → IsBipartiteMatching B col M2 →
      IsDegZeroCob B M0 M1 q0 q1 f → IsDegZeroCob B M1 M2 q1 q2 g →
      IsDegZeroCob B M0 M2 q0 q2 (cobCompQ M0 M1 M2 f g) :=
    (hCob.2.2.1 B col hBip).2.2.2.2.2.1
  let oH := khGetObjs T h
  let oH1 := khGetObjs T (h + 1)

  
  have h_beq_self : ∀ a : ℕ, Nat.beq a a = true := by
    intro a; simp
  have h_beq_false : ∀ a b : ℕ, a ≠ b → Nat.beq a b = false := by
    intro a b hne
    cases hbeq : Nat.beq a b
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hbeq) hne

  have h_eval_nodup_mem : ∀ (lc : KhCobLinComb) (m : ℕ) (v : KhFrac),
      (lc.map Prod.fst).Nodup → (m, v) ∈ lc → evalCobLc lc m = khFracToRat v := by
    intro lc m v
    induction lc with
    | nil =>
        intro _ hmem
        nomatch hmem
    | cons hd tl ih =>
        rcases hd with ⟨m', v'⟩
        intro hnd hmem
        rw [List.map_cons, List.nodup_cons] at hnd
        rcases hnd with ⟨hm'_notin, htl_nd⟩
        rcases List.mem_cons.mp hmem with heq | htl_mem
        · injection heq with hm_eq hv_eq
          subst hm_eq hv_eq
          have hfilt : tl.filter (fun p => Nat.beq p.1 m) = [] := by
            rw [List.filter_eq_nil_iff]
            intro p hp hbeq
            have hpm : p.1 = m := Nat.eq_of_beq_eq_true hbeq
            have h_in : p.1 ∈ tl.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) hp
            rw [hpm] at h_in
            exact hm'_notin h_in
          simp [evalCobLc, hfilt]
        · have hm_in : m ∈ tl.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) htl_mem
          have hne : m' ≠ m := fun heq => hm'_notin (heq ▸ hm_in)
          simp only [evalCobLc, List.filter_cons, h_beq_false m' m hne, Bool.false_eq_true, ↓reduceIte]
          exact ih htl_nd htl_mem

  have h_list_sum_range : ∀ (N : ℕ) (φ : ℕ → ℚ),
      ((List.range N).map φ).sum = ∑ k ∈ Finset.range N, φ k := by
    intro N φ
    induction N with
    | zero => simp
    | succ n ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
        simp

  have h_sum_lc_range : ∀ (lc : KhCobLinComb) (N : ℕ) (F : ℕ → ℚ),
      (∀ p ∈ lc, p.1 < N) →
      (lc.map (fun p => khFracToRat p.2 * F p.1)).sum =
        ((List.range N).map (fun m => evalCobLc lc m * F m)).sum := by
    intro lc N F
    induction lc with
    | nil =>
        intro _
        rw [h_list_sum_range]
        simp [evalCobLc]
    | cons hd tl ih =>
        rcases hd with ⟨m0, v0⟩
        intro hlt
        have hm0 : m0 < N := hlt (m0, v0) List.mem_cons_self
        have htl : ∀ p ∈ tl, p.1 < N := fun p hp => hlt p (List.mem_cons_of_mem _ hp)
        have h_pt : ∀ m : ℕ, evalCobLc ((m0, v0) :: tl) m * F m =
            (if m = m0 then khFracToRat v0 * F m0 else 0) + evalCobLc tl m * F m := by
          intro m
          by_cases hm : m = m0
          · subst hm
            simp only [evalCobLc, List.filter_cons, h_beq_self, ↓reduceIte, List.map_cons, List.sum_cons]
            exact add_mul (khFracToRat v0) (evalCobLc tl m) (F m)
          · have hne : m0 ≠ m := fun heq => hm heq.symm
            simp only [evalCobLc, List.filter_cons, h_beq_false m0 m hne, Bool.false_eq_true,
              ↓reduceIte, hm, zero_add]
        rw [h_list_sum_range]
        simp_rw [h_pt]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_range.mpr hm0, ↓reduceIte]
        rw [← h_list_sum_range, ← ih htl]
        rfl

  have h_range_sum_zero : ∀ n : ℕ, ((List.range n).map (fun _ => (0 : ℚ))).sum = 0 := by
    intro n
    rw [h_list_sum_range]
    exact Finset.sum_const_zero

  have h_comp_zero_left : ∀ (M0 M1 M2 : KhMatching) (g : ℕ → ℚ) (m02 : ℕ),
      cobCompQ M0 M1 M2 (fun _ => 0) g m02 = 0 := by
    intro M0 M1 M2 g m02
    unfold cobCompQ
    simp only [zero_mul, h_range_sum_zero]

  have h_comp_zero_right : ∀ (M0 M1 M2 : KhMatching) (f : ℕ → ℚ) (m02 : ℕ),
      cobCompQ M0 M1 M2 f (fun _ => 0) m02 = 0 := by
    intro M0 M1 M2 f m02
    unfold cobCompQ
    simp only [mul_zero, zero_mul, h_range_sum_zero]

  have h_deg0_zero : ∀ (M0 M1 : KhMatching) (q0 q1 : ℤ),
      IsDegZeroCob B M0 M1 q0 q1 (fun _ => 0) := by
    intro _ _ _ _ _ hnz
    exact absurd rfl hnz

  have h_deg0_sub_smul : ∀ (M0 M1 : KhMatching) (q0 q1 : ℤ) (f1 f2 : ℕ → ℚ) (c : ℚ),
      IsDegZeroCob B M0 M1 q0 q1 f1 →
      IsDegZeroCob B M0 M1 q0 q1 f2 →
      IsDegZeroCob B M0 M1 q0 q1 (fun m => f1 m - c * f2 m) := by
    intro M0 M1 q0 q1 f1 f2 c hf1 hf2 m hnz
    by_cases h1 : f1 m = 0
    · have h2 : f2 m ≠ 0 := by
        intro h20
        apply hnz
        simp [h1, h20]
      exact hf2 m h2
    · exact hf1 m h1

  have h_getD_mem_objs : ∀ (L : List (KhMatching × ℤ)) (idx : ℕ),
      idx < L.length → L.getD idx ([], 0) ∈ L := by
    intro L
    induction L with
    | nil =>
        intro _ hk
        simp at hk
    | cons x xs ih =>
        intro idx hk
        cases idx with
        | zero => exact List.mem_cons_self
        | succ k =>
            simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
            exact List.mem_cons_of_mem x (ih k hk)

  have h_obj_bip : ∀ (k : ℤ) (idx : ℕ),
      idx < (khGetObjs T k).length →
      IsBipartiteMatching B col ((khGetObjs T k).getD idx ([], 0)).1 := by
    intro k idx hidx
    exact hValidObjs k _ (h_getD_mem_objs (khGetObjs T k) idx hidx)

  have h_wf_empty : IsWfFracTrie .empty :=
    ⟨hTF_emp1, fun _ _ hget => nomatch hget⟩

  
  let ValidCompCache
      (cc : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ))))))) : Prop :=
    ∀ k1 m01 k3 k4 m12 it,
      khTrieGet5 cc k1 m01 k3 k4 m12 = some it →
      it = khComposeBasis ((khTrieGet mTable k1).getD []) m01
             ((khTrieGet mTable k3).getD []) m12 ((khTrieGet mTable k4).getD [])

  have h_cc_empty : ValidCompCache .empty := by
    rintro _ _ _ _ _ _ ⟨⟩

  have h_cc_lookup_or_insert :
      ∀ (cc : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ)))))))
        (k1 m01 k3 k4 m12 : ℕ),
        ValidCompCache cc →
        let m1 := (khTrieGet mTable k1).getD []
        let m3 := (khTrieGet mTable k3).getD []
        let m4 := (khTrieGet mTable k4).getD []
        let res := match khTrieGet5 cc k1 m01 k3 k4 m12 with
          | some it => (it, cc)
          | none =>
              let it := khComposeBasis m1 m01 m3 m12 m4
              (it, khTrieSet5 cc k1 m01 k3 k4 m12 (some it))
        res.1 = khComposeBasis m1 m01 m3 m12 m4 ∧ ValidCompCache res.2 := by
    intro cc k1 m01 k3 k4 m12 hCC
    dsimp only
    cases hget : khTrieGet5 cc k1 m01 k3 k4 m12 with
    | none =>
        refine ⟨rfl, ?_⟩
        intro k1' m01' k3' k4' m12' it' hget'
        rw [hTF_get5] at hget'
        split_ifs at hget' with heq
        · rcases heq with ⟨rfl, rfl, rfl, rfl, rfl⟩
          exact (Option.some.inj hget').symm
        · exact hCC k1' m01' k3' k4' m12' it' hget'
    | some it =>
        exact ⟨hCC k1 m01 k3 k4 m12 it hget, hCC⟩

  have h_row_toList : ∀ {α : Type} (tr : KhNatTrie (KhNatTrie α)),
      IsCanonicalTrie2 tr →
      ∀ k1 : ℕ,
        let rList := khTrieToList ((khTrieGet tr k1).getD .empty)
        (rList.map Prod.fst).Nodup ∧
        ∀ k2 x, (k2, x) ∈ rList ↔ khTrieGet2 tr k1 k2 = some x := by
    intro α tr hCanon k1
    dsimp only
    unfold khTrieGet2
    cases h1 : khTrieGet tr k1 with
    | none =>
        dsimp only [Option.getD]
        obtain ⟨hnd, hmem⟩ := hTF_toList (.empty : KhNatTrie α) hTF_emp1
        refine ⟨hnd, fun k2 x => ?_⟩
        rw [hmem]
        constructor <;> rintro ⟨⟩
    | some t2 =>
        dsimp only [Option.getD]
        exact hTF_toList t2 (hCanon.2 k1 t2 h1).1

  have h_erase1_trie2 : ∀ {α : Type} (tr : KhNatTrie (KhNatTrie α)),
      IsCanonicalTrie2 tr →
      ∀ k0 : ℕ,
        IsCanonicalTrie2 (khTrieSet tr k0 none) ∧
        ∀ k1 k2, khTrieGet2 (khTrieSet tr k0 none) k1 k2 =
          if k1 = k0 then none else khTrieGet2 tr k1 k2 := by
    intro α tr hCanon k0
    refine ⟨⟨hTF_set1 tr k0 none hCanon.1, ?_⟩, ?_⟩
    · intro k1 t2 hget
      rw [hTF_get1] at hget
      split_ifs at hget
      exact hCanon.2 k1 t2 hget
    · intro k1 k2
      unfold khTrieGet2
      rw [hTF_get1]
      split_ifs <;> rfl

  have h_del_col : ∀ (k_col : ℕ) (xs : List (ℕ × KhCobLinComb))
      (tr : KhNatTrie (KhNatTrie KhCobLinComb)),
      IsCanonicalTrie2 tr →
      let tr' := xs.foldl (fun acc (a, _) => khTrieSet2 acc a k_col none) tr
      IsCanonicalTrie2 tr' ∧
      ∀ a b, khTrieGet2 tr' a b =
        if a ∈ xs.map Prod.fst ∧ b = k_col then none else khTrieGet2 tr a b := by
    intro k_col xs
    induction xs with
    | nil =>
        intro tr hCanon
        refine ⟨hCanon, fun a b => ?_⟩
        simp
    | cons hd tl ih =>
        rcases hd with ⟨a0, lc0⟩
        intro tr hCanon
        dsimp only [List.foldl_cons]
        have hCan1 : IsCanonicalTrie2 (khTrieSet2 tr a0 k_col none) :=
          hTF_set2 tr a0 k_col none hCanon
        obtain ⟨hCan2, hGet2⟩ := ih (khTrieSet2 tr a0 k_col none) hCan1
        refine ⟨hCan2, fun a b => ?_⟩
        rw [hGet2 a b, hTF_get2]
        simp only [List.map_cons, List.mem_cons]
        by_cases hb : b = k_col
        · subst hb
          by_cases hatl : a ∈ tl.map Prod.fst
          · simp [hatl]
          · by_cases ha0 : a = a0 <;> simp [hatl, ha0]
        · simp [hb]

  
  let IsValidCand (aliveS_c : KhNatTrie Bool) (outF_c : KhNatTrie (KhNatTrie KhCobLinComb))
      (s0 t0 : ℕ) (phi : KhFrac) : Prop :=
    khTrieGet aliveS_c s0 = some true ∧
    (∃ lc, khTrieGet2 outF_c s0 t0 = some lc ∧ (0, phi) ∈ lc) ∧
    (khTrieGet idH s0).getD (0, 0) = (khTrieGet idH1 t0).getD (1, 0)

  have h_pickFrom_sound :
      ∀ (aliveS_c : KhNatTrie Bool) (outF_c inT_c : KhNatTrie (KhNatTrie KhCobLinComb)),
        IsCanonicalTrie2 outF_c →
        ∀ (cs : List ℕ) (best : Option (ℕ × ℕ × ℕ × KhFrac)) (rem : List ℕ),
          (∀ c s0 t0 phi, best = some (c, s0, t0, phi) → IsValidCand aliveS_c outF_c s0 t0 phi) →
          ∀ c s0 t0 phi,
            (khElimLoopFast5.pickFrom idH idH1 aliveS_c outF_c inT_c cs best rem).1 =
              some (c, s0, t0, phi) →
            IsValidCand aliveS_c outF_c s0 t0 phi := by
    intro aliveS_c outF_c inT_c hCanOut cs
    induction cs with
    | nil =>
        intro best rem h_best c s0 t0 phi hpiv
        rw [khElimLoopFast5.pickFrom] at hpiv
        exact h_best c s0 t0 phi hpiv
    | cons s rest ih =>
        intro best rem h_best c s0 t0 phi hpiv
        rw [khElimLoopFast5.pickFrom] at hpiv
        cases h_dead : !(khTrieGet aliveS_c s).getD false
        · rw [h_dead] at hpiv
          simp only [Bool.false_eq_true, ↓reduceIte] at hpiv
          have hs_alive : khTrieGet aliveS_c s = some true := by
            cases h_as : khTrieGet aliveS_c s with
            | none => simp [h_as] at h_dead
            | some b =>
                cases b
                · simp [h_as] at h_dead
                · rfl
          let row := khTrieToList ((khTrieGet outF_c s).getD .empty)
          have h_row_mem := (h_row_toList outF_c hCanOut s).2
          rcases h_ids : (khTrieGet idH s).getD (0, 0) with ⟨midS, qS⟩
          rw [h_ids] at hpiv
          dsimp only at hpiv
          let rStep : Option (ℕ × ℕ × ℕ × KhFrac) → (ℕ × KhCobLinComb) →
              Option (ℕ × ℕ × ℕ × KhFrac) :=
            fun bAcc x =>
              if (Nat.beq midS ((khTrieGet idH1 x.1).getD (1, 0)).1 &&
                  khIntEq qS ((khTrieGet idH1 x.1).getD (1, 0)).2) = true then
                match List.find? (fun p => Nat.beq p.1 0) x.2 with
                | some (_, phi') =>
                  let colLen := (khTrieToList ((khTrieGet inT_c x.1).getD .empty)).length
                  let cost := row.length * colLen
                  match bAcc with
                  | none => some (cost, s, x.1, phi')
                  | some (cOld, _, _, _) =>
                      if Nat.blt cost cOld = true then some (cost, s, x.1, phi') else bAcc
                | none => bAcc
              else bAcc
          have h_row_fold : ∀ (L : List (ℕ × KhCobLinComb)),
              (∀ p ∈ L, p ∈ row) →
              ∀ bAcc : Option (ℕ × ℕ × ℕ × KhFrac),
                (∀ c' s' t' phi', bAcc = some (c', s', t', phi') →
                  s' = s ∧ IsValidCand aliveS_c outF_c s t' phi') →
                ∀ c' s' t' phi', L.foldl rStep bAcc = some (c', s', t', phi') →
                  s' = s ∧ IsValidCand aliveS_c outF_c s t' phi' := by
            intro L
            induction L with
            | nil =>
                intro _ bAcc h_bAcc c' s' t' phi' hres
                exact h_bAcc c' s' t' phi' hres
            | cons hd tl ihtl =>
                rcases hd with ⟨t, lc⟩
                intro h_sub bAcc h_bAcc
                have h_in_row : (t, lc) ∈ row := h_sub (t, lc) List.mem_cons_self
                have h_tl_sub : ∀ p ∈ tl, p ∈ row :=
                  fun p hp => h_sub p (List.mem_cons_of_mem _ hp)
                have h_get_st : khTrieGet2 outF_c s t = some lc :=
                  (h_row_mem t lc).mp h_in_row
                dsimp only [List.foldl_cons]
                apply ihtl h_tl_sub
                intro c' s' t' phi' hstep
                dsimp only [rStep] at hstep
                rcases h_idt : (khTrieGet idH1 t).getD (1, 0) with ⟨midT, qT⟩
                rw [h_idt] at hstep
                dsimp only at hstep
                split_ifs at hstep with h_mq
                · obtain ⟨h_mid_b, h_q_b⟩ := Bool.and_eq_true _ _ |>.mp h_mq
                  have h_mid_eq : midS = midT := Nat.eq_of_beq_eq_true h_mid_b
                  have h_q_eq : qS = qT := (hTF_intEq qS qT).mp h_q_b
                  have h_pair_eq : (khTrieGet idH s).getD (0, 0) = (khTrieGet idH1 t).getD (1, 0) := by
                    rw [h_ids, h_idt, h_mid_eq, h_q_eq]
                  cases h_fnd : List.find? (fun p => Nat.beq p.1 0) lc with
                  | none =>
                      rw [h_fnd] at hstep
                      exact h_bAcc c' s' t' phi' hstep
                  | some zpair =>
                      rcases zpair with ⟨mz, phi0⟩
                      rw [h_fnd] at hstep
                      have h_mem_lc : (mz, phi0) ∈ lc := List.mem_of_find?_eq_some h_fnd
                      have h_pred0 := List.find?_some h_fnd
                      dsimp only at h_pred0
                      have h_mz0 : mz = 0 := Nat.eq_of_beq_eq_true h_pred0
                      subst h_mz0
                      have h_valid_t : IsValidCand aliveS_c outF_c s t phi0 :=
                        ⟨hs_alive, ⟨lc, h_get_st, h_mem_lc⟩, h_pair_eq⟩
                      cases bAcc with
                      | none =>
                          dsimp only at hstep
                          injection hstep with h1
                          injection h1 with _ h2
                          injection h2 with hs_eq h3
                          injection h3 with ht_eq hphi_eq
                          subst hs_eq ht_eq hphi_eq
                          exact ⟨rfl, h_valid_t⟩
                      | some bQuad =>
                          rcases bQuad with ⟨cOld, sOld, tOld, phiOld⟩
                          dsimp only at hstep
                          split_ifs at hstep with h_blt
                          · injection hstep with h1
                            injection h1 with _ h2
                            injection h2 with hs_eq h3
                            injection h3 with ht_eq hphi_eq
                            subst hs_eq ht_eq hphi_eq
                            exact ⟨rfl, h_valid_t⟩
                          · exact h_bAcc c' s' t' phi' hstep
                · exact h_bAcc c' s' t' phi' hstep
          have h_rb_spec := h_row_fold row (fun p hp => hp) none (by rintro _ _ _ _ ⟨⟩)
          have h_fold_rStep :
              ∀ (f : Option (ℕ × ℕ × ℕ × KhFrac) → (ℕ × KhCobLinComb) → Option (ℕ × ℕ × ℕ × KhFrac)),
              (∀ bAcc x, f bAcc x = rStep bAcc x) →
              List.foldl f none (khTrieToList ((khTrieGet outF_c s).getD .empty)) =
                List.foldl rStep none row := by
            intro f hf
            have hfeq : f = rStep := funext fun bAcc => funext fun x => hf bAcc x
            rw [hfeq]
          conv at hpiv =>
            rw [h_fold_rStep _ (fun bAcc x => by
              dsimp only [rStep, row]
              split_ifs
              · cases List.find? (fun p => Nat.beq p.1 0) x.2 with
                | none => rfl
                | some zp =>
                  rcases zp with ⟨_, _⟩
                  cases bAcc with
                  | none => rfl
                  | some bq => rcases bq with ⟨_, _, _, _⟩; rfl
              · rfl)]
          cases h_rb : List.foldl rStep none row with
          | none =>
              rw [h_rb] at hpiv
              exact ih best rem h_best c s0 t0 phi hpiv
          | some rbVal =>
              rcases rbVal with ⟨cost, s_ign, t, phi'⟩
              obtain ⟨hs_ign_eq, h_cand_st⟩ := h_rb_spec cost s_ign t phi' h_rb
              subst s_ign
              have h_rb_best : ∀ c1 s1 t1 phi1,
                  some (cost, s, t, phi') = some (c1, s1, t1, phi1) →
                  IsValidCand aliveS_c outF_c s1 t1 phi1 := by
                intro c1 s1 t1 phi1 heq
                injection heq with h1
                injection h1 with _ h2
                injection h2 with hs1 h3
                injection h3 with ht1 hphi1
                subst hs1 ht1 hphi1
                exact h_cand_st
              rw [h_rb] at hpiv
              dsimp only at hpiv
              split_ifs at hpiv with h_ble1
              · exact h_rb_best c s0 t0 phi hpiv
              · cases best with
                | none =>
                    exact ih (some (cost, s, t, phi')) (s :: rem) h_rb_best c s0 t0 phi hpiv
                | some bestQuad =>
                    rcases bestQuad with ⟨cBest, sBest, tBest, phiBest⟩
                    dsimp only at hpiv
                    split_ifs at hpiv with h_blt
                    · exact ih (some (cost, s, t, phi')) (s :: rem) h_rb_best c s0 t0 phi hpiv
                    · exact ih (some (cBest, sBest, tBest, phiBest)) (s :: rem) h_best c s0 t0 phi hpiv
        · rw [h_dead] at hpiv
          simp only [↓reduceIte] at hpiv
          exact ih best rem h_best c s0 t0 phi hpiv

  
  have h_loop :
      ∀ (fuel_cur : ℕ) (candS_cur : List ℕ) (aliveS_cur aliveT_cur : KhNatTrie Bool)
        (outF_cur inT_cur : KhNatTrie (KhNatTrie KhCobLinComb))
        (cc_cur : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ))))))),
        ElimTrieState B T h aliveS_cur aliveT_cur outF_cur inT_cur →
        ValidCompCache cc_cur →
        Relation.ReflTransGen (IsSchurTrieStep B T h) (aliveS_cur, aliveT_cur, outF_cur)
          (khElimLoopFast5 mTable idH idH1 fuel_cur candS_cur aliveS_cur aliveT_cur
            outF_cur inT_cur cc_cur) := by
    intro fuel_cur
    induction fuel_cur with
    | zero =>
        intro candS_cur aliveS_cur aliveT_cur outF_cur inT_cur cc_cur _ _
        exact Relation.ReflTransGen.refl
    | succ fuel' ih =>
        intro candS_cur aliveS_cur aliveT_cur outF_cur inT_cur cc_cur hSt hCC
        rw [khElimLoopFast5]
        let cands := if candS_cur.isEmpty then (khTrieToList outF_cur).map Prod.fst else candS_cur
        rcases hpiv : khElimLoopFast5.pickFrom idH idH1 aliveS_cur outF_cur inT_cur cands none []
          with ⟨pivOpt, nextCands⟩
        dsimp only
        cases pivOpt with
        | none =>
            dsimp only
            cases candS_cur.isEmpty
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact ih [] aliveS_cur aliveT_cur outF_cur inT_cur cc_cur hSt hCC
            · simp only [↓reduceIte]
              exact Relation.ReflTransGen.refl
        | some pivQuad =>
            rcases pivQuad with ⟨cost, s0, t0, phi⟩
            dsimp only
            have hCand : IsValidCand aliveS_cur outF_cur s0 t0 phi :=
              h_pickFrom_sound aliveS_cur outF_cur inT_cur hSt.2.2.2.2.1 cands none []
                (by rintro _ _ _ _ ⟨⟩) cost s0 t0 phi (congrArg Prod.fst hpiv)

            
            obtain ⟨hs0_alive, ⟨lc_piv, h_piv_get, h_mem0⟩, h_id_eq⟩ := hCand
            obtain ⟨_, ht0_alive, _, h_nd_piv, h_wf_piv, h_deg0_piv⟩ :=
              hSt.2.2.2.2.2.2.2 s0 t0 lc_piv h_piv_get
            have hs0_lt : s0 < oH.length := (hSt.2.2.1 s0 true hs0_alive).1
            have ht0_lt : t0 < oH1.length := (hSt.2.2.2.1 t0 true ht0_alive).1
            obtain ⟨mid0, hid0, hm0⟩ := hIdH s0 hs0_lt
            obtain ⟨mid1, hid1, hm1⟩ := hIdH1 t0 ht0_lt
            have h_pair_piv : (mid0, (oH.getD s0 ([], 0)).2) = (mid1, (oH1.getD t0 ([], 0)).2) := by
              have htmp := h_id_eq
              rw [hid0, hid1] at htmp
              exact htmp
            injection h_pair_piv with h_mid01 h_q_piv
            have h_m_piv_eq : (oH.getD s0 ([], 0)).1 = (oH1.getD t0 ([], 0)).1 := by
              have hm_eq := hm0.symm.trans (h_mid01 ▸ hm1)
              exact Option.some.inj hm_eq
            have hObjPiv : oH.getD s0 ([], 0) = oH1.getD t0 ([], 0) :=
              Prod.ext h_m_piv_eq h_q_piv
            let midPiv := ((khTrieGet idH s0).getD (0, 0)).1
            let mPiv := (khTrieGet mTable midPiv).getD []
            have hmPiv_eq : mPiv = (oH.getD s0 ([], 0)).1 := by
              dsimp only [mPiv, midPiv]
              rw [hid0]
              dsimp only [Option.getD]
              rw [hm0]
            obtain ⟨hWfPhi, hNzPhi⟩ := h_wf_piv (0, phi) h_mem0
            let phiQ : ℚ := khFracToRat phi
            have hPhiNe : phiQ ≠ 0 := by
              intro h0
              have hz := (hTF_isZero phi hWfPhi).mpr h0
              rw [hz] at hNzPhi
              nomatch hNzPhi
            let negInvPhi := khFracNeg (khFracInv phi)
            obtain ⟨hWfInv, hRatInv⟩ := hTF_inv phi hWfPhi hNzPhi
            obtain ⟨hWfNegInv, hRatNegInv⟩ := hTF_neg (khFracInv phi) hWfInv
            have hNegInvQ : khFracToRat negInvPhi = -phiQ⁻¹ := by
              dsimp only [negInvPhi, phiQ]
              rw [hRatNegInv, hRatInv]

            have hPivOut : ∀ m : ℕ, evalOutTrie outF_cur s0 t0 m = phiQ * cobIdQ m := by
              intro m
              unfold evalOutTrie cobIdQ
              rw [h_piv_get]
              by_cases hm : m = 0
              · subst hm
                simp only [↓reduceIte, mul_one]
                exact h_eval_nodup_mem lc_piv 0 phi h_nd_piv h_mem0
              · simp only [hm, ↓reduceIte, mul_zero]
                by_contra hnz
                have hd0 := (h_deg0_piv m hnz).2
                change 2 * (khPopcount m : ℤ) =
                  ((khCyclesOfMatchings (oH.getD s0 ([], 0)).1 (oH1.getD t0 ([], 0)).1).length : ℤ) -
                    ((B.length / 2 : ℕ) : ℤ) -
                    ((oH.getD s0 ([], 0)).2 - (oH1.getD t0 ([], 0)).2) at hd0
                rw [← h_m_piv_eq, ← h_q_piv,
                    hSelfCycs (oH.getD s0 ([], 0)).1 (h_obj_bip h s0 hs0_lt)] at hd0
                have hpop0 : khPopcount m = 0 := by omega
                exact hm ((hTF_pop0 m).mp hpop0)

            
            let rowS0 := khTrieToList ((khTrieGet outF_cur s0).getD .empty)
            let colT0 := khTrieToList ((khTrieGet inT_cur t0).getD .empty)
            let gammas := rowS0.filter (fun p => !Nat.beq p.1 t0)
            let deltas := colT0.filter (fun p => !Nat.beq p.1 s0)
            let aliveS' := khTrieSet aliveS_cur s0 none
            let aliveT' := khTrieSet aliveT_cur t0 none
            let inT1 := rowS0.foldl (fun acc (t, _) => khTrieSet2 acc t s0 none) inT_cur
            let outF1 := khTrieSet outF_cur s0 none
            let outF2 := colT0.foldl (fun acc (s, _) => khTrieSet2 acc s t0 none) outF1
            let inT2 := khTrieSet inT1 t0 none

            obtain ⟨hRowS0_nd, hRowS0_mem⟩ := h_row_toList outF_cur hSt.2.2.2.2.1 s0
            obtain ⟨hColT0_nd, hColT0_mem_raw⟩ := h_row_toList inT_cur hSt.2.2.2.2.2.1 t0
            have hColT0_mem : ∀ s lc, (s, lc) ∈ colT0 ↔ khTrieGet2 outF_cur s t0 = some lc := by
              intro s lc
              rw [hColT0_mem_raw, hSt.2.2.2.2.2.2.1 s t0]

            have hGammas_nd : (gammas.map Prod.fst).Nodup :=
              List.Nodup.sublist (List.Sublist.map Prod.fst List.filter_sublist) hRowS0_nd
            have hDeltas_nd : (deltas.map Prod.fst).Nodup :=
              List.Nodup.sublist (List.Sublist.map Prod.fst List.filter_sublist) hColT0_nd

            have hGammas_mem : ∀ t gLc,
                (t, gLc) ∈ gammas ↔ khTrieGet2 outF_cur s0 t = some gLc ∧ t ≠ t0 := by
              intro t gLc
              dsimp only [gammas]
              rw [List.mem_filter, hRowS0_mem]
              constructor
              · rintro ⟨hg, hneb⟩
                refine ⟨hg, fun heq => ?_⟩
                subst heq
                simp at hneb
              · rintro ⟨hg, hne⟩
                exact ⟨hg, by simp [h_beq_false t t0 hne]⟩

            have hDeltas_mem : ∀ s dLc,
                (s, dLc) ∈ deltas ↔ khTrieGet2 outF_cur s t0 = some dLc ∧ s ≠ s0 := by
              intro s dLc
              dsimp only [deltas]
              rw [List.mem_filter, hColT0_mem]
              constructor
              · rintro ⟨hd, hneb⟩
                refine ⟨hd, fun heq => ?_⟩
                subst heq
                simp at hneb
              · rintro ⟨hd, hne⟩
                exact ⟨hd, by simp [h_beq_false s s0 hne]⟩

            have hGammas_zero : ∀ t : ℕ, t ≠ t0 → t ∉ gammas.map Prod.fst →
                evalOutTrie outF_cur s0 t = fun _ => 0 := by
              intro t ht_ne ht_notin
              ext m
              unfold evalOutTrie
              cases hg : khTrieGet2 outF_cur s0 t with
              | none => rfl
              | some gLc =>
                  have hin : (t, gLc) ∈ gammas := (hGammas_mem t gLc).mpr ⟨hg, ht_ne⟩
                  exact absurd (List.mem_map_of_mem (f := Prod.fst) hin) ht_notin

            have hDeltas_zero : ∀ s : ℕ, s ≠ s0 → s ∉ deltas.map Prod.fst →
                evalOutTrie outF_cur s t0 = fun _ => 0 := by
              intro s hs_ne hs_notin
              ext m
              unfold evalOutTrie
              cases hd : khTrieGet2 outF_cur s t0 with
              | none => rfl
              | some dLc =>
                  have hin : (s, dLc) ∈ deltas := (hDeltas_mem s dLc).mpr ⟨hd, hs_ne⟩
                  exact absurd (List.mem_map_of_mem (f := Prod.fst) hin) hs_notin

            obtain ⟨hCanOut1, hGetOut1⟩ := h_erase1_trie2 outF_cur hSt.2.2.2.2.1 s0
            obtain ⟨hCanOut2, hGetOut2_raw⟩ := h_del_col t0 colT0 outF1 hCanOut1
            have hGetOut2 : ∀ s t, khTrieGet2 outF2 s t =
                if s = s0 ∨ t = t0 then none else khTrieGet2 outF_cur s t := by
              intro s t
              rw [hGetOut2_raw s t, hGetOut1 s t]
              by_cases hs : s = s0
              · simp [hs]
              · by_cases ht : t = t0
                · subst ht
                  by_cases hmem : s ∈ colT0.map Prod.fst
                  · simp [hmem]
                  · simp only [hs, or_true, ↓reduceIte, hmem, and_true]
                    cases hgo : khTrieGet2 outF_cur s t with
                    | none => rfl
                    | some lc =>
                        have hin : (s, lc) ∈ colT0 := (hColT0_mem s lc).mpr hgo
                        exact absurd (List.mem_map_of_mem (f := Prod.fst) hin) hmem
                · simp [hs, ht]

            obtain ⟨hCanIn1, hGetIn1_raw⟩ := h_del_col s0 rowS0 inT_cur hSt.2.2.2.2.2.1
            obtain ⟨hCanIn2, hGetIn2_raw⟩ := h_erase1_trie2 inT1 hCanIn1 t0
            have hGetIn2 : ∀ s t, khTrieGet2 inT2 t s = khTrieGet2 outF2 s t := by
              intro s t
              rw [hGetIn2_raw t s, hGetIn1_raw t s, hSt.2.2.2.2.2.2.1 s t, hGetOut2 s t]
              by_cases ht : t = t0
              · simp [ht]
              · by_cases hs : s = s0
                · subst hs
                  by_cases hmem : t ∈ rowS0.map Prod.fst
                  · simp [ht, hmem]
                  · simp only [ht, ↓reduceIte, hmem, and_true, true_or]
                    cases hgo : khTrieGet2 outF_cur s t with
                    | none => rfl
                    | some lc =>
                        have hin : (t, lc) ∈ rowS0 := (hRowS0_mem t lc).mpr hgo
                        exact absurd (List.mem_map_of_mem (f := Prod.fst) hin) hmem
                · simp [hs, ht]

            have hState2 : ElimTrieState B T h aliveS' aliveT' outF2 inT2 := by
              refine ⟨hTF_set1 aliveS_cur s0 none hSt.1,
                      hTF_set1 aliveT_cur t0 none hSt.2.1,
                      ?_, ?_, hCanOut2, hCanIn2, hGetIn2, ?_⟩
              · intro s b hget
                rw [hTF_get1] at hget
                split_ifs at hget
                exact hSt.2.2.1 s b hget
              · intro t b hget
                rw [hTF_get1] at hget
                split_ifs at hget
                exact hSt.2.2.2.1 t b hget
              · intro s t lc hget
                rw [hGetOut2] at hget
                split_ifs at hget with h_or
                obtain ⟨hs_ne, ht_ne⟩ := not_or.mp h_or
                obtain ⟨hs_al, ht_al, hlc_ne, hlc_nd, hlc_wf, hlc_deg⟩ :=
                  hSt.2.2.2.2.2.2.2 s t lc hget
                refine ⟨?_, ?_, hlc_ne, hlc_nd, hlc_wf, hlc_deg⟩
                · dsimp only [aliveS']; simp [hTF_get1, hs_ne, hs_al]
                · dsimp only [aliveT']; simp [hTF_get1, ht_ne, ht_al]

            have hEvalOut2 : ∀ s t m, s ≠ s0 → t ≠ t0 →
                evalOutTrie outF2 s t m = evalOutTrie outF_cur s t m := by
              intro s t m hs ht
              unfold evalOutTrie
              simp [hGetOut2 s t, hs, ht]

            
            let cStep (midS midT : ℕ)
                (st : KhNatTrie KhFrac ×
                  KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ)))))))
                (p1 : ℕ × KhFrac) (p2 : ℕ × KhFrac) :
                KhNatTrie KhFrac ×
                  KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ)))))) :=
              let mS := (khTrieGet mTable midS).getD []
              let mT := (khTrieGet mTable midT).getD []
              let (tr2, cc2) := st
              let (m01, v1) := p1
              let (m12, v2) := p2
              let (items, cc3) := match khTrieGet5 cc2 midS m01 midPiv midT m12 with
                | some it => (it, cc2)
                | none =>
                    let it := khComposeBasis mS m01 mPiv m12 mT
                    (it, khTrieSet5 cc2 midS m01 midPiv midT m12 (some it))
              (khAddNatItemsTrie tr2 items (khFracMul v1 v2), cc3)

            let gCellStep (s : ℕ) (dLc : KhCobLinComb)
                (acc : KhNatTrie (KhNatTrie KhCobLinComb) × KhNatTrie (KhNatTrie KhCobLinComb) ×
                  KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ)))))))
                (tg : ℕ × KhCobLinComb) :
                KhNatTrie (KhNatTrie KhCobLinComb) × KhNatTrie (KhNatTrie KhCobLinComb) ×
                  KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ)))))) :=
              let midS := ((khTrieGet idH s).getD (0, 0)).1
              let (oA, iA, cC) := acc
              let (t, gLc) := tg
              let midT := ((khTrieGet idH1 t).getD (0, 0)).1
              let (corrTrie, cC') := dLc.foldl (fun (tr1, cc1) (m01, v1) =>
                gLc.foldl (fun (tr2, cc2) (m12, v2) =>
                  cStep midS midT (tr2, cc2) (m01, v1) (m12, v2)) (tr1, cc1)) (.empty, cC)
              let corr := khTrieToList corrTrie
              if corr.isEmpty then (oA, iA, cC')
              else
                let curLc := (khTrieGet2 oA s t).getD []
                let curTrie := khAddLinCombTrie .empty curLc khFracOne
                let newLc := khTrieToList (khAddLinCombTrie curTrie corr negInvPhi)
                let valOpt := if newLc.isEmpty then none else some newLc
                (khTrieSet2 oA s t valOpt, khTrieSet2 iA t s valOpt, cC')

            have h_cell_spec :
                ∀ (s : ℕ) (dLc : KhCobLinComb) (t : ℕ) (gLc : KhCobLinComb),
                  (s, dLc) ∈ deltas → (t, gLc) ∈ gammas →
                  ∀ (oA iA : KhNatTrie (KhNatTrie KhCobLinComb))
                    (cC : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ))))))),
                    ElimTrieState B T h aliveS' aliveT' oA iA →
                    ValidCompCache cC →
                    let res := gCellStep s dLc (oA, iA, cC) (t, gLc)
                    ElimTrieState B T h aliveS' aliveT' res.1 res.2.1 ∧
                    ValidCompCache res.2.2 ∧
                    (∀ s' t' m, ¬(s' = s ∧ t' = t) →
                      evalOutTrie res.1 s' t' m = evalOutTrie oA s' t' m) ∧
                    (∀ m, evalOutTrie res.1 s t m =
                      evalOutTrie oA s t m -
                        phiQ⁻¹ * cobCompQ (oH.getD s ([], 0)).1 (oH.getD s0 ([], 0)).1
                          (oH1.getD t ([], 0)).1 (evalOutTrie outF_cur s t0)
                          (evalOutTrie outF_cur s0 t) m) := by
              intro s dLc t gLc hd_in hg_in oA iA cC hStA hCCA
              obtain ⟨hd_get, hs_ne⟩ := (hDeltas_mem s dLc).mp hd_in
              obtain ⟨hg_get, ht_ne⟩ := (hGammas_mem t gLc).mp hg_in
              obtain ⟨hs_al, _, _, hd_nd, hd_wf, hd_deg_raw⟩ :=
                hSt.2.2.2.2.2.2.2 s t0 dLc hd_get
              obtain ⟨_, ht_al, _, hg_nd, hg_wf, hg_deg⟩ :=
                hSt.2.2.2.2.2.2.2 s0 t gLc hg_get
              have hs_lt : s < oH.length := (hSt.2.2.1 s true hs_al).1
              have ht_lt : t < oH1.length := (hSt.2.2.2.1 t true ht_al).1
              have hs_al' : khTrieGet aliveS' s = some true := by
                dsimp only [aliveS']; simp [hTF_get1, hs_ne, hs_al]
              have ht_al' : khTrieGet aliveT' t = some true := by
                dsimp only [aliveT']; simp [hTF_get1, ht_ne, ht_al]
              obtain ⟨mid_s, hid_s, hm_s⟩ := hIdH s hs_lt
              obtain ⟨mid_t, hid_t, hm_t⟩ := hIdH1 t ht_lt
              let midS := ((khTrieGet idH s).getD (0, 0)).1
              let midT := ((khTrieGet idH1 t).getD (0, 0)).1
              let mS := (khTrieGet mTable midS).getD []
              let mT := (khTrieGet mTable midT).getD []
              have hmS_eq : mS = (oH.getD s ([], 0)).1 := by
                dsimp only [mS, midS]; rw [hid_s]; dsimp only [Option.getD]; rw [hm_s]
              have hmT_eq : mT = (oH1.getD t ([], 0)).1 := by
                dsimp only [mT, midT]; rw [hid_t]; dsimp only [Option.getD]; rw [hm_t]
              have hd_deg : IsDegZeroCob B (oH.getD s ([], 0)).1 (oH.getD s0 ([], 0)).1
                  (oH.getD s ([], 0)).2 (oH.getD s0 ([], 0)).2 (evalCobLc dLc) := by
                have htmp := hd_deg_raw
                change IsDegZeroCob B (oH.getD s ([], 0)).1 (oH1.getD t0 ([], 0)).1
                  (oH.getD s ([], 0)).2 (oH1.getD t0 ([], 0)).2 (evalCobLc dLc) at htmp
                rwa [← h_m_piv_eq, ← h_q_piv] at htmp
              have hd_eval_eq : evalOutTrie outF_cur s t0 = evalCobLc dLc := by
                ext m; simp [evalOutTrie, hd_get]
              have hg_eval_eq : evalOutTrie outF_cur s0 t = evalCobLc gLc := by
                ext m; simp [evalOutTrie, hg_get]
              have hd_bounds : ∀ p ∈ dLc,
                  p.1 < (1 <<< (khCyclesOfMatchings (oH.getD s ([], 0)).1
                    (oH.getD s0 ([], 0)).1).length) := by
                rintro ⟨m01, v1⟩ hp
                obtain ⟨hwf1, hnz1⟩ := hd_wf (m01, v1) hp
                have hrat_nz : khFracToRat v1 ≠ 0 := by
                  intro h0
                  have hz := (hTF_isZero v1 hwf1).mpr h0
                  rw [hz] at hnz1; nomatch hnz1
                have hev : evalCobLc dLc m01 ≠ 0 := by
                  rw [h_eval_nodup_mem dLc m01 v1 hd_nd hp]; exact hrat_nz
                exact (hd_deg m01 hev).1
              have hg_bounds : ∀ p ∈ gLc,
                  p.1 < (1 <<< (khCyclesOfMatchings (oH.getD s0 ([], 0)).1
                    (oH1.getD t ([], 0)).1).length) := by
                rintro ⟨m12, v2⟩ hp
                obtain ⟨hwf2, hnz2⟩ := hg_wf (m12, v2) hp
                have hrat_nz : khFracToRat v2 ≠ 0 := by
                  intro h0
                  have hz := (hTF_isZero v2 hwf2).mpr h0
                  rw [hz] at hnz2; nomatch hnz2
                have hev : evalCobLc gLc m12 ≠ 0 := by
                  rw [h_eval_nodup_mem gLc m12 v2 hg_nd hp]; exact hrat_nz
                exact (hg_deg m12 hev).1

              let W (m01 m12 m02 : ℕ) : ℚ :=
                (((khComposeBasis mS m01 mPiv m12 mT).filter (fun p => Nat.beq p.1 m02)).map
                  (fun p => (p.2 : ℚ))).sum

              have h_inner_fold : ∀ (m01 : ℕ) (v1 : KhFrac), IsWfFrac v1 →
                  ∀ (l2 : List (ℕ × KhFrac)), (∀ p ∈ l2, IsWfFrac p.2) →
                  ∀ (tr : KhNatTrie KhFrac)
                    (cc : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ))))))),
                    IsWfFracTrie tr → ValidCompCache cc →
                    let out := l2.foldl (fun (tr2, cc2) (m12, v2) =>
                      cStep midS midT (tr2, cc2) (m01, v1) (m12, v2)) (tr, cc)
                    IsWfFracTrie out.1 ∧ ValidCompCache out.2 ∧
                    ∀ m02 : ℕ, khFracToRat ((khTrieGet out.1 m02).getD khFracZero) =
                      khFracToRat ((khTrieGet tr m02).getD khFracZero) +
                        (l2.map (fun p2 => khFracToRat v1 * khFracToRat p2.2 * W m01 p2.1 m02)).sum := by
                intro m01 v1 hwf1 l2
                induction l2 with
                | nil =>
                    intro _ tr cc hWfTr hCC_in
                    refine ⟨hWfTr, hCC_in, fun m02 => ?_⟩
                    simp
                | cons p2 tl2 ih2 =>
                    rcases p2 with ⟨m12, v2⟩
                    intro hl2 tr cc hWfTr hCC_in
                    have hwf2 : IsWfFrac v2 := hl2 (m12, v2) List.mem_cons_self
                    have htl2 : ∀ p ∈ tl2, IsWfFrac p.2 :=
                      fun p hp => hl2 p (List.mem_cons_of_mem _ hp)
                    obtain ⟨hwf_mul, hrat_mul⟩ := hTF_mul v1 v2 hwf1 hwf2
                    obtain ⟨hit_eq, hCC3⟩ :=
                      h_cc_lookup_or_insert cc midS m01 midPiv midT m12 hCC_in
                    dsimp only [List.foldl_cons, cStep]
                    let stepPair := match khTrieGet5 cc midS m01 midPiv midT m12 with
                      | some it => (it, cc)
                      | none =>
                          let it := khComposeBasis mS m01 mPiv m12 mT
                          (it, khTrieSet5 cc midS m01 midPiv midT m12 (some it))
                    change stepPair.1 = khComposeBasis mS m01 mPiv m12 mT at hit_eq
                    change ValidCompCache stepPair.2 at hCC3
                    obtain ⟨hWfTr1, hEvTr1⟩ :=
                      hTF_addNat tr stepPair.1 (khFracMul v1 v2) hWfTr hwf_mul
                    obtain ⟨hWfOut, hCCOut, hEvOut⟩ :=
                      ih2 htl2 (khAddNatItemsTrie tr stepPair.1 (khFracMul v1 v2)) stepPair.2
                        hWfTr1 hCC3
                    refine ⟨hWfOut, hCCOut, fun m02 => ?_⟩
                    rw [hEvOut m02, hEvTr1 m02, hrat_mul, hit_eq]
                    rw [List.map_cons, List.sum_cons]
                    dsimp only [W]
                    rw [add_assoc]

              have h_outer_fold :
                  ∀ (l1 : List (ℕ × KhFrac)), (∀ p ∈ l1, IsWfFrac p.2) →
                  ∀ (tr : KhNatTrie KhFrac)
                    (cc : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ))))))),
                    IsWfFracTrie tr → ValidCompCache cc →
                    let out := l1.foldl (fun (tr1, cc1) (m01, v1) =>
                      gLc.foldl (fun (tr2, cc2) (m12, v2) =>
                        cStep midS midT (tr2, cc2) (m01, v1) (m12, v2)) (tr1, cc1)) (tr, cc)
                    IsWfFracTrie out.1 ∧ ValidCompCache out.2 ∧
                    ∀ m02 : ℕ, khFracToRat ((khTrieGet out.1 m02).getD khFracZero) =
                      khFracToRat ((khTrieGet tr m02).getD khFracZero) +
                        (l1.map (fun p1 =>
                          (gLc.map (fun p2 =>
                            khFracToRat p1.2 * khFracToRat p2.2 * W p1.1 p2.1 m02)).sum)).sum := by
                intro l1
                induction l1 with
                | nil =>
                    intro _ tr cc hWfTr hCC_in
                    refine ⟨hWfTr, hCC_in, fun m02 => ?_⟩
                    simp
                | cons p1 tl1 ih1 =>
                    rcases p1 with ⟨m01, v1⟩
                    intro hl1 tr cc hWfTr hCC_in
                    have hwf1 : IsWfFrac v1 := hl1 (m01, v1) List.mem_cons_self
                    have htl1 : ∀ p ∈ tl1, IsWfFrac p.2 :=
                      fun p hp => hl1 p (List.mem_cons_of_mem _ hp)
                    have hg_wf_only : ∀ p ∈ gLc, IsWfFrac p.2 :=
                      fun p hp => (hg_wf p hp).1
                    obtain ⟨hWfMid, hCCMid, hEvMid⟩ :=
                      h_inner_fold m01 v1 hwf1 gLc hg_wf_only tr cc hWfTr hCC_in
                    dsimp only [List.foldl_cons]
                    obtain ⟨hWfOut, hCCOut, hEvOut⟩ :=
                      ih1 htl1 _ _ hWfMid hCCMid
                    refine ⟨hWfOut, hCCOut, fun m02 => ?_⟩
                    rw [hEvOut m02, hEvMid m02, List.map_cons, List.sum_cons, add_assoc]

              have hd_wf_only : ∀ p ∈ dLc, IsWfFrac p.2 := fun p hp => (hd_wf p hp).1
              obtain ⟨hWfCorrTrie, hCC', hEvCorrTrie⟩ :=
                h_outer_fold dLc hd_wf_only .empty cC h_wf_empty hCCA
              dsimp only [gCellStep]
              rcases hdbl : dLc.foldl (fun (tr1, cc1) (m01, v1) =>
                gLc.foldl (fun (tr2, cc2) (m12, v2) =>
                  cStep midS midT (tr2, cc2) (m01, v1) (m12, v2)) (tr1, cc1)) (.empty, cC)
                with ⟨corrTrie, cC'⟩
              rw [hdbl] at hWfCorrTrie hCC' hEvCorrTrie
              have hdbl' := hdbl
              dsimp only [midS, midT] at hdbl'
              rw [hdbl']
              dsimp only at hWfCorrTrie hCC' hEvCorrTrie ⊢
              let corr := khTrieToList corrTrie

              have h_corr_eq : ∀ m02 : ℕ, evalCobLc corr m02 =
                  cobCompQ (oH.getD s ([], 0)).1 (oH.getD s0 ([], 0)).1 (oH1.getD t ([], 0)).1
                    (evalOutTrie outF_cur s t0) (evalOutTrie outF_cur s0 t) m02 := by
                intro m02
                rw [hTF_evalToList corrTrie hWfCorrTrie m02, hEvCorrTrie m02]
                have h_emp_zero : khFracToRat ((khTrieGet .empty m02).getD khFracZero) = 0 :=
                  hTF_rat0
                rw [h_emp_zero, zero_add]
                let M0 := (oH.getD s ([], 0)).1
                let M1 := (oH.getD s0 ([], 0)).1
                let M2 := (oH1.getD t ([], 0)).1
                let W0 (m01 m12 : ℕ) : ℚ :=
                  (((khComposeBasis M0 m01 M1 m12 M2).filter (fun p => Nat.beq p.1 m02)).map
                    (fun p => (p.2 : ℚ))).sum
                have hW_eq : ∀ m01 m12, W m01 m12 m02 = W0 m01 m12 := by
                  intro m01 m12
                  dsimp only [W, W0, M0, M1, M2]
                  rw [hmS_eq, hmPiv_eq, hmT_eq]
                have h_inner_sum : ∀ p1 : ℕ × KhFrac,
                    (gLc.map (fun p2 => khFracToRat p1.2 * khFracToRat p2.2 * W p1.1 p2.1 m02)).sum =
                      khFracToRat p1.2 *
                        ((List.range (1 <<< (khCyclesOfMatchings M1 M2).length)).map
                          (fun m12 => evalCobLc gLc m12 * W0 p1.1 m12)).sum := by
                  intro p1
                  simp_rw [hW_eq, mul_assoc]
                  rw [List.sum_map_mul_left,
                      h_sum_lc_range gLc (1 <<< (khCyclesOfMatchings M1 M2).length)
                        (fun m12 => W0 p1.1 m12) hg_bounds]
                simp_rw [h_inner_sum]
                rw [h_sum_lc_range dLc (1 <<< (khCyclesOfMatchings M0 M1).length)
                      (fun m01 => ((List.range (1 <<< (khCyclesOfMatchings M1 M2).length)).map
                        (fun m12 => evalCobLc gLc m12 * W0 m01 m12)).sum) hd_bounds]
                have h_push : ∀ m01 : ℕ,
                    evalCobLc dLc m01 *
                      ((List.range (1 <<< (khCyclesOfMatchings M1 M2).length)).map
                        (fun m12 => evalCobLc gLc m12 * W0 m01 m12)).sum =
                    ((List.range (1 <<< (khCyclesOfMatchings M1 M2).length)).map
                      (fun m12 => evalCobLc dLc m01 * evalCobLc gLc m12 * W0 m01 m12)).sum := by
                  intro m01
                  rw [← List.sum_map_mul_left]
                  simp_rw [mul_assoc]
                simp_rw [h_push]
                rw [hd_eval_eq, hg_eval_eq]
                rfl

              cases h_cemp : (khTrieToList corrTrie).isEmpty
              · 
                simp only [Bool.false_eq_true, ↓reduceIte]
                let curLc := (khTrieGet2 oA s t).getD []
                have h_cur_props : (∀ p ∈ curLc, IsWfFrac p.2) ∧
                    (∀ m, evalCobLc curLc m = evalOutTrie oA s t m) ∧
                    IsDegZeroCob B (oH.getD s ([], 0)).1 (oH1.getD t ([], 0)).1
                      (oH.getD s ([], 0)).2 (oH1.getD t ([], 0)).2 (evalCobLc curLc) := by
                  dsimp only [curLc]
                  unfold evalOutTrie
                  cases h_oa : khTrieGet2 oA s t with
                  | none =>
                      dsimp only [Option.getD]
                      refine ⟨?_, fun _ => rfl, h_deg0_zero _ _ _ _⟩
                      intro _ hp
                      cases hp
                  | some lc0 =>
                      dsimp only [Option.getD]
                      obtain ⟨_, _, _, _, hwf0, hdeg0⟩ := hStA.2.2.2.2.2.2.2 s t lc0 h_oa
                      exact ⟨fun p hp => (hwf0 p hp).1, fun _ => rfl, hdeg0⟩
                have h_corr_wf : ∀ p ∈ corr, IsWfFrac p.2 := by
                  rintro ⟨m_c, v_c⟩ hp_c
                  have hget_c : khTrieGet corrTrie m_c = some v_c :=
                    (hTF_toList corrTrie hWfCorrTrie.1).2 m_c v_c |>.mp hp_c
                  exact (hWfCorrTrie.2 m_c v_c hget_c).1
                let curTrie := khAddLinCombTrie .empty curLc khFracOne
                obtain ⟨hWfCurTrie, hEvCurTrie⟩ :=
                  hTF_addLc .empty curLc khFracOne h_wf_empty h_cur_props.1 hTF_wf1
                let resTrie := khAddLinCombTrie curTrie corr negInvPhi
                obtain ⟨hWfResTrie, hEvResTrie⟩ :=
                  hTF_addLc curTrie corr negInvPhi hWfCurTrie h_corr_wf hWfNegInv
                let newLc := khTrieToList resTrie
                have h_newLc_eval : ∀ m : ℕ, evalCobLc newLc m =
                    evalOutTrie oA s t m -
                      phiQ⁻¹ * cobCompQ (oH.getD s ([], 0)).1 (oH.getD s0 ([], 0)).1
                        (oH1.getD t ([], 0)).1 (evalOutTrie outF_cur s t0)
                        (evalOutTrie outF_cur s0 t) m := by
                  intro m
                  rw [hTF_evalToList resTrie hWfResTrie m, hEvResTrie m, hEvCurTrie m]
                  have h_emp0 : khFracToRat ((khTrieGet .empty m).getD khFracZero) = 0 := hTF_rat0
                  rw [h_emp0, hTF_rat1, zero_add, one_mul, h_cur_props.2.1 m, hNegInvQ,
                      h_corr_eq m, neg_mul, ← sub_eq_add_neg]
                obtain ⟨hNew_nd, hNew_mem⟩ := hTF_toList resTrie hWfResTrie.1
                have hNew_wf : ∀ mv ∈ newLc, IsWfFrac mv.2 ∧ khFracIsZero mv.2 = false := by
                  rintro ⟨mk, vk⟩ hmv
                  exact hWfResTrie.2 mk vk ((hNew_mem mk vk).mp hmv)
                have hComp_deg : IsDegZeroCob B (oH.getD s ([], 0)).1 (oH1.getD t ([], 0)).1
                    (oH.getD s ([], 0)).2 (oH1.getD t ([], 0)).2
                    (cobCompQ (oH.getD s ([], 0)).1 (oH.getD s0 ([], 0)).1
                      (oH1.getD t ([], 0)).1 (evalOutTrie outF_cur s t0)
                      (evalOutTrie outF_cur s0 t)) := by
                  rw [hd_eval_eq, hg_eval_eq]
                  exact hCompDeg0
                    (oH.getD s ([], 0)).1 (oH.getD s0 ([], 0)).1 (oH1.getD t ([], 0)).1
                    (oH.getD s ([], 0)).2 (oH.getD s0 ([], 0)).2 (oH1.getD t ([], 0)).2
                    (evalCobLc dLc) (evalCobLc gLc)
                    (h_obj_bip h s hs_lt) (h_obj_bip h s0 hs0_lt) (h_obj_bip (h + 1) t ht_lt)
                    hd_deg hg_deg
                have hNew_deg : IsDegZeroCob B (oH.getD s ([], 0)).1 (oH1.getD t ([], 0)).1
                    (oH.getD s ([], 0)).2 (oH1.getD t ([], 0)).2 (evalCobLc newLc) := by
                  have h_fn_eq : evalCobLc newLc = fun m =>
                      evalCobLc curLc m -
                        phiQ⁻¹ * cobCompQ (oH.getD s ([], 0)).1 (oH.getD s0 ([], 0)).1
                          (oH1.getD t ([], 0)).1 (evalOutTrie outF_cur s t0)
                          (evalOutTrie outF_cur s0 t) m := by
                    ext m
                    rw [h_newLc_eval m, h_cur_props.2.1 m]
                  rw [h_fn_eq]
                  exact h_deg0_sub_smul _ _ _ _ _ _ (phiQ⁻¹) h_cur_props.2.2 hComp_deg

                let valOpt := if newLc.isEmpty then none else some newLc
                refine ⟨?_, hCC', ?_, ?_⟩
                · refine ⟨hStA.1, hStA.2.1, hStA.2.2.1, hStA.2.2.2.1,
                          hTF_set2 oA s t valOpt hStA.2.2.2.2.1,
                          hTF_set2 iA t s valOpt hStA.2.2.2.2.2.1, ?_, ?_⟩
                  · intro s' t'
                    rw [hTF_get2, hTF_get2, hStA.2.2.2.2.2.2.1 s' t']
                    by_cases hst : s' = s ∧ t' = t
                    · rcases hst with ⟨rfl, rfl⟩; simp
                    · have hts : ¬(t' = t ∧ s' = s) := fun h => hst ⟨h.2, h.1⟩
                      simp [hst, hts]
                  · intro s' t' lc' hget'
                    rw [hTF_get2] at hget'
                    split_ifs at hget' with hst h_nemp
                    · rcases hst with ⟨rfl, rfl⟩
                      injection hget' with hlc_eq
                      subst hlc_eq
                      have hne_nil : newLc ≠ [] := by
                        intro hnil
                        apply h_nemp
                        change newLc.isEmpty = true
                        simp [hnil]
                      exact ⟨hs_al', ht_al', hne_nil, hNew_nd, hNew_wf, hNew_deg⟩
                    · exact hStA.2.2.2.2.2.2.2 s' t' lc' hget'
                · intro s' t' m hne_st
                  unfold evalOutTrie
                  simp [hTF_get2, hne_st]
                · intro m
                  unfold evalOutTrie
                  simp only [hTF_get2, and_self, ↓reduceIte]
                  cases h_nemp :
                    (khTrieToList (khAddLinCombTrie
                      (khAddLinCombTrie .empty ((khTrieGet2 oA s t).getD []) khFracOne)
                      (khTrieToList corrTrie) negInvPhi)).isEmpty
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    exact h_newLc_eval m
                  · simp only [↓reduceIte]
                    have hnil : newLc = [] := List.isEmpty_iff.mp h_nemp
                    have h0 : evalCobLc newLc m = 0 := by simp [hnil, evalCobLc]
                    exact h0.symm.trans (h_newLc_eval m)
              · 
                simp only [↓reduceIte]
                have h_corr_nil : corr = [] := List.isEmpty_iff.mp h_cemp
                refine ⟨hStA, hCC', by simp, fun m => ?_⟩
                have h_comp0 :
                    cobCompQ (oH.getD s ([], 0)).1 (oH.getD s0 ([], 0)).1 (oH1.getD t ([], 0)).1
                      (evalOutTrie outF_cur s t0) (evalOutTrie outF_cur s0 t) m = 0 := by
                  rw [← h_corr_eq m, h_corr_nil]
                  rfl
                rw [h_comp0, mul_zero, sub_zero]

            
            have h_gammas_fold :
                ∀ (s : ℕ) (dLc : KhCobLinComb), (s, dLc) ∈ deltas →
                ∀ (gs : List (ℕ × KhCobLinComb)),
                  (gs.map Prod.fst).Nodup →
                  (∀ p ∈ gs, p ∈ gammas) →
                  ∀ (oA iA : KhNatTrie (KhNatTrie KhCobLinComb))
                    (cC : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ))))))),
                    ElimTrieState B T h aliveS' aliveT' oA iA →
                    ValidCompCache cC →
                    let res := gs.foldl (gCellStep s dLc) (oA, iA, cC)
                    ElimTrieState B T h aliveS' aliveT' res.1 res.2.1 ∧
                    ValidCompCache res.2.2 ∧
                    (∀ s' t' m, s' ≠ s → evalOutTrie res.1 s' t' m = evalOutTrie oA s' t' m) ∧
                    (∀ t' m, t' ∉ gs.map Prod.fst →
                      evalOutTrie res.1 s t' m = evalOutTrie oA s t' m) ∧
                    (∀ t m, t ∈ gs.map Prod.fst →
                      evalOutTrie res.1 s t m =
                        evalOutTrie oA s t m -
                          phiQ⁻¹ * cobCompQ (oH.getD s ([], 0)).1 (oH.getD s0 ([], 0)).1
                            (oH1.getD t ([], 0)).1 (evalOutTrie outF_cur s t0)
                            (evalOutTrie outF_cur s0 t) m) := by
              intro s dLc hd_in gs
              induction gs with
              | nil =>
                  intro _ _ oA iA cC hStA hCCA
                  exact ⟨hStA, hCCA, fun _ _ _ _ => rfl, fun _ _ _ => rfl,
                    fun _ _ hmem => nomatch hmem⟩
              | cons g_hd gs_tl ihg =>
                  rcases g_hd with ⟨t_hd, gLc_hd⟩
                  intro hgs_nd hgs_sub oA iA cC hStA hCCA
                  rw [List.map_cons, List.nodup_cons] at hgs_nd
                  obtain ⟨ht_notin, htl_nd⟩ := hgs_nd
                  have h_hd_in : (t_hd, gLc_hd) ∈ gammas := hgs_sub (t_hd, gLc_hd) List.mem_cons_self
                  have h_tl_sub : ∀ p ∈ gs_tl, p ∈ gammas :=
                    fun p hp => hgs_sub p (List.mem_cons_of_mem _ hp)
                  obtain ⟨hSt1, hCC1, hUnch1, hUpd1⟩ :=
                    h_cell_spec s dLc t_hd gLc_hd hd_in h_hd_in oA iA cC hStA hCCA
                  dsimp only [List.foldl_cons]
                  let mid := gCellStep s dLc (oA, iA, cC) (t_hd, gLc_hd)
                  obtain ⟨hSt2, hCC2, hOthRow2, hNotIn2, hIn2⟩ :=
                    ihg htl_nd h_tl_sub mid.1 mid.2.1 mid.2.2 hSt1 hCC1
                  refine ⟨hSt2, hCC2, ?_, ?_, ?_⟩
                  · intro s' t' m hs'
                    rw [hOthRow2 s' t' m hs', hUnch1 s' t' m (fun h => hs' h.1)]
                  · intro t' m ht'
                    rw [List.map_cons, List.mem_cons, not_or] at ht'
                    rw [hNotIn2 t' m ht'.2, hUnch1 s t' m (fun h => ht'.1 h.2)]
                  · intro t m ht
                    rw [List.map_cons, List.mem_cons] at ht
                    rcases ht with rfl | htl_in
                    · rw [hNotIn2 t m ht_notin, hUpd1 m]
                    · have ht_ne : t ≠ t_hd := fun heq => ht_notin (heq ▸ htl_in)
                      rw [hIn2 t m htl_in, hUnch1 s t m (fun h => ht_ne h.2)]

            let dRowStep
                (acc : KhNatTrie (KhNatTrie KhCobLinComb) × KhNatTrie (KhNatTrie KhCobLinComb) ×
                  KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ)))))) × List ℕ)
                (sd : ℕ × KhCobLinComb) :
                KhNatTrie (KhNatTrie KhCobLinComb) × KhNatTrie (KhNatTrie KhCobLinComb) ×
                  KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ)))))) × List ℕ :=
              let (oAcc, iAcc, cCache, tS) := acc
              let (s, dLc) := sd
              let (oAcc', iAcc', cCache') := gammas.foldl (gCellStep s dLc) (oAcc, iAcc, cCache)
              (oAcc', iAcc', cCache', s :: tS)

            have h_deltas_fold :
                ∀ (ds : List (ℕ × KhCobLinComb)),
                  (ds.map Prod.fst).Nodup →
                  (∀ p ∈ ds, p ∈ deltas) →
                  ∀ (oAcc iAcc : KhNatTrie (KhNatTrie KhCobLinComb))
                    (cCache : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ)))))))
                    (tS : List ℕ),
                    ElimTrieState B T h aliveS' aliveT' oAcc iAcc →
                    ValidCompCache cCache →
                    let res := ds.foldl dRowStep (oAcc, iAcc, cCache, tS)
                    ElimTrieState B T h aliveS' aliveT' res.1 res.2.1 ∧
                    ValidCompCache res.2.2.1 ∧
                    (∀ s t m, s ∉ ds.map Prod.fst →
                      evalOutTrie res.1 s t m = evalOutTrie oAcc s t m) ∧
                    (∀ s t m, s ∈ ds.map Prod.fst → t ≠ t0 →
                      evalOutTrie res.1 s t m =
                        evalOutTrie oAcc s t m -
                          phiQ⁻¹ * cobCompQ (oH.getD s ([], 0)).1 (oH.getD s0 ([], 0)).1
                            (oH1.getD t ([], 0)).1 (evalOutTrie outF_cur s t0)
                            (evalOutTrie outF_cur s0 t) m) := by
              intro ds
              induction ds with
              | nil =>
                  intro _ _ oAcc iAcc cCache _ hStAcc hCCAcc
                  exact ⟨hStAcc, hCCAcc, fun _ _ _ _ => rfl, fun _ _ _ hmem _ => nomatch hmem⟩
              | cons d_hd ds_tl ihd =>
                  rcases d_hd with ⟨s_hd, dLc_hd⟩
                  intro hds_nd hds_sub oAcc iAcc cCache tS hStAcc hCCAcc
                  rw [List.map_cons, List.nodup_cons] at hds_nd
                  obtain ⟨hs_notin, htl_nd⟩ := hds_nd
                  have h_hd_in : (s_hd, dLc_hd) ∈ deltas := hds_sub (s_hd, dLc_hd) List.mem_cons_self
                  have h_tl_sub : ∀ p ∈ ds_tl, p ∈ deltas :=
                    fun p hp => hds_sub p (List.mem_cons_of_mem _ hp)
                  obtain ⟨hSt1, hCC1, hOthRow1, hNotG1, hInG1⟩ :=
                    h_gammas_fold s_hd dLc_hd h_hd_in gammas hGammas_nd (fun p hp => hp)
                      oAcc iAcc cCache hStAcc hCCAcc
                  have hRowAllT : ∀ t m, t ≠ t0 →
                      evalOutTrie (gammas.foldl (gCellStep s_hd dLc_hd) (oAcc, iAcc, cCache)).1
                        s_hd t m =
                      evalOutTrie oAcc s_hd t m -
                        phiQ⁻¹ * cobCompQ (oH.getD s_hd ([], 0)).1 (oH.getD s0 ([], 0)).1
                          (oH1.getD t ([], 0)).1 (evalOutTrie outF_cur s_hd t0)
                          (evalOutTrie outF_cur s0 t) m := by
                    intro t m ht_ne
                    by_cases htg : t ∈ gammas.map Prod.fst
                    · exact hInG1 t m htg
                    · rw [hNotG1 t m htg, hGammas_zero t ht_ne htg,
                          h_comp_zero_right, mul_zero, sub_zero]
                  dsimp only [List.foldl_cons, dRowStep]
                  let gRes := gammas.foldl (gCellStep s_hd dLc_hd) (oAcc, iAcc, cCache)
                  obtain ⟨hSt2, hCC2, hNotD2, hInD2⟩ :=
                    ihd htl_nd h_tl_sub gRes.1 gRes.2.1 gRes.2.2 (s_hd :: tS) hSt1 hCC1
                  refine ⟨hSt2, hCC2, ?_, ?_⟩
                  · intro s t m hs_not
                    rw [List.map_cons, List.mem_cons, not_or] at hs_not
                    rw [hNotD2 s t m hs_not.2, hOthRow1 s t m hs_not.1]
                  · intro s t m hs_in ht_ne
                    rw [List.map_cons, List.mem_cons] at hs_in
                    rcases hs_in with rfl | htl_in
                    · rw [hNotD2 s t m hs_notin, hRowAllT t m ht_ne]
                    · have hs_ne : s ≠ s_hd := fun heq => hs_notin (heq ▸ htl_in)
                      rw [hInD2 s t m htl_in ht_ne, hOthRow1 s t m hs_ne]

            obtain ⟨hState3, hCC3, hNotDeltas, hInDeltas⟩ :=
              h_deltas_fold deltas hDeltas_nd (fun p hp => hp)
                outF2 inT2 cc_cur nextCands hState2 hCC

            let fullRes := deltas.foldl dRowStep (outF2, inT2, cc_cur, nextCands)
            let outF3 := fullRes.1
            let inT3 := fullRes.2.1
            let compCache' := fullRes.2.2.1
            let touchedS := fullRes.2.2.2

            have hSchur : ∀ s t m : ℕ, s ≠ s0 → t ≠ t0 →
                evalOutTrie outF3 s t m =
                  evalOutTrie outF_cur s t m -
                    phiQ⁻¹ * cobCompQ (oH.getD s ([], 0)).1 (oH.getD s0 ([], 0)).1
                      (oH1.getD t ([], 0)).1 (evalOutTrie outF_cur s t0)
                      (evalOutTrie outF_cur s0 t) m := by
              intro s t m hs_ne ht_ne
              by_cases hsd : s ∈ deltas.map Prod.fst
              · rw [hInDeltas s t m hsd ht_ne, hEvalOut2 s t m hs_ne ht_ne]
              · rw [hNotDeltas s t m hsd, hEvalOut2 s t m hs_ne ht_ne,
                    hDeltas_zero s hs_ne hsd, h_comp_zero_left, mul_zero, sub_zero]

            have hStep : IsSchurTrieStep B T h
                (aliveS_cur, aliveT_cur, outF_cur) (aliveS', aliveT', outF3) := by
              refine ⟨⟨inT_cur, hSt⟩, ⟨inT3, hState3⟩, s0, t0, phiQ,
                      hs0_alive, ht0_alive, hObjPiv, hPhiNe, hPivOut,
                      fun s => hTF_get1 aliveS_cur s0 none s,
                      fun t => hTF_get1 aliveT_cur t0 none t,
                      hSchur⟩

            exact Relation.ReflTransGen.head hStep
              (ih touchedS aliveS' aliveT' outF3 inT3 compCache' hState3 hCC3)

  exact h_loop fuel candS aliveS aliveT outF inT .empty hState h_cc_empty


theorem kh_schur_retract_homotopy_step : BipartiteCobordismSpec →
    ∀ (B : List ℕ) (col : ℕ → Bool) (T_post T_pre : KhTangleComplex)
      (h : ℤ) (p0 q0 : ℕ) (phiQ : ℚ),
      ValidTangleComplex B col T_pre →
      ValidTanglePreComplex B col T_post →
      p0 < (khGetObjs T_pre h).length →
      q0 < (khGetObjs T_pre (h + 1)).length →
      (khGetObjs T_pre h).getD p0 ([], 0) = (khGetObjs T_pre (h + 1)).getD q0 ([], 0) →
      phiQ ≠ 0 →
      (∀ m : ℕ, tangleDiffEntry T_pre h p0 q0 m = phiQ * cobIdQ m) →
      (khGetObjs T_post h).length + 1 = (khGetObjs T_pre h).length →
      (∀ i < (khGetObjs T_post h).length,
        (khGetObjs T_post h).getD i ([], 0) = (khGetObjs T_pre h).getD (embIdx p0 i) ([], 0)) →
      (khGetObjs T_post (h + 1)).length + 1 = (khGetObjs T_pre (h + 1)).length →
      (∀ j < (khGetObjs T_post (h + 1)).length,
        (khGetObjs T_post (h + 1)).getD j ([], 0) = (khGetObjs T_pre (h + 1)).getD (embIdx q0 j) ([], 0)) →
      (∀ a : ℤ, a ≠ h → a ≠ h + 1 → khGetObjs T_post a = khGetObjs T_pre a) →
      (∀ c < (khGetObjs T_post (h - 1)).length, ∀ i < (khGetObjs T_post h).length,
        tangleDiffEntry T_post (h - 1) c i = tangleDiffEntry T_pre (h - 1) c (embIdx p0 i)) →
      (∀ i < (khGetObjs T_post h).length, ∀ j < (khGetObjs T_post (h + 1)).length, ∀ m : ℕ,
        tangleDiffEntry T_post h i j m =
          tangleDiffEntry T_pre h (embIdx p0 i) (embIdx q0 j) m -
            phiQ⁻¹ * cobCompQ
              ((khGetObjs T_pre h).getD (embIdx p0 i) ([], 0)).1
              ((khGetObjs T_pre h).getD p0 ([], 0)).1
              ((khGetObjs T_pre (h + 1)).getD (embIdx q0 j) ([], 0)).1
              (tangleDiffEntry T_pre h (embIdx p0 i) q0)
              (tangleDiffEntry T_pre h p0 (embIdx q0 j)) m) →
      (∀ j < (khGetObjs T_post (h + 1)).length, ∀ w < (khGetObjs T_post (h + 2)).length,
        tangleDiffEntry T_post (h + 1) j w = tangleDiffEntry T_pre (h + 1) (embIdx q0 j) w) →
      (∀ k : ℤ, k ≠ h - 1 → k ≠ h → k ≠ h + 1 → ∀ a b : ℕ,
        tangleDiffEntry T_post k a b = tangleDiffEntry T_pre k a b) →
      TangleHomotopyEquiv B col T_post T_pre :=
by
  intro hCob B col T_post T_pre h p0 q0 phiQ
    hValid_pre hPre_post hp0 hq0 hObjPiv hPhiNe hPivEntry
    hLenH hObjsH hLenH1 hObjsH1 hObjsOth
    hDiffHm1 hDiffH hDiffHp1 hDiffOth

  let mOf (T : KhTangleComplex) (k : ℤ) (i : ℕ) : KhMatching :=
    ((khGetObjs T k).getD i ([], 0)).1
  let qOf (T : KhTangleComplex) (k : ℤ) (i : ℕ) : ℤ :=
    ((khGetObjs T k).getD i ([], 0)).2

  have hBip : IsBipartiteFrontier B col := hValid_pre.2.1
  have hC := hCob.2.2.1 B col hBip
  have hIdDeg : ∀ (M : KhMatching) (q : ℤ), IsBipartiteMatching B col M →
      IsDegZeroCob B M M q q cobIdQ := hC.2.2.1
  have hIdComp : ∀ (M0 M1 : KhMatching) (f : ℕ → ℚ),
      IsBipartiteMatching B col M0 → IsBipartiteMatching B col M1 →
      (∀ m, f m ≠ 0 → m < (1 <<< (khCyclesOfMatchings M0 M1).length)) →
      cobCompQ M0 M0 M1 cobIdQ f = f ∧ cobCompQ M0 M1 M1 f cobIdQ = f := hC.2.2.2.1
  have hCompAssoc : ∀ (M0 M1 M2 M3 : KhMatching) (f g w : ℕ → ℚ),
      IsBipartiteMatching B col M0 → IsBipartiteMatching B col M1 →
      IsBipartiteMatching B col M2 → IsBipartiteMatching B col M3 →
      cobCompQ M0 M2 M3 (cobCompQ M0 M1 M2 f g) w =
        cobCompQ M0 M1 M3 f (cobCompQ M1 M2 M3 g w) := hC.2.2.2.2.2.2.1

  have hM_piv : mOf T_pre h p0 = mOf T_pre (h + 1) q0 := congrArg Prod.fst hObjPiv
  have hQ_piv : qOf T_pre h p0 = qOf T_pre (h + 1) q0 := congrArg Prod.snd hObjPiv
  have hPivFn : tangleDiffEntry T_pre h p0 q0 = fun m => phiQ * cobIdQ m := funext hPivEntry

  have hDiffH' : ∀ i < (khGetObjs T_post h).length, ∀ j < (khGetObjs T_post (h + 1)).length, ∀ m : ℕ,
      tangleDiffEntry T_post h i j m =
        tangleDiffEntry T_pre h (embIdx p0 i) (embIdx q0 j) m -
          phiQ⁻¹ * cobCompQ
            (mOf T_pre h (embIdx p0 i))
            (mOf T_pre h p0)
            (mOf T_pre (h + 1) (embIdx q0 j))
            (tangleDiffEntry T_pre h (embIdx p0 i) q0)
            (tangleDiffEntry T_pre h p0 (embIdx q0 j)) m := hDiffH

  have h_hm1_p1 : h - 1 + 1 = h := by omega
  have h_hm1_p2 : h - 1 + 2 = h + 1 := by omega
  have h_hm2_p1 : h - 2 + 1 = h - 1 := by omega
  have h_hm2_p2 : h - 2 + 2 = h := by omega
  have h_hp1_m1 : h + 1 - 1 = h := by omega
  have h_hp1_p1 : h + 1 + 1 = h + 2 := by omega
  have h_hp1_p2 : h + 1 + 2 = h + 3 := by omega

  
  have h_list_sum_range : ∀ (N : ℕ) (φ : ℕ → ℚ),
      ((List.range N).map φ).sum = ∑ k ∈ Finset.range N, φ k := by
    intro N φ
    induction N with
    | zero => simp
    | succ N ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
        simp

  have h_sum_single : ∀ (N a : ℕ) (φ : ℕ → ℚ),
      a < N → (∀ b < N, b ≠ a → φ b = 0) →
      ∑ b ∈ Finset.range N, φ b = φ a := by
    intro N a φ ha hzero
    apply Finset.sum_eq_single a
    · intro b hb hne
      exact hzero b (Finset.mem_range.mp hb) hne
    · intro hnot
      exact absurd (Finset.mem_range.mpr ha) hnot

  have h_sum_zero : ∀ (N : ℕ) (φ : ℕ → ℚ),
      (∀ b < N, φ b = 0) → ∑ b ∈ Finset.range N, φ b = 0 := by
    intro N φ hzero
    exact Finset.sum_eq_zero (fun b hb => hzero b (Finset.mem_range.mp hb))

  let wt (M0 : KhMatching) (m01 : ℕ) (M1 : KhMatching) (m12 : ℕ) (M2 : KhMatching) (m02 : ℕ) : ℚ :=
    (((khComposeBasis M0 m01 M1 m12 M2).filter (fun p => Nat.beq p.1 m02)).map
      (fun p => (p.2 : ℚ))).sum

  have h_cobCompQ_eq : ∀ (M0 M1 M2 : KhMatching) (f g : ℕ → ℚ) (m02 : ℕ),
      cobCompQ M0 M1 M2 f g m02 =
        ∑ m01 ∈ Finset.range (1 <<< (khCyclesOfMatchings M0 M1).length),
          ∑ m12 ∈ Finset.range (1 <<< (khCyclesOfMatchings M1 M2).length),
            f m01 * g m12 * wt M0 m01 M1 m12 M2 m02 := by
    intro M0 M1 M2 f g m02
    unfold cobCompQ
    rw [h_list_sum_range]
    refine Finset.sum_congr rfl (fun m01 _ => ?_)
    rw [h_list_sum_range]

  have h_comp_zero_left : ∀ (M0 M1 M2 : KhMatching) (g : ℕ → ℚ) (m : ℕ),
      cobCompQ M0 M1 M2 (fun _ => 0) g m = 0 := by
    intro M0 M1 M2 g m
    simp only [h_cobCompQ_eq, zero_mul, Finset.sum_const_zero]

  have h_comp_zero_right : ∀ (M0 M1 M2 : KhMatching) (f : ℕ → ℚ) (m : ℕ),
      cobCompQ M0 M1 M2 f (fun _ => 0) m = 0 := by
    intro M0 M1 M2 f m
    simp only [h_cobCompQ_eq, mul_zero, zero_mul, Finset.sum_const_zero]

  have h_comp_add_left : ∀ (M0 M1 M2 : KhMatching) (f₁ f₂ g : ℕ → ℚ) (m : ℕ),
      cobCompQ M0 M1 M2 (fun x => f₁ x + f₂ x) g m =
        cobCompQ M0 M1 M2 f₁ g m + cobCompQ M0 M1 M2 f₂ g m := by
    intro M0 M1 M2 f₁ f₂ g m
    rw [h_cobCompQ_eq, h_cobCompQ_eq, h_cobCompQ_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun m01 _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun m12 _ => ?_)
    ring

  have h_comp_add_right : ∀ (M0 M1 M2 : KhMatching) (f g₁ g₂ : ℕ → ℚ) (m : ℕ),
      cobCompQ M0 M1 M2 f (fun x => g₁ x + g₂ x) m =
        cobCompQ M0 M1 M2 f g₁ m + cobCompQ M0 M1 M2 f g₂ m := by
    intro M0 M1 M2 f g₁ g₂ m
    rw [h_cobCompQ_eq, h_cobCompQ_eq, h_cobCompQ_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun m01 _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun m12 _ => ?_)
    ring

  have h_comp_sub_left : ∀ (M0 M1 M2 : KhMatching) (f₁ f₂ g : ℕ → ℚ) (m : ℕ),
      cobCompQ M0 M1 M2 (fun x => f₁ x - f₂ x) g m =
        cobCompQ M0 M1 M2 f₁ g m - cobCompQ M0 M1 M2 f₂ g m := by
    intro M0 M1 M2 f₁ f₂ g m
    rw [h_cobCompQ_eq, h_cobCompQ_eq, h_cobCompQ_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun m01 _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun m12 _ => ?_)
    ring

  have h_comp_sub_right : ∀ (M0 M1 M2 : KhMatching) (f g₁ g₂ : ℕ → ℚ) (m : ℕ),
      cobCompQ M0 M1 M2 f (fun x => g₁ x - g₂ x) m =
        cobCompQ M0 M1 M2 f g₁ m - cobCompQ M0 M1 M2 f g₂ m := by
    intro M0 M1 M2 f g₁ g₂ m
    rw [h_cobCompQ_eq, h_cobCompQ_eq, h_cobCompQ_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun m01 _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun m12 _ => ?_)
    ring

  have h_comp_smul_left : ∀ (M0 M1 M2 : KhMatching) (c : ℚ) (f g : ℕ → ℚ) (m : ℕ),
      cobCompQ M0 M1 M2 (fun x => c * f x) g m = c * cobCompQ M0 M1 M2 f g m := by
    intro M0 M1 M2 c f g m
    rw [h_cobCompQ_eq, h_cobCompQ_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m01 _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m12 _ => ?_)
    ring

  have h_comp_smul_right : ∀ (M0 M1 M2 : KhMatching) (c : ℚ) (f g : ℕ → ℚ) (m : ℕ),
      cobCompQ M0 M1 M2 f (fun x => c * g x) m = c * cobCompQ M0 M1 M2 f g m := by
    intro M0 M1 M2 c f g m
    rw [h_cobCompQ_eq, h_cobCompQ_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m01 _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m12 _ => ?_)
    ring

  have h_comp_sum_left : ∀ (M0 M1 M2 : KhMatching) (s : Finset ℕ) (Φ : ℕ → ℕ → ℚ) (g : ℕ → ℚ) (m : ℕ),
      cobCompQ M0 M1 M2 (fun x => ∑ a ∈ s, Φ a x) g m =
        ∑ a ∈ s, cobCompQ M0 M1 M2 (Φ a) g m := by
    intro M0 M1 M2 s Φ g m
    induction s using Finset.induction_on with
    | empty =>
        have hfn : (fun x => ∑ a ∈ (∅ : Finset ℕ), Φ a x) = (fun _ => (0 : ℚ)) :=
          funext (fun _ => Finset.sum_empty)
        rw [hfn, Finset.sum_empty]
        exact h_comp_zero_left M0 M1 M2 g m
    | @insert a s ha ih =>
        have hfn : (fun x => ∑ b ∈ insert a s, Φ b x) = (fun x => Φ a x + ∑ b ∈ s, Φ b x) :=
          funext (fun _ => Finset.sum_insert ha)
        rw [hfn, h_comp_add_left, ih, Finset.sum_insert ha]

  have h_comp_sum_right : ∀ (M0 M1 M2 : KhMatching) (f : ℕ → ℚ) (s : Finset ℕ) (Ψ : ℕ → ℕ → ℚ) (m : ℕ),
      cobCompQ M0 M1 M2 f (fun x => ∑ b ∈ s, Ψ b x) m =
        ∑ b ∈ s, cobCompQ M0 M1 M2 f (Ψ b) m := by
    intro M0 M1 M2 f s Ψ m
    induction s using Finset.induction_on with
    | empty =>
        have hfn : (fun x => ∑ b ∈ (∅ : Finset ℕ), Ψ b x) = (fun _ => (0 : ℚ)) :=
          funext (fun _ => Finset.sum_empty)
        rw [hfn, Finset.sum_empty]
        exact h_comp_zero_right M0 M1 M2 f m
    | @insert b s hb ih =>
        have hfn : (fun x => ∑ c ∈ insert b s, Ψ c x) = (fun x => Ψ b x + ∑ c ∈ s, Ψ c x) :=
          funext (fun _ => Finset.sum_insert hb)
        rw [hfn, h_comp_add_right, ih, Finset.sum_insert hb]

  
  have hPre_pre : ValidTanglePreComplex B col T_pre :=
    ⟨hValid_pre.1, hValid_pre.2.1, hValid_pre.2.2.1, hValid_pre.2.2.2.1,
     hValid_pre.2.2.2.2.1, fun k => ⟨(hValid_pre.2.2.2.2.2 k).1, (hValid_pre.2.2.2.2.2 k).2.1⟩⟩

  have h_deg_zero : ∀ (M0 M1 : KhMatching) (q0' q1' : ℤ),
      IsDegZeroCob B M0 M1 q0' q1' (fun _ => 0) := by
    intro M0 M1 q0' q1' m hm
    exact absurd rfl hm

  have h_deg_smul : ∀ (M0 M1 : KhMatching) (q0' q1' : ℤ) (c : ℚ) (f : ℕ → ℚ),
      IsDegZeroCob B M0 M1 q0' q1' f →
      IsDegZeroCob B M0 M1 q0' q1' (fun m => c * f m) := by
    intro M0 M1 q0' q1' c f hf m hm
    have hfm : f m ≠ 0 := by
      intro h0
      apply hm
      dsimp only
      rw [h0, mul_zero]
    exact hf m hfm

  have h_obj_bip : ∀ (T : KhTangleComplex), ValidTanglePreComplex B col T →
      ∀ (k : ℤ) (i : ℕ), i < (khGetObjs T k).length → IsBipartiteMatching B col (mOf T k i) := by
    intro T hPre k i hi
    have hget : (khGetObjs T k).getD i ([], 0) = (khGetObjs T k)[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    dsimp only [mOf]
    rw [hget]
    exact hPre.2.2.2.2.1 k (khGetObjs T k)[i] (List.getElem_mem hi)

  have h_diff_deg : ∀ (T : KhTangleComplex), ValidTanglePreComplex B col T →
      ∀ (k : ℤ) (s t : ℕ),
        IsDegZeroCob B (mOf T k s) (mOf T (k + 1) t) (qOf T k s) (qOf T (k + 1) t)
          (tangleDiffEntry T k s t) := by
    intro T hPre k s t
    unfold tangleDiffEntry
    cases hfind : (khGetDiff T k).find? (fun e => Nat.beq e.1.1 s && Nat.beq e.1.2 t) with
    | none =>
        exact h_deg_zero _ _ _ _
    | some e =>
        rcases e with ⟨⟨es, et⟩, lc⟩
        have hmem := List.mem_of_find?_eq_some hfind
        have hpred := List.find?_some hfind
        dsimp only at hpred
        have hand := (Bool.and_eq_true _ _).mp hpred
        have hes : es = s := Nat.eq_of_beq_eq_true hand.1
        have het : et = t := Nat.eq_of_beq_eq_true hand.2
        rw [← hes, ← het]
        exact ((hPre.2.2.2.2.2 k).2 ((es, et), lc) hmem).2.2.2.2.2

  have h_diff_deg_hm1 : ∀ (T : KhTangleComplex), ValidTanglePreComplex B col T →
      ∀ (s t : ℕ),
        IsDegZeroCob B (mOf T (h - 1) s) (mOf T h t) (qOf T (h - 1) s) (qOf T h t)
          (tangleDiffEntry T (h - 1) s t) := by
    intro T hPre s t
    have hd := h_diff_deg T hPre (h - 1) s t
    rwa [h_hm1_p1] at hd

  have h_diff_deg_hp1 : ∀ (T : KhTangleComplex), ValidTanglePreComplex B col T →
      ∀ (s t : ℕ),
        IsDegZeroCob B (mOf T (h + 1) s) (mOf T (h + 2) t) (qOf T (h + 1) s) (qOf T (h + 2) t)
          (tangleDiffEntry T (h + 1) s t) := by
    intro T hPre s t
    have hd := h_diff_deg T hPre (h + 1) s t
    rwa [h_hp1_p1] at hd

  have h_id_left : ∀ (M0 M1 : KhMatching) (q0' q1' : ℤ) (f : ℕ → ℚ),
      IsBipartiteMatching B col M0 → IsBipartiteMatching B col M1 →
      IsDegZeroCob B M0 M1 q0' q1' f →
      cobCompQ M0 M0 M1 cobIdQ f = f := by
    intro M0 M1 q0' q1' f hM0 hM1 hf
    exact (hIdComp M0 M1 f hM0 hM1 (fun m hm => (hf m hm).1)).1

  have h_id_right : ∀ (M0 M1 : KhMatching) (q0' q1' : ℤ) (f : ℕ → ℚ),
      IsBipartiteMatching B col M0 → IsBipartiteMatching B col M1 →
      IsDegZeroCob B M0 M1 q0' q1' f →
      cobCompQ M0 M1 M1 f cobIdQ = f := by
    intro M0 M1 q0' q1' f hM0 hM1 hf
    exact (hIdComp M0 M1 f hM0 hM1 (fun m hm => (hf m hm).1)).2

  have hIdSelf : ∀ (M : KhMatching) (q : ℤ) (m : ℕ),
      IsBipartiteMatching B col M → cobCompQ M M M cobIdQ cobIdQ m = cobIdQ m :=
    fun M q m hM => congrFun (h_id_left M M q q cobIdQ hM hM (hIdDeg M q hM)) m

  
  have h_emb_lt : ∀ {m' N p i : ℕ}, m' + 1 = N → i < m' → embIdx p i < N := by
    intro m' N p i hN hi
    unfold embIdx
    split_ifs <;> omega

  have h_emb_ne : ∀ (p i : ℕ), embIdx p i ≠ p := by
    intro p i
    unfold embIdx
    split_ifs <;> omega

  have h_emb_inj : ∀ {p i₁ i₂ : ℕ}, embIdx p i₁ = embIdx p i₂ ↔ i₁ = i₂ := by
    intro p i₁ i₂
    unfold embIdx
    split_ifs <;> omega

  have h_idx_cases : ∀ {m' p u : ℕ},
      p < m' + 1 → u < m' + 1 → u = p ∨ ∃ i < m', u = embIdx p i := by
    intro m' p u hp hu
    by_cases hup : u = p
    · exact Or.inl hup
    · refine Or.inr ⟨if u < p then u else u - 1, ?_, ?_⟩
      · split_ifs <;> omega
      · unfold embIdx
        split_ifs <;> omega

  have h_sum_split_emb : ∀ (m' p : ℕ) (φ : ℕ → ℚ),
      p < m' + 1 →
      ∑ u ∈ Finset.range (m' + 1), φ u = φ p + ∑ i ∈ Finset.range m', φ (embIdx p i) := by
    intro m'
    induction m' with
    | zero =>
        intro p φ hp
        have hp_zero : p = 0 := by omega
        subst hp_zero
        rw [Finset.sum_range_one, Finset.sum_range_zero, add_zero]
    | succ k ih =>
        intro p φ hp
        rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hp_lt | rfl
        · rw [Finset.sum_range_succ φ (k + 1), ih p φ hp_lt,
              Finset.sum_range_succ (fun i => φ (embIdx p i)) k]
          have h_emb_k : embIdx p k = k + 1 := by
            unfold embIdx
            split_ifs <;> omega
          rw [h_emb_k]
          ring
        · rw [Finset.sum_range_succ φ (k + 1)]
          have h_congr : ∑ i ∈ Finset.range (k + 1), φ (embIdx (k + 1) i) =
              ∑ u ∈ Finset.range (k + 1), φ u := by
            refine Finset.sum_congr rfl (fun i hi => ?_)
            have hi_lt : i < k + 1 := Finset.mem_range.mp hi
            have h_emb_i : embIdx (k + 1) i = i := by
              unfold embIdx
              split_ifs <;> omega
            rw [h_emb_i]
          rw [h_congr]
          ring

  have hM_H : ∀ i < (khGetObjs T_post h).length, mOf T_post h i = mOf T_pre h (embIdx p0 i) :=
    fun i hi => congrArg Prod.fst (hObjsH i hi)
  have hQ_H : ∀ i < (khGetObjs T_post h).length, qOf T_post h i = qOf T_pre h (embIdx p0 i) :=
    fun i hi => congrArg Prod.snd (hObjsH i hi)
  have hM_H1 : ∀ j < (khGetObjs T_post (h + 1)).length,
      mOf T_post (h + 1) j = mOf T_pre (h + 1) (embIdx q0 j) :=
    fun j hj => congrArg Prod.fst (hObjsH1 j hj)
  have hQ_H1 : ∀ j < (khGetObjs T_post (h + 1)).length,
      qOf T_post (h + 1) j = qOf T_pre (h + 1) (embIdx q0 j) :=
    fun j hj => congrArg Prod.snd (hObjsH1 j hj)
  have hLenOth : ∀ a : ℤ, a ≠ h → a ≠ h + 1 →
      (khGetObjs T_post a).length = (khGetObjs T_pre a).length :=
    fun a ha1 ha2 => congrArg List.length (hObjsOth a ha1 ha2)
  have hM_Oth : ∀ a : ℤ, a ≠ h → a ≠ h + 1 → ∀ u : ℕ, mOf T_post a u = mOf T_pre a u := by
    intro a ha1 ha2 u
    dsimp only [mOf]
    rw [hObjsOth a ha1 ha2]
  have hQ_Oth : ∀ a : ℤ, a ≠ h → a ≠ h + 1 → ∀ u : ℕ, qOf T_post a u = qOf T_pre a u := by
    intro a ha1 ha2 u
    dsimp only [qOf]
    rw [hObjsOth a ha1 ha2]

  
  let nS := (khGetObjs T_post h).length
  let nT := (khGetObjs T_post (h + 1)).length
  have hp0' : p0 < nS + 1 := by omega
  have hq0' : q0 < nT + 1 := by omega

  have h_solve_lin : ∀ (x S : ℚ), phiQ * x + S = 0 → x = -phiQ⁻¹ * S := by
    intro x S hlin
    calc x = phiQ⁻¹ * (phiQ * x + S) - phiQ⁻¹ * S := by
           rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hPhiNe, one_mul, add_sub_cancel_right]
      _ = phiQ⁻¹ * 0 - phiQ⁻¹ * S := by rw [hlin]
      _ = -phiQ⁻¹ * S := by ring

  have h_d2_hm1 : ∀ c < (khGetObjs T_pre (h - 1)).length,
      ∀ v < (khGetObjs T_pre (h + 1)).length, ∀ m : ℕ,
        ∑ u ∈ Finset.range (khGetObjs T_pre h).length,
          cobCompQ (mOf T_pre (h - 1) c) (mOf T_pre h u) (mOf T_pre (h + 1) v)
            (tangleDiffEntry T_pre (h - 1) c u) (tangleDiffEntry T_pre h u v) m = 0 := by
    intro c hc v hv m
    have hv' : v < (khGetObjs T_pre (h - 1 + 2)).length := by rwa [h_hm1_p2]
    have hraw := (hValid_pre.2.2.2.2.2 (h - 1)).2.2 c hc v hv' m
    rw [h_list_sum_range] at hraw
    change ∑ u ∈ Finset.range (khGetObjs T_pre (h - 1 + 1)).length,
      cobCompQ (mOf T_pre (h - 1) c) (mOf T_pre (h - 1 + 1) u) (mOf T_pre (h - 1 + 2) v)
        (tangleDiffEntry T_pre (h - 1) c u) (tangleDiffEntry T_pre (h - 1 + 1) u v) m = 0 at hraw
    rw [h_hm1_p1, h_hm1_p2] at hraw
    exact hraw

  have h_d2_h : ∀ u < (khGetObjs T_pre h).length,
      ∀ w < (khGetObjs T_pre (h + 2)).length, ∀ m : ℕ,
        ∑ v ∈ Finset.range (khGetObjs T_pre (h + 1)).length,
          cobCompQ (mOf T_pre h u) (mOf T_pre (h + 1) v) (mOf T_pre (h + 2) w)
            (tangleDiffEntry T_pre h u v) (tangleDiffEntry T_pre (h + 1) v w) m = 0 := by
    intro u hu w hw m
    have hraw := (hValid_pre.2.2.2.2.2 h).2.2 u hu w hw m
    rw [h_list_sum_range] at hraw
    exact hraw

  have hEq1 : ∀ c < (khGetObjs T_pre (h - 1)).length, ∀ m : ℕ,
      tangleDiffEntry T_pre (h - 1) c p0 m =
        -phiQ⁻¹ * ∑ i ∈ Finset.range nS,
          cobCompQ (mOf T_pre (h - 1) c) (mOf T_pre h (embIdx p0 i)) (mOf T_pre (h + 1) q0)
            (tangleDiffEntry T_pre (h - 1) c (embIdx p0 i))
            (tangleDiffEntry T_pre h (embIdx p0 i) q0) m := by
    intro c hc m
    have h0 := h_d2_hm1 c hc q0 hq0 m
    rw [← hLenH, h_sum_split_emb nS p0 _ hp0'] at h0
    have hpiv :
        cobCompQ (mOf T_pre (h - 1) c) (mOf T_pre h p0) (mOf T_pre (h + 1) q0)
          (tangleDiffEntry T_pre (h - 1) c p0) (tangleDiffEntry T_pre h p0 q0) m =
        phiQ * tangleDiffEntry T_pre (h - 1) c p0 m := by
      rw [hPivFn, h_comp_smul_right, ← hM_piv]
      have hid := congrFun (h_id_right (mOf T_pre (h - 1) c) (mOf T_pre h p0)
        (qOf T_pre (h - 1) c) (qOf T_pre h p0) (tangleDiffEntry T_pre (h - 1) c p0)
        (h_obj_bip T_pre hPre_pre (h - 1) c hc)
        (h_obj_bip T_pre hPre_pre h p0 hp0)
        (h_diff_deg_hm1 T_pre hPre_pre c p0)) m
      rw [hid]
    rw [hpiv] at h0
    exact h_solve_lin _ _ h0

  have hEq2 : ∀ c < (khGetObjs T_pre (h - 1)).length, ∀ j < nT, ∀ m : ℕ,
      cobCompQ (mOf T_pre (h - 1) c) (mOf T_pre h p0) (mOf T_pre (h + 1) (embIdx q0 j))
        (tangleDiffEntry T_pre (h - 1) c p0) (tangleDiffEntry T_pre h p0 (embIdx q0 j)) m +
      ∑ i ∈ Finset.range nS,
        cobCompQ (mOf T_pre (h - 1) c) (mOf T_pre h (embIdx p0 i)) (mOf T_pre (h + 1) (embIdx q0 j))
          (tangleDiffEntry T_pre (h - 1) c (embIdx p0 i))
          (tangleDiffEntry T_pre h (embIdx p0 i) (embIdx q0 j)) m = 0 := by
    intro c hc j hj m
    have h0 := h_d2_hm1 c hc (embIdx q0 j) (h_emb_lt hLenH1 hj) m
    rw [← hLenH, h_sum_split_emb nS p0 _ hp0'] at h0
    exact h0

  have hEq3 : ∀ w < (khGetObjs T_pre (h + 2)).length, ∀ m : ℕ,
      tangleDiffEntry T_pre (h + 1) q0 w m =
        -phiQ⁻¹ * ∑ j ∈ Finset.range nT,
          cobCompQ (mOf T_pre h p0) (mOf T_pre (h + 1) (embIdx q0 j)) (mOf T_pre (h + 2) w)
            (tangleDiffEntry T_pre h p0 (embIdx q0 j))
            (tangleDiffEntry T_pre (h + 1) (embIdx q0 j) w) m := by
    intro w hw m
    have h0 := h_d2_h p0 hp0 w hw m
    rw [← hLenH1, h_sum_split_emb nT q0 _ hq0'] at h0
    have hpiv :
        cobCompQ (mOf T_pre h p0) (mOf T_pre (h + 1) q0) (mOf T_pre (h + 2) w)
          (tangleDiffEntry T_pre h p0 q0) (tangleDiffEntry T_pre (h + 1) q0 w) m =
        phiQ * tangleDiffEntry T_pre (h + 1) q0 w m := by
      rw [hPivFn, h_comp_smul_left, hM_piv]
      have hid := congrFun (h_id_left (mOf T_pre (h + 1) q0) (mOf T_pre (h + 2) w)
        (qOf T_pre (h + 1) q0) (qOf T_pre (h + 2) w) (tangleDiffEntry T_pre (h + 1) q0 w)
        (h_obj_bip T_pre hPre_pre (h + 1) q0 hq0)
        (h_obj_bip T_pre hPre_pre (h + 2) w hw)
        (h_diff_deg_hp1 T_pre hPre_pre q0 w)) m
      rw [hid]
    rw [hpiv] at h0
    exact h_solve_lin _ _ h0

  have hEq4 : ∀ i < nS, ∀ w < (khGetObjs T_pre (h + 2)).length, ∀ m : ℕ,
      cobCompQ (mOf T_pre h (embIdx p0 i)) (mOf T_pre (h + 1) q0) (mOf T_pre (h + 2) w)
        (tangleDiffEntry T_pre h (embIdx p0 i) q0) (tangleDiffEntry T_pre (h + 1) q0 w) m +
      ∑ j ∈ Finset.range nT,
        cobCompQ (mOf T_pre h (embIdx p0 i)) (mOf T_pre (h + 1) (embIdx q0 j)) (mOf T_pre (h + 2) w)
          (tangleDiffEntry T_pre h (embIdx p0 i) (embIdx q0 j))
          (tangleDiffEntry T_pre (h + 1) (embIdx q0 j) w) m = 0 := by
    intro i hi w hw m
    have h0 := h_d2_h (embIdx p0 i) (h_emb_lt hLenH hi) w hw m
    rw [← hLenH1, h_sum_split_emb nT q0 _ hq0'] at h0
    exact h0

  
  have h_d1_sq : ∀ (a : ℤ), ∀ x < (khGetObjs T_post a).length,
      ∀ z < (khGetObjs T_post (a + 2)).length, ∀ m : ℕ,
        ((List.range (khGetObjs T_post (a + 1)).length).map (fun y =>
          cobCompQ (mOf T_post a x) (mOf T_post (a + 1) y) (mOf T_post (a + 2) z)
            (tangleDiffEntry T_post a x y) (tangleDiffEntry T_post (a + 1) y z) m)).sum = 0 := by
    intro a x hx z hz m
    rw [h_list_sum_range]
    by_cases ha_m2 : a = h - 2
    · subst ha_m2
      rw [h_hm2_p2] at hz
      have hx_pre : x < (khGetObjs T_pre (h - 2)).length := by
        rwa [← hLenOth (h - 2) (by omega) (by omega)]
      have hz_pre : embIdx p0 z < (khGetObjs T_pre (h - 2 + 2)).length := by
        rw [h_hm2_p2]
        exact h_emb_lt hLenH hz
      have hraw := (hValid_pre.2.2.2.2.2 (h - 2)).2.2 x hx_pre (embIdx p0 z) hz_pre m
      rw [h_list_sum_range] at hraw
      change ∑ y ∈ Finset.range (khGetObjs T_pre (h - 2 + 1)).length,
        cobCompQ (mOf T_pre (h - 2) x) (mOf T_pre (h - 2 + 1) y) (mOf T_pre (h - 2 + 2) (embIdx p0 z))
          (tangleDiffEntry T_pre (h - 2) x y)
          (tangleDiffEntry T_pre (h - 2 + 1) y (embIdx p0 z)) m = 0 at hraw
      rw [h_hm2_p1, h_hm2_p2] at hraw ⊢
      rw [hLenOth (h - 1) (by omega) (by omega)]
      rw [← hraw]
      refine Finset.sum_congr rfl (fun c hc => ?_)
      have hc_pre : c < (khGetObjs T_pre (h - 1)).length := Finset.mem_range.mp hc
      have hc_post : c < (khGetObjs T_post (h - 1)).length := by
        rwa [hLenOth (h - 1) (by omega) (by omega)]
      rw [hM_Oth (h - 2) (by omega) (by omega) x,
          hM_Oth (h - 1) (by omega) (by omega) c,
          hM_H z hz,
          hDiffOth (h - 2) (by omega) (by omega) (by omega) x c,
          hDiffHm1 c hc_post z hz]
    · by_cases ha_m1 : a = h - 1
      · subst ha_m1
        rw [h_hm1_p2] at hz
        rw [h_hm1_p1, h_hm1_p2]
        have hx_pre : x < (khGetObjs T_pre (h - 1)).length := by
          rwa [← hLenOth (h - 1) (by omega) (by omega)]
        have hz_pre : embIdx q0 z < (khGetObjs T_pre (h + 1)).length := h_emb_lt hLenH1 hz
        have h_rw :
            ∑ y ∈ Finset.range nS,
              cobCompQ (mOf T_post (h - 1) x) (mOf T_post h y) (mOf T_post (h + 1) z)
                (tangleDiffEntry T_post (h - 1) x y) (tangleDiffEntry T_post h y z) m =
            (∑ i ∈ Finset.range nS,
              cobCompQ (mOf T_pre (h - 1) x) (mOf T_pre h (embIdx p0 i)) (mOf T_pre (h + 1) (embIdx q0 z))
                (tangleDiffEntry T_pre (h - 1) x (embIdx p0 i))
                (tangleDiffEntry T_pre h (embIdx p0 i) (embIdx q0 z)) m) -
            phiQ⁻¹ * ∑ i ∈ Finset.range nS,
              cobCompQ (mOf T_pre (h - 1) x) (mOf T_pre h p0) (mOf T_pre (h + 1) (embIdx q0 z))
                (cobCompQ (mOf T_pre (h - 1) x) (mOf T_pre h (embIdx p0 i)) (mOf T_pre h p0)
                  (tangleDiffEntry T_pre (h - 1) x (embIdx p0 i))
                  (tangleDiffEntry T_pre h (embIdx p0 i) q0))
                (tangleDiffEntry T_pre h p0 (embIdx q0 z)) m := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun i hi_mem => ?_)
          have hi : i < nS := Finset.mem_range.mp hi_mem
          have hi_pre : embIdx p0 i < (khGetObjs T_pre h).length := h_emb_lt hLenH hi
          rw [hM_Oth (h - 1) (by omega) (by omega) x,
              hM_H i hi,
              hM_H1 z hz,
              hDiffHm1 x hx i hi,
              funext (hDiffH' i hi z hz),
              h_comp_sub_right,
              h_comp_smul_right]
          have hassoc := congrFun (hCompAssoc
            (mOf T_pre (h - 1) x) (mOf T_pre h (embIdx p0 i))
            (mOf T_pre h p0) (mOf T_pre (h + 1) (embIdx q0 z))
            (tangleDiffEntry T_pre (h - 1) x (embIdx p0 i))
            (tangleDiffEntry T_pre h (embIdx p0 i) q0)
            (tangleDiffEntry T_pre h p0 (embIdx q0 z))
            (h_obj_bip T_pre hPre_pre (h - 1) x hx_pre)
            (h_obj_bip T_pre hPre_pre h (embIdx p0 i) hi_pre)
            (h_obj_bip T_pre hPre_pre h p0 hp0)
            (h_obj_bip T_pre hPre_pre (h + 1) (embIdx q0 z) hz_pre)) m
          rw [← hassoc]
        change ∑ y ∈ Finset.range nS, _ = 0
        rw [h_rw]
        have h_sec :
            phiQ⁻¹ * ∑ i ∈ Finset.range nS,
              cobCompQ (mOf T_pre (h - 1) x) (mOf T_pre h p0) (mOf T_pre (h + 1) (embIdx q0 z))
                (cobCompQ (mOf T_pre (h - 1) x) (mOf T_pre h (embIdx p0 i)) (mOf T_pre h p0)
                  (tangleDiffEntry T_pre (h - 1) x (embIdx p0 i))
                  (tangleDiffEntry T_pre h (embIdx p0 i) q0))
                (tangleDiffEntry T_pre h p0 (embIdx q0 z)) m =
            (-1 : ℚ) * cobCompQ (mOf T_pre (h - 1) x) (mOf T_pre h p0) (mOf T_pre (h + 1) (embIdx q0 z))
              (tangleDiffEntry T_pre (h - 1) x p0)
              (tangleDiffEntry T_pre h p0 (embIdx q0 z)) m := by
          rw [← h_comp_sum_left, ← h_comp_smul_left]
          have hfn :
              (fun m' => phiQ⁻¹ * ∑ i ∈ Finset.range nS,
                cobCompQ (mOf T_pre (h - 1) x) (mOf T_pre h (embIdx p0 i)) (mOf T_pre h p0)
                  (tangleDiffEntry T_pre (h - 1) x (embIdx p0 i))
                  (tangleDiffEntry T_pre h (embIdx p0 i) q0) m') =
              (fun m' => (-1 : ℚ) * tangleDiffEntry T_pre (h - 1) x p0 m') := by
            ext m'
            have he1 := hEq1 x hx_pre m'
            rw [← hM_piv] at he1
            rw [he1]
            ring
          rw [hfn, h_comp_smul_left]
        rw [h_sec]
        have he2 := hEq2 x hx_pre z hz m
        calc (∑ i ∈ Finset.range nS,
                cobCompQ (mOf T_pre (h - 1) x) (mOf T_pre h (embIdx p0 i)) (mOf T_pre (h + 1) (embIdx q0 z))
                  (tangleDiffEntry T_pre (h - 1) x (embIdx p0 i))
                  (tangleDiffEntry T_pre h (embIdx p0 i) (embIdx q0 z)) m) -
              (-1 : ℚ) * cobCompQ (mOf T_pre (h - 1) x) (mOf T_pre h p0) (mOf T_pre (h + 1) (embIdx q0 z))
                (tangleDiffEntry T_pre (h - 1) x p0) (tangleDiffEntry T_pre h p0 (embIdx q0 z)) m
            = cobCompQ (mOf T_pre (h - 1) x) (mOf T_pre h p0) (mOf T_pre (h + 1) (embIdx q0 z))
                (tangleDiffEntry T_pre (h - 1) x p0) (tangleDiffEntry T_pre h p0 (embIdx q0 z)) m +
              ∑ i ∈ Finset.range nS,
                cobCompQ (mOf T_pre (h - 1) x) (mOf T_pre h (embIdx p0 i)) (mOf T_pre (h + 1) (embIdx q0 z))
                  (tangleDiffEntry T_pre (h - 1) x (embIdx p0 i))
                  (tangleDiffEntry T_pre h (embIdx p0 i) (embIdx q0 z)) m := by ring
          _ = 0 := he2
      · by_cases ha_0 : a = h
        · subst a
          have hx_pre : embIdx p0 x < (khGetObjs T_pre h).length := h_emb_lt hLenH hx
          have hz_pre : z < (khGetObjs T_pre (h + 2)).length := by
            rwa [← hLenOth (h + 2) (by omega) (by omega)]
          have h_rw :
              ∑ y ∈ Finset.range nT,
                cobCompQ (mOf T_post h x) (mOf T_post (h + 1) y) (mOf T_post (h + 2) z)
                  (tangleDiffEntry T_post h x y) (tangleDiffEntry T_post (h + 1) y z) m =
              (∑ j ∈ Finset.range nT,
                cobCompQ (mOf T_pre h (embIdx p0 x)) (mOf T_pre (h + 1) (embIdx q0 j)) (mOf T_pre (h + 2) z)
                  (tangleDiffEntry T_pre h (embIdx p0 x) (embIdx q0 j))
                  (tangleDiffEntry T_pre (h + 1) (embIdx q0 j) z) m) -
              phiQ⁻¹ * ∑ j ∈ Finset.range nT,
                cobCompQ (mOf T_pre h (embIdx p0 x)) (mOf T_pre h p0) (mOf T_pre (h + 2) z)
                  (tangleDiffEntry T_pre h (embIdx p0 x) q0)
                  (cobCompQ (mOf T_pre h p0) (mOf T_pre (h + 1) (embIdx q0 j)) (mOf T_pre (h + 2) z)
                    (tangleDiffEntry T_pre h p0 (embIdx q0 j))
                    (tangleDiffEntry T_pre (h + 1) (embIdx q0 j) z)) m := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl (fun j hj_mem => ?_)
            have hj : j < nT := Finset.mem_range.mp hj_mem
            have hj_pre : embIdx q0 j < (khGetObjs T_pre (h + 1)).length := h_emb_lt hLenH1 hj
            rw [hM_H x hx,
                hM_H1 j hj,
                hM_Oth (h + 2) (by omega) (by omega) z,
                funext (hDiffH' x hx j hj),
                hDiffHp1 j hj z hz,
                h_comp_sub_left,
                h_comp_smul_left]
            have hassoc := congrFun (hCompAssoc
              (mOf T_pre h (embIdx p0 x)) (mOf T_pre h p0)
              (mOf T_pre (h + 1) (embIdx q0 j)) (mOf T_pre (h + 2) z)
              (tangleDiffEntry T_pre h (embIdx p0 x) q0)
              (tangleDiffEntry T_pre h p0 (embIdx q0 j))
              (tangleDiffEntry T_pre (h + 1) (embIdx q0 j) z)
              (h_obj_bip T_pre hPre_pre h (embIdx p0 x) hx_pre)
              (h_obj_bip T_pre hPre_pre h p0 hp0)
              (h_obj_bip T_pre hPre_pre (h + 1) (embIdx q0 j) hj_pre)
              (h_obj_bip T_pre hPre_pre (h + 2) z hz_pre)) m
            rw [hassoc]
          change ∑ y ∈ Finset.range nT, _ = 0
          rw [h_rw]
          have h_sec :
              phiQ⁻¹ * ∑ j ∈ Finset.range nT,
                cobCompQ (mOf T_pre h (embIdx p0 x)) (mOf T_pre h p0) (mOf T_pre (h + 2) z)
                  (tangleDiffEntry T_pre h (embIdx p0 x) q0)
                  (cobCompQ (mOf T_pre h p0) (mOf T_pre (h + 1) (embIdx q0 j)) (mOf T_pre (h + 2) z)
                    (tangleDiffEntry T_pre h p0 (embIdx q0 j))
                    (tangleDiffEntry T_pre (h + 1) (embIdx q0 j) z)) m =
              (-1 : ℚ) * cobCompQ (mOf T_pre h (embIdx p0 x)) (mOf T_pre (h + 1) q0) (mOf T_pre (h + 2) z)
                (tangleDiffEntry T_pre h (embIdx p0 x) q0)
                (tangleDiffEntry T_pre (h + 1) q0 z) m := by
            rw [← h_comp_sum_right, ← h_comp_smul_right]
            have hfn :
                (fun m' => phiQ⁻¹ * ∑ j ∈ Finset.range nT,
                  cobCompQ (mOf T_pre h p0) (mOf T_pre (h + 1) (embIdx q0 j)) (mOf T_pre (h + 2) z)
                    (tangleDiffEntry T_pre h p0 (embIdx q0 j))
                    (tangleDiffEntry T_pre (h + 1) (embIdx q0 j) z) m') =
                (fun m' => (-1 : ℚ) * tangleDiffEntry T_pre (h + 1) q0 z m') := by
              ext m'
              rw [hEq3 z hz_pre m']
              ring
            rw [hfn, h_comp_smul_right, hM_piv]
          rw [h_sec]
          have he4 := hEq4 x hx z hz_pre m
          calc (∑ j ∈ Finset.range nT,
                  cobCompQ (mOf T_pre h (embIdx p0 x)) (mOf T_pre (h + 1) (embIdx q0 j)) (mOf T_pre (h + 2) z)
                    (tangleDiffEntry T_pre h (embIdx p0 x) (embIdx q0 j))
                    (tangleDiffEntry T_pre (h + 1) (embIdx q0 j) z) m) -
                (-1 : ℚ) * cobCompQ (mOf T_pre h (embIdx p0 x)) (mOf T_pre (h + 1) q0) (mOf T_pre (h + 2) z)
                  (tangleDiffEntry T_pre h (embIdx p0 x) q0) (tangleDiffEntry T_pre (h + 1) q0 z) m
              = cobCompQ (mOf T_pre h (embIdx p0 x)) (mOf T_pre (h + 1) q0) (mOf T_pre (h + 2) z)
                  (tangleDiffEntry T_pre h (embIdx p0 x) q0) (tangleDiffEntry T_pre (h + 1) q0 z) m +
                ∑ j ∈ Finset.range nT,
                  cobCompQ (mOf T_pre h (embIdx p0 x)) (mOf T_pre (h + 1) (embIdx q0 j)) (mOf T_pre (h + 2) z)
                    (tangleDiffEntry T_pre h (embIdx p0 x) (embIdx q0 j))
                    (tangleDiffEntry T_pre (h + 1) (embIdx q0 j) z) m := by ring
            _ = 0 := he4
        · by_cases ha_p1 : a = h + 1
          · subst a
            rw [h_hp1_p2] at hz
            have hx_pre : embIdx q0 x < (khGetObjs T_pre (h + 1)).length := h_emb_lt hLenH1 hx
            have hz_pre : z < (khGetObjs T_pre (h + 1 + 2)).length := by
              rw [h_hp1_p2]
              rwa [← hLenOth (h + 3) (by omega) (by omega)]
            have hraw := (hValid_pre.2.2.2.2.2 (h + 1)).2.2 (embIdx q0 x) hx_pre z hz_pre m
            rw [h_list_sum_range] at hraw
            change ∑ w ∈ Finset.range (khGetObjs T_pre (h + 1 + 1)).length,
              cobCompQ (mOf T_pre (h + 1) (embIdx q0 x)) (mOf T_pre (h + 1 + 1) w)
                (mOf T_pre (h + 1 + 2) z)
                (tangleDiffEntry T_pre (h + 1) (embIdx q0 x) w)
                (tangleDiffEntry T_pre (h + 1 + 1) w z) m = 0 at hraw
            rw [h_hp1_p1, h_hp1_p2] at hraw ⊢
            rw [hLenOth (h + 2) (by omega) (by omega), ← hraw]
            refine Finset.sum_congr rfl (fun w hw => ?_)
            have hw_pre : w < (khGetObjs T_pre (h + 2)).length := Finset.mem_range.mp hw
            have hw_post : w < (khGetObjs T_post (h + 2)).length := by
              rwa [hLenOth (h + 2) (by omega) (by omega)]
            rw [hM_H1 x hx,
                hM_Oth (h + 2) (by omega) (by omega) w,
                hM_Oth (h + 3) (by omega) (by omega) z,
                hDiffHp1 x hx w hw_post,
                hDiffOth (h + 2) (by omega) (by omega) (by omega) w z]
          · have hx_pre : x < (khGetObjs T_pre a).length := by
              rwa [← hLenOth a ha_0 ha_p1]
            have hz_pre : z < (khGetObjs T_pre (a + 2)).length := by
              rwa [← hLenOth (a + 2) (by omega) (by omega)]
            have hraw := (hValid_pre.2.2.2.2.2 a).2.2 x hx_pre z hz_pre m
            rw [h_list_sum_range] at hraw
            rw [hLenOth (a + 1) (by omega) (by omega), ← hraw]
            refine Finset.sum_congr rfl (fun y _ => ?_)
            rw [hM_Oth a ha_0 ha_p1 x,
                hM_Oth (a + 1) (by omega) (by omega) y,
                hM_Oth (a + 2) (by omega) (by omega) z,
                hDiffOth a ha_m1 ha_0 ha_p1 x y,
                hDiffOth (a + 1) (by omega) (by omega) (by omega) y z]

  have hValid_post : ValidTangleComplex B col T_post :=
    ⟨hPre_post.1, hPre_post.2.1, hPre_post.2.2.1, hPre_post.2.2.2.1, hPre_post.2.2.2.2.1,
     fun a => ⟨(hPre_post.2.2.2.2.2 a).1, (hPre_post.2.2.2.2.2 a).2, h_d1_sq a⟩⟩

  
  let F : ℤ → ℕ → ℕ → ℕ → ℚ := fun k i u =>
    if k = h then
      if u = p0 then fun m => -phiQ⁻¹ * tangleDiffEntry T_pre h (embIdx p0 i) q0 m
      else if u = embIdx p0 i then cobIdQ
      else fun _ => 0
    else if k = h + 1 then
      if u = embIdx q0 i then cobIdQ else fun _ => 0
    else
      if i = u then cobIdQ else fun _ => 0

  let G : ℤ → ℕ → ℕ → ℕ → ℚ := fun k u i =>
    if k = h then
      if u = embIdx p0 i then cobIdQ else fun _ => 0
    else if k = h + 1 then
      if u = q0 then fun m => -phiQ⁻¹ * tangleDiffEntry T_pre h p0 (embIdx q0 i) m
      else if u = embIdx q0 i then cobIdQ
      else fun _ => 0
    else
      if u = i then cobIdQ else fun _ => 0

  let H : ℤ → ℕ → ℕ → ℕ → ℚ := fun _ _ _ _ => 0

  let K : ℤ → ℕ → ℕ → ℕ → ℚ := fun k v u =>
    if k = h + 1 ∧ v = q0 ∧ u = p0 then fun m => phiQ⁻¹ * cobIdQ m
    else fun _ => 0

  have hF_h : ∀ i u, F h i u =
      if u = p0 then (fun m => -phiQ⁻¹ * tangleDiffEntry T_pre h (embIdx p0 i) q0 m)
      else if u = embIdx p0 i then cobIdQ
      else (fun _ => 0) := by
    intro i u
    simp only [F, ↓reduceIte]

  have hF_h_piv : ∀ i, F h i p0 =
      fun m => -phiQ⁻¹ * tangleDiffEntry T_pre h (embIdx p0 i) q0 m := by
    intro i
    simp only [hF_h, ↓reduceIte]

  have hF_h_emb_eq : ∀ i, F h i (embIdx p0 i) = cobIdQ := by
    intro i
    simp only [hF_h, h_emb_ne p0 i, ↓reduceIte]

  have hF_h_emb_ne : ∀ i i₀, i ≠ i₀ → F h i (embIdx p0 i₀) = (fun _ => 0) := by
    intro i i₀ hne
    have h1 : embIdx p0 i₀ ≠ p0 := h_emb_ne p0 i₀
    have h2 : embIdx p0 i₀ ≠ embIdx p0 i := fun heq => hne (h_emb_inj.mp heq).symm
    simp only [hF_h, h1, h2, ↓reduceIte]

  have hF_hp1 : ∀ i u, F (h + 1) i u =
      if u = embIdx q0 i then cobIdQ else (fun _ => 0) := by
    intro i u
    have hne : h + 1 ≠ h := by omega
    simp only [F, hne, ↓reduceIte]

  have hF_oth : ∀ k, k ≠ h → k ≠ h + 1 → ∀ i u,
      F k i u = if i = u then cobIdQ else (fun _ => 0) := by
    intro k hk1 hk2 i u
    simp only [F, hk1, hk2, ↓reduceIte]

  have hG_h : ∀ u i, G h u i =
      if u = embIdx p0 i then cobIdQ else (fun _ => 0) := by
    intro u i
    simp only [G, ↓reduceIte]

  have hG_hp1 : ∀ u i, G (h + 1) u i =
      if u = q0 then (fun m => -phiQ⁻¹ * tangleDiffEntry T_pre h p0 (embIdx q0 i) m)
      else if u = embIdx q0 i then cobIdQ
      else (fun _ => 0) := by
    intro u i
    have hne : h + 1 ≠ h := by omega
    simp only [G, hne, ↓reduceIte]

  have hG_hp1_piv : ∀ j, G (h + 1) q0 j =
      fun m => -phiQ⁻¹ * tangleDiffEntry T_pre h p0 (embIdx q0 j) m := by
    intro j
    simp only [hG_hp1, ↓reduceIte]

  have hG_hp1_emb_eq : ∀ j, G (h + 1) (embIdx q0 j) j = cobIdQ := by
    intro j
    simp only [hG_hp1, h_emb_ne q0 j, ↓reduceIte]

  have hG_hp1_emb_ne : ∀ j₀ j, j ≠ j₀ → G (h + 1) (embIdx q0 j₀) j = (fun _ => 0) := by
    intro j₀ j hne
    have h1 : embIdx q0 j₀ ≠ q0 := h_emb_ne q0 j₀
    have h2 : embIdx q0 j₀ ≠ embIdx q0 j := fun heq => hne (h_emb_inj.mp heq).symm
    simp only [hG_hp1, h1, h2, ↓reduceIte]

  have hG_oth : ∀ k, k ≠ h → k ≠ h + 1 → ∀ u i,
      G k u i = if u = i then cobIdQ else (fun _ => 0) := by
    intro k hk1 hk2 u i
    simp only [G, hk1, hk2, ↓reduceIte]

  have hK_hp1 : ∀ v u, K (h + 1) v u =
      if v = q0 ∧ u = p0 then (fun m => phiQ⁻¹ * cobIdQ m) else (fun _ => 0) := by
    intro v u
    simp only [K, true_and]

  have hK_oth : ∀ k, k ≠ h + 1 → ∀ v u, K k v u = (fun _ => 0) := by
    intro k hk v u
    simp only [K, hk, false_and, ↓reduceIte]

  have hF_deg : ∀ (k : ℤ), ∀ i < (khGetObjs T_post k).length, ∀ u < (khGetObjs T_pre k).length,
      IsDegZeroCob B (mOf T_post k i) (mOf T_pre k u) (qOf T_post k i) (qOf T_pre k u) (F k i u) := by
    intro k i hi u hu
    by_cases hk0 : k = h
    · subst k
      by_cases hup : u = p0
      · subst u
        rw [hF_h_piv, hM_H i hi, hQ_H i hi, hM_piv, hQ_piv]
        exact h_deg_smul _ _ _ _ (-phiQ⁻¹) _ (h_diff_deg T_pre hPre_pre h (embIdx p0 i) q0)
      · by_cases hue : u = embIdx p0 i
        · subst u
          rw [hF_h_emb_eq, ← hM_H i hi, ← hQ_H i hi]
          exact hIdDeg _ _ (h_obj_bip T_post hPre_post h i hi)
        · have hf0 : F h i u = (fun _ => 0) := by simp only [hF_h, hup, hue, ↓reduceIte]
          rw [hf0]
          exact h_deg_zero _ _ _ _
    · by_cases hk1 : k = h + 1
      · subst k
        by_cases hue : u = embIdx q0 i
        · subst u
          have hf1 : F (h + 1) i (embIdx q0 i) = cobIdQ := by simp only [hF_hp1, ↓reduceIte]
          rw [hf1, ← hM_H1 i hi, ← hQ_H1 i hi]
          exact hIdDeg _ _ (h_obj_bip T_post hPre_post (h + 1) i hi)
        · have hf0 : F (h + 1) i u = (fun _ => 0) := by simp only [hF_hp1, hue, ↓reduceIte]
          rw [hf0]
          exact h_deg_zero _ _ _ _
      · by_cases hiu : i = u
        · subst u
          have hfo : F k i i = cobIdQ := by simp only [hF_oth k hk0 hk1, ↓reduceIte]
          rw [hfo, ← hM_Oth k hk0 hk1 i, ← hQ_Oth k hk0 hk1 i]
          exact hIdDeg _ _ (h_obj_bip T_post hPre_post k i hi)
        · have hf0 : F k i u = (fun _ => 0) := by simp only [hF_oth k hk0 hk1, hiu, ↓reduceIte]
          rw [hf0]
          exact h_deg_zero _ _ _ _

  have hG_deg : ∀ (k : ℤ), ∀ u < (khGetObjs T_pre k).length, ∀ i < (khGetObjs T_post k).length,
      IsDegZeroCob B (mOf T_pre k u) (mOf T_post k i) (qOf T_pre k u) (qOf T_post k i) (G k u i) := by
    intro k u hu i hi
    by_cases hk0 : k = h
    · subst k
      by_cases hue : u = embIdx p0 i
      · subst u
        have hg1 : G h (embIdx p0 i) i = cobIdQ := by simp only [hG_h, ↓reduceIte]
        rw [hg1, ← hM_H i hi, ← hQ_H i hi]
        exact hIdDeg _ _ (h_obj_bip T_post hPre_post h i hi)
      · have hg0 : G h u i = (fun _ => 0) := by simp only [hG_h, hue, ↓reduceIte]
        rw [hg0]
        exact h_deg_zero _ _ _ _
    · by_cases hk1 : k = h + 1
      · subst k
        by_cases huq : u = q0
        · subst u
          rw [hG_hp1_piv, ← hM_piv, ← hQ_piv, hM_H1 i hi, hQ_H1 i hi]
          exact h_deg_smul _ _ _ _ (-phiQ⁻¹) _ (h_diff_deg T_pre hPre_pre h p0 (embIdx q0 i))
        · by_cases hue : u = embIdx q0 i
          · subst u
            rw [hG_hp1_emb_eq, ← hM_H1 i hi, ← hQ_H1 i hi]
            exact hIdDeg _ _ (h_obj_bip T_post hPre_post (h + 1) i hi)
          · have hg0 : G (h + 1) u i = (fun _ => 0) := by simp only [hG_hp1, huq, hue, ↓reduceIte]
            rw [hg0]
            exact h_deg_zero _ _ _ _
      · by_cases hui : u = i
        · subst i
          have hgo : G k u u = cobIdQ := by simp only [hG_oth k hk0 hk1, ↓reduceIte]
          rw [hgo, ← hM_Oth k hk0 hk1 u, ← hQ_Oth k hk0 hk1 u]
          exact hIdDeg _ _ (h_obj_bip T_post hPre_post k u hi)
        · have hg0 : G k u i = (fun _ => 0) := by simp only [hG_oth k hk0 hk1, hui, ↓reduceIte]
          rw [hg0]
          exact h_deg_zero _ _ _ _

  have hH_deg : ∀ (k : ℤ), ∀ i < (khGetObjs T_post k).length,
      ∀ i' < (khGetObjs T_post (k - 1)).length,
        IsDegZeroCob B (mOf T_post k i) (mOf T_post (k - 1) i')
          (qOf T_post k i) (qOf T_post (k - 1) i') (H k i i') :=
    fun _ _ _ _ _ => h_deg_zero _ _ _ _

  have hK_deg : ∀ (k : ℤ), ∀ v < (khGetObjs T_pre k).length,
      ∀ u < (khGetObjs T_pre (k - 1)).length,
        IsDegZeroCob B (mOf T_pre k v) (mOf T_pre (k - 1) u)
          (qOf T_pre k v) (qOf T_pre (k - 1) u) (K k v u) := by
    intro k v hv u hu
    by_cases hk : k = h + 1 ∧ v = q0 ∧ u = p0
    · rcases hk with ⟨hk_eq, hv_eq, hu_eq⟩
      subst k; subst v; subst u
      rw [h_hp1_m1]
      have hk_val : K (h + 1) q0 p0 = fun m => phiQ⁻¹ * cobIdQ m := by
        simp only [hK_hp1, and_self, ↓reduceIte]
      rw [hk_val, ← hM_piv, ← hQ_piv]
      exact h_deg_smul _ _ _ _ phiQ⁻¹ _ (hIdDeg _ _ (h_obj_bip T_pre hPre_pre h p0 hp0))
    · have hk0 : K k v u = (fun _ => 0) := by simp only [K, hk, ↓reduceIte]
      rw [hk0]
      exact h_deg_zero _ _ _ _

  
  have hF_chain : ∀ (k : ℤ), ∀ i < (khGetObjs T_post k).length,
      ∀ v' < (khGetObjs T_pre (k + 1)).length, ∀ m : ℕ,
        ((List.range (khGetObjs T_pre k).length).map (fun u =>
          cobCompQ (mOf T_post k i) (mOf T_pre k u) (mOf T_pre (k + 1) v')
            (F k i u) (tangleDiffEntry T_pre k u v') m)).sum =
        ((List.range (khGetObjs T_post (k + 1)).length).map (fun i' =>
          cobCompQ (mOf T_post k i) (mOf T_post (k + 1) i') (mOf T_pre (k + 1) v')
            (tangleDiffEntry T_post k i i') (F (k + 1) i' v') m)).sum := by
    intro k i hi v' hv' m
    rw [h_list_sum_range, h_list_sum_range]
    by_cases hk_m1 : k = h - 1
    · subst k
      rw [h_hm1_p1] at hv' ⊢
      have hi_pre : i < (khGetObjs T_pre (h - 1)).length := by
        rwa [← hLenOth (h - 1) (by omega) (by omega)]
      have hLHS :
          ∑ u ∈ Finset.range (khGetObjs T_pre (h - 1)).length,
            cobCompQ (mOf T_post (h - 1) i) (mOf T_pre (h - 1) u) (mOf T_pre h v')
              (F (h - 1) i u) (tangleDiffEntry T_pre (h - 1) u v') m =
          tangleDiffEntry T_pre (h - 1) i v' m := by
        rw [h_sum_single _ i _ hi_pre]
        · have hfi : F (h - 1) i i = cobIdQ := by
            simp only [hF_oth (h - 1) (by omega) (by omega), ↓reduceIte]
          rw [hfi, hM_Oth (h - 1) (by omega) (by omega) i]
          exact congrFun (h_id_left _ _ _ _ _
            (h_obj_bip T_pre hPre_pre (h - 1) i hi_pre)
            (h_obj_bip T_pre hPre_pre h v' hv')
            (h_diff_deg_hm1 T_pre hPre_pre i v')) m
        · intro u _ hne
          have hne' : i ≠ u := hne.symm
          have hf0 : F (h - 1) i u = (fun _ => 0) := by
            simp only [hF_oth (h - 1) (by omega) (by omega), hne', ↓reduceIte]
          rw [hf0]
          exact h_comp_zero_left _ _ _ _ m
      rw [hLHS]
      have hv'_step : v' < nS + 1 := by omega
      rcases h_idx_cases hp0' hv'_step with hv'_eq | ⟨i₀, hi₀, hv'_eq⟩
      · subst v'
        symm
        calc ∑ i' ∈ Finset.range nS,
              cobCompQ (mOf T_post (h - 1) i) (mOf T_post h i') (mOf T_pre h p0)
                (tangleDiffEntry T_post (h - 1) i i') (F h i' p0) m
            = -phiQ⁻¹ * ∑ i' ∈ Finset.range nS,
                cobCompQ (mOf T_pre (h - 1) i) (mOf T_pre h (embIdx p0 i')) (mOf T_pre (h + 1) q0)
                  (tangleDiffEntry T_pre (h - 1) i (embIdx p0 i'))
                  (tangleDiffEntry T_pre h (embIdx p0 i') q0) m := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun i' hi'_mem => ?_)
              have hi' : i' < nS := Finset.mem_range.mp hi'_mem
              rw [hF_h_piv, hM_Oth (h - 1) (by omega) (by omega) i,
                  hM_H i' hi', hM_piv, hDiffHm1 i hi i' hi', h_comp_smul_right]
          _ = tangleDiffEntry T_pre (h - 1) i p0 m := (hEq1 i hi_pre m).symm
      · subst v'
        symm
        rw [h_sum_single nS i₀ _ hi₀]
        · rw [hF_h_emb_eq, ← hM_H i₀ hi₀]
          have hid := congrFun (h_id_right _ _ _ _ _
            (h_obj_bip T_post hPre_post (h - 1) i hi)
            (h_obj_bip T_post hPre_post h i₀ hi₀)
            (h_diff_deg_hm1 T_post hPre_post i i₀)) m
          rw [hid, hDiffHm1 i hi i₀ hi₀]
        · intro i' _ hne
          rw [hF_h_emb_ne i' i₀ hne]
          exact h_comp_zero_right _ _ _ _ m
    · by_cases hk_0 : k = h
      · subst k
        have hi_pre : embIdx p0 i < (khGetObjs T_pre h).length := h_emb_lt hLenH hi
        have hLHS :
            ∑ u ∈ Finset.range (khGetObjs T_pre h).length,
              cobCompQ (mOf T_post h i) (mOf T_pre h u) (mOf T_pre (h + 1) v')
                (F h i u) (tangleDiffEntry T_pre h u v') m =
            -phiQ⁻¹ * cobCompQ (mOf T_pre h (embIdx p0 i)) (mOf T_pre h p0) (mOf T_pre (h + 1) v')
              (tangleDiffEntry T_pre h (embIdx p0 i) q0) (tangleDiffEntry T_pre h p0 v') m +
            tangleDiffEntry T_pre h (embIdx p0 i) v' m := by
          rw [← hLenH, h_sum_split_emb nS p0 _ hp0', hF_h_piv, hM_H i hi, h_comp_smul_left]
          have h_rest :
              ∑ i₁ ∈ Finset.range nS,
                cobCompQ (mOf T_pre h (embIdx p0 i)) (mOf T_pre h (embIdx p0 i₁)) (mOf T_pre (h + 1) v')
                  (F h i (embIdx p0 i₁)) (tangleDiffEntry T_pre h (embIdx p0 i₁) v') m =
              tangleDiffEntry T_pre h (embIdx p0 i) v' m := by
            rw [h_sum_single nS i _ hi]
            · rw [hF_h_emb_eq]
              exact congrFun (h_id_left _ _ _ _ _
                (h_obj_bip T_pre hPre_pre h (embIdx p0 i) hi_pre)
                (h_obj_bip T_pre hPre_pre (h + 1) v' hv')
                (h_diff_deg T_pre hPre_pre h (embIdx p0 i) v')) m
            · intro i₁ _ hne
              rw [hF_h_emb_ne i i₁ hne.symm]
              exact h_comp_zero_left _ _ _ _ m
          rw [h_rest]
        rw [hLHS]
        have hv'_step : v' < nT + 1 := by omega
        rcases h_idx_cases hq0' hv'_step with hv'_eq | ⟨j₀, hj₀, hv'_eq⟩
        · subst v'
          have hRHS :
              ∑ j' ∈ Finset.range nT,
                cobCompQ (mOf T_post h i) (mOf T_post (h + 1) j') (mOf T_pre (h + 1) q0)
                  (tangleDiffEntry T_post h i j') (F (h + 1) j' q0) m = 0 := by
            apply h_sum_zero
            intro j' _
            have hne : q0 ≠ embIdx q0 j' := (h_emb_ne q0 j').symm
            have hf0 : F (h + 1) j' q0 = (fun _ => 0) := by simp only [hF_hp1, hne, ↓reduceIte]
            rw [hf0]
            exact h_comp_zero_right _ _ _ _ m
          rw [hRHS, hPivFn, h_comp_smul_right, ← hM_piv]
          have hd := h_diff_deg T_pre hPre_pre h (embIdx p0 i) q0
          rw [← hM_piv, ← hQ_piv] at hd
          have hid := congrFun (h_id_right _ _ _ _ _
            (h_obj_bip T_pre hPre_pre h (embIdx p0 i) hi_pre)
            (h_obj_bip T_pre hPre_pre h p0 hp0) hd) m
          rw [hid]
          calc -phiQ⁻¹ * (phiQ * tangleDiffEntry T_pre h (embIdx p0 i) q0 m) +
                tangleDiffEntry T_pre h (embIdx p0 i) q0 m
              = (-(phiQ⁻¹ * phiQ) + 1) * tangleDiffEntry T_pre h (embIdx p0 i) q0 m := by ring
            _ = (-(1 : ℚ) + 1) * tangleDiffEntry T_pre h (embIdx p0 i) q0 m := by
                  rw [inv_mul_cancel₀ hPhiNe]
            _ = 0 := by ring
        · subst v'
          have hRHS :
              ∑ j' ∈ Finset.range nT,
                cobCompQ (mOf T_post h i) (mOf T_post (h + 1) j') (mOf T_pre (h + 1) (embIdx q0 j₀))
                  (tangleDiffEntry T_post h i j') (F (h + 1) j' (embIdx q0 j₀)) m =
              tangleDiffEntry T_post h i j₀ m := by
            rw [h_sum_single nT j₀ _ hj₀]
            · have hfj : F (h + 1) j₀ (embIdx q0 j₀) = cobIdQ := by simp only [hF_hp1, ↓reduceIte]
              rw [hfj, ← hM_H1 j₀ hj₀]
              exact congrFun (h_id_right _ _ _ _ _
                (h_obj_bip T_post hPre_post h i hi)
                (h_obj_bip T_post hPre_post (h + 1) j₀ hj₀)
                (h_diff_deg T_post hPre_post h i j₀)) m
            · intro j' _ hne
              have hne' : embIdx q0 j₀ ≠ embIdx q0 j' := fun heq => hne (h_emb_inj.mp heq).symm
              have hf0 : F (h + 1) j' (embIdx q0 j₀) = (fun _ => 0) := by
                simp only [hF_hp1, hne', ↓reduceIte]
              rw [hf0]
              exact h_comp_zero_right _ _ _ _ m
          rw [hRHS, hDiffH' i hi j₀ hj₀ m]
          ring
      · by_cases hk_p1 : k = h + 1
        · subst k
          rw [h_hp1_p1] at hv' ⊢
          have hi_pre : embIdx q0 i < (khGetObjs T_pre (h + 1)).length := h_emb_lt hLenH1 hi
          have hv'_post : v' < (khGetObjs T_post (h + 2)).length := by
            rwa [hLenOth (h + 2) (by omega) (by omega)]
          have hLHS :
              ∑ u ∈ Finset.range (khGetObjs T_pre (h + 1)).length,
                cobCompQ (mOf T_post (h + 1) i) (mOf T_pre (h + 1) u) (mOf T_pre (h + 2) v')
                  (F (h + 1) i u) (tangleDiffEntry T_pre (h + 1) u v') m =
              tangleDiffEntry T_pre (h + 1) (embIdx q0 i) v' m := by
            rw [h_sum_single _ (embIdx q0 i) _ hi_pre]
            · have hfi : F (h + 1) i (embIdx q0 i) = cobIdQ := by simp only [hF_hp1, ↓reduceIte]
              rw [hfi, hM_H1 i hi]
              exact congrFun (h_id_left _ _ _ _ _
                (h_obj_bip T_pre hPre_pre (h + 1) (embIdx q0 i) hi_pre)
                (h_obj_bip T_pre hPre_pre (h + 2) v' hv')
                (h_diff_deg_hp1 T_pre hPre_pre (embIdx q0 i) v')) m
            · intro u _ hne
              have hf0 : F (h + 1) i u = (fun _ => 0) := by simp only [hF_hp1, hne, ↓reduceIte]
              rw [hf0]
              exact h_comp_zero_left _ _ _ _ m
          have hRHS :
              ∑ w ∈ Finset.range (khGetObjs T_post (h + 2)).length,
                cobCompQ (mOf T_post (h + 1) i) (mOf T_post (h + 2) w) (mOf T_pre (h + 2) v')
                  (tangleDiffEntry T_post (h + 1) i w) (F (h + 2) w v') m =
              tangleDiffEntry T_post (h + 1) i v' m := by
            rw [h_sum_single _ v' _ hv'_post]
            · have hfv : F (h + 2) v' v' = cobIdQ := by
                simp only [hF_oth (h + 2) (by omega) (by omega), ↓reduceIte]
              rw [hfv, ← hM_Oth (h + 2) (by omega) (by omega) v']
              exact congrFun (h_id_right _ _ _ _ _
                (h_obj_bip T_post hPre_post (h + 1) i hi)
                (h_obj_bip T_post hPre_post (h + 2) v' hv'_post)
                (h_diff_deg_hp1 T_post hPre_post i v')) m
            · intro w _ hne
              have hf0 : F (h + 2) w v' = (fun _ => 0) := by
                simp only [hF_oth (h + 2) (by omega) (by omega), hne, ↓reduceIte]
              rw [hf0]
              exact h_comp_zero_right _ _ _ _ m
          rw [hLHS, hRHS, hDiffHp1 i hi v' hv'_post]
        · have hi_pre : i < (khGetObjs T_pre k).length := by rwa [← hLenOth k hk_0 hk_p1]
          have hv'_post : v' < (khGetObjs T_post (k + 1)).length := by
            rwa [hLenOth (k + 1) (by omega) (by omega)]
          have hLHS :
              ∑ u ∈ Finset.range (khGetObjs T_pre k).length,
                cobCompQ (mOf T_post k i) (mOf T_pre k u) (mOf T_pre (k + 1) v')
                  (F k i u) (tangleDiffEntry T_pre k u v') m =
              tangleDiffEntry T_pre k i v' m := by
            rw [h_sum_single _ i _ hi_pre]
            · have hfi : F k i i = cobIdQ := by simp only [hF_oth k hk_0 hk_p1, ↓reduceIte]
              rw [hfi, hM_Oth k hk_0 hk_p1 i]
              exact congrFun (h_id_left _ _ _ _ _
                (h_obj_bip T_pre hPre_pre k i hi_pre)
                (h_obj_bip T_pre hPre_pre (k + 1) v' hv')
                (h_diff_deg T_pre hPre_pre k i v')) m
            · intro u _ hne
              have hne' : i ≠ u := hne.symm
              have hf0 : F k i u = (fun _ => 0) := by
                simp only [hF_oth k hk_0 hk_p1, hne', ↓reduceIte]
              rw [hf0]
              exact h_comp_zero_left _ _ _ _ m
          have hRHS :
              ∑ i' ∈ Finset.range (khGetObjs T_post (k + 1)).length,
                cobCompQ (mOf T_post k i) (mOf T_post (k + 1) i') (mOf T_pre (k + 1) v')
                  (tangleDiffEntry T_post k i i') (F (k + 1) i' v') m =
              tangleDiffEntry T_post k i v' m := by
            rw [h_sum_single _ v' _ hv'_post]
            · have hfv : F (k + 1) v' v' = cobIdQ := by
                simp only [hF_oth (k + 1) (by omega) (by omega), ↓reduceIte]
              rw [hfv, ← hM_Oth (k + 1) (by omega) (by omega) v']
              exact congrFun (h_id_right _ _ _ _ _
                (h_obj_bip T_post hPre_post k i hi)
                (h_obj_bip T_post hPre_post (k + 1) v' hv'_post)
                (h_diff_deg T_post hPre_post k i v')) m
            · intro i' _ hne
              have hf0 : F (k + 1) i' v' = (fun _ => 0) := by
                simp only [hF_oth (k + 1) (by omega) (by omega), hne, ↓reduceIte]
              rw [hf0]
              exact h_comp_zero_right _ _ _ _ m
          rw [hLHS, hRHS, hDiffOth k hk_m1 hk_0 hk_p1 i v']

  
  have hG_chain : ∀ (k : ℤ), ∀ u < (khGetObjs T_pre k).length,
      ∀ i' < (khGetObjs T_post (k + 1)).length, ∀ m : ℕ,
        ((List.range (khGetObjs T_post k).length).map (fun i =>
          cobCompQ (mOf T_pre k u) (mOf T_post k i) (mOf T_post (k + 1) i')
            (G k u i) (tangleDiffEntry T_post k i i') m)).sum =
        ((List.range (khGetObjs T_pre (k + 1)).length).map (fun v' =>
          cobCompQ (mOf T_pre k u) (mOf T_pre (k + 1) v') (mOf T_post (k + 1) i')
            (tangleDiffEntry T_pre k u v') (G (k + 1) v' i') m)).sum := by
    intro k u hu i' hi' m
    rw [h_list_sum_range, h_list_sum_range]
    by_cases hk_m1 : k = h - 1
    · subst k
      rw [h_hm1_p1] at hi' ⊢
      have hu_post : u < (khGetObjs T_post (h - 1)).length := by
        rwa [hLenOth (h - 1) (by omega) (by omega)]
      have hi'_pre : embIdx p0 i' < (khGetObjs T_pre h).length := h_emb_lt hLenH hi'
      have hLHS :
          ∑ i ∈ Finset.range (khGetObjs T_post (h - 1)).length,
            cobCompQ (mOf T_pre (h - 1) u) (mOf T_post (h - 1) i) (mOf T_post h i')
              (G (h - 1) u i) (tangleDiffEntry T_post (h - 1) i i') m =
          tangleDiffEntry T_post (h - 1) u i' m := by
        rw [h_sum_single _ u _ hu_post]
        · have hgu : G (h - 1) u u = cobIdQ := by
            simp only [hG_oth (h - 1) (by omega) (by omega), ↓reduceIte]
          rw [hgu, ← hM_Oth (h - 1) (by omega) (by omega) u]
          exact congrFun (h_id_left _ _ _ _ _
            (h_obj_bip T_post hPre_post (h - 1) u hu_post)
            (h_obj_bip T_post hPre_post h i' hi')
            (h_diff_deg_hm1 T_post hPre_post u i')) m
        · intro i _ hne
          have hne' : u ≠ i := hne.symm
          have hg0 : G (h - 1) u i = (fun _ => 0) := by
            simp only [hG_oth (h - 1) (by omega) (by omega), hne', ↓reduceIte]
          rw [hg0]
          exact h_comp_zero_left _ _ _ _ m
      have hRHS :
          ∑ v' ∈ Finset.range (khGetObjs T_pre h).length,
            cobCompQ (mOf T_pre (h - 1) u) (mOf T_pre h v') (mOf T_post h i')
              (tangleDiffEntry T_pre (h - 1) u v') (G h v' i') m =
          tangleDiffEntry T_pre (h - 1) u (embIdx p0 i') m := by
        rw [h_sum_single _ (embIdx p0 i') _ hi'_pre]
        · have hgi : G h (embIdx p0 i') i' = cobIdQ := by simp only [hG_h, ↓reduceIte]
          rw [hgi, hM_H i' hi']
          exact congrFun (h_id_right _ _ _ _ _
            (h_obj_bip T_pre hPre_pre (h - 1) u hu)
            (h_obj_bip T_pre hPre_pre h (embIdx p0 i') hi'_pre)
            (h_diff_deg_hm1 T_pre hPre_pre u (embIdx p0 i'))) m
        · intro v' _ hne
          have hg0 : G h v' i' = (fun _ => 0) := by simp only [hG_h, hne, ↓reduceIte]
          rw [hg0]
          exact h_comp_zero_right _ _ _ _ m
      rw [hLHS, hRHS, hDiffHm1 u hu_post i' hi']
    · by_cases hk_0 : k = h
      · subst k
        have hi'_pre : embIdx q0 i' < (khGetObjs T_pre (h + 1)).length := h_emb_lt hLenH1 hi'
        have hRHS :
            ∑ v' ∈ Finset.range (khGetObjs T_pre (h + 1)).length,
              cobCompQ (mOf T_pre h u) (mOf T_pre (h + 1) v') (mOf T_post (h + 1) i')
                (tangleDiffEntry T_pre h u v') (G (h + 1) v' i') m =
            -phiQ⁻¹ * cobCompQ (mOf T_pre h u) (mOf T_pre (h + 1) q0) (mOf T_pre (h + 1) (embIdx q0 i'))
              (tangleDiffEntry T_pre h u q0) (tangleDiffEntry T_pre h p0 (embIdx q0 i')) m +
            tangleDiffEntry T_pre h u (embIdx q0 i') m := by
          rw [← hLenH1, h_sum_split_emb nT q0 _ hq0', hG_hp1_piv, hM_H1 i' hi', h_comp_smul_right]
          have h_rest :
              ∑ j₁ ∈ Finset.range nT,
                cobCompQ (mOf T_pre h u) (mOf T_pre (h + 1) (embIdx q0 j₁)) (mOf T_pre (h + 1) (embIdx q0 i'))
                  (tangleDiffEntry T_pre h u (embIdx q0 j₁)) (G (h + 1) (embIdx q0 j₁) i') m =
              tangleDiffEntry T_pre h u (embIdx q0 i') m := by
            rw [h_sum_single nT i' _ hi']
            · rw [hG_hp1_emb_eq]
              exact congrFun (h_id_right _ _ _ _ _
                (h_obj_bip T_pre hPre_pre h u hu)
                (h_obj_bip T_pre hPre_pre (h + 1) (embIdx q0 i') hi'_pre)
                (h_diff_deg T_pre hPre_pre h u (embIdx q0 i'))) m
            · intro j₁ _ hne
              rw [hG_hp1_emb_ne j₁ i' hne.symm]
              exact h_comp_zero_right _ _ _ _ m
          rw [h_rest]
        rw [hRHS]
        have hu_step : u < nS + 1 := by omega
        rcases h_idx_cases hp0' hu_step with hu_eq | ⟨i₀, hi₀, hu_eq⟩
        · subst u
          have hLHS :
              ∑ i ∈ Finset.range nS,
                cobCompQ (mOf T_pre h p0) (mOf T_post h i) (mOf T_post (h + 1) i')
                  (G h p0 i) (tangleDiffEntry T_post h i i') m = 0 := by
            apply h_sum_zero
            intro i _
            have hne : p0 ≠ embIdx p0 i := (h_emb_ne p0 i).symm
            have hg0 : G h p0 i = (fun _ => 0) := by simp only [hG_h, hne, ↓reduceIte]
            rw [hg0]
            exact h_comp_zero_left _ _ _ _ m
          rw [hLHS, hPivFn, h_comp_smul_left, hM_piv]
          have hd := h_diff_deg T_pre hPre_pre h p0 (embIdx q0 i')
          rw [hM_piv, hQ_piv] at hd
          have hid := congrFun (h_id_left _ _ _ _ _
            (h_obj_bip T_pre hPre_pre (h + 1) q0 hq0)
            (h_obj_bip T_pre hPre_pre (h + 1) (embIdx q0 i') hi'_pre) hd) m
          rw [hid]
          symm
          calc -phiQ⁻¹ * (phiQ * tangleDiffEntry T_pre h p0 (embIdx q0 i') m) +
                tangleDiffEntry T_pre h p0 (embIdx q0 i') m
              = (-(phiQ⁻¹ * phiQ) + 1) * tangleDiffEntry T_pre h p0 (embIdx q0 i') m := by ring
            _ = (-(1 : ℚ) + 1) * tangleDiffEntry T_pre h p0 (embIdx q0 i') m := by
                  rw [inv_mul_cancel₀ hPhiNe]
            _ = 0 := by ring
        · subst u
          have hLHS :
              ∑ i ∈ Finset.range nS,
                cobCompQ (mOf T_pre h (embIdx p0 i₀)) (mOf T_post h i) (mOf T_post (h + 1) i')
                  (G h (embIdx p0 i₀) i) (tangleDiffEntry T_post h i i') m =
              tangleDiffEntry T_post h i₀ i' m := by
            rw [h_sum_single nS i₀ _ hi₀]
            · have hgi : G h (embIdx p0 i₀) i₀ = cobIdQ := by simp only [hG_h, ↓reduceIte]
              rw [hgi, ← hM_H i₀ hi₀]
              exact congrFun (h_id_left _ _ _ _ _
                (h_obj_bip T_post hPre_post h i₀ hi₀)
                (h_obj_bip T_post hPre_post (h + 1) i' hi')
                (h_diff_deg T_post hPre_post h i₀ i')) m
            · intro i _ hne
              have hne' : embIdx p0 i₀ ≠ embIdx p0 i := fun heq => hne (h_emb_inj.mp heq).symm
              have hg0 : G h (embIdx p0 i₀) i = (fun _ => 0) := by
                simp only [hG_h, hne', ↓reduceIte]
              rw [hg0]
              exact h_comp_zero_left _ _ _ _ m
          rw [hLHS, ← hM_piv, hDiffH' i₀ hi₀ i' hi' m]
          ring
      · by_cases hk_p1 : k = h + 1
        · subst k
          rw [h_hp1_p1] at hi' ⊢
          have hi'_pre : i' < (khGetObjs T_pre (h + 2)).length := by
            rwa [← hLenOth (h + 2) (by omega) (by omega)]
          have hRHS :
              ∑ v' ∈ Finset.range (khGetObjs T_pre (h + 2)).length,
                cobCompQ (mOf T_pre (h + 1) u) (mOf T_pre (h + 2) v') (mOf T_post (h + 2) i')
                  (tangleDiffEntry T_pre (h + 1) u v') (G (h + 2) v' i') m =
              tangleDiffEntry T_pre (h + 1) u i' m := by
            rw [h_sum_single _ i' _ hi'_pre]
            · have hgi : G (h + 2) i' i' = cobIdQ := by
                simp only [hG_oth (h + 2) (by omega) (by omega), ↓reduceIte]
              rw [hgi, hM_Oth (h + 2) (by omega) (by omega) i']
              exact congrFun (h_id_right _ _ _ _ _
                (h_obj_bip T_pre hPre_pre (h + 1) u hu)
                (h_obj_bip T_pre hPre_pre (h + 2) i' hi'_pre)
                (h_diff_deg_hp1 T_pre hPre_pre u i')) m
            · intro v' _ hne
              have hg0 : G (h + 2) v' i' = (fun _ => 0) := by
                simp only [hG_oth (h + 2) (by omega) (by omega), hne, ↓reduceIte]
              rw [hg0]
              exact h_comp_zero_right _ _ _ _ m
          rw [hRHS]
          have hu_step : u < nT + 1 := by omega
          rcases h_idx_cases hq0' hu_step with hu_eq | ⟨j₀, hj₀, hu_eq⟩
          · subst u
            calc ∑ j ∈ Finset.range nT,
                  cobCompQ (mOf T_pre (h + 1) q0) (mOf T_post (h + 1) j) (mOf T_post (h + 2) i')
                    (G (h + 1) q0 j) (tangleDiffEntry T_post (h + 1) j i') m
                = -phiQ⁻¹ * ∑ j ∈ Finset.range nT,
                    cobCompQ (mOf T_pre h p0) (mOf T_pre (h + 1) (embIdx q0 j)) (mOf T_pre (h + 2) i')
                      (tangleDiffEntry T_pre h p0 (embIdx q0 j))
                      (tangleDiffEntry T_pre (h + 1) (embIdx q0 j) i') m := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl (fun j hj_mem => ?_)
                  have hj : j < nT := Finset.mem_range.mp hj_mem
                  rw [hG_hp1_piv, ← hM_piv, hM_H1 j hj,
                      hM_Oth (h + 2) (by omega) (by omega) i',
                      hDiffHp1 j hj i' hi', h_comp_smul_left]
              _ = tangleDiffEntry T_pre (h + 1) q0 i' m := (hEq3 i' hi'_pre m).symm
          · subst u
            rw [h_sum_single nT j₀ _ hj₀]
            · rw [hG_hp1_emb_eq, ← hM_H1 j₀ hj₀]
              have hid := congrFun (h_id_left _ _ _ _ _
                (h_obj_bip T_post hPre_post (h + 1) j₀ hj₀)
                (h_obj_bip T_post hPre_post (h + 2) i' hi')
                (h_diff_deg_hp1 T_post hPre_post j₀ i')) m
              rw [hid, hDiffHp1 j₀ hj₀ i' hi']
            · intro j _ hne
              rw [hG_hp1_emb_ne j₀ j hne]
              exact h_comp_zero_left _ _ _ _ m
        · have hu_post : u < (khGetObjs T_post k).length := by rwa [hLenOth k hk_0 hk_p1]
          have hi'_pre : i' < (khGetObjs T_pre (k + 1)).length := by
            rwa [← hLenOth (k + 1) (by omega) (by omega)]
          have hLHS :
              ∑ i ∈ Finset.range (khGetObjs T_post k).length,
                cobCompQ (mOf T_pre k u) (mOf T_post k i) (mOf T_post (k + 1) i')
                  (G k u i) (tangleDiffEntry T_post k i i') m =
              tangleDiffEntry T_post k u i' m := by
            rw [h_sum_single _ u _ hu_post]
            · have hgu : G k u u = cobIdQ := by simp only [hG_oth k hk_0 hk_p1, ↓reduceIte]
              rw [hgu, ← hM_Oth k hk_0 hk_p1 u]
              exact congrFun (h_id_left _ _ _ _ _
                (h_obj_bip T_post hPre_post k u hu_post)
                (h_obj_bip T_post hPre_post (k + 1) i' hi')
                (h_diff_deg T_post hPre_post k u i')) m
            · intro i _ hne
              have hne' : u ≠ i := hne.symm
              have hg0 : G k u i = (fun _ => 0) := by
                simp only [hG_oth k hk_0 hk_p1, hne', ↓reduceIte]
              rw [hg0]
              exact h_comp_zero_left _ _ _ _ m
          have hRHS :
              ∑ v' ∈ Finset.range (khGetObjs T_pre (k + 1)).length,
                cobCompQ (mOf T_pre k u) (mOf T_pre (k + 1) v') (mOf T_post (k + 1) i')
                  (tangleDiffEntry T_pre k u v') (G (k + 1) v' i') m =
              tangleDiffEntry T_pre k u i' m := by
            rw [h_sum_single _ i' _ hi'_pre]
            · have hgi : G (k + 1) i' i' = cobIdQ := by
                simp only [hG_oth (k + 1) (by omega) (by omega), ↓reduceIte]
              rw [hgi, hM_Oth (k + 1) (by omega) (by omega) i']
              exact congrFun (h_id_right _ _ _ _ _
                (h_obj_bip T_pre hPre_pre k u hu)
                (h_obj_bip T_pre hPre_pre (k + 1) i' hi'_pre)
                (h_diff_deg T_pre hPre_pre k u i')) m
            · intro v' _ hne
              have hg0 : G (k + 1) v' i' = (fun _ => 0) := by
                simp only [hG_oth (k + 1) (by omega) (by omega), hne, ↓reduceIte]
              rw [hg0]
              exact h_comp_zero_right _ _ _ _ m
          rw [hLHS, hRHS, hDiffOth k hk_m1 hk_0 hk_p1 u i']

  
  have hH_htpy : ∀ (k : ℤ), ∀ i < (khGetObjs T_post k).length,
      ∀ i' < (khGetObjs T_post k).length, ∀ m : ℕ,
        (if i = i' then cobIdQ m else 0) -
          ((List.range (khGetObjs T_pre k).length).map (fun u =>
            cobCompQ (mOf T_post k i) (mOf T_pre k u) (mOf T_post k i')
              (F k i u) (G k u i') m)).sum =
        ((List.range (khGetObjs T_post (k - 1)).length).map (fun w =>
          cobCompQ (mOf T_post k i) (mOf T_post (k - 1) w) (mOf T_post k i')
            (H k i w) (tangleDiffEntry T_post (k - 1) w i') m)).sum +
        ((List.range (khGetObjs T_post (k + 1)).length).map (fun w =>
          cobCompQ (mOf T_post k i) (mOf T_post (k + 1) w) (mOf T_post k i')
            (tangleDiffEntry T_post k i w) (H (k + 1) w i') m)).sum := by
    intro k i hi i' hi' m
    rw [h_list_sum_range, h_list_sum_range, h_list_sum_range]
    have hR1 : ∑ w ∈ Finset.range (khGetObjs T_post (k - 1)).length,
        cobCompQ (mOf T_post k i) (mOf T_post (k - 1) w) (mOf T_post k i')
          (H k i w) (tangleDiffEntry T_post (k - 1) w i') m = 0 :=
      h_sum_zero _ _ (fun _ _ => h_comp_zero_left _ _ _ _ m)
    have hR2 : ∑ w ∈ Finset.range (khGetObjs T_post (k + 1)).length,
        cobCompQ (mOf T_post k i) (mOf T_post (k + 1) w) (mOf T_post k i')
          (tangleDiffEntry T_post k i w) (H (k + 1) w i') m = 0 :=
      h_sum_zero _ _ (fun _ _ => h_comp_zero_right _ _ _ _ m)
    rw [hR1, hR2, add_zero]
    by_cases hk0 : k = h
    · subst k
      have hi'_pre : embIdx p0 i' < (khGetObjs T_pre h).length := h_emb_lt hLenH hi'
      have hFG :
          ∑ u ∈ Finset.range (khGetObjs T_pre h).length,
            cobCompQ (mOf T_post h i) (mOf T_pre h u) (mOf T_post h i')
              (F h i u) (G h u i') m =
          (if i = i' then cobIdQ m else 0) := by
        rw [h_sum_single _ (embIdx p0 i') _ hi'_pre]
        · have hgi : G h (embIdx p0 i') i' = cobIdQ := by simp only [hG_h, ↓reduceIte]
          rw [hgi, ← hM_H i' hi']
          by_cases hii' : i = i'
          · subst i'
            rw [hF_h_emb_eq]
            simp only [↓reduceIte]
            exact hIdSelf _ (qOf T_post h i) m (h_obj_bip T_post hPre_post h i hi)
          · rw [hF_h_emb_ne i i' hii']
            simp only [hii', ↓reduceIte]
            exact h_comp_zero_left _ _ _ _ m
        · intro u _ hne
          have hg0 : G h u i' = (fun _ => 0) := by simp only [hG_h, hne, ↓reduceIte]
          rw [hg0]
          exact h_comp_zero_right _ _ _ _ m
      rw [hFG, sub_self]
    · by_cases hk1 : k = h + 1
      · subst k
        have hi_pre : embIdx q0 i < (khGetObjs T_pre (h + 1)).length := h_emb_lt hLenH1 hi
        have hFG :
            ∑ u ∈ Finset.range (khGetObjs T_pre (h + 1)).length,
              cobCompQ (mOf T_post (h + 1) i) (mOf T_pre (h + 1) u) (mOf T_post (h + 1) i')
                (F (h + 1) i u) (G (h + 1) u i') m =
            (if i = i' then cobIdQ m else 0) := by
          rw [h_sum_single _ (embIdx q0 i) _ hi_pre]
          · have hfi : F (h + 1) i (embIdx q0 i) = cobIdQ := by simp only [hF_hp1, ↓reduceIte]
            rw [hfi, ← hM_H1 i hi]
            by_cases hii' : i = i'
            · subst i'
              rw [hG_hp1_emb_eq]
              simp only [↓reduceIte]
              exact hIdSelf _ (qOf T_post (h + 1) i) m (h_obj_bip T_post hPre_post (h + 1) i hi)
            · rw [hG_hp1_emb_ne i i' (Ne.symm hii')]
              simp only [hii', ↓reduceIte]
              exact h_comp_zero_right _ _ _ _ m
          · intro u _ hne
            have hf0 : F (h + 1) i u = (fun _ => 0) := by simp only [hF_hp1, hne, ↓reduceIte]
            rw [hf0]
            exact h_comp_zero_left _ _ _ _ m
        rw [hFG, sub_self]
      · have hi_pre : i < (khGetObjs T_pre k).length := by rwa [← hLenOth k hk0 hk1]
        have hFG :
            ∑ u ∈ Finset.range (khGetObjs T_pre k).length,
              cobCompQ (mOf T_post k i) (mOf T_pre k u) (mOf T_post k i')
                (F k i u) (G k u i') m =
            (if i = i' then cobIdQ m else 0) := by
          rw [h_sum_single _ i _ hi_pre]
          · have hfi : F k i i = cobIdQ := by simp only [hF_oth k hk0 hk1, ↓reduceIte]
            rw [hfi, ← hM_Oth k hk0 hk1 i]
            by_cases hii' : i = i'
            · subst i'
              have hgi : G k i i = cobIdQ := by simp only [hG_oth k hk0 hk1, ↓reduceIte]
              rw [hgi]
              simp only [↓reduceIte]
              exact hIdSelf _ (qOf T_post k i) m (h_obj_bip T_post hPre_post k i hi)
            · have hg0 : G k i i' = (fun _ => 0) := by simp only [hG_oth k hk0 hk1, hii', ↓reduceIte]
              rw [hg0]
              simp only [hii', ↓reduceIte]
              exact h_comp_zero_right _ _ _ _ m
          · intro u _ hne
            have hne' : i ≠ u := hne.symm
            have hf0 : F k i u = (fun _ => 0) := by simp only [hF_oth k hk0 hk1, hne', ↓reduceIte]
            rw [hf0]
            exact h_comp_zero_left _ _ _ _ m
        rw [hFG, sub_self]

  
  have hK_htpy : ∀ (k : ℤ), ∀ u < (khGetObjs T_pre k).length,
      ∀ u' < (khGetObjs T_pre k).length, ∀ m : ℕ,
        (if u = u' then cobIdQ m else 0) -
          ((List.range (khGetObjs T_post k).length).map (fun i =>
            cobCompQ (mOf T_pre k u) (mOf T_post k i) (mOf T_pre k u')
              (G k u i) (F k i u') m)).sum =
        ((List.range (khGetObjs T_pre (k - 1)).length).map (fun w =>
          cobCompQ (mOf T_pre k u) (mOf T_pre (k - 1) w) (mOf T_pre k u')
            (K k u w) (tangleDiffEntry T_pre (k - 1) w u') m)).sum +
        ((List.range (khGetObjs T_pre (k + 1)).length).map (fun v =>
          cobCompQ (mOf T_pre k u) (mOf T_pre (k + 1) v) (mOf T_pre k u')
            (tangleDiffEntry T_pre k u v) (K (k + 1) v u') m)).sum := by
    intro k u hu u' hu' m
    rw [h_list_sum_range, h_list_sum_range, h_list_sum_range]
    by_cases hk0 : k = h
    · subst k
      have hR1 : ∑ w ∈ Finset.range (khGetObjs T_pre (h - 1)).length,
          cobCompQ (mOf T_pre h u) (mOf T_pre (h - 1) w) (mOf T_pre h u')
            (K h u w) (tangleDiffEntry T_pre (h - 1) w u') m = 0 := by
        apply h_sum_zero
        intro w _
        rw [hK_oth h (by omega) u w]
        exact h_comp_zero_left _ _ _ _ m
      have hR2 : ∑ v ∈ Finset.range (khGetObjs T_pre (h + 1)).length,
          cobCompQ (mOf T_pre h u) (mOf T_pre (h + 1) v) (mOf T_pre h u')
            (tangleDiffEntry T_pre h u v) (K (h + 1) v u') m =
          (if u' = p0 then phiQ⁻¹ * tangleDiffEntry T_pre h u q0 m else 0) := by
        by_cases hu'p : u' = p0
        · subst u'
          simp only [↓reduceIte]
          rw [h_sum_single _ q0 _ hq0]
          · have hkq : K (h + 1) q0 p0 = fun x => phiQ⁻¹ * cobIdQ x := by
              simp only [hK_hp1, and_self, ↓reduceIte]
            rw [hkq, h_comp_smul_right, hM_piv]
            have hid := congrFun (h_id_right _ _ _ _ _
              (h_obj_bip T_pre hPre_pre h u hu)
              (h_obj_bip T_pre hPre_pre (h + 1) q0 hq0)
              (h_diff_deg T_pre hPre_pre h u q0)) m
            rw [hid]
          · intro v _ hne
            have hk0' : K (h + 1) v p0 = (fun _ => 0) := by
              simp only [hK_hp1, hne, false_and, ↓reduceIte]
            rw [hk0']
            exact h_comp_zero_right _ _ _ _ m
        · simp only [hu'p, ↓reduceIte]
          apply h_sum_zero
          intro v _
          have hk0' : K (h + 1) v u' = (fun _ => 0) := by
            simp only [hK_hp1, hu'p, and_false, ↓reduceIte]
          rw [hk0']
          exact h_comp_zero_right _ _ _ _ m
      rw [hR1, hR2, zero_add]
      have hu_step : u < nS + 1 := by omega
      rcases h_idx_cases hp0' hu_step with hu_eq | ⟨i₀, hi₀, hu_eq⟩
      · subst u
        have hGF :
            ∑ i ∈ Finset.range nS,
              cobCompQ (mOf T_pre h p0) (mOf T_post h i) (mOf T_pre h u')
                (G h p0 i) (F h i u') m = 0 := by
          apply h_sum_zero
          intro i _
          have hne : p0 ≠ embIdx p0 i := (h_emb_ne p0 i).symm
          have hg0 : G h p0 i = (fun _ => 0) := by simp only [hG_h, hne, ↓reduceIte]
          rw [hg0]
          exact h_comp_zero_left _ _ _ _ m
        change _ - ∑ i ∈ Finset.range nS, _ = _
        rw [hGF, sub_zero]
        by_cases hu'p : u' = p0
        · subst u'
          simp only [↓reduceIte]
          rw [hPivEntry m, ← mul_assoc, inv_mul_cancel₀ hPhiNe, one_mul]
        · have hp_ne : p0 ≠ u' := Ne.symm hu'p
          simp only [hu'p, hp_ne, ↓reduceIte]
      · subst u
        have hGF :
            ∑ i ∈ Finset.range nS,
              cobCompQ (mOf T_pre h (embIdx p0 i₀)) (mOf T_post h i) (mOf T_pre h u')
                (G h (embIdx p0 i₀) i) (F h i u') m =
            F h i₀ u' m := by
          rw [h_sum_single nS i₀ _ hi₀]
          · have hgi : G h (embIdx p0 i₀) i₀ = cobIdQ := by simp only [hG_h, ↓reduceIte]
            rw [hgi, ← hM_H i₀ hi₀]
            exact congrFun (h_id_left _ _ _ _ _
              (h_obj_bip T_post hPre_post h i₀ hi₀)
              (h_obj_bip T_pre hPre_pre h u' hu')
              (hF_deg h i₀ hi₀ u' hu')) m
          · intro i _ hne
            have hne' : embIdx p0 i₀ ≠ embIdx p0 i := fun heq => hne (h_emb_inj.mp heq).symm
            have hg0 : G h (embIdx p0 i₀) i = (fun _ => 0) := by
              simp only [hG_h, hne', ↓reduceIte]
            rw [hg0]
            exact h_comp_zero_left _ _ _ _ m
        change _ - ∑ i ∈ Finset.range nS, _ = _
        rw [hGF]
        by_cases hu'p : u' = p0
        · subst u'
          have hemb_ne : embIdx p0 i₀ ≠ p0 := h_emb_ne p0 i₀
          simp only [hemb_ne, ↓reduceIte, hF_h_piv]
          ring
        · have hf_val : F h i₀ u' m = (if u' = embIdx p0 i₀ then cobIdQ m else 0) := by
            rw [hF_h]
            simp only [hu'p, ↓reduceIte]
            split_ifs <;> rfl
          rw [hf_val]
          by_cases hueq : embIdx p0 i₀ = u'
          · rw [hueq]
            simp only [hu'p, ↓reduceIte, sub_self]
          · have hueq' : u' ≠ embIdx p0 i₀ := Ne.symm hueq
            simp only [hu'p, hueq, hueq', ↓reduceIte, sub_self]
    · by_cases hk1 : k = h + 1
      · subst k
        have hR2 : ∑ v ∈ Finset.range (khGetObjs T_pre (h + 1 + 1)).length,
            cobCompQ (mOf T_pre (h + 1) u) (mOf T_pre (h + 1 + 1) v) (mOf T_pre (h + 1) u')
              (tangleDiffEntry T_pre (h + 1) u v) (K (h + 1 + 1) v u') m = 0 := by
          apply h_sum_zero
          intro v _
          rw [hK_oth (h + 1 + 1) (by omega) v u']
          exact h_comp_zero_right _ _ _ _ m
        have hR1 : ∑ w ∈ Finset.range (khGetObjs T_pre (h + 1 - 1)).length,
            cobCompQ (mOf T_pre (h + 1) u) (mOf T_pre (h + 1 - 1) w) (mOf T_pre (h + 1) u')
              (K (h + 1) u w) (tangleDiffEntry T_pre (h + 1 - 1) w u') m =
            (if u = q0 then phiQ⁻¹ * tangleDiffEntry T_pre h p0 u' m else 0) := by
          rw [h_hp1_m1]
          by_cases huq : u = q0
          · subst u
            simp only [↓reduceIte]
            rw [h_sum_single _ p0 _ hp0]
            · have hkp : K (h + 1) q0 p0 = fun x => phiQ⁻¹ * cobIdQ x := by
                simp only [hK_hp1, and_self, ↓reduceIte]
              rw [hkp, h_comp_smul_left, ← hM_piv]
              have hid := congrFun (h_id_left _ _ _ _ _
                (h_obj_bip T_pre hPre_pre h p0 hp0)
                (h_obj_bip T_pre hPre_pre (h + 1) u' hu')
                (h_diff_deg T_pre hPre_pre h p0 u')) m
              rw [hid]
            · intro w _ hne
              have hk0' : K (h + 1) q0 w = (fun _ => 0) := by
                simp only [hK_hp1, hne, and_false, ↓reduceIte]
              rw [hk0']
              exact h_comp_zero_left _ _ _ _ m
          · simp only [huq, ↓reduceIte]
            apply h_sum_zero
            intro w _
            have hk0' : K (h + 1) u w = (fun _ => 0) := by
              simp only [hK_hp1, huq, false_and, ↓reduceIte]
            rw [hk0']
            exact h_comp_zero_left _ _ _ _ m
        rw [hR1, hR2, add_zero]
        have hu'_step : u' < nT + 1 := by omega
        rcases h_idx_cases hq0' hu'_step with hu'_eq | ⟨j₀, hj₀, hu'_eq⟩
        · subst u'
          have hGF :
              ∑ j ∈ Finset.range nT,
                cobCompQ (mOf T_pre (h + 1) u) (mOf T_post (h + 1) j) (mOf T_pre (h + 1) q0)
                  (G (h + 1) u j) (F (h + 1) j q0) m = 0 := by
            apply h_sum_zero
            intro j _
            have hne : q0 ≠ embIdx q0 j := (h_emb_ne q0 j).symm
            have hf0 : F (h + 1) j q0 = (fun _ => 0) := by simp only [hF_hp1, hne, ↓reduceIte]
            rw [hf0]
            exact h_comp_zero_right _ _ _ _ m
          change _ - ∑ j ∈ Finset.range nT, _ = _
          rw [hGF, sub_zero]
          by_cases huq : u = q0
          · subst u
            simp only [↓reduceIte]
            rw [hPivEntry m, ← mul_assoc, inv_mul_cancel₀ hPhiNe, one_mul]
          · simp only [huq, ↓reduceIte]
        · subst u'
          have hGF :
              ∑ j ∈ Finset.range nT,
                cobCompQ (mOf T_pre (h + 1) u) (mOf T_post (h + 1) j) (mOf T_pre (h + 1) (embIdx q0 j₀))
                  (G (h + 1) u j) (F (h + 1) j (embIdx q0 j₀)) m =
              G (h + 1) u j₀ m := by
            rw [h_sum_single nT j₀ _ hj₀]
            · have hfj : F (h + 1) j₀ (embIdx q0 j₀) = cobIdQ := by simp only [hF_hp1, ↓reduceIte]
              rw [hfj, ← hM_H1 j₀ hj₀]
              exact congrFun (h_id_right _ _ _ _ _
                (h_obj_bip T_pre hPre_pre (h + 1) u hu)
                (h_obj_bip T_post hPre_post (h + 1) j₀ hj₀)
                (hG_deg (h + 1) u hu j₀ hj₀)) m
            · intro j _ hne
              have hne' : embIdx q0 j₀ ≠ embIdx q0 j := fun heq => hne (h_emb_inj.mp heq).symm
              have hf0 : F (h + 1) j (embIdx q0 j₀) = (fun _ => 0) := by
                simp only [hF_hp1, hne', ↓reduceIte]
              rw [hf0]
              exact h_comp_zero_right _ _ _ _ m
          change _ - ∑ j ∈ Finset.range nT, _ = _
          rw [hGF]
          by_cases huq : u = q0
          · subst u
            have hq_ne : q0 ≠ embIdx q0 j₀ := (h_emb_ne q0 j₀).symm
            simp only [hq_ne, ↓reduceIte, hG_hp1_piv]
            ring
          · have hg_val : G (h + 1) u j₀ m = (if u = embIdx q0 j₀ then cobIdQ m else 0) := by
              rw [hG_hp1]
              simp only [huq, ↓reduceIte]
              split_ifs <;> rfl
            rw [hg_val, sub_self]
            simp only [huq, ↓reduceIte]
      · have hR1 : ∑ w ∈ Finset.range (khGetObjs T_pre (k - 1)).length,
            cobCompQ (mOf T_pre k u) (mOf T_pre (k - 1) w) (mOf T_pre k u')
              (K k u w) (tangleDiffEntry T_pre (k - 1) w u') m = 0 := by
          apply h_sum_zero
          intro w _
          rw [hK_oth k hk1 u w]
          exact h_comp_zero_left _ _ _ _ m
        have hR2 : ∑ v ∈ Finset.range (khGetObjs T_pre (k + 1)).length,
            cobCompQ (mOf T_pre k u) (mOf T_pre (k + 1) v) (mOf T_pre k u')
              (tangleDiffEntry T_pre k u v) (K (k + 1) v u') m = 0 := by
          apply h_sum_zero
          intro v _
          rw [hK_oth (k + 1) (by omega) v u']
          exact h_comp_zero_right _ _ _ _ m
        rw [hR1, hR2, add_zero]
        have hu_post : u < (khGetObjs T_post k).length := by rwa [hLenOth k hk0 hk1]
        have hGF :
            ∑ i ∈ Finset.range (khGetObjs T_post k).length,
              cobCompQ (mOf T_pre k u) (mOf T_post k i) (mOf T_pre k u')
                (G k u i) (F k i u') m =
            (if u = u' then cobIdQ m else 0) := by
          rw [h_sum_single _ u _ hu_post]
          · have hgu : G k u u = cobIdQ := by simp only [hG_oth k hk0 hk1, ↓reduceIte]
            rw [hgu, hM_Oth k hk0 hk1 u]
            by_cases huu' : u = u'
            · subst u'
              have hfu : F k u u = cobIdQ := by simp only [hF_oth k hk0 hk1, ↓reduceIte]
              rw [hfu]
              simp only [↓reduceIte]
              exact hIdSelf _ (qOf T_pre k u) m (h_obj_bip T_pre hPre_pre k u hu)
            · have hf0 : F k u u' = (fun _ => 0) := by simp only [hF_oth k hk0 hk1, huu', ↓reduceIte]
              rw [hf0]
              simp only [huu', ↓reduceIte]
              exact h_comp_zero_right _ _ _ _ m
          · intro i _ hne
            have hne' : u ≠ i := hne.symm
            have hg0 : G k u i = (fun _ => 0) := by simp only [hG_oth k hk0 hk1, hne', ↓reduceIte]
            rw [hg0]
            exact h_comp_zero_left _ _ _ _ m
        rw [hGF, sub_self]

  exact ⟨hValid_post, hValid_pre, F, G, H, K,
    hF_deg, hG_deg, hH_deg, hK_deg, hF_chain, hG_chain, hH_htpy, hK_htpy⟩


theorem kh_gaussian_elim_deg5_homotopy : TrieAndFracSpec → BipartiteCobordismSpec → KhHomotopyCatSpec →
    ∀ (B : List ℕ) (col : ℕ → Bool) (T : KhTangleComplex) (h : ℤ),
      ValidTangleComplex B col T →
      TangleHomotopyEquiv B col (khGaussianEliminateDeg5 T h) T :=
by
  intro hTF hCob hCat B col T h hValid
  have hRefl := hCat.2.1
  have hTrans := hCat.2.2.2
  unfold khGaussianEliminateDeg5
  dsimp only
  cases hEarly : ((khGetObjs T h).isEmpty || (khGetObjs T (h + 1)).isEmpty || (khGetDiff T h).isEmpty)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    let oH := khGetObjs T h
    let oH1 := khGetObjs T (h + 1)
    let dH := khGetDiff T h
    let nS := oH.length
    let nT := oH1.length
    let intern := khInternMatchings oH oH1
    let ms := intern.1
    let idL1 := intern.2.1
    let idL2 := intern.2.2
    let mTable := (List.range ms.length).foldl (fun tr i => khTrieSet tr i (ms[i]?)) .empty
    let idH := (List.range nS).foldl (fun tr s => khTrieSet tr s (idL1[s]?)) .empty
    let idH1 := (List.range nT).foldl (fun tr t => khTrieSet tr t (idL2[t]?)) .empty
    let aliveS0 := (List.range nS).foldl (fun tr s => khTrieSet tr s (some true)) .empty
    let aliveT0 := (List.range nT).foldl (fun tr t => khTrieSet tr t (some true)) .empty
    let initTries := dH.foldl (fun (oAcc, iAcc) ((s, t), lc) =>
      if lc.isEmpty then (oAcc, iAcc)
      else (khTrieSet2 oAcc s t (some lc), khTrieSet2 iAcc t s (some lc))) (.empty, .empty)
    let out0 := initTries.1
    let in0 := initTries.2
    let loopRes :=
      khElimLoopFast5 mTable idH idH1 (2 * min nS nT + 4) (List.range nS) aliveS0 aliveT0 out0 in0 .empty
    change TangleHomotopyEquiv B col (khBuildElimSubComplex T h loopRes.1 loopRes.2.1 loopRes.2.2) T

    have h_getD_map : ∀ (xs : List ℕ) (f : ℕ → KhMatching × ℤ) (k : ℕ),
        k < xs.length → (xs.map f).getD k ([], 0) = f (xs.getD k 0) := by
      intro xs f
      induction xs with
      | nil =>
          intro k hk
          simp at hk
      | cons x xs ih =>
          intro k hk
          cases k with
          | zero => rfl
          | succ k =>
              simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
              exact ih k hk

    have h_getD_mem : ∀ (ys : List ℕ) (k : ℕ), k < ys.length → ys.getD k 0 ∈ ys := by
      intro ys
      induction ys with
      | nil =>
          intro k hk
          simp at hk
      | cons y ys ih =>
          intro k hk
          cases k with
          | zero => exact List.mem_cons_self
          | succ k =>
              simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
              exact List.mem_cons_of_mem y (ih k hk)

    have h_filter_erase : ∀ (L : List ℕ) (pred : ℕ → Bool) (x0 : ℕ),
        L.Nodup → x0 ∈ L → pred x0 = true →
        let surv := L.filter pred
        let surv' := L.filter (fun x => if x = x0 then false else pred x)
        ∃ p0 < surv.length,
          surv.getD p0 0 = x0 ∧
          surv'.length + 1 = surv.length ∧
          (∀ i < surv'.length,
            surv'.getD i 0 = surv.getD (embIdx p0 i) 0 ∧
            surv.getD (embIdx p0 i) 0 ≠ x0) := by
      intro L
      induction L with
      | nil =>
          intro _ _ _ hmem _
          cases hmem
      | cons a as ih =>
          intro pred x0 hnd hmem hpred0
          rw [List.nodup_cons] at hnd
          obtain ⟨ha_notin, has_nd⟩ := hnd
          rcases eq_or_ne a x0 with rfl | hne
          · let pred' : ℕ → Bool := fun x => if x = a then false else pred x
            have h_as_eq : as.filter pred' = as.filter pred := by
              apply List.filter_congr
              intro x hx
              have hxa : x ≠ a := fun h => ha_notin (h ▸ hx)
              simp [pred', hxa]
            dsimp only
            change ∃ p0 < ((a :: as).filter pred).length,
              ((a :: as).filter pred).getD p0 0 = a ∧
              ((a :: as).filter pred').length + 1 = ((a :: as).filter pred).length ∧
              (∀ i < ((a :: as).filter pred').length,
                ((a :: as).filter pred').getD i 0 = ((a :: as).filter pred).getD (embIdx p0 i) 0 ∧
                ((a :: as).filter pred).getD (embIdx p0 i) 0 ≠ a)
            have hp'_a : pred' a = false := by simp [pred']
            simp only [List.filter_cons, hpred0, hp'_a, Bool.false_eq_true, ↓reduceIte, h_as_eq]
            refine ⟨0, by simp, rfl, by simp, ?_⟩
            intro i hi
            have hemb0 : embIdx 0 i = i + 1 := by simp [embIdx]
            rw [hemb0]
            have h_in_tl : (as.filter pred).getD i 0 ∈ as.filter pred := h_getD_mem _ i hi
            have h_in_as : (as.filter pred).getD i 0 ∈ as := (List.mem_filter.mp h_in_tl).1
            exact ⟨rfl, fun heq => ha_notin (heq ▸ h_in_as)⟩
          · have hx0_as : x0 ∈ as := by
              rcases List.mem_cons.mp hmem with rfl | hx
              · exact absurd rfl hne
              · exact hx
            obtain ⟨p_as, hp_lt, hp_get, hlen_as, hidx_as⟩ := ih pred x0 has_nd hx0_as hpred0
            let pred' : ℕ → Bool := fun x => if x = x0 then false else pred x
            have hp'_a : pred' a = pred a := by simp [pred', hne]
            dsimp only
            change ∃ p0 < ((a :: as).filter pred).length,
              ((a :: as).filter pred).getD p0 0 = x0 ∧
              ((a :: as).filter pred').length + 1 = ((a :: as).filter pred).length ∧
              (∀ i < ((a :: as).filter pred').length,
                ((a :: as).filter pred').getD i 0 = ((a :: as).filter pred).getD (embIdx p0 i) 0 ∧
                ((a :: as).filter pred).getD (embIdx p0 i) 0 ≠ x0)
            cases hpa : pred a
            · simp only [List.filter_cons, hp'_a, hpa, Bool.false_eq_true, ↓reduceIte]
              exact ⟨p_as, hp_lt, hp_get, hlen_as, hidx_as⟩
            · simp only [List.filter_cons, hp'_a, hpa, ↓reduceIte]
              refine ⟨p_as + 1, by simp; omega, hp_get, congrArg (· + 1) hlen_as, ?_⟩
              intro i hi
              cases i with
              | zero =>
                  have h0 : 0 < p_as + 1 := by omega
                  have hemb0 : embIdx (p_as + 1) 0 = 0 := by simp [embIdx, h0]
                  rw [hemb0]
                  exact ⟨rfl, hne⟩
              | succ i' =>
                  simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
                  have hembS : embIdx (p_as + 1) (i' + 1) = embIdx p_as i' + 1 := by
                    unfold embIdx
                    split_ifs <;> omega
                  rw [hembS]
                  exact hidx_as i' hi

    obtain ⟨⟨hIdH, hIdH1, hInitState, hInitEq⟩, hSubSpec⟩ :=
      kh_elim_subcomplex_and_init_spec hTF hCob hCat B col T h hValid
    have hChain : Relation.ReflTransGen (IsSchurTrieStep B T h) (aliveS0, aliveT0, out0) loopRes :=
      kh_elim_loop_trie_chain hTF hCob B col T h mTable idH idH1
        (2 * min nS nT + 4) (List.range nS) aliveS0 aliveT0 out0 in0
        hValid hIdH hIdH1 hInitState

    have h_walk : ∀ st : KhNatTrie Bool × KhNatTrie Bool × KhNatTrie (KhNatTrie KhCobLinComb),
        Relation.ReflTransGen (IsSchurTrieStep B T h) (aliveS0, aliveT0, out0) st →
        TangleHomotopyEquiv B col (khBuildElimSubComplex T h st.1 st.2.1 st.2.2) T := by
      intro st hRT
      induction hRT with
      | refl =>
          exact hInitEq
      | @tail st_pre st_post _ hStep ih =>
          rcases st_pre with ⟨aliveS, aliveT, outF⟩
          rcases st_post with ⟨aliveS', aliveT', outF'⟩
          dsimp only at ih ⊢
          let T_pre := khBuildElimSubComplex T h aliveS aliveT outF
          let T_post := khBuildElimSubComplex T h aliveS' aliveT' outF'
          have hValid_pre : ValidTangleComplex B col T_pre := ih.1
          obtain ⟨⟨inT₁, hSt₁⟩, ⟨inT₂, hSt₂⟩, s0, t0, phiQ,
            hs0_alive, ht0_alive, hObjPiv, hPhiNe, hPivOut,
            hAliveS', hAliveT', hSchur⟩ := hStep
          obtain ⟨_, hObjsH_pre, hObjsH1_pre, hObjsOth_pre,
            hDiffH_pre, hDiffHm1_pre, hDiffHp1_pre, hDiffOth_pre⟩ :=
            hSubSpec aliveS aliveT outF inT₁ hSt₁
          obtain ⟨hPreValid_post, hObjsH_post, hObjsH1_post, hObjsOth_post,
            hDiffH_post, hDiffHm1_post, hDiffHp1_post, hDiffOth_post⟩ :=
            hSubSpec aliveS' aliveT' outF' inT₂ hSt₂

          let predS : ℕ → Bool := fun s => (khTrieGet aliveS s).getD false
          let predT : ℕ → Bool := fun t => (khTrieGet aliveT t).getD false
          let survS_pre := (List.range nS).filter predS
          let survT_pre := (List.range nT).filter predT
          let survS_post := (List.range nS).filter (fun s => (khTrieGet aliveS' s).getD false)
          let survT_post := (List.range nT).filter (fun t => (khTrieGet aliveT' t).getD false)

          have hs0_lt : s0 < nS := (hSt₁.2.2.1 s0 true hs0_alive).1
          have ht0_lt : t0 < nT := (hSt₁.2.2.2.1 t0 true ht0_alive).1
          have hs0_mem : s0 ∈ List.range nS := List.mem_range.mpr hs0_lt
          have ht0_mem : t0 ∈ List.range nT := List.mem_range.mpr ht0_lt
          have hs0_pred : predS s0 = true := by simp [predS, hs0_alive]
          have ht0_pred : predT t0 = true := by simp [predT, ht0_alive]

          have hSurvS_post_eq :
              survS_post = (List.range nS).filter (fun s => if s = s0 then false else predS s) := by
            apply List.filter_congr
            intro s _
            rw [hAliveS' s]
            split_ifs <;> rfl

          have hSurvT_post_eq :
              survT_post = (List.range nT).filter (fun t => if t = t0 then false else predT t) := by
            apply List.filter_congr
            intro t _
            rw [hAliveT' t]
            split_ifs <;> rfl

          obtain ⟨p0, hp0_lt, hp0_get, hLenS_step, hIdxS⟩ :=
            h_filter_erase (List.range nS) predS s0 List.nodup_range hs0_mem hs0_pred
          obtain ⟨q0, hq0_lt, hq0_get, hLenT_step, hIdxT⟩ :=
            h_filter_erase (List.range nT) predT t0 List.nodup_range ht0_mem ht0_pred
          rw [← hSurvS_post_eq] at hLenS_step hIdxS
          rw [← hSurvT_post_eq] at hLenT_step hIdxT
          change p0 < survS_pre.length at hp0_lt
          change q0 < survT_pre.length at hq0_lt
          change survS_post.length + 1 = survS_pre.length at hLenS_step
          change survT_post.length + 1 = survT_pre.length at hLenT_step

          have hLenPreH : (khGetObjs T_pre h).length = survS_pre.length := by
            rw [hObjsH_pre, List.length_map]
          have hLenPreH1 : (khGetObjs T_pre (h + 1)).length = survT_pre.length := by
            rw [hObjsH1_pre, List.length_map]
          have hLenPostH : (khGetObjs T_post h).length = survS_post.length := by
            rw [hObjsH_post, List.length_map]
          have hLenPostH1 : (khGetObjs T_post (h + 1)).length = survT_post.length := by
            rw [hObjsH1_post, List.length_map]

          have hEmbS_lt : ∀ i < survS_post.length, embIdx p0 i < survS_pre.length := by
            intro i hi
            unfold embIdx
            split_ifs <;> omega
          have hEmbT_lt : ∀ j < survT_post.length, embIdx q0 j < survT_pre.length := by
            intro j hj
            unfold embIdx
            split_ifs <;> omega

          have hStepEq : TangleHomotopyEquiv B col T_post T_pre := by
            apply kh_schur_retract_homotopy_step hCob B col T_post T_pre h p0 q0 phiQ
              hValid_pre hPreValid_post
            · rw [hLenPreH]; exact hp0_lt
            · rw [hLenPreH1]; exact hq0_lt
            · rw [hObjsH_pre, hObjsH1_pre,
                  h_getD_map survS_pre _ p0 hp0_lt,
                  h_getD_map survT_pre _ q0 hq0_lt,
                  hp0_get, hq0_get]
              exact hObjPiv
            · exact hPhiNe
            · intro m
              have hEntry := hDiffH_pre p0 hp0_lt q0 hq0_lt
              change tangleDiffEntry T_pre h p0 q0 = _ at hEntry
              rw [hEntry, hp0_get, hq0_get]
              exact hPivOut m
            · rw [hLenPostH, hLenPreH]; exact hLenS_step
            · intro i hi
              rw [hLenPostH] at hi
              have hi_emb := hEmbS_lt i hi
              change (khGetObjs T_post h).getD i ([], 0) = (khGetObjs T_pre h).getD (embIdx p0 i) ([], 0)
              rw [hObjsH_post, hObjsH_pre,
                  h_getD_map survS_post _ i hi,
                  h_getD_map survS_pre _ (embIdx p0 i) hi_emb,
                  (hIdxS i hi).1]
            · rw [hLenPostH1, hLenPreH1]; exact hLenT_step
            · intro j hj
              rw [hLenPostH1] at hj
              have hj_emb := hEmbT_lt j hj
              change (khGetObjs T_post (h + 1)).getD j ([], 0) = (khGetObjs T_pre (h + 1)).getD (embIdx q0 j) ([], 0)
              rw [hObjsH1_post, hObjsH1_pre,
                  h_getD_map survT_post _ j hj,
                  h_getD_map survT_pre _ (embIdx q0 j) hj_emb,
                  (hIdxT j hj).1]
            · intro a ha1 ha2
              rw [hObjsOth_post a ha1 ha2, hObjsOth_pre a ha1 ha2]
            · intro c hc i hi
              have h_hm1 : khGetObjs T_post (h - 1) = khGetObjs T (h - 1) :=
                hObjsOth_post (h - 1) (by omega) (by omega)
              rw [h_hm1] at hc
              rw [hLenPostH] at hi
              have hi_emb := hEmbS_lt i hi
              change tangleDiffEntry T_post (h - 1) c i = tangleDiffEntry T_pre (h - 1) c (embIdx p0 i)
              rw [hDiffHm1_post c hc i hi, hDiffHm1_pre c hc (embIdx p0 i) hi_emb, (hIdxS i hi).1]
            · intro i hi j hj m
              rw [hLenPostH] at hi
              rw [hLenPostH1] at hj
              have hi_emb := hEmbS_lt i hi
              have hj_emb := hEmbT_lt j hj
              obtain ⟨hSi_eq, hSi_ne⟩ := hIdxS i hi
              obtain ⟨hTj_eq, hTj_ne⟩ := hIdxT j hj
              have hL := hDiffH_post i hi j hj
              have hR_ij := hDiffH_pre (embIdx p0 i) hi_emb (embIdx q0 j) hj_emb
              have hR_iq := hDiffH_pre (embIdx p0 i) hi_emb q0 hq0_lt
              have hR_pj := hDiffH_pre p0 hp0_lt (embIdx q0 j) hj_emb
              change tangleDiffEntry T_post h i j = _ at hL
              change tangleDiffEntry T_pre h (embIdx p0 i) (embIdx q0 j) = _ at hR_ij
              change tangleDiffEntry T_pre h (embIdx p0 i) q0 = _ at hR_iq
              change tangleDiffEntry T_pre h p0 (embIdx q0 j) = _ at hR_pj
              have hM_i : ((khGetObjs T_pre h).getD (embIdx p0 i) ([], 0)).1 =
                  ((khGetObjs T h).getD (survS_pre.getD (embIdx p0 i) 0) ([], 0)).1 := by
                rw [hObjsH_pre, h_getD_map survS_pre _ (embIdx p0 i) hi_emb]
              have hM_p0 : ((khGetObjs T_pre h).getD p0 ([], 0)).1 =
                  ((khGetObjs T h).getD s0 ([], 0)).1 := by
                rw [hObjsH_pre, h_getD_map survS_pre _ p0 hp0_lt, hp0_get]
              have hM_j : ((khGetObjs T_pre (h + 1)).getD (embIdx q0 j) ([], 0)).1 =
                  ((khGetObjs T (h + 1)).getD (survT_pre.getD (embIdx q0 j) 0) ([], 0)).1 := by
                rw [hObjsH1_pre, h_getD_map survT_pre _ (embIdx q0 j) hj_emb]
              rw [hL, hSi_eq, hTj_eq, hR_ij, hR_iq, hR_pj, hp0_get, hq0_get, hM_i, hM_p0, hM_j]
              exact hSchur (survS_pre.getD (embIdx p0 i) 0) (survT_pre.getD (embIdx q0 j) 0) m hSi_ne hTj_ne
            · intro j hj w hw
              have h_hp2 : khGetObjs T_post (h + 2) = khGetObjs T (h + 2) :=
                hObjsOth_post (h + 2) (by omega) (by omega)
              rw [hLenPostH1] at hj
              rw [h_hp2] at hw
              have hj_emb := hEmbT_lt j hj
              change tangleDiffEntry T_post (h + 1) j w = tangleDiffEntry T_pre (h + 1) (embIdx q0 j) w
              rw [hDiffHp1_post j hj w hw, hDiffHp1_pre (embIdx q0 j) hj_emb w hw, (hIdxT j hj).1]
            · intro k hk1 hk2 hk3 a b
              rw [hDiffOth_post k hk1 hk2 hk3 a b, hDiffOth_pre k hk1 hk2 hk3 a b]

          exact hTrans B col T_post T_pre T hStepEq ih

    exact h_walk loopRes hChain
  · simp only [↓reduceIte]
    exact hRefl B col T hValid

