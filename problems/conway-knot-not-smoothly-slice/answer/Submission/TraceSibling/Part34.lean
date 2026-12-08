import ChallengeDeps
import Mathlib
import Submission.TraceSibling.Part32
import Submission.TraceSibling.Part33

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem blue_staple_west_zlift_trajectories (hSimple_Bdet : IsSimplePoly bDetVerts)
    (S_G : Set R3)
    (hDisj_BG : Disjoint (plPolyImage bDetVerts) S_G)
    (hDisj_B_tor : Disjoint (plPolyImage bDetVerts) rbgTorus3)
    (hDisj_G_tor : Disjoint S_G rbgTorus3)
    (hInv : G5OutLiftInvariants S_G) :
    let T_st : Set R3 :=
      convexHull ℝ ({q1024ToR3 (-3300, 300, -108), bStapleCornerPt, q1024ToR3 (300, 300, -76)} : Set R3)
    Relation.ReflTransGen OpenSegSubdivStep bDetVerts bSubVerts ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1,
      IsSimplePoly (lerpVerts bSubVerts bWestVerts s) ∧
      Disjoint (plPolyImage (lerpVerts bSubVerts bWestVerts s)) (westShearMap s '' S_G) ∧
      Disjoint (plPolyImage (lerpVerts bSubVerts bWestVerts s)) rbgTorus3 ∧
      Disjoint (westShearMap s '' S_G) rbgTorus3) ∧
    IsSimplePoly bWestStapleVerts ∧
    plPolyImage bWestStapleVerts ⊆ plPolyImage bWestVerts ∪ T_st ∧
    Disjoint T_st (westShearMap 1 '' S_G) ∧
    (∀ avoid_extra : Set R3, Disjoint T_st avoid_extra →
      AvoidElementaryExpand (rbgTorus3 ∪ avoid_extra) bWestVerts bWestStapleVerts) ∧
    (∀ lam ∈ Set.Icc (0 : ℝ) 1,
      IsSimplePoly (lerpVerts bWestStapleVerts bHighVerts lam) ∧
      Disjoint (plPolyImage (lerpVerts bWestStapleVerts bHighVerts lam))
        ((zLiftMap lam ∘ westShearMap 1) '' S_G) ∧
      Disjoint (plPolyImage (lerpVerts bWestStapleVerts bHighVerts lam)) rbgTorus3 ∧
      Disjoint ((zLiftMap lam ∘ westShearMap 1) '' S_G) rbgTorus3) :=
by
  intro T_st
  
  
  
  have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := by
    intro x y z; simp [BraidClosure.mkR3]
  have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := by
    intro x y z; simp [BraidClosure.mkR3]
  have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := by
    intro x y z; simp [BraidClosure.mkR3]
  have hR3_ext : ∀ u v : R3, u 0 = v 0 → u 1 = v 1 → u 2 = v 2 → u = v := by
    intro u v h0 h1 h2
    ext i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hComb0 : ∀ (α : ℝ) (u v : R3), ((1 - α) • u + α • v) 0 = (1 - α) * u 0 + α * v 0 := by
    intro α u v; simp
  have hComb1 : ∀ (α : ℝ) (u v : R3), ((1 - α) • u + α • v) 1 = (1 - α) * u 1 + α * v 1 := by
    intro α u v; simp
  have hComb2 : ∀ (α : ℝ) (u v : R3), ((1 - α) • u + α • v) 2 = (1 - α) * u 2 + α * v 2 := by
    intro α u v; simp
  have hQ5_0 : ∀ q : ℤ × ℤ × ℤ, (q599040ToR3 q) 0 = (q.1 : ℝ) / 599040 :=
    fun q => hMk0 _ _ _
  have hQ5_1 : ∀ q : ℤ × ℤ × ℤ, (q599040ToR3 q) 1 = (q.2.1 : ℝ) / 599040 :=
    fun q => hMk1 _ _ _
  have hQ5_2 : ∀ q : ℤ × ℤ × ℤ, (q599040ToR3 q) 2 = (q.2.2 : ℝ) / 599040 :=
    fun q => hMk2 _ _ _
  have hQ1024_eq : ∀ q : ℤ × ℤ × ℤ,
      q599040ToR3 (585 * q.1, 585 * q.2.1, 585 * q.2.2) = q1024ToR3 q := by
    intro q
    apply hR3_ext <;> simp only [q599040ToR3, q1024ToR3, hMk0, hMk1, hMk2] <;> push_cast <;> ring
  have hMapTake : ∀ {α β : Type} (f : α → β) (k : ℕ) (L : List α),
      (L.take k).map f = (L.map f).take k := by
    intro α β f k
    induction k with
    | zero => intro L; rfl
    | succ k ih =>
        intro L; cases L with
        | nil => rfl
        | cons x xs => simp only [List.take_succ_cons, List.map_cons, ih xs]
  have hMapDrop : ∀ {α β : Type} (f : α → β) (k : ℕ) (L : List α),
      (L.drop k).map f = (L.map f).drop k := by
    intro α β f k
    induction k with
    | zero => intro L; rfl
    | succ k ih =>
        intro L; cases L with
        | nil => rfl
        | cons x xs => simp only [List.drop_succ_cons, List.map_cons, ih xs]
  have hGetElem_eq_getD0 : ∀ (V : List R3) (k : ℕ) (hk : k < V.length),
      V[k]'hk = V.getD k 0 :=
    fun V k hk => (List.getD_eq_getElem V 0 hk).symm
  have hMap599_getD : ∀ (Q : List (ℤ × ℤ × ℤ)) (k : ℕ), k < Q.length →
      (Q.map q599040ToR3).getD k 0 = q599040ToR3 (Q.getD k (0, 0, 0)) := by
    intro Q k hk
    rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getD_eq_getElem _ _ hk, List.getElem_map]
  have hConv_lt : ∀ {t a b c : ℝ}, 0 ≤ t → t ≤ 1 → a < c → b < c → (1 - t) * a + t * b < c := by
    intro t a b c ht0 ht1 ha hb
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · linarith
    · nlinarith [mul_pos ht_pos (sub_pos.mpr hb)]
  have hConv_gt : ∀ {t a b c : ℝ}, 0 ≤ t → t ≤ 1 → c < a → c < b → c < (1 - t) * a + t * b := by
    intro t a b c ht0 ht1 ha hb
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · linarith
    · nlinarith [mul_pos ht_pos (sub_pos.mpr hb)]
  have hConv_le : ∀ {t a b c : ℝ}, 0 ≤ t → t ≤ 1 → a ≤ c → b ≤ c → (1 - t) * a + t * b ≤ c := by
    intro t a b c ht0 ht1 ha hb; nlinarith
  have hConv_ge : ∀ {t a b c : ℝ}, 0 ≤ t → t ≤ 1 → c ≤ a → c ≤ b → c ≤ (1 - t) * a + t * b := by
    intro t a b c ht0 ht1 ha hb; nlinarith
  have hScale_lt : ∀ {m k : ℤ} {c : ℝ}, m < k → (k : ℝ) / 599040 = c → (m : ℝ) / 599040 < c := by
    intro m k c hmk hc; subst hc
    have hm : (m : ℝ) < (k : ℝ) := by exact_mod_cast hmk
    linarith
  have hScale_gt : ∀ {m k : ℤ} {c : ℝ}, k < m → (k : ℝ) / 599040 = c → c < (m : ℝ) / 599040 := by
    intro m k c hkm hc; subst hc
    have hm : (k : ℝ) < (m : ℝ) := by exact_mod_cast hkm
    linarith
  have hScale_le : ∀ {m k : ℤ} {c : ℝ}, m ≤ k → (k : ℝ) / 599040 = c → (m : ℝ) / 599040 ≤ c := by
    intro m k c hmk hc; subst hc
    have hm : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk
    linarith
  have hScale_ge : ∀ {m k : ℤ} {c : ℝ}, k ≤ m → (k : ℝ) / 599040 = c → c ≤ (m : ℝ) / 599040 := by
    intro m k c hkm hc; subst hc
    have hm : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
    linarith
  have hOut_contrad : ∀ {x y : ℝ}, x ^ 2 + y ^ 2 ≤ (9 / 8 : ℝ) ^ 2 → x ≤ (-1200 / 1024 : ℝ) → False := by
    intro x y hout hx; nlinarith [sq_nonneg y]
  have hOut_abs : ∀ {x y : ℝ}, x ^ 2 + y ^ 2 ≤ (9 / 8 : ℝ) ^ 2 →
      (1160 / 1024 : ℝ) ≤ max |x| |y| → False := by
    intro x y hout hmax
    rcases le_max_iff.mp hmax with h0 | h1
    · have hsq : (1160 / 1024 : ℝ) ^ 2 ≤ |x| ^ 2 := by nlinarith [abs_nonneg x]
      rw [sq_abs] at hsq; nlinarith [sq_nonneg y]
    · have hsq : (1160 / 1024 : ℝ) ^ 2 ≤ |y| ^ 2 := by nlinarith [abs_nonneg y]
      rw [sq_abs] at hsq; nlinarith [sq_nonneg x]
  have hLerp_one : ∀ (U₀ U₁ : List R3), U₁.length = U₀.length → lerpVerts U₀ U₁ 1 = U₁ := by
    intro U₀
    induction U₀ with
    | nil =>
        intro U₁ hL; cases U₁ with
        | nil => rfl
        | cons _ _ => simp at hL
    | cons a as ih =>
        intro U₁ hL; cases U₁ with
        | nil => simp at hL
        | cons b bs =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hL
            change ((1 - (1 : ℝ)) • a + (1 : ℝ) • b) :: lerpVerts as bs 1 = b :: bs
            rw [sub_self, zero_smul, one_smul, zero_add, ih bs hL]

  
  
  
  have hPlCurveTools : ∀ (V : List R3), 3 ≤ V.length →
      plPolyImage V = plEdgeUnion V ∧ (IsSimplePoly V ↔ SegmentSimple V) := by
    intro V hLen
    set n : ℕ := V.length
    have hn_ne : n ≠ 0 := by omega
    have hn_pos : 0 < n := by omega
    have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have hModShiftInj : ∀ {a b : ℕ}, a < n → b < n → (a + 1) % n = (b + 1) % n → a = b := by
      intro a b ha hb heq
      by_cases ha1 : a + 1 < n <;> by_cases hb1 : b + 1 < n
      · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at heq; omega
      · have hb_eq : b + 1 = n := by omega
        rw [Nat.mod_eq_of_lt ha1, hb_eq, Nat.mod_self] at heq; omega
      · have ha_eq : a + 1 = n := by omega
        rw [ha_eq, Nat.mod_self, Nat.mod_eq_of_lt hb1] at heq; omega
      · omega
    have hModSuccNe : ∀ {a : ℕ}, a < n → (a + 1) % n ≠ a := by
      intro a ha
      by_cases ha1 : a + 1 < n
      · rw [Nat.mod_eq_of_lt ha1]; omega
      · have ha_eq : a + 1 = n := by omega
        rw [ha_eq, Nat.mod_self]; omega
    have hModAdd2Ne : ∀ {a : ℕ}, a < n → (a + 2) % n ≠ a := by
      intro a ha
      by_cases ha2 : a + 2 < n
      · rw [Nat.mod_eq_of_lt ha2]; omega
      · have hle : a + 2 = n ∨ a + 2 = 1 + n := by omega
        rcases hle with h0 | h1
        · rw [h0, Nat.mod_self]; omega
        · rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    have hFloorAdd : ∀ (k : ℕ) {α : ℝ}, α ∈ Set.Ico (0 : ℝ) 1 →
        Int.floor ((k : ℝ) + α) = (k : ℤ) := by
      intro k α ⟨hα0, hα1⟩
      exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hUniqueDecomp : ∀ {k₁ k₂ : ℕ} {α₁ α₂ : ℝ},
        α₁ ∈ Set.Ico (0 : ℝ) 1 → α₂ ∈ Set.Ico (0 : ℝ) 1 →
        (k₁ : ℝ) + α₁ = (k₂ : ℝ) + α₂ → k₁ = k₂ ∧ α₁ = α₂ := by
      intro k₁ k₂ α₁ α₂ h1 h2 heq
      have hf : Int.floor ((k₁ : ℝ) + α₁) = Int.floor ((k₂ : ℝ) + α₂) := congrArg Int.floor heq
      rw [hFloorAdd k₁ h1, hFloorAdd k₂ h2] at hf
      have hk : k₁ = k₂ := Int.ofNat.inj hf
      subst hk
      exact ⟨rfl, by linarith⟩
    have hEval : ∀ (k : ℕ) (hk : k < n) {α : ℝ}, α ∈ Set.Ico (0 : ℝ) 1 →
        (k : ℝ) + α ∈ Set.Ico (0 : ℝ) (n : ℝ) ∧
        plCurve V ((k : ℝ) + α) =
          (1 - α) • (V[k]'hk) + α • (V[(k + 1) % n]'(Nat.mod_lt _ hn_pos)) := by
      intro k hk α hα
      obtain ⟨hα0, hα1⟩ := hα
      have hk1_le : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show k + 1 ≤ n by omega)
      have ht0 : 0 ≤ (k : ℝ) + α := by positivity
      have htn : (k : ℝ) + α < (n : ℝ) := by linarith
      refine ⟨⟨ht0, htn⟩, ?_⟩
      have hdiv0 : Int.floor (((k : ℝ) + α) / (n : ℝ)) = 0 := by
        refine Int.floor_eq_iff.mpr ⟨by rw [Int.cast_zero]; exact div_nonneg ht0 (le_of_lt hnR_pos), ?_⟩
        rw [Int.cast_zero, zero_add, div_lt_one hnR_pos]
        exact htn
      have hs_eq : ((k : ℝ) + α) - (n : ℝ) * (Int.floor (((k : ℝ) + α) / (n : ℝ)) : ℝ) =
          (k : ℝ) + α := by rw [hdiv0]; simp
      have htoNat : (Int.floor ((k : ℝ) + α)).toNat = k := by
        rw [hFloorAdd k ⟨hα0, hα1⟩, Int.toNat_natCast]
      have hkmod : k % n = k := Nat.mod_eq_of_lt hk
      unfold plCurve
      simp only [show V.length = n from rfl, hn_ne, ↓reduceDIte, hs_eq, htoNat, add_sub_cancel_left, hkmod]
    have hDecomp : ∀ t ∈ Set.Ico (0 : ℝ) (n : ℝ),
        ∃ (k : ℕ) (hk : k < n) (α : ℝ), α ∈ Set.Ico (0 : ℝ) 1 ∧ t = (k : ℝ) + α := by
      intro t ⟨ht0, htn⟩
      let k := (Int.floor t).toNat
      have hfl0 : 0 ≤ Int.floor t := Int.floor_nonneg.mpr ht0
      have hfl_lt : Int.floor t < (n : ℤ) := Int.floor_lt.mpr htn
      have hkZ : (k : ℤ) = Int.floor t := Int.toNat_of_nonneg hfl0
      have hk : k < n := by omega
      have hkR : (k : ℝ) = (Int.floor t : ℝ) := by exact_mod_cast hkZ
      refine ⟨k, hk, t - (k : ℝ), ⟨?_, ?_⟩, by ring⟩
      · rw [hkR]; have := Int.floor_le t; linarith
      · rw [hkR]; have := Int.lt_floor_add_one t; linarith
    have hParamEdge : ∀ (i : Fin n) {α : ℝ}, α ∈ Set.Icc (0 : ℝ) 1 →
        let t := if α < 1 then (i.val : ℝ) + α else (((i.val + 1) % n : ℕ) : ℝ)
        t ∈ Set.Ico (0 : ℝ) (n : ℝ) ∧
        plCurve V t = (1 - α) • (V[i.val]'i.isLt) + α • (V[(i.val + 1) % n]'(Nat.mod_lt _ hn_pos)) := by
      intro i α ⟨hα0, hα1⟩
      dsimp only
      split_ifs with hlt
      · exact hEval i.val i.isLt ⟨hα0, hlt⟩
      · have hα_eq : α = 1 := by linarith
        subst hα_eq
        have hj : (i.val + 1) % n < n := Nat.mod_lt _ hn_pos
        obtain ⟨hmem, hev⟩ := hEval ((i.val + 1) % n) hj (α := 0) ⟨le_rfl, zero_lt_one⟩
        simp only [add_zero, zero_add, sub_zero, one_smul, zero_smul, sub_self] at hmem hev ⊢
        exact ⟨hmem, hev⟩
    have hImgEq : plPolyImage V = plEdgeUnion V := by
      apply Set.Subset.antisymm
      · rintro _ ⟨t, ht, rfl⟩
        obtain ⟨k, hk, α, ⟨hα0, hα1⟩, rfl⟩ := hDecomp t ht
        rw [(hEval k hk ⟨hα0, hα1⟩).2]
        refine Set.mem_iUnion.mpr ⟨⟨k, hk⟩, ?_⟩
        dsimp
        rw [segment_eq_image]
        exact ⟨α, ⟨hα0, le_of_lt hα1⟩, rfl⟩
      · intro x hx
        rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
        rw [segment_eq_image] at hxi
        rcases hxi with ⟨α, hα, rfl⟩
        obtain ⟨hmem, hev⟩ := hParamEdge i hα
        exact ⟨_, hmem, hev⟩
    refine ⟨hImgEq, ?_⟩
    constructor
    · intro ⟨_, hInj⟩
      have hEdgeEqClass : ∀ (i j : Fin n) {α β : ℝ},
          α ∈ Set.Icc (0 : ℝ) 1 → β ∈ Set.Icc (0 : ℝ) 1 →
          (1 - α) • (V[i.val]'i.isLt) + α • (V[(i.val + 1) % n]'(Nat.mod_lt _ hn_pos)) =
          (1 - β) • (V[j.val]'j.isLt) + β • (V[(j.val + 1) % n]'(Nat.mod_lt _ hn_pos)) →
          (i.val = j.val ∧ α = β) ∨
          ((i.val + 1) % n = j.val ∧ α = 1 ∧ β = 0) ∨
          ((j.val + 1) % n = i.val ∧ α = 0 ∧ β = 1) := by
        intro i j α β hα hβ heq
        obtain ⟨hmem1, hev1⟩ := hParamEdge i hα
        obtain ⟨hmem2, hev2⟩ := hParamEdge j hβ
        have hteq : (if α < 1 then (i.val : ℝ) + α else (((i.val + 1) % n : ℕ) : ℝ)) =
            (if β < 1 then (j.val : ℝ) + β else (((j.val + 1) % n : ℕ) : ℝ)) :=
          hInj _ hmem1 _ hmem2 (by rw [hev1, hev2, heq])
        by_cases hα_lt : α < 1 <;> by_cases hβ_lt : β < 1
        · simp only [hα_lt, hβ_lt, ↓reduceIte] at hteq
          exact Or.inl (hUniqueDecomp ⟨hα.1, hα_lt⟩ ⟨hβ.1, hβ_lt⟩ hteq)
        · have hβ1 : β = 1 := by linarith [hβ.2]
          simp only [hα_lt, hβ_lt, ↓reduceIte] at hteq
          have hteq' : (i.val : ℝ) + α = (((j.val + 1) % n : ℕ) : ℝ) + 0 := by linarith
          obtain ⟨hik, hα0⟩ := hUniqueDecomp ⟨hα.1, hα_lt⟩ ⟨le_rfl, zero_lt_one⟩ hteq'
          exact Or.inr (Or.inr ⟨hik.symm, hα0, hβ1⟩)
        · have hα1 : α = 1 := by linarith [hα.2]
          simp only [hα_lt, hβ_lt, ↓reduceIte] at hteq
          have hteq' : (((i.val + 1) % n : ℕ) : ℝ) + 0 = (j.val : ℝ) + β := by linarith
          obtain ⟨hik, hβ0⟩ := hUniqueDecomp ⟨le_rfl, zero_lt_one⟩ ⟨hβ.1, hβ_lt⟩ hteq'
          exact Or.inr (Or.inl ⟨hik, hα1, hβ0.symm⟩)
        · have hα1 : α = 1 := by linarith [hα.2]
          have hβ1 : β = 1 := by linarith [hβ.2]
          simp only [hα_lt, hβ_lt, ↓reduceIte] at hteq
          have hmod_eq : (i.val + 1) % n = (j.val + 1) % n := by exact_mod_cast hteq
          exact Or.inl ⟨hModShiftInj i.isLt j.isLt hmod_eq, by rw [hα1, hβ1]⟩
      refine ⟨hLen, ?_, ?_, ?_⟩
      · intro i heq
        have h01 : (1 - (0 : ℝ)) • (V[i.val]'i.isLt) + (0 : ℝ) • (V[(i.val + 1) % n]'(Nat.mod_lt _ hn_pos)) =
            (1 - (1 : ℝ)) • (V[i.val]'i.isLt) + (1 : ℝ) • (V[(i.val + 1) % n]'(Nat.mod_lt _ hn_pos)) := by
          simpa using heq
        rcases hEdgeEqClass i i ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h01 with
          ⟨_, hcon⟩ | ⟨_, hcon, _⟩ | ⟨hmod, _, _⟩
        · norm_num at hcon
        · norm_num at hcon
        · exact hModSuccNe i.isLt hmod
      · intro i x ⟨hx1, hx2⟩
        rw [segment_eq_image] at hx1 hx2
        rcases hx1 with ⟨α, hα, rfl⟩
        rcases hx2 with ⟨β, hβ, heq⟩
        dsimp only at heq ⊢
        let j : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ hn_pos⟩
        have hj_next : (j.val + 1) % n = (i.val + 2) % n := Nat.mod_add_mod _ _ _
        have heq' : (1 - α) • (V[i.val]'i.isLt) + α • (V[(i.val + 1) % n]'(Nat.mod_lt _ hn_pos)) =
            (1 - β) • (V[j.val]'j.isLt) + β • (V[(j.val + 1) % n]'(Nat.mod_lt _ hn_pos)) := by
          simpa only [j, hj_next] using heq.symm
        rcases hEdgeEqClass i j hα hβ heq' with ⟨hij, _⟩ | ⟨_, hα1, _⟩ | ⟨hji, _, _⟩
        · exact absurd hij.symm (hModSuccNe i.isLt)
        · subst hα1; simp
        · rw [hj_next] at hji
          exact absurd hji (hModAdd2Ne i.isLt)
      · intro i j hij hij1 hji1
        rw [Set.disjoint_left]
        intro x hx1 hx2
        rw [segment_eq_image] at hx1 hx2
        rcases hx1 with ⟨α, hα, rfl⟩
        rcases hx2 with ⟨β, hβ, heq⟩
        dsimp only at heq
        rcases hEdgeEqClass i j hα hβ heq.symm with ⟨heqi, _⟩ | ⟨h1, _, _⟩ | ⟨h2, _, _⟩
        · exact hij heqi
        · exact hij1 h1
        · exact hji1 h2
    · intro ⟨_, hNe, hAdj, hDisj⟩
      refine ⟨hLen, ?_⟩
      have hAffInj : ∀ (k : ℕ) (hk : k < n) {α β : ℝ},
          (1 - α) • (V[k]'hk) + α • (V[(k + 1) % n]'(Nat.mod_lt _ hn_pos)) =
          (1 - β) • (V[k]'hk) + β • (V[(k + 1) % n]'(Nat.mod_lt _ hn_pos)) → α = β := by
        intro k hk α β heq
        have hdiff : (α - β) • ((V[(k + 1) % n]'(Nat.mod_lt _ hn_pos)) - (V[k]'hk)) = 0 := by
          have h0 := sub_eq_zero.mpr heq
          have halg : ((1 - α) • (V[k]'hk) + α • (V[(k + 1) % n]'(Nat.mod_lt _ hn_pos))) -
              ((1 - β) • (V[k]'hk) + β • (V[(k + 1) % n]'(Nat.mod_lt _ hn_pos))) =
              (α - β) • ((V[(k + 1) % n]'(Nat.mod_lt _ hn_pos)) - (V[k]'hk)) := by
            apply hR3_ext <;> simp <;> ring
          rwa [halg] at h0
        rcases smul_eq_zero.mp hdiff with hαβ | hsub
        · linarith
        · exact absurd (sub_eq_zero.mp hsub).symm (hNe ⟨k, hk⟩)
      intro s hs t ht heq
      obtain ⟨i, hi, α, hα, rfl⟩ := hDecomp s hs
      obtain ⟨j, hj, β, hβ, rfl⟩ := hDecomp t ht
      rw [(hEval i hi hα).2, (hEval j hj hβ).2] at heq
      have hx_i : (1 - α) • (V[i]'hi) + α • (V[(i + 1) % n]'(Nat.mod_lt _ hn_pos)) ∈
          segment ℝ (V[i]'hi) (V[(i + 1) % n]'(Nat.mod_lt _ hn_pos)) := by
        rw [segment_eq_image]; exact ⟨α, ⟨hα.1, le_of_lt hα.2⟩, rfl⟩
      have hx_j : (1 - α) • (V[i]'hi) + α • (V[(i + 1) % n]'(Nat.mod_lt _ hn_pos)) ∈
          segment ℝ (V[j]'hj) (V[(j + 1) % n]'(Nat.mod_lt _ hn_pos)) := by
        rw [heq, segment_eq_image]; exact ⟨β, ⟨hβ.1, le_of_lt hβ.2⟩, rfl⟩
      by_cases hij : i = j
      · subst hij
        rw [hAffInj i hi heq]
      · by_cases hij1 : (i + 1) % n = j
        · subst hij1
          have hadj_i := hAdj ⟨i, hi⟩
          dsimp at hadj_i
          have hm2 : ((i + 1) % n + 1) % n = (i + 2) % n := Nat.mod_add_mod _ _ _
          simp only [hm2] at hx_j
          have hx_eq : (1 - α) • (V[i]'hi) + α • (V[(i + 1) % n]'(Nat.mod_lt _ hn_pos)) =
              (1 - (1 : ℝ)) • (V[i]'hi) + (1 : ℝ) • (V[(i + 1) % n]'(Nat.mod_lt _ hn_pos)) := by
            simpa using (Set.mem_singleton_iff.mp (hadj_i ⟨hx_i, hx_j⟩))
          have hα1 := hAffInj i hi hx_eq
          linarith [hα.2]
        · by_cases hji1 : (j + 1) % n = i
          · subst hji1
            have hadj_j := hAdj ⟨j, hj⟩
            dsimp at hadj_j
            have hm2 : ((j + 1) % n + 1) % n = (j + 2) % n := Nat.mod_add_mod _ _ _
            simp only [hm2] at hx_i hx_j heq
            have hx_eq : (1 - β) • (V[j]'hj) + β • (V[(j + 1) % n]'(Nat.mod_lt _ hn_pos)) =
                (1 - (1 : ℝ)) • (V[j]'hj) + (1 : ℝ) • (V[(j + 1) % n]'(Nat.mod_lt _ hn_pos)) := by
              rw [← heq]
              simpa using (Set.mem_singleton_iff.mp (hadj_j ⟨hx_j, hx_i⟩))
            have hβ1 := hAffInj j hj hx_eq
            linarith [hβ.2]
          · exact False.elim (Set.disjoint_left.mp
              (hDisj ⟨i, hi⟩ ⟨j, hj⟩ hij hij1 hji1) hx_i hx_j)

  have hCyclicStep : ∀ (v : R3) (vs : List R3),
      SegmentSimple (v :: vs) →
      SegmentSimple (vs ++ [v]) ∧ plEdgeUnion (vs ++ [v]) = plEdgeUnion (v :: vs) := by
    intro v vs hS
    set V₁ : List R3 := v :: vs
    set V₂ : List R3 := vs ++ [v]
    have hLen1 : V₁.length = vs.length + 1 := rfl
    have hLen2 : V₂.length = vs.length + 1 := by simp [V₂]
    have hn3 : 3 ≤ V₁.length := hS.1
    have hn_pos : 0 < V₁.length := by omega
    have hV2_get : ∀ (k : ℕ) (hk : k < V₂.length),
        V₂[k]'hk = V₁[(k + 1) % V₁.length]'(Nat.mod_lt _ hn_pos) := by
      intro k hk
      by_cases hlt : k < vs.length
      · have hk1 : k + 1 < V₁.length := by omega
        have hmod : (k + 1) % V₁.length = k + 1 := Nat.mod_eq_of_lt hk1
        simp only [V₂, V₁, List.getElem_append_left hlt, hmod, List.getElem_cons_succ]
      · have hkeq : k = vs.length := by omega
        subst hkeq
        have hmod : (vs.length + 1) % V₁.length = 0 := by rw [← hLen1, Nat.mod_self]
        simp only [V₂, V₁, List.getElem_append_right (le_refl _), Nat.sub_self,
          hmod, List.getElem_cons_zero]
    have hV2_edge : ∀ (k : ℕ) (hk : k < V₂.length),
        segment ℝ (V₂[k]'hk) (V₂[(k + 1) % V₂.length]'(Nat.mod_lt _ (by omega))) =
        segment ℝ (V₁[(k + 1) % V₁.length]'(Nat.mod_lt _ hn_pos))
          (V₁[((k + 1) % V₁.length + 1) % V₁.length]'(Nat.mod_lt _ hn_pos)) := by
      intro k hk
      have hlen_eq : V₂.length = V₁.length := by omega
      have hmod2 : ((k + 1) % V₂.length + 1) % V₁.length =
          ((k + 1) % V₁.length + 1) % V₁.length := by rw [hlen_eq]
      rw [hV2_get k hk, hV2_get ((k + 1) % V₂.length) (Nat.mod_lt _ (by omega))]
      simp only [hmod2]
    have hUnion : plEdgeUnion V₂ = plEdgeUnion V₁ := by
      ext x
      simp only [plEdgeUnion, Set.mem_iUnion]
      constructor
      · rintro ⟨⟨i_val, hi_lt⟩, hx⟩
        dsimp at hx
        rw [hV2_edge i_val hi_lt] at hx
        exact ⟨⟨(i_val + 1) % V₁.length, Nat.mod_lt _ hn_pos⟩, hx⟩
      · rintro ⟨⟨j_val, hj_lt⟩, hx⟩
        dsimp at hx
        let i_val := (j_val + V₁.length - 1) % V₁.length
        have hi : i_val < V₂.length := by
          have : i_val < V₁.length := Nat.mod_lt _ hn_pos
          omega
        have h_inv : (i_val + 1) % V₁.length = j_val := by
          dsimp [i_val]
          rw [Nat.mod_add_mod]
          have h1 : j_val + V₁.length - 1 + 1 = j_val + V₁.length := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]
        refine ⟨⟨i_val, hi⟩, ?_⟩
        dsimp
        rw [hV2_edge i_val hi]
        simpa only [h_inv] using hx
    refine ⟨⟨by omega, ?_, ?_, ?_⟩, hUnion⟩
    · intro ⟨i_val, hi_lt⟩
      dsimp
      rw [hV2_get i_val hi_lt, hV2_get ((i_val + 1) % V₂.length) (Nat.mod_lt _ (by omega))]
      have hlen_eq : V₂.length = V₁.length := by omega
      have hmod_eq : ((i_val + 1) % V₂.length + 1) % V₁.length =
          ((i_val + 1) % V₁.length + 1) % V₁.length := by rw [hlen_eq]
      have hne := hS.2.1 ⟨(i_val + 1) % V₁.length, Nat.mod_lt _ hn_pos⟩
      dsimp at hne
      simpa only [hmod_eq] using hne
    · intro ⟨i_val, hi_lt⟩
      dsimp
      have hlen_eq : V₂.length = V₁.length := by omega
      let i' : Fin V₁.length := ⟨(i_val + 1) % V₁.length, Nat.mod_lt _ hn_pos⟩
      have hadj := hS.2.2.1 i'
      dsimp [i'] at hadj
      rw [hV2_get i_val hi_lt,
          hV2_get ((i_val + 1) % V₂.length) (Nat.mod_lt _ (by omega)),
          hV2_get ((i_val + 2) % V₂.length) (Nat.mod_lt _ (by omega))]
      have hm1 : ((i_val + 1) % V₂.length + 1) % V₁.length =
          ((i_val + 1) % V₁.length + 1) % V₁.length := by rw [hlen_eq]
      have hm2 : ((i_val + 2) % V₂.length + 1) % V₁.length =
          ((i_val + 1) % V₁.length + 2) % V₁.length := by
        rw [hlen_eq, Nat.mod_add_mod, Nat.mod_add_mod]
      simpa only [hm1, hm2] using hadj
    · intro ⟨i_val, hi_lt⟩ ⟨j_val, hj_lt⟩ hij hij1 hji1
      dsimp at hij hij1 hji1 ⊢
      have hlen_eq : V₂.length = V₁.length := by omega
      rw [hV2_edge i_val hi_lt, hV2_edge j_val hj_lt]
      let i' : Fin V₁.length := ⟨(i_val + 1) % V₁.length, Nat.mod_lt _ hn_pos⟩
      let j' : Fin V₁.length := ⟨(j_val + 1) % V₁.length, Nat.mod_lt _ hn_pos⟩
      have h_shift_inj : ∀ {a b : ℕ}, a < V₁.length → b < V₁.length →
          (a + 1) % V₁.length = (b + 1) % V₁.length → a = b := by
        intro a b ha hb heq
        by_cases ha1 : a + 1 < V₁.length <;> by_cases hb1 : b + 1 < V₁.length
        · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at heq; omega
        · have hb_eq : b + 1 = V₁.length := by omega
          rw [Nat.mod_eq_of_lt ha1, hb_eq, Nat.mod_self] at heq; omega
        · have ha_eq : a + 1 = V₁.length := by omega
          rw [ha_eq, Nat.mod_self, Nat.mod_eq_of_lt hb1] at heq; omega
        · omega
      apply hS.2.2.2 i' j'
      · intro h; apply hij; exact h_shift_inj (by omega) (by omega) h
      · intro h; apply hij1
        rw [hlen_eq]
        have h' : (((i_val + 1) % V₁.length) + 1) % V₁.length = (j_val + 1) % V₁.length := h
        exact h_shift_inj (Nat.mod_lt _ hn_pos) (by omega) h'
      · intro h; apply hji1
        rw [hlen_eq]
        have h' : (((j_val + 1) % V₁.length) + 1) % V₁.length = (i_val + 1) % V₁.length := h
        exact h_shift_inj (Nat.mod_lt _ hn_pos) (by omega) h'

  have hAppendSwap : ∀ (L_a L_b : List R3),
      SegmentSimple (L_a ++ L_b) →
      SegmentSimple (L_b ++ L_a) ∧ plEdgeUnion (L_b ++ L_a) = plEdgeUnion (L_a ++ L_b) := by
    intro L_a
    induction L_a with
    | nil =>
        intro L_b hS
        dsimp only [List.nil_append] at hS ⊢
        rw [List.append_nil]
        exact ⟨hS, rfl⟩
    | cons v as ih =>
        intro L_b hS
        rw [List.cons_append] at hS
        obtain ⟨hS1, hU1⟩ := hCyclicStep v (as ++ L_b) hS
        rw [List.append_assoc] at hS1 hU1
        obtain ⟨hS2, hU2⟩ := ih (L_b ++ [v]) hS1
        rw [List.append_assoc] at hS2 hU2
        exact ⟨hS2, hU2.trans hU1⟩

  
  have hHeadReplace : ∀ (A B C : R3) (R : List R3) (K : Set R3),
      SegmentSimple (A :: C :: R) →
      A ≠ B → B ≠ C →
      segment ℝ A B ⊆ K → segment ℝ B C ⊆ K →
      segment ℝ A B ∩ segment ℝ B C ⊆ {B} →
      C ∉ segment ℝ A B → A ∉ segment ℝ B C →
      plEdgeUnion (A :: C :: R) ∩ K ⊆ segment ℝ A C →
      SegmentSimple (A :: B :: C :: R) ∧
      plEdgeUnion (A :: B :: C :: R) ⊆ plEdgeUnion (A :: C :: R) ∪ K ∧
      (segment ℝ A B ∪ segment ℝ B C = segment ℝ A C →
        plEdgeUnion (A :: B :: C :: R) = plEdgeUnion (A :: C :: R)) := by
    intro A B C R K hS₁ hAB_ne hBC_ne hAB_K hBC_K hAB_BC hC_not_AB hA_not_BC hCap
    set W₁ : List R3 := A :: C :: R
    set W₂ : List R3 := A :: B :: C :: R
    have hLen1 : W₁.length = R.length + 2 := rfl
    have hLen2 : W₂.length = R.length + 3 := rfl
    have hn1 : 3 ≤ W₁.length := hS₁.1
    have hR_pos : 1 ≤ R.length := by omega
    have hn2 : 4 ≤ W₂.length := by omega
    have hW1_0 : W₁[0]'(by omega) = A := rfl
    have hW1_1 : W₁[1]'(by omega) = C := rfl
    have hW2_0 : W₂[0]'(by omega) = A := rfl
    have hW2_1 : W₂[1]'(by omega) = B := rfl
    have hW2_2 : W₂[2]'(by omega) = C := rfl
    have hShift_get : ∀ (k : ℕ) (hk : 1 ≤ k) (hk_lt : k < W₁.length),
        W₂[k + 1]'(by omega) = W₁[k]'hk_lt := by
      intro k hk hk_lt
      cases k with
      | zero => omega
      | succ m => rfl
    have hShift_next : ∀ (k : ℕ) (hk : 1 ≤ k) (hk_lt : k < W₁.length),
        W₂[(k + 2) % W₂.length]'(Nat.mod_lt _ (by omega)) =
        W₁[(k + 1) % W₁.length]'(Nat.mod_lt _ (by omega)) := by
      intro k hk hk_lt
      by_cases hk1 : k + 1 < W₁.length
      · have hm2 : (k + 2) % W₂.length = k + 2 := Nat.mod_eq_of_lt (by omega)
        have hm1 : (k + 1) % W₁.length = k + 1 := Nat.mod_eq_of_lt hk1
        simp only [hm2, hm1]
        exact hShift_get (k + 1) (by omega) hk1
      · have hkeq : k + 1 = W₁.length := by omega
        have hkeq2 : k + 2 = W₂.length := by omega
        simp only [hkeq, hkeq2, Nat.mod_self]
        rfl
    have hShift_edge : ∀ (k : ℕ) (hk : 1 ≤ k) (hk_lt : k < W₁.length),
        segment ℝ (W₂[k + 1]'(by omega)) (W₂[(k + 2) % W₂.length]'(Nat.mod_lt _ (by omega))) =
        segment ℝ (W₁[k]'hk_lt) (W₁[(k + 1) % W₁.length]'(Nat.mod_lt _ (by omega))) := by
      intro k hk hk_lt
      rw [hShift_get k hk hk_lt, hShift_next k hk hk_lt]
    have hW1_edge0 : segment ℝ (W₁[0]'(by omega)) (W₁[1 % W₁.length]'(Nat.mod_lt _ (by omega))) =
        segment ℝ A C := by
      have hm : 1 % W₁.length = 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hm, hW1_0, hW1_1]
    have hW2_edge0 : segment ℝ (W₂[0]'(by omega)) (W₂[1 % W₂.length]'(Nat.mod_lt _ (by omega))) =
        segment ℝ A B := by
      have hm : 1 % W₂.length = 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hm, hW2_0, hW2_1]
    have hW2_edge1 : segment ℝ (W₂[1]'(by omega)) (W₂[2 % W₂.length]'(Nat.mod_lt _ (by omega))) =
        segment ℝ B C := by
      have hm : 2 % W₂.length = 2 := Nat.mod_eq_of_lt (by omega)
      simp only [hm, hW2_1, hW2_2]
    
    have hOther_K : ∀ (k : ℕ) (hk : 1 ≤ k) (hk_lt : k < W₁.length),
        segment ℝ (W₁[k]'hk_lt) (W₁[(k + 1) % W₁.length]'(Nat.mod_lt _ (by omega))) ∩ K ⊆
        segment ℝ A C ∩ segment ℝ (W₁[k]'hk_lt) (W₁[(k + 1) % W₁.length]'(Nat.mod_lt _ (by omega))) := by
      intro k hk hk_lt x ⟨hxE, hxK⟩
      refine ⟨hCap ⟨?_, hxK⟩, hxE⟩
      exact Set.mem_iUnion.mpr ⟨⟨k, hk_lt⟩, hxE⟩
    have hEdge1_K :
        segment ℝ (W₁[1]'(by omega)) (W₁[2 % W₁.length]'(Nat.mod_lt _ (by omega))) ∩ K ⊆ {C} := by
      intro x hx
      have hx' := hOther_K 1 (le_refl _) (by omega) hx
      have hadj0 := hS₁.2.2.1 ⟨0, by omega⟩
      dsimp at hadj0
      have hm1 : 1 % W₁.length = 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hm1, hW1_0, hW1_1] at hadj0
      exact hadj0 hx'
    have hEdgeLast_K :
        segment ℝ (W₁[W₁.length - 1]'(by omega))
          (W₁[(W₁.length - 1 + 1) % W₁.length]'(Nat.mod_lt _ (by omega))) ∩ K ⊆ {A} := by
      intro x hx
      have hx' := hOther_K (W₁.length - 1) (by omega) (by omega) hx
      have hadjL := hS₁.2.2.1 ⟨W₁.length - 1, by omega⟩
      dsimp at hadjL
      have hm0 : (W₁.length - 1 + 1) % W₁.length = 0 := by
        have : W₁.length - 1 + 1 = W₁.length := by omega
        rw [this, Nat.mod_self]
      have hm1 : (W₁.length - 1 + 2) % W₁.length = 1 := by
        have : W₁.length - 1 + 2 = 1 + W₁.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp only [hm0, hm1, hW1_0, hW1_1] at hadjL hx'
      exact hadjL ⟨hx'.2, hx'.1⟩
    have hEdgeMid_K : ∀ (k : ℕ) (hk2 : 2 ≤ k) (hk_lt : k < W₁.length - 1),
        Disjoint (segment ℝ (W₁[k]'(by omega)) (W₁[(k + 1) % W₁.length]'(Nat.mod_lt _ (by omega)))) K := by
      intro k hk2 hk_lt
      rw [Set.disjoint_left]
      intro x hxE hxK
      have hx' := hOther_K k (by omega) (by omega) ⟨hxE, hxK⟩
      have hm1 : 1 % W₁.length = 1 := Nat.mod_eq_of_lt (by omega)
      have hmk : (k + 1) % W₁.length = k + 1 := Nat.mod_eq_of_lt (by omega)
      have hdisj := hS₁.2.2.2 ⟨0, by omega⟩ ⟨k, by omega⟩ (by dsimp; omega)
        (by dsimp; rw [hm1]; omega) (by dsimp; rw [hmk]; omega)
      dsimp at hdisj
      rw [hW1_edge0] at hdisj
      exact Set.disjoint_left.mp hdisj hx'.1 hx'.2
    have hSub_union : plEdgeUnion W₂ ⊆ plEdgeUnion W₁ ∪ K := by
      intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨⟨i_val, hi_lt⟩, hxi⟩
      dsimp at hxi
      by_cases h0 : i_val = 0
      · subst h0; rw [hW2_edge0] at hxi; exact Or.inr (hAB_K hxi)
      · by_cases h1 : i_val = 1
        · subst h1; rw [hW2_edge1] at hxi; exact Or.inr (hBC_K hxi)
        · obtain ⟨k, rfl⟩ : ∃ k, i_val = k + 1 := ⟨i_val - 1, by omega⟩
          have hk1 : 1 ≤ k := by omega
          have hk_lt : k < W₁.length := by omega
          rw [hShift_edge k hk1 hk_lt] at hxi
          exact Or.inl (Set.mem_iUnion.mpr ⟨⟨k, hk_lt⟩, hxi⟩)
    have hEq_union : segment ℝ A B ∪ segment ℝ B C = segment ℝ A C →
        plEdgeUnion W₂ = plEdgeUnion W₁ := by
      intro hU
      apply Set.Subset.antisymm
      · intro x hx
        rcases Set.mem_iUnion.mp hx with ⟨⟨i_val, hi_lt⟩, hxi⟩
        dsimp at hxi
        by_cases h0 : i_val = 0
        · subst h0; rw [hW2_edge0] at hxi
          have hxAC : x ∈ segment ℝ A C := hU ▸ Or.inl hxi
          rw [← hW1_edge0] at hxAC
          exact Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, hxAC⟩
        · by_cases h1 : i_val = 1
          · subst h1; rw [hW2_edge1] at hxi
            have hxAC : x ∈ segment ℝ A C := hU ▸ Or.inr hxi
            rw [← hW1_edge0] at hxAC
            exact Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, hxAC⟩
          · obtain ⟨k, rfl⟩ : ∃ k, i_val = k + 1 := ⟨i_val - 1, by omega⟩
            rw [hShift_edge k (by omega) (by omega)] at hxi
            exact Set.mem_iUnion.mpr ⟨⟨k, by omega⟩, hxi⟩
      · intro x hx
        rcases Set.mem_iUnion.mp hx with ⟨⟨k, hk_lt⟩, hxk⟩
        dsimp at hxk
        by_cases hk0 : k = 0
        · subst hk0; rw [hW1_edge0, ← hU] at hxk
          rcases hxk with hxAB | hxBC
          · rw [← hW2_edge0] at hxAB
            exact Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, hxAB⟩
          · rw [← hW2_edge1] at hxBC
            exact Set.mem_iUnion.mpr ⟨⟨1, by omega⟩, hxBC⟩
        · have hk1 : 1 ≤ k := by omega
          rw [← hShift_edge k hk1 hk_lt] at hxk
          exact Set.mem_iUnion.mpr ⟨⟨k + 1, by omega⟩, hxk⟩
    
    refine ⟨⟨by omega, ?_, ?_, ?_⟩, hSub_union, hEq_union⟩
    · intro ⟨i_val, hi_lt⟩
      dsimp
      by_cases h0 : i_val = 0
      · subst h0
        have hm : 1 % W₂.length = 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hm, hW2_0, hW2_1]; exact hAB_ne
      · by_cases h1 : i_val = 1
        · subst h1
          have hm : 2 % W₂.length = 2 := Nat.mod_eq_of_lt (by omega)
          simp only [hm, hW2_1, hW2_2]; exact hBC_ne
        · obtain ⟨k, rfl⟩ : ∃ k, i_val = k + 1 := ⟨i_val - 1, by omega⟩
          rw [hShift_get k (by omega) (by omega), hShift_next k (by omega) (by omega)]
          exact hS₁.2.1 ⟨k, by omega⟩
    · intro ⟨i_val, hi_lt⟩
      dsimp
      by_cases h0 : i_val = 0
      · subst h0
        have hm1 : 1 % W₂.length = 1 := Nat.mod_eq_of_lt (by omega)
        have hm2 : 2 % W₂.length = 2 := Nat.mod_eq_of_lt (by omega)
        simp only [hm1, hm2, hW2_0, hW2_1, hW2_2]; exact hAB_BC
      · by_cases h1 : i_val = 1
        · subst h1
          have hm2 : 2 % W₂.length = 2 := Nat.mod_eq_of_lt (by omega)
          have hm3 : 3 % W₂.length = 3 := Nat.mod_eq_of_lt (by omega)
          have hget3 : W₂[3]'(by omega) = W₁[2 % W₁.length]'(Nat.mod_lt _ (by omega)) := by
            simpa [Nat.mod_eq_of_lt (show 3 < W₂.length by omega)] using
              hShift_next 1 (le_refl _) (by omega)
          simp only [hm2, hm3, hW2_1, hW2_2, hget3]
          intro x ⟨hxBC, hxE1⟩
          exact hEdge1_K ⟨hxE1, hBC_K hxBC⟩
        · obtain ⟨k, rfl⟩ : ∃ k, i_val = k + 1 := ⟨i_val - 1, by omega⟩
          have hk1 : 1 ≤ k := by omega
          have hk_lt : k < W₁.length := by omega
          by_cases hklast : k = W₁.length - 1
          · subst hklast
            have hm0 : (W₁.length - 1 + 1 + 1) % W₂.length = 0 := by
              have : W₁.length - 1 + 1 + 1 = W₂.length := by omega
              rw [this, Nat.mod_self]
            have hm1 : (W₁.length - 1 + 1 + 2) % W₂.length = 1 := by
              have : W₁.length - 1 + 1 + 2 = 1 + W₂.length := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hE : segment ℝ (W₂[W₁.length - 1 + 1]'(by omega))
                (W₂[(W₁.length - 1 + 1 + 1) % W₂.length]'(Nat.mod_lt _ (by omega))) =
                segment ℝ (W₁[W₁.length - 1]'(by omega))
                  (W₁[(W₁.length - 1 + 1) % W₁.length]'(Nat.mod_lt _ (by omega))) :=
              hShift_edge (W₁.length - 1) (by omega) (by omega)
            rw [hE]
            simp only [hm0, hm1, hW2_0, hW2_1]
            intro x ⟨hxEL, hxAB⟩
            exact hEdgeLast_K ⟨hxEL, hAB_K hxAB⟩
          · have hk_mid : k + 1 < W₁.length := by omega
            have hm_a : (k + 1 + 1) % W₂.length = k + 2 := Nat.mod_eq_of_lt (by omega)
            have hEa : segment ℝ (W₂[k + 1]'(by omega))
                (W₂[(k + 1 + 1) % W₂.length]'(Nat.mod_lt _ (by omega))) =
                segment ℝ (W₁[k]'hk_lt)
                  (W₁[(k + 1) % W₁.length]'(Nat.mod_lt _ (by omega))) :=
              hShift_edge k hk1 hk_lt
            have hEb : segment ℝ (W₂[(k + 1 + 1) % W₂.length]'(Nat.mod_lt _ (by omega)))
                (W₂[(k + 1 + 2) % W₂.length]'(Nat.mod_lt _ (by omega))) =
                segment ℝ (W₁[(k + 1) % W₁.length]'(Nat.mod_lt _ (by omega)))
                  (W₁[(k + 2) % W₁.length]'(Nat.mod_lt _ (by omega))) := by
              have h1eq : (k + 1) % W₁.length = k + 1 := Nat.mod_eq_of_lt hk_mid
              simp only [hm_a, h1eq]
              exact hShift_edge (k + 1) (by omega) hk_mid
            have hPt : W₂[(k + 1 + 1) % W₂.length]'(Nat.mod_lt _ (by omega)) =
                W₁[(k + 1) % W₁.length]'(Nat.mod_lt _ (by omega)) :=
              hShift_next k hk1 hk_lt
            rw [hEa, hEb, hPt]
            exact hS₁.2.2.1 ⟨k, hk_lt⟩
    · 
      have hDisjPair : ∀ (a b : ℕ) (ha : a < W₂.length) (hb : b < W₂.length),
          a ≠ b → (a + 1) % W₂.length ≠ b → (b + 1) % W₂.length ≠ a →
          Disjoint
            (segment ℝ (W₂[a]'ha) (W₂[(a + 1) % W₂.length]'(Nat.mod_lt _ (by omega))))
            (segment ℝ (W₂[b]'hb) (W₂[(b + 1) % W₂.length]'(Nat.mod_lt _ (by omega)))) := by
        have hHalf : ∀ (a b : ℕ) (ha : a < W₂.length) (hb : b < W₂.length),
            a < b → (a + 1) % W₂.length ≠ b → (b + 1) % W₂.length ≠ a →
            Disjoint
              (segment ℝ (W₂[a]'ha) (W₂[(a + 1) % W₂.length]'(Nat.mod_lt _ (by omega))))
              (segment ℝ (W₂[b]'hb) (W₂[(b + 1) % W₂.length]'(Nat.mod_lt _ (by omega)))) := by
          intro a b ha hb hab hab1 hba1
          have hm_a1 : (a + 1) % W₂.length = a + 1 := Nat.mod_eq_of_lt (by omega)
          by_cases ha0 : a = 0
          · subst ha0
            have hb2 : 2 ≤ b := by rw [hm_a1] at hab1; omega
            obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
            have hk1 : 1 ≤ k := by omega
            have hk_lt : k < W₁.length := by omega
            have hk_not_last : k < W₁.length - 1 := by
              by_contra hcon
              have hkeq : k = W₁.length - 1 := by omega
              have : (k + 1 + 1) % W₂.length = 0 := by
                have : k + 1 + 1 = W₂.length := by omega
                rw [this, Nat.mod_self]
              exact hba1 this
            rw [hW2_edge0, hShift_edge k hk1 hk_lt]
            by_cases hk_eq1 : k = 1
            · subst hk_eq1
              rw [Set.disjoint_left]
              intro x hxAB hxE1
              have hxC : x = C := hEdge1_K ⟨hxE1, hAB_K hxAB⟩
              subst hxC; exact hC_not_AB hxAB
            · exact Disjoint.mono_left hAB_K (hEdgeMid_K k (by omega) hk_not_last).symm
          · by_cases ha1 : a = 1
            · subst ha1
              have hb3 : 3 ≤ b := by rw [hm_a1] at hab1; omega
              obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
              have hk2 : 2 ≤ k := by omega
              have hk_lt : k < W₁.length := by omega
              rw [hW2_edge1, hShift_edge k (by omega) hk_lt]
              by_cases hklast : k = W₁.length - 1
              · subst hklast
                rw [Set.disjoint_left]
                intro x hxBC hxEL
                have hxA : x = A := hEdgeLast_K ⟨hxEL, hBC_K hxBC⟩
                subst hxA; exact hA_not_BC hxBC
              · exact Disjoint.mono_left hBC_K (hEdgeMid_K k hk2 (by omega)).symm
            · obtain ⟨k₁, rfl⟩ : ∃ k₁, a = k₁ + 1 := ⟨a - 1, by omega⟩
              obtain ⟨k₂, rfl⟩ : ∃ k₂, b = k₂ + 1 := ⟨b - 1, by omega⟩
              have hk1_lo : 1 ≤ k₁ := by omega
              have hk2_lo : 1 ≤ k₂ := by omega
              have hk1_lt : k₁ < W₁.length := by omega
              have hk2_lt : k₂ < W₁.length := by omega
              rw [hShift_edge k₁ hk1_lo hk1_lt, hShift_edge k₂ hk2_lo hk2_lt]
              apply hS₁.2.2.2 ⟨k₁, hk1_lt⟩ ⟨k₂, hk2_lt⟩
              · dsimp; omega
              · dsimp
                have hm : (k₁ + 1) % W₁.length = k₁ + 1 := Nat.mod_eq_of_lt (by omega)
                rw [hm]; rw [hm_a1] at hab1; omega
              · dsimp
                by_cases hk2_last : k₂ + 1 < W₁.length
                · rw [Nat.mod_eq_of_lt hk2_last]; omega
                · have : k₂ + 1 = W₁.length := by omega
                  rw [this, Nat.mod_self]; omega
        intro a b ha hb hab hab1 hba1
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · exact hHalf a b ha hb hlt hab1 hba1
        · exact absurd rfl hab
        · exact (hHalf b a hb ha hgt hba1 hab1).symm
      intro i j hij hij1 hji1
      exact hDisjPair i.val j.val i.isLt j.isLt hij hij1 hji1

  
  have hOpenStepInv : ∀ (V₁ V₂ : List R3),
      IsSimplePoly V₁ → OpenSegSubdivStep V₁ V₂ →
      IsSimplePoly V₂ ∧ plPolyImage V₂ = plPolyImage V₁ := by
    intro V₁ V₂ hSimp1 hStep
    have hLen1 : 3 ≤ V₁.length := hSimp1.1
    obtain ⟨hImg1, hIff1⟩ := hPlCurveTools V₁ hLen1
    have hSeg1 : SegmentSimple V₁ := hIff1.mp hSimp1
    rcases hStep with ⟨v, vs, rfl, rfl⟩ | ⟨L₁, A, P, C, L₂, rfl, rfl, hP⟩
    · obtain ⟨hSeg2, hU⟩ := hCyclicStep v vs hSeg1
      obtain ⟨hImg2, hIff2⟩ := hPlCurveTools (vs ++ [v]) hSeg2.1
      exact ⟨hIff2.mpr hSeg2, by rw [hImg2, hU, ← hImg1]⟩
    · have hEq1 : L₁ ++ [A, C] ++ L₂ = L₁ ++ (A :: C :: L₂) := by simp [List.append_assoc]
      rw [hEq1] at hSeg1
      obtain ⟨hSegW1, hUW1⟩ := hAppendSwap L₁ (A :: C :: L₂) hSeg1
      have hW1_eq : (A :: C :: L₂) ++ L₁ = A :: C :: (L₂ ++ L₁) := rfl
      rw [hW1_eq] at hSegW1 hUW1
      set R := L₂ ++ L₁
      have hAC_ne : A ≠ C := by
        have h0 := hSegW1.2.1 ⟨0, by simp⟩
        have hm : 1 % (A :: C :: R).length = 1 := Nat.mod_eq_of_lt (by simp)
        simpa [hm] using h0
      have hCA_ne : C - A ≠ 0 := sub_ne_zero.mpr hAC_ne.symm
      let φ : ℝ → R3 := fun t => (1 - t) • A + t • C
      have hφ_inj : Function.Injective φ := by
        intro t₁ t₂ heq
        have hsub : (t₁ - t₂) • (C - A) = 0 := by
          have h0 : φ t₁ - φ t₂ = 0 := sub_eq_zero.mpr heq
          dsimp [φ] at h0
          have halg : ((1 - t₁) • A + t₁ • C) - ((1 - t₂) • A + t₂ • C) =
              (t₁ - t₂) • (C - A) := by
            apply hR3_ext <;> simp <;> ring
          rwa [halg] at h0
        rcases smul_eq_zero.mp hsub with ht0 | hca
        · linarith
        · exact absurd hca hCA_ne
      rw [openSegment_eq_image] at hP
      rcases hP with ⟨α, ⟨hα0, hα1⟩, hP_eq⟩
      change φ α = P at hP_eq
      have hφ0 : φ 0 = A := by simp [φ]
      have hφ1 : φ 1 = C := by simp [φ]
      have hφ_aff : ∀ (t₁ t₂ u : ℝ), (1 - u) • φ t₁ + u • φ t₂ = φ ((1 - u) * t₁ + u * t₂) := by
        intro t₁ t₂ u
        dsimp [φ]
        apply hR3_ext <;> simp <;> ring
      have hSeg_AP : segment ℝ A P = φ '' Set.Icc 0 α := by
        rw [segment_eq_image, ← hφ0, ← hP_eq]
        ext x; simp only [Set.mem_image, Set.mem_Icc]
        constructor
        · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
          refine ⟨u * α, ⟨by nlinarith, by nlinarith⟩, ?_⟩
          rw [hφ_aff]; apply congrArg φ; ring
        · rintro ⟨t, ⟨ht0, htα⟩, rfl⟩
          refine ⟨t / α, ⟨div_nonneg ht0 (le_of_lt hα0), (div_le_one hα0).mpr htα⟩, ?_⟩
          rw [hφ_aff]; apply congrArg φ; field_simp [ne_of_gt hα0]; ring
      have hSeg_PC : segment ℝ P C = φ '' Set.Icc α 1 := by
        rw [segment_eq_image, ← hP_eq, ← hφ1]
        ext x; simp only [Set.mem_image, Set.mem_Icc]
        constructor
        · rintro ⟨v, ⟨hv0, hv1⟩, rfl⟩
          refine ⟨(1 - v) * α + v, ⟨by nlinarith, by nlinarith⟩, ?_⟩
          rw [hφ_aff]; apply congrArg φ; ring
        · rintro ⟨t, ⟨htα, ht1⟩, rfl⟩
          have h1α : 0 < 1 - α := by linarith
          refine ⟨(t - α) / (1 - α), ⟨div_nonneg (by linarith) (le_of_lt h1α),
            (div_le_one h1α).mpr (by linarith)⟩, ?_⟩
          rw [hφ_aff]; apply congrArg φ; field_simp [ne_of_gt h1α]; ring
      have hSeg_AC : segment ℝ A C = φ '' Set.Icc 0 1 := segment_eq_image ℝ A C
      have hUnion_seg : segment ℝ A P ∪ segment ℝ P C = segment ℝ A C := by
        rw [hSeg_AP, hSeg_PC, hSeg_AC, ← Set.image_union]
        apply congrArg (φ '' ·)
        ext t; simp only [Set.mem_union, Set.mem_Icc]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
        · rintro ⟨h0, h1⟩
          rcases le_total t α with ht | ht
          · exact Or.inl ⟨h0, ht⟩
          · exact Or.inr ⟨ht, h1⟩
      have hAP_ne : A ≠ P := by
        rw [← hφ0, ← hP_eq]; intro h; have := hφ_inj h; linarith
      have hPC_ne : P ≠ C := by
        rw [← hP_eq, ← hφ1]; intro h; have := hφ_inj h; linarith
      have hAP_PC : segment ℝ A P ∩ segment ℝ P C ⊆ {P} := by
        rw [hSeg_AP, hSeg_PC, ← hP_eq]
        rintro _ ⟨⟨t₁, ⟨_, ht₁⟩, rfl⟩, ⟨t₂, ⟨ht₂, _⟩, heq⟩⟩
        have hteq := hφ_inj heq
        have : t₁ = α := by linarith
        simp [this]
      have hC_not_AP : C ∉ segment ℝ A P := by
        rw [hSeg_AP, ← hφ1]
        rintro ⟨t, ⟨_, ht⟩, heq⟩
        have := hφ_inj heq; linarith
      have hA_not_PC : A ∉ segment ℝ P C := by
        rw [hSeg_PC, ← hφ0]
        rintro ⟨t, ⟨ht, _⟩, heq⟩
        have := hφ_inj heq; linarith
      obtain ⟨hSegW2, _, hEqU⟩ := hHeadReplace A P C R (segment ℝ A C)
        hSegW1 hAP_ne hPC_ne
        (by rw [← hUnion_seg]; exact Set.subset_union_left)
        (by rw [← hUnion_seg]; exact Set.subset_union_right)
        hAP_PC hC_not_AP hA_not_PC Set.inter_subset_right
      have hUW2 := hEqU hUnion_seg
      have hW2_eq : A :: P :: C :: R = ([A, P, C] ++ L₂) ++ L₁ := by simp [R]
      rw [hW2_eq] at hSegW2 hUW2
      obtain ⟨hSegV2, hUV2⟩ := hAppendSwap ([A, P, C] ++ L₂) L₁ hSegW2
      have hV2_assoc : L₁ ++ ([A, P, C] ++ L₂) = L₁ ++ [A, P, C] ++ L₂ := by
        simp [List.append_assoc]
      rw [hV2_assoc] at hSegV2 hUV2
      obtain ⟨hImg2, hIff2⟩ := hPlCurveTools (L₁ ++ [A, P, C] ++ L₂) hSegV2.1
      refine ⟨hIff2.mpr hSegV2, ?_⟩
      rw [hImg2, hUV2, hUW2, hUW1, ← hEq1, ← hImg1]

  have hChainInv : ∀ {V₁ V₂ : List R3},
      IsSimplePoly V₁ → Relation.ReflTransGen OpenSegSubdivStep V₁ V₂ →
      IsSimplePoly V₂ ∧ plPolyImage V₂ = plPolyImage V₁ := by
    intro V₁ V₂ hS hRT
    induction hRT with
    | refl => exact ⟨hS, rfl⟩
    | tail _ hStep ih =>
        obtain ⟨hSb, hUb⟩ := ih
        obtain ⟨hSc, hUc⟩ := hOpenStepInv _ _ hSb hStep
        exact ⟨hSc, hUc.trans hUb⟩

  
  
  
  let bDetQ599040 : List (ℤ × ℤ × ℤ) :=
    bDetQ1024.map (fun q => (585 * q.1, 585 * q.2.1, 585 * q.2.2))
  have hBdet_map : bDetVerts = bDetQ599040.map q599040ToR3 := by
    unfold bDetVerts
    dsimp [bDetQ599040]
    rw [List.map_map]
    apply List.map_congr_left
    intro q _
    exact (hQ1024_eq q).symm
  let stepMove : List (ℤ × ℤ × ℤ) → Option (ℕ × (ℤ × ℤ × ℤ) × ℤ × ℤ) →
      Option (List (ℤ × ℤ × ℤ)) :=
    fun Q mv =>
      match mv with
      | none =>
          match Q with
          | [] => none
          | v :: vs => some (vs ++ [v])
      | some (idx, p, num, den) =>
          if h : idx + 1 < Q.length ∧ 0 < num ∧ num < den then
            let a := Q[idx]'(Nat.lt_of_succ_lt h.1)
            let c := Q[idx + 1]'h.1
            if (den - num) * a.1 + num * c.1 = den * p.1 ∧
               (den - num) * a.2.1 + num * c.2.1 = den * p.2.1 ∧
               (den - num) * a.2.2 + num * c.2.2 = den * p.2.2 then
              some (Q.take idx ++ [a, p, c] ++ Q.drop (idx + 2))
            else none
          else none
  have hStepSound : ∀ (Q Q' : List (ℤ × ℤ × ℤ)) (mv : Option (ℕ × (ℤ × ℤ × ℤ) × ℤ × ℤ)),
      stepMove Q mv = some Q' →
      OpenSegSubdivStep (Q.map q599040ToR3) (Q'.map q599040ToR3) := by
    intro Q Q' mv hEq
    cases mv with
    | none =>
        cases Q with
        | nil => simp [stepMove] at hEq
        | cons v vs =>
            simp only [stepMove, Option.some.injEq] at hEq
            subst hEq
            simp only [List.map_cons, List.map_append]
            exact Or.inl ⟨q599040ToR3 v, vs.map q599040ToR3, rfl, rfl⟩
    | some tup =>
        rcases tup with ⟨idx, p, num, den⟩
        dsimp [stepMove] at hEq
        split_ifs at hEq with h1 h2
        simp only [Option.some.injEq] at hEq
        subst hEq
        rcases h1 with ⟨hIdx, hNumPos, hNumLt⟩
        rcases h2 with ⟨hx, hy, hz⟩
        set a := Q[idx]'(Nat.lt_of_succ_lt hIdx)
        set c := Q[idx + 1]'hIdx
        have hQ_split : Q = Q.take idx ++ [a, c] ++ Q.drop (idx + 2) := by
          calc Q = Q.take idx ++ Q.drop idx := (List.take_append_drop idx Q).symm
            _ = Q.take idx ++ (a :: Q.drop (idx + 1)) := by
                rw [List.drop_eq_getElem_cons (Nat.lt_of_succ_lt hIdx)]
            _ = Q.take idx ++ (a :: c :: Q.drop (idx + 2)) := by
                rw [List.drop_eq_getElem_cons hIdx]
            _ = Q.take idx ++ [a, c] ++ Q.drop (idx + 2) := by
                simp [List.append_assoc]
        refine Or.inr ⟨(Q.take idx).map q599040ToR3, q599040ToR3 a, q599040ToR3 p,
          q599040ToR3 c, (Q.drop (idx + 2)).map q599040ToR3, ?_, ?_, ?_⟩
        · conv_lhs => rw [hQ_split]
          simp [List.map_append]
        · simp [List.map_append]
        · rw [openSegment_eq_image]
          have hDenPos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast (show 0 < den by omega)
          have hDenNe : (den : ℝ) ≠ 0 := ne_of_gt hDenPos
          refine ⟨(num : ℝ) / (den : ℝ), ⟨div_pos (by exact_mod_cast hNumPos) hDenPos,
            (div_lt_one hDenPos).mpr (by exact_mod_cast hNumLt)⟩, ?_⟩
          apply hR3_ext
          · rw [hComb0, hQ5_0, hQ5_0, hQ5_0]
            have hxR : ((den : ℝ) - (num : ℝ)) * (a.1 : ℝ) + (num : ℝ) * (c.1 : ℝ) =
                (den : ℝ) * (p.1 : ℝ) := by exact_mod_cast hx
            field_simp [hDenNe]
            linarith
          · rw [hComb1, hQ5_1, hQ5_1, hQ5_1]
            have hyR : ((den : ℝ) - (num : ℝ)) * (a.2.1 : ℝ) + (num : ℝ) * (c.2.1 : ℝ) =
                (den : ℝ) * (p.2.1 : ℝ) := by exact_mod_cast hy
            field_simp [hDenNe]
            linarith
          · rw [hComb2, hQ5_2, hQ5_2, hQ5_2]
            have hzR : ((den : ℝ) - (num : ℝ)) * (a.2.2 : ℝ) + (num : ℝ) * (c.2.2 : ℝ) =
                (den : ℝ) * (p.2.2 : ℝ) := by exact_mod_cast hz
            field_simp [hDenNe]
            linarith
  have hFoldSound : ∀ (mvs : List (Option (ℕ × (ℤ × ℤ × ℤ) × ℤ × ℤ)))
      (Q₁ Q₂ : List (ℤ × ℤ × ℤ)),
      mvs.foldlM stepMove Q₁ = some Q₂ →
      Relation.ReflTransGen OpenSegSubdivStep (Q₁.map q599040ToR3) (Q₂.map q599040ToR3) := by
    intro mvs
    induction mvs with
    | nil =>
        intro Q₁ Q₂ hEq
        simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at hEq
        subst hEq; exact Relation.ReflTransGen.refl
    | cons mv rest ih =>
        intro Q₁ Q₂ hEq
        simp only [List.foldlM_cons, Option.bind_eq_bind] at hEq
        cases h1 : stepMove Q₁ mv with
        | none => simp [h1] at hEq
        | some Qm =>
            rw [h1] at hEq
            exact Relation.ReflTransGen.head (hStepSound Q₁ Qm mv h1) (ih Qm Q₂ hEq)
  let mvs51 : List (Option (ℕ × (ℤ × ℤ × ℤ) × ℤ × ℤ)) :=
    [some (4, (175500, 175500, -44460), 4, 27),
     some (7, (-360630, -131940, 79560), 7, 13),
     some (26, (-702000, 58968, 79560), 37, 60),
     some (27, (-702000, 50700, -44460), 53, 138),
     some (28, (-702000, 49452, -63180), 8, 85),
     some (31, (-702000, 5356, -63180), 77, 360),
     some (32, (-702000, 4940, -44460), 8, 283),
     some (33, (-702000, 2184, 79560), 53, 275),
     none,
     some (35, (-702000, -89388, 79560), 111, 160),
     some (36, (-702000, -101790, -44460), 53, 98),
     some (37, (-702000, -103662, -63180), 8, 45)] ++ List.replicate 39 none
  have hRun51 : mvs51.foldlM stepMove bDetQ599040 = some bSubQ599040 := by decide
  have hSubChain : Relation.ReflTransGen OpenSegSubdivStep bDetVerts bSubVerts := by
    rw [hBdet_map]; exact hFoldSound mvs51 bDetQ599040 bSubQ599040 hRun51
  obtain ⟨hSimple_Bsub, hImg_Bsub⟩ := hChainInv hSimple_Bdet hSubChain
  clear hRun51 mvs51 hBdet_map bDetQ599040 hFoldSound hStepSound stepMove hChainInv hOpenStepInv

  
  
  
  have hEdgeAffPush : ∀ (V : List R3) (f : R3 → R3),
      IsSimplePoly V → Function.Injective f →
      (∀ (i : Fin V.length) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
        f ((1 - α) • (V[i.val]'i.isLt) +
            α • (V[(i.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) =
          (1 - α) • f (V[i.val]'i.isLt) +
            α • f (V[(i.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) →
      IsSimplePoly (V.map f) ∧ plPolyImage (V.map f) = f '' plPolyImage V := by
    intro V f hSimpV hInj hAff
    have hLen : 3 ≤ V.length := hSimpV.1
    have hLenMap : 3 ≤ (V.map f).length := by simpa using hLen
    obtain ⟨hImgV, hIffV⟩ := hPlCurveTools V hLen
    obtain ⟨hImgVf, hIffVf⟩ := hPlCurveTools (V.map f) hLenMap
    have hSegV : SegmentSimple V := hIffV.mp hSimpV
    have hSegEq : ∀ i : Fin V.length,
        segment ℝ (f (V[i.val]'i.isLt))
          (f (V[(i.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) =
        f '' segment ℝ (V[i.val]'i.isLt)
          (V[(i.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
      intro i
      rw [segment_eq_image, segment_eq_image, ← Set.image_comp]
      ext y; simp only [Set.mem_image, Function.comp_apply]
      constructor
      · rintro ⟨α, hα, rfl⟩; exact ⟨α, hα, hAff i α hα⟩
      · rintro ⟨α, hα, rfl⟩; exact ⟨α, hα, (hAff i α hα).symm⟩
    have hUnionEq : plEdgeUnion (V.map f) = f '' plEdgeUnion V := by
      ext y
      simp only [plEdgeUnion, Set.image_iUnion, Set.mem_iUnion]
      constructor
      · rintro ⟨⟨i_val, hi_map⟩, hy⟩
        dsimp at hy
        have hi : i_val < V.length := by simpa using hi_map
        have hm : (i_val + 1) % (V.map f).length = (i_val + 1) % V.length := by simp
        simp only [List.getElem_map, hm] at hy
        rw [hSegEq ⟨i_val, hi⟩] at hy
        exact ⟨⟨i_val, hi⟩, hy⟩
      · rintro ⟨i, hy⟩
        refine ⟨⟨i.val, by simp [i.isLt]⟩, ?_⟩
        dsimp
        have hm : (i.val + 1) % (V.map f).length = (i.val + 1) % V.length := by simp
        simp only [List.getElem_map, hm]
        rwa [hSegEq i]
    refine ⟨hIffVf.mpr ⟨hLenMap, ?_, ?_, ?_⟩, by rw [hImgVf, hUnionEq, ← hImgV]⟩
    · intro ⟨i_val, hi_map⟩
      dsimp
      have hi : i_val < V.length := by simpa using hi_map
      have hm : (i_val + 1) % (V.map f).length = (i_val + 1) % V.length := by simp
      simp only [List.getElem_map, hm]
      exact fun heq => hSegV.2.1 ⟨i_val, hi⟩ (hInj heq)
    · intro ⟨i_val, hi_map⟩
      dsimp
      have hi : i_val < V.length := by simpa using hi_map
      have hm1 : (i_val + 1) % (V.map f).length = (i_val + 1) % V.length := by simp
      have hm2 : (i_val + 2) % (V.map f).length = (i_val + 2) % V.length := by simp
      simp only [List.getElem_map, hm1, hm2]
      let i' : Fin V.length := ⟨i_val, hi⟩
      let i1' : Fin V.length := ⟨(i_val + 1) % V.length, Nat.mod_lt _ (by omega)⟩
      have h2eq : ((i_val + 1) % V.length + 1) % V.length = (i_val + 2) % V.length :=
        Nat.mod_add_mod _ _ _
      have hEq1 := hSegEq i'
      have hEq2 := hSegEq i1'
      dsimp [i', i1'] at hEq1 hEq2
      simp only [h2eq] at hEq2
      rw [hEq1, hEq2]
      rintro _ ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, heq⟩⟩
      have hxeq := hInj heq; subst hxeq
      have hx_mem := hSegV.2.2.1 i' ⟨hx₁, hx₂⟩
      dsimp [i'] at hx_mem
      rw [Set.mem_singleton_iff] at hx_mem ⊢
      rw [hx_mem]
    · intro ⟨i_val, hi_map⟩ ⟨j_val, hj_map⟩ hij hij1 hji1
      dsimp at hij hij1 hji1 ⊢
      have hi : i_val < V.length := by simpa using hi_map
      have hj : j_val < V.length := by simpa using hj_map
      have hmi : (i_val + 1) % (V.map f).length = (i_val + 1) % V.length := by simp
      have hmj : (j_val + 1) % (V.map f).length = (j_val + 1) % V.length := by simp
      simp only [List.getElem_map, hmi, hmj]
      rw [hSegEq ⟨i_val, hi⟩, hSegEq ⟨j_val, hj⟩]
      apply Set.disjoint_image_of_injective hInj
      exact hSegV.2.2.2 ⟨i_val, hi⟩ ⟨j_val, hj⟩ hij (by simpa [hmi] using hij1)
        (by simpa [hmj] using hji1)

  have hWestRamp_lo : ∀ z : ℝ, z ≤ (-108 / 1024 : ℝ) → westRampScalar z = 1 := by
    intro z hz; unfold westRampScalar
    rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
  have hWestRamp_mid : ∀ z : ℝ, (-108 / 1024 : ℝ) ≤ z → z ≤ (-76 / 1024 : ℝ) →
      westRampScalar z = (-1024 * z - 76) / 32 := by
    intro z h1 h2; unfold westRampScalar
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  have hWestRamp_hi : ∀ z : ℝ, (-76 / 1024 : ℝ) ≤ z → westRampScalar z = 0 := by
    intro z hz; unfold westRampScalar
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  have hWestInj : ∀ s : ℝ, Function.Injective (westShearMap s) := by
    intro s x y hxy
    have hinv : ∀ u : R3, westShearMap (-s) (westShearMap s u) = u := by
      intro u
      apply hR3_ext <;> simp only [westShearMap, hMk0, hMk1, hMk2]; ring
    calc x = westShearMap (-s) (westShearMap s x) := (hinv x).symm
      _ = westShearMap (-s) (westShearMap s y) := by rw [hxy]
      _ = y := hinv y
  have hLerpWest_eq : ∀ (L : List R3) (s : ℝ),
      lerpVerts L (L.map (westShearMap 1)) s = L.map (westShearMap s) := by
    intro L s
    induction L with
    | nil => rfl
    | cons u us ih =>
        change ((1 - s) • u + s • westShearMap 1 u) :: lerpVerts us (us.map (westShearMap 1)) s =
          westShearMap s u :: us.map (westShearMap s)
        rw [ih]
        apply congrArg (fun w => w :: us.map (westShearMap s))
        apply hR3_ext <;> simp only [westShearMap, hComb0, hComb1, hComb2, hMk0, hMk1, hMk2] <;> ring
  have hSubWestSlabs : (List.range 40).all (fun i =>
    let a := bSubQ599040.getD i (0, 0, 0)
    let b := bSubQ599040.getD ((i + 1) % 40) (0, 0, 0)
    decide ((a.2.2 ≤ -63180 ∧ b.2.2 ≤ -63180) ∨
      (-63180 ≤ a.2.2 ∧ a.2.2 ≤ -44460 ∧ -63180 ≤ b.2.2 ∧ b.2.2 ≤ -44460) ∨
      (-44460 ≤ a.2.2 ∧ -44460 ≤ b.2.2))) = true := by decide
  have hBsubLen : bSubVerts.length = 40 := by
    have : bSubQ599040.length = 40 := by decide
    simp [bSubVerts, this]
  have hBsubQLen : bSubQ599040.length = 40 := by decide
  have hWestHom : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      IsSimplePoly (lerpVerts bSubVerts bWestVerts s) ∧
      Disjoint (plPolyImage (lerpVerts bSubVerts bWestVerts s)) (westShearMap s '' S_G) ∧
      Disjoint (plPolyImage (lerpVerts bSubVerts bWestVerts s)) rbgTorus3 ∧
      Disjoint (westShearMap s '' S_G) rbgTorus3 := by
    intro s _
    have hEqL : lerpVerts bSubVerts bWestVerts s = bSubVerts.map (westShearMap s) :=
      hLerpWest_eq bSubVerts s
    have hAff : ∀ (i : Fin bSubVerts.length) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
        westShearMap s ((1 - α) • (bSubVerts[i.val]'i.isLt) +
            α • (bSubVerts[(i.val + 1) % bSubVerts.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) =
          (1 - α) • westShearMap s (bSubVerts[i.val]'i.isLt) +
            α • westShearMap s (bSubVerts[(i.val + 1) % bSubVerts.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
      intro i α ⟨hα0, hα1⟩
      have hi40 : i.val < 40 := by omega
      have hi1_40 : (i.val + 1) % 40 < 40 := Nat.mod_lt _ (by omega)
      have hall := List.all_eq_true.mp hSubWestSlabs i.val (List.mem_range.mpr hi40)
      dsimp at hall
      rw [List.getD_eq_getElem bSubQ599040 (0, 0, 0) (by omega),
          List.getD_eq_getElem bSubQ599040 (0, 0, 0) (by omega),
          decide_eq_true_eq] at hall
      set qa := bSubQ599040[i.val]'(by omega)
      set qb := bSubQ599040[(i.val + 1) % 40]'(by omega)
      have hua : bSubVerts[i.val]'i.isLt = q599040ToR3 qa := by simp [bSubVerts, qa]
      have hub : bSubVerts[(i.val + 1) % bSubVerts.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          q599040ToR3 qb := by simp [bSubVerts, hBsubQLen, qb]
      rw [hua, hub]
      set u := q599040ToR3 qa
      set v := q599040ToR3 qb
      have hu2 : u 2 = (qa.2.2 : ℝ) / 599040 := hQ5_2 qa
      have hv2 : v 2 = (qb.2.2 : ℝ) / 599040 := hQ5_2 qb
      have hRampAff : westRampScalar (((1 - α) • u + α • v) 2) =
          (1 - α) * westRampScalar (u 2) + α * westRampScalar (v 2) := by
        rw [hComb2]
        rcases hall with ⟨ha, hb⟩ | ⟨ha1, ha2, hb1, hb2⟩ | ⟨ha, hb⟩
        · have hu_lo : u 2 ≤ (-108 / 1024 : ℝ) := by
            rw [hu2]; have : (qa.2.2 : ℝ) ≤ -63180 := by exact_mod_cast ha
            linarith
          have hv_lo : v 2 ≤ (-108 / 1024 : ℝ) := by
            rw [hv2]; have : (qb.2.2 : ℝ) ≤ -63180 := by exact_mod_cast hb
            linarith
          have hz_lo : (1 - α) * u 2 + α * v 2 ≤ (-108 / 1024 : ℝ) := by nlinarith
          rw [hWestRamp_lo _ hz_lo, hWestRamp_lo _ hu_lo, hWestRamp_lo _ hv_lo]; ring
        · have hu_1 : (-108 / 1024 : ℝ) ≤ u 2 := by
            rw [hu2]; have : (-63180 : ℝ) ≤ (qa.2.2 : ℝ) := by exact_mod_cast ha1
            linarith
          have hu_2 : u 2 ≤ (-76 / 1024 : ℝ) := by
            rw [hu2]; have : (qa.2.2 : ℝ) ≤ -44460 := by exact_mod_cast ha2
            linarith
          have hv_1 : (-108 / 1024 : ℝ) ≤ v 2 := by
            rw [hv2]; have : (-63180 : ℝ) ≤ (qb.2.2 : ℝ) := by exact_mod_cast hb1
            linarith
          have hv_2 : v 2 ≤ (-76 / 1024 : ℝ) := by
            rw [hv2]; have : (qb.2.2 : ℝ) ≤ -44460 := by exact_mod_cast hb2
            linarith
          have hz_1 : (-108 / 1024 : ℝ) ≤ (1 - α) * u 2 + α * v 2 := by nlinarith
          have hz_2 : (1 - α) * u 2 + α * v 2 ≤ (-76 / 1024 : ℝ) := by nlinarith
          rw [hWestRamp_mid _ hz_1 hz_2, hWestRamp_mid _ hu_1 hu_2, hWestRamp_mid _ hv_1 hv_2]; ring
        · have hu_hi : (-76 / 1024 : ℝ) ≤ u 2 := by
            rw [hu2]; have : (-44460 : ℝ) ≤ (qa.2.2 : ℝ) := by exact_mod_cast ha
            linarith
          have hv_hi : (-76 / 1024 : ℝ) ≤ v 2 := by
            rw [hv2]; have : (-44460 : ℝ) ≤ (qb.2.2 : ℝ) := by exact_mod_cast hb
            linarith
          have hz_hi : (-76 / 1024 : ℝ) ≤ (1 - α) * u 2 + α * v 2 := by nlinarith
          rw [hWestRamp_hi _ hz_hi, hWestRamp_hi _ hu_hi, hWestRamp_hi _ hv_hi]; ring
      apply hR3_ext
      · simp only [westShearMap, hMk0, hComb0, hRampAff]; ring
      · simp only [westShearMap, hMk1, hComb1]
      · simp only [westShearMap, hMk2, hComb2]
    obtain ⟨hSimpS, hImgS⟩ := hEdgeAffPush bSubVerts (westShearMap s) hSimple_Bsub (hWestInj s) hAff
    have hTorDisj : ∀ X : Set R3, Disjoint X rbgTorus3 → Disjoint (westShearMap s '' X) rbgTorus3 := by
      intro X hDX
      rw [Set.disjoint_left]
      rintro _ ⟨x, hxX, rfl⟩ hxTor
      have hz_tor : -(1 / 16 : ℝ) ≤ (westShearMap s x) 2 := (abs_le.mp hxTor.2.2).1
      have hz_eq : (westShearMap s x) 2 = x 2 := hMk2 _ _ _
      have hz_hi : (-76 / 1024 : ℝ) ≤ x 2 := by linarith
      have hramp0 : westRampScalar (x 2) = 0 := hWestRamp_hi (x 2) hz_hi
      have hfix : westShearMap s x = x := by
        apply hR3_ext <;> simp [westShearMap, hMk0, hMk1, hMk2, hramp0]
      rw [hfix] at hxTor
      exact Set.disjoint_left.mp hDX hxX hxTor
    rw [hEqL]
    refine ⟨hSimpS, ?_, ?_, hTorDisj S_G hDisj_G_tor⟩
    · rw [hImgS, hImg_Bsub]
      exact Set.disjoint_image_of_injective (hWestInj s) hDisj_BG
    · rw [hImgS, hImg_Bsub]
      exact hTorDisj _ hDisj_B_tor

  have hSimple_Bw : IsSimplePoly bWestVerts := by
    have h1 := (hWestHom 1 ⟨zero_le_one, le_rfl⟩).1
    rwa [hLerp_one bSubVerts bWestVerts (List.length_map _)] at h1
  have hDisj_Bw_Gw : Disjoint (plPolyImage bWestVerts) (westShearMap 1 '' S_G) := by
    have h1 := (hWestHom 1 ⟨zero_le_one, le_rfl⟩).2.1
    rwa [hLerp_one bSubVerts bWestVerts (List.length_map _)] at h1

  
  
  
  let bWestQ599040 : List (ℤ × ℤ × ℤ) :=
    bSubQ599040.map (fun q => (if q.2.2 ≤ -63180 then q.1 - 2106000 else q.1, q.2.1, q.2.2))
  have hSubZBinary : bSubQ599040.all (fun q => decide (q.2.2 ≤ -63180 ∨ -44460 ≤ q.2.2)) = true := by
    decide
  have hBw_map : bWestVerts = bWestQ599040.map q599040ToR3 := by
    unfold bWestVerts bSubVerts
    dsimp [bWestQ599040]
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro q hq
    have hbin := of_decide_eq_true (List.all_eq_true.mp hSubZBinary q hq)
    simp only [Function.comp_apply]
    split_ifs with hlo
    · have hz : (q599040ToR3 q) 2 ≤ (-108 / 1024 : ℝ) := by
        rw [hQ5_2]; have : (q.2.2 : ℝ) ≤ -63180 := by exact_mod_cast hlo
        linarith
      apply hR3_ext
      · simp only [westShearMap, hMk0, hQ5_0, hWestRamp_lo _ hz]; push_cast; ring
      · simp only [westShearMap, hMk1, hQ5_1]
      · simp only [westShearMap, hMk2, hQ5_2]
    · have hhi : -44460 ≤ q.2.2 := by rcases hbin with h1 | h2; exact absurd h1 hlo; exact h2
      have hz : (-76 / 1024 : ℝ) ≤ (q599040ToR3 q) 2 := by
        rw [hQ5_2]; have : (-44460 : ℝ) ≤ (q.2.2 : ℝ) := by exact_mod_cast hhi
        linarith
      apply hR3_ext
      · simp only [westShearMap, hMk0, hQ5_0, hWestRamp_hi _ hz]; ring
      · simp only [westShearMap, hMk1, hQ5_1]
      · simp only [westShearMap, hMk2, hQ5_2]
  set A_st : R3 := q1024ToR3 (-3300, 300, -108)
  set B_st : R3 := bStapleCornerPt
  set C_st : R3 := q1024ToR3 (300, 300, -76)
  have hA_st_599 : q599040ToR3 (-1930500, 175500, -63180) = A_st := by
    simpa [A_st] using hQ1024_eq (-3300, 300, -108)
  have hB_st_599 : q599040ToR3 (-760500, 175500, -44460) = B_st := by
    simpa [B_st, bStapleCornerPt] using hQ1024_eq (-1300, 300, -76)
  have hC_st_599 : q599040ToR3 (175500, 175500, -44460) = C_st := by
    simpa [C_st] using hQ1024_eq (300, 300, -76)
  let bWestStapleQ599040 : List (ℤ × ℤ × ℤ) :=
    bWestQ599040.take 5 ++ [(-760500, 175500, -44460)] ++ bWestQ599040.drop 5
  have hBst_map : bWestStapleVerts = bWestStapleQ599040.map q599040ToR3 := by
    unfold bWestStapleVerts
    rw [hBw_map, ← hMapTake q599040ToR3 5 bWestQ599040, ← hMapDrop q599040ToR3 5 bWestQ599040,
        show bStapleCornerPt = B_st from rfl, ← hB_st_599]
    simp only [bWestStapleQ599040, List.map_append, List.map_cons, List.map_nil]
  have hBwQ_split : bWestQ599040 = bWestQ599040.take 4 ++
      [(-1930500, 175500, -63180), (175500, 175500, -44460)] ++ bWestQ599040.drop 6 := by decide
  have hBstQ_split : bWestStapleQ599040 = bWestQ599040.take 4 ++
      [(-1930500, 175500, -63180), (-760500, 175500, -44460), (175500, 175500, -44460)] ++
      bWestQ599040.drop 6 := by decide
  set L₁_bw : List R3 := (bWestQ599040.take 4).map q599040ToR3
  set L₂_bw : List R3 := (bWestQ599040.drop 6).map q599040ToR3
  have hBw_split : bWestVerts = L₁_bw ++ [A_st, C_st] ++ L₂_bw := by
    rw [hBw_map]; conv_lhs => rw [hBwQ_split]
    simp only [List.map_append, List.map_cons, List.map_nil, hA_st_599, hC_st_599, L₁_bw, L₂_bw]
  have hBst_split : bWestStapleVerts = L₁_bw ++ [A_st, B_st, C_st] ++ L₂_bw := by
    rw [hBst_map]; conv_lhs => rw [hBstQ_split]
    simp only [List.map_append, List.map_cons, List.map_nil, hA_st_599, hB_st_599, hC_st_599,
      L₁_bw, L₂_bw]
  
  have hNotCol_st : ¬ Collinear ℝ ({A_st, B_st, C_st} : Set R3) := by
    intro hCol
    rw [collinear_iff_of_mem (show A_st ∈ ({A_st, B_st, C_st} : Set R3) by simp)] at hCol
    rcases hCol with ⟨v, hv⟩
    rcases hv B_st (by simp) with ⟨rB, hrB⟩
    rcases hv C_st (by simp) with ⟨rC, hrC⟩
    rw [vadd_eq_add] at hrB hrC
    have hB0 : B_st 0 = (rB • v + A_st) 0 := congrArg (fun x : R3 => x 0) hrB
    have hB2 : B_st 2 = (rB • v + A_st) 2 := congrArg (fun x : R3 => x 2) hrB
    have hC0 : C_st 0 = (rC • v + A_st) 0 := congrArg (fun x : R3 => x 0) hrC
    have hC2 : C_st 2 = (rC • v + A_st) 2 := congrArg (fun x : R3 => x 2) hrC
    simp only [A_st, B_st, C_st, bStapleCornerPt, q1024ToR3, hMk0, hMk2,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hB0 hB2 hC0 hC2
    have hdet : (rB * v 0) * (rC * v 2) = (rC * v 0) * (rB * v 2) := by ring
    nlinarith
  let H_st : Set R3 := {q : R3 | q 1 = (300 / 1024 : ℝ) ∧
    (-3300 / 1024 : ℝ) ≤ q 0 ∧ q 0 ≤ (300 / 1024 : ℝ) ∧
    (-108 / 1024 : ℝ) ≤ q 2 ∧ q 2 ≤ (-76 / 1024 : ℝ)}
  have hConv_Hst : Convex ℝ H_st := by
    rintro x ⟨hx1, hx0a, hx0b, hx2a, hx2b⟩ y ⟨hy1, hy0a, hy0b, hy2a, hy2b⟩ a b ha hb hab
    have hc0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := by simp
    have hc1 : (a • x + b • y) 1 = a * x 1 + b * y 1 := by simp
    have hc2 : (a • x + b • y) 2 = a * x 2 + b * y 2 := by simp
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hc1, hx1, hy1]; linear_combination (300 / 1024 : ℝ) * hab
    · rw [hc0]; nlinarith
    · rw [hc0]; nlinarith
    · rw [hc2]; nlinarith
    · rw [hc2]; nlinarith
  have hTst_sub : T_st ⊆ H_st := by
    apply convexHull_min _ hConv_Hst
    intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl <;>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      norm_num [bStapleCornerPt, q1024ToR3, hMk0, hMk1, hMk2]
  have hDisj_Tst_tor : Disjoint T_st rbgTorus3 := by
    rw [Set.disjoint_left]
    intro x hxT hxTor
    have hx2 : x 2 ≤ (-76 / 1024 : ℝ) := (hTst_sub hxT).2.2.2.2
    have htor2 : -(1 / 16 : ℝ) ≤ x 2 := (abs_le.mp hxTor.2.2).1
    linarith
  have hDisj_Tst_Gw : Disjoint T_st (westShearMap 1 '' S_G) := by
    rw [Set.disjoint_left]
    rintro q hqT ⟨p, hpG, rfl⟩
    obtain ⟨hq1, hq0_lo, hq0_hi, _, hq2_hi⟩ := hTst_sub hqT
    have hp1 : p 1 = (300 / 1024 : ℝ) := by simpa [westShearMap, hMk1] using hq1
    have hp2 : p 2 ≤ (-76 / 1024 : ℝ) := by simpa [westShearMap, hMk2] using hq2_hi
    rcases hInv.2.2 p hpG hp1 with hlt | hgt | ⟨_, _, hz_hi⟩ <;> linarith
  
  have hBwQ_len : bWestQ599040.length = 40 := by decide
  have hBw_len : bWestVerts.length = 40 := by simp [hBw_map, hBwQ_len]
  have hBwBoxSep : (List.range 40).all (fun i =>
    decide (i = 3 ∨ i = 4 ∨ i = 5) ||
    (let a := bWestQ599040.getD i (0, 0, 0)
     let b := bWestQ599040.getD ((i + 1) % 40) (0, 0, 0)
     decide ((a.2.1 < 175500 ∧ b.2.1 < 175500) ∨
       (175500 < a.2.1 ∧ 175500 < b.2.1) ∨
       (-44460 < a.2.2 ∧ -44460 < b.2.2)))) = true := by decide
  have hBwQ3 : bWestQ599040.getD 3 (0, 0, 0) = (-2467530, -130455, -63180) := by decide
  have hBwQ4 : bWestQ599040.getD 4 (0, 0, 0) = (-1930500, 175500, -63180) := by decide
  have hBwQ5 : bWestQ599040.getD 5 (0, 0, 0) = (175500, 175500, -44460) := by decide
  have hBwQ6 : bWestQ599040.getD 6 (0, 0, 0) = (175500, 175500, 63180) := by decide
  have hBw_inter_Tst : plPolyImage bWestVerts ∩ T_st = segment ℝ A_st C_st := by
    rw [(hPlCurveTools bWestVerts (by omega)).1]
    apply Set.Subset.antisymm
    · rintro x ⟨hxU, hxT⟩
      obtain ⟨hx1, _, _, _, hx2_hi⟩ := hTst_sub hxT
      rcases Set.mem_iUnion.mp hxU with ⟨⟨i, hi⟩, hxi⟩
      dsimp at hxi
      have hi40 : i < 40 := by omega
      rw [hGetElem_eq_getD0, hGetElem_eq_getD0, hBw_len, hBw_map,
          hMap599_getD _ _ (by omega), hMap599_getD _ _ (by omega)] at hxi
      have hall := List.all_eq_true.mp hBwBoxSep i (List.mem_range.mpr hi40)
      dsimp at hall
      rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hall
      rcases hall with (rfl | rfl | rfl) | hsep
      · 
        have hm : (3 + 1) % 40 = 4 := rfl
        rw [hm, hBwQ3, hBwQ4, hA_st_599, segment_eq_image] at hxi
        rcases hxi with ⟨t, ⟨ht0, ht1⟩, rfl⟩
        have hy_eq : ((1 - t) • q599040ToR3 (-2467530, -130455, -63180) + t • A_st) 1 =
            (300 / 1024 : ℝ) := hx1
        simp only [hComb1, hQ5_1, A_st, q1024ToR3, hMk1] at hy_eq
        have ht_one : t = 1 := by linarith
        subst ht_one; simp only [sub_self, zero_smul, one_smul, zero_add]
        exact left_mem_segment ℝ A_st C_st
      · 
        have hm : (4 + 1) % 40 = 5 := rfl
        rwa [hm, hBwQ4, hBwQ5, hA_st_599, hC_st_599] at hxi
      · 
        have hm : (5 + 1) % 40 = 6 := rfl
        rw [hm, hBwQ5, hBwQ6, hC_st_599, segment_eq_image] at hxi
        rcases hxi with ⟨t, ⟨ht0, ht1⟩, rfl⟩
        have hz_le : ((1 - t) • C_st + t • q599040ToR3 (175500, 175500, 63180)) 2 ≤
            (-76 / 1024 : ℝ) := hx2_hi
        simp only [hComb2, hQ5_2, C_st, q1024ToR3, hMk2] at hz_le
        have ht_zero : t = 0 := by linarith
        subst ht_zero; simp only [sub_zero, one_smul, zero_smul, add_zero]
        exact right_mem_segment ℝ A_st C_st
      · 
        rw [segment_eq_image] at hxi
        rcases hxi with ⟨t, ⟨ht0, ht1⟩, rfl⟩
        set qa := bWestQ599040.getD i (0, 0, 0)
        set qb := bWestQ599040.getD ((i + 1) % 40) (0, 0, 0)
        rcases hsep with ⟨hay, hby⟩ | ⟨hay, hby⟩ | ⟨haz, hbz⟩
        · dsimp only at hx1; simp only [hComb1, hQ5_1] at hx1
          exact absurd hx1 (ne_of_lt (hConv_lt ht0 ht1
            (hScale_lt hay (by norm_num)) (hScale_lt hby (by norm_num))))
        · dsimp only at hx1; simp only [hComb1, hQ5_1] at hx1
          exact absurd hx1 (ne_of_gt (hConv_gt ht0 ht1
            (hScale_gt hay (by norm_num)) (hScale_gt hby (by norm_num))))
        · dsimp only at hx2_hi; simp only [hComb2, hQ5_2] at hx2_hi
          exact False.elim (not_lt_of_ge hx2_hi (hConv_gt ht0 ht1
            (hScale_gt haz (by norm_num)) (hScale_gt hbz (by norm_num))))
    · intro x hxSeg
      refine ⟨?_, segment_subset_convexHull (by simp [A_st]) (by simp [C_st]) hxSeg⟩
      refine Set.mem_iUnion.mpr ⟨⟨4, by omega⟩, ?_⟩
      dsimp
      rw [hGetElem_eq_getD0, hGetElem_eq_getD0, hBw_len]
      have hm : (4 + 1) % 40 = 5 := rfl
      rw [hm, hBw_map, hMap599_getD _ _ (by omega), hMap599_getD _ _ (by omega),
          hBwQ4, hBwQ5, hA_st_599, hC_st_599]
      exact hxSeg
  have hExpand_Bst : ∀ avoid_extra : Set R3, Disjoint T_st avoid_extra →
      AvoidElementaryExpand (rbgTorus3 ∪ avoid_extra) bWestVerts bWestStapleVerts := by
    intro avoid_extra hDisjEx
    exact ⟨L₁_bw, A_st, B_st, C_st, L₂_bw, hBw_split, hBst_split, hNotCol_st, hBw_inter_Tst,
      Set.disjoint_union_right.mpr ⟨hDisj_Tst_tor, hDisjEx⟩⟩
  
  have hSimple_Bst_and_sub :
      IsSimplePoly bWestStapleVerts ∧ plPolyImage bWestStapleVerts ⊆ plPolyImage bWestVerts ∪ T_st := by
    obtain ⟨hImgBw, hIffBw⟩ := hPlCurveTools bWestVerts (by omega)
    have hSegBw : SegmentSimple bWestVerts := hIffBw.mp hSimple_Bw
    have hEqBw : L₁_bw ++ [A_st, C_st] ++ L₂_bw = L₁_bw ++ (A_st :: C_st :: L₂_bw) := by
      simp [List.append_assoc]
    rw [hBw_split, hEqBw] at hSegBw
    obtain ⟨hSegW1, hUW1⟩ := hAppendSwap L₁_bw (A_st :: C_st :: L₂_bw) hSegBw
    have hW1_eq : (A_st :: C_st :: L₂_bw) ++ L₁_bw = A_st :: C_st :: (L₂_bw ++ L₁_bw) := rfl
    rw [hW1_eq] at hSegW1 hUW1
    have hAB_ne : A_st ≠ B_st := by
      intro h; have := congrArg (fun x : R3 => x 0) h
      norm_num [A_st, B_st, bStapleCornerPt, q1024ToR3, hMk0] at this
    have hBC_ne : B_st ≠ C_st := by
      intro h; have := congrArg (fun x : R3 => x 0) h
      norm_num [B_st, C_st, bStapleCornerPt, q1024ToR3, hMk0] at this
    have hAB_sub : segment ℝ A_st B_st ⊆ T_st :=
      segment_subset_convexHull (by simp [A_st]) (by simp [B_st])
    have hBC_sub : segment ℝ B_st C_st ⊆ T_st :=
      segment_subset_convexHull (by simp [B_st]) (by simp [C_st])
    have hAB_BC : segment ℝ A_st B_st ∩ segment ℝ B_st C_st ⊆ {B_st} := by
      rw [segment_eq_image, segment_eq_image]
      rintro _ ⟨⟨u, ⟨hu0, hu1⟩, rfl⟩, ⟨v, ⟨hv0, hv1⟩, heq⟩⟩
      have hz := congrArg (fun x : R3 => x 2) heq
      simp only [hComb2, A_st, B_st, C_st, bStapleCornerPt, q1024ToR3, hMk2] at hz
      have hu_one : u = 1 := by linarith
      subst hu_one; simp
    have hC_not_AB : C_st ∉ segment ℝ A_st B_st := by
      rw [segment_eq_image]
      rintro ⟨u, ⟨hu0, hu1⟩, heq⟩
      have hx := congrArg (fun x : R3 => x 0) heq
      simp only [hComb0, A_st, B_st, C_st, bStapleCornerPt, q1024ToR3, hMk0] at hx
      linarith
    have hA_not_BC : A_st ∉ segment ℝ B_st C_st := by
      rw [segment_eq_image]
      rintro ⟨v, ⟨hv0, hv1⟩, heq⟩
      have hz := congrArg (fun x : R3 => x 2) heq
      simp only [hComb2, A_st, B_st, C_st, bStapleCornerPt, q1024ToR3, hMk2] at hz
      linarith
    have hCap : plEdgeUnion (A_st :: C_st :: (L₂_bw ++ L₁_bw)) ∩ T_st ⊆ segment ℝ A_st C_st := by
      rw [hUW1, ← hEqBw, ← hBw_split, ← hImgBw, hBw_inter_Tst]
    obtain ⟨hSegW2, hSubW2, _⟩ := hHeadReplace A_st B_st C_st (L₂_bw ++ L₁_bw) T_st
      hSegW1 hAB_ne hBC_ne hAB_sub hBC_sub hAB_BC hC_not_AB hA_not_BC hCap
    have hW2_eq : A_st :: B_st :: C_st :: (L₂_bw ++ L₁_bw) = ([A_st, B_st, C_st] ++ L₂_bw) ++ L₁_bw := by
      simp
    rw [hW2_eq] at hSegW2 hSubW2
    obtain ⟨hSegBst, hUBst⟩ := hAppendSwap ([A_st, B_st, C_st] ++ L₂_bw) L₁_bw hSegW2
    have hBst_assoc : L₁_bw ++ ([A_st, B_st, C_st] ++ L₂_bw) = bWestStapleVerts := by
      rw [hBst_split]; simp [List.append_assoc]
    rw [hBst_assoc] at hSegBst hUBst
    obtain ⟨hImgBst, hIffBst⟩ := hPlCurveTools bWestStapleVerts hSegBst.1
    refine ⟨hIffBst.mpr hSegBst, ?_⟩
    rw [hImgBst, hUBst, hImgBw, hBw_split, hEqBw, ← hUW1]
    exact hSubW2
  obtain ⟨hSimple_Bst, hImg_Bst_sub⟩ := hSimple_Bst_and_sub
  have hDisj_Bst_Gw : Disjoint (plPolyImage bWestStapleVerts) (westShearMap 1 '' S_G) :=
    Disjoint.mono_left hImg_Bst_sub (Set.disjoint_union_left.mpr ⟨hDisj_Bw_Gw, hDisj_Tst_Gw⟩)
  clear hBw_inter_Tst hBwQ6 hBwQ5 hBwQ4 hBwQ3 hBwBoxSep hBw_len hBwQ_len
    hDisj_Tst_tor hTst_sub hConv_Hst H_st hNotCol_st hBst_split hBw_split L₂_bw L₁_bw
    hBstQ_split hBwQ_split hBw_map hSubZBinary hSubWestSlabs hBsubLen hBsubQLen
    hEdgeAffPush hHeadReplace hAppendSwap hCyclicStep

  
  
  
  have hZTgt_lo : ∀ z : ℝ, z ≤ (136 / 1024 : ℝ) →
      zLiftTargetScalar z = (840 / 1024 : ℝ) + (1 / 8 : ℝ) * z := by
    intro z hz; unfold zLiftTargetScalar
    split_ifs with h
    · ring
    · exact absurd hz h
  have hZTgt_hi : ∀ z : ℝ, (136 / 1024 : ℝ) ≤ z →
      zLiftTargetScalar z = z + (721 / 1024 : ℝ) := by
    intro z hz; unfold zLiftTargetScalar
    split_ifs with h
    · linarith
    · ring
  have hZTgt_ge : ∀ z : ℝ, z + (721 / 1024 : ℝ) ≤ zLiftTargetScalar z := by
    intro z; unfold zLiftTargetScalar
    split_ifs with h <;> linarith
  let gLift : ℝ → ℝ → ℝ := fun lam z => (1 - lam) * z + lam * zLiftTargetScalar z
  have hgLift_ge : ∀ {lam : ℝ}, lam ∈ Set.Icc (0 : ℝ) 1 → ∀ z : ℝ, z ≤ gLift lam z := by
    intro lam ⟨hlam0, _⟩ z
    dsimp [gLift]
    have h := hZTgt_ge z
    nlinarith
  have hgLift_mono : ∀ {lam : ℝ}, lam ∈ Set.Icc (0 : ℝ) 1 → StrictMono (gLift lam) := by
    intro lam ⟨hlam0, hlam1⟩
    have hLo : ∀ a b : ℝ, a < b → b ≤ (136 / 1024 : ℝ) → gLift lam a < gLift lam b := by
      intro a b hab hb
      dsimp [gLift]
      rw [hZTgt_lo a (le_of_lt (lt_of_lt_of_le hab hb)), hZTgt_lo b hb]
      nlinarith
    have hHi : ∀ a b : ℝ, (136 / 1024 : ℝ) ≤ a → a < b → gLift lam a < gLift lam b := by
      intro a b ha hab
      dsimp [gLift]
      rw [hZTgt_hi a ha, hZTgt_hi b (le_of_lt (lt_of_le_of_lt ha hab))]
      nlinarith
    intro z₁ z₂ hz
    by_cases h2 : z₂ ≤ (136 / 1024 : ℝ)
    · exact hLo z₁ z₂ hz h2
    · by_cases h1 : (136 / 1024 : ℝ) ≤ z₁
      · exact hHi z₁ z₂ h1 hz
      · exact lt_trans (hLo z₁ (136 / 1024) (by linarith) le_rfl)
          (hHi (136 / 1024) z₂ le_rfl (by linarith))
  have hZLift_inj : ∀ {lam : ℝ}, lam ∈ Set.Icc (0 : ℝ) 1 → Function.Injective (zLiftMap lam) := by
    intro lam hlam x y hxy
    have h0 := congrArg (fun u : R3 => u 0) hxy
    have h1 := congrArg (fun u : R3 => u 1) hxy
    have h2 := congrArg (fun u : R3 => u 2) hxy
    simp only [zLiftMap, hMk0, hMk1, hMk2] at h0 h1 h2
    exact hR3_ext x y h0 h1 ((hgLift_mono hlam).injective h2)
  have hBstQ_len : bWestStapleQ599040.length = 41 := by decide
  have hBst_len : bWestStapleVerts.length = 41 := by simp [hBst_map, hBstQ_len]
  have hBh_len : bHighVerts.length = 41 := by simp [bHighVerts, hBst_len]
  have hBstZSlabs : (List.range 41).all (fun j =>
    decide (j = 4 ∨ j = 5 ∨ j = 6) ||
    (let a := bWestStapleQ599040.getD j (0, 0, 0)
     let b := bWestStapleQ599040.getD ((j + 1) % 41) (0, 0, 0)
     decide ((a.2.2 ≤ 79560 ∧ b.2.2 ≤ 79560) ∨
       (79560 ≤ a.2.2 ∧ 79560 ≤ b.2.2)))) = true := by decide
  have hBstMixedSep : (List.range 41).all (fun j =>
    decide (j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) ||
    (let a := bWestStapleQ599040.getD j (0, 0, 0)
     let b := bWestStapleQ599040.getD ((j + 1) % 41) (0, 0, 0)
     decide ((a.2.1 < 175500 ∧ b.2.1 < 175500) ∨
       (175500 < a.2.1 ∧ 175500 < b.2.1) ∨
       (175500 < a.1 ∧ 175500 < b.1) ∨
       (-760500 < a.1 ∧ a.1 < 175500 ∧ -760500 < b.1 ∧ b.1 < 175500 ∧
        -44460 < a.2.2 ∧ -44460 < b.2.2)))) = true := by decide
  have hBstTorSep : (List.range 41).all (fun j =>
    decide (j = 4 ∨ j = 5 ∨ j = 6) ||
    (let a := bWestStapleQ599040.getD j (0, 0, 0)
     let b := bWestStapleQ599040.getD ((j + 1) % 41) (0, 0, 0)
     decide ((a.1 ≤ -702000 ∧ b.1 ≤ -702000) ∨
       (63180 ≤ a.2.2 ∧ 63180 ≤ b.2.2)))) = true := by decide
  have hBstQ3 : bWestStapleQ599040.getD 3 (0, 0, 0) = (-2467530, -130455, -63180) := by decide
  have hBstQ4 : bWestStapleQ599040.getD 4 (0, 0, 0) = (-1930500, 175500, -63180) := by decide
  have hBstQ5 : bWestStapleQ599040.getD 5 (0, 0, 0) = (-760500, 175500, -44460) := by decide
  have hBstQ6 : bWestStapleQ599040.getD 6 (0, 0, 0) = (175500, 175500, -44460) := by decide
  have hBstQ7 : bWestStapleQ599040.getD 7 (0, 0, 0) = (175500, 175500, 63180) := by decide
  have hBstQ8 : bWestStapleQ599040.getD 8 (0, 0, 0) = (-360945, -131625, 63180) := by decide

  have hZLiftHom : ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      IsSimplePoly (lerpVerts bWestStapleVerts bHighVerts lam) ∧
      Disjoint (plPolyImage (lerpVerts bWestStapleVerts bHighVerts lam))
        ((zLiftMap lam ∘ westShearMap 1) '' S_G) ∧
      Disjoint (plPolyImage (lerpVerts bWestStapleVerts bHighVerts lam)) rbgTorus3 ∧
      Disjoint ((zLiftMap lam ∘ westShearMap 1) '' S_G) rbgTorus3 := by
    intro lam hlam
    set Bl : List R3 := lerpVerts bWestStapleVerts bHighVerts lam
    have hBl_len : Bl.length = 41 := by
      simp [Bl, lerpVerts, hBst_len, hBh_len]
    have hBl_getD : ∀ (k : ℕ), k < 41 →
        Bl.getD k 0 =
          if k = 5 ∨ k = 6 then bWestStapleVerts.getD k 0
          else zLiftMap lam (bWestStapleVerts.getD k 0) := by
      intro k hk
      rw [List.getD_eq_getElem Bl 0 (by omega),
          List.getD_eq_getElem bWestStapleVerts 0 (by omega)]
      have hbh_k : bHighVerts[k]'(by omega) =
          if k = 5 ∨ k = 6 then bWestStapleVerts[k]'(by omega)
          else zLiftMap 1 (bWestStapleVerts[k]'(by omega)) := by
        unfold bHighVerts
        simp only [List.getElem_map, List.getElem_range]
        rw [List.getD_eq_getElem bWestStapleVerts 0 (by omega)]
      have hzip : Bl[k]'(by omega) =
          (1 - lam) • (bWestStapleVerts[k]'(by omega)) + lam • (bHighVerts[k]'(by omega)) := by
        simp [Bl, lerpVerts]
      rw [hzip, hbh_k]
      set v := bWestStapleVerts[k]'(by omega)
      split_ifs with h56
      · rw [sub_smul, one_smul, sub_add_cancel]
      · apply hR3_ext <;> simp only [zLiftMap, hComb0, hComb1, hComb2, hMk0, hMk1, hMk2] <;> ring
    have hBst_getD599 : ∀ (k : ℕ), k < 41 →
        bWestStapleVerts.getD k 0 = q599040ToR3 (bWestStapleQ599040.getD k (0, 0, 0)) := by
      intro k hk
      rw [hBst_map]
      exact hMap599_getD bWestStapleQ599040 k (by omega)
    
    have hNonStapleEdge : ∀ (j : ℕ), j < 41 → ¬ (j = 4 ∨ j = 5 ∨ j = 6) →
        segment ℝ (Bl.getD j 0) (Bl.getD ((j + 1) % 41) 0) =
        zLiftMap lam '' segment ℝ (bWestStapleVerts.getD j 0)
          (bWestStapleVerts.getD ((j + 1) % 41) 0) := by
      intro j hj hnot
      have hj_not56 : ¬ (j = 5 ∨ j = 6) := by omega
      have hj1_not56 : ¬ ((j + 1) % 41 = 5 ∨ (j + 1) % 41 = 6) := by
        by_cases hj40 : j < 40
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · have : j = 40 := by omega
          subst this; decide
      rw [hBl_getD j hj, ite_eq_right_iff.mpr (fun h => absurd h hj_not56),
          hBl_getD ((j + 1) % 41) (Nat.mod_lt _ (by omega)),
          ite_eq_right_iff.mpr (fun h => absurd h hj1_not56)]
      have hall := List.all_eq_true.mp hBstZSlabs j (List.mem_range.mpr hj)
      dsimp at hall
      rw [Bool.or_eq_true, decide_eq_true_eq] at hall
      have hslab := hall.resolve_left hnot
      rw [decide_eq_true_eq] at hslab
      set u := bWestStapleVerts.getD j 0
      set v := bWestStapleVerts.getD ((j + 1) % 41) 0
      have hu2 : u 2 = ((bWestStapleQ599040.getD j (0, 0, 0)).2.2 : ℝ) / 599040 := by
        dsimp only [u]; rw [hBst_getD599 j hj, hQ5_2]
      have hv2 : v 2 = ((bWestStapleQ599040.getD ((j + 1) % 41) (0, 0, 0)).2.2 : ℝ) / 599040 := by
        dsimp only [v]; rw [hBst_getD599 _ (Nat.mod_lt _ (by omega)), hQ5_2]
      have hAff : ∀ α ∈ Set.Icc (0 : ℝ) 1,
          zLiftMap lam ((1 - α) • u + α • v) = (1 - α) • zLiftMap lam u + α • zLiftMap lam v := by
        intro α ⟨hα0, hα1⟩
        apply hR3_ext
        · simp [zLiftMap, hMk0, hComb0]
        · simp [zLiftMap, hMk1, hComb1]
        · simp only [zLiftMap, hMk2, hComb2]
          rcases hslab with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have hu_lo : u 2 ≤ (136 / 1024 : ℝ) := by rw [hu2]; exact hScale_le ha (by norm_num)
            have hv_lo : v 2 ≤ (136 / 1024 : ℝ) := by rw [hv2]; exact hScale_le hb (by norm_num)
            have hz_lo : (1 - α) * u 2 + α * v 2 ≤ (136 / 1024 : ℝ) := hConv_le hα0 hα1 hu_lo hv_lo
            rw [hZTgt_lo _ hz_lo, hZTgt_lo _ hu_lo, hZTgt_lo _ hv_lo]; ring
          · have hu_hi : (136 / 1024 : ℝ) ≤ u 2 := by rw [hu2]; exact hScale_ge ha (by norm_num)
            have hv_hi : (136 / 1024 : ℝ) ≤ v 2 := by rw [hv2]; exact hScale_ge hb (by norm_num)
            have hz_hi : (136 / 1024 : ℝ) ≤ (1 - α) * u 2 + α * v 2 := hConv_ge hα0 hα1 hu_hi hv_hi
            rw [hZTgt_hi _ hz_hi, hZTgt_hi _ hu_hi, hZTgt_hi _ hv_hi]; ring
      rw [segment_eq_image, segment_eq_image, ← Set.image_comp]
      ext r; simp only [Set.mem_image, Function.comp_apply]
      constructor
      · rintro ⟨α, hα, rfl⟩; exact ⟨α, hα, hAff α hα⟩
      · rintro ⟨α, hα, rfl⟩; exact ⟨α, hα, (hAff α hα).symm⟩
    
    have hBl4 : Bl.getD 4 0 =
        BraidClosure.mkR3 (-3300 / 1024) (300 / 1024) (gLift lam (-108 / 1024)) := by
      rw [hBl_getD 4 (by omega), ite_eq_right_iff.mpr (fun h => by omega),
          hBst_getD599 4 (by omega), hBstQ4, hA_st_599]
      apply hR3_ext <;> simp [zLiftMap, A_st, q1024ToR3, hMk0, hMk1, hMk2, gLift]
    have hBl5 : Bl.getD 5 0 = B_st := by
      rw [hBl_getD 5 (by omega), ite_eq_left_iff.mpr (fun h => absurd (Or.inl rfl) h),
          hBst_getD599 5 (by omega), hBstQ5, hB_st_599]
    have hBl6 : Bl.getD 6 0 = C_st := by
      rw [hBl_getD 6 (by omega), ite_eq_left_iff.mpr (fun h => absurd (Or.inr rfl) h),
          hBst_getD599 6 (by omega), hBstQ6, hC_st_599]
    have hBl7 : Bl.getD 7 0 =
        BraidClosure.mkR3 (300 / 1024) (300 / 1024) (gLift lam (108 / 1024)) := by
      rw [hBl_getD 7 (by omega), ite_eq_right_iff.mpr (fun h => by omega),
          hBst_getD599 7 (by omega), hBstQ7]
      have h7 : q599040ToR3 (175500, 175500, 63180) = q1024ToR3 (300, 300, 108) := by
        simpa using hQ1024_eq (300, 300, 108)
      rw [h7]
      apply hR3_ext <;> simp [zLiftMap, q1024ToR3, hMk0, hMk1, hMk2, gLift]
    have hg108 : (108 / 1024 : ℝ) ≤ gLift lam (108 / 1024) := hgLift_ge hlam (108 / 1024)
    
    have hEdge4_spec : ∀ r ∈ segment ℝ (Bl.getD 4 0) (Bl.getD 5 0),
        r 1 = (300 / 1024 : ℝ) ∧ (-3300 / 1024 : ℝ) ≤ r 0 ∧ r 0 ≤ (-1300 / 1024 : ℝ) ∧
        (r 0 = (-3300 / 1024 : ℝ) → r = Bl.getD 4 0) ∧
        (r 0 = (-1300 / 1024 : ℝ) → r = Bl.getD 5 0) := by
      intro r hr
      rw [segment_eq_image] at hr
      rcases hr with ⟨t, ⟨ht0, ht1⟩, rfl⟩
      dsimp only
      have hc0 : ((1 - t) • Bl.getD 4 0 + t • Bl.getD 5 0) 0 =
          (1 - t) * (-3300 / 1024) + t * (-1300 / 1024) := by
        rw [hComb0, hBl4, hBl5]; simp only [B_st, bStapleCornerPt, q1024ToR3, hMk0]; push_cast; ring
      have hc1 : ((1 - t) • Bl.getD 4 0 + t • Bl.getD 5 0) 1 = (300 / 1024 : ℝ) := by
        rw [hComb1, hBl4, hBl5]; simp only [B_st, bStapleCornerPt, q1024ToR3, hMk1]; ring
      refine ⟨hc1, by rw [hc0]; exact hConv_ge ht0 ht1 le_rfl (by norm_num),
        by rw [hc0]; exact hConv_le ht0 ht1 (by norm_num) le_rfl, ?_, ?_⟩
      · intro hx0; rw [hc0] at hx0; have ht : t = 0 := by linarith
        subst ht; simp only [sub_zero, one_smul, zero_smul, add_zero]
      · intro hx0; rw [hc0] at hx0; have ht : t = 1 := by linarith
        subst ht; simp only [sub_self, zero_smul, one_smul, zero_add]
    have hEdge5_spec : ∀ r ∈ segment ℝ (Bl.getD 5 0) (Bl.getD 6 0),
        r 1 = (300 / 1024 : ℝ) ∧ r 2 = (-76 / 1024 : ℝ) ∧
        (-1300 / 1024 : ℝ) ≤ r 0 ∧ r 0 ≤ (300 / 1024 : ℝ) ∧
        (r 0 = (-1300 / 1024 : ℝ) → r = Bl.getD 5 0) ∧
        (r 0 = (300 / 1024 : ℝ) → r = Bl.getD 6 0) := by
      intro r hr
      rw [segment_eq_image] at hr
      rcases hr with ⟨t, ⟨ht0, ht1⟩, rfl⟩
      dsimp only
      have hc0 : ((1 - t) • Bl.getD 5 0 + t • Bl.getD 6 0) 0 =
          (1 - t) * (-1300 / 1024) + t * (300 / 1024) := by
        rw [hComb0, hBl5, hBl6]; simp only [B_st, C_st, bStapleCornerPt, q1024ToR3, hMk0]; push_cast; ring
      have hc1 : ((1 - t) • Bl.getD 5 0 + t • Bl.getD 6 0) 1 = (300 / 1024 : ℝ) := by
        rw [hComb1, hBl5, hBl6]; simp only [B_st, C_st, bStapleCornerPt, q1024ToR3, hMk1]; ring
      have hc2 : ((1 - t) • Bl.getD 5 0 + t • Bl.getD 6 0) 2 = (-76 / 1024 : ℝ) := by
        rw [hComb2, hBl5, hBl6]; simp only [B_st, C_st, bStapleCornerPt, q1024ToR3, hMk2]; ring
      refine ⟨hc1, hc2, by rw [hc0]; exact hConv_ge ht0 ht1 le_rfl (by norm_num),
        by rw [hc0]; exact hConv_le ht0 ht1 (by norm_num) le_rfl, ?_, ?_⟩
      · intro hx0; rw [hc0] at hx0; have ht : t = 0 := by linarith
        subst ht; simp only [sub_zero, one_smul, zero_smul, add_zero]
      · intro hx0; rw [hc0] at hx0; have ht : t = 1 := by linarith
        subst ht; simp only [sub_self, zero_smul, one_smul, zero_add]
    have hEdge6_spec : ∀ r ∈ segment ℝ (Bl.getD 6 0) (Bl.getD 7 0),
        r 0 = (300 / 1024 : ℝ) ∧ r 1 = (300 / 1024 : ℝ) ∧ (-76 / 1024 : ℝ) ≤ r 2 ∧
        (r 2 = (-76 / 1024 : ℝ) → r = Bl.getD 6 0) ∧
        (r 2 = gLift lam (108 / 1024) → r = Bl.getD 7 0) := by
      intro r hr
      rw [segment_eq_image] at hr
      rcases hr with ⟨t, ⟨ht0, ht1⟩, rfl⟩
      dsimp only
      have hc0 : ((1 - t) • Bl.getD 6 0 + t • Bl.getD 7 0) 0 = (300 / 1024 : ℝ) := by
        rw [hComb0, hBl6, hBl7]; simp only [C_st, q1024ToR3, hMk0]; ring
      have hc1 : ((1 - t) • Bl.getD 6 0 + t • Bl.getD 7 0) 1 = (300 / 1024 : ℝ) := by
        rw [hComb1, hBl6, hBl7]; simp only [C_st, q1024ToR3, hMk1]; ring
      have hc2 : ((1 - t) • Bl.getD 6 0 + t • Bl.getD 7 0) 2 =
          (1 - t) * (-76 / 1024) + t * gLift lam (108 / 1024) := by
        rw [hComb2, hBl6, hBl7]; simp only [C_st, q1024ToR3, hMk2]; push_cast; ring
      refine ⟨hc0, hc1, by rw [hc2]; exact hConv_ge ht0 ht1 le_rfl (by linarith [hg108]), ?_, ?_⟩
      · intro hz0; rw [hc2] at hz0
        have hpos : 0 < gLift lam (108 / 1024) - (-76 / 1024 : ℝ) := by linarith [hg108]
        have ht_mul : t * (gLift lam (108 / 1024) - (-76 / 1024 : ℝ)) = 0 := by linarith
        have ht : t = 0 := (mul_eq_zero.mp ht_mul).resolve_right (ne_of_gt hpos)
        subst ht; simp only [sub_zero, one_smul, zero_smul, add_zero]
      · intro hz0; rw [hc2] at hz0
        have hpos : 0 < gLift lam (108 / 1024) - (-76 / 1024 : ℝ) := by linarith [hg108]
        have ht_mul : (1 - t) * (gLift lam (108 / 1024) - (-76 / 1024 : ℝ)) = 0 := by linarith
        have ht : t = 1 := by
          have := (mul_eq_zero.mp ht_mul).resolve_right (ne_of_gt hpos)
          linarith
        subst ht; simp only [sub_self, zero_smul, one_smul, zero_add]
    
    have hMixedSep : ∀ (i j : ℕ), (i = 4 ∨ i = 5 ∨ i = 6) → j < 41 →
        ¬ (j = 4 ∨ j = 5 ∨ j = 6) →
        ∀ r ∈ segment ℝ (Bl.getD i 0) (Bl.getD ((i + 1) % 41) 0) ∩
              segment ℝ (Bl.getD j 0) (Bl.getD ((j + 1) % 41) 0),
        (i = 4 ∧ j = 3 ∧ r = Bl.getD 4 0) ∨
        (i = 6 ∧ j = 7 ∧ r = Bl.getD 7 0) := by
      intro i j hi hj hj_not r ⟨hri, hrj⟩
      rw [hNonStapleEdge j hj hj_not] at hrj
      rcases hrj with ⟨p₀, hp₀, rfl⟩
      have hr0_eq : (zLiftMap lam p₀) 0 = p₀ 0 := hMk0 _ _ _
      have hr1_eq : (zLiftMap lam p₀) 1 = p₀ 1 := hMk1 _ _ _
      have hr2_ge : p₀ 2 ≤ (zLiftMap lam p₀) 2 := hgLift_ge hlam (p₀ 2)
      have hp0_y_and_x : p₀ 1 = (300 / 1024 : ℝ) ∧
          (-3300 / 1024 : ℝ) ≤ (zLiftMap lam p₀) 0 ∧ (zLiftMap lam p₀) 0 ≤ (300 / 1024 : ℝ) := by
        rcases hi with rfl | rfl | rfl
        · have hm : (4 + 1) % 41 = 5 := rfl; rw [hm] at hri
          obtain ⟨hy, hx1, hx2, _, _⟩ := hEdge4_spec _ hri
          exact ⟨by linarith, hx1, by linarith⟩
        · have hm : (5 + 1) % 41 = 6 := rfl; rw [hm] at hri
          obtain ⟨hy, _, hx1, hx2, _, _⟩ := hEdge5_spec _ hri
          exact ⟨by linarith, by linarith, hx2⟩
        · have hm : (6 + 1) % 41 = 7 := rfl; rw [hm] at hri
          obtain ⟨hx, hy, _, _, _⟩ := hEdge6_spec _ hri
          exact ⟨by linarith, by linarith, by linarith⟩
      obtain ⟨hp0_1, hr0_lo, hr0_hi⟩ := hp0_y_and_x
      have hall := List.all_eq_true.mp hBstMixedSep j (List.mem_range.mpr hj)
      dsimp at hall
      rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hall
      rcases hall with hj37 | hbox
      · have hj37' : j = 3 ∨ j = 7 := by omega
        rcases hj37' with rfl | rfl
        · 
          have hm3 : (3 + 1) % 41 = 4 := rfl
          rw [hm3, hBst_getD599 3 (by omega), hBst_getD599 4 (by omega),
              hBstQ3, hBstQ4, segment_eq_image] at hp₀
          rcases hp₀ with ⟨t, ⟨ht0, ht1⟩, rfl⟩
          dsimp only at hp0_1 hri ⊢
          simp only [hComb1, hQ5_1] at hp0_1
          have ht_one : t = 1 := by linarith
          subst ht_one
          have hp_eq : (1 - (1 : ℝ)) • q599040ToR3 (-2467530, -130455, -63180) +
              (1 : ℝ) • q599040ToR3 (-1930500, 175500, -63180) = A_st := by
            simp only [sub_self, zero_smul, one_smul, zero_add, hA_st_599]
          rw [hp_eq] at hri ⊢
          have hr_eq_Bl4 : zLiftMap lam A_st = Bl.getD 4 0 := by
            rw [hBl_getD 4 (by omega), ite_eq_right_iff.mpr (fun h => by omega),
                hBst_getD599 4 (by omega), hBstQ4, hA_st_599]
          have hr_x : (zLiftMap lam A_st) 0 = (-3300 / 1024 : ℝ) := by
            simp [zLiftMap, A_st, q1024ToR3, hMk0]
          rcases hi with rfl | rfl | rfl
          · exact Or.inl ⟨rfl, rfl, hr_eq_Bl4⟩
          · have hm5 : (5 + 1) % 41 = 6 := rfl; rw [hm5] at hri
            have := (hEdge5_spec _ hri).2.2.1; linarith
          · have hm6 : (6 + 1) % 41 = 7 := rfl; rw [hm6] at hri
            have := (hEdge6_spec _ hri).1; linarith
        · 
          have hm7 : (7 + 1) % 41 = 8 := rfl
          rw [hm7, hBst_getD599 7 (by omega), hBst_getD599 8 (by omega),
              hBstQ7, hBstQ8, segment_eq_image] at hp₀
          rcases hp₀ with ⟨t, ⟨ht0, ht1⟩, rfl⟩
          dsimp only at hp0_1 hri ⊢
          simp only [hComb1, hQ5_1] at hp0_1
          have ht_zero : t = 0 := by linarith
          subst ht_zero
          set u7 := q599040ToR3 (175500, 175500, 63180)
          have hp_eq : (1 - (0 : ℝ)) • u7 + (0 : ℝ) • q599040ToR3 (-360945, -131625, 63180) = u7 := by
            simp only [sub_zero, one_smul, zero_smul, add_zero]
          rw [hp_eq] at hri ⊢
          have hr_eq_Bl7 : zLiftMap lam u7 = Bl.getD 7 0 := by
            rw [hBl_getD 7 (by omega), ite_eq_right_iff.mpr (fun h => by omega),
                hBst_getD599 7 (by omega), hBstQ7]
          have hr_x : (zLiftMap lam u7) 0 = (300 / 1024 : ℝ) := by
            simp [zLiftMap, u7, hQ5_0, hMk0]; norm_num
          have hr_z : (108 / 1024 : ℝ) ≤ (zLiftMap lam u7) 2 := by
            have hu7_2 : u7 2 = (108 / 1024 : ℝ) := by simp [u7, hQ5_2]; norm_num
            have := hgLift_ge hlam (u7 2)
            simpa [zLiftMap, hMk2, gLift, hu7_2] using this
          rcases hi with rfl | rfl | rfl
          · have hm4 : (4 + 1) % 41 = 5 := rfl; rw [hm4] at hri
            have := (hEdge4_spec _ hri).2.2.1; linarith
          · have hm5 : (5 + 1) % 41 = 6 := rfl; rw [hm5] at hri
            have := (hEdge5_spec _ hri).2.1; linarith
          · exact Or.inr ⟨rfl, rfl, hr_eq_Bl7⟩
      · 
        rw [hBst_getD599 j hj, hBst_getD599 ((j + 1) % 41) (Nat.mod_lt _ (by omega)),
            segment_eq_image] at hp₀
        rcases hp₀ with ⟨t, ⟨ht0, ht1⟩, rfl⟩
        dsimp only at hp0_1 hr0_eq hr2_ge hr0_lo hr0_hi hri
        set qa := bWestStapleQ599040.getD j (0, 0, 0)
        set qb := bWestStapleQ599040.getD ((j + 1) % 41) (0, 0, 0)
        rcases hbox with ⟨hay, hby⟩ | ⟨hay, hby⟩ | ⟨hax, hbx⟩ |
            ⟨hax1, hax2, hbx1, hbx2, haz, hbz⟩
        · simp only [hComb1, hQ5_1] at hp0_1
          exact absurd hp0_1 (ne_of_lt (hConv_lt ht0 ht1
            (hScale_lt hay (by norm_num)) (hScale_lt hby (by norm_num))))
        · simp only [hComb1, hQ5_1] at hp0_1
          exact absurd hp0_1 (ne_of_gt (hConv_gt ht0 ht1
            (hScale_gt hay (by norm_num)) (hScale_gt hby (by norm_num))))
        · rw [hr0_eq] at hr0_hi
          simp only [hComb0, hQ5_0] at hr0_hi
          exact False.elim (not_lt_of_ge hr0_hi (hConv_gt ht0 ht1
            (hScale_gt hax (by norm_num)) (hScale_gt hbx (by norm_num))))
        · have hx_gt : (-1300 / 1024 : ℝ) < (zLiftMap lam ((1 - t) • q599040ToR3 qa + t • q599040ToR3 qb)) 0 := by
            rw [hr0_eq, hComb0, hQ5_0, hQ5_0]
            exact hConv_gt ht0 ht1 (hScale_gt hax1 (by norm_num)) (hScale_gt hbx1 (by norm_num))
          have hx_lt : (zLiftMap lam ((1 - t) • q599040ToR3 qa + t • q599040ToR3 qb)) 0 < (300 / 1024 : ℝ) := by
            rw [hr0_eq, hComb0, hQ5_0, hQ5_0]
            exact hConv_lt ht0 ht1 (hScale_lt hax2 (by norm_num)) (hScale_lt hbx2 (by norm_num))
          have hz_gt : (-76 / 1024 : ℝ) < (zLiftMap lam ((1 - t) • q599040ToR3 qa + t • q599040ToR3 qb)) 2 := by
            have hp0_z : (-76 / 1024 : ℝ) < ((1 - t) • q599040ToR3 qa + t • q599040ToR3 qb) 2 := by
              rw [hComb2, hQ5_2, hQ5_2]
              exact hConv_gt ht0 ht1 (hScale_gt haz (by norm_num)) (hScale_gt hbz (by norm_num))
            linarith
          rcases hi with rfl | rfl | rfl
          · have hm4 : (4 + 1) % 41 = 5 := rfl; rw [hm4] at hri
            have := (hEdge4_spec _ hri).2.2.1; linarith
          · have hm5 : (5 + 1) % 41 = 6 := rfl; rw [hm5] at hri
            have := (hEdge5_spec _ hri).2.1; linarith
          · have hm6 : (6 + 1) % 41 = 7 := rfl; rw [hm6] at hri
            have := (hEdge6_spec _ hri).1; linarith

    obtain ⟨hImgBst, hIffBst⟩ := hPlCurveTools bWestStapleVerts (by omega)
    have hSegBst : SegmentSimple bWestStapleVerts := hIffBst.mp hSimple_Bst
    obtain ⟨hImgBl, hIffBl⟩ := hPlCurveTools Bl (by omega)
    
    have hSimple_Bl : IsSimplePoly Bl := by
      apply hIffBl.mpr
      refine ⟨by omega, ?_, ?_, ?_⟩
      · intro ⟨i, hi⟩
        dsimp
        have hi41 : i < 41 := by omega
        rw [hGetElem_eq_getD0, hGetElem_eq_getD0, hBl_len]
        by_cases hst : i = 4 ∨ i = 5 ∨ i = 6
        · rcases hst with rfl | rfl | rfl
          · intro heq; have h0 := congrArg (fun x : R3 => x 0) heq
            have hm : (4 + 1) % 41 = 5 := rfl; rw [hm, hBl4, hBl5] at h0
            norm_num [B_st, bStapleCornerPt, q1024ToR3, hMk0] at h0
          · intro heq; have h0 := congrArg (fun x : R3 => x 0) heq
            have hm : (5 + 1) % 41 = 6 := rfl; rw [hm, hBl5, hBl6] at h0
            norm_num [B_st, C_st, bStapleCornerPt, q1024ToR3, hMk0] at h0
          · intro heq; have h2 := congrArg (fun x : R3 => x 2) heq
            have hm : (6 + 1) % 41 = 7 := rfl; rw [hm, hBl6, hBl7] at h2
            simp only [C_st, q1024ToR3, hMk2] at h2
            linarith
        · have hi_not56 : ¬ (i = 5 ∨ i = 6) := by omega
          have hi1_not56 : ¬ ((i + 1) % 41 = 5 ∨ (i + 1) % 41 = 6) := by
            by_cases hi40 : i < 40
            · rw [Nat.mod_eq_of_lt (by omega)]; omega
            · have : i = 40 := by omega
              subst this; decide
          rw [hBl_getD i hi41, ite_eq_right_iff.mpr (fun h => absurd h hi_not56),
              hBl_getD ((i + 1) % 41) (Nat.mod_lt _ (by omega)),
              ite_eq_right_iff.mpr (fun h => absurd h hi1_not56)]
          intro heq
          have hne := hSegBst.2.1 ⟨i, by omega⟩
          dsimp at hne
          rw [hGetElem_eq_getD0, hGetElem_eq_getD0, hBst_len] at hne
          exact hne (hZLift_inj hlam heq)
      · intro ⟨i, hi⟩
        dsimp
        have hi41 : i < 41 := by omega
        simp only [hGetElem_eq_getD0, hBl_len]
        by_cases hi3456 : i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6
        · rcases hi3456 with rfl | rfl | rfl | rfl
          · 
            intro r ⟨hr3, hr4⟩
            have hm1 : (3 + 1) % 41 = 4 := rfl
            have hm2 : (3 + 2) % 41 = 5 := rfl
            rw [hm1, hm2] at hr4
            rcases hMixedSep 4 3 (Or.inl rfl) (by decide) (by decide) r ⟨hr4, hr3⟩ with
              ⟨_, _, hreq⟩ | ⟨hcon, _, _⟩
            · rw [hm1]; exact hreq
            · omega
          · 
            intro r ⟨hr4, hr5⟩
            have hm1 : (4 + 1) % 41 = 5 := rfl
            have hm2 : (4 + 2) % 41 = 6 := rfl
            rw [hm1] at hr4 ⊢; rw [hm1, hm2] at hr5
            have hx_hi := (hEdge4_spec r hr4).2.2.1
            have hx_lo := (hEdge5_spec r hr5).2.2.1
            exact (hEdge4_spec r hr4).2.2.2.2 (by linarith)
          · 
            intro r ⟨hr5, hr6⟩
            have hm1 : (5 + 1) % 41 = 6 := rfl
            have hm2 : (5 + 2) % 41 = 7 := rfl
            rw [hm1] at hr5 ⊢; rw [hm1, hm2] at hr6
            have hx_eq := (hEdge6_spec r hr6).1
            exact (hEdge5_spec r hr5).2.2.2.2.2 hx_eq
          · 
            intro r ⟨hr6, hr7⟩
            have hm1 : (6 + 1) % 41 = 7 := rfl
            have hm2 : (6 + 2) % 41 = 8 := rfl
            rcases hMixedSep 6 7 (Or.inr (Or.inr rfl)) (by decide) (by decide) r
              ⟨hr6, by rw [hm1, hm2] at hr7; exact hr7⟩ with ⟨hcon, _, _⟩ | ⟨_, _, hreq⟩
            · omega
            · rw [hm1]; exact hreq
        · 
          have hi_not : ¬ (i = 4 ∨ i = 5 ∨ i = 6) := by omega
          have hi1_not : ¬ ((i + 1) % 41 = 4 ∨ (i + 1) % 41 = 5 ∨ (i + 1) % 41 = 6) := by
            by_cases hi40 : i < 40
            · rw [Nat.mod_eq_of_lt (by omega)]; omega
            · have : i = 40 := by omega
              subst this; decide
          have hi1_not56 : ¬ ((i + 1) % 41 = 5 ∨ (i + 1) % 41 = 6) := by omega
          have hm2_eq : ((i + 1) % 41 + 1) % 41 = (i + 2) % 41 := Nat.mod_add_mod _ _ _
          have hE1 := hNonStapleEdge i hi41 hi_not
          have hE2 := hNonStapleEdge ((i + 1) % 41) (Nat.mod_lt _ (by omega)) hi1_not
          rw [hm2_eq] at hE2
          rw [hE1, hE2, hBl_getD ((i + 1) % 41) (Nat.mod_lt _ (by omega)),
              ite_eq_right_iff.mpr (fun h => absurd h hi1_not56)]
          rintro _ ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, heq⟩⟩
          have hxeq := hZLift_inj hlam heq; subst x₂
          have hadj := hSegBst.2.2.1 ⟨i, by omega⟩
          dsimp at hadj
          simp only [hGetElem_eq_getD0, hBst_len] at hadj
          have hx_eq : x₁ = bWestStapleVerts.getD ((i + 1) % 41) 0 := hadj ⟨hx₁, hx₂⟩
          exact Set.mem_singleton_iff.mpr (congrArg (zLiftMap lam) hx_eq)
      · intro ⟨i, hi⟩ ⟨j, hj⟩ hij hij1 hji1
        dsimp at hij hij1 hji1 ⊢
        have hi41 : i < 41 := by omega
        have hj41 : j < 41 := by omega
        simp only [hGetElem_eq_getD0, hBl_len] at hij1 hji1 ⊢
        by_cases hi_st : i = 4 ∨ i = 5 ∨ i = 6
        · by_cases hj_st : j = 4 ∨ j = 5 ∨ j = 6
          · 
            rw [Set.disjoint_left]
            intro r hri hrj
            rcases hi_st with rfl | rfl | rfl <;> rcases hj_st with rfl | rfl | rfl
            · exact hij rfl
            · exact hij1 rfl
            · have hm4 : (4 + 1) % 41 = 5 := rfl; rw [hm4] at hri
              have hm6 : (6 + 1) % 41 = 7 := rfl; rw [hm6] at hrj
              have hx4 := (hEdge4_spec r hri).2.2.1
              have hx6 := (hEdge6_spec r hrj).1
              linarith
            · exact hji1 rfl
            · exact hij rfl
            · exact hij1 rfl
            · have hm6 : (6 + 1) % 41 = 7 := rfl; rw [hm6] at hri
              have hm4 : (4 + 1) % 41 = 5 := rfl; rw [hm4] at hrj
              have hx6 := (hEdge6_spec r hri).1
              have hx4 := (hEdge4_spec r hrj).2.2.1
              linarith
            · exact hji1 rfl
            · exact hij rfl
          · rw [Set.disjoint_left]
            intro r hri hrj
            rcases hMixedSep i j hi_st hj41 hj_st r ⟨hri, hrj⟩ with
              ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
            · exact hji1 rfl
            · exact hij1 rfl
        · by_cases hj_st : j = 4 ∨ j = 5 ∨ j = 6
          · rw [Set.disjoint_left]
            intro r hri hrj
            rcases hMixedSep j i hj_st hi41 hi_st r ⟨hrj, hri⟩ with
              ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
            · exact hij1 rfl
            · exact hji1 rfl
          · rw [hNonStapleEdge i hi41 hi_st, hNonStapleEdge j hj41 hj_st]
            apply Set.disjoint_image_of_injective (hZLift_inj hlam)
            have hd := hSegBst.2.2.2 ⟨i, by omega⟩ ⟨j, by omega⟩ hij
              (by simpa [hBst_len] using hij1) (by simpa [hBst_len] using hji1)
            dsimp at hd
            simpa only [hGetElem_eq_getD0, hBst_len] using hd

    
    have hDisj_Bl_G : Disjoint (plPolyImage Bl) ((zLiftMap lam ∘ westShearMap 1) '' S_G) := by
      rw [hImgBl, Set.image_comp, Set.disjoint_left]
      rintro r hrU ⟨q, ⟨p, hpG, rfl⟩, rfl⟩
      rcases Set.mem_iUnion.mp hrU with ⟨⟨i, hi⟩, hri⟩
      dsimp at hri
      have hi41 : i < 41 := by omega
      simp only [hGetElem_eq_getD0, hBl_len] at hri
      by_cases hi_st : i = 4 ∨ i = 5 ∨ i = 6
      · have hq0 : (zLiftMap lam (westShearMap 1 p)) 0 = (westShearMap 1 p) 0 := hMk0 _ _ _
        have hp1_eq : (zLiftMap lam (westShearMap 1 p)) 1 = p 1 := by
          simp [zLiftMap, westShearMap, hMk1]
        have hz_ge : p 2 ≤ (zLiftMap lam (westShearMap 1 p)) 2 := by
          have h2 : (westShearMap 1 p) 2 = p 2 := hMk2 _ _ _
          have := hgLift_ge hlam ((westShearMap 1 p) 2)
          simpa [zLiftMap, hMk2, gLift, h2] using this
        rcases hi_st with rfl | rfl | rfl
        · have hm4 : (4 + 1) % 41 = 5 := rfl; rw [hm4] at hri
          obtain ⟨hy, hx_lo, hx_hi, _, _⟩ := hEdge4_spec _ hri
          have hp1 : p 1 = (300 / 1024 : ℝ) := by linarith
          rcases hInv.2.2 p hpG hp1 with hlt | hgt | ⟨hmid_lo, _, _⟩ <;> linarith
        · have hm5 : (5 + 1) % 41 = 6 := rfl; rw [hm5] at hri
          obtain ⟨hy, hz_eq, hx_lo, hx_hi, _, _⟩ := hEdge5_spec _ hri
          have hp1 : p 1 = (300 / 1024 : ℝ) := by linarith
          rcases hInv.2.2 p hpG hp1 with hlt | hgt | ⟨_, _, hz_hi⟩ <;> linarith
        · have hm6 : (6 + 1) % 41 = 7 := rfl; rw [hm6] at hri
          obtain ⟨hx_eq, hy, _, _, _⟩ := hEdge6_spec _ hri
          have hp1 : p 1 = (300 / 1024 : ℝ) := by linarith
          rcases hInv.2.2 p hpG hp1 with hlt | hgt | ⟨_, hmid_hi, _⟩ <;> linarith
      · rw [hNonStapleEdge i hi41 hi_st] at hri
        rcases hri with ⟨p₀, hp₀, heq⟩
        have hp_eq := hZLift_inj hlam heq
        have hp0_in : p₀ ∈ plPolyImage bWestStapleVerts := by
          rw [hImgBst]
          refine Set.mem_iUnion.mpr ⟨⟨i, by omega⟩, ?_⟩
          dsimp
          simpa only [hGetElem_eq_getD0, hBst_len] using hp₀
        exact Set.disjoint_left.mp hDisj_Bst_Gw hp0_in ⟨p, hpG, hp_eq.symm⟩

    
    have hDisj_Bl_tor : Disjoint (plPolyImage Bl) rbgTorus3 := by
      rw [hImgBl, Set.disjoint_left]
      intro r hrU hrTor
      obtain ⟨hr_in, hr_out, hr_z⟩ := hrTor
      obtain ⟨hrz_lo, hrz_hi⟩ := abs_le.mp hr_z
      rcases Set.mem_iUnion.mp hrU with ⟨⟨i, hi⟩, hri⟩
      dsimp at hri
      have hi41 : i < 41 := by omega
      simp only [hGetElem_eq_getD0, hBl_len] at hri
      by_cases hi_st : i = 4 ∨ i = 5 ∨ i = 6
      · rcases hi_st with rfl | rfl | rfl
        · have hm4 : (4 + 1) % 41 = 5 := rfl; rw [hm4] at hri
          have hx_hi := (hEdge4_spec r hri).2.2.1
          exact hOut_contrad hr_out (by linarith)
        · have hm5 : (5 + 1) % 41 = 6 := rfl; rw [hm5] at hri
          have hz_eq := (hEdge5_spec r hri).2.1
          linarith
        · have hm6 : (6 + 1) % 41 = 7 := rfl; rw [hm6] at hri
          obtain ⟨hx_eq, hy_eq, _, _, _⟩ := hEdge6_spec r hri
          rw [hx_eq, hy_eq] at hr_in
          norm_num at hr_in
      · rw [hNonStapleEdge i hi41 hi_st] at hri
        rcases hri with ⟨p₀, hp₀, rfl⟩
        have hall := List.all_eq_true.mp hBstTorSep i (List.mem_range.mpr hi41)
        dsimp at hall
        rw [Bool.or_eq_true, decide_eq_true_eq] at hall
        have htor := hall.resolve_left hi_st
        rw [decide_eq_true_eq] at htor
        rw [hBst_getD599 i hi41, hBst_getD599 ((i + 1) % 41) (Nat.mod_lt _ (by omega)),
            segment_eq_image] at hp₀
        rcases hp₀ with ⟨t, ⟨ht0, ht1⟩, rfl⟩
        dsimp only at hr_out hrz_hi
        set qa := bWestStapleQ599040.getD i (0, 0, 0)
        set qb := bWestStapleQ599040.getD ((i + 1) % 41) (0, 0, 0)
        rcases htor with ⟨hax, hbx⟩ | ⟨haz, hbz⟩
        · have hx_le : (zLiftMap lam ((1 - t) • q599040ToR3 qa + t • q599040ToR3 qb)) 0 ≤
              (-1200 / 1024 : ℝ) := by
            simp only [zLiftMap, hMk0, hComb0, hQ5_0]
            exact hConv_le ht0 ht1 (hScale_le hax (by norm_num)) (hScale_le hbx (by norm_num))
          exact hOut_contrad hr_out hx_le
        · have hp0_z : (108 / 1024 : ℝ) ≤ ((1 - t) • q599040ToR3 qa + t • q599040ToR3 qb) 2 := by
            rw [hComb2, hQ5_2, hQ5_2]
            exact hConv_ge ht0 ht1 (hScale_ge haz (by norm_num)) (hScale_ge hbz (by norm_num))
          have hrz_ge := hgLift_ge hlam (((1 - t) • q599040ToR3 qa + t • q599040ToR3 qb) 2)
          have hrz_val : (zLiftMap lam ((1 - t) • q599040ToR3 qa + t • q599040ToR3 qb)) 2 =
              gLift lam (((1 - t) • q599040ToR3 qa + t • q599040ToR3 qb) 2) := hMk2 _ _ _
          linarith

    
    have hDisj_G_tor_lift : Disjoint ((zLiftMap lam ∘ westShearMap 1) '' S_G) rbgTorus3 := by
      rw [Set.disjoint_left]
      rintro _ ⟨p, hpG, rfl⟩ ⟨_, hr_out, hr_z⟩
      simp only [Function.comp_apply] at hr_out hr_z
      set q := westShearMap 1 p
      have hq2 : q 2 = p 2 := hMk2 _ _ _
      by_cases hp2 : p 2 ≤ (64 / 1024 : ℝ)
      · have hmax := hInv.2.1 p hpG hp2
        have hr0 : (zLiftMap lam q) 0 = q 0 := hMk0 _ _ _
        have hr1 : (zLiftMap lam q) 1 = q 1 := hMk1 _ _ _
        rw [hr0, hr1] at hr_out
        exact hOut_abs hr_out hmax
      · have hrz_hi : (zLiftMap lam q) 2 ≤ 1 / 16 := (abs_le.mp hr_z).2
        have hrz_ge : p 2 ≤ (zLiftMap lam q) 2 := by
          have := hgLift_ge hlam (q 2)
          simpa [zLiftMap, hMk2, gLift, hq2] using this
        linarith

    exact ⟨hSimple_Bl, hDisj_Bl_G, hDisj_Bl_tor, hDisj_G_tor_lift⟩

  exact ⟨hSubChain, hWestHom, hSimple_Bst, hImg_Bst_sub, hDisj_Tst_Gw, hExpand_Bst, hZLiftHom⟩


theorem g12_clean_exterior_west_lift_and_delta_equiv (hAvoidIso : AvoidPLChainIsoProp)
    (B_vt G₁₂ : Knot) (P_g12 : PLKnot)
    (hBvt : B_vt.curve = smoothCornerRound frame10BlueVtVerts (1 / 65536 : ℝ))
    (hMiter : BlueMiterTubeSpec B_vt)
    (hVerts_g12 : P_g12.vertices = g12CleanVerts)
    (hSimp_g12 : P_g12.IsSimple)
    (hValid_g12 : ValidRoundingRadius g12CleanVerts (1 / 65536 : ℝ))
    (hG12 : G₁₂.curve = smoothCornerRound g12CleanVerts (1 / 65536 : ℝ)) :
    ∃ (B_high G_high : Knot) (P_high : PLKnot) (ε_end : ℝ),
      RBGAnnulusChain B_vt 0 G₁₂ 0 B_high 0 G_high 0 ∧
      P_high.IsSimple ∧
      ValidRoundingRadius P_high.vertices ε_end ∧
      G_high.curve = smoothCornerRound P_high.vertices ε_end ∧
      (∀ v ∈ P_high.vertices, 3 / 4 ≤ v 2) ∧
      PLDeltaEquiv P_high P_g12 :=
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
  have hContCoord : ∀ j : Fin 3, Continuous (fun x : R3 => x j) :=
    fun j => (inscribedProjR3 j).continuous
  have hClosed_rbgTorus3 : IsClosed rbgTorus3 := by
    have hf_r : Continuous (fun x : R3 => (x 0) ^ 2 + (x 1) ^ 2) :=
      ((hContCoord 0).pow 2).add ((hContCoord 1).pow 2)
    have hf_z : Continuous (fun x : R3 => |x 2|) := (hContCoord 2).abs
    change IsClosed ({x : R3 | (7 / 8 : ℝ) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2} ∩
      ({x : R3 | (x 0) ^ 2 + (x 1) ^ 2 ≤ (9 / 8 : ℝ) ^ 2} ∩ {x : R3 | |x 2| ≤ 1 / 16}))
    exact (isClosed_le continuous_const hf_r).inter
      ((isClosed_le hf_r continuous_const).inter (isClosed_le hf_z continuous_const))
  have hClosed_knotRange : ∀ K : Knot, IsClosed (Set.range K.curve) := by
    intro K
    have hEqRange : Set.range K.curve = K.curve '' Set.Icc (0 : ℝ) (2 * Real.pi) := by
      apply Set.Subset.antisymm
      · rintro y ⟨θ, rfl⟩
        have hp : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
        let k : ℤ := Int.floor (θ / (2 * Real.pi))
        let θ₀ : ℝ := θ - (k : ℝ) * (2 * Real.pi)
        have hPer : Function.Periodic K.curve (2 * Real.pi) := K.periodic
        refine ⟨θ₀, ?_, hPer.sub_int_mul_eq k⟩
        constructor
        · have hle : (k : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
          have hmul : (k : ℝ) * (2 * Real.pi) ≤ θ := (le_div_iff₀ hp).mp hle
          linarith
        · have hlt : θ / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
          have hmul : θ < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ hp).mp hlt
          linarith
      · exact Set.image_subset_range K.curve _
    rw [hEqRange]
    exact (isCompact_Icc.image K.smooth.continuous).isClosed
  have hClosed_tri3 : ∀ a b c : R3, IsClosed (convexHull ℝ ({a, b, c} : Set R3)) := by
    intro a b c
    let Δ : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}
    let g : ℝ × ℝ → R3 := fun p => (1 - p.1 - p.2) • a + p.1 • b + p.2 • c
    have hClosedΔ : IsClosed Δ :=
      (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
    have hSubΔ : Δ ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
      rintro ⟨u, v⟩ ⟨hu, hv, huv⟩
      exact ⟨⟨hu, by linarith⟩, ⟨hv, by linarith⟩⟩
    have hCompΔ : IsCompact Δ :=
      (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hClosedΔ hSubΔ
    have hCont_g : Continuous g :=
      ((((continuous_const.sub continuous_fst).sub continuous_snd).smul continuous_const).add
        (continuous_fst.smul continuous_const)).add (continuous_snd.smul continuous_const)
    have hEqHull : convexHull ℝ ({a, b, c} : Set R3) = g '' Δ := by
      apply Set.Subset.antisymm
      · have hConvImg : Convex ℝ (g '' Δ) := by
          rintro _ ⟨p, ⟨hp1, hp2, hp12⟩, rfl⟩ _ ⟨q, ⟨hq1, hq2, hq12⟩, rfl⟩ α β hα hβ hαβ
          refine ⟨(α * p.1 + β * q.1, α * p.2 + β * q.2), ?_, ?_⟩
          · refine ⟨by nlinarith, by nlinarith, ?_⟩
            calc (α * p.1 + β * q.1) + (α * p.2 + β * q.2)
                = α * (p.1 + p.2) + β * (q.1 + q.2) := by ring
              _ ≤ α * 1 + β * 1 := by nlinarith
              _ = 1 := by linarith
          · dsimp only [g]
            have h1 : 1 - (α * p.1 + β * q.1) - (α * p.2 + β * q.2) =
                α * (1 - p.1 - p.2) + β * (1 - q.1 - q.2) := by linear_combination -hαβ
            rw [h1, add_smul, add_smul, add_smul, smul_add, smul_add, smul_add, smul_add,
              mul_smul, mul_smul, mul_smul, mul_smul, mul_smul, mul_smul]
            abel
        apply convexHull_min _ hConvImg
        intro y hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl | rfl
        · refine ⟨(0, 0), ⟨by norm_num, by norm_num, by norm_num⟩, ?_⟩
          simp [g]
        · refine ⟨(1, 0), ⟨by norm_num, by norm_num, by norm_num⟩, ?_⟩
          simp [g]
        · refine ⟨(0, 1), ⟨by norm_num, by norm_num, by norm_num⟩, ?_⟩
          simp [g]
      · rintro _ ⟨⟨u, v⟩, ⟨hu, hv, huv⟩, rfl⟩
        have ha : a ∈ convexHull ℝ ({a, b, c} : Set R3) :=
          subset_convexHull ℝ _ (by simp)
        have hb : b ∈ convexHull ℝ ({a, b, c} : Set R3) :=
          subset_convexHull ℝ _ (by simp)
        have hc : c ∈ convexHull ℝ ({a, b, c} : Set R3) :=
          subset_convexHull ℝ _ (by simp)
        have hConv : Convex ℝ (convexHull ℝ ({a, b, c} : Set R3)) := convex_convexHull ℝ _
        by_cases huv0 : u + v = 0
        · have hu0 : u = 0 := by linarith
          have hv0 : v = 0 := by linarith
          simpa [g, hu0, hv0] using ha
        · have huv_pos : 0 < u + v := lt_of_le_of_ne (by linarith) (Ne.symm huv0)
          have hbc : (u / (u + v)) • b + (v / (u + v)) • c ∈
              convexHull ℝ ({a, b, c} : Set R3) := by
            apply hConv hb hc (div_nonneg hu (le_of_lt huv_pos)) (div_nonneg hv (le_of_lt huv_pos))
            field_simp [ne_of_gt huv_pos]
          have h1_nonneg : 0 ≤ 1 - (u + v) := by
            dsimp at huv
            linarith
          have hall := hConv ha hbc h1_nonneg (le_of_lt huv_pos) (by ring)
          have heq : (1 - (u + v)) • a + (u + v) • ((u / (u + v)) • b + (v / (u + v)) • c) =
              g (u, v) := by
            dsimp only [g]
            rw [smul_add, ← mul_smul, ← mul_smul, mul_div_cancel₀ u (ne_of_gt huv_pos),
              mul_div_cancel₀ v (ne_of_gt huv_pos)]
            have hsub : 1 - (u + v) = 1 - u - v := by ring
            rw [hsub, add_assoc]
          rwa [heq] at hall
    rw [hEqHull]
    exact (hCompΔ.image hCont_g).isClosed
  have hClosed_seg : ∀ a b : R3, IsClosed (segment ℝ a b) := by
    intro a b
    rw [segment_eq_image]
    have hCont : Continuous (fun θ : ℝ => (1 - θ) • a + θ • b) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    exact (isCompact_Icc.image hCont).isClosed
  have hClosed_polyRoundEnv : ∀ (V : List R3) (ε : ℝ), 3 ≤ V.length →
      IsClosed (polyRoundEnv V ε) := by
    intro V ε hLen
    unfold polyRoundEnv
    rw [(pl_curve_iff_segment_simple V hLen).1]
    apply IsClosed.union
    · unfold plEdgeUnion
      exact isClosed_iUnion_of_finite (fun i => hClosed_seg _ _)
    · unfold cornerTri
      exact isClosed_iUnion_of_finite (fun k => hClosed_tri3 _ _ _)
  have hEnvDisj_iff : ∀ (V : List R3) (ε : ℝ) (S : Set R3),
      Disjoint (polyRoundEnv V ε) S ↔
        Disjoint (plPolyImage V) S ∧ ∀ k : Fin V.length, Disjoint (cornerTri V ε k) S := by
    intro V ε S
    unfold polyRoundEnv
    rw [Set.disjoint_union_left, Set.disjoint_iUnion_left]
  have hRange_sub_env : ∀ (K : Knot) (V : List R3) (ε : ℝ),
      ValidRoundingRadius V ε → K.curve = smoothCornerRound V ε →
      Set.range K.curve ⊆ polyRoundEnv V ε := by
    intro K V ε hV hK
    rw [hK]
    exact corner_round_avoidance_and_radius_tools.1 V ε hV.1 hV.2.1 hV.2.2.1
  have hStepB_of_fix : ∀ (B₁ B₂ G : Knot) (Ψ : AmbientIsotopy),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ rbgTorus3 ∪ Set.range G.curve, Ψ.H t x = x) →
      Ψ.H 1 '' Set.range B₁.curve = Set.range B₂.curve →
      RBGAnnulusChain B₁ 0 G 0 B₂ 0 G 0 := by
    intro B₁ B₂ G Ψ hFix hB
    have hFixTor : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ rbgTorus3, Ψ.H t x = x :=
      fun t ht x hx => hFix t ht x (Or.inl hx)
    have hG : Ψ.H 1 '' Set.range G.curve = Set.range G.curve := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [hFix 1 ⟨zero_le_one, le_rfl⟩ x (Or.inr hx)]
        exact hx
      · intro hy
        exact ⟨y, hy, hFix 1 ⟨zero_le_one, le_rfl⟩ y (Or.inr hy)⟩
    exact RBGAnnulusChain.step B₁ 0 G 0 B₂ 0 G 0 B₂ 0 G 0
      (RBGAnnulusStep.isotopy B₁ 0 G 0 B₂ G Ψ hFixTor hB hG)
      (RBGAnnulusChain.refl B₂ 0 G 0)
  have hStepG_of_fix : ∀ (B G₁ G₂ : Knot) (Ψ : AmbientIsotopy),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ rbgTorus3 ∪ Set.range B.curve, Ψ.H t x = x) →
      Ψ.H 1 '' Set.range G₁.curve = Set.range G₂.curve →
      RBGAnnulusChain B 0 G₁ 0 B 0 G₂ 0 := by
    intro B G₁ G₂ Ψ hFix hG
    have hFixTor : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ rbgTorus3, Ψ.H t x = x :=
      fun t ht x hx => hFix t ht x (Or.inl hx)
    have hB : Ψ.H 1 '' Set.range B.curve = Set.range B.curve := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [hFix 1 ⟨zero_le_one, le_rfl⟩ x (Or.inr hx)]
        exact hx
      · intro hy
        exact ⟨y, hy, hFix 1 ⟨zero_le_one, le_rfl⟩ y (Or.inr hy)⟩
    exact RBGAnnulusChain.step B 0 G₁ 0 B 0 G₂ 0 B 0 G₂ 0
      (RBGAnnulusStep.isotopy B 0 G₁ 0 B G₂ Ψ hFixTor hB hG)
      (RBGAnnulusChain.refl B 0 G₂ 0)
  have hLerp_one : ∀ (U₀ U₁ : List R3), U₁.length = U₀.length → lerpVerts U₀ U₁ 1 = U₁ := by
    intro U₀
    induction U₀ with
    | nil =>
        intro U₁ hLen
        cases U₁ with
        | nil => rfl
        | cons _ _ => simp at hLen
    | cons a as ih =>
        intro U₁ hLen
        cases U₁ with
        | nil => simp at hLen
        | cons b bs =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hLen
            change ((1 - (1 : ℝ)) • a + (1 : ℝ) • b) :: lerpVerts as bs 1 = b :: bs
            rw [sub_self, zero_smul, one_smul, zero_add, ih bs hLen]
  obtain ⟨hMkKnot, hSubdivPolyChain, hLiftOpenSeg, hLift2Comp⟩ :=
    two_component_pl_homotopy_and_subdiv_engine hAvoidIso
  
  obtain ⟨B_det, G_5out, P_5out, ε_Bdet, ε_5out,
      hP5out_verts, hP5out_simp, hDelta_g12_5out, hSimp_Bdet,
      hValid_Bdet, hValid_5out, hBdet_eq, hG5out_eq,
      hDisj_det_5out_poly, hDisj_det_5out_env, hDisj_det_tor_env, hDisj_5out_tor_env,
      hInv, hChain1⟩ :=
    g12_exterior_pillars_and_blue_slab_detour hAvoidIso B_vt G₁₂ P_g12
      hBvt hMiter hVerts_g12 hSimp_g12 hValid_g12 hG12
  have hP5out_img_eq : P_5out.image = plPolyImage g12Ext5OutVerts := by
    change plPolyImage P_5out.vertices = plPolyImage g12Ext5OutVerts
    rw [hP5out_verts]
  have hSimp_5out_poly : IsSimplePoly g12Ext5OutVerts := by
    rw [← hP5out_verts]
    exact ⟨P_5out.three_le, fun s hs t ht heq => hP5out_simp s t hs ht heq⟩
  have hP5out_inCube : P_5out.image ⊆ openCube3 10 := by
    intro x hx i
    rw [hP5out_img_eq] at hx
    have h2 : |x i| ≤ 2 := (hInv.1 x hx).2 i
    linarith
  have hP5out_zLo : ∀ x ∈ P_5out.image, (-416 / 1024 : ℝ) ≤ x 2 := by
    intro x hx
    rw [hP5out_img_eq] at hx
    exact (hInv.1 x hx).1
  have hW4 := west_zlift_cube_pl_embed_and_delta_equiv P_5out hP5out_simp hP5out_inCube hP5out_zLo
  rw [hP5out_verts, hP5out_img_eq] at hW4
  rcases hW4 with ⟨hGh_len, hGsGw_hom, hGwGh_hom, hPhigh_spec⟩
  set Gs : List R3 := subdivPoly westLiftPlanes g12Ext5OutVerts
  set Gw : List R3 := Gs.map (westShearMap 1)
  set Gh : List R3 := Gw.map (zLiftMap 1)
  set T_st : Set R3 :=
    convexHull ℝ ({q1024ToR3 (-3300, 300, -108), bStapleCornerPt, q1024ToR3 (300, 300, -76)} : Set R3)
  have hDisj_det_tor_poly : Disjoint (plPolyImage bDetVerts) rbgTorus3 :=
    ((hEnvDisj_iff bDetVerts ε_Bdet rbgTorus3).mp hDisj_det_tor_env).1
  have hDisj_5out_tor_poly : Disjoint (plPolyImage g12Ext5OutVerts) rbgTorus3 :=
    ((hEnvDisj_iff g12Ext5OutVerts ε_5out rbgTorus3).mp hDisj_5out_tor_env).1
  obtain ⟨hSub_B, hBw_hom, hSimp_Bst, hImg_Bst_sub, hDisj_Tst_Gw, hExpand_Bst, hBh_hom⟩ :=
    blue_staple_west_zlift_trajectories hSimp_Bdet (plPolyImage g12Ext5OutVerts)
      hDisj_det_5out_poly hDisj_det_tor_poly hDisj_5out_tor_poly hInv
  
  let avoid_Bsub_env : Set R3 := rbgTorus3 ∪ polyRoundEnv g12Ext5OutVerts ε_5out
  have hClosed_avoid_Bsub_env : IsClosed avoid_Bsub_env :=
    hClosed_rbgTorus3.union (hClosed_polyRoundEnv g12Ext5OutVerts ε_5out hValid_5out.1)
  have hDisj_Bdet_env_avoid : Disjoint (polyRoundEnv bDetVerts ε_Bdet) avoid_Bsub_env :=
    Set.disjoint_union_right.mpr ⟨hDisj_det_tor_env, hDisj_det_5out_env⟩
  obtain ⟨hDisj_Bdet_poly_avoid, hDisj_Bdet_tri_avoid⟩ :=
    (hEnvDisj_iff bDetVerts ε_Bdet avoid_Bsub_env).mp hDisj_Bdet_env_avoid
  obtain ⟨hSimp_Bsub, hImg_Bsub, _⟩ :=
    hLiftOpenSeg avoid_Bsub_env hClosed_avoid_Bsub_env bDetVerts bSubVerts
      hSimp_Bdet hDisj_Bdet_poly_avoid hSub_B
  have hDisj_Bsub_poly_avoid : Disjoint (plPolyImage bSubVerts) avoid_Bsub_env := by
    rw [hImg_Bsub]
    exact hDisj_Bdet_poly_avoid
  obtain ⟨ε_Bsub, hValid_Bsub, hDisj_Bsub_tri_avoid⟩ :=
    corner_round_avoidance_and_radius_tools.2.2.1 avoid_Bsub_env hClosed_avoid_Bsub_env
      bSubVerts hSimp_Bsub hDisj_Bsub_poly_avoid
  have hDisj_Bsub_env_avoid : Disjoint (polyRoundEnv bSubVerts ε_Bsub) avoid_Bsub_env :=
    (hEnvDisj_iff bSubVerts ε_Bsub avoid_Bsub_env).mpr
      ⟨hDisj_Bsub_poly_avoid, hDisj_Bsub_tri_avoid⟩
  have hDisj_Bsub_tor_env : Disjoint (polyRoundEnv bSubVerts ε_Bsub) rbgTorus3 :=
    (Set.disjoint_union_right.mp hDisj_Bsub_env_avoid).1
  have hDisj_Bsub_5out_env :
      Disjoint (polyRoundEnv bSubVerts ε_Bsub) (polyRoundEnv g12Ext5OutVerts ε_5out) :=
    (Set.disjoint_union_right.mp hDisj_Bsub_env_avoid).2
  obtain ⟨B_sub, hBsub_eq⟩ := hMkKnot bSubVerts ε_Bsub hSimp_Bsub hValid_Bsub
  let avoid_Bsub_sm : Set R3 := rbgTorus3 ∪ Set.range G_5out.curve
  have hSub_Bsub_sm : avoid_Bsub_sm ⊆ avoid_Bsub_env :=
    Set.union_subset_union_right rbgTorus3
      (hRange_sub_env G_5out g12Ext5OutVerts ε_5out hValid_5out hG5out_eq)
  have hClosed_avoid_Bsub_sm : IsClosed avoid_Bsub_sm :=
    hClosed_rbgTorus3.union (hClosed_knotRange G_5out)
  obtain ⟨_, _, hIso_Bsub⟩ :=
    hLiftOpenSeg avoid_Bsub_sm hClosed_avoid_Bsub_sm bDetVerts bSubVerts
      hSimp_Bdet (Disjoint.mono_right hSub_Bsub_sm hDisj_Bdet_poly_avoid) hSub_B
  obtain ⟨Ψ_Bsub, hFix_Bsub, hImg_Ψ_Bsub⟩ :=
    hIso_Bsub ε_Bdet ε_Bsub hValid_Bdet hValid_Bsub
      (fun k => Disjoint.mono_right hSub_Bsub_sm (hDisj_Bdet_tri_avoid k))
      (fun k => Disjoint.mono_right hSub_Bsub_sm (hDisj_Bsub_tri_avoid k))
      B_det B_sub hBdet_eq hBsub_eq
  have hChain2a : RBGAnnulusChain B_det 0 G_5out 0 B_sub 0 G_5out 0 :=
    hStepB_of_fix B_det B_sub G_5out Ψ_Bsub hFix_Bsub hImg_Ψ_Bsub
  
  have hSub_G : Relation.ReflTransGen OpenSegSubdivStep g12Ext5OutVerts Gs :=
    hSubdivPolyChain westLiftPlanes g12Ext5OutVerts hValid_5out.1
  let avoid_Gsub_env : Set R3 := rbgTorus3 ∪ polyRoundEnv bSubVerts ε_Bsub
  have hClosed_avoid_Gsub_env : IsClosed avoid_Gsub_env :=
    hClosed_rbgTorus3.union (hClosed_polyRoundEnv bSubVerts ε_Bsub hValid_Bsub.1)
  have hDisj_5out_env_avoid : Disjoint (polyRoundEnv g12Ext5OutVerts ε_5out) avoid_Gsub_env :=
    Set.disjoint_union_right.mpr ⟨hDisj_5out_tor_env, hDisj_Bsub_5out_env.symm⟩
  obtain ⟨hDisj_5out_poly_avoid, hDisj_5out_tri_avoid⟩ :=
    (hEnvDisj_iff g12Ext5OutVerts ε_5out avoid_Gsub_env).mp hDisj_5out_env_avoid
  obtain ⟨hSimp_Gs, hImg_Gs, _⟩ :=
    hLiftOpenSeg avoid_Gsub_env hClosed_avoid_Gsub_env g12Ext5OutVerts Gs
      hSimp_5out_poly hDisj_5out_poly_avoid hSub_G
  have hDisj_Gs_poly_avoid : Disjoint (plPolyImage Gs) avoid_Gsub_env := by
    rw [hImg_Gs]
    exact hDisj_5out_poly_avoid
  obtain ⟨ε_Gsub, hValid_Gs, hDisj_Gs_tri_avoid⟩ :=
    corner_round_avoidance_and_radius_tools.2.2.1 avoid_Gsub_env hClosed_avoid_Gsub_env
      Gs hSimp_Gs hDisj_Gs_poly_avoid
  have hDisj_Gs_env_avoid : Disjoint (polyRoundEnv Gs ε_Gsub) avoid_Gsub_env :=
    (hEnvDisj_iff Gs ε_Gsub avoid_Gsub_env).mpr ⟨hDisj_Gs_poly_avoid, hDisj_Gs_tri_avoid⟩
  have hDisj_Gs_tor_env : Disjoint (polyRoundEnv Gs ε_Gsub) rbgTorus3 :=
    (Set.disjoint_union_right.mp hDisj_Gs_env_avoid).1
  have hDisj_Bsub_Gs_env : Disjoint (polyRoundEnv bSubVerts ε_Bsub) (polyRoundEnv Gs ε_Gsub) :=
    (Set.disjoint_union_right.mp hDisj_Gs_env_avoid).2.symm
  obtain ⟨G_sub, hGsub_eq⟩ := hMkKnot Gs ε_Gsub hSimp_Gs hValid_Gs
  let avoid_Gsub_sm : Set R3 := rbgTorus3 ∪ Set.range B_sub.curve
  have hSub_Gsub_sm : avoid_Gsub_sm ⊆ avoid_Gsub_env :=
    Set.union_subset_union_right rbgTorus3
      (hRange_sub_env B_sub bSubVerts ε_Bsub hValid_Bsub hBsub_eq)
  have hClosed_avoid_Gsub_sm : IsClosed avoid_Gsub_sm :=
    hClosed_rbgTorus3.union (hClosed_knotRange B_sub)
  obtain ⟨_, _, hIso_Gsub⟩ :=
    hLiftOpenSeg avoid_Gsub_sm hClosed_avoid_Gsub_sm g12Ext5OutVerts Gs
      hSimp_5out_poly (Disjoint.mono_right hSub_Gsub_sm hDisj_5out_poly_avoid) hSub_G
  obtain ⟨Ψ_Gsub, hFix_Gsub, hImg_Ψ_Gsub⟩ :=
    hIso_Gsub ε_5out ε_Gsub hValid_5out hValid_Gs
      (fun k => Disjoint.mono_right hSub_Gsub_sm (hDisj_5out_tri_avoid k))
      (fun k => Disjoint.mono_right hSub_Gsub_sm (hDisj_Gs_tri_avoid k))
      G_5out G_sub hG5out_eq hGsub_eq
  have hChain2b : RBGAnnulusChain B_sub 0 G_5out 0 B_sub 0 G_sub 0 :=
    hStepG_of_fix B_sub G_5out G_sub Ψ_Gsub hFix_Gsub hImg_Ψ_Gsub
  
  have hLen_Bw : bWestVerts.length = bSubVerts.length := List.length_map _
  have hLen_Gw : Gw.length = Gs.length := List.length_map _
  have hHom_west : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      IsSimplePoly (lerpVerts bSubVerts bWestVerts s) ∧
      IsSimplePoly (lerpVerts Gs Gw s) ∧
      Disjoint (plPolyImage (lerpVerts bSubVerts bWestVerts s))
        (plPolyImage (lerpVerts Gs Gw s)) ∧
      Disjoint (plPolyImage (lerpVerts bSubVerts bWestVerts s)) rbgTorus3 ∧
      Disjoint (plPolyImage (lerpVerts Gs Gw s)) rbgTorus3 := by
    intro s hs
    obtain ⟨hSB, hDisjBG, hDisjBT, hDisjGT⟩ := hBw_hom s hs
    obtain ⟨_, hSG, hImgG⟩ := hGsGw_hom s hs
    rw [hImgG]
    exact ⟨hSB, hSG, hDisjBG, hDisjBT, hDisjGT⟩
  obtain ⟨B_west, G_west, ε_west, _, _, hValid_Bw, hValid_Gw,
      hBwest_eq, hGwest_eq, hDisj_Bw_Gw_env, hDisj_Bw_tor_env, hDisj_Gw_tor_env, hChain3⟩ :=
    hLift2Comp bSubVerts bWestVerts Gs Gw hLen_Bw hLen_Gw hHom_west
      B_sub G_sub ε_Bsub ε_Gsub hValid_Bsub hValid_Gs hBsub_eq hGsub_eq
      hDisj_Bsub_Gs_env hDisj_Bsub_tor_env hDisj_Gs_tor_env
  
  have hSimp_Gw : IsSimplePoly Gw := by
    have h1 := (hGsGw_hom 1 ⟨zero_le_one, le_rfl⟩).2.1
    rwa [hLerp_one Gs Gw hLen_Gw] at h1
  have hImg_Gw : plPolyImage Gw = westShearMap 1 '' plPolyImage g12Ext5OutVerts := by
    have h1 := (hGsGw_hom 1 ⟨zero_le_one, le_rfl⟩).2.2
    rwa [hLerp_one Gs Gw hLen_Gw] at h1
  let avoid_Gw_st : Set R3 := (rbgTorus3 ∪ polyRoundEnv bWestVerts ε_west) ∪ T_st
  have hClosed_avoid_Gw_st : IsClosed avoid_Gw_st :=
    (hClosed_rbgTorus3.union (hClosed_polyRoundEnv bWestVerts ε_west hValid_Bw.1)).union
      (hClosed_tri3 _ _ _)
  have hDisj_Gw_poly_st : Disjoint (plPolyImage Gw) avoid_Gw_st := by
    have h1 : Disjoint (plPolyImage Gw) rbgTorus3 :=
      ((hEnvDisj_iff Gw ε_west rbgTorus3).mp hDisj_Gw_tor_env).1
    have h2 : Disjoint (plPolyImage Gw) (polyRoundEnv bWestVerts ε_west) :=
      ((hEnvDisj_iff Gw ε_west (polyRoundEnv bWestVerts ε_west)).mp hDisj_Bw_Gw_env.symm).1
    have h3 : Disjoint (plPolyImage Gw) T_st := by
      rw [hImg_Gw]
      exact hDisj_Tst_Gw.symm
    exact Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr ⟨h1, h2⟩, h3⟩
  obtain ⟨ε_Gw_st, hValid_Gw_st, hDisj_Gw_st_tri⟩ :=
    corner_round_avoidance_and_radius_tools.2.2.1 avoid_Gw_st hClosed_avoid_Gw_st
      Gw hSimp_Gw hDisj_Gw_poly_st
  have hDisj_Gw_st_env : Disjoint (polyRoundEnv Gw ε_Gw_st) avoid_Gw_st :=
    (hEnvDisj_iff Gw ε_Gw_st avoid_Gw_st).mpr ⟨hDisj_Gw_poly_st, hDisj_Gw_st_tri⟩
  have hDisj_Gw_st_torB :
      Disjoint (polyRoundEnv Gw ε_Gw_st) (rbgTorus3 ∪ polyRoundEnv bWestVerts ε_west) :=
    (Set.disjoint_union_right.mp hDisj_Gw_st_env).1
  have hDisj_Gw_st_Tst : Disjoint (polyRoundEnv Gw ε_Gw_st) T_st :=
    (Set.disjoint_union_right.mp hDisj_Gw_st_env).2
  have hDisj_Gw_st_tor : Disjoint (polyRoundEnv Gw ε_Gw_st) rbgTorus3 :=
    (Set.disjoint_union_right.mp hDisj_Gw_st_torB).1
  have hDisj_Bw_Gw_st_env :
      Disjoint (polyRoundEnv bWestVerts ε_west) (polyRoundEnv Gw ε_Gw_st) :=
    (Set.disjoint_union_right.mp hDisj_Gw_st_torB).2.symm
  obtain ⟨G_west', hGwest'_eq⟩ := hMkKnot Gw ε_Gw_st hSimp_Gw hValid_Gw_st
  let P_Gw : PLKnot := ⟨Gw, hSimp_Gw.1⟩
  let avoid_Gw_sm : Set R3 := rbgTorus3 ∪ Set.range B_west.curve
  have hClosed_avoid_Gw_sm : IsClosed avoid_Gw_sm :=
    hClosed_rbgTorus3.union (hClosed_knotRange B_west)
  have hSub_Gw_sm : avoid_Gw_sm ⊆ rbgTorus3 ∪ polyRoundEnv bWestVerts ε_west :=
    Set.union_subset_union_right rbgTorus3
      (hRange_sub_env B_west bWestVerts ε_west hValid_Bw hBwest_eq)
  have hDisj_Gw_old_env :
      Disjoint (polyRoundEnv Gw ε_west) (rbgTorus3 ∪ polyRoundEnv bWestVerts ε_west) :=
    Set.disjoint_union_right.mpr ⟨hDisj_Gw_tor_env, hDisj_Bw_Gw_env.symm⟩
  obtain ⟨hDisj_Gw_old_poly, hDisj_Gw_old_tri⟩ :=
    (hEnvDisj_iff Gw ε_west (rbgTorus3 ∪ polyRoundEnv bWestVerts ε_west)).mp hDisj_Gw_old_env
  obtain ⟨_, hDisj_Gw_new_tri⟩ :=
    (hEnvDisj_iff Gw ε_Gw_st (rbgTorus3 ∪ polyRoundEnv bWestVerts ε_west)).mp hDisj_Gw_st_torB
  obtain ⟨Ψ_Gw_st, hFix_Gw_st, hImg_Ψ_Gw_st⟩ :=
    hAvoidIso avoid_Gw_sm hClosed_avoid_Gw_sm P_Gw P_Gw
      (fun s t hs ht heq => hSimp_Gw.2 s hs t ht heq)
      (fun s t hs ht heq => hSimp_Gw.2 s hs t ht heq)
      (Disjoint.mono_right hSub_Gw_sm hDisj_Gw_old_poly)
      (Relation.ReflTransGen.refl)
      ε_west ε_Gw_st hValid_Gw hValid_Gw_st
      (fun k => Disjoint.mono_right hSub_Gw_sm (hDisj_Gw_old_tri k))
      (fun k => Disjoint.mono_right hSub_Gw_sm (hDisj_Gw_new_tri k))
      G_west G_west' hGwest_eq hGwest'_eq
  have hChain4a : RBGAnnulusChain B_west 0 G_west 0 B_west 0 G_west' 0 :=
    hStepG_of_fix B_west G_west G_west' Ψ_Gw_st hFix_Gw_st hImg_Ψ_Gw_st
  
  have hSimp_Bw : IsSimplePoly bWestVerts := by
    have h1 := (hBw_hom 1 ⟨zero_le_one, le_rfl⟩).1
    rwa [hLerp_one bSubVerts bWestVerts hLen_Bw] at h1
  have hDisj_Tst_tor : Disjoint T_st rbgTorus3 := by
    let H_low : Set R3 := {x : R3 | x 2 ≤ (-76 / 1024 : ℝ)}
    have hConv_low : Convex ℝ H_low := by
      intro x hx y hy a b ha hb hab
      change (a • x + b • y) 2 ≤ (-76 / 1024 : ℝ)
      have hx' : x 2 ≤ (-76 / 1024 : ℝ) := hx
      have hy' : y 2 ≤ (-76 / 1024 : ℝ) := hy
      have hval : (a • x + b • y) 2 = a * x 2 + b * y 2 := by simp
      rw [hval]
      nlinarith
    have hTst_low : T_st ⊆ H_low := by
      apply convexHull_min _ hConv_low
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · change _ ≤ (-76 / 1024 : ℝ)
        norm_num [q1024ToR3, BraidClosure.mkR3]
      · change _ ≤ (-76 / 1024 : ℝ)
        norm_num [bStapleCornerPt, q1024ToR3, BraidClosure.mkR3]
      · change _ ≤ (-76 / 1024 : ℝ)
        norm_num [q1024ToR3, BraidClosure.mkR3]
    rw [Set.disjoint_left]
    intro x hxT hxTor
    have hx_hi : x 2 ≤ (-76 / 1024 : ℝ) := hTst_low hxT
    have hx_lo : -(1 / 16 : ℝ) ≤ x 2 := (abs_le.mp hxTor.2.2).1
    linarith
  let avoid_Bst_env : Set R3 := rbgTorus3 ∪ polyRoundEnv Gw ε_Gw_st
  have hClosed_avoid_Bst_env : IsClosed avoid_Bst_env :=
    hClosed_rbgTorus3.union (hClosed_polyRoundEnv Gw ε_Gw_st hValid_Gw_st.1)
  have hDisj_Bw_env_avoid_st : Disjoint (polyRoundEnv bWestVerts ε_west) avoid_Bst_env :=
    Set.disjoint_union_right.mpr ⟨hDisj_Bw_tor_env, hDisj_Bw_Gw_st_env⟩
  obtain ⟨hDisj_Bw_poly_avoid_st, hDisj_Bw_tri_avoid_st⟩ :=
    (hEnvDisj_iff bWestVerts ε_west avoid_Bst_env).mp hDisj_Bw_env_avoid_st
  have hDisj_Tst_avoid_Bst_env : Disjoint T_st avoid_Bst_env :=
    Set.disjoint_union_right.mpr ⟨hDisj_Tst_tor, hDisj_Gw_st_Tst.symm⟩
  have hDisj_Bst_poly_avoid_st : Disjoint (plPolyImage bWestStapleVerts) avoid_Bst_env :=
    Disjoint.mono_left hImg_Bst_sub
      (Set.disjoint_union_left.mpr ⟨hDisj_Bw_poly_avoid_st, hDisj_Tst_avoid_Bst_env⟩)
  obtain ⟨ε_Bst, hValid_Bst, hDisj_Bst_tri_avoid_st⟩ :=
    corner_round_avoidance_and_radius_tools.2.2.1 avoid_Bst_env hClosed_avoid_Bst_env
      bWestStapleVerts hSimp_Bst hDisj_Bst_poly_avoid_st
  have hDisj_Bst_env_avoid_st : Disjoint (polyRoundEnv bWestStapleVerts ε_Bst) avoid_Bst_env :=
    (hEnvDisj_iff bWestStapleVerts ε_Bst avoid_Bst_env).mpr
      ⟨hDisj_Bst_poly_avoid_st, hDisj_Bst_tri_avoid_st⟩
  have hDisj_Bst_tor_env : Disjoint (polyRoundEnv bWestStapleVerts ε_Bst) rbgTorus3 :=
    (Set.disjoint_union_right.mp hDisj_Bst_env_avoid_st).1
  have hDisj_Bst_Gw_st_env :
      Disjoint (polyRoundEnv bWestStapleVerts ε_Bst) (polyRoundEnv Gw ε_Gw_st) :=
    (Set.disjoint_union_right.mp hDisj_Bst_env_avoid_st).2
  obtain ⟨B_staple, hBstaple_eq⟩ := hMkKnot bWestStapleVerts ε_Bst hSimp_Bst hValid_Bst
  let avoid_Bst_sm : Set R3 := rbgTorus3 ∪ Set.range G_west'.curve
  have hClosed_avoid_Bst_sm : IsClosed avoid_Bst_sm :=
    hClosed_rbgTorus3.union (hClosed_knotRange G_west')
  have hRange_Gw_st : Set.range G_west'.curve ⊆ polyRoundEnv Gw ε_Gw_st :=
    hRange_sub_env G_west' Gw ε_Gw_st hValid_Gw_st hGwest'_eq
  have hSub_Bst_sm : avoid_Bst_sm ⊆ avoid_Bst_env :=
    Set.union_subset_union_right rbgTorus3 hRange_Gw_st
  have hDisj_Tst_Gw_range : Disjoint T_st (Set.range G_west'.curve) :=
    Disjoint.mono_right hRange_Gw_st hDisj_Gw_st_Tst.symm
  have hStep_Bw_Bst : AvoidPLStep avoid_Bst_sm bWestVerts bWestStapleVerts :=
    ⟨hSimp_Bw, hSimp_Bst,
     Disjoint.mono_right hSub_Bst_sm hDisj_Bw_poly_avoid_st,
     Disjoint.mono_right hSub_Bst_sm hDisj_Bst_poly_avoid_st,
     Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hExpand_Bst _ hDisj_Tst_Gw_range)))))⟩
  let P_Bw : PLKnot := ⟨bWestVerts, hSimp_Bw.1⟩
  let P_Bst : PLKnot := ⟨bWestStapleVerts, hSimp_Bst.1⟩
  obtain ⟨Ψ_Bst, hFix_Bst, hImg_Ψ_Bst⟩ :=
    hAvoidIso avoid_Bst_sm hClosed_avoid_Bst_sm P_Bw P_Bst
      (fun s t hs ht heq => hSimp_Bw.2 s hs t ht heq)
      (fun s t hs ht heq => hSimp_Bst.2 s hs t ht heq)
      (Disjoint.mono_right hSub_Bst_sm hDisj_Bw_poly_avoid_st)
      (Relation.ReflTransGen.tail Relation.ReflTransGen.refl hStep_Bw_Bst)
      ε_west ε_Bst hValid_Bw hValid_Bst
      (fun k => Disjoint.mono_right hSub_Bst_sm (hDisj_Bw_tri_avoid_st k))
      (fun k => Disjoint.mono_right hSub_Bst_sm (hDisj_Bst_tri_avoid_st k))
      B_west B_staple hBwest_eq hBstaple_eq
  have hChain4b : RBGAnnulusChain B_west 0 G_west' 0 B_staple 0 G_west' 0 :=
    hStepB_of_fix B_west B_staple G_west' Ψ_Bst hFix_Bst hImg_Ψ_Bst
  
  have hLen_Bh : bHighVerts.length = bWestStapleVerts.length := by
    simp [bHighVerts]
  have hLen_Gh : Gh.length = Gw.length := List.length_map _
  have hHom_zlift : ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      IsSimplePoly (lerpVerts bWestStapleVerts bHighVerts lam) ∧
      IsSimplePoly (lerpVerts Gw Gh lam) ∧
      Disjoint (plPolyImage (lerpVerts bWestStapleVerts bHighVerts lam))
        (plPolyImage (lerpVerts Gw Gh lam)) ∧
      Disjoint (plPolyImage (lerpVerts bWestStapleVerts bHighVerts lam)) rbgTorus3 ∧
      Disjoint (plPolyImage (lerpVerts Gw Gh lam)) rbgTorus3 := by
    intro lam hlam
    obtain ⟨hSB, hDisjBG, hDisjBT, hDisjGT⟩ := hBh_hom lam hlam
    obtain ⟨_, hSG, hImgG⟩ := hGwGh_hom lam hlam
    rw [hImgG]
    exact ⟨hSB, hSG, hDisjBG, hDisjBT, hDisjGT⟩
  obtain ⟨B_high, G_high, ε_end, _, _, _, hValid_Gh,
      _, hGhigh_eq, _, _, _, hChain5⟩ :=
    hLift2Comp bWestStapleVerts bHighVerts Gw Gh hLen_Bh hLen_Gh hHom_zlift
      B_staple G_west' ε_Bst ε_Gw_st hValid_Bst hValid_Gw_st hBstaple_eq hGwest'_eq
      hDisj_Bst_Gw_st_env hDisj_Bst_tor_env hDisj_Gw_st_tor
  
  let P_high : PLKnot := ⟨Gh, hGh_len⟩
  obtain ⟨hPhigh_simp, hPhigh_z, hDelta_5out_high⟩ := hPhigh_spec P_high rfl
  have hDelta_high_g12 : PLDeltaEquiv P_high P_g12 :=
    ⟨hPhigh_simp, hSimp_g12,
      Relation.EqvGen.symm _ _
        (Relation.EqvGen.trans _ _ _ hDelta_g12_5out.2.2 hDelta_5out_high.2.2)⟩
  have hChain_total : RBGAnnulusChain B_vt 0 G₁₂ 0 B_high 0 G_high 0 :=
    hChain_trans hChain1
      (hChain_trans hChain2a
        (hChain_trans hChain2b
          (hChain_trans hChain3
            (hChain_trans hChain4a
              (hChain_trans hChain4b hChain5)))))
  exact ⟨B_high, G_high, P_high, ε_end,
    hChain_total, hPhigh_simp, hValid_Gh, hGhigh_eq, hPhigh_z, hDelta_high_g12⟩


theorem frame10_five_slides_and_high_lift (hAvoidIso : AvoidPLChainIsoProp)
    (hBand : GeneralBandSumStepProp)
    (B₁₀ G₁₀ : Knot)
    (hChk10 : IsFrame10Checkpoint B₁₀ G₁₀)
    (hLk10 : gaussLinking G₁₀.curve B₁₀.curve = 0) :
    ∃ B_high G_high : Knot, ∃ P_high P_g12 : PLKnot, ∃ ε_end : ℝ,
      RBGAnnulusChain B₁₀ 0 G₁₀ 0 B_high 0 G_high 0 ∧
      P_high.IsSimple ∧
      P_g12.IsSimple ∧
      P_g12.vertices = g12CleanVerts ∧
      ValidRoundingRadius P_high.vertices ε_end ∧
      G_high.curve = smoothCornerRound P_high.vertices ε_end ∧
      (∀ x ∈ Set.range G_high.curve, 3 / 4 ≤ x 2) ∧
      PLDeltaEquiv P_high P_g12 :=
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
  obtain ⟨B_vt, G₀, hBvt_eq, hG0_eq, hChain1, hLk0, hMiterSpec⟩ :=
    frame10_verticalize_and_blue_miter_tube hAvoidIso B₁₀ G₁₀ hChk10 hLk10
  have hSlide : SingleMiterSlideProp :=
    single_miter_band_slide_and_rounding hAvoidIso hBand
  obtain ⟨G₁₂, P_g12, hPg12_verts, hSimp_g12, hValid_g12, hG12_eq, hChain2⟩ :=
    five_linear_expansions_to_g12_clean hAvoidIso hSlide B_vt G₀ hBvt_eq hMiterSpec hG0_eq hLk0
  obtain ⟨B_high, G_high, P_high, ε_end,
      hChain3, hSimp_high, hValid_high, hG_high_eq, hVerts_high_z, hDelta_high_g12⟩ :=
    g12_clean_exterior_west_lift_and_delta_equiv hAvoidIso B_vt G₁₂ P_g12
      hBvt_eq hMiterSpec hPg12_verts hSimp_g12 hValid_g12 hG12_eq
  have hChain_total : RBGAnnulusChain B₁₀ 0 G₁₀ 0 B_high 0 G_high 0 :=
    hChain_trans hChain1 (hChain_trans hChain2 hChain3)
  let H_up : Set R3 := {x : R3 | 3 / 4 ≤ x 2}
  have hConv_up : Convex ℝ H_up := by
    intro x hx y hy a b ha hb hab
    change 3 / 4 ≤ (a • x + b • y) 2
    have hx' : 3 / 4 ≤ x 2 := hx
    have hy' : 3 / 4 ≤ y 2 := hy
    have hval : (a • x + b • y) 2 = a * x 2 + b * y 2 := by simp
    rw [hval]
    nlinarith
  have hLen : 3 ≤ P_high.vertices.length := hValid_high.1
  have hEpsPos : 0 < ε_end := hValid_high.2.1
  have hEpsLe : ε_end ≤ 1 / 4 := hValid_high.2.2.1
  have hV_ne : P_high.vertices.length ≠ 0 := by omega
  have hPlCurve_z : ∀ t : ℝ, plCurve P_high.vertices t ∈ H_up := by
    intro t
    change 3 / 4 ≤ (plCurve P_high.vertices t) 2
    unfold plCurve
    simp only [hV_ne, ↓reduceDIte]
    set n : ℕ := P_high.vertices.length
    set s : ℝ := t - (n : ℝ) * (Int.floor (t / (n : ℝ)) : ℝ)
    set k : ℕ := (Int.floor s).toNat
    set α : ℝ := s - (k : ℝ)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast (show 0 < P_high.vertices.length by omega)
    have hs_nonneg : 0 ≤ s := by
      have hfl : (Int.floor (t / (n : ℝ)) : ℝ) ≤ t / (n : ℝ) := Int.floor_le _
      have hmul : (Int.floor (t / (n : ℝ)) : ℝ) * (n : ℝ) ≤ t :=
        (le_div_iff₀ hn_pos).mp hfl
      dsimp [s]
      linarith
    have hfls_nonneg : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs_nonneg
    have hk_eq : (k : ℝ) = (Int.floor s : ℝ) := by
      dsimp [k]
      exact_mod_cast Int.toNat_of_nonneg hfls_nonneg
    have hα0 : 0 ≤ α := by
      have hle : (Int.floor s : ℝ) ≤ s := Int.floor_le s
      dsimp [α]
      linarith
    have hα1 : α ≤ 1 := by
      have hlt : s < (Int.floor s : ℝ) + 1 := Int.lt_floor_add_one s
      dsimp [α]
      linarith
    let u_pt : R3 := P_high.vertices[k % n]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hV_ne))
    let w_pt : R3 := P_high.vertices[(k + 1) % n]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hV_ne))
    have hu : 3 / 4 ≤ u_pt 2 := hVerts_high_z _ (List.getElem_mem _)
    have hw : 3 / 4 ≤ w_pt 2 := hVerts_high_z _ (List.getElem_mem _)
    change 3 / 4 ≤ ((1 - α) • u_pt + α • w_pt) 2
    have hcoord : ((1 - α) • u_pt + α • w_pt) 2 = (1 - α) * u_pt 2 + α * w_pt 2 := by simp
    rw [hcoord]
    nlinarith
  have hRange_z : ∀ x ∈ Set.range G_high.curve, 3 / 4 ≤ x 2 := by
    intro x hx
    rw [hG_high_eq] at hx
    have hSub :=
      corner_round_avoidance_and_radius_tools.1 P_high.vertices ε_end hLen hEpsPos hEpsLe hx
    rcases hSub with hx_poly | hx_tri
    · rcases hx_poly with ⟨t, _, rfl⟩
      exact hPlCurve_z t
    · rcases Set.mem_iUnion.mp hx_tri with ⟨k, hk⟩
      have hTri_sub : cornerTri P_high.vertices ε_end k ⊆ H_up := by
        unfold cornerTri
        apply convexHull_min _ hConv_up
        intro y hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl | rfl
        · exact hPlCurve_z _
        · exact hVerts_high_z _ (List.getElem_mem _)
        · exact hPlCurve_z _
      exact hTri_sub hk
  exact ⟨B_high, G_high, P_high, P_g12, ε_end,
    hChain_total, hSimp_high, hSimp_g12, hPg12_verts, hValid_high, hG_high_eq, hRange_z,
    hDelta_high_g12⟩


theorem z3_check_simple_and_disjoint_sound (V : List (ℤ × ℤ × ℤ))
    (hChk : checkSimpleZ3 V = true) :
    IsSimplePoly (V.map z3ToR3) :=
by
  have hGetEq : ∀ {α : Type} (L : List α) (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    rintro α L a _ ha hb rfl
    rfl
  have hz3_0 : ∀ q : ℤ × ℤ × ℤ, (z3ToR3 q) 0 = (q.1 : ℝ) := by
    rintro ⟨x, y, z⟩
    simp [z3ToR3, BraidClosure.mkR3]
  have hz3_1 : ∀ q : ℤ × ℤ × ℤ, (z3ToR3 q) 1 = (q.2.1 : ℝ) := by
    rintro ⟨x, y, z⟩
    simp [z3ToR3, BraidClosure.mkR3]
  have hz3_2 : ∀ q : ℤ × ℤ × ℤ, (z3ToR3 q) 2 = (q.2.2 : ℝ) := by
    rintro ⟨x, y, z⟩
    simp [z3ToR3, BraidClosure.mkR3]
  have hz3_inj : ∀ {p q : ℤ × ℤ × ℤ}, z3ToR3 p = z3ToR3 q → p = q := by
    rintro ⟨p0, p1, p2⟩ ⟨q0, q1, q2⟩ h
    have h0 : ((p0 : ℤ) : ℝ) = (q0 : ℝ) := by
      have hc := congrArg (fun x : R3 => x 0) h
      simpa [hz3_0] using hc
    have h1 : ((p1 : ℤ) : ℝ) = (q1 : ℝ) := by
      have hc := congrArg (fun x : R3 => x 1) h
      simpa [hz3_1] using hc
    have h2 : ((p2 : ℤ) : ℝ) = (q2 : ℝ) := by
      have hc := congrArg (fun x : R3 => x 2) h
      simpa [hz3_2] using hc
    rcases Int.cast_inj.mp h0 with rfl
    rcases Int.cast_inj.mp h1 with rfl
    rcases Int.cast_inj.mp h2 with rfl
    rfl
  have hConvBounds : ∀ (a b r : ℝ), 0 ≤ r → r ≤ 1 →
      min a b ≤ (1 - r) * a + r * b ∧ (1 - r) * a + r * b ≤ max a b := by
    intro a b r hr0 hr1
    have hmin_a : min a b ≤ a := min_le_left a b
    have hmin_b : min a b ≤ b := min_le_right a b
    have hmax_a : a ≤ max a b := le_max_left a b
    have hmax_b : b ≤ max a b := le_max_right a b
    have h1r : 0 ≤ 1 - r := by linarith
    constructor
    · calc min a b = (1 - r) * min a b + r * min a b := by ring
        _ ≤ (1 - r) * a + r * b :=
          add_le_add (mul_le_mul_of_nonneg_left hmin_a h1r)
            (mul_le_mul_of_nonneg_left hmin_b hr0)
    · calc (1 - r) * a + r * b
          ≤ (1 - r) * max a b + r * max a b :=
            add_le_add (mul_le_mul_of_nonneg_left hmax_a h1r)
              (mul_le_mul_of_nonneg_left hmax_b hr0)
        _ = max a b := by ring
  have hCycleAux : ∀ (w₀ : ℤ × ℤ × ℤ) (L : List (ℤ × ℤ × ℤ)),
      (z3CycleEdgesAux w₀ L).length = L.length ∧
      ∀ (i : ℕ) (hiE : i < (z3CycleEdgesAux w₀ L).length) (hiL : i < L.length),
        ((∀ hi1 : i + 1 < L.length,
            (z3CycleEdgesAux w₀ L)[i]'hiE = (L[i]'hiL, L[i + 1]'hi1)) ∧
         (i + 1 = L.length →
            (z3CycleEdgesAux w₀ L)[i]'hiE = (L[i]'hiL, w₀))) := by
    intro w₀ L
    induction L with
    | nil =>
      refine ⟨rfl, ?_⟩
      intro i _ hiL
      simp at hiL
    | cons x tl ih =>
      cases tl with
      | nil =>
        refine ⟨rfl, ?_⟩
        intro i hiE hiL
        simp only [List.length_singleton] at hiL
        have hi0 : i = 0 := by omega
        subst hi0
        refine ⟨?_, ?_⟩
        · intro hi1
          simp at hi1
        · intro _
          rfl
      | cons y rest =>
        refine ⟨by simp only [z3CycleEdgesAux, List.length_cons, ih.1], ?_⟩
        intro i hiE hiL
        cases i with
        | zero =>
          refine ⟨?_, ?_⟩
          · intro _
            rfl
          · intro heq
            simp only [List.length_cons] at heq
            omega
        | succ k =>
          have hkE : k < (z3CycleEdgesAux w₀ (y :: rest)).length := by
            simp only [z3CycleEdgesAux, List.length_cons] at hiE
            omega
          have hkL : k < (y :: rest).length := by
            simp only [List.length_cons] at hiL
            omega
          refine ⟨?_, ?_⟩
          · intro hi1
            have hk1 : k + 1 < (y :: rest).length := by
              simp only [List.length_cons] at hi1 ⊢
              omega
            exact (ih.2 k hkE hkL).1 hk1
          · intro heq
            have hk_eq : k + 1 = (y :: rest).length := by
              simp only [List.length_cons] at heq ⊢
              omega
            exact (ih.2 k hkE hkL).2 hk_eq
  have hAdjList : ∀ (E : List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))),
      z3AdjSimpleEdges E = true →
      (∀ (k : ℕ) (hk : k < E.length), (E[k]'hk).1 ≠ (E[k]'hk).2) ∧
      (∀ (k : ℕ) (hk : k < E.length) (hk1 : k + 1 < E.length),
        z3IsCollinear (E[k]'hk).1 (E[k]'hk).2 (E[k + 1]'hk1).2 = false ∨
        0 < z3Dot (z3Sub (E[k]'hk).2 (E[k]'hk).1) (z3Sub (E[k + 1]'hk1).2 (E[k]'hk).2)) := by
    intro E
    induction E with
    | nil =>
      intro _
      refine ⟨?_, ?_⟩
      · intro k hk; simp at hk
      · intro k hk _; simp at hk
    | cons hd tl ih =>
      rcases hd with ⟨A, B⟩
      intro hAdj
      simp only [z3AdjSimpleEdges, Bool.and_eq_true] at hAdj
      rcases hAdj with ⟨⟨hAB_b, hMid⟩, hTl⟩
      have hAB : A ≠ B := bne_iff_ne.mp hAB_b
      obtain ⟨ih1, ih2⟩ := ih hTl
      refine ⟨?_, ?_⟩
      · intro k hk
        cases k with
        | zero => exact hAB
        | succ k' =>
          have hk' : k' < tl.length := by simp only [List.length_cons] at hk; omega
          simpa only [List.getElem_cons_succ] using ih1 k' hk'
      · intro k hk hk1
        cases k with
        | zero =>
          cases tl with
          | nil =>
            simp at hk1
          | cons e2 tl' =>
            rcases e2 with ⟨B', C⟩
            simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hMid
            simpa only [List.getElem_cons_zero, List.getElem_cons_succ] using hMid
        | succ k' =>
          have hk' : k' < tl.length := by simp only [List.length_cons] at hk; omega
          have hk1' : k' + 1 < tl.length := by simp only [List.length_cons] at hk1; omega
          simpa only [List.getElem_cons_succ] using ih2 k' hk' hk1'
  have hAdjSound : ∀ (A B C : ℤ × ℤ × ℤ),
      A ≠ B →
      (z3IsCollinear A B C = false ∨ 0 < z3Dot (z3Sub B A) (z3Sub C B)) →
      segment ℝ (z3ToR3 A) (z3ToR3 B) ∩ segment ℝ (z3ToR3 B) (z3ToR3 C) ⊆ {z3ToR3 B} := by
    intro A B C hAB hTurn X hX
    rcases hX with ⟨hX1, hX2⟩
    rw [segment_eq_image] at hX1
    rw [segment_eq_image] at hX2
    rcases hX1 with ⟨α, ⟨hα0, hα1⟩, hX1_eq⟩
    rcases hX2 with ⟨β, ⟨hβ0, hβ1⟩, hX2_eq⟩
    let u0 : ℝ := (B.1 : ℝ) - (A.1 : ℝ)
    let u1 : ℝ := (B.2.1 : ℝ) - (A.2.1 : ℝ)
    let u2 : ℝ := (B.2.2 : ℝ) - (A.2.2 : ℝ)
    let v0 : ℝ := (C.1 : ℝ) - (B.1 : ℝ)
    let v1 : ℝ := (C.2.1 : ℝ) - (B.2.1 : ℝ)
    let v2 : ℝ := (C.2.2 : ℝ) - (B.2.2 : ℝ)
    have heq : (1 - α) • z3ToR3 A + α • z3ToR3 B = (1 - β) • z3ToR3 B + β • z3ToR3 C :=
      hX1_eq.trans hX2_eq.symm
    have h0 : (1 - α) * u0 + β * v0 = 0 := by
      have hc := congrArg (fun x : R3 => x 0) heq
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hz3_0] at hc
      dsimp only [u0, v0]
      linarith
    have h1 : (1 - α) * u1 + β * v1 = 0 := by
      have hc := congrArg (fun x : R3 => x 1) heq
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hz3_1] at hc
      dsimp only [u1, v1]
      linarith
    have h2 : (1 - α) * u2 + β * v2 = 0 := by
      have hc := congrArg (fun x : R3 => x 2) heq
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hz3_2] at hc
      dsimp only [u2, v2]
      linarith
    have hα_eq_one : α = 1 := by
      rcases hTurn with hCol | hDot
      · unfold z3IsCollinear at hCol
        have hCrossNe : z3Cross (z3Sub B A) (z3Sub C A) ≠ (0, 0, 0) :=
          beq_eq_false_iff_ne.mp hCol
        by_contra hα_ne
        have h1α_ne : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hα_ne)
        have hk0 : ((z3Cross (z3Sub B A) (z3Sub C A)).1 : ℝ) = u1 * v2 - u2 * v1 := by
          simp only [z3Cross, z3Sub, Int.cast_sub, Int.cast_mul]
          dsimp only [u1, u2, v1, v2]
          ring
        have hk1 : ((z3Cross (z3Sub B A) (z3Sub C A)).2.1 : ℝ) = u2 * v0 - u0 * v2 := by
          simp only [z3Cross, z3Sub, Int.cast_sub, Int.cast_mul]
          dsimp only [u0, u2, v0, v2]
          ring
        have hk2 : ((z3Cross (z3Sub B A) (z3Sub C A)).2.2 : ℝ) = u0 * v1 - u1 * v0 := by
          simp only [z3Cross, z3Sub, Int.cast_sub, Int.cast_mul]
          dsimp only [u0, u1, v0, v1]
          ring
        have hm0 : (1 - α) * ((z3Cross (z3Sub B A) (z3Sub C A)).1 : ℝ) = 0 := by
          rw [hk0]
          linear_combination v2 * h1 - v1 * h2
        have hm1 : (1 - α) * ((z3Cross (z3Sub B A) (z3Sub C A)).2.1 : ℝ) = 0 := by
          rw [hk1]
          linear_combination v0 * h2 - v2 * h0
        have hm2 : (1 - α) * ((z3Cross (z3Sub B A) (z3Sub C A)).2.2 : ℝ) = 0 := by
          rw [hk2]
          linear_combination v1 * h0 - v0 * h1
        have hz0 : (z3Cross (z3Sub B A) (z3Sub C A)).1 = 0 :=
          Int.cast_eq_zero.mp ((mul_eq_zero.mp hm0).resolve_left h1α_ne)
        have hz1 : (z3Cross (z3Sub B A) (z3Sub C A)).2.1 = 0 :=
          Int.cast_eq_zero.mp ((mul_eq_zero.mp hm1).resolve_left h1α_ne)
        have hz2 : (z3Cross (z3Sub B A) (z3Sub C A)).2.2 = 0 :=
          Int.cast_eq_zero.mp ((mul_eq_zero.mp hm2).resolve_left h1α_ne)
        apply hCrossNe
        rcases hK : z3Cross (z3Sub B A) (z3Sub C A) with ⟨k0, k1, k2⟩
        rw [hK] at hz0 hz1 hz2
        dsimp only at hz0 hz1 hz2
        subst hz0; subst hz1; subst hz2
        rfl
      · have hDotR : 0 < u0 * v0 + u1 * v1 + u2 * v2 := by
          have hCast : (0 : ℝ) < (z3Dot (z3Sub B A) (z3Sub C B) : ℝ) := Int.cast_pos.mpr hDot
          simpa only [z3Dot, z3Sub, Int.cast_add, Int.cast_mul, Int.cast_sub,
            u0, u1, u2, v0, v1, v2] using hCast
        have hu_pos : 0 < u0 ^ 2 + u1 ^ 2 + u2 ^ 2 := by
          by_contra hle
          rw [not_lt] at hle
          have hu0_z : u0 = 0 := by nlinarith [sq_nonneg u0, sq_nonneg u1, sq_nonneg u2]
          have hu1_z : u1 = 0 := by nlinarith [sq_nonneg u0, sq_nonneg u1, sq_nonneg u2]
          have hu2_z : u2 = 0 := by nlinarith [sq_nonneg u0, sq_nonneg u1, sq_nonneg u2]
          have hBA0 : A.1 = B.1 :=
            Int.cast_inj.mp (by dsimp only [u0] at hu0_z; linarith : (A.1 : ℝ) = (B.1 : ℝ))
          have hBA1 : A.2.1 = B.2.1 :=
            Int.cast_inj.mp (by dsimp only [u1] at hu1_z; linarith : (A.2.1 : ℝ) = (B.2.1 : ℝ))
          have hBA2 : A.2.2 = B.2.2 :=
            Int.cast_inj.mp (by dsimp only [u2] at hu2_z; linarith : (A.2.2 : ℝ) = (B.2.2 : ℝ))
          apply hAB
          rcases A with ⟨a0, a1, a2⟩
          rcases B with ⟨b0, b1, b2⟩
          dsimp only at hBA0 hBA1 hBA2
          subst hBA0; subst hBA1; subst hBA2
          rfl
        have hComb : (1 - α) * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2) +
            β * (u0 * v0 + u1 * v1 + u2 * v2) = 0 := by
          linear_combination u0 * h0 + u1 * h1 + u2 * h2
        have h1α_nonneg : 0 ≤ 1 - α := by linarith
        nlinarith
    rw [Set.mem_singleton_iff, ← hX1_eq, hα_eq_one]
    simp
  have hSegsDisjSound : ∀ (P1 P2 Q1 Q2 : ℤ × ℤ × ℤ),
      z3SegsDisjoint P1 P2 Q1 Q2 = true →
      Disjoint (segment ℝ (z3ToR3 P1) (z3ToR3 P2)) (segment ℝ (z3ToR3 Q1) (z3ToR3 Q2)) := by
    intro P1 P2 Q1 Q2 hDisj
    rw [Set.disjoint_left]
    intro X hXP hXQ
    rw [segment_eq_image] at hXP
    rw [segment_eq_image] at hXQ
    rcases hXP with ⟨s, ⟨hs0, hs1⟩, hXP_eq⟩
    rcases hXQ with ⟨t, ⟨ht0, ht1⟩, hXQ_eq⟩
    have hX0_P : X 0 = (1 - s) * (P1.1 : ℝ) + s * (P2.1 : ℝ) := by
      have hc := congrArg (fun x : R3 => x 0) hXP_eq.symm
      simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hz3_0] using hc
    have hX1_P : X 1 = (1 - s) * (P1.2.1 : ℝ) + s * (P2.2.1 : ℝ) := by
      have hc := congrArg (fun x : R3 => x 1) hXP_eq.symm
      simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hz3_1] using hc
    have hX2_P : X 2 = (1 - s) * (P1.2.2 : ℝ) + s * (P2.2.2 : ℝ) := by
      have hc := congrArg (fun x : R3 => x 2) hXP_eq.symm
      simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hz3_2] using hc
    have hX0_Q : X 0 = (1 - t) * (Q1.1 : ℝ) + t * (Q2.1 : ℝ) := by
      have hc := congrArg (fun x : R3 => x 0) hXQ_eq.symm
      simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hz3_0] using hc
    have hX1_Q : X 1 = (1 - t) * (Q1.2.1 : ℝ) + t * (Q2.2.1 : ℝ) := by
      have hc := congrArg (fun x : R3 => x 1) hXQ_eq.symm
      simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hz3_1] using hc
    have hX2_Q : X 2 = (1 - t) * (Q1.2.2 : ℝ) + t * (Q2.2.2 : ℝ) := by
      have hc := congrArg (fun x : R3 => x 2) hXQ_eq.symm
      simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hz3_2] using hc
    let u0 : ℝ := (P2.1 : ℝ) - (P1.1 : ℝ)
    let u1 : ℝ := (P2.2.1 : ℝ) - (P1.2.1 : ℝ)
    let u2 : ℝ := (P2.2.2 : ℝ) - (P1.2.2 : ℝ)
    let v0 : ℝ := (Q2.1 : ℝ) - (Q1.1 : ℝ)
    let v1 : ℝ := (Q2.2.1 : ℝ) - (Q1.2.1 : ℝ)
    let v2 : ℝ := (Q2.2.2 : ℝ) - (Q1.2.2 : ℝ)
    let w0 : ℝ := (P1.1 : ℝ) - (Q1.1 : ℝ)
    let w1 : ℝ := (P1.2.1 : ℝ) - (Q1.2.1 : ℝ)
    let w2 : ℝ := (P1.2.2 : ℝ) - (Q1.2.2 : ℝ)
    have hw0 : w0 = t * v0 - s * u0 := by
      dsimp only [w0, v0, u0]
      linarith [hX0_P, hX0_Q]
    have hw1 : w1 = t * v1 - s * u1 := by
      dsimp only [w1, v1, u1]
      linarith [hX1_P, hX1_Q]
    have hw2 : w2 = t * v2 - s * u2 := by
      dsimp only [w2, v2, u2]
      linarith [hX2_P, hX2_Q]
    unfold z3SegsDisjoint at hDisj
    dsimp only at hDisj
    by_cases hBbox :
        max P1.1 P2.1 < min Q1.1 Q2.1 ∨ min P1.1 P2.1 > max Q1.1 Q2.1 ∨
        max P1.2.1 P2.2.1 < min Q1.2.1 Q2.2.1 ∨ min P1.2.1 P2.2.1 > max Q1.2.1 Q2.2.1 ∨
        max P1.2.2 P2.2.2 < min Q1.2.2 Q2.2.2 ∨ min P1.2.2 P2.2.2 > max Q1.2.2 Q2.2.2
    · obtain ⟨hbP0_lo, hbP0_hi⟩ := hConvBounds (P1.1 : ℝ) (P2.1 : ℝ) s hs0 hs1
      obtain ⟨hbQ0_lo, hbQ0_hi⟩ := hConvBounds (Q1.1 : ℝ) (Q2.1 : ℝ) t ht0 ht1
      obtain ⟨hbP1_lo, hbP1_hi⟩ := hConvBounds (P1.2.1 : ℝ) (P2.2.1 : ℝ) s hs0 hs1
      obtain ⟨hbQ1_lo, hbQ1_hi⟩ := hConvBounds (Q1.2.1 : ℝ) (Q2.2.1 : ℝ) t ht0 ht1
      obtain ⟨hbP2_lo, hbP2_hi⟩ := hConvBounds (P1.2.2 : ℝ) (P2.2.2 : ℝ) s hs0 hs1
      obtain ⟨hbQ2_lo, hbQ2_hi⟩ := hConvBounds (Q1.2.2 : ℝ) (Q2.2.2 : ℝ) t ht0 ht1
      rcases hBbox with hB | hB | hB | hB | hB | hB
      · have hR : ((max P1.1 P2.1 : ℤ) : ℝ) < ((min Q1.1 Q2.1 : ℤ) : ℝ) := Int.cast_lt.mpr hB
        simp only [Int.cast_max, Int.cast_min] at hR
        linarith
      · have hR : ((max Q1.1 Q2.1 : ℤ) : ℝ) < ((min P1.1 P2.1 : ℤ) : ℝ) := Int.cast_lt.mpr hB
        simp only [Int.cast_max, Int.cast_min] at hR
        linarith
      · have hR : ((max P1.2.1 P2.2.1 : ℤ) : ℝ) < ((min Q1.2.1 Q2.2.1 : ℤ) : ℝ) := Int.cast_lt.mpr hB
        simp only [Int.cast_max, Int.cast_min] at hR
        linarith
      · have hR : ((max Q1.2.1 Q2.2.1 : ℤ) : ℝ) < ((min P1.2.1 P2.2.1 : ℤ) : ℝ) := Int.cast_lt.mpr hB
        simp only [Int.cast_max, Int.cast_min] at hR
        linarith
      · have hR : ((max P1.2.2 P2.2.2 : ℤ) : ℝ) < ((min Q1.2.2 Q2.2.2 : ℤ) : ℝ) := Int.cast_lt.mpr hB
        simp only [Int.cast_max, Int.cast_min] at hR
        linarith
      · have hR : ((max Q1.2.2 Q2.2.2 : ℤ) : ℝ) < ((min P1.2.2 P2.2.2 : ℤ) : ℝ) := Int.cast_lt.mpr hB
        simp only [Int.cast_max, Int.cast_min] at hR
        linarith
    · rw [ite_eq_right hBbox] at hDisj
      by_cases hPar : (z3Cross (z3Sub P2 P1) (z3Sub Q2 Q1) == (0, 0, 0)) = true
      · rw [ite_eq_left hPar] at hDisj
        by_cases hOff : (z3Cross (z3Sub P1 Q1) (z3Sub P2 P1) != (0, 0, 0)) = true
        · have hOffNe : z3Cross (z3Sub P1 Q1) (z3Sub P2 P1) ≠ (0, 0, 0) :=
            bne_iff_ne.mp hOff
          have hParEq : z3Cross (z3Sub P2 P1) (z3Sub Q2 Q1) = (0, 0, 0) :=
            beq_iff_eq.mp hPar
          have hc0 : u1 * v2 - u2 * v1 = 0 := by
            have hz : (z3Cross (z3Sub P2 P1) (z3Sub Q2 Q1)).1 = 0 :=
              congrArg Prod.fst hParEq
            have hR : ((z3Cross (z3Sub P2 P1) (z3Sub Q2 Q1)).1 : ℝ) = 0 := by
              rw [hz]; norm_num
            simpa only [z3Cross, z3Sub, Int.cast_sub, Int.cast_mul, u1, u2, v1, v2] using hR
          have hc1 : u2 * v0 - u0 * v2 = 0 := by
            have hz : (z3Cross (z3Sub P2 P1) (z3Sub Q2 Q1)).2.1 = 0 :=
              congrArg (fun p => p.2.1) hParEq
            have hR : ((z3Cross (z3Sub P2 P1) (z3Sub Q2 Q1)).2.1 : ℝ) = 0 := by
              rw [hz]; norm_num
            simpa only [z3Cross, z3Sub, Int.cast_sub, Int.cast_mul, u0, u2, v0, v2] using hR
          have hc2 : u0 * v1 - u1 * v0 = 0 := by
            have hz : (z3Cross (z3Sub P2 P1) (z3Sub Q2 Q1)).2.2 = 0 :=
              congrArg (fun p => p.2.2) hParEq
            have hR : ((z3Cross (z3Sub P2 P1) (z3Sub Q2 Q1)).2.2 : ℝ) = 0 := by
              rw [hz]; norm_num
            simpa only [z3Cross, z3Sub, Int.cast_sub, Int.cast_mul, u0, u1, v0, v1] using hR
          have hwux0 : ((z3Cross (z3Sub P1 Q1) (z3Sub P2 P1)).1 : ℝ) = 0 := by
            simp only [z3Cross, z3Sub, Int.cast_sub, Int.cast_mul]
            change w1 * u2 - w2 * u1 = 0
            rw [hw1, hw2]
            linear_combination -t * hc0
          have hwux1 : ((z3Cross (z3Sub P1 Q1) (z3Sub P2 P1)).2.1 : ℝ) = 0 := by
            simp only [z3Cross, z3Sub, Int.cast_sub, Int.cast_mul]
            change w2 * u0 - w0 * u2 = 0
            rw [hw2, hw0]
            linear_combination -t * hc1
          have hwux2 : ((z3Cross (z3Sub P1 Q1) (z3Sub P2 P1)).2.2 : ℝ) = 0 := by
            simp only [z3Cross, z3Sub, Int.cast_sub, Int.cast_mul]
            change w0 * u1 - w1 * u0 = 0
            rw [hw0, hw1]
            linear_combination -t * hc2
          have hz0 : (z3Cross (z3Sub P1 Q1) (z3Sub P2 P1)).1 = 0 := Int.cast_eq_zero.mp hwux0
          have hz1 : (z3Cross (z3Sub P1 Q1) (z3Sub P2 P1)).2.1 = 0 := Int.cast_eq_zero.mp hwux1
          have hz2 : (z3Cross (z3Sub P1 Q1) (z3Sub P2 P1)).2.2 = 0 := Int.cast_eq_zero.mp hwux2
          apply hOffNe
          rcases hW : z3Cross (z3Sub P1 Q1) (z3Sub P2 P1) with ⟨k0, k1, k2⟩
          rw [hW] at hz0 hz1 hz2
          dsimp only at hz0 hz1 hz2
          subst hz0; subst hz1; subst hz2
          rfl
        · rw [ite_eq_right hOff] at hDisj
          obtain ⟨huu_pos, hd_sep⟩ := decide_eq_true_eq.mp hDisj
          let uu : ℤ := z3Dot (z3Sub P2 P1) (z3Sub P2 P1)
          let d0 : ℤ := z3Dot (z3Sub Q1 P1) (z3Sub P2 P1)
          let d1 : ℤ := z3Dot (z3Sub Q2 P1) (z3Sub P2 P1)
          let L : ℝ := (X 0 - (P1.1 : ℝ)) * u0 + (X 1 - (P1.2.1 : ℝ)) * u1 +
            (X 2 - (P1.2.2 : ℝ)) * u2
          have hL_s : L = s * (uu : ℝ) := by
            dsimp only [L, uu, z3Dot, z3Sub]
            rw [hX0_P, hX1_P, hX2_P]
            push_cast
            dsimp only [u0, u1, u2]
            ring
          have hL_t : L = (1 - t) * (d0 : ℝ) + t * (d1 : ℝ) := by
            dsimp only [L, d0, d1, z3Dot, z3Sub]
            rw [hX0_Q, hX1_Q, hX2_Q]
            push_cast
            dsimp only [u0, u1, u2]
            ring
          have huuR : (0 : ℝ) < (uu : ℝ) := Int.cast_pos.mpr huu_pos
          have hL_lo : 0 ≤ L := by
            rw [hL_s]
            exact mul_nonneg hs0 (le_of_lt huuR)
          have hL_hi : L ≤ (uu : ℝ) := by
            rw [hL_s]
            exact mul_le_of_le_one_left (le_of_lt huuR) hs1
          obtain ⟨hL_min, hL_max⟩ := hConvBounds (d0 : ℝ) (d1 : ℝ) t ht0 ht1
          rw [← hL_t] at hL_min hL_max
          rcases hd_sep with hd_lt | hd_gt
          · have hR : ((max d0 d1 : ℤ) : ℝ) < 0 := by exact_mod_cast hd_lt
            simp only [Int.cast_max] at hR
            linarith
          · have hR : (uu : ℝ) < ((min d0 d1 : ℤ) : ℝ) := Int.cast_lt.mpr hd_gt
            simp only [Int.cast_min] at hR
            linarith
      · rw [ite_eq_right hPar] at hDisj
        by_cases hSkew : (z3Dot (z3Sub P1 Q1) (z3Cross (z3Sub P2 P1) (z3Sub Q2 Q1)) != 0) = true
        · have hSkewNe : z3Dot (z3Sub P1 Q1) (z3Cross (z3Sub P2 P1) (z3Sub Q2 Q1)) ≠ 0 :=
            bne_iff_ne.mp hSkew
          have hSkewR : ((z3Dot (z3Sub P1 Q1) (z3Cross (z3Sub P2 P1) (z3Sub Q2 Q1)) : ℤ) : ℝ) = 0 := by
            simp only [z3Dot, z3Cross, z3Sub, Int.cast_add, Int.cast_sub, Int.cast_mul]
            change w0 * (u1 * v2 - u2 * v1) + w1 * (u2 * v0 - u0 * v2) +
              w2 * (u0 * v1 - u1 * v0) = 0
            rw [hw0, hw1, hw2]
            ring
          exact hSkewNe (Int.cast_eq_zero.mp hSkewR)
        · rw [ite_eq_right hSkew] at hDisj
          have hNotCramer := decide_eq_true_eq.mp hDisj
          let uxv := z3Cross (z3Sub P2 P1) (z3Sub Q2 Q1)
          let denom : ℤ := z3Dot uxv uxv
          let ns : ℤ := z3Dot (z3Cross (z3Sub Q2 Q1) (z3Sub P1 Q1)) uxv
          let nt : ℤ := z3Dot (z3Cross (z3Sub P2 P1) (z3Sub P1 Q1)) uxv
          have hDenom_nn : (0 : ℝ) ≤ (denom : ℝ) := by
            dsimp only [denom, z3Dot]
            push_cast
            nlinarith [sq_nonneg (uxv.1 : ℝ), sq_nonneg (uxv.2.1 : ℝ), sq_nonneg (uxv.2.2 : ℝ)]
          have hns_eq : (ns : ℝ) = s * (denom : ℝ) := by
            dsimp only [ns, denom, uxv, z3Dot, z3Cross, z3Sub]
            push_cast
            change (v1 * w2 - v2 * w1) * (u1 * v2 - u2 * v1) +
              (v2 * w0 - v0 * w2) * (u2 * v0 - u0 * v2) +
              (v0 * w1 - v1 * w0) * (u0 * v1 - u1 * v0) =
              s * ((u1 * v2 - u2 * v1) * (u1 * v2 - u2 * v1) +
                (u2 * v0 - u0 * v2) * (u2 * v0 - u0 * v2) +
                (u0 * v1 - u1 * v0) * (u0 * v1 - u1 * v0))
            rw [hw0, hw1, hw2]
            ring
          have hnt_eq : (nt : ℝ) = t * (denom : ℝ) := by
            dsimp only [nt, denom, uxv, z3Dot, z3Cross, z3Sub]
            push_cast
            change (u1 * w2 - u2 * w1) * (u1 * v2 - u2 * v1) +
              (u2 * w0 - u0 * w2) * (u2 * v0 - u0 * v2) +
              (u0 * w1 - u1 * w0) * (u0 * v1 - u1 * v0) =
              t * ((u1 * v2 - u2 * v1) * (u1 * v2 - u2 * v1) +
                (u2 * v0 - u0 * v2) * (u2 * v0 - u0 * v2) +
                (u0 * v1 - u1 * v0) * (u0 * v1 - u1 * v0))
            rw [hw0, hw1, hw2]
            ring
          have hns_0 : (0 : ℤ) ≤ ns := Int.cast_le.mp (by
            rw [Int.cast_zero, hns_eq]
            exact mul_nonneg hs0 hDenom_nn : ((0 : ℤ) : ℝ) ≤ (ns : ℝ))
          have hns_d : ns ≤ denom := Int.cast_le.mp (by
            rw [hns_eq]
            exact mul_le_of_le_one_left hDenom_nn hs1 : (ns : ℝ) ≤ (denom : ℝ))
          have hnt_0 : (0 : ℤ) ≤ nt := Int.cast_le.mp (by
            rw [Int.cast_zero, hnt_eq]
            exact mul_nonneg ht0 hDenom_nn : ((0 : ℤ) : ℝ) ≤ (nt : ℝ))
          have hnt_d : nt ≤ denom := Int.cast_le.mp (by
            rw [hnt_eq]
            exact mul_le_of_le_one_left hDenom_nn ht1 : (nt : ℝ) ≤ (denom : ℝ))
          exact hNotCramer ⟨hns_0, hns_d, hnt_0, hnt_d⟩
  have hDisjList : ∀ (P1 P2 : ℤ × ℤ × ℤ) (T : List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))),
      z3DisjointFromList P1 P2 T = true →
      ∀ (k : ℕ) (hk : k < T.length),
        z3SegsDisjoint P1 P2 (T[k]'hk).1 (T[k]'hk).2 = true := by
    intro P1 P2 T
    induction T with
    | nil =>
      intro _ k hk
      simp at hk
    | cons hd tl ih =>
      rcases hd with ⟨Q1, Q2⟩
      intro hL k hk
      simp only [z3DisjointFromList, Bool.and_eq_true] at hL
      cases k with
      | zero => exact hL.1
      | succ k' =>
        have hk' : k' < tl.length := by simp only [List.length_cons] at hk; omega
        simpa only [List.getElem_cons_succ] using ih hL.2 k' hk'
  have hNonAdjFalse : ∀ (L : List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))),
      z3NonAdjEdgesAux false L = true →
      ∀ (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
        a + 2 ≤ b →
        z3SegsDisjoint (L[a]'ha).1 (L[a]'ha).2 (L[b]'hb).1 (L[b]'hb).2 = true := by
    intro L
    induction L with
    | nil =>
      intro _ a _ ha
      simp at ha
    | cons e0 tl ih =>
      cases tl with
      | nil =>
        intro _ a b _ hb hab
        simp only [List.length_singleton] at hb
        omega
      | cons e1 rest =>
        rcases e0 with ⟨P1, P2⟩
        intro hAux a b ha hb hab
        simp only [z3NonAdjEdgesAux, Bool.and_eq_true] at hAux
        cases a with
        | zero =>
          have hb2 : b - 2 < rest.length := by
            simp only [List.length_cons] at hb
            omega
          have hb_eq : b = (b - 2) + 2 := by omega
          have hb_elem : ((P1, P2) :: e1 :: rest)[b]'hb = rest[b - 2]'hb2 := by
            rw [hGetEq ((P1, P2) :: e1 :: rest) b ((b - 2) + 2) hb (by simp; omega) hb_eq]
            simp only [List.getElem_cons_succ]
          rw [hb_elem]
          exact hDisjList P1 P2 rest hAux.1 (b - 2) hb2
        | succ a' =>
          have ha' : a' < (e1 :: rest).length := by
            simp only [List.length_cons] at ha ⊢
            omega
          have hb' : b - 1 < (e1 :: rest).length := by
            simp only [List.length_cons] at hb ⊢
            omega
          have hb_eq : b = (b - 1) + 1 := by omega
          have hb_elem : ((P1, P2) :: e1 :: rest)[b]'hb = (e1 :: rest)[b - 1]'hb' := by
            rw [hGetEq ((P1, P2) :: e1 :: rest) b ((b - 1) + 1) hb (by simp only [List.length_cons] at hb' ⊢; omega) hb_eq]
            simp only [List.getElem_cons_succ]
          rw [hb_elem]
          simpa only [List.getElem_cons_succ] using ih hAux.2 a' (b - 1) ha' hb' (by omega)
  have hSegToSimp : ∀ (U : List R3), SegmentSimple U → IsSimplePoly U := by
    rintro U ⟨hLen, hNeq, hAdj, hDisj⟩
    set m : ℕ := U.length
    have hm_pos : 0 < m := by omega
    have hm_ne : U.length ≠ 0 := by omega
    have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hUnpack : ∀ (r : ℝ), r ∈ Set.Ico (0 : ℝ) (m : ℝ) →
        ∃ (k : ℕ) (hk : k < m) (α : ℝ),
          0 ≤ α ∧ α < 1 ∧ r = (k : ℝ) + α ∧
          plCurve U r =
            (1 - α) • (U[k]'hk) + α • (U[(k + 1) % m]'(Nat.mod_lt _ hm_pos)) ∧
          plCurve U r ∈ segment ℝ (U[k]'hk) (U[(k + 1) % m]'(Nat.mod_lt _ hm_pos)) ∧
          plCurve U r ≠ U[(k + 1) % m]'(Nat.mod_lt _ hm_pos) := by
      rintro r ⟨hr0, hr_lt⟩
      let kz : ℤ := Int.floor r
      let k : ℕ := kz.toNat
      let α : ℝ := r - (k : ℝ)
      have hkz0 : 0 ≤ kz := Int.floor_nonneg.mpr hr0
      have hk_cast_z : (k : ℤ) = kz := Int.toNat_of_nonneg hkz0
      have hk_cast_r : (k : ℝ) = (kz : ℝ) := by exact_mod_cast hk_cast_z
      have hkz_lt : kz < (m : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hr_lt)
      have hk : k < m := by omega
      have hα0 : 0 ≤ α := by
        dsimp only [α]
        rw [hk_cast_r]
        linarith [Int.floor_le r]
      have hα1 : α < 1 := by
        dsimp only [α]
        rw [hk_cast_r]
        linarith [Int.lt_floor_add_one r]
      have hr_eq : r = (k : ℝ) + α := by
        dsimp only [α]
        ring
      have hFloorDiv : Int.floor (r / (m : ℝ)) = 0 := by
        rw [Int.floor_eq_iff]
        refine ⟨?_, ?_⟩
        · simp only [Int.cast_zero]
          exact div_nonneg hr0 (le_of_lt hmR_pos)
        · simp only [Int.cast_zero, zero_add]
          exact (div_lt_one hmR_pos).mpr hr_lt
      have hCurveEq : plCurve U r =
          (1 - α) • (U[k]'hk) + α • (U[(k + 1) % m]'(Nat.mod_lt _ hm_pos)) := by
        unfold plCurve
        rw [dite_eq_right hm_ne]
        dsimp only
        let s_in : ℝ := r - (U.length : ℝ) * (Int.floor (r / (U.length : ℝ)) : ℝ)
        let k_in : ℕ := (Int.floor s_in).toNat
        let α_in : ℝ := s_in - (k_in : ℝ)
        change (1 - α_in) • (U[k_in % U.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hm_ne))) +
          α_in • (U[(k_in + 1) % U.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hm_ne))) = _
        have hs_in : s_in = r := by
          change r - (m : ℝ) * (Int.floor (r / (m : ℝ)) : ℝ) = r
          rw [hFloorDiv, Int.cast_zero, mul_zero, sub_zero]
        have hk_in : k_in = k := by
          dsimp only [k_in, k, kz]
          rw [hs_in]
        have hα_in : α_in = α := by
          dsimp only [α_in, α]
          rw [hs_in, hk_in]
        have hidx0 : U[k_in % U.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hm_ne)) = U[k]'hk :=
          hGetEq U (k_in % U.length) k _ hk (by
            change k_in % m = k
            rw [hk_in, Nat.mod_eq_of_lt hk])
        have hidx1 : U[(k_in + 1) % U.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hm_ne)) =
            U[(k + 1) % m]'(Nat.mod_lt _ hm_pos) :=
          hGetEq U ((k_in + 1) % U.length) ((k + 1) % m) _ _ (by
            change (k_in + 1) % m = (k + 1) % m
            rw [hk_in])
        rw [hα_in, hidx0, hidx1]
      have hMemSeg : plCurve U r ∈ segment ℝ (U[k]'hk) (U[(k + 1) % m]'(Nat.mod_lt _ hm_pos)) := by
        rw [hCurveEq, segment_eq_image]
        exact ⟨α, ⟨hα0, le_of_lt hα1⟩, rfl⟩
      have hNeRight : plCurve U r ≠ U[(k + 1) % m]'(Nat.mod_lt _ hm_pos) := by
        rw [hCurveEq]
        intro heq
        set A_pt := U[k]'hk
        set B_pt := U[(k + 1) % m]'(Nat.mod_lt _ hm_pos)
        have hsub : (1 - α) • (A_pt - B_pt) = 0 := by
          calc (1 - α) • (A_pt - B_pt)
              = ((1 - α) • A_pt + α • B_pt) - B_pt := by
                  simp only [smul_sub, sub_smul, one_smul]
                  abel
            _ = B_pt - B_pt := by rw [heq]
            _ = 0 := sub_self B_pt
        have h1α_ne : (1 : ℝ) - α ≠ 0 := by linarith
        have hAB_zero : A_pt - B_pt = 0 := (smul_eq_zero.mp hsub).resolve_left h1α_ne
        exact hNeq ⟨k, hk⟩ (sub_eq_zero.mp hAB_zero)
      exact ⟨k, hk, α, hα0, hα1, hr_eq, hCurveEq, hMemSeg, hNeRight⟩
    refine ⟨hLen, ?_⟩
    intro s hs t ht hst
    obtain ⟨ks, hks, αs, hαs0, hαs1, hs_eq, hCs_eq, hCs_seg, hCs_ne⟩ := hUnpack s hs
    obtain ⟨kt, hkt, αt, hαt0, hαt1, ht_eq, hCt_eq, hCt_seg, hCt_ne⟩ := hUnpack t ht
    by_cases hkeq : ks = kt
    · subst hkeq
      set A_pt := U[ks]'hks
      set B_pt := U[(ks + 1) % m]'(Nat.mod_lt _ hm_pos)
      have hdiff : (αs - αt) • (B_pt - A_pt) = 0 := by
        calc (αs - αt) • (B_pt - A_pt)
            = ((1 - αs) • A_pt + αs • B_pt) - ((1 - αt) • A_pt + αt • B_pt) := by
                simp only [smul_sub, sub_smul, one_smul]
                abel
          _ = 0 := sub_eq_zero.mpr (hCs_eq.symm.trans (hst.trans hCt_eq))
      have hBA_ne : B_pt - A_pt ≠ 0 := sub_ne_zero.mpr (Ne.symm (hNeq ⟨ks, hks⟩))
      have hα_eq : αs = αt := sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hBA_ne)
      rw [hs_eq, ht_eq, hα_eq]
    · by_cases hks1 : (ks + 1) % m = kt
      · have hkt1_mod : (kt + 1) % m = (ks + 2) % m := by
          calc (kt + 1) % m = ((ks + 1) % m + 1) % m := by rw [hks1]
            _ = (ks + 1 + 1) % m := Nat.mod_add_mod (ks + 1) m 1
            _ = (ks + 2) % m := rfl
        have hU_kt : U[kt]'hkt = U[(ks + 1) % m]'(Nat.mod_lt _ hm_pos) :=
          hGetEq U kt ((ks + 1) % m) hkt _ hks1.symm
        have hU_kt1 : U[(kt + 1) % m]'(Nat.mod_lt _ hm_pos) =
            U[(ks + 2) % m]'(Nat.mod_lt _ hm_pos) :=
          hGetEq U ((kt + 1) % m) ((ks + 2) % m) _ _ hkt1_mod
        rw [hU_kt, hU_kt1, ← hst] at hCt_seg
        have hInB : plCurve U s ∈ ({U[(ks + 1) % m]'(Nat.mod_lt _ hm_pos)} : Set R3) :=
          hAdj ⟨ks, hks⟩ ⟨hCs_seg, hCt_seg⟩
        exact False.elim (hCs_ne (Set.mem_singleton_iff.mp hInB))
      · by_cases hkt1 : (kt + 1) % m = ks
        · have hks1_mod : (ks + 1) % m = (kt + 2) % m := by
            calc (ks + 1) % m = ((kt + 1) % m + 1) % m := by rw [hkt1]
              _ = (kt + 1 + 1) % m := Nat.mod_add_mod (kt + 1) m 1
              _ = (kt + 2) % m := rfl
          have hU_ks : U[ks]'hks = U[(kt + 1) % m]'(Nat.mod_lt _ hm_pos) :=
            hGetEq U ks ((kt + 1) % m) hks _ hkt1.symm
          have hU_ks1 : U[(ks + 1) % m]'(Nat.mod_lt _ hm_pos) =
              U[(kt + 2) % m]'(Nat.mod_lt _ hm_pos) :=
            hGetEq U ((ks + 1) % m) ((kt + 2) % m) _ _ hks1_mod
          rw [hU_ks, hU_ks1, hst] at hCs_seg
          have hInB : plCurve U t ∈ ({U[(kt + 1) % m]'(Nat.mod_lt _ hm_pos)} : Set R3) :=
            hAdj ⟨kt, hkt⟩ ⟨hCt_seg, hCs_seg⟩
          exact False.elim (hCt_ne (Set.mem_singleton_iff.mp hInB))
        · have hDisjSeg := hDisj ⟨ks, hks⟩ ⟨kt, hkt⟩ hkeq hks1 hkt1
          rw [hst] at hCs_seg
          exact False.elim (Set.disjoint_left.mp hDisjSeg hCs_seg hCt_seg)
  rcases V with _ | ⟨v₀, _ | ⟨v₁, _ | ⟨v₂, rest⟩⟩⟩
  · simp [checkSimpleZ3] at hChk
  · simp [checkSimpleZ3] at hChk
  · simp [checkSimpleZ3] at hChk
  · simp only [checkSimpleZ3, Bool.and_eq_true] at hChk
    rcases hChk with ⟨⟨hAdjBool, hWrapBool⟩, hNonAdjBool⟩
    set V_full : List (ℤ × ℤ × ℤ) := v₀ :: v₁ :: v₂ :: rest
    set n : ℕ := V_full.length
    set V' : List R3 := V_full.map z3ToR3
    have hn3 : 3 ≤ n := by simp [n, V_full]
    have hn_pos : 0 < n := by omega
    have hLenV' : 3 ≤ V'.length := by simp [V']; omega
    have hV'_len : V'.length = n := by simp [V', n]
    apply hSegToSimp V'
    set eds := z3CycleEdges V_full
    have hAuxLen : (z3CycleEdgesAux v₀ V_full).length = n := (hCycleAux v₀ V_full).1
    have hEdsLen : eds.length = n := hAuxLen
    have hEdsGet : ∀ (i : ℕ) (hiE : i < eds.length) (hi : i < n) (hi1 : (i + 1) % n < n),
        eds[i]'hiE = (V_full[i]'hi, V_full[(i + 1) % n]'hi1) := by
      intro i hiE hi hi1
      have hiAux : i < (z3CycleEdgesAux v₀ V_full).length := by omega
      change (z3CycleEdgesAux v₀ V_full)[i]'hiAux = (V_full[i]'hi, V_full[(i + 1) % n]'hi1)
      by_cases hlt : i + 1 < n
      · have hmod : (i + 1) % n = i + 1 := Nat.mod_eq_of_lt hlt
        rw [((hCycleAux v₀ V_full).2 i hiAux hi).1 hlt]
        congr 1
        exact hGetEq V_full (i + 1) ((i + 1) % n) hlt hi1 hmod.symm
      · have heq : i + 1 = n := by omega
        have hmod : (i + 1) % n = 0 := by rw [heq, Nat.mod_self]
        rw [((hCycleAux v₀ V_full).2 i hiAux hi).2 heq]
        congr 1
        calc v₀ = V_full[0]'(by simp [V_full]) := rfl
          _ = V_full[(i + 1) % n]'hi1 := hGetEq V_full 0 ((i + 1) % n) _ hi1 hmod.symm
    have hEdsNe : eds ≠ [] := by
      intro h
      rw [h] at hEdsLen
      simp only [List.length_nil] at hEdsLen
      omega
    have hEdsLast : eds.getLast? = some (V_full[n - 1]'(by omega), v₀) := by
      rw [List.getLast?_eq_some_getLast hEdsNe, List.getLast_eq_getElem hEdsNe]
      congr 1
      have hidx : eds.length - 1 = n - 1 := by omega
      rw [hGetEq eds (eds.length - 1) (n - 1) _ (by omega) hidx]
      have hn1Aux : n - 1 < (z3CycleEdgesAux v₀ V_full).length := by omega
      change (z3CycleEdgesAux v₀ V_full)[n - 1]'hn1Aux = _
      exact ((hCycleAux v₀ V_full).2 (n - 1) hn1Aux (by omega)).2 (by omega)
    obtain ⟨hAdjNe, hAdjTurn⟩ := hAdjList eds hAdjBool
    have hTurnAt : ∀ (i : ℕ) (hi : i < n),
        let A := V_full[i]'hi
        let B := V_full[(i + 1) % n]'(Nat.mod_lt _ hn_pos)
        let C := V_full[(i + 2) % n]'(Nat.mod_lt _ hn_pos)
        A ≠ B ∧ (z3IsCollinear A B C = false ∨ 0 < z3Dot (z3Sub B A) (z3Sub C B)) := by
      intro i hi
      dsimp only
      have hiE : i < eds.length := by omega
      have hi1_mod : (i + 1) % n < n := Nat.mod_lt _ hn_pos
      have hi2_mod : (i + 2) % n < n := Nat.mod_lt _ hn_pos
      have hEi : eds[i]'hiE = (V_full[i]'hi, V_full[(i + 1) % n]'hi1_mod) :=
        hEdsGet i hiE hi hi1_mod
      have hAB : V_full[i]'hi ≠ V_full[(i + 1) % n]'hi1_mod := by
        have hne := hAdjNe i hiE
        rwa [hEi] at hne
      refine ⟨hAB, ?_⟩
      by_cases hi1 : i + 1 < n
      · have hi1E : i + 1 < eds.length := by omega
        have hi11_mod : (i + 1 + 1) % n < n := Nat.mod_lt _ hn_pos
        have hEi1 : eds[i + 1]'hi1E = (V_full[i + 1]'hi1, V_full[(i + 1 + 1) % n]'hi11_mod) :=
          hEdsGet (i + 1) hi1E hi1 hi11_mod
        have hT := hAdjTurn i hiE hi1E
        rw [hEi, hEi1] at hT
        dsimp only at hT
        have hC_eq : V_full[(i + 1 + 1) % n]'hi11_mod = V_full[(i + 2) % n]'hi2_mod :=
          hGetEq V_full _ _ hi11_mod hi2_mod rfl
        rwa [hC_eq] at hT
      · have hi_eq : i = n - 1 := by omega
        have hmod1 : (i + 1) % n = 0 := by
          have : i + 1 = n := by omega
          rw [this, Nat.mod_self]
        have hmod2 : (i + 2) % n = 1 := by
          have : i + 2 = 1 + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hA_eq : V_full[i]'hi = V_full[n - 1]'(by omega) :=
          hGetEq V_full i (n - 1) hi (by omega) hi_eq
        have hB_eq : V_full[(i + 1) % n]'hi1_mod = v₀ := by
          calc V_full[(i + 1) % n]'hi1_mod
              = V_full[0]'(by omega) := hGetEq V_full _ 0 hi1_mod (by omega) hmod1
            _ = v₀ := rfl
        have hC_eq : V_full[(i + 2) % n]'hi2_mod = v₁ := by
          calc V_full[(i + 2) % n]'hi2_mod
              = V_full[1]'(by omega) := hGetEq V_full _ 1 hi2_mod (by omega) hmod2
            _ = v₁ := rfl
        rw [hEdsLast] at hWrapBool
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hWrapBool
        rwa [hA_eq, hB_eq, hC_eq]
    have hCycleNonAdj : ∀ (a b : ℕ) (haE : a < eds.length) (hbE : b < eds.length),
        a < b → (a + 1) % n ≠ b → (b + 1) % n ≠ a →
        z3SegsDisjoint (eds[a]'haE).1 (eds[a]'haE).2 (eds[b]'hbE).1 (eds[b]'hbE).2 = true := by
      rcases heds : eds with _ | ⟨e0, _ | ⟨e1, restE⟩⟩
      · rw [heds] at hEdsLen; simp only [List.length_nil] at hEdsLen; omega
      · rw [heds] at hEdsLen; simp only [List.length_singleton] at hEdsLen; omega
      · rcases e0 with ⟨P01, P02⟩
        rw [heds] at hNonAdjBool
        simp only [z3NonAdjEdgesAux, Bool.and_eq_true] at hNonAdjBool
        rcases hNonAdjBool with ⟨hFirst, hTail⟩
        have hRestLen : restE.length + 2 = n := by
          rw [heds] at hEdsLen
          simp only [List.length_cons] at hEdsLen
          omega
        intro a b haE hbE hab ha1b hb1a
        simp only [List.length_cons] at haE hbE
        have ha_n : a < n := by omega
        have hb_n : b < n := by omega
        have ha1_lt : a + 1 < n := by omega
        have ha1_ne : a + 1 ≠ b := by
          rwa [Nat.mod_eq_of_lt ha1_lt] at ha1b
        have hab2 : a + 2 ≤ b := by omega
        cases a with
        | zero =>
          have hb_ne_last : b ≠ n - 1 := by
            intro hbl
            apply hb1a
            have : b + 1 = n := by omega
            rw [this, Nat.mod_self]
          have hb_dl : b - 2 < restE.dropLast.length := by
            rw [List.length_dropLast]
            omega
          have hb_r : b - 2 < restE.length := by omega
          have hDisj0 := hDisjList P01 P02 restE.dropLast hFirst (b - 2) hb_dl
          rw [List.getElem_dropLast hb_dl] at hDisj0
          have hb_eq : b = (b - 2) + 2 := by omega
          have hb_elem : ((P01, P02) :: e1 :: restE)[b]'hbE = restE[b - 2]'hb_r := by
            rw [hGetEq ((P01, P02) :: e1 :: restE) b ((b - 2) + 2) hbE (by simp; omega) hb_eq]
            simp only [List.getElem_cons_succ]
          rw [hb_elem]
          exact hDisj0
        | succ a' =>
          have ha' : a' < (e1 :: restE).length := by simp only [List.length_cons]; omega
          have hb' : b - 1 < (e1 :: restE).length := by simp only [List.length_cons]; omega
          have hb_eq : b = (b - 1) + 1 := by omega
          have hb_elem : ((P01, P02) :: e1 :: restE)[b]'hbE = (e1 :: restE)[b - 1]'hb' := by
            rw [hGetEq ((P01, P02) :: e1 :: restE) b ((b - 1) + 1) hbE (by simp only [List.length_cons] at hb' ⊢; omega) hb_eq]
            simp only [List.getElem_cons_succ]
          rw [hb_elem]
          simpa only [List.getElem_cons_succ] using hNonAdjFalse (e1 :: restE) hTail a' (b - 1) ha' hb' (by omega)
    refine ⟨hLenV', ?_, ?_, ?_⟩
    · rintro ⟨iv, hiv⟩
      dsimp only
      have hi : iv < n := by rw [← hV'_len]; exact hiv
      have hi1_V' : (iv + 1) % V'.length < V'.length :=
        Nat.mod_lt _ (Nat.zero_lt_of_lt hiv)
      have hi1_n : (iv + 1) % n < n := Nat.mod_lt _ hn_pos
      have h0_eq : V'[iv]'hiv = z3ToR3 (V_full[iv]'hi) := by
        simp [V']
      have h1_eq : V'[(iv + 1) % V'.length]'hi1_V' = z3ToR3 (V_full[(iv + 1) % n]'hi1_n) := by
        simp only [V', List.getElem_map]
        congr 1
        exact hGetEq V_full _ _ _ hi1_n (by simp [n])
      rw [h0_eq, h1_eq]
      intro heq
      exact (hTurnAt iv hi).1 (hz3_inj heq)
    · rintro ⟨iv, hiv⟩
      dsimp only
      have hi : iv < n := by rw [← hV'_len]; exact hiv
      have hi1_V' : (iv + 1) % V'.length < V'.length :=
        Nat.mod_lt _ (Nat.zero_lt_of_lt hiv)
      have hi2_V' : (iv + 2) % V'.length < V'.length :=
        Nat.mod_lt _ (Nat.zero_lt_of_lt hiv)
      have hi1_n : (iv + 1) % n < n := Nat.mod_lt _ hn_pos
      have hi2_n : (iv + 2) % n < n := Nat.mod_lt _ hn_pos
      have h0_eq : V'[iv]'hiv = z3ToR3 (V_full[iv]'hi) := by
        simp [V']
      have h1_eq : V'[(iv + 1) % V'.length]'hi1_V' = z3ToR3 (V_full[(iv + 1) % n]'hi1_n) := by
        simp only [V', List.getElem_map]
        congr 1
        exact hGetEq V_full _ _ _ hi1_n (by simp [n])
      have h2_eq : V'[(iv + 2) % V'.length]'hi2_V' = z3ToR3 (V_full[(iv + 2) % n]'hi2_n) := by
        simp only [V', List.getElem_map]
        congr 1
        exact hGetEq V_full _ _ _ hi2_n (by simp [n])
      rw [h0_eq, h1_eq, h2_eq]
      obtain ⟨hAB, hTurn⟩ := hTurnAt iv hi
      exact hAdjSound _ _ _ hAB hTurn
    · rintro ⟨iv, hiv⟩ ⟨jv, hjv⟩ hij hi1j hj1i
      dsimp only at hij hi1j hj1i ⊢
      have hi : iv < n := by rw [← hV'_len]; exact hiv
      have hj : jv < n := by rw [← hV'_len]; exact hjv
      have hi1_V' : (iv + 1) % V'.length < V'.length :=
        Nat.mod_lt _ (Nat.zero_lt_of_lt hiv)
      have hj1_V' : (jv + 1) % V'.length < V'.length :=
        Nat.mod_lt _ (Nat.zero_lt_of_lt hjv)
      have hi1_n : (iv + 1) % n < n := Nat.mod_lt _ hn_pos
      have hj1_n : (jv + 1) % n < n := Nat.mod_lt _ hn_pos
      have hiE : iv < eds.length := by omega
      have hjE : jv < eds.length := by omega
      have hi_eq : V'[iv]'hiv = z3ToR3 (V_full[iv]'hi) := by simp [V']
      have hj_eq : V'[jv]'hjv = z3ToR3 (V_full[jv]'hj) := by simp [V']
      have hi1_eq : V'[(iv + 1) % V'.length]'hi1_V' = z3ToR3 (V_full[(iv + 1) % n]'hi1_n) := by
        simp only [V', List.getElem_map]
        congr 1
        exact hGetEq V_full _ _ _ hi1_n (by simp [n])
      have hj1_eq : V'[(jv + 1) % V'.length]'hj1_V' = z3ToR3 (V_full[(jv + 1) % n]'hj1_n) := by
        simp only [V', List.getElem_map]
        congr 1
        exact hGetEq V_full _ _ _ hj1_n (by simp [n])
      rw [hi_eq, hi1_eq, hj_eq, hj1_eq]
      rw [hV'_len] at hi1j hj1i
      have hEi : eds[iv]'hiE = (V_full[iv]'hi, V_full[(iv + 1) % n]'hi1_n) :=
        hEdsGet iv hiE hi hi1_n
      have hEj : eds[jv]'hjE = (V_full[jv]'hj, V_full[(jv + 1) % n]'hj1_n) :=
        hEdsGet jv hjE hj hj1_n
      rcases lt_trichotomy iv jv with hlt | heq | hgt
      · have hDisjBool := hCycleNonAdj iv jv hiE hjE hlt hi1j hj1i
        rw [hEi, hEj] at hDisjBool
        exact hSegsDisjSound _ _ _ _ hDisjBool
      · exact False.elim (hij heq)
      · have hDisjBool := hCycleNonAdj jv iv hjE hiE hgt hj1i hi1j
        rw [hEj, hEi] at hDisjBool
        exact (hSegsDisjSound _ _ _ _ hDisjBool).symm


theorem z3_single_step_delta_sound (V V' : List (ℤ × ℤ × ℤ)) (m : Z3DeltaMove)
    (hSimp : IsSimplePoly (V.map z3ToR3))
    (hStep : stepZ3DeltaMove V m = some V') :
    IsSimplePoly (V'.map z3ToR3) ∧
      Relation.EqvGen PLDeltaStep (V.map z3ToR3) (V'.map z3ToR3) :=
by
  have hGetEqR3 : ∀ (L : List R3) (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    rintro L a _ ha _ rfl; rfl
  have hEdgeEqR3 : ∀ (L₁ L₂ : List R3) (a₁ b₁ a₂ b₂ : ℕ)
      (ha₁ : a₁ < L₁.length) (hb₁ : b₁ < L₁.length)
      (ha₂ : a₂ < L₂.length) (hb₂ : b₂ < L₂.length),
      L₁[a₁]'ha₁ = L₂[a₂]'ha₂ → L₁[b₁]'hb₁ = L₂[b₂]'hb₂ →
      segment ℝ (L₁[a₁]'ha₁) (L₁[b₁]'hb₁) = segment ℝ (L₂[a₂]'ha₂) (L₂[b₂]'hb₂) := by
    intro L₁ L₂ a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ h1 h2
    rw [h1, h2]
  have hMod2 : ∀ (m_mod x : ℕ), 0 < m_mod → x < 2 * m_mod →
      x % m_mod = if x < m_mod then x else x - m_mod := by
    intro m_mod x hm hx
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have hsub : x - m_mod < m_mod := by omega
      conv_lhs => rw [show x = (x - m_mod) + m_mod by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
  have hCurveEval : ∀ (U : List R3), 3 ≤ U.length → ∀ (i : ℕ) (hi : i < U.length)
      (α : ℝ), 0 ≤ α → α < 1 →
      plCurve U ((i : ℝ) + α) =
        (1 - α) • U[i]'hi + α • U[(i + 1) % U.length]'(Nat.mod_lt _ (by omega)) := by
    intro U hLen i hi α hα0 hα1
    have hn_ne : U.length ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (U.length : ℝ) := Nat.cast_pos.mpr (by omega)
    have hi_nonneg : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    have hi1_le : (i : ℝ) + 1 ≤ (U.length : ℝ) := by
      exact_mod_cast (show i + 1 ≤ U.length by omega)
    have ht0 : 0 ≤ (i : ℝ) + α := by linarith
    have htn : (i : ℝ) + α < (U.length : ℝ) := by linarith
    have hfloor_div : Int.floor (((i : ℝ) + α) / (U.length : ℝ)) = 0 := by
      rw [Int.floor_eq_iff]
      norm_num
      exact ⟨div_nonneg ht0 (le_of_lt hn_pos), (div_lt_one hn_pos).mpr htn⟩
    let s : ℝ :=
      ((i : ℝ) + α) - (U.length : ℝ) * (Int.floor (((i : ℝ) + α) / (U.length : ℝ)) : ℝ)
    have hs_eq : s = (i : ℝ) + α := by
      dsimp only [s]
      rw [hfloor_div]
      ring
    have hfloor_s : Int.floor s = (i : ℤ) := by
      rw [hs_eq, Int.floor_eq_iff]
      push_cast
      exact ⟨by linarith, by linarith⟩
    have hk_eq : (Int.floor s).toNat = i := by
      rw [hfloor_s, Int.toNat_natCast]
    have hα_eq : s - (((Int.floor s).toNat : ℕ) : ℝ) = α := by
      rw [hk_eq, hs_eq]
      ring
    simp only [plCurve, hn_ne, ↓reduceDIte]
    change (1 - (s - (((Int.floor s).toNat : ℕ) : ℝ))) •
        U[(Int.floor s).toNat % U.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne)) +
      (s - (((Int.floor s).toNat : ℕ) : ℝ)) •
        U[((Int.floor s).toNat + 1) % U.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne)) = _
    rw [hα_eq]
    have hv0 :
        U[(Int.floor s).toNat % U.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne)) = U[i]'hi := by
      apply hGetEqR3
      rw [hk_eq, Nat.mod_eq_of_lt hi]
    have hv1 :
        U[((Int.floor s).toNat + 1) % U.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne)) =
          U[(i + 1) % U.length]'(Nat.mod_lt _ (by omega)) := by
      apply hGetEqR3
      rw [hk_eq]
    rw [hv0, hv1]
  have hCurveNat : ∀ (U : List R3), 3 ≤ U.length → ∀ (i : ℕ) (hi : i < U.length),
      (i : ℝ) ∈ Set.Ico (0 : ℝ) (U.length : ℝ) ∧ plCurve U (i : ℝ) = U[i]'hi := by
    intro U hLen i hi
    refine ⟨⟨Nat.cast_nonneg i, Nat.cast_lt.mpr hi⟩, ?_⟩
    have h0 := hCurveEval U hLen i hi 0 (le_refl 0) zero_lt_one
    simpa using h0
  have hDecomp : ∀ (n : ℕ) (t : ℝ), t ∈ Set.Ico (0 : ℝ) (n : ℝ) →
      ∃ (i : ℕ), i < n ∧ ∃ (α : ℝ), 0 ≤ α ∧ α < 1 ∧ t = (i : ℝ) + α := by
    intro n t ⟨ht0, htn⟩
    let i : ℕ := (Int.floor t).toNat
    have hfl0 : 0 ≤ Int.floor t := Int.floor_nonneg.mpr ht0
    have hi_int : (i : ℤ) = Int.floor t := Int.toNat_of_nonneg hfl0
    have hi_lt_z : Int.floor t < (n : ℤ) := Int.floor_lt.mpr (by exact_mod_cast htn)
    have hi_lt : i < n := by omega
    have hi_real : (i : ℝ) = (Int.floor t : ℝ) := by exact_mod_cast hi_int
    refine ⟨i, hi_lt, t - (i : ℝ), ?_, ?_, by ring⟩
    · rw [hi_real]; linarith [Int.floor_le t]
    · rw [hi_real]; linarith [Int.lt_floor_add_one t]
  have hImgEq : ∀ (U : List R3), 3 ≤ U.length → plPolyImage U = plEdgeUnion U := by
    intro U hLen
    ext p
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨i, hi, α, hα0, hα1, rfl⟩ := hDecomp U.length t ht
      rw [hCurveEval U hLen i hi α hα0 hα1]
      refine Set.mem_iUnion.mpr ⟨⟨i, hi⟩, ?_⟩
      rw [segment_eq_image]
      exact ⟨α, ⟨hα0, le_of_lt hα1⟩, rfl⟩
    · intro hp
      rcases Set.mem_iUnion.mp hp with ⟨idx, hmem⟩
      rw [segment_eq_image] at hmem
      rcases hmem with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      by_cases hlt : θ < 1
      · refine ⟨(idx.val : ℝ) + θ, ⟨?_, ?_⟩, hCurveEval U hLen idx.val idx.isLt θ hθ0 hlt⟩
        · have : (0 : ℝ) ≤ (idx.val : ℝ) := Nat.cast_nonneg _
          linarith
        · have : (idx.val : ℝ) + 1 ≤ (U.length : ℝ) := by
            exact_mod_cast (show idx.val + 1 ≤ U.length by omega)
          linarith
      · have hθ_eq : θ = 1 := by linarith
        subst hθ_eq
        let j : ℕ := (idx.val + 1) % U.length
        have hj : j < U.length := Nat.mod_lt _ (by omega)
        obtain ⟨hj_mem, hj_eq⟩ := hCurveNat U hLen j hj
        refine ⟨(j : ℝ), hj_mem, ?_⟩
        simp [hj_eq, j]
  have hSimpleIff : ∀ (U : List R3), 3 ≤ U.length → (IsSimplePoly U ↔ SegmentSimple U) := by
    intro U hLen
    let n := U.length
    have hn3 : 3 ≤ n := hLen
    constructor
    · intro hSimpU
      have hNatFracEq : ∀ (a b : ℕ) (γ : ℝ), 0 ≤ γ → γ < 1 →
          (a : ℝ) + γ = (b : ℝ) → a = b ∧ γ = 0 := by
        intro a b γ hγ0 hγ1 heq
        have hab1 : (a : ℝ) < ((b + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hba1 : (b : ℝ) < ((a + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hlt1 : a < b + 1 := Nat.cast_lt.mp hab1
        have hlt2 : b < a + 1 := Nat.cast_lt.mp hba1
        have hab : a = b := by omega
        subst hab
        exact ⟨rfl, by linarith⟩
      have hEdgeInter : ∀ (i j : ℕ) (hi : i < n) (hj : j < n), i ≠ j →
          ∀ p,
            p ∈ segment ℝ (U[i]'hi) (U[(i + 1) % n]'(Nat.mod_lt _ (by omega))) →
            p ∈ segment ℝ (U[j]'hj) (U[(j + 1) % n]'(Nat.mod_lt _ (by omega))) →
            ((i + 1) % n = j ∧ p = U[j]'hj) ∨ ((j + 1) % n = i ∧ p = U[i]'hi) := by
        intro i j hi hj hij p hpi hpj
        rw [segment_eq_image] at hpi hpj
        rcases hpi with ⟨α, ⟨hα0, hα1⟩, hp_eq_i⟩
        rcases hpj with ⟨β, ⟨hβ0, hβ1⟩, hp_eq_j⟩
        by_cases hαlt : α < 1
        · have hs_mem : (i : ℝ) + α ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
            refine ⟨by positivity, ?_⟩
            have : (i : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show i + 1 ≤ n by omega)
            linarith
          have hs_val : plCurve U ((i : ℝ) + α) = p := by
            rw [hCurveEval U hLen i hi α hα0 hαlt]
            exact hp_eq_i
          by_cases hβlt : β < 1
          · have ht_mem : (j : ℝ) + β ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
              refine ⟨by positivity, ?_⟩
              have : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show j + 1 ≤ n by omega)
              linarith
            have ht_val : plCurve U ((j : ℝ) + β) = p := by
              rw [hCurveEval U hLen j hj β hβ0 hβlt]
              exact hp_eq_j
            have hst := hSimpU.2 _ hs_mem _ ht_mem (hs_val.trans ht_val.symm)
            have hab1 : (i : ℝ) < ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
            have hba1 : (j : ℝ) < ((i + 1 : ℕ) : ℝ) := by push_cast; linarith
            have : i = j := by
              have := Nat.cast_lt.mp hab1
              have := Nat.cast_lt.mp hba1
              omega
            exact absurd this hij
          · have hβeq : β = 1 := by linarith
            subst hβeq
            let j1 := (j + 1) % n
            have hj1 : j1 < n := Nat.mod_lt _ (by omega)
            obtain ⟨ht_mem, ht_val0⟩ := hCurveNat U hLen j1 hj1
            have hp_v : p = U[j1]'hj1 := by
              rw [← hp_eq_j]
              simp [j1]
            have hst := hSimpU.2 _ hs_mem _ ht_mem (hs_val.trans (hp_v.trans ht_val0.symm))
            obtain ⟨hij1, hα0_eq⟩ := hNatFracEq i j1 α hα0 hαlt hst
            subst hα0_eq
            refine Or.inr ⟨hij1.symm, ?_⟩
            rw [← hp_eq_i]
            simp
        · have hαeq : α = 1 := by linarith
          subst hαeq
          let i1 := (i + 1) % n
          have hi1 : i1 < n := Nat.mod_lt _ (by omega)
          obtain ⟨hs_mem, hs_val0⟩ := hCurveNat U hLen i1 hi1
          have hp_v : p = U[i1]'hi1 := by
            rw [← hp_eq_i]
            simp [i1]
          by_cases hβlt : β < 1
          · have ht_mem : (j : ℝ) + β ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
              refine ⟨by positivity, ?_⟩
              have : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show j + 1 ≤ n by omega)
              linarith
            have ht_val : plCurve U ((j : ℝ) + β) = p := by
              rw [hCurveEval U hLen j hj β hβ0 hβlt]
              exact hp_eq_j
            have hst := hSimpU.2 _ ht_mem _ hs_mem (ht_val.trans (hp_v.trans hs_val0.symm))
            obtain ⟨hji1, hβ0_eq⟩ := hNatFracEq j i1 β hβ0 hβlt hst
            subst hβ0_eq
            refine Or.inl ⟨hji1.symm, ?_⟩
            rw [← hp_eq_j]
            simp
          · have hβeq : β = 1 := by linarith
            subst hβeq
            let j1 := (j + 1) % n
            have hj1 : j1 < n := Nat.mod_lt _ (by omega)
            obtain ⟨ht_mem, ht_val0⟩ := hCurveNat U hLen j1 hj1
            have hp_vj : p = U[j1]'hj1 := by
              rw [← hp_eq_j]
              simp [j1]
            have hst := hSimpU.2 _ hs_mem _ ht_mem ((hs_val0.trans hp_v.symm).trans (hp_vj.trans ht_val0.symm))
            have hij1 : (i + 1) % n = (j + 1) % n := Nat.cast_injective hst
            rw [hMod2 n (i + 1) (by omega) (by omega), hMod2 n (j + 1) (by omega) (by omega)] at hij1
            exfalso
            split_ifs at hij1 <;> omega
      refine ⟨hLen, ?_, ?_, ?_⟩
      · intro idx heq
        let i1 := (idx.val + 1) % n
        have hi1 : i1 < n := Nat.mod_lt _ (by omega)
        obtain ⟨h1_mem, h1_val⟩ := hCurveNat U hLen idx.val idx.isLt
        obtain ⟨h2_mem, h2_val⟩ := hCurveNat U hLen i1 hi1
        have hst := hSimpU.2 _ h1_mem _ h2_mem (h1_val.trans (heq.trans h2_val.symm))
        have hidx_eq : idx.val = (idx.val + 1) % n := Nat.cast_injective hst
        rw [hMod2 n (idx.val + 1) (by omega) (by omega)] at hidx_eq
        split_ifs at hidx_eq <;> omega
      · intro idx p ⟨hp1, hp2⟩
        let j := (idx.val + 1) % n
        have hj : j < n := Nat.mod_lt _ (by omega)
        have hj1_mod : (j + 1) % n = (idx.val + 2) % n := by
          dsimp only [j]
          rw [Nat.mod_add_mod]
        have hp2' : p ∈ segment ℝ (U[j]'hj) (U[(j + 1) % n]'(Nat.mod_lt _ (by omega))) := by
          rwa [hEdgeEqR3 U U j ((j + 1) % n) j ((idx.val + 2) % n) hj _ hj _ rfl
            (hGetEqR3 U _ _ _ _ hj1_mod)]
        have hij : idx.val ≠ j := by
          dsimp only [j]
          rw [hMod2 n (idx.val + 1) (by omega) (by omega)]
          split_ifs <;> omega
        have hj1_ne : (j + 1) % n ≠ idx.val := by
          rw [hj1_mod, hMod2 n (idx.val + 2) (by omega) (by omega)]
          split_ifs <;> omega
        rcases hEdgeInter idx.val j idx.isLt hj hij p hp1 hp2' with ⟨_, hp_eq⟩ | ⟨hbad, _⟩
        · exact hp_eq
        · exact absurd hbad hj1_ne
      · intro idx₁ idx₂ hne h12 h21
        rw [Set.disjoint_left]
        intro p hp1 hp2
        rcases hEdgeInter idx₁.val idx₂.val idx₁.isLt idx₂.isLt hne p hp1 hp2 with
            ⟨hbad, _⟩ | ⟨hbad, _⟩
        · exact h12 hbad
        · exact h21 hbad
    · rintro ⟨_, hVertNe, hAdj, hDisj⟩
      refine ⟨hLen, ?_⟩
      intro s hs t ht hst
      obtain ⟨i, hi, α, hα0, hα1, rfl⟩ := hDecomp n s hs
      obtain ⟨j, hj, β, hβ0, hβ1, rfl⟩ := hDecomp n t ht
      rw [hCurveEval U hLen i hi α hα0 hα1, hCurveEval U hLen j hj β hβ0 hβ1] at hst
      let p : R3 := (1 - α) • U[i]'hi + α • U[(i + 1) % n]'(Nat.mod_lt _ (by omega))
      have hpi : p ∈ segment ℝ (U[i]'hi) (U[(i + 1) % n]'(Nat.mod_lt _ (by omega))) := by
        rw [segment_eq_image]
        exact ⟨α, ⟨hα0, le_of_lt hα1⟩, rfl⟩
      have hpj : p ∈ segment ℝ (U[j]'hj) (U[(j + 1) % n]'(Nat.mod_lt _ (by omega))) := by
        rw [segment_eq_image]
        exact ⟨β, ⟨hβ0, le_of_lt hβ1⟩, hst.symm⟩
      by_cases hij : i = j
      · subst hij
        have hdiff :
            (α - β) • (U[(i + 1) % n]'(Nat.mod_lt _ (by omega)) - U[i]'hi) = 0 := by
          have hlin :
              (α - β) • (U[(i + 1) % n]'(Nat.mod_lt _ (by omega)) - U[i]'hi) =
                ((1 - α) • U[i]'hi + α • U[(i + 1) % n]'(Nat.mod_lt _ (by omega))) -
                ((1 - β) • U[i]'hi + β • U[(i + 1) % n]'(Nat.mod_lt _ (by omega))) := by
            module
          rw [hlin, hst, sub_self]
        have hv_ne : U[(i + 1) % n]'(Nat.mod_lt _ (by omega)) - U[i]'hi ≠ 0 :=
          sub_ne_zero.mpr (hVertNe ⟨i, hi⟩).symm
        rcases smul_eq_zero.mp hdiff with hαβ | hbad
        · have : α = β := sub_eq_zero.mp hαβ
          rw [this]
        · exact absurd hbad hv_ne
      · by_cases hi1j : (i + 1) % n = j
        · have hj1_mod : (j + 1) % n = (i + 2) % n := by
            rw [← hi1j, Nat.mod_add_mod]
          have hpj' :
              p ∈ segment ℝ (U[(i + 1) % n]'(Nat.mod_lt _ (by omega)))
                (U[(i + 2) % n]'(Nat.mod_lt _ (by omega))) := by
            rwa [hEdgeEqR3 U U ((i + 1) % n) ((i + 2) % n) j ((j + 1) % n) _ _ hj _
              (hGetEqR3 U _ _ _ _ hi1j) (hGetEqR3 U _ _ _ _ hj1_mod.symm)]
          have hp_eq : p = U[(i + 1) % n]'(Nat.mod_lt _ (by omega)) :=
            hAdj ⟨i, hi⟩ ⟨hpi, hpj'⟩
          have hdiff :
              (1 - α) • (U[i]'hi - U[(i + 1) % n]'(Nat.mod_lt _ (by omega))) = 0 := by
            have hlin :
                (1 - α) • (U[i]'hi - U[(i + 1) % n]'(Nat.mod_lt _ (by omega))) =
                  p - U[(i + 1) % n]'(Nat.mod_lt _ (by omega)) := by
              dsimp only [p]
              module
            rw [hlin, hp_eq, sub_self]
          rcases smul_eq_zero.mp hdiff with h1α | hbad
          · exfalso; linarith
          · exact absurd (sub_eq_zero.mp hbad) (hVertNe ⟨i, hi⟩)
        · by_cases hj1i : (j + 1) % n = i
          · have hi1_mod : (i + 1) % n = (j + 2) % n := by
              rw [← hj1i, Nat.mod_add_mod]
            have hpi' :
                p ∈ segment ℝ (U[(j + 1) % n]'(Nat.mod_lt _ (by omega)))
                  (U[(j + 2) % n]'(Nat.mod_lt _ (by omega))) := by
              rwa [hEdgeEqR3 U U ((j + 1) % n) ((j + 2) % n) i ((i + 1) % n) _ _ hi _
                (hGetEqR3 U _ _ _ _ hj1i) (hGetEqR3 U _ _ _ _ hi1_mod.symm)]
            have hp_eq : p = U[(j + 1) % n]'(Nat.mod_lt _ (by omega)) :=
              hAdj ⟨j, hj⟩ ⟨hpj, hpi'⟩
            have hdiff :
                (1 - β) • (U[j]'hj - U[(j + 1) % n]'(Nat.mod_lt _ (by omega))) = 0 := by
              have hlin :
                  (1 - β) • (U[j]'hj - U[(j + 1) % n]'(Nat.mod_lt _ (by omega))) =
                    ((1 - β) • U[j]'hj + β • U[(j + 1) % n]'(Nat.mod_lt _ (by omega))) -
                      U[(j + 1) % n]'(Nat.mod_lt _ (by omega)) := by
                module
              rw [hlin, ← hst,
                show (1 - α) • U[i]'hi + α • U[(i + 1) % n]'(Nat.mod_lt _ (by omega)) = p from rfl,
                hp_eq, sub_self]
            rcases smul_eq_zero.mp hdiff with h1β | hbad
            · exfalso; linarith
            · exact absurd (sub_eq_zero.mp hbad) (hVertNe ⟨j, hj⟩)
          · exfalso
            exact Set.disjoint_left.mp (hDisj ⟨i, hi⟩ ⟨j, hj⟩ hij hi1j hj1i) hpi hpj
  have hCurveUnit : ∀ (U : List R3), 3 ≤ U.length → ∀ (k : ℕ) (hk : k < U.length)
      (t : ℝ), (k : ℝ) ≤ t → t < (k : ℝ) + 1 →
      plCurve U t =
        (1 - (t - (k : ℝ))) • U[k]'hk +
          (t - (k : ℝ)) • U[(k + 1) % U.length]'(Nat.mod_lt _ (by omega)) := by
    intro U hLen k hk t hlo hhi
    have ht_eq : t = (k : ℝ) + (t - (k : ℝ)) := by ring
    conv_lhs => rw [ht_eq]
    exact hCurveEval U hLen k hk (t - (k : ℝ)) (by linarith) (by linarith)
  have hSingleShift : ∀ (v : R3) (vs : List R3), IsSimplePoly (v :: vs) →
      IsSimplePoly (vs ++ [v]) ∧ PLDeltaStep (v :: vs) (vs ++ [v]) := by
    intro v vs hSimpU
    let d : ℕ := vs.length
    have hLen1 : (v :: vs).length = d + 1 := rfl
    have hLen2 : (vs ++ [v]).length = d + 1 := by simp [d]
    have hd3 : 3 ≤ d + 1 := hSimpU.1
    have h3Len1 : 3 ≤ (v :: vs).length := hd3
    have h3Len2 : 3 ≤ (vs ++ [v]).length := by rw [hLen2]; exact hd3
    have hLen1_r : ((v :: vs).length : ℝ) = (d : ℝ) + 1 := by rw [hLen1]; push_cast; ring
    have hLen2_r : ((vs ++ [v]).length : ℝ) = (d : ℝ) + 1 := by rw [hLen2]; push_cast; ring
    have hShiftVert : ∀ (r : ℕ) (hr2 : r < (vs ++ [v]).length),
        (vs ++ [v])[r]'hr2 =
          (v :: vs)[(r + 1) % (v :: vs).length]'(Nat.mod_lt _ (by omega)) := by
      intro r hr2
      by_cases hrd : r < d
      · have hr_vs : r < vs.length := hrd
        rw [List.getElem_append_left hr_vs]
        have hr1_lt : r + 1 < (v :: vs).length := by rw [hLen1]; omega
        rw [hGetEqR3 (v :: vs) _ (r + 1) _ hr1_lt (Nat.mod_eq_of_lt hr1_lt)]
        simp
      · have hr_eq : r = d := by rw [hLen2] at hr2; omega
        have hge : vs.length ≤ r := by change d ≤ r; omega
        rw [List.getElem_append_right hge]
        have hsub0 : r - vs.length = 0 := by change r - d = 0; omega
        have h0_lt1 : 0 < ([v] : List R3).length := by simp
        rw [hGetEqR3 [v] _ 0 _ h0_lt1 hsub0]
        have hmod0 : (r + 1) % (v :: vs).length = 0 := by
          rw [hLen1, hr_eq, Nat.mod_self]
        have h0_lt_cons : 0 < (v :: vs).length := by rw [hLen1]; omega
        rw [hGetEqR3 (v :: vs) _ 0 _ h0_lt_cons hmod0]
        rfl
    let φ : ℝ → ℝ := fun t => if t < (d : ℝ) then t + 1 else t - (d : ℝ)
    let ψ : ℝ → ℝ := fun u => if u < 1 then u + (d : ℝ) else u - 1
    have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hφ_mem : ∀ t ∈ Set.Ico (0 : ℝ) ((v :: vs).length : ℝ),
        φ t ∈ Set.Ico (0 : ℝ) ((v :: vs).length : ℝ) := by
      rintro t ⟨ht0, htn⟩
      rw [hLen1_r] at htn ⊢
      dsimp only [φ]
      split_ifs with h <;> constructor <;> linarith
    have hψφ : ∀ t ∈ Set.Ico (0 : ℝ) ((v :: vs).length : ℝ), ψ (φ t) = t := by
      rintro t ⟨ht0, htn⟩
      rw [hLen1_r] at htn
      by_cases h : t < (d : ℝ)
      · have hφ1 : φ t = t + 1 := by simp only [φ, h, ↓reduceIte]
        have h2 : ¬ (t + 1 < 1) := by linarith
        rw [hφ1]; simp only [ψ, h2, ↓reduceIte]; ring
      · have hφ1 : φ t = t - (d : ℝ) := by simp only [φ, h, ↓reduceIte]
        have h2 : t - (d : ℝ) < 1 := by linarith
        rw [hφ1]; simp only [ψ, h2, ↓reduceIte]; ring
    have hφ_curve : ∀ t ∈ Set.Ico (0 : ℝ) ((v :: vs).length : ℝ),
        plCurve (vs ++ [v]) t = plCurve (v :: vs) (φ t) := by
      rintro t ⟨ht0, htn⟩
      rw [hLen1_r] at htn
      by_cases htd : t < (d : ℝ)
      · have hφ1 : φ t = t + 1 := by simp only [φ, htd, ↓reduceIte]
        rw [hφ1]
        let k : ℕ := (Int.floor t).toNat
        have hfl0 : 0 ≤ Int.floor t := Int.floor_nonneg.mpr ht0
        have hfl_lt : Int.floor t < (d : ℤ) := Int.floor_lt.mpr htd
        have hk_int : (k : ℤ) = Int.floor t := Int.toNat_of_nonneg hfl0
        have hk_d : k < d := by omega
        have hk_real : (k : ℝ) = (Int.floor t : ℝ) := by exact_mod_cast hk_int
        have hlo : (k : ℝ) ≤ t := by rw [hk_real]; exact Int.floor_le t
        have hhi : t < (k : ℝ) + 1 := by rw [hk_real]; exact Int.lt_floor_add_one t
        have hk_len2 : k < (vs ++ [v]).length := by rw [hLen2]; omega
        have hk1_len2 : k + 1 < (vs ++ [v]).length := by rw [hLen2]; omega
        have hk1_len1 : k + 1 < (v :: vs).length := by rw [hLen1]; omega
        have hlo1 : ((k + 1 : ℕ) : ℝ) ≤ t + 1 := by push_cast; linarith
        have hhi1 : t + 1 < ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
        rw [hCurveUnit (vs ++ [v]) h3Len2 k hk_len2 t hlo hhi,
            hCurveUnit (v :: vs) h3Len1 (k + 1) hk1_len1 (t + 1) hlo1 hhi1]
        have hw : (t + 1) - ((k + 1 : ℕ) : ℝ) = t - (k : ℝ) := by push_cast; ring
        rw [hw]
        have hv1 : (vs ++ [v])[k]'hk_len2 = (v :: vs)[k + 1]'hk1_len1 := by
          rw [hShiftVert k hk_len2]
          exact hGetEqR3 (v :: vs) _ (k + 1) _ hk1_len1 (Nat.mod_eq_of_lt hk1_len1)
        have hv2 : (vs ++ [v])[(k + 1) % (vs ++ [v]).length]'(Nat.mod_lt _ (by omega)) =
            (v :: vs)[(k + 1 + 1) % (v :: vs).length]'(Nat.mod_lt _ (by omega)) := by
          rw [hGetEqR3 (vs ++ [v]) _ (k + 1) _ hk1_len2 (Nat.mod_eq_of_lt hk1_len2)]
          exact hShiftVert (k + 1) hk1_len2
        rw [hv1, hv2]
      · have hφ1 : φ t = t - (d : ℝ) := by simp only [φ, htd, ↓reduceIte]
        rw [hφ1]
        have hlo_d : (d : ℝ) ≤ t := by linarith
        have hhi_d : t < (d : ℝ) + 1 := htn
        have hd_len2 : d < (vs ++ [v]).length := by rw [hLen2]; omega
        have h0_len2 : 0 < (vs ++ [v]).length := by rw [hLen2]; omega
        have h0_len1 : 0 < (v :: vs).length := by rw [hLen1]; omega
        have hlo0 : ((0 : ℕ) : ℝ) ≤ t - (d : ℝ) := by norm_num; linarith
        have hhi0 : t - (d : ℝ) < ((0 : ℕ) : ℝ) + 1 := by norm_num; linarith
        rw [hCurveUnit (vs ++ [v]) h3Len2 d hd_len2 t hlo_d hhi_d,
            hCurveUnit (v :: vs) h3Len1 0 h0_len1 (t - (d : ℝ)) hlo0 hhi0]
        have hw : (t - (d : ℝ)) - ((0 : ℕ) : ℝ) = t - (d : ℝ) := by push_cast; ring
        rw [hw]
        have hv1 : (vs ++ [v])[d]'hd_len2 = (v :: vs)[0]'h0_len1 := by
          rw [hShiftVert d hd_len2]
          exact hGetEqR3 (v :: vs) _ 0 _ h0_len1 (by rw [hLen1, Nat.mod_self])
        have hv2 : (vs ++ [v])[(d + 1) % (vs ++ [v]).length]'(Nat.mod_lt _ (by omega)) =
            (v :: vs)[(0 + 1) % (v :: vs).length]'(Nat.mod_lt _ (by omega)) := by
          have hmod2 : (d + 1) % (vs ++ [v]).length = 0 := by rw [hLen2, Nat.mod_self]
          rw [hGetEqR3 (vs ++ [v]) _ 0 _ h0_len2 hmod2]
          exact hShiftVert 0 h0_len2
        rw [hv1, hv2]
    have hSimp2 : IsSimplePoly (vs ++ [v]) := by
      refine ⟨h3Len2, ?_⟩
      intro s hs t ht hEq
      have hs1 : s ∈ Set.Ico (0 : ℝ) ((v :: vs).length : ℝ) := by rwa [hLen1_r, ← hLen2_r]
      have ht1 : t ∈ Set.Ico (0 : ℝ) ((v :: vs).length : ℝ) := by rwa [hLen1_r, ← hLen2_r]
      rw [hφ_curve s hs1, hφ_curve t ht1] at hEq
      have hf_eq : φ s = φ t := hSimpU.2 (φ s) (hφ_mem s hs1) (φ t) (hφ_mem t ht1) hEq
      calc s = ψ (φ s) := (hψφ s hs1).symm
        _ = ψ (φ t) := congrArg ψ hf_eq
        _ = t := hψφ t ht1
    exact ⟨hSimp2, ⟨hSimpU, hSimp2, Or.inl ⟨v, vs, rfl, rfl⟩⟩⟩
  have hCyclicRot : ∀ (U : List R3), IsSimplePoly U → ∀ (k : ℕ), k ≤ U.length →
      IsSimplePoly (U.drop k ++ U.take k) ∧
        Relation.EqvGen PLDeltaStep U (U.drop k ++ U.take k) := by
    intro U hSimpleU k
    induction k with
    | zero =>
      intro _
      have h0 : U.drop 0 ++ U.take 0 = U := by simp
      rw [h0]
      exact ⟨hSimpleU, Relation.EqvGen.refl U⟩
    | succ k ih =>
      intro hk1
      have hk_lt : k < U.length := by omega
      have hk_le : k ≤ U.length := by omega
      obtain ⟨hSimp_k, hEqv_k⟩ := ih hk_le
      let v : R3 := U[k]'hk_lt
      let vs : List R3 := U.drop (k + 1) ++ U.take k
      have h1 : U.drop k ++ U.take k = v :: vs := by
        dsimp only [v, vs]
        rw [List.drop_eq_getElem_cons hk_lt, List.cons_append]
      have h2 : U.drop (k + 1) ++ U.take (k + 1) = vs ++ [v] := by
        dsimp only [v, vs]
        rw [List.take_add_one, List.getElem?_eq_getElem hk_lt]
        simp only [Option.toList, List.append_assoc]
      obtain ⟨hSimp_next, hStep_next⟩ := hSingleShift v vs (h1 ▸ hSimp_k)
      have hSimp_k1 : IsSimplePoly (U.drop (k + 1) ++ U.take (k + 1)) := h2.symm ▸ hSimp_next
      have hStep_k : PLDeltaStep (U.drop k ++ U.take k) (U.drop (k + 1) ++ U.take (k + 1)) := by
        rw [h1, h2]
        exact hStep_next
      exact ⟨hSimp_k1,
        Relation.EqvGen.trans _ _ _ hEqv_k (Relation.EqvGen.rel _ _ hStep_k)⟩
  have hStepRot :
      ∃ (A B C : ℤ × ℤ × ℤ) (R : List (ℤ × ℤ × ℤ)) (r_V k_inv : ℕ),
        1 ≤ R.length ∧
        r_V ≤ V.length ∧
        z3IsCollinear A B C = false ∧
        ((A :: C :: R).Nodup →
          (∀ h0 : 0 < R.length, z3SegMeetsTriOnlyAtP C (R[0]'h0) A B C = true) ∧
          (∀ hL : R.length - 1 < R.length,
            z3SegMeetsTriOnlyAtP A (R[R.length - 1]'hL) A B C = true) ∧
          (∀ (i : ℕ) (hi : i + 1 < R.length),
            z3SegIntersectsTri (R[i]'(Nat.lt_of_succ_lt hi)) (R[i + 1]'hi) A B C = false)) ∧
        ((V.drop r_V ++ V.take r_V = A :: C :: R ∧
            k_inv ≤ (A :: B :: C :: R).length ∧
            V' = (A :: B :: C :: R).drop k_inv ++ (A :: B :: C :: R).take k_inv) ∨
         (V.drop r_V ++ V.take r_V = A :: B :: C :: R ∧
            k_inv ≤ (A :: C :: R).length ∧
            V' = (A :: C :: R).drop k_inv ++ (A :: C :: R).take k_inv)) := by
    have hGetEq : ∀ (L : List (ℤ × ℤ × ℤ)) (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
        a = b → L[a]'ha = L[b]'hb := by
      rintro L a _ ha _ rfl; rfl
    have hGetListEq : ∀ (L₁ L₂ : List (ℤ × ℤ × ℤ)) (hEq : L₁ = L₂) (i : ℕ)
        (h1 : i < L₁.length) (h2 : i < L₂.length), L₁[i]'h1 = L₂[i]'h2 := by
      rintro L₁ _ rfl i _ _; rfl
    have hRotSplit : ∀ (l₁ l₂ : List (ℤ × ℤ × ℤ)),
        (l₁ ++ l₂).drop l₁.length = l₂ ∧ (l₁ ++ l₂).take l₁.length = l₁ := by
      intro l₁ l₂
      induction l₁ with
      | nil => simp
      | cons x xs ih => simp [ih.1, ih.2]
    have hRotInv : ∀ (L W : List (ℤ × ℤ × ℤ)) (r : ℕ),
        r ≤ L.length → L.drop r ++ L.take r = W →
        L.length - r ≤ W.length ∧
          L = W.drop (L.length - r) ++ W.take (L.length - r) := by
      intro L W r hr hW
      subst hW
      have hd : (L.drop r).length = L.length - r := List.length_drop
      have ht : (L.take r).length = r := List.length_take_of_le hr
      refine ⟨?_, ?_⟩
      · simp only [List.length_append, hd, ht]; omega
      · obtain ⟨h1, h2⟩ := hRotSplit (L.drop r) (L.take r)
        rw [← hd, h1, h2, List.take_append_drop]
    have hSplit1 : ∀ (L : List (ℤ × ℤ × ℤ)) (i : ℕ) (hi : i < L.length),
        L = L.take i ++ (L[i]'hi) :: L.drop (i + 1) := by
      intro L
      induction L with
      | nil => intro i hi; simp at hi
      | cons x xs ih =>
        intro i hi
        cases i with
        | zero => simp
        | succ j =>
          have hj : j < xs.length := by simp at hi; omega
          simpa [List.cons_append] using congrArg (x :: ·) (ih j hj)
    have hSplit2 : ∀ (L : List (ℤ × ℤ × ℤ)) (i : ℕ) (hi : i + 1 < L.length),
        L = L.take i ++ [L[i]'(Nat.lt_of_succ_lt hi), L[i + 1]'hi] ++ L.drop (i + 2) := by
      intro L
      induction L with
      | nil => intro i hi; simp at hi
      | cons x xs ih =>
        intro i hi
        cases i with
        | zero =>
          rcases xs with _ | ⟨y, ys⟩
          · simp at hi
          · simp
        | succ j =>
          have hj : j + 1 < xs.length := by simp at hi; omega
          simpa [List.cons_append] using congrArg (x :: ·) (ih j hj)
    have hSplit3 : ∀ (L : List (ℤ × ℤ × ℤ)) (i : ℕ) (hi : i + 2 < L.length),
        L = L.take i ++
          [L[i]'(by omega), L[i + 1]'(by omega), L[i + 2]'hi] ++ L.drop (i + 3) := by
      intro L
      induction L with
      | nil => intro i hi; simp at hi
      | cons x xs ih =>
        intro i hi
        cases i with
        | zero =>
          rcases xs with _ | ⟨y, _ | ⟨z, zs⟩⟩
          · simp at hi
          · simp at hi
          · simp
        | succ j =>
          have hj : j + 2 < xs.length := by simp at hi; omega
          simpa [List.cons_append] using congrArg (x :: ·) (ih j hj)
    have hAuxSpec : ∀ (v₀ : ℤ × ℤ × ℤ) (L : List (ℤ × ℤ × ℤ)),
        (z3CycleEdgesAux v₀ L).length = L.length ∧
        ∀ (i : ℕ) (hi : i < L.length) (hiE : i < (z3CycleEdgesAux v₀ L).length),
          (z3CycleEdgesAux v₀ L)[i]'hiE =
            if h1 : i + 1 < L.length then (L[i]'hi, L[i + 1]'h1) else (L[i]'hi, v₀) := by
      intro v₀ L
      induction L with
      | nil =>
        refine ⟨rfl, ?_⟩
        intro i hi; simp at hi
      | cons x xs ih =>
        rcases xs with _ | ⟨y, ys⟩
        · refine ⟨rfl, ?_⟩
          intro i hi hiE
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          rfl
        · obtain ⟨ihLen, ihGet⟩ := ih
          have hLen : (z3CycleEdgesAux v₀ (x :: y :: ys)).length = (x :: y :: ys).length := by
            simp only [z3CycleEdgesAux, List.length_cons, ihLen]
          refine ⟨hLen, ?_⟩
          intro i hi hiE
          cases i with
          | zero =>
            have h1 : 0 + 1 < (x :: y :: ys).length := by simp
            rw [dif_pos h1]
            rfl
          | succ j =>
            have hj : j < (y :: ys).length := by simp at hi ⊢; omega
            have hjE : j < (z3CycleEdgesAux v₀ (y :: ys)).length := by rw [ihLen]; exact hj
            change (z3CycleEdgesAux v₀ (y :: ys))[j]'hjE = _
            rw [ihGet j hj hjE]
            by_cases h1 : j + 1 < (y :: ys).length
            · have h1' : j + 1 + 1 < (x :: y :: ys).length := by simp at h1 ⊢; omega
              rw [dif_pos h1, dif_pos h1']
              rfl
            · have h1' : ¬ (j + 1 + 1 < (x :: y :: ys).length) := by simp at h1 ⊢; omega
              rw [dif_neg h1, dif_neg h1']
              rfl
    have hCycEdgesSpec : ∀ (L : List (ℤ × ℤ × ℤ)) (hPos : 0 < L.length),
        (z3CycleEdges L).length = L.length ∧
        ∀ (i : ℕ) (hi : i < L.length) (hiE : i < (z3CycleEdges L).length),
          (z3CycleEdges L)[i]'hiE =
            (L[i]'hi, L[(i + 1) % L.length]'(Nat.mod_lt _ hPos)) := by
      intro L hPos
      rcases L with _ | ⟨v₀, vs⟩
      · simp at hPos
      · obtain ⟨hLen, hGet⟩ := hAuxSpec v₀ (v₀ :: vs)
        refine ⟨hLen, ?_⟩
        intro i hi hiE
        change (z3CycleEdgesAux v₀ (v₀ :: vs))[i]'hiE = _
        rw [hGet i hi hiE]
        by_cases h1 : i + 1 < (v₀ :: vs).length
        · rw [dif_pos h1]
          congr 1
          exact hGetEq (v₀ :: vs) (i + 1) ((i + 1) % (v₀ :: vs).length) h1 _
            (Nat.mod_eq_of_lt h1).symm
        · rw [dif_neg h1]
          have heq : i + 1 = (v₀ :: vs).length := by omega
          congr 1
          exact hGetEq (v₀ :: vs) 0 ((i + 1) % (v₀ :: vs).length) hPos _
            (by rw [heq, Nat.mod_self])
    have hAllClearMem : ∀ (A B C : ℤ × ℤ × ℤ) (eds : List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))),
        z3AllEdgesClearOfTri A B C eds = true ↔
          ∀ e ∈ eds, z3EdgeClearOfTri A B C e = true := by
      intro A B C eds
      induction eds with
      | nil => simp [z3AllEdgesClearOfTri]
      | cons e es ih =>
        simp only [z3AllEdgesClearOfTri, Bool.and_eq_true, ih, List.mem_cons, forall_eq_or_imp]
    have hRotGet : ∀ (L : List (ℤ × ℤ × ℤ)) (r j : ℕ)
        (hPos : 0 < L.length) (hr : r ≤ L.length)
        (hj : j < (L.drop r ++ L.take r).length),
        (L.drop r ++ L.take r)[j]'hj =
          L[(r + j) % L.length]'(Nat.mod_lt _ hPos) := by
      intro L r j hPos hr hj
      have hDropLen : (L.drop r).length = L.length - r := List.length_drop
      have hTakeLen : (L.take r).length = r := List.length_take_of_le hr
      have hjL : j < L.length := by
        rw [List.length_append, hDropLen, hTakeLen] at hj; omega
      by_cases hj_lt : j < L.length - r
      · have hj_drop : j < (L.drop r).length := by omega
        rw [List.getElem_append_left hj_drop, List.getElem_drop]
        exact hGetEq L _ _ _ _ (Nat.mod_eq_of_lt (by omega)).symm
      · have hj_ge : (L.drop r).length ≤ j := by omega
        rw [List.getElem_append_right hj_ge, List.getElem_take]
        apply hGetEq
        rw [hDropLen]
        have hsub : j - (L.length - r) < L.length := by omega
        have hsum : r + j = (j - (L.length - r)) + L.length := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
    have hRotClear : ∀ (A B C : ℤ × ℤ × ℤ) (L : List (ℤ × ℤ × ℤ)) (r : ℕ),
        0 < L.length → r ≤ L.length →
        z3AllEdgesClearOfTri A B C (z3CycleEdges L) = true →
        z3AllEdgesClearOfTri A B C (z3CycleEdges (L.drop r ++ L.take r)) = true := by
      intro A B C L r hPos hr hClear
      rw [hAllClearMem] at hClear ⊢
      set L' := L.drop r ++ L.take r
      have hL'_len : L'.length = L.length := by
        simp only [L', List.length_append, List.length_drop, List.length_take_of_le hr]; omega
      have hPos' : 0 < L'.length := by omega
      obtain ⟨hEdsLen', hEdsGet'⟩ := hCycEdgesSpec L' hPos'
      obtain ⟨hEdsLen, hEdsGet⟩ := hCycEdgesSpec L hPos
      intro e he
      rw [List.mem_iff_getElem] at he
      rcases he with ⟨j, hjE, rfl⟩
      have hj : j < L'.length := by omega
      rw [hEdsGet' j hj hjE]
      have hj1 : (j + 1) % L'.length < L'.length := Nat.mod_lt _ hPos'
      rw [hRotGet L r j hPos hr hj, hRotGet L r ((j + 1) % L'.length) hPos hr hj1]
      let k := (r + j) % L.length
      have hk : k < L.length := Nat.mod_lt _ hPos
      have hkE : k < (z3CycleEdges L).length := by omega
      have hModSucc : (r + (j + 1) % L'.length) % L.length = (k + 1) % L.length := by
        rw [hL'_len]
        dsimp only [k]
        calc (r + (j + 1) % L.length) % L.length
            = (r % L.length + (j + 1) % L.length % L.length) % L.length := Nat.add_mod _ _ _
          _ = (r % L.length + (j + 1) % L.length) % L.length := by rw [Nat.mod_mod]
          _ = (r + (j + 1)) % L.length := (Nat.add_mod r (j + 1) L.length).symm
          _ = ((r + j) + 1) % L.length := by ring_nf
          _ = ((r + j) % L.length + 1 % L.length) % L.length := Nat.add_mod (r + j) 1 L.length
          _ = (((r + j) % L.length) % L.length + 1 % L.length) % L.length := by rw [Nat.mod_mod]
          _ = ((r + j) % L.length + 1) % L.length :=
              (Nat.add_mod ((r + j) % L.length) 1 L.length).symm
      have heq_edge : (L[k]'hk, L[(r + (j + 1) % L'.length) % L.length]'(Nat.mod_lt _ hPos)) =
          (z3CycleEdges L)[k]'hkE := by
        rw [hEdsGet k hk hkE]
        congr 1
        exact hGetEq L _ _ _ _ hModSucc
      rw [heq_edge]
      exact hClear _ (List.getElem_mem hkE)
    have hUnpackHead : ∀ (A B C : ℤ × ℤ × ℤ) (R : List (ℤ × ℤ × ℤ)),
        1 ≤ R.length →
        z3AllEdgesClearOfTri A B C (z3CycleEdges (A :: C :: R)) = true →
        (A :: C :: R).Nodup →
        (∀ h0 : 0 < R.length, z3SegMeetsTriOnlyAtP C (R[0]'h0) A B C = true) ∧
        (∀ hL : R.length - 1 < R.length,
          z3SegMeetsTriOnlyAtP A (R[R.length - 1]'hL) A B C = true) ∧
        (∀ (i : ℕ) (hi : i + 1 < R.length),
          z3SegIntersectsTri (R[i]'(Nat.lt_of_succ_lt hi)) (R[i + 1]'hi) A B C = false) := by
      intro A B C R hRLen hClear hNodup
      set L := A :: C :: R
      have hm : L.length = R.length + 2 := by simp [L]
      have hPos : 0 < L.length := by omega
      obtain ⟨hEdsLen, hEdsGet⟩ := hCycEdgesSpec L hPos
      rw [hAllClearMem] at hClear
      have hEdgeAt : ∀ (k : ℕ) (hk : k < L.length),
          z3EdgeClearOfTri A B C (L[k]'hk, L[(k + 1) % L.length]'(Nat.mod_lt _ hPos)) = true := by
        intro k hk
        have hkE : k < (z3CycleEdges L).length := by omega
        have hmem := hClear _ (List.getElem_mem hkE)
        rwa [hEdsGet k hk hkE] at hmem
      have hNodup1 : A ∉ C :: R ∧ (C :: R).Nodup := List.nodup_cons.mp hNodup
      have hNodup2 : C ∉ R ∧ R.Nodup := List.nodup_cons.mp hNodup1.2
      have hAC : A ≠ C := fun h => hNodup1.1 (by simp [h])
      have hNotA : ∀ x ∈ R, x ≠ A := fun x hx h =>
        hNodup1.1 (by subst h; exact List.mem_cons_of_mem C hx)
      have hNotC : ∀ x ∈ R, x ≠ C := fun x hx h => hNodup2.1 (by subst h; exact hx)
      refine ⟨?_, ?_, ?_⟩
      · intro h0
        have hk1 : 1 < L.length := by omega
        have h1 := hEdgeAt 1 hk1
        have hmod2 : (1 + 1) % L.length = 2 := Nat.mod_eq_of_lt (by omega)
        have hL1 : L[1]'hk1 = C := rfl
        have hL2 : L[(1 + 1) % L.length]'(Nat.mod_lt _ hPos) = R[0]'h0 :=
          (hGetEq L ((1 + 1) % L.length) 2 _ (by omega) hmod2).trans rfl
        rw [hL1, hL2] at h1
        have hdA : R[0]'h0 ≠ A := hNotA _ (List.getElem_mem h0)
        have hCA : C ≠ A := hAC.symm
        simpa [z3EdgeClearOfTri, hCA, hdA] using h1
      · intro hL
        have hkm : R.length + 1 < L.length := by omega
        have h1 := hEdgeAt (R.length + 1) hkm
        have hmod0 : (R.length + 1 + 1) % L.length = 0 := by
          rw [show R.length + 1 + 1 = L.length by omega, Nat.mod_self]
        have hLm : L[R.length + 1]'hkm = R[R.length - 1]'hL := by
          change (A :: C :: R)[R.length + 1]'hkm = (A :: C :: R)[(R.length - 1) + 2]'(by simp; omega)
          exact hGetEq (A :: C :: R) (R.length + 1) ((R.length - 1) + 2) hkm (by simp; omega) (by omega)
        have hL0 : L[(R.length + 1 + 1) % L.length]'(Nat.mod_lt _ hPos) = A :=
          (hGetEq L ((R.length + 1 + 1) % L.length) 0 _ hPos hmod0).trans rfl
        rw [hLm, hL0] at h1
        have hlA : R[R.length - 1]'hL ≠ A := hNotA _ (List.getElem_mem hL)
        have hlC : R[R.length - 1]'hL ≠ C := hNotC _ (List.getElem_mem hL)
        simpa [z3EdgeClearOfTri, hlA, hlC] using h1
      · intro i hi
        have hki : i + 2 < L.length := by omega
        have h1 := hEdgeAt (i + 2) hki
        have hmodi : (i + 2 + 1) % L.length = i + 3 := Nat.mod_eq_of_lt (by omega)
        have hLi : L[i + 2]'hki = R[i]'(Nat.lt_of_succ_lt hi) := rfl
        have hLi1 : L[(i + 2 + 1) % L.length]'(Nat.mod_lt _ hPos) = R[i + 1]'hi :=
          (hGetEq L ((i + 2 + 1) % L.length) (i + 3) _ (by omega) hmodi).trans rfl
        rw [hLi, hLi1] at h1
        have huA : R[i]'(Nat.lt_of_succ_lt hi) ≠ A := hNotA _ (List.getElem_mem _)
        have huC : R[i]'(Nat.lt_of_succ_lt hi) ≠ C := hNotC _ (List.getElem_mem _)
        have hvA : R[i + 1]'hi ≠ A := hNotA _ (List.getElem_mem _)
        have hvC : R[i + 1]'hi ≠ C := hNotC _ (List.getElem_mem _)
        simpa [z3EdgeClearOfTri, huA, huC, hvA, hvC] using h1
    cases m with
    | expand idx B =>
      simp only [stepZ3DeltaMove] at hStep
      by_cases hCan : z3CanExpand V idx B = true
      swap; · simp [hCan] at hStep
      rw [if_pos hCan, Option.some.injEq] at hStep
      subst hStep
      rcases V with _ | ⟨v₀, _ | ⟨v₁, _ | ⟨v₂, rest⟩⟩⟩
      · simp [z3CanExpand] at hCan
      · simp [z3CanExpand] at hCan
      · simp [z3CanExpand] at hCan
      · simp only [z3CanExpand] at hCan
        set full := v₀ :: v₁ :: v₂ :: rest
        have hn3 : 3 ≤ full.length := by simp [full]
        have hPos : 0 < full.length := by omega
        obtain ⟨hEdsLen, hEdsGet⟩ := hCycEdgesSpec full hPos
        cases hIdx : (z3CycleEdges full)[idx]? with
        | none => rw [hIdx] at hCan; simp at hCan
        | some AC =>
          rw [hIdx] at hCan
          rcases AC with ⟨A, C⟩
          dsimp only at hCan
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCan
          obtain ⟨hNonCol, hClear⟩ := hCan
          have hidx_eds : idx < (z3CycleEdges full).length := by
            by_contra hge
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hIdx
            simp at hIdx
          have hidx : idx < full.length := by omega
          have hAC_eq : (A, C) = (full[idx]'hidx, full[(idx + 1) % full.length]'(Nat.mod_lt _ hPos)) := by
            rw [List.getElem?_eq_getElem hidx_eds, Option.some.injEq] at hIdx
            exact hIdx.symm.trans (hEdsGet idx hidx hidx_eds)
          injection hAC_eq with hA_eq hC_eq
          set V' := full.take (idx + 1) ++ [B] ++ full.drop (idx + 1)
          by_cases hlt1 : idx + 1 < full.length
          · have hmod1 : (idx + 1) % full.length = idx + 1 := Nat.mod_eq_of_lt hlt1
            have hC_eq' : C = full[idx + 1]'hlt1 := hC_eq.trans (hGetEq full _ _ _ hlt1 hmod1)
            let L₁ := full.take idx
            let L₂ := full.drop (idx + 2)
            let R := L₂ ++ L₁
            have hL₁_len : L₁.length = idx := List.length_take_of_le (by omega)
            have hRLen : 1 ≤ R.length := by
              simp only [R, L₁, L₂, List.length_append, List.length_drop,
                List.length_take_of_le (show idx ≤ full.length by omega)]
              omega
            have hFull_eq : full = L₁ ++ (A :: C :: L₂) := by
              have hsp := hSplit2 full idx hlt1
              rw [← hA_eq, ← hC_eq'] at hsp
              simpa [L₁, L₂, List.append_assoc] using hsp
            have hFull_eq2 : full = (L₁ ++ [A]) ++ (C :: L₂) := by
              simpa [List.append_assoc] using hFull_eq
            have hL₁A_len : (L₁ ++ [A]).length = idx + 1 := by simp [hL₁_len]
            have hTakeDrop1 : full.drop (idx + 1) = C :: L₂ ∧ full.take (idx + 1) = L₁ ++ [A] := by
              have h := hRotSplit (L₁ ++ [A]) (C :: L₂)
              rw [hL₁A_len, ← hFull_eq2] at h
              exact h
            have hV'_eq : V' = L₁ ++ (A :: B :: C :: L₂) := by
              dsimp only [V']
              rw [hTakeDrop1.2, hTakeDrop1.1]
              simp [List.append_assoc]
            have hRotV : full.drop idx ++ full.take idx = A :: C :: R := by
              obtain ⟨h1, h2⟩ := hRotSplit L₁ (A :: C :: L₂)
              rw [hL₁_len, ← hFull_eq] at h1 h2
              rw [h1, h2]
              simp [R]
            have hRotV' : V'.drop idx ++ V'.take idx = A :: B :: C :: R := by
              obtain ⟨h1, h2⟩ := hRotSplit L₁ (A :: B :: C :: L₂)
              rw [hL₁_len, ← hV'_eq] at h1 h2
              rw [h1, h2]
              simp [R]
            have idx_le_V' : idx ≤ V'.length := by
              rw [hV'_eq]; simp [hL₁_len]
            obtain ⟨hk_inv, hV'_inv⟩ := hRotInv V' (A :: B :: C :: R) idx idx_le_V' hRotV'
            have hClearHead : z3AllEdgesClearOfTri A B C (z3CycleEdges (A :: C :: R)) = true := by
              rw [← hRotV]
              exact hRotClear A B C full idx hPos (by omega) hClear
            exact ⟨A, B, C, R, idx, V'.length - idx, hRLen, by omega, hNonCol,
              hUnpackHead A B C R hRLen hClearHead, Or.inl ⟨hRotV, hk_inv, hV'_inv⟩⟩
          · have hidx_eq : idx = full.length - 1 := by omega
            have hmod0 : (idx + 1) % full.length = 0 := by
              rw [show idx + 1 = full.length by omega, Nat.mod_self]
            have hC_eq' : C = full[0]'hPos := hC_eq.trans (hGetEq full _ _ _ hPos hmod0)
            have hsp1 := hSplit1 full idx hidx
            rw [← hA_eq, show idx + 1 = full.length by omega, List.drop_length] at hsp1
            let M := full.take idx
            have hM_len : M.length = full.length - 1 := by
              dsimp only [M]
              rw [List.length_take_of_le (by omega), hidx_eq]
            obtain ⟨c₀, R, hM_eq⟩ : ∃ c₀ R, M = c₀ :: R := by
              rcases hM : M with _ | ⟨c₀, R⟩
              · exfalso; rw [hM] at hM_len; simp at hM_len; omega
              · exact ⟨c₀, R, rfl⟩
            have hRLen : 1 ≤ R.length := by
              have := congrArg List.length hM_eq
              simp at this; omega
            have hFull_eq : full = (c₀ :: R) ++ [A] := by
              simpa [M, hM_eq] using hsp1
            have hc₀ : c₀ = C := by
              rw [hC_eq']
              change c₀ = v₀
              exact ((List.cons.inj hFull_eq).1).symm
            rw [hc₀] at hM_eq hFull_eq
            have hCR_len : (C :: R).length = idx := by
              rw [← hM_eq, hM_len, hidx_eq]
            have hV'_eq : V' = (C :: R) ++ [A, B] := by
              dsimp only [V']
              rw [show idx + 1 = full.length by omega, List.take_length, List.drop_length,
                List.append_nil, hFull_eq, List.append_assoc]
              rfl
            have hRotV : full.drop idx ++ full.take idx = A :: C :: R := by
              obtain ⟨h1, h2⟩ := hRotSplit (C :: R) [A]
              rw [hCR_len, ← hFull_eq] at h1 h2
              rw [h1, h2]; rfl
            have hRotV' : V'.drop idx ++ V'.take idx = A :: B :: C :: R := by
              obtain ⟨h1, h2⟩ := hRotSplit (C :: R) [A, B]
              rw [hCR_len, ← hV'_eq] at h1 h2
              rw [h1, h2]; rfl
            have idx_le_V' : idx ≤ V'.length := by rw [hV'_eq]; simp [← hCR_len]
            obtain ⟨hk_inv, hV'_inv⟩ := hRotInv V' (A :: B :: C :: R) idx idx_le_V' hRotV'
            have hClearHead : z3AllEdgesClearOfTri A B C (z3CycleEdges (A :: C :: R)) = true := by
              rw [← hRotV]
              exact hRotClear A B C full idx hPos (by omega) hClear
            exact ⟨A, B, C, R, idx, V'.length - idx, hRLen, by omega, hNonCol,
              hUnpackHead A B C R hRLen hClearHead, Or.inl ⟨hRotV, hk_inv, hV'_inv⟩⟩
    | contract idx =>
      simp only [stepZ3DeltaMove] at hStep
      by_cases hCan : z3CanContract V idx = true
      swap; · simp [hCan] at hStep
      rw [if_pos hCan, Option.some.injEq] at hStep
      subst hStep
      rcases V with _ | ⟨v₀, _ | ⟨v₁, _ | ⟨v₂, _ | ⟨v₃, rest⟩⟩⟩⟩
      · simp [z3CanContract] at hCan
      · simp [z3CanContract] at hCan
      · simp [z3CanContract] at hCan
      · simp [z3CanContract] at hCan
      · simp only [z3CanContract] at hCan
        set full := v₀ :: v₁ :: v₂ :: v₃ :: rest
        have hn4 : 4 ≤ full.length := by simp [full]
        cases hB : full[idx]? with
        | none => rw [hB] at hCan; simp at hCan
        | some B =>
          rw [hB] at hCan
          dsimp only at hCan
          have hidx : idx < full.length := by
            by_contra hge
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hB
            simp at hB
          have hB_eq : B = full[idx]'hidx := by
            rw [List.getElem?_eq_getElem hidx, Option.some.injEq] at hB
            exact hB.symm
          set V' := full.take idx ++ full.drop (idx + 1)
          have hV'_len : V'.length = full.length - 1 := by
            simp only [V', List.length_append,
              List.length_take_of_le (show idx ≤ full.length by omega), List.length_drop]
            omega
          have hPos' : 0 < V'.length := by omega
          obtain ⟨hEdsLen', hEdsGet'⟩ := hCycEdgesSpec V' hPos'
          set iPrev := if idx == 0 then V'.length - 1 else idx - 1
          cases hAC_opt : (z3CycleEdges V')[iPrev]? with
          | none => rw [hAC_opt] at hCan; simp at hCan
          | some AC =>
            rw [hAC_opt] at hCan
            rcases AC with ⟨A, C⟩
            dsimp only at hCan
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCan
            obtain ⟨hNonCol, hClear⟩ := hCan
            have hiPrev_eds : iPrev < (z3CycleEdges V').length := by
              by_contra hge
              rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hAC_opt
              simp at hAC_opt
            have hiPrev : iPrev < V'.length := by omega
            have hAC_eq : (A, C) = (V'[iPrev]'hiPrev, V'[(iPrev + 1) % V'.length]'(Nat.mod_lt _ hPos')) := by
              rw [List.getElem?_eq_getElem hiPrev_eds, Option.some.injEq] at hAC_opt
              exact hAC_opt.symm.trans (hEdsGet' iPrev hiPrev hiPrev_eds)
            injection hAC_eq with hA_eq hC_eq
            by_cases hidx0 : idx = 0
            · subst hidx0
              have hiPrev_eq : iPrev = full.length - 2 := by
                simp only [iPrev, beq_self_eq_true, ↓reduceIte, hV'_len]
                omega
              have hsp1 := hSplit1 full (full.length - 1) (by omega)
              rw [show full.length - 1 + 1 = full.length by omega, List.drop_length] at hsp1
              let M := full.take (full.length - 1)
              have hM_len : M.length = full.length - 1 :=
                List.length_take_of_le (by omega)
              obtain ⟨b₀, c₀, R, hM_eq⟩ : ∃ b₀ c₀ R, M = b₀ :: c₀ :: R := by
                rcases hM : M with _ | ⟨b₀, _ | ⟨c₀, R⟩⟩
                · exfalso; rw [hM] at hM_len; simp at hM_len; omega
                · exfalso; rw [hM] at hM_len; simp at hM_len; omega
                · exact ⟨b₀, c₀, R, rfl⟩
              have hRLen : 1 ≤ R.length := by
                have := congrArg List.length hM_eq; simp at this; omega
              let a₀ := full[full.length - 1]'(by omega)
              have hFull_eq : full = (b₀ :: c₀ :: R) ++ [a₀] := by
                simpa [M, hM_eq, a₀] using hsp1
              have hb₀ : b₀ = B := by
                rw [hB_eq]
                change b₀ = v₀
                exact ((List.cons.inj hFull_eq).1).symm
              have hV'_eq : V' = (c₀ :: R) ++ [a₀] := by
                dsimp only [V']
                simp only [List.take_zero, List.nil_append]
                conv_lhs => rw [hFull_eq]
                rfl
              have hCR_len : (c₀ :: R).length = iPrev := by
                have := congrArg List.length hM_eq
                simp only [List.length_cons] at this ⊢
                omega
              have ha₀ : a₀ = A := by
                rw [hA_eq]
                have hget : V'[iPrev]'hiPrev = a₀ := by
                  rw [hGetListEq V' ((c₀ :: R) ++ [a₀]) hV'_eq iPrev hiPrev (hV'_eq ▸ hiPrev),
                    List.getElem_append_right (by rw [hCR_len])]
                  simp [hCR_len]
                exact hget.symm
              have hc₀ : c₀ = C := by
                rw [hC_eq]
                have hmod0 : (iPrev + 1) % V'.length = 0 := by
                  rw [show iPrev + 1 = V'.length by omega, Nat.mod_self]
                calc c₀ = ((c₀ :: R) ++ [a₀])[0]'(by simp) := rfl
                  _ = V'[0]'hPos' :=
                      (hGetListEq V' ((c₀ :: R) ++ [a₀]) hV'_eq 0 hPos' (by simp)).symm
                  _ = V'[(iPrev + 1) % V'.length]'(Nat.mod_lt _ hPos') :=
                      hGetEq V' _ _ hPos' _ hmod0.symm
              rw [hb₀, hc₀, ha₀] at hFull_eq
              rw [hc₀, ha₀] at hV'_eq
              rw [hc₀] at hCR_len
              have hBCR_len : (B :: C :: R).length = full.length - 1 := by
                simp only [List.length_cons] at hCR_len ⊢; omega
              have hRotV : full.drop (full.length - 1) ++ full.take (full.length - 1) =
                  A :: B :: C :: R := by
                obtain ⟨h1, h2⟩ := hRotSplit (B :: C :: R) [A]
                rw [hBCR_len, ← hFull_eq] at h1 h2
                rw [h1, h2]; rfl
              have hRotV' : V'.drop iPrev ++ V'.take iPrev = A :: C :: R := by
                obtain ⟨h1, h2⟩ := hRotSplit (C :: R) [A]
                rw [hCR_len, ← hV'_eq] at h1 h2
                rw [h1, h2]; rfl
              obtain ⟨hk_inv, hV'_inv⟩ := hRotInv V' (A :: C :: R) iPrev (by omega) hRotV'
              have hClearHead : z3AllEdgesClearOfTri A B C (z3CycleEdges (A :: C :: R)) = true := by
                rw [← hRotV']
                exact hRotClear A B C V' iPrev hPos' (by omega) hClear
              exact ⟨A, B, C, R, full.length - 1, V'.length - iPrev, hRLen, by omega, hNonCol,
                hUnpackHead A B C R hRLen hClearHead,
                Or.inr ⟨hRotV, hk_inv, hV'_inv⟩⟩
            · have hiPrev_eq : iPrev = idx - 1 := by simp [iPrev, hidx0]
              by_cases hlt1 : idx + 1 < full.length
              · let r := idx - 1
                have hiPrev_r : iPrev = r := hiPrev_eq
                have hr2 : r + 2 < full.length := by dsimp [r]; omega
                have hsp3 := hSplit3 full r hr2
                let L₁ := full.take r
                let L₂ := full.drop (r + 3)
                let a₀ := full[r]'(by omega)
                let c₀ := full[r + 2]'hr2
                have hL₁_len : L₁.length = r := List.length_take_of_le (by omega)
                have hb_mid : full[r + 1]'(by omega) = B := by
                  rw [hB_eq]; apply hGetEq; omega
                have hFull_eq : full = L₁ ++ (a₀ :: B :: c₀ :: L₂) := by
                  rw [hb_mid] at hsp3
                  simpa [L₁, L₂, a₀, c₀, List.append_assoc] using hsp3
                have hTakeIdx : full.take idx = L₁ ++ [a₀] := by
                  have hEq : full = (L₁ ++ [a₀]) ++ (B :: c₀ :: L₂) := by
                    simpa [List.append_assoc] using hFull_eq
                  have hlen : (L₁ ++ [a₀]).length = idx := by simp [hL₁_len]; omega
                  have h := (hRotSplit (L₁ ++ [a₀]) (B :: c₀ :: L₂)).2
                  rwa [hlen, ← hEq] at h
                have hDropIdx1 : full.drop (idx + 1) = c₀ :: L₂ := by
                  have hEq : full = (L₁ ++ [a₀, B]) ++ (c₀ :: L₂) := by
                    simpa [List.append_assoc] using hFull_eq
                  have hlen : (L₁ ++ [a₀, B]).length = idx + 1 := by simp [hL₁_len]; omega
                  have h := (hRotSplit (L₁ ++ [a₀, B]) (c₀ :: L₂)).1
                  rwa [hlen, ← hEq] at h
                have hV'_eq : V' = L₁ ++ (a₀ :: c₀ :: L₂) := by
                  dsimp only [V']
                  rw [hTakeIdx, hDropIdx1]
                  simp [List.append_assoc]
                have ha₀ : a₀ = A := by
                  rw [hA_eq]
                  have hget : V'[iPrev]'hiPrev = a₀ := by
                    rw [hGetListEq V' (L₁ ++ (a₀ :: c₀ :: L₂)) hV'_eq iPrev hiPrev (hV'_eq ▸ hiPrev),
                      List.getElem_append_right (by rw [hL₁_len, hiPrev_r])]
                    simp [hL₁_len, hiPrev_r]
                  exact hget.symm
                have hc₀ : c₀ = C := by
                  rw [hC_eq]
                  have hr1 : r + 1 < V'.length := by rw [hV'_len]; dsimp [r]; omega
                  have hmod : (iPrev + 1) % V'.length = r + 1 := by
                    rw [hiPrev_r]
                    exact Nat.mod_eq_of_lt hr1
                  have hget : V'[r + 1]'hr1 = c₀ := by
                    rw [hGetListEq V' (L₁ ++ (a₀ :: c₀ :: L₂)) hV'_eq (r + 1) hr1
                        (hV'_eq ▸ hr1),
                      List.getElem_append_right (by rw [hL₁_len]; omega)]
                    simp [hL₁_len]
                  exact hget.symm.trans (hGetEq V' _ _ hr1 _ hmod.symm)
                rw [ha₀, hc₀] at hFull_eq hV'_eq
                let R := L₂ ++ L₁
                have hRLen : 1 ≤ R.length := by
                  simp only [R, L₁, L₂, List.length_append, List.length_drop, hL₁_len]
                  dsimp [r]; omega
                have hRotV : full.drop r ++ full.take r = A :: B :: C :: R := by
                  obtain ⟨h1, h2⟩ := hRotSplit L₁ (A :: B :: C :: L₂)
                  rw [hL₁_len, ← hFull_eq] at h1 h2
                  rw [h1, h2]; simp [R]
                have hRotV' : V'.drop iPrev ++ V'.take iPrev = A :: C :: R := by
                  obtain ⟨h1, h2⟩ := hRotSplit L₁ (A :: C :: L₂)
                  rw [hL₁_len, ← hiPrev_r, ← hV'_eq] at h1 h2
                  rw [h1, h2]; simp [R]
                obtain ⟨hk_inv, hV'_inv⟩ := hRotInv V' (A :: C :: R) iPrev (by omega) hRotV'
                have hClearHead : z3AllEdgesClearOfTri A B C (z3CycleEdges (A :: C :: R)) = true := by
                  rw [← hRotV']
                  exact hRotClear A B C V' iPrev hPos' (by omega) hClear
                exact ⟨A, B, C, R, r, V'.length - iPrev, hRLen, by dsimp [r]; omega, hNonCol,
                  hUnpackHead A B C R hRLen hClearHead,
                  Or.inr ⟨hRotV, hk_inv, hV'_inv⟩⟩
              · have hidx_eq : idx = full.length - 1 := by omega
                let r := full.length - 2
                have hr_eq : iPrev = r := by rw [hiPrev_eq, hidx_eq]; omega
                have hsp2 := hSplit2 full r (by dsimp [r]; omega)
                rw [show r + 2 = full.length by dsimp [r]; omega, List.drop_length, List.append_nil] at hsp2
                let M := full.take r
                have hM_len : M.length = r := List.length_take_of_le (by dsimp [r]; omega)
                obtain ⟨c₀, R, hM_eq⟩ : ∃ c₀ R, M = c₀ :: R := by
                  rcases hM : M with _ | ⟨c₀, R⟩
                  · exfalso; rw [hM] at hM_len; simp [r] at hM_len; omega
                  · exact ⟨c₀, R, rfl⟩
                have hRLen : 1 ≤ R.length := by
                  have := congrArg List.length hM_eq; simp [r] at this; omega
                let a₀ := full[r]'(by dsimp [r]; omega)
                have hb_end : full[r + 1]'(by dsimp [r]; omega) = B := by
                  rw [hB_eq]; apply hGetEq; dsimp [r]; omega
                have hFull_eq : full = (c₀ :: R) ++ [a₀, B] := by
                  rw [hb_end] at hsp2
                  simpa [M, hM_eq, a₀, List.append_assoc] using hsp2
                have hCR_len : (c₀ :: R).length = r := by rw [← hM_eq, hM_len]
                have hV'_eq : V' = (c₀ :: R) ++ [a₀] := by
                  dsimp only [V']
                  rw [show idx + 1 = full.length by omega, List.drop_length, List.append_nil]
                  have hEq : full = ((c₀ :: R) ++ [a₀]) ++ [B] := by
                    simpa [List.append_assoc] using hFull_eq
                  have hlen : ((c₀ :: R) ++ [a₀]).length = idx := by
                    rw [List.length_append, hCR_len, List.length_singleton]
                    dsimp [r]; omega
                  have h := (hRotSplit ((c₀ :: R) ++ [a₀]) [B]).2
                  rwa [hlen, ← hEq] at h
                have ha₀ : a₀ = A := by
                  rw [hA_eq]
                  have hget : V'[iPrev]'hiPrev = a₀ := by
                    rw [hGetListEq V' ((c₀ :: R) ++ [a₀]) hV'_eq iPrev hiPrev (hV'_eq ▸ hiPrev),
                      List.getElem_append_right (by rw [hCR_len, hr_eq])]
                    simp [hCR_len, hr_eq]
                  exact hget.symm
                have hc₀ : c₀ = C := by
                  rw [hC_eq]
                  have hmod0 : (iPrev + 1) % V'.length = 0 := by
                    rw [show iPrev + 1 = V'.length by rw [hr_eq, hV'_len]; dsimp [r]; omega,
                      Nat.mod_self]
                  calc c₀ = ((c₀ :: R) ++ [a₀])[0]'(by simp) := rfl
                    _ = V'[0]'hPos' :=
                        (hGetListEq V' ((c₀ :: R) ++ [a₀]) hV'_eq 0 hPos' (by simp)).symm
                    _ = V'[(iPrev + 1) % V'.length]'(Nat.mod_lt _ hPos') :=
                        hGetEq V' _ _ hPos' _ hmod0.symm
                rw [hc₀, ha₀] at hFull_eq hV'_eq
                rw [hc₀] at hCR_len
                have hRotV : full.drop r ++ full.take r = A :: B :: C :: R := by
                  obtain ⟨h1, h2⟩ := hRotSplit (C :: R) [A, B]
                  rw [hCR_len, ← hFull_eq] at h1 h2
                  rw [h1, h2]; rfl
                have hRotV' : V'.drop iPrev ++ V'.take iPrev = A :: C :: R := by
                  obtain ⟨h1, h2⟩ := hRotSplit (C :: R) [A]
                  rw [hCR_len, ← hr_eq, ← hV'_eq] at h1 h2
                  rw [h1, h2]; rfl
                obtain ⟨hk_inv, hV'_inv⟩ := hRotInv V' (A :: C :: R) iPrev (by omega) hRotV'
                have hClearHead : z3AllEdgesClearOfTri A B C (z3CycleEdges (A :: C :: R)) = true := by
                  rw [← hRotV']
                  exact hRotClear A B C V' iPrev hPos' (by omega) hClear
                exact ⟨A, B, C, R, r, V'.length - iPrev, hRLen, by dsimp [r]; omega, hNonCol,
                  hUnpackHead A B C R hRLen hClearHead,
                  Or.inr ⟨hRotV, hk_inv, hV'_inv⟩⟩
  have hPredSound : ∀ (A B C P Q : ℤ × ℤ × ℤ),
      z3IsCollinear A B C = false →
      ¬ Collinear ℝ ({z3ToR3 A, z3ToR3 B, z3ToR3 C} : Set R3) ∧
      (z3SegIntersectsTri P Q A B C = false →
        Disjoint (segment ℝ (z3ToR3 P) (z3ToR3 Q))
                 (convexHull ℝ ({z3ToR3 A, z3ToR3 B, z3ToR3 C} : Set R3))) ∧
      ((P = A ∨ P = C) →
        z3SegMeetsTriOnlyAtP P Q A B C = true →
        segment ℝ (z3ToR3 P) (z3ToR3 Q) ∩
          convexHull ℝ ({z3ToR3 A, z3ToR3 B, z3ToR3 C} : Set R3) = {z3ToR3 P}) := by
    intro A B C P Q hNonCol
    let N := z3Cross (z3Sub B A) (z3Sub C A)
    have hN_ne : N ≠ (0, 0, 0) := by
      simpa [z3IsCollinear, N] using hNonCol
    let N2 := z3Dot N N
    have hN2_pos : 0 < N2 := by
      by_contra hle
      apply hN_ne
      have h0 : N.1 = 0 := by dsimp [N2, z3Dot] at hle; nlinarith
      have h1 : N.2.1 = 0 := by dsimp [N2, z3Dot] at hle; nlinarith
      have h2 : N.2.2 = 0 := by dsimp [N2, z3Dot] at hle; nlinarith
      exact Prod.ext h0 (Prod.ext h1 h2)
    have hN2R_pos : (0 : ℝ) < (N2 : ℝ) := Int.cast_pos.mpr hN2_pos
    have hNonColR3 : ¬ Collinear ℝ ({z3ToR3 A, z3ToR3 B, z3ToR3 C} : Set R3) := by
      intro hCol
      rw [collinear_iff_exists_forall_eq_smul_vadd] at hCol
      rcases hCol with ⟨p₀, v, hCol⟩
      obtain ⟨rA, hrA⟩ := hCol (z3ToR3 A) (by simp)
      obtain ⟨rB, hrB⟩ := hCol (z3ToR3 B) (by simp)
      obtain ⟨rC, hrC⟩ := hCol (z3ToR3 C) (by simp)
      rw [vadd_eq_add] at hrA hrB hrC
      have hA0 : (A.1 : ℝ) = rA * v 0 + p₀ 0 := congrArg (fun w : R3 => w 0) hrA
      have hA1 : (A.2.1 : ℝ) = rA * v 1 + p₀ 1 := congrArg (fun w : R3 => w 1) hrA
      have hA2 : (A.2.2 : ℝ) = rA * v 2 + p₀ 2 := congrArg (fun w : R3 => w 2) hrA
      have hB0 : (B.1 : ℝ) = rB * v 0 + p₀ 0 := congrArg (fun w : R3 => w 0) hrB
      have hB1 : (B.2.1 : ℝ) = rB * v 1 + p₀ 1 := congrArg (fun w : R3 => w 1) hrB
      have hB2 : (B.2.2 : ℝ) = rB * v 2 + p₀ 2 := congrArg (fun w : R3 => w 2) hrB
      have hC0 : (C.1 : ℝ) = rC * v 0 + p₀ 0 := congrArg (fun w : R3 => w 0) hrC
      have hC1 : (C.2.1 : ℝ) = rC * v 1 + p₀ 1 := congrArg (fun w : R3 => w 1) hrC
      have hC2 : (C.2.2 : ℝ) = rC * v 2 + p₀ 2 := congrArg (fun w : R3 => w 2) hrC
      have hN0 : (N.1 : ℝ) = 0 := by
        dsimp [N, z3Cross, z3Sub]; push_cast; rw [hA1, hA2, hB1, hB2, hC1, hC2]; ring
      have hN1 : (N.2.1 : ℝ) = 0 := by
        dsimp [N, z3Cross, z3Sub]; push_cast; rw [hA0, hA2, hB0, hB2, hC0, hC2]; ring
      have hN2z : (N.2.2 : ℝ) = 0 := by
        dsimp [N, z3Cross, z3Sub]; push_cast; rw [hA0, hA1, hB0, hB1, hC0, hC1]; ring
      have hN2R_zero : (N2 : ℝ) = 0 := by
        dsimp [N2, z3Dot]; push_cast; rw [hN0, hN1, hN2z]; ring
      linarith
    have hUnpackHull : ∀ X ∈ convexHull ℝ ({z3ToR3 A, z3ToR3 B, z3ToR3 C} : Set R3),
        ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
          X = α • z3ToR3 A + β • z3ToR3 B + γ • z3ToR3 C := by
      intro X hX
      have hne : ({z3ToR3 B, z3ToR3 C} : Set R3).Nonempty := ⟨z3ToR3 B, by simp⟩
      rw [convexHull_insert hne, convexHull_pair, mem_convexJoin] at hX
      rcases hX with ⟨x, hx, y, hy, hXxy⟩
      simp only [Set.mem_singleton_iff] at hx
      subst hx
      rcases hy with ⟨b₁, c₁, hb₁, hc₁, hbc₁, rfl⟩
      rcases hXxy with ⟨a₀, b₀, ha₀, hb₀, hab₀, rfl⟩
      refine ⟨a₀, b₀ * b₁, b₀ * c₁, ha₀, mul_nonneg hb₀ hb₁, mul_nonneg hb₀ hc₁, ?_, ?_⟩
      · linear_combination hab₀ + b₀ * hbc₁
      · rw [smul_add, mul_smul, mul_smul, add_assoc]
    let ax := z3DomAxis N
    let p := z3ProjDrop ax P
    let q := z3ProjDrop ax Q
    let a := z3ProjDrop ax A
    let b0 := z3ProjDrop ax B
    let c0 := z3ProjDrop ax C
    have hDet0_ne : z3Det2 a b0 c0 ≠ 0 := by
      dsimp only [ax, a, b0, c0, z3DomAxis]
      split_ifs with hdom0 hdom1
      · have hN0_ne : N.1 ≠ 0 := by
          intro h0
          have ha0 : N.1.natAbs = 0 := Int.natAbs_eq_zero.mpr h0
          have ha1 : N.2.1.natAbs = 0 := by omega
          have ha2 : N.2.2.natAbs = 0 := by omega
          exact hN_ne (Prod.ext h0 (Prod.ext (Int.natAbs_eq_zero.mp ha1)
            (Int.natAbs_eq_zero.mp ha2)))
        simpa [z3ProjDrop, z3Det2, N, z3Cross, z3Sub] using hN0_ne
      · have hN1_ne : N.2.1 ≠ 0 := by
          intro h1
          have ha1 : N.2.1.natAbs = 0 := Int.natAbs_eq_zero.mpr h1
          omega
        intro h0
        apply hN1_ne
        dsimp [z3ProjDrop, z3Det2, N, z3Cross, z3Sub] at h0 ⊢
        linarith
      · have hN2_ne : N.2.2 ≠ 0 := by
          intro h2
          have ha2 : N.2.2.natAbs = 0 := Int.natAbs_eq_zero.mpr h2
          omega
        simpa [z3ProjDrop, z3Det2, N, z3Cross, z3Sub] using hN2_ne
    let bc := if z3Det2 a b0 c0 < 0 then (c0, b0) else (b0, c0)
    let b := bc.1
    let c := bc.2
    have hΔ0_pos_Z : 0 < z3Det2 a b c := by
      dsimp only [b, c, bc]
      split_ifs with hlt
      · change 0 < z3Det2 a c0 b0
        have hswap : z3Det2 a c0 b0 = - z3Det2 a b0 c0 := by dsimp [z3Det2]; ring
        omega
      · change 0 < z3Det2 a b0 c0
        omega
    have hΔ0_pos : (0 : ℝ) < (z3Det2 a b c : ℝ) := Int.cast_pos.mpr hΔ0_pos_Z
    let det2R (u v w : ℝ × ℝ) : ℝ := (v.1 - u.1) * (w.2 - u.2) - (v.2 - u.2) * (w.1 - u.1)
    let cast2 (u : ℤ × ℤ) : ℝ × ℝ := ((u.1 : ℝ), (u.2 : ℝ))
    have hBbox1D : ∀ (t α β γ xk : ℝ) (pk qk ak bk ck : ℤ),
        0 ≤ t → t ≤ 1 → 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
        xk = (1 - t) * (pk : ℝ) + t * (qk : ℝ) →
        xk = α * (ak : ℝ) + β * (bk : ℝ) + γ * (ck : ℝ) →
        ¬ (max pk qk < min ak (min bk ck) ∨ min pk qk > max ak (max bk ck)) := by
      intro t α β γ xk pk qk ak bk ck ht0 ht1 hα hβ hγ hsum hxs hxt hOr
      rcases hOr with hlt | hgt
      · let mPQ : ℤ := max pk qk
        let mABC : ℤ := min ak (min bk ck)
        have hltR : (mPQ : ℝ) < (mABC : ℝ) := Int.cast_lt.mpr hlt
        have hp_le : (pk : ℝ) ≤ (mPQ : ℝ) := Int.cast_le.mpr (le_max_left _ _)
        have hq_le : (qk : ℝ) ≤ (mPQ : ℝ) := Int.cast_le.mpr (le_max_right _ _)
        have ha_ge : (mABC : ℝ) ≤ (ak : ℝ) := Int.cast_le.mpr (min_le_left _ _)
        have hb_ge : (mABC : ℝ) ≤ (bk : ℝ) :=
          Int.cast_le.mpr (le_trans (min_le_right _ _) (min_le_left _ _))
        have hc_ge : (mABC : ℝ) ≤ (ck : ℝ) :=
          Int.cast_le.mpr (le_trans (min_le_right _ _) (min_le_right _ _))
        have hx_le : xk ≤ (mPQ : ℝ) := by rw [hxs]; nlinarith
        have hx_ge : (mABC : ℝ) ≤ xk := by
          have h1 : α * (mABC : ℝ) ≤ α * (ak : ℝ) := mul_le_mul_of_nonneg_left ha_ge hα
          have h2 : β * (mABC : ℝ) ≤ β * (bk : ℝ) := mul_le_mul_of_nonneg_left hb_ge hβ
          have h3 : γ * (mABC : ℝ) ≤ γ * (ck : ℝ) := mul_le_mul_of_nonneg_left hc_ge hγ
          have hsm : α * (mABC : ℝ) + β * (mABC : ℝ) + γ * (mABC : ℝ) = (mABC : ℝ) := by
            linear_combination (mABC : ℝ) * hsum
          rw [hxt]; linarith
        linarith
      · let mPQ : ℤ := min pk qk
        let mABC : ℤ := max ak (max bk ck)
        have hgtR : (mABC : ℝ) < (mPQ : ℝ) := Int.cast_lt.mpr hgt
        have hp_ge : (mPQ : ℝ) ≤ (pk : ℝ) := Int.cast_le.mpr (min_le_left _ _)
        have hq_ge : (mPQ : ℝ) ≤ (qk : ℝ) := Int.cast_le.mpr (min_le_right _ _)
        have ha_le : (ak : ℝ) ≤ (mABC : ℝ) := Int.cast_le.mpr (le_max_left _ _)
        have hb_le : (bk : ℝ) ≤ (mABC : ℝ) :=
          Int.cast_le.mpr (le_trans (le_max_left _ _) (le_max_right _ _))
        have hc_le : (ck : ℝ) ≤ (mABC : ℝ) :=
          Int.cast_le.mpr (le_trans (le_max_right _ _) (le_max_right _ _))
        have hx_ge : (mPQ : ℝ) ≤ xk := by rw [hxs]; nlinarith
        have hx_le : xk ≤ (mABC : ℝ) := by
          have h1 : α * (ak : ℝ) ≤ α * (mABC : ℝ) := mul_le_mul_of_nonneg_left ha_le hα
          have h2 : β * (bk : ℝ) ≤ β * (mABC : ℝ) := mul_le_mul_of_nonneg_left hb_le hβ
          have h3 : γ * (ck : ℝ) ≤ γ * (mABC : ℝ) := mul_le_mul_of_nonneg_left hc_le hγ
          have hsm : α * (mABC : ℝ) + β * (mABC : ℝ) + γ * (mABC : ℝ) = (mABC : ℝ) := by
            linear_combination (mABC : ℝ) * hsum
          rw [hxt]; linarith
        linarith
    let dP := z3Dot N (z3Sub P A)
    let dQ := z3Dot N (z3Sub Q A)
    refine ⟨hNonColR3, ?_, ?_⟩
    · intro hInter
      rw [Set.disjoint_left]
      intro X hX_seg hX_hull
      rcases hX_seg with ⟨s, t, hs, ht, hst, hX_st⟩
      have hs_eq : s = 1 - t := by linarith
      have ht1 : t ≤ 1 := by linarith
      subst hs_eq
      obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hX_abc⟩ := hUnpackHull X hX_hull
      have hX0_s : X 0 = (1 - t) * (P.1 : ℝ) + t * (Q.1 : ℝ) :=
        (congrArg (fun w : R3 => w 0) hX_st).symm
      have hX1_s : X 1 = (1 - t) * (P.2.1 : ℝ) + t * (Q.2.1 : ℝ) :=
        (congrArg (fun w : R3 => w 1) hX_st).symm
      have hX2_s : X 2 = (1 - t) * (P.2.2 : ℝ) + t * (Q.2.2 : ℝ) :=
        (congrArg (fun w : R3 => w 2) hX_st).symm
      have hX0_t : X 0 = α * (A.1 : ℝ) + β * (B.1 : ℝ) + γ * (C.1 : ℝ) :=
        congrArg (fun w : R3 => w 0) hX_abc
      have hX1_t : X 1 = α * (A.2.1 : ℝ) + β * (B.2.1 : ℝ) + γ * (C.2.1 : ℝ) :=
        congrArg (fun w : R3 => w 1) hX_abc
      have hX2_t : X 2 = α * (A.2.2 : ℝ) + β * (B.2.2 : ℝ) + γ * (C.2.2 : ℝ) :=
        congrArg (fun w : R3 => w 2) hX_abc
      have hPlane : (1 - t) * (dP : ℝ) + t * (dQ : ℝ) = 0 := by
        have hα_eq : α = 1 - β - γ := by linarith
        calc (1 - t) * (dP : ℝ) + t * (dQ : ℝ)
            = (N.1 : ℝ) * (X 0 - A.1) + (N.2.1 : ℝ) * (X 1 - A.2.1) +
                (N.2.2 : ℝ) * (X 2 - A.2.2) := by
              dsimp [dP, dQ, z3Dot, z3Sub]; push_cast; rw [hX0_s, hX1_s, hX2_s]; ring
          _ = 0 := by
              dsimp [N, z3Cross, z3Sub]; push_cast
              rw [hX0_t, hX1_t, hX2_t, hα_eq]; ring
      unfold z3SegIntersectsTri at hInter
      by_cases hBbox : z3BboxDisjointSegTri P Q A B C = true
      · simp only [z3BboxDisjointSegTri, decide_eq_true_eq] at hBbox
        rcases hBbox with h0a | h0b | h1a | h1b | h2a | h2b
        · exact hBbox1D t α β γ (X 0) P.1 Q.1 A.1 B.1 C.1 ht ht1 hα hβ hγ hsum hX0_s hX0_t
            (Or.inl h0a)
        · exact hBbox1D t α β γ (X 0) P.1 Q.1 A.1 B.1 C.1 ht ht1 hα hβ hγ hsum hX0_s hX0_t
            (Or.inr h0b)
        · exact hBbox1D t α β γ (X 1) P.2.1 Q.2.1 A.2.1 B.2.1 C.2.1 ht ht1 hα hβ hγ hsum
            hX1_s hX1_t (Or.inl h1a)
        · exact hBbox1D t α β γ (X 1) P.2.1 Q.2.1 A.2.1 B.2.1 C.2.1 ht ht1 hα hβ hγ hsum
            hX1_s hX1_t (Or.inr h1b)
        · exact hBbox1D t α β γ (X 2) P.2.2 Q.2.2 A.2.2 B.2.2 C.2.2 ht ht1 hα hβ hγ hsum
            hX2_s hX2_t (Or.inl h2a)
        · exact hBbox1D t α β γ (X 2) P.2.2 Q.2.2 A.2.2 B.2.2 C.2.2 ht ht1 hα hβ hγ hsum
            hX2_s hX2_t (Or.inr h2b)
      · rw [if_neg hBbox] at hInter
        dsimp only at hInter
        by_cases hOneSide : (dP > 0 ∧ dQ > 0) ∨ (dP < 0 ∧ dQ < 0)
        · rcases hOneSide with ⟨hposP, hposQ⟩ | ⟨hnegP, hnegQ⟩
          · have h1P : (1 : ℝ) ≤ (dP : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ dP by omega)
            have h1Q : (1 : ℝ) ≤ (dQ : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ dQ by omega)
            nlinarith
          · have h1P : (dP : ℝ) ≤ -1 := by exact_mod_cast (show dP ≤ -1 by omega)
            have h1Q : (dQ : ℝ) ≤ -1 := by exact_mod_cast (show dQ ≤ -1 by omega)
            nlinarith
        · rw [if_neg hOneSide] at hInter
          by_cases hCoplanar : (dP == 0 && dQ == 0) = true
          · rw [if_pos hCoplanar] at hInter
            let x : ℝ × ℝ :=
              if ax == 0 then (X 1, X 2) else if ax == 1 then (X 0, X 2) else (X 0, X 1)
            have hx_seg : x.1 = (1 - t) * (p.1 : ℝ) + t * (q.1 : ℝ) ∧
                x.2 = (1 - t) * (p.2 : ℝ) + t * (q.2 : ℝ) := by
              dsimp only [x, p, q, z3ProjDrop]
              by_cases h0 : ax == 0
              · simp [h0, hX1_s, hX2_s]
              · by_cases h1 : ax == 1
                · simp [h0, h1, hX0_s, hX2_s]
                · simp [h0, h1, hX0_s, hX1_s]
            have hx_tri0 : x.1 = α * (a.1 : ℝ) + β * (b0.1 : ℝ) + γ * (c0.1 : ℝ) ∧
                x.2 = α * (a.2 : ℝ) + β * (b0.2 : ℝ) + γ * (c0.2 : ℝ) := by
              dsimp only [x, a, b0, c0, z3ProjDrop]
              by_cases h0 : ax == 0
              · simp [h0, hX1_t, hX2_t]
              · by_cases h1 : ax == 1
                · simp [h0, h1, hX0_t, hX2_t]
                · simp [h0, h1, hX0_t, hX1_t]
            obtain ⟨β', γ', hβ', hγ', hsum', hx_tri⟩ :
                ∃ β' γ' : ℝ, 0 ≤ β' ∧ 0 ≤ γ' ∧ α + β' + γ' = 1 ∧
                  x.1 = α * (a.1 : ℝ) + β' * (b.1 : ℝ) + γ' * (c.1 : ℝ) ∧
                  x.2 = α * (a.2 : ℝ) + β' * (b.2 : ℝ) + γ' * (c.2 : ℝ) := by
              dsimp only [b, c, bc]
              split_ifs with hlt
              · exact ⟨γ, β, hγ, hβ, by linarith,
                  by change x.1 = α * a.1 + γ * c0.1 + β * b0.1; rw [hx_tri0.1]; ring,
                  by change x.2 = α * a.2 + γ * c0.2 + β * b0.2; rw [hx_tri0.2]; ring⟩
              · exact ⟨β, γ, hβ, hγ, hsum, hx_tri0.1, hx_tri0.2⟩
            have hα_eq' : α = 1 - β' - γ' := by linarith
            have hGe_ab : 0 ≤ det2R (cast2 a) (cast2 b) x := by
              have hEq : det2R (cast2 a) (cast2 b) x = γ' * (z3Det2 a b c : ℝ) := by
                dsimp [det2R, cast2, z3Det2]; push_cast; rw [hx_tri.1, hx_tri.2, hα_eq']; ring
              rw [hEq]; exact mul_nonneg hγ' (le_of_lt hΔ0_pos)
            have hGe_bc : 0 ≤ det2R (cast2 b) (cast2 c) x := by
              have hEq : det2R (cast2 b) (cast2 c) x = α * (z3Det2 a b c : ℝ) := by
                dsimp [det2R, cast2, z3Det2]; push_cast; rw [hx_tri.1, hx_tri.2, hα_eq']; ring
              rw [hEq]; exact mul_nonneg hα (le_of_lt hΔ0_pos)
            have hGe_ca : 0 ≤ det2R (cast2 c) (cast2 a) x := by
              have hEq : det2R (cast2 c) (cast2 a) x = β' * (z3Det2 a b c : ℝ) := by
                dsimp [det2R, cast2, z3Det2]; push_cast; rw [hx_tri.1, hx_tri.2, hα_eq']; ring
              rw [hEq]; exact mul_nonneg hβ' (le_of_lt hΔ0_pos)
            have hDet_seg : ∀ u v : ℤ × ℤ,
                det2R (cast2 u) (cast2 v) x =
                  (1 - t) * (z3Det2 u v p : ℝ) + t * (z3Det2 u v q : ℝ) := by
              intro u v
              dsimp [det2R, cast2, z3Det2]; push_cast; rw [hx_seg.1, hx_seg.2]; ring
            have hInterBC :
                (if p == q then
                  decide (0 ≤ z3Det2 a b p ∧ 0 ≤ z3Det2 b c p ∧ 0 ≤ z3Det2 c a p)
                else if (z3Det2 a b p < 0 ∧ z3Det2 a b q < 0) ∨
                        (z3Det2 b c p < 0 ∧ z3Det2 b c q < 0) ∨
                        (z3Det2 c a p < 0 ∧ z3Det2 c a q < 0) then false
                else
                  let s1 := z3Det2 p q a
                  let s2 := z3Det2 p q b
                  let s3 := z3Det2 p q c
                  if (s1 > 0 ∧ s2 > 0 ∧ s3 > 0) ∨ (s1 < 0 ∧ s2 < 0 ∧ s3 < 0) then false
                  else
                    let dx := q.1 - p.1
                    let dy := q.2 - p.2
                    let v1 := (a.1 - p.1) * dx + (a.2 - p.2) * dy
                    let v2 := (b.1 - p.1) * dx + (b.2 - p.2) * dy
                    let v3 := (c.1 - p.1) * dx + (c.2 - p.2) * dy
                    let len2 := dx * dx + dy * dy
                    if max v1 (max v2 v3) < 0 ∨ min v1 (min v2 v3) > len2 then false
                    else true) = false := hInter
            by_cases hpq : (p == q) = true
            · rw [if_pos hpq] at hInterBC
              have hp_eq_q : p = q := beq_iff_eq.mp hpq
              have hx_eq_p : x = cast2 p := by
                ext
                · rw [hx_seg.1, hp_eq_q]; ring
                · rw [hx_seg.2, hp_eq_q]; ring
              rw [hx_eq_p] at hGe_ab hGe_bc hGe_ca
              have h1 : 0 ≤ z3Det2 a b p := by
                exact_mod_cast (show (0 : ℝ) ≤ (z3Det2 a b p : ℝ) by
                  simpa [det2R, cast2, z3Det2] using hGe_ab)
              have h2 : 0 ≤ z3Det2 b c p := by
                exact_mod_cast (show (0 : ℝ) ≤ (z3Det2 b c p : ℝ) by
                  simpa [det2R, cast2, z3Det2] using hGe_bc)
              have h3 : 0 ≤ z3Det2 c a p := by
                exact_mod_cast (show (0 : ℝ) ≤ (z3Det2 c a p : ℝ) by
                  simpa [det2R, cast2, z3Det2] using hGe_ca)
              simp [h1, h2, h3] at hInterBC
            · rw [if_neg hpq] at hInterBC
              by_cases hEdgeSep : (z3Det2 a b p < 0 ∧ z3Det2 a b q < 0) ∨
                  (z3Det2 b c p < 0 ∧ z3Det2 b c q < 0) ∨
                  (z3Det2 c a p < 0 ∧ z3Det2 c a q < 0)
              · rcases hEdgeSep with ⟨hp1, hq1⟩ | ⟨hp2, hq2⟩ | ⟨hp3, hq3⟩
                · have hpR : (z3Det2 a b p : ℝ) ≤ -1 := by exact_mod_cast (show z3Det2 a b p ≤ -1 by omega)
                  have hqR : (z3Det2 a b q : ℝ) ≤ -1 := by exact_mod_cast (show z3Det2 a b q ≤ -1 by omega)
                  have hlt0 := hDet_seg a b
                  nlinarith
                · have hpR : (z3Det2 b c p : ℝ) ≤ -1 := by exact_mod_cast (show z3Det2 b c p ≤ -1 by omega)
                  have hqR : (z3Det2 b c q : ℝ) ≤ -1 := by exact_mod_cast (show z3Det2 b c q ≤ -1 by omega)
                  have hlt0 := hDet_seg b c
                  nlinarith
                · have hpR : (z3Det2 c a p : ℝ) ≤ -1 := by exact_mod_cast (show z3Det2 c a p ≤ -1 by omega)
                  have hqR : (z3Det2 c a q : ℝ) ≤ -1 := by exact_mod_cast (show z3Det2 c a q ≤ -1 by omega)
                  have hlt0 := hDet_seg c a
                  nlinarith
              · rw [if_neg hEdgeSep] at hInterBC
                dsimp only at hInterBC
                let s1 := z3Det2 p q a
                let s2 := z3Det2 p q b
                let s3 := z3Det2 p q c
                by_cases hSegLine : (s1 > 0 ∧ s2 > 0 ∧ s3 > 0) ∨ (s1 < 0 ∧ s2 < 0 ∧ s3 < 0)
                · have hpq_zero : det2R (cast2 p) (cast2 q) x = 0 := by
                    rw [hDet_seg p q]
                    have hp0 : z3Det2 p q p = 0 := by dsimp [z3Det2]; ring
                    have hq0 : z3Det2 p q q = 0 := by dsimp [z3Det2]; ring
                    rw [hp0, hq0]; norm_num
                  have hpq_tri : det2R (cast2 p) (cast2 q) x =
                      α * (s1 : ℝ) + β' * (s2 : ℝ) + γ' * (s3 : ℝ) := by
                    dsimp [det2R, cast2, s1, s2, s3, z3Det2]; push_cast
                    rw [hx_tri.1, hx_tri.2, hα_eq']; ring
                  rcases hSegLine with ⟨hs1, hs2, hs3⟩ | ⟨hs1, hs2, hs3⟩
                  · have h1R : (1 : ℝ) ≤ (s1 : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ s1 by omega)
                    have h2R : (1 : ℝ) ≤ (s2 : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ s2 by omega)
                    have h3R : (1 : ℝ) ≤ (s3 : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ s3 by omega)
                    nlinarith
                  · have h1R : (s1 : ℝ) ≤ -1 := by exact_mod_cast (show s1 ≤ -1 by omega)
                    have h2R : (s2 : ℝ) ≤ -1 := by exact_mod_cast (show s2 ≤ -1 by omega)
                    have h3R : (s3 : ℝ) ≤ -1 := by exact_mod_cast (show s3 ≤ -1 by omega)
                    nlinarith
                · rw [if_neg hSegLine] at hInterBC
                  let dx := q.1 - p.1
                  let dy := q.2 - p.2
                  let v1 := (a.1 - p.1) * dx + (a.2 - p.2) * dy
                  let v2 := (b.1 - p.1) * dx + (b.2 - p.2) * dy
                  let v3 := (c.1 - p.1) * dx + (c.2 - p.2) * dy
                  let len2 := dx * dx + dy * dy
                  by_cases hSlab : max v1 (max v2 v3) < 0 ∨ min v1 (min v2 v3) > len2
                  · let dot_pq : ℝ := (x.1 - p.1) * (dx : ℝ) + (x.2 - p.2) * (dy : ℝ)
                    have hdot_seg : dot_pq = t * (len2 : ℝ) := by
                      dsimp [dot_pq, len2, dx, dy]; push_cast
                      rw [hx_seg.1, hx_seg.2]; ring
                    have hdot_tri : dot_pq = α * (v1 : ℝ) + β' * (v2 : ℝ) + γ' * (v3 : ℝ) := by
                      dsimp [dot_pq, v1, v2, v3, dx, dy]; push_cast
                      rw [hx_tri.1, hx_tri.2, hα_eq']; ring
                    have hlen2_nonneg : (0 : ℝ) ≤ (len2 : ℝ) := by
                      dsimp [len2]; push_cast; nlinarith
                    rcases hSlab with hmax | hmin
                    · have hv1 : v1 < 0 := lt_of_le_of_lt (le_max_left _ _) hmax
                      have hv2 : v2 < 0 := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hmax
                      have hv3 : v3 < 0 := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hmax
                      have hv1R : (v1 : ℝ) ≤ -1 := by exact_mod_cast (show v1 ≤ -1 by omega)
                      have hv2R : (v2 : ℝ) ≤ -1 := by exact_mod_cast (show v2 ≤ -1 by omega)
                      have hv3R : (v3 : ℝ) ≤ -1 := by exact_mod_cast (show v3 ≤ -1 by omega)
                      nlinarith
                    · have hv1 : len2 < v1 := lt_of_lt_of_le hmin (min_le_left _ _)
                      have hv2 : len2 < v2 := lt_of_lt_of_le hmin (le_trans (min_le_right _ _) (min_le_left _ _))
                      have hv3 : len2 < v3 := lt_of_lt_of_le hmin (le_trans (min_le_right _ _) (min_le_right _ _))
                      have hv1R : (len2 : ℝ) + 1 ≤ (v1 : ℝ) := by exact_mod_cast (show len2 + 1 ≤ v1 by omega)
                      have hv2R : (len2 : ℝ) + 1 ≤ (v2 : ℝ) := by exact_mod_cast (show len2 + 1 ≤ v2 by omega)
                      have hv3R : (len2 : ℝ) + 1 ≤ (v3 : ℝ) := by exact_mod_cast (show len2 + 1 ≤ v3 by omega)
                      nlinarith
                  · rw [if_neg hSlab] at hInterBC
                    simp at hInterBC
          · rw [if_neg hCoplanar] at hInter
            let denom := dP - dQ
            have hDenom_ne : denom ≠ 0 := by
              simp only [Bool.and_eq_true, beq_iff_eq] at hCoplanar
              dsimp [denom]
              omega
            let WD : (ℤ × ℤ × ℤ) × ℤ :=
              if denom < 0 then
                ((dQ * (P.1 - A.1) - dP * (Q.1 - A.1),
                  dQ * (P.2.1 - A.2.1) - dP * (Q.2.1 - A.2.1),
                  dQ * (P.2.2 - A.2.2) - dP * (Q.2.2 - A.2.2)), -denom)
              else
                ((-dQ * (P.1 - A.1) + dP * (Q.1 - A.1),
                  -dQ * (P.2.1 - A.2.1) + dP * (Q.2.1 - A.2.1),
                  -dQ * (P.2.2 - A.2.2) + dP * (Q.2.2 - A.2.2)), denom)
            let W := WD.1
            let D := WD.2
            have hα_eq : α = 1 - β - γ := by linarith
            have hDenomW0 : (denom : ℝ) * (X 0 - A.1) =
                -(dQ : ℝ) * (P.1 - A.1) + (dP : ℝ) * (Q.1 - A.1) := by
              dsimp [denom]; push_cast
              rw [hX0_s]
              linear_combination ((P.1 : ℝ) - (Q.1 : ℝ)) * hPlane
            have hDenomW1 : (denom : ℝ) * (X 1 - A.2.1) =
                -(dQ : ℝ) * (P.2.1 - A.2.1) + (dP : ℝ) * (Q.2.1 - A.2.1) := by
              dsimp [denom]; push_cast
              rw [hX1_s]
              linear_combination ((P.2.1 : ℝ) - (Q.2.1 : ℝ)) * hPlane
            have hDenomW2 : (denom : ℝ) * (X 2 - A.2.2) =
                -(dQ : ℝ) * (P.2.2 - A.2.2) + (dP : ℝ) * (Q.2.2 - A.2.2) := by
              dsimp [denom]; push_cast
              rw [hX2_s]
              linear_combination ((P.2.2 : ℝ) - (Q.2.2 : ℝ)) * hPlane
            have hWD_props : 0 < D ∧
                (W.1 : ℝ) = (D : ℝ) * (β * (B.1 - A.1) + γ * (C.1 - A.1)) ∧
                (W.2.1 : ℝ) = (D : ℝ) * (β * (B.2.1 - A.2.1) + γ * (C.2.1 - A.2.1)) ∧
                (W.2.2 : ℝ) = (D : ℝ) * (β * (B.2.2 - A.2.2) + γ * (C.2.2 - A.2.2)) := by
              have hXA0 : X 0 - A.1 = β * (B.1 - A.1) + γ * (C.1 - A.1) := by
                rw [hX0_t, hα_eq]; ring
              have hXA1 : X 1 - A.2.1 = β * (B.2.1 - A.2.1) + γ * (C.2.1 - A.2.1) := by
                rw [hX1_t, hα_eq]; ring
              have hXA2 : X 2 - A.2.2 = β * (B.2.2 - A.2.2) + γ * (C.2.2 - A.2.2) := by
                rw [hX2_t, hα_eq]; ring
              dsimp only [W, D, WD]
              split_ifs with hneg
              · refine ⟨by omega, ?_, ?_, ?_⟩
                · change ((dQ * (P.1 - A.1) - dP * (Q.1 - A.1) : ℤ) : ℝ) =
                    ((-denom : ℤ) : ℝ) * _
                  push_cast; rw [← hXA0]; linear_combination hDenomW0
                · change ((dQ * (P.2.1 - A.2.1) - dP * (Q.2.1 - A.2.1) : ℤ) : ℝ) =
                    ((-denom : ℤ) : ℝ) * _
                  push_cast; rw [← hXA1]; linear_combination hDenomW1
                · change ((dQ * (P.2.2 - A.2.2) - dP * (Q.2.2 - A.2.2) : ℤ) : ℝ) =
                    ((-denom : ℤ) : ℝ) * _
                  push_cast; rw [← hXA2]; linear_combination hDenomW2
              · refine ⟨by omega, ?_, ?_, ?_⟩
                · change ((-dQ * (P.1 - A.1) + dP * (Q.1 - A.1) : ℤ) : ℝ) =
                    (denom : ℝ) * _
                  push_cast; rw [← hXA0]; exact hDenomW0.symm
                · change ((-dQ * (P.2.1 - A.2.1) + dP * (Q.2.1 - A.2.1) : ℤ) : ℝ) =
                    (denom : ℝ) * _
                  push_cast; rw [← hXA1]; exact hDenomW1.symm
                · change ((-dQ * (P.2.2 - A.2.2) + dP * (Q.2.2 - A.2.2) : ℤ) : ℝ) =
                    (denom : ℝ) * _
                  push_cast; rw [← hXA2]; exact hDenomW2.symm
            obtain ⟨hD_pos, hW0, hW1, hW2⟩ := hWD_props
            have hDR_nonneg : (0 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ D by omega)
            let numU := z3Dot N (z3Cross W (z3Sub C A))
            let numV := z3Dot N (z3Cross (z3Sub B A) W)
            have hNumU_eq : (numU : ℝ) = (D : ℝ) * β * (N2 : ℝ) := by
              dsimp [numU, N2, z3Dot, z3Cross, z3Sub, N]; push_cast
              rw [hW0, hW1, hW2]; ring
            have hNumV_eq : (numV : ℝ) = (D : ℝ) * γ * (N2 : ℝ) := by
              dsimp [numV, N2, z3Dot, z3Cross, z3Sub, N]; push_cast
              rw [hW0, hW1, hW2]; ring
            have hU_nonneg : 0 ≤ numU := by
              exact_mod_cast (show (0 : ℝ) ≤ (numU : ℝ) by
                rw [hNumU_eq]
                exact mul_nonneg (mul_nonneg hDR_nonneg hβ) (le_of_lt hN2R_pos))
            have hV_nonneg : 0 ≤ numV := by
              exact_mod_cast (show (0 : ℝ) ≤ (numV : ℝ) by
                rw [hNumV_eq]
                exact mul_nonneg (mul_nonneg hDR_nonneg hγ) (le_of_lt hN2R_pos))
            have hUV_le : numU + numV ≤ D * N2 := by
              exact_mod_cast (show ((numU + numV : ℤ) : ℝ) ≤ ((D * N2 : ℤ) : ℝ) by
                push_cast
                rw [hNumU_eq, hNumV_eq]
                calc (D : ℝ) * β * (N2 : ℝ) + (D : ℝ) * γ * (N2 : ℝ)
                    = ((D : ℝ) * (N2 : ℝ)) * (β + γ) := by ring
                  _ ≤ ((D : ℝ) * (N2 : ℝ)) * 1 :=
                      mul_le_mul_of_nonneg_left (by linarith)
                        (mul_nonneg hDR_nonneg (le_of_lt hN2R_pos))
                  _ = (D : ℝ) * (N2 : ℝ) := mul_one _)
            have hInterTrans : decide (0 ≤ numU ∧ 0 ≤ numV ∧ numU + numV ≤ D * N2) = false :=
              hInter
            simp [hU_nonneg, hV_nonneg, hUV_le] at hInterTrans
    · intro hPAC hMeets
      apply Set.Subset.antisymm
      · intro X ⟨hX_seg, hX_hull⟩
        rw [Set.mem_singleton_iff]
        rcases hX_seg with ⟨s, t, hs, ht, hst, hX_st⟩
        have hs_eq : s = 1 - t := by linarith
        subst hs_eq
        obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hX_abc⟩ := hUnpackHull X hX_hull
        have hX0_s : X 0 = (1 - t) * (P.1 : ℝ) + t * (Q.1 : ℝ) :=
          (congrArg (fun w : R3 => w 0) hX_st).symm
        have hX1_s : X 1 = (1 - t) * (P.2.1 : ℝ) + t * (Q.2.1 : ℝ) :=
          (congrArg (fun w : R3 => w 1) hX_st).symm
        have hX2_s : X 2 = (1 - t) * (P.2.2 : ℝ) + t * (Q.2.2 : ℝ) :=
          (congrArg (fun w : R3 => w 2) hX_st).symm
        have hX0_t : X 0 = α * (A.1 : ℝ) + β * (B.1 : ℝ) + γ * (C.1 : ℝ) :=
          congrArg (fun w : R3 => w 0) hX_abc
        have hX1_t : X 1 = α * (A.2.1 : ℝ) + β * (B.2.1 : ℝ) + γ * (C.2.1 : ℝ) :=
          congrArg (fun w : R3 => w 1) hX_abc
        have hX2_t : X 2 = α * (A.2.2 : ℝ) + β * (B.2.2 : ℝ) + γ * (C.2.2 : ℝ) :=
          congrArg (fun w : R3 => w 2) hX_abc
        have hdP_zero : dP = 0 := by
          rcases hPAC with rfl | rfl
          · dsimp [dP, z3Dot, z3Sub]; ring
          · dsimp [dP, N, z3Dot, z3Cross, z3Sub]; ring
        have hPlane : t * (dQ : ℝ) = 0 := by
          have hα_eq : α = 1 - β - γ := by linarith
          calc t * (dQ : ℝ)
              = (1 - t) * (dP : ℝ) + t * (dQ : ℝ) := by rw [hdP_zero]; simp
            _ = (N.1 : ℝ) * (X 0 - A.1) + (N.2.1 : ℝ) * (X 1 - A.2.1) +
                  (N.2.2 : ℝ) * (X 2 - A.2.2) := by
                dsimp [dP, dQ, z3Dot, z3Sub]; push_cast; rw [hX0_s, hX1_s, hX2_s]; ring
            _ = 0 := by
                dsimp [N, z3Cross, z3Sub]; push_cast
                rw [hX0_t, hX1_t, hX2_t, hα_eq]; ring
        unfold z3SegMeetsTriOnlyAtP at hMeets
        by_cases hPQ : (P == Q) = true
        · rw [if_pos hPQ] at hMeets; simp at hMeets
        · rw [if_neg hPQ] at hMeets
          dsimp only at hMeets
          by_cases hdQ_ne : (dQ != 0) = true
          · have hdQ_ne' : dQ ≠ 0 := by simpa using hdQ_ne
            have hdQR_ne : (dQ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hdQ_ne'
            have ht0 : t = 0 := (mul_eq_zero.mp hPlane).resolve_right hdQR_ne
            subst ht0
            simpa using hX_st.symm
          · rw [if_neg hdQ_ne] at hMeets
            by_cases ht0 : t = 0
            · subst ht0; simpa using hX_st.symm
            · exfalso
              have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
              let x : ℝ × ℝ :=
                if ax == 0 then (X 1, X 2) else if ax == 1 then (X 0, X 2) else (X 0, X 1)
              have hx_seg : x.1 = (1 - t) * (p.1 : ℝ) + t * (q.1 : ℝ) ∧
                  x.2 = (1 - t) * (p.2 : ℝ) + t * (q.2 : ℝ) := by
                dsimp only [x, p, q, z3ProjDrop]
                by_cases h0 : ax == 0
                · simp [h0, hX1_s, hX2_s]
                · by_cases h1 : ax == 1
                  · simp [h0, h1, hX0_s, hX2_s]
                  · simp [h0, h1, hX0_s, hX1_s]
              have hx_tri0 : x.1 = α * (a.1 : ℝ) + β * (b0.1 : ℝ) + γ * (c0.1 : ℝ) ∧
                  x.2 = α * (a.2 : ℝ) + β * (b0.2 : ℝ) + γ * (c0.2 : ℝ) := by
                dsimp only [x, a, b0, c0, z3ProjDrop]
                by_cases h0 : ax == 0
                · simp [h0, hX1_t, hX2_t]
                · by_cases h1 : ax == 1
                  · simp [h0, h1, hX0_t, hX2_t]
                  · simp [h0, h1, hX0_t, hX1_t]
              obtain ⟨β', γ', hβ', hγ', hsum', hx_tri⟩ :
                  ∃ β' γ' : ℝ, 0 ≤ β' ∧ 0 ≤ γ' ∧ α + β' + γ' = 1 ∧
                    x.1 = α * (a.1 : ℝ) + β' * (b.1 : ℝ) + γ' * (c.1 : ℝ) ∧
                    x.2 = α * (a.2 : ℝ) + β' * (b.2 : ℝ) + γ' * (c.2 : ℝ) := by
                dsimp only [b, c, bc]
                split_ifs with hlt
                · exact ⟨γ, β, hγ, hβ, by linarith,
                    by change x.1 = α * a.1 + γ * c0.1 + β * b0.1; rw [hx_tri0.1]; ring,
                    by change x.2 = α * a.2 + γ * c0.2 + β * b0.2; rw [hx_tri0.2]; ring⟩
                · exact ⟨β, γ, hβ, hγ, hsum, hx_tri0.1, hx_tri0.2⟩
              have hα_eq' : α = 1 - β' - γ' := by linarith
              have hGe_ab : 0 ≤ det2R (cast2 a) (cast2 b) x := by
                have hEq : det2R (cast2 a) (cast2 b) x = γ' * (z3Det2 a b c : ℝ) := by
                  dsimp [det2R, cast2, z3Det2]; push_cast; rw [hx_tri.1, hx_tri.2, hα_eq']; ring
                rw [hEq]; exact mul_nonneg hγ' (le_of_lt hΔ0_pos)
              have hGe_bc : 0 ≤ det2R (cast2 b) (cast2 c) x := by
                have hEq : det2R (cast2 b) (cast2 c) x = α * (z3Det2 a b c : ℝ) := by
                  dsimp [det2R, cast2, z3Det2]; push_cast; rw [hx_tri.1, hx_tri.2, hα_eq']; ring
                rw [hEq]; exact mul_nonneg hα (le_of_lt hΔ0_pos)
              have hGe_ca : 0 ≤ det2R (cast2 c) (cast2 a) x := by
                have hEq : det2R (cast2 c) (cast2 a) x = β' * (z3Det2 a b c : ℝ) := by
                  dsimp [det2R, cast2, z3Det2]; push_cast; rw [hx_tri.1, hx_tri.2, hα_eq']; ring
                rw [hEq]; exact mul_nonneg hβ' (le_of_lt hΔ0_pos)
              have hDet_seg : ∀ u v : ℤ × ℤ,
                  det2R (cast2 u) (cast2 v) x =
                    (1 - t) * (z3Det2 u v p : ℝ) + t * (z3Det2 u v q : ℝ) := by
                intro u v
                dsimp [det2R, cast2, z3Det2]; push_cast; rw [hx_seg.1, hx_seg.2]; ring
              have hMeetsBC : ((((a == p || b == p) && decide (z3Det2 a b q < 0)) ||
                       ((b == p || c == p) && decide (z3Det2 b c q < 0))) ||
                       ((c == p || a == p) && decide (z3Det2 c a q < 0))) = true := hMeets
              simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hMeetsBC
              have hRefuteEdge : ∀ u v : ℤ × ℤ,
                  (u = p ∨ v = p) → z3Det2 u v q < 0 → 0 ≤ det2R (cast2 u) (cast2 v) x → False := by
                intro u v huv hlt hge
                have hp0 : z3Det2 u v p = 0 := by
                  rcases huv with rfl | rfl <;> (dsimp [z3Det2]; ring)
                have hq_neg : (z3Det2 u v q : ℝ) < 0 := Int.cast_lt_zero.mpr hlt
                have heq := hDet_seg u v
                rw [hp0] at heq
                have hneg : det2R (cast2 u) (cast2 v) x < 0 := by
                  rw [heq]; simp only [Int.cast_zero, mul_zero, zero_add]
                  exact mul_neg_of_pos_of_neg ht_pos hq_neg
                linarith
              rcases hMeetsBC with (⟨h1, hq1⟩ | ⟨h2, hq2⟩) | ⟨h3, hq3⟩
              · exact hRefuteEdge a b h1 hq1 hGe_ab
              · exact hRefuteEdge b c h2 hq2 hGe_bc
              · exact hRefuteEdge c a h3 hq3 hGe_ca
      · intro X hX
        simp only [Set.mem_singleton_iff] at hX
        subst hX
        refine ⟨left_mem_segment ℝ _ _, subset_convexHull ℝ _ ?_⟩
        rcases hPAC with rfl | rfl <;> simp
  have hNodupSeg : ∀ (U : List R3), SegmentSimple U → U.Nodup := by
    intro U hS
    have hGetEq : ∀ (L : List R3) (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
        a = b → L[a]'ha = L[b]'hb := by
      rintro L a _ ha _ rfl; rfl
    rcases hS with ⟨hLen, hNe, hAdj, hDisj⟩
    rw [List.nodup_iff_injective_getElem]
    have hLtNe : ∀ (i j : Fin U.length), i.val < j.val → U[i.val]'i.isLt ≠ U[j.val]'j.isLt := by
      intro i j hij hEq
      by_cases h1 : i.val + 1 = j.val
      · have hmod : (i.val + 1) % U.length = j.val := by
          rw [h1]; exact Nat.mod_eq_of_lt j.isLt
        have hEq' : U[i.val]'i.isLt =
            U[(i.val + 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) :=
          hEq.trans (hGetEq U _ _ j.isLt _ hmod.symm)
        exact hNe i hEq'
      · by_cases hwrap : i.val = 0 ∧ j.val = U.length - 1
        · have hmod : (j.val + 1) % U.length = i.val := by
            rw [hwrap.1, show j.val + 1 = U.length by omega, Nat.mod_self]
          have hEq' : U[j.val]'j.isLt =
              U[(j.val + 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) :=
            hEq.symm.trans (hGetEq U _ _ i.isLt _ hmod.symm)
          exact hNe j hEq'
        · have hij_ne : i.val ≠ j.val := by omega
          have hi1_ne : (i.val + 1) % U.length ≠ j.val := by
            rw [Nat.mod_eq_of_lt (by omega)]
            omega
          have hj1_ne : (j.val + 1) % U.length ≠ i.val := by
            by_cases hj_end : j.val + 1 < U.length
            · rw [Nat.mod_eq_of_lt hj_end]; omega
            · rw [show j.val + 1 = U.length by omega, Nat.mod_self]; omega
          have hd := hDisj i j hij_ne hi1_ne hj1_ne
          have hmem_i : U[i.val]'i.isLt ∈
              segment ℝ (U[i.val]'i.isLt)
                (U[(i.val + 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) :=
            left_mem_segment ℝ _ _
          have hmem_j : U[i.val]'i.isLt ∈
              segment ℝ (U[j.val]'j.isLt)
                (U[(j.val + 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) := by
            rw [hEq]; exact left_mem_segment ℝ _ _
          exact Set.disjoint_left.mp hd hmem_i hmem_j
    intro i j hEq
    by_contra hne
    have hval_ne : i.val ≠ j.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · exact hLtNe i j hlt hEq
    · exact hLtNe j i hgt hEq.symm
  have hHeadMoves : ∀ (A B C : R3) (R : List R3),
      1 ≤ R.length →
      ¬ Collinear ℝ ({A, B, C} : Set R3) →
      (∀ h0 : 0 < R.length,
        segment ℝ C (R[0]'h0) ∩ convexHull ℝ ({A, B, C} : Set R3) ⊆ {C}) →
      (∀ hL : R.length - 1 < R.length,
        segment ℝ (R[R.length - 1]'hL) A ∩ convexHull ℝ ({A, B, C} : Set R3) ⊆ {A}) →
      (∀ (i : ℕ) (hi : i + 1 < R.length),
        Disjoint (segment ℝ (R[i]'(Nat.lt_of_succ_lt hi)) (R[i + 1]'hi))
          (convexHull ℝ ({A, B, C} : Set R3))) →
      (IsSimplePoly (A :: C :: R) →
        IsSimplePoly (A :: B :: C :: R) ∧ PLDeltaStep (A :: C :: R) (A :: B :: C :: R)) ∧
      (IsSimplePoly (A :: B :: C :: R) →
        IsSimplePoly (A :: C :: R) ∧ PLDeltaStep (A :: B :: C :: R) (A :: C :: R)) := by
    intro A B C R hRLen hNonCol hSuccC hPredA hMidDisj
    have hGetEq : ∀ (L : List R3) (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
        a = b → L[a]'ha = L[b]'hb := by
      rintro L a _ ha _ rfl; rfl
    have hModAdd2 : ∀ (n a : ℕ), (a + 2) % n = ((a + 1) % n + 1) % n := by
      intro n a
      calc (a + 2) % n = ((a + 1) + 1) % n := rfl
        _ = ((a + 1) % n + 1 % n) % n := Nat.add_mod (a + 1) 1 n
        _ = (((a + 1) % n) % n + 1 % n) % n := by rw [Nat.mod_mod]
        _ = ((a + 1) % n + 1) % n := (Nat.add_mod ((a + 1) % n) 1 n).symm
    have hAB : A ≠ B := by
      rintro rfl
      exact hNonCol (by simpa using collinear_pair ℝ A C)
    have hBC : B ≠ C := by
      rintro rfl
      have hEq : ({A, B, B} : Set R3) = {A, B} := by ext z; simp
      exact hNonCol (hEq ▸ collinear_pair ℝ A B)
    have hAC : A ≠ C := by
      rintro rfl
      have hEq : ({A, B, A} : Set R3) = {A, B} := by ext z; simp [or_comm]
      exact hNonCol (hEq ▸ collinear_pair ℝ A B)
    have hC_not_AB : C ∉ segment ℝ A B := by
      intro hC
      rw [segment_eq_image_lineMap] at hC
      rcases hC with ⟨t, _, rfl⟩
      have hMem : AffineMap.lineMap A B t ∈ affineSpan ℝ ({A, B} : Set R3) :=
        AffineMap.lineMap_mem t (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
      have hCol := collinear_insert_of_mem_affineSpan_pair hMem
      have hSet : insert (AffineMap.lineMap A B t) ({A, B} : Set R3) =
          {A, B, AffineMap.lineMap A B t} := by
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      exact hNonCol (hSet ▸ hCol)
    have hA_not_BC : A ∉ segment ℝ B C := by
      intro hA
      rw [segment_eq_image_lineMap] at hA
      rcases hA with ⟨t, _, rfl⟩
      have hMem : AffineMap.lineMap B C t ∈ affineSpan ℝ ({B, C} : Set R3) :=
        AffineMap.lineMap_mem t (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
      exact hNonCol (collinear_insert_of_mem_affineSpan_pair hMem)
    have hAB_BC : segment ℝ A B ∩ segment ℝ B C ⊆ {B} := by
      rintro p ⟨⟨a₁, b₁, ha₁, hb₁, hab₁, hp₁⟩, ⟨a₂, b₂, ha₂, hb₂, hab₂, hp₂⟩⟩
      rw [Set.mem_singleton_iff]
      by_cases ha₁0 : a₁ = 0
      · subst ha₁0
        have hb₁1 : b₁ = 1 := by linarith
        subst hb₁1
        simpa using hp₁.symm
      · exfalso
        have hRel : a₁ • (A - B) = b₂ • (C - B) := by
          have h1 : b₁ = 1 - a₁ := by linarith
          have h2 : a₂ = 1 - b₂ := by linarith
          subst h1 h2
          have hEq : a₁ • A + (1 - a₁) • B = (1 - b₂) • B + b₂ • C := hp₁.trans hp₂.symm
          calc a₁ • (A - B)
              = (a₁ • A + (1 - a₁) • B) - B := by rw [smul_sub, sub_smul, one_smul]; abel
            _ = ((1 - b₂) • B + b₂ • C) - B := by rw [hEq]
            _ = b₂ • (C - B) := by rw [smul_sub, sub_smul, one_smul]; abel
        have hA_eq : (a₁⁻¹ * b₂) • (C -ᵥ B) +ᵥ B = A := by
          rw [vsub_eq_sub, vadd_eq_add, mul_smul, ← hRel, inv_smul_smul₀ ha₁0, sub_add_cancel]
        have hMem : A ∈ affineSpan ℝ ({B, C} : Set R3) := by
          rw [← hA_eq]
          exact (affineSpan ℝ ({B, C} : Set R3)).smul_vsub_vadd_mem (a₁⁻¹ * b₂)
            (subset_affineSpan ℝ _ (by simp))
            (subset_affineSpan ℝ _ (by simp))
            (subset_affineSpan ℝ _ (by simp))
        exact hNonCol (collinear_insert_of_mem_affineSpan_pair hMem)
    set V₁ := A :: C :: R
    set V₂ := A :: B :: C :: R
    set Δ := convexHull ℝ ({A, B, C} : Set R3)
    have hLen1 : V₁.length = R.length + 2 := by simp [V₁]
    have hLen2 : V₂.length = R.length + 3 := by simp [V₂]
    have h3Len1 : 3 ≤ V₁.length := by omega
    have h3Len2 : 3 ≤ V₂.length := by omega
    have hPos1 : 0 < V₁.length := by omega
    have hPos2 : 0 < V₂.length := by omega
    have hR0 : 0 < R.length := by omega
    have hRL : R.length - 1 < R.length := by omega
    have hSegAB_sub : segment ℝ A B ⊆ Δ :=
      segment_subset_convexHull (by simp) (by simp)
    have hSegBC_sub : segment ℝ B C ⊆ Δ :=
      segment_subset_convexHull (by simp) (by simp)
    have hSegAC_sub : segment ℝ A C ⊆ Δ :=
      segment_subset_convexHull (by simp) (by simp)
    let edgeOf (U : List R3) (k : ℕ) (hk : k < U.length) : Set R3 :=
      segment ℝ (U[k]'hk) (U[(k + 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk)))
    have hAdjSeg2 : ∀ (U : List R3) (i : Fin U.length),
        let i1 := (i.val + 1) % U.length
        let hi1 : i1 < U.length := Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
        segment ℝ (U[i1]'hi1) (U[(i.val + 2) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
          edgeOf U i1 hi1 := by
      intro U i
      dsimp only [edgeOf]
      congr 1
      exact hGetEq U _ _ _ _ (hModAdd2 U.length i.val)
    have hE1_0 : ∀ h0 : 0 < V₁.length, edgeOf V₁ 0 h0 = segment ℝ A C := by
      intro h0
      dsimp only [edgeOf]
      have hmod : (0 + 1) % V₁.length = 1 := Nat.mod_eq_of_lt (by omega)
      have h1 : V₁[(0 + 1) % V₁.length]'(Nat.mod_lt _ h0) = C :=
        (hGetEq V₁ _ _ _ (by omega) hmod).trans rfl
      rw [h1]; rfl
    have hE1_1 : ∀ h1 : 1 < V₁.length, edgeOf V₁ 1 h1 = segment ℝ C (R[0]'hR0) := by
      intro h1
      dsimp only [edgeOf]
      have hmod : (1 + 1) % V₁.length = 2 := Nat.mod_eq_of_lt (by omega)
      have h2 : V₁[(1 + 1) % V₁.length]'(Nat.mod_lt _ hPos1) = R[0]'hR0 :=
        (hGetEq V₁ _ _ _ (by omega) hmod).trans rfl
      rw [h2]; rfl
    have hE1_mid : ∀ (r : ℕ) (hr : r + 1 < R.length) (hk : r + 2 < V₁.length),
        edgeOf V₁ (r + 2) hk = segment ℝ (R[r]'(Nat.lt_of_succ_lt hr)) (R[r + 1]'hr) := by
      intro r hr hk
      dsimp only [edgeOf]
      have hmod : (r + 2 + 1) % V₁.length = r + 3 := Nat.mod_eq_of_lt (by omega)
      have h2 : V₁[(r + 2 + 1) % V₁.length]'(Nat.mod_lt _ hPos1) = R[r + 1]'hr :=
        (hGetEq V₁ _ _ _ (by omega) hmod).trans rfl
      rw [h2]; rfl
    have hE1_last : ∀ hk : R.length + 1 < V₁.length,
        edgeOf V₁ (R.length + 1) hk = segment ℝ (R[R.length - 1]'hRL) A := by
      intro hk
      dsimp only [edgeOf]
      have hmod : (R.length + 1 + 1) % V₁.length = 0 := by
        rw [show R.length + 1 + 1 = V₁.length by omega, Nat.mod_self]
      have hfirst : V₁[R.length + 1]'hk = R[R.length - 1]'hRL := by
        change (A :: C :: R)[R.length + 1]'hk = (A :: C :: R)[(R.length - 1) + 2]'(by simp; omega)
        exact hGetEq (A :: C :: R) (R.length + 1) ((R.length - 1) + 2) hk (by simp; omega) (by omega)
      have hsecond : V₁[(R.length + 1 + 1) % V₁.length]'(Nat.mod_lt _ hPos1) = A :=
        (hGetEq V₁ _ _ _ hPos1 hmod).trans rfl
      rw [hfirst, hsecond]
    have hE2_0 : ∀ h0 : 0 < V₂.length, edgeOf V₂ 0 h0 = segment ℝ A B := by
      intro h0
      dsimp only [edgeOf]
      have hmod : (0 + 1) % V₂.length = 1 := Nat.mod_eq_of_lt (by omega)
      have h1 : V₂[(0 + 1) % V₂.length]'(Nat.mod_lt _ h0) = B :=
        (hGetEq V₂ _ _ _ (by omega) hmod).trans rfl
      rw [h1]; rfl
    have hE2_1 : ∀ h1 : 1 < V₂.length, edgeOf V₂ 1 h1 = segment ℝ B C := by
      intro h1
      dsimp only [edgeOf]
      have hmod : (1 + 1) % V₂.length = 2 := Nat.mod_eq_of_lt (by omega)
      have h2 : V₂[(1 + 1) % V₂.length]'(Nat.mod_lt _ hPos2) = C :=
        (hGetEq V₂ _ _ _ (by omega) hmod).trans rfl
      rw [h2]; rfl
    have hVertShift : ∀ (k : ℕ), 1 ≤ k → ∀ (hk1 : k < V₁.length) (hk2 : k + 1 < V₂.length),
        V₂[k + 1]'hk2 = V₁[k]'hk1 := by
      intro k hk_ge hk1 hk2
      cases k with
      | zero => omega
      | succ d => rfl
    have hEdgeShift : ∀ (k : ℕ), 1 ≤ k → ∀ (hk1 : k < V₁.length) (hk2 : k + 1 < V₂.length),
        V₂[(k + 1 + 1) % V₂.length]'(Nat.mod_lt _ hPos2) =
          V₁[(k + 1) % V₁.length]'(Nat.mod_lt _ hPos1) ∧
        edgeOf V₂ (k + 1) hk2 = edgeOf V₁ k hk1 := by
      intro k hk_ge hk1 hk2
      have hEnd : V₂[(k + 1 + 1) % V₂.length]'(Nat.mod_lt _ hPos2) =
          V₁[(k + 1) % V₁.length]'(Nat.mod_lt _ hPos1) := by
        by_cases hlt : k + 1 < V₁.length
        · have hmod1 : (k + 1) % V₁.length = k + 1 := Nat.mod_eq_of_lt hlt
          have hmod2 : (k + 1 + 1) % V₂.length = k + 2 := Nat.mod_eq_of_lt (by omega)
          calc V₂[(k + 1 + 1) % V₂.length]'(Nat.mod_lt _ hPos2)
              = V₂[k + 2]'(by omega) := hGetEq V₂ _ _ _ _ hmod2
            _ = V₁[k + 1]'hlt := hVertShift (k + 1) (by omega) hlt (by omega)
            _ = V₁[(k + 1) % V₁.length]'(Nat.mod_lt _ hPos1) := hGetEq V₁ _ _ hlt _ hmod1.symm
        · have hmod1 : (k + 1) % V₁.length = 0 := by
            rw [show k + 1 = V₁.length by omega, Nat.mod_self]
          have hmod2 : (k + 1 + 1) % V₂.length = 0 := by
            rw [show k + 1 + 1 = V₂.length by omega, Nat.mod_self]
          calc V₂[(k + 1 + 1) % V₂.length]'(Nat.mod_lt _ hPos2)
              = V₂[0]'hPos2 := hGetEq V₂ _ _ _ _ hmod2
            _ = V₁[0]'hPos1 := rfl
            _ = V₁[(k + 1) % V₁.length]'(Nat.mod_lt _ hPos1) := hGetEq V₁ _ _ hPos1 _ hmod1.symm
      refine ⟨hEnd, ?_⟩
      dsimp only [edgeOf]
      rw [hVertShift k hk_ge hk1 hk2, hEnd]
    have hElem : ElementaryTriangleExpand V₁ V₂ := by
      refine ⟨[], A, B, C, R, rfl, rfl, hNonCol, ?_⟩
      rw [hImgEq V₁ h3Len1]
      apply Set.Subset.antisymm
      · rintro x ⟨hxU, hxΔ⟩
        simp only [plEdgeUnion, Set.mem_iUnion] at hxU
        rcases hxU with ⟨i, hxi⟩
        change x ∈ edgeOf V₁ i.val i.isLt at hxi
        by_cases hi0 : i.val = 0
        · have h0 := hE1_0 hPos1
          have heq : edgeOf V₁ i.val i.isLt = edgeOf V₁ 0 hPos1 := by
            dsimp only [edgeOf]
            congr 1
            · exact hGetEq V₁ _ _ i.isLt hPos1 hi0
            · exact hGetEq V₁ _ _ _ _ (by rw [hi0])
          rwa [heq, h0] at hxi
        · by_cases hi1 : i.val = 1
          · have heq : edgeOf V₁ i.val i.isLt = segment ℝ C (R[0]'hR0) := by
              have h1 : 1 < V₁.length := by omega
              calc edgeOf V₁ i.val i.isLt
                  = edgeOf V₁ 1 h1 := by
                      dsimp only [edgeOf]; congr 1
                      · exact hGetEq V₁ _ _ i.isLt h1 hi1
                      · exact hGetEq V₁ _ _ _ _ (by rw [hi1])
                _ = segment ℝ C (R[0]'hR0) := hE1_1 h1
            rw [heq] at hxi
            have hxC : x = C := Set.mem_singleton_iff.mp (hSuccC hR0 ⟨hxi, hxΔ⟩)
            rw [hxC]; exact right_mem_segment ℝ A C
          · by_cases hiL : i.val = R.length + 1
            · have hk : R.length + 1 < V₁.length := by omega
              have heq : edgeOf V₁ i.val i.isLt = segment ℝ (R[R.length - 1]'hRL) A := by
                calc edgeOf V₁ i.val i.isLt
                    = edgeOf V₁ (R.length + 1) hk := by
                        dsimp only [edgeOf]; congr 1
                        · exact hGetEq V₁ _ _ i.isLt hk hiL
                        · exact hGetEq V₁ _ _ _ _ (by rw [hiL])
                  _ = segment ℝ (R[R.length - 1]'hRL) A := hE1_last hk
              rw [heq] at hxi
              have hxA : x = A := Set.mem_singleton_iff.mp (hPredA hRL ⟨hxi, hxΔ⟩)
              rw [hxA]; exact left_mem_segment ℝ A C
            · let r := i.val - 2
              have hr_eq : i.val = r + 2 := by omega
              have hr_lt : r + 1 < R.length := by omega
              have hk : r + 2 < V₁.length := by omega
              have heq : edgeOf V₁ i.val i.isLt =
                  segment ℝ (R[r]'(Nat.lt_of_succ_lt hr_lt)) (R[r + 1]'hr_lt) := by
                calc edgeOf V₁ i.val i.isLt
                    = edgeOf V₁ (r + 2) hk := by
                        dsimp only [edgeOf]; congr 1
                        · exact hGetEq V₁ _ _ i.isLt hk hr_eq
                        · exact hGetEq V₁ _ _ _ _ (by rw [hr_eq])
                  _ = _ := hE1_mid r hr_lt hk
              rw [heq] at hxi
              exact False.elim (Set.disjoint_left.mp (hMidDisj r hr_lt) hxi hxΔ)
      · intro x hx
        refine ⟨?_, hSegAC_sub hx⟩
        simp only [plEdgeUnion, Set.mem_iUnion]
        exact ⟨⟨0, hPos1⟩, by change x ∈ edgeOf V₁ 0 hPos1; rwa [hE1_0 hPos1]⟩
    have hEdgeEq : ∀ (U : List R3) (a b : ℕ) (ha : a < U.length) (hb : b < U.length),
        a = b → edgeOf U a ha = edgeOf U b hb := by
      rintro U a _ ha _ rfl; rfl
    refine ⟨?_, ?_⟩
    · intro hSimp1
      have hSeg1 : SegmentSimple V₁ := (hSimpleIff V₁ h3Len1).mp hSimp1
      rcases hSeg1 with ⟨_, hNe1, hAdj1, hDisj1⟩
      have hSeg2 : SegmentSimple V₂ := by
        refine ⟨h3Len2, ?_, ?_, ?_⟩
        · intro j
          by_cases hj0 : j.val = 0
          · have hmod : (j.val + 1) % V₂.length = 1 := by
              rw [hj0]; exact Nat.mod_eq_of_lt (by omega)
            have h0 : V₂[j.val]'j.isLt = A := (hGetEq V₂ _ _ j.isLt hPos2 hj0).trans rfl
            have h1 : V₂[(j.val + 1) % V₂.length]'(Nat.mod_lt _ hPos2) = B :=
              (hGetEq V₂ _ _ _ (by omega) hmod).trans rfl
            rw [h0, h1]; exact hAB
          · by_cases hj1 : j.val = 1
            · have hmod : (j.val + 1) % V₂.length = 2 := by
                rw [hj1]; exact Nat.mod_eq_of_lt (by omega)
              have h1 : V₂[j.val]'j.isLt = B := (hGetEq V₂ _ _ j.isLt (by omega) hj1).trans rfl
              have h2 : V₂[(j.val + 1) % V₂.length]'(Nat.mod_lt _ hPos2) = C :=
                (hGetEq V₂ _ _ _ (by omega) hmod).trans rfl
              rw [h1, h2]; exact hBC
            · let k := j.val - 1
              have hk_ge : 1 ≤ k := by omega
              have hk1 : k < V₁.length := by omega
              have hj_eq : j.val = k + 1 := by omega
              have h0 : V₂[j.val]'j.isLt = V₁[k]'hk1 :=
                (hGetEq V₂ _ _ j.isLt (by omega) hj_eq).trans (hVertShift k hk_ge hk1 (by omega))
              have h1 : V₂[(j.val + 1) % V₂.length]'(Nat.mod_lt _ hPos2) =
                  V₁[(k + 1) % V₁.length]'(Nat.mod_lt _ hPos1) :=
                (hGetEq V₂ _ _ _ _ (by rw [hj_eq])).trans (hEdgeShift k hk_ge hk1 (by omega)).1
              rw [h0, h1]
              exact hNe1 ⟨k, hk1⟩
        · intro j
          rw [hAdjSeg2 V₂ j]
          change edgeOf V₂ j.val j.isLt ∩ edgeOf V₂ ((j.val + 1) % V₂.length) _ ⊆ _
          by_cases hj0 : j.val = 0
          · have hmod : (j.val + 1) % V₂.length = 1 := by
              rw [hj0]; exact Nat.mod_eq_of_lt (by omega)
            rw [hEdgeEq V₂ j.val 0 j.isLt hPos2 hj0, hE2_0 hPos2,
              hEdgeEq V₂ ((j.val + 1) % V₂.length) 1 _ (by omega) hmod, hE2_1 (by omega)]
            have hv : V₂[(j.val + 1) % V₂.length]'(Nat.mod_lt _ hPos2) = B :=
              (hGetEq V₂ _ _ _ (by omega) hmod).trans rfl
            rw [hv]; exact hAB_BC
          · by_cases hj1 : j.val = 1
            · have hmod : (j.val + 1) % V₂.length = 2 := by
                rw [hj1]; exact Nat.mod_eq_of_lt (by omega)
              rw [hEdgeEq V₂ j.val 1 j.isLt (by omega) hj1, hE2_1 (by omega),
                hEdgeEq V₂ ((j.val + 1) % V₂.length) 2 _ (by omega) hmod,
                (hEdgeShift 1 (le_refl 1) (by omega) (by omega)).2, hE1_1 (by omega)]
              have hv : V₂[(j.val + 1) % V₂.length]'(Nat.mod_lt _ hPos2) = C :=
                (hGetEq V₂ _ _ _ (by omega) hmod).trans rfl
              rw [hv]
              intro x ⟨hxBC, hxCR⟩
              exact hSuccC hR0 ⟨hxCR, hSegBC_sub hxBC⟩
            · by_cases hjL : j.val = R.length + 2
              · have hmod : (j.val + 1) % V₂.length = 0 := by
                  rw [show j.val + 1 = V₂.length by omega, Nat.mod_self]
                rw [hEdgeEq V₂ j.val (R.length + 1 + 1) j.isLt (by omega) (by omega),
                  (hEdgeShift (R.length + 1) (by omega) (by omega) (by omega)).2,
                  hE1_last (by omega),
                  hEdgeEq V₂ ((j.val + 1) % V₂.length) 0 _ hPos2 hmod, hE2_0 hPos2]
                have hv : V₂[(j.val + 1) % V₂.length]'(Nat.mod_lt _ hPos2) = A :=
                  (hGetEq V₂ _ _ _ hPos2 hmod).trans rfl
                rw [hv]
                intro x ⟨hxRA, hxAB⟩
                exact hPredA hRL ⟨hxRA, hSegAB_sub hxAB⟩
              · let k := j.val - 1
                have hk_ge : 1 ≤ k := by omega
                have hk1 : k + 1 < V₁.length := by omega
                have hj_eq : j.val = k + 1 := by omega
                have hmod2 : (j.val + 1) % V₂.length = k + 2 := by
                  rw [hj_eq]; exact Nat.mod_eq_of_lt (by omega)
                have hmod1 : (k + 1) % V₁.length = k + 1 := Nat.mod_eq_of_lt hk1
                rw [hEdgeEq V₂ j.val (k + 1) j.isLt (by omega) hj_eq,
                  (hEdgeShift k hk_ge (by omega) (by omega)).2,
                  hEdgeEq V₂ ((j.val + 1) % V₂.length) (k + 1 + 1) _ (by omega) hmod2,
                  (hEdgeShift (k + 1) (by omega) hk1 (by omega)).2]
                have hv : V₂[(j.val + 1) % V₂.length]'(Nat.mod_lt _ hPos2) =
                    V₁[(k + 1) % V₁.length]'(Nat.mod_lt _ hPos1) :=
                  (hGetEq V₂ _ _ _ _ (by rw [hj_eq])).trans (hEdgeShift k hk_ge (by omega) (by omega)).1
                rw [hv]
                have hadj := hAdj1 ⟨k, by omega⟩
                rw [hAdjSeg2 V₁ ⟨k, by omega⟩] at hadj
                change edgeOf V₁ k _ ∩ edgeOf V₁ ((k + 1) % V₁.length) _ ⊆ _ at hadj
                rwa [hEdgeEq V₁ ((k + 1) % V₁.length) (k + 1) _ hk1 hmod1] at hadj
        · have hOrd : ∀ (i j : Fin V₂.length),
              i.val < j.val →
              (i.val + 1) % V₂.length ≠ j.val →
              (j.val + 1) % V₂.length ≠ i.val →
              Disjoint (edgeOf V₂ i.val i.isLt) (edgeOf V₂ j.val j.isLt) := by
            intro i j hij hi1j hj1i
            have hi2 : i.val + 2 ≤ j.val := by
              rw [Nat.mod_eq_of_lt (by omega)] at hi1j; omega
            have hnot_wrap : ¬ (i.val = 0 ∧ j.val = R.length + 2) := by
              rintro ⟨hi0, hjL⟩
              apply hj1i
              rw [hi0, show j.val + 1 = V₂.length by omega, Nat.mod_self]
            by_cases hi0 : i.val = 0
            · rw [hEdgeEq V₂ i.val 0 i.isLt hPos2 hi0, hE2_0 hPos2]
              have hj_lt : j.val < R.length + 2 := by omega
              by_cases hj2 : j.val = 2
              · rw [hEdgeEq V₂ j.val (1 + 1) j.isLt (by omega) hj2,
                  (hEdgeShift 1 (le_refl 1) (by omega) (by omega)).2, hE1_1 (by omega)]
                rw [Set.disjoint_left]
                intro x hxAB hxCR
                have hxC : x = C := Set.mem_singleton_iff.mp (hSuccC hR0 ⟨hxCR, hSegAB_sub hxAB⟩)
                subst hxC
                exact hC_not_AB hxAB
              · let r := j.val - 3
                have hr_lt : r + 1 < R.length := by omega
                have hj_eq : j.val = (r + 2) + 1 := by omega
                rw [hEdgeEq V₂ j.val ((r + 2) + 1) j.isLt (by omega) hj_eq,
                  (hEdgeShift (r + 2) (by omega) (by omega) (by omega)).2,
                  hE1_mid r hr_lt (by omega)]
                exact Disjoint.mono_left hSegAB_sub (hMidDisj r hr_lt).symm
            · by_cases hi1 : i.val = 1
              · rw [hEdgeEq V₂ i.val 1 i.isLt (by omega) hi1, hE2_1 (by omega)]
                by_cases hjL : j.val = R.length + 2
                · rw [hEdgeEq V₂ j.val ((R.length + 1) + 1) j.isLt (by omega) (by omega),
                    (hEdgeShift (R.length + 1) (by omega) (by omega) (by omega)).2,
                    hE1_last (by omega)]
                  rw [Set.disjoint_left]
                  intro x hxBC hxRA
                  have hxA : x = A := Set.mem_singleton_iff.mp (hPredA hRL ⟨hxRA, hSegBC_sub hxBC⟩)
                  subst hxA
                  exact hA_not_BC hxBC
                · let r := j.val - 3
                  have hr_lt : r + 1 < R.length := by omega
                  have hj_eq : j.val = (r + 2) + 1 := by omega
                  rw [hEdgeEq V₂ j.val ((r + 2) + 1) j.isLt (by omega) hj_eq,
                    (hEdgeShift (r + 2) (by omega) (by omega) (by omega)).2,
                    hE1_mid r hr_lt (by omega)]
                  exact Disjoint.mono_left hSegBC_sub (hMidDisj r hr_lt).symm
              · let k₁ := i.val - 1
                let k₂ := j.val - 1
                have hk₁_ge : 1 ≤ k₁ := by omega
                have hk₂_ge : 1 ≤ k₂ := by omega
                have hk₁_lt : k₁ < V₁.length := by omega
                have hk₂_lt : k₂ < V₁.length := by omega
                rw [hEdgeEq V₂ i.val (k₁ + 1) i.isLt (by omega) (by omega),
                  (hEdgeShift k₁ hk₁_ge hk₁_lt (by omega)).2,
                  hEdgeEq V₂ j.val (k₂ + 1) j.isLt (by omega) (by omega),
                  (hEdgeShift k₂ hk₂_ge hk₂_lt (by omega)).2]
                apply hDisj1 ⟨k₁, hk₁_lt⟩ ⟨k₂, hk₂_lt⟩
                · dsimp; omega
                · dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
                · dsimp
                  by_cases hk₂_end : k₂ + 1 < V₁.length
                  · rw [Nat.mod_eq_of_lt hk₂_end]; omega
                  · rw [show k₂ + 1 = V₁.length by omega, Nat.mod_self]; omega
          intro i j hij hi1j hj1i
          change Disjoint (edgeOf V₂ i.val i.isLt) (edgeOf V₂ j.val j.isLt)
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · exact hOrd i j hlt hi1j hj1i
          · exact (hOrd j i hgt hj1i hi1j).symm
      have hSimp2 : IsSimplePoly V₂ := (hSimpleIff V₂ h3Len2).mpr hSeg2
      exact ⟨hSimp2, ⟨hSimp1, hSimp2, Or.inr (Or.inr (Or.inl hElem))⟩⟩
    · intro hSimp2
      have hSeg2 : SegmentSimple V₂ := (hSimpleIff V₂ h3Len2).mp hSimp2
      rcases hSeg2 with ⟨_, hNe2, hAdj2, hDisj2⟩
      have hSeg1 : SegmentSimple V₁ := by
        refine ⟨h3Len1, ?_, ?_, ?_⟩
        · intro k
          by_cases hk0 : k.val = 0
          · have hmod : (k.val + 1) % V₁.length = 1 := by
              rw [hk0]; exact Nat.mod_eq_of_lt (by omega)
            have h0 : V₁[k.val]'k.isLt = A := (hGetEq V₁ _ _ k.isLt hPos1 hk0).trans rfl
            have h1 : V₁[(k.val + 1) % V₁.length]'(Nat.mod_lt _ hPos1) = C :=
              (hGetEq V₁ _ _ _ (by omega) hmod).trans rfl
            rw [h0, h1]; exact hAC
          · have hk_ge : 1 ≤ k.val := by omega
            have hk2 : k.val + 1 < V₂.length := by omega
            have h0 := (hVertShift k.val hk_ge k.isLt hk2).symm
            have h1 := (hEdgeShift k.val hk_ge k.isLt hk2).1.symm
            rw [h0, h1]
            exact hNe2 ⟨k.val + 1, hk2⟩
        · intro k
          rw [hAdjSeg2 V₁ k]
          change edgeOf V₁ k.val k.isLt ∩ edgeOf V₁ ((k.val + 1) % V₁.length) _ ⊆ _
          by_cases hk0 : k.val = 0
          · have hmod : (k.val + 1) % V₁.length = 1 := by
              rw [hk0]; exact Nat.mod_eq_of_lt (by omega)
            rw [hEdgeEq V₁ k.val 0 k.isLt hPos1 hk0, hE1_0 hPos1,
              hEdgeEq V₁ ((k.val + 1) % V₁.length) 1 _ (by omega) hmod, hE1_1 (by omega)]
            have hv : V₁[(k.val + 1) % V₁.length]'(Nat.mod_lt _ hPos1) = C :=
              (hGetEq V₁ _ _ _ (by omega) hmod).trans rfl
            rw [hv]
            intro x ⟨hxAC, hxCR⟩
            exact hSuccC hR0 ⟨hxCR, hSegAC_sub hxAC⟩
          · by_cases hkL : k.val = R.length + 1
            · have hmod : (k.val + 1) % V₁.length = 0 := by
                rw [show k.val + 1 = V₁.length by omega, Nat.mod_self]
              rw [hEdgeEq V₁ k.val (R.length + 1) k.isLt (by omega) hkL, hE1_last (by omega),
                hEdgeEq V₁ ((k.val + 1) % V₁.length) 0 _ hPos1 hmod, hE1_0 hPos1]
              have hv : V₁[(k.val + 1) % V₁.length]'(Nat.mod_lt _ hPos1) = A :=
                (hGetEq V₁ _ _ _ hPos1 hmod).trans rfl
              rw [hv]
              intro x ⟨hxRA, hxAC⟩
              exact hPredA hRL ⟨hxRA, hSegAC_sub hxAC⟩
            · have hk_ge : 1 ≤ k.val := by omega
              have hk1 : k.val + 1 < V₁.length := by omega
              have hk2 : k.val + 1 < V₂.length := by omega
              have hk3 : k.val + 2 < V₂.length := by omega
              have hmod1 : (k.val + 1) % V₁.length = k.val + 1 := Nat.mod_eq_of_lt hk1
              have hmod2 : (k.val + 1 + 1) % V₂.length = k.val + 2 := Nat.mod_eq_of_lt hk3
              rw [← (hEdgeShift k.val hk_ge k.isLt hk2).2,
                hEdgeEq V₁ ((k.val + 1) % V₁.length) (k.val + 1) _ hk1 hmod1,
                ← (hEdgeShift (k.val + 1) (by omega) hk1 hk3).2]
              have hv : V₁[(k.val + 1) % V₁.length]'(Nat.mod_lt _ hPos1) =
                  V₂[(k.val + 1 + 1) % V₂.length]'(Nat.mod_lt _ hPos2) :=
                (hEdgeShift k.val hk_ge k.isLt hk2).1.symm
              rw [hv]
              have hadj := hAdj2 ⟨k.val + 1, hk2⟩
              rw [hAdjSeg2 V₂ ⟨k.val + 1, hk2⟩] at hadj
              change edgeOf V₂ (k.val + 1) hk2 ∩
                edgeOf V₂ ((k.val + 1 + 1) % V₂.length) _ ⊆ _ at hadj
              rwa [hEdgeEq V₂ ((k.val + 1 + 1) % V₂.length) (k.val + 1 + 1) _ hk3 hmod2] at hadj
        · have hOrd : ∀ (i j : Fin V₁.length),
              i.val < j.val →
              (i.val + 1) % V₁.length ≠ j.val →
              (j.val + 1) % V₁.length ≠ i.val →
              Disjoint (edgeOf V₁ i.val i.isLt) (edgeOf V₁ j.val j.isLt) := by
            intro i j hij hi1j hj1i
            have hi2 : i.val + 2 ≤ j.val := by
              rw [Nat.mod_eq_of_lt (by omega)] at hi1j; omega
            have hnot_wrap : ¬ (i.val = 0 ∧ j.val = R.length + 1) := by
              rintro ⟨hi0, hjL⟩
              apply hj1i
              rw [hi0, show j.val + 1 = V₁.length by omega, Nat.mod_self]
            by_cases hi0 : i.val = 0
            · rw [hEdgeEq V₁ i.val 0 i.isLt hPos1 hi0, hE1_0 hPos1]
              let r := j.val - 2
              have hr_lt : r + 1 < R.length := by omega
              have hj_eq : j.val = r + 2 := by omega
              rw [hEdgeEq V₁ j.val (r + 2) j.isLt (by omega) hj_eq, hE1_mid r hr_lt (by omega)]
              exact Disjoint.mono_left hSegAC_sub (hMidDisj r hr_lt).symm
            · have hi_ge : 1 ≤ i.val := by omega
              have hj_ge : 1 ≤ j.val := by omega
              have hi2_lt : i.val + 1 < V₂.length := by omega
              have hj2_lt : j.val + 1 < V₂.length := by omega
              rw [← (hEdgeShift i.val hi_ge i.isLt hi2_lt).2,
                ← (hEdgeShift j.val hj_ge j.isLt hj2_lt).2]
              apply hDisj2 ⟨i.val + 1, hi2_lt⟩ ⟨j.val + 1, hj2_lt⟩
              · dsimp; omega
              · dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
              · dsimp
                by_cases hj_end : j.val + 1 + 1 < V₂.length
                · rw [Nat.mod_eq_of_lt hj_end]; omega
                · rw [show j.val + 1 + 1 = V₂.length by omega, Nat.mod_self]; omega
          intro i j hij hi1j hj1i
          change Disjoint (edgeOf V₁ i.val i.isLt) (edgeOf V₁ j.val j.isLt)
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · exact hOrd i j hlt hi1j hj1i
          · exact (hOrd j i hgt hj1i hi1j).symm
      have hSimp1 : IsSimplePoly V₁ := (hSimpleIff V₁ h3Len1).mpr hSeg1
      exact ⟨hSimp1, ⟨hSimp2, hSimp1, Or.inr (Or.inr (Or.inr hElem))⟩⟩
  obtain ⟨A, B, C, R, r_V, k_inv, hRLen, hr_V, hNonColZ3, hUnpack, hCases⟩ := hStepRot
  have hr_V_map : r_V ≤ (V.map z3ToR3).length := by simpa using hr_V
  obtain ⟨hSimpRot0, hEqv1_0⟩ := hCyclicRot (V.map z3ToR3) hSimp r_V hr_V_map
  have hMapRotV : (V.map z3ToR3).drop r_V ++ (V.map z3ToR3).take r_V =
      (V.drop r_V ++ V.take r_V).map z3ToR3 := by
    simp only [List.map_append, List.map_drop, List.map_take]
  have hSimpRot : IsSimplePoly ((V.drop r_V ++ V.take r_V).map z3ToR3) :=
    hMapRotV ▸ hSimpRot0
  have hEqv1 : Relation.EqvGen PLDeltaStep (V.map z3ToR3)
      ((V.drop r_V ++ V.take r_V).map z3ToR3) :=
    hMapRotV ▸ hEqv1_0
  have hSegRot : SegmentSimple ((V.drop r_V ++ V.take r_V).map z3ToR3) :=
    (hSimpleIff _ hSimpRot.1).mp hSimpRot
  have hNodupRot : (V.drop r_V ++ V.take r_V).Nodup :=
    List.Nodup.of_map z3ToR3 (hNodupSeg _ hSegRot)
  have hNodupACR : (A :: C :: R).Nodup := by
    rcases hCases with ⟨hEq, _, _⟩ | ⟨hEq, _, _⟩
    · rwa [hEq] at hNodupRot
    · rw [hEq] at hNodupRot
      obtain ⟨hA_not, hBCR⟩ := List.nodup_cons.mp hNodupRot
      exact List.nodup_cons.mpr
        ⟨fun h => hA_not (List.mem_cons_of_mem B h), (List.nodup_cons.mp hBCR).2⟩
  obtain ⟨hZ3SuccC, hZ3PredA, hZ3MidDisj⟩ := hUnpack hNodupACR
  have hNonColR3 : ¬ Collinear ℝ ({z3ToR3 A, z3ToR3 B, z3ToR3 C} : Set R3) :=
    (hPredSound A B C A A hNonColZ3).1
  let R3_list := R.map z3ToR3
  have hR3Len : 1 ≤ R3_list.length := by simpa [R3_list] using hRLen
  have hGetR3 : ∀ (a b : ℕ) (ha : a < R3_list.length) (hb : b < R.length),
      a = b → R3_list[a]'ha = z3ToR3 (R[b]'hb) := by
    rintro a _ ha hb rfl
    simp [R3_list]
  have hSuccCR3 : ∀ h0 : 0 < R3_list.length,
      segment ℝ (z3ToR3 C) (R3_list[0]'h0) ∩
        convexHull ℝ ({z3ToR3 A, z3ToR3 B, z3ToR3 C} : Set R3) ⊆ {z3ToR3 C} := by
    intro h0
    have h0' : 0 < R.length := by simpa [R3_list] using h0
    rw [hGetR3 0 0 h0 h0' rfl,
      (hPredSound A B C C (R[0]'h0') hNonColZ3).2.2 (Or.inr rfl) (hZ3SuccC h0')]
  have hPredAR3 : ∀ hL : R3_list.length - 1 < R3_list.length,
      segment ℝ (R3_list[R3_list.length - 1]'hL) (z3ToR3 A) ∩
        convexHull ℝ ({z3ToR3 A, z3ToR3 B, z3ToR3 C} : Set R3) ⊆ {z3ToR3 A} := by
    intro hL
    have hL' : R.length - 1 < R.length := by omega
    rw [hGetR3 (R3_list.length - 1) (R.length - 1) hL hL' (by simp [R3_list]),
      segment_symm,
      (hPredSound A B C A (R[R.length - 1]'hL') hNonColZ3).2.2 (Or.inl rfl) (hZ3PredA hL')]
  have hMidDisjR3 : ∀ (i : ℕ) (hi : i + 1 < R3_list.length),
      Disjoint (segment ℝ (R3_list[i]'(Nat.lt_of_succ_lt hi)) (R3_list[i + 1]'hi))
        (convexHull ℝ ({z3ToR3 A, z3ToR3 B, z3ToR3 C} : Set R3)) := by
    intro i hi
    have hi' : i + 1 < R.length := by simpa [R3_list] using hi
    rw [hGetR3 i i (Nat.lt_of_succ_lt hi) (Nat.lt_of_succ_lt hi') rfl,
      hGetR3 (i + 1) (i + 1) hi hi' rfl]
    exact (hPredSound A B C (R[i]'(Nat.lt_of_succ_lt hi')) (R[i + 1]'hi') hNonColZ3).2.1
      (hZ3MidDisj i hi')
  have hMoves := hHeadMoves (z3ToR3 A) (z3ToR3 B) (z3ToR3 C) R3_list
      hR3Len hNonColR3 hSuccCR3 hPredAR3 hMidDisjR3
  rcases hCases with ⟨hRotV_eq, hk_inv, hV'_eq⟩ | ⟨hRotV_eq, hk_inv, hV'_eq⟩
  · have hSimp1 : IsSimplePoly (z3ToR3 A :: z3ToR3 C :: R3_list) := by
      simpa [hRotV_eq, R3_list] using hSimpRot
    have hEqv1' : Relation.EqvGen PLDeltaStep (V.map z3ToR3)
        (z3ToR3 A :: z3ToR3 C :: R3_list) := by
      simpa [hRotV_eq, R3_list] using hEqv1
    obtain ⟨hSimp2, hStep12⟩ := hMoves.1 hSimp1
    have hk_map : k_inv ≤ (z3ToR3 A :: z3ToR3 B :: z3ToR3 C :: R3_list).length := by
      simpa [R3_list] using hk_inv
    obtain ⟨hSimpEnd, hEqv2⟩ :=
      hCyclicRot (z3ToR3 A :: z3ToR3 B :: z3ToR3 C :: R3_list) hSimp2 k_inv hk_map
    have hV'_map : V'.map z3ToR3 =
        (z3ToR3 A :: z3ToR3 B :: z3ToR3 C :: R3_list).drop k_inv ++
          (z3ToR3 A :: z3ToR3 B :: z3ToR3 C :: R3_list).take k_inv := by
      rw [hV'_eq]
      simp only [R3_list, List.map_append, List.map_drop, List.map_take, List.map_cons]
    refine ⟨hV'_map.symm ▸ hSimpEnd, ?_⟩
    rw [hV'_map]
    exact Relation.EqvGen.trans _ _ _ hEqv1'
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hStep12) hEqv2)
  · have hSimp2 : IsSimplePoly (z3ToR3 A :: z3ToR3 B :: z3ToR3 C :: R3_list) := by
      simpa [hRotV_eq, R3_list] using hSimpRot
    have hEqv1' : Relation.EqvGen PLDeltaStep (V.map z3ToR3)
        (z3ToR3 A :: z3ToR3 B :: z3ToR3 C :: R3_list) := by
      simpa [hRotV_eq, R3_list] using hEqv1
    obtain ⟨hSimp1, hStep21⟩ := hMoves.2 hSimp2
    have hk_map : k_inv ≤ (z3ToR3 A :: z3ToR3 C :: R3_list).length := by
      simpa [R3_list] using hk_inv
    obtain ⟨hSimpEnd, hEqv2⟩ :=
      hCyclicRot (z3ToR3 A :: z3ToR3 C :: R3_list) hSimp1 k_inv hk_map
    have hV'_map : V'.map z3ToR3 =
        (z3ToR3 A :: z3ToR3 C :: R3_list).drop k_inv ++
          (z3ToR3 A :: z3ToR3 C :: R3_list).take k_inv := by
      rw [hV'_eq]
      simp only [R3_list, List.map_append, List.map_drop, List.map_take, List.map_cons]
    refine ⟨hV'_map.symm ▸ hSimpEnd, ?_⟩
    rw [hV'_map]
    exact Relation.EqvGen.trans _ _ _ hEqv1'
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hStep21) hEqv2)

