import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part129

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cut2eq_punctured_strip_ball_link_conn : ∀ (N₂ : ℕ) (tris₂ : List (CombTri N₂))
      (pFund : Fin N₂ → ℝ × ℝ) (sh₁ sh₂ : CombTri N₂ → ℤ),
      let F₂_std := tris₂.map dTriFinset
      (∀ τ ∈ tris₂, τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1) →
      surf2Verts N₂ F₂_std = Finset.univ →
      (∀ u : Fin N₂,
        -(1 / 8 : ℝ) ≤ (pFund u).1 ∧ (pFund u).1 ≤ 1 / 8 ∧
        -(1 / 2 : ℝ) < (pFund u).2 ∧ (pFund u).2 ≤ 1 / 2) →
      (∀ u₁ u₂ : Fin N₂, ∀ m₁ m₂ : ℤ,
        cut2eAddZ1 (pFund u₁) m₁ = cut2eAddZ1 (pFund u₂) m₂ → u₁ = u₂ ∧ m₁ = m₂) →
      (∀ τ ∈ tris₂,
        let T := cut2eLiftTri2D pFund sh₁ sh₂ τ 0
        |(T.2.1 - T.1).1| < 1 / 8 ∧ |(T.2.1 - T.1).2| < 1 / 3 ∧
        |(T.2.2 - T.1).1| < 1 / 8 ∧ |(T.2.2 - T.1).2| < 1 / 3 ∧
        |(T.2.2 - T.2.1).1| < 1 / 8 ∧ |(T.2.2 - T.2.1).2| < 1 / 3 ∧
        0 < det2D (T.2.1 - T.1) (T.2.2 - T.1)) →
      (∀ τ₁ ∈ tris₂, ∀ k₁ : ℤ, ∀ τ₂ ∈ tris₂, ∀ k₂ : ℤ,
        let T₁ := cut2eLiftTri2D pFund sh₁ sh₂ τ₁ k₁
        let T₂ := cut2eLiftTri2D pFund sh₁ sh₂ τ₂ k₂
        triHull2D T₁ ∩ triHull2D T₂ = convexHull ℝ (tri2Verts T₁ ∩ tri2Verts T₂)) →
      (∀ q : ℝ × ℝ, -(1 / 8 : ℝ) ≤ q.1 ∧ q.1 ≤ 1 / 8 →
        ∃ τ ∈ tris₂, ∃ k : ℤ, q ∈ triHull2D (cut2eLiftTri2D pFund sh₁ sh₂ τ k)) →
      ∀ v : Fin N₂,
        let lkEdges := (F₂_std.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges :=
by
  intro N₂ tris₂ pFund sh₁ sh₂ F₂_std hCornersNe hVertsUniv hFundBounds hLatticeInj hGeom₀ hConf hCov v
    lkEdges lkVerts
  let P_v : ℝ × ℝ := pFund v
  have hPv_add0 : cut2eAddZ1 (pFund v) 0 = P_v := by
    ext <;> simp [cut2eAddZ1, P_v]

  let mStar : CombTri N₂ → ℤ := fun τ =>
    if v = τ.1 then 0 else if v = τ.2.1 then -sh₁ τ else -sh₂ τ
  let fstStar : CombTri N₂ → Fin N₂ := fun τ =>
    if v = τ.1 then τ.2.1 else if v = τ.2.1 then τ.2.2 else τ.1
  let sndStar : CombTri N₂ → Fin N₂ := fun τ =>
    if v = τ.1 then τ.2.2 else if v = τ.2.1 then τ.1 else τ.2.1

  have hSdiffEq : ∀ τ ∈ tris₂, v ∈ dTriFinset τ →
      dTriFinset τ \ {v} = ({fstStar τ, sndStar τ} : Finset (Fin N₂)) := by
    intro τ hτ hv
    obtain ⟨h12, h23, h31⟩ := hCornersNe τ hτ
    simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hv
    by_cases hv1 : v = τ.1
    · subst hv1
      ext x
      simp only [dTriFinset, fstStar, sndStar, ↓reduceIte, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hne⟩
        · exact absurd rfl hne
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), h12.symm⟩
        · exact ⟨Or.inr (Or.inr rfl), h31⟩
    · by_cases hv2 : v = τ.2.1
      · subst hv2
        ext x
        simp only [dTriFinset, fstStar, sndStar, hv1, ↓reduceIte, Finset.mem_sdiff,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hne⟩
          · exact Or.inr rfl
          · exact absurd rfl hne
          · exact Or.inl rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inr rfl), h23.symm⟩
          · exact ⟨Or.inl rfl, h12⟩
      · have hv3 : v = τ.2.2 := by
          rcases hv with rfl | rfl | rfl
          · exact absurd rfl hv1
          · exact absurd rfl hv2
          · rfl
        subst hv3
        ext x
        simp only [dTriFinset, fstStar, sndStar, hv1, hv2, ↓reduceIte, Finset.mem_sdiff,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hne⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd rfl hne
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, h31.symm⟩
          · exact ⟨Or.inr (Or.inl rfl), h23⟩

  have hLkEdgeMem : ∀ τ ∈ tris₂, v ∈ dTriFinset τ → dTriFinset τ \ {v} ∈ lkEdges := by
    intro τ hτ hv
    dsimp only [lkEdges, F₂_std]
    refine List.mem_map.mpr ⟨dTriFinset τ, ?_, rfl⟩
    exact List.mem_filter.mpr ⟨List.mem_map_of_mem hτ, decide_eq_true hv⟩

  have hHasStar : ∃ τ ∈ tris₂, v ∈ dTriFinset τ := by
    have hv_univ : v ∈ (Finset.univ : Finset (Fin N₂)) := Finset.mem_univ v
    rw [← hVertsUniv] at hv_univ
    unfold surf2Verts at hv_univ
    rw [Finset.mem_filter] at hv_univ
    rcases hv_univ.2 with ⟨f, hf, hvf⟩
    rcases List.mem_map.mp hf with ⟨τ, hτ, rfl⟩
    exact ⟨τ, hτ, hvf⟩
  obtain ⟨τ_ref, hτ_ref, hv_ref⟩ := hHasStar
  let u₀ : Fin N₂ := fstStar τ_ref
  have hu₀_lk : u₀ ∈ lkVerts := by
    dsimp only [lkVerts]
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ u₀, dTriFinset τ_ref \ {v}, hLkEdgeMem τ_ref hτ_ref hv_ref, ?_⟩
    rw [hSdiffEq τ_ref hτ_ref hv_ref]
    exact Finset.mem_insert_self _ _

  have hPv_verts : ∀ τ ∈ tris₂, ∀ k : ℤ,
      P_v ∈ tri2Verts (cut2eLiftTri2D pFund sh₁ sh₂ τ k) ↔
        v ∈ dTriFinset τ ∧ k = mStar τ := by
    intro τ hτ k
    obtain ⟨h12, h23, h31⟩ := hCornersNe τ hτ
    constructor
    · intro hmem
      simp only [tri2Verts, cut2eLiftTri2D, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with h1 | h2 | h3
      · rw [← hPv_add0] at h1
        obtain ⟨rfl, hk0⟩ := hLatticeInj v τ.1 0 k h1
        refine ⟨by simp [dTriFinset], ?_⟩
        simp [mStar, hk0.symm]
      · rw [← hPv_add0] at h2
        obtain ⟨rfl, hk0⟩ := hLatticeInj v τ.2.1 0 (sh₁ τ + k) h2
        have hv1 : τ.2.1 ≠ τ.1 := h12.symm
        refine ⟨by simp [dTriFinset], ?_⟩
        simp only [mStar, hv1, ↓reduceIte]
        omega
      · rw [← hPv_add0] at h3
        obtain ⟨rfl, hk0⟩ := hLatticeInj v τ.2.2 0 (sh₂ τ + k) h3
        have hv1 : τ.2.2 ≠ τ.1 := h31
        have hv2 : τ.2.2 ≠ τ.2.1 := h23.symm
        refine ⟨by simp [dTriFinset], ?_⟩
        simp only [mStar, hv1, hv2, ↓reduceIte]
        omega
    · rintro ⟨hv, rfl⟩
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hv
      by_cases hv1 : v = τ.1
      · subst hv1
        simp only [tri2Verts, cut2eLiftTri2D, mStar, ↓reduceIte, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        exact Or.inl hPv_add0.symm
      · by_cases hv2 : v = τ.2.1
        · subst hv2
          simp only [tri2Verts, cut2eLiftTri2D, mStar, hv1, ↓reduceIte, add_neg_cancel,
            Set.mem_insert_iff, Set.mem_singleton_iff]
          exact Or.inr (Or.inl hPv_add0.symm)
        · have hv3 : v = τ.2.2 := by
            rcases hv with rfl | rfl | rfl
            · exact absurd rfl hv1
            · exact absurd rfl hv2
            · rfl
          subst hv3
          simp only [tri2Verts, cut2eLiftTri2D, mStar, hv1, hv2, ↓reduceIte, add_neg_cancel,
            Set.mem_insert_iff, Set.mem_singleton_iff]
          exact Or.inr (Or.inr hPv_add0.symm)

  have hNotInPairHull : ∀ P Y Z : ℝ × ℝ,
      P ∈ convexHull ℝ ({Y, Z} : Set (ℝ × ℝ)) → det2D (P - Y) (Z - Y) = 0 := by
    intro P Y Z hP
    let H : Set (ℝ × ℝ) := {p | det2D (p - Y) (Z - Y) = 0}
    have hSubH : ({Y, Z} : Set (ℝ × ℝ)) ⊆ H := by
      intro p hp
      rcases hp with rfl | rfl
      · change det2D (p - p) (Z - p) = 0
        unfold det2D; simp
      · change det2D (p - Y) (p - Y) = 0
        unfold det2D; ring
    have hConvH : Convex ℝ H := by
      intro x hx y hy a b _ _ hab
      change det2D ((a • x + b • y) - Y) (Z - Y) = 0
      have hx' : det2D (x - Y) (Z - Y) = 0 := hx
      have hy' : det2D (y - Y) (Z - Y) = 0 := hy
      have hb_eq : b = 1 - a := by linarith
      have hId : det2D ((a • x + b • y) - Y) (Z - Y) =
          a * det2D (x - Y) (Z - Y) + (1 - a) * det2D (y - Y) (Z - Y) := by
        rw [hb_eq]
        unfold det2D
        simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [hId, hx', hy']
      ring
    exact convexHull_min hSubH hConvH hP

  have hPin : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
      ∀ X ∈ tri2Verts T, ∀ S : Set (ℝ × ℝ), S ⊆ tri2Verts T →
        X ∈ convexHull ℝ S → X ∈ S := by
    intro T hdet X hX S hSub hHull
    by_contra hNot
    simp only [tri2Verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hX
    rcases hX with rfl | rfl | rfl
    · have hSubPair : S ⊆ ({T.2.1, T.2.2} : Set (ℝ × ℝ)) := by
        intro q hq
        have hqT := hSub hq
        simp only [tri2Verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hqT ⊢
        rcases hqT with h1 | h2 | h3
        · rw [h1] at hq; exact absurd hq hNot
        · exact Or.inl h2
        · exact Or.inr h3
      have h0 := hNotInPairHull T.1 T.2.1 T.2.2 (convexHull_mono hSubPair hHull)
      have hRel : det2D (T.1 - T.2.1) (T.2.2 - T.2.1) = -det2D (T.2.1 - T.1) (T.2.2 - T.1) := by
        unfold det2D; simp; ring
      linarith
    · have hSubPair : S ⊆ ({T.1, T.2.2} : Set (ℝ × ℝ)) := by
        intro q hq
        have hqT := hSub hq
        simp only [tri2Verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hqT ⊢
        rcases hqT with h1 | h2 | h3
        · exact Or.inl h1
        · rw [h2] at hq; exact absurd hq hNot
        · exact Or.inr h3
      have h0 := hNotInPairHull T.2.1 T.1 T.2.2 (convexHull_mono hSubPair hHull)
      linarith
    · have hSubPair : S ⊆ ({T.1, T.2.1} : Set (ℝ × ℝ)) := by
        intro q hq
        have hqT := hSub hq
        simp only [tri2Verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hqT ⊢
        rcases hqT with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr h2
        · rw [h3] at hq; exact absurd hq hNot
      have h0 := hNotInPairHull T.2.2 T.1 T.2.1 (convexHull_mono hSubPair hHull)
      have hRel : det2D (T.2.2 - T.1) (T.2.1 - T.1) = -det2D (T.2.1 - T.1) (T.2.2 - T.1) := by
        unfold det2D; simp; ring
      linarith

  let L_star : CombTri N₂ → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := fun τ =>
    cut2eLiftTri2D pFund sh₁ sh₂ τ (mStar τ)
  let L_ref := L_star τ_ref
  have hDet_ref : 0 < det2D (L_ref.2.1 - L_ref.1) (L_ref.2.2 - L_ref.1) := by
    have hG := (hGeom₀ τ_ref hτ_ref).2.2.2.2.2.2
    have hd1 : L_ref.2.1 - L_ref.1 =
        (cut2eLiftTri2D pFund sh₁ sh₂ τ_ref 0).2.1 -
          (cut2eLiftTri2D pFund sh₁ sh₂ τ_ref 0).1 := by
      ext
      · simp [L_ref, L_star, cut2eLiftTri2D, cut2eAddZ1]
      · dsimp [L_ref, L_star, cut2eLiftTri2D, cut2eAddZ1]; push_cast; ring
    have hd2 : L_ref.2.2 - L_ref.1 =
        (cut2eLiftTri2D pFund sh₁ sh₂ τ_ref 0).2.2 -
          (cut2eLiftTri2D pFund sh₁ sh₂ τ_ref 0).1 := by
      ext
      · simp [L_ref, L_star, cut2eLiftTri2D, cut2eAddZ1]
      · dsimp [L_ref, L_star, cut2eLiftTri2D, cut2eAddZ1]; push_cast; ring
    rw [hd1, hd2]
    exact hG
  have hPv_Lref_v : P_v ∈ tri2Verts L_ref :=
    (hPv_verts τ_ref hτ_ref (mStar τ_ref)).mpr ⟨hv_ref, rfl⟩
  have hPv_Lref_hull : P_v ∈ triHull2D L_ref :=
    subset_convexHull ℝ _ hPv_Lref_v

  have hClosedHull : ∀ T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ), IsClosed (triHull2D T) := by
    intro T
    unfold triHull2D
    have hFin : ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)).Finite :=
      (((Set.finite_singleton T.2.2).insert T.2.1).insert T.1)
    exact (hFin.isCompact_convexHull ℝ).isClosed

  have hClosedUnion : ∀ {α : Type} (L : List α)
      (g : α → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      IsClosed {q : ℝ × ℝ | ∃ x ∈ L, q ∈ triHull2D (g x)} := by
    intro α L g
    induction L with
    | nil =>
      convert isClosed_empty
      simp
    | cons a rest ih =>
      have hEq : {q : ℝ × ℝ | ∃ x ∈ a :: rest, q ∈ triHull2D (g x)} =
          triHull2D (g a) ∪ {q : ℝ × ℝ | ∃ x ∈ rest, q ∈ triHull2D (g x)} := by
        ext q
        simp [or_and_right, exists_or]
      rw [hEq]
      exact (hClosedHull (g a)).union ih

  have hHeightBand : ∀ τ ∈ tris₂, ∀ k : ℤ, ∀ q ∈ triHull2D (cut2eLiftTri2D pFund sh₁ sh₂ τ k),
      -(5 / 6 : ℝ) + (k : ℝ) ≤ q.2 ∧ q.2 ≤ 5 / 6 + (k : ℝ) := by
    intro τ hτ k q hq
    let T₀ := cut2eLiftTri2D pFund sh₁ sh₂ τ 0
    let T_k := cut2eLiftTri2D pFund sh₁ sh₂ τ k
    have hFB := hFundBounds τ.1
    have hG := hGeom₀ τ hτ
    have hd1 := abs_lt.mp hG.2.1
    have hd2 := abs_lt.mp hG.2.2.2.1
    have hT0_1 : T₀.1.2 = (pFund τ.1).2 := by simp [T₀, cut2eLiftTri2D, cut2eAddZ1]
    let Band : Set (ℝ × ℝ) := {p | -(5 / 6 : ℝ) + (k : ℝ) ≤ p.2 ∧ p.2 ≤ 5 / 6 + (k : ℝ)}
    have hSubBand : ({T_k.1, T_k.2.1, T_k.2.2} : Set (ℝ × ℝ)) ⊆ Band := by
      rintro p (rfl | rfl | rfl)
      · change -(5 / 6 : ℝ) + (k : ℝ) ≤ T_k.1.2 ∧ T_k.1.2 ≤ 5 / 6 + (k : ℝ)
        have heq : T_k.1.2 = (pFund τ.1).2 + (k : ℝ) := by simp [T_k, cut2eLiftTri2D, cut2eAddZ1]
        rw [heq]; constructor <;> linarith [hFB.2.2.1, hFB.2.2.2]
      · change -(5 / 6 : ℝ) + (k : ℝ) ≤ T_k.2.1.2 ∧ T_k.2.1.2 ≤ 5 / 6 + (k : ℝ)
        have heq : T_k.2.1.2 = T₀.2.1.2 + (k : ℝ) := by
          dsimp [T_k, T₀, cut2eLiftTri2D, cut2eAddZ1]; push_cast; ring
        have hsub : (T₀.2.1 - T₀.1).2 = T₀.2.1.2 - (pFund τ.1).2 := by simp [hT0_1]
        rw [heq]; rw [hsub] at hd1
        constructor <;> linarith [hFB.2.2.1, hFB.2.2.2, hd1.1, hd1.2]
      · change -(5 / 6 : ℝ) + (k : ℝ) ≤ T_k.2.2.2 ∧ T_k.2.2.2 ≤ 5 / 6 + (k : ℝ)
        have heq : T_k.2.2.2 = T₀.2.2.2 + (k : ℝ) := by
          dsimp [T_k, T₀, cut2eLiftTri2D, cut2eAddZ1]; push_cast; ring
        have hsub : (T₀.2.2 - T₀.1).2 = T₀.2.2.2 - (pFund τ.1).2 := by simp [hT0_1]
        rw [heq]; rw [hsub] at hd2
        constructor <;> linarith [hFB.2.2.1, hFB.2.2.2, hd2.1, hd2.2]
    have hConvBand : Convex ℝ Band := by
      intro x hx y hy a b ha hb hab
      have hb_eq : b = 1 - a := by linarith
      change -(5 / 6 : ℝ) + (k : ℝ) ≤ a * x.2 + b * y.2 ∧ a * x.2 + b * y.2 ≤ 5 / 6 + (k : ℝ)
      rw [hb_eq]
      constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
    exact convexHull_min hSubBand hConvBand hq

  have hMemBall : ∀ (P q : ℝ × ℝ) (r : ℝ),
      q ∈ Metric.ball P r ↔ |q.1 - P.1| < r ∧ |q.2 - P.2| < r := by
    intro P q r
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]

  let nearPairs : List (CombTri N₂ × ℤ) :=
    tris₂.flatMap (fun τ => ([(-1 : ℤ), 0, 1] : List ℤ).map (fun k => (τ, k)))
  let avoidPairs : List (CombTri N₂ × ℤ) :=
    nearPairs.filter (fun tk =>
      @decide (P_v ∉ triHull2D (cut2eLiftTri2D pFund sh₁ sh₂ tk.1 tk.2))
        (Classical.propDecidable _))
  let K_avoid : Set (ℝ × ℝ) :=
    {q | ∃ tk ∈ avoidPairs, q ∈ triHull2D (cut2eLiftTri2D pFund sh₁ sh₂ tk.1 tk.2)}
  have hClosed_avoid : IsClosed K_avoid :=
    hClosedUnion avoidPairs (fun tk => cut2eLiftTri2D pFund sh₁ sh₂ tk.1 tk.2)
  have hPv_not_avoid : P_v ∈ K_avoidᶜ := by
    rintro ⟨tk, htk, hPv_in⟩
    have hdec := (List.mem_filter.mp htk).2
    exact (@of_decide_eq_true _ (Classical.propDecidable _) hdec) hPv_in
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ :=
    Metric.isOpen_iff.mp hClosed_avoid.isOpen_compl P_v hPv_not_avoid
  let r_base : ℝ := min r₀ (1 / 4)
  have hr_base_pos : 0 < r_base := lt_min hr₀_pos (by norm_num)
  have hr_base_r0 : r_base ≤ r₀ := min_le_left _ _
  have hr_base_14 : r_base ≤ 1 / 4 := min_le_right _ _

  have hStarIso : ∀ q : ℝ × ℝ, q ∈ Metric.ball P_v r_base →
      -(1 / 8 : ℝ) ≤ q.1 ∧ q.1 ≤ 1 / 8 →
      ∃ τ ∈ tris₂, v ∈ dTriFinset τ ∧ q ∈ triHull2D (L_star τ) := by
    intro q hq_ball hq_strip
    obtain ⟨τ, hτ, k, hq_hull⟩ := hCov q hq_strip
    have hq_y := abs_lt.mp ((hMemBall P_v q r_base).mp hq_ball).2
    have hPv_b := hFundBounds v
    have hBand := hHeightBand τ hτ k q hq_hull
    have hk_lo_r : ((-2 : ℤ) : ℝ) < (k : ℝ) := by
      push_cast; linarith [hq_y.1, hPv_b.2.2.1, hBand.2, hr_base_14]
    have hk_hi_r : (k : ℝ) < ((2 : ℤ) : ℝ) := by
      push_cast; linarith [hq_y.2, hPv_b.2.2.2, hBand.1, hr_base_14]
    have hk_lo : (-2 : ℤ) < k := by exact_mod_cast hk_lo_r
    have hk_hi : k < (2 : ℤ) := by exact_mod_cast hk_hi_r
    have hk_mem : k ∈ ([(-1 : ℤ), 0, 1] : List ℤ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    have htk_near : (τ, k) ∈ nearPairs :=
      List.mem_flatMap.mpr ⟨τ, hτ, List.mem_map.mpr ⟨k, hk_mem, rfl⟩⟩
    have hq_not_avoid : q ∉ K_avoid :=
      hr₀_sub (Metric.ball_subset_ball hr_base_r0 hq_ball)
    have hPv_in_hull : P_v ∈ triHull2D (cut2eLiftTri2D pFund sh₁ sh₂ τ k) := by
      by_contra hNot
      apply hq_not_avoid
      refine ⟨(τ, k), List.mem_filter.mpr ⟨htk_near, ?_⟩, hq_hull⟩
      exact @decide_eq_true _ (Classical.propDecidable _) hNot
    have hInter : P_v ∈ triHull2D (cut2eLiftTri2D pFund sh₁ sh₂ τ k) ∩ triHull2D L_ref :=
      ⟨hPv_in_hull, hPv_Lref_hull⟩
    rw [hConf τ hτ k τ_ref hτ_ref (mStar τ_ref)] at hInter
    have hPv_inter : P_v ∈ tri2Verts (cut2eLiftTri2D pFund sh₁ sh₂ τ k) ∩ tri2Verts L_ref :=
      hPin L_ref hDet_ref P_v hPv_Lref_v _ Set.inter_subset_right hInter
    obtain ⟨hv_in_τ, hk_eq⟩ := (hPv_verts τ hτ k).mp hPv_inter.1
    subst hk_eq
    exact ⟨τ, hτ, hv_in_τ, hq_hull⟩

  let S_strip : Set (ℝ × ℝ) := {q : ℝ × ℝ | -(1 / 8 : ℝ) ≤ q.1 ∧ q.1 ≤ 1 / 8}
  have hConvStrip : Convex ℝ S_strip := by
    intro x hx y hy a b ha hb hab
    have hb_eq : b = 1 - a := by linarith
    change -(1 / 8 : ℝ) ≤ a * x.1 + b * y.1 ∧ a * x.1 + b * y.1 ≤ 1 / 8
    rw [hb_eq]
    constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
  have hPv_strip : P_v ∈ S_strip := ⟨(hFundBounds v).1, (hFundBounds v).2.1⟩

  let r_star : ℝ :=
    if P_v.1 = 1 / 8 then min r_base (1 / 8)
    else min r_base (min (1 / 8) (1 / 8 - P_v.1))
  let σ : ℝ := if P_v.1 = 1 / 8 then -1 else 1
  have hr_star_props : 0 < r_star ∧ r_star ≤ r_base ∧ r_star ≤ 1 / 8 ∧
      (P_v.1 ≠ 1 / 8 → r_star ≤ 1 / 8 - P_v.1) := by
    by_cases hE : P_v.1 = 1 / 8
    · simp only [r_star, hE, ↓reduceIte]
      exact ⟨lt_min hr_base_pos (by norm_num), min_le_left _ _, min_le_right _ _,
        fun h => absurd rfl h⟩
    · simp only [r_star, hE, ↓reduceIte]
      have hlt : P_v.1 < 1 / 8 := lt_of_le_of_ne hPv_strip.2 hE
      refine ⟨lt_min hr_base_pos (lt_min (by norm_num) (by linarith)), min_le_left _ _,
        le_trans (min_le_right _ _) (min_le_left _ _),
        fun _ => le_trans (min_le_right _ _) (min_le_right _ _)⟩
  obtain ⟨hr_star_pos, hr_star_le, hr_star_18, hr_star_east⟩ := hr_star_props

  let B_P : Set (ℝ × ℝ) := Metric.ball P_v r_star ∩ S_strip
  let U_star : Set (ℝ × ℝ) := B_P \ {P_v}
  have hConvB : Convex ℝ B_P := (convex_ball P_v r_star).inter hConvStrip

  let p_ref : ℝ × ℝ := (P_v.1 + σ * (r_star / 2), P_v.2 + r_star / 2)
  have hPref_props : p_ref ∈ B_P ∧ p_ref.1 ≠ P_v.1 ∧ p_ref.2 ≠ P_v.2 ∧ p_ref ∈ U_star := by
    have h1 : |p_ref.1 - P_v.1| < r_star ∧ p_ref ∈ S_strip ∧ p_ref.1 ≠ P_v.1 := by
      by_cases hE : P_v.1 = 1 / 8
      · simp only [p_ref, σ, hE, ↓reduceIte]
        refine ⟨abs_lt.mpr ⟨by linarith, by linarith⟩,
          ⟨by change -(1 / 8 : ℝ) ≤ 1 / 8 + -1 * (r_star / 2); linarith,
           by change 1 / 8 + -1 * (r_star / 2) ≤ (1 / 8 : ℝ); linarith⟩,
          by linarith⟩
      · have hle := hr_star_east hE
        simp only [p_ref, σ, hE, ↓reduceIte]
        refine ⟨abs_lt.mpr ⟨by linarith, by linarith⟩,
          ⟨by change -(1 / 8 : ℝ) ≤ P_v.1 + 1 * (r_star / 2); linarith [hPv_strip.1],
           by change P_v.1 + 1 * (r_star / 2) ≤ (1 / 8 : ℝ); linarith⟩,
          by linarith⟩
    have h2 : |p_ref.2 - P_v.2| < r_star := by
      dsimp only [p_ref]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have h2_ne : p_ref.2 ≠ P_v.2 := by
      dsimp only [p_ref]; linarith
    have hpB : p_ref ∈ B_P := ⟨(hMemBall P_v p_ref r_star).mpr ⟨h1.1, h2⟩, h1.2.1⟩
    have hpNe : p_ref ≠ P_v := fun h => h2_ne (congrArg Prod.snd h)
    exact ⟨hpB, h1.2.2, h2_ne, hpB, hpNe⟩
  obtain ⟨hPrefB, hPref1_ne, hPref2_ne, _⟩ := hPref_props

  have hSeg1 : ∀ A B z : ℝ × ℝ, A.1 = B.1 → z ∈ segment ℝ A B → z.1 = A.1 := by
    intro A B z hAB hz
    rw [segment_eq_image] at hz
    rcases hz with ⟨θ, _, rfl⟩
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, ← hAB]
    ring

  have hSeg2 : ∀ A B z : ℝ × ℝ, A.2 = B.2 → z ∈ segment ℝ A B → z.2 = A.2 := by
    intro A B z hAB hz
    rw [segment_eq_image] at hz
    rcases hz with ⟨θ, _, rfl⟩
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, ← hAB]
    ring

  have hConnToRef : ∀ p ∈ U_star, ∃ C_p : Set (ℝ × ℝ),
      IsPreconnected C_p ∧ C_p ⊆ U_star ∧ p ∈ C_p ∧ p_ref ∈ C_p := by
    rintro p ⟨⟨hp_ball, hp_strip⟩, hp_ne⟩
    have hp_b := (hMemBall P_v p r_star).mp hp_ball
    have hpB : p ∈ B_P := ⟨hp_ball, hp_strip⟩
    by_cases h1 : p.1 ≠ P_v.1
    · let m_pt : ℝ × ℝ := (p.1, P_v.2 + r_star / 2)
      have hmB : m_pt ∈ B_P := by
        refine ⟨(hMemBall P_v m_pt r_star).mpr ⟨hp_b.1, ?_⟩, hp_strip⟩
        dsimp only [m_pt]
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      refine ⟨segment ℝ p m_pt ∪ segment ℝ m_pt p_ref,
        (convex_segment p m_pt).isPreconnected.union m_pt
          (right_mem_segment ℝ p m_pt) (left_mem_segment ℝ m_pt p_ref)
          (convex_segment m_pt p_ref).isPreconnected,
        ?_, Or.inl (left_mem_segment ℝ p m_pt), Or.inr (right_mem_segment ℝ m_pt p_ref)⟩
      rintro z (hz1 | hz2)
      · refine ⟨hConvB.segment_subset hpB hmB hz1, fun hEq => ?_⟩
        have hz_c := hSeg1 p m_pt z rfl hz1
        rw [hEq] at hz_c
        exact h1 hz_c.symm
      · refine ⟨hConvB.segment_subset hmB hPrefB hz2, fun hEq => ?_⟩
        have hz_c := hSeg2 m_pt p_ref z rfl hz2
        rw [hEq] at hz_c
        exact hPref2_ne hz_c.symm
    · rw [not_ne_iff] at h1
      have hp2_ne : p.2 ≠ P_v.2 := fun h2 => hp_ne (Prod.ext h1 h2)
      let m_pt : ℝ × ℝ := (p_ref.1, p.2)
      have hmB : m_pt ∈ B_P := by
        have hpr_b := (hMemBall P_v p_ref r_star).mp hPrefB.1
        exact ⟨(hMemBall P_v m_pt r_star).mpr ⟨hpr_b.1, hp_b.2⟩, hPrefB.2⟩
      refine ⟨segment ℝ p m_pt ∪ segment ℝ m_pt p_ref,
        (convex_segment p m_pt).isPreconnected.union m_pt
          (right_mem_segment ℝ p m_pt) (left_mem_segment ℝ m_pt p_ref)
          (convex_segment m_pt p_ref).isPreconnected,
        ?_, Or.inl (left_mem_segment ℝ p m_pt), Or.inr (right_mem_segment ℝ m_pt p_ref)⟩
      rintro z (hz1 | hz2)
      · refine ⟨hConvB.segment_subset hpB hmB hz1, fun hEq => ?_⟩
        have hz_c := hSeg2 p m_pt z rfl hz1
        rw [hEq] at hz_c
        exact hp2_ne hz_c.symm
      · refine ⟨hConvB.segment_subset hmB hPrefB hz2, fun hEq => ?_⟩
        have hz_c := hSeg1 m_pt p_ref z rfl hz2
        rw [hEq] at hz_c
        exact hPref1_ne hz_c.symm

  have hPreU : IsPreconnected U_star := by
    intro O₁ O₂ hO₁ hO₂ hSub ⟨x, hxU, hxO₁⟩ ⟨y, hyU, hyO₂⟩
    obtain ⟨Cx, hPre_x, hSub_x, hxC, hRef_x⟩ := hConnToRef x hxU
    obtain ⟨Cy, hPre_y, hSub_y, hyC, hRef_y⟩ := hConnToRef y hyU
    have hPre_xy : IsPreconnected (Cx ∪ Cy) := hPre_x.union p_ref hRef_x hRef_y hPre_y
    have hSub_xy : Cx ∪ Cy ⊆ U_star := Set.union_subset hSub_x hSub_y
    obtain ⟨z, hzC, hzO⟩ := hPre_xy O₁ O₂ hO₁ hO₂ (Set.Subset.trans hSub_xy hSub)
      ⟨x, Or.inl hxC, hxO₁⟩ ⟨y, Or.inr hyC, hyO₂⟩
    exact ⟨z, hSub_xy hzC, hzO⟩

  have hEntryRay : ∀ τ ∈ tris₂, v ∈ dTriFinset τ →
      ∃ q ∈ U_star, q ∈ triHull2D (L_star τ) := by
    intro τ hτ hv
    have hPv_L : P_v ∈ tri2Verts (L_star τ) :=
      (hPv_verts τ hτ (mStar τ)).mpr ⟨hv, rfl⟩
    have hSubStrip : ∀ q ∈ tri2Verts (L_star τ), q ∈ S_strip := by
      rintro q (rfl | rfl | rfl)
      · exact ⟨(hFundBounds τ.1).1, (hFundBounds τ.1).2.1⟩
      · exact ⟨(hFundBounds τ.2.1).1, (hFundBounds τ.2.1).2.1⟩
      · exact ⟨(hFundBounds τ.2.2).1, (hFundBounds τ.2.2).2.1⟩
    have hExQ : ∃ Q ∈ tri2Verts (L_star τ), Q ≠ P_v := by
      obtain ⟨h12, _, _⟩ := hCornersNe τ hτ
      by_cases hv1 : v = τ.1
      · refine ⟨(L_star τ).2.1, Or.inr (Or.inl rfl), fun hEq => ?_⟩
        rw [← hPv_add0] at hEq
        obtain ⟨hu_eq, _⟩ := hLatticeInj τ.2.1 v (sh₁ τ + mStar τ) 0 hEq
        exact h12 (hv1.symm.trans hu_eq.symm)
      · refine ⟨(L_star τ).1, Or.inl rfl, fun hEq => ?_⟩
        rw [← hPv_add0] at hEq
        obtain ⟨hu_eq, _⟩ := hLatticeInj τ.1 v (mStar τ) 0 hEq
        exact hv1 hu_eq.symm
    obtain ⟨Q, hQ_L, hQ_ne⟩ := hExQ
    let d : ℝ := dist Q P_v
    have hd_pos : 0 < d := dist_pos.mpr hQ_ne
    have hd_ne : d ≠ 0 := ne_of_gt hd_pos
    let t : ℝ := min (1 / 2) (r_star / (2 * d))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hr_star_pos (by linarith))
    have ht_le12 : t ≤ 1 / 2 := min_le_left _ _
    have ht_le_div : t ≤ r_star / (2 * d) := min_le_right _ _
    let q_ray : ℝ × ℝ := (1 - t) • P_v + t • Q
    have hq_hull : q_ray ∈ triHull2D (L_star τ) :=
      (convex_convexHull ℝ _) (subset_convexHull ℝ _ hPv_L) (subset_convexHull ℝ _ hQ_L)
        (by linarith) (le_of_lt ht_pos) (by ring)
    have hq_strip : q_ray ∈ S_strip :=
      hConvStrip hPv_strip (hSubStrip Q hQ_L) (by linarith) (le_of_lt ht_pos) (by ring)
    have hDiff : q_ray - P_v = t • (Q - P_v) := by
      ext <;> simp [q_ray] <;> ring
    have hq_ball : q_ray ∈ Metric.ball P_v r_star := by
      rw [Metric.mem_ball, dist_eq_norm, hDiff, norm_smul,
        Real.norm_of_nonneg (le_of_lt ht_pos), ← dist_eq_norm]
      have hmul : t * d ≤ (r_star / (2 * d)) * d :=
        mul_le_mul_of_nonneg_right ht_le_div (le_of_lt hd_pos)
      have hcancel : (r_star / (2 * d)) * d = r_star / 2 := by
        field_simp [hd_ne]
      linarith
    have hq_ne : q_ray ≠ P_v := by
      intro hEq
      have hZero : t • (Q - P_v) = 0 := by rw [← hDiff, hEq, sub_self]
      rcases smul_eq_zero.mp hZero with ht0 | hsub0
      · linarith
      · exact hQ_ne (sub_eq_zero.mp hsub0)
    exact ⟨q_ray, ⟨⟨hq_ball, hq_strip⟩, hq_ne⟩, hq_hull⟩

  have hStarVertDichot : ∀ τ ∈ tris₂, v ∈ dTriFinset τ →
      ∀ q ∈ tri2Verts (L_star τ),
        q = P_v ∨ ∃ u ∈ dTriFinset τ \ {v}, ∃ m : ℤ, q = cut2eAddZ1 (pFund u) m := by
    intro τ hτ _ q hq
    obtain ⟨h12, h23, h31⟩ := hCornersNe τ hτ
    simp only [tri2Verts, L_star, cut2eLiftTri2D, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl
    · by_cases hv1 : v = τ.1
      · subst hv1
        left
        simp [mStar, hPv_add0]
      · right
        refine ⟨τ.1, ?_, mStar τ, rfl⟩
        simp [dTriFinset, Ne.symm hv1]
    · by_cases hv2 : v = τ.2.1
      · subst hv2
        left
        have hv1 : τ.2.1 ≠ τ.1 := h12.symm
        simp [mStar, hv1, hPv_add0]
      · right
        refine ⟨τ.2.1, ?_, sh₁ τ + mStar τ, rfl⟩
        simp [dTriFinset, Ne.symm hv2]
    · by_cases hv3 : v = τ.2.2
      · subst hv3
        left
        have hv1 : τ.2.2 ≠ τ.1 := h31
        have hv2 : τ.2.2 ≠ τ.2.1 := h23.symm
        simp [mStar, hv1, hv2, hPv_add0]
      · right
        refine ⟨τ.2.2, ?_, sh₂ τ + mStar τ, rfl⟩
        simp [dTriFinset, Ne.symm hv3]

  have hStarDisj : ∀ τ₁ ∈ tris₂, v ∈ dTriFinset τ₁ →
      ∀ τ₂ ∈ tris₂, v ∈ dTriFinset τ₂ →
      Disjoint (dTriFinset τ₁ \ {v}) (dTriFinset τ₂ \ {v}) →
      triHull2D (L_star τ₁) ∩ triHull2D (L_star τ₂) ⊆ {P_v} := by
    intro τ₁ hτ₁ hv₁ τ₂ hτ₂ hv₂ hDisj
    have hSubV : tri2Verts (L_star τ₁) ∩ tri2Verts (L_star τ₂) ⊆ ({P_v} : Set (ℝ × ℝ)) := by
      rintro q ⟨hq1, hq2⟩
      rcases hStarVertDichot τ₁ hτ₁ hv₁ q hq1 with rfl | ⟨u₁, hu₁, m₁, hEq1⟩
      · exact rfl
      · rcases hStarVertDichot τ₂ hτ₂ hv₂ q hq2 with rfl | ⟨u₂, hu₂, m₂, hEq2⟩
        · exact rfl
        · obtain ⟨rfl, _⟩ := hLatticeInj u₁ u₂ m₁ m₂ (hEq1.symm.trans hEq2)
          exact absurd hu₂ (Finset.disjoint_left.mp hDisj hu₁)
    rw [hConf τ₁ hτ₁ (mStar τ₁) τ₂ hτ₂ (mStar τ₂)]
    exact Set.Subset.trans (convexHull_mono hSubV) (le_of_eq (convexHull_singleton P_v))

  let lkAdj : Fin N₂ → Fin N₂ → Prop := fun a b => ∃ c ∈ lkEdges, a ∈ c ∧ b ∈ c
  have hSymmRTG : ∀ {a b : Fin N₂},
      Relation.ReflTransGen lkAdj a b → Relation.ReflTransGen lkAdj b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      rcases hbc with ⟨c, hc, hb, h_c⟩
      exact Relation.ReflTransGen.head ⟨c, hc, h_c, hb⟩ ih

  let R_lk : Set (Fin N₂) := {u | Relation.ReflTransGen lkAdj u₀ u}
  have hu₀_R : u₀ ∈ R_lk := Relation.ReflTransGen.refl

  have hPairR : ∀ τ ∈ tris₂, v ∈ dTriFinset τ →
      (fstStar τ ∈ R_lk → ∀ u ∈ dTriFinset τ \ {v}, u ∈ R_lk) ∧
      (fstStar τ ∉ R_lk → ∀ u ∈ dTriFinset τ \ {v}, u ∉ R_lk) := by
    intro τ hτ hv
    have hMemE := hLkEdgeMem τ hτ hv
    rw [hSdiffEq τ hτ hv] at hMemE ⊢
    constructor
    · intro hF u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact hF
      · exact Relation.ReflTransGen.tail hF
          ⟨{fstStar τ, sndStar τ}, hMemE, Finset.mem_insert_self _ _,
            Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    · intro hNF u hu hIn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact hNF hIn
      · exact hNF (Relation.ReflTransGen.tail hIn
          ⟨{fstStar τ, sndStar τ}, hMemE,
            Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
            Finset.mem_insert_self _ _⟩)

  let T_star : List (CombTri N₂) := tris₂.filter (fun τ => decide (v ∈ dTriFinset τ))
  let T_in : List (CombTri N₂) :=
    T_star.filter (fun τ => @decide (fstStar τ ∈ R_lk) (Classical.propDecidable _))
  let T_out : List (CombTri N₂) :=
    T_star.filter (fun τ => @decide (fstStar τ ∉ R_lk) (Classical.propDecidable _))
  let K_in : Set (ℝ × ℝ) := {q | ∃ τ ∈ T_in, q ∈ triHull2D (L_star τ)}
  let K_out : Set (ℝ × ℝ) := {q | ∃ τ ∈ T_out, q ∈ triHull2D (L_star τ)}

  have hClosed_in : IsClosed K_in := hClosedUnion T_in L_star
  have hClosed_out : IsClosed K_out := hClosedUnion T_out L_star

  have hCovU : ∀ q ∈ U_star, q ∈ K_in ∨ q ∈ K_out := by
    rintro q ⟨⟨hq_ball, hq_strip⟩, _⟩
    obtain ⟨τ, hτ, hv, hq_hull⟩ :=
      hStarIso q (Metric.ball_subset_ball hr_star_le hq_ball) hq_strip
    have hτ_star : τ ∈ T_star := List.mem_filter.mpr ⟨hτ, decide_eq_true hv⟩
    by_cases hR : fstStar τ ∈ R_lk
    · exact Or.inl ⟨τ, List.mem_filter.mpr
        ⟨hτ_star, @decide_eq_true _ (Classical.propDecidable _) hR⟩, hq_hull⟩
    · exact Or.inr ⟨τ, List.mem_filter.mpr
        ⟨hτ_star, @decide_eq_true _ (Classical.propDecidable _) hR⟩, hq_hull⟩

  have hDisjU : ∀ q ∈ U_star, ¬ (q ∈ K_in ∧ q ∈ K_out) := by
    rintro q ⟨_, hq_ne⟩ ⟨⟨τ₁, hτ₁_in, hq1⟩, ⟨τ₂, hτ₂_out, hq2⟩⟩
    obtain ⟨hτ₁_star, hdec1⟩ := List.mem_filter.mp hτ₁_in
    obtain ⟨hτ₁, hvdec1⟩ := List.mem_filter.mp hτ₁_star
    have hv1 : v ∈ dTriFinset τ₁ := of_decide_eq_true hvdec1
    have hR1 : fstStar τ₁ ∈ R_lk := @of_decide_eq_true _ (Classical.propDecidable _) hdec1
    obtain ⟨hτ₂_star, hdec2⟩ := List.mem_filter.mp hτ₂_out
    obtain ⟨hτ₂, hvdec2⟩ := List.mem_filter.mp hτ₂_star
    have hv2 : v ∈ dTriFinset τ₂ := of_decide_eq_true hvdec2
    have hNR2 : fstStar τ₂ ∉ R_lk := @of_decide_eq_true _ (Classical.propDecidable _) hdec2
    have hDisjLk : Disjoint (dTriFinset τ₁ \ {v}) (dTriFinset τ₂ \ {v}) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      exact (hPairR τ₂ hτ₂ hv2).2 hNR2 u hu2 ((hPairR τ₁ hτ₁ hv1).1 hR1 u hu1)
    exact hq_ne (hStarDisj τ₁ hτ₁ hv1 τ₂ hτ₂ hv2 hDisjLk ⟨hq1, hq2⟩)

  have hSubCompl : U_star ⊆ K_outᶜ ∪ K_inᶜ := by
    intro q hq
    by_cases hout : q ∈ K_out
    · exact Or.inr (fun hin => hDisjU q hq ⟨hin, hout⟩)
    · exact Or.inl hout

  obtain ⟨q_in, hq_inU, hq_inHull⟩ := hEntryRay τ_ref hτ_ref hv_ref
  have hτ_ref_in : τ_ref ∈ T_in :=
    List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hτ_ref, decide_eq_true hv_ref⟩,
      @decide_eq_true _ (Classical.propDecidable _) hu₀_R⟩
  have hq_inK : q_in ∈ K_in := ⟨τ_ref, hτ_ref_in, hq_inHull⟩
  have hNonempty_in : (U_star ∩ K_outᶜ).Nonempty :=
    ⟨q_in, hq_inU, fun hout => hDisjU q_in hq_inU ⟨hq_inK, hout⟩⟩

  have hAllStarInR : ∀ τ ∈ tris₂, v ∈ dTriFinset τ → fstStar τ ∈ R_lk := by
    intro τ hτ hv
    by_contra hNR
    obtain ⟨q_out, hq_outU, hq_outHull⟩ := hEntryRay τ hτ hv
    have hτ_out : τ ∈ T_out :=
      List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hτ, decide_eq_true hv⟩,
        @decide_eq_true _ (Classical.propDecidable _) hNR⟩
    have hq_outK : q_out ∈ K_out := ⟨τ, hτ_out, hq_outHull⟩
    have hNonempty_out : (U_star ∩ K_inᶜ).Nonempty :=
      ⟨q_out, hq_outU, fun hin => hDisjU q_out hq_outU ⟨hin, hq_outK⟩⟩
    obtain ⟨z, hzU, hzNotOut, hzNotIn⟩ :=
      hPreU (K_outᶜ) (K_inᶜ) hClosed_out.isOpen_compl hClosed_in.isOpen_compl
        hSubCompl hNonempty_in hNonempty_out
    rcases hCovU z hzU with hzIn | hzOut
    · exact hzNotIn hzIn
    · exact hzNotOut hzOut

  have hVertInR : ∀ u ∈ lkVerts, u ∈ R_lk := by
    intro u hu
    dsimp only [lkVerts] at hu
    rw [Finset.mem_filter] at hu
    rcases hu.2 with ⟨s, hs_lk, hu_s⟩
    dsimp only [lkEdges, F₂_std] at hs_lk
    rcases List.mem_map.mp hs_lk with ⟨f, hf_filt, rfl⟩
    rcases List.mem_filter.mp hf_filt with ⟨hf_map, hv_dec⟩
    have hv_f : v ∈ f := of_decide_eq_true hv_dec
    rcases List.mem_map.mp hf_map with ⟨τ, hτ, rfl⟩
    exact (hPairR τ hτ hv_f).1 (hAllStarInR τ hτ hv_f) u hu_s

  refine ⟨⟨u₀, hu₀_lk⟩, fun u hu w hw => ?_⟩
  exact Relation.ReflTransGen.trans (hSymmRTG (hVertInR u hu)) (hVertInR w hw)


theorem cut2eq_banchoff_middle_vertex_face_count : ∀ (N₂ : ℕ) (tris₂ : List (CombTri N₂)) (cyc₂_m cyc₂_p : List (Fin N₂))
      (pFund : Fin N₂ → ℝ × ℝ) (sh₁ sh₂ : CombTri N₂ → ℤ),
      let F₂_std := tris₂.map dTriFinset
      0 < N₂ →
      F₂_std.Nodup →
      (∀ τ ∈ tris₂, τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1) →
      surf2Verts N₂ F₂_std = Finset.univ →
      cyc₂_m.Nodup →
      cyc₂_p.Nodup →
      (∀ u : Fin N₂,
        -(1 / 8 : ℝ) ≤ (pFund u).1 ∧ (pFund u).1 ≤ 1 / 8 ∧
        -(1 / 2 : ℝ) < (pFund u).2 ∧ (pFund u).2 ≤ 1 / 2) →
      (∀ u : Fin N₂, (pFund u).1 = -(1 / 8 : ℝ) ↔ u ∈ cyc₂_m) →
      (∀ u : Fin N₂, (pFund u).1 = (1 / 8 : ℝ) ↔ u ∈ cyc₂_p) →
      (∀ u₁ u₂ : Fin N₂, ∀ m₁ m₂ : ℤ,
        cut2eAddZ1 (pFund u₁) m₁ = cut2eAddZ1 (pFund u₂) m₂ → u₁ = u₂ ∧ m₁ = m₂) →
      (∀ τ ∈ tris₂,
        let T := cut2eLiftTri2D pFund sh₁ sh₂ τ 0
        |(T.2.1 - T.1).1| < 1 / 8 ∧ |(T.2.1 - T.1).2| < 1 / 3 ∧
        |(T.2.2 - T.1).1| < 1 / 8 ∧ |(T.2.2 - T.1).2| < 1 / 3 ∧
        |(T.2.2 - T.2.1).1| < 1 / 8 ∧ |(T.2.2 - T.2.1).2| < 1 / 3 ∧
        0 < det2D (T.2.1 - T.1) (T.2.2 - T.1)) →
      (∀ τ₁ ∈ tris₂, ∀ k₁ : ℤ, ∀ τ₂ ∈ tris₂, ∀ k₂ : ℤ,
        let T₁ := cut2eLiftTri2D pFund sh₁ sh₂ τ₁ k₁
        let T₂ := cut2eLiftTri2D pFund sh₁ sh₂ τ₂ k₂
        ((τ₁, k₁) ≠ (τ₂, k₂) → Disjoint (interior (triHull2D T₁)) (interior (triHull2D T₂))) ∧
        triHull2D T₁ ∩ triHull2D T₂ = convexHull ℝ (tri2Verts T₁ ∩ tri2Verts T₂)) →
      (∀ q : ℝ × ℝ, -(1 / 8 : ℝ) ≤ q.1 ∧ q.1 ≤ 1 / 8 →
        ∃ τ ∈ tris₂, ∃ k : ℤ, q ∈ triHull2D (cut2eLiftTri2D pFund sh₁ sh₂ τ k)) →
      (tris₂.length : ℤ) = 2 * (N₂ : ℤ) - (cyc₂_p.length : ℤ) - (cyc₂_m.length : ℤ) :=
by
  classical
  intro N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ F₂_std
    _hN₂ hNodupF hCorners hVertsUniv hNodup_m hNodup_p
    hFund hChar_m hChar_p hLatInj hGeom₀ hConf hCov
  have hTrisNodup : tris₂.Nodup := List.Nodup.of_map dTriFinset hNodupF
  let T0 : CombTri N₂ → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
    fun τ => cut2eLiftTri2D pFund sh₁ sh₂ τ 0
  let e1 : Fin N₂ → CombTri N₂ → ℝ × ℝ :=
    fun u τ =>
      if u = τ.1 then (T0 τ).2.1 - (T0 τ).1
      else if u = τ.2.1 then (T0 τ).2.2 - (T0 τ).2.1
      else (T0 τ).1 - (T0 τ).2.2
  let e2 : Fin N₂ → CombTri N₂ → ℝ × ℝ :=
    fun u τ =>
      if u = τ.1 then (T0 τ).2.2 - (T0 τ).1
      else if u = τ.2.1 then (T0 τ).1 - (T0 τ).2.1
      else (T0 τ).2.1 - (T0 τ).2.2
  let mStar : Fin N₂ → CombTri N₂ → ℤ :=
    fun u τ => if u = τ.1 then 0 else if u = τ.2.1 then -sh₁ τ else -sh₂ τ
  let L_star : Fin N₂ → CombTri N₂ → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
    fun u τ => cut2eLiftTri2D pFund sh₁ sh₂ τ (mStar u τ)
  let slopeSum : CombTri N₂ → ℝ :=
    fun τ =>
      |((T0 τ).2.1.2 - (T0 τ).1.2) / ((T0 τ).2.1.1 - (T0 τ).1.1)| +
      |((T0 τ).2.2.2 - (T0 τ).1.2) / ((T0 τ).2.2.1 - (T0 τ).1.1)| +
      |((T0 τ).2.2.2 - (T0 τ).2.1.2) / ((T0 τ).2.2.1 - (T0 τ).2.1.1)|
  let α : ℝ := 1 + (tris₂.map slopeSum).sum
  let d1 : Fin N₂ → CombTri N₂ → ℝ := fun u τ => (e1 u τ).2 + α * (e1 u τ).1
  let d2 : Fin N₂ → CombTri N₂ → ℝ := fun u τ => (e2 u τ).2 + α * (e2 u τ).1
  let eastPred : Fin N₂ → CombTri N₂ → Prop :=
    fun u τ => u ∈ dTriFinset τ ∧ d1 u τ < 0 ∧ 0 < d2 u τ
  let westPred : Fin N₂ → CombTri N₂ → Prop :=
    fun u τ => u ∈ dTriFinset τ ∧ 0 < d1 u τ ∧ d2 u τ < 0
  let eastInd : Fin N₂ → Fin tris₂.length → ℤ :=
    fun u i => if eastPred u (tris₂[i.val]'i.isLt) then 1 else 0
  let westInd : Fin N₂ → Fin tris₂.length → ℤ :=
    fun u i => if westPred u (tris₂[i.val]'i.isLt) then 1 else 0

  
  have hα_ge1 : 1 ≤ α := by
    have hnn : ∀ x ∈ tris₂.map slopeSum, (0 : ℝ) ≤ x := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨τ, _, rfl⟩
      dsimp only [slopeSum]
      positivity
    have hsum_nn : 0 ≤ (tris₂.map slopeSum).sum := List.sum_nonneg hnn
    dsimp only [α]
    linarith
  have hα_pos : 0 < α := by linarith

  have hEdgeNeZero : ∀ A B : ℝ × ℝ, A ≠ B → |(B.2 - A.2) / (B.1 - A.1)| < α →
      (B - A).2 + α * (B - A).1 ≠ 0 := by
    intro A B hAB hSlope hZero
    have hZero' : (B.2 - A.2) + α * (B.1 - A.1) = 0 := by simpa using hZero
    by_cases hx : B.1 = A.1
    · rw [hx, sub_self, mul_zero, add_zero] at hZero'
      have hy : B.2 = A.2 := sub_eq_zero.mp hZero'
      exact hAB (Prod.ext hx.symm hy.symm)
    · have hdx : B.1 - A.1 ≠ 0 := sub_ne_zero.mpr hx
      have hdiv : (B.2 - A.2) / (B.1 - A.1) = -α := by
        rw [show B.2 - A.2 = (-α) * (B.1 - A.1) by linarith]
        exact mul_div_cancel_right₀ (-α) hdx
      rw [hdiv, abs_neg, abs_of_pos hα_pos] at hSlope
      linarith

  have hTriEdgesNeZero : ∀ τ ∈ tris₂,
      ((T0 τ).2.1 - (T0 τ).1).2 + α * ((T0 τ).2.1 - (T0 τ).1).1 ≠ 0 ∧
      ((T0 τ).2.2 - (T0 τ).1).2 + α * ((T0 τ).2.2 - (T0 τ).1).1 ≠ 0 ∧
      ((T0 τ).2.2 - (T0 τ).2.1).2 + α * ((T0 τ).2.2 - (T0 τ).2.1).1 ≠ 0 := by
    intro τ hτ
    have hdet : 0 < det2D ((T0 τ).2.1 - (T0 τ).1) ((T0 τ).2.2 - (T0 τ).1) :=
      (hGeom₀ τ hτ).2.2.2.2.2.2
    have hne12 : (T0 τ).1 ≠ (T0 τ).2.1 := by
      intro hEq
      have hz : det2D ((T0 τ).2.1 - (T0 τ).1) ((T0 τ).2.2 - (T0 τ).1) = 0 := by
        rw [hEq, sub_self]; simp [det2D]
      linarith
    have hne13 : (T0 τ).1 ≠ (T0 τ).2.2 := by
      intro hEq
      have hz : det2D ((T0 τ).2.1 - (T0 τ).1) ((T0 τ).2.2 - (T0 τ).1) = 0 := by
        rw [← hEq, sub_self]; simp [det2D]
      linarith
    have hne23 : (T0 τ).2.1 ≠ (T0 τ).2.2 := by
      intro hEq
      have hz : det2D ((T0 τ).2.1 - (T0 τ).1) ((T0 τ).2.2 - (T0 τ).1) = 0 := by
        rw [hEq]; unfold det2D; ring
      linarith
    have hnn_map : ∀ x ∈ tris₂.map slopeSum, (0 : ℝ) ≤ x := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨σ, _, rfl⟩
      dsimp only [slopeSum]; positivity
    have hle_sum : slopeSum τ ≤ (tris₂.map slopeSum).sum :=
      List.single_le_sum hnn_map (slopeSum τ) (List.mem_map_of_mem hτ)
    have hlt_α : slopeSum τ < α := by dsimp only [α]; linarith
    have habs1 : |((T0 τ).2.1.2 - (T0 τ).1.2) / ((T0 τ).2.1.1 - (T0 τ).1.1)| < α := by
      dsimp only [slopeSum] at hlt_α
      linarith [abs_nonneg (((T0 τ).2.2.2 - (T0 τ).1.2) / ((T0 τ).2.2.1 - (T0 τ).1.1)),
                abs_nonneg (((T0 τ).2.2.2 - (T0 τ).2.1.2) / ((T0 τ).2.2.1 - (T0 τ).2.1.1))]
    have habs2 : |((T0 τ).2.2.2 - (T0 τ).1.2) / ((T0 τ).2.2.1 - (T0 τ).1.1)| < α := by
      dsimp only [slopeSum] at hlt_α
      linarith [abs_nonneg (((T0 τ).2.1.2 - (T0 τ).1.2) / ((T0 τ).2.1.1 - (T0 τ).1.1)),
                abs_nonneg (((T0 τ).2.2.2 - (T0 τ).2.1.2) / ((T0 τ).2.2.1 - (T0 τ).2.1.1))]
    have habs3 : |((T0 τ).2.2.2 - (T0 τ).2.1.2) / ((T0 τ).2.2.1 - (T0 τ).2.1.1)| < α := by
      dsimp only [slopeSum] at hlt_α
      linarith [abs_nonneg (((T0 τ).2.1.2 - (T0 τ).1.2) / ((T0 τ).2.1.1 - (T0 τ).1.1)),
                abs_nonneg (((T0 τ).2.2.2 - (T0 τ).1.2) / ((T0 τ).2.2.1 - (T0 τ).1.1))]
    exact ⟨hEdgeNeZero _ _ hne12 habs1, hEdgeNeZero _ _ hne13 habs2, hEdgeNeZero _ _ hne23 habs3⟩

  have hCornerNeZero : ∀ τ ∈ tris₂, ∀ u ∈ dTriFinset τ, d1 u τ ≠ 0 ∧ d2 u τ ≠ 0 := by
    intro τ hτ u hu
    obtain ⟨hc12, hc23, hc31⟩ := hCorners τ hτ
    obtain ⟨he12, he13, he23⟩ := hTriEdgesNeZero τ hτ
    simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · dsimp only [d1, d2, e1, e2]
      simp only [↓reduceIte]
      exact ⟨he12, he13⟩
    · dsimp only [d1, d2, e1, e2]
      simp only [hc12.symm, ↓reduceIte]
      refine ⟨he23, fun h0 => he12 ?_⟩
      simp only [Prod.fst_sub, Prod.snd_sub] at h0 ⊢
      linarith
    · dsimp only [d1, d2, e1, e2]
      simp only [hc31, hc23.symm, ↓reduceIte]
      refine ⟨fun h0 => he13 ?_, fun h0 => he23 ?_⟩ <;>
        (simp only [Prod.fst_sub, Prod.snd_sub] at h0 ⊢; linarith)

  
  have hThreeMid : ∀ a b c : ℝ, b - a ≠ 0 → c - a ≠ 0 → c - b ≠ 0 →
      (if (b - a) * (c - a) < 0 then (1 : ℤ) else 0) +
      (if (c - b) * (a - b) < 0 then (1 : ℤ) else 0) +
      (if (a - c) * (b - c) < 0 then (1 : ℤ) else 0) = 1 := by
    intro a b c hba hca hcb
    rcases lt_or_gt_of_ne hba with h1 | h1 <;>
      rcases lt_or_gt_of_ne hca with h2 | h2 <;>
      rcases lt_or_gt_of_ne hcb with h3 | h3 <;>
      split_ifs <;> first | rfl | (exfalso; nlinarith)

  have hSplitSign : ∀ x y : ℝ, x ≠ 0 → y ≠ 0 →
      (if x < 0 ∧ 0 < y then (1 : ℤ) else 0) +
      (if 0 < x ∧ y < 0 then (1 : ℤ) else 0) =
      (if x * y < 0 then (1 : ℤ) else 0) := by
    intro x y hx hy
    rcases lt_or_gt_of_ne hx with hx' | hx' <;>
      rcases lt_or_gt_of_ne hy with hy' | hy' <;>
      split_ifs <;> first | rfl | (exfalso; tauto) | (exfalso; nlinarith)

  have hTriSumOne : ∀ i : Fin tris₂.length,
      ∑ u : Fin N₂, (eastInd u i + westInd u i) = 1 := by
    intro i
    set τ := tris₂[i.val]'i.isLt with hτ_def
    have hτ : τ ∈ tris₂ := List.getElem_mem i.isLt
    obtain ⟨hc12, hc23, hc31⟩ := hCorners τ hτ
    obtain ⟨he12, he13, he23⟩ := hTriEdgesNeZero τ hτ
    have hSub : ∑ u : Fin N₂, (eastInd u i + westInd u i) =
        ∑ u ∈ dTriFinset τ, (eastInd u i + westInd u i) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro u _ hu_not
      dsimp only [eastInd, westInd]
      rw [← hτ_def]
      simp only [eastPred, westPred, hu_not, false_and, ↓reduceIte, add_zero]
    rw [hSub]
    have hmem1 : τ.1 ∉ ({τ.2.1, τ.2.2} : Finset (Fin N₂)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hc12, hc31.symm⟩
    have hmem2 : τ.2.1 ∉ ({τ.2.2} : Finset (Fin N₂)) := by simp [hc23]
    have hin1 : τ.1 ∈ dTriFinset τ := by simp [dTriFinset]
    have hin2 : τ.2.1 ∈ dTriFinset τ := by simp [dTriFinset]
    have hin3 : τ.2.2 ∈ dTriFinset τ := by simp [dTriFinset]
    have hcn1 := hCornerNeZero τ hτ τ.1 hin1
    have hcn2 := hCornerNeZero τ hτ τ.2.1 hin2
    have hcn3 := hCornerNeZero τ hτ τ.2.2 hin3
    have hds : dTriFinset τ = insert τ.1 (insert τ.2.1 ({τ.2.2} : Finset (Fin N₂))) := rfl
    rw [hds, Finset.sum_insert hmem1, Finset.sum_insert hmem2, Finset.sum_singleton]
    dsimp only [eastInd, westInd]
    rw [← hτ_def]
    simp only [eastPred, westPred, hin1, hin2, hin3, true_and]
    rw [hSplitSign (d1 τ.1 τ) (d2 τ.1 τ) hcn1.1 hcn1.2,
        hSplitSign (d1 τ.2.1 τ) (d2 τ.2.1 τ) hcn2.1 hcn2.2,
        hSplitSign (d1 τ.2.2 τ) (d2 τ.2.2 τ) hcn3.1 hcn3.2]
    let a : ℝ := (T0 τ).1.2 + α * (T0 τ).1.1
    let b : ℝ := (T0 τ).2.1.2 + α * (T0 τ).2.1.1
    let c : ℝ := (T0 τ).2.2.2 + α * (T0 τ).2.2.1
    have hd1_1 : d1 τ.1 τ = b - a := by dsimp [d1, e1, a, b]; simp; ring
    have hd2_1 : d2 τ.1 τ = c - a := by dsimp [d2, e2, a, c]; simp; ring
    have hd1_2 : d1 τ.2.1 τ = c - b := by dsimp [d1, e1, b, c]; simp [hc12.symm]; ring
    have hd2_2 : d2 τ.2.1 τ = a - b := by dsimp [d2, e2, a, b]; simp [hc12.symm]; ring
    have hd1_3 : d1 τ.2.2 τ = a - c := by dsimp [d1, e1, a, c]; simp [hc31, hc23.symm]; ring
    have hd2_3 : d2 τ.2.2 τ = b - c := by dsimp [d2, e2, b, c]; simp [hc31, hc23.symm]; ring
    rw [hd1_1, hd2_1, hd1_2, hd2_2, hd1_3, hd2_3, ← add_assoc]
    have hba : b - a ≠ 0 := by
      intro h0; apply he12; dsimp [a, b] at h0
      simp only [Prod.fst_sub, Prod.snd_sub]; linarith
    have hca : c - a ≠ 0 := by
      intro h0; apply he13; dsimp [a, c] at h0
      simp only [Prod.fst_sub, Prod.snd_sub]; linarith
    have hcb : c - b ≠ 0 := by
      intro h0; apply he23; dsimp [b, c] at h0
      simp only [Prod.fst_sub, Prod.snd_sub]; linarith
    exact hThreeMid a b c hba hca hcb

  have hDoubleSum : (tris₂.length : ℤ) =
      (∑ u : Fin N₂, ∑ i : Fin tris₂.length, eastInd u i) +
      (∑ u : Fin N₂, ∑ i : Fin tris₂.length, westInd u i) := by
    calc (tris₂.length : ℤ)
        = ∑ _i : Fin tris₂.length, (1 : ℤ) := by simp
      _ = ∑ i : Fin tris₂.length, ∑ u : Fin N₂, (eastInd u i + westInd u i) :=
          Finset.sum_congr rfl (fun i _ => (hTriSumOne i).symm)
      _ = ∑ u : Fin N₂, ∑ i : Fin tris₂.length, (eastInd u i + westInd u i) := Finset.sum_comm
      _ = (∑ u : Fin N₂, ∑ i : Fin tris₂.length, eastInd u i) +
          (∑ u : Fin N₂, ∑ i : Fin tris₂.length, westInd u i) := by
          simp only [Finset.sum_add_distrib]

  
  have hLStarProps : ∀ (u : Fin N₂) (τ : CombTri N₂), τ ∈ tris₂ → u ∈ dTriFinset τ →
      tri2Verts (L_star u τ) = {pFund u, pFund u + e1 u τ, pFund u + e2 u τ} ∧
      triHull2D (L_star u τ) = triHull2D (pFund u, pFund u + e1 u τ, pFund u + e2 u τ) ∧
      det2D (e1 u τ) (e2 u τ) = det2D ((T0 τ).2.1 - (T0 τ).1) ((T0 τ).2.2 - (T0 τ).1) ∧
      0 < det2D (e1 u τ) (e2 u τ) := by
    intro u τ hτ hu
    obtain ⟨hc12, hc23, hc31⟩ := hCorners τ hτ
    have hdet : 0 < det2D ((T0 τ).2.1 - (T0 τ).1) ((T0 τ).2.2 - (T0 τ).1) :=
      (hGeom₀ τ hτ).2.2.2.2.2.2
    have hPair : tri2Verts (L_star u τ) = {pFund u, pFund u + e1 u τ, pFund u + e2 u τ} ∧
        det2D (e1 u τ) (e2 u τ) = det2D ((T0 τ).2.1 - (T0 τ).1) ((T0 τ).2.2 - (T0 τ).1) := by
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · refine ⟨?_, ?_⟩
        · have hv1 : (L_star τ.1 τ).1 = pFund τ.1 := by
            ext <;> simp [L_star, mStar, cut2eLiftTri2D, cut2eAddZ1]
          have hv2 : (L_star τ.1 τ).2.1 = pFund τ.1 + e1 τ.1 τ := by
            ext <;> simp [L_star, mStar, T0, e1, cut2eLiftTri2D, cut2eAddZ1]
          have hv3 : (L_star τ.1 τ).2.2 = pFund τ.1 + e2 τ.1 τ := by
            ext <;> simp [L_star, mStar, T0, e2, cut2eLiftTri2D, cut2eAddZ1]
          unfold tri2Verts
          rw [hv1, hv2, hv3]
        · simp [e1, e2]
      · refine ⟨?_, ?_⟩
        · have hv2 : (L_star τ.2.1 τ).2.1 = pFund τ.2.1 := by
            ext <;> simp [L_star, mStar, hc12.symm, cut2eLiftTri2D, cut2eAddZ1]
          have hv3 : (L_star τ.2.1 τ).2.2 = pFund τ.2.1 + e1 τ.2.1 τ := by
            (ext <;> simp [L_star, mStar, T0, e1, hc12.symm, cut2eLiftTri2D, cut2eAddZ1]); ring
          have hv1 : (L_star τ.2.1 τ).1 = pFund τ.2.1 + e2 τ.2.1 τ := by
            (ext <;> simp [L_star, mStar, T0, e2, hc12.symm, cut2eLiftTri2D, cut2eAddZ1]); ring
          unfold tri2Verts
          rw [hv1, hv2, hv3]
          ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        · dsimp only [e1, e2]
          simp only [hc12.symm, ↓reduceIte]
          unfold det2D; simp; ring
      · refine ⟨?_, ?_⟩
        · have hv3 : (L_star τ.2.2 τ).2.2 = pFund τ.2.2 := by
            ext <;> simp [L_star, mStar, hc31, hc23.symm, cut2eLiftTri2D, cut2eAddZ1]
          have hv1 : (L_star τ.2.2 τ).1 = pFund τ.2.2 + e1 τ.2.2 τ := by
            (ext <;> simp [L_star, mStar, T0, e1, hc31, hc23.symm, cut2eLiftTri2D, cut2eAddZ1]); ring
          have hv2 : (L_star τ.2.2 τ).2.1 = pFund τ.2.2 + e2 τ.2.2 τ := by
            (ext <;> simp [L_star, mStar, T0, e2, hc31, hc23.symm, cut2eLiftTri2D, cut2eAddZ1]); ring
          unfold tri2Verts
          rw [hv1, hv2, hv3]
          ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        · dsimp only [e1, e2]
          simp only [hc31, hc23.symm, ↓reduceIte]
          unfold det2D; simp; ring
    refine ⟨hPair.1, ?_, hPair.2, by linarith [hPair.2]⟩
    unfold triHull2D
    change convexHull ℝ (tri2Verts (L_star u τ)) =
      convexHull ℝ ({pFund u, pFund u + e1 u τ, pFund u + e2 u τ} : Set (ℝ × ℝ))
    rw [hPair.1]

  
  have hDetAff : ∀ (P x y w : ℝ × ℝ) (a b : ℝ), a + b = 1 →
      det2D ((a • x + b • y) - P) w = a * det2D (x - P) w + b * det2D (y - P) w ∧
      det2D w ((a • x + b • y) - P) = a * det2D w (x - P) + b * det2D w (y - P) := by
    intro P x y w a b hab
    have hsub : (a • x + b • y) - P = a • (x - P) + b • (y - P) := by
      calc (a • x + b • y) - P
          = (a • x + b • y) - (1 : ℝ) • P := by rw [one_smul]
        _ = (a • x + b • y) - (a + b) • P := by rw [hab]
        _ = a • (x - P) + b • (y - P) := by ext <;> simp <;> ring
    rw [hsub]
    constructor <;> { unfold det2D; simp; ring }

  have hRayWedgeNecessary : ∀ (P v₁ v₂ v : ℝ × ℝ) (t : ℝ),
      0 < det2D v₁ v₂ → 0 < t →
      P + t • v ∈ triHull2D (P, P + v₁, P + v₂) →
      0 ≤ det2D v v₂ ∧ 0 ≤ det2D v₁ v := by
    intro P v₁ v₂ v t hΔ ht hmem
    let W : Set (ℝ × ℝ) := {x : ℝ × ℝ | 0 ≤ det2D (x - P) v₂ ∧ 0 ≤ det2D v₁ (x - P)}
    have hSub : ({P, P + v₁, P + v₂} : Set (ℝ × ℝ)) ⊆ W := by
      rintro x (rfl | rfl | rfl)
      · exact ⟨by simp [det2D], by simp [det2D]⟩
      · refine ⟨?_, ?_⟩
        · simpa using le_of_lt hΔ
        · simp [det2D]; ring_nf; rfl
      · refine ⟨?_, ?_⟩
        · simp [det2D]; ring_nf; rfl
        · simpa using le_of_lt hΔ
    have hConvW : Convex ℝ W := by
      rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ a b ha hb hab
      obtain ⟨hA1, hA2⟩ := hDetAff P x y v₂ a b hab
      obtain ⟨_, hB2⟩ := hDetAff P x y v₁ a b hab
      exact ⟨by rw [hA1]; nlinarith, by rw [hB2]; nlinarith⟩
    have hInW : P + t • v ∈ W := convexHull_min hSub hConvW hmem
    rcases hInW with ⟨hw1, hw2⟩
    have htv1 : det2D ((P + t • v) - P) v₂ = t * det2D v v₂ := by
      unfold det2D; simp; ring
    have htv2 : det2D v₁ ((P + t • v) - P) = t * det2D v₁ v := by
      unfold det2D; simp; ring
    rw [htv1] at hw1
    rw [htv2] at hw2
    exact ⟨by nlinarith, by nlinarith⟩

  have hRayWedgeInterior : ∀ (P v₁ v₂ v : ℝ × ℝ) (t : ℝ),
      0 < det2D v₁ v₂ →
      0 < det2D v v₂ → 0 < det2D v₁ v →
      0 < t → t * (det2D v v₂ + det2D v₁ v) < det2D v₁ v₂ →
      P + t • v ∈ interior (triHull2D (P, P + v₁, P + v₂)) := by
    intro P v₁ v₂ v t hΔ hv1 hv2 ht ht_lt
    let Δ := det2D v₁ v₂
    let f₁ : ℝ × ℝ → ℝ := fun x => det2D (x - P) v₂
    let f₂ : ℝ × ℝ → ℝ := fun x => det2D v₁ (x - P)
    have hCont1 : Continuous f₁ := by
      change Continuous (fun x : ℝ × ℝ => (x.1 - P.1) * v₂.2 - (x.2 - P.2) * v₂.1)
      exact ((continuous_fst.sub continuous_const).mul continuous_const).sub
        ((continuous_snd.sub continuous_const).mul continuous_const)
    have hCont2 : Continuous f₂ := by
      change Continuous (fun x : ℝ × ℝ => v₁.1 * (x.2 - P.2) - v₁.2 * (x.1 - P.1))
      exact (continuous_const.mul (continuous_snd.sub continuous_const)).sub
        (continuous_const.mul (continuous_fst.sub continuous_const))
    let U_open : Set (ℝ × ℝ) := {x : ℝ × ℝ | 0 < f₁ x ∧ 0 < f₂ x ∧ f₁ x + f₂ x < Δ}
    have hOpenU : IsOpen U_open :=
      (isOpen_lt continuous_const hCont1).inter
        ((isOpen_lt continuous_const hCont2).inter
          (isOpen_lt (hCont1.add hCont2) continuous_const))
    have hSubH : U_open ⊆ triHull2D (P, P + v₁, P + v₂) := by
      rintro x ⟨ha1, ha2, hsum_lt⟩
      let s := f₁ x + f₂ x
      have hs : 0 < s := by dsimp [s]; linarith
      have hConvH : Convex ℝ (triHull2D (P, P + v₁, P + v₂)) := convex_convexHull ℝ _
      have hP_in : P ∈ triHull2D (P, P + v₁, P + v₂) := subset_convexHull ℝ _ (by simp)
      have h1_in : P + v₁ ∈ triHull2D (P, P + v₁, P + v₂) := subset_convexHull ℝ _ (by simp)
      have h2_in : P + v₂ ∈ triHull2D (P, P + v₁, P + v₂) := subset_convexHull ℝ _ (by simp)
      let M := (f₁ x / s) • (P + v₁) + (f₂ x / s) • (P + v₂)
      have hM_in : M ∈ triHull2D (P, P + v₁, P + v₂) :=
        hConvH h1_in h2_in (div_nonneg (le_of_lt ha1) (le_of_lt hs))
          (div_nonneg (le_of_lt ha2) (le_of_lt hs))
          (by dsimp [s]; field_simp [ne_of_gt hs])
      have hs_div_lt : s / Δ < 1 := (div_lt_one hΔ).mpr hsum_lt
      have hC_in : (1 - s / Δ) • P + (s / Δ) • M ∈ triHull2D (P, P + v₁, P + v₂) :=
        hConvH hP_in hM_in (by linarith) (div_nonneg (le_of_lt hs) (le_of_lt hΔ)) (by ring)
      have hC_eq : (1 - s / Δ) • P + (s / Δ) • M = x := by
        have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ
        have hs_ne : s ≠ 0 := ne_of_gt hs
        ext <;> {
          dsimp only [M]
          simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
          field_simp [hΔ_ne, hs_ne]
          dsimp only [s, f₁, f₂, Δ, det2D]
          simp only [Prod.fst_sub, Prod.snd_sub]
          ring
        }
      rwa [← hC_eq]
    refine interior_maximal hSubH hOpenU ?_
    have hf1_eq : f₁ (P + t • v) = t * det2D v v₂ := by dsimp [f₁, det2D]; ring
    have hf2_eq : f₂ (P + t • v) = t * det2D v₁ v := by dsimp [f₂, det2D]; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hf1_eq]; exact mul_pos ht hv1
    · rw [hf2_eq]; exact mul_pos ht hv2
    · rw [hf1_eq, hf2_eq]; dsimp [Δ]; linarith

  
  have hStripX : ∀ τ ∈ tris₂, ∀ k : ℤ,
      ∀ q ∈ triHull2D (cut2eLiftTri2D pFund sh₁ sh₂ τ k),
        -(1 / 8 : ℝ) ≤ q.1 ∧ q.1 ≤ 1 / 8 := by
    intro τ _hτ k q hq
    let S_x : Set (ℝ × ℝ) := {p : ℝ × ℝ | -(1 / 8 : ℝ) ≤ p.1 ∧ p.1 ≤ 1 / 8}
    have hConvX : Convex ℝ S_x := by
      rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ a b ha hb hab
      refine ⟨?_, ?_⟩
      · calc -(1 / 8 : ℝ) = (a + b) * (-(1 / 8 : ℝ)) := by rw [hab, one_mul]
          _ ≤ a * x.1 + b * y.1 := by nlinarith
      · calc a * x.1 + b * y.1 ≤ (a + b) * (1 / 8 : ℝ) := by nlinarith
          _ = 1 / 8 := by rw [hab, one_mul]
    have hSubX : ({(cut2eLiftTri2D pFund sh₁ sh₂ τ k).1,
        (cut2eLiftTri2D pFund sh₁ sh₂ τ k).2.1,
        (cut2eLiftTri2D pFund sh₁ sh₂ τ k).2.2} : Set (ℝ × ℝ)) ⊆ S_x := by
      rintro p (rfl | rfl | rfl)
      · exact ⟨(hFund τ.1).1, (hFund τ.1).2.1⟩
      · exact ⟨(hFund τ.2.1).1, (hFund τ.2.1).2.1⟩
      · exact ⟨(hFund τ.2.2).1, (hFund τ.2.2).2.1⟩
    exact convexHull_min hSubX hConvX hq

  have hSlabY : ∀ τ ∈ tris₂, ∀ k : ℤ,
      ∀ q ∈ triHull2D (cut2eLiftTri2D pFund sh₁ sh₂ τ k),
        -(5 / 6 : ℝ) + (k : ℝ) ≤ q.2 ∧ q.2 ≤ 5 / 6 + (k : ℝ) := by
    intro τ hτ k q hq
    let I_k : Set (ℝ × ℝ) :=
      {p : ℝ × ℝ | -(5 / 6 : ℝ) + (k : ℝ) ≤ p.2 ∧ p.2 ≤ 5 / 6 + (k : ℝ)}
    have hConvY : Convex ℝ I_k := by
      rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ a b ha hb hab
      refine ⟨?_, ?_⟩
      · calc -(5 / 6 : ℝ) + (k : ℝ) = (a + b) * (-(5 / 6 : ℝ) + (k : ℝ)) := by rw [hab, one_mul]
          _ ≤ a * x.2 + b * y.2 := by nlinarith
      · calc a * x.2 + b * y.2 ≤ (a + b) * (5 / 6 + (k : ℝ)) := by nlinarith
          _ = 5 / 6 + (k : ℝ) := by rw [hab, one_mul]
    have hf1 := hFund τ.1
    have hg := hGeom₀ τ hτ
    rcases abs_lt.mp hg.2.1 with ⟨hdy1_lo, hdy1_hi⟩
    rcases abs_lt.mp hg.2.2.2.1 with ⟨hdy2_lo, hdy2_hi⟩
    have hT0_1 : (cut2eLiftTri2D pFund sh₁ sh₂ τ 0).1.2 = (pFund τ.1).2 := by
      simp [cut2eLiftTri2D, cut2eAddZ1]
    have hT0_2 : (cut2eLiftTri2D pFund sh₁ sh₂ τ 0).2.1.2 =
        (pFund τ.2.1).2 + (sh₁ τ : ℝ) := by
      simp [cut2eLiftTri2D, cut2eAddZ1]
    have hT0_3 : (cut2eLiftTri2D pFund sh₁ sh₂ τ 0).2.2.2 =
        (pFund τ.2.2).2 + (sh₂ τ : ℝ) := by
      simp [cut2eLiftTri2D, cut2eAddZ1]
    simp only [Prod.snd_sub, hT0_1, hT0_2, hT0_3] at hdy1_lo hdy1_hi hdy2_lo hdy2_hi
    have hSubY : ({(cut2eLiftTri2D pFund sh₁ sh₂ τ k).1,
        (cut2eLiftTri2D pFund sh₁ sh₂ τ k).2.1,
        (cut2eLiftTri2D pFund sh₁ sh₂ τ k).2.2} : Set (ℝ × ℝ)) ⊆ I_k := by
      rintro p (rfl | rfl | rfl)
      · dsimp [I_k, cut2eLiftTri2D, cut2eAddZ1]; constructor <;> linarith [hf1.2.2.1, hf1.2.2.2]
      · dsimp [I_k, cut2eLiftTri2D, cut2eAddZ1]; push_cast
        constructor <;> linarith [hf1.2.2.1, hf1.2.2.2]
      · dsimp [I_k, cut2eLiftTri2D, cut2eAddZ1]; push_cast
        constructor <;> linarith [hf1.2.2.1, hf1.2.2.2]
    exact convexHull_min hSubY hConvY hq

  
  have hStarIso : ∀ u : Fin N₂, ∃ r_base : ℝ, 0 < r_base ∧
      ∀ q : ℝ × ℝ, q ∈ Metric.ball (pFund u) r_base →
        -(1 / 8 : ℝ) ≤ q.1 ∧ q.1 ≤ 1 / 8 →
        ∃ τ ∈ tris₂, u ∈ dTriFinset τ ∧ q ∈ triHull2D (L_star u τ) := by
    intro u
    let P_u := pFund u
    have hPu_add0 : P_u = cut2eAddZ1 (pFund u) 0 := by
      ext <;> simp [P_u, cut2eAddZ1]
    have hVertMemIff : ∀ τ ∈ tris₂, ∀ k : ℤ,
        P_u ∈ tri2Verts (cut2eLiftTri2D pFund sh₁ sh₂ τ k) ↔
          u ∈ dTriFinset τ ∧ k = mStar u τ := by
      intro τ hτ k
      obtain ⟨hc12, hc23, hc31⟩ := hCorners τ hτ
      unfold tri2Verts cut2eLiftTri2D dTriFinset
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h1 | h2 | h3)
        · rw [hPu_add0] at h1
          obtain ⟨rfl, hk0⟩ := hLatInj u τ.1 0 k h1
          exact ⟨Or.inl rfl, by simp [mStar, hk0.symm]⟩
        · rw [hPu_add0] at h2
          obtain ⟨rfl, hk1⟩ := hLatInj u τ.2.1 0 (sh₁ τ + k) h2
          exact ⟨Or.inr (Or.inl rfl), by simp [mStar, hc12.symm]; omega⟩
        · rw [hPu_add0] at h3
          obtain ⟨rfl, hk2⟩ := hLatInj u τ.2.2 0 (sh₂ τ + k) h3
          exact ⟨Or.inr (Or.inr rfl), by simp [mStar, hc31, hc23.symm]; omega⟩
      · rintro ⟨rfl | rfl | rfl, hk⟩
        · left
          simp only [mStar, ↓reduceIte] at hk
          subst hk; exact hPu_add0
        · right; left
          simp only [mStar, hc12.symm, ↓reduceIte] at hk
          subst hk; rw [hPu_add0]; congr 1; omega
        · right; right
          simp only [mStar, hc31, hc23.symm, ↓reduceIte] at hk
          subst hk; rw [hPu_add0]; congr 1; omega

    have hu_surf : u ∈ surf2Verts N₂ F₂_std := by
      rw [hVertsUniv]; exact Finset.mem_univ u
    obtain ⟨_, ⟨f_ref, hf_ref, hu_f⟩⟩ := Finset.mem_filter.mp hu_surf
    obtain ⟨τ_ref, hτ_ref, rfl⟩ := List.mem_map.mp hf_ref
    obtain ⟨hV_ref, _, _, hΔ_ref⟩ := hLStarProps u τ_ref hτ_ref hu_f

    have hHullPin : ∀ τ ∈ tris₂, ∀ k : ℤ,
        P_u ∈ triHull2D (cut2eLiftTri2D pFund sh₁ sh₂ τ k) →
        u ∈ dTriFinset τ ∧ k = mStar u τ := by
      intro τ hτ k hPu_in
      let T_k := cut2eLiftTri2D pFund sh₁ sh₂ τ k
      let L_ref := L_star u τ_ref
      have hPu_Lref : P_u ∈ triHull2D L_ref := by
        unfold triHull2D
        change P_u ∈ convexHull ℝ (tri2Verts L_ref)
        rw [hV_ref]
        exact subset_convexHull ℝ _ (by simp [P_u])
      have hPu_inter : P_u ∈ convexHull ℝ (tri2Verts T_k ∩ tri2Verts L_ref) := by
        rw [← (hConf τ hτ k τ_ref hτ_ref (mStar u τ_ref)).2]
        exact ⟨hPu_in, hPu_Lref⟩
      suffices hPu_vert : P_u ∈ tri2Verts T_k from (hVertMemIff τ hτ k).mp hPu_vert
      by_contra hnot_v
      let Q₁ := P_u + e1 u τ_ref
      let Q₂ := P_u + e2 u τ_ref
      have hSubQ : tri2Verts T_k ∩ tri2Verts L_ref ⊆ ({Q₁, Q₂} : Set (ℝ × ℝ)) := by
        rintro x ⟨hxT, hxL⟩
        rw [hV_ref] at hxL
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxL ⊢
        rcases hxL with rfl | rfl | rfl
        · exact absurd hxT hnot_v
        · exact Or.inl rfl
        · exact Or.inr rfl
      let H_sep : Set (ℝ × ℝ) := {x : ℝ × ℝ | 0 ≤ det2D (x - Q₁) (Q₂ - Q₁)}
      have hConvSep : Convex ℝ H_sep := by
        rintro x hx y hy a b ha hb hab
        obtain ⟨hA, _⟩ := hDetAff Q₁ x y (Q₂ - Q₁) a b hab
        change 0 ≤ det2D ((a • x + b • y) - Q₁) (Q₂ - Q₁)
        rw [hA]
        change 0 ≤ det2D (x - Q₁) (Q₂ - Q₁) at hx
        change 0 ≤ det2D (y - Q₁) (Q₂ - Q₁) at hy
        nlinarith
      have hQ_sub : ({Q₁, Q₂} : Set (ℝ × ℝ)) ⊆ H_sep := by
        rintro x (rfl | rfl)
        · simp [H_sep, det2D]
        · dsimp [H_sep, det2D]; ring_nf; rfl
      have hPu_sep : P_u ∈ H_sep :=
        convexHull_min (Set.Subset.trans hSubQ hQ_sub) hConvSep hPu_inter
      have hNeg : det2D (P_u - Q₁) (Q₂ - Q₁) = -det2D (e1 u τ_ref) (e2 u τ_ref) := by
        dsimp [Q₁, Q₂, det2D]; ring
      change 0 ≤ det2D (P_u - Q₁) (Q₂ - Q₁) at hPu_sep
      linarith

    have hBallNearK : ∀ τ ∈ tris₂, ∀ k : ℤ, ∀ q : ℝ × ℝ,
        q ∈ Metric.ball P_u (1 / 4) →
        q ∈ triHull2D (cut2eLiftTri2D pFund sh₁ sh₂ τ k) →
        k ∈ ([(-1 : ℤ), 0, 1] : List ℤ) := by
      intro τ hτ k q hball hq_in
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff] at hball
      rcases abs_lt.mp hball.2 with ⟨hq_lo, hq_hi⟩
      have hfu := hFund u
      obtain ⟨hk_lo_q, hk_hi_q⟩ := hSlabY τ hτ k q hq_in
      have hk_lo_r : (-2 : ℝ) < (k : ℝ) := by dsimp [P_u] at hq_lo; linarith [hfu.2.2.1]
      have hk_hi_r : (k : ℝ) < (2 : ℝ) := by dsimp [P_u] at hq_hi; linarith [hfu.2.2.2]
      have hk_lo_z : (-2 : ℤ) < k := by exact_mod_cast hk_lo_r
      have hk_hi_z : k < (2 : ℤ) := by exact_mod_cast hk_hi_r
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega

    let nearPairs : List (CombTri N₂ × ℤ) :=
      tris₂.flatMap (fun τ => ([(-1 : ℤ), 0, 1] : List ℤ).map (fun k => (τ, k)))
    let avoidPairs : List (CombTri N₂ × ℤ) :=
      nearPairs.filter (fun tk => decide (¬ (u ∈ dTriFinset tk.1 ∧ tk.2 = mStar u tk.1)))
    let K_avoid : Set (ℝ × ℝ) :=
      ⋃ tk ∈ avoidPairs, triHull2D (cut2eLiftTri2D pFund sh₁ sh₂ tk.1 tk.2)
    have hClosedTri : ∀ t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ), IsClosed (triHull2D t) := by
      intro t
      let Δ₂ : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}
      let ψ : ℝ × ℝ → ℝ × ℝ := fun p => (1 - p.1 - p.2) • t.1 + p.1 • t.2.1 + p.2 • t.2.2
      have hClΔ : IsClosed Δ₂ :=
        (isClosed_le continuous_const continuous_fst).inter
          ((isClosed_le continuous_const continuous_snd).inter
            (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
      have hCompBox : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
        isCompact_Icc.prod isCompact_Icc
      have hCompΔ : IsCompact Δ₂ := by
        refine IsCompact.of_isClosed_subset hCompBox hClΔ ?_
        rintro p ⟨hp1, hp2, hsum⟩
        exact ⟨⟨hp1, by linarith⟩, ⟨hp2, by linarith⟩⟩
      have hContψ : Continuous ψ := by
        dsimp [ψ]
        exact ((((continuous_const.sub continuous_fst).sub continuous_snd).smul continuous_const).add
          (continuous_fst.smul continuous_const)).add (continuous_snd.smul continuous_const)
      have hEqHull : triHull2D t = ψ '' Δ₂ := by
        apply Set.Subset.antisymm
        · have hSubV : ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) ⊆ ψ '' Δ₂ := by
            rintro x (rfl | rfl | rfl)
            · exact ⟨(0, 0), ⟨by norm_num, by norm_num, by norm_num⟩, by simp [ψ]⟩
            · exact ⟨(1, 0), ⟨by norm_num, by norm_num, by norm_num⟩, by simp [ψ]⟩
            · exact ⟨(0, 1), ⟨by norm_num, by norm_num, by norm_num⟩, by simp [ψ]⟩
          have hConvImg : Convex ℝ (ψ '' Δ₂) := by
            rintro _ ⟨p, ⟨hp1, hp2, hps⟩, rfl⟩ _ ⟨q, ⟨hq1, hq2, hqs⟩, rfl⟩ a b ha hb hab
            refine ⟨a • p + b • q, ⟨by simp; nlinarith, by simp; nlinarith, ?_⟩, ?_⟩
            · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
              calc a * p.1 + b * q.1 + (a * p.2 + b * q.2)
                  = a * (p.1 + p.2) + b * (q.1 + q.2) := by ring
                _ ≤ a * 1 + b * 1 := by nlinarith
                _ = 1 := by linarith
            · have h1 : (1 - (a • p + b • q).1 - (a • p + b • q).2) =
                  a * (1 - p.1 - p.2) + b * (1 - q.1 - q.2) := by
                simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
                linear_combination -hab
              dsimp only [ψ]
              rw [h1]
              ext <;> simp <;> ring
          exact convexHull_min hSubV hConvImg
        · rintro _ ⟨p, ⟨hp1, hp2, hps⟩, rfl⟩
          have hConvH : Convex ℝ (triHull2D t) := convex_convexHull ℝ _
          have h1 : t.1 ∈ triHull2D t := subset_convexHull ℝ _ (by simp)
          have h2 : t.2.1 ∈ triHull2D t := subset_convexHull ℝ _ (by simp)
          have h3 : t.2.2 ∈ triHull2D t := subset_convexHull ℝ _ (by simp)
          let s := p.1 + p.2
          rcases eq_or_lt_of_le (show 0 ≤ s by dsimp [s]; linarith) with hs0 | hs_pos
          · have hp1_0 : p.1 = 0 := by dsimp [s] at hs0; linarith
            have hp2_0 : p.2 = 0 := by dsimp [s] at hs0; linarith
            simpa [ψ, hp1_0, hp2_0] using h1
          · let Q := (p.1 / s) • t.2.1 + (p.2 / s) • t.2.2
            have hQ : Q ∈ triHull2D t :=
              hConvH h2 h3 (div_nonneg hp1 (le_of_lt hs_pos)) (div_nonneg hp2 (le_of_lt hs_pos))
                (by rw [← add_div]; exact div_self (ne_of_gt hs_pos))
            have hC : (1 - s) • t.1 + s • Q ∈ triHull2D t :=
              hConvH h1 hQ (by dsimp [s]; linarith) (le_of_lt hs_pos) (by ring)
            have hEq : (1 - s) • t.1 + s • Q = ψ p := by
              have hs_ne : s ≠ 0 := ne_of_gt hs_pos
              ext <;> {
                dsimp only [Q, ψ]
                simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
                field_simp [hs_ne]
                dsimp only [s]
                ring
              }
            rwa [← hEq]
      rw [hEqHull]
      exact (hCompΔ.image hContψ).isClosed
    have hClosedList : ∀ L : List (CombTri N₂ × ℤ),
        IsClosed (⋃ tk ∈ L, triHull2D (cut2eLiftTri2D pFund sh₁ sh₂ tk.1 tk.2)) := by
      intro L
      induction L with
      | nil => simp
      | cons hd tl ih =>
        have hEqUnion :
            (⋃ tk ∈ hd :: tl, triHull2D (cut2eLiftTri2D pFund sh₁ sh₂ tk.1 tk.2)) =
              triHull2D (cut2eLiftTri2D pFund sh₁ sh₂ hd.1 hd.2) ∪
                (⋃ tk ∈ tl, triHull2D (cut2eLiftTri2D pFund sh₁ sh₂ tk.1 tk.2)) := by
          ext x
          simp
        rw [hEqUnion]
        exact (hClosedTri _).union ih
    have hClosedAvoid : IsClosed K_avoid := hClosedList avoidPairs
    have hPu_not_avoid : P_u ∉ K_avoid := by
      intro hmem
      rcases Set.mem_iUnion₂.mp hmem with ⟨tk, htk_mem, hPu_tk⟩
      rcases List.mem_filter.mp htk_mem with ⟨htk_near, htk_dec⟩
      have hnot_star : ¬ (u ∈ dTriFinset tk.1 ∧ tk.2 = mStar u tk.1) :=
        of_decide_eq_true htk_dec
      rcases List.mem_flatMap.mp htk_near with ⟨τ, hτ_mem, hk_map⟩
      rcases List.mem_map.mp hk_map with ⟨k, _, rfl⟩
      exact hnot_star (hHullPin τ hτ_mem k hPu_tk)
    obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ :=
      Metric.isOpen_iff.mp hClosedAvoid.isOpen_compl P_u hPu_not_avoid
    refine ⟨min r₀ (1 / 4), lt_min hr₀_pos (by norm_num), ?_⟩
    intro q hq_ball hq_x
    obtain ⟨τ, hτ, k, hq_hull⟩ := hCov q hq_x
    have hq_14 : q ∈ Metric.ball P_u (1 / 4) :=
      Metric.ball_subset_ball (min_le_right r₀ (1 / 4)) hq_ball
    have hq_r0 : q ∈ Metric.ball P_u r₀ :=
      Metric.ball_subset_ball (min_le_left r₀ (1 / 4)) hq_ball
    have hk_near : k ∈ ([(-1 : ℤ), 0, 1] : List ℤ) := hBallNearK τ hτ k q hq_14 hq_hull
    have hpair_near : (τ, k) ∈ nearPairs :=
      List.mem_flatMap.mpr ⟨τ, hτ, List.mem_map.mpr ⟨k, hk_near, rfl⟩⟩
    have hstar_ok : u ∈ dTriFinset τ ∧ k = mStar u τ := by
      by_contra hbad
      have hpair_avoid : (τ, k) ∈ avoidPairs :=
        List.mem_filter.mpr ⟨hpair_near, decide_eq_true hbad⟩
      have hq_avoid : q ∈ K_avoid := Set.mem_iUnion₂.mpr ⟨(τ, k), hpair_avoid, hq_hull⟩
      exact hr₀_ball hq_r0 hq_avoid
    rw [hstar_ok.2] at hq_hull
    exact ⟨τ, hτ, hstar_ok.1, hq_hull⟩

  
  have hDetEast : ∀ u : Fin N₂, ∀ τ : CombTri N₂,
      det2D (1, -α) (e2 u τ) = d2 u τ ∧ det2D (e1 u τ) (1, -α) = -d1 u τ := by
    intro u τ
    constructor <;> { dsimp [det2D, d1, d2]; ring }

  have hDetWest : ∀ u : Fin N₂, ∀ τ : CombTri N₂,
      det2D (-1, α) (e2 u τ) = -d2 u τ ∧ det2D (e1 u τ) (-1, α) = d1 u τ := by
    intro u τ
    constructor <;> { dsimp [det2D, d1, d2]; ring }

  have hEastWestUnique : ∀ u : Fin N₂,
      ((pFund u).1 = (1 / 8 : ℝ) → ∀ τ ∈ tris₂, ¬ eastPred u τ) ∧
      ((pFund u).1 < (1 / 8 : ℝ) →
        ∃ τ₀ ∈ tris₂, eastPred u τ₀ ∧ ∀ τ ∈ tris₂, eastPred u τ → τ = τ₀) ∧
      ((pFund u).1 = -(1 / 8 : ℝ) → ∀ τ ∈ tris₂, ¬ westPred u τ) ∧
      (-(1 / 8 : ℝ) < (pFund u).1 →
        ∃ τ₀ ∈ tris₂, westPred u τ₀ ∧ ∀ τ ∈ tris₂, westPred u τ → τ = τ₀) := by
    intro u
    obtain ⟨r_base, hr_pos, hIso⟩ := hStarIso u
    let P_u := pFund u
    let stepBound : CombTri N₂ → ℝ :=
      fun τ => det2D (e1 u τ) (e2 u τ) / (2 * (|d2 u τ| + |d1 u τ| + 1))
    have hStepPos : ∀ τ ∈ tris₂, u ∈ dTriFinset τ → 0 < stepBound τ := by
      intro τ hτ hu
      have hΔ := (hLStarProps u τ hτ hu).2.2.2
      have hden : 0 < 2 * (|d2 u τ| + |d1 u τ| + 1) := by positivity
      exact div_pos hΔ hden
    have hStepInequality : ∀ τ ∈ tris₂, u ∈ dTriFinset τ → ∀ t : ℝ,
        0 < t → t ≤ stepBound τ →
        t * (|d2 u τ| + |d1 u τ|) < det2D (e1 u τ) (e2 u τ) := by
      intro τ hτ hu t ht htle
      have hΔ := (hLStarProps u τ hτ hu).2.2.2
      have hden_pos : 0 < |d2 u τ| + |d1 u τ| + 1 := by positivity
      have hmul : t * (2 * (|d2 u τ| + |d1 u τ| + 1)) ≤ det2D (e1 u τ) (e2 u τ) := by
        calc t * (2 * (|d2 u τ| + |d1 u τ| + 1))
            ≤ stepBound τ * (2 * (|d2 u τ| + |d1 u τ| + 1)) :=
              mul_le_mul_of_nonneg_right htle (by positivity)
          _ = det2D (e1 u τ) (e2 u τ) := by
              dsimp [stepBound]
              exact div_mul_cancel₀ _ (by positivity)
      have hstrict : 2 * (t * (|d2 u τ| + |d1 u τ|)) < t * (2 * (|d2 u τ| + |d1 u τ| + 1)) := by
        nlinarith [abs_nonneg (d2 u τ), abs_nonneg (d1 u τ)]
      linarith

    let T_star : List (CombTri N₂) := tris₂.filter (fun τ => decide (u ∈ dTriFinset τ))
    let t_init : ℝ := r_base / (2 * α)
    have ht_init_pos : 0 < t_init := div_pos hr_pos (by linarith)
    let t_raw : ℝ := T_star.foldr (fun τ acc => min (stepBound τ) acc) t_init
    have hFoldProps : ∀ L : List (CombTri N₂), (∀ τ ∈ L, 0 < stepBound τ) →
        let r := L.foldr (fun τ acc => min (stepBound τ) acc) t_init
        0 < r ∧ r ≤ t_init ∧ ∀ τ ∈ L, r ≤ stepBound τ := by
      intro L
      induction L with
      | nil =>
        intro _
        exact ⟨ht_init_pos, le_rfl, fun _ h => absurd h List.not_mem_nil⟩
      | cons hd tl ih =>
        intro hposL
        have hpos_hd : 0 < stepBound hd := hposL hd List.mem_cons_self
        obtain ⟨hpos_tl, hle_init_tl, hle_mem_tl⟩ :=
          ih (fun τ hτ => hposL τ (List.mem_cons_of_mem _ hτ))
        simp only [List.foldr_cons]
        refine ⟨lt_min hpos_hd hpos_tl, le_trans (min_le_right _ _) hle_init_tl, ?_⟩
        intro τ hτ
        rcases List.mem_cons.mp hτ with rfl | hτ_tl
        · exact min_le_left _ _
        · exact le_trans (min_le_right _ _) (hle_mem_tl τ hτ_tl)

    have ht_raw_props : 0 < t_raw ∧ t_raw ≤ t_init ∧
        ∀ τ ∈ tris₂, u ∈ dTriFinset τ → t_raw ≤ stepBound τ := by
      have hpos_star : ∀ τ ∈ T_star, 0 < stepBound τ := by
        intro τ hτ
        rcases List.mem_filter.mp hτ with ⟨hτ_mem, hu_dec⟩
        exact hStepPos τ hτ_mem (of_decide_eq_true hu_dec)
      obtain ⟨hp1, hp2, hp3⟩ := hFoldProps T_star hpos_star
      refine ⟨hp1, hp2, ?_⟩
      intro τ hτ hu
      exact hp3 τ (List.mem_filter.mpr ⟨hτ, decide_eq_true hu⟩)

    have ht_raw_ball : ∀ (v : ℝ × ℝ) (t : ℝ),
        (|v.1| = 1 ∧ |v.2| = α) → 0 < t → t ≤ t_raw →
        P_u + t • v ∈ Metric.ball P_u r_base := by
      rintro v t ⟨hv1, hv2⟩ ht htle
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
      have hd1_eq : |(P_u + t • v).1 - P_u.1| = t := by
        have : (P_u + t • v).1 - P_u.1 = t * v.1 := by simp
        rw [this, abs_mul, abs_of_pos ht, hv1, mul_one]
      have hd2_eq : |(P_u + t • v).2 - P_u.2| = t * α := by
        have : (P_u + t • v).2 - P_u.2 = t * v.2 := by simp
        rw [this, abs_mul, abs_of_pos ht, hv2]
      have htα_le : t * α ≤ r_base / 2 := by
        calc t * α ≤ t_raw * α := mul_le_mul_of_nonneg_right htle (le_of_lt hα_pos)
          _ ≤ t_init * α := mul_le_mul_of_nonneg_right ht_raw_props.2.1 (le_of_lt hα_pos)
          _ = r_base / 2 := by
              dsimp [t_init]
              field_simp [ne_of_gt hα_pos]
      have ht_le_tα : t ≤ t * α := by nlinarith [hα_ge1]
      rw [hd1_eq, hd2_eq]
      exact ⟨by linarith, by linarith⟩

    have hEastInInt : ∀ τ ∈ tris₂, eastPred u τ → ∀ t : ℝ,
        0 < t → t ≤ stepBound τ →
        P_u + t • (1, -α) ∈ interior (triHull2D (L_star u τ)) := by
      rintro τ hτ ⟨hu, hd1_neg, hd2_pos⟩ t ht htle
      obtain ⟨_, hHullEq, _, hΔ⟩ := hLStarProps u τ hτ hu
      obtain ⟨hde2, hde1⟩ := hDetEast u τ
      rw [hHullEq]
      refine hRayWedgeInterior P_u (e1 u τ) (e2 u τ) (1, -α) t hΔ ?_ ?_ ht ?_
      · linarith
      · linarith
      · rw [hde2, hde1]
        have habs : d2 u τ + (-d1 u τ) = |d2 u τ| + |d1 u τ| := by
          rw [abs_of_pos hd2_pos, abs_of_neg hd1_neg]
        rw [habs]
        exact hStepInequality τ hτ hu t ht htle

    have hWestInInt : ∀ τ ∈ tris₂, westPred u τ → ∀ t : ℝ,
        0 < t → t ≤ stepBound τ →
        P_u + t • (-1, α) ∈ interior (triHull2D (L_star u τ)) := by
      rintro τ hτ ⟨hu, hd1_pos, hd2_neg⟩ t ht htle
      obtain ⟨_, hHullEq, _, hΔ⟩ := hLStarProps u τ hτ hu
      obtain ⟨hdw2, hdw1⟩ := hDetWest u τ
      rw [hHullEq]
      refine hRayWedgeInterior P_u (e1 u τ) (e2 u τ) (-1, α) t hΔ ?_ ?_ ht ?_
      · linarith
      · linarith
      · rw [hdw2, hdw1]
        have habs : -d2 u τ + d1 u τ = |d2 u τ| + |d1 u τ| := by
          rw [abs_of_neg hd2_neg, abs_of_pos hd1_pos]
        rw [habs]
        exact hStepInequality τ hτ hu t ht htle

    refine ⟨?_, ?_, ?_, ?_⟩
    · 
      intro hx18 τ hτ hEast
      have hs_pos : 0 < stepBound τ := hStepPos τ hτ hEast.1
      have hq_int := hEastInInt τ hτ hEast (stepBound τ) hs_pos le_rfl
      have hq_hull : P_u + (stepBound τ) • (1, -α) ∈ triHull2D (L_star u τ) :=
        interior_subset hq_int
      have hqx := (hStripX τ hτ (mStar u τ) _ hq_hull).2
      have hqx_val : (P_u + (stepBound τ) • (1, -α)).1 = 1 / 8 + stepBound τ := by
        dsimp [P_u]; rw [hx18]; simp
      linarith
    · 
      intro hx_lt
      let t_p : ℝ := min t_raw ((1 / 8 - P_u.1) / 2)
      have htp_pos : 0 < t_p := lt_min ht_raw_props.1 (by dsimp [P_u]; linarith)
      have htp_raw : t_p ≤ t_raw := min_le_left _ _
      have htp_x : t_p ≤ (1 / 8 - P_u.1) / 2 := min_le_right _ _
      let q_p : ℝ × ℝ := P_u + t_p • (1, -α)
      have hqp_ball : q_p ∈ Metric.ball P_u r_base :=
        ht_raw_ball (1, -α) t_p ⟨by norm_num, by simp [abs_of_pos hα_pos]⟩ htp_pos htp_raw
      have hqp_x : -(1 / 8 : ℝ) ≤ q_p.1 ∧ q_p.1 ≤ 1 / 8 := by
        have hfu := (hFund u).1
        have hqpx : q_p.1 = P_u.1 + t_p := by simp [q_p]
        rw [hqpx]
        dsimp [P_u] at htp_x ⊢
        exact ⟨by linarith, by linarith⟩
      obtain ⟨τ₀, hτ₀, hu₀, hq₀_hull⟩ := hIso q_p hqp_ball hqp_x
      obtain ⟨_, hHullEq₀, _, hΔ₀⟩ := hLStarProps u τ₀ hτ₀ hu₀
      rw [hHullEq₀] at hq₀_hull
      obtain ⟨hne1, hne2⟩ := hCornerNeZero τ₀ hτ₀ u hu₀
      obtain ⟨hde2, hde1⟩ := hDetEast u τ₀
      obtain ⟨hw1, hw2⟩ := hRayWedgeNecessary P_u (e1 u τ₀) (e2 u τ₀) (1, -α) t_p hΔ₀ htp_pos hq₀_hull
      rw [hde2] at hw1
      rw [hde1] at hw2
      have hEast₀ : eastPred u τ₀ :=
        ⟨hu₀, lt_of_le_of_ne (by linarith) hne1, lt_of_le_of_ne hw1 hne2.symm⟩
      refine ⟨τ₀, hτ₀, hEast₀, ?_⟩
      intro τ hτ hEast
      have hq_int_τ : q_p ∈ interior (triHull2D (L_star u τ)) :=
        hEastInInt τ hτ hEast t_p htp_pos (le_trans htp_raw (ht_raw_props.2.2 τ hτ hEast.1))
      have hq_int_0 : q_p ∈ interior (triHull2D (L_star u τ₀)) :=
        hEastInInt τ₀ hτ₀ hEast₀ t_p htp_pos (le_trans htp_raw (ht_raw_props.2.2 τ₀ hτ₀ hu₀))
      by_contra hne_τ
      have hne_pair : (τ, mStar u τ) ≠ (τ₀, mStar u τ₀) := fun h => hne_τ (Prod.mk.inj h).1
      have hDisj := (hConf τ hτ (mStar u τ) τ₀ hτ₀ (mStar u τ₀)).1 hne_pair
      exact Set.disjoint_left.mp hDisj hq_int_τ hq_int_0
    · 
      intro hx_m18 τ hτ hWest
      have hs_pos : 0 < stepBound τ := hStepPos τ hτ hWest.1
      have hq_int := hWestInInt τ hτ hWest (stepBound τ) hs_pos le_rfl
      have hq_hull : P_u + (stepBound τ) • (-1, α) ∈ triHull2D (L_star u τ) :=
        interior_subset hq_int
      have hqx := (hStripX τ hτ (mStar u τ) _ hq_hull).1
      have hqx_val : (P_u + (stepBound τ) • (-1, α)).1 = -(1 / 8 : ℝ) - stepBound τ := by
        dsimp [P_u]; rw [hx_m18]; simp; ring
      linarith
    · 
      intro hx_gt
      let t_m : ℝ := min t_raw ((P_u.1 + 1 / 8) / 2)
      have htm_pos : 0 < t_m := lt_min ht_raw_props.1 (by dsimp [P_u]; linarith)
      have htm_raw : t_m ≤ t_raw := min_le_left _ _
      have htm_x : t_m ≤ (P_u.1 + 1 / 8) / 2 := min_le_right _ _
      let q_m : ℝ × ℝ := P_u + t_m • (-1, α)
      have hqm_ball : q_m ∈ Metric.ball P_u r_base :=
        ht_raw_ball (-1, α) t_m ⟨by norm_num, by simp [abs_of_pos hα_pos]⟩ htm_pos htm_raw
      have hqm_x : -(1 / 8 : ℝ) ≤ q_m.1 ∧ q_m.1 ≤ 1 / 8 := by
        have hfu := (hFund u).2.1
        have hqmx : q_m.1 = P_u.1 - t_m := by simp [q_m]; ring
        rw [hqmx]
        dsimp [P_u] at htm_x ⊢
        exact ⟨by linarith, by linarith⟩
      obtain ⟨τ₀, hτ₀, hu₀, hq₀_hull⟩ := hIso q_m hqm_ball hqm_x
      obtain ⟨_, hHullEq₀, _, hΔ₀⟩ := hLStarProps u τ₀ hτ₀ hu₀
      rw [hHullEq₀] at hq₀_hull
      obtain ⟨hne1, hne2⟩ := hCornerNeZero τ₀ hτ₀ u hu₀
      obtain ⟨hdw2, hdw1⟩ := hDetWest u τ₀
      obtain ⟨hw1, hw2⟩ := hRayWedgeNecessary P_u (e1 u τ₀) (e2 u τ₀) (-1, α) t_m hΔ₀ htm_pos hq₀_hull
      rw [hdw2] at hw1
      rw [hdw1] at hw2
      have hWest₀ : westPred u τ₀ :=
        ⟨hu₀, lt_of_le_of_ne hw2 hne1.symm, lt_of_le_of_ne (by linarith) hne2⟩
      refine ⟨τ₀, hτ₀, hWest₀, ?_⟩
      intro τ hτ hWest
      have hq_int_τ : q_m ∈ interior (triHull2D (L_star u τ)) :=
        hWestInInt τ hτ hWest t_m htm_pos (le_trans htm_raw (ht_raw_props.2.2 τ hτ hWest.1))
      have hq_int_0 : q_m ∈ interior (triHull2D (L_star u τ₀)) :=
        hWestInInt τ₀ hτ₀ hWest₀ t_m htm_pos (le_trans htm_raw (ht_raw_props.2.2 τ₀ hτ₀ hu₀))
      by_contra hne_τ
      have hne_pair : (τ, mStar u τ) ≠ (τ₀, mStar u τ₀) := fun h => hne_τ (Prod.mk.inj h).1
      have hDisj := (hConf τ hτ (mStar u τ) τ₀ hτ₀ (mStar u τ₀)).1 hne_pair
      exact Set.disjoint_left.mp hDisj hq_int_τ hq_int_0

  
  have hEastEval : ∀ u : Fin N₂,
      ∑ i : Fin tris₂.length, eastInd u i = if u ∈ cyc₂_p then 0 else 1 := by
    intro u
    obtain ⟨hEBdry, hEInt, _, _⟩ := hEastWestUnique u
    by_cases hu : u ∈ cyc₂_p
    · simp only [hu, ↓reduceIte]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      have hnot : ¬ eastPred u (tris₂[i.val]'i.isLt) :=
        hEBdry ((hChar_p u).mpr hu) _ (List.getElem_mem i.isLt)
      dsimp only [eastInd]
      simp only [hnot, ↓reduceIte]
    · simp only [hu, ↓reduceIte]
      have hx_ne : (pFund u).1 ≠ (1 / 8 : ℝ) := fun hx => hu ((hChar_p u).mp hx)
      have hx_lt : (pFund u).1 < (1 / 8 : ℝ) := lt_of_le_of_ne (hFund u).2.1 hx_ne
      obtain ⟨τ₀, hτ₀_mem, hτ₀_pred, hτ₀_uniq⟩ := hEInt hx_lt
      obtain ⟨idx₀, hidx₀_lt, hget₀⟩ := List.getElem_of_mem hτ₀_mem
      let i₀ : Fin tris₂.length := ⟨idx₀, hidx₀_lt⟩
      rw [Finset.sum_eq_single i₀]
      · dsimp only [eastInd, i₀]
        rw [hget₀]
        simp only [hτ₀_pred, ↓reduceIte]
      · intro i _ hne_i
        dsimp only [eastInd]
        have hnot_i : ¬ eastPred u (tris₂[i.val]'i.isLt) := by
          intro hpred_i
          have hEqVal : tris₂[i.val]'i.isLt = tris₂[i₀.val]'i₀.isLt := by
            dsimp only [i₀]
            rw [hget₀]
            exact hτ₀_uniq _ (List.getElem_mem i.isLt) hpred_i
          have hEqIdx : i.val = i₀.val :=
            (hTrisNodup.getElem_inj_iff (hi := i.isLt) (hj := i₀.isLt)).mp hEqVal
          exact hne_i (Fin.ext hEqIdx)
        simp only [hnot_i, ↓reduceIte]
      · intro hnot_univ
        exact absurd (Finset.mem_univ i₀) hnot_univ

  have hWestEval : ∀ u : Fin N₂,
      ∑ i : Fin tris₂.length, westInd u i = if u ∈ cyc₂_m then 0 else 1 := by
    intro u
    obtain ⟨_, _, hWBdry, hWInt⟩ := hEastWestUnique u
    by_cases hu : u ∈ cyc₂_m
    · simp only [hu, ↓reduceIte]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      have hnot : ¬ westPred u (tris₂[i.val]'i.isLt) :=
        hWBdry ((hChar_m u).mpr hu) _ (List.getElem_mem i.isLt)
      dsimp only [westInd]
      simp only [hnot, ↓reduceIte]
    · simp only [hu, ↓reduceIte]
      have hx_ne : (pFund u).1 ≠ -(1 / 8 : ℝ) := fun hx => hu ((hChar_m u).mp hx)
      have hx_gt : -(1 / 8 : ℝ) < (pFund u).1 := lt_of_le_of_ne (hFund u).1 hx_ne.symm
      obtain ⟨τ₀, hτ₀_mem, hτ₀_pred, hτ₀_uniq⟩ := hWInt hx_gt
      obtain ⟨idx₀, hidx₀_lt, hget₀⟩ := List.getElem_of_mem hτ₀_mem
      let i₀ : Fin tris₂.length := ⟨idx₀, hidx₀_lt⟩
      rw [Finset.sum_eq_single i₀]
      · dsimp only [westInd, i₀]
        rw [hget₀]
        simp only [hτ₀_pred, ↓reduceIte]
      · intro i _ hne_i
        dsimp only [westInd]
        have hnot_i : ¬ westPred u (tris₂[i.val]'i.isLt) := by
          intro hpred_i
          have hEqVal : tris₂[i.val]'i.isLt = tris₂[i₀.val]'i₀.isLt := by
            dsimp only [i₀]
            rw [hget₀]
            exact hτ₀_uniq _ (List.getElem_mem i.isLt) hpred_i
          have hEqIdx : i.val = i₀.val :=
            (hTrisNodup.getElem_inj_iff (hi := i.isLt) (hj := i₀.isLt)).mp hEqVal
          exact hne_i (Fin.ext hEqIdx)
        simp only [hnot_i, ↓reduceIte]
      · intro hnot_univ
        exact absurd (Finset.mem_univ i₀) hnot_univ

  have hCycleCompSum : ∀ cyc : List (Fin N₂), cyc.Nodup →
      ∑ u : Fin N₂, (if u ∈ cyc then (0 : ℤ) else 1) = (N₂ : ℤ) - (cyc.length : ℤ) := by
    intro cyc hnd
    have hpt : ∀ u : Fin N₂,
        (if u ∈ cyc then (0 : ℤ) else 1) + (if u ∈ cyc.toFinset then (1 : ℤ) else 0) = 1 := by
      intro u
      by_cases h : u ∈ cyc <;> simp [h]
    have hsum1 :
        (∑ u : Fin N₂, (if u ∈ cyc then (0 : ℤ) else 1)) +
        (∑ u : Fin N₂, (if u ∈ cyc.toFinset then (1 : ℤ) else 0)) = (N₂ : ℤ) := by
      rw [← Finset.sum_add_distrib]
      calc ∑ u : Fin N₂,
            ((if u ∈ cyc then (0 : ℤ) else 1) + (if u ∈ cyc.toFinset then (1 : ℤ) else 0))
          = ∑ _u : Fin N₂, (1 : ℤ) := Finset.sum_congr rfl (fun u _ => hpt u)
        _ = (N₂ : ℤ) := by simp
    have hsum_cyc : ∑ u : Fin N₂, (if u ∈ cyc.toFinset then (1 : ℤ) else 0) = (cyc.length : ℤ) := by
      rw [Finset.sum_boole]
      have hfilt : (Finset.univ : Finset (Fin N₂)).filter (· ∈ cyc.toFinset) = cyc.toFinset := by
        ext u; simp
      rw [hfilt, List.toFinset_card_of_nodup hnd]
    linarith

  rw [hDoubleSum,
      Finset.sum_congr rfl (fun u _ => hEastEval u),
      Finset.sum_congr rfl (fun u _ => hWestEval u),
      hCycleCompSum cyc₂_p hNodup_p,
      hCycleCompSum cyc₂_m hNodup_m]
  ring


theorem cut2eq_ori_annulus2_and_banchoff_euler : ∀ (N₁ : ℕ) (tris_ann : List (CombTri N₁)) (cyc_m cyc_p : List (Fin N₁))
      (z_m : Fin (cyc_m.length + 1) → ℝ) (z_p : Fin (cyc_p.length + 1) → ℝ)
      (M L_m L_p : ℕ) (z_m_sd : Fin (L_m + 1) → ℝ) (zp_sh : Fin (L_p + 1) → ℝ)
      (mTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (Ψ : ℝ × ℝ → (Fin N₁ → ℝ)),
      IsCut2EAParaPeriodicMesh tris_ann cyc_m cyc_p z_m z_p
        M L_m L_p z_m_sd zp_sh mTris Ψ →
      IsCut2EQLiftedStripBase (z_m_sd 0) (zp_sh 0) mTris Ψ →
      IsCut2EQQ8BdryAndPeriodicSpec z_m_sd zp_sh mTris →
      IsCut2EOriAnnulus2 (cut2eqNumVerts mTris) (cut2eqTris2 mTris)
        (cut2eqCyc2m z_m_sd mTris) (cut2eqCyc2p zp_sh mTris) :=
by
  intro N₁ tris_ann cyc_m cyc_p z_m z_p M L_m L_p z_m_sd zp_sh mTris Ψ hMesh hBase hQ8
  have ⟨_, _, _, _, hN₂_pos, hTris₂_ne, hCornersNe, hNodupF₂, _, hFundBounds, hLatticeInj,
      _, _, _, _, hGeom₀, hCov⟩ := hBase
  have ⟨hLm3, hLp3, hNodup_m, hNodup_p, hDisj_mp, _, _, hChar_m, hChar_p, hPerm, hConf⟩ := hQ8
  obtain ⟨hVertsUniv, hSkelConn, hDirNodup⟩ :=
    cut2eq_verts_univ_skel1_conn_and_dir_nodup N₁ tris_ann cyc_m cyc_p z_m z_p
      M L_m L_p z_m_sd zp_sh mTris Ψ hMesh hBase hQ8
  obtain ⟨hBdryIn, hRevIff, hBdryEdgesIff, hLkDegs, hDoubleCnt⟩ :=
    cut2eq_bdry_dir_link_degrees_and_double_count
      (cut2eqNumVerts mTris) (cut2eqTris2 mTris)
      (cut2eqCyc2m z_m_sd mTris) (cut2eqCyc2p zp_sh mTris)
      hNodupF₂ hCornersNe hLm3 hLp3 hNodup_m hNodup_p hDisj_mp hDirNodup hPerm
  have hLkConn :=
    cut2eq_punctured_strip_ball_link_conn
      (cut2eqNumVerts mTris) (cut2eqTris2 mTris)
      (cut2eqPFund mTris) (cut2eqSh1 mTris) (cut2eqSh2 mTris)
      hCornersNe hVertsUniv hFundBounds hLatticeInj hGeom₀
      (fun τ₁ h₁ k₁ τ₂ h₂ k₂ => (hConf τ₁ h₁ k₁ τ₂ h₂ k₂).2) hCov
  have hBanchoff :=
    cut2eq_banchoff_middle_vertex_face_count
      (cut2eqNumVerts mTris) (cut2eqTris2 mTris)
      (cut2eqCyc2m z_m_sd mTris) (cut2eqCyc2p zp_sh mTris)
      (cut2eqPFund mTris) (cut2eqSh1 mTris) (cut2eqSh2 mTris)
      hN₂_pos hNodupF₂ hCornersNe hVertsUniv hNodup_m hNodup_p
      hFundBounds hChar_m hChar_p hLatticeInj hGeom₀ hConf hCov
  have hEuler :
      ((cut2eqNumVerts mTris : ℤ) -
        ((surf2Edges (cut2eqNumVerts mTris) ((cut2eqTris2 mTris).map dTriFinset)).card : ℤ) +
        ((cut2eqTris2 mTris).length : ℤ)) = 0 := by
    omega
  exact ⟨hN₂_pos, hTris₂_ne, hNodupF₂, hCornersNe, hVertsUniv, hSkelConn,
    hLm3, hLp3, hNodup_m, hNodup_p, hDisj_mp, hDirNodup,
    hBdryIn, hRevIff, hBdryEdgesIff,
    fun v => ⟨hLkConn v, (hLkDegs v).1, (hLkDegs v).2⟩, hEuler⟩


theorem cut2eq_annulus_refinement_and_edge_chains : ∀ (N₁ : ℕ) (tris_ann : List (CombTri N₁)) (cyc_m cyc_p : List (Fin N₁))
      (z_m : Fin (cyc_m.length + 1) → ℝ) (z_p : Fin (cyc_p.length + 1) → ℝ)
      (M L_m L_p : ℕ) (z_m_sd : Fin (L_m + 1) → ℝ) (zp_sh : Fin (L_p + 1) → ℝ)
      (mTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (Ψ : ℝ × ℝ → (Fin N₁ → ℝ)),
      IsCut2EOriAnnulus2 N₁ tris_ann cyc_m cyc_p →
      IsCut2EAParaPeriodicMesh tris_ann cyc_m cyc_p z_m z_p
        M L_m L_p z_m_sd zp_sh mTris Ψ →
      IsCut2EQLiftedStripBase (z_m_sd 0) (zp_sh 0) mTris Ψ →
      IsCut2EQQ8BdryAndPeriodicSpec z_m_sd zp_sh mTris →
      IsCut2EOriAnnulus2 (cut2eqNumVerts mTris) (cut2eqTris2 mTris)
        (cut2eqCyc2m z_m_sd mTris) (cut2eqCyc2p zp_sh mTris) →
      IsCut2EAnnulusRefinement tris_ann cyc_m cyc_p z_m z_p
        (cut2eqNumVerts mTris) (cut2eqTris2 mTris)
        (cut2eqCyc2m z_m_sd mTris) (cut2eqCyc2p zp_sh mTris)
        (cut2eqIotaSurf (z_m_sd 0) (zp_sh 0) mTris Ψ)
        (cut2eqPFund mTris) :=
by
  intro N₁ tris_ann cyc_m cyc_p z_m z_p M L_m L_p z_m_sd zp_sh mTris Ψ
    hAnn hMesh hBase hQ8 hOri₂
  rcases hMesh with ⟨_hM4, _hLm3, _hLp3, hZm_last, hZp_last, hZm_mono, hZp_mono,
    _hShear, _hmTris_ne, hM_geom, _hM_disj, _hM_conf, hM_cov, _hM_Q8, _hM_perm,
    _hΨ_cont, hΨ_surj, hΨ_inj, _hΨ_seam, hΨ_verts, hΨ_aff, hΨ_bdry_m, hΨ_bdry_p⟩
  rcases hBase with ⟨hWrapStrip, hLiftHalf_mem, _hLiftHalf_id, hΨ_liftHalf,
    _hN₂_pos, _hTris₂_ne, hTau_dist, _hNodup_dTri, hPFund_inj, _hPFund_bounds,
    hLattice_inj, hPFund_orig, hPFund_tri, _hTriIdx_inj, hLift_eq, _hGeom0, _hCov⟩
  rcases hQ8 with ⟨_hCyc2m_len, _hCyc2p_len, _hCyc2m_nodup, _hCyc2p_nodup,
    _hCyc2_disj, hCyc2m_spec, hCyc2p_spec, _hWest_iff, _hEast_iff, _hPerm_edges, hConf⟩
  set zm0 := z_m_sd 0
  set zp0_sh := zp_sh 0
  set N₂ := cut2eqNumVerts mTris
  set tris₂ := cut2eqTris2 mTris
  set cyc₂_m := cut2eqCyc2m z_m_sd mTris
  set cyc₂_p := cut2eqCyc2p zp_sh mTris
  set pFund := cut2eqPFund mTris
  set sh₁ := cut2eqSh1 mTris
  set sh₂ := cut2eqSh2 mTris
  set ι_surf := cut2eqIotaSurf zm0 zp0_sh mTris Ψ
  let S_fund := cut2eaFundSet zm0 zp0_sh
  let S_half := cut2eaHalfFundSet zm0 zp0_sh
  let F₁_std := tris_ann.map dTriFinset
  let F₂_std := tris₂.map dTriFinset
  have hNodup₁ : F₁_std.Nodup := hAnn.2.2.1
  have hDist₁ : ∀ σ ∈ tris_ann, σ.1 ≠ σ.2.1 ∧ σ.2.1 ≠ σ.2.2 ∧ σ.2.2 ≠ σ.1 :=
    hAnn.2.2.2.1
  have hMapInjOfNodup : ∀ {α β : Type} {l : List α} {f : α → β},
      (l.map f).Nodup → ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b := by
    intro α β l f hnd
    induction l with
    | nil => intro a ha; cases ha
    | cons hd tl ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      intro a ha b hb hfab
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exfalso; exact hnd.1 (hfab ▸ List.mem_map_of_mem hb')
      · exfalso; exact hnd.1 (hfab.symm ▸ List.mem_map_of_mem ha')
      · exact ih hnd.2 a ha' b hb' hfab
  have hConvFund : Convex ℝ S_fund := by
    rintro x ⟨hx1a, hx1b, hx2a, hx2b⟩ y ⟨hy1a, hy1b, hy2a, hy2b⟩ a b ha hb hab
    have hseam : cut2eaSeamLine zm0 zp0_sh (a * x.1 + b * y.1) =
        a * cut2eaSeamLine zm0 zp0_sh x.1 + b * cut2eaSeamLine zm0 zp0_sh y.1 := by
      have ha_eq : a = 1 - b := by linarith
      unfold cut2eaSeamLine
      rw [ha_eq]
      ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · change -(1 / 8 : ℝ) ≤ a * x.1 + b * y.1; nlinarith
    · change a * x.1 + b * y.1 ≤ 1 / 8; nlinarith
    · change cut2eaSeamLine zm0 zp0_sh (a * x.1 + b * y.1) ≤ a * x.2 + b * y.2
      rw [hseam]; nlinarith
    · change a * x.2 + b * y.2 ≤ cut2eaSeamLine zm0 zp0_sh (a * x.1 + b * y.1) + 1
      rw [hseam]; nlinarith
  have hTriVerts_fund : ∀ T ∈ mTris, tri2Verts T ⊆ S_fund := by
    intro T hT q hq
    obtain ⟨h1, h2, h3, _⟩ := hM_geom T hT
    rcases hq with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
  have hTriHull_fund : ∀ T ∈ mTris, triHull2D T ⊆ S_fund :=
    fun T hT => convexHull_min (hTriVerts_fund T hT) hConvFund
  have hCombo3_gen : ∀ {E : Type} [AddCommGroup E] [Module ℝ E]
      {S : Set E} {v₀ v₁ v₂ : E} {α β γ : ℝ},
      Convex ℝ S → 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      v₀ ∈ S → v₁ ∈ S → v₂ ∈ S → α • v₀ + β • v₁ + γ • v₂ ∈ S := by
    intro E _ _ S v₀ v₁ v₂ α β γ hConv hα hβ hγ hsum hv₀ hv₁ hv₂
    rcases eq_or_lt_of_le (add_nonneg hα hβ) with hab0 | hab_pos
    · have hα0 : α = 0 := by linarith
      have hβ0 : β = 0 := by linarith
      have hγ1 : γ = 1 := by linarith
      subst hα0; subst hβ0; subst hγ1
      simpa using hv₂
    · have hq : (α / (α + β)) • v₀ + (β / (α + β)) • v₁ ∈ S :=
        hConv hv₀ hv₁ (div_nonneg hα (le_of_lt hab_pos)) (div_nonneg hβ (le_of_lt hab_pos))
          (by rw [← add_div, div_self (ne_of_gt hab_pos)])
      have hcomb : (α + β) • ((α / (α + β)) • v₀ + (β / (α + β)) • v₁) + γ • v₂ ∈ S :=
        hConv hq hv₂ (le_of_lt hab_pos) hγ (by linarith)
      have heq : (α + β) • ((α / (α + β)) • v₀ + (β / (α + β)) • v₁) + γ • v₂ =
          α • v₀ + β • v₁ + γ • v₂ := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ (ne_of_gt hab_pos),
            mul_div_cancel₀ _ (ne_of_gt hab_pos)]
      rwa [heq] at hcomb
  have hTriHull_bary : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (p : ℝ × ℝ),
      p ∈ triHull2D T ↔
      ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
        p = α • T.1 + β • T.2.1 + γ • T.2.2 := by
    intro T p
    constructor
    · intro hp
      let B : Set (ℝ × ℝ) :=
        {x | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
          x = α • T.1 + β • T.2.1 + γ • T.2.2}
      have hSub : ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) ⊆ B := by
        rintro x (rfl | rfl | rfl)
        · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩
      have hConvB : Convex ℝ B := by
        rintro x ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hs₁, rfl⟩
               y ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hs₂, rfl⟩ a b ha hb hab
        refine ⟨a * α₁ + b * α₂, a * β₁ + b * β₂, a * γ₁ + b * γ₂,
          by positivity, by positivity, by positivity, by nlinarith, ?_⟩
        ext <;> dsimp <;> ring
      exact convexHull_min hSub hConvB hp
    · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      exact hCombo3_gen (convex_convexHull ℝ _) hα hβ hγ hsum
        (subset_convexHull ℝ _ (Or.inl rfl))
        (subset_convexHull ℝ _ (Or.inr (Or.inl rfl)))
        (subset_convexHull ℝ _ (Or.inr (Or.inr rfl)))
  have hBaryUniq : ∀ (A B C : ℝ × ℝ), 0 < det2D (B - A) (C - A) →
      ∀ (α₁ β₁ γ₁ α₂ β₂ γ₂ : ℝ),
        α₁ + β₁ + γ₁ = 1 → α₂ + β₂ + γ₂ = 1 →
        α₁ • A + β₁ • B + γ₁ • C = α₂ • A + β₂ • B + γ₂ • C →
        α₁ = α₂ ∧ β₁ = β₂ ∧ γ₁ = γ₂ := by
    intro A B C hdet α₁ β₁ γ₁ α₂ β₂ γ₂ hs₁ hs₂ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp at h1 h2
    have hα₁ : α₁ = 1 - β₁ - γ₁ := by linarith
    have hα₂ : α₂ = 1 - β₂ - γ₂ := by linarith
    rw [hα₁, hα₂] at h1 h2
    have hβ_det : (β₁ - β₂) * det2D (B - A) (C - A) = 0 := by
      dsimp [det2D]; linear_combination (C.2 - A.2) * h1 - (C.1 - A.1) * h2
    have hγ_det : (γ₁ - γ₂) * det2D (B - A) (C - A) = 0 := by
      dsimp [det2D]; linear_combination -(B.2 - A.2) * h1 + (B.1 - A.1) * h2
    have hβ_eq : β₁ = β₂ := by
      rcases mul_eq_zero.mp hβ_det with h | h <;> linarith
    have hγ_eq : γ₁ = γ₂ := by
      rcases mul_eq_zero.mp hγ_det with h | h <;> linarith
    exact ⟨by linarith, hβ_eq, hγ_eq⟩
  have hRotFinset : ∀ {α : Type} [DecidableEq α] (x y z : α),
      ({x, y, z} : Finset α) = {y, z, x} := by
    intro α _ x y z; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hIota_single : ∀ u : Fin N₂,
      ι_surf (Pi.single u 1) = Ψ (cut2eqLiftHalf zm0 zp0_sh (pFund u)) := by
    intro u
    change ∑ v : Fin N₂, ((Pi.single u 1 : Fin N₂ → ℝ) v) •
      Ψ (cut2eqLiftHalf zm0 zp0_sh (pFund v)) = Ψ (cut2eqLiftHalf zm0 zp0_sh (pFund u))
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hvu; rw [Pi.single_eq_of_ne hvu, zero_smul]
    · intro hu; exact absurd (Finset.mem_univ u) hu
  have hIota_tri : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (hT : T ∈ mTris),
      let τ := cut2eqTriOfMem mTris T hT
      ι_surf (Pi.single τ.1 1) = Ψ T.1 ∧
      ι_surf (Pi.single τ.2.1 1) = Ψ T.2.1 ∧
      ι_surf (Pi.single τ.2.2 1) = Ψ T.2.2 := by
    intro T hT
    obtain ⟨hp1, hp2, hp3⟩ := hPFund_tri T hT
    obtain ⟨hf1, hf2, hf3, _⟩ := hM_geom T hT
    refine ⟨?_, ?_, ?_⟩
    · rw [hIota_single, hp1, (hWrapStrip T.1).2.2.2.1, hΨ_liftHalf T.1 hf1]
    · rw [hIota_single, hp2, (hWrapStrip T.2.1).2.2.2.1, hΨ_liftHalf T.2.1 hf2]
    · rw [hIota_single, hp3, (hWrapStrip T.2.2).2.2.2.1, hΨ_liftHalf T.2.2 hf3]
  have hAff3 : ∀ (A : (ℝ × ℝ) →ᵃ[ℝ] (Fin N₁ → ℝ)) (q₀ q₁ q₂ : ℝ × ℝ) (α β γ : ℝ),
      α + β + γ = 1 →
      A (α • q₀ + β • q₁ + γ • q₂) = α • A q₀ + β • A q₁ + γ • A q₂ := by
    intro A q₀ q₁ q₂ α β γ hsum
    have hq1 : A q₁ = A.linear (q₁ - q₀) + A q₀ := by
      have h := A.map_vadd q₀ (q₁ - q₀)
      simpa [vadd_eq_add] using h
    have hq2 : A q₂ = A.linear (q₂ - q₀) + A q₀ := by
      have h := A.map_vadd q₀ (q₂ - q₀)
      simpa [vadd_eq_add] using h
    have hcomb : α • q₀ + β • q₁ + γ • q₂ = (β • (q₁ - q₀) + γ • (q₂ - q₀)) +ᵥ q₀ := by
      have hα : α = 1 - β - γ := by linarith
      ext <;> simp [vadd_eq_add, hα] <;> ring
    rw [hcomb, A.map_vadd, vadd_eq_add, map_add, map_smul, map_smul]
    ext i
    have h1i := congrFun hq1 i
    have h2i := congrArg (fun f => f i) hq2
    dsimp at h1i h2i ⊢
    linear_combination -β * h1i - γ * h2i + (A q₀ i) * hsum.symm
  have hPsi_bary : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (hT : T ∈ mTris)
      (τ : CombTri N₂), cut2eqTriOfMem mTris T hT = τ →
      ∀ (α β γ : ℝ), 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      Ψ (α • T.1 + β • T.2.1 + γ • T.2.2) =
        ι_surf (α • Pi.single τ.1 1 + β • Pi.single τ.2.1 1 + γ • Pi.single τ.2.2 1) := by
    rintro T hT _ rfl α β γ hα hβ hγ hsum
    obtain ⟨⟨A, hEqOn⟩, _⟩ := hΨ_aff T hT
    have hp_in : α • T.1 + β • T.2.1 + γ • T.2.2 ∈ triHull2D T :=
      (hTriHull_bary T _).mpr ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    have h0 : Ψ T.1 = A T.1 := hEqOn (subset_convexHull ℝ _ (Or.inl rfl))
    have h1 : Ψ T.2.1 = A T.2.1 := hEqOn (subset_convexHull ℝ _ (Or.inr (Or.inl rfl)))
    have h2 : Ψ T.2.2 = A T.2.2 := hEqOn (subset_convexHull ℝ _ (Or.inr (Or.inr rfl)))
    obtain ⟨hi0, hi1, hi2⟩ := hIota_tri T hT
    rw [hEqOn hp_in, hAff3 A T.1 T.2.1 T.2.2 α β γ hsum, ← h0, ← h1, ← h2, ← hi0, ← hi1, ← hi2]
    simp only [map_add, map_smul]
  have hSimplex3_decomp : ∀ {n : ℕ} (u₀ u₁ u₂ : Fin n),
      u₀ ≠ u₁ → u₁ ≠ u₂ → u₂ ≠ u₀ →
      ∀ w : Fin n → ℝ, w ∈ simplexCarrier n {u₀, u₁, u₂} ↔
        0 ≤ w u₀ ∧ 0 ≤ w u₁ ∧ 0 ≤ w u₂ ∧ w u₀ + w u₁ + w u₂ = 1 ∧
        w = w u₀ • Pi.single u₀ 1 + w u₁ • Pi.single u₁ 1 + w u₂ • Pi.single u₂ 1 := by
    intro n u₀ u₁ u₂ hd01 hd12 hd20 w
    constructor
    · rintro ⟨hnn, hsum, hzero⟩
      have hsub_sum : ∑ i : Fin n, w i = ∑ i ∈ ({u₀, u₁, u₂} : Finset (Fin n)), w i :=
        (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hzero i hi)).symm
      rw [hsub_sum, Finset.sum_insert (by simp [hd01, hd20.symm]),
          Finset.sum_insert (by simp [hd12]), Finset.sum_singleton] at hsum
      refine ⟨hnn u₀, hnn u₁, hnn u₂, by linarith, ?_⟩
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hi0 : i = u₀
      · subst hi0; simp [hd01, hd20.symm]
      · by_cases hi1 : i = u₁
        · subst hi1; simp [hi0, hd12]
        · by_cases hi2 : i = u₂
          · subst hi2; simp [hi0, hi1]
          · have hnot : i ∉ ({u₀, u₁, u₂} : Finset (Fin n)) := by simp [hi0, hi1, hi2]
            rw [hzero i hnot]; simp [hi0, hi1, hi2]
    · rintro ⟨h0, h1, h2, hsum, hw_eq⟩
      refine ⟨?_, ?_, ?_⟩
      · intro i; rw [hw_eq]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hi0 : i = u₀
        · subst hi0; simp [hd01, hd20.symm, h0]
        · by_cases hi1 : i = u₁
          · subst hi1; simp [hi0, hd12, h1]
          · by_cases hi2 : i = u₂
            · subst hi2; simp [hi0, hi1, h2]
            · simp [hi0, hi1, hi2]
      · have hzero : ∀ i : Fin n, i ∉ ({u₀, u₁, u₂} : Finset (Fin n)) → w i = 0 := by
          intro i hi; rw [hw_eq]
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          simp [hi.1, hi.2.1, hi.2.2]
        rw [← Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hzero i hi),
            Finset.sum_insert (by simp [hd01, hd20.symm]),
            Finset.sum_insert (by simp [hd12]), Finset.sum_singleton]
        linarith
      · intro i hi; rw [hw_eq]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [hi.1, hi.2.1, hi.2.2]
  have hCombo3_simplex : ∀ {n : ℕ} (u₀ u₁ u₂ : Fin n),
      u₀ ≠ u₁ → u₁ ≠ u₂ → u₂ ≠ u₀ →
      ∀ (α β γ : ℝ), 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
        α • Pi.single u₀ (1 : ℝ) + β • Pi.single u₁ 1 + γ • Pi.single u₂ 1 ∈
          simplexCarrier n {u₀, u₁, u₂} := by
    intro n u₀ u₁ u₂ hd01 hd12 hd20 α β γ hα hβ hγ hsum
    let w := α • Pi.single u₀ (1 : ℝ) + β • Pi.single u₁ 1 + γ • Pi.single u₂ 1
    have hw0 : w u₀ = α := by dsimp [w]; simp [hd01, hd20.symm]
    have hw1 : w u₁ = β := by dsimp [w]; simp [hd01.symm, hd12]
    have hw2 : w u₂ = γ := by dsimp [w]; simp [hd20, hd12.symm]
    exact (hSimplex3_decomp u₀ u₁ u₂ hd01 hd12 hd20 w).mpr
      ⟨hw0 ▸ hα, hw1 ▸ hβ, hw2 ▸ hγ, by linarith, by rw [hw0, hw1, hw2]⟩
  have hSingle_mem_carrier2 : ∀ u : Fin N₂, Pi.single u (1 : ℝ) ∈ surf2Carrier N₂ F₂_std := by
    intro u
    obtain ⟨T, hT, q, hq, hq_eq⟩ := hPFund_orig u
    let τ := cut2eqTriOfMem mTris T hT
    have hτ_in : τ ∈ tris₂ := List.mem_map.mpr ⟨⟨T, hT⟩, List.mem_attach _ _, rfl⟩
    obtain ⟨hp1, hp2, hp3⟩ := hPFund_tri T hT
    have hu_in : u ∈ dTriFinset τ := by
      rcases hq with rfl | rfl | rfl
      · have : u = τ.1 := hPFund_inj (hq_eq.symm.trans hp1.symm); simp [dTriFinset, this]
      · have : u = τ.2.1 := hPFund_inj (hq_eq.symm.trans hp2.symm); simp [dTriFinset, this]
      · have : u = τ.2.2 := hPFund_inj (hq_eq.symm.trans hp3.symm); simp [dTriFinset, this]
    refine ⟨dTriFinset τ, List.mem_map_of_mem hτ_in, ?_⟩
    refine ⟨fun i => ?_, ?_, fun i hi => Pi.single_eq_of_ne (fun h => by subst h; exact hi hu_in) _⟩
    · by_cases h : i = u
      · subst h; simp
      · simp [h]
    · rw [Finset.sum_eq_single u]
      · simp
      · intro v _ hv; simp [hv]
      · intro hu; exact absurd (Finset.mem_univ u) hu
  have hR2 : Set.InjOn ι_surf (surf2Carrier N₂ F₂_std) := by
    intro z₁ hz₁ z₂ hz₂ hIota_eq
    rcases hz₁ with ⟨f₁, hf₁_mem, hz₁_sim⟩
    rcases hz₂ with ⟨f₂, hf₂_mem, hz₂_sim⟩
    rcases List.mem_map.mp hf₁_mem with ⟨τ₁, hτ₁_mem, rfl⟩
    rcases List.mem_map.mp hf₂_mem with ⟨τ₂, hτ₂_mem, rfl⟩
    obtain ⟨hd1_01, hd1_12, hd1_20⟩ := hTau_dist τ₁ hτ₁_mem
    obtain ⟨hd2_01, hd2_12, hd2_20⟩ := hTau_dist τ₂ hτ₂_mem
    rcases List.mem_map.mp hτ₁_mem with ⟨⟨T₁, hT₁⟩, _, hτ₁_eq⟩
    rcases List.mem_map.mp hτ₂_mem with ⟨⟨T₂, hT₂⟩, _, hτ₂_eq⟩
    dsimp only at hτ₁_eq hτ₂_eq
    obtain ⟨hα₁, hβ₁, hγ₁, hsum₁, hz₁_eq⟩ :=
      (hSimplex3_decomp τ₁.1 τ₁.2.1 τ₁.2.2 hd1_01 hd1_12 hd1_20 z₁).mp hz₁_sim
    obtain ⟨hα₂, hβ₂, hγ₂, hsum₂, hz₂_eq⟩ :=
      (hSimplex3_decomp τ₂.1 τ₂.2.1 τ₂.2.2 hd2_01 hd2_12 hd2_20 z₂).mp hz₂_sim
    set α₁ := z₁ τ₁.1; set β₁ := z₁ τ₁.2.1; set γ₁ := z₁ τ₁.2.2
    set α₂ := z₂ τ₂.1; set β₂ := z₂ τ₂.2.1; set γ₂ := z₂ τ₂.2.2
    let p₁ := α₁ • T₁.1 + β₁ • T₁.2.1 + γ₁ • T₁.2.2
    let p₂ := α₂ • T₂.1 + β₂ • T₂.2.1 + γ₂ • T₂.2.2
    have hp₁_fund : p₁ ∈ S_fund :=
      hTriHull_fund T₁ hT₁ ((hTriHull_bary T₁ p₁).mpr ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hsum₁, rfl⟩)
    have hp₂_fund : p₂ ∈ S_fund :=
      hTriHull_fund T₂ hT₂ ((hTriHull_bary T₂ p₂).mpr ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hsum₂, rfl⟩)
    have hΨ_p₁ : Ψ p₁ = ι_surf z₁ := by
      have h := hPsi_bary T₁ hT₁ τ₁ hτ₁_eq α₁ β₁ γ₁ hα₁ hβ₁ hγ₁ hsum₁
      rwa [← hz₁_eq] at h
    have hΨ_p₂ : Ψ p₂ = ι_surf z₂ := by
      have h := hPsi_bary T₂ hT₂ τ₂ hτ₂_eq α₂ β₂ γ₂ hα₂ hβ₂ hγ₂ hsum₂
      rwa [← hz₂_eq] at h
    have hp₁_half : cut2eqLiftHalf zm0 zp0_sh p₁ ∈ S_half :=
      hLiftHalf_mem p₁ ⟨hp₁_fund.1, hp₁_fund.2.1⟩
    have hp₂_half : cut2eqLiftHalf zm0 zp0_sh p₂ ∈ S_half :=
      hLiftHalf_mem p₂ ⟨hp₂_fund.1, hp₂_fund.2.1⟩
    have hp_tilde_eq : cut2eqLiftHalf zm0 zp0_sh p₁ = cut2eqLiftHalf zm0 zp0_sh p₂ :=
      hΨ_inj hp₁_half hp₂_half
        (by rw [hΨ_liftHalf p₁ hp₁_fund, hΨ_liftHalf p₂ hp₂_fund, hΨ_p₁, hΨ_p₂, hIota_eq])
    let p_tilde := cut2eqLiftHalf zm0 zp0_sh p₁
    let k₁ : ℤ := Int.floor (cut2eaSeamLine zm0 zp0_sh p₁.1 - p₁.2) + 1
    let k₂ : ℤ := Int.floor (cut2eaSeamLine zm0 zp0_sh p₂.1 - p₂.2) + 1
    let m₁ : ℤ := (cut2eqWrapStrip T₁.1).2 + k₁
    let m₂ : ℤ := (cut2eqWrapStrip T₂.1).2 + k₂
    let L₁ := cut2eLiftTri2D pFund sh₁ sh₂ τ₁ m₁
    let L₂ := cut2eLiftTri2D pFund sh₁ sh₂ τ₂ m₂
    have hL₁_shift : L₁ = cut2eqShiftTri T₁ k₁ := by
      dsimp [L₁]; rw [← hτ₁_eq, hLift_eq T₁ hT₁ m₁]
      congr 1; dsimp [m₁]; omega
    have hL₂_shift : L₂ = cut2eqShiftTri T₂ k₂ := by
      dsimp [L₂]; rw [← hτ₂_eq, hLift_eq T₂ hT₂ m₂]
      congr 1; dsimp [m₂]; omega
    have hp_tilde_L₁ : p_tilde = α₁ • L₁.1 + β₁ • L₁.2.1 + γ₁ • L₁.2.2 := by
      have hp1_eq : p_tilde = cut2eAddZ1 p₁ k₁ := rfl
      rw [hp1_eq, hL₁_shift]
      refine Prod.ext ?_ ?_
      · dsimp [p₁, cut2eqShiftTri, cut2eAddZ1]
      · dsimp [p₁, cut2eqShiftTri, cut2eAddZ1]
        linear_combination -(k₁ : ℝ) * hsum₁
    have hp_tilde_L₂ : p_tilde = α₂ • L₂.1 + β₂ • L₂.2.1 + γ₂ • L₂.2.2 := by
      have hp2_eq : p_tilde = cut2eAddZ1 p₂ k₂ := hp_tilde_eq
      rw [hp2_eq, hL₂_shift]
      refine Prod.ext ?_ ?_
      · dsimp [p₂, cut2eqShiftTri, cut2eAddZ1]
      · dsimp [p₂, cut2eqShiftTri, cut2eAddZ1]
        linear_combination -(k₂ : ℝ) * hsum₂
    have hdet_L₁ : 0 < det2D (L₁.2.1 - L₁.1) (L₁.2.2 - L₁.1) := by
      have heq : det2D (L₁.2.1 - L₁.1) (L₁.2.2 - L₁.1) = det2D (T₁.2.1 - T₁.1) (T₁.2.2 - T₁.1) := by
        rw [hL₁_shift]; dsimp [cut2eqShiftTri, cut2eAddZ1, det2D]; ring
      rw [heq]; exact (hM_geom T₁ hT₁).2.2.2.2.2.2.2.2.2
    have hdet_L₂ : 0 < det2D (L₂.2.1 - L₂.1) (L₂.2.2 - L₂.1) := by
      have heq : det2D (L₂.2.1 - L₂.1) (L₂.2.2 - L₂.1) = det2D (T₂.2.1 - T₂.1) (T₂.2.2 - T₂.1) := by
        rw [hL₂_shift]; dsimp [cut2eqShiftTri, cut2eAddZ1, det2D]; ring
      rw [heq]; exact (hM_geom T₂ hT₂).2.2.2.2.2.2.2.2.2
    let S := tri2Verts L₁ ∩ tri2Verts L₂
    have hp_tilde_S : p_tilde ∈ convexHull ℝ S := by
      rw [← (hConf τ₁ hτ₁_mem m₁ τ₂ hτ₂_mem m₂).2]
      exact ⟨(hTriHull_bary L₁ p_tilde).mpr ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hsum₁, hp_tilde_L₁⟩,
             (hTriHull_bary L₂ p_tilde).mpr ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hsum₂, hp_tilde_L₂⟩⟩
    have hSupp₁ : (L₁.1 ∉ S → α₁ = 0) ∧ (L₁.2.1 ∉ S → β₁ = 0) ∧ (L₁.2.2 ∉ S → γ₁ = 0) := by
      let C_S : Set (ℝ × ℝ) :=
        {x | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
          (L₁.1 ∉ S → a = 0) ∧ (L₁.2.1 ∉ S → b = 0) ∧ (L₁.2.2 ∉ S → c = 0) ∧
          x = a • L₁.1 + b • L₁.2.1 + c • L₁.2.2}
      have hSubC : S ⊆ C_S := by
        intro q hq
        rcases hq.1 with rfl | rfl | rfl
        · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num,
            fun h => absurd hq h, fun _ => rfl, fun _ => rfl, by simp⟩
        · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num,
            fun _ => rfl, fun h => absurd hq h, fun _ => rfl, by simp⟩
        · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num,
            fun _ => rfl, fun _ => rfl, fun h => absurd hq h, by simp⟩
      have hConvC : Convex ℝ C_S := by
        rintro x ⟨a₁, b₁, c₁, ha₁, hb₁, hc₁, hs₁, h0₁, h1₁, h2₁, rfl⟩
               y ⟨a₂, b₂, c₂, ha₂, hb₂, hc₂, hs₂, h0₂, h1₂, h2₂, rfl⟩ t₁ t₂ ht₁ ht₂ hts
        refine ⟨t₁ * a₁ + t₂ * a₂, t₁ * b₁ + t₂ * b₂, t₁ * c₁ + t₂ * c₂,
          by positivity, by positivity, by positivity, by nlinarith,
          fun h => by rw [h0₁ h, h0₂ h]; ring,
          fun h => by rw [h1₁ h, h1₂ h]; ring,
          fun h => by rw [h2₁ h, h2₂ h]; ring, ?_⟩
        ext <;> dsimp <;> ring
      obtain ⟨a, b, c, _, _, _, hs_abc, ha0, hb0, hc0, hp_abc⟩ :=
        convexHull_min hSubC hConvC hp_tilde_S
      obtain ⟨rfl, rfl, rfl⟩ :=
        hBaryUniq L₁.1 L₁.2.1 L₁.2.2 hdet_L₁ α₁ β₁ γ₁ a b c hsum₁ hs_abc
          (hp_tilde_L₁.symm.trans hp_abc)
      exact ⟨ha0, hb0, hc0⟩
    have hL₂_dist : L₂.1 ≠ L₂.2.1 ∧ L₂.2.1 ≠ L₂.2.2 ∧ L₂.2.2 ≠ L₂.1 := by
      refine ⟨fun h => hd2_01 (hLattice_inj _ _ _ _ h).1,
              fun h => hd2_12 (hLattice_inj _ _ _ _ h).1,
              fun h => hd2_20 (hLattice_inj _ _ _ _ h).1⟩
    let w_pt (q : ℝ × ℝ) : ℝ :=
      (if q = L₁.1 then α₁ else 0) +
      (if q = L₁.2.1 then β₁ else 0) +
      (if q = L₁.2.2 then γ₁ else 0)
    have hSlotContrib : ∀ (Q : ℝ × ℝ) (wt : ℝ),
        Q ∈ tri2Verts L₁ → (Q ∉ S → wt = 0) →
        ((if L₂.1 = Q then wt else 0) + (if L₂.2.1 = Q then wt else 0) +
          (if L₂.2.2 = Q then wt else 0) = wt) ∧
        ((if L₂.1 = Q then wt else 0) • L₂.1 + (if L₂.2.1 = Q then wt else 0) • L₂.2.1 +
          (if L₂.2.2 = Q then wt else 0) • L₂.2.2 = wt • Q) := by
      intro Q wt hQ_L₁ hwt0
      obtain ⟨hne01, hne12, hne20⟩ := hL₂_dist
      by_cases hQ_L₂ : Q ∈ tri2Verts L₂
      · rcases hQ_L₂ with rfl | rfl | rfl
        · simp [hne01.symm, hne20]
        · simp [hne01, hne12.symm]
        · simp [hne20.symm, hne12]
      · have hwt_eq0 : wt = 0 := hwt0 (fun hS => hQ_L₂ hS.2)
        subst hwt_eq0; simp
    obtain ⟨hc1_s, hc1_v⟩ := hSlotContrib L₁.1 α₁ (Or.inl rfl) hSupp₁.1
    obtain ⟨hc2_s, hc2_v⟩ := hSlotContrib L₁.2.1 β₁ (Or.inr (Or.inl rfl)) hSupp₁.2.1
    obtain ⟨hc3_s, hc3_v⟩ := hSlotContrib L₁.2.2 γ₁ (Or.inr (Or.inr rfl)) hSupp₁.2.2
    have hw_sum : w_pt L₂.1 + w_pt L₂.2.1 + w_pt L₂.2.2 = 1 := by
      dsimp [w_pt]; linarith
    have hw_vec : w_pt L₂.1 • L₂.1 + w_pt L₂.2.1 • L₂.2.1 + w_pt L₂.2.2 • L₂.2.2 = p_tilde := by
      have heq : w_pt L₂.1 • L₂.1 + w_pt L₂.2.1 • L₂.2.1 + w_pt L₂.2.2 • L₂.2.2 =
          α₁ • L₁.1 + β₁ • L₁.2.1 + γ₁ • L₁.2.2 := by
        dsimp [w_pt]
        have h1x := congrArg Prod.fst hc1_v; have h1y := congrArg Prod.snd hc1_v
        have h2x := congrArg Prod.fst hc2_v; have h2y := congrArg Prod.snd hc2_v
        have h3x := congrArg Prod.fst hc3_v; have h3y := congrArg Prod.snd hc3_v
        dsimp at h1x h1y h2x h2y h3x h3y
        refine Prod.ext ?_ ?_ <;> (dsimp; linarith)
      exact heq.trans hp_tilde_L₁.symm
    obtain ⟨hw_α₂, hw_β₂, hw_γ₂⟩ :=
      hBaryUniq L₂.1 L₂.2.1 L₂.2.2 hdet_L₂ (w_pt L₂.1) (w_pt L₂.2.1) (w_pt L₂.2.2)
        α₂ β₂ γ₂ hw_sum hsum₂ (hw_vec.trans hp_tilde_L₂)
    have hSlotMatch : ∀ (u_slot : Fin N₂) (k_slot : ℤ),
        let Q_slot := cut2eAddZ1 (pFund u_slot) k_slot
        Q_slot ∈ tri2Verts L₂ →
        (∀ q ∈ tri2Verts L₂, q ≠ Q_slot → ∀ k', q ≠ cut2eAddZ1 (pFund u_slot) k') →
        w_pt Q_slot = z₁ u_slot := by
      intro u_slot k_slot Q_slot hQ_in hOther
      have hterm1 : (if Q_slot = L₁.1 then α₁ else 0) = if u_slot = τ₁.1 then α₁ else 0 := by
        by_cases hu : u_slot = τ₁.1
        · subst hu; simp only [↓reduceIte]
          by_cases hα0 : α₁ = 0
          · simp [hα0]
          · have hS1 : L₁.1 ∈ S := by by_contra hn; exact hα0 (hSupp₁.1 hn)
            have hEqQ : Q_slot = L₁.1 := by
              by_contra hne
              exact hOther L₁.1 hS1.2 (Ne.symm hne) m₁ rfl
            simp only [hEqQ, ↓reduceIte]
        · have hneQ : Q_slot ≠ L₁.1 := fun hEq => hu (hLattice_inj _ _ _ _ hEq).1
          simp only [hu, hneQ, ↓reduceIte]
      have hterm2 : (if Q_slot = L₁.2.1 then β₁ else 0) = if u_slot = τ₁.2.1 then β₁ else 0 := by
        by_cases hu : u_slot = τ₁.2.1
        · subst hu; simp only [↓reduceIte]
          by_cases hβ0 : β₁ = 0
          · simp [hβ0]
          · have hS2 : L₁.2.1 ∈ S := by by_contra hn; exact hβ0 (hSupp₁.2.1 hn)
            have hEqQ : Q_slot = L₁.2.1 := by
              by_contra hne
              exact hOther L₁.2.1 hS2.2 (Ne.symm hne) _ rfl
            simp only [hEqQ, ↓reduceIte]
        · have hneQ : Q_slot ≠ L₁.2.1 := fun hEq => hu (hLattice_inj _ _ _ _ hEq).1
          simp only [hu, hneQ, ↓reduceIte]
      have hterm3 : (if Q_slot = L₁.2.2 then γ₁ else 0) = if u_slot = τ₁.2.2 then γ₁ else 0 := by
        by_cases hu : u_slot = τ₁.2.2
        · subst hu; simp only [↓reduceIte]
          by_cases hγ0 : γ₁ = 0
          · simp [hγ0]
          · have hS3 : L₁.2.2 ∈ S := by by_contra hn; exact hγ0 (hSupp₁.2.2 hn)
            have hEqQ : Q_slot = L₁.2.2 := by
              by_contra hne
              exact hOther L₁.2.2 hS3.2 (Ne.symm hne) _ rfl
            simp only [hEqQ, ↓reduceIte]
        · have hneQ : Q_slot ≠ L₁.2.2 := fun hEq => hu (hLattice_inj _ _ _ _ hEq).1
          simp only [hu, hneQ, ↓reduceIte]
      dsimp [w_pt]
      rw [hterm1, hterm2, hterm3, hz₁_eq]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    ext u
    by_cases hu0 : u = τ₂.1
    · subst hu0
      have hz2_u : z₂ τ₂.1 = α₂ := rfl
      rw [hz2_u, ← hw_α₂]
      symm
      refine hSlotMatch τ₂.1 m₂ (Or.inl rfl) ?_
      intro q hq hne k' hqk
      rcases hq with h0 | h1 | h2
      · exact hne h0
      · exact hd2_01.symm (hLattice_inj _ _ _ _ (h1.symm.trans hqk)).1
      · exact hd2_20 (hLattice_inj _ _ _ _ (h2.symm.trans hqk)).1
    · by_cases hu1 : u = τ₂.2.1
      · subst hu1
        have hz2_u : z₂ τ₂.2.1 = β₂ := rfl
        rw [hz2_u, ← hw_β₂]
        symm
        refine hSlotMatch τ₂.2.1 (sh₁ τ₂ + m₂) (Or.inr (Or.inl rfl)) ?_
        intro q hq hne k' hqk
        rcases hq with h0 | h1 | h2
        · exact hd2_01 (hLattice_inj _ _ _ _ (h0.symm.trans hqk)).1
        · exact hne h1
        · exact hd2_12.symm (hLattice_inj _ _ _ _ (h2.symm.trans hqk)).1
      · by_cases hu2 : u = τ₂.2.2
        · subst hu2
          have hz2_u : z₂ τ₂.2.2 = γ₂ := rfl
          rw [hz2_u, ← hw_γ₂]
          symm
          refine hSlotMatch τ₂.2.2 (sh₂ τ₂ + m₂) (Or.inr (Or.inr rfl)) ?_
          intro q hq hne k' hqk
          rcases hq with h0 | h1 | h2
          · exact hd2_20.symm (hLattice_inj _ _ _ _ (h0.symm.trans hqk)).1
          · exact hd2_12 (hLattice_inj _ _ _ _ (h1.symm.trans hqk)).1
          · exact hne h2
        · have hz2_u : z₂ u = 0 :=
            hz₂_sim.2.2 u (by simp [dTriFinset, hu0, hu1, hu2])
          rw [hz2_u]
          have hNotLiftL₂ : ∀ k', cut2eAddZ1 (pFund u) k' ∉ tri2Verts L₂ := by
            rintro k' (h0 | h1 | h2)
            · exact hu0 (hLattice_inj _ _ _ _ h0).1
            · exact hu1 (hLattice_inj _ _ _ _ h1).1
            · exact hu2 (hLattice_inj _ _ _ _ h2).1
          by_cases h1 : u = τ₁.1
          · subst h1
            exact hSupp₁.1 (fun hS => hNotLiftL₂ m₁ hS.2)
          · by_cases h2 : u = τ₁.2.1
            · subst h2
              exact hSupp₁.2.1 (fun hS => hNotLiftL₂ _ hS.2)
            · by_cases h3 : u = τ₁.2.2
              · subst h3
                exact hSupp₁.2.2 (fun hS => hNotLiftL₂ _ hS.2)
              · exact hz₁_sim.2.2 u (by simp [dTriFinset, h1, h2, h3])
  have hR3 : ι_surf '' (surf2Carrier N₂ F₂_std) = surf2Carrier N₁ F₁_std := by
    apply Set.Subset.antisymm
    · rintro y ⟨z, ⟨f, hf_mem, hz_sim⟩, rfl⟩
      rcases List.mem_map.mp hf_mem with ⟨τ, hτ_mem, rfl⟩
      obtain ⟨hd01, hd12, hd20⟩ := hTau_dist τ hτ_mem
      rcases List.mem_map.mp hτ_mem with ⟨⟨T, hT⟩, _, hτ_eq⟩
      dsimp only at hτ_eq
      obtain ⟨h0, h1, h2, hsum, hz_eq⟩ :=
        (hSimplex3_decomp τ.1 τ.2.1 τ.2.2 hd01 hd12 hd20 z).mp hz_sim
      let p := z τ.1 • T.1 + z τ.2.1 • T.2.1 + z τ.2.2 • T.2.2
      have hp_fund : p ∈ S_fund :=
        hTriHull_fund T hT ((hTriHull_bary T p).mpr ⟨_, _, _, h0, h1, h2, hsum, rfl⟩)
      have hΨp := hPsi_bary T hT τ hτ_eq _ _ _ h0 h1 h2 hsum
      rw [← hz_eq] at hΨp
      rw [← hΨ_surj]
      exact ⟨p, hp_fund, hΨp⟩
    · intro y hy
      rw [← hΨ_surj] at hy
      rcases hy with ⟨p, hp_fund, rfl⟩
      rw [hM_cov] at hp_fund
      rcases hp_fund with ⟨T, hT, hp_hull⟩
      obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := (hTriHull_bary T p).mp hp_hull
      let τ := cut2eqTriOfMem mTris T hT
      have hτ_mem : τ ∈ tris₂ := List.mem_map.mpr ⟨⟨T, hT⟩, List.mem_attach _ _, rfl⟩
      obtain ⟨hd01, hd12, hd20⟩ := hTau_dist τ hτ_mem
      let z := α • (Pi.single τ.1 1 : Fin N₂ → ℝ) + β • Pi.single τ.2.1 1 + γ • Pi.single τ.2.2 1
      have hz_sim : z ∈ simplexCarrier N₂ (dTriFinset τ) :=
        hCombo3_simplex τ.1 τ.2.1 τ.2.2 hd01 hd12 hd20 α β γ hα hβ hγ hsum
      exact ⟨z, ⟨dTriFinset τ, List.mem_map_of_mem hτ_mem, hz_sim⟩,
        (hPsi_bary T hT τ rfl α β γ hα hβ hγ hsum).symm⟩
  have hR4 : ∀ v : Fin N₁, ∃! u : Fin N₂, ι_surf (Pi.single u 1) = Pi.single v 1 := by
    intro v
    obtain ⟨T, hT, q, hq_v, _hq_half, hΨq⟩ := hΨ_verts v
    let τ := cut2eqTriOfMem mTris T hT
    obtain ⟨hi0, hi1, hi2⟩ := hIota_tri T hT
    have hEx : ∃ u : Fin N₂, ι_surf (Pi.single u 1) = Pi.single v 1 := by
      rcases hq_v with rfl | rfl | rfl
      · exact ⟨τ.1, hi0.trans hΨq⟩
      · exact ⟨τ.2.1, hi1.trans hΨq⟩
      · exact ⟨τ.2.2, hi2.trans hΨq⟩
    obtain ⟨u₀, hu₀⟩ := hEx
    refine ⟨u₀, hu₀, fun u' hu' => ?_⟩
    have hIota_eq : ι_surf (Pi.single u' 1) = ι_surf (Pi.single u₀ 1) := by
      dsimp only at hu'; rw [hu', hu₀]
    have hSingle_eq := hR2 (hSingle_mem_carrier2 u') (hSingle_mem_carrier2 u₀) hIota_eq
    by_contra hne
    have h1 := congrFun hSingle_eq u'
    simp [hne] at h1
  have hR5 : ∀ τ ∈ tris₂, ∃ σ ∈ tris_ann,
      (∀ u ∈ dTriFinset τ, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier N₁ (dTriFinset σ)) ∧
      let p0 := ι_surf (Pi.single τ.1 1)
      let p1 := ι_surf (Pi.single τ.2.1 1)
      let p2 := ι_surf (Pi.single τ.2.2 1)
      0 < det2D (p1 σ.2.1 - p0 σ.2.1, p1 σ.2.2 - p0 σ.2.2)
                (p2 σ.2.1 - p0 σ.2.1, p2 σ.2.2 - p0 σ.2.2) := by
    intro τ hτ
    rcases List.mem_map.mp hτ with ⟨⟨T, hT⟩, _, rfl⟩
    obtain ⟨_, σ, hσ_in, hverts_σ, hdet_σ⟩ := hΨ_aff T hT
    obtain ⟨hi0, hi1, hi2⟩ := hIota_tri T hT
    refine ⟨σ, hσ_in, ?_, ?_⟩
    · intro u hu
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · rw [hi0]; exact hverts_σ T.1 (Or.inl rfl)
      · rw [hi1]; exact hverts_σ T.2.1 (Or.inr (Or.inl rfl))
      · rw [hi2]; exact hverts_σ T.2.2 (Or.inr (Or.inr rfl))
    · dsimp only
      rw [hi0, hi1, hi2]
      exact hdet_σ
  have hR6 : ∀ a b : Fin N₁, ((a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann) →
      ∃ ch : List (Fin N₂),
        2 ≤ ch.length ∧
        ch.Nodup ∧
        (∀ h0 : 0 < ch.length, ι_surf (Pi.single (ch[0]'h0) 1) = Pi.single a 1) ∧
        (∀ hL : ch.length - 1 < ch.length,
          ι_surf (Pi.single (ch[ch.length - 1]'hL) 1) = Pi.single b 1) ∧
        (∀ k : ℕ, ∀ hk : k + 1 < ch.length,
          let u₀ := ch[k]'(Nat.lt_of_succ_lt hk)
          let u₁ := ch[k + 1]'hk
          ι_surf (Pi.single u₀ 1) b < ι_surf (Pi.single u₁ 1) b ∧
          ((a, b) ∈ combDirEdges tris_ann → (u₀, u₁) ∈ combDirEdges tris₂)) ∧
        (∀ u : Fin N₂, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier N₁ {a, b} ↔ u ∈ ch) ∧
        (∀ e ∈ surf2Edges N₂ F₂_std,
          (∀ u ∈ e, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier N₁ {a, b}) →
          ∃ k : ℕ, ∃ hk : k + 1 < ch.length,
            e = {ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk}) := by
    intro a b hab_undir
    have hab_ne : a ≠ b := by
      have hmem_ne : ∀ x y : Fin N₁, (x, y) ∈ combDirEdges tris_ann → x ≠ y := by
        intro x y hxy
        rcases List.mem_flatMap.mp hxy with ⟨σ, hσ, he⟩
        obtain ⟨h01, h12, h20⟩ := hDist₁ σ hσ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with h1 | h2 | h3
        · rcases Prod.ext_iff.mp h1 with ⟨rfl, rfl⟩; exact h01
        · rcases Prod.ext_iff.mp h2 with ⟨rfl, rfl⟩; exact h12
        · rcases Prod.ext_iff.mp h3 with ⟨rfl, rfl⟩; exact h20
      rcases hab_undir with hab | hba
      · exact hmem_ne a b hab
      · exact (hmem_ne b a hba).symm
    have hSimplex2_decomp : ∀ y : Fin N₁ → ℝ,
        y ∈ zhSimplexCarrier N₁ {a, b} ↔
        0 ≤ y b ∧ y b ≤ 1 ∧ y = (1 - y b) • Pi.single a 1 + y b • Pi.single b 1 := by
      intro y
      constructor
      · rintro ⟨hnn, hsum, hzero⟩
        have hsub : ∑ i : Fin N₁, y i = ∑ i ∈ ({a, b} : Finset (Fin N₁)), y i :=
          (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hzero i hi)).symm
        rw [hsub, Finset.sum_insert (by simp [hab_ne]), Finset.sum_singleton] at hsum
        have hya : y a = 1 - y b := by linarith
        refine ⟨hnn b, by linarith [hnn a], ?_⟩
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hia : i = a
        · subst hia; simp [hab_ne, hya]
        · by_cases hib : i = b
          · subst hib; simp [hia]
          · rw [hzero i (by simp [hia, hib])]; simp [hia, hib]
      · rintro ⟨hb0, hb1, hy_eq⟩
        refine ⟨?_, ?_, ?_⟩
        · intro i; rw [hy_eq]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hia : i = a
          · subst hia; simp [hab_ne]; linarith
          · by_cases hib : i = b
            · subst hib; simp [hia, hb0]
            · simp [hia, hib]
        · have hzero : ∀ i : Fin N₁, i ∉ ({a, b} : Finset (Fin N₁)) → y i = 0 := by
            intro i hi; rw [hy_eq]
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            simp [hi.1, hi.2]
          rw [← Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hzero i hi),
              Finset.sum_insert (by simp [hab_ne]), Finset.sum_singleton]
          have hya : y a = 1 - y b := by
            conv_lhs => rw [hy_eq]; simp [hab_ne]
          linarith
        · intro i hi; rw [hy_eq]
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          simp [hi.1, hi.2]
    let t_val (u : Fin N₂) : ℝ := ι_surf (Pi.single u 1) b
    obtain ⟨V_ab, hVab_iff⟩ : ∃ V_ab : Finset (Fin N₂),
        ∀ u : Fin N₂, u ∈ V_ab ↔ ι_surf (Pi.single u 1) ∈ zhSimplexCarrier N₁ {a, b} := by
      classical
      exact ⟨Finset.univ.filter (fun u => ι_surf (Pi.single u 1) ∈ zhSimplexCarrier N₁ {a, b}),
             fun u => by simp⟩
    have ht_inj_on_Vab : ∀ u₁ ∈ V_ab, ∀ u₂ ∈ V_ab, t_val u₁ = t_val u₂ → u₁ = u₂ := by
      intro u₁ hu₁ u₂ hu₂ ht_eq
      obtain ⟨_, _, hy₁⟩ := (hSimplex2_decomp _).mp ((hVab_iff u₁).mp hu₁)
      obtain ⟨_, _, hy₂⟩ := (hSimplex2_decomp _).mp ((hVab_iff u₂).mp hu₂)
      have hIota_eq : ι_surf (Pi.single u₁ 1) = ι_surf (Pi.single u₂ 1) := by
        rw [hy₁, hy₂]; dsimp [t_val] at ht_eq; rw [ht_eq]
      have hSingle_eq := hR2 (hSingle_mem_carrier2 u₁) (hSingle_mem_carrier2 u₂) hIota_eq
      by_contra hne
      have h1 := congrFun hSingle_eq u₁
      simp [hne] at h1
    let rel_b (u v : Fin N₂) : Prop := t_val u < t_val v ∨ (t_val u = t_val v ∧ u ≤ v)
    obtain ⟨ch, hch_nodup, hch_mem, hch_pw⟩ :
        ∃ ch : List (Fin N₂), ch.Nodup ∧ (∀ u : Fin N₂, u ∈ ch ↔ u ∈ V_ab) ∧ ch.Pairwise rel_b := by
      let instDec : DecidableRel rel_b := Classical.decRel rel_b
      have hTrans : IsTrans (Fin N₂) rel_b := ⟨by
        rintro u v w (huv | ⟨huv_eq, huv_le⟩) (hvw | ⟨hvw_eq, hvw_le⟩)
        · exact Or.inl (lt_trans huv hvw)
        · exact Or.inl (hvw_eq ▸ huv)
        · exact Or.inl (huv_eq.symm ▸ hvw)
        · exact Or.inr ⟨huv_eq.trans hvw_eq, le_trans huv_le hvw_le⟩⟩
      have hAntisymm : Std.Antisymm rel_b := ⟨by
        rintro u v (huv | ⟨huv_eq, huv_le⟩) (hvu | ⟨_, hvu_le⟩)
        · exfalso; linarith
        · exfalso; linarith
        · exfalso; linarith
        · exact le_antisymm huv_le hvu_le⟩
      have hTotal : Std.Total rel_b := ⟨by
        intro u v
        rcases lt_trichotomy (t_val u) (t_val v) with hlt | heq | hgt
        · exact Or.inl (Or.inl hlt)
        · rcases le_total u v with hle | hge
          · exact Or.inl (Or.inr ⟨heq, hle⟩)
          · exact Or.inr (Or.inr ⟨heq.symm, hge⟩)
        · exact Or.inr (Or.inl hgt)⟩
      exact ⟨@Finset.sort _ V_ab rel_b instDec hTrans hAntisymm hTotal,
             @Finset.sort_nodup _ V_ab rel_b instDec hTrans hAntisymm hTotal,
             fun u => @Finset.mem_sort _ V_ab rel_b instDec hTrans hAntisymm hTotal u,
             @Finset.pairwise_sort _ V_ab rel_b instDec hTrans hAntisymm hTotal⟩
    have hch_strict_mono : ∀ i j : ℕ, (hi : i < ch.length) → (hj : j < ch.length) →
        i < j → t_val (ch[i]'hi) < t_val (ch[j]'hj) := by
      intro i j hi hj hij
      have hrel := List.pairwise_iff_getElem.mp hch_pw i j hi hj hij
      rcases hrel with hlt | ⟨heq_t, _⟩
      · exact hlt
      · exfalso
        have hu_in : ch[i]'hi ∈ V_ab := (hch_mem _).mp (List.getElem_mem hi)
        have hv_in : ch[j]'hj ∈ V_ab := (hch_mem _).mp (List.getElem_mem hj)
        have heq_u := ht_inj_on_Vab _ hu_in _ hv_in heq_t
        have hinj := List.nodup_iff_injective_getElem.mp hch_nodup (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq_u
        exact (ne_of_lt hij) (congrArg Fin.val hinj)
    obtain ⟨u_a, hu_a_eq, _⟩ := hR4 a
    obtain ⟨u_b, hu_b_eq, _⟩ := hR4 b
    have hua_Vab : u_a ∈ V_ab := by
      rw [hVab_iff, hu_a_eq, hSimplex2_decomp]
      exact ⟨by simp [hab_ne.symm], by simp [hab_ne.symm], by simp [hab_ne.symm]⟩
    have hub_Vab : u_b ∈ V_ab := by
      rw [hVab_iff, hu_b_eq, hSimplex2_decomp]
      exact ⟨by simp, by simp, by simp⟩
    have hta_0 : t_val u_a = 0 := by dsimp [t_val]; rw [hu_a_eq]; simp [hab_ne.symm]
    have htb_1 : t_val u_b = 1 := by dsimp [t_val]; rw [hu_b_eq]; simp
    have huab_ne : u_a ≠ u_b := fun h => by have := h ▸ hta_0; linarith
    obtain ⟨ia, hia_lt, hia_eq⟩ := List.getElem_of_mem ((hch_mem u_a).mpr hua_Vab)
    obtain ⟨ib, hib_lt, hib_eq⟩ := List.getElem_of_mem ((hch_mem u_b).mpr hub_Vab)
    have hch_len_ge2 : 2 ≤ ch.length := by
      have hne_idx : ia ≠ ib := fun h => by
        subst h; exact huab_ne (hia_eq.symm.trans hib_eq)
      omega
    have hia_0 : ia = 0 := by
      by_contra hne0
      have h0_lt : 0 < ia := Nat.pos_of_ne_zero hne0
      have hlt := hch_strict_mono 0 ia (by omega) hia_lt h0_lt
      rw [hia_eq, hta_0] at hlt
      have h0_in : ch[0]'(by omega) ∈ V_ab := (hch_mem _).mp (List.getElem_mem _)
      have hnn := ((hSimplex2_decomp _).mp ((hVab_iff _).mp h0_in)).1
      dsimp [t_val] at hlt; linarith
    have hib_last : ib = ch.length - 1 := by
      by_contra hneL
      have hlt_L : ib < ch.length - 1 := by omega
      have hlt := hch_strict_mono ib (ch.length - 1) hib_lt (by omega) hlt_L
      rw [hib_eq, htb_1] at hlt
      have hL_in : ch[ch.length - 1]'(by omega) ∈ V_ab := (hch_mem _).mp (List.getElem_mem _)
      have hle1 := ((hSimplex2_decomp _).mp ((hVab_iff _).mp hL_in)).2.1
      dsimp [t_val] at hlt; linarith
    have hZeroChord : ∀ e ∈ surf2Edges N₂ F₂_std,
        (∀ u ∈ e, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier N₁ {a, b}) →
        ∃ k : ℕ, ∃ hk : k + 1 < ch.length,
          e = {ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk} := by
      intro e he hSub_ab
      obtain ⟨_, hcard2, f, hf_mem, he_sub_f⟩ := Finset.mem_filter.mp he
      obtain ⟨u, v, huv_ne, rfl⟩ := Finset.card_eq_two.mp hcard2
      have hu_ch : u ∈ ch := (hch_mem u).mpr ((hVab_iff u).mpr (hSub_ab u (by simp)))
      have hv_ch : v ∈ ch := (hch_mem v).mpr ((hVab_iff v).mpr (hSub_ab v (by simp)))
      obtain ⟨ru, hru, hru_eq⟩ := List.getElem_of_mem hu_ch
      obtain ⟨rv, hrv, hrv_eq⟩ := List.getElem_of_mem hv_ch
      have hruv_ne : ru ≠ rv := fun h => huv_ne (by subst h; exact hru_eq.symm.trans hrv_eq)
      have hConsecPair : ∀ (i j : ℕ) (hi : i < ch.length) (hj : j < ch.length),
          i < j → ({ch[i]'hi, ch[j]'hj} : Finset (Fin N₂)) ⊆ f → j = i + 1 := by
        intro i j hi hj hij hpair_f
        by_contra hgap
        have hi1_lt_j : i + 1 < j := by omega
        have hi1_len : i + 1 < ch.length := by omega
        let w_mid := ch[i + 1]'hi1_len
        have ht_lo : t_val (ch[i]'hi) < t_val w_mid := hch_strict_mono i (i + 1) hi hi1_len (by omega)
        have ht_hi : t_val w_mid < t_val (ch[j]'hj) := hch_strict_mono (i + 1) j hi1_len hj hi1_lt_j
        let denom := t_val (ch[j]'hj) - t_val (ch[i]'hi)
        have hden_pos : 0 < denom := by dsimp [denom]; linarith
        let θ : ℝ := (t_val w_mid - t_val (ch[i]'hi)) / denom
        have hθ0 : 0 < θ := div_pos (by linarith) hden_pos
        have hθ1 : θ < 1 := (div_lt_one hden_pos).mpr (by dsimp [denom]; linarith)
        let z₁ : Fin N₂ → ℝ := Pi.single w_mid 1
        let z₂ : Fin N₂ → ℝ := (1 - θ) • Pi.single (ch[i]'hi) 1 + θ • Pi.single (ch[j]'hj) 1
        have hz₁_car : z₁ ∈ surf2Carrier N₂ F₂_std := hSingle_mem_carrier2 w_mid
        have hz₂_car : z₂ ∈ surf2Carrier N₂ F₂_std := by
          refine ⟨f, hf_mem, ?_⟩
          have hi_f : ch[i]'hi ∈ f := hpair_f (by simp)
          have hj_f : ch[j]'hj ∈ f := hpair_f (by simp)
          have hij_u_ne : ch[i]'hi ≠ ch[j]'hj := fun h => by
            have := List.nodup_iff_injective_getElem.mp hch_nodup (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h
            exact (ne_of_lt hij) (congrArg Fin.val this)
          refine ⟨?_, ?_, ?_⟩
          · intro x; dsimp [z₂]
            by_cases hx1 : x = ch[i]'hi
            · subst hx1; simp [hij_u_ne]; linarith
            · by_cases hx2 : x = ch[j]'hj
              · subst hx2; simp [hx1]; linarith
              · simp [hx1, hx2]
          · have hzero : ∀ x : Fin N₂, x ∉ ({ch[i]'hi, ch[j]'hj} : Finset (Fin N₂)) → z₂ x = 0 := by
              intro x hx; dsimp [z₂]
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
              simp [hx.1, hx.2]
            rw [← Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => hzero x hx),
                Finset.sum_insert (by simp [hij_u_ne]), Finset.sum_singleton]
            dsimp [z₂]; simp [hij_u_ne, hij_u_ne.symm]
          · intro x hx; dsimp [z₂]
            have hx1 : x ≠ ch[i]'hi := fun h => hx (h ▸ hi_f)
            have hx2 : x ≠ ch[j]'hj := fun h => hx (h ▸ hj_f)
            simp [hx1, hx2]
        have hIota_z12 : ι_surf z₁ = ι_surf z₂ := by
          have hw_ab := (hVab_iff w_mid).mp ((hch_mem w_mid).mp (List.getElem_mem hi1_len))
          have hi_ab := (hVab_iff _).mp ((hch_mem _).mp (List.getElem_mem hi))
          have hj_ab := (hVab_iff _).mp ((hch_mem _).mp (List.getElem_mem hj))
          obtain ⟨_, _, hyw⟩ := (hSimplex2_decomp _).mp hw_ab
          obtain ⟨_, _, hyi⟩ := (hSimplex2_decomp _).mp hi_ab
          obtain ⟨_, _, hyj⟩ := (hSimplex2_decomp _).mp hj_ab
          dsimp [z₁, z₂]
          rw [map_add, map_smul, map_smul, hyw, hyi, hyj]
          have hcalc : (1 - θ) * t_val (ch[i]'hi) + θ * t_val (ch[j]'hj) = t_val w_mid := by
            dsimp [θ]; field_simp [ne_of_gt hden_pos]; dsimp [denom]; ring
          ext idx
          let ea : Fin N₁ → ℝ := Pi.single a 1
          let eb : Fin N₁ → ℝ := Pi.single b 1
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          change (1 - t_val w_mid) * ea idx + t_val w_mid * eb idx =
            (1 - θ) * ((1 - t_val (ch[i]'hi)) * ea idx + t_val (ch[i]'hi) * eb idx) +
            θ * ((1 - t_val (ch[j]'hj)) * ea idx + t_val (ch[j]'hj) * eb idx)
          linear_combination (ea idx - eb idx) * hcalc
        have hz_eq := hR2 hz₁_car hz₂_car hIota_z12
        have hw_ne_i : w_mid ≠ ch[i]'hi := fun h => by
          have := List.nodup_iff_injective_getElem.mp hch_nodup (a₁ := ⟨i + 1, hi1_len⟩) (a₂ := ⟨i, hi⟩) h
          have hv := congrArg Fin.val this; dsimp at hv; omega
        have hw_ne_j : w_mid ≠ ch[j]'hj := fun h => by
          have := List.nodup_iff_injective_getElem.mp hch_nodup (a₁ := ⟨i + 1, hi1_len⟩) (a₂ := ⟨j, hj⟩) h
          have hv := congrArg Fin.val this; dsimp at hv; omega
        have heval := congrFun hz_eq w_mid
        dsimp [z₁, z₂] at heval
        simp [hw_ne_i, hw_ne_j] at heval
      rcases lt_or_gt_of_ne hruv_ne with hlt | hgt
      · have hj_eq := hConsecPair ru rv hru hrv hlt (by rwa [hru_eq, hrv_eq])
        subst hj_eq
        exact ⟨ru, hrv, by rw [hru_eq, hrv_eq]⟩
      · have hpair_swap : ({ch[rv]'hrv, ch[ru]'hru} : Finset (Fin N₂)) ⊆ f := by
          rw [hru_eq, hrv_eq, Finset.pair_comm]; exact he_sub_f
        have hi_eq := hConsecPair rv ru hrv hru hgt hpair_swap
        subst hi_eq
        exact ⟨rv, hru, by rw [hru_eq, hrv_eq, Finset.pair_comm]⟩
    have hDirImplies : (a, b) ∈ combDirEdges tris_ann →
        ∀ (k : ℕ) (hk : k + 1 < ch.length),
          (ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk) ∈ combDirEdges tris₂ := by
      intro hab_edge
      rcases List.mem_flatMap.mp hab_edge with ⟨σ₀, hσ₀_in, he_σ₀⟩
      obtain ⟨hs01, hs12, hs20⟩ := hDist₁ σ₀ hσ₀_in
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he_σ₀
      have hExC : ∃ c : Fin N₁, b ≠ c ∧ c ≠ a ∧
          dTriFinset σ₀ = {a, b, c} ∧
          (σ₀ = (a, b, c) ∨ σ₀ = (c, a, b) ∨ σ₀ = (b, c, a)) := by
        rcases σ₀ with ⟨x, y, z⟩
        rcases he_σ₀ with h1 | h2 | h3
        · cases h1
          exact ⟨z, hs12, hs20, rfl, Or.inl rfl⟩
        · cases h2
          refine ⟨x, hs20, hs01, ?_, Or.inr (Or.inl rfl)⟩
          ext w; simp [dTriFinset]; tauto
        · cases h3
          refine ⟨y, hs01, hs12, ?_, Or.inr (Or.inr rfl)⟩
          ext w; simp [dTriFinset]; tauto
      obtain ⟨c, hbc_ne, hca_ne, hdσ₀_eq, hσ₀_cyc⟩ := hExC
      have hDetCyclic : ∀ p0 p1 p2 : Fin N₁ → ℝ,
          p0 ∈ zhSimplexCarrier N₁ (dTriFinset σ₀) →
          p1 ∈ zhSimplexCarrier N₁ (dTriFinset σ₀) →
          p2 ∈ zhSimplexCarrier N₁ (dTriFinset σ₀) →
          det2D (p1 σ₀.2.1 - p0 σ₀.2.1, p1 σ₀.2.2 - p0 σ₀.2.2)
                (p2 σ₀.2.1 - p0 σ₀.2.1, p2 σ₀.2.2 - p0 σ₀.2.2) =
          det2D (p1 b - p0 b, p1 c - p0 c) (p2 b - p0 b, p2 c - p0 c) := by
        intro p0 p1 p2 hp0 hp1 hp2
        rw [hdσ₀_eq] at hp0 hp1 hp2
        have h0s := ((hSimplex3_decomp a b c hab_ne hbc_ne hca_ne p0).mp hp0).2.2.2.1
        have h1s := ((hSimplex3_decomp a b c hab_ne hbc_ne hca_ne p1).mp hp1).2.2.2.1
        have h2s := ((hSimplex3_decomp a b c hab_ne hbc_ne hca_ne p2).mp hp2).2.2.2.1
        have hd1a : p1 a - p0 a = -((p1 b - p0 b) + (p1 c - p0 c)) := by linarith
        have hd2a : p2 a - p0 a = -((p2 b - p0 b) + (p2 c - p0 c)) := by linarith
        rcases hσ₀_cyc with rfl | rfl | rfl
        · rfl
        · dsimp [det2D]; rw [hd1a, hd2a]; ring
        · dsimp [det2D]; rw [hd1a, hd2a]; ring
      have hClosedIotaSimplex : ∀ τ ∈ tris₂,
          IsClosed (ι_surf '' simplexCarrier N₂ (dTriFinset τ)) := by
        intro τ hτ
        obtain ⟨hd01, hd12, hd20⟩ := hTau_dist τ hτ
        let p0 := ι_surf (Pi.single τ.1 1)
        let p1 := ι_surf (Pi.single τ.2.1 1)
        let p2 := ι_surf (Pi.single τ.2.2 1)
        have hEqConv : ι_surf '' simplexCarrier N₂ (dTriFinset τ) =
            convexHull ℝ ({p0, p1, p2} : Set (Fin N₁ → ℝ)) := by
          apply Set.Subset.antisymm
          · rintro y ⟨w, hw, rfl⟩
            obtain ⟨h0, h1, h2, hsum, hw_eq⟩ :=
              (hSimplex3_decomp τ.1 τ.2.1 τ.2.2 hd01 hd12 hd20 w).mp hw
            rw [hw_eq, map_add, map_add, map_smul, map_smul, map_smul]
            exact hCombo3_gen (convex_convexHull ℝ _) h0 h1 h2 hsum
              (subset_convexHull ℝ _ (Or.inl rfl))
              (subset_convexHull ℝ _ (Or.inr (Or.inl rfl)))
              (subset_convexHull ℝ _ (Or.inr (Or.inr rfl)))
          · refine convexHull_min ?_ ?_
            · rintro y (rfl | rfl | rfl)
              · refine ⟨Pi.single τ.1 1, ?_, rfl⟩
                dsimp only [N₂, dTriFinset]
                simpa using hCombo3_simplex τ.1 τ.2.1 τ.2.2 hd01 hd12 hd20 1 0 0 zero_le_one le_rfl le_rfl (by norm_num)
              · refine ⟨Pi.single τ.2.1 1, ?_, rfl⟩
                dsimp only [N₂, dTriFinset]
                simpa using hCombo3_simplex τ.1 τ.2.1 τ.2.2 hd01 hd12 hd20 0 1 0 le_rfl zero_le_one le_rfl (by norm_num)
              · refine ⟨Pi.single τ.2.2 1, ?_, rfl⟩
                dsimp only [N₂, dTriFinset]
                simpa using hCombo3_simplex τ.1 τ.2.1 τ.2.2 hd01 hd12 hd20 0 0 1 le_rfl le_rfl zero_le_one (by norm_num)
            · rintro x ⟨w₁, hw₁, rfl⟩ y ⟨w₂, hw₂, rfl⟩ α β hα hβ hab
              refine ⟨α • w₁ + β • w₂, ?_, by simp [map_add, map_smul]⟩
              refine ⟨fun i => add_nonneg (mul_nonneg hα (hw₁.1 i)) (mul_nonneg hβ (hw₂.1 i)), ?_,
                fun i hi => by simp [hw₁.2.2 i hi, hw₂.2.2 i hi]⟩
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
                ← Finset.mul_sum, hw₁.2.1, hw₂.2.1]
              linarith
        rw [hEqConv]
        exact (Set.Finite.isCompact_convexHull ℝ
          (Set.Finite.insert p0 (Set.Finite.insert p1 (Set.finite_singleton p2)))).isClosed
      let goodPred (τ : CombTri N₂) : Prop :=
          (∀ u ∈ dTriFinset τ, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier N₁ {a, b, c}) ∧
          let p0 := ι_surf (Pi.single τ.1 1)
          let p1 := ι_surf (Pi.single τ.2.1 1)
          let p2 := ι_surf (Pi.single τ.2.2 1)
          0 < det2D (p1 b - p0 b, p1 c - p0 c) (p2 b - p0 b, p2 c - p0 c)
      obtain ⟨K_good, hClosed_Kgood, hKgood_iff⟩ :
          ∃ K_good : Set (Fin N₁ → ℝ), IsClosed K_good ∧
            (∀ y : Fin N₁ → ℝ, y ∈ K_good ↔
              ∃ τ ∈ tris₂, goodPred τ ∧ y ∈ ι_surf '' simplexCarrier N₂ (dTriFinset τ)) := by
        classical
        let T_good := tris₂.filter (fun τ => decide (goodPred τ))
        refine ⟨⋃ τ ∈ T_good, ι_surf '' simplexCarrier N₂ (dTriFinset τ), ?_, ?_⟩
        · have haux : ∀ l : List (CombTri N₂), (∀ τ ∈ l, τ ∈ tris₂) →
              IsClosed (⋃ τ ∈ l, ι_surf '' simplexCarrier N₂ (dTriFinset τ)) := by
            intro l hsub
            induction l with
            | nil => simp
            | cons hd tl ih =>
              have heq : (⋃ τ ∈ hd :: tl, ι_surf '' simplexCarrier N₂ (dTriFinset τ)) =
                  (ι_surf '' simplexCarrier N₂ (dTriFinset hd)) ∪
                  (⋃ τ ∈ tl, ι_surf '' simplexCarrier N₂ (dTriFinset τ)) := by
                ext y; simp [List.mem_cons]
              rw [heq]
              exact (hClosedIotaSimplex hd (hsub hd (List.mem_cons_self ..))).union
                (ih (fun τ hτ => hsub τ (List.mem_cons_of_mem _ hτ)))
          exact haux T_good (fun τ hτ => (List.mem_filter.mp hτ).1)
        · intro y
          simp only [T_good, Set.mem_iUnion, List.mem_filter, decide_eq_true_eq, exists_prop]
          exact ⟨fun ⟨τ, ⟨hτ, hg⟩, hy⟩ => ⟨τ, hτ, hg, hy⟩,
                 fun ⟨τ, hτ, hg, hy⟩ => ⟨τ, ⟨hτ, hg⟩, hy⟩⟩
      intro k hk
      let u₀ := ch[k]'(Nat.lt_of_succ_lt hk)
      let u₁ := ch[k + 1]'hk
      have hlt_01 : t_val u₀ < t_val u₁ :=
        hch_strict_mono k (k + 1) (Nat.lt_of_succ_lt hk) hk (by omega)
      let t_mid : ℝ := (t_val u₀ + t_val u₁) / 2
      have hu₀_ab := (hVab_iff u₀).mp ((hch_mem u₀).mp (List.getElem_mem _))
      have hu₁_ab := (hVab_iff u₁).mp ((hch_mem u₁).mp (List.getElem_mem _))
      have ht₀_nn : 0 ≤ t_val u₀ := ((hSimplex2_decomp _).mp hu₀_ab).1
      have ht₁_le1 : t_val u₁ ≤ 1 := ((hSimplex2_decomp _).mp hu₁_ab).2.1
      have ht_mid_pos : 0 < t_mid := by dsimp [t_mid]; linarith
      have ht_mid_lt1 : t_mid < 1 := by dsimp [t_mid]; linarith
      have ht_mid_avoid : ∀ u ∈ V_ab, t_val u ≠ t_mid := by
        intro u hu ht_eq
        obtain ⟨r, hr_lt, rfl⟩ := List.getElem_of_mem ((hch_mem u).mpr hu)
        rcases le_or_gt r k with hr_le | hr_gt
        · rcases eq_or_lt_of_le hr_le with rfl | hr_lt_k
          · dsimp [t_mid, u₀] at ht_eq; linarith
          · have := hch_strict_mono r k hr_lt (Nat.lt_of_succ_lt hk) hr_lt_k
            dsimp [t_mid, u₀] at ht_eq; linarith
        · have hr_ge : k + 1 ≤ r := hr_gt
          rcases eq_or_lt_of_le hr_ge with rfl | hk1_lt_r
          · dsimp [t_mid, u₁] at ht_eq; linarith
          · have := hch_strict_mono (k + 1) r hk hr_lt hk1_lt_r
            dsimp [t_mid, u₁] at ht_eq; linarith
      let y_mid : Fin N₁ → ℝ := (1 - t_mid) • Pi.single a 1 + t_mid • Pi.single b 1
      let ε_m (m : ℕ) : ℝ := 1 / (((m + 1 : ℕ) : ℝ) + 1)
      let y_seq (m : ℕ) : Fin N₁ → ℝ := (1 - ε_m m) • y_mid + ε_m m • Pi.single c 1
      have hSeq_in_Kgood : ∀ m : ℕ, y_seq m ∈ K_good := by
        intro m
        have hε_pos : 0 < ε_m m := by dsimp [ε_m]; positivity
        have hε_lt1 : ε_m m < 1 := by
          dsimp [ε_m]
          have hge2 : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
          exact (div_lt_one (by linarith)).mpr (by linarith)
        have hy_eq3 : y_seq m =
            ((1 - ε_m m) * (1 - t_mid)) • Pi.single a 1 +
            ((1 - ε_m m) * t_mid) • Pi.single b 1 +
            ε_m m • Pi.single c 1 := by
          ext i; dsimp [y_seq, y_mid]; ring
        have ha_pos : 0 < (1 - ε_m m) * (1 - t_mid) := mul_pos (by linarith) (by linarith)
        have hb_pos : 0 < (1 - ε_m m) * t_mid := mul_pos (by linarith) ht_mid_pos
        have hy_sim : y_seq m ∈ simplexCarrier N₁ (dTriFinset σ₀) := by
          rw [hdσ₀_eq, hy_eq3]
          exact hCombo3_simplex a b c hab_ne hbc_ne hca_ne _ _ _
            (le_of_lt ha_pos) (le_of_lt hb_pos) (le_of_lt hε_pos) (by ring)
        have hy_car1 : y_seq m ∈ surf2Carrier N₁ F₁_std :=
          ⟨dTriFinset σ₀, List.mem_map_of_mem hσ₀_in, hy_sim⟩
        rw [← hR3] at hy_car1
        rcases hy_car1 with ⟨w_m, ⟨f_m, hf_m, hw_m_sim⟩, hw_m_eq⟩
        rcases List.mem_map.mp hf_m with ⟨τ_m, hτ_m, rfl⟩
        obtain ⟨σ_m, hσ_m_in, hverts_m, hdet_m⟩ := hR5 τ_m hτ_m
        have hSupp_σm : ∀ i : Fin N₁, i ∉ dTriFinset σ_m → y_seq m i = 0 := by
          intro i hi_not
          obtain ⟨hd01, hd12, hd20⟩ := hTau_dist τ_m hτ_m
          obtain ⟨_, _, _, _, hwm_decomp⟩ :=
            (hSimplex3_decomp τ_m.1 τ_m.2.1 τ_m.2.2 hd01 hd12 hd20 w_m).mp hw_m_sim
          rw [← hw_m_eq, hwm_decomp, map_add, map_add, map_smul, map_smul, map_smul]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [(hverts_m τ_m.1 (by simp [dTriFinset])).2.2 i hi_not,
              (hverts_m τ_m.2.1 (by simp [dTriFinset])).2.2 i hi_not,
              (hverts_m τ_m.2.2 (by simp [dTriFinset])).2.2 i hi_not]
          ring
        have habc_sub : ({a, b, c} : Finset (Fin N₁)) ⊆ dTriFinset σ_m := by
          intro i hi
          by_contra hi_not
          have hz := hSupp_σm i hi_not
          rw [hy_eq3] at hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl
          · simp [hab_ne, hca_ne.symm] at hz; rcases hz with hz | hz <;> linarith
          · simp [hab_ne.symm, hbc_ne] at hz; rcases hz with hz | hz <;> linarith
          · simp [hca_ne, hbc_ne.symm] at hz; linarith
        have hcard3 : ({a, b, c} : Finset (Fin N₁)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hab_ne, hca_ne.symm]),
              Finset.card_insert_of_notMem (by simp [hbc_ne]), Finset.card_singleton]
        have hcard_σm : (dTriFinset σ_m).card ≤ 3 :=
          le_trans (Finset.card_insert_le _ _)
            (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
        have hdset_eq : dTriFinset σ_m = dTriFinset σ₀ := by
          rw [hdσ₀_eq]
          exact (Finset.eq_of_subset_of_card_le habc_sub (by omega)).symm
        have hσ_eq : σ_m = σ₀ := hMapInjOfNodup hNodup₁ σ_m hσ_m_in σ₀ hσ₀_in hdset_eq
        subst hσ_eq
        have hgood_m : goodPred τ_m := by
          refine ⟨fun u hu => hdσ₀_eq ▸ hverts_m u hu, ?_⟩
          dsimp only
          rw [← hDetCyclic _ _ _
            (hverts_m τ_m.1 (by simp [dTriFinset]))
            (hverts_m τ_m.2.1 (by simp [dTriFinset]))
            (hverts_m τ_m.2.2 (by simp [dTriFinset]))]
          exact hdet_m
        exact (hKgood_iff _).mpr ⟨τ_m, hτ_m, hgood_m, ⟨w_m, hw_m_sim, hw_m_eq⟩⟩
      have hTendsto : Filter.Tendsto y_seq Filter.atTop (nhds y_mid) := by
        have hε_tend : Filter.Tendsto ε_m Filter.atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)
        rw [tendsto_pi_nhds]
        intro i
        have hlim : (1 - (0 : ℝ)) * y_mid i + 0 * (Pi.single c 1 : Fin N₁ → ℝ) i = y_mid i := by ring
        rw [← hlim]
        exact ((tendsto_const_nhds.sub hε_tend).mul tendsto_const_nhds).add
          (hε_tend.mul tendsto_const_nhds)
      have hymid_in : y_mid ∈ K_good :=
        hClosed_Kgood.mem_of_tendsto hTendsto (Filter.Eventually.of_forall hSeq_in_Kgood)
      obtain ⟨τ, hτ_in, ⟨hverts_abc, hdet_bc⟩, w_star, hw_star_sim, hw_star_eq⟩ :=
        (hKgood_iff y_mid).mp hymid_in
      obtain ⟨hd01, hd12, hd20⟩ := hTau_dist τ hτ_in
      obtain ⟨hα, hβ, hγ, hsum_w, hw_decomp⟩ :=
        (hSimplex3_decomp τ.1 τ.2.1 τ.2.2 hd01 hd12 hd20 w_star).mp hw_star_sim
      let p0 := ι_surf (Pi.single τ.1 1)
      let p1 := ι_surf (Pi.single τ.2.1 1)
      let p2 := ι_surf (Pi.single τ.2.2 1)
      have hp_comb : w_star τ.1 • p0 + w_star τ.2.1 • p1 + w_star τ.2.2 • p2 = y_mid := by
        rw [← hw_star_eq]
        conv_rhs => rw [hw_decomp]
        simp only [map_add, map_smul, p0, p1, p2]
      have hymid_c : y_mid c = 0 := by dsimp [y_mid]; simp [hca_ne, hbc_ne.symm]
      have hymid_b : y_mid b = t_mid := by dsimp [y_mid]; simp [hab_ne.symm]
      have hp0_c_nn : 0 ≤ p0 c := (hverts_abc τ.1 (by simp [dTriFinset])).1 c
      have hp1_c_nn : 0 ≤ p1 c := (hverts_abc τ.2.1 (by simp [dTriFinset])).1 c
      have hp2_c_nn : 0 ≤ p2 c := (hverts_abc τ.2.2 (by simp [dTriFinset])).1 c
      have hc_sum0 : w_star τ.1 * p0 c + w_star τ.2.1 * p1 c + w_star τ.2.2 * p2 c = 0 := by
        have := congrFun hp_comb c
        simpa [hymid_c] using this
      have hNotAllC0 : ¬ (p0 c = 0 ∧ p1 c = 0 ∧ p2 c = 0) := by
        rintro ⟨hc0, hc1, hc2⟩
        dsimp at hdet_bc
        have hzero : det2D (p1 b - p0 b, p1 c - p0 c) (p2 b - p0 b, p2 c - p0 c) = 0 := by
          dsimp [det2D]; rw [hc0, hc1, hc2]; ring
        linarith
      have hVertInVabOfC0 : ∀ u ∈ dTriFinset τ, ι_surf (Pi.single u 1) c = 0 → u ∈ V_ab := by
        intro u hu huc0
        rw [hVab_iff]
        have hu_abc := hverts_abc u hu
        refine ⟨hu_abc.1, hu_abc.2.1, fun i hi => ?_⟩
        by_cases hic : i = c
        · subst hic; exact huc0
        · exact hu_abc.2.2 i (by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi ⊢
            exact ⟨hi.1, hi.2, hic⟩)
      have hFinishEdge : ∀ (x y z : Fin N₂) (lx ly : ℝ),
          (x, y) ∈ combDirEdges tris₂ →
          x ∈ dTriFinset τ → y ∈ dTriFinset τ → z ∈ dTriFinset τ →
          x ≠ y → dTriFinset τ = {x, y, z} →
          0 ≤ lx → 0 ≤ ly → lx + ly = 1 →
          lx • ι_surf (Pi.single x 1) + ly • ι_surf (Pi.single y 1) = y_mid →
          0 < det2D (ι_surf (Pi.single y 1) b - ι_surf (Pi.single x 1) b,
                     ι_surf (Pi.single y 1) c - ι_surf (Pi.single x 1) c)
                    (ι_surf (Pi.single z 1) b - ι_surf (Pi.single x 1) b,
                     ι_surf (Pi.single z 1) c - ι_surf (Pi.single x 1) c) →
          (u₀, u₁) ∈ combDirEdges tris₂ := by
        intro x y z lx ly hxy_dir hx_τ hy_τ hz_τ hxy_ne _hdτ_xyz hlx0 hly0 hlxy_sum hcomb_xy hdet_xyz
        let px := ι_surf (Pi.single x 1)
        let py := ι_surf (Pi.single y 1)
        let pz := ι_surf (Pi.single z 1)
        have hpx_c_nn : 0 ≤ px c := (hverts_abc x hx_τ).1 c
        have hpy_c_nn : 0 ≤ py c := (hverts_abc y hy_τ).1 c
        have hpz_c_nn : 0 ≤ pz c := (hverts_abc z hz_τ).1 c
        have hc_xy0 : lx * px c + ly * py c = 0 := by
          have := congrFun hcomb_xy c; simpa [hymid_c] using this
        have hlx_pos : 0 < lx := by
          rcases eq_or_lt_of_le hlx0 with rfl | hpos
          · exfalso
            have hly1 : ly = 1 := by linarith
            subst hly1; simp only [zero_smul, zero_add, one_smul] at hcomb_xy
            have hy_Vab : y ∈ V_ab := hVertInVabOfC0 y hy_τ (by rw [hcomb_xy]; exact hymid_c)
            exact ht_mid_avoid y hy_Vab (by dsimp [t_val]; rw [hcomb_xy]; exact hymid_b)
          · exact hpos
        have hly_pos : 0 < ly := by
          rcases eq_or_lt_of_le hly0 with rfl | hpos
          · exfalso
            have hlx1 : lx = 1 := by linarith
            subst hlx1; simp only [one_smul, zero_smul, add_zero] at hcomb_xy
            have hx_Vab : x ∈ V_ab := hVertInVabOfC0 x hx_τ (by rw [hcomb_xy]; exact hymid_c)
            exact ht_mid_avoid x hx_Vab (by dsimp [t_val]; rw [hcomb_xy]; exact hymid_b)
          · exact hpos
        have hpx_c0 : px c = 0 := by
          by_contra hne
          have : 0 < lx * px c := mul_pos hlx_pos (lt_of_le_of_ne hpx_c_nn (Ne.symm hne))
          nlinarith
        have hpy_c0 : py c = 0 := by
          by_contra hne
          have : 0 < ly * py c := mul_pos hly_pos (lt_of_le_of_ne hpy_c_nn (Ne.symm hne))
          nlinarith
        have hpz_c_pos : 0 < pz c := by
          rcases eq_or_lt_of_le hpz_c_nn with hzc0 | hpos
          · exfalso
            have hdet0 : det2D (py b - px b, py c - px c) (pz b - px b, pz c - px c) = 0 := by
              dsimp [det2D]; rw [hpx_c0, hpy_c0, ← hzc0]; ring
            linarith
          · exact hpos
        have hx_Vab : x ∈ V_ab := hVertInVabOfC0 x hx_τ hpx_c0
        have hy_Vab : y ∈ V_ab := hVertInVabOfC0 y hy_τ hpy_c0
        have he_surf : ({x, y} : Finset (Fin N₂)) ∈ surf2Edges N₂ F₂_std := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hxy_ne,
            dTriFinset τ, List.mem_map_of_mem hτ_in, ?_⟩
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> assumption
        obtain ⟨r, hr_lt, hpair_eq⟩ := hZeroChord {x, y} he_surf (by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact (hVab_iff w).mp hx_Vab
          · exact (hVab_iff w).mp hy_Vab)
        have htx_lt_ty : t_val x < t_val y := by
          have hdet_eval : det2D (py b - px b, py c - px c) (pz b - px b, pz c - px c) =
              (t_val y - t_val x) * pz c := by
            change (py b - px b) * (pz c - px c) - (py c - px c) * (pz b - px b) =
              (py b - px b) * pz c
            rw [hpx_c0, hpy_c0]; ring
          rw [hdet_eval] at hdet_xyz
          by_contra hge
          have : (t_val y - t_val x) * pz c ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hpz_c_pos)
          linarith
        have hx_mem_pair : x ∈ ({ch[r]'(Nat.lt_of_succ_lt hr_lt), ch[r + 1]'hr_lt} : Finset (Fin N₂)) := by
          rw [← hpair_eq]; simp
        have hy_mem_pair : y ∈ ({ch[r]'(Nat.lt_of_succ_lt hr_lt), ch[r + 1]'hr_lt} : Finset (Fin N₂)) := by
          rw [← hpair_eq]; simp
        have hxy_ord : x = ch[r]'(Nat.lt_of_succ_lt hr_lt) ∧ y = ch[r + 1]'hr_lt := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem_pair hy_mem_pair
          rcases hx_mem_pair with hxr | hxr1 <;> rcases hy_mem_pair with hyr | hyr1
          · exfalso; exact hxy_ne (hxr.trans hyr.symm)
          · exact ⟨hxr, hyr1⟩
          · exfalso; rw [hxr1, hyr] at htx_lt_ty
            linarith [hch_strict_mono r (r + 1) (Nat.lt_of_succ_lt hr_lt) hr_lt (by omega)]
          · exfalso; exact hxy_ne (hxr1.trans hyr1.symm)
        have hb_comb : lx * t_val x + ly * t_val y = t_mid := by
          have := congrFun hcomb_xy b
          simpa [hymid_b, px, py, t_val] using this
        have htmid_gt_r : t_val (ch[r]'(Nat.lt_of_succ_lt hr_lt)) < t_mid := by
          rw [← hxy_ord.1]
          calc t_val x = (lx + ly) * t_val x := by rw [hlxy_sum, one_mul]
            _ < lx * t_val x + ly * t_val y := by nlinarith
            _ = t_mid := hb_comb
        have htmid_lt_r1 : t_mid < t_val (ch[r + 1]'hr_lt) := by
          rw [← hxy_ord.2]
          calc t_mid = lx * t_val x + ly * t_val y := hb_comb.symm
            _ < (lx + ly) * t_val y := by nlinarith
            _ = t_val y := by rw [hlxy_sum, one_mul]
        have hr_eq_k : r = k := by
          rcases lt_trichotomy r k with hrk | rfl | hkr
          · exfalso
            have hr1_le_k : r + 1 ≤ k := hrk
            rcases eq_or_lt_of_le hr1_le_k with heq_rk | hlt_rk
            · have : ch[r + 1]'hr_lt = u₀ := by dsimp [u₀]; congr 1
              rw [this] at htmid_lt_r1; dsimp [t_mid] at htmid_lt_r1; linarith
            · have := hch_strict_mono (r + 1) k hr_lt (Nat.lt_of_succ_lt hk) hlt_rk
              dsimp [t_mid, u₀] at htmid_lt_r1; linarith
          · rfl
          · exfalso
            have hk1_le_r : k + 1 ≤ r := hkr
            rcases eq_or_lt_of_le hk1_le_r with heq_kr | hlt_kr
            · have : ch[r]'(Nat.lt_of_succ_lt hr_lt) = u₁ := by dsimp [u₁]; congr 1; omega
              rw [this] at htmid_gt_r; dsimp [t_mid] at htmid_gt_r; linarith
            · have := hch_strict_mono (k + 1) r hk (Nat.lt_of_succ_lt hr_lt) hlt_kr
              dsimp [t_mid, u₁] at htmid_gt_r; linarith
        subst hr_eq_k
        dsimp only [u₀, u₁]
        rw [← hxy_ord.1, ← hxy_ord.2]
        exact hxy_dir
      rcases eq_or_lt_of_le hγ with hγ0 | hγ_pos
      · refine hFinishEdge τ.1 τ.2.1 τ.2.2 (w_star τ.1) (w_star τ.2.1)
          (List.mem_flatMap.mpr ⟨τ, hτ_in, by simp⟩)
          (by simp [dTriFinset]) (by simp [dTriFinset]) (by simp [dTriFinset])
          hd01 rfl hα hβ (by linarith) ?_ hdet_bc
        rw [← hp_comb, ← hγ0, zero_smul, add_zero]
      · rcases eq_or_lt_of_le hα with hα0 | hα_pos
        · refine hFinishEdge τ.2.1 τ.2.2 τ.1 (w_star τ.2.1) (w_star τ.2.2)
            (List.mem_flatMap.mpr ⟨τ, hτ_in, by simp⟩)
            (by simp [dTriFinset]) (by simp [dTriFinset]) (by simp [dTriFinset])
            hd12 (hRotFinset τ.1 τ.2.1 τ.2.2) hβ hγ (by linarith) ?_ ?_
          · rw [← hp_comb, ← hα0, zero_smul, zero_add]
          · have hrot : det2D (p2 b - p1 b, p2 c - p1 c) (p0 b - p1 b, p0 c - p1 c) =
                det2D (p1 b - p0 b, p1 c - p0 c) (p2 b - p0 b, p2 c - p0 c) := by
              dsimp [det2D]; ring
            rw [hrot]; exact hdet_bc
        · rcases eq_or_lt_of_le hβ with hβ0 | hβ_pos
          · refine hFinishEdge τ.2.2 τ.1 τ.2.1 (w_star τ.2.2) (w_star τ.1)
              (List.mem_flatMap.mpr ⟨τ, hτ_in, by simp⟩)
              (by simp [dTriFinset]) (by simp [dTriFinset]) (by simp [dTriFinset])
              hd20 (hRotFinset τ.2.2 τ.1 τ.2.1).symm hγ hα (by linarith) ?_ ?_
            · dsimp only [p0, p1, p2] at hp_comb
              rw [← hp_comb, ← hβ0, zero_smul]; abel
            · have hrot : det2D (p0 b - p2 b, p0 c - p2 c) (p1 b - p2 b, p1 c - p2 c) =
                  det2D (p1 b - p0 b, p1 c - p0 c) (p2 b - p0 b, p2 c - p0 c) := by
                dsimp [det2D]; ring
              rw [hrot]; exact hdet_bc
          · exfalso
            have hc0 : p0 c = 0 := by
              by_contra hne
              have : 0 < w_star τ.1 * p0 c := mul_pos hα_pos (lt_of_le_of_ne hp0_c_nn (Ne.symm hne))
              nlinarith
            have hc1 : p1 c = 0 := by
              by_contra hne
              have : 0 < w_star τ.2.1 * p1 c := mul_pos hβ_pos (lt_of_le_of_ne hp1_c_nn (Ne.symm hne))
              nlinarith
            have hc2 : p2 c = 0 := by
              by_contra hne
              have : 0 < w_star τ.2.2 * p2 c := mul_pos hγ_pos (lt_of_le_of_ne hp2_c_nn (Ne.symm hne))
              nlinarith
            exact hNotAllC0 ⟨hc0, hc1, hc2⟩
    refine ⟨ch, hch_len_ge2, hch_nodup, ?_, ?_, ?_,
      fun u => ⟨fun h => (hch_mem u).mpr ((hVab_iff u).mpr h),
                fun h => (hVab_iff u).mp ((hch_mem u).mp h)⟩,
      hZeroChord⟩
    · intro h0
      have hch0 : ch[0]'h0 = u_a := by
        have hia' := hia_eq; subst hia_0; exact hia'
      rw [hch0, hu_a_eq]
    · intro hL
      have hchL : ch[ch.length - 1]'hL = u_b := by
        have hib' : ch[ib]'hib_lt = u_b := hib_eq
        have hidx : (⟨ch.length - 1, hL⟩ : Fin ch.length) = ⟨ib, hib_lt⟩ :=
          Fin.ext hib_last.symm
        exact (congrArg (fun idx : Fin ch.length => ch[idx.val]'idx.isLt) hidx).trans hib'
      rw [hchL, hu_b_eq]
    · intro k hk
      exact ⟨hch_strict_mono k (k + 1) (Nat.lt_of_succ_lt hk) hk (by omega),
             fun hab_edge => hDirImplies hab_edge k hk⟩
  have hAddCircle_sub_int : ∀ (y : ℝ) (k : ℤ),
      (QuotientAddGroup.mk (y - (k : ℝ)) : AddCircle (1 : ℝ)) = QuotientAddGroup.mk y := by
    intro y k
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    exact ⟨k, by rw [zsmul_one]; ring⟩
  have hR7 : ∀ u ∈ cyc₂_m, ∃ (i : Fin cyc_m.length) (α : ℝ),
      α ∈ Set.Icc (0 : ℝ) 1 ∧
      ι_surf (Pi.single u 1) =
        (1 - α) • Pi.single (cyc_m[i.val]'i.isLt) (1 : ℝ) +
        α • Pi.single (cyc_m[(i.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) (1 : ℝ) ∧
      (QuotientAddGroup.mk ((pFund u).2) : AddCircle (1 : ℝ)) =
        QuotientAddGroup.mk ((1 - α) * z_m i.castSucc + α * z_m i.succ) := by
    intro u hu
    obtain ⟨s, r, hp_u⟩ := hCyc2m_spec u hu
    set y : ℝ := (1 - (r.val : ℝ) / 8) * z_m_sd s.castSucc + ((r.val : ℝ) / 8) * z_m_sd s.succ
    have hsm : StrictMono z_m_sd := Fin.strictMono_iff_lt_succ.mpr hZm_mono
    have hlo : zm0 ≤ z_m_sd s.castSucc := hsm.monotone (Fin.zero_le _)
    have hstep : z_m_sd s.castSucc < z_m_sd s.succ := hZm_mono s
    have hhi : z_m_sd s.succ ≤ zm0 + 1 := hZm_last ▸ hsm.monotone (Fin.le_last _)
    have hr0 : (0 : ℝ) ≤ (r.val : ℝ) / 8 := by positivity
    have hr1 : (r.val : ℝ) / 8 ≤ 1 := by
      have hlt : (r.val : ℝ) < 8 := by exact_mod_cast r.isLt
      linarith
    have h1r0 : (0 : ℝ) ≤ 1 - (r.val : ℝ) / 8 := by linarith
    have hy_Icc : y ∈ Set.Icc zm0 (zm0 + 1) := by
      refine ⟨?_, ?_⟩
      · calc zm0
            = (1 - (r.val : ℝ) / 8) * zm0 + ((r.val : ℝ) / 8) * zm0 := by ring
          _ ≤ (1 - (r.val : ℝ) / 8) * z_m_sd s.castSucc + ((r.val : ℝ) / 8) * z_m_sd s.succ :=
              add_le_add (mul_le_mul_of_nonneg_left hlo h1r0)
                (mul_le_mul_of_nonneg_left (le_trans hlo (le_of_lt hstep)) hr0)
      · calc (1 - (r.val : ℝ) / 8) * z_m_sd s.castSucc + ((r.val : ℝ) / 8) * z_m_sd s.succ
            ≤ (1 - (r.val : ℝ) / 8) * (zm0 + 1) + ((r.val : ℝ) / 8) * (zm0 + 1) :=
              add_le_add (mul_le_mul_of_nonneg_left (le_trans (le_of_lt hstep) hhi) h1r0)
                (mul_le_mul_of_nonneg_left hhi hr0)
          _ = zm0 + 1 := by ring
    have hseam_west : cut2eaSeamLine zm0 zp0_sh (-(1 / 8 : ℝ)) = zm0 := by
      unfold cut2eaSeamLine; ring
    have hp_m_fund : (-(1 / 8 : ℝ), y) ∈ S_fund :=
      ⟨le_rfl, by norm_num, by change cut2eaSeamLine zm0 zp0_sh (-(1 / 8 : ℝ)) ≤ y; rw [hseam_west]; exact hy_Icc.1,
       by change y ≤ cut2eaSeamLine zm0 zp0_sh (-(1 / 8 : ℝ)) + 1; rw [hseam_west]; exact hy_Icc.2⟩
    have hIota_u : ι_surf (Pi.single u 1) = Ψ (-(1 / 8 : ℝ), y) := by
      rw [hIota_single, hp_u, (hWrapStrip (-(1 / 8 : ℝ), y)).2.2.2.1, hΨ_liftHalf _ hp_m_fund]
    have hp_u_snd : (pFund u).2 = y - (cut2eqWrapZ y : ℝ) := by
      rw [hp_u]; rfl
    obtain ⟨i, α, hα_Icc, hΨ_eq, hQuot_eq⟩ := hΨ_bdry_m y hy_Icc
    refine ⟨i, α, hα_Icc, hIota_u.trans hΨ_eq, ?_⟩
    rw [hp_u_snd, hAddCircle_sub_int, hQuot_eq]
  have hR8 : ∀ u ∈ cyc₂_p, ∃ (i : Fin cyc_p.length) (α : ℝ),
      α ∈ Set.Icc (0 : ℝ) 1 ∧
      ι_surf (Pi.single u 1) =
        (1 - α) • Pi.single (cyc_p[i.val]'i.isLt) (1 : ℝ) +
        α • Pi.single (cyc_p[(i.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) (1 : ℝ) ∧
      (QuotientAddGroup.mk ((pFund u).2) : AddCircle (1 : ℝ)) =
        QuotientAddGroup.mk ((1 - α) * z_p i.castSucc + α * z_p i.succ) := by
    intro u hu
    obtain ⟨j, r, hp_u⟩ := hCyc2p_spec u hu
    set y : ℝ := (1 - (r.val : ℝ) / 8) * zp_sh j.castSucc + ((r.val : ℝ) / 8) * zp_sh j.succ
    have hsm : StrictMono zp_sh := Fin.strictMono_iff_lt_succ.mpr hZp_mono
    have hlo : zp0_sh ≤ zp_sh j.castSucc := hsm.monotone (Fin.zero_le _)
    have hstep : zp_sh j.castSucc < zp_sh j.succ := hZp_mono j
    have hhi : zp_sh j.succ ≤ zp0_sh + 1 := hZp_last ▸ hsm.monotone (Fin.le_last _)
    have hr0 : (0 : ℝ) ≤ (r.val : ℝ) / 8 := by positivity
    have hr1 : (r.val : ℝ) / 8 ≤ 1 := by
      have hlt : (r.val : ℝ) < 8 := by exact_mod_cast r.isLt
      linarith
    have h1r0 : (0 : ℝ) ≤ 1 - (r.val : ℝ) / 8 := by linarith
    have hy_Icc : y ∈ Set.Icc zp0_sh (zp0_sh + 1) := by
      refine ⟨?_, ?_⟩
      · calc zp0_sh
            = (1 - (r.val : ℝ) / 8) * zp0_sh + ((r.val : ℝ) / 8) * zp0_sh := by ring
          _ ≤ (1 - (r.val : ℝ) / 8) * zp_sh j.castSucc + ((r.val : ℝ) / 8) * zp_sh j.succ :=
              add_le_add (mul_le_mul_of_nonneg_left hlo h1r0)
                (mul_le_mul_of_nonneg_left (le_trans hlo (le_of_lt hstep)) hr0)
      · calc (1 - (r.val : ℝ) / 8) * zp_sh j.castSucc + ((r.val : ℝ) / 8) * zp_sh j.succ
            ≤ (1 - (r.val : ℝ) / 8) * (zp0_sh + 1) + ((r.val : ℝ) / 8) * (zp0_sh + 1) :=
              add_le_add (mul_le_mul_of_nonneg_left (le_trans (le_of_lt hstep) hhi) h1r0)
                (mul_le_mul_of_nonneg_left hhi hr0)
          _ = zp0_sh + 1 := by ring
    have hseam_east : cut2eaSeamLine zm0 zp0_sh (1 / 8 : ℝ) = zp0_sh := by
      unfold cut2eaSeamLine; ring
    have hp_p_fund : ((1 / 8 : ℝ), y) ∈ S_fund :=
      ⟨by norm_num, le_rfl, by change cut2eaSeamLine zm0 zp0_sh (1 / 8 : ℝ) ≤ y; rw [hseam_east]; exact hy_Icc.1,
       by change y ≤ cut2eaSeamLine zm0 zp0_sh (1 / 8 : ℝ) + 1; rw [hseam_east]; exact hy_Icc.2⟩
    have hIota_u : ι_surf (Pi.single u 1) = Ψ ((1 / 8 : ℝ), y) := by
      rw [hIota_single, hp_u, (hWrapStrip ((1 / 8 : ℝ), y)).2.2.2.1, hΨ_liftHalf _ hp_p_fund]
    have hp_u_snd : (pFund u).2 = y - (cut2eqWrapZ y : ℝ) := by
      rw [hp_u]; rfl
    obtain ⟨i, α, hα_Icc, hΨ_eq, hQuot_eq⟩ := hΨ_bdry_p y hy_Icc
    refine ⟨i, α, hα_Icc, hIota_u.trans hΨ_eq, ?_⟩
    rw [hp_u_snd, hAddCircle_sub_int, hQuot_eq]
  exact ⟨hOri₂, hR2, hR3, hR4, hR5, hR6, hR7, hR8⟩


theorem cut2ea_quotient_strip_mesh_to_annulus : ∀ (N₁ : ℕ) (tris_ann : List (CombTri N₁)) (cyc_m cyc_p : List (Fin N₁))
      (z_m : Fin (cyc_m.length + 1) → ℝ) (z_p : Fin (cyc_p.length + 1) → ℝ)
      (M L_m L_p : ℕ) (z_m_sd : Fin (L_m + 1) → ℝ) (zp_sh : Fin (L_p + 1) → ℝ)
      (mTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (Ψ : ℝ × ℝ → (Fin N₁ → ℝ)),
      IsCut2EOriAnnulus2 N₁ tris_ann cyc_m cyc_p →
      IsCut2EAParaPeriodicMesh tris_ann cyc_m cyc_p z_m z_p
        M L_m L_p z_m_sd zp_sh mTris Ψ →
      ∃ (N₂ : ℕ) (tris₂ : List (CombTri N₂)) (cyc₂_m cyc₂_p : List (Fin N₂))
        (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ))
        (pFund : Fin N₂ → ℝ × ℝ) (sh₁ sh₂ : CombTri N₂ → ℤ),
        IsCut2EAnnulusRefinement tris_ann cyc_m cyc_p z_m z_p
          N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund ∧
        IsCut2EPeriodicStripGeom tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ :=
by
  classical
  intro N₁ tris_ann cyc_m cyc_p z_m z_p M L_m L_p z_m_sd zp_sh mTris Ψ hAnn hMesh
  have hBase : IsCut2EQLiftedStripBase (z_m_sd 0) (zp_sh 0) mTris Ψ := by
    have ⟨_, _, _, _, _, _, _, _, hmTris_ne, hTriProps, hPairDisj, _, hCoverFund,
        _, _, _, _, _, hSeamPer, _⟩ := hMesh
    let zm0 : ℝ := z_m_sd 0
    let zp0_sh : ℝ := zp_sh 0
    let S_fund : Set (ℝ × ℝ) := cut2eaFundSet zm0 zp0_sh
    let S_half : Set (ℝ × ℝ) := cut2eaHalfFundSet zm0 zp0_sh
    let N₂ : ℕ := cut2eqNumVerts mTris
    let tris₂ : List (CombTri N₂) := cut2eqTris2 mTris
    let pFund : Fin N₂ → ℝ × ℝ := cut2eqPFund mTris
    let sh₁ : CombTri N₂ → ℤ := cut2eqSh1 mTris
    let sh₂ : CombTri N₂ → ℤ := cut2eqSh2 mTris
    
    have hWrapLaws : ∀ p : ℝ × ℝ,
        -(1 / 2 : ℝ) < (cut2eqWrapStrip p).1.2 ∧
        (cut2eqWrapStrip p).1.2 ≤ 1 / 2 ∧
        cut2eAddZ1 (cut2eqWrapStrip p).1 (cut2eqWrapStrip p).2 = p ∧
        cut2eqLiftHalf zm0 zp0_sh (cut2eqWrapStrip p).1 = cut2eqLiftHalf zm0 zp0_sh p ∧
        (∀ m : ℤ, (cut2eqWrapStrip (cut2eAddZ1 p m)).1 = (cut2eqWrapStrip p).1) := by
      intro p
      have hfl1 : (Int.floor (1 / 2 - p.2) : ℝ) ≤ 1 / 2 - p.2 := Int.floor_le _
      have hfl2 : 1 / 2 - p.2 < (Int.floor (1 / 2 - p.2) : ℝ) + 1 := Int.lt_floor_add_one _
      have hlo : -(1 / 2 : ℝ) < (cut2eqWrapStrip p).1.2 := by
        dsimp only [cut2eqWrapStrip, cut2eqWrapZ]
        push_cast
        linarith
      have hhi : (cut2eqWrapStrip p).1.2 ≤ 1 / 2 := by
        dsimp only [cut2eqWrapStrip, cut2eqWrapZ]
        push_cast
        linarith
      have hadd : cut2eAddZ1 (cut2eqWrapStrip p).1 (cut2eqWrapStrip p).2 = p := by
        ext <;> simp [cut2eAddZ1, cut2eqWrapStrip]
      have hlift : cut2eqLiftHalf zm0 zp0_sh (cut2eqWrapStrip p).1 =
          cut2eqLiftHalf zm0 zp0_sh p := by
        dsimp only [cut2eqLiftHalf, cut2eqWrapStrip, cut2eAddZ1]
        ext
        · rfl
        · dsimp only
          have harg : cut2eaSeamLine zm0 zp0_sh p.1 - (p.2 - (cut2eqWrapZ p.2 : ℝ)) =
              (cut2eaSeamLine zm0 zp0_sh p.1 - p.2) + (cut2eqWrapZ p.2 : ℝ) := by ring
          rw [harg, Int.floor_add_intCast]
          push_cast
          ring
      have hper : ∀ m : ℤ, (cut2eqWrapStrip (cut2eAddZ1 p m)).1 = (cut2eqWrapStrip p).1 := by
        intro m
        dsimp only [cut2eqWrapStrip, cut2eAddZ1, cut2eqWrapZ]
        ext
        · rfl
        · dsimp only
          have harg : 1 / 2 - (p.2 + (m : ℝ)) = (1 / 2 - p.2) - (m : ℝ) := by ring
          rw [harg, Int.floor_sub_intCast]
          push_cast
          ring
      exact ⟨hlo, hhi, hadd, hlift, hper⟩
    have hLiftMem : ∀ q : ℝ × ℝ, -(1 / 8 : ℝ) ≤ q.1 ∧ q.1 ≤ 1 / 8 →
        cut2eqLiftHalf zm0 zp0_sh q ∈ S_half := by
      rintro q ⟨hq1_lo, hq1_hi⟩
      dsimp only [S_half, cut2eaHalfFundSet, cut2eqLiftHalf, cut2eAddZ1, Set.mem_ofPred_eq]
      have h1 : (Int.floor (cut2eaSeamLine zm0 zp0_sh q.1 - q.2) : ℝ) ≤
          cut2eaSeamLine zm0 zp0_sh q.1 - q.2 := Int.floor_le _
      have h2 : cut2eaSeamLine zm0 zp0_sh q.1 - q.2 <
          (Int.floor (cut2eaSeamLine zm0 zp0_sh q.1 - q.2) : ℝ) + 1 := Int.lt_floor_add_one _
      refine ⟨hq1_lo, hq1_hi, ?_, ?_⟩ <;> (push_cast; linarith)
    have hLiftFix : ∀ p ∈ S_half, cut2eqLiftHalf zm0 zp0_sh p = p := by
      rintro p ⟨_, _, hp_gt, hp_le⟩
      have hfl : Int.floor (cut2eaSeamLine zm0 zp0_sh p.1 - p.2) = -1 := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      dsimp only [cut2eqLiftHalf, cut2eAddZ1]
      rw [hfl]
      ext <;> simp
    have hLiftPsi : ∀ p ∈ S_fund, Ψ (cut2eqLiftHalf zm0 zp0_sh p) = Ψ p := by
      rintro p ⟨hp1_lo, hp1_hi, hp2_lo, hp2_hi⟩
      rcases lt_or_eq_of_le hp2_lo with hlt | heq
      · rw [hLiftFix p ⟨hp1_lo, hp1_hi, hlt, hp2_hi⟩]
      · have hzero : cut2eaSeamLine zm0 zp0_sh p.1 - p.2 = 0 := by linarith
        have hEqLift : cut2eqLiftHalf zm0 zp0_sh p =
            (p.1, cut2eaSeamLine zm0 zp0_sh p.1 + 1) := by
          dsimp only [cut2eqLiftHalf, cut2eAddZ1]
          rw [hzero, Int.floor_zero]
          ext
          · rfl
          · dsimp only; push_cast; linarith [heq]
        have hp_eq : p = (p.1, cut2eaSeamLine zm0 zp0_sh p.1) := by
          ext
          · rfl
          · exact heq.symm
        rw [hEqLift, ← hSeamPer p.1 ⟨hp1_lo, hp1_hi⟩, ← hp_eq]
    
    have hN2_pos : 0 < N₂ := by
      obtain ⟨T₀, hT₀⟩ := List.exists_mem_of_ne_nil mTris hmTris_ne
      refine Finset.card_pos.mpr ⟨(cut2eqWrapStrip T₀.1).1, ?_⟩
      unfold cut2eqFundVerts
      exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨T₀, hT₀, by simp⟩)
    have hTris2_ne : tris₂ ≠ [] := by
      intro hnil
      have hlen : tris₂.length = mTris.length := by
        simp [tris₂, cut2eqTris2]
      rw [hnil, List.length_nil] at hlen
      exact hmTris_ne (List.eq_nil_of_length_eq_zero hlen.symm)
    have hInj_pFund : Function.Injective pFund := by
      intro u₁ u₂ hEq
      exact ((cut2eqFundVerts mTris).equivFin.symm.injective) (Subtype.ext hEq)
    have hVertOrigin : ∀ u : Fin N₂,
        ∃ T ∈ mTris, ∃ q ∈ tri2Verts T, (cut2eqWrapStrip q).1 = pFund u := by
      intro u
      have hmem : pFund u ∈ cut2eqFundVerts mTris :=
        ((cut2eqFundVerts mTris).equivFin.symm u).2
      unfold cut2eqFundVerts at hmem
      rw [List.mem_toFinset, List.mem_flatMap] at hmem
      rcases hmem with ⟨T, hT, hq⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with h1 | h2 | h3
      · exact ⟨T, hT, T.1, by simp [tri2Verts], h1.symm⟩
      · exact ⟨T, hT, T.2.1, by simp [tri2Verts], h2.symm⟩
      · exact ⟨T, hT, T.2.2, by simp [tri2Verts], h3.symm⟩
    have hFundBounds : ∀ u : Fin N₂,
        -(1 / 8 : ℝ) ≤ (pFund u).1 ∧ (pFund u).1 ≤ 1 / 8 ∧
        -(1 / 2 : ℝ) < (pFund u).2 ∧ (pFund u).2 ≤ 1 / 2 := by
      intro u
      obtain ⟨T, hT, q, hq_v, hq_eq⟩ := hVertOrigin u
      have hT_props := hTriProps T hT
      have hq_fund : q ∈ S_fund := by
        have hq_or : q = T.1 ∨ q = T.2.1 ∨ q = T.2.2 := by simpa [tri2Verts] using hq_v
        rcases hq_or with rfl | rfl | rfl
        · exact hT_props.1
        · exact hT_props.2.1
        · exact hT_props.2.2.1
      have hw := hWrapLaws q
      have h1 : (pFund u).1 = q.1 := by
        rw [← hq_eq]; rfl
      rw [h1, ← hq_eq]
      exact ⟨hq_fund.1, hq_fund.2.1, hw.1, hw.2.1⟩
    have hLatticeInj : ∀ u₁ u₂ : Fin N₂, ∀ m₁ m₂ : ℤ,
        cut2eAddZ1 (pFund u₁) m₁ = cut2eAddZ1 (pFund u₂) m₂ → u₁ = u₂ ∧ m₁ = m₂ := by
      intro u₁ u₂ m₁ m₂ hEq
      have hb₁ := hFundBounds u₁
      have hb₂ := hFundBounds u₂
      have hEq1 : (pFund u₁).1 = (pFund u₂).1 := by
        simpa [cut2eAddZ1] using congrArg Prod.fst hEq
      have hEq2 : (pFund u₁).2 + (m₁ : ℝ) = (pFund u₂).2 + (m₂ : ℝ) := by
        simpa [cut2eAddZ1] using congrArg Prod.snd hEq
      have hdiff_lo : (-1 : ℝ) < ((m₁ - m₂ : ℤ) : ℝ) := by push_cast; linarith
      have hdiff_hi : ((m₁ - m₂ : ℤ) : ℝ) < 1 := by push_cast; linarith
      have hlo_z : (-1 : ℤ) < m₁ - m₂ := by exact_mod_cast hdiff_lo
      have hhi_z : m₁ - m₂ < 1 := by exact_mod_cast hdiff_hi
      have hm_eq : m₁ = m₂ := by omega
      subst hm_eq
      have hp2 : (pFund u₁).2 = (pFund u₂).2 := by linarith
      exact ⟨hInj_pFund (Prod.ext hEq1 hp2), rfl⟩
    have hTriPFund : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (hT : T ∈ mTris),
        let τ := cut2eqTriOfMem mTris T hT
        pFund τ.1 = (cut2eqWrapStrip T.1).1 ∧
        pFund τ.2.1 = (cut2eqWrapStrip T.2.1).1 ∧
        pFund τ.2.2 = (cut2eqWrapStrip T.2.2).1 := by
      intro T hT
      dsimp only [pFund, cut2eqPFund, cut2eqTriOfMem]
      simp only [Equiv.symm_apply_apply, and_self]
    have hWrapEqShift : ∀ a b : ℝ × ℝ,
        (cut2eqWrapStrip a).1 = (cut2eqWrapStrip b).1 →
        ∃ d : ℤ, b = cut2eAddZ1 a d := by
      intro a b hEq
      have hEq1 : a.1 = b.1 := by
        simpa [cut2eqWrapStrip] using congrArg Prod.fst hEq
      have hEq2 : a.2 - (cut2eqWrapZ a.2 : ℝ) = b.2 - (cut2eqWrapZ b.2 : ℝ) := by
        simpa [cut2eqWrapStrip] using congrArg Prod.snd hEq
      refine ⟨cut2eqWrapZ b.2 - cut2eqWrapZ a.2, ?_⟩
      ext
      · exact hEq1.symm
      · dsimp only [cut2eAddZ1]
        push_cast
        linarith
    
    have hSmallDiffEq : ∀ a b : ℝ × ℝ,
        (cut2eqWrapStrip a).1 = (cut2eqWrapStrip b).1 →
        |(b - a).2| ≤ 3 / 16 → a = b := by
      intro a b hWrap hSmall
      obtain ⟨d, rfl⟩ := hWrapEqShift a b hWrap
      have hd_abs : |(d : ℝ)| ≤ 3 / 16 := by
        have hsub : (cut2eAddZ1 a d - a).2 = (d : ℝ) := by
          dsimp [cut2eAddZ1]; ring
        rwa [hsub] at hSmall
      have hd_bounds := abs_le.mp hd_abs
      have hd_lo : (-1 : ℤ) < d := by
        have : (-1 : ℝ) < (d : ℝ) := by linarith
        exact_mod_cast this
      have hd_hi : d < 1 := by
        have : (d : ℝ) < 1 := by linarith
        exact_mod_cast this
      have hd0 : d = 0 := by omega
      subst hd0
      ext <;> simp [cut2eAddZ1]
    have hCornersNe : ∀ τ ∈ tris₂, τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1 := by
      intro τ hτ
      dsimp only [tris₂, cut2eqTris2] at hτ
      rw [List.mem_map] at hτ
      rcases hτ with ⟨⟨T, hT⟩, _, rfl⟩
      have hTP := hTriProps T hT
      have hPF := hTriPFund T hT
      have hdet : 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) := hTP.2.2.2.2.2.2.2.2.2
      refine ⟨?_, ?_, ?_⟩
      · intro h12
        have hW : (cut2eqWrapStrip T.1).1 = (cut2eqWrapStrip T.2.1).1 := by
          rw [← hPF.1, ← hPF.2.1, h12]
        have hEqT : T.1 = T.2.1 := hSmallDiffEq T.1 T.2.1 hW hTP.2.2.2.2.1
        rw [hEqT, sub_self] at hdet
        simp [det2D] at hdet
      · intro h23
        have hW : (cut2eqWrapStrip T.2.1).1 = (cut2eqWrapStrip T.2.2).1 := by
          rw [← hPF.2.1, ← hPF.2.2, h23]
        have hEqT : T.2.1 = T.2.2 := hSmallDiffEq T.2.1 T.2.2 hW hTP.2.2.2.2.2.2.2.2.1
        rw [hEqT] at hdet
        have hzero : det2D (T.2.2 - T.1) (T.2.2 - T.1) = 0 := by unfold det2D; ring
        linarith
      · intro h31
        have hW : (cut2eqWrapStrip T.1).1 = (cut2eqWrapStrip T.2.2).1 := by
          rw [← hPF.1, ← hPF.2.2, h31]
        have hEqT : T.1 = T.2.2 := hSmallDiffEq T.1 T.2.2 hW hTP.2.2.2.2.2.2.1
        rw [← hEqT, sub_self] at hdet
        simp [det2D] at hdet
    let phi : ℝ × ℝ → ℝ := fun p => p.2 - cut2eaSeamLine zm0 zp0_sh p.1
    have hPhiSumBounds : ∀ T ∈ mTris,
        0 < phi T.1 + phi T.2.1 + phi T.2.2 ∧ phi T.1 + phi T.2.1 + phi T.2.2 < 3 := by
      intro T hT
      have hTP := hTriProps T hT
      rcases hTP.1 with ⟨_, _, h0_lo, h0_hi⟩
      rcases hTP.2.1 with ⟨_, _, h1_lo, h1_hi⟩
      rcases hTP.2.2.1 with ⟨_, _, h2_lo, h2_hi⟩
      have hdet : 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) := hTP.2.2.2.2.2.2.2.2.2
      have hp0_lo : 0 ≤ phi T.1 := by dsimp [phi]; linarith
      have hp0_hi : phi T.1 ≤ 1 := by dsimp [phi]; linarith
      have hp1_lo : 0 ≤ phi T.2.1 := by dsimp [phi]; linarith
      have hp1_hi : phi T.2.1 ≤ 1 := by dsimp [phi]; linarith
      have hp2_lo : 0 ≤ phi T.2.2 := by dsimp [phi]; linarith
      have hp2_hi : phi T.2.2 ≤ 1 := by dsimp [phi]; linarith
      constructor
      · rcases lt_or_eq_of_le (show 0 ≤ phi T.1 + phi T.2.1 + phi T.2.2 by linarith) with hpos | hzero
        · exact hpos
        · exfalso
          have hy0 : T.1.2 = cut2eaSeamLine zm0 zp0_sh T.1.1 := by dsimp [phi] at *; linarith
          have hy1 : T.2.1.2 = cut2eaSeamLine zm0 zp0_sh T.2.1.1 := by dsimp [phi] at *; linarith
          have hy2 : T.2.2.2 = cut2eaSeamLine zm0 zp0_sh T.2.2.1 := by dsimp [phi] at *; linarith
          have hdet0 : det2D (T.2.1 - T.1) (T.2.2 - T.1) = 0 := by
            unfold det2D
            simp only [Prod.fst_sub, Prod.snd_sub, hy0, hy1, hy2, cut2eaSeamLine]
            ring
          linarith
      · rcases lt_or_eq_of_le (show phi T.1 + phi T.2.1 + phi T.2.2 ≤ 3 by linarith) with hlt | hthree
        · exact hlt
        · exfalso
          have hy0 : T.1.2 = cut2eaSeamLine zm0 zp0_sh T.1.1 + 1 := by dsimp [phi] at *; linarith
          have hy1 : T.2.1.2 = cut2eaSeamLine zm0 zp0_sh T.2.1.1 + 1 := by dsimp [phi] at *; linarith
          have hy2 : T.2.2.2 = cut2eaSeamLine zm0 zp0_sh T.2.2.1 + 1 := by dsimp [phi] at *; linarith
          have hdet0 : det2D (T.2.1 - T.1) (T.2.2 - T.1) = 0 := by
            unfold det2D
            simp only [Prod.fst_sub, Prod.snd_sub, hy0, hy1, hy2, cut2eaSeamLine]
            ring
          linarith
    have hFinsetInj : ∀ r s : Fin mTris.length,
        dTriFinset (cut2eqTriOfMem mTris (mTris[r.val]'r.isLt) (List.getElem_mem r.isLt)) =
          dTriFinset (cut2eqTriOfMem mTris (mTris[s.val]'s.isLt) (List.getElem_mem s.isLt)) →
        r = s := by
      intro r s hSetEq
      let T₁ := mTris[r.val]'r.isLt
      let T₂ := mTris[s.val]'s.isLt
      have hT₁ : T₁ ∈ mTris := List.getElem_mem r.isLt
      have hT₂ : T₂ ∈ mTris := List.getElem_mem s.isLt
      let τ₁ := cut2eqTriOfMem mTris T₁ hT₁
      let τ₂ := cut2eqTriOfMem mTris T₂ hT₂
      have hτ₁_mem : τ₁ ∈ tris₂ := by
        dsimp only [tris₂, cut2eqTris2]
        exact List.mem_map.mpr ⟨⟨T₁, hT₁⟩, List.mem_attach _ _, rfl⟩
      have hτ₂_mem : τ₂ ∈ tris₂ := by
        dsimp only [tris₂, cut2eqTris2]
        exact List.mem_map.mpr ⟨⟨T₂, hT₂⟩, List.mem_attach _ _, rfl⟩
      obtain ⟨h12_1, h23_1, h31_1⟩ := hCornersNe τ₁ hτ₁_mem
      obtain ⟨h12_2, h23_2, h31_2⟩ := hCornersNe τ₂ hτ₂_mem
      let u : Fin 3 → Fin N₂ := fun i =>
        match i.val with | 0 => τ₁.1 | 1 => τ₁.2.1 | _ => τ₁.2.2
      let v : Fin 3 → Fin N₂ := fun i =>
        match i.val with | 0 => τ₂.1 | 1 => τ₂.2.1 | _ => τ₂.2.2
      let a : Fin 3 → ℝ × ℝ := fun i =>
        match i.val with | 0 => T₁.1 | 1 => T₁.2.1 | _ => T₁.2.2
      let b : Fin 3 → ℝ × ℝ := fun i =>
        match i.val with | 0 => T₂.1 | 1 => T₂.2.1 | _ => T₂.2.2
      have hu_inj : Function.Injective u := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp only [u] at hij ⊢
        · exact absurd hij h12_1
        · exact absurd hij.symm h31_1
        · exact absurd hij.symm h12_1
        · exact absurd hij h23_1
        · exact absurd hij h31_1
        · exact absurd hij.symm h23_1
      have hex_j : ∀ i : Fin 3, ∃ j : Fin 3, v j = u i := by
        intro i
        have hi_mem : u i ∈ dTriFinset τ₁ := by
          fin_cases i <;> simp [u, dTriFinset]
        rw [hSetEq] at hi_mem
        simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hi_mem
        rcases hi_mem with h0 | h1 | h2
        · exact ⟨0, h0.symm⟩
        · exact ⟨1, h1.symm⟩
        · exact ⟨2, h2.symm⟩
      let π_fn : Fin 3 → Fin 3 := fun i => Classical.choose (hex_j i)
      have hπ_spec : ∀ i : Fin 3, v (π_fn i) = u i := fun i => Classical.choose_spec (hex_j i)
      have hπ_inj : Function.Injective π_fn := by
        intro i₁ i₂ hEq
        apply hu_inj
        rw [← hπ_spec i₁, ← hπ_spec i₂, hEq]
      let e_π : Fin 3 ≃ Fin 3 := Equiv.ofBijective π_fn hπ_inj.bijective_of_finite
      have he_spec : ∀ i : Fin 3, v (e_π i) = u i := hπ_spec
      have hPF₁ := hTriPFund T₁ hT₁
      have hPF₂ := hTriPFund T₂ hT₂
      dsimp only at hPF₁ hPF₂
      have hp_u : ∀ i : Fin 3, pFund (u i) = (cut2eqWrapStrip (a i)).1 := by
        intro i
        fin_cases i <;> simp only [u, a]
        · exact hPF₁.1
        · exact hPF₁.2.1
        · exact hPF₁.2.2
      have hp_v : ∀ j : Fin 3, pFund (v j) = (cut2eqWrapStrip (b j)).1 := by
        intro j
        fin_cases j <;> simp only [v, b]
        · exact hPF₂.1
        · exact hPF₂.2.1
        · exact hPF₂.2.2
      have hex_d : ∀ i : Fin 3, ∃ d : ℤ, b (e_π i) = cut2eAddZ1 (a i) d := by
        intro i
        apply hWrapEqShift
        rw [← hp_u i, ← hp_v (e_π i), he_spec i]
      let d_fn : Fin 3 → ℤ := fun i => Classical.choose (hex_d i)
      have hd_spec : ∀ i : Fin 3, b (e_π i) = cut2eAddZ1 (a i) (d_fn i) :=
        fun i => Classical.choose_spec (hex_d i)
      have ha_diff : ∀ i k : Fin 3, |(a i - a k).2| ≤ 3 / 16 := by
        have hTP := hTriProps T₁ hT₁
        have h01 := hTP.2.2.2.2.1
        have h02 := hTP.2.2.2.2.2.2.1
        have h12 := hTP.2.2.2.2.2.2.2.2.1
        intro i k
        fin_cases i <;> fin_cases k <;> simp only [a]
        · simp; norm_num
        · rw [show (T₁.1 - T₁.2.1).2 = -(T₁.2.1 - T₁.1).2 by simp, abs_neg]; exact h01
        · rw [show (T₁.1 - T₁.2.2).2 = -(T₁.2.2 - T₁.1).2 by simp, abs_neg]; exact h02
        · exact h01
        · simp; norm_num
        · rw [show (T₁.2.1 - T₁.2.2).2 = -(T₁.2.2 - T₁.2.1).2 by simp, abs_neg]; exact h12
        · exact h02
        · exact h12
        · simp; norm_num
      have hb_diff : ∀ i k : Fin 3, |(b i - b k).2| ≤ 3 / 16 := by
        have hTP := hTriProps T₂ hT₂
        have h01 := hTP.2.2.2.2.1
        have h02 := hTP.2.2.2.2.2.2.1
        have h12 := hTP.2.2.2.2.2.2.2.2.1
        intro i k
        fin_cases i <;> fin_cases k <;> simp only [b]
        · simp; norm_num
        · rw [show (T₂.1 - T₂.2.1).2 = -(T₂.2.1 - T₂.1).2 by simp, abs_neg]; exact h01
        · rw [show (T₂.1 - T₂.2.2).2 = -(T₂.2.2 - T₂.1).2 by simp, abs_neg]; exact h02
        · exact h01
        · simp; norm_num
        · rw [show (T₂.2.1 - T₂.2.2).2 = -(T₂.2.2 - T₂.2.1).2 by simp, abs_neg]; exact h12
        · exact h02
        · exact h12
        · simp; norm_num
      have hd_const : ∀ i : Fin 3, d_fn i = d_fn 0 := by
        intro i
        have h1 := ha_diff i 0
        have h2 := hb_diff (e_π i) (e_π 0)
        have hrel : (b (e_π i) - b (e_π 0)).2 =
            (a i - a 0).2 + ((d_fn i - d_fn 0 : ℤ) : ℝ) := by
          rw [hd_spec i, hd_spec 0]
          dsimp [cut2eAddZ1]
          push_cast
          ring
        have habs1 := abs_le.mp h1
        have habs2 := abs_le.mp h2
        have hlo_r : (-1 : ℝ) < ((d_fn i - d_fn 0 : ℤ) : ℝ) := by linarith
        have hhi_r : ((d_fn i - d_fn 0 : ℤ) : ℝ) < 1 := by linarith
        have hlo_z : (-1 : ℤ) < d_fn i - d_fn 0 := by exact_mod_cast hlo_r
        have hhi_z : d_fn i - d_fn 0 < 1 := by exact_mod_cast hhi_r
        omega
      let d₀ : ℤ := d_fn 0
      have hb_shift : ∀ i : Fin 3, b (e_π i) = cut2eAddZ1 (a i) d₀ := by
        intro i
        rw [hd_spec i, hd_const i]
      have hphi_shift : ∀ i : Fin 3, phi (b (e_π i)) = phi (a i) + (d₀ : ℝ) := by
        intro i
        rw [hb_shift i]
        dsimp [phi, cut2eAddZ1]
        ring
      have hSumEq : (∑ i : Fin 3, phi (b i)) = (∑ i : Fin 3, phi (a i)) + 3 * (d₀ : ℝ) := by
        rw [← Equiv.sum_comp e_π (fun j => phi (b j))]
        simp only [Fin.sum_univ_three, hphi_shift]
        ring
      have hSumA : ∑ i : Fin 3, phi (a i) = phi T₁.1 + phi T₁.2.1 + phi T₁.2.2 := by
        rw [Fin.sum_univ_three]; rfl
      have hSumB : ∑ i : Fin 3, phi (b i) = phi T₂.1 + phi T₂.2.1 + phi T₂.2.2 := by
        rw [Fin.sum_univ_three]; rfl
      have hBnd₁ := hPhiSumBounds T₁ hT₁
      have hBnd₂ := hPhiSumBounds T₂ hT₂
      have hd0_lo_r : (-1 : ℝ) < (d₀ : ℝ) := by linarith
      have hd0_hi_r : (d₀ : ℝ) < 1 := by linarith
      have hd0_lo : (-1 : ℤ) < d₀ := by exact_mod_cast hd0_lo_r
      have hd0_hi : d₀ < 1 := by exact_mod_cast hd0_hi_r
      have hd0_zero : d₀ = 0 := by omega
      have hb_eq_a : ∀ i : Fin 3, b (e_π i) = a i := by
        intro i
        rw [hb_shift i, hd0_zero]
        ext <;> simp [cut2eAddZ1]
      have hVertsEq : tri2Verts T₁ = tri2Verts T₂ := by
        ext q
        simp only [tri2Verts, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro (rfl | rfl | rfl)
          · have hq : b (e_π 0) = T₁.1 := hb_eq_a 0
            rw [← hq]; generalize e_π 0 = j; fin_cases j <;> simp [b]
          · have hq : b (e_π 1) = T₁.2.1 := hb_eq_a 1
            rw [← hq]; generalize e_π 1 = j; fin_cases j <;> simp [b]
          · have hq : b (e_π 2) = T₁.2.2 := hb_eq_a 2
            rw [← hq]; generalize e_π 2 = j; fin_cases j <;> simp [b]
        · rintro (rfl | rfl | rfl)
          · have hq : a (e_π.symm 0) = T₂.1 := by
              simpa [b] using (hb_eq_a (e_π.symm 0)).symm
            rw [← hq]; generalize e_π.symm 0 = i; fin_cases i <;> simp [a]
          · have hq : a (e_π.symm 1) = T₂.2.1 := by
              simpa [b] using (hb_eq_a (e_π.symm 1)).symm
            rw [← hq]; generalize e_π.symm 1 = i; fin_cases i <;> simp [a]
          · have hq : a (e_π.symm 2) = T₂.2.2 := by
              simpa [b] using (hb_eq_a (e_π.symm 2)).symm
            rw [← hq]; generalize e_π.symm 2 = i; fin_cases i <;> simp [a]
      by_contra hne
      exact (hPairDisj r s hne).1 hVertsEq
    have hTriIdxInj : ∀ r s : Fin mTris.length,
        cut2eqTriOfMem mTris (mTris[r.val]'r.isLt) (List.getElem_mem r.isLt) =
          cut2eqTriOfMem mTris (mTris[s.val]'s.isLt) (List.getElem_mem s.isLt) → r = s := by
      intro r s hEq
      exact hFinsetInj r s (congrArg dTriFinset hEq)
    have hNodupF2 : (tris₂.map dTriFinset).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro i j hij
      dsimp only at hij
      have hlen : (tris₂.map dTriFinset).length = mTris.length := by
        simp [tris₂, cut2eqTris2]
      let r : Fin mTris.length := ⟨i.val, hlen ▸ i.isLt⟩
      let s : Fin mTris.length := ⟨j.val, hlen ▸ j.isLt⟩
      have hget : ∀ (k : Fin (tris₂.map dTriFinset).length),
          (tris₂.map dTriFinset)[k.val] =
            dTriFinset (cut2eqTriOfMem mTris (mTris[k.val]'(hlen ▸ k.isLt))
              (List.getElem_mem (hlen ▸ k.isLt))) := by
        intro k
        simp [tris₂, cut2eqTris2]
      rw [hget i, hget j] at hij
      have hrs : r = s := hFinsetInj r s hij
      have hrs_val : r.val = s.val := congrArg Fin.val hrs
      exact Fin.ext hrs_val
    
    have hLiftFormula : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (hT : T ∈ mTris) (k : ℤ),
        let τ := cut2eqTriOfMem mTris T hT
        let m₀ := (cut2eqWrapStrip T.1).2
        cut2eLiftTri2D pFund sh₁ sh₂ τ k = cut2eqShiftTri T (k - m₀) := by
      intro T hT k
      let τ := cut2eqTriOfMem mTris T hT
      let pred : {T' // T' ∈ mTris} → Bool := fun x => decide (cut2eqTriOfMem mTris x.1 x.2 = τ)
      have hFindMem : ∃ x ∈ mTris.attach, pred x = true :=
        ⟨⟨T, hT⟩, List.mem_attach _ _, decide_eq_true rfl⟩
      have hNotNone : mTris.attach.find? pred ≠ none := by
        intro hNone
        rw [List.find?_eq_none] at hNone
        rcases hFindMem with ⟨x, hx, hpx⟩
        exact hNone x hx hpx
      cases hFind : mTris.attach.find? pred with
      | none => exact absurd hFind hNotNone
      | some x =>
          rcases x with ⟨T', hT'⟩
          have hx_pred : pred ⟨T', hT'⟩ = true := @List.find?_some _ pred ⟨T', hT'⟩ mTris.attach hFind
          have hx_eq : cut2eqTriOfMem mTris T' hT' = τ := of_decide_eq_true hx_pred
          obtain ⟨i, hi, hget_i⟩ := List.getElem_of_mem hT'
          obtain ⟨j, hj, hget_j⟩ := List.getElem_of_mem hT
          have hij_fin : (⟨i, hi⟩ : Fin mTris.length) = ⟨j, hj⟩ := by
            apply hTriIdxInj
            have h1 : cut2eqTriOfMem mTris (mTris[i]'hi) (List.getElem_mem hi) =
                cut2eqTriOfMem mTris T' hT' := by
              cases hget_i
              rfl
            have h2 : cut2eqTriOfMem mTris (mTris[j]'hj) (List.getElem_mem hj) = τ := by
              dsimp only [τ]
              cases hget_j
              rfl
            rw [h1, hx_eq, h2]
          have hTx : T' = T := by
            have hij_val : i = j := congrArg Fin.val hij_fin
            subst hij_val
            rw [← hget_i, ← hget_j]
          have hFind' :
              mTris.attach.find? (fun x => decide (cut2eqTriOfMem mTris x.1 x.2 = τ)) =
                some ⟨T', hT'⟩ := hFind
          have hsh1 : sh₁ τ = (cut2eqWrapStrip T.2.1).2 - (cut2eqWrapStrip T.1).2 := by
            dsimp only [sh₁, cut2eqSh1]
            rw [hFind']
            dsimp only
            rw [hTx]
          have hsh2 : sh₂ τ = (cut2eqWrapStrip T.2.2).2 - (cut2eqWrapStrip T.1).2 := by
            dsimp only [sh₂, cut2eqSh2]
            rw [hFind']
            dsimp only
            rw [hTx]
          have hPF := hTriPFund T hT
          dsimp only at hPF
          dsimp only [cut2eLiftTri2D, cut2eqShiftTri]
          rw [hPF.1, hPF.2.1, hPF.2.2, hsh1, hsh2]
          refine Prod.ext (Prod.ext rfl ?_) (Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_))
          · dsimp only [cut2eAddZ1, cut2eqWrapStrip]; push_cast; ring
          · dsimp only [cut2eAddZ1, cut2eqWrapStrip]; push_cast; ring
          · dsimp only [cut2eAddZ1, cut2eqWrapStrip]; push_cast; ring
    have hLiftBounds0 : ∀ τ ∈ tris₂,
        let T := cut2eLiftTri2D pFund sh₁ sh₂ τ 0
        |(T.2.1 - T.1).1| < 1 / 8 ∧ |(T.2.1 - T.1).2| < 1 / 3 ∧
        |(T.2.2 - T.1).1| < 1 / 8 ∧ |(T.2.2 - T.1).2| < 1 / 3 ∧
        |(T.2.2 - T.2.1).1| < 1 / 8 ∧ |(T.2.2 - T.2.1).2| < 1 / 3 ∧
        0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) := by
      intro τ hτ
      dsimp only [tris₂, cut2eqTris2] at hτ
      rw [List.mem_map] at hτ
      rcases hτ with ⟨⟨T₀, hT₀⟩, _, rfl⟩
      have hTP := hTriProps T₀ hT₀
      have hLF := hLiftFormula T₀ hT₀ 0
      dsimp only at hLF ⊢
      rw [hLF]
      have hd12 : cut2eqShiftTri T₀ (0 - (cut2eqWrapStrip T₀.1).2) |>.2.1 -
          (cut2eqShiftTri T₀ (0 - (cut2eqWrapStrip T₀.1).2)).1 = T₀.2.1 - T₀.1 := by
        ext
        · simp [cut2eqShiftTri, cut2eAddZ1]
        · dsimp [cut2eqShiftTri, cut2eAddZ1]; ring
      have hd13 : cut2eqShiftTri T₀ (0 - (cut2eqWrapStrip T₀.1).2) |>.2.2 -
          (cut2eqShiftTri T₀ (0 - (cut2eqWrapStrip T₀.1).2)).1 = T₀.2.2 - T₀.1 := by
        ext
        · simp [cut2eqShiftTri, cut2eAddZ1]
        · dsimp [cut2eqShiftTri, cut2eAddZ1]; ring
      have hd23 : cut2eqShiftTri T₀ (0 - (cut2eqWrapStrip T₀.1).2) |>.2.2 -
          (cut2eqShiftTri T₀ (0 - (cut2eqWrapStrip T₀.1).2)).2.1 = T₀.2.2 - T₀.2.1 := by
        ext
        · simp [cut2eqShiftTri, cut2eAddZ1]
        · dsimp [cut2eqShiftTri, cut2eAddZ1]; ring
      rw [hd12, hd13, hd23]
      exact ⟨by linarith [hTP.2.2.2.1], by linarith [hTP.2.2.2.2.1],
        by linarith [hTP.2.2.2.2.2.1], by linarith [hTP.2.2.2.2.2.2.1],
        by linarith [hTP.2.2.2.2.2.2.2.1], by linarith [hTP.2.2.2.2.2.2.2.2.1],
        hTP.2.2.2.2.2.2.2.2.2⟩
    have hStripCover : ∀ q : ℝ × ℝ, -(1 / 8 : ℝ) ≤ q.1 ∧ q.1 ≤ 1 / 8 →
        ∃ τ ∈ tris₂, ∃ k : ℤ, q ∈ triHull2D (cut2eLiftTri2D pFund sh₁ sh₂ τ k) := by
      intro q hq
      let n : ℤ := Int.floor (cut2eaSeamLine zm0 zp0_sh q.1 - q.2) + 1
      let q' : ℝ × ℝ := cut2eqLiftHalf zm0 zp0_sh q
      have hq'_half : q' ∈ S_half := hLiftMem q hq
      have hq'_fund : q' ∈ cut2eaFundSet (z_m_sd 0) (zp_sh 0) :=
        ⟨hq'_half.1, hq'_half.2.1, le_of_lt hq'_half.2.2.1, hq'_half.2.2.2⟩
      rw [hCoverFund] at hq'_fund
      rcases hq'_fund with ⟨T, hT, hq'_hull⟩
      let τ : CombTri N₂ := cut2eqTriOfMem mTris T hT
      have hτ_mem : τ ∈ tris₂ := by
        dsimp only [tris₂, cut2eqTris2]
        exact List.mem_map.mpr ⟨⟨T, hT⟩, List.mem_attach _ _, rfl⟩
      let m₀ : ℤ := (cut2eqWrapStrip T.1).2
      refine ⟨τ, hτ_mem, m₀ - n, ?_⟩
      have hLF := hLiftFormula T hT (m₀ - n)
      dsimp only at hLF
      rw [hLF, show m₀ - n - m₀ = -n by omega]
      let τ_aff : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
        AffineMap.id ℝ (ℝ × ℝ) + AffineMap.const ℝ (ℝ × ℝ) (0, ((-n : ℤ) : ℝ))
      have hAffEval : ∀ p : ℝ × ℝ, τ_aff p = cut2eAddZ1 p (-n) := by
        intro p
        ext <;> simp [τ_aff, cut2eAddZ1]
      have hq_eq : τ_aff q' = q := by
        rw [hAffEval q']
        dsimp only [q', cut2eqLiftHalf, cut2eAddZ1, n]
        ext
        · rfl
        · dsimp only; push_cast; ring
      have hImg : τ_aff '' triHull2D T = triHull2D (cut2eqShiftTri T (-n)) := by
        unfold triHull2D
        rw [AffineMap.image_convexHull]
        congr 1
        ext x
        simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, hAffEval,
          cut2eqShiftTri]
        constructor
        · rintro ⟨y, rfl | rfl | rfl, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl)
          · exact ⟨T.1, Or.inl rfl, rfl⟩
          · exact ⟨T.2.1, Or.inr (Or.inl rfl), rfl⟩
          · exact ⟨T.2.2, Or.inr (Or.inr rfl), rfl⟩
      rw [← hImg, ← hq_eq]
      exact Set.mem_image_of_mem τ_aff hq'_hull
    exact ⟨hWrapLaws, hLiftMem, hLiftFix, hLiftPsi, hN2_pos, hTris2_ne, hCornersNe,
      hNodupF2, hInj_pFund, hFundBounds, hLatticeInj, hVertOrigin, hTriPFund,
      hTriIdxInj, hLiftFormula, hLiftBounds0, hStripCover⟩
  have hQ8 : IsCut2EQQ8BdryAndPeriodicSpec z_m_sd zp_sh mTris :=
    cut2eq_q8_bdry_cycles_and_periodic_hulls N₁ tris_ann cyc_m cyc_p z_m z_p
      M L_m L_p z_m_sd zp_sh mTris Ψ hMesh hBase
  have hOri₂ : IsCut2EOriAnnulus2 (cut2eqNumVerts mTris) (cut2eqTris2 mTris)
      (cut2eqCyc2m z_m_sd mTris) (cut2eqCyc2p zp_sh mTris) :=
    cut2eq_ori_annulus2_and_banchoff_euler N₁ tris_ann cyc_m cyc_p z_m z_p
      M L_m L_p z_m_sd zp_sh mTris Ψ hMesh hBase hQ8
  have hRef : IsCut2EAnnulusRefinement tris_ann cyc_m cyc_p z_m z_p
      (cut2eqNumVerts mTris) (cut2eqTris2 mTris)
      (cut2eqCyc2m z_m_sd mTris) (cut2eqCyc2p zp_sh mTris)
      (cut2eqIotaSurf (z_m_sd 0) (zp_sh 0) mTris Ψ)
      (cut2eqPFund mTris) :=
    cut2eq_annulus_refinement_and_edge_chains N₁ tris_ann cyc_m cyc_p z_m z_p
      M L_m L_p z_m_sd zp_sh mTris Ψ hAnn hMesh hBase hQ8 hOri₂
  have ⟨_, _, _, _, _, _, _, _, hInj_pFund, hFund_mem, _, _, _, _, _, hGeom₀, hCov⟩ := hBase
  have ⟨_, _, _, _, _, _, _, hG4, hG5, _, hConf⟩ := hQ8
  exact ⟨cut2eqNumVerts mTris, cut2eqTris2 mTris,
    cut2eqCyc2m z_m_sd mTris, cut2eqCyc2p zp_sh mTris,
    cut2eqIotaSurf (z_m_sd 0) (zp_sh 0) mTris Ψ,
    cut2eqPFund mTris, cut2eqSh1 mTris, cut2eqSh2 mTris,
    hRef, ⟨hOri₂, hInj_pFund, hFund_mem, hG4, hG5, hGeom₀, hConf, hCov⟩⟩


theorem cut2e_annulus_periodic_strip_triangulation : CombDisk2SquareParamProp →
    ∀ (N₁ : ℕ) (tris_ann : List (CombTri N₁)) (cyc_m cyc_p : List (Fin N₁))
      (z_m : Fin (cyc_m.length + 1) → ℝ) (z_p : Fin (cyc_p.length + 1) → ℝ),
      IsCut2EOriAnnulus2 N₁ tris_ann cyc_m cyc_p →
      z_m (Fin.last cyc_m.length) = z_m 0 + 1 →
      z_p (Fin.last cyc_p.length) = z_p 0 + 1 →
      (∀ i : Fin cyc_m.length, z_m i.castSucc < z_m i.succ) →
      (∀ i : Fin cyc_p.length, z_p i.castSucc < z_p i.succ) →
      ∃ (N₂ : ℕ) (tris₂ : List (CombTri N₂)) (cyc₂_m cyc₂_p : List (Fin N₂))
        (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ))
        (pFund : Fin N₂ → ℝ × ℝ) (sh₁ sh₂ : CombTri N₂ → ℤ),
        IsCut2EAnnulusRefinement tris_ann cyc_m cyc_p z_m z_p
          N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund ∧
        IsCut2EPeriodicStripGeom tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ :=
by
  intro _hDiskParam N₁ tris_ann cyc_m cyc_p z_m z_p hAnn hzm_per hzp_per hzm_mono hzp_mono
  have hWind : WindingEngineSpec := w_ray_engine_and_triangle
  have hBase3 := (square_boundary_poly_and_perim_reparam hWind).1
  have hShell : ∀ k : ℕ, ∀ (N : ℕ) (tris : List (Finset (Fin N))) (cyc : List (Fin N))
      (Q : List (ℝ × ℝ)),
      tris.length = k →
      IsCombDisk2 N tris →
      IsBdryCycleWalk2 N tris cyc →
      IsWeakConvexCCW Q →
      Q.length = cyc.length →
      ∃ (pTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (Φ : ℝ × ℝ → (Fin N → ℝ)),
        ConvexDiskParamData N tris cyc Q pTris Φ := by
    intro k
    refine Nat.strongRecOn k ?_
    intro k ih N tris cyc Q hk hDisk hWalk hWeak hQLen
    have hTrisNe : tris ≠ [] := hDisk.1
    have hk_pos : 0 < k := by
      rw [← hk]
      exact List.length_pos_of_ne_nil hTrisNe
    obtain ⟨hDich1, hDich2⟩ := comb_disk2_shelling_dichotomy_and_peel N tris cyc hDisk hWalk
    by_cases hk1 : k = 1
    · have hTrisLen1 : tris.length = 1 := hk.trans hk1
      obtain ⟨h3, hTrisEq⟩ := hDich1 hTrisLen1
      exact hBase3 N tris cyc Q h3 hTrisEq hDisk hWalk hWeak (hQLen.trans h3)
    · have hk2 : 2 ≤ tris.length := by omega
      rcases hDich2 hk2 with ⟨i, f₀, w, hPeel⟩ | ⟨i₁, i₂, f₁, f₂, hne, hEar₁, hEar₂⟩
      · have hM_pos : 0 < cyc.length := Nat.zero_lt_of_lt i.isLt
        have hiQ : i.val < Q.length := by omega
        have hjQ : (i.val + 1) % cyc.length < Q.length := by
          rw [hQLen]
          exact Nat.mod_lt _ hM_pos
        obtain ⟨hWeak', hStep⟩ :=
          convex_poly_interior_apex_perturb_step hWind N tris cyc Q i f₀ w
            hDisk hWalk hWeak hQLen hPeel hiQ hjQ
        rcases hPeel with ⟨_, _, _, hEraseLen, hDisk', hWalk', _, _, _⟩
        have hLt : (tris.erase f₀).length < k := by omega
        let m_i : ℝ × ℝ :=
          ((1 / 2 : ℝ) • (Q[i.val]'hiQ) + (1 / 2 : ℝ) • (Q[(i.val + 1) % cyc.length]'hjQ))
        let Q' : List (ℝ × ℝ) := Q.take (i.val + 1) ++ [m_i] ++ Q.drop (i.val + 1)
        let cyc' : List (Fin N) := cyc.take (i.val + 1) ++ [w] ++ cyc.drop (i.val + 1)
        have hQLen' : Q'.length = cyc'.length := by
          simp only [Q', cyc', List.length_append, List.length_take, List.length_drop,
            List.length_singleton, hQLen]
        obtain ⟨pTris', Φ', hData'⟩ :=
          ih (tris.erase f₀).length hLt N (tris.erase f₀) cyc' Q' rfl hDisk' hWalk' hWeak' hQLen'
        exact hStep pTris' Φ' hData'
      · obtain ⟨i, f₀, hChoice, hWeak_sub, hStep⟩ :=
          convex_poly_ear_chop_and_median_step hWind N tris cyc Q i₁ i₂ f₁ f₂
            hDisk hWalk hWeak hQLen hne hEar₁ hEar₂
        have hEar : IsEarPeel N tris cyc i f₀ := by
          rcases hChoice with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hEar₁
          · exact hEar₂
        rcases hEar with ⟨_, _, _, _, _, hEraseLen, hDisk', hWalk', _, _, _⟩
        have hLt : (tris.erase f₀).length < k := by omega
        let Q_sub : List (ℝ × ℝ) := Q.take i.val ++ Q.drop (i.val + 1)
        let cyc_sub : List (Fin N) := cyc.take i.val ++ cyc.drop (i.val + 1)
        have hQLen_sub : Q_sub.length = cyc_sub.length := by
          simp only [Q_sub, cyc_sub, List.length_append, List.length_take, List.length_drop, hQLen]
        obtain ⟨pTris', Φ', hData'⟩ :=
          ih (tris.erase f₀).length hLt N (tris.erase f₀) cyc_sub Q_sub rfl
            hDisk' hWalk' hWeak_sub hQLen_sub
        exact hStep pTris' Φ' hData'
  obtain ⟨N_sd, tris_sd, cyc_m_sd, cyc_p_sd, z_m_sd, z_p_sd, ι_sd, γ_seam, hPrep⟩ :=
    cut2ea_bary_subdiv_and_shortest_seam N₁ tris_ann cyc_m cyc_p z_m z_p
      hAnn hzm_per hzp_per hzm_mono hzp_mono
  have ⟨_, _, _, _, _, hzm_sd_per, hzp_sd_per, hzm_sd_mono, hzp_sd_mono, _⟩ := hPrep
  obtain ⟨N_D, tris_D, cyc_D, π_gl, hDiskPer⟩ :=
    cut2ea_slit_annulus_along_seam_to_disk N₁ tris_ann cyc_m cyc_p z_m z_p
      N_sd tris_sd cyc_m_sd cyc_p_sd z_m_sd z_p_sd ι_sd γ_seam hPrep
  let M : ℕ := γ_seam.length - 1
  let L_m : ℕ := cyc_m_sd.length
  let L_p : ℕ := cyc_p_sd.length
  have ⟨hM4, hLm3, hLp3, hCycLen, hDiskD, hWalkD, _⟩ := hDiskPer
  let k_shift : ℤ := Int.floor (z_m_sd 0 - z_p_sd 0 + 1 / 2)
  let zp_sh : Fin (L_p + 1) → ℝ := fun j => z_p_sd j + (k_shift : ℝ)
  have hzp_sh_def : ∀ j : Fin (L_p + 1), zp_sh j = z_p_sd j + (k_shift : ℝ) :=
    fun _ => rfl
  have hzp_sh_per : zp_sh (Fin.last L_p) = zp_sh 0 + 1 := by
    dsimp only [zp_sh, L_p]
    rw [hzp_sd_per]
    ring
  have hzp_sh_mono : ∀ j : Fin L_p, zp_sh j.castSucc < zp_sh j.succ := fun j => by
    dsimp only [zp_sh]
    linarith [hzp_sd_mono j]
  have hOffset : |zp_sh 0 - z_m_sd 0| ≤ 1 / 2 := by
    have h1 : (k_shift : ℝ) ≤ z_m_sd 0 - z_p_sd 0 + 1 / 2 := Int.floor_le _
    have h2 : z_m_sd 0 - z_p_sd 0 + 1 / 2 < (k_shift : ℝ) + 1 := Int.lt_floor_add_one _
    rw [abs_le]
    dsimp only [zp_sh]
    constructor <;> linarith
  obtain ⟨hWeakPara, hParaLen⟩ :=
    cut2ea_sheared_para_mid3_mesh.1 hWind M L_m L_p z_m_sd zp_sh
      hM4 hLm3 hLp3 hzm_sd_per hzp_sh_per hzm_sd_mono hzp_sh_mono hOffset
  obtain ⟨pTris₀, Φ, hConvData⟩ :=
    hShell tris_D.length N_D tris_D cyc_D (cut2eaParaPoly M L_m L_p z_m_sd zp_sh) rfl
      hDiskD hWalkD hWeakPara (hParaLen.trans hCycLen.symm)
  obtain ⟨mTris, Ψ, hParaMesh⟩ :=
    cut2ea_sheared_para_mid3_mesh.2 N₁ tris_ann cyc_m cyc_p z_m z_p
      M L_m L_p z_m_sd z_p_sd zp_sh k_shift N_D tris_D cyc_D π_gl pTris₀ Φ
      hAnn hzm_sd_per hzp_sd_per hzm_sd_mono hzp_sd_mono hzp_sh_def hOffset hDiskPer hConvData
  exact cut2ea_quotient_strip_mesh_to_annulus N₁ tris_ann cyc_m cyc_p z_m z_p
    M L_m L_p z_m_sd zp_sh mTris Ψ hAnn hParaMesh


theorem cut2epa_patch_partition_and_carrier : ∀ {N₁ : ℕ} (tris_ann : List (CombTri N₁))
      (cyc_m cyc_p : List (Fin N₁))
      (z_m : Fin (cyc_m.length + 1) → ℝ)
      (z_p : Fin (cyc_p.length + 1) → ℝ)
      (N₂ : ℕ) (tris₂ : List (CombTri N₂))
      (cyc₂_m cyc₂_p : List (Fin N₂))
      (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ))
      (pFund : Fin N₂ → ℝ × ℝ),
      IsCut2EOriAnnulus2 N₁ tris_ann cyc_m cyc_p →
      IsCut2EAnnulusRefinement tris_ann cyc_m cyc_p z_m z_p
        N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund →
      (∀ τ ∈ tris₂, ∃! σ ∈ tris_ann, τ ∈ cut2epPatchTris σ tris₂ ι_surf) ∧
      (∀ σ ∈ tris_ann,
        let P_σ := cut2epPatchTris σ tris₂ ι_surf
        let P_std := P_σ.map dTriFinset
        P_σ ≠ [] ∧
        ι_surf '' (surf2Carrier N₂ P_std) = zhSimplexCarrier N₁ (dTriFinset σ) ∧
        IsSimpleGraphConn (surf2Verts N₂ P_std) P_std ∧
        (∀ v : Fin N₂,
          v ∈ surf2Verts N₂ P_std ↔ ι_surf (Pi.single v 1) ∈ zhSimplexCarrier N₁ (dTriFinset σ)) ∧
        (∀ v ∈ surf2Verts N₂ P_std,
          (∀ x ∈ dTriFinset σ, 0 < ι_surf (Pi.single v 1) x) →
          ∀ τ ∈ tris₂, v ∈ dTriFinset τ → τ ∈ P_σ) ∧
        (∀ τ ∈ P_σ,
          let p0 := ι_surf (Pi.single τ.1 1)
          let p1 := ι_surf (Pi.single τ.2.1 1)
          let p2 := ι_surf (Pi.single τ.2.2 1)
          0 < det2D (p1 σ.2.1 - p0 σ.2.1, p1 σ.2.2 - p0 σ.2.2)
                    (p2 σ.2.1 - p0 σ.2.1, p2 σ.2.2 - p0 σ.2.2))) :=
by
  intro N₁ tris_ann cyc_m cyc_p z_m z_p N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund hAnn₁ hRef

  have hMemPatch : ∀ (σ : CombTri N₁) (τ : CombTri N₂),
      τ ∈ cut2epPatchTris σ tris₂ ι_surf ↔
        τ ∈ tris₂ ∧
        ∀ u ∈ dTriFinset τ, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier N₁ (dTriFinset σ) := by
    intro σ τ
    unfold cut2epPatchTris
    rw [List.mem_filter, @decide_eq_true_eq]
    refine and_congr_right' (forall₂_congr fun u _ => ?_)
    have hSingleEq :
        @Pi.single (Fin N₂) (fun _ => ℝ) _ (fun a b => Classical.propDecidable (a = b)) u 1 =
          Pi.single u 1 := by
      ext i
      by_cases hiu : i = u <;> simp [Pi.single, Function.update, hiu]
    rw [hSingleEq]

  have hSubPatch : ∀ σ : CombTri N₁, (cut2epPatchTris σ tris₂ ι_surf).Sublist tris₂ := by
    intro σ
    unfold cut2epPatchTris
    exact List.filter_sublist

  have hF1_nodup : (tris_ann.map dTriFinset).Nodup := hAnn₁.2.2.1
  have hTri1_dist : ∀ σ ∈ tris_ann, σ.1 ≠ σ.2.1 ∧ σ.2.1 ≠ σ.2.2 ∧ σ.2.2 ≠ σ.1 := hAnn₁.2.2.2.1

  have hCard3_ann : ∀ σ ∈ tris_ann, (dTriFinset σ).card = 3 := by
    intro σ hσ
    obtain ⟨h12, h23, h31⟩ := hTri1_dist σ hσ
    exact Finset.card_eq_three.mpr ⟨σ.1, σ.2.1, σ.2.2, h12, h31.symm, h23, rfl⟩

  have hSum_ann : ∀ σ ∈ tris_ann, ∀ w ∈ zhSimplexCarrier N₁ (dTriFinset σ),
      w σ.1 + w σ.2.1 + w σ.2.2 = 1 := by
    intro σ hσ w hw
    obtain ⟨h12, h23, h31⟩ := hTri1_dist σ hσ
    have hsub : ∑ i ∈ dTriFinset σ, w i = ∑ i : Fin N₁, w i :=
      Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hw.2.2 i hi)
    have hpair : (∑ i ∈ ({σ.2.1, σ.2.2} : Finset (Fin N₁)), w i) = w σ.2.1 + w σ.2.2 :=
      Finset.sum_pair h23
    have hnot1 : σ.1 ∉ ({σ.2.1, σ.2.2} : Finset (Fin N₁)) := by
      simp [h12, h31.symm]
    have hins : (∑ i ∈ dTriFinset σ, w i) = w σ.1 + (w σ.2.1 + w σ.2.2) := by
      dsimp only [dTriFinset]
      rw [Finset.sum_insert hnot1, hpair]
    linarith [hw.2.1, hsub, hins]

  have hCoarseEq : ∀ σ₁ ∈ tris_ann, ∀ σ₂ ∈ tris_ann,
      dTriFinset σ₁ ⊆ dTriFinset σ₂ → σ₁ = σ₂ := by
    intro σ₁ hσ₁ σ₂ hσ₂ hsub
    have hcard_le : (dTriFinset σ₂).card ≤ (dTriFinset σ₁).card := by
      rw [hCard3_ann σ₁ hσ₁, hCard3_ann σ₂ hσ₂]
    have hEqFin : dTriFinset σ₁ = dTriFinset σ₂ :=
      (Finset.subset_iff_eq_of_card_le hcard_le).mp hsub
    exact List.inj_on_of_nodup_map hF1_nodup hσ₁ hσ₂ hEqFin

  have hVertsUniv : surf2Verts N₂ (tris₂.map dTriFinset) = Finset.univ :=
    hRef.1.2.2.2.2.1
  have hInj_glob : Set.InjOn ι_surf (surf2Carrier N₂ (tris₂.map dTriFinset)) :=
    hRef.2.1
  have hCarr_glob :
      ι_surf '' (surf2Carrier N₂ (tris₂.map dTriFinset)) =
        surf2Carrier N₁ (tris_ann.map dTriFinset) :=
    hRef.2.2.1
  have hRefTri := hRef.2.2.2.2.1

  have hUniq : ∀ τ ∈ tris₂, ∃! σ ∈ tris_ann, τ ∈ cut2epPatchTris σ tris₂ ι_surf := by
    intro τ hτ
    obtain ⟨σ₀, hσ₀_mem, hσ₀_verts, hσ₀_det⟩ := hRefTri τ hτ
    let p0 := ι_surf (Pi.single τ.1 1)
    let p1 := ι_surf (Pi.single τ.2.1 1)
    let p2 := ι_surf (Pi.single τ.2.2 1)
    have hp0 : p0 ∈ zhSimplexCarrier N₁ (dTriFinset σ₀) :=
      hσ₀_verts τ.1 (by simp [dTriFinset])
    have hp1 : p1 ∈ zhSimplexCarrier N₁ (dTriFinset σ₀) :=
      hσ₀_verts τ.2.1 (by simp [dTriFinset])
    have hp2 : p2 ∈ zhSimplexCarrier N₁ (dTriFinset σ₀) :=
      hσ₀_verts τ.2.2 (by simp [dTriFinset])
    have hPosSum : ∀ x ∈ dTriFinset σ₀, 0 < p0 x + p1 x + p2 x := by
      intro x hx
      by_contra hnot
      have h0_ge : 0 ≤ p0 x := hp0.1 x
      have h1_ge : 0 ≤ p1 x := hp1.1 x
      have h2_ge : 0 ≤ p2 x := hp2.1 x
      have hp0_z : p0 x = 0 := by linarith
      have hp1_z : p1 x = 0 := by linarith
      have hp2_z : p2 x = 0 := by linarith
      have hdet_pos : 0 < det2D (p1 σ₀.2.1 - p0 σ₀.2.1, p1 σ₀.2.2 - p0 σ₀.2.2)
                                (p2 σ₀.2.1 - p0 σ₀.2.1, p2 σ₀.2.2 - p0 σ₀.2.2) := hσ₀_det
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · have hs0 := hSum_ann σ₀ hσ₀_mem p0 hp0
        have hs1 := hSum_ann σ₀ hσ₀_mem p1 hp1
        have hs2 := hSum_ann σ₀ hσ₀_mem p2 hp2
        have eq0 : p0 σ₀.2.2 = 1 - p0 σ₀.2.1 := by linarith
        have eq1 : p1 σ₀.2.2 = 1 - p1 σ₀.2.1 := by linarith
        have eq2 : p2 σ₀.2.2 = 1 - p2 σ₀.2.1 := by linarith
        have hdet_zero : det2D (p1 σ₀.2.1 - p0 σ₀.2.1, p1 σ₀.2.2 - p0 σ₀.2.2)
                               (p2 σ₀.2.1 - p0 σ₀.2.1, p2 σ₀.2.2 - p0 σ₀.2.2) = 0 := by
          unfold det2D
          dsimp only
          rw [eq0, eq1, eq2]
          ring
        linarith
      · have hdet_zero : det2D (p1 σ₀.2.1 - p0 σ₀.2.1, p1 σ₀.2.2 - p0 σ₀.2.2)
                               (p2 σ₀.2.1 - p0 σ₀.2.1, p2 σ₀.2.2 - p0 σ₀.2.2) = 0 := by
          unfold det2D
          dsimp only
          rw [hp0_z, hp1_z, hp2_z]
          ring
        linarith
      · have hdet_zero : det2D (p1 σ₀.2.1 - p0 σ₀.2.1, p1 σ₀.2.2 - p0 σ₀.2.2)
                               (p2 σ₀.2.1 - p0 σ₀.2.1, p2 σ₀.2.2 - p0 σ₀.2.2) = 0 := by
          unfold det2D
          dsimp only
          rw [hp0_z, hp1_z, hp2_z]
          ring
        linarith
    refine ⟨σ₀, ⟨hσ₀_mem, (hMemPatch σ₀ τ).mpr ⟨hτ, hσ₀_verts⟩⟩, ?_⟩
    rintro σ' ⟨hσ'_mem, hτ_P'⟩
    have hσ'_verts := ((hMemPatch σ' τ).mp hτ_P').2
    have hsub : dTriFinset σ₀ ⊆ dTriFinset σ' := by
      intro x hx
      by_contra hx_not
      have q0 : p0 x = 0 := (hσ'_verts τ.1 (by simp [dTriFinset])).2.2 x hx_not
      have q1 : p1 x = 0 := (hσ'_verts τ.2.1 (by simp [dTriFinset])).2.2 x hx_not
      have q2 : p2 x = 0 := (hσ'_verts τ.2.2 (by simp [dTriFinset])).2.2 x hx_not
      have hpos := hPosSum x hx
      linarith
    exact (hCoarseEq σ₀ hσ₀_mem σ' hσ'_mem hsub).symm

  have hSingleSimp : ∀ {n : ℕ} (s : Finset (Fin n)) {u : Fin n},
      u ∈ s → Pi.single u (1 : ℝ) ∈ zhSimplexCarrier n s := by
    intro n s u hu
    refine ⟨?_, ?_, ?_⟩
    · intro i
      by_cases h : i = u <;> simp [h]
    · rw [Finset.sum_eq_single u]
      · simp
      · intro b _ hbu
        exact Pi.single_eq_of_ne hbu 1
      · intro habs
        exact False.elim (habs (Finset.mem_univ u))
    · intro i hi
      have hne : i ≠ u := fun h => hi (h ▸ hu)
      exact Pi.single_eq_of_ne hne 1

  have hConvSimp : ∀ {n : ℕ} (s : Finset (Fin n)),
      Convex ℝ (zhSimplexCarrier n s) := by
    intro n s x hx y hy a b ha hb hab
    refine ⟨?_, ?_, ?_⟩
    · intro i
      dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hx.2.1, hy.2.1, mul_one]
      exact hab
    · intro i hi
      dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hx.2.2 i hi, hy.2.2 i hi, mul_zero, mul_zero, add_zero]

  have hLinSimp : ∀ (f : Finset (Fin N₂)) (g : Finset (Fin N₁)) (z : Fin N₂ → ℝ),
      z ∈ simplexCarrier N₂ f →
      (∀ u ∈ f, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier N₁ g) →
      ι_surf z ∈ zhSimplexCarrier N₁ g := by
    intro f g z hz hverts
    have hz_eq : z = ∑ u ∈ f, z u • Pi.single u (1 : ℝ) := by
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hi : i ∈ f
      · rw [Finset.sum_eq_single i]
        · simp
        · intro u _ hui
          rw [Pi.single_eq_of_ne (Ne.symm hui), mul_zero]
        · intro habs
          exact False.elim (habs hi)
      · rw [hz.2.2 i hi]
        symm
        refine Finset.sum_eq_zero fun u hu => ?_
        have hne : i ≠ u := fun h => hi (h ▸ hu)
        rw [Pi.single_eq_of_ne hne, mul_zero]
    have hιz : ι_surf z = ∑ u ∈ f, z u • ι_surf (Pi.single u 1) := by
      conv_lhs => rw [hz_eq]
      rw [map_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_smul]
    rw [hιz]
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_nonneg fun u hu => mul_nonneg (hz.1 u) ((hverts u hu).1 i)
    · have h1 : (∑ i : Fin N₁, (∑ u ∈ f, z u • ι_surf (Pi.single u 1)) i) =
          ∑ i : Fin N₁, ∑ u ∈ f, z u * ι_surf (Pi.single u 1) i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [h1, Finset.sum_comm]
      have h2 : (∑ u ∈ f, ∑ i : Fin N₁, z u * ι_surf (Pi.single u 1) i) = ∑ u ∈ f, z u := by
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [← Finset.mul_sum, (hverts u hu).2.1, mul_one]
      rw [h2]
      have hsub : ∑ u ∈ f, z u = ∑ u : Fin N₂, z u :=
        Finset.sum_subset (Finset.subset_univ f) (fun u _ hu => hz.2.2 u hu)
      rw [hsub, hz.2.1]
    · intro i hi
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun u hu => ?_
      rw [(hverts u hu).2.2 i hi, mul_zero]

  have hCompCarrier : ∀ (m : ℕ) (L : List (Finset (Fin m))),
      IsCompact (surf2Carrier m L) := by
    intro m L
    have hCompSimp : ∀ s : Finset (Fin m), IsCompact (simplexCarrier m s) := by
      intro s
      have hBox : IsCompact (Set.univ.pi fun _ : Fin m => Set.Icc (0 : ℝ) 1) :=
        isCompact_univ_pi (fun _ => isCompact_Icc)
      have hClosed_s : IsClosed (simplexCarrier m s) := by
        have hEq_s : simplexCarrier m s =
            (⋂ i : Fin m, {w : Fin m → ℝ | 0 ≤ w i}) ∩
            {w : Fin m → ℝ | (∑ i : Fin m, w i) = 1} ∩
            (⋂ i : Fin m, {w : Fin m → ℝ | i ∉ s → w i = 0}) := by
          ext w
          simp only [simplexCarrier, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
          tauto
        rw [hEq_s]
        refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
          (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)).inter
          (isClosed_iInter fun i => ?_)
        by_cases hi : i ∈ s
        · have hEq_i : {w : Fin m → ℝ | i ∉ s → w i = 0} = Set.univ := by
            ext w
            simp [hi]
          rw [hEq_i]
          exact isClosed_univ
        · have hEq_i : {w : Fin m → ℝ | i ∉ s → w i = 0} = {w : Fin m → ℝ | w i = 0} := by
            ext w
            simp [hi]
          rw [hEq_i]
          exact isClosed_eq (continuous_apply i) continuous_const
      refine hBox.of_isClosed_subset hClosed_s ?_
      intro w hw i _
      refine ⟨hw.1 i, ?_⟩
      calc w i ≤ ∑ j : Fin m, w j :=
          Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
        _ = 1 := hw.2.1
    have hEq_carr : surf2Carrier m L =
        ⋃ f ∈ L.toFinset, simplexCarrier m f := by
      ext w
      simp [surf2Carrier]
    rw [hEq_carr]
    exact L.toFinset.isCompact_biUnion (fun f _ => hCompSimp f)

  have hVertInF2 : ∀ v : Fin N₂,
      Pi.single v (1 : ℝ) ∈ surf2Carrier N₂ (tris₂.map dTriFinset) := by
    intro v
    have hv_mem : v ∈ surf2Verts N₂ (tris₂.map dTriFinset) := by
      rw [hVertsUniv]
      exact Finset.mem_univ v
    rcases (Finset.mem_filter.mp hv_mem).2 with ⟨f, hf_mem, hv_f⟩
    exact ⟨f, hf_mem, hSingleSimp f hv_f⟩

  have hCont_ι : Continuous ι_surf :=
    LinearMap.continuous_of_finiteDimensional ι_surf

  refine ⟨hUniq, ?_⟩
  intro σ hσ
  let P_σ : List (CombTri N₂) := cut2epPatchTris σ tris₂ ι_surf
  let P_std : List (Finset (Fin N₂)) := P_σ.map dTriFinset
  obtain ⟨hσ12, hσ23, hσ31⟩ := hTri1_dist σ hσ

  have hCarr_fwd :
      ι_surf '' (surf2Carrier N₂ P_std) ⊆ zhSimplexCarrier N₁ (dTriFinset σ) := by
    rintro y ⟨z, ⟨f, hf_P, hz_f⟩, rfl⟩
    rcases List.mem_map.mp hf_P with ⟨τ, hτ_P, rfl⟩
    exact hLinSimp (dTriFinset τ) (dTriFinset σ) z hz_f ((hMemPatch σ τ).mp hτ_P).2

  have hIntPull : ∀ q ∈ zhSimplexCarrier N₁ (dTriFinset σ),
      (∀ x ∈ dTriFinset σ, 0 < q x) →
      ∃ τ ∈ P_σ, ∃ z ∈ simplexCarrier N₂ (dTriFinset τ), ι_surf z = q := by
    intro q hq hq_pos
    have hq_glob : q ∈ surf2Carrier N₁ (tris_ann.map dTriFinset) :=
      ⟨dTriFinset σ, List.mem_map_of_mem hσ, hq⟩
    rw [← hCarr_glob] at hq_glob
    rcases hq_glob with ⟨z, ⟨f, hf_mem, hz_f⟩, hιz⟩
    rcases List.mem_map.mp hf_mem with ⟨τ, hτ_mem, rfl⟩
    obtain ⟨σ', ⟨hσ'_mem, hτ_P'⟩, _⟩ := hUniq τ hτ_mem
    have hq_σ' : q ∈ zhSimplexCarrier N₁ (dTriFinset σ') := by
      rw [← hιz]
      exact hLinSimp (dTriFinset τ) (dTriFinset σ') z hz_f ((hMemPatch σ' τ).mp hτ_P').2
    have hsub : dTriFinset σ ⊆ dTriFinset σ' := by
      intro x hx
      by_contra hx_not
      have hqx_zero : q x = 0 := hq_σ'.2.2 x hx_not
      linarith [hq_pos x hx]
    have hEq_σ : σ = σ' := hCoarseEq σ hσ σ' hσ'_mem hsub
    subst hEq_σ
    exact ⟨τ, hτ_P', z, hz_f, hιz⟩

  let b_σ : Fin N₁ → ℝ :=
    (1 / 3 : ℝ) • Pi.single σ.1 (1 : ℝ) +
    (1 / 3 : ℝ) • Pi.single σ.2.1 (1 : ℝ) +
    (1 / 3 : ℝ) • Pi.single σ.2.2 (1 : ℝ)
  have hb_mem : b_σ ∈ zhSimplexCarrier N₁ (dTriFinset σ) := by
    have he1 : Pi.single σ.1 (1 : ℝ) ∈ zhSimplexCarrier N₁ (dTriFinset σ) :=
      hSingleSimp (dTriFinset σ) (by simp [dTriFinset])
    have he2 : Pi.single σ.2.1 (1 : ℝ) ∈ zhSimplexCarrier N₁ (dTriFinset σ) :=
      hSingleSimp (dTriFinset σ) (by simp [dTriFinset])
    have he3 : Pi.single σ.2.2 (1 : ℝ) ∈ zhSimplexCarrier N₁ (dTriFinset σ) :=
      hSingleSimp (dTriFinset σ) (by simp [dTriFinset])
    have hm12 : (1 / 2 : ℝ) • Pi.single σ.1 (1 : ℝ) + (1 / 2 : ℝ) • Pi.single σ.2.1 (1 : ℝ) ∈
        zhSimplexCarrier N₁ (dTriFinset σ) :=
      hConvSimp (dTriFinset σ) he1 he2 (by norm_num) (by norm_num) (by norm_num)
    have hEq_b : b_σ =
        (2 / 3 : ℝ) • ((1 / 2 : ℝ) • Pi.single σ.1 (1 : ℝ) +
          (1 / 2 : ℝ) • Pi.single σ.2.1 (1 : ℝ)) +
        (1 / 3 : ℝ) • Pi.single σ.2.2 (1 : ℝ) := by
      ext i
      simp only [b_σ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hEq_b]
    exact hConvSimp (dTriFinset σ) hm12 he3 (by norm_num) (by norm_num) (by norm_num)

  have hb_val : ∀ x ∈ dTriFinset σ, b_σ x = 1 / 3 := by
    intro x hx
    simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · simp [b_σ, hσ12, hσ31.symm]
    · simp [b_σ, hσ12.symm, hσ23]
    · simp [b_σ, hσ31, hσ23.symm]

  have hb_pos : ∀ x ∈ dTriFinset σ, 0 < b_σ x := by
    intro x hx
    rw [hb_val x hx]
    norm_num

  obtain ⟨τ₀, hτ₀_P, _⟩ := hIntPull b_σ hb_mem hb_pos
  have hP_ne : P_σ ≠ [] := List.ne_nil_of_mem hτ₀_P

  have hComp_P : IsCompact (surf2Carrier N₂ P_std) := hCompCarrier N₂ P_std
  have hClosed_img : IsClosed (ι_surf '' (surf2Carrier N₂ P_std)) :=
    (hComp_P.image hCont_ι).isClosed

  have hCarr_bwd :
      zhSimplexCarrier N₁ (dTriFinset σ) ⊆ ι_surf '' (surf2Carrier N₂ P_std) := by
    intro q hq
    let γ : ℝ → (Fin N₁ → ℝ) := fun t => (1 - t) • q + t • b_σ
    let t_seq : ℕ → ℝ := fun n => (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1))
    have hCont_γ : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have ht_tendsto : Filter.Tendsto t_seq Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1)))
          Filter.atTop (nhds ((1 / 2 : ℝ) * 0)) :=
        tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [t_seq] using h0
    have hγ_tendsto : Filter.Tendsto (fun n : ℕ => γ (t_seq n)) Filter.atTop (nhds q) := by
      have h1 := (hCont_γ.tendsto 0).comp ht_tendsto
      have hγ0 : γ 0 = q := by simp [γ]
      rwa [hγ0] at h1
    have hγ_mem : ∀ n : ℕ, γ (t_seq n) ∈ ι_surf '' (surf2Carrier N₂ P_std) := by
      intro n
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have ht_pos : 0 < t_seq n := by
        dsimp only [t_seq]
        positivity
      have hinv_le1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one hn1_pos]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have ht_le_half : t_seq n ≤ 1 / 2 := by
        dsimp only [t_seq]
        linarith
      have h1t_nonneg : 0 ≤ 1 - t_seq n := by linarith
      have hγn_simp : γ (t_seq n) ∈ zhSimplexCarrier N₁ (dTriFinset σ) :=
        hConvSimp (dTriFinset σ) hq hb_mem h1t_nonneg (le_of_lt ht_pos) (by ring)
      have hγn_pos : ∀ x ∈ dTriFinset σ, 0 < γ (t_seq n) x := by
        intro x hx
        dsimp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hqx : 0 ≤ q x := hq.1 x
        have hbx : b_σ x = 1 / 3 := hb_val x hx
        rw [hbx]
        have hmul1 : 0 ≤ (1 - t_seq n) * q x := mul_nonneg h1t_nonneg hqx
        have hmul2 : 0 < t_seq n * (1 / 3) := by linarith
        linarith
      obtain ⟨τ_n, hτ_n, z_n, hz_n, hιz_n⟩ := hIntPull (γ (t_seq n)) hγn_simp hγn_pos
      exact ⟨z_n, ⟨dTriFinset τ_n, List.mem_map_of_mem hτ_n, hz_n⟩, hιz_n⟩
    exact hClosed_img.mem_of_tendsto hγ_tendsto (Filter.Eventually.of_forall hγ_mem)

  have hCarr :
      ι_surf '' (surf2Carrier N₂ P_std) = zhSimplexCarrier N₁ (dTriFinset σ) :=
    Set.Subset.antisymm hCarr_fwd hCarr_bwd

  have hSub_carr : surf2Carrier N₂ P_std ⊆ surf2Carrier N₂ (tris₂.map dTriFinset) := by
    rintro z ⟨f, hf, hz⟩
    exact ⟨f, ((hSubPatch σ).map dTriFinset).subset hf, hz⟩

  have hInj_P : Set.InjOn ι_surf (surf2Carrier N₂ P_std) :=
    hInj_glob.mono hSub_carr

  have hVerts : ∀ v : Fin N₂,
      v ∈ surf2Verts N₂ P_std ↔
        ι_surf (Pi.single v 1) ∈ zhSimplexCarrier N₁ (dTriFinset σ) := by
    intro v
    constructor
    · intro hv
      rcases (Finset.mem_filter.mp hv).2 with ⟨f, hf_mem, hv_f⟩
      rcases List.mem_map.mp hf_mem with ⟨τ, hτ_P, rfl⟩
      exact ((hMemPatch σ τ).mp hτ_P).2 v hv_f
    · intro hιv
      rw [← hCarr] at hιv
      rcases hιv with ⟨z, hz_P, hEq⟩
      have hz_eq : z = Pi.single v (1 : ℝ) :=
        hInj_glob (hSub_carr hz_P) (hVertInF2 v) hEq
      rw [hz_eq] at hz_P
      rcases hz_P with ⟨f, hf_P, hsingle_f⟩
      have hv_f : v ∈ f := by
        by_contra hv_not
        have h0 : (Pi.single v (1 : ℝ) : Fin N₂ → ℝ) v = 0 := hsingle_f.2.2 v hv_not
        simp at h0
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, f, hf_P, hv_f⟩

  have hIntStar : ∀ v ∈ surf2Verts N₂ P_std,
      (∀ x ∈ dTriFinset σ, 0 < ι_surf (Pi.single v 1) x) →
      ∀ τ ∈ tris₂, v ∈ dTriFinset τ → τ ∈ P_σ := by
    intro v _ hv_pos τ hτ hv_τ
    obtain ⟨σ', ⟨hσ'_mem, hτ_P'⟩, _⟩ := hUniq τ hτ
    have hv_σ' : ι_surf (Pi.single v 1) ∈ zhSimplexCarrier N₁ (dTriFinset σ') :=
      ((hMemPatch σ' τ).mp hτ_P').2 v hv_τ
    have hsub : dTriFinset σ ⊆ dTriFinset σ' := by
      intro x hx
      by_contra hx_not
      have hzero : ι_surf (Pi.single v 1) x = 0 := hv_σ'.2.2 x hx_not
      linarith [hv_pos x hx]
    have hEq_σ : σ = σ' := hCoarseEq σ hσ σ' hσ'_mem hsub
    dsimp only [P_σ]
    rwa [hEq_σ]

  have hDet : ∀ τ ∈ P_σ,
      let p0 := ι_surf (Pi.single τ.1 1)
      let p1 := ι_surf (Pi.single τ.2.1 1)
      let p2 := ι_surf (Pi.single τ.2.2 1)
      0 < det2D (p1 σ.2.1 - p0 σ.2.1, p1 σ.2.2 - p0 σ.2.2)
                (p2 σ.2.1 - p0 σ.2.1, p2 σ.2.2 - p0 σ.2.2) := by
    intro τ hτ_P
    have hτ_mem : τ ∈ tris₂ := ((hMemPatch σ τ).mp hτ_P).1
    obtain ⟨σ₀, hσ₀_mem, hσ₀_verts, hσ₀_det⟩ := hRefTri τ hτ_mem
    have hEq_σ : σ = σ₀ :=
      (hUniq τ hτ_mem).unique ⟨hσ, hτ_P⟩ ⟨hσ₀_mem, (hMemPatch σ₀ τ).mpr ⟨hτ_mem, hσ₀_verts⟩⟩
    subst hEq_σ
    exact hσ₀_det

  have hConn : IsSimpleGraphConn (surf2Verts N₂ P_std) P_std := by
    let S₂ : Set (Fin N₂ → ℝ) := surf2Carrier N₂ P_std
    let S₁ : Set (Fin N₁ → ℝ) := zhSimplexCarrier N₁ (dTriFinset σ)
    have hCarr' : ι_surf '' S₂ = S₁ := hCarr
    have hPre_S2 : IsPreconnected S₂ := by
      have : CompactSpace ↥S₂ := isCompact_iff_compactSpace.mp hComp_P
      let e_P : ↥S₂ ≃ ↥S₁ :=
        Equiv.ofBijective
          (fun z => ⟨ι_surf z.1, by rw [← hCarr']; exact ⟨z.1, z.2, rfl⟩⟩)
          ⟨fun z₁ z₂ h => Subtype.ext (hInj_P z₁.2 z₂.2 (Subtype.ext_iff.mp h)),
           fun ⟨y, hy⟩ => by
             have hy' : y ∈ ι_surf '' S₂ := by rwa [hCarr']
             rcases hy' with ⟨z, hz, hzy⟩
             exact ⟨⟨z, hz⟩, Subtype.ext hzy⟩⟩
      have hCont_eP : Continuous ⇑e_P :=
        (hCont_ι.comp continuous_subtype_val).subtype_mk _
      have hCont_eP_symm : Continuous ⇑e_P.symm :=
        hCont_eP.continuous_symm_of_equiv_compact_to_t2
      have hPre_S1 : IsPreconnected S₁ := (hConvSimp (dTriFinset σ)).isPreconnected
      have : PreconnectedSpace ↥S₁ := isPreconnected_iff_preconnectedSpace.mp hPre_S1
      let g_sub : ↥S₁ → (Fin N₂ → ℝ) := fun y => (e_P.symm y).1
      have hCont_gsub : Continuous g_sub := continuous_subtype_val.comp hCont_eP_symm
      have hPre_img : IsPreconnected (g_sub '' (Set.univ : Set ↥S₁)) :=
        isPreconnected_univ.image g_sub hCont_gsub.continuousOn
      have hImg_eq : g_sub '' (Set.univ : Set ↥S₁) = S₂ := by
        ext z
        constructor
        · rintro ⟨y, _, rfl⟩
          exact (e_P.symm y).2
        · intro hz
          refine ⟨e_P ⟨z, hz⟩, Set.mem_univ _, ?_⟩
          change (e_P.symm (e_P ⟨z, hz⟩)).1 = z
          rw [e_P.symm_apply_apply]
      rwa [hImg_eq] at hPre_img

    let f₀ : Finset (Fin N₂) := dTriFinset τ₀
    have hf₀_P : f₀ ∈ P_std := List.mem_map_of_mem hτ₀_P
    let u₀ : Fin N₂ := τ₀.1
    have hu₀_f₀ : u₀ ∈ f₀ := by simp [f₀, u₀, dTriFinset]
    have hu₀_V : u₀ ∈ surf2Verts N₂ P_std :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, f₀, hf₀_P, hu₀_f₀⟩

    let R : Fin N₂ → Fin N₂ → Prop := fun a b => ∃ c ∈ P_std, a ∈ c ∧ b ∈ c
    have hR_symm : ∀ {a b : Fin N₂}, R a b → R b a := by
      rintro a b ⟨c, hc, ha, hb⟩
      exact ⟨c, hc, hb, ha⟩
    have hRT_symm : ∀ {x y : Fin N₂},
        Relation.ReflTransGen R x y → Relation.ReflTransGen R y x := by
      intro x y hxy
      induction hxy with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih => exact Relation.ReflTransGen.head (hR_symm hbc) ih

    let Reach : Fin N₂ → Prop := fun v => Relation.ReflTransGen R u₀ v
    let T_A : List (Finset (Fin N₂)) :=
      P_std.filter (fun f => @decide (∃ v ∈ f, Reach v) (Classical.propDecidable _))
    let T_B : List (Finset (Fin N₂)) :=
      P_std.filter (fun f => @decide (¬ ∃ v ∈ f, Reach v) (Classical.propDecidable _))
    let C_A : Set (Fin N₂ → ℝ) := surf2Carrier N₂ T_A
    let C_B : Set (Fin N₂ → ℝ) := surf2Carrier N₂ T_B

    have hTA_closed_reach : ∀ f ∈ T_A, ∀ v ∈ f, Reach v := by
      intro f hf v hv
      have hf' : f ∈ P_std ∧ ∃ a ∈ f, Reach a := by
        simpa only [T_A, List.mem_filter, @decide_eq_true_eq] using hf
      rcases hf'.2 with ⟨a, ha_f, ha_reach⟩
      exact Relation.ReflTransGen.tail ha_reach ⟨f, hf'.1, ha_f, hv⟩

    have hClosed_CA : IsClosed C_A := (hCompCarrier N₂ T_A).isClosed
    have hClosed_CB : IsClosed C_B := (hCompCarrier N₂ T_B).isClosed

    have hSub_AB : S₂ ⊆ C_A ∪ C_B := by
      rintro w ⟨f, hf_P, hw_f⟩
      by_cases h : ∃ v ∈ f, Reach v
      · left
        refine ⟨f, ?_, hw_f⟩
        simpa only [T_A, List.mem_filter, @decide_eq_true_eq] using And.intro hf_P h
      · right
        refine ⟨f, ?_, hw_f⟩
        simpa only [T_B, List.mem_filter, @decide_eq_true_eq] using And.intro hf_P h

    have hDisj_AB : Disjoint C_A C_B := by
      rw [Set.disjoint_left]
      rintro w ⟨f_A, hf_A, hw_A⟩ ⟨f_B, hf_B, hw_B⟩
      have h_nonzero : ∃ i₀ : Fin N₂, w i₀ ≠ 0 := by
        by_contra h_all
        have hsum0 : (∑ i : Fin N₂, w i) = 0 :=
          Finset.sum_eq_zero (fun i _ => not_ne_iff.mp fun h => h_all ⟨i, h⟩)
        linarith [hw_A.2.1]
      obtain ⟨i₀, hi₀_ne⟩ := h_nonzero
      have hi₀_A : i₀ ∈ f_A := by
        by_contra hnot
        exact hi₀_ne (hw_A.2.2 i₀ hnot)
      have hi₀_B : i₀ ∈ f_B := by
        by_contra hnot
        exact hi₀_ne (hw_B.2.2 i₀ hnot)
      have hReach_i₀ : Reach i₀ := hTA_closed_reach f_A hf_A i₀ hi₀_A
      have hf_B' : f_B ∈ P_std ∧ ¬ ∃ v ∈ f_B, Reach v := by
        simpa only [T_B, List.mem_filter, @decide_eq_true_eq] using hf_B
      exact hf_B'.2 ⟨i₀, hi₀_B, hReach_i₀⟩

    have hOr : S₂ ⊆ C_A ∨ S₂ ⊆ C_B :=
      (isPreconnected_iff_subset_of_fully_disjoint_closed hComp_P.isClosed).mp
        hPre_S2 C_A C_B hClosed_CA hClosed_CB hSub_AB hDisj_AB

    have hSub_CA : S₂ ⊆ C_A := by
      rcases hOr with hCA | hCB
      · exact hCA
      · exfalso
        have hz₀_S2 : Pi.single u₀ (1 : ℝ) ∈ S₂ :=
          ⟨f₀, hf₀_P, hSingleSimp f₀ hu₀_f₀⟩
        rcases hCB hz₀_S2 with ⟨f_B, hf_B, hz₀_fB⟩
        have hu₀_fB : u₀ ∈ f_B := by
          by_contra hnot
          have h0 : (Pi.single u₀ (1 : ℝ) : Fin N₂ → ℝ) u₀ = 0 := hz₀_fB.2.2 u₀ hnot
          simp at h0
        have hf_B' : f_B ∈ P_std ∧ ¬ ∃ v ∈ f_B, Reach v := by
          simpa only [T_B, List.mem_filter, @decide_eq_true_eq] using hf_B
        exact hf_B'.2 ⟨u₀, hu₀_fB, Relation.ReflTransGen.refl⟩

    have hAllReach : ∀ v ∈ surf2Verts N₂ P_std, Reach v := by
      intro v hv
      rcases (Finset.mem_filter.mp hv).2 with ⟨f, hf_P, hv_f⟩
      have hzv_S2 : Pi.single v (1 : ℝ) ∈ S₂ :=
        ⟨f, hf_P, hSingleSimp f hv_f⟩
      rcases hSub_CA hzv_S2 with ⟨f_A, hf_A, hzv_fA⟩
      have hv_fA : v ∈ f_A := by
        by_contra hnot
        have h0 : (Pi.single v (1 : ℝ) : Fin N₂ → ℝ) v = 0 := hzv_fA.2.2 v hnot
        simp at h0
      exact hTA_closed_reach f_A hf_A v hv_fA

    refine ⟨⟨u₀, hu₀_V⟩, fun u hu v hv => ?_⟩
    exact Relation.ReflTransGen.trans (hRT_symm (hAllReach u hu)) (hAllReach v hv)

  exact ⟨hP_ne, hCarr, hConn, hVerts, hIntStar, hDet⟩


theorem cut2epa_chains_and_global_bdry_exhaustion : ∀ {N₁ : ℕ} (tris_ann : List (CombTri N₁))
      (cyc_m cyc_p : List (Fin N₁))
      (z_m : Fin (cyc_m.length + 1) → ℝ)
      (z_p : Fin (cyc_p.length + 1) → ℝ)
      (N₂ : ℕ) (tris₂ : List (CombTri N₂))
      (cyc₂_m cyc₂_p : List (Fin N₂))
      (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ))
      (pFund : Fin N₂ → ℝ × ℝ),
      IsCut2EOriAnnulus2 N₁ tris_ann cyc_m cyc_p →
      IsCut2EAnnulusRefinement tris_ann cyc_m cyc_p z_m z_p
        N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund →
      (∀ τ ∈ tris₂, ∃! σ ∈ tris_ann, τ ∈ cut2epPatchTris σ tris₂ ι_surf) →
      (∀ σ ∈ tris_ann, ∀ τ ∈ cut2epPatchTris σ tris₂ ι_surf,
        let p0 := ι_surf (Pi.single τ.1 1)
        let p1 := ι_surf (Pi.single τ.2.1 1)
        let p2 := ι_surf (Pi.single τ.2.2 1)
        0 < det2D (p1 σ.2.1 - p0 σ.2.1, p1 σ.2.2 - p0 σ.2.2)
                  (p2 σ.2.1 - p0 σ.2.1, p2 σ.2.2 - p0 σ.2.2)) →
      (∀ a b : Fin N₁, ((a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann) →
        ∀ ch : List (Fin N₂),
          2 ≤ ch.length →
          ch.Nodup →
          (∀ k : ℕ, ∀ hk : k + 1 < ch.length,
            ι_surf (Pi.single (ch[k]'(Nat.lt_of_succ_lt hk)) 1) b <
              ι_surf (Pi.single (ch[k + 1]'hk) 1) b ∧
            ((a, b) ∈ combDirEdges tris_ann →
              (ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk) ∈ combDirEdges tris₂)) →
          (∀ u : Fin N₂, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier N₁ {a, b} ↔ u ∈ ch) →
          (∀ ch_rev : List (Fin N₂),
            2 ≤ ch_rev.length →
            ch_rev.Nodup →
            (∀ k : ℕ, ∀ hk : k + 1 < ch_rev.length,
              ι_surf (Pi.single (ch_rev[k]'(Nat.lt_of_succ_lt hk)) 1) a <
                ι_surf (Pi.single (ch_rev[k + 1]'hk) 1) a) →
            (∀ u : Fin N₂, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier N₁ {b, a} ↔ u ∈ ch_rev) →
            ch_rev = ch.reverse) ∧
          ((a, b) ∈ combDirEdges tris_ann →
            ∀ σ ∈ tris_ann,
              (a, b) ∈ [(σ.1, σ.2.1), (σ.2.1, σ.2.2), (σ.2.2, σ.1)] →
              (∀ k : ℕ, ∀ hk : k + 1 < ch.length,
                let u₀ := ch[k]'(Nat.lt_of_succ_lt hk)
                let u₁ := ch[k + 1]'hk
                ∃! τ : CombTri N₂, τ ∈ cut2epPatchTris σ tris₂ ι_surf ∧
                  ({u₀, u₁} : Finset (Fin N₂)) ⊆ dTriFinset τ ∧
                  (u₀, u₁) ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)]) ∧
              (∀ τ ∈ cut2epPatchTris σ tris₂ ι_surf,
                ∀ u₀ ∈ dTriFinset τ, ∀ u₁ ∈ dTriFinset τ, u₀ ≠ u₁ →
                  ι_surf (Pi.single u₀ 1) ∈ zhSimplexCarrier N₁ {a, b} →
                  ι_surf (Pi.single u₁ 1) ∈ zhSimplexCarrier N₁ {a, b} →
                  ∃ k : ℕ, ∃ hk : k + 1 < ch.length,
                    ({u₀, u₁} : Finset (Fin N₂)) = {ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk} ∧
                    (ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk) ∈
                      [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)]))) ∧
      (∀ d ∈ cut2eCycleDirEdges cyc₂_m,
        ∃ e_m ∈ cut2eCycleDirEdges cyc_m,
          ι_surf (Pi.single d.1 1) ∈ zhSimplexCarrier N₁ {e_m.1, e_m.2} ∧
          ι_surf (Pi.single d.2 1) ∈ zhSimplexCarrier N₁ {e_m.1, e_m.2}) ∧
      (∀ d ∈ cut2eCycleDirEdges cyc₂_p,
        ∃ e_p ∈ cut2eCycleDirEdges cyc_p,
          ι_surf (Pi.single d.1 1) ∈ zhSimplexCarrier N₁ {e_p.1, e_p.2} ∧
          ι_surf (Pi.single d.2 1) ∈ zhSimplexCarrier N₁ {e_p.1, e_p.2}) ∧
      (∀ σ ∈ tris_ann,
        let P_σ := cut2epPatchTris σ tris₂ ι_surf
        let P_std := P_σ.map dTriFinset
        (∀ e ∈ surf2Edges N₂ P_std,
          (P_std.filter (fun f => decide (e ⊆ f))).length = 1 ∨
          (P_std.filter (fun f => decide (e ⊆ f))).length = 2) ∧
        (∀ e : Finset (Fin N₂),
          e ∈ surf2BdryEdges N₂ P_std ↔
            (e ∈ surf2Edges N₂ P_std ∧
             ∃ a ∈ dTriFinset σ, ∃ b ∈ dTriFinset σ, a ≠ b ∧
               ∀ u ∈ e, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier N₁ {a, b})) ∧
        ∃ cyc : List (Fin N₂),
          IsBdryCycleWalk2 N₂ P_std cyc ∧
          (∀ e : Finset (Fin N₂),
            e ∈ surf2BdryEdges N₂ P_std ↔
              ∃ k : Fin cyc.length,
                e = {cyc[k.val]'k.isLt,
                     cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))}) ∧
          (∃ u0 ∈ cyc, ι_surf (Pi.single u0 1) = Pi.single σ.1 1) ∧
          (∃ u1 ∈ cyc, ι_surf (Pi.single u1 1) = Pi.single σ.2.1 1) ∧
          (∀ v ∈ surf2Verts N₂ P_std,
            v ∈ cyc ↔ ∃ x ∈ dTriFinset σ, ι_surf (Pi.single v 1) x = 0)) :=
by
  have hOrderUniq : ∀ {α : Type} [DecidableEq α] (f : α → ℝ) (L₁ L₂ : List α),
      L₁.Nodup → L₂.Nodup →
      (∀ u : α, u ∈ L₁ ↔ u ∈ L₂) →
      (∀ k : ℕ, ∀ hk : k + 1 < L₁.length, f (L₁[k]'(Nat.lt_of_succ_lt hk)) < f (L₁[k + 1]'hk)) →
      (∀ k : ℕ, ∀ hk : k + 1 < L₂.length, f (L₂[k]'(Nat.lt_of_succ_lt hk)) < f (L₂[k + 1]'hk)) →
      L₁ = L₂ := by
    intro α _ f L₁ L₂ hN₁ hN₂ hMem hS₁ hS₂
    have hPW : ∀ (L : List α),
        (∀ k : ℕ, ∀ hk : k + 1 < L.length, f (L[k]'(Nat.lt_of_succ_lt hk)) < f (L[k + 1]'hk)) →
        List.Pairwise (fun u v => f u < f v) L := by
      intro L hS
      have hStepD : ∀ (d i : ℕ) (h : i + 1 + d < L.length),
          f (L[i]'(by omega)) < f (L[i + 1 + d]'h) := by
        intro d
        induction d with
        | zero =>
          intro i h
          exact hS i h
        | succ d ih =>
          intro i h
          have h1 : f (L[i]'(by omega)) < f (L[i + 1 + d]'(by omega)) := ih i (by omega)
          have h2 : f (L[i + 1 + d]'(by omega)) < f (L[(i + 1 + d) + 1]'(by omega)) :=
            hS (i + 1 + d) (by omega)
          have hEq : L[(i + 1 + d) + 1]'(by omega) = L[i + 1 + (d + 1)]'h := by
            have hIdx : (i + 1 + d) + 1 = i + 1 + (d + 1) := by omega
            simp only [hIdx]
          rw [hEq] at h2
          exact lt_trans h1 h2
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      have hEq : i + 1 + (j - i - 1) = j := by omega
      have hlt := hStepD (j - i - 1) i (by omega)
      have hGet : L[i + 1 + (j - i - 1)]'(by omega) = L[j]'hj := by simp only [hEq]
      rwa [hGet] at hlt
    have hPerm : L₁.Perm L₂ := (List.perm_ext_iff_of_nodup hN₁ hN₂).mpr hMem
    exact hPerm.eq_of_pairwise
      (fun a b _ _ hab hba => False.elim (lt_asymm hab hba))
      (hPW L₁ hS₁) (hPW L₂ hS₂)

  have hDirOwnerUniq : ∀ {n : ℕ} (tris : List (CombTri n)),
      (combDirEdges tris).Nodup →
      ∀ t₁ ∈ tris, ∀ t₂ ∈ tris, ∀ e : Fin n × Fin n,
        e ∈ [(t₁.1, t₁.2.1), (t₁.2.1, t₁.2.2), (t₁.2.2, t₁.1)] →
        e ∈ [(t₂.1, t₂.2.1), (t₂.2.1, t₂.2.2), (t₂.2.2, t₂.1)] →
        t₁ = t₂ := by
    intro n tris hNodup t₁ ht₁ t₂ ht₂ e he₁ he₂
    have hDisj := (List.nodup_flatMap.mp hNodup).2
    rw [List.pairwise_iff_getElem] at hDisj
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht₁
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht₂
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact False.elim ((hDisj i j hi hj hij) he₁ he₂)
    · rfl
    · exact False.elim ((hDisj j i hj hi hji) he₂ he₁)

  have hMemTriDir : ∀ {n : ℕ} (t : CombTri n) (x y : Fin n),
      x ∈ dTriFinset t → y ∈ dTriFinset t → x ≠ y →
      (x, y) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] ∨
      (y, x) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] := by
    intro n t x y hx hy hxy
    simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact False.elim (hxy rfl)
    · left; simp
    · right; simp
    · right; simp
    · exact False.elim (hxy rfl)
    · left; simp
    · left; simp
    · right; simp
    · exact False.elim (hxy rfl)

  have hDirSubFinset : ∀ {n : ℕ} (t : CombTri n) (x y : Fin n),
      (x, y) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] →
      ({x, y} : Finset (Fin n)) ⊆ dTriFinset t := by
    intro n t x y hxy z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hz with rfl | rfl <;>
      simp [dTriFinset]

  have hDirNe : ∀ {n : ℕ} (tris : List (CombTri n)),
      (∀ t ∈ tris, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1) →
      ∀ x y : Fin n, (x, y) ∈ combDirEdges tris → x ≠ y := by
    intro n tris hDist x y hxy
    rcases List.mem_flatMap.mp hxy with ⟨t, ht, he⟩
    obtain ⟨h12, h23, h31⟩ := hDist t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h12
    · exact h23
    · exact h31

  have hSumPair : ∀ {n : ℕ} (a b : Fin n), a ≠ b →
      ∀ w : Fin n → ℝ, w ∈ zhSimplexCarrier n {a, b} → w a + w b = 1 := by
    intro n a b hab w hw
    have hsub : ∑ i ∈ ({a, b} : Finset (Fin n)), w i = ∑ i : Fin n, w i :=
      Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hw.2.2 i hi)
    rw [Finset.sum_pair hab, hw.2.1] at hsub
    exact hsub

  have hSingleMemPair : ∀ {n : ℕ} (a b : Fin n),
      (Pi.single a (1 : ℝ) : Fin n → ℝ) ∈ zhSimplexCarrier n {a, b} := by
    intro n a b
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · by_cases hia : i = a <;> simp [hia]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro j _ hja; exact Pi.single_eq_of_ne hja 1
      · intro habs; exact False.elim (habs (Finset.mem_univ a))
    · have hia : i ≠ a := fun h => hi (by simp [h])
      exact Pi.single_eq_of_ne hia 1

  have hZeroEqSingle : ∀ {n : ℕ} (a b : Fin n), a ≠ b →
      ∀ w : Fin n → ℝ, w ∈ zhSimplexCarrier n {a, b} → w a = 0 →
      w = Pi.single b (1 : ℝ) := by
    intro n a b hab w hw hwa
    have hsum := hSumPair a b hab w hw
    have hwb : w b = 1 := by linarith
    ext i
    by_cases hib : i = b
    · subst hib; simp [hwb]
    · rw [Pi.single_eq_of_ne hib]
      by_cases hia : i = a
      · subst hia; exact hwa
      · exact hw.2.2 i (by simp [hia, hib])

  have hSumTri : ∀ {n : ℕ} (σ : CombTri n),
      (σ.1 ≠ σ.2.1 ∧ σ.2.1 ≠ σ.2.2 ∧ σ.2.2 ≠ σ.1) →
      ∀ w : Fin n → ℝ, w ∈ zhSimplexCarrier n (dTriFinset σ) →
      w σ.1 + w σ.2.1 + w σ.2.2 = 1 := by
    intro n σ ⟨h12, h23, h31⟩ w hw
    have hsub : ∑ i ∈ dTriFinset σ, w i = ∑ i : Fin n, w i :=
      Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hw.2.2 i hi)
    have hnot : σ.1 ∉ ({σ.2.1, σ.2.2} : Finset (Fin n)) := by
      simp [h12, h31.symm]
    dsimp only [dTriFinset] at hsub
    rw [Finset.sum_insert hnot, Finset.sum_pair h23, hw.2.1] at hsub
    linarith

  have hDetSlope : ∀ {n : ℕ} (σ : CombTri n) (p0 p1 p2 : Fin n → ℝ),
      (σ.1 ≠ σ.2.1 ∧ σ.2.1 ≠ σ.2.2 ∧ σ.2.2 ≠ σ.1) →
      p0 ∈ zhSimplexCarrier n (dTriFinset σ) →
      p1 ∈ zhSimplexCarrier n (dTriFinset σ) →
      p2 ∈ zhSimplexCarrier n (dTriFinset σ) →
      ∀ x y : Fin n, (x, y) ∈ [(σ.1, σ.2.1), (σ.2.1, σ.2.2), (σ.2.2, σ.1)] →
      p0 ∈ zhSimplexCarrier n {x, y} →
      p1 ∈ zhSimplexCarrier n {x, y} →
      ∃ z ∈ dTriFinset σ,
        det2D (p1 σ.2.1 - p0 σ.2.1, p1 σ.2.2 - p0 σ.2.2)
              (p2 σ.2.1 - p0 σ.2.1, p2 σ.2.2 - p0 σ.2.2) =
          (p1 y - p0 y) * p2 z := by
    intro n σ p0 p1 p2 hDist hp0 hp1 hp2 x y hxy hp0_xy hp1_xy
    have hShift1 : ∀ (a b c : Fin n),
        p0 a + p0 b + p0 c = 1 →
        p1 a + p1 b + p1 c = 1 →
        p2 a + p2 b + p2 c = 1 →
        det2D (p1 b - p0 b, p1 c - p0 c) (p2 b - p0 b, p2 c - p0 c) =
        det2D (p1 c - p0 c, p1 a - p0 a) (p2 c - p0 c, p2 a - p0 a) := by
      intro a b c s0 s1 s2
      have d1 : p1 a - p0 a = -(p1 b - p0 b) - (p1 c - p0 c) := by linarith
      have d2 : p2 a - p0 a = -(p2 b - p0 b) - (p2 c - p0 c) := by linarith
      dsimp only [det2D]
      rw [d1, d2]
      ring
    have hs0 := hSumTri σ hDist p0 hp0
    have hs1 := hSumTri σ hDist p1 hp1
    have hs2 := hSumTri σ hDist p2 hp2
    obtain ⟨h12, h23, h31⟩ := hDist
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hxy
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨σ.2.2, by simp [dTriFinset], ?_⟩
      have hz0 : p0 σ.2.2 = 0 := hp0_xy.2.2 σ.2.2 (by simp [h31, h23.symm])
      have hz1 : p1 σ.2.2 = 0 := hp1_xy.2.2 σ.2.2 (by simp [h31, h23.symm])
      dsimp only [det2D]
      rw [hz0, hz1]
      ring
    · refine ⟨σ.1, by simp [dTriFinset], ?_⟩
      rw [hShift1 σ.1 σ.2.1 σ.2.2 hs0 hs1 hs2]
      have hz0 : p0 σ.1 = 0 := hp0_xy.2.2 σ.1 (by simp [h12, h31.symm])
      have hz1 : p1 σ.1 = 0 := hp1_xy.2.2 σ.1 (by simp [h12, h31.symm])
      dsimp only [det2D]
      rw [hz0, hz1]
      ring
    · refine ⟨σ.2.1, by simp [dTriFinset], ?_⟩
      rw [hShift1 σ.1 σ.2.1 σ.2.2 hs0 hs1 hs2,
          hShift1 σ.2.1 σ.2.2 σ.1 (by linarith) (by linarith) (by linarith)]
      have hz0 : p0 σ.2.1 = 0 := hp0_xy.2.2 σ.2.1 (by simp [h23, h12.symm])
      have hz1 : p1 σ.2.1 = 0 := hp1_xy.2.2 σ.2.1 (by simp [h23, h12.symm])
      dsimp only [det2D]
      rw [hz0, hz1]
      ring

  have hDetTriPerm : ∀ {n₁ n₂ : ℕ} (σ : CombTri n₁) (p : Fin n₂ → Fin n₁ → ℝ)
      (τ : CombTri n₂) (v₀ v₁ : Fin n₂),
      (v₀, v₁) ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)] →
      ∃ v₂ ∈ dTriFinset τ,
        det2D (p τ.2.1 σ.2.1 - p τ.1 σ.2.1, p τ.2.1 σ.2.2 - p τ.1 σ.2.2)
              (p τ.2.2 σ.2.1 - p τ.1 σ.2.1, p τ.2.2 σ.2.2 - p τ.1 σ.2.2) =
        det2D (p v₁ σ.2.1 - p v₀ σ.2.1, p v₁ σ.2.2 - p v₀ σ.2.2)
              (p v₂ σ.2.1 - p v₀ σ.2.1, p v₂ σ.2.2 - p v₀ σ.2.2) := by
    intro n₁ n₂ σ p τ v₀ v₁ hv
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hv
    rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨τ.2.2, by simp [dTriFinset], rfl⟩
    · refine ⟨τ.1, by simp [dTriFinset], ?_⟩
      dsimp only [det2D]; ring
    · refine ⟨τ.2.1, by simp [dTriFinset], ?_⟩
      dsimp only [det2D]; ring

  have hCycExhaust : ∀ {n : ℕ} (cyc : List (Fin n)),
      0 < cyc.length → cyc.Nodup →
      ∀ (U : Fin n → Prop) (P : Fin n × Fin n → Prop),
        (∃ u₀ : Fin n, U u₀) →
        (∀ u : Fin n, U u → ∃ v : Fin n, U v ∧ (u, v) ∈ cut2eCycleDirEdges cyc ∧ P (u, v)) →
        ∀ d ∈ cut2eCycleDirEdges cyc, P d := by
    intro n cyc hPos hNodup U P ⟨u₀, hu₀⟩ hStep
    have hOutUniq : ∀ (r : ℕ) (hr : r < cyc.length) (v : Fin n),
        (cyc[r]'hr, v) ∈ cut2eCycleDirEdges cyc →
        v = cyc[(r + 1) % cyc.length]'(Nat.mod_lt _ hPos) := by
      intro r hr v hmem
      unfold cut2eCycleDirEdges at hmem
      rcases List.mem_map.mp hmem with ⟨i, _, hEq⟩
      have h1 : cyc[i.val]'i.isLt = cyc[r]'hr := congrArg Prod.fst hEq
      have h2 : cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ hPos) = v := congrArg Prod.snd hEq
      have hir : i.val = r := (hNodup.getElem_inj_iff).mp h1
      rw [← h2]
      simp only [hir]
    obtain ⟨v₀, _, hmem₀, _⟩ := hStep u₀ hu₀
    unfold cut2eCycleDirEdges at hmem₀
    rcases List.mem_map.mp hmem₀ with ⟨i₀, _, hEq₀⟩
    have hi₀_eq : cyc[i₀.val]'i₀.isLt = u₀ := congrArg Prod.fst hEq₀
    have hIter : ∀ m : ℕ,
        U (cyc[(i₀.val + m) % cyc.length]'(Nat.mod_lt _ hPos)) := by
      intro m
      induction m with
      | zero =>
        have h0 : (i₀.val + 0) % cyc.length = i₀.val := by
          simp [Nat.mod_eq_of_lt i₀.isLt]
        have hGet : cyc[(i₀.val + 0) % cyc.length]'(Nat.mod_lt _ hPos) = cyc[i₀.val]'i₀.isLt := by
          simp only [h0]
        rw [hGet, hi₀_eq]
        exact hu₀
      | succ m ih =>
        let r := (i₀.val + m) % cyc.length
        have hr : r < cyc.length := Nat.mod_lt _ hPos
        obtain ⟨v, hvU, hmem_rv, _⟩ := hStep (cyc[r]'hr) ih
        have hv_eq := hOutUniq r hr v hmem_rv
        have hMod : (r + 1) % cyc.length = (i₀.val + (m + 1)) % cyc.length := by
          dsimp only [r]
          rw [Nat.mod_add_mod, Nat.add_assoc]
        have hGet : cyc[(r + 1) % cyc.length]'(Nat.mod_lt _ hPos) =
            cyc[(i₀.val + (m + 1)) % cyc.length]'(Nat.mod_lt _ hPos) := by
          simp only [hMod]
        rw [← hGet, ← hv_eq]
        exact hvU
    intro d hd
    unfold cut2eCycleDirEdges at hd
    rcases List.mem_map.mp hd with ⟨j, _, rfl⟩
    let m := j.val + cyc.length - i₀.val
    have hm_mod : (i₀.val + m) % cyc.length = j.val := by
      have hAdd : i₀.val + m = j.val + cyc.length := by
        have := i₀.isLt
        omega
      rw [hAdd, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    have hjU : U (cyc[j.val]'j.isLt) := by
      have h := hIter m
      have hGet : cyc[(i₀.val + m) % cyc.length]'(Nat.mod_lt _ hPos) = cyc[j.val]'j.isLt := by
        simp only [hm_mod]
      rwa [hGet] at h
    obtain ⟨v, _, hmem_jv, hP_jv⟩ := hStep (cyc[j.val]'j.isLt) hjU
    have hv_eq := hOutUniq j.val j.isLt v hmem_jv
    rwa [hv_eq] at hP_jv

  intro N₁ tris_ann cyc_m cyc_p z_m z_p N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund
    hAnn₁ hRef hUniq hPosDet

  have hF1_nodup : (tris_ann.map dTriFinset).Nodup := hAnn₁.2.2.1
  have hTri1_dist : ∀ τ ∈ tris_ann, τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1 :=
    hAnn₁.2.2.2.1
  have hLen1_m : 3 ≤ cyc_m.length := hAnn₁.2.2.2.2.2.2.1
  have hLen1_p : 3 ≤ cyc_p.length := hAnn₁.2.2.2.2.2.2.2.1
  have hDisj1_mp : ∀ u ∈ cyc_m, u ∉ cyc_p := hAnn₁.2.2.2.2.2.2.2.2.2.2.1
  have hDir1_nodup : (combDirEdges tris_ann).Nodup := hAnn₁.2.2.2.2.2.2.2.2.2.2.2.1
  have hBdryDir1_mem :
      ∀ e ∈ cut2eCycleDirEdges cyc_p ++ (cut2eCycleDirEdges cyc_m).map Prod.swap,
        e ∈ combDirEdges tris_ann ∧ (e.2, e.1) ∉ combDirEdges tris_ann :=
    hAnn₁.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hAnn₁

  have hAnn₂ := hRef.1
  have hCornerUniq : ∀ v : Fin N₁, ∃! u : Fin N₂, ι_surf (Pi.single u 1) = Pi.single v 1 :=
    hRef.2.2.2.1
  have hRefChain := hRef.2.2.2.2.2.1
  have hRefCycM : ∀ u ∈ cyc₂_m, ∃ (i : Fin cyc_m.length) (α : ℝ),
      α ∈ Set.Icc (0 : ℝ) 1 ∧
      ι_surf (Pi.single u 1) =
        (1 - α) • Pi.single (cyc_m[i.val]'i.isLt) (1 : ℝ) +
        α • Pi.single (cyc_m[(i.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) (1 : ℝ) := by
    intro u hu
    obtain ⟨i, α, hα, hEq, _⟩ := hRef.2.2.2.2.2.2.1 u hu
    exact ⟨i, α, hα, hEq⟩
  have hRefCycP : ∀ u ∈ cyc₂_p, ∃ (i : Fin cyc_p.length) (α : ℝ),
      α ∈ Set.Icc (0 : ℝ) 1 ∧
      ι_surf (Pi.single u 1) =
        (1 - α) • Pi.single (cyc_p[i.val]'i.isLt) (1 : ℝ) +
        α • Pi.single (cyc_p[(i.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) (1 : ℝ) := by
    intro u hu
    obtain ⟨i, α, hα, hEq, _⟩ := hRef.2.2.2.2.2.2.2 u hu
    exact ⟨i, α, hα, hEq⟩
  clear hRef z_m z_p pFund

  have hF2_nodup : (tris₂.map dTriFinset).Nodup := hAnn₂.2.2.1
  have hTri2_dist : ∀ τ ∈ tris₂, τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1 :=
    hAnn₂.2.2.2.1
  have hLen2_m : 3 ≤ cyc₂_m.length := hAnn₂.2.2.2.2.2.2.1
  have hLen2_p : 3 ≤ cyc₂_p.length := hAnn₂.2.2.2.2.2.2.2.1
  have hNodup2_m : cyc₂_m.Nodup := hAnn₂.2.2.2.2.2.2.2.2.1
  have hNodup2_p : cyc₂_p.Nodup := hAnn₂.2.2.2.2.2.2.2.2.2.1
  have hDir2_nodup : (combDirEdges tris₂).Nodup := hAnn₂.2.2.2.2.2.2.2.2.2.2.2.1
  have hIntDir2_iff : ∀ e ∈ combDirEdges tris₂,
      (e.2, e.1) ∈ combDirEdges tris₂ ↔
        e ∉ cut2eCycleDirEdges cyc₂_p ++ (cut2eCycleDirEdges cyc₂_m).map Prod.swap :=
    hAnn₂.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hAnn₂

  let p : Fin N₂ → Fin N₁ → ℝ := fun u => ι_surf (Pi.single u 1)

  have hPatchMem : ∀ (σ : CombTri N₁) (τ : CombTri N₂),
      τ ∈ cut2epPatchTris σ tris₂ ι_surf ↔
        τ ∈ tris₂ ∧ ∀ u ∈ dTriFinset τ, p u ∈ zhSimplexCarrier N₁ (dTriFinset σ) := by
    intro σ τ
    simp only [cut2epPatchTris, List.mem_filter, decide_eq_true_eq]
    refine and_congr_right fun _ => forall₂_congr fun u _ => ?_
    have hEq : ∀ (i₁ i₂ : DecidableEq (Fin N₂)),
        @Pi.single (Fin N₂) (fun _ => ℝ) _ i₁ u 1 =
        @Pi.single (Fin N₂) (fun _ => ℝ) _ i₂ u 1 := fun i₁ i₂ => by
      rw [Subsingleton.elim i₁ i₂]
    dsimp only [p]
    rw [hEq _ (inferInstance : DecidableEq (Fin N₂))]

  have hCornerInj : ∀ (x : Fin N₁) (u v : Fin N₂),
      p u = Pi.single x 1 → p v = Pi.single x 1 → u = v := by
    intro x u v hu hv
    obtain ⟨w, _, hw_uniq⟩ := hCornerUniq x
    exact (hw_uniq u hu).trans (hw_uniq v hv).symm

  have hStepParent : ∀ (a b : Fin N₁) (v₀ v₁ : Fin N₂),
      a ≠ b →
      (v₀, v₁) ∈ combDirEdges tris₂ →
      p v₀ ∈ zhSimplexCarrier N₁ {a, b} →
      p v₁ ∈ zhSimplexCarrier N₁ {a, b} →
      p v₀ b < p v₁ b →
      ∃ τ ∈ tris₂, ∃ σ' ∈ tris_ann,
        τ ∈ cut2epPatchTris σ' tris₂ ι_surf ∧
        (v₀, v₁) ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)] ∧
        (a, b) ∈ [(σ'.1, σ'.2.1), (σ'.2.1, σ'.2.2), (σ'.2.2, σ'.1)] := by
    intro a b v₀ v₁ hab hv_dir hp0_ab hp1_ab hlt_b
    rcases List.mem_flatMap.mp hv_dir with ⟨τ, hτ_mem, hv_in_τ⟩
    obtain ⟨σ', ⟨hσ'_mem, hτ_patch⟩, _⟩ := hUniq τ hτ_mem
    have hτ_carr : ∀ u ∈ dTriFinset τ, p u ∈ zhSimplexCarrier N₁ (dTriFinset σ') :=
      ((hPatchMem σ' τ).mp hτ_patch).2
    have hsub_τ := hDirSubFinset τ v₀ v₁ hv_in_τ
    have hv₀_τ : v₀ ∈ dTriFinset τ := hsub_τ (by simp)
    have hv₁_τ : v₁ ∈ dTriFinset τ := hsub_τ (by simp)
    have hsum0 := hSumPair a b hab (p v₀) hp0_ab
    have hsum1 := hSumPair a b hab (p v₁) hp1_ab
    have hp0b_nn : 0 ≤ p v₀ b := hp0_ab.1 b
    have hp1a_nn : 0 ≤ p v₁ a := hp1_ab.1 a
    have hp0a_pos : 0 < p v₀ a := by linarith
    have hp1b_pos : 0 < p v₁ b := by linarith
    have ha_in_σ' : a ∈ dTriFinset σ' := by
      by_contra ha_not
      have := (hτ_carr v₀ hv₀_τ).2.2 a ha_not
      linarith
    have hb_in_σ' : b ∈ dTriFinset σ' := by
      by_contra hb_not
      have := (hτ_carr v₁ hv₁_τ).2.2 b hb_not
      linarith
    rcases hMemTriDir σ' a b ha_in_σ' hb_in_σ' hab with hab_σ' | hba_σ'
    · exact ⟨τ, hτ_mem, σ', hσ'_mem, hτ_patch, hv_in_τ, hab_σ'⟩
    · exfalso
      obtain ⟨v₂, hv₂_τ, hDet1⟩ := hDetTriPerm σ' p τ v₀ v₁ hv_in_τ
      have hp0_ba : p v₀ ∈ zhSimplexCarrier N₁ {b, a} := by
        rwa [Finset.pair_comm b a]
      have hp1_ba : p v₁ ∈ zhSimplexCarrier N₁ {b, a} := by
        rwa [Finset.pair_comm b a]
      obtain ⟨c', _, hDet2⟩ := hDetSlope σ' (p v₀) (p v₁) (p v₂)
        (hTri1_dist σ' hσ'_mem) (hτ_carr v₀ hv₀_τ) (hτ_carr v₁ hv₁_τ) (hτ_carr v₂ hv₂_τ)
        b a hba_σ' hp0_ba hp1_ba
      have hPos := hPosDet σ' hσ'_mem τ hτ_patch
      dsimp only at hPos
      change 0 < det2D (p τ.2.1 σ'.2.1 - p τ.1 σ'.2.1, p τ.2.1 σ'.2.2 - p τ.1 σ'.2.2)
                       (p τ.2.2 σ'.2.1 - p τ.1 σ'.2.1, p τ.2.2 σ'.2.2 - p τ.1 σ'.2.2) at hPos
      rw [hDet1, hDet2] at hPos
      have hdiff_neg : p v₁ a - p v₀ a ≤ 0 := by linarith
      have hc'_nn : 0 ≤ p v₂ c' := (hτ_carr v₂ hv₂_τ).1 c'
      have hNonpos : (p v₁ a - p v₀ a) * p v₂ c' ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hdiff_neg hc'_nn
      linarith

  have hConj1 : ∀ a b : Fin N₁,
      ((a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann) →
      ∀ ch : List (Fin N₂),
        2 ≤ ch.length →
        ch.Nodup →
        (∀ k : ℕ, ∀ hk : k + 1 < ch.length,
          p (ch[k]'(Nat.lt_of_succ_lt hk)) b < p (ch[k + 1]'hk) b ∧
          ((a, b) ∈ combDirEdges tris_ann →
            (ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk) ∈ combDirEdges tris₂)) →
        (∀ u : Fin N₂, p u ∈ zhSimplexCarrier N₁ {a, b} ↔ u ∈ ch) →
        (∀ ch_rev : List (Fin N₂),
          2 ≤ ch_rev.length →
          ch_rev.Nodup →
          (∀ k : ℕ, ∀ hk : k + 1 < ch_rev.length,
            p (ch_rev[k]'(Nat.lt_of_succ_lt hk)) a < p (ch_rev[k + 1]'hk) a) →
          (∀ u : Fin N₂, p u ∈ zhSimplexCarrier N₁ {b, a} ↔ u ∈ ch_rev) →
          ch_rev = ch.reverse) ∧
        ((a, b) ∈ combDirEdges tris_ann →
          ∀ σ ∈ tris_ann,
            (a, b) ∈ [(σ.1, σ.2.1), (σ.2.1, σ.2.2), (σ.2.2, σ.1)] →
            (∀ k : ℕ, ∀ hk : k + 1 < ch.length,
              let u₀ := ch[k]'(Nat.lt_of_succ_lt hk)
              let u₁ := ch[k + 1]'hk
              ∃! τ : CombTri N₂, τ ∈ cut2epPatchTris σ tris₂ ι_surf ∧
                ({u₀, u₁} : Finset (Fin N₂)) ⊆ dTriFinset τ ∧
                (u₀, u₁) ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)]) ∧
            (∀ τ ∈ cut2epPatchTris σ tris₂ ι_surf,
              ∀ u₀ ∈ dTriFinset τ, ∀ u₁ ∈ dTriFinset τ, u₀ ≠ u₁ →
                p u₀ ∈ zhSimplexCarrier N₁ {a, b} →
                p u₁ ∈ zhSimplexCarrier N₁ {a, b} →
                ∃ k : ℕ, ∃ hk : k + 1 < ch.length,
                  ({u₀, u₁} : Finset (Fin N₂)) = {ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk} ∧
                  (ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk) ∈
                    [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)])) := by
    intro a b hab_or ch hCh_len hCh_nodup hCh_step hCh_mem
    have hab : a ≠ b := by
      rcases hab_or with h | h
      · exact hDirNe tris_ann hTri1_dist a b h
      · exact (hDirNe tris_ann hTri1_dist b a h).symm
    refine ⟨?_, ?_⟩
    · intro ch_rev _ hRev_nodup hRev_step hRev_mem
      refine hOrderUniq (fun u => p u a) ch_rev ch.reverse
        hRev_nodup (List.nodup_reverse.mpr hCh_nodup) (fun u => ?_) hRev_step (fun k hk => ?_)
      · rw [← hRev_mem u, Finset.pair_comm b a, hCh_mem u, List.mem_reverse]
      · rw [List.length_reverse] at hk
        have hk0 : k < ch.reverse.length := by rw [List.length_reverse]; omega
        have hk1 : k + 1 < ch.reverse.length := by rw [List.length_reverse]; exact hk
        rw [List.getElem_reverse hk0, List.getElem_reverse hk1]
        let j := ch.length - 2 - k
        have hj1 : j + 1 < ch.length := by omega
        have hIdx0 : ch.length - 1 - k = j + 1 := by omega
        have hIdx1 : ch.length - 1 - (k + 1) = j := by omega
        have hG0 : ch[ch.length - 1 - k]'(by omega) = ch[j + 1]'hj1 := by simp only [hIdx0]
        have hG1 : ch[ch.length - 1 - (k + 1)]'(by omega) = ch[j]'(Nat.lt_of_succ_lt hj1) := by
          simp only [hIdx1]
        rw [hG0, hG1]
        have hs0 := hSumPair a b hab (p (ch[j]'(Nat.lt_of_succ_lt hj1)))
          ((hCh_mem _).mpr (List.getElem_mem _))
        have hs1 := hSumPair a b hab (p (ch[j + 1]'hj1))
          ((hCh_mem _).mpr (List.getElem_mem _))
        have hlt_b := (hCh_step j hj1).1
        linarith
    · intro hab_dir σ hσ hab_in_σ
      obtain ⟨ch₀, _, hCh0_nodup, _, _, hCh0_step, hCh0_mem, hCh0_chord⟩ :=
        hRefChain a b (Or.inl hab_dir)
      have hCh_eq : ch = ch₀ :=
        hOrderUniq (fun u => p u b) ch ch₀ hCh_nodup hCh0_nodup
          (fun u => (hCh_mem u).symm.trans (hCh0_mem u))
          (fun k hk => (hCh_step k hk).1)
          (fun k hk => (hCh0_step k hk).1)
      refine ⟨?_, ?_⟩
      · intro k hk
        let u₀ := ch[k]'(Nat.lt_of_succ_lt hk)
        let u₁ := ch[k + 1]'hk
        have hu₀_ab : p u₀ ∈ zhSimplexCarrier N₁ {a, b} :=
          (hCh_mem u₀).mpr (List.getElem_mem _)
        have hu₁_ab : p u₁ ∈ zhSimplexCarrier N₁ {a, b} :=
          (hCh_mem u₁).mpr (List.getElem_mem _)
        obtain ⟨τ, hτ_mem, σ', hσ'_mem, hτ_patch, huv_τ, hab_σ'⟩ :=
          hStepParent a b u₀ u₁ hab ((hCh_step k hk).2 hab_dir) hu₀_ab hu₁_ab (hCh_step k hk).1
        have hσ_eq : σ' = σ :=
          hDirOwnerUniq tris_ann hDir1_nodup σ' hσ'_mem σ hσ (a, b) hab_σ' hab_in_σ
        rw [hσ_eq] at hτ_patch
        refine ⟨τ, ⟨hτ_patch, hDirSubFinset τ u₀ u₁ huv_τ, huv_τ⟩, ?_⟩
        rintro τ' ⟨hτ'_patch, _, huv_τ'⟩
        exact hDirOwnerUniq tris₂ hDir2_nodup τ' (((hPatchMem σ τ').mp hτ'_patch).1)
          τ hτ_mem (u₀, u₁) huv_τ' huv_τ
      · intro τ hτ_patch u₀ hu₀_τ u₁ hu₁_τ hu₀₁ hu₀_ab hu₁_ab
        have hτ_mem : τ ∈ tris₂ := ((hPatchMem σ τ).mp hτ_patch).1
        have hτ_carr : ∀ u ∈ dTriFinset τ, p u ∈ zhSimplexCarrier N₁ (dTriFinset σ) :=
          ((hPatchMem σ τ).mp hτ_patch).2
        have he_mem : ({u₀, u₁} : Finset (Fin N₂)) ∈ surf2Edges N₂ (tris₂.map dTriFinset) := by
          simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨Finset.card_pair hu₀₁, dTriFinset τ, List.mem_map_of_mem hτ_mem, ?_⟩
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> assumption
        have he_ab : ∀ u ∈ ({u₀, u₁} : Finset (Fin N₂)), p u ∈ zhSimplexCarrier N₁ {a, b} := by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl <;> assumption
        have hChord_ch : ∀ e ∈ surf2Edges N₂ (tris₂.map dTriFinset),
            (∀ u ∈ e, p u ∈ zhSimplexCarrier N₁ {a, b}) →
            ∃ k : ℕ, ∃ hk : k + 1 < ch.length,
              e = {ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk} := by
          rw [hCh_eq]
          exact hCh0_chord
        obtain ⟨k, hk, he_eq⟩ := hChord_ch {u₀, u₁} he_mem he_ab
        let v₀ := ch[k]'(Nat.lt_of_succ_lt hk)
        let v₁ := ch[k + 1]'hk
        have hv₀₁_ne : v₀ ≠ v₁ := by
          intro hEq
          have hIdx : k = k + 1 := (hCh_nodup.getElem_inj_iff).mp hEq
          omega
        have hv₀_τ : v₀ ∈ dTriFinset τ := by
          have : v₀ ∈ ({u₀, u₁} : Finset (Fin N₂)) := by rw [he_eq]; simp [v₀]
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl <;> assumption
        have hv₁_τ : v₁ ∈ dTriFinset τ := by
          have : v₁ ∈ ({u₀, u₁} : Finset (Fin N₂)) := by rw [he_eq]; simp [v₁]
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl <;> assumption
        refine ⟨k, hk, he_eq, ?_⟩
        rcases hMemTriDir τ v₀ v₁ hv₀_τ hv₁_τ hv₀₁_ne with hpos | hneg
        · exact hpos
        · exfalso
          obtain ⟨v₂, hv₂_τ, hDet1⟩ := hDetTriPerm σ p τ v₁ v₀ hneg
          have hpv0_ab : p v₀ ∈ zhSimplexCarrier N₁ {a, b} :=
            (hCh_mem v₀).mpr (List.getElem_mem _)
          have hpv1_ab : p v₁ ∈ zhSimplexCarrier N₁ {a, b} :=
            (hCh_mem v₁).mpr (List.getElem_mem _)
          obtain ⟨c, _, hDet2⟩ := hDetSlope σ (p v₁) (p v₀) (p v₂)
            (hTri1_dist σ hσ) (hτ_carr v₁ hv₁_τ) (hτ_carr v₀ hv₀_τ) (hτ_carr v₂ hv₂_τ)
            a b hab_in_σ hpv1_ab hpv0_ab
          have hPos := hPosDet σ hσ τ hτ_patch
          dsimp only at hPos
          change 0 < det2D (p τ.2.1 σ.2.1 - p τ.1 σ.2.1, p τ.2.1 σ.2.2 - p τ.1 σ.2.2)
                           (p τ.2.2 σ.2.1 - p τ.1 σ.2.1, p τ.2.2 σ.2.2 - p τ.1 σ.2.2) at hPos
          rw [hDet1, hDet2] at hPos
          have hlt_b : p v₀ b < p v₁ b := (hCh_step k hk).1
          have hdiff_neg : p v₀ b - p v₁ b ≤ 0 := by linarith
          have hc_nn : 0 ≤ p v₂ c := (hτ_carr v₂ hv₂_τ).1 c
          have hNonpos : (p v₀ b - p v₁ b) * p v₂ c ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hdiff_neg hc_nn
          linarith

  let bdryDir₁ := cut2eCycleDirEdges cyc_p ++ (cut2eCycleDirEdges cyc_m).map Prod.swap
  let bdryDir₂ := cut2eCycleDirEdges cyc₂_p ++ (cut2eCycleDirEdges cyc₂_m).map Prod.swap

  have hBdryStepTo2 : ∀ (x y : Fin N₁) (u₀ u₁ : Fin N₂),
      (x, y) ∈ bdryDir₁ →
      (u₀, u₁) ∈ combDirEdges tris₂ →
      p u₀ ∈ zhSimplexCarrier N₁ {x, y} →
      p u₁ ∈ zhSimplexCarrier N₁ {x, y} →
      p u₀ y < p u₁ y →
      (u₀, u₁) ∈ bdryDir₂ := by
    intro x y u₀ u₁ hxy_bdry hu_dir hp0 hp1 hlt_y
    obtain ⟨hxy_dir, hyx_ndir⟩ := hBdryDir1_mem (x, y) hxy_bdry
    have hxy_ne : x ≠ y := hDirNe tris_ann hTri1_dist x y hxy_dir
    by_contra hu_nbdry
    have hu_opp : (u₁, u₀) ∈ combDirEdges tris₂ :=
      (hIntDir2_iff (u₀, u₁) hu_dir).mpr hu_nbdry
    have hs0 := hSumPair x y hxy_ne (p u₀) hp0
    have hs1 := hSumPair x y hxy_ne (p u₁) hp1
    have hlt_x : p u₁ x < p u₀ x := by linarith
    have hp1' : p u₁ ∈ zhSimplexCarrier N₁ {y, x} := by rwa [Finset.pair_comm y x]
    have hp0' : p u₀ ∈ zhSimplexCarrier N₁ {y, x} := by rwa [Finset.pair_comm y x]
    obtain ⟨_, _, σ', hσ'_mem, _, _, hyx_σ'⟩ :=
      hStepParent y x u₁ u₀ hxy_ne.symm hu_opp hp1' hp0' hlt_x
    exact hyx_ndir (List.mem_flatMap.mpr ⟨σ', hσ'_mem, hyx_σ'⟩)

  have hSepMP : ∀ w ∈ cyc₂_m, ∀ z ∈ cyc_p, p w z = 0 := by
    intro w hw z hz
    obtain ⟨i, α, _, hpw⟩ := hRefCycM w hw
    let m₀ := cyc_m[i.val]'i.isLt
    let m₁ := cyc_m[(i.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    have hzm₀ : z ≠ m₀ := fun h => hDisj1_mp m₀ (List.getElem_mem _) (h ▸ hz)
    have hzm₁ : z ≠ m₁ := fun h => hDisj1_mp m₁ (List.getElem_mem _) (h ▸ hz)
    have h0 : (Pi.single m₀ (1 : ℝ) : Fin N₁ → ℝ) z = 0 := Pi.single_eq_of_ne hzm₀ 1
    have h1 : (Pi.single m₁ (1 : ℝ) : Fin N₁ → ℝ) z = 0 := Pi.single_eq_of_ne hzm₁ 1
    change (ι_surf (Pi.single w 1)) z = 0
    rw [hpw, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    dsimp only [m₀, m₁] at h0 h1
    rw [h0, h1]
    ring

  have hSepPM : ∀ w ∈ cyc₂_p, ∀ z ∈ cyc_m, p w z = 0 := by
    intro w hw z hz
    obtain ⟨i, α, _, hpw⟩ := hRefCycP w hw
    let q₀ := cyc_p[i.val]'i.isLt
    let q₁ := cyc_p[(i.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    have hzq₀ : z ≠ q₀ := fun h => hDisj1_mp z hz (h ▸ List.getElem_mem _)
    have hzq₁ : z ≠ q₁ := fun h => hDisj1_mp z hz (h ▸ List.getElem_mem _)
    have h0 : (Pi.single q₀ (1 : ℝ) : Fin N₁ → ℝ) z = 0 := Pi.single_eq_of_ne hzq₀ 1
    have h1 : (Pi.single q₁ (1 : ℝ) : Fin N₁ → ℝ) z = 0 := Pi.single_eq_of_ne hzq₁ 1
    change (ι_surf (Pi.single w 1)) z = 0
    rw [hpw, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    dsimp only [q₀, q₁] at h0 h1
    rw [h0, h1]
    ring

  have hConj3 : ∀ d ∈ cut2eCycleDirEdges cyc₂_p,
      ∃ e_p ∈ cut2eCycleDirEdges cyc_p,
        p d.1 ∈ zhSimplexCarrier N₁ {e_p.1, e_p.2} ∧
        p d.2 ∈ zhSimplexCarrier N₁ {e_p.1, e_p.2} := by
    let U_p : Fin N₂ → Prop := fun u =>
      ∃ e_p ∈ cut2eCycleDirEdges cyc_p,
        p u ∈ zhSimplexCarrier N₁ {e_p.1, e_p.2} ∧ 0 < p u e_p.1
    let P_p : Fin N₂ × Fin N₂ → Prop := fun d =>
      ∃ e_p ∈ cut2eCycleDirEdges cyc_p,
        p d.1 ∈ zhSimplexCarrier N₁ {e_p.1, e_p.2} ∧
        p d.2 ∈ zhSimplexCarrier N₁ {e_p.1, e_p.2}
    have hLp_pos : 0 < cyc_p.length := by omega
    have hUp_ne : ∃ u₀ : Fin N₂, U_p u₀ := by
      let i0 : Fin cyc_p.length := ⟨0, hLp_pos⟩
      let e0 := (cyc_p[i0.val]'i0.isLt, cyc_p[(i0.val + 1) % cyc_p.length]'(Nat.mod_lt _ hLp_pos))
      have he0_mem : e0 ∈ cut2eCycleDirEdges cyc_p :=
        List.mem_map.mpr ⟨i0, List.mem_finRange i0, rfl⟩
      obtain ⟨u₀, hu₀_eval, _⟩ := hCornerUniq e0.1
      refine ⟨u₀, e0, he0_mem, ?_, ?_⟩
      · dsimp only [p]; rw [hu₀_eval]; exact hSingleMemPair e0.1 e0.2
      · dsimp only [p]; rw [hu₀_eval, Pi.single_eq_same]; norm_num
    refine hCycExhaust cyc₂_p (by omega) hNodup2_p U_p P_p hUp_ne ?_
    rintro u ⟨e_p, he_p_mem, hpu_ab, hpu_a_pos⟩
    unfold cut2eCycleDirEdges at he_p_mem
    rcases List.mem_map.mp he_p_mem with ⟨i, _, rfl⟩
    let a := cyc_p[i.val]'i.isLt
    let b := cyc_p[(i.val + 1) % cyc_p.length]'(Nat.mod_lt _ hLp_pos)
    have hb_in_p : b ∈ cyc_p := List.getElem_mem _
    have hab_bdry : (a, b) ∈ bdryDir₁ :=
      List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    have hab_dir : (a, b) ∈ combDirEdges tris_ann := (hBdryDir1_mem (a, b) hab_bdry).1
    have hab_ne : a ≠ b := hDirNe tris_ann hTri1_dist a b hab_dir
    obtain ⟨ch, hCh_len, _, _, hCh_last, hCh_step, hCh_mem, _⟩ :=
      hRefChain a b (Or.inl hab_dir)
    have hu_in_ch : u ∈ ch := (hCh_mem u).mp hpu_ab
    obtain ⟨k, hk_lt, rfl⟩ := List.mem_iff_getElem.mp hu_in_ch
    have hk1 : k + 1 < ch.length := by
      by_contra hge
      have hk_last : k = ch.length - 1 := by omega
      have hGet : ch[k]'hk_lt = ch[ch.length - 1]'(by omega) := by simp only [hk_last]
      have hEval : p (ch[k]'hk_lt) = Pi.single b 1 := by
        dsimp only [p]; rw [hGet]; exact hCh_last (by omega)
      have hZero : p (ch[k]'hk_lt) a = 0 := by
        rw [hEval, Pi.single_eq_of_ne hab_ne]
      linarith
    let v := ch[k + 1]'hk1
    have hpv_ab : p v ∈ zhSimplexCarrier N₁ {a, b} := (hCh_mem v).mpr (List.getElem_mem _)
    have hlt_b : p (ch[k]'hk_lt) b < p v b := (hCh_step k hk1).1
    have huv_dir2 : (ch[k]'hk_lt, v) ∈ combDirEdges tris₂ := (hCh_step k hk1).2 hab_dir
    have huv_bdry2 : (ch[k]'hk_lt, v) ∈ bdryDir₂ :=
      hBdryStepTo2 a b (ch[k]'hk_lt) v hab_bdry huv_dir2 hpu_ab hpv_ab hlt_b
    have hpv_b_pos : 0 < p v b := lt_of_le_of_lt (hpu_ab.1 b) hlt_b
    have huv_cycp2 : (ch[k]'hk_lt, v) ∈ cut2eCycleDirEdges cyc₂_p := by
      rcases List.mem_append.mp huv_bdry2 with hp | hm
      · exact hp
      · exfalso
        rcases List.mem_map.mp hm with ⟨d', hd'_mem, hd'_swap⟩
        have hv_d1 : d'.1 = v := congrArg Prod.snd hd'_swap
        unfold cut2eCycleDirEdges at hd'_mem
        rcases List.mem_map.mp hd'_mem with ⟨r, _, rfl⟩
        have hv_in_m2 : v ∈ cyc₂_m := by rw [← hv_d1]; exact List.getElem_mem _
        have := hSepMP v hv_in_m2 b hb_in_p
        linarith
    have hv_Up : U_p v := by
      rcases lt_or_eq_of_le (hpv_ab.1 a) with hva_pos | hva_zero
      · exact ⟨(a, b), List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, hpv_ab, hva_pos⟩
      · have hpv_single : p v = Pi.single b 1 :=
          hZeroEqSingle a b hab_ne (p v) hpv_ab hva_zero.symm
        let i' : Fin cyc_p.length := ⟨(i.val + 1) % cyc_p.length, Nat.mod_lt _ hLp_pos⟩
        let e' := (cyc_p[i'.val]'i'.isLt, cyc_p[(i'.val + 1) % cyc_p.length]'(Nat.mod_lt _ hLp_pos))
        have he'_mem : e' ∈ cut2eCycleDirEdges cyc_p :=
          List.mem_map.mpr ⟨i', List.mem_finRange i', rfl⟩
        have he'1 : e'.1 = b := rfl
        refine ⟨e', he'_mem, ?_, ?_⟩
        · rw [hpv_single, ← he'1]; exact hSingleMemPair e'.1 e'.2
        · rw [hpv_single, he'1, Pi.single_eq_same]; norm_num
    exact ⟨v, hv_Up, huv_cycp2,
      ⟨(a, b), List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, hpu_ab, hpv_ab⟩⟩

  have hConj2 : ∀ d ∈ cut2eCycleDirEdges cyc₂_m,
      ∃ e_m ∈ cut2eCycleDirEdges cyc_m,
        p d.1 ∈ zhSimplexCarrier N₁ {e_m.1, e_m.2} ∧
        p d.2 ∈ zhSimplexCarrier N₁ {e_m.1, e_m.2} := by
    let U_m : Fin N₂ → Prop := fun u =>
      ∃ e_m ∈ cut2eCycleDirEdges cyc_m,
        p u ∈ zhSimplexCarrier N₁ {e_m.1, e_m.2} ∧ 0 < p u e_m.1
    let P_m : Fin N₂ × Fin N₂ → Prop := fun d =>
      ∃ e_m ∈ cut2eCycleDirEdges cyc_m,
        p d.1 ∈ zhSimplexCarrier N₁ {e_m.1, e_m.2} ∧
        p d.2 ∈ zhSimplexCarrier N₁ {e_m.1, e_m.2}
    have hLm_pos : 0 < cyc_m.length := by omega
    have hUm_ne : ∃ u₀ : Fin N₂, U_m u₀ := by
      let i0 : Fin cyc_m.length := ⟨0, hLm_pos⟩
      let e0 := (cyc_m[i0.val]'i0.isLt, cyc_m[(i0.val + 1) % cyc_m.length]'(Nat.mod_lt _ hLm_pos))
      have he0_mem : e0 ∈ cut2eCycleDirEdges cyc_m :=
        List.mem_map.mpr ⟨i0, List.mem_finRange i0, rfl⟩
      obtain ⟨u₀, hu₀_eval, _⟩ := hCornerUniq e0.1
      refine ⟨u₀, e0, he0_mem, ?_, ?_⟩
      · dsimp only [p]; rw [hu₀_eval]; exact hSingleMemPair e0.1 e0.2
      · dsimp only [p]; rw [hu₀_eval, Pi.single_eq_same]; norm_num
    refine hCycExhaust cyc₂_m (by omega) hNodup2_m U_m P_m hUm_ne ?_
    rintro u ⟨e_m, he_m_mem, hpu_ab, hpu_a_pos⟩
    unfold cut2eCycleDirEdges at he_m_mem
    rcases List.mem_map.mp he_m_mem with ⟨i, _, rfl⟩
    let a := cyc_m[i.val]'i.isLt
    let b := cyc_m[(i.val + 1) % cyc_m.length]'(Nat.mod_lt _ hLm_pos)
    have ha_in_m : a ∈ cyc_m := List.getElem_mem _
    have hba_bdry : (b, a) ∈ bdryDir₁ := by
      refine List.mem_append_right _ (List.mem_map.mpr ⟨(a, b), ?_, rfl⟩)
      exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    have hba_dir : (b, a) ∈ combDirEdges tris_ann := (hBdryDir1_mem (b, a) hba_bdry).1
    have hba_ne : b ≠ a := hDirNe tris_ann hTri1_dist b a hba_dir
    have hab_ne : a ≠ b := hba_ne.symm
    obtain ⟨ch, hCh_len, _, hCh_zero, _, hCh_step, hCh_mem, _⟩ :=
      hRefChain b a (Or.inl hba_dir)
    have hpu_ba : p u ∈ zhSimplexCarrier N₁ {b, a} := by rwa [Finset.pair_comm b a]
    have hu_in_ch : u ∈ ch := (hCh_mem u).mp hpu_ba
    obtain ⟨k', hk'_lt, hu_eq⟩ := List.mem_iff_getElem.mp hu_in_ch
    have hk'_pos : 0 < k' := by
      by_contra hk'_zero
      have hk'0 : k' = 0 := by omega
      have hGet : ch[k']'hk'_lt = ch[0]'(by omega) := by simp only [hk'0]
      have hEval : p u = Pi.single b 1 := by
        rw [← hu_eq]; dsimp only [p]; rw [hGet]; exact hCh_zero (by omega)
      have hZero : p u a = 0 := by rw [hEval, Pi.single_eq_of_ne hab_ne]
      linarith
    let k := k' - 1
    have hk1 : k + 1 < ch.length := by omega
    have hk1_eq : k + 1 = k' := by omega
    have hu_k1 : ch[k + 1]'hk1 = u := by
      have hGet : ch[k + 1]'hk1 = ch[k']'hk'_lt := by simp only [hk1_eq]
      rw [hGet, hu_eq]
    let v := ch[k]'(Nat.lt_of_succ_lt hk1)
    have hpv_ba : p v ∈ zhSimplexCarrier N₁ {b, a} := (hCh_mem v).mpr (List.getElem_mem _)
    have hpv_ab : p v ∈ zhSimplexCarrier N₁ {a, b} := by rwa [Finset.pair_comm a b]
    have hlt_a : p v a < p u a := by
      have h := (hCh_step k hk1).1
      rwa [hu_k1] at h
    have hvu_dir2 : (v, u) ∈ combDirEdges tris₂ := by
      have h := (hCh_step k hk1).2 hba_dir
      rwa [hu_k1] at h
    have hvu_bdry2 : (v, u) ∈ bdryDir₂ :=
      hBdryStepTo2 b a v u hba_bdry hvu_dir2 hpv_ba hpu_ba hlt_a
    have huv_cycm2 : (u, v) ∈ cut2eCycleDirEdges cyc₂_m := by
      rcases List.mem_append.mp hvu_bdry2 with hp | hm
      · exfalso
        unfold cut2eCycleDirEdges at hp
        rcases List.mem_map.mp hp with ⟨r, _, hEq⟩
        have hu_r : cyc₂_p[(r.val + 1) % cyc₂_p.length]'(Nat.mod_lt _ (by omega)) = u :=
          congrArg Prod.snd hEq
        have hu_in_p2 : u ∈ cyc₂_p := by rw [← hu_r]; exact List.getElem_mem _
        have := hSepPM u hu_in_p2 a ha_in_m
        linarith
      · rcases List.mem_map.mp hm with ⟨d', hd'_mem, hd'_swap⟩
        rcases d' with ⟨d1, d2⟩
        simp only [Prod.swap, Prod.mk.injEq] at hd'_swap
        rcases hd'_swap with ⟨rfl, rfl⟩
        exact hd'_mem
    have hv_Um : U_m v := by
      rcases lt_or_eq_of_le (hpv_ab.1 a) with hva_pos | hva_zero
      · exact ⟨(a, b), List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, hpv_ab, hva_pos⟩
      · have hpv_single : p v = Pi.single b 1 :=
          hZeroEqSingle a b hab_ne (p v) hpv_ab hva_zero.symm
        let i' : Fin cyc_m.length := ⟨(i.val + 1) % cyc_m.length, Nat.mod_lt _ hLm_pos⟩
        let e' := (cyc_m[i'.val]'i'.isLt, cyc_m[(i'.val + 1) % cyc_m.length]'(Nat.mod_lt _ hLm_pos))
        have he'_mem : e' ∈ cut2eCycleDirEdges cyc_m :=
          List.mem_map.mpr ⟨i', List.mem_finRange i', rfl⟩
        have he'1 : e'.1 = b := rfl
        refine ⟨e', he'_mem, ?_, ?_⟩
        · rw [hpv_single, ← he'1]; exact hSingleMemPair e'.1 e'.2
        · rw [hpv_single, he'1, Pi.single_eq_same]; norm_num
    exact ⟨v, hv_Um, huv_cycm2,
      ⟨(a, b), List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, hpu_ab, hpv_ab⟩⟩

  refine ⟨hConj1, hConj2, hConj3, ?_⟩
  intro σ hσ
  let P_σ : List (CombTri N₂) := cut2epPatchTris σ tris₂ ι_surf
  let P_std : List (Finset (Fin N₂)) := P_σ.map dTriFinset

  have hSub_P : P_σ.Sublist tris₂ := List.filter_sublist
  have hSub_std : P_std.Sublist (tris₂.map dTriFinset) := hSub_P.map dTriFinset
  have hTris2_nodup : tris₂.Nodup := List.Nodup.of_map dTriFinset hF2_nodup
  have hP_nodup : P_σ.Nodup := hSub_P.nodup hTris2_nodup
  have hTris1_nodup : tris_ann.Nodup := List.Nodup.of_map dTriFinset hF1_nodup
  have hTri1_inj : ∀ σ₁ ∈ tris_ann, ∀ σ₂ ∈ tris_ann,
      dTriFinset σ₁ = dTriFinset σ₂ → σ₁ = σ₂ :=
    (List.nodup_map_iff_inj_on hTris1_nodup).mp hF1_nodup

  have hFiltLen : ∀ e : Finset (Fin N₂),
      (P_std.filter (fun f => decide (e ⊆ f))).length =
        (P_σ.filter (fun τ => decide (e ⊆ dTriFinset τ))).length := by
    intro e
    dsimp only [P_std]
    rw [List.filter_map, List.length_map]
    rfl

  have hEdgeMult : ∀ e ∈ surf2Edges N₂ P_std,
      (P_std.filter (fun f => decide (e ⊆ f))).length = 1 ∨
      (P_std.filter (fun f => decide (e ⊆ f))).length = 2 := by
    intro e he
    rw [hFiltLen e]
    let L_e := P_σ.filter (fun τ => decide (e ⊆ dTriFinset τ))
    have hLe_nodup : L_e.Nodup := hP_nodup.filter _
    simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨he_card, f₀, hf₀_mem, he_sub₀⟩ := he
    rcases List.mem_map.mp hf₀_mem with ⟨τ₀, hτ₀_P, rfl⟩
    have hτ₀_Le : τ₀ ∈ L_e := List.mem_filter.mpr ⟨hτ₀_P, decide_eq_true he_sub₀⟩
    have hLe_ge1 : 1 ≤ L_e.length :=
      Nat.succ_le_of_lt (List.length_pos_of_ne_nil (List.ne_nil_of_mem hτ₀_Le))
    obtain ⟨u₀, u₁, hu₀₁, rfl⟩ := Finset.card_eq_two.mp he_card
    let a_pos : CombTri N₂ :=
      if h : ∃ τ ∈ L_e, (u₀, u₁) ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)]
      then Classical.choose h else τ₀
    let a_neg : CombTri N₂ :=
      if h : ∃ τ ∈ L_e, (u₁, u₀) ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)]
      then Classical.choose h else τ₀
    have hSub2 : L_e.toFinset ⊆ ({a_pos, a_neg} : Finset (CombTri N₂)) := by
      intro τ hτ_fin
      have hτ_Le : τ ∈ L_e := List.mem_toFinset.mp hτ_fin
      have hτ_P : τ ∈ P_σ := (List.mem_filter.mp hτ_Le).1
      have hτ_sub : ({u₀, u₁} : Finset (Fin N₂)) ⊆ dTriFinset τ :=
        of_decide_eq_true (List.mem_filter.mp hτ_Le).2
      have hτ_mem2 : τ ∈ tris₂ := hSub_P.subset hτ_P
      rcases hMemTriDir τ u₀ u₁ (hτ_sub (by simp)) (hτ_sub (by simp)) hu₀₁ with hp | hn
      · have hex : ∃ τ' ∈ L_e, (u₀, u₁) ∈ [(τ'.1, τ'.2.1), (τ'.2.1, τ'.2.2), (τ'.2.2, τ'.1)] :=
          ⟨τ, hτ_Le, hp⟩
        have ha_eq : a_pos = Classical.choose hex := by
          dsimp only [a_pos]
          split_ifs
          rfl
        obtain ⟨hCh_Le, hCh_dir⟩ := Classical.choose_spec hex
        have hEq := hDirOwnerUniq tris₂ hDir2_nodup τ hτ_mem2
          (Classical.choose hex) (hSub_P.subset (List.mem_filter.mp hCh_Le).1) (u₀, u₁) hp hCh_dir
        rw [hEq, ← ha_eq]
        simp
      · have hex : ∃ τ' ∈ L_e, (u₁, u₀) ∈ [(τ'.1, τ'.2.1), (τ'.2.1, τ'.2.2), (τ'.2.2, τ'.1)] :=
          ⟨τ, hτ_Le, hn⟩
        have ha_eq : a_neg = Classical.choose hex := by
          dsimp only [a_neg]
          split_ifs
          rfl
        obtain ⟨hCh_Le, hCh_dir⟩ := Classical.choose_spec hex
        have hEq := hDirOwnerUniq tris₂ hDir2_nodup τ hτ_mem2
          (Classical.choose hex) (hSub_P.subset (List.mem_filter.mp hCh_Le).1) (u₁, u₀) hn hCh_dir
        rw [hEq, ← ha_eq]
        simp
    have hLe_le2 : L_e.length ≤ 2 := by
      rw [← List.toFinset_card_of_nodup hLe_nodup]
      exact le_trans (Finset.card_le_card hSub2)
        (le_trans (Finset.card_insert_le a_pos {a_neg}) (by simp))
    change L_e.length = 1 ∨ L_e.length = 2
    omega

  obtain ⟨hσ12, hσ23, hσ31⟩ := hTri1_dist σ hσ
  have hCard_σ : (dTriFinset σ).card = 3 :=
    Finset.card_eq_three.mpr ⟨σ.1, σ.2.1, σ.2.2, hσ12, hσ31.symm, hσ23, rfl⟩

  have hBdryChar : ∀ e : Finset (Fin N₂),
      e ∈ surf2BdryEdges N₂ P_std ↔
        (e ∈ surf2Edges N₂ P_std ∧
         ∃ a ∈ dTriFinset σ, ∃ b ∈ dTriFinset σ, a ≠ b ∧
           ∀ u ∈ e, p u ∈ zhSimplexCarrier N₁ {a, b}) := by
    intro e
    constructor
    · intro he_bdry
      simp only [surf2BdryEdges, Finset.mem_filter] at he_bdry
      obtain ⟨he_edge, hLen1⟩ := he_bdry
      refine ⟨he_edge, ?_⟩
      by_contra hNoSide
      let L_e := P_σ.filter (fun τ => decide (e ⊆ dTriFinset τ))
      have hLe_len1 : L_e.length = 1 := by
        rw [← hFiltLen e]; exact hLen1
      have hLe_nodup : L_e.Nodup := hP_nodup.filter _
      have he_edge' := he_edge
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he_edge'
      obtain ⟨he_card, f₀, hf₀_mem, he_sub₀⟩ := he_edge'
      rcases List.mem_map.mp hf₀_mem with ⟨τ₀, hτ₀_P, rfl⟩
      obtain ⟨u₀, u₁, hu₀₁, rfl⟩ := Finset.card_eq_two.mp he_card
      have hτ₀_carr := ((hPatchMem σ τ₀).mp hτ₀_P).2
      have hpu0_σ : p u₀ ∈ zhSimplexCarrier N₁ (dTriFinset σ) :=
        hτ₀_carr u₀ (he_sub₀ (by simp))
      have hpu1_σ : p u₁ ∈ zhSimplexCarrier N₁ (dTriFinset σ) :=
        hτ₀_carr u₁ (he_sub₀ (by simp))
      have hPosAll3 : ∀ z ∈ dTriFinset σ, 0 < p u₀ z + p u₁ z := by
        intro z hz
        by_contra hle
        have h0_nn : 0 ≤ p u₀ z := hpu0_σ.1 z
        have h1_nn : 0 ≤ p u₁ z := hpu1_σ.1 z
        have hz0 : p u₀ z = 0 := by linarith
        have hz1 : p u₁ z = 0 := by linarith
        have hOther2 : ∃ a ∈ dTriFinset σ, ∃ b ∈ dTriFinset σ,
            a ≠ b ∧ dTriFinset σ ⊆ {z, a, b} := by
          simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · refine ⟨σ.2.1, by simp [dTriFinset], σ.2.2, by simp [dTriFinset], hσ23, ?_⟩
            intro w hw; exact hw
          · refine ⟨σ.2.2, by simp [dTriFinset], σ.1, by simp [dTriFinset], hσ31, ?_⟩
            intro w hw
            simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
            rcases hw with rfl | rfl | rfl
            · right; right; rfl
            · left; rfl
            · right; left; rfl
          · refine ⟨σ.1, by simp [dTriFinset], σ.2.1, by simp [dTriFinset], hσ12, ?_⟩
            intro w hw
            simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
            rcases hw with rfl | rfl | rfl
            · right; left; rfl
            · right; right; rfl
            · left; rfl
        obtain ⟨a, ha_σ, b, hb_σ, hab_ne, hSub_zab⟩ := hOther2
        apply hNoSide
        refine ⟨a, ha_σ, b, hb_σ, hab_ne, fun u hu => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · refine ⟨hpu0_σ.1, hpu0_σ.2.1, fun i hi => ?_⟩
          by_cases hiz : i = z
          · subst hiz; exact hz0
          · refine hpu0_σ.2.2 i (fun hi_σ => ?_)
            have hmem3 := hSub_zab hi_σ
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem3
            rcases hmem3 with rfl | rfl | rfl
            · exact hiz rfl
            · exact hi (by simp)
            · exact hi (by simp)
        · refine ⟨hpu1_σ.1, hpu1_σ.2.1, fun i hi => ?_⟩
          by_cases hiz : i = z
          · subst hiz; exact hz1
          · refine hpu1_σ.2.2 i (fun hi_σ => ?_)
            have hmem3 := hSub_zab hi_σ
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem3
            rcases hmem3 with rfl | rfl | rfl
            · exact hiz rfl
            · exact hi (by simp)
            · exact hi (by simp)
      have hNotInBdry2 : ∀ d : Fin N₂ × Fin N₂,
          (d = (u₀, u₁) ∨ d = (u₁, u₀)) → d ∉ bdryDir₂ := by
        intro d hd hmem_b2
        have hTwoSupp : ∃ x y : Fin N₁,
            p u₀ ∈ zhSimplexCarrier N₁ {x, y} ∧ p u₁ ∈ zhSimplexCarrier N₁ {x, y} := by
          have hPair : ∃ x y : Fin N₁,
              p d.1 ∈ zhSimplexCarrier N₁ {x, y} ∧ p d.2 ∈ zhSimplexCarrier N₁ {x, y} := by
            rcases List.mem_append.mp hmem_b2 with hp | hm
            · obtain ⟨e_p, _, h1, h2⟩ := hConj3 d hp
              exact ⟨e_p.1, e_p.2, h1, h2⟩
            · rcases List.mem_map.mp hm with ⟨d', hd'_mem, rfl⟩
              obtain ⟨e_m, _, h1, h2⟩ := hConj2 d' hd'_mem
              exact ⟨e_m.1, e_m.2, h2, h1⟩
          obtain ⟨x, y, hd1, hd2⟩ := hPair
          rcases hd with rfl | rfl
          · exact ⟨x, y, hd1, hd2⟩
          · exact ⟨x, y, hd2, hd1⟩
        obtain ⟨x, y, hx0, hx1⟩ := hTwoSupp
        have hSub_xy : dTriFinset σ ⊆ ({x, y} : Finset (Fin N₁)) := by
          intro z hz
          by_contra hz_not
          have := hx0.2.2 z hz_not
          have := hx1.2.2 z hz_not
          have := hPosAll3 z hz
          linarith
        have hCard_le : (dTriFinset σ).card ≤ 2 :=
          le_trans (Finset.card_le_card hSub_xy)
            (le_trans (Finset.card_insert_le x {y}) (by simp))
        omega
      have hτ₀_mem2 : τ₀ ∈ tris₂ := hSub_P.subset hτ₀_P
      have hBothDir2 : (u₀, u₁) ∈ combDirEdges tris₂ ∧ (u₁, u₀) ∈ combDirEdges tris₂ := by
        rcases hMemTriDir τ₀ u₀ u₁ (he_sub₀ (by simp)) (he_sub₀ (by simp)) hu₀₁ with hp | hn
        · have hd1 : (u₀, u₁) ∈ combDirEdges tris₂ := List.mem_flatMap.mpr ⟨τ₀, hτ₀_mem2, hp⟩
          exact ⟨hd1, (hIntDir2_iff (u₀, u₁) hd1).mpr (hNotInBdry2 _ (Or.inl rfl))⟩
        · have hd2 : (u₁, u₀) ∈ combDirEdges tris₂ := List.mem_flatMap.mpr ⟨τ₀, hτ₀_mem2, hn⟩
          exact ⟨(hIntDir2_iff (u₁, u₀) hd2).mpr (hNotInBdry2 _ (Or.inr rfl)), hd2⟩
      rcases List.mem_flatMap.mp hBothDir2.1 with ⟨τ_pos, hτ_pos_mem, hpos_in⟩
      rcases List.mem_flatMap.mp hBothDir2.2 with ⟨τ_neg, hτ_neg_mem, hneg_in⟩
      have hInLe : ∀ τ ∈ tris₂, ({u₀, u₁} : Finset (Fin N₂)) ⊆ dTriFinset τ → τ ∈ L_e := by
        intro τ hτ_mem hsub_u
        obtain ⟨σ', ⟨hσ'_mem, hτ_patch'⟩, _⟩ := hUniq τ hτ_mem
        have hτ_carr' := ((hPatchMem σ' τ).mp hτ_patch').2
        have hSub_σσ' : dTriFinset σ ⊆ dTriFinset σ' := by
          intro z hz
          by_contra hz_not
          have hz0 := (hτ_carr' u₀ (hsub_u (by simp))).2.2 z hz_not
          have hz1 := (hτ_carr' u₁ (hsub_u (by simp))).2.2 z hz_not
          have := hPosAll3 z hz
          linarith
        obtain ⟨h12', h23', h31'⟩ := hTri1_dist σ' hσ'_mem
        have hCard_σ' : (dTriFinset σ').card = 3 :=
          Finset.card_eq_three.mpr ⟨σ'.1, σ'.2.1, σ'.2.2, h12', h31'.symm, h23', rfl⟩
        have hEqFin : dTriFinset σ = dTriFinset σ' :=
          Finset.eq_of_subset_of_card_le hSub_σσ' (by omega)
        have hEq_σ : σ = σ' := hTri1_inj σ hσ σ' hσ'_mem hEqFin
        rw [← hEq_σ] at hτ_patch'
        exact List.mem_filter.mpr ⟨hτ_patch', decide_eq_true hsub_u⟩
      have hPos_Le : τ_pos ∈ L_e :=
        hInLe τ_pos hτ_pos_mem (hDirSubFinset τ_pos u₀ u₁ hpos_in)
      have hNeg_Le : τ_neg ∈ L_e := by
        refine hInLe τ_neg hτ_neg_mem ?_
        rw [Finset.pair_comm u₀ u₁]
        exact hDirSubFinset τ_neg u₁ u₀ hneg_in
      have hPosNeg_ne : τ_pos ≠ τ_neg := by
        intro hEq
        rw [← hEq] at hneg_in
        obtain ⟨t12, t23, t31⟩ := hTri2_dist τ_pos hτ_pos_mem
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hpos_in hneg_in
        rcases hpos_in with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rcases hneg_in with ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩
        · exact hu₀₁ (h1.trans g1.symm)
        · exact t31 (g2.symm.trans h1)
        · exact t23 (h2.symm.trans g1)
        · exact t31 (h2.symm.trans g1)
        · exact hu₀₁ (h1.trans g1.symm)
        · exact t12 (g2.symm.trans h1)
        · exact t23 (g2.symm.trans h1)
        · exact t12 (h2.symm.trans g1)
        · exact hu₀₁ (h1.trans g1.symm)
      have hSubPair : ({τ_pos, τ_neg} : Finset (CombTri N₂)) ⊆ L_e.toFinset := by
        intro τ hτ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hτ
        rcases hτ with rfl | rfl <;> exact List.mem_toFinset.mpr ‹_›
      have hCard2 : 2 ≤ L_e.length := by
        rw [← List.toFinset_card_of_nodup hLe_nodup, ← Finset.card_pair hPosNeg_ne]
        exact Finset.card_le_card hSubPair
      omega
    · rintro ⟨he_edge, a, ha_σ, b, hb_σ, hab_ne, he_ab⟩
      simp only [surf2BdryEdges, Finset.mem_filter]
      refine ⟨he_edge, ?_⟩
      rw [hFiltLen e]
      let L_e := P_σ.filter (fun τ => decide (e ⊆ dTriFinset τ))
      have hLe_nodup : L_e.Nodup := hP_nodup.filter _
      have hOriSide : ∃ a' b' : Fin N₁,
          (a', b') ∈ [(σ.1, σ.2.1), (σ.2.1, σ.2.2), (σ.2.2, σ.1)] ∧
          ({a', b'} : Finset (Fin N₁)) = {a, b} := by
        rcases hMemTriDir σ a b ha_σ hb_σ hab_ne with hp | hn
        · exact ⟨a, b, hp, rfl⟩
        · exact ⟨b, a, hn, Finset.pair_comm b a⟩
      obtain ⟨a', b', hab'_in_σ, hPairEq⟩ := hOriSide
      have hab'_dir : (a', b') ∈ combDirEdges tris_ann :=
        List.mem_flatMap.mpr ⟨σ, hσ, hab'_in_σ⟩
      obtain ⟨ch₀, hCh0_len, hCh0_nodup, _, _, hCh0_step, hCh0_mem, hCh0_chord⟩ :=
        hRefChain a' b' (Or.inl hab'_dir)
      have he_F2 : e ∈ surf2Edges N₂ (tris₂.map dTriFinset) := by
        simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he_edge ⊢
        obtain ⟨hcard, f, hf, hsub⟩ := he_edge
        exact ⟨hcard, f, hSub_std.subset hf, hsub⟩
      have he_a'b' : ∀ u ∈ e, p u ∈ zhSimplexCarrier N₁ {a', b'} := by
        intro u hu; rw [hPairEq]; exact he_ab u hu
      obtain ⟨k, hk, he_eq⟩ := hCh0_chord e he_F2 he_a'b'
      let v₀ := ch₀[k]'(Nat.lt_of_succ_lt hk)
      let v₁ := ch₀[k + 1]'hk
      have hv₀₁_ne : v₀ ≠ v₁ := by
        intro hEq
        have hIdx : k = k + 1 := (hCh0_nodup.getElem_inj_iff).mp hEq
        omega
      have hInc := ((hConj1 a' b' (Or.inl hab'_dir) ch₀ hCh0_len hCh0_nodup
        hCh0_step hCh0_mem).2 hab'_dir σ hσ hab'_in_σ)
      obtain ⟨τ_pos, ⟨hτ_pos_P, hτ_pos_sub, hτ_pos_dir⟩, _⟩ := hInc.1 k hk
      have hτ_pos_Le : τ_pos ∈ L_e := by
        refine List.mem_filter.mpr ⟨hτ_pos_P, decide_eq_true ?_⟩
        rw [he_eq]; exact hτ_pos_sub
      have hAllEq : ∀ τ' ∈ L_e, τ' = τ_pos := by
        intro τ' hτ'_Le
        have hτ'_P : τ' ∈ P_σ := (List.mem_filter.mp hτ'_Le).1
        have hτ'_sub : e ⊆ dTriFinset τ' := of_decide_eq_true (List.mem_filter.mp hτ'_Le).2
        rw [he_eq] at hτ'_sub
        have hv₀_ab' : p v₀ ∈ zhSimplexCarrier N₁ {a', b'} :=
          (hCh0_mem v₀).mpr (List.getElem_mem _)
        have hv₁_ab' : p v₁ ∈ zhSimplexCarrier N₁ {a', b'} :=
          (hCh0_mem v₁).mpr (List.getElem_mem _)
        obtain ⟨k', hk', hSetEq, hk'_dir⟩ := hInc.2 τ' hτ'_P
          v₀ (hτ'_sub (by simp [v₀])) v₁ (hτ'_sub (by simp [v₁]))
          hv₀₁_ne hv₀_ab' hv₁_ab'
        have hk_eq : k' = k := by
          have hmem_k' : ch₀[k']'(Nat.lt_of_succ_lt hk') ∈ ({v₀, v₁} : Finset (Fin N₂)) := by
            rw [hSetEq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_k'
          rcases hmem_k' with hEq0 | hEq1
          · exact (hCh0_nodup.getElem_inj_iff).mp hEq0
          · exfalso
            have hk'1 : k' = k + 1 := (hCh0_nodup.getElem_inj_iff).mp hEq1
            have hmem_v0 : v₀ ∈ ({ch₀[k']'(Nat.lt_of_succ_lt hk'), ch₀[k' + 1]'hk'} :
                Finset (Fin N₂)) := by
              rw [← hSetEq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_v0
            rcases hmem_v0 with h0a | h0b
            · exact hv₀₁_ne (h0a.trans hEq1)
            · have hk_eq2 : k = k' + 1 := (hCh0_nodup.getElem_inj_iff).mp h0b
              omega
        have hPairEq_v : (ch₀[k']'(Nat.lt_of_succ_lt hk'), ch₀[k' + 1]'hk') = (v₀, v₁) := by
          ext <;> simp only [hk_eq, v₀, v₁]
        rw [hPairEq_v] at hk'_dir
        exact hDirOwnerUniq tris₂ hDir2_nodup τ' (hSub_P.subset hτ'_P)
          τ_pos (hSub_P.subset hτ_pos_P) (v₀, v₁) hk'_dir hτ_pos_dir
      have hFinSingle : L_e.toFinset = {τ_pos} := by
        ext τ'
        simp only [List.mem_toFinset, Finset.mem_singleton]
        exact ⟨hAllEq τ', fun h => h ▸ hτ_pos_Le⟩
      change L_e.length = 1
      rw [← List.toFinset_card_of_nodup hLe_nodup, hFinSingle, Finset.card_singleton]

  refine ⟨hEdgeMult, hBdryChar, ?_⟩
  let s₀ := σ.1
  let s₁ := σ.2.1
  let s₂ := σ.2.2
  have hs01_dir : (s₀, s₁) ∈ combDirEdges tris_ann := List.mem_flatMap.mpr ⟨σ, hσ, by simp [s₀, s₁]⟩
  have hs12_dir : (s₁, s₂) ∈ combDirEdges tris_ann := List.mem_flatMap.mpr ⟨σ, hσ, by simp [s₁, s₂]⟩
  have hs20_dir : (s₂, s₀) ∈ combDirEdges tris_ann := List.mem_flatMap.mpr ⟨σ, hσ, by simp [s₂, s₀]⟩

  obtain ⟨ch₀₁, hLen01, hNodup01, hZero01, hLast01, hStep01, hMem01, hChord01⟩ :=
    hRefChain s₀ s₁ (Or.inl hs01_dir)
  obtain ⟨ch₁₂, hLen12, hNodup12, hZero12, hLast12, hStep12, hMem12, hChord12⟩ :=
    hRefChain s₁ s₂ (Or.inl hs12_dir)
  obtain ⟨ch₂₀, hLen20, hNodup20, hZero20, hLast20, hStep20, hMem20, hChord20⟩ :=
    hRefChain s₂ s₀ (Or.inl hs20_dir)

  let A := ch₀₁.dropLast
  let B := ch₁₂.dropLast
  let C := ch₂₀.dropLast
  let m₀ := A.length
  let m₁ := B.length
  let m₂ := C.length
  have hm₀_eq : m₀ = ch₀₁.length - 1 := List.length_dropLast
  have hm₁_eq : m₁ = ch₁₂.length - 1 := List.length_dropLast
  have hm₂_eq : m₂ = ch₂₀.length - 1 := List.length_dropLast
  have hm₀_ge1 : 1 ≤ m₀ := by omega
  have hm₁_ge1 : 1 ≤ m₁ := by omega
  have hm₂_ge1 : 1 ≤ m₂ := by omega

  let cyc : List (Fin N₂) := (A ++ B) ++ C
  have hCycLen : cyc.length = (m₀ + m₁) + m₂ := by
    simp only [cyc, List.length_append, m₀, m₁, m₂]
  have hCycLen3 : 3 ≤ cyc.length := by omega
  have hCycPos : 0 < cyc.length := by omega

  have hJunc01_12 : ch₀₁[m₀]'(by omega) = ch₁₂[0]'(by omega) := by
    refine hCornerInj s₁ _ _ ?_ (hZero12 (by omega))
    dsimp only [p]
    have hGet : ch₀₁[m₀]'(by omega) = ch₀₁[ch₀₁.length - 1]'(by omega) := by simp only [hm₀_eq]
    rw [hGet]; exact hLast01 (by omega)

  have hJunc12_20 : ch₁₂[m₁]'(by omega) = ch₂₀[0]'(by omega) := by
    refine hCornerInj s₂ _ _ ?_ (hZero20 (by omega))
    dsimp only [p]
    have hGet : ch₁₂[m₁]'(by omega) = ch₁₂[ch₁₂.length - 1]'(by omega) := by simp only [hm₁_eq]
    rw [hGet]; exact hLast12 (by omega)

  have hJunc20_01 : ch₂₀[m₂]'(by omega) = ch₀₁[0]'(by omega) := by
    refine hCornerInj s₀ _ _ ?_ (hZero01 (by omega))
    dsimp only [p]
    have hGet : ch₂₀[m₂]'(by omega) = ch₂₀[ch₂₀.length - 1]'(by omega) := by simp only [hm₂_eq]
    rw [hGet]; exact hLast20 (by omega)

  have hDropLastChar : ∀ (a b : Fin N₁) (ch : List (Fin N₂)),
      a ≠ b → 2 ≤ ch.length → ch.Nodup →
      (∀ hL : ch.length - 1 < ch.length, p (ch[ch.length - 1]'hL) = Pi.single b 1) →
      (∀ u : Fin N₂, p u ∈ zhSimplexCarrier N₁ {a, b} ↔ u ∈ ch) →
      ∀ u : Fin N₂, u ∈ ch.dropLast ↔ (p u ∈ zhSimplexCarrier N₁ {a, b} ∧ 0 < p u a) := by
    intro a b ch hab hLen hNod hLast hMem u
    have hne : ch ≠ [] := by intro h; simp [h] at hLen
    let u_last := ch[ch.length - 1]'(by omega)
    have hSplit : ch.dropLast ++ [u_last] = ch := by
      dsimp only [u_last]
      rw [← List.getLast_eq_getElem hne]
      exact List.dropLast_append_getLast hne
    have hNodApp : (ch.dropLast ++ [u_last]).Nodup := by
      rwa [hSplit]
    obtain ⟨_, _, hDisjLast⟩ := List.nodup_append.mp hNodApp
    have hMemSplit : u ∈ ch ↔ u ∈ ch.dropLast ∨ u = u_last := by
      constructor
      · intro h
        rw [← hSplit, List.mem_append, List.mem_singleton] at h
        exact h
      · intro h
        rw [← hSplit, List.mem_append, List.mem_singleton]
        exact h
    constructor
    · intro hu_dl
      have hu_ch : u ∈ ch := hMemSplit.mpr (Or.inl hu_dl)
      have hu_ab : p u ∈ zhSimplexCarrier N₁ {a, b} := (hMem u).mpr hu_ch
      have hu_ne : u ≠ u_last := hDisjLast u hu_dl u_last (List.mem_singleton_self _)
      refine ⟨hu_ab, ?_⟩
      rcases lt_or_eq_of_le (hu_ab.1 a) with hpos | hzero
      · exact hpos
      · exfalso
        have hp_eq := hZeroEqSingle a b hab (p u) hu_ab hzero.symm
        exact hu_ne (hCornerInj b u u_last hp_eq (hLast (by omega)))
    · rintro ⟨hu_ab, hpos_a⟩
      have hu_ch : u ∈ ch := (hMem u).mp hu_ab
      rcases hMemSplit.mp hu_ch with hu_dl | rfl
      · exact hu_dl
      · exfalso
        have hEval := hLast (by omega)
        have hZero : p u_last a = 0 := by rw [hEval, Pi.single_eq_of_ne hab]
        linarith

  have hCharA := hDropLastChar s₀ s₁ ch₀₁ hσ12 hLen01 hNodup01 hLast01 hMem01
  have hCharB := hDropLastChar s₁ s₂ ch₁₂ hσ23 hLen12 hNodup12 hLast12 hMem12
  have hCharC := hDropLastChar s₂ s₀ ch₂₀ hσ31 hLen20 hNodup20 hLast20 hMem20

  have hCycNodup : cyc.Nodup := by
    have hNodA : A.Nodup := (List.dropLast_sublist ch₀₁).nodup hNodup01
    have hNodB : B.Nodup := (List.dropLast_sublist ch₁₂).nodup hNodup12
    have hNodC : C.Nodup := (List.dropLast_sublist ch₂₀).nodup hNodup20
    have hDisjAB : List.Disjoint A B := by
      intro u huA huB
      have hA := (hCharA u).mp huA
      have hB := (hCharB u).mp huB
      have hs0_zero : p u s₀ = 0 := hB.1.2.2 s₀ (by simp [s₀, s₁, s₂, hσ12, hσ31.symm])
      linarith [hA.2]
    have hNodAB : (A ++ B).Nodup := hNodA.append hNodB hDisjAB
    refine hNodAB.append hNodC ?_
    intro u huAB huC
    have hC := (hCharC u).mp huC
    rcases List.mem_append.mp huAB with huA | huB
    · have hA := (hCharA u).mp huA
      have hs2_zero : p u s₂ = 0 := hA.1.2.2 s₂ (by simp [s₀, s₁, s₂, hσ31, hσ23.symm])
      linarith [hC.2]
    · have hB := (hCharB u).mp huB
      have hs1_zero : p u s₁ = 0 := hC.1.2.2 s₁ (by simp [s₀, s₁, s₂, hσ23, hσ12.symm])
      linarith [hB.2]

  have hGetA : ∀ (i : ℕ) (hi : i < m₀),
      cyc[i]'(by omega) = ch₀₁[i]'(by omega) := by
    intro i hi
    have h1 : cyc[i]'(by omega) = (A ++ B)[i]'(by simp [List.length_append]; omega) :=
      List.getElem_append_left (by simp [List.length_append]; omega)
    have h2 : (A ++ B)[i]'(by simp [List.length_append]; omega) = A[i]'hi :=
      List.getElem_append_left hi
    rw [h1, h2]
    exact List.getElem_dropLast hi

  have hGetB : ∀ (j : ℕ) (hj : j < m₁),
      cyc[m₀ + j]'(by omega) = ch₁₂[j]'(by omega) := by
    intro j hj
    have h1 : cyc[m₀ + j]'(by omega) =
        (A ++ B)[m₀ + j]'(by simp [List.length_append]; omega) :=
      List.getElem_append_left (by simp [List.length_append]; omega)
    have h2 : (A ++ B)[m₀ + j]'(by simp [List.length_append]; omega) =
        B[m₀ + j - A.length]'(by dsimp only [m₀]; omega) :=
      List.getElem_append_right (by dsimp only [m₀]; omega)
    rw [h1, h2, List.getElem_dropLast]
    have hIdx : m₀ + j - A.length = j := by dsimp only [m₀]; omega
    simp only [hIdx]

  have hGetC : ∀ (r : ℕ) (hr : r < m₂),
      cyc[(m₀ + m₁) + r]'(by omega) = ch₂₀[r]'(by omega) := by
    intro r hr
    have h1 : cyc[(m₀ + m₁) + r]'(by omega) =
        C[(m₀ + m₁) + r - (A ++ B).length]'(by simp [List.length_append]; omega) :=
      List.getElem_append_right (by simp [List.length_append]; omega)
    have h2 : C[(m₀ + m₁) + r - (A ++ B).length]'(by simp [List.length_append]; omega) =
        ch₂₀[(m₀ + m₁) + r - (A ++ B).length]'(by simp [List.length_append]; omega) :=
      List.getElem_dropLast _
    rw [h1, h2]
    have hIdx : (m₀ + m₁) + r - (A ++ B).length = r := by
      simp [List.length_append, m₀, m₁]
    simp only [hIdx]

  have hCycStep01 : ∀ (j : ℕ) (hj : j < m₀),
      cyc[j]'(by omega) = ch₀₁[j]'(by omega) ∧
      cyc[(j + 1) % cyc.length]'(Nat.mod_lt _ hCycPos) = ch₀₁[j + 1]'(by omega) := by
    intro j hj
    refine ⟨hGetA j hj, ?_⟩
    have hMod : (j + 1) % cyc.length = j + 1 := Nat.mod_eq_of_lt (by omega)
    have hNext : cyc[(j + 1) % cyc.length]'(Nat.mod_lt _ hCycPos) = cyc[j + 1]'(by omega) := by
      simp only [hMod]
    rw [hNext]
    by_cases hj1 : j + 1 < m₀
    · exact hGetA (j + 1) hj1
    · have hj_eq : j + 1 = m₀ := by omega
      have hG1 : cyc[j + 1]'(by omega) = cyc[m₀ + 0]'(by omega) := by
        have hIdx : j + 1 = m₀ + 0 := by omega
        simp only [hIdx]
      have hG2 : ch₀₁[j + 1]'(by omega) = ch₀₁[m₀]'(by omega) := by simp only [hj_eq]
      rw [hG1, hGetB 0 hm₁_ge1, hG2, hJunc01_12]

  have hCycStep12 : ∀ (j : ℕ) (hj : j < m₁),
      cyc[m₀ + j]'(by omega) = ch₁₂[j]'(by omega) ∧
      cyc[(m₀ + j + 1) % cyc.length]'(Nat.mod_lt _ hCycPos) = ch₁₂[j + 1]'(by omega) := by
    intro j hj
    refine ⟨hGetB j hj, ?_⟩
    have hMod : (m₀ + j + 1) % cyc.length = m₀ + (j + 1) := by
      have hEq : m₀ + j + 1 = m₀ + (j + 1) := by omega
      rw [hEq]
      exact Nat.mod_eq_of_lt (by omega)
    have hNext : cyc[(m₀ + j + 1) % cyc.length]'(Nat.mod_lt _ hCycPos) =
        cyc[m₀ + (j + 1)]'(by omega) := by
      simp only [hMod]
    rw [hNext]
    by_cases hj1 : j + 1 < m₁
    · exact hGetB (j + 1) hj1
    · have hj_eq : j + 1 = m₁ := by omega
      have hG1 : cyc[m₀ + (j + 1)]'(by omega) = cyc[(m₀ + m₁) + 0]'(by omega) := by
        have hIdx : m₀ + (j + 1) = (m₀ + m₁) + 0 := by omega
        simp only [hIdx]
      have hG2 : ch₁₂[j + 1]'(by omega) = ch₁₂[m₁]'(by omega) := by simp only [hj_eq]
      rw [hG1, hGetC 0 hm₂_ge1, hG2, hJunc12_20]

  have hCycStep20 : ∀ (r : ℕ) (hr : r < m₂),
      cyc[(m₀ + m₁) + r]'(by omega) = ch₂₀[r]'(by omega) ∧
      cyc[((m₀ + m₁) + r + 1) % cyc.length]'(Nat.mod_lt _ hCycPos) =
        ch₂₀[r + 1]'(by omega) := by
    intro r hr
    refine ⟨hGetC r hr, ?_⟩
    by_cases hr1 : r + 1 < m₂
    · have hMod : ((m₀ + m₁) + r + 1) % cyc.length = (m₀ + m₁) + (r + 1) := by
        have hEq : (m₀ + m₁) + r + 1 = (m₀ + m₁) + (r + 1) := by omega
        rw [hEq]
        exact Nat.mod_eq_of_lt (by omega)
      have hNext : cyc[((m₀ + m₁) + r + 1) % cyc.length]'(Nat.mod_lt _ hCycPos) =
          cyc[(m₀ + m₁) + (r + 1)]'(by omega) := by
        simp only [hMod]
      rw [hNext]
      exact hGetC (r + 1) hr1
    · have hr_eq : r + 1 = m₂ := by omega
      have hWrap : ((m₀ + m₁) + r + 1) % cyc.length = 0 := by
        have hEqLen : (m₀ + m₁) + r + 1 = cyc.length := by omega
        rw [hEqLen, Nat.mod_self]
      have hNext : cyc[((m₀ + m₁) + r + 1) % cyc.length]'(Nat.mod_lt _ hCycPos) =
          cyc[0]'hCycPos := by
        simp only [hWrap]
      have hG2 : ch₂₀[r + 1]'(by omega) = ch₂₀[m₂]'(by omega) := by simp only [hr_eq]
      rw [hNext, hGetA 0 hm₀_ge1, hG2, hJunc20_01]

  have hChainStepIsBdry : ∀ (a b : Fin N₁) (ch : List (Fin N₂)),
      (a, b) ∈ [(σ.1, σ.2.1), (σ.2.1, σ.2.2), (σ.2.2, σ.1)] →
      2 ≤ ch.length → ch.Nodup →
      (∀ k : ℕ, ∀ hk : k + 1 < ch.length,
        p (ch[k]'(Nat.lt_of_succ_lt hk)) b < p (ch[k + 1]'hk) b ∧
        ((a, b) ∈ combDirEdges tris_ann →
          (ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk) ∈ combDirEdges tris₂)) →
      (∀ u : Fin N₂, p u ∈ zhSimplexCarrier N₁ {a, b} ↔ u ∈ ch) →
      ∀ j : ℕ, ∀ hj : j + 1 < ch.length,
        ({ch[j]'(Nat.lt_of_succ_lt hj), ch[j + 1]'hj} : Finset (Fin N₂)) ∈
          surf2BdryEdges N₂ P_std := by
    intro a b ch hab_σ hLen hNod hStep hMem j hj
    have hab_dir : (a, b) ∈ combDirEdges tris_ann := List.mem_flatMap.mpr ⟨σ, hσ, hab_σ⟩
    have hab_ne : a ≠ b := hDirNe tris_ann hTri1_dist a b hab_dir
    obtain ⟨τ, ⟨hτ_P, hτ_sub, _⟩, _⟩ :=
      ((hConj1 a b (Or.inl hab_dir) ch hLen hNod hStep hMem).2 hab_dir σ hσ hab_σ).1 j hj
    let u₀ := ch[j]'(Nat.lt_of_succ_lt hj)
    let u₁ := ch[j + 1]'hj
    have hu₀₁_ne : u₀ ≠ u₁ := by
      intro hEq
      have hIdx : j = j + 1 := (hNod.getElem_inj_iff).mp hEq
      omega
    have he_edge : ({u₀, u₁} : Finset (Fin N₂)) ∈ surf2Edges N₂ P_std := by
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Finset.card_pair hu₀₁_ne, dTriFinset τ, List.mem_map_of_mem hτ_P, hτ_sub⟩
    have hab_sub := hDirSubFinset σ a b hab_σ
    refine (hBdryChar {u₀, u₁}).mpr ⟨he_edge, a, hab_sub (by simp), b, hab_sub (by simp),
      hab_ne, fun u hu => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact (hMem u₀).mpr (List.getElem_mem _)
    · exact (hMem u₁).mpr (List.getElem_mem _)

  have hBdryEnum : ∀ e : Finset (Fin N₂),
      e ∈ surf2BdryEdges N₂ P_std ↔
        ∃ k : Fin cyc.length,
          e = {cyc[k.val]'k.isLt,
               cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} := by
    intro e
    constructor
    · intro he_bdry
      obtain ⟨he_edge, a, ha_σ, b, hb_σ, hab_ne, he_ab⟩ := (hBdryChar e).mp he_bdry
      have he_F2 : e ∈ surf2Edges N₂ (tris₂.map dTriFinset) := by
        simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he_edge ⊢
        obtain ⟨hcard, f, hf, hsub⟩ := he_edge
        exact ⟨hcard, f, hSub_std.subset hf, hsub⟩
      have hSide3 : ({a, b} : Finset (Fin N₁)) = {s₀, s₁} ∨
          ({a, b} : Finset (Fin N₁)) = {s₁, s₂} ∨
          ({a, b} : Finset (Fin N₁)) = {s₂, s₀} := by
        rcases hMemTriDir σ a b ha_σ hb_σ hab_ne with hp | hn
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
          rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · left; rfl
          · right; left; rfl
          · right; right; rfl
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hn
          rcases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · left; exact Finset.pair_comm s₁ s₀
          · right; left; exact Finset.pair_comm s₂ s₁
          · right; right; exact Finset.pair_comm s₀ s₂
      rcases hSide3 with h01 | h12 | h20
      · obtain ⟨j, hj1, rfl⟩ := hChord01 e he_F2 (fun u hu => h01 ▸ he_ab u hu)
        obtain ⟨hEq1, hEq2⟩ := hCycStep01 j (by omega)
        exact ⟨⟨j, by omega⟩, by rw [hEq1, hEq2]⟩
      · obtain ⟨j, hj1, rfl⟩ := hChord12 e he_F2 (fun u hu => h12 ▸ he_ab u hu)
        obtain ⟨hEq1, hEq2⟩ := hCycStep12 j (by omega)
        exact ⟨⟨m₀ + j, by omega⟩, by rw [hEq1, hEq2]⟩
      · obtain ⟨r, hr1, rfl⟩ := hChord20 e he_F2 (fun u hu => h20 ▸ he_ab u hu)
        obtain ⟨hEq1, hEq2⟩ := hCycStep20 r (by omega)
        exact ⟨⟨(m₀ + m₁) + r, by omega⟩, by rw [hEq1, hEq2]⟩
    · rintro ⟨k, rfl⟩
      by_cases hk0 : k.val < m₀
      · obtain ⟨hEq1, hEq2⟩ := hCycStep01 k.val hk0
        rw [hEq1, hEq2]
        exact hChainStepIsBdry s₀ s₁ ch₀₁ (by simp [s₀, s₁])
          hLen01 hNodup01 hStep01 hMem01 k.val (by omega)
      · by_cases hk1 : k.val < m₀ + m₁
        · let j := k.val - m₀
          have hj_m1 : j < m₁ := by omega
          have hk_eq : k.val = m₀ + j := by omega
          have hG0 : cyc[k.val]'k.isLt = cyc[m₀ + j]'(by omega) := by simp only [hk_eq]
          have hG1 : cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
              cyc[(m₀ + j + 1) % cyc.length]'(Nat.mod_lt _ hCycPos) := by simp only [hk_eq]
          obtain ⟨hEq1, hEq2⟩ := hCycStep12 j hj_m1
          rw [hG0, hG1, hEq1, hEq2]
          exact hChainStepIsBdry s₁ s₂ ch₁₂ (by simp [s₁, s₂])
            hLen12 hNodup12 hStep12 hMem12 j (by omega)
        · let r := k.val - (m₀ + m₁)
          have hr_m2 : r < m₂ := by
            have := k.isLt; omega
          have hk_eq : k.val = (m₀ + m₁) + r := by omega
          have hG0 : cyc[k.val]'k.isLt = cyc[(m₀ + m₁) + r]'(by omega) := by simp only [hk_eq]
          have hG1 : cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
              cyc[((m₀ + m₁) + r + 1) % cyc.length]'(Nat.mod_lt _ hCycPos) := by
            simp only [hk_eq]
          obtain ⟨hEq1, hEq2⟩ := hCycStep20 r hr_m2
          rw [hG0, hG1, hEq1, hEq2]
          exact hChainStepIsBdry s₂ s₀ ch₂₀ (by simp [s₂, s₀])
            hLen20 hNodup20 hStep20 hMem20 r (by omega)

  have hCycWalk : IsBdryCycleWalk2 N₂ P_std cyc := by
    refine ⟨hCycLen3, hCycNodup, fun v => ?_, fun k => (hBdryEnum _).mpr ⟨k, rfl⟩⟩
    constructor
    · intro hv
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
      exact ⟨{cyc[k]'hk, cyc[(k + 1) % cyc.length]'(Nat.mod_lt _ hCycPos)},
        (hBdryEnum _).mpr ⟨⟨k, hk⟩, rfl⟩, Finset.mem_insert_self _ _⟩
    · rintro ⟨e, he_bdry, hv_e⟩
      obtain ⟨k, rfl⟩ := (hBdryEnum e).mp he_bdry
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv_e
      rcases hv_e with rfl | rfl <;> exact List.getElem_mem _

  have hu0_wit : ∃ u0 ∈ cyc, ι_surf (Pi.single u0 1) = Pi.single σ.1 1 := by
    refine ⟨cyc[0]'hCycPos, List.getElem_mem _, ?_⟩
    rw [hGetA 0 hm₀_ge1]
    exact hZero01 (by omega)

  have hu1_wit : ∃ u1 ∈ cyc, ι_surf (Pi.single u1 1) = Pi.single σ.2.1 1 := by
    refine ⟨cyc[m₀ + 0]'(by omega), List.getElem_mem _, ?_⟩
    rw [hGetB 0 hm₁_ge1]
    exact hZero12 (by omega)

  have hCycVertIff : ∀ v ∈ surf2Verts N₂ P_std,
      v ∈ cyc ↔ ∃ x ∈ dTriFinset σ, ι_surf (Pi.single v 1) x = 0 := by
    intro v hv_verts
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hv_verts
    obtain ⟨f, hf_std, hv_f⟩ := hv_verts
    rcases List.mem_map.mp hf_std with ⟨τ, hτ_P, rfl⟩
    have hpv_σ : p v ∈ zhSimplexCarrier N₁ (dTriFinset σ) :=
      ((hPatchMem σ τ).mp hτ_P).2 v hv_f
    have hsum_v := hSumTri σ ⟨hσ12, hσ23, hσ31⟩ (p v) hpv_σ
    constructor
    · intro hv_cyc
      simp only [cyc, List.mem_append] at hv_cyc
      rcases hv_cyc with (hvA | hvB) | hvC
      · exact ⟨s₂, by simp [dTriFinset, s₂],
          ((hCharA v).mp hvA).1.2.2 s₂ (by simp [s₀, s₁, s₂, hσ31, hσ23.symm])⟩
      · exact ⟨s₀, by simp [dTriFinset, s₀],
          ((hCharB v).mp hvB).1.2.2 s₀ (by simp [s₀, s₁, s₂, hσ12, hσ31.symm])⟩
      · exact ⟨s₁, by simp [dTriFinset, s₁],
          ((hCharC v).mp hvC).1.2.2 s₁ (by simp [s₀, s₁, s₂, hσ23, hσ12.symm])⟩
    · rintro ⟨x, hx_σ, hpv_x0⟩
      change p v x = 0 at hpv_x0
      simp only [cyc, List.mem_append]
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hx_σ
      rcases hx_σ with rfl | rfl | rfl
      · rcases lt_or_eq_of_le (hpv_σ.1 s₁) with hs1_pos | hs1_zero
        · left; right
          refine (hCharB v).mpr ⟨⟨hpv_σ.1, hpv_σ.2.1, fun i hi => ?_⟩, hs1_pos⟩
          by_cases hi0 : i = s₀
          · subst hi0; exact hpv_x0
          · refine hpv_σ.2.2 i (fun hi_σ => ?_)
            simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hi_σ
            rcases hi_σ with rfl | rfl | rfl
            · exact hi0 rfl
            · exact hi (by simp [s₁])
            · exact hi (by simp [s₂])
        · right
          have hs2_pos : 0 < p v s₂ := by dsimp only [s₀, s₁, s₂] at *; linarith [hs1_zero]
          refine (hCharC v).mpr ⟨⟨hpv_σ.1, hpv_σ.2.1, fun i hi => ?_⟩, hs2_pos⟩
          by_cases hi1 : i = s₁
          · subst hi1; exact hs1_zero.symm
          · refine hpv_σ.2.2 i (fun hi_σ => ?_)
            simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hi_σ
            rcases hi_σ with rfl | rfl | rfl
            · exact hi (by simp [s₀])
            · exact hi1 rfl
            · exact hi (by simp [s₂])
      · rcases lt_or_eq_of_le (hpv_σ.1 s₂) with hs2_pos | hs2_zero
        · right
          refine (hCharC v).mpr ⟨⟨hpv_σ.1, hpv_σ.2.1, fun i hi => ?_⟩, hs2_pos⟩
          by_cases hi1 : i = s₁
          · subst hi1; exact hpv_x0
          · refine hpv_σ.2.2 i (fun hi_σ => ?_)
            simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hi_σ
            rcases hi_σ with rfl | rfl | rfl
            · exact hi (by simp [s₀])
            · exact hi1 rfl
            · exact hi (by simp [s₂])
        · left; left
          have hs0_pos : 0 < p v s₀ := by dsimp only [s₀, s₁, s₂] at *; linarith [hs2_zero]
          refine (hCharA v).mpr ⟨⟨hpv_σ.1, hpv_σ.2.1, fun i hi => ?_⟩, hs0_pos⟩
          by_cases hi2 : i = s₂
          · subst hi2; exact hs2_zero.symm
          · refine hpv_σ.2.2 i (fun hi_σ => ?_)
            simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hi_σ
            rcases hi_σ with rfl | rfl | rfl
            · exact hi (by simp [s₀])
            · exact hi (by simp [s₁])
            · exact hi2 rfl
      · rcases lt_or_eq_of_le (hpv_σ.1 s₀) with hs0_pos | hs0_zero
        · left; left
          refine (hCharA v).mpr ⟨⟨hpv_σ.1, hpv_σ.2.1, fun i hi => ?_⟩, hs0_pos⟩
          by_cases hi2 : i = s₂
          · subst hi2; exact hpv_x0
          · refine hpv_σ.2.2 i (fun hi_σ => ?_)
            simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hi_σ
            rcases hi_σ with rfl | rfl | rfl
            · exact hi (by simp [s₀])
            · exact hi (by simp [s₁])
            · exact hi2 rfl
        · left; right
          have hs1_pos : 0 < p v s₁ := by dsimp only [s₀, s₁, s₂] at *; linarith [hs0_zero]
          refine (hCharB v).mpr ⟨⟨hpv_σ.1, hpv_σ.2.1, fun i hi => ?_⟩, hs1_pos⟩
          by_cases hi0 : i = s₀
          · subst hi0; exact hs0_zero.symm
          · refine hpv_σ.2.2 i (fun hi_σ => ?_)
            simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hi_σ
            rcases hi_σ with rfl | rfl | rfl
            · exact hi0 rfl
            · exact hi (by simp [s₁])
            · exact hi (by simp [s₂])

  exact ⟨cyc, hCycWalk, hBdryEnum, hu0_wit, hu1_wit, hCycVertIff⟩

