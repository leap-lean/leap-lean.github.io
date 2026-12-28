import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part78

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem trimmed_hemisphere_open_complements_preconnected : ∀ (K : List (R3 × R3 × R3)) (Q : R3) (W_γ : List R3) (S₁_open S₂_open : Set R3)
      (u_lo u_hi : Fin W_γ.length → R3) (δ : ℝ) (z_cut : Fin W_γ.length → ℝ),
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
      0 < δ →
      (∀ v ∈ surfVertFinset K, v ≠ Q → 4 * δ ≤ |v 2 - Q 2|) →
      (∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt = Q → z_cut k = Q 2) →
      (∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q → z_cut k ∈ Set.Ioo (Q 2 - δ) (Q 2 + δ)) →
      let wL := wLiftAtZ Q W_γ u_lo u_hi
      let V_γ_cut := List.ofFn (fun k : Fin W_γ.length => wL k (z_cut k))
      let U₁_cut := collarU1Trim K Q W_γ S₁_open u_lo u_hi z_cut
      let U₂_cut := collarU2Trim K Q W_γ S₁_open u_lo u_hi z_cut
      (surfCarrier U₁_cut \ plEdgeUnion V_γ_cut).Nonempty ∧
      IsPreconnected (surfCarrier U₁_cut \ plEdgeUnion V_γ_cut) ∧
      (surfCarrier U₂_cut \ plEdgeUnion V_γ_cut).Nonempty ∧
      IsPreconnected (surfCarrier U₂_cut \ plEdgeUnion V_γ_cut) :=
by
  classical
  have hull_perm01 (a b c : R3) : surfTriHull (a, b, c) = surfTriHull (b, a, c) := by
    unfold surfTriHull surfTriVerts
    exact congrArg (convexHull ℝ) (by ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
  have hull_perm12 (a b c : R3) : surfTriHull (a, b, c) = surfTriHull (a, c, b) := by
    unfold surfTriHull surfTriVerts
    exact congrArg (convexHull ℝ) (by ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
  have hull_perm02 (a b c : R3) : surfTriHull (a, b, c) = surfTriHull (c, b, a) := by
    unfold surfTriHull surfTriVerts
    exact congrArg (convexHull ℝ) (by ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
  have hull_rot (a b c : R3) : surfTriHull (a, b, c) = surfTriHull (b, c, a) := by
    unfold surfTriHull surfTriVerts
    exact congrArg (convexHull ℝ) (by ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
  have hCar1 : ∀ T : R3 × R3 × R3, surfCarrier [T] = surfTriHull T := by
    intro T; ext x; simp [surfCarrier]
  have hCar2 : ∀ T₁ T₂ : R3 × R3 × R3, surfCarrier [T₁, T₂] = surfTriHull T₁ ∪ surfTriHull T₂ := by
    intro T₁ T₂; ext x; simp [surfCarrier]
  have hHullClosed : ∀ T : R3 × R3 × R3, IsClosed (surfTriHull T) :=
    fun T => (Set.Finite.isCompact_convexHull ℝ (({T.1, T.2.1, T.2.2} : Set R3).toFinite)).isClosed
  have hCarrierClosed : ∀ L : List (R3 × R3 × R3), IsClosed (surfCarrier L) := by
    intro L
    induction L with
    | nil =>
        have hEmpty : surfCarrier [] = ∅ := by simp [surfCarrier]
        rw [hEmpty]; exact isClosed_empty
    | cons T rest ih =>
        have hCons : surfCarrier (T :: rest) = surfTriHull T ∪ surfCarrier rest := by
          ext x; simp [surfCarrier]
        rw [hCons]; exact (hHullClosed T).union ih
  have hProjSeg : ∀ a b : R3, projXY '' segment ℝ a b = segment ℝ (projXY a) (projXY b) := by
    intro a b
    ext p
    simp only [Set.mem_image, segment_eq_image₂]
    constructor
    · rintro ⟨y, ⟨⟨α, β⟩, hαβ, rfl⟩, rfl⟩
      refine ⟨(α, β), hαβ, ?_⟩
      ext <;> simp [projXY, PiLp.add_apply, PiLp.smul_apply]
    · rintro ⟨⟨α, β⟩, hαβ, rfl⟩
      refine ⟨α • a + β • b, ⟨(α, β), hαβ, rfl⟩, ?_⟩
      ext <;> simp [projXY, PiLp.add_apply, PiLp.smul_apply]
  have hCard3VertsEq : ∀ (T : R3 × R3 × R3) (v₀ v₁ v₂ : R3),
      v₀ ≠ v₁ → v₀ ≠ v₂ → v₁ ≠ v₂ →
      v₀ ∈ surfTriVerts T → v₁ ∈ surfTriVerts T → v₂ ∈ surfTriVerts T →
      surfTriVerts T = {v₀, v₁, v₂} := by
    intro T v₀ v₁ v₂ h01 h02 h12 hv0 hv1 hv2
    let A : Finset R3 := {v₀, v₁, v₂}
    let B : Finset R3 := {T.1, T.2.1, T.2.2}
    have hSub : A ⊆ B := by
      intro x hx
      simp only [A, B, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl
      · simpa [surfTriVerts] using hv0
      · simpa [surfTriVerts] using hv1
      · simpa [surfTriVerts] using hv2
    have hCardA : A.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
          Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
    have hCardB : B.card ≤ 3 :=
      le_trans (Finset.card_insert_le _ _)
        (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
    have hEqF : A = B := Finset.eq_of_subset_of_card_le hSub (by omega)
    ext x
    have hx := congrArg (x ∈ ·) hEqF
    simpa [A, B, surfTriVerts] using hx.symm

  have preconn_transfer {ι : Type} [Fintype ι] {α : Type} [TopologicalSpace α]
      (C₀ C₁ : ι → Set α) (B₀ B₁ : Set α)
      (hS₀_pre : IsPreconnected (⋃ i : ι, (C₀ i \ B₀)))
      (hC₀_closed : ∀ i : ι, IsClosed (C₀ i))
      (hP₀_ne : ∀ i : ι, (C₀ i \ B₀).Nonempty)
      (hP₁_pre : ∀ i : ι, IsPreconnected (C₁ i \ B₁))
      (hAdj : ∀ i j : ι, ((C₀ i \ B₀) ∩ (C₀ j \ B₀)).Nonempty →
        ((C₁ i \ B₁) ∩ (C₁ j \ B₁)).Nonempty) :
      IsPreconnected (⋃ i : ι, (C₁ i \ B₁)) := by
    intro U V hU hV hSub hSU hSV
    by_contra hDisjUV
    rw [Set.not_nonempty_iff_eq_empty] at hDisjUV
    have hPieceUV : ∀ i : ι, C₁ i \ B₁ ⊆ U ∨ C₁ i \ B₁ ⊆ V := by
      intro i
      by_cases hiV : ((C₁ i \ B₁) ∩ V).Nonempty
      · right
        intro x hx
        by_contra hxV
        have hxU : x ∈ U := (hSub (Set.mem_iUnion.mpr ⟨i, hx⟩)).resolve_right hxV
        have hInter := (hP₁_pre i) U V hU hV
          (fun y hy => hSub (Set.mem_iUnion.mpr ⟨i, hy⟩)) ⟨x, hx, hxU⟩ hiV
        rcases hInter with ⟨z, hzP, hzUV⟩
        have hzEmpty : z ∈ (⋃ j : ι, C₁ j \ B₁) ∩ (U ∩ V) :=
          ⟨Set.mem_iUnion.mpr ⟨i, hzP⟩, hzUV⟩
        rw [hDisjUV] at hzEmpty
        exact hzEmpty
      · left
        intro x hx
        refine (hSub (Set.mem_iUnion.mpr ⟨i, hx⟩)).resolve_right ?_
        intro hxV
        exact hiV ⟨x, hx, hxV⟩
    let I_U : Set ι := {i : ι | C₁ i \ B₁ ⊆ U}
    let I_V : Set ι := {i : ι | ¬ (C₁ i \ B₁ ⊆ U)}
    have hIV_sub : ∀ j ∈ I_V, C₁ j \ B₁ ⊆ V := fun j hj => (hPieceUV j).resolve_left hj
    rcases hSU with ⟨xU, hxU_S, hxU_U⟩
    rcases Set.mem_iUnion.mp hxU_S with ⟨iU, hxU_P⟩
    have hiU_in : iU ∈ I_U := by
      rcases hPieceUV iU with hSubU | hSubV
      · exact hSubU
      · exfalso
        have hMem : xU ∈ (⋃ j : ι, C₁ j \ B₁) ∩ (U ∩ V) :=
          ⟨hxU_S, hxU_U, hSubV hxU_P⟩
        rw [hDisjUV] at hMem
        exact hMem
    rcases hSV with ⟨xV, hxV_S, hxV_V⟩
    rcases Set.mem_iUnion.mp hxV_S with ⟨iV, hxV_P⟩
    have hiV_in : iV ∈ I_V := by
      intro hSubU
      have hMem : xV ∈ (⋃ j : ι, C₁ j \ B₁) ∩ (U ∩ V) :=
        ⟨hxV_S, hSubU hxV_P, hxV_V⟩
      rw [hDisjUV] at hMem
      exact hMem
    let F_U : Set α := ⋃ i ∈ I_U, C₀ i
    let F_V : Set α := ⋃ j ∈ I_V, C₀ j
    have hFU_closed : IsClosed F_U := I_U.toFinite.isClosed_biUnion fun i _ => hC₀_closed i
    have hFV_closed : IsClosed F_V := I_V.toFinite.isClosed_biUnion fun j _ => hC₀_closed j
    let S₀ := ⋃ i : ι, (C₀ i \ B₀)
    have hS₀_cov : S₀ ⊆ F_U ∪ F_V := by
      intro y hy
      rcases Set.mem_iUnion.mp hy with ⟨i, hyP⟩
      by_cases hi : i ∈ I_U
      · exact Or.inl (Set.mem_biUnion hi hyP.1)
      · exact Or.inr (Set.mem_biUnion hi hyP.1)
    have hS₀_inter_empty : S₀ ∩ (F_U ∩ F_V) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro y ⟨hyS₀, hyFU, hyFV⟩
      rcases Set.mem_iUnion.mp hyS₀ with ⟨_, _, hyNotB₀⟩
      rcases Set.mem_iUnion₂.mp hyFU with ⟨i, hi, hyCi⟩
      rcases Set.mem_iUnion₂.mp hyFV with ⟨j, hj, hyCj⟩
      obtain ⟨w, hw_i, hw_j⟩ := hAdj i j ⟨y, ⟨hyCi, hyNotB₀⟩, ⟨hyCj, hyNotB₀⟩⟩
      have hwU : w ∈ U := hi hw_i
      have hwV : w ∈ V := hIV_sub j hj hw_j
      have hwMem : w ∈ (⋃ r : ι, C₁ r \ B₁) ∩ (U ∩ V) :=
        ⟨Set.mem_iUnion.mpr ⟨i, hw_i⟩, hwU, hwV⟩
      rw [hDisjUV] at hwMem
      exact hwMem
    have hSplit := (isPreconnected_iff_subset_of_disjoint_closed.mp hS₀_pre)
      F_U F_V hFU_closed hFV_closed hS₀_cov hS₀_inter_empty
    rcases hSplit with hSubFU | hSubFV
    · obtain ⟨y, hyP⟩ := hP₀_ne iV
      have hyS₀ : y ∈ S₀ := Set.mem_iUnion.mpr ⟨iV, hyP⟩
      have hyFV : y ∈ F_V := Set.mem_biUnion hiV_in hyP.1
      have hyMem : y ∈ S₀ ∩ (F_U ∩ F_V) := ⟨hyS₀, hSubFU hyS₀, hyFV⟩
      rw [hS₀_inter_empty] at hyMem
      exact hyMem
    · obtain ⟨y, hyP⟩ := hP₀_ne iU
      have hyS₀ : y ∈ S₀ := Set.mem_iUnion.mpr ⟨iU, hyP⟩
      have hyFU : y ∈ F_U := Set.mem_biUnion hiU_in hyP.1
      have hyMem : y ∈ S₀ ∩ (F_U ∩ F_V) := ⟨hyS₀, hyFU, hSubFV hyS₀⟩
      rw [hS₀_inter_empty] at hyMem
      exact hyMem

  have bary3_iff (T : R3 × R3 × R3) (x : R3) :
      x ∈ surfTriHull T ↔
        ∃ a₀ a₁ a₂ : ℝ, 0 ≤ a₀ ∧ 0 ≤ a₁ ∧ 0 ≤ a₂ ∧ a₀ + a₁ + a₂ = 1 ∧
          x = a₀ • T.1 + a₁ • T.2.1 + a₂ • T.2.2 := by
    let B : Set R3 := {y | ∃ a₀ a₁ a₂ : ℝ, 0 ≤ a₀ ∧ 0 ≤ a₁ ∧ 0 ≤ a₂ ∧ a₀ + a₁ + a₂ = 1 ∧
      y = a₀ • T.1 + a₁ • T.2.1 + a₂ • T.2.2}
    have hSub : surfTriVerts T ⊆ B := by
      rintro v (rfl | rfl | rfl)
      · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    have hConv : Convex ℝ B := by
      rintro x₁ ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, has, rfl⟩
        x₂ ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hbs, rfl⟩ α β hα hβ hαβ
      refine ⟨α * a₀ + β * b₀, α * a₁ + β * b₁, α * a₂ + β * b₂,
        by positivity, by positivity, by positivity, by nlinarith, ?_⟩
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    constructor
    · exact fun hx => convexHull_min hSub hConv hx
    · rintro ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, has, rfl⟩
      have hC := convex_convexHull ℝ (surfTriVerts T)
      have hv₀ : T.1 ∈ surfTriHull T := subset_convexHull ℝ _ (Or.inl rfl)
      have hv₁ : T.2.1 ∈ surfTriHull T := subset_convexHull ℝ _ (Or.inr (Or.inl rfl))
      have hv₂ : T.2.2 ∈ surfTriHull T := subset_convexHull ℝ _ (Or.inr (Or.inr rfl))
      by_cases h12 : a₁ + a₂ = 0
      · have ha₁0 : a₁ = 0 := by linarith
        have ha₂0 : a₂ = 0 := by linarith
        have ha₀1 : a₀ = 1 := by linarith
        rw [ha₀1, ha₁0, ha₂0]
        simpa using hv₀
      · have h12_pos : 0 < a₁ + a₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
        let q : R3 := (a₁ / (a₁ + a₂)) • T.2.1 + (a₂ / (a₁ + a₂)) • T.2.2
        have hq : q ∈ surfTriHull T :=
          hC hv₁ hv₂ (div_nonneg ha₁ (le_of_lt h12_pos)) (div_nonneg ha₂ (le_of_lt h12_pos))
            (by field_simp [h12])
        have hComb : a₀ • T.1 + (a₁ + a₂) • q ∈ surfTriHull T :=
          hC hv₀ hq ha₀ (le_of_lt h12_pos) (by linarith)
        have hEq : a₀ • T.1 + a₁ • T.2.1 + a₂ • T.2.2 = a₀ • T.1 + (a₁ + a₂) • q := by
          dsimp only [q]
          ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp [h12]; ring
        rwa [hEq]

  have bary_unique_of_not_collinear (T : R3 × R3 × R3)
      (hNC : ¬ Collinear ℝ (surfTriVerts T))
      {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
      (ha : a₀ + a₁ + a₂ = 1) (hb : b₀ + b₁ + b₂ = 1)
      (hEq : a₀ • T.1 + a₁ • T.2.1 + a₂ • T.2.2 = b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2) :
      a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ := by
    have hd₁ : a₁ = b₁ := by
      by_contra hne
      have hd : a₁ - b₁ ≠ 0 := sub_ne_zero.mpr hne
      let r : ℝ := -(a₂ - b₂) / (a₁ - b₁)
      have hT21 : T.2.1 = AffineMap.lineMap T.1 T.2.2 r := by
        rw [AffineMap.lineMap_apply_module]
        dsimp only [r]
        ext i
        have hi := congrArg (fun v : R3 => v i) hEq
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
        field_simp [hd]
        linear_combination hi - (T.1 i) * (ha - hb)
      have hMem : T.2.1 ∈ affineSpan ℝ ({T.1, T.2.2} : Set R3) := by
        rw [hT21]
        exact AffineMap.lineMap_mem_affineSpan_pair r T.1 T.2.2
      have hCol := collinear_insert_of_mem_affineSpan_pair hMem
      have hSet : ({T.2.1, T.1, T.2.2} : Set R3) = surfTriVerts T := by
        ext z; simp [surfTriVerts]; tauto
      rw [hSet] at hCol
      exact hNC hCol
    have hd₂ : a₂ = b₂ := by
      by_contra hne
      have hd : a₂ - b₂ ≠ 0 := sub_ne_zero.mpr hne
      let r : ℝ := -(a₁ - b₁) / (a₂ - b₂)
      have hT22 : T.2.2 = AffineMap.lineMap T.1 T.2.1 r := by
        rw [AffineMap.lineMap_apply_module]
        dsimp only [r]
        ext i
        have hi := congrArg (fun v : R3 => v i) hEq
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
        field_simp [hd]
        linear_combination hi - (T.1 i) * (ha - hb)
      have hMem : T.2.2 ∈ affineSpan ℝ ({T.1, T.2.1} : Set R3) := by
        rw [hT22]
        exact AffineMap.lineMap_mem_affineSpan_pair r T.1 T.2.1
      have hCol := collinear_insert_of_mem_affineSpan_pair hMem
      have hSet : ({T.2.2, T.1, T.2.1} : Set R3) = surfTriVerts T := by
        ext z; simp [surfTriVerts]; tauto
      rw [hSet] at hCol
      exact hNC hCol
    exact ⟨by linarith, hd₁, hd₂⟩

  let UniqueBary (T : R3 × R3 × R3) : Prop :=
    ∀ a₀ a₁ a₂ b₀ b₁ b₂ : ℝ,
      a₀ + a₁ + a₂ = 1 → b₀ + b₁ + b₂ = 1 →
      a₀ • T.1 + a₁ • T.2.1 + a₂ • T.2.2 = b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2 →
      a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂

  have uniqueBary_rot (p₀ p₁ p₂ : R3) (h : UniqueBary (p₀, p₁, p₂)) :
      UniqueBary (p₁, p₂, p₀) := by
    intro a₀ a₁ a₂ b₀ b₁ b₂ ha hb hEq
    have h' : a₂ • p₀ + a₀ • p₁ + a₁ • p₂ = b₂ • p₀ + b₀ • p₁ + b₁ • p₂ := by
      calc a₂ • p₀ + a₀ • p₁ + a₁ • p₂
          = a₀ • p₁ + a₁ • p₂ + a₂ • p₀ := by abel
        _ = b₀ • p₁ + b₁ • p₂ + b₂ • p₀ := hEq
        _ = b₂ • p₀ + b₀ • p₁ + b₁ • p₂ := by abel
    obtain ⟨h2, h0, h1⟩ := h a₂ a₀ a₁ b₂ b₀ b₁ (by linarith) (by linarith) h'
    exact ⟨h0, h1, h2⟩

  have pos_weight_mem_of_uniqueBary (T : R3 × R3 × R3) (hU : UniqueBary T)
      {S : Set R3} (hS : S ⊆ surfTriVerts T)
      {a₀ a₁ a₂ : ℝ} (hasum : a₀ + a₁ + a₂ = 1)
      (hx : a₀ • T.1 + a₁ • T.2.1 + a₂ • T.2.2 ∈ convexHull ℝ S) :
      (0 < a₀ → T.1 ∈ S) ∧ (0 < a₁ → T.2.1 ∈ S) ∧ (0 < a₂ → T.2.2 ∈ S) := by
    have hFirst : ∀ (p₀ p₁ p₂ : R3), UniqueBary (p₀, p₁, p₂) →
        S ⊆ ({p₀, p₁, p₂} : Set R3) →
        ∀ c₀ c₁ c₂ : ℝ, c₀ + c₁ + c₂ = 1 →
        c₀ • p₀ + c₁ • p₁ + c₂ • p₂ ∈ convexHull ℝ S →
        0 < c₀ → p₀ ∈ S := by
      intro p₀ p₁ p₂ hUp hSp c₀ c₁ c₂ hcs hx_in hc₀
      by_contra hp₀
      have hSub2 : S ⊆ ({p₁, p₂} : Set R3) := by
        intro z hz
        rcases hSp hz with rfl | h12
        · exact False.elim (hp₀ hz)
        · exact h12
      have hx_seg : c₀ • p₀ + c₁ • p₁ + c₂ • p₂ ∈ segment ℝ p₁ p₂ := by
        rw [← convexHull_pair]
        exact convexHull_mono hSub2 hx_in
      rw [segment_eq_image₂] at hx_seg
      rcases hx_seg with ⟨⟨d₁, d₂⟩, ⟨_, _, hdsum⟩, hEq⟩
      dsimp only at hdsum hEq
      have hEq' : c₀ • p₀ + c₁ • p₁ + c₂ • p₂ = (0 : ℝ) • p₀ + d₁ • p₁ + d₂ • p₂ := by
        rw [zero_smul, zero_add]
        exact hEq.symm
      have hc0_eq := (hUp c₀ c₁ c₂ 0 d₁ d₂ hcs (by linarith) hEq').1
      linarith
    refine ⟨hFirst T.1 T.2.1 T.2.2 hU hS a₀ a₁ a₂ hasum hx, ?_, ?_⟩
    · refine hFirst T.2.1 T.2.2 T.1 (uniqueBary_rot T.1 T.2.1 T.2.2 hU)
        (fun z hz => by have := hS hz; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at this ⊢; tauto)
        a₁ a₂ a₀ (by linarith) ?_
      have hEq : a₁ • T.2.1 + a₂ • T.2.2 + a₀ • T.1 = a₀ • T.1 + a₁ • T.2.1 + a₂ • T.2.2 := by abel
      rwa [hEq]
    · refine hFirst T.2.2 T.1 T.2.1
        (uniqueBary_rot T.2.1 T.2.2 T.1 (uniqueBary_rot T.1 T.2.1 T.2.2 hU))
        (fun z hz => by have := hS hz; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at this ⊢; tauto)
        a₂ a₀ a₁ (by linarith) ?_
      have hEq : a₂ • T.2.2 + a₀ • T.1 + a₁ • T.2.1 = a₀ • T.1 + a₁ • T.2.1 + a₂ • T.2.2 := by abel
      rwa [hEq]

  have punctured_vert_props (p₀ p₁ p₂ : R3) (hU : UniqueBary (p₀, p₁, p₂)) :
      Convex ℝ (surfTriHull (p₀, p₁, p₂) \ {p₀}) ∧
      p₁ ∈ surfTriHull (p₀, p₁, p₂) \ {p₀} ∧
      p₂ ∈ surfTriHull (p₀, p₁, p₂) \ {p₀} ∧
      ((1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • p₁ + (1 / 3 : ℝ) • p₂) ∈ surfTriHull (p₀, p₁, p₂) \ {p₀} := by
    have hChar : surfTriHull (p₀, p₁, p₂) \ {p₀} =
        {x : R3 | ∃ a₀ a₁ a₂ : ℝ, 0 ≤ a₀ ∧ 0 ≤ a₁ ∧ 0 ≤ a₂ ∧ 0 < a₁ + a₂ ∧
          a₀ + a₁ + a₂ = 1 ∧ x = a₀ • p₀ + a₁ • p₁ + a₂ • p₂} := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, bary3_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, has, rfl⟩, hne⟩
        refine ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, ?_, has, rfl⟩
        by_contra hle
        have ha₁0 : a₁ = 0 := by linarith
        have ha₂0 : a₂ = 0 := by linarith
        have ha₀1 : a₀ = 1 := by linarith
        apply hne
        rw [ha₀1, ha₁0, ha₂0]
        simp
      · rintro ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hpos, has, rfl⟩
        refine ⟨⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, has, rfl⟩, ?_⟩
        intro hEq
        have hEq' : a₀ • p₀ + a₁ • p₁ + a₂ • p₂ = (1 : ℝ) • p₀ + (0 : ℝ) • p₁ + (0 : ℝ) • p₂ := by
          simpa using hEq
        obtain ⟨_, h1, h2⟩ := hU a₀ a₁ a₂ 1 0 0 has (by norm_num) hEq'
        linarith
    rw [hChar]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro x₁ ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hpa, has, rfl⟩
        x₂ ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hpb, hbs, rfl⟩ α β hα hβ hαβ
      have hpos : 0 < (α * a₁ + β * b₁) + (α * a₂ + β * b₂) := by
        by_cases hα0 : 0 < α
        · have : 0 < α * (a₁ + a₂) := mul_pos hα0 hpa
          have : 0 ≤ β * (b₁ + b₂) := mul_nonneg hβ (le_of_lt hpb)
          linarith
        · have hβpos : 0 < β := by linarith
          have : 0 ≤ α * (a₁ + a₂) := mul_nonneg hα (le_of_lt hpa)
          have : 0 < β * (b₁ + b₂) := mul_pos hβpos hpb
          linarith
      refine ⟨α * a₀ + β * b₀, α * a₁ + β * b₁, α * a₂ + β * b₂,
        by positivity, by positivity, by positivity, hpos, by nlinarith, ?_⟩
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · exact ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩

  have punctured_edge_props (p₀ p₁ p₂ : R3) (hU : UniqueBary (p₀, p₁, p₂)) :
      Convex ℝ (surfTriHull (p₀, p₁, p₂) \ segment ℝ p₀ p₁) ∧
      p₂ ∈ surfTriHull (p₀, p₁, p₂) \ segment ℝ p₀ p₁ := by
    have hChar : surfTriHull (p₀, p₁, p₂) \ segment ℝ p₀ p₁ =
        {x : R3 | ∃ a₀ a₁ a₂ : ℝ, 0 ≤ a₀ ∧ 0 ≤ a₁ ∧ 0 < a₂ ∧
          a₀ + a₁ + a₂ = 1 ∧ x = a₀ • p₀ + a₁ • p₁ + a₂ • p₂} := by
      ext x
      simp only [Set.mem_sdiff, bary3_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, has, rfl⟩, hnotSeg⟩
        refine ⟨a₀, a₁, a₂, ha₀, ha₁, ?_, has, rfl⟩
        rcases lt_or_eq_of_le ha₂ with hpos | rfl
        · exact hpos
        · exfalso
          apply hnotSeg
          rw [segment_eq_image₂]
          exact ⟨(a₀, a₁), ⟨ha₀, ha₁, by linarith⟩, by simp⟩
      · rintro ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, has, rfl⟩
        refine ⟨⟨a₀, a₁, a₂, ha₀, ha₁, le_of_lt ha₂, has, rfl⟩, ?_⟩
        rw [segment_eq_image₂]
        rintro ⟨⟨b₀, b₁⟩, ⟨_, _, hbs⟩, hEq⟩
        dsimp only at hbs hEq
        have hEq' : a₀ • p₀ + a₁ • p₁ + a₂ • p₂ = b₀ • p₀ + b₁ • p₁ + (0 : ℝ) • p₂ := by
          simpa using hEq.symm
        have ha₂0 := (hU a₀ a₁ a₂ b₀ b₁ 0 has (by linarith) hEq').2.2
        linarith
    rw [hChar]
    refine ⟨?_, ?_⟩
    · rintro x₁ ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, has, rfl⟩
        x₂ ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hbs, rfl⟩ α β hα hβ hαβ
      have hpos : 0 < α * a₂ + β * b₂ := by
        by_cases hα0 : 0 < α
        · linarith [mul_pos hα0 ha₂, mul_nonneg hβ (le_of_lt hb₂)]
        · have hβ0 : 0 < β := by linarith
          linarith [mul_nonneg hα (le_of_lt ha₂), mul_pos hβ0 hb₂]
      refine ⟨α * a₀ + β * b₀, α * a₁ + β * b₁, α * a₂ + β * b₂,
        by positivity, by positivity, hpos, by nlinarith, ?_⟩
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩

  have one_edge_template (p₀ p₁ p₂ : R3) (hU : UniqueBary (p₀, p₁, p₂))
      {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
      let q := (1 - s) • p₁ + s • p₂
      surfTriHull (p₀, p₁, q) ⊆ surfTriHull (p₀, p₁, p₂) ∧
      surfTriHull (p₀, q, p₂) ⊆ surfTriHull (p₀, p₁, p₂) ∧
      surfTriHull (p₀, p₁, p₂) ⊆ surfTriHull (p₀, p₁, q) ∪ surfTriHull (p₀, q, p₂) ∧
      IsPreconnected (surfTriHull (p₀, p₁, q) \ segment ℝ p₀ q) ∧
      p₁ ∈ surfTriHull (p₀, p₁, q) \ segment ℝ p₀ q ∧
      IsPreconnected (surfTriHull (p₀, q, p₂) \ segment ℝ p₀ q) ∧
      p₂ ∈ surfTriHull (p₀, q, p₂) \ segment ℝ p₀ q := by
    intro q
    have hs0 : 0 < s := hs.1
    have hs1 : 0 < 1 - s := by linarith [hs.2]
    have hq_mem : q ∈ surfTriHull (p₀, p₁, p₂) := by
      rw [bary3_iff]
      exact ⟨0, 1 - s, s, le_rfl, le_of_lt hs1, le_of_lt hs0, by ring, by simp [q]⟩
    have hSub1 : surfTriHull (p₀, p₁, q) ⊆ surfTriHull (p₀, p₁, p₂) := by
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      rintro v (rfl | rfl | rfl)
      · exact subset_convexHull ℝ _ (Or.inl rfl)
      · exact subset_convexHull ℝ _ (Or.inr (Or.inl rfl))
      · exact hq_mem
    have hSub2 : surfTriHull (p₀, q, p₂) ⊆ surfTriHull (p₀, p₁, p₂) := by
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      rintro v (rfl | rfl | rfl)
      · exact subset_convexHull ℝ _ (Or.inl rfl)
      · exact hq_mem
      · exact subset_convexHull ℝ _ (Or.inr (Or.inr rfl))
    have hCov : surfTriHull (p₀, p₁, p₂) ⊆ surfTriHull (p₀, p₁, q) ∪ surfTriHull (p₀, q, p₂) := by
      intro x hx
      rw [bary3_iff] at hx
      rcases hx with ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, has, rfl⟩
      by_cases hle : a₂ ≤ s * (a₁ + a₂)
      · left
        rw [bary3_iff]
        refine ⟨a₀, a₁ + a₂ - a₂ / s, a₂ / s, ha₀, ?_, div_nonneg ha₂ (le_of_lt hs0), by linarith, ?_⟩
        · rw [sub_nonneg, div_le_iff₀ hs0]
          linarith
        · dsimp only [q]
          ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp [ne_of_gt hs0]; ring
      · right
        rw [bary3_iff]
        have hgt : s * (a₁ + a₂) ≤ a₂ := le_of_not_ge hle
        refine ⟨a₀, a₁ / (1 - s), a₁ + a₂ - a₁ / (1 - s), ha₀,
          div_nonneg ha₁ (le_of_lt hs1), ?_, by linarith, ?_⟩
        · rw [sub_nonneg, div_le_iff₀ hs1]
          linarith
        · dsimp only [q]
          ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp [ne_of_gt hs1]; ring
    have hU1 : UniqueBary (p₀, q, p₁) := by
      intro a₀ a₁ a₂ b₀ b₁ b₂ ha hb hEq
      have hEq' : a₀ • p₀ + (a₁ * (1 - s) + a₂) • p₁ + (a₁ * s) • p₂ =
          b₀ • p₀ + (b₁ * (1 - s) + b₂) • p₁ + (b₁ * s) • p₂ := by
        dsimp only [q] at hEq
        ext i
        have hi := congrArg (fun v : R3 => v i) hEq
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
        linarith
      obtain ⟨h0, h12, h2⟩ := hU _ _ _ _ _ _ (by nlinarith) (by nlinarith) hEq'
      have h1 : a₁ = b₁ := mul_right_cancel₀ (ne_of_gt hs0) h2
      exact ⟨h0, h1, by nlinarith⟩
    have hU2 : UniqueBary (p₀, q, p₂) := by
      intro a₀ a₁ a₂ b₀ b₁ b₂ ha hb hEq
      have hEq' : a₀ • p₀ + (a₁ * (1 - s)) • p₁ + (a₁ * s + a₂) • p₂ =
          b₀ • p₀ + (b₁ * (1 - s)) • p₁ + (b₁ * s + b₂) • p₂ := by
        dsimp only [q] at hEq
        ext i
        have hi := congrArg (fun v : R3 => v i) hEq
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
        linarith
      obtain ⟨h0, h1, h12⟩ := hU _ _ _ _ _ _ (by nlinarith) (by nlinarith) hEq'
      have h1' : a₁ = b₁ := mul_right_cancel₀ (ne_of_gt hs1) h1
      exact ⟨h0, h1', by nlinarith⟩
    have hHullSwap : surfTriHull (p₀, p₁, q) = surfTriHull (p₀, q, p₁) := hull_perm12 p₀ p₁ q
    obtain ⟨hConv1, hp1_mem⟩ := punctured_edge_props p₀ q p₁ hU1
    obtain ⟨hConv2, hp2_mem⟩ := punctured_edge_props p₀ q p₂ hU2
    rw [← hHullSwap] at hConv1 hp1_mem
    exact ⟨hSub1, hSub2, hCov, hConv1.isPreconnected, hp1_mem, hConv2.isPreconnected, hp2_mem⟩

  have two_edge_template (p₀ p₁ p₂ : R3) (hU : UniqueBary (p₀, p₁, p₂))
      {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Set.Ioo (0 : ℝ) 1) (hs₂ : s₂ ∈ Set.Ioo (0 : ℝ) 1) :
      let q₁ := (1 - s₁) • p₀ + s₁ • p₁
      let q₂ := (1 - s₂) • p₀ + s₂ • p₂
      let S_apex := surfTriHull (p₀, q₁, q₂)
      let S_trap := surfTriHull (q₁, p₁, p₂) ∪ surfTriHull (q₁, p₂, q₂)
      S_apex ⊆ surfTriHull (p₀, p₁, p₂) ∧
      S_trap ⊆ surfTriHull (p₀, p₁, p₂) ∧
      surfTriHull (p₀, p₁, p₂) ⊆ S_apex ∪ S_trap ∧
      IsPreconnected (S_apex \ segment ℝ q₁ q₂) ∧
      p₀ ∈ S_apex \ segment ℝ q₁ q₂ ∧
      IsPreconnected (S_trap \ segment ℝ q₁ q₂) ∧
      p₁ ∈ S_trap \ segment ℝ q₁ q₂ ∧
      p₂ ∈ S_trap \ segment ℝ q₁ q₂ := by
    intro q₁ q₂ S_apex S_trap
    have hs₁0 : 0 < s₁ := hs₁.1
    have hs₁1 : 0 < 1 - s₁ := by linarith [hs₁.2]
    have hs₂0 : 0 < s₂ := hs₂.1
    have hs₂1 : 0 < 1 - s₂ := by linarith [hs₂.2]
    have hq₁_mem : q₁ ∈ surfTriHull (p₀, p₁, p₂) := by
      rw [bary3_iff]
      exact ⟨1 - s₁, s₁, 0, le_of_lt hs₁1, le_of_lt hs₁0, le_rfl, by ring, by simp [q₁]⟩
    have hq₂_mem : q₂ ∈ surfTriHull (p₀, p₁, p₂) := by
      rw [bary3_iff]
      exact ⟨1 - s₂, 0, s₂, le_of_lt hs₂1, le_rfl, le_of_lt hs₂0, by ring, by simp [q₂]⟩
    have hp₀_mem : p₀ ∈ surfTriHull (p₀, p₁, p₂) := subset_convexHull ℝ _ (Or.inl rfl)
    have hp₁_mem : p₁ ∈ surfTriHull (p₀, p₁, p₂) := subset_convexHull ℝ _ (Or.inr (Or.inl rfl))
    have hp₂_mem : p₂ ∈ surfTriHull (p₀, p₁, p₂) := subset_convexHull ℝ _ (Or.inr (Or.inr rfl))
    have hSubApex : S_apex ⊆ surfTriHull (p₀, p₁, p₂) := by
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      rintro v (rfl | rfl | rfl) <;> assumption
    have hSubTrap1 : surfTriHull (q₁, p₁, p₂) ⊆ surfTriHull (p₀, p₁, p₂) := by
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      rintro v (rfl | rfl | rfl) <;> assumption
    have hSubTrap2 : surfTriHull (q₁, p₂, q₂) ⊆ surfTriHull (p₀, p₁, p₂) := by
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      rintro v (rfl | rfl | rfl) <;> assumption
    have hSubTrap : S_trap ⊆ surfTriHull (p₀, p₁, p₂) := Set.union_subset hSubTrap1 hSubTrap2
    have hCov : surfTriHull (p₀, p₁, p₂) ⊆ S_apex ∪ S_trap := by
      intro x hx
      rw [bary3_iff] at hx
      rcases hx with ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, has, rfl⟩
      by_cases hG1 : a₁ / s₁ + a₂ / s₂ ≤ 1
      · left
        rw [bary3_iff]
        refine ⟨1 - a₁ / s₁ - a₂ / s₂, a₁ / s₁, a₂ / s₂, by linarith,
          div_nonneg ha₁ (le_of_lt hs₁0), div_nonneg ha₂ (le_of_lt hs₂0), by ring, ?_⟩
        dsimp only [q₁, q₂]
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have h0 : a₀ = 1 - a₁ - a₂ := by linarith
        rw [h0]; field_simp [ne_of_gt hs₁0, ne_of_gt hs₂0]; ring
      · right
        have hG1_ge : 1 ≤ a₁ / s₁ + a₂ / s₂ := le_of_not_ge hG1
        by_cases hG2 : a₁ / s₁ + a₂ ≤ 1
        · right
          rw [bary3_iff]
          let c₀ : ℝ := a₁ / s₁
          let c₁ : ℝ := (s₂ * (a₁ / s₁ - 1) + a₂) / (1 - s₂)
          let c₂ : ℝ := (1 - a₁ / s₁ - a₂) / (1 - s₂)
          have hc₁_nn : 0 ≤ c₁ := by
            dsimp only [c₁]
            refine div_nonneg ?_ (le_of_lt hs₂1)
            have hmul : s₂ ≤ s₂ * (a₁ / s₁ + a₂ / s₂) := le_mul_of_one_le_right (le_of_lt hs₂0) hG1_ge
            rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hs₂0)] at hmul
            linarith
          have hc₂_nn : 0 ≤ c₂ := div_nonneg (by linarith) (le_of_lt hs₂1)
          refine ⟨c₀, c₁, c₂, div_nonneg ha₁ (le_of_lt hs₁0), hc₁_nn, hc₂_nn, ?_, ?_⟩
          · dsimp only [c₀, c₁, c₂]; field_simp [ne_of_gt hs₂1]; ring
          · dsimp only [c₀, c₁, c₂, q₁, q₂]
            ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            have h0 : a₀ = 1 - a₁ - a₂ := by linarith
            rw [h0]; field_simp [ne_of_gt hs₁0, ne_of_gt hs₂1]; ring
        · left
          have hG2_ge : 1 ≤ a₁ / s₁ + a₂ := le_of_not_ge hG2
          rw [bary3_iff]
          let d₀ : ℝ := a₀ / (1 - s₁)
          let d₁ : ℝ := (a₁ - s₁ * (1 - a₂)) / (1 - s₁)
          let d₂ : ℝ := a₂
          have hd₁_nn : 0 ≤ d₁ := by
            dsimp only [d₁]
            refine div_nonneg ?_ (le_of_lt hs₁1)
            have hmul : s₁ ≤ s₁ * (a₁ / s₁ + a₂) := le_mul_of_one_le_right (le_of_lt hs₁0) hG2_ge
            rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hs₁0)] at hmul
            linarith
          refine ⟨d₀, d₁, d₂, div_nonneg ha₀ (le_of_lt hs₁1), hd₁_nn, ha₂, ?_, ?_⟩
          · dsimp only [d₀, d₁, d₂]
            have h0 : a₀ = 1 - a₁ - a₂ := by linarith
            rw [h0]; field_simp [ne_of_gt hs₁1]; ring
          · dsimp only [d₀, d₁, d₂, q₁]
            ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            have h0 : a₀ = 1 - a₁ - a₂ := by linarith
            rw [h0]; field_simp [ne_of_gt hs₁1]; ring
    have hU_apex : UniqueBary (q₁, q₂, p₀) := by
      intro a₀ a₁ a₂ b₀ b₁ b₂ ha hb hEq
      have hEq' : (a₀ * (1 - s₁) + a₁ * (1 - s₂) + a₂) • p₀ + (a₀ * s₁) • p₁ + (a₁ * s₂) • p₂ =
          (b₀ * (1 - s₁) + b₁ * (1 - s₂) + b₂) • p₀ + (b₀ * s₁) • p₁ + (b₁ * s₂) • p₂ := by
        dsimp only [q₁, q₂] at hEq
        ext i
        have hi := congrArg (fun v : R3 => v i) hEq
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
        linarith
      obtain ⟨_, h1, h2⟩ := hU _ _ _ _ _ _ (by nlinarith) (by nlinarith) hEq'
      have ha0 : a₀ = b₀ := mul_right_cancel₀ (ne_of_gt hs₁0) h1
      have ha1 : a₁ = b₁ := mul_right_cancel₀ (ne_of_gt hs₂0) h2
      exact ⟨ha0, ha1, by linarith⟩
    have hHullApex : S_apex = surfTriHull (q₁, q₂, p₀) := hull_rot p₀ q₁ q₂
    obtain ⟨hConvApex, hp₀_apex⟩ := punctured_edge_props q₁ q₂ p₀ hU_apex
    rw [← hHullApex] at hConvApex hp₀_apex

    have hU_t1 : UniqueBary (q₁, p₁, p₂) := by
      intro a₀ a₁ a₂ b₀ b₁ b₂ ha hb hEq
      have hEq' : (a₀ * (1 - s₁)) • p₀ + (a₀ * s₁ + a₁) • p₁ + a₂ • p₂ =
          (b₀ * (1 - s₁)) • p₀ + (b₀ * s₁ + b₁) • p₁ + b₂ • p₂ := by
        dsimp only [q₁] at hEq
        ext i
        have hi := congrArg (fun v : R3 => v i) hEq
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
        linarith
      obtain ⟨h0, h1, h2⟩ := hU _ _ _ _ _ _ (by nlinarith) (by nlinarith) hEq'
      have ha0 : a₀ = b₀ := mul_right_cancel₀ (ne_of_gt hs₁1) h0
      exact ⟨ha0, by nlinarith, h2⟩

    have hU_t2 : UniqueBary (q₁, q₂, p₂) := by
      intro a₀ a₁ a₂ b₀ b₁ b₂ ha hb hEq
      have hEq' : (a₀ * (1 - s₁) + a₁ * (1 - s₂)) • p₀ + (a₀ * s₁) • p₁ + (a₁ * s₂ + a₂) • p₂ =
          (b₀ * (1 - s₁) + b₁ * (1 - s₂)) • p₀ + (b₀ * s₁) • p₁ + (b₁ * s₂ + b₂) • p₂ := by
        dsimp only [q₁, q₂] at hEq
        ext i
        have hi := congrArg (fun v : R3 => v i) hEq
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
        linarith
      obtain ⟨h0, h1, h2⟩ := hU _ _ _ _ _ _ (by nlinarith) (by nlinarith) hEq'
      have ha0 : a₀ = b₀ := mul_right_cancel₀ (ne_of_gt hs₁0) h1
      have ha1 : a₁ = b₁ := by
        have : a₁ * (1 - s₂) = b₁ * (1 - s₂) := by nlinarith
        exact mul_right_cancel₀ (ne_of_gt hs₂1) this
      exact ⟨ha0, ha1, by nlinarith⟩

    have hDiff_t1 : surfTriHull (q₁, p₁, p₂) \ segment ℝ q₁ q₂ = surfTriHull (q₁, p₁, p₂) \ {q₁} := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_singleton_iff]
      refine and_congr_right fun hx_t1 => not_congr ?_
      constructor
      · intro hx_seg
        rw [bary3_iff] at hx_t1
        rcases hx_t1 with ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, has, rfl⟩
        rw [segment_eq_image₂] at hx_seg
        rcases hx_seg with ⟨⟨l₁, l₂⟩, ⟨hl₁, hl₂, hls⟩, hEq⟩
        dsimp only at hl₁ hl₂ hls hEq
        have hEq' : (l₁ * (1 - s₁) + l₂ * (1 - s₂)) • p₀ + (l₁ * s₁) • p₁ + (l₂ * s₂) • p₂ =
            (a₀ * (1 - s₁)) • p₀ + (a₀ * s₁ + a₁) • p₁ + a₂ • p₂ := by
          dsimp only [q₁, q₂] at hEq ⊢
          ext i
          have hi := congrArg (fun v : R3 => v i) hEq
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
          linarith
        obtain ⟨h0, h1, _⟩ := hU _ _ _ _ _ _ (by nlinarith) (by nlinarith) hEq'
        have ha₀_le : a₀ ≤ l₁ := by
          have : a₀ * s₁ ≤ l₁ * s₁ := by linarith
          exact le_of_mul_le_mul_right this hs₁0
        have hl₂0 : l₂ = 0 := by
          have : a₀ * (1 - s₁) ≤ l₁ * (1 - s₁) := mul_le_mul_of_nonneg_right ha₀_le (le_of_lt hs₁1)
          have : l₂ * (1 - s₂) ≤ 0 := by linarith
          exact le_antisymm (nonpos_of_mul_nonpos_left this hs₂1) hl₂
        have hl₁1 : l₁ = 1 := by linarith
        rw [← hEq, hl₁1, hl₂0]
        simp
      · rintro rfl
        exact left_mem_segment ℝ q₁ q₂

    obtain ⟨hConv_t1, hp₁_t1, hp₂_t1, _⟩ := punctured_vert_props q₁ p₁ p₂ hU_t1
    rw [← hDiff_t1] at hConv_t1 hp₁_t1 hp₂_t1
    have hHull_t2 : surfTriHull (q₁, p₂, q₂) = surfTriHull (q₁, q₂, p₂) := hull_perm12 q₁ p₂ q₂
    obtain ⟨hConv_t2, hp₂_t2⟩ := punctured_edge_props q₁ q₂ p₂ hU_t2
    rw [← hHull_t2] at hConv_t2 hp₂_t2
    have hTrapEq : S_trap \ segment ℝ q₁ q₂ =
        (surfTriHull (q₁, p₁, p₂) \ segment ℝ q₁ q₂) ∪
        (surfTriHull (q₁, p₂, q₂) \ segment ℝ q₁ q₂) := Set.union_sdiff_distrib
    have hPreTrap : IsPreconnected (S_trap \ segment ℝ q₁ q₂) := by
      rw [hTrapEq]
      exact hConv_t1.isPreconnected.union p₂ hp₂_t1 hp₂_t2 hConv_t2.isPreconnected
    exact ⟨hSubApex, hSubTrap, hCov, hConvApex.isPreconnected, hp₀_apex,
      hPreTrap, (hTrapEq.symm ▸ Or.inl hp₁_t1), (hTrapEq.symm ▸ Or.inl hp₂_t1)⟩

  intro K Q W_γ S₁_open S₂_open u_lo u_hi δ z_cut
    hConfK hGenK hSlice hStrad_u hδ_pos hVertSep4 hz_root hz_act
  let wL := wLiftAtZ Q W_γ u_lo u_hi
  let V_γ_cut := List.ofFn (fun k : Fin W_γ.length => wL k (z_cut k))
  let U₁_cut := collarU1Trim K Q W_γ S₁_open u_lo u_hi z_cut
  let U₂_cut := collarU2Trim K Q W_γ S₁_open u_lo u_hi z_cut

  have hDecT : ∀ {P : Prop}, P → @decide P (Classical.propDecidable P) = true :=
    fun h => @decide_eq_true _ (Classical.propDecidable _) h
  have hDecF : ∀ {P : Prop}, ¬ P → @decide P (Classical.propDecidable P) = false :=
    fun h => @decide_eq_false _ (Classical.propDecidable _) h
  have hOfDecT : ∀ {P : Prop}, @decide P (Classical.propDecidable P) = true → P :=
    fun h => @of_decide_eq_true _ (Classical.propDecidable _) h

  rcases hSlice with ⟨hQ_sad, _, hm3, hSimpleP, _, _, hRootOrNoQ, hW_verts, hW_edges,
    hNonSlice_W, hDisj_S, hCarK_diff, _, hS1_pre, _, hS2_pre, hClosed_S1, hClosed_S2⟩

  have hQ_vert : ∀ t ∈ K, Q ∈ surfTriHull t → Q ∈ surfTriVerts t := by
    have hQ_vf : Q ∈ surfVertFinset K := (Finset.mem_filter.mp hQ_sad).1
    simp only [surfVertFinset, List.mem_toFinset, List.mem_flatMap] at hQ_vf
    rcases hQ_vf with ⟨tQ, htQK, hQv_list⟩
    have hQv_tQ : Q ∈ surfTriVerts tQ := by simpa [surfTriVertList, surfTriVerts] using hQv_list
    have hUtQ : UniqueBary tQ := fun a₀ a₁ a₂ b₀ b₁ b₂ ha hb hE =>
      bary_unique_of_not_collinear tQ (hConfK.2.1 tQ htQK) ha hb hE
    intro t htK hQt
    have hQ_inter : Q ∈ convexHull ℝ (surfTriVerts t ∩ surfTriVerts tQ) := by
      rw [← hConfK.2.2.2 t htK tQ htQK]
      exact ⟨hQt, subset_convexHull ℝ _ hQv_tQ⟩
    have hSubS : surfTriVerts t ∩ surfTriVerts tQ ⊆ surfTriVerts tQ := Set.inter_subset_right
    simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hQv_tQ
    rcases hQv_tQ with h1 | h2 | h3
    · have hComb : Q = (1 : ℝ) • tQ.1 + (0 : ℝ) • tQ.2.1 + (0 : ℝ) • tQ.2.2 := by
        rw [h1, one_smul, zero_smul, zero_smul, add_zero, add_zero]
      rw [hComb] at hQ_inter
      rw [h1]
      exact ((pos_weight_mem_of_uniqueBary tQ hUtQ hSubS (by norm_num) hQ_inter).1 zero_lt_one).1
    · have hComb : Q = (0 : ℝ) • tQ.1 + (1 : ℝ) • tQ.2.1 + (0 : ℝ) • tQ.2.2 := by
        rw [h2, zero_smul, one_smul, zero_smul, zero_add, add_zero]
      rw [hComb] at hQ_inter
      rw [h2]
      exact ((pos_weight_mem_of_uniqueBary tQ hUtQ hSubS (by norm_num) hQ_inter).2.1 zero_lt_one).1
    · have hComb : Q = (0 : ℝ) • tQ.1 + (0 : ℝ) • tQ.2.1 + (1 : ℝ) • tQ.2.2 := by
        rw [h3, zero_smul, zero_smul, one_smul, add_zero, zero_add]
      rw [hComb] at hQ_inter
      rw [h3]
      exact ((pos_weight_mem_of_uniqueBary tQ hUtQ hSubS (by norm_num) hQ_inter).2.2 zero_lt_one).1

  have hm_pos : 0 < W_γ.length := by omega
  let nextIdx : Fin W_γ.length → Fin W_γ.length :=
    fun k => ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩

  have hPlEdge_ofFn : ∀ f : Fin W_γ.length → R3,
      plEdgeUnion (List.ofFn f) =
        ⋃ k : Fin W_γ.length, segment ℝ (f k) (f (nextIdx k)) := by
    intro f
    ext x
    simp only [plEdgeUnion, Set.mem_iUnion]
    constructor
    · rintro ⟨i, hxi⟩
      have hiW : i.val < W_γ.length := by simpa using i.isLt
      let k : Fin W_γ.length := ⟨i.val, hiW⟩
      refine ⟨k, ?_⟩
      simpa [k, nextIdx] using hxi
    · rintro ⟨k, hxk⟩
      let i : Fin (List.ofFn f).length := ⟨k.val, by simp [k.isLt]⟩
      refine ⟨i, ?_⟩
      simpa [i, nextIdx] using hxk

  let P := W_γ.map projXY
  have hP_len : P.length = W_γ.length := List.length_map _

  have hW_adj_ne : ∀ k : Fin W_γ.length,
      W_γ[k.val]'k.isLt ≠ W_γ[(nextIdx k).val]'(nextIdx k).isLt := by
    intro k hEq
    let kp : Fin P.length := ⟨k.val, hP_len.symm ▸ k.isLt⟩
    have hNeP := hSimpleP.2.1 kp
    apply hNeP
    have h1 : P[kp.val]'kp.isLt = projXY (W_γ[k.val]'k.isLt) := List.getElem_map _
    have h2 : P[(kp.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kp.isLt)) =
        projXY (W_γ[(nextIdx k).val]'(nextIdx k).isLt) := by
      simp only [P, kp, nextIdx, List.length_map, List.getElem_map]
    rw [h1, h2, hEq]

  have hW_mem_seg : ∀ j k : Fin W_γ.length,
      W_γ[j.val]'j.isLt ∈ segment ℝ (W_γ[k.val]'k.isLt) (W_γ[(nextIdx k).val]'(nextIdx k).isLt) →
      j = k ∨ j = nextIdx k := by
    intro j k hMem
    by_cases hjk : j.val = k.val
    · exact Or.inl (Fin.ext hjk)
    · by_cases hkn : (k.val + 1) % W_γ.length = j.val
      · exact Or.inr (Fin.ext hkn.symm)
      · exfalso
        let jp : Fin P.length := ⟨j.val, hP_len.symm ▸ j.isLt⟩
        let kp : Fin P.length := ⟨k.val, hP_len.symm ▸ k.isLt⟩
        have hPj : P[jp.val]'jp.isLt = projXY (W_γ[j.val]'j.isLt) := List.getElem_map _
        have hPk : P[kp.val]'kp.isLt = projXY (W_γ[k.val]'k.isLt) := List.getElem_map _
        have hPkn : P[(kp.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kp.isLt)) =
            projXY (W_γ[(nextIdx k).val]'(nextIdx k).isLt) := by
          simp only [P, kp, nextIdx, List.length_map, List.getElem_map]
        have hPj_in_k : P[jp.val]'jp.isLt ∈
            segment ℝ (P[kp.val]'kp.isLt)
              (P[(kp.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kp.isLt))) := by
          rw [hPj, hPk, hPkn, ← hProjSeg]
          exact Set.mem_image_of_mem _ hMem
        have hPj_in_j : P[jp.val]'jp.isLt ∈
            segment ℝ (P[jp.val]'jp.isLt)
              (P[(jp.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt jp.isLt))) :=
          left_mem_segment ℝ _ _
        by_cases hjn : (j.val + 1) % W_γ.length = k.val
        · have hAdj := hSimpleP.2.2.1 jp
          have h1mod : (jp.val + 1) % P.length = kp.val := by
            dsimp only [jp, kp]; rwa [hP_len]
          have h2mod : (jp.val + 2) % P.length = (kp.val + 1) % P.length := by
            dsimp only [jp, kp]
            rw [hP_len, ← hjn]
            have hjlt := j.isLt
            by_cases hj1 : j.val + 1 < W_γ.length
            · rw [Nat.mod_eq_of_lt hj1]
            · have hjeq : j.val + 1 = W_γ.length := by omega
              have h2eq : j.val + 2 = W_γ.length + 1 := by omega
              rw [hjeq, Nat.mod_self, h2eq, Nat.mod_eq_sub_mod (by omega)]
              simp
          have hSeg2Eq :
              segment ℝ (P[(jp.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt jp.isLt)))
                (P[(jp.val + 2) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt jp.isLt))) =
              segment ℝ (P[kp.val]'kp.isLt)
                (P[(kp.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kp.isLt))) := by
            congr 1 <;> simp [h1mod, h2mod]
          rw [hSeg2Eq] at hAdj
          have hEqPt : P[jp.val]'jp.isLt =
              P[(jp.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt jp.isLt)) :=
            Set.mem_singleton_iff.mp (hAdj ⟨hPj_in_j, hPj_in_k⟩)
          exact hSimpleP.2.1 jp hEqPt
        · have hDisj := hSimpleP.2.2.2 jp kp hjk
            (by dsimp only [jp, kp]; rwa [hP_len])
            (by dsimp only [jp, kp]; rwa [hP_len])
          exact Set.disjoint_left.mp hDisj hPj_in_j hPj_in_k

  have hNot_both_adj : ∀ j k : Fin W_γ.length, j = nextIdx k → k = nextIdx j → False := by
    intro j k hjk hkj
    have h1 : j.val = (k.val + 1) % W_γ.length := congrArg Fin.val hjk
    have h2 : k.val = (j.val + 1) % W_γ.length := congrArg Fin.val hkj
    have hjlt := j.isLt
    have hklt := k.isLt
    by_cases hk1 : k.val + 1 < W_γ.length <;> by_cases hj1 : j.val + 1 < W_γ.length
    · rw [Nat.mod_eq_of_lt hk1] at h1
      rw [Nat.mod_eq_of_lt hj1] at h2
      omega
    · have hj_eq : j.val + 1 = W_γ.length := by omega
      rw [Nat.mod_eq_of_lt hk1] at h1
      rw [hj_eq, Nat.mod_self] at h2
      omega
    · have hk_eq : k.val + 1 = W_γ.length := by omega
      rw [hk_eq, Nat.mod_self] at h1
      rw [Nat.mod_eq_of_lt hj1] at h2
      omega
    · have hk_eq : k.val + 1 = W_γ.length := by omega
      have hj_eq : j.val + 1 = W_γ.length := by omega
      rw [hk_eq, Nat.mod_self] at h1
      omega

  
  have hwL_z₀ : ∀ k : Fin W_γ.length, wL k (Q 2) = W_γ[k.val]'k.isLt := by
    intro k
    by_cases hkQ : W_γ[k.val]'k.isLt = Q
    · dsimp only [wL, wLiftAtZ]
      rw [hDecT hkQ]; simp only [↓reduceIte, hkQ]
    · obtain ⟨_, _, hlo_lt, hhi_gt, hopen_k, _⟩ := hStrad_u k hkQ
      have hd_ne : (u_hi k) 2 - (u_lo k) 2 ≠ 0 := by linarith
      rw [openSegment_eq_image₂] at hopen_k
      rcases hopen_k with ⟨⟨a, b⟩, ⟨_, _, hab⟩, hWk_comb⟩
      dsimp only at hab hWk_comb
      have hWk_z : a * (u_lo k) 2 + b * (u_hi k) 2 = Q 2 := by
        calc a * (u_lo k) 2 + b * (u_hi k) 2
            = (a • u_lo k + b • u_hi k) 2 := rfl
          _ = (W_γ[k.val]'k.isLt) 2 := by rw [hWk_comb]
          _ = Q 2 := (hW_verts k).1
      have ha_eq : a = ((u_hi k) 2 - Q 2) / ((u_hi k) 2 - (u_lo k) 2) := by
        rw [eq_div_iff hd_ne]
        linear_combination ((u_hi k) 2) * hab - hWk_z
      have hb_eq : b = (Q 2 - (u_lo k) 2) / ((u_hi k) 2 - (u_lo k) 2) := by
        rw [eq_div_iff hd_ne]
        linear_combination hWk_z - ((u_lo k) 2) * hab
      dsimp only [wL, wLiftAtZ]
      rw [hDecF hkQ]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← hWk_comb, ha_eq, hb_eq]

  
  obtain ⟨τ, hτ_spec⟩ : ∃ τ : Fin W_γ.length → R3 × R3 × R3, ∀ k : Fin W_γ.length,
      let kn := nextIdx k
      τ k ∈ K ∧
      (∀ t' ∈ K, segment ℝ (W_γ[k.val]'k.isLt) (W_γ[kn.val]'kn.isLt) ⊆ surfTriHull t' → t' = τ k) ∧
      surfTriHull (τ k) ∩ {y : R3 | y 2 = Q 2} = segment ℝ (W_γ[k.val]'k.isLt) (W_γ[kn.val]'kn.isLt) ∧
      ((surfTriHull (τ k) \ segment ℝ (W_γ[k.val]'k.isLt) (W_γ[kn.val]'kn.isLt)) ∩
        {y : R3 | Q 2 < y 2} ⊆ S₁_open) ∧
      ((surfTriHull (τ k) \ segment ℝ (W_γ[k.val]'k.isLt) (W_γ[kn.val]'kn.isLt)) ∩
        {y : R3 | y 2 < Q 2} ⊆ S₂_open) := by
    refine ⟨fun k => Classical.choose (hW_edges k), fun k => ?_⟩
    have hs := Classical.choose_spec (hW_edges k)
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2⟩

  have hτ_seg : ∀ k : Fin W_γ.length,
      segment ℝ (W_γ[k.val]'k.isLt) (W_γ[(nextIdx k).val]'(nextIdx k).isLt) ⊆ surfTriHull (τ k) := by
    intro k x hx
    have hEq := (hτ_spec k).2.2.1
    rw [← hEq] at hx
    exact hx.1

  have hτ_verts_cases : ∀ k : Fin W_γ.length,
      let kn := nextIdx k
      (W_γ[k.val]'k.isLt = Q →
        W_γ[kn.val]'kn.isLt ≠ Q ∧
        surfTriVerts (τ k) = {Q, u_lo kn, u_hi kn} ∧
        UniqueBary (Q, u_lo kn, u_hi kn)) ∧
      (W_γ[k.val]'k.isLt ≠ Q → W_γ[kn.val]'kn.isLt = Q →
        surfTriVerts (τ k) = {Q, u_lo k, u_hi k} ∧
        UniqueBary (Q, u_lo k, u_hi k)) ∧
      (W_γ[k.val]'k.isLt ≠ Q → W_γ[kn.val]'kn.isLt ≠ Q → u_lo k = u_lo kn →
        u_hi k ≠ u_hi kn ∧
        surfTriVerts (τ k) = {u_lo k, u_hi k, u_hi kn} ∧
        UniqueBary (u_lo k, u_hi k, u_hi kn)) ∧
      (W_γ[k.val]'k.isLt ≠ Q → W_γ[kn.val]'kn.isLt ≠ Q → u_lo k ≠ u_lo kn →
        u_hi k = u_hi kn ∧
        surfTriVerts (τ k) = {u_hi k, u_lo kn, u_lo k} ∧
        UniqueBary (u_hi k, u_lo kn, u_lo k)) := by
    intro k kn
    have hτK : τ k ∈ K := (hτ_spec k).1
    have hNC : ¬ Collinear ℝ (surfTriVerts (τ k)) := hConfK.2.1 (τ k) hτK
    have hWk_in : W_γ[k.val]'k.isLt ∈ surfTriHull (τ k) :=
      hτ_seg k (left_mem_segment ℝ _ _)
    have hWkn_in : W_γ[kn.val]'kn.isLt ∈ surfTriHull (τ k) :=
      hτ_seg k (right_mem_segment ℝ _ _)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hkQ
      have hkn_ne : W_γ[kn.val]'kn.isLt ≠ Q := by
        intro hknQ; exact hW_adj_ne k (hkQ.trans hknQ.symm)
      obtain ⟨_, _, hlo_lt, hhi_gt, _, hiff⟩ := hStrad_u kn hkn_ne
      obtain ⟨hlo_v, hhi_v⟩ := (hiff (τ k) hτK).mp hWkn_in
      have hQ_v : Q ∈ surfTriVerts (τ k) := hQ_vert (τ k) hτK (hkQ ▸ hWk_in)
      have hV := hCard3VertsEq (τ k) Q (u_lo kn) (u_hi kn)
        (fun h => by linarith [congrArg (fun v : R3 => v 2) h])
        (fun h => by linarith [congrArg (fun v : R3 => v 2) h])
        (fun h => by linarith [congrArg (fun v : R3 => v 2) h])
        hQ_v hlo_v hhi_v
      have hNC' : ¬ Collinear ℝ (surfTriVerts (Q, u_lo kn, u_hi kn)) := by
        change ¬ Collinear ℝ {Q, u_lo kn, u_hi kn}; rwa [← hV]
      exact ⟨hkn_ne, hV, fun a₀ a₁ a₂ b₀ b₁ b₂ ha hb hE =>
        bary_unique_of_not_collinear _ hNC' ha hb hE⟩
    · intro hk_ne hknQ
      obtain ⟨_, _, hlo_lt, hhi_gt, _, hiff⟩ := hStrad_u k hk_ne
      obtain ⟨hlo_v, hhi_v⟩ := (hiff (τ k) hτK).mp hWk_in
      have hQ_v : Q ∈ surfTriVerts (τ k) := hQ_vert (τ k) hτK (hknQ ▸ hWkn_in)
      have hV := hCard3VertsEq (τ k) Q (u_lo k) (u_hi k)
        (fun h => by linarith [congrArg (fun v : R3 => v 2) h])
        (fun h => by linarith [congrArg (fun v : R3 => v 2) h])
        (fun h => by linarith [congrArg (fun v : R3 => v 2) h])
        hQ_v hlo_v hhi_v
      have hNC' : ¬ Collinear ℝ (surfTriVerts (Q, u_lo k, u_hi k)) := by
        change ¬ Collinear ℝ {Q, u_lo k, u_hi k}; rwa [← hV]
      exact ⟨hV, fun a₀ a₁ a₂ b₀ b₁ b₂ ha hb hE =>
        bary_unique_of_not_collinear _ hNC' ha hb hE⟩
    · intro hk_ne hkn_ne hulo_eq
      obtain ⟨_, _, hlo_k, hhi_k, _, hiff_k⟩ := hStrad_u k hk_ne
      obtain ⟨_, _, hlo_kn, hhi_kn, _, hiff_kn⟩ := hStrad_u kn hkn_ne
      obtain ⟨hlo_vk, hhi_vk⟩ := (hiff_k (τ k) hτK).mp hWk_in
      obtain ⟨_, hhi_vkn⟩ := (hiff_kn (τ k) hτK).mp hWkn_in
      have huhi_ne : u_hi k ≠ u_hi kn := by
        intro huhi_eq
        apply hW_adj_ne k
        rw [← hwL_z₀ k, ← hwL_z₀ kn]
        dsimp only [wL, wLiftAtZ]
        rw [hDecF hk_ne, hDecF hkn_ne]
        simp only [Bool.false_eq_true, ↓reduceIte, hulo_eq, huhi_eq]
      have hV := hCard3VertsEq (τ k) (u_lo k) (u_hi k) (u_hi kn)
        (fun h => by linarith [congrArg (fun v : R3 => v 2) h])
        (fun h => by linarith [congrArg (fun v : R3 => v 2) h])
        huhi_ne hlo_vk hhi_vk hhi_vkn
      have hNC' : ¬ Collinear ℝ (surfTriVerts (u_lo k, u_hi k, u_hi kn)) := by
        change ¬ Collinear ℝ {u_lo k, u_hi k, u_hi kn}; rwa [← hV]
      exact ⟨huhi_ne, hV, fun a₀ a₁ a₂ b₀ b₁ b₂ ha hb hE =>
        bary_unique_of_not_collinear _ hNC' ha hb hE⟩
    · intro hk_ne hkn_ne hulo_ne
      obtain ⟨_, _, hlo_k, hhi_k, _, hiff_k⟩ := hStrad_u k hk_ne
      obtain ⟨_, _, hlo_kn, hhi_kn, _, hiff_kn⟩ := hStrad_u kn hkn_ne
      obtain ⟨hlo_vk, hhi_vk⟩ := (hiff_k (τ k) hτK).mp hWk_in
      obtain ⟨hlo_vkn, hhi_vkn⟩ := (hiff_kn (τ k) hτK).mp hWkn_in
      have huhi_eq : u_hi k = u_hi kn := by
        by_contra huhi_ne
        let A : Finset R3 := {u_lo k, u_lo kn, u_hi k, u_hi kn}
        let B : Finset R3 := {(τ k).1, (τ k).2.1, (τ k).2.2}
        have hSub : A ⊆ B := by
          intro x hx
          simp only [A, B, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl | rfl | rfl
          · simpa [surfTriVerts] using hlo_vk
          · simpa [surfTriVerts] using hlo_vkn
          · simpa [surfTriVerts] using hhi_vk
          · simpa [surfTriVerts] using hhi_vkn
        have hne1 : u_lo k ∉ ({u_lo kn, u_hi k, u_hi kn} : Finset R3) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hulo_ne, fun h => by linarith [congrArg (fun v : R3 => v 2) h],
            fun h => by linarith [congrArg (fun v : R3 => v 2) h]⟩
        have hne2 : u_lo kn ∉ ({u_hi k, u_hi kn} : Finset R3) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => by linarith [congrArg (fun v : R3 => v 2) h],
            fun h => by linarith [congrArg (fun v : R3 => v 2) h]⟩
        have hCardA : A.card = 4 := by
          rw [Finset.card_insert_of_notMem hne1, Finset.card_insert_of_notMem hne2,
              Finset.card_insert_of_notMem (by simp [huhi_ne]), Finset.card_singleton]
        have hCardB : B.card ≤ 3 :=
          le_trans (Finset.card_insert_le _ _)
            (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
        have hle := Finset.card_le_card hSub
        omega
      have hV := hCard3VertsEq (τ k) (u_hi k) (u_lo kn) (u_lo k)
        (fun h => by linarith [congrArg (fun v : R3 => v 2) h])
        (fun h => by linarith [congrArg (fun v : R3 => v 2) h])
        hulo_ne.symm hhi_vk hlo_vkn hlo_vk
      have hNC' : ¬ Collinear ℝ (surfTriVerts (u_hi k, u_lo kn, u_lo k)) := by
        change ¬ Collinear ℝ {u_hi k, u_lo kn, u_lo k}; rwa [← hV]
      exact ⟨huhi_eq, hV, fun a₀ a₁ a₂ b₀ b₁ b₂ ha hb hE =>
        bary_unique_of_not_collinear _ hNC' ha hb hE⟩

  have hQ_W0 : Q ∈ plEdgeUnion W_γ → W_γ[0]? = some Q := by
    intro hQ_in_W
    rcases hRootOrNoQ with ⟨h0, _⟩ | hNoQ
    · exact h0
    · exfalso
      simp only [plEdgeUnion, Set.mem_iUnion] at hQ_in_W
      rcases hQ_in_W with ⟨k, hkSeg⟩
      have hQ_in_τk : Q ∈ surfTriHull (τ k) := hτ_seg k hkSeg
      have hQv : Q ∈ surfTriVerts (τ k) := hQ_vert (τ k) (hτ_spec k).1 hQ_in_τk
      let kn := nextIdx k
      have hk_ne : W_γ[k.val]'k.isLt ≠ Q := hNoQ k
      have hkn_ne : W_γ[kn.val]'kn.isLt ≠ Q := hNoQ kn
      obtain ⟨_, _, hlo_k, hhi_k, _, _⟩ := hStrad_u k hk_ne
      obtain ⟨_, _, hlo_kn, hhi_kn, _, _⟩ := hStrad_u kn hkn_ne
      by_cases hulo : u_lo k = u_lo kn
      · have hVk := ((hτ_verts_cases k).2.2.1 hk_ne hkn_ne hulo).2.1
        rw [hVk] at hQv
        rcases hQv with rfl | rfl | rfl <;> linarith
      · have hVk := ((hτ_verts_cases k).2.2.2 hk_ne hkn_ne hulo).2.1
        rw [hVk] at hQv
        rcases hQv with rfl | rfl | rfl <;> linarith

  
  have hSingleCut : ∀ (z_a : Fin W_γ.length → ℝ),
      (∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt = Q → z_a k = Q 2) →
      (∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q → z_a k ∈ Set.Ioo (Q 2 - δ) (Q 2 + δ)) →
      let V_a := List.ofFn (fun k : Fin W_γ.length => wL k (z_a k))
      (∀ y ∈ plEdgeUnion V_a, Q 2 - δ ≤ y 2 ∧ y 2 ≤ Q 2 + δ) ∧
      (∀ t ∈ nonSliceTris K W_γ,
        surfTriHull t ∩ plEdgeUnion V_a = surfTriHull t ∩ plEdgeUnion W_γ) ∧
      (∀ k : Fin W_γ.length,
        let U1_k := surfCarrier (upperSliceTrisAt Q W_γ u_lo u_hi z_a k)
        let U2_k := surfCarrier (lowerSliceTrisAt Q W_γ u_lo u_hi z_a k)
        surfTriHull (τ k) ∩ plEdgeUnion V_a =
          segment ℝ (wL k (z_a k)) (wL (nextIdx k) (z_a (nextIdx k))) ∧
        U1_k ⊆ surfTriHull (τ k) ∧
        U2_k ⊆ surfTriHull (τ k) ∧
        surfTriHull (τ k) ⊆ U1_k ∪ U2_k ∧
        (U1_k \ plEdgeUnion V_a).Nonempty ∧
        IsPreconnected (U1_k \ plEdgeUnion V_a) ∧
        (∀ v ∈ surfTriVerts (τ k), Q 2 < v 2 → v ∈ U1_k \ plEdgeUnion V_a) ∧
        (U2_k \ plEdgeUnion V_a).Nonempty ∧
        IsPreconnected (U2_k \ plEdgeUnion V_a) ∧
        (∀ v ∈ surfTriVerts (τ k), v 2 < Q 2 → v ∈ U2_k \ plEdgeUnion V_a)) := by
    intro z_a hz_r hz_in V_a
    let s_fn : Fin W_γ.length → ℝ := fun j =>
      (z_a j - (u_lo j) 2) / ((u_hi j) 2 - (u_lo j) 2)

    have hwL_act : ∀ j : Fin W_γ.length, W_γ[j.val]'j.isLt ≠ Q →
        (u_lo j) 2 ≤ Q 2 - 4 * δ ∧
        Q 2 + 4 * δ ≤ (u_hi j) 2 ∧
        s_fn j ∈ Set.Ioo (0 : ℝ) 1 ∧
        wL j (z_a j) = (1 - s_fn j) • u_lo j + s_fn j • u_hi j ∧
        (wL j (z_a j)) 2 = z_a j := by
      intro j hj_ne
      obtain ⟨hlo_mem, hhi_mem, hlo_lt, hhi_gt, _, _⟩ := hStrad_u j hj_ne
      have hlo_sep := hVertSep4 (u_lo j) hlo_mem (fun h => by rw [h] at hlo_lt; exact lt_irrefl _ hlo_lt)
      have hhi_sep := hVertSep4 (u_hi j) hhi_mem (fun h => by rw [h] at hhi_gt; exact lt_irrefl _ hhi_gt)
      have hlo_z : (u_lo j) 2 ≤ Q 2 - 4 * δ := by
        have habs : |(u_lo j) 2 - Q 2| = Q 2 - (u_lo j) 2 := by
          rw [abs_of_neg (sub_neg.mpr hlo_lt)]; ring
        linarith
      have hhi_z : Q 2 + 4 * δ ≤ (u_hi j) 2 := by
        have habs : |(u_hi j) 2 - Q 2| = (u_hi j) 2 - Q 2 := abs_of_pos (sub_pos.mpr hhi_gt)
        linarith
      have hd_pos : 0 < (u_hi j) 2 - (u_lo j) 2 := by linarith
      have hd_ne : (u_hi j) 2 - (u_lo j) 2 ≠ 0 := ne_of_gt hd_pos
      have hz_j := hz_in j hj_ne
      have hs_pos : 0 < s_fn j := div_pos (by linarith [hz_j.1]) hd_pos
      have hs_lt1 : s_fn j < 1 := (div_lt_one hd_pos).mpr (by linarith [hz_j.2])
      have h1s : 1 - s_fn j = ((u_hi j) 2 - z_a j) / ((u_hi j) 2 - (u_lo j) 2) := by
        dsimp only [s_fn]; field_simp [hd_ne]; ring
      have hw_eq : wL j (z_a j) = (1 - s_fn j) • u_lo j + s_fn j • u_hi j := by
        dsimp only [wL, wLiftAtZ]
        rw [hDecF hj_ne]
        simp only [Bool.false_eq_true, ↓reduceIte, h1s, s_fn]
      have hw_z : (wL j (z_a j)) 2 = z_a j := by
        rw [hw_eq]
        change (1 - s_fn j) * (u_lo j) 2 + s_fn j * (u_hi j) 2 = z_a j
        dsimp only [s_fn]; field_simp [hd_ne]; ring
      exact ⟨hlo_z, hhi_z, ⟨hs_pos, hs_lt1⟩, hw_eq, hw_z⟩

    have hwL_Q : ∀ j : Fin W_γ.length, W_γ[j.val]'j.isLt = Q → wL j (z_a j) = Q := by
      intro j hjQ
      dsimp only [wL, wLiftAtZ]; simp [hDecT hjQ]

    have hVa_slab : ∀ y ∈ plEdgeUnion V_a, Q 2 - δ ≤ y 2 ∧ y 2 ≤ Q 2 + δ := by
      have hVertSlab : ∀ j : Fin W_γ.length,
          Q 2 - δ ≤ (wL j (z_a j)) 2 ∧ (wL j (z_a j)) 2 ≤ Q 2 + δ := by
        intro j
        by_cases hjQ : W_γ[j.val]'j.isLt = Q
        · rw [hwL_Q j hjQ]; exact ⟨by linarith, by linarith⟩
        · rw [(hwL_act j hjQ).2.2.2.2]
          exact ⟨le_of_lt (hz_in j hjQ).1, le_of_lt (hz_in j hjQ).2⟩
      intro y hy
      rw [hPlEdge_ofFn] at hy
      rcases Set.mem_iUnion.mp hy with ⟨j, hyj⟩
      rw [segment_eq_image₂] at hyj
      rcases hyj with ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, rfl⟩
      dsimp only at ha hb hab ⊢
      obtain ⟨h1a, h1b⟩ := hVertSlab j
      obtain ⟨h2a, h2b⟩ := hVertSlab (nextIdx j)
      have hy2 : (a • wL j (z_a j) + b • wL (nextIdx j) (z_a (nextIdx j))) 2 =
          a * (wL j (z_a j)) 2 + b * (wL (nextIdx j) (z_a (nextIdx j))) 2 := rfl
      rw [hy2]
      constructor
      · calc Q 2 - δ = (a + b) * (Q 2 - δ) := by rw [hab, one_mul]
          _ = a * (Q 2 - δ) + b * (Q 2 - δ) := by ring
          _ ≤ a * (wL j (z_a j)) 2 + b * (wL (nextIdx j) (z_a (nextIdx j))) 2 :=
              add_le_add (mul_le_mul_of_nonneg_left h1a ha) (mul_le_mul_of_nonneg_left h2a hb)
      · calc a * (wL j (z_a j)) 2 + b * (wL (nextIdx j) (z_a (nextIdx j))) 2
            ≤ a * (Q 2 + δ) + b * (Q 2 + δ) :=
              add_le_add (mul_le_mul_of_nonneg_left h1b ha) (mul_le_mul_of_nonneg_left h2b hb)
          _ = (a + b) * (Q 2 + δ) := by ring
          _ = Q 2 + δ := by rw [hab, one_mul]

    have hwL_in_τ : ∀ k : Fin W_γ.length,
        wL k (z_a k) ∈ surfTriHull (τ k) ∧
        wL (nextIdx k) (z_a (nextIdx k)) ∈ surfTriHull (τ k) := by
      intro k
      let kn := nextIdx k
      obtain ⟨hB1, hB2, hB3, hB4⟩ := hτ_verts_cases k
      by_cases hkQ : W_γ[k.val]'k.isLt = Q
      · obtain ⟨hkn_ne, hV, _⟩ := hB1 hkQ
        obtain ⟨_, _, hs_kn, hw_kn, _⟩ := hwL_act kn hkn_ne
        have hHullEq : surfTriHull (τ k) = surfTriHull (Q, u_lo kn, u_hi kn) := by
          dsimp only [surfTriHull]; rw [hV]; rfl
        rw [hwL_Q k hkQ, hHullEq]
        refine ⟨subset_convexHull ℝ _ (Or.inl rfl), ?_⟩
        rw [bary3_iff, hw_kn]
        exact ⟨0, 1 - s_fn kn, s_fn kn, le_rfl, by linarith [hs_kn.2], le_of_lt hs_kn.1, by ring, by simp⟩
      · by_cases hknQ : W_γ[kn.val]'kn.isLt = Q
        · obtain ⟨hV, _⟩ := hB2 hkQ hknQ
          obtain ⟨_, _, hs_k, hw_k, _⟩ := hwL_act k hkQ
          have hHullEq : surfTriHull (τ k) = surfTriHull (Q, u_lo k, u_hi k) := by
            dsimp only [surfTriHull]; rw [hV]; rfl
          rw [hwL_Q kn hknQ, hHullEq]
          refine ⟨?_, subset_convexHull ℝ _ (Or.inl rfl)⟩
          rw [bary3_iff, hw_k]
          exact ⟨0, 1 - s_fn k, s_fn k, le_rfl, by linarith [hs_k.2], le_of_lt hs_k.1, by ring, by simp⟩
        · obtain ⟨_, _, hs_k, hw_k, _⟩ := hwL_act k hkQ
          obtain ⟨_, _, hs_kn, hw_kn, _⟩ := hwL_act kn hknQ
          by_cases hulo_eq : u_lo k = u_lo kn
          · obtain ⟨_, hV, _⟩ := hB3 hkQ hknQ hulo_eq
            have hHullEq : surfTriHull (τ k) = surfTriHull (u_lo k, u_hi k, u_hi kn) := by
              dsimp only [surfTriHull]; rw [hV]; rfl
            rw [hHullEq]
            constructor
            · rw [bary3_iff, hw_k]
              exact ⟨1 - s_fn k, s_fn k, 0, by linarith [hs_k.2], le_of_lt hs_k.1, le_rfl, by ring, by simp⟩
            · rw [bary3_iff, hw_kn, ← hulo_eq]
              exact ⟨1 - s_fn kn, 0, s_fn kn, by linarith [hs_kn.2], le_rfl, le_of_lt hs_kn.1, by ring, by simp⟩
          · obtain ⟨huhi_eq, hV, _⟩ := hB4 hkQ hknQ hulo_eq
            have hHullEq : surfTriHull (τ k) = surfTriHull (u_hi k, u_lo kn, u_lo k) := by
              dsimp only [surfTriHull]; rw [hV]; rfl
            rw [hHullEq]
            constructor
            · rw [bary3_iff, hw_k]
              exact ⟨s_fn k, 0, 1 - s_fn k, le_of_lt hs_k.1, le_rfl, by linarith [hs_k.2], by ring, by simp; abel⟩
            · rw [bary3_iff, hw_kn, ← huhi_eq]
              exact ⟨s_fn kn, 1 - s_fn kn, 0, le_of_lt hs_kn.1, by linarith [hs_kn.2], le_rfl, by ring, by simp; abel⟩

    
    have hNS_inter : ∀ t ∈ nonSliceTris K W_γ,
        surfTriHull t ∩ plEdgeUnion V_a = surfTriHull t ∩ plEdgeUnion W_γ := by
      intro t htNS
      obtain ⟨htK, htDec⟩ := List.mem_filter.mp htNS
      have htNotSlice : ∀ k : Fin W_γ.length,
          ¬ (segment ℝ (W_γ[k.val]'k.isLt) (W_γ[(nextIdx k).val]'(nextIdx k).isLt) ⊆ surfTriHull t) :=
        hOfDecT htDec
      have ht_W_sub : surfTriHull t ∩ plEdgeUnion W_γ ⊆ {Q} := hNonSlice_W t htK htNotSlice
      have ht_not_pair : ∀ r : Fin W_γ.length, W_γ[r.val]'r.isLt ≠ Q →
          ¬ (u_lo r ∈ surfTriVerts t ∧ u_hi r ∈ surfTriVerts t) := by
        intro r hr_ne hboth
        have hWr_t : W_γ[r.val]'r.isLt ∈ surfTriHull t :=
          ((hStrad_u r hr_ne).2.2.2.2.2 t htK).mpr hboth
        have hWr_W : W_γ[r.val]'r.isLt ∈ plEdgeUnion W_γ :=
          Set.mem_iUnion.mpr ⟨r, left_mem_segment ℝ _ _⟩
        exact hr_ne (Set.mem_singleton_iff.mp (ht_W_sub ⟨hWr_t, hWr_W⟩))
      apply Set.Subset.antisymm
      · rintro x ⟨hxt, hxVa⟩
        rw [hPlEdge_ofFn] at hxVa
        rcases Set.mem_iUnion.mp hxVa with ⟨j, hxj⟩
        let jn := nextIdx j
        have hxτj : x ∈ surfTriHull (τ j) :=
          (convex_convexHull ℝ _).segment_subset (hwL_in_τ j).1 (hwL_in_τ j).2 hxj
        have hxInter : x ∈ convexHull ℝ (surfTriVerts t ∩ surfTriVerts (τ j)) := by
          rw [← hConfK.2.2.2 t htK (τ j) (hτ_spec j).1]
          exact ⟨hxt, hxτj⟩
        rw [segment_eq_image₂] at hxj
        rcases hxj with ⟨⟨l₁, l₂⟩, ⟨hl₁, hl₂, hls⟩, rfl⟩
        dsimp only at hl₁ hl₂ hls hxt hxInter ⊢
        change l₁ • wL j (z_a j) + l₂ • wL jn (z_a jn) ∈
          convexHull ℝ (surfTriVerts t ∩ surfTriVerts (τ j)) at hxInter
        change l₁ • wL j (z_a j) + l₂ • wL jn (z_a jn) ∈ surfTriHull t at hxt
        obtain ⟨hB1, hB2, hB3, hB4⟩ := hτ_verts_cases j
        by_cases hjQ : W_γ[j.val]'j.isLt = Q
        · obtain ⟨hjn_ne, hVj, hUj⟩ := hB1 hjQ
          obtain ⟨_, _, hs_jn, hw_jn, _⟩ := hwL_act jn hjn_ne
          have hSubS : surfTriVerts t ∩ surfTriVerts (τ j) ⊆ surfTriVerts (Q, u_lo jn, u_hi jn) := by
            intro z hz; change z ∈ {Q, u_lo jn, u_hi jn}; rw [← hVj]; exact hz.2
          have hComb : l₁ • wL j (z_a j) + l₂ • wL jn (z_a jn) =
              l₁ • Q + (l₂ * (1 - s_fn jn)) • u_lo jn + (l₂ * s_fn jn) • u_hi jn := by
            rw [hwL_Q j hjQ, hw_jn]
            ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          rw [hComb] at hxInter
          have hMem3 := pos_weight_mem_of_uniqueBary (Q, u_lo jn, u_hi jn) hUj hSubS
            (by nlinarith) hxInter
          have hl₂0 : l₂ = 0 := by
            rcases lt_or_eq_of_le hl₂ with hl₂_pos | hl₂_eq
            · exfalso
              exact ht_not_pair jn hjn_ne
                ⟨(hMem3.2.1 (mul_pos hl₂_pos (by linarith [hs_jn.2]))).1,
                 (hMem3.2.2 (mul_pos hl₂_pos hs_jn.1)).1⟩
            · exact hl₂_eq.symm
          have hl₁1 : l₁ = 1 := by linarith
          rw [hwL_Q j hjQ, hl₁1, hl₂0, one_smul, zero_smul, add_zero] at hxt ⊢
          refine ⟨hxt, Set.mem_iUnion.mpr ⟨j, ?_⟩⟩
          rw [hjQ]; exact left_mem_segment ℝ _ _
        · by_cases hjnQ : W_γ[jn.val]'jn.isLt = Q
          · obtain ⟨hVj, hUj⟩ := hB2 hjQ hjnQ
            obtain ⟨_, _, hs_j, hw_j, _⟩ := hwL_act j hjQ
            have hSubS : surfTriVerts t ∩ surfTriVerts (τ j) ⊆ surfTriVerts (Q, u_lo j, u_hi j) := by
              intro z hz; change z ∈ {Q, u_lo j, u_hi j}; rw [← hVj]; exact hz.2
            have hComb : l₁ • wL j (z_a j) + l₂ • wL jn (z_a jn) =
                l₂ • Q + (l₁ * (1 - s_fn j)) • u_lo j + (l₁ * s_fn j) • u_hi j := by
              rw [hwL_Q jn hjnQ, hw_j]
              ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
            rw [hComb] at hxInter
            have hMem3 := pos_weight_mem_of_uniqueBary (Q, u_lo j, u_hi j) hUj hSubS
              (by nlinarith) hxInter
            have hl₁0 : l₁ = 0 := by
              rcases lt_or_eq_of_le hl₁ with hl₁_pos | hl₁_eq
              · exfalso
                exact ht_not_pair j hjQ
                  ⟨(hMem3.2.1 (mul_pos hl₁_pos (by linarith [hs_j.2]))).1,
                   (hMem3.2.2 (mul_pos hl₁_pos hs_j.1)).1⟩
              · exact hl₁_eq.symm
            have hl₂1 : l₂ = 1 := by linarith
            rw [hwL_Q jn hjnQ, hl₁0, hl₂1, zero_smul, one_smul, zero_add] at hxt ⊢
            refine ⟨hxt, Set.mem_iUnion.mpr ⟨j, ?_⟩⟩
            change Q ∈ segment ℝ (W_γ[j.val]'j.isLt) (W_γ[jn.val]'jn.isLt)
            rw [hjnQ]; exact right_mem_segment ℝ _ _
          · exfalso
            obtain ⟨_, _, hs_j, hw_j, _⟩ := hwL_act j hjQ
            obtain ⟨_, _, hs_jn, hw_jn, _⟩ := hwL_act jn hjnQ
            by_cases hulo_eq : u_lo j = u_lo jn
            · obtain ⟨_, hVj, hUj⟩ := hB3 hjQ hjnQ hulo_eq
              have hSubS : surfTriVerts t ∩ surfTriVerts (τ j) ⊆
                  surfTriVerts (u_lo j, u_hi j, u_hi jn) := by
                intro z hz; change z ∈ {u_lo j, u_hi j, u_hi jn}; rw [← hVj]; exact hz.2
              have hComb : l₁ • wL j (z_a j) + l₂ • wL jn (z_a jn) =
                  (l₁ * (1 - s_fn j) + l₂ * (1 - s_fn jn)) • u_lo j +
                  (l₁ * s_fn j) • u_hi j + (l₂ * s_fn jn) • u_hi jn := by
                rw [hw_j, hw_jn, ← hulo_eq]
                ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
              rw [hComb] at hxInter
              have hMem3 := pos_weight_mem_of_uniqueBary _ hUj hSubS (by nlinarith) hxInter
              have hlo_pos : 0 < l₁ * (1 - s_fn j) + l₂ * (1 - s_fn jn) := by
                rcases lt_or_eq_of_le hl₁ with hl₁_pos | rfl
                · linarith [mul_pos hl₁_pos (show 0 < 1 - s_fn j by linarith [hs_j.2]),
                    mul_nonneg hl₂ (show 0 ≤ 1 - s_fn jn by linarith [hs_jn.2])]
                · have hl₂_pos : 0 < l₂ := by linarith
                  linarith [mul_pos hl₂_pos (show 0 < 1 - s_fn jn by linarith [hs_jn.2])]
              have hulo_in : u_lo j ∈ surfTriVerts t := (hMem3.1 hlo_pos).1
              rcases lt_or_eq_of_le hl₁ with hl₁_pos | rfl
              · exact ht_not_pair j hjQ ⟨hulo_in, (hMem3.2.1 (mul_pos hl₁_pos hs_j.1)).1⟩
              · have hl₂_pos : 0 < l₂ := by linarith
                exact ht_not_pair jn hjnQ
                  ⟨hulo_eq ▸ hulo_in, (hMem3.2.2 (mul_pos hl₂_pos hs_jn.1)).1⟩
            · obtain ⟨huhi_eq, hVj, hUj⟩ := hB4 hjQ hjnQ hulo_eq
              have hSubS : surfTriVerts t ∩ surfTriVerts (τ j) ⊆
                  surfTriVerts (u_hi j, u_lo jn, u_lo j) := by
                intro z hz; change z ∈ {u_hi j, u_lo jn, u_lo j}; rw [← hVj]; exact hz.2
              have hComb : l₁ • wL j (z_a j) + l₂ • wL jn (z_a jn) =
                  (l₁ * s_fn j + l₂ * s_fn jn) • u_hi j +
                  (l₂ * (1 - s_fn jn)) • u_lo jn + (l₁ * (1 - s_fn j)) • u_lo j := by
                rw [hw_j, hw_jn, ← huhi_eq]
                ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
              rw [hComb] at hxInter
              have hMem3 := pos_weight_mem_of_uniqueBary _ hUj hSubS (by nlinarith) hxInter
              have hhi_pos : 0 < l₁ * s_fn j + l₂ * s_fn jn := by
                rcases lt_or_eq_of_le hl₁ with hl₁_pos | rfl
                · linarith [mul_pos hl₁_pos hs_j.1, mul_nonneg hl₂ (le_of_lt hs_jn.1)]
                · have hl₂_pos : 0 < l₂ := by linarith
                  linarith [mul_pos hl₂_pos hs_jn.1]
              have huhi_in : u_hi j ∈ surfTriVerts t := (hMem3.1 hhi_pos).1
              rcases lt_or_eq_of_le hl₁ with hl₁_pos | rfl
              · exact ht_not_pair j hjQ
                  ⟨(hMem3.2.2 (mul_pos hl₁_pos (by linarith [hs_j.2]))).1, huhi_in⟩
              · have hl₂_pos : 0 < l₂ := by linarith
                exact ht_not_pair jn hjnQ
                  ⟨(hMem3.2.1 (mul_pos hl₂_pos (by linarith [hs_jn.2]))).1, huhi_eq ▸ huhi_in⟩
      · rintro x ⟨hxt, hxW⟩
        have hxQ : x = Q := Set.mem_singleton_iff.mp (ht_W_sub ⟨hxt, hxW⟩)
        rw [hxQ] at hxt hxW ⊢
        have hW0_some : W_γ[0]? = some Q := hQ_W0 hxW
        let k0 : Fin W_γ.length := ⟨0, hm_pos⟩
        have hW0_eq : W_γ[k0.val]'k0.isLt = Q :=
          Option.some.inj ((List.getElem?_eq_getElem hm_pos).symm.trans hW0_some)
        refine ⟨hxt, ?_⟩
        rw [hPlEdge_ofFn]
        refine Set.mem_iUnion.mpr ⟨k0, ?_⟩
        rw [hwL_Q k0 hW0_eq]
        exact left_mem_segment ℝ _ _

    
    have hLiftedVertInτ : ∀ (r k : Fin W_γ.length),
        wL r (z_a r) ∈ surfTriHull (τ k) → r = k ∨ r = nextIdx k := by
      intro r k hwr
      by_cases hrQ : W_γ[r.val]'r.isLt = Q
      · rw [hwL_Q r hrQ] at hwr
        have hQ_seg : Q ∈ segment ℝ (W_γ[k.val]'k.isLt) (W_γ[(nextIdx k).val]'(nextIdx k).isLt) := by
          rw [← (hτ_spec k).2.2.1]
          exact ⟨hwr, rfl⟩
        exact hW_mem_seg r k (hrQ.symm ▸ hQ_seg)
      · obtain ⟨_, _, hs_r, hw_r, _⟩ := hwL_act r hrQ
        have hwr_r : wL r (z_a r) ∈ surfTriHull (τ r) := (hwL_in_τ r).1
        have hInter : wL r (z_a r) ∈ convexHull ℝ (surfTriVerts (τ k) ∩ surfTriVerts (τ r)) := by
          rw [← hConfK.2.2.2 (τ k) (hτ_spec k).1 (τ r) (hτ_spec r).1]
          exact ⟨hwr, hwr_r⟩
        have hBothIn : u_lo r ∈ surfTriVerts (τ k) ∧ u_hi r ∈ surfTriVerts (τ k) := by
          obtain ⟨_, hB2, hB3, hB4⟩ := hτ_verts_cases r
          by_cases hrnQ : W_γ[(nextIdx r).val]'(nextIdx r).isLt = Q
          · obtain ⟨hVr, hUr⟩ := hB2 hrQ hrnQ
            have hSubS : surfTriVerts (τ k) ∩ surfTriVerts (τ r) ⊆ surfTriVerts (Q, u_lo r, u_hi r) := by
              intro z hz; change z ∈ {Q, u_lo r, u_hi r}; rw [← hVr]; exact hz.2
            have hComb : wL r (z_a r) = (0 : ℝ) • Q + (1 - s_fn r) • u_lo r + s_fn r • u_hi r := by
              rw [zero_smul, zero_add, hw_r]
            rw [hComb] at hInter
            have hM := pos_weight_mem_of_uniqueBary _ hUr hSubS (by ring) hInter
            exact ⟨(hM.2.1 (by linarith [hs_r.2])).1, (hM.2.2 hs_r.1).1⟩
          · by_cases hulo_eq : u_lo r = u_lo (nextIdx r)
            · obtain ⟨_, hVr, hUr⟩ := hB3 hrQ hrnQ hulo_eq
              have hSubS : surfTriVerts (τ k) ∩ surfTriVerts (τ r) ⊆
                  surfTriVerts (u_lo r, u_hi r, u_hi (nextIdx r)) := by
                intro z hz; change z ∈ {u_lo r, u_hi r, u_hi (nextIdx r)}; rw [← hVr]; exact hz.2
              have hComb : wL r (z_a r) =
                  (1 - s_fn r) • u_lo r + s_fn r • u_hi r + (0 : ℝ) • u_hi (nextIdx r) := by
                rw [zero_smul, add_zero, hw_r]
              rw [hComb] at hInter
              have hM := pos_weight_mem_of_uniqueBary _ hUr hSubS (by ring) hInter
              exact ⟨(hM.1 (by linarith [hs_r.2])).1, (hM.2.1 hs_r.1).1⟩
            · obtain ⟨_, hVr, hUr⟩ := hB4 hrQ hrnQ hulo_eq
              have hSubS : surfTriVerts (τ k) ∩ surfTriVerts (τ r) ⊆
                  surfTriVerts (u_hi r, u_lo (nextIdx r), u_lo r) := by
                intro z hz; change z ∈ {u_hi r, u_lo (nextIdx r), u_lo r}; rw [← hVr]; exact hz.2
              have hComb : wL r (z_a r) =
                  s_fn r • u_hi r + (0 : ℝ) • u_lo (nextIdx r) + (1 - s_fn r) • u_lo r := by
                rw [zero_smul, add_zero, hw_r]; abel
              rw [hComb] at hInter
              have hM := pos_weight_mem_of_uniqueBary _ hUr hSubS (by ring) hInter
              exact ⟨(hM.2.2 (by linarith [hs_r.2])).1, (hM.1 hs_r.1).1⟩
        have hWr_in : W_γ[r.val]'r.isLt ∈ surfTriHull (τ k) :=
          ((hStrad_u r hrQ).2.2.2.2.2 (τ k) (hτ_spec k).1).mpr hBothIn
        have hWr_seg : W_γ[r.val]'r.isLt ∈
            segment ℝ (W_γ[k.val]'k.isLt) (W_γ[(nextIdx k).val]'(nextIdx k).isLt) := by
          rw [← (hτ_spec k).2.2.1]
          exact ⟨hWr_in, (hW_verts r).1⟩
        exact hW_mem_seg r k hWr_seg

    have hSlice_inter : ∀ k : Fin W_γ.length,
        surfTriHull (τ k) ∩ plEdgeUnion V_a =
          segment ℝ (wL k (z_a k)) (wL (nextIdx k) (z_a (nextIdx k))) := by
      intro k
      let kn := nextIdx k
      apply Set.Subset.antisymm
      · rintro x ⟨hxτk, hxVa⟩
        rw [hPlEdge_ofFn] at hxVa
        rcases Set.mem_iUnion.mp hxVa with ⟨j, hxj⟩
        by_cases hjk : j = k
        · subst hjk; exact hxj
        · let jn := nextIdx j
          have hxτj : x ∈ surfTriHull (τ j) :=
            (convex_convexHull ℝ _).segment_subset (hwL_in_τ j).1 (hwL_in_τ j).2 hxj
          have hxInter : x ∈ convexHull ℝ (surfTriVerts (τ k) ∩ surfTriVerts (τ j)) := by
            rw [← hConfK.2.2.2 (τ k) (hτ_spec k).1 (τ j) (hτ_spec j).1]
            exact ⟨hxτk, hxτj⟩
          rw [segment_eq_image₂] at hxj
          rcases hxj with ⟨⟨l₁, l₂⟩, ⟨hl₁, hl₂, hls⟩, rfl⟩
          dsimp only at hl₁ hl₂ hls hxτk hxInter ⊢
          change l₁ • wL j (z_a j) + l₂ • wL jn (z_a jn) ∈ surfTriHull (τ k) at hxτk
          change l₁ • wL j (z_a j) + l₂ • wL jn (z_a jn) ∈
            convexHull ℝ (surfTriVerts (τ k) ∩ surfTriVerts (τ j)) at hxInter
          change l₁ • wL j (z_a j) + l₂ • wL jn (z_a jn) ∈
            segment ℝ (wL k (z_a k)) (wL kn (z_a kn))
          rcases eq_or_lt_of_le hl₁ with rfl | hl₁_pos
          · have hl₂1 : l₂ = 1 := by linarith
            rw [zero_smul, hl₂1, one_smul, zero_add] at hxτk ⊢
            rcases hLiftedVertInτ jn k hxτk with h1 | h2
            · rw [h1]; exact left_mem_segment ℝ _ _
            · rw [h2]; exact right_mem_segment ℝ _ _
          · rcases eq_or_lt_of_le hl₂ with rfl | hl₂_pos
            · have hl₁1 : l₁ = 1 := by linarith
              rw [hl₁1, one_smul, zero_smul, add_zero] at hxτk ⊢
              rcases hLiftedVertInτ j k hxτk with h1 | h2
              · exact absurd h1 hjk
              · rw [h2]; exact right_mem_segment ℝ _ _
            · exfalso
              have hVertsSub : surfTriVerts (τ j) ⊆ surfTriVerts (τ k) := by
                obtain ⟨hB1, hB2, hB3, hB4⟩ := hτ_verts_cases j
                by_cases hjQ : W_γ[j.val]'j.isLt = Q
                · obtain ⟨hjn_ne, hVj, hUj⟩ := hB1 hjQ
                  obtain ⟨_, _, hs_jn, hw_jn, _⟩ := hwL_act jn hjn_ne
                  have hSubS : surfTriVerts (τ k) ∩ surfTriVerts (τ j) ⊆
                      surfTriVerts (Q, u_lo jn, u_hi jn) := by
                    intro z hz; change z ∈ {Q, u_lo jn, u_hi jn}; rw [← hVj]; exact hz.2
                  have hComb : l₁ • wL j (z_a j) + l₂ • wL jn (z_a jn) =
                      l₁ • Q + (l₂ * (1 - s_fn jn)) • u_lo jn + (l₂ * s_fn jn) • u_hi jn := by
                    rw [hwL_Q j hjQ, hw_jn]
                    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
                  rw [hComb] at hxInter
                  have hM := pos_weight_mem_of_uniqueBary _ hUj hSubS (by nlinarith) hxInter
                  rw [hVj]
                  rintro z (rfl | rfl | rfl)
                  · exact (hM.1 hl₁_pos).1
                  · exact (hM.2.1 (mul_pos hl₂_pos (by linarith [hs_jn.2]))).1
                  · exact (hM.2.2 (mul_pos hl₂_pos hs_jn.1)).1
                · by_cases hjnQ : W_γ[jn.val]'jn.isLt = Q
                  · obtain ⟨hVj, hUj⟩ := hB2 hjQ hjnQ
                    obtain ⟨_, _, hs_j, hw_j, _⟩ := hwL_act j hjQ
                    have hSubS : surfTriVerts (τ k) ∩ surfTriVerts (τ j) ⊆
                        surfTriVerts (Q, u_lo j, u_hi j) := by
                      intro z hz; change z ∈ {Q, u_lo j, u_hi j}; rw [← hVj]; exact hz.2
                    have hComb : l₁ • wL j (z_a j) + l₂ • wL jn (z_a jn) =
                        l₂ • Q + (l₁ * (1 - s_fn j)) • u_lo j + (l₁ * s_fn j) • u_hi j := by
                      rw [hwL_Q jn hjnQ, hw_j]
                      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
                    rw [hComb] at hxInter
                    have hM := pos_weight_mem_of_uniqueBary _ hUj hSubS (by nlinarith) hxInter
                    rw [hVj]
                    rintro z (rfl | rfl | rfl)
                    · exact (hM.1 hl₂_pos).1
                    · exact (hM.2.1 (mul_pos hl₁_pos (by linarith [hs_j.2]))).1
                    · exact (hM.2.2 (mul_pos hl₁_pos hs_j.1)).1
                  · obtain ⟨_, _, hs_j, hw_j, _⟩ := hwL_act j hjQ
                    obtain ⟨_, _, hs_jn, hw_jn, _⟩ := hwL_act jn hjnQ
                    by_cases hulo_eq : u_lo j = u_lo jn
                    · obtain ⟨_, hVj, hUj⟩ := hB3 hjQ hjnQ hulo_eq
                      have hSubS : surfTriVerts (τ k) ∩ surfTriVerts (τ j) ⊆
                          surfTriVerts (u_lo j, u_hi j, u_hi jn) := by
                        intro z hz; change z ∈ {u_lo j, u_hi j, u_hi jn}; rw [← hVj]; exact hz.2
                      have hComb : l₁ • wL j (z_a j) + l₂ • wL jn (z_a jn) =
                          (l₁ * (1 - s_fn j) + l₂ * (1 - s_fn jn)) • u_lo j +
                          (l₁ * s_fn j) • u_hi j + (l₂ * s_fn jn) • u_hi jn := by
                        rw [hw_j, hw_jn, ← hulo_eq]
                        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
                      rw [hComb] at hxInter
                      have hM := pos_weight_mem_of_uniqueBary _ hUj hSubS (by nlinarith) hxInter
                      rw [hVj]
                      rintro z (rfl | rfl | rfl)
                      · have hp1 := mul_pos hl₁_pos (show 0 < 1 - s_fn j by linarith [hs_j.2])
                        have hp2 := mul_pos hl₂_pos (show 0 < 1 - s_fn jn by linarith [hs_jn.2])
                        exact (hM.1 (by linarith)).1
                      · exact (hM.2.1 (mul_pos hl₁_pos hs_j.1)).1
                      · exact (hM.2.2 (mul_pos hl₂_pos hs_jn.1)).1
                    · obtain ⟨huhi_eq, hVj, hUj⟩ := hB4 hjQ hjnQ hulo_eq
                      have hSubS : surfTriVerts (τ k) ∩ surfTriVerts (τ j) ⊆
                          surfTriVerts (u_hi j, u_lo jn, u_lo j) := by
                        intro z hz; change z ∈ {u_hi j, u_lo jn, u_lo j}; rw [← hVj]; exact hz.2
                      have hComb : l₁ • wL j (z_a j) + l₂ • wL jn (z_a jn) =
                          (l₁ * s_fn j + l₂ * s_fn jn) • u_hi j +
                          (l₂ * (1 - s_fn jn)) • u_lo jn + (l₁ * (1 - s_fn j)) • u_lo j := by
                        rw [hw_j, hw_jn, ← huhi_eq]
                        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
                      rw [hComb] at hxInter
                      have hM := pos_weight_mem_of_uniqueBary _ hUj hSubS (by nlinarith) hxInter
                      rw [hVj]
                      rintro z (rfl | rfl | rfl)
                      · exact (hM.1 (by linarith [mul_pos hl₁_pos hs_j.1, mul_pos hl₂_pos hs_jn.1])).1
                      · exact (hM.2.1 (mul_pos hl₂_pos (by linarith [hs_jn.2]))).1
                      · exact (hM.2.2 (mul_pos hl₁_pos (by linarith [hs_j.2]))).1
              have hSubHull : surfTriHull (τ j) ⊆ surfTriHull (τ k) := convexHull_mono hVertsSub
              have hτ_eq : τ k = τ j := (hτ_spec j).2.1 (τ k) (hτ_spec k).1
                (Set.Subset.trans (hτ_seg j) hSubHull)
              have hSegEq : segment ℝ (W_γ[j.val]'j.isLt) (W_γ[jn.val]'jn.isLt) =
                  segment ℝ (W_γ[k.val]'k.isLt) (W_γ[kn.val]'kn.isLt) := by
                rw [← (hτ_spec j).2.2.1, ← (hτ_spec k).2.2.1, hτ_eq]
              have hj_mem : j = k ∨ j = kn :=
                hW_mem_seg j k (hSegEq ▸ left_mem_segment ℝ _ _)
              have hjn_mem : jn = k ∨ jn = kn :=
                hW_mem_seg jn k (hSegEq ▸ right_mem_segment ℝ _ _)
              have hj_eq_kn : j = kn := hj_mem.resolve_left hjk
              rcases hjn_mem with hjn_k | hjn_kn
              · exact hNot_both_adj j k hj_eq_kn hjn_k.symm
              · exact hW_adj_ne j (congrArg (fun idx : Fin W_γ.length => W_γ[idx.val]'idx.isLt)
                  (hj_eq_kn.trans hjn_kn.symm))
      · intro x hxSeg
        refine ⟨(convex_convexHull ℝ _).segment_subset (hwL_in_τ k).1 (hwL_in_τ k).2 hxSeg, ?_⟩
        rw [hPlEdge_ofFn]
        exact Set.mem_iUnion.mpr ⟨k, hxSeg⟩

    refine ⟨hVa_slab, hNS_inter, ?_⟩
    intro k
    let kn := nextIdx k
    let U1_k := surfCarrier (upperSliceTrisAt Q W_γ u_lo u_hi z_a k)
    let U2_k := surfCarrier (lowerSliceTrisAt Q W_γ u_lo u_hi z_a k)
    have hDiffSub : ∀ S : Set R3, S ⊆ surfTriHull (τ k) →
        S \ plEdgeUnion V_a = S \ segment ℝ (wL k (z_a k)) (wL kn (z_a kn)) := by
      intro S hS
      ext x
      simp only [Set.mem_sdiff]
      refine and_congr_right fun hxS => not_congr ?_
      have hxτ : x ∈ surfTriHull (τ k) := hS hxS
      have hEq := congrArg (x ∈ ·) (hSlice_inter k)
      simpa [hxτ] using hEq

    obtain ⟨hB1, hB2, hB3, hB4⟩ := hτ_verts_cases k
    refine ⟨hSlice_inter k, ?_⟩
    by_cases hkQ : W_γ[k.val]'k.isLt = Q
    · obtain ⟨hkn_ne, hVk, hUk⟩ := hB1 hkQ
      obtain ⟨hlo_z, hhi_z, hs_kn, hw_kn, _⟩ := hwL_act kn hkn_ne
      have hHullτ : surfTriHull (τ k) = surfTriHull (Q, u_lo kn, u_hi kn) := by
        dsimp only [surfTriHull]; rw [hVk]; rfl
      have hU1_eq : U1_k = surfTriHull (Q, wL kn (z_a kn), u_hi kn) := by
        dsimp only [U1_k, upperSliceTrisAt]; rw [hDecT hkQ]; simp only [↓reduceIte, hCar1]; rfl
      have hU2_eq : U2_k = surfTriHull (Q, u_lo kn, wL kn (z_a kn)) := by
        dsimp only [U2_k, lowerSliceTrisAt]; rw [hDecT hkQ]; simp only [↓reduceIte, hCar1]; rfl
      obtain ⟨hSub2, hSub1, hCov, hPre2, hp1_in2, hPre1, hp2_in1⟩ :=
        one_edge_template Q (u_lo kn) (u_hi kn) hUk hs_kn
      rw [← hw_kn] at hSub2 hSub1 hCov hPre2 hp1_in2 hPre1 hp2_in1
      rw [← hHullτ] at hSub2 hSub1 hCov
      have hSubU1 : U1_k ⊆ surfTriHull (τ k) := hU1_eq.symm ▸ hSub1
      have hSubU2 : U2_k ⊆ surfTriHull (τ k) := hU2_eq.symm ▸ hSub2
      have hSegQ : segment ℝ (wL k (z_a k)) (wL kn (z_a kn)) = segment ℝ Q (wL kn (z_a kn)) := by
        rw [hwL_Q k hkQ]
      have hU1_diff : U1_k \ plEdgeUnion V_a = surfTriHull (Q, wL kn (z_a kn), u_hi kn) \ segment ℝ Q (wL kn (z_a kn)) := by
        rw [hDiffSub U1_k hSubU1, hU1_eq, hSegQ]
      have hU2_diff : U2_k \ plEdgeUnion V_a = surfTriHull (Q, u_lo kn, wL kn (z_a kn)) \ segment ℝ Q (wL kn (z_a kn)) := by
        rw [hDiffSub U2_k hSubU2, hU2_eq, hSegQ]
      refine ⟨hSubU1, hSubU2, ?_, ⟨u_hi kn, hU1_diff.symm ▸ hp2_in1⟩, hU1_diff.symm ▸ hPre1, ?_,
        ⟨u_lo kn, hU2_diff.symm ▸ hp1_in2⟩, hU2_diff.symm ▸ hPre2, ?_⟩
      · change surfTriHull (τ k) ⊆ U1_k ∪ U2_k
        rw [hU1_eq, hU2_eq, Set.union_comm]; exact hCov
      · intro v hv hgt
        rw [hVk] at hv
        rcases hv with rfl | rfl | rfl
        · linarith
        · linarith
        · exact hU1_diff.symm ▸ hp2_in1
      · intro v hv hlt
        rw [hVk] at hv
        rcases hv with rfl | rfl | rfl
        · linarith
        · exact hU2_diff.symm ▸ hp1_in2
        · linarith
    · by_cases hknQ : W_γ[kn.val]'kn.isLt = Q
      · obtain ⟨hVk, hUk⟩ := hB2 hkQ hknQ
        obtain ⟨hlo_z, hhi_z, hs_k, hw_k, _⟩ := hwL_act k hkQ
        have hHullτ : surfTriHull (τ k) = surfTriHull (Q, u_lo k, u_hi k) := by
          dsimp only [surfTriHull]; rw [hVk]; rfl
        have hU1_eq : U1_k = surfTriHull (Q, wL k (z_a k), u_hi k) := by
          dsimp only [U1_k, upperSliceTrisAt]
          rw [hDecF hkQ, hDecT hknQ]; simp only [Bool.false_eq_true, ↓reduceIte, hCar1]; rfl
        have hU2_eq : U2_k = surfTriHull (Q, u_lo k, wL k (z_a k)) := by
          dsimp only [U2_k, lowerSliceTrisAt]
          rw [hDecF hkQ, hDecT hknQ]; simp only [Bool.false_eq_true, ↓reduceIte, hCar1]; rfl
        obtain ⟨hSub2, hSub1, hCov, hPre2, hp1_in2, hPre1, hp2_in1⟩ :=
          one_edge_template Q (u_lo k) (u_hi k) hUk hs_k
        rw [← hw_k] at hSub2 hSub1 hCov hPre2 hp1_in2 hPre1 hp2_in1
        rw [← hHullτ] at hSub2 hSub1 hCov
        have hSubU1 : U1_k ⊆ surfTriHull (τ k) := hU1_eq.symm ▸ hSub1
        have hSubU2 : U2_k ⊆ surfTriHull (τ k) := hU2_eq.symm ▸ hSub2
        have hSegQ : segment ℝ (wL k (z_a k)) (wL kn (z_a kn)) = segment ℝ Q (wL k (z_a k)) := by
          rw [hwL_Q kn hknQ, segment_symm]
        have hU1_diff : U1_k \ plEdgeUnion V_a = surfTriHull (Q, wL k (z_a k), u_hi k) \ segment ℝ Q (wL k (z_a k)) := by
          rw [hDiffSub U1_k hSubU1, hU1_eq, hSegQ]
        have hU2_diff : U2_k \ plEdgeUnion V_a = surfTriHull (Q, u_lo k, wL k (z_a k)) \ segment ℝ Q (wL k (z_a k)) := by
          rw [hDiffSub U2_k hSubU2, hU2_eq, hSegQ]
        refine ⟨hSubU1, hSubU2, ?_, ⟨u_hi k, hU1_diff.symm ▸ hp2_in1⟩, hU1_diff.symm ▸ hPre1, ?_,
          ⟨u_lo k, hU2_diff.symm ▸ hp1_in2⟩, hU2_diff.symm ▸ hPre2, ?_⟩
        · change surfTriHull (τ k) ⊆ U1_k ∪ U2_k
          rw [hU1_eq, hU2_eq, Set.union_comm]; exact hCov
        · intro v hv hgt
          rw [hVk] at hv
          rcases hv with rfl | rfl | rfl
          · linarith
          · linarith
          · exact hU1_diff.symm ▸ hp2_in1
        · intro v hv hlt
          rw [hVk] at hv
          rcases hv with rfl | rfl | rfl
          · linarith
          · exact hU2_diff.symm ▸ hp1_in2
          · linarith
      · obtain ⟨hlo_zk, hhi_zk, hs_k, hw_k, _⟩ := hwL_act k hkQ
        obtain ⟨hlo_zkn, hhi_zkn, hs_kn, hw_kn, _⟩ := hwL_act kn hknQ
        by_cases hulo_eq : u_lo k = u_lo kn
        · obtain ⟨_, hVk, hUk⟩ := hB3 hkQ hknQ hulo_eq
          have hHullτ : surfTriHull (τ k) = surfTriHull (u_lo k, u_hi k, u_hi kn) := by
            dsimp only [surfTriHull]; rw [hVk]; rfl
          have hU1_eq : U1_k = surfTriHull (wL k (z_a k), u_hi k, u_hi kn) ∪
              surfTriHull (wL k (z_a k), u_hi kn, wL kn (z_a kn)) := by
            dsimp only [U1_k, upperSliceTrisAt]
            rw [hDecF hkQ, hDecF hknQ, hDecT hulo_eq]
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact hCar2 _ _
          have hU2_eq : U2_k = surfTriHull (u_lo k, wL k (z_a k), wL kn (z_a kn)) := by
            dsimp only [U2_k, lowerSliceTrisAt]
            rw [hDecF hkQ, hDecF hknQ, hDecT hulo_eq]
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact hCar1 _
          obtain ⟨hSub2, hSub1, hCov, hPre2, hp0_in2, hPre1, hp1_in1, hp2_in1⟩ :=
            two_edge_template (u_lo k) (u_hi k) (u_hi kn) hUk hs_k hs_kn
          have hw_kn' : (1 - s_fn kn) • u_lo k + s_fn kn • u_hi kn = wL kn (z_a kn) := by
            rw [hulo_eq, ← hw_kn]
          rw [← hw_k, hw_kn'] at hSub2 hSub1 hCov hPre2 hp0_in2 hPre1 hp1_in1 hp2_in1
          rw [← hHullτ] at hSub2 hSub1 hCov
          have hSubU1 : U1_k ⊆ surfTriHull (τ k) := hU1_eq.symm ▸ hSub1
          have hSubU2 : U2_k ⊆ surfTriHull (τ k) := hU2_eq.symm ▸ hSub2
          have hU1_diff := (hDiffSub U1_k hSubU1).trans (by rw [hU1_eq])
          have hU2_diff := (hDiffSub U2_k hSubU2).trans (by rw [hU2_eq])
          refine ⟨hSubU1, hSubU2, ?_, ⟨u_hi k, hU1_diff.symm ▸ hp1_in1⟩, hU1_diff.symm ▸ hPre1, ?_,
            ⟨u_lo k, hU2_diff.symm ▸ hp0_in2⟩, hU2_diff.symm ▸ hPre2, ?_⟩
          · change surfTriHull (τ k) ⊆ U1_k ∪ U2_k
            rw [hU1_eq, hU2_eq, Set.union_comm]; exact hCov
          · intro v hv hgt
            rw [hVk] at hv
            rcases hv with rfl | rfl | rfl
            · linarith
            · exact hU1_diff.symm ▸ hp1_in1
            · exact hU1_diff.symm ▸ hp2_in1
          · intro v hv hlt
            rw [hVk] at hv
            rcases hv with rfl | rfl | rfl
            · exact hU2_diff.symm ▸ hp0_in2
            · linarith
            · linarith
        · obtain ⟨huhi_eq, hVk, hUk⟩ := hB4 hkQ hknQ hulo_eq
          have hHullτ : surfTriHull (τ k) = surfTriHull (u_hi k, u_lo kn, u_lo k) := by
            dsimp only [surfTriHull]; rw [hVk]; rfl
          have ht1 : 1 - s_fn kn ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hs_kn.2], by linarith [hs_kn.1]⟩
          have ht2 : 1 - s_fn k ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hs_k.2], by linarith [hs_k.1]⟩
          obtain ⟨hSub1, hSub2, hCov, hPre1, hp0_in1, hPre2, hp1_in2, hp2_in2⟩ :=
            two_edge_template (u_hi k) (u_lo kn) (u_lo k) hUk ht1 ht2
          have hq1 : (1 - (1 - s_fn kn)) • u_hi k + (1 - s_fn kn) • u_lo kn = wL kn (z_a kn) := by
            rw [sub_sub_cancel, huhi_eq, hw_kn]; abel
          have hq2 : (1 - (1 - s_fn k)) • u_hi k + (1 - s_fn k) • u_lo k = wL k (z_a k) := by
            rw [sub_sub_cancel, hw_k]; abel
          rw [hq1, hq2] at hSub1 hSub2 hCov hPre1 hp0_in1 hPre2 hp1_in2 hp2_in2
          rw [← hHullτ] at hSub1 hSub2 hCov
          have hU1_eq : U1_k = surfTriHull (u_hi k, wL kn (z_a kn), wL k (z_a k)) := by
            dsimp only [U1_k, upperSliceTrisAt]
            rw [hDecF hkQ, hDecF hknQ, hDecF hulo_eq]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hCar1]
            exact hull_perm02 _ _ _
          have hU2_eq : U2_k = surfTriHull (wL kn (z_a kn), u_lo kn, u_lo k) ∪
              surfTriHull (wL kn (z_a kn), u_lo k, wL k (z_a k)) := by
            dsimp only [U2_k, lowerSliceTrisAt]
            rw [hDecF hkQ, hDecF hknQ, hDecF hulo_eq]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hCar2, hull_perm02 (u_lo k) (u_lo kn) (wL kn (z_a kn)),
              hull_perm01 (u_lo k) (wL kn (z_a kn)) (wL k (z_a k))]
          have hSubU1 : U1_k ⊆ surfTriHull (τ k) := hU1_eq.symm ▸ hSub1
          have hSubU2 : U2_k ⊆ surfTriHull (τ k) := hU2_eq.symm ▸ hSub2
          have hSegSym : segment ℝ (wL k (z_a k)) (wL kn (z_a kn)) =
              segment ℝ (wL kn (z_a kn)) (wL k (z_a k)) := segment_symm ℝ _ _
          have hU1_diff : U1_k \ plEdgeUnion V_a =
              surfTriHull (u_hi k, wL kn (z_a kn), wL k (z_a k)) \
                segment ℝ (wL kn (z_a kn)) (wL k (z_a k)) := by
            rw [hDiffSub U1_k hSubU1, hU1_eq, hSegSym]
          have hU2_diff : U2_k \ plEdgeUnion V_a =
              (surfTriHull (wL kn (z_a kn), u_lo kn, u_lo k) ∪
               surfTriHull (wL kn (z_a kn), u_lo k, wL k (z_a k))) \
                segment ℝ (wL kn (z_a kn)) (wL k (z_a k)) := by
            rw [hDiffSub U2_k hSubU2, hU2_eq, hSegSym]
          refine ⟨hSubU1, hSubU2, ?_, ⟨u_hi k, hU1_diff.symm ▸ hp0_in1⟩, hU1_diff.symm ▸ hPre1, ?_,
            ⟨u_lo kn, hU2_diff.symm ▸ hp1_in2⟩, hU2_diff.symm ▸ hPre2, ?_⟩
          · change surfTriHull (τ k) ⊆ U1_k ∪ U2_k
            rw [hU1_eq, hU2_eq]; exact hCov
          · intro v hv hgt
            rw [hVk] at hv
            rcases hv with rfl | rfl | rfl
            · exact hU1_diff.symm ▸ hp0_in1
            · linarith
            · linarith
          · intro v hv hlt
            rw [hVk] at hv
            rcases hv with rfl | rfl | rfl
            · linarith
            · exact hU2_diff.symm ▸ hp1_in2
            · exact hU2_diff.symm ▸ hp2_in2

  clear punctured_edge_props one_edge_template two_edge_template

  
  have hNS_props : ∀ t ∈ nonSliceTris K W_γ,
      let cent := (1 / 3 : ℝ) • t.1 + (1 / 3 : ℝ) • t.2.1 + (1 / 3 : ℝ) • t.2.2
      IsPreconnected (surfTriHull t \ plEdgeUnion W_γ) ∧
      cent ∈ surfTriHull t \ plEdgeUnion W_γ := by
    intro t htNS cent
    have htK : t ∈ K := (List.mem_filter.mp htNS).1
    have htNotSlice : ∀ k : Fin W_γ.length,
        ¬ (segment ℝ (W_γ[k.val]'k.isLt) (W_γ[(nextIdx k).val]'(nextIdx k).isLt) ⊆ surfTriHull t) :=
      hOfDecT (List.mem_filter.mp htNS).2
    have hSubQ : surfTriHull t ∩ plEdgeUnion W_γ ⊆ {Q} := hNonSlice_W t htK htNotSlice
    have hUt : UniqueBary t := fun a₀ a₁ a₂ b₀ b₁ b₂ ha hb hE =>
      bary_unique_of_not_collinear t (hConfK.2.1 t htK) ha hb hE
    by_cases hQ_in : Q ∈ surfTriHull t ∩ plEdgeUnion W_γ
    · have hDiffEq : surfTriHull t \ plEdgeUnion W_γ = surfTriHull t \ {Q} := by
        ext x
        simp only [Set.mem_sdiff, Set.mem_singleton_iff]
        refine and_congr_right fun hxt => not_congr ?_
        constructor
        · intro hxW; exact Set.mem_singleton_iff.mp (hSubQ ⟨hxt, hxW⟩)
        · rintro rfl; exact hQ_in.2
      rw [hDiffEq]
      have hQv : Q ∈ surfTriVerts t := hQ_vert t htK hQ_in.1
      simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hQv
      rcases hQv with h1 | h2 | h3
      · obtain ⟨hC, _, _, hCent⟩ := punctured_vert_props t.1 t.2.1 t.2.2 hUt
        rw [h1]; exact ⟨hC.isPreconnected, hCent⟩
      · obtain ⟨hC, _, _, hCent⟩ := punctured_vert_props t.2.1 t.2.2 t.1 (uniqueBary_rot _ _ _ hUt)
        have hHullRot : surfTriHull (t.2.1, t.2.2, t.1) = surfTriHull t := (hull_rot t.1 t.2.1 t.2.2).symm
        have hCentRot : (1 / 3 : ℝ) • t.2.1 + (1 / 3 : ℝ) • t.2.2 + (1 / 3 : ℝ) • t.1 = cent := by
          dsimp only [cent]; abel
        rw [hHullRot] at hC hCent
        rw [hCentRot] at hCent
        rw [h2]; exact ⟨hC.isPreconnected, hCent⟩
      · obtain ⟨hC, _, _, hCent⟩ := punctured_vert_props t.2.2 t.1 t.2.1
          (uniqueBary_rot _ _ _ (uniqueBary_rot _ _ _ hUt))
        have hHullRot : surfTriHull (t.2.2, t.1, t.2.1) = surfTriHull t :=
          ((hull_rot t.1 t.2.1 t.2.2).trans (hull_rot t.2.1 t.2.2 t.1)).symm
        have hCentRot : (1 / 3 : ℝ) • t.2.2 + (1 / 3 : ℝ) • t.1 + (1 / 3 : ℝ) • t.2.1 = cent := by
          dsimp only [cent]; abel
        rw [hHullRot] at hC hCent
        rw [hCentRot] at hCent
        rw [h3]; exact ⟨hC.isPreconnected, hCent⟩
    · have hDiffEq : surfTriHull t \ plEdgeUnion W_γ = surfTriHull t := by
        ext x
        simp only [Set.mem_sdiff, and_iff_left_iff_imp]
        intro hxt hxW
        have hxQ : x = Q := Set.mem_singleton_iff.mp (hSubQ ⟨hxt, hxW⟩)
        exact hQ_in (hxQ ▸ ⟨hxt, hxW⟩)
      rw [hDiffEq]
      refine ⟨(convex_convexHull ℝ _).isPreconnected, ?_⟩
      rw [bary3_iff]
      exact ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩

  have hNS_side :
      (∀ t ∈ nonSliceTris1 K W_γ S₁_open, surfTriHull t \ plEdgeUnion W_γ ⊆ S₁_open) ∧
      (∀ t ∈ nonSliceTris2 K W_γ S₁_open, surfTriHull t \ plEdgeUnion W_γ ⊆ S₂_open) := by
    have hSplitNS : ∀ t ∈ nonSliceTris K W_γ,
        surfTriHull t \ plEdgeUnion W_γ ⊆ S₁_open ∨
        surfTriHull t \ plEdgeUnion W_γ ⊆ S₂_open := by
      intro t htNS
      have htK : t ∈ K := (List.mem_filter.mp htNS).1
      let Ht := surfTriHull t \ plEdgeUnion W_γ
      have hSubK : Ht ⊆ S₁_open ∪ S₂_open := by
        rw [← hCarK_diff]
        intro x ⟨hxt, hxW⟩
        exact ⟨Set.mem_iUnion₂.mpr ⟨t, htK, hxt⟩, hxW⟩
      have hCovF : Ht ⊆ (S₁_open ∪ plEdgeUnion W_γ) ∪ (S₂_open ∪ plEdgeUnion W_γ) :=
        fun x hx => (hSubK hx).imp Or.inl Or.inl
      have hInterEmpty : Ht ∩ ((S₁_open ∪ plEdgeUnion W_γ) ∩ (S₂_open ∪ plEdgeUnion W_γ)) = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro x ⟨⟨_, hxNotW⟩, hx1 | hxW, hx2 | hxW⟩
        · exact Set.disjoint_left.mp hDisj_S hx1 hx2
        · exact hxNotW hxW
        · exact hxNotW hxW
        · exact hxNotW hxW
      rcases (isPreconnected_iff_subset_of_disjoint_closed.mp (hNS_props t htNS).1)
          _ _ hClosed_S1 hClosed_S2 hCovF hInterEmpty with h1 | h2
      · left; exact fun x hx => (h1 hx).resolve_right hx.2
      · right; exact fun x hx => (h2 hx).resolve_right hx.2
    constructor
    · intro t ht1
      obtain ⟨htNS, hDecC⟩ := List.mem_filter.mp ht1
      have hCentS1 : (1 / 3 : ℝ) • t.1 + (1 / 3 : ℝ) • t.2.1 + (1 / 3 : ℝ) • t.2.2 ∈ S₁_open :=
        hOfDecT hDecC
      have hCentHt := (hNS_props t htNS).2
      exact (hSplitNS t htNS).resolve_right fun hSub2 =>
        Set.disjoint_left.mp hDisj_S hCentS1 (hSub2 hCentHt)
    · intro t ht2
      obtain ⟨htNS, hDecC⟩ := List.mem_filter.mp ht2
      have hCentNotS1 : (1 / 3 : ℝ) • t.1 + (1 / 3 : ℝ) • t.2.1 + (1 / 3 : ℝ) • t.2.2 ∉ S₁_open := by
        intro hIn
        have hT := hDecT hIn
        rw [hT] at hDecC
        cases hDecC
      have hCentHt := (hNS_props t htNS).2
      exact (hSplitNS t htNS).resolve_left fun hSub1 => hCentNotS1 (hSub1 hCentHt)

  
  let z₀ : Fin W_γ.length → ℝ := fun _ => Q 2
  have hz₀_in : ∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q → z₀ k ∈ Set.Ioo (Q 2 - δ) (Q 2 + δ) :=
    fun _ _ => ⟨by linarith, by linarith⟩
  obtain ⟨_, _, hSlice_z₀⟩ := hSingleCut z₀ (fun _ _ => rfl) hz₀_in
  have hPl_z₀ : plEdgeUnion (List.ofFn (fun k : Fin W_γ.length => wL k (z₀ k))) = plEdgeUnion W_γ := by
    rw [hPlEdge_ofFn]
    simp only [z₀, hwL_z₀]
    rfl

  have hZ₀_heights : ∀ k : Fin W_γ.length,
      (∀ y ∈ surfCarrier (upperSliceTrisAt Q W_γ u_lo u_hi z₀ k) \ plEdgeUnion W_γ,
        Q 2 < y 2 ∧ y ∈ S₁_open) ∧
      (∀ y ∈ surfCarrier (lowerSliceTrisAt Q W_γ u_lo u_hi z₀ k) \ plEdgeUnion W_γ,
        y 2 < Q 2 ∧ y ∈ S₂_open) := by
    intro k
    let kn := nextIdx k
    have hVertGe : ∀ D ∈ upperSliceTrisAt Q W_γ u_lo u_hi z₀ k,
        ∀ v ∈ surfTriVerts D, Q 2 ≤ v 2 := by
      intro D hD v hv
      dsimp only [upperSliceTrisAt, z₀] at hD
      by_cases hkQ : W_γ[k.val]'k.isLt = Q
      · rw [hDecT hkQ] at hD
        simp only [↓reduceIte, List.mem_singleton] at hD; subst hD
        have hkn_ne := (hτ_verts_cases k).1 hkQ |>.1
        rcases hv with rfl | rfl | rfl
        · exact le_rfl
        · change Q 2 ≤ (wL kn (Q 2)) 2; rw [hwL_z₀ kn, (hW_verts kn).1]
        · exact le_of_lt (hStrad_u kn hkn_ne).2.2.2.1
      · rw [hDecF hkQ] at hD
        simp only [Bool.false_eq_true, ↓reduceIte] at hD
        by_cases hknQ : W_γ[kn.val]'kn.isLt = Q
        · rw [hDecT hknQ] at hD
          simp only [↓reduceIte, List.mem_singleton] at hD; subst hD
          rcases hv with rfl | rfl | rfl
          · exact le_rfl
          · change Q 2 ≤ (wL k (Q 2)) 2; rw [hwL_z₀ k, (hW_verts k).1]
          · exact le_of_lt (hStrad_u k hkQ).2.2.2.1
        · rw [hDecF hknQ] at hD
          simp only [Bool.false_eq_true, ↓reduceIte] at hD
          by_cases hulo : u_lo k = u_lo kn
          · rw [hDecT hulo] at hD
            simp only [↓reduceIte] at hD
            rcases List.mem_cons.mp hD with rfl | hD2
            · rcases hv with rfl | rfl | rfl
              · change Q 2 ≤ (wL k (Q 2)) 2; rw [hwL_z₀ k, (hW_verts k).1]
              · exact le_of_lt (hStrad_u k hkQ).2.2.2.1
              · exact le_of_lt (hStrad_u kn hknQ).2.2.2.1
            · simp only [List.mem_singleton] at hD2; subst hD2
              rcases hv with rfl | rfl | rfl
              · change Q 2 ≤ (wL k (Q 2)) 2; rw [hwL_z₀ k, (hW_verts k).1]
              · exact le_of_lt (hStrad_u kn hknQ).2.2.2.1
              · change Q 2 ≤ (wL kn (Q 2)) 2; rw [hwL_z₀ kn, (hW_verts kn).1]
          · rw [hDecF hulo] at hD
            simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hD; subst hD
            rcases hv with rfl | rfl | rfl
            · change Q 2 ≤ (wL k (Q 2)) 2; rw [hwL_z₀ k, (hW_verts k).1]
            · change Q 2 ≤ (wL kn (Q 2)) 2; rw [hwL_z₀ kn, (hW_verts kn).1]
            · exact le_of_lt (hStrad_u k hkQ).2.2.2.1
    have hVertLe : ∀ D ∈ lowerSliceTrisAt Q W_γ u_lo u_hi z₀ k,
        ∀ v ∈ surfTriVerts D, v 2 ≤ Q 2 := by
      intro D hD v hv
      dsimp only [lowerSliceTrisAt, z₀] at hD
      by_cases hkQ : W_γ[k.val]'k.isLt = Q
      · rw [hDecT hkQ] at hD
        simp only [↓reduceIte, List.mem_singleton] at hD; subst hD
        have hkn_ne := (hτ_verts_cases k).1 hkQ |>.1
        rcases hv with rfl | rfl | rfl
        · exact le_rfl
        · exact le_of_lt (hStrad_u kn hkn_ne).2.2.1
        · change (wL kn (Q 2)) 2 ≤ Q 2; rw [hwL_z₀ kn, (hW_verts kn).1]
      · rw [hDecF hkQ] at hD
        simp only [Bool.false_eq_true, ↓reduceIte] at hD
        by_cases hknQ : W_γ[kn.val]'kn.isLt = Q
        · rw [hDecT hknQ] at hD
          simp only [↓reduceIte, List.mem_singleton] at hD; subst hD
          rcases hv with rfl | rfl | rfl
          · exact le_rfl
          · exact le_of_lt (hStrad_u k hkQ).2.2.1
          · change (wL k (Q 2)) 2 ≤ Q 2; rw [hwL_z₀ k, (hW_verts k).1]
        · rw [hDecF hknQ] at hD
          simp only [Bool.false_eq_true, ↓reduceIte] at hD
          by_cases hulo : u_lo k = u_lo kn
          · rw [hDecT hulo] at hD
            simp only [↓reduceIte, List.mem_singleton] at hD; subst hD
            rcases hv with rfl | rfl | rfl
            · exact le_of_lt (hStrad_u k hkQ).2.2.1
            · change (wL k (Q 2)) 2 ≤ Q 2; rw [hwL_z₀ k, (hW_verts k).1]
            · change (wL kn (Q 2)) 2 ≤ Q 2; rw [hwL_z₀ kn, (hW_verts kn).1]
          · rw [hDecF hulo] at hD
            simp only [Bool.false_eq_true, ↓reduceIte] at hD
            rcases List.mem_cons.mp hD with rfl | hD2
            · rcases hv with rfl | rfl | rfl
              · exact le_of_lt (hStrad_u k hkQ).2.2.1
              · exact le_of_lt (hStrad_u kn hknQ).2.2.1
              · change (wL kn (Q 2)) 2 ≤ Q 2; rw [hwL_z₀ kn, (hW_verts kn).1]
            · simp only [List.mem_singleton] at hD2; subst hD2
              rcases hv with rfl | rfl | rfl
              · exact le_of_lt (hStrad_u k hkQ).2.2.1
              · change (wL kn (Q 2)) 2 ≤ Q 2; rw [hwL_z₀ kn, (hW_verts kn).1]
              · change (wL k (Q 2)) 2 ≤ Q 2; rw [hwL_z₀ k, (hW_verts k).1]
    have hHalfGe : Convex ℝ {y : R3 | Q 2 ≤ y 2} := by
      intro x₁ hx₁ x₂ hx₂ a b ha hb hab
      change Q 2 ≤ a * x₁ 2 + b * x₂ 2
      calc Q 2 = (a + b) * Q 2 := by rw [hab, one_mul]
        _ = a * Q 2 + b * Q 2 := by ring
        _ ≤ a * x₁ 2 + b * x₂ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hx₁ ha) (mul_le_mul_of_nonneg_left hx₂ hb)
    have hHalfLe : Convex ℝ {y : R3 | y 2 ≤ Q 2} := by
      intro x₁ hx₁ x₂ hx₂ a b ha hb hab
      change a * x₁ 2 + b * x₂ 2 ≤ Q 2
      calc a * x₁ 2 + b * x₂ 2
          ≤ a * Q 2 + b * Q 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hx₁ ha) (mul_le_mul_of_nonneg_left hx₂ hb)
        _ = (a + b) * Q 2 := by ring
        _ = Q 2 := by rw [hab, one_mul]
    constructor
    · rintro y ⟨hyU1, hyNotW⟩
      have hyτ : y ∈ surfTriHull (τ k) := (hSlice_z₀ k).2.1 hyU1
      simp only [surfCarrier, Set.mem_iUnion] at hyU1
      rcases hyU1 with ⟨D, hD, hyD⟩
      have hy_ge : Q 2 ≤ y 2 := convexHull_min (hVertGe D hD) hHalfGe hyD
      have hy_ne : y 2 ≠ Q 2 := by
        intro hEqZ
        have hySeg : y ∈ segment ℝ (W_γ[k.val]'k.isLt) (W_γ[kn.val]'kn.isLt) := by
          rw [← (hτ_spec k).2.2.1]; exact ⟨hyτ, hEqZ⟩
        exact hyNotW (Set.mem_iUnion.mpr ⟨k, hySeg⟩)
      have hy_gt : Q 2 < y 2 := lt_of_le_of_ne hy_ge hy_ne.symm
      refine ⟨hy_gt, (hτ_spec k).2.2.2.1 ⟨⟨hyτ, ?_⟩, hy_gt⟩⟩
      intro hySeg
      exact hyNotW (Set.mem_iUnion.mpr ⟨k, hySeg⟩)
    · rintro y ⟨hyU2, hyNotW⟩
      have hyτ : y ∈ surfTriHull (τ k) := (hSlice_z₀ k).2.2.1 hyU2
      simp only [surfCarrier, Set.mem_iUnion] at hyU2
      rcases hyU2 with ⟨D, hD, hyD⟩
      have hy_le : y 2 ≤ Q 2 := convexHull_min (hVertLe D hD) hHalfLe hyD
      have hy_ne : y 2 ≠ Q 2 := by
        intro hEqZ
        have hySeg : y ∈ segment ℝ (W_γ[k.val]'k.isLt) (W_γ[kn.val]'kn.isLt) := by
          rw [← (hτ_spec k).2.2.1]; exact ⟨hyτ, hEqZ⟩
        exact hyNotW (Set.mem_iUnion.mpr ⟨k, hySeg⟩)
      have hy_lt : y 2 < Q 2 := lt_of_le_of_ne hy_le hy_ne
      refine ⟨hy_lt, (hτ_spec k).2.2.2.2 ⟨⟨hyτ, ?_⟩, hy_lt⟩⟩
      intro hySeg
      exact hyNotW (Set.mem_iUnion.mpr ⟨k, hySeg⟩)

  let U₁_0 := collarU1Trim K Q W_γ S₁_open u_lo u_hi z₀
  let U₂_0 := collarU2Trim K Q W_γ S₁_open u_lo u_hi z₀

  have hFlatEq :
      surfCarrier U₁_0 \ plEdgeUnion W_γ = S₁_open ∧
      surfCarrier U₂_0 \ plEdgeUnion W_γ = S₂_open := by
    have hSub1 : surfCarrier U₁_0 \ plEdgeUnion W_γ ⊆ S₁_open := by
      rintro y ⟨hyCar, hyNotW⟩
      dsimp only [U₁_0, collarU1Trim] at hyCar
      simp only [surfCarrier, Set.mem_iUnion, List.mem_append, List.mem_flatMap,
        List.mem_finRange, true_and] at hyCar
      rcases hyCar with ⟨t, ht1 | ⟨k, htU⟩, hyt⟩
      · exact hNS_side.1 t ht1 ⟨hyt, hyNotW⟩
      · exact ((hZ₀_heights k).1 y ⟨Set.mem_iUnion₂.mpr ⟨t, htU, hyt⟩, hyNotW⟩).2
    have hSub2 : surfCarrier U₂_0 \ plEdgeUnion W_γ ⊆ S₂_open := by
      rintro y ⟨hyCar, hyNotW⟩
      dsimp only [U₂_0, collarU2Trim] at hyCar
      simp only [surfCarrier, Set.mem_iUnion, List.mem_append, List.mem_flatMap,
        List.mem_finRange, true_and] at hyCar
      rcases hyCar with ⟨t, ht2 | ⟨k, htL⟩, hyt⟩
      · exact hNS_side.2 t ht2 ⟨hyt, hyNotW⟩
      · exact ((hZ₀_heights k).2 y ⟨Set.mem_iUnion₂.mpr ⟨t, htL, hyt⟩, hyNotW⟩).2
    have hCovK : surfCarrier K ⊆ surfCarrier U₁_0 ∪ surfCarrier U₂_0 := by
      intro y hyK
      simp only [surfCarrier, Set.mem_iUnion] at hyK
      rcases hyK with ⟨t, htK, hyt⟩
      by_cases hExk : ∃ k : Fin W_γ.length,
          segment ℝ (W_γ[k.val]'k.isLt) (W_γ[(nextIdx k).val]'(nextIdx k).isLt) ⊆ surfTriHull t
      · rcases hExk with ⟨k, hSegt⟩
        have ht_eq : t = τ k := (hτ_spec k).2.1 t htK hSegt
        rw [ht_eq] at hyt
        rcases (hSlice_z₀ k).2.2.2.1 hyt with hy1 | hy2
        · left
          simp only [surfCarrier, Set.mem_iUnion] at hy1 ⊢
          rcases hy1 with ⟨D, hD, hyD⟩
          exact ⟨D, List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, hD⟩), hyD⟩
        · right
          simp only [surfCarrier, Set.mem_iUnion] at hy2 ⊢
          rcases hy2 with ⟨D, hD, hyD⟩
          exact ⟨D, List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, hD⟩), hyD⟩
      · push Not at hExk
        have htNS : t ∈ nonSliceTris K W_γ :=
          List.mem_filter.mpr ⟨htK, hDecT hExk⟩
        by_cases hCent : ((1 / 3 : ℝ) • t.1 + (1 / 3 : ℝ) • t.2.1 + (1 / 3 : ℝ) • t.2.2) ∈ S₁_open
        · left
          have ht1 : t ∈ nonSliceTris1 K W_γ S₁_open := List.mem_filter.mpr ⟨htNS, hDecT hCent⟩
          exact Set.mem_iUnion₂.mpr ⟨t, List.mem_append_left _ ht1, hyt⟩
        · right
          have ht2 : t ∈ nonSliceTris2 K W_γ S₁_open :=
            List.mem_filter.mpr ⟨htNS, by rw [hDecF hCent]; rfl⟩
          exact Set.mem_iUnion₂.mpr ⟨t, List.mem_append_left _ ht2, hyt⟩
    constructor
    · apply Set.Subset.antisymm hSub1
      intro y hyS1
      have hyK_diff : y ∈ surfCarrier K \ plEdgeUnion W_γ := hCarK_diff.symm ▸ Or.inl hyS1
      rcases hCovK hyK_diff.1 with hy1 | hy2
      · exact ⟨hy1, hyK_diff.2⟩
      · exfalso
        exact Set.disjoint_left.mp hDisj_S hyS1 (hSub2 ⟨hy2, hyK_diff.2⟩)
    · apply Set.Subset.antisymm hSub2
      intro y hyS2
      have hyK_diff : y ∈ surfCarrier K \ plEdgeUnion W_γ := hCarK_diff.symm ▸ Or.inr hyS2
      rcases hCovK hyK_diff.1 with hy1 | hy2
      · exfalso
        exact Set.disjoint_left.mp hDisj_S (hSub1 ⟨hy1, hyK_diff.2⟩) hyS2
      · exact ⟨hy2, hyK_diff.2⟩

  
  obtain ⟨hVcut_slab, hNS_inter_cut, hSlice_cut⟩ := hSingleCut z_cut hz_root hz_act

  let ns1 := nonSliceTris1 K W_γ S₁_open
  let ns2 := nonSliceTris2 K W_γ S₁_open
  let ι₁ := Fin ns1.length ⊕ Fin W_γ.length
  let ι₂ := Fin ns2.length ⊕ Fin W_γ.length

  let C1_0 : ι₁ → Set R3 := Sum.elim
    (fun r => surfTriHull (ns1[r.val]'r.isLt))
    (fun k => surfCarrier (upperSliceTrisAt Q W_γ u_lo u_hi z₀ k))
  let C1_cut : ι₁ → Set R3 := Sum.elim
    (fun r => surfTriHull (ns1[r.val]'r.isLt))
    (fun k => surfCarrier (upperSliceTrisAt Q W_γ u_lo u_hi z_cut k))
  let parent₁ : ι₁ → R3 × R3 × R3 := Sum.elim (fun r => ns1[r.val]'r.isLt) τ

  let C2_0 : ι₂ → Set R3 := Sum.elim
    (fun r => surfTriHull (ns2[r.val]'r.isLt))
    (fun k => surfCarrier (lowerSliceTrisAt Q W_γ u_lo u_hi z₀ k))
  let C2_cut : ι₂ → Set R3 := Sum.elim
    (fun r => surfTriHull (ns2[r.val]'r.isLt))
    (fun k => surfCarrier (lowerSliceTrisAt Q W_γ u_lo u_hi z_cut k))
  let parent₂ : ι₂ → R3 × R3 × R3 := Sum.elim (fun r => ns2[r.val]'r.isLt) τ

  have hUnionEq1 : ∀ (z_fn : Fin W_γ.length → ℝ) (B : Set R3),
      surfCarrier (collarU1Trim K Q W_γ S₁_open u_lo u_hi z_fn) \ B =
        ⋃ i : ι₁,
          (Sum.elim (fun r : Fin ns1.length => surfTriHull (ns1[r.val]'r.isLt))
            (fun k : Fin W_γ.length => surfCarrier (upperSliceTrisAt Q W_γ u_lo u_hi z_fn k)) i \ B) := by
    intro z_fn B
    ext x
    simp only [Set.mem_sdiff, Set.mem_iUnion]
    constructor
    · rintro ⟨hxCar, hxB⟩
      rcases Set.mem_iUnion₂.mp hxCar with ⟨t, ht, hxt⟩
      rcases List.mem_append.mp ht with ht1 | htFlat
      · obtain ⟨r, hr_lt, rfl⟩ := List.mem_iff_getElem.mp ht1
        exact ⟨Sum.inl ⟨r, hr_lt⟩, hxt, hxB⟩
      · obtain ⟨k, _, htU⟩ := List.mem_flatMap.mp htFlat
        exact ⟨Sum.inr k, Set.mem_iUnion₂.mpr ⟨t, htU, hxt⟩, hxB⟩
    · rintro ⟨r | k, hxi, hxB⟩
      · exact ⟨Set.mem_iUnion₂.mpr ⟨ns1[r.val]'r.isLt,
          List.mem_append_left _ (List.getElem_mem _), hxi⟩, hxB⟩
      · rcases Set.mem_iUnion₂.mp hxi with ⟨t, htU, hxt⟩
        exact ⟨Set.mem_iUnion₂.mpr ⟨t,
          List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, htU⟩), hxt⟩, hxB⟩

  have hUnionEq2 : ∀ (z_fn : Fin W_γ.length → ℝ) (B : Set R3),
      surfCarrier (collarU2Trim K Q W_γ S₁_open u_lo u_hi z_fn) \ B =
        ⋃ i : ι₂,
          (Sum.elim (fun r : Fin ns2.length => surfTriHull (ns2[r.val]'r.isLt))
            (fun k : Fin W_γ.length => surfCarrier (lowerSliceTrisAt Q W_γ u_lo u_hi z_fn k)) i \ B) := by
    intro z_fn B
    ext x
    simp only [Set.mem_sdiff, Set.mem_iUnion]
    constructor
    · rintro ⟨hxCar, hxB⟩
      rcases Set.mem_iUnion₂.mp hxCar with ⟨t, ht, hxt⟩
      rcases List.mem_append.mp ht with ht2 | htFlat
      · obtain ⟨r, hr_lt, rfl⟩ := List.mem_iff_getElem.mp ht2
        exact ⟨Sum.inl ⟨r, hr_lt⟩, hxt, hxB⟩
      · obtain ⟨k, _, htL⟩ := List.mem_flatMap.mp htFlat
        exact ⟨Sum.inr k, Set.mem_iUnion₂.mpr ⟨t, htL, hxt⟩, hxB⟩
    · rintro ⟨r | k, hxi, hxB⟩
      · exact ⟨Set.mem_iUnion₂.mpr ⟨ns2[r.val]'r.isLt,
          List.mem_append_left _ (List.getElem_mem _), hxi⟩, hxB⟩
      · rcases Set.mem_iUnion₂.mp hxi with ⟨t, htL, hxt⟩
        exact ⟨Set.mem_iUnion₂.mpr ⟨t,
          List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, htL⟩), hxt⟩, hxB⟩

  have hParent1_K : ∀ i : ι₁, parent₁ i ∈ K ∧ C1_0 i ⊆ surfTriHull (parent₁ i) := by
    rintro (r | k)
    · have hm1 : ns1[r.val]'r.isLt ∈ ns1 := List.getElem_mem _
      have hmNS : ns1[r.val]'r.isLt ∈ nonSliceTris K W_γ := (List.mem_filter.mp hm1).1
      exact ⟨(List.mem_filter.mp hmNS).1, Set.Subset.rfl⟩
    · exact ⟨(hτ_spec k).1, (hSlice_z₀ k).2.1⟩

  have hParent2_K : ∀ i : ι₂, parent₂ i ∈ K ∧ C2_0 i ⊆ surfTriHull (parent₂ i) := by
    rintro (r | k)
    · have hm2 : ns2[r.val]'r.isLt ∈ ns2 := List.getElem_mem _
      have hmNS : ns2[r.val]'r.isLt ∈ nonSliceTris K W_γ := (List.mem_filter.mp hm2).1
      exact ⟨(List.mem_filter.mp hmNS).1, Set.Subset.rfl⟩
    · exact ⟨(hτ_spec k).1, (hSlice_z₀ k).2.2.1⟩

  have hHighInPiece : ∀ i : ι₁, ∀ v ∈ surfTriVerts (parent₁ i),
      Q 2 < v 2 → v ∈ C1_cut i \ plEdgeUnion V_γ_cut := by
    rintro (r | k) v hv hgt
    · dsimp only [parent₁] at hv
      have hm1 : ns1[r.val]'r.isLt ∈ ns1 := List.getElem_mem _
      have htK : ns1[r.val]'r.isLt ∈ K := (List.mem_filter.mp (List.mem_filter.mp hm1).1).1
      have hvFin : v ∈ surfVertFinset K := by
        simp only [surfVertFinset, List.mem_toFinset]
        refine List.mem_flatMap.mpr ⟨_, htK, ?_⟩
        simpa [surfTriVertList, surfTriVerts] using hv
      have hvSep := hVertSep4 v hvFin (fun h => by rw [h] at hgt; exact lt_irrefl _ hgt)
      have hv_z : Q 2 + 4 * δ ≤ v 2 := by
        have habs : |v 2 - Q 2| = v 2 - Q 2 := abs_of_pos (sub_pos.mpr hgt)
        linarith
      exact ⟨subset_convexHull ℝ _ hv, fun hMem => by linarith [(hVcut_slab v hMem).2]⟩
    · obtain ⟨_, _, _, _, _, _, hU1_hi, _, _, _⟩ := hSlice_cut k
      exact hU1_hi v hv hgt

  have hLowInPiece : ∀ i : ι₂, ∀ v ∈ surfTriVerts (parent₂ i),
      v 2 < Q 2 → v ∈ C2_cut i \ plEdgeUnion V_γ_cut := by
    rintro (r | k) v hv hlt
    · dsimp only [parent₂] at hv
      have hm2 : ns2[r.val]'r.isLt ∈ ns2 := List.getElem_mem _
      have htK : ns2[r.val]'r.isLt ∈ K := (List.mem_filter.mp (List.mem_filter.mp hm2).1).1
      have hvFin : v ∈ surfVertFinset K := by
        simp only [surfVertFinset, List.mem_toFinset]
        refine List.mem_flatMap.mpr ⟨_, htK, ?_⟩
        simpa [surfTriVertList, surfTriVerts] using hv
      have hvSep := hVertSep4 v hvFin (fun h => by rw [h] at hlt; exact lt_irrefl _ hlt)
      have hv_z : v 2 ≤ Q 2 - 4 * δ := by
        have habs : |v 2 - Q 2| = Q 2 - v 2 := by
          rw [abs_of_neg (sub_neg.mpr hlt)]; ring
        linarith
      exact ⟨subset_convexHull ℝ _ hv, fun hMem => by linarith [(hVcut_slab v hMem).1]⟩
    · obtain ⟨_, _, _, _, _, _, _, _, _, hU2_lo⟩ := hSlice_cut k
      exact hU2_lo v hv hlt

  have hNS_diff_eq : ∀ t ∈ nonSliceTris K W_γ,
      surfTriHull t \ plEdgeUnion V_γ_cut = surfTriHull t \ plEdgeUnion W_γ := by
    intro t htNS
    have hInter := hNS_inter_cut t htNS
    ext x
    simp only [Set.mem_sdiff]
    refine and_congr_right fun hxt => not_congr ?_
    have hEq := congrArg (x ∈ ·) hInter
    simpa [hxt] using hEq

  have hHalfLeQ : Convex ℝ {y : R3 | y 2 ≤ Q 2} := by
    intro x₁ hx₁ x₂ hx₂ a b ha hb hab
    change a * x₁ 2 + b * x₂ 2 ≤ Q 2
    calc a * x₁ 2 + b * x₂ 2
        ≤ a * Q 2 + b * Q 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hx₁ ha) (mul_le_mul_of_nonneg_left hx₂ hb)
      _ = (a + b) * Q 2 := by ring
      _ = Q 2 := by rw [hab, one_mul]

  have hHalfGeQ : Convex ℝ {y : R3 | Q 2 ≤ y 2} := by
    intro x₁ hx₁ x₂ hx₂ a b ha hb hab
    change Q 2 ≤ a * x₁ 2 + b * x₂ 2
    calc Q 2 = (a + b) * Q 2 := by rw [hab, one_mul]
      _ = a * Q 2 + b * Q 2 := by ring
      _ ≤ a * x₁ 2 + b * x₂ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hx₁ ha) (mul_le_mul_of_nonneg_left hx₂ hb)

  have hPre_U1 : IsPreconnected (surfCarrier U₁_cut \ plEdgeUnion V_γ_cut) := by
    rw [hUnionEq1 z_cut (plEdgeUnion V_γ_cut)]
    refine preconn_transfer C1_0 C1_cut (plEdgeUnion W_γ) (plEdgeUnion V_γ_cut)
      ?_ ?_ ?_ ?_ ?_
    · rw [← hUnionEq1 z₀ (plEdgeUnion W_γ), hFlatEq.1]
      exact hS1_pre
    · rintro (r | k)
      · exact hHullClosed _
      · exact hCarrierClosed _
    · rintro (r | k)
      · have hmNS : ns1[r.val]'r.isLt ∈ nonSliceTris K W_γ :=
          (List.mem_filter.mp (List.getElem_mem _)).1
        exact ⟨_, (hNS_props _ hmNS).2⟩
      · obtain ⟨_, _, _, _, hU1_ne, _, _, _, _, _⟩ := hSlice_z₀ k
        dsimp only [C1_0]
        rw [← hPl_z₀]
        exact hU1_ne
    · rintro (r | k)
      · have hmNS : ns1[r.val]'r.isLt ∈ nonSliceTris K W_γ :=
          (List.mem_filter.mp (List.getElem_mem _)).1
        change IsPreconnected (surfTriHull (ns1[r.val]'r.isLt) \ plEdgeUnion V_γ_cut)
        rw [hNS_diff_eq _ hmNS]
        exact (hNS_props _ hmNS).1
      · obtain ⟨_, _, _, _, _, hU1_pre, _, _, _, _⟩ := hSlice_cut k
        exact hU1_pre
    · intro i j ⟨x, hxi, hxj⟩
      have hexHigh : ∀ i' j' : ι₁,
          x ∈ C1_0 i' \ plEdgeUnion W_γ → x ∈ C1_0 j' \ plEdgeUnion W_γ →
          Q 2 < x 2 → ((C1_cut i' \ plEdgeUnion V_γ_cut) ∩ (C1_cut j' \ plEdgeUnion V_γ_cut)).Nonempty := by
        intro i' j' hi' hj' hx_gt
        have hxHull : x ∈ convexHull ℝ (surfTriVerts (parent₁ i') ∩ surfTriVerts (parent₁ j')) := by
          rw [← hConfK.2.2.2 (parent₁ i') (hParent1_K i').1 (parent₁ j') (hParent1_K j').1]
          exact ⟨(hParent1_K i').2 hi'.1, (hParent1_K j').2 hj'.1⟩
        have hexV : ∃ v ∈ surfTriVerts (parent₁ i') ∩ surfTriVerts (parent₁ j'), Q 2 < v 2 := by
          by_contra hAllLe
          push Not at hAllLe
          have hx_le : x 2 ≤ Q 2 := convexHull_min hAllLe hHalfLeQ hxHull
          linarith
        rcases hexV with ⟨v, ⟨hvi', hvj'⟩, hv_gt⟩
        exact ⟨v, hHighInPiece i' v hvi' hv_gt, hHighInPiece j' v hvj' hv_gt⟩
      rcases i with r₁ | k₁ <;> rcases j with r₂ | k₂
      · have hm1 : ns1[r₁.val]'r₁.isLt ∈ nonSliceTris K W_γ :=
          (List.mem_filter.mp (List.getElem_mem _)).1
        have hm2 : ns1[r₂.val]'r₂.isLt ∈ nonSliceTris K W_γ :=
          (List.mem_filter.mp (List.getElem_mem _)).1
        refine ⟨x, ?_, ?_⟩
        · change x ∈ surfTriHull (ns1[r₁.val]'r₁.isLt) \ plEdgeUnion V_γ_cut
          rwa [hNS_diff_eq _ hm1]
        · change x ∈ surfTriHull (ns1[r₂.val]'r₂.isLt) \ plEdgeUnion V_γ_cut
          rwa [hNS_diff_eq _ hm2]
      · exact hexHigh (Sum.inl r₁) (Sum.inr k₂) hxi hxj ((hZ₀_heights k₂).1 x hxj).1
      · exact hexHigh (Sum.inr k₁) (Sum.inl r₂) hxi hxj ((hZ₀_heights k₁).1 x hxi).1
      · exact hexHigh (Sum.inr k₁) (Sum.inr k₂) hxi hxj ((hZ₀_heights k₁).1 x hxi).1

  have hPre_U2 : IsPreconnected (surfCarrier U₂_cut \ plEdgeUnion V_γ_cut) := by
    rw [hUnionEq2 z_cut (plEdgeUnion V_γ_cut)]
    refine preconn_transfer C2_0 C2_cut (plEdgeUnion W_γ) (plEdgeUnion V_γ_cut)
      ?_ ?_ ?_ ?_ ?_
    · rw [← hUnionEq2 z₀ (plEdgeUnion W_γ), hFlatEq.2]
      exact hS2_pre
    · rintro (r | k)
      · exact hHullClosed _
      · exact hCarrierClosed _
    · rintro (r | k)
      · have hmNS : ns2[r.val]'r.isLt ∈ nonSliceTris K W_γ :=
          (List.mem_filter.mp (List.getElem_mem _)).1
        exact ⟨_, (hNS_props _ hmNS).2⟩
      · obtain ⟨_, _, _, _, _, _, _, hU2_ne, _, _⟩ := hSlice_z₀ k
        dsimp only [C2_0]
        rw [← hPl_z₀]
        exact hU2_ne
    · rintro (r | k)
      · have hmNS : ns2[r.val]'r.isLt ∈ nonSliceTris K W_γ :=
          (List.mem_filter.mp (List.getElem_mem _)).1
        change IsPreconnected (surfTriHull (ns2[r.val]'r.isLt) \ plEdgeUnion V_γ_cut)
        rw [hNS_diff_eq _ hmNS]
        exact (hNS_props _ hmNS).1
      · obtain ⟨_, _, _, _, _, _, _, _, hU2_pre, _⟩ := hSlice_cut k
        exact hU2_pre
    · intro i j ⟨x, hxi, hxj⟩
      have hexLow : ∀ i' j' : ι₂,
          x ∈ C2_0 i' \ plEdgeUnion W_γ → x ∈ C2_0 j' \ plEdgeUnion W_γ →
          x 2 < Q 2 → ((C2_cut i' \ plEdgeUnion V_γ_cut) ∩ (C2_cut j' \ plEdgeUnion V_γ_cut)).Nonempty := by
        intro i' j' hi' hj' hx_lt
        have hxHull : x ∈ convexHull ℝ (surfTriVerts (parent₂ i') ∩ surfTriVerts (parent₂ j')) := by
          rw [← hConfK.2.2.2 (parent₂ i') (hParent2_K i').1 (parent₂ j') (hParent2_K j').1]
          exact ⟨(hParent2_K i').2 hi'.1, (hParent2_K j').2 hj'.1⟩
        have hexV : ∃ v ∈ surfTriVerts (parent₂ i') ∩ surfTriVerts (parent₂ j'), v 2 < Q 2 := by
          by_contra hAllGe
          push Not at hAllGe
          have hx_ge : Q 2 ≤ x 2 := convexHull_min hAllGe hHalfGeQ hxHull
          linarith
        rcases hexV with ⟨v, ⟨hvi', hvj'⟩, hv_lt⟩
        exact ⟨v, hLowInPiece i' v hvi' hv_lt, hLowInPiece j' v hvj' hv_lt⟩
      rcases i with r₁ | k₁ <;> rcases j with r₂ | k₂
      · have hm1 : ns2[r₁.val]'r₁.isLt ∈ nonSliceTris K W_γ :=
          (List.mem_filter.mp (List.getElem_mem _)).1
        have hm2 : ns2[r₂.val]'r₂.isLt ∈ nonSliceTris K W_γ :=
          (List.mem_filter.mp (List.getElem_mem _)).1
        refine ⟨x, ?_, ?_⟩
        · change x ∈ surfTriHull (ns2[r₁.val]'r₁.isLt) \ plEdgeUnion V_γ_cut
          rwa [hNS_diff_eq _ hm1]
        · change x ∈ surfTriHull (ns2[r₂.val]'r₂.isLt) \ plEdgeUnion V_γ_cut
          rwa [hNS_diff_eq _ hm2]
      · exact hexLow (Sum.inl r₁) (Sum.inr k₂) hxi hxj ((hZ₀_heights k₂).2 x hxj).1
      · exact hexLow (Sum.inr k₁) (Sum.inl r₂) hxi hxj ((hZ₀_heights k₁).2 x hxi).1
      · exact hexLow (Sum.inr k₁) (Sum.inr k₂) hxi hxj ((hZ₀_heights k₁).2 x hxi).1

  let k₀ : Fin W_γ.length := ⟨0, hm_pos⟩
  have hNe_U1 : (surfCarrier U₁_cut \ plEdgeUnion V_γ_cut).Nonempty := by
    obtain ⟨_, _, _, _, ⟨u, hu⟩, _, _, _, _, _⟩ := hSlice_cut k₀
    rw [hUnionEq1 z_cut (plEdgeUnion V_γ_cut)]
    exact ⟨u, Set.mem_iUnion.mpr ⟨Sum.inr k₀, hu⟩⟩

  have hNe_U2 : (surfCarrier U₂_cut \ plEdgeUnion V_γ_cut).Nonempty := by
    obtain ⟨_, _, _, _, _, _, _, ⟨u, hu⟩, _, _⟩ := hSlice_cut k₀
    rw [hUnionEq2 z_cut (plEdgeUnion V_γ_cut)]
    exact ⟨u, Set.mem_iUnion.mpr ⟨Sum.inr k₀, hu⟩⟩

  exact ⟨hNe_U1, hPre_U1, hNe_U2, hPre_U2⟩


theorem slanted_hemisphere_fixed_and_collar_wall_decomp : ∀ (K : List (R3 × R3 × R3)) (Q : R3) (W_γ : List R3) (S₁_open S₂_open : Set R3)
      (u_lo u_hi : Fin W_γ.length → R3) (δ : ℝ),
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
      0 < δ →
      (∀ v ∈ surfVertFinset K, v ≠ Q → 4 * δ ≤ |v 2 - Q 2|) →
      let wL := wLiftAtZ Q W_γ u_lo u_hi
      ∃ S₁_fixed S₂_fixed : Set R3,
        (∀ x ∈ S₁_fixed,
          x ∈ surfCarrier (nonSliceTris K W_γ) ∨
          2 * δ ≤ |x 2 - Q 2| ∨
          ∃ a b : Fin W_γ.length,
            W_γ[a.val]'a.isLt = Q ∧
            W_γ[b.val]'b.isLt ≠ Q ∧
            (b.val = (a.val + 1) % W_γ.length ∨ a.val = (b.val + 1) % W_γ.length) ∧
            x ∈ convexHull ℝ ({Q, wL b (Q 2 + 2 * δ), u_hi b} : Set R3)) ∧
        (∀ x ∈ S₂_fixed,
          x ∈ surfCarrier (nonSliceTris K W_γ) ∨
          2 * δ ≤ |x 2 - Q 2| ∨
          ∃ a b : Fin W_γ.length,
            W_γ[a.val]'a.isLt = Q ∧
            W_γ[b.val]'b.isLt ≠ Q ∧
            (b.val = (a.val + 1) % W_γ.length ∨ a.val = (b.val + 1) % W_γ.length) ∧
            x ∈ convexHull ℝ ({Q, u_lo b, wL b (Q 2 - 2 * δ)} : Set R3)) ∧
        (∀ z_cut : Fin W_γ.length → ℝ,
          (∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt = Q → z_cut k = Q 2) →
          (∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q → z_cut k ∈ Set.Ioo (Q 2 - δ) (Q 2 + δ)) →
          surfCarrier (collarU1Trim K Q W_γ S₁_open u_lo u_hi z_cut) =
            S₁_fixed ∪
              (⋃ k : Fin W_γ.length,
                let kn : Fin W_γ.length :=
                  ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
                wCollarWallSet Q W_γ u_lo u_hi z_cut (fun _ => Q 2 + 2 * δ) k kn) ∧
          surfCarrier (collarU2Trim K Q W_γ S₁_open u_lo u_hi z_cut) =
            S₂_fixed ∪
              (⋃ k : Fin W_γ.length,
                let kn : Fin W_γ.length :=
                  ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
                wCollarWallSet Q W_γ u_lo u_hi (fun _ => Q 2 - 2 * δ) z_cut k kn)) :=
by
  classical
  intro K Q W_γ S₁_open S₂_open u_lo u_hi δ
    _hConfK _hGenK hSlice hStrad_u hδ_pos hVertSep4
  dsimp only
  let wL := wLiftAtZ Q W_γ u_lo u_hi

  have hDecT : ∀ {P : Prop}, P → @decide P (Classical.propDecidable P) = true :=
    fun h => @decide_eq_true _ (Classical.propDecidable _) h
  have hDecF : ∀ {P : Prop}, ¬ P → @decide P (Classical.propDecidable P) = false :=
    fun h => @decide_eq_false _ (Classical.propDecidable _) h

  
  have hTriBary : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (p₀ p₁ p₂ : E),
      convexHull ℝ ({p₀, p₁, p₂} : Set E) =
        {x : E | ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧
          w₀ + w₁ + w₂ = 1 ∧ x = w₀ • p₀ + w₁ • p₁ + w₂ • p₂} := by
    intro E _ _ p₀ p₁ p₂
    let B : Set E := {x : E | ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧
      w₀ + w₁ + w₂ = 1 ∧ x = w₀ • p₀ + w₁ • p₁ + w₂ • p₂}
    apply Set.Subset.antisymm
    · refine convexHull_min ?_ ?_
      · rintro x (rfl | rfl | rfl)
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · rintro x₁ ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, has, rfl⟩
          x₂ ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hbs, rfl⟩ a b ha hb hab
        refine ⟨a * a₀ + b * b₀, a * a₁ + b * b₁, a * a₂ + b * b₂,
          by positivity, by positivity, by positivity, by nlinarith, ?_⟩
        module
    · rintro x ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
      have hConv : Convex ℝ (convexHull ℝ ({p₀, p₁, p₂} : Set E)) := convex_convexHull ℝ _
      have hp₀ : p₀ ∈ convexHull ℝ ({p₀, p₁, p₂} : Set E) := subset_convexHull ℝ _ (by simp)
      have hp₁ : p₁ ∈ convexHull ℝ ({p₀, p₁, p₂} : Set E) := subset_convexHull ℝ _ (by simp)
      have hp₂ : p₂ ∈ convexHull ℝ ({p₀, p₁, p₂} : Set E) := subset_convexHull ℝ _ (by simp)
      by_cases h12 : w₁ + w₂ = 0
      · have hw₁0 : w₁ = 0 := by linarith
        have hw₂0 : w₂ = 0 := by linarith
        have hw₀1 : w₀ = 1 := by linarith
        simpa [hw₁0, hw₂0, hw₀1] using hp₀
      · have h12_pos : 0 < w₁ + w₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
        have h12_ne : w₁ + w₂ ≠ 0 := ne_of_gt h12_pos
        let q : E := (w₁ / (w₁ + w₂)) • p₁ + (w₂ / (w₁ + w₂)) • p₂
        have hq : q ∈ convexHull ℝ ({p₀, p₁, p₂} : Set E) := by
          refine hConv hp₁ hp₂ (div_nonneg hw₁ (le_of_lt h12_pos))
            (div_nonneg hw₂ (le_of_lt h12_pos)) ?_
          field_simp [h12_ne]
        have hx_eq : w₀ • p₀ + w₁ • p₁ + w₂ • p₂ = w₀ • p₀ + (w₁ + w₂) • q := by
          dsimp only [q]
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12_ne,
            mul_div_cancel₀ _ h12_ne, add_assoc]
        rw [hx_eq]
        exact hConv hp₀ hq hw₀ (le_of_lt h12_pos) (by linarith)

  have hTriHullPerm : ∀ (t₁ t₂ : R3 × R3 × R3),
      (∀ x : R3, x ∈ surfTriVerts t₁ ↔ x ∈ surfTriVerts t₂) →
      surfTriHull t₁ = surfTriHull t₂ := by
    intro t₁ t₂ h
    unfold surfTriHull
    congr 1
    ext x
    exact h x

  have hCarrierSingle : ∀ (T : R3 × R3 × R3), surfCarrier [T] = surfTriHull T := by
    intro T; ext x; simp [surfCarrier]

  have hCarrierPair : ∀ (T₁ T₂ : R3 × R3 × R3),
      surfCarrier [T₁, T₂] = surfTriHull T₁ ∪ surfTriHull T₂ := by
    intro T₁ T₂; ext x; simp [surfCarrier]

  have hSplitOneEdge : ∀ (p₀ p₁ p₂ : R3) (lam : ℝ), 0 < lam → lam < 1 →
      let m := (1 - lam) • p₁ + lam • p₂
      surfTriHull (p₀, p₁, p₂) = surfTriHull (p₀, p₁, m) ∪ surfTriHull (p₀, m, p₂) := by
    intro p₀ p₁ p₂ lam hlam0 hlam1 m
    have hlam_ne : lam ≠ 0 := ne_of_gt hlam0
    have h1lam_pos : 0 < 1 - lam := by linarith
    have h1lam_ne : 1 - lam ≠ 0 := ne_of_gt h1lam_pos
    apply Set.Subset.antisymm
    · intro x hx
      simp only [surfTriHull, surfTriVerts, hTriBary, Set.mem_setOf_eq] at hx
      rcases hx with ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
      rcases le_total ((1 - lam) * w₂) (lam * w₁) with hle | hle
      · left
        simp only [surfTriHull, surfTriVerts, hTriBary, Set.mem_setOf_eq]
        refine ⟨w₀, (lam * w₁ - (1 - lam) * w₂) / lam, w₂ / lam,
          hw₀, div_nonneg (by linarith) (le_of_lt hlam0),
          div_nonneg hw₂ (le_of_lt hlam0),
          by rw [show w₀ + (lam * w₁ - (1 - lam) * w₂) / lam + w₂ / lam = w₀ + w₁ + w₂ by
               field_simp [hlam_ne]; ring]; exact hsum,
          ?_⟩
        have hc1 : (lam * w₁ - (1 - lam) * w₂) / lam + (w₂ / lam) * (1 - lam) = w₁ := by
          field_simp [hlam_ne]; ring
        have hc2 : (w₂ / lam) * lam = w₂ := div_mul_cancel₀ w₂ hlam_ne
        dsimp only [m]
        rw [smul_add, smul_smul, smul_smul, hc2]
        calc w₀ • p₀ + w₁ • p₁ + w₂ • p₂
            = w₀ • p₀ + (((lam * w₁ - (1 - lam) * w₂) / lam +
                (w₂ / lam) * (1 - lam)) • p₁ + w₂ • p₂) := by
                rw [hc1, add_assoc]
          _ = w₀ • p₀ + ((lam * w₁ - (1 - lam) * w₂) / lam) • p₁ +
                (((w₂ / lam) * (1 - lam)) • p₁ + w₂ • p₂) := by
                rw [add_smul]; abel
      · right
        simp only [surfTriHull, surfTriVerts, hTriBary, Set.mem_setOf_eq]
        refine ⟨w₀, w₁ / (1 - lam), ((1 - lam) * w₂ - lam * w₁) / (1 - lam),
          hw₀, div_nonneg hw₁ (le_of_lt h1lam_pos),
          div_nonneg (by linarith) (le_of_lt h1lam_pos),
          by rw [show w₀ + w₁ / (1 - lam) + ((1 - lam) * w₂ - lam * w₁) / (1 - lam) = w₀ + w₁ + w₂ by
               field_simp [h1lam_ne]; ring]; exact hsum,
          ?_⟩
        have hc1 : (w₁ / (1 - lam)) * (1 - lam) = w₁ := div_mul_cancel₀ w₁ h1lam_ne
        have hc2 : (w₁ / (1 - lam)) * lam + ((1 - lam) * w₂ - lam * w₁) / (1 - lam) = w₂ := by
          field_simp [h1lam_ne]; ring
        dsimp only [m]
        rw [smul_add, smul_smul, smul_smul, hc1]
        calc w₀ • p₀ + w₁ • p₁ + w₂ • p₂
            = w₀ • p₀ + w₁ • p₁ +
                (((w₁ / (1 - lam)) * lam +
                  ((1 - lam) * w₂ - lam * w₁) / (1 - lam)) • p₂) := by
                rw [hc2]
          _ = w₀ • p₀ + (w₁ • p₁ + ((w₁ / (1 - lam)) * lam) • p₂) +
                (((1 - lam) * w₂ - lam * w₁) / (1 - lam)) • p₂ := by
                rw [add_smul]; abel
    · have hConv : Convex ℝ (surfTriHull (p₀, p₁, p₂)) := convex_convexHull ℝ _
      have hp₀ : p₀ ∈ surfTriHull (p₀, p₁, p₂) := subset_convexHull ℝ _ (by simp [surfTriVerts])
      have hp₁ : p₁ ∈ surfTriHull (p₀, p₁, p₂) := subset_convexHull ℝ _ (by simp [surfTriVerts])
      have hp₂ : p₂ ∈ surfTriHull (p₀, p₁, p₂) := subset_convexHull ℝ _ (by simp [surfTriVerts])
      have hm : m ∈ surfTriHull (p₀, p₁, p₂) :=
        hConv hp₁ hp₂ (le_of_lt h1lam_pos) (le_of_lt hlam0) (by ring)
      rintro x (hx1 | hx2)
      · exact convexHull_min (by rintro y (rfl | rfl | rfl) <;> assumption) hConv hx1
      · exact convexHull_min (by rintro y (rfl | rfl | rfl) <;> assumption) hConv hx2

  
  let corner2D : ℝ → ℝ → Set (ℝ × ℝ) :=
    fun a1 a2 => {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 / a1 + p.2 / a2 ≤ 1}
  let slab2D : ℝ → ℝ → ℝ → ℝ → Set (ℝ × ℝ) :=
    fun a1 a2 b1 b2 =>
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 1 ≤ p.1 / a1 + p.2 / a2 ∧ p.1 / b1 + p.2 / b2 ≤ 1}

  have hCorner2D : ∀ (a1 a2 : ℝ), 0 < a1 → 0 < a2 →
      convexHull ℝ ({(0, 0), (a1, 0), (0, a2)} : Set (ℝ × ℝ)) = corner2D a1 a2 := by
    intro a1 a2 ha1 ha2
    have ha1_ne : a1 ≠ 0 := ne_of_gt ha1
    have ha2_ne : a2 ≠ 0 := ne_of_gt ha2
    apply Set.Subset.antisymm
    · refine convexHull_min ?_ ?_
      · rintro p (rfl | rfl | rfl)
        · exact ⟨le_rfl, le_rfl, by simp⟩
        · exact ⟨le_of_lt ha1, le_rfl, by simp [div_self ha1_ne]⟩
        · exact ⟨le_rfl, le_of_lt ha2, by simp [div_self ha2_ne]⟩
      · rintro p ⟨hp1, hp2, hps⟩ q ⟨hq1, hq2, hqs⟩ a b ha hb hab
        refine ⟨by dsimp; nlinarith, by dsimp; nlinarith, ?_⟩
        dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        calc (a * p.1 + b * q.1) / a1 + (a * p.2 + b * q.2) / a2
            = a * (p.1 / a1 + p.2 / a2) + b * (q.1 / a1 + q.2 / a2) := by ring
          _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hps ha)
                (mul_le_mul_of_nonneg_left hqs hb)
          _ = 1 := by linarith
    · rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
      dsimp only at hx hy hxy
      rw [hTriBary]
      refine ⟨1 - x / a1 - y / a2, x / a1, y / a2, by linarith,
        div_nonneg hx (le_of_lt ha1), div_nonneg hy (le_of_lt ha2), by ring, ?_⟩
      ext <;> simp [smul_eq_mul] <;> field_simp [ha1_ne, ha2_ne]

  have hSlabDiagA : ∀ (a1 a2 b1 b2 : ℝ), 0 < a1 → a1 < b1 → 0 < a2 → a2 < b2 →
      convexHull ℝ ({(a1, 0), (b1, 0), (0, b2)} : Set (ℝ × ℝ)) ∪
        convexHull ℝ ({(a1, 0), (0, b2), (0, a2)} : Set (ℝ × ℝ)) = slab2D a1 a2 b1 b2 := by
    intro a1 a2 b1 b2 ha1 hab1 ha2 hab2
    have hb1 : 0 < b1 := lt_trans ha1 hab1
    have hb2 : 0 < b2 := lt_trans ha2 hab2
    have ha1_ne : a1 ≠ 0 := ne_of_gt ha1
    have ha2_ne : a2 ≠ 0 := ne_of_gt ha2
    have hb1_ne : b1 ≠ 0 := ne_of_gt hb1
    have hb2_ne : b2 ≠ 0 := ne_of_gt hb2
    have hd1 : 0 < b1 - a1 := by linarith
    have hd2 : 0 < b2 - a2 := by linarith
    have hd1_ne : b1 - a1 ≠ 0 := ne_of_gt hd1
    have hd2_ne : b2 - a2 ≠ 0 := ne_of_gt hd2
    have hConvSlab : Convex ℝ (slab2D a1 a2 b1 b2) := by
      rintro p ⟨hp1, hp2, hpa, hpb⟩ q ⟨hq1, hq2, hqa, hqb⟩ a b ha hb hab
      refine ⟨by dsimp; nlinarith, by dsimp; nlinarith, ?_, ?_⟩
      · dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        calc (1 : ℝ) = a * 1 + b * 1 := by linarith
          _ ≤ a * (p.1 / a1 + p.2 / a2) + b * (q.1 / a1 + q.2 / a2) :=
              add_le_add (mul_le_mul_of_nonneg_left hpa ha) (mul_le_mul_of_nonneg_left hqa hb)
          _ = (a * p.1 + b * q.1) / a1 + (a * p.2 + b * q.2) / a2 := by ring
      · dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        calc (a * p.1 + b * q.1) / b1 + (a * p.2 + b * q.2) / b2
            = a * (p.1 / b1 + p.2 / b2) + b * (q.1 / b1 + q.2 / b2) := by ring
          _ ≤ a * 1 + b * 1 :=
              add_le_add (mul_le_mul_of_nonneg_left hpb ha) (mul_le_mul_of_nonneg_left hqb hb)
          _ = 1 := by linarith
    have hp_a1 : (a1, (0 : ℝ)) ∈ slab2D a1 a2 b1 b2 :=
      ⟨le_of_lt ha1, le_rfl, by simp [div_self ha1_ne],
        by simp [le_of_lt ((div_lt_one hb1).mpr hab1)]⟩
    have hp_b1 : (b1, (0 : ℝ)) ∈ slab2D a1 a2 b1 b2 :=
      ⟨le_of_lt hb1, le_rfl, by simp [le_of_lt ((one_lt_div ha1).mpr hab1)],
        by simp [div_self hb1_ne]⟩
    have hp_b2 : ((0 : ℝ), b2) ∈ slab2D a1 a2 b1 b2 :=
      ⟨le_rfl, le_of_lt hb2, by simp [le_of_lt ((one_lt_div ha2).mpr hab2)],
        by simp [div_self hb2_ne]⟩
    have hp_a2 : ((0 : ℝ), a2) ∈ slab2D a1 a2 b1 b2 :=
      ⟨le_rfl, le_of_lt ha2, by simp [div_self ha2_ne],
        by simp [le_of_lt ((div_lt_one hb2).mpr hab2)]⟩
    apply Set.Subset.antisymm
    · rintro p (hp | hp)
      · exact convexHull_min (by rintro q (rfl | rfl | rfl) <;> assumption) hConvSlab hp
      · exact convexHull_min (by rintro q (rfl | rfl | rfl) <;> assumption) hConvSlab hp
    · rintro ⟨x, y⟩ ⟨hx, hy, hlo, hhi⟩
      dsimp only at hx hy hlo hhi
      rcases le_total 1 (x / a1 + y / b2) with hmid | hmid
      · left
        rw [hTriBary]
        refine ⟨(b1 / (b1 - a1)) * (1 - x / b1 - y / b2),
          (a1 / (b1 - a1)) * (x / a1 + y / b2 - 1),
          y / b2,
          mul_nonneg (div_nonneg (le_of_lt hb1) (le_of_lt hd1)) (by linarith),
          mul_nonneg (div_nonneg (le_of_lt ha1) (le_of_lt hd1)) (by linarith),
          div_nonneg hy (le_of_lt hb2),
          by field_simp [ha1_ne, hb1_ne, hb2_ne, hd1_ne]; ring,
          ?_⟩
        ext <;> simp [smul_eq_mul] <;> field_simp [ha1_ne, hb1_ne, hb2_ne, hd1_ne] <;> ring
      · right
        rw [hTriBary]
        refine ⟨x / a1,
          (a2 / (b2 - a2)) * (x / a1 + y / a2 - 1),
          (b2 / (b2 - a2)) * (1 - x / a1 - y / b2),
          div_nonneg hx (le_of_lt ha1),
          mul_nonneg (div_nonneg (le_of_lt ha2) (le_of_lt hd2)) (by linarith),
          mul_nonneg (div_nonneg (le_of_lt hb2) (le_of_lt hd2)) (by linarith),
          by field_simp [ha1_ne, ha2_ne, hb2_ne, hd2_ne]; ring,
          ?_⟩
        ext <;> simp [smul_eq_mul] <;> field_simp [ha1_ne, ha2_ne, hb2_ne, hd2_ne] <;> ring

  have hSlabDiagB : ∀ (a1 a2 b1 b2 : ℝ), 0 < a1 → a1 < b1 → 0 < a2 → a2 < b2 →
      convexHull ℝ ({(0, a2), (a1, 0), (b1, 0)} : Set (ℝ × ℝ)) ∪
        convexHull ℝ ({(0, a2), (b1, 0), (0, b2)} : Set (ℝ × ℝ)) = slab2D a1 a2 b1 b2 := by
    intro a1 a2 b1 b2 ha1 hab1 ha2 hab2
    let sw : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := (LinearEquiv.prodComm ℝ ℝ ℝ).toLinearMap
    have hsw : ∀ p : ℝ × ℝ, sw p = (p.2, p.1) := fun _ => rfl
    have hA := congrArg (fun S => sw '' S) (hSlabDiagA a2 a1 b2 b1 ha2 hab2 ha1 hab1)
    rw [Set.image_union, LinearMap.image_convexHull, LinearMap.image_convexHull] at hA
    simp only [Set.image_insert_eq, Set.image_singleton, hsw] at hA
    have hSet1 : ({(0, a2), (0, b2), (b1, 0)} : Set (ℝ × ℝ)) = {(0, a2), (b1, 0), (0, b2)} := by
      ext p; simp; tauto
    have hSet2 : ({(0, a2), (b1, 0), (a1, 0)} : Set (ℝ × ℝ)) = {(0, a2), (a1, 0), (b1, 0)} := by
      ext p; simp; tauto
    have hSlabSw : (fun p : ℝ × ℝ => (p.2, p.1)) '' slab2D a2 a1 b2 b1 = slab2D a1 a2 b1 b2 := by
      ext ⟨x, y⟩
      simp only [Set.mem_image, slab2D, Set.mem_setOf_eq]
      constructor
      · rintro ⟨⟨qx, qy⟩, ⟨hqx, hqy, hlo, hhi⟩, hEq⟩
        cases hEq
        exact ⟨hqy, hqx, by linarith, by linarith⟩
      · rintro ⟨hx, hy, hlo, hhi⟩
        exact ⟨(y, x), ⟨hy, hx, by linarith, by linarith⟩, rfl⟩
    rw [hSet1, hSet2, hSlabSw, Set.union_comm] at hA
    exact hA

  have hCornerSlabUnion : ∀ (a1 a2 b1 b2 : ℝ), 0 < a1 → a1 < b1 → 0 < a2 → a2 < b2 →
      corner2D a1 a2 ∪ slab2D a1 a2 b1 b2 = corner2D b1 b2 := by
    intro a1 a2 b1 b2 ha1 hab1 ha2 hab2
    ext ⟨x, y⟩
    simp only [Set.mem_union, corner2D, slab2D, Set.mem_setOf_eq]
    constructor
    · rintro (⟨hx, hy, hle⟩ | ⟨hx, hy, _, hhi⟩)
      · have h1 : x / b1 ≤ x / a1 := div_le_div_of_nonneg_left hx ha1 (le_of_lt hab1)
        have h2 : y / b2 ≤ y / a2 := div_le_div_of_nonneg_left hy ha2 (le_of_lt hab2)
        exact ⟨hx, hy, by linarith⟩
      · exact ⟨hx, hy, hhi⟩
    · rintro ⟨hx, hy, hhi⟩
      rcases le_total (x / a1 + y / a2) 1 with hle | hge
      · exact Or.inl ⟨hx, hy, hle⟩
      · exact Or.inr ⟨hx, hy, hge, hhi⟩

  have hSlabSlabUnion : ∀ (a1 a2 b1 b2 : ℝ),
      0 < a1 → a1 < b1 → b1 < 1 → 0 < a2 → a2 < b2 → b2 < 1 →
      slab2D b1 b2 1 1 ∪ slab2D a1 a2 b1 b2 = slab2D a1 a2 1 1 := by
    intro a1 a2 b1 b2 ha1 hab1 hb1 ha2 hab2 hb2
    have hb1_pos : 0 < b1 := lt_trans ha1 hab1
    have hb2_pos : 0 < b2 := lt_trans ha2 hab2
    ext ⟨x, y⟩
    simp only [Set.mem_union, slab2D, Set.mem_setOf_eq]
    constructor
    · rintro (⟨hx, hy, hlo_b, hhi_1⟩ | ⟨hx, hy, hlo_a, hhi_b⟩)
      · have h1 : x / b1 ≤ x / a1 := div_le_div_of_nonneg_left hx ha1 (le_of_lt hab1)
        have h2 : y / b2 ≤ y / a2 := div_le_div_of_nonneg_left hy ha2 (le_of_lt hab2)
        exact ⟨hx, hy, by linarith, hhi_1⟩
      · have h1 : x / 1 ≤ x / b1 := div_le_div_of_nonneg_left hx hb1_pos (le_of_lt hb1)
        have h2 : y / 1 ≤ y / b2 := div_le_div_of_nonneg_left hy hb2_pos (le_of_lt hb2)
        exact ⟨hx, hy, hlo_a, by linarith⟩
    · rintro ⟨hx, hy, hlo_a, hhi_1⟩
      rcases le_total (x / b1 + y / b2) 1 with hle | hge
      · exact Or.inr ⟨hx, hy, hlo_a, hle⟩
      · exact Or.inl ⟨hx, hy, hge, hhi_1⟩

  let triAffMap : R3 → R3 → R3 → ((ℝ × ℝ) →ᵃ[ℝ] R3) := fun O P₁ P₂ => {
    toFun := fun p => (1 - p.1 - p.2) • O + p.1 • P₁ + p.2 • P₂
    linear := {
      toFun := fun p => p.1 • (P₁ - O) + p.2 • (P₂ - O)
      map_add' := fun p q => by simp only [Prod.fst_add, Prod.snd_add]; module
      map_smul' := fun r p => by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; module
    }
    map_vadd' := fun p v => by
      simp only [vadd_eq_add, Prod.fst_add, Prod.snd_add, LinearMap.coe_mk, AddHom.coe_mk]
      module
  }

  have hAffImg : ∀ (O P₁ P₂ : R3) (q₀ q₁ q₂ : ℝ × ℝ),
      triAffMap O P₁ P₂ '' convexHull ℝ ({q₀, q₁, q₂} : Set (ℝ × ℝ)) =
        surfTriHull (triAffMap O P₁ P₂ q₀, triAffMap O P₁ P₂ q₁, triAffMap O P₁ P₂ q₂) := by
    intro O P₁ P₂ q₀ q₁ q₂
    rw [AffineMap.image_convexHull]
    simp [surfTriHull, surfTriVerts]

  have hAff00 : ∀ (O P₁ P₂ : R3), triAffMap O P₁ P₂ (0, 0) = O :=
    fun O P₁ P₂ => by
      change (1 - (0 : ℝ) - 0) • O + (0 : ℝ) • P₁ + (0 : ℝ) • P₂ = O; module
  have hAff10 : ∀ (O P₁ P₂ : R3), triAffMap O P₁ P₂ (1, 0) = P₁ :=
    fun O P₁ P₂ => by
      change (1 - (1 : ℝ) - 0) • O + (1 : ℝ) • P₁ + (0 : ℝ) • P₂ = P₁; module
  have hAff01 : ∀ (O P₁ P₂ : R3), triAffMap O P₁ P₂ (0, 1) = P₂ :=
    fun O P₁ P₂ => by
      change (1 - (0 : ℝ) - 1) • O + (0 : ℝ) • P₁ + (1 : ℝ) • P₂ = P₂; module
  have hAffX0 : ∀ (O P₁ P₂ : R3) (s : ℝ),
      triAffMap O P₁ P₂ (s, 0) = (1 - s) • O + s • P₁ :=
    fun O P₁ P₂ s => by
      change (1 - s - 0) • O + s • P₁ + (0 : ℝ) • P₂ = (1 - s) • O + s • P₁; module
  have hAff0Y : ∀ (O P₁ P₂ : R3) (s : ℝ),
      triAffMap O P₁ P₂ (0, s) = (1 - s) • O + s • P₂ :=
    fun O P₁ P₂ s => by
      change (1 - 0 - s) • O + (0 : ℝ) • P₁ + s • P₂ = (1 - s) • O + s • P₂; module

  
  have hSimpleP : IsSimplePoly2D (W_γ.map projXY) := hSlice.2.2.2.1
  have hStrad_ex := hSlice.2.2.2.2.2.2.2.2.1

  have hWk_ne_Wkn : ∀ k : Fin W_γ.length,
      W_γ[k.val]'k.isLt ≠
        W_γ[(k.val + 1) % W_γ.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) := by
    intro k hEq
    let kp : Fin (W_γ.map projXY).length := ⟨k.val, by simp [k.isLt]⟩
    have hne := hSimpleP.2.1 kp
    simp only [List.getElem_map] at hne
    let kn1 : Fin W_γ.length :=
      ⟨(kp.val + 1) % (W_γ.map projXY).length,
        by simpa using Nat.mod_lt _ (Nat.zero_lt_of_lt kp.isLt)⟩
    let kn2 : Fin W_γ.length :=
      ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
    have hFinEq : kn1 = kn2 := by ext; simp [kn1, kn2, kp]
    have hGetEq : W_γ[kn1.val]'kn1.isLt = W_γ[kn2.val]'kn2.isLt :=
      congrArg (fun j : Fin W_γ.length => W_γ[j.val]'j.isLt) hFinEq
    exact hne (congrArg projXY (hEq.trans hGetEq.symm))

  have hu_hi_eq : ∀ k : Fin W_γ.length,
      let kn : Fin W_γ.length :=
        ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
      W_γ[k.val]'k.isLt ≠ Q →
      W_γ[kn.val]'kn.isLt ≠ Q →
      u_lo k ≠ u_lo kn →
      u_hi k = u_hi kn := by
    intro k kn hk hkn hulo_ne
    obtain ⟨t, htK, _, hSegEq, _⟩ := hStrad_ex k
    have hWk_mem : W_γ[k.val]'k.isLt ∈ surfTriHull t := by
      have h := left_mem_segment ℝ (W_γ[k.val]'k.isLt) (W_γ[kn.val]'kn.isLt)
      rw [← hSegEq] at h
      exact h.1
    have hWkn_mem : W_γ[kn.val]'kn.isLt ∈ surfTriHull t := by
      have h := right_mem_segment ℝ (W_γ[k.val]'k.isLt) (W_γ[kn.val]'kn.isLt)
      rw [← hSegEq] at h
      exact h.1
    obtain ⟨_, _, hlo_k, hhi_k, _, hiff_k⟩ := hStrad_u k hk
    obtain ⟨_, _, hlo_kn, hhi_kn, _, hiff_kn⟩ := hStrad_u kn hkn
    obtain ⟨hulo_k_v, huhi_k_v⟩ := (hiff_k t htK).mp hWk_mem
    obtain ⟨hulo_kn_v, huhi_kn_v⟩ := (hiff_kn t htK).mp hWkn_mem
    by_contra huhi_ne
    letI : DecidableEq R3 := Classical.decEq R3
    let S : Finset R3 := {u_lo k, u_lo kn, u_hi k, u_hi kn}
    let T : Finset R3 := {t.1, t.2.1, t.2.2}
    have hST : S ⊆ T := by
      intro v hv
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv
      have hv_set : v ∈ surfTriVerts t := by
        rcases hv with rfl | rfl | rfl | rfl <;> assumption
      simpa only [T, surfTriVerts, Finset.mem_insert, Finset.mem_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff] using hv_set
    have hCardLe : S.card ≤ T.card := Finset.card_le_card hST
    have hT_le : T.card ≤ 3 := by
      dsimp only [T]
      calc ({t.1, t.2.1, t.2.2} : Finset R3).card
          ≤ ({t.2.1, t.2.2} : Finset R3).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({t.2.2} : Finset R3).card + 1 + 1 :=
            Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ = 3 := by rw [Finset.card_singleton]
    have hne_lk_hk : u_lo k ≠ u_hi k := fun h => by rw [h] at hlo_k; linarith
    have hne_lk_hkn : u_lo k ≠ u_hi kn := fun h => by rw [h] at hlo_k; linarith
    have hne_lkn_hk : u_lo kn ≠ u_hi k := fun h => by rw [h] at hlo_kn; linarith
    have hne_lkn_hkn : u_lo kn ≠ u_hi kn := fun h => by rw [h] at hlo_kn; linarith
    have hS_eq : S.card = 4 := by
      dsimp only [S]
      rw [Finset.card_insert_of_notMem
            (by simp [hulo_ne, hne_lk_hk, hne_lk_hkn]),
          Finset.card_insert_of_notMem
            (by simp [hne_lkn_hk, hne_lkn_hkn]),
          Finset.card_insert_of_notMem (by simp [huhi_ne]),
          Finset.card_singleton]
    omega

  let sRatio : Fin W_γ.length → ℝ → ℝ :=
    fun j z => (z - (u_lo j) 2) / ((u_hi j) 2 - (u_lo j) 2)
  let rRatio : Fin W_γ.length → ℝ → ℝ :=
    fun j z => ((u_hi j) 2 - z) / ((u_hi j) 2 - (u_lo j) 2)

  have hActBounds : ∀ j : Fin W_γ.length, W_γ[j.val]'j.isLt ≠ Q →
      (u_lo j) 2 ≤ Q 2 - 4 * δ ∧ Q 2 + 4 * δ ≤ (u_hi j) 2 ∧
      0 < (u_hi j) 2 - (u_lo j) 2 := by
    intro j hj
    obtain ⟨hlo_m, hhi_m, hlo_lt, hhi_gt, _, _⟩ := hStrad_u j hj
    have hlo_sep : 4 * δ ≤ |(u_lo j) 2 - Q 2| :=
      hVertSep4 (u_lo j) hlo_m (fun h => by rw [h] at hlo_lt; exact lt_irrefl _ hlo_lt)
    have hhi_sep : 4 * δ ≤ |(u_hi j) 2 - Q 2| :=
      hVertSep4 (u_hi j) hhi_m (fun h => by rw [h] at hhi_gt; exact lt_irrefl _ hhi_gt)
    have hlo_abs : |(u_lo j) 2 - Q 2| = Q 2 - (u_lo j) 2 := by
      rw [abs_of_neg (sub_neg.mpr hlo_lt)]; ring
    have hhi_abs : |(u_hi j) 2 - Q 2| = (u_hi j) 2 - Q 2 :=
      abs_of_pos (sub_pos.mpr hhi_gt)
    exact ⟨by linarith, by linarith, by linarith⟩

  have hwL_expand : ∀ (j : Fin W_γ.length) (z : ℝ), W_γ[j.val]'j.isLt ≠ Q →
      wL j z = rRatio j z • u_lo j + sRatio j z • u_hi j := by
    intro j z hj
    dsimp only [wL, wLiftAtZ, rRatio, sRatio]
    rw [hDecF hj]
    simp only [Bool.false_eq_true, ↓reduceIte]

  have hwL_z_coord : ∀ (j : Fin W_γ.length) (z : ℝ), W_γ[j.val]'j.isLt ≠ Q →
      (wL j z) 2 = z := by
    intro j z hj
    have hd_ne : (u_hi j) 2 - (u_lo j) 2 ≠ 0 := ne_of_gt (hActBounds j hj).2.2
    rw [hwL_expand j z hj]
    change rRatio j z * (u_lo j) 2 + sRatio j z * (u_hi j) 2 = z
    dsimp only [rRatio, sRatio]
    field_simp [hd_ne]; ring

  have hr_one_sub_s : ∀ (j : Fin W_γ.length) (z : ℝ), W_γ[j.val]'j.isLt ≠ Q →
      rRatio j z = 1 - sRatio j z := by
    intro j z hj
    have hd_ne : (u_hi j) 2 - (u_lo j) 2 ≠ 0 := ne_of_gt (hActBounds j hj).2.2
    dsimp only [rRatio, sRatio]
    field_simp [hd_ne]; ring

  have hs_one_sub_r : ∀ (j : Fin W_γ.length) (z : ℝ), W_γ[j.val]'j.isLt ≠ Q →
      sRatio j z = 1 - rRatio j z := by
    intro j z hj
    have hd_ne : (u_hi j) 2 - (u_lo j) 2 ≠ 0 := ne_of_gt (hActBounds j hj).2.2
    dsimp only [rRatio, sRatio]
    field_simp [hd_ne]; ring

  have hMidUp : ∀ (j : Fin W_γ.length) (zc : ℝ),
      W_γ[j.val]'j.isLt ≠ Q →
      zc ∈ Set.Ioo (Q 2 - δ) (Q 2 + δ) →
      let lam := ((Q 2 + 2 * δ) - zc) / ((u_hi j) 2 - zc)
      0 < lam ∧ lam < 1 ∧
      (1 - lam) • wL j zc + lam • u_hi j = wL j (Q 2 + 2 * δ) := by
    intro j zc hj hzc lam
    obtain ⟨_, hhi_ge, hd_pos⟩ := hActBounds j hj
    have hd_ne : (u_hi j) 2 - (u_lo j) 2 ≠ 0 := ne_of_gt hd_pos
    have hden_pos : 0 < (u_hi j) 2 - zc := by linarith [hzc.2]
    have hden_ne : (u_hi j) 2 - zc ≠ 0 := ne_of_gt hden_pos
    have hlam0 : 0 < lam := div_pos (by linarith [hzc.2]) hden_pos
    have hlam1 : lam < 1 := (div_lt_one hden_pos).mpr (by linarith [hhi_ge])
    refine ⟨hlam0, hlam1, ?_⟩
    rw [hwL_expand j zc hj, hwL_expand j (Q 2 + 2 * δ) hj]
    have hc1 : (1 - lam) * rRatio j zc = rRatio j (Q 2 + 2 * δ) := by
      dsimp only [lam, rRatio]; field_simp [hd_ne, hden_ne]; ring
    have hc2 : (1 - lam) * sRatio j zc + lam = sRatio j (Q 2 + 2 * δ) := by
      dsimp only [lam, sRatio]; field_simp [hd_ne, hden_ne]; ring
    rw [smul_add, smul_smul, smul_smul, add_assoc, ← add_smul, hc1, hc2]

  have hMidLo : ∀ (j : Fin W_γ.length) (zc : ℝ),
      W_γ[j.val]'j.isLt ≠ Q →
      zc ∈ Set.Ioo (Q 2 - δ) (Q 2 + δ) →
      let lam := ((Q 2 - 2 * δ) - (u_lo j) 2) / (zc - (u_lo j) 2)
      0 < lam ∧ lam < 1 ∧
      (1 - lam) • u_lo j + lam • wL j zc = wL j (Q 2 - 2 * δ) := by
    intro j zc hj hzc lam
    obtain ⟨hlo_le, _, hd_pos⟩ := hActBounds j hj
    have hd_ne : (u_hi j) 2 - (u_lo j) 2 ≠ 0 := ne_of_gt hd_pos
    have hden_pos : 0 < zc - (u_lo j) 2 := by linarith [hzc.1]
    have hden_ne : zc - (u_lo j) 2 ≠ 0 := ne_of_gt hden_pos
    have hlam0 : 0 < lam := div_pos (by linarith [hlo_le]) hden_pos
    have hlam1 : lam < 1 := (div_lt_one hden_pos).mpr (by linarith [hzc.1])
    refine ⟨hlam0, hlam1, ?_⟩
    rw [hwL_expand j zc hj, hwL_expand j (Q 2 - 2 * δ) hj]
    have hc1 : (1 - lam) + lam * rRatio j zc = rRatio j (Q 2 - 2 * δ) := by
      dsimp only [lam, rRatio]; field_simp [hd_ne, hden_ne]; ring
    have hc2 : lam * sRatio j zc = sRatio j (Q 2 - 2 * δ) := by
      dsimp only [lam, sRatio]; field_simp [hd_ne, hden_ne]
    rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul, hc1, hc2]

  
  let z_top : Fin W_γ.length → ℝ := fun _ => Q 2 + 2 * δ
  let z_bot : Fin W_γ.length → ℝ := fun _ => Q 2 - 2 * δ
  let S₁_fixed : Set R3 := surfCarrier (collarU1Trim K Q W_γ S₁_open u_lo u_hi z_top)
  let S₂_fixed : Set R3 := surfCarrier (collarU2Trim K Q W_γ S₁_open u_lo u_hi z_bot)

  have hCollarU1Eq : ∀ (z : Fin W_γ.length → ℝ),
      surfCarrier (collarU1Trim K Q W_γ S₁_open u_lo u_hi z) =
        surfCarrier (nonSliceTris1 K W_γ S₁_open) ∪
          ⋃ k : Fin W_γ.length, surfCarrier (upperSliceTrisAt Q W_γ u_lo u_hi z k) := by
    intro z
    ext x
    simp only [collarU1Trim, surfCarrier, Set.mem_union, Set.mem_iUnion,
      List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨T, hT | ⟨k, hT⟩, hxT⟩
      · exact Or.inl ⟨T, hT, hxT⟩
      · exact Or.inr ⟨k, T, hT, hxT⟩
    · rintro (⟨T, hT, hxT⟩ | ⟨k, T, hT, hxT⟩)
      · exact ⟨T, Or.inl hT, hxT⟩
      · exact ⟨T, Or.inr ⟨k, hT⟩, hxT⟩

  have hCollarU2Eq : ∀ (z : Fin W_γ.length → ℝ),
      surfCarrier (collarU2Trim K Q W_γ S₁_open u_lo u_hi z) =
        surfCarrier (nonSliceTris2 K W_γ S₁_open) ∪
          ⋃ k : Fin W_γ.length, surfCarrier (lowerSliceTrisAt Q W_γ u_lo u_hi z k) := by
    intro z
    ext x
    simp only [collarU2Trim, surfCarrier, Set.mem_union, Set.mem_iUnion,
      List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨T, hT | ⟨k, hT⟩, hxT⟩
      · exact Or.inl ⟨T, hT, hxT⟩
      · exact Or.inr ⟨k, T, hT, hxT⟩
    · rintro (⟨T, hT, hxT⟩ | ⟨k, T, hT, hxT⟩)
      · exact ⟨T, Or.inl hT, hxT⟩
      · exact ⟨T, Or.inr ⟨k, hT⟩, hxT⟩

  have hS₁_pred : ∀ x ∈ S₁_fixed,
      x ∈ surfCarrier (nonSliceTris K W_γ) ∨
      2 * δ ≤ |x 2 - Q 2| ∨
      ∃ a b : Fin W_γ.length,
        W_γ[a.val]'a.isLt = Q ∧
        W_γ[b.val]'b.isLt ≠ Q ∧
        (b.val = (a.val + 1) % W_γ.length ∨ a.val = (b.val + 1) % W_γ.length) ∧
        x ∈ convexHull ℝ ({Q, wL b (Q 2 + 2 * δ), u_hi b} : Set R3) := by
    intro x hx
    dsimp only [S₁_fixed] at hx
    rw [hCollarU1Eq] at hx
    rcases hx with hx_ns | hx_up
    · left
      simp only [surfCarrier, Set.mem_iUnion] at hx_ns ⊢
      rcases hx_ns with ⟨t, ht, hxt⟩
      exact ⟨t, (List.mem_filter.mp ht).1, hxt⟩
    · simp only [Set.mem_iUnion] at hx_up
      rcases hx_up with ⟨k, hxk⟩
      let kn : Fin W_γ.length :=
        ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
      by_cases hk : W_γ[k.val]'k.isLt = Q
      · have hkn : W_γ[kn.val]'kn.isLt ≠ Q := fun hEq => hWk_ne_Wkn k (hk.trans hEq.symm)
        unfold upperSliceTrisAt at hxk
        dsimp only at hxk
        rw [hDecT hk] at hxk
        simp only [↓reduceIte, hCarrierSingle] at hxk
        exact Or.inr (Or.inr ⟨k, kn, hk, hkn, Or.inl rfl, hxk⟩)
      · by_cases hkn : W_γ[kn.val]'kn.isLt = Q
        · unfold upperSliceTrisAt at hxk
          dsimp only at hxk
          rw [hDecF hk, hDecT hkn] at hxk
          simp only [Bool.false_eq_true, ↓reduceIte, hCarrierSingle] at hxk
          exact Or.inr (Or.inr ⟨kn, k, hkn, hk, Or.inr rfl, hxk⟩)
        · right; left
          let H_hi : Set R3 := {y : R3 | Q 2 + 2 * δ ≤ y 2}
          have hConvHi : Convex ℝ H_hi := by
            intro y₁ hy₁ y₂ hy₂ a b ha hb hab
            show Q 2 + 2 * δ ≤ a * y₁ 2 + b * y₂ 2
            calc Q 2 + 2 * δ = (a + b) * (Q 2 + 2 * δ) := by rw [hab, one_mul]
              _ = a * (Q 2 + 2 * δ) + b * (Q 2 + 2 * δ) := add_mul a b _
              _ ≤ a * y₁ 2 + b * y₂ 2 :=
                  add_le_add (mul_le_mul_of_nonneg_left hy₁ ha)
                    (mul_le_mul_of_nonneg_left hy₂ hb)
          have hw_k : wL k (Q 2 + 2 * δ) ∈ H_hi := by
            show Q 2 + 2 * δ ≤ (wL k (Q 2 + 2 * δ)) 2
            rw [hwL_z_coord k _ hk]
          have hw_kn : wL kn (Q 2 + 2 * δ) ∈ H_hi := by
            show Q 2 + 2 * δ ≤ (wL kn (Q 2 + 2 * δ)) 2
            rw [hwL_z_coord kn _ hkn]
          have hu_k : u_hi k ∈ H_hi := by
            show Q 2 + 2 * δ ≤ (u_hi k) 2
            linarith [(hActBounds k hk).2.1]
          have hu_kn : u_hi kn ∈ H_hi := by
            show Q 2 + 2 * δ ≤ (u_hi kn) 2
            linarith [(hActBounds kn hkn).2.1]
          have hxH : x ∈ H_hi := by
            unfold upperSliceTrisAt at hxk
            dsimp only at hxk
            rw [hDecF hk, hDecF hkn] at hxk
            simp only [Bool.false_eq_true, ↓reduceIte] at hxk
            by_cases hulo : u_lo k = u_lo kn
            · rw [hDecT hulo] at hxk
              simp only [↓reduceIte, hCarrierPair] at hxk
              rcases hxk with hx1 | hx2
              · exact convexHull_min
                  (by rintro v (rfl | rfl | rfl) <;> assumption) hConvHi hx1
              · exact convexHull_min
                  (by rintro v (rfl | rfl | rfl) <;> assumption) hConvHi hx2
            · rw [hDecF hulo] at hxk
              simp only [Bool.false_eq_true, ↓reduceIte, hCarrierSingle] at hxk
              exact convexHull_min
                (by rintro v (rfl | rfl | rfl) <;> assumption) hConvHi hxk
          have hx_ge : Q 2 + 2 * δ ≤ x 2 := hxH
          exact le_trans (by linarith) (le_abs_self (x 2 - Q 2))

  have hS₂_pred : ∀ x ∈ S₂_fixed,
      x ∈ surfCarrier (nonSliceTris K W_γ) ∨
      2 * δ ≤ |x 2 - Q 2| ∨
      ∃ a b : Fin W_γ.length,
        W_γ[a.val]'a.isLt = Q ∧
        W_γ[b.val]'b.isLt ≠ Q ∧
        (b.val = (a.val + 1) % W_γ.length ∨ a.val = (b.val + 1) % W_γ.length) ∧
        x ∈ convexHull ℝ ({Q, u_lo b, wL b (Q 2 - 2 * δ)} : Set R3) := by
    intro x hx
    dsimp only [S₂_fixed] at hx
    rw [hCollarU2Eq] at hx
    rcases hx with hx_ns | hx_lo
    · left
      simp only [surfCarrier, Set.mem_iUnion] at hx_ns ⊢
      rcases hx_ns with ⟨t, ht, hxt⟩
      exact ⟨t, (List.mem_filter.mp ht).1, hxt⟩
    · simp only [Set.mem_iUnion] at hx_lo
      rcases hx_lo with ⟨k, hxk⟩
      let kn : Fin W_γ.length :=
        ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
      by_cases hk : W_γ[k.val]'k.isLt = Q
      · have hkn : W_γ[kn.val]'kn.isLt ≠ Q := fun hEq => hWk_ne_Wkn k (hk.trans hEq.symm)
        unfold lowerSliceTrisAt at hxk
        dsimp only at hxk
        rw [hDecT hk] at hxk
        simp only [↓reduceIte, hCarrierSingle] at hxk
        exact Or.inr (Or.inr ⟨k, kn, hk, hkn, Or.inl rfl, hxk⟩)
      · by_cases hkn : W_γ[kn.val]'kn.isLt = Q
        · unfold lowerSliceTrisAt at hxk
          dsimp only at hxk
          rw [hDecF hk, hDecT hkn] at hxk
          simp only [Bool.false_eq_true, ↓reduceIte, hCarrierSingle] at hxk
          exact Or.inr (Or.inr ⟨kn, k, hkn, hk, Or.inr rfl, hxk⟩)
        · right; left
          let H_lo : Set R3 := {y : R3 | y 2 ≤ Q 2 - 2 * δ}
          have hConvLo : Convex ℝ H_lo := by
            intro y₁ hy₁ y₂ hy₂ a b ha hb hab
            show a * y₁ 2 + b * y₂ 2 ≤ Q 2 - 2 * δ
            calc a * y₁ 2 + b * y₂ 2
                ≤ a * (Q 2 - 2 * δ) + b * (Q 2 - 2 * δ) :=
                  add_le_add (mul_le_mul_of_nonneg_left hy₁ ha)
                    (mul_le_mul_of_nonneg_left hy₂ hb)
              _ = (a + b) * (Q 2 - 2 * δ) := (add_mul a b _).symm
              _ = Q 2 - 2 * δ := by rw [hab, one_mul]
          have hw_k : wL k (Q 2 - 2 * δ) ∈ H_lo := by
            show (wL k (Q 2 - 2 * δ)) 2 ≤ Q 2 - 2 * δ
            rw [hwL_z_coord k _ hk]
          have hw_kn : wL kn (Q 2 - 2 * δ) ∈ H_lo := by
            show (wL kn (Q 2 - 2 * δ)) 2 ≤ Q 2 - 2 * δ
            rw [hwL_z_coord kn _ hkn]
          have hu_k : u_lo k ∈ H_lo := by
            show (u_lo k) 2 ≤ Q 2 - 2 * δ
            linarith [(hActBounds k hk).1]
          have hu_kn : u_lo kn ∈ H_lo := by
            show (u_lo kn) 2 ≤ Q 2 - 2 * δ
            linarith [(hActBounds kn hkn).1]
          have hxH : x ∈ H_lo := by
            unfold lowerSliceTrisAt at hxk
            dsimp only at hxk
            rw [hDecF hk, hDecF hkn] at hxk
            simp only [Bool.false_eq_true, ↓reduceIte] at hxk
            by_cases hulo : u_lo k = u_lo kn
            · rw [hDecT hulo] at hxk
              simp only [↓reduceIte, hCarrierSingle] at hxk
              exact convexHull_min
                (by rintro v (rfl | rfl | rfl) <;> assumption) hConvLo hxk
            · rw [hDecF hulo] at hxk
              simp only [Bool.false_eq_true, ↓reduceIte, hCarrierPair] at hxk
              rcases hxk with hx1 | hx2
              · exact convexHull_min
                  (by rintro v (rfl | rfl | rfl) <;> assumption) hConvLo hx1
              · exact convexHull_min
                  (by rintro v (rfl | rfl | rfl) <;> assumption) hConvLo hx2
          have hx_le : x 2 ≤ Q 2 - 2 * δ := hxH
          exact le_trans (by linarith) (neg_le_abs (x 2 - Q 2))

  
  have hWallB2 : ∀ (k : Fin W_γ.length) (za zb : Fin W_γ.length → ℝ),
      let kn : Fin W_γ.length :=
        ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
      W_γ[k.val]'k.isLt ≠ Q →
      W_γ[kn.val]'kn.isLt ≠ Q →
      u_lo k = u_lo kn →
      0 < sRatio k (za k) → sRatio k (za k) < sRatio k (zb k) →
      0 < sRatio kn (za kn) → sRatio kn (za kn) < sRatio kn (zb kn) →
      wCollarWallSet Q W_γ u_lo u_hi za zb k kn =
        triAffMap (u_lo k) (u_hi k) (u_hi kn) ''
          slab2D (sRatio k (za k)) (sRatio kn (za kn))
                 (sRatio k (zb k)) (sRatio kn (zb kn)) := by
    intro k za zb kn hk hkn hulo ha1 hab1 ha2 hab2
    let ι := triAffMap (u_lo k) (u_hi k) (u_hi kn)
    have hι_k : ∀ z : ℝ, ι (sRatio k z, 0) = wL k z := by
      intro z
      dsimp only [ι]
      rw [hAffX0, ← hr_one_sub_s k z hk, ← hwL_expand k z hk]
    have hι_kn : ∀ z : ℝ, ι (0, sRatio kn z) = wL kn z := by
      intro z
      dsimp only [ι]
      rw [hAff0Y, hulo, ← hr_one_sub_s kn z hkn, ← hwL_expand kn z hkn]
    unfold wCollarWallSet
    dsimp only
    rw [hDecT hk, hDecT hkn]
    by_cases hlt : k.val < kn.val
    · simp only [↓reduceIte, hlt]
      rw [← hSlabDiagA _ _ _ _ ha1 hab1 ha2 hab2, Set.image_union, hAffImg, hAffImg]
      dsimp only [ι] at hι_k hι_kn ⊢
      rw [hι_k, hι_k, hι_kn, hι_kn, Set.union_comm]
      congr 1
      · exact hTriHullPerm _ _ (fun x => by
          simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff, wL]; tauto)
      · exact hTriHullPerm _ _ (fun x => by
          simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff, wL]; tauto)
    · simp only [↓reduceIte, hlt]
      rw [← hSlabDiagB _ _ _ _ ha1 hab1 ha2 hab2, Set.image_union, hAffImg, hAffImg]
      dsimp only [ι] at hι_k hι_kn ⊢
      rw [hι_k, hι_k, hι_kn, hι_kn]

  have hWallB1 : ∀ (k : Fin W_γ.length) (za zb : Fin W_γ.length → ℝ),
      let kn : Fin W_γ.length :=
        ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
      W_γ[k.val]'k.isLt ≠ Q →
      W_γ[kn.val]'kn.isLt ≠ Q →
      u_hi k = u_hi kn →
      0 < rRatio k (zb k) → rRatio k (zb k) < rRatio k (za k) →
      0 < rRatio kn (zb kn) → rRatio kn (zb kn) < rRatio kn (za kn) →
      wCollarWallSet Q W_γ u_lo u_hi za zb k kn =
        triAffMap (u_hi k) (u_lo k) (u_lo kn) ''
          slab2D (rRatio k (zb k)) (rRatio kn (zb kn))
                 (rRatio k (za k)) (rRatio kn (za kn)) := by
    intro k za zb kn hk hkn huhi ha1 hab1 ha2 hab2
    let ι := triAffMap (u_hi k) (u_lo k) (u_lo kn)
    have hι_k : ∀ z : ℝ, ι (rRatio k z, 0) = wL k z := by
      intro z
      dsimp only [ι]
      rw [hAffX0, ← hs_one_sub_r k z hk, add_comm, ← hwL_expand k z hk]
    have hι_kn : ∀ z : ℝ, ι (0, rRatio kn z) = wL kn z := by
      intro z
      dsimp only [ι]
      rw [hAff0Y, huhi, ← hs_one_sub_r kn z hkn, add_comm, ← hwL_expand kn z hkn]
    unfold wCollarWallSet
    dsimp only
    rw [hDecT hk, hDecT hkn]
    by_cases hlt : k.val < kn.val
    · simp only [↓reduceIte, hlt]
      rw [← hSlabDiagB _ _ _ _ ha1 hab1 ha2 hab2, Set.image_union, hAffImg, hAffImg]
      dsimp only [ι] at hι_k hι_kn ⊢
      rw [hι_k, hι_k, hι_kn, hι_kn, Set.union_comm]
      congr 1
      · exact hTriHullPerm _ _ (fun x => by
          simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff, wL]; tauto)
      · exact hTriHullPerm _ _ (fun x => by
          simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff, wL]; tauto)
    · simp only [↓reduceIte, hlt]
      rw [← hSlabDiagA _ _ _ _ ha1 hab1 ha2 hab2, Set.image_union, hAffImg, hAffImg]
      dsimp only [ι] at hι_k hι_kn ⊢
      rw [hι_k, hι_k, hι_kn, hι_kn]
      congr 1
      · exact hTriHullPerm _ _ (fun x => by
          simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff, wL]; tauto)
      · exact hTriHullPerm _ _ (fun x => by
          simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff, wL]; tauto)

  refine ⟨S₁_fixed, S₂_fixed, hS₁_pred, hS₂_pred, ?_⟩
  intro z_cut _hz_root hz_act

  have hRatiosCut : ∀ j : Fin W_γ.length, W_γ[j.val]'j.isLt ≠ Q →
      0 < sRatio j (Q 2 - 2 * δ) ∧
      sRatio j (Q 2 - 2 * δ) < sRatio j (z_cut j) ∧
      sRatio j (z_cut j) < sRatio j (Q 2 + 2 * δ) ∧
      sRatio j (Q 2 + 2 * δ) < 1 ∧
      0 < rRatio j (Q 2 + 2 * δ) ∧
      rRatio j (Q 2 + 2 * δ) < rRatio j (z_cut j) ∧
      rRatio j (z_cut j) < rRatio j (Q 2 - 2 * δ) ∧
      rRatio j (Q 2 - 2 * δ) < 1 := by
    intro j hj
    obtain ⟨hlo_le, hhi_ge, hd_pos⟩ := hActBounds j hj
    obtain ⟨hzc_lo, hzc_hi⟩ := hz_act j hj
    dsimp only [sRatio, rRatio]
    exact ⟨div_pos (by linarith) hd_pos,
      div_lt_div_of_pos_right (by linarith) hd_pos,
      div_lt_div_of_pos_right (by linarith) hd_pos,
      (div_lt_one hd_pos).mpr (by linarith),
      div_pos (by linarith) hd_pos,
      div_lt_div_of_pos_right (by linarith) hd_pos,
      div_lt_div_of_pos_right (by linarith) hd_pos,
      (div_lt_one hd_pos).mpr (by linarith)⟩

  have hSliceUpEq : ∀ k : Fin W_γ.length,
      let kn : Fin W_γ.length :=
        ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
      surfCarrier (upperSliceTrisAt Q W_γ u_lo u_hi z_cut k) =
        surfCarrier (upperSliceTrisAt Q W_γ u_lo u_hi z_top k) ∪
          wCollarWallSet Q W_γ u_lo u_hi z_cut z_top k kn := by
    intro k kn
    by_cases hk : W_γ[k.val]'k.isLt = Q
    · have hkn : W_γ[kn.val]'kn.isLt ≠ Q := fun hEq => hWk_ne_Wkn k (hk.trans hEq.symm)
      have hk_not_ne : ¬ W_γ[k.val]'k.isLt ≠ Q := not_not.mpr hk
      obtain ⟨hlam0, hlam1, hmid⟩ := hMidUp kn (z_cut kn) hkn (hz_act kn hkn)
      unfold upperSliceTrisAt wCollarWallSet
      dsimp only [z_top]
      rw [hDecT hk, hDecF hk_not_ne, hDecT hkn]
      simp only [Bool.false_eq_true, ↓reduceIte, hCarrierSingle]
      change surfTriHull (Q, wL kn (z_cut kn), u_hi kn) =
        surfTriHull (Q, wL kn (Q 2 + 2 * δ), u_hi kn) ∪
          surfTriHull (Q, wL kn (z_cut kn), wL kn (Q 2 + 2 * δ))
      rw [← hmid, Set.union_comm]
      exact hSplitOneEdge Q (wL kn (z_cut kn)) (u_hi kn) _ hlam0 hlam1
    · by_cases hkn : W_γ[kn.val]'kn.isLt = Q
      · have hkn_not_ne : ¬ W_γ[kn.val]'kn.isLt ≠ Q := not_not.mpr hkn
        obtain ⟨hlam0, hlam1, hmid⟩ := hMidUp k (z_cut k) hk (hz_act k hk)
        unfold upperSliceTrisAt wCollarWallSet
        dsimp only [z_top]
        rw [hDecF hk, hDecT hk, hDecT hkn, hDecF hkn_not_ne]
        simp only [Bool.false_eq_true, ↓reduceIte, hCarrierSingle]
        change surfTriHull (Q, wL k (z_cut k), u_hi k) =
          surfTriHull (Q, wL k (Q 2 + 2 * δ), u_hi k) ∪
            surfTriHull (Q, wL k (z_cut k), wL k (Q 2 + 2 * δ))
        rw [← hmid, Set.union_comm]
        exact hSplitOneEdge Q (wL k (z_cut k)) (u_hi k) _ hlam0 hlam1
      · obtain ⟨hs_k_0, hs_k_1, hs_k_2, hs_k_3, hr_k_0, hr_k_1, _, _⟩ := hRatiosCut k hk
        obtain ⟨hs_kn_0, hs_kn_1, hs_kn_2, hs_kn_3, hr_kn_0, hr_kn_1, _, _⟩ := hRatiosCut kn hkn
        have hs_k_c : 0 < sRatio k (z_cut k) := lt_trans hs_k_0 hs_k_1
        have hs_kn_c : 0 < sRatio kn (z_cut kn) := lt_trans hs_kn_0 hs_kn_1
        have hs_k_t : 0 < sRatio k (Q 2 + 2 * δ) := lt_trans hs_k_c hs_k_2
        have hs_kn_t : 0 < sRatio kn (Q 2 + 2 * δ) := lt_trans hs_kn_c hs_kn_2
        by_cases hulo : u_lo k = u_lo kn
        · let ι := triAffMap (u_lo k) (u_hi k) (u_hi kn)
          have hι_k : ∀ z : ℝ, ι (sRatio k z, 0) = wL k z := fun z => by
            dsimp only [ι]
            rw [hAffX0, ← hr_one_sub_s k z hk, ← hwL_expand k z hk]
          have hι_kn : ∀ z : ℝ, ι (0, sRatio kn z) = wL kn z := fun z => by
            dsimp only [ι]
            rw [hAff0Y, hulo, ← hr_one_sub_s kn z hkn, ← hwL_expand kn z hkn]
          have hUpForm : ∀ (z : Fin W_γ.length → ℝ),
              0 < sRatio k (z k) → sRatio k (z k) < 1 →
              0 < sRatio kn (z kn) → sRatio kn (z kn) < 1 →
              surfCarrier (upperSliceTrisAt Q W_γ u_lo u_hi z k) =
                ι '' slab2D (sRatio k (z k)) (sRatio kn (z kn)) 1 1 := by
            intro z ha1 hb1 ha2 hb2
            unfold upperSliceTrisAt
            dsimp only
            rw [hDecF hk, hDecF hkn, hDecT hulo]
            simp only [Bool.false_eq_true, ↓reduceIte, hCarrierPair]
            rw [← hSlabDiagA _ _ 1 1 ha1 hb1 ha2 hb2, Set.image_union,
              hAffImg, hAffImg, hAff10, hAff01]
            dsimp only [ι] at hι_k hι_kn ⊢
            rw [hι_k, hι_kn]
          rw [hUpForm z_cut hs_k_c (lt_trans hs_k_2 hs_k_3) hs_kn_c (lt_trans hs_kn_2 hs_kn_3),
              hUpForm z_top hs_k_t hs_k_3 hs_kn_t hs_kn_3,
              hWallB2 k z_cut z_top hk hkn hulo hs_k_c hs_k_2 hs_kn_c hs_kn_2]
          dsimp only [ι, z_top]
          rw [← Set.image_union, hSlabSlabUnion _ _ _ _ hs_k_c hs_k_2 hs_k_3 hs_kn_c hs_kn_2 hs_kn_3]
        · have huhi : u_hi k = u_hi kn := hu_hi_eq k hk hkn hulo
          let ι := triAffMap (u_hi k) (u_lo k) (u_lo kn)
          have hι_k : ∀ z : ℝ, ι (rRatio k z, 0) = wL k z := fun z => by
            dsimp only [ι]
            rw [hAffX0, ← hs_one_sub_r k z hk, add_comm, ← hwL_expand k z hk]
          have hι_kn : ∀ z : ℝ, ι (0, rRatio kn z) = wL kn z := fun z => by
            dsimp only [ι]
            rw [hAff0Y, huhi, ← hs_one_sub_r kn z hkn, add_comm, ← hwL_expand kn z hkn]
          have hUpForm : ∀ (z : Fin W_γ.length → ℝ),
              0 < rRatio k (z k) → 0 < rRatio kn (z kn) →
              surfCarrier (upperSliceTrisAt Q W_γ u_lo u_hi z k) =
                ι '' corner2D (rRatio k (z k)) (rRatio kn (z kn)) := by
            intro z hr1 hr2
            unfold upperSliceTrisAt
            dsimp only
            rw [hDecF hk, hDecF hkn, hDecF hulo]
            simp only [Bool.false_eq_true, ↓reduceIte, hCarrierSingle]
            rw [← hCorner2D _ _ hr1 hr2, hAffImg, hAff00]
            dsimp only [ι] at hι_k hι_kn ⊢
            rw [hι_k, hι_kn]
            exact hTriHullPerm _ _ (fun x => by
              simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff, wL]; tauto)
          rw [hUpForm z_cut (lt_trans hr_k_0 hr_k_1) (lt_trans hr_kn_0 hr_kn_1),
              hUpForm z_top hr_k_0 hr_kn_0,
              hWallB1 k z_cut z_top hk hkn huhi hr_k_0 hr_k_1 hr_kn_0 hr_kn_1]
          dsimp only [ι, z_top]
          rw [← Set.image_union, hCornerSlabUnion _ _ _ _ hr_k_0 hr_k_1 hr_kn_0 hr_kn_1]

  have hSliceLoEq : ∀ k : Fin W_γ.length,
      let kn : Fin W_γ.length :=
        ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
      surfCarrier (lowerSliceTrisAt Q W_γ u_lo u_hi z_cut k) =
        surfCarrier (lowerSliceTrisAt Q W_γ u_lo u_hi z_bot k) ∪
          wCollarWallSet Q W_γ u_lo u_hi z_bot z_cut k kn := by
    intro k kn
    by_cases hk : W_γ[k.val]'k.isLt = Q
    · have hkn : W_γ[kn.val]'kn.isLt ≠ Q := fun hEq => hWk_ne_Wkn k (hk.trans hEq.symm)
      have hk_not_ne : ¬ W_γ[k.val]'k.isLt ≠ Q := not_not.mpr hk
      obtain ⟨hlam0, hlam1, hmid⟩ := hMidLo kn (z_cut kn) hkn (hz_act kn hkn)
      unfold lowerSliceTrisAt wCollarWallSet
      dsimp only [z_bot]
      rw [hDecT hk, hDecF hk_not_ne, hDecT hkn]
      simp only [Bool.false_eq_true, ↓reduceIte, hCarrierSingle]
      change surfTriHull (Q, u_lo kn, wL kn (z_cut kn)) =
        surfTriHull (Q, u_lo kn, wL kn (Q 2 - 2 * δ)) ∪
          surfTriHull (Q, wL kn (Q 2 - 2 * δ), wL kn (z_cut kn))
      rw [← hmid]
      exact hSplitOneEdge Q (u_lo kn) (wL kn (z_cut kn)) _ hlam0 hlam1
    · by_cases hkn : W_γ[kn.val]'kn.isLt = Q
      · have hkn_not_ne : ¬ W_γ[kn.val]'kn.isLt ≠ Q := not_not.mpr hkn
        obtain ⟨hlam0, hlam1, hmid⟩ := hMidLo k (z_cut k) hk (hz_act k hk)
        unfold lowerSliceTrisAt wCollarWallSet
        dsimp only [z_bot]
        rw [hDecF hk, hDecT hk, hDecT hkn, hDecF hkn_not_ne]
        simp only [Bool.false_eq_true, ↓reduceIte, hCarrierSingle]
        change surfTriHull (Q, u_lo k, wL k (z_cut k)) =
          surfTriHull (Q, u_lo k, wL k (Q 2 - 2 * δ)) ∪
            surfTriHull (Q, wL k (Q 2 - 2 * δ), wL k (z_cut k))
        rw [← hmid]
        exact hSplitOneEdge Q (u_lo k) (wL k (z_cut k)) _ hlam0 hlam1
      · obtain ⟨hs_k_0, hs_k_1, _, _, hr_k_0, hr_k_1, hr_k_2, hr_k_3⟩ := hRatiosCut k hk
        obtain ⟨hs_kn_0, hs_kn_1, _, _, hr_kn_0, hr_kn_1, hr_kn_2, hr_kn_3⟩ := hRatiosCut kn hkn
        have hr_k_c : 0 < rRatio k (z_cut k) := lt_trans hr_k_0 hr_k_1
        have hr_kn_c : 0 < rRatio kn (z_cut kn) := lt_trans hr_kn_0 hr_kn_1
        have hr_k_b : 0 < rRatio k (Q 2 - 2 * δ) := lt_trans hr_k_c hr_k_2
        have hr_kn_b : 0 < rRatio kn (Q 2 - 2 * δ) := lt_trans hr_kn_c hr_kn_2
        by_cases hulo : u_lo k = u_lo kn
        · let ι := triAffMap (u_lo k) (u_hi k) (u_hi kn)
          have hι_k : ∀ z : ℝ, ι (sRatio k z, 0) = wL k z := fun z => by
            dsimp only [ι]
            rw [hAffX0, ← hr_one_sub_s k z hk, ← hwL_expand k z hk]
          have hι_kn : ∀ z : ℝ, ι (0, sRatio kn z) = wL kn z := fun z => by
            dsimp only [ι]
            rw [hAff0Y, hulo, ← hr_one_sub_s kn z hkn, ← hwL_expand kn z hkn]
          have hLoForm : ∀ (z : Fin W_γ.length → ℝ),
              0 < sRatio k (z k) → 0 < sRatio kn (z kn) →
              surfCarrier (lowerSliceTrisAt Q W_γ u_lo u_hi z k) =
                ι '' corner2D (sRatio k (z k)) (sRatio kn (z kn)) := by
            intro z hs1 hs2
            unfold lowerSliceTrisAt
            dsimp only
            rw [hDecF hk, hDecF hkn, hDecT hulo]
            simp only [Bool.false_eq_true, ↓reduceIte, hCarrierSingle]
            rw [← hCorner2D _ _ hs1 hs2, hAffImg, hAff00]
            dsimp only [ι] at hι_k hι_kn ⊢
            rw [hι_k, hι_kn]
          rw [hLoForm z_cut (lt_trans hs_k_0 hs_k_1) (lt_trans hs_kn_0 hs_kn_1),
              hLoForm z_bot hs_k_0 hs_kn_0,
              hWallB2 k z_bot z_cut hk hkn hulo hs_k_0 hs_k_1 hs_kn_0 hs_kn_1]
          dsimp only [ι, z_bot]
          rw [← Set.image_union, hCornerSlabUnion _ _ _ _ hs_k_0 hs_k_1 hs_kn_0 hs_kn_1]
        · have huhi : u_hi k = u_hi kn := hu_hi_eq k hk hkn hulo
          let ι := triAffMap (u_hi k) (u_lo k) (u_lo kn)
          have hι_k : ∀ z : ℝ, ι (rRatio k z, 0) = wL k z := fun z => by
            dsimp only [ι]
            rw [hAffX0, ← hs_one_sub_r k z hk, add_comm, ← hwL_expand k z hk]
          have hι_kn : ∀ z : ℝ, ι (0, rRatio kn z) = wL kn z := fun z => by
            dsimp only [ι]
            rw [hAff0Y, huhi, ← hs_one_sub_r kn z hkn, add_comm, ← hwL_expand kn z hkn]
          have hLoForm : ∀ (z : Fin W_γ.length → ℝ),
              0 < rRatio k (z k) → rRatio k (z k) < 1 →
              0 < rRatio kn (z kn) → rRatio kn (z kn) < 1 →
              surfCarrier (lowerSliceTrisAt Q W_γ u_lo u_hi z k) =
                ι '' slab2D (rRatio k (z k)) (rRatio kn (z kn)) 1 1 := by
            intro z ha1 hb1 ha2 hb2
            unfold lowerSliceTrisAt
            dsimp only
            rw [hDecF hk, hDecF hkn, hDecF hulo]
            simp only [Bool.false_eq_true, ↓reduceIte, hCarrierPair]
            rw [← hSlabDiagB _ _ 1 1 ha1 hb1 ha2 hb2, Set.image_union,
              hAffImg, hAffImg, hAff10, hAff01]
            dsimp only [ι] at hι_k hι_kn ⊢
            rw [hι_k, hι_kn, Set.union_comm]
            congr 1
            · exact hTriHullPerm _ _ (fun x => by
                simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff, wL]; tauto)
            · exact hTriHullPerm _ _ (fun x => by
                simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff, wL]; tauto)
          rw [hLoForm z_cut hr_k_c (lt_trans hr_k_2 hr_k_3) hr_kn_c (lt_trans hr_kn_2 hr_kn_3),
              hLoForm z_bot hr_k_b hr_k_3 hr_kn_b hr_kn_3,
              hWallB1 k z_bot z_cut hk hkn huhi hr_k_c hr_k_2 hr_kn_c hr_kn_2]
          dsimp only [ι, z_bot]
          rw [← Set.image_union, hSlabSlabUnion _ _ _ _ hr_k_c hr_k_2 hr_k_3 hr_kn_c hr_kn_2 hr_kn_3]

  constructor
  · dsimp only [S₁_fixed, z_top]
    rw [hCollarU1Eq z_cut, hCollarU1Eq (fun _ => Q 2 + 2 * δ),
        Set.union_assoc, ← Set.iUnion_union_distrib]
    congr 1
    exact congrArg Set.iUnion (funext hSliceUpEq)
  · dsimp only [S₂_fixed, z_bot]
    rw [hCollarU2Eq z_cut, hCollarU2Eq (fun _ => Q 2 - 2 * δ),
        Set.union_assoc, ← Set.iUnion_union_distrib]
    congr 1
    exact congrArg Set.iUnion (funext hSliceLoEq)


theorem slanted_hemisphere_trim_walls_and_norm_guard : ∀ (K : List (R3 × R3 × R3)) (Q : R3) (W_γ : List R3) (S₁_open S₂_open : Set R3)
      (u_lo u_hi : Fin W_γ.length → R3) (δ : ℝ) (z_dep z_elev : Fin W_γ.length → ℝ),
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
      0 < δ →
      (∀ v ∈ surfVertFinset K, v ≠ Q → 4 * δ ≤ |v 2 - Q 2|) →
      (∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt = Q → z_dep k = Q 2 ∧ z_elev k = Q 2) →
      (∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q →
        z_dep k ∈ Set.Ioo (Q 2 - δ) (Q 2) ∧ z_elev k ∈ Set.Ioo (Q 2) (Q 2 + δ)) →
      let wL := wLiftAtZ Q W_γ u_lo u_hi
      let V_γ_lo := List.ofFn (fun k : Fin W_γ.length => wL k (z_dep k))
      let V_γ_hi := List.ofFn (fun k : Fin W_γ.length => wL k (z_elev k))
      let U₁_trim := collarU1Trim K Q W_γ S₁_open u_lo u_hi z_elev
      let U₂_trim := collarU2Trim K Q W_γ S₁_open u_lo u_hi z_dep
      let U₁_plus := collarU1Plus K Q W_γ S₁_open u_lo u_hi z_dep z_elev
      let U₂_plus := collarU2Plus K Q W_γ S₁_open u_lo u_hi z_dep z_elev
      surfCarrier K = surfCarrier U₁_plus ∪ surfCarrier U₂_trim ∧
      surfCarrier K = surfCarrier U₂_plus ∪ surfCarrier U₁_trim ∧
      IsConformingTriList (U₁_plus ++ U₂_trim) ∧
      IsConformingTriList (U₂_plus ++ U₁_trim) ∧
      surfCarrier U₁_plus ∩ surfCarrier U₂_trim = plEdgeUnion V_γ_lo ∧
      surfCarrier U₂_plus ∩ surfCarrier U₁_trim = plEdgeUnion V_γ_hi ∧
      (surfCarrier U₁_plus \ plEdgeUnion V_γ_lo).Nonempty ∧
      IsPreconnected (surfCarrier U₁_plus \ plEdgeUnion V_γ_lo) ∧
      (surfCarrier U₂_trim \ plEdgeUnion V_γ_lo).Nonempty ∧
      IsPreconnected (surfCarrier U₂_trim \ plEdgeUnion V_γ_lo) ∧
      (surfCarrier U₂_plus \ plEdgeUnion V_γ_hi).Nonempty ∧
      IsPreconnected (surfCarrier U₂_plus \ plEdgeUnion V_γ_hi) ∧
      (surfCarrier U₁_trim \ plEdgeUnion V_γ_hi).Nonempty ∧
      IsPreconnected (surfCarrier U₁_trim \ plEdgeUnion V_γ_hi) ∧
      (∀ k : Fin W_γ.length,
        let kn : Fin W_γ.length :=
          ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
        ∀ A ∈ upperSliceTrisAt Q W_γ u_lo u_hi z_elev k ++
            stripSliceTrisAt Q W_γ u_lo u_hi z_dep z_elev k ++
            lowerSliceTrisAt Q W_γ u_lo u_hi z_dep k,
          (∃ t ∈ K, segment ℝ (W_γ[k.val]'k.isLt) (W_γ[kn.val]'kn.isLt) ⊆ surfTriHull t ∧
            surfTriHull A ⊆ surfTriHull t) ∧
          surfTriHull A ∩ segment ℝ (wL k (z_elev k)) (wL kn (z_elev kn)) =
            convexHull ℝ (surfTriVerts A ∩ {wL k (z_elev k), wL kn (z_elev kn)}) ∧
          surfTriHull A ∩ segment ℝ (wL k (z_dep k)) (wL kn (z_dep kn)) =
            convexHull ℝ (surfTriVerts A ∩ {wL k (z_dep k), wL kn (z_dep kn)})) ∧
      (∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q →
        ∀ z ∈ Set.Ioo (Q 2 - δ) (Q 2 + δ),
          ∃ u ∈ (surfCarrier U₁_trim \ plEdgeUnion V_γ_hi) ∪
            (surfCarrier U₂_trim \ plEdgeUnion V_γ_lo),
            ‖wL k z - Q‖ < ‖u - Q‖) ∧
      (∀ y ∈ surfCarrier K \ ((surfCarrier U₁_trim \ plEdgeUnion V_γ_hi) ∪
          (surfCarrier U₂_trim \ plEdgeUnion V_γ_lo)),
        y = Q ∨ ∃ u ∈ (surfCarrier U₁_trim \ plEdgeUnion V_γ_hi) ∪
          (surfCarrier U₂_trim \ plEdgeUnion V_γ_lo), ‖y - Q‖ < ‖u - Q‖) ∧
      (∃ S₁_fixed S₂_fixed : Set R3,
        (∀ x ∈ S₁_fixed,
          x ∈ surfCarrier (nonSliceTris K W_γ) ∨
          2 * δ ≤ |x 2 - Q 2| ∨
          ∃ a b : Fin W_γ.length,
            W_γ[a.val]'a.isLt = Q ∧
            W_γ[b.val]'b.isLt ≠ Q ∧
            (b.val = (a.val + 1) % W_γ.length ∨ a.val = (b.val + 1) % W_γ.length) ∧
            x ∈ convexHull ℝ ({Q, wL b (Q 2 + 2 * δ), u_hi b} : Set R3)) ∧
        (∀ x ∈ S₂_fixed,
          x ∈ surfCarrier (nonSliceTris K W_γ) ∨
          2 * δ ≤ |x 2 - Q 2| ∨
          ∃ a b : Fin W_γ.length,
            W_γ[a.val]'a.isLt = Q ∧
            W_γ[b.val]'b.isLt ≠ Q ∧
            (b.val = (a.val + 1) % W_γ.length ∨ a.val = (b.val + 1) % W_γ.length) ∧
            x ∈ convexHull ℝ ({Q, u_lo b, wL b (Q 2 - 2 * δ)} : Set R3)) ∧
        surfCarrier U₁_trim =
          S₁_fixed ∪
            (⋃ k : Fin W_γ.length,
              let kn : Fin W_γ.length :=
                ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
              wCollarWallSet Q W_γ u_lo u_hi z_elev (fun _ => Q 2 + 2 * δ) k kn) ∧
        surfCarrier U₁_plus =
          S₁_fixed ∪
            (⋃ k : Fin W_γ.length,
              let kn : Fin W_γ.length :=
                ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
              wCollarWallSet Q W_γ u_lo u_hi z_dep (fun _ => Q 2 + 2 * δ) k kn) ∧
        surfCarrier U₂_plus =
          S₂_fixed ∪
            (⋃ k : Fin W_γ.length,
              let kn : Fin W_γ.length :=
                ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
              wCollarWallSet Q W_γ u_lo u_hi (fun _ => Q 2 - 2 * δ) z_elev k kn) ∧
        surfCarrier U₂_trim =
          S₂_fixed ∪
            (⋃ k : Fin W_γ.length,
              let kn : Fin W_γ.length :=
                ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
              wCollarWallSet Q W_γ u_lo u_hi (fun _ => Q 2 - 2 * δ) z_dep k kn)) :=
by
  classical
  intro K Q W_γ S₁_open S₂_open u_lo u_hi δ z_dep z_elev
    hConfK hGenK hSlice hStrad_u hδ_pos hVertSep4 hZ_root hZ_act
  let wL := wLiftAtZ Q W_γ u_lo u_hi
  let V_γ_lo := List.ofFn (fun k : Fin W_γ.length => wL k (z_dep k))
  let V_γ_hi := List.ofFn (fun k : Fin W_γ.length => wL k (z_elev k))
  let U₁_trim := collarU1Trim K Q W_γ S₁_open u_lo u_hi z_elev
  let U₂_trim := collarU2Trim K Q W_γ S₁_open u_lo u_hi z_dep
  let U₁_plus := collarU1Plus K Q W_γ S₁_open u_lo u_hi z_dep z_elev
  let U₂_plus := collarU2Plus K Q W_γ S₁_open u_lo u_hi z_dep z_elev

  have hDecT : ∀ {P : Prop}, P → @decide P (Classical.propDecidable P) = true :=
    fun h => @decide_eq_true _ (Classical.propDecidable _) h
  have hDecF : ∀ {P : Prop}, ¬ P → @decide P (Classical.propDecidable P) = false :=
    fun h => @decide_eq_false _ (Classical.propDecidable _) h

  
  obtain ⟨hCar_U1p, hCar_U2p, hCarK_1, hCarK_2, hConf_1, hConf_2,
      hSeam_lo, hSeam_hi, hSliceSubA⟩ :=
    slice_subdiv_conforming_and_seam_intersections K Q W_γ S₁_open S₂_open u_lo u_hi δ z_dep z_elev
      hConfK hGenK hSlice hStrad_u hδ_pos hVertSep4 hZ_root hZ_act

  
  have hz_dep_in : ∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q →
      z_dep k ∈ Set.Ioo (Q 2 - δ) (Q 2 + δ) :=
    fun k hk => ⟨(hZ_act k hk).1.1, by linarith [(hZ_act k hk).1.2]⟩
  have hz_elev_in : ∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q →
      z_elev k ∈ Set.Ioo (Q 2 - δ) (Q 2 + δ) :=
    fun k hk => ⟨by linarith [(hZ_act k hk).2.1], (hZ_act k hk).2.2⟩

  obtain ⟨hNe_U1d, hPre_U1d, hNe_U2t, hPre_U2t⟩ :=
    trimmed_hemisphere_open_complements_preconnected K Q W_γ S₁_open S₂_open u_lo u_hi δ z_dep
      hConfK hGenK hSlice hStrad_u hδ_pos hVertSep4 (fun k hk => (hZ_root k hk).1) hz_dep_in
  have hNe_U1p : (surfCarrier U₁_plus \ plEdgeUnion V_γ_lo).Nonempty := by
    rwa [hCar_U1p]
  have hPre_U1p : IsPreconnected (surfCarrier U₁_plus \ plEdgeUnion V_γ_lo) := by
    rwa [hCar_U1p]

  obtain ⟨hNe_U1t, hPre_U1t, hNe_U2e, hPre_U2e⟩ :=
    trimmed_hemisphere_open_complements_preconnected K Q W_γ S₁_open S₂_open u_lo u_hi δ z_elev
      hConfK hGenK hSlice hStrad_u hδ_pos hVertSep4 (fun k hk => (hZ_root k hk).2) hz_elev_in
  have hNe_U2p : (surfCarrier U₂_plus \ plEdgeUnion V_γ_hi).Nonempty := by
    rwa [hCar_U2p]
  have hPre_U2p : IsPreconnected (surfCarrier U₂_plus \ plEdgeUnion V_γ_hi) := by
    rwa [hCar_U2p]

  
  obtain ⟨S₁_fixed, S₂_fixed, hS₁_pred, hS₂_pred, hWall_all⟩ :=
    slanted_hemisphere_fixed_and_collar_wall_decomp K Q W_γ S₁_open S₂_open u_lo u_hi δ
      hConfK hGenK hSlice hStrad_u hδ_pos hVertSep4
  obtain ⟨hWall_U1t, hWall_U2e⟩ :=
    hWall_all z_elev (fun k hk => (hZ_root k hk).2) hz_elev_in
  obtain ⟨hWall_U1d, hWall_U2t⟩ :=
    hWall_all z_dep (fun k hk => (hZ_root k hk).1) hz_dep_in

  
  have hwL_z_eq : ∀ (j : Fin W_γ.length) (z : ℝ), W_γ[j.val]'j.isLt ≠ Q →
      (wL j z) 2 = z := by
    intro j z hj_ne
    obtain ⟨_, _, hlo_lt, hhi_gt, _, _⟩ := hStrad_u j hj_ne
    have hd_ne : (u_hi j) 2 - (u_lo j) 2 ≠ 0 := by linarith
    dsimp only [wL, wLiftAtZ]
    rw [hDecF hj_ne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    change (((u_hi j) 2 - z) / ((u_hi j) 2 - (u_lo j) 2)) * (u_lo j) 2 +
      ((z - (u_lo j) 2) / ((u_hi j) 2 - (u_lo j) 2)) * (u_hi j) 2 = z
    field_simp [hd_ne]; ring

  have hVhi_z_le : ∀ x ∈ plEdgeUnion V_γ_hi, x 2 ≤ Q 2 + δ := by
    have hVertLe : ∀ j : Fin W_γ.length, (wL j (z_elev j)) 2 ≤ Q 2 + δ := by
      intro j
      by_cases hjQ : W_γ[j.val]'j.isLt = Q
      · have hw : wL j (z_elev j) = Q := by
          dsimp only [wL, wLiftAtZ]; simp [hDecT hjQ]
        rw [hw]; linarith
      · rw [hwL_z_eq j (z_elev j) hjQ]
        exact le_of_lt (hZ_act j hjQ).2.2
    intro x hx
    simp only [plEdgeUnion, Set.mem_iUnion] at hx
    rcases hx with ⟨j, hxj⟩
    have hjW : j.val < W_γ.length := by simpa [V_γ_hi] using j.isLt
    let kw : Fin W_γ.length := ⟨j.val, hjW⟩
    let knw : Fin W_γ.length := ⟨(kw.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt kw.isLt)⟩
    have h1 : V_γ_hi[j.val]'j.isLt = wL kw (z_elev kw) := by simp [V_γ_hi, kw]
    have h2 : V_γ_hi[(j.val + 1) % V_γ_hi.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
        wL knw (z_elev knw) := by simp [V_γ_hi, kw, knw]
    rw [h1, h2, segment_eq_image₂] at hxj
    rcases hxj with ⟨⟨a, b⟩, ⟨ha0, hb0, hab⟩, rfl⟩
    dsimp only at ha0 hb0 hab ⊢
    have hkw := hVertLe kw
    have hknw := hVertLe knw
    have hx2 : (a • wL kw (z_elev kw) + b • wL knw (z_elev knw)) 2 =
        a * (wL kw (z_elev kw)) 2 + b * (wL knw (z_elev knw)) 2 := rfl
    rw [hx2]
    calc a * (wL kw (z_elev kw)) 2 + b * (wL knw (z_elev knw)) 2
        ≤ a * (Q 2 + δ) + b * (Q 2 + δ) :=
          add_le_add (mul_le_mul_of_nonneg_left hkw ha0) (mul_le_mul_of_nonneg_left hknw hb0)
      _ = (a + b) * (Q 2 + δ) := by ring
      _ = Q 2 + δ := by rw [hab, one_mul]

  have hVlo_z_ge : ∀ x ∈ plEdgeUnion V_γ_lo, Q 2 - δ ≤ x 2 := by
    have hVertGe : ∀ j : Fin W_γ.length, Q 2 - δ ≤ (wL j (z_dep j)) 2 := by
      intro j
      by_cases hjQ : W_γ[j.val]'j.isLt = Q
      · have hw : wL j (z_dep j) = Q := by
          dsimp only [wL, wLiftAtZ]; simp [hDecT hjQ]
        rw [hw]; linarith
      · rw [hwL_z_eq j (z_dep j) hjQ]
        exact le_of_lt (hZ_act j hjQ).1.1
    intro x hx
    simp only [plEdgeUnion, Set.mem_iUnion] at hx
    rcases hx with ⟨j, hxj⟩
    have hjW : j.val < W_γ.length := by simpa [V_γ_lo] using j.isLt
    let kw : Fin W_γ.length := ⟨j.val, hjW⟩
    let knw : Fin W_γ.length := ⟨(kw.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt kw.isLt)⟩
    have h1 : V_γ_lo[j.val]'j.isLt = wL kw (z_dep kw) := by simp [V_γ_lo, kw]
    have h2 : V_γ_lo[(j.val + 1) % V_γ_lo.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
        wL knw (z_dep knw) := by simp [V_γ_lo, kw, knw]
    rw [h1, h2, segment_eq_image₂] at hxj
    rcases hxj with ⟨⟨a, b⟩, ⟨ha0, hb0, hab⟩, rfl⟩
    dsimp only at ha0 hb0 hab ⊢
    have hkw := hVertGe kw
    have hknw := hVertGe knw
    have hx2 : (a • wL kw (z_dep kw) + b • wL knw (z_dep knw)) 2 =
        a * (wL kw (z_dep kw)) 2 + b * (wL knw (z_dep knw)) 2 := rfl
    rw [hx2]
    calc Q 2 - δ = (a + b) * (Q 2 - δ) := by rw [hab, one_mul]
      _ = a * (Q 2 - δ) + b * (Q 2 - δ) := by ring
      _ ≤ a * (wL kw (z_dep kw)) 2 + b * (wL knw (z_dep knw)) 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hkw ha0) (mul_le_mul_of_nonneg_left hknw hb0)

  
  have hNormLift : ∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q →
      ∀ z ∈ Set.Ioo (Q 2 - δ) (Q 2 + δ),
        ∃ u ∈ (surfCarrier U₁_trim \ plEdgeUnion V_γ_hi) ∪
          (surfCarrier U₂_trim \ plEdgeUnion V_γ_lo),
          ‖wL k z - Q‖ < ‖u - Q‖ := by
    intro k hk_ne z hz
    obtain ⟨hlo_mem, hhi_mem, hlo_lt, hhi_gt, _, _⟩ := hStrad_u k hk_ne
    have hhi_sep : 4 * δ ≤ |(u_hi k) 2 - Q 2| :=
      hVertSep4 (u_hi k) hhi_mem (fun hEq => by rw [hEq] at hhi_gt; exact lt_irrefl _ hhi_gt)
    have hlo_sep : 4 * δ ≤ |(u_lo k) 2 - Q 2| :=
      hVertSep4 (u_lo k) hlo_mem (fun hEq => by rw [hEq] at hlo_lt; exact lt_irrefl _ hlo_lt)
    have hhi_z : Q 2 + 4 * δ ≤ (u_hi k) 2 := by
      have habs : |(u_hi k) 2 - Q 2| = (u_hi k) 2 - Q 2 := abs_of_pos (sub_pos.mpr hhi_gt)
      linarith
    have hlo_z : (u_lo k) 2 ≤ Q 2 - 4 * δ := by
      have habs : |(u_lo k) 2 - Q 2| = Q 2 - (u_lo k) 2 := by
        rw [abs_of_neg (sub_neg.mpr hlo_lt)]; ring
      linarith

    let kn : Fin W_γ.length := ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
    have hex_hi : ∃ T ∈ upperSliceTrisAt Q W_γ u_lo u_hi z_elev k, u_hi k ∈ surfTriVerts T := by
      unfold upperSliceTrisAt
      dsimp only
      rw [hDecF hk_ne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hkn : W_γ[kn.val]'kn.isLt = Q
      · rw [hDecT hkn]
        exact ⟨(Q, wL k (z_elev k), u_hi k), by simp [wL], by simp [surfTriVerts]⟩
      · rw [hDecF hkn]
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hulo : u_lo k = u_lo kn
        · rw [hDecT hulo]
          exact ⟨(wL k (z_elev k), u_hi k, u_hi kn), by simp [wL, kn], by simp [surfTriVerts]⟩
        · rw [hDecF hulo]
          exact ⟨(wL k (z_elev k), wL kn (z_elev kn), u_hi k), by simp [wL, kn], by simp [surfTriVerts]⟩
    obtain ⟨T_hi, hThi_mem, huhi_v⟩ := hex_hi
    have huhi_open : u_hi k ∈ surfCarrier U₁_trim \ plEdgeUnion V_γ_hi := by
      refine ⟨?_, fun hMem => by linarith [hVhi_z_le (u_hi k) hMem]⟩
      simp only [surfCarrier, Set.mem_iUnion]
      refine ⟨T_hi, ?_, subset_convexHull ℝ (surfTriVerts T_hi) huhi_v⟩
      dsimp only [U₁_trim, collarU1Trim]
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, hThi_mem⟩)

    have hex_lo : ∃ T ∈ lowerSliceTrisAt Q W_γ u_lo u_hi z_dep k, u_lo k ∈ surfTriVerts T := by
      unfold lowerSliceTrisAt
      dsimp only
      rw [hDecF hk_ne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hkn : W_γ[kn.val]'kn.isLt = Q
      · rw [hDecT hkn]
        exact ⟨(Q, u_lo k, wL k (z_dep k)), by simp [wL], by simp [surfTriVerts]⟩
      · rw [hDecF hkn]
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hulo : u_lo k = u_lo kn
        · rw [hDecT hulo]
          exact ⟨(u_lo k, wL k (z_dep k), wL kn (z_dep kn)), by simp [wL, kn], by simp [surfTriVerts]⟩
        · rw [hDecF hulo]
          exact ⟨(u_lo k, u_lo kn, wL kn (z_dep kn)), by simp [wL, kn], by simp [surfTriVerts]⟩
    obtain ⟨T_lo, hTlo_mem, hulo_v⟩ := hex_lo
    have hulo_open : u_lo k ∈ surfCarrier U₂_trim \ plEdgeUnion V_γ_lo := by
      refine ⟨?_, fun hMem => by linarith [hVlo_z_ge (u_lo k) hMem]⟩
      simp only [surfCarrier, Set.mem_iUnion]
      refine ⟨T_lo, ?_, subset_convexHull ℝ (surfTriVerts T_lo) hulo_v⟩
      dsimp only [U₂_trim, collarU2Trim]
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, hTlo_mem⟩)

    let d : ℝ := (u_hi k) 2 - (u_lo k) 2
    have hd_pos : 0 < d := by dsimp only [d]; linarith
    have hd_ne : d ≠ 0 := ne_of_gt hd_pos
    let t : ℝ := (z - (u_lo k) 2) / d
    have ht_pos : 0 < t := div_pos (by linarith [hz.1]) hd_pos
    have h1t_eq : 1 - t = ((u_hi k) 2 - z) / d := by
      rw [eq_div_iff hd_ne]
      calc (1 - t) * d = 1 * d - t * d := sub_mul 1 t d
        _ = d - ((z - (u_lo k) 2) / d) * d := by dsimp only [t]; rw [one_mul]
        _ = d - (z - (u_lo k) 2) := by rw [div_mul_cancel₀ _ hd_ne]
        _ = (u_hi k) 2 - z := by dsimp only [d]; ring
    have h1t_pos : 0 < 1 - t := by
      rw [h1t_eq]; exact div_pos (by linarith [hz.2]) hd_pos
    have hwL_eq : wL k z = (1 - t) • u_lo k + t • u_hi k := by
      dsimp only [wL, wLiftAtZ]
      rw [hDecF hk_ne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [h1t_eq]
    let a : R3 := u_lo k - Q
    let b : R3 := u_hi k - Q
    have hwQ_eq : wL k z - Q = (1 - t) • a + t • b := by
      rw [hwL_eq]
      dsimp only [a, b]
      calc ((1 - t) • u_lo k + t • u_hi k) - Q
          = ((1 - t) • u_lo k + t • u_hi k) - ((1 - t) + t) • Q := by
              rw [sub_add_cancel, one_smul]
        _ = (1 - t) • (u_lo k - Q) + t • (u_hi k - Q) := by
              rw [add_smul, smul_sub, smul_sub]; abel
    have hab_ne : a - b ≠ 0 := by
      intro h0
      have h2 : (a - b) 2 = 0 := by rw [h0]; rfl
      have h2' : (a - b) 2 = (u_lo k) 2 - (u_hi k) 2 := by
        dsimp only [a, b]; simp only [PiLp.sub_apply]; ring
      linarith
    have hab_sq_pos : 0 < ‖a - b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hab_ne)
    have hQuad : ‖(1 - t) • a + t • b‖ ^ 2 =
        (1 - t) * ‖a‖ ^ 2 + t * ‖b‖ ^ 2 - t * (1 - t) * ‖a - b‖ ^ 2 := by
      have hAdd := norm_add_sq_real ((1 - t) • a) (t • b)
      have hSub := norm_sub_sq_real a b
      have hSmulA : ‖(1 - t) • a‖ ^ 2 = (1 - t) ^ 2 * ‖a‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt h1t_pos), mul_pow]
      have hSmulB : ‖t • b‖ ^ 2 = t ^ 2 * ‖b‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos), mul_pow]
      have hInn : inner ℝ ((1 - t) • a) (t • b) = (1 - t) * t * inner ℝ a b := by
        rw [real_inner_smul_left, real_inner_smul_right]; ring
      rw [hSmulA, hSmulB, hInn] at hAdd
      linear_combination hAdd + (1 - t) * t * hSub
    have hDrop : 0 < t * (1 - t) * ‖a - b‖ ^ 2 :=
      mul_pos (mul_pos ht_pos h1t_pos) hab_sq_pos
    have ha_nn : 0 ≤ ‖a‖ := norm_nonneg a
    have hb_nn : 0 ≤ ‖b‖ := norm_nonneg b
    have hw_nn : 0 ≤ ‖wL k z - Q‖ := norm_nonneg _
    by_cases hab_le : ‖a‖ ≤ ‖b‖
    · have hsq_le : ‖a‖ ^ 2 ≤ ‖b‖ ^ 2 := by nlinarith
      have hsq_lt : ‖wL k z - Q‖ ^ 2 < ‖b‖ ^ 2 := by rw [hwQ_eq, hQuad]; nlinarith
      exact ⟨u_hi k, Or.inl huhi_open, by nlinarith⟩
    · have hsq_le : ‖b‖ ^ 2 ≤ ‖a‖ ^ 2 := by nlinarith
      have hsq_lt : ‖wL k z - Q‖ ^ 2 < ‖a‖ ^ 2 := by rw [hwQ_eq, hQuad]; nlinarith
      exact ⟨u_lo k, Or.inr hulo_open, by nlinarith⟩

  
  have hSeamSegInStrip : ∀ k : Fin W_γ.length,
      let kn : Fin W_γ.length := ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
      segment ℝ (wL k (z_elev k)) (wL kn (z_elev kn)) ⊆
        surfCarrier (collarStripTris Q W_γ u_lo u_hi z_dep z_elev) ∧
      segment ℝ (wL k (z_dep k)) (wL kn (z_dep kn)) ⊆
        surfCarrier (collarStripTris Q W_γ u_lo u_hi z_dep z_elev) := by
    intro k kn
    have hInStrip : ∀ T ∈ stripSliceTrisAt Q W_γ u_lo u_hi z_dep z_elev k,
        surfTriHull T ⊆ surfCarrier (collarStripTris Q W_γ u_lo u_hi z_dep z_elev) := by
      intro T hT x hx
      simp only [surfCarrier, Set.mem_iUnion, collarStripTris]
      exact ⟨T, List.mem_flatMap.mpr ⟨k, List.mem_finRange k, hT⟩, hx⟩
    by_cases hkQ : W_γ[k.val]'k.isLt = Q
    · have hw1 : wL k (z_elev k) = Q := by dsimp only [wL, wLiftAtZ]; simp [hDecT hkQ]
      have hw2 : wL k (z_dep k) = Q := by dsimp only [wL, wLiftAtZ]; simp [hDecT hkQ]
      let T0 : R3 × R3 × R3 := (Q, wL kn (z_dep kn), wL kn (z_elev kn))
      have hT0 : T0 ∈ stripSliceTrisAt Q W_γ u_lo u_hi z_dep z_elev k := by
        unfold stripSliceTrisAt; dsimp only; rw [hDecT hkQ]; simp [T0, wL, kn]
      constructor
      · rw [hw1]
        exact Set.Subset.trans
          (segment_subset_convexHull (by simp [T0, surfTriVerts]) (by simp [T0, surfTriVerts]))
          (hInStrip T0 hT0)
      · rw [hw2]
        exact Set.Subset.trans
          (segment_subset_convexHull (by simp [T0, surfTriVerts]) (by simp [T0, surfTriVerts]))
          (hInStrip T0 hT0)
    · by_cases hknQ : W_γ[kn.val]'kn.isLt = Q
      · have hw1 : wL kn (z_elev kn) = Q := by dsimp only [wL, wLiftAtZ]; simp [hDecT hknQ]
        have hw2 : wL kn (z_dep kn) = Q := by dsimp only [wL, wLiftAtZ]; simp [hDecT hknQ]
        let T0 : R3 × R3 × R3 := (Q, wL k (z_dep k), wL k (z_elev k))
        have hT0 : T0 ∈ stripSliceTrisAt Q W_γ u_lo u_hi z_dep z_elev k := by
          unfold stripSliceTrisAt; dsimp only
          rw [hDecF hkQ, hDecT hknQ]; simp [T0, wL]
        constructor
        · rw [hw1]
          exact Set.Subset.trans
            (segment_subset_convexHull (by simp [T0, surfTriVerts]) (by simp [T0, surfTriVerts]))
            (hInStrip T0 hT0)
        · rw [hw2]
          exact Set.Subset.trans
            (segment_subset_convexHull (by simp [T0, surfTriVerts]) (by simp [T0, surfTriVerts]))
            (hInStrip T0 hT0)
      · let i₀ := if k.val < kn.val then k else kn
        let i₁ := if k.val < kn.val then kn else k
        let T_lo : R3 × R3 × R3 := (wL i₀ (z_dep i₀), wL i₁ (z_dep i₁), wL i₁ (z_elev i₁))
        let T_hi : R3 × R3 × R3 := (wL i₀ (z_dep i₀), wL i₁ (z_elev i₁), wL i₀ (z_elev i₀))
        have hT_lo : T_lo ∈ stripSliceTrisAt Q W_γ u_lo u_hi z_dep z_elev k := by
          unfold stripSliceTrisAt; dsimp only
          rw [hDecF hkQ, hDecF hknQ]
          by_cases hlt : k.val < kn.val <;> simp [T_lo, i₀, i₁, wL, kn, hlt]
        have hT_hi : T_hi ∈ stripSliceTrisAt Q W_γ u_lo u_hi z_dep z_elev k := by
          unfold stripSliceTrisAt; dsimp only
          rw [hDecF hkQ, hDecF hknQ]
          by_cases hlt : k.val < kn.val <;> simp [T_hi, i₀, i₁, wL, kn, hlt]
        constructor
        · refine Set.Subset.trans (segment_subset_convexHull ?_ ?_) (hInStrip T_hi hT_hi)
          · by_cases hlt : k.val < kn.val <;> simp [T_hi, surfTriVerts, i₀, i₁, hlt]
          · by_cases hlt : k.val < kn.val <;> simp [T_hi, surfTriVerts, i₀, i₁, hlt]
        · refine Set.Subset.trans (segment_subset_convexHull ?_ ?_) (hInStrip T_lo hT_lo)
          · by_cases hlt : k.val < kn.val <;> simp [T_lo, surfTriVerts, i₀, i₁, hlt]
          · by_cases hlt : k.val < kn.val <;> simp [T_lo, surfTriVerts, i₀, i₁, hlt]

  have hNormK : ∀ y ∈ surfCarrier K \ ((surfCarrier U₁_trim \ plEdgeUnion V_γ_hi) ∪
      (surfCarrier U₂_trim \ plEdgeUnion V_γ_lo)),
      y = Q ∨ ∃ u ∈ (surfCarrier U₁_trim \ plEdgeUnion V_γ_hi) ∪
        (surfCarrier U₂_trim \ plEdgeUnion V_γ_lo), ‖y - Q‖ < ‖u - Q‖ := by
    intro y ⟨hyK, hyNot⟩
    by_cases hyQ : y = Q
    · exact Or.inl hyQ
    · right
      have hyStrip : y ∈ surfCarrier (collarStripTris Q W_γ u_lo u_hi z_dep z_elev) := by
        rw [hCarK_1] at hyK
        rcases hyK with hy1p | hy2t
        · have hy1_or : y ∈ surfCarrier U₁_trim ∨
              y ∈ surfCarrier (collarStripTris Q W_γ u_lo u_hi z_dep z_elev) := by
            dsimp only [U₁_plus, collarU1Plus] at hy1p
            simp only [surfCarrier, Set.mem_iUnion, List.mem_append] at hy1p ⊢
            rcases hy1p with ⟨T, hT1 | hTs, hyT⟩
            · exact Or.inl ⟨T, hT1, hyT⟩
            · exact Or.inr ⟨T, hTs, hyT⟩
          rcases hy1_or with hy1t | hyStr
          · have hyHi : y ∈ plEdgeUnion V_γ_hi := by
              by_contra hNotHi
              exact hyNot (Or.inl ⟨hy1t, hNotHi⟩)
            simp only [plEdgeUnion, Set.mem_iUnion] at hyHi
            rcases hyHi with ⟨j, hxj⟩
            have hjW : j.val < W_γ.length := by simpa [V_γ_hi] using j.isLt
            let kw : Fin W_γ.length := ⟨j.val, hjW⟩
            let knw : Fin W_γ.length :=
              ⟨(kw.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt kw.isLt)⟩
            have h1 : V_γ_hi[j.val]'j.isLt = wL kw (z_elev kw) := by simp [V_γ_hi, kw]
            have h2 : V_γ_hi[(j.val + 1) % V_γ_hi.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
                wL knw (z_elev knw) := by simp [V_γ_hi, kw, knw]
            rw [h1, h2] at hxj
            exact (hSeamSegInStrip kw).1 hxj
          · exact hyStr
        · have hyLo : y ∈ plEdgeUnion V_γ_lo := by
            by_contra hNotLo
            exact hyNot (Or.inr ⟨hy2t, hNotLo⟩)
          simp only [plEdgeUnion, Set.mem_iUnion] at hyLo
          rcases hyLo with ⟨j, hxj⟩
          have hjW : j.val < W_γ.length := by simpa [V_γ_lo] using j.isLt
          let kw : Fin W_γ.length := ⟨j.val, hjW⟩
          let knw : Fin W_γ.length :=
            ⟨(kw.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt kw.isLt)⟩
          have h1 : V_γ_lo[j.val]'j.isLt = wL kw (z_dep kw) := by simp [V_γ_lo, kw]
          have h2 : V_γ_lo[(j.val + 1) % V_γ_lo.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
              wL knw (z_dep knw) := by simp [V_γ_lo, kw, knw]
          rw [h1, h2] at hxj
          exact (hSeamSegInStrip kw).2 hxj

      simp only [surfCarrier, Set.mem_iUnion, collarStripTris, List.mem_flatMap] at hyStrip
      rcases hyStrip with ⟨A, ⟨k, _, hA_mem⟩, hy_hull⟩
      let M := max (‖A.1 - Q‖) (max (‖A.2.1 - Q‖) (‖A.2.2 - Q‖))
      have hConvBall : Convex ℝ {x : R3 | ‖x - Q‖ ≤ M} := by
        intro x₁ hx₁ x₂ hx₂ a b ha hb hab
        have hEq : (a • x₁ + b • x₂) - Q = a • (x₁ - Q) + b • (x₂ - Q) := by
          calc (a • x₁ + b • x₂) - Q = (a • x₁ + b • x₂) - (a + b) • Q := by rw [hab, one_smul]
            _ = a • (x₁ - Q) + b • (x₂ - Q) := by rw [add_smul, smul_sub, smul_sub]; abel
        change ‖(a • x₁ + b • x₂) - Q‖ ≤ M
        rw [hEq]
        calc ‖a • (x₁ - Q) + b • (x₂ - Q)‖
            ≤ ‖a • (x₁ - Q)‖ + ‖b • (x₂ - Q)‖ := norm_add_le _ _
          _ = a * ‖x₁ - Q‖ + b * ‖x₂ - Q‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
          _ ≤ a * M + b * M :=
              add_le_add (mul_le_mul_of_nonneg_left hx₁ ha) (mul_le_mul_of_nonneg_left hx₂ hb)
          _ = (a + b) * M := by ring
          _ = M := by rw [hab, one_mul]
      have hSubBall : surfTriVerts A ⊆ {x : R3 | ‖x - Q‖ ≤ M} := by
        rintro v (rfl | rfl | rfl)
        · show ‖A.1 - Q‖ ≤ M; exact le_max_left _ _
        · show ‖A.2.1 - Q‖ ≤ M; exact le_trans (le_max_left _ _) (le_max_right _ _)
        · show ‖A.2.2 - Q‖ ≤ M; exact le_trans (le_max_right _ _) (le_max_right _ _)
      have hy_le_M : ‖y - Q‖ ≤ M := convexHull_min hSubBall hConvBall hy_hull
      have hy_pos : 0 < ‖y - Q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyQ)
      have hPick : ∃ v ∈ surfTriVerts A, ‖y - Q‖ ≤ ‖v - Q‖ := by
        rcases le_max_iff.mp hy_le_M with h1 | h23
        · exact ⟨A.1, by simp [surfTriVerts], h1⟩
        · rcases le_max_iff.mp h23 with h2 | h3
          · exact ⟨A.2.1, by simp [surfTriVerts], h2⟩
          · exact ⟨A.2.2, by simp [surfTriVerts], h3⟩
      rcases hPick with ⟨v, hv_mem, hy_le_v⟩
      have hv_ne_Q : v ≠ Q := by
        intro hEq
        rw [hEq, sub_self, norm_zero] at hy_le_v
        linarith
      have hVertForm : v = Q ∨ ∃ j : Fin W_γ.length,
          v = wL j (z_dep j) ∨ v = wL j (z_elev j) := by
        unfold stripSliceTrisAt at hA_mem
        dsimp only at hA_mem
        let kn : Fin W_γ.length := ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
        by_cases hkQ : W_γ[k.val]'k.isLt = Q
        · rw [hDecT hkQ] at hA_mem
          simp only [↓reduceIte, List.mem_singleton] at hA_mem
          rw [hA_mem] at hv_mem
          rcases hv_mem with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr ⟨kn, Or.inl rfl⟩
          · exact Or.inr ⟨kn, Or.inr rfl⟩
        · rw [hDecF hkQ] at hA_mem
          simp only [Bool.false_eq_true, ↓reduceIte] at hA_mem
          by_cases hknQ : W_γ[kn.val]'kn.isLt = Q
          · rw [hDecT hknQ] at hA_mem
            simp only [↓reduceIte, List.mem_singleton] at hA_mem
            rw [hA_mem] at hv_mem
            rcases hv_mem with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr ⟨k, Or.inl rfl⟩
            · exact Or.inr ⟨k, Or.inr rfl⟩
          · rw [hDecF hknQ] at hA_mem
            simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
              or_false] at hA_mem
            rcases hA_mem with hA1 | hA2
            · rw [hA1] at hv_mem
              rcases hv_mem with rfl | rfl | rfl
              · exact Or.inr ⟨_, Or.inl rfl⟩
              · exact Or.inr ⟨_, Or.inl rfl⟩
              · exact Or.inr ⟨_, Or.inr rfl⟩
            · rw [hA2] at hv_mem
              rcases hv_mem with rfl | rfl | rfl
              · exact Or.inr ⟨_, Or.inl rfl⟩
              · exact Or.inr ⟨_, Or.inr rfl⟩
              · exact Or.inr ⟨_, Or.inr rfl⟩
      rcases hVertForm with rfl | ⟨j, rfl | rfl⟩
      · exact False.elim (hv_ne_Q rfl)
      · have hj_ne_Q : W_γ[j.val]'j.isLt ≠ Q := by
          intro hjQ
          apply hv_ne_Q
          dsimp only [wL, wLiftAtZ]
          simp [hDecT hjQ]
        obtain ⟨u, hu_mem, hu_gt⟩ := hNormLift j hj_ne_Q (z_dep j) (hz_dep_in j hj_ne_Q)
        exact ⟨u, hu_mem, lt_of_le_of_lt hy_le_v hu_gt⟩
      · have hj_ne_Q : W_γ[j.val]'j.isLt ≠ Q := by
          intro hjQ
          apply hv_ne_Q
          dsimp only [wL, wLiftAtZ]
          simp [hDecT hjQ]
        obtain ⟨u, hu_mem, hu_gt⟩ := hNormLift j hj_ne_Q (z_elev j) (hz_elev_in j hj_ne_Q)
        exact ⟨u, hu_mem, lt_of_le_of_lt hy_le_v hu_gt⟩

  
  exact ⟨hCarK_1, hCarK_2, hConf_1, hConf_2, hSeam_lo, hSeam_hi,
    hNe_U1p, hPre_U1p, hNe_U2t, hPre_U2t,
    hNe_U2p, hPre_U2p, hNe_U1t, hPre_U1t,
    hSliceSubA, hNormLift, hNormK,
    ⟨S₁_fixed, S₂_fixed, hS₁_pred, hS₂_pred,
      hWall_U1t, hCar_U1p.trans hWall_U1d, hCar_U2p.trans hWall_U2e, hWall_U2t⟩⟩

