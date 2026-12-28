import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.OneHandle.Part31
import Submission.ConwayDiagram.OneHandle.Part32
import Submission.ConwayDiagram.OneHandle.Part34

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem spb_capped_surgery_component_split_and_zero_chi : ∀ (_hPartChi : pbPartitionChiAddProp)
      (_hGenus : OrientedSurfGenusParityProp)
      (_hClosedChi : ∀ K₂ : List AnnTri3,
        K₂ ≠ [] → IsOrientedTriSurf2 K₂ → annBdryEdges K₂ = [] →
        IsPreconnected (annSurfCarrier K₂) → -4 ≤ annNegTwoChi K₂)
      (K_cur K_rem D_minus D_plus : List AnnTri3)
      (T_mid B_bot B_top Γ_arc : Set R3),
      IsPreconnected (annSurfCarrier K_cur) →
      (let K_all := K_rem ++ D_minus ++ D_plus
       IsOrientedTriSurf2 K_all ∧
       annNegTwoChi K_all = -4 ∧
       annBdryCarrier K_all = B_bot ∪ B_top) →
      D_minus ≠ [] →
      IsPreconnected (annSurfCarrier D_minus) →
      D_plus ≠ [] →
      IsPreconnected (annSurfCarrier D_plus) →
      IsClosed T_mid →
      T_mid ⊆ annSurfCarrier K_cur →
      annSurfCarrier K_rem ⊆ annSurfCarrier K_cur →
      annSurfCarrier K_cur ⊆ annSurfCarrier K_rem ∪ T_mid →
      annSurfCarrier K_rem ∩ T_mid ⊆ annSurfCarrier D_minus ∪ annSurfCarrier D_plus →
      (T_mid ∩ annSurfCarrier D_minus).Nonempty →
      IsClosed B_bot →
      IsClosed B_top →
      B_bot.Nonempty →
      B_top.Nonempty →
      IsPreconnected B_bot →
      IsPreconnected B_top →
      Disjoint B_bot B_top →
      IsPreconnected Γ_arc →
      Γ_arc ⊆ annSurfCarrier K_rem →
      (Γ_arc ∩ B_bot).Nonempty →
      (Γ_arc ∩ B_top).Nonempty →
      ∃ K₁ K₂ : List AnnTri3,
        K₁ ≠ [] ∧
        IsOrientedTriSurf2 K₁ ∧
        IsPreconnected (annSurfCarrier K₁) ∧
        annNegTwoChi K₁ = 0 ∧
        annBdryCarrier K₁ = B_bot ∪ B_top ∧
        Γ_arc ⊆ annSurfCarrier K₁ ∧
        K₂ ≠ [] ∧
        IsOrientedTriSurf2 K₂ ∧
        annBdryEdges K₂ = [] ∧
        IsPreconnected (annSurfCarrier K₂) ∧
        annNegTwoChi K₂ = -4 ∧
        Disjoint (annSurfCarrier K₁) (annSurfCarrier K₂) ∧
        annSurfCarrier K₁ ∪ annSurfCarrier K₂ = annSurfCarrier (K_rem ++ D_minus ++ D_plus) ∧
        (∀ t ∈ K₁, t ∈ K_rem ++ D_minus ++ D_plus) ∧
        (∀ t ∈ K_rem ++ D_minus ++ D_plus, t ∈ K₁ ∨ t ∈ K₂) ∧
        (∀ t₁ ∈ K₁, ∀ t₂ ∈ K₂, Disjoint (spbTriVertSet t₁) (spbTriVertSet t₂)) :=
by
  intro _hPartChi _hGenus _hClosedChi K_cur K_rem D_minus D_plus T_mid B_bot B_top Γ_arc
    hKc_conn hKall hDm_ne hDm_pre hDp_ne hDp_pre
    hClosed_Tmid hTmid_sub_Kc hKrem_sub_Kc hKc_sub_rem_Tmid hRem_Tmid_caps hTmid_Dm_ne
    hClosed_Bbot hClosed_Btop hNe_Bbot hNe_Btop hPre_Bbot hPre_Btop hDisj_B
    hPre_Γ hΓ_sub_Krem hΓ_meets_Bbot hΓ_meets_Btop
  let K_all : List AnnTri3 := K_rem ++ D_minus ++ D_plus
  obtain ⟨hOri_all, hChi_all, hBdry_all⟩ :
      IsOrientedTriSurf2 K_all ∧ annNegTwoChi K_all = -4 ∧
      annBdryCarrier K_all = B_bot ∪ B_top := hKall

  have hClosedDichot : ∀ {S A B : Set R3},
      IsPreconnected S → IsClosed A → IsClosed B → Disjoint A B →
      S ⊆ A ∪ B → (S ∩ A).Nonempty → S ⊆ A := by
    intro S A B hPre hCA hCB hDisj hSub hNeA x hxS
    by_contra hxA
    have hxB : x ∈ B := by
      rcases hSub hxS with h | h
      · exact False.elim (hxA h)
      · exact h
    obtain ⟨y, hy⟩ :=
      isPreconnected_closed_iff.mp hPre A B hCA hCB hSub hNeA ⟨x, hxS, hxB⟩
    simp only [Set.mem_inter_iff] at hy
    exact Set.disjoint_left.mp hDisj (by tauto) (by tauto)

  have hCompCarrier : ∀ S : List AnnTri3, IsCompact (annSurfCarrier S) := by
    intro S
    induction S with
    | nil =>
      have hEmpty : annSurfCarrier [] = ∅ := by
        ext y
        simp [annSurfCarrier]
      rw [hEmpty]
      exact isCompact_empty
    | cons t ts ih =>
      have hCons : annSurfCarrier (t :: ts) = annTriSet t ∪ annSurfCarrier ts := by
        ext y
        simp [annSurfCarrier, List.mem_cons, or_and_right, exists_or]
      rw [hCons]
      have hFin : ({t.1, t.2.1, t.2.2} : Set R3).Finite :=
        ((Set.finite_singleton t.2.2).insert t.2.1).insert t.1
      have hCompTri : IsCompact (annTriSet t) := hFin.isCompact_convexHull (𝕜 := ℝ)
      exact hCompTri.union ih

  have hClosedCarrier : ∀ S : List AnnTri3, IsClosed (annSurfCarrier S) :=
    fun S => (hCompCarrier S).isClosed

  have hDirEdgeVerts : ∀ {S : List AnnTri3} {e : R3 × R3},
      e ∈ annDirEdges S →
      ∃ t ∈ S, e.1 ∈ spbTriVertSet t ∧ e.2 ∈ spbTriVertSet t ∧
        segment ℝ e.1 e.2 ⊆ annTriSet t := by
    intro S e he
    rcases List.mem_flatMap.mp he with ⟨t, ht, he_mem⟩
    refine ⟨t, ht, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he_mem
    rcases he_mem with rfl | rfl | rfl
    · refine ⟨by simp [spbTriVertSet], by simp [spbTriVertSet], ?_⟩
      exact (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp))
    · refine ⟨by simp [spbTriVertSet], by simp [spbTriVertSet], ?_⟩
      exact (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp))
    · refine ⟨by simp [spbTriVertSet], by simp [spbTriVertSet], ?_⟩
      exact (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp))

  have hBdrySubCarrier : ∀ S : List AnnTri3, annBdryCarrier S ⊆ annSurfCarrier S := by
    rintro S y ⟨e, heB, hySeg⟩
    obtain ⟨t, ht, _, _, hSegSub⟩ := hDirEdgeVerts (List.mem_of_mem_filter heB)
    exact ⟨t, ht, hSegSub hySeg⟩

  have hCarrierAppend : ∀ L₁ L₂ : List AnnTri3,
      annSurfCarrier (L₁ ++ L₂) = annSurfCarrier L₁ ∪ annSurfCarrier L₂ := by
    intro L₁ L₂
    ext y
    simp [annSurfCarrier, List.mem_append, or_and_right, exists_or]

  obtain ⟨z_b, hz_b⟩ := hNe_Bbot
  have hz_b_bdry : z_b ∈ annBdryCarrier K_all := by
    rw [hBdry_all]
    exact Or.inl hz_b
  obtain ⟨e₀, he₀_bdry, hzb_seg⟩ := hz_b_bdry
  have he₀_seg_sub : segment ℝ e₀.1 e₀.2 ⊆ B_bot ∪ B_top := by
    rw [← hBdry_all]
    intro y hy
    exact ⟨e₀, he₀_bdry, hy⟩
  have he₀_sub_Bbot : segment ℝ e₀.1 e₀.2 ⊆ B_bot :=
    hClosedDichot (convex_segment e₀.1 e₀.2 : Convex ℝ (segment ℝ e₀.1 e₀.2)).isPreconnected
      hClosed_Bbot hClosed_Btop hDisj_B he₀_seg_sub ⟨z_b, hzb_seg, hz_b⟩
  let v₀ : R3 := e₀.1
  have hv₀_Bbot : v₀ ∈ B_bot := he₀_sub_Bbot (left_mem_segment ℝ e₀.1 e₀.2)
  obtain ⟨t₀, ht₀_all, hv₀_t₀, _, _⟩ := hDirEdgeVerts (List.mem_of_mem_filter he₀_bdry)

  let adj : R3 → R3 → Prop :=
    fun u w => (u, w) ∈ annDirEdges K_all ∨ (w, u) ∈ annDirEdges K_all
  let V₁ : Set R3 := {w : R3 | Relation.ReflTransGen adj v₀ w}
  let P : AnnTri3 → Bool := fun t => @decide (t.1 ∈ V₁) (Classical.propDecidable _)
  let K₁ : List AnnTri3 := K_all.filter (fun t => P t)
  let K₂ : List AnnTri3 := K_all.filter (fun t => !P t)

  have hTriVertIff : ∀ t ∈ K_all, ∀ x ∈ spbTriVertSet t, x ∈ V₁ ↔ t.1 ∈ V₁ := by
    intro t ht x hx
    have he12 : (t.1, t.2.1) ∈ annDirEdges K_all :=
      List.mem_flatMap.mpr ⟨t, ht, by simp⟩
    have he31 : (t.2.2, t.1) ∈ annDirEdges K_all :=
      List.mem_flatMap.mpr ⟨t, ht, by simp⟩
    simp only [spbTriVertSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact Iff.rfl
    · exact ⟨fun h => h.tail (Or.inr he12), fun h => h.tail (Or.inl he12)⟩
    · exact ⟨fun h => h.tail (Or.inl he31), fun h => h.tail (Or.inr he31)⟩

  have hMemK1 : ∀ t : AnnTri3, t ∈ K₁ ↔ t ∈ K_all ∧ t.1 ∈ V₁ := by
    intro t
    rw [List.mem_filter]
    exact and_congr_right' (@decide_eq_true_iff _ (Classical.propDecidable _))

  have hMemK2 : ∀ t : AnnTri3, t ∈ K₂ ↔ t ∈ K_all ∧ t.1 ∉ V₁ := by
    intro t
    rw [List.mem_filter]
    constructor
    · rintro ⟨ht, hPt⟩
      refine ⟨ht, fun hIn => ?_⟩
      have hTrue : P t = true := (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr hIn
      rw [hTrue] at hPt
      exact Bool.noConfusion hPt
    · rintro ⟨ht, hNotIn⟩
      refine ⟨ht, ?_⟩
      cases hPt : P t
      · rfl
      · exact False.elim (hNotIn ((@decide_eq_true_iff _ (Classical.propDecidable _)).mp hPt))

  have hK1_sub_all : ∀ t ∈ K₁, t ∈ K_all := fun t ht => ((hMemK1 t).mp ht).1
  have hK2_sub_all : ∀ t ∈ K₂, t ∈ K_all := fun t ht => ((hMemK2 t).mp ht).1
  have hSplit_all : ∀ t ∈ K_all, t ∈ K₁ ∨ t ∈ K₂ := by
    intro t ht
    by_cases hIn : t.1 ∈ V₁
    · exact Or.inl ((hMemK1 t).mpr ⟨ht, hIn⟩)
    · exact Or.inr ((hMemK2 t).mpr ⟨ht, hIn⟩)

  have hv₀_V1 : v₀ ∈ V₁ := Relation.ReflTransGen.refl
  have ht₀_K1 : t₀ ∈ K₁ :=
    (hMemK1 t₀).mpr ⟨ht₀_all, (hTriVertIff t₀ ht₀_all v₀ hv₀_t₀).mp hv₀_V1⟩
  have hK1_ne : K₁ ≠ [] := List.ne_nil_of_mem ht₀_K1
  have hv₀_K1 : v₀ ∈ annSurfCarrier K₁ :=
    ⟨t₀, ht₀_K1, subset_convexHull ℝ _ hv₀_t₀⟩

  have hVertDisj : ∀ t₁ ∈ K₁, ∀ t₂ ∈ K₂, Disjoint (spbTriVertSet t₁) (spbTriVertSet t₂) := by
    intro t₁ ht₁ t₂ ht₂
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨ht₁_all, ht₁_V1⟩ := (hMemK1 t₁).mp ht₁
    obtain ⟨ht₂_all, ht₂_notV1⟩ := (hMemK2 t₂).mp ht₂
    have hx_V1 : x ∈ V₁ := (hTriVertIff t₁ ht₁_all x hx₁).mpr ht₁_V1
    exact ht₂_notV1 ((hTriVertIff t₂ ht₂_all x hx₂).mp hx_V1)

  have hPart := _hPartChi K_all P hOri_all (by
    intro v _ ⟨t₁, ht₁, hv₁, hP₁⟩ ⟨t₂, ht₂, hv₂, hP₂⟩
    have ht₁_K1 : t₁ ∈ K₁ := List.mem_filter.mpr ⟨ht₁, hP₁⟩
    have ht₂_K2 : t₂ ∈ K₂ := List.mem_filter.mpr ⟨ht₂, by rw [hP₂]; rfl⟩
    exact False.elim (Set.disjoint_left.mp (hVertDisj t₁ ht₁_K1 t₂ ht₂_K2) hv₁ hv₂))
  obtain ⟨hK1_ori, hK2_ori, hChi_sum, _, hBdryIff_K1, hBdryIff_K2⟩ :
      IsOrientedTriSurf2 K₁ ∧
      IsOrientedTriSurf2 K₂ ∧
      annNegTwoChi K_all = annNegTwoChi K₁ + annNegTwoChi K₂ ∧
      (∀ v ∈ annSurfVerts K₁, v ∈ annSurfVerts K₂ →
        ∃ x : R3, (v, x) ∈ annDirEdges K₁ ∧ (x, v) ∈ annDirEdges K₂) ∧
      (∀ e : R3 × R3, e ∈ annBdryEdges K₁ ↔
        (e ∈ annBdryEdges K_all ∧ e ∈ annDirEdges K₁) ∨
        (e ∈ annDirEdges K₁ ∧ (e.2, e.1) ∈ annDirEdges K₂)) ∧
      (∀ e : R3 × R3, e ∈ annBdryEdges K₂ ↔
        (e ∈ annBdryEdges K_all ∧ e ∈ annDirEdges K₂) ∨
        (e ∈ annDirEdges K₂ ∧ (e.2, e.1) ∈ annDirEdges K₁)) := hPart

  have hDisj_car : Disjoint (annSurfCarrier K₁) (annSurfCarrier K₂) := by
    rw [Set.disjoint_left]
    rintro y ⟨t₁, ht₁, hy₁⟩ ⟨t₂, ht₂, hy₂⟩
    have hInter : y ∈ annTriSet t₁ ∩ annTriSet t₂ := ⟨hy₁, hy₂⟩
    rw [hOri_all.2.2.2.1 t₁ (hK1_sub_all t₁ ht₁) t₂ (hK2_sub_all t₂ ht₂)] at hInter
    have hEmptyVert : ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2} = ∅ :=
      (hVertDisj t₁ ht₁ t₂ ht₂).inter_eq
    rw [hEmptyVert, convexHull_empty] at hInter
    exact hInter

  have hUnion_car : annSurfCarrier K₁ ∪ annSurfCarrier K₂ = annSurfCarrier K_all := by
    ext y
    constructor
    · rintro (⟨t, ht, hy⟩ | ⟨t, ht, hy⟩)
      · exact ⟨t, hK1_sub_all t ht, hy⟩
      · exact ⟨t, hK2_sub_all t ht, hy⟩
    · rintro ⟨t, ht, hy⟩
      rcases hSplit_all t ht with ht₁ | ht₂
      · exact Or.inl ⟨t, ht₁, hy⟩
      · exact Or.inr ⟨t, ht₂, hy⟩

  have hBlockSide : ∀ (W₁ W₂ : Set R3),
      IsClosed W₁ → IsClosed W₂ →
      annSurfCarrier K₁ ⊆ W₁ ∪ W₂ →
      (annSurfCarrier K₁ ∩ W₂).Nonempty →
      ¬ (annSurfCarrier K₁ ∩ (W₁ ∩ W₂)).Nonempty →
      v₀ ∉ W₁ := by
    intro W₁ W₂ hCW₁ hCW₂ hCovW hNeW₂ hNoW₁₂ hv₀W₁
    have hTriTrap : ∀ τ ∈ K₁, (annTriSet τ ∩ W₁).Nonempty → annTriSet τ ⊆ W₁ := by
      intro τ hτ hNeτW₁ y hyτ
      by_contra hyNotW₁
      have hyW₂ : y ∈ W₂ := by
        rcases hCovW ⟨τ, hτ, hyτ⟩ with h1 | h2
        · exact False.elim (hyNotW₁ h1)
        · exact h2
      have hSubτ : annTriSet τ ⊆ W₁ ∪ W₂ :=
        fun z hz => hCovW ⟨τ, hτ, hz⟩
      obtain ⟨q, hq⟩ :=
        isPreconnected_closed_iff.mp (convex_convexHull ℝ _).isPreconnected
          W₁ W₂ hCW₁ hCW₂ hSubτ hNeτW₁ ⟨y, hyτ, hyW₂⟩
      simp only [Set.mem_inter_iff] at hq
      exact hNoW₁₂ ⟨q, by simp only [Set.mem_inter_iff]; exact ⟨⟨τ, hτ, by tauto⟩, by tauto⟩⟩
    have hWalkW₁ : ∀ w : R3, Relation.ReflTransGen adj v₀ w → w ∈ V₁ ∧ w ∈ W₁ := by
      intro w hw
      induction hw with
      | refl => exact ⟨Relation.ReflTransGen.refl, hv₀W₁⟩
      | @tail u w h_v0u h_adj ih =>
        obtain ⟨huV₁, huW₁⟩ := ih
        have hEdgeτ : ∃ τ ∈ K_all, u ∈ spbTriVertSet τ ∧ w ∈ spbTriVertSet τ := by
          rcases h_adj with h1 | h2
          · obtain ⟨τ, hτ, hu, hw', _⟩ := hDirEdgeVerts h1
            exact ⟨τ, hτ, hu, hw'⟩
          · obtain ⟨τ, hτ, hw', hu, _⟩ := hDirEdgeVerts h2
            exact ⟨τ, hτ, hu, hw'⟩
        obtain ⟨τ, hτ_all, hu_τ, hw_τ⟩ := hEdgeτ
        have hτ_K1 : τ ∈ K₁ :=
          (hMemK1 τ).mpr ⟨hτ_all, (hTriVertIff τ hτ_all u hu_τ).mp huV₁⟩
        have hu_tri : u ∈ annTriSet τ := subset_convexHull ℝ _ hu_τ
        have hw_tri : w ∈ annTriSet τ := subset_convexHull ℝ _ hw_τ
        exact ⟨h_v0u.tail h_adj, hTriTrap τ hτ_K1 ⟨u, hu_tri, huW₁⟩ hw_tri⟩
    rcases hNeW₂ with ⟨z₂, ⟨τ₂, hτ₂_K1, hz₂_τ₂⟩, hz₂_W₂⟩
    have hτ₂_V1 : τ₂.1 ∈ V₁ := ((hMemK1 τ₂).mp hτ₂_K1).2
    have hτ₂_W1 : τ₂.1 ∈ W₁ := (hWalkW₁ τ₂.1 hτ₂_V1).2
    have hτ₂_tri : τ₂.1 ∈ annTriSet τ₂ := subset_convexHull ℝ _ (by simp)
    have hz₂_W₁ : z₂ ∈ W₁ := hTriTrap τ₂ hτ₂_K1 ⟨τ₂.1, hτ₂_tri, hτ₂_W1⟩ hz₂_τ₂
    exact hNoW₁₂ ⟨z₂, by simp only [Set.mem_inter_iff]; exact ⟨⟨τ₂, hτ₂_K1, hz₂_τ₂⟩, hz₂_W₁, hz₂_W₂⟩⟩

  have hK1_pre : IsPreconnected (annSurfCarrier K₁) := by
    rw [isPreconnected_closed_iff]
    intro A B hCA hCB hCovAB hNeA hNeB
    by_contra hNoAB
    rcases hCovAB hv₀_K1 with hv₀A | hv₀B
    · exact hBlockSide A B hCA hCB hCovAB hNeB hNoAB hv₀A
    · have hCovBA : annSurfCarrier K₁ ⊆ B ∪ A := Set.union_comm A B ▸ hCovAB
      have hNoBA : ¬ (annSurfCarrier K₁ ∩ (B ∩ A)).Nonempty := by
        rw [Set.inter_comm B A]; exact hNoAB
      exact hBlockSide B A hCB hCA hCovBA hNeA hNoBA hv₀B

  let X_span : Set R3 := (B_bot ∪ Γ_arc) ∪ B_top
  obtain ⟨p_b, hp_bΓ, hp_bB⟩ := hΓ_meets_Bbot
  obtain ⟨p_t, hp_tΓ, hp_tB⟩ := hΓ_meets_Btop
  have hPre_BG : IsPreconnected (B_bot ∪ Γ_arc) :=
    hPre_Bbot.union p_b hp_bB hp_bΓ hPre_Γ
  have hPre_span : IsPreconnected X_span :=
    hPre_BG.union p_t (Or.inr hp_tΓ) hp_tB hPre_Btop
  have hSpan_sub_all : X_span ⊆ annSurfCarrier K₁ ∪ annSurfCarrier K₂ := by
    rw [hUnion_car]
    rintro y ((hyB | hyΓ) | hyT)
    · apply hBdrySubCarrier K_all
      rw [hBdry_all]
      exact Or.inl hyB
    · rcases hΓ_sub_Krem hyΓ with ⟨t, ht_rem, hy_t⟩
      exact ⟨t, List.mem_append_left _ (List.mem_append_left _ ht_rem), hy_t⟩
    · apply hBdrySubCarrier K_all
      rw [hBdry_all]
      exact Or.inr hyT
  have hSpan_sub_K1 : X_span ⊆ annSurfCarrier K₁ :=
    hClosedDichot hPre_span (hClosedCarrier K₁) (hClosedCarrier K₂) hDisj_car
      hSpan_sub_all ⟨v₀, Or.inl (Or.inl hv₀_Bbot), hv₀_K1⟩
  have hΓ_sub_K1 : Γ_arc ⊆ annSurfCarrier K₁ :=
    fun y hy => hSpan_sub_K1 (Or.inl (Or.inr hy))
  have hB_sub_K1 : B_bot ∪ B_top ⊆ annSurfCarrier K₁ := by
    rintro y (hyB | hyT)
    · exact hSpan_sub_K1 (Or.inl (Or.inl hyB))
    · exact hSpan_sub_K1 (Or.inr hyT)

  have hNoCrossEdge : ∀ e : R3 × R3,
      ¬ (e ∈ annDirEdges K₁ ∧ (e.2, e.1) ∈ annDirEdges K₂) := by
    rintro e ⟨he₁, he₂⟩
    obtain ⟨t₁, ht₁, hx₁, _, _⟩ := hDirEdgeVerts he₁
    obtain ⟨t₂, ht₂, _, hx₂, _⟩ := hDirEdgeVerts he₂
    exact Set.disjoint_left.mp (hVertDisj t₁ ht₁ t₂ ht₂) hx₁ hx₂

  have hK2_bdry_nil : annBdryEdges K₂ = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro e he
    rcases (hBdryIff_K2 e).mp he with ⟨he_all, he_dir2⟩ | ⟨he_dir2, he_dir1⟩
    · have he1_K1 : e.1 ∈ annSurfCarrier K₁ := by
        apply hB_sub_K1
        rw [← hBdry_all]
        exact ⟨e, he_all, left_mem_segment ℝ e.1 e.2⟩
      obtain ⟨t₂, ht₂, _, _, hSeg2⟩ := hDirEdgeVerts he_dir2
      have he1_K2 : e.1 ∈ annSurfCarrier K₂ :=
        ⟨t₂, ht₂, hSeg2 (left_mem_segment ℝ e.1 e.2)⟩
      exact Set.disjoint_left.mp hDisj_car he1_K1 he1_K2
    · exact hNoCrossEdge (e.2, e.1) ⟨he_dir1, he_dir2⟩

  have hK1_bdry_edges_iff : ∀ e : R3 × R3,
      e ∈ annBdryEdges K₁ ↔ e ∈ annBdryEdges K_all := by
    intro e
    constructor
    · intro he
      rcases (hBdryIff_K1 e).mp he with ⟨he_all, _⟩ | hCross
      · exact he_all
      · exact False.elim (hNoCrossEdge e hCross)
    · intro he_all
      rcases List.mem_flatMap.mp (List.mem_of_mem_filter he_all) with ⟨t, ht_all, he_t⟩
      rcases hSplit_all t ht_all with ht₁ | ht₂
      · exact (hBdryIff_K1 e).mpr (Or.inl ⟨he_all, List.mem_flatMap.mpr ⟨t, ht₁, he_t⟩⟩)
      · exfalso
        have he_K2 : e ∈ annBdryEdges K₂ :=
          (hBdryIff_K2 e).mpr (Or.inl ⟨he_all, List.mem_flatMap.mpr ⟨t, ht₂, he_t⟩⟩)
        rw [hK2_bdry_nil] at he_K2
        nomatch he_K2

  have hK1_bdry : annBdryCarrier K₁ = B_bot ∪ B_top := by
    rw [← hBdry_all]
    ext y
    simp only [annBdryCarrier, Set.mem_setOf_eq]
    exact exists_congr fun e => and_congr_left fun _ => hK1_bdry_edges_iff e

  obtain ⟨g₁, hg₁⟩ :=
    _hGenus K₁ B_bot B_top hK1_ne hK1_ori hK1_pre
      hClosed_Bbot hClosed_Btop ⟨z_b, hz_b⟩ hNe_Btop hPre_Bbot hPre_Btop hDisj_B hK1_bdry
  have hg₁_nonneg : (0 : ℤ) ≤ (g₁ : ℤ) := Nat.cast_nonneg g₁

  have hK2_ne : K₂ ≠ [] := by
    intro hEq2
    have hChi_nil : annNegTwoChi K₂ = 0 := by
      rw [hEq2]
      simp [annNegTwoChi, annBdryEdges, annDirEdges, annSurfVerts]
    omega

  have hClopenHitsCaps : ∀ E : Set R3,
      E ⊆ annSurfCarrier K_all →
      IsClosed E →
      E.Nonempty →
      IsClosed (annSurfCarrier K_all \ E) →
      ¬ Disjoint E (annSurfCarrier D_minus ∪ annSurfCarrier D_plus) := by
    intro E hE_all hClE hNeE hClEc hDisjE
    have hE_rem : E ⊆ annSurfCarrier K_rem := by
      intro y hyE
      have hy_all : y ∈ annSurfCarrier ((K_rem ++ D_minus) ++ D_plus) := hE_all hyE
      rw [hCarrierAppend, hCarrierAppend] at hy_all
      rcases hy_all with (hy_rem | hy_dm) | hy_dp
      · exact hy_rem
      · exact False.elim (Set.disjoint_left.mp hDisjE hyE (Or.inl hy_dm))
      · exact False.elim (Set.disjoint_left.mp hDisjE hyE (Or.inr hy_dp))
    have hE_Kc : E ⊆ annSurfCarrier K_cur := fun y hy => hKrem_sub_Kc (hE_rem hy)
    let E' : Set R3 := ((annSurfCarrier K_all \ E) ∩ annSurfCarrier K_cur) ∪ T_mid
    have hClE' : IsClosed E' :=
      (hClEc.inter (hClosedCarrier K_cur)).union hClosed_Tmid
    have hCovKc : annSurfCarrier K_cur ⊆ E ∪ E' := by
      intro y hyKc
      rcases hKc_sub_rem_Tmid hyKc with ⟨t, ht_rem, hy_t⟩ | hyT
      · by_cases hyE : y ∈ E
        · exact Or.inl hyE
        · have hy_all : y ∈ annSurfCarrier K_all :=
            ⟨t, List.mem_append_left _ (List.mem_append_left _ ht_rem), hy_t⟩
          exact Or.inr (Or.inl ⟨⟨hy_all, hyE⟩, hyKc⟩)
      · exact Or.inr (Or.inr hyT)
    obtain ⟨y₀, hy₀E⟩ := hNeE
    obtain ⟨z₀, hz₀T, _⟩ := hTmid_Dm_ne
    obtain ⟨w, hw⟩ :=
      isPreconnected_closed_iff.mp hKc_conn E E' hClE hClE' hCovKc
        ⟨y₀, hE_Kc hy₀E, hy₀E⟩
        ⟨z₀, hTmid_sub_Kc hz₀T, Or.inr hz₀T⟩
    simp only [Set.mem_inter_iff] at hw
    have hwE : w ∈ E := hw.2.1
    have hwE' : w ∈ E' := hw.2.2
    rcases hwE' with ⟨⟨_, hwNotE⟩, _⟩ | hwT
    · exact hwNotE hwE
    · exact Set.disjoint_left.mp hDisjE hwE (hRem_Tmid_caps ⟨hE_rem hwE, hwT⟩)

  have hK2_pre : IsPreconnected (annSurfCarrier K₂) := by
    rw [isPreconnected_closed_iff]
    intro U V hClU hClV hCovUV hNeU hNeV
    by_contra hNoUV
    let C₀ : Set R3 := annSurfCarrier K₁
    let C₁ : Set R3 := annSurfCarrier K₂ ∩ U
    let C₂ : Set R3 := annSurfCarrier K₂ ∩ V
    have hCl0 : IsClosed C₀ := hClosedCarrier K₁
    have hCl1 : IsClosed C₁ := (hClosedCarrier K₂).inter hClU
    have hCl2 : IsClosed C₂ := (hClosedCarrier K₂).inter hClV
    have hD01 : Disjoint C₀ C₁ := hDisj_car.mono_right Set.inter_subset_left
    have hD02 : Disjoint C₀ C₂ := hDisj_car.mono_right Set.inter_subset_left
    have hD12 : Disjoint C₁ C₂ := by
      rw [Set.disjoint_left]
      rintro y ⟨hyK2, hyU⟩ ⟨_, hyV⟩
      exact hNoUV ⟨y, by simp [hyK2, hyU, hyV]⟩
    have hC12_eq : C₁ ∪ C₂ = annSurfCarrier K₂ := by
      ext y
      constructor
      · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
      · intro hy
        rcases hCovUV hy with hyU | hyV
        · exact Or.inl ⟨hy, hyU⟩
        · exact Or.inr ⟨hy, hyV⟩
    have hPart3 : C₀ ∪ (C₁ ∪ C₂) = annSurfCarrier K_all := by
      rw [hC12_eq, hUnion_car]
    have hSub0 : C₀ ⊆ annSurfCarrier K_all := by
      rw [← hPart3]; exact Set.subset_union_left
    have hSub1 : C₁ ⊆ annSurfCarrier K_all := by
      rw [← hPart3]; exact fun y hy => Or.inr (Or.inl hy)
    have hSub2 : C₂ ⊆ annSurfCarrier K_all := by
      rw [← hPart3]; exact fun y hy => Or.inr (Or.inr hy)
    have hDiff0 : annSurfCarrier K_all \ C₀ = C₁ ∪ C₂ := by
      ext y
      rw [← hPart3]
      simp only [Set.mem_diff, Set.mem_union]
      constructor
      · rintro ⟨h0 | h12, hnot0⟩
        · exact False.elim (hnot0 h0)
        · exact h12
      · intro h12
        refine ⟨Or.inr h12, fun h0 => ?_⟩
        rcases h12 with h1 | h2
        · exact Set.disjoint_left.mp hD01 h0 h1
        · exact Set.disjoint_left.mp hD02 h0 h2
    have hDiff1 : annSurfCarrier K_all \ C₁ = C₀ ∪ C₂ := by
      ext y
      rw [← hPart3]
      simp only [Set.mem_diff, Set.mem_union]
      constructor
      · rintro ⟨h0 | (h1 | h2), hnot1⟩
        · exact Or.inl h0
        · exact False.elim (hnot1 h1)
        · exact Or.inr h2
      · rintro (h0 | h2)
        · exact ⟨Or.inl h0, fun h1 => Set.disjoint_left.mp hD01 h0 h1⟩
        · exact ⟨Or.inr (Or.inr h2), fun h1 => Set.disjoint_left.mp hD12 h1 h2⟩
    have hDiff2 : annSurfCarrier K_all \ C₂ = C₀ ∪ C₁ := by
      ext y
      rw [← hPart3]
      simp only [Set.mem_diff, Set.mem_union]
      constructor
      · rintro ⟨h0 | (h1 | h2), hnot2⟩
        · exact Or.inl h0
        · exact Or.inr h1
        · exact False.elim (hnot2 h2)
      · rintro (h0 | h1)
        · exact ⟨Or.inl h0, fun h2 => Set.disjoint_left.mp hD02 h0 h2⟩
        · exact ⟨Or.inr (Or.inl h1), fun h2 => Set.disjoint_left.mp hD12 h1 h2⟩
    have hHit0 : ¬ Disjoint C₀ (annSurfCarrier D_minus ∪ annSurfCarrier D_plus) :=
      hClopenHitsCaps C₀ hSub0 hCl0 ⟨v₀, hv₀_K1⟩ (hDiff0 ▸ hCl1.union hCl2)
    have hHit1 : ¬ Disjoint C₁ (annSurfCarrier D_minus ∪ annSurfCarrier D_plus) :=
      hClopenHitsCaps C₁ hSub1 hCl1 hNeU (hDiff1 ▸ hCl0.union hCl2)
    have hHit2 : ¬ Disjoint C₂ (annSurfCarrier D_minus ∪ annSurfCarrier D_plus) :=
      hClopenHitsCaps C₂ hSub2 hCl2 hNeV (hDiff2 ▸ hCl0.union hCl1)
    have hCapTri : ∀ S : Set R3,
        IsPreconnected S → S.Nonempty → S ⊆ annSurfCarrier K_all →
        S ⊆ C₀ ∨ S ⊆ C₁ ∨ S ⊆ C₂ := by
      intro S hPreS ⟨z, hzS⟩ hS_all
      have hS_cov : S ⊆ C₀ ∪ (C₁ ∪ C₂) := hPart3.symm ▸ hS_all
      have hD0_12 : Disjoint C₀ (C₁ ∪ C₂) := Set.disjoint_union_right.mpr ⟨hD01, hD02⟩
      rcases hS_cov hzS with hz0 | hz12
      · exact Or.inl (hClosedDichot hPreS hCl0 (hCl1.union hCl2) hD0_12 hS_cov ⟨z, hzS, hz0⟩)
      · have hS_cov' : S ⊆ (C₁ ∪ C₂) ∪ C₀ := Set.union_comm C₀ (C₁ ∪ C₂) ▸ hS_cov
        have hS_12 : S ⊆ C₁ ∪ C₂ :=
          hClosedDichot hPreS (hCl1.union hCl2) hCl0 hD0_12.symm hS_cov' ⟨z, hzS, hz12⟩
        rcases hz12 with hz1 | hz2
        · exact Or.inr (Or.inl (hClosedDichot hPreS hCl1 hCl2 hD12 hS_12 ⟨z, hzS, hz1⟩))
        · have hS_21 : S ⊆ C₂ ∪ C₁ := Set.union_comm C₁ C₂ ▸ hS_12
          exact Or.inr (Or.inr (hClosedDichot hPreS hCl2 hCl1 hD12.symm hS_21 ⟨z, hzS, hz2⟩))
    have hNe_Dm : (annSurfCarrier D_minus).Nonempty := by
      cases hEq : D_minus with
      | nil => exact False.elim (hDm_ne hEq)
      | cons t _ => exact ⟨t.1, t, by simp, subset_convexHull ℝ _ (by simp)⟩
    have hNe_Dp : (annSurfCarrier D_plus).Nonempty := by
      cases hEq : D_plus with
      | nil => exact False.elim (hDp_ne hEq)
      | cons t _ => exact ⟨t.1, t, by simp, subset_convexHull ℝ _ (by simp)⟩
    have hSub_Dm_all : annSurfCarrier D_minus ⊆ annSurfCarrier K_all := by
      rintro y ⟨t, ht, hy⟩
      exact ⟨t, List.mem_append_left _ (List.mem_append_right _ ht), hy⟩
    have hSub_Dp_all : annSurfCarrier D_plus ⊆ annSurfCarrier K_all := by
      rintro y ⟨t, ht, hy⟩
      exact ⟨t, List.mem_append_right _ ht, hy⟩
    rcases hCapTri _ hDm_pre hNe_Dm hSub_Dm_all with hSm0 | hSm1 | hSm2 <;>
      rcases hCapTri _ hDp_pre hNe_Dp hSub_Dp_all with hSp0 | hSp1 | hSp2
    · exact hHit1 (Set.disjoint_union_right.mpr ⟨hD01.symm.mono_right hSm0, hD01.symm.mono_right hSp0⟩)
    · exact hHit2 (Set.disjoint_union_right.mpr ⟨hD02.symm.mono_right hSm0, hD12.symm.mono_right hSp1⟩)
    · exact hHit1 (Set.disjoint_union_right.mpr ⟨hD01.symm.mono_right hSm0, hD12.mono_right hSp2⟩)
    · exact hHit2 (Set.disjoint_union_right.mpr ⟨hD12.symm.mono_right hSm1, hD02.symm.mono_right hSp0⟩)
    · exact hHit0 (Set.disjoint_union_right.mpr ⟨hD01.mono_right hSm1, hD01.mono_right hSp1⟩)
    · exact hHit0 (Set.disjoint_union_right.mpr ⟨hD01.mono_right hSm1, hD02.mono_right hSp2⟩)
    · exact hHit1 (Set.disjoint_union_right.mpr ⟨hD12.mono_right hSm2, hD01.symm.mono_right hSp0⟩)
    · exact hHit0 (Set.disjoint_union_right.mpr ⟨hD02.mono_right hSm2, hD01.mono_right hSp1⟩)
    · exact hHit0 (Set.disjoint_union_right.mpr ⟨hD02.mono_right hSm2, hD02.mono_right hSp2⟩)

  have hGe_neg4 : -4 ≤ annNegTwoChi K₂ :=
    _hClosedChi K₂ hK2_ne hK2_ori hK2_bdry_nil hK2_pre
  have hK1_chi : annNegTwoChi K₁ = 0 := by omega
  have hK2_chi : annNegTwoChi K₂ = -4 := by omega

  exact ⟨K₁, K₂,
    hK1_ne, hK1_ori, hK1_pre, hK1_chi, hK1_bdry, hΓ_sub_K1,
    hK2_ne, hK2_ori, hK2_bdry_nil, hK2_pre, hK2_chi,
    hDisj_car, hUnion_car, hK1_sub_all, hSplit_all, hVertDisj⟩


theorem single_prism_blister_cleaning_step (_hTK : PAOrientedToolkitProp)
    (_hCut : CutSurfByPlanesProp)
    (_hGenus : OrientedSurfGenusParityProp)
    (_hWind : WindingEngineSpec)
    (_hInjAff : pbInjAffineSurfProp)
    (_hCapChi : pbCapAndClosedChiProp)
    (m : ℕ) (idx : Fin 4 × Fin (128 * m - 1))
    (h_tilde h_tilde_inv Ψ Ψ_inv : R3 → R3)
    (c₁ δ_x R_m c_c c_d c_flat c_mid : ℝ)
    (s_k ε : ℝ) (K : List AnnTri3)
    (hCont_ht : Continuous h_tilde)
    (hCont_inv : ContinuousOn h_tilde_inv (h_tilde '' Set.univ))
    (hLeft_ht : ∀ x : R3, h_tilde_inv (h_tilde x) = x)
    (hcc_pos : 0 < c_c) (hcflat_ge : c_c ≤ c_flat)
    (hcflat_lt : c_flat < c_mid) (hcmid_lt : c_mid < c_d) (hcd_lt : c_d < c₁)
    (hδ_pos : 0 < δ_x) (hRm : 4 ≤ R_m)
    (hsk_lo : -R_m + 1 / 16 ≤ s_k) (hsk_hi : s_k ≤ R_m - 1 / 16)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 512))
    (hChart : pbPrismChartSpec h_tilde h_tilde_inv c₁ δ_x R_m c_c c_d idx.1 s_k ε Ψ Ψ_inv c_flat)
    (hKne : K ≠ [])
    (hOri : IsOrientedTriSurf2 K)
    (hConn : IsPreconnected (annSurfCarrier K))
    (hChi : annNegTwoChi K = 0)
    (hBdry : annBdryCarrier K =
      h_tilde '' {x : R3 | |x 0| = c₁ ∧ max (|x 1|) (|x 2|) = R_m})
    (hSub_glob : annSurfCarrier K ⊆
      h_tilde '' {u : R3 | |u 0| ≤ c₁ ∧
        R_m - 9 / 1024 < max (|u 1|) (|u 2|) ∧ max (|u 1|) (|u 2|) < R_m + 9 / 1024})
    (hSub_loc : annSurfCarrier K ∩ (Ψ '' pbPrismDom c₁) ⊆
      h_tilde '' {u : R3 | |u 0| ≤ c₁ ∧
        R_m - 1 / 256 < max (|u 1|) (|u 2|) ∧ max (|u 1|) (|u 2|) < R_m + 1 / 256})
    (hPrismCol : {z : R3 | z ∈ annSurfCarrier K ∩ (Ψ '' pbPrismDom c₁) ∧ c_c ≤ |(Ψ_inv z) 0|} =
      Ψ '' {u : R3 | c_c ≤ |u 0| ∧ |u 0| ≤ c₁ ∧ u 1 = 0 ∧ |u 2| ≤ 1})
    (hDeepCol : {z : R3 | z ∈ annSurfCarrier K ∧ c_mid ≤ |h_tilde_inv z 0|} =
      h_tilde '' {x : R3 | c_mid ≤ |x 0| ∧ |x 0| ≤ c₁ ∧ max (|x 1|) (|x 2|) = R_m}) :
    ∃ (t_cut : ℝ) (K' : List AnnTri3) (A_full : List (ℝ × ℝ)) (F_disc : Set R3)
      (new_caps : List (Fin 4 × Fin (128 * m - 1) × Set R3 × List R3)),
      let Δ_set := (fun q : ℝ × ℝ => Ψ (BraidClosure.mkR3 q.1 q.2 t_cut)) ''
        (Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1)
      t_cut ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) ∧
      K' ≠ [] ∧
      IsOrientedTriSurf2 K' ∧
      IsPreconnected (annSurfCarrier K') ∧
      annNegTwoChi K' = 0 ∧
      annBdryCarrier K' = annBdryCarrier K ∧
      annSurfCarrier K' ⊆
        h_tilde '' {u : R3 | |u 0| ≤ c₁ ∧
          R_m - 9 / 1024 < max (|u 1|) (|u 2|) ∧ max (|u 1|) (|u 2|) < R_m + 9 / 1024} ∧
      {z : R3 | z ∈ annSurfCarrier K' ∧ c_mid ≤ |h_tilde_inv z 0|} =
        h_tilde '' {x : R3 | c_mid ≤ |x 0| ∧ |x 0| ≤ c₁ ∧ max (|x 1|) (|x 2|) = R_m} ∧
      IsClosed F_disc ∧
      Disjoint (annSurfCarrier K') F_disc ∧
      (annSurfCarrier K \ (Ψ '' pbPrismCoreBox c_c)) ⊆ annSurfCarrier K' ∪ F_disc ∧
      pbSimplePolyArc2D A_full ∧
      (∀ h0 : 0 < A_full.length, A_full[0]'h0 = (-c₁, 0)) ∧
      (∀ hL : A_full.length - 1 < A_full.length, A_full[A_full.length - 1]'hL = (c₁, 0)) ∧
      (∀ q ∈ polyChainSet2D A_full, |q.1| ≤ c₁ ∧ |q.2| < 1 ∧ (c_c ≤ |q.1| → q.2 = 0)) ∧
      ({q ∈ polyChainSet2D A_full | c_c ≤ |q.1|} =
        {q : ℝ × ℝ | c_c ≤ |q.1| ∧ |q.1| ≤ c₁ ∧ q.2 = 0}) ∧
      annSurfCarrier K' ∩ Δ_set =
        (fun q : ℝ × ℝ => Ψ (BraidClosure.mkR3 q.1 q.2 t_cut)) '' polyChainSet2D A_full ∧
      (∀ c ∈ new_caps,
        c.1 = idx.1 ∧ c.2.1 = idx.2 ∧
        c.2.2.1 ⊆ Ψ '' pbPrismCoreBox c_c ∧
        pbIsValidCapOn m (annSurfCarrier K') (annSurfCarrier K) Δ_set c) ∧
      (∀ a b : Fin new_caps.length, a ≠ b →
        Disjoint (new_caps[a.val]'a.isLt).2.2.1 (new_caps[b.val]'b.isLt).2.2.1) ∧
      (annSurfCarrier K' \ ⋃ c ∈ new_caps, (c.2.2.1 \ polyChain3D c.2.2.2)) ⊆
        annSurfCarrier K :=
by
  classical
  have hcc_lt_c1 : c_c < c₁ := by linarith
  have hc₁_pos : 0 < c₁ := by linarith
  have hInj_ht : Function.Injective h_tilde := Function.LeftInverse.injective hLeft_ht
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hMkR3_0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := by
    intro a b c; simp [BraidClosure.mkR3]
  have hMkR3_1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := by
    intro a b c; simp [BraidClosure.mkR3]
  have hMkR3_2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := by
    intro a b c; simp [BraidClosure.mkR3]

  have ⟨_, hcflat_lt_cd_ch, hPL_Ψ, hOpen_U78, hDom_in_box,
      _, hLe_cflat_Ψ, hCol_Ψ, _, _⟩ := hChart
  obtain ⟨hPA_Ψ, hPA_Ψinv, _, _, hLeft_Ψ, hRight_Ψ⟩ := hPL_Ψ
  have hCont_Ψ : ContinuousOn Ψ (pbPrismExtDom c₁ δ_x) := hPA_Ψ.1
  have hCont_Ψinv : ContinuousOn Ψ_inv (Ψ '' pbPrismExtDom c₁ δ_x) := hPA_Ψinv.1
  have hInj_Ψ : Set.InjOn Ψ (pbPrismExtDom c₁ δ_x) := by
    intro u₁ hu₁ u₂ hu₂ hEq
    calc u₁ = Ψ_inv (Ψ u₁) := (hLeft_Ψ u₁ hu₁).symm
      _ = Ψ_inv (Ψ u₂) := by rw [hEq]
      _ = u₂ := hLeft_Ψ u₂ hu₂

  obtain ⟨hCapBuild, hClosedChi⟩ := _hCapChi

  
  let P_ext : Set R3 := pbPrismExtDom c₁ δ_x
  let Tube_glob : Set R3 :=
    h_tilde '' {u : R3 | |u 0| ≤ c₁ ∧
      R_m - 9 / 1024 < max (|u 1|) (|u 2|) ∧ max (|u 1|) (|u 2|) < R_m + 9 / 1024}

  have hSub_core_dom : pbPrismCoreBox c_c ⊆ pbPrismDom c₁ := by
    rintro u ⟨hu0, hu1, hu2⟩
    exact ⟨le_trans hu0 (le_of_lt hcc_lt_c1), hu1, by linarith⟩

  have hSub_dom_ext : pbPrismDom c₁ ⊆ P_ext := by
    rintro u ⟨hu0, hu1, hu2⟩
    exact ⟨by linarith, hu1, hu2⟩

  have hSub_core_ext : pbPrismCoreBox c_c ⊆ P_ext :=
    Set.Subset.trans hSub_core_dom hSub_dom_ext

  
  have hDom_sub_glob : Ψ '' pbPrismDom c₁ ⊆ Tube_glob := by
    refine Set.Subset.trans hDom_in_box (Set.image_mono ?_)
    rintro v ⟨hv0, hv1, hv2⟩
    refine ⟨hv0, ?_⟩
    rcases abs_lt.mp hv1 with ⟨hv1_lo, hv1_hi⟩
    rcases abs_lt.mp hv2 with ⟨hv2_lo, hv2_hi⟩
    have hSideCases : idx.1.val = 0 ∨ idx.1.val = 1 ∨ idx.1.val = 2 ∨ idx.1.val = 3 := by
      have := idx.1.isLt; omega
    rcases hSideCases with hs | hs | hs | hs
    · simp only [neckCenter, hs] at hv1_lo hv1_hi hv2_lo hv2_hi
      have hv1_abs : |v 1| = v 1 := abs_of_pos (by linarith)
      have hv2_le : |v 2| ≤ v 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hmax : max (|v 1|) (|v 2|) = v 1 := by
        rw [hv1_abs]; exact max_eq_left hv2_le
      rw [hmax]; exact ⟨by linarith, by linarith⟩
    · simp only [neckCenter, hs] at hv1_lo hv1_hi hv2_lo hv2_hi
      have hv2_abs : |v 2| = v 2 := abs_of_pos (by linarith)
      have hv1_le : |v 1| ≤ v 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hmax : max (|v 1|) (|v 2|) = v 2 := by
        rw [hv2_abs]; exact max_eq_right hv1_le
      rw [hmax]; exact ⟨by linarith, by linarith⟩
    · simp only [neckCenter, hs] at hv1_lo hv1_hi hv2_lo hv2_hi
      have hv1_abs : |v 1| = -v 1 := abs_of_neg (by linarith)
      have hv2_le : |v 2| ≤ -v 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hmax : max (|v 1|) (|v 2|) = -v 1 := by
        rw [hv1_abs]; exact max_eq_left hv2_le
      rw [hmax]; exact ⟨by linarith, by linarith⟩
    · simp only [neckCenter, hs] at hv1_lo hv1_hi hv2_lo hv2_hi
      have hv2_abs : |v 2| = -v 2 := abs_of_neg (by linarith)
      have hv1_le : |v 1| ≤ -v 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hmax : max (|v 1|) (|v 2|) = -v 2 := by
        rw [hv2_abs]; exact max_eq_right hv1_le
      rw [hmax]; exact ⟨by linarith, by linarith⟩

  
  have hCompCarrier : ∀ S : List AnnTri3, IsCompact (annSurfCarrier S) := by
    intro S
    induction S with
    | nil =>
      have hEq : annSurfCarrier [] = ∅ := by ext z; simp [annSurfCarrier]
      rw [hEq]; exact isCompact_empty
    | cons t ts ih =>
      have hEq : annSurfCarrier (t :: ts) = annTriSet t ∪ annSurfCarrier ts := by
        ext z; simp [annSurfCarrier, List.mem_cons, or_and_right, exists_or]
      have hFin : ({t.1, t.2.1, t.2.2} : Set R3).Finite :=
        ((Set.finite_singleton t.2.2).insert t.2.1).insert t.1
      have hComp_t : IsCompact (annTriSet t) := by
        unfold annTriSet; exact Set.Finite.isCompact_convexHull (𝕜 := ℝ) hFin
      rw [hEq]; exact hComp_t.union ih

  have hClosedCarrier : ∀ S : List AnnTri3, IsClosed (annSurfCarrier S) :=
    fun S => (hCompCarrier S).isClosed

  have hBdrySubCarrier : ∀ S : List AnnTri3, annBdryCarrier S ⊆ annSurfCarrier S := by
    rintro S y ⟨e, he_bdry, hy_seg⟩
    have he_dir : e ∈ annDirEdges S := List.mem_of_mem_filter he_bdry
    rcases List.mem_flatMap.mp he_dir with ⟨t, ht_S, he_t⟩
    refine ⟨t, ht_S, (convex_convexHull ℝ _).segment_subset ?_ ?_ hy_seg⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he_t
      rcases he_t with rfl | rfl | rfl <;> exact subset_convexHull ℝ _ (by simp)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he_t
      rcases he_t with rfl | rfl | rfl <;> exact subset_convexHull ℝ _ (by simp)

  have hClosedDichot : ∀ {S A B : Set R3},
      IsPreconnected S → IsClosed A → IsClosed B → Disjoint A B →
      S ⊆ A ∪ B → (S ∩ A).Nonempty → S ⊆ A := by
    intro S A B hPre hCA hCB hDisj hSub hNeA x hx
    by_contra hxA
    have hxB : x ∈ B := (hSub hx).resolve_left hxA
    obtain ⟨y, _, hyAB⟩ := isPreconnected_closed_iff.mp hPre A B hCA hCB hSub hNeA ⟨x, hx, hxB⟩
    exact Set.disjoint_left.mp hDisj hyAB.1 hyAB.2

  have hBoxConv : ∀ (a₀ b₀ a₁ b₁ a₂ b₂ : ℝ),
      Convex ℝ {x : R3 | a₀ ≤ x 0 ∧ x 0 ≤ b₀ ∧ a₁ ≤ x 1 ∧ x 1 ≤ b₁ ∧ a₂ ≤ x 2 ∧ x 2 ≤ b₂} := by
    have hLo : ∀ {α β a c d : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → a ≤ c → a ≤ d →
        a ≤ α * c + β * d := by
      intro α β a c d hα hβ hαβ hc hd
      calc a = (α + β) * a := by rw [hαβ, one_mul]
        _ = α * a + β * a := by ring
        _ ≤ α * c + β * d :=
          add_le_add (mul_le_mul_of_nonneg_left hc hα) (mul_le_mul_of_nonneg_left hd hβ)
    have hHi : ∀ {α β b c d : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → c ≤ b → d ≤ b →
        α * c + β * d ≤ b := by
      intro α β b c d hα hβ hαβ hc hd
      calc α * c + β * d
          ≤ α * b + β * b :=
            add_le_add (mul_le_mul_of_nonneg_left hc hα) (mul_le_mul_of_nonneg_left hd hβ)
        _ = (α + β) * b := by ring
        _ = b := by rw [hαβ, one_mul]
    intro a₀ b₀ a₁ b₁ a₂ b₂ x hx y hy α β hα hβ hαβ
    rcases hx with ⟨hx0a, hx0b, hx1a, hx1b, hx2a, hx2b⟩
    rcases hy with ⟨hy0a, hy0b, hy1a, hy1b, hy2a, hy2b⟩
    exact ⟨hLo hα hβ hαβ hx0a hy0a, hHi hα hβ hαβ hx0b hy0b,
      hLo hα hβ hαβ hx1a hy1a, hHi hα hβ hαβ hx1b hy1b,
      hLo hα hβ hαβ hx2a hy2a, hHi hα hβ hαβ hx2b hy2b⟩

  have hCompactCube : ∀ B : ℝ, IsCompact (closedCube3 B) := by
    intro B
    have hClosedCube : IsClosed (closedCube3 B) := by
      have hEq : closedCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| ≤ B} := by
        ext x; simp [closedCube3]
      rw [hEq]
      exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
    let M_c : ℝ := max B 0
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * M_c)) hClosedCube ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hM0 : 0 ≤ M_c := le_max_right B 0
    have hBM : B ≤ M_c := le_max_left B 0
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ M_c ^ 2 := by
      intro i
      have hi : |x i| ≤ M_c := le_trans (hx i) hBM
      have h0 : 0 ≤ |x i| := abs_nonneg _
      nlinarith
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hnorm_nonneg : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith

  
  let B_side : ℝ → Set R3 := fun σ =>
    h_tilde '' {x : R3 | x 0 = σ ∧ max (|x 1|) (|x 2|) = R_m}
  let B_bot : Set R3 := B_side (-c₁)
  let B_top : Set R3 := B_side c₁

  have hB_props : ∀ σ : ℝ, IsClosed (B_side σ) ∧ (B_side σ).Nonempty ∧ IsPreconnected (B_side σ) := by
    intro σ
    let S_σ : Set R3 := {x : R3 | x 0 = σ ∧ max (|x 1|) (|x 2|) = R_m}
    have hClosed_S : IsClosed S_σ :=
      (isClosed_eq (hCont_coord 0) continuous_const).inter
        (isClosed_eq ((hCont_coord 1).abs.max (hCont_coord 2).abs) continuous_const)
    have hComp_S : IsCompact S_σ := by
      refine IsCompact.of_isClosed_subset (hCompactCube (max (|σ|) R_m)) hClosed_S ?_
      intro x ⟨hx0, hmax⟩ i
      fin_cases i
      · change |x 0| ≤ max (|σ|) R_m; rw [hx0]; exact le_max_left _ _
      · change |x 1| ≤ max (|σ|) R_m
        exact le_trans (le_trans (le_max_left _ _) (le_of_eq hmax)) (le_max_right _ _)
      · change |x 2| ≤ max (|σ|) R_m
        exact le_trans (le_trans (le_max_right _ _) (le_of_eq hmax)) (le_max_right _ _)
    have hClosed_B : IsClosed (B_side σ) := (hComp_S.image hCont_ht).isClosed
    have hNe_B : (B_side σ).Nonempty := by
      refine ⟨h_tilde (BraidClosure.mkR3 σ R_m 0), BraidClosure.mkR3 σ R_m 0, ?_, rfl⟩
      refine ⟨hMkR3_0 σ R_m 0, ?_⟩
      rw [hMkR3_1, hMkR3_2, abs_of_pos (by linarith : 0 < R_m), abs_zero]
      exact max_eq_left (by linarith)
    let E_E : Set R3 := {x | σ ≤ x 0 ∧ x 0 ≤ σ ∧ R_m ≤ x 1 ∧ x 1 ≤ R_m ∧ -R_m ≤ x 2 ∧ x 2 ≤ R_m}
    let E_N : Set R3 := {x | σ ≤ x 0 ∧ x 0 ≤ σ ∧ -R_m ≤ x 1 ∧ x 1 ≤ R_m ∧ R_m ≤ x 2 ∧ x 2 ≤ R_m}
    let E_W : Set R3 := {x | σ ≤ x 0 ∧ x 0 ≤ σ ∧ -R_m ≤ x 1 ∧ x 1 ≤ -R_m ∧ -R_m ≤ x 2 ∧ x 2 ≤ R_m}
    let E_S : Set R3 := {x | σ ≤ x 0 ∧ x 0 ≤ σ ∧ -R_m ≤ x 1 ∧ x 1 ≤ R_m ∧ -R_m ≤ x 2 ∧ x 2 ≤ -R_m}
    have hPE : IsPreconnected E_E := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hPN : IsPreconnected E_N := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hPW : IsPreconnected E_W := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hPS : IsPreconnected E_S := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hEN : IsPreconnected (E_E ∪ E_N) := by
      refine hPE.union (BraidClosure.mkR3 σ R_m R_m) ?_ ?_ hPN
      · simp [E_E, BraidClosure.mkR3]; linarith
      · simp [E_N, BraidClosure.mkR3]; linarith
    have hENW : IsPreconnected ((E_E ∪ E_N) ∪ E_W) := by
      refine hEN.union (BraidClosure.mkR3 σ (-R_m) R_m) ?_ ?_ hPW
      · right; simp [E_N, BraidClosure.mkR3]; linarith
      · simp [E_W, BraidClosure.mkR3]; linarith
    have hENWS : IsPreconnected (((E_E ∪ E_N) ∪ E_W) ∪ E_S) := by
      refine hENW.union (BraidClosure.mkR3 σ (-R_m) (-R_m)) ?_ ?_ hPS
      · right; simp [E_W, BraidClosure.mkR3]; linarith
      · simp [E_S, BraidClosure.mkR3]; linarith
    have hEq_S : S_σ = (((E_E ∪ E_N) ∪ E_W) ∪ E_S) := by
      ext x
      simp only [S_σ, E_E, E_N, E_W, E_S, Set.mem_setOf_eq, Set.mem_union]
      constructor
      · rintro ⟨hx0, hmax⟩
        have hx1_le : |x 1| ≤ R_m := le_trans (le_max_left _ _) (le_of_eq hmax)
        have hx2_le : |x 2| ≤ R_m := le_trans (le_max_right _ _) (le_of_eq hmax)
        rcases abs_le.mp hx1_le with ⟨hx1a, hx1b⟩
        rcases abs_le.mp hx2_le with ⟨hx2a, hx2b⟩
        rcases max_choice (|x 1|) (|x 2|) with hm1 | hm2
        · rw [hm1] at hmax
          rcases abs_eq (by linarith : 0 ≤ R_m) |>.mp hmax with h1p | h1n
          · left; left; left; exact ⟨by linarith, by linarith, by linarith, by linarith, hx2a, hx2b⟩
          · left; right; exact ⟨by linarith, by linarith, by linarith, by linarith, hx2a, hx2b⟩
        · rw [hm2] at hmax
          rcases abs_eq (by linarith : 0 ≤ R_m) |>.mp hmax with h2p | h2n
          · left; left; right; exact ⟨by linarith, by linarith, hx1a, hx1b, by linarith, by linarith⟩
          · right; exact ⟨by linarith, by linarith, hx1a, hx1b, by linarith, by linarith⟩
      · rintro (((⟨h0a, h0b, h1a, h1b, h2a, h2b⟩ | ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩) |
            ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩) | ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩)
        · refine ⟨by linarith, ?_⟩
          have heq1 : |x 1| = R_m := by rw [show x 1 = R_m by linarith, abs_of_pos (by linarith)]
          rw [heq1]; exact max_eq_left (abs_le.mpr ⟨h2a, h2b⟩)
        · refine ⟨by linarith, ?_⟩
          have heq2 : |x 2| = R_m := by rw [show x 2 = R_m by linarith, abs_of_pos (by linarith)]
          rw [heq2]; exact max_eq_right (abs_le.mpr ⟨h1a, h1b⟩)
        · refine ⟨by linarith, ?_⟩
          have heq1 : |x 1| = R_m := by
            rw [show x 1 = -R_m by linarith, abs_neg, abs_of_pos (by linarith)]
          rw [heq1]; exact max_eq_left (abs_le.mpr ⟨h2a, h2b⟩)
        · refine ⟨by linarith, ?_⟩
          have heq2 : |x 2| = R_m := by
            rw [show x 2 = -R_m by linarith, abs_neg, abs_of_pos (by linarith)]
          rw [heq2]; exact max_eq_right (abs_le.mpr ⟨h1a, h1b⟩)
    have hPre_S : IsPreconnected S_σ := by rwa [hEq_S]
    exact ⟨hClosed_B, hNe_B, hPre_S.image _ hCont_ht.continuousOn⟩

  have hClosed_Bbot : IsClosed B_bot := (hB_props (-c₁)).1
  have hNe_Bbot : B_bot.Nonempty := (hB_props (-c₁)).2.1
  have hPre_Bbot : IsPreconnected B_bot := (hB_props (-c₁)).2.2
  have hClosed_Btop : IsClosed B_top := (hB_props c₁).1
  have hNe_Btop : B_top.Nonempty := (hB_props c₁).2.1
  have hPre_Btop : IsPreconnected B_top := (hB_props c₁).2.2

  have hDisj_B : Disjoint B_bot B_top := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, ⟨hx0, _⟩, rfl⟩ ⟨y, ⟨hy0, _⟩, hEq⟩
    have hxy : x = y := hInj_ht hEq.symm
    subst hxy
    linarith

  have hBdry_union : annBdryCarrier K = B_bot ∪ B_top := by
    rw [hBdry]
    ext z
    simp only [B_bot, B_top, B_side, Set.mem_image, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro ⟨x, ⟨hx0, hmax⟩, rfl⟩
      rcases abs_eq (le_of_lt hc₁_pos) |>.mp hx0 with hpos | hneg
      · exact Or.inr ⟨x, ⟨hpos, hmax⟩, rfl⟩
      · exact Or.inl ⟨x, ⟨hneg, hmax⟩, rfl⟩
    · rintro (⟨x, ⟨hx0, hmax⟩, rfl⟩ | ⟨x, ⟨hx0, hmax⟩, rfl⟩)
      · exact ⟨x, ⟨by rw [hx0, abs_neg, abs_of_pos hc₁_pos], hmax⟩, rfl⟩
      · exact ⟨x, ⟨by rw [hx0, abs_of_pos hc₁_pos], hmax⟩, rfl⟩

  
  let U_core_dom : Set R3 := {u : R3 | |u 0| < c_c ∧ |u 1| < 1 ∧ |u 2| < 3 / 4}
  let U_core : Set R3 := Ψ '' U_core_dom

  have hSub_Ucore_dom_ext : U_core_dom ⊆ P_ext := by
    rintro u ⟨hu0, hu1, hu2⟩
    exact ⟨by linarith, le_of_lt hu1, by linarith⟩

  have hConv_Ucore_dom : Convex ℝ U_core_dom := by
    intro x ⟨hx0, hx1, hx2⟩ y ⟨hy0, hy1, hy2⟩ α β hα hβ hαβ
    have hBound : ∀ (i : Fin 3) (M_b : ℝ), 0 < M_b → |x i| < M_b → |y i| < M_b →
        |(α • x + β • y) i| < M_b := by
      intro i M_b _ hxi hyi
      have hval : (α • x + β • y) i = α * x i + β * y i := by simp
      rw [hval]
      rcases abs_lt.mp hxi with ⟨hxa, hxb⟩
      rcases abs_lt.mp hyi with ⟨hya, hyb⟩
      rcases eq_or_lt_of_le hα with rfl | hα_pos
      · have hβ1 : β = 1 := by linarith
        subst hβ1; simp; exact abs_lt.mpr ⟨hya, hyb⟩
      · refine abs_lt.mpr ⟨?_, ?_⟩
        · calc -M_b = (α + β) * (-M_b) := by rw [hαβ, one_mul]
            _ = α * (-M_b) + β * (-M_b) := by ring
            _ < α * x i + β * y i :=
              add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxa hα_pos)
                (mul_le_mul_of_nonneg_left (le_of_lt hya) hβ)
        · calc α * x i + β * y i
            < α * M_b + β * M_b :=
              add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxb hα_pos)
                (mul_le_mul_of_nonneg_left (le_of_lt hyb) hβ)
            _ = (α + β) * M_b := by ring
            _ = M_b := by rw [hαβ, one_mul]
    exact ⟨hBound 0 c_c hcc_pos hx0 hy0,
      hBound 1 1 (by norm_num) hx1 hy1,
      hBound 2 (3 / 4) (by norm_num) hx2 hy2⟩

  have hOpen_Ucore : IsOpen U_core := by
    let U_78_dom : Set R3 := {u : R3 | |u 0| < c₁ + (1 / 2 : ℝ) * δ_x ∧ |u 1| < 1 ∧ |u 2| < 7 / 8}
    let U_78 : Set R3 := Ψ '' U_78_dom
    have hSub_78_ext : U_78_dom ⊆ P_ext := by
      rintro u ⟨hu0, hu1, hu2⟩
      exact ⟨le_of_lt hu0, le_of_lt hu1, by linarith⟩
    have hOpen_dom : IsOpen U_core_dom :=
      (isOpen_lt (hCont_coord 0).abs continuous_const).inter
        ((isOpen_lt (hCont_coord 1).abs continuous_const).inter
          (isOpen_lt (hCont_coord 2).abs continuous_const))
    have hEq_Ucore : U_core = U_78 ∩ Ψ_inv ⁻¹' U_core_dom := by
      ext y
      simp only [U_core, U_78, Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨u, hu_c, rfl⟩
        have hu_78 : u ∈ U_78_dom := ⟨by linarith [hu_c.1], hu_c.2.1, by linarith [hu_c.2.2]⟩
        refine ⟨⟨u, hu_78, rfl⟩, ?_⟩
        rwa [hLeft_Ψ u (hSub_78_ext hu_78)]
      · rintro ⟨⟨u, hu_78, rfl⟩, hinv⟩
        rw [hLeft_Ψ u (hSub_78_ext hu_78)] at hinv
        exact ⟨u, hinv, rfl⟩
    rw [hEq_Ucore]
    exact (hCont_Ψinv.mono (Set.image_mono hSub_78_ext)).isOpen_inter_preimage hOpen_U78 hOpen_dom

  have hSub_Ucore_box : U_core ⊆ Ψ '' pbPrismCoreBox c_c := by
    refine Set.image_mono ?_
    rintro u ⟨hu0, hu1, hu2⟩
    exact ⟨le_of_lt hu0, le_of_lt hu1, le_of_lt hu2⟩

  
  obtain ⟨K₀, planes_dom, t_cut, ε₀,
      hK₀_ne, hK₀_ori, hK₀_car, hK₀_bdry, hK₀_chi,
      ht_cut, hε₀, hNoVert₀, hLocal₀, hCapAff⟩ :=
    spb_prism_fine_refinement_and_generic_slice _hCut h_tilde h_tilde_inv Ψ Ψ_inv
      c₁ δ_x R_m c_c c_d c_flat idx.1 s_k ε K
      hLeft_ht hcc_pos hcc_lt_c1 hδ_pos hChart
      hKne hOri hSub_glob hSub_loc

  obtain ⟨arc_edges, tris_arc, loops,
      hArc_len2, hTris_arc_len, hTris_arc_mem, hArc_simple, hArc_slab,
      hLoops_base, hLoops_tri_disj, hSlab_all⟩ :=
    spb_slab_slice_arc_and_sign_plus_loops h_tilde h_tilde_inv Ψ Ψ_inv
      c₁ δ_x R_m c_c c_d c_flat idx.1 s_k ε t_cut ε₀ K₀
      hLeft_ht hcc_pos hcc_lt_c1 hcd_lt hδ_pos hChart
      hK₀_ori (hK₀_bdry.trans hBdry)
      (by rw [hK₀_car]; exact hPrismCol)
      ht_cut hε₀ hNoVert₀
      (fun τ hτ hne => ⟨(hLocal₀ τ hτ hne).1, (hLocal₀ τ hτ hne).2.1, (hLocal₀ τ hτ hne).2.2.1⟩)

  let A_at : ℝ → List (ℝ × ℝ) := fun s => arc_edges.map (fun e => spbEdgePt2D Ψ_inv e s)
  let A_full : List (ℝ × ℝ) := A_at t_cut
  let lift_s : ℝ → ℝ × ℝ → R3 := fun s q => BraidClosure.mkR3 q.1 q.2 s
  let φ_s : ℝ → ℝ × ℝ → R3 := fun s q => Ψ (lift_s s q)
  let Δ_at : ℝ → Set R3 := fun s => φ_s s '' (Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1)
  let Δ_set : Set R3 := Δ_at t_cut
  let Γ_arc : Set R3 := φ_s t_cut '' polyChainSet2D A_full

  have hCont_lift : ∀ s : ℝ, Continuous (lift_s s) := by
    intro s
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun j => ?_)
    fin_cases j <;> dsimp [lift_s, BraidClosure.mkR3]
    · exact continuous_fst
    · exact continuous_snd
    · exact continuous_const

  have ht_in_slab : t_cut ∈ Set.Icc (t_cut - ε₀) (t_cut + ε₀) :=
    ⟨by linarith [hε₀.1], by linarith [hε₀.1]⟩

  obtain ⟨hAfull_0, hAfull_L, hAfull_pre, hAfull_c1, hAfull_in, hAfull_col, hAfull_inter⟩ :=
    hArc_slab t_cut ht_in_slab
  have hΓ_eq_inter : Γ_arc = annSurfCarrier tris_arc ∩ Δ_set := hAfull_inter.symm

  have hCont_φ_tcut : ContinuousOn (φ_s t_cut) (Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1) := by
    refine hCont_Ψ.comp (hCont_lift t_cut).continuousOn ?_
    rintro ⟨q₁, q₂⟩ ⟨hq₁, hq₂⟩
    apply hSub_dom_ext
    refine ⟨?_, ?_, ?_⟩
    · rw [hMkR3_0]; exact abs_le.mpr hq₁
    · rw [hMkR3_1]; exact abs_le.mpr hq₂
    · rw [hMkR3_2]; exact abs_le.mpr ⟨by linarith [ht_cut.1], by linarith [ht_cut.2]⟩

  have hChain_sub_rect : polyChainSet2D A_full ⊆ Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1 := by
    intro q hq
    obtain ⟨hq1, hq2, _⟩ := hAfull_in q hq
    exact ⟨abs_le.mp hq1, abs_le.mp (le_of_lt hq2)⟩

  have hPre_Γ : IsPreconnected Γ_arc :=
    hAfull_pre.image (φ_s t_cut) (hCont_φ_tcut.mono hChain_sub_rect)

  have hΓ_sub_arc : Γ_arc ⊆ annSurfCarrier tris_arc := by
    intro z hz
    have hz_inter : z ∈ annSurfCarrier tris_arc ∩ Δ_set := by
      rw [hAfull_inter]; exact hz
    exact hz_inter.1

  have hEnd_in_Bside : ∀ σ : ℝ, |σ| = c₁ → φ_s t_cut (σ, 0) ∈ B_side σ := by
    intro σ hσ
    let u : R3 := lift_s t_cut (σ, 0)
    have hu_dom : u ∈ pbPrismDom c₁ := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hMkR3_0, hσ]
      · rw [hMkR3_1]; norm_num
      · rw [hMkR3_2]; exact abs_le.mpr ⟨by linarith [ht_cut.1], by linarith [ht_cut.2]⟩
    have hu_cc : c_c ≤ |u 0| := by rw [hMkR3_0, hσ]; exact le_of_lt hcc_lt_c1
    obtain ⟨hu0_eq, hmax_iff⟩ := hCol_Ψ u hu_dom hu_cc
    rcases hDom_in_box ⟨u, hu_dom, rfl⟩ with ⟨v, _, hv_eq⟩
    have hv_inv : h_tilde_inv (Ψ u) = v := by rw [← hv_eq, hLeft_ht]
    have hv0 : v 0 = σ := by rw [← hv_inv, hu0_eq, hMkR3_0]
    have hv_max : max (|v 1|) (|v 2|) = R_m := by
      rw [← hv_inv]; exact hmax_iff.mpr (hMkR3_1 σ 0 t_cut)
    exact ⟨v, ⟨hv0, hv_max⟩, hv_eq⟩

  have hΓ_meets_Bbot : (Γ_arc ∩ B_bot).Nonempty := by
    have hLenA : 2 ≤ A_full.length := by dsimp [A_full, A_at]; simpa using hArc_len2
    have h0A : 0 < A_full.length := by omega
    have h0_sub : 0 < A_full.length - 1 := by omega
    have hMem_bot : (-c₁, (0 : ℝ)) ∈ polyChainSet2D A_full := by
      rw [← hAfull_0 h0A]
      unfold polyChainSet2D
      rw [Set.mem_iUnion]
      exact ⟨⟨0, h0_sub⟩, left_mem_segment ℝ _ _⟩
    exact ⟨φ_s t_cut (-c₁, 0), ⟨(-c₁, 0), hMem_bot, rfl⟩,
      hEnd_in_Bside (-c₁) (by rw [abs_neg, abs_of_pos hc₁_pos])⟩

  have hΓ_meets_Btop : (Γ_arc ∩ B_top).Nonempty :=
    ⟨φ_s t_cut (c₁, 0), ⟨(c₁, 0), hAfull_c1, rfl⟩,
      hEnd_in_Bside c₁ (abs_of_pos hc₁_pos)⟩

  
  have hBdryEdges_map : ∀ (S : List AnnTri3) (f : R3 → R3),
      Set.InjOn f (annSurfCarrier S) →
      annBdryEdges (S.map (fun t => (f t.1, f t.2.1, f t.2.2))) =
        (annBdryEdges S).map (fun e => (f e.1, f e.2)) := by
    intro S f hInj_f
    let mTri : AnnTri3 → AnnTri3 := fun t => (f t.1, f t.2.1, f t.2.2)
    let mEdg : R3 × R3 → R3 × R3 := fun e => (f e.1, f e.2)
    have hDir_map : ∀ L : List AnnTri3, annDirEdges (L.map mTri) = (annDirEdges L).map mEdg := by
      intro L
      induction L with
      | nil => rfl
      | cons t ts ih =>
        unfold annDirEdges at ih ⊢
        rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, List.map_append, ih]
        rfl
    have hEnd_mem : ∀ e ∈ annDirEdges S, e.1 ∈ annSurfCarrier S ∧ e.2 ∈ annSurfCarrier S := by
      intro e he
      rcases List.mem_flatMap.mp he with ⟨t, ht, het⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at het
      rcases het with rfl | rfl | rfl <;>
        exact ⟨⟨t, ht, subset_convexHull ℝ _ (by simp)⟩, ⟨t, ht, subset_convexHull ℝ _ (by simp)⟩⟩
    unfold annBdryEdges
    rw [hDir_map S, List.filter_map]
    congr 1
    refine List.filter_congr ?_
    intro e he
    have ⟨he1, he2⟩ := hEnd_mem e he
    have hIff : ((f e.2, f e.1) ∈ (annDirEdges S).map mEdg) ↔ (e.2, e.1) ∈ annDirEdges S := by
      constructor
      · intro hIn
        rcases List.mem_map.mp hIn with ⟨e', he', hEq⟩
        have ⟨he'1, he'2⟩ := hEnd_mem e' he'
        have h1 : f e'.1 = f e.2 := congrArg Prod.fst hEq
        have h2 : f e'.2 = f e.1 := congrArg Prod.snd hEq
        have eq1 : e'.1 = e.2 := hInj_f he'1 he2 h1
        have eq2 : e'.2 = e.1 := hInj_f he'2 he1 h2
        rwa [← eq1, ← eq2, Prod.mk.eta]
      · intro hIn
        exact List.mem_map.mpr ⟨(e.2, e.1), hIn, rfl⟩
    simp only [Function.comp_apply, mEdg, decide_eq_decide]
    exact not_congr hIff

  have hCycleDirEdges_map : ∀ (C : List R3) (f : R3 → R3),
      (cycleDirEdges C).map (fun e => (f e.1, f e.2)) = cycleDirEdges (C.map f) := by
    intro C f
    apply List.ext_getElem
    · simp [cycleDirEdges]
    · intro i hi1 hi2
      simp [cycleDirEdges]

  
  let edgeAffPair : R3 × R3 → (ℝ × ℝ) × (ℝ × ℝ) := fun e =>
    let u₁ := Ψ_inv e.1
    let u₂ := Ψ_inv e.2
    let d := u₂ 2 - u₁ 2
    (spbEdgePt2D Ψ_inv e t_cut, ((u₂ 0 - u₁ 0) / d, (u₂ 1 - u₁ 1) / d))

  have hEvalAff_eq : ∀ (eds : List (R3 × R3)) (δ : ℝ),
      spbEvalAffLoop2D (eds.map edgeAffPair) δ =
        eds.map (fun e => spbEdgePt2D Ψ_inv e (t_cut + δ)) := by
    intro eds δ
    unfold spbEvalAffLoop2D
    rw [List.map_map]
    refine List.map_congr_left fun e _ => ?_
    ext <;>
    · simp only [Function.comp_apply, edgeAffPair, spbEdgePt2D, spbEdgeLam,
        Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        PiLp.add_apply, PiLp.smul_apply, div_eq_mul_inv]
      ring

  
  let CapTy := Fin 4 × Fin (128 * m - 1) × Set R3 × List R3

  have hStrongClean :
      ∀ (n : ℕ) (K_cur : List AnnTri3) (rem_idxs : List (Fin loops.length))
        (caps_cur : List (ℝ × CapTy)) (D_disc : Set R3) (ε_prev : ℝ),
        rem_idxs.length = n →
        K_cur ≠ [] →
        IsOrientedTriSurf2 K_cur →
        IsPreconnected (annSurfCarrier K_cur) →
        annNegTwoChi K_cur = 0 →
        annBdryCarrier K_cur = B_bot ∪ B_top →
        annSurfCarrier K_cur ⊆ annSurfCarrier K ∪ U_core →
        ε_prev ∈ Set.Ioc (0 : ℝ) ε₀ →
        rem_idxs.Nodup →
        (∀ τ ∈ tris_arc, τ ∈ K_cur) →
        (∀ i_l ∈ rem_idxs,
          spbIsSignPlusCycle K_cur Ψ_inv (t_cut - ε_prev) (t_cut + ε_prev)
            (loops[i_l.val]'i_l.isLt).1 (loops[i_l.val]'i_l.isLt).2) →
        (∀ τ ∈ K_cur,
          (∃ y ∈ annTriSet τ ∩ (Ψ '' P_ext), |(Ψ_inv y) 2 - t_cut| < ε_prev) →
          τ ∈ tris_arc ∨ ∃ i_l ∈ rem_idxs, τ ∈ (loops[i_l.val]'i_l.isLt).2) →
        IsClosed D_disc →
        Disjoint (annSurfCarrier K_cur \ U_core) (D_disc \ U_core) →
        (annSurfCarrier K \ U_core) ⊆ annSurfCarrier K_cur ∪ D_disc →
        (caps_cur.map Prod.fst).Nodup →
        (∀ hc ∈ caps_cur,
          ε_prev ≤ |hc.1 - t_cut| ∧
          hc.2.2.2.1 ⊆ U_core ∩ (Ψ '' {u : R3 | u ∈ P_ext ∧ u 2 = hc.1}) ∧
          hc.2.1 = idx.1 ∧ hc.2.2.1 = idx.2 ∧
          pbIsValidCapOn m (annSurfCarrier K_cur) (annSurfCarrier K) Δ_set hc.2) →
        (annSurfCarrier K_cur \ ⋃ hc ∈ caps_cur, (hc.2.2.2.1 \ polyChain3D hc.2.2.2.2)) ⊆
          annSurfCarrier K →
        ∃ (K' : List AnnTri3) (F_disc : Set R3) (new_caps : List CapTy),
          K' ≠ [] ∧
          IsOrientedTriSurf2 K' ∧
          IsPreconnected (annSurfCarrier K') ∧
          annNegTwoChi K' = 0 ∧
          annBdryCarrier K' = annBdryCarrier K ∧
          annSurfCarrier K' ⊆ Tube_glob ∧
          {z : R3 | z ∈ annSurfCarrier K' ∧ c_mid ≤ |h_tilde_inv z 0|} =
            h_tilde '' {x : R3 | c_mid ≤ |x 0| ∧ |x 0| ≤ c₁ ∧ max (|x 1|) (|x 2|) = R_m} ∧
          IsClosed F_disc ∧
          Disjoint (annSurfCarrier K') F_disc ∧
          (annSurfCarrier K \ (Ψ '' pbPrismCoreBox c_c)) ⊆ annSurfCarrier K' ∪ F_disc ∧
          annSurfCarrier K' ∩ Δ_set = Γ_arc ∧
          (∀ c ∈ new_caps,
            c.1 = idx.1 ∧ c.2.1 = idx.2 ∧
            c.2.2.1 ⊆ Ψ '' pbPrismCoreBox c_c ∧
            pbIsValidCapOn m (annSurfCarrier K') (annSurfCarrier K) Δ_set c) ∧
          (∀ a b : Fin new_caps.length, a ≠ b →
            Disjoint (new_caps[a.val]'a.isLt).2.2.1 (new_caps[b.val]'b.isLt).2.2.1) ∧
          (annSurfCarrier K' \ ⋃ c ∈ new_caps, (c.2.2.1 \ polyChain3D c.2.2.2)) ⊆
            annSurfCarrier K := by
    intro n
    refine Nat.strongRecOn n ?_
    intro n ih K_cur rem_idxs caps_cur D_disc ε_prev
      hLen_n hKc_ne hKc_ori hKc_conn hKc_chi hKc_bdry hKc_sub
      hε_prev hRem_nodup hArc_in_Kc hRem_cyc hSlab_pure
      hClosed_D hDisj_Kc_D hCov_K_D
      hCaps_nodup hCaps_props hCaps_out

    by_cases hRem_empty : rem_idxs = []
    · 
      subst hRem_empty
      let F_disc : Set R3 := D_disc \ U_core
      let new_caps : List CapTy := caps_cur.map Prod.snd
      have hClosed_F : IsClosed F_disc := hClosed_D.sdiff hOpen_Ucore
      have hDisj_Kc_F : Disjoint (annSurfCarrier K_cur) F_disc := by
        rw [Set.disjoint_left]
        rintro z hz_Kc ⟨hz_D, hz_notU⟩
        exact Set.disjoint_left.mp hDisj_Kc_D ⟨hz_Kc, hz_notU⟩ ⟨hz_D, hz_notU⟩
      have hCov_box : (annSurfCarrier K \ (Ψ '' pbPrismCoreBox c_c)) ⊆ annSurfCarrier K_cur ∪ F_disc := by
        rintro z ⟨hz_K, hz_notBox⟩
        have hz_notU : z ∉ U_core := fun hzU => hz_notBox (hSub_Ucore_box hzU)
        rcases hCov_K_D ⟨hz_K, hz_notU⟩ with hz_Kc | hz_D
        · exact Or.inl hz_Kc
        · exact Or.inr ⟨hz_D, hz_notU⟩
      have hSub_Kc_glob : annSurfCarrier K_cur ⊆ Tube_glob := by
        intro z hz
        rcases hKc_sub hz with hz_K | hz_U
        · exact hSub_glob hz_K
        · exact hDom_sub_glob (Set.image_mono hSub_core_dom (hSub_Ucore_box hz_U))
      have hDeep_Kc :
          {z : R3 | z ∈ annSurfCarrier K_cur ∧ c_mid ≤ |h_tilde_inv z 0|} =
            h_tilde '' {x : R3 | c_mid ≤ |x 0| ∧ |x 0| ≤ c₁ ∧ max (|x 1|) (|x 2|) = R_m} := by
        apply Set.Subset.antisymm
        · rintro z ⟨hz_Kc, hge_mid⟩
          have hz_not_box : z ∉ Ψ '' pbPrismCoreBox c_c := by
            rintro ⟨u, hu_box, rfl⟩
            have hle_fl := hLe_cflat_Ψ u (hSub_core_ext hu_box) hu_box.1
            linarith
          have hz_K : z ∈ annSurfCarrier K := by
            rcases hKc_sub hz_Kc with hz_K | hz_U
            · exact hz_K
            · exact False.elim (hz_not_box (hSub_Ucore_box hz_U))
          have hmem : z ∈ {w : R3 | w ∈ annSurfCarrier K ∧ c_mid ≤ |h_tilde_inv w 0|} :=
            ⟨hz_K, hge_mid⟩
          rwa [hDeepCol] at hmem
        · rintro _ ⟨x, ⟨hx_mid, hx_c1, hx_max⟩, rfl⟩
          refine ⟨?_, by rw [hLeft_ht]; exact hx_mid⟩
          have hSegIn : ∀ σ : ℝ, |σ| = c₁ →
              (∀ w ∈ segment ℝ x (BraidClosure.mkR3 σ (x 1) (x 2)), c_mid ≤ |w 0| ∧ |w 0| ≤ c₁) →
              h_tilde x ∈ annSurfCarrier K_cur := by
            intro σ hσ hSeg_bounds
            let x_end : R3 := BraidClosure.mkR3 σ (x 1) (x 2)
            let γ_seg : Set R3 := h_tilde '' segment ℝ x x_end
            have hPre_γ : IsPreconnected γ_seg :=
              (convex_segment x x_end).isPreconnected.image _ hCont_ht.continuousOn
            have hSub_γ_union : γ_seg ⊆ annSurfCarrier K_cur ∪ F_disc := by
              rintro _ ⟨w, hw_seg, rfl⟩
              have ⟨hw_mid, hw_c1⟩ := hSeg_bounds w hw_seg
              have hw_max : max (|w 1|) (|w 2|) = R_m := by
                rcases segment_eq_image ℝ x x_end ▸ hw_seg with ⟨α, ⟨hα0, hα1⟩, rfl⟩
                have hw1 : ((1 - α) • x + α • x_end) 1 = x 1 := by
                  simp [x_end, hMkR3_1]; ring
                have hw2 : ((1 - α) • x + α • x_end) 2 = x 2 := by
                  simp [x_end, hMkR3_2]; ring
                rw [hw1, hw2]; exact hx_max
              have hw_in_K : h_tilde w ∈ annSurfCarrier K := by
                have hm : h_tilde w ∈
                    {z : R3 | z ∈ annSurfCarrier K ∧ c_mid ≤ |h_tilde_inv z 0|} := by
                  rw [hDeepCol]
                  exact ⟨w, ⟨hw_mid, hw_c1, hw_max⟩, rfl⟩
                exact hm.1
              have hw_not_box : h_tilde w ∉ Ψ '' pbPrismCoreBox c_c := by
                rintro ⟨u, hu_box, hEq⟩
                have hle_fl := hLe_cflat_Ψ u (hSub_core_ext hu_box) hu_box.1
                rw [hEq, hLeft_ht] at hle_fl
                linarith
              exact hCov_box ⟨hw_in_K, hw_not_box⟩
            have hEnd_in_Kc : h_tilde x_end ∈ γ_seg ∩ annSurfCarrier K_cur := by
              refine ⟨⟨x_end, right_mem_segment ℝ x x_end, rfl⟩, hBdrySubCarrier K_cur ?_⟩
              rw [hKc_bdry, ← hBdry_union, hBdry]
              exact ⟨x_end, ⟨by rw [hMkR3_0, hσ], by rw [hMkR3_1, hMkR3_2]; exact hx_max⟩, rfl⟩
            exact hClosedDichot hPre_γ (hClosedCarrier K_cur) hClosed_F hDisj_Kc_F
              hSub_γ_union ⟨_, hEnd_in_Kc⟩ ⟨x, left_mem_segment ℝ x x_end, rfl⟩
          rcases le_abs.mp hx_mid with hx_pos | hx_neg
          · refine hSegIn c₁ (abs_of_pos hc₁_pos) ?_
            intro w hw
            rcases segment_eq_image ℝ x (BraidClosure.mkR3 c₁ (x 1) (x 2)) ▸ hw with
              ⟨α, ⟨hα0, hα1⟩, rfl⟩
            have hw0 : ((1 - α) • x + α • BraidClosure.mkR3 c₁ (x 1) (x 2)) 0 =
                (1 - α) * x 0 + α * c₁ := by simp [hMkR3_0]
            have hx_hi : x 0 ≤ c₁ := (abs_le.mp hx_c1).2
            have hlo : c_mid ≤ (1 - α) * x 0 + α * c₁ := by
              calc c_mid = (1 - α) * c_mid + α * c_mid := by ring
                _ ≤ (1 - α) * x 0 + α * c₁ :=
                  add_le_add (mul_le_mul_of_nonneg_left hx_pos (by linarith))
                    (mul_le_mul_of_nonneg_left (by linarith) hα0)
            have hhi : (1 - α) * x 0 + α * c₁ ≤ c₁ := by
              calc (1 - α) * x 0 + α * c₁
                  ≤ (1 - α) * c₁ + α * c₁ :=
                    add_le_add (mul_le_mul_of_nonneg_left hx_hi (by linarith)) le_rfl
                _ = c₁ := by ring
            rw [hw0, abs_of_pos (by linarith)]
            exact ⟨hlo, hhi⟩
          · refine hSegIn (-c₁) (by rw [abs_neg, abs_of_pos hc₁_pos]) ?_
            intro w hw
            rcases segment_eq_image ℝ x (BraidClosure.mkR3 (-c₁) (x 1) (x 2)) ▸ hw with
              ⟨α, ⟨hα0, hα1⟩, rfl⟩
            have hw0 : ((1 - α) • x + α • BraidClosure.mkR3 (-c₁) (x 1) (x 2)) 0 =
                (1 - α) * x 0 + α * (-c₁) := by simp [hMkR3_0]
            have hx_lo : -c₁ ≤ x 0 := (abs_le.mp hx_c1).1
            have hhi : (1 - α) * x 0 + α * (-c₁) ≤ -c_mid := by
              calc (1 - α) * x 0 + α * (-c₁)
                  ≤ (1 - α) * (-c_mid) + α * (-c_mid) :=
                    add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
                      (mul_le_mul_of_nonneg_left (by linarith) hα0)
                _ = -c_mid := by ring
            have hlo : -c₁ ≤ (1 - α) * x 0 + α * (-c₁) := by
              calc -c₁ = (1 - α) * (-c₁) + α * (-c₁) := by ring
                _ ≤ (1 - α) * x 0 + α * (-c₁) :=
                  add_le_add (mul_le_mul_of_nonneg_left hx_lo (by linarith)) le_rfl
            rw [hw0, abs_of_neg (by linarith)]
            exact ⟨by linarith, by linarith⟩
      have hInter_Δ : annSurfCarrier K_cur ∩ Δ_set = Γ_arc := by
        apply Set.Subset.antisymm
        · rintro z ⟨⟨τ, hτ_Kc, hz_τ⟩, hz_Δ⟩
          rcases hz_Δ with ⟨⟨q₁, q₂⟩, ⟨hq₁, hq₂⟩, rfl⟩
          let u : R3 := lift_s t_cut (q₁, q₂)
          have hu_ext : u ∈ P_ext := by
            apply hSub_dom_ext
            refine ⟨?_, ?_, ?_⟩
            · rw [hMkR3_0]; exact abs_le.mpr hq₁
            · rw [hMkR3_1]; exact abs_le.mpr hq₂
            · rw [hMkR3_2]; exact abs_le.mpr ⟨by linarith [ht_cut.1], by linarith [ht_cut.2]⟩
          have hτ_cases := hSlab_pure τ hτ_Kc ⟨Ψ u, ⟨hz_τ, u, hu_ext, rfl⟩, by
            rw [hLeft_Ψ u hu_ext, hMkR3_2, sub_self, abs_zero]; exact hε_prev.1⟩
          rcases hτ_cases with hτ_arc | ⟨i_l, hi_l, _⟩
          · rw [hΓ_eq_inter]
            exact ⟨⟨τ, hτ_arc, hz_τ⟩, ⟨(q₁, q₂), ⟨hq₁, hq₂⟩, rfl⟩⟩
          · cases hi_l
        · intro z hz
          have hz_arc : z ∈ annSurfCarrier tris_arc ∩ Δ_set := by
            rw [hAfull_inter]; exact hz
          rcases hz_arc.1 with ⟨τ, hτ_arc, hz_τ⟩
          exact ⟨⟨τ, hArc_in_Kc τ hτ_arc, hz_τ⟩, hz_arc.2⟩
      have hNew_valid : ∀ c ∈ new_caps,
          c.1 = idx.1 ∧ c.2.1 = idx.2 ∧
          c.2.2.1 ⊆ Ψ '' pbPrismCoreBox c_c ∧
          pbIsValidCapOn m (annSurfCarrier K_cur) (annSurfCarrier K) Δ_set c := by
        intro c hc
        rcases List.mem_map.mp hc with ⟨hc_pair, hmem_pair, rfl⟩
        obtain ⟨_, hSub_hc, hc1, hc2, hVal⟩ := hCaps_props hc_pair hmem_pair
        exact ⟨hc1, hc2, fun y hy => hSub_Ucore_box (hSub_hc hy).1, hVal⟩
      have hNew_disj : ∀ a b : Fin new_caps.length, a ≠ b →
          Disjoint (new_caps[a.val]'a.isLt).2.2.1 (new_caps[b.val]'b.isLt).2.2.1 := by
        intro a b hab
        have hlen_eq : new_caps.length = caps_cur.length := List.length_map _
        have ha_lt : a.val < caps_cur.length := hlen_eq ▸ a.isLt
        have hb_lt : b.val < caps_cur.length := hlen_eq ▸ b.isLt
        have ha_mem : caps_cur[a.val]'ha_lt ∈ caps_cur := List.getElem_mem ha_lt
        have hb_mem : caps_cur[b.val]'hb_lt ∈ caps_cur := List.getElem_mem hb_lt
        have hInj_fst := List.nodup_iff_injective_getElem.mp hCaps_nodup
        have hne_h : (caps_cur[a.val]'ha_lt).1 ≠ (caps_cur[b.val]'hb_lt).1 := by
          intro hEq_h
          have ha_map : a.val < (caps_cur.map Prod.fst).length := by simp [ha_lt]
          have hb_map : b.val < (caps_cur.map Prod.fst).length := by simp [hb_lt]
          have hfin_eq : (⟨a.val, ha_map⟩ : Fin (caps_cur.map Prod.fst).length) =
              ⟨b.val, hb_map⟩ := by
            apply hInj_fst
            simpa using hEq_h
          have hval_eq := congrArg Fin.val hfin_eq
          exact hab (Fin.ext hval_eq)
        rw [Set.disjoint_left]
        intro y hya hyb
        have hya' : y ∈ (caps_cur[a.val]'ha_lt).2.2.2.1 := by simpa [new_caps] using hya
        have hyb' : y ∈ (caps_cur[b.val]'hb_lt).2.2.2.1 := by simpa [new_caps] using hyb
        rcases ((hCaps_props _ ha_mem).2.1 hya').2 with ⟨ua, ⟨hua_ext, hua2⟩, rfl⟩
        rcases ((hCaps_props _ hb_mem).2.1 hyb').2 with ⟨ub, ⟨hub_ext, hub2⟩, hEq_y⟩
        have hub_eq : ub = ua := hInj_Ψ hub_ext hua_ext hEq_y
        subst hub_eq
        exact hne_h (hua2.symm.trans hub2)
      have hOut_new :
          (annSurfCarrier K_cur \ ⋃ c ∈ new_caps, (c.2.2.1 \ polyChain3D c.2.2.2)) ⊆
            annSurfCarrier K := by
        rintro y ⟨hy_Kc, hy_not⟩
        refine hCaps_out ⟨hy_Kc, ?_⟩
        rw [Set.mem_iUnion₂]
        rintro ⟨hc_pair, hmem_pair, hy_hc⟩
        exact hy_not (Set.mem_iUnion₂.mpr ⟨hc_pair.2, List.mem_map_of_mem hmem_pair, hy_hc⟩)
      exact ⟨K_cur, F_disc, new_caps,
        hKc_ne, hKc_ori, hKc_conn, hKc_chi, hKc_bdry.trans hBdry_union.symm,
        hSub_Kc_glob, hDeep_Kc, hClosed_F, hDisj_Kc_F, hCov_box, hInter_Δ,
        hNew_valid, hNew_disj, hOut_new⟩

    · 
      let loops_aff : List (List ((ℝ × ℝ) × (ℝ × ℝ))) :=
        rem_idxs.map (fun i_l => ((loops[i_l.val]'i_l.isLt).1).map edgeAffPair)
      let P_arc : ℝ → Set (ℝ × ℝ) := fun δ => polyChainSet2D (A_at (t_cut + δ))
      have hLoopsAff_ne : loops_aff ≠ [] := by
        intro hNil
        exact hRem_empty (List.map_eq_nil_iff.mp hNil)

      have hPrem_s4 : ∀ δ ∈ Set.Icc (-ε_prev) ε_prev,
          IsPreconnected (P_arc δ) ∧
          (c₁, 0) ∈ P_arc δ ∧
          (∀ L_a ∈ loops_aff,
            let Q := spbEvalAffLoop2D L_a δ
            IsSimplePoly2D Q ∧
            (∀ q ∈ polyEdgeSet2D Q, |q.1| < c_c ∧ |q.2| < 1) ∧
            Disjoint (polyEdgeSet2D Q) (P_arc δ)) ∧
          (∀ i j : Fin loops_aff.length, i ≠ j →
            Disjoint
              (polyEdgeSet2D (spbEvalAffLoop2D (loops_aff[i.val]'i.isLt) δ))
              (polyEdgeSet2D (spbEvalAffLoop2D (loops_aff[j.val]'j.isLt) δ))) := by
        intro δ ⟨hδ_lo, hδ_hi⟩
        let s := t_cut + δ
        have hs_slab : s ∈ Set.Icc (t_cut - ε₀) (t_cut + ε₀) :=
          ⟨by linarith [hε_prev.2], by linarith [hε_prev.2]⟩
        obtain ⟨_, _, hPre_s, hc1_s, _, _, _⟩ := hArc_slab s hs_slab
        obtain ⟨_, hLoops_s, hDisj_s⟩ := hSlab_all s hs_slab
        refine ⟨hPre_s, hc1_s, ?_, ?_⟩
        · intro L_a hLa
          rcases List.mem_map.mp hLa with ⟨i_l, _, rfl⟩
          rw [hEvalAff_eq]
          have hL_mem : loops[i_l.val]'i_l.isLt ∈ loops := List.getElem_mem i_l.isLt
          obtain ⟨hSimp_Q, hBounds_Q, hDisj_QA, _⟩ := hLoops_s _ hL_mem
          exact ⟨hSimp_Q, hBounds_Q, hDisj_QA⟩
        · intro i j hij
          have hi_r : i.val < rem_idxs.length := by simpa [loops_aff] using i.isLt
          have hj_r : j.val < rem_idxs.length := by simpa [loops_aff] using j.isLt
          have hInj_rem := List.nodup_iff_injective_getElem.mp hRem_nodup
          have hne_idx : rem_idxs[i.val]'hi_r ≠ rem_idxs[j.val]'hj_r := by
            intro hEq
            have hfin : (⟨i.val, hi_r⟩ : Fin rem_idxs.length) = ⟨j.val, hj_r⟩ := hInj_rem hEq
            have hval_eq := congrArg Fin.val hfin
            exact hij (Fin.ext hval_eq)
          have hEi : loops_aff[i.val]'i.isLt =
              ((loops[(rem_idxs[i.val]'hi_r).val]'(rem_idxs[i.val]'hi_r).isLt).1).map edgeAffPair := by
            simp [loops_aff]
          have hEj : loops_aff[j.val]'j.isLt =
              ((loops[(rem_idxs[j.val]'hj_r).val]'(rem_idxs[j.val]'hj_r).isLt).1).map edgeAffPair := by
            simp [loops_aff]
          rw [hEi, hEj, hEvalAff_eq, hEvalAff_eq]
          exact hDisj_s (rem_idxs[i.val]'hi_r) (rem_idxs[j.val]'hj_r) hne_idx

      obtain ⟨a_star, ε_trim, hε_trim, hStar_disj⟩ :=
        spb_innermost_loop_window_and_cap_disjointness _hWind c_c c₁ ε_prev
          loops_aff P_arc hcc_pos hcc_lt_c1 hε_prev.1 hLoopsAff_ne hPrem_s4

      have ha_lt_rem : a_star.val < rem_idxs.length := by simpa [loops_aff] using a_star.isLt
      let i_star : Fin loops.length := rem_idxs[a_star.val]'ha_lt_rem
      have hi_star_mem : i_star ∈ rem_idxs := List.getElem_mem ha_lt_rem
      let L_star := loops[i_star.val]'i_star.isLt
      have hL_star_loops : L_star ∈ loops := List.getElem_mem i_star.isLt

      let t_minus : ℝ := t_cut - ε_trim
      let t_plus : ℝ := t_cut + ε_trim
      have ht_mp : t_minus < t_plus := by dsimp [t_minus, t_plus]; linarith [hε_trim.1]
      have hε_trim_lt_prev : ε_trim < ε_prev := by linarith [hε_trim.1, hε_trim.2]
      have hε_trim_Ioc : ε_trim ∈ Set.Ioc (0 : ℝ) ε₀ :=
        ⟨hε_trim.1, le_trans (le_of_lt hε_trim_lt_prev) hε_prev.2⟩

      have hCyc_star_prev :
          spbIsSignPlusCycle K_cur Ψ_inv (t_cut - ε_prev) (t_cut + ε_prev) L_star.1 L_star.2 :=
        hRem_cyc i_star hi_star_mem

      have hCyc_star :
          spbIsSignPlusCycle K_cur Ψ_inv t_minus t_plus L_star.1 L_star.2 := by
        obtain ⟨hM3, hLenM, hUpNd, hTrNd, hTrMem, hStep⟩ := hCyc_star_prev
        refine ⟨hM3, hLenM, hUpNd, hTrNd, hTrMem, ?_⟩
        intro m₀ hm₀
        obtain ⟨hlo, hhi, hnb1, hnb2, hcases, hnot⟩ := hStep m₀ hm₀
        exact ⟨by dsimp [t_minus]; linarith, by dsimp [t_plus]; linarith,
          hnb1, hnb2, hcases, hnot⟩

      
      obtain ⟨hCyc_star_K0, hLstar_W34, _⟩ := hLoops_base L_star hL_star_loops
      let M_star : ℕ := L_star.1.length
      have hM_star_ge3 : 3 ≤ M_star := hCyc_star.1
      have hLen_Lstar2 : L_star.2.length = M_star := hCyc_star.2.1

      have hStarCycleGeom : ∀ (m₀ : Fin M_star),
          let mp1 : Fin M_star := ⟨(m₀.val + 1) % M_star, Nat.mod_lt _ (Nat.zero_lt_of_lt m₀.isLt)⟩
          let hm₀ : m₀.val < L_star.2.length := by rw [hLen_Lstar2]; exact m₀.isLt
          let τ_m := L_star.2[m₀.val]'hm₀
          let e_m := L_star.1[m₀.val]'m₀.isLt
          let e_mp1 := L_star.1[mp1.val]'mp1.isLt
          τ_m ∈ K₀ ∧
          ({e_m.1, e_m.2} : Set R3) ⊆ spbTriVertSet τ_m ∧
          ({e_mp1.1, e_mp1.2} : Set R3) ⊆ spbTriVertSet τ_m ∧
          (∀ s : ℝ, t_minus ≤ s → s ≤ t_plus →
            spbEdgePt3D Ψ_inv e_m s ∈ annTriSet τ_m ∧
            spbEdgePt3D Ψ_inv e_mp1 s ∈ annTriSet τ_m ∧
            Ψ_inv (spbEdgePt3D Ψ_inv e_m s) = lift_s s (spbEdgePt2D Ψ_inv e_m s) ∧
            Ψ (lift_s s (spbEdgePt2D Ψ_inv e_m s)) = spbEdgePt3D Ψ_inv e_m s) := by
        intro m₀ mp1 hm₀ τ_m e_m e_mp1
        have hτ_in_L2 : τ_m ∈ L_star.2 := List.getElem_mem hm₀
        have hτ_K0 : τ_m ∈ K₀ := (hCyc_star_K0.2.2.2.2.1 τ_m hτ_in_L2).1
        obtain ⟨hSub_τ, ⟨B_m, hBm⟩, _, _⟩ := hLocal₀ τ_m hτ_K0 (hLstar_W34 τ_m hτ_in_L2)
        obtain ⟨hlo_m, hhi_m, _, _, hcases_m, _⟩ := hCyc_star.2.2.2.2.2 m₀ hm₀
        obtain ⟨hlo_mp1, hhi_mp1, _, _, _, _⟩ :=
          hCyc_star.2.2.2.2.2 mp1 (by rw [hLen_Lstar2]; exact mp1.isLt)
        have hSub_em : ({e_m.1, e_m.2} : Set R3) ⊆ spbTriVertSet τ_m := by
          dsimp only [τ_m, e_m]
          rcases hcases_m with ⟨_, hτ_eq | hτ_eq | hτ_eq⟩ | ⟨_, hτ_eq | hτ_eq | hτ_eq⟩ <;>
            · rw [hτ_eq]; intro v hv; simp [spbTriVertSet] at hv ⊢; tauto
        have hSub_emp1 : ({e_mp1.1, e_mp1.2} : Set R3) ⊆ spbTriVertSet τ_m := by
          dsimp only [τ_m, e_mp1, mp1, M_star]
          rcases hcases_m with ⟨heq1, hτ_eq | hτ_eq | hτ_eq⟩ | ⟨heq2, hτ_eq | hτ_eq | hτ_eq⟩
          · rw [hτ_eq]; intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
            rcases hv with rfl | rfl <;> simp [spbTriVertSet, heq1.symm]
          · rw [hτ_eq]; intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
            rcases hv with rfl | rfl <;> simp [spbTriVertSet, heq1.symm]
          · rw [hτ_eq]; intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
            rcases hv with rfl | rfl <;> simp [spbTriVertSet, heq1.symm]
          · rw [hτ_eq]; intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
            rcases hv with rfl | rfl <;> simp [spbTriVertSet, heq2.symm]
          · rw [hτ_eq]; intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
            rcases hv with rfl | rfl <;> simp [spbTriVertSet, heq2.symm]
          · rw [hτ_eq]; intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
            rcases hv with rfl | rfl <;> simp [spbTriVertSet, heq2.symm]
        refine ⟨hτ_K0, hSub_em, hSub_emp1, ?_⟩
        intro s hs_lo hs_hi
        have hPtIn : ∀ (e : R3 × R3),
            ({e.1, e.2} : Set R3) ⊆ spbTriVertSet τ_m →
            (Ψ_inv e.1) 2 < t_minus → t_plus < (Ψ_inv e.2) 2 →
            spbEdgePt3D Ψ_inv e s ∈ annTriSet τ_m ∧
            Ψ_inv (spbEdgePt3D Ψ_inv e s) = lift_s s (spbEdgePt2D Ψ_inv e s) ∧
            Ψ (lift_s s (spbEdgePt2D Ψ_inv e s)) = spbEdgePt3D Ψ_inv e s := by
          intro e hSub_e h_elo h_ehi
          let lam := spbEdgeLam Ψ_inv e s
          have hden_pos : 0 < (Ψ_inv e.2) 2 - (Ψ_inv e.1) 2 := by linarith
          have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hden_pos)
          have hlam1 : lam ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
          have he1_τ : e.1 ∈ annTriSet τ_m :=
            subset_convexHull ℝ _ (hSub_e (by simp))
          have he2_τ : e.2 ∈ annTriSet τ_m :=
            subset_convexHull ℝ _ (hSub_e (by simp))
          have hpt_seg : spbEdgePt3D Ψ_inv e s ∈ segment ℝ e.1 e.2 :=
            ⟨1 - lam, lam, by linarith, hlam0, by ring, rfl⟩
          have hpt_τ : spbEdgePt3D Ψ_inv e s ∈ annTriSet τ_m :=
            (convex_convexHull ℝ _).segment_subset he1_τ he2_τ hpt_seg
          have hAff_comb : B_m ((1 - lam) • e.1 + lam • e.2) =
              (1 - lam) • B_m e.1 + lam • B_m e.2 := by
            have h := B_m.apply_lineMap e.1 e.2 lam
            simpa [AffineMap.lineMap_apply_module, sub_smul, one_smul, add_comm,
              add_left_comm, sub_eq_add_neg] using h
          have hinv_eq : Ψ_inv (spbEdgePt3D Ψ_inv e s) =
              (1 - lam) • Ψ_inv e.1 + lam • Ψ_inv e.2 := by
            rw [hBm hpt_τ]
            change B_m ((1 - lam) • e.1 + lam • e.2) = _
            rw [hAff_comb, ← hBm he1_τ, ← hBm he2_τ]
          have hinv_lift : Ψ_inv (spbEdgePt3D Ψ_inv e s) = lift_s s (spbEdgePt2D Ψ_inv e s) := by
            rw [hinv_eq]
            ext i
            fin_cases i
            · simp [lift_s, spbEdgePt2D, BraidClosure.mkR3, lam]
            · simp [lift_s, spbEdgePt2D, BraidClosure.mkR3, lam]
            · change ((1 - lam) • Ψ_inv e.1 + lam • Ψ_inv e.2) 2 =
                (BraidClosure.mkR3 (spbEdgePt2D Ψ_inv e s).1 (spbEdgePt2D Ψ_inv e s).2 s) 2
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMkR3_2]
              dsimp only [lam, spbEdgeLam]
              have hne_d : (Ψ_inv e.2) 2 - (Ψ_inv e.1) 2 ≠ 0 := ne_of_gt hden_pos
              field_simp [hne_d]
              ring
          have hpt_ext : spbEdgePt3D Ψ_inv e s ∈ Ψ '' P_ext := by
            rcases hSub_τ hpt_τ with ⟨u, ⟨hu0, hu1, hu2⟩, hu_eq⟩
            exact ⟨u, hSub_dom_ext ⟨hu0, le_of_lt hu1, by linarith⟩, hu_eq⟩
          refine ⟨hpt_τ, hinv_lift, ?_⟩
          rw [← hinv_lift]
          exact hRight_Ψ _ hpt_ext
        obtain ⟨hpt_m, hinv_m, hΨ_m⟩ := hPtIn e_m hSub_em hlo_m hhi_m
        obtain ⟨hpt_mp1, _, _⟩ := hPtIn e_mp1 hSub_emp1 hlo_mp1 hhi_mp1
        exact ⟨hpt_m, hpt_mp1, hinv_m, hΨ_m⟩

      
      have hBuildPushedCap : ∀ (δ : ℝ) (rev : Bool),
          (δ = -ε_trim ∨ δ = ε_trim) →
          let s := t_cut + δ
          let pts_3d := L_star.1.map (fun e => spbEdgePt3D Ψ_inv e s)
          ∃ D_cap : List AnnTri3,
            D_cap ≠ [] ∧
            IsOrientedTriSurf2 D_cap ∧
            IsPreconnected (annSurfCarrier D_cap) ∧
            annNegTwoChi D_cap = -2 ∧
            (annBdryEdges D_cap).Perm
              (cycleDirEdges (if rev then pts_3d.reverse else pts_3d)) ∧
            annSurfCarrier D_cap ⊆ U_core ∩ (Ψ '' {u : R3 | u ∈ P_ext ∧ u 2 = s}) ∧
            (∀ y ∈ annSurfCarrier D_cap, (Ψ_inv y) 2 = s) ∧
            (∀ t ∈ K_cur, t ∉ L_star.2 → Disjoint (annTriSet t) (annSurfCarrier D_cap)) := by
        intro δ rev hδ_cases s pts_3d
        have hs_lo : t_minus ≤ s := by
          rcases hδ_cases with hδ | hδ <;> dsimp [s, t_minus, t_plus] <;> linarith [hδ, hε_trim.1]
        have hs_hi : s ≤ t_plus := by
          rcases hδ_cases with hδ | hδ <;> dsimp [s, t_minus, t_plus] <;> linarith [hδ, hε_trim.1]
        have hs_slab : s ∈ Set.Icc (t_cut - ε₀) (t_cut + ε₀) := by
          rcases hδ_cases with hδ | hδ <;> refine ⟨?_, ?_⟩ <;> dsimp [s] <;>
            linarith [hδ, hε_trim.1, hε_trim.2, hε_prev.2]
        have hs_abs_34 : |s| < 3 / 4 := by
          rcases hδ_cases with hδ | hδ <;> refine abs_lt.mpr ⟨?_, ?_⟩ <;> dsimp [s] <;>
            linarith [hδ, ht_cut.1, ht_cut.2, hε_trim.1, hε_trim.2, hε_prev.2, hε₀.2]
        let Q_s : List (ℝ × ℝ) := L_star.1.map (fun e => spbEdgePt2D Ψ_inv e s)
        have hQ_eq_aff : spbEvalAffLoop2D (loops_aff[a_star.val]'a_star.isLt) δ = Q_s := by
          have hLa : loops_aff[a_star.val]'a_star.isLt = L_star.1.map edgeAffPair := by
            simp [loops_aff, L_star, i_star]
          rw [hLa, hEvalAff_eq]
        have hSimp_Qs : IsSimplePoly2D Q_s :=
          ((hSlab_all s hs_slab).2.1 L_star hL_star_loops).1
        let Q3 : List R3 := Q_s.map (lift_s s)
        have hQ3_len : Q3.length = M_star := by simp [Q3, Q_s, M_star]
        have hQ3_planes : ∀ i : Fin Q3.length, ∀ pl ∈ planes_dom,
            let a := Q3[i.val]'i.isLt
            let b := Q3[(i.val + 1) % Q3.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
            (∀ y ∈ segment ℝ a b, inner ℝ pl.1 y ≤ pl.2) ∨
            (∀ y ∈ segment ℝ a b, pl.2 ≤ inner ℝ pl.1 y) := by
          intro i pl hpl a b
          let m₀ : Fin M_star := ⟨i.val, by rw [← hQ3_len]; exact i.isLt⟩
          let mp1 : Fin M_star := ⟨(m₀.val + 1) % M_star, Nat.mod_lt _ (Nat.zero_lt_of_lt m₀.isLt)⟩
          obtain ⟨hτ_K0, _, _, hPts⟩ := hStarCycleGeom m₀
          obtain ⟨hpt_m, hpt_mp1, hinv_m, _⟩ := hPts s hs_lo hs_hi
          obtain ⟨_, _, hinv_mp1, _⟩ := (hStarCycleGeom mp1).2.2.2 s hs_lo hs_hi
          have ha_eq : a = Ψ_inv (spbEdgePt3D Ψ_inv (L_star.1[m₀.val]'m₀.isLt) s) := by
            rw [hinv_m]; simp [a, Q3, Q_s, m₀]
          have hb_eq : b = Ψ_inv (spbEdgePt3D Ψ_inv (L_star.1[mp1.val]'mp1.isLt) s) := by
            rw [hinv_mp1]; simp [b, Q3, Q_s, m₀, mp1, hQ3_len, M_star]
          let hm₀_L2 : m₀.val < L_star.2.length := by rw [hLen_Lstar2]; exact m₀.isLt
          let τ_m := L_star.2[m₀.val]'hm₀_L2
          obtain ⟨_, ⟨B_m, hBm⟩, _, hPl_τ⟩ :=
            hLocal₀ τ_m hτ_K0 (hLstar_W34 τ_m (List.getElem_mem hm₀_L2))
          have ha_im : a ∈ Ψ_inv '' annTriSet τ_m := ⟨_, hpt_m, ha_eq.symm⟩
          have hb_im : b ∈ Ψ_inv '' annTriSet τ_m := ⟨_, hpt_mp1, hb_eq.symm⟩
          have hConv_im : Convex ℝ (Ψ_inv '' annTriSet τ_m) := by
            have hEqIm : Ψ_inv '' annTriSet τ_m = B_m '' annTriSet τ_m :=
              Set.image_congr hBm
            rw [hEqIm, show annTriSet τ_m = convexHull ℝ _ from rfl, AffineMap.image_convexHull]
            exact convex_convexHull ℝ _
          have hSeg_sub : segment ℝ a b ⊆ Ψ_inv '' annTriSet τ_m :=
            hConv_im.segment_subset ha_im hb_im
          rcases hPl_τ pl hpl with hLe | hGe
          · exact Or.inl fun y hy => hLe y (hSeg_sub hy)
          · exact Or.inr fun y hy => hGe y (hSeg_sub hy)

        obtain ⟨D_Q, T_cap, _, _, hEdge_DQ, hHull_DQ, hRay_DQ,
            hTcap_ne, hTcap_ori, hTcap_pre, hTcap_car, hTcap_bdry, hTcap_chi, hTcap_pl⟩ :=
          hCapBuild Q_s s rev planes_dom hSimp_Qs hQ3_planes

        have hStar_DQ := hStar_disj δ hδ_cases D_Q
          (by rw [hQ_eq_aff]; exact hEdge_DQ)
          (by rw [hQ_eq_aff]; exact hHull_DQ)
          (by rw [hQ_eq_aff]; exact hRay_DQ)
        obtain ⟨hDQ_box, hDQ_disj_arc, hDQ_disj_other⟩ := hStar_DQ

        have hTcap_in_Udom : annSurfCarrier T_cap ⊆ U_core_dom ∩ {u : R3 | u ∈ P_ext ∧ u 2 = s} := by
          rw [hTcap_car]
          rintro _ ⟨q, hq_DQ, rfl⟩
          obtain ⟨hq1, hq2⟩ := hDQ_box q hq_DQ
          have hu_U : lift_s s q ∈ U_core_dom := by
            refine ⟨?_, ?_, ?_⟩
            · rw [hMkR3_0]; exact hq1
            · rw [hMkR3_1]; exact hq2
            · rw [hMkR3_2]; exact hs_abs_34
          exact ⟨hu_U, hSub_Ucore_dom_ext hu_U, hMkR3_2 q.1 q.2 s⟩

        have hInj_on_Tcap : Set.InjOn Ψ (annSurfCarrier T_cap) :=
          hInj_Ψ.mono (fun u hu => (hTcap_in_Udom hu).2.1)

        have hAff_on_Tcap : ∀ τ_c ∈ T_cap, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Ψ A (annTriSet τ_c) := by
          intro τ_c hτ_c
          refine hCapAff τ_c ?_ (fun pl hpl => hTcap_pl τ_c hτ_c pl hpl)
          intro u hu
          exact (hTcap_in_Udom ⟨τ_c, hτ_c, hu⟩).2.1

        let D_cap : List AnnTri3 := T_cap.map (fun t => (Ψ t.1, Ψ t.2.1, Ψ t.2.2))
        obtain ⟨hDcap_ori, hDcap_car, _, hDcap_chi⟩ :=
          _hInjAff T_cap Ψ hTcap_ori hInj_on_Tcap hAff_on_Tcap

        have hDcap_ne : D_cap ≠ [] := by
          intro hNil; exact hTcap_ne (List.map_eq_nil_iff.mp hNil)
        have hDcap_pre : IsPreconnected (annSurfCarrier D_cap) := by
          rw [hDcap_car]
          exact hTcap_pre.image Ψ (hCont_Ψ.mono (fun u hu => (hTcap_in_Udom hu).2.1))
        have hQ3_map_Ψ : Q3.map Ψ = pts_3d := by
          apply List.ext_getElem
          · simp [Q3, Q_s, pts_3d]
          · intro i hi1 hi2
            let m₀ : Fin M_star := ⟨i, by simpa [Q3, Q_s, M_star] using hi1⟩
            have hΨ_m := ((hStarCycleGeom m₀).2.2.2 s hs_lo hs_hi).2.2.2
            simpa [Q3, Q_s, pts_3d, m₀] using hΨ_m

        have hDcap_bdry :
            (annBdryEdges D_cap).Perm (cycleDirEdges (if rev then pts_3d.reverse else pts_3d)) := by
          have hEqB := hBdryEdges_map T_cap Ψ hInj_on_Tcap
          change (annBdryEdges D_cap) = _ at hEqB
          rw [hEqB]
          have hPerm1 := hTcap_bdry.map (fun e : R3 × R3 => (Ψ e.1, Ψ e.2))
          rw [hCycleDirEdges_map] at hPerm1
          have hIf_eq : (if rev then Q3.reverse else Q3).map Ψ =
              if rev then pts_3d.reverse else pts_3d := by
            cases rev
            · simpa using hQ3_map_Ψ
            · simp [List.map_reverse, hQ3_map_Ψ]
          rwa [hIf_eq] at hPerm1

        have hDcap_sub : annSurfCarrier D_cap ⊆ U_core ∩ (Ψ '' {u : R3 | u ∈ P_ext ∧ u 2 = s}) := by
          rw [hDcap_car]
          rintro _ ⟨u, hu_Tc, rfl⟩
          obtain ⟨hu_U, hu_P, hu_s⟩ := hTcap_in_Udom hu_Tc
          exact ⟨⟨u, hu_U, rfl⟩, ⟨u, ⟨hu_P, hu_s⟩, rfl⟩⟩

        have hDcap_z : ∀ y ∈ annSurfCarrier D_cap, (Ψ_inv y) 2 = s := by
          intro y hy
          rcases (hDcap_sub hy).2 with ⟨u, ⟨hu_P, hu_s⟩, rfl⟩
          rw [hLeft_Ψ u hu_P, hu_s]

        have hDcap_disj : ∀ t ∈ K_cur, t ∉ L_star.2 →
            Disjoint (annTriSet t) (annSurfCarrier D_cap) := by
          intro t ht_Kc ht_not
          rw [Set.disjoint_left]
          intro y hy_t hy_D
          rw [hDcap_car, hTcap_car] at hy_D
          rcases hy_D with ⟨_, ⟨q, hq_DQ, rfl⟩, rfl⟩
          obtain ⟨hq1, hq2⟩ := hDQ_box q hq_DQ
          let u_q : R3 := lift_s s q
          have huq_dom : u_q ∈ pbPrismDom c₁ := by
            refine ⟨?_, ?_, ?_⟩
            · rw [hMkR3_0]; exact le_of_lt (lt_trans hq1 hcc_lt_c1)
            · rw [hMkR3_1]; exact le_of_lt hq2
            · rw [hMkR3_2]; exact le_trans (le_of_lt hs_abs_34) (by norm_num)
          have huq_ext : u_q ∈ P_ext := hSub_dom_ext huq_dom
          have hy_Δs : Ψ u_q ∈ Δ_at s :=
            ⟨q, ⟨abs_le.mp (le_of_lt (lt_trans hq1 hcc_lt_c1)), abs_le.mp (le_of_lt hq2)⟩, rfl⟩
          have h_diff_lt : |(Ψ_inv (Ψ u_q)) 2 - t_cut| < ε_prev := by
            rw [hLeft_Ψ u_q huq_ext, hMkR3_2]
            dsimp [s]
            rcases hδ_cases with hδ | hδ <;> rw [hδ]
            · rw [show t_cut + -ε_trim - t_cut = -ε_trim by ring, abs_neg, abs_of_pos hε_trim.1]
              exact hε_trim_lt_prev
            · rw [show t_cut + ε_trim - t_cut = ε_trim by ring, abs_of_pos hε_trim.1]
              exact hε_trim_lt_prev
          rcases hSlab_pure t ht_Kc ⟨Ψ u_q, ⟨hy_t, u_q, huq_ext, rfl⟩, h_diff_lt⟩ with
              ht_arc | ⟨i_l, hi_l, ht_il⟩
          · have hy_inter : Ψ u_q ∈ annSurfCarrier tris_arc ∩ Δ_at s := ⟨⟨t, ht_arc, hy_t⟩, hy_Δs⟩
            rw [(hArc_slab s hs_slab).2.2.2.2.2.2] at hy_inter
            rcases hy_inter with ⟨q', hq'_chain, hEq_Ψ⟩
            have hq'_dom : lift_s s q' ∈ P_ext := by
              obtain ⟨hq'1, hq'2, _⟩ := (hArc_slab s hs_slab).2.2.2.2.1 q' hq'_chain
              apply hSub_dom_ext
              refine ⟨?_, ?_, ?_⟩
              · rw [hMkR3_0]; exact hq'1
              · rw [hMkR3_1]; exact le_of_lt hq'2
              · rw [hMkR3_2]; exact le_trans (le_of_lt hs_abs_34) (by norm_num)
            have hu_eq : lift_s s q' = u_q := hInj_Ψ hq'_dom huq_ext hEq_Ψ
            have hq_eq : q' = q := Prod.ext
              (by have := congrArg (fun w : R3 => w 0) hu_eq; simpa [lift_s, u_q, hMkR3_0] using this)
              (by have := congrArg (fun w : R3 => w 1) hu_eq; simpa [lift_s, u_q, hMkR3_1] using this)
            subst hq_eq
            exact Set.disjoint_left.mp hDQ_disj_arc hq_DQ hq'_chain
          · have hi_ne_star : i_l ≠ i_star := fun hEq => by subst hEq; exact ht_not ht_il
            rcases List.mem_iff_getElem.mp hi_l with ⟨r_idx, hr_lt, rfl⟩
            have hr_aff : r_idx < loops_aff.length := by simpa [loops_aff] using hr_lt
            let j_aff : Fin loops_aff.length := ⟨r_idx, hr_aff⟩
            have hj_ne_a : j_aff ≠ a_star := fun hEq =>
              hi_ne_star (by have hv := congrArg Fin.val hEq; dsimp [j_aff] at hv; subst hv; rfl)
            have hL_il_mem : loops[(rem_idxs[r_idx]'hr_lt).val]'(rem_idxs[r_idx]'hr_lt).isLt ∈ loops :=
              List.getElem_mem _
            have hy_inter : Ψ u_q ∈
                annSurfCarrier (loops[(rem_idxs[r_idx]'hr_lt).val]'(rem_idxs[r_idx]'hr_lt).isLt).2 ∩
                  Δ_at s :=
              ⟨⟨t, ht_il, hy_t⟩, hy_Δs⟩
            rw [((hSlab_all s hs_slab).2.1 _ hL_il_mem).2.2.2] at hy_inter
            rcases hy_inter with ⟨q', hq'_edge, hEq_Ψ⟩
            obtain ⟨hq'1, hq'2⟩ := ((hSlab_all s hs_slab).2.1 _ hL_il_mem).2.1 q' hq'_edge
            have hq'_dom : lift_s s q' ∈ P_ext := by
              apply hSub_dom_ext
              refine ⟨?_, ?_, ?_⟩
              · rw [hMkR3_0]; exact le_of_lt (lt_trans hq'1 hcc_lt_c1)
              · rw [hMkR3_1]; exact le_of_lt hq'2
              · rw [hMkR3_2]; exact le_trans (le_of_lt hs_abs_34) (by norm_num)
            have hu_eq : lift_s s q' = u_q := hInj_Ψ hq'_dom huq_ext hEq_Ψ
            have hq_eq : q' = q := Prod.ext
              (by have := congrArg (fun w : R3 => w 0) hu_eq; simpa [lift_s, u_q, hMkR3_0] using this)
              (by have := congrArg (fun w : R3 => w 1) hu_eq; simpa [lift_s, u_q, hMkR3_1] using this)
            subst hq_eq
            have hEval_j : spbEvalAffLoop2D (loops_aff[j_aff.val]'j_aff.isLt) δ =
                (loops[(rem_idxs[r_idx]'hr_lt).val]'(rem_idxs[r_idx]'hr_lt).isLt).1.map
                  (fun e => spbEdgePt2D Ψ_inv e s) := by
              have hLj : loops_aff[j_aff.val]'j_aff.isLt =
                  ((loops[(rem_idxs[r_idx]'hr_lt).val]'(rem_idxs[r_idx]'hr_lt).isLt).1).map edgeAffPair := by
                simp [loops_aff, j_aff]
              rw [hLj, hEvalAff_eq]
            have hDisj_j := hDQ_disj_other j_aff hj_ne_a
            rw [hEval_j] at hDisj_j
            exact Set.disjoint_left.mp hDisj_j hq_DQ hq'_edge

        exact ⟨D_cap, hDcap_ne, hDcap_ori, hDcap_pre, hDcap_chi ▸ hTcap_chi,
          hDcap_bdry, hDcap_sub, hDcap_z, hDcap_disj⟩

      have ht_minus_eq : t_cut + -ε_trim = t_minus := by dsimp [t_minus]; ring
      obtain ⟨D_minus, hDm_ne, hDm_ori, hDm_pre, hDm_chi,
          hDm_bdry, hDm_sub, hDm_z, hDm_disj⟩ :=
        hBuildPushedCap (-ε_trim) true (Or.inl rfl)
      rw [ht_minus_eq] at hDm_bdry hDm_sub hDm_z

      obtain ⟨D_plus, hDp_ne, hDp_ori, hDp_pre, hDp_chi,
          hDp_bdry, hDp_sub, hDp_z, hDp_disj⟩ :=
        hBuildPushedCap ε_trim false (Or.inr rfl)

      
      let a_list : List R3 := L_star.1.map (fun e => spbEdgePt3D Ψ_inv e t_minus)
      let b_list : List R3 := L_star.1.map (fun e => spbEdgePt3D Ψ_inv e t_plus)
      let L_minus : List R3 := a_list ++ a_list.take 1
      let L_plus : List R3 := b_list ++ b_list.take 1

      obtain ⟨K_rem, T_mid,
          _, _, hKeep_rem, hNew_rem_sides,
          hComp_Tmid, hTmid_sub_Kc, hTmid_hulls,
          hKrem_sub_Kc, hKc_sub_rem_Tmid, hRem_Tmid_caps, hTmid_Dm_ne,
          hKall_ori, hKall_chi, _, hKall_bdry,
          hLm_eq_bdry, hLp_eq_bdry, hCap_comp_m, hCap_comp_p⟩ :=
        spb_local_trapezoid_excision_and_cap_glue K_cur Ψ_inv t_minus t_plus
          L_star.1 L_star.2 D_minus D_plus hKc_ori ht_mp hCyc_star
          ⟨hDm_ori, hDm_chi, hDm_bdry, hDm_z,
           hDp_ori, hDp_chi, hDp_bdry, hDp_z,
           fun t ht hnot => ⟨hDm_disj t ht hnot, hDp_disj t ht hnot⟩⟩

      
      have hTmid_Ucore_and_z : ∀ y ∈ T_mid,
          y ∈ U_core ∧ |(Ψ_inv y) 2 - t_cut| ≤ ε_trim := by
        intro y hy
        rcases Set.mem_iUnion.mp (hTmid_hulls hy) with ⟨m₀, hy_hull⟩
        let mp1 : Fin M_star := ⟨(m₀.val + 1) % M_star, Nat.mod_lt _ (Nat.zero_lt_of_lt m₀.isLt)⟩
        let hm₀_L2 : m₀.val < L_star.2.length := by rw [hLen_Lstar2]; exact m₀.isLt
        let τ_m := L_star.2[m₀.val]'hm₀_L2
        obtain ⟨hτ_K0, _, _, hPts⟩ := hStarCycleGeom m₀
        obtain ⟨hSub_τ, ⟨B_m, hBm⟩, _, _⟩ :=
          hLocal₀ τ_m hτ_K0 (hLstar_W34 τ_m (List.getElem_mem hm₀_L2))
        have ham_τ : a_list[m₀.val]'(by simp [a_list, M_star]) ∈ annTriSet τ_m := by
          simpa [a_list] using (hPts t_minus le_rfl (le_of_lt ht_mp)).1
        have hamp1_τ : a_list[mp1.val]'(by simp [a_list, M_star]) ∈ annTriSet τ_m := by
          simpa [a_list, mp1, M_star] using (hPts t_minus le_rfl (le_of_lt ht_mp)).2.1
        have hbm_τ : b_list[m₀.val]'(by simp [b_list, M_star]) ∈ annTriSet τ_m := by
          simpa [b_list] using (hPts t_plus (le_of_lt ht_mp) le_rfl).1
        have hbmp1_τ : b_list[mp1.val]'(by simp [b_list, M_star]) ∈ annTriSet τ_m := by
          simpa [b_list, mp1, M_star] using (hPts t_plus (le_of_lt ht_mp) le_rfl).2.1
        let S4 : Set R3 := {
          a_list[m₀.val]'(by simp [a_list, M_star]),
          a_list[mp1.val]'(by simp [a_list, M_star]),
          b_list[m₀.val]'(by simp [b_list, M_star]),
          b_list[mp1.val]'(by simp [b_list, M_star])}
        have hS4_sub_τ : S4 ⊆ annTriSet τ_m := by
          intro w hw
          simp only [S4, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
          rcases hw with rfl | rfl | rfl | rfl
          · exact ham_τ
          · exact hamp1_τ
          · exact hbm_τ
          · exact hbmp1_τ
        have hy_S4 : y ∈ convexHull ℝ S4 := by simpa [S4, a_list, b_list, mp1, M_star] using hy_hull
        have hy_τ : y ∈ annTriSet τ_m :=
          convexHull_min hS4_sub_τ (convex_convexHull ℝ _) hy_S4
        have hlen_Lm : L_minus.length = L_star.1.length + 1 := by
          dsimp only [L_minus, a_list]
          rw [List.length_append, List.length_take, List.length_map]
          have := hM_star_ge3; dsimp only [M_star] at this; omega
        have hlen_Lp : L_plus.length = L_star.1.length + 1 := by
          dsimp only [L_plus, b_list]
          rw [List.length_append, List.length_take, List.length_map]
          have := hM_star_ge3; dsimp only [M_star] at this; omega
        have hLm_bdry_eq : annBdryCarrier D_minus = polyChain3D L_minus := hLm_eq_bdry.symm
        have hLp_bdry_eq : annBdryCarrier D_plus = polyChain3D L_plus := hLp_eq_bdry.symm
        have hm0_lt_len : m₀.val < L_star.1.length := m₀.isLt
        have hmp1_lt_len : mp1.val < L_star.1.length := mp1.isLt
        have ham_Dm : a_list[m₀.val]'(by simp [a_list, M_star]) ∈ annSurfCarrier D_minus := by
          apply hBdrySubCarrier D_minus
          rw [hLm_bdry_eq]
          unfold polyChain3D
          refine ⟨⟨m₀.val, by omega⟩, ?_⟩
          have hget : L_minus[m₀.val]'(by omega) =
              a_list[m₀.val]'(by simp [a_list, M_star]) :=
            List.getElem_append_left (by simp [a_list, M_star])
          rw [hget]
          exact left_mem_segment ℝ _ _
        have hamp1_Dm : a_list[mp1.val]'(by simp [a_list, M_star]) ∈ annSurfCarrier D_minus := by
          apply hBdrySubCarrier D_minus
          rw [hLm_bdry_eq]
          unfold polyChain3D
          refine ⟨⟨mp1.val, by omega⟩, ?_⟩
          have hget : L_minus[mp1.val]'(by omega) =
              a_list[mp1.val]'(by simp [a_list, M_star]) :=
            List.getElem_append_left (by simp [a_list, M_star])
          rw [hget]
          exact left_mem_segment ℝ _ _
        have hbm_Dp : b_list[m₀.val]'(by simp [b_list, M_star]) ∈ annSurfCarrier D_plus := by
          apply hBdrySubCarrier D_plus
          rw [hLp_bdry_eq]
          unfold polyChain3D
          refine ⟨⟨m₀.val, by omega⟩, ?_⟩
          have hget : L_plus[m₀.val]'(by omega) =
              b_list[m₀.val]'(by simp [b_list, M_star]) :=
            List.getElem_append_left (by simp [b_list, M_star])
          rw [hget]
          exact left_mem_segment ℝ _ _
        have hbmp1_Dp : b_list[mp1.val]'(by simp [b_list, M_star]) ∈ annSurfCarrier D_plus := by
          apply hBdrySubCarrier D_plus
          rw [hLp_bdry_eq]
          unfold polyChain3D
          refine ⟨⟨mp1.val, by omega⟩, ?_⟩
          have hget : L_plus[mp1.val]'(by omega) =
              b_list[mp1.val]'(by simp [b_list, M_star]) :=
            List.getElem_append_left (by simp [b_list, M_star])
          rw [hget]
          exact left_mem_segment ℝ _ _
        let TargetDom : Set R3 := {u : R3 | u ∈ U_core_dom ∧ |u 2 - t_cut| ≤ ε_trim}
        have hConv_TD : Convex ℝ TargetDom := by
          refine hConv_Ucore_dom.inter ?_
          intro x hx y hy α β hα hβ hαβ
          change |(α • x + β • y) 2 - t_cut| ≤ ε_trim
          change |x 2 - t_cut| ≤ ε_trim at hx
          change |y 2 - t_cut| ≤ ε_trim at hy
          have hx2 := abs_le.mp hx
          have hy2 := abs_le.mp hy
          rw [show t_cut = (α + β) * t_cut from by rw [hαβ, one_mul]]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          rw [show α * x 2 + β * y 2 - (α + β) * t_cut =
            α * (x 2 - t_cut) + β * (y 2 - t_cut) by ring]
          refine abs_le.mpr ⟨?_, ?_⟩
          · calc -ε_trim = (α + β) * (-ε_trim) := by rw [hαβ, one_mul]
              _ = α * (-ε_trim) + β * (-ε_trim) := by ring
              _ ≤ α * (x 2 - t_cut) + β * (y 2 - t_cut) :=
                add_le_add (mul_le_mul_of_nonneg_left hx2.1 hα)
                  (mul_le_mul_of_nonneg_left hy2.1 hβ)
          · calc α * (x 2 - t_cut) + β * (y 2 - t_cut)
              ≤ α * ε_trim + β * ε_trim :=
                add_le_add (mul_le_mul_of_nonneg_left hx2.2 hα)
                  (mul_le_mul_of_nonneg_left hy2.2 hβ)
              _ = (α + β) * ε_trim := by ring
              _ = ε_trim := by rw [hαβ, one_mul]
        have hBm_S4_in_TD : B_m '' S4 ⊆ TargetDom := by
          rintro _ ⟨w, hw, rfl⟩
          have hw_eq : B_m w = Ψ_inv w := (hBm (hS4_sub_τ hw)).symm
          rw [hw_eq]
          have hInDm : ∀ z ∈ annSurfCarrier D_minus, Ψ_inv z ∈ TargetDom := by
            intro z hz
            rcases (hDm_sub hz).1 with ⟨u, hu_U, rfl⟩
            rcases (hDm_sub hz).2 with ⟨u', ⟨hu'_P, hu'_s⟩, hEq⟩
            have hu_eq : u' = u := hInj_Ψ hu'_P (hSub_Ucore_dom_ext hu_U) hEq
            rw [hu_eq] at hu'_P hu'_s
            rw [hLeft_Ψ u hu'_P]
            refine ⟨hu_U, ?_⟩
            rw [hu'_s]; dsimp [t_minus]
            rw [show t_cut - ε_trim - t_cut = -ε_trim by ring, abs_neg, abs_of_pos hε_trim.1]
          have hInDp : ∀ z ∈ annSurfCarrier D_plus, Ψ_inv z ∈ TargetDom := by
            intro z hz
            rcases (hDp_sub hz).1 with ⟨u, hu_U, rfl⟩
            rcases (hDp_sub hz).2 with ⟨u', ⟨hu'_P, hu'_s⟩, hEq⟩
            have hu_eq : u' = u := hInj_Ψ hu'_P (hSub_Ucore_dom_ext hu_U) hEq
            rw [hu_eq] at hu'_P hu'_s
            rw [hLeft_Ψ u hu'_P]
            refine ⟨hu_U, ?_⟩
            rw [hu'_s]; dsimp [t_plus]
            rw [show t_cut + ε_trim - t_cut = ε_trim by ring, abs_of_pos hε_trim.1]
          simp only [S4, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
          rcases hw with rfl | rfl | rfl | rfl
          · exact hInDm _ ham_Dm
          · exact hInDm _ hamp1_Dm
          · exact hInDp _ hbm_Dp
          · exact hInDp _ hbmp1_Dp
        have hBm_y_TD : B_m y ∈ TargetDom := by
          have hmem_im : B_m y ∈ B_m '' convexHull ℝ S4 := ⟨y, hy_S4, rfl⟩
          rw [AffineMap.image_convexHull] at hmem_im
          exact convexHull_min hBm_S4_in_TD hConv_TD hmem_im
        have hinv_y : Ψ_inv y = B_m y := hBm hy_τ
        have hy_ext : y ∈ Ψ '' P_ext := by
          rcases hSub_τ hy_τ with ⟨u, ⟨hu0, hu1, hu2⟩, rfl⟩
          exact ⟨u, hSub_dom_ext ⟨hu0, le_of_lt hu1, by linarith⟩, rfl⟩
        rw [← hinv_y] at hBm_y_TD
        exact ⟨⟨Ψ_inv y, hBm_y_TD.1, hRight_Ψ y hy_ext⟩, hBm_y_TD.2⟩

      have hTmid_Ucore : T_mid ⊆ U_core := fun y hy => (hTmid_Ucore_and_z y hy).1

      
      have hRim_in_K : polyChain3D L_minus ⊆ annSurfCarrier K ∧
          polyChain3D L_plus ⊆ annSurfCarrier K := by
        have hForS : ∀ (s : ℝ), t_minus ≤ s → s ≤ t_plus →
            let pts := L_star.1.map (fun e => spbEdgePt3D Ψ_inv e s)
            polyChain3D (pts ++ pts.take 1) ⊆ annSurfCarrier K := by
          intro s hs_lo hs_hi pts y hy
          unfold polyChain3D at hy
          rcases hy with ⟨i, hy_seg⟩
          have hpts_len : pts.length = M_star := by simp [pts, M_star]
          have h1_le : 1 ≤ pts.length := by omega
          have hL_len : (pts ++ pts.take 1).length = M_star + 1 := by
            rw [List.length_append, List.length_take, hpts_len]
            have := hM_star_ge3; omega
          have hi_lt : i.val < M_star := by have := i.isLt; omega
          let m₀ : Fin M_star := ⟨i.val, hi_lt⟩
          let mp1 : Fin M_star := ⟨(m₀.val + 1) % M_star, Nat.mod_lt _ (Nat.zero_lt_of_lt m₀.isLt)⟩
          obtain ⟨hτ_K0, _, _, hPts⟩ := hStarCycleGeom m₀
          obtain ⟨hpt_m, hpt_mp1, _, _⟩ := hPts s hs_lo hs_hi
          have hget0 : (pts ++ pts.take 1)[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)) =
              spbEdgePt3D Ψ_inv (L_star.1[m₀.val]'m₀.isLt) s := by
            rw [List.getElem_append_left (by rw [hpts_len]; exact hi_lt)]
            simp [pts, m₀]
          have hget1 : (pts ++ pts.take 1)[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt) =
              spbEdgePt3D Ψ_inv (L_star.1[mp1.val]'mp1.isLt) s := by
            by_cases hlt : i.val + 1 < M_star
            · rw [List.getElem_append_left (by rw [hpts_len]; exact hlt)]
              have hmod : (i.val + 1) % M_star = i.val + 1 := Nat.mod_eq_of_lt hlt
              simp [pts, m₀, mp1, hmod]
            · have heq : i.val + 1 = M_star := by omega
              rw [List.getElem_append_right (by rw [hpts_len]; omega)]
              have hmod : (i.val + 1) % M_star = 0 := by rw [heq, Nat.mod_self]
              have hsub0 : i.val + 1 - L_star.1.length = 0 := by dsimp [M_star] at heq; omega
              simp [pts, m₀, mp1, hmod, hsub0]
          rw [hget0, hget1] at hy_seg
          rw [← hK₀_car]
          exact ⟨L_star.2[m₀.val]'(by rw [hLen_Lstar2]; exact m₀.isLt), hτ_K0,
            (convex_convexHull ℝ _).segment_subset hpt_m hpt_mp1 hy_seg⟩
        exact ⟨hForS t_minus le_rfl (le_of_lt ht_mp),
          hForS t_plus (le_of_lt ht_mp) le_rfl⟩

      
      have hArc_in_Krem : ∀ τ ∈ tris_arc, τ ∈ K_rem := by
        intro τ hτ
        have hDisj_star_arc := (hLoops_base L_star hL_star_loops).2.2
        have hτ_not_star : τ ∉ L_star.2 :=
          fun hIn => Set.disjoint_left.mp hDisj_star_arc hIn hτ
        exact hKeep_rem τ (hArc_in_Kc τ hτ) hτ_not_star

      have hΓ_sub_Krem : Γ_arc ⊆ annSurfCarrier K_rem := by
        intro y hy
        rcases hΓ_sub_arc hy with ⟨τ, hτ_arc, hy_τ⟩
        exact ⟨τ, hArc_in_Krem τ hτ_arc, hy_τ⟩

      have hKall_chi_neg4 : annNegTwoChi (K_rem ++ D_minus ++ D_plus) = -4 := by
        rw [hKall_chi, hKc_chi]; norm_num

      obtain ⟨K₁, K₂,
          hK1_ne, hK1_ori, hK1_conn, hK1_chi, hK1_bdry, hΓ_sub_K1,
          _, _, _, _, _,
          hDisj_K1_K2, hUnion_K1_K2, hK1_sub_Kall, hKall_split, hVert_disj_K1_K2⟩ :=
        spb_capped_surgery_component_split_and_zero_chi
          tri_surf_partition_valid_fans_and_chi_add _hGenus hClosedChi
          K_cur K_rem D_minus D_plus T_mid B_bot B_top Γ_arc
          hKc_conn
          ⟨hKall_ori, hKall_chi_neg4, hKall_bdry.trans hKc_bdry⟩
          hDm_ne hDm_pre hDp_ne hDp_pre
          hComp_Tmid.isClosed hTmid_sub_Kc hKrem_sub_Kc hKc_sub_rem_Tmid
          hRem_Tmid_caps hTmid_Dm_ne
          hClosed_Bbot hClosed_Btop hNe_Bbot hNe_Btop hPre_Bbot hPre_Btop hDisj_B
          hPre_Γ hΓ_sub_Krem hΓ_meets_Bbot hΓ_meets_Btop

      
      let rem_erased : List (Fin loops.length) := rem_idxs.erase i_star
      let rem_idxs' : List (Fin loops.length) :=
        rem_erased.filter (fun i_l =>
          @decide (∀ τ ∈ (loops[i_l.val]'i_l.isLt).2, τ ∈ K₁) (Classical.propDecidable _))
      let D_disc' : Set R3 := D_disc ∪ annSurfCarrier K₂
      let cap_minus : CapTy := (idx.1, idx.2, annSurfCarrier D_minus, L_minus)
      let cap_plus : CapTy := (idx.1, idx.2, annSurfCarrier D_plus, L_plus)
      let cand_caps : List (ℝ × CapTy) := caps_cur ++ [(t_minus, cap_minus), (t_plus, cap_plus)]
      let caps_cur' : List (ℝ × CapTy) :=
        cand_caps.filter (fun hc =>
          @decide ((hc.2.2.2.1 ∩ annSurfCarrier K₁).Nonempty) (Classical.propDecidable _))

      have hLen_lt : rem_idxs'.length < n := by
        have herase_len : rem_erased.length + 1 = rem_idxs.length :=
          List.length_erase_add_one hi_star_mem
        have hfilt_le : rem_idxs'.length ≤ rem_erased.length := List.length_filter_le _ _
        omega

      have hRem'_nodup : rem_idxs'.Nodup :=
        (hRem_nodup.erase i_star).filter _

      
      have hKall_car_sub :
          annSurfCarrier (K_rem ++ D_minus ++ D_plus) ⊆
            annSurfCarrier K_rem ∪ annSurfCarrier D_minus ∪ annSurfCarrier D_plus := by
        rintro y ⟨t, ht, hy⟩
        rcases List.mem_append.mp ht with ht_rdm | ht_dp
        · rcases List.mem_append.mp ht_rdm with ht_r | ht_dm
          · exact Or.inl (Or.inl ⟨t, ht_r, hy⟩)
          · exact Or.inl (Or.inr ⟨t, ht_dm, hy⟩)
        · exact Or.inr ⟨t, ht_dp, hy⟩

      have hK1_sub_KU : annSurfCarrier K₁ ⊆ annSurfCarrier K ∪ U_core := by
        intro y ⟨t, ht_K1, hy_t⟩
        rcases hKall_car_sub ⟨t, hK1_sub_Kall t ht_K1, hy_t⟩ with (hy_rem | hy_dm) | hy_dp
        · exact hKc_sub (hKrem_sub_Kc hy_rem)
        · exact Or.inr (hDm_sub hy_dm).1
        · exact Or.inr (hDp_sub hy_dp).1

      
      have hArc_in_K1 : ∀ τ ∈ tris_arc, τ ∈ K₁ := by
        intro τ hτ
        have hτ_all : τ ∈ K_rem ++ D_minus ++ D_plus :=
          List.mem_append_left _ (List.mem_append_left _ (hArc_in_Krem τ hτ))
        rcases hKall_split τ hτ_all with h1 | h2
        · exact h1
        · exfalso
          rcases (hTris_arc_mem τ hτ).2 with ⟨z, hz_τ, hz_Δ⟩
          have hz_Γ : z ∈ Γ_arc := by
            rw [hΓ_eq_inter]
            exact ⟨⟨τ, hτ, hz_τ⟩, hz_Δ⟩
          exact Set.disjoint_left.mp hDisj_K1_K2 (hΓ_sub_K1 hz_Γ) ⟨τ, h2, hz_τ⟩

      
      have hLoopSameComp : ∀ i_l ∈ rem_erased,
          (∃ σ ∈ (loops[i_l.val]'i_l.isLt).2, σ ∈ K₁) →
          ∀ τ ∈ (loops[i_l.val]'i_l.isLt).2, τ ∈ K₁ := by
        intro i_l hi_er ⟨σ, hσ_L, hσ_K1⟩
        have ⟨hi_ne_star, hi_rem⟩ := (List.Nodup.mem_erase_iff hRem_nodup).mp hi_er
        let L := loops[i_l.val]'i_l.isLt
        have hCyc_L := hRem_cyc i_l hi_rem
        let M_L := L.1.length
        have hM_L_pos : 0 < M_L := by dsimp [M_L, L]; have := hCyc_L.1; omega
        have hLen_L2 : L.2.length = M_L := hCyc_L.2.1
        have hDisj_L_star : Disjoint {t | t ∈ L.2} {t | t ∈ L_star.2} :=
          hLoops_tri_disj i_l i_star hi_ne_star
        have hAll_in_Kall : ∀ t ∈ L.2, t ∈ K_rem ++ D_minus ++ D_plus := by
          intro t ht_L
          have ht_Kc : t ∈ K_cur := (hCyc_L.2.2.2.2.1 t ht_L).1
          have ht_not_star : t ∉ L_star.2 :=
            fun hIn => Set.disjoint_left.mp hDisj_L_star ht_L hIn
          exact List.mem_append_left _ (List.mem_append_left _ (hKeep_rem t ht_Kc ht_not_star))
        rcases List.mem_iff_getElem.mp hσ_L with ⟨m₀, hm₀_lt, rfl⟩
        have hm₀_M : m₀ < M_L := by rw [← hLen_L2]; exact hm₀_lt
        have hWalk : ∀ r : ℕ, L.2[(m₀ + r) % M_L]'(by rw [hLen_L2]; exact Nat.mod_lt _ hM_L_pos) ∈ K₁ := by
          intro r
          induction r with
          | zero =>
            have hmod : (m₀ + 0) % M_L = m₀ := by rw [Nat.add_zero, Nat.mod_eq_of_lt hm₀_M]
            dsimp only [L]
            simp only [hmod]
            exact hσ_K1
          | succ r ihr =>
            let m_cur : Fin M_L := ⟨(m₀ + r) % M_L, Nat.mod_lt _ hM_L_pos⟩
            let mp1 : Fin M_L := ⟨(m_cur.val + 1) % M_L, Nat.mod_lt _ hM_L_pos⟩
            have hmp1_eq : (m₀ + (r + 1)) % M_L = mp1.val := by
              dsimp [mp1, m_cur]
              rw [← Nat.add_assoc, ← Nat.mod_add_mod]
            let τ_cur := L.2[m_cur.val]'(by rw [hLen_L2]; exact m_cur.isLt)
            let τ_nxt := L.2[mp1.val]'(by rw [hLen_L2]; exact mp1.isLt)
            have hτ_cur_K1 : τ_cur ∈ K₁ := ihr
            have hτ_nxt_Kall : τ_nxt ∈ K_rem ++ D_minus ++ D_plus :=
              hAll_in_Kall τ_nxt (List.getElem_mem _)
            rcases hKall_split τ_nxt hτ_nxt_Kall with hNxt1 | hNxt2
            · simpa [hmp1_eq, τ_nxt] using hNxt1
            · exfalso
              obtain ⟨_, _, _, _, hcases_cur, _⟩ :=
                hCyc_L.2.2.2.2.2 m_cur (by rw [hLen_L2]; exact m_cur.isLt)
              obtain ⟨_, _, _, _, hcases_nxt, _⟩ :=
                hCyc_L.2.2.2.2.2 mp1 (by rw [hLen_L2]; exact mp1.isLt)
              let v_sh : R3 := (L.1[mp1.val]'mp1.isLt).1
              have hv_cur : v_sh ∈ spbTriVertSet τ_cur := by
                dsimp only [τ_cur, L]
                rcases hcases_cur with ⟨heq1, hEq | hEq | hEq⟩ | ⟨_, hEq | hEq | hEq⟩
                · rw [hEq]; simp [v_sh, L, M_L, mp1, spbTriVertSet, heq1.symm]
                · rw [hEq]; simp [v_sh, L, M_L, mp1, spbTriVertSet, heq1.symm]
                · rw [hEq]; simp [v_sh, L, M_L, mp1, spbTriVertSet, heq1.symm]
                · rw [hEq]; simp [v_sh, L, M_L, mp1, spbTriVertSet]
                · rw [hEq]; simp [v_sh, L, M_L, mp1, spbTriVertSet]
                · rw [hEq]; simp [v_sh, L, M_L, mp1, spbTriVertSet]
              have hv_nxt : v_sh ∈ spbTriVertSet τ_nxt := by
                dsimp only [τ_nxt, L]
                rcases hcases_nxt with ⟨_, hEq | hEq | hEq⟩ | ⟨_, hEq | hEq | hEq⟩ <;>
                  (rw [hEq]; simp [v_sh, L, mp1, spbTriVertSet])
              exact Set.disjoint_left.mp (hVert_disj_K1_K2 τ_cur hτ_cur_K1 τ_nxt hNxt2)
                hv_cur hv_nxt
        intro τ hτ_L
        rcases List.mem_iff_getElem.mp hτ_L with ⟨m₁, hm₁_lt, rfl⟩
        have hm₁_M : m₁ < M_L := by rw [← hLen_L2]; exact hm₁_lt
        let r : ℕ := m₁ + M_L - m₀
        have hsum : m₀ + r = m₁ + M_L := by dsimp [r]; omega
        have hmod : (m₀ + r) % M_L = m₁ := by
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hm₁_M]
        simpa [hmod] using hWalk r

      
      have hRem'_cyc : ∀ i_l ∈ rem_idxs',
          spbIsSignPlusCycle K₁ Ψ_inv (t_cut - ε_trim) (t_cut + ε_trim)
            (loops[i_l.val]'i_l.isLt).1 (loops[i_l.val]'i_l.isLt).2 := by
        intro i_l hi_l'
        have ⟨hi_er, hDec⟩ := List.mem_filter.mp hi_l'
        have hAll_K1 : ∀ τ ∈ (loops[i_l.val]'i_l.isLt).2, τ ∈ K₁ :=
          (@decide_eq_true_iff _ (Classical.propDecidable _)).mp hDec
        have hi_rem : i_l ∈ rem_idxs := List.mem_of_mem_erase hi_er
        let L := loops[i_l.val]'i_l.isLt
        obtain ⟨hM3, hLenM, hUpNd, hTrNd, hTrOld, hStepOld⟩ := hRem_cyc i_l hi_rem
        refine ⟨hM3, hLenM, hUpNd, hTrNd, ?_, ?_⟩
        · intro τ hτ
          exact ⟨hAll_K1 τ hτ, (hTrOld τ hτ).2⟩
        · intro m₀ hm₀
          let M_L := L.1.length
          have hM_L_ge3 : 3 ≤ M_L := hM3
          have hm0_lt_ML : m₀.val < M_L := m₀.isLt
          let mp1 : Fin M_L := ⟨(m₀.val + 1) % M_L, Nat.mod_lt _ (Nat.zero_lt_of_lt hm0_lt_ML)⟩
          let mm1 : Fin M_L := ⟨(m₀.val + M_L - 1) % M_L, Nat.mod_lt _ (Nat.zero_lt_of_lt hm0_lt_ML)⟩
          have hmm1_nxt : (mm1.val + 1) % M_L = m₀.val := by
            dsimp [mm1]
            by_cases hm0_z : m₀.val = 0
            · rw [hm0_z, Nat.zero_add, Nat.mod_eq_of_lt (by omega : M_L - 1 < M_L),
                show M_L - 1 + 1 = M_L by omega, Nat.mod_self]
            · have h1 : m₀.val + M_L - 1 = (m₀.val - 1) + M_L := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : m₀.val - 1 < M_L),
                show m₀.val - 1 + 1 = m₀.val by omega, Nat.mod_eq_of_lt hm0_lt_ML]
          obtain ⟨hlo_m, hhi_m, _, _, hcases_m, hnot_m⟩ := hStepOld m₀ hm₀
          obtain ⟨_, _, _, _, hcases_mm1, _⟩ := hStepOld mm1 (by rw [hLenM]; exact mm1.isLt)
          let e_m := L.1[m₀.val]'m₀.isLt
          let τ_m := L.2[m₀.val]'hm₀
          let τ_mm1 := L.2[mm1.val]'(by rw [hLenM]; exact mm1.isLt)
          have hDir_up : (e_m.1, e_m.2) ∈ annDirEdges K₁ := by
            refine List.mem_flatMap.mpr ⟨τ_m, hAll_K1 τ_m (List.getElem_mem hm₀), ?_⟩
            dsimp only [τ_m, L]
            rcases hcases_m with ⟨_, hEq | hEq | hEq⟩ | ⟨_, hEq | hEq | hEq⟩ <;>
              (rw [hEq]; simp [e_m, L])
          have hDir_dn : (e_m.2, e_m.1) ∈ annDirEdges K₁ := by
            refine List.mem_flatMap.mpr ⟨τ_mm1, hAll_K1 τ_mm1 (List.getElem_mem _), ?_⟩
            dsimp only [τ_mm1, e_m, L]
            have hmp_mm1 : (⟨(mm1.val + 1) % M_L, Nat.mod_lt _ (Nat.zero_lt_of_lt mm1.isLt)⟩ :
                Fin M_L) = m₀ := Fin.ext hmm1_nxt
            rcases hcases_mm1 with ⟨heq1, hEq | hEq | hEq⟩ | ⟨heq2, hEq | hEq | hEq⟩
            · rw [hmp_mm1] at heq1 hEq; rw [hEq]; simp [heq1]
            · rw [hmp_mm1] at heq1 hEq; rw [hEq]; simp [heq1]
            · rw [hmp_mm1] at heq1 hEq; rw [hEq]; simp [heq1]
            · rw [hmp_mm1] at heq2 hEq; rw [hEq]; simp [heq2]
            · rw [hmp_mm1] at heq2 hEq; rw [hEq]; simp [heq2]
            · rw [hmp_mm1] at heq2 hEq; rw [hEq]; simp [heq2]
          have hNotBdry1 : (e_m.1, e_m.2) ∉ annBdryEdges K₁ := by
            intro hB
            have hDecB := (List.mem_filter.mp hB).2
            exact ((@decide_eq_true_iff _ (Classical.propDecidable _)).mp hDecB) hDir_dn
          have hNotBdry2 : (e_m.2, e_m.1) ∉ annBdryEdges K₁ := by
            intro hB
            have hDecB := (List.mem_filter.mp hB).2
            exact ((@decide_eq_true_iff _ (Classical.propDecidable _)).mp hDecB) hDir_up
          refine ⟨by linarith, by linarith, hNotBdry1, hNotBdry2, hcases_m, ?_⟩
          intro t ht_K1 ht_not_L hSub_vt
          have he1_t : e_m.1 ∈ annTriSet t := subset_convexHull ℝ _ (hSub_vt (by simp [e_m, L]))
          have he2_t : e_m.2 ∈ annTriSet t := subset_convexHull ℝ _ (hSub_vt (by simp [e_m, L]))
          have ht_Kall := hK1_sub_Kall t ht_K1
          rcases List.mem_append.mp ht_Kall with ht_rdm | ht_dp
          · rcases List.mem_append.mp ht_rdm with ht_rem | ht_dm
            · by_cases hOld : ∃ t₀ ∈ K_cur, t₀ ∉ L_star.2 ∧ t = t₀
              · rcases hOld with ⟨t₀, ht₀_Kc, _, rfl⟩
                exact hnot_m t ht₀_Kc ht_not_L hSub_vt
              · push_neg at hOld
                rcases hNew_rem_sides t ht_rem hOld with hLe_tm | hGe_tp
                · have hle := hLe_tm e_m.2 he2_t
                  dsimp [t_minus] at hle; linarith
                · have hge := hGe_tp e_m.1 he1_t
                  dsimp [t_plus] at hge; linarith
            · have hz_eq := hDm_z e_m.1 ⟨t, ht_dm, he1_t⟩
              dsimp [t_minus] at hz_eq; linarith
          · have hz_eq := hDp_z e_m.1 ⟨t, ht_dp, he1_t⟩
            dsimp [t_plus] at hz_eq; linarith

      
      have hSlab_pure' : ∀ σ ∈ K₁,
          (∃ y ∈ annTriSet σ ∩ (Ψ '' P_ext), |(Ψ_inv y) 2 - t_cut| < ε_trim) →
          σ ∈ tris_arc ∨ ∃ i_l ∈ rem_idxs', σ ∈ (loops[i_l.val]'i_l.isLt).2 := by
        rintro σ hσ_K1 ⟨y, ⟨hy_σ, hy_P⟩, hy_lt⟩
        rcases List.mem_append.mp (hK1_sub_Kall σ hσ_K1) with hσ_rdm | hσ_dp
        · rcases List.mem_append.mp hσ_rdm with hσ_rem | hσ_dm
          · by_cases hOld : ∃ t₀ ∈ K_cur, t₀ ∉ L_star.2 ∧ σ = t₀
            · rcases hOld with ⟨t₀, ht₀_Kc, ht₀_not_star, rfl⟩
              have hy_lt_prev : |(Ψ_inv y) 2 - t_cut| < ε_prev :=
                lt_trans hy_lt hε_trim_lt_prev
              rcases hSlab_pure σ ht₀_Kc ⟨y, ⟨hy_σ, hy_P⟩, hy_lt_prev⟩ with
                  hσ_arc | ⟨i_l, hi_rem, hσ_il⟩
              · exact Or.inl hσ_arc
              · right
                have hi_ne_star : i_l ≠ i_star := fun hEq => by subst hEq; exact ht₀_not_star hσ_il
                have hi_er : i_l ∈ rem_erased :=
                  (List.Nodup.mem_erase_iff hRem_nodup).mpr ⟨hi_ne_star, hi_rem⟩
                have hAll_il := hLoopSameComp i_l hi_er ⟨σ, hσ_il, hσ_K1⟩
                exact ⟨i_l, List.mem_filter.mpr
                  ⟨hi_er, (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr hAll_il⟩, hσ_il⟩
            · exfalso
              push_neg at hOld
              rcases hNew_rem_sides σ hσ_rem hOld with hLe_tm | hGe_tp
              · have hle := hLe_tm y hy_σ
                dsimp [t_minus] at hle
                linarith [(abs_lt.mp hy_lt).1]
              · have hge := hGe_tp y hy_σ
                dsimp [t_plus] at hge
                linarith [(abs_lt.mp hy_lt).2]
          · exfalso
            have hz_eq := hDm_z y ⟨σ, hσ_dm, hy_σ⟩
            rw [hz_eq, show t_minus - t_cut = -ε_trim by dsimp [t_minus]; ring,
              abs_neg, abs_of_pos hε_trim.1] at hy_lt
            exact lt_irrefl _ hy_lt
        · exfalso
          have hz_eq := hDp_z y ⟨σ, hσ_dp, hy_σ⟩
          rw [hz_eq, show t_plus - t_cut = ε_trim by dsimp [t_plus]; ring,
            abs_of_pos hε_trim.1] at hy_lt
          exact lt_irrefl _ hy_lt

      
      have hClosed_D' : IsClosed D_disc' := hClosed_D.union (hClosedCarrier K₂)
      have hDisj_K1_D' : Disjoint (annSurfCarrier K₁ \ U_core) (D_disc' \ U_core) := by
        rw [Set.disjoint_left]
        rintro y ⟨⟨t, ht_K1, hy_t⟩, hy_notU⟩ ⟨hy_D', _⟩
        have hy_Kc : y ∈ annSurfCarrier K_cur := by
          rcases hKall_car_sub ⟨t, hK1_sub_Kall t ht_K1, hy_t⟩ with (hy_rem | hy_dm) | hy_dp
          · exact hKrem_sub_Kc hy_rem
          · exact False.elim (hy_notU (hDm_sub hy_dm).1)
          · exact False.elim (hy_notU (hDp_sub hy_dp).1)
        rcases hy_D' with hy_D | hy_K2
        · exact Set.disjoint_left.mp hDisj_Kc_D ⟨hy_Kc, hy_notU⟩ ⟨hy_D, hy_notU⟩
        · exact Set.disjoint_left.mp hDisj_K1_K2 ⟨t, ht_K1, hy_t⟩ hy_K2

      have hCov_K_D' : (annSurfCarrier K \ U_core) ⊆ annSurfCarrier K₁ ∪ D_disc' := by
        rintro y ⟨hy_K, hy_notU⟩
        rcases hCov_K_D ⟨hy_K, hy_notU⟩ with hy_Kc | hy_D
        · rcases hKc_sub_rem_Tmid hy_Kc with hy_rem | hy_Tmid
          · have hy_all : y ∈ annSurfCarrier (K_rem ++ D_minus ++ D_plus) := by
              rcases hy_rem with ⟨t, ht, hy_t⟩
              exact ⟨t, List.mem_append_left _ (List.mem_append_left _ ht), hy_t⟩
            rw [← hUnion_K1_K2] at hy_all
            rcases hy_all with hy_K1 | hy_K2
            · exact Or.inl hy_K1
            · exact Or.inr (Or.inr hy_K2)
          · exact False.elim (hy_notU (hTmid_Ucore hy_Tmid))
        · exact Or.inr (Or.inl hy_D)

      
      have hCand_nodup : (cand_caps.map Prod.fst).Nodup := by
        dsimp only [cand_caps]
        rw [List.map_append, List.nodup_append]
        refine ⟨hCaps_nodup, ?_, ?_⟩
        · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton,
            List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self, and_true]
          exact ne_of_lt ht_mp
        · intro h_old hh_old h_new hh_new
          rcases List.mem_map.mp hh_old with ⟨hc_old, hmem_old, rfl⟩
          have hge_prev := (hCaps_props hc_old hmem_old).1
          simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hh_new
          rcases hh_new with rfl | rfl <;> intro hEq
          · rw [hEq, show t_minus - t_cut = -ε_trim by dsimp [t_minus]; ring,
              abs_neg, abs_of_pos hε_trim.1] at hge_prev
            linarith
          · rw [hEq, show t_plus - t_cut = ε_trim by dsimp [t_plus]; ring,
              abs_of_pos hε_trim.1] at hge_prev
            linarith

      have hCaps'_nodup : (caps_cur'.map Prod.fst).Nodup := by
        have hSub : (caps_cur'.map Prod.fst).Sublist (cand_caps.map Prod.fst) :=
          List.Sublist.map Prod.fst List.filter_sublist
        exact hCand_nodup.sublist hSub

      have hCaps'_props : ∀ hc ∈ caps_cur',
          ε_trim ≤ |hc.1 - t_cut| ∧
          hc.2.2.2.1 ⊆ U_core ∩ (Ψ '' {u : R3 | u ∈ P_ext ∧ u 2 = hc.1}) ∧
          hc.2.1 = idx.1 ∧ hc.2.2.1 = idx.2 ∧
          pbIsValidCapOn m (annSurfCarrier K₁) (annSurfCarrier K) Δ_set hc.2 := by
        intro hc hhc'
        obtain ⟨hhc_cand, hDec_ne⟩ := List.mem_filter.mp hhc'
        have hNe_K1 : (hc.2.2.2.1 ∩ annSurfCarrier K₁).Nonempty :=
          (@decide_eq_true_iff _ (Classical.propDecidable _)).mp hDec_ne
        rcases List.mem_append.mp hhc_cand with hhc_old | hhc_new
        · 
          obtain ⟨hge_prev, hSub_U, hc1, hc2,
              ⟨hL2, hComp_D, hPre_D, hRim_D, hD_sub_Kc, hCl_Kc_U, hDisj_D_Δ, hRim_K⟩⟩ :=
            hCaps_props hc hhc_old
          have hDisj_D_Tmid : Disjoint hc.2.2.2.1 T_mid := by
            rw [Set.disjoint_left]
            intro y hy_D hy_T
            rcases (hSub_U hy_D).2 with ⟨u, ⟨hu_P, hu_2⟩, rfl⟩
            have hz_T := (hTmid_Ucore_and_z (Ψ u) hy_T).2
            rw [hLeft_Ψ u hu_P, hu_2] at hz_T
            linarith
          have hD_sub_Kall : hc.2.2.2.1 ⊆ annSurfCarrier K₁ ∪ annSurfCarrier K₂ := by
            rw [hUnion_K1_K2]
            intro y hy_D
            rcases hKc_sub_rem_Tmid (hD_sub_Kc hy_D) with ⟨t, ht_rem, hy_t⟩ | hy_T
            · exact ⟨t, List.mem_append_left _ (List.mem_append_left _ ht_rem), hy_t⟩
            · exact False.elim (Set.disjoint_left.mp hDisj_D_Tmid hy_D hy_T)
          have hD_sub_K1 : hc.2.2.2.1 ⊆ annSurfCarrier K₁ :=
            hClosedDichot hPre_D (hClosedCarrier K₁) (hClosedCarrier K₂)
              hDisj_K1_K2 hD_sub_Kall hNe_K1
          have hDisj_D_DmDp :
              Disjoint hc.2.2.2.1 (annSurfCarrier D_minus ∪ annSurfCarrier D_plus) := by
            rw [Set.disjoint_left]
            intro y hy_D hy_m_p
            rcases (hSub_U hy_D).2 with ⟨u, ⟨hu_P, hu_2⟩, rfl⟩
            have hinv_u : (Ψ_inv (Ψ u)) 2 = hc.1 := by rw [hLeft_Ψ u hu_P, hu_2]
            rcases hy_m_p with hy_m | hy_p
            · have hz_m := hDm_z (Ψ u) hy_m
              rw [hinv_u] at hz_m
              rw [hz_m, show t_minus - t_cut = -ε_trim by dsimp [t_minus]; ring,
                abs_neg, abs_of_pos hε_trim.1] at hge_prev
              linarith
            · have hz_p := hDp_z (Ψ u) hy_p
              rw [hinv_u] at hz_p
              rw [hz_p, show t_plus - t_cut = ε_trim by dsimp [t_plus]; ring,
                abs_of_pos hε_trim.1] at hge_prev
              linarith
          have hCl_K1_U : IsClosed (annSurfCarrier K₁ \ (hc.2.2.2.1 \ polyChain3D hc.2.2.2.2)) := by
            let U_c := hc.2.2.2.1 \ polyChain3D hc.2.2.2.2
            have hEqSet : annSurfCarrier K₁ \ U_c =
                annSurfCarrier K₁ ∩
                  ((annSurfCarrier K_cur \ U_c) ∪ annSurfCarrier D_minus ∪ annSurfCarrier D_plus) := by
              ext y
              simp only [Set.mem_diff, Set.mem_inter_iff, Set.mem_union]
              constructor
              · rintro ⟨⟨t, ht_K1, hy_t⟩, hy_notU⟩
                refine ⟨⟨t, ht_K1, hy_t⟩, ?_⟩
                rcases hKall_car_sub ⟨t, hK1_sub_Kall t ht_K1, hy_t⟩ with (hy_rem | hy_dm) | hy_dp
                · exact Or.inl (Or.inl ⟨hKrem_sub_Kc hy_rem, hy_notU⟩)
                · exact Or.inl (Or.inr hy_dm)
                · exact Or.inr hy_dp
              · rintro ⟨hy_K1, (hy_Kc_U | hy_dm) | hy_dp⟩
                · exact ⟨hy_K1, hy_Kc_U.2⟩
                · exact ⟨hy_K1, fun hy_Uc =>
                    Set.disjoint_left.mp hDisj_D_DmDp hy_Uc.1 (Or.inl hy_dm)⟩
                · exact ⟨hy_K1, fun hy_Uc =>
                    Set.disjoint_left.mp hDisj_D_DmDp hy_Uc.1 (Or.inr hy_dp)⟩
            rw [hEqSet]
            exact (hClosedCarrier K₁).inter
              ((hCl_Kc_U.union (hClosedCarrier D_minus)).union (hClosedCarrier D_plus))
          exact ⟨le_trans (le_of_lt hε_trim_lt_prev) hge_prev, hSub_U, hc1, hc2,
            ⟨hL2, hComp_D, hPre_D, hRim_D, hD_sub_K1, hCl_K1_U, hDisj_D_Δ, hRim_K⟩⟩
        · 
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hhc_new
          rcases hhc_new with rfl | rfl
          · 
            have hLm_len : 2 ≤ L_minus.length := by
              have ha_len : a_list.length = M_star := by simp [a_list, M_star]
              have h1 : 1 ≤ a_list.length := by omega
              simp [L_minus, ha_len, Nat.min_eq_left h1]; omega
            have hDm_sub_Kall : annSurfCarrier D_minus ⊆ annSurfCarrier K₁ ∪ annSurfCarrier K₂ := by
              rw [hUnion_K1_K2]
              rintro y ⟨t, ht, hy⟩
              exact ⟨t, List.mem_append_left _ (List.mem_append_right _ ht), hy⟩
            have hDm_sub_K1 : annSurfCarrier D_minus ⊆ annSurfCarrier K₁ :=
              hClosedDichot hDm_pre (hClosedCarrier K₁) (hClosedCarrier K₂)
                hDisj_K1_K2 hDm_sub_Kall hNe_K1
            have hCl_K1_Um :
                IsClosed (annSurfCarrier K₁ \ (annSurfCarrier D_minus \ polyChain3D L_minus)) := by
              let U_m := annSurfCarrier D_minus \ polyChain3D L_minus
              have hSub_K1_all : annSurfCarrier K₁ ⊆ annSurfCarrier (K_rem ++ D_minus ++ D_plus) := by
                rw [← hUnion_K1_K2]; exact Set.subset_union_left
              have hEq : annSurfCarrier K₁ \ U_m =
                  annSurfCarrier K₁ ∩ (annSurfCarrier (K_rem ++ D_minus ++ D_plus) \ U_m) := by
                ext y
                simp only [Set.mem_diff, Set.mem_inter_iff]
                exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hSub_K1_all h1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
              rw [hEq, hCap_comp_m]
              exact (hClosedCarrier K₁).inter (hClosedCarrier (K_rem ++ D_plus))
            have hDisj_Dm_Δ : Disjoint (annSurfCarrier D_minus) Δ_set := by
              rw [Set.disjoint_left]
              rintro y hy_Dm ⟨⟨q₁, q₂⟩, ⟨hq₁, hq₂⟩, hEq⟩
              let u : R3 := lift_s t_cut (q₁, q₂)
              have hu_ext : u ∈ P_ext := by
                apply hSub_dom_ext
                refine ⟨?_, ?_, ?_⟩
                · rw [hMkR3_0]; exact abs_le.mpr hq₁
                · rw [hMkR3_1]; exact abs_le.mpr hq₂
                · rw [hMkR3_2]; exact abs_le.mpr ⟨by linarith [ht_cut.1], by linarith [ht_cut.2]⟩
              have hz1 := hDm_z y hy_Dm
              rw [← hEq, hLeft_Ψ u hu_ext, hMkR3_2] at hz1
              dsimp [t_minus] at hz1
              linarith [hε_trim.1]
            have hRim_m_sub_Dm : polyChain3D L_minus ⊆ annSurfCarrier D_minus := by
              rw [hLm_eq_bdry]; exact hBdrySubCarrier D_minus
            refine ⟨by rw [show t_minus - t_cut = -ε_trim by dsimp [t_minus]; ring,
                abs_neg, abs_of_pos hε_trim.1],
              hDm_sub, rfl, rfl,
              ⟨hLm_len, hCompCarrier D_minus, hDm_pre, hRim_m_sub_Dm, hDm_sub_K1,
                hCl_K1_Um, hDisj_Dm_Δ, fun y hy =>
                  ⟨hRim_in_K.1 hy, Set.disjoint_left.mp hDisj_Dm_Δ (hRim_m_sub_Dm hy)⟩⟩⟩
          · 
            have hLp_len : 2 ≤ L_plus.length := by
              have hb_len : b_list.length = M_star := by simp [b_list, M_star]
              have h1 : 1 ≤ b_list.length := by omega
              simp [L_plus, hb_len, Nat.min_eq_left h1]; omega
            have hDp_sub_Kall : annSurfCarrier D_plus ⊆ annSurfCarrier K₁ ∪ annSurfCarrier K₂ := by
              rw [hUnion_K1_K2]
              rintro y ⟨t, ht, hy⟩
              exact ⟨t, List.mem_append_right _ ht, hy⟩
            have hDp_sub_K1 : annSurfCarrier D_plus ⊆ annSurfCarrier K₁ :=
              hClosedDichot hDp_pre (hClosedCarrier K₁) (hClosedCarrier K₂)
                hDisj_K1_K2 hDp_sub_Kall hNe_K1
            have hCl_K1_Up :
                IsClosed (annSurfCarrier K₁ \ (annSurfCarrier D_plus \ polyChain3D L_plus)) := by
              let U_p := annSurfCarrier D_plus \ polyChain3D L_plus
              have hSub_K1_all : annSurfCarrier K₁ ⊆ annSurfCarrier (K_rem ++ D_minus ++ D_plus) := by
                rw [← hUnion_K1_K2]; exact Set.subset_union_left
              have hEq : annSurfCarrier K₁ \ U_p =
                  annSurfCarrier K₁ ∩ (annSurfCarrier (K_rem ++ D_minus ++ D_plus) \ U_p) := by
                ext y
                simp only [Set.mem_diff, Set.mem_inter_iff]
                exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hSub_K1_all h1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
              rw [hEq, hCap_comp_p]
              exact (hClosedCarrier K₁).inter (hClosedCarrier (K_rem ++ D_minus))
            have hDisj_Dp_Δ : Disjoint (annSurfCarrier D_plus) Δ_set := by
              rw [Set.disjoint_left]
              rintro y hy_Dp ⟨⟨q₁, q₂⟩, ⟨hq₁, hq₂⟩, hEq⟩
              let u : R3 := lift_s t_cut (q₁, q₂)
              have hu_ext : u ∈ P_ext := by
                apply hSub_dom_ext
                refine ⟨?_, ?_, ?_⟩
                · rw [hMkR3_0]; exact abs_le.mpr hq₁
                · rw [hMkR3_1]; exact abs_le.mpr hq₂
                · rw [hMkR3_2]; exact abs_le.mpr ⟨by linarith [ht_cut.1], by linarith [ht_cut.2]⟩
              have hz1 := hDp_z y hy_Dp
              rw [← hEq, hLeft_Ψ u hu_ext, hMkR3_2] at hz1
              dsimp [t_plus] at hz1
              linarith [hε_trim.1]
            have hRim_p_sub_Dp : polyChain3D L_plus ⊆ annSurfCarrier D_plus := by
              rw [hLp_eq_bdry]; exact hBdrySubCarrier D_plus
            refine ⟨by rw [show t_plus - t_cut = ε_trim by dsimp [t_plus]; ring,
                abs_of_pos hε_trim.1],
              hDp_sub, rfl, rfl,
              ⟨hLp_len, hCompCarrier D_plus, hDp_pre, hRim_p_sub_Dp, hDp_sub_K1,
                hCl_K1_Up, hDisj_Dp_Δ, fun y hy =>
                  ⟨hRim_in_K.2 hy, Set.disjoint_left.mp hDisj_Dp_Δ (hRim_p_sub_Dp hy)⟩⟩⟩

      have hCaps'_out :
          (annSurfCarrier K₁ \ ⋃ hc ∈ caps_cur', (hc.2.2.2.1 \ polyChain3D hc.2.2.2.2)) ⊆
            annSurfCarrier K := by
        rintro y ⟨hy_K1, hy_not_cur'⟩
        rcases hy_K1 with ⟨t, ht_K1, hy_t⟩
        have hy_K1_set : y ∈ annSurfCarrier K₁ := ⟨t, ht_K1, hy_t⟩
        rcases hKall_car_sub ⟨t, hK1_sub_Kall t ht_K1, hy_t⟩ with (hy_rem | hy_dm) | hy_dp
        · refine hCaps_out ⟨hKrem_sub_Kc hy_rem, ?_⟩
          rw [Set.mem_iUnion₂]
          rintro ⟨hc_old, hmem_old, hy_Uc⟩
          have hc_in_cur' : hc_old ∈ caps_cur' := by
            refine List.mem_filter.mpr ⟨List.mem_append_left _ hmem_old, ?_⟩
            exact (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr ⟨y, hy_Uc.1, hy_K1_set⟩
          exact hy_not_cur' (Set.mem_iUnion₂.mpr ⟨hc_old, hc_in_cur', hy_Uc⟩)
        · by_cases hy_Lm : y ∈ polyChain3D L_minus
          · exact hRim_in_K.1 hy_Lm
          · exfalso
            have hc_m_in : (t_minus, cap_minus) ∈ caps_cur' := by
              refine List.mem_filter.mpr ⟨List.mem_append_right _ (by simp), ?_⟩
              exact (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr ⟨y, hy_dm, hy_K1_set⟩
            exact hy_not_cur' (Set.mem_iUnion₂.mpr ⟨(t_minus, cap_minus), hc_m_in, ⟨hy_dm, hy_Lm⟩⟩)
        · by_cases hy_Lp : y ∈ polyChain3D L_plus
          · exact hRim_in_K.2 hy_Lp
          · exfalso
            have hc_p_in : (t_plus, cap_plus) ∈ caps_cur' := by
              refine List.mem_filter.mpr ⟨List.mem_append_right _ (by simp), ?_⟩
              exact (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr ⟨y, hy_dp, hy_K1_set⟩
            exact hy_not_cur' (Set.mem_iUnion₂.mpr ⟨(t_plus, cap_plus), hc_p_in, ⟨hy_dp, hy_Lp⟩⟩)

      exact ih rem_idxs'.length hLen_lt K₁ rem_idxs' caps_cur' D_disc' ε_trim
        rfl hK1_ne hK1_ori hK1_conn hK1_chi hK1_bdry hK1_sub_KU
        hε_trim_Ioc hRem'_nodup hArc_in_K1 hRem'_cyc hSlab_pure'
        hClosed_D' hDisj_K1_D' hCov_K_D'
        hCaps'_nodup hCaps'_props hCaps'_out

  
  have hInit_cyc : ∀ i_l ∈ List.finRange loops.length,
      spbIsSignPlusCycle K₀ Ψ_inv (t_cut - ε₀) (t_cut + ε₀)
        (loops[i_l.val]'i_l.isLt).1 (loops[i_l.val]'i_l.isLt).2 :=
    fun i_l _ => (hLoops_base _ (List.getElem_mem i_l.isLt)).1

  have hInit_slab_pure : ∀ τ ∈ K₀,
      (∃ y ∈ annTriSet τ ∩ (Ψ '' P_ext), |(Ψ_inv y) 2 - t_cut| < ε₀) →
      τ ∈ tris_arc ∨ ∃ i_l ∈ List.finRange loops.length, τ ∈ (loops[i_l.val]'i_l.isLt).2 := by
    rintro τ hτ_K0 ⟨_, ⟨hy_τ, u, hu_ext, rfl⟩, hy_lt⟩
    rw [hLeft_Ψ u hu_ext] at hy_lt
    have hu2_34 : |u 2| ≤ 3 / 4 := by
      rcases abs_lt.mp hy_lt with ⟨h1, h2⟩
      exact abs_le.mpr ⟨by linarith [ht_cut.1, hε₀.2], by linarith [ht_cut.2, hε₀.2]⟩
    have hW34_ne :
        (annTriSet τ ∩ (Ψ '' {v : R3 | v ∈ pbPrismExtDom c₁ δ_x ∧ |v 2| ≤ 3 / 4})).Nonempty :=
      ⟨Ψ u, hy_τ, u, ⟨hu_ext, hu2_34⟩, rfl⟩
    obtain ⟨hSub_τ, _, _, _⟩ := hLocal₀ τ hτ_K0 hW34_ne
    rcases hSub_τ hy_τ with ⟨v, ⟨hv0, hv1, hv2⟩, hEq_Ψ⟩
    have hv_ext : v ∈ P_ext := hSub_dom_ext ⟨hv0, le_of_lt hv1, by linarith⟩
    have huv : v = u := hInj_Ψ hv_ext hu_ext hEq_Ψ
    subst huv
    let s := v 2
    have hs_slab : s ∈ Set.Icc (t_cut - ε₀) (t_cut + ε₀) := by
      rcases abs_lt.mp hy_lt with ⟨h1, h2⟩
      exact ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
    have hv_lift : lift_s s (v 0, v 1) = v := by
      ext i; fin_cases i <;> simp [lift_s, s, BraidClosure.mkR3]
    have hΔs_ne : (annTriSet τ ∩ Δ_at s).Nonempty :=
      ⟨Ψ v, hy_τ, (v 0, v 1),
        ⟨abs_le.mp hv0, abs_le.mp (le_of_lt hv1)⟩, by dsimp [φ_s]; rw [hv_lift]⟩
    rcases (hSlab_all s hs_slab).1 τ hτ_K0 hΔs_ne with hτ_arc | ⟨L, hL_mem, hτ_L⟩
    · exact Or.inl hτ_arc
    · rcases List.mem_iff_getElem.mp hL_mem with ⟨k_idx, hk_lt, rfl⟩
      exact Or.inr ⟨⟨k_idx, hk_lt⟩, List.mem_finRange _, hτ_L⟩

  obtain ⟨K', F_disc, new_caps,
      hK'_ne, hK'_ori, hK'_conn, hK'_chi, hK'_bdry, hK'_glob, hK'_deep,
      hClosed_F, hDisj_K'_F, hCov_box, hInter_Δ,
      hNew_valid, hNew_disj, hOut_new⟩ :=
    hStrongClean (List.finRange loops.length).length K₀ (List.finRange loops.length) [] ∅ ε₀
      rfl hK₀_ne hK₀_ori (hK₀_car ▸ hConn) (hK₀_chi.trans hChi)
      (hK₀_bdry.trans hBdry_union)
      (fun y hy => Or.inl (hK₀_car ▸ hy))
      ⟨hε₀.1, le_rfl⟩ (List.nodup_finRange _)
      (fun τ hτ => (hTris_arc_mem τ hτ).1)
      hInit_cyc hInit_slab_pure
      isClosed_empty
      (by simp)
      (fun y hy => Or.inl (hK₀_car.symm ▸ hy.1))
      List.nodup_nil
      (fun _ h => nomatch h)
      (fun y hy => hK₀_car ▸ hy.1)

  refine ⟨t_cut, K', A_full, F_disc, new_caps, ?_⟩
  exact ⟨⟨by linarith [ht_cut.1], by linarith [ht_cut.2]⟩,
    hK'_ne, hK'_ori, hK'_conn, hK'_chi, hK'_bdry, hK'_glob, hK'_deep,
    hClosed_F, hDisj_K'_F, hCov_box,
    hArc_simple, hAfull_0, hAfull_L, hAfull_in, hAfull_col, hInter_Δ,
    hNew_valid, hNew_disj, hOut_new⟩


theorem pb_simple_poly_arc_collar_trim_param (c_c c_d c₁ : ℝ) (A : List (ℝ × ℝ))
    (hcc_pos : 0 < c_c) (hcc_lt : c_c < c_d) (hcd_lt : c_d < c₁)
    (hSimple : pbSimplePolyArc2D A)
    (hA0 : ∀ h0 : 0 < A.length, A[0]'h0 = (-c₁, 0))
    (hAL : ∀ hL : A.length - 1 < A.length, A[A.length - 1]'hL = (c₁, 0))
    (hA_dom : ∀ q ∈ polyChainSet2D A, |q.1| ≤ c₁ ∧ |q.2| < 1 ∧ (c_c ≤ |q.1| → q.2 = 0))
    (hA_col : {q ∈ polyChainSet2D A | c_c ≤ |q.1|} =
      {q : ℝ × ℝ | c_c ≤ |q.1| ∧ |q.1| ≤ c₁ ∧ q.2 = 0}) :
    ∃ (A_trim : List (ℝ × ℝ)) (α : ℝ → ℝ × ℝ),
      pbSimplePolyArc2D A_trim ∧
      {q ∈ polyChainSet2D A | |q.1| ≤ c_d} = polyChainSet2D A_trim ∧
      ContinuousOn α (Set.Icc (0 : ℝ) 1) ∧
      Set.InjOn α (Set.Icc (0 : ℝ) 1) ∧
      α '' Set.Icc (0 : ℝ) 1 = polyChainSet2D A_trim ∧
      α 0 = (-c_d, 0) ∧
      α 1 = (c_d, 0) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, |(α s).1| ≤ c_d ∧ |(α s).2| < 1) ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) 1, |(α s).1| < c_d) :=
by
  obtain ⟨hLen2, hNeAdj, hInterAdj, hDisjNonAdj⟩ := hSimple
  let N_A : ℕ := A.length - 1
  have hNA_pos : 1 ≤ N_A := by omega
  have h0_len : 0 < A.length := by omega
  have hL_len : N_A < A.length := by omega
  have hGetEq : ∀ (a b : ℕ) (ha : a < A.length) (hb : b < A.length),
      a = b → A[a]'ha = A[b]'hb := by
    rintro a _ ha hb rfl; rfl

  let segIdx : ℝ → ℕ := fun t => min (N_A - 1) ⌊t⌋₊
  have hSegIdx_le : ∀ t : ℝ, segIdx t ≤ N_A - 1 := fun _ => Nat.min_le_left _ _
  have hSegIdx_lt0 : ∀ t : ℝ, segIdx t < A.length := fun t => by have := hSegIdx_le t; omega
  have hSegIdx_lt1 : ∀ t : ℝ, segIdx t + 1 < A.length := fun t => by have := hSegIdx_le t; omega
  let f_A : ℝ → ℝ × ℝ := fun t =>
    (1 - (t - (segIdx t : ℝ))) • A[segIdx t]'(hSegIdx_lt0 t) +
    (t - (segIdx t : ℝ)) • A[segIdx t + 1]'(hSegIdx_lt1 t)

  have hSegIdx_mono : Monotone segIdx := by
    intro t₁ t₂ hle
    exact min_le_min_left (N_A - 1) (Nat.floor_mono hle)

  have hSegIdx_mem : ∀ t ∈ Set.Icc (0 : ℝ) (N_A : ℝ),
      segIdx t < N_A ∧ (segIdx t : ℝ) ≤ t ∧ t ≤ (segIdx t : ℝ) + 1 := by
    intro t ⟨ht0, htN⟩
    refine ⟨by have := hSegIdx_le t; omega, ?_, ?_⟩
    · exact le_trans (Nat.cast_le.mpr (Nat.min_le_right _ _)) (Nat.floor_le ht0)
    · by_cases hfl : ⌊t⌋₊ ≤ N_A - 1
      · have hmin : segIdx t = ⌊t⌋₊ := Nat.min_eq_right hfl
        rw [hmin]
        exact le_of_lt (Nat.lt_floor_add_one t)
      · have hmin : segIdx t = N_A - 1 := Nat.min_eq_left (by omega)
        have hcast : ((N_A - 1 : ℕ) : ℝ) + 1 = (N_A : ℝ) := by
          exact_mod_cast (show (N_A - 1) + 1 = N_A by omega)
        rw [hmin, hcast]
        exact htN

  have hSegEq : ∀ (i : Fin N_A) (t : ℝ), t ∈ Set.Icc (i.val : ℝ) ((i.val : ℝ) + 1) →
      f_A t = (1 - (t - (i.val : ℝ))) • A[i.val]'(by omega) +
              (t - (i.val : ℝ)) • A[i.val + 1]'(by omega) := by
    intro i t ⟨ht_lo, ht_hi⟩
    have hi_lt : i.val < N_A := i.isLt
    have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg i.val) ht_lo
    rcases lt_or_eq_of_le ht_hi with hlt | rfl
    · have hfl : ⌊t⌋₊ = i.val := (Nat.floor_eq_iff ht0).mpr ⟨ht_lo, hlt⟩
      have hidx : segIdx t = i.val := by
        dsimp only [segIdx]
        rw [hfl]
        exact Nat.min_eq_right (by omega)
      dsimp only [f_A]
      rw [hGetEq _ _ _ _ hidx, hGetEq _ _ _ _ (congrArg (· + 1) hidx), hidx]
    · have hRHS : (1 - (((i.val : ℝ) + 1) - (i.val : ℝ))) • A[i.val]'(by omega) +
          (((i.val : ℝ) + 1) - (i.val : ℝ)) • A[i.val + 1]'(by omega) =
          A[i.val + 1]'(by omega) := by
        have h1 : ((i.val : ℝ) + 1) - (i.val : ℝ) = 1 := by ring
        have h0 : (1 : ℝ) - 1 = 0 := by ring
        rw [h1, h0, zero_smul, one_smul, zero_add]
      rw [hRHS]
      have ht_nat : (i.val : ℝ) + 1 = ((i.val + 1 : ℕ) : ℝ) := by push_cast; ring
      have hfl : ⌊(i.val : ℝ) + 1⌋₊ = i.val + 1 := by
        rw [ht_nat]
        exact Nat.floor_natCast (i.val + 1)
      by_cases hi1 : i.val + 1 ≤ N_A - 1
      · have hidx : segIdx ((i.val : ℝ) + 1) = i.val + 1 := by
          dsimp only [segIdx]
          rw [hfl]
          exact Nat.min_eq_right hi1
        dsimp only [f_A]
        rw [hGetEq _ _ _ (by omega) hidx, hGetEq _ _ _ (by omega) (congrArg (· + 1) hidx), hidx]
        have hsub : ((i.val : ℝ) + 1) - ((i.val + 1 : ℕ) : ℝ) = 0 := by push_cast; ring
        rw [hsub, sub_zero, one_smul, zero_smul, add_zero]
      · have hidx : segIdx ((i.val : ℝ) + 1) = i.val := by
          dsimp only [segIdx]
          rw [hfl]
          omega
        dsimp only [f_A]
        rw [hGetEq _ _ _ (by omega) hidx, hGetEq _ _ _ (by omega) (congrArg (· + 1) hidx), hidx]
        have h1 : ((i.val : ℝ) + 1) - (i.val : ℝ) = 1 := by ring
        have h0 : (1 : ℝ) - 1 = 0 := by ring
        rw [h1, h0, zero_smul, one_smul, zero_add]

  have hVert : ∀ (r : ℕ) (hr : r < A.length), f_A (r : ℝ) = A[r]'hr := by
    intro r hr
    have hr_le : r ≤ N_A := by omega
    rcases lt_or_eq_of_le hr_le with hr_lt | rfl
    · have h := hSegEq ⟨r, hr_lt⟩ (r : ℝ) ⟨le_rfl, by linarith⟩
      rw [h, sub_self, sub_zero, one_smul, zero_smul, add_zero]
    · have hcast : ((N_A - 1 : ℕ) : ℝ) + 1 = (N_A : ℝ) := by
        exact_mod_cast (show (N_A - 1) + 1 = N_A by omega)
      have h := hSegEq ⟨N_A - 1, by omega⟩ (N_A : ℝ) ⟨by linarith, by linarith⟩
      dsimp only at h
      have hsub : (N_A : ℝ) - ((N_A - 1 : ℕ) : ℝ) = 1 := by linarith
      have h0 : (1 : ℝ) - 1 = 0 := by ring
      rw [h, hsub, h0, zero_smul, one_smul, zero_add]
      exact hGetEq _ _ _ _ (by omega)

  have hfA_0 : f_A 0 = (-c₁, 0) := by
    simpa using (hVert 0 h0_len).trans (hA0 h0_len)
  have hfA_N : f_A (N_A : ℝ) = (c₁, 0) :=
    (hVert N_A hL_len).trans (hAL hL_len)

  have hCont_step : ∀ m : ℕ, m ≤ N_A → ContinuousOn f_A (Set.Icc (0 : ℝ) (m : ℝ)) := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [Nat.cast_zero, Set.Icc_self]
      exact continuousOn_singleton f_A 0
    | succ m ih =>
      intro hm1
      have hm : m ≤ N_A := by omega
      have hCont_m : ContinuousOn f_A (Set.Icc (0 : ℝ) (m : ℝ)) := ih hm
      let J_m : Set ℝ := Set.Icc (m : ℝ) ((m : ℝ) + 1)
      let g_m : ℝ → ℝ × ℝ := fun t =>
        (1 - (t - (m : ℝ))) • A[m]'(by omega) + (t - (m : ℝ)) • A[m + 1]'(by omega)
      have hCont_gm : Continuous g_m := by
        have hc1 : Continuous (fun t : ℝ => 1 - (t - (m : ℝ))) :=
          continuous_const.sub (continuous_id.sub continuous_const)
        have hc2 : Continuous (fun t : ℝ => t - (m : ℝ)) :=
          continuous_id.sub continuous_const
        exact (hc1.smul continuous_const).add (hc2.smul continuous_const)
      have hCont_Jm : ContinuousOn f_A J_m :=
        hCont_gm.continuousOn.congr (fun t ht => hSegEq ⟨m, hm1⟩ t ht)
      have hUnion : Set.Icc (0 : ℝ) ((m + 1 : ℕ) : ℝ) = Set.Icc (0 : ℝ) (m : ℝ) ∪ J_m := by
        have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        exact (Set.Icc_union_Icc_eq_Icc (Nat.cast_nonneg m) (by linarith)).symm
      rw [hUnion]
      exact ContinuousOn.union_of_isClosed hCont_m hCont_Jm isClosed_Icc isClosed_Icc

  have hCont_fA : ContinuousOn f_A (Set.Icc (0 : ℝ) (N_A : ℝ)) := hCont_step N_A le_rfl

  have hSubSeg : ∀ (i : Fin N_A) (a b : ℝ),
      (i.val : ℝ) ≤ a → a ≤ b → b ≤ (i.val : ℝ) + 1 →
      f_A '' Set.Icc a b = segment ℝ (f_A a) (f_A b) := by
    intro i a b hia hab hbi
    have ha_mem : a ∈ Set.Icc (i.val : ℝ) ((i.val : ℝ) + 1) := ⟨hia, le_trans hab hbi⟩
    have hb_mem : b ∈ Set.Icc (i.val : ℝ) ((i.val : ℝ) + 1) := ⟨le_trans hia hab, hbi⟩
    rw [← segment_eq_Icc hab, segment_eq_image ℝ a b, Set.image_image,
        segment_eq_image ℝ (f_A a) (f_A b)]
    refine Set.image_congr fun θ ⟨hθ0, hθ1⟩ => ?_
    have h1θ0 : 0 ≤ 1 - θ := by linarith
    have hu_lo : a ≤ (1 - θ) • a + θ • b := by
      simp only [smul_eq_mul]; nlinarith
    have hu_hi : (1 - θ) • a + θ • b ≤ b := by
      simp only [smul_eq_mul]; nlinarith
    have hu_mem : (1 - θ) • a + θ • b ∈ Set.Icc (i.val : ℝ) ((i.val : ℝ) + 1) :=
      ⟨le_trans hia hu_lo, le_trans hu_hi hbi⟩
    rw [hSegEq i _ hu_mem, hSegEq i a ha_mem, hSegEq i b hb_mem]
    ext <;> simp [smul_eq_mul] <;> ring

  have hUnitSeg : ∀ i : Fin N_A,
      f_A '' Set.Icc (i.val : ℝ) ((i.val : ℝ) + 1) =
        segment ℝ (A[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
          (A[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)) := by
    intro i
    have h := hSubSeg i (i.val : ℝ) ((i.val : ℝ) + 1) le_rfl (by linarith) le_rfl
    have hv0 : f_A (i.val : ℝ) = A[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)) :=
      hVert i.val _
    have hv1 : f_A ((i.val : ℝ) + 1) = A[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt) := by
      have hcast : (i.val : ℝ) + 1 = ((i.val + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]
      exact hVert (i.val + 1) _
    rw [h, hv0, hv1]

  have hIcc_union : Set.Icc (0 : ℝ) (N_A : ℝ) =
      ⋃ i : Fin N_A, Set.Icc (i.val : ℝ) ((i.val : ℝ) + 1) := by
    ext t
    simp only [Set.mem_Icc, Set.mem_iUnion]
    constructor
    · intro ht
      obtain ⟨hlt, hlo, hhi⟩ := hSegIdx_mem t ht
      exact ⟨⟨segIdx t, hlt⟩, hlo, hhi⟩
    · rintro ⟨i, hlo, hhi⟩
      have hi1_le : (i.val : ℝ) + 1 ≤ (N_A : ℝ) := by
        have : i.val + 1 ≤ N_A := i.isLt
        exact_mod_cast this
      exact ⟨le_trans (Nat.cast_nonneg i.val) hlo, le_trans hhi hi1_le⟩

  have hImg_fA : f_A '' Set.Icc (0 : ℝ) (N_A : ℝ) = polyChainSet2D A := by
    rw [hIcc_union, Set.image_iUnion]
    ext q
    simp only [polyChainSet2D, Set.mem_iUnion, hUnitSeg]
    rfl

  have hInjSeg : ∀ (i : Fin N_A) {s₁ s₂ : ℝ},
      s₁ ∈ Set.Icc (i.val : ℝ) ((i.val : ℝ) + 1) →
      s₂ ∈ Set.Icc (i.val : ℝ) ((i.val : ℝ) + 1) →
      f_A s₁ = f_A s₂ → s₁ = s₂ := by
    intro i s₁ s₂ hs₁ hs₂ hEq
    have hDiff : (s₁ - s₂) • (A[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt) -
        A[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _))) = f_A s₁ - f_A s₂ := by
      rw [hSegEq i s₁ hs₁, hSegEq i s₂ hs₂]
      ext <;> simp [smul_eq_mul] <;> ring
    rw [hEq, sub_self] at hDiff
    have hNe : A[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt) -
        A[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)) ≠ 0 :=
      sub_ne_zero.mpr (Ne.symm (hNeAdj i))
    rcases smul_eq_zero.mp hDiff with h0 | h0
    · linarith
    · exact absurd h0 hNe

  have hLtFalse : ∀ {t₁ t₂ : ℝ},
      t₁ ∈ Set.Icc (0 : ℝ) (N_A : ℝ) →
      t₂ ∈ Set.Icc (0 : ℝ) (N_A : ℝ) →
      t₁ < t₂ → f_A t₁ = f_A t₂ → False := by
    intro t₁ t₂ ht₁ ht₂ hlt hEq
    obtain ⟨hi₁_lt, ht₁_lo, ht₁_hi⟩ := hSegIdx_mem t₁ ht₁
    obtain ⟨hi₂_lt, ht₂_lo, ht₂_hi⟩ := hSegIdx_mem t₂ ht₂
    let i₁ : Fin N_A := ⟨segIdx t₁, hi₁_lt⟩
    let i₂ : Fin N_A := ⟨segIdx t₂, hi₂_lt⟩
    have hi_le : i₁.val ≤ i₂.val := hSegIdx_mono (le_of_lt hlt)
    have ht₁_mem : t₁ ∈ Set.Icc (i₁.val : ℝ) ((i₁.val : ℝ) + 1) := ⟨ht₁_lo, ht₁_hi⟩
    have ht₂_mem : t₂ ∈ Set.Icc (i₂.val : ℝ) ((i₂.val : ℝ) + 1) := ⟨ht₂_lo, ht₂_hi⟩
    have hq₁ : f_A t₁ ∈ segment ℝ
        (A[i₁.val]'(Nat.lt_of_lt_of_le i₁.isLt (Nat.sub_le _ _)))
        (A[i₁.val + 1]'(Nat.add_lt_of_lt_sub i₁.isLt)) := by
      rw [← hUnitSeg i₁]
      exact Set.mem_image_of_mem f_A ht₁_mem
    have hq₂ : f_A t₁ ∈ segment ℝ
        (A[i₂.val]'(Nat.lt_of_lt_of_le i₂.isLt (Nat.sub_le _ _)))
        (A[i₂.val + 1]'(Nat.add_lt_of_lt_sub i₂.isLt)) := by
      rw [hEq, ← hUnitSeg i₂]
      exact Set.mem_image_of_mem f_A ht₂_mem
    by_cases h_same : i₁.val = i₂.val
    · have hi_eq : i₁ = i₂ := Fin.ext h_same
      rw [← hi_eq] at ht₂_mem
      have := hInjSeg i₁ ht₁_mem ht₂_mem hEq
      linarith
    · by_cases h_adj : i₁.val + 1 = i₂.val
      · have hInter := hInterAdj i₁ i₂ h_adj ⟨hq₁, hq₂⟩
        rw [Set.mem_singleton_iff] at hInter
        have hv₁ : f_A ((i₁.val : ℝ) + 1) =
            A[i₂.val]'(Nat.lt_of_lt_of_le i₂.isLt (Nat.sub_le _ _)) := by
          have hcast : (i₁.val : ℝ) + 1 = ((i₂.val : ℕ) : ℝ) := by
            rw [← h_adj]; push_cast; ring
          rw [hcast]
          exact hVert i₂.val _
        have ht₁_eq : t₁ = (i₁.val : ℝ) + 1 :=
          hInjSeg i₁ ht₁_mem ⟨by linarith, le_rfl⟩ (hInter.trans hv₁.symm)
        have hv₂ : f_A (i₂.val : ℝ) =
            A[i₂.val]'(Nat.lt_of_lt_of_le i₂.isLt (Nat.sub_le _ _)) :=
          hVert i₂.val _
        have ht₂_eq : t₂ = (i₂.val : ℝ) :=
          hInjSeg i₂ ht₂_mem ⟨le_rfl, by linarith⟩ (hEq.symm.trans (hInter.trans hv₂.symm))
        have hcast : (i₁.val : ℝ) + 1 = (i₂.val : ℝ) := by
          rw [← h_adj]; push_cast; ring
        linarith
      · have h_far : i₁.val + 2 ≤ i₂.val := by omega
        exact Set.disjoint_left.mp (hDisjNonAdj i₁ i₂ h_far) hq₁ hq₂

  have hInj_fA : Set.InjOn f_A (Set.Icc (0 : ℝ) (N_A : ℝ)) := by
    intro t₁ ht₁ t₂ ht₂ hEq
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · exact False.elim (hLtFalse ht₁ ht₂ hlt hEq)
    · rfl
    · exact False.elim (hLtFalse ht₂ ht₁ hgt hEq.symm)

  let x : ℝ → ℝ := fun t => (f_A t).1
  have hCont_x : ContinuousOn x (Set.Icc (0 : ℝ) (N_A : ℝ)) :=
    continuous_fst.comp_continuousOn hCont_fA
  have hx0 : x 0 = -c₁ := by dsimp only [x]; rw [hfA_0]
  have hxN : x (N_A : ℝ) = c₁ := by dsimp only [x]; rw [hfA_N]
  have hcd_pos : 0 < c_d := lt_trans hcc_pos hcc_lt

  have hColMem : ∀ u : ℝ, c_c ≤ |u| → |u| ≤ c₁ →
      ∃ t ∈ Set.Icc (0 : ℝ) (N_A : ℝ), f_A t = (u, 0) := by
    intro u hlo hhi
    have hmem_rhs : ((u, (0 : ℝ)) : ℝ × ℝ) ∈
        {q : ℝ × ℝ | c_c ≤ |q.1| ∧ |q.1| ≤ c₁ ∧ q.2 = 0} := ⟨hlo, hhi, rfl⟩
    rw [← hA_col] at hmem_rhs
    have hmem_img : (u, (0 : ℝ)) ∈ f_A '' Set.Icc (0 : ℝ) (N_A : ℝ) := by
      rw [hImg_fA]; exact hmem_rhs.1
    exact hmem_img

  obtain ⟨t_lo, ht_lo_mem, hfA_lo⟩ := hColMem (-c_d)
    (by rw [abs_neg, abs_of_pos hcd_pos]; exact le_of_lt hcc_lt)
    (by rw [abs_neg, abs_of_pos hcd_pos]; exact le_of_lt hcd_lt)
  obtain ⟨t_hi, ht_hi_mem, hfA_hi⟩ := hColMem c_d
    (by rw [abs_of_pos hcd_pos]; exact le_of_lt hcc_lt)
    (by rw [abs_of_pos hcd_pos]; exact le_of_lt hcd_lt)
  obtain ⟨t_in, ht_in_mem, hfA_in⟩ := hColMem (-(c_c + c_d) / 2)
    (by
      have hpos : 0 < (c_c + c_d) / 2 := by linarith
      have hEq : |-(c_c + c_d) / 2| = (c_c + c_d) / 2 := by
        rw [show -(c_c + c_d) / 2 = -((c_c + c_d) / 2) by ring, abs_neg, abs_of_pos hpos]
      linarith)
    (by
      have hpos : 0 < (c_c + c_d) / 2 := by linarith
      have hEq : |-(c_c + c_d) / 2| = (c_c + c_d) / 2 := by
        rw [show -(c_c + c_d) / 2 = -((c_c + c_d) / 2) by ring, abs_neg, abs_of_pos hpos]
      linarith)

  have hx_lo : x t_lo = -c_d := by dsimp only [x]; rw [hfA_lo]
  have hx_hi : x t_hi = c_d := by dsimp only [x]; rw [hfA_hi]
  have hx_in : x t_in = -(c_c + c_d) / 2 := by dsimp only [x]; rw [hfA_in]

  have hUniq_lo : ∀ t ∈ Set.Icc (0 : ℝ) (N_A : ℝ), x t = -c_d → t = t_lo := by
    intro t ht hxt
    have hq_mem : f_A t ∈ polyChainSet2D A := by
      rw [← hImg_fA]; exact Set.mem_image_of_mem f_A ht
    have hy0 : (f_A t).2 = 0 := (hA_dom (f_A t) hq_mem).2.2 (by
      change c_c ≤ |x t|
      rw [hxt, abs_neg, abs_of_pos hcd_pos]
      exact le_of_lt hcc_lt)
    have hf_eq : f_A t = f_A t_lo := by
      rw [hfA_lo]; exact Prod.ext hxt hy0
    exact hInj_fA ht ht_lo_mem hf_eq

  have hUniq_hi : ∀ t ∈ Set.Icc (0 : ℝ) (N_A : ℝ), x t = c_d → t = t_hi := by
    intro t ht hxt
    have hq_mem : f_A t ∈ polyChainSet2D A := by
      rw [← hImg_fA]; exact Set.mem_image_of_mem f_A ht
    have hy0 : (f_A t).2 = 0 := (hA_dom (f_A t) hq_mem).2.2 (by
      change c_c ≤ |x t|
      rw [hxt, abs_of_pos hcd_pos]
      exact le_of_lt hcc_lt)
    have hf_eq : f_A t = f_A t_hi := by
      rw [hfA_hi]; exact Prod.ext hxt hy0
    exact hInj_fA ht ht_hi_mem hf_eq

  have ht_lo_pos : 0 < t_lo := by
    rcases lt_or_eq_of_le ht_lo_mem.1 with h | h
    · exact h
    · exfalso; rw [← h, hx0] at hx_lo; linarith
  have ht_lo_lt : t_lo < (N_A : ℝ) := by
    rcases lt_or_eq_of_le ht_lo_mem.2 with h | h
    · exact h
    · exfalso; rw [h, hxN] at hx_lo; linarith
  have ht_hi_pos : 0 < t_hi := by
    rcases lt_or_eq_of_le ht_hi_mem.1 with h | h
    · exact h
    · exfalso; rw [← h, hx0] at hx_hi; linarith
  have ht_hi_lt : t_hi < (N_A : ℝ) := by
    rcases lt_or_eq_of_le ht_hi_mem.2 with h | h
    · exact h
    · exfalso; rw [h, hxN] at hx_hi; linarith

  have hZone_lo : ∀ t ∈ Set.Ico (0 : ℝ) t_lo, x t < -c_d := by
    intro t ⟨ht0, ht_lt⟩
    by_contra hge
    have hge' : -c_d ≤ x t := not_lt.mp hge
    have hSub : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) (N_A : ℝ) :=
      fun s hs => ⟨hs.1, le_trans hs.2 (le_trans (le_of_lt ht_lt) ht_lo_mem.2)⟩
    have hIVT : -c_d ∈ x '' Set.Icc (0 : ℝ) t :=
      intermediate_value_Icc ht0 (hCont_x.mono hSub) ⟨by rw [hx0]; linarith, hge'⟩
    rcases hIVT with ⟨s, hs, hxs⟩
    have hs_eq := hUniq_lo s (hSub hs) hxs
    linarith [hs.2]

  have ht_lt : t_lo < t_hi := by
    by_contra hle
    rcases lt_or_eq_of_le (not_lt.mp hle) with hlt | heq
    · linarith [hZone_lo t_hi ⟨ht_hi_mem.1, hlt⟩]
    · rw [heq, hx_lo] at hx_hi; linarith

  have hZone_hi : ∀ t ∈ Set.Ioc t_hi (N_A : ℝ), c_d < x t := by
    intro t ⟨ht_gt, htN⟩
    by_contra hle
    have hle' : x t ≤ c_d := not_lt.mp hle
    have hSub : Set.Icc t (N_A : ℝ) ⊆ Set.Icc (0 : ℝ) (N_A : ℝ) :=
      fun s hs => ⟨le_trans (le_trans ht_hi_mem.1 (le_of_lt ht_gt)) hs.1, hs.2⟩
    have hIVT : c_d ∈ x '' Set.Icc t (N_A : ℝ) :=
      intermediate_value_Icc htN (hCont_x.mono hSub) ⟨hle', by rw [hxN]; linarith⟩
    rcases hIVT with ⟨s, hs, hxs⟩
    have hs_eq := hUniq_hi s (hSub hs) hxs
    linarith [hs.1]

  have ht_in_Ioo : t_in ∈ Set.Ioo t_lo t_hi := by
    have hxin_lo : -c_d < x t_in := by rw [hx_in]; linarith
    have hxin_hi : x t_in < c_d := by rw [hx_in]; linarith
    refine ⟨?_, ?_⟩
    · by_contra hle
      rcases lt_or_eq_of_le (not_lt.mp hle) with hlt | heq
      · linarith [hZone_lo t_in ⟨ht_in_mem.1, hlt⟩]
      · rw [heq, hx_lo] at hxin_lo; linarith
    · by_contra hge
      rcases lt_or_eq_of_le (not_lt.mp hge) with hlt | heq
      · linarith [hZone_hi t_in ⟨hlt, ht_in_mem.2⟩]
      · rw [← heq, hx_hi] at hxin_hi; linarith

  have hZone_mid : ∀ t ∈ Set.Ioo t_lo t_hi, |x t| < c_d := by
    intro t ⟨ht_gt_lo, ht_lt_hi⟩
    have hxin_lo : -c_d < x t_in := by rw [hx_in]; linarith
    have hxin_hi : x t_in < c_d := by rw [hx_in]; linarith
    have hgt : -c_d < x t := by
      by_contra hle
      have hle' : x t ≤ -c_d := not_lt.mp hle
      rcases le_total t t_in with htt | htt
      · have hSub : Set.Icc t t_in ⊆ Set.Icc (0 : ℝ) (N_A : ℝ) :=
          fun s hs => ⟨le_trans (le_of_lt (lt_trans ht_lo_pos ht_gt_lo)) hs.1,
                       le_trans hs.2 (le_of_lt (lt_trans ht_in_Ioo.2 ht_hi_lt))⟩
        have hIVT : -c_d ∈ x '' Set.Icc t t_in :=
          intermediate_value_Icc htt (hCont_x.mono hSub) ⟨hle', le_of_lt hxin_lo⟩
        rcases hIVT with ⟨s, hs, hxs⟩
        have hs_eq := hUniq_lo s (hSub hs) hxs
        linarith [hs.1]
      · have hSub : Set.Icc t_in t ⊆ Set.Icc (0 : ℝ) (N_A : ℝ) :=
          fun s hs => ⟨le_trans (le_of_lt (lt_trans ht_lo_pos ht_in_Ioo.1)) hs.1,
                       le_trans hs.2 (le_of_lt (lt_trans ht_lt_hi ht_hi_lt))⟩
        have hIVT : -c_d ∈ x '' Set.Icc t_in t :=
          intermediate_value_Icc' htt (hCont_x.mono hSub) ⟨hle', le_of_lt hxin_lo⟩
        rcases hIVT with ⟨s, hs, hxs⟩
        have hs_eq := hUniq_lo s (hSub hs) hxs
        linarith [hs.1, ht_in_Ioo.1]
    have hlt : x t < c_d := by
      by_contra hge
      have hge' : c_d ≤ x t := not_lt.mp hge
      rcases le_total t_in t with htt | htt
      · have hSub : Set.Icc t_in t ⊆ Set.Icc (0 : ℝ) (N_A : ℝ) :=
          fun s hs => ⟨le_trans (le_of_lt (lt_trans ht_lo_pos ht_in_Ioo.1)) hs.1,
                       le_trans hs.2 (le_of_lt (lt_trans ht_lt_hi ht_hi_lt))⟩
        have hIVT : c_d ∈ x '' Set.Icc t_in t :=
          intermediate_value_Icc htt (hCont_x.mono hSub) ⟨le_of_lt hxin_hi, hge'⟩
        rcases hIVT with ⟨s, hs, hxs⟩
        have hs_eq := hUniq_hi s (hSub hs) hxs
        linarith [hs.2]
      · have hSub : Set.Icc t t_in ⊆ Set.Icc (0 : ℝ) (N_A : ℝ) :=
          fun s hs => ⟨le_trans (le_of_lt (lt_trans ht_lo_pos ht_gt_lo)) hs.1,
                       le_trans hs.2 (le_of_lt (lt_trans ht_in_Ioo.2 ht_hi_lt))⟩
        have hIVT : c_d ∈ x '' Set.Icc t t_in :=
          intermediate_value_Icc' htt (hCont_x.mono hSub) ⟨le_of_lt hxin_hi, hge'⟩
        rcases hIVT with ⟨s, hs, hxs⟩
        have hs_eq := hUniq_hi s (hSub hs) hxs
        linarith [hs.2, ht_in_Ioo.2]
    exact abs_lt.mpr ⟨hgt, hlt⟩

  have hPre_cd : ∀ t ∈ Set.Icc (0 : ℝ) (N_A : ℝ), |x t| ≤ c_d ↔ t ∈ Set.Icc t_lo t_hi := by
    intro t ht
    constructor
    · intro habs
      rcases abs_le.mp habs with ⟨hlo, hhi⟩
      refine ⟨?_, ?_⟩
      · by_contra hlt; linarith [hZone_lo t ⟨ht.1, not_le.mp hlt⟩]
      · by_contra hgt; linarith [hZone_hi t ⟨not_le.mp hgt, ht.2⟩]
    · rintro ⟨hlo, hhi⟩
      rcases lt_or_eq_of_le hlo with hlo_lt | rfl
      · rcases lt_or_eq_of_le hhi with hhi_lt | rfl
        · exact le_of_lt (hZone_mid t ⟨hlo_lt, hhi_lt⟩)
        · rw [hx_hi, abs_of_pos hcd_pos]
      · rw [hx_lo, abs_neg, abs_of_pos hcd_pos]

  have hSub_lohi : Set.Icc t_lo t_hi ⊆ Set.Icc (0 : ℝ) (N_A : ℝ) :=
    fun t ht => ⟨le_trans ht_lo_mem.1 ht.1, le_trans ht.2 ht_hi_mem.2⟩

  have hClip_fA : {q ∈ polyChainSet2D A | |q.1| ≤ c_d} = f_A '' Set.Icc t_lo t_hi := by
    rw [← hImg_fA]
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hq⟩
      exact ⟨t, (hPre_cd t ht).mp hq, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, hSub_lohi ht, rfl⟩, (hPre_cd t (hSub_lohi ht)).mpr ht⟩

  let m_lo : ℕ := ⌊t_lo⌋₊
  let m_hi : ℕ := ⌈t_hi⌉₊ - 1
  have hm_lo_le : (m_lo : ℝ) ≤ t_lo := Nat.floor_le (le_of_lt ht_lo_pos)
  have hm_lo_lt1 : t_lo < (m_lo : ℝ) + 1 := Nat.lt_floor_add_one t_lo
  have hCeil_pos : 1 ≤ ⌈t_hi⌉₊ := Nat.ceil_pos.mpr ht_hi_pos
  have hCeil_le : ⌈t_hi⌉₊ ≤ N_A := Nat.ceil_le.mpr (le_of_lt ht_hi_lt)
  have hm_hi_succ : m_hi + 1 = ⌈t_hi⌉₊ := by dsimp only [m_hi]; omega
  have hm_hi_lt_NA : m_hi < N_A := by omega
  have hm_hi_lt : (m_hi : ℝ) < t_hi := by
    have h := Nat.ceil_lt_add_one (le_of_lt ht_hi_pos)
    have hcast : (⌈t_hi⌉₊ : ℝ) = (m_hi : ℝ) + 1 := by
      rw [← hm_hi_succ]; push_cast; ring
    linarith
  have hm_hi_ge1 : t_hi ≤ (m_hi : ℝ) + 1 := by
    have h := Nat.le_ceil t_hi
    have hcast : (⌈t_hi⌉₊ : ℝ) = (m_hi : ℝ) + 1 := by
      rw [← hm_hi_succ]; push_cast; ring
    linarith
  have hm_le : m_lo ≤ m_hi := by
    have hlt_cast : (m_lo : ℝ) < ((m_hi + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have hlt_nat : m_lo < m_hi + 1 := Nat.cast_lt.mp hlt_cast
    omega

  let d : ℕ := m_hi - m_lo
  let M_trim : ℕ := d + 1
  let t_knot : ℕ → ℝ := fun k =>
    if k = 0 then t_lo
    else if k < M_trim then ((m_lo + k : ℕ) : ℝ)
    else t_hi
  let A_trim : List (ℝ × ℝ) := List.ofFn (fun k : Fin (M_trim + 1) => f_A (t_knot k.val))
  have hLen_trim : A_trim.length = M_trim + 1 := List.length_ofFn
  have hLen_trim_sub : A_trim.length - 1 = M_trim := by rw [hLen_trim]; omega
  have hGet_trim : ∀ (k : ℕ) (hk : k < A_trim.length), A_trim[k]'hk = f_A (t_knot k) := by
    intro k hk
    simp only [A_trim, List.getElem_ofFn]

  have hKnot_0 : t_knot 0 = t_lo := by simp [t_knot]
  have hKnot_M : t_knot M_trim = t_hi := by
    dsimp only [t_knot]
    have hne : M_trim ≠ 0 := by dsimp only [M_trim]; omega
    simp [hne]

  have hKnot_box : ∀ k : ℕ, k < M_trim →
      m_lo + k < N_A ∧
      ((m_lo + k : ℕ) : ℝ) ≤ t_knot k ∧
      t_knot k < t_knot (k + 1) ∧
      t_knot (k + 1) ≤ ((m_lo + k : ℕ) : ℝ) + 1 := by
    intro k hk
    have hmk_lt : m_lo + k < N_A := by dsimp only [M_trim, d] at hk ⊢; omega
    refine ⟨hmk_lt, ?_⟩
    by_cases hk0 : k = 0
    · subst hk0
      simp only [add_zero, zero_add]
      rw [hKnot_0]
      by_cases h1 : 1 < M_trim
      · have hk1 : t_knot 1 = ((m_lo + 1 : ℕ) : ℝ) := by
          dsimp only [t_knot]; simp [h1]
        rw [hk1]
        exact ⟨hm_lo_le, by push_cast; linarith, by push_cast; linarith⟩
      · have hM1 : M_trim = 1 := by dsimp only [M_trim] at h1 ⊢; omega
        have hm_eq : m_lo = m_hi := by dsimp only [M_trim, d] at hM1; omega
        have hk1 : t_knot 1 = t_hi := by rw [← hM1]; exact hKnot_M
        rw [hk1, hm_eq]
        exact ⟨hm_eq ▸ hm_lo_le, ht_lt, hm_hi_ge1⟩
    · have hk_val : t_knot k = ((m_lo + k : ℕ) : ℝ) := by
        dsimp only [t_knot]; simp [hk0, hk]
      rw [hk_val]
      by_cases hk1 : k + 1 < M_trim
      · have hk1_val : t_knot (k + 1) = ((m_lo + (k + 1) : ℕ) : ℝ) := by
          dsimp only [t_knot]; simp [hk1]
        rw [hk1_val]
        exact ⟨le_rfl, by push_cast; linarith, by push_cast; linarith⟩
      · have hk1_eq : k + 1 = M_trim := by omega
        have hm_eq : m_lo + k = m_hi := by dsimp only [M_trim, d] at hk1_eq; omega
        have hk1_val : t_knot (k + 1) = t_hi := by rw [hk1_eq]; exact hKnot_M
        rw [hk1_val, hm_eq]
        exact ⟨le_rfl, hm_hi_lt, hm_hi_ge1⟩

  have hKnot_strict : ∀ {a b : ℕ}, a < b → b ≤ M_trim → t_knot a < t_knot b := by
    intro a b hab hb
    induction b with
    | zero => omega
    | succ b ih =>
      have hb_lt : b < M_trim := by omega
      have hstep : t_knot b < t_knot (b + 1) := (hKnot_box b hb_lt).2.2.1
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hab) with hlt | rfl
      · exact lt_trans (ih hlt (le_of_lt hb_lt)) hstep
      · exact hstep

  have hKnot_mono : ∀ {a b : ℕ}, a ≤ b → b ≤ M_trim → t_knot a ≤ t_knot b := by
    intro a b hab hb
    rcases lt_or_eq_of_le hab with hlt | rfl
    · exact le_of_lt (hKnot_strict hlt hb)
    · exact le_rfl

  have hKnot_in_lohi : ∀ k : ℕ, k ≤ M_trim → t_knot k ∈ Set.Icc t_lo t_hi := by
    intro k hk
    rw [← hKnot_0, ← hKnot_M]
    exact ⟨hKnot_mono (Nat.zero_le k) hk, hKnot_mono hk le_rfl⟩

  have hKnot_in_0N : ∀ k : ℕ, k ≤ M_trim → t_knot k ∈ Set.Icc (0 : ℝ) (N_A : ℝ) :=
    fun k hk => hSub_lohi (hKnot_in_lohi k hk)

  have hKnot_cover_aux : ∀ m : ℕ, m < M_trim →
      (⋃ k : Fin (m + 1), Set.Icc (t_knot k.val) (t_knot (k.val + 1))) =
        Set.Icc (t_knot 0) (t_knot (m + 1)) := by
    intro m
    induction m with
    | zero =>
      intro _
      ext u
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨i, hu⟩
        have hi0 : i.val = 0 := by omega
        simpa [hi0] using hu
      · intro hu
        exact ⟨⟨0, by omega⟩, hu⟩
    | succ m ih =>
      intro hm1
      have hm : m < M_trim := by omega
      have hSplit : (⋃ k : Fin (m + 2), Set.Icc (t_knot k.val) (t_knot (k.val + 1))) =
          (⋃ k : Fin (m + 1), Set.Icc (t_knot k.val) (t_knot (k.val + 1))) ∪
            Set.Icc (t_knot (m + 1)) (t_knot (m + 2)) := by
        ext u
        simp only [Set.mem_iUnion, Set.mem_union]
        constructor
        · rintro ⟨k, hu⟩
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp k.isLt) with hlt | heq
          · exact Or.inl ⟨⟨k.val, hlt⟩, hu⟩
          · rw [heq] at hu; exact Or.inr hu
        · rintro (⟨k, hu⟩ | hu)
          · exact ⟨⟨k.val, Nat.lt_succ_of_lt k.isLt⟩, hu⟩
          · exact ⟨⟨m + 1, Nat.lt_succ_self (m + 1)⟩, hu⟩
      rw [hSplit, ih hm]
      exact Set.Icc_union_Icc_eq_Icc
        (hKnot_mono (Nat.zero_le _) (by omega))
        (hKnot_mono (by omega) (by omega))

  have hKnot_cover :
      (⋃ k : Fin M_trim, Set.Icc (t_knot k.val) (t_knot (k.val + 1))) = Set.Icc t_lo t_hi := by
    have h := hKnot_cover_aux d (by dsimp only [M_trim]; omega)
    simpa only [show d + 1 = M_trim from rfl, hKnot_0, hKnot_M] using h

  have hTrimSeg : ∀ i : Fin (A_trim.length - 1),
      segment ℝ (A_trim[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
          (A_trim[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)) =
        f_A '' Set.Icc (t_knot i.val) (t_knot (i.val + 1)) := by
    intro i
    have hi_lt : i.val < M_trim := by have := i.isLt; omega
    obtain ⟨hmk_lt, hlo, hstrict, hhi⟩ := hKnot_box i.val hi_lt
    rw [hGet_trim i.val _, hGet_trim (i.val + 1) _]
    exact (hSubSeg ⟨m_lo + i.val, hmk_lt⟩ (t_knot i.val) (t_knot (i.val + 1))
      hlo (le_of_lt hstrict) hhi).symm

  have hSimple_trim : pbSimplePolyArc2D A_trim := by
    refine ⟨by rw [hLen_trim]; dsimp only [M_trim]; omega, ?_, ?_, ?_⟩
    · intro i hEq
      have hi_lt : i.val < M_trim := by have := i.isLt; omega
      rw [hGet_trim i.val _, hGet_trim (i.val + 1) _] at hEq
      have ht_eq := hInj_fA (hKnot_in_0N i.val (by omega)) (hKnot_in_0N (i.val + 1) (by omega)) hEq
      have hlt := (hKnot_box i.val hi_lt).2.2.1
      linarith
    · intro i j hadj q ⟨hq_i, hq_j⟩
      have hi_lt : i.val < M_trim := by have := i.isLt; omega
      have hj_lt : j.val < M_trim := by have := j.isLt; omega
      rw [hTrimSeg i] at hq_i
      rw [hTrimSeg j] at hq_j
      rcases hq_i with ⟨s₁, hs₁, rfl⟩
      rcases hq_j with ⟨s₂, hs₂, hs_eq⟩
      have hs₁_0N : s₁ ∈ Set.Icc (0 : ℝ) (N_A : ℝ) :=
        ⟨le_trans (hKnot_in_0N i.val (by omega)).1 hs₁.1,
         le_trans hs₁.2 (hKnot_in_0N (i.val + 1) (by omega)).2⟩
      have hs₂_0N : s₂ ∈ Set.Icc (0 : ℝ) (N_A : ℝ) :=
        ⟨le_trans (hKnot_in_0N j.val (by omega)).1 hs₂.1,
         le_trans hs₂.2 (hKnot_in_0N (j.val + 1) (by omega)).2⟩
      have hs12 : s₁ = s₂ := hInj_fA hs₂_0N hs₁_0N hs_eq |>.symm
      have hs₁_eq_j : s₁ = t_knot j.val := by
        have h1 : s₁ ≤ t_knot j.val := by rw [← hadj]; exact hs₁.2
        have h2 : t_knot j.val ≤ s₁ := by rw [hs12]; exact hs₂.1
        exact le_antisymm h1 h2
      rw [Set.mem_singleton_iff, hGet_trim j.val _, hs₁_eq_j]
    · intro i j hfar
      rw [Set.disjoint_left]
      intro q hq_i hq_j
      have hj_lt : j.val < M_trim := by have := j.isLt; omega
      rw [hTrimSeg i] at hq_i
      rw [hTrimSeg j] at hq_j
      rcases hq_i with ⟨s₁, hs₁, rfl⟩
      rcases hq_j with ⟨s₂, hs₂, hs_eq⟩
      have hs₁_0N : s₁ ∈ Set.Icc (0 : ℝ) (N_A : ℝ) :=
        ⟨le_trans (hKnot_in_0N i.val (by omega)).1 hs₁.1,
         le_trans hs₁.2 (hKnot_in_0N (i.val + 1) (by omega)).2⟩
      have hs₂_0N : s₂ ∈ Set.Icc (0 : ℝ) (N_A : ℝ) :=
        ⟨le_trans (hKnot_in_0N j.val (by omega)).1 hs₂.1,
         le_trans hs₂.2 (hKnot_in_0N (j.val + 1) (by omega)).2⟩
      have hs12 : s₁ = s₂ := (hInj_fA hs₂_0N hs₁_0N hs_eq).symm
      have hk_lt : t_knot (i.val + 1) < t_knot j.val :=
        hKnot_strict (by omega) (by omega)
      linarith [hs₁.2, hs₂.1]

  have hCarrier_trim : {q ∈ polyChainSet2D A | |q.1| ≤ c_d} = polyChainSet2D A_trim := by
    rw [hClip_fA, ← hKnot_cover, Set.image_iUnion]
    ext q
    simp only [polyChainSet2D, Set.mem_iUnion]
    constructor
    · rintro ⟨k, hq⟩
      have hk' : k.val < A_trim.length - 1 := by rw [hLen_trim_sub]; exact k.isLt
      refine ⟨⟨k.val, hk'⟩, ?_⟩
      rwa [hTrimSeg ⟨k.val, hk'⟩]
    · rintro ⟨i, hq⟩
      have hi' : i.val < M_trim := by rw [← hLen_trim_sub]; exact i.isLt
      rw [hTrimSeg i] at hq
      exact ⟨⟨i.val, hi'⟩, hq⟩

  let ℓ : ℝ → ℝ := fun s => (1 - s) * t_lo + s * t_hi
  let α : ℝ → ℝ × ℝ := fun s => f_A (ℓ s)
  have hCont_ℓ : Continuous ℓ :=
    ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)

  have hImg_ℓ : ℓ '' Set.Icc (0 : ℝ) 1 = Set.Icc t_lo t_hi := by
    rw [← segment_eq_Icc (le_of_lt ht_lt), segment_eq_image ℝ t_lo t_hi]
    rfl

  have hMaps_ℓ_lohi : Set.MapsTo ℓ (Set.Icc (0 : ℝ) 1) (Set.Icc t_lo t_hi) := by
    intro s hs
    rw [← hImg_ℓ]
    exact Set.mem_image_of_mem ℓ hs

  have hMaps_ℓ_0N : Set.MapsTo ℓ (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) (N_A : ℝ)) :=
    fun s hs => hSub_lohi (hMaps_ℓ_lohi hs)

  refine ⟨A_trim, α, hSimple_trim, hCarrier_trim, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hCont_fA.comp hCont_ℓ.continuousOn hMaps_ℓ_0N
  · intro s₁ hs₁ s₂ hs₂ hEq
    have hℓ_eq : ℓ s₁ = ℓ s₂ := hInj_fA (hMaps_ℓ_0N hs₁) (hMaps_ℓ_0N hs₂) hEq
    dsimp only [ℓ] at hℓ_eq
    nlinarith
  · change (f_A ∘ ℓ) '' Set.Icc (0 : ℝ) 1 = polyChainSet2D A_trim
    rw [Set.image_comp, hImg_ℓ, ← hClip_fA, hCarrier_trim]
  · dsimp only [α, ℓ]
    simpa using hfA_lo
  · dsimp only [α, ℓ]
    simpa using hfA_hi
  · intro s hs
    have hℓ_lohi := hMaps_ℓ_lohi hs
    have hℓ_0N := hMaps_ℓ_0N hs
    have h1 : |(α s).1| ≤ c_d := (hPre_cd (ℓ s) hℓ_0N).mpr hℓ_lohi
    have hq_A : α s ∈ polyChainSet2D A := by
      rw [← hImg_fA]
      exact Set.mem_image_of_mem f_A hℓ_0N
    exact ⟨h1, (hA_dom (α s) hq_A).2.1⟩
  · intro s ⟨hs0, hs1⟩
    have hℓ_Ioo : ℓ s ∈ Set.Ioo t_lo t_hi := by
      dsimp only [ℓ]
      exact ⟨by nlinarith, by nlinarith⟩
    exact hZone_mid (ℓ s) hℓ_Ioo


theorem tri_surf_arc_param_chordless_extract (K : List AnnTri3) (B_bot B_top Δ : Set R3) (φ : ℝ → R3)
    (hOri : IsOrientedTriSurf2 K)
    (hCont : ContinuousOn φ (Set.Icc (0 : ℝ) 1))
    (hInj : Set.InjOn φ (Set.Icc (0 : ℝ) 1))
    (hSlice : annSurfCarrier K ∩ Δ = φ '' Set.Icc (0 : ℝ) 1)
    (hBot : φ 0 ∈ B_bot)
    (hTop : φ 1 ∈ B_top)
    (hInt : ∀ s ∈ Set.Ioo (0 : ℝ) 1, φ s ∉ annBdryCarrier K)
    (hDichot : ∀ t ∈ K,
      (annTriSet t ∩ Δ = ∅ ∨
        (∃ v ∈ ({t.1, t.2.1, t.2.2} : Set R3), annTriSet t ∩ Δ = {v}) ∨
        (∃ u ∈ ({t.1, t.2.1, t.2.2} : Set R3), ∃ w ∈ ({t.1, t.2.1, t.2.2} : Set R3),
          u ≠ w ∧ annTriSet t ∩ Δ = segment ℝ u w)) ∧
      (∀ u ∈ ({t.1, t.2.1, t.2.2} : Set R3), ∀ w ∈ ({t.1, t.2.1, t.2.2} : Set R3),
        u ∈ Δ → w ∈ Δ → segment ℝ u w ⊆ Δ)) :
    ∃ γ : List R3,
      annSurfCarrier K ∩ Δ = polyChain3D γ ∧
      IsChordlessSpanningArc K B_bot B_top γ ∧
      (∀ h0 : 0 < γ.length, γ[0]'h0 = φ 0) ∧
      (∀ hL : γ.length - 1 < γ.length, γ[γ.length - 1]'hL = φ 1) :=
by
  classical
  let I : Set ℝ := Set.Icc (0 : ℝ) 1
  let Γ : Set R3 := φ '' I
  have hSlice_Γ : annSurfCarrier K ∩ Δ = Γ := hSlice
  have : CompactSpace ↥I := isCompact_iff_compactSpace.mp isCompact_Icc
  let e : ↥I ≃ ↥Γ := Equiv.Set.imageOfInjOn φ I hInj
  have hCont_sub : Continuous (fun x : ↥I => φ x.1) :=
    hCont.comp_continuous continuous_subtype_val (fun x => x.2)
  have hCont_e : Continuous e := hCont_sub.subtype_mk (fun x => ⟨x.1, x.2, rfl⟩)
  let h_arc : ↥I ≃ₜ ↥Γ := Continuous.homeoOfEquivCompactToT2 hCont_e
  have h_arc_val : ∀ x : ↥I, (h_arc x : R3) = φ x.1 := fun _ => rfl
  let τ : R3 → ℝ := fun z => if hz : z ∈ Γ then (h_arc.symm ⟨z, hz⟩).1 else 0
  have hτ_left : ∀ s ∈ I, τ (φ s) = s := by
    intro s hs
    have hz : φ s ∈ Γ := ⟨s, hs, rfl⟩
    dsimp only [τ]
    simp only [hz, ↓reduceDIte]
    have hsub : (⟨φ s, hz⟩ : ↥Γ) = h_arc ⟨s, hs⟩ := Subtype.ext rfl
    rw [hsub, h_arc.symm_apply_apply]
  have hτ_right : ∀ z ∈ Γ, τ z ∈ I ∧ φ (τ z) = z := by
    intro z hz
    dsimp only [τ]
    simp only [hz, ↓reduceDIte]
    refine ⟨(h_arc.symm ⟨z, hz⟩).2, ?_⟩
    calc φ (h_arc.symm ⟨z, hz⟩).1
        = (h_arc (h_arc.symm ⟨z, hz⟩)).1 := (h_arc_val _).symm
      _ = z := congrArg Subtype.val (h_arc.apply_symm_apply ⟨z, hz⟩)
  have hτ_inj : Set.InjOn τ Γ := by
    intro z₁ hz₁ z₂ hz₂ hEq
    calc z₁ = φ (τ z₁) := (hτ_right z₁ hz₁).2.symm
      _ = φ (τ z₂) := congrArg φ hEq
      _ = z₂ := (hτ_right z₂ hz₂).2
  have hτ_cont : ContinuousOn τ Γ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : Γ.domRestrict τ = fun y : ↥Γ => (h_arc.symm y).1 := by
      ext y
      dsimp only [Set.domRestrict, τ]
      simp only [y.2, ↓reduceDIte]
    rw [hEq]
    exact continuous_subtype_val.comp h_arc.symm.continuous

  have hVert_iff : ∀ v : R3,
      v ∈ annSurfVerts K ↔ ∃ t ∈ K, v ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
    intro v
    dsimp only [annSurfVerts]
    rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff,
      Set.mem_singleton_iff]
  have hVert_carrier : ∀ v ∈ annSurfVerts K, v ∈ annSurfCarrier K := by
    intro v hv
    obtain ⟨t, ht, hv_t⟩ := (hVert_iff v).mp hv
    exact ⟨t, ht, subset_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3) hv_t⟩

  have hSupp : ∀ t ∈ K, ∀ p ∈ ({t.1, t.2.1, t.2.2} : Set R3),
      ∀ S : Set R3, S ⊆ ({t.1, t.2.1, t.2.2} : Set R3) → p ∈ convexHull ℝ S → p ∈ S := by
    intro t ht p hp S hS hp_ch
    by_contra hp_not
    have hNonCol : ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) := hOri.2.2.1 t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with hp1 | hp2 | hp3
    · rw [hp1] at hp_ch hp_not
      have hSub : S ⊆ ({t.2.1, t.2.2} : Set R3) := by
        intro x hx
        have hx_t := hS hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx_t ⊢
        rcases hx_t with h1 | h2 | h3
        · rw [h1] at hx; exact absurd hx hp_not
        · exact Or.inl h2
        · exact Or.inr h3
      have h_aff : t.1 ∈ affineSpan ℝ ({t.2.1, t.2.2} : Set R3) :=
        convexHull_subset_affineSpan _ (convexHull_mono hSub hp_ch)
      have h_col : Collinear ℝ (insert t.1 ({t.2.1, t.2.2} : Set R3)) :=
        (collinear_insert_iff_of_mem_affineSpan h_aff).mpr (collinear_pair ℝ t.2.1 t.2.2)
      exact hNonCol h_col
    · rw [hp2] at hp_ch hp_not
      have hSub : S ⊆ ({t.1, t.2.2} : Set R3) := by
        intro x hx
        have hx_t := hS hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx_t ⊢
        rcases hx_t with h1 | h2 | h3
        · exact Or.inl h1
        · rw [h2] at hx; exact absurd hx hp_not
        · exact Or.inr h3
      have h_aff : t.2.1 ∈ affineSpan ℝ ({t.1, t.2.2} : Set R3) :=
        convexHull_subset_affineSpan _ (convexHull_mono hSub hp_ch)
      have h_col : Collinear ℝ (insert t.2.1 ({t.1, t.2.2} : Set R3)) :=
        (collinear_insert_iff_of_mem_affineSpan h_aff).mpr (collinear_pair ℝ t.1 t.2.2)
      have hSetEq : (insert t.2.1 ({t.1, t.2.2} : Set R3)) = ({t.1, t.2.1, t.2.2} : Set R3) := by
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [hSetEq] at h_col
      exact hNonCol h_col
    · rw [hp3] at hp_ch hp_not
      have hSub : S ⊆ ({t.1, t.2.1} : Set R3) := by
        intro x hx
        have hx_t := hS hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx_t ⊢
        rcases hx_t with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr h2
        · rw [h3] at hx; exact absurd hx hp_not
      have h_aff : t.2.2 ∈ affineSpan ℝ ({t.1, t.2.1} : Set R3) :=
        convexHull_subset_affineSpan _ (convexHull_mono hSub hp_ch)
      have h_col : Collinear ℝ (insert t.2.2 ({t.1, t.2.1} : Set R3)) :=
        (collinear_insert_iff_of_mem_affineSpan h_aff).mpr (collinear_pair ℝ t.1 t.2.1)
      have hSetEq : (insert t.2.2 ({t.1, t.2.1} : Set R3)) = ({t.1, t.2.1, t.2.2} : Set R3) := by
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [hSetEq] at h_col
      exact hNonCol h_col

  have hOpenExcl : ∀ t ∈ K, ∀ u ∈ ({t.1, t.2.1, t.2.2} : Set R3),
      ∀ w ∈ ({t.1, t.2.1, t.2.2} : Set R3), u ≠ w →
      ∀ v ∈ annSurfVerts K, v ∉ openSegment ℝ u w := by
    intro t ht u hu w hw huw v hv hv_open
    have huw_sub : ({u, w} : Set R3) ⊆ ({t.1, t.2.1, t.2.2} : Set R3) := by
      intro z hz
      rcases Set.mem_insert_iff.mp hz with hzu | hzw
      · rw [hzu]; exact hu
      · rw [Set.mem_singleton_iff.mp hzw]; exact hw
    have hv_ch_uw : v ∈ convexHull ℝ ({u, w} : Set R3) := by
      rw [convexHull_pair]
      exact openSegment_subset_segment ℝ u w hv_open
    have hv_tri : v ∈ annTriSet t := convexHull_mono huw_sub hv_ch_uw
    obtain ⟨t', ht', hv_t'⟩ := (hVert_iff v).mp hv
    have hv_tri' : v ∈ annTriSet t' := subset_convexHull ℝ _ hv_t'
    have hv_inter : v ∈ convexHull ℝ (({t.1, t.2.1, t.2.2} : Set R3) ∩ {t'.1, t'.2.1, t'.2.2}) := by
      rw [← hOri.2.2.2.1 t ht t' ht']
      exact ⟨hv_tri, hv_tri'⟩
    have hv_both : v ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∩ {t'.1, t'.2.1, t'.2.2} :=
      hSupp t' ht' v hv_t' _ Set.inter_subset_right hv_inter
    have hv_uw : v ∈ ({u, w} : Set R3) :=
      hSupp t ht v hv_both.1 ({u, w} : Set R3) huw_sub hv_ch_uw
    rcases Set.mem_insert_iff.mp hv_uw with hv_eq_u | hv_eq_w
    · rw [hv_eq_u] at hv_open
      exact huw (left_mem_openSegment_iff.mp hv_open)
    · rw [Set.mem_singleton_iff.mp hv_eq_w] at hv_open
      exact huw (right_mem_openSegment_iff.mp hv_open)

  have hBdry_ends : ∀ z ∈ Γ, z ∈ annBdryCarrier K → z = φ 0 ∨ z = φ 1 := by
    rintro z ⟨s, ⟨hs0, hs1⟩, rfl⟩ hz_bdry
    rcases eq_or_lt_of_le hs0 with rfl | hs0_lt
    · exact Or.inl rfl
    · rcases eq_or_lt_of_le hs1 with rfl | hs1_lt
      · exact Or.inr rfl
      · exact absurd hz_bdry (hInt s ⟨hs0_lt, hs1_lt⟩)

  have hNoBdrySeg : ∀ a b : R3, (a, b) ∈ annDirEdges K → a ≠ b →
      segment ℝ a b ⊆ Γ → (b, a) ∈ annDirEdges K := by
    intro a b hab hab_ne hseg_Γ
    by_contra hba_not
    have hab_bdry : (a, b) ∈ annBdryEdges K := by
      unfold annBdryEdges
      rw [List.mem_filter]
      exact ⟨hab, @decide_eq_true _ (Classical.propDecidable _) hba_not⟩
    have hseg_ends : ∀ y ∈ segment ℝ a b, y = φ 0 ∨ y = φ 1 :=
      fun y hy => hBdry_ends y (hseg_Γ hy) ⟨(a, b), hab_bdry, hy⟩
    let m : R3 := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
    have hm_seg : m ∈ segment ℝ a b :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hm_ne_a : m ≠ a := by
      intro hma
      have h2 := congrArg ((2 : ℝ) • ·) hma
      dsimp only [m] at h2
      rw [smul_add, smul_smul, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
        one_smul, one_smul, two_smul] at h2
      exact hab_ne (add_left_cancel h2).symm
    have hm_ne_b : m ≠ b := by
      intro hmb
      have h2 := congrArg ((2 : ℝ) • ·) hmb
      dsimp only [m] at h2
      rw [smul_add, smul_smul, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
        one_smul, one_smul, two_smul] at h2
      exact hab_ne (add_right_cancel h2)
    have ha_end := hseg_ends a (left_mem_segment ℝ a b)
    have hb_end := hseg_ends b (right_mem_segment ℝ a b)
    have hm_end := hseg_ends m hm_seg
    rcases ha_end with ha0 | ha1 <;> rcases hb_end with hb0 | hb1 <;> rcases hm_end with hm0 | hm1
    · exact hab_ne (ha0.trans hb0.symm)
    · exact hab_ne (ha0.trans hb0.symm)
    · exact hm_ne_a (hm0.trans ha0.symm)
    · exact hm_ne_b (hm1.trans hb1.symm)
    · exact hm_ne_b (hm0.trans hb0.symm)
    · exact hm_ne_a (hm1.trans ha1.symm)
    · exact hab_ne (ha1.trans hb1.symm)
    · exact hab_ne (ha1.trans hb1.symm)

  have hBidir : ∀ t ∈ K, ∀ u ∈ ({t.1, t.2.1, t.2.2} : Set R3),
      ∀ w ∈ ({t.1, t.2.1, t.2.2} : Set R3), u ≠ w → segment ℝ u w ⊆ Δ →
      (u, w) ∈ annDirEdges K ∧ (w, u) ∈ annDirEdges K := by
    intro t ht u hu w hw huw hseg_Δ
    have huw_sub : ({u, w} : Set R3) ⊆ ({t.1, t.2.1, t.2.2} : Set R3) := by
      intro z hz
      rcases Set.mem_insert_iff.mp hz with hzu | hzw
      · rw [hzu]; exact hu
      · rw [Set.mem_singleton_iff.mp hzw]; exact hw
    have hseg_Γ : segment ℝ u w ⊆ Γ := by
      intro z hz
      rw [← hSlice_Γ]
      have hz_ch : z ∈ convexHull ℝ ({u, w} : Set R3) := by rw [convexHull_pair]; exact hz
      exact ⟨⟨t, ht, convexHull_mono huw_sub hz_ch⟩, hseg_Δ hz⟩
    have hseg_Γ_symm : segment ℝ w u ⊆ Γ := by rwa [segment_symm]
    have hOneDir : (u, w) ∈ annDirEdges K ∨ (w, u) ∈ annDirEdges K := by
      have h12 : (t.1, t.2.1) ∈ annDirEdges K := List.mem_flatMap.mpr ⟨t, ht, by simp⟩
      have h23 : (t.2.1, t.2.2) ∈ annDirEdges K := List.mem_flatMap.mpr ⟨t, ht, by simp⟩
      have h31 : (t.2.2, t.1) ∈ annDirEdges K := List.mem_flatMap.mpr ⟨t, ht, by simp⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hw
      rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
      · exact absurd rfl huw
      · exact Or.inl h12
      · exact Or.inr h31
      · exact Or.inr h12
      · exact absurd rfl huw
      · exact Or.inl h23
      · exact Or.inl h31
      · exact Or.inr h23
      · exact absurd rfl huw
    rcases hOneDir with huw_dir | hwu_dir
    · exact ⟨huw_dir, hNoBdrySeg u w huw_dir huw hseg_Γ⟩
    · exact ⟨hNoBdrySeg w u hwu_dir huw.symm hseg_Γ_symm, hwu_dir⟩

  have hSegParam : ∀ t ∈ K, ∀ u ∈ ({t.1, t.2.1, t.2.2} : Set R3),
      ∀ w ∈ ({t.1, t.2.1, t.2.2} : Set R3), u ≠ w → segment ℝ u w ⊆ Δ → τ u < τ w →
      φ '' Set.Icc (τ u) (τ w) = segment ℝ u w ∧
      φ '' Set.Ioo (τ u) (τ w) = openSegment ℝ u w ∧
      (∀ v ∈ annSurfVerts K, v ∈ Δ → τ v ∉ Set.Ioo (τ u) (τ w)) := by
    intro t ht u hu w hw huw hseg_Δ hτ_lt
    have huw_sub : ({u, w} : Set R3) ⊆ ({t.1, t.2.1, t.2.2} : Set R3) := by
      intro z hz
      rcases Set.mem_insert_iff.mp hz with hzu | hzw
      · rw [hzu]; exact hu
      · rw [Set.mem_singleton_iff.mp hzw]; exact hw
    have hseg_Γ : segment ℝ u w ⊆ Γ := by
      intro z hz
      rw [← hSlice_Γ]
      have hz_ch : z ∈ convexHull ℝ ({u, w} : Set R3) := by rw [convexHull_pair]; exact hz
      exact ⟨⟨t, ht, convexHull_mono huw_sub hz_ch⟩, hseg_Δ hz⟩
    let ℓ : ℝ → R3 := fun θ => (1 - θ) • u + θ • w
    let g : ℝ → ℝ := fun θ => τ (ℓ θ)
    have hCont_ℓ : Continuous ℓ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hImg_Icc_ℓ : ℓ '' I = segment ℝ u w := (segment_eq_image ℝ u w).symm
    have hImg_Ioo_ℓ : ℓ '' Set.Ioo (0 : ℝ) 1 = openSegment ℝ u w := (openSegment_eq_image ℝ u w).symm
    have hMaps_ℓ : Set.MapsTo ℓ I Γ :=
      fun θ hθ => hseg_Γ (hImg_Icc_ℓ ▸ Set.mem_image_of_mem ℓ hθ)
    have hℓ_rewrite : ∀ θ : ℝ, ℓ θ = u + θ • (w - u) := by
      intro θ
      dsimp only [ℓ]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hInj_ℓ : Function.Injective ℓ := by
      intro θ₁ θ₂ hEq
      rw [hℓ_rewrite, hℓ_rewrite] at hEq
      have hsmul : (θ₁ - θ₂) • (w - u) = 0 := by
        rw [sub_smul, add_left_cancel hEq, sub_self]
      rcases smul_eq_zero.mp hsmul with hθ0 | hwu0
      · exact sub_eq_zero.mp hθ0
      · exact absurd (sub_eq_zero.mp hwu0).symm huw
    have hCont_g : ContinuousOn g I := hτ_cont.comp hCont_ℓ.continuousOn hMaps_ℓ
    have hInj_g : Set.InjOn g I := hτ_inj.comp hInj_ℓ.injOn hMaps_ℓ
    have hg0 : g 0 = τ u := by
      dsimp only [g, ℓ]
      rw [sub_zero, one_smul, zero_smul, add_zero]
    have hg1 : g 1 = τ w := by
      dsimp only [g, ℓ]
      rw [sub_self, zero_smul, one_smul, zero_add]
    have hg01 : g 0 ≤ g 1 := by rw [hg0, hg1]; exact le_of_lt hτ_lt
    have hMono_g : StrictMonoOn g I :=
      hCont_g.strictMonoOn_of_injOn_Icc zero_le_one hg01 hInj_g
    have hg_Icc : g '' I = Set.Icc (τ u) (τ w) := by
      apply Set.Subset.antisymm
      · rintro _ ⟨θ, hθ, rfl⟩
        exact ⟨hg0 ▸ hMono_g.monotoneOn ⟨le_rfl, zero_le_one⟩ hθ hθ.1,
          hg1 ▸ hMono_g.monotoneOn hθ ⟨zero_le_one, le_rfl⟩ hθ.2⟩
      · rw [← hg0, ← hg1]
        exact intermediate_value_Icc zero_le_one hCont_g
    have hg_Ioo : g '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (τ u) (τ w) := by
      apply Set.Subset.antisymm
      · rintro _ ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        have hθ_I : θ ∈ I := ⟨le_of_lt hθ0, le_of_lt hθ1⟩
        exact ⟨hg0 ▸ hMono_g ⟨le_rfl, zero_le_one⟩ hθ_I hθ0,
          hg1 ▸ hMono_g hθ_I ⟨zero_le_one, le_rfl⟩ hθ1⟩
      · intro s hs
        have hs_Icc : s ∈ Set.Icc (τ u) (τ w) := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
        rw [← hg_Icc] at hs_Icc
        rcases hs_Icc with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        refine ⟨θ, ⟨?_, ?_⟩, rfl⟩
        · rcases eq_or_lt_of_le hθ0 with rfl | hpos
          · exfalso; exact lt_irrefl _ (hg0 ▸ hs.1)
          · exact hpos
        · rcases eq_or_lt_of_le hθ1 with rfl | hlt1
          · exfalso; exact lt_irrefl _ (hg1 ▸ hs.2)
          · exact hlt1
    have hφg_eq : Set.EqOn (φ ∘ g) ℓ I := fun θ hθ => (hτ_right (ℓ θ) (hMaps_ℓ hθ)).2
    have hφ_Icc : φ '' Set.Icc (τ u) (τ w) = segment ℝ u w := by
      rw [← hg_Icc, ← Set.image_comp, hφg_eq.image_eq, hImg_Icc_ℓ]
    have hφ_Ioo : φ '' Set.Ioo (τ u) (τ w) = openSegment ℝ u w := by
      have hSub : Set.Ioo (0 : ℝ) 1 ⊆ I := fun _ h => ⟨le_of_lt h.1, le_of_lt h.2⟩
      rw [← hg_Ioo, ← Set.image_comp, (hφg_eq.mono hSub).image_eq, hImg_Ioo_ℓ]
    refine ⟨hφ_Icc, hφ_Ioo, ?_⟩
    intro v hv hv_Δ hτv_in
    have hv_Γ : v ∈ Γ := by
      rw [← hSlice_Γ]
      exact ⟨hVert_carrier v hv, hv_Δ⟩
    have hv_open : v ∈ openSegment ℝ u w := by
      rw [← hφ_Ioo]
      exact ⟨τ v, hτv_in, (hτ_right v hv_Γ).2⟩
    exact hOpenExcl t ht u hu w hw huw v hv hv_open

  let V_Γ : Finset R3 := (annSurfVerts K).toFinset.filter (fun v => v ∈ Δ)
  let S_τ : Finset ℝ := V_Γ.image τ
  have hV_iff : ∀ v : R3, v ∈ V_Γ ↔ v ∈ annSurfVerts K ∧ v ∈ Δ := by
    intro v
    simp only [V_Γ, Finset.mem_filter, List.mem_toFinset]
  have hV_sub_Γ : ∀ v ∈ V_Γ, v ∈ Γ := by
    intro v hv
    obtain ⟨hvK, hvΔ⟩ := (hV_iff v).mp hv
    rw [← hSlice_Γ]
    exact ⟨hVert_carrier v hvK, hvΔ⟩
  have hS_sub : ∀ s ∈ S_τ, s ∈ I ∧ φ s ∈ V_Γ := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨v, hv, rfl⟩
    obtain ⟨hτv_I, hφτv⟩ := hτ_right v (hV_sub_Γ v hv)
    exact ⟨hτv_I, hφτv.symm ▸ hv⟩
  have hS_iff_on_I : ∀ s ∈ I, s ∈ S_τ ↔ φ s ∈ V_Γ := by
    intro s hs
    exact ⟨fun h => (hS_sub s h).2, fun hφs => Finset.mem_image.mpr ⟨φ s, hφs, hτ_left s hs⟩⟩

  have hNonVert : ∀ s ∈ I, s ∉ S_τ →
      ∃ t ∈ K, ∃ u ∈ ({t.1, t.2.1, t.2.2} : Set R3),
        ∃ w ∈ ({t.1, t.2.1, t.2.2} : Set R3),
          u ≠ w ∧ segment ℝ u w ⊆ Δ ∧ τ u ∈ S_τ ∧ τ w ∈ S_τ ∧ τ u < s ∧ s < τ w := by
    intro s hs hs_not
    have hφ_not_V : φ s ∉ V_Γ := fun h => hs_not ((hS_iff_on_I s hs).mpr h)
    have hφ_mem : φ s ∈ annSurfCarrier K ∩ Δ := by
      rw [hSlice_Γ]; exact ⟨s, hs, rfl⟩
    obtain ⟨⟨t, ht, hφ_tri⟩, hφ_Δ⟩ := hφ_mem
    have hφ_inter : φ s ∈ annTriSet t ∩ Δ := ⟨hφ_tri, hφ_Δ⟩
    rcases (hDichot t ht).1 with hEmpty | ⟨v, hv_t, hSing⟩ | ⟨u₀, hu₀_t, w₀, hw₀_t, huw₀, hSeg⟩
    · rw [hEmpty] at hφ_inter
      cases hφ_inter
    · rw [hSing, Set.mem_singleton_iff] at hφ_inter
      have hv_V : φ s ∈ V_Γ :=
        (hV_iff (φ s)).mpr ⟨(hVert_iff (φ s)).mpr ⟨t, ht, hφ_inter ▸ hv_t⟩, hφ_Δ⟩
      exact absurd hv_V hφ_not_V
    · have hseg_sub_Δ : segment ℝ u₀ w₀ ⊆ Δ := by
        intro z hz
        have hz' : z ∈ annTriSet t ∩ Δ := hSeg.symm ▸ hz
        exact hz'.2
      have hu₀_V : u₀ ∈ V_Γ :=
        (hV_iff u₀).mpr ⟨(hVert_iff u₀).mpr ⟨t, ht, hu₀_t⟩, hseg_sub_Δ (left_mem_segment ℝ u₀ w₀)⟩
      have hw₀_V : w₀ ∈ V_Γ :=
        (hV_iff w₀).mpr ⟨(hVert_iff w₀).mpr ⟨t, ht, hw₀_t⟩, hseg_sub_Δ (right_mem_segment ℝ u₀ w₀)⟩
      have hτu₀_S : τ u₀ ∈ S_τ := Finset.mem_image_of_mem τ hu₀_V
      have hτw₀_S : τ w₀ ∈ S_τ := Finset.mem_image_of_mem τ hw₀_V
      have hτ_ne : τ u₀ ≠ τ w₀ := fun hEq =>
        huw₀ (hτ_inj (hV_sub_Γ u₀ hu₀_V) (hV_sub_Γ w₀ hw₀_V) hEq)
      have hAux : ∀ u w : R3, u ∈ ({t.1, t.2.1, t.2.2} : Set R3) →
          w ∈ ({t.1, t.2.1, t.2.2} : Set R3) → u ≠ w →
          annTriSet t ∩ Δ = segment ℝ u w → segment ℝ u w ⊆ Δ →
          τ u ∈ S_τ → τ w ∈ S_τ → τ u < τ w →
          τ u < s ∧ s < τ w := by
        intro u w hu hw huw hEq_seg hsub_Δ hτu hτw hlt
        obtain ⟨hφ_Icc, _, _⟩ := hSegParam t ht u hu w hw huw hsub_Δ hlt
        have hφs_seg : φ s ∈ segment ℝ u w := hEq_seg ▸ hφ_inter
        rw [← hφ_Icc] at hφs_seg
        rcases hφs_seg with ⟨s', hs'_Icc, hs'_eq⟩
        have hs'_I : s' ∈ I :=
          ⟨le_trans (hS_sub (τ u) hτu).1.1 hs'_Icc.1,
            le_trans hs'_Icc.2 (hS_sub (τ w) hτw).1.2⟩
        have hs_eq : s' = s := hInj hs'_I hs hs'_eq
        rw [hs_eq] at hs'_Icc
        refine ⟨?_, ?_⟩
        · rcases eq_or_lt_of_le hs'_Icc.1 with hEq_l | hlt_l
          · exact absurd (hEq_l ▸ hτu) hs_not
          · exact hlt_l
        · rcases eq_or_lt_of_le hs'_Icc.2 with hEq_r | hlt_r
          · exact absurd (hEq_r.symm ▸ hτw) hs_not
          · exact hlt_r
      rcases lt_or_gt_of_ne hτ_ne with hlt | hgt
      · obtain ⟨h1, h2⟩ := hAux u₀ w₀ hu₀_t hw₀_t huw₀ hSeg hseg_sub_Δ hτu₀_S hτw₀_S hlt
        exact ⟨t, ht, u₀, hu₀_t, w₀, hw₀_t, huw₀, hseg_sub_Δ, hτu₀_S, hτw₀_S, h1, h2⟩
      · have hSeg' : annTriSet t ∩ Δ = segment ℝ w₀ u₀ := by rwa [segment_symm]
        have hseg_sub_Δ' : segment ℝ w₀ u₀ ⊆ Δ := by rwa [segment_symm]
        obtain ⟨h1, h2⟩ := hAux w₀ u₀ hw₀_t hu₀_t huw₀.symm hSeg' hseg_sub_Δ' hτw₀_S hτu₀_S hgt
        exact ⟨t, ht, w₀, hw₀_t, u₀, hu₀_t, huw₀.symm, hseg_sub_Δ', hτw₀_S, hτu₀_S, h1, h2⟩

  have h0_S : (0 : ℝ) ∈ S_τ := by
    by_contra h0_not
    obtain ⟨_, _, u, _, _, _, _, _, hτu_S, _, hτu_lt0, _⟩ :=
      hNonVert 0 ⟨le_rfl, zero_le_one⟩ h0_not
    linarith [(hS_sub (τ u) hτu_S).1.1]
  have h1_S : (1 : ℝ) ∈ S_τ := by
    by_contra h1_not
    obtain ⟨_, _, _, _, w, _, _, _, _, hτw_S, _, h1_lt_τw⟩ :=
      hNonVert 1 ⟨zero_le_one, le_rfl⟩ h1_not
    linarith [(hS_sub (τ w) hτw_S).1.2]

  let s_list : List ℝ := S_τ.sort (· ≤ ·)
  let γ : List R3 := s_list.map φ
  have hγ_len : γ.length = s_list.length := List.length_map _
  have hs_sorted : s_list.SortedLT := Finset.sortedLT_sort S_τ
  have hs_nodup : s_list.Nodup := S_τ.sort_nodup (· ≤ ·)
  have hs_mem : ∀ x : ℝ, x ∈ s_list ↔ x ∈ S_τ := fun x => S_τ.mem_sort (· ≤ ·)
  have hs_lt : ∀ {i j : ℕ} (hi : i < s_list.length) (hj : j < s_list.length),
      i < j → s_list[i]'hi < s_list[j]'hj :=
    fun _ _ hij => hs_sorted.getElem_lt_getElem_of_lt hij
  have hs_le : ∀ {i j : ℕ} (hi : i < s_list.length) (hj : j < s_list.length),
      i ≤ j → s_list[i]'hi ≤ s_list[j]'hj := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (hs_lt hi hj hlt)

  obtain ⟨i₀, hi₀, hs_i0⟩ := List.mem_iff_getElem.mp ((hs_mem 0).mpr h0_S)
  obtain ⟨i₁, hi₁, hs_i1⟩ := List.mem_iff_getElem.mp ((hs_mem 1).mpr h1_S)
  have hi0_ne_i1 : i₀ ≠ i₁ := by
    intro hEq
    subst hEq
    linarith
  have hs_len2 : 2 ≤ s_list.length := by omega
  have hγ_len2 : 2 ≤ γ.length := by rw [hγ_len]; exact hs_len2
  have hs0_lt : 0 < s_list.length := by omega
  have hsL_lt : s_list.length - 1 < s_list.length := by omega
  have hs_first : s_list[0]'hs0_lt = 0 := by
    have h0_mem : s_list[0]'hs0_lt ∈ S_τ :=
      (hs_mem _).mp (List.mem_iff_getElem.mpr ⟨0, hs0_lt, rfl⟩)
    have h_nonneg : (0 : ℝ) ≤ s_list[0]'hs0_lt := (hS_sub _ h0_mem).1.1
    have hi0_zero : i₀ = 0 := by
      by_contra hne
      linarith [hs_lt hs0_lt hi₀ (Nat.pos_of_ne_zero hne)]
    subst hi0_zero
    exact hs_i0
  have hs_last : s_list[s_list.length - 1]'hsL_lt = 1 := by
    have hL_mem : s_list[s_list.length - 1]'hsL_lt ∈ S_τ :=
      (hs_mem _).mp (List.mem_iff_getElem.mpr ⟨s_list.length - 1, hsL_lt, rfl⟩)
    have h_le1 : s_list[s_list.length - 1]'hsL_lt ≤ 1 := (hS_sub _ hL_mem).1.2
    have hi1_last : i₁ = s_list.length - 1 := by
      by_contra hne
      have hlt : i₁ < s_list.length - 1 := by omega
      linarith [hs_lt hi₁ hsL_lt hlt]
    subst hi1_last
    exact hs_i1

  have hγ_first : ∀ h0 : 0 < γ.length, γ[0]'h0 = φ 0 := by
    intro h0
    simp only [γ, List.getElem_map, hs_first]
  have hγ_last : ∀ hL : γ.length - 1 < γ.length, γ[γ.length - 1]'hL = φ 1 := by
    intro hL
    have hidx : γ.length - 1 = s_list.length - 1 := by rw [hγ_len]
    have hget : γ[γ.length - 1]'hL = φ (s_list[s_list.length - 1]'hsL_lt) := by
      simp only [γ, List.getElem_map, hidx]
    rw [hget, hs_last]

  have hNoBetween : ∀ (r : ℕ) (hr : r + 1 < s_list.length) (x : ℝ),
      x ∈ S_τ → ¬ (s_list[r]'(Nat.lt_of_succ_lt hr) < x ∧ x < s_list[r + 1]'hr) := by
    intro r hr x hx ⟨h1, h2⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp ((hs_mem x).mpr hx)
    by_cases hmr : m ≤ r
    · linarith [hs_le hm (Nat.lt_of_succ_lt hr) hmr]
    · have hrm1 : r + 1 ≤ m := by omega
      linarith [hs_le hr hm hrm1]

  have hConsec : ∀ (r : ℕ) (hr : r + 1 < s_list.length),
      let a := γ[r]'(by rw [hγ_len]; exact Nat.lt_of_succ_lt hr)
      let b := γ[r + 1]'(by rw [hγ_len]; exact hr)
      ((a, b) ∈ annDirEdges K ∧ (b, a) ∈ annDirEdges K) ∧
      φ '' Set.Icc (s_list[r]'(Nat.lt_of_succ_lt hr)) (s_list[r + 1]'hr) = segment ℝ a b := by
    intro r hr
    dsimp only
    have hr0 : r < s_list.length := Nat.lt_of_succ_lt hr
    set s_r : ℝ := s_list[r]'hr0
    set s_r1 : ℝ := s_list[r + 1]'hr
    have hlt_rr1 : s_r < s_r1 := hs_lt hr0 hr (Nat.lt_succ_self r)
    have hsr_S : s_r ∈ S_τ := (hs_mem s_r).mp (List.mem_iff_getElem.mpr ⟨r, hr0, rfl⟩)
    have hsr1_S : s_r1 ∈ S_τ := (hs_mem s_r1).mp (List.mem_iff_getElem.mpr ⟨r + 1, hr, rfl⟩)
    obtain ⟨hsr_I, hφsr_V⟩ := hS_sub s_r hsr_S
    obtain ⟨hsr1_I, hφsr1_V⟩ := hS_sub s_r1 hsr1_S
    let s_mid : ℝ := (s_r + s_r1) / 2
    have hmid_Ioo : s_r < s_mid ∧ s_mid < s_r1 :=
      ⟨by dsimp [s_mid]; linarith, by dsimp [s_mid]; linarith⟩
    have hmid_I : s_mid ∈ I := ⟨by linarith [hsr_I.1], by linarith [hsr1_I.2]⟩
    have hmid_not_S : s_mid ∉ S_τ := fun h => hNoBetween r hr s_mid h hmid_Ioo
    obtain ⟨t, ht, u, hu_t, w, hw_t, huw, hseg_Δ, hτu_S, hτw_S, hτu_lt, hlt_τw⟩ :=
      hNonVert s_mid hmid_I hmid_not_S
    have hτ_uw : τ u < τ w := lt_trans hτu_lt hlt_τw
    obtain ⟨hφ_Icc, _, hExcl_Ioo⟩ := hSegParam t ht u hu_t w hw_t huw hseg_Δ hτ_uw
    have hτu_le : τ u ≤ s_r := by
      by_contra hgt
      exact hNoBetween r hr (τ u) hτu_S ⟨not_le.mp hgt, lt_trans hτu_lt hmid_Ioo.2⟩
    have hsr1_le : s_r1 ≤ τ w := by
      by_contra hgt
      exact hNoBetween r hr (τ w) hτw_S ⟨lt_trans hmid_Ioo.1 hlt_τw, not_le.mp hgt⟩
    have hsr_le : s_r ≤ τ u := by
      by_contra hlt
      obtain ⟨hv_K, hv_Δ⟩ := (hV_iff (φ s_r)).mp hφsr_V
      have hτ_sr : τ (φ s_r) = s_r := hτ_left s_r hsr_I
      apply hExcl_Ioo (φ s_r) hv_K hv_Δ
      rw [hτ_sr]
      exact ⟨not_le.mp hlt, lt_trans hmid_Ioo.1 hlt_τw⟩
    have hτw_le : τ w ≤ s_r1 := by
      by_contra hlt
      obtain ⟨hv_K, hv_Δ⟩ := (hV_iff (φ s_r1)).mp hφsr1_V
      have hτ_sr1 : τ (φ s_r1) = s_r1 := hτ_left s_r1 hsr1_I
      apply hExcl_Ioo (φ s_r1) hv_K hv_Δ
      rw [hτ_sr1]
      exact ⟨lt_trans hτu_lt hmid_Ioo.2, not_le.mp hlt⟩
    have hτu_eq : τ u = s_r := le_antisymm hτu_le hsr_le
    have hτw_eq : τ w = s_r1 := le_antisymm hτw_le hsr1_le
    have hu_Γ : u ∈ Γ := by
      rw [← hSlice_Γ]
      exact ⟨⟨t, ht, subset_convexHull ℝ _ hu_t⟩, hseg_Δ (left_mem_segment ℝ u w)⟩
    have hw_Γ : w ∈ Γ := by
      rw [← hSlice_Γ]
      exact ⟨⟨t, ht, subset_convexHull ℝ _ hw_t⟩, hseg_Δ (right_mem_segment ℝ u w)⟩
    have hu_eq : γ[r]'(by rw [hγ_len]; exact hr0) = u := by
      calc γ[r]'(by rw [hγ_len]; exact hr0)
          = φ s_r := by simp [γ, s_r]
        _ = φ (τ u) := by rw [hτu_eq]
        _ = u := (hτ_right u hu_Γ).2
    have hw_eq : γ[r + 1]'(by rw [hγ_len]; exact hr) = w := by
      calc γ[r + 1]'(by rw [hγ_len]; exact hr)
          = φ s_r1 := by simp [γ, s_r1]
        _ = φ (τ w) := by rw [hτw_eq]
        _ = w := (hτ_right w hw_Γ).2
    rw [hu_eq, hw_eq, ← hτu_eq, ← hτw_eq]
    exact ⟨hBidir t ht u hu_t w hw_t huw hseg_Δ, hφ_Icc⟩

  refine ⟨γ, ?_, ?_, hγ_first, hγ_last⟩
  · rw [hSlice_Γ]
    apply Set.Subset.antisymm
    · rintro _ ⟨s, hs_I, rfl⟩
      by_cases hs_S : s ∈ S_τ
      · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp ((hs_mem s).mpr hs_S)
        by_cases hm1 : m + 1 < s_list.length
        · refine ⟨⟨m, by rw [hγ_len]; omega⟩, ?_⟩
          dsimp only
          rw [← (hConsec m hm1).2]
          exact ⟨s_list[m]'hm, ⟨le_rfl, le_of_lt (hs_lt hm hm1 (Nat.lt_succ_self m))⟩, rfl⟩
        · let r : ℕ := s_list.length - 2
          have hr1 : r + 1 < s_list.length := by dsimp [r]; omega
          have hr_eq : r + 1 = m := by dsimp [r]; omega
          refine ⟨⟨r, by rw [hγ_len]; dsimp [r]; omega⟩, ?_⟩
          dsimp only
          rw [← (hConsec r hr1).2]
          refine ⟨s_list[m]'hm, ?_, rfl⟩
          have hget_eq : s_list[m]'hm = s_list[r + 1]'hr1 := by simp only [hr_eq]
          rw [hget_eq]
          exact ⟨le_of_lt (hs_lt (Nat.lt_of_succ_lt hr1) hr1 (Nat.lt_succ_self r)), le_rfl⟩
      · obtain ⟨t, ht, u, hu_t, w, hw_t, huw, hseg_Δ, hτu_S, hτw_S, hτu_lt, hlt_τw⟩ :=
          hNonVert s hs_I hs_S
        obtain ⟨a, ha, hτu_eq⟩ := List.mem_iff_getElem.mp ((hs_mem (τ u)).mpr hτu_S)
        obtain ⟨b, hb, hτw_eq⟩ := List.mem_iff_getElem.mp ((hs_mem (τ w)).mpr hτw_S)
        have hτ_uw : τ u < τ w := lt_trans hτu_lt hlt_τw
        have hab : a < b := by
          by_contra hba
          linarith [hs_le hb ha (by omega)]
        have hb_eq : b = a + 1 := by
          by_contra hne
          have ha1_lt_b : a + 1 < b := by omega
          have ha1 : a + 1 < s_list.length := Nat.lt_trans ha1_lt_b hb
          have hsa1_S : s_list[a + 1]'ha1 ∈ S_τ :=
            (hs_mem _).mp (List.mem_iff_getElem.mpr ⟨a + 1, ha1, rfl⟩)
          obtain ⟨hsa1_I, hφsa1_V⟩ := hS_sub _ hsa1_S
          obtain ⟨hv_K, hv_Δ⟩ := (hV_iff _).mp hφsa1_V
          have hτ_sa1 : τ (φ (s_list[a + 1]'ha1)) = s_list[a + 1]'ha1 :=
            hτ_left _ hsa1_I
          have hExcl := (hSegParam t ht u hu_t w hw_t huw hseg_Δ hτ_uw).2.2
          apply hExcl (φ (s_list[a + 1]'ha1)) hv_K hv_Δ
          rw [hτ_sa1, ← hτu_eq, ← hτw_eq]
          exact ⟨hs_lt ha ha1 (Nat.lt_succ_self a), hs_lt ha1 hb ha1_lt_b⟩
        subst hb_eq
        refine ⟨⟨a, by rw [hγ_len]; omega⟩, ?_⟩
        dsimp only
        rw [← (hConsec a hb).2]
        exact ⟨s, ⟨le_of_lt (hτu_eq ▸ hτu_lt), le_of_lt (hτw_eq ▸ hlt_τw)⟩, rfl⟩
    · rintro z ⟨i, hz_seg⟩
      have hr : i.val + 1 < s_list.length := by have := i.isLt; omega
      rw [← (hConsec i.val hr).2] at hz_seg
      rcases hz_seg with ⟨s, ⟨hs_lo, hs_hi⟩, rfl⟩
      have hsr_I : s_list[i.val]'(Nat.lt_of_succ_lt hr) ∈ I :=
        (hS_sub _ ((hs_mem _).mp (List.mem_iff_getElem.mpr ⟨i.val, Nat.lt_of_succ_lt hr, rfl⟩))).1
      have hsr1_I : s_list[i.val + 1]'hr ∈ I :=
        (hS_sub _ ((hs_mem _).mp (List.mem_iff_getElem.mpr ⟨i.val + 1, hr, rfl⟩))).1
      exact ⟨s, ⟨le_trans hsr_I.1 hs_lo, le_trans hs_hi hsr1_I.2⟩, rfl⟩
  · refine ⟨hγ_len2, ?_, ?_, ?_, ?_,
      fun h0 => hγ_first h0 ▸ hBot,
      fun hL => hγ_last hL ▸ hTop, ?_⟩
    · exact hs_nodup.map_on (fun x hx y hy hEq =>
        hInj (hS_sub x ((hs_mem x).mp hx)).1 (hS_sub y ((hs_mem y).mp hy)).1 hEq)
    · intro v hv
      rcases List.mem_map.mp hv with ⟨s, hs, rfl⟩
      exact ((hV_iff _).mp (hS_sub s ((hs_mem s).mp hs)).2).1
    · intro i
      exact (hConsec i.val (by have := i.isLt; omega)).1
    · intro i j hij
      have hDirVerts : ∀ x y : R3, (x, y) ∈ annDirEdges K →
          ∃ t ∈ K, x ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧ y ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
        intro x y hxy
        rcases List.mem_flatMap.mp hxy with ⟨t, ht, hmem⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨t, ht, by simp, by simp⟩
        · exact ⟨t, ht, by simp, by simp⟩
        · exact ⟨t, ht, by simp, by simp⟩
      have hNoChordTri : ¬ ∃ t ∈ K,
          γ[i.val]'i.isLt ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧
          γ[j.val]'j.isLt ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
        rintro ⟨t, ht, hvi_t, hvj_t⟩
        have hi_s : i.val < s_list.length := by rw [← hγ_len]; exact i.isLt
        have hj_s : j.val < s_list.length := by rw [← hγ_len]; exact j.isLt
        have hi1_s : i.val + 1 < s_list.length := by omega
        set s_i : ℝ := s_list[i.val]'hi_s
        set s_i1 : ℝ := s_list[i.val + 1]'hi1_s
        set s_j : ℝ := s_list[j.val]'hj_s
        have h_lt1 : s_i < s_i1 := hs_lt hi_s hi1_s (Nat.lt_succ_self _)
        have h_lt2 : s_i1 < s_j := hs_lt hi1_s hj_s (by omega)
        have hsi_S : s_i ∈ S_τ := (hs_mem s_i).mp (List.mem_iff_getElem.mpr ⟨i.val, hi_s, rfl⟩)
        have hsi1_S : s_i1 ∈ S_τ := (hs_mem s_i1).mp (List.mem_iff_getElem.mpr ⟨i.val + 1, hi1_s, rfl⟩)
        have hsj_S : s_j ∈ S_τ := (hs_mem s_j).mp (List.mem_iff_getElem.mpr ⟨j.val, hj_s, rfl⟩)
        obtain ⟨hsi_I, hφsi_V⟩ := hS_sub s_i hsi_S
        obtain ⟨hsi1_I, hφsi1_V⟩ := hS_sub s_i1 hsi1_S
        obtain ⟨hsj_I, hφsj_V⟩ := hS_sub s_j hsj_S
        have hγi_eq : γ[i.val]'i.isLt = φ s_i := by simp [γ, s_i]
        have hγj_eq : γ[j.val]'j.isLt = φ s_j := by simp [γ, s_j]
        have hγi_Δ : γ[i.val]'i.isLt ∈ Δ := hγi_eq ▸ ((hV_iff _).mp hφsi_V).2
        have hγj_Δ : γ[j.val]'j.isLt ∈ Δ := hγj_eq ▸ ((hV_iff _).mp hφsj_V).2
        have hτ_i : τ (γ[i.val]'i.isLt) = s_i := by rw [hγi_eq]; exact hτ_left s_i hsi_I
        have hτ_j : τ (γ[j.val]'j.isLt) = s_j := by rw [hγj_eq]; exact hτ_left s_j hsj_I
        have hτ_ij : τ (γ[i.val]'i.isLt) < τ (γ[j.val]'j.isLt) := by
          rw [hτ_i, hτ_j]; exact lt_trans h_lt1 h_lt2
        have hne_ij : γ[i.val]'i.isLt ≠ γ[j.val]'j.isLt := fun hEq =>
          ne_of_lt hτ_ij (congrArg τ hEq)
        have hseg_ij : segment ℝ (γ[i.val]'i.isLt) (γ[j.val]'j.isLt) ⊆ Δ :=
          (hDichot t ht).2 _ hvi_t _ hvj_t hγi_Δ hγj_Δ
        obtain ⟨hv1_K, hv1_Δ⟩ := (hV_iff (φ s_i1)).mp hφsi1_V
        have hExcl := (hSegParam t ht _ hvi_t _ hvj_t hne_ij hseg_ij hτ_ij).2.2
        apply hExcl (φ s_i1) hv1_K hv1_Δ
        rw [hτ_left s_i1 hsi1_I, hτ_i, hτ_j]
        exact ⟨h_lt1, h_lt2⟩
      refine ⟨fun h1 => hNoChordTri (hDirVerts _ _ h1), fun h2 => ?_⟩
      obtain ⟨t, ht, hvj_t, hvi_t⟩ := hDirVerts _ _ h2
      exact hNoChordTri ⟨t, ht, hvi_t, hvj_t⟩
    · intro k hk0 hk1
      have hk_s : k.val < s_list.length := by rw [← hγ_len]; exact k.isLt
      have hk_lt_L : k.val < s_list.length - 1 := by omega
      have h0_lt_sk : 0 < s_list[k.val]'hk_s := hs_first ▸ hs_lt hs0_lt hk_s hk0
      have hsk_lt_1 : s_list[k.val]'hk_s < 1 := hs_last ▸ hs_lt hk_s hsL_lt hk_lt_L
      have hget : γ[k.val]'k.isLt = φ (s_list[k.val]'hk_s) := by simp only [γ, List.getElem_map]
      rw [hget]
      exact hInt _ ⟨h0_lt_sk, hsk_lt_1⟩


theorem prism_slice_planes_and_tri_dichotomy (_hPush1 : ∀ (p₀ p₁ p₂ : R3) (A : R3 →ᵃ[ℝ] R3),
      ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) →
      Set.InjOn A (convexHull ℝ ({p₀, p₁, p₂} : Set R3)) →
      ¬ Collinear ℝ ({A p₀, A p₁, A p₂} : Set R3))
    (h_tilde h_tilde_inv Ψ Ψ_inv : R3 → R3)
    (c₁ δ_x c_d t_cut : ℝ) (S₀ : Set R3) (A_trim : List (ℝ × ℝ))
    (hLeft_ht : ∀ x : R3, h_tilde_inv (h_tilde x) = x)
    (hcd_pos : 0 < c_d) (hcd_lt : c_d < c₁) (hδ_pos : 0 < δ_x)
    (ht_cut : t_cut ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2))
    (hComp_S0 : IsCompact S₀)
    (hSub_S0 : S₀ ⊆ h_tilde '' {u : R3 | |u 0| ≤ c_d})
    (hPL : IsPLHomeoOn (pbPrismExtDom c₁ δ_x) (Ψ '' pbPrismExtDom c₁ δ_x) Ψ Ψ_inv)
    (hOpen_U : IsOpen (Ψ '' {u : R3 | |u 0| < c₁ + (1 / 2 : ℝ) * δ_x ∧ |u 1| < 1 ∧ |u 2| < 7 / 8}))
    (hOut_c1 : ∀ u ∈ pbPrismExtDom c₁ δ_x, c₁ < |u 0| → c₁ < |h_tilde_inv (Ψ u) 0|)
    (hLen_At : 2 ≤ A_trim.length)
    (hAt_dom : ∀ q ∈ polyChainSet2D A_trim, |q.1| ≤ c_d ∧ |q.2| < 1) :
    let Δ := (fun q : ℝ × ℝ => Ψ (BraidClosure.mkR3 q.1 q.2 t_cut)) ''
      (Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1)
    S₀ ∩ Δ = (fun q : ℝ × ℝ => Ψ (BraidClosure.mkR3 q.1 q.2 t_cut)) '' polyChainSet2D A_trim →
    ∃ planes : List (R3 × ℝ),
      ∀ K : List AnnTri3,
        IsOrientedTriSurf2 K →
        annSurfCarrier K = S₀ →
        (∀ t ∈ K, ∀ p ∈ planes,
          (∀ y ∈ annTriSet t, inner ℝ p.1 y ≤ p.2) ∨
          (∀ y ∈ annTriSet t, p.2 ≤ inner ℝ p.1 y)) →
        ∀ t ∈ K,
          (annTriSet t ∩ Δ = ∅ ∨
            (∃ v ∈ ({t.1, t.2.1, t.2.2} : Set R3), annTriSet t ∩ Δ = {v}) ∨
            (∃ u ∈ ({t.1, t.2.1, t.2.2} : Set R3), ∃ w ∈ ({t.1, t.2.1, t.2.2} : Set R3),
              u ≠ w ∧ annTriSet t ∩ Δ = segment ℝ u w)) ∧
          (∀ u ∈ ({t.1, t.2.1, t.2.2} : Set R3), ∀ w ∈ ({t.1, t.2.1, t.2.2} : Set R3),
            u ∈ Δ → w ∈ Δ → segment ℝ u w ⊆ Δ) :=
by
  classical
  intro Δ hSlice
  have _ := hcd_pos
  have _ := hLen_At

  have hmk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := by
    intro a b c; simp [BraidClosure.mkR3]
  have hmk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := by
    intro a b c; simp [BraidClosure.mkR3]
  have hmk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := by
    intro a b c; simp [BraidClosure.mkR3]

  
  have hAxisInner : ∀ (j : Fin 3) (y : R3), inner ℝ (arrAxisVec j) y = y j := by
    intro j y
    fin_cases j <;>
      simp [PiLp.inner_apply, Fin.sum_univ_three, arrAxisVec, BraidClosure.mkR3]

  have hGridDiam : ∀ (R_box : ℝ) (N_grid : ℕ) (t : AnnTri3),
      0 < R_box → 1 ≤ N_grid →
      (∀ v ∈ ({t.1, t.2.1, t.2.2} : Set R3), ∀ j : Fin 3, |v j| ≤ R_box) →
      (∀ p ∈ arrGridPlanes R_box N_grid,
        (∀ y ∈ annTriSet t, inner ℝ p.1 y ≤ p.2) ∨
        (∀ y ∈ annTriSet t, p.2 ≤ inner ℝ p.1 y)) →
      ∀ y ∈ annTriSet t, ∀ z ∈ annTriSet t, dist y z ≤ 2 * (R_box / (N_grid : ℝ)) := by
    intro R_box N_grid t hR_pos hN_ge hBox hSign_t
    let η : ℝ := R_box / (N_grid : ℝ)
    have hN_pos_nat : 0 < N_grid := by omega
    have hN_pos : (0 : ℝ) < (N_grid : ℝ) := Nat.cast_pos.mpr hN_pos_nat
    have hN_ne : (N_grid : ℝ) ≠ 0 := ne_of_gt hN_pos
    have hη_pos : 0 < η := div_pos hR_pos hN_pos
    have hN_mul_η : (N_grid : ℝ) * η = R_box := mul_div_cancel₀ R_box hN_ne
    have hSpan : ∀ j : Fin 3,
        let m_j := min (t.1 j) (min (t.2.1 j) (t.2.2 j))
        let M_j := max (t.1 j) (max (t.2.1 j) (t.2.2 j))
        M_j - m_j ≤ η ∧ (∀ y ∈ annTriSet t, m_j ≤ y j ∧ y j ≤ M_j) := by
      intro j
      let m_j := min (t.1 j) (min (t.2.1 j) (t.2.2 j))
      let M_j := max (t.1 j) (max (t.2.1 j) (t.2.2 j))
      have hv_min : ∃ v ∈ ({t.1, t.2.1, t.2.2} : Set R3), v j = m_j := by
        rcases min_choice (t.1 j) (min (t.2.1 j) (t.2.2 j)) with h1 | h23
        · exact ⟨t.1, Or.inl rfl, h1.symm⟩
        · rcases min_choice (t.2.1 j) (t.2.2 j) with h2 | h3
          · exact ⟨t.2.1, Or.inr (Or.inl rfl), (h23.trans h2).symm⟩
          · exact ⟨t.2.2, Or.inr (Or.inr rfl), (h23.trans h3).symm⟩
      have hv_max : ∃ v ∈ ({t.1, t.2.1, t.2.2} : Set R3), v j = M_j := by
        rcases max_choice (t.1 j) (max (t.2.1 j) (t.2.2 j)) with h1 | h23
        · exact ⟨t.1, Or.inl rfl, h1.symm⟩
        · rcases max_choice (t.2.1 j) (t.2.2 j) with h2 | h3
          · exact ⟨t.2.1, Or.inr (Or.inl rfl), (h23.trans h2).symm⟩
          · exact ⟨t.2.2, Or.inr (Or.inr rfl), (h23.trans h3).symm⟩
      obtain ⟨v_min, hv_min_mem, hv_min_eq⟩ := hv_min
      obtain ⟨v_max, hv_max_mem, hv_max_eq⟩ := hv_max
      have hm_lo : -R_box ≤ m_j := by
        have hb := (abs_le.mp (hBox v_min hv_min_mem j)).1
        linarith
      have hM_hi : M_j ≤ R_box := by
        have hb := (abs_le.mp (hBox v_max hv_max_mem j)).2
        linarith
      have hDiff : M_j - m_j ≤ η := by
        by_contra hgt_not
        have hgt : m_j + η < M_j := by linarith
        let s : ℝ := (m_j + R_box) / η
        have hs_nonneg : 0 ≤ s := div_nonneg (by linarith) (le_of_lt hη_pos)
        have hs_lt : s < 2 * (N_grid : ℝ) - 1 := by
          rw [div_lt_iff₀ hη_pos]
          nlinarith [hN_mul_η]
        let q : ℤ := Int.floor s
        have hq_nonneg : 0 ≤ q := Int.floor_nonneg.mpr hs_nonneg
        let k : ℕ := q.toNat
        have hk_int : (k : ℤ) = q := Int.toNat_of_nonneg hq_nonneg
        have hk_real : (k : ℝ) = (q : ℝ) := by exact_mod_cast hk_int
        have hk_le_s : (k : ℝ) ≤ s := by rw [hk_real]; exact Int.floor_le s
        have hs_lt_k1 : s < (k : ℝ) + 1 := by rw [hk_real]; exact Int.lt_floor_add_one s
        have hk_lt_real : ((k + 1 : ℕ) : ℝ) < ((2 * N_grid : ℕ) : ℝ) := by
          push_cast
          linarith
        have hk1_lt_2N : k + 1 < 2 * N_grid := Nat.cast_lt.mp hk_lt_real
        let g_star : ℝ := -R_box + ((k + 1 : ℕ) : ℝ) * η
        have hp_mem : (arrAxisVec j, g_star) ∈ arrGridPlanes R_box N_grid := by
          simp only [arrGridPlanes, List.bind_eq_flatMap, List.pure_def,
            List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
            List.mem_range, List.mem_singleton]
          exact ⟨j, _, ⟨k + 1, by omega, rfl⟩, rfl⟩
        have hv_min_lt : v_min j < g_star := by
          have h1 : m_j + R_box < ((k : ℝ) + 1) * η := (div_lt_iff₀ hη_pos).mp hs_lt_k1
          dsimp [g_star]
          push_cast
          linarith
        have hg_lt_max : g_star < v_max j := by
          have h1 : (k : ℝ) * η ≤ m_j + R_box := (le_div_iff₀ hη_pos).mp hk_le_s
          dsimp [g_star]
          push_cast
          linarith
        rcases hSign_t (arrAxisVec j, g_star) hp_mem with hle | hge
        · have h := hle v_max (subset_convexHull ℝ _ hv_max_mem)
          rw [hAxisInner j v_max] at h
          linarith
        · have h := hge v_min (subset_convexHull ℝ _ hv_min_mem)
          rw [hAxisInner j v_min] at h
          linarith
      have hSlab : ∀ y ∈ annTriSet t, m_j ≤ y j ∧ y j ≤ M_j := by
        have hConv : Convex ℝ {y : R3 | m_j ≤ y j ∧ y j ≤ M_j} := by
          intro y₁ hy₁ y₂ hy₂ a c ha hc hac
          refine ⟨?_, ?_⟩
          · calc m_j = (a + c) * m_j := by rw [hac, one_mul]
              _ = a * m_j + c * m_j := by ring
              _ ≤ a * y₁ j + c * y₂ j :=
                  add_le_add (mul_le_mul_of_nonneg_left hy₁.1 ha)
                    (mul_le_mul_of_nonneg_left hy₂.1 hc)
              _ = (a • y₁ + c • y₂) j := by simp [smul_eq_mul]
          · calc (a • y₁ + c • y₂) j
                = a * y₁ j + c * y₂ j := by simp [smul_eq_mul]
              _ ≤ a * M_j + c * M_j :=
                  add_le_add (mul_le_mul_of_nonneg_left hy₁.2 ha)
                    (mul_le_mul_of_nonneg_left hy₂.2 hc)
              _ = (a + c) * M_j := by ring
              _ = M_j := by rw [hac, one_mul]
        have hSub : ({t.1, t.2.1, t.2.2} : Set R3) ⊆ {y : R3 | m_j ≤ y j ∧ y j ≤ M_j} := by
          rintro v (rfl | rfl | rfl)
          · exact ⟨min_le_left _ _, le_max_left _ _⟩
          · exact ⟨le_trans (min_le_right _ _) (min_le_left _ _),
                   le_trans (le_max_left _ _) (le_max_right _ _)⟩
          · exact ⟨le_trans (min_le_right _ _) (min_le_right _ _),
                   le_trans (le_max_right _ _) (le_max_right _ _)⟩
        exact convexHull_min hSub hConv
      exact ⟨hDiff, hSlab⟩
    intro y hy z hz
    have hCoordSq : ∀ j : Fin 3, (y j - z j) ^ 2 ≤ η ^ 2 := by
      intro j
      obtain ⟨hDiff_j, hSlab_j⟩ := hSpan j
      obtain ⟨hy_lo, hy_hi⟩ := hSlab_j y hy
      obtain ⟨hz_lo, hz_hi⟩ := hSlab_j z hz
      have habs : |y j - z j| ≤ η := abs_le.mpr ⟨by linarith, by linarith⟩
      have h0 : 0 ≤ |y j - z j| := abs_nonneg _
      have hsq : |y j - z j| ^ 2 ≤ η ^ 2 := by nlinarith
      simpa [sq_abs] using hsq
    rw [dist_eq_norm]
    have hnorm_sq : ‖y - z‖ ^ 2 = ∑ j : Fin 3, ‖(y - z).ofLp j‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (y - z)
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0 : ‖(y - z).ofLp 0‖ ^ 2 = (y 0 - z 0) ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
    have h1 : ‖(y - z).ofLp 1‖ ^ 2 = (y 1 - z 1) ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
    have h2 : ‖(y - z).ofLp 2‖ ^ 2 = (y 2 - z 2) ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
    have hc0 := hCoordSq 0
    have hc1 := hCoordSq 1
    have hc2 := hCoordSq 2
    have hnorm_nonneg : 0 ≤ ‖y - z‖ := norm_nonneg _
    nlinarith

  
  have hBary3 : ∀ (q₀ q₁ q₂ y : R3),
      y ∈ convexHull ℝ ({q₀, q₁, q₂} : Set R3) ↔
        ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧
          α₀ + α₁ + α₂ = 1 ∧ y = α₀ • q₀ + α₁ • q₁ + α₂ • q₂ := by
    intro q₀ q₁ q₂ y
    let S : Set R3 := {q₀, q₁, q₂}
    let C : Set R3 := {z : R3 | ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧
      α₀ + α₁ + α₂ = 1 ∧ z = α₀ • q₀ + α₁ • q₁ + α₂ • q₂}
    constructor
    · have hSub : S ⊆ C := by
        rintro v (rfl | rfl | rfl)
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hConv : Convex ℝ C := by
        rintro x₁ ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαs, rfl⟩
          x₂ ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβs, rfl⟩ a c ha hc hac
        refine ⟨a * α₀ + c * β₀, a * α₁ + c * β₁, a * α₂ + c * β₂,
          add_nonneg (mul_nonneg ha hα₀) (mul_nonneg hc hβ₀),
          add_nonneg (mul_nonneg ha hα₁) (mul_nonneg hc hβ₁),
          add_nonneg (mul_nonneg ha hα₂) (mul_nonneg hc hβ₂),
          by nlinarith, ?_⟩
        module
      exact fun hy => convexHull_min hSub hConv hy
    · rintro ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαs, rfl⟩
      by_cases h1 : α₀ = 1
      · have hα₁_z : α₁ = 0 := by linarith
        have hα₂_z : α₂ = 0 := by linarith
        rw [h1, hα₁_z, hα₂_z]
        simp only [one_smul, zero_smul, add_zero]
        exact subset_convexHull ℝ S (Or.inl rfl)
      · have hs_pos : 0 < 1 - α₀ := by
          have hle : α₀ ≤ 1 := by linarith
          exact sub_pos.mpr (lt_of_le_of_ne hle h1)
        let s : ℝ := 1 - α₀
        have hs_ne : s ≠ 0 := ne_of_gt hs_pos
        let q' : R3 := (α₁ / s) • q₁ + (α₂ / s) • q₂
        have hq'_mem : q' ∈ convexHull ℝ S :=
          (convex_convexHull ℝ S) (subset_convexHull ℝ S (Or.inr (Or.inl rfl)))
            (subset_convexHull ℝ S (Or.inr (Or.inr rfl)))
            (div_nonneg hα₁ (le_of_lt hs_pos)) (div_nonneg hα₂ (le_of_lt hs_pos))
            (by dsimp [s]; rw [← add_div, show α₁ + α₂ = 1 - α₀ by linarith, div_self hs_ne])
        have hEq : α₀ • q₀ + α₁ • q₁ + α₂ • q₂ = α₀ • q₀ + s • q' := by
          dsimp [q']
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs_ne,
              mul_div_cancel₀ _ hs_ne, add_assoc]
        rw [hEq]
        exact (convex_convexHull ℝ S) (subset_convexHull ℝ S (Or.inl rfl)) hq'_mem
          hα₀ (le_of_lt hs_pos) (by dsimp [s]; ring)

  have hTriDichot : ∀ (t : AnnTri3) (w : R3) (b : ℝ),
      ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) →
      ((∀ y ∈ annTriSet t, inner ℝ w y ≤ b) ∨ (∀ y ∈ annTriSet t, b ≤ inner ℝ w y)) →
      ¬ (inner ℝ w t.1 = b ∧ inner ℝ w t.2.1 = b ∧ inner ℝ w t.2.2 = b) →
      {y ∈ annTriSet t | inner ℝ w y = b} = ∅ ∨
        (∃ v ∈ ({t.1, t.2.1, t.2.2} : Set R3), {y ∈ annTriSet t | inner ℝ w y = b} = {v}) ∨
        (∃ u ∈ ({t.1, t.2.1, t.2.2} : Set R3), ∃ v ∈ ({t.1, t.2.1, t.2.2} : Set R3),
          u ≠ v ∧ {y ∈ annTriSet t | inner ℝ w y = b} = segment ℝ u v) := by
    intro t w₀ b₀ hNonCol hSign_wb hNotAll₀
    have hp01 : t.1 ≠ t.2.1 := by
      intro hEq
      refine hNonCol ((collinear_pair ℝ t.1 t.2.2).subset ?_)
      rintro x (rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inl hEq.symm
      · exact Or.inr rfl
    have hp12 : t.2.1 ≠ t.2.2 := by
      intro hEq
      refine hNonCol ((collinear_pair ℝ t.1 t.2.1).subset ?_)
      rintro x (rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr hEq.symm
    have hp02 : t.1 ≠ t.2.2 := by
      intro hEq
      refine hNonCol ((collinear_pair ℝ t.1 t.2.1).subset ?_)
      rintro x (rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inl hEq.symm
    have hOneZero : ∀ (q₀ q₁ q₂ w : R3) (b : ℝ),
        inner ℝ w q₀ = b → b < inner ℝ w q₁ → b < inner ℝ w q₂ →
        {y ∈ convexHull ℝ ({q₀, q₁, q₂} : Set R3) | inner ℝ w y = b} = {q₀} := by
      intro q₀ q₁ q₂ w b hq₀ hq₁ hq₂
      ext y
      constructor
      · rintro ⟨hy_hull, hy_eq⟩
        obtain ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβs, rfl⟩ := (hBary3 q₀ q₁ q₂ y).mp hy_hull
        have hlin : inner ℝ w (β₀ • q₀ + β₁ • q₁ + β₂ • q₂) - b =
            β₀ * (inner ℝ w q₀ - b) + β₁ * (inner ℝ w q₁ - b) + β₂ * (inner ℝ w q₂ - b) := by
          calc inner ℝ w (β₀ • q₀ + β₁ • q₁ + β₂ • q₂) - b
              = β₀ * inner ℝ w q₀ + β₁ * inner ℝ w q₁ + β₂ * inner ℝ w q₂ -
                  (β₀ + β₁ + β₂) * b := by
                rw [inner_add_right, inner_add_right, inner_smul_right,
                    inner_smul_right, inner_smul_right, hβs, one_mul]
            _ = β₀ * (inner ℝ w q₀ - b) + β₁ * (inner ℝ w q₁ - b) +
                  β₂ * (inner ℝ w q₂ - b) := by ring
        have hβ₁_z : β₁ = 0 := by nlinarith
        have hβ₂_z : β₂ = 0 := by nlinarith
        have hβ₀_o : β₀ = 1 := by linarith
        rw [Set.mem_singleton_iff, hβ₀_o, hβ₁_z, hβ₂_z]
        simp
      · intro hy_mem
        rw [Set.mem_singleton_iff] at hy_mem
        rw [hy_mem]
        exact ⟨subset_convexHull ℝ ({q₀, q₁, q₂} : Set R3) (Or.inl rfl), hq₀⟩
    have hTwoZero : ∀ (q₀ q₁ q₂ w : R3) (b : ℝ),
        inner ℝ w q₀ = b → inner ℝ w q₁ = b → b < inner ℝ w q₂ →
        {y ∈ convexHull ℝ ({q₀, q₁, q₂} : Set R3) | inner ℝ w y = b} = segment ℝ q₀ q₁ := by
      intro q₀ q₁ q₂ w b hq₀ hq₁ hq₂
      ext y
      constructor
      · rintro ⟨hy_hull, hy_eq⟩
        obtain ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβs, rfl⟩ := (hBary3 q₀ q₁ q₂ y).mp hy_hull
        have hlin : inner ℝ w (β₀ • q₀ + β₁ • q₁ + β₂ • q₂) - b =
            β₀ * (inner ℝ w q₀ - b) + β₁ * (inner ℝ w q₁ - b) + β₂ * (inner ℝ w q₂ - b) := by
          calc inner ℝ w (β₀ • q₀ + β₁ • q₁ + β₂ • q₂) - b
              = β₀ * inner ℝ w q₀ + β₁ * inner ℝ w q₁ + β₂ * inner ℝ w q₂ -
                  (β₀ + β₁ + β₂) * b := by
                rw [inner_add_right, inner_add_right, inner_smul_right,
                    inner_smul_right, inner_smul_right, hβs, one_mul]
            _ = β₀ * (inner ℝ w q₀ - b) + β₁ * (inner ℝ w q₁ - b) +
                  β₂ * (inner ℝ w q₂ - b) := by ring
        have hβ₂_z : β₂ = 0 := by nlinarith
        have hβ₀_eq : β₀ = 1 - β₁ := by linarith
        rw [segment_eq_image]
        refine ⟨β₁, ⟨hβ₁, by linarith⟩, ?_⟩
        dsimp
        rw [hβ₀_eq, hβ₂_z]
        simp
      · intro hy_seg
        refine ⟨segment_subset_convexHull (s := ({q₀, q₁, q₂} : Set R3))
          (Or.inl rfl) (Or.inr (Or.inl rfl)) hy_seg, ?_⟩
        rw [segment_eq_image] at hy_seg
        rcases hy_seg with ⟨θ, _, rfl⟩
        dsimp
        rw [inner_add_right, inner_smul_right, inner_smul_right, hq₀, hq₁]
        ring
    have hGeCase : ∀ (w : R3) (b : ℝ),
        (∀ y ∈ annTriSet t, b ≤ inner ℝ w y) →
        ¬ (inner ℝ w t.1 = b ∧ inner ℝ w t.2.1 = b ∧ inner ℝ w t.2.2 = b) →
        {y ∈ annTriSet t | inner ℝ w y = b} = ∅ ∨
          (∃ v ∈ ({t.1, t.2.1, t.2.2} : Set R3), {y ∈ annTriSet t | inner ℝ w y = b} = {v}) ∨
          (∃ u ∈ ({t.1, t.2.1, t.2.2} : Set R3), ∃ v ∈ ({t.1, t.2.1, t.2.2} : Set R3),
            u ≠ v ∧ {y ∈ annTriSet t | inner ℝ w y = b} = segment ℝ u v) := by
      intro w b hGe hNotAll
      have hd₀ : b ≤ inner ℝ w t.1 := hGe t.1 (subset_convexHull ℝ _ (Or.inl rfl))
      have hd₁ : b ≤ inner ℝ w t.2.1 := hGe t.2.1 (subset_convexHull ℝ _ (Or.inr (Or.inl rfl)))
      have hd₂ : b ≤ inner ℝ w t.2.2 := hGe t.2.2 (subset_convexHull ℝ _ (Or.inr (Or.inr rfl)))
      have hPerm_102 : ({t.2.1, t.1, t.2.2} : Set R3) = {t.1, t.2.1, t.2.2} := by
        ext x; simp; tauto
      have hPerm_201 : ({t.2.2, t.1, t.2.1} : Set R3) = {t.1, t.2.1, t.2.2} := by
        ext x; simp; tauto
      have hPerm_021 : ({t.1, t.2.2, t.2.1} : Set R3) = {t.1, t.2.1, t.2.2} := by
        ext x; simp; tauto
      have hPerm_120 : ({t.2.1, t.2.2, t.1} : Set R3) = {t.1, t.2.1, t.2.2} := by
        ext x; simp; tauto
      rcases eq_or_lt_of_le hd₀ with heq₀ | hlt₀ <;>
        rcases eq_or_lt_of_le hd₁ with heq₁ | hlt₁ <;>
        rcases eq_or_lt_of_le hd₂ with heq₂ | hlt₂
      · exact False.elim (hNotAll ⟨heq₀.symm, heq₁.symm, heq₂.symm⟩)
      · exact Or.inr (Or.inr ⟨t.1, Or.inl rfl, t.2.1, Or.inr (Or.inl rfl), hp01,
          hTwoZero t.1 t.2.1 t.2.2 w b heq₀.symm heq₁.symm hlt₂⟩)
      · right; right
        refine ⟨t.1, Or.inl rfl, t.2.2, Or.inr (Or.inr rfl), hp02, ?_⟩
        unfold annTriSet
        rw [← hPerm_021]
        exact hTwoZero t.1 t.2.2 t.2.1 w b heq₀.symm heq₂.symm hlt₁
      · exact Or.inr (Or.inl ⟨t.1, Or.inl rfl,
          hOneZero t.1 t.2.1 t.2.2 w b heq₀.symm hlt₁ hlt₂⟩)
      · right; right
        refine ⟨t.2.1, Or.inr (Or.inl rfl), t.2.2, Or.inr (Or.inr rfl), hp12, ?_⟩
        unfold annTriSet
        rw [← hPerm_120]
        exact hTwoZero t.2.1 t.2.2 t.1 w b heq₁.symm heq₂.symm hlt₀
      · right; left
        refine ⟨t.2.1, Or.inr (Or.inl rfl), ?_⟩
        unfold annTriSet
        rw [← hPerm_102]
        exact hOneZero t.2.1 t.1 t.2.2 w b heq₁.symm hlt₀ hlt₂
      · right; left
        refine ⟨t.2.2, Or.inr (Or.inr rfl), ?_⟩
        unfold annTriSet
        rw [← hPerm_201]
        exact hOneZero t.2.2 t.1 t.2.1 w b heq₂.symm hlt₀ hlt₁
      · left
        ext y
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨hy_hull, hy_eq⟩
        obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαs, rfl⟩ := (hBary3 t.1 t.2.1 t.2.2 y).mp hy_hull
        have hlin : inner ℝ w (α₀ • t.1 + α₁ • t.2.1 + α₂ • t.2.2) - b =
            α₀ * (inner ℝ w t.1 - b) + α₁ * (inner ℝ w t.2.1 - b) + α₂ * (inner ℝ w t.2.2 - b) := by
          calc inner ℝ w (α₀ • t.1 + α₁ • t.2.1 + α₂ • t.2.2) - b
              = α₀ * inner ℝ w t.1 + α₁ * inner ℝ w t.2.1 + α₂ * inner ℝ w t.2.2 -
                  (α₀ + α₁ + α₂) * b := by
                rw [inner_add_right, inner_add_right, inner_smul_right,
                    inner_smul_right, inner_smul_right, hαs, one_mul]
            _ = α₀ * (inner ℝ w t.1 - b) + α₁ * (inner ℝ w t.2.1 - b) +
                  α₂ * (inner ℝ w t.2.2 - b) := by ring
        have hp₀ : 0 ≤ α₀ * (inner ℝ w t.1 - b) := mul_nonneg hα₀ (by linarith)
        have hp₁ : 0 ≤ α₁ * (inner ℝ w t.2.1 - b) := mul_nonneg hα₁ (by linarith)
        have hp₂ : 0 ≤ α₂ * (inner ℝ w t.2.2 - b) := mul_nonneg hα₂ (by linarith)
        have hpos_or : 0 < α₀ ∨ 0 < α₁ ∨ 0 < α₂ := by
          by_contra! hle
          linarith
        rcases hpos_or with ha0 | ha1 | ha2
        · have : 0 < α₀ * (inner ℝ w t.1 - b) := mul_pos ha0 (by linarith)
          linarith
        · have : 0 < α₁ * (inner ℝ w t.2.1 - b) := mul_pos ha1 (by linarith)
          linarith
        · have : 0 < α₂ * (inner ℝ w t.2.2 - b) := mul_pos ha2 (by linarith)
          linarith
    rcases hSign_wb with hLe | hGe
    · have hGe_neg : ∀ y ∈ annTriSet t, -b₀ ≤ inner ℝ (-w₀) y := by
        intro y hy
        rw [inner_neg_left]
        linarith [hLe y hy]
      have hNotAll_neg : ¬ (inner ℝ (-w₀) t.1 = -b₀ ∧
          inner ℝ (-w₀) t.2.1 = -b₀ ∧ inner ℝ (-w₀) t.2.2 = -b₀) := by
        rintro ⟨h0, h1, h2⟩
        rw [inner_neg_left] at h0 h1 h2
        exact hNotAll₀ ⟨by linarith, by linarith, by linarith⟩
      have hSetEq : {y ∈ annTriSet t | inner ℝ (-w₀) y = -b₀} =
          {y ∈ annTriSet t | inner ℝ w₀ y = b₀} := by
        ext y
        constructor <;> rintro ⟨hy, h⟩ <;> refine ⟨hy, ?_⟩
        · rw [inner_neg_left] at h; linarith
        · rw [inner_neg_left]; linarith
      have hRes := hGeCase (-w₀) (-b₀) hGe_neg hNotAll_neg
      rwa [hSetEq] at hRes
    · exact hGeCase w₀ b₀ hGe hNotAll₀

  
  have hNoSegCover : ∀ (u₀ u₁ u₂ : R3) (N : ℕ) (segA segB : Fin N → R3),
      ¬ Collinear ℝ ({u₀, u₁, u₂} : Set R3) →
      ¬ (convexHull ℝ ({u₀, u₁, u₂} : Set R3) ⊆ ⋃ i : Fin N, segment ℝ (segA i) (segB i)) := by
    intro u₀ u₁ u₂ N segA segB hNonCol hSub
    have hTwoPt : ∀ (L : AffineSubspace ℝ R3) (a b : R3) (t₁ t₂ : ℝ),
        t₁ ≠ t₂ →
        (1 - t₁) • a + t₁ • b ∈ L →
        (1 - t₂) • a + t₂ • b ∈ L →
        a ∈ L ∧ b ∈ L := by
      intro L a b t₁ t₂ ht hq₁ hq₂
      have hvsub : ((1 - t₂) • a + t₂ • b) -ᵥ ((1 - t₁) • a + t₁ • b) ∈ L.direction :=
        AffineSubspace.vsub_mem_direction hq₂ hq₁
      have hvsub_eq : ((1 - t₂) • a + t₂ • b) -ᵥ ((1 - t₁) • a + t₁ • b) =
          (t₂ - t₁) • (b - a) := by
        rw [vsub_eq_sub]
        module
      rw [hvsub_eq] at hvsub
      have hdt_ne : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr ht.symm
      have hba : b - a ∈ L.direction := by
        have hsm := L.direction.smul_mem (t₂ - t₁)⁻¹ hvsub
        rwa [smul_smul, inv_mul_cancel₀ hdt_ne, one_smul] at hsm
      have ha_mem : a ∈ L := by
        have hv := AffineSubspace.vadd_mem_of_mem_direction (L.direction.smul_mem (-t₁) hba) hq₁
        have heq : (-t₁) • (b - a) +ᵥ ((1 - t₁) • a + t₁ • b) = a := by
          rw [vadd_eq_add]
          module
        rwa [heq] at hv
      have hb_mem : b ∈ L := by
        have hv := AffineSubspace.vadd_mem_of_mem_direction (L.direction.smul_mem (1 - t₁) hba) hq₁
        have heq : (1 - t₁) • (b - a) +ᵥ ((1 - t₁) • a + t₁ • b) = b := by
          rw [vadd_eq_add]
          module
        rwa [heq] at hv
      exact ⟨ha_mem, hb_mem⟩
    let D : ℝ := (N : ℝ) + 2
    have hD_pos : 0 < D := by
      have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      dsimp [D]; linarith
    have hD_ne : D ≠ 0 := ne_of_gt hD_pos
    let θ : Fin (N + 1) → ℝ := fun k => ((k.val : ℝ) + 1) / D
    have hθ_bds : ∀ k : Fin (N + 1), 0 ≤ θ k ∧ θ k ≤ 1 ∧ 0 ≤ 1 - θ k := by
      intro k
      have hk_nonneg : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg k.val
      have hk_le : (k.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
      have h0 : 0 ≤ θ k := div_nonneg (by linarith) (le_of_lt hD_pos)
      have h1 : θ k ≤ 1 := (div_le_one hD_pos).mpr (by dsimp [D]; linarith)
      exact ⟨h0, h1, by linarith⟩
    have hθ_ne : ∀ {k₁ k₂ : Fin (N + 1)}, k₁ ≠ k₂ → θ k₁ ≠ θ k₂ := by
      intro k₁ k₂ hne hEq
      have hnum : (k₁.val : ℝ) + 1 = (k₂.val : ℝ) + 1 := by
        dsimp [θ] at hEq
        exact mul_right_cancel₀ hD_ne ((div_eq_div_iff hD_ne hD_ne).mp hEq)
      have hval : (k₁.val : ℝ) = (k₂.val : ℝ) := by linarith
      have hnat : k₁.val = k₂.val := Nat.cast_inj.mp hval
      exact hne (Fin.ext hnat)
    let U_set : Set R3 := {u₀, u₁, u₂}
    let pRay : Fin (N + 1) → R3 := fun m => (1 - θ m) • u₁ + θ m • u₂
    let zGrid : Fin (N + 1) → Fin (N + 1) → R3 := fun m j => (1 - θ j) • u₀ + θ j • pRay m
    have hp_mem : ∀ m : Fin (N + 1), pRay m ∈ convexHull ℝ U_set := by
      intro m
      obtain ⟨h0, _, h10⟩ := hθ_bds m
      exact (convex_convexHull ℝ U_set)
        (subset_convexHull ℝ U_set (Or.inr (Or.inl rfl)))
        (subset_convexHull ℝ U_set (Or.inr (Or.inr rfl)))
        h10 h0 (by ring)
    have hz_mem : ∀ m j : Fin (N + 1), zGrid m j ∈ convexHull ℝ U_set := by
      intro m j
      obtain ⟨h0, _, h10⟩ := hθ_bds j
      exact (convex_convexHull ℝ U_set)
        (subset_convexHull ℝ U_set (Or.inl rfl))
        (hp_mem m) h10 h0 (by ring)
    let L_of : Fin N → AffineSubspace ℝ R3 := fun i => affineSpan ℝ ({segA i, segB i} : Set R3)
    have hGridLine : ∀ m j : Fin (N + 1), ∃ i : Fin N, zGrid m j ∈ L_of i := by
      intro m j
      rcases Set.mem_iUnion.mp (hSub (hz_mem m j)) with ⟨i, hi_seg⟩
      rw [← convexHull_pair (𝕜 := ℝ)] at hi_seg
      exact ⟨i, convexHull_subset_affineSpan ({segA i, segB i} : Set R3) hi_seg⟩
    let rGrid : Fin (N + 1) → Fin (N + 1) → Fin N := fun m j => (hGridLine m j).choose
    have hrGrid : ∀ m j : Fin (N + 1), zGrid m j ∈ L_of (rGrid m j) :=
      fun m j => (hGridLine m j).choose_spec
    have hCard_lt : Fintype.card (Fin N) < Fintype.card (Fin (N + 1)) := by
      simp only [Fintype.card_fin]
      omega
    have hRayLine : ∀ m : Fin (N + 1), ∃ i : Fin N, u₀ ∈ L_of i ∧ pRay m ∈ L_of i := by
      intro m
      obtain ⟨j₁, j₂, hj_ne, hr_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (rGrid m) hCard_lt
      have hz₁ : zGrid m j₁ ∈ L_of (rGrid m j₁) := hrGrid m j₁
      have hz₂ : zGrid m j₂ ∈ L_of (rGrid m j₁) := hr_eq ▸ hrGrid m j₂
      exact ⟨rGrid m j₁, hTwoPt (L_of (rGrid m j₁)) u₀ (pRay m) (θ j₁) (θ j₂) (hθ_ne hj_ne) hz₁ hz₂⟩
    let rRay : Fin (N + 1) → Fin N := fun m => (hRayLine m).choose
    have hrRay : ∀ m : Fin (N + 1), u₀ ∈ L_of (rRay m) ∧ pRay m ∈ L_of (rRay m) :=
      fun m => (hRayLine m).choose_spec
    obtain ⟨m₁, m₂, hm_ne, hm_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt rRay hCard_lt
    let i_star : Fin N := rRay m₁
    have hu₀_L : u₀ ∈ L_of i_star := (hrRay m₁).1
    have hp₁_L : pRay m₁ ∈ L_of i_star := (hrRay m₁).2
    have hp₂_L : pRay m₂ ∈ L_of i_star := by
      dsimp [i_star]
      rw [hm_eq]
      exact (hrRay m₂).2
    obtain ⟨hu₁_L, hu₂_L⟩ := hTwoPt (L_of i_star) u₁ u₂ (θ m₁) (θ m₂) (hθ_ne hm_ne) hp₁_L hp₂_L
    have hCol5 : Collinear ℝ ({u₀, u₁, u₂, segA i_star, segB i_star} : Set R3) :=
      collinear_insert_insert_insert_of_mem_affineSpan_pair hu₀_L hu₁_L hu₂_L
    refine hNonCol (hCol5.subset ?_)
    rintro x (rfl | rfl | rfl) <;> simp

  
  obtain ⟨R₀, hS0_ball⟩ := hComp_S0.isBounded.subset_closedBall (0 : R3)
  let B : ℝ := max R₀ 0 + 1
  have hB_pos : 0 < B := by
    have : 0 ≤ max R₀ 0 := le_max_right R₀ 0
    dsimp [B]; linarith
  have hS0_box : ∀ y ∈ S₀, ∀ j : Fin 3, |y j| ≤ B := by
    intro y hy j
    have hy_norm : ‖y‖ ≤ R₀ := by
      have hm := hS0_ball hy
      rwa [Metric.mem_closedBall, dist_zero_right] at hm
    have hj_le : |y j| ≤ ‖y‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y j
    have hR0_le : R₀ ≤ max R₀ 0 := le_max_left R₀ 0
    dsimp [B]; linarith

  have hComp_chain : IsCompact (polyChainSet2D A_trim) := by
    unfold polyChainSet2D
    refine isCompact_iUnion fun i => ?_
    rw [← convexHull_pair (𝕜 := ℝ)]
    exact Set.Finite.isCompact_convexHull (𝕜 := ℝ) ((Set.finite_singleton _).insert _)

  let lift : ℝ × ℝ → R3 := fun q => BraidClosure.mkR3 q.1 q.2 t_cut
  let ι : ℝ × ℝ → R3 := fun q => Ψ (lift q)
  have hCont_lift : Continuous lift := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun j => ?_)
    fin_cases j <;> dsimp [BraidClosure.mkR3]
    · exact continuous_fst
    · exact continuous_snd
    · exact continuous_const

  let P_ext : Set R3 := pbPrismExtDom c₁ δ_x
  let U_dom : Set R3 := {u : R3 | |u 0| < c₁ + (1 / 2 : ℝ) * δ_x ∧ |u 1| < 1 ∧ |u 2| < 7 / 8}
  let U_open : Set R3 := Ψ '' U_dom
  have hUdom_sub_Pext : U_dom ⊆ P_ext := by
    rintro u ⟨h0, h1, h2⟩
    exact ⟨le_of_lt h0, le_of_lt h1, by linarith⟩

  have hMaps_Udom : Set.MapsTo lift (polyChainSet2D A_trim) U_dom := by
    intro q hq
    obtain ⟨hq1, hq2⟩ := hAt_dom q hq
    refine ⟨?_, ?_, ?_⟩
    · dsimp [lift]; rw [hmk0]; linarith
    · dsimp [lift]; rw [hmk1]; exact hq2
    · dsimp [lift]; rw [hmk2]; exact abs_lt.mpr ⟨by linarith [ht_cut.1], by linarith [ht_cut.2]⟩

  have hMaps_Pext : Set.MapsTo lift (polyChainSet2D A_trim) P_ext :=
    fun q hq => hUdom_sub_Pext (hMaps_Udom hq)

  obtain ⟨⟨hCont_Ψ, _⟩, ⟨_, cells_inv, hPart_inv, hAff_inv⟩, _, _, hLeft_Ψ, hRight_Ψ⟩ := hPL
  have hCont_ι : ContinuousOn ι (polyChainSet2D A_trim) :=
    hCont_Ψ.comp hCont_lift.continuousOn hMaps_Pext

  let Γ : Set R3 := S₀ ∩ Δ
  have hΓ_eq : Γ = ι '' polyChainSet2D A_trim := hSlice
  have hComp_Γ : IsCompact Γ := by
    rw [hΓ_eq]
    exact hComp_chain.image_of_continuousOn hCont_ι
  have hΓ_sub_U : Γ ⊆ U_open := by
    rw [hΓ_eq]
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨lift q, hMaps_Udom hq, rfl⟩

  obtain ⟨δ_sep, hδ_sep_pos, hLeb⟩ :=
    lebesgue_number_lemma_of_metric (ι := Unit) (c := fun _ => U_open)
      hComp_Γ (fun _ => hOpen_U) (by rw [Set.iUnion_const]; exact hΓ_sub_U)
  have hBall_U : ∀ z₀ ∈ Γ, Metric.ball z₀ δ_sep ⊆ U_open := by
    intro z₀ hz₀
    obtain ⟨_, hsub⟩ := hLeb z₀ hz₀
    exact hsub

  let N_grid : ℕ := Nat.ceil (2 * B / δ_sep) + 1
  have hN_grid_ge : 1 ≤ N_grid := by dsimp [N_grid]; omega
  have hN_grid_pos : (0 : ℝ) < (N_grid : ℝ) := by
    exact_mod_cast (show 0 < N_grid by omega)
  have hDiam_lt_sep : 2 * (B / (N_grid : ℝ)) < δ_sep := by
    have hceil : 2 * B / δ_sep ≤ (Nat.ceil (2 * B / δ_sep) : ℝ) := Nat.le_ceil _
    have hlt_N : 2 * B / δ_sep < (N_grid : ℝ) := by
      dsimp [N_grid]; push_cast; linarith
    have hmul : 2 * B < (N_grid : ℝ) * δ_sep := (div_lt_iff₀ hδ_sep_pos).mp hlt_N
    rw [show 2 * (B / (N_grid : ℝ)) = (2 * B) / (N_grid : ℝ) by ring]
    exact (div_lt_iff₀ hN_grid_pos).mpr (by linarith)

  let e₀ : R3 := BraidClosure.mkR3 1 0 0
  let e₁ : R3 := BraidClosure.mkR3 0 1 0
  let e₂ : R3 := BraidClosure.mkR3 0 0 1
  let wOf : (R3 →ᵃ[ℝ] R3) → R3 := fun A =>
    BraidClosure.mkR3 ((A.linear e₀) 2) ((A.linear e₁) 2) ((A.linear e₂) 2)
  let bOf : (R3 →ᵃ[ℝ] R3) → ℝ := fun A => t_cut - (A 0) 2

  have hAff0 : ∀ (A : R3 →ᵃ[ℝ] R3) (y : R3), A y = A.linear y + A 0 := by
    intro A y
    have hy_vadd : y = y +ᵥ (0 : R3) := by rw [vadd_eq_add, add_zero]
    conv_lhs => rw [hy_vadd]
    rw [AffineMap.map_vadd, vadd_eq_add]

  have hAffCoord2 : ∀ (A : R3 →ᵃ[ℝ] R3) (y : R3),
      (A y) 2 = inner ℝ (wOf A) y + (A 0) 2 := by
    intro A y
    have hy_decomp : y = (y 0) • e₀ + (y 1) • e₁ + (y 2) • e₂ := by
      ext j
      fin_cases j <;> simp [e₀, e₁, e₂, BraidClosure.mkR3]
    have hlin2 : (A.linear y) 2 = inner ℝ (wOf A) y := by
      conv_lhs => rw [hy_decomp]
      rw [map_add, map_add, map_smul, map_smul, map_smul]
      simp [wOf, PiLp.inner_apply, Fin.sum_univ_three, BraidClosure.mkR3]
    rw [hAff0 A y]
    simp [hlin2]

  let B_of : ∀ H ∈ cells_inv, R3 →ᵃ[ℝ] R3 := fun H hH => (hAff_inv H hH).choose
  have hB_spec : ∀ (H : PolyCell3) (hH : H ∈ cells_inv),
      Set.EqOn Ψ_inv (B_of H hH) (polyCellSet H) :=
    fun H hH => (hAff_inv H hH).choose_spec

  let planes_level : List (R3 × ℝ) :=
    cells_inv.attach.map (fun h => (wOf (B_of h.1 h.2), bOf (B_of h.1 h.2)))
  let planes : List (R3 × ℝ) := arrGridPlanes B N_grid ++ cells_inv.flatten ++ planes_level

  have hCentHull : ∀ t : AnnTri3, triCentroid t ∈ annTriSet t := by
    intro t
    refine (hBary3 t.1 t.2.1 t.2.2 (triCentroid t)).mpr
      ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    unfold triCentroid
    module

  have hCentHalf : ∀ (t : AnnTri3) (w : R3) (b : ℝ),
      ((∀ y ∈ annTriSet t, inner ℝ w y ≤ b) ∨ (∀ y ∈ annTriSet t, b ≤ inner ℝ w y)) →
      inner ℝ w (triCentroid t) ≤ b →
      ∀ y ∈ annTriSet t, inner ℝ w y ≤ b := by
    intro t w b hOr hCent
    rcases hOr with hle | hge
    · exact hle
    · have h1 := hge t.1 (subset_convexHull ℝ _ (Or.inl rfl))
      have h2 := hge t.2.1 (subset_convexHull ℝ _ (Or.inr (Or.inl rfl)))
      have h3 := hge t.2.2 (subset_convexHull ℝ _ (Or.inr (Or.inr rfl)))
      have hAvg : inner ℝ w (triCentroid t) =
          (1 / 3 : ℝ) * (inner ℝ w t.1 + inner ℝ w t.2.1 + inner ℝ w t.2.2) := by
        unfold triCentroid
        rw [inner_smul_right, inner_add_right, inner_add_right]
      have hConv : Convex ℝ {y : R3 | inner ℝ w y ≤ b} := by
        intro y₁ hy₁ y₂ hy₂ a c ha hc hac
        change inner ℝ w (a • y₁ + c • y₂) ≤ b
        calc inner ℝ w (a • y₁ + c • y₂)
            = a * inner ℝ w y₁ + c * inner ℝ w y₂ := by
              rw [inner_add_right, inner_smul_right, inner_smul_right]
          _ ≤ a * b + c * b :=
              add_le_add (mul_le_mul_of_nonneg_left hy₁ ha) (mul_le_mul_of_nonneg_left hy₂ hc)
          _ = (a + c) * b := by ring
          _ = b := by rw [hac, one_mul]
      have hSub : ({t.1, t.2.1, t.2.2} : Set R3) ⊆ {y : R3 | inner ℝ w y ≤ b} := by
        rintro v (rfl | rfl | rfl) <;> change inner ℝ w _ ≤ b <;> linarith
      exact convexHull_min hSub hConv

  refine ⟨planes, fun K hOri hCar hSign_K t ht => ?_⟩
  have ht_sub_S0 : annTriSet t ⊆ S₀ := by
    intro y hy
    rw [← hCar]
    exact ⟨t, ht, hy⟩

  
  have hLocal : ∀ z₀ ∈ annTriSet t ∩ Δ,
      ∃ (H : PolyCell3) (hH : H ∈ cells_inv),
        let B_H := B_of H hH
        annTriSet t ⊆ Ψ '' P_ext ∧
        Set.EqOn Ψ_inv B_H (annTriSet t) ∧
        Set.InjOn B_H (annTriSet t) ∧
        ((∀ y ∈ annTriSet t, inner ℝ (wOf B_H) y ≤ bOf B_H) ∨
          (∀ y ∈ annTriSet t, bOf B_H ≤ inner ℝ (wOf B_H) y)) ∧
        (∀ y ∈ annTriSet t, y ∈ Δ ↔ inner ℝ (wOf B_H) y = bOf B_H) := by
    rintro z₀ ⟨hz₀_tri, hz₀_Δ⟩
    have hz₀_Γ : z₀ ∈ Γ := ⟨ht_sub_S0 hz₀_tri, hz₀_Δ⟩
    have ht_box : ∀ v ∈ ({t.1, t.2.1, t.2.2} : Set R3), ∀ j : Fin 3, |v j| ≤ B :=
      fun v hv => hS0_box v (ht_sub_S0 (subset_convexHull ℝ _ hv))
    have hSign_grid : ∀ p ∈ arrGridPlanes B N_grid,
        (∀ y ∈ annTriSet t, inner ℝ p.1 y ≤ p.2) ∨
        (∀ y ∈ annTriSet t, p.2 ≤ inner ℝ p.1 y) := by
      intro p hp
      exact hSign_K t ht p (List.mem_append_left _ (List.mem_append_left _ hp))
    have ht_in_U : annTriSet t ⊆ U_open := by
      intro y hy
      have hdist_le : dist y z₀ ≤ 2 * (B / (N_grid : ℝ)) :=
        hGridDiam B N_grid t hB_pos hN_grid_ge ht_box hSign_grid y hy z₀ hz₀_tri
      have hy_ball : y ∈ Metric.ball z₀ δ_sep :=
        Metric.mem_ball.mpr (lt_of_le_of_lt hdist_le hDiam_lt_sep)
      exact hBall_U z₀ hz₀_Γ hy_ball
    have ht_in_Pext : annTriSet t ⊆ Ψ '' P_ext :=
      fun y hy => Set.image_mono hUdom_sub_Pext (ht_in_U hy)
    have hΔ_iff_inv : ∀ y ∈ annTriSet t, y ∈ Δ ↔ (Ψ_inv y) 2 = t_cut := by
      intro y hy
      constructor
      · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
        have hq_ext : lift q ∈ P_ext := by
          refine ⟨?_, ?_, ?_⟩
          · dsimp [lift]; rw [hmk0]; linarith [abs_le.mpr hq1]
          · dsimp [lift]; rw [hmk1]; exact abs_le.mpr hq2
          · dsimp [lift]; rw [hmk2]; exact abs_le.mpr ⟨by linarith [ht_cut.1], by linarith [ht_cut.2]⟩
        change (Ψ_inv (Ψ (lift q))) 2 = t_cut
        rw [hLeft_Ψ (lift q) hq_ext]
        exact hmk2 q.1 q.2 t_cut
      · intro hy2
        rcases ht_in_U hy with ⟨u, hu_U, rfl⟩
        have hu_ext : u ∈ P_ext := hUdom_sub_Pext hu_U
        have hu_eq : Ψ_inv (Ψ u) = u := hLeft_Ψ u hu_ext
        have hu2 : u 2 = t_cut := by rwa [hu_eq] at hy2
        have hu1_abs : |u 1| ≤ 1 := le_of_lt hu_U.2.1
        rcases hSub_S0 (ht_sub_S0 hy) with ⟨v, hv_cd, hv_eq⟩
        have hinv0_le : |h_tilde_inv (Ψ u) 0| ≤ c_d := by
          rw [← hv_eq, hLeft_ht]
          exact hv_cd
        have hu0_abs : |u 0| ≤ c₁ := by
          by_contra hu0_gt
          have hgt : c₁ < |u 0| := not_le.mp hu0_gt
          have hinv_gt : c₁ < |h_tilde_inv (Ψ u) 0| := hOut_c1 u hu_ext hgt
          linarith
        have hu_lift : lift (u 0, u 1) = u := by
          ext j
          fin_cases j <;> simp [lift, BraidClosure.mkR3, hu2]
        refine ⟨(u 0, u 1), ⟨abs_le.mp hu0_abs, abs_le.mp hu1_abs⟩, ?_⟩
        change Ψ (lift (u 0, u 1)) = Ψ u
        rw [hu_lift]
    have hg_img : triCentroid t ∈ Ψ '' P_ext := ht_in_Pext (hCentHull t)
    rw [hPart_inv.2.2] at hg_img
    rcases hg_img with ⟨H, hH, hgH⟩
    have ht_in_H : annTriSet t ⊆ polyCellSet H := by
      intro y hy p hp
      have hp_planes : p ∈ planes :=
        List.mem_append_left _ (List.mem_append_right _ (List.mem_flatten.mpr ⟨H, hH, hp⟩))
      exact hCentHalf t p.1 p.2 (hSign_K t ht p hp_planes) (hgH p hp) y hy
    let B_H := B_of H hH
    have hEq_BH : Set.EqOn Ψ_inv B_H (annTriSet t) := (hB_spec H hH).mono ht_in_H
    have hInj_BH : Set.InjOn B_H (annTriSet t) := by
      intro y₁ hy₁ y₂ hy₂ hEq
      have hinv_eq : Ψ_inv y₁ = Ψ_inv y₂ := by
        rw [hEq_BH hy₁, hEq_BH hy₂, hEq]
      calc y₁ = Ψ (Ψ_inv y₁) := (hRight_Ψ y₁ (ht_in_Pext hy₁)).symm
        _ = Ψ (Ψ_inv y₂) := by rw [hinv_eq]
        _ = y₂ := hRight_Ψ y₂ (ht_in_Pext hy₂)
    have hp_lvl : (wOf B_H, bOf B_H) ∈ planes := by
      refine List.mem_append_right _ ?_
      exact List.mem_map.mpr ⟨⟨H, hH⟩, List.mem_attach _ _, rfl⟩
    have hSign_lvl := hSign_K t ht (wOf B_H, bOf B_H) hp_lvl
    refine ⟨H, hH, ht_in_Pext, hEq_BH, hInj_BH, hSign_lvl, fun y hy => ?_⟩
    rw [hΔ_iff_inv y hy, hEq_BH hy, hAffCoord2 B_H y]
    dsimp [bOf]
    constructor <;> intro h <;> linarith

  constructor
  · 
    by_cases hNe : (annTriSet t ∩ Δ).Nonempty
    · obtain ⟨z₀, hz₀⟩ := hNe
      obtain ⟨H, hH, _, hEq_BH, hInj_BH, hSign_lvl, hΔ_iff⟩ := hLocal z₀ hz₀
      let B_H := B_of H hH
      have hInter_eq : annTriSet t ∩ Δ = {y ∈ annTriSet t | inner ℝ (wOf B_H) y = bOf B_H} := by
        ext y
        exact ⟨fun ⟨hy, hΔ⟩ => ⟨hy, (hΔ_iff y hy).mp hΔ⟩,
               fun ⟨hy, hEq⟩ => ⟨hy, (hΔ_iff y hy).mpr hEq⟩⟩
      have hNotAll : ¬ (inner ℝ (wOf B_H) t.1 = bOf B_H ∧
          inner ℝ (wOf B_H) t.2.1 = bOf B_H ∧ inner ℝ (wOf B_H) t.2.2 = bOf B_H) := by
        rintro ⟨h0, h1, h2⟩
        have hAllZero : ∀ y ∈ annTriSet t, inner ℝ (wOf B_H) y = bOf B_H := by
          intro y hy
          obtain ⟨α₀, α₁, α₂, _, _, _, hαs, rfl⟩ := (hBary3 t.1 t.2.1 t.2.2 y).mp hy
          rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
              h0, h1, h2]
          calc α₀ * bOf B_H + α₁ * bOf B_H + α₂ * bOf B_H
              = (α₀ + α₁ + α₂) * bOf B_H := by ring
            _ = bOf B_H := by rw [hαs, one_mul]
        have ht_sub_Γ : annTriSet t ⊆ ι '' polyChainSet2D A_trim := by
          rw [← hSlice]
          exact fun y hy => ⟨ht_sub_S0 hy, (hΔ_iff y hy).mpr (hAllZero y hy)⟩
        have hNonCol_img : ¬ Collinear ℝ ({B_H t.1, B_H t.2.1, B_H t.2.2} : Set R3) :=
          _hPush1 t.1 t.2.1 t.2.2 B_H (hOri.2.2.1 t ht) hInj_BH
        let N_seg : ℕ := A_trim.length - 1
        let segA : Fin N_seg → R3 := fun i =>
          lift (A_trim[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
        let segB : Fin N_seg → R3 := fun i =>
          lift (A_trim[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))
        refine hNoSegCover (B_H t.1) (B_H t.2.1) (B_H t.2.2) N_seg segA segB hNonCol_img ?_
        intro u hu
        obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαs, rfl⟩ :=
          (hBary3 (B_H t.1) (B_H t.2.1) (B_H t.2.2) u).mp hu
        let y : R3 := α₀ • t.1 + α₁ • t.2.1 + α₂ • t.2.2
        have hy_tri : y ∈ annTriSet t :=
          (hBary3 t.1 t.2.1 t.2.2 y).mpr ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαs, rfl⟩
        have hBHy : B_H y = α₀ • B_H t.1 + α₁ • B_H t.2.1 + α₂ • B_H t.2.2 := by
          dsimp [y]
          rw [hAff0 B_H, hAff0 B_H t.1, hAff0 B_H t.2.1, hAff0 B_H t.2.2,
              map_add, map_add, map_smul, map_smul, map_smul]
          calc α₀ • B_H.linear t.1 + α₁ • B_H.linear t.2.1 + α₂ • B_H.linear t.2.2 + B_H 0
              = α₀ • B_H.linear t.1 + α₁ • B_H.linear t.2.1 + α₂ • B_H.linear t.2.2 +
                  (α₀ + α₁ + α₂) • B_H 0 := by rw [hαs, one_smul]
            _ = α₀ • (B_H.linear t.1 + B_H 0) + α₁ • (B_H.linear t.2.1 + B_H 0) +
                  α₂ • (B_H.linear t.2.2 + B_H 0) := by module
        rcases ht_sub_Γ hy_tri with ⟨q, hq_chain, hq_eq⟩
        have hlift_eq : α₀ • B_H t.1 + α₁ • B_H t.2.1 + α₂ • B_H t.2.2 = lift q := by
          calc α₀ • B_H t.1 + α₁ • B_H t.2.1 + α₂ • B_H t.2.2
              = B_H y := hBHy.symm
            _ = Ψ_inv y := (hEq_BH hy_tri).symm
            _ = Ψ_inv (Ψ (lift q)) := by dsimp [ι] at hq_eq; rw [← hq_eq]
            _ = lift q := hLeft_Ψ (lift q) (hMaps_Pext hq_chain)
        rw [hlift_eq]
        rcases Set.mem_iUnion.mp hq_chain with ⟨i, hi_seg⟩
        rw [Set.mem_iUnion]
        refine ⟨i, ?_⟩
        rw [segment_eq_image] at hi_seg ⊢
        rcases hi_seg with ⟨θ, hθ, hq_seg⟩
        refine ⟨θ, hθ, ?_⟩
        dsimp [segA, segB]
        rw [← hq_seg]
        ext j
        (fin_cases j <;> simp [lift, BraidClosure.mkR3, smul_eq_mul]); ring
      have hRes := hTriDichot t (wOf B_H) (bOf B_H) (hOri.2.2.1 t ht) hSign_lvl hNotAll
      rwa [← hInter_eq] at hRes
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hNe)
  · 
    intro u hu_vert w hw_vert hu_Δ hw_Δ
    have hu_tri : u ∈ annTriSet t := subset_convexHull ℝ _ hu_vert
    have hw_tri : w ∈ annTriSet t := subset_convexHull ℝ _ hw_vert
    obtain ⟨H, hH, _, _, _, _, hΔ_iff⟩ := hLocal u ⟨hu_tri, hu_Δ⟩
    let B_H := B_of H hH
    have hu_eq : inner ℝ (wOf B_H) u = bOf B_H := (hΔ_iff u hu_tri).mp hu_Δ
    have hw_eq : inner ℝ (wOf B_H) w = bOf B_H := (hΔ_iff w hw_tri).mp hw_Δ
    intro y hy_seg
    have hy_tri : y ∈ annTriSet t := segment_subset_convexHull hu_vert hw_vert hy_seg
    rw [hΔ_iff y hy_tri]
    rw [segment_eq_image] at hy_seg
    rcases hy_seg with ⟨θ, _, rfl⟩
    dsimp
    rw [inner_add_right, inner_smul_right, inner_smul_right, hu_eq, hw_eq]
    ring


theorem collar_buffered_trim_and_slice_arc_extract (_hTK : PAOrientedToolkitProp)
    (_hCut : CutSurfByPlanesProp)
    (_hCollarInv : ∀ (X : Set R3) (b : R3 → R3),
      IsCompact X → IsPiecewiseAffineMapOn X b → Set.InjOn b X →
      ∃ b_inv : R3 → R3,
        IsPiecewiseAffineMapOn (b '' X) b_inv ∧
        (∀ u ∈ X, b_inv (b u) = u) ∧
        (∀ y ∈ b '' X, b (b_inv y) = y))
    (_hGPA_vec : ∀ (X : Set R3) (cells_X : List PolyCell3) (f₀ f₁ f₂ : R3 → ℝ),
      IsPolyCellPartition X cells_X →
      IsGlobalPA f₀ → IsGlobalPA f₁ → IsGlobalPA f₂ →
      IsPiecewiseAffineMapOn X (fun x => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)))
    (_hGPA_lat : (∀ (w : R3) (c : ℝ), IsGlobalPA (fun x => inner ℝ w x + c)) ∧
      (∀ (a : ℝ) (f : R3 → ℝ), IsGlobalPA f → IsGlobalPA (fun x => a * f x)) ∧
      (∀ f g : R3 → ℝ, IsGlobalPA f → IsGlobalPA g →
        IsGlobalPA (fun x => f x + g x) ∧
        IsGlobalPA (fun x => f x - g x) ∧
        IsGlobalPA (fun x => max (f x) (g x)) ∧
        IsGlobalPA (fun x => min (f x) (g x))))
    (_hRestrPA : ∀ (X Y : Set R3) (cells_X : List PolyCell3) (F : R3 → R3),
      IsPolyCellPartition X cells_X →
      X ⊆ Y →
      IsPiecewiseAffineMapOn Y F →
      IsPiecewiseAffineMapOn X F)
    (_hInjAff : pbInjAffineSurfProp)
    (_hPartChi : pbPartitionChiAddProp)
    (_hFrameZero : ∀ (c r₁ r₂ : ℝ) (T_cap : List AnnTri3),
      0 < r₁ →
      r₁ < r₂ →
      IsOrientedTriSurf2 T_cap →
      annSurfCarrier T_cap = planarFrame c r₁ r₂ →
      annBdryCarrier T_cap = planarFrameBdry c r₁ ∪ planarFrameBdry c r₂ →
      annNegTwoChi T_cap = 0)
    (η : ℝ) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (h_tilde h_tilde_inv Φ_m : R3 → R3)
    (Y_m : Set R3) (cells_Ym : List PolyCell3)
    (m : ℕ) (hm : 1 ≤ m)
    (hCont_ht : Continuous h_tilde)
    (hOpen_ht : IsOpen (h_tilde '' Set.univ))
    (hCont_inv : ContinuousOn h_tilde_inv (h_tilde '' Set.univ))
    (hLeft_ht : ∀ x : R3, h_tilde_inv (h_tilde x) = x)
    (hPA_ht : ∀ N : ℕ, 1 ≤ N →
      IsPiecewiseAffineMapOn
        {x : R3 | 1 - η ≤ |x 0| ∧ |x 0| ≤ 1 ∧ |x 1| ≤ (N : ℝ) ∧ |x 2| ≤ (N : ℝ)} h_tilde)
    (hComp_Y : IsCompact Y_m)
    (hPart_Y : IsPolyCellPartition Y_m cells_Ym)
    (hSub_Y : Y_m ⊆ h_tilde '' Set.univ)
    (hGPA_Φ : ∀ i : Fin 3, IsGlobalPA (fun z => Φ_m z i))
    (hY_props :
      let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
      let δ_x : ℝ := η / 16
      let R_m : ℝ := (4 * m : ℝ)
      h_tilde '' {x : R3 | |x 0| ≤ c₁ + 2 * δ_x ∧ max (|x 1|) (|x 2|) ≤ R_m + 1} ⊆ interior Y_m ∧
      (∀ x : R3, c₁ - 2 * δ_x ≤ |x 0| → |x 0| ≤ c₁ + 2 * δ_x → max (|x 1|) (|x 2|) ≤ R_m + 1 →
        Φ_m (h_tilde x) = x) ∧
      (∀ z ∈ Y_m, ∀ i : Fin 3, |Φ_m z i - h_tilde_inv z i| < min (η / 64) (1 / 4096)))
    (c_c c_flat c_mid c_d : ℝ)
    (ε_n t_cut : Fin 4 → Fin (128 * m - 1) → ℝ)
    (Ψ Ψ_inv : Fin 4 → Fin (128 * m - 1) → R3 → R3)
    (A_arcs : Fin 4 → Fin (128 * m - 1) → List (ℝ × ℝ))
    (K_clean₀ : List AnnTri3) :
    let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
    let δ_x : ℝ := η / 16
    let R_m : ℝ := (4 * m : ℝ)
    c_c = c₁ - (11 / 8 : ℝ) * δ_x →
    c_d = c₁ - (5 / 4 : ℝ) * δ_x →
    c_c ≤ c_flat → c_flat < c_mid → c_mid < c_d →
    K_clean₀ ≠ [] →
    IsOrientedTriSurf2 K_clean₀ →
    IsPreconnected (annSurfCarrier K_clean₀) →
    annNegTwoChi K_clean₀ = 0 →
    annBdryCarrier K_clean₀ =
      h_tilde '' {x : R3 | |x 0| = c₁ ∧ max (|x 1|) (|x 2|) = R_m} →
    annSurfCarrier K_clean₀ ⊆
      h_tilde '' {u : R3 | |u 0| ≤ c₁ ∧
        R_m - 9 / 1024 < max (|u 1|) (|u 2|) ∧ max (|u 1|) (|u 2|) < R_m + 9 / 1024} →
    {z : R3 | z ∈ annSurfCarrier K_clean₀ ∧ c_mid ≤ |h_tilde_inv z 0|} =
      h_tilde '' {x : R3 | c_mid ≤ |x 0| ∧ |x 0| ≤ c₁ ∧ max (|x 1|) (|x 2|) = R_m} →
    (∀ (side : Fin 4) (k : Fin (128 * m - 1)),
      let s_k : ℝ := -R_m + ((k.val + 1 : ℕ) : ℝ) / 16
      let Δ_sk := (fun q : ℝ × ℝ => Ψ side k (BraidClosure.mkR3 q.1 q.2 (t_cut side k))) ''
        (Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1)
      let A := A_arcs side k
      ε_n side k ∈ Set.Ioo (0 : ℝ) (1 / 512) ∧
      t_cut side k ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) ∧
      pbPrismChartSpec h_tilde h_tilde_inv c₁ δ_x R_m c_c c_d side s_k
        (ε_n side k) (Ψ side k) (Ψ_inv side k) c_flat ∧
      pbSimplePolyArc2D A ∧
      (∀ h0 : 0 < A.length, A[0]'h0 = (-c₁, 0)) ∧
      (∀ hL : A.length - 1 < A.length, A[A.length - 1]'hL = (c₁, 0)) ∧
      (∀ q ∈ polyChainSet2D A, |q.1| ≤ c₁ ∧ |q.2| < 1 ∧ (c_c ≤ |q.1| → q.2 = 0)) ∧
      ({q ∈ polyChainSet2D A | c_c ≤ |q.1|} =
        {q : ℝ × ℝ | c_c ≤ |q.1| ∧ |q.1| ≤ c₁ ∧ q.2 = 0}) ∧
      annSurfCarrier K_clean₀ ∩ Δ_sk =
        (fun q : ℝ × ℝ => Ψ side k (BraidClosure.mkR3 q.1 q.2 (t_cut side k))) ''
          polyChainSet2D A) →
    ∃ (K_clean K_core domTris_col : List AnnTri3) (γs : List (List R3)),
      K_clean ≠ [] ∧
      IsOrientedTriSurf2 K_clean ∧
      annSurfCarrier K_clean = annSurfCarrier K_clean₀ ∧
      K_core ≠ [] ∧
      IsOrientedTriSurf2 K_core ∧
      IsPreconnected (annSurfCarrier K_core) ∧
      annNegTwoChi K_core = 0 ∧
      annSurfCarrier K_core ⊆
        h_tilde '' {u : R3 | |u 0| ≤ c_d ∧ R_m / 2 < max (|u 1|) (|u 2|)} ∧
      IsPAOnTriSurf domTris_col
        {x : R3 | x ∈ sqTubeDom c₁ (0, 0) R_m ∧ c_d ≤ |x 0|} h_tilde ∧
      annSurfCarrier K_core ∪
        h_tilde '' {x : R3 | x ∈ sqTubeDom c₁ (0, 0) R_m ∧ c_d ≤ |x 0|} =
          annSurfCarrier K_clean ∧
      annBdryCarrier K_core =
        h_tilde '' {x : R3 | x ∈ sqTubeDom c₁ (0, 0) R_m ∧ |x 0| = c_d} ∧
      γs.length = 4 * (128 * m - 1) ∧
      (∀ i : Fin (4 * (128 * m - 1)), ∀ hi : i.val < γs.length,
        let idx := perimNeckAt m i
        let s_k : ℝ := -R_m + ((idx.2.val + 1 : ℕ) : ℝ) / 16
        let r_t : ℝ := 1 / 128 + ε_n idx.1 idx.2 * t_cut idx.1 idx.2
        let s_i : ℝ := neckCutPerimVal R_m idx.1 s_k r_t
        let Δ_i := (fun q : ℝ × ℝ =>
          Ψ idx.1 idx.2 (BraidClosure.mkR3 q.1 q.2 (t_cut idx.1 idx.2))) ''
            (Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1)
        annSurfCarrier K_core ∩ Δ_i = polyChain3D (γs[i.val]'hi) ∧
        IsChordlessSpanningArc K_core
          (h_tilde '' {x : R3 | x ∈ sqTubeDom c₁ (0, 0) R_m ∧ x 0 = -c_d})
          (h_tilde '' {x : R3 | x ∈ sqTubeDom c₁ (0, 0) R_m ∧ x 0 = c_d})
          (γs[i.val]'hi) ∧
        (∀ h0 : 0 < (γs[i.val]'hi).length,
          (γs[i.val]'hi)[0]'h0 = h_tilde (sqTubePerimPt (-c_d) (0, 0) R_m s_i)) ∧
        (∀ hL : (γs[i.val]'hi).length - 1 < (γs[i.val]'hi).length,
          (γs[i.val]'hi)[(γs[i.val]'hi).length - 1]'hL =
            h_tilde (sqTubePerimPt c_d (0, 0) R_m s_i))) :=
by
  classical
  intro c₁ δ_x R_m hcc_eq hcd_eq hcf_ge hcf_lt hcm_lt
    hKcl0_ne hKcl0_ori hKcl0_conn hKcl0_chi hKcl0_bdry hKcl0_sub hKcl0_col hSlices

  
  
  
  have hη_pos : 0 < η := hη.1
  have hη_lt : η < 1 / 2 := hη.2
  have hδ_pos : 0 < δ_x := by dsimp [δ_x]; linarith
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hRm_ge4 : (4 : ℝ) ≤ R_m := by dsimp [R_m]; linarith
  have hRm_pos : 0 < R_m := by linarith
  have hcc_pos : 0 < c_c := by rw [hcc_eq]; dsimp [c₁, δ_x]; linarith
  have hcc_lt_cd : c_c < c_d := by rw [hcc_eq, hcd_eq]; linarith
  have hcd_lt_c1 : c_d < c₁ := by rw [hcd_eq]; linarith
  have hcd_pos : 0 < c_d := lt_trans hcc_pos hcc_lt_cd
  have hc1_lt_1 : c₁ < 1 := by dsimp [c₁]; linarith
  have h1_sub_η_lt_cd : 1 - η < c_d := by rw [hcd_eq]; dsimp [c₁, δ_x]; linarith
  have hcc_lt_cm : c_c < c_mid := lt_of_le_of_lt hcf_ge hcf_lt
  have hcm_pos : 0 < c_mid := lt_trans hcc_pos hcc_lt_cm

  let c_b' : ℝ := 2 * c_d - c_mid
  have hcm_lt_cb' : c_mid < c_b' := by dsimp [c_b']; linarith
  have hcb'_lt_c1 : c_b' < c₁ := by
    dsimp [c_b']; rw [hcc_eq, hcd_eq] at *; linarith
  have hcut_eq_cd : (c_mid + c_b') / 2 = c_d := by dsimp [c_b']; ring

  have hmk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := by
    intro a b c; simp [BraidClosure.mkR3]
  have hmk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := by
    intro a b c; simp [BraidClosure.mkR3]
  have hmk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := by
    intro a b c; simp [BraidClosure.mkR3]

  obtain ⟨hCylZero, hSeed⟩ :=
    sq_tube_cyl_tri_surf_zero_chi_and_seed _hCut
      inj_affine_map_preserves_tri_surf_and_chi _hFrameZero

  obtain ⟨hY_cov, hY_id, hY_approx⟩ := hY_props

  have hKcl0_ann :
      IsSquareTubeAnnulus h_tilde h_tilde_inv c₁ c_mid c_b' (0, 0) R_m (9 / 1024) K_clean₀ := by
    refine ⟨hKcl0_ne, hKcl0_ori, hKcl0_conn, hKcl0_chi, ?_, ?_, ?_, ?_⟩
    · simpa only [sub_zero] using hKcl0_sub
    · intro z hz
      rcases lt_or_ge (|h_tilde_inv z 0|) c_mid with hlt | hge
      · exact Or.inl (lt_trans hlt hcm_lt_cb')
      · right
        have hz_col : z ∈ {w : R3 | w ∈ annSurfCarrier K_clean₀ ∧ c_mid ≤ |h_tilde_inv w 0|} :=
          ⟨hz, hge⟩
        rw [hKcl0_col] at hz_col
        rcases hz_col with ⟨x, ⟨hx0_cm, _, hxmax⟩, rfl⟩
        rw [hLeft_ht]
        exact ⟨hx0_cm, by simpa only [sub_zero] using hxmax⟩
    · simpa only [sub_zero] using hKcl0_col
    · simpa only [sub_zero] using hKcl0_bdry

  have hΦ_col : ∀ x : R3, c_mid ≤ |x 0| → |x 0| ≤ c₁ →
      max (|x 1 - (0 : ℝ)|) (|x 2 - (0 : ℝ)|) = R_m → Φ_m (h_tilde x) = x := by
    intro x hx_lo hx_hi hxmax
    simp only [sub_zero] at hxmax
    refine hY_id x ?_ ?_ (by linarith)
    · rw [hcc_eq] at hcc_lt_cm; dsimp [c₁, δ_x] at hcc_lt_cm ⊢; linarith
    · dsimp [c₁] at hx_hi; linarith

  have hΦ_mid : ∀ z ∈ annSurfCarrier K_clean₀,
      |h_tilde_inv z 0| < c_mid → |Φ_m z 0| < (3 * c_mid + c_b') / 4 := by
    intro z hz hlt_cm
    rcases hKcl0_sub hz with ⟨u, ⟨hu0_c1, _, hu_hi⟩, rfl⟩
    rw [hLeft_ht] at hlt_cm
    have hu_max_le : max (|u 1|) (|u 2|) ≤ R_m + 1 := by linarith
    have hthresh_gt : c_mid < (3 * c_mid + c_b') / 4 := by dsimp [c_b']; linarith
    by_cases hge_col : c₁ - 2 * δ_x ≤ |u 0|
    · have hEq : Φ_m (h_tilde u) = u :=
        hY_id u hge_col (by dsimp [c₁] at hu0_c1; linarith) hu_max_le
      rw [hEq]
      linarith
    · have hlt_col : |u 0| < c₁ - 2 * δ_x := not_le.mp hge_col
      have hz_in_Y : h_tilde u ∈ Y_m := by
        apply interior_subset
        apply hY_cov
        exact ⟨u, ⟨by dsimp [c₁] at hu0_c1; linarith, hu_max_le⟩, rfl⟩
      have herr : |Φ_m (h_tilde u) 0 - u 0| < η / 64 := by
        have h := hY_approx (h_tilde u) hz_in_Y 0
        rw [hLeft_ht] at h
        exact lt_of_lt_of_le h (min_le_left _ _)
      have htri : |Φ_m (h_tilde u) 0| ≤ |u 0| + |Φ_m (h_tilde u) 0 - u 0| := by
        calc |Φ_m (h_tilde u) 0| = |u 0 + (Φ_m (h_tilde u) 0 - u 0)| := by ring_nf
          _ ≤ |u 0| + |Φ_m (h_tilde u) 0 - u 0| := abs_add_le _ _
      rw [hcc_eq] at hcc_lt_cm
      dsimp [c₁, δ_x] at hlt_col hcc_lt_cm
      linarith

  obtain ⟨K_core₀, hKc0_ne, hKc0_ori, hKc0_conn, hKc0_chi, hKc0_car, hKc0_bdry, _⟩ :=
    sq_tube_annulus_buffered_core_trim _hCut _hPartChi
      inj_affine_map_preserves_tri_surf_and_chi hCylZero
      c₁ c_mid c_b' (0, 0) R_m (9 / 1024) h_tilde h_tilde_inv Φ_m K_clean₀
      hcm_pos hcm_lt_cb' hcb'_lt_c1 (by norm_num) (by linarith)
      hCont_ht hCont_inv hLeft_ht hGPA_Φ hKcl0_ann hΦ_col hΦ_mid
  dsimp only at hKc0_car hKc0_bdry
  rw [hcut_eq_cd] at hKc0_car hKc0_bdry
  simp only [sub_zero] at hKc0_bdry

  have hCompCarrier : ∀ S : List AnnTri3, IsCompact (annSurfCarrier S) := by
    intro S
    induction S with
    | nil =>
      have hEq : annSurfCarrier [] = ∅ := by ext z; simp [annSurfCarrier]
      rw [hEq]; exact isCompact_empty
    | cons t ts ih =>
      have hEq : annSurfCarrier (t :: ts) = annTriSet t ∪ annSurfCarrier ts := by
        ext z; simp [annSurfCarrier, List.mem_cons, or_and_right, exists_or]
      have hFin : ({t.1, t.2.1, t.2.2} : Set R3).Finite :=
        ((Set.finite_singleton t.2.2).insert t.2.1).insert t.1
      have hComp_t : IsCompact (annTriSet t) := by
        unfold annTriSet
        exact Set.Finite.isCompact_convexHull (𝕜 := ℝ) hFin
      rw [hEq]
      exact hComp_t.union ih

  have hComp_Kc0 : IsCompact (annSurfCarrier K_core₀) := hCompCarrier K_core₀

  have hKc0_sub_tube : annSurfCarrier K_core₀ ⊆
      h_tilde '' {u : R3 | |u 0| ≤ c_d ∧ R_m / 2 < max (|u 1|) (|u 2|)} := by
    intro z hz
    rw [hKc0_car] at hz
    rcases hKcl0_sub hz.1 with ⟨u, ⟨_, hlo, _⟩, rfl⟩
    have hu0_cd : |u 0| ≤ c_d := by
      have h := hz.2
      rwa [hLeft_ht] at h
    exact ⟨u, ⟨hu0_cd, by linarith⟩, rfl⟩

  have hKc0_sub_cd : annSurfCarrier K_core₀ ⊆ h_tilde '' {u : R3 | |u 0| ≤ c_d} := by
    intro z hz
    rcases hKc0_sub_tube hz with ⟨u, ⟨hu0, _⟩, rfl⟩
    exact ⟨u, hu0, rfl⟩

  
  
  
  let D_col : Set R3 := {x : R3 | x ∈ sqTubeDom c₁ (0, 0) R_m ∧ c_d ≤ |x 0|}
  obtain ⟨T_col₀, hOri_Tc0, hCar_Tc0⟩ :=
    hSeed c_d c₁ (0, 0) R_m hcd_pos hcd_lt_c1 hRm_pos

  let N_col : ℕ := 4 * m + 1
  obtain ⟨hCont_BN, cells_ht, hPart_ht, hAff_ht⟩ := hPA_ht N_col (by dsimp [N_col]; omega)
  have hSub_Dcol_BN : D_col ⊆
      {x : R3 | 1 - η ≤ |x 0| ∧ |x 0| ≤ 1 ∧ |x 1| ≤ (N_col : ℝ) ∧ |x 2| ≤ (N_col : ℝ)} := by
    rintro x ⟨⟨hx0_c1, hxmax⟩, hx0_cd⟩
    simp only [sub_zero] at hxmax
    have hx1 : |x 1| ≤ R_m := hxmax ▸ le_max_left _ _
    have hx2 : |x 2| ≤ R_m := hxmax ▸ le_max_right _ _
    have hN_ge : R_m ≤ (N_col : ℝ) := by dsimp [R_m, N_col]; push_cast; linarith
    exact ⟨by linarith, by linarith, le_trans hx1 hN_ge, le_trans hx2 hN_ge⟩

  let domTris_col : List AnnTri3 := cutSurfByPlanes cells_ht.flatten T_col₀
  obtain ⟨_, hOri_dom, hCar_dom, _, _, _, hSign_dom⟩ := _hCut cells_ht.flatten T_col₀ hOri_Tc0

  have hCentHull : ∀ t : AnnTri3, triCentroid t ∈ annTriSet t := by
    intro t
    let S₀ : Set R3 := {t.1, t.2.1, t.2.2}
    have hm12 : (1 / 2 : ℝ) • t.1 + (1 / 2 : ℝ) • t.2.1 ∈ convexHull ℝ S₀ :=
      (convex_convexHull ℝ S₀) (subset_convexHull ℝ S₀ (Or.inl rfl))
        (subset_convexHull ℝ S₀ (Or.inr (Or.inl rfl)))
        (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    have hm123 :
        (2 / 3 : ℝ) • ((1 / 2 : ℝ) • t.1 + (1 / 2 : ℝ) • t.2.1) + (1 / 3 : ℝ) • t.2.2 ∈
          convexHull ℝ S₀ :=
      (convex_convexHull ℝ S₀) hm12 (subset_convexHull ℝ S₀ (Or.inr (Or.inr rfl)))
        (a := (2 / 3 : ℝ)) (b := (1 / 3 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    have hEq : triCentroid t =
        (2 / 3 : ℝ) • ((1 / 2 : ℝ) • t.1 + (1 / 2 : ℝ) • t.2.1) + (1 / 3 : ℝ) • t.2.2 := by
      unfold triCentroid
      ext i; simp [smul_eq_mul]; ring
    rwa [hEq]

  have hCentHalf : ∀ (t : AnnTri3) (w : R3) (b : ℝ),
      ((∀ y ∈ annTriSet t, inner ℝ w y ≤ b) ∨ (∀ y ∈ annTriSet t, b ≤ inner ℝ w y)) →
      inner ℝ w (triCentroid t) ≤ b →
      ∀ y ∈ annTriSet t, inner ℝ w y ≤ b := by
    intro t w b hOr hCent
    rcases hOr with hle | hge
    · exact hle
    · have h1 := hge t.1 (subset_convexHull ℝ _ (Or.inl rfl))
      have h2 := hge t.2.1 (subset_convexHull ℝ _ (Or.inr (Or.inl rfl)))
      have h3 := hge t.2.2 (subset_convexHull ℝ _ (Or.inr (Or.inr rfl)))
      have hAvg : inner ℝ w (triCentroid t) =
          (1 / 3 : ℝ) * (inner ℝ w t.1 + inner ℝ w t.2.1 + inner ℝ w t.2.2) := by
        unfold triCentroid
        rw [inner_smul_right, inner_add_right, inner_add_right]
      have hConv : Convex ℝ {y : R3 | inner ℝ w y ≤ b} := by
        intro y₁ hy₁ y₂ hy₂ a c ha hc hac
        change inner ℝ w (a • y₁ + c • y₂) ≤ b
        calc inner ℝ w (a • y₁ + c • y₂)
            = a * inner ℝ w y₁ + c * inner ℝ w y₂ := by
              rw [inner_add_right, inner_smul_right, inner_smul_right]
          _ ≤ a * b + c * b :=
              add_le_add (mul_le_mul_of_nonneg_left hy₁ ha) (mul_le_mul_of_nonneg_left hy₂ hc)
          _ = (a + c) * b := by ring
          _ = b := by rw [hac, one_mul]
      have hSub : ({t.1, t.2.1, t.2.2} : Set R3) ⊆ {y : R3 | inner ℝ w y ≤ b} := by
        intro v hv
        rcases hv with rfl | rfl | rfl <;> change inner ℝ w _ ≤ b <;> linarith
      exact convexHull_min hSub hConv

  have hPA_dom : IsPAOnTriSurf domTris_col D_col h_tilde := by
    refine ⟨hOri_dom, hCar_dom.trans hCar_Tc0, hCont_BN.mono hSub_Dcol_BN, fun d hd => ?_⟩
    have hg_Dcol : triCentroid d ∈ D_col := by
      dsimp only [D_col]
      rw [← hCar_Tc0, ← hCar_dom]
      exact ⟨d, hd, hCentHull d⟩
    have hg_BN := hSub_Dcol_BN hg_Dcol
    rw [hPart_ht.2.2] at hg_BN
    rcases hg_BN with ⟨H, hH, hgH⟩
    obtain ⟨A_H, hAH⟩ := hAff_ht H hH
    have hSub_d : annTriSet d ⊆ polyCellSet H := fun y hy p hp => by
      have hp_flat : p ∈ cells_ht.flatten := List.mem_flatten.mpr ⟨H, hH, hp⟩
      exact hCentHalf d p.1 p.2 (hSign_dom d hd p hp_flat) (hgH p hp) y hy
    exact ⟨A_H, hAH.mono hSub_d⟩

  
  
  
  let M_tot : ℕ := 4 * (128 * m - 1)

  have hTrim_ex : ∀ i : Fin M_tot,
      let idx := perimNeckAt m i
      let A := A_arcs idx.1 idx.2
      ∃ (A_trim : List (ℝ × ℝ)) (α : ℝ → ℝ × ℝ),
        pbSimplePolyArc2D A_trim ∧
        {q ∈ polyChainSet2D A | |q.1| ≤ c_d} = polyChainSet2D A_trim ∧
        ContinuousOn α (Set.Icc (0 : ℝ) 1) ∧
        Set.InjOn α (Set.Icc (0 : ℝ) 1) ∧
        α '' Set.Icc (0 : ℝ) 1 = polyChainSet2D A_trim ∧
        α 0 = (-c_d, 0) ∧
        α 1 = (c_d, 0) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, |(α s).1| ≤ c_d ∧ |(α s).2| < 1) ∧
        (∀ s ∈ Set.Ioo (0 : ℝ) 1, |(α s).1| < c_d) := by
    intro i
    let idx := perimNeckAt m i
    obtain ⟨_, _, _, hSimp, hA0, hAL, hAdom, hAcol, _⟩ := hSlices idx.1 idx.2
    exact pb_simple_poly_arc_collar_trim_param c_c c_d c₁ (A_arcs idx.1 idx.2)
      hcc_pos hcc_lt_cd hcd_lt_c1 hSimp hA0 hAL hAdom hAcol

  let A_trim_of : Fin M_tot → List (ℝ × ℝ) := fun i => (hTrim_ex i).choose
  let α_of : Fin M_tot → ℝ → ℝ × ℝ := fun i => (hTrim_ex i).choose_spec.choose
  have hTrim_spec : ∀ i : Fin M_tot,
      let idx := perimNeckAt m i
      let A := A_arcs idx.1 idx.2
      pbSimplePolyArc2D (A_trim_of i) ∧
      {q ∈ polyChainSet2D A | |q.1| ≤ c_d} = polyChainSet2D (A_trim_of i) ∧
      ContinuousOn (α_of i) (Set.Icc (0 : ℝ) 1) ∧
      Set.InjOn (α_of i) (Set.Icc (0 : ℝ) 1) ∧
      (α_of i) '' Set.Icc (0 : ℝ) 1 = polyChainSet2D (A_trim_of i) ∧
      α_of i 0 = (-c_d, 0) ∧
      α_of i 1 = (c_d, 0) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, |(α_of i s).1| ≤ c_d ∧ |(α_of i s).2| < 1) ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) 1, |(α_of i s).1| < c_d) :=
    fun i => (hTrim_ex i).choose_spec.choose_spec

  have hSub_dom_ext : pbPrismDom c₁ ⊆ pbPrismExtDom c₁ δ_x := by
    rintro u ⟨hu0, hu1, hu2⟩
    exact ⟨by linarith, hu1, hu2⟩

  have hSlice_Kc0 : ∀ i : Fin M_tot,
      let idx := perimNeckAt m i
      let Δ_i := (fun q : ℝ × ℝ =>
        Ψ idx.1 idx.2 (BraidClosure.mkR3 q.1 q.2 (t_cut idx.1 idx.2))) ''
          (Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1)
      annSurfCarrier K_core₀ ∩ Δ_i =
        (fun q : ℝ × ℝ =>
          Ψ idx.1 idx.2 (BraidClosure.mkR3 q.1 q.2 (t_cut idx.1 idx.2))) ''
            polyChainSet2D (A_trim_of i) := by
    intro i
    let idx := perimNeckAt m i
    let t_i := t_cut idx.1 idx.2
    let Ψ_i := Ψ idx.1 idx.2
    let ι_i : ℝ × ℝ → R3 := fun q => Ψ_i (BraidClosure.mkR3 q.1 q.2 t_i)
    let Δ_i := ι_i '' (Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1)
    obtain ⟨_, ht_i, hChart_i, _, _, _, hAdom_i, _, hClean_slice⟩ := hSlices idx.1 idx.2
    obtain ⟨_, _, _, _, _, _, hLe_cc_i, hCol_i, _, _⟩ := hChart_i
    have hti_abs : |t_i| ≤ 1 := abs_le.mpr ⟨by linarith [ht_i.1], by linarith [ht_i.2]⟩
    have hPull_iff : ∀ q ∈ polyChainSet2D (A_arcs idx.1 idx.2),
        |h_tilde_inv (ι_i q) 0| ≤ c_d ↔ |q.1| ≤ c_d := by
      intro q hq
      obtain ⟨hq1_c1, hq2_lt1, _⟩ := hAdom_i q hq
      let u_q : R3 := BraidClosure.mkR3 q.1 q.2 t_i
      have huq_dom : u_q ∈ pbPrismDom c₁ := by
        refine ⟨?_, ?_, ?_⟩
        · dsimp [u_q]; rw [hmk0]; exact hq1_c1
        · dsimp [u_q]; rw [hmk1]; exact le_of_lt hq2_lt1
        · dsimp [u_q]; rw [hmk2]; exact hti_abs
      rcases le_total (|q.1|) c_c with hle_cc | hge_cc
      · have hu0_cc : |u_q 0| ≤ c_c := by dsimp [u_q]; rwa [hmk0]
        have hinv_le : |h_tilde_inv (ι_i q) 0| ≤ c_flat :=
          hLe_cc_i u_q (hSub_dom_ext huq_dom) hu0_cc
        exact ⟨fun _ => le_trans hle_cc (le_of_lt hcc_lt_cd),
               fun _ => le_trans hinv_le (le_of_lt (lt_trans hcf_lt hcm_lt))⟩
      · have hu0_ge : c_c ≤ |u_q 0| := by dsimp [u_q]; rwa [hmk0]
        have hinv_eq : (h_tilde_inv (ι_i q)) 0 = q.1 := by
          have h := (hCol_i u_q huq_dom hu0_ge).1
          dsimp [u_q] at h; rwa [hmk0] at h
        rw [hinv_eq]
    change annSurfCarrier K_core₀ ∩ Δ_i = ι_i '' polyChainSet2D (A_trim_of i)
    rw [← (hTrim_spec i).2.1]
    ext z
    constructor
    · rintro ⟨hz_Kc0, hz_Δ⟩
      rw [hKc0_car] at hz_Kc0
      have hz_cl : z ∈ annSurfCarrier K_clean₀ ∩ Δ_i := ⟨hz_Kc0.1, hz_Δ⟩
      rw [hClean_slice] at hz_cl
      rcases hz_cl with ⟨q, hq_A, rfl⟩
      exact ⟨q, ⟨hq_A, (hPull_iff q hq_A).mp hz_Kc0.2⟩, rfl⟩
    · rintro ⟨q, ⟨hq_A, hq_cd⟩, rfl⟩
      have hz_cl : ι_i q ∈ annSurfCarrier K_clean₀ ∩ Δ_i := by
        rw [hClean_slice]
        exact ⟨q, hq_A, rfl⟩
      rw [hKc0_car]
      exact ⟨⟨hz_cl.1, (hPull_iff q hq_A).mpr hq_cd⟩, hz_cl.2⟩

  have hPlanes_ex : ∀ i : Fin M_tot,
      let idx := perimNeckAt m i
      let Δ_i := (fun q : ℝ × ℝ =>
        Ψ idx.1 idx.2 (BraidClosure.mkR3 q.1 q.2 (t_cut idx.1 idx.2))) ''
          (Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1)
      ∃ planes : List (R3 × ℝ),
        ∀ K : List AnnTri3,
          IsOrientedTriSurf2 K →
          annSurfCarrier K = annSurfCarrier K_core₀ →
          (∀ t ∈ K, ∀ p ∈ planes,
            (∀ y ∈ annTriSet t, inner ℝ p.1 y ≤ p.2) ∨
            (∀ y ∈ annTriSet t, p.2 ≤ inner ℝ p.1 y)) →
          ∀ t ∈ K,
            (annTriSet t ∩ Δ_i = ∅ ∨
              (∃ v ∈ ({t.1, t.2.1, t.2.2} : Set R3), annTriSet t ∩ Δ_i = {v}) ∨
              (∃ u ∈ ({t.1, t.2.1, t.2.2} : Set R3), ∃ w ∈ ({t.1, t.2.1, t.2.2} : Set R3),
                u ≠ w ∧ annTriSet t ∩ Δ_i = segment ℝ u w)) ∧
            (∀ u ∈ ({t.1, t.2.1, t.2.2} : Set R3), ∀ w ∈ ({t.1, t.2.1, t.2.2} : Set R3),
              u ∈ Δ_i → w ∈ Δ_i → segment ℝ u w ⊆ Δ_i) := by
    intro i
    let idx := perimNeckAt m i
    obtain ⟨_, ht_i, hChart_i, _⟩ := hSlices idx.1 idx.2
    obtain ⟨_, _, hPL_i, hOpen_i, _, hOut_i, _, _, _, _⟩ := hChart_i
    obtain ⟨hSimp_At, _, _, _, hImg_α, _, _, hBds_α, _⟩ := hTrim_spec i
    have hAt_dom : ∀ q ∈ polyChainSet2D (A_trim_of i), |q.1| ≤ c_d ∧ |q.2| < 1 := by
      rw [← hImg_α]
      rintro _ ⟨s, hs, rfl⟩
      exact hBds_α s hs
    exact prism_slice_planes_and_tri_dichotomy
      inj_affine_map_preserves_tri_surf_and_chi.1
      h_tilde h_tilde_inv (Ψ idx.1 idx.2) (Ψ_inv idx.1 idx.2)
      c₁ δ_x c_d (t_cut idx.1 idx.2) (annSurfCarrier K_core₀) (A_trim_of i)
      hLeft_ht hcd_pos hcd_lt_c1 hδ_pos ht_i hComp_Kc0 hKc0_sub_cd
      hPL_i hOpen_i hOut_i hSimp_At.1 hAt_dom (hSlice_Kc0 i)

  let planes_of : Fin M_tot → List (R3 × ℝ) := fun i => (hPlanes_ex i).choose
  have hPlanes_spec : ∀ i : Fin M_tot,
      let idx := perimNeckAt m i
      let Δ_i := (fun q : ℝ × ℝ =>
        Ψ idx.1 idx.2 (BraidClosure.mkR3 q.1 q.2 (t_cut idx.1 idx.2))) ''
          (Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1)
      ∀ K : List AnnTri3,
        IsOrientedTriSurf2 K →
        annSurfCarrier K = annSurfCarrier K_core₀ →
        (∀ t ∈ K, ∀ p ∈ planes_of i,
          (∀ y ∈ annTriSet t, inner ℝ p.1 y ≤ p.2) ∨
          (∀ y ∈ annTriSet t, p.2 ≤ inner ℝ p.1 y)) →
        ∀ t ∈ K,
          (annTriSet t ∩ Δ_i = ∅ ∨
            (∃ v ∈ ({t.1, t.2.1, t.2.2} : Set R3), annTriSet t ∩ Δ_i = {v}) ∨
            (∃ u ∈ ({t.1, t.2.1, t.2.2} : Set R3), ∃ w ∈ ({t.1, t.2.1, t.2.2} : Set R3),
              u ≠ w ∧ annTriSet t ∩ Δ_i = segment ℝ u w)) ∧
          (∀ u ∈ ({t.1, t.2.1, t.2.2} : Set R3), ∀ w ∈ ({t.1, t.2.1, t.2.2} : Set R3),
            u ∈ Δ_i → w ∈ Δ_i → segment ℝ u w ⊆ Δ_i) :=
    fun i => (hPlanes_ex i).choose_spec

  let planes_all : List (R3 × ℝ) := (List.finRange M_tot).flatMap planes_of
  let K_core : List AnnTri3 := cutSurfByPlanes planes_all K_core₀
  obtain ⟨hNe_Kc_imp, hOri_Kc, hCar_Kc, hBdry_Kc, hChi_Kc, _, hSign_Kc⟩ :=
    _hCut planes_all K_core₀ hKc0_ori
  have hNe_Kc : K_core ≠ [] := hNe_Kc_imp hKc0_ne

  have hBdry_Kc_dom : annBdryCarrier K_core =
      h_tilde '' {x : R3 | x ∈ sqTubeDom c₁ (0, 0) R_m ∧ |x 0| = c_d} := by
    rw [hBdry_Kc, hKc0_bdry]
    ext z
    simp only [Set.mem_image, Set.mem_setOf_eq, sqTubeDom, sub_zero]
    constructor
    · rintro ⟨u, ⟨hu0_eq, humax⟩, rfl⟩
      exact ⟨u, ⟨⟨by linarith, humax⟩, hu0_eq⟩, rfl⟩
    · rintro ⟨u, ⟨⟨_, humax⟩, hu0_eq⟩, rfl⟩
      exact ⟨u, ⟨hu0_eq, humax⟩, rfl⟩

  have hUnion_Kcl :
      annSurfCarrier K_core ∪ h_tilde '' D_col = annSurfCarrier K_clean₀ := by
    rw [hCar_Kc, hKc0_car]
    ext z
    simp only [Set.mem_union, Set.mem_setOf_eq, D_col, sqTubeDom, sub_zero]
    constructor
    · rintro (⟨hz_cl, _⟩ | ⟨x, ⟨⟨hx0_c1, hxmax⟩, hx0_cd⟩, rfl⟩)
      · exact hz_cl
      · have hz_col : h_tilde x ∈
            {w : R3 | w ∈ annSurfCarrier K_clean₀ ∧ c_mid ≤ |h_tilde_inv w 0|} := by
          rw [hKcl0_col]
          exact ⟨x, ⟨le_trans (le_of_lt hcm_lt) hx0_cd, hx0_c1, hxmax⟩, rfl⟩
        exact hz_col.1
    · intro hz_cl
      rcases le_total (|h_tilde_inv z 0|) c_d with hle | hge
      · exact Or.inl ⟨hz_cl, hle⟩
      · right
        have hz_col : z ∈ {w : R3 | w ∈ annSurfCarrier K_clean₀ ∧ c_mid ≤ |h_tilde_inv w 0|} :=
          ⟨hz_cl, le_trans (le_of_lt hcm_lt) hge⟩
        rw [hKcl0_col] at hz_col
        rcases hz_col with ⟨x, ⟨_, hx0_c1, hxmax⟩, rfl⟩
        rw [hLeft_ht] at hge
        exact ⟨x, ⟨⟨hx0_c1, hxmax⟩, hge⟩, rfl⟩

  
  
  
  let B_bot : Set R3 := h_tilde '' {x : R3 | x ∈ sqTubeDom c₁ (0, 0) R_m ∧ x 0 = -c_d}
  let B_top : Set R3 := h_tilde '' {x : R3 | x ∈ sqTubeDom c₁ (0, 0) R_m ∧ x 0 = c_d}

  have hArc_ex : ∀ i : Fin M_tot,
      let idx := perimNeckAt m i
      let s_k : ℝ := -R_m + ((idx.2.val + 1 : ℕ) : ℝ) / 16
      let r_t : ℝ := 1 / 128 + ε_n idx.1 idx.2 * t_cut idx.1 idx.2
      let s_i : ℝ := neckCutPerimVal R_m idx.1 s_k r_t
      let Δ_i := (fun q : ℝ × ℝ =>
        Ψ idx.1 idx.2 (BraidClosure.mkR3 q.1 q.2 (t_cut idx.1 idx.2))) ''
          (Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1)
      ∃ γ : List R3,
        annSurfCarrier K_core ∩ Δ_i = polyChain3D γ ∧
        IsChordlessSpanningArc K_core B_bot B_top γ ∧
        (∀ h0 : 0 < γ.length, γ[0]'h0 = h_tilde (sqTubePerimPt (-c_d) (0, 0) R_m s_i)) ∧
        (∀ hL : γ.length - 1 < γ.length,
          γ[γ.length - 1]'hL = h_tilde (sqTubePerimPt c_d (0, 0) R_m s_i)) := by
    intro i
    let idx := perimNeckAt m i
    let s_k : ℝ := -R_m + ((idx.2.val + 1 : ℕ) : ℝ) / 16
    let t_i : ℝ := t_cut idx.1 idx.2
    let r_t : ℝ := 1 / 128 + ε_n idx.1 idx.2 * t_i
    let s_i : ℝ := neckCutPerimVal R_m idx.1 s_k r_t
    let Ψ_i := Ψ idx.1 idx.2
    let Ψ_inv_i := Ψ_inv idx.1 idx.2
    let ι_i : ℝ × ℝ → R3 := fun q => Ψ_i (BraidClosure.mkR3 q.1 q.2 t_i)
    let Δ_i := ι_i '' (Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1)
    let lift_i : ℝ → R3 := fun s => BraidClosure.mkR3 (α_of i s).1 (α_of i s).2 t_i
    let φ_i : ℝ → R3 := fun s => Ψ_i (lift_i s)

    obtain ⟨_, ht_i, hChart_i, _⟩ := hSlices idx.1 idx.2
    obtain ⟨_, _, hPL_i, _, _, _, hLe_cc_i, hCol_i, hPerim_i, _⟩ := hChart_i
    obtain ⟨_, _, hCont_α, hInj_α, hImg_α, hα0, hα1, hBds_α, hInt_α⟩ := hTrim_spec i

    have hti_abs : |t_i| ≤ 1 := abs_le.mpr ⟨by linarith [ht_i.1], by linarith [ht_i.2]⟩
    have hti_Icc : t_i ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht_i.1], by linarith [ht_i.2]⟩

    have hMaps_lift_dom : Set.MapsTo lift_i (Set.Icc (0 : ℝ) 1) (pbPrismDom c₁) := by
      intro s hs
      obtain ⟨hs1, hs2⟩ := hBds_α s hs
      refine ⟨?_, ?_, ?_⟩
      · dsimp [lift_i]; rw [hmk0]; exact le_trans hs1 (le_of_lt hcd_lt_c1)
      · dsimp [lift_i]; rw [hmk1]; exact le_of_lt hs2
      · dsimp [lift_i]; rw [hmk2]; exact hti_abs

    have hMaps_lift_ext : Set.MapsTo lift_i (Set.Icc (0 : ℝ) 1) (pbPrismExtDom c₁ δ_x) :=
      fun s hs => hSub_dom_ext (hMaps_lift_dom hs)

    have hCont_lift : ContinuousOn lift_i (Set.Icc (0 : ℝ) 1) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_continuousOn
        (continuousOn_pi.mpr fun j => ?_)
      fin_cases j <;> dsimp [lift_i, BraidClosure.mkR3]
      · exact continuous_fst.comp_continuousOn hCont_α
      · exact continuous_snd.comp_continuousOn hCont_α
      · exact continuousOn_const

    have hCont_φ : ContinuousOn φ_i (Set.Icc (0 : ℝ) 1) :=
      hPL_i.1.1.comp hCont_lift hMaps_lift_ext

    have hInj_φ : Set.InjOn φ_i (Set.Icc (0 : ℝ) 1) := by
      intro s₁ hs₁ s₂ hs₂ hEq
      have hl_eq : lift_i s₁ = lift_i s₂ := by
        calc lift_i s₁ = Ψ_inv_i (Ψ_i (lift_i s₁)) :=
              (hPL_i.2.2.2.2.1 (lift_i s₁) (hMaps_lift_ext hs₁)).symm
          _ = Ψ_inv_i (Ψ_i (lift_i s₂)) := by dsimp [φ_i] at hEq; rw [hEq]
          _ = lift_i s₂ := hPL_i.2.2.2.2.1 (lift_i s₂) (hMaps_lift_ext hs₂)
      have h0 : (α_of i s₁).1 = (α_of i s₂).1 := by
        have h := congrArg (fun v : R3 => v 0) hl_eq
        dsimp [lift_i] at h; rwa [hmk0, hmk0] at h
      have h1 : (α_of i s₁).2 = (α_of i s₂).2 := by
        have h := congrArg (fun v : R3 => v 1) hl_eq
        dsimp [lift_i] at h; rwa [hmk1, hmk1] at h
      exact hInj_α hs₁ hs₂ (Prod.ext h0 h1)

    have hSlice_φ : annSurfCarrier K_core ∩ Δ_i = φ_i '' Set.Icc (0 : ℝ) 1 := by
      rw [hCar_Kc]
      calc annSurfCarrier K_core₀ ∩ Δ_i
          = ι_i '' polyChainSet2D (A_trim_of i) := hSlice_Kc0 i
        _ = ι_i '' ((α_of i) '' Set.Icc (0 : ℝ) 1) := by rw [hImg_α]
        _ = φ_i '' Set.Icc (0 : ℝ) 1 := by
            rw [Set.image_image]

    have hEnd_eval : ∀ u₀ : ℝ, |u₀| = c_d →
        Ψ_i (BraidClosure.mkR3 u₀ 0 t_i) = h_tilde (sqTubePerimPt u₀ (0, 0) R_m s_i) ∧
        sqTubePerimPt u₀ (0, 0) R_m s_i ∈ sqTubeDom c₁ (0, 0) R_m ∧
        (sqTubePerimPt u₀ (0, 0) R_m s_i) 0 = u₀ := by
      intro u₀ hu₀_abs
      have hu₀_Icc : u₀ ∈ Set.Icc (-c₁) c₁ :=
        abs_le.mp (hu₀_abs ▸ le_of_lt hcd_lt_c1)
      have hu₀_ge : c_c ≤ |u₀| := hu₀_abs ▸ le_of_lt hcc_lt_cd
      have hEq_Ψ : Ψ_i (BraidClosure.mkR3 u₀ 0 t_i) =
          h_tilde (sqTubePerimPt u₀ (0, 0) R_m s_i) :=
        hPerim_i u₀ hu₀_Icc t_i hti_Icc hu₀_ge
      let u_pt : R3 := BraidClosure.mkR3 u₀ 0 t_i
      have hu_dom : u_pt ∈ pbPrismDom c₁ := by
        refine ⟨?_, ?_, ?_⟩
        · dsimp [u_pt]; rw [hmk0]; exact hu₀_abs ▸ le_of_lt hcd_lt_c1
        · dsimp [u_pt]; rw [hmk1, abs_zero]; norm_num
        · dsimp [u_pt]; rw [hmk2]; exact hti_abs
      have hmax_Rm : max (|(sqTubePerimPt u₀ (0, 0) R_m s_i) 1|)
          (|(sqTubePerimPt u₀ (0, 0) R_m s_i) 2|) = R_m := by
        have hcol := (hCol_i u_pt hu_dom (by dsimp [u_pt]; rw [hmk0]; exact hu₀_ge)).2.mpr
          (by dsimp [u_pt]; exact hmk1 _ _ _)
        dsimp [u_pt] at hcol
        have hEq_Ψ' : Ψ idx.1 idx.2 (BraidClosure.mkR3 u₀ 0 t_i) =
            h_tilde (sqTubePerimPt u₀ (0, 0) R_m s_i) := hEq_Ψ
        rwa [hEq_Ψ', hLeft_ht] at hcol
      have hx0 : (sqTubePerimPt u₀ (0, 0) R_m s_i) 0 = u₀ := by
        unfold sqTubePerimPt; exact hmk0 _ _ _
      refine ⟨hEq_Ψ, ⟨?_, ?_⟩, hx0⟩
      · rw [hx0, hu₀_abs]; exact le_of_lt hcd_lt_c1
      · simpa only [sub_zero] using hmax_Rm

    have hφ0_eq : φ_i 0 = h_tilde (sqTubePerimPt (-c_d) (0, 0) R_m s_i) := by
      dsimp only [φ_i, lift_i]
      rw [hα0]
      exact (hEnd_eval (-c_d) (by rw [abs_neg, abs_of_pos hcd_pos])).1

    have hφ1_eq : φ_i 1 = h_tilde (sqTubePerimPt c_d (0, 0) R_m s_i) := by
      dsimp only [φ_i, lift_i]
      rw [hα1]
      exact (hEnd_eval c_d (abs_of_pos hcd_pos)).1

    have hφ0_bot : φ_i 0 ∈ B_bot := by
      obtain ⟨_, hdom, hx0⟩ := hEnd_eval (-c_d) (by rw [abs_neg, abs_of_pos hcd_pos])
      rw [hφ0_eq]
      exact ⟨sqTubePerimPt (-c_d) (0, 0) R_m s_i, ⟨hdom, hx0⟩, rfl⟩

    have hφ1_top : φ_i 1 ∈ B_top := by
      obtain ⟨_, hdom, hx0⟩ := hEnd_eval c_d (abs_of_pos hcd_pos)
      rw [hφ1_eq]
      exact ⟨sqTubePerimPt c_d (0, 0) R_m s_i, ⟨hdom, hx0⟩, rfl⟩

    have hInt_φ : ∀ s ∈ Set.Ioo (0 : ℝ) 1, φ_i s ∉ annBdryCarrier K_core := by
      intro s hs hMem
      have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
      have hα_lt : |(α_of i s).1| < c_d := hInt_α s hs
      have hinv_lt : |h_tilde_inv (φ_i s) 0| < c_d := by
        rcases le_total (|(α_of i s).1|) c_c with hle_cc | hge_cc
        · have hu_cc : |(lift_i s) 0| ≤ c_c := by dsimp [lift_i]; rwa [hmk0]
          exact lt_of_le_of_lt (hLe_cc_i (lift_i s) (hMaps_lift_ext hs_Icc) hu_cc)
            (lt_trans hcf_lt hcm_lt)
        · have hu_ge : c_c ≤ |(lift_i s) 0| := by dsimp [lift_i]; rwa [hmk0]
          have hEq0 : (h_tilde_inv (φ_i s)) 0 = (α_of i s).1 := by
            have h := (hCol_i (lift_i s) (hMaps_lift_dom hs_Icc) hu_ge).1
            dsimp [lift_i] at h; rwa [hmk0] at h
          rwa [hEq0]
      rw [hBdry_Kc, hKc0_bdry] at hMem
      rcases hMem with ⟨u, ⟨hu0_cd, _⟩, hEq_z⟩
      have hinv_eq : |h_tilde_inv (φ_i s) 0| = c_d := by
        rw [← hEq_z, hLeft_ht, hu0_cd]
      linarith

    have hSign_i : ∀ t ∈ K_core, ∀ p ∈ planes_of i,
        (∀ y ∈ annTriSet t, inner ℝ p.1 y ≤ p.2) ∨
        (∀ y ∈ annTriSet t, p.2 ≤ inner ℝ p.1 y) := by
      intro t ht p hp
      exact hSign_Kc t ht p (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hp⟩)

    obtain ⟨γ, hγ_slice, hγ_arc, hγ0, hγL⟩ :=
      tri_surf_arc_param_chordless_extract K_core B_bot B_top Δ_i φ_i
        hOri_Kc hCont_φ hInj_φ hSlice_φ hφ0_bot hφ1_top hInt_φ
        (hPlanes_spec i K_core hOri_Kc hCar_Kc hSign_i)

    exact ⟨γ, hγ_slice, hγ_arc,
      fun h0 => (hγ0 h0).trans hφ0_eq,
      fun hL => (hγL hL).trans hφ1_eq⟩

  let γ_of : Fin M_tot → List R3 := fun i => (hArc_ex i).choose
  have hArc_spec : ∀ i : Fin M_tot,
      let idx := perimNeckAt m i
      let s_k : ℝ := -R_m + ((idx.2.val + 1 : ℕ) : ℝ) / 16
      let r_t : ℝ := 1 / 128 + ε_n idx.1 idx.2 * t_cut idx.1 idx.2
      let s_i : ℝ := neckCutPerimVal R_m idx.1 s_k r_t
      let Δ_i := (fun q : ℝ × ℝ =>
        Ψ idx.1 idx.2 (BraidClosure.mkR3 q.1 q.2 (t_cut idx.1 idx.2))) ''
          (Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1)
      annSurfCarrier K_core ∩ Δ_i = polyChain3D (γ_of i) ∧
      IsChordlessSpanningArc K_core B_bot B_top (γ_of i) ∧
      (∀ h0 : 0 < (γ_of i).length,
        (γ_of i)[0]'h0 = h_tilde (sqTubePerimPt (-c_d) (0, 0) R_m s_i)) ∧
      (∀ hL : (γ_of i).length - 1 < (γ_of i).length,
        (γ_of i)[(γ_of i).length - 1]'hL =
          h_tilde (sqTubePerimPt c_d (0, 0) R_m s_i)) :=
    fun i => (hArc_ex i).choose_spec

  let γs : List (List R3) := List.ofFn γ_of
  have hLen_γs : γs.length = M_tot := List.length_ofFn

  refine ⟨K_clean₀, K_core, domTris_col, γs,
    hKcl0_ne,
    hKcl0_ori,
    rfl,
    hNe_Kc,
    hOri_Kc,
    hCar_Kc ▸ hKc0_conn,
    hChi_Kc.trans hKc0_chi,
    hCar_Kc ▸ hKc0_sub_tube,
    hPA_dom,
    hUnion_Kcl,
    hBdry_Kc_dom,
    hLen_γs,
    ?_⟩
  intro i hi
  have hget : γs[i.val]'hi = γ_of i := by
    simp only [γs, List.getElem_ofFn, Fin.eta]
  rw [hget]
  exact hArc_spec i


theorem disjoint_caps_rim_splice_reroute (m : ℕ) (S_core S_big Δ_union : Set R3)
    (Box_of : Fin 4 → Fin (128 * m - 1) → Set R3)
    (caps : List (Fin 4 × Fin (128 * m - 1) × Set R3 × List R3))
    (hCaps : ∀ c ∈ caps,
      pbIsValidCapOn m S_core S_big Δ_union c ∧ c.2.2.1 ⊆ Box_of c.1 c.2.1)
    (hDisj : ∀ a b : Fin caps.length, a ≠ b →
      Disjoint (caps[a.val]'a.isLt).2.2.1 (caps[b.val]'b.isLt).2.2.1)
    (hOut : (S_core \ ⋃ c ∈ caps, (c.2.2.1 \ polyChain3D c.2.2.2)) ⊆ S_big)
    (z₀ z₁ : R3) (α : ℝ → R3)
    (hz₀_big : z₀ ∈ S_big)
    (hz₀_out : ∀ c ∈ caps, z₀ ∉ c.2.2.1)
    (hz₁_core : z₁ ∈ S_core)
    (hCont_α : ContinuousOn α (Set.Icc (0 : ℝ) 1))
    (hα0 : α 0 = z₀) (hα1 : α 1 = z₁)
    (hα_av : ∀ t ∈ Set.Icc (0 : ℝ) 1, α t ∈ S_core \ Δ_union) :
    (z₁ ∈ S_big ∧
      ∃ α' : ℝ → R3,
        ContinuousOn α' (Set.Icc (0 : ℝ) 1) ∧
        α' 0 = z₀ ∧ α' 1 = z₁ ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, α' t ∈ S_big \ Δ_union) ∨
    (∃ (side : Fin 4) (k : Fin (128 * m - 1)),
      z₁ ∈ Box_of side k ∧
      ∃ z₁' ∈ S_big ∩ Box_of side k,
        ∃ α' : ℝ → R3,
          ContinuousOn α' (Set.Icc (0 : ℝ) 1) ∧
          α' 0 = z₀ ∧ α' 1 = z₁' ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 1, α' t ∈ S_big \ Δ_union) :=
by
  classical
  have hPolyPath : ∀ (L : List R3), 2 ≤ L.length →
      ∀ p ∈ polyChain3D L, ∀ q ∈ polyChain3D L,
        ∃ γ : ℝ → R3,
          ContinuousOn γ (Set.Icc (0 : ℝ) 1) ∧
          γ 0 = p ∧ γ 1 = q ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ polyChain3D L := by
    intro L hL p hp q hq
    let segAt : Fin (L.length - 1) → Set R3 := fun i =>
      segment ℝ (L[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
        (L[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))
    have hSegPC : ∀ i : Fin (L.length - 1), IsPathConnected (segAt i) := fun i =>
      (convex_segment _ _).isPathConnected ⟨_, left_mem_segment ℝ _ _⟩
    have hPref : ∀ r : ℕ, r + 1 ≤ L.length - 1 →
        IsPathConnected (⋃ (i : Fin (L.length - 1)) (_ : i.val < r + 1), segAt i) := by
      intro r
      induction r with
      | zero =>
        intro hr
        let i₀ : Fin (L.length - 1) := ⟨0, by omega⟩
        have hEq : (⋃ (i : Fin (L.length - 1)) (_ : i.val < 1), segAt i) = segAt i₀ := by
          ext x
          simp only [Set.mem_iUnion]
          constructor
          · rintro ⟨i, hi, hx⟩
            have hi_eq : i = i₀ := Fin.ext (by dsimp [i₀]; omega)
            rwa [hi_eq] at hx
          · intro hx
            exact ⟨i₀, by simp [i₀], hx⟩
        rw [hEq]
        exact hSegPC i₀
      | succ r ih =>
        intro hr1
        let i_prev : Fin (L.length - 1) := ⟨r, by omega⟩
        let i_cur : Fin (L.length - 1) := ⟨r + 1, by omega⟩
        have hEq : (⋃ (i : Fin (L.length - 1)) (_ : i.val < r + 2), segAt i) =
            (⋃ (i : Fin (L.length - 1)) (_ : i.val < r + 1), segAt i) ∪ segAt i_cur := by
          ext x
          simp only [Set.mem_iUnion, Set.mem_union]
          constructor
          · rintro ⟨i, hi, hx⟩
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
            · exact Or.inl ⟨i, hlt, hx⟩
            · right
              have hi_eq : i = i_cur := Fin.ext heq
              rwa [hi_eq] at hx
          · rintro (⟨i, hi, hx⟩ | hx)
            · exact ⟨i, Nat.lt_succ_of_lt hi, hx⟩
            · exact ⟨i_cur, Nat.lt_succ_self (r + 1), hx⟩
        rw [hEq]
        refine (ih (by omega)).union (hSegPC i_cur) ⟨L[r + 1]'(by omega), ?_, ?_⟩
        · rw [Set.mem_iUnion]
          refine ⟨i_prev, Set.mem_iUnion.mpr ⟨by dsimp [i_prev]; omega, ?_⟩⟩
          dsimp only [segAt, i_prev]
          exact right_mem_segment ℝ _ _
        · dsimp only [segAt, i_cur]
          exact left_mem_segment ℝ _ _
    have hEqChain : polyChain3D L =
        ⋃ (i : Fin (L.length - 1)) (_ : i.val < (L.length - 2) + 1), segAt i := by
      have hlen : (L.length - 2) + 1 = L.length - 1 := by omega
      rw [hlen]
      ext x
      simp [polyChain3D, segAt]
    have hPC : IsPathConnected (polyChain3D L) := by
      rw [hEqChain]
      exact hPref (L.length - 2) (by omega)
    let hJ := hPC.joinedIn p hp q hq
    refine ⟨hJ.somePath.extend, hJ.somePath.continuous_extend.continuousOn,
      hJ.somePath.extend_zero, hJ.somePath.extend_one, ?_⟩
    intro t ht
    rw [hJ.somePath.extend_apply ht]
    exact hJ.somePath_mem ⟨t, ht⟩

  let splice3 : (ℝ → R3) → (ℝ → R3) → (ℝ → R3) → ℝ → R3 :=
    fun β₁ β₂ β₃ s =>
      if s ≤ 1 / 3 then β₁ (3 * s)
      else if s ≤ 2 / 3 then β₂ (3 * s - 1)
      else β₃ (3 * s - 2)

  have hSplice3 : ∀ (β₁ β₂ β₃ : ℝ → R3) (S_valid : Set R3),
      ContinuousOn β₁ (Set.Icc (0 : ℝ) 1) →
      ContinuousOn β₂ (Set.Icc (0 : ℝ) 1) →
      ContinuousOn β₃ (Set.Icc (0 : ℝ) 1) →
      β₁ 1 = β₂ 0 →
      β₂ 1 = β₃ 0 →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, β₁ s ∈ S_valid) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, β₂ s ∈ S_valid) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, β₃ s ∈ S_valid) →
      ContinuousOn (splice3 β₁ β₂ β₃) (Set.Icc (0 : ℝ) 1) ∧
      splice3 β₁ β₂ β₃ 0 = β₁ 0 ∧
      splice3 β₁ β₂ β₃ 1 = β₃ 1 ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, splice3 β₁ β₂ β₃ s ∈ S_valid) := by
    intro β₁ β₂ β₃ S_valid hCont₁ hCont₂ hCont₃ h12 h23 hIm₁ hIm₂ hIm₃
    let I₁ : Set ℝ := Set.Icc (0 : ℝ) (1 / 3)
    let I₂ : Set ℝ := Set.Icc (1 / 3 : ℝ) (2 / 3)
    let I₃ : Set ℝ := Set.Icc (2 / 3 : ℝ) 1
    have hC1 : ContinuousOn (splice3 β₁ β₂ β₃) I₁ := by
      have hRaw : ContinuousOn (fun s : ℝ => β₁ (3 * s)) I₁ :=
        hCont₁.comp (continuous_const.mul continuous_id).continuousOn
          (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      refine hRaw.congr (fun s hs => ?_)
      dsimp only [splice3]
      rw [if_pos hs.2]
    have hC2 : ContinuousOn (splice3 β₁ β₂ β₃) I₂ := by
      have hRaw : ContinuousOn (fun s : ℝ => β₂ (3 * s - 1)) I₂ :=
        hCont₂.comp ((continuous_const.mul continuous_id).sub continuous_const).continuousOn
          (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      refine hRaw.congr (fun s hs => ?_)
      dsimp only [splice3]
      by_cases h1 : s ≤ 1 / 3
      · rw [if_pos h1]
        have h3s : 3 * s = 1 := by linarith [hs.1, h1]
        have h3s1 : 3 * s - 1 = 0 := by linarith [hs.1, h1]
        rw [h3s1, h3s, h12]
      · rw [if_neg h1, if_pos hs.2]
    have hC3 : ContinuousOn (splice3 β₁ β₂ β₃) I₃ := by
      have hRaw : ContinuousOn (fun s : ℝ => β₃ (3 * s - 2)) I₃ :=
        hCont₃.comp ((continuous_const.mul continuous_id).sub continuous_const).continuousOn
          (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      refine hRaw.congr (fun s hs => ?_)
      have hnot1 : ¬ (s ≤ 1 / 3) := by linarith [hs.1]
      dsimp only [splice3]
      rw [if_neg hnot1]
      by_cases h2 : s ≤ 2 / 3
      · rw [if_pos h2]
        have h3s1 : 3 * s - 1 = 1 := by linarith [hs.1, h2]
        have h3s2 : 3 * s - 2 = 0 := by linarith [hs.1, h2]
        rw [h3s1, h3s2, h23]
      · rw [if_neg h2]
    have hIcc_eq : Set.Icc (0 : ℝ) 1 = (I₁ ∪ I₂) ∪ I₃ := by
      ext s
      simp only [I₁, I₂, I₃, Set.mem_Icc, Set.mem_union]
      constructor
      · rintro ⟨hs0, hs1⟩
        rcases le_total s (1 / 3) with h1 | h1
        · exact Or.inl (Or.inl ⟨hs0, h1⟩)
        · rcases le_total s (2 / 3) with h2 | h2
          · exact Or.inl (Or.inr ⟨h1, h2⟩)
          · exact Or.inr ⟨h2, hs1⟩
      · rintro ((⟨h0, h1⟩ | ⟨h1, h2⟩) | ⟨h2, h3⟩) <;> exact ⟨by linarith, by linarith⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hIcc_eq]
      exact (hC1.union_of_isClosed hC2 isClosed_Icc isClosed_Icc).union_of_isClosed
        hC3 (isClosed_Icc.union isClosed_Icc) isClosed_Icc
    · dsimp only [splice3]
      rw [if_pos (by norm_num : (0 : ℝ) ≤ 1 / 3)]
      have h0 : (3 : ℝ) * 0 = 0 := by norm_num
      rw [h0]
    · dsimp only [splice3]
      rw [if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 1 / 3)),
          if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 2 / 3))]
      have h1 : (3 : ℝ) * 1 - 2 = 1 := by norm_num
      rw [h1]
    · intro s hs
      dsimp only [splice3]
      by_cases h1 : s ≤ 1 / 3
      · rw [if_pos h1]
        exact hIm₁ (3 * s) ⟨by linarith [hs.1], by linarith⟩
      · rw [if_neg h1]
        by_cases h2 : s ≤ 2 / 3
        · rw [if_pos h2]
          exact hIm₂ (3 * s - 1) ⟨by linarith, by linarith⟩
        · rw [if_neg h2]
          exact hIm₃ (3 * s - 2) ⟨by linarith, by linarith [hs.2]⟩

  have hSingleCap : ∀ (c : Fin 4 × Fin (128 * m - 1) × Set R3 × List R3) (E_prev : Set R3),
      pbIsValidCapOn m S_core S_big Δ_union c →
      Disjoint c.2.2.1 E_prev →
      z₀ ∉ c.2.2.1 →
      ∀ (w : R3) (β : ℝ → R3),
        w ∉ (c.2.2.1 \ polyChain3D c.2.2.2) →
        ContinuousOn β (Set.Icc (0 : ℝ) 1) →
        β 0 = z₀ → β 1 = w →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, β t ∈ (S_core \ Δ_union) \ E_prev) →
        ∃ β' : ℝ → R3,
          ContinuousOn β' (Set.Icc (0 : ℝ) 1) ∧
          β' 0 = z₀ ∧ β' 1 = w ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 1,
            β' t ∈ (S_core \ Δ_union) \ (E_prev ∪ (c.2.2.1 \ polyChain3D c.2.2.2)) := by
    intro c E_prev hValid hDisj_prev hz₀_notD w β hw_notU hCont_β hβ0 hβ1 hβ_av
    let D := c.2.2.1
    let L := c.2.2.2
    let U := D \ polyChain3D L
    obtain ⟨hL2, hComp_D, _, hRim_D, hD_core, hCl_Score_U, _, hRim_big⟩ := hValid
    by_cases hHit : ∃ t ∈ Set.Icc (0 : ℝ) 1, β t ∈ U
    · obtain ⟨t₀, ht₀_Icc, ht₀_U⟩ := hHit
      let T : Set ℝ := {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ β t ∈ U}
      let K : Set ℝ := closure T
      have hT_ne : T.Nonempty := ⟨t₀, ht₀_Icc, ht₀_U⟩
      have hK_ne : K.Nonempty := hT_ne.mono subset_closure
      have hK_sub_Icc : K ⊆ Set.Icc (0 : ℝ) 1 :=
        closure_minimal (fun _ ht => ht.1) isClosed_Icc
      have hComp_K : IsCompact K :=
        IsCompact.of_isClosed_subset isCompact_Icc isClosed_closure hK_sub_Icc
      let F_D : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ β ⁻¹' D
      have hCl_FD : IsClosed F_D :=
        hCont_β.preimage_isClosed_of_isClosed isClosed_Icc hComp_D.isClosed
      have hK_sub_FD : K ⊆ F_D :=
        closure_minimal (fun _ ht => ⟨ht.1, ht.2.1⟩) hCl_FD
      obtain ⟨t_min, htmin_K, hMin_t⟩ := hComp_K.exists_isMinOn hK_ne continuousOn_id
      obtain ⟨t_max, htmax_K, hMax_t⟩ := hComp_K.exists_isMaxOn hK_ne continuousOn_id
      have hMin : ∀ t ∈ K, t_min ≤ t := isMinOn_iff.mp hMin_t
      have hMax : ∀ t ∈ K, t ≤ t_max := isMaxOn_iff.mp hMax_t
      have htmin_Icc : t_min ∈ Set.Icc (0 : ℝ) 1 := hK_sub_Icc htmin_K
      have htmax_Icc : t_max ∈ Set.Icc (0 : ℝ) 1 := hK_sub_Icc htmax_K
      have htmin_le_tmax : t_min ≤ t_max := hMin t_max htmax_K
      have hβ_tmin_D : β t_min ∈ D := (hK_sub_FD htmin_K).2
      have hβ_tmax_D : β t_max ∈ D := (hK_sub_FD htmax_K).2
      have htmin_pos : 0 < t_min := by
        rcases lt_or_eq_of_le htmin_Icc.1 with hpos | hzero
        · exact hpos
        · exfalso
          rw [← hzero, hβ0] at hβ_tmin_D
          exact hz₀_notD hβ_tmin_D
      let F_out : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ β ⁻¹' (S_core \ U)
      have hCl_Fout : IsClosed F_out :=
        hCont_β.preimage_isClosed_of_isClosed isClosed_Icc hCl_Score_U
      let W : Set ℝ := Set.Ioo (0 : ℝ) 1 ∩ F_outᶜ
      have hOpen_W : IsOpen W := isOpen_Ioo.inter hCl_Fout.isOpen_compl
      have hβ_tmin_notU : β t_min ∉ U := by
        intro hInU
        have htmin_ne1 : t_min ≠ 1 := fun h1 => hw_notU (by rwa [← hβ1, ← h1])
        have htmin_lt1 : t_min < 1 := lt_of_le_of_ne htmin_Icc.2 htmin_ne1
        have htmin_W : t_min ∈ W := ⟨⟨htmin_pos, htmin_lt1⟩, fun hF => hF.2.2 hInU⟩
        obtain ⟨ε, hε_pos, hBall⟩ := Metric.isOpen_iff.mp hOpen_W t_min htmin_W
        let τ : ℝ := t_min - ε / 2
        have hτ_ball : τ ∈ Metric.ball t_min ε := by
          rw [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs]
          have hdiff : τ - t_min = -(ε / 2) := by dsimp [τ]; ring
          rw [hdiff, abs_neg, abs_of_pos (by linarith)]
          linarith
        have hτ_W : τ ∈ W := hBall hτ_ball
        have hτ_Icc : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hτ_W.1.1, le_of_lt hτ_W.1.2⟩
        have hβτ_U : β τ ∈ U := by
          by_contra hnotU
          exact hτ_W.2 ⟨hτ_Icc, (hβ_av τ hτ_Icc).1.1, hnotU⟩
        have hle : t_min ≤ τ := hMin τ (subset_closure ⟨hτ_Icc, hβτ_U⟩)
        dsimp [τ] at hle
        linarith
      have hβ_tmax_notU : β t_max ∉ U := by
        intro hInU
        have htmax_ne1 : t_max ≠ 1 := fun h1 => hw_notU (by rwa [← hβ1, ← h1])
        have htmax_lt1 : t_max < 1 := lt_of_le_of_ne htmax_Icc.2 htmax_ne1
        have htmax_pos : 0 < t_max := lt_of_lt_of_le htmin_pos htmin_le_tmax
        have htmax_W : t_max ∈ W := ⟨⟨htmax_pos, htmax_lt1⟩, fun hF => hF.2.2 hInU⟩
        obtain ⟨ε, hε_pos, hBall⟩ := Metric.isOpen_iff.mp hOpen_W t_max htmax_W
        let τ : ℝ := t_max + ε / 2
        have hτ_ball : τ ∈ Metric.ball t_max ε := by
          rw [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs]
          have hdiff : τ - t_max = ε / 2 := by dsimp [τ]; ring
          rw [hdiff, abs_of_pos (by linarith)]
          linarith
        have hτ_W : τ ∈ W := hBall hτ_ball
        have hτ_Icc : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hτ_W.1.1, le_of_lt hτ_W.1.2⟩
        have hβτ_U : β τ ∈ U := by
          by_contra hnotU
          exact hτ_W.2 ⟨hτ_Icc, (hβ_av τ hτ_Icc).1.1, hnotU⟩
        have hle : τ ≤ t_max := hMax τ (subset_closure ⟨hτ_Icc, hβτ_U⟩)
        dsimp [τ] at hle
        linarith
      have hβ_tmin_rim : β t_min ∈ polyChain3D L := by
        by_contra hnotRim
        exact hβ_tmin_notU ⟨hβ_tmin_D, hnotRim⟩
      have hβ_tmax_rim : β t_max ∈ polyChain3D L := by
        by_contra hnotRim
        exact hβ_tmax_notU ⟨hβ_tmax_D, hnotRim⟩
      obtain ⟨γ_rim, hCont_γ, hγ0, hγ1, hγ_in⟩ :=
        hPolyPath L hL2 (β t_min) hβ_tmin_rim (β t_max) hβ_tmax_rim
      let β₁ : ℝ → R3 := fun s => β (s * t_min)
      let β₃ : ℝ → R3 := fun s => β (t_max + s * (1 - t_max))
      have hMaps₁ : ∀ s ∈ Set.Icc (0 : ℝ) 1, s * t_min ∈ Set.Icc (0 : ℝ) 1 := by
        intro s hs
        refine ⟨mul_nonneg hs.1 htmin_Icc.1, ?_⟩
        calc s * t_min ≤ 1 * t_min := mul_le_mul_of_nonneg_right hs.2 htmin_Icc.1
          _ ≤ 1 := by linarith [htmin_Icc.2]
      have hMaps₃ : ∀ s ∈ Set.Icc (0 : ℝ) 1, t_max + s * (1 - t_max) ∈ Set.Icc (0 : ℝ) 1 := by
        intro s hs
        have h1_tmax : 0 ≤ 1 - t_max := by linarith [htmax_Icc.2]
        have hprod0 : 0 ≤ s * (1 - t_max) := mul_nonneg hs.1 h1_tmax
        have hprod1 : s * (1 - t_max) ≤ 1 - t_max := by
          calc s * (1 - t_max) ≤ 1 * (1 - t_max) := mul_le_mul_of_nonneg_right hs.2 h1_tmax
            _ = 1 - t_max := one_mul _
        exact ⟨by linarith [htmax_Icc.1], by linarith⟩
      have hCont₁ : ContinuousOn β₁ (Set.Icc (0 : ℝ) 1) :=
        hCont_β.comp (continuous_id.mul continuous_const).continuousOn hMaps₁
      have hCont₃ : ContinuousOn β₃ (Set.Icc (0 : ℝ) 1) :=
        hCont_β.comp (continuous_const.add (continuous_id.mul continuous_const)).continuousOn hMaps₃
      have hSeam₁ : β₁ 1 = γ_rim 0 := by
        dsimp [β₁]
        rw [one_mul, hγ0]
      have hSeam₂ : γ_rim 1 = β₃ 0 := by
        dsimp [β₃]
        rw [hγ1, zero_mul, add_zero]
      let S_valid : Set R3 := (S_core \ Δ_union) \ (E_prev ∪ U)
      have hIm₁ : ∀ s ∈ Set.Icc (0 : ℝ) 1, β₁ s ∈ S_valid := by
        intro s hs
        have hτ_Icc := hMaps₁ s hs
        have hBase := hβ_av (s * t_min) hτ_Icc
        refine ⟨hBase.1, ?_⟩
        rintro (hInE | hInU)
        · exact hBase.2 hInE
        · rcases lt_or_eq_of_le hs.2 with hslt | rfl
          · have hlt : s * t_min < t_min := by
              calc s * t_min < 1 * t_min := mul_lt_mul_of_pos_right hslt htmin_pos
                _ = t_min := one_mul _
            linarith [hMin (s * t_min) (subset_closure ⟨hτ_Icc, hInU⟩)]
          · dsimp [β₁] at hInU
            rw [one_mul] at hInU
            exact hβ_tmin_notU hInU
      have hIm₂ : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ_rim s ∈ S_valid := by
        intro s hs
        have hInRim : γ_rim s ∈ polyChain3D L := hγ_in s hs
        have hInD : γ_rim s ∈ D := hRim_D hInRim
        refine ⟨⟨hD_core hInD, (hRim_big hInRim).2⟩, ?_⟩
        rintro (hInE | hInU)
        · exact Set.disjoint_left.mp hDisj_prev hInD hInE
        · exact hInU.2 hInRim
      have hIm₃ : ∀ s ∈ Set.Icc (0 : ℝ) 1, β₃ s ∈ S_valid := by
        intro s hs
        let τ := t_max + s * (1 - t_max)
        have hτ_Icc : τ ∈ Set.Icc (0 : ℝ) 1 := hMaps₃ s hs
        have hBase := hβ_av τ hτ_Icc
        refine ⟨hBase.1, ?_⟩
        rintro (hInE | hInU)
        · exact hBase.2 hInE
        · rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
          · dsimp [β₃] at hInU
            have hτ_eq : t_max + 0 * (1 - t_max) = t_max := by ring
            rw [hτ_eq] at hInU
            exact hβ_tmax_notU hInU
          · rcases lt_or_eq_of_le htmax_Icc.2 with htmax_lt1 | htmax_eq1
            · have hprod_pos : 0 < s * (1 - t_max) := mul_pos hs_pos (by linarith)
              have hgt : t_max < τ := by dsimp [τ]; linarith
              linarith [hMax τ (subset_closure ⟨hτ_Icc, hInU⟩)]
            · dsimp [β₃] at hInU
              have hτ_eq1 : t_max + s * (1 - t_max) = 1 := by rw [htmax_eq1]; ring
              rw [hτ_eq1, hβ1] at hInU
              exact hw_notU hInU
      obtain ⟨hCont_sp, hSp0, hSp1, hIm_sp⟩ :=
        hSplice3 β₁ γ_rim β₃ S_valid hCont₁ hCont_γ hCont₃ hSeam₁ hSeam₂ hIm₁ hIm₂ hIm₃
      refine ⟨splice3 β₁ γ_rim β₃, hCont_sp, ?_, ?_, hIm_sp⟩
      · rw [hSp0]
        dsimp [β₁]
        rw [zero_mul, hβ0]
      · rw [hSp1]
        dsimp [β₃]
        have h1 : t_max + 1 * (1 - t_max) = 1 := by ring
        rw [h1, hβ1]
    · refine ⟨β, hCont_β, hβ0, hβ1, ?_⟩
      intro t ht
      refine ⟨(hβ_av t ht).1, ?_⟩
      rintro (hInE | hInU)
      · exact (hβ_av t ht).2 hInE
      · exact hHit ⟨t, ht, hInU⟩

  let D_at : Fin caps.length → Set R3 := fun a => (caps[a.val]'a.isLt).2.2.1
  let L_at : Fin caps.length → List R3 := fun a => (caps[a.val]'a.isLt).2.2.2
  let U_at : Fin caps.length → Set R3 := fun a => D_at a \ polyChain3D (L_at a)

  have hFoldCaps : ∀ (n : ℕ), n ≤ caps.length →
      ∀ (w : R3) (β₀ : ℝ → R3),
        (∀ a : Fin caps.length, a.val < n → w ∉ U_at a) →
        ContinuousOn β₀ (Set.Icc (0 : ℝ) 1) →
        β₀ 0 = z₀ → β₀ 1 = w →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, β₀ t ∈ S_core \ Δ_union) →
        ∃ β_n : ℝ → R3,
          ContinuousOn β_n (Set.Icc (0 : ℝ) 1) ∧
          β_n 0 = z₀ ∧ β_n 1 = w ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 1,
            β_n t ∈ (S_core \ Δ_union) \ ⋃ (a : Fin caps.length) (_ : a.val < n), U_at a := by
    intro n
    induction n with
    | zero =>
      intro _ w β₀ _ hCont h0 h1 hav
      refine ⟨β₀, hCont, h0, h1, ?_⟩
      intro t ht
      refine ⟨hav t ht, ?_⟩
      simp
    | succ n ih =>
      intro hn1 w β₀ hw hCont h0 h1 hav
      obtain ⟨β_n, hCont_n, h0_n, h1_n, hav_n⟩ :=
        ih (by omega) w β₀ (fun a ha => hw a (Nat.lt_succ_of_lt ha)) hCont h0 h1 hav
      let a_cur : Fin caps.length := ⟨n, hn1⟩
      let c_cur := caps[n]'hn1
      let E_prev : Set R3 := ⋃ (a : Fin caps.length) (_ : a.val < n), U_at a
      have hc_mem : c_cur ∈ caps := List.getElem_mem _
      have hValid_cur : pbIsValidCapOn m S_core S_big Δ_union c_cur := (hCaps c_cur hc_mem).1
      have hz₀_cur : z₀ ∉ c_cur.2.2.1 := hz₀_out c_cur hc_mem
      have hw_cur : w ∉ U_at a_cur := hw a_cur (Nat.lt_succ_self n)
      have hDisj_cur : Disjoint c_cur.2.2.1 E_prev := by
        rw [Set.disjoint_left]
        intro y hyD hyE
        simp only [E_prev, Set.mem_iUnion] at hyE
        rcases hyE with ⟨a, ha, hyU⟩
        have hne : a_cur ≠ a := fun h => by
          have hv := congrArg Fin.val h
          dsimp [a_cur] at hv
          omega
        exact Set.disjoint_left.mp (hDisj a_cur a hne) hyD hyU.1
      obtain ⟨β_next, hCont_next, h0_next, h1_next, hav_next⟩ :=
        hSingleCap c_cur E_prev hValid_cur hDisj_cur hz₀_cur w β_n hw_cur
          hCont_n h0_n h1_n hav_n
      refine ⟨β_next, hCont_next, h0_next, h1_next, ?_⟩
      intro t ht
      have hmem := hav_next t ht
      refine ⟨hmem.1, ?_⟩
      simp only [Set.mem_iUnion]
      rintro ⟨a, ha, hy⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha) with hlt | heq
      · exact hmem.2 (Or.inl (by simp only [E_prev, Set.mem_iUnion]; exact ⟨a, hlt, hy⟩))
      · have ha_eq : a = a_cur := Fin.ext heq
        rw [ha_eq] at hy
        exact hmem.2 (Or.inr hy)

  have hToBig : ∀ y : R3, y ∈ S_core →
      (∀ a : Fin caps.length, y ∉ U_at a) → y ∈ S_big := by
    intro y hy_core hy_notU
    apply hOut
    refine ⟨hy_core, ?_⟩
    simp only [Set.mem_iUnion]
    rintro ⟨c, hc, hyc⟩
    obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp hc
    subst hEq
    exact hy_notU ⟨i, hi⟩ hyc

  by_cases hEnd : ∃ idx : Fin caps.length, z₁ ∈ U_at idx
  · obtain ⟨idx_s, hz₁_U⟩ := hEnd
    let c_s := caps[idx_s.val]'idx_s.isLt
    have hcs_mem : c_s ∈ caps := List.getElem_mem _
    let side := c_s.1
    let k := c_s.2.1
    let D_s := D_at idx_s
    let L_s := L_at idx_s
    let U_s := U_at idx_s
    obtain ⟨⟨_, hComp_Ds, _, _, _, hCl_outs, _, hRim_bigs⟩, hBox_s⟩ := hCaps c_s hcs_mem
    have hz₁_box : z₁ ∈ Box_of side k := hBox_s hz₁_U.1
    let S_out : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ α ⁻¹' (S_core \ U_s)
    have hCl_Sout : IsClosed S_out :=
      hCont_α.preimage_isClosed_of_isClosed isClosed_Icc hCl_outs
    have hComp_Sout : IsCompact S_out :=
      IsCompact.of_isClosed_subset isCompact_Icc hCl_Sout Set.inter_subset_left
    have h0_Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
    have h0_Sout : (0 : ℝ) ∈ S_out := by
      refine ⟨h0_Icc, (hα_av 0 h0_Icc).1, ?_⟩
      rw [hα0]
      intro hz0_U
      exact hz₀_out c_s hcs_mem hz0_U.1
    obtain ⟨t_exit, htex_Sout, hMax_tex⟩ :=
      hComp_Sout.exists_isMaxOn ⟨0, h0_Sout⟩ continuousOn_id
    have hMax_out : ∀ t ∈ S_out, t ≤ t_exit := isMaxOn_iff.mp hMax_tex
    have htex_Icc : t_exit ∈ Set.Icc (0 : ℝ) 1 := htex_Sout.1
    have hz₁'_notU : α t_exit ∉ U_s := htex_Sout.2.2
    have htex_ne1 : t_exit ≠ 1 := fun h1 => hz₁'_notU (by rwa [h1, hα1])
    have htex_lt1 : t_exit < 1 := lt_of_le_of_ne htex_Icc.2 htex_ne1
    let z₁' : R3 := α t_exit
    have hz₁'_D : z₁' ∈ D_s := by
      by_contra hnotD
      let F_Ds : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ α ⁻¹' D_s
      have hCl_FDs : IsClosed F_Ds :=
        hCont_α.preimage_isClosed_of_isClosed isClosed_Icc hComp_Ds.isClosed
      have htex_compl : t_exit ∈ F_Dsᶜ := fun hF => hnotD hF.2
      obtain ⟨ε, hε_pos, hBall⟩ :=
        Metric.isOpen_iff.mp hCl_FDs.isOpen_compl t_exit htex_compl
      let δ : ℝ := min (ε / 2) ((1 - t_exit) / 2)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
      have hδ_le_ε : δ ≤ ε / 2 := min_le_left _ _
      have hδ_le_1 : δ ≤ (1 - t_exit) / 2 := min_le_right _ _
      let τ : ℝ := t_exit + δ
      have hτ_Icc : τ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by dsimp [τ]; linarith [htex_Icc.1], by dsimp [τ]; linarith⟩
      have hτ_not_Sout : τ ∉ S_out := fun hIn => by
        have hle := hMax_out τ hIn
        dsimp [τ] at hle
        linarith
      have hατ_U : α τ ∈ U_s := by
        by_contra hnotU
        exact hτ_not_Sout ⟨hτ_Icc, (hα_av τ hτ_Icc).1, hnotU⟩
      have hτ_ball : τ ∈ Metric.ball t_exit ε := by
        rw [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs]
        have hdiff : τ - t_exit = δ := by dsimp [τ]; ring
        rw [hdiff, abs_of_pos hδ_pos]
        linarith
      exact hBall hτ_ball ⟨hτ_Icc, hατ_U.1⟩
    have hz₁'_rim : z₁' ∈ polyChain3D L_s := by
      by_contra hnotRim
      exact hz₁'_notU ⟨hz₁'_D, hnotRim⟩
    have hz₁'_big : z₁' ∈ S_big := (hRim_bigs hz₁'_rim).1
    have hz₁'_box : z₁' ∈ Box_of side k := hBox_s hz₁'_D
    have hz₁'_all_notU : ∀ a : Fin caps.length, z₁' ∉ U_at a := by
      intro a
      by_cases ha_eq : a = idx_s
      · subst ha_eq
        exact hz₁'_notU
      · intro hz_Ua
        exact Set.disjoint_left.mp (hDisj idx_s a (Ne.symm ha_eq)) hz₁'_D hz_Ua.1
    let α₀ : ℝ → R3 := fun s => α (s * t_exit)
    have hMaps_α₀ : ∀ s ∈ Set.Icc (0 : ℝ) 1, s * t_exit ∈ Set.Icc (0 : ℝ) 1 := by
      intro s hs
      refine ⟨mul_nonneg hs.1 htex_Icc.1, ?_⟩
      calc s * t_exit ≤ 1 * t_exit := mul_le_mul_of_nonneg_right hs.2 htex_Icc.1
        _ ≤ 1 := by linarith [htex_Icc.2]
    have hCont_α₀ : ContinuousOn α₀ (Set.Icc (0 : ℝ) 1) :=
      hCont_α.comp (continuous_id.mul continuous_const).continuousOn hMaps_α₀
    have hα₀_0 : α₀ 0 = z₀ := by dsimp [α₀]; rw [zero_mul, hα0]
    have hα₀_1 : α₀ 1 = z₁' := by dsimp [α₀, z₁']; rw [one_mul]
    obtain ⟨α', hCont_α', hα'0, hα'1, hα'_av⟩ :=
      hFoldCaps caps.length le_rfl z₁' α₀ (fun a _ => hz₁'_all_notU a)
        hCont_α₀ hα₀_0 hα₀_1 (fun s hs => hα_av _ (hMaps_α₀ s hs))
    refine Or.inr ⟨side, k, hz₁_box, z₁', ⟨hz₁'_big, hz₁'_box⟩, α', hCont_α', hα'0, hα'1, ?_⟩
    intro t ht
    have hmem := hα'_av t ht
    refine ⟨hToBig (α' t) hmem.1.1 ?_, hmem.1.2⟩
    intro a ha_U
    exact hmem.2 (by simp only [Set.mem_iUnion]; exact ⟨a, a.isLt, ha_U⟩)
  · have hz₁_all_notU : ∀ a : Fin caps.length, z₁ ∉ U_at a := fun a ha => hEnd ⟨a, ha⟩
    have hz₁_big : z₁ ∈ S_big := hToBig z₁ hz₁_core hz₁_all_notU
    obtain ⟨α', hCont_α', hα'0, hα'1, hα'_av⟩ :=
      hFoldCaps caps.length le_rfl z₁ α (fun a _ => hz₁_all_notU a) hCont_α hα0 hα1 hα_av
    refine Or.inl ⟨hz₁_big, α', hCont_α', hα'0, hα'1, ?_⟩
    intro t ht
    have hmem := hα'_av t ht
    refine ⟨hToBig (α' t) hmem.1.1 ?_, hmem.1.2⟩
    intro a ha_U
    exact hmem.2 (by simp only [Set.mem_iUnion]; exact ⟨a, a.isLt, ha_U⟩)

