import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part03

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem zhcps_sign_definite_chart_pushforward_and_inv : ∀ (n : ℕ) (Φ : (Fin n → ℝ) →ᵃ[ℝ] R3)
      (ρ : ℝ) (i₀ : Fin 3) (σ₀ : ℝ) (q_c : R3) (η : ℝ)
      (piChart : R3 → ℝ × ℝ) (piInv : ℝ × ℝ → R3) (conePlanes : List R3)
      (T_orig : List ((Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)))
      (V₀ : List (Fin n → ℝ))
      (S_list : List ((Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)))
      (alphas : List (List ℝ)),
      let S_dom := plCubeBdry ρ \ cubeFacePatchOpen ρ i₀ σ₀ q_c η
      let R_car : Set (Fin n → ℝ) := ⋃ T₀ ∈ T_orig, zhFlagTriHull T₀
      let V_sub := zhcpsFlatBdryVerts V₀ alphas
      let B := zhcpsFlatBdryPairs V₀ alphas
      let Ψ_rad : (Fin n → ℝ) → (ℝ × ℝ) := fun z => piChart (cubeSphereProj ρ (Φ z))
      let Q_hat := V_sub.map Ψ_rad
      let P_list := S_list.map (fun S => (Ψ_rad S.1, Ψ_rad S.2.1, Ψ_rad S.2.2))
      let Θ_inv := zhcpsEvalChartInv (P_list.zip S_list)
      let P_car : Set (ℝ × ℝ) := ⋃ P ∈ P_list, triHull2D P
      (∀ q ∈ S_dom, piInv (piChart q) = q) →
      (∀ v₁ v₂ v₃ : R3,
        let H := convexHull ℝ ({v₁, v₂, v₃} : Set R3)
        (∀ v ∈ H, 0 < cubeNorm3 v ∧ cubeSphereProj ρ v ∈ S_dom) →
        (∀ n_pl ∈ conePlanes, (∀ v ∈ H, inner ℝ n_pl v ≤ 0) ∨ (∀ v ∈ H, 0 ≤ inner ℝ n_pl v)) →
        let p₁ := piChart (cubeSphereProj ρ v₁)
        let p₂ := piChart (cubeSphereProj ρ v₂)
        let p₃ := piChart (cubeSphereProj ρ v₃)
        piChart '' (cubeSphereProj ρ '' H) = triHull2D (p₁, p₂, p₃) ∧
        (0 < det3Vec v₁ v₂ v₃ → 0 < det2D (p₂ - p₁) (p₃ - p₁))) →
      (∀ T₀ ∈ T_orig, ∀ z ∈ zhFlagTriHull T₀,
        0 < cubeNorm3 (Φ z) ∧ cubeSphereProj ρ (Φ z) ∈ S_dom) →
      Set.InjOn (fun z => cubeSphereProj ρ (Φ z)) R_car →
      ZHCPSMeshState Φ T_orig V₀ conePlanes S_list alphas →
      (3 ≤ V_sub.length ∧
       B.length = V_sub.length ∧
       ∀ i : Fin V_sub.length, ∀ hiB : i.val < B.length,
         B[i.val]'hiB =
           (V_sub[i.val]'i.isLt,
            V_sub[(i.val + 1) % V_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) →
      Set.InjOn Ψ_rad R_car ∧
      (∀ i : Fin V_sub.length,
        let w₀ := V_sub[i.val]'i.isLt
        let w₁ := V_sub[(i.val + 1) % V_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
        segment ℝ w₀ w₁ ⊆ R_car ∧
        Ψ_rad '' (segment ℝ w₀ w₁) = segment ℝ (Ψ_rad w₀) (Ψ_rad w₁) ∧
        ∀ β ∈ Set.Icc (0 : ℝ) 1,
          Θ_inv ((1 - β) • Ψ_rad w₀ + β • Ψ_rad w₁) = (1 - β) • w₀ + β • w₁) ∧
      P_list ≠ [] ∧
      (∀ P ∈ P_list, 0 < det2D (P.2.1 - P.1) (P.2.2 - P.1)) ∧
      List.Pairwise (fun P₁ P₂ => Disjoint (triInt2D P₁) (triInt2D P₂)) P_list ∧
      (∀ i : Fin Q_hat.length,
        let a := Q_hat[i.val]'i.isLt
        let c := Q_hat[(i.val + 1) % Q_hat.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
        ∃! idx : Fin P_list.length, zhFlagHasUndirEdge (P_list[idx.val]'idx.isLt) a c) ∧
      (∀ idx : Fin P_list.length, ∀ x y : ℝ × ℝ,
        x ≠ y →
        zhFlagHasUndirEdge (P_list[idx.val]'idx.isLt) x y →
        (¬ ∃ i : Fin Q_hat.length,
          ({x, y} : Set (ℝ × ℝ)) =
            {Q_hat[i.val]'i.isLt,
             Q_hat[(i.val + 1) % Q_hat.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))}) →
        ∃! idx₂ : Fin P_list.length,
          idx₂ ≠ idx ∧ zhFlagHasUndirEdge (P_list[idx₂.val]'idx₂.isLt) x y) ∧
      ContinuousOn Θ_inv P_car ∧
      Set.BijOn Θ_inv P_car R_car ∧
      (∀ P ∈ P_list,
        (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin n → ℝ), Set.EqOn Θ_inv A (triHull2D P)) ∧
        (∃ T₀ ∈ T_orig, Θ_inv '' (triHull2D P) ⊆ zhFlagTriHull T₀)) :=
by
  classical
  intro n Φ ρ i₀ σ₀ q_c η piChart piInv conePlanes T_orig V₀ S_list alphas
  intro S_dom R_car V_sub B Ψ_rad Q_hat P_list Θ_inv P_car
  intro hChartLeft hChartCone hOrigDom hInjProj hMesh hBdryRel
  rcases hMesh with ⟨hS_ne, _, _, hUnionS, hPropsS, hConfS, _, hEdgeB, hEdgeInt⟩
  rcases hBdryRel with ⟨_, hB_len, hB_eq⟩

  have hP_len : P_list.length = S_list.length := List.length_map _
  have hQ_len : Q_hat.length = V_sub.length := List.length_map _

  
  have hDomR : ∀ z ∈ R_car, 0 < cubeNorm3 (Φ z) ∧ cubeSphereProj ρ (Φ z) ∈ S_dom := by
    intro z hz
    obtain ⟨T₀, hT₀, hzT₀⟩ := Set.mem_iUnion₂.mp hz
    exact hOrigDom T₀ hT₀ z hzT₀

  have hInjPsi : Set.InjOn Ψ_rad R_car := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have h1 : piInv (Ψ_rad z₁) = cubeSphereProj ρ (Φ z₁) := hChartLeft _ (hDomR z₁ hz₁).2
    have h2 : piInv (Ψ_rad z₂) = cubeSphereProj ρ (Φ z₂) := hChartLeft _ (hDomR z₂ hz₂).2
    have hProjEq : cubeSphereProj ρ (Φ z₁) = cubeSphereProj ρ (Φ z₂) := by
      rw [← h1, ← h2, hEq]
    exact hInjProj hz₁ hz₂ hProjEq

  have hConePush3 : ∀ S ∈ S_list,
      ∀ u₁ ∈ zhFlagTriHull S, ∀ u₂ ∈ zhFlagTriHull S, ∀ u₃ ∈ zhFlagTriHull S,
        Ψ_rad '' convexHull ℝ ({u₁, u₂, u₃} : Set (Fin n → ℝ)) =
          triHull2D (Ψ_rad u₁, Ψ_rad u₂, Ψ_rad u₃) ∧
        (0 < det3Vec (Φ u₁) (Φ u₂) (Φ u₃) →
          0 < det2D (Ψ_rad u₂ - Ψ_rad u₁) (Ψ_rad u₃ - Ψ_rad u₁)) := by
    intro S hS u₁ hu₁ u₂ hu₂ u₃ hu₃
    obtain ⟨⟨T₀, hT₀, hSubT₀⟩, _, hSignsS⟩ := hPropsS S hS
    let K : Set (Fin n → ℝ) := convexHull ℝ ({u₁, u₂, u₃} : Set (Fin n → ℝ))
    have hK_sub_S : K ⊆ zhFlagTriHull S := by
      refine convexHull_min ?_ (convex_convexHull ℝ (zhFlagTriVerts S))
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hH_eq : convexHull ℝ ({Φ u₁, Φ u₂, Φ u₃} : Set R3) = Φ '' K := by
      rw [AffineMap.image_convexHull Φ, Set.image_insert_eq, Set.image_pair]
    have hH_dom : ∀ v ∈ convexHull ℝ ({Φ u₁, Φ u₂, Φ u₃} : Set R3),
        0 < cubeNorm3 v ∧ cubeSphereProj ρ v ∈ S_dom := by
      rw [hH_eq]
      rintro _ ⟨z, hzK, rfl⟩
      exact hOrigDom T₀ hT₀ z (hSubT₀ (hK_sub_S hzK))
    have hH_signs : ∀ n_pl ∈ conePlanes,
        (∀ v ∈ convexHull ℝ ({Φ u₁, Φ u₂, Φ u₃} : Set R3), inner ℝ n_pl v ≤ 0) ∨
        (∀ v ∈ convexHull ℝ ({Φ u₁, Φ u₂, Φ u₃} : Set R3), 0 ≤ inner ℝ n_pl v) := by
      intro n_pl hn_pl
      rw [hH_eq]
      rcases hSignsS n_pl hn_pl with hle | hge
      · left; rintro _ ⟨z, hzK, rfl⟩; exact hle z (hK_sub_S hzK)
      · right; rintro _ ⟨z, hzK, rfl⟩; exact hge z (hK_sub_S hzK)
    have hc := hChartCone (Φ u₁) (Φ u₂) (Φ u₃) hH_dom hH_signs
    dsimp only at hc
    have hImgComp :
        piChart '' (cubeSphereProj ρ '' convexHull ℝ ({Φ u₁, Φ u₂, Φ u₃} : Set R3)) =
          Ψ_rad '' K := by
      rw [hH_eq]
      ext p
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
        exact ⟨z, hz, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨cubeSphereProj ρ (Φ z), ⟨Φ z, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
    rw [hImgComp] at hc
    exact hc

  have hTriSpec : ∀ S ∈ S_list,
      zhFlagTriHull S ⊆ R_car ∧
      Ψ_rad '' (zhFlagTriHull S) = triHull2D (Ψ_rad S.1, Ψ_rad S.2.1, Ψ_rad S.2.2) ∧
      0 < det2D (Ψ_rad S.2.1 - Ψ_rad S.1) (Ψ_rad S.2.2 - Ψ_rad S.1) ∧
      (∀ x ∈ zhFlagTriHull S, ∀ y ∈ zhFlagTriHull S,
        Ψ_rad '' (segment ℝ x y) = segment ℝ (Ψ_rad x) (Ψ_rad y)) := by
    intro S hS
    have hSubR : zhFlagTriHull S ⊆ R_car := by
      dsimp only [R_car]
      rw [← hUnionS]
      exact fun z hz => Set.mem_iUnion₂.mpr ⟨S, hS, hz⟩
    have hv1 : S.1 ∈ zhFlagTriHull S :=
      subset_convexHull ℝ (zhFlagTriVerts S) (by simp [zhFlagTriVerts])
    have hv2 : S.2.1 ∈ zhFlagTriHull S :=
      subset_convexHull ℝ (zhFlagTriVerts S) (by simp [zhFlagTriVerts])
    have hv3 : S.2.2 ∈ zhFlagTriHull S :=
      subset_convexHull ℝ (zhFlagTriVerts S) (by simp [zhFlagTriVerts])
    have hcFull := hConePush3 S hS S.1 hv1 S.2.1 hv2 S.2.2 hv3
    refine ⟨hSubR, hcFull.1, hcFull.2 (hPropsS S hS).2.1, ?_⟩
    intro x hx y hy
    have hcSeg := (hConePush3 S hS x hx y hy y hy).1
    have hSet1 : ({x, y, y} : Set (Fin n → ℝ)) = {x, y} := by ext; simp
    have hSet2 : ({Ψ_rad x, Ψ_rad y, Ψ_rad y} : Set (ℝ × ℝ)) = {Ψ_rad x, Ψ_rad y} := by ext; simp
    dsimp only [triHull2D] at hcSeg
    rw [hSet1, convexHull_pair, hSet2, convexHull_pair] at hcSeg
    exact hcSeg

  have hVertsSubR : ∀ S ∈ S_list, zhFlagTriVerts S ⊆ R_car :=
    fun S hS _ hz => (hTriSpec S hS).1 (subset_convexHull ℝ _ hz)

  have hPlist_ne : P_list ≠ [] := fun h => hS_ne (List.map_eq_nil_iff.mp h)

  have hPlist_det : ∀ P ∈ P_list, 0 < det2D (P.2.1 - P.1) (P.2.2 - P.1) := by
    intro P hP
    rcases List.mem_map.mp hP with ⟨S, hS, rfl⟩
    exact (hTriSpec S hS).2.2.1

  
  have hPushPair : ∀ S ∈ S_list, ∀ u ∈ zhFlagTriHull S, ∀ v ∈ zhFlagTriHull S,
      Ψ_rad '' convexHull ℝ ({u, v} : Set (Fin n → ℝ)) =
        convexHull ℝ (Ψ_rad '' ({u, v} : Set (Fin n → ℝ))) := by
    intro S hS u hu v hv
    rw [convexHull_pair, (hTriSpec S hS).2.2.2 u hu v hv, Set.image_pair, convexHull_pair]

  have hPushSub : ∀ S ∈ S_list, ∀ W ⊆ zhFlagTriVerts S,
      Ψ_rad '' convexHull ℝ W = convexHull ℝ (Ψ_rad '' W) := by
    intro S hS W hW
    have hv1 : S.1 ∈ zhFlagTriHull S :=
      subset_convexHull ℝ (zhFlagTriVerts S) (by simp [zhFlagTriVerts])
    have hv2 : S.2.1 ∈ zhFlagTriHull S :=
      subset_convexHull ℝ (zhFlagTriVerts S) (by simp [zhFlagTriVerts])
    have hv3 : S.2.2 ∈ zhFlagTriHull S :=
      subset_convexHull ℝ (zhFlagTriVerts S) (by simp [zhFlagTriVerts])
    by_cases h1 : S.1 ∈ W <;> by_cases h2 : S.2.1 ∈ W <;> by_cases h3 : S.2.2 ∈ W
    · have hEq : W = zhFlagTriVerts S := by
        ext z; constructor
        · exact fun hz => hW hz
        · intro hz
          simp only [zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
      rw [hEq]
      have hImgV : Ψ_rad '' zhFlagTriVerts S = {Ψ_rad S.1, Ψ_rad S.2.1, Ψ_rad S.2.2} := by
        dsimp only [zhFlagTriVerts]
        rw [Set.image_insert_eq, Set.image_pair]
      rw [hImgV]
      exact (hTriSpec S hS).2.1
    · have hEq : W = {S.1, S.2.1} := by
        ext z; constructor
        · intro hz
          have hzV := hW hz
          simp only [zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hzV
          rcases hzV with rfl | rfl | rfl
          · exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _ rfl
          · exact False.elim (h3 hz)
        · intro hz
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl <;> assumption
      rw [hEq]; exact hPushPair S hS S.1 hv1 S.2.1 hv2
    · have hEq : W = {S.1, S.2.2} := by
        ext z; constructor
        · intro hz
          have hzV := hW hz
          simp only [zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hzV
          rcases hzV with rfl | rfl | rfl
          · exact Set.mem_insert _ _
          · exact False.elim (h2 hz)
          · exact Set.mem_insert_of_mem _ rfl
        · intro hz
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl <;> assumption
      rw [hEq]; exact hPushPair S hS S.1 hv1 S.2.2 hv3
    · have hEq : W = {S.1} := by
        ext z; constructor
        · intro hz
          have hzV := hW hz
          simp only [zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hzV
          rcases hzV with rfl | rfl | rfl
          · rfl
          · exact False.elim (h2 hz)
          · exact False.elim (h3 hz)
        · intro hz; rw [Set.mem_singleton_iff.mp hz]; exact h1
      rw [hEq, convexHull_singleton, Set.image_singleton, convexHull_singleton]
    · have hEq : W = {S.2.1, S.2.2} := by
        ext z; constructor
        · intro hz
          have hzV := hW hz
          simp only [zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hzV
          rcases hzV with rfl | rfl | rfl
          · exact False.elim (h1 hz)
          · exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _ rfl
        · intro hz
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl <;> assumption
      rw [hEq]; exact hPushPair S hS S.2.1 hv2 S.2.2 hv3
    · have hEq : W = {S.2.1} := by
        ext z; constructor
        · intro hz
          have hzV := hW hz
          simp only [zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hzV
          rcases hzV with rfl | rfl | rfl
          · exact False.elim (h1 hz)
          · rfl
          · exact False.elim (h3 hz)
        · intro hz; rw [Set.mem_singleton_iff.mp hz]; exact h2
      rw [hEq, convexHull_singleton, Set.image_singleton, convexHull_singleton]
    · have hEq : W = {S.2.2} := by
        ext z; constructor
        · intro hz
          have hzV := hW hz
          simp only [zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hzV
          rcases hzV with rfl | rfl | rfl
          · exact False.elim (h1 hz)
          · exact False.elim (h2 hz)
          · rfl
        · intro hz; rw [Set.mem_singleton_iff.mp hz]; exact h3
      rw [hEq, convexHull_singleton, Set.image_singleton, convexHull_singleton]
    · have hEq : W = ∅ := by
        ext z; constructor
        · intro hz
          have hzV := hW hz
          simp only [zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hzV
          rcases hzV with rfl | rfl | rfl
          · exact h1 hz
          · exact h2 hz
          · exact h3 hz
        · exact False.elim
      rw [hEq, convexHull_empty, Set.image_empty, convexHull_empty]

  have hConf2D : ∀ i j : Fin S_list.length,
      let S₁ := S_list[i.val]'i.isLt
      let S₂ := S_list[j.val]'j.isLt
      let P₁ := (Ψ_rad S₁.1, Ψ_rad S₁.2.1, Ψ_rad S₁.2.2)
      let P₂ := (Ψ_rad S₂.1, Ψ_rad S₂.2.1, Ψ_rad S₂.2.2)
      triHull2D P₁ ∩ triHull2D P₂ =
        convexHull ℝ (Ψ_rad '' (zhFlagTriVerts S₁ ∩ zhFlagTriVerts S₂)) ∧
      Ψ_rad '' (zhFlagTriVerts S₁ ∩ zhFlagTriVerts S₂) =
        ({P₁.1, P₁.2.1, P₁.2.2} : Set (ℝ × ℝ)) ∩ {P₂.1, P₂.2.1, P₂.2.2} := by
    intro i j
    dsimp only
    set S₁ := S_list[i.val]'i.isLt
    set S₂ := S_list[j.val]'j.isLt
    have hS₁ : S₁ ∈ S_list := List.getElem_mem _
    have hS₂ : S₂ ∈ S_list := List.getElem_mem _
    have hInterH : triHull2D (Ψ_rad S₁.1, Ψ_rad S₁.2.1, Ψ_rad S₁.2.2) ∩
        triHull2D (Ψ_rad S₂.1, Ψ_rad S₂.2.1, Ψ_rad S₂.2.2) =
        convexHull ℝ (Ψ_rad '' (zhFlagTriVerts S₁ ∩ zhFlagTriVerts S₂)) := by
      rw [← (hTriSpec S₁ hS₁).2.1, ← (hTriSpec S₂ hS₂).2.1,
        ← hInjPsi.image_inter (hTriSpec S₁ hS₁).1 (hTriSpec S₂ hS₂).1,
        (hConfS i j).1, hPushSub S₁ hS₁ _ Set.inter_subset_left]
    have hInterV : Ψ_rad '' (zhFlagTriVerts S₁ ∩ zhFlagTriVerts S₂) =
        ({Ψ_rad S₁.1, Ψ_rad S₁.2.1, Ψ_rad S₁.2.2} : Set (ℝ × ℝ)) ∩
          {Ψ_rad S₂.1, Ψ_rad S₂.2.1, Ψ_rad S₂.2.2} := by
      rw [hInjPsi.image_inter (hVertsSubR S₁ hS₁) (hVertsSubR S₂ hS₂)]
      dsimp only [zhFlagTriVerts]
      rw [Set.image_insert_eq, Set.image_pair, Set.image_insert_eq, Set.image_pair]
    exact ⟨hInterH, hInterV⟩

  have hNot3In2 : ∀ {α : Type} {a b c u v : α},
      a ≠ b → b ≠ c → c ≠ a → ¬ (({a, b, c} : Set α) ⊆ {u, v}) := by
    intro α a b c u v hab hbc hca hsub
    have ha : a = u ∨ a = v := by simpa using hsub (by simp)
    have hb : b = u ∨ b = v := by simpa using hsub (by simp)
    have hc : c = u ∨ c = v := by simpa using hsub (by simp)
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc
    · exact hab (ha.trans hb.symm)
    · exact hab (ha.trans hb.symm)
    · exact hca (hc.trans ha.symm)
    · exact hbc (hb.trans hc.symm)
    · exact hbc (hb.trans hc.symm)
    · exact hca (hc.trans ha.symm)
    · exact hab (ha.trans hb.symm)
    · exact hab (ha.trans hb.symm)

  have hPlist_disj : List.Pairwise (fun P₁ P₂ => Disjoint (triInt2D P₁) (triInt2D P₂)) P_list := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hiS : i < S_list.length := by rwa [← hP_len]
    have hjS : j < S_list.length := by rwa [← hP_len]
    let iS : Fin S_list.length := ⟨i, hiS⟩
    let jS : Fin S_list.length := ⟨j, hjS⟩
    have hij_ne : iS ≠ jS := fun h => Nat.ne_of_lt hij (congrArg Fin.val h)
    set S₁ := S_list[i]'hiS
    set S₂ := S_list[j]'hjS
    have hP₁_eq : P_list[i]'hi = (Ψ_rad S₁.1, Ψ_rad S₁.2.1, Ψ_rad S₁.2.2) := List.getElem_map _
    have hP₂_eq : P_list[j]'hj = (Ψ_rad S₂.1, Ψ_rad S₂.2.1, Ψ_rad S₂.2.2) := List.getElem_map _
    rw [hP₁_eq, hP₂_eq]
    set P₁ := (Ψ_rad S₁.1, Ψ_rad S₁.2.1, Ψ_rad S₁.2.2)
    set P₂ := (Ψ_rad S₂.1, Ψ_rad S₂.2.1, Ψ_rad S₂.2.2)
    have hS₁ : S₁ ∈ S_list := List.getElem_mem _
    have hS₂ : S₂ ∈ S_list := List.getElem_mem _
    have hDet₁ : 0 < det2D (P₁.2.1 - P₁.1) (P₁.2.2 - P₁.1) := (hTriSpec S₁ hS₁).2.2.1
    have h12 : P₁.1 ≠ P₁.2.1 := by
      intro h; rw [h] at hDet₁; simp [det2D] at hDet₁
    have h23 : P₁.2.1 ≠ P₁.2.2 := by
      intro h; rw [h] at hDet₁; unfold det2D at hDet₁; linarith
    have h31 : P₁.2.2 ≠ P₁.1 := by
      intro h; rw [h] at hDet₁; simp [det2D] at hDet₁
    let V₁ : Set (ℝ × ℝ) := {P₁.1, P₁.2.1, P₁.2.2}
    let V₂ : Set (ℝ × ℝ) := {P₂.1, P₂.2.1, P₂.2.2}
    have hVne : V₁ ≠ V₂ := by
      intro hVeq
      apply (hConfS iS jS).2 hij_ne
      have hImg1 : Ψ_rad '' zhFlagTriVerts S₁ = V₁ := by
        dsimp only [zhFlagTriVerts, V₁]; rw [Set.image_insert_eq, Set.image_pair]
      have hImg2 : Ψ_rad '' zhFlagTriVerts S₂ = V₂ := by
        dsimp only [zhFlagTriVerts, V₂]; rw [Set.image_insert_eq, Set.image_pair]
      apply Set.Subset.antisymm
      · intro u hu
        have hpu : Ψ_rad u ∈ Ψ_rad '' zhFlagTriVerts S₂ := by
          rw [hImg2, ← hVeq, ← hImg1]; exact Set.mem_image_of_mem _ hu
        rcases hpu with ⟨v, hv, hpuv⟩
        have huv : u = v := hInjPsi (hVertsSubR S₁ hS₁ hu) (hVertsSubR S₂ hS₂ hv) hpuv.symm
        rw [huv]
        exact hv
      · intro v hv
        have hpv : Ψ_rad v ∈ Ψ_rad '' zhFlagTriVerts S₁ := by
          rw [hImg1, hVeq, ← hImg2]; exact Set.mem_image_of_mem _ hv
        rcases hpv with ⟨u, hu, hpuv⟩
        have hvu : v = u := hInjPsi (hVertsSubR S₂ hS₂ hv) (hVertsSubR S₁ hS₁ hu) hpuv.symm
        rw [hvu]
        exact hu
    have hNotSub : ¬ (V₁ ⊆ V₂) := by
      intro hSub
      by_cases hd : P₂.1 ∈ V₁
      · by_cases he : P₂.2.1 ∈ V₁
        · by_cases hf : P₂.2.2 ∈ V₁
          · apply hVne
            refine Set.Subset.antisymm hSub ?_
            intro z hz
            simp only [V₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
            rcases hz with rfl | rfl | rfl <;> assumption
          · refine hNot3In2 h12 h23 h31 (u := P₂.1) (v := P₂.2.1) (fun z hz => ?_)
            have hz2 := hSub hz
            simp only [V₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hz2 ⊢
            rcases hz2 with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact False.elim (hf hz)
        · refine hNot3In2 h12 h23 h31 (u := P₂.1) (v := P₂.2.2) (fun z hz => ?_)
          have hz2 := hSub hz
          simp only [V₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hz2 ⊢
          rcases hz2 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact False.elim (he hz)
          · exact Or.inr rfl
      · refine hNot3In2 h12 h23 h31 (u := P₂.2.1) (v := P₂.2.2) (fun z hz => ?_)
        have hz2 := hSub hz
        simp only [V₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hz2 ⊢
        rcases hz2 with rfl | rfl | rfl
        · exact False.elim (hd hz)
        · exact Or.inl rfl
        · exact Or.inr rfl
    have hInterHull : triHull2D P₁ ∩ triHull2D P₂ = convexHull ℝ (V₁ ∩ V₂) := by
      rw [(hConf2D iS jS).1, (hConf2D iS jS).2]
    have hInterEdges : triHull2D P₁ ∩ triHull2D P₂ ⊆ triEdges2D P₁ := by
      rw [hInterHull]
      by_cases ha : P₁.1 ∈ V₂
      · by_cases hb : P₁.2.1 ∈ V₂
        · have hc : P₁.2.2 ∉ V₂ := fun hc => hNotSub (fun z hz => by
            simp only [V₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
            rcases hz with rfl | rfl | rfl <;> assumption)
          have hSubPair : V₁ ∩ V₂ ⊆ ({P₁.1, P₁.2.1} : Set (ℝ × ℝ)) := by
            rintro z ⟨hz1, hz2⟩
            simp only [V₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hz1 ⊢
            rcases hz1 with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact False.elim (hc hz2)
          intro x hx
          have hxSeg : x ∈ segment ℝ P₁.1 P₁.2.1 := by
            rw [← convexHull_pair]; exact convexHull_mono hSubPair hx
          simp only [triEdges2D, Set.mem_union]
          exact Or.inl (Or.inl hxSeg)
        · have hSubPair : V₁ ∩ V₂ ⊆ ({P₁.2.2, P₁.1} : Set (ℝ × ℝ)) := by
            rintro z ⟨hz1, hz2⟩
            simp only [V₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hz1 ⊢
            rcases hz1 with rfl | rfl | rfl
            · exact Or.inr rfl
            · exact False.elim (hb hz2)
            · exact Or.inl rfl
          intro x hx
          have hxSeg : x ∈ segment ℝ P₁.2.2 P₁.1 := by
            rw [← convexHull_pair]; exact convexHull_mono hSubPair hx
          simp only [triEdges2D, Set.mem_union]
          exact Or.inr hxSeg
      · have hSubPair : V₁ ∩ V₂ ⊆ ({P₁.2.1, P₁.2.2} : Set (ℝ × ℝ)) := by
          rintro z ⟨hz1, hz2⟩
          simp only [V₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hz1 ⊢
          rcases hz1 with rfl | rfl | rfl
          · exact False.elim (ha hz2)
          · exact Or.inl rfl
          · exact Or.inr rfl
        intro x hx
        have hxSeg : x ∈ segment ℝ P₁.2.1 P₁.2.2 := by
          rw [← convexHull_pair]; exact convexHull_mono hSubPair hx
        simp only [triEdges2D, Set.mem_union]
        exact Or.inl (Or.inr hxSeg)
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact hx1.2 (hInterEdges ⟨hx1.1, hx2.1⟩)

  
  have hEdgeMemVerts : ∀ {α : Type} {T : α × α × α} {x y : α},
      zhFlagHasUndirEdge T x y →
      x ∈ ({T.1, T.2.1, T.2.2} : Set α) ∧ y ∈ ({T.1, T.2.1, T.2.2} : Set α) := by
    intro α T x y hE
    have hx : x ∈ ({x, y} : Set α) := by simp
    have hy : y ∈ ({x, y} : Set α) := by simp
    rcases hE with hEq | hEq | hEq
    · rw [hEq] at hx hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
      tauto
    · rw [hEq] at hx hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
      tauto
    · rw [hEq] at hx hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
      tauto

  have hPairInj : ∀ {a b c d : Fin n → ℝ},
      a ∈ R_car → b ∈ R_car → c ∈ R_car → d ∈ R_car →
      (({Ψ_rad a, Ψ_rad b} : Set (ℝ × ℝ)) = {Ψ_rad c, Ψ_rad d} ↔
        ({a, b} : Set (Fin n → ℝ)) = {c, d}) := by
    intro a b c d ha hb hc hd
    constructor
    · intro hEq
      ext z
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | rfl)
        · have hz : Ψ_rad z ∈ ({Ψ_rad c, Ψ_rad d} : Set (ℝ × ℝ)) := by rw [← hEq]; simp
          rcases hz with hzc | hzd
          · exact Or.inl (hInjPsi ha hc hzc)
          · exact Or.inr (hInjPsi ha hd hzd)
        · have hz : Ψ_rad z ∈ ({Ψ_rad c, Ψ_rad d} : Set (ℝ × ℝ)) := by rw [← hEq]; simp
          rcases hz with hzc | hzd
          · exact Or.inl (hInjPsi hb hc hzc)
          · exact Or.inr (hInjPsi hb hd hzd)
      · rintro (rfl | rfl)
        · have hz : Ψ_rad z ∈ ({Ψ_rad a, Ψ_rad b} : Set (ℝ × ℝ)) := by rw [hEq]; simp
          rcases hz with hza | hzb
          · exact Or.inl (hInjPsi hc ha hza)
          · exact Or.inr (hInjPsi hc hb hzb)
        · have hz : Ψ_rad z ∈ ({Ψ_rad a, Ψ_rad b} : Set (ℝ × ℝ)) := by rw [hEq]; simp
          rcases hz with hza | hzb
          · exact Or.inl (hInjPsi hd ha hza)
          · exact Or.inr (hInjPsi hd hb hzb)
    · intro hEq
      have hImg := congrArg (fun X : Set (Fin n → ℝ) => Ψ_rad '' X) hEq
      simpa only [Set.image_pair] using hImg

  have hEdgeIff : ∀ S ∈ S_list, ∀ {u v : Fin n → ℝ}, u ∈ R_car → v ∈ R_car →
      (zhFlagHasUndirEdge (Ψ_rad S.1, Ψ_rad S.2.1, Ψ_rad S.2.2) (Ψ_rad u) (Ψ_rad v) ↔
        zhFlagHasUndirEdge S u v) := by
    intro S hS u v hu hv
    have h1 : S.1 ∈ R_car := hVertsSubR S hS (by simp [zhFlagTriVerts])
    have h2 : S.2.1 ∈ R_car := hVertsSubR S hS (by simp [zhFlagTriVerts])
    have h3 : S.2.2 ∈ R_car := hVertsSubR S hS (by simp [zhFlagTriVerts])
    unfold zhFlagHasUndirEdge
    dsimp only
    rw [hPairInj hu hv h1 h2, hPairInj hu hv h2 h3, hPairInj hu hv h3 h1]

  have hBdryVertsAndSeg : ∀ i : Fin V_sub.length,
      let w₀ := V_sub[i.val]'i.isLt
      let w₁ := V_sub[(i.val + 1) % V_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      (∃ idxS : Fin S_list.length,
        w₀ ∈ zhFlagTriVerts (S_list[idxS.val]'idxS.isLt) ∧
        w₁ ∈ zhFlagTriVerts (S_list[idxS.val]'idxS.isLt)) ∧
      segment ℝ w₀ w₁ ⊆ R_car ∧
      Ψ_rad '' (segment ℝ w₀ w₁) = segment ℝ (Ψ_rad w₀) (Ψ_rad w₁) := by
    intro i
    dsimp only
    set w₀ := V_sub[i.val]'i.isLt
    set w₁ := V_sub[(i.val + 1) % V_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    have hiB : i.val < B.length := by rw [hB_len]; exact i.isLt
    have hBi : B[i.val]'hiB = (w₀, w₁) := hB_eq i hiB
    obtain ⟨idxS, hIdxS, _⟩ := (hEdgeB ⟨i.val, hiB⟩).2
    dsimp only at hIdxS
    rw [hBi] at hIdxS
    dsimp only at hIdxS
    set S := S_list[idxS.val]'idxS.isLt
    have hS : S ∈ S_list := List.getElem_mem _
    obtain ⟨hw₀V, hw₁V⟩ := hEdgeMemVerts hIdxS
    have hw₀H : w₀ ∈ zhFlagTriHull S := subset_convexHull ℝ _ hw₀V
    have hw₁H : w₁ ∈ zhFlagTriHull S := subset_convexHull ℝ _ hw₁V
    have hSegSubS : segment ℝ w₀ w₁ ⊆ zhFlagTriHull S :=
      (convex_convexHull ℝ _).segment_subset hw₀H hw₁H
    exact ⟨⟨idxS, hw₀V, hw₁V⟩, hSegSubS.trans (hTriSpec S hS).1,
      (hTriSpec S hS).2.2.2 w₀ hw₀H w₁ hw₁H⟩

  have hEdgeMult1 : ∀ i : Fin Q_hat.length,
      let a := Q_hat[i.val]'i.isLt
      let c := Q_hat[(i.val + 1) % Q_hat.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      ∃! idx : Fin P_list.length, zhFlagHasUndirEdge (P_list[idx.val]'idx.isLt) a c := by
    rintro ⟨m, hmQ⟩
    dsimp only
    have hmV : m < V_sub.length := by rwa [← hQ_len]
    have hmB : m < B.length := by rwa [hB_len]
    let iV : Fin V_sub.length := ⟨m, hmV⟩
    set w₀ := V_sub[m]'hmV
    set w₁ := V_sub[(m + 1) % V_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hmV))
    have ha_eq : Q_hat[m]'hmQ = Ψ_rad w₀ := List.getElem_map _
    have hc_eq : Q_hat[(m + 1) % Q_hat.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hmQ)) =
        Ψ_rad w₁ := by
      have hmod : (m + 1) % (List.map Ψ_rad V_sub).length = (m + 1) % V_sub.length := by
        rw [List.length_map]
      dsimp only [Q_hat]
      rw [List.getElem_map]
      simp only [hmod]
      rfl
    rw [ha_eq, hc_eq]
    have hw₀R : w₀ ∈ R_car := (hBdryVertsAndSeg iV).2.1 (left_mem_segment ℝ w₀ w₁)
    have hw₁R : w₁ ∈ R_car := (hBdryVertsAndSeg iV).2.1 (right_mem_segment ℝ w₀ w₁)
    obtain ⟨idxS, hIdxS, hUniqS⟩ := (hEdgeB ⟨m, hmB⟩).2
    dsimp only at hIdxS hUniqS
    have hBi : B[m]'hmB = (w₀, w₁) := hB_eq iV hmB
    rw [hBi] at hIdxS hUniqS
    dsimp only at hIdxS hUniqS
    refine ⟨⟨idxS.val, by rw [hP_len]; exact idxS.isLt⟩, ?_, ?_⟩
    · dsimp only [P_list]
      rw [List.getElem_map]
      exact (hEdgeIff _ (List.getElem_mem _) hw₀R hw₁R).mpr hIdxS
    · intro idxP hIdxP
      have hiS' : idxP.val < S_list.length := by rw [← hP_len]; exact idxP.isLt
      have hEdgeS' : zhFlagHasUndirEdge (S_list[idxP.val]'hiS') w₀ w₁ := by
        dsimp only [P_list] at hIdxP
        rw [List.getElem_map] at hIdxP
        exact (hEdgeIff _ (List.getElem_mem _) hw₀R hw₁R).mp hIdxP
      have hEqFin := hUniqS ⟨idxP.val, hiS'⟩ hEdgeS'
      have hval : idxP.val = idxS.val := congrArg Fin.val hEqFin
      exact Fin.ext hval

  have hEdgeMult2 : ∀ idx : Fin P_list.length, ∀ x y : ℝ × ℝ,
      x ≠ y →
      zhFlagHasUndirEdge (P_list[idx.val]'idx.isLt) x y →
      (¬ ∃ i : Fin Q_hat.length,
        ({x, y} : Set (ℝ × ℝ)) =
          {Q_hat[i.val]'i.isLt,
           Q_hat[(i.val + 1) % Q_hat.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))}) →
      ∃! idx₂ : Fin P_list.length,
        idx₂ ≠ idx ∧ zhFlagHasUndirEdge (P_list[idx₂.val]'idx₂.isLt) x y := by
    intro idx x y hxy hEdgeP hNotQ
    have hIdxS_lt : idx.val < S_list.length := by rw [← hP_len]; exact idx.isLt
    let idxS : Fin S_list.length := ⟨idx.val, hIdxS_lt⟩
    set S := S_list[idx.val]'hIdxS_lt
    have hS : S ∈ S_list := List.getElem_mem _
    have hP_idx : P_list[idx.val]'idx.isLt = (Ψ_rad S.1, Ψ_rad S.2.1, Ψ_rad S.2.2) :=
      List.getElem_map _
    rw [hP_idx] at hEdgeP
    obtain ⟨hxV, hyV⟩ := hEdgeMemVerts hEdgeP
    have hImgV : ({Ψ_rad S.1, Ψ_rad S.2.1, Ψ_rad S.2.2} : Set (ℝ × ℝ)) =
        Ψ_rad '' zhFlagTriVerts S := by
      dsimp only [zhFlagTriVerts]; rw [Set.image_insert_eq, Set.image_pair]
    rw [hImgV] at hxV hyV
    rcases hxV with ⟨u, huV, rfl⟩
    rcases hyV with ⟨v, hvV, rfl⟩
    have huR : u ∈ R_car := hVertsSubR S hS huV
    have hvR : v ∈ R_car := hVertsSubR S hS hvV
    have huv : u ≠ v := fun h => hxy (congrArg Ψ_rad h)
    have hEdgeS : zhFlagHasUndirEdge S u v := (hEdgeIff S hS huR hvR).mp hEdgeP
    have hNotB : ¬ ∃ k : Fin B.length,
        ({u, v} : Set (Fin n → ℝ)) = {(B[k.val]'k.isLt).1, (B[k.val]'k.isLt).2} := by
      rintro ⟨⟨km, hkmB⟩, hkEq⟩
      apply hNotQ
      have hkV : km < V_sub.length := by rwa [← hB_len]
      have hkQ : km < Q_hat.length := by rwa [hQ_len]
      have hBk := hB_eq ⟨km, hkV⟩ hkmB
      dsimp only at hBk
      rw [hBk] at hkEq
      dsimp only at hkEq
      have hImgPair := congrArg (fun X : Set (Fin n → ℝ) => Ψ_rad '' X) hkEq
      simp only [Set.image_pair] at hImgPair
      refine ⟨⟨km, hkQ⟩, ?_⟩
      have hq₀ : Q_hat[km]'hkQ = Ψ_rad (V_sub[km]'hkV) := List.getElem_map _
      have hq₁ : Q_hat[(km + 1) % Q_hat.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hkQ)) =
          Ψ_rad (V_sub[(km + 1) % V_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hkV))) := by
        have hmod : (km + 1) % (List.map Ψ_rad V_sub).length =
            (km + 1) % V_sub.length := by rw [List.length_map]
        dsimp only [Q_hat]
        rw [List.getElem_map]
        simp only [hmod]
      rw [hq₀, hq₁]
      exact hImgPair
    obtain ⟨idx₂S, ⟨hne₂S, hEdge₂S⟩, hUniq₂S⟩ := hEdgeInt idxS u v huv hEdgeS hNotB
    refine ⟨⟨idx₂S.val, by rw [hP_len]; exact idx₂S.isLt⟩, ⟨?_, ?_⟩, ?_⟩
    · intro hEq
      have hval : idx₂S.val = idx.val := congrArg Fin.val hEq
      exact hne₂S (Fin.ext hval)
    · dsimp only [P_list]
      rw [List.getElem_map]
      exact (hEdgeIff _ (List.getElem_mem _) huR hvR).mpr hEdge₂S
    · rintro idx₃ ⟨hne₃, hEdge₃P⟩
      have hi₃S : idx₃.val < S_list.length := by rw [← hP_len]; exact idx₃.isLt
      have hne₃S : (⟨idx₃.val, hi₃S⟩ : Fin S_list.length) ≠ idxS := by
        intro hEq
        have hval := congrArg Fin.val hEq
        exact hne₃ (Fin.ext hval)
      have hEdge₃S : zhFlagHasUndirEdge (S_list[idx₃.val]'hi₃S) u v := by
        dsimp only [P_list] at hEdge₃P
        rw [List.getElem_map] at hEdge₃P
        exact (hEdgeIff _ (List.getElem_mem _) huR hvR).mp hEdge₃P
      have hEqFin := hUniq₂S ⟨idx₃.val, hi₃S⟩ ⟨hne₃S, hEdge₃S⟩
      have hval : idx₃.val = idx₂S.val := congrArg Fin.val hEqFin
      exact Fin.ext hval

  
  have hConv3_iff : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (u₀ u₁ u₂ z : E),
      z ∈ convexHull ℝ ({u₀, u₁, u₂} : Set E) ↔
        ∃ c₀ c₁ c₂ : ℝ, 0 ≤ c₀ ∧ 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ c₀ + c₁ + c₂ = 1 ∧
          z = c₀ • u₀ + c₁ • u₁ + c₂ • u₂ := by
    intro E _ _ u₀ u₁ u₂ z
    constructor
    · intro hz
      let C : Set E := {w | ∃ c₀ c₁ c₂ : ℝ, 0 ≤ c₀ ∧ 0 ≤ c₁ ∧ 0 ≤ c₂ ∧
        c₀ + c₁ + c₂ = 1 ∧ w = c₀ • u₀ + c₁ • u₁ + c₂ • u₂}
      have hSub : ({u₀, u₁, u₂} : Set E) ⊆ C := by
        intro w hw
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rcases hw with rfl | rfl | rfl
        · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by ring, by simp⟩
        · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by ring, by simp⟩
        · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by ring, by simp⟩
      have hConv : Convex ℝ C := by
        rintro w₁ ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsuma, rfl⟩
          w₂ ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hsumb, rfl⟩ s t hs ht hst
        refine ⟨s * a₀ + t * b₀, s * a₁ + t * b₁, s * a₂ + t * b₂,
          by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
        simp only [add_smul, mul_smul, smul_add]
        abel
      exact convexHull_min hSub hConv hz
    · rintro ⟨c₀, c₁, c₂, hc₀, hc₁, hc₂, hsum, rfl⟩
      have hu₀ : u₀ ∈ convexHull ℝ ({u₀, u₁, u₂} : Set E) := subset_convexHull ℝ _ (by simp)
      have hu₁ : u₁ ∈ convexHull ℝ ({u₀, u₁, u₂} : Set E) := subset_convexHull ℝ _ (by simp)
      have hu₂ : u₂ ∈ convexHull ℝ ({u₀, u₁, u₂} : Set E) := subset_convexHull ℝ _ (by simp)
      have hCH : Convex ℝ (convexHull ℝ ({u₀, u₁, u₂} : Set E)) := convex_convexHull ℝ _
      rcases eq_or_lt_of_le (add_nonneg hc₁ hc₂) with h12_0 | h12_pos
      · have hc₁0 : c₁ = 0 := by linarith
        have hc₂0 : c₂ = 0 := by linarith
        have hc₀1 : c₀ = 1 := by linarith
        rw [hc₀1, hc₁0, hc₂0]
        simpa using hu₀
      · have hne : c₁ + c₂ ≠ 0 := ne_of_gt h12_pos
        let q : E := (c₁ / (c₁ + c₂)) • u₁ + (c₂ / (c₁ + c₂)) • u₂
        have hq : q ∈ convexHull ℝ ({u₀, u₁, u₂} : Set E) :=
          hCH hu₁ hu₂ (div_nonneg hc₁ (le_of_lt h12_pos))
            (div_nonneg hc₂ (le_of_lt h12_pos)) (by field_simp [hne])
        have hcomb : c₀ • u₀ + (c₁ + c₂) • q ∈ convexHull ℝ ({u₀, u₁, u₂} : Set E) :=
          hCH hu₀ hq hc₀ (le_of_lt h12_pos) (by linarith)
        have hEq : c₀ • u₀ + (c₁ + c₂) • q = c₀ • u₀ + c₁ • u₁ + c₂ • u₂ := by
          dsimp only [q]
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hne,
            mul_div_cancel₀ _ hne, add_assoc]
        rwa [hEq] at hcomb

  let lam1 : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) → ℝ :=
    fun P x => det2D (x - P.1) (P.2.2 - P.1) / det2D (P.2.1 - P.1) (P.2.2 - P.1)
  let lam2 : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) → ℝ :=
    fun P x => det2D (P.2.1 - P.1) (x - P.1) / det2D (P.2.1 - P.1) (P.2.2 - P.1)
  let lam0 : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) → ℝ :=
    fun P x => 1 - lam1 P x - lam2 P x

  have hLamSum : ∀ P x, lam0 P x + lam1 P x + lam2 P x = 1 := fun P x => by
    dsimp only [lam0]; ring

  have hLamRec : ∀ P : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (P.2.1 - P.1) (P.2.2 - P.1) →
      ∀ x : ℝ × ℝ, lam0 P x • P.1 + lam1 P x • P.2.1 + lam2 P x • P.2.2 = x := by
    intro P hD x
    set D := det2D (P.2.1 - P.1) (P.2.2 - P.1)
    have hDne : D ≠ 0 := ne_of_gt hD
    ext
    · change (1 - det2D (x - P.1) (P.2.2 - P.1) / D - det2D (P.2.1 - P.1) (x - P.1) / D) * P.1.1 +
        (det2D (x - P.1) (P.2.2 - P.1) / D) * P.2.1.1 +
        (det2D (P.2.1 - P.1) (x - P.1) / D) * P.2.2.1 = x.1
      field_simp [hDne]
      dsimp only [D, det2D]
      simp only [Prod.fst_sub, Prod.snd_sub]
      ring
    · change (1 - det2D (x - P.1) (P.2.2 - P.1) / D - det2D (P.2.1 - P.1) (x - P.1) / D) * P.1.2 +
        (det2D (x - P.1) (P.2.2 - P.1) / D) * P.2.1.2 +
        (det2D (P.2.1 - P.1) (x - P.1) / D) * P.2.2.2 = x.2
      field_simp [hDne]
      dsimp only [D, det2D]
      simp only [Prod.fst_sub, Prod.snd_sub]
      ring

  have hLamUniq : ∀ P : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (P.2.1 - P.1) (P.2.2 - P.1) →
      ∀ c₀ c₁ c₂ : ℝ, c₀ + c₁ + c₂ = 1 →
        let x := c₀ • P.1 + c₁ • P.2.1 + c₂ • P.2.2
        lam0 P x = c₀ ∧ lam1 P x = c₁ ∧ lam2 P x = c₂ := by
    intro P hD c₀ c₁ c₂ hsum
    dsimp only
    set D := det2D (P.2.1 - P.1) (P.2.2 - P.1)
    have hDne : D ≠ 0 := ne_of_gt hD
    have hc₀_eq : c₀ = 1 - c₁ - c₂ := by linarith
    have hl1 : lam1 P (c₀ • P.1 + c₁ • P.2.1 + c₂ • P.2.2) = c₁ := by
      change det2D ((c₀ • P.1 + c₁ • P.2.1 + c₂ • P.2.2) - P.1) (P.2.2 - P.1) / D = c₁
      field_simp [hDne]
      rw [hc₀_eq]
      dsimp only [D, det2D]
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hl2 : lam2 P (c₀ • P.1 + c₁ • P.2.1 + c₂ • P.2.2) = c₂ := by
      change det2D (P.2.1 - P.1) ((c₀ • P.1 + c₁ • P.2.1 + c₂ • P.2.2) - P.1) / D = c₂
      field_simp [hDne]
      rw [hc₀_eq]
      dsimp only [D, det2D]
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    refine ⟨?_, hl1, hl2⟩
    dsimp only [lam0]
    rw [hl1, hl2]
    linarith

  have hHullIffLam : ∀ P : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (P.2.1 - P.1) (P.2.2 - P.1) →
      ∀ x : ℝ × ℝ, x ∈ triHull2D P ↔ 0 ≤ lam0 P x ∧ 0 ≤ lam1 P x ∧ 0 ≤ lam2 P x := by
    intro P hD x
    dsimp only [triHull2D]
    rw [hConv3_iff]
    constructor
    · rintro ⟨c₀, c₁, c₂, hc₀, hc₁, hc₂, hsum, rfl⟩
      obtain ⟨hl0, hl1, hl2⟩ := hLamUniq P hD c₀ c₁ c₂ hsum
      rw [hl0, hl1, hl2]
      exact ⟨hc₀, hc₁, hc₂⟩
    · rintro ⟨hl0, hl1, hl2⟩
      exact ⟨lam0 P x, lam1 P x, lam2 P x, hl0, hl1, hl2, hLamSum P x, (hLamRec P hD x).symm⟩

  have hClosedTri : ∀ P : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (P.2.1 - P.1) (P.2.2 - P.1) → IsClosed (triHull2D P) := by
    intro P hD
    have hEq : triHull2D P =
        {x | 0 ≤ lam0 P x} ∩ ({x | 0 ≤ lam1 P x} ∩ {x | 0 ≤ lam2 P x}) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
      exact hHullIffLam P hD x
    have hCont1 : Continuous (lam1 P) := by
      have hFun : lam1 P = fun x : ℝ × ℝ =>
          ((x.1 - P.1.1) * (P.2.2.2 - P.1.2) - (x.2 - P.1.2) * (P.2.2.1 - P.1.1)) *
            (det2D (P.2.1 - P.1) (P.2.2 - P.1))⁻¹ := by
        ext x; dsimp only [lam1, det2D]; rw [div_eq_mul_inv]; rfl
      rw [hFun]
      exact ((((continuous_fst.sub continuous_const).mul continuous_const).sub
        ((continuous_snd.sub continuous_const).mul continuous_const))).mul continuous_const
    have hCont2 : Continuous (lam2 P) := by
      have hFun : lam2 P = fun x : ℝ × ℝ =>
          ((P.2.1.1 - P.1.1) * (x.2 - P.1.2) - (P.2.1.2 - P.1.2) * (x.1 - P.1.1)) *
            (det2D (P.2.1 - P.1) (P.2.2 - P.1))⁻¹ := by
        ext x; dsimp only [lam2, det2D]; rw [div_eq_mul_inv]; rfl
      rw [hFun]
      exact (((continuous_const.mul (continuous_snd.sub continuous_const)).sub
        (continuous_const.mul (continuous_fst.sub continuous_const)))).mul continuous_const
    have hCont0 : Continuous (lam0 P) := (continuous_const.sub hCont1).sub hCont2
    rw [hEq]
    exact (isClosed_le continuous_const hCont0).inter
      ((isClosed_le continuous_const hCont1).inter (isClosed_le continuous_const hCont2))

  have hBaryAffEq : ∀ (P : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))
      (S : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) (x : ℝ × ℝ),
      zhcpsBaryAff2D P S x = lam0 P x • S.1 + lam1 P x • S.2.1 + lam2 P x • S.2.2 := by
    intro P S x
    ext coord
    change (zhcpsBaryLin2D P S x + (S.1 - zhcpsBaryLin2D P S P.1)) coord = _
    dsimp only [lam0, lam1, lam2, zhcpsBaryLin2D]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, det2D, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Prod.fst_sub, Prod.snd_sub]
    ring

  have hAffCombo : ∀ (P : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))
      (S : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ))
      (x y : ℝ × ℝ) (s t : ℝ), s + t = 1 →
      zhcpsBaryAff2D P S (s • x + t • y) =
        s • zhcpsBaryAff2D P S x + t • zhcpsBaryAff2D P S y := by
    intro P S x y s t hst
    have ht : t = 1 - s := by linarith
    subst ht
    ext coord
    simp only [hBaryAffEq, lam0, lam1, lam2, det2D, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd]
    ring

  have hBaryVertEval : ∀ S ∈ S_list,
      let P := (Ψ_rad S.1, Ψ_rad S.2.1, Ψ_rad S.2.2)
      (∀ w ∈ zhFlagTriVerts S, zhcpsBaryAff2D P S (Ψ_rad w) = w) ∧
      (zhcpsBaryAff2D P S) '' (triHull2D P) = zhFlagTriHull S := by
    intro S hS
    dsimp only
    set P := (Ψ_rad S.1, Ψ_rad S.2.1, Ψ_rad S.2.2)
    have hD : 0 < det2D (P.2.1 - P.1) (P.2.2 - P.1) := (hTriSpec S hS).2.2.1
    have hE1 : zhcpsBaryAff2D P S P.1 = S.1 := by
      have h := hLamUniq P hD 1 0 0 (by ring)
      dsimp only at h
      simp only [one_smul, zero_smul, add_zero] at h
      simp [hBaryAffEq, h.1, h.2.1, h.2.2]
    have hE2 : zhcpsBaryAff2D P S P.2.1 = S.2.1 := by
      have h := hLamUniq P hD 0 1 0 (by ring)
      dsimp only at h
      simp only [one_smul, zero_smul, zero_add, add_zero] at h
      simp [hBaryAffEq, h.1, h.2.1, h.2.2]
    have hE3 : zhcpsBaryAff2D P S P.2.2 = S.2.2 := by
      have h := hLamUniq P hD 0 0 1 (by ring)
      dsimp only at h
      simp only [one_smul, zero_smul, zero_add] at h
      simp [hBaryAffEq, h.1, h.2.1, h.2.2]
    refine ⟨?_, ?_⟩
    · intro w hw
      simp only [zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl
      · exact hE1
      · exact hE2
      · exact hE3
    · dsimp only [triHull2D, zhFlagTriHull, zhFlagTriVerts]
      rw [AffineMap.image_convexHull, Set.image_insert_eq, Set.image_pair, hE1, hE2, hE3]

  
  have hNotInSeg2D : ∀ {u v w : ℝ × ℝ}, 0 < det2D (v - u) (w - u) → u ∉ segment ℝ v w := by
    intro u v w hDet hu
    rw [← convexHull_pair] at hu
    have hSet : ({v, w} : Set (ℝ × ℝ)) = {v, w, w} := by ext; simp
    rw [hSet, hConv3_iff] at hu
    rcases hu with ⟨c₀, c₁, c₂, _, _, _, hsum, rfl⟩
    have hc₀ : c₀ = 1 - c₁ - c₂ := by linarith
    rw [hc₀] at hDet
    unfold det2D at hDet
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hDet
    linarith [show ((v.1 - ((1 - c₁ - c₂) * v.1 + c₁ * w.1 + c₂ * w.1)) *
        (w.2 - ((1 - c₁ - c₂) * v.2 + c₁ * w.2 + c₂ * w.2)) -
      (v.2 - ((1 - c₁ - c₂) * v.2 + c₁ * w.2 + c₂ * w.2)) *
        (w.1 - ((1 - c₁ - c₂) * v.1 + c₁ * w.1 + c₂ * w.1))) = 0 by ring]

  have hOnePosSeg : ∀ {u v w : Fin n → ℝ} {a b c : ℝ},
      0 < a → b ≤ 0 → c ≤ 0 → a + b + c = 0 →
      a • u + b • v + c • w = 0 → u ∈ segment ℝ v w := by
    intro u v w a b c ha hb hc hsum hvec
    have ha_ne : a ≠ 0 := ne_of_gt ha
    let s : ℝ := (-b) / a
    let t : ℝ := (-c) / a
    have hs : 0 ≤ s := div_nonneg (by linarith) (le_of_lt ha)
    have ht : 0 ≤ t := div_nonneg (by linarith) (le_of_lt ha)
    have hst : s + t = 1 := by dsimp only [s, t]; field_simp [ha_ne]; linarith
    have hu_eq : s • v + t • w = u := by
      ext k
      have hk := congrFun hvec k
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hk ⊢
      dsimp only [s, t]
      field_simp [ha_ne]
      linarith
    rw [← convexHull_pair, ← hu_eq]
    exact (convex_convexHull ℝ _)
      (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hs ht hst

  have hAffIndS : ∀ S ∈ S_list, ∀ δ₀ δ₁ δ₂ : ℝ,
      δ₀ + δ₁ + δ₂ = 0 → δ₀ • S.1 + δ₁ • S.2.1 + δ₂ • S.2.2 = 0 →
      δ₀ = 0 ∧ δ₁ = 0 ∧ δ₂ = 0 := by
    intro S hS δ₀ δ₁ δ₂ hsum hvec
    have hv1 : S.1 ∈ zhFlagTriHull S :=
      subset_convexHull ℝ (zhFlagTriVerts S) (by simp [zhFlagTriVerts])
    have hv2 : S.2.1 ∈ zhFlagTriHull S :=
      subset_convexHull ℝ (zhFlagTriVerts S) (by simp [zhFlagTriVerts])
    have hv3 : S.2.2 ∈ zhFlagTriHull S :=
      subset_convexHull ℝ (zhFlagTriVerts S) (by simp [zhFlagTriVerts])
    have hD0 : 0 < det2D (Ψ_rad S.2.1 - Ψ_rad S.1) (Ψ_rad S.2.2 - Ψ_rad S.1) :=
      (hTriSpec S hS).2.2.1
    have hD1 : 0 < det2D (Ψ_rad S.2.2 - Ψ_rad S.2.1) (Ψ_rad S.1 - Ψ_rad S.2.1) := by
      have hEq : det2D (Ψ_rad S.2.2 - Ψ_rad S.2.1) (Ψ_rad S.1 - Ψ_rad S.2.1) =
          det2D (Ψ_rad S.2.1 - Ψ_rad S.1) (Ψ_rad S.2.2 - Ψ_rad S.1) := by
        unfold det2D; simp only [Prod.fst_sub, Prod.snd_sub]; ring
      rwa [hEq]
    have hD2 : 0 < det2D (Ψ_rad S.1 - Ψ_rad S.2.2) (Ψ_rad S.2.1 - Ψ_rad S.2.2) := by
      have hEq : det2D (Ψ_rad S.1 - Ψ_rad S.2.2) (Ψ_rad S.2.1 - Ψ_rad S.2.2) =
          det2D (Ψ_rad S.2.1 - Ψ_rad S.1) (Ψ_rad S.2.2 - Ψ_rad S.1) := by
        unfold det2D; simp only [Prod.fst_sub, Prod.snd_sub]; ring
      rwa [hEq]
    have hn0 : S.1 ∉ segment ℝ S.2.1 S.2.2 := fun hm =>
      hNotInSeg2D hD0 (by rw [← (hTriSpec S hS).2.2.2 S.2.1 hv2 S.2.2 hv3]; exact Set.mem_image_of_mem _ hm)
    have hn1 : S.2.1 ∉ segment ℝ S.2.2 S.1 := fun hm =>
      hNotInSeg2D hD1 (by rw [← (hTriSpec S hS).2.2.2 S.2.2 hv3 S.1 hv1]; exact Set.mem_image_of_mem _ hm)
    have hn2 : S.2.2 ∉ segment ℝ S.1 S.2.1 := fun hm =>
      hNotInSeg2D hD2 (by rw [← (hTriSpec S hS).2.2.2 S.1 hv1 S.2.1 hv2]; exact Set.mem_image_of_mem _ hm)
    have hvec1 : δ₁ • S.2.1 + δ₂ • S.2.2 + δ₀ • S.1 = 0 := by rw [← hvec]; abel
    have hvec2 : δ₂ • S.2.2 + δ₀ • S.1 + δ₁ • S.2.1 = 0 := by rw [← hvec]; abel
    have hvec0n : (-δ₀) • S.1 + (-δ₁) • S.2.1 + (-δ₂) • S.2.2 = 0 := by
      ext k; have hk := congrFun hvec k
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hk ⊢; linarith
    have hvec1n : (-δ₁) • S.2.1 + (-δ₂) • S.2.2 + (-δ₀) • S.1 = 0 := by
      ext k; have hk := congrFun hvec k
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hk ⊢; linarith
    have hvec2n : (-δ₂) • S.2.2 + (-δ₀) • S.1 + (-δ₁) • S.2.1 = 0 := by
      ext k; have hk := congrFun hvec k
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hk ⊢; linarith
    by_cases h0 : δ₀ ≤ 0 <;> by_cases h1 : δ₁ ≤ 0 <;> by_cases h2 : δ₂ ≤ 0
    · exact ⟨by linarith, by linarith, by linarith⟩
    · exact False.elim (hn2 (hOnePosSeg (not_le.mp h2) h0 h1 (by linarith) hvec2))
    · exact False.elim (hn1 (hOnePosSeg (not_le.mp h1) h2 h0 (by linarith) hvec1))
    · exact False.elim (hn0 (hOnePosSeg (by linarith) (by linarith) (by linarith) (by linarith) hvec0n))
    · exact False.elim (hn0 (hOnePosSeg (not_le.mp h0) h1 h2 hsum hvec))
    · exact False.elim (hn1 (hOnePosSeg (by linarith) (by linarith) (by linarith) (by linarith) hvec1n))
    · exact False.elim (hn2 (hOnePosSeg (by linarith) (by linarith) (by linarith) (by linarith) hvec2n))
    · linarith

  have hBaryUniqS : ∀ S ∈ S_list, ∀ a₀ a₁ a₂ b₀ b₁ b₂ : ℝ,
      a₀ + a₁ + a₂ = 1 → b₀ + b₁ + b₂ = 1 →
      a₀ • S.1 + a₁ • S.2.1 + a₂ • S.2.2 = b₀ • S.1 + b₁ • S.2.1 + b₂ • S.2.2 →
      a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ := by
    intro S hS a₀ a₁ a₂ b₀ b₁ b₂ ha hb hEq
    have hDiff : (a₀ - b₀) • S.1 + (a₁ - b₁) • S.2.1 + (a₂ - b₂) • S.2.2 = 0 := by
      ext k
      have hk := congrFun hEq k
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hk ⊢
      linarith
    obtain ⟨h0, h1, h2⟩ := hAffIndS S hS (a₀ - b₀) (a₁ - b₁) (a₂ - b₂) (by linarith) hDiff
    exact ⟨by linarith, by linarith, by linarith⟩

  
  have hSeamAgree : ∀ i j : Fin S_list.length,
      let S₁ := S_list[i.val]'i.isLt
      let S₂ := S_list[j.val]'j.isLt
      let P₁ := (Ψ_rad S₁.1, Ψ_rad S₁.2.1, Ψ_rad S₁.2.2)
      let P₂ := (Ψ_rad S₂.1, Ψ_rad S₂.2.1, Ψ_rad S₂.2.2)
      ∀ x ∈ triHull2D P₁ ∩ triHull2D P₂,
        zhcpsBaryAff2D P₁ S₁ x = zhcpsBaryAff2D P₂ S₂ x := by
    intro i j
    dsimp only
    set S₁ := S_list[i.val]'i.isLt
    set S₂ := S_list[j.val]'j.isLt
    set P₁ := (Ψ_rad S₁.1, Ψ_rad S₁.2.1, Ψ_rad S₁.2.2)
    set P₂ := (Ψ_rad S₂.1, Ψ_rad S₂.2.1, Ψ_rad S₂.2.2)
    have hS₁ : S₁ ∈ S_list := List.getElem_mem _
    have hS₂ : S₂ ∈ S_list := List.getElem_mem _
    let E : Set (ℝ × ℝ) := {y | zhcpsBaryAff2D P₁ S₁ y = zhcpsBaryAff2D P₂ S₂ y}
    have hSubE : Ψ_rad '' (zhFlagTriVerts S₁ ∩ zhFlagTriVerts S₂) ⊆ E := by
      rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩
      change zhcpsBaryAff2D P₁ S₁ (Ψ_rad w) = zhcpsBaryAff2D P₂ S₂ (Ψ_rad w)
      rw [(hBaryVertEval S₁ hS₁).1 w hw1, (hBaryVertEval S₂ hS₂).1 w hw2]
    have hConvE : Convex ℝ E := by
      intro y₁ hy₁ y₂ hy₂ s t _ _ hst
      change zhcpsBaryAff2D P₁ S₁ (s • y₁ + t • y₂) = zhcpsBaryAff2D P₂ S₂ (s • y₁ + t • y₂)
      rw [hAffCombo P₁ S₁ y₁ y₂ s t hst, hAffCombo P₂ S₂ y₁ y₂ s t hst, hy₁, hy₂]
    intro x hx
    rw [(hConf2D i j).1] at hx
    exact convexHull_min hSubE hConvE hx

  have hEvalPairs : ∀ (pairs : List (((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) ×
        ((Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)))),
      (∀ ps₁ ∈ pairs, ∀ ps₂ ∈ pairs, ∀ x ∈ triHull2D ps₁.1 ∩ triHull2D ps₂.1,
        zhcpsBaryAff2D ps₁.1 ps₁.2 x = zhcpsBaryAff2D ps₂.1 ps₂.2 x) →
      ∀ ps ∈ pairs, ∀ x ∈ triHull2D ps.1,
        zhcpsEvalChartInv pairs x = zhcpsBaryAff2D ps.1 ps.2 x := by
    intro pairs
    induction pairs with
    | nil => intro _ _ hps; exact False.elim (List.not_mem_nil hps)
    | cons hd tl ih =>
        intro hAgree ps hps x hx
        rcases hd with ⟨P₀, S₀⟩
        dsimp only [zhcpsEvalChartInv]
        by_cases hx₀ : x ∈ triHull2D P₀
        · rw [if_pos hx₀]
          exact hAgree (P₀, S₀) List.mem_cons_self ps hps x ⟨hx₀, hx⟩
        · rw [if_neg hx₀]
          rcases List.mem_cons.mp hps with rfl | hps_tl
          · exact False.elim (hx₀ hx)
          · exact ih (fun a ha b hb => hAgree a (List.mem_cons_of_mem _ ha)
              b (List.mem_cons_of_mem _ hb)) ps hps_tl x hx

  have hZipLen : (P_list.zip S_list).length = S_list.length := by
    rw [List.length_zip, hP_len, min_self]

  have hEvalIdx : ∀ idx : Fin S_list.length,
      let S := S_list[idx.val]'idx.isLt
      let P := (Ψ_rad S.1, Ψ_rad S.2.1, Ψ_rad S.2.2)
      Set.EqOn Θ_inv (zhcpsBaryAff2D P S) (triHull2D P) ∧
      Θ_inv '' (triHull2D P) = zhFlagTriHull S := by
    have hMemZip : ∀ ps ∈ P_list.zip S_list,
        ∃ i : Fin S_list.length,
          let S := S_list[i.val]'i.isLt
          ps = ((Ψ_rad S.1, Ψ_rad S.2.1, Ψ_rad S.2.2), S) := by
      intro ps hps
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hps
      have hkS : k < S_list.length := by rwa [← hZipLen]
      have hkP : k < P_list.length := by rwa [hP_len]
      refine ⟨⟨k, hkS⟩, ?_⟩
      dsimp only
      rw [List.getElem_zip]
      exact Prod.ext (List.getElem_map _) rfl
    have hZipAgree : ∀ ps₁ ∈ P_list.zip S_list, ∀ ps₂ ∈ P_list.zip S_list,
        ∀ x ∈ triHull2D ps₁.1 ∩ triHull2D ps₂.1,
          zhcpsBaryAff2D ps₁.1 ps₁.2 x = zhcpsBaryAff2D ps₂.1 ps₂.2 x := by
      intro ps₁ hps₁ ps₂ hps₂ x hx
      obtain ⟨i₁, rfl⟩ := hMemZip ps₁ hps₁
      obtain ⟨i₂, rfl⟩ := hMemZip ps₂ hps₂
      exact hSeamAgree i₁ i₂ x hx
    intro idx
    dsimp only
    set S := S_list[idx.val]'idx.isLt
    set P := (Ψ_rad S.1, Ψ_rad S.2.1, Ψ_rad S.2.2)
    have hIdxZ : idx.val < (P_list.zip S_list).length := by rw [hZipLen]; exact idx.isLt
    have hIdxP : idx.val < P_list.length := by rw [hP_len]; exact idx.isLt
    have hElemZ : (P_list.zip S_list)[idx.val]'hIdxZ = (P, S) := by
      rw [List.getElem_zip]
      exact Prod.ext (List.getElem_map _) rfl
    have hInZip : (P, S) ∈ P_list.zip S_list := by
      rw [← hElemZ]; exact List.getElem_mem _
    have hEqOn : Set.EqOn Θ_inv (zhcpsBaryAff2D P S) (triHull2D P) :=
      fun x hx => hEvalPairs (P_list.zip S_list) hZipAgree (P, S) hInZip x hx
    refine ⟨hEqOn, ?_⟩
    rw [hEqOn.image_eq]
    exact (hBaryVertEval S (List.getElem_mem _)).2

  
  have hConj2 : ∀ i : Fin V_sub.length,
      let w₀ := V_sub[i.val]'i.isLt
      let w₁ := V_sub[(i.val + 1) % V_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      segment ℝ w₀ w₁ ⊆ R_car ∧
      Ψ_rad '' (segment ℝ w₀ w₁) = segment ℝ (Ψ_rad w₀) (Ψ_rad w₁) ∧
      ∀ β ∈ Set.Icc (0 : ℝ) 1,
        Θ_inv ((1 - β) • Ψ_rad w₀ + β • Ψ_rad w₁) = (1 - β) • w₀ + β • w₁ := by
    intro i
    dsimp only
    obtain ⟨⟨idxS, hw₀V, hw₁V⟩, hSegR, hSegImg⟩ := hBdryVertsAndSeg i
    refine ⟨hSegR, hSegImg, ?_⟩
    intro β hβ
    set w₀ := V_sub[i.val]'i.isLt
    set w₁ := V_sub[(i.val + 1) % V_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    set S := S_list[idxS.val]'idxS.isLt
    set P := (Ψ_rad S.1, Ψ_rad S.2.1, Ψ_rad S.2.2)
    have hS : S ∈ S_list := List.getElem_mem _
    have hp₀ : Ψ_rad w₀ ∈ triHull2D P := by
      refine subset_convexHull ℝ _ ?_
      simp only [zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hw₀V
      rcases hw₀V with hEq | hEq | hEq <;> simp [P, hEq]
    have hp₁ : Ψ_rad w₁ ∈ triHull2D P := by
      refine subset_convexHull ℝ _ ?_
      simp only [zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hw₁V
      rcases hw₁V with hEq | hEq | hEq <;> simp [P, hEq]
    have hxP : (1 - β) • Ψ_rad w₀ + β • Ψ_rad w₁ ∈ triHull2D P :=
      (convex_convexHull ℝ _) hp₀ hp₁ (by linarith [hβ.2]) hβ.1 (by ring)
    rw [(hEvalIdx idxS).1 hxP,
      hAffCombo P S (Ψ_rad w₀) (Ψ_rad w₁) (1 - β) β (by ring),
      (hBaryVertEval S hS).1 w₀ hw₀V, (hBaryVertEval S hS).1 w₁ hw₁V]

  
  have hConj10 : ∀ P ∈ P_list,
      (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin n → ℝ), Set.EqOn Θ_inv A (triHull2D P)) ∧
      (∃ T₀ ∈ T_orig, Θ_inv '' (triHull2D P) ⊆ zhFlagTriHull T₀) := by
    intro P hP
    obtain ⟨k, hkP, rfl⟩ := List.mem_iff_getElem.mp hP
    have hkS : k < S_list.length := by rwa [← hP_len]
    let idxS : Fin S_list.length := ⟨k, hkS⟩
    set S := S_list[k]'hkS
    have hP_eq : P_list[k]'hkP = (Ψ_rad S.1, Ψ_rad S.2.1, Ψ_rad S.2.2) := List.getElem_map _
    rw [hP_eq]
    obtain ⟨T₀, hT₀, hSubT₀⟩ := (hPropsS S (List.getElem_mem _)).1
    refine ⟨⟨zhcpsBaryAff2D (Ψ_rad S.1, Ψ_rad S.2.1, Ψ_rad S.2.2) S, (hEvalIdx idxS).1⟩,
      ⟨T₀, hT₀, ?_⟩⟩
    rw [(hEvalIdx idxS).2]
    exact hSubT₀

  
  have hContUnion : ∀ L : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      (∀ P ∈ L, IsClosed (triHull2D P) ∧ ContinuousOn Θ_inv (triHull2D P)) →
      IsClosed (⋃ P ∈ L, triHull2D P) ∧ ContinuousOn Θ_inv (⋃ P ∈ L, triHull2D P) := by
    intro L
    induction L with
    | nil =>
        intro _
        have hEmpty : (⋃ P ∈ ([] : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))), triHull2D P) = ∅ := by simp
        rw [hEmpty]
        exact ⟨isClosed_empty, continuousOn_empty Θ_inv⟩
    | cons P₀ Ls ih =>
        intro hL
        have hEqU : (⋃ P ∈ P₀ :: Ls, triHull2D P) = triHull2D P₀ ∪ (⋃ P ∈ Ls, triHull2D P) := by
          ext x; simp
        obtain ⟨hCl₀, hCt₀⟩ := hL P₀ List.mem_cons_self
        obtain ⟨hClLs, hCtLs⟩ := ih (fun P hP => hL P (List.mem_cons_of_mem _ hP))
        rw [hEqU]
        exact ⟨hCl₀.union hClLs, hCt₀.union_of_isClosed hCtLs hCl₀ hClLs⟩

  have hContTheta : ContinuousOn Θ_inv P_car := by
    refine (hContUnion P_list ?_).2
    intro P hP
    obtain ⟨⟨A, hEqA⟩, _⟩ := hConj10 P hP
    exact ⟨hClosedTri P (hPlist_det P hP), A.continuous_of_finiteDimensional.continuousOn.congr hEqA⟩

  
  have hBijTheta : Set.BijOn Θ_inv P_car R_car := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨P, hP, hxP⟩ := Set.mem_iUnion₂.mp hx
      obtain ⟨_, ⟨T₀, hT₀, hSubT₀⟩⟩ := hConj10 P hP
      exact Set.mem_iUnion₂.mpr ⟨T₀, hT₀, hSubT₀ (Set.mem_image_of_mem _ hxP)⟩
    · intro x₁ hx₁ x₂ hx₂ hEqTheta
      obtain ⟨P₁_raw, hP₁_mem, hx₁P⟩ := Set.mem_iUnion₂.mp hx₁
      obtain ⟨P₂_raw, hP₂_mem, hx₂P⟩ := Set.mem_iUnion₂.mp hx₂
      obtain ⟨k₁, hk₁P, rfl⟩ := List.mem_iff_getElem.mp hP₁_mem
      obtain ⟨k₂, hk₂P, rfl⟩ := List.mem_iff_getElem.mp hP₂_mem
      have hk₁S : k₁ < S_list.length := by rwa [← hP_len]
      have hk₂S : k₂ < S_list.length := by rwa [← hP_len]
      let m₁ : Fin S_list.length := ⟨k₁, hk₁S⟩
      let m₂ : Fin S_list.length := ⟨k₂, hk₂S⟩
      set S₁ := S_list[k₁]'hk₁S
      set S₂ := S_list[k₂]'hk₂S
      have hS₁ : S₁ ∈ S_list := List.getElem_mem _
      have hS₂ : S₂ ∈ S_list := List.getElem_mem _
      have hP₁_eq : P_list[k₁]'hk₁P = (Ψ_rad S₁.1, Ψ_rad S₁.2.1, Ψ_rad S₁.2.2) := List.getElem_map _
      have hP₂_eq : P_list[k₂]'hk₂P = (Ψ_rad S₂.1, Ψ_rad S₂.2.1, Ψ_rad S₂.2.2) := List.getElem_map _
      rw [hP₁_eq] at hx₁P
      rw [hP₂_eq] at hx₂P
      set P₁ := (Ψ_rad S₁.1, Ψ_rad S₁.2.1, Ψ_rad S₁.2.2)
      set P₂ := (Ψ_rad S₂.1, Ψ_rad S₂.2.1, Ψ_rad S₂.2.2)
      have hD₁ : 0 < det2D (P₁.2.1 - P₁.1) (P₁.2.2 - P₁.1) := (hTriSpec S₁ hS₁).2.2.1
      have hD₂ : 0 < det2D (P₂.2.1 - P₂.1) (P₂.2.2 - P₂.1) := (hTriSpec S₂ hS₂).2.2.1
      let α₀ := lam0 P₁ x₁
      let α₁ := lam1 P₁ x₁
      let α₂ := lam2 P₁ x₁
      obtain ⟨hα₀, hα₁, hα₂⟩ := (hHullIffLam P₁ hD₁ x₁).mp hx₁P
      have hα_sum : α₀ + α₁ + α₂ = 1 := hLamSum P₁ x₁
      have hx₁_rec : α₀ • P₁.1 + α₁ • P₁.2.1 + α₂ • P₁.2.2 = x₁ := hLamRec P₁ hD₁ x₁
      let z := Θ_inv x₁
      have hz_bary : z = α₀ • S₁.1 + α₁ • S₁.2.1 + α₂ • S₁.2.2 := by
        change Θ_inv x₁ = _
        rw [(hEvalIdx m₁).1 hx₁P, hBaryAffEq]
      have hz_S₁ : z ∈ zhFlagTriHull S₁ := by
        rw [← (hEvalIdx m₁).2]; exact Set.mem_image_of_mem _ hx₁P
      have hz_S₂ : z ∈ zhFlagTriHull S₂ := by
        change Θ_inv x₁ ∈ _
        rw [hEqTheta, ← (hEvalIdx m₂).2]
        exact Set.mem_image_of_mem _ hx₂P
      have hz_inter : z ∈ convexHull ℝ (zhFlagTriVerts S₁ ∩ zhFlagTriVerts S₂) := by
        rw [← (hConfS m₁ m₂).1]; exact ⟨hz_S₁, hz_S₂⟩
      have hMemP₂_of_memS₂ : ∀ {w : Fin n → ℝ}, w ∈ zhFlagTriVerts S₂ → Ψ_rad w ∈ triHull2D P₂ := by
        intro w hw
        refine subset_convexHull ℝ _ ?_
        simp only [zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rcases hw with rfl | rfl | rfl <;> simp [P₂]
      have hv0_in : α₀ ≠ 0 → P₁.1 ∈ triHull2D P₂ := by
        intro hne0
        by_contra hni
        have hnotS₂ : S₁.1 ∉ zhFlagTriVerts S₂ := fun hs => hni (hMemP₂_of_memS₂ hs)
        have hSubPair : zhFlagTriVerts S₁ ∩ zhFlagTriVerts S₂ ⊆ ({S₁.2.1, S₁.2.2, S₁.2.2} : Set (Fin n → ℝ)) := by
          rintro w ⟨hw1, hw2⟩
          simp only [zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hw1 ⊢
          rcases hw1 with rfl | rfl | rfl
          · exact False.elim (hnotS₂ hw2)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        have hz_pair := (hConv3_iff S₁.2.1 S₁.2.2 S₁.2.2 z).mp (convexHull_mono hSubPair hz_inter)
        rcases hz_pair with ⟨c₀, c₁, c₂, _, _, _, hcsum, hz_c⟩
        have hz_c' : (0 : ℝ) • S₁.1 + c₀ • S₁.2.1 + (c₁ + c₂) • S₁.2.2 = z := by
          rw [hz_c, zero_smul, zero_add, add_smul, add_assoc]
        have hUniq := hBaryUniqS S₁ hS₁ α₀ α₁ α₂ 0 c₀ (c₁ + c₂) hα_sum (by linarith)
          (hz_bary.symm.trans hz_c'.symm)
        exact hne0 hUniq.1
      have hv1_in : α₁ ≠ 0 → P₁.2.1 ∈ triHull2D P₂ := by
        intro hne1
        by_contra hni
        have hnotS₂ : S₁.2.1 ∉ zhFlagTriVerts S₂ := fun hs => hni (hMemP₂_of_memS₂ hs)
        have hSubPair : zhFlagTriVerts S₁ ∩ zhFlagTriVerts S₂ ⊆ ({S₁.1, S₁.2.2, S₁.2.2} : Set (Fin n → ℝ)) := by
          rintro w ⟨hw1, hw2⟩
          simp only [zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hw1 ⊢
          rcases hw1 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact False.elim (hnotS₂ hw2)
          · exact Or.inr (Or.inl rfl)
        have hz_pair := (hConv3_iff S₁.1 S₁.2.2 S₁.2.2 z).mp (convexHull_mono hSubPair hz_inter)
        rcases hz_pair with ⟨c₀, c₁, c₂, _, _, _, hcsum, hz_c⟩
        have hz_c' : c₀ • S₁.1 + (0 : ℝ) • S₁.2.1 + (c₁ + c₂) • S₁.2.2 = z := by
          rw [hz_c, zero_smul, add_zero, add_smul, add_assoc]
        have hUniq := hBaryUniqS S₁ hS₁ α₀ α₁ α₂ c₀ 0 (c₁ + c₂) hα_sum (by linarith)
          (hz_bary.symm.trans hz_c'.symm)
        exact hne1 hUniq.2.1
      have hv2_in : α₂ ≠ 0 → P₁.2.2 ∈ triHull2D P₂ := by
        intro hne2
        by_contra hni
        have hnotS₂ : S₁.2.2 ∉ zhFlagTriVerts S₂ := fun hs => hni (hMemP₂_of_memS₂ hs)
        have hSubPair : zhFlagTriVerts S₁ ∩ zhFlagTriVerts S₂ ⊆ ({S₁.1, S₁.2.1, S₁.2.1} : Set (Fin n → ℝ)) := by
          rintro w ⟨hw1, hw2⟩
          simp only [zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hw1 ⊢
          rcases hw1 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact False.elim (hnotS₂ hw2)
        have hz_pair := (hConv3_iff S₁.1 S₁.2.1 S₁.2.1 z).mp (convexHull_mono hSubPair hz_inter)
        rcases hz_pair with ⟨c₀, c₁, c₂, _, _, _, hcsum, hz_c⟩
        have hz_c' : c₀ • S₁.1 + (c₁ + c₂) • S₁.2.1 + (0 : ℝ) • S₁.2.2 = z := by
          rw [hz_c, zero_smul, add_zero, add_smul, add_assoc]
        have hUniq := hBaryUniqS S₁ hS₁ α₀ α₁ α₂ c₀ (c₁ + c₂) 0 hα_sum (by linarith)
          (hz_bary.symm.trans hz_c'.symm)
        exact hne2 hUniq.2.2
      let q₀ : ℝ × ℝ := if α₀ = 0 then P₂.1 else P₁.1
      let q₁ : ℝ × ℝ := if α₁ = 0 then P₂.1 else P₁.2.1
      let q₂ : ℝ × ℝ := if α₂ = 0 then P₂.1 else P₁.2.2
      have hP₂_v0 : P₂.1 ∈ triHull2D P₂ := subset_convexHull ℝ _ (by simp)
      have hq₀ : q₀ ∈ triHull2D P₂ := by
        dsimp only [q₀]
        split_ifs with h0
        · exact hP₂_v0
        · exact hv0_in h0
      have hq₁ : q₁ ∈ triHull2D P₂ := by
        dsimp only [q₁]
        split_ifs with h1
        · exact hP₂_v0
        · exact hv1_in h1
      have hq₂ : q₂ ∈ triHull2D P₂ := by
        dsimp only [q₂]
        split_ifs with h2
        · exact hP₂_v0
        · exact hv2_in h2
      have hq_sum : α₀ • q₀ + α₁ • q₁ + α₂ • q₂ = x₁ := by
        have h0 : α₀ • q₀ = α₀ • P₁.1 := by
          dsimp only [q₀]
          split_ifs with h
          · simp [h]
          · rfl
        have h1 : α₁ • q₁ = α₁ • P₁.2.1 := by
          dsimp only [q₁]
          split_ifs with h
          · simp [h]
          · rfl
        have h2 : α₂ • q₂ = α₂ • P₁.2.2 := by
          dsimp only [q₂]
          split_ifs with h
          · simp [h]
          · rfl
        rw [h0, h1, h2, hx₁_rec]
      have hx₁_in_P₂ : x₁ ∈ triHull2D P₂ := by
        have hx₁_q : x₁ ∈ convexHull ℝ ({q₀, q₁, q₂} : Set (ℝ × ℝ)) :=
          (hConv3_iff q₀ q₁ q₂ x₁).mpr ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hα_sum, hq_sum.symm⟩
        refine convexHull_min ?_ (convex_convexHull ℝ _) hx₁_q
        intro y hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl | rfl <;> assumption
      have hEqBary₂ :
          lam0 P₂ x₁ • S₂.1 + lam1 P₂ x₁ • S₂.2.1 + lam2 P₂ x₁ • S₂.2.2 =
          lam0 P₂ x₂ • S₂.1 + lam1 P₂ x₂ • S₂.2.1 + lam2 P₂ x₂ • S₂.2.2 := by
        rw [← hBaryAffEq P₂ S₂ x₁, ← hBaryAffEq P₂ S₂ x₂,
          ← (hEvalIdx m₂).1 hx₁_in_P₂, ← (hEvalIdx m₂).1 hx₂P, hEqTheta]
      obtain ⟨hl0, hl1, hl2⟩ := hBaryUniqS S₂ hS₂
        (lam0 P₂ x₁) (lam1 P₂ x₁) (lam2 P₂ x₁)
        (lam0 P₂ x₂) (lam1 P₂ x₂) (lam2 P₂ x₂)
        (hLamSum P₂ x₁) (hLamSum P₂ x₂) hEqBary₂
      calc x₁ = lam0 P₂ x₁ • P₂.1 + lam1 P₂ x₁ • P₂.2.1 + lam2 P₂ x₁ • P₂.2.2 := (hLamRec P₂ hD₂ x₁).symm
        _ = lam0 P₂ x₂ • P₂.1 + lam1 P₂ x₂ • P₂.2.1 + lam2 P₂ x₂ • P₂.2.2 := by rw [hl0, hl1, hl2]
        _ = x₂ := hLamRec P₂ hD₂ x₂
    · intro z hz
      dsimp only [R_car] at hz
      rw [← hUnionS] at hz
      obtain ⟨S, hS, hzS⟩ := Set.mem_iUnion₂.mp hz
      obtain ⟨k, hkS, rfl⟩ := List.mem_iff_getElem.mp hS
      let idxS : Fin S_list.length := ⟨k, hkS⟩
      rw [← (hEvalIdx idxS).2] at hzS
      rcases hzS with ⟨x, hxP, rfl⟩
      have hkP : k < P_list.length := by rwa [hP_len]
      have hP_eq : P_list[k]'hkP =
          (Ψ_rad (S_list[k]'hkS).1, Ψ_rad (S_list[k]'hkS).2.1, Ψ_rad (S_list[k]'hkS).2.2) :=
        List.getElem_map _
      exact ⟨x, Set.mem_iUnion₂.mpr ⟨P_list[k]'hkP, List.getElem_mem _, by rwa [hP_eq]⟩, rfl⟩

  exact ⟨hInjPsi, hConj2, hPlist_ne, hPlist_det, hPlist_disj,
    hEdgeMult1, hEdgeMult2, hContTheta, hBijTheta, hConj10⟩


theorem zhpew_collinear_subdiv_and_rot_pos_simple_poly2d : WindingEngineSpec →
    (∀ (Q_base : List (ℝ × ℝ)) (alphas : List (List ℝ)),
      IsPosOrientedSimplePoly2D Q_base →
      alphas.length = Q_base.length →
      (∀ ts ∈ alphas,
        ts ≠ [] ∧
        (∀ h0 : 0 < ts.length, ts[0]'h0 = 0) ∧
        (∀ m : ℕ, ∀ hm : m + 1 < ts.length, ts[m]'(Nat.lt_of_succ_lt hm) < ts[m + 1]'hm) ∧
        (∀ t ∈ ts, 0 ≤ t ∧ t < 1)) →
      let Q_sub := (List.finRange Q_base.length).flatMap (fun j =>
        let a := Q_base[j.val]'j.isLt
        let b := Q_base[(j.val + 1) % Q_base.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
        zhSubdivSegPts a b (alphas.getD j.val [0]))
      IsPosOrientedSimplePoly2D Q_sub ∧
      Q_sub.length = (alphas.map List.length).sum ∧
      polyEdgeSet2D Q_sub = polyEdgeSet2D Q_base ∧
      (∀ x : ℝ × ℝ, wRay Q_sub x = wRay Q_base x)) ∧
    (∀ (Q : List (ℝ × ℝ)) (u : ℕ),
      u < Q.length → IsPosOrientedSimplePoly2D Q → IsPosOrientedSimplePoly2D (rotList2D Q u)) :=
by
  classical
  intro hWind
  have hAddCross : ∀ a b m x : ℝ × ℝ, m ∈ segment ℝ a b →
      edgeCrossInt a m x + edgeCrossInt m b x = edgeCrossInt a b x := hWind.2.1
  have hGetEq : ∀ (V : List (ℝ × ℝ)) {a b : ℕ} (ha : a < V.length) (hb : b < V.length),
      a = b → V[a]'ha = V[b]'hb := by
    rintro V a b ha hb rfl
    rfl
  have hPredSuccMod : ∀ (K : ℕ), 1 ≤ K → ∀ {x : ℕ}, x < K →
      ((x + K - 1) % K + 1) % K = x := by
    intro K hK x hx
    rcases Nat.eq_zero_or_pos x with rfl | hx_pos
    · have hsub : 0 + K - 1 = K - 1 := by omega
      rw [hsub, Nat.mod_eq_of_lt (by omega : K - 1 < K)]
      have hadd : K - 1 + 1 = K := by omega
      rw [hadd, Nat.mod_self]
    · have hsub : x + K - 1 = (x - 1) + K := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : x - 1 < K)]
      have hadd : x - 1 + 1 = x := by omega
      rw [hadd, Nat.mod_eq_of_lt hx]
  have hPredFromSuccMod : ∀ (K : ℕ), 1 ≤ K → ∀ {y x : ℕ}, y < K → x < K →
      (y + 1) % K = x → y = (x + K - 1) % K := by
    intro K hK y x hy hx hEq
    by_cases hy1 : y + 1 < K
    · rw [Nat.mod_eq_of_lt hy1] at hEq
      have hsub : x + K - 1 = y + K := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
    · have hyK : y + 1 = K := by omega
      rw [hyK, Nat.mod_self] at hEq
      have hsub : x + K - 1 = K - 1 := by omega
      rw [hsub, Nat.mod_eq_of_lt (by omega : K - 1 < K)]
      omega
  refine ⟨?_, ?_⟩
  · 
    intro Q_base alphas hPos hLen hAlphas Q_sub
    obtain ⟨⟨hN3, hBaseNe, hBaseAdj, hBaseDisj⟩, i₀, hLex, hDet⟩ := hPos
    let N : ℕ := Q_base.length
    have hN_pos : 0 < N := by dsimp [N]; omega
    let L₀ : List (Fin N) := List.finRange N
    let g₀ : Fin N → List (ℝ × ℝ) := fun j =>
      let a := Q_base[j.val]'j.isLt
      let b := Q_base[(j.val + 1) % N]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
      zhSubdivSegPts a b (alphas.getD j.val [0])
    have hQsub_eq : Q_sub = L₀.flatMap g₀ := rfl
    let M : ℕ := Q_sub.length
    
    let offG : ∀ {α β : Type} (L : List α) (g : α → List β), ℕ → ℕ :=
      fun L g k => ((L.take k).map (fun x => (g x).length)).sum
    have hFlatGet : ∀ {α β : Type} (L : List α) (g : α → List β) (k : ℕ) (hk : k < L.length)
        (m : ℕ) (hm : m < (g (L[k]'hk)).length),
        ∃ hlt : offG L g k + m < (L.flatMap g).length,
          (L.flatMap g)[offG L g k + m]'hlt = (g (L[k]'hk))[m]'hm := by
      intro α β L g
      induction L with
      | nil =>
        intro k hk
        exact absurd hk (Nat.not_lt_zero k)
      | cons x xs ih =>
        intro k hk m hm
        cases k with
        | zero =>
          have h0 : offG (x :: xs) g 0 = 0 := rfl
          have hm' : m < (g x).length := hm
          have hlt : offG (x :: xs) g 0 + m < ((x :: xs).flatMap g).length := by
            rw [h0, Nat.zero_add, List.flatMap_cons, List.length_append]
            omega
          refine ⟨hlt, ?_⟩
          simp only [List.flatMap_cons]
          have hlt_left : offG (x :: xs) g 0 + m < (g x).length := by omega
          rw [List.getElem_append_left hlt_left]
          have hidx0 : offG (x :: xs) g 0 + m = m := by omega
          simp only [hidx0]
          rfl
        | succ k' =>
          have hk' : k' < xs.length := Nat.lt_of_succ_lt_succ hk
          have hm' : m < (g (xs[k']'hk')).length := hm
          obtain ⟨hlt', heq'⟩ := ih k' hk' m hm'
          have hoff : offG (x :: xs) g (k' + 1) = (g x).length + offG xs g k' := by
            simp [offG]
          have hlt : offG (x :: xs) g (k' + 1) + m < ((x :: xs).flatMap g).length := by
            rw [hoff, List.flatMap_cons, List.length_append]
            omega
          refine ⟨hlt, ?_⟩
          simp only [List.flatMap_cons]
          have hge : (g x).length ≤ offG (x :: xs) g (k' + 1) + m := by omega
          rw [List.getElem_append_right hge]
          have hidx : offG (x :: xs) g (k' + 1) + m - (g x).length = offG xs g k' + m := by omega
          have hcongr :
              (xs.flatMap g)[offG (x :: xs) g (k' + 1) + m - (g x).length]'(by
                rw [List.flatMap_cons, List.length_append] at hlt; omega) =
              (xs.flatMap g)[offG xs g k' + m]'hlt' := by
            simp only [hidx]
          exact hcongr.trans heq'
    have hOffSucc : ∀ {α β : Type} (L : List α) (g : α → List β) (k : ℕ) (hk : k < L.length),
        offG L g (k + 1) = offG L g k + (g (L[k]'hk)).length := by
      intro α β L g
      induction L with
      | nil => intro k hk; exact absurd hk (Nat.not_lt_zero k)
      | cons x xs ih =>
        intro k hk
        cases k with
        | zero => simp [offG]
        | succ k' =>
          have hk' : k' < xs.length := Nat.lt_of_succ_lt_succ hk
          have h1 : offG (x :: xs) g (k' + 2) = (g x).length + offG xs g (k' + 1) := by
            simp [offG]
          have h2 : offG (x :: xs) g (k' + 1) = (g x).length + offG xs g k' := by
            simp [offG]
          have h3 := ih k' hk'
          have hget : (x :: xs)[k' + 1]'hk = xs[k']'hk' := by simp
          rw [h1, h2, hget, h3]
          omega
    have hOffAll : ∀ {α β : Type} (L : List α) (g : α → List β),
        offG L g L.length = (L.flatMap g).length := by
      intro α β L g
      induction L with
      | nil => simp [offG]
      | cons x xs ih =>
        have h1 : offG (x :: xs) g (x :: xs).length = (g x).length + offG xs g xs.length := by
          dsimp only [offG]
          rw [List.length_cons, List.take_succ_cons, List.map_cons, List.sum_cons]
        rw [h1, ih, List.flatMap_cons, List.length_append]
    have hOffMono : ∀ {α β : Type} (L : List α) (g : α → List β) {k₁ k₂ : ℕ},
        k₁ ≤ k₂ → k₂ ≤ L.length → offG L g k₁ ≤ offG L g k₂ := by
      intro α β L g k₁ k₂ h12 h2L
      induction k₂ with
      | zero =>
        have hk1 : k₁ = 0 := by omega
        subst hk1; exact le_rfl
      | succ k' ih =>
        rcases Nat.eq_or_lt_of_le h12 with rfl | hlt
        · exact le_rfl
        · have hk' : k' < L.length := by omega
          have hle1 : offG L g k₁ ≤ offG L g k' := ih (by omega) (by omega)
          rw [hOffSucc L g k' hk']
          omega
    have hFlatUniq : ∀ {α β : Type} (L : List α) (g : α → List β)
        {k₁ k₂ m₁ m₂ : ℕ} (hk₁ : k₁ < L.length) (hk₂ : k₂ < L.length),
        m₁ < (g (L[k₁]'hk₁)).length → m₂ < (g (L[k₂]'hk₂)).length →
        offG L g k₁ + m₁ = offG L g k₂ + m₂ → k₁ = k₂ ∧ m₁ = m₂ := by
      intro α β L g k₁ k₂ m₁ m₂ hk₁ hk₂ hm₁ hm₂ hEq
      have hnot12 : ¬ k₁ < k₂ := by
        intro hlt
        have hstep := hOffSucc L g k₁ hk₁
        have hmono := hOffMono L g (by omega : k₁ + 1 ≤ k₂) (Nat.le_of_lt hk₂)
        omega
      have hnot21 : ¬ k₂ < k₁ := by
        intro hlt
        have hstep := hOffSucc L g k₂ hk₂
        have hmono := hOffMono L g (by omega : k₂ + 1 ≤ k₁) (Nat.le_of_lt hk₁)
        omega
      have hkEq : k₁ = k₂ := by omega
      subst hkEq
      exact ⟨rfl, by omega⟩
    have hFlatSurj : ∀ {α β : Type} (L : List α) (g : α → List β) (r : ℕ),
        r < (L.flatMap g).length →
        ∃ (k : ℕ) (hk : k < L.length) (m : ℕ),
          m < (g (L[k]'hk)).length ∧ r = offG L g k + m := by
      intro α β L g
      induction L with
      | nil =>
        intro r hr; simp at hr
      | cons x xs ih =>
        intro r hr
        rw [List.flatMap_cons, List.length_append] at hr
        by_cases hlt : r < (g x).length
        · exact ⟨0, Nat.zero_lt_succ _, r, hlt, by simp [offG]⟩
        · have hsub : r - (g x).length < (xs.flatMap g).length := by omega
          obtain ⟨k', hk', m, hm, heq⟩ := ih (r - (g x).length) hsub
          refine ⟨k' + 1, Nat.succ_lt_succ hk', m, by simpa using hm, ?_⟩
          have hoff : offG (x :: xs) g (k' + 1) = (g x).length + offG xs g k' := by simp [offG]
          omega
    
    let γ_seg : (ℝ × ℝ) → (ℝ × ℝ) → ℝ → (ℝ × ℝ) :=
      fun a b t => (1 - t) • a + t • b
    have hGamma0 : ∀ a b : ℝ × ℝ, γ_seg a b 0 = a := by
      intro a b; dsimp [γ_seg]; simp
    have hGamma1 : ∀ a b : ℝ × ℝ, γ_seg a b 1 = b := by
      intro a b; dsimp [γ_seg]; simp
    have hGammaAff : ∀ (a b : ℝ × ℝ) (u v θ : ℝ),
        (1 - θ) • γ_seg a b u + θ • γ_seg a b v = γ_seg a b ((1 - θ) * u + θ * v) := by
      intro a b u v θ
      ext <;> dsimp [γ_seg] <;> ring
    have hGammaInj : ∀ {a b : ℝ × ℝ}, a ≠ b → ∀ {t₁ t₂ : ℝ},
        γ_seg a b t₁ = γ_seg a b t₂ → t₁ = t₂ := by
      intro a b hab t₁ t₂ hEq
      by_contra hne
      have hsub : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr hne
      have hf : (1 - t₁) * a.1 + t₁ * b.1 = (1 - t₂) * a.1 + t₂ * b.1 :=
        congrArg Prod.fst hEq
      have hs : (1 - t₁) * a.2 + t₁ * b.2 = (1 - t₂) * a.2 + t₂ * b.2 :=
        congrArg Prod.snd hEq
      have h1 : (t₁ - t₂) * (b.1 - a.1) = 0 := by
        calc (t₁ - t₂) * (b.1 - a.1)
            = ((1 - t₁) * a.1 + t₁ * b.1) - ((1 - t₂) * a.1 + t₂ * b.1) := by ring
          _ = 0 := sub_eq_zero.mpr hf
      have h2 : (t₁ - t₂) * (b.2 - a.2) = 0 := by
        calc (t₁ - t₂) * (b.2 - a.2)
            = ((1 - t₁) * a.2 + t₁ * b.2) - ((1 - t₂) * a.2 + t₂ * b.2) := by ring
          _ = 0 := sub_eq_zero.mpr hs
      have hb1 : b.1 - a.1 = 0 := (mul_eq_zero.mp h1).resolve_left hsub
      have hb2 : b.2 - a.2 = 0 := (mul_eq_zero.mp h2).resolve_left hsub
      apply hab
      ext <;> linarith
    have hSegImg : ∀ (a b : ℝ × ℝ) {u v : ℝ}, u ≤ v →
        segment ℝ (γ_seg a b u) (γ_seg a b v) = γ_seg a b '' Set.Icc u v := by
      intro a b u v huv
      rw [segment_eq_image ℝ]
      apply Set.Subset.antisymm
      · rintro _ ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        refine ⟨(1 - θ) * u + θ * v, ⟨by nlinarith, by nlinarith⟩, (hGammaAff a b u v θ).symm⟩
      · rintro _ ⟨s, ⟨hsu, hsv⟩, rfl⟩
        rcases eq_or_lt_of_le huv with rfl | hlt
        · have hs_eq : s = u := by linarith
          subst hs_eq
          exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
        · have hvu_pos : 0 < v - u := by linarith
          have hvu_ne : v - u ≠ 0 := ne_of_gt hvu_pos
          let θ : ℝ := (s - u) / (v - u)
          have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (le_of_lt hvu_pos)
          have hθ1 : θ ≤ 1 := (div_le_one hvu_pos).mpr (by linarith)
          refine ⟨θ, ⟨hθ0, hθ1⟩, ?_⟩
          dsimp only
          rw [hGammaAff]
          congr 1
          dsimp [θ]
          field_simp [hvu_ne]
          ring
    have hSegSub : ∀ (a b : ℝ × ℝ) {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ 1 →
        segment ℝ (γ_seg a b u) (γ_seg a b v) ⊆ segment ℝ a b := by
      intro a b u v hu huv hv
      have h01 : segment ℝ a b = segment ℝ (γ_seg a b 0) (γ_seg a b 1) := by
        rw [hGamma0, hGamma1]
      rw [h01, hSegImg a b huv, hSegImg a b (zero_le_one : (0 : ℝ) ≤ 1)]
      exact Set.image_mono (fun s hs => ⟨le_trans hu hs.1, le_trans hs.2 hv⟩)
    
    let aBase : Fin N → ℝ × ℝ := fun j => Q_base[j.val]'j.isLt
    let bBase : Fin N → ℝ × ℝ :=
      fun j => Q_base[(j.val + 1) % N]'(Nat.mod_lt _ hN_pos)
    let tsOf : Fin N → List ℝ :=
      fun j => alphas[j.val]'(by rw [hLen]; exact j.isLt)
    let tsLen : Fin N → ℕ := fun j => (tsOf j).length
    have hTsMem : ∀ j : Fin N, tsOf j ∈ alphas :=
      fun j => List.getElem_mem _
    have hGetD_ts : ∀ j : Fin N, alphas.getD j.val [0] = tsOf j := by
      intro j
      exact List.getD_eq_getElem alphas [0] (by rw [hLen]; exact j.isLt)
    have hg0_eq : ∀ j : Fin N, g₀ j = (tsOf j).map (γ_seg (aBase j) (bBase j)) := by
      intro j
      dsimp only [g₀, zhSubdivSegPts, aBase, bBase, γ_seg]
      rw [hGetD_ts j]
    have hg0_len : ∀ j : Fin N, (g₀ j).length = tsLen j := by
      intro j
      rw [hg0_eq j, List.length_map]
    have hTsPos : ∀ j : Fin N, 0 < tsLen j := by
      intro j
      exact List.length_pos_of_ne_nil (hAlphas (tsOf j) (hTsMem j)).1
    have hTsZero : ∀ j : Fin N, (tsOf j)[0]'(hTsPos j) = 0 :=
      fun j => (hAlphas (tsOf j) (hTsMem j)).2.1 (hTsPos j)
    have hTsStrictMono : ∀ (j : Fin N) {a b : ℕ} (ha : a < tsLen j) (hb : b < tsLen j),
        a < b → (tsOf j)[a]'ha < (tsOf j)[b]'hb := by
      intro j a b ha hb hab
      induction b with
      | zero => exact absurd hab (Nat.not_lt_zero a)
      | succ b' ih =>
        have hstep := (hAlphas (tsOf j) (hTsMem j)).2.2.1 b' hb
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
        · exact hstep
        · exact lt_trans (ih (Nat.lt_of_succ_lt hb) hlt) hstep
    have hTsBounds : ∀ (j : Fin N) (m : Fin (tsLen j)),
        0 ≤ (tsOf j)[m.val]'m.isLt ∧ (tsOf j)[m.val]'m.isLt < 1 :=
      fun j m => (hAlphas (tsOf j) (hTsMem j)).2.2.2 _ (List.getElem_mem _)
    have hL0_len : L₀.length = N := List.length_finRange
    have hL0_get : ∀ (k : ℕ) (hk : k < L₀.length),
        L₀[k]'hk = ⟨k, by rw [hL0_len] at hk; exact hk⟩ := by
      intro k hk
      simp [L₀]
    
    have hTakeLenEq : ∀ k : ℕ, k ≤ N →
        (L₀.take k).map (fun j => (g₀ j).length) = (alphas.take k).map List.length := by
      intro k _
      apply List.ext_getElem
      · simp [hL0_len, hLen]
        rfl
      · intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_take]
        have hiN : i < N := by
          simp only [List.length_map, List.length_take, hL0_len] at hi1
          omega
        have hL0_i : L₀[i]'(by rw [hL0_len]; exact hiN) = ⟨i, hiN⟩ := by simp [L₀]
        rw [hL0_i, hg0_len ⟨i, hiN⟩]
    have hSubLen : Q_sub.length = (alphas.map List.length).sum := by
      rw [hQsub_eq, ← hOffAll L₀ g₀, hL0_len]
      dsimp only [offG]
      rw [hTakeLenEq N le_rfl, List.take_of_length_le (by omega : alphas.length ≤ N)]
    have hSub3 : 3 ≤ M := by
      have h0 : 1 ≤ (g₀ ⟨0, by omega⟩).length := by rw [hg0_len]; exact hTsPos _
      have h1 : 1 ≤ (g₀ ⟨1, by omega⟩).length := by rw [hg0_len]; exact hTsPos _
      have h2 : 1 ≤ (g₀ ⟨2, by omega⟩).length := by rw [hg0_len]; exact hTsPos _
      have s1 := hOffSucc L₀ g₀ 0 (by rw [hL0_len]; omega)
      have s2 := hOffSucc L₀ g₀ 1 (by rw [hL0_len]; omega)
      have s3 := hOffSucc L₀ g₀ 2 (by rw [hL0_len]; omega)
      rw [hL0_get 0] at s1
      rw [hL0_get 1] at s2
      rw [hL0_get 2] at s3
      change offG L₀ g₀ 1 = offG L₀ g₀ 0 + (g₀ ⟨0, by omega⟩).length at s1
      change offG L₀ g₀ 2 = offG L₀ g₀ 1 + (g₀ ⟨1, by omega⟩).length at s2
      change offG L₀ g₀ 3 = offG L₀ g₀ 2 + (g₀ ⟨2, by omega⟩).length at s3
      have h3le : offG L₀ g₀ 3 ≤ offG L₀ g₀ L₀.length :=
        hOffMono L₀ g₀ (by rw [hL0_len]; exact hN3) le_rfl
      have hoff0 : offG L₀ g₀ 0 = 0 := rfl
      rw [hOffAll L₀ g₀] at h3le
      change offG L₀ g₀ 3 ≤ M at h3le
      omega
    have hM_pos : 0 < M := by omega
    
    let off : ℕ → ℕ := offG L₀ g₀
    have hSigmaExt : ∀ {p q : Σ j : Fin N, Fin (tsLen j)},
        p.1.val = q.1.val → p.2.val = q.2.val → p = q := by
      rintro ⟨j₁, m₁⟩ ⟨j₂, m₂⟩ hj hm
      cases Fin.ext hj
      cases Fin.ext hm
      rfl
    have hIdxLt : ∀ (p : Σ j : Fin N, Fin (tsLen j)), off p.1.val + p.2.val < M := by
      rintro ⟨j, m⟩
      dsimp only
      have hjL : j.val < L₀.length := by rw [hL0_len]; exact j.isLt
      have hstep := hOffSucc L₀ g₀ j.val hjL
      rw [hL0_get j.val hjL, hg0_len j] at hstep
      have hmono := hOffMono L₀ g₀ (by omega : j.val + 1 ≤ L₀.length) le_rfl
      rw [hOffAll L₀ g₀] at hmono
      change off (j.val + 1) = off j.val + tsLen j at hstep
      change off (j.val + 1) ≤ M at hmono
      have hm_lt : m.val < tsLen j := m.isLt
      omega
    have hExPair : ∀ r : Fin M, ∃ p : Σ j : Fin N, Fin (tsLen j),
        r.val = off p.1.val + p.2.val := by
      intro r
      obtain ⟨k, hkL, m, hm, heq⟩ := hFlatSurj L₀ g₀ r.val r.isLt
      have hkN : k < N := by rw [hL0_len] at hkL; exact hkL
      rw [hL0_get k hkL, hg0_len ⟨k, hkN⟩] at hm
      exact ⟨⟨⟨k, hkN⟩, ⟨m, hm⟩⟩, heq⟩
    let eSub : (Σ j : Fin N, Fin (tsLen j)) ≃ Fin M :=
      { toFun := fun p => ⟨off p.1.val + p.2.val, hIdxLt p⟩
        invFun := fun r => Classical.choose (hExPair r)
        left_inv := fun p => by
          let q := Classical.choose (hExPair ⟨off p.1.val + p.2.val, hIdxLt p⟩)
          have hq : off p.1.val + p.2.val = off q.1.val + q.2.val :=
            Classical.choose_spec (hExPair ⟨off p.1.val + p.2.val, hIdxLt p⟩)
          have hpL : p.1.val < L₀.length := by rw [hL0_len]; exact p.1.isLt
          have hqL : q.1.val < L₀.length := by rw [hL0_len]; exact q.1.isLt
          have hpm : p.2.val < (g₀ (L₀[p.1.val]'hpL)).length := by
            rw [hL0_get p.1.val hpL, hg0_len p.1]; exact p.2.isLt
          have hqm : q.2.val < (g₀ (L₀[q.1.val]'hqL)).length := by
            rw [hL0_get q.1.val hqL, hg0_len q.1]; exact q.2.isLt
          obtain ⟨hk_eq, hm_eq⟩ := hFlatUniq L₀ g₀ hpL hqL hpm hqm hq
          exact hSigmaExt hk_eq.symm hm_eq.symm
        right_inv := fun r => by
          apply Fin.ext
          exact (Classical.choose_spec (hExPair r)).symm }
    have heSub_val : ∀ (j : Fin N) (m : Fin (tsLen j)),
        (eSub ⟨j, m⟩).val = off j.val + m.val :=
      fun _ _ => rfl
    have hg0_idx : ∀ {u v : Fin N} {k : ℕ} (hu : k < (g₀ u).length) (hv : k < (g₀ v).length),
        u = v → (g₀ u)[k]'hu = (g₀ v)[k]'hv := by
      rintro u v k hu hv rfl
      rfl
    
    let tLoP : ∀ (j : Fin N), Fin (tsLen j) → ℝ :=
      fun j m => (tsOf j)[m.val]'m.isLt
    let tHiP : ∀ (j : Fin N), Fin (tsLen j) → ℝ :=
      fun j m => if hm : m.val + 1 < tsLen j then (tsOf j)[m.val + 1]'hm else 1
    let blk : Fin M → Fin N := fun r => (eSub.symm r).1
    let tLo : Fin M → ℝ := fun r => tLoP (eSub.symm r).1 (eSub.symm r).2
    let tHi : Fin M → ℝ := fun r => tHiP (eSub.symm r).1 (eSub.symm r).2
    let entry : Fin N → Fin M := fun j => eSub ⟨j, ⟨0, hTsPos j⟩⟩
    have hBlkE : ∀ (j : Fin N) (m : Fin (tsLen j)), blk (eSub ⟨j, m⟩) = j := by
      intro j m; dsimp [blk]; rw [eSub.symm_apply_apply]
    have hLoE : ∀ (j : Fin N) (m : Fin (tsLen j)), tLo (eSub ⟨j, m⟩) = tLoP j m := by
      intro j m; dsimp [tLo]; rw [eSub.symm_apply_apply]
    have hHiE : ∀ (j : Fin N) (m : Fin (tsLen j)), tHi (eSub ⟨j, m⟩) = tHiP j m := by
      intro j m; dsimp [tHi]; rw [eSub.symm_apply_apply]
    have hLoNonnegP : ∀ (j : Fin N) (m : Fin (tsLen j)), 0 ≤ tLoP j m :=
      fun j m => (hTsBounds j m).1
    have hLoLtHiP : ∀ (j : Fin N) (m : Fin (tsLen j)), tLoP j m < tHiP j m := by
      intro j m
      dsimp only [tLoP, tHiP]
      split_ifs with hm
      · exact hTsStrictMono j m.isLt hm (Nat.lt_succ_self m.val)
      · exact (hTsBounds j m).2
    have hHiLe1P : ∀ (j : Fin N) (m : Fin (tsLen j)), tHiP j m ≤ 1 := by
      intro j m
      dsimp only [tHiP]
      split_ifs with hm
      · exact le_of_lt (hTsBounds j ⟨m.val + 1, hm⟩).2
      · exact le_rfl
    have hLoNonneg : ∀ r : Fin M, 0 ≤ tLo r :=
      fun r => hLoNonnegP (eSub.symm r).1 (eSub.symm r).2
    have hLoLtHi : ∀ r : Fin M, tLo r < tHi r :=
      fun r => hLoLtHiP (eSub.symm r).1 (eSub.symm r).2
    have hHiLe1 : ∀ r : Fin M, tHi r ≤ 1 :=
      fun r => hHiLe1P (eSub.symm r).1 (eSub.symm r).2
    have hSubGet : ∀ r : Fin M,
        Q_sub[r.val]'r.isLt = γ_seg (aBase (blk r)) (bBase (blk r)) (tLo r) := by
      intro r
      obtain ⟨⟨j, m⟩, rfl⟩ := eSub.surjective r
      rw [hBlkE, hLoE]
      have hjL : j.val < L₀.length := by rw [hL0_len]; exact j.isLt
      have hm_g : m.val < (g₀ (L₀[j.val]'hjL)).length := by
        rw [hL0_get j.val hjL, hg0_len j]; exact m.isLt
      obtain ⟨hlt, heq⟩ := hFlatGet L₀ g₀ j.val hjL m.val hm_g
      have hr_eq : Q_sub[(eSub ⟨j, m⟩).val]'(eSub ⟨j, m⟩).isLt =
          (L₀.flatMap g₀)[off j.val + m.val]'hlt :=
        hGetEq Q_sub (eSub ⟨j, m⟩).isLt hlt rfl
      rw [hr_eq, heq]
      have hLj : L₀[j.val]'hjL = j := hL0_get j.val hjL
      have hcongr : (g₀ (L₀[j.val]'hjL))[m.val]'hm_g =
          (g₀ j)[m.val]'(by rw [hg0_len]; exact m.isLt) :=
        hg0_idx hm_g (by rw [hg0_len]; exact m.isLt) hLj
      rw [hcongr]
      simp only [hg0_eq j, List.getElem_map, tLoP]
    have hEntry : ∀ j : Fin N, blk (entry j) = j ∧ tLo (entry j) = 0 := by
      intro j
      refine ⟨hBlkE j ⟨0, hTsPos j⟩, ?_⟩
      rw [hLoE j ⟨0, hTsPos j⟩]
      exact hTsZero j
    have hEntryInv : ∀ r : Fin M, tLo r = 0 → r = entry (blk r) := by
      intro r h0
      obtain ⟨⟨j, m⟩, rfl⟩ := eSub.surjective r
      rw [hLoE] at h0
      rw [hBlkE]
      dsimp only [entry]
      congr 1
      refine hSigmaExt rfl ?_
      dsimp only
      by_contra hne
      have hm_pos : 0 < m.val := Nat.pos_of_ne_zero hne
      have hlt := hTsStrictMono j (hTsPos j) m.isLt hm_pos
      rw [hTsZero j] at hlt
      dsimp only [tLoP] at h0
      linarith
    have hNext : ∀ r : Fin M,
        let rn : Fin M := ⟨(r.val + 1) % M, Nat.mod_lt _ hM_pos⟩
        (tHi r < 1 → blk rn = blk r ∧ tLo rn = tHi r) ∧
        (tHi r = 1 → rn = entry ⟨((blk r).val + 1) % N, Nat.mod_lt _ hN_pos⟩) ∧
        Q_sub[(r.val + 1) % M]'(Nat.mod_lt _ hM_pos) =
          γ_seg (aBase (blk r)) (bBase (blk r)) (tHi r) := by
      intro r
      obtain ⟨⟨j, m⟩, rfl⟩ := eSub.surjective r
      rw [hBlkE, hHiE]
      let rn : Fin M := ⟨((eSub ⟨j, m⟩).val + 1) % M, Nat.mod_lt _ hM_pos⟩
      change (tHiP j m < 1 → blk rn = j ∧ tLo rn = tHiP j m) ∧
        (tHiP j m = 1 → rn = entry ⟨(j.val + 1) % N, Nat.mod_lt _ hN_pos⟩) ∧
        Q_sub[rn.val]'rn.isLt = γ_seg (aBase j) (bBase j) (tHiP j m)
      by_cases hm : m.val + 1 < tsLen j
      · have hHi_eq : tHiP j m = (tsOf j)[m.val + 1]'hm := by
          dsimp only [tHiP]; simp only [hm, ↓reduceDIte]
        have hHi_lt1 : tHiP j m < 1 := by
          rw [hHi_eq]; exact (hTsBounds j ⟨m.val + 1, hm⟩).2
        have hval_lt : off j.val + m.val + 1 < M := by
          have := hIdxLt ⟨j, ⟨m.val + 1, hm⟩⟩
          dsimp only at this
          omega
        have hrn_eq : rn = eSub ⟨j, ⟨m.val + 1, hm⟩⟩ := by
          apply Fin.ext
          change ((eSub ⟨j, m⟩).val + 1) % M = (eSub ⟨j, ⟨m.val + 1, hm⟩⟩).val
          rw [heSub_val, heSub_val, Nat.mod_eq_of_lt hval_lt]
          dsimp only
          omega
        refine ⟨fun _ => ?_, fun h1 => absurd h1 (ne_of_lt hHi_lt1), ?_⟩
        · rw [hrn_eq, hBlkE, hLoE]
          exact ⟨rfl, hHi_eq.symm⟩
        · rw [hSubGet rn, hrn_eq, hBlkE, hLoE]
          dsimp only [tLoP]
          rw [hHi_eq]
      · have hHi_eq : tHiP j m = 1 := by
          dsimp only [tHiP]; simp only [hm, ↓reduceDIte]
        have hm_end : m.val + 1 = tsLen j := by
          have := m.isLt; omega
        let jn : Fin N := ⟨(j.val + 1) % N, Nat.mod_lt _ hN_pos⟩
        have hjL : j.val < L₀.length := by rw [hL0_len]; exact j.isLt
        have hstep : off (j.val + 1) = off j.val + tsLen j := by
          have hs := hOffSucc L₀ g₀ j.val hjL
          rw [hL0_get j.val hjL, hg0_len j] at hs
          exact hs
        have hr_succ : (eSub ⟨j, m⟩).val + 1 = off (j.val + 1) := by
          rw [heSub_val]
          omega
        have hrn_eq : rn = entry jn := by
          apply Fin.ext
          change ((eSub ⟨j, m⟩).val + 1) % M = (eSub ⟨jn, ⟨0, hTsPos jn⟩⟩).val
          rw [hr_succ, heSub_val, Nat.add_zero]
          dsimp only [jn]
          by_cases hj1 : j.val + 1 < N
          · rw [Nat.mod_eq_of_lt hj1]
            have hoff_lt : off (j.val + 1) < M := by
              have := hIdxLt ⟨⟨j.val + 1, hj1⟩, ⟨0, hTsPos _⟩⟩
              simpa using this
            exact Nat.mod_eq_of_lt hoff_lt
          · have hjN : j.val + 1 = N := by have := j.isLt; omega
            have hoffN : off N = M := by
              have h := hOffAll L₀ g₀
              rw [hL0_len] at h
              exact h
            have hoff0 : off 0 = 0 := rfl
            rw [hjN, hoffN, Nat.mod_self, Nat.mod_self, hoff0]
        refine ⟨fun hlt => absurd hHi_eq (ne_of_lt hlt), fun _ => hrn_eq, ?_⟩
        rw [hSubGet rn, hrn_eq, (hEntry jn).1, (hEntry jn).2, hGamma0, hHi_eq, hGamma1]
    have hSubSuccGet : ∀ r : Fin M,
        Q_sub[(r.val + 1) % M]'(Nat.mod_lt _ hM_pos) =
          γ_seg (aBase (blk r)) (bBase (blk r)) (tHi r) :=
      fun r => (hNext r).2.2
    have hSep : ∀ r₁ r₂ : Fin M,
        blk r₁ = blk r₂ →
        r₁.val ≠ r₂.val →
        (r₁.val + 1) % M ≠ r₂.val →
        (r₂.val + 1) % M ≠ r₁.val →
        tHi r₁ < tLo r₂ ∨ tHi r₂ < tLo r₁ := by
      intro r₁ r₂ hblk hne hn12 hn21
      obtain ⟨⟨j₁, m₁⟩, rfl⟩ := eSub.surjective r₁
      obtain ⟨⟨j₂, m₂⟩, rfl⟩ := eSub.surjective r₂
      rw [hBlkE, hBlkE] at hblk
      subst hblk
      rw [hHiE, hLoE, hHiE, hLoE]
      have hm_ne : m₁.val ≠ m₂.val := by
        intro h
        apply hne
        rw [heSub_val, heSub_val, h]
      have hm_n12 : m₁.val + 1 ≠ m₂.val := by
        intro h
        apply hn12
        rw [heSub_val, heSub_val]
        have hlt : off j₁.val + m₁.val + 1 < M := by
          have := hIdxLt ⟨j₁, m₂⟩
          dsimp only at this
          omega
        rw [Nat.mod_eq_of_lt hlt]
        omega
      have hm_n21 : m₂.val + 1 ≠ m₁.val := by
        intro h
        apply hn21
        rw [heSub_val, heSub_val]
        have hlt : off j₁.val + m₂.val + 1 < M := by
          have := hIdxLt ⟨j₁, m₁⟩
          dsimp only at this
          omega
        rw [Nat.mod_eq_of_lt hlt]
        omega
      have hgap : m₁.val + 2 ≤ m₂.val ∨ m₂.val + 2 ≤ m₁.val := by omega
      rcases hgap with hg1 | hg2
      · left
        have hm1 : m₁.val + 1 < tsLen j₁ := by have := m₂.isLt; omega
        dsimp only [tHiP, tLoP]
        simp only [hm1, ↓reduceDIte]
        exact hTsStrictMono j₁ hm1 m₂.isLt (by omega)
      · right
        have hm2 : m₂.val + 1 < tsLen j₁ := by have := m₁.isLt; omega
        dsimp only [tHiP, tLoP]
        simp only [hm2, ↓reduceDIte]
        exact hTsStrictMono j₁ hm2 m₁.isLt (by omega)
    
    have hEdgeEq : polyEdgeSet2D Q_sub = polyEdgeSet2D Q_base := by
      apply Set.Subset.antisymm
      · intro p hp
        obtain ⟨r, hr_seg⟩ := Set.mem_iUnion.mp hp
        rw [hSubGet r, hSubSuccGet r] at hr_seg
        have hp_base : p ∈ segment ℝ (aBase (blk r)) (bBase (blk r)) :=
          hSegSub (aBase (blk r)) (bBase (blk r)) (hLoNonneg r)
            (le_of_lt (hLoLtHi r)) (hHiLe1 r) hr_seg
        exact Set.mem_iUnion.mpr ⟨blk r, hp_base⟩
      · intro p hp
        obtain ⟨j, hj_seg⟩ := Set.mem_iUnion.mp hp
        have hBaseImg : segment ℝ (aBase j) (bBase j) =
            γ_seg (aBase j) (bBase j) '' Set.Icc (0 : ℝ) 1 := by
          calc segment ℝ (aBase j) (bBase j)
              = segment ℝ (γ_seg (aBase j) (bBase j) 0) (γ_seg (aBase j) (bBase j) 1) := by
                rw [hGamma0, hGamma1]
            _ = γ_seg (aBase j) (bBase j) '' Set.Icc 0 1 :=
                hSegImg (aBase j) (bBase j) zero_le_one
        change p ∈ segment ℝ (aBase j) (bBase j) at hj_seg
        rw [hBaseImg] at hj_seg
        obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hj_seg
        let S : Finset (Fin (tsLen j)) := Finset.univ.filter (fun m => tLoP j m ≤ s)
        have h0_mem : (⟨0, hTsPos j⟩ : Fin (tsLen j)) ∈ S := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          dsimp only [tLoP]
          rw [hTsZero j]
          exact hs0
        let mStar : Fin (tsLen j) := S.max' ⟨⟨0, hTsPos j⟩, h0_mem⟩
        have hmStar_lo : tLoP j mStar ≤ s :=
          (Finset.mem_filter.mp (Finset.max'_mem S ⟨⟨0, hTsPos j⟩, h0_mem⟩)).2
        have hmStar_hi : s ≤ tHiP j mStar := by
          dsimp only [tHiP]
          split_ifs with hm1
          · by_contra hgt
            have hlt_s : (tsOf j)[mStar.val + 1]'hm1 < s := lt_of_not_ge hgt
            have hm1_in : (⟨mStar.val + 1, hm1⟩ : Fin (tsLen j)) ∈ S :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt hlt_s⟩
            have hle_max : (⟨mStar.val + 1, hm1⟩ : Fin (tsLen j)) ≤ mStar :=
              Finset.le_max' S ⟨mStar.val + 1, hm1⟩ hm1_in
            change mStar.val + 1 ≤ mStar.val at hle_max
            omega
          · exact hs1
        let r : Fin M := eSub ⟨j, mStar⟩
        refine Set.mem_iUnion.mpr ⟨r, ?_⟩
        change γ_seg (aBase j) (bBase j) s ∈
          segment ℝ (Q_sub[r.val]'r.isLt) (Q_sub[(r.val + 1) % M]'(Nat.mod_lt _ hM_pos))
        rw [hSubGet r, hSubSuccGet r, hBlkE, hLoE, hHiE,
          hSegImg (aBase j) (bBase j) (le_of_lt (hLoLtHiP j mStar))]
        exact ⟨s, ⟨hmStar_lo, hmStar_hi⟩, rfl⟩
    
    have hTele : ∀ (a b x : ℝ × ℝ) (rest : List ℝ) (s : ℝ),
        (∀ m : ℕ, ∀ hm : m + 1 < (s :: rest).length,
          (s :: rest)[m]'(Nat.lt_of_succ_lt hm) ≤ (s :: rest)[m + 1]'hm) →
        (∀ t ∈ (s :: rest), t ≤ 1) →
        (∑ m : Fin (s :: rest).length,
          edgeCrossInt (γ_seg a b ((s :: rest)[m.val]'m.isLt))
            (γ_seg a b (if hm : m.val + 1 < (s :: rest).length then
              (s :: rest)[m.val + 1]'hm else 1)) x) =
          edgeCrossInt (γ_seg a b s) b x := by
      intro a b x rest
      induction rest with
      | nil =>
        intro s _ _
        change (∑ m : Fin 1,
          edgeCrossInt (γ_seg a b ([s][m.val]'m.isLt))
            (γ_seg a b (if hm : m.val + 1 < 1 then [s][m.val + 1]'hm else 1)) x) =
          edgeCrossInt (γ_seg a b s) b x
        rw [Fin.sum_univ_one]
        simp [hGamma1]
      | cons t tail ih =>
        intro s hMono hLe1
        change (∑ m : Fin ((t :: tail).length + 1),
          edgeCrossInt (γ_seg a b ((s :: t :: tail)[m.val]'m.isLt))
            (γ_seg a b (if hm : m.val + 1 < (s :: t :: tail).length then
              (s :: t :: tail)[m.val + 1]'hm else 1)) x) =
          edgeCrossInt (γ_seg a b s) b x
        rw [Fin.sum_univ_succ]
        have h0_term :
            edgeCrossInt (γ_seg a b ((s :: t :: tail)[(0 : Fin (s :: t :: tail).length).val]'(0 : Fin (s :: t :: tail).length).isLt))
              (γ_seg a b (if hm : (0 : Fin (s :: t :: tail).length).val + 1 < (s :: t :: tail).length then
                (s :: t :: tail)[(0 : Fin (s :: t :: tail).length).val + 1]'hm else 1)) x =
            edgeCrossInt (γ_seg a b s) (γ_seg a b t) x := by
          simp
        have hRest_eq :
            (∑ i : Fin (t :: tail).length,
              edgeCrossInt (γ_seg a b ((s :: t :: tail)[i.succ.val]'i.succ.isLt))
                (γ_seg a b (if hm : i.succ.val + 1 < (s :: t :: tail).length then
                  (s :: t :: tail)[i.succ.val + 1]'hm else 1)) x) =
            (∑ i : Fin (t :: tail).length,
              edgeCrossInt (γ_seg a b ((t :: tail)[i.val]'i.isLt))
                (γ_seg a b (if hm : i.val + 1 < (t :: tail).length then
                  (t :: tail)[i.val + 1]'hm else 1)) x) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have hget1 : (s :: t :: tail)[i.succ.val]'i.succ.isLt = (t :: tail)[i.val]'i.isLt := rfl
          have hcond :
              (if hm : i.succ.val + 1 < (s :: t :: tail).length then
                (s :: t :: tail)[i.succ.val + 1]'hm else 1) =
              (if hm : i.val + 1 < (t :: tail).length then
                (t :: tail)[i.val + 1]'hm else 1) := by
            by_cases hm : i.val + 1 < (t :: tail).length
            · have hm' : i.succ.val + 1 < (s :: t :: tail).length := Nat.succ_lt_succ hm
              simp only [hm', hm, ↓reduceDIte]
              rfl
            · have hm' : ¬ (i.succ.val + 1 < (s :: t :: tail).length) :=
                fun h => hm (Nat.lt_of_succ_lt_succ h)
              simp only [hm', hm, ↓reduceDIte]
          rw [hget1, hcond]
        have hMono' : ∀ m : ℕ, ∀ hm : m + 1 < (t :: tail).length,
            (t :: tail)[m]'(Nat.lt_of_succ_lt hm) ≤ (t :: tail)[m + 1]'hm :=
          fun m hm => hMono (m + 1) (Nat.succ_lt_succ hm)
        have hLe1' : ∀ u ∈ (t :: tail), u ≤ 1 :=
          fun u hu => hLe1 u (List.mem_cons_of_mem s hu)
        rw [h0_term, hRest_eq, ih t hMono' hLe1']
        have hs1 : s ≤ 1 := hLe1 s (List.mem_cons_self)
        have hst : s ≤ t := hMono 0 (by simp)
        have ht1 : t ≤ 1 := hLe1 t (List.mem_cons_of_mem s List.mem_cons_self)
        have hseg1 : segment ℝ (γ_seg a b s) b = γ_seg a b '' Set.Icc s 1 := by
          calc segment ℝ (γ_seg a b s) b
              = segment ℝ (γ_seg a b s) (γ_seg a b 1) := by rw [hGamma1]
            _ = γ_seg a b '' Set.Icc s 1 := hSegImg a b hs1
        have hmem_seg : γ_seg a b t ∈ segment ℝ (γ_seg a b s) b := by
          rw [hseg1]
          exact ⟨t, ⟨hst, ht1⟩, rfl⟩
        exact hAddCross (γ_seg a b s) b (γ_seg a b t) x hmem_seg
    have hTeleZero : ∀ (a b x : ℝ × ℝ) (l : List ℝ),
        l ≠ [] ∧
        (∀ h0 : 0 < l.length, l[0]'h0 = 0) ∧
        (∀ m : ℕ, ∀ hm : m + 1 < l.length, l[m]'(Nat.lt_of_succ_lt hm) < l[m + 1]'hm) ∧
        (∀ t ∈ l, 0 ≤ t ∧ t < 1) →
        (∑ m : Fin l.length,
          edgeCrossInt (γ_seg a b (l[m.val]'m.isLt))
            (γ_seg a b (if hm : m.val + 1 < l.length then l[m.val + 1]'hm else 1)) x) =
          edgeCrossInt a b x := by
      rintro a b x l ⟨hne, h0_eq, hStrict, hBnd⟩
      cases l with
      | nil => exact absurd rfl hne
      | cons s rest =>
        have hs0 : s = 0 := h0_eq (Nat.zero_lt_succ _)
        have hMono_sr : ∀ m : ℕ, ∀ hm : m + 1 < (s :: rest).length,
            (s :: rest)[m]'(Nat.lt_of_succ_lt hm) ≤ (s :: rest)[m + 1]'hm :=
          fun m hm => le_of_lt (hStrict m hm)
        have hLe1_sr : ∀ t ∈ (s :: rest), t ≤ 1 :=
          fun t ht => le_of_lt (hBnd t ht).2
        rw [hTele a b x rest s hMono_sr hLe1_sr, hs0, hGamma0]
    have hWRayEq : ∀ x : ℝ × ℝ, wRay Q_sub x = wRay Q_base x := by
      intro x
      unfold wRay
      rw [← Fin.sum_univ_def, ← Fin.sum_univ_def]
      change (∑ r : Fin M, edgeCrossInt (Q_sub[r.val]'r.isLt)
          (Q_sub[(r.val + 1) % M]'(Nat.mod_lt _ hM_pos)) x) =
        ∑ j : Fin N, edgeCrossInt (aBase j) (bBase j) x
      rw [← eSub.sum_comp, Fintype.sum_sigma]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hInner :
          (∑ m : Fin (tsLen j),
            edgeCrossInt (Q_sub[(eSub ⟨j, m⟩).val]'(eSub ⟨j, m⟩).isLt)
              (Q_sub[((eSub ⟨j, m⟩).val + 1) % M]'(Nat.mod_lt _ hM_pos)) x) =
          (∑ m : Fin (tsLen j),
            edgeCrossInt (γ_seg (aBase j) (bBase j) (tLoP j m))
              (γ_seg (aBase j) (bBase j) (tHiP j m)) x) := by
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [hSubGet (eSub ⟨j, m⟩), hSubSuccGet (eSub ⟨j, m⟩), hBlkE, hLoE, hHiE]
      rw [hInner]
      exact hTeleZero (aBase j) (bBase j) x (tsOf j) (hAlphas (tsOf j) (hTsMem j))
    
    have hSubSimple : IsSimplePoly2D Q_sub := by
      refine ⟨hSub3, ?_, ?_, ?_⟩
      · 
        intro r
        change Q_sub[r.val]'r.isLt ≠ Q_sub[(r.val + 1) % M]'(Nat.mod_lt _ hM_pos)
        rw [hSubGet r, hSubSuccGet r]
        intro hEq
        have htEq := hGammaInj (hBaseNe (blk r)) hEq
        exact absurd htEq (ne_of_lt (hLoLtHi r))
      · 
        intro r p hp
        let rn : Fin M := ⟨(r.val + 1) % M, Nat.mod_lt _ hM_pos⟩
        have hr2_mod : ((rn.val + 1) % M) = (r.val + 2) % M := by
          dsimp only [rn]
          rw [Nat.mod_add_mod]
        have hq2_eq : Q_sub[(r.val + 2) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) =
            Q_sub[(rn.val + 1) % M]'(Nat.mod_lt _ hM_pos) :=
          hGetEq Q_sub _ _ hr2_mod.symm
        rcases hp with ⟨hp1, hp2⟩
        change p ∈ segment ℝ (Q_sub[r.val]'r.isLt) (Q_sub[rn.val]'rn.isLt) at hp1
        rw [hq2_eq] at hp2
        change p ∈ segment ℝ (Q_sub[rn.val]'rn.isLt)
          (Q_sub[(rn.val + 1) % M]'(Nat.mod_lt _ hM_pos)) at hp2
        change p = Q_sub[rn.val]'rn.isLt
        rcases lt_or_eq_of_le (hHiLe1 r) with hlt1 | heq1
        · obtain ⟨hblk_rn, hlo_rn⟩ := (hNext r).1 hlt1
          rw [hSubGet r, hSubSuccGet r,
            hSegImg _ _ (le_of_lt (hLoLtHi r))] at hp1
          rw [hSubGet rn, hSubSuccGet rn,
            hSegImg _ _ (le_of_lt (hLoLtHi rn))] at hp2
          rw [hblk_rn, hlo_rn] at hp2
          obtain ⟨s₁, ⟨_, hs₁_hi⟩, rfl⟩ := hp1
          obtain ⟨s₂, ⟨hs₂_lo, _⟩, hs₂_eq⟩ := hp2
          have hs_eq : s₂ = s₁ := hGammaInj (hBaseNe (blk r)) hs₂_eq
          have hs1_val : s₁ = tHi r := by linarith
          rw [hSubSuccGet r, hs1_val]
        · let j := blk r
          let jn : Fin N := ⟨(j.val + 1) % N, Nat.mod_lt _ hN_pos⟩
          have hrn_entry : rn = entry jn := (hNext r).2.1 heq1
          have hblk_rn : blk rn = jn := by rw [hrn_entry]; exact (hEntry jn).1
          rw [hSubGet r, hSubSuccGet r] at hp1
          rw [hSubGet rn, hSubSuccGet rn, hblk_rn] at hp2
          have hp_b1 : p ∈ segment ℝ (aBase j) (bBase j) :=
            hSegSub _ _ (hLoNonneg r) (le_of_lt (hLoLtHi r)) (hHiLe1 r) hp1
          have hp_b2 : p ∈ segment ℝ (aBase jn) (bBase jn) :=
            hSegSub _ _ (hLoNonneg rn) (le_of_lt (hLoLtHi rn)) (hHiLe1 rn) hp2
          have hb_jn : bBase jn = Q_base[(j.val + 2) % N]'(Nat.mod_lt _ hN_pos) := by
            dsimp only [bBase, jn]
            exact hGetEq Q_base _ _ (by rw [Nat.mod_add_mod])
          rw [hb_jn] at hp_b2
          have hp_eq : p = bBase j := hBaseAdj j ⟨hp_b1, hp_b2⟩
          rw [hSubSuccGet r, heq1, hGamma1]
          exact hp_eq
      · 
        have hAdjBaseDisj : ∀ (u₁ u₂ : Fin M) (p : ℝ × ℝ),
            (u₁.val + 1) % M ≠ u₂.val →
            ((blk u₁).val + 1) % N = (blk u₂).val →
            p ∈ segment ℝ (Q_sub[u₁.val]'u₁.isLt)
              (Q_sub[(u₁.val + 1) % M]'(Nat.mod_lt _ hM_pos)) →
            p ∈ segment ℝ (Q_sub[u₂.val]'u₂.isLt)
              (Q_sub[(u₂.val + 1) % M]'(Nat.mod_lt _ hM_pos)) →
            False := by
          intro u₁ u₂ p hn_u hj_adj hp1 hp2
          let j₁ := blk u₁
          let j₂ := blk u₂
          rw [hSubGet u₁, hSubSuccGet u₁] at hp1
          rw [hSubGet u₂, hSubSuccGet u₂] at hp2
          have hp_b1 : p ∈ segment ℝ (aBase j₁) (bBase j₁) :=
            hSegSub _ _ (hLoNonneg u₁) (le_of_lt (hLoLtHi u₁)) (hHiLe1 u₁) hp1
          have hp_b2 : p ∈ segment ℝ (aBase j₂) (bBase j₂) :=
            hSegSub _ _ (hLoNonneg u₂) (le_of_lt (hLoLtHi u₂)) (hHiLe1 u₂) hp2
          have ha_j2 : aBase j₂ = bBase j₁ :=
            hGetEq Q_base _ _ hj_adj.symm
          have hb_j2 : bBase j₂ = Q_base[(j₁.val + 2) % N]'(Nat.mod_lt _ hN_pos) := by
            dsimp only [bBase]
            exact hGetEq Q_base _ _ (by rw [← hj_adj, Nat.mod_add_mod])
          have hp_b2' : p ∈ segment ℝ (bBase j₁) (Q_base[(j₁.val + 2) % N]'(Nat.mod_lt _ hN_pos)) := by
            rwa [← ha_j2, ← hb_j2]
          have hp_corner : p = bBase j₁ := hBaseAdj j₁ ⟨hp_b1, hp_b2'⟩
          rw [hSegImg _ _ (le_of_lt (hLoLtHi u₁))] at hp1
          rw [hSegImg _ _ (le_of_lt (hLoLtHi u₂))] at hp2
          obtain ⟨s₁, ⟨_, hs₁_hi⟩, hs₁_eq⟩ := hp1
          obtain ⟨s₂, ⟨hs₂_lo, _⟩, hs₂_eq⟩ := hp2
          have hs1_1 : s₁ = 1 := by
            apply hGammaInj (hBaseNe j₁)
            rw [hs₁_eq, hp_corner, hGamma1]
          have hs2_0 : s₂ = 0 := by
            apply hGammaInj (hBaseNe j₂)
            rw [hs₂_eq, hp_corner, ← ha_j2, hGamma0]
          have hHi_u1 : tHi u₁ = 1 := le_antisymm (hHiLe1 u₁) (by linarith)
          have hLo_u2 : tLo u₂ = 0 := le_antisymm (by linarith) (hLoNonneg u₂)
          have hu2_ent : u₂ = entry j₂ := hEntryInv u₂ hLo_u2
          have hu1_next : (⟨(u₁.val + 1) % M, Nat.mod_lt _ hM_pos⟩ : Fin M) =
              entry ⟨(j₁.val + 1) % N, Nat.mod_lt _ hN_pos⟩ :=
            (hNext u₁).2.1 hHi_u1
          have hj_fin : (⟨(j₁.val + 1) % N, Nat.mod_lt _ hN_pos⟩ : Fin N) = j₂ :=
            Fin.ext hj_adj
          rw [hj_fin, ← hu2_ent] at hu1_next
          exact hn_u (congrArg Fin.val hu1_next)
        intro r₁ r₂ hne hn12 hn21
        rw [Set.disjoint_left]
        intro p hp1 hp2
        let j₁ := blk r₁
        let j₂ := blk r₂
        by_cases hj_eq : j₁ = j₂
        · have hsep := hSep r₁ r₂ hj_eq hne hn12 hn21
          rw [hSubGet r₁, hSubSuccGet r₁, hSegImg _ _ (le_of_lt (hLoLtHi r₁))] at hp1
          rw [hSubGet r₂, hSubSuccGet r₂, hSegImg _ _ (le_of_lt (hLoLtHi r₂))] at hp2
          change blk r₁ = blk r₂ at hj_eq
          rw [← hj_eq] at hp2
          obtain ⟨s₁, ⟨hs₁_lo, hs₁_hi⟩, rfl⟩ := hp1
          obtain ⟨s₂, ⟨hs₂_lo, hs₂_hi⟩, hs₂_eq⟩ := hp2
          have hs_eq : s₂ = s₁ := hGammaInj (hBaseNe (blk r₁)) hs₂_eq
          rcases hsep with h1 | h2 <;> linarith
        · by_cases hj12 : (j₁.val + 1) % N = j₂.val
          · exact hAdjBaseDisj r₁ r₂ p hn12 hj12 hp1 hp2
          · by_cases hj21 : (j₂.val + 1) % N = j₁.val
            · exact hAdjBaseDisj r₂ r₁ p hn21 hj21 hp2 hp1
            · rw [hSubGet r₁, hSubSuccGet r₁] at hp1
              rw [hSubGet r₂, hSubSuccGet r₂] at hp2
              have hp_b1 : p ∈ segment ℝ (aBase j₁) (bBase j₁) :=
                hSegSub _ _ (hLoNonneg r₁) (le_of_lt (hLoLtHi r₁)) (hHiLe1 r₁) hp1
              have hp_b2 : p ∈ segment ℝ (aBase j₂) (bBase j₂) :=
                hSegSub _ _ (hLoNonneg r₂) (le_of_lt (hLoLtHi r₂)) (hHiLe1 r₂) hp2
              have hj_val_ne : j₁.val ≠ j₂.val := fun h => hj_eq (Fin.ext h)
              exact Set.disjoint_left.mp (hBaseDisj j₁ j₂ hj_val_ne hj12 hj21) hp_b1 hp_b2
    
    have hLexConv : ∀ {u v w : ℝ × ℝ} {t : ℝ},
        0 < t → t < 1 → u ≠ v →
        (u = w ∨ LexLt2D u w) →
        (v = w ∨ LexLt2D v w) →
        LexLt2D (γ_seg u v t) w := by
      intro u v w t ht0 ht1 huv hu hv
      have hu_le : u.1 ≤ w.1 ∧ (u.1 = w.1 → u.2 ≤ w.2) := by
        rcases hu with rfl | hlt | ⟨heq, hlt2⟩
        · exact ⟨le_rfl, fun _ => le_rfl⟩
        · exact ⟨le_of_lt hlt, fun h => absurd h (ne_of_lt hlt)⟩
        · exact ⟨le_of_eq heq, fun _ => le_of_lt hlt2⟩
      have hv_le : v.1 ≤ w.1 ∧ (v.1 = w.1 → v.2 ≤ w.2) := by
        rcases hv with rfl | hlt | ⟨heq, hlt2⟩
        · exact ⟨le_rfl, fun _ => le_rfl⟩
        · exact ⟨le_of_lt hlt, fun h => absurd h (ne_of_lt hlt)⟩
        · exact ⟨le_of_eq heq, fun _ => le_of_lt hlt2⟩
      have h1t : 0 < 1 - t := by linarith
      have hfst : (γ_seg u v t).1 = (1 - t) * u.1 + t * v.1 := rfl
      have hsnd : (γ_seg u v t).2 = (1 - t) * u.2 + t * v.2 := rfl
      rcases lt_or_eq_of_le hu_le.1 with hu1_lt | hu1_eq
      · left; rw [hfst]; nlinarith [hv_le.1]
      · rcases lt_or_eq_of_le hv_le.1 with hv1_lt | hv1_eq
        · left; rw [hfst]; nlinarith
        · right
          refine ⟨by rw [hfst, hu1_eq, hv1_eq]; ring, ?_⟩
          have hu2_le := hu_le.2 hu1_eq
          have hv2_le := hv_le.2 hv1_eq
          rcases lt_or_eq_of_le hu2_le with hu2_lt | hu2_eq
          · rw [hsnd]; nlinarith
          · rcases lt_or_eq_of_le hv2_le with hv2_lt | hv2_eq
            · rw [hsnd]; nlinarith
            · exfalso
              apply huv
              ext <;> linarith
    let r₀ : Fin M := entry i₀
    let b₀ : ℝ × ℝ := Q_base[i₀.val]'i₀.isLt
    have hr0_get : Q_sub[r₀.val]'r₀.isLt = b₀ := by
      rw [hSubGet r₀, (hEntry i₀).1, (hEntry i₀).2, hGamma0]
    have hBaseLeLex : ∀ k : Fin N, Q_base[k.val]'k.isLt = b₀ ∨ LexLt2D (Q_base[k.val]'k.isLt) b₀ := by
      intro k
      rcases eq_or_ne k i₀ with rfl | hne
      · exact Or.inl rfl
      · exact Or.inr (hLex k hne)
    have hSubLex : ∀ r : Fin M, r ≠ r₀ →
        LexLt2D (Q_sub[r.val]'r.isLt) (Q_sub[r₀.val]'r₀.isLt) := by
      intro r hr_ne
      rw [hr0_get, hSubGet r]
      by_cases ht0 : tLo r = 0
      · have hr_ent : r = entry (blk r) := hEntryInv r ht0
        have hj_ne : blk r ≠ i₀ := by
          intro hj
          apply hr_ne
          rw [hr_ent, hj]
        rw [ht0, hGamma0]
        exact hLex (blk r) hj_ne
      · have ht_pos : 0 < tLo r := lt_of_le_of_ne (hLoNonneg r) (Ne.symm ht0)
        have ht_lt1 : tLo r < 1 := lt_of_lt_of_le (hLoLtHi r) (hHiLe1 r)
        exact hLexConv ht_pos ht_lt1 (hBaseNe (blk r))
          (hBaseLeLex (blk r))
          (hBaseLeLex ⟨((blk r).val + 1) % N, Nat.mod_lt _ hN_pos⟩)
    let rp_val : ℕ := (r₀.val + M - 1) % M
    let rp : Fin M := ⟨rp_val, Nat.mod_lt _ hM_pos⟩
    let ip_val : ℕ := (i₀.val + N - 1) % N
    let ip : Fin N := ⟨ip_val, Nat.mod_lt _ hN_pos⟩
    let inext_val : ℕ := (i₀.val + 1) % N
    have hrp_succ : (rp.val + 1) % M = r₀.val :=
      hPredSuccMod M (by omega) r₀.isLt
    have hrp_next_fin : (⟨(rp.val + 1) % M, Nat.mod_lt _ hM_pos⟩ : Fin M) = r₀ :=
      Fin.ext hrp_succ
    have hHi_rp : tHi rp = 1 := by
      rcases lt_or_eq_of_le (hHiLe1 rp) with hlt | heq
      · exfalso
        have hlo_eq : tLo (⟨(rp.val + 1) % M, Nat.mod_lt _ hM_pos⟩ : Fin M) = tHi rp :=
          ((hNext rp).1 hlt).2
        rw [hrp_next_fin, (hEntry i₀).2] at hlo_eq
        linarith [hLoNonneg rp, hLoLtHi rp]
      · exact heq
    have hBlk_rp : blk rp = ip := by
      have hent_eq := (hNext rp).2.1 hHi_rp
      rw [hrp_next_fin] at hent_eq
      have hblk_eq : blk r₀ = blk (entry ⟨((blk rp).val + 1) % N, Nat.mod_lt _ hN_pos⟩) :=
        congrArg blk hent_eq
      rw [(hEntry i₀).1, (hEntry _).1] at hblk_eq
      have hmod_eq : ((blk rp).val + 1) % N = i₀.val :=
        (congrArg Fin.val hblk_eq).symm
      apply Fin.ext
      exact hPredFromSuccMod N (by omega) (blk rp).isLt i₀.isLt hmod_eq
    have hb_ip : bBase ip = b₀ := by
      dsimp only [bBase, ip, ip_val, b₀]
      exact hGetEq Q_base _ _ (hPredSuccMod N (by omega) i₀.isLt)
    have hrp_get : Q_sub[rp_val]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r₀.isLt)) =
        γ_seg (Q_base[ip_val]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt))) b₀ (tLo rp) := by
      have hc : Q_sub[rp_val]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r₀.isLt)) = Q_sub[rp.val]'rp.isLt :=
        rfl
      rw [hc, hSubGet rp, hBlk_rp, hb_ip]
    have hrn_get : Q_sub[(r₀.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r₀.isLt)) =
        γ_seg b₀ (Q_base[inext_val]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt))) (tHi r₀) := by
      have hc := hSubSuccGet r₀
      rw [(hEntry i₀).1] at hc
      exact hc
    have hSubDet :
        0 < det2D (Q_sub[r₀.val]'r₀.isLt -
              Q_sub[(r₀.val + M - 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r₀.isLt)))
            (Q_sub[(r₀.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r₀.isLt)) -
              Q_sub[(r₀.val + M - 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r₀.isLt))) := by
      change 0 < det2D (Q_sub[r₀.val]'r₀.isLt -
            Q_sub[rp_val]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r₀.isLt)))
          (Q_sub[(r₀.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r₀.isLt)) -
            Q_sub[rp_val]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r₀.isLt)))
      rw [hr0_get, hrp_get, hrn_get]
      set a₀ := Q_base[ip_val]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt))
      set c₀ := Q_base[inext_val]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt))
      have hα_pos : 0 < 1 - tLo rp := by
        have hlt := hLoLtHi rp
        rw [hHi_rp] at hlt
        linarith
      have hβ_pos : 0 < tHi r₀ := by
        have hlt := hLoLtHi r₀
        rw [(hEntry i₀).2] at hlt
        exact hlt
      have hAlg :
          det2D (b₀ - γ_seg a₀ b₀ (tLo rp))
                (γ_seg b₀ c₀ (tHi r₀) - γ_seg a₀ b₀ (tLo rp)) =
          (1 - tLo rp) * (tHi r₀) * det2D (b₀ - a₀) (c₀ - a₀) := by
        dsimp only [det2D, γ_seg]
        simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [hAlg]
      exact mul_pos (mul_pos hα_pos hβ_pos) hDet
    exact ⟨⟨hSubSimple, r₀, hSubLex, hSubDet⟩, hSubLen, hEdgeEq, hWRayEq⟩
  · 
    intro Q u hu hPos
    obtain ⟨⟨hN3, hNe, hAdj, hDisj⟩, i₀, hLex, hDet⟩ := hPos
    let N : ℕ := Q.length
    have hN_pos : 0 < N := by dsimp [N]; omega
    let Q' : List (ℝ × ℝ) := rotList2D Q u
    have hLenRot : Q'.length = N := by
      dsimp only [Q', rotList2D, N]
      rw [List.length_append, List.length_drop, List.length_take]
      omega
    have hGetRot : ∀ (k : ℕ) (hk : k < Q'.length),
        Q'[k]'hk = Q[(u + k) % N]'(Nat.mod_lt _ hN_pos) := by
      intro k hk
      have hkN : k < N := by rw [← hLenRot]; exact hk
      have hk_app : k < (Q.drop u ++ Q.take u).length := hk
      change (Q.drop u ++ Q.take u)[k]'hk_app = Q[(u + k) % N]'(Nat.mod_lt _ hN_pos)
      by_cases hlt : k < (Q.drop u).length
      · rw [List.getElem_append_left hlt, List.getElem_drop]
        have hu_k : u + k < N := by
          rw [List.length_drop] at hlt
          dsimp [N] at *
          omega
        exact hGetEq Q _ _ (Nat.mod_eq_of_lt hu_k).symm
      · have hge : (Q.drop u).length ≤ k := Nat.le_of_not_lt hlt
        rw [List.getElem_append_right hge, List.getElem_take]
        have hdrop_len : (Q.drop u).length = N - u := List.length_drop
        have hsub_lt : k - (N - u) < N := by omega
        have hmod_eq : (u + k) % N = k - (N - u) := by
          have hsum : u + k = (k - (N - u)) + N := by dsimp [N] at *; omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
        exact hGetEq Q _ _ (by rw [hdrop_len, hmod_eq])
    have hShiftMod : ∀ k c : ℕ, (u + (k + c) % N) % N = ((u + k) % N + c) % N := by
      intro k c
      rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
    let φ : Fin N → Fin N := fun k => ⟨(u + k.val) % N, Nat.mod_lt _ hN_pos⟩
    let ψ : Fin N → Fin N := fun j => ⟨(j.val + N - u) % N, Nat.mod_lt _ hN_pos⟩
    have hLeftInv : ∀ k : Fin N, ψ (φ k) = k := by
      intro k
      apply Fin.ext
      dsimp only [φ, ψ]
      by_cases hlt : u + k.val < N
      · rw [Nat.mod_eq_of_lt hlt]
        have hsub : u + k.val + N - u = k.val + N := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
      · have hsum : u + k.val = (u + k.val - N) + N := by omega
        have hrem_lt : u + k.val - N < N := by dsimp [N] at *; omega
        have hmod1 : (u + k.val) % N = u + k.val - N := by
          conv_lhs => rw [hsum]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hrem_lt]
        rw [hmod1]
        have hsub2 : u + k.val - N + N - u = k.val := by omega
        rw [hsub2, Nat.mod_eq_of_lt k.isLt]
    have hRightInv : ∀ j : Fin N, φ (ψ j) = j := by
      intro j
      apply Fin.ext
      dsimp only [φ, ψ]
      by_cases hle : u ≤ j.val
      · have hsum : j.val + N - u = (j.val - u) + N := by omega
        have hrem_lt : j.val - u < N := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hrem_lt]
        have hadd : u + (j.val - u) = j.val := by omega
        rw [hadd, Nat.mod_eq_of_lt j.isLt]
      · have hlt : j.val + N - u < N := by dsimp [N] at *; omega
        rw [Nat.mod_eq_of_lt hlt]
        have hadd : u + (j.val + N - u) = j.val + N := by dsimp [N] at *; omega
        rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    have hPhiInj : Function.Injective φ :=
      Function.LeftInverse.injective hLeftInv
    
    have hRotSimple : IsSimplePoly2D Q' := by
      refine ⟨by rw [hLenRot]; exact hN3, ?_, ?_, ?_⟩
      · intro i
        let iN : Fin N := ⟨i.val, by rw [← hLenRot]; exact i.isLt⟩
        rw [hGetRot i.val i.isLt, hGetRot ((i.val + 1) % Q'.length) _]
        have hidx1 : (u + (i.val + 1) % Q'.length) % N = ((φ iN).val + 1) % N := by
          change (u + (iN.val + 1) % Q'.length) % N = ((φ iN).val + 1) % N
          rw [hLenRot]
          exact hShiftMod iN.val 1
        rw [hGetEq Q _ _ hidx1]
        exact hNe (φ iN)
      · intro i
        let iN : Fin N := ⟨i.val, by rw [← hLenRot]; exact i.isLt⟩
        rw [hGetRot i.val i.isLt,
            hGetRot ((i.val + 1) % Q'.length) _,
            hGetRot ((i.val + 2) % Q'.length) _]
        have hidx1 : (u + (i.val + 1) % Q'.length) % N = ((φ iN).val + 1) % N := by
          change (u + (iN.val + 1) % Q'.length) % N = ((φ iN).val + 1) % N
          rw [hLenRot]; exact hShiftMod iN.val 1
        have hidx2 : (u + (i.val + 2) % Q'.length) % N = ((φ iN).val + 2) % N := by
          change (u + (iN.val + 2) % Q'.length) % N = ((φ iN).val + 2) % N
          rw [hLenRot]; exact hShiftMod iN.val 2
        rw [hGetEq Q _ _ hidx1, hGetEq Q _ _ hidx2]
        exact hAdj (φ iN)
      · intro i j hne hn12 hn21
        let iN : Fin N := ⟨i.val, by rw [← hLenRot]; exact i.isLt⟩
        let jN : Fin N := ⟨j.val, by rw [← hLenRot]; exact j.isLt⟩
        rw [hGetRot i.val i.isLt, hGetRot ((i.val + 1) % Q'.length) _,
            hGetRot j.val j.isLt, hGetRot ((j.val + 1) % Q'.length) _]
        have hi1 : (u + (i.val + 1) % Q'.length) % N = ((φ iN).val + 1) % N := by
          change (u + (iN.val + 1) % Q'.length) % N = ((φ iN).val + 1) % N
          rw [hLenRot]; exact hShiftMod iN.val 1
        have hj1 : (u + (j.val + 1) % Q'.length) % N = ((φ jN).val + 1) % N := by
          change (u + (jN.val + 1) % Q'.length) % N = ((φ jN).val + 1) % N
          rw [hLenRot]; exact hShiftMod jN.val 1
        rw [hGetEq Q _ _ hi1, hGetEq Q _ _ hj1]
        have hne_phi : (φ iN).val ≠ (φ jN).val := by
          intro h
          have heq : iN = jN := hPhiInj (Fin.ext h)
          have hv : iN.val = jN.val := congrArg Fin.val heq
          exact hne hv
        have hn12_phi : ((φ iN).val + 1) % N ≠ (φ jN).val := by
          intro h
          let i1N : Fin N := ⟨(i.val + 1) % N, Nat.mod_lt _ hN_pos⟩
          have hphi_i1 : (φ i1N).val = ((φ iN).val + 1) % N := hShiftMod i.val 1
          have heq : i1N = jN := hPhiInj (Fin.ext (hphi_i1.trans h))
          have hval : (iN.val + 1) % N = jN.val := congrArg Fin.val heq
          have hn12' : (iN.val + 1) % Q'.length ≠ jN.val := hn12
          rw [hLenRot] at hn12'
          exact hn12' hval
        have hn21_phi : ((φ jN).val + 1) % N ≠ (φ iN).val := by
          intro h
          let j1N : Fin N := ⟨(j.val + 1) % N, Nat.mod_lt _ hN_pos⟩
          have hphi_j1 : (φ j1N).val = ((φ jN).val + 1) % N := hShiftMod j.val 1
          have heq : j1N = iN := hPhiInj (Fin.ext (hphi_j1.trans h))
          have hval : (jN.val + 1) % N = iN.val := congrArg Fin.val heq
          have hn21' : (jN.val + 1) % Q'.length ≠ iN.val := hn21
          rw [hLenRot] at hn21'
          exact hn21' hval
        exact hDisj (φ iN) (φ jN) hne_phi hn12_phi hn21_phi
    
    let k0v : ℕ := (ψ i₀).val
    let k₀ : Fin Q'.length := ⟨k0v, by rw [hLenRot]; exact (ψ i₀).isLt⟩
    have hk0_phi : (u + k0v) % N = i₀.val :=
      congrArg Fin.val (hRightInv i₀)
    have hk0_get : Q'[k₀.val]'k₀.isLt = Q[i₀.val]'i₀.isLt := by
      rw [hGetRot k₀.val k₀.isLt]
      exact hGetEq Q _ _ hk0_phi
    refine ⟨hRotSimple, k₀, ?_, ?_⟩
    · intro k hk_ne
      let kN : Fin N := ⟨k.val, by rw [← hLenRot]; exact k.isLt⟩
      have hphi_ne : φ kN ≠ i₀ := by
        intro h
        have hk_eq : kN = ψ i₀ := by rw [← h, hLeftInv]
        have hv : kN.val = k0v := congrArg Fin.val hk_eq
        exact hk_ne (Fin.ext hv)
      rw [hGetRot k.val k.isLt, hk0_get]
      exact hLex (φ kN) hphi_ne
    · dsimp only
      rw [hk0_get,
          hGetRot ((k₀.val + Q'.length - 1) % Q'.length) _,
          hGetRot ((k₀.val + 1) % Q'.length) _]
      have hip_idx : (u + (k₀.val + Q'.length - 1) % Q'.length) % N =
          (i₀.val + N - 1) % N := by
        change (u + (k0v + Q'.length - 1) % Q'.length) % N = (i₀.val + N - 1) % N
        rw [hLenRot]
        have h1 : k0v + N - 1 = k0v + (N - 1) := by omega
        have h2 : i₀.val + N - 1 = i₀.val + (N - 1) := by omega
        rw [h1, hShiftMod k0v (N - 1), hk0_phi, ← h2]
      have hin_idx : (u + (k₀.val + 1) % Q'.length) % N = (i₀.val + 1) % N := by
        change (u + (k0v + 1) % Q'.length) % N = (i₀.val + 1) % N
        rw [hLenRot, hShiftMod k0v 1, hk0_phi]
      rw [hGetEq Q _ _ hip_idx, hGetEq Q _ _ hin_idx]
      exact hDet


theorem zhpew_eulerian_mesh_winding_and_refly_orient : WindingEngineSpec →
    (∀ (Q : List (ℝ × ℝ)) (useRefl : Bool)
       (fan tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      IsSimplePoly2D Q →
      (∀ T ∈ fan, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1)) →
      polyEdgeSet2D Q ⊆ (⋃ T ∈ fan, triHull2D T) →
      (∀ x : ℝ × ℝ,
        ((fan.map (fun T => wRay [T.1, T.2.1, T.2.2] x)).sum) =
          (if useRefl then (-1 : ℤ) else 1) * wRay Q x) →
      PolyTriangulationData (Q.map (zhpewApplyOri useRefl)) 1 tris →
      (⋃ T ∈ fan, triHull2D T) =
        (zhpewApplyOri useRefl) '' (⋃ t ∈ tris, triHull2D t)) ∧
    (∀ (Q_hat : List (ℝ × ℝ))
       (P_list : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      IsSimplePoly2D Q_hat →
      P_list ≠ [] →
      (∀ P ∈ P_list, 0 < det2D (P.2.1 - P.1) (P.2.2 - P.1)) →
      List.Pairwise (fun P₁ P₂ => Disjoint (triInt2D P₁) (triInt2D P₂)) P_list →
      (∀ i : Fin Q_hat.length,
        let a := Q_hat[i.val]'i.isLt
        let c := Q_hat[(i.val + 1) % Q_hat.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
        ∃! idx : Fin P_list.length, zhFlagHasUndirEdge (P_list[idx.val]'idx.isLt) a c) →
      (∀ idx : Fin P_list.length, ∀ x y : ℝ × ℝ,
        x ≠ y →
        zhFlagHasUndirEdge (P_list[idx.val]'idx.isLt) x y →
        (¬ ∃ i : Fin Q_hat.length,
          ({x, y} : Set (ℝ × ℝ)) =
            {Q_hat[i.val]'i.isLt,
             Q_hat[(i.val + 1) % Q_hat.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))}) →
        ∃! idx₂ : Fin P_list.length,
          idx₂ ≠ idx ∧ zhFlagHasUndirEdge (P_list[idx₂.val]'idx₂.isLt) x y) →
      polyEdgeSet2D Q_hat ⊆ (⋃ P ∈ P_list, triHull2D P) ∧
      ∃ useRefl : Bool,
        IsPosOrientedSimplePoly2D (Q_hat.map (zhpewApplyOri useRefl)) ∧
        (∀ x : ℝ × ℝ,
          ((P_list.map (fun P => wRay [P.1, P.2.1, P.2.2] x)).sum) =
            (if useRefl then (-1 : ℤ) else 1) * wRay Q_hat x)) :=
by
  classical
  intro hWind
  have hAntisymm : ∀ a b x : ℝ × ℝ, edgeCrossInt b a x = -edgeCrossInt a b x := hWind.1
  have hTriWind := hWind.2.2.2.2.1

  let dirEdgeOf : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → Fin 3 → (ℝ × ℝ) × (ℝ × ℝ) :=
    fun P e =>
      match e with
      | ⟨0, _⟩ => (P.1, P.2.1)
      | ⟨1, _⟩ => (P.2.1, P.2.2)
      | ⟨_ + 2, _⟩ => (P.2.2, P.1)

  have hDir0 : ∀ P, dirEdgeOf P 0 = (P.1, P.2.1) := fun _ => rfl
  have hDir1 : ∀ P, dirEdgeOf P 1 = (P.2.1, P.2.2) := fun _ => rfl
  have hDir2 : ∀ P, dirEdgeOf P 2 = (P.2.2, P.1) := fun _ => rfl

  have hGetEq : ∀ (L : List (ℝ × ℝ)) (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    intro L a b ha hb hab
    subst hab
    rfl

  have hwRay3 : ∀ (a b c x : ℝ × ℝ),
      wRay [a, b, c] x = edgeCrossInt a b x + edgeCrossInt b c x + edgeCrossInt c a x := by
    intro a b c x
    unfold wRay
    rw [← Fin.sum_univ_def]
    change ∑ i : Fin 3,
      edgeCrossInt ([a, b, c][i.val]'i.isLt)
        ([a, b, c][(i.val + 1) % 3]'(Nat.mod_lt _ (by decide))) x = _
    rw [Fin.sum_univ_three]
    rfl

  have hDoubletonEq : ∀ {a b c d : ℝ × ℝ}, a ≠ b →
      ({a, b} : Set (ℝ × ℝ)) = {c, d} → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
    intro a b c d hab hEq
    have ha : a = c ∨ a = d := by
      have hm : a ∈ ({c, d} : Set (ℝ × ℝ)) := hEq ▸ (by simp)
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hm
    have hb : b = c ∨ b = d := by
      have hm : b ∈ ({c, d} : Set (ℝ × ℝ)) := hEq ▸ (by simp)
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hm
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hab

  have hAvoidLinear : ∀ (y₀ Δ : ℝ), Δ ≠ 0 → ∀ (badY : List ℝ),
      ∃ s_max : ℝ, 0 < s_max ∧
        ∀ s : ℝ, 0 < s → s < s_max → ∀ y ∈ badY, y₀ + s * Δ ≠ y := by
    intro y₀ Δ hΔ badY
    induction badY with
    | nil =>
      refine ⟨1, zero_lt_one, ?_⟩
      intro _ _ _ y hy
      cases hy
    | cons y ys ih =>
      obtain ⟨s₁, hs₁, hys⟩ := ih
      by_cases hy : y = y₀
      · refine ⟨s₁, hs₁, ?_⟩
        intro s hs0 hslt z hz
        rcases List.mem_cons.mp hz with rfl | hmem
        · rw [hy]
          intro hEq
          have hmul : s * Δ = 0 := by linarith
          exact mul_ne_zero (ne_of_gt hs0) hΔ hmul
        · exact hys s hs0 hslt z hmem
      · have hAbsY : 0 < |y - y₀| := abs_pos.mpr (sub_ne_zero.mpr hy)
        have hAbsΔ : 0 < |Δ| := abs_pos.mpr hΔ
        let d : ℝ := |y - y₀| / |Δ|
        have hd : 0 < d := div_pos hAbsY hAbsΔ
        refine ⟨min s₁ d, lt_min hs₁ hd, ?_⟩
        intro s hs0 hslt z hz
        rcases List.mem_cons.mp hz with rfl | hmem
        · intro hEq
          have hdiff : z - y₀ = s * Δ := by linarith
          have habs1 : |z - y₀| = s * |Δ| := by
            rw [hdiff, abs_mul, abs_of_pos hs0]
          have hsltd : s < |z - y₀| / |Δ| := lt_of_lt_of_le hslt (min_le_right _ _)
          have hlt2 : s * |Δ| < |z - y₀| := (lt_div_iff₀ hAbsΔ).mp hsltd
          linarith
        · exact hys s hs0 (lt_of_lt_of_le hslt (min_le_left _ _)) z hmem

  have hPolyInj : ∀ (Q : List (ℝ × ℝ)), IsSimplePoly2D Q →
      ∀ i j : Fin Q.length, i ≠ j → Q[i.val]'i.isLt ≠ Q[j.val]'j.isLt := by
    intro Q hSimp i j hij hEq
    have hM_pos : 0 < Q.length := Nat.zero_lt_of_lt i.isLt
    by_cases h1 : (i.val + 1) % Q.length = j.val
    · have hAdj := hSimp.2.1 i
      have hNext : Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ hM_pos) = Q[j.val]'j.isLt :=
        hGetEq Q _ _ _ _ h1
      exact hAdj (hEq.trans hNext.symm)
    · by_cases h2 : (j.val + 1) % Q.length = i.val
      · have hAdj := hSimp.2.1 j
        have hNext : Q[(j.val + 1) % Q.length]'(Nat.mod_lt _ hM_pos) = Q[i.val]'i.isLt :=
          hGetEq Q _ _ _ _ h2
        exact hAdj (hEq.symm.trans hNext.symm)
      · have hDisj := hSimp.2.2.2 i j (fun hv => hij (Fin.ext hv)) h1 h2
        have hMem1 : Q[i.val]'i.isLt ∈
            segment ℝ (Q[i.val]'i.isLt) (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ hM_pos)) :=
          left_mem_segment ℝ _ _
        have hMem2 : Q[i.val]'i.isLt ∈
            segment ℝ (Q[j.val]'j.isLt) (Q[(j.val + 1) % Q.length]'(Nat.mod_lt _ hM_pos)) := by
          rw [hEq]
          exact left_mem_segment ℝ _ _
        exact Set.disjoint_left.mp hDisj hMem1 hMem2

  have hPredProps : ∀ {M : ℕ}, 3 ≤ M → ∀ j : Fin M,
      let jp : Fin M := ⟨(j.val + M - 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
      jp.val = (if j.val = 0 then M - 1 else j.val - 1) ∧
      jp ≠ j ∧
      (jp.val + 1) % M = j.val ∧
      (jp.val + 2) % M = (j.val + 1) % M ∧
      (∀ k : Fin M, (k.val + 1) % M = j.val → k = jp) := by
    intro M hM3 j
    let jp : Fin M := ⟨(j.val + M - 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
    have hval : jp.val = if j.val = 0 then M - 1 else j.val - 1 := by
      dsimp [jp]
      split_ifs with hj0
      · rw [hj0, zero_add]
        exact Nat.mod_eq_of_lt (by omega)
      · have hrew : j.val + M - 1 = (j.val - 1) + M := by omega
        rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hne : jp ≠ j := by
      intro hEq
      have hv := congrArg Fin.val hEq
      rw [hval] at hv
      split_ifs at hv <;> omega
    have hsucc : (jp.val + 1) % M = j.val := by
      rw [hval]
      split_ifs with hj0
      · rw [show M - 1 + 1 = M by omega, Nat.mod_self, hj0]
      · rw [show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt j.isLt]
    have hsucc2 : (jp.val + 2) % M = (j.val + 1) % M := by
      rw [hval]
      split_ifs with hj0
      · rw [hj0, zero_add, show M - 1 + 2 = 1 + M by omega, Nat.add_mod_right]
      · rw [show j.val - 1 + 2 = j.val + 1 by omega]
    have huniq : ∀ k : Fin M, (k.val + 1) % M = j.val → k = jp := by
      intro k hk
      apply Fin.ext
      rw [hval]
      by_cases hk1 : k.val + 1 < M
      · rw [Nat.mod_eq_of_lt hk1] at hk
        have hj_ne : j.val ≠ 0 := by omega
        simp only [hj_ne, ↓reduceIte]
        omega
      · have hk_eq : k.val + 1 = M := by omega
        rw [hk_eq, Nat.mod_self] at hk
        simp only [hk.symm, ↓reduceIte]
        omega
    exact ⟨hval, hne, hsucc, hsucc2, huniq⟩

  
  
  
  have hOriInv : ∀ (useRefl : Bool) (p : ℝ × ℝ),
      zhpewApplyOri useRefl (zhpewApplyOri useRefl p) = p := by
    intro useRefl p
    cases useRefl <;> simp [zhpewApplyOri]

  have hOriInj : ∀ (useRefl : Bool), Function.Injective (zhpewApplyOri useRefl) :=
    fun useRefl => Function.LeftInverse.injective (hOriInv useRefl)

  have hOriCont : ∀ (useRefl : Bool), Continuous (zhpewApplyOri useRefl) := by
    intro useRefl
    cases useRefl
    · exact continuous_id
    · exact continuous_fst.prodMk continuous_snd.neg

  have hOriImgEqPre : ∀ (useRefl : Bool) (S : Set (ℝ × ℝ)),
      (zhpewApplyOri useRefl) '' S = (zhpewApplyOri useRefl) ⁻¹' S := by
    intro useRefl S
    ext y
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rwa [hOriInv]
    · intro hy
      exact ⟨zhpewApplyOri useRefl y, hy, hOriInv useRefl y⟩

  have hOriMemSeg : ∀ (useRefl : Bool) (a b z : ℝ × ℝ),
      z ∈ segment ℝ (zhpewApplyOri useRefl a) (zhpewApplyOri useRefl b) ↔
        zhpewApplyOri useRefl z ∈ segment ℝ a b := by
    intro useRefl a b z
    have hAff : ∀ θ : ℝ,
        zhpewApplyOri useRefl ((1 - θ) • a + θ • b) =
          (1 - θ) • zhpewApplyOri useRefl a + θ • zhpewApplyOri useRefl b := by
      intro θ
      cases useRefl
      · ext <;> simp [zhpewApplyOri]
      · ext <;> simp [zhpewApplyOri] <;> ring
    rw [segment_eq_image ℝ, segment_eq_image ℝ]
    constructor
    · rintro ⟨θ, hθ, hEq⟩
      dsimp only at hEq
      refine ⟨θ, hθ, ?_⟩
      calc (1 - θ) • a + θ • b
          = zhpewApplyOri useRefl (zhpewApplyOri useRefl ((1 - θ) • a + θ • b)) :=
            (hOriInv useRefl _).symm
        _ = zhpewApplyOri useRefl z := by rw [hAff θ, hEq]
    · rintro ⟨θ, hθ, hEq⟩
      dsimp only at hEq
      refine ⟨θ, hθ, ?_⟩
      calc (1 - θ) • zhpewApplyOri useRefl a + θ • zhpewApplyOri useRefl b
          = zhpewApplyOri useRefl ((1 - θ) • a + θ • b) := (hAff θ).symm
        _ = zhpewApplyOri useRefl (zhpewApplyOri useRefl z) := by rw [hEq]
        _ = z := hOriInv useRefl z

  have hReflSimpAndEdges : ∀ (useRefl : Bool) (Q : List (ℝ × ℝ)),
      IsSimplePoly2D Q →
      IsSimplePoly2D (Q.map (zhpewApplyOri useRefl)) ∧
      polyEdgeSet2D (Q.map (zhpewApplyOri useRefl)) =
        (zhpewApplyOri useRefl) '' polyEdgeSet2D Q := by
    intro useRefl Q hSimp
    let φ := zhpewApplyOri useRefl
    have hLen : (Q.map φ).length = Q.length := List.length_map _
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [hLen]; exact hSimp.1
    · intro i
      have hi : i.val < Q.length := by simpa [hLen] using i.isLt
      have hM_pos : 0 < Q.length := Nat.zero_lt_of_lt hi
      have hGet1 : (Q.map φ)[i.val]'i.isLt = φ (Q[i.val]'hi) := List.getElem_map _
      have hGet2 : (Q.map φ)[(i.val + 1) % (Q.map φ).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          φ (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ hM_pos)) := by
        simp [hLen]
      rw [hGet1, hGet2]
      intro hEq
      exact hSimp.2.1 ⟨i.val, hi⟩ (hOriInj useRefl hEq)
    · intro i z hz
      have hi : i.val < Q.length := by simpa [hLen] using i.isLt
      have hM_pos : 0 < Q.length := Nat.zero_lt_of_lt hi
      have hGet0 : (Q.map φ)[i.val]'i.isLt = φ (Q[i.val]'hi) := List.getElem_map _
      have hGet1 : (Q.map φ)[(i.val + 1) % (Q.map φ).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          φ (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ hM_pos)) := by simp [hLen]
      have hGet2 : (Q.map φ)[(i.val + 2) % (Q.map φ).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          φ (Q[(i.val + 2) % Q.length]'(Nat.mod_lt _ hM_pos)) := by simp [hLen]
      rw [hGet0, hGet1, hGet2] at hz
      rw [hGet1, Set.mem_singleton_iff]
      have hz1 : φ z ∈ segment ℝ (Q[i.val]'hi)
          (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ hM_pos)) :=
        (hOriMemSeg useRefl _ _ z).mp hz.1
      have hz2 : φ z ∈ segment ℝ (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ hM_pos))
          (Q[(i.val + 2) % Q.length]'(Nat.mod_lt _ hM_pos)) :=
        (hOriMemSeg useRefl _ _ z).mp hz.2
      have hMem := hSimp.2.2.1 ⟨i.val, hi⟩ ⟨hz1, hz2⟩
      rw [Set.mem_singleton_iff] at hMem
      calc z = φ (φ z) := (hOriInv useRefl z).symm
        _ = φ (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ hM_pos)) := by rw [hMem]
    · intro i j hij h1 h2
      have hi : i.val < Q.length := by simpa [hLen] using i.isLt
      have hj : j.val < Q.length := by simpa [hLen] using j.isLt
      have hM_pos : 0 < Q.length := Nat.zero_lt_of_lt hi
      rw [Set.disjoint_left]
      intro z hz1 hz2
      have hGi0 : (Q.map φ)[i.val]'i.isLt = φ (Q[i.val]'hi) := List.getElem_map _
      have hGi1 : (Q.map φ)[(i.val + 1) % (Q.map φ).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          φ (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ hM_pos)) := by simp [hLen]
      have hGj0 : (Q.map φ)[j.val]'j.isLt = φ (Q[j.val]'hj) := List.getElem_map _
      have hGj1 : (Q.map φ)[(j.val + 1) % (Q.map φ).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
          φ (Q[(j.val + 1) % Q.length]'(Nat.mod_lt _ hM_pos)) := by simp [hLen]
      rw [hGi0, hGi1] at hz1
      rw [hGj0, hGj1] at hz2
      have hDisj := hSimp.2.2.2 ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
        (by simpa [hLen] using h1) (by simpa [hLen] using h2)
      exact Set.disjoint_left.mp hDisj
        ((hOriMemSeg useRefl _ _ z).mp hz1) ((hOriMemSeg useRefl _ _ z).mp hz2)
    · rw [hOriImgEqPre]
      ext z
      simp only [polyEdgeSet2D, Set.mem_iUnion, Set.mem_preimage]
      constructor
      · rintro ⟨i, hz⟩
        have hi : i.val < Q.length := by simpa [hLen] using i.isLt
        have hM_pos : 0 < Q.length := Nat.zero_lt_of_lt hi
        have hGi0 : (Q.map φ)[i.val]'i.isLt = φ (Q[i.val]'hi) := List.getElem_map _
        have hGi1 : (Q.map φ)[(i.val + 1) % (Q.map φ).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
            φ (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ hM_pos)) := by simp [hLen]
        rw [hGi0, hGi1] at hz
        exact ⟨⟨i.val, hi⟩, (hOriMemSeg useRefl _ _ z).mp hz⟩
      · rintro ⟨i, hz⟩
        have hi' : i.val < (Q.map φ).length := by simp [hLen]
        have hM_pos : 0 < Q.length := Nat.zero_lt_of_lt i.isLt
        refine ⟨⟨i.val, hi'⟩, ?_⟩
        have hGi0 : (Q.map φ)[i.val]'hi' = φ (Q[i.val]'i.isLt) := List.getElem_map _
        have hGi1 : (Q.map φ)[(i.val + 1) % (Q.map φ).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi')) =
            φ (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ hM_pos)) := by simp [hLen]
        rw [hGi0, hGi1]
        exact (hOriMemSeg useRefl _ _ z).mpr hz

  have hEdgeCrossReflUp : ∀ (a b x : ℝ × ℝ), a.2 < x.2 → x.2 < b.2 →
      edgeCrossInt (a.1, -a.2) (b.1, -b.2) (x.1, -x.2) = -edgeCrossInt a b x := by
    intro a b x hax hxb
    have hPoly : (x.1 - b.1) * (-a.2 - -b.2) - (a.1 - b.1) * (-x.2 - -b.2) =
        (x.1 - a.1) * (b.2 - a.2) - (b.1 - a.1) * (x.2 - a.2) := by ring
    have hCond1 : a.2 ≤ x.2 ∧ x.2 < b.2 := ⟨le_of_lt hax, hxb⟩
    have hNot1' : ¬ (-a.2 ≤ -x.2 ∧ -x.2 < -b.2) := by
      intro h; linarith [h.2]
    have hCond2' : -b.2 ≤ -x.2 ∧ -x.2 < -a.2 := ⟨by linarith, by linarith⟩
    unfold edgeCrossInt
    simp only [hCond1, hNot1', hCond2', and_self, ↓reduceIte]
    by_cases hIn : (x.1 - a.1) * (b.2 - a.2) < (b.1 - a.1) * (x.2 - a.2)
    · have hIn' : (x.1 - b.1) * (-a.2 - -b.2) < (a.1 - b.1) * (-x.2 - -b.2) := by linarith
      simp only [hIn', hIn, ↓reduceIte]
    · have hIn' : ¬ ((x.1 - b.1) * (-a.2 - -b.2) < (a.1 - b.1) * (-x.2 - -b.2)) := by
        intro h; exact hIn (by linarith)
      simp only [hIn', hIn, ↓reduceIte, neg_zero]

  have hEdgeCrossReflGeneric : ∀ (a b x : ℝ × ℝ), x.2 ≠ a.2 → x.2 ≠ b.2 →
      edgeCrossInt (a.1, -a.2) (b.1, -b.2) (x.1, -x.2) = -edgeCrossInt a b x := by
    intro a b x hxa hxb
    by_cases hUp : a.2 < x.2 ∧ x.2 < b.2
    · exact hEdgeCrossReflUp a b x hUp.1 hUp.2
    · by_cases hDn : b.2 < x.2 ∧ x.2 < a.2
      · calc edgeCrossInt (a.1, -a.2) (b.1, -b.2) (x.1, -x.2)
            = -edgeCrossInt (b.1, -b.2) (a.1, -a.2) (x.1, -x.2) := hAntisymm _ _ _
          _ = -(-edgeCrossInt b a x) := by rw [hEdgeCrossReflUp b a x hDn.1 hDn.2]
          _ = edgeCrossInt b a x := neg_neg _
          _ = -edgeCrossInt a b x := hAntisymm a b x
      · have hn1 : ¬ (a.2 ≤ x.2 ∧ x.2 < b.2) := by
          rintro ⟨h1, h2⟩
          exact hUp ⟨lt_of_le_of_ne h1 hxa.symm, h2⟩
        have hn2 : ¬ (b.2 ≤ x.2 ∧ x.2 < a.2) := by
          rintro ⟨h1, h2⟩
          exact hDn ⟨lt_of_le_of_ne h1 hxb.symm, h2⟩
        have hn1' : ¬ (-a.2 ≤ -x.2 ∧ -x.2 < -b.2) := by
          rintro ⟨h1, h2⟩
          have hx_le_a : x.2 ≤ a.2 := by linarith
          exact hDn ⟨by linarith, lt_of_le_of_ne hx_le_a hxa⟩
        have hn2' : ¬ (-b.2 ≤ -x.2 ∧ -x.2 < -a.2) := by
          rintro ⟨h1, h2⟩
          have hx_le_b : x.2 ≤ b.2 := by linarith
          exact hUp ⟨by linarith, lt_of_le_of_ne hx_le_b hxb⟩
        unfold edgeCrossInt
        simp only [hn1', hn2', hn1, hn2, ↓reduceIte, neg_zero]

  have hReflWRayGeneric : ∀ (useRefl : Bool) (Q : List (ℝ × ℝ)) (x : ℝ × ℝ),
      (∀ q ∈ Q, x.2 ≠ q.2) →
      wRay (Q.map (zhpewApplyOri useRefl)) (zhpewApplyOri useRefl x) =
        (if useRefl then (-1 : ℤ) else 1) * wRay Q x := by
    intro useRefl Q x hx
    cases useRefl
    · have hId : zhpewApplyOri false = id := by funext p; rfl
      simp [hId]
    · have hLen : (Q.map (zhpewApplyOri true)).length = Q.length := List.length_map _
      unfold wRay
      rw [← Fin.sum_univ_def, ← Fin.sum_univ_def]
      rw [← Equiv.sum_comp (finCongr hLen.symm)]
      simp only [↓reduceIte, neg_one_mul]
      have hTerm : ∀ i : Fin Q.length,
          edgeCrossInt
            ((Q.map (zhpewApplyOri true))[((finCongr hLen.symm) i).val]'
              ((finCongr hLen.symm) i).isLt)
            ((Q.map (zhpewApplyOri true))[(((finCongr hLen.symm) i).val + 1) %
              (Q.map (zhpewApplyOri true)).length]'
              (Nat.mod_lt _ (Nat.zero_lt_of_lt ((finCongr hLen.symm) i).isLt)))
            (zhpewApplyOri true x) =
          -edgeCrossInt (Q[i.val]'i.isLt)
            (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) x := by
        intro i
        have hM_pos : 0 < Q.length := Nat.zero_lt_of_lt i.isLt
        let a := Q[i.val]'i.isLt
        let b := Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ hM_pos)
        have h1 : (Q.map (zhpewApplyOri true))[((finCongr hLen.symm) i).val]'
              ((finCongr hLen.symm) i).isLt = (a.1, -a.2) := by
          simp [a, zhpewApplyOri]
        have h2 : (Q.map (zhpewApplyOri true))[(((finCongr hLen.symm) i).val + 1) %
              (Q.map (zhpewApplyOri true)).length]'
              (Nat.mod_lt _ (Nat.zero_lt_of_lt ((finCongr hLen.symm) i).isLt)) =
            (b.1, -b.2) := by
          simp [b, zhpewApplyOri, hLen]
        have hφx : zhpewApplyOri true x = (x.1, -x.2) := rfl
        rw [h1, h2, hφx]
        exact hEdgeCrossReflGeneric a b x
          (hx a (List.getElem_mem _)) (hx b (List.getElem_mem _))
      rw [Finset.sum_congr rfl (fun i _ => hTerm i), Finset.sum_neg_distrib]

  
  
  
  have hBarySum : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (x : ℝ × ℝ),
      pcr_bary0 T x + pcr_bary1 T x + pcr_bary2 T x = 1 := by
    intro T x
    unfold pcr_bary0
    ring

  have hBaryRecon : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      det2D (T.2.1 - T.1) (T.2.2 - T.1) ≠ 0 →
      ∀ x : ℝ × ℝ,
        pcr_bary0 T x • T.1 + pcr_bary1 T x • T.2.1 + pcr_bary2 T x • T.2.2 = x := by
    intro T hD x
    let u := T.2.1 - T.1
    let w := T.2.2 - T.1
    let z := x - T.1
    let D := det2D u w
    have hD' : D ≠ 0 := hD
    have hLin : pcr_bary0 T x • T.1 + pcr_bary1 T x • T.2.1 + pcr_bary2 T x • T.2.2 =
        T.1 + pcr_bary1 T x • u + pcr_bary2 T x • w := by
      unfold pcr_bary0
      ext <;> simp [u, w] <;> ring
    rw [hLin]
    have hc1 : det2D z w * u.1 + det2D u z * w.1 = z.1 * D := by
      simp [D, det2D]; ring
    have hc2 : det2D z w * u.2 + det2D u z * w.2 = z.2 * D := by
      simp [D, det2D]; ring
    ext
    · change T.1.1 + (det2D z w / D) * u.1 + (det2D u z / D) * w.1 = x.1
      have hdiv : (det2D z w / D) * u.1 + (det2D u z / D) * w.1 =
          (det2D z w * u.1 + det2D u z * w.1) / D := by ring
      rw [add_assoc, hdiv, hc1, mul_div_cancel_right₀ _ hD']
      simp [z]
    · change T.1.2 + (det2D z w / D) * u.2 + (det2D u z / D) * w.2 = x.2
      have hdiv : (det2D z w / D) * u.2 + (det2D u z / D) * w.2 =
          (det2D z w * u.2 + det2D u z * w.2) / D := by ring
      rw [add_assoc, hdiv, hc2, mul_div_cancel_right₀ _ hD']
      simp [z]

  have hBaryUniq : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      det2D (T.2.1 - T.1) (T.2.2 - T.1) ≠ 0 →
      ∀ (α β γ : ℝ) (x : ℝ × ℝ), α + β + γ = 1 →
        α • T.1 + β • T.2.1 + γ • T.2.2 = x →
        pcr_bary0 T x = α ∧ pcr_bary1 T x = β ∧ pcr_bary2 T x = γ := by
    intro T hD α β γ x hsum hx
    let u := T.2.1 - T.1
    let w := T.2.2 - T.1
    let D := det2D u w
    have hD' : D ≠ 0 := hD
    have hα : α = 1 - β - γ := by linarith
    have hDiff : x - T.1 = β • u + γ • w := by
      rw [← hx, hα]
      ext <;> simp [u, w] <;> ring
    have hb1 : pcr_bary1 T x = β := by
      unfold pcr_bary1
      rw [hDiff]
      change det2D (β • u + γ • w) w / D = β
      have hd1 : det2D (β • u + γ • w) w = β * D := by
        simp [D, det2D]; ring
      rw [hd1, mul_div_cancel_right₀ _ hD']
    have hb2 : pcr_bary2 T x = γ := by
      unfold pcr_bary2
      rw [hDiff]
      change det2D u (β • u + γ • w) / D = γ
      have hd2 : det2D u (β • u + γ • w) = γ * D := by
        simp [D, det2D]; ring
      rw [hd2, mul_div_cancel_right₀ _ hD']
    refine ⟨?_, hb1, hb2⟩
    unfold pcr_bary0
    rw [hb1, hb2, hα]

  have hBaryAff : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      det2D (T.2.1 - T.1) (T.2.2 - T.1) ≠ 0 →
      ∀ (p q : ℝ × ℝ) (s t : ℝ), s + t = 1 →
        pcr_bary0 T (s • p + t • q) = s * pcr_bary0 T p + t * pcr_bary0 T q ∧
        pcr_bary1 T (s • p + t • q) = s * pcr_bary1 T p + t * pcr_bary1 T q ∧
        pcr_bary2 T (s • p + t • q) = s * pcr_bary2 T p + t * pcr_bary2 T q := by
    intro T hD p q s t hst
    have hp := hBaryRecon T hD p
    have hq := hBaryRecon T hD q
    have hsp := hBarySum T p
    have hsq := hBarySum T q
    have hsum_st :
        (s * pcr_bary0 T p + t * pcr_bary0 T q) +
          (s * pcr_bary1 T p + t * pcr_bary1 T q) +
          (s * pcr_bary2 T p + t * pcr_bary2 T q) = 1 := by
      calc (s * pcr_bary0 T p + t * pcr_bary0 T q) +
            (s * pcr_bary1 T p + t * pcr_bary1 T q) +
            (s * pcr_bary2 T p + t * pcr_bary2 T q)
          = s * (pcr_bary0 T p + pcr_bary1 T p + pcr_bary2 T p) +
            t * (pcr_bary0 T q + pcr_bary1 T q + pcr_bary2 T q) := by ring
        _ = s * 1 + t * 1 := by rw [hsp, hsq]
        _ = 1 := by linarith
    refine hBaryUniq T hD
      (s * pcr_bary0 T p + t * pcr_bary0 T q)
      (s * pcr_bary1 T p + t * pcr_bary1 T q)
      (s * pcr_bary2 T p + t * pcr_bary2 T q)
      (s • p + t • q) hsum_st ?_
    calc (s * pcr_bary0 T p + t * pcr_bary0 T q) • T.1 +
          (s * pcr_bary1 T p + t * pcr_bary1 T q) • T.2.1 +
          (s * pcr_bary2 T p + t * pcr_bary2 T q) • T.2.2
        = s • (pcr_bary0 T p • T.1 + pcr_bary1 T p • T.2.1 + pcr_bary2 T p • T.2.2) +
          t • (pcr_bary0 T q • T.1 + pcr_bary1 T q • T.2.1 + pcr_bary2 T q • T.2.2) := by
          ext <;> simp <;> ring
      _ = s • p + t • q := by rw [hp, hq]

  have hThreeComb : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (α β γ : ℝ),
      0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      α • T.1 + β • T.2.1 + γ • T.2.2 ∈ triHull2D T := by
    intro T α β γ hα hβ hγ hsum
    have hV1 : T.1 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
    have hV2 : T.2.1 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
    have hV3 : T.2.2 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
    have hConv : Convex ℝ (triHull2D T) := convex_convexHull ℝ _
    rcases eq_or_lt_of_le (add_nonneg hβ hγ) with hbg0 | hbg_pos
    · have hβ0 : β = 0 := by linarith
      have hγ0 : γ = 0 := by linarith
      have hα1 : α = 1 := by linarith
      rw [hα1, hβ0, hγ0]
      simpa using hV1
    · have hne : β + γ ≠ 0 := ne_of_gt hbg_pos
      let q : ℝ × ℝ := (β / (β + γ)) • T.2.1 + (γ / (β + γ)) • T.2.2
      have hq : q ∈ triHull2D T :=
        hConv hV2 hV3 (div_nonneg hβ (le_of_lt hbg_pos))
          (div_nonneg hγ (le_of_lt hbg_pos)) (by field_simp [hne])
      have hcomb : α • T.1 + (β + γ) • q ∈ triHull2D T :=
        hConv hV1 hq hα (le_of_lt hbg_pos) (by linarith)
      have hexp : α • T.1 + (β + γ) • q = α • T.1 + β • T.2.1 + γ • T.2.2 := by
        dsimp [q]
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hne,
          mul_div_cancel₀ _ hne, add_assoc]
      rwa [hexp] at hcomb

  have hTriHullBary : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      det2D (T.2.1 - T.1) (T.2.2 - T.1) ≠ 0 →
      ∀ x : ℝ × ℝ,
        x ∈ triHull2D T ↔ 0 ≤ pcr_bary0 T x ∧ 0 ≤ pcr_bary1 T x ∧ 0 ≤ pcr_bary2 T x := by
    intro T hD x
    constructor
    · intro hx
      let S : Set (ℝ × ℝ) :=
        {z | 0 ≤ pcr_bary0 T z ∧ 0 ≤ pcr_bary1 T z ∧ 0 ≤ pcr_bary2 T z}
      have hSub : ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) ⊆ S := by
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl
        · obtain ⟨h0, h1, h2⟩ := hBaryUniq T hD 1 0 0 T.1 (by ring) (by simp)
          exact ⟨by linarith, by linarith, by linarith⟩
        · obtain ⟨h0, h1, h2⟩ := hBaryUniq T hD 0 1 0 T.2.1 (by ring) (by simp)
          exact ⟨by linarith, by linarith, by linarith⟩
        · obtain ⟨h0, h1, h2⟩ := hBaryUniq T hD 0 0 1 T.2.2 (by ring) (by simp)
          exact ⟨by linarith, by linarith, by linarith⟩
      have hConvS : Convex ℝ S := by
        intro p hp q hq s t hs ht hst
        obtain ⟨ha0, ha1, ha2⟩ := hBaryAff T hD p q s t hst
        exact ⟨by rw [ha0]; nlinarith [hp.1, hq.1],
               by rw [ha1]; nlinarith [hp.2.1, hq.2.1],
               by rw [ha2]; nlinarith [hp.2.2, hq.2.2]⟩
      exact convexHull_min hSub hConvS hx
    · rintro ⟨h0, h1, h2⟩
      rw [← hBaryRecon T hD x]
      exact hThreeComb T _ _ _ h0 h1 h2 (hBarySum T x)

  have hTriIntBary : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      det2D (T.2.1 - T.1) (T.2.2 - T.1) ≠ 0 →
      ∀ x : ℝ × ℝ,
        x ∈ triInt2D T ↔ 0 < pcr_bary0 T x ∧ 0 < pcr_bary1 T x ∧ 0 < pcr_bary2 T x := by
    intro T hD x
    unfold triInt2D triEdges2D
    rw [Set.mem_sdiff, hTriHullBary T hD x]
    constructor
    · rintro ⟨⟨h0, h1, h2⟩, hne⟩
      have hsum := hBarySum T x
      have hrec := hBaryRecon T hD x
      refine ⟨?_, ?_, ?_⟩
      · rcases eq_or_lt_of_le h0 with hb0 | hb0_pos
        · exfalso
          apply hne
          left; right
          rw [segment_eq_image ℝ]
          refine ⟨pcr_bary2 T x, ⟨h2, by linarith⟩, ?_⟩
          dsimp only
          have hb1 : 1 - pcr_bary2 T x = pcr_bary1 T x := by linarith
          calc (1 - pcr_bary2 T x) • T.2.1 + pcr_bary2 T x • T.2.2
              = (0 : ℝ) • T.1 + pcr_bary1 T x • T.2.1 + pcr_bary2 T x • T.2.2 := by
                rw [hb1, zero_smul, zero_add]
            _ = pcr_bary0 T x • T.1 + pcr_bary1 T x • T.2.1 + pcr_bary2 T x • T.2.2 := by
                rw [hb0]
            _ = x := hrec
        · exact hb0_pos
      · rcases eq_or_lt_of_le h1 with hb1 | hb1_pos
        · exfalso
          apply hne
          right
          rw [segment_eq_image ℝ]
          refine ⟨pcr_bary0 T x, ⟨h0, by linarith⟩, ?_⟩
          dsimp only
          have hb2 : 1 - pcr_bary0 T x = pcr_bary2 T x := by linarith
          calc (1 - pcr_bary0 T x) • T.2.2 + pcr_bary0 T x • T.1
              = pcr_bary0 T x • T.1 + (0 : ℝ) • T.2.1 + pcr_bary2 T x • T.2.2 := by
                rw [hb2, zero_smul, add_zero, add_comm]
            _ = pcr_bary0 T x • T.1 + pcr_bary1 T x • T.2.1 + pcr_bary2 T x • T.2.2 := by
                rw [hb1]
            _ = x := hrec
        · exact hb1_pos
      · rcases eq_or_lt_of_le h2 with hb2 | hb2_pos
        · exfalso
          apply hne
          left; left
          rw [segment_eq_image ℝ]
          refine ⟨pcr_bary1 T x, ⟨h1, by linarith⟩, ?_⟩
          dsimp only
          have hb0 : 1 - pcr_bary1 T x = pcr_bary0 T x := by linarith
          calc (1 - pcr_bary1 T x) • T.1 + pcr_bary1 T x • T.2.1
              = pcr_bary0 T x • T.1 + pcr_bary1 T x • T.2.1 + (0 : ℝ) • T.2.2 := by
                rw [hb0, zero_smul, add_zero]
            _ = pcr_bary0 T x • T.1 + pcr_bary1 T x • T.2.1 + pcr_bary2 T x • T.2.2 := by
                rw [hb2]
            _ = x := hrec
        · exact hb2_pos
    · rintro ⟨h0, h1, h2⟩
      refine ⟨⟨le_of_lt h0, le_of_lt h1, le_of_lt h2⟩, ?_⟩
      rintro ((hseg12 | hseg23) | hseg31)
      · rw [segment_eq_image ℝ] at hseg12
        rcases hseg12 with ⟨θ, _, hEq⟩
        obtain ⟨_, _, hb2⟩ := hBaryUniq T hD (1 - θ) θ 0 x (by ring) (by simpa using hEq)
        linarith
      · rw [segment_eq_image ℝ] at hseg23
        rcases hseg23 with ⟨θ, _, hEq⟩
        obtain ⟨hb0, _, _⟩ := hBaryUniq T hD 0 (1 - θ) θ x (by ring) (by simpa using hEq)
        linarith
      · rw [segment_eq_image ℝ] at hseg31
        rcases hseg31 with ⟨θ, _, hEq⟩
        obtain ⟨_, hb1, _⟩ := hBaryUniq T hD θ 0 (1 - θ) x (by ring)
          (by simpa [add_comm] using hEq)
        linarith

  have hMemTriInt : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      det2D (T.2.1 - T.1) (T.2.2 - T.1) ≠ 0 →
      ∀ (α β γ : ℝ), 0 < α → 0 < β → 0 < γ → α + β + γ = 1 →
        α • T.1 + β • T.2.1 + γ • T.2.2 ∈ triInt2D T := by
    intro T hD α β γ hα hβ hγ hsum
    rw [hTriIntBary T hD]
    obtain ⟨hb0, hb1, hb2⟩ := hBaryUniq T hD α β γ _ hsum rfl
    rw [hb0, hb1, hb2]
    exact ⟨hα, hβ, hγ⟩

  have hTriTop : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      det2D (T.2.1 - T.1) (T.2.2 - T.1) ≠ 0 →
      IsClosed (triHull2D T) ∧ IsOpen (triInt2D T) ∧ triHull2D T ⊆ closure (triInt2D T) := by
    intro T hD
    have hCont1 : Continuous (pcr_bary1 T) := by
      unfold pcr_bary1 det2D
      exact (((continuous_fst.sub continuous_const).mul continuous_const).sub
        ((continuous_snd.sub continuous_const).mul continuous_const)).div_const _
    have hCont2 : Continuous (pcr_bary2 T) := by
      unfold pcr_bary2 det2D
      exact (((continuous_const.mul (continuous_snd.sub continuous_const))).sub
        (continuous_const.mul (continuous_fst.sub continuous_const))).div_const _
    have hCont0 : Continuous (pcr_bary0 T) :=
      (continuous_const.sub hCont1).sub hCont2
    have hEqHull : triHull2D T =
        {x | 0 ≤ pcr_bary0 T x} ∩ ({x | 0 ≤ pcr_bary1 T x} ∩ {x | 0 ≤ pcr_bary2 T x}) := by
      ext x
      exact hTriHullBary T hD x
    have hEqInt : triInt2D T =
        {x | 0 < pcr_bary0 T x} ∩ ({x | 0 < pcr_bary1 T x} ∩ {x | 0 < pcr_bary2 T x}) := by
      ext x
      exact hTriIntBary T hD x
    refine ⟨?_, ?_, ?_⟩
    · rw [hEqHull]
      exact (isClosed_le continuous_const hCont0).inter
        ((isClosed_le continuous_const hCont1).inter (isClosed_le continuous_const hCont2))
    · rw [hEqInt]
      exact (isOpen_lt continuous_const hCont0).inter
        ((isOpen_lt continuous_const hCont1).inter (isOpen_lt continuous_const hCont2))
    · intro p hp
      obtain ⟨hp0, hp1, hp2⟩ := (hTriHullBary T hD p).mp hp
      rw [Metric.mem_closure_iff]
      intro ε hε
      let cT : ℝ × ℝ := (1 / 3 : ℝ) • T.1 + (1 / 3 : ℝ) • T.2.1 + (1 / 3 : ℝ) • T.2.2
      obtain ⟨hc0, hc1, hc2⟩ := hBaryUniq T hD (1 / 3) (1 / 3) (1 / 3) cT (by ring) rfl
      let K : ℝ := dist p cT + 1
      have hK_pos : 0 < K := by dsimp [K]; linarith [dist_nonneg (x := p) (y := cT)]
      let θ : ℝ := min (1 / 2) (ε / (2 * K))
      have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hε (by linarith))
      have hθ_le : θ ≤ 1 / 2 := min_le_left _ _
      have hθ_ltK : θ ≤ ε / (2 * K) := min_le_right _ _
      let q : ℝ × ℝ := (1 - θ) • p + θ • cT
      obtain ⟨hq0, hq1, hq2⟩ := hBaryAff T hD p cT (1 - θ) θ (by ring)
      have hq_int : q ∈ triInt2D T := by
        rw [hTriIntBary T hD q, hq0, hq1, hq2, hc0, hc1, hc2]
        exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
      have hdist : dist p q < ε := by
        rw [dist_eq_norm]
        have hsub : p - q = θ • (p - cT) := by
          dsimp [q]; ext <;> simp <;> ring
        rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt hθ_pos), ← dist_eq_norm]
        have h2K_pos : 0 < 2 * K := by linarith
        have hmul1 : θ * (2 * K) ≤ ε := (le_div_iff₀ h2K_pos).mp hθ_ltK
        have hd_lt : dist p cT < K := by dsimp [K]; linarith
        nlinarith [dist_nonneg (x := p) (y := cT)]
      exact ⟨q, hq_int, hdist⟩

  have hClosedUnion : ∀ (L : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      (∀ T ∈ L, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1)) →
      IsClosed (⋃ T ∈ L, triHull2D T) := by
    intro L hDetL
    induction L with
    | nil => simp
    | cons T Ts ih =>
      have hEq : (⋃ G ∈ T :: Ts, triHull2D G) = triHull2D T ∪ (⋃ G ∈ Ts, triHull2D G) := by
        ext x; simp
      rw [hEq]
      exact (hTriTop T (ne_of_gt (hDetL T List.mem_cons_self))).1.union
        (ih (fun G hG => hDetL G (List.mem_cons_of_mem T hG)))

  have hOpenGenY : ∀ (U : Set (ℝ × ℝ)), IsOpen U → ∀ p ∈ U, ∀ badY : List ℝ,
      ∃ p' ∈ U, ∀ y ∈ badY, p'.2 ≠ y := by
    intro U hOpenU p hp badY
    obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp hOpenU p hp
    obtain ⟨s_max, hs_max, hAvoid⟩ := hAvoidLinear p.2 1 one_ne_zero badY
    let δ : ℝ := min (r / 2) (s_max / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    have hδ_r : δ < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hδ_s : δ < s_max := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    let p' : ℝ × ℝ := (p.1, p.2 + δ)
    have hp'_mem : p' ∈ U := by
      apply hBall
      rw [Metric.mem_ball, Prod.dist_eq]
      dsimp [p']
      rw [dist_self, Real.dist_eq, show p.2 + δ - p.2 = δ by ring, abs_of_pos hδ_pos,
        max_eq_right (le_of_lt hδ_pos)]
      exact hδ_r
    refine ⟨p', hp'_mem, fun y hy => ?_⟩
    simpa [p'] using hAvoid δ hδ_pos hδ_s y hy

  have hCarrierEq : ∀ (Q : List (ℝ × ℝ)) (useRefl : Bool)
      (fan tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      IsSimplePoly2D Q →
      (∀ T ∈ fan, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1)) →
      polyEdgeSet2D Q ⊆ (⋃ T ∈ fan, triHull2D T) →
      (∀ x : ℝ × ℝ,
        ((fan.map (fun T => wRay [T.1, T.2.1, T.2.2] x)).sum) =
          (if useRefl then (-1 : ℤ) else 1) * wRay Q x) →
      PolyTriangulationData (Q.map (zhpewApplyOri useRefl)) 1 tris →
      (⋃ T ∈ fan, triHull2D T) =
        (zhpewApplyOri useRefl) '' (⋃ t ∈ tris, triHull2D t) := by
    intro Q useRefl fan tris hSimpQ hFanDet hBdrySub hFanWind hPT
    let φ := zhpewApplyOri useRefl
    let F_car : Set (ℝ × ℝ) := ⋃ T ∈ fan, triHull2D T
    let D_tri : Set (ℝ × ℝ) := ⋃ t ∈ tris, triHull2D t
    have hEdgeMap : polyEdgeSet2D (Q.map φ) = φ '' polyEdgeSet2D Q :=
      (hReflSimpAndEdges useRefl Q hSimpQ).2
    have hTrisDet : ∀ t ∈ tris, 0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) := by
      intro t ht
      simpa using (hPT.2.1 t ht).2.2.2
    have hClosedF : IsClosed F_car := hClosedUnion fan hFanDet
    have hClosedD : IsClosed D_tri := hClosedUnion tris hTrisDet
    have hClosedImgD : IsClosed (φ '' D_tri) := by
      rw [hOriImgEqPre]
      exact hClosedD.preimage (hOriCont useRefl)
    have hClosedPreF : IsClosed (φ ⁻¹' F_car) :=
      hClosedF.preimage (hOriCont useRefl)
    apply Set.Subset.antisymm
    · change (⋃ T ∈ fan, triHull2D T) ⊆ φ '' D_tri
      rw [Set.iUnion₂_subset_iff]
      intro T hT
      obtain ⟨_, hOpenIntT, hDenseT⟩ := hTriTop T (ne_of_gt (hFanDet T hT))
      have hIntSub : triInt2D T ⊆ closure (φ '' D_tri) := by
        intro p hp
        rw [Metric.mem_closure_iff]
        intro ε hε
        have hOpenInter : IsOpen (triInt2D T ∩ Metric.ball p ε) :=
          hOpenIntT.inter Metric.isOpen_ball
        have hp_inter : p ∈ triInt2D T ∩ Metric.ball p ε :=
          ⟨hp, Metric.mem_ball_self hε⟩
        obtain ⟨p', ⟨hp'_int, hp'_ball⟩, hp'_gen⟩ :=
          hOpenGenY _ hOpenInter p hp_inter (Q.map Prod.snd)
        have hp'_q : ∀ q ∈ Q, p'.2 ≠ q.2 :=
          fun q hq => hp'_gen q.2 (List.mem_map_of_mem hq)
        have hp'_in : p' ∈ φ '' D_tri := by
          rw [hOriImgEqPre, Set.mem_preimage]
          by_cases hp'_bdry : p' ∈ polyEdgeSet2D Q
          · apply hPT.2.2.2.1
            rw [hEdgeMap]
            exact Set.mem_image_of_mem φ hp'_bdry
          · have hφp'_nbdry : φ p' ∉ polyEdgeSet2D (Q.map φ) := by
              rw [hEdgeMap, hOriImgEqPre, Set.mem_preimage, hOriInv]
              exact hp'_bdry
            have hT_w1 : wRay [T.1, T.2.1, T.2.2] p' = 1 :=
              (hTriWind T.1 T.2.1 T.2.2 1 (Or.inl rfl)
                (by simpa using hFanDet T hT)).2.1 p' hp'_int
            have hListNonneg : ∀ w ∈ fan.map (fun G => wRay [G.1, G.2.1, G.2.2] p'), 0 ≤ w := by
              intro w hw
              rcases List.mem_map.mp hw with ⟨G, hG, rfl⟩
              rcases (hTriWind G.1 G.2.1 G.2.2 1 (Or.inl rfl)
                (by simpa using hFanDet G hG)).2.2 rfl p' with h0 | h1
              · omega
              · omega
            have h1_le_sum : (1 : ℤ) ≤ (fan.map (fun G => wRay [G.1, G.2.1, G.2.2] p')).sum := by
              rw [← hT_w1]
              exact List.single_le_sum hListNonneg _ (List.mem_map_of_mem hT)
            have hw_eq : wRay (Q.map φ) (φ p') =
                (fan.map (fun G => wRay [G.1, G.2.1, G.2.2] p')).sum := by
              dsimp only [φ]
              rw [hReflWRayGeneric useRefl Q p' hp'_q, hFanWind p']
            obtain ⟨hIffD, h01⟩ := hPT.2.2.2.2.1 (φ p') hφp'_nbdry
            have hw1 : wRay (Q.map φ) (φ p') = 1 := by
              dsimp only [φ] at hw_eq h01 ⊢
              rcases h01 with h0 | h1
              · omega
              · exact h1
            exact hIffD.mpr hw1
        exact ⟨p', hp'_in, by simpa [Metric.mem_ball, dist_comm] using hp'_ball⟩
      rw [hClosedImgD.closure_eq] at hIntSub
      exact hDenseT.trans (closure_minimal hIntSub hClosedImgD)
    · rw [Set.image_subset_iff]
      change (⋃ t ∈ tris, triHull2D t) ⊆ φ ⁻¹' F_car
      rw [Set.iUnion₂_subset_iff]
      intro t ht
      obtain ⟨_, hOpenInt_t, hDense_t⟩ := hTriTop t (ne_of_gt (hTrisDet t ht))
      have hIntSub : triInt2D t ⊆ closure (φ ⁻¹' F_car) := by
        intro y hy
        rw [Metric.mem_closure_iff]
        intro ε hε
        have hOpenInter : IsOpen (triInt2D t ∩ Metric.ball y ε) :=
          hOpenInt_t.inter Metric.isOpen_ball
        have hy_inter : y ∈ triInt2D t ∩ Metric.ball y ε :=
          ⟨hy, Metric.mem_ball_self hε⟩
        obtain ⟨y', ⟨hy'_int, hy'_ball⟩, hy'_gen⟩ :=
          hOpenGenY _ hOpenInter y hy_inter ((Q.map φ).map Prod.snd)
        let p' := φ y'
        have hφp' : φ p' = y' := hOriInv useRefl y'
        have hp'_q : ∀ q ∈ Q, p'.2 ≠ q.2 := by
          intro q hq hEq
          have hφq_mem : (φ q).2 ∈ (Q.map φ).map Prod.snd :=
            List.mem_map_of_mem (List.mem_map_of_mem hq)
          have hEq2 : y'.2 = (φ q).2 := by
            rw [← hφp']
            cases useRefl <;> simp [φ, zhpewApplyOri, hEq]
          exact hy'_gen (φ q).2 hφq_mem hEq2
        have hy'_in : y' ∈ φ ⁻¹' F_car := by
          change p' ∈ F_car
          by_cases hp'_bdry : p' ∈ polyEdgeSet2D Q
          · exact hBdrySub hp'_bdry
          · have hy'_nbdry : y' ∉ polyEdgeSet2D (Q.map φ) := by
              rw [hEdgeMap, hOriImgEqPre, Set.mem_preimage]
              exact hp'_bdry
            have hy'_D : y' ∈ D_tri :=
              Set.mem_iUnion₂.mpr ⟨t, ht, hy'_int.1⟩
            have hw_y' : wRay (Q.map φ) y' = 1 :=
              (hPT.2.2.2.2.1 y' hy'_nbdry).1.mp hy'_D
            have hsum1 : (fan.map (fun T => wRay [T.1, T.2.1, T.2.2] p')).sum = 1 := by
              dsimp only [φ] at hφp' hw_y'
              rw [hFanWind p', ← hReflWRayGeneric useRefl Q p' hp'_q, hφp', hw_y']
            have hExistsNonzero : ∃ T ∈ fan, wRay [T.1, T.2.1, T.2.2] p' ≠ 0 := by
              by_contra hAll0
              have h0 : (fan.map (fun T => wRay [T.1, T.2.1, T.2.2] p')).sum = 0 := by
                apply List.sum_eq_zero
                intro w hw
                rcases List.mem_map.mp hw with ⟨T, hT, rfl⟩
                by_contra hne
                exact hAll0 ⟨T, hT, hne⟩
              omega
            obtain ⟨T, hT, hw_ne0⟩ := hExistsNonzero
            have hp'_hull : p' ∈ triHull2D T := by
              by_contra hnout
              exact hw_ne0 ((hTriWind T.1 T.2.1 T.2.2 1 (Or.inl rfl)
                (by simpa using hFanDet T hT)).1 p' hnout)
            exact Set.mem_iUnion₂.mpr ⟨T, hT, hp'_hull⟩
        exact ⟨y', hy'_in, by simpa [Metric.mem_ball, dist_comm] using hy'_ball⟩
      rw [hClosedPreF.closure_eq] at hIntSub
      exact hDense_t.trans (closure_minimal hIntSub hClosedPreF)

  
  
  
  have hTriVertsNe : ∀ (P : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (P.2.1 - P.1) (P.2.2 - P.1) →
      P.1 ≠ P.2.1 ∧ P.2.1 ≠ P.2.2 ∧ P.2.2 ≠ P.1 := by
    intro P hDet
    refine ⟨?_, ?_, ?_⟩
    · intro h; rw [h] at hDet; simp [det2D] at hDet
    · intro h
      have hz : det2D (P.2.1 - P.1) (P.2.2 - P.1) = 0 := by
        rw [h]; simp [det2D]; ring
      linarith
    · intro h; rw [h] at hDet; simp [det2D] at hDet

  have hSingleTriEdges : ∀ (P : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (P.2.1 - P.1) (P.2.2 - P.1) →
      (∀ e : Fin 3, (dirEdgeOf P e).1 ≠ (dirEdgeOf P e).2) ∧
      Function.Injective (fun e : Fin 3 =>
        ({(dirEdgeOf P e).1, (dirEdgeOf P e).2} : Set (ℝ × ℝ))) ∧
      (∀ x y : ℝ × ℝ,
        zhFlagHasUndirEdge P x y ↔
          ∃ e : Fin 3, ({x, y} : Set (ℝ × ℝ)) = {(dirEdgeOf P e).1, (dirEdgeOf P e).2}) := by
    intro P hDet
    obtain ⟨h12, h23, h31⟩ := hTriVertsNe P hDet
    refine ⟨?_, ?_, ?_⟩
    · intro e
      fin_cases e
      · rw [hDir0]; exact h12
      · rw [hDir1]; exact h23
      · rw [hDir2]; exact h31
    · intro e₁ e₂ hEq
      by_cases he : e₁ = e₂
      · exact he
      exfalso
      dsimp only at hEq
      fin_cases e₁ <;> fin_cases e₂
      · exact he rfl
      · rw [hDir0, hDir1] at hEq; dsimp only at hEq
        rcases hDoubletonEq h12 hEq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h12 h1
        · exact h31 h1.symm
      · rw [hDir0, hDir2] at hEq; dsimp only at hEq
        rcases hDoubletonEq h12 hEq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h31 h1.symm
        · exact h23 h2
      · rw [hDir1, hDir0] at hEq; dsimp only at hEq
        rcases hDoubletonEq h23 hEq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h12 h1.symm
        · exact h31 h2
      · exact he rfl
      · rw [hDir1, hDir2] at hEq; dsimp only at hEq
        rcases hDoubletonEq h23 hEq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h23 h1
        · exact h12 h1.symm
      · rw [hDir2, hDir0] at hEq; dsimp only at hEq
        rcases hDoubletonEq h31 hEq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h31 h1
        · exact h23 h1.symm
      · rw [hDir2, hDir1] at hEq; dsimp only at hEq
        rcases hDoubletonEq h31 hEq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h23 h1.symm
        · exact h12 h2
      · exact he rfl
    · intro x y
      unfold zhFlagHasUndirEdge
      constructor
      · rintro (h | h | h)
        · exact ⟨0, by rw [hDir0]; exact h⟩
        · exact ⟨1, by rw [hDir1]; exact h⟩
        · exact ⟨2, by rw [hDir2]; exact h⟩
      · rintro ⟨e, h⟩
        fin_cases e
        · rw [hDir0] at h; exact Or.inl h
        · rw [hDir1] at h; exact Or.inr (Or.inl h)
        · rw [hDir2] at h; exact Or.inr (Or.inr h)

  have hRotEdge : ∀ (P : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (e : Fin 3),
      0 < det2D (P.2.1 - P.1) (P.2.2 - P.1) →
      ∃ w : ℝ × ℝ,
        0 < det2D ((dirEdgeOf P e).2 - (dirEdgeOf P e).1) (w - (dirEdgeOf P e).1) ∧
        triInt2D ((dirEdgeOf P e).1, (dirEdgeOf P e).2, w) = triInt2D P := by
    intro P e hDet
    have hRot1 : ∀ (a b c : ℝ × ℝ),
        det2D (c - b) (a - b) = det2D (b - a) (c - a) ∧
        triInt2D (b, c, a) = triInt2D (a, b, c) := by
      intro a b c
      refine ⟨by simp [det2D]; ring, ?_⟩
      have hSet : ({b, c, a} : Set (ℝ × ℝ)) = {a, b, c} := by
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have hEdges : triEdges2D (b, c, a) = triEdges2D (a, b, c) := by
        ext z; simp only [triEdges2D, Set.mem_union]; tauto
      simp only [triInt2D, triHull2D, hSet, hEdges]
    fin_cases e
    · rw [hDir0]
      exact ⟨P.2.2, hDet, rfl⟩
    · rw [hDir1]
      obtain ⟨hd, hi⟩ := hRot1 P.1 P.2.1 P.2.2
      exact ⟨P.1, hd.symm ▸ hDet, hi⟩
    · rw [hDir2]
      obtain ⟨hd1, hi1⟩ := hRot1 P.1 P.2.1 P.2.2
      obtain ⟨hd2, hi2⟩ := hRot1 P.2.1 P.2.2 P.1
      refine ⟨P.2.1, ?_, hi2.trans hi1⟩
      dsimp only
      rw [hd2, hd1]
      exact hDet

  have hMidNudgeFalse : ∀ (u v w₁ w₂ : ℝ × ℝ),
      0 < det2D (v - u) (w₁ - u) →
      0 < det2D (v - u) (w₂ - u) →
      Disjoint (triInt2D (u, v, w₁)) (triInt2D (u, v, w₂)) →
      False := by
    intro u v w₁ w₂ hD1 hD2 hDisj
    let dv := v - u
    have hvu : v ≠ u := by
      intro h; rw [h] at hD1; simp [det2D] at hD1
    let L₂ : ℝ := dv.1 ^ 2 + dv.2 ^ 2
    have hL2 : 0 < L₂ := by
      by_cases h1 : v.1 = u.1
      · have h2 : v.2 ≠ u.2 := fun h2 => hvu (Prod.ext h1 h2)
        have hsq : 0 < (v.2 - u.2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h2)
        dsimp [L₂, dv]
        nlinarith [sq_nonneg (v.1 - u.1)]
      · have hsq : 0 < (v.1 - u.1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h1)
        dsimp [L₂, dv]
        nlinarith [sq_nonneg (v.2 - u.2)]
    let n_L : ℝ × ℝ := (-dv.2, dv.1)
    let D₁ : ℝ := det2D dv (w₁ - u)
    let D₂ : ℝ := det2D dv (w₂ - u)
    let K₁ : ℝ := (|det2D n_L (w₁ - u)| + L₂) / D₁
    let K₂ : ℝ := (|det2D n_L (w₂ - u)| + L₂) / D₂
    have hK1 : 0 < K₁ := div_pos (by linarith [abs_nonneg (det2D n_L (w₁ - u))]) hD1
    have hK2 : 0 < K₂ := div_pos (by linarith [abs_nonneg (det2D n_L (w₂ - u))]) hD2
    let M_sl : ℝ := max K₁ K₂
    have hM_sl : 0 < M_sl := lt_max_of_lt_left hK1
    let δ : ℝ := 1 / (4 * M_sl)
    have hδ : 0 < δ := div_pos zero_lt_one (by linarith)
    let x_δ : ℝ × ℝ := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v + δ • n_L
    have hInSingle : ∀ (w : ℝ × ℝ),
        let D := det2D dv (w - u)
        0 < D →
        δ * ((|det2D n_L (w - u)| + L₂) / D) ≤ 1 / 4 →
        x_δ ∈ triInt2D (u, v, w) := by
      intro w D hD hBound
      have hD_ne : D ≠ 0 := ne_of_gt hD
      let dw := w - u
      let γ : ℝ := δ * L₂ / D
      let β : ℝ := 1 / 2 + δ * det2D n_L dw / D
      let α : ℝ := 1 - β - γ
      have hγ : 0 < γ := div_pos (mul_pos hδ hL2) hD
      have hSplit : δ * ((|det2D n_L dw| + L₂) / D) =
          δ * |det2D n_L dw| / D + γ := by
        dsimp [γ]; ring
      have hTermAbs : |det2D n_L dw| ≥ det2D n_L dw ∧ -|det2D n_L dw| ≤ det2D n_L dw :=
        ⟨le_abs_self _, neg_abs_le _⟩
      have hFac : 0 < δ / D := div_pos hδ hD
      have hHi : δ * det2D n_L dw / D ≤ δ * |det2D n_L dw| / D := by
        have hm := mul_le_mul_of_nonneg_left hTermAbs.1 (le_of_lt hFac)
        linarith [show (δ / D) * det2D n_L dw = δ * det2D n_L dw / D by ring,
                  show (δ / D) * |det2D n_L dw| = δ * |det2D n_L dw| / D by ring]
      have hLo : -(δ * |det2D n_L dw| / D) ≤ δ * det2D n_L dw / D := by
        have hm := mul_le_mul_of_nonneg_left hTermAbs.2 (le_of_lt hFac)
        linarith [show (δ / D) * (-|det2D n_L dw|) = -(δ * |det2D n_L dw| / D) by ring,
                  show (δ / D) * det2D n_L dw = δ * det2D n_L dw / D by ring]
      have hβ : 0 < β := by dsimp [β]; linarith
      have hα : 0 < α := by dsimp [α, β]; linarith
      have hComb : α • u + β • v + γ • w = x_δ := by
        have h1 : det2D n_L dw * dv.1 + L₂ * dw.1 = n_L.1 * D := by
          simp [n_L, L₂, D, dv, dw, det2D]; ring
        have h2 : det2D n_L dw * dv.2 + L₂ * dw.2 = n_L.2 * D := by
          simp [n_L, L₂, D, dv, dw, det2D]; ring
        have hStep : α • u + β • v + γ • w =
            (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v +
              (δ * det2D n_L dw / D) • dv + (δ * L₂ / D) • dw := by
          ext <;> dsimp [α, β, γ, dv, dw] <;> ring
        rw [hStep]
        ext
        · change (1 / 2 : ℝ) * u.1 + (1 / 2 : ℝ) * v.1 +
              (δ * det2D n_L dw / D) * dv.1 + (δ * L₂ / D) * dw.1 =
            (1 / 2 : ℝ) * u.1 + (1 / 2 : ℝ) * v.1 + δ * n_L.1
          have hr : (δ * det2D n_L dw / D) * dv.1 + (δ * L₂ / D) * dw.1 =
              δ * ((det2D n_L dw * dv.1 + L₂ * dw.1) / D) := by ring
          rw [add_assoc ((1 / 2 : ℝ) * u.1 + (1 / 2 : ℝ) * v.1), hr, h1,
            mul_div_cancel_right₀ _ hD_ne]
        · change (1 / 2 : ℝ) * u.2 + (1 / 2 : ℝ) * v.2 +
              (δ * det2D n_L dw / D) * dv.2 + (δ * L₂ / D) * dw.2 =
            (1 / 2 : ℝ) * u.2 + (1 / 2 : ℝ) * v.2 + δ * n_L.2
          have hr : (δ * det2D n_L dw / D) * dv.2 + (δ * L₂ / D) * dw.2 =
              δ * ((det2D n_L dw * dv.2 + L₂ * dw.2) / D) := by ring
          rw [add_assoc ((1 / 2 : ℝ) * u.2 + (1 / 2 : ℝ) * v.2), hr, h2,
            mul_div_cancel_right₀ _ hD_ne]
      rw [← hComb]
      exact hMemTriInt (u, v, w) hD_ne α β γ hα hβ hγ (by dsimp [α]; ring)
    have hM_ne : M_sl ≠ 0 := ne_of_gt hM_sl
    have hB1 : δ * K₁ ≤ 1 / 4 := by
      calc δ * K₁ ≤ δ * M_sl := mul_le_mul_of_nonneg_left (le_max_left K₁ K₂) (le_of_lt hδ)
        _ = 1 / 4 := by dsimp [δ]; field_simp [hM_ne]
    have hB2 : δ * K₂ ≤ 1 / 4 := by
      calc δ * K₂ ≤ δ * M_sl := mul_le_mul_of_nonneg_left (le_max_right K₁ K₂) (le_of_lt hδ)
        _ = 1 / 4 := by dsimp [δ]; field_simp [hM_ne]
    exact Set.disjoint_left.mp hDisj (hInSingle w₁ hD1 hB1) (hInSingle w₂ hD2 hB2)

  have hDirEdgeInj : ∀ (P_list : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      (∀ P ∈ P_list, 0 < det2D (P.2.1 - P.1) (P.2.2 - P.1)) →
      List.Pairwise (fun P₁ P₂ => Disjoint (triInt2D P₁) (triInt2D P₂)) P_list →
      Function.Injective (fun s : Fin P_list.length × Fin 3 =>
        dirEdgeOf (P_list[s.1.val]'s.1.isLt) s.2) := by
    intro P_list hPDet hPDisj s₁ s₂ hEq
    rcases s₁ with ⟨r₁, e₁⟩
    rcases s₂ with ⟨r₂, e₂⟩
    dsimp only at hEq
    by_cases hr : r₁ = r₂
    · subst hr
      let P := P_list[r₁.val]'r₁.isLt
      obtain ⟨h12, h23, h31⟩ := hTriVertsNe P (hPDet P (List.getElem_mem _))
      refine Prod.ext rfl ?_
      by_cases he : e₁ = e₂
      · exact he
      exfalso
      fin_cases e₁ <;> fin_cases e₂
      · exact he rfl
      · rw [hDir0, hDir1] at hEq; exact h12 (congrArg Prod.fst hEq)
      · rw [hDir0, hDir2] at hEq; exact h31 (congrArg Prod.fst hEq).symm
      · rw [hDir1, hDir0] at hEq; exact h12 (congrArg Prod.fst hEq).symm
      · exact he rfl
      · rw [hDir1, hDir2] at hEq; exact h23 (congrArg Prod.fst hEq)
      · rw [hDir2, hDir0] at hEq; exact h31 (congrArg Prod.fst hEq)
      · rw [hDir2, hDir1] at hEq; exact h23 (congrArg Prod.fst hEq).symm
      · exact he rfl
    · exfalso
      let P₁ := P_list[r₁.val]'r₁.isLt
      let P₂ := P_list[r₂.val]'r₂.isLt
      obtain ⟨w₁, hD1, hInt1⟩ := hRotEdge P₁ e₁ (hPDet P₁ (List.getElem_mem _))
      obtain ⟨w₂, hD2, hInt2⟩ := hRotEdge P₂ e₂ (hPDet P₂ (List.getElem_mem _))
      have hDisj12 : Disjoint (triInt2D P₁) (triInt2D P₂) := by
        have hPW := List.pairwise_iff_getElem.mp hPDisj
        rcases lt_trichotomy r₁.val r₂.val with hlt | hval_eq | hgt
        · exact hPW r₁.val r₂.val r₁.isLt r₂.isLt hlt
        · exact absurd (Fin.ext hval_eq) hr
        · exact (hPW r₂.val r₁.val r₂.isLt r₁.isLt hgt).symm
      rw [← hInt1, ← hInt2] at hDisj12
      rw [hEq] at hD1 hDisj12
      exact hMidNudgeFalse (dirEdgeOf P₂ e₂).1 (dirEdgeOf P₂ e₂).2 w₁ w₂ hD1 hD2 hDisj12

  
  
  
  have hEulerSign : ∀ (Q_hat : List (ℝ × ℝ))
      (P_list : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      IsSimplePoly2D Q_hat →
      P_list ≠ [] →
      (∀ P ∈ P_list, 0 < det2D (P.2.1 - P.1) (P.2.2 - P.1)) →
      List.Pairwise (fun P₁ P₂ => Disjoint (triInt2D P₁) (triInt2D P₂)) P_list →
      (∀ i : Fin Q_hat.length,
        let a := Q_hat[i.val]'i.isLt
        let c := Q_hat[(i.val + 1) % Q_hat.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
        ∃! idx : Fin P_list.length, zhFlagHasUndirEdge (P_list[idx.val]'idx.isLt) a c) →
      (∀ idx : Fin P_list.length, ∀ x y : ℝ × ℝ,
        x ≠ y →
        zhFlagHasUndirEdge (P_list[idx.val]'idx.isLt) x y →
        (¬ ∃ i : Fin Q_hat.length,
          ({x, y} : Set (ℝ × ℝ)) =
            {Q_hat[i.val]'i.isLt,
             Q_hat[(i.val + 1) % Q_hat.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))}) →
        ∃! idx₂ : Fin P_list.length,
          idx₂ ≠ idx ∧ zhFlagHasUndirEdge (P_list[idx₂.val]'idx₂.isLt) x y) →
      polyEdgeSet2D Q_hat ⊆ (⋃ P ∈ P_list, triHull2D P) ∧
      ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
        ∀ x : ℝ × ℝ,
          ((P_list.map (fun P => wRay [P.1, P.2.1, P.2.2] x)).sum) = σ * wRay Q_hat x := by
    intro Q_hat P_list hSimpHat hPNe hPDet hPDisj hPBdryMult hPIntMult
    let M := Q_hat.length
    let L := P_list.length
    have hM3 : 3 ≤ M := hSimpHat.1
    have hM_pos : 0 < M := by omega
    let qV : Fin M → ℝ × ℝ := fun i => Q_hat[i.val]'i.isLt
    let qN : Fin M → ℝ × ℝ := fun i => Q_hat[(i.val + 1) % M]'(Nat.mod_lt _ hM_pos)
    let bdrySet : Fin M → Set (ℝ × ℝ) := fun i => {qV i, qN i}

    have hBdrySub : polyEdgeSet2D Q_hat ⊆ (⋃ P ∈ P_list, triHull2D P) := by
      unfold polyEdgeSet2D
      rw [Set.iUnion_subset_iff]
      intro i
      obtain ⟨idx, hEdge, _⟩ := hPBdryMult i
      let P := P_list[idx.val]'idx.isLt
      have hP_mem : P ∈ P_list := List.getElem_mem _
      have hSubVerts : ({qV i, qN i} : Set (ℝ × ℝ)) ⊆ {P.1, P.2.1, P.2.2} := by
        intro z hz
        rcases hEdge with h1 | h2 | h3
        · rw [h1] at hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto
        · rw [h2] at hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto
        · rw [h3] at hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto
      have hqi : qV i ∈ triHull2D P := subset_convexHull ℝ _ (hSubVerts (by simp))
      have hqn : qN i ∈ triHull2D P := subset_convexHull ℝ _ (hSubVerts (by simp))
      exact ((convex_convexHull ℝ _).segment_subset hqi hqn).trans
        (fun z hz => Set.mem_iUnion₂.mpr ⟨P, hP_mem, hz⟩)

    have hBdrySetInj : Function.Injective bdrySet := by
      intro i j hEq
      have hi_ne : qV i ≠ qN i := hSimpHat.2.1 i
      rcases hDoubletonEq hi_ne hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · by_contra hij
        exact hPolyInj Q_hat hSimpHat i j hij h1
      · exfalso
        let j1 : Fin M := ⟨(j.val + 1) % M, Nat.mod_lt _ hM_pos⟩
        let i1 : Fin M := ⟨(i.val + 1) % M, Nat.mod_lt _ hM_pos⟩
        have hij1 : i = j1 := by
          by_contra hne
          exact hPolyInj Q_hat hSimpHat i j1 hne h1
        have hi1j : i1 = j := by
          by_contra hne
          exact hPolyInj Q_hat hSimpHat i1 j hne h2
        have hv1 : i.val = (j.val + 1) % M := congrArg Fin.val hij1
        have hv2 : (i.val + 1) % M = j.val := congrArg Fin.val hi1j
        by_cases hj_lt : j.val + 1 < M
        · rw [Nat.mod_eq_of_lt hj_lt] at hv1
          by_cases hi_lt : i.val + 1 < M
          · rw [Nat.mod_eq_of_lt hi_lt] at hv2; omega
          · have hi_eq : i.val + 1 = M := by omega
            rw [hi_eq, Nat.mod_self] at hv2; omega
        · have hj_eq : j.val + 1 = M := by omega
          rw [hj_eq, Nat.mod_self] at hv1
          rw [hv1, zero_add, Nat.mod_eq_of_lt (by omega)] at hv2
          omega

    let de : (Fin L × Fin 3) → (ℝ × ℝ) × (ℝ × ℝ) :=
      fun s => dirEdgeOf (P_list[s.1.val]'s.1.isLt) s.2
    let ue : (Fin L × Fin 3) → Set (ℝ × ℝ) :=
      fun s => {(de s).1, (de s).2}
    have hDeInj : Function.Injective de := hDirEdgeInj P_list hPDet hPDisj
    let E_bdry : Finset (Fin L × Fin 3) :=
      Finset.univ.filter (fun s => ∃ i : Fin M, ue s = bdrySet i)

    have hBdrySlotUniq : ∀ i : Fin M, ∃! s : Fin L × Fin 3, ue s = bdrySet i := by
      intro i
      obtain ⟨idx, hEdge, hIdxUniq⟩ := hPBdryMult i
      obtain ⟨_, hEInj, hEIff⟩ :=
        hSingleTriEdges (P_list[idx.val]'idx.isLt) (hPDet _ (List.getElem_mem _))
      obtain ⟨e, he⟩ := (hEIff (qV i) (qN i)).mp hEdge
      refine ⟨(idx, e), he.symm, ?_⟩
      rintro ⟨idx', e'⟩ hs'
      obtain ⟨_, _, hEIff'⟩ :=
        hSingleTriEdges (P_list[idx'.val]'idx'.isLt) (hPDet _ (List.getElem_mem _))
      have hEdge' : zhFlagHasUndirEdge (P_list[idx'.val]'idx'.isLt) (qV i) (qN i) :=
        (hEIff' (qV i) (qN i)).mpr ⟨e', hs'.symm⟩
      have hIdxEq : idx' = idx := hIdxUniq idx' hEdge'
      subst hIdxEq
      have heEq : e' = e := hEInj (hs'.trans he)
      rw [heEq]

    let bSlot : Fin M → Fin L × Fin 3 := fun i => Classical.choose (hBdrySlotUniq i)
    have hbSlot_ue : ∀ i : Fin M, ue (bSlot i) = bdrySet i :=
      fun i => (Classical.choose_spec (hBdrySlotUniq i)).1
    have hbSlot_uniq : ∀ (i : Fin M) (s : Fin L × Fin 3), ue s = bdrySet i → s = bSlot i :=
      fun i s hs => (Classical.choose_spec (hBdrySlotUniq i)).2 s hs
    have hbSlot_mem : ∀ i : Fin M, bSlot i ∈ E_bdry := by
      intro i
      simp only [E_bdry, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨i, hbSlot_ue i⟩

    let bIdx : (Fin L × Fin 3) → Fin M := fun s =>
      if h : ∃ i : Fin M, ue s = bdrySet i then Classical.choose h else ⟨0, hM_pos⟩
    have hbIdx_spec : ∀ s ∈ E_bdry, ue s = bdrySet (bIdx s) := by
      intro s hs
      have hex : ∃ i : Fin M, ue s = bdrySet i := (Finset.mem_filter.mp hs).2
      dsimp [bIdx]
      simp only [hex, ↓reduceDIte]
      exact Classical.choose_spec hex

    let sgn : Fin M → ℤ := fun i =>
      if de (bSlot i) = (qV i, qN i) then 1 else -1
    have hsgn_cases : ∀ i : Fin M, sgn i = 1 ∨ sgn i = -1 := by
      intro i; dsimp [sgn]; split_ifs <;> simp
    have hbSlot_dir : ∀ i : Fin M,
        de (bSlot i) = (qV i, qN i) ∨ de (bSlot i) = (qN i, qV i) := by
      intro i
      have hne : (de (bSlot i)).1 ≠ (de (bSlot i)).2 :=
        (hSingleTriEdges _ (hPDet _ (List.getElem_mem _))).1 (bSlot i).2
      rcases hDoubletonEq hne (hbSlot_ue i) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (Prod.ext h1 h2)
      · exact Or.inr (Prod.ext h1 h2)

    have hIntSwapExists : ∀ s ∈ E_bdryᶜ, ∃ s' ∈ E_bdryᶜ, de s' = (de s).swap := by
      intro s hs
      have hNotBdry : ¬ ∃ i : Fin M, ue s = bdrySet i := by
        simpa only [E_bdry, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] using hs
      rcases s with ⟨idx, e⟩
      obtain ⟨hNeEdge, _, hEIff⟩ :=
        hSingleTriEdges (P_list[idx.val]'idx.isLt) (hPDet _ (List.getElem_mem _))
      let x := (de (idx, e)).1
      let y := (de (idx, e)).2
      have hxy : x ≠ y := hNeEdge e
      have hHas1 : zhFlagHasUndirEdge (P_list[idx.val]'idx.isLt) x y :=
        (hEIff x y).mpr ⟨e, rfl⟩
      obtain ⟨idx₂, ⟨hIdxNe, hHas2⟩, _⟩ := hPIntMult idx x y hxy hHas1 hNotBdry
      obtain ⟨_, _, hEIff2⟩ :=
        hSingleTriEdges (P_list[idx₂.val]'idx₂.isLt) (hPDet _ (List.getElem_mem _))
      obtain ⟨e₂, he₂⟩ := (hEIff2 x y).mp hHas2
      let s' : Fin L × Fin 3 := (idx₂, e₂)
      have hs'_ne : s' ≠ (idx, e) := fun hEq => hIdxNe (congrArg Prod.fst hEq)
      have hue_eq : ue s' = ue (idx, e) := he₂.symm
      have hs'_mem : s' ∈ E_bdryᶜ := by
        simp only [E_bdry, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
        rwa [hue_eq]
      rcases hDoubletonEq hxy he₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exfalso
        have hde_eq : de s' = de (idx, e) := Prod.ext h1.symm h2.symm
        exact hs'_ne (hDeInj hde_eq)
      · exact ⟨s', hs'_mem, Prod.ext h2.symm h1.symm⟩

    let τ : (Fin L × Fin 3) → (Fin L × Fin 3) := fun s =>
      if hs : s ∈ E_bdryᶜ then Classical.choose (hIntSwapExists s hs) else s
    have hτ_mem : ∀ s ∈ E_bdryᶜ, τ s ∈ E_bdryᶜ := by
      intro s hs
      dsimp [τ]; simp only [hs, ↓reduceDIte]
      exact (Classical.choose_spec (hIntSwapExists s hs)).1
    have hτ_swap : ∀ s ∈ E_bdryᶜ, de (τ s) = (de s).swap := by
      intro s hs
      dsimp [τ]; simp only [hs, ↓reduceDIte]
      exact (Classical.choose_spec (hIntSwapExists s hs)).2
    have hτ_inv : ∀ s ∈ E_bdryᶜ, τ (τ s) = s := by
      intro s hs
      apply hDeInj
      rw [hτ_swap (τ s) (hτ_mem s hs), hτ_swap s hs, Prod.swap_swap]

    have hMaster : ∀ (F : (ℝ × ℝ) × (ℝ × ℝ) → ℤ),
        (∀ u v : ℝ × ℝ, F (v, u) = -F (u, v)) →
        (∑ r : Fin L, ∑ e : Fin 3, F (de (r, e))) =
          ∑ i : Fin M, sgn i * F (qV i, qN i) := by
      intro F hF
      have hIntZero : ∑ s ∈ E_bdryᶜ, F (de s) = 0 := by
        have hEqNeg : ∑ s ∈ E_bdryᶜ, F (de s) = ∑ s ∈ E_bdryᶜ, (-F (de (τ s))) := by
          refine Finset.sum_congr rfl (fun s hs => ?_)
          rw [hτ_swap s hs]
          rcases de s with ⟨u, v⟩
          change F (u, v) = -F (v, u)
          rw [hF u v, neg_neg]
        have hBij : ∑ s ∈ E_bdryᶜ, F (de s) = ∑ s ∈ E_bdryᶜ, F (de (τ s)) := by
          symm
          exact Finset.sum_bij' (fun s _ => τ s) (fun s _ => τ s)
            (fun s hs => hτ_mem s hs) (fun s hs => hτ_mem s hs)
            (fun s hs => hτ_inv s hs) (fun s hs => hτ_inv s hs)
            (fun _ _ => rfl)
        rw [Finset.sum_neg_distrib, ← hBij] at hEqNeg
        omega
      have hBdrySum : ∑ s ∈ E_bdry, F (de s) = ∑ i : Fin M, sgn i * F (qV i, qN i) := by
        symm
        refine Finset.sum_bij' (fun i _ => bSlot i) (fun s _ => bIdx s)
          (fun i _ => hbSlot_mem i) (fun _ _ => Finset.mem_univ _)
          (fun i _ => hBdrySetInj ((hbIdx_spec (bSlot i) (hbSlot_mem i)).symm.trans (hbSlot_ue i)))
          (fun s hs => (hbSlot_uniq (bIdx s) s (hbIdx_spec s hs)).symm)
          (fun i _ => ?_)
        rcases hbSlot_dir i with hFwd | hRev
        · dsimp [sgn]; simp only [hFwd, ↓reduceIte, one_mul]
        · have hNotFwd : de (bSlot i) ≠ (qV i, qN i) := by
            rw [hRev]
            intro hEq
            exact hSimpHat.2.1 i (congrArg Prod.fst hEq).symm
          have hsgn_neg : sgn i = -1 := by
            dsimp [sgn]; simp only [hNotFwd, ↓reduceIte]
          rw [hsgn_neg, hRev, hF (qV i) (qN i), neg_one_mul]
      rw [← Fintype.sum_prod_type (fun s => F (de s)), ← Finset.sum_add_sum_compl E_bdry,
        hIntZero, add_zero, hBdrySum]

    have hsgn_step : ∀ j : Fin M,
        sgn j = sgn ⟨(j.val + M - 1) % M, Nat.mod_lt _ hM_pos⟩ := by
      intro j
      let jp : Fin M := ⟨(j.val + M - 1) % M, Nat.mod_lt _ hM_pos⟩
      obtain ⟨_, hjp_ne, hjp_succ, _, hjp_uniq⟩ := hPredProps hM3 j
      let q₀ := qV j
      let F₀ : (ℝ × ℝ) × (ℝ × ℝ) → ℤ :=
        fun uv => (if uv.2 = q₀ then 1 else 0) - (if uv.1 = q₀ then 1 else 0)
      have hF₀_anti : ∀ u v : ℝ × ℝ, F₀ (v, u) = -F₀ (u, v) := by
        intro u v; dsimp [F₀]; ring
      have hLHS : (∑ r : Fin L, ∑ e : Fin 3, F₀ (de (r, e))) = 0 := by
        apply Finset.sum_eq_zero
        intro r _
        rw [Fin.sum_univ_three]
        dsimp only [de]
        rw [hDir0, hDir1, hDir2]
        dsimp only [F₀]
        omega
      have hRHS_eq : (∑ i : Fin M, sgn i * F₀ (qV i, qN i)) = sgn jp - sgn j := by
        rw [Fintype.sum_eq_add jp j hjp_ne]
        · have h_jp_n : qN jp = q₀ := hGetEq Q_hat _ _ _ _ hjp_succ
          have h_jp_v : qV jp ≠ q₀ := hPolyInj Q_hat hSimpHat jp j hjp_ne
          have h_j_n : qN j ≠ q₀ := (hSimpHat.2.1 j).symm
          dsimp [F₀, q₀] at h_jp_n h_jp_v h_j_n ⊢
          simp only [h_jp_n, h_jp_v, h_j_n, ↓reduceIte]
          ring
        · intro i ⟨hi_jp, hi_j⟩
          have hi_v : qV i ≠ q₀ := hPolyInj Q_hat hSimpHat i j hi_j
          have hi_n : qN i ≠ q₀ := by
            intro hEq
            let i1 : Fin M := ⟨(i.val + 1) % M, Nat.mod_lt _ hM_pos⟩
            have hi1_ne : i1 ≠ j := fun h => hi_jp (hjp_uniq i (congrArg Fin.val h))
            exact hPolyInj Q_hat hSimpHat i1 j hi1_ne hEq
          dsimp [F₀]
          simp only [hi_n, hi_v, ↓reduceIte, sub_self, mul_zero]
      have hEq0 := (hMaster F₀ hF₀_anti).symm.trans hLHS
      dsimp only [jp] at hRHS_eq
      rw [hRHS_eq] at hEq0
      omega

    let σ : ℤ := sgn ⟨0, hM_pos⟩
    have hsgn_const : ∀ k : ℕ, ∀ hk : k < M, sgn ⟨k, hk⟩ = σ := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk1
        have hstep := hsgn_step ⟨k + 1, hk1⟩
        obtain ⟨hval, _, _, _, _⟩ := hPredProps hM3 ⟨k + 1, hk1⟩
        have hpred_eq : (⟨((k + 1) + M - 1) % M, Nat.mod_lt _ hM_pos⟩ : Fin M) =
            ⟨k, Nat.lt_of_succ_lt hk1⟩ := by
          apply Fin.ext
          change (⟨((k + 1) + M - 1) % M, Nat.mod_lt _ hM_pos⟩ : Fin M).val = k
          rw [hval]
          simp only [Nat.succ_ne_zero k, ↓reduceIte]
          omega
        rw [hpred_eq] at hstep
        exact hstep.trans (ih (Nat.lt_of_succ_lt hk1))

    refine ⟨hBdrySub, σ, hsgn_cases ⟨0, hM_pos⟩, ?_⟩
    intro x
    let F_x : (ℝ × ℝ) × (ℝ × ℝ) → ℤ := fun uv => edgeCrossInt uv.1 uv.2 x
    have hFx_anti : ∀ u v : ℝ × ℝ, F_x (v, u) = -F_x (u, v) :=
      fun u v => hAntisymm u v x
    have hMapList : P_list.map (fun P => wRay [P.1, P.2.1, P.2.2] x) =
        (List.finRange L).map (fun r => wRay [(P_list[r.val]'r.isLt).1,
          (P_list[r.val]'r.isLt).2.1, (P_list[r.val]'r.isLt).2.2] x) := by
      apply List.ext_getElem
      · simp [L]
      · intro n hn1 hn2
        simp
    rw [hMapList, ← Fin.sum_univ_def]
    have hInnerEq : ∀ r : Fin L,
        wRay [(P_list[r.val]'r.isLt).1, (P_list[r.val]'r.isLt).2.1,
          (P_list[r.val]'r.isLt).2.2] x =
        ∑ e : Fin 3, F_x (de (r, e)) := by
      intro r
      rw [hwRay3, Fin.sum_univ_three]
    simp only [Finset.sum_congr rfl (fun r _ => hInnerEq r)]
    rw [hMaster F_x hFx_anti]
    have hRHS_const : ∀ i : Fin M, sgn i * F_x (qV i, qN i) = σ * F_x (qV i, qN i) :=
      fun i => by rw [hsgn_const i.val i.isLt]
    simp only [Finset.sum_congr rfl (fun i _ => hRHS_const i), ← Finset.mul_sum]
    unfold wRay
    rw [← Fin.sum_univ_def]

  
  
  
  have hPosOfNonneg : ∀ (Q : List (ℝ × ℝ)),
      IsSimplePoly2D Q →
      (∀ x : ℝ × ℝ, (∀ q ∈ Q, x.2 ≠ q.2) → 0 ≤ wRay Q x) →
      IsPosOrientedSimplePoly2D Q := by
    intro Q hSimp hNonneg
    let M := Q.length
    have hM3 : 3 ≤ M := hSimp.1
    have hM_pos : 0 < M := by omega
    let qV : Fin M → ℝ × ℝ := fun j => Q[j.val]'j.isLt
    let qN : Fin M → ℝ × ℝ := fun j => Q[(j.val + 1) % M]'(Nat.mod_lt _ hM_pos)

    obtain ⟨i₁, _, hi₁_max⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (Fin M)) (fun j => (qV j).1)
        ⟨⟨0, hM_pos⟩, Finset.mem_univ _⟩
    let S₁ : Finset (Fin M) := Finset.univ.filter (fun j => (qV j).1 = (qV i₁).1)
    have hi₁_S₁ : i₁ ∈ S₁ := by simp [S₁]
    obtain ⟨i₀, hi₀_S₁, hi₀_max⟩ :=
      Finset.exists_max_image S₁ (fun j => (qV j).2) ⟨i₁, hi₁_S₁⟩
    have hi₀_x : (qV i₀).1 = (qV i₁).1 := (Finset.mem_filter.mp hi₀_S₁).2
    have hLexMax : ∀ j : Fin M, j ≠ i₀ → LexLt2D (qV j) (qV i₀) := by
      intro j hj
      have hne_pt : qV j ≠ qV i₀ := hPolyInj Q hSimp j i₀ hj
      have hle_x : (qV j).1 ≤ (qV i₀).1 := by
        rw [hi₀_x]; exact hi₁_max j (Finset.mem_univ j)
      rcases lt_or_eq_of_le hle_x with hlt_x | heq_x
      · exact Or.inl hlt_x
      · have hj_S₁ : j ∈ S₁ := by
          simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, ← hi₀_x]
          exact heq_x
        have hle_y : (qV j).2 ≤ (qV i₀).2 := hi₀_max j hj_S₁
        have hne_y : (qV j).2 ≠ (qV i₀).2 := fun hy => hne_pt (Prod.ext heq_x hy)
        exact Or.inr ⟨heq_x, lt_of_le_of_ne hle_y hne_y⟩

    let ip : Fin M := ⟨(i₀.val + M - 1) % M, Nat.mod_lt _ hM_pos⟩
    let inext : Fin M := ⟨(i₀.val + 1) % M, Nat.mod_lt _ hM_pos⟩
    obtain ⟨_, hip_ne, hip_succ, hip_succ2, hip_uniq⟩ := hPredProps hM3 i₀
    have hinext_ne : inext ≠ i₀ := fun hEq =>
      hSimp.2.1 i₀ (congrArg qV hEq).symm
    let a := qV ip
    let b := qV i₀
    let c := qV inext
    have hLex_a : LexLt2D a b := hLexMax ip hip_ne
    have hLex_c : LexLt2D c b := hLexMax inext hinext_ne

    have hDetNe0 : det2D (b - a) (c - a) ≠ 0 := by
      intro hDet0
      let u := a - b
      let v := c - b
      have hu_lex : u.1 < 0 ∨ (u.1 = 0 ∧ u.2 < 0) := by
        rcases hLex_a with h1 | ⟨h1, h2⟩
        · exact Or.inl (by dsimp [u]; linarith)
        · exact Or.inr ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
      have hv_lex : v.1 < 0 ∨ (v.1 = 0 ∧ v.2 < 0) := by
        rcases hLex_c with h1 | ⟨h1, h2⟩
        · exact Or.inl (by dsimp [v]; linarith)
        · exact Or.inr ⟨by dsimp [v]; linarith, by dsimp [v]; linarith⟩
      have huv_prod : u.1 * v.2 = u.2 * v.1 := by
        have hr : u.1 * v.2 - u.2 * v.1 = -det2D (b - a) (c - a) := by
          simp [u, v, det2D]; ring
        linarith
      have hPosScale : ∃ lam : ℝ, 0 < lam ∧ u = lam • v := by
        rcases hu_lex with hu1 | ⟨hu1, hu2⟩
        · rcases hv_lex with hv1 | ⟨hv1, hv2⟩
          · refine ⟨u.1 / v.1, div_pos_of_neg_of_neg hu1 hv1, ?_⟩
            have hv1_ne : v.1 ≠ 0 := ne_of_lt hv1
            ext
            · exact (div_mul_cancel₀ u.1 hv1_ne).symm
            · change u.2 = (u.1 / v.1) * v.2
              rw [div_mul_eq_mul_div, huv_prod, mul_div_cancel_right₀ _ hv1_ne]
          · exfalso
            rw [hv1, mul_zero] at huv_prod
            nlinarith [mul_pos_of_neg_of_neg hu1 hv2]
        · rw [hu1, zero_mul] at huv_prod
          have hv1_0 : v.1 = 0 := by
            rcases mul_eq_zero.mp huv_prod.symm with h | h
            · exact absurd h (ne_of_lt hu2)
            · exact h
          rcases hv_lex with hv1 | ⟨_, hv2⟩
          · linarith
          · refine ⟨u.2 / v.2, div_pos_of_neg_of_neg hu2 hv2, ?_⟩
            have hv2_ne : v.2 ≠ 0 := ne_of_lt hv2
            ext
            · simp [hu1, hv1_0]
            · exact (div_mul_cancel₀ u.2 hv2_ne).symm
      obtain ⟨lam, hlam_pos, huv_eq⟩ := hPosScale
      have hAdjInter : segment ℝ a b ∩ segment ℝ b c ⊆ {b} := by
        have hSimpIp := hSimp.2.2.1 ip
        have hEq1 : Q[(ip.val + 1) % Q.length]'(Nat.mod_lt _ hM_pos) = b :=
          hGetEq Q _ _ _ _ hip_succ
        have hEq2 : Q[(ip.val + 2) % Q.length]'(Nat.mod_lt _ hM_pos) = c :=
          hGetEq Q _ _ _ _ hip_succ2
        dsimp only [a, qV]
        rw [← hEq1, ← hEq2]
        exact hSimpIp
      rcases le_or_gt lam 1 with hle1 | hgt1
      · have ha_bc : a ∈ segment ℝ b c := by
          rw [segment_eq_image ℝ]
          refine ⟨lam, ⟨le_of_lt hlam_pos, hle1⟩, ?_⟩
          have h1 : a.1 - b.1 = lam * (c.1 - b.1) := congrArg Prod.fst huv_eq
          have h2 : a.2 - b.2 = lam * (c.2 - b.2) := congrArg Prod.snd huv_eq
          ext <;> dsimp <;> linarith
        have hab_eq : a = b :=
          Set.mem_singleton_iff.mp (hAdjInter ⟨left_mem_segment ℝ a b, ha_bc⟩)
        rw [hab_eq] at hLex_a
        rcases hLex_a with h | ⟨_, h⟩ <;> linarith
      · let μ : ℝ := 1 / lam
        have hμ_pos : 0 < μ := div_pos zero_lt_one (by linarith)
        have hμ_lt1 : μ < 1 := (div_lt_one (by linarith)).mpr hgt1
        have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
        have hc_ab : c ∈ segment ℝ a b := by
          rw [segment_eq_image ℝ]
          refine ⟨1 - μ, ⟨by linarith, by linarith⟩, ?_⟩
          have h1 : a.1 - b.1 = lam * (c.1 - b.1) := congrArg Prod.fst huv_eq
          have h2 : a.2 - b.2 = lam * (c.2 - b.2) := congrArg Prod.snd huv_eq
          have hc1 : c.1 - b.1 = μ * (a.1 - b.1) := by
            dsimp [μ]; rw [h1]; field_simp [hlam_ne]
          have hc2 : c.2 - b.2 = μ * (a.2 - b.2) := by
            dsimp [μ]; rw [h2]; field_simp [hlam_ne]
          ext <;> dsimp <;> linarith
        have hcb_eq : c = b :=
          Set.mem_singleton_iff.mp (hAdjInter ⟨hc_ab, right_mem_segment ℝ b c⟩)
        rw [hcb_eq] at hLex_c
        rcases hLex_c with h | ⟨_, h⟩ <;> linarith

    have hLocalZeroOrd : ∀ (p q : ℝ × ℝ), p.2 ≤ q.2 →
        LexLt2D p b → LexLt2D q b → ∀ᶠ x in nhds b, edgeCrossInt p q x = 0 := by
      intro p q hpq hLp hLq
      by_cases hqb : q.2 < b.2
      · have hEv : ∀ᶠ x in nhds b, q.2 < x.2 :=
          (isOpen_lt continuous_const continuous_snd).mem_nhds hqb
        refine hEv.mono (fun x hx => ?_)
        have hn1 : ¬ (p.2 ≤ x.2 ∧ x.2 < q.2) := fun h => by linarith [h.2]
        have hn2 : ¬ (q.2 ≤ x.2 ∧ x.2 < p.2) := fun h => by linarith [h.2]
        unfold edgeCrossInt
        simp only [hn1, hn2, ↓reduceIte]
      · by_cases hbp : b.2 < p.2
        · have hEv : ∀ᶠ x in nhds b, x.2 < p.2 :=
            (isOpen_lt continuous_snd continuous_const).mem_nhds hbp
          refine hEv.mono (fun x hx => ?_)
          have hn1 : ¬ (p.2 ≤ x.2 ∧ x.2 < q.2) := fun h => by linarith [h.1]
          have hn2 : ¬ (q.2 ≤ x.2 ∧ x.2 < p.2) := fun h => by linarith [h.1]
          unfold edgeCrossInt
          simp only [hn1, hn2, ↓reduceIte]
        · rcases eq_or_lt_of_le hpq with hpq_eq | hpq_lt
          · refine Filter.Eventually.of_forall (fun x => ?_)
            have hn1 : ¬ (p.2 ≤ x.2 ∧ x.2 < q.2) := fun h => by linarith [h.1, h.2]
            have hn2 : ¬ (q.2 ≤ x.2 ∧ x.2 < p.2) := fun h => by linarith [h.1, h.2]
            unfold edgeCrossInt
            simp only [hn1, hn2, ↓reduceIte]
          · have hpb_le : p.2 ≤ b.2 := not_lt.mp hbp
            have hbq_le : b.2 ≤ q.2 := not_lt.mp hqb
            have hq1_lt : q.1 < b.1 := by
              rcases hLq with h1 | ⟨_, h2⟩
              · exact h1
              · linarith
            let G : ℝ × ℝ → ℝ := fun x =>
              (x.1 - p.1) * (q.2 - p.2) - (q.1 - p.1) * (x.2 - p.2)
            have hContG : Continuous G :=
              ((continuous_fst.sub continuous_const).mul continuous_const).sub
                (continuous_const.mul (continuous_snd.sub continuous_const))
            have hGb_pos : 0 < G b := by
              have hId : G b = (b.1 - p.1) * (q.2 - b.2) + (b.1 - q.1) * (b.2 - p.2) := by
                dsimp [G]; ring
              rw [hId]
              rcases hLp with hp1_lt | ⟨hp1_eq, hp2_lt⟩
              · rcases eq_or_lt_of_le hpb_le with hpb_eq | hpb_lt
                · have hqb_pos : 0 < q.2 - b.2 := by linarith
                  nlinarith
                · nlinarith
              · nlinarith
            have hEv : ∀ᶠ x in nhds b, 0 < G x :=
              (isOpen_lt continuous_const hContG).mem_nhds hGb_pos
            refine hEv.mono (fun x hx => ?_)
            have hnIn : ¬ ((x.1 - p.1) * (q.2 - p.2) < (q.1 - p.1) * (x.2 - p.2)) := by
              dsimp [G] at hx; linarith
            have hn2 : ¬ (q.2 ≤ x.2 ∧ x.2 < p.2) := fun h => by linarith [h.1, h.2]
            unfold edgeCrossInt
            by_cases h1 : p.2 ≤ x.2 ∧ x.2 < q.2
            · simp only [h1, and_self, hnIn, ↓reduceIte]
            · simp only [h1, hn2, ↓reduceIte]

    have hLocalZero : ∀ (p q : ℝ × ℝ),
        LexLt2D p b → LexLt2D q b → ∀ᶠ x in nhds b, edgeCrossInt p q x = 0 := by
      intro p q hLp hLq
      rcases le_total p.2 q.2 with hpq | hqp
      · exact hLocalZeroOrd p q hpq hLp hLq
      · refine (hLocalZeroOrd q p hqp hLq hLp).mono (fun x hx => ?_)
        rw [hAntisymm q p x, hx, neg_zero]

    have hDetPos : 0 < det2D (b - a) (c - a) := by
      rcases lt_trichotomy (det2D (b - a) (c - a)) 0 with hDetNeg | hDet0 | hPos
      · exfalso
        have hEvCA : ∀ᶠ x in nhds b, edgeCrossInt c a x = 0 :=
          hLocalZero c a hLex_c hLex_a
        have hEvNonInc : ∀ᶠ x in nhds b,
            ∀ k : Fin M, k ≠ ip → k ≠ i₀ → edgeCrossInt (qV k) (qN k) x = 0 := by
          rw [Filter.eventually_all]
          intro k
          by_cases hkip : k = ip
          · exact Filter.Eventually.of_forall (fun _ h => absurd hkip h)
          · by_cases hki0 : k = i₀
            · exact Filter.Eventually.of_forall (fun _ _ h => absurd hki0 h)
            · let kn : Fin M := ⟨(k.val + 1) % M, Nat.mod_lt _ hM_pos⟩
              have hkn_ne : kn ≠ i₀ := fun h => hkip (hip_uniq k (congrArg Fin.val h))
              exact (hLocalZero (qV k) (qN k) (hLexMax k hki0) (hLexMax kn hkn_ne)).mono
                (fun _ hx _ _ => hx)
        obtain ⟨r, hr, hBall⟩ := Metric.eventually_nhds_iff.mp (hEvCA.and hEvNonInc)
        have hNotBothEqY : a.2 ≠ b.2 ∨ c.2 ≠ b.2 := by
          by_cases ha2 : a.2 = b.2
          · by_cases hc2 : c.2 = b.2
            · exfalso
              have hd0 : det2D (b - a) (c - a) = 0 := by
                simp [det2D, ha2, hc2]
              linarith
            · exact Or.inr hc2
          · exact Or.inl ha2
        let u_dir : ℝ × ℝ := if a.2 = b.2 then c else a
        let v_other : ℝ × ℝ := if a.2 = b.2 then a else c
        let Δ_y : ℝ := u_dir.2 - b.2
        have hΔ_ne : Δ_y ≠ 0 := by
          dsimp [Δ_y, u_dir]
          split_ifs with ha2
          · rcases hNotBothEqY with h | h
            · exact absurd ha2 h
            · exact sub_ne_zero.mpr h
          · exact sub_ne_zero.mpr ha2
        let D_dist : ℝ := dist a b + dist c b + 1
        have hD_dist : 0 < D_dist := by
          dsimp [D_dist]
          linarith [dist_nonneg (x := a) (y := b), dist_nonneg (x := c) (y := b)]
        let t₀ : ℝ := min (1 / 6) (r / (6 * D_dist))
        have ht₀_pos : 0 < t₀ := lt_min (by norm_num) (div_pos hr (by linarith))
        have ht₀_le6 : t₀ ≤ 1 / 6 := min_le_left _ _
        have ht₀_leR : t₀ ≤ r / (6 * D_dist) := min_le_right _ _
        let y₀ : ℝ := (1 - 2 * t₀) * b.2 + t₀ * u_dir.2 + t₀ * v_other.2
        obtain ⟨s_max, hs_max, hAvoidS⟩ := hAvoidLinear y₀ Δ_y hΔ_ne (Q.map Prod.snd)
        let s₀ : ℝ := min (t₀ / 2) (s_max / 2)
        have hs₀_pos : 0 < s₀ := lt_min (by linarith) (by linarith)
        have hs₀_lt_t : s₀ < t₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
        have hs₀_lt_max : s₀ < s_max := lt_of_le_of_lt (min_le_right _ _) (by linarith)
        let x_star : ℝ × ℝ :=
          (1 - 2 * t₀ - s₀) • b + (t₀ + s₀) • u_dir + t₀ • v_other

        have hx_gen : ∀ q ∈ Q, x_star.2 ≠ q.2 := by
          intro q hq
          have hx2 : x_star.2 = y₀ + s₀ * Δ_y := by
            dsimp [x_star, y₀, Δ_y]; ring
          rw [hx2]
          exact hAvoidS s₀ hs₀_pos hs₀_lt_max q.2 (List.mem_map_of_mem hq)

        have hx_dist : dist x_star b < r := by
          rw [dist_eq_norm]
          have hsub : x_star - b = (t₀ + s₀) • (u_dir - b) + t₀ • (v_other - b) := by
            dsimp [x_star]; ext <;> simp <;> ring
          rw [hsub]
          have htri : ‖(t₀ + s₀) • (u_dir - b) + t₀ • (v_other - b)‖ ≤
              (t₀ + s₀) * dist u_dir b + t₀ * dist v_other b := by
            calc ‖(t₀ + s₀) • (u_dir - b) + t₀ • (v_other - b)‖
                ≤ ‖(t₀ + s₀) • (u_dir - b)‖ + ‖t₀ • (v_other - b)‖ := norm_add_le _ _
              _ = (t₀ + s₀) * dist u_dir b + t₀ * dist v_other b := by
                  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
                    Real.norm_of_nonneg (le_of_lt ht₀_pos), ← dist_eq_norm, ← dist_eq_norm]
          have hdu : dist u_dir b ≤ dist a b + dist c b := by
            dsimp [u_dir]; split_ifs <;>
              linarith [dist_nonneg (x := a) (y := b), dist_nonneg (x := c) (y := b)]
          have hdv : dist v_other b ≤ dist a b + dist c b := by
            dsimp [v_other]; split_ifs <;>
              linarith [dist_nonneg (x := a) (y := b), dist_nonneg (x := c) (y := b)]
          have h6D_pos : 0 < 6 * D_dist := by linarith
          have ht6 : t₀ * (6 * D_dist) ≤ r := (le_div_iff₀ h6D_pos).mp ht₀_leR
          have hsum_lt : dist a b + dist c b < D_dist := by dsimp [D_dist]; linarith
          nlinarith [dist_nonneg (x := u_dir) (y := b), dist_nonneg (x := v_other) (y := b)]

        have hx_int : x_star ∈ triInt2D (a, b, c) := by
          have hACB_ne : det2D (c - a) (b - a) ≠ 0 := by
            have hr_det : det2D (c - a) (b - a) = -det2D (b - a) (c - a) := by
              simp [det2D]; ring
            linarith
          have hIntEq : triInt2D (a, c, b) = triInt2D (a, b, c) := by
            have hS : ({a, c, b} : Set (ℝ × ℝ)) = {a, b, c} := by
              ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
            have hE : triEdges2D (a, c, b) = triEdges2D (a, b, c) := by
              ext z
              simp only [triEdges2D, Set.mem_union, segment_symm ℝ a c,
                segment_symm ℝ c b, segment_symm ℝ b a]
              tauto
            simp only [triInt2D, triHull2D, hS, hE]
          rw [← hIntEq]
          have hwb_pos : 0 < 1 - 2 * t₀ - s₀ := by linarith
          have hts_pos : 0 < t₀ + s₀ := by linarith
          dsimp [x_star, u_dir, v_other]
          split_ifs
          · have hRew : (1 - 2 * t₀ - s₀) • b + (t₀ + s₀) • c + t₀ • a =
                t₀ • a + (t₀ + s₀) • c + (1 - 2 * t₀ - s₀) • b := by abel
            rw [hRew]
            exact hMemTriInt (a, c, b) hACB_ne t₀ (t₀ + s₀) (1 - 2 * t₀ - s₀)
              ht₀_pos hts_pos hwb_pos (by ring)
          · have hRew : (1 - 2 * t₀ - s₀) • b + (t₀ + s₀) • a + t₀ • c =
                (t₀ + s₀) • a + t₀ • c + (1 - 2 * t₀ - s₀) • b := by abel
            rw [hRew]
            exact hMemTriInt (a, c, b) hACB_ne (t₀ + s₀) t₀ (1 - 2 * t₀ - s₀)
              hts_pos ht₀_pos hwb_pos (by ring)

        obtain ⟨hCA0, hNonInc0⟩ := hBall hx_dist
        have hwQ_sum : wRay Q x_star = ∑ k : Fin M, edgeCrossInt (qV k) (qN k) x_star := by
          unfold wRay
          rw [← Fin.sum_univ_def]
        have hwQ_eq : wRay Q x_star = wRay [a, b, c] x_star := by
          rw [hwQ_sum, Fintype.sum_eq_add ip i₀ hip_ne]
          · have hip_n : qN ip = b := hGetEq Q _ _ _ _ hip_succ
            rw [hip_n, hwRay3, hCA0, add_zero]
          · intro k ⟨hk_ip, hk_i0⟩
            exact hNonInc0 k hk_ip hk_i0
        have hwTri_neg1 : wRay [a, b, c] x_star = -1 :=
          (hTriWind a b c (-1) (Or.inr rfl) (by norm_num; linarith)).2.1 x_star hx_int
        have hw_nonneg : 0 ≤ wRay Q x_star := hNonneg x_star hx_gen
        omega
      · exact absurd hDet0 hDetNe0
      · exact hPos

    exact ⟨hSimp, i₀, hLexMax, hDetPos⟩

  
  
  
  refine ⟨hCarrierEq, ?_⟩
  intro Q_hat P_list hSimpHat hPNe hPDet hPDisj hPBdryMult hPIntMult
  obtain ⟨hBdrySubHat, σ, hσ_cases, hPWindσ⟩ :=
    hEulerSign Q_hat P_list hSimpHat hPNe hPDet hPDisj hPBdryMult hPIntMult
  let useRefl : Bool := decide (σ = -1)
  have hSignEq : (if useRefl then (-1 : ℤ) else 1) = σ := by
    dsimp [useRefl]
    rcases hσ_cases with rfl | rfl <;> decide
  have hPWind : ∀ x : ℝ × ℝ,
      ((P_list.map (fun P => wRay [P.1, P.2.1, P.2.2] x)).sum) =
        (if useRefl then (-1 : ℤ) else 1) * wRay Q_hat x := by
    intro x
    rw [hSignEq]
    exact hPWindσ x
  let Q_ori := Q_hat.map (zhpewApplyOri useRefl)
  have hSimpOri : IsSimplePoly2D Q_ori :=
    (hReflSimpAndEdges useRefl Q_hat hSimpHat).1
  have hNonnegOri : ∀ x : ℝ × ℝ, (∀ q ∈ Q_ori, x.2 ≠ q.2) → 0 ≤ wRay Q_ori x := by
    intro x hx
    let y := zhpewApplyOri useRefl x
    have hφy : zhpewApplyOri useRefl y = x := hOriInv useRefl x
    have hy_gen : ∀ q₀ ∈ Q_hat, y.2 ≠ q₀.2 := by
      intro q₀ hq₀ hEq
      have hφq_mem : zhpewApplyOri useRefl q₀ ∈ Q_ori := List.mem_map_of_mem hq₀
      have hx_eq : x.2 = (zhpewApplyOri useRefl q₀).2 := by
        rw [← hφy]
        cases useRefl <;> simp [zhpewApplyOri, hEq]
      exact hx _ hφq_mem hx_eq
    have hw_eq : wRay Q_ori x =
        (P_list.map (fun P => wRay [P.1, P.2.1, P.2.2] y)).sum := by
      dsimp [Q_ori]
      rw [← hφy, hReflWRayGeneric useRefl Q_hat y hy_gen, ← hPWind y]
    rw [hw_eq]
    apply List.sum_nonneg
    intro w hw
    rcases List.mem_map.mp hw with ⟨P, hP, rfl⟩
    rcases (hTriWind P.1 P.2.1 P.2.2 1 (Or.inl rfl)
      (by simpa using hPDet P hP)).2.2 rfl y with h0 | h1
    · omega
    · omega
  exact ⟨hBdrySubHat, useRefl, hPosOfNonneg Q_ori hSimpOri hNonnegOri, hPWind⟩


theorem zhpew_common_tri_refinement_2d : ZHPEWCommonTriRefinementProp :=
by
  classical
  let Tri2 := (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)

  
  have hBaryIff : ∀ (T : Tri2) (p : ℝ × ℝ),
      p ∈ triHull2D T ↔
        ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
          α • T.1 + β • T.2.1 + γ • T.2.2 = p := by
    intro T p
    constructor
    · intro hp
      let S : Set (ℝ × ℝ) := {q | ∃ α β γ : ℝ,
        0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
        α • T.1 + β • T.2.1 + γ • T.2.2 = q}
      have hSub : ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) ⊆ S := by
        intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl
        · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by ring, by simp⟩
        · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by ring, by simp⟩
        · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by ring, by simp⟩
      have hConv : Convex ℝ S := by
        rintro q₁ ⟨a₀, b₀, c₀, ha₀, hb₀, hc₀, hsum₀, rfl⟩
          q₂ ⟨a₁, b₁, c₁, ha₁, hb₁, hc₁, hsum₁, rfl⟩ s t hs ht hst
        refine ⟨s * a₀ + t * a₁, s * b₀ + t * b₁, s * c₀ + t * c₁,
          by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
        ext <;> simp <;> ring
      exact convexHull_min hSub hConv hp
    · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      have hV1 : T.1 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
      have hV2 : T.2.1 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
      have hV3 : T.2.2 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
      have hConvH : Convex ℝ (triHull2D T) := convex_convexHull ℝ _
      rcases eq_or_lt_of_le (add_nonneg hβ hγ) with hbg0 | hbg_pos
      · have hβ0 : β = 0 := by linarith
        have hγ0 : γ = 0 := by linarith
        have hα1 : α = 1 := by linarith
        rw [hα1, hβ0, hγ0]
        simpa using hV1
      · have hne : β + γ ≠ 0 := ne_of_gt hbg_pos
        let q : ℝ × ℝ := (β / (β + γ)) • T.2.1 + (γ / (β + γ)) • T.2.2
        have hq : q ∈ triHull2D T :=
          hConvH hV2 hV3 (div_nonneg hβ (le_of_lt hbg_pos))
            (div_nonneg hγ (le_of_lt hbg_pos)) (by field_simp [hne])
        have hcomb : α • T.1 + (β + γ) • q ∈ triHull2D T :=
          hConvH hV1 hq hα (le_of_lt hbg_pos) (by linarith)
        have hq_exp : α • T.1 + (β + γ) • q = α • T.1 + β • T.2.1 + γ • T.2.2 := by
          dsimp [q]
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hne,
            mul_div_cancel₀ _ hne, add_assoc]
        rwa [hq_exp] at hcomb

  have hDotAff2 : ∀ (n A B : ℝ × ℝ) (c u v : ℝ), u + v = 1 →
      dot2D n (u • A + v • B) - c = u * (dot2D n A - c) + v * (dot2D n B - c) := by
    intro n A B c u v huv
    have hc : c = (u + v) * c := by rw [huv, one_mul]
    unfold dot2D
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination -hc

  have hDotAff3 : ∀ (n X Y Z : ℝ × ℝ) (c α β γ : ℝ), α + β + γ = 1 →
      dot2D n (α • X + β • Y + γ • Z) - c =
        α * (dot2D n X - c) + β * (dot2D n Y - c) + γ * (dot2D n Z - c) := by
    intro n X Y Z c α β γ hsum
    have hc : c = (α + β + γ) * c := by rw [hsum, one_mul]
    unfold dot2D
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination -hc

  
  have hHalfSpec : ∀ (U : Tri2), 0 < det2D (U.2.1 - U.1) (U.2.2 - U.1) →
      let A := U.1; let B := U.2.1; let D := U.2.2
      let n1 : ℝ × ℝ := (-(B.2 - A.2), B.1 - A.1)
      let n2 : ℝ × ℝ := (-(D.2 - B.2), D.1 - B.1)
      let n3 : ℝ × ℝ := (-(A.2 - D.2), A.1 - D.1)
      (∀ p : ℝ × ℝ, p ∈ triHull2D U ↔
        (dot2D n1 A ≤ dot2D n1 p ∧ dot2D n2 B ≤ dot2D n2 p ∧ dot2D n3 D ≤ dot2D n3 p)) ∧
      (∀ p : ℝ × ℝ, p ∈ triInt2D U ↔
        (dot2D n1 A < dot2D n1 p ∧ dot2D n2 B < dot2D n2 p ∧ dot2D n3 D < dot2D n3 p)) := by
    intro U hΔ
    set A := U.1
    set B := U.2.1
    set D := U.2.2
    set Δ := det2D (B - A) (D - A)
    have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ
    let n1 : ℝ × ℝ := (-(B.2 - A.2), B.1 - A.1)
    let n2 : ℝ × ℝ := (-(D.2 - B.2), D.1 - B.1)
    let n3 : ℝ × ℝ := (-(A.2 - D.2), A.1 - D.1)
    have hl1A : dot2D n1 A - dot2D n1 A = 0 := sub_self _
    have hl1B : dot2D n1 B - dot2D n1 A = 0 := by dsimp [n1, dot2D]; ring
    have hl1D : dot2D n1 D - dot2D n1 A = Δ := by dsimp [n1, Δ, dot2D, det2D]; ring
    have hl2A : dot2D n2 A - dot2D n2 B = Δ := by dsimp [n2, Δ, dot2D, det2D]; ring
    have hl2B : dot2D n2 B - dot2D n2 B = 0 := sub_self _
    have hl2D : dot2D n2 D - dot2D n2 B = 0 := by dsimp [n2, dot2D]; ring
    have hl3A : dot2D n3 A - dot2D n3 D = 0 := by dsimp [n3, dot2D]; ring
    have hl3B : dot2D n3 B - dot2D n3 D = Δ := by dsimp [n3, Δ, dot2D, det2D]; ring
    have hl3D : dot2D n3 D - dot2D n3 D = 0 := sub_self _
    have hCram : ∀ p : ℝ × ℝ,
        let α := (dot2D n2 p - dot2D n2 B) / Δ
        let β := (dot2D n3 p - dot2D n3 D) / Δ
        let γ := (dot2D n1 p - dot2D n1 A) / Δ
        α + β + γ = 1 ∧ α • A + β • B + γ • D = p := by
      intro p
      have hSum : (dot2D n2 p - dot2D n2 B) + (dot2D n3 p - dot2D n3 D) +
          (dot2D n1 p - dot2D n1 A) = Δ := by
        dsimp [n1, n2, n3, Δ, dot2D, det2D]; ring
      have hC1 : (dot2D n2 p - dot2D n2 B) * A.1 + (dot2D n3 p - dot2D n3 D) * B.1 +
          (dot2D n1 p - dot2D n1 A) * D.1 = Δ * p.1 := by
        dsimp [n1, n2, n3, Δ, dot2D, det2D]; ring
      have hC2 : (dot2D n2 p - dot2D n2 B) * A.2 + (dot2D n3 p - dot2D n3 D) * B.2 +
          (dot2D n1 p - dot2D n1 A) * D.2 = Δ * p.2 := by
        dsimp [n1, n2, n3, Δ, dot2D, det2D]; ring
      refine ⟨?_, ?_⟩
      · calc (dot2D n2 p - dot2D n2 B) / Δ + (dot2D n3 p - dot2D n3 D) / Δ +
              (dot2D n1 p - dot2D n1 A) / Δ
            = ((dot2D n2 p - dot2D n2 B) + (dot2D n3 p - dot2D n3 D) +
                (dot2D n1 p - dot2D n1 A)) / Δ := by ring
          _ = Δ / Δ := by rw [hSum]
          _ = 1 := div_self hΔ_ne
      · ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          calc (dot2D n2 p - dot2D n2 B) / Δ * A.1 +
                (dot2D n3 p - dot2D n3 D) / Δ * B.1 +
                (dot2D n1 p - dot2D n1 A) / Δ * D.1
              = ((dot2D n2 p - dot2D n2 B) * A.1 + (dot2D n3 p - dot2D n3 D) * B.1 +
                  (dot2D n1 p - dot2D n1 A) * D.1) / Δ := by ring
            _ = (Δ * p.1) / Δ := by rw [hC1]
            _ = p.1 := mul_div_cancel_left₀ p.1 hΔ_ne
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          calc (dot2D n2 p - dot2D n2 B) / Δ * A.2 +
                (dot2D n3 p - dot2D n3 D) / Δ * B.2 +
                (dot2D n1 p - dot2D n1 A) / Δ * D.2
              = ((dot2D n2 p - dot2D n2 B) * A.2 + (dot2D n3 p - dot2D n3 D) * B.2 +
                  (dot2D n1 p - dot2D n1 A) * D.2) / Δ := by ring
            _ = (Δ * p.2) / Δ := by rw [hC2]
            _ = p.2 := mul_div_cancel_left₀ p.2 hΔ_ne
    have hHullIff : ∀ p : ℝ × ℝ, p ∈ triHull2D U ↔
        (dot2D n1 A ≤ dot2D n1 p ∧ dot2D n2 B ≤ dot2D n2 p ∧ dot2D n3 D ≤ dot2D n3 p) := by
      intro p
      constructor
      · intro hp
        obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := (hBaryIff U p).mp hp
        have h1 := hDotAff3 n1 A B D (dot2D n1 A) α β γ hsum
        have h2 := hDotAff3 n2 A B D (dot2D n2 B) α β γ hsum
        have h3 := hDotAff3 n3 A B D (dot2D n3 D) α β γ hsum
        rw [hl1A, hl1B, hl1D] at h1
        rw [hl2A, hl2B, hl2D] at h2
        rw [hl3A, hl3B, hl3D] at h3
        exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
      · rintro ⟨h1, h2, h3⟩
        obtain ⟨hSum, hEq⟩ := hCram p
        exact (hBaryIff U p).mpr ⟨_, _, _,
          div_nonneg (by linarith) (le_of_lt hΔ),
          div_nonneg (by linarith) (le_of_lt hΔ),
          div_nonneg (by linarith) (le_of_lt hΔ), hSum, hEq⟩
    refine ⟨hHullIff, fun p => ?_⟩
    constructor
    · rintro ⟨hp_hull, hp_not_edge⟩
      obtain ⟨h1, h2, h3⟩ := (hHullIff p).mp hp_hull
      obtain ⟨hSum, hEq⟩ := hCram p
      set α := (dot2D n2 p - dot2D n2 B) / Δ
      set β := (dot2D n3 p - dot2D n3 D) / Δ
      set γ := (dot2D n1 p - dot2D n1 A) / Δ
      have hα : 0 ≤ α := div_nonneg (by linarith) (le_of_lt hΔ)
      have hβ : 0 ≤ β := div_nonneg (by linarith) (le_of_lt hΔ)
      have hγ : 0 ≤ γ := div_nonneg (by linarith) (le_of_lt hΔ)
      refine ⟨?_, ?_, ?_⟩
      · by_contra hle
        have heq0 : dot2D n1 p - dot2D n1 A = 0 := by linarith
        have hγ0 : γ = 0 := by dsimp [γ]; rw [heq0, zero_div]
        apply hp_not_edge; left; left
        exact ⟨α, β, hα, hβ, by linarith, by rw [← hEq, hγ0, zero_smul, add_zero]⟩
      · by_contra hle
        have heq0 : dot2D n2 p - dot2D n2 B = 0 := by linarith
        have hα0 : α = 0 := by dsimp [α]; rw [heq0, zero_div]
        apply hp_not_edge; left; right
        exact ⟨β, γ, hβ, hγ, by linarith, by rw [← hEq, hα0, zero_smul, zero_add]⟩
      · by_contra hle
        have heq0 : dot2D n3 p - dot2D n3 D = 0 := by linarith
        have hβ0 : β = 0 := by dsimp [β]; rw [heq0, zero_div]
        apply hp_not_edge; right
        refine ⟨γ, α, hγ, hα, by linarith, ?_⟩
        rw [← hEq, hβ0, zero_smul, add_zero, add_comm]
    · rintro ⟨h1, h2, h3⟩
      refine ⟨(hHullIff p).mpr ⟨le_of_lt h1, le_of_lt h2, le_of_lt h3⟩, ?_⟩
      rintro ((⟨a, b, _, _, hab, rfl⟩ | ⟨a, b, _, _, hab, rfl⟩) | ⟨a, b, _, _, hab, rfl⟩)
      · have := hDotAff2 n1 A B (dot2D n1 A) a b hab
        rw [hl1A, hl1B] at this; linarith
      · have := hDotAff2 n2 B D (dot2D n2 B) a b hab
        rw [hl2B, hl2D] at this; linarith
      · have := hDotAff2 n3 D A (dot2D n3 D) a b hab
        rw [hl3D, hl3A] at this; linarith

  
  have hIntMono : ∀ (τ T : Tri2),
      0 < det2D (τ.2.1 - τ.1) (τ.2.2 - τ.1) →
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
      triHull2D τ ⊆ triHull2D T →
      triInt2D τ ⊆ triInt2D T := by
    intro τ T hτ hT hSub p hp
    set X := τ.1; set Y := τ.2.1; set Z := τ.2.2
    set Δτ := det2D (Y - X) (Z - X)
    have hΔτ_ne : Δτ ≠ 0 := ne_of_gt hτ
    obtain ⟨hp1, hp2, hp3⟩ := ((hHalfSpec τ hτ).2 p).mp hp
    let m1 : ℝ × ℝ := (-(Y.2 - X.2), Y.1 - X.1)
    let m2 : ℝ × ℝ := (-(Z.2 - Y.2), Z.1 - Y.1)
    let m3 : ℝ × ℝ := (-(X.2 - Z.2), X.1 - Z.1)
    let α := (dot2D m2 p - dot2D m2 Y) / Δτ
    let β := (dot2D m3 p - dot2D m3 Z) / Δτ
    let γ := (dot2D m1 p - dot2D m1 X) / Δτ
    have hα_pos : 0 < α := div_pos (by linarith) hτ
    have hβ_pos : 0 < β := div_pos (by linarith) hτ
    have hγ_pos : 0 < γ := div_pos (by linarith) hτ
    have hsum_τ : α + β + γ = 1 := by
      have hS : (dot2D m2 p - dot2D m2 Y) + (dot2D m3 p - dot2D m3 Z) +
          (dot2D m1 p - dot2D m1 X) = Δτ := by
        dsimp [m1, m2, m3, Δτ, dot2D, det2D]; ring
      calc α + β + γ
          = ((dot2D m2 p - dot2D m2 Y) + (dot2D m3 p - dot2D m3 Z) +
              (dot2D m1 p - dot2D m1 X)) / Δτ := by dsimp [α, β, γ]; ring
        _ = Δτ / Δτ := by rw [hS]
        _ = 1 := div_self hΔτ_ne
    have hp_eq : α • X + β • Y + γ • Z = p := by
      have hC1 : (dot2D m2 p - dot2D m2 Y) * X.1 + (dot2D m3 p - dot2D m3 Z) * Y.1 +
          (dot2D m1 p - dot2D m1 X) * Z.1 = Δτ * p.1 := by
        dsimp [m1, m2, m3, Δτ, dot2D, det2D]; ring
      have hC2 : (dot2D m2 p - dot2D m2 Y) * X.2 + (dot2D m3 p - dot2D m3 Z) * Y.2 +
          (dot2D m1 p - dot2D m1 X) * Z.2 = Δτ * p.2 := by
        dsimp [m1, m2, m3, Δτ, dot2D, det2D]; ring
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        calc α * X.1 + β * Y.1 + γ * Z.1
            = ((dot2D m2 p - dot2D m2 Y) * X.1 + (dot2D m3 p - dot2D m3 Z) * Y.1 +
                (dot2D m1 p - dot2D m1 X) * Z.1) / Δτ := by dsimp [α, β, γ]; ring
          _ = (Δτ * p.1) / Δτ := by rw [hC1]
          _ = p.1 := mul_div_cancel_left₀ p.1 hΔτ_ne
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        calc α * X.2 + β * Y.2 + γ * Z.2
            = ((dot2D m2 p - dot2D m2 Y) * X.2 + (dot2D m3 p - dot2D m3 Z) * Y.2 +
                (dot2D m1 p - dot2D m1 X) * Z.2) / Δτ := by dsimp [α, β, γ]; ring
          _ = (Δτ * p.2) / Δτ := by rw [hC2]
          _ = p.2 := mul_div_cancel_left₀ p.2 hΔτ_ne
    have hStrictNormal : ∀ (n : ℝ × ℝ) (c : ℝ),
        n ≠ (0, 0) →
        c ≤ dot2D n X → c ≤ dot2D n Y → c ≤ dot2D n Z →
        c < dot2D n p := by
      intro n c hn_ne hX hY hZ
      have haff : dot2D n p - c =
          α * (dot2D n X - c) + β * (dot2D n Y - c) + γ * (dot2D n Z - c) := by
        rw [← hp_eq]
        exact hDotAff3 n X Y Z c α β γ hsum_τ
      by_contra hle
      have hx0 : dot2D n X - c = 0 := by nlinarith
      have hy0 : dot2D n Y - c = 0 := by nlinarith
      have hz0 : dot2D n Z - c = 0 := by nlinarith
      have hn1 : n.1 * Δτ =
          ((dot2D n Y - c) - (dot2D n X - c)) * (Z.2 - X.2) -
          ((dot2D n Z - c) - (dot2D n X - c)) * (Y.2 - X.2) := by
        dsimp [Δτ, det2D, dot2D]; ring
      have hn2 : n.2 * Δτ =
          -((dot2D n Y - c) - (dot2D n X - c)) * (Z.1 - X.1) +
          ((dot2D n Z - c) - (dot2D n X - c)) * (Y.1 - X.1) := by
        dsimp [Δτ, det2D, dot2D]; ring
      rw [hx0, hy0, hz0] at hn1 hn2
      have hn1_0 : n.1 = 0 := by nlinarith
      have hn2_0 : n.2 = 0 := by nlinarith
      exact hn_ne (Prod.ext hn1_0 hn2_0)
    have hX_T : X ∈ triHull2D T := hSub (subset_convexHull ℝ _ (by simp [X]))
    have hY_T : Y ∈ triHull2D T := hSub (subset_convexHull ℝ _ (by simp [Y]))
    have hZ_T : Z ∈ triHull2D T := hSub (subset_convexHull ℝ _ (by simp [Z]))
    obtain ⟨hX1, hX2, hX3⟩ := ((hHalfSpec T hT).1 X).mp hX_T
    obtain ⟨hY1, hY2, hY3⟩ := ((hHalfSpec T hT).1 Y).mp hY_T
    obtain ⟨hZ1, hZ2, hZ3⟩ := ((hHalfSpec T hT).1 Z).mp hZ_T
    set A := T.1; set B := T.2.1; set D := T.2.2
    have hn1_ne : ((-(B.2 - A.2), B.1 - A.1) : ℝ × ℝ) ≠ (0, 0) := by
      intro h0
      have h1 : -(B.2 - A.2) = 0 := congrArg Prod.fst h0
      have h2 : B.1 - A.1 = 0 := congrArg Prod.snd h0
      have heq2 : B.2 - A.2 = 0 := by linarith
      unfold det2D at hT
      simp only [Prod.fst_sub, Prod.snd_sub] at hT
      rw [h2, heq2] at hT
      linarith
    have hn2_ne : ((-(D.2 - B.2), D.1 - B.1) : ℝ × ℝ) ≠ (0, 0) := by
      intro h0
      have h1 : -(D.2 - B.2) = 0 := congrArg Prod.fst h0
      have h2 : D.1 - B.1 = 0 := congrArg Prod.snd h0
      have heq1 : D.1 - A.1 = B.1 - A.1 := by linarith
      have heq2 : D.2 - A.2 = B.2 - A.2 := by linarith
      unfold det2D at hT
      simp only [Prod.fst_sub, Prod.snd_sub] at hT
      rw [heq1, heq2] at hT
      linarith
    have hn3_ne : ((-(A.2 - D.2), A.1 - D.1) : ℝ × ℝ) ≠ (0, 0) := by
      intro h0
      have h1 : -(A.2 - D.2) = 0 := congrArg Prod.fst h0
      have h2 : A.1 - D.1 = 0 := congrArg Prod.snd h0
      have heq1 : D.1 - A.1 = 0 := by linarith
      have heq2 : D.2 - A.2 = 0 := by linarith
      unfold det2D at hT
      simp only [Prod.fst_sub, Prod.snd_sub] at hT
      rw [heq1, heq2] at hT
      linarith
    exact ((hHalfSpec T hT).2 p).mpr
      ⟨hStrictNormal _ _ hn1_ne hX1 hY1 hZ1,
       hStrictNormal _ _ hn2_ne hX2 hY2 hZ2,
       hStrictNormal _ _ hn3_ne hX3 hY3 hZ3⟩

  
  have hClipHalfSpec : ∀ (n : ℝ × ℝ) (c : ℝ) (T : Tri2),
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
      let L := clipTriHalfPlane2D n c T
      (∀ τ ∈ L, 0 < det2D (τ.2.1 - τ.1) (τ.2.2 - τ.1)) ∧
      List.Pairwise (fun τ₁ τ₂ => Disjoint (triInt2D τ₁) (triInt2D τ₂)) L ∧
      (∀ τ ∈ L, triHull2D τ ⊆ triHull2D T ∧ ∀ p ∈ triHull2D τ, c ≤ dot2D n p) ∧
      (∀ p ∈ triHull2D T, c < dot2D n p → ∃ τ ∈ L, p ∈ triHull2D τ) := by
    intro n c T hT
    have hSubAndHalf : ∀ (S τ : Tri2),
        τ.1 ∈ triHull2D S → τ.2.1 ∈ triHull2D S → τ.2.2 ∈ triHull2D S →
        c ≤ dot2D n τ.1 → c ≤ dot2D n τ.2.1 → c ≤ dot2D n τ.2.2 →
        triHull2D τ ⊆ triHull2D S ∧ ∀ p ∈ triHull2D τ, c ≤ dot2D n p := by
      intro S τ hv1 hv2 hv3 hc1 hc2 hc3
      refine ⟨convexHull_min ?_ (convex_convexHull ℝ _), fun p hp => ?_⟩
      · intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl <;> assumption
      · obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := (hBaryIff τ p).mp hp
        have haff := hDotAff3 n τ.1 τ.2.1 τ.2.2 c α β γ hsum
        nlinarith
    have hCutProps : ∀ (S : Tri2) (A B : ℝ × ℝ),
        A ∈ triHull2D S → B ∈ triHull2D S →
        ((0 < dot2D n A - c ∧ dot2D n B - c < 0) ∨ (dot2D n A - c < 0 ∧ 0 < dot2D n B - c)) →
        let la := dot2D n A - c
        let lb := dot2D n B - c
        let t := la / (la - lb)
        0 < t ∧ 0 < 1 - t ∧
        clipEdgeCut2D n c A B ∈ triHull2D S ∧
        dot2D n (clipEdgeCut2D n c A B) - c = 0 := by
      intro S A B hA hB hOpp
      set la := dot2D n A - c
      set lb := dot2D n B - c
      set t := la / (la - lb)
      have hne : la - lb ≠ 0 := by
        rcases hOpp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      have ht_pos : 0 < t := by
        rcases hOpp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact div_pos h1 (by linarith)
        · have hne' : lb - la ≠ 0 := by linarith
          have heq : t = (-la) / (lb - la) := by dsimp [t]; field_simp [hne, hne']; ring
          rw [heq]; exact div_pos (by linarith) (by linarith)
      have h1t_eq : 1 - t = (-lb) / (la - lb) := by
        dsimp [t]; field_simp [hne]; ring
      have h1t_pos : 0 < 1 - t := by
        rw [h1t_eq]
        rcases hOpp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact div_pos (by linarith) (by linarith)
        · have hne' : lb - la ≠ 0 := by linarith
          have heq : (-lb) / (la - lb) = lb / (lb - la) := by field_simp [hne, hne']; ring
          rw [heq]; exact div_pos h2 (by linarith)
      have hCutMem : clipEdgeCut2D n c A B ∈ triHull2D S :=
        (convex_convexHull ℝ _) hA hB (le_of_lt h1t_pos) (le_of_lt ht_pos) (by ring)
      have hCutZero : dot2D n (clipEdgeCut2D n c A B) - c = 0 := by
        change dot2D n ((1 - t) • A + t • B) - c = 0
        rw [hDotAff2 n A B c (1 - t) t (by ring), h1t_eq]
        dsimp [t]; field_simp [hne]; ring
      exact ⟨ht_pos, h1t_pos, hCutMem, hCutZero⟩

    have hCanSpec : ∀ (S : Tri2) (L : List Tri2),
        0 < det2D (S.2.1 - S.1) (S.2.2 - S.1) →
        clipTriCanonical2D n c S = some L →
        (∀ τ ∈ L, 0 < det2D (τ.2.1 - τ.1) (τ.2.2 - τ.1)) ∧
        List.Pairwise (fun τ₁ τ₂ => Disjoint (triInt2D τ₁) (triInt2D τ₂)) L ∧
        (∀ τ ∈ L, triHull2D τ ⊆ triHull2D S ∧ ∀ p ∈ triHull2D τ, c ≤ dot2D n p) ∧
        (∀ p ∈ triHull2D S, c ≤ dot2D n p → ∃ τ ∈ L, p ∈ triHull2D τ) := by
      intro S L hS hCan
      set X := S.1; set Y := S.2.1; set Z := S.2.2
      set lx := dot2D n X - c
      set ly := dot2D n Y - c
      set lz := dot2D n Z - c
      have hX_mem : X ∈ triHull2D S := subset_convexHull ℝ _ (by simp [X])
      have hY_mem : Y ∈ triHull2D S := subset_convexHull ℝ _ (by simp [Y])
      have hZ_mem : Z ∈ triHull2D S := subset_convexHull ℝ _ (by simp [Z])
      dsimp only [clipTriCanonical2D] at hCan
      simp only [decide_eq_true_eq] at hCan
      split_ifs at hCan with hB1 hB2 hB3 hB4
      · 
        injection hCan with hL_eq; subst hL_eq
        rcases hB1 with ⟨hlx0, hly_pos, hlz_neg⟩
        obtain ⟨ht_pos, _, hP_mem, hP_zero⟩ :=
          hCutProps S Y Z hY_mem hZ_mem (Or.inl ⟨hly_pos, hlz_neg⟩)
        set P := clipEdgeCut2D n c Y Z
        set t := ly / (ly - lz)
        have ht_ne : t ≠ 0 := ne_of_gt ht_pos
        have hne_yz : ly - lz ≠ 0 := by linarith
        have hDetP : det2D (Y - X) (P - X) = t * det2D (Y - X) (Z - X) := by
          change det2D (Y - X) (((1 - t) • Y + t • Z) - X) = t * det2D (Y - X) (Z - X)
          unfold det2D; simp; ring
        refine ⟨?_, List.pairwise_singleton _ _, ?_, ?_⟩
        · intro τ hτ; rw [List.mem_singleton.mp hτ]
          change 0 < det2D (Y - X) (P - X)
          rw [hDetP]; exact mul_pos ht_pos hS
        · intro τ hτ; rw [List.mem_singleton.mp hτ]
          exact hSubAndHalf S (X, Y, P) hX_mem hY_mem hP_mem
            (by linarith) (by linarith) (by linarith)
        · intro p hp hcp
          obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := (hBaryIff S p).mp hp
          have hlp : 0 ≤ β * ly + γ * lz := by
            have h := hDotAff3 n X Y Z c α β γ hsum
            change dot2D n (α • X + β • Y + γ • Z) - c = α * lx + β * ly + γ * lz at h
            have hlx0' : lx = 0 := hlx0
            rw [hlx0', mul_zero, zero_add] at h
            have hcp' : c ≤ dot2D n (α • X + β • Y + γ • Z) := hcp
            linarith
          let w0 := α
          let w2 := γ / t
          let w1 := β + γ - w2
          have hw2_nn : 0 ≤ w2 := div_nonneg hγ (le_of_lt ht_pos)
          have hw2_t : w2 * t = γ := div_mul_cancel₀ γ ht_ne
          have ht_rel : t * (ly - lz) = ly := div_mul_cancel₀ ly hne_yz
          have hw1_ly : w1 * ly = β * ly + γ * lz := by
            calc w1 * ly = (β + γ) * ly - w2 * (t * (ly - lz)) := by rw [ht_rel]; dsimp [w1]; ring
              _ = (β + γ) * ly - (w2 * t) * (ly - lz) := by ring
              _ = β * ly + γ * lz := by rw [hw2_t]; ring
          have hw1_nn : 0 ≤ w1 := by nlinarith
          refine ⟨(X, Y, P), List.mem_singleton_self _,
            (hBaryIff (X, Y, P) _).mpr ⟨w0, w1, w2, hα, hw1_nn, hw2_nn,
              by dsimp [w0, w1]; linarith [hsum], ?_⟩⟩
          change w0 • X + w1 • Y + w2 • ((1 - t) • Y + t • Z) = α • X + β • Y + γ • Z
          have hy_c : w1 + w2 * (1 - t) = β := by dsimp [w1]; linarith [hw2_t]
          ext
          · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
            linear_combination Y.1 * hy_c + Z.1 * hw2_t
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            linear_combination Y.2 * hy_c + Z.2 * hw2_t
      · 
        injection hCan with hL_eq; subst hL_eq
        rcases hB2 with ⟨hlx0, hly_neg, hlz_pos⟩
        obtain ⟨_, h1t_pos, hP_mem, hP_zero⟩ :=
          hCutProps S Y Z hY_mem hZ_mem (Or.inr ⟨hly_neg, hlz_pos⟩)
        set P := clipEdgeCut2D n c Y Z
        set t := ly / (ly - lz)
        have h1t_ne : 1 - t ≠ 0 := ne_of_gt h1t_pos
        have hne_yz : ly - lz ≠ 0 := by linarith
        have hDetP : det2D (P - X) (Z - X) = (1 - t) * det2D (Y - X) (Z - X) := by
          change det2D (((1 - t) • Y + t • Z) - X) (Z - X) = (1 - t) * det2D (Y - X) (Z - X)
          unfold det2D; simp; ring
        refine ⟨?_, List.pairwise_singleton _ _, ?_, ?_⟩
        · intro τ hτ; rw [List.mem_singleton.mp hτ]
          change 0 < det2D (P - X) (Z - X)
          rw [hDetP]; exact mul_pos h1t_pos hS
        · intro τ hτ; rw [List.mem_singleton.mp hτ]
          exact hSubAndHalf S (X, P, Z) hX_mem hP_mem hZ_mem
            (by linarith) (by linarith) (by linarith)
        · intro p hp hcp
          obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := (hBaryIff S p).mp hp
          have hlp : 0 ≤ β * ly + γ * lz := by
            have h := hDotAff3 n X Y Z c α β γ hsum
            change dot2D n (α • X + β • Y + γ • Z) - c = α * lx + β * ly + γ * lz at h
            have hlx0' : lx = 0 := hlx0
            rw [hlx0', mul_zero, zero_add] at h
            have hcp' : c ≤ dot2D n (α • X + β • Y + γ • Z) := hcp
            linarith
          let w0 := α
          let w1 := β / (1 - t)
          let w2 := β + γ - w1
          have hw1_nn : 0 ≤ w1 := div_nonneg hβ (le_of_lt h1t_pos)
          have hw1_1t : w1 * (1 - t) = β := div_mul_cancel₀ β h1t_ne
          have h1t_rel : (1 - t) * (lz - ly) = lz := by
            dsimp [t]; field_simp [hne_yz]; ring
          have hw2_lz : w2 * lz = β * ly + γ * lz := by
            calc w2 * lz = (β + γ) * lz - w1 * ((1 - t) * (lz - ly)) := by rw [h1t_rel]; dsimp [w2]; ring
              _ = (β + γ) * lz - (w1 * (1 - t)) * (lz - ly) := by ring
              _ = β * ly + γ * lz := by rw [hw1_1t]; ring
          have hw2_nn : 0 ≤ w2 := by nlinarith
          refine ⟨(X, P, Z), List.mem_singleton_self _,
            (hBaryIff (X, P, Z) _).mpr ⟨w0, w1, w2, hα, hw1_nn, hw2_nn,
              by dsimp [w0, w2]; linarith [hsum], ?_⟩⟩
          change w0 • X + w1 • ((1 - t) • Y + t • Z) + w2 • Z = α • X + β • Y + γ • Z
          have hz_c : w1 * t + w2 = γ := by dsimp [w2]; linarith [hw1_1t]
          ext
          · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
            linear_combination Y.1 * hw1_1t + Z.1 * hz_c
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            linear_combination Y.2 * hw1_1t + Z.2 * hz_c
      · 
        injection hCan with hL_eq; subst hL_eq
        rcases hB3 with ⟨hlx_pos, hly_neg, hlz_neg⟩
        obtain ⟨ht1_pos, _, hP1_mem, hP1_zero⟩ :=
          hCutProps S X Y hX_mem hY_mem (Or.inl ⟨hlx_pos, hly_neg⟩)
        obtain ⟨ht2_pos, _, hP2_mem, hP2_zero⟩ :=
          hCutProps S X Z hX_mem hZ_mem (Or.inl ⟨hlx_pos, hlz_neg⟩)
        set P1 := clipEdgeCut2D n c X Y
        set P2 := clipEdgeCut2D n c X Z
        set t1 := lx / (lx - ly)
        set t2 := lx / (lx - lz)
        have ht1_ne : t1 ≠ 0 := ne_of_gt ht1_pos
        have ht2_ne : t2 ≠ 0 := ne_of_gt ht2_pos
        have hne_xy : lx - ly ≠ 0 := by linarith
        have hne_xz : lx - lz ≠ 0 := by linarith
        have hDetP : det2D (P1 - X) (P2 - X) = t1 * t2 * det2D (Y - X) (Z - X) := by
          change det2D (((1 - t1) • X + t1 • Y) - X) (((1 - t2) • X + t2 • Z) - X) =
            t1 * t2 * det2D (Y - X) (Z - X)
          unfold det2D; simp; ring
        refine ⟨?_, List.pairwise_singleton _ _, ?_, ?_⟩
        · intro τ hτ; rw [List.mem_singleton.mp hτ]
          change 0 < det2D (P1 - X) (P2 - X)
          rw [hDetP]; exact mul_pos (mul_pos ht1_pos ht2_pos) hS
        · intro τ hτ; rw [List.mem_singleton.mp hτ]
          exact hSubAndHalf S (X, P1, P2) hX_mem hP1_mem hP2_mem
            (by linarith) (by linarith) (by linarith)
        · intro p hp hcp
          obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := (hBaryIff S p).mp hp
          have hlp : 0 ≤ α * lx + β * ly + γ * lz := by
            have := hDotAff3 n X Y Z c α β γ hsum
            linarith
          let w1 := β / t1
          let w2 := γ / t2
          let w0 := 1 - w1 - w2
          have hw1_nn : 0 ≤ w1 := div_nonneg hβ (le_of_lt ht1_pos)
          have hw2_nn : 0 ≤ w2 := div_nonneg hγ (le_of_lt ht2_pos)
          have hw1_t1 : w1 * t1 = β := div_mul_cancel₀ β ht1_ne
          have hw2_t2 : w2 * t2 = γ := div_mul_cancel₀ γ ht2_ne
          have ht1_rel : t1 * (lx - ly) = lx := div_mul_cancel₀ lx hne_xy
          have ht2_rel : t2 * (lx - lz) = lx := div_mul_cancel₀ lx hne_xz
          have hw0_lx : w0 * lx = α * lx + β * ly + γ * lz := by
            calc w0 * lx
                = (α + β + γ) * lx - w1 * (t1 * (lx - ly)) - w2 * (t2 * (lx - lz)) := by
                    rw [hsum, ht1_rel, ht2_rel]; dsimp [w0]; ring
              _ = (α + β + γ) * lx - (w1 * t1) * (lx - ly) - (w2 * t2) * (lx - lz) := by ring
              _ = α * lx + β * ly + γ * lz := by rw [hw1_t1, hw2_t2]; ring
          have hw0_nn : 0 ≤ w0 := by nlinarith
          refine ⟨(X, P1, P2), List.mem_singleton_self _,
            (hBaryIff (X, P1, P2) _).mpr ⟨w0, w1, w2, hw0_nn, hw1_nn, hw2_nn, by dsimp [w0]; ring, ?_⟩⟩
          change w0 • X + w1 • ((1 - t1) • X + t1 • Y) + w2 • ((1 - t2) • X + t2 • Z) =
            α • X + β • Y + γ • Z
          have hx_c : w0 + w1 * (1 - t1) + w2 * (1 - t2) = α := by
            dsimp [w0]; linarith [hw1_t1, hw2_t2, hsum]
          ext
          · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
            linear_combination X.1 * hx_c + Y.1 * hw1_t1 + Z.1 * hw2_t2
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            linear_combination X.2 * hx_c + Y.2 * hw1_t1 + Z.2 * hw2_t2
      · 
        injection hCan with hL_eq; subst hL_eq
        rcases hB4 with ⟨hlx_neg, hly_pos, hlz_pos⟩
        obtain ⟨ht1_pos, h1t1_pos, hP1_mem, hP1_zero⟩ :=
          hCutProps S X Y hX_mem hY_mem (Or.inr ⟨hlx_neg, hly_pos⟩)
        obtain ⟨ht2_pos, h1t2_pos, hP2_mem, hP2_zero⟩ :=
          hCutProps S X Z hX_mem hZ_mem (Or.inr ⟨hlx_neg, hlz_pos⟩)
        set P1 := clipEdgeCut2D n c X Y
        set P2 := clipEdgeCut2D n c X Z
        set t1 := lx / (lx - ly)
        set t2 := lx / (lx - lz)
        have ht1_ne : t1 ≠ 0 := ne_of_gt ht1_pos
        have h1t1_ne : 1 - t1 ≠ 0 := ne_of_gt h1t1_pos
        have h1t2_ne : 1 - t2 ≠ 0 := ne_of_gt h1t2_pos
        have hne_xy : lx - ly ≠ 0 := by linarith
        have hne_xz : lx - lz ≠ 0 := by linarith
        have hDet1 : 0 < det2D (Y - P1) (Z - P1) := by
          have hEq : det2D (Y - P1) (Z - P1) = (1 - t1) * det2D (Y - X) (Z - X) := by
            change det2D (Y - ((1 - t1) • X + t1 • Y)) (Z - ((1 - t1) • X + t1 • Y)) =
              (1 - t1) * det2D (Y - X) (Z - X)
            unfold det2D; simp; ring
          rw [hEq]; exact mul_pos h1t1_pos hS
        have hDet2 : 0 < det2D (Z - P1) (P2 - P1) := by
          have hEq : det2D (Z - P1) (P2 - P1) = t1 * (1 - t2) * det2D (Y - X) (Z - X) := by
            change det2D (Z - ((1 - t1) • X + t1 • Y))
              (((1 - t2) • X + t2 • Z) - ((1 - t1) • X + t1 • Y)) =
              t1 * (1 - t2) * det2D (Y - X) (Z - X)
            unfold det2D; simp; ring
          rw [hEq]; exact mul_pos (mul_pos ht1_pos h1t2_pos) hS
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro τ hτ
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
          rcases hτ with rfl | rfl
          · exact hDet1
          · exact hDet2
        · rw [List.pairwise_cons]
          refine ⟨fun τ hτ => ?_, List.pairwise_singleton _ _⟩
          rw [List.mem_singleton.mp hτ, Set.disjoint_left]
          intro q hq1 hq2
          have hi1 := (((hHalfSpec (P1, Y, Z) hDet1).2 q).mp hq1).2.2
          have hi2 := (((hHalfSpec (P1, Z, P2) hDet2).2 q).mp hq2).1
          have hsum_zero :
              (dot2D (-(P1.2 - Z.2), P1.1 - Z.1) q - dot2D (-(P1.2 - Z.2), P1.1 - Z.1) Z) +
              (dot2D (-(Z.2 - P1.2), Z.1 - P1.1) q - dot2D (-(Z.2 - P1.2), Z.1 - P1.1) P1) = 0 := by
            unfold dot2D; ring
          linarith
        · intro τ hτ
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
          rcases hτ with rfl | rfl
          · exact hSubAndHalf S (P1, Y, Z) hP1_mem hY_mem hZ_mem
              (by linarith) (by linarith) (by linarith)
          · exact hSubAndHalf S (P1, Z, P2) hP1_mem hZ_mem hP2_mem
              (by linarith) (by linarith) (by linarith)
        · intro p hp hcp
          obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := (hBaryIff S p).mp hp
          have hlp : 0 ≤ α * lx + β * ly + γ * lz := by
            have := hDotAff3 n X Y Z c α β γ hsum
            linarith
          by_cases hsub : 0 ≤ α * lx + β * ly
          · 
            let w0 := α / (1 - t1)
            let w1 := α + β - w0
            let w2 := γ
            have hw0_nn : 0 ≤ w0 := div_nonneg hα (le_of_lt h1t1_pos)
            have hw0_1t1 : w0 * (1 - t1) = α := div_mul_cancel₀ α h1t1_ne
            have h1t1_rel : (1 - t1) * (ly - lx) = ly := by
              dsimp [t1]; field_simp [hne_xy]; ring
            have hw1_ly : w1 * ly = α * lx + β * ly := by
              calc w1 * ly = (α + β) * ly - w0 * ((1 - t1) * (ly - lx)) := by
                    rw [h1t1_rel]; dsimp [w1]; ring
                _ = (α + β) * ly - (w0 * (1 - t1)) * (ly - lx) := by ring
                _ = α * lx + β * ly := by rw [hw0_1t1]; ring
            have hw1_nn : 0 ≤ w1 := by nlinarith
            refine ⟨(P1, Y, Z), List.mem_cons_self,
              (hBaryIff (P1, Y, Z) _).mpr ⟨w0, w1, w2, hw0_nn, hw1_nn, hγ,
                by dsimp [w1, w2]; linarith [hsum], ?_⟩⟩
            change w0 • ((1 - t1) • X + t1 • Y) + w1 • Y + w2 • Z = α • X + β • Y + γ • Z
            have hy_c : w0 * t1 + w1 = β := by dsimp [w1]; linarith [hw0_1t1]
            ext
            · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
              linear_combination X.1 * hw0_1t1 + Y.1 * hy_c
            · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
              linear_combination X.2 * hw0_1t1 + Y.2 * hy_c
          · 
            replace hsub : α * lx + β * ly < 0 := lt_of_not_ge hsub
            let w0 := β / t1
            let α2 := α - w0 * (1 - t1)
            let w2 := α2 / (1 - t2)
            let w1 := 1 - w0 - w2
            have hw0_nn : 0 ≤ w0 := div_nonneg hβ (le_of_lt ht1_pos)
            have hw0_t1 : w0 * t1 = β := div_mul_cancel₀ β ht1_ne
            have ht1_cross : (1 - t1) * lx = -t1 * ly := by
              dsimp [t1]; field_simp [hne_xy]; ring
            have hα2_lx : α2 * lx = α * lx + β * ly := by
              calc α2 * lx = α * lx - w0 * ((1 - t1) * lx) := by dsimp [α2]; ring
                _ = α * lx - w0 * (-t1 * ly) := by rw [ht1_cross]
                _ = α * lx + (w0 * t1) * ly := by ring
                _ = α * lx + β * ly := by rw [hw0_t1]
            have hα2_nn : 0 ≤ α2 := by nlinarith
            have hw2_nn : 0 ≤ w2 := div_nonneg hα2_nn (le_of_lt h1t2_pos)
            have hw2_1t2 : w2 * (1 - t2) = α2 := div_mul_cancel₀ α2 h1t2_ne
            have h1t2_rel : (1 - t2) * (lz - lx) = lz := by
              dsimp [t2]; field_simp [hne_xz]; ring
            have h1w0_eq : 1 - w0 = γ + α2 := by
              dsimp [α2]; linarith [hsum, hw0_t1]
            have hw1_lz : w1 * lz = α * lx + β * ly + γ * lz := by
              calc w1 * lz = (1 - w0) * lz - w2 * ((1 - t2) * (lz - lx)) := by
                    rw [h1t2_rel]; dsimp [w1]; ring
                _ = (γ + α2) * lz - (w2 * (1 - t2)) * (lz - lx) := by rw [h1w0_eq]; ring
                _ = γ * lz + α2 * lx := by rw [hw2_1t2]; ring
                _ = α * lx + β * ly + γ * lz := by rw [hα2_lx]; ring
            have hw1_nn : 0 ≤ w1 := by nlinarith
            refine ⟨(P1, Z, P2), List.mem_cons_of_mem _ List.mem_cons_self,
              (hBaryIff (P1, Z, P2) _).mpr ⟨w0, w1, w2, hw0_nn, hw1_nn, hw2_nn,
                by dsimp [w1]; ring, ?_⟩⟩
            change w0 • ((1 - t1) • X + t1 • Y) + w1 • Z + w2 • ((1 - t2) • X + t2 • Z) =
              α • X + β • Y + γ • Z
            have hx_c : w0 * (1 - t1) + w2 * (1 - t2) = α := by
              dsimp [α2] at hw2_1t2; linarith
            have hz_c : w1 + w2 * t2 = γ := by
              dsimp [w1]; linarith [h1w0_eq, hw2_1t2]
            ext
            · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
              linear_combination X.1 * hx_c + Y.1 * hw0_t1 + Z.1 * hz_c
            · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
              linear_combination X.2 * hx_c + Y.2 * hw0_t1 + Z.2 * hz_c

    
    have hRotDet : ∀ S : Tri2,
        det2D ((rotTri2D S).2.1 - (rotTri2D S).1) ((rotTri2D S).2.2 - (rotTri2D S).1) =
          det2D (S.2.1 - S.1) (S.2.2 - S.1) := by
      intro S; unfold rotTri2D det2D; simp only [Prod.fst_sub, Prod.snd_sub]; ring
    have hRotHull : ∀ S : Tri2, triHull2D (rotTri2D S) = triHull2D S := by
      intro S; unfold triHull2D rotTri2D
      congr 1; ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hCanNone : ∀ S : Tri2, clipTriCanonical2D n c S = none →
        let la := dot2D n S.1 - c
        let lb := dot2D n S.2.1 - c
        let lc := dot2D n S.2.2 - c
        ¬ (la = 0 ∧ 0 < lb ∧ lc < 0) ∧ ¬ (la = 0 ∧ lb < 0 ∧ 0 < lc) ∧
        ¬ (0 < la ∧ lb < 0 ∧ lc < 0) ∧ ¬ (la < 0 ∧ 0 < lb ∧ 0 < lc) := by
      intro S hNone
      dsimp only [clipTriCanonical2D] at hNone
      simp only [decide_eq_true_eq] at hNone
      split_ifs at hNone with h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    have hCanSome : ∀ S : Tri2,
        (((dot2D n S.1 - c = 0 ∧ 0 < dot2D n S.2.1 - c ∧ dot2D n S.2.2 - c < 0) ∨
          (dot2D n S.1 - c = 0 ∧ dot2D n S.2.1 - c < 0 ∧ 0 < dot2D n S.2.2 - c) ∨
          (0 < dot2D n S.1 - c ∧ dot2D n S.2.1 - c < 0 ∧ dot2D n S.2.2 - c < 0) ∨
          (dot2D n S.1 - c < 0 ∧ 0 < dot2D n S.2.1 - c ∧ 0 < dot2D n S.2.2 - c))) →
        ∃ L, clipTriCanonical2D n c S = some L := by
      intro S hOr
      dsimp only [clipTriCanonical2D]
      simp only [decide_eq_true_eq]
      split_ifs with h1 h2 h3 h4
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exfalso; tauto

    dsimp only [clipTriHalfPlane2D]
    simp only [decide_eq_true_eq]
    set lx := dot2D n T.1 - c
    set ly := dot2D n T.2.1 - c
    set lz := dot2D n T.2.2 - c
    split_ifs with hAllPos hAllNeg
    · refine ⟨?_, List.pairwise_singleton _ _, ?_, ?_⟩
      · intro τ hτ; rw [List.mem_singleton.mp hτ]; exact hT
      · intro τ hτ; rw [List.mem_singleton.mp hτ]
        exact hSubAndHalf T T
          (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp))
          (by linarith [hAllPos.1]) (by linarith [hAllPos.2.1]) (by linarith [hAllPos.2.2])
      · intro p hp _; exact ⟨T, List.mem_singleton_self _, hp⟩
    · refine ⟨by simp, List.Pairwise.nil, by simp, ?_⟩
      intro p hp hlt
      obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := (hBaryIff T p).mp hp
      have haff := hDotAff3 n T.1 T.2.1 T.2.2 c α β γ hsum
      exfalso; nlinarith [hAllNeg.1, hAllNeg.2.1, hAllNeg.2.2]
    · cases h0 : clipTriCanonical2D n c T with
      | some L =>
        obtain ⟨h1, h2, h3, h4⟩ := hCanSpec T L hT h0
        exact ⟨h1, h2, h3, fun p hp hlt => h4 p hp (le_of_lt hlt)⟩
      | none =>
        cases h1 : clipTriCanonical2D n c (rotTri2D T) with
        | some L =>
          have hT1 : 0 < det2D ((rotTri2D T).2.1 - (rotTri2D T).1)
              ((rotTri2D T).2.2 - (rotTri2D T).1) := by rwa [hRotDet]
          obtain ⟨hc1, hc2, hc3, hc4⟩ := hCanSpec (rotTri2D T) L hT1 h1
          rw [hRotHull] at hc3 hc4
          exact ⟨hc1, hc2, hc3, fun p hp hlt => hc4 p hp (le_of_lt hlt)⟩
        | none =>
          obtain ⟨hn0_1, hn0_2, hn0_3, hn0_4⟩ := hCanNone T h0
          obtain ⟨hn1_1, hn1_2, hn1_3, hn1_4⟩ := hCanNone (rotTri2D T) h1
          change ¬ (lx = 0 ∧ 0 < ly ∧ lz < 0) at hn0_1
          change ¬ (lx = 0 ∧ ly < 0 ∧ 0 < lz) at hn0_2
          change ¬ (0 < lx ∧ ly < 0 ∧ lz < 0) at hn0_3
          change ¬ (lx < 0 ∧ 0 < ly ∧ 0 < lz) at hn0_4
          change ¬ (ly = 0 ∧ 0 < lz ∧ lx < 0) at hn1_1
          change ¬ (ly = 0 ∧ lz < 0 ∧ 0 < lx) at hn1_2
          change ¬ (0 < ly ∧ lz < 0 ∧ lx < 0) at hn1_3
          change ¬ (ly < 0 ∧ 0 < lz ∧ 0 < lx) at hn1_4
          have hRot2Or :
              (lz = 0 ∧ 0 < lx ∧ ly < 0) ∨ (lz = 0 ∧ lx < 0 ∧ 0 < ly) ∨
              (0 < lz ∧ lx < 0 ∧ ly < 0) ∨ (lz < 0 ∧ 0 < lx ∧ 0 < ly) := by
            rcases lt_trichotomy lx 0 with hx | hx | hx <;>
              rcases lt_trichotomy ly 0 with hy | hy | hy <;>
              rcases lt_trichotomy lz 0 with hz | hz | hz
            · exfalso; exact hAllNeg ⟨le_of_lt hx, le_of_lt hy, le_of_lt hz⟩
            · exfalso; exact hAllNeg ⟨le_of_lt hx, le_of_lt hy, le_of_eq hz⟩
            · exact Or.inr (Or.inr (Or.inl ⟨hz, hx, hy⟩))
            · exfalso; exact hAllNeg ⟨le_of_lt hx, le_of_eq hy, le_of_lt hz⟩
            · exfalso; exact hAllNeg ⟨le_of_lt hx, le_of_eq hy, le_of_eq hz⟩
            · exfalso; exact hn1_1 ⟨hy, hz, hx⟩
            · exfalso; exact hn1_3 ⟨hy, hz, hx⟩
            · exact Or.inr (Or.inl ⟨hz, hx, hy⟩)
            · exfalso; exact hn0_4 ⟨hx, hy, hz⟩
            · exfalso; exact hAllNeg ⟨le_of_eq hx, le_of_lt hy, le_of_lt hz⟩
            · exfalso; exact hAllNeg ⟨le_of_eq hx, le_of_lt hy, le_of_eq hz⟩
            · exfalso; exact hn0_2 ⟨hx, hy, hz⟩
            · exfalso; exact hAllNeg ⟨le_of_eq hx, le_of_eq hy, le_of_lt hz⟩
            · exfalso; exact hAllPos ⟨le_of_eq hx.symm, le_of_eq hy.symm, le_of_eq hz.symm⟩
            · exfalso; exact hAllPos ⟨le_of_eq hx.symm, le_of_eq hy.symm, le_of_lt hz⟩
            · exfalso; exact hn0_1 ⟨hx, hy, hz⟩
            · exfalso; exact hAllPos ⟨le_of_eq hx.symm, le_of_lt hy, le_of_eq hz.symm⟩
            · exfalso; exact hAllPos ⟨le_of_eq hx.symm, le_of_lt hy, le_of_lt hz⟩
            · exfalso; exact hn0_3 ⟨hx, hy, hz⟩
            · exact Or.inl ⟨hz, hx, hy⟩
            · exfalso; exact hn1_4 ⟨hy, hz, hx⟩
            · exfalso; exact hn1_2 ⟨hy, hz, hx⟩
            · exfalso; exact hAllPos ⟨le_of_lt hx, le_of_eq hy.symm, le_of_eq hz.symm⟩
            · exfalso; exact hAllPos ⟨le_of_lt hx, le_of_eq hy.symm, le_of_lt hz⟩
            · exact Or.inr (Or.inr (Or.inr ⟨hz, hx, hy⟩))
            · exfalso; exact hAllPos ⟨le_of_lt hx, le_of_lt hy, le_of_eq hz.symm⟩
            · exfalso; exact hAllPos ⟨le_of_lt hx, le_of_lt hy, le_of_lt hz⟩
          obtain ⟨L, h2⟩ := hCanSome (rotTri2D (rotTri2D T)) hRot2Or
          rw [h2, Option.getD_some]
          have hT2 : 0 < det2D ((rotTri2D (rotTri2D T)).2.1 - (rotTri2D (rotTri2D T)).1)
              ((rotTri2D (rotTri2D T)).2.2 - (rotTri2D (rotTri2D T)).1) := by
            rwa [hRotDet, hRotDet]
          obtain ⟨hc1, hc2, hc3, hc4⟩ := hCanSpec (rotTri2D (rotTri2D T)) L hT2 h2
          rw [hRotHull, hRotHull] at hc3 hc4
          exact ⟨hc1, hc2, hc3, fun p hp hlt => hc4 p hp (le_of_lt hlt)⟩

  
  have hClosedTri : ∀ τ : Tri2, IsClosed (triHull2D τ) := by
    intro τ
    let K_simp : Set (ℝ × (ℝ × ℝ)) :=
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) ∩
        {w | w.1 + w.2.1 + w.2.2 = 1}
    have hComp_K : IsCompact K_simp :=
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
        (isClosed_eq
          (((continuous_fst.add (continuous_fst.comp continuous_snd)).add
            (continuous_snd.comp continuous_snd)))
          continuous_const)
    let φ_τ : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun w => w.1 • τ.1 + w.2.1 • τ.2.1 + w.2.2 • τ.2.2
    have hCont_φ : Continuous φ_τ :=
      ((continuous_fst.smul continuous_const).add
        ((continuous_fst.comp continuous_snd).smul continuous_const)).add
        ((continuous_snd.comp continuous_snd).smul continuous_const)
    have hEq : triHull2D τ = φ_τ '' K_simp := by
      ext p
      rw [hBaryIff τ p]
      constructor
      · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
        have hα1 : α ≤ 1 := by linarith
        have hβ1 : β ≤ 1 := by linarith
        have hγ1 : γ ≤ 1 := by linarith
        exact ⟨(α, (β, γ)), ⟨⟨⟨hα, hα1⟩, ⟨hβ, hβ1⟩, ⟨hγ, hγ1⟩⟩, hsum⟩, rfl⟩
      · rintro ⟨⟨α, β, γ⟩, ⟨⟨⟨hα, _⟩, ⟨hβ, _⟩, ⟨hγ, _⟩⟩, hsum⟩, rfl⟩
        exact ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    rw [hEq]
    exact (hComp_K.image hCont_φ).isClosed

  have hClosedUnion : ∀ L : List Tri2, IsClosed (⋃ τ ∈ L, triHull2D τ) := by
    intro L
    induction L with
    | nil => simp
    | cons τ rest ih =>
      have hEq : (⋃ s ∈ τ :: rest, triHull2D s) = triHull2D τ ∪ (⋃ s ∈ rest, triHull2D s) := by
        ext p; simp
      rw [hEq]
      exact (hClosedTri τ).union ih

  have hRayClosure : ∀ (U : Tri2), 0 < det2D (U.2.1 - U.1) (U.2.2 - U.1) →
      ∀ (F : Set (ℝ × ℝ)), IsClosed F → triInt2D U ⊆ F → triHull2D U ⊆ F := by
    intro U hU F hClosedF hIntSub p hp
    obtain ⟨hU_hull, hU_int⟩ := hHalfSpec U hU
    obtain ⟨hp1, hp2, hp3⟩ := (hU_hull p).mp hp
    set A := U.1; set B := U.2.1; set D := U.2.2
    set Δ := det2D (B - A) (D - A)
    let n1 : ℝ × ℝ := (-(B.2 - A.2), B.1 - A.1)
    let n2 : ℝ × ℝ := (-(D.2 - B.2), D.1 - B.1)
    let n3 : ℝ × ℝ := (-(A.2 - D.2), A.1 - D.1)
    let g : ℝ × ℝ := (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • D
    have hg1 : dot2D n1 g - dot2D n1 A = Δ / 3 := by
      dsimp [g, n1, Δ, dot2D, det2D]; simp; ring
    have hg2 : dot2D n2 g - dot2D n2 B = Δ / 3 := by
      dsimp [g, n2, Δ, dot2D, det2D]; simp; ring
    have hg3 : dot2D n3 g - dot2D n3 D = Δ / 3 := by
      dsimp [g, n3, Δ, dot2D, det2D]; simp; ring
    let φ : ℝ → ℝ × ℝ := fun t => (1 - t) • p + t • g
    have hCont_φ : Continuous φ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hRayInF : ∀ t : ℝ, 0 < t → t < 1 → φ t ∈ F := by
      intro t ht0 ht1
      apply hIntSub
      refine (hU_int (φ t)).mpr ⟨?_, ?_, ?_⟩
      · have h := hDotAff2 n1 p g (dot2D n1 A) (1 - t) t (by ring)
        rw [hg1] at h
        change dot2D n1 A < dot2D n1 ((1 - t) • p + t • g)
        nlinarith
      · have h := hDotAff2 n2 p g (dot2D n2 B) (1 - t) t (by ring)
        rw [hg2] at h
        change dot2D n2 B < dot2D n2 ((1 - t) • p + t • g)
        nlinarith
      · have h := hDotAff2 n3 p g (dot2D n3 D) (1 - t) t (by ring)
        rw [hg3] at h
        change dot2D n3 D < dot2D n3 ((1 - t) • p + t • g)
        nlinarith
    rw [← hClosedF.closure_eq, mem_closure_iff]
    intro O hO hpO
    have hOpenPre : IsOpen (φ ⁻¹' O) := hO.preimage hCont_φ
    have h0Pre : (0 : ℝ) ∈ φ ⁻¹' O := by
      change φ 0 ∈ O
      simpa [φ] using hpO
    obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hOpenPre 0 h0Pre
    let t0 : ℝ := min (ε / 2) (1 / 2)
    have ht0_pos : 0 < t0 := lt_min (by linarith) (by norm_num)
    have ht0_lt1 : t0 < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have ht0_ball : t0 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    exact ⟨φ t0, hBall ht0_ball, hRayInF t0 ht0_pos ht0_lt1⟩

  
  have hFlatMapDisj : ∀ (xs : List Tri2) (f : Tri2 → List Tri2),
      (∀ S ∈ xs, 0 < det2D (S.2.1 - S.1) (S.2.2 - S.1)) →
      List.Pairwise (fun S₁ S₂ => Disjoint (triInt2D S₁) (triInt2D S₂)) xs →
      (∀ S ∈ xs, List.Pairwise (fun τ₁ τ₂ => Disjoint (triInt2D τ₁) (triInt2D τ₂)) (f S)) →
      (∀ S ∈ xs, ∀ τ ∈ f S, 0 < det2D (τ.2.1 - τ.1) (τ.2.2 - τ.1) ∧ triHull2D τ ⊆ triHull2D S) →
      List.Pairwise (fun τ₁ τ₂ => Disjoint (triInt2D τ₁) (triInt2D τ₂)) (xs.flatMap f) := by
    intro xs f hDetXs hDisjXs hPairF hSubF
    refine List.pairwise_flatMap.mpr ⟨hPairF, ?_⟩
    refine hDisjXs.imp_of_mem fun {S₁ S₂} hS₁ hS₂ hDisj τ₁ hτ₁ τ₂ hτ₂ => ?_
    obtain ⟨hd₁, hs₁⟩ := hSubF S₁ hS₁ τ₁ hτ₁
    obtain ⟨hd₂, hs₂⟩ := hSubF S₂ hS₂ τ₂ hτ₂
    exact hDisj.mono (hIntMono τ₁ S₁ hd₁ (hDetXs S₁ hS₁) hs₁)
      (hIntMono τ₂ S₂ hd₂ (hDetXs S₂ hS₂) hs₂)

  have hPairSpec : ∀ (T U : Tri2),
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
      0 < det2D (U.2.1 - U.1) (U.2.2 - U.1) →
      let L := clipTriPair2D T U
      (∀ τ ∈ L, 0 < det2D (τ.2.1 - τ.1) (τ.2.2 - τ.1)) ∧
      List.Pairwise (fun τ₁ τ₂ => Disjoint (triInt2D τ₁) (triInt2D τ₂)) L ∧
      (∀ τ ∈ L, triHull2D τ ⊆ triHull2D T ∧ triHull2D τ ⊆ triHull2D U) ∧
      (∀ q ∈ triHull2D T, q ∈ triInt2D U → ∃ τ ∈ L, q ∈ triHull2D τ) := by
    intro T U hT hU
    set A := U.1; set B := U.2.1; set D := U.2.2
    let n1 : ℝ × ℝ := (-(B.2 - A.2), B.1 - A.1)
    let n2 : ℝ × ℝ := (-(D.2 - B.2), D.1 - B.1)
    let n3 : ℝ × ℝ := (-(A.2 - D.2), A.1 - D.1)
    let L1 := clipTriHalfPlane2D n1 (dot2D n1 A) T
    let L2 := L1.flatMap (clipTriHalfPlane2D n2 (dot2D n2 B))
    let L3 := L2.flatMap (clipTriHalfPlane2D n3 (dot2D n3 D))
    change (∀ τ ∈ L3, 0 < det2D (τ.2.1 - τ.1) (τ.2.2 - τ.1)) ∧
      List.Pairwise (fun τ₁ τ₂ => Disjoint (triInt2D τ₁) (triInt2D τ₂)) L3 ∧
      (∀ τ ∈ L3, triHull2D τ ⊆ triHull2D T ∧ triHull2D τ ⊆ triHull2D U) ∧
      (∀ q ∈ triHull2D T, q ∈ triInt2D U → ∃ τ ∈ L3, q ∈ triHull2D τ)
    obtain ⟨h1_det, h1_disj, h1_sub, h1_cov⟩ := hClipHalfSpec n1 (dot2D n1 A) T hT
    have h2_mem : ∀ τ₂ ∈ L2,
        0 < det2D (τ₂.2.1 - τ₂.1) (τ₂.2.2 - τ₂.1) ∧
        triHull2D τ₂ ⊆ triHull2D T ∧
        (∀ p ∈ triHull2D τ₂, dot2D n1 A ≤ dot2D n1 p ∧ dot2D n2 B ≤ dot2D n2 p) := by
      intro τ₂ hτ₂
      rcases List.mem_flatMap.mp hτ₂ with ⟨τ₁, hτ₁, hτ₂_in⟩
      obtain ⟨h2d, _, h2s, _⟩ := hClipHalfSpec n2 (dot2D n2 B) τ₁ (h1_det τ₁ hτ₁)
      exact ⟨h2d τ₂ hτ₂_in, (h2s τ₂ hτ₂_in).1.trans (h1_sub τ₁ hτ₁).1,
        fun p hp => ⟨(h1_sub τ₁ hτ₁).2 p ((h2s τ₂ hτ₂_in).1 hp), (h2s τ₂ hτ₂_in).2 p hp⟩⟩
    have h2_disj : List.Pairwise (fun a b => Disjoint (triInt2D a) (triInt2D b)) L2 :=
      hFlatMapDisj L1 (clipTriHalfPlane2D n2 (dot2D n2 B)) h1_det h1_disj
        (fun τ₁ hτ₁ => (hClipHalfSpec n2 (dot2D n2 B) τ₁ (h1_det τ₁ hτ₁)).2.1)
        (fun τ₁ hτ₁ τ₂ hτ₂ =>
          let sp := hClipHalfSpec n2 (dot2D n2 B) τ₁ (h1_det τ₁ hτ₁)
          ⟨sp.1 τ₂ hτ₂, (sp.2.2.1 τ₂ hτ₂).1⟩)
    have h3_mem : ∀ τ₃ ∈ L3,
        0 < det2D (τ₃.2.1 - τ₃.1) (τ₃.2.2 - τ₃.1) ∧
        triHull2D τ₃ ⊆ triHull2D T ∧
        triHull2D τ₃ ⊆ triHull2D U := by
      intro τ₃ hτ₃
      rcases List.mem_flatMap.mp hτ₃ with ⟨τ₂, hτ₂, hτ₃_in⟩
      obtain ⟨hd₂, hs₂T, hs₂12⟩ := h2_mem τ₂ hτ₂
      obtain ⟨h3d, _, h3s, _⟩ := hClipHalfSpec n3 (dot2D n3 D) τ₂ hd₂
      refine ⟨h3d τ₃ hτ₃_in, (h3s τ₃ hτ₃_in).1.trans hs₂T, fun p hp => ?_⟩
      obtain ⟨hc1, hc2⟩ := hs₂12 p ((h3s τ₃ hτ₃_in).1 hp)
      exact ((hHalfSpec U hU).1 p).mpr ⟨hc1, hc2, (h3s τ₃ hτ₃_in).2 p hp⟩
    have h3_disj : List.Pairwise (fun a b => Disjoint (triInt2D a) (triInt2D b)) L3 :=
      hFlatMapDisj L2 (clipTriHalfPlane2D n3 (dot2D n3 D))
        (fun τ₂ hτ₂ => (h2_mem τ₂ hτ₂).1) h2_disj
        (fun τ₂ hτ₂ => (hClipHalfSpec n3 (dot2D n3 D) τ₂ (h2_mem τ₂ hτ₂).1).2.1)
        (fun τ₂ hτ₂ τ₃ hτ₃ =>
          let sp := hClipHalfSpec n3 (dot2D n3 D) τ₂ (h2_mem τ₂ hτ₂).1
          ⟨sp.1 τ₃ hτ₃, (sp.2.2.1 τ₃ hτ₃).1⟩)
    refine ⟨fun τ hτ => (h3_mem τ hτ).1, h3_disj,
      fun τ hτ => ⟨(h3_mem τ hτ).2.1, (h3_mem τ hτ).2.2⟩, ?_⟩
    intro q hqT hqU
    obtain ⟨hq1, hq2, hq3⟩ := ((hHalfSpec U hU).2 q).mp hqU
    obtain ⟨τ₁, hτ₁, hq_τ₁⟩ := h1_cov q hqT hq1
    obtain ⟨τ₂, hτ₂, hq_τ₂⟩ :=
      (hClipHalfSpec n2 (dot2D n2 B) τ₁ (h1_det τ₁ hτ₁)).2.2.2 q hq_τ₁ hq2
    have hτ₂_L2 : τ₂ ∈ L2 := List.mem_flatMap.mpr ⟨τ₁, hτ₁, hτ₂⟩
    obtain ⟨τ₃, hτ₃, hq_τ₃⟩ :=
      (hClipHalfSpec n3 (dot2D n3 D) τ₂ (h2_mem τ₂ hτ₂_L2).1).2.2.2 q hq_τ₂ hq3
    exact ⟨τ₃, List.mem_flatMap.mpr ⟨τ₂, hτ₂_L2, hτ₃⟩, hq_τ₃⟩

  
  intro K tris₁ tris₂ hNe₁ hDet₁ hDisj₁ hCov₁ hDet₂ hDisj₂ hCov₂
  set refTris := tris₁.flatMap (fun T => tris₂.flatMap (fun U => clipTriPair2D T U))
  have hRefProps : ∀ τ ∈ refTris,
      0 < det2D (τ.2.1 - τ.1) (τ.2.2 - τ.1) ∧
      (∃ T ∈ tris₁, triHull2D τ ⊆ triHull2D T) ∧
      (∃ U ∈ tris₂, triHull2D τ ⊆ triHull2D U) := by
    intro τ hτ
    rcases List.mem_flatMap.mp hτ with ⟨T, hT_mem, hτ_T⟩
    rcases List.mem_flatMap.mp hτ_T with ⟨U, hU_mem, hτ_TU⟩
    obtain ⟨hP_det, _, hP_sub, _⟩ := hPairSpec T U (hDet₁ T hT_mem) (hDet₂ U hU_mem)
    exact ⟨hP_det τ hτ_TU, ⟨T, hT_mem, (hP_sub τ hτ_TU).1⟩, ⟨U, hU_mem, (hP_sub τ hτ_TU).2⟩⟩

  have hRefDisj : List.Pairwise (fun τ₁ τ₂ => Disjoint (triInt2D τ₁) (triInt2D τ₂)) refTris := by
    refine hFlatMapDisj tris₁ (fun T => tris₂.flatMap (fun U => clipTriPair2D T U))
      hDet₁ hDisj₁ ?_ ?_
    · intro T hT_mem
      refine hFlatMapDisj tris₂ (fun U => clipTriPair2D T U) hDet₂ hDisj₂ ?_ ?_
      · intro U hU_mem
        exact (hPairSpec T U (hDet₁ T hT_mem) (hDet₂ U hU_mem)).2.1
      · intro U hU_mem τ hτ
        have sp := hPairSpec T U (hDet₁ T hT_mem) (hDet₂ U hU_mem)
        exact ⟨sp.1 τ hτ, (sp.2.2.1 τ hτ).2⟩
    · intro T hT_mem τ hτ
      rcases List.mem_flatMap.mp hτ with ⟨U, hU_mem, hτ_TU⟩
      have sp := hPairSpec T U (hDet₁ T hT_mem) (hDet₂ U hU_mem)
      exact ⟨sp.1 τ hτ_TU, (sp.2.2.1 τ hτ_TU).1⟩

  have hRefCov : (⋃ τ ∈ refTris, triHull2D τ) = K := by
    apply Set.Subset.antisymm
    · intro p hp
      rcases Set.mem_iUnion₂.mp hp with ⟨τ, hτ, hp_τ⟩
      obtain ⟨_, ⟨T, hT_mem, hSubT⟩, _⟩ := hRefProps τ hτ
      rw [← hCov₁]
      exact Set.mem_iUnion₂.mpr ⟨T, hT_mem, hSubT hp_τ⟩
    · rw [← hCov₂]
      intro p hp
      rcases Set.mem_iUnion₂.mp hp with ⟨U, hU_mem, hp_U⟩
      refine hRayClosure U (hDet₂ U hU_mem) (⋃ τ ∈ refTris, triHull2D τ)
        (hClosedUnion refTris) ?_ hp_U
      intro q hq_intU
      have hq_K : q ∈ K := by
        rw [← hCov₂]
        exact Set.mem_iUnion₂.mpr ⟨U, hU_mem, hq_intU.1⟩
      rw [← hCov₁] at hq_K
      rcases Set.mem_iUnion₂.mp hq_K with ⟨T, hT_mem, hq_T⟩
      obtain ⟨τ, hτ_TU, hq_τ⟩ :=
        (hPairSpec T U (hDet₁ T hT_mem) (hDet₂ U hU_mem)).2.2.2 q hq_T hq_intU
      have hτ_ref : τ ∈ refTris :=
        List.mem_flatMap.mpr ⟨T, hT_mem, List.mem_flatMap.mpr ⟨U, hU_mem, hτ_TU⟩⟩
      exact Set.mem_iUnion₂.mpr ⟨τ, hτ_ref, hq_τ⟩

  have hRefNe : refTris ≠ [] := by
    intro hEmpty
    cases tris₁ with
    | nil => exact hNe₁ rfl
    | cons T₀ rest =>
      have hpt : T₀.1 ∈ K := by
        rw [← hCov₁]
        exact Set.mem_iUnion₂.mpr ⟨T₀, List.mem_cons_self,
          subset_convexHull ℝ _ (by simp)⟩
      rw [← hRefCov, hEmpty] at hpt
      simp at hpt

  exact ⟨hRefNe, hRefCov, fun τ hτ => (hRefProps τ hτ).1, hRefDisj,
    fun τ hτ => (hRefProps τ hτ).2⟩


theorem zhpew_parabola_homeo_overlay_pullback : ZHPEWCommonTriRefinementProp →
    ∀ (Q_dom Q_hat : List (ℝ × ℝ)) (useRefl : Bool) (D_dom : Set (ℝ × ℝ))
      (P_list tris_dom uTris_dom tris_tar uTris_tar :
        List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (Φ₁ Φ₂ : ℝ × ℝ → ℝ × ℝ),
      IsSimplePoly2D Q_dom →
      IsSimplePoly2D Q_hat →
      Q_dom.length = Q_hat.length →
      D_dom.Nonempty →
      P_list ≠ [] →
      (∀ P ∈ P_list, 0 < det2D (P.2.1 - P.1) (P.2.2 - P.1)) →
      List.Pairwise (fun P₁ P₂ => Disjoint (triInt2D P₁) (triInt2D P₂)) P_list →
      PolyTriangulationData Q_dom 1 tris_dom →
      ParabolaHomeoData Q_dom tris_dom uTris_dom Φ₁ →
      PolyTriangulationData (Q_hat.map (zhpewApplyOri useRefl)) 1 tris_tar →
      ParabolaHomeoData (Q_hat.map (zhpewApplyOri useRefl)) tris_tar uTris_tar Φ₂ →
      D_dom = (⋃ t ∈ tris_dom, triHull2D t) →
      (⋃ P ∈ P_list, triHull2D P) =
        (zhpewApplyOri useRefl) '' (⋃ t ∈ tris_tar, triHull2D t) →
      ∃ (domTris2D : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
        (ψ_2d : ℝ × ℝ → ℝ × ℝ),
        let P_car : Set (ℝ × ℝ) := ⋃ P ∈ P_list, triHull2D P
        domTris2D ≠ [] ∧
        (⋃ d ∈ domTris2D, triHull2D d) = D_dom ∧
        (∀ d ∈ domTris2D, 0 < det2D (d.2.1 - d.1) (d.2.2 - d.1)) ∧
        List.Pairwise (fun d₁ d₂ => Disjoint (triInt2D d₁) (triInt2D d₂)) domTris2D ∧
        ContinuousOn ψ_2d D_dom ∧
        Set.BijOn ψ_2d D_dom P_car ∧
        (∀ d ∈ domTris2D,
          (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ), Set.EqOn ψ_2d A (triHull2D d)) ∧
          (∃ P ∈ P_list, ψ_2d '' (triHull2D d) ⊆ triHull2D P)) ∧
        (∀ i : Fin Q_dom.length, ∀ hi : i.val < Q_hat.length,
          ∀ hj : (i.val + 1) % Q_dom.length < Q_hat.length,
          ∀ β ∈ Set.Icc (0 : ℝ) 1,
            ψ_2d ((1 - β) • (Q_dom[i.val]'i.isLt) +
                  β • (Q_dom[(i.val + 1) % Q_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) =
              (1 - β) • (Q_hat[i.val]'hi) + β • (Q_hat[(i.val + 1) % Q_dom.length]'hj)) :=
by
  intro hRef Q_dom Q_hat useRefl D_dom P_list tris_dom uTris_dom tris_tar uTris_tar Φ₁ Φ₂
    hSimpDom hSimpHat hLenEq hDomNe hPNe hPDet hPDisj
    hPT_dom hPara_dom hPT_tar hPara_tar hDomEq hTarEq
  classical

  
  let affDet (A : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ)) : ℝ :=
    det2D (A (1, 0) - A (0, 0)) (A (0, 1) - A (0, 0))
  have hAffSub : ∀ (A : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ)) (p q : ℝ × ℝ),
      A p - A q = (p.1 - q.1) • (A (1, 0) - A (0, 0)) + (p.2 - q.2) • (A (0, 1) - A (0, 0)) := by
    intro A p q
    have hlin : ∀ u v : ℝ × ℝ, A u - A v = A.linear (u - v) := by
      intro u v
      simpa only [vsub_eq_sub] using (AffineMap.linear_apply_vsub A u v).symm
    have hdecomp : p - q = (p.1 - q.1) • ((1 : ℝ), (0 : ℝ)) + (p.2 - q.2) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hlin p q, hdecomp, map_add, map_smul, map_smul]
    have he1 : A.linear (1, 0) = A (1, 0) - A (0, 0) := by
      simpa using (hlin (1, 0) (0, 0)).symm
    have he2 : A.linear (0, 1) = A (0, 1) - A (0, 0) := by
      simpa using (hlin (0, 1) (0, 0)).symm
    rw [he1, he2]
  have hAffDetScale : ∀ (A : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ)) (X B C : ℝ × ℝ),
      det2D (A B - A X) (A C - A X) = affDet A * det2D (B - X) (C - X) := by
    intro A X B C
    rw [hAffSub A B X, hAffSub A C X]
    dsimp only [affDet, det2D]
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    ring
  have hAffCompDet : ∀ A₂ A₁ : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ),
      affDet (A₂.comp A₁) = affDet A₂ * affDet A₁ := by
    intro A₂ A₁
    dsimp only [affDet, AffineMap.comp_apply]
    exact hAffDetScale A₂ (A₁ (0, 0)) (A₁ (1, 0)) (A₁ (0, 1))
  have hAffInvDetPos : ∀ A A_inv : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ),
      (∀ p, A_inv (A p) = p) → 0 < affDet A → 0 < affDet A_inv := by
    intro A A_inv hLeft hPos
    have hCompId : A_inv.comp A = AffineMap.id ℝ (ℝ × ℝ) := by
      ext p <;> simp [hLeft p]
    have hProd : affDet A_inv * affDet A = 1 := by
      rw [← hAffCompDet A_inv A, hCompId]
      simp [affDet, det2D]
    nlinarith

  have hMkAff_apply : ∀ (m00 m01 m10 m11 b0 b1 : ℝ) (p : ℝ × ℝ),
      pcr_mkAff2D m00 m01 m10 m11 b0 b1 p =
        (m00 * p.1 + m01 * p.2 + b0, m10 * p.1 + m11 * p.2 + b1) := by
    intro m00 m01 m10 m11 b0 b1 p
    ext <;> rfl
  have hMkAffInv_props : ∀ m00 m01 m10 m11 b0 b1 : ℝ,
      0 < m00 * m11 - m01 * m10 →
      let A := pcr_mkAff2D m00 m01 m10 m11 b0 b1
      let A_inv := pcr_mkAffInv2D m00 m01 m10 m11 b0 b1
      (∀ p : ℝ × ℝ, A_inv (A p) = p) ∧
      (∀ q : ℝ × ℝ, A (A_inv q) = q) ∧
      0 < affDet A ∧ 0 < affDet A_inv := by
    intro m00 m01 m10 m11 b0 b1 hd
    dsimp only
    let d : ℝ := m00 * m11 - m01 * m10
    have hd_ne : d ≠ 0 := ne_of_gt hd
    have hL : ∀ p : ℝ × ℝ,
        pcr_mkAffInv2D m00 m01 m10 m11 b0 b1 (pcr_mkAff2D m00 m01 m10 m11 b0 b1 p) = p := by
      intro p
      ext
      · change (m11 / d) * (m00 * p.1 + m01 * p.2 + b0) +
            (-m01 / d) * (m10 * p.1 + m11 * p.2 + b1) + -(m11 * b0 - m01 * b1) / d = p.1
        have hnum : (m11 / d) * (m00 * p.1 + m01 * p.2 + b0) +
            (-m01 / d) * (m10 * p.1 + m11 * p.2 + b1) + -(m11 * b0 - m01 * b1) / d =
            p.1 * d / d := by dsimp [d]; ring
        rw [hnum, mul_div_cancel_right₀ p.1 hd_ne]
      · change (-m10 / d) * (m00 * p.1 + m01 * p.2 + b0) +
            (m00 / d) * (m10 * p.1 + m11 * p.2 + b1) + -(-m10 * b0 + m00 * b1) / d = p.2
        have hnum : (-m10 / d) * (m00 * p.1 + m01 * p.2 + b0) +
            (m00 / d) * (m10 * p.1 + m11 * p.2 + b1) + -(-m10 * b0 + m00 * b1) / d =
            p.2 * d / d := by dsimp [d]; ring
        rw [hnum, mul_div_cancel_right₀ p.2 hd_ne]
    have hR : ∀ q : ℝ × ℝ,
        pcr_mkAff2D m00 m01 m10 m11 b0 b1 (pcr_mkAffInv2D m00 m01 m10 m11 b0 b1 q) = q := by
      intro q
      ext
      · change m00 * ((m11 / d) * q.1 + (-m01 / d) * q.2 + -(m11 * b0 - m01 * b1) / d) +
            m01 * ((-m10 / d) * q.1 + (m00 / d) * q.2 + -(-m10 * b0 + m00 * b1) / d) + b0 = q.1
        have hnum : m00 * ((m11 / d) * q.1 + (-m01 / d) * q.2 + -(m11 * b0 - m01 * b1) / d) +
            m01 * ((-m10 / d) * q.1 + (m00 / d) * q.2 + -(-m10 * b0 + m00 * b1) / d) + b0 =
            (q.1 - b0) * d / d + b0 := by dsimp [d]; ring
        rw [hnum, mul_div_cancel_right₀ (q.1 - b0) hd_ne]; ring
      · change m10 * ((m11 / d) * q.1 + (-m01 / d) * q.2 + -(m11 * b0 - m01 * b1) / d) +
            m11 * ((-m10 / d) * q.1 + (m00 / d) * q.2 + -(-m10 * b0 + m00 * b1) / d) + b1 = q.2
        have hnum : m10 * ((m11 / d) * q.1 + (-m01 / d) * q.2 + -(m11 * b0 - m01 * b1) / d) +
            m11 * ((-m10 / d) * q.1 + (m00 / d) * q.2 + -(-m10 * b0 + m00 * b1) / d) + b1 =
            (q.2 - b1) * d / d + b1 := by dsimp [d]; ring
        rw [hnum, mul_div_cancel_right₀ (q.2 - b1) hd_ne]; ring
    have hDetA : affDet (pcr_mkAff2D m00 m01 m10 m11 b0 b1) = m00 * m11 - m01 * m10 := by
      dsimp [affDet, det2D]
      rw [hMkAff_apply, hMkAff_apply, hMkAff_apply]
      ring
    have hPosA : 0 < affDet (pcr_mkAff2D m00 m01 m10 m11 b0 b1) := by linarith
    exact ⟨hL, hR, hPosA, hAffInvDetPos _ _ hL hPosA⟩

  let oriAff (b : Bool) : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
    if b then pcr_mkAff2D 1 0 0 (-1) 0 0 else pcr_mkAff2D 1 0 0 1 0 0
  have hOri_eq : ∀ (b : Bool) (p : ℝ × ℝ), oriAff b p = zhpewApplyOri b p := by
    intro b p
    cases b <;> dsimp [oriAff, zhpewApplyOri] <;> rw [hMkAff_apply] <;> ext <;> simp
  have hOri_inv : ∀ (b : Bool) (p : ℝ × ℝ), zhpewApplyOri b (zhpewApplyOri b p) = p := by
    intro b p
    cases b <;> ext <;> simp [zhpewApplyOri]
  have hOriAff_inv : ∀ (b : Bool) (p : ℝ × ℝ), oriAff b (oriAff b p) = p := by
    intro b p
    rw [hOri_eq, hOri_eq, hOri_inv]
  have hOriAff_det : ∀ b : Bool, affDet (oriAff b) = if b then -1 else 1 := by
    intro b
    cases b <;> dsimp [oriAff, affDet, det2D] <;>
      rw [hMkAff_apply, hMkAff_apply, hMkAff_apply] <;> norm_num

  
  have hTriHull3 : ∀ (A B C p : ℝ × ℝ),
      p ∈ triHull2D (A, B, C) →
      ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
        p = α • A + β • B + γ • C := by
    intro A B C p hp
    let S : Set (ℝ × ℝ) := {q | ∃ α β γ : ℝ,
      0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
      q = α • A + β • B + γ • C}
    have hSub : ({A, B, C} : Set (ℝ × ℝ)) ⊆ S := by
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by ring, by simp⟩
      · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by ring, by simp⟩
      · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by ring, by simp⟩
    have hConv : Convex ℝ S := by
      rintro q₁ ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsum_a, rfl⟩
        q₂ ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hsum_b, rfl⟩ s t hs ht hst
      refine ⟨s * a₀ + t * b₀, s * a₁ + t * b₁, s * a₂ + t * b₂,
        by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
      ext <;> simp <;> ring
    exact convexHull_min hSub hConv hp

  have hClosedTri : ∀ T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ), IsClosed (triHull2D T) := by
    intro T
    let K_simp : Set (ℝ × (ℝ × ℝ)) :=
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) ∩
        {p | p.1 + p.2.1 + p.2.2 = 1}
    have hComp_K : IsCompact K_simp :=
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
        (isClosed_eq
          ((continuous_fst.add (continuous_fst.comp continuous_snd)).add
            (continuous_snd.comp continuous_snd))
          continuous_const)
    let φ_T : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun p => p.1 • T.1 + p.2.1 • T.2.1 + p.2.2 • T.2.2
    have hCont_φ : Continuous φ_T :=
      ((continuous_fst.smul continuous_const).add
        ((continuous_fst.comp continuous_snd).smul continuous_const)).add
        ((continuous_snd.comp continuous_snd).smul continuous_const)
    have hEq_hull : triHull2D T = φ_T '' K_simp := by
      apply Set.Subset.antisymm
      · rintro p hp
        obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := hTriHull3 T.1 T.2.1 T.2.2 p hp
        exact ⟨(α, (β, γ)),
          ⟨⟨⟨hα, by linarith⟩, ⟨hβ, by linarith⟩, ⟨hγ, by linarith⟩⟩, hsum⟩, rfl⟩
      · rintro _ ⟨⟨α, β, γ⟩, ⟨⟨⟨hα, _⟩, ⟨hβ, _⟩, ⟨hγ, _⟩⟩, hsum⟩, rfl⟩
        change α + β + γ = 1 at hsum
        dsimp [φ_T]
        have hV1 : T.1 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
        have hV2 : T.2.1 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
        have hV3 : T.2.2 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
        have hConvH : Convex ℝ (triHull2D T) := convex_convexHull ℝ _
        rcases eq_or_lt_of_le (add_nonneg hβ hγ) with hbc0 | hbc_pos
        · have hb0 : β = 0 := by linarith
          have hc0 : γ = 0 := by linarith
          have ha1 : α = 1 := by linarith
          rw [ha1, hb0, hc0]; simpa using hV1
        · have hne : β + γ ≠ 0 := ne_of_gt hbc_pos
          let q : ℝ × ℝ := (β / (β + γ)) • T.2.1 + (γ / (β + γ)) • T.2.2
          have hq : q ∈ triHull2D T :=
            hConvH hV2 hV3 (div_nonneg hβ (le_of_lt hbc_pos))
              (div_nonneg hγ (le_of_lt hbc_pos)) (by field_simp [hne])
          have hcomb : α • T.1 + (β + γ) • q ∈ triHull2D T :=
            hConvH hV1 hq hα (le_of_lt hbc_pos) (by linarith)
          have hq_exp : α • T.1 + (β + γ) • q = α • T.1 + β • T.2.1 + γ • T.2.2 := by
            dsimp [q]
            rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hne,
              mul_div_cancel₀ _ hne, add_assoc]
          rwa [hq_exp] at hcomb
    rw [hEq_hull]
    exact (hComp_K.image hCont_φ).isClosed

  have hClosedList : ∀ L : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      IsClosed (⋃ T ∈ L, triHull2D T) := by
    intro L
    induction L with
    | nil => simp
    | cons T Ts ih =>
      have hEq : (⋃ G ∈ T :: Ts, triHull2D G) = triHull2D T ∪ (⋃ G ∈ Ts, triHull2D G) := by
        ext x; simp
      rw [hEq]
      exact (hClosedTri T).union ih

  have hContList : ∀ {g : ℝ × ℝ → ℝ × ℝ} (L : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      (∀ T ∈ L, ContinuousOn g (triHull2D T)) →
      ContinuousOn g (⋃ T ∈ L, triHull2D T) := by
    intro g L hCont
    induction L with
    | nil => simp
    | cons T Ts ih =>
      have hEq : (⋃ G ∈ T :: Ts, triHull2D G) = triHull2D T ∪ (⋃ G ∈ Ts, triHull2D G) := by
        ext x; simp
      rw [hEq]
      exact (hCont T List.mem_cons_self).union_of_isClosed
        (ih fun G hG => hCont G (List.mem_cons_of_mem T hG))
        (hClosedTri T) (hClosedList Ts)

  have hVertMem : ∀ (p₁ p₂ p₃ q₁ q₂ q₃ : ℝ × ℝ),
      det2D (p₂ - p₁) (p₃ - p₁) ≠ 0 →
      triHull2D (p₁, p₂, p₃) = triHull2D (q₁, q₂, q₃) →
      p₁ ∈ ({q₁, q₂, q₃} : Set (ℝ × ℝ)) := by
    intro p₁ p₂ p₃ q₁ q₂ q₃ hdet hHull
    have hp₁_mem : p₁ ∈ triHull2D (q₁, q₂, q₃) := by
      rw [← hHull]; exact subset_convexHull ℝ _ (by simp)
    have hq₁_mem : q₁ ∈ triHull2D (p₁, p₂, p₃) := by
      rw [hHull]; exact subset_convexHull ℝ _ (by simp)
    have hq₂_mem : q₂ ∈ triHull2D (p₁, p₂, p₃) := by
      rw [hHull]; exact subset_convexHull ℝ _ (by simp)
    have hq₃_mem : q₃ ∈ triHull2D (p₁, p₂, p₃) := by
      rw [hHull]; exact subset_convexHull ℝ _ (by simp)
    obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hp₁_eq⟩ := hTriHull3 q₁ q₂ q₃ p₁ hp₁_mem
    obtain ⟨a₁, b₁, c₁, ha₁, hb₁, hc₁, hs₁, hq₁_eq⟩ := hTriHull3 p₁ p₂ p₃ q₁ hq₁_mem
    obtain ⟨a₂, b₂, c₂, ha₂, hb₂, hc₂, hs₂, hq₂_eq⟩ := hTriHull3 p₁ p₂ p₃ q₂ hq₂_mem
    obtain ⟨a₃, b₃, c₃, ha₃, hb₃, hc₃, hs₃, hq₃_eq⟩ := hTriHull3 p₁ p₂ p₃ q₃ hq₃_mem
    let A : ℝ := α * a₁ + β * a₂ + γ * a₃
    let B : ℝ := α * b₁ + β * b₂ + γ * b₃
    let C : ℝ := α * c₁ + β * c₂ + γ * c₃
    have hSumABC : A + B + C = 1 := by
      dsimp only [A, B, C]
      calc (α * a₁ + β * a₂ + γ * a₃) + (α * b₁ + β * b₂ + γ * b₃) + (α * c₁ + β * c₂ + γ * c₃)
          = α * (a₁ + b₁ + c₁) + β * (a₂ + b₂ + c₂) + γ * (a₃ + b₃ + c₃) := by ring
        _ = α * 1 + β * 1 + γ * 1 := by rw [hs₁, hs₂, hs₃]
        _ = 1 := by linarith
    have hRel1 : B * (p₂.1 - p₁.1) + C * (p₃.1 - p₁.1) = 0 := by
      have hfst := congrArg Prod.fst hp₁_eq
      rw [hq₁_eq, hq₂_eq, hq₃_eq] at hfst
      simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul] at hfst
      have hlin : p₁.1 = A * p₁.1 + B * p₂.1 + C * p₃.1 := by
        dsimp only [A, B, C]; linarith
      calc B * (p₂.1 - p₁.1) + C * (p₃.1 - p₁.1)
          = (A * p₁.1 + B * p₂.1 + C * p₃.1) - (A + B + C) * p₁.1 := by ring
        _ = p₁.1 - 1 * p₁.1 := by rw [← hlin, hSumABC]
        _ = 0 := by ring
    have hRel2 : B * (p₂.2 - p₁.2) + C * (p₃.2 - p₁.2) = 0 := by
      have hsnd := congrArg Prod.snd hp₁_eq
      rw [hq₁_eq, hq₂_eq, hq₃_eq] at hsnd
      simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul] at hsnd
      have hlin : p₁.2 = A * p₁.2 + B * p₂.2 + C * p₃.2 := by
        dsimp only [A, B, C]; linarith
      calc B * (p₂.2 - p₁.2) + C * (p₃.2 - p₁.2)
          = (A * p₁.2 + B * p₂.2 + C * p₃.2) - (A + B + C) * p₁.2 := by ring
        _ = p₁.2 - 1 * p₁.2 := by rw [← hlin, hSumABC]
        _ = 0 := by ring
    have hB_det : B * det2D (p₂ - p₁) (p₃ - p₁) = 0 := by
      dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]
      calc B * ((p₂.1 - p₁.1) * (p₃.2 - p₁.2) - (p₂.2 - p₁.2) * (p₃.1 - p₁.1))
          = (p₃.2 - p₁.2) * (B * (p₂.1 - p₁.1) + C * (p₃.1 - p₁.1)) -
            (p₃.1 - p₁.1) * (B * (p₂.2 - p₁.2) + C * (p₃.2 - p₁.2)) := by ring
        _ = 0 := by rw [hRel1, hRel2]; ring
    have hC_det : C * det2D (p₂ - p₁) (p₃ - p₁) = 0 := by
      dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]
      calc C * ((p₂.1 - p₁.1) * (p₃.2 - p₁.2) - (p₂.2 - p₁.2) * (p₃.1 - p₁.1))
          = (p₂.1 - p₁.1) * (B * (p₂.2 - p₁.2) + C * (p₃.2 - p₁.2)) -
            (p₂.2 - p₁.2) * (B * (p₂.1 - p₁.1) + C * (p₃.1 - p₁.1)) := by ring
        _ = 0 := by rw [hRel1, hRel2]; ring
    have hB0 : B = 0 := (mul_eq_zero.mp hB_det).resolve_right hdet
    have hC0 : C = 0 := (mul_eq_zero.mp hC_det).resolve_right hdet
    dsimp only [B, C] at hB0 hC0
    have hPosWeight : 0 < α ∨ 0 < β ∨ 0 < γ := by
      by_contra h
      have h1 : ¬ 0 < α := fun h' => h (Or.inl h')
      have h2 : ¬ 0 < β := fun h' => h (Or.inr (Or.inl h'))
      have h3 : ¬ 0 < γ := fun h' => h (Or.inr (Or.inr h'))
      linarith
    rcases hPosWeight with hα_pos | hβ_pos | hγ_pos
    · have hb1_0 : b₁ = 0 := by
        have h1 : 0 ≤ β * b₂ := mul_nonneg hβ hb₂
        have h2 : 0 ≤ γ * c₃ := mul_nonneg hγ hc₃
        have h3 : 0 ≤ γ * b₃ := mul_nonneg hγ hb₃
        nlinarith
      have hc1_0 : c₁ = 0 := by
        have h1 : 0 ≤ β * c₂ := mul_nonneg hβ hc₂
        have h2 : 0 ≤ γ * c₃ := mul_nonneg hγ hc₃
        nlinarith
      have ha1_1 : a₁ = 1 := by linarith
      have hq1_p1 : q₁ = p₁ := by rw [hq₁_eq, ha1_1, hb1_0, hc1_0]; simp
      simp [hq1_p1]
    · have hb2_0 : b₂ = 0 := by
        have h1 : 0 ≤ α * b₁ := mul_nonneg hα hb₁
        have h2 : 0 ≤ γ * b₃ := mul_nonneg hγ hb₃
        nlinarith
      have hc2_0 : c₂ = 0 := by
        have h1 : 0 ≤ α * c₁ := mul_nonneg hα hc₁
        have h2 : 0 ≤ γ * c₃ := mul_nonneg hγ hc₃
        nlinarith
      have ha2_1 : a₂ = 1 := by linarith
      have hq2_p1 : q₂ = p₁ := by rw [hq₂_eq, ha2_1, hb2_0, hc2_0]; simp
      simp [hq2_p1]
    · have hb3_0 : b₃ = 0 := by
        have h1 : 0 ≤ α * b₁ := mul_nonneg hα hb₁
        have h2 : 0 ≤ β * b₂ := mul_nonneg hβ hb₂
        nlinarith
      have hc3_0 : c₃ = 0 := by
        have h1 : 0 ≤ α * c₁ := mul_nonneg hα hc₁
        have h2 : 0 ≤ β * c₂ := mul_nonneg hβ hc₂
        nlinarith
      have ha3_1 : a₃ = 1 := by linarith
      have hq3_p1 : q₃ = p₁ := by rw [hq₃_eq, ha3_1, hb3_0, hc3_0]; simp
      simp [hq3_p1]

  have hTriEdgesChar : ∀ T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      det2D (T.2.1 - T.1) (T.2.2 - T.1) ≠ 0 →
      triEdges2D T = {z | ∃ x ∈ ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)),
        ∃ y ∈ ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)), x ≠ y ∧ z ∈ segment ℝ x y} := by
    rintro ⟨a, b, c⟩ hdet
    have hab : a ≠ b := by intro h; subst h; simp [det2D] at hdet
    have hbc : b ≠ c := by
      intro h; subst h; apply hdet; simp [det2D]; ring
    have hca : c ≠ a := by intro h; subst h; simp [det2D] at hdet
    ext z
    simp only [triEdges2D, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ((hz | hz) | hz)
      · exact ⟨a, Or.inl rfl, b, Or.inr (Or.inl rfl), hab, hz⟩
      · exact ⟨b, Or.inr (Or.inl rfl), c, Or.inr (Or.inr rfl), hbc, hz⟩
      · exact ⟨c, Or.inr (Or.inr rfl), a, Or.inl rfl, hca, hz⟩
    · rintro ⟨x, rfl | rfl | rfl, y, rfl | rfl | rfl, hne, hz⟩
      · exact absurd rfl hne
      · exact Or.inl (Or.inl hz)
      · exact Or.inr (by rwa [segment_symm ℝ])
      · exact Or.inl (Or.inl (by rwa [segment_symm ℝ]))
      · exact absurd rfl hne
      · exact Or.inl (Or.inr hz)
      · exact Or.inr hz
      · exact Or.inl (Or.inr (by rwa [segment_symm ℝ]))
      · exact absurd rfl hne

  have hTriIntEqOfHullEq : ∀ T₁ T₂ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      det2D (T₁.2.1 - T₁.1) (T₁.2.2 - T₁.1) ≠ 0 →
      det2D (T₂.2.1 - T₂.1) (T₂.2.2 - T₂.1) ≠ 0 →
      triHull2D T₁ = triHull2D T₂ →
      triInt2D T₁ = triInt2D T₂ := by
    have hRotHull : ∀ a b c : ℝ × ℝ, triHull2D (b, c, a) = triHull2D (a, b, c) := by
      intro a b c
      unfold triHull2D
      congr 1; ext x; simp; tauto
    have hRotDet : ∀ a b c : ℝ × ℝ, det2D (c - b) (a - b) = det2D (b - a) (c - a) := by
      intro a b c; simp [det2D]; ring
    have hSubVerts : ∀ (U V : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        det2D (U.2.1 - U.1) (U.2.2 - U.1) ≠ 0 →
        triHull2D U = triHull2D V →
        ({U.1, U.2.1, U.2.2} : Set (ℝ × ℝ)) ⊆ {V.1, V.2.1, V.2.2} := by
      rintro ⟨a, b, c⟩ ⟨d, e, f⟩ hdet hHull x hx
      dsimp only at hdet
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hxa | hxb | hxc
      · rw [hxa]
        exact hVertMem a b c d e f hdet hHull
      · rw [hxb]
        have hdet' : det2D (c - b) (a - b) ≠ 0 := by rwa [hRotDet]
        have hHull' : triHull2D (b, c, a) = triHull2D (d, e, f) := by rwa [hRotHull]
        exact hVertMem b c a d e f hdet' hHull'
      · rw [hxc]
        have hdet' : det2D (a - c) (b - c) ≠ 0 := by rw [hRotDet, hRotDet]; exact hdet
        have hHull' : triHull2D (c, a, b) = triHull2D (d, e, f) := by
          rw [hRotHull, hRotHull]; exact hHull
        exact hVertMem c a b d e f hdet' hHull'
    intro T₁ T₂ hdet₁ hdet₂ hHull
    have hVertsEq : ({T₁.1, T₁.2.1, T₁.2.2} : Set (ℝ × ℝ)) = {T₂.1, T₂.2.1, T₂.2.2} :=
      Set.Subset.antisymm (hSubVerts T₁ T₂ hdet₁ hHull) (hSubVerts T₂ T₁ hdet₂ hHull.symm)
    have hEdgesEq : triEdges2D T₁ = triEdges2D T₂ := by
      rw [hTriEdgesChar T₁ hdet₁, hTriEdgesChar T₂ hdet₂, hVertsEq]
    unfold triInt2D
    rw [hHull, hEdgesEq]

  let orientMapTri (swap : Bool) (f : ℝ × ℝ → ℝ × ℝ)
      (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
    if swap then (f T.1, f T.2.2, f T.2.1) else (f T.1, f T.2.1, f T.2.2)

  have hOrientAffProps : ∀ (swap : Bool) (f : ℝ × ℝ → ℝ × ℝ)
      (A A_inv : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ)) (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      (∀ p, A_inv (A p) = p) →
      Set.EqOn f A (triHull2D T) →
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
      0 < (if swap then (-1 : ℝ) else 1) * affDet A →
      let T' := orientMapTri swap f T
      0 < det2D (T'.2.1 - T'.1) (T'.2.2 - T'.1) ∧
      triHull2D T' = f '' triHull2D T ∧
      triInt2D T' = f '' triInt2D T := by
    intro swap f A A_inv T hLeft hEq hdetT hSgn
    dsimp only
    have hf1 : f T.1 = A T.1 := hEq (subset_convexHull ℝ _ (by simp))
    have hf2 : f T.2.1 = A T.2.1 := hEq (subset_convexHull ℝ _ (by simp))
    have hf3 : f T.2.2 = A T.2.2 := hEq (subset_convexHull ℝ _ (by simp))
    have hT'_eq : orientMapTri swap f T = orientMapTri swap A T := by
      cases swap <;> simp [orientMapTri, hf1, hf2, hf3]
    have hSegImg : ∀ x y : ℝ × ℝ, A '' segment ℝ x y = segment ℝ (A x) (A y) := by
      intro x y
      rw [← convexHull_pair, AffineMap.image_convexHull, Set.image_pair, convexHull_pair]
    have hVertSetImg : ({(orientMapTri swap A T).1, (orientMapTri swap A T).2.1,
        (orientMapTri swap A T).2.2} : Set (ℝ × ℝ)) = A '' {T.1, T.2.1, T.2.2} := by
      cases swap
      · ext z; simp [orientMapTri]
      · ext z; simp [orientMapTri]; tauto
    have hHullEq : triHull2D (orientMapTri swap f T) = f '' triHull2D T := by
      rw [hT'_eq, hEq.image_eq]
      unfold triHull2D
      rw [AffineMap.image_convexHull, hVertSetImg]
    have hEdgesEq : triEdges2D (orientMapTri swap A T) = A '' triEdges2D T := by
      unfold triEdges2D
      rw [Set.image_union, Set.image_union, hSegImg, hSegImg, hSegImg]
      cases swap
      · rfl
      · dsimp [orientMapTri]
        ext z
        simp only [Set.mem_union, segment_symm ℝ (A T.2.2) (A T.1),
          segment_symm ℝ (A T.2.1) (A T.2.2), segment_symm ℝ (A T.1) (A T.2.1)]
        tauto
    have hInjA : Function.Injective A := Function.LeftInverse.injective hLeft
    have hIntEq : triInt2D (orientMapTri swap f T) = f '' triInt2D T := by
      have hEqInt : Set.EqOn f A (triInt2D T) := hEq.mono (fun _ hx => hx.1)
      rw [hT'_eq, hEqInt.image_eq]
      unfold triInt2D
      rw [Set.image_sdiff hInjA, ← hEdgesEq]
      unfold triHull2D
      rw [AffineMap.image_convexHull, hVertSetImg]
    have hDetPos : 0 < det2D ((orientMapTri swap f T).2.1 - (orientMapTri swap f T).1)
        ((orientMapTri swap f T).2.2 - (orientMapTri swap f T).1) := by
      rw [hT'_eq]
      cases swap
      · dsimp [orientMapTri]
        rw [hAffDetScale A T.1 T.2.1 T.2.2]
        simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hSgn
        exact mul_pos hSgn hdetT
      · dsimp [orientMapTri]
        have hanti : det2D (A T.2.2 - A T.1) (A T.2.1 - A T.1) =
            - det2D (A T.2.1 - A T.1) (A T.2.2 - A T.1) := by
          simp [det2D]; ring
        rw [hanti, hAffDetScale A T.1 T.2.1 T.2.2]
        simp only [↓reduceIte] at hSgn
        have : - (affDet A * det2D (T.2.1 - T.1) (T.2.2 - T.1)) =
            ((-1 : ℝ) * affDet A) * det2D (T.2.1 - T.1) (T.2.2 - T.1) := by ring
        rw [this]
        exact mul_pos hSgn hdetT
    exact ⟨hDetPos, hHullEq, hIntEq⟩

  
  have hUnpackPara : ∀ (Q : List (ℝ × ℝ))
      (tris uTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (Φ : ℝ × ℝ → ℝ × ℝ),
      PolyTriangulationData Q 1 tris →
      ParabolaHomeoData Q tris uTris Φ →
      let M := Q.length
      let C := parabolaPoly M
      let convC : Set (ℝ × ℝ) := convexHull ℝ {p | p ∈ C}
      let D : Set (ℝ × ℝ) := ⋃ t ∈ tris, triHull2D t
      let Φ_inv := Function.invFunOn Φ convC
      Set.InvOn Φ_inv Φ convC D ∧
      Set.BijOn Φ convC D ∧
      Set.BijOn Φ_inv D convC ∧
      ContinuousOn Φ convC ∧
      ContinuousOn Φ_inv D ∧
      List.Pairwise (fun u₁ u₂ => Disjoint (triInt2D u₁) (triInt2D u₂)) uTris ∧
      (∀ u ∈ uTris, ∃ A A_inv : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ),
        (∀ p, A_inv (A p) = p) ∧ (∀ q, A (A_inv q) = q) ∧
        0 < affDet A ∧ 0 < affDet A_inv ∧ Set.EqOn Φ A (triHull2D u)) ∧
      (∀ i : Fin M, ∀ β ∈ Set.Icc (0 : ℝ) 1,
        let ci : ℝ × ℝ := ((i.val : ℝ), (i.val : ℝ) ^ 2)
        let j : ℕ := (i.val + 1) % M
        let cj : ℝ × ℝ := ((j : ℝ), (j : ℝ) ^ 2)
        Φ_inv ((1 - β) • (Q[i.val]'i.isLt) +
          β • (Q[j]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) =
            (1 - β) • ci + β • cj) := by
    intro Q tris uTris Φ hPT hPara
    dsimp only
    let M := Q.length
    let C := parabolaPoly M
    let convC : Set (ℝ × ℝ) := convexHull ℝ {p | p ∈ C}
    let D : Set (ℝ × ℝ) := ⋃ t ∈ tris, triHull2D t
    let Φ_inv := Function.invFunOn Φ convC
    obtain ⟨_, _, hDisj_tris, _, _, _⟩ := hPT
    obtain ⟨hLen_ut, hCover_u, hTris_det, hUTris_det, hBij, _, hAff_k, hBdry⟩ := hPara
    have hInv : Set.InvOn Φ_inv Φ convC D := hBij.invOn_invFunOn
    have hMaps_inv : Set.MapsTo Φ_inv D convC := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := hBij.surjOn hy
      rw [hInv.1 hx]
      exact hx
    have hBij_inv : Set.BijOn Φ_inv D convC := hInv.symm.bijOn hMaps_inv hBij.mapsTo
    have hIdxChart : ∀ (k : Fin tris.length) (hk : k.val < uTris.length),
        let u := uTris[k.val]'hk
        let t := tris[k.val]'k.isLt
        Φ '' triInt2D u = triInt2D t ∧
        ∃ A A_inv : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ),
          (∀ p, A_inv (A p) = p) ∧ (∀ q, A (A_inv q) = q) ∧
          0 < affDet A ∧ 0 < affDet A_inv ∧
          Set.EqOn Φ A (triHull2D u) ∧
          Set.EqOn Φ_inv A_inv (triHull2D t) := by
      intro k hk
      dsimp only
      set u := uTris[k.val]'hk
      set t := tris[k.val]'k.isLt
      obtain ⟨hImg_k, m00, m01, m10, m11, b0, b1, hd_k, hFormula_k⟩ := hAff_k k hk
      let A := pcr_mkAff2D m00 m01 m10 m11 b0 b1
      let A_inv := pcr_mkAffInv2D m00 m01 m10 m11 b0 b1
      obtain ⟨hLA, hRA, hDetA, hDetAinv⟩ := hMkAffInv_props m00 m01 m10 m11 b0 b1 hd_k
      have hEq_u : Set.EqOn Φ A (triHull2D u) := by
        intro p hp
        rw [hFormula_k p hp, hMkAff_apply]
      have hEq_t : Set.EqOn Φ_inv A_inv (triHull2D t) := by
        intro y hy
        rw [← hImg_k] at hy
        rcases hy with ⟨x, hx, rfl⟩
        have hx_conv : x ∈ convC := by
          dsimp [convC, C, M]
          rw [← hCover_u]
          exact Set.mem_iUnion₂.mpr ⟨u, List.getElem_mem hk, hx⟩
        rw [hInv.1 hx_conv, hEq_u hx, hLA x]
      have hdu : 0 < det2D (u.2.1 - u.1) (u.2.2 - u.1) := hUTris_det u (List.getElem_mem hk)
      have hdt : 0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) := (hTris_det t (List.getElem_mem k.isLt)).2.2.2
      obtain ⟨hDet_u', hHull_u', hInt_u'⟩ := hOrientAffProps false Φ A A_inv u hLA hEq_u hdu
        (by simpa using hDetA)
      have hHull_eq_t : triHull2D (orientMapTri false Φ u) = triHull2D t :=
        hHull_u'.trans hImg_k
      have hInt_eq_t : triInt2D (orientMapTri false Φ u) = triInt2D t :=
        hTriIntEqOfHullEq _ _ (ne_of_gt hDet_u') (ne_of_gt hdt) hHull_eq_t
      exact ⟨hInt_u'.symm.trans hInt_eq_t, A, A_inv, hLA, hRA, hDetA, hDetAinv, hEq_u, hEq_t⟩

    have hDisj_u : List.Pairwise (fun u₁ u₂ => Disjoint (triInt2D u₁) (triInt2D u₂)) uTris := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      have hi_t : i < tris.length := hLen_ut ▸ hi
      have hj_t : j < tris.length := hLen_ut ▸ hj
      have hDisj_ij : Disjoint (triInt2D (tris[i]'hi_t)) (triInt2D (tris[j]'hj_t)) :=
        List.pairwise_iff_getElem.mp hDisj_tris i j hi_t hj_t hij
      have hInt_i : Φ '' triInt2D (uTris[i]'hi) = triInt2D (tris[i]'hi_t) :=
        (hIdxChart ⟨i, hi_t⟩ hi).1
      have hInt_j : Φ '' triInt2D (uTris[j]'hj) = triInt2D (tris[j]'hj_t) :=
        (hIdxChart ⟨j, hj_t⟩ hj).1
      rw [Set.disjoint_left]
      intro p hp_i hp_j
      have hΦ_i : Φ p ∈ triInt2D (tris[i]'hi_t) := by
        rw [← hInt_i]; exact Set.mem_image_of_mem Φ hp_i
      have hΦ_j : Φ p ∈ triInt2D (tris[j]'hj_t) := by
        rw [← hInt_j]; exact Set.mem_image_of_mem Φ hp_j
      exact Set.disjoint_left.mp hDisj_ij hΦ_i hΦ_j

    have hUChart : ∀ u ∈ uTris, ∃ A A_inv : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ),
        (∀ p, A_inv (A p) = p) ∧ (∀ q, A (A_inv q) = q) ∧
        0 < affDet A ∧ 0 < affDet A_inv ∧ Set.EqOn Φ A (triHull2D u) := by
      intro u hu
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu
      have hk_t : k < tris.length := hLen_ut ▸ hk
      obtain ⟨_, A, A_inv, hLA, hRA, hDetA, hDetAinv, hEq_u, _⟩ := hIdxChart ⟨k, hk_t⟩ hk
      exact ⟨A, A_inv, hLA, hRA, hDetA, hDetAinv, hEq_u⟩

    have hCont_Φ : ContinuousOn Φ convC := by
      dsimp [convC, C, M]
      rw [← hCover_u]
      refine hContList uTris (fun u hu => ?_)
      obtain ⟨A, _, _, _, _, _, hEq_u⟩ := hUChart u hu
      exact A.continuous_of_finiteDimensional.continuousOn.congr hEq_u

    have hCont_Φinv : ContinuousOn Φ_inv D := by
      refine hContList tris (fun t ht => ?_)
      obtain ⟨k, hk_t, rfl⟩ := List.mem_iff_getElem.mp ht
      have hk_u : k < uTris.length := hLen_ut.symm ▸ hk_t
      obtain ⟨_, _, A_inv, _, _, _, _, _, hEq_t⟩ := hIdxChart ⟨k, hk_t⟩ hk_u
      exact A_inv.continuous_of_finiteDimensional.continuousOn.congr hEq_t

    have hBdry_inv : ∀ i : Fin M, ∀ β ∈ Set.Icc (0 : ℝ) 1,
        let ci : ℝ × ℝ := ((i.val : ℝ), (i.val : ℝ) ^ 2)
        let j : ℕ := (i.val + 1) % M
        let cj : ℝ × ℝ := ((j : ℝ), (j : ℝ) ^ 2)
        Φ_inv ((1 - β) • (Q[i.val]'i.isLt) +
          β • (Q[j]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) =
            (1 - β) • ci + β • cj := by
      intro i β hβ
      dsimp only
      let ci : ℝ × ℝ := ((i.val : ℝ), (i.val : ℝ) ^ 2)
      let j : ℕ := (i.val + 1) % M
      let cj : ℝ × ℝ := ((j : ℝ), (j : ℝ) ^ 2)
      have hci_C : ci ∈ C := List.mem_ofFn.mpr ⟨i, rfl⟩
      have hcj_C : cj ∈ C :=
        List.mem_ofFn.mpr ⟨⟨j, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩, rfl⟩
      have hci_conv : ci ∈ convC := subset_convexHull ℝ {p | p ∈ C} hci_C
      have hcj_conv : cj ∈ convC := subset_convexHull ℝ {p | p ∈ C} hcj_C
      have hc_seg : (1 - β) • ci + β • cj ∈ convC :=
        (convex_convexHull ℝ {p | p ∈ C}) hci_conv hcj_conv
          (sub_nonneg.mpr hβ.2) hβ.1 (sub_add_cancel 1 β)
      rw [← hBdry i β hβ, hInv.1 hc_seg]

    exact ⟨hInv, hBij, hBij_inv, hCont_Φ, hCont_Φinv, hDisj_u, hUChart, hBdry_inv⟩

  have hTransportMesh : ∀ (swap : Bool) (X Y : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ × ℝ)
      (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      Set.BijOn f X Y →
      tris ≠ [] →
      (⋃ T ∈ tris, triHull2D T) = X →
      (∀ T ∈ tris, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1)) →
      List.Pairwise (fun T₁ T₂ => Disjoint (triInt2D T₁) (triInt2D T₂)) tris →
      (∀ T ∈ tris, ∃ A A_inv : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ),
        (∀ p, A_inv (A p) = p) ∧ Set.EqOn f A (triHull2D T) ∧
        0 < (if swap then (-1 : ℝ) else 1) * affDet A) →
      let tris' := tris.map (orientMapTri swap f)
      tris' ≠ [] ∧
      (⋃ d ∈ tris', triHull2D d) = Y ∧
      (∀ d ∈ tris', 0 < det2D (d.2.1 - d.1) (d.2.2 - d.1)) ∧
      List.Pairwise (fun d₁ d₂ => Disjoint (triInt2D d₁) (triInt2D d₂)) tris' := by
    intro swap X Y f tris hBij_f hNe hCov hDet hDisj hLocAff
    dsimp only
    have hEach : ∀ T ∈ tris,
        let T' := orientMapTri swap f T
        0 < det2D (T'.2.1 - T'.1) (T'.2.2 - T'.1) ∧
        triHull2D T' = f '' triHull2D T ∧
        triInt2D T' = f '' triInt2D T := by
      intro T hT
      obtain ⟨A, A_inv, hLA, hEq, hSgn⟩ := hLocAff T hT
      exact hOrientAffProps swap f A A_inv T hLA hEq (hDet T hT) hSgn
    refine ⟨?_, ?_, ?_, ?_⟩
    · cases tris with
      | nil => exact absurd rfl hNe
      | cons hd tl => simp
    · rw [← hBij_f.image_eq, ← hCov]
      ext y
      simp only [Set.mem_iUnion, List.mem_map, Set.mem_image]
      constructor
      · rintro ⟨d, ⟨T, hT, rfl⟩, hy⟩
        rw [(hEach T hT).2.1] at hy
        rcases hy with ⟨x, hx, rfl⟩
        exact ⟨x, ⟨T, hT, hx⟩, rfl⟩
      · rintro ⟨x, ⟨T, hT, hx⟩, rfl⟩
        refine ⟨orientMapTri swap f T, ⟨T, hT, rfl⟩, ?_⟩
        rw [(hEach T hT).2.1]
        exact Set.mem_image_of_mem f hx
    · intro d hd
      rcases List.mem_map.mp hd with ⟨T, hT, rfl⟩
      exact (hEach T hT).1
    · rw [List.pairwise_map, List.pairwise_iff_getElem]
      intro i j hi hj hij
      have hDisj_ij : Disjoint (triInt2D (tris[i]'hi)) (triInt2D (tris[j]'hj)) :=
        List.pairwise_iff_getElem.mp hDisj i j hi hj hij
      have hInt_i : triInt2D (orientMapTri swap f (tris[i]'hi)) = f '' triInt2D (tris[i]'hi) :=
        (hEach _ (List.getElem_mem hi)).2.2
      have hInt_j : triInt2D (orientMapTri swap f (tris[j]'hj)) = f '' triInt2D (tris[j]'hj) :=
        (hEach _ (List.getElem_mem hj)).2.2
      rw [hInt_i, hInt_j, Set.disjoint_left]
      rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hfeq⟩
      have hx₁_X : x₁ ∈ X := by
        rw [← hCov]; exact Set.mem_iUnion₂.mpr ⟨tris[i]'hi, List.getElem_mem hi, hx₁.1⟩
      have hx₂_X : x₂ ∈ X := by
        rw [← hCov]; exact Set.mem_iUnion₂.mpr ⟨tris[j]'hj, List.getElem_mem hj, hx₂.1⟩
      have hx_eq : x₁ = x₂ := hBij_f.injOn hx₁_X hx₂_X hfeq.symm
      rw [← hx_eq] at hx₂
      exact Set.disjoint_left.mp hDisj_ij hx₁ hx₂

  
  let φ_ori := zhpewApplyOri useRefl
  let Q_ori := Q_hat.map φ_ori
  have hLenOri : Q_ori.length = Q_dom.length := by
    dsimp [Q_ori]; rw [List.length_map, hLenEq]
  let M := Q_dom.length
  let C := parabolaPoly M
  let convC : Set (ℝ × ℝ) := convexHull ℝ {p | p ∈ C}
  let D₂ : Set (ℝ × ℝ) := ⋃ t ∈ tris_tar, triHull2D t
  let P_car : Set (ℝ × ℝ) := ⋃ P ∈ P_list, triHull2D P

  obtain ⟨hInv₁, hBij₁, hBij₁_inv, hCont₁, hCont₁_inv, hDisj_u₁, hChart_u₁, hBdry₁_inv⟩ :=
    hUnpackPara Q_dom tris_dom uTris_dom Φ₁ hPT_dom hPara_dom
  rw [← hDomEq] at hInv₁ hBij₁ hBij₁_inv hCont₁_inv

  obtain ⟨hInv₂, hBij₂, hBij₂_inv, hCont₂, _, hDisj_u₂, hChart_u₂, _⟩ :=
    hUnpackPara Q_ori tris_tar uTris_tar Φ₂ hPT_tar hPara_tar
  rw [hLenOri] at hInv₂ hBij₂ hBij₂_inv hCont₂

  let Φ₁_inv := Function.invFunOn Φ₁ convC
  let Φ₂_inv := Function.invFunOn Φ₂ convC

  have hInv_ori : Set.InvOn φ_ori φ_ori D₂ P_car :=
    ⟨fun x _ => hOri_inv useRefl x, fun y _ => hOri_inv useRefl y⟩
  have hMaps_ori_fwd : Set.MapsTo φ_ori D₂ P_car := by
    intro x hx
    dsimp [P_car]
    rw [hTarEq]
    exact Set.mem_image_of_mem φ_ori hx
  have hMaps_ori_bwd : Set.MapsTo φ_ori P_car D₂ := by
    intro y hy
    dsimp [P_car] at hy
    rw [hTarEq] at hy
    rcases hy with ⟨x, hx, rfl⟩
    dsimp [φ_ori]
    rwa [hOri_inv useRefl x]
  have hBij_ori : Set.BijOn φ_ori D₂ P_car :=
    hInv_ori.bijOn hMaps_ori_fwd hMaps_ori_bwd
  have hBij_ori_inv : Set.BijOn φ_ori P_car D₂ :=
    hInv_ori.symm.bijOn hMaps_ori_bwd hMaps_ori_fwd

  let f_push : ℝ × ℝ → ℝ × ℝ := fun z => φ_ori (Φ₂ z)
  let ψ_2d : ℝ × ℝ → ℝ × ℝ := fun p => φ_ori (Φ₂ (Φ₁_inv p))
  let ψ_inv : ℝ × ℝ → ℝ × ℝ := fun q => Φ₁ (Φ₂_inv (φ_ori q))

  have hBij_push : Set.BijOn f_push convC P_car := hBij_ori.comp hBij₂
  have hBij_ψ : Set.BijOn ψ_2d D_dom P_car := hBij_ori.comp (hBij₂.comp hBij₁_inv)
  have hBij_ψ_inv : Set.BijOn ψ_inv P_car D_dom := hBij₁.comp (hBij₂_inv.comp hBij_ori_inv)

  have hRight_ψ : ∀ q ∈ P_car, ψ_2d (ψ_inv q) = q := by
    intro q hq
    have hq_D₂ : φ_ori q ∈ D₂ := hMaps_ori_bwd hq
    have hw_conv : Φ₂_inv (φ_ori q) ∈ convC := hBij₂_inv.mapsTo hq_D₂
    dsimp [ψ_2d, ψ_inv, Φ₁_inv, Φ₂_inv, convC, C, M, φ_ori] at hw_conv hq_D₂ ⊢
    rw [hInv₁.1 hw_conv, hInv₂.2 hq_D₂, hOri_inv useRefl q]

  have hCont_ori : Continuous φ_ori := by
    have hfun : φ_ori = oriAff useRefl := funext fun p => (hOri_eq useRefl p).symm
    rw [hfun]
    exact (oriAff useRefl).continuous_of_finiteDimensional
  have hCont_ψ : ContinuousOn ψ_2d D_dom :=
    hCont_ori.comp_continuousOn (hCont₂.comp hCont₁_inv hBij₁_inv.mapsTo)

  
  have hTrisDomNe : tris_dom ≠ [] := by
    intro hnil
    rcases hDomNe with ⟨x, hx⟩
    rw [hDomEq, hnil] at hx
    simp at hx
  have hUTrisDomNe : uTris_dom ≠ [] := by
    intro hnil
    have hlen0 : tris_dom.length = 0 := by
      rw [← hPara_dom.1, hnil, List.length_nil]
    exact hTrisDomNe (List.eq_nil_of_length_eq_zero hlen0)
  have hCover_u₂ : (⋃ U ∈ uTris_tar, triHull2D U) = convC := by
    have hcov : (⋃ u ∈ uTris_tar, triHull2D u) =
        convexHull ℝ {p | p ∈ parabolaPoly Q_ori.length} := hPara_tar.2.1
    dsimp [convC, C, M]
    rwa [hLenOri] at hcov

  let midParabTris := uTris_dom.flatMap (fun T => uTris_tar.flatMap (fun U => clipTriPair2D T U))
  obtain ⟨hMidNe, hMidCov, hMidDet, hMidDisj, hMidSub⟩ :=
    hRef convC uTris_dom uTris_tar hUTrisDomNe hPara_dom.2.2.2.1 hDisj_u₁ hPara_dom.2.1
      hPara_tar.2.2.2.1 hDisj_u₂ hCover_u₂

  
  let pushedTris := midParabTris.map (orientMapTri useRefl f_push)
  have hPushLocAff : ∀ Z ∈ midParabTris, ∃ M_aff M_inv : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ),
      (∀ p, M_inv (M_aff p) = p) ∧ Set.EqOn f_push M_aff (triHull2D Z) ∧
      0 < (if useRefl then (-1 : ℝ) else 1) * affDet M_aff := by
    intro Z hZ
    obtain ⟨_, u₂, hu₂, hSub_u₂⟩ := hMidSub Z hZ
    obtain ⟨A₂, A₂_inv, hLA₂, _, hDetA₂, _, hEq_u₂⟩ := hChart_u₂ u₂ hu₂
    let M_aff := (oriAff useRefl).comp A₂
    let M_inv := A₂_inv.comp (oriAff useRefl)
    refine ⟨M_aff, M_inv, ?_, ?_, ?_⟩
    · intro p
      dsimp [M_aff, M_inv]
      rw [hOriAff_inv, hLA₂]
    · intro z hz
      dsimp [f_push, M_aff, φ_ori]
      rw [hEq_u₂ (hSub_u₂ hz), hOri_eq]
    · rw [hAffCompDet, hOriAff_det]
      have hsq : (if useRefl then (-1 : ℝ) else 1) * ((if useRefl then -1 else 1) * affDet A₂) =
          affDet A₂ := by cases useRefl <;> simp
      rwa [hsq]

  obtain ⟨hPushNe, hPushCov, hPushDet, hPushDisj⟩ :=
    hTransportMesh useRefl convC P_car f_push midParabTris
      hBij_push hMidNe hMidCov hMidDet hMidDisj hPushLocAff

  
  let tarRefTris := pushedTris.flatMap (fun T => P_list.flatMap (fun U => clipTriPair2D T U))
  obtain ⟨hTarRefNe, hTarRefCov, hTarRefDet, hTarRefDisj, hTarRefSub⟩ :=
    hRef P_car pushedTris P_list hPushNe hPushDet hPushDisj hPushCov
      hPDet hPDisj rfl

  have hPullChart : ∀ W ∈ tarRefTris,
      (∃ P ∈ P_list, triHull2D W ⊆ triHull2D P) ∧
      ∃ N N_inv : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ),
        (∀ q, N_inv (N q) = q) ∧
        Set.EqOn ψ_inv N (triHull2D W) ∧
        0 < (if useRefl then (-1 : ℝ) else 1) * affDet N := by
    intro W hW
    obtain ⟨⟨Z', hZ', hSub_Z'⟩, ⟨P, hP, hSub_P⟩⟩ := hTarRefSub W hW
    rcases List.mem_map.mp hZ' with ⟨Z, hZ, rfl⟩
    obtain ⟨⟨u₁, hu₁, hSub_u₁⟩, ⟨u₂, hu₂, hSub_u₂⟩⟩ := hMidSub Z hZ
    obtain ⟨A₁, A₁_inv, hLA₁, _, hDetA₁, _, hEq_u₁⟩ := hChart_u₁ u₁ hu₁
    obtain ⟨A₂, A₂_inv, hLA₂, hRA₂, hDetA₂, hDetA₂inv, hEq_u₂⟩ := hChart_u₂ u₂ hu₂
    obtain ⟨M_aff, M_inv, hLM, hEq_Z_push, hSgnM⟩ := hPushLocAff Z hZ
    have hHull_Z' : triHull2D (orientMapTri useRefl f_push Z) = f_push '' triHull2D Z :=
      (hOrientAffProps useRefl f_push M_aff M_inv Z hLM hEq_Z_push (hMidDet Z hZ) hSgnM).2.1
    let N : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) := A₁.comp (A₂_inv.comp (oriAff useRefl))
    let N_inv : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) := (oriAff useRefl).comp (A₂.comp A₁_inv)
    refine ⟨⟨P, hP, hSub_P⟩, N, N_inv, ?_, ?_, ?_⟩
    · intro q
      dsimp [N, N_inv]
      rw [hLA₁, hRA₂, hOriAff_inv]
    · intro q hq
      have hq_img : q ∈ f_push '' triHull2D Z := by
        rw [← hHull_Z']; exact hSub_Z' hq
      rcases hq_img with ⟨z, hz, hpush_z⟩
      have hz_conv : z ∈ convC := by
        rw [← hMidCov]; exact Set.mem_iUnion₂.mpr ⟨Z, hZ, hz⟩
      have hφq : φ_ori q = Φ₂ z := by
        rw [← hpush_z]
        dsimp [f_push, φ_ori]
        exact hOri_inv useRefl (Φ₂ z)
      have hΦ2inv_q : Φ₂_inv (φ_ori q) = z := by
        dsimp [Φ₂_inv, convC, C, M] at hz_conv ⊢
        rw [hφq, hInv₂.1 hz_conv]
      have hA2inv_q : A₂_inv (oriAff useRefl q) = z := by
        rw [hOri_eq, show zhpewApplyOri useRefl q = φ_ori q from rfl, hφq, hEq_u₂ (hSub_u₂ hz), hLA₂]
      dsimp [ψ_inv, N]
      rw [hΦ2inv_q, hA2inv_q, hEq_u₁ (hSub_u₁ hz)]
    · rw [hAffCompDet, hAffCompDet, hOriAff_det]
      have hsq : (if useRefl then (-1 : ℝ) else 1) *
          (affDet A₁ * (affDet A₂_inv * (if useRefl then -1 else 1))) =
          affDet A₁ * affDet A₂_inv := by
        cases useRefl <;> simp
      rw [hsq]
      exact mul_pos hDetA₁ hDetA₂inv

  let domTris2D := tarRefTris.map (orientMapTri useRefl ψ_inv)
  obtain ⟨hDomTrisNe, hDomTrisCov, hDomTrisDet, hDomTrisDisj⟩ :=
    hTransportMesh useRefl P_car D_dom ψ_inv tarRefTris
      hBij_ψ_inv hTarRefNe hTarRefCov hTarRefDet hTarRefDisj
      (fun W hW => (hPullChart W hW).2)

  refine ⟨domTris2D, ψ_2d, hDomTrisNe, hDomTrisCov, hDomTrisDet, hDomTrisDisj,
    hCont_ψ, hBij_ψ, ?_, ?_⟩
  · intro d hd
    rcases List.mem_map.mp hd with ⟨W, hW, rfl⟩
    obtain ⟨⟨P, hP, hSub_P⟩, N, N_inv, hLN, hEq_W, hSgnN⟩ := hPullChart W hW
    have hHull_d : triHull2D (orientMapTri useRefl ψ_inv W) = ψ_inv '' triHull2D W :=
      (hOrientAffProps useRefl ψ_inv N N_inv W hLN hEq_W (hTarRefDet W hW) hSgnN).2.1
    refine ⟨⟨N_inv, ?_⟩, ⟨P, hP, ?_⟩⟩
    · intro p hp
      rw [hHull_d] at hp
      rcases hp with ⟨q, hq, rfl⟩
      have hq_Pcar : q ∈ P_car := Set.mem_iUnion₂.mpr ⟨P, hP, hSub_P hq⟩
      rw [hRight_ψ q hq_Pcar, hEq_W hq, hLN q]
    · rintro y ⟨p, hp, rfl⟩
      rw [hHull_d] at hp
      rcases hp with ⟨q, hq, rfl⟩
      have hq_Pcar : q ∈ P_car := Set.mem_iUnion₂.mpr ⟨P, hP, hSub_P hq⟩
      rw [hRight_ψ q hq_Pcar]
      exact hSub_P hq
  · intro i hi hj β hβ
    have hDomSeg := hBdry₁_inv i β hβ
    dsimp only at hDomSeg
    let i_ori : Fin Q_ori.length := ⟨i.val, by rw [hLenOri]; exact i.isLt⟩
    have hTarSeg := hPara_tar.2.2.2.2.2.2.2 i_ori β hβ
    dsimp only at hTarSeg
    have hj_ori : (i_ori.val + 1) % (Q_hat.map (zhpewApplyOri useRefl)).length =
        (i.val + 1) % Q_dom.length := by
      change (i.val + 1) % Q_ori.length = (i.val + 1) % Q_dom.length
      rw [hLenOri]
    have hqi_eq : (Q_hat.map (zhpewApplyOri useRefl))[i_ori.val]'i_ori.isLt =
        zhpewApplyOri useRefl (Q_hat[i.val]'hi) :=
      List.getElem_map _
    have hqj_eq :
        (Q_hat.map (zhpewApplyOri useRefl))[(i_ori.val + 1) % (Q_hat.map (zhpewApplyOri useRefl)).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i_ori.isLt)) =
          zhpewApplyOri useRefl (Q_hat[(i.val + 1) % Q_dom.length]'hj) := by
      rw [List.getElem_map]
      congr 2
    dsimp [ψ_2d, Φ₁_inv, convC, C, M, φ_ori]
    rw [hDomSeg]
    have hArgEq : ((1 - β) • ((i.val : ℝ), (i.val : ℝ) ^ 2) +
        β • ((((i.val + 1) % Q_dom.length : ℕ) : ℝ),
             (((i.val + 1) % Q_dom.length : ℕ) : ℝ) ^ 2)) =
        ((1 - β) • ((i_ori.val : ℝ), (i_ori.val : ℝ) ^ 2) +
        β • ((((i_ori.val + 1) % (Q_hat.map (zhpewApplyOri useRefl)).length : ℕ) : ℝ),
             (((i_ori.val + 1) % (Q_hat.map (zhpewApplyOri useRefl)).length : ℕ) : ℝ) ^ 2)) := by
      rw [hj_ori]
    rw [hArgEq, hTarSeg, hqi_eq, hqj_eq]
    cases useRefl
    · rfl
    · ext
      · simp [zhpewApplyOri]
      · simp [zhpewApplyOri]; ring

