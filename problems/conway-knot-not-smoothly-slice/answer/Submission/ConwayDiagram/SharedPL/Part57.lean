import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part05
import Submission.ConwayDiagram.SharedPL.Part30
import Submission.ConwayDiagram.SharedPL.Part31

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem residual_cap_flags_and_bdry_cycle : ∀ (O_B : Set R3) (K K₁ : CombMan3)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
      (g : ℝ × ℝ → (Fin K.n → ℝ))
      (DVerts : Finset (Fin K₁.n))
      (qPos : Fin K₁.n → ℝ × ℝ)
      (dTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (g₁ : ℝ × ℝ → (Fin K₁.n → ℝ))
      (sideOfTet : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool)
      (dStarVerts : Fin K₁.n → List (Fin K₁.n))
      (puncData : Fin K₁.n → Bool → R3 × Fin 3 × ℝ × ℝ × ℝ)
      (wallTris : Fin K₁.n → Bool → List (R3 × R3 × R3))
      (Ψ_wall : Fin K₁.n → Bool → R3 → (Fin K₁.n → ℝ))
      (rimSegs : Fin K₁.n → Bool →
        List ((ℝ × ℝ) × (ℝ × ℝ) × Finset (Fin K₁.n) × Finset (Fin K₁.n))),
      IsConformedFullDisk O_B K K₁ ι₁ g DVerts qPos dTris g₁ →
      CoherentTwoSidedLinkData K₁ DVerts qPos dTris sideOfTet dStarVerts puncData →
      ValidWallFanFamily K₁ DVerts qPos dTris g₁ sideOfTet dStarVerts wallTris Ψ_wall rimSegs →
      ∃ (resFlags : Fin K₁.n → Bool → List (ResFlagItem K₁))
        (bdryChain : Fin K₁.n → Bool → List (Finset (Fin K₁.n) × Finset (Fin K₁.n))),
        ∀ u ∈ DVerts, ∀ b : Bool,
          ResidualCapComplexData K₁ DVerts qPos sideOfTet puncData rimSegs u b
            (resFlags u b) (bdryChain u b) :=
by
  intro O_B K K₁ ι₁ g DVerts qPos dTris g₁ sideOfTet dStarVerts puncData wallTris Ψ_wall rimSegs
    hConf hSide hWall
  have hTetCard4 : ∀ t₁ ∈ K₁.tets, (tetFinset t₁).card = 4 := by
    have hTetDet := hConf.2.2.2.2.2.2.2.1
    clear hConf hSide hWall
    intro t₁ ht₁
    have hdet := hTetDet t₁ ht₁
    have h12 : t₁.1 ≠ t₁.2.1 := fun h => by rw [h] at hdet; simp [det3Vec] at hdet
    have h13 : t₁.1 ≠ t₁.2.2.1 := fun h => by rw [h] at hdet; simp [det3Vec] at hdet
    have h14 : t₁.1 ≠ t₁.2.2.2 := fun h => by rw [h] at hdet; simp [det3Vec] at hdet
    have h23 : t₁.2.1 ≠ t₁.2.2.1 := fun h => by rw [h] at hdet; unfold det3Vec at hdet; linarith
    have h24 : t₁.2.1 ≠ t₁.2.2.2 := fun h => by rw [h] at hdet; unfold det3Vec at hdet; linarith
    have h34 : t₁.2.2.1 ≠ t₁.2.2.2 := fun h => by rw [h] at hdet; unfold det3Vec at hdet; linarith
    unfold tetFinset
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
        Finset.card_insert_of_notMem (by simp [h23, h24]),
        Finset.card_insert_of_notMem (by simp [h34]),
        Finset.card_singleton]
  have hTetsNodup : K₁.tets.Nodup := List.Nodup.of_map tetFinset hConf.2.2.2.2.2.2.1
  have hTetInj : ∀ t_a ∈ K₁.tets, ∀ t_b ∈ K₁.tets, tetFinset t_a = tetFinset t_b → t_a = t_b := by
    have hTetsMapNodup := hConf.2.2.2.2.2.2.1
    clear hConf hSide hWall
    intro t_a hta t_b htb heq
    obtain ⟨ia, hia, rfl⟩ := List.mem_iff_getElem.mp hta
    obtain ⟨ib, hib, rfl⟩ := List.mem_iff_getElem.mp htb
    have hia' : ia < (K₁.tets.map tetFinset).length := by simpa using hia
    have hib' : ib < (K₁.tets.map tetFinset).length := by simpa using hib
    have heq_map : (K₁.tets.map tetFinset)[ia]'hia' = (K₁.tets.map tetFinset)[ib]'hib' := by
      simpa using heq
    have hij : ia = ib := (List.Nodup.getElem_inj_iff hTetsMapNodup).mp heq_map
    subst hij
    rfl
  have hBaryNonneg : ∀ (s : Finset (Fin K₁.n)) (i : Fin K₁.n), 0 ≤ simpBarycenter K₁.n s i := by
    clear hConf hSide hWall
    intro s i; unfold simpBarycenter; split_ifs
    · exact one_div_nonneg.mpr (Nat.cast_nonneg _)
    · exact le_rfl
  have hBaryPos : ∀ (s : Finset (Fin K₁.n)), s.Nonempty →
      ∀ i : Fin K₁.n, 0 < simpBarycenter K₁.n s i ↔ i ∈ s := by
    clear hConf hSide hWall
    intro s hs i
    have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
    unfold simpBarycenter; split_ifs with hi
    · exact ⟨fun _ => hi, fun _ => one_div_pos.mpr hcard_pos⟩
    · simp [hi]
  have hBarySum : ∀ (s : Finset (Fin K₁.n)), s.Nonempty →
      ∑ i : Fin K₁.n, simpBarycenter K₁.n s i = 1 := by
    clear hConf hSide hWall
    intro s hs
    have hne : (s.card : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Finset.card_pos.mpr hs))
    unfold simpBarycenter
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        mul_one_div_cancel hne]
  have hBaryInj : ∀ (s₁ s₂ : Finset (Fin K₁.n)), s₁.Nonempty → s₂.Nonempty →
      simpBarycenter K₁.n s₁ = simpBarycenter K₁.n s₂ → s₁ = s₂ := by
    clear hConf hSide hWall
    intro s₁ s₂ hs₁ hs₂ hEq
    ext i; rw [← hBaryPos s₁ hs₁ i, ← hBaryPos s₂ hs₂ i, hEq]
  have hConv3 : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (a b_v c x : E),
      x ∈ convexHull ℝ ({a, b_v, c} : Set E) →
      ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
        x = α • a + β • b_v + γ • c := by
    clear hConf hSide hWall
    intro E _ _ a b_v c x hx
    let S : Set E := {q | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧
      α + β + γ = 1 ∧ q = α • a + β • b_v + γ • c}
    have hSub : ({a, b_v, c} : Set E) ⊆ S := by
      rintro q (rfl | rfl | rfl)
      · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by ring, by simp⟩
      · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by ring, by simp⟩
      · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by ring, by simp⟩
    have hConv : Convex ℝ S := by
      rintro q₁ ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hsum₁, rfl⟩
             q₂ ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hsum₂, rfl⟩ r₁ r₂ hr₁ hr₂ hrsum
      refine ⟨r₁ * α₁ + r₂ * α₂, r₁ * β₁ + r₂ * β₂, r₁ * γ₁ + r₂ * γ₂,
        by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
      module
    exact convexHull_min hSub hConv hx
  have hBdryUniqueTet : ∀ (f : Finset (Fin K₁.n)), K₁.isBdryFace f →
      ∃ t₀ ∈ K₁.tets, f ⊆ tetFinset t₀ ∧ ∀ t ∈ K₁.tets, f ⊆ tetFinset t → t = t₀ := by
    clear hConf hSide hWall
    intro f hf
    obtain ⟨t₀, ht₀_eq⟩ := List.length_eq_one_iff.mp hf.2
    have ht₀_mem_filt : t₀ ∈ K₁.tets.filter (fun t => decide (f ⊆ tetFinset t)) := by
      rw [ht₀_eq]; simp
    rw [List.mem_filter, decide_eq_true_eq] at ht₀_mem_filt
    refine ⟨t₀, ht₀_mem_filt.1, ht₀_mem_filt.2, ?_⟩
    intro t ht hsub
    have ht_filt : t ∈ K₁.tets.filter (fun t' => decide (f ⊆ tetFinset t')) :=
      List.mem_filter.mpr ⟨ht, decide_eq_true hsub⟩
    rw [ht₀_eq, List.mem_singleton] at ht_filt
    exact ht_filt

  
  have hs1 : ∀ u ∈ DVerts, ∀ b : Bool,
      let q_c := (puncData u b).1
      let i₀ := (puncData u b).2.1
      let σ₀ := (puncData u b).2.2.1
      let ρ := (puncData u b).2.2.2.1
      let η := (puncData u b).2.2.2.2
      let S_dom := plCubeBdry ρ \ cubeFacePatchOpen ρ i₀ σ₀ q_c η
      let items := rcfb_buildResFlags K₁ DVerts sideOfTet u b
      let R_car : Set (Fin K₁.n → ℝ) := ⋃ r ∈ items, flagTriHull r.2.2.2
      items.Nodup ∧
      0 < ρ ∧ (σ₀ = 1 ∨ σ₀ = -1) ∧ q_c ∈ plCubeBdry ρ ∧ q_c i₀ = σ₀ * ρ ∧ 0 < η ∧
      (∀ j : Fin 3, j ≠ i₀ → |q_c j| + η < ρ) ∧
      items ≠ [] ∧
      (∀ r ∈ items,
        let w := r.1; let s₂ := r.2.1; let t₁ := r.2.2.1; let fTri := r.2.2.2
        w ∉ DVerts ∧ w ≠ u ∧ t₁ ∈ K₁.tets ∧ sideOfTet t₁ = b ∧
        ({u, w} : Finset (Fin K₁.n)) ⊂ s₂ ∧ s₂ ⊂ tetFinset t₁ ∧
        flagTriVerts fTri =
          ({simpBarycenter K₁.n {u, w}, simpBarycenter K₁.n s₂,
            simpBarycenter K₁.n (tetFinset t₁)} : Set (Fin K₁.n → ℝ)) ∧
        0 < det3Vec (K₁.geomMap fTri.1 - K₁.pos u)
                    (K₁.geomMap fTri.2.1 - K₁.pos u)
                    (K₁.geomMap fTri.2.2 - K₁.pos u) ∧
        (∀ z ∈ flagTriHull fTri,
          z u = z w ∧
          0 < cubeNorm3 (K₁.geomMap z - K₁.pos u) ∧
          cubeSphereProj ρ (K₁.geomMap z - K₁.pos u) ∈ S_dom)) ∧
      Set.InjOn (fun z => cubeSphereProj ρ (K₁.geomMap z - K₁.pos u)) R_car ∧
      (∀ i j : Fin items.length,
        let T₁ := (items[i.val]'i.isLt).2.2.2
        let T₂ := (items[j.val]'j.isLt).2.2.2
        (i = j → T₁ = T₂) ∧
        flagTriHull T₁ ∩ flagTriHull T₂ = convexHull ℝ (flagTriVerts T₁ ∩ flagTriVerts T₂) ∧
        (i ≠ j → flagTriVerts T₁ ≠ flagTriVerts T₂)) := by
    intro u hu b
    have hTetDet := hConf.2.2.2.2.2.2.2.1
    have hStarInj := hConf.2.2.2.2.2.2.2.2.1
    have hNotSubD := hConf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    clear hConf hWall hBdryUniqueTet
    have hSideUB := hSide.2.2 u hu b
    clear hSide
    have hlkB_ne := hSideUB.1
    have hρ_pos := hSideUB.2.2.2.2.1
    have hσ₀_or := hSideUB.2.2.2.2.2.1
    have hqc_bdry := hSideUB.2.2.2.2.2.2.1
    have hqc_i0 := hSideUB.2.2.2.2.2.2.2.1
    have hη_pos := hSideUB.2.2.2.2.2.2.2.2.1
    have hqc_clear := hSideUB.2.2.2.2.2.2.2.2.2.1
    have hLinkProj := hSideUB.2.2.2.2.2.2.2.2.2.2.2
    clear hSideUB
    have hDetLinComb : ∀ (p q r : R3) (a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : ℝ),
        det3Vec (a₁ • p + b₁ • q + c₁ • r)
                (a₂ • p + b₂ • q + c₂ • r)
                (a₃ • p + b₃ • q + c₃ • r) =
          (a₁ * (b₂ * c₃ - c₂ * b₃) - b₁ * (a₂ * c₃ - c₂ * a₃) + c₁ * (a₂ * b₃ - b₂ * a₃)) *
            det3Vec p q r := by
      intro p q r a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃
      unfold det3Vec
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hGeomDiff : ∀ (z : Fin K₁.n → ℝ), (∑ i : Fin K₁.n, z i = 1) →
        K₁.geomMap z - K₁.pos u = ∑ i : Fin K₁.n, z i • (K₁.pos i - K₁.pos u) := by
      intro z hz
      calc K₁.geomMap z - K₁.pos u
          = (∑ i : Fin K₁.n, z i • K₁.pos i) - (1 : ℝ) • K₁.pos u := by simp [CombMan3.geomMap]
        _ = (∑ i : Fin K₁.n, z i • K₁.pos i) - (∑ i : Fin K₁.n, z i) • K₁.pos u := by rw [hz]
        _ = (∑ i : Fin K₁.n, z i • K₁.pos i) - (∑ i : Fin K₁.n, z i • K₁.pos u) := by
            rw [Finset.sum_smul]
        _ = ∑ i : Fin K₁.n, (z i • K₁.pos i - z i • K₁.pos u) := by
            rw [← Finset.sum_sub_distrib]
        _ = ∑ i : Fin K₁.n, z i • (K₁.pos i - K₁.pos u) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [smul_sub]
    have hBaryGeomDiff : ∀ (s : Finset (Fin K₁.n)), s.Nonempty →
        K₁.geomMap (simpBarycenter K₁.n s) - K₁.pos u =
          ∑ i ∈ s, (1 / (s.card : ℝ)) • (K₁.pos i - K₁.pos u) := by
      intro s hs
      rw [hGeomDiff _ (hBarySum s hs)]
      unfold simpBarycenter
      have hite : (fun i : Fin K₁.n =>
          (if i ∈ s then (1 : ℝ) / (s.card : ℝ) else 0) • (K₁.pos i - K₁.pos u)) =
          (fun i : Fin K₁.n =>
            if i ∈ s then ((1 : ℝ) / (s.card : ℝ)) • (K₁.pos i - K₁.pos u) else 0) := by
        funext i
        split_ifs <;> simp
      rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
    have hMemConv3 : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (a b_v c : E) (α β γ : ℝ),
        0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
        α • a + β • b_v + γ • c ∈ convexHull ℝ ({a, b_v, c} : Set E) := by
      intro E _ _ a b_v c α β γ hα hβ hγ hsum
      have h1 : a ∈ convexHull ℝ ({a, b_v, c} : Set E) := subset_convexHull ℝ _ (by simp)
      have h2 : b_v ∈ convexHull ℝ ({a, b_v, c} : Set E) := subset_convexHull ℝ _ (by simp)
      have h3 : c ∈ convexHull ℝ ({a, b_v, c} : Set E) := subset_convexHull ℝ _ (by simp)
      have hCH := convex_convexHull ℝ ({a, b_v, c} : Set E)
      rcases eq_or_lt_of_le (add_nonneg hβ hγ) with hbc0 | hbc_pos
      · have hb0 : β = 0 := by linarith
        have hc0 : γ = 0 := by linarith
        have ha1 : α = 1 := by linarith
        rw [ha1, hb0, hc0]
        simpa using h1
      · have hbc_ne : β + γ ≠ 0 := ne_of_gt hbc_pos
        let q : E := (β / (β + γ)) • b_v + (γ / (β + γ)) • c
        have hq : q ∈ convexHull ℝ ({a, b_v, c} : Set E) :=
          hCH h2 h3 (div_nonneg hβ (le_of_lt hbc_pos)) (div_nonneg hγ (le_of_lt hbc_pos))
            (by rw [← add_div, div_self hbc_ne])
        have hcomb : α • a + (β + γ) • q ∈ convexHull ℝ ({a, b_v, c} : Set E) :=
          hCH h1 hq hα (le_of_lt hbc_pos) (by linarith)
        have hEq : α • a + β • b_v + γ • c = α • a + (β + γ) • q := by
          dsimp only [q]
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hbc_ne,
              mul_div_cancel₀ _ hbc_ne, ← add_assoc]
        rwa [hEq]

    let lkB := K₁.tets.filter (fun t => decide (u ∈ tetFinset t) && (sideOfTet t == b))
    let q_c := (puncData u b).1
    let i₀ := (puncData u b).2.1
    let σ₀ := (puncData u b).2.2.1
    let ρ := (puncData u b).2.2.2.1
    let η := (puncData u b).2.2.2.2
    let S_dom := plCubeBdry ρ \ cubeFacePatchOpen ρ i₀ σ₀ q_c η
    let items := rcfb_buildResFlags K₁ DVerts sideOfTet u b
    let R_car : Set (Fin K₁.n → ℝ) := ⋃ r ∈ items, flagTriHull r.2.2.2

    have hItemsEq : items = lkB.flatMap (fun t₁ =>
        ((List.finRange K₁.n).filter (fun w =>
          decide (w ∈ tetFinset t₁ ∧ w ≠ u ∧ w ∉ DVerts))).flatMap (fun w =>
          ((List.finRange K₁.n).filter (fun x =>
            decide (x ∈ tetFinset t₁ ∧ x ≠ u ∧ x ≠ w))).map (fun x =>
            let s₂ : Finset (Fin K₁.n) := {u, w, x}
            let b₁ := simpBarycenter K₁.n {u, w}
            let b₂ := simpBarycenter K₁.n s₂
            let b₃ := simpBarycenter K₁.n (tetFinset t₁)
            (w, s₂, t₁, rcfb_orientFlagTri K₁ u b₁ b₂ b₃)))) := by
      dsimp only [items, rcfb_buildResFlags, lkB]
      rw [if_pos hu]

    have hMemItems : ∀ r : ResFlagItem K₁, r ∈ items ↔
        ∃ t₁ ∈ lkB, ∃ w ∈ tetFinset t₁, w ≠ u ∧ w ∉ DVerts ∧
          ∃ x ∈ tetFinset t₁, x ≠ u ∧ x ≠ w ∧
            r = (w, {u, w, x}, t₁,
              rcfb_orientFlagTri K₁ u
                (simpBarycenter K₁.n {u, w})
                (simpBarycenter K₁.n {u, w, x})
                (simpBarycenter K₁.n (tetFinset t₁))) := by
      intro r
      rw [hItemsEq]
      simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq, List.mem_map]
      constructor
      · rintro ⟨t₁, ht₁, w, ⟨hw_t, hwu, hwD⟩, x, ⟨hx_t, hxu, hxw⟩, rfl⟩
        exact ⟨t₁, ht₁, w, hw_t, hwu, hwD, x, hx_t, hxu, hxw, rfl⟩
      · rintro ⟨t₁, ht₁, w, hw_t, hwu, hwD, x, hx_t, hxu, hxw, rfl⟩
        exact ⟨t₁, ht₁, w, ⟨hw_t, hwu, hwD⟩, x, ⟨hx_t, hxu, hxw⟩, rfl⟩

    have hItemsNodup : items.Nodup := by
      rw [hItemsEq, List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro t₁ _
        rw [List.nodup_flatMap]
        refine ⟨?_, ?_⟩
        · intro w _
          have hFiltNodup : ((List.finRange K₁.n).filter (fun x =>
              decide (x ∈ tetFinset t₁ ∧ x ≠ u ∧ x ≠ w))).Nodup :=
            (List.nodup_finRange K₁.n).filter _
          rw [List.nodup_map_iff_inj_on hFiltNodup]
          intro x₁ hx₁ x₂ hx₂ hEq
          simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx₁ hx₂
          have hsEq : ({u, w, x₁} : Finset (Fin K₁.n)) = {u, w, x₂} :=
            congrArg (fun p : ResFlagItem K₁ => p.2.1) hEq
          have hx₁_mem : x₁ ∈ ({u, w, x₂} : Finset (Fin K₁.n)) := by rw [← hsEq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁_mem
          rcases hx₁_mem with rfl | rfl | rfl
          · exact absurd rfl hx₁.2.1
          · exact absurd rfl hx₁.2.2
          · rfl
        · refine ((List.nodup_finRange K₁.n).filter _).pairwise_of_forall_ne ?_
          intro w₁ _ w₂ _ hw_ne r hr₁ hr₂
          simp only [List.mem_map] at hr₁ hr₂
          rcases hr₁ with ⟨_, _, hr₁_eq⟩
          rcases hr₂ with ⟨_, _, hr₂_eq⟩
          have : w₁ = w₂ :=
            (congrArg Prod.fst hr₁_eq).trans (congrArg Prod.fst hr₂_eq).symm
          exact hw_ne this
      · refine (hTetsNodup.filter _).pairwise_of_forall_ne ?_
        intro t₁ _ t₂ _ ht_ne r hr₁ hr₂
        simp only [List.mem_flatMap, List.mem_map] at hr₁ hr₂
        rcases hr₁ with ⟨_, _, _, _, hr₁_eq⟩
        rcases hr₂ with ⟨_, _, _, _, hr₂_eq⟩
        have : t₁ = t₂ :=
          (congrArg (fun p : ResFlagItem K₁ => p.2.2.1) hr₁_eq).trans
            (congrArg (fun p : ResFlagItem K₁ => p.2.2.1) hr₂_eq).symm
        exact ht_ne this
    clear hItemsEq

    have hItemsNeNil : items ≠ [] := by
      obtain ⟨t₁, ht₁_lkB⟩ := List.exists_mem_of_ne_nil lkB hlkB_ne
      have ht₁_mem : t₁ ∈ K₁.tets := (List.mem_filter.mp ht₁_lkB).1
      have hu_t₁ : u ∈ tetFinset t₁ := by
        have hb_and := (List.mem_filter.mp ht₁_lkB).2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb_and
        exact hb_and.1
      obtain ⟨w, hw_t₁, hw_notD⟩ := Finset.not_subset.mp (hNotSubD t₁ ht₁_mem)
      have hwu : w ≠ u := fun h => hw_notD (h ▸ hu)
      have hsub_uw : ({u, w} : Finset (Fin K₁.n)) ⊆ tetFinset t₁ := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hcard_uw : ({u, w} : Finset (Fin K₁.n)).card = 2 := Finset.card_pair hwu.symm
      have hcard_diff : (tetFinset t₁ \ {u, w}).card = 2 := by
        rw [Finset.card_sdiff_of_subset hsub_uw, hTetCard4 t₁ ht₁_mem, hcard_uw]
      obtain ⟨x, hx_diff⟩ := Finset.card_pos.mp (by omega : 0 < (tetFinset t₁ \ {u, w}).card)
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx_diff
      intro hNil
      have hmem : (w, {u, w, x}, t₁,
          rcfb_orientFlagTri K₁ u
            (simpBarycenter K₁.n {u, w})
            (simpBarycenter K₁.n {u, w, x})
            (simpBarycenter K₁.n (tetFinset t₁))) ∈ items :=
        (hMemItems _).mpr ⟨t₁, ht₁_lkB, w, hw_t₁, hwu, hw_notD, x, hx_diff.1,
          hx_diff.2.1, hx_diff.2.2, rfl⟩
      rw [hNil] at hmem
      exact List.not_mem_nil hmem

    have hCubeScale : ∀ (a : ℝ) (x : R3), 0 < a →
        cubeNorm3 (a • x) = a * cubeNorm3 x := by
      intro a x ha
      unfold cubeNorm3
      simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ha]
      rw [← mul_max_of_nonneg _ _ (le_of_lt ha), ← mul_max_of_nonneg _ _ (le_of_lt ha)]

    have hSphereScale : ∀ (a : ℝ) (x : R3), 0 < a → 0 < cubeNorm3 x →
        cubeSphereProj ρ (a • x) = cubeSphereProj ρ x := by
      intro a x ha hnx
      unfold cubeSphereProj
      rw [hCubeScale a x ha, smul_smul]
      congr 1
      have ha_ne : a ≠ 0 := ne_of_gt ha
      have hnx_ne : cubeNorm3 x ≠ 0 := ne_of_gt hnx
      field_simp [ha_ne, hnx_ne]

    have hSphereInBdry : ∀ (x : R3), 0 < cubeNorm3 x → cubeSphereProj ρ x ∈ plCubeBdry ρ := by
      intro x hnx
      have hnx_ne : cubeNorm3 x ≠ 0 := ne_of_gt hnx
      have hρ_div_pos : 0 < ρ / cubeNorm3 x := div_pos hρ_pos hnx
      refine ⟨?_, ?_⟩
      · intro j
        simp only [cubeSphereProj, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hρ_div_pos]
        have hxj : |x j| ≤ cubeNorm3 x := by
          fin_cases j
          · exact le_trans (le_max_left _ _) (le_max_left _ _)
          · exact le_trans (le_max_right _ _) (le_max_left _ _)
          · exact le_max_right _ _
        calc (ρ / cubeNorm3 x) * |x j|
            ≤ (ρ / cubeNorm3 x) * cubeNorm3 x :=
              mul_le_mul_of_nonneg_left hxj (le_of_lt hρ_div_pos)
          _ = ρ := div_mul_cancel₀ ρ hnx_ne
      · intro hOpen
        have hMaxIdx : ∃ j₀ : Fin 3, |x j₀| = cubeNorm3 x := by
          unfold cubeNorm3
          rcases max_choice (max (|x 0|) (|x 1|)) (|x 2|) with h01 | h2
          · rw [h01]
            rcases max_choice (|x 0|) (|x 1|) with h0 | h1
            · exact ⟨0, h0.symm⟩
            · exact ⟨1, h1.symm⟩
          · exact ⟨2, h2.symm⟩
        obtain ⟨j₀, hj₀⟩ := hMaxIdx
        have hlt := hOpen j₀
        simp only [cubeSphereProj, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hρ_div_pos,
          hj₀, div_mul_cancel₀ ρ hnx_ne] at hlt
        exact lt_irrefl ρ hlt

    have hItemData : ∀ r ∈ items,
        let w := r.1; let s₂ := r.2.1; let t₁ := r.2.2.1; let fTri := r.2.2.2
        (∃ x y : Fin K₁.n,
          x ≠ u ∧ x ≠ w ∧ y ≠ u ∧ y ≠ w ∧ y ≠ x ∧
          s₂ = {u, w, x} ∧ tetFinset t₁ = {u, w, x, y}) ∧
        w ∉ DVerts ∧ w ≠ u ∧ t₁ ∈ lkB ∧ t₁ ∈ K₁.tets ∧ sideOfTet t₁ = b ∧
        ({u, w} : Finset (Fin K₁.n)) ⊂ s₂ ∧ s₂ ⊂ tetFinset t₁ ∧
        flagTriVerts fTri =
          ({simpBarycenter K₁.n {u, w}, simpBarycenter K₁.n s₂,
            simpBarycenter K₁.n (tetFinset t₁)} : Set (Fin K₁.n → ℝ)) ∧
        0 < det3Vec (K₁.geomMap fTri.1 - K₁.pos u)
                    (K₁.geomMap fTri.2.1 - K₁.pos u)
                    (K₁.geomMap fTri.2.2 - K₁.pos u) ∧
        (∀ z ∈ flagTriHull fTri,
          z u = z w ∧
          1 / 4 ≤ z u ∧ z u ≤ 1 / 2 ∧
          (∀ i : Fin K₁.n, 0 ≤ z i ∧ z i ≤ z u) ∧
          (∑ i : Fin K₁.n, z i = 1) ∧
          (∀ i : Fin K₁.n, i ∉ tetFinset t₁ → z i = 0) ∧
          let z0 : Fin K₁.n → ℝ := fun i => if i = u then 0 else z i / (1 - z u)
          z0 ∈ simplexCarrier K₁.n (tetFinset t₁ \ {u}) ∧
          K₁.geomMap z - K₁.pos u = (1 - z u) • (K₁.geomMap z0 - K₁.pos u) ∧
          0 < cubeNorm3 (K₁.geomMap z - K₁.pos u) ∧
          cubeSphereProj ρ (K₁.geomMap z - K₁.pos u) ∈ S_dom) := by
      intro r hr
      obtain ⟨t₁, ht₁_lkB, w, hw_t₁, hwu, hw_notD, x, hx_t₁, hxu, hxw, rfl⟩ :=
        (hMemItems r).mp hr
      have ht₁_mem : t₁ ∈ K₁.tets := (List.mem_filter.mp ht₁_lkB).1
      have hb_and := (List.mem_filter.mp ht₁_lkB).2
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb_and
      obtain ⟨hu_t₁, hside_t₁⟩ := hb_and
      let s₂ : Finset (Fin K₁.n) := {u, w, x}
      have hs₂_sub : s₂ ⊆ tetFinset t₁ := by
        intro i hi; simp only [s₂, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> assumption
      have hs₂_card : s₂.card = 3 := by
        dsimp only [s₂]
        rw [Finset.card_insert_of_notMem (by simp [hwu.symm, hxu.symm]),
            Finset.card_insert_of_notMem (by simp [hxw.symm]),
            Finset.card_singleton]
      have hdiff1 : (tetFinset t₁ \ s₂).card = 1 := by
        rw [Finset.card_sdiff_of_subset hs₂_sub, hTetCard4 t₁ ht₁_mem, hs₂_card]
      obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hdiff1
      have hy_mem_sdiff : y ∈ tetFinset t₁ \ s₂ := by rw [hy_eq]; simp
      rw [Finset.mem_sdiff] at hy_mem_sdiff
      obtain ⟨hy_t₁, hy_not_s₂⟩ := hy_mem_sdiff
      have hyu : y ≠ u := fun h => hy_not_s₂ (by simp [s₂, h])
      have hyw : y ≠ w := fun h => hy_not_s₂ (by simp [s₂, h])
      have hyx : y ≠ x := fun h => hy_not_s₂ (by simp [s₂, h])
      have htet_eq : tetFinset t₁ = {u, w, x, y} := by
        have hunion := Finset.union_sdiff_of_subset hs₂_sub
        rw [hy_eq] at hunion
        rw [← hunion]
        ext i
        simp only [s₂, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ((rfl | rfl | rfl) | rfl) <;> simp
        · rintro (rfl | rfl | rfl | rfl) <;> simp
      have hssub1 : ({u, w} : Finset (Fin K₁.n)) ⊂ s₂ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨by intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi;
                   rcases hi with rfl | rfl <;> simp [s₂], ?_⟩
        intro hEq
        have : x ∈ ({u, w} : Finset (Fin K₁.n)) := by rw [hEq]; simp [s₂]
        simp [hxu, hxw] at this
      have hssub2 : s₂ ⊂ tetFinset t₁ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hs₂_sub, ?_⟩
        intro hEq
        exact hy_not_s₂ (hEq ▸ hy_t₁)
      let b₁ := simpBarycenter K₁.n {u, w}
      let b₂ := simpBarycenter K₁.n s₂
      let b₃ := simpBarycenter K₁.n (tetFinset t₁)
      let fTri := rcfb_orientFlagTri K₁ u b₁ b₂ b₃
      have hfTri_verts : flagTriVerts fTri = ({b₁, b₂, b₃} : Set (Fin K₁.n → ℝ)) := by
        dsimp only [fTri, rcfb_orientFlagTri]
        by_cases hp : 0 < det3Vec (K₁.geomMap b₁ - K₁.pos u)
            (K₁.geomMap b₂ - K₁.pos u) (K₁.geomMap b₃ - K₁.pos u)
        · rw [if_pos hp]; rfl
        · rw [if_neg hp]
          ext q
          simp only [flagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro (rfl | rfl | rfl) <;> simp
          · rintro (rfl | rfl | rfl) <;> simp
      let dv : Fin K₁.n → R3 := fun v => K₁.pos v - K₁.pos u
      have hdu : dv u = 0 := sub_self _
      have hcard_uw : ({u, w} : Finset (Fin K₁.n)).card = 2 := Finset.card_pair hwu.symm
      have hv₁_eq : K₁.geomMap b₁ - K₁.pos u =
          (1 / 2 : ℝ) • dv w + (0 : ℝ) • dv x + (0 : ℝ) • dv y := by
        rw [hBaryGeomDiff {u, w} ⟨u, by simp⟩, hcard_uw,
            Finset.sum_insert (by simp [hwu.symm]), Finset.sum_singleton]
        change ((1 : ℝ) / ((2 : ℕ) : ℝ)) • dv u + ((1 : ℝ) / ((2 : ℕ) : ℝ)) • dv w = _
        rw [hdu]
        module
      have hv₂_eq : K₁.geomMap b₂ - K₁.pos u =
          (1 / 3 : ℝ) • dv w + (1 / 3 : ℝ) • dv x + (0 : ℝ) • dv y := by
        rw [hBaryGeomDiff s₂ ⟨u, by simp [s₂]⟩, hs₂_card]
        dsimp only [s₂]
        rw [Finset.sum_insert (by simp [hwu.symm, hxu.symm]),
            Finset.sum_insert (by simp [hxw.symm]), Finset.sum_singleton]
        change ((1 : ℝ) / ((3 : ℕ) : ℝ)) • dv u +
          (((1 : ℝ) / ((3 : ℕ) : ℝ)) • dv w + ((1 : ℝ) / ((3 : ℕ) : ℝ)) • dv x) = _
        rw [hdu]
        module
      have hv₃_eq : K₁.geomMap b₃ - K₁.pos u =
          (1 / 4 : ℝ) • dv w + (1 / 4 : ℝ) • dv x + (1 / 4 : ℝ) • dv y := by
        rw [hBaryGeomDiff (tetFinset t₁) ⟨u, hu_t₁⟩, hTetCard4 t₁ ht₁_mem, htet_eq]
        rw [Finset.sum_insert (by simp [hwu.symm, hxu.symm, hyu.symm]),
            Finset.sum_insert (by simp [hxw.symm, hyw.symm]),
            Finset.sum_insert (by simp [hyx.symm]), Finset.sum_singleton]
        change ((1 : ℝ) / ((4 : ℕ) : ℝ)) • dv u + (((1 : ℝ) / ((4 : ℕ) : ℝ)) • dv w +
          (((1 : ℝ) / ((4 : ℕ) : ℝ)) • dv x + ((1 : ℝ) / ((4 : ℕ) : ℝ)) • dv y)) = _
        rw [hdu]
        module
      have hdv_decomp : ∀ v ∈ tetFinset t₁, ∃ α β γ : ℝ,
          dv v = α • dv w + β • dv x + γ • dv y := by
        intro v hv
        rw [htet_eq] at hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨0, 0, 0, by rw [hdu]; simp⟩
        · exact ⟨1, 0, 0, by simp⟩
        · exact ⟨0, 1, 0, by simp⟩
        · exact ⟨0, 0, 1, by simp⟩
      obtain ⟨α₀, β₀, γ₀, hd0⟩ := hdv_decomp t₁.1 (by simp [tetFinset])
      obtain ⟨α₁, β₁, γ₁, hd1⟩ := hdv_decomp t₁.2.1 (by simp [tetFinset])
      obtain ⟨α₂, β₂, γ₂, hd2⟩ := hdv_decomp t₁.2.2.1 (by simp [tetFinset])
      obtain ⟨α₃, β₃, γ₃, hd3⟩ := hdv_decomp t₁.2.2.2 (by simp [tetFinset])
      have hBaseDetNe : det3Vec (dv w) (dv x) (dv y) ≠ 0 := by
        intro hzero
        have hdet_t := hTetDet t₁ ht₁_mem
        have he1 : K₁.pos t₁.2.1 - K₁.pos t₁.1 =
            (α₁ - α₀) • dv w + (β₁ - β₀) • dv x + (γ₁ - γ₀) • dv y := by
          calc K₁.pos t₁.2.1 - K₁.pos t₁.1 = dv t₁.2.1 - dv t₁.1 := by dsimp [dv]; abel
            _ = _ := by rw [hd1, hd0]; module
        have he2 : K₁.pos t₁.2.2.1 - K₁.pos t₁.1 =
            (α₂ - α₀) • dv w + (β₂ - β₀) • dv x + (γ₂ - γ₀) • dv y := by
          calc K₁.pos t₁.2.2.1 - K₁.pos t₁.1 = dv t₁.2.2.1 - dv t₁.1 := by dsimp [dv]; abel
            _ = _ := by rw [hd2, hd0]; module
        have he3 : K₁.pos t₁.2.2.2 - K₁.pos t₁.1 =
            (α₃ - α₀) • dv w + (β₃ - β₀) • dv x + (γ₃ - γ₀) • dv y := by
          calc K₁.pos t₁.2.2.2 - K₁.pos t₁.1 = dv t₁.2.2.2 - dv t₁.1 := by dsimp [dv]; abel
            _ = _ := by rw [hd3, hd0]; module
        rw [he1, he2, he3, hDetLinComb, hzero, mul_zero] at hdet_t
        exact lt_irrefl 0 hdet_t
      have hFlagDet123 : det3Vec (K₁.geomMap b₁ - K₁.pos u)
          (K₁.geomMap b₂ - K₁.pos u) (K₁.geomMap b₃ - K₁.pos u) ≠ 0 := by
        rw [hv₁_eq, hv₂_eq, hv₃_eq, hDetLinComb]
        intro hmul
        rcases mul_eq_zero.mp hmul with hnum | hbase
        · norm_num at hnum
        · exact hBaseDetNe hbase
      have hDetPos : 0 < det3Vec (K₁.geomMap fTri.1 - K₁.pos u)
          (K₁.geomMap fTri.2.1 - K₁.pos u) (K₁.geomMap fTri.2.2 - K₁.pos u) := by
        dsimp only [fTri, rcfb_orientFlagTri]
        by_cases hp : 0 < det3Vec (K₁.geomMap b₁ - K₁.pos u)
            (K₁.geomMap b₂ - K₁.pos u) (K₁.geomMap b₃ - K₁.pos u)
        · rw [if_pos hp]; exact hp
        · rw [if_neg hp]
          have hlt : det3Vec (K₁.geomMap b₁ - K₁.pos u)
              (K₁.geomMap b₂ - K₁.pos u) (K₁.geomMap b₃ - K₁.pos u) < 0 :=
            lt_of_le_of_ne (not_lt.mp hp) hFlagDet123
          have hswap : det3Vec (K₁.geomMap b₁ - K₁.pos u)
              (K₁.geomMap b₃ - K₁.pos u) (K₁.geomMap b₂ - K₁.pos u) =
              - det3Vec (K₁.geomMap b₁ - K₁.pos u)
                  (K₁.geomMap b₂ - K₁.pos u) (K₁.geomMap b₃ - K₁.pos u) := by
            unfold det3Vec; ring
          linarith
      refine ⟨⟨x, y, hxu, hxw, hyu, hyw, hyx, rfl, htet_eq⟩,
        hw_notD, hwu, ht₁_lkB, ht₁_mem, hside_t₁, hssub1, hssub2, hfTri_verts, hDetPos, ?_⟩
      intro z hz
      unfold flagTriHull at hz
      rw [hfTri_verts] at hz
      obtain ⟨lam₁, lam₂, lam₃, hlam₁, hlam₂, hlam₃, hlam_sum, hz_eq⟩ :=
        hConv3 b₁ b₂ b₃ z hz
      have hzu_val : z u = lam₁ * (1 / 2) + lam₂ * (1 / 3) + lam₃ * (1 / 4) := by
        rw [hz_eq]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, b₁, b₂, b₃, simpBarycenter,
          s₂, Finset.mem_insert, Finset.mem_singleton, true_or, ↓reduceIte, hu_t₁,
          hcard_uw, hs₂_card, hTetCard4 t₁ ht₁_mem]
        norm_num
      have hzw_val : z w = lam₁ * (1 / 2) + lam₂ * (1 / 3) + lam₃ * (1 / 4) := by
        rw [hz_eq]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, b₁, b₂, b₃, simpBarycenter,
          s₂, Finset.mem_insert, Finset.mem_singleton, or_true, true_or, ↓reduceIte, hw_t₁,
          hcard_uw, hs₂_card, hTetCard4 t₁ ht₁_mem]
        norm_num
      have hzu_eq_zw : z u = z w := hzu_val.trans hzw_val.symm
      have hzu_lo : 1 / 4 ≤ z u := by linarith
      have hzu_hi : z u ≤ 1 / 2 := by linarith
      have hc_pos : 0 < 1 - z u := by linarith
      have hc_ne : 1 - z u ≠ 0 := ne_of_gt hc_pos
      have hz_bounds : ∀ i : Fin K₁.n, 0 ≤ z i ∧ z i ≤ z u := by
        intro i
        have hb1_le : b₁ i ≤ 1 / 2 := by
          dsimp only [b₁, simpBarycenter]; rw [hcard_uw]; split_ifs <;> norm_num
        have hb2_le : b₂ i ≤ 1 / 3 := by
          dsimp only [b₂, simpBarycenter]; rw [hs₂_card]; split_ifs <;> norm_num
        have hb3_le : b₃ i ≤ 1 / 4 := by
          dsimp only [b₃, simpBarycenter]; rw [hTetCard4 t₁ ht₁_mem]; split_ifs <;> norm_num
        have hb1_nn := hBaryNonneg {u, w} i
        have hb2_nn := hBaryNonneg s₂ i
        have hb3_nn := hBaryNonneg (tetFinset t₁) i
        have hzi_eq : z i = lam₁ * b₁ i + lam₂ * b₂ i + lam₃ * b₃ i := by
          rw [hz_eq]; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hzi_eq, hzu_val]
        exact ⟨by positivity, by nlinarith⟩
      have hz_sum : ∑ i : Fin K₁.n, z i = 1 := by
        rw [hz_eq]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, b₁, b₂, b₃, hBarySum {u, w} ⟨u, by simp⟩,
          hBarySum s₂ ⟨u, by simp [s₂]⟩, hBarySum (tetFinset t₁) ⟨u, hu_t₁⟩]
        linarith
      have hz_out : ∀ i : Fin K₁.n, i ∉ tetFinset t₁ → z i = 0 := by
        intro i hi_not
        have hi1 : i ∉ ({u, w} : Finset (Fin K₁.n)) :=
          fun h => hi_not (hs₂_sub (hssub1.1 h))
        have hi2 : i ∉ s₂ := fun h => hi_not (hs₂_sub h)
        rw [hz_eq]
        simp [b₁, b₂, b₃, simpBarycenter, hi1, hi2, hi_not]
      let z0 : Fin K₁.n → ℝ := fun i => if i = u then 0 else z i / (1 - z u)
      have hz0_mul : ∀ i : Fin K₁.n, (1 - z u) * z0 i = if i = u then 0 else z i := by
        intro i
        dsimp only [z0]
        split_ifs with hiu
        · ring
        · exact mul_div_cancel₀ (z i) hc_ne
      have hz0_sum : ∑ i : Fin K₁.n, z0 i = 1 := by
        have hmul_sum : (1 - z u) * (∑ i : Fin K₁.n, z0 i) = 1 - z u := by
          rw [Finset.mul_sum]
          calc ∑ i : Fin K₁.n, (1 - z u) * z0 i
              = ∑ i : Fin K₁.n, (if i = u then 0 else z i) :=
                Finset.sum_congr rfl fun i _ => hz0_mul i
            _ = ∑ i ∈ Finset.univ.erase u, z i := by
                rw [← Finset.add_sum_erase Finset.univ
                  (fun i => if i = u then (0 : ℝ) else z i) (Finset.mem_univ u)]
                simp only [↓reduceIte, zero_add]
                refine Finset.sum_congr rfl fun i hi => ?_
                rw [if_neg (Finset.ne_of_mem_erase hi)]
            _ = (∑ i : Fin K₁.n, z i) - z u := by
                have hadd := Finset.add_sum_erase Finset.univ z (Finset.mem_univ u)
                linarith
            _ = 1 - z u := by rw [hz_sum]
        exact mul_left_cancel₀ hc_ne (hmul_sum.trans (mul_one (1 - z u)).symm)
      have hz0_car : z0 ∈ simplexCarrier K₁.n (tetFinset t₁ \ {u}) := by
        refine ⟨?_, hz0_sum, ?_⟩
        · intro i
          dsimp only [z0]
          split_ifs
          · exact le_rfl
          · exact div_nonneg (hz_bounds i).1 (le_of_lt hc_pos)
        · intro i hi_not
          dsimp only [z0]
          by_cases hiu : i = u
          · simp [hiu]
          · rw [if_neg hiu]
            have hi_not_t : i ∉ tetFinset t₁ := fun ht =>
              hi_not (Finset.mem_sdiff.mpr ⟨ht, Finset.notMem_singleton.mpr hiu⟩)
            rw [hz_out i hi_not_t, zero_div]
      have hv_scale : K₁.geomMap z - K₁.pos u = (1 - z u) • (K₁.geomMap z0 - K₁.pos u) := by
        rw [hGeomDiff z hz_sum, hGeomDiff z0 hz0_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, hz0_mul i]
        by_cases hiu : i = u
        · subst hiu; simp
        · rw [if_neg hiu]
      obtain ⟨hn_z0, hnot_patch_z0⟩ := hLinkProj t₁ ht₁_lkB z0 hz0_car
      have hn_z : 0 < cubeNorm3 (K₁.geomMap z - K₁.pos u) := by
        rw [hv_scale, hCubeScale (1 - z u) _ hc_pos]
        exact mul_pos hc_pos hn_z0
      have hproj_eq : cubeSphereProj ρ (K₁.geomMap z - K₁.pos u) =
          cubeSphereProj ρ (K₁.geomMap z0 - K₁.pos u) := by
        rw [hv_scale]
        exact hSphereScale (1 - z u) _ hc_pos hn_z0
      have hproj_dom : cubeSphereProj ρ (K₁.geomMap z - K₁.pos u) ∈ S_dom := by
        rw [hproj_eq]
        exact ⟨hSphereInBdry _ hn_z0, hnot_patch_z0⟩
      exact ⟨hzu_eq_zw, hzu_lo, hzu_hi, hz_bounds, hz_sum, hz_out,
        hz0_car, hv_scale, hn_z, hproj_dom⟩

    refine ⟨hItemsNodup,
      hρ_pos, hσ₀_or, hqc_bdry, hqc_i0, hη_pos, hqc_clear, hItemsNeNil, ?_, ?_, ?_⟩
    · intro r hr
      obtain ⟨_, hw_notD, hwu, _, ht₁_mem, hside_t₁, hssub1, hssub2, hfTri_verts, hDetPos, hPts⟩ :=
        hItemData r hr
      refine ⟨hw_notD, hwu, ht₁_mem, hside_t₁, hssub1, hssub2, hfTri_verts, hDetPos, ?_⟩
      intro z hz
      obtain ⟨hzu_zw, _, _, _, _, _, _, _, hn_z, hdom⟩ := hPts z hz
      exact ⟨hzu_zw, hn_z, hdom⟩
    · intro z₁ hz₁ z₂ hz₂ hProjEq
      obtain ⟨r₁, hr₁, hz₁_hull⟩ := Set.mem_iUnion₂.mp hz₁
      obtain ⟨r₂, hr₂, hz₂_hull⟩ := Set.mem_iUnion₂.mp hz₂
      obtain ⟨_, _, hw₁u, ht₁_lkB, ht₁_mem, _, _, _, _, _, hPts₁⟩ := hItemData r₁ hr₁
      obtain ⟨_, _, hw₂u, ht₂_lkB, ht₂_mem, _, _, _, _, _, hPts₂⟩ := hItemData r₂ hr₂
      obtain ⟨hz₁_uw, _, hz₁_hi, hz₁_bds, _, _, hz₁0_car, hv₁_sc, _, _⟩ := hPts₁ z₁ hz₁_hull
      obtain ⟨hz₂_uw, _, hz₂_hi, hz₂_bds, _, _, hz₂0_car, hv₂_sc, _, _⟩ := hPts₂ z₂ hz₂_hull
      have hu_t₁ : u ∈ tetFinset r₁.2.2.1 := by
        have hb_and := (List.mem_filter.mp ht₁_lkB).2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb_and
        exact hb_and.1
      have hu_t₂ : u ∈ tetFinset r₂.2.2.1 := by
        have hb_and := (List.mem_filter.mp ht₂_lkB).2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb_and
        exact hb_and.1
      let z₁0 : Fin K₁.n → ℝ := fun i => if i = u then 0 else z₁ i / (1 - z₁ u)
      let z₂0 : Fin K₁.n → ℝ := fun i => if i = u then 0 else z₂ i / (1 - z₂ u)
      let v₁0 : R3 := K₁.geomMap z₁0 - K₁.pos u
      let v₂0 : R3 := K₁.geomMap z₂0 - K₁.pos u
      have hc₁_pos : 0 < 1 - z₁ u := by linarith
      have hc₂_pos : 0 < 1 - z₂ u := by linarith
      have hn₁0 : 0 < cubeNorm3 v₁0 := (hLinkProj r₁.2.2.1 ht₁_lkB z₁0 hz₁0_car).1
      have hn₂0 : 0 < cubeNorm3 v₂0 := (hLinkProj r₂.2.2.1 ht₂_lkB z₂0 hz₂0_car).1
      have hProj0 : cubeSphereProj ρ v₁0 = cubeSphereProj ρ v₂0 := by
        have hp1 : cubeSphereProj ρ (K₁.geomMap z₁ - K₁.pos u) = cubeSphereProj ρ v₁0 := by
          rw [hv₁_sc]; exact hSphereScale (1 - z₁ u) v₁0 hc₁_pos hn₁0
        have hp2 : cubeSphereProj ρ (K₁.geomMap z₂ - K₁.pos u) = cubeSphereProj ρ v₂0 := by
          rw [hv₂_sc]; exact hSphereScale (1 - z₂ u) v₂0 hc₂_pos hn₂0
        exact hp1.symm.trans (hProjEq.trans hp2)
      let m : ℝ := min (cubeNorm3 v₁0) (cubeNorm3 v₂0) / 2
      have hm_pos : 0 < m := div_pos (lt_min hn₁0 hn₂0) two_pos
      let α₁ : ℝ := m / cubeNorm3 v₁0
      let α₂ : ℝ := m / cubeNorm3 v₂0
      have hα₁_pos : 0 < α₁ := div_pos hm_pos hn₁0
      have hα₂_pos : 0 < α₂ := div_pos hm_pos hn₂0
      have hα₁_le : α₁ ≤ 1 / 2 := by
        dsimp only [α₁, m]
        rw [div_div, div_le_iff₀ (mul_pos two_pos hn₁0)]
        have hmin : min (cubeNorm3 v₁0) (cubeNorm3 v₂0) ≤ cubeNorm3 v₁0 := min_le_left _ _
        linarith
      have hα₂_le : α₂ ≤ 1 / 2 := by
        dsimp only [α₂, m]
        rw [div_div, div_le_iff₀ (mul_pos two_pos hn₂0)]
        have hmin : min (cubeNorm3 v₁0) (cubeNorm3 v₂0) ≤ cubeNorm3 v₂0 := min_le_right _ _
        linarith
      have hRayEq : α₁ • v₁0 = α₂ • v₂0 := by
        have hρ_ne : ρ ≠ 0 := ne_of_gt hρ_pos
        have hn₁_ne : cubeNorm3 v₁0 ≠ 0 := ne_of_gt hn₁0
        have hn₂_ne : cubeNorm3 v₂0 ≠ 0 := ne_of_gt hn₂0
        calc α₁ • v₁0
            = (m / ρ) • ((ρ / cubeNorm3 v₁0) • v₁0) := by
              rw [smul_smul]; congr 1; dsimp only [α₁]; field_simp [hρ_ne, hn₁_ne]
          _ = (m / ρ) • cubeSphereProj ρ v₁0 := rfl
          _ = (m / ρ) • cubeSphereProj ρ v₂0 := by rw [hProj0]
          _ = (m / ρ) • ((ρ / cubeNorm3 v₂0) • v₂0) := rfl
          _ = α₂ • v₂0 := by
              rw [smul_smul]; congr 1; dsimp only [α₂]; field_simp [hρ_ne, hn₂_ne]
      let w_tilde1 : Fin K₁.n → ℝ := (1 - α₁) • simpBarycenter K₁.n {u} + α₁ • z₁0
      let w_tilde2 : Fin K₁.n → ℝ := (1 - α₂) • simpBarycenter K₁.n {u} + α₂ • z₂0
      have hGeomSingleU : K₁.geomMap (simpBarycenter K₁.n {u}) = K₁.pos u := by
        unfold CombMan3.geomMap simpBarycenter
        simp only [Finset.mem_singleton, Finset.card_singleton, Nat.cast_one, div_one,
          ite_smul, one_smul, zero_smul, Fintype.sum_ite_eq']
      have hGeomLinear : ∀ (a b_s : ℝ) (p q : Fin K₁.n → ℝ),
          K₁.geomMap (a • p + b_s • q) = a • K₁.geomMap p + b_s • K₁.geomMap q := by
        intro a b_s p q
        unfold CombMan3.geomMap
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
          Finset.sum_add_distrib, ← Finset.smul_sum]
      have hw1_star : w_tilde1 ∈ K₁.closedStar u := by
        refine ⟨r₁.2.2.1, ht₁_mem, hu_t₁, ?_, ?_, ?_⟩
        · intro i
          dsimp only [w_tilde1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          exact add_nonneg (mul_nonneg (by linarith) (hBaryNonneg {u} i))
            (mul_nonneg (le_of_lt hα₁_pos) (hz₁0_car.1 i))
        · dsimp only [w_tilde1]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hBarySum {u} ⟨u, by simp⟩]
          have hz1_sum : ∑ i : Fin K₁.n, z₁0 i = 1 := hz₁0_car.2.1
          rw [hz1_sum]
          ring
        · intro i hi_not
          have hiu : i ≠ u := fun h => hi_not (h ▸ hu_t₁)
          have hi_sdiff : i ∉ tetFinset r₁.2.2.1 \ {u} := fun h => hi_not (Finset.mem_sdiff.mp h).1
          have hz1_zero : z₁0 i = 0 := hz₁0_car.2.2 i hi_sdiff
          dsimp only [w_tilde1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [hz1_zero]
          simp [simpBarycenter, hiu]
      have hw2_star : w_tilde2 ∈ K₁.closedStar u := by
        refine ⟨r₂.2.2.1, ht₂_mem, hu_t₂, ?_, ?_, ?_⟩
        · intro i
          dsimp only [w_tilde2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          exact add_nonneg (mul_nonneg (by linarith) (hBaryNonneg {u} i))
            (mul_nonneg (le_of_lt hα₂_pos) (hz₂0_car.1 i))
        · dsimp only [w_tilde2]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hBarySum {u} ⟨u, by simp⟩]
          have hz2_sum : ∑ i : Fin K₁.n, z₂0 i = 1 := hz₂0_car.2.1
          rw [hz2_sum]
          ring
        · intro i hi_not
          have hiu : i ≠ u := fun h => hi_not (h ▸ hu_t₂)
          have hi_sdiff : i ∉ tetFinset r₂.2.2.1 \ {u} := fun h => hi_not (Finset.mem_sdiff.mp h).1
          have hz2_zero : z₂0 i = 0 := hz₂0_car.2.2 i hi_sdiff
          dsimp only [w_tilde2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [hz2_zero]
          simp [simpBarycenter, hiu]
      have hGeomEq : K₁.geomMap w_tilde1 = K₁.geomMap w_tilde2 := by
        have hg1 : K₁.geomMap w_tilde1 = K₁.pos u + α₁ • v₁0 := by
          dsimp only [w_tilde1, v₁0]
          rw [hGeomLinear, hGeomSingleU]
          module
        have hg2 : K₁.geomMap w_tilde2 = K₁.pos u + α₂ • v₂0 := by
          dsimp only [w_tilde2, v₂0]
          rw [hGeomLinear, hGeomSingleU]
          module
        rw [hg1, hg2, hRayEq]
      have hw_eq : w_tilde1 = w_tilde2 := hStarInj u hw1_star hw2_star hGeomEq
      have hα_eq : α₁ = α₂ := by
        have hu_eval := congrFun hw_eq u
        dsimp only [w_tilde1, w_tilde2, z₁0, z₂0] at hu_eval
        simp only [simpBarycenter, Finset.mem_singleton, ↓reduceIte, Finset.card_singleton,
          Nat.cast_one, div_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, mul_zero,
          add_zero] at hu_eval
        linarith
      have hz0_eq : z₁0 = z₂0 := by
        funext i
        by_cases hiu : i = u
        · subst hiu; simp [z₁0, z₂0]
        · have hi_eval := congrFun hw_eq i
          dsimp only [w_tilde1, w_tilde2] at hi_eval
          simp only [simpBarycenter, Finset.mem_singleton, hiu, ↓reduceIte, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, mul_zero, zero_add, hα_eq] at hi_eval
          exact mul_left_cancel₀ (ne_of_gt hα₂_pos) hi_eval
      have hRatio12 : z₁ u / (1 - z₁ u) ≤ z₂ u / (1 - z₂ u) := by
        have hw1_eval := congrFun hz0_eq r₁.1
        dsimp only [z₁0, z₂0] at hw1_eval
        rw [if_neg hw₁u, if_neg hw₁u, ← hz₁_uw] at hw1_eval
        rw [hw1_eval]
        exact div_le_div_of_nonneg_right (hz₂_bds r₁.1).2 (le_of_lt hc₂_pos)
      have hRatio21 : z₂ u / (1 - z₂ u) ≤ z₁ u / (1 - z₁ u) := by
        have hw2_eval := congrFun hz0_eq r₂.1
        dsimp only [z₁0, z₂0] at hw2_eval
        rw [if_neg hw₂u, if_neg hw₂u, ← hz₂_uw] at hw2_eval
        rw [← hw2_eval]
        exact div_le_div_of_nonneg_right (hz₁_bds r₂.1).2 (le_of_lt hc₁_pos)
      have hRatioEq : z₁ u / (1 - z₁ u) = z₂ u / (1 - z₂ u) := le_antisymm hRatio12 hRatio21
      have hCross := (div_eq_div_iff (ne_of_gt hc₁_pos) (ne_of_gt hc₂_pos)).mp hRatioEq
      have hzu_eq : z₁ u = z₂ u := by linarith
      funext i
      by_cases hiu : i = u
      · subst hiu; exact hzu_eq
      · have hi_eval := congrFun hz0_eq i
        dsimp only [z₁0, z₂0] at hi_eval
        rw [if_neg hiu, if_neg hiu, ← hzu_eq] at hi_eval
        calc z₁ i = (z₁ i / (1 - z₁ u)) * (1 - z₁ u) := (div_mul_cancel₀ _ (ne_of_gt hc₁_pos)).symm
          _ = (z₂ i / (1 - z₁ u)) * (1 - z₁ u) := by rw [hi_eval]
          _ = z₂ i := div_mul_cancel₀ _ (ne_of_gt hc₁_pos)
    · intro i j
      let r₁ := items[i.val]'i.isLt
      let r₂ := items[j.val]'j.isLt
      let T₁ := r₁.2.2.2
      let T₂ := r₂.2.2.2
      have hr₁_mem : r₁ ∈ items := List.getElem_mem _
      have hr₂_mem : r₂ ∈ items := List.getElem_mem _
      obtain ⟨⟨x₁, y₁, hx₁u, hx₁w, hy₁u, hy₁w, hy₁x, hs₂₁_eq, htet₁_eq⟩,
        _, hw₁u, _, ht₁_mem, _, _, _, hV₁_eq, _, _⟩ := hItemData r₁ hr₁_mem
      obtain ⟨⟨x₂, y₂, hx₂u, hx₂w, hy₂u, hy₂w, hy₂x, hs₂₂_eq, htet₂_eq⟩,
        _, hw₂u, _, ht₂_mem, _, _, _, hV₂_eq, _, _⟩ := hItemData r₂ hr₂_mem
      have hcard_uw1 : ({u, r₁.1} : Finset (Fin K₁.n)).card = 2 := Finset.card_pair hw₁u.symm
      have hcard_uw2 : ({u, r₂.1} : Finset (Fin K₁.n)).card = 2 := Finset.card_pair hw₂u.symm
      have hcard_s21 : r₁.2.1.card = 3 := by
        rw [hs₂₁_eq, Finset.card_insert_of_notMem (by simp [hw₁u.symm, hx₁u.symm]),
            Finset.card_insert_of_notMem (by simp [hx₁w.symm]), Finset.card_singleton]
      have hcard_s22 : r₂.2.1.card = 3 := by
        rw [hs₂₂_eq, Finset.card_insert_of_notMem (by simp [hw₂u.symm, hx₂u.symm]),
            Finset.card_insert_of_notMem (by simp [hx₂w.symm]), Finset.card_singleton]
      have hcard_t1 : (tetFinset r₁.2.2.1).card = 4 := hTetCard4 r₁.2.2.1 ht₁_mem
      have hcard_t2 : (tetFinset r₂.2.2.1).card = 4 := hTetCard4 r₂.2.2.1 ht₂_mem
      refine ⟨fun hij => by subst hij; rfl, ?_, ?_⟩
      · refine Set.Subset.antisymm ?_ ?_
        · intro z ⟨hz₁, hz₂⟩
          unfold flagTriHull at hz₁ hz₂
          rw [hV₁_eq] at hz₁
          rw [hV₂_eq] at hz₂
          let b₁₁ := simpBarycenter K₁.n {u, r₁.1}
          let b₁₂ := simpBarycenter K₁.n r₁.2.1
          let b₁₃ := simpBarycenter K₁.n (tetFinset r₁.2.2.1)
          let b₂₁ := simpBarycenter K₁.n {u, r₂.1}
          let b₂₂ := simpBarycenter K₁.n r₂.2.1
          let b₂₃ := simpBarycenter K₁.n (tetFinset r₂.2.2.1)
          obtain ⟨lam₁, lam₂, lam₃, hlam₁, hlam₂, hlam₃, hlam_sum, hz_lam⟩ :=
            hConv3 b₁₁ b₁₂ b₁₃ z hz₁
          obtain ⟨mu₁, mu₂, mu₃, hmu₁, hmu₂, hmu₃, hmu_sum, hz_mu⟩ :=
            hConv3 b₂₁ b₂₂ b₂₃ z hz₂
          have hz_eval1 : ∀ q : Fin K₁.n, z q =
              lam₁ * (if q ∈ ({u, r₁.1} : Finset _) then (1 / 2 : ℝ) else 0) +
              lam₂ * (if q ∈ r₁.2.1 then (1 / 3 : ℝ) else 0) +
              lam₃ * (if q ∈ tetFinset r₁.2.2.1 then (1 / 4 : ℝ) else 0) := by
            intro q
            rw [hz_lam]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, b₁₁, b₁₂, b₁₃, simpBarycenter,
              hcard_uw1, hcard_s21, hcard_t1]
            norm_num
          have hz_eval2 : ∀ q : Fin K₁.n, z q =
              mu₁ * (if q ∈ ({u, r₂.1} : Finset _) then (1 / 2 : ℝ) else 0) +
              mu₂ * (if q ∈ r₂.2.1 then (1 / 3 : ℝ) else 0) +
              mu₃ * (if q ∈ tetFinset r₂.2.2.1 then (1 / 4 : ℝ) else 0) := by
            intro q
            rw [hz_mu]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, b₂₁, b₂₂, b₂₃, simpBarycenter,
              hcard_uw2, hcard_s22, hcard_t2]
            norm_num
          have hStep3_pos : 0 < lam₃ → tetFinset r₁.2.2.1 = tetFinset r₂.2.2.1 ∧ lam₃ = mu₃ := by
            intro hpos3
            have hSub : tetFinset r₁.2.2.1 ⊆ tetFinset r₂.2.2.1 := by
              intro q hq
              have hzq_pos : 0 < z q := by
                rw [hz_eval1 q, if_pos hq]
                have h1 : 0 ≤ lam₁ * (if q ∈ ({u, r₁.1} : Finset _) then (1 / 2 : ℝ) else 0) := by
                  split_ifs <;> linarith
                have h2 : 0 ≤ lam₂ * (if q ∈ r₁.2.1 then (1 / 3 : ℝ) else 0) := by
                  split_ifs <;> linarith
                linarith
              by_contra hnq
              have hnq2 : q ∉ r₂.2.1 := by
                intro h; apply hnq; rw [htet₂_eq]; rw [hs₂₂_eq] at h
                simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
                rcases h with rfl | rfl | rfl <;> simp
              have hnq1 : q ∉ ({u, r₂.1} : Finset _) := by
                intro h; apply hnq; rw [htet₂_eq]
                simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
                rcases h with rfl | rfl <;> simp
              rw [hz_eval2 q, if_neg hnq1, if_neg hnq2, if_neg hnq] at hzq_pos
              linarith
            have hTetEq : tetFinset r₁.2.2.1 = tetFinset r₂.2.2.1 :=
              Finset.eq_of_subset_of_card_le hSub (by rw [hcard_t1, hcard_t2])
            have hy1_in2 : y₁ ∈ tetFinset r₂.2.2.1 := by rw [← hTetEq, htet₁_eq]; simp
            have hy2_in1 : y₂ ∈ tetFinset r₁.2.2.1 := by rw [hTetEq, htet₂_eq]; simp
            have hzy1_1 : z y₁ = lam₃ * (1 / 4) := by
              rw [hz_eval1 y₁]
              have h1 : y₁ ∉ ({u, r₁.1} : Finset _) := by simp [hy₁u, hy₁w]
              have h2 : y₁ ∉ r₁.2.1 := by rw [hs₂₁_eq]; simp [hy₁u, hy₁w, hy₁x]
              have h3 : y₁ ∈ tetFinset r₁.2.2.1 := by rw [htet₁_eq]; simp
              rw [if_neg h1, if_neg h2, if_pos h3]; ring
            have hzy1_2 : mu₃ * (1 / 4) ≤ z y₁ := by
              rw [hz_eval2 y₁, if_pos hy1_in2]
              have h1 : 0 ≤ mu₁ * (if y₁ ∈ ({u, r₂.1} : Finset _) then (1 / 2 : ℝ) else 0) := by
                split_ifs <;> linarith
              have h2 : 0 ≤ mu₂ * (if y₁ ∈ r₂.2.1 then (1 / 3 : ℝ) else 0) := by
                split_ifs <;> linarith
              linarith
            have hzy2_2 : z y₂ = mu₃ * (1 / 4) := by
              rw [hz_eval2 y₂]
              have h1 : y₂ ∉ ({u, r₂.1} : Finset _) := by simp [hy₂u, hy₂w]
              have h2 : y₂ ∉ r₂.2.1 := by rw [hs₂₂_eq]; simp [hy₂u, hy₂w, hy₂x]
              have h3 : y₂ ∈ tetFinset r₂.2.2.1 := by rw [htet₂_eq]; simp
              rw [if_neg h1, if_neg h2, if_pos h3]; ring
            have hzy2_1 : lam₃ * (1 / 4) ≤ z y₂ := by
              rw [hz_eval1 y₂, if_pos hy2_in1]
              have h1 : 0 ≤ lam₁ * (if y₂ ∈ ({u, r₁.1} : Finset _) then (1 / 2 : ℝ) else 0) := by
                split_ifs <;> linarith
              have h2 : 0 ≤ lam₂ * (if y₂ ∈ r₁.2.1 then (1 / 3 : ℝ) else 0) := by
                split_ifs <;> linarith
              linarith
            exact ⟨hTetEq, by linarith⟩
          have hlam3_eq_mu3 : lam₃ = mu₃ := by
            rcases eq_or_lt_of_le hlam₃ with rfl | hpos3
            · rcases eq_or_lt_of_le hmu₃ with rfl | hpos_mu3
              · rfl
              · exfalso
                have hzy2_2 : z y₂ = mu₃ * (1 / 4) := by
                  rw [hz_eval2 y₂]
                  have h1 : y₂ ∉ ({u, r₂.1} : Finset _) := by simp [hy₂u, hy₂w]
                  have h2 : y₂ ∉ r₂.2.1 := by rw [hs₂₂_eq]; simp [hy₂u, hy₂w, hy₂x]
                  have h3 : y₂ ∈ tetFinset r₂.2.2.1 := by rw [htet₂_eq]; simp
                  rw [if_neg h1, if_neg h2, if_pos h3]; ring
                by_cases hy2_1 : y₂ ∈ tetFinset r₁.2.2.1
                · have hSub2 : tetFinset r₂.2.2.1 ⊆ r₁.2.1 := by
                    intro q hq
                    have hzq_pos : 0 < z q := by
                      rw [hz_eval2 q, if_pos hq]
                      have h1 : 0 ≤ mu₁ * (if q ∈ ({u, r₂.1} : Finset _) then (1 / 2 : ℝ) else 0) := by
                        split_ifs <;> linarith
                      have h2 : 0 ≤ mu₂ * (if q ∈ r₂.2.1 then (1 / 3 : ℝ) else 0) := by
                        split_ifs <;> linarith
                      linarith
                    by_contra hnq
                    have hnq1 : q ∉ ({u, r₁.1} : Finset _) := by
                      intro h; apply hnq; rw [hs₂₁_eq]
                      simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
                      rcases h with rfl | rfl <;> simp
                    have hzq_zero : z q = 0 := by
                      rw [hz_eval1 q, if_neg hnq1, if_neg hnq]; ring
                    linarith
                  have hle := Finset.card_le_card hSub2
                  rw [hcard_t2, hcard_s21] at hle
                  omega
                · have hnq1 : y₂ ∉ ({u, r₁.1} : Finset _) := by
                    intro h; apply hy2_1; rw [htet₁_eq]
                    simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
                    rcases h with rfl | rfl <;> simp
                  have hnq2 : y₂ ∉ r₁.2.1 := by
                    intro h; apply hy2_1; rw [htet₁_eq]; rw [hs₂₁_eq] at h
                    simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
                    rcases h with rfl | rfl | rfl <;> simp
                  have hzy2_0 : z y₂ = 0 := by
                    rw [hz_eval1 y₂, if_neg hnq1, if_neg hnq2, if_neg hy2_1]; ring
                  linarith
            · exact (hStep3_pos hpos3).2
          have hStep2_pos : 0 < lam₂ → r₁.2.1 = r₂.2.1 ∧ lam₂ = mu₂ := by
            intro hpos2
            have hSub : r₁.2.1 ⊆ r₂.2.1 := by
              intro q hq
              have hq_t1 : q ∈ tetFinset r₁.2.2.1 := by
                rw [htet₁_eq]; rw [hs₂₁_eq] at hq
                simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
                rcases hq with rfl | rfl | rfl <;> simp
              have hzq_gt : mu₃ * (1 / 4) < z q := by
                rw [← hlam3_eq_mu3, hz_eval1 q, if_pos hq, if_pos hq_t1]
                have h1 : 0 ≤ lam₁ * (if q ∈ ({u, r₁.1} : Finset _) then (1 / 2 : ℝ) else 0) := by
                  split_ifs <;> linarith
                linarith
              by_contra hnq
              have hnq1 : q ∉ ({u, r₂.1} : Finset _) := by
                intro h; apply hnq; rw [hs₂₂_eq]
                simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
                rcases h with rfl | rfl <;> simp
              have hzq_le : z q ≤ mu₃ * (1 / 4) := by
                rw [hz_eval2 q, if_neg hnq1, if_neg hnq]
                split_ifs <;> linarith
              linarith
            have hs2Eq : r₁.2.1 = r₂.2.1 :=
              Finset.eq_of_subset_of_card_le hSub (by rw [hcard_s21, hcard_s22])
            have hx1_in2 : x₁ ∈ r₂.2.1 := by rw [← hs2Eq, hs₂₁_eq]; simp
            have hx2_in1 : x₂ ∈ r₁.2.1 := by rw [hs2Eq, hs₂₂_eq]; simp
            have hzx1_1 : z x₁ = lam₂ * (1 / 3) + lam₃ * (1 / 4) := by
              rw [hz_eval1 x₁]
              have h1 : x₁ ∉ ({u, r₁.1} : Finset _) := by simp [hx₁u, hx₁w]
              have h2 : x₁ ∈ r₁.2.1 := by rw [hs₂₁_eq]; simp
              have h3 : x₁ ∈ tetFinset r₁.2.2.1 := by rw [htet₁_eq]; simp
              rw [if_neg h1, if_pos h2, if_pos h3]; ring
            have hzx1_2 : mu₂ * (1 / 3) + mu₃ * (1 / 4) ≤ z x₁ := by
              have hx1_t2 : x₁ ∈ tetFinset r₂.2.2.1 := by
                rw [htet₂_eq]; rw [hs₂₂_eq] at hx1_in2
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx1_in2 ⊢
                rcases hx1_in2 with rfl | rfl | rfl <;> simp
              rw [hz_eval2 x₁, if_pos hx1_in2, if_pos hx1_t2]
              have h1 : 0 ≤ mu₁ * (if x₁ ∈ ({u, r₂.1} : Finset _) then (1 / 2 : ℝ) else 0) := by
                split_ifs <;> linarith
              linarith
            have hzx2_2 : z x₂ = mu₂ * (1 / 3) + mu₃ * (1 / 4) := by
              rw [hz_eval2 x₂]
              have h1 : x₂ ∉ ({u, r₂.1} : Finset _) := by simp [hx₂u, hx₂w]
              have h2 : x₂ ∈ r₂.2.1 := by rw [hs₂₂_eq]; simp
              have h3 : x₂ ∈ tetFinset r₂.2.2.1 := by rw [htet₂_eq]; simp
              rw [if_neg h1, if_pos h2, if_pos h3]; ring
            have hzx2_1 : lam₂ * (1 / 3) + lam₃ * (1 / 4) ≤ z x₂ := by
              have hx2_t1 : x₂ ∈ tetFinset r₁.2.2.1 := by
                rw [htet₁_eq]; rw [hs₂₁_eq] at hx2_in1
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx2_in1 ⊢
                rcases hx2_in1 with rfl | rfl | rfl <;> simp
              rw [hz_eval1 x₂, if_pos hx2_in1, if_pos hx2_t1]
              have h1 : 0 ≤ lam₁ * (if x₂ ∈ ({u, r₁.1} : Finset _) then (1 / 2 : ℝ) else 0) := by
                split_ifs <;> linarith
              linarith
            exact ⟨hs2Eq, by linarith⟩
          have hlam2_eq_mu2 : lam₂ = mu₂ := by
            rcases eq_or_lt_of_le hlam₂ with rfl | hpos2
            · rcases eq_or_lt_of_le hmu₂ with rfl | hpos_mu2
              · rfl
              · exfalso
                have hSub2 : r₂.2.1 ⊆ ({u, r₁.1} : Finset _) := by
                  intro q hq
                  have hq_t2 : q ∈ tetFinset r₂.2.2.1 := by
                    rw [htet₂_eq]; rw [hs₂₂_eq] at hq
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
                    rcases hq with rfl | rfl | rfl <;> simp
                  have hzq_gt : lam₃ * (1 / 4) < z q := by
                    rw [hlam3_eq_mu3, hz_eval2 q, if_pos hq, if_pos hq_t2]
                    have h1 : 0 ≤ mu₁ * (if q ∈ ({u, r₂.1} : Finset _) then (1 / 2 : ℝ) else 0) := by
                      split_ifs <;> linarith
                    linarith
                  by_contra hnq
                  have hzq_le : z q ≤ lam₃ * (1 / 4) := by
                    rw [hz_eval1 q, if_neg hnq]
                    split_ifs <;> linarith
                  linarith
                have hle := Finset.card_le_card hSub2
                rw [hcard_s22, hcard_uw1] at hle
                omega
            · exact (hStep2_pos hpos2).2
          have hlam1_eq_mu1 : lam₁ = mu₁ := by linarith
          have hStep1_pos : 0 < lam₁ → ({u, r₁.1} : Finset _) = {u, r₂.1} := by
            intro hpos1
            have hSub : ({u, r₁.1} : Finset _) ⊆ {u, r₂.1} := by
              intro q hq
              have hq_s21 : q ∈ r₁.2.1 := by
                rw [hs₂₁_eq]; simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
                rcases hq with rfl | rfl <;> simp
              have hq_t1 : q ∈ tetFinset r₁.2.2.1 := by
                rw [htet₁_eq]; simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
                rcases hq with rfl | rfl <;> simp
              have hzq_gt : mu₂ * (1 / 3) + mu₃ * (1 / 4) < z q := by
                rw [← hlam2_eq_mu2, ← hlam3_eq_mu3, hz_eval1 q, if_pos hq, if_pos hq_s21, if_pos hq_t1]
                linarith
              by_contra hnq
              have hzq_le : z q ≤ mu₂ * (1 / 3) + mu₃ * (1 / 4) := by
                rw [hz_eval2 q, if_neg hnq]
                split_ifs <;> linarith
              linarith
            exact Finset.eq_of_subset_of_card_le hSub (by rw [hcard_uw1, hcard_uw2])
          let V_inter := flagTriVerts T₁ ∩ flagTriVerts T₂
          have hb1_inter : 0 < lam₁ → b₁₁ ∈ V_inter := by
            intro hpos1
            have heq := hStep1_pos hpos1
            refine ⟨by rw [hV₁_eq]; simp [b₁₁], ?_⟩
            rw [hV₂_eq]; simp [b₁₁, heq]
          have hb2_inter : 0 < lam₂ → b₁₂ ∈ V_inter := by
            intro hpos2
            have heq := (hStep2_pos hpos2).1
            refine ⟨by rw [hV₁_eq]; simp [b₁₂], ?_⟩
            rw [hV₂_eq]; simp [b₁₂, heq]
          have hb3_inter : 0 < lam₃ → b₁₃ ∈ V_inter := by
            intro hpos3
            have heq := (hStep3_pos hpos3).1
            refine ⟨by rw [hV₁_eq]; simp [b₁₃], ?_⟩
            rw [hV₂_eq]; simp [b₁₃, heq]
          have hv₀_ex : ∃ v₀ : Fin K₁.n → ℝ, v₀ ∈ V_inter := by
            by_cases h1 : 0 < lam₁
            · exact ⟨b₁₁, hb1_inter h1⟩
            · by_cases h2 : 0 < lam₂
              · exact ⟨b₁₂, hb2_inter h2⟩
              · have h3 : 0 < lam₃ := by linarith
                exact ⟨b₁₃, hb3_inter h3⟩
          obtain ⟨v₀, hv₀_mem⟩ := hv₀_ex
          let p₁ : Fin K₁.n → ℝ := if 0 < lam₁ then b₁₁ else v₀
          let p₂ : Fin K₁.n → ℝ := if 0 < lam₂ then b₁₂ else v₀
          let p₃ : Fin K₁.n → ℝ := if 0 < lam₃ then b₁₃ else v₀
          have hp₁_mem : p₁ ∈ V_inter := by dsimp only [p₁]; split_ifs with h1; exact hb1_inter h1; exact hv₀_mem
          have hp₂_mem : p₂ ∈ V_inter := by dsimp only [p₂]; split_ifs with h2; exact hb2_inter h2; exact hv₀_mem
          have hp₃_mem : p₃ ∈ V_inter := by dsimp only [p₃]; split_ifs with h3; exact hb3_inter h3; exact hv₀_mem
          have hz_p : z = lam₁ • p₁ + lam₂ • p₂ + lam₃ • p₃ := by
            rw [hz_lam]
            have e1 : lam₁ • b₁₁ = lam₁ • p₁ := by
              dsimp only [p₁]
              split_ifs with h1
              · rfl
              · have hz1 : lam₁ = 0 := by linarith
                rw [hz1, zero_smul, zero_smul]
            have e2 : lam₂ • b₁₂ = lam₂ • p₂ := by
              dsimp only [p₂]
              split_ifs with h2
              · rfl
              · have hz2 : lam₂ = 0 := by linarith
                rw [hz2, zero_smul, zero_smul]
            have e3 : lam₃ • b₁₃ = lam₃ • p₃ := by
              dsimp only [p₃]
              split_ifs with h3
              · rfl
              · have hz3 : lam₃ = 0 := by linarith
                rw [hz3, zero_smul, zero_smul]
            rw [e1, e2, e3]
          have hSubP : ({p₁, p₂, p₃} : Set (Fin K₁.n → ℝ)) ⊆ V_inter := by
            rintro q (rfl | rfl | rfl) <;> assumption
          rw [hz_p]
          exact convexHull_mono hSubP (hMemConv3 p₁ p₂ p₃ lam₁ lam₂ lam₃ hlam₁ hlam₂ hlam₃ hlam_sum)
        · intro z hz
          exact ⟨convexHull_mono Set.inter_subset_left hz,
                 convexHull_mono Set.inter_subset_right hz⟩
      · intro hij hEqV
        rw [hV₁_eq, hV₂_eq] at hEqV
        have h1_in : simpBarycenter K₁.n {u, r₁.1} ∈
            ({simpBarycenter K₁.n {u, r₂.1}, simpBarycenter K₁.n r₂.2.1,
              simpBarycenter K₁.n (tetFinset r₂.2.2.1)} : Set (Fin K₁.n → ℝ)) := by
          rw [← hEqV]; simp
        have h2_in : simpBarycenter K₁.n r₁.2.1 ∈
            ({simpBarycenter K₁.n {u, r₂.1}, simpBarycenter K₁.n r₂.2.1,
              simpBarycenter K₁.n (tetFinset r₂.2.2.1)} : Set (Fin K₁.n → ℝ)) := by
          rw [← hEqV]; simp
        have h3_in : simpBarycenter K₁.n (tetFinset r₁.2.2.1) ∈
            ({simpBarycenter K₁.n {u, r₂.1}, simpBarycenter K₁.n r₂.2.1,
              simpBarycenter K₁.n (tetFinset r₂.2.2.1)} : Set (Fin K₁.n → ℝ)) := by
          rw [← hEqV]; simp
        have hs1_eq : ({u, r₁.1} : Finset _) = {u, r₂.1} := by
          rcases h1_in with h | h | h
          · exact hBaryInj _ _ ⟨u, by simp⟩ ⟨u, by simp⟩ h
          · exfalso
            have hc := congrArg Finset.card (hBaryInj _ _ ⟨u, by simp⟩ ⟨u, by rw [hs₂₂_eq]; simp⟩ h)
            rw [hcard_uw1, hcard_s22] at hc; omega
          · exfalso
            have hc := congrArg Finset.card (hBaryInj _ _ ⟨u, by simp⟩ ⟨u, by rw [htet₂_eq]; simp⟩ h)
            rw [hcard_uw1, hcard_t2] at hc; omega
        have hs2_eq : r₁.2.1 = r₂.2.1 := by
          rcases h2_in with h | h | h
          · exfalso
            have hc := congrArg Finset.card (hBaryInj _ _ ⟨u, by rw [hs₂₁_eq]; simp⟩ ⟨u, by simp⟩ h)
            rw [hcard_s21, hcard_uw2] at hc; omega
          · exact hBaryInj _ _ ⟨u, by rw [hs₂₁_eq]; simp⟩ ⟨u, by rw [hs₂₂_eq]; simp⟩ h
          · exfalso
            have hc := congrArg Finset.card (hBaryInj _ _ ⟨u, by rw [hs₂₁_eq]; simp⟩ ⟨u, by rw [htet₂_eq]; simp⟩ h)
            rw [hcard_s21, hcard_t2] at hc; omega
        have hs3_eq : tetFinset r₁.2.2.1 = tetFinset r₂.2.2.1 := by
          rcases h3_in with h | h | h
          · exfalso
            have hc := congrArg Finset.card (hBaryInj _ _ ⟨u, by rw [htet₁_eq]; simp⟩ ⟨u, by simp⟩ h)
            rw [hcard_t1, hcard_uw2] at hc; omega
          · exfalso
            have hc := congrArg Finset.card (hBaryInj _ _ ⟨u, by rw [htet₁_eq]; simp⟩ ⟨u, by rw [hs₂₂_eq]; simp⟩ h)
            rw [hcard_t1, hcard_s22] at hc; omega
          · exact hBaryInj _ _ ⟨u, by rw [htet₁_eq]; simp⟩ ⟨u, by rw [htet₂_eq]; simp⟩ h
        have hw_eq : r₁.1 = r₂.1 := by
          have hm : r₁.1 ∈ ({u, r₂.1} : Finset _) := by rw [← hs1_eq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact absurd h hw₁u
          · exact h
        have ht_eq : r₁.2.2.1 = r₂.2.2.1 := hTetInj _ ht₁_mem _ ht₂_mem hs3_eq
        obtain ⟨_, _, _, _, _, _, _, _, _, _, hr₁_form⟩ := (hMemItems r₁).mp hr₁_mem
        obtain ⟨_, _, _, _, _, _, _, _, _, _, hr₂_form⟩ := (hMemItems r₂).mp hr₂_mem
        have hr_eq : r₁ = r₂ := by
          have hr₁_1 := congrArg Prod.fst hr₁_form
          have hr₁_2 := congrArg (fun p : ResFlagItem K₁ => p.2.1) hr₁_form
          have hr₁_3 := congrArg (fun p : ResFlagItem K₁ => p.2.2.1) hr₁_form
          have hr₁_4 := congrArg (fun p : ResFlagItem K₁ => p.2.2.2) hr₁_form
          dsimp only at hr₁_1 hr₁_2 hr₁_3 hr₁_4
          have hf1 : r₁.2.2.2 = rcfb_orientFlagTri K₁ u
              (simpBarycenter K₁.n {u, r₁.1})
              (simpBarycenter K₁.n r₁.2.1)
              (simpBarycenter K₁.n (tetFinset r₁.2.2.1)) := by
            rw [hr₁_4, ← hr₁_2, ← hr₁_1, ← hr₁_3]
          have hr₂_1 := congrArg Prod.fst hr₂_form
          have hr₂_2 := congrArg (fun p : ResFlagItem K₁ => p.2.1) hr₂_form
          have hr₂_3 := congrArg (fun p : ResFlagItem K₁ => p.2.2.1) hr₂_form
          have hr₂_4 := congrArg (fun p : ResFlagItem K₁ => p.2.2.2) hr₂_form
          dsimp only at hr₂_1 hr₂_2 hr₂_3 hr₂_4
          have hf2 : r₂.2.2.2 = rcfb_orientFlagTri K₁ u
              (simpBarycenter K₁.n {u, r₂.1})
              (simpBarycenter K₁.n r₂.2.1)
              (simpBarycenter K₁.n (tetFinset r₂.2.2.1)) := by
            rw [hr₂_4, ← hr₂_2, ← hr₂_1, ← hr₂_3]
          exact Prod.ext hw_eq (Prod.ext hs2_eq (Prod.ext ht_eq (by rw [hf1, hf2, hw_eq, hs2_eq, ht_eq])))
        have hij_val : i.val = j.val := (List.Nodup.getElem_inj_iff hItemsNodup).mp hr_eq
        exact hij (Fin.ext hij_val)

  
  have hs2 : ∀ u ∈ DVerts, ∀ b : Bool,
      max (|(qPos u).1|) (|(qPos u).2|) = 1 →
      ∃ vs : List (Fin K₁.n),
        ∀ hne : 0 < (rimSegs u b).length,
          RCFB_ValidBdryArcWalk K₁ DVerts sideOfTet
            ((rimSegs u b)[0]'hne).2.2.1
            ((rimSegs u b)[(rimSegs u b).length - 1]'(Nat.sub_lt hne Nat.zero_lt_one)).2.2.2
            u b vs := by
    clear hs1 hTetsNodup hTetInj hBaryNonneg hBaryPos hBarySum hBaryInj hConv3
    intro u hu b hmax
    have hDiskTris := hConf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hFull1D := hConf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hFull2D := hConf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨hlk0, ρ_lk, hlk1, hlk2, hlk3, hBdryLinkSpec⟩ :=
      hConf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 u hu
    obtain ⟨hlk4, hVE_conn, hVE_deg2, hlk5⟩ := hBdryLinkSpec hmax
    clear hlk0 hlk1 hlk2 hlk3 hlk4 hlk5 hBdryLinkSpec ρ_lk hConf
    have hSideZS := hSide.2.1 u hu
    have hSideNonDisk := (hSide.2.2 u hu b).2.2.1
    clear hSide
    have hRimBlock := (hWall u hu b).2.2.2.2.2.2.2.2.2.2
    clear hWall
    have hrs_ne := hRimBlock.1
    have hrs_chain := hRimBlock.2.2.2.2.1
    have hrs_bdry := hRimBlock.2.2.2.2.2.2.1
    have hrs_bij := hRimBlock.2.2.2.2.2.2.2.1
    have hrs_seg := hRimBlock.2.2.2.2.2.2.2.2
    clear hRimBlock
    let E : Finset (Finset (Fin K₁.n)) := (Finset.univ : Finset (Finset (Fin K₁.n))).filter
      (fun e' => e'.card = 2 ∧ u ∉ e' ∧
        ((e' ∪ {u}).card = 3 ∧
          (K₁.tets.filter (fun t => decide (e' ∪ {u} ⊆ tetFinset t))).length = 1))
    let V : Finset (Fin K₁.n) := Finset.univ.filter (fun w => ∃ e' ∈ E, w ∈ e')

    have hMemE : ∀ e' : Finset (Fin K₁.n), e' ∈ E ↔
        e'.card = 2 ∧ u ∉ e' ∧ K₁.isBdryFace (e' ∪ {u}) := by
      intro e'
      dsimp only [E, CombMan3.isBdryFace]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]

    have hEraseMemE : ∀ f : Finset (Fin K₁.n), K₁.isBdryFace f → u ∈ f →
        f.erase u ∈ E ∧ f.erase u ∪ {u} = f := by
      intro f hf hu_f
      have hunion : f.erase u ∪ {u} = f := by
        ext z
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro (⟨_, hz⟩ | rfl) <;> assumption
        · intro hz
          by_cases hzu : z = u
          · exact Or.inr hzu
          · exact Or.inl ⟨hzu, hz⟩
      have hcard : (f.erase u).card = 2 := by
        rw [Finset.card_erase_of_mem hu_f, hf.1]
      have hu_not : u ∉ f.erase u := Finset.notMem_erase u f
      rw [hMemE]
      refine ⟨⟨hcard, hu_not, ?_⟩, hunion⟩
      rwa [hunion]

    have hzs_nodup := hSideZS.1
    have hu_not_zs := hSideZS.2.1
    have hzs_in_D := hSideZS.2.2.1
    have hzs_m1 := hSideZS.2.2.2.2 hmax
    clear hSideZS
    have hzs_len := hzs_m1.1
    have hzs_iff := hzs_m1.2.1
    have hzs_bdry_iff := hzs_m1.2.2.2
    clear hzs_m1
    let w_first : Fin K₁.n := (dStarVerts u)[0]'(by omega)
    let w_last : Fin K₁.n := (dStarVerts u)[(dStarVerts u).length - 1]'(by omega)
    have hw_first_mem : w_first ∈ dStarVerts u := List.getElem_mem _
    have hw_last_mem : w_last ∈ dStarVerts u := List.getElem_mem _
    have hw_first_D : w_first ∈ DVerts := hzs_in_D w_first hw_first_mem
    have hw_last_D : w_last ∈ DVerts := hzs_in_D w_last hw_last_mem
    have hw_first_ne_u : w_first ≠ u := by
      intro h; rw [h] at hw_first_mem; exact hu_not_zs hw_first_mem
    have hw_last_ne_u : w_last ≠ u := by
      intro h; rw [h] at hw_last_mem; exact hu_not_zs hw_last_mem
    have hw_first_ne_last : w_first ≠ w_last := by
      intro hEq
      have hidx : 0 = (dStarVerts u).length - 1 := (List.Nodup.getElem_inj_iff hzs_nodup).mp hEq
      omega

    have hne_rs : 0 < (rimSegs u b).length := List.length_pos_of_ne_nil hrs_ne
    let s_first : Finset (Fin K₁.n) := ((rimSegs u b)[0]'hne_rs).2.2.1
    let s_last : Finset (Fin K₁.n) :=
      ((rimSegs u b)[(rimSegs u b).length - 1]'(Nat.sub_lt hne_rs Nat.zero_lt_one)).2.2.2
    have hrs_b := hrs_bdry hmax hne_rs
    clear hrs_bdry
    have hrs_nodup := hrs_b.1
    have hrs_e := hrs_b.2.2 hzs_len
    clear hrs_b
    have hs_first_bdry := hrs_e.2.2.1
    have hs_first_sub := hrs_e.2.2.2.1
    have hs_last_bdry := hrs_e.2.2.2.2.1
    have hs_last_sub := hrs_e.2.2.2.2.2
    clear hrs_e

    have hClaimA : ∀ w ∈ V, w ∈ DVerts → w = w_first ∨ w = w_last := by
      intro w hw_V hw_D
      simp only [V, Finset.mem_filter, Finset.mem_univ, true_and] at hw_V
      obtain ⟨e', he'_E, hw_e'⟩ := hw_V
      obtain ⟨_, hu_not_e', hf_bdry⟩ := (hMemE e').mp he'_E
      have hwu : w ≠ u := fun h => hu_not_e' (h ▸ hw_e')
      obtain ⟨t₀, ht₀_mem, hf_sub, _⟩ := hBdryUniqueTet (e' ∪ {u}) hf_bdry
      have huw_sub_f : ({u, w} : Finset (Fin K₁.n)) ⊆ e' ∪ {u} := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_union_right _ (by simp)
        · exact Finset.mem_union_left _ hw_e'
      have huw_simp : K₁.isSimplexOf {u, w} :=
        ⟨⟨u, by simp⟩, t₀, ht₀_mem, huw_sub_f.trans hf_sub⟩
      obtain ⟨τ, hτ, huw_τ⟩ := hFull1D u hu w hw_D hwu.symm huw_simp
      have hw_in_zs : w ∈ dStarVerts u := (hzs_iff w hw_D hwu).mpr ⟨τ, hτ, huw_τ⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw_in_zs
      have hk_or : k = 0 ∨ k + 1 = (dStarVerts u).length :=
        (hzs_bdry_iff ⟨k, hk⟩).mp ⟨e' ∪ {u}, hf_bdry, huw_sub_f⟩
      rcases hk_or with rfl | hk_last
      · exact Or.inl rfl
      · have hk_eq : k = (dStarVerts u).length - 1 := by omega
        subst hk_eq
        exact Or.inr rfl

    have hClaimB : ({w_first, w_last} : Finset (Fin K₁.n)) ∉ E := by
      intro he_fl
      obtain ⟨_, _, hf_bdry⟩ := (hMemE _).mp he_fl
      let f : Finset (Fin K₁.n) := {w_first, w_last} ∪ {u}
      obtain ⟨t₀, ht₀_mem, hf_sub, _⟩ := hBdryUniqueTet f hf_bdry
      have hf_D : f ⊆ DVerts := by
        intro z hz
        simp only [f, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with (rfl | rfl) | rfl <;> assumption
      have hf_simp : K₁.isSimplexOf f :=
        ⟨⟨u, Finset.mem_union_right _ (by simp)⟩, t₀, ht₀_mem, hf_sub⟩
      obtain ⟨τ, hτ, hf_eq_τ⟩ := hFull2D f hf_bdry.1 hf_D hf_simp
      exact (hDiskTris τ hτ).2.1 (hf_eq_τ ▸ hf_bdry)
    clear hDiskTris hFull1D hFull2D hzs_iff hzs_bdry_iff

    let lkB := K₁.tets.filter (fun t => decide (u ∈ tetFinset t) && (sideOfTet t == b))
    let E_b : Finset (Finset (Fin K₁.n)) :=
      E.filter (fun e' => decide (∃ t ∈ lkB, e' ∪ {u} ⊆ tetFinset t))
    let V_b : Finset (Fin K₁.n) := V.filter (fun v => ∃ e' ∈ E_b, v ∈ e')

    have hMemEb : ∀ e' : Finset (Fin K₁.n), e' ∈ E_b ↔
        e' ∈ E ∧ ∃ t ∈ lkB, e' ∪ {u} ⊆ tetFinset t := by
      intro e'
      simp only [E_b, Finset.mem_filter, decide_eq_true_eq]

    let e_first : Finset (Fin K₁.n) := s_first.erase u
    let e_last : Finset (Fin K₁.n) := s_last.erase u
    have hu_s_first : u ∈ s_first := hs_first_sub (Finset.mem_insert_self _ _)
    have hu_s_last : u ∈ s_last := hs_last_sub (Finset.mem_insert_self _ _)
    have hw_first_efirst : w_first ∈ e_first :=
      Finset.mem_erase.mpr ⟨hw_first_ne_u,
        hs_first_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
    have hw_last_elast : w_last ∈ e_last :=
      Finset.mem_erase.mpr ⟨hw_last_ne_u,
        hs_last_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩

    have he_first_Eb : e_first ∈ E_b := by
      obtain ⟨he_E, he_u⟩ := hEraseMemE s_first hs_first_bdry hu_s_first
      rw [hMemEb]
      refine ⟨he_E, ?_⟩
      obtain ⟨_, hcards, ht₁, _⟩ := hrs_seg ((rimSegs u b)[0]'hne_rs) (List.getElem_mem _)
      obtain ⟨t₁, ht₁_mem, hside_t₁, hu_t₁, hor_tet, _, _⟩ := ht₁
      have ht₁_lkB : t₁ ∈ lkB := by
        simp only [lkB, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        exact ⟨ht₁_mem, hu_t₁, hside_t₁⟩
      rcases hcards with ⟨_, _, hssub⟩ | ⟨hc4, _, _⟩
      · rcases hor_tet with hEq | hEq
        · exfalso; have hc := hTetCard4 t₁ ht₁_mem; rw [← hEq, hs_first_bdry.1] at hc; omega
        · refine ⟨t₁, ht₁_lkB, ?_⟩
          rw [he_u, ← hEq]
          exact hssub.1
      · exfalso; rw [hs_first_bdry.1] at hc4; omega

    have he_last_Eb : e_last ∈ E_b := by
      obtain ⟨he_E, he_u⟩ := hEraseMemE s_last hs_last_bdry hu_s_last
      rw [hMemEb]
      refine ⟨he_E, ?_⟩
      let segL := (rimSegs u b)[(rimSegs u b).length - 1]'(Nat.sub_lt hne_rs Nat.zero_lt_one)
      obtain ⟨_, hcards, ht₁, _⟩ := hrs_seg segL (List.getElem_mem _)
      obtain ⟨t₁, ht₁_mem, hside_t₁, hu_t₁, hor_tet, _, _⟩ := ht₁
      have ht₁_lkB : t₁ ∈ lkB := by
        simp only [lkB, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        exact ⟨ht₁_mem, hu_t₁, hside_t₁⟩
      rcases hcards with ⟨_, hc4, _⟩ | ⟨_, _, hssub⟩
      · exfalso; rw [hs_last_bdry.1] at hc4; omega
      · rcases hor_tet with hEq | hEq
        · refine ⟨t₁, ht₁_lkB, ?_⟩
          rw [he_u, ← hEq]
          exact hssub.1
        · exfalso; have hc := hTetCard4 t₁ ht₁_mem; rw [← hEq, hs_last_bdry.1] at hc; omega

    have hw_first_Vb : w_first ∈ V_b := by
      simp only [V_b, V, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨e_first, (hMemEb e_first).mp he_first_Eb |>.1, hw_first_efirst⟩,
             ⟨e_first, he_first_Eb, hw_first_efirst⟩⟩

    have hw_last_Vb : w_last ∈ V_b := by
      simp only [V_b, V, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨e_last, (hMemEb e_last).mp he_last_Eb |>.1, hw_last_elast⟩,
             ⟨e_last, he_last_Eb, hw_last_elast⟩⟩

    have hEbTouchD : ∀ e' ∈ E_b, ∀ w₀ ∈ e', w₀ ∈ DVerts → e' = e_first ∨ e' = e_last := by
      intro e' he'_Eb w₀ hw₀_e' hw₀_D
      obtain ⟨he'_E, t', ht'_lkB, hs'_sub⟩ := (hMemEb e').mp he'_Eb
      obtain ⟨he'_card, hu_not_e', hs'_bdry⟩ := (hMemE e').mp he'_E
      have hw₀_V : w₀ ∈ V := by
        simp only [V, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨e', he'_E, hw₀_e'⟩
      have hw₀_or : w₀ = w_first ∨ w₀ = w_last := hClaimA w₀ hw₀_V hw₀_D
      have hw₀_ne_u : w₀ ≠ u := fun h => hu_not_e' (h ▸ hw₀_e')
      have her_card1 : (e'.erase w₀).card = 1 := by
        rw [Finset.card_erase_of_mem hw₀_e', he'_card]
      obtain ⟨v', hv'_eq⟩ := Finset.card_eq_one.mp her_card1
      have hv'_mem_er : v' ∈ e'.erase w₀ := by rw [hv'_eq]; simp
      obtain ⟨hv'_ne_w₀, hv'_e'⟩ := Finset.mem_erase.mp hv'_mem_er
      have he'_pair : e' = {w₀, v'} := by
        have hins := Finset.insert_erase hw₀_e'
        rw [hv'_eq] at hins
        exact hins.symm
      have hv'_V : v' ∈ V := by
        simp only [V, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨e', he'_E, hv'_e'⟩
      have hv'_notD : v' ∉ DVerts := by
        intro hv'_D
        have hv'_or := hClaimA v' hv'_V hv'_D
        have he_eq_fl : e' = {w_first, w_last} := by
          rw [he'_pair]
          rcases hw₀_or with rfl | rfl <;> rcases hv'_or with rfl | rfl
          · exact absurd rfl hv'_ne_w₀
          · rfl
          · exact Finset.pair_comm w_last w_first
          · exact absurd rfl hv'_ne_w₀
        exact hClaimB (he_eq_fl ▸ he'_E)
      let s' : Finset (Fin K₁.n) := e' ∪ {u}
      have hs'_eq : s' = {u, w₀, v'} := by
        dsimp only [s']
        rw [he'_pair]
        ext z
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ((rfl | rfl) | rfl) <;> simp
        · rintro (rfl | rfl | rfl) <;> simp
      have ht'_mem : t' ∈ K₁.tets := (List.mem_filter.mp ht'_lkB).1
      have hb_and := (List.mem_filter.mp ht'_lkB).2
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb_and
      obtain ⟨hu_t', hside_t'⟩ := hb_and
      obtain ⟨t₀, _, _, hUniqT⟩ := hBdryUniqueTet s' hs'_bdry
      have ht'_uniq : ∀ t'' ∈ K₁.tets, s' ⊆ tetFinset t'' → t'' = t' := by
        intro t'' ht'' hsub''
        exact (hUniqT t'' ht'' hsub'').trans (hUniqT t' ht'_mem hs'_sub).symm
      have hw₀_t' : w₀ ∈ tetFinset t' := hs'_sub (Finset.mem_union_left _ hw₀_e')
      have hv'_t' : v' ∈ tetFinset t' := hs'_sub (Finset.mem_union_left _ hv'_e')
      obtain ⟨k, hk_spec, hk_uniq⟩ :=
        hrs_bij t' ht'_mem hside_t' hu_t' w₀ hw₀_t' hw₀_D hw₀_ne_u v' hv'_t' hv'_notD
      rw [← hs'_eq] at hk_spec hk_uniq
      have he'_erase_s' : s'.erase u = e' := by
        dsimp only [s']
        ext z
        simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨hzu, hze | rfl⟩
          · exact hze
          · exact absurd rfl hzu
        · intro hze
          exact ⟨fun h => hu_not_e' (h ▸ hze), Or.inl hze⟩
      rcases hk_spec with ⟨hsa, hsb⟩ | ⟨hsa, hsb⟩
      · by_cases hk0 : k.val = 0
        · left
          have hs_eq : s' = s_first := by
            simp only [s_first, ← hsa, hk0]
          rw [← he'_erase_s', hs_eq]
        · exfalso
          have hk_pos : 0 < k.val := Nat.pos_of_ne_zero hk0
          let km1 : Fin (rimSegs u b).length := ⟨k.val - 1, by omega⟩
          have hch := (hrs_chain (k.val - 1) (by omega : k.val - 1 + 1 < (rimSegs u b).length)).2
          have hch' : ((rimSegs u b)[km1.val]'km1.isLt).2.2.2 = s' := by
            have hk_idx : ((rimSegs u b)[k.val - 1 + 1]'(by omega)) = (rimSegs u b)[k.val]'k.isLt := by
              congr 1; omega
            rw [hk_idx] at hch
            exact hch.trans hsa
          obtain ⟨_, hcards_m, ht_m, _⟩ := hrs_seg ((rimSegs u b)[km1.val]'km1.isLt) (List.getElem_mem _)
          obtain ⟨t'', ht''_mem, _, _, hor_m, _, _⟩ := ht_m
          rcases hcards_m with ⟨_, hc4, _⟩ | ⟨_, _, hssub_m⟩
          · rw [hch', hs'_bdry.1] at hc4; omega
          · rcases hor_m with hEq_a | hEq_b
            · have ht''_eq : t'' = t' := by
                apply ht'_uniq t'' ht''_mem
                rw [← hEq_a, ← hch']
                exact hssub_m.1
              subst ht''_eq
              have hkm1_eq : km1 = k := hk_uniq km1 (Or.inr ⟨hEq_a, hch'⟩)
              have hval : k.val - 1 = k.val := congrArg Fin.val hkm1_eq
              omega
            · have hc := hTetCard4 t'' ht''_mem
              rw [← hEq_b, hch', hs'_bdry.1] at hc; omega
      · by_cases hkL : k.val + 1 = (rimSegs u b).length
        · right
          have hk_eq : k.val = (rimSegs u b).length - 1 := by omega
          have hs_eq : s' = s_last := by
            simp only [s_last, ← hsb, hk_eq]
          rw [← he'_erase_s', hs_eq]
        · exfalso
          have hk1_lt : k.val + 1 < (rimSegs u b).length := by omega
          let kp1 : Fin (rimSegs u b).length := ⟨k.val + 1, hk1_lt⟩
          have hch : ((rimSegs u b)[kp1.val]'kp1.isLt).2.2.1 = s' :=
            (hrs_chain k.val hk1_lt).2.symm.trans hsb
          obtain ⟨_, hcards_p, ht_p, _⟩ := hrs_seg ((rimSegs u b)[kp1.val]'kp1.isLt) (List.getElem_mem _)
          obtain ⟨t'', ht''_mem, _, _, hor_p, _, _⟩ := ht_p
          rcases hcards_p with ⟨_, _, hssub_p⟩ | ⟨hc4, _, _⟩
          · rcases hor_p with hEq_a | hEq_b
            · have hc := hTetCard4 t'' ht''_mem
              rw [← hEq_a, hch, hs'_bdry.1] at hc; omega
            · have ht''_eq : t'' = t' := by
                apply ht'_uniq t'' ht''_mem
                rw [← hEq_b, ← hch]
                exact hssub_p.1
              subst ht''_eq
              have hkp1_eq : kp1 = k := hk_uniq kp1 (Or.inl ⟨hch, hEq_b⟩)
              have hval : k.val + 1 = k.val := congrArg Fin.val hkp1_eq
              omega
          · rw [hch, hs'_bdry.1] at hc4; omega
    clear hrs_chain hrs_bij hrs_seg hrs_nodup

    have hFiltFirst : E_b.filter (fun e' => w_first ∈ e') = {e_first} := by
      ext e'
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨he'_Eb, hwf⟩
        rcases hEbTouchD e' he'_Eb w_first hwf hw_first_D with h1 | h2
        · exact h1
        · exfalso
          have hsub : ({w_first, w_last} : Finset (Fin K₁.n)) ⊆ e_last := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact h2 ▸ hwf
            · exact hw_last_elast
          have he_last_E := ((hMemEb e_last).mp he_last_Eb).1
          have hc_last := ((hMemE e_last).mp he_last_E).1
          have hc_fl : ({w_first, w_last} : Finset (Fin K₁.n)).card = 2 :=
            Finset.card_pair hw_first_ne_last
          have heq : ({w_first, w_last} : Finset (Fin K₁.n)) = e_last :=
            Finset.eq_of_subset_of_card_le hsub (by rw [hc_last, hc_fl])
          exact hClaimB (heq.symm ▸ he_last_E)
      · rintro rfl
        exact ⟨he_first_Eb, hw_first_efirst⟩

    have hFiltLast : E_b.filter (fun e' => w_last ∈ e') = {e_last} := by
      ext e'
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨he'_Eb, hwl⟩
        rcases hEbTouchD e' he'_Eb w_last hwl hw_last_D with h1 | h2
        · exfalso
          have hsub : ({w_first, w_last} : Finset (Fin K₁.n)) ⊆ e_first := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact hw_first_efirst
            · exact h1 ▸ hwl
          have he_first_E := ((hMemEb e_first).mp he_first_Eb).1
          have hc_first := ((hMemE e_first).mp he_first_E).1
          have hc_fl : ({w_first, w_last} : Finset (Fin K₁.n)).card = 2 :=
            Finset.card_pair hw_first_ne_last
          have heq : ({w_first, w_last} : Finset (Fin K₁.n)) = e_first :=
            Finset.eq_of_subset_of_card_le hsub (by rw [hc_first, hc_fl])
          exact hClaimB (heq.symm ▸ he_first_E)
        · exact h2
      · rintro rfl
        exact ⟨he_last_Eb, hw_last_elast⟩

    have hClaimE : ∀ x ∈ V_b, x ≠ w_first → x ≠ w_last →
        x ∉ DVerts ∧
        (∀ e₂ ∈ E, x ∈ e₂ → e₂ ∈ E_b) ∧
        (E_b.filter (fun e' => x ∈ e')).card = 2 := by
      intro x hx_Vb hx_nf hx_nl
      have hx_V : x ∈ V := (Finset.mem_filter.mp hx_Vb).1
      have hx_notD : x ∉ DVerts := fun hx_D => by
        rcases hClaimA x hx_V hx_D with h1 | h2
        · exact hx_nf h1
        · exact hx_nl h2
      obtain ⟨e₁, he₁_Eb, hx_e₁⟩ := (Finset.mem_filter.mp hx_Vb).2
      obtain ⟨_, t₁, ht₁_lkB, he₁_sub⟩ := (hMemEb e₁).mp he₁_Eb
      have ht₁_mem : t₁ ∈ K₁.tets := (List.mem_filter.mp ht₁_lkB).1
      have hb_and := (List.mem_filter.mp ht₁_lkB).2
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb_and
      obtain ⟨hu_t₁, hside_t₁⟩ := hb_and
      have hx_t₁ : x ∈ tetFinset t₁ := he₁_sub (Finset.mem_union_left _ hx_e₁)
      have hAllE : ∀ e₂ ∈ E, x ∈ e₂ → e₂ ∈ E_b := by
        intro e₂ he₂_E hx_e₂
        obtain ⟨_, _, hf₂_bdry⟩ := (hMemE e₂).mp he₂_E
        obtain ⟨t₂, ht₂_mem, he₂_sub, _⟩ := hBdryUniqueTet (e₂ ∪ {u}) hf₂_bdry
        have hu_t₂ : u ∈ tetFinset t₂ := he₂_sub (Finset.mem_union_right _ (by simp))
        have hx_t₂ : x ∈ tetFinset t₂ := he₂_sub (Finset.mem_union_left _ hx_e₂)
        have hside_t₂ : sideOfTet t₂ = b :=
          (hSideNonDisk t₁ ht₁_mem t₂ ht₂_mem hu_t₁ hu_t₂ x hx_notD hx_t₁ hx_t₂).symm.trans hside_t₁
        have ht₂_lkB : t₂ ∈ lkB := by
          simp only [lkB, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          exact ⟨ht₂_mem, hu_t₂, hside_t₂⟩
        exact (hMemEb e₂).mpr ⟨he₂_E, t₂, ht₂_lkB, he₂_sub⟩
      have hFiltEq : E_b.filter (fun e' => x ∈ e') = E.filter (fun e' => x ∈ e') := by
        ext e'
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨he_b, hx_e⟩ => ⟨((hMemEb e').mp he_b).1, hx_e⟩,
               fun ⟨he_E, hx_e⟩ => ⟨hAllE e' he_E hx_e, hx_e⟩⟩
      exact ⟨hx_notD, hAllE, hFiltEq ▸ hVE_deg2 x hx_V⟩

    have he_last_E : e_last ∈ E := ((hMemEb e_last).mp he_last_Eb).1
    have hc_elast_er : (e_last.erase w_last).card = 1 := by
      rw [Finset.card_erase_of_mem hw_last_elast, ((hMemE e_last).mp he_last_E).1]
    obtain ⟨z₁, hz₁_eq⟩ := Finset.card_eq_one.mp hc_elast_er
    have hz₁_mem_er : z₁ ∈ e_last.erase w_last := by rw [hz₁_eq]; simp
    obtain ⟨hz₁_ne_last, hz₁_elast⟩ := Finset.mem_erase.mp hz₁_mem_er
    have he_last_pair : e_last = {w_last, z₁} := by
      have hins := Finset.insert_erase hw_last_elast
      rw [hz₁_eq] at hins
      exact hins.symm
    have hz₁_ne_first : z₁ ≠ w_first := by
      intro hEq
      subst hEq
      have hfl : ({w_first, w_last} : Finset (Fin K₁.n)) = e_last := by
        rw [he_last_pair, Finset.pair_comm]
      exact hClaimB (hfl ▸ he_last_E)
    have hz₁_Vb : z₁ ∈ V_b := by
      simp only [V_b, V, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨e_last, he_last_E, hz₁_elast⟩, ⟨e_last, he_last_Eb, hz₁_elast⟩⟩

    let ValidPrefix : List (Fin K₁.n) → Prop := fun vs =>
      2 ≤ vs.length ∧
      vs.Nodup ∧
      (∀ v ∈ vs, v ∈ V_b) ∧
      (∀ h0 : 0 < vs.length, vs[0]'h0 = w_last) ∧
      (∀ h1 : 1 < vs.length, vs[1]'h1 = z₁) ∧
      (∀ r : ℕ, ∀ hr : r + 1 < vs.length,
        ({vs[r]'(Nat.lt_of_succ_lt hr), vs[r + 1]'hr} : Finset (Fin K₁.n)) ∈ E_b) ∧
      (∀ m : ℕ, ∀ hm : m + 1 < vs.length, 0 < m →
        vs[m]'(Nat.lt_of_succ_lt hm) ≠ w_first ∧ vs[m]'(Nat.lt_of_succ_lt hm) ≠ w_last)

    have hWalkIter : ∀ k : ℕ, ∃ vs : List (Fin K₁.n),
        ValidPrefix vs ∧
        (∀ hL : vs.length - 1 < vs.length, vs[vs.length - 1]'hL = w_first ∨ k + 2 ≤ vs.length) := by
      intro k
      induction k with
      | zero =>
        refine ⟨[w_last, z₁], ?_, ?_⟩
        · refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [hz₁_ne_last.symm]
          · intro v hv
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl <;> assumption
          · intro _; rfl
          · intro _; rfl
          · intro r hr
            have hr0 : r = 0 := by simp at hr; omega
            subst hr0
            simpa only [List.getElem_cons_zero, List.getElem_cons_succ, ← he_last_pair] using he_last_Eb
          · intro m hm hm_pos
            simp at hm
            omega
        · intro _
          exact Or.inr (by simp)
      | succ k ih =>
        obtain ⟨vs, hVP, hk_or⟩ := ih
        obtain ⟨hL2, hNodup, hInVb, hvs0, hvs1, hEdges, hMid⟩ := hVP
        let L := vs.length
        have hL_pos : L - 1 < L := by omega
        by_cases hHit : vs[L - 1]'hL_pos = w_first
        · exact ⟨vs, ⟨hL2, hNodup, hInVb, hvs0, hvs1, hEdges, hMid⟩, fun _ => Or.inl hHit⟩
        · have hk_len : k + 2 ≤ L := (hk_or hL_pos).resolve_left hHit
          let curr : Fin K₁.n := vs[L - 1]'hL_pos
          let prev : Fin K₁.n := vs[L - 2]'(by omega)
          have hcurr_Vb : curr ∈ V_b := hInVb curr (List.getElem_mem _)
          have hcurr_nf : curr ≠ w_first := hHit
          have hcurr_nl : curr ≠ w_last := by
            intro hEq
            have heq0 : vs[L - 1]'hL_pos = vs[0]'(by omega) := hEq.trans (hvs0 (by omega)).symm
            have hidx := (List.Nodup.getElem_inj_iff hNodup).mp heq0
            omega
          have hdeg_curr : (E_b.filter (fun e' => curr ∈ e')).card = 2 :=
            (hClaimE curr hcurr_Vb hcurr_nf hcurr_nl).2.2
          let e_in : Finset (Fin K₁.n) := {prev, curr}
          have he_in_Eb : e_in ∈ E_b := by
            have he := hEdges (L - 2) (by omega)
            have h2 : vs[(L - 2) + 1]'(by omega) = curr := by dsimp [curr]; congr 1; omega
            rwa [h2] at he
          have he_in_filt : e_in ∈ E_b.filter (fun e' => curr ∈ e') :=
            Finset.mem_filter.mpr ⟨he_in_Eb, by simp [e_in]⟩
          have her_filt_card : ((E_b.filter (fun e' => curr ∈ e')).erase e_in).card = 1 := by
            rw [Finset.card_erase_of_mem he_in_filt, hdeg_curr]
          obtain ⟨e_out, he_out_eq⟩ := Finset.card_eq_one.mp her_filt_card
          have he_out_mem_er : e_out ∈ (E_b.filter (fun e' => curr ∈ e')).erase e_in := by
            rw [he_out_eq]; simp
          obtain ⟨he_out_ne_in, he_out_filt⟩ := Finset.mem_erase.mp he_out_mem_er
          obtain ⟨he_out_Eb, hcurr_eout⟩ := Finset.mem_filter.mp he_out_filt
          have he_out_E : e_out ∈ E := ((hMemEb e_out).mp he_out_Eb).1
          have hc_eout_er : (e_out.erase curr).card = 1 := by
            rw [Finset.card_erase_of_mem hcurr_eout, ((hMemE e_out).mp he_out_E).1]
          obtain ⟨nxt, hnxt_eq⟩ := Finset.card_eq_one.mp hc_eout_er
          have hnxt_mem_er : nxt ∈ e_out.erase curr := by rw [hnxt_eq]; simp
          obtain ⟨hnxt_ne_curr, hnxt_eout⟩ := Finset.mem_erase.mp hnxt_mem_er
          have he_out_pair : e_out = {curr, nxt} := by
            have hins := Finset.insert_erase hcurr_eout
            rw [hnxt_eq] at hins
            exact hins.symm
          have hnxt_Vb : nxt ∈ V_b := by
            simp only [V_b, V, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨⟨e_out, he_out_E, hnxt_eout⟩, ⟨e_out, he_out_Eb, hnxt_eout⟩⟩
          have hnxt_not_vs : nxt ∉ vs := by
            intro hmem
            obtain ⟨j, hj, hnxt_j⟩ := List.mem_iff_getElem.mp hmem
            by_cases hj1 : j = L - 1
            · apply hnxt_ne_curr
              rw [← hnxt_j]
              dsimp only [curr]
              congr 1
            · by_cases hj2 : j = L - 2
              · apply he_out_ne_in
                rw [he_out_pair, ← hnxt_j]
                have hp_eq : vs[j]'hj = prev := by dsimp only [prev]; congr 1
                rw [hp_eq]
                exact Finset.pair_comm curr prev
              · by_cases hj0 : j = 0
                · have hL3 : 3 ≤ L := by omega
                  have hwl_eout : w_last ∈ e_out := by
                    rw [← hvs0 (by omega)]
                    have h0eq : vs[0]'(by omega) = nxt := by rw [← hnxt_j]; congr 1; exact hj0.symm
                    rw [h0eq]
                    exact hnxt_eout
                  have heout_last : e_out = e_last := by
                    have hm : e_out ∈ E_b.filter (fun e' => w_last ∈ e') :=
                      Finset.mem_filter.mpr ⟨he_out_Eb, hwl_eout⟩
                    rw [hFiltLast, Finset.mem_singleton] at hm
                    exact hm
                  rw [he_out_pair, he_last_pair] at heout_last
                  have hcurr_mem : curr ∈ ({w_last, z₁} : Finset (Fin K₁.n)) := by
                    rw [← heout_last]; simp
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hcurr_mem
                  rcases hcurr_mem with hcw | hcz
                  · exact hcurr_nl hcw
                  · have hc1 : vs[L - 1]'hL_pos = vs[1]'(by omega) :=
                      hcz.trans (hvs1 (by omega)).symm
                    have hidx := (List.Nodup.getElem_inj_iff hNodup).mp hc1
                    omega
                · have hj_pos : 0 < j := Nat.pos_of_ne_zero hj0
                  have hj_lt : j < L - 2 := by omega
                  let vj := vs[j]'hj
                  obtain ⟨hvj_nf, hvj_nl⟩ := hMid j (by omega) hj_pos
                  have hvj_Vb : vj ∈ V_b := hInVb vj (List.getElem_mem _)
                  have hdeg_vj : (E_b.filter (fun e' => vj ∈ e')).card = 2 :=
                    (hClaimE vj hvj_Vb hvj_nf hvj_nl).2.2
                  let ep := ({vs[j - 1]'(by omega), vj} : Finset (Fin K₁.n))
                  let en := ({vj, vs[j + 1]'(by omega)} : Finset (Fin K₁.n))
                  have hep_Eb : ep ∈ E_b := by
                    have he := hEdges (j - 1) (by omega)
                    have hv_eq : vs[(j - 1) + 1]'(by omega) = vj := by dsimp [vj]; congr 1; omega
                    rwa [hv_eq] at he
                  have hen_Eb : en ∈ E_b := hEdges j (by omega)
                  have hep_ne_en : ep ≠ en := by
                    intro hEq
                    have hm : vs[j - 1]'(by omega) ∈ en := by rw [← hEq]; simp [ep]
                    simp only [en, Finset.mem_insert, Finset.mem_singleton] at hm
                    rcases hm with h1 | h2
                    · have hidx := (List.Nodup.getElem_inj_iff hNodup).mp h1
                      omega
                    · have hidx := (List.Nodup.getElem_inj_iff hNodup).mp h2
                      omega
                  have hSub2 : ({ep, en} : Finset (Finset (Fin K₁.n))) ⊆
                      E_b.filter (fun e' => vj ∈ e') := by
                    intro e' he'
                    simp only [Finset.mem_insert, Finset.mem_singleton] at he'
                    rcases he' with rfl | rfl
                    · exact Finset.mem_filter.mpr ⟨hep_Eb, by simp [ep]⟩
                    · exact Finset.mem_filter.mpr ⟨hen_Eb, by simp [en]⟩
                  have hFiltVj : ({ep, en} : Finset (Finset (Fin K₁.n))) =
                      E_b.filter (fun e' => vj ∈ e') :=
                    Finset.eq_of_subset_of_card_le hSub2
                      (by rw [hdeg_vj, Finset.card_pair hep_ne_en])
                  have heout_in_vj : e_out ∈ ({ep, en} : Finset (Finset (Fin K₁.n))) := by
                    rw [hFiltVj]
                    have hvj_eout : vj ∈ e_out := by
                      change vs[j]'hj ∈ e_out
                      rw [hnxt_j]
                      exact hnxt_eout
                    exact Finset.mem_filter.mpr ⟨he_out_Eb, hvj_eout⟩
                  simp only [Finset.mem_insert, Finset.mem_singleton] at heout_in_vj
                  rcases heout_in_vj with hEqP | hEqN
                  · have hc_mem : curr ∈ ep := by rw [← hEqP, he_out_pair]; simp
                    simp only [ep, Finset.mem_insert, Finset.mem_singleton] at hc_mem
                    rcases hc_mem with hc_jm1 | hc_vj
                    · have hidx := (List.Nodup.getElem_inj_iff hNodup).mp hc_jm1
                      omega
                    · exact hnxt_ne_curr (hnxt_j.symm.trans hc_vj.symm)
                  · have hc_mem : curr ∈ en := by rw [← hEqN, he_out_pair]; simp
                    simp only [en, Finset.mem_insert, Finset.mem_singleton] at hc_mem
                    rcases hc_mem with hc_vj | hc_jp1
                    · exact hnxt_ne_curr (hnxt_j.symm.trans hc_vj.symm)
                    · have hidx := (List.Nodup.getElem_inj_iff hNodup).mp hc_jp1
                      omega
          let vs' := vs ++ [nxt]
          refine ⟨vs', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
          · simp [vs']; omega
          · rw [List.nodup_append]
            refine ⟨hNodup, List.nodup_singleton nxt, ?_⟩
            intro a ha b' hb' hEq
            rw [List.mem_singleton] at hb'
            subst hb' hEq
            exact hnxt_not_vs ha
          · intro v hv
            rcases List.mem_append.mp hv with hv1 | hv2
            · exact hInVb v hv1
            · rw [List.mem_singleton] at hv2; subst hv2; exact hnxt_Vb
          · intro h0'
            dsimp only [vs']
            rw [List.getElem_append_left (by omega : 0 < L)]
            exact hvs0 (by omega)
          · intro h1'
            dsimp only [vs']
            rw [List.getElem_append_left (by omega : 1 < L)]
            exact hvs1 (by omega)
          · intro r hr
            have hr_len : r + 1 < L + 1 := by simpa [vs'] using hr
            by_cases hr_lt : r + 1 < L
            · dsimp only [vs']
              rw [List.getElem_append_left (by omega : r < L),
                  List.getElem_append_left hr_lt]
              exact hEdges r hr_lt
            · have hr_eq : r = L - 1 := by omega
              dsimp only [vs']
              rw [List.getElem_append_left (by omega : r < L),
                  List.getElem_append_right (by omega : L ≤ r + 1)]
              have h1 : vs[r]'(by omega) = curr := by dsimp [curr]; congr 1
              have h2 : ([nxt] : List (Fin K₁.n))[(r + 1) - L]'(by simp; omega) = nxt := by
                have hzero : (r + 1) - L = 0 := by omega
                simp [hzero]
              rw [h1, h2, ← he_out_pair]
              exact he_out_Eb
          · intro m hm hm_pos
            have hm_len : m + 1 < L + 1 := by simpa [vs'] using hm
            dsimp only [vs']
            rw [List.getElem_append_left (by omega : m < L)]
            by_cases hm_lt : m + 1 < L
            · exact hMid m hm_lt hm_pos
            · have hm_eq : m = L - 1 := by omega
              have hv_eq : vs[m]'(by omega) = curr := by dsimp [curr]; congr 1
              rw [hv_eq]
              exact ⟨hcurr_nf, hcurr_nl⟩
          · intro _
            right
            simp [vs']
            omega

    obtain ⟨vs, hVP, hEndOr⟩ := hWalkIter V_b.card
    obtain ⟨hL2, hNodup, hInVb, hvs0, hvs1, hEdges, hMid⟩ := hVP
    let L := vs.length
    have hvs_le_Vb : L ≤ V_b.card := by
      have hsub : vs.toFinset ⊆ V_b := by
        intro v hv
        exact hInVb v (List.mem_toFinset.mp hv)
      calc L = vs.toFinset.card := (List.toFinset_card_of_nodup hNodup).symm
        _ ≤ V_b.card := Finset.card_le_card hsub
    have hvs_last : vs[L - 1]'(by omega) = w_first := by
      rcases hEndOr (by omega) with hhit | hbig
      · exact hhit
      · omega
    have hL3 : 3 ≤ L := by
      by_contra hlt3
      have hL_eq2 : L = 2 := by omega
      have h1_eq : vs[1]'(by omega) = vs[L - 1]'(by omega) := by congr 1; omega
      have : z₁ = w_first := (hvs1 (by omega)).symm.trans (h1_eq.trans hvs_last)
      exact hz₁_ne_first this

    have hSat : ∀ (j : ℕ) (hj : j < L), ∀ e' ∈ E_b, vs[j]'hj ∈ e' →
        ∃ r : ℕ, ∃ hr : r + 1 < L,
          e' = ({vs[r]'(Nat.lt_of_succ_lt hr), vs[r + 1]'hr} : Finset (Fin K₁.n)) := by
      intro j hj e' he'_Eb hvj_e'
      by_cases hj0 : j = 0
      · subst hj0
        rw [hvs0 hj] at hvj_e'
        have hm : e' ∈ E_b.filter (fun q => w_last ∈ q) := Finset.mem_filter.mpr ⟨he'_Eb, hvj_e'⟩
        rw [hFiltLast, Finset.mem_singleton] at hm
        refine ⟨0, by omega, ?_⟩
        rw [hm, he_last_pair, hvs0 (by omega), hvs1 (by omega)]
      · by_cases hjL : j = L - 1
        · have hwf_e' : w_first ∈ e' := by
            rw [← hvs_last]
            have hjeq : vs[L - 1]'(by omega) = vs[j]'hj := by congr 1; exact hjL.symm
            rwa [hjeq]
          have hm : e' ∈ E_b.filter (fun q => w_first ∈ q) := Finset.mem_filter.mpr ⟨he'_Eb, hwf_e'⟩
          rw [hFiltFirst, Finset.mem_singleton] at hm
          have he_end_Eb : ({vs[L - 2]'(by omega), vs[L - 1]'(by omega)} : Finset (Fin K₁.n)) ∈ E_b := by
            have he := hEdges (L - 2) (by omega)
            have h2 : vs[(L - 2) + 1]'(by omega) = vs[L - 1]'(by omega) := by congr 1; omega
            rwa [h2] at he
          have he_end_eq : ({vs[L - 2]'(by omega), vs[L - 1]'(by omega)} : Finset (Fin K₁.n)) = e_first := by
            have hm2 : ({vs[L - 2]'(by omega), vs[L - 1]'(by omega)} : Finset (Fin K₁.n)) ∈
                E_b.filter (fun q => w_first ∈ q) :=
              Finset.mem_filter.mpr ⟨he_end_Eb, by rw [← hvs_last]; simp⟩
            rw [hFiltFirst, Finset.mem_singleton] at hm2
            exact hm2
          refine ⟨L - 2, by omega, ?_⟩
          have h2 : vs[(L - 2) + 1]'(by omega) = vs[L - 1]'(by omega) := by congr 1; omega
          rw [h2, he_end_eq, hm]
        · have hj_pos : 0 < j := Nat.pos_of_ne_zero hj0
          have hj_lt1 : j + 1 < L := by omega
          let vj := vs[j]'hj
          obtain ⟨hvj_nf, hvj_nl⟩ := hMid j hj_lt1 hj_pos
          have hvj_Vb : vj ∈ V_b := hInVb vj (List.getElem_mem _)
          have hdeg_vj : (E_b.filter (fun q => vj ∈ q)).card = 2 :=
            (hClaimE vj hvj_Vb hvj_nf hvj_nl).2.2
          let ep := ({vs[j - 1]'(by omega), vj} : Finset (Fin K₁.n))
          let en := ({vj, vs[j + 1]'hj_lt1} : Finset (Fin K₁.n))
          have hep_Eb : ep ∈ E_b := by
            have he := hEdges (j - 1) (by omega)
            have hv_eq : vs[(j - 1) + 1]'(by omega) = vj := by dsimp [vj]; congr 1; omega
            rwa [hv_eq] at he
          have hen_Eb : en ∈ E_b := hEdges j hj_lt1
          have hep_ne_en : ep ≠ en := by
            intro hEq
            have hm : vs[j - 1]'(by omega) ∈ en := by rw [← hEq]; simp [ep]
            simp only [en, Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h1 | h2
            · have hidx := (List.Nodup.getElem_inj_iff hNodup).mp h1; omega
            · have hidx := (List.Nodup.getElem_inj_iff hNodup).mp h2; omega
          have hSub2 : ({ep, en} : Finset (Finset (Fin K₁.n))) ⊆
              E_b.filter (fun q => vj ∈ q) := by
            intro q hq
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hep_Eb, by simp [ep]⟩
            · exact Finset.mem_filter.mpr ⟨hen_Eb, by simp [en]⟩
          have hFiltVj : ({ep, en} : Finset (Finset (Fin K₁.n))) =
              E_b.filter (fun q => vj ∈ q) :=
            Finset.eq_of_subset_of_card_le hSub2
              (by rw [hdeg_vj, Finset.card_pair hep_ne_en])
          have he'_in : e' ∈ ({ep, en} : Finset (Finset (Fin K₁.n))) := by
            rw [hFiltVj]
            exact Finset.mem_filter.mpr ⟨he'_Eb, hvj_e'⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at he'_in
          rcases he'_in with rfl | rfl
          · refine ⟨j - 1, by omega, ?_⟩
            have hv_eq : vs[(j - 1) + 1]'(by omega) = vj := by dsimp [vj]; congr 1; omega
            rw [hv_eq]
          · exact ⟨j, hj_lt1, rfl⟩

    let R_E : Fin K₁.n → Fin K₁.n → Prop := fun a c => ∃ e' ∈ E, a ∈ e' ∧ c ∈ e'
    let P_out : Fin K₁.n → Prop := fun z => z ∈ V_b ∧ z ∉ vs
    have hw_last_in_vs : w_last ∈ vs := by
      rw [← hvs0 (by omega)]
      exact List.getElem_mem _
    have hw_first_in_vs : w_first ∈ vs := by
      rw [← hvs_last]
      exact List.getElem_mem _
    have hFwd : ∀ {a c : Fin K₁.n}, P_out a → R_E a c → P_out c := by
      rintro a c ⟨ha_Vb, ha_not_vs⟩ ⟨e', he'_E, ha_e', hc_e'⟩
      have ha_nf : a ≠ w_first := fun h => ha_not_vs (h ▸ hw_first_in_vs)
      have ha_nl : a ≠ w_last := fun h => ha_not_vs (h ▸ hw_last_in_vs)
      have he'_Eb : e' ∈ E_b := (hClaimE a ha_Vb ha_nf ha_nl).2.1 e' he'_E ha_e'
      have hc_Vb : c ∈ V_b := by
        simp only [V_b, V, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨e', he'_E, hc_e'⟩, ⟨e', he'_Eb, hc_e'⟩⟩
      refine ⟨hc_Vb, ?_⟩
      intro hc_vs
      obtain ⟨j, hj, hcj⟩ := List.mem_iff_getElem.mp hc_vs
      obtain ⟨r, hr, he'_eq⟩ := hSat j hj e' he'_Eb (hcj ▸ hc_e')
      rw [he'_eq] at ha_e'
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_e'
      rcases ha_e' with rfl | rfl <;> exact ha_not_vs (List.getElem_mem _)

    have hVbSubVs : ∀ x ∈ V_b, x ∈ vs := by
      intro x hx_Vb
      have hx_V : x ∈ V := (Finset.mem_filter.mp hx_Vb).1
      have hwl_V : w_last ∈ V := (Finset.mem_filter.mp hw_last_Vb).1
      have hPath : Relation.ReflTransGen R_E x w_last := hVE_conn x hx_V w_last hwl_V
      have hNotP : ¬ P_out x := by
        refine @Relation.ReflTransGen.head_induction_on _ R_E w_last
          (fun q _ => ¬ P_out q) x hPath ?_ ?_
        · intro hp_w
          exact hp_w.2 hw_last_in_vs
        · intro a c hRac _ ih_c hp_a
          exact ih_c (hFwd hp_a hRac)
      by_contra hx_not
      exact hNotP ⟨hx_Vb, hx_not⟩

    refine ⟨vs, fun hne => ?_⟩
    refine ⟨hL3, hNodup, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv
      have hv_V : v ∈ V := (Finset.mem_filter.mp (hInVb v hv)).1
      simp only [V, Finset.mem_filter, Finset.mem_univ, true_and] at hv_V
      obtain ⟨e', he'_E, hv_e'⟩ := hv_V
      intro hvu
      exact ((hMemE e').mp he'_E).2.1 (hvu ▸ hv_e')
    · intro h0
      rw [hvs0 h0]
      exact hw_last_D
    · intro hL_lt
      rw [hvs_last]
      exact hw_first_D
    · intro m hm hm_pos
      obtain ⟨hm_nf, hm_nl⟩ := hMid m hm hm_pos
      exact (hClaimE _ (hInVb _ (List.getElem_mem _)) hm_nf hm_nl).1
    · intro h1
      refine ⟨?_, ?_⟩
      · rw [hvs0 (by omega), hvs1 h1]
        have hins := Finset.insert_erase hu_s_last
        dsimp only [e_last] at he_last_pair
        rw [he_last_pair] at hins
        exact hins
      · have he_end_Eb : ({vs[L - 2]'(by omega), vs[L - 1]'(by omega)} : Finset (Fin K₁.n)) ∈ E_b := by
          have he := hEdges (L - 2) (by omega)
          have h2 : vs[(L - 2) + 1]'(by omega) = vs[L - 1]'(by omega) := by congr 1; omega
          rwa [h2] at he
        have he_end_eq : ({vs[L - 2]'(by omega), vs[L - 1]'(by omega)} : Finset (Fin K₁.n)) = e_first := by
          have hm2 : ({vs[L - 2]'(by omega), vs[L - 1]'(by omega)} : Finset (Fin K₁.n)) ∈
              E_b.filter (fun q => w_first ∈ q) :=
            Finset.mem_filter.mpr ⟨he_end_Eb, by rw [← hvs_last]; simp⟩
          rw [hFiltFirst, Finset.mem_singleton] at hm2
          exact hm2
        have hins := Finset.insert_erase hu_s_first
        dsimp only [e_first] at he_end_eq
        rw [← he_end_eq] at hins
        exact hins
    · intro r hr
      have he_r_Eb : ({vs[r]'(by omega), vs[r + 1]'hr} : Finset (Fin K₁.n)) ∈ E_b := hEdges r hr
      obtain ⟨he_r_E, t, ht_lkB, ht_sub⟩ := (hMemEb _).mp he_r_Eb
      obtain ⟨_, _, hf_bdry⟩ := (hMemE _).mp he_r_E
      have hFr_eq : ({u, vs[r]'(by omega), vs[r + 1]'hr} : Finset (Fin K₁.n)) =
          ({vs[r]'(by omega), vs[r + 1]'hr} : Finset (Fin K₁.n)) ∪ {u} := by
        ext z
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
        constructor
        · rintro (rfl | rfl | rfl) <;> simp
        · rintro ((rfl | rfl) | rfl) <;> simp
      have ht_mem : t ∈ K₁.tets := (List.mem_filter.mp ht_lkB).1
      have hb_and := (List.mem_filter.mp ht_lkB).2
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb_and
      rw [hFr_eq]
      exact ⟨hf_bdry, t, ht_mem, hb_and.2, ht_sub⟩
    · intro f t ht_mem hf_bdry hu_f hf_sub hside_t
      obtain ⟨he_E, he_u⟩ := hEraseMemE f hf_bdry hu_f
      have ht_lkB : t ∈ lkB := by
        simp only [lkB, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        exact ⟨ht_mem, hf_sub hu_f, hside_t⟩
      have he_Eb : f.erase u ∈ E_b := (hMemEb _).mpr ⟨he_E, t, ht_lkB, he_u.symm ▸ hf_sub⟩
      have hc_pos : 0 < (f.erase u).card := by rw [((hMemE _).mp he_E).1]; omega
      obtain ⟨v₀, hv₀_er⟩ := Finset.card_pos.mp hc_pos
      have hv₀_Vb : v₀ ∈ V_b := by
        simp only [V_b, V, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨f.erase u, he_E, hv₀_er⟩, ⟨f.erase u, he_Eb, hv₀_er⟩⟩
      obtain ⟨j, hj, hv₀_j⟩ := List.mem_iff_getElem.mp (hVbSubVs v₀ hv₀_Vb)
      obtain ⟨r, hr, her_eq⟩ := hSat j hj (f.erase u) he_Eb (hv₀_j ▸ hv₀_er)
      refine ⟨r, hr, ?_⟩
      have hins := Finset.insert_erase hu_f
      rw [her_eq] at hins
      exact hins.symm

  
  have hs3 : ∀ u ∈ DVerts, ∀ b : Bool, ∀ vs : List (Fin K₁.n),
      (rcfb_buildResFlags K₁ DVerts sideOfTet u b).Nodup →
      (max (|(qPos u).1|) (|(qPos u).2|) = 1 →
        ∀ hne : 0 < (rimSegs u b).length,
          RCFB_ValidBdryArcWalk K₁ DVerts sideOfTet
            ((rimSegs u b)[0]'hne).2.2.1
            ((rimSegs u b)[(rimSegs u b).length - 1]'(Nat.sub_lt hne Nat.zero_lt_one)).2.2.2
            u b vs) →
      let items := rcfb_buildResFlags K₁ DVerts sideOfTet u b
      let bdryChain := @ite _ (max (|(qPos u).1|) (|(qPos u).2|) = 1)
        (Classical.propDecidable _) (rcfb_buildBdryChain u vs) []
      let rimPairs := (rimSegs u b).map (fun s => (s.2.2.1, s.2.2.2))
      let fullBdry := rimPairs ++ bdryChain
      let R_car : Set (Fin K₁.n → ℝ) := ⋃ r ∈ items, flagTriHull r.2.2.2
      3 ≤ fullBdry.length ∧
      ((fullBdry.map (fun e => simpBarycenter K₁.n e.1)).Nodup) ∧
      (∀ k : Fin fullBdry.length,
        (fullBdry[k.val]'k.isLt).1 ≠ (fullBdry[k.val]'k.isLt).2 ∧
        (fullBdry[k.val]'k.isLt).2 =
          (fullBdry[(k.val + 1) % fullBdry.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))).1) ∧
      (max (|(qPos u).1|) (|(qPos u).2|) < 1 → bdryChain = []) ∧
      (max (|(qPos u).1|) (|(qPos u).2|) = 1 → 2 ≤ bdryChain.length) ∧
      (∀ k : Fin fullBdry.length,
        let e := fullBdry[k.val]'k.isLt
        ∃! idx : Fin items.length,
          flagHasUndirEdge ((items[idx.val]'idx.isLt).2.2.2)
            (simpBarycenter K₁.n e.1) (simpBarycenter K₁.n e.2)) ∧
      (∀ idx : Fin items.length, ∀ x y : Fin K₁.n → ℝ,
        x ≠ y →
        flagHasUndirEdge ((items[idx.val]'idx.isLt).2.2.2) x y →
        (¬ ∃ k : Fin fullBdry.length,
          let e := fullBdry[k.val]'k.isLt
          ({x, y} : Set (Fin K₁.n → ℝ)) = {simpBarycenter K₁.n e.1, simpBarycenter K₁.n e.2}) →
        ∃! idx₂ : Fin items.length,
          idx₂ ≠ idx ∧ flagHasUndirEdge ((items[idx₂.val]'idx₂.isLt).2.2.2) x y) ∧
      (∀ z ∈ R_car,
        z ∈ K₁.bdryCarrier ↔
          ∃ e ∈ bdryChain, z ∈ segment ℝ (simpBarycenter K₁.n e.1) (simpBarycenter K₁.n e.2)) := by
    clear hs1 hs2
    intro u hu b vs hItemsNodup hArcWalk
    have hFace12 := hConf.2.2.2.2.2.2.2.2.2.1
    have hSqTri := hConf.2.2.2.2.2.2.2.2.2.2.2.1
    have hDVertsIff := hConf.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hBdryVertIff := hConf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    clear hConf

    have hBaryMemSimplex : ∀ (s F : Finset (Fin K₁.n)), s.Nonempty → s ⊆ F →
        simpBarycenter K₁.n s ∈ simplexCarrier K₁.n F := by
      intro s F hs hsub
      refine ⟨hBaryNonneg s, hBarySum s hs, ?_⟩
      intro i hi_not
      have hi_s : i ∉ s := fun h => hi_not (hsub h)
      simp [simpBarycenter, hi_s]
    have hSimplexConvex : ∀ (F : Finset (Fin K₁.n)), Convex ℝ (simplexCarrier K₁.n F) := by
      intro F w₁ hw₁ w₂ hw₂ a₁ a₂ ha₁ ha₂ hsum
      refine ⟨?_, ?_, ?_⟩
      · intro i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg ha₁ (hw₁.1 i)) (mul_nonneg ha₂ (hw₂.1 i))
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hw₁.2.1, hw₂.2.1]
        linarith
      · intro i hi
        simp [hw₁.2.2 i hi, hw₂.2.2 i hi]

    have hFlatPairLen : ∀ {α β : Type} (f_p g_p : α → β) (L : List α),
        (L.flatMap (fun m => [f_p m, g_p m])).length = 2 * L.length := by
      intro α β f_p g_p L
      induction L with
      | nil => simp
      | cons _ tl ih => simp [ih]; omega

    have hFlatPairGet : ∀ {α β : Type} (f_p g_p : α → β) (L : List α) (k : ℕ) (hk : k < L.length),
        (L.flatMap (fun m => [f_p m, g_p m]))[2 * k]'(by rw [hFlatPairLen]; omega) = f_p (L[k]'hk) ∧
        (L.flatMap (fun m => [f_p m, g_p m]))[2 * k + 1]'(by rw [hFlatPairLen]; omega) = g_p (L[k]'hk) := by
      intro α β f_p g_p L
      induction L with
      | nil => intro k hk; simp at hk
      | cons a tl ih =>
        intro k hk
        cases k with
        | zero => simp
        | succ k' =>
          have hk' : k' < tl.length := by simp at hk; omega
          obtain ⟨ih0, ih1⟩ := ih k' hk'
          simp only [List.flatMap_cons, List.cons_append, List.nil_append]
          have hidx0 : 2 * (k' + 1) = (2 * k') + 1 + 1 := by omega
          have hidx1 : 2 * (k' + 1) + 1 = (2 * k' + 1) + 1 + 1 := by omega
          exact ⟨by simpa [hidx0] using ih0, by simpa [hidx1] using ih1⟩

    have hMaxLe1 : max (|(qPos u).1|) (|(qPos u).2|) ≤ 1 := by
      obtain ⟨τ, hτ, hu_τ⟩ := (hDVertsIff u).mp hu
      have hq_in_verts : qPos u ∈ ({qPos τ.1, qPos τ.2.1, qPos τ.2.2} : Set (ℝ × ℝ)) := by
        simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu_τ
        rcases hu_τ with rfl | rfl | rfl <;> simp
      have hq_in_hull : qPos u ∈ triHull2D (qPos τ.1, qPos τ.2.1, qPos τ.2.2) :=
        subset_convexHull ℝ _ hq_in_verts
      have hq_sq : qPos u ∈ closedSquare2 1 := by
        rw [hSqTri.2.2]
        exact ⟨(qPos τ.1, qPos τ.2.1, qPos τ.2.2),
          List.mem_map.mpr ⟨τ, hτ, rfl⟩, hq_in_hull⟩
      exact max_le hq_sq.1 hq_sq.2

    have hSideNonDisk := (hSide.2.2 u hu b).2.2.1
    clear hSide
    have hWallU := hWall u hu b
    clear hWall
    have hWallHull := hWallU.1
    have hWallFlag := hWallU.2.2.2.2.2.1
    have hRimBlock := hWallU.2.2.2.2.2.2.2.2.2.2
    clear hWallU hSqTri hDVertsIff
    have hrs_ne := hRimBlock.1
    have hGammaEq := hRimBlock.2.1
    have hrs_chain := hRimBlock.2.2.2.2.1
    have hrs_int := hRimBlock.2.2.2.2.2.1
    have hrs_bdry := hRimBlock.2.2.2.2.2.2.1
    have hrs_bij := hRimBlock.2.2.2.2.2.2.2.1
    have hrs_seg := hRimBlock.2.2.2.2.2.2.2.2
    clear hRimBlock
    have hne_rs : 0 < (rimSegs u b).length := List.length_pos_of_ne_nil hrs_ne

    have hPsiPosU : ∀ y ∈ dualWall3D qPos dTris u b, 0 < Ψ_wall u b y u := by
      intro y hy
      rw [hWallHull] at hy
      obtain ⟨F, hF, hyF⟩ := Set.mem_iUnion₂.mp hy
      obtain ⟨_, v, s₂, t₁, _, _, _, _, huv_sub, hs₂_sub, hImgSub⟩ := hWallFlag F hF
      have hzy_hull : Ψ_wall u b y ∈ convexHull ℝ
          ({simpBarycenter K₁.n {u, v}, simpBarycenter K₁.n s₂,
            simpBarycenter K₁.n (tetFinset t₁)} : Set (Fin K₁.n → ℝ)) :=
        hImgSub ⟨y, hyF, rfl⟩
      let S_pos : Set (Fin K₁.n → ℝ) := {z | 0 < z u}
      have hConvPos : Convex ℝ S_pos := by
        intro z₁ hz₁ z₂ hz₂ a₁ a₂ ha₁ ha₂ hsum
        simp only [S_pos, Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hz₁ hz₂ ⊢
        rcases eq_or_lt_of_le ha₁ with rfl | ha₁_pos
        · have ha₂_pos : 0 < a₂ := by linarith
          nlinarith
        · have h2 : 0 ≤ a₂ * z₂ u := mul_nonneg ha₂ (le_of_lt hz₂)
          nlinarith
      have hu_s2 : u ∈ s₂ := huv_sub.1 (by simp)
      have hu_t1 : u ∈ tetFinset t₁ := hs₂_sub.1 hu_s2
      have hSubPos : ({simpBarycenter K₁.n {u, v}, simpBarycenter K₁.n s₂,
          simpBarycenter K₁.n (tetFinset t₁)} : Set (Fin K₁.n → ℝ)) ⊆ S_pos := by
        rintro q (rfl | rfl | rfl)
        · exact (hBaryPos {u, v} ⟨u, by simp⟩ u).mpr (by simp)
        · exact (hBaryPos s₂ ⟨u, hu_s2⟩ u).mpr hu_s2
        · exact (hBaryPos (tetFinset t₁) ⟨u, hu_t1⟩ u).mpr hu_t1
      exact convexHull_min hSubPos hConvPos hzy_hull

    let lkB := K₁.tets.filter (fun t => decide (u ∈ tetFinset t) && (sideOfTet t == b))
    let rimPairs := (rimSegs u b).map (fun s => (s.2.2.1, s.2.2.2))

    have hRimSegSpec : ∀ seg ∈ rimSegs u b,
        ∃ t₁ ∈ lkB, ∃ v ∈ tetFinset t₁, v ∈ DVerts ∧ v ≠ u ∧
          ∃ w ∈ tetFinset t₁, w ∉ DVerts ∧ w ≠ u ∧ w ≠ v ∧
            ((seg.2.2.1 = {u, v, w} ∧ seg.2.2.2 = tetFinset t₁) ∨
             (seg.2.2.1 = tetFinset t₁ ∧ seg.2.2.2 = {u, v, w})) := by
      intro seg hseg
      obtain ⟨_, hcards, ht₁_ex, hinterp⟩ := hrs_seg seg hseg
      obtain ⟨t₁, ht₁_mem, hside_t₁, hu_t₁, hor_tet, ⟨w, hw_inter, hw_notD⟩,
        ⟨v, hv_inter, hv_D, hvu⟩⟩ := ht₁_ex
      have ht₁_lkB : t₁ ∈ lkB := by
        simp only [lkB, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        exact ⟨ht₁_mem, hu_t₁, hside_t₁⟩
      let z_b : ℝ := if b then 1 else -1
      have hzb_cond : if b then 0 ≤ z_b ∧ z_b ≤ 1 else -1 ≤ z_b ∧ z_b ≤ 0 := by
        dsimp only [z_b]; cases b <;> norm_num
      have hy0_wall : BraidClosure.mkR3 seg.1.1 seg.1.2 z_b ∈ dualWall3D qPos dTris u b := by
        refine ⟨?_, hzb_cond⟩
        have hp0 : ((BraidClosure.mkR3 seg.1.1 seg.1.2 z_b) 0,
            (BraidClosure.mkR3 seg.1.1 seg.1.2 z_b) 1) = seg.1 := rfl
        rw [hp0, hGammaEq]
        exact Set.mem_iUnion₂.mpr ⟨seg, hseg, left_mem_segment ℝ seg.1 seg.2.1⟩
      have hy1_wall : BraidClosure.mkR3 seg.2.1.1 seg.2.1.2 z_b ∈ dualWall3D qPos dTris u b := by
        refine ⟨?_, hzb_cond⟩
        have hp1 : ((BraidClosure.mkR3 seg.2.1.1 seg.2.1.2 z_b) 0,
            (BraidClosure.mkR3 seg.2.1.1 seg.2.1.2 z_b) 1) = seg.2.1 := rfl
        rw [hp1, hGammaEq]
        exact Set.mem_iUnion₂.mpr ⟨seg, hseg, right_mem_segment ℝ seg.1 seg.2.1⟩
      have hu_sa : u ∈ seg.2.2.1 := by
        have hp0 := hPsiPosU _ hy0_wall
        have hev0 := hinterp 0 ⟨le_rfl, zero_le_one⟩
        simp only [sub_zero, one_smul, zero_smul, add_zero] at hev0
        rw [hev0] at hp0
        have hsa_ne : seg.2.2.1.Nonempty := by
          rcases hcards with ⟨hc, _, _⟩ | ⟨hc, _, _⟩ <;> exact Finset.card_pos.mp (by omega)
        exact (hBaryPos seg.2.2.1 hsa_ne u).mp hp0
      have hu_sb : u ∈ seg.2.2.2 := by
        have hp1 := hPsiPosU _ hy1_wall
        have hev1 := hinterp 1 ⟨zero_le_one, le_rfl⟩
        simp only [sub_self, zero_smul, one_smul, zero_add] at hev1
        rw [hev1] at hp1
        have hsb_ne : seg.2.2.2.Nonempty := by
          rcases hcards with ⟨_, hc, _⟩ | ⟨_, hc, _⟩ <;> exact Finset.card_pos.mp (by omega)
        exact (hBaryPos seg.2.2.2 hsb_ne u).mp hp1
      have hwu : w ≠ u := fun h => hw_notD (h ▸ hu)
      have hwv : w ≠ v := fun h => hw_notD (h ▸ hv_D)
      have hcard_uvw : ({u, v, w} : Finset (Fin K₁.n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hvu.symm, hwu.symm]),
            Finset.card_insert_of_notMem (by simp [hwv.symm]), Finset.card_singleton]
      have hsub_inter : ({u, v, w} : Finset (Fin K₁.n)) ⊆ seg.2.2.1 ∩ seg.2.2.2 := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hu_sa, hu_sb⟩
        · exact hv_inter
        · exact hw_inter
      rcases hcards with ⟨hc3, hc4, hssub⟩ | ⟨hc4, hc3, hssub⟩
      · have hsa_eq : seg.2.2.1 = {u, v, w} := by
          have hsub_a : ({u, v, w} : Finset (Fin K₁.n)) ⊆ seg.2.2.1 :=
            hsub_inter.trans Finset.inter_subset_left
          exact (Finset.eq_of_subset_of_card_le hsub_a (by rw [hc3, hcard_uvw])).symm
        have hsb_eq : seg.2.2.2 = tetFinset t₁ := by
          rcases hor_tet with hEq | hEq
          · exfalso; have hc := hTetCard4 t₁ ht₁_mem; rw [← hEq, hc3] at hc; omega
          · exact hEq
        have hv_t1 : v ∈ tetFinset t₁ := by rw [← hsb_eq]; exact (Finset.mem_inter.mp hv_inter).2
        have hw_t1 : w ∈ tetFinset t₁ := by rw [← hsb_eq]; exact (Finset.mem_inter.mp hw_inter).2
        exact ⟨t₁, ht₁_lkB, v, hv_t1, hv_D, hvu, w, hw_t1, hw_notD, hwu, hwv, Or.inl ⟨hsa_eq, hsb_eq⟩⟩
      · have hsb_eq : seg.2.2.2 = {u, v, w} := by
          have hsub_b : ({u, v, w} : Finset (Fin K₁.n)) ⊆ seg.2.2.2 :=
            hsub_inter.trans Finset.inter_subset_right
          exact (Finset.eq_of_subset_of_card_le hsub_b (by rw [hc3, hcard_uvw])).symm
        have hsa_eq : seg.2.2.1 = tetFinset t₁ := by
          rcases hor_tet with hEq | hEq
          · exact hEq
          · exfalso; have hc := hTetCard4 t₁ ht₁_mem; rw [← hEq, hc3] at hc; omega
        have hv_t1 : v ∈ tetFinset t₁ := by rw [← hsa_eq]; exact (Finset.mem_inter.mp hv_inter).1
        have hw_t1 : w ∈ tetFinset t₁ := by rw [← hsa_eq]; exact (Finset.mem_inter.mp hw_inter).1
        exact ⟨t₁, ht₁_lkB, v, hv_t1, hv_D, hvu, w, hw_t1, hw_notD, hwu, hwv, Or.inr ⟨hsa_eq, hsb_eq⟩⟩
    clear hWallHull hWallFlag hGammaEq hPsiPosU

    let items := rcfb_buildResFlags K₁ DVerts sideOfTet u b
    have hItemsEq : items = lkB.flatMap (fun t₁ =>
        ((List.finRange K₁.n).filter (fun w =>
          decide (w ∈ tetFinset t₁ ∧ w ≠ u ∧ w ∉ DVerts))).flatMap (fun w =>
          ((List.finRange K₁.n).filter (fun x =>
            decide (x ∈ tetFinset t₁ ∧ x ≠ u ∧ x ≠ w))).map (fun x =>
            let s₂ : Finset (Fin K₁.n) := {u, w, x}
            let b₁ := simpBarycenter K₁.n {u, w}
            let b₂ := simpBarycenter K₁.n s₂
            let b₃ := simpBarycenter K₁.n (tetFinset t₁)
            (w, s₂, t₁, rcfb_orientFlagTri K₁ u b₁ b₂ b₃)))) := by
      dsimp only [items, rcfb_buildResFlags, lkB]
      rw [ite_eq_left_iff.mpr (fun h => absurd hu h)]

    have hMemItems : ∀ r : ResFlagItem K₁, r ∈ items ↔
        ∃ t₁ ∈ lkB, ∃ w ∈ tetFinset t₁, w ≠ u ∧ w ∉ DVerts ∧
          ∃ x ∈ tetFinset t₁, x ≠ u ∧ x ≠ w ∧
            r = (w, {u, w, x}, t₁,
              rcfb_orientFlagTri K₁ u
                (simpBarycenter K₁.n {u, w})
                (simpBarycenter K₁.n {u, w, x})
                (simpBarycenter K₁.n (tetFinset t₁))) := by
      intro r
      rw [hItemsEq]
      simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq, List.mem_map]
      constructor
      · rintro ⟨t₁, ht₁, w, ⟨hw_t, hwu, hwD⟩, x, ⟨hx_t, hxu, hxw⟩, rfl⟩
        exact ⟨t₁, ht₁, w, hw_t, hwu, hwD, x, hx_t, hxu, hxw, rfl⟩
      · rintro ⟨t₁, ht₁, w, hw_t, hwu, hwD, x, hx_t, hxu, hxw, rfl⟩
        exact ⟨t₁, ht₁, w, ⟨hw_t, hwu, hwD⟩, x, ⟨hx_t, hxu, hxw⟩, rfl⟩
    clear hItemsEq

    have hItemEqOfParts : ∀ r₁ ∈ items, ∀ r₂ ∈ items,
        r₁.1 = r₂.1 → r₁.2.1 = r₂.2.1 → r₁.2.2.1 = r₂.2.2.1 → r₁ = r₂ := by
      intro r₁ hr₁ r₂ hr₂ hw hs ht
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hr₁_form⟩ := (hMemItems r₁).mp hr₁
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hr₂_form⟩ := (hMemItems r₂).mp hr₂
      have hr₁_1 := congrArg Prod.fst hr₁_form
      have hr₁_2 := congrArg (fun p : ResFlagItem K₁ => p.2.1) hr₁_form
      have hr₁_3 := congrArg (fun p : ResFlagItem K₁ => p.2.2.1) hr₁_form
      have hr₁_4 := congrArg (fun p : ResFlagItem K₁ => p.2.2.2) hr₁_form
      dsimp only at hr₁_1 hr₁_2 hr₁_3 hr₁_4
      have hf1 : r₁.2.2.2 = rcfb_orientFlagTri K₁ u
          (simpBarycenter K₁.n {u, r₁.1})
          (simpBarycenter K₁.n r₁.2.1)
          (simpBarycenter K₁.n (tetFinset r₁.2.2.1)) := by
        rw [hr₁_4, ← hr₁_2, ← hr₁_1, ← hr₁_3]
      have hr₂_1 := congrArg Prod.fst hr₂_form
      have hr₂_2 := congrArg (fun p : ResFlagItem K₁ => p.2.1) hr₂_form
      have hr₂_3 := congrArg (fun p : ResFlagItem K₁ => p.2.2.1) hr₂_form
      have hr₂_4 := congrArg (fun p : ResFlagItem K₁ => p.2.2.2) hr₂_form
      dsimp only at hr₂_1 hr₂_2 hr₂_3 hr₂_4
      have hf2 : r₂.2.2.2 = rcfb_orientFlagTri K₁ u
          (simpBarycenter K₁.n {u, r₂.1})
          (simpBarycenter K₁.n r₂.2.1)
          (simpBarycenter K₁.n (tetFinset r₂.2.2.1)) := by
        rw [hr₂_4, ← hr₂_2, ← hr₂_1, ← hr₂_3]
      exact Prod.ext hw (Prod.ext hs (Prod.ext ht (by rw [hf1, hf2, hw, hs, ht])))

    have hOrientEdge : ∀ (b₁ b₂ b₃ x y : Fin K₁.n → ℝ),
        flagHasUndirEdge (rcfb_orientFlagTri K₁ u b₁ b₂ b₃) x y ↔
          ({x, y} : Set (Fin K₁.n → ℝ)) = {b₁, b₂} ∨
          ({x, y} : Set (Fin K₁.n → ℝ)) = {b₂, b₃} ∨
          ({x, y} : Set (Fin K₁.n → ℝ)) = {b₁, b₃} := by
      intro b₁ b₂ b₃ x y
      unfold rcfb_orientFlagTri flagHasUndirEdge
      split_ifs
      · dsimp only
        constructor
        · rintro (h | h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (h.trans (Set.pair_comm b₃ b₁)))
        · rintro (h | h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (h.trans (Set.pair_comm b₁ b₃)))
      · dsimp only
        constructor
        · rintro (h | h | h)
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl (h.trans (Set.pair_comm b₃ b₂)))
          · exact Or.inl (h.trans (Set.pair_comm b₂ b₁))
        · rintro (h | h | h)
          · exact Or.inr (Or.inr (h.trans (Set.pair_comm b₁ b₂)))
          · exact Or.inr (Or.inl (h.trans (Set.pair_comm b₂ b₃)))
          · exact Or.inl h

    have hItemEdgeOrdered : ∀ r ∈ items, ∀ (s_lo s_hi : Finset (Fin K₁.n)),
        s_lo.Nonempty → s_lo.card < s_hi.card →
        (flagHasUndirEdge r.2.2.2 (simpBarycenter K₁.n s_lo) (simpBarycenter K₁.n s_hi) ↔
          (s_lo = {u, r.1} ∧ s_hi = r.2.1) ∨
          (s_lo = r.2.1 ∧ s_hi = tetFinset r.2.2.1) ∨
          (s_lo = {u, r.1} ∧ s_hi = tetFinset r.2.2.1)) := by
      intro r hr s_lo s_hi hslo_ne hcard_lt
      obtain ⟨t₁, ht₁_lkB, w, hw_t₁, hwu, hw_notD, x, hx_t₁, hxu, hxw, rfl⟩ := (hMemItems r).mp hr
      dsimp only
      have ht₁_mem : t₁ ∈ K₁.tets := (List.mem_filter.mp ht₁_lkB).1
      have hc1 : ({u, w} : Finset (Fin K₁.n)).card = 2 := Finset.card_pair hwu.symm
      have hc2 : ({u, w, x} : Finset (Fin K₁.n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hwu.symm, hxu.symm]),
            Finset.card_insert_of_notMem (by simp [hxw.symm]), Finset.card_singleton]
      have hc3 : (tetFinset t₁).card = 4 := hTetCard4 t₁ ht₁_mem
      have hshi_ne : s_hi.Nonempty := Finset.card_pos.mp (by have := Finset.card_pos.mpr hslo_ne; omega)
      rw [hOrientEdge]
      constructor
      · rintro (h | h | h)
        · rcases Set.pair_eq_pair_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨hBaryInj _ _ hslo_ne ⟨u, by simp⟩ h1,
                          hBaryInj _ _ hshi_ne ⟨u, by simp⟩ h2⟩
          · exfalso
            have e1 := hBaryInj _ _ hslo_ne ⟨u, by simp⟩ h1
            have e2 := hBaryInj _ _ hshi_ne ⟨u, by simp⟩ h2
            rw [e1, e2, hc1, hc2] at hcard_lt; omega
        · rcases Set.pair_eq_pair_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inl ⟨hBaryInj _ _ hslo_ne ⟨u, by simp⟩ h1,
                                  hBaryInj _ _ hshi_ne ⟨w, hw_t₁⟩ h2⟩)
          · exfalso
            have e1 := hBaryInj _ _ hslo_ne ⟨w, hw_t₁⟩ h1
            have e2 := hBaryInj _ _ hshi_ne ⟨u, by simp⟩ h2
            rw [e1, e2, hc2, hc3] at hcard_lt; omega
        · rcases Set.pair_eq_pair_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inr ⟨hBaryInj _ _ hslo_ne ⟨u, by simp⟩ h1,
                                  hBaryInj _ _ hshi_ne ⟨w, hw_t₁⟩ h2⟩)
          · exfalso
            have e1 := hBaryInj _ _ hslo_ne ⟨w, hw_t₁⟩ h1
            have e2 := hBaryInj _ _ hshi_ne ⟨u, by simp⟩ h2
            rw [e1, e2, hc1, hc3] at hcard_lt; omega
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)

    have hUniqueIdxOfMem : ∀ (P : ResFlagItem K₁ → Prop),
        (∃ r ∈ items, P r ∧ ∀ r' ∈ items, P r' → r' = r) →
        ∃! idx : Fin items.length, P (items[idx.val]'idx.isLt) := by
      intro P ⟨r, hr_mem, hPr, hUniq⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr_mem
      refine ⟨⟨i, hi⟩, hPr, ?_⟩
      intro j hPj
      have hEq := hUniq (items[j.val]'j.isLt) (List.getElem_mem _) hPj
      exact Fin.ext ((List.Nodup.getElem_inj_iff hItemsNodup).mp hEq)

    have hUniqueMateOfMem : ∀ (idx : Fin items.length) (P : ResFlagItem K₁ → Prop),
        (∃ r₂ ∈ items, r₂ ≠ items[idx.val]'idx.isLt ∧ P r₂ ∧
          ∀ r' ∈ items, P r' → r' = items[idx.val]'idx.isLt ∨ r' = r₂) →
        ∃! idx₂ : Fin items.length, idx₂ ≠ idx ∧ P (items[idx₂.val]'idx₂.isLt) := by
      intro idx P ⟨r₂, hr₂_mem, hr₂_ne, hPr₂, hTwo⟩
      obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp hr₂_mem
      have hidx2_ne : (⟨i₂, hi₂⟩ : Fin items.length) ≠ idx := by
        intro hEq
        apply hr₂_ne
        have hv : i₂ = idx.val := congrArg Fin.val hEq
        subst hv
        rfl
      refine ⟨⟨i₂, hi₂⟩, ⟨hidx2_ne, hPr₂⟩, ?_⟩
      rintro j ⟨hj_ne, hPj⟩
      rcases hTwo (items[j.val]'j.isLt) (List.getElem_mem _) hPj with h1 | h2
      · exfalso
        exact hj_ne (Fin.ext ((List.Nodup.getElem_inj_iff hItemsNodup).mp h1))
      · exact Fin.ext ((List.Nodup.getElem_inj_iff hItemsNodup).mp h2)

    let bdryChain := @ite _ (max (|(qPos u).1|) (|(qPos u).2|) = 1)
      (Classical.propDecidable _) (rcfb_buildBdryChain u vs) []
    let fullBdry := rimPairs ++ bdryChain
    let R_car : Set (Fin K₁.n → ℝ) := ⋃ r ∈ items, flagTriHull r.2.2.2

    let fBC : Fin (vs.length - 2) → Finset (Fin K₁.n) × Finset (Fin K₁.n) := fun m =>
      ({u, vs[m.val]'(by omega), vs[m.val + 1]'(by omega)}, {u, vs[m.val + 1]'(by omega)})
    let gBC : Fin (vs.length - 2) → Finset (Fin K₁.n) × Finset (Fin K₁.n) := fun m =>
      ({u, vs[m.val + 1]'(by omega)}, {u, vs[m.val + 1]'(by omega), vs[m.val + 2]'(by omega)})

    have hBuildBCEq : rcfb_buildBdryChain u vs =
        (List.finRange (vs.length - 2)).flatMap (fun m => [fBC m, gBC m]) := rfl

    have hBCLen : (rcfb_buildBdryChain u vs).length = 2 * (vs.length - 2) := by
      rw [hBuildBCEq, hFlatPairLen, List.length_finRange]

    have hBCGet : ∀ (m : ℕ) (hm : m < vs.length - 2),
        (rcfb_buildBdryChain u vs)[2 * m]'(by rw [hBCLen]; omega) =
          ({u, vs[m]'(by omega), vs[m + 1]'(by omega)}, {u, vs[m + 1]'(by omega)}) ∧
        (rcfb_buildBdryChain u vs)[2 * m + 1]'(by rw [hBCLen]; omega) =
          ({u, vs[m + 1]'(by omega)}, {u, vs[m + 1]'(by omega), vs[m + 2]'(by omega)}) := by
      intro m hm
      have hm_fr : m < (List.finRange (vs.length - 2)).length := by simpa using hm
      obtain ⟨h0, h1⟩ := hFlatPairGet fBC gBC (List.finRange (vs.length - 2)) m hm_fr
      simp only [List.getElem_finRange, fBC, gBC] at h0 h1
      exact ⟨h0, h1⟩

    have hBdryEqOfMax : max (|(qPos u).1|) (|(qPos u).2|) = 1 →
        bdryChain = rcfb_buildBdryChain u vs := by
      intro hmax
      dsimp only [bdryChain]
      split_ifs
      rfl

    have hBdry14 : max (|(qPos u).1|) (|(qPos u).2|) < 1 → bdryChain = [] := by
      intro hlt
      have hne1 : max (|(qPos u).1|) (|(qPos u).2|) ≠ 1 := ne_of_lt hlt
      dsimp only [bdryChain]
      split_ifs with h
      · exact absurd h hne1
      · rfl

    have hBdry15 : max (|(qPos u).1|) (|(qPos u).2|) = 1 → 2 ≤ bdryChain.length := by
      intro hmax
      have hbc_eq : bdryChain = rcfb_buildBdryChain u vs := hBdryEqOfMax hmax
      obtain ⟨hvs_len3, _, _, _, _, _, _, _, _⟩ := hArcWalk hmax hne_rs
      rw [hbc_eq, hBCLen]
      omega

    have hLen11 : 3 ≤ fullBdry.length := by
      by_cases hmax : max (|(qPos u).1|) (|(qPos u).2|) = 1
      · have h2 := hBdry15 hmax
        simp only [fullBdry, rimPairs, List.length_append, List.length_map]
        omega
      · have hlt : max (|(qPos u).1|) (|(qPos u).2|) < 1 := lt_of_le_of_ne hMaxLe1 hmax
        have hbc_nil := hBdry14 hlt
        have h3 := (hrs_int hlt).1
        simp only [fullBdry, rimPairs, hbc_nil, List.append_nil, List.length_map]
        exact h3

    have hFullFstNe : ∀ s ∈ fullBdry.map Prod.fst, s.Nonempty := by
      intro s hs
      rw [List.mem_map] at hs
      obtain ⟨e, he_mem, rfl⟩ := hs
      rcases List.mem_append.mp he_mem with he_rim | he_bc
      · rw [List.mem_map] at he_rim
        obtain ⟨seg, hseg, rfl⟩ := he_rim
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hor⟩ := hRimSegSpec seg hseg
        rcases hor with ⟨h1, _⟩ | ⟨h1, _⟩
        · rw [h1]; exact ⟨u, by simp⟩
        · rw [h1]; exact ⟨u, (List.mem_filter.mp ‹_ ∈ lkB›).2 |> fun h => by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1⟩
      · by_cases hmax : max (|(qPos u).1|) (|(qPos u).2|) = 1
        · have hbc_eq : bdryChain = rcfb_buildBdryChain u vs := hBdryEqOfMax hmax
          rw [hbc_eq, hBuildBCEq, List.mem_flatMap] at he_bc
          obtain ⟨m, _, hm_two⟩ := he_bc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_two
          rcases hm_two with rfl | rfl <;> exact ⟨u, by simp [fBC, gBC]⟩
        · rw [hBdry14 (lt_of_le_of_ne hMaxLe1 hmax)] at he_bc
          exact absurd he_bc List.not_mem_nil

    have hEdgeSymm : ∀ (T : (Fin K₁.n → ℝ) × (Fin K₁.n → ℝ) × (Fin K₁.n → ℝ))
        (a b_v : Fin K₁.n → ℝ),
        flagHasUndirEdge T a b_v ↔ flagHasUndirEdge T b_v a := by
      intro T a b_v
      unfold flagHasUndirEdge
      rw [Set.pair_comm a b_v]

    have hEdgePairCongr : ∀ (T : (Fin K₁.n → ℝ) × (Fin K₁.n → ℝ) × (Fin K₁.n → ℝ))
        (a b_v p q : Fin K₁.n → ℝ),
        ({a, b_v} : Set (Fin K₁.n → ℝ)) = {p, q} →
        (flagHasUndirEdge T a b_v ↔ flagHasUndirEdge T p q) := by
      intro T a b_v p q hEq
      unfold flagHasUndirEdge
      rw [hEq]

    have hFinset3Swap : ∀ (a b_v c : Fin K₁.n),
        ({a, b_v, c} : Finset (Fin K₁.n)) = {a, c, b_v} := by
      intro a b_v c
      ext q
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl) <;> simp
      · rintro (rfl | rfl | rfl) <;> simp

    change 3 ≤ fullBdry.length ∧
      ((fullBdry.map (fun e => simpBarycenter K₁.n e.1)).Nodup) ∧
      (∀ k : Fin fullBdry.length,
        (fullBdry[k.val]'k.isLt).1 ≠ (fullBdry[k.val]'k.isLt).2 ∧
        (fullBdry[k.val]'k.isLt).2 =
          (fullBdry[(k.val + 1) % fullBdry.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))).1) ∧
      (max (|(qPos u).1|) (|(qPos u).2|) < 1 → bdryChain = []) ∧
      (max (|(qPos u).1|) (|(qPos u).2|) = 1 → 2 ≤ bdryChain.length) ∧
      (∀ k : Fin fullBdry.length,
        let e := fullBdry[k.val]'k.isLt
        ∃! idx : Fin items.length,
          flagHasUndirEdge ((items[idx.val]'idx.isLt).2.2.2)
            (simpBarycenter K₁.n e.1) (simpBarycenter K₁.n e.2)) ∧
      (∀ idx : Fin items.length, ∀ x y : Fin K₁.n → ℝ,
        x ≠ y →
        flagHasUndirEdge ((items[idx.val]'idx.isLt).2.2.2) x y →
        (¬ ∃ k : Fin fullBdry.length,
          let e := fullBdry[k.val]'k.isLt
          ({x, y} : Set (Fin K₁.n → ℝ)) = {simpBarycenter K₁.n e.1, simpBarycenter K₁.n e.2}) →
        ∃! idx₂ : Fin items.length,
          idx₂ ≠ idx ∧ flagHasUndirEdge ((items[idx₂.val]'idx₂.isLt).2.2.2) x y) ∧
      (∀ z ∈ R_car,
        z ∈ K₁.bdryCarrier ↔
          ∃ e ∈ bdryChain, z ∈ segment ℝ (simpBarycenter K₁.n e.1) (simpBarycenter K₁.n e.2))
    refine ⟨hLen11, ?_, ?_, hBdry14, hBdry15, ?_, ?_, ?_⟩
    · 
      have hMapEq : fullBdry.map (fun e => simpBarycenter K₁.n e.1) =
          (fullBdry.map Prod.fst).map (simpBarycenter K₁.n) := by simp [List.map_map]
      rw [hMapEq]
      suffices hFstNodup : (fullBdry.map Prod.fst).Nodup by
        rw [List.nodup_map_iff_inj_on hFstNodup]
        intro s₁ hs₁ s₂ hs₂ hEq
        exact hBaryInj s₁ s₂ (hFullFstNe s₁ hs₁) (hFullFstNe s₂ hs₂) hEq
      by_cases hmax : max (|(qPos u).1|) (|(qPos u).2|) = 1
      · have hbc_eq : bdryChain = rcfb_buildBdryChain u vs := hBdryEqOfMax hmax
        obtain ⟨hvs_len3, hvs_nodup, hvs_ne_u, hvs_0_D, _, hvs_mid_notD,
          hvs_ends, hvs_faces, _⟩ := hArcWalk hmax hne_rs
        obtain ⟨hrs_nodup, _, _⟩ := hrs_bdry hmax hne_rs
        let s_last := ((rimSegs u b)[(rimSegs u b).length - 1]'(Nat.sub_lt hne_rs Nat.zero_lt_one)).2.2.2
        have hbc0 : ((rcfb_buildBdryChain u vs)[0]'(by rw [hBCLen]; omega)).1 = s_last := by
          have h0 := (hBCGet 0 (by omega)).1
          simpa only [Nat.mul_zero, zero_add] using
            (congrArg Prod.fst h0).trans (hvs_ends (by omega)).1
        cases hbc_cases : rcfb_buildBdryChain u vs with
        | nil =>
          have hlen := hBCLen
          rw [hbc_cases] at hlen
          simp at hlen
          omega
        | cons hd tl =>
          have hhd1 : hd.1 = s_last := by
            simpa [hbc_cases] using hbc0
          have hFullMapReassoc : fullBdry.map Prod.fst =
              ((rimSegs u b).map (fun s => s.2.2.1) ++ [s_last]) ++ tl.map Prod.fst := by
            simp only [fullBdry, rimPairs, hbc_eq, hbc_cases, List.map_append, List.map_map,
              List.map_cons, hhd1, List.append_assoc, List.singleton_append]
            rfl
          rw [hFullMapReassoc, List.nodup_append]
          have hTlGet : ∀ (q : ℕ) (hq : q < tl.length),
              tl[q]'hq = (rcfb_buildBdryChain u vs)[q + 1]'(by
                rw [hbc_cases, List.length_cons]; omega) := by
            intro q hq
            simp [hbc_cases]
          have hTlLen : tl.length + 1 = 2 * (vs.length - 2) := by
            have hlen := hBCLen
            rw [hbc_cases, List.length_cons] at hlen
            exact hlen
          have hTlDisjD : ∀ s ∈ tl.map Prod.fst, ∀ q ∈ s, q ∈ DVerts → q = u := by
            intro s hs q hq_s hq_D
            rw [List.mem_map] at hs
            obtain ⟨p, hp_tl, rfl⟩ := hs
            obtain ⟨idx, hidx_tl, rfl⟩ := List.mem_iff_getElem.mp hp_tl
            rw [hTlGet idx hidx_tl] at hq_s
            let j := idx + 1
            have hj_pos : 1 ≤ j := by omega
            have hj_lt : j < 2 * (vs.length - 2) := by omega
            let m := j / 2
            have hm_lt : m < vs.length - 2 := by omega
            have hj_par : j = 2 * m ∨ j = 2 * m + 1 := by omega
            rcases hj_par with hje | hjo
            · have hm_pos : 0 < m := by omega
              have hget := (hBCGet m hm_lt).1
              have hfst : ((rcfb_buildBdryChain u vs)[j]'(by rw [hBCLen]; omega)).1 =
                  {u, vs[m]'(by omega), vs[m + 1]'(by omega)} := by
                have hidx_eq : (rcfb_buildBdryChain u vs)[j]'(by rw [hBCLen]; omega) =
                    (rcfb_buildBdryChain u vs)[2 * m]'(by rw [hBCLen]; omega) := by
                  congr 1
                rw [hidx_eq, hget]
              change q ∈ ((rcfb_buildBdryChain u vs)[j]'(by rw [hBCLen]; omega)).1 at hq_s
              rw [hfst] at hq_s
              simp only [Finset.mem_insert, Finset.mem_singleton] at hq_s
              rcases hq_s with rfl | rfl | rfl
              · rfl
              · exact absurd hq_D (hvs_mid_notD m (by omega) hm_pos)
              · exact absurd hq_D (hvs_mid_notD (m + 1) (by omega) (by omega))
            · have hget := (hBCGet m hm_lt).2
              have hfst : ((rcfb_buildBdryChain u vs)[j]'(by rw [hBCLen]; omega)).1 =
                  {u, vs[m + 1]'(by omega)} := by
                have hidx_eq : (rcfb_buildBdryChain u vs)[j]'(by rw [hBCLen]; omega) =
                    (rcfb_buildBdryChain u vs)[2 * m + 1]'(by rw [hBCLen]; omega) := by
                  congr 1
                rw [hidx_eq, hget]
              change q ∈ ((rcfb_buildBdryChain u vs)[j]'(by rw [hBCLen]; omega)).1 at hq_s
              rw [hfst] at hq_s
              simp only [Finset.mem_insert, Finset.mem_singleton] at hq_s
              rcases hq_s with rfl | rfl
              · rfl
              · exact absurd hq_D (hvs_mid_notD (m + 1) (by omega) (by omega))
          have hLeftMeetsD : ∀ s ∈ (rimSegs u b).map (fun x => x.2.2.1) ++ [s_last],
              ∃ v ∈ s, v ∈ DVerts ∧ v ≠ u := by
            intro s hs
            rcases List.mem_append.mp hs with hs_rim | hs_last
            · rw [List.mem_map] at hs_rim
              obtain ⟨seg, hseg, rfl⟩ := hs_rim
              obtain ⟨t₁, _, v, hv_t1, hv_D, hvu, _, _, _, _, _, hor⟩ := hRimSegSpec seg hseg
              rcases hor with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact ⟨v, by rw [h1]; simp, hv_D, hvu⟩
              · exact ⟨v, by rw [h1]; exact hv_t1, hv_D, hvu⟩
            · rw [List.mem_singleton] at hs_last
              subst hs_last
              dsimp only [s_last]
              rw [← (hvs_ends (by omega)).1]
              exact ⟨vs[0]'(by omega), by simp, hvs_0_D (by omega),
                hvs_ne_u _ (List.getElem_mem _)⟩
          have hTlNodup : (tl.map Prod.fst).Nodup := by
            rw [List.nodup_iff_injective_getElem]
            intro i₁ i₂ hEq
            have hi₁ : i₁.val < tl.length := by simpa using i₁.isLt
            have hi₂ : i₂.val < tl.length := by simpa using i₂.isLt
            simp only [List.getElem_map] at hEq
            rw [hTlGet i₁.val hi₁, hTlGet i₂.val hi₂] at hEq
            let j₁ := i₁.val + 1
            let j₂ := i₂.val + 1
            have hj₁_lt : j₁ < 2 * (vs.length - 2) := by omega
            have hj₂_lt : j₂ < 2 * (vs.length - 2) := by omega
            let m₁ := j₁ / 2
            let m₂ := j₂ / 2
            have hm₁_lt : m₁ < vs.length - 2 := by omega
            have hm₂_lt : m₂ < vs.length - 2 := by omega
            have hp₁ : j₁ = 2 * m₁ ∨ j₁ = 2 * m₁ + 1 := by omega
            have hp₂ : j₂ = 2 * m₂ ∨ j₂ = 2 * m₂ + 1 := by omega
            have hValEq : j₁ = j₂ := by
              rcases hp₁ with he₁ | ho₁ <;> rcases hp₂ with he₂ | ho₂
              · have hf₁ : ((rcfb_buildBdryChain u vs)[j₁]'(by rw [hBCLen]; omega)).1 =
                    {u, vs[m₁]'(by omega), vs[m₁ + 1]'(by omega)} := by
                  have hi : (rcfb_buildBdryChain u vs)[j₁]'(by rw [hBCLen]; omega) =
                      (rcfb_buildBdryChain u vs)[2 * m₁]'(by rw [hBCLen]; omega) := by congr 1
                  rw [hi, (hBCGet m₁ hm₁_lt).1]
                have hf₂ : ((rcfb_buildBdryChain u vs)[j₂]'(by rw [hBCLen]; omega)).1 =
                    {u, vs[m₂]'(by omega), vs[m₂ + 1]'(by omega)} := by
                  have hi : (rcfb_buildBdryChain u vs)[j₂]'(by rw [hBCLen]; omega) =
                      (rcfb_buildBdryChain u vs)[2 * m₂]'(by rw [hBCLen]; omega) := by congr 1
                  rw [hi, (hBCGet m₂ hm₂_lt).1]
                change ((rcfb_buildBdryChain u vs)[j₁]'(by rw [hBCLen]; omega)).1 =
                  ((rcfb_buildBdryChain u vs)[j₂]'(by rw [hBCLen]; omega)).1 at hEq
                rw [hf₁, hf₂] at hEq
                by_contra hne_j
                have hne_m : m₁ ≠ m₂ := by omega
                rcases lt_trichotomy m₁ m₂ with hlt_m | hm_eq | hgt_m
                · have hm1_in : vs[m₁]'(by omega) ∈
                      ({u, vs[m₂]'(by omega), vs[m₂ + 1]'(by omega)} : Finset (Fin K₁.n)) := by
                    rw [← hEq]; simp
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hm1_in
                  rcases hm1_in with h_u | h_m2 | h_m21
                  · exact absurd h_u (hvs_ne_u _ (List.getElem_mem _))
                  · have := (List.Nodup.getElem_inj_iff hvs_nodup).mp h_m2; omega
                  · have := (List.Nodup.getElem_inj_iff hvs_nodup).mp h_m21; omega
                · exact hne_m hm_eq
                · have hm2_in : vs[m₂]'(by omega) ∈
                      ({u, vs[m₁]'(by omega), vs[m₁ + 1]'(by omega)} : Finset (Fin K₁.n)) := by
                    rw [hEq]; simp
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hm2_in
                  rcases hm2_in with h_u | h_m1 | h_m11
                  · exact absurd h_u (hvs_ne_u _ (List.getElem_mem _))
                  · have := (List.Nodup.getElem_inj_iff hvs_nodup).mp h_m1; omega
                  · have := (List.Nodup.getElem_inj_iff hvs_nodup).mp h_m11; omega
              · exfalso
                have hf₁ : ((rcfb_buildBdryChain u vs)[j₁]'(by rw [hBCLen]; omega)).1 =
                    {u, vs[m₁]'(by omega), vs[m₁ + 1]'(by omega)} := by
                  have hi : (rcfb_buildBdryChain u vs)[j₁]'(by rw [hBCLen]; omega) =
                      (rcfb_buildBdryChain u vs)[2 * m₁]'(by rw [hBCLen]; omega) := by congr 1
                  rw [hi, (hBCGet m₁ hm₁_lt).1]
                have hf₂ : ((rcfb_buildBdryChain u vs)[j₂]'(by rw [hBCLen]; omega)).1 =
                    {u, vs[m₂ + 1]'(by omega)} := by
                  have hi : (rcfb_buildBdryChain u vs)[j₂]'(by rw [hBCLen]; omega) =
                      (rcfb_buildBdryChain u vs)[2 * m₂ + 1]'(by rw [hBCLen]; omega) := by congr 1
                  rw [hi, (hBCGet m₂ hm₂_lt).2]
                change ((rcfb_buildBdryChain u vs)[j₁]'(by rw [hBCLen]; omega)).1 =
                  ((rcfb_buildBdryChain u vs)[j₂]'(by rw [hBCLen]; omega)).1 at hEq
                rw [hf₁, hf₂] at hEq
                have hc := congrArg Finset.card hEq
                rw [(hvs_faces m₁ (by omega)).1.1,
                    Finset.card_pair (hvs_ne_u _ (List.getElem_mem _)).symm] at hc
                omega
              · exfalso
                have hf₁ : ((rcfb_buildBdryChain u vs)[j₁]'(by rw [hBCLen]; omega)).1 =
                    {u, vs[m₁ + 1]'(by omega)} := by
                  have hi : (rcfb_buildBdryChain u vs)[j₁]'(by rw [hBCLen]; omega) =
                      (rcfb_buildBdryChain u vs)[2 * m₁ + 1]'(by rw [hBCLen]; omega) := by congr 1
                  rw [hi, (hBCGet m₁ hm₁_lt).2]
                have hf₂ : ((rcfb_buildBdryChain u vs)[j₂]'(by rw [hBCLen]; omega)).1 =
                    {u, vs[m₂]'(by omega), vs[m₂ + 1]'(by omega)} := by
                  have hi : (rcfb_buildBdryChain u vs)[j₂]'(by rw [hBCLen]; omega) =
                      (rcfb_buildBdryChain u vs)[2 * m₂]'(by rw [hBCLen]; omega) := by congr 1
                  rw [hi, (hBCGet m₂ hm₂_lt).1]
                change ((rcfb_buildBdryChain u vs)[j₁]'(by rw [hBCLen]; omega)).1 =
                  ((rcfb_buildBdryChain u vs)[j₂]'(by rw [hBCLen]; omega)).1 at hEq
                rw [hf₁, hf₂] at hEq
                have hc := congrArg Finset.card hEq
                rw [Finset.card_pair (hvs_ne_u _ (List.getElem_mem _)).symm,
                    (hvs_faces m₂ (by omega)).1.1] at hc
                omega
              · have hf₁ : ((rcfb_buildBdryChain u vs)[j₁]'(by rw [hBCLen]; omega)).1 =
                    {u, vs[m₁ + 1]'(by omega)} := by
                  have hi : (rcfb_buildBdryChain u vs)[j₁]'(by rw [hBCLen]; omega) =
                      (rcfb_buildBdryChain u vs)[2 * m₁ + 1]'(by rw [hBCLen]; omega) := by congr 1
                  rw [hi, (hBCGet m₁ hm₁_lt).2]
                have hf₂ : ((rcfb_buildBdryChain u vs)[j₂]'(by rw [hBCLen]; omega)).1 =
                    {u, vs[m₂ + 1]'(by omega)} := by
                  have hi : (rcfb_buildBdryChain u vs)[j₂]'(by rw [hBCLen]; omega) =
                      (rcfb_buildBdryChain u vs)[2 * m₂ + 1]'(by rw [hBCLen]; omega) := by congr 1
                  rw [hi, (hBCGet m₂ hm₂_lt).2]
                change ((rcfb_buildBdryChain u vs)[j₁]'(by rw [hBCLen]; omega)).1 =
                  ((rcfb_buildBdryChain u vs)[j₂]'(by rw [hBCLen]; omega)).1 at hEq
                rw [hf₁, hf₂] at hEq
                have hm1_in : vs[m₁ + 1]'(by omega) ∈
                    ({u, vs[m₂ + 1]'(by omega)} : Finset (Fin K₁.n)) := by
                  rw [← hEq]; simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at hm1_in
                rcases hm1_in with h_u | h_m2
                · exact absurd h_u (hvs_ne_u _ (List.getElem_mem _))
                · have := (List.Nodup.getElem_inj_iff hvs_nodup).mp h_m2; omega
            exact Fin.ext (by omega)
          refine ⟨hrs_nodup, hTlNodup, ?_⟩
          intro s₁ hs₁ s₂ hs₂ hEq
          subst hEq
          obtain ⟨v, hv_s, hv_D, hvu⟩ := hLeftMeetsD s₁ hs₁
          exact hvu (hTlDisjD s₁ hs₂ v hv_s hv_D)
      · have hlt : max (|(qPos u).1|) (|(qPos u).2|) < 1 := lt_of_le_of_ne hMaxLe1 hmax
        have hbc_nil := hBdry14 hlt
        have hEq : fullBdry.map Prod.fst = (rimSegs u b).map (fun s => s.2.2.1) := by
          simp [fullBdry, rimPairs, hbc_nil]
        rw [hEq]
        exact (hrs_int hlt).2.1
    · 
      intro k
      let R := (rimSegs u b).length
      have hRP_len : rimPairs.length = R := List.length_map _
      refine ⟨?_, ?_⟩
      · by_cases hkR : k.val < rimPairs.length
        · dsimp only [fullBdry]
          rw [List.getElem_append_left hkR]
          simp only [rimPairs, List.getElem_map]
          obtain ⟨_, hcards, _, _⟩ := hrs_seg ((rimSegs u b)[k.val]'(by omega)) (List.getElem_mem _)
          intro hEq
          rcases hcards with ⟨hc3, hc4, _⟩ | ⟨hc4, hc3, _⟩
          · rw [hEq] at hc3; omega
          · rw [hEq] at hc4; omega
        · have hmax : max (|(qPos u).1|) (|(qPos u).2|) = 1 := by
            by_contra hne1
            have hbc_nil := hBdry14 (lt_of_le_of_ne hMaxLe1 hne1)
            have hlen : fullBdry.length = rimPairs.length := by simp [fullBdry, hbc_nil]
            exact hkR (hlen ▸ k.isLt)
          have hbc_eq : bdryChain = rcfb_buildBdryChain u vs := hBdryEqOfMax hmax
          have hbc_len : bdryChain.length = 2 * (vs.length - 2) := by rw [hbc_eq, hBCLen]
          obtain ⟨_, _, hvs_ne_u, _, _, _, _, hvs_faces, _⟩ := hArcWalk hmax hne_rs
          dsimp only [fullBdry]
          rw [List.getElem_append_right (Nat.le_of_not_lt hkR)]
          let j := k.val - rimPairs.length
          have hj_lt : j < 2 * (vs.length - 2) := by
            have hk_lt := k.isLt
            simp only [fullBdry, List.length_append, hbc_eq, hBCLen] at hk_lt
            omega
          let m := j / 2
          have hm_lt : m < vs.length - 2 := by omega
          have hj_par : j = 2 * m ∨ j = 2 * m + 1 := by omega
          rcases hj_par with hje | hjo
          · have hidx : bdryChain[j]'(by omega) =
                (rcfb_buildBdryChain u vs)[2 * m]'(by rw [hBCLen]; omega) := by
              simp only [hbc_eq, hje]
            rw [hidx, (hBCGet m hm_lt).1]
            intro hEq
            have hc := congrArg Finset.card hEq
            rw [(hvs_faces m (by omega)).1.1,
                Finset.card_pair (hvs_ne_u _ (List.getElem_mem _)).symm] at hc
            omega
          · have hidx : bdryChain[j]'(by omega) =
                (rcfb_buildBdryChain u vs)[2 * m + 1]'(by rw [hBCLen]; omega) := by
              simp only [hbc_eq, hjo]
            rw [hidx, (hBCGet m hm_lt).2]
            intro hEq
            have hc := congrArg Finset.card hEq
            rw [Finset.card_pair (hvs_ne_u _ (List.getElem_mem _)).symm,
                (hvs_faces (m + 1) (by omega)).1.1] at hc
            omega
      · by_cases hmax : max (|(qPos u).1|) (|(qPos u).2|) = 1
        · have hbc_eq : bdryChain = rcfb_buildBdryChain u vs := hBdryEqOfMax hmax
          obtain ⟨hvs_len3, _, _, _, _, _, hvs_ends, _, _⟩ := hArcWalk hmax hne_rs
          let B := 2 * (vs.length - 2)
          have hB_ge2 : 2 ≤ B := by omega
          have hBC_len_eq : bdryChain.length = B := by rw [hbc_eq, hBCLen]
          have hFullLen : fullBdry.length = R + B := by
            simp [fullBdry, hRP_len, hBC_len_eq]
          by_cases hk1_R : k.val + 1 < R
          · have hmod : (k.val + 1) % fullBdry.length = k.val + 1 :=
              Nat.mod_eq_of_lt (by omega)
            dsimp only [fullBdry]
            rw [List.getElem_append_left (by omega : k.val < rimPairs.length),
                List.getElem_append_left (by omega : (k.val + 1) % fullBdry.length < rimPairs.length)]
            simp only [rimPairs, List.getElem_map, hmod]
            exact (hrs_chain k.val hk1_R).2
          · by_cases hk_R : k.val < R
            · have hk_eq : k.val = R - 1 := by omega
              have hmod : (k.val + 1) % fullBdry.length = R := by
                have h1 : k.val + 1 = R := by omega
                rw [h1]
                exact Nat.mod_eq_of_lt (by omega)
              dsimp only [fullBdry]
              rw [List.getElem_append_left (by omega : k.val < rimPairs.length),
                  List.getElem_append_right (by omega : rimPairs.length ≤ (k.val + 1) % fullBdry.length)]
              have hL : (rimPairs[k.val]'(by omega)).2 =
                  ((rimSegs u b)[R - 1]'(by omega)).2.2.2 := by
                simp only [rimPairs, List.getElem_map, hk_eq]
              have hR_idx : (k.val + 1) % fullBdry.length - rimPairs.length = 0 := by omega
              have hR : (bdryChain[(k.val + 1) % fullBdry.length - rimPairs.length]'(by omega)).1 =
                  ((rcfb_buildBdryChain u vs)[0]'(by rw [hBCLen]; omega)).1 := by
                congr 1
                simp only [hbc_eq, hR_idx]
              rw [hL, hR]
              have h0 := (hBCGet 0 (by omega)).1
              simpa only [Nat.mul_zero, zero_add] using
                ((hvs_ends (by omega)).1.symm.trans (congrArg Prod.fst h0).symm)
            · by_cases hk1_Full : k.val + 1 < R + B
              · have hmod : (k.val + 1) % fullBdry.length = k.val + 1 :=
                  Nat.mod_eq_of_lt (by omega)
                dsimp only [fullBdry]
                rw [List.getElem_append_right (by omega : rimPairs.length ≤ k.val),
                    List.getElem_append_right (by omega : rimPairs.length ≤ (k.val + 1) % fullBdry.length)]
                let j := k.val - R
                have hj1_lt : j + 1 < B := by omega
                have hIdx1 : k.val - rimPairs.length = j := by omega
                have hIdx2 : (k.val + 1) % fullBdry.length - rimPairs.length = j + 1 := by omega
                let m := j / 2
                have hm_lt : m < vs.length - 2 := by omega
                have hj_par : j = 2 * m ∨ j = 2 * m + 1 := by omega
                rcases hj_par with hje | hjo
                · have hL : bdryChain[k.val - rimPairs.length]'(by omega) =
                      (rcfb_buildBdryChain u vs)[2 * m]'(by rw [hBCLen]; omega) := by
                    simp only [hbc_eq, hIdx1, hje]
                  have hR : bdryChain[(k.val + 1) % fullBdry.length - rimPairs.length]'(by omega) =
                      (rcfb_buildBdryChain u vs)[2 * m + 1]'(by rw [hBCLen]; omega) := by
                    simp only [hbc_eq, hIdx2, hje]
                  rw [hL, hR, (hBCGet m hm_lt).1, (hBCGet m hm_lt).2]
                · have hm1_lt : m + 1 < vs.length - 2 := by omega
                  have hL : bdryChain[k.val - rimPairs.length]'(by omega) =
                      (rcfb_buildBdryChain u vs)[2 * m + 1]'(by rw [hBCLen]; omega) := by
                    simp only [hbc_eq, hIdx1, hjo]
                  have hjp1 : j + 1 = 2 * (m + 1) := by omega
                  have hR : bdryChain[(k.val + 1) % fullBdry.length - rimPairs.length]'(by omega) =
                      (rcfb_buildBdryChain u vs)[2 * (m + 1)]'(by rw [hBCLen]; omega) := by
                    simp only [hbc_eq, hIdx2, hjp1]
                  rw [hL, hR, (hBCGet m hm_lt).2, (hBCGet (m + 1) hm1_lt).1]
              · have hk1_eq : k.val + 1 = fullBdry.length := by omega
                have hmod : (k.val + 1) % fullBdry.length = 0 := by
                  rw [hk1_eq, Nat.mod_self]
                dsimp only [fullBdry]
                rw [List.getElem_append_right (by omega : rimPairs.length ≤ k.val),
                    List.getElem_append_left (by omega : (k.val + 1) % fullBdry.length < rimPairs.length)]
                let m_end := vs.length - 3
                have hm_end_lt : m_end < vs.length - 2 := by omega
                have hIdxL : k.val - rimPairs.length = 2 * m_end + 1 := by omega
                have hL : bdryChain[k.val - rimPairs.length]'(by omega) =
                    (rcfb_buildBdryChain u vs)[2 * m_end + 1]'(by rw [hBCLen]; omega) := by
                  simp only [hbc_eq, hIdxL]
                have hR : rimPairs[(k.val + 1) % fullBdry.length]'(by omega) =
                    rimPairs[0]'(by omega) := by
                  simp only [hmod]
                rw [hL, hR, (hBCGet m_end hm_end_lt).2]
                simp only [rimPairs, List.getElem_map]
                have hv1 : vs[m_end + 1]'(by omega) = vs[vs.length - 2]'(by omega) := by
                  congr 1; omega
                have hv2 : vs[m_end + 2]'(by omega) = vs[vs.length - 1]'(by omega) := by
                  congr 1; omega
                rw [hv1, hv2]
                exact (hvs_ends (by omega)).2
        · have hlt : max (|(qPos u).1|) (|(qPos u).2|) < 1 := lt_of_le_of_ne hMaxLe1 hmax
          have hbc_nil := hBdry14 hlt
          have hFullLen : fullBdry.length = R := by
            simp [fullBdry, hbc_nil, hRP_len]
          have hmod_lt : (k.val + 1) % fullBdry.length < fullBdry.length :=
            Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
          dsimp only [fullBdry]
          rw [List.getElem_append_left (by omega : k.val < rimPairs.length),
              List.getElem_append_left (by omega : (k.val + 1) % fullBdry.length < rimPairs.length)]
          by_cases hk1_R : k.val + 1 < R
          · have hmod : (k.val + 1) % fullBdry.length = k.val + 1 :=
              Nat.mod_eq_of_lt (by omega)
            simp only [rimPairs, List.getElem_map, hmod]
            exact (hrs_chain k.val hk1_R).2
          · have hk_eq : k.val = R - 1 := by omega
            have hmod : (k.val + 1) % fullBdry.length = 0 := by
              have h1 : k.val + 1 = fullBdry.length := by omega
              rw [h1, Nat.mod_self]
            have hR_zero : rimPairs[(k.val + 1) % fullBdry.length]'(by omega) =
                rimPairs[0]'(by omega) := by simp only [hmod]
            rw [hR_zero]
            simp only [rimPairs, List.getElem_map, hk_eq]
            exact ((hrs_int hlt).2.2.2 hne_rs).2
    · 
      have hRimEdgeUnique : ∀ t₁ ∈ lkB, ∀ v ∈ tetFinset t₁, v ∈ DVerts → v ≠ u →
          ∀ w ∈ tetFinset t₁, w ∉ DVerts → w ≠ u → w ≠ v →
          ∃ r ∈ items,
            flagHasUndirEdge r.2.2.2 (simpBarycenter K₁.n {u, v, w})
              (simpBarycenter K₁.n (tetFinset t₁)) ∧
            ∀ r' ∈ items,
              flagHasUndirEdge r'.2.2.2 (simpBarycenter K₁.n {u, v, w})
                (simpBarycenter K₁.n (tetFinset t₁)) → r' = r := by
        intro t₁ ht₁_lkB v hv_t1 hv_D hvu w hw_t1 hw_notD hwu hwv
        have ht₁_mem : t₁ ∈ K₁.tets := (List.mem_filter.mp ht₁_lkB).1
        have hc_uvw : ({u, v, w} : Finset (Fin K₁.n)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hvu.symm, hwu.symm]),
              Finset.card_insert_of_notMem (by simp [hwv.symm]), Finset.card_singleton]
        have hlt34 : ({u, v, w} : Finset (Fin K₁.n)).card < (tetFinset t₁).card := by
          rw [hc_uvw, hTetCard4 t₁ ht₁_mem]; omega
        let r₀ : ResFlagItem K₁ := (w, {u, w, v}, t₁,
          rcfb_orientFlagTri K₁ u (simpBarycenter K₁.n {u, w})
            (simpBarycenter K₁.n {u, w, v}) (simpBarycenter K₁.n (tetFinset t₁)))
        have hr₀_mem : r₀ ∈ items :=
          (hMemItems r₀).mpr ⟨t₁, ht₁_lkB, w, hw_t1, hwu, hw_notD, v, hv_t1, hvu, hwv.symm, rfl⟩
        have hr₀_edge : flagHasUndirEdge r₀.2.2.2 (simpBarycenter K₁.n {u, v, w})
            (simpBarycenter K₁.n (tetFinset t₁)) := by
          rw [hItemEdgeOrdered r₀ hr₀_mem {u, v, w} (tetFinset t₁) ⟨u, by simp⟩ hlt34]
          exact Or.inr (Or.inl ⟨hFinset3Swap u v w, rfl⟩)
        refine ⟨r₀, hr₀_mem, hr₀_edge, ?_⟩
        intro r' hr'_mem hr'_edge
        rw [hItemEdgeOrdered r' hr'_mem {u, v, w} (tetFinset t₁) ⟨u, by simp⟩ hlt34] at hr'_edge
        obtain ⟨_, _, _, _, hwu', hw'_notD, _, _, _, _, hr'_form⟩ := (hMemItems r').mp hr'_mem
        have hr'_1 : r'.1 = _ := congrArg Prod.fst hr'_form
        have hr'_2 : r'.2.1 = _ := congrArg (fun p : ResFlagItem K₁ => p.2.1) hr'_form
        dsimp only at hr'_1 hr'_2
        have hcard_r1 : ({u, r'.1} : Finset (Fin K₁.n)).card = 2 := by
          rw [hr'_1]; exact Finset.card_pair hwu'.symm
        rcases hr'_edge with ⟨h1, _⟩ | ⟨hs2_eq, htet_eq⟩ | ⟨h1, _⟩
        · exfalso; have hc := congrArg Finset.card h1; rw [hc_uvw, hcard_r1] at hc; omega
        · have ht_eq : r'.2.2.1 = t₁ :=
            (hTetInj r'.2.2.1 ((List.mem_filter.mp (by
              obtain ⟨t', ht', _, _, _, _, _, _, _, _, hf⟩ := (hMemItems r').mp hr'_mem
              have h3 := congrArg (fun p : ResFlagItem K₁ => p.2.2.1) hf
              dsimp only at h3; rwa [h3])).1) t₁ ht₁_mem htet_eq.symm)
          have hw'_in : r'.1 ∈ ({u, v, w} : Finset (Fin K₁.n)) := by
            rw [hs2_eq, hr'_2, ← hr'_1]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw'_in
          have hw'_eq : r'.1 = w := by
            rcases hw'_in with h_u | h_v | h_w
            · exact absurd (hr'_1.symm.trans h_u) hwu'
            · exfalso; rw [← h_v, hr'_1] at hv_D; exact hw'_notD hv_D
            · exact h_w
          exact hItemEqOfParts r' hr'_mem r₀ hr₀_mem hw'_eq
            (hs2_eq.symm.trans (hFinset3Swap u v w)) ht_eq
        · exfalso; have hc := congrArg Finset.card h1; rw [hc_uvw, hcard_r1] at hc; omega

      have hBdryEdgeUnique : ∀ (w₀ x₀ : Fin K₁.n),
          w₀ ∉ DVerts → w₀ ≠ u → x₀ ≠ u → x₀ ≠ w₀ →
          K₁.isBdryFace ({u, w₀, x₀} : Finset (Fin K₁.n)) →
          (∃ t₁ ∈ K₁.tets, sideOfTet t₁ = b ∧ ({u, w₀, x₀} : Finset (Fin K₁.n)) ⊆ tetFinset t₁) →
          ∃ r ∈ items,
            flagHasUndirEdge r.2.2.2 (simpBarycenter K₁.n {u, w₀})
              (simpBarycenter K₁.n {u, w₀, x₀}) ∧
            ∀ r' ∈ items,
              flagHasUndirEdge r'.2.2.2 (simpBarycenter K₁.n {u, w₀})
                (simpBarycenter K₁.n {u, w₀, x₀}) → r' = r := by
        intro w₀ x₀ hw₀_notD hw₀u hx₀u hx₀w₀ hBdry ⟨t₁, ht₁_mem, hside_t₁, hsub_t₁⟩
        let s_hi : Finset (Fin K₁.n) := {u, w₀, x₀}
        have hc_lo : ({u, w₀} : Finset (Fin K₁.n)).card = 2 := Finset.card_pair hw₀u.symm
        have hc_hi : s_hi.card = 3 := hBdry.1
        have hlt23 : ({u, w₀} : Finset (Fin K₁.n)).card < s_hi.card := by omega
        have hu_t₁ : u ∈ tetFinset t₁ := hsub_t₁ (by simp)
        have hw₀_t₁ : w₀ ∈ tetFinset t₁ := hsub_t₁ (by simp)
        have hx₀_t₁ : x₀ ∈ tetFinset t₁ := hsub_t₁ (by simp)
        have ht₁_lkB : t₁ ∈ lkB := by
          simp only [lkB, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          exact ⟨ht₁_mem, hu_t₁, hside_t₁⟩
        let r₀ : ResFlagItem K₁ := (w₀, s_hi, t₁,
          rcfb_orientFlagTri K₁ u (simpBarycenter K₁.n {u, w₀})
            (simpBarycenter K₁.n s_hi) (simpBarycenter K₁.n (tetFinset t₁)))
        have hr₀_mem : r₀ ∈ items :=
          (hMemItems r₀).mpr ⟨t₁, ht₁_lkB, w₀, hw₀_t₁, hw₀u, hw₀_notD, x₀, hx₀_t₁, hx₀u, hx₀w₀, rfl⟩
        have hr₀_edge : flagHasUndirEdge r₀.2.2.2 (simpBarycenter K₁.n {u, w₀})
            (simpBarycenter K₁.n s_hi) := by
          rw [hItemEdgeOrdered r₀ hr₀_mem {u, w₀} s_hi ⟨u, by simp⟩ hlt23]
          exact Or.inl ⟨rfl, rfl⟩
        obtain ⟨t_u, _, _, hUniqTet⟩ := hBdryUniqueTet s_hi hBdry
        refine ⟨r₀, hr₀_mem, hr₀_edge, ?_⟩
        intro r' hr'_mem hr'_edge
        rw [hItemEdgeOrdered r' hr'_mem {u, w₀} s_hi ⟨u, by simp⟩ hlt23] at hr'_edge
        obtain ⟨t', ht'_lkB, w', hw'_t, hw'u, _, x', hx'_t, _, _, hr'_form⟩ := (hMemItems r').mp hr'_mem
        have ht'_mem : t' ∈ K₁.tets := (List.mem_filter.mp ht'_lkB).1
        have hr'_1 := congrArg Prod.fst hr'_form
        have hr'_2 := congrArg (fun p : ResFlagItem K₁ => p.2.1) hr'_form
        have hr'_3 := congrArg (fun p : ResFlagItem K₁ => p.2.2.1) hr'_form
        dsimp only at hr'_1 hr'_2 hr'_3
        rcases hr'_edge with ⟨hlo_eq, hhi_eq⟩ | ⟨_, htet_eq⟩ | ⟨_, htet_eq⟩
        · have hw'_in : w' ∈ ({u, w₀} : Finset (Fin K₁.n)) := by
            rw [hlo_eq, hr'_1]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw'_in
          have hw'_eq : r'.1 = w₀ := by
            rw [hr'_1]
            rcases hw'_in with h_u | h_w0
            · exact absurd h_u hw'u
            · exact h_w0
          have hsub_t' : s_hi ⊆ tetFinset t' := by
            rw [hhi_eq, hr'_2]
            intro q hq
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with hqu | hqw | hqx
            · rw [hqu]; have hb := (List.mem_filter.mp ht'_lkB).2
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hb; exact hb.1
            · rw [hqw]; exact hw'_t
            · rw [hqx]; exact hx'_t
          have ht'_eq : r'.2.2.1 = t₁ := by
            rw [hr'_3]
            exact (hUniqTet t' ht'_mem hsub_t').trans (hUniqTet t₁ ht₁_mem hsub_t₁).symm
          exact hItemEqOfParts r' hr'_mem r₀ hr₀_mem hw'_eq hhi_eq.symm ht'_eq
        · exfalso
          have hc := congrArg Finset.card htet_eq
          rw [hc_hi, hr'_3, hTetCard4 t' ht'_mem] at hc; omega
        · exfalso
          have hc := congrArg Finset.card htet_eq
          rw [hc_hi, hr'_3, hTetCard4 t' ht'_mem] at hc; omega

      intro k
      dsimp only
      refine hUniqueIdxOfMem (fun r =>
        flagHasUndirEdge r.2.2.2
          (simpBarycenter K₁.n (fullBdry[k.val]'k.isLt).1)
          (simpBarycenter K₁.n (fullBdry[k.val]'k.isLt).2)) ?_
      by_cases hkR : k.val < rimPairs.length
      · have he_eq : fullBdry[k.val]'k.isLt = rimPairs[k.val]'hkR :=
          List.getElem_append_left hkR
        rw [he_eq]
        simp only [rimPairs, List.getElem_map]
        obtain ⟨t₁, ht₁_lkB, v, hv_t1, hv_D, hvu, w, hw_t1, hw_notD, hwu, hwv, hor⟩ :=
          hRimSegSpec ((rimSegs u b)[k.val]'(by simpa [rimPairs] using hkR)) (List.getElem_mem _)
        obtain ⟨r₀, hr₀_mem, hr₀_edge, hr₀_uniq⟩ :=
          hRimEdgeUnique t₁ ht₁_lkB v hv_t1 hv_D hvu w hw_t1 hw_notD hwu hwv
        rcases hor with ⟨hsa, hsb⟩ | ⟨hsa, hsb⟩
        · refine ⟨r₀, hr₀_mem, ?_, ?_⟩
          · rw [hsa, hsb]; exact hr₀_edge
          · intro r' hr'_mem hr'_e
            rw [hsa, hsb] at hr'_e
            exact hr₀_uniq r' hr'_mem hr'_e
        · refine ⟨r₀, hr₀_mem, ?_, ?_⟩
          · rw [hsa, hsb, hEdgeSymm]
            exact hr₀_edge
          · intro r' hr'_mem hr'_e
            rw [hsa, hsb, hEdgeSymm] at hr'_e
            exact hr₀_uniq r' hr'_mem hr'_e
      · have hmax : max (|(qPos u).1|) (|(qPos u).2|) = 1 := by
          by_contra hne1
          have hbc_nil := hBdry14 (lt_of_le_of_ne hMaxLe1 hne1)
          have hlen : fullBdry.length = rimPairs.length := by simp [fullBdry, hbc_nil]
          exact hkR (hlen ▸ k.isLt)
        have hbc_eq : bdryChain = rcfb_buildBdryChain u vs := hBdryEqOfMax hmax
        have hbc_len : bdryChain.length = 2 * (vs.length - 2) := by rw [hbc_eq, hBCLen]
        obtain ⟨hvs_len3, hvs_nodup, hvs_ne_u, _, _, hvs_mid_notD, _, hvs_faces, _⟩ :=
          hArcWalk hmax hne_rs
        have he_eq : fullBdry[k.val]'k.isLt =
            bdryChain[k.val - rimPairs.length]'(by
              have hk_lt := k.isLt; simp only [fullBdry, List.length_append] at hk_lt; omega) :=
          List.getElem_append_right (Nat.le_of_not_lt hkR)
        rw [he_eq]
        let j := k.val - rimPairs.length
        have hj_lt : j < 2 * (vs.length - 2) := by
          have hk_lt := k.isLt
          simp only [fullBdry, List.length_append, hbc_eq, hBCLen] at hk_lt
          omega
        let m := j / 2
        have hm_lt : m < vs.length - 2 := by omega
        have hj_par : j = 2 * m ∨ j = 2 * m + 1 := by omega
        rcases hj_par with hje | hjo
        · have hidx : bdryChain[j]'(by omega) =
              (rcfb_buildBdryChain u vs)[2 * m]'(by rw [hBCLen]; omega) := by
            simp only [hbc_eq, hje]
          rw [hidx, (hBCGet m hm_lt).1]
          let w₀ := vs[m + 1]'(by omega)
          let x₀ := vs[m]'(by omega)
          have hw₀_notD : w₀ ∉ DVerts := hvs_mid_notD (m + 1) (by omega) (by omega)
          have hw₀u : w₀ ≠ u := hvs_ne_u _ (List.getElem_mem _)
          have hx₀u : x₀ ≠ u := hvs_ne_u _ (List.getElem_mem _)
          have hx₀w₀ : x₀ ≠ w₀ := fun h => by
            have := (List.Nodup.getElem_inj_iff hvs_nodup).mp h; omega
          have hSwap : ({u, x₀, w₀} : Finset (Fin K₁.n)) = {u, w₀, x₀} := hFinset3Swap u x₀ w₀
          obtain ⟨hBdry_m, hex_m⟩ := hvs_faces m (by omega)
          rw [hSwap] at hBdry_m hex_m
          obtain ⟨r₀, hr₀_mem, hr₀_edge, hr₀_uniq⟩ :=
            hBdryEdgeUnique w₀ x₀ hw₀_notD hw₀u hx₀u hx₀w₀ hBdry_m hex_m
          refine ⟨r₀, hr₀_mem, ?_, ?_⟩
          · dsimp only
            rw [show ({u, vs[m]'(by omega), vs[m + 1]'(by omega)} : Finset _) = {u, w₀, x₀} from hSwap,
                hEdgeSymm]
            exact hr₀_edge
          · intro r' hr'_mem hr'_e
            dsimp only at hr'_e
            rw [show ({u, vs[m]'(by omega), vs[m + 1]'(by omega)} : Finset _) = {u, w₀, x₀} from hSwap,
                hEdgeSymm] at hr'_e
            exact hr₀_uniq r' hr'_mem hr'_e
        · have hidx : bdryChain[j]'(by omega) =
              (rcfb_buildBdryChain u vs)[2 * m + 1]'(by rw [hBCLen]; omega) := by
            simp only [hbc_eq, hjo]
          rw [hidx, (hBCGet m hm_lt).2]
          let w₀ := vs[m + 1]'(by omega)
          let x₀ := vs[m + 2]'(by omega)
          have hw₀_notD : w₀ ∉ DVerts := hvs_mid_notD (m + 1) (by omega) (by omega)
          have hw₀u : w₀ ≠ u := hvs_ne_u _ (List.getElem_mem _)
          have hx₀u : x₀ ≠ u := hvs_ne_u _ (List.getElem_mem _)
          have hx₀w₀ : x₀ ≠ w₀ := fun h => by
            have := (List.Nodup.getElem_inj_iff hvs_nodup).mp h; omega
          obtain ⟨hBdry_m1, hex_m1⟩ := hvs_faces (m + 1) (by omega)
          exact hBdryEdgeUnique w₀ x₀ hw₀_notD hw₀u hx₀u hx₀w₀ hBdry_m1 hex_m1
    · 
      intro idx x y _ hEdge hNotBdry
      let r₁ := items[idx.val]'idx.isLt
      have hr₁_mem : r₁ ∈ items := List.getElem_mem _
      obtain ⟨t₁, ht₁_lkB, w, hw_t₁, hwu, hw_notD, x₀, hx₀_t₁, hx₀u, hx₀w, hr₁_form⟩ :=
        (hMemItems r₁).mp hr₁_mem
      have ht₁_mem : t₁ ∈ K₁.tets := (List.mem_filter.mp ht₁_lkB).1
      have hb_and := (List.mem_filter.mp ht₁_lkB).2
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb_and
      obtain ⟨hu_t₁, hside_t₁⟩ := hb_and
      let s₂ : Finset (Fin K₁.n) := {u, w, x₀}
      have hs₂_card : s₂.card = 3 := by
        dsimp only [s₂]
        rw [Finset.card_insert_of_notMem (by simp [hwu.symm, hx₀u.symm]),
            Finset.card_insert_of_notMem (by simp [hx₀w.symm]), Finset.card_singleton]
      have hs₂_sub : s₂ ⊆ tetFinset t₁ := by
        intro q hq; simp only [s₂, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl <;> assumption
      have hr₁_fTri : r₁.2.2.2 = rcfb_orientFlagTri K₁ u
          (simpBarycenter K₁.n {u, w})
          (simpBarycenter K₁.n s₂)
          (simpBarycenter K₁.n (tetFinset t₁)) :=
        congrArg (fun p : ResFlagItem K₁ => p.2.2.2) hr₁_form
      rw [hr₁_fTri, hOrientEdge] at hEdge
      refine hUniqueMateOfMem idx (fun r => flagHasUndirEdge r.2.2.2 x y) ?_
      rcases hEdge with hxy12 | hxy23 | hxy13
      · by_cases hBdry_s2 : K₁.isBdryFace s₂
        · exfalso
          have hmax : max (|(qPos u).1|) (|(qPos u).2|) = 1 :=
            (hBdryVertIff u hu).mp ⟨s₂, hBdry_s2, by simp [s₂]⟩
          have hbc_eq : bdryChain = rcfb_buildBdryChain u vs := hBdryEqOfMax hmax
          obtain ⟨_, _, _, hvs_0_D, hvs_L_D, _, _, _, hvs_exh⟩ := hArcWalk hmax hne_rs
          obtain ⟨r, hr, hs2_vs⟩ := hvs_exh s₂ t₁ ht₁_mem hBdry_s2 (by simp [s₂]) hs₂_sub hside_t₁
          have hw_in_vs : w ∈ ({u, vs[r]'(by omega), vs[r + 1]'hr} : Finset (Fin K₁.n)) := by
            rw [← hs2_vs]; simp [s₂]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in_vs
          rcases hw_in_vs with h_u | h_vr | h_vr1
          · exact absurd h_u hwu
          · have hr_ne0 : r ≠ 0 := by
              intro hr0; subst hr0; rw [h_vr] at hw_notD; exact hw_notD (hvs_0_D (by omega))
            let m := r - 1
            have hm_lt : m < vs.length - 2 := by omega
            let j := 2 * m + 1
            have hj_lt : j < bdryChain.length := by rw [hbc_eq, hBCLen]; omega
            let k_idx : Fin fullBdry.length := ⟨rimPairs.length + j, by
              simp only [fullBdry, List.length_append]; omega⟩
            apply hNotBdry
            refine ⟨k_idx, ?_⟩
            have hk_get : fullBdry[k_idx.val]'k_idx.isLt = bdryChain[j]'hj_lt := by
              dsimp only [fullBdry, k_idx]
              rw [List.getElem_append_right (by omega)]
              congr 1; omega
            have hbc_j : bdryChain[j]'hj_lt =
                ({u, vs[r]'(by omega)}, {u, vs[r]'(by omega), vs[r + 1]'hr}) := by
              have h1 : bdryChain[j]'hj_lt =
                  (rcfb_buildBdryChain u vs)[2 * m + 1]'(by rw [hBCLen]; omega) := by
                simp only [hbc_eq, j]
              rw [h1, (hBCGet m hm_lt).2]
              have hv1 : vs[m + 1]'(by omega) = vs[r]'(by omega) := by congr 1; omega
              have hv2 : vs[m + 2]'(by omega) = vs[r + 1]'hr := by congr 1; omega
              rw [hv1, hv2]
            dsimp only
            rw [hk_get, hbc_j]
            dsimp only
            rw [← hs2_vs, ← h_vr]
            exact hxy12
          · have hr1_ne_end : r + 1 ≠ vs.length - 1 := by
              intro hrend
              have hv_eq : vs[r + 1]'hr = vs[vs.length - 1]'(by omega) := by congr 1
              rw [h_vr1, hv_eq] at hw_notD
              exact hw_notD (hvs_L_D (by omega))
            have hr_lt : r < vs.length - 2 := by omega
            let j := 2 * r
            have hj_lt : j < bdryChain.length := by rw [hbc_eq, hBCLen]; omega
            let k_idx : Fin fullBdry.length := ⟨rimPairs.length + j, by
              simp only [fullBdry, List.length_append]; omega⟩
            apply hNotBdry
            refine ⟨k_idx, ?_⟩
            have hk_get : fullBdry[k_idx.val]'k_idx.isLt = bdryChain[j]'hj_lt := by
              dsimp only [fullBdry, k_idx]
              rw [List.getElem_append_right (by omega)]
              congr 1; omega
            have hbc_j : bdryChain[j]'hj_lt =
                ({u, vs[r]'(by omega), vs[r + 1]'hr}, {u, vs[r + 1]'hr}) := by
              have h1 : bdryChain[j]'hj_lt =
                  (rcfb_buildBdryChain u vs)[2 * r]'(by rw [hBCLen]; omega) := by
                simp only [hbc_eq, j]
              rw [h1, (hBCGet r hr_lt).1]
            dsimp only
            rw [hk_get, hbc_j]
            dsimp only
            rw [← hs2_vs, ← h_vr1]
            exact hxy12.trans (Set.pair_comm _ _)
        · let flt := K₁.tets.filter (fun t => decide (s₂ ⊆ tetFinset t))
          have hs₂_simp : K₁.isSimplexOf s₂ := ⟨⟨u, by simp [s₂]⟩, t₁, ht₁_mem, hs₂_sub⟩
          have hlen2 : flt.length = 2 := by
            rcases hFace12 s₂ hs₂_card hs₂_simp with h1 | h2
            · exact absurd ⟨hs₂_card, h1⟩ hBdry_s2
            · exact h2
          obtain ⟨t_a, t_b, hflt_eq⟩ := List.length_eq_two.mp hlen2
          have hflt_nodup : flt.Nodup := hTetsNodup.filter _
          rw [hflt_eq, List.nodup_cons] at hflt_nodup
          have hta_ne_tb : t_a ≠ t_b := fun h => hflt_nodup.1 (by simp [h])
          have ht₁_flt : t₁ ∈ flt := List.mem_filter.mpr ⟨ht₁_mem, decide_eq_true hs₂_sub⟩
          rw [hflt_eq] at ht₁_flt
          have ht₂_ex : ∃ t₂ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n,
              t₂ ≠ t₁ ∧ t₂ ∈ flt ∧ ∀ t' ∈ flt, t' = t₁ ∨ t' = t₂ := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ht₁_flt
            rcases ht₁_flt with ht1_a | ht1_b
            · refine ⟨t_b, fun h => hta_ne_tb (ht1_a.symm.trans h.symm), by rw [hflt_eq]; simp, ?_⟩
              intro t' ht'; rw [hflt_eq] at ht'
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
              rcases ht' with h' | h'
              · exact Or.inl (h'.trans ht1_a.symm)
              · exact Or.inr h'
            · refine ⟨t_a, fun h => hta_ne_tb (h.trans ht1_b), by rw [hflt_eq]; simp, ?_⟩
              intro t' ht'; rw [hflt_eq] at ht'
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
              rcases ht' with h' | h'
              · exact Or.inr h'
              · exact Or.inl (h'.trans ht1_b.symm)
          obtain ⟨t₂, ht₂_ne, ht₂_flt, hflt_two⟩ := ht₂_ex
          obtain ⟨ht₂_mem, hs₂_sub2⟩ := List.mem_filter.mp ht₂_flt
          rw [decide_eq_true_eq] at hs₂_sub2
          have hu_t₂ : u ∈ tetFinset t₂ := hs₂_sub2 (by simp [s₂])
          have hw_t₂ : w ∈ tetFinset t₂ := hs₂_sub2 (by simp [s₂])
          have hx₀_t₂ : x₀ ∈ tetFinset t₂ := hs₂_sub2 (by simp [s₂])
          have hside_t₂ : sideOfTet t₂ = b :=
            (hSideNonDisk t₁ ht₁_mem t₂ ht₂_mem hu_t₁ hu_t₂ w hw_notD hw_t₁ hw_t₂).symm.trans hside_t₁
          have ht₂_lkB : t₂ ∈ lkB := by
            simp only [lkB, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
            exact ⟨ht₂_mem, hu_t₂, hside_t₂⟩
          let r₂ : ResFlagItem K₁ := (w, s₂, t₂,
            rcfb_orientFlagTri K₁ u (simpBarycenter K₁.n {u, w})
              (simpBarycenter K₁.n s₂) (simpBarycenter K₁.n (tetFinset t₂)))
          have hr₂_mem : r₂ ∈ items :=
            (hMemItems r₂).mpr ⟨t₂, ht₂_lkB, w, hw_t₂, hwu, hw_notD, x₀, hx₀_t₂, hx₀u, hx₀w, rfl⟩
          have hr₂_ne : r₂ ≠ r₁ := fun hEq => by
            have ht_eq := congrArg (fun p : ResFlagItem K₁ => p.2.2.1) (hEq.trans hr₁_form)
            exact ht₂_ne ht_eq
          have hlt23 : ({u, w} : Finset (Fin K₁.n)).card < s₂.card := by
            rw [Finset.card_pair hwu.symm, hs₂_card]; omega
          have hr₂_edge : flagHasUndirEdge r₂.2.2.2 x y := by
            rw [hEdgePairCongr r₂.2.2.2 x y _ _ hxy12,
                hItemEdgeOrdered r₂ hr₂_mem {u, w} s₂ ⟨u, by simp⟩ hlt23]
            exact Or.inl ⟨rfl, rfl⟩
          refine ⟨r₂, hr₂_mem, hr₂_ne, hr₂_edge, ?_⟩
          intro r' hr'_mem hr'_edge
          rw [hEdgePairCongr r'.2.2.2 x y _ _ hxy12,
              hItemEdgeOrdered r' hr'_mem {u, w} s₂ ⟨u, by simp⟩ hlt23] at hr'_edge
          obtain ⟨t', ht'_lkB, w', hw'_t, hw'u, _, x', hx'_t, _, _, hr'_form⟩ :=
            (hMemItems r').mp hr'_mem
          have ht'_mem : t' ∈ K₁.tets := (List.mem_filter.mp ht'_lkB).1
          have hr'_1 := congrArg Prod.fst hr'_form
          have hr'_2 := congrArg (fun p : ResFlagItem K₁ => p.2.1) hr'_form
          have hr'_3 := congrArg (fun p : ResFlagItem K₁ => p.2.2.1) hr'_form
          dsimp only at hr'_1 hr'_2 hr'_3
          rcases hr'_edge with ⟨hlo_eq, hhi_eq⟩ | ⟨_, htet_eq⟩ | ⟨_, htet_eq⟩
          · have hw'_in : w' ∈ ({u, w} : Finset (Fin K₁.n)) := by rw [hlo_eq, hr'_1]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw'_in
            have hw'_eq : r'.1 = w := by
              rw [hr'_1]; rcases hw'_in with h_u | h_w
              · exact absurd h_u hw'u
              · exact h_w
            have hs₂_sub_t' : s₂ ⊆ tetFinset t' := by
              rw [hhi_eq, hr'_2]
              intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
              rcases hq with hqu | hqw | hqx
              · rw [hqu]; have hb := (List.mem_filter.mp ht'_lkB).2
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hb; exact hb.1
              · rw [hqw]; exact hw'_t
              · rw [hqx]; exact hx'_t
            have ht'_flt : t' ∈ flt := List.mem_filter.mpr ⟨ht'_mem, decide_eq_true hs₂_sub_t'⟩
            rcases hflt_two t' ht'_flt with ht_eq1 | ht_eq2
            · left
              exact hItemEqOfParts r' hr'_mem r₁ hr₁_mem
                (hw'_eq.trans (congrArg Prod.fst hr₁_form).symm)
                (hhi_eq.symm.trans (congrArg (fun p : ResFlagItem K₁ => p.2.1) hr₁_form).symm)
                (hr'_3.trans (ht_eq1.trans (congrArg (fun p : ResFlagItem K₁ => p.2.2.1) hr₁_form).symm))
            · right
              exact hItemEqOfParts r' hr'_mem r₂ hr₂_mem hw'_eq hhi_eq.symm (hr'_3.trans ht_eq2)
          · exfalso; have hc := congrArg Finset.card htet_eq
            rw [hs₂_card, hr'_3, hTetCard4 t' ht'_mem] at hc; omega
          · exfalso; have hc := congrArg Finset.card htet_eq
            rw [hs₂_card, hr'_3, hTetCard4 t' ht'_mem] at hc; omega
      · by_cases hx₀_D : x₀ ∈ DVerts
        · exfalso
          obtain ⟨k_rim, hk_spec, _⟩ :=
            hrs_bij t₁ ht₁_mem hside_t₁ hu_t₁ x₀ hx₀_t₁ hx₀_D hx₀u w hw_t₁ hw_notD
          let k_idx : Fin fullBdry.length := ⟨k_rim.val, by
            simp only [fullBdry, rimPairs, List.length_append, List.length_map]
            exact Nat.lt_of_lt_of_le k_rim.isLt (Nat.le_add_right _ _)⟩
          apply hNotBdry
          refine ⟨k_idx, ?_⟩
          have hk_get : fullBdry[k_idx.val]'k_idx.isLt =
              (((rimSegs u b)[k_rim.val]'k_rim.isLt).2.2.1,
               ((rimSegs u b)[k_rim.val]'k_rim.isLt).2.2.2) := by
            dsimp only [fullBdry, rimPairs, k_idx]
            rw [List.getElem_append_left (by simp)]
            simp
          have hs₂_swap : ({u, x₀, w} : Finset (Fin K₁.n)) = s₂ := hFinset3Swap u x₀ w
          dsimp only
          rw [hk_get]
          rcases hk_spec with ⟨hsa, hsb⟩ | ⟨hsa, hsb⟩
          · rw [hsa, hsb, hs₂_swap]; exact hxy23
          · rw [hsa, hsb, hs₂_swap]; exact hxy23.trans (Set.pair_comm _ _)
        · let r₂ : ResFlagItem K₁ := (x₀, {u, x₀, w}, t₁,
            rcfb_orientFlagTri K₁ u (simpBarycenter K₁.n {u, x₀})
              (simpBarycenter K₁.n {u, x₀, w}) (simpBarycenter K₁.n (tetFinset t₁)))
          have hr₂_mem : r₂ ∈ items :=
            (hMemItems r₂).mpr ⟨t₁, ht₁_lkB, x₀, hx₀_t₁, hx₀u, hx₀_D, w, hw_t₁, hwu, hx₀w.symm, rfl⟩
          have hr₂_ne : r₂ ≠ r₁ := fun hEq => by
            have hw_eq := congrArg Prod.fst (hEq.trans hr₁_form)
            exact hx₀w hw_eq
          have hlt34 : s₂.card < (tetFinset t₁).card := by
            rw [hs₂_card, hTetCard4 t₁ ht₁_mem]; omega
          have hs₂_swap : ({u, x₀, w} : Finset (Fin K₁.n)) = s₂ := hFinset3Swap u x₀ w
          have hr₂_edge : flagHasUndirEdge r₂.2.2.2 x y := by
            rw [hEdgePairCongr r₂.2.2.2 x y _ _ hxy23,
                hItemEdgeOrdered r₂ hr₂_mem s₂ (tetFinset t₁) ⟨u, by simp [s₂]⟩ hlt34]
            exact Or.inr (Or.inl ⟨hs₂_swap.symm, rfl⟩)
          refine ⟨r₂, hr₂_mem, hr₂_ne, hr₂_edge, ?_⟩
          intro r' hr'_mem hr'_edge
          rw [hEdgePairCongr r'.2.2.2 x y _ _ hxy23,
              hItemEdgeOrdered r' hr'_mem s₂ (tetFinset t₁) ⟨u, by simp [s₂]⟩ hlt34] at hr'_edge
          obtain ⟨t', ht'_lkB, w', _, hw'u, _, _, _, _, _, hr'_form⟩ := (hMemItems r').mp hr'_mem
          have ht'_mem : t' ∈ K₁.tets := (List.mem_filter.mp ht'_lkB).1
          have hr'_1 := congrArg Prod.fst hr'_form
          have hr'_2 := congrArg (fun p : ResFlagItem K₁ => p.2.1) hr'_form
          have hr'_3 := congrArg (fun p : ResFlagItem K₁ => p.2.2.1) hr'_form
          dsimp only at hr'_1 hr'_2 hr'_3
          have hc_r1 : ({u, r'.1} : Finset (Fin K₁.n)).card = 2 := by
            rw [hr'_1]; exact Finset.card_pair hw'u.symm
          rcases hr'_edge with ⟨h1, _⟩ | ⟨hs2_eq, htet_eq⟩ | ⟨h1, _⟩
          · exfalso; have hc := congrArg Finset.card h1; rw [hs₂_card, hc_r1] at hc; omega
          · have ht'_eq : r'.2.2.1 = t₁ := by
              rw [hr'_3]
              exact hTetInj t' ht'_mem t₁ ht₁_mem (by rw [← hr'_3]; exact htet_eq.symm)
            have hw'_in : w' ∈ s₂ := by rw [hs2_eq, hr'_2]; simp
            simp only [s₂, Finset.mem_insert, Finset.mem_singleton] at hw'_in
            rcases hw'_in with h_u | h_w | h_x0
            · exact absurd h_u hw'u
            · left
              exact hItemEqOfParts r' hr'_mem r₁ hr₁_mem
                (hr'_1.trans (h_w.trans (congrArg Prod.fst hr₁_form).symm))
                (hs2_eq.symm.trans (congrArg (fun p : ResFlagItem K₁ => p.2.1) hr₁_form).symm)
                (ht'_eq.trans (congrArg (fun p : ResFlagItem K₁ => p.2.2.1) hr₁_form).symm)
            · right
              exact hItemEqOfParts r' hr'_mem r₂ hr₂_mem
                (hr'_1.trans h_x0) (hs2_eq.symm.trans hs₂_swap.symm) ht'_eq
          · exfalso; have hc := congrArg Finset.card h1; rw [hs₂_card, hc_r1] at hc; omega
      · have hdiff1 : (tetFinset t₁ \ s₂).card = 1 := by
          rw [Finset.card_sdiff_of_subset hs₂_sub, hTetCard4 t₁ ht₁_mem, hs₂_card]
        obtain ⟨y₀, hy₀_eq⟩ := Finset.card_eq_one.mp hdiff1
        have hy₀_mem_sd : y₀ ∈ tetFinset t₁ \ s₂ := by rw [hy₀_eq]; simp
        obtain ⟨hy₀_t₁, hy₀_not_s₂⟩ := Finset.mem_sdiff.mp hy₀_mem_sd
        have hy₀u : y₀ ≠ u := fun h => hy₀_not_s₂ (by simp [s₂, h])
        have hy₀w : y₀ ≠ w := fun h => hy₀_not_s₂ (by simp [s₂, h])
        have hy₀x : y₀ ≠ x₀ := fun h => hy₀_not_s₂ (by simp [s₂, h])
        have htet₁_eq : tetFinset t₁ = {u, w, x₀, y₀} := by
          have hun := Finset.union_sdiff_of_subset hs₂_sub
          rw [hy₀_eq] at hun
          rw [← hun]
          ext q
          simp only [s₂, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ((rfl | rfl | rfl) | rfl) <;> simp
          · rintro (rfl | rfl | rfl | rfl) <;> simp
        let r₂ : ResFlagItem K₁ := (w, {u, w, y₀}, t₁,
          rcfb_orientFlagTri K₁ u (simpBarycenter K₁.n {u, w})
            (simpBarycenter K₁.n {u, w, y₀}) (simpBarycenter K₁.n (tetFinset t₁)))
        have hr₂_mem : r₂ ∈ items :=
          (hMemItems r₂).mpr ⟨t₁, ht₁_lkB, w, hw_t₁, hwu, hw_notD, y₀, hy₀_t₁, hy₀u, hy₀w, rfl⟩
        have hr₂_ne : r₂ ≠ r₁ := fun hEq => by
          have hs_eq : ({u, w, y₀} : Finset (Fin K₁.n)) = s₂ :=
            congrArg (fun p : ResFlagItem K₁ => p.2.1) (hEq.trans hr₁_form)
          have : y₀ ∈ s₂ := by rw [← hs_eq]; simp
          exact hy₀_not_s₂ this
        have hlt24 : ({u, w} : Finset (Fin K₁.n)).card < (tetFinset t₁).card := by
          rw [Finset.card_pair hwu.symm, hTetCard4 t₁ ht₁_mem]; omega
        have hr₂_edge : flagHasUndirEdge r₂.2.2.2 x y := by
          rw [hEdgePairCongr r₂.2.2.2 x y _ _ hxy13,
              hItemEdgeOrdered r₂ hr₂_mem {u, w} (tetFinset t₁) ⟨u, by simp⟩ hlt24]
          exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        refine ⟨r₂, hr₂_mem, hr₂_ne, hr₂_edge, ?_⟩
        intro r' hr'_mem hr'_edge
        rw [hEdgePairCongr r'.2.2.2 x y _ _ hxy13,
            hItemEdgeOrdered r' hr'_mem {u, w} (tetFinset t₁) ⟨u, by simp⟩ hlt24] at hr'_edge
        obtain ⟨t', ht'_lkB, w', _, hw'u, _, x', hx'_t, hx'u, hx'w', hr'_form⟩ :=
          (hMemItems r').mp hr'_mem
        have ht'_mem : t' ∈ K₁.tets := (List.mem_filter.mp ht'_lkB).1
        have hr'_1 := congrArg Prod.fst hr'_form
        have hr'_2 := congrArg (fun p : ResFlagItem K₁ => p.2.1) hr'_form
        have hr'_3 := congrArg (fun p : ResFlagItem K₁ => p.2.2.1) hr'_form
        dsimp only at hr'_1 hr'_2 hr'_3
        have hc_r2 : r'.2.1.card = 3 := by
          rw [hr'_2, Finset.card_insert_of_notMem (by simp [hw'u.symm, hx'u.symm]),
              Finset.card_insert_of_notMem (by simp [hx'w'.symm]), Finset.card_singleton]
        rcases hr'_edge with ⟨_, hhi⟩ | ⟨hlo, _⟩ | ⟨hlo_eq, htet_eq⟩
        · exfalso; have hc := congrArg Finset.card hhi
          rw [hTetCard4 t₁ ht₁_mem, hc_r2] at hc; omega
        · exfalso; have hc := congrArg Finset.card hlo
          rw [Finset.card_pair hwu.symm, hc_r2] at hc; omega
        · have ht'_eq : t' = t₁ :=
            hTetInj t' ht'_mem t₁ ht₁_mem (by rw [← hr'_3]; exact htet_eq.symm)
          have hw'_in : w' ∈ ({u, w} : Finset (Fin K₁.n)) := by rw [hlo_eq, hr'_1]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw'_in
          have hw'_eq : w' = w := by
            rcases hw'_in with h_u | h_w
            · exact absurd h_u hw'u
            · exact h_w
          have hx'_in : x' ∈ ({u, w, x₀, y₀} : Finset (Fin K₁.n)) := by
            rw [← htet₁_eq, ← ht'_eq]; exact hx'_t
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx'_in
          rcases hx'_in with h_u | h_w | h_x0 | h_y0
          · exact absurd h_u hx'u
          · exact absurd (h_w.trans hw'_eq.symm) hx'w'
          · left
            exact hItemEqOfParts r' hr'_mem r₁ hr₁_mem
              (hr'_1.trans (hw'_eq.trans (congrArg Prod.fst hr₁_form).symm))
              (by rw [hr'_2, hw'_eq, h_x0]
                  exact (congrArg (fun p : ResFlagItem K₁ => p.2.1) hr₁_form).symm)
              (hr'_3.trans (ht'_eq.trans (congrArg (fun p : ResFlagItem K₁ => p.2.2.1) hr₁_form).symm))
          · right
            exact hItemEqOfParts r' hr'_mem r₂ hr₂_mem
              (hr'_1.trans hw'_eq)
              (by rw [hr'_2, hw'_eq, h_y0])
              (hr'_3.trans ht'_eq)
    · 
      intro z hz_R
      constructor
      · rintro ⟨f_b, hfb_bdry, hz_fb_car⟩
        obtain ⟨r, hr_mem, hz_hull⟩ := Set.mem_iUnion₂.mp hz_R
        obtain ⟨t₁, ht₁_lkB, w, hw_t₁, hwu, hw_notD, x₀, hx₀_t₁, hx₀u, hx₀w, rfl⟩ :=
          (hMemItems r).mp hr_mem
        have ht₁_mem : t₁ ∈ K₁.tets := (List.mem_filter.mp ht₁_lkB).1
        have hb_and := (List.mem_filter.mp ht₁_lkB).2
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb_and
        obtain ⟨hu_t₁, hside_t₁⟩ := hb_and
        let s₂ : Finset (Fin K₁.n) := {u, w, x₀}
        have hs₂_card : s₂.card = 3 := by
          dsimp only [s₂]
          rw [Finset.card_insert_of_notMem (by simp [hwu.symm, hx₀u.symm]),
              Finset.card_insert_of_notMem (by simp [hx₀w.symm]), Finset.card_singleton]
        let b₁ := simpBarycenter K₁.n {u, w}
        let b₂ := simpBarycenter K₁.n s₂
        let b₃ := simpBarycenter K₁.n (tetFinset t₁)
        have hfTri_verts : flagTriVerts (rcfb_orientFlagTri K₁ u b₁ b₂ b₃) =
            ({b₁, b₂, b₃} : Set (Fin K₁.n → ℝ)) := by
          unfold rcfb_orientFlagTri
          split_ifs
          · rfl
          · ext q; simp only [flagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor
            · rintro (rfl | rfl | rfl) <;> simp
            · rintro (rfl | rfl | rfl) <;> simp
        dsimp only at hz_hull
        unfold flagTriHull at hz_hull
        rw [hfTri_verts] at hz_hull
        obtain ⟨lam₁, lam₂, lam₃, hlam₁, hlam₂, hlam₃, hlam_sum, hz_eq⟩ :=
          hConv3 b₁ b₂ b₃ z hz_hull
        have hcard_uw : ({u, w} : Finset (Fin K₁.n)).card = 2 := Finset.card_pair hwu.symm
        have hcard_t1 : (tetFinset t₁).card = 4 := hTetCard4 t₁ ht₁_mem
        have hz_eval : ∀ q : Fin K₁.n, z q =
            lam₁ * (if q ∈ ({u, w} : Finset _) then (1 / 2 : ℝ) else 0) +
            lam₂ * (if q ∈ s₂ then (1 / 3 : ℝ) else 0) +
            lam₃ * (if q ∈ tetFinset t₁ then (1 / 4 : ℝ) else 0) := by
          intro q
          rw [hz_eq]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, b₁, b₂, b₃, simpBarycenter,
            hcard_uw, hs₂_card, hcard_t1]
          norm_num
        have hzu_pos : 0 < z u := by
          rw [hz_eval u, if_pos (by simp), if_pos (by simp [s₂]), if_pos hu_t₁]
          linarith
        have hzw_pos : 0 < z w := by
          rw [hz_eval w, if_pos (by simp), if_pos (by simp [s₂]), if_pos hw_t₁]
          linarith
        have hu_fb : u ∈ f_b := by
          by_contra hnu; have := hz_fb_car.2.2 u hnu; linarith
        have hw_fb : w ∈ f_b := by
          by_contra hnw; have := hz_fb_car.2.2 w hnw; linarith
        have hmax : max (|(qPos u).1|) (|(qPos u).2|) = 1 :=
          (hBdryVertIff u hu).mp ⟨f_b, hfb_bdry, hu_fb⟩
        have hbc_eq : bdryChain = rcfb_buildBdryChain u vs := hBdryEqOfMax hmax
        obtain ⟨_, _, _, hvs_0_D, hvs_L_D, _, _, _, hvs_exh⟩ := hArcWalk hmax hne_rs
        have hlam3_zero : lam₃ = 0 := by
          rcases eq_or_lt_of_le hlam₃ with h0 | hpos3
          · exact h0.symm
          · exfalso
            have hSub_t1 : tetFinset t₁ ⊆ f_b := by
              intro q hq
              have hzq_pos : 0 < z q := by
                rw [hz_eval q, if_pos hq]
                have h1 : 0 ≤ lam₁ * (if q ∈ ({u, w} : Finset _) then (1 / 2 : ℝ) else 0) := by
                  split_ifs <;> linarith
                have h2 : 0 ≤ lam₂ * (if q ∈ s₂ then (1 / 3 : ℝ) else 0) := by
                  split_ifs <;> linarith
                linarith
              by_contra hnq
              have := hz_fb_car.2.2 q hnq
              linarith
            have hle := Finset.card_le_card hSub_t1
            rw [hcard_t1, hfb_bdry.1] at hle
            omega
        obtain ⟨t_b, htb_mem, hfb_sub, _⟩ := hBdryUniqueTet f_b hfb_bdry
        have hu_tb : u ∈ tetFinset t_b := hfb_sub hu_fb
        have hw_tb : w ∈ tetFinset t_b := hfb_sub hw_fb
        have hside_tb : sideOfTet t_b = b :=
          (hSideNonDisk t₁ ht₁_mem t_b htb_mem hu_t₁ hu_tb w hw_notD hw_t₁ hw_tb).symm.trans hside_t₁
        obtain ⟨r_idx, hr_idx, hfb_eq⟩ :=
          hvs_exh f_b t_b htb_mem hfb_bdry hu_fb hfb_sub hside_tb
        have hb2_fb : lam₂ • b₂ = lam₂ • simpBarycenter K₁.n f_b := by
          rcases eq_or_lt_of_le hlam₂ with rfl | hpos2
          · simp
          · have hs2_sub_fb : s₂ ⊆ f_b := by
              intro q hq
              have hzq_pos : 0 < z q := by
                rw [hz_eval q, if_pos hq]
                have h1 : 0 ≤ lam₁ * (if q ∈ ({u, w} : Finset _) then (1 / 2 : ℝ) else 0) := by
                  split_ifs <;> linarith
                have h3 : 0 ≤ lam₃ * (if q ∈ tetFinset t₁ then (1 / 4 : ℝ) else 0) := by
                  split_ifs <;> linarith
                linarith
              by_contra hnq
              have := hz_fb_car.2.2 q hnq
              linarith
            have hs2_eq_fb : s₂ = f_b :=
              Finset.eq_of_subset_of_card_le hs2_sub_fb (by rw [hs₂_card, hfb_bdry.1])
            dsimp only [b₂]
            rw [hs2_eq_fb]
        have hz_comb : lam₁ • simpBarycenter K₁.n {u, w} + lam₂ • simpBarycenter K₁.n f_b = z := by
          rw [hz_eq, hlam3_zero, zero_smul, add_zero, ← hb2_fb]
        have hlam12_sum : lam₁ + lam₂ = 1 := by linarith
        have hw_in_r : w ∈ ({u, vs[r_idx]'(by omega), vs[r_idx + 1]'hr_idx} : Finset (Fin K₁.n)) :=
          hfb_eq ▸ hw_fb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in_r
        rcases hw_in_r with h_u | h_vr | h_vr1
        · exact absurd h_u hwu
        · have hr_ne0 : r_idx ≠ 0 := by
            intro hr0; subst hr0; rw [h_vr] at hw_notD; exact hw_notD (hvs_0_D (by omega))
          let m := r_idx - 1
          have hm_lt : m < vs.length - 2 := by omega
          have he_mem : ({u, w}, f_b) ∈ bdryChain := by
            rw [hbc_eq]
            have hget := (hBCGet m hm_lt).2
            have hv1 : vs[m + 1]'(by omega) = w := by
              rw [h_vr]; congr 1; omega
            have hv2 : vs[m + 2]'(by omega) = vs[r_idx + 1]'hr_idx := by congr 1; omega
            have hpair : (rcfb_buildBdryChain u vs)[2 * m + 1]'(by rw [hBCLen]; omega) =
                ({u, w}, f_b) := by
              rw [hget, hv1, hv2, hfb_eq, ← h_vr]
            rw [← hpair]
            exact List.getElem_mem _
          exact ⟨({u, w}, f_b), he_mem, ⟨lam₁, lam₂, hlam₁, hlam₂, hlam12_sum, hz_comb⟩⟩
        · have hr1_ne_end : r_idx + 1 ≠ vs.length - 1 := by
            intro hrend
            have hv_eq : vs[r_idx + 1]'hr_idx = vs[vs.length - 1]'(by omega) := by congr 1
            rw [h_vr1, hv_eq] at hw_notD
            exact hw_notD (hvs_L_D (by omega))
          have hr_lt : r_idx < vs.length - 2 := by omega
          have he_mem : (f_b, {u, w}) ∈ bdryChain := by
            rw [hbc_eq]
            have hget := (hBCGet r_idx hr_lt).1
            have hpair : (rcfb_buildBdryChain u vs)[2 * r_idx]'(by rw [hBCLen]; omega) =
                (f_b, {u, w}) := by
              rw [hget, hfb_eq, ← h_vr1]
            rw [← hpair]
            exact List.getElem_mem _
          refine ⟨(f_b, {u, w}), he_mem, ⟨lam₂, lam₁, hlam₂, hlam₁, by linarith, ?_⟩⟩
          rw [add_comm]
          exact hz_comb
      · rintro ⟨e, he_bc, hz_seg⟩
        have hmax : max (|(qPos u).1|) (|(qPos u).2|) = 1 := by
          by_contra hne1
          rw [hBdry14 (lt_of_le_of_ne hMaxLe1 hne1)] at he_bc
          exact List.not_mem_nil he_bc
        have hbc_eq : bdryChain = rcfb_buildBdryChain u vs := hBdryEqOfMax hmax
        obtain ⟨_, _, _, _, _, _, _, hvs_faces, _⟩ := hArcWalk hmax hne_rs
        rw [hbc_eq, hBuildBCEq, List.mem_flatMap] at he_bc
        obtain ⟨m, _, hm_two⟩ := he_bc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_two
        rcases hm_two with rfl | rfl
        · let F_m : Finset (Fin K₁.n) := {u, vs[m.val]'(by omega), vs[m.val + 1]'(by omega)}
          have hBdry_Fm := (hvs_faces m.val (by omega)).1
          have h1 : simpBarycenter K₁.n F_m ∈ simplexCarrier K₁.n F_m :=
            hBaryMemSimplex F_m F_m ⟨u, by simp [F_m]⟩ Finset.Subset.rfl
          have h2 : simpBarycenter K₁.n {u, vs[m.val + 1]'(by omega)} ∈ simplexCarrier K₁.n F_m :=
            hBaryMemSimplex _ F_m ⟨u, by simp⟩ (by
              intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
              rcases hq with rfl | rfl <;> simp [F_m])
          exact ⟨F_m, hBdry_Fm, (hSimplexConvex F_m).segment_subset h1 h2 hz_seg⟩
        · let F_m1 : Finset (Fin K₁.n) := {u, vs[m.val + 1]'(by omega), vs[m.val + 2]'(by omega)}
          have hBdry_Fm1 := (hvs_faces (m.val + 1) (by omega)).1
          have h1 : simpBarycenter K₁.n {u, vs[m.val + 1]'(by omega)} ∈ simplexCarrier K₁.n F_m1 :=
            hBaryMemSimplex _ F_m1 ⟨u, by simp⟩ (by
              intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
              rcases hq with rfl | rfl <;> simp [F_m1])
          have h2 : simpBarycenter K₁.n F_m1 ∈ simplexCarrier K₁.n F_m1 :=
            hBaryMemSimplex F_m1 F_m1 ⟨u, by simp [F_m1]⟩ Finset.Subset.rfl
          exact ⟨F_m1, hBdry_Fm1, (hSimplexConvex F_m1).segment_subset h1 h2 hz_seg⟩

  
  let resFlags : Fin K₁.n → Bool → List (ResFlagItem K₁) := rcfb_buildResFlags K₁ DVerts sideOfTet
  let vsOf : Fin K₁.n → Bool → List (Fin K₁.n) := fun u b =>
    @dite _ (u ∈ DVerts ∧ max (|(qPos u).1|) (|(qPos u).2|) = 1)
      (Classical.propDecidable _) (fun h => Classical.choose (hs2 u h.1 b h.2)) (fun _ => [])
  let bdryChain : Fin K₁.n → Bool → List (Finset (Fin K₁.n) × Finset (Fin K₁.n)) := fun u b =>
    @ite _ (max (|(qPos u).1|) (|(qPos u).2|) = 1)
      (Classical.propDecidable _) (rcfb_buildBdryChain u (vsOf u b)) []
  refine ⟨resFlags, bdryChain, ?_⟩
  intro u hu b
  obtain ⟨hItemsNodup, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10⟩ := hs1 u hu b
  have hArcWalk : max (|(qPos u).1|) (|(qPos u).2|) = 1 →
      ∀ hne : 0 < (rimSegs u b).length,
        RCFB_ValidBdryArcWalk K₁ DVerts sideOfTet
          ((rimSegs u b)[0]'hne).2.2.1
          ((rimSegs u b)[(rimSegs u b).length - 1]'(Nat.sub_lt hne Nat.zero_lt_one)).2.2.2
          u b (vsOf u b) := by
    intro hmax
    have hvs_eq : vsOf u b = Classical.choose (hs2 u hu b hmax) := by
      dsimp only [vsOf]
      split_ifs with h
      · rfl
      · exact absurd ⟨hu, hmax⟩ h
    rw [hvs_eq]
    exact Classical.choose_spec (hs2 u hu b hmax)
  obtain ⟨hc11, hc12, hc13, hc14, hc15, hc16, hc17, hc18⟩ :=
    hs3 u hu b (vsOf u b) hItemsNodup hArcWalk
  exact ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10,
    hc11, hc12, hc13, hc14, hc15, hc16, hc17, hc18⟩


theorem cone_plane_slicing_and_2d_chart_projection : PuncturedCubeChartSpec →
    ∀ (K₁ : CombMan3)
      (DVerts : Finset (Fin K₁.n))
      (qPos : Fin K₁.n → ℝ × ℝ)
      (sideOfTet : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool)
      (puncData : Fin K₁.n → Bool → R3 × Fin 3 × ℝ × ℝ × ℝ)
      (rimSegs : Fin K₁.n → Bool →
        List ((ℝ × ℝ) × (ℝ × ℝ) × Finset (Fin K₁.n) × Finset (Fin K₁.n)))
      (resFlags : Fin K₁.n → Bool → List (ResFlagItem K₁))
      (bdryChain : Fin K₁.n → Bool → List (Finset (Fin K₁.n) × Finset (Fin K₁.n))),
      (∀ u ∈ DVerts, ∀ b : Bool,
        ResidualCapComplexData K₁ DVerts qPos sideOfTet puncData rimSegs u b
          (resFlags u b) (bdryChain u b)) →
      ∃ (alphas : Fin K₁.n → Bool → List (List ℝ))
        (Q_hat : Fin K₁.n → Bool → List (ℝ × ℝ))
        (P_list : Fin K₁.n → Bool → List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
        (Θ_inv : Fin K₁.n → Bool → (ℝ × ℝ) → (Fin K₁.n → ℝ)),
        ∀ u ∈ DVerts, ∀ b : Bool,
          ConeSlicedChartData K₁ rimSegs u b (resFlags u b) (bdryChain u b)
            (alphas u b) (Q_hat u b) (P_list u b) (Θ_inv u b) :=
by
  classical
  have hFlatMapSing : ∀ {α β : Type} (l : List α) (f : α → β),
      l.flatMap (fun x => [f x]) = l.map f := by
    intro α β l f
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  have hHullEq : ∀ {n : ℕ} (T : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)),
      zhFlagTriHull T = flagTriHull T := fun _ => rfl
  intro hChart K₁ DVerts qPos sideOfTet puncData rimSegs resFlags bdryChain hRes
  have hSingle : ∀ u ∈ DVerts, ∀ b : Bool,
      ∃ (alphas_ub : List (List ℝ))
        (Q_ub : List (ℝ × ℝ))
        (P_ub : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
        (Θ_ub : ℝ × ℝ → (Fin K₁.n → ℝ)),
        ConeSlicedChartData K₁ rimSegs u b (resFlags u b) (bdryChain u b)
          alphas_ub Q_ub P_ub Θ_ub := by
    intro u hu b
    let q_c := (puncData u b).1
    let i₀ := (puncData u b).2.1
    let σ₀ := (puncData u b).2.2.1
    let ρ := (puncData u b).2.2.2.1
    let η := (puncData u b).2.2.2.2
    let S_dom := plCubeBdry ρ \ cubeFacePatchOpen ρ i₀ σ₀ q_c η
    let rimPairs := (rimSegs u b).map (fun s => (s.2.2.1, s.2.2.2))
    let fullBdry := rimPairs ++ bdryChain u b
    let items := resFlags u b
    let R_car : Set (Fin K₁.n → ℝ) := ⋃ r ∈ items, flagTriHull r.2.2.2
    obtain ⟨hρ, hσ₀, hqc_bdry, hqc_i₀, hη, hqc_eta, hItems_ne, hItems_props,
      hInjProj, hItems_conf, hFull_ge3, hV0_nodup, hFull_chain, _, _,
      hBdry_edge1, hInt_edge2, _⟩ := hRes u hu b
    obtain ⟨piChart, piInv, conePlanes, _, _, _, _, hChartLeft, _, hChartCone⟩ :=
      hChart ρ i₀ σ₀ q_c η hρ hσ₀ hqc_bdry hqc_i₀ hη hqc_eta
    let geomLin : (Fin K₁.n → ℝ) →ₗ[ℝ] R3 := {
      toFun := K₁.geomMap
      map_add' := fun x y => by
        simp only [CombMan3.geomMap, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [CombMan3.geomMap, Pi.smul_apply, smul_eq_mul, mul_smul,
          RingHom.id_apply, Finset.smul_sum]
    }
    let Φ : (Fin K₁.n → ℝ) →ᵃ[ℝ] R3 :=
      geomLin.toAffineMap + AffineMap.const ℝ (Fin K₁.n → ℝ) (- K₁.pos u)
    have hΦ_eval : ∀ z : Fin K₁.n → ℝ, Φ z = K₁.geomMap z - K₁.pos u := by
      intro z
      simp [Φ, geomLin, sub_eq_add_neg]
      rfl
    let T_orig : List ((Fin K₁.n → ℝ) × (Fin K₁.n → ℝ) × (Fin K₁.n → ℝ)) :=
      items.map (fun r => r.2.2.2)
    let V₀ : List (Fin K₁.n → ℝ) :=
      fullBdry.map (fun e => simpBarycenter K₁.n e.1)
    let alphas₀ : List (List ℝ) :=
      List.replicate V₀.length ([0] : List ℝ)
    have hV₀_len : V₀.length = fullBdry.length := List.length_map _
    have hV₀_ge3 : 3 ≤ V₀.length := by rw [hV₀_len]; exact hFull_ge3
    have hV₀_pos : 0 < V₀.length := by omega
    have hTorig_len : T_orig.length = items.length := List.length_map _
    have hV₀_next : ∀ k : Fin fullBdry.length,
        V₀[(k.val + 1) % V₀.length]'(Nat.mod_lt _ hV₀_pos) =
          simpBarycenter K₁.n (fullBdry[k.val]'k.isLt).2 := by
      intro k
      have hk_mod : (k.val + 1) % (List.map (fun e => simpBarycenter K₁.n e.1) fullBdry).length =
          (k.val + 1) % fullBdry.length := by
        rw [List.length_map]
      dsimp only [V₀]
      rw [List.getElem_map]
      simp only [hk_mod]
      exact congrArg (simpBarycenter K₁.n) ((hFull_chain k).2).symm
    have hB₀_eq : zhcpsFlatBdryPairs V₀ alphas₀ =
        (List.finRange V₀.length).map (fun j =>
          (V₀[j.val]'j.isLt,
           V₀[(j.val + 1) % V₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))) := by
      dsimp only [zhcpsFlatBdryPairs]
      have hCong : (List.finRange V₀.length).flatMap (fun j =>
          zhcpsSegPairs (V₀[j.val]'j.isLt)
            (V₀[(j.val + 1) % V₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))
            (alphas₀.getD j.val [0])) =
          (List.finRange V₀.length).flatMap (fun j =>
            [(V₀[j.val]'j.isLt,
              V₀[(j.val + 1) % V₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))]) := by
        refine List.flatMap_congr (fun j _ => ?_)
        have hj_a : j.val < alphas₀.length := by simp [alphas₀, j.isLt]
        rw [List.getD_eq_getElem _ _ hj_a]
        simp [alphas₀, zhcpsSegPairs]
      rw [hCong]
      exact hFlatMapSing (List.finRange V₀.length) (fun j =>
        (V₀[j.val]'j.isLt,
         V₀[(j.val + 1) % V₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))))
    have hInit : ZHCPSMeshState Φ T_orig V₀ [] T_orig alphas₀ := by
      refine ⟨?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · intro hnil
        exact hItems_ne (List.map_eq_nil_iff.mp hnil)
      · exact List.length_replicate
      · intro ts hts
        rw [List.eq_of_mem_replicate hts]
        refine ⟨by simp, fun _ => rfl, fun m hm => by simp at hm, ?_⟩
        intro t ht
        rw [List.mem_singleton.mp ht]
        exact ⟨le_rfl, zero_lt_one⟩
      · intro S hS
        rcases List.mem_map.mp hS with ⟨r, hr, rfl⟩
        refine ⟨⟨r.2.2.2, List.mem_map_of_mem hr, Set.Subset.rfl⟩, ?_, fun _ hmem => False.elim (List.not_mem_nil hmem)⟩
        rw [hΦ_eval, hΦ_eval, hΦ_eval]
        exact (hItems_props r hr).2.2.2.2.2.2.2.1
      · intro i j
        let i' : Fin items.length := ⟨i.val, by rw [← hTorig_len]; exact i.isLt⟩
        let j' : Fin items.length := ⟨j.val, by rw [← hTorig_len]; exact j.isLt⟩
        have hTi : T_orig[i.val]'i.isLt = (items[i'.val]'i'.isLt).2.2.2 := List.getElem_map _
        have hTj : T_orig[j.val]'j.isLt = (items[j'.val]'j'.isLt).2.2.2 := List.getElem_map _
        simp only [hTi, hTj]
        refine ⟨(hItems_conf i' j').2.1, fun hij => (hItems_conf i' j').2.2 ?_⟩
        intro hEq
        have hval := congrArg Fin.val hEq
        dsimp only [i', j'] at hval
        exact hij (Fin.ext hval)
      · intro k₁ k₂ hk_ne hSetEq
        have hB₀_len : (zhcpsFlatBdryPairs V₀ alphas₀).length = V₀.length := by
          rw [hB₀_eq]; simp
        have hk₁_lt : k₁.val < V₀.length := by rw [← hB₀_len]; exact k₁.isLt
        have hk₂_lt : k₂.val < V₀.length := by rw [← hB₀_len]; exact k₂.isLt
        have hElem₁ : (zhcpsFlatBdryPairs V₀ alphas₀)[k₁.val]'k₁.isLt =
            (V₀[k₁.val]'hk₁_lt, V₀[(k₁.val + 1) % V₀.length]'(Nat.mod_lt _ hV₀_pos)) := by
          simp [hB₀_eq]
        have hElem₂ : (zhcpsFlatBdryPairs V₀ alphas₀)[k₂.val]'k₂.isLt =
            (V₀[k₂.val]'hk₂_lt, V₀[(k₂.val + 1) % V₀.length]'(Nat.mod_lt _ hV₀_pos)) := by
          simp [hB₀_eq]
        rw [hElem₁, hElem₂] at hSetEq
        dsimp only at hSetEq
        have hmem₁ : V₀[k₁.val]'hk₁_lt ∈
            ({V₀[k₂.val]'hk₂_lt, V₀[(k₂.val + 1) % V₀.length]'(Nat.mod_lt _ hV₀_pos)} :
              Set (Fin K₁.n → ℝ)) := by
          rw [← hSetEq]; simp
        have hmem₂ : V₀[(k₁.val + 1) % V₀.length]'(Nat.mod_lt _ hV₀_pos) ∈
            ({V₀[k₂.val]'hk₂_lt, V₀[(k₂.val + 1) % V₀.length]'(Nat.mod_lt _ hV₀_pos)} :
              Set (Fin K₁.n → ℝ)) := by
          rw [← hSetEq]; simp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem₁ hmem₂
        rcases hmem₁ with h11 | h12
        · have heq := (List.Nodup.getElem_inj_iff hV0_nodup).mp h11
          exact hk_ne (Fin.ext heq)
        · have heq1 := (List.Nodup.getElem_inj_iff hV0_nodup).mp h12
          rcases hmem₂ with h21 | h22
          · have heq2 := (List.Nodup.getElem_inj_iff hV0_nodup).mp h21
            by_cases hc1 : k₁.val + 1 < V₀.length <;> by_cases hc2 : k₂.val + 1 < V₀.length
            · rw [Nat.mod_eq_of_lt hc1] at heq2
              rw [Nat.mod_eq_of_lt hc2] at heq1
              omega
            · have hk2_last : k₂.val + 1 = V₀.length := by omega
              rw [Nat.mod_eq_of_lt hc1] at heq2
              rw [hk2_last, Nat.mod_self] at heq1
              omega
            · have hk1_last : k₁.val + 1 = V₀.length := by omega
              rw [hk1_last, Nat.mod_self] at heq2
              rw [Nat.mod_eq_of_lt hc2] at heq1
              omega
            · have hk1_last : k₁.val + 1 = V₀.length := by omega
              rw [hk1_last, Nat.mod_self] at heq2
              omega
          · have heq2 := (List.Nodup.getElem_inj_iff hV0_nodup).mp h22
            rw [← heq1] at heq2
            by_cases hc1 : k₁.val + 1 < V₀.length
            · rw [Nat.mod_eq_of_lt hc1] at heq2; omega
            · have hk1_last : k₁.val + 1 = V₀.length := by omega
              rw [hk1_last, Nat.mod_self] at heq2; omega
      · intro k
        have hB₀_len : (zhcpsFlatBdryPairs V₀ alphas₀).length = V₀.length := by
          rw [hB₀_eq]; simp
        have hk_v : k.val < V₀.length := by rw [← hB₀_len]; exact k.isLt
        have hk_f : k.val < fullBdry.length := by rwa [← hV₀_len]
        let kf : Fin fullBdry.length := ⟨k.val, hk_f⟩
        have hElem : (zhcpsFlatBdryPairs V₀ alphas₀)[k.val]'k.isLt =
            (simpBarycenter K₁.n (fullBdry[kf.val]'kf.isLt).1,
             simpBarycenter K₁.n (fullBdry[kf.val]'kf.isLt).2) := by
          have h1 : (zhcpsFlatBdryPairs V₀ alphas₀)[k.val]'k.isLt =
              (V₀[k.val]'hk_v, V₀[(k.val + 1) % V₀.length]'(Nat.mod_lt _ hV₀_pos)) := by
            simp [hB₀_eq]
          rw [h1, hV₀_next kf]
          exact Prod.ext (List.getElem_map _) rfl
        dsimp only
        rw [hElem]
        refine ⟨?_, ?_⟩
        · intro hEqV
          have hV_eq : V₀[k.val]'hk_v = V₀[(k.val + 1) % V₀.length]'(Nat.mod_lt _ hV₀_pos) := by
            calc V₀[k.val]'hk_v
                = simpBarycenter K₁.n (fullBdry[kf.val]'kf.isLt).1 := List.getElem_map _
              _ = simpBarycenter K₁.n (fullBdry[kf.val]'kf.isLt).2 := hEqV
              _ = V₀[(k.val + 1) % V₀.length]'(Nat.mod_lt _ hV₀_pos) := (hV₀_next kf).symm
          have hEqIdx : k.val = (k.val + 1) % V₀.length :=
            (List.Nodup.getElem_inj_iff hV0_nodup).mp hV_eq
          by_cases hc : k.val + 1 < V₀.length
          · rw [Nat.mod_eq_of_lt hc] at hEqIdx; omega
          · have hlast : k.val + 1 = V₀.length := by omega
            rw [hlast, Nat.mod_self] at hEqIdx; omega
        · obtain ⟨idx₀, hidx₀, huniq₀⟩ := hBdry_edge1 kf
          refine ⟨⟨idx₀.val, by rw [hTorig_len]; exact idx₀.isLt⟩, ?_, ?_⟩
          · dsimp only [T_orig]
            rw [List.getElem_map]
            exact hidx₀
          · intro idx₁ hidx₁
            dsimp only [T_orig] at hidx₁
            rw [List.getElem_map] at hidx₁
            have hEqFin := huniq₀ ⟨idx₁.val, by rw [← hTorig_len]; exact idx₁.isLt⟩ hidx₁
            have hval : idx₁.val = idx₀.val := congrArg Fin.val hEqFin
            exact Fin.ext hval
      · intro idx x y hxy hEdge hNotB
        let idx' : Fin items.length := ⟨idx.val, by rw [← hTorig_len]; exact idx.isLt⟩
        have hEdge' : flagHasUndirEdge ((items[idx'.val]'idx'.isLt).2.2.2) x y := by
          dsimp only [T_orig] at hEdge
          rwa [List.getElem_map] at hEdge
        have hNotFull : ¬ ∃ k : Fin fullBdry.length,
            let e := fullBdry[k.val]'k.isLt
            ({x, y} : Set (Fin K₁.n → ℝ)) = {simpBarycenter K₁.n e.1, simpBarycenter K₁.n e.2} := by
          rintro ⟨kf, hkf⟩
          apply hNotB
          have hB₀_len : (zhcpsFlatBdryPairs V₀ alphas₀).length = fullBdry.length := by
            rw [hB₀_eq, List.length_map, List.length_finRange, hV₀_len]
          let kb : Fin (zhcpsFlatBdryPairs V₀ alphas₀).length :=
            ⟨kf.val, by rw [hB₀_len]; exact kf.isLt⟩
          refine ⟨kb, ?_⟩
          have hElem : (zhcpsFlatBdryPairs V₀ alphas₀)[kb.val]'kb.isLt =
              (simpBarycenter K₁.n (fullBdry[kf.val]'kf.isLt).1,
               simpBarycenter K₁.n (fullBdry[kf.val]'kf.isLt).2) := by
            have hk_v : kb.val < V₀.length := by rw [hV₀_len]; exact kf.isLt
            have h1 : (zhcpsFlatBdryPairs V₀ alphas₀)[kb.val]'kb.isLt =
                (V₀[kb.val]'hk_v, V₀[(kb.val + 1) % V₀.length]'(Nat.mod_lt _ hV₀_pos)) := by
              simp [hB₀_eq]
            rw [h1, hV₀_next kf]
            exact Prod.ext (List.getElem_map _) rfl
          rw [hElem]
          exact hkf
        obtain ⟨idx₂', ⟨hne₂, hEdge₂⟩, huniq₂⟩ := hInt_edge2 idx' x y hxy hEdge' hNotFull
        refine ⟨⟨idx₂'.val, by rw [hTorig_len]; exact idx₂'.isLt⟩, ⟨?_, ?_⟩, ?_⟩
        · intro hEq
          have hval : idx₂'.val = idx.val := congrArg Fin.val hEq
          exact hne₂ (Fin.ext hval)
        · dsimp only [T_orig]
          rw [List.getElem_map]
          exact hEdge₂
        · rintro idx₃ ⟨hne₃, hEdge₃⟩
          have hne₃' : (⟨idx₃.val, by rw [← hTorig_len]; exact idx₃.isLt⟩ : Fin items.length) ≠ idx' := by
            intro hEq
            have hval := congrArg Fin.val hEq
            dsimp only [idx'] at hval
            exact hne₃ (Fin.ext hval)
          have hEdge₃' : flagHasUndirEdge
              ((items[idx₃.val]'(by rw [← hTorig_len]; exact idx₃.isLt)).2.2.2) x y := by
            dsimp only [T_orig] at hEdge₃
            rwa [List.getElem_map] at hEdge₃
          have hEqFin := huniq₂ ⟨idx₃.val, by rw [← hTorig_len]; exact idx₃.isLt⟩ ⟨hne₃', hEdge₃'⟩
          have hval : idx₃.val = idx₂'.val := congrArg Fin.val hEqFin
          exact Fin.ext hval
    have hSliceInd : ∀ planes : List R3,
        let st := zhcpsSliceAllPlanes Φ V₀ T_orig alphas₀ planes
        ZHCPSMeshState Φ T_orig V₀ planes st.1 st.2 := by
      intro planes
      induction planes with
      | nil => exact hInit
      | cons n_pl rest ih =>
          exact zhcps_single_plane_flag_mesh_split K₁.n Φ T_orig V₀ rest n_pl
            (zhcpsSliceAllPlanes Φ V₀ T_orig alphas₀ rest).1
            (zhcpsSliceAllPlanes Φ V₀ T_orig alphas₀ rest).2 ih
    let st := zhcpsSliceAllPlanes Φ V₀ T_orig alphas₀ conePlanes
    let S_list := st.1
    let alphas_ub := st.2
    have hSliced : ZHCPSMeshState Φ T_orig V₀ conePlanes S_list alphas_ub := hSliceInd conePlanes
    have hWitV₀ : ∃ (Φ' : (Fin K₁.n → ℝ) →ᵃ[ℝ] R3)
        (L₀ : List ((Fin K₁.n → ℝ) × (Fin K₁.n → ℝ) × (Fin K₁.n → ℝ))),
        (∀ T ∈ L₀, 0 < det3Vec (Φ' T.1) (Φ' T.2.1) (Φ' T.2.2)) ∧
        (∀ T₁ ∈ L₀, ∀ T₂ ∈ L₀,
          zhFlagTriHull T₁ ∩ zhFlagTriHull T₂ =
            convexHull ℝ (zhFlagTriVerts T₁ ∩ zhFlagTriVerts T₂)) ∧
        (∀ k : Fin V₀.length,
          ∃ T ∈ L₀,
            zhFlagHasUndirEdge T (V₀[k.val]'k.isLt)
              (V₀[(k.val + 1) % V₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) := by
      refine ⟨Φ, T_orig, ?_, ?_, ?_⟩
      · intro T hT
        rcases List.mem_map.mp hT with ⟨r, hr, rfl⟩
        rw [hΦ_eval, hΦ_eval, hΦ_eval]
        exact (hItems_props r hr).2.2.2.2.2.2.2.1
      · intro T₁ hT₁ T₂ hT₂
        rcases List.mem_iff_getElem.mp hT₁ with ⟨i₁, hi₁, rfl⟩
        rcases List.mem_iff_getElem.mp hT₂ with ⟨i₂, hi₂, rfl⟩
        exact (hInit.2.2.2.2.2.1 ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩).1
      · intro k
        let kf : Fin fullBdry.length := ⟨k.val, by rw [← hV₀_len]; exact k.isLt⟩
        obtain ⟨idx₀, hidx₀, _⟩ := hBdry_edge1 kf
        refine ⟨(items[idx₀.val]'idx₀.isLt).2.2.2, List.mem_map_of_mem (List.getElem_mem _), ?_⟩
        have h1 : V₀[k.val]'k.isLt = simpBarycenter K₁.n (fullBdry[kf.val]'kf.isLt).1 :=
          List.getElem_map _
        have h2 : V₀[(k.val + 1) % V₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
            simpBarycenter K₁.n (fullBdry[kf.val]'kf.isLt).2 :=
          hV₀_next kf
        rw [h1, h2]
        exact hidx₀
    obtain ⟨hVsub_len, hVsub_ge3, hB_len, hB_pair, hPrefixLookup, hSimpleTransfer⟩ :=
      zhcps_prefix_sum_subdiv_poly_simple K₁.n V₀ alphas_ub
        hV₀_ge3 hV0_nodup hWitV₀ hSliced.2.1 hSliced.2.2.1
    let V_sub := zhcpsFlatBdryVerts V₀ alphas_ub
    let Ψ_rad : (Fin K₁.n → ℝ) → (ℝ × ℝ) := fun z => piChart (cubeSphereProj ρ (Φ z))
    let Q_ub := V_sub.map Ψ_rad
    let P_ub := S_list.map (fun S => (Ψ_rad S.1, Ψ_rad S.2.1, Ψ_rad S.2.2))
    let Θ_ub := zhcpsEvalChartInv (P_ub.zip S_list)
    have hRcar_eq : (⋃ T₀ ∈ T_orig, zhFlagTriHull T₀) = R_car := by
      ext z
      simp only [T_orig, R_car, hHullEq, Set.mem_iUnion, List.mem_map]
      constructor
      · rintro ⟨T₀, ⟨r, hr, rfl⟩, hz⟩
        exact ⟨r, hr, hz⟩
      · rintro ⟨r, hr, hz⟩
        exact ⟨r.2.2.2, ⟨r, hr, rfl⟩, hz⟩
    have hChartCone' : ∀ v₁ v₂ v₃ : R3,
        let H := convexHull ℝ ({v₁, v₂, v₃} : Set R3)
        (∀ v ∈ H, 0 < cubeNorm3 v ∧ cubeSphereProj ρ v ∈ S_dom) →
        (∀ n_pl ∈ conePlanes, (∀ v ∈ H, inner ℝ n_pl v ≤ 0) ∨ (∀ v ∈ H, 0 ≤ inner ℝ n_pl v)) →
        let p₁ := piChart (cubeSphereProj ρ v₁)
        let p₂ := piChart (cubeSphereProj ρ v₂)
        let p₃ := piChart (cubeSphereProj ρ v₃)
        piChart '' (cubeSphereProj ρ '' H) = triHull2D (p₁, p₂, p₃) ∧
        (0 < det3Vec v₁ v₂ v₃ → 0 < det2D (p₂ - p₁) (p₃ - p₁)) := by
      intro v₁ v₂ v₃
      dsimp only
      intro hH hSigns
      have hc := hChartCone v₁ v₂ v₃ hH hSigns
      exact ⟨hc.1, hc.2.2.1⟩
    have hOrigDom : ∀ T₀ ∈ T_orig, ∀ z ∈ zhFlagTriHull T₀,
        0 < cubeNorm3 (Φ z) ∧ cubeSphereProj ρ (Φ z) ∈ S_dom := by
      intro T₀ hT₀ z hz
      rcases List.mem_map.mp hT₀ with ⟨r, hr, rfl⟩
      rw [hΦ_eval]
      have hz_p := (hItems_props r hr).2.2.2.2.2.2.2.2 z hz
      exact ⟨hz_p.2.1, hz_p.2.2⟩
    have hInjProj' : Set.InjOn (fun z => cubeSphereProj ρ (Φ z))
        (⋃ T₀ ∈ T_orig, zhFlagTriHull T₀) := by
      rw [hRcar_eq]
      intro z₁ hz₁ z₂ hz₂ hEq
      dsimp only at hEq
      rw [hΦ_eval, hΦ_eval] at hEq
      exact hInjProj hz₁ hz₂ hEq
    obtain ⟨hInjPsi, hBdrySegs, hPub_ne, hPub_det, hPub_disj, hEdge1_2D, hEdge2_2D,
      hContTheta, hBijTheta, hTriProps⟩ :=
      zhcps_sign_definite_chart_pushforward_and_inv K₁.n Φ ρ i₀ σ₀ q_c η piChart piInv
        conePlanes T_orig V₀ S_list alphas_ub hChartLeft hChartCone' hOrigDom hInjProj'
        hSliced ⟨hVsub_ge3, hB_len, hB_pair⟩
    have hSimpleQ : IsSimplePoly2D Q_ub := by
      refine hSimpleTransfer Ψ_rad ?_ (fun i => (hBdrySegs i).2.1)
      refine hInjPsi.mono ?_
      intro z hz
      rcases Set.mem_iUnion.mp hz with ⟨i, hi⟩
      exact (hBdrySegs i).1 hi
    refine ⟨alphas_ub, Q_ub, P_ub, Θ_ub, ?_⟩
    refine ⟨?_, hSliced.2.2.1, hSimpleQ, ?_, hPub_ne, hPub_det, hPub_disj,
      hEdge1_2D, hEdge2_2D, hContTheta, ?_, ?_, ?_⟩
    · rw [hSliced.2.1, hV₀_len]
    · dsimp only [Q_ub]
      rw [List.length_map, hVsub_len]
    · rwa [hRcar_eq] at hBijTheta
    · intro P hP
      obtain ⟨hAffP, ⟨T₀, hT₀, hSubP⟩⟩ := hTriProps P hP
      rcases List.mem_map.mp hT₀ with ⟨r, hr, rfl⟩
      exact ⟨hAffP, ⟨r, hr, hSubP⟩⟩
    · intro j hj
      dsimp only
      intro m h_idx β hβ
      let j₀ : Fin V₀.length := ⟨j.val, by rw [hV₀_len]; exact j.isLt⟩
      obtain ⟨h_idx_V, hV_lo, hV_hi⟩ := hPrefixLookup j₀ hj m
      have hQ_len : Q_ub.length = V_sub.length := List.length_map _
      have hq₀ : Q_ub[(List.map List.length (List.take j.val alphas_ub)).sum + m.val]'h_idx =
          Ψ_rad (V_sub[(List.map List.length (List.take j.val alphas_ub)).sum + m.val]'h_idx_V) :=
        List.getElem_map _
      have hq₁ : Q_ub[((List.map List.length (List.take j.val alphas_ub)).sum + m.val + 1) % Q_ub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h_idx)) =
          Ψ_rad (V_sub[((List.map List.length (List.take j.val alphas_ub)).sum + m.val + 1) % V_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h_idx_V))) := by
        have hmod_map : ((List.map List.length (List.take j.val alphas_ub)).sum + m.val + 1) %
            (List.map Ψ_rad V_sub).length =
            ((List.map List.length (List.take j.val alphas_ub)).sum + m.val + 1) % V_sub.length := by
          rw [List.length_map]
        dsimp only [Q_ub]
        rw [List.getElem_map]
        simp only [hmod_map]
      rw [hq₀, hq₁]
      let idx_sub : Fin V_sub.length :=
        ⟨(List.map List.length (List.take j.val alphas_ub)).sum + m.val, h_idx_V⟩
      have hEval := (hBdrySegs idx_sub).2.2 β hβ
      dsimp only [idx_sub] at hEval
      dsimp only [Θ_ub, P_ub, Ψ_rad, V_sub]
      dsimp only [j₀] at hV_lo hV_hi
      rw [hEval, hV_lo, hV_hi]
      have ha_eq : V₀[j₀.val]'j₀.isLt = simpBarycenter K₁.n (fullBdry[j.val]'j.isLt).1 :=
        List.getElem_map _
      have hb_eq : V₀[(j₀.val + 1) % V₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j₀.isLt)) =
          simpBarycenter K₁.n (fullBdry[j.val]'j.isLt).2 :=
        hV₀_next j
      rw [ha_eq, hb_eq]
      ext coord
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  let alphas : Fin K₁.n → Bool → List (List ℝ) :=
    fun u b => if hu : u ∈ DVerts then (hSingle u hu b).choose else []
  let Q_hat : Fin K₁.n → Bool → List (ℝ × ℝ) :=
    fun u b => if hu : u ∈ DVerts then (hSingle u hu b).choose_spec.choose else []
  let P_list : Fin K₁.n → Bool → List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    fun u b => if hu : u ∈ DVerts then (hSingle u hu b).choose_spec.choose_spec.choose else []
  let Θ_inv : Fin K₁.n → Bool → (ℝ × ℝ) → (Fin K₁.n → ℝ) :=
    fun u b => if hu : u ∈ DVerts then (hSingle u hu b).choose_spec.choose_spec.choose_spec.choose else fun _ => 0
  refine ⟨alphas, Q_hat, P_list, Θ_inv, ?_⟩
  intro u hu b
  dsimp only [alphas, Q_hat, P_list, Θ_inv]
  simp only [hu, ↓reduceDIte]
  exact (hSingle u hu b).choose_spec.choose_spec.choose_spec.choose_spec


theorem eulerian_winding_refly_and_parabola_overlay : PlanarSubdivPolyHomeoProp → PlanarOverlayEngineProp :=
by
  rintro ⟨hWind, hParaProp⟩
  obtain ⟨hSubdiv, hRot⟩ := zhpew_collinear_subdiv_and_rot_pos_simple_poly2d hWind
  obtain ⟨hCarrierMatch, hEulerRefl⟩ := zhpew_eulerian_mesh_winding_and_refly_orient hWind
  refine ⟨hWind, hSubdiv, hRot, ?_⟩
  intro Q_dom Q_hat domFan P_list hPosDom hSimpHat hLenEq hDomFanNe hDomFanDet hDomFanDisj
    hDomBdry hDomWind hPNe hPDet hPDisj hPBdryMult hPIntMult
  obtain ⟨hPBdrySub, useRefl, hPosOri, hPWind⟩ :=
    hEulerRefl Q_hat P_list hSimpHat hPNe hPDet hPDisj hPBdryMult hPIntMult
  obtain ⟨tris_dom, uTris_dom, Φ₁, hPT_dom, hPara_dom⟩ := hParaProp Q_dom hPosDom
  obtain ⟨tris_tar, uTris_tar, Φ₂, hPT_tar, hPara_tar⟩ :=
    hParaProp (Q_hat.map (zhpewApplyOri useRefl)) hPosOri
  have hOriFalse : zhpewApplyOri false = id := by
    funext p
    rfl
  have hDomWindFalse :
      ∀ x : ℝ × ℝ,
        ((domFan.map (fun T => wRay [T.1, T.2.1, T.2.2] x)).sum) =
          (if false then (-1 : ℤ) else 1) * wRay Q_dom x := by
    intro x
    simpa using hDomWind x
  have hPT_dom' : PolyTriangulationData (Q_dom.map (zhpewApplyOri false)) 1 tris_dom := by
    rwa [hOriFalse, List.map_id]
  have hDomEq : (⋃ T ∈ domFan, triHull2D T) = (⋃ t ∈ tris_dom, triHull2D t) := by
    have hEq := hCarrierMatch Q_dom false domFan tris_dom hPosDom.1 hDomFanDet hDomBdry
      hDomWindFalse hPT_dom'
    simpa [hOriFalse] using hEq
  have hTarEq :
      (⋃ P ∈ P_list, triHull2D P) =
        (zhpewApplyOri useRefl) '' (⋃ t ∈ tris_tar, triHull2D t) :=
    hCarrierMatch Q_hat useRefl P_list tris_tar hSimpHat hPDet hPBdrySub hPWind hPT_tar
  have hDomNe : (⋃ T ∈ domFan, triHull2D T).Nonempty := by
    cases domFan with
    | nil => exact absurd rfl hDomFanNe
    | cons T₀ rest =>
      refine ⟨T₀.1, Set.mem_iUnion₂.mpr ⟨T₀, by simp, ?_⟩⟩
      exact subset_convexHull ℝ {T₀.1, T₀.2.1, T₀.2.2} (by simp)
  exact zhpew_parabola_homeo_overlay_pullback zhpew_common_tri_refinement_2d
    Q_dom Q_hat useRefl (⋃ T ∈ domFan, triHull2D T) P_list
    tris_dom uTris_dom tris_tar uTris_tar Φ₁ Φ₂
    hPosDom.1 hSimpHat hLenEq hDomNe hPNe hPDet hPDisj
    hPT_dom hPara_dom hPT_tar hPara_tar hDomEq hTarEq


theorem dual_star_collinear_subdiv_and_2d_lid_param : PlanarOverlayEngineProp →
    ∀ (O_B : Set R3) (K K₁ : CombMan3)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
      (g : ℝ × ℝ → (Fin K.n → ℝ))
      (DVerts : Finset (Fin K₁.n))
      (qPos : Fin K₁.n → ℝ × ℝ)
      (dTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (g₁ : ℝ × ℝ → (Fin K₁.n → ℝ))
      (sideOfTet : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool)
      (dStarVerts : Fin K₁.n → List (Fin K₁.n))
      (puncData : Fin K₁.n → Bool → R3 × Fin 3 × ℝ × ℝ × ℝ)
      (wallTris : Fin K₁.n → Bool → List (R3 × R3 × R3))
      (Ψ_wall : Fin K₁.n → Bool → R3 → (Fin K₁.n → ℝ))
      (rimSegs : Fin K₁.n → Bool →
        List ((ℝ × ℝ) × (ℝ × ℝ) × Finset (Fin K₁.n) × Finset (Fin K₁.n)))
      (resFlags : Fin K₁.n → Bool → List (ResFlagItem K₁))
      (bdryChain : Fin K₁.n → Bool → List (Finset (Fin K₁.n) × Finset (Fin K₁.n)))
      (alphas : Fin K₁.n → Bool → List (List ℝ))
      (Q_hat : Fin K₁.n → Bool → List (ℝ × ℝ))
      (P_list : Fin K₁.n → Bool → List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (Θ_inv : Fin K₁.n → Bool → (ℝ × ℝ) → (Fin K₁.n → ℝ)),
      IsConformedFullDisk O_B K K₁ ι₁ g DVerts qPos dTris g₁ →
      CoherentTwoSidedLinkData K₁ DVerts qPos dTris sideOfTet dStarVerts puncData →
      ValidWallFanFamily K₁ DVerts qPos dTris g₁ sideOfTet dStarVerts wallTris Ψ_wall rimSegs →
      (∀ u ∈ DVerts, ∀ b : Bool,
        ResidualCapComplexData K₁ DVerts qPos sideOfTet puncData rimSegs u b
          (resFlags u b) (bdryChain u b)) →
      (∀ u ∈ DVerts, ∀ b : Bool,
        ConeSlicedChartData K₁ rimSegs u b (resFlags u b) (bdryChain u b)
          (alphas u b) (Q_hat u b) (P_list u b) (Θ_inv u b)) →
      ∃ (domTris2D : Fin K₁.n → Bool → List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
        (Φ_lid2D : Fin K₁.n → Bool → (ℝ × ℝ) → (Fin K₁.n → ℝ)),
        ∀ u ∈ DVerts, ∀ b : Bool,
          DualStar2DLidData K₁ qPos dTris g₁ rimSegs u b (resFlags u b)
            (domTris2D u b) (Φ_lid2D u b) :=
by
  classical
  intro hOverlay O_B K K₁ ι₁ g DVerts qPos dTris g₁ sideOfTet dStarVerts puncData
    wallTris Ψ_wall rimSegs resFlags bdryChain alphas Q_hat P_list Θ_inv
    hConf hSide hWall hRes hSlice

  
  have hIdxEq : ∀ {α : Type} (L : List α) (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    rintro _ _ _ _ _ _ rfl; rfl

  have hConv3 : ∀ (a b c x : ℝ × ℝ),
      x ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) ↔
        ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
          α • a + β • b + γ • c = x := by
    intro a b c x
    constructor
    · intro hx
      let S : Set (ℝ × ℝ) := {q | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧
        α + β + γ = 1 ∧ α • a + β • b + γ • c = q}
      have hSub : ({a, b, c} : Set (ℝ × ℝ)) ⊆ S := by
        rintro q (rfl | rfl | rfl)
        · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by ring, by simp⟩
        · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by ring, by simp⟩
        · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by ring, by simp⟩
      have hConv : Convex ℝ S := by
        rintro q₁ ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hsum₁, rfl⟩
               q₂ ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hsum₂, rfl⟩ r₁ r₂ hr₁ hr₂ hrsum
        refine ⟨r₁ * α₁ + r₂ * α₂, r₁ * β₁ + r₂ * β₂, r₁ * γ₁ + r₂ * γ₂,
          by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
        module
      exact convexHull_min hSub hConv hx
    · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      have ha_in : a ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
      have hb_in : b ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
      have hc_in : c ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
      rcases eq_or_lt_of_le (add_nonneg hβ hγ) with hbc0 | hbc_pos
      · have hβ0 : β = 0 := by linarith
        have hγ0 : γ = 0 := by linarith
        have hα1 : α = 1 := by linarith
        rw [hα1, hβ0, hγ0]; simpa using ha_in
      · have hbc_ne : β + γ ≠ 0 := ne_of_gt hbc_pos
        let q : ℝ × ℝ := (β / (β + γ)) • b + (γ / (β + γ)) • c
        have hq : q ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) :=
          (convex_convexHull ℝ _) hb_in hc_in
            (div_nonneg hβ (le_of_lt hbc_pos)) (div_nonneg hγ (le_of_lt hbc_pos))
            (by rw [← add_div, div_self hbc_ne])
        have hcomb : α • a + (β + γ) • q ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) :=
          (convex_convexHull ℝ _) ha_in hq hα (le_of_lt hbc_pos) (by linarith)
        have heq : α • a + β • b + γ • c = α • a + (β + γ) • q := by
          dsimp only [q]
          ext <;> simp [Prod.smul_fst, Prod.smul_snd] <;> field_simp [hbc_ne] <;> ring
        rwa [heq]

  let bary1 : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) → ℝ :=
    fun T y => det2D (y - T.1) (T.2.2 - T.1) / det2D (T.2.1 - T.1) (T.2.2 - T.1)
  let bary2 : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) → ℝ :=
    fun T y => det2D (T.2.1 - T.1) (y - T.1) / det2D (T.2.1 - T.1) (T.2.2 - T.1)
  let bary0 : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) → ℝ :=
    fun T y => 1 - bary1 T y - bary2 T y

  have hTriGeom : ∀ T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
      triInt2D T ⊆ interior (triHull2D T) ∧
      (∀ x ∈ triInt2D T, ∃ s ∈ Set.Ioo (0 : ℝ) 1, ∃ p ∈ segment ℝ T.2.1 T.2.2,
        p ≠ T.2.1 ∧ p ≠ T.2.2 ∧ x = (1 - s) • T.1 + s • p) := by
    intro T hD
    have hD_ne : det2D (T.2.1 - T.1) (T.2.2 - T.1) ≠ 0 := ne_of_gt hD
    have hRec : ∀ y : ℝ × ℝ, bary0 T y • T.1 + bary1 T y • T.2.1 + bary2 T y • T.2.2 = y := by
      intro y
      ext <;> {
        dsimp only [bary0, bary1, bary2]
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        field_simp [hD_ne]
        dsimp only [det2D]
        simp only [Prod.fst_sub, Prod.snd_sub]
        ring
      }
    have hUniq : ∀ (α β γ : ℝ) (y : ℝ × ℝ), α + β + γ = 1 →
        α • T.1 + β • T.2.1 + γ • T.2.2 = y →
        bary0 T y = α ∧ bary1 T y = β ∧ bary2 T y = γ := by
      intro α β γ y hsum hy
      have hb1 : bary1 T y = β := by
        dsimp only [bary1]
        rw [div_eq_iff hD_ne, ← hy]
        dsimp only [det2D]
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        linear_combination ((T.2.2.2 - T.1.2) * T.1.1 - (T.2.2.1 - T.1.1) * T.1.2) * hsum
      have hb2 : bary2 T y = γ := by
        dsimp only [bary2]
        rw [div_eq_iff hD_ne, ← hy]
        dsimp only [det2D]
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        linear_combination ((T.2.1.1 - T.1.1) * T.1.2 - (T.2.1.2 - T.1.2) * T.1.1) * hsum
      exact ⟨by dsimp only [bary0]; linarith, hb1, hb2⟩
    have hIntIff : ∀ y : ℝ × ℝ, y ∈ triInt2D T ↔
        0 < bary0 T y ∧ 0 < bary1 T y ∧ 0 < bary2 T y := by
      intro y
      constructor
      · rintro ⟨hy_hull, hy_not_ed⟩
        obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hy_eq⟩ := (hConv3 T.1 T.2.1 T.2.2 y).mp hy_hull
        obtain ⟨hb0, hb1, hb2⟩ := hUniq α β γ y hsum hy_eq
        rw [hb0, hb1, hb2]
        refine ⟨?_, ?_, ?_⟩
        · rcases eq_or_lt_of_le hα with rfl | hpos
          · exfalso
            apply hy_not_ed; left; right
            refine ⟨β, γ, hβ, hγ, by linarith, ?_⟩
            simpa using hy_eq
          · exact hpos
        · rcases eq_or_lt_of_le hβ with rfl | hpos
          · exfalso
            apply hy_not_ed; right
            refine ⟨γ, α, hγ, hα, by linarith, ?_⟩
            rw [← hy_eq, zero_smul, add_zero, add_comm]
          · exact hpos
        · rcases eq_or_lt_of_le hγ with rfl | hpos
          · exfalso
            apply hy_not_ed; left; left
            refine ⟨α, β, hα, hβ, by linarith, ?_⟩
            simpa using hy_eq
          · exact hpos
      · rintro ⟨hb0, hb1, hb2⟩
        refine ⟨(hConv3 T.1 T.2.1 T.2.2 y).mpr
          ⟨bary0 T y, bary1 T y, bary2 T y, le_of_lt hb0, le_of_lt hb1, le_of_lt hb2,
            by dsimp only [bary0]; ring, hRec y⟩, ?_⟩
        rintro ((⟨a, c, _, _, hac, hyeq⟩ | ⟨a, c, _, _, hac, hyeq⟩) | ⟨a, c, _, _, hac, hyeq⟩)
        · have hz := (hUniq a c 0 y (by linarith) (by simpa using hyeq)).2.2
          linarith
        · have hz := (hUniq 0 a c y (by linarith) (by simpa using hyeq)).1
          linarith
        · have hz := (hUniq c 0 a y (by linarith)
            (by rw [← hyeq, zero_smul, add_zero, add_comm])).2.1
          linarith
    have hCont1 : Continuous (bary1 T) := by
      dsimp only [bary1, det2D]
      exact (((continuous_fst.sub continuous_const).mul continuous_const).sub
        ((continuous_snd.sub continuous_const).mul continuous_const)).div_const _
    have hCont2 : Continuous (bary2 T) := by
      dsimp only [bary2, det2D]
      exact (((continuous_const.mul (continuous_snd.sub continuous_const))).sub
        (continuous_const.mul (continuous_fst.sub continuous_const))).div_const _
    have hCont0 : Continuous (bary0 T) := (continuous_const.sub hCont1).sub hCont2
    have hOpenInt : IsOpen (triInt2D T) := by
      rw [show triInt2D T = {y | 0 < bary0 T y ∧ 0 < bary1 T y ∧ 0 < bary2 T y} from
        Set.ext hIntIff]
      exact (isOpen_lt continuous_const hCont0).inter
        ((isOpen_lt continuous_const hCont1).inter (isOpen_lt continuous_const hCont2))
    refine ⟨interior_maximal Set.sdiff_subset hOpenInt, ?_⟩
    intro x hx
    obtain ⟨hb0, hb1, hb2⟩ := (hIntIff x).mp hx
    let s : ℝ := bary1 T x + bary2 T x
    have hs_pos : 0 < s := by dsimp only [s]; linarith
    have hs_lt1 : s < 1 := by dsimp only [bary0] at hb0; dsimp only [s]; linarith
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    let p : ℝ × ℝ := (bary1 T x / s) • T.2.1 + (bary2 T x / s) • T.2.2
    have hBC_ne : T.2.1 ≠ T.2.2 := by
      intro heq; rw [heq] at hD; dsimp [det2D] at hD; linarith
    refine ⟨s, ⟨hs_pos, hs_lt1⟩, p,
      ⟨bary1 T x / s, bary2 T x / s, div_nonneg (le_of_lt hb1) (le_of_lt hs_pos),
        div_nonneg (le_of_lt hb2) (le_of_lt hs_pos),
        by dsimp only [s]; rw [← add_div, div_self hs_ne], rfl⟩,
      ?_, ?_, ?_⟩
    · intro hpB
      have hdiff : (bary2 T x / s) • (T.2.2 - T.2.1) = 0 := by
        have h1 : (bary2 T x / s) • (T.2.2 - T.2.1) = p - T.2.1 := by
          dsimp only [p, s]
          ext <;> simp [Prod.smul_fst, Prod.smul_snd] <;> field_simp [hs_ne] <;> ring
        rw [h1, hpB, sub_self]
      rcases smul_eq_zero.mp hdiff with hz | hsub
      · linarith [div_pos hb2 hs_pos]
      · exact hBC_ne (sub_eq_zero.mp hsub).symm
    · intro hpC
      have hdiff : (bary1 T x / s) • (T.2.1 - T.2.2) = 0 := by
        have h1 : (bary1 T x / s) • (T.2.1 - T.2.2) = p - T.2.2 := by
          dsimp only [p, s]
          ext <;> simp [Prod.smul_fst, Prod.smul_snd] <;> field_simp [hs_ne] <;> ring
        rw [h1, hpC, sub_self]
      rcases smul_eq_zero.mp hdiff with hz | hsub
      · linarith [div_pos hb1 hs_pos]
      · exact hBC_ne (sub_eq_zero.mp hsub)
    · rw [← hRec x]
      dsimp only [p, s, bary0]
      ext <;> simp [Prod.smul_fst, Prod.smul_snd] <;> field_simp [hs_ne] <;> ring

  
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hSq, _, hDVerts, hDiskTris, _, _, _, _, _,
    hBdrySegIff, _, _⟩ := hConf

  have hTriSqProps : ∀ τ ∈ dTris,
      0 < det2D (qPos τ.2.1 - qPos τ.1) (qPos τ.2.2 - qPos τ.1) ∧
      τ.1 ≠ τ.2.1 ∧ τ.1 ≠ τ.2.2 ∧ τ.2.1 ≠ τ.2.2 ∧
      (∀ x ∈ dTriFinset τ, qPos x ∈ closedSquare2 1) ∧
      |(dTriCentroid2D qPos τ).1| < 1 ∧ |(dTriCentroid2D qPos τ).2| < 1 := by
    intro τ hτ
    have hmem_map : (qPos τ.1, qPos τ.2.1, qPos τ.2.2) ∈
        dTris.map (fun t => (qPos t.1, qPos t.2.1, qPos t.2.2)) :=
      List.mem_map.mpr ⟨τ, hτ, rfl⟩
    have hdet : 0 < det2D (qPos τ.2.1 - qPos τ.1) (qPos τ.2.2 - qPos τ.1) :=
      hSq.1 _ hmem_map
    have h12 : τ.1 ≠ τ.2.1 := by intro heq; rw [heq] at hdet; dsimp [det2D] at hdet; linarith
    have h13 : τ.1 ≠ τ.2.2 := by intro heq; rw [heq] at hdet; dsimp [det2D] at hdet; linarith
    have h23 : τ.2.1 ≠ τ.2.2 := by intro heq; rw [heq] at hdet; dsimp [det2D] at hdet; linarith
    have hv_sq : ∀ x ∈ dTriFinset τ, qPos x ∈ closedSquare2 1 := by
      intro x hx
      rw [hSq.2.2]
      refine ⟨(qPos τ.1, qPos τ.2.1, qPos τ.2.2), hmem_map, subset_convexHull ℝ _ ?_⟩
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp
    have hq1 := hv_sq τ.1 (by simp [dTriFinset])
    have hq2 := hv_sq τ.2.1 (by simp [dTriFinset])
    have hq3 := hv_sq τ.2.2 (by simp [dTriFinset])
    rcases abs_le.mp hq1.1 with ⟨hx1a, hx1b⟩; rcases abs_le.mp hq1.2 with ⟨hy1a, hy1b⟩
    rcases abs_le.mp hq2.1 with ⟨hx2a, hx2b⟩; rcases abs_le.mp hq2.2 with ⟨hy2a, hy2b⟩
    rcases abs_le.mp hq3.1 with ⟨hx3a, hx3b⟩; rcases abs_le.mp hq3.2 with ⟨hy3a, hy3b⟩
    refine ⟨hdet, h12, h13, h23, hv_sq, ?_, ?_⟩
    · rw [abs_lt]
      dsimp only [dTriCentroid2D]
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      constructor
      · by_contra hle
        have hx_eq : (qPos τ.1).1 = -1 ∧ (qPos τ.2.1).1 = -1 ∧ (qPos τ.2.2).1 = -1 :=
          ⟨by linarith, by linarith, by linarith⟩
        dsimp [det2D] at hdet
        rw [hx_eq.1, hx_eq.2.1, hx_eq.2.2] at hdet
        linarith
      · by_contra hge
        have hx_eq : (qPos τ.1).1 = 1 ∧ (qPos τ.2.1).1 = 1 ∧ (qPos τ.2.2).1 = 1 :=
          ⟨by linarith, by linarith, by linarith⟩
        dsimp [det2D] at hdet
        rw [hx_eq.1, hx_eq.2.1, hx_eq.2.2] at hdet
        linarith
    · rw [abs_lt]
      dsimp only [dTriCentroid2D]
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      constructor
      · by_contra hle
        have hy_eq : (qPos τ.1).2 = -1 ∧ (qPos τ.2.1).2 = -1 ∧ (qPos τ.2.2).2 = -1 :=
          ⟨by linarith, by linarith, by linarith⟩
        dsimp [det2D] at hdet
        rw [hy_eq.1, hy_eq.2.1, hy_eq.2.2] at hdet
        linarith
      · by_contra hge
        have hy_eq : (qPos τ.1).2 = 1 ∧ (qPos τ.2.1).2 = 1 ∧ (qPos τ.2.2).2 = 1 :=
          ⟨by linarith, by linarith, by linarith⟩
        dsimp [det2D] at hdet
        rw [hy_eq.1, hy_eq.2.1, hy_eq.2.2] at hdet
        linarith

  have hEvalG1Weight : ∀ τ ∈ dTris, ∀ w : Fin K₁.n → ℝ,
      0 ≤ w τ.1 → 0 ≤ w τ.2.1 → 0 ≤ w τ.2.2 → w τ.1 + w τ.2.1 + w τ.2.2 = 1 →
      ∀ i : Fin K₁.n,
        g₁ (w τ.1 • qPos τ.1 + w τ.2.1 • qPos τ.2.1 + w τ.2.2 • qPos τ.2.2) i =
          if i ∈ dTriFinset τ then w i else 0 := by
    intro τ hτ w hw1 hw2 hw3 hwsum i
    obtain ⟨_, h12, h13, h23, _, _, _⟩ := hTriSqProps τ hτ
    rw [(hDiskTris τ hτ).2.2 (w τ.1) (w τ.2.1) (w τ.2.2) hw1 hw2 hw3 hwsum]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter,
      Finset.mem_singleton, Finset.card_singleton, Nat.cast_one, div_one, mul_ite, mul_one, mul_zero]
    by_cases hi : i ∈ dTriFinset τ
    · simp only [hi, ↓reduceIte]
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> simp [h12, h12.symm, h13, h13.symm, h23, h23.symm]
    · simp only [hi, ↓reduceIte]
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rcases hi with ⟨hne1, hne2, hne3⟩
      simp [hne1, hne2, hne3]

  have hIndTri : ∀ τ ∈ dTris, ∀ v ∈ dTriFinset τ,
      ((if τ.1 = v then (1 : ℝ) else 0) + (if τ.2.1 = v then 1 else 0) +
        (if τ.2.2 = v then 1 else 0) = 1) ∧
      ((if τ.1 = v then (1 : ℝ) else 0) • qPos τ.1 +
        (if τ.2.1 = v then (1 : ℝ) else 0) • qPos τ.2.1 +
        (if τ.2.2 = v then (1 : ℝ) else 0) • qPos τ.2.2 = qPos v) := by
    intro τ hτ v hv
    obtain ⟨_, h12, h13, h23, _, _, _⟩ := hTriSqProps τ hτ
    simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> simp [h12, h12.symm, h13, h13.symm, h23, h23.symm]

  have hStarEval : ∀ τ ∈ dTris, ∀ u ∈ dTriFinset τ, ∀ w ∈ dTriFinset τ \ {u},
      ∀ ν₀ ν₁ ν₂ : ℝ, 0 ≤ ν₀ → 0 ≤ ν₁ → 0 ≤ ν₂ → ν₀ + ν₁ + ν₂ = 1 →
      let q := ν₀ • qPos u + ν₁ • ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w) +
        ν₂ • dTriCentroid2D qPos τ
      g₁ q u = ν₀ + ν₁ / 2 + ν₂ / 3 ∧
      g₁ q w = ν₁ / 2 + ν₂ / 3 ∧
      (∀ i : Fin K₁.n, i ≠ u → g₁ q i ≤ ν₁ / 2 + ν₂ / 3) := by
    intro τ hτ u huτ w hw_sdiff ν₀ ν₁ ν₂ hν₀ hν₁ hν₂ hνsum
    have hwτ : w ∈ dTriFinset τ := (Finset.mem_sdiff.mp hw_sdiff).1
    have hwu : w ≠ u := fun heq => (Finset.mem_sdiff.mp hw_sdiff).2 (Finset.mem_singleton.mpr heq)
    let du : Fin K₁.n → ℝ := fun x => if x = u then 1 else 0
    let dw : Fin K₁.n → ℝ := fun x => if x = w then 1 else 0
    let wt : Fin K₁.n → ℝ := fun x => ν₀ * du x + (ν₁ / 2) * (du x + dw x) + ν₂ / 3
    have hdu_nn : ∀ x, 0 ≤ du x := fun x => by dsimp [du]; split_ifs <;> norm_num
    have hdw_nn : ∀ x, 0 ≤ dw x := fun x => by dsimp [dw]; split_ifs <;> norm_num
    have hwt_nn : ∀ x, 0 ≤ wt x := fun x => by
      dsimp only [wt]; nlinarith [hdu_nn x, hdw_nn x]
    obtain ⟨hdu_sum, hdu_pt⟩ := hIndTri τ hτ u huτ
    obtain ⟨hdw_sum, hdw_pt⟩ := hIndTri τ hτ w hwτ
    have hwt_sum : wt τ.1 + wt τ.2.1 + wt τ.2.2 = 1 := by
      dsimp only [wt, du, dw]
      linear_combination (ν₀ + ν₁ / 2) * hdu_sum + (ν₁ / 2) * hdw_sum + hνsum
    have hwt_pt : wt τ.1 • qPos τ.1 + wt τ.2.1 • qPos τ.2.1 + wt τ.2.2 • qPos τ.2.2 =
        ν₀ • qPos u + ν₁ • ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w) +
          ν₂ • dTriCentroid2D qPos τ := by
      calc wt τ.1 • qPos τ.1 + wt τ.2.1 • qPos τ.2.1 + wt τ.2.2 • qPos τ.2.2
          = (ν₀ + ν₁ / 2) • (du τ.1 • qPos τ.1 + du τ.2.1 • qPos τ.2.1 + du τ.2.2 • qPos τ.2.2) +
            (ν₁ / 2) • (dw τ.1 • qPos τ.1 + dw τ.2.1 • qPos τ.2.1 + dw τ.2.2 • qPos τ.2.2) +
            ν₂ • dTriCentroid2D qPos τ := by
              dsimp only [wt, dTriCentroid2D]; module
        _ = (ν₀ + ν₁ / 2) • qPos u + (ν₁ / 2) • qPos w + ν₂ • dTriCentroid2D qPos τ := by
              dsimp only [du, dw]; rw [hdu_pt, hdw_pt]
        _ = ν₀ • qPos u + ν₁ • ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w) +
              ν₂ • dTriCentroid2D qPos τ := by module
    have hEval := fun i => hwt_pt ▸ hEvalG1Weight τ hτ wt (hwt_nn _) (hwt_nn _) (hwt_nn _) hwt_sum i
    refine ⟨?_, ?_, ?_⟩
    · rw [hEval u]
      simp only [huτ, ↓reduceIte, wt, du, dw, hwu.symm]; ring
    · rw [hEval w]
      simp only [hwτ, ↓reduceIte, wt, du, dw, hwu]; ring
    · intro i hiu
      rw [hEval i]
      split_ifs with hiτ
      · dsimp only [wt, du, dw]
        have hdw_le : (if i = w then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
        simp only [hiu, ↓reduceIte]
        nlinarith
      · nlinarith

  have hRayUniq : ∀ u ∈ DVerts, ∀ s₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ s₂ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ p₁ ∈ dualGammaInt2D qPos dTris u, ∀ p₂ ∈ dualGammaInt2D qPos dTris u,
      (1 - s₁) • qPos u + s₁ • p₁ = (1 - s₂) • qPos u + s₂ • p₂ →
      s₁ = s₂ ∧ p₁ = p₂ := by
    intro u _ s₁ hs₁ s₂ hs₂ p₁ ⟨τ₁, hτ₁, hu₁, w₁, hw₁, ⟨a₁, b₁, ha₁, hb₁, hab₁, hp₁_eq⟩⟩
      p₂ ⟨τ₂, hτ₂, hu₂, w₂, hw₂, ⟨a₂, b₂, ha₂, hb₂, hab₂, hp₂_eq⟩⟩ hEq
    let x := (1 - s₁) • qPos u + s₁ • p₁
    have hx₁ : x = (1 - s₁) • qPos u + (s₁ * a₁) • ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w₁) +
        (s₁ * b₁) • dTriCentroid2D qPos τ₁ := by
      dsimp only [x]; rw [← hp₁_eq]; module
    have hx₂ : x = (1 - s₂) • qPos u + (s₂ * a₂) • ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w₂) +
        (s₂ * b₂) • dTriCentroid2D qPos τ₂ := by
      dsimp only [x]; rw [hEq, ← hp₂_eq]; module
    have hw₁_ne : w₁ ≠ u := fun h => (Finset.mem_sdiff.mp hw₁).2 (Finset.mem_singleton.mpr h)
    have hw₂_ne : w₂ ≠ u := fun h => (Finset.mem_sdiff.mp hw₂).2 (Finset.mem_singleton.mpr h)
    have hE₁ := hStarEval τ₁ hτ₁ u hu₁ w₁ hw₁ (1 - s₁) (s₁ * a₁) (s₁ * b₁)
      (by linarith [hs₁.2]) (mul_nonneg (le_of_lt hs₁.1) ha₁) (mul_nonneg (le_of_lt hs₁.1) hb₁)
      (by linear_combination s₁ * hab₁)
    have hE₂ := hStarEval τ₂ hτ₂ u hu₂ w₂ hw₂ (1 - s₂) (s₂ * a₂) (s₂ * b₂)
      (by linarith [hs₂.2]) (mul_nonneg (le_of_lt hs₂.1) ha₂) (mul_nonneg (le_of_lt hs₂.1) hb₂)
      (by linear_combination s₂ * hab₂)
    rw [← hx₁] at hE₁
    rw [← hx₂] at hE₂
    have h12 : s₁ ≤ s₂ := by linarith [hE₁.1, hE₁.2.1, hE₂.1, hE₂.2.2 w₁ hw₁_ne]
    have h21 : s₂ ≤ s₁ := by linarith [hE₂.1, hE₂.2.1, hE₁.1, hE₁.2.2 w₂ hw₂_ne]
    have hs_eq : s₁ = s₂ := le_antisymm h12 h21
    refine ⟨hs_eq, ?_⟩
    rw [hs_eq] at hEq
    have hsp : s₂ • p₁ = s₂ • p₂ := add_left_cancel hEq
    have hs₂_ne : s₂ ≠ 0 := ne_of_gt hs₂.1
    calc p₁ = s₂⁻¹ • (s₂ • p₁) := (inv_smul_smul₀ hs₂_ne p₁).symm
      _ = s₂⁻¹ • (s₂ • p₂) := by rw [hsp]
      _ = p₂ := inv_smul_smul₀ hs₂_ne p₂

  have hDomInt : ∀ u ∈ DVerts, ∀ d : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (d.2.1 - d.1) (d.2.2 - d.1) →
      triHull2D d ⊆ dualStar2D qPos dTris u →
      ∀ p ∈ triInt2D d, ∀ i : Fin K₁.n, i ≠ u → g₁ p i < g₁ p u := by
    intro u _ d hd_det hd_sub p hp_int
    have hp_star_int : p ∈ interior (dualStar2D qPos dTris u) :=
      interior_mono hd_sub ((hTriGeom d hd_det).1 hp_int)
    have hp_not_gam : p ∉ dualGammaInt2D qPos dTris u := by
      rintro ⟨τ', hτ', huτ', v', hv'_sdiff, ⟨a, c, ha, hc, hac, hp_ac⟩⟩
      have hv'τ' : v' ∈ dTriFinset τ' := (Finset.mem_sdiff.mp hv'_sdiff).1
      have hv'u : v' ≠ u := fun h => (Finset.mem_sdiff.mp hv'_sdiff).2 (Finset.mem_singleton.mpr h)
      obtain ⟨r₀, hr₀_pos, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior p hp_star_int
      let dir : ℝ × ℝ := qPos v' - qPos u
      have hden_pos : 0 < 2 * (‖dir‖ + 1) := by linarith [norm_nonneg dir]
      let δ : ℝ := min (1 / 6) (r₀ / (2 * (‖dir‖ + 1)))
      have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hr₀_pos hden_pos)
      have hδ_le6 : δ ≤ 1 / 6 := min_le_left _ _
      have hδ_ler : δ ≤ r₀ / (2 * (‖dir‖ + 1)) := min_le_right _ _
      let p_δ : ℝ × ℝ := p + δ • dir
      have hpδ_star : p_δ ∈ dualStar2D qPos dTris u := by
        apply interior_subset; apply hBall
        rw [Metric.mem_ball, dist_eq_norm, show p_δ - p = δ • dir by dsimp [p_δ]; abel,
          norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos)]
        have h1 : δ * ‖dir‖ < δ * (‖dir‖ + 1) :=
          mul_lt_mul_of_pos_left (by linarith) hδ_pos
        have h2 : δ * (‖dir‖ + 1) ≤ r₀ / 2 := by
          have hmul := mul_le_mul_of_nonneg_right hδ_ler (by linarith [norm_nonneg dir] : 0 ≤ ‖dir‖ + 1)
          have hsimp : r₀ / (2 * (‖dir‖ + 1)) * (‖dir‖ + 1) = r₀ / 2 := by
            have hne : ‖dir‖ + 1 ≠ 0 := by linarith [norm_nonneg dir]
            field_simp [hne]
          linarith
        linarith
      have hle_u : g₁ p_δ v' ≤ g₁ p_δ u := by
        rcases hpδ_star with ⟨τ₂, hτ₂, huτ₂, w₂, hw₂, hpδ_tri⟩
        obtain ⟨μ₀, μ₁, μ₂, hμ₀, hμ₁, hμ₂, hμsum, hpδ_μ⟩ := (hConv3 _ _ _ p_δ).mp hpδ_tri
        have hE := hStarEval τ₂ hτ₂ u huτ₂ w₂ hw₂ μ₀ μ₁ μ₂ hμ₀ hμ₁ hμ₂ hμsum
        rw [hpδ_μ] at hE
        linarith [hE.1, hE.2.2 v' hv'u]
      let du : Fin K₁.n → ℝ := fun x => if x = u then 1 else 0
      let dv' : Fin K₁.n → ℝ := fun x => if x = v' then 1 else 0
      let γw : Fin K₁.n → ℝ := fun x => (a / 2 - δ) * du x + (a / 2 + δ) * dv' x + c / 3
      have hγ_nn : ∀ x : Fin K₁.n, 0 ≤ γw x := by
        intro x
        by_cases hxu : x = u
        · subst hxu
          dsimp only [γw, du, dv']
          simp only [↓reduceIte, hv'u.symm]
          linarith
        · dsimp only [γw, du, dv']
          simp only [hxu, ↓reduceIte]
          have hdv_nn : (0 : ℝ) ≤ if x = v' then 1 else 0 := by split_ifs <;> norm_num
          nlinarith
      obtain ⟨hdu_sum, hdu_pt⟩ := hIndTri τ' hτ' u huτ'
      obtain ⟨hdv_sum, hdv_pt⟩ := hIndTri τ' hτ' v' hv'τ'
      have hγ_sum : γw τ'.1 + γw τ'.2.1 + γw τ'.2.2 = 1 := by
        dsimp only [γw, du, dv']
        linear_combination (a / 2 - δ) * hdu_sum + (a / 2 + δ) * hdv_sum + hac
      have hγ_pt : γw τ'.1 • qPos τ'.1 + γw τ'.2.1 • qPos τ'.2.1 + γw τ'.2.2 • qPos τ'.2.2 = p_δ := by
        calc γw τ'.1 • qPos τ'.1 + γw τ'.2.1 • qPos τ'.2.1 + γw τ'.2.2 • qPos τ'.2.2
            = (a / 2 - δ) • (du τ'.1 • qPos τ'.1 + du τ'.2.1 • qPos τ'.2.1 + du τ'.2.2 • qPos τ'.2.2) +
              (a / 2 + δ) • (dv' τ'.1 • qPos τ'.1 + dv' τ'.2.1 • qPos τ'.2.1 + dv' τ'.2.2 • qPos τ'.2.2) +
              c • dTriCentroid2D qPos τ' := by
                dsimp only [γw, dTriCentroid2D]; module
          _ = (a / 2 - δ) • qPos u + (a / 2 + δ) • qPos v' + c • dTriCentroid2D qPos τ' := by
                dsimp only [du, dv']; rw [hdu_pt, hdv_pt]
          _ = p_δ := by
                dsimp only [p_δ, dir]; rw [← hp_ac]; module
      have hgu : g₁ p_δ u = a / 2 - δ + c / 3 := by
        rw [← hγ_pt, hEvalG1Weight τ' hτ' γw (hγ_nn _) (hγ_nn _) (hγ_nn _) hγ_sum u]
        simp only [huτ', ↓reduceIte, γw, du, dv', hv'u.symm]; ring
      have hgv : g₁ p_δ v' = a / 2 + δ + c / 3 := by
        rw [← hγ_pt, hEvalG1Weight τ' hτ' γw (hγ_nn _) (hγ_nn _) (hγ_nn _) hγ_sum v']
        simp only [hv'τ', ↓reduceIte, γw, du, dv', hv'u]; ring
      linarith
    rcases hd_sub hp_int.1 with ⟨τ, hτ, huτ, w, hw_sdiff, hp_tri⟩
    obtain ⟨ν₀, ν₁, ν₂, hν₀, hν₁, hν₂, hνsum, hp_eq⟩ := (hConv3 _ _ _ p).mp hp_tri
    have hν₀_pos : 0 < ν₀ := by
      rcases eq_or_lt_of_le hν₀ with rfl | hpos
      · exfalso
        exact hp_not_gam ⟨τ, hτ, huτ, w, hw_sdiff,
          ⟨ν₁, ν₂, hν₁, hν₂, by linarith, by simpa using hp_eq⟩⟩
      · exact hpos
    have hE := hStarEval τ hτ u huτ w hw_sdiff ν₀ ν₁ ν₂ hν₀ hν₁ hν₂ hνsum
    rw [hp_eq] at hE
    intro i hiu
    linarith [hE.1, hE.2.2 i hiu]

  have hStarBdryProps : ∀ u ∈ DVerts,
      max (|(qPos u).1|) (|(qPos u).2|) ≤ 1 ∧
      (max (|(qPos u).1|) (|(qPos u).2|) < 1 →
        ∀ p ∈ dualStar2D qPos dTris u, max (|p.1|) (|p.2|) < 1) ∧
      (max (|(qPos u).1|) (|(qPos u).2|) = 1 →
        ∃ hzs : 2 ≤ (dStarVerts u).length,
          let p_first := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos ((dStarVerts u)[0]'(by omega))
          let p_last := (1 / 2 : ℝ) • qPos u +
            (1 / 2 : ℝ) • qPos ((dStarVerts u)[(dStarVerts u).length - 1]'(by omega))
          ∀ p ∈ dualStar2D qPos dTris u,
            max (|p.1|) (|p.2|) = 1 ↔
              p ∈ segment ℝ p_last (qPos u) ∪ segment ℝ (qPos u) p_first) := by
    intro u hu
    obtain ⟨τ₀, hτ₀, huτ₀⟩ := (hDVerts u).mp hu
    have hqu_sq : qPos u ∈ closedSquare2 1 := (hTriSqProps τ₀ hτ₀).2.2.2.2.1 u huτ₀
    have hMaxLe1 : max (|(qPos u).1|) (|(qPos u).2|) ≤ 1 := max_le hqu_sq.1 hqu_sq.2
    refine ⟨hMaxLe1, ?_, ?_⟩
    · intro hMaxLt p ⟨τ, hτ, huτ, v, hv_sdiff, hp_tri⟩
      obtain ⟨μ₀, μ₁, μ₂, hμ₀, hμ₁, hμ₂, hμsum, hp_eq⟩ := (hConv3 _ _ _ p).mp hp_tri
      obtain ⟨_, _, _, _, hv_sq, hc1, hc2⟩ := hTriSqProps τ hτ
      have hvτ : v ∈ dTriFinset τ := (Finset.mem_sdiff.mp hv_sdiff).1
      have hqv := hv_sq v hvτ
      have hu1 : |(qPos u).1| < 1 := lt_of_le_of_lt (le_max_left _ _) hMaxLt
      have hu2 : |(qPos u).2| < 1 := lt_of_le_of_lt (le_max_right _ _) hMaxLt
      have hm1 : |((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v).1| < 1 := by
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        exact lt_of_le_of_lt (abs_add_le _ _) (by
          rw [abs_mul, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]; linarith [hqv.1])
      have hm2 : |((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v).2| < 1 := by
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        exact lt_of_le_of_lt (abs_add_le _ _) (by
          rw [abs_mul, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]; linarith [hqv.2])
      have hCombLt1 : ∀ (x₀ x₁ x₂ : ℝ), |x₀| < 1 → |x₁| < 1 → |x₂| < 1 →
          |μ₀ * x₀ + μ₁ * x₁ + μ₂ * x₂| < 1 := by
        intro x₀ x₁ x₂ hx₀ hx₁ hx₂
        have htri : |μ₀ * x₀ + μ₁ * x₁ + μ₂ * x₂| ≤ μ₀ * |x₀| + μ₁ * |x₁| + μ₂ * |x₂| := by
          calc |μ₀ * x₀ + μ₁ * x₁ + μ₂ * x₂|
              ≤ |μ₀ * x₀ + μ₁ * x₁| + |μ₂ * x₂| := abs_add_le _ _
            _ ≤ |μ₀ * x₀| + |μ₁ * x₁| + |μ₂ * x₂| := by linarith [abs_add_le (μ₀ * x₀) (μ₁ * x₁)]
            _ = μ₀ * |x₀| + μ₁ * |x₁| + μ₂ * |x₂| := by
                rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hμ₀, abs_of_nonneg hμ₁, abs_of_nonneg hμ₂]
        rcases eq_or_lt_of_le hμ₀ with rfl | h0pos
        · rcases eq_or_lt_of_le hμ₁ with rfl | h1pos
          · have h2pos : 0 < μ₂ := by linarith
            nlinarith
          · nlinarith
        · nlinarith
      rw [← hp_eq]
      exact max_lt (hCombLt1 _ _ _ hu1 hm1 hc1) (hCombLt1 _ _ _ hu2 hm2 hc2)
    · intro hMaxEq
      obtain ⟨_, hu_not_zs, hzs_inD, _, hSideEq1⟩ := hSide.2.1 u hu
      obtain ⟨hzs2, hzs_mem, _, hzs_bdry⟩ := hSideEq1 hMaxEq
      refine ⟨hzs2, ?_⟩
      dsimp only
      let w_first := (dStarVerts u)[0]'(by omega)
      let w_last := (dStarVerts u)[(dStarVerts u).length - 1]'(by omega)
      let p_first := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w_first
      let p_last := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w_last
      have hHalfPerim : ∀ k : Fin (dStarVerts u).length,
          (k.val = 0 ∨ k.val + 1 = (dStarVerts u).length) →
          segment ℝ (qPos u)
              ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos ((dStarVerts u)[k.val]'k.isLt)) ⊆
            {q : ℝ × ℝ | q ∈ closedSquare2 1 ∧ max (|q.1|) (|q.2|) = 1} := by
        intro k hk_end
        let wk := (dStarVerts u)[k.val]'k.isLt
        have hwk_mem : wk ∈ dStarVerts u := List.getElem_mem _
        have hwk_D : wk ∈ DVerts := hzs_inD wk hwk_mem
        have hwk_ne : wk ≠ u := by
          intro heq
          rw [heq] at hwk_mem
          exact hu_not_zs hwk_mem
        have hex_τ : ∃ τ ∈ dTris, ({u, wk} : Finset (Fin K₁.n)) ⊆ dTriFinset τ :=
          (hzs_mem wk hwk_D hwk_ne).mp hwk_mem
        have hex_f : ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ ({u, wk} : Finset (Fin K₁.n)) ⊆ f :=
          (hzs_bdry k).mpr hk_end
        have hSegFull := (hBdrySegIff u hu wk hwk_D hwk_ne.symm hex_τ).mp hex_f
        have hSub : segment ℝ (qPos u) ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos wk) ⊆
            segment ℝ (qPos u) (qPos wk) :=
          (convex_segment (qPos u) (qPos wk)).segment_subset (left_mem_segment ℝ _ _)
            ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
        exact hSub.trans hSegFull
      intro p hp
      constructor
      · intro hp_max1
        rcases hp with ⟨τ, hτ, huτ, v, hv_sdiff, hp_tri⟩
        obtain ⟨μ₀, μ₁, μ₂, hμ₀, hμ₁, hμ₂, hμsum, hp_eq⟩ := (hConv3 _ _ _ p).mp hp_tri
        obtain ⟨_, _, _, _, hv_sq, hc1, hc2⟩ := hTriSqProps τ hτ
        have hvτ : v ∈ dTriFinset τ := (Finset.mem_sdiff.mp hv_sdiff).1
        have hvu : v ≠ u := fun heq => (Finset.mem_sdiff.mp hv_sdiff).2 (Finset.mem_singleton.mpr heq)
        have hv_D : v ∈ DVerts := (hDVerts v).mpr ⟨τ, hτ, hvτ⟩
        have hqv := hv_sq v hvτ
        let m_uv : ℝ × ℝ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v
        have hm_sq : m_uv ∈ closedSquare2 1 := by
          refine ⟨?_, ?_⟩
          · dsimp only [m_uv]
            simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
            exact le_trans (abs_add_le _ _) (by
              rw [abs_mul, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]; linarith [hqu_sq.1, hqv.1])
          · dsimp only [m_uv]
            simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            exact le_trans (abs_add_le _ _) (by
              rw [abs_mul, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]; linarith [hqu_sq.2, hqv.2])
        have hμ₂_zero : μ₂ = 0 := by
          rcases eq_or_lt_of_le hμ₂ with h0 | hpos
          · exact h0.symm
          · exfalso
            have hp_m : p = μ₀ • qPos u + μ₁ • m_uv + μ₂ • dTriCentroid2D qPos τ := hp_eq.symm
            have hp1_lt : |p.1| < 1 := by
              have hp1_eq : p.1 = μ₀ * (qPos u).1 + μ₁ * m_uv.1 + μ₂ * (dTriCentroid2D qPos τ).1 := by
                rw [hp_m]; simp [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
              rw [hp1_eq]
              have htri : |μ₀ * (qPos u).1 + μ₁ * m_uv.1 + μ₂ * (dTriCentroid2D qPos τ).1| ≤
                  μ₀ * |(qPos u).1| + μ₁ * |m_uv.1| + μ₂ * |(dTriCentroid2D qPos τ).1| := by
                calc |μ₀ * (qPos u).1 + μ₁ * m_uv.1 + μ₂ * (dTriCentroid2D qPos τ).1|
                    ≤ |μ₀ * (qPos u).1 + μ₁ * m_uv.1| + |μ₂ * (dTriCentroid2D qPos τ).1| := abs_add_le _ _
                  _ ≤ |μ₀ * (qPos u).1| + |μ₁ * m_uv.1| + |μ₂ * (dTriCentroid2D qPos τ).1| := by
                        linarith [abs_add_le (μ₀ * (qPos u).1) (μ₁ * m_uv.1)]
                  _ = _ := by
                        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hμ₀, abs_of_nonneg hμ₁, abs_of_nonneg hμ₂]
              nlinarith [hqu_sq.1, hm_sq.1]
            have hp2_lt : |p.2| < 1 := by
              have hp2_eq : p.2 = μ₀ * (qPos u).2 + μ₁ * m_uv.2 + μ₂ * (dTriCentroid2D qPos τ).2 := by
                rw [hp_m]; simp [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
              rw [hp2_eq]
              have htri : |μ₀ * (qPos u).2 + μ₁ * m_uv.2 + μ₂ * (dTriCentroid2D qPos τ).2| ≤
                  μ₀ * |(qPos u).2| + μ₁ * |m_uv.2| + μ₂ * |(dTriCentroid2D qPos τ).2| := by
                calc |μ₀ * (qPos u).2 + μ₁ * m_uv.2 + μ₂ * (dTriCentroid2D qPos τ).2|
                    ≤ |μ₀ * (qPos u).2 + μ₁ * m_uv.2| + |μ₂ * (dTriCentroid2D qPos τ).2| := abs_add_le _ _
                  _ ≤ |μ₀ * (qPos u).2| + |μ₁ * m_uv.2| + |μ₂ * (dTriCentroid2D qPos τ).2| := by
                        linarith [abs_add_le (μ₀ * (qPos u).2) (μ₁ * m_uv.2)]
                  _ = _ := by
                        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hμ₀, abs_of_nonneg hμ₁, abs_of_nonneg hμ₂]
              nlinarith [hqu_sq.2, hm_sq.2]
            have hlt : max (|p.1|) (|p.2|) < 1 := max_lt hp1_lt hp2_lt
            linarith
        rcases eq_or_lt_of_le hμ₁ with hμ₁0 | hμ₁_pos
        · have hμ₀1 : μ₀ = 1 := by linarith
          have hp_u : p = qPos u := by rw [← hp_eq, ← hμ₁0, hμ₂_zero, hμ₀1]; simp
          rw [hp_u]
          exact Or.inr (left_mem_segment ℝ _ _)
        · let t : ℝ := μ₁ / 2
          have ht_pos : 0 < t := by dsimp [t]; linarith
          have ht_lt1 : t < 1 := by dsimp [t]; linarith
          have hp_uv : p = (1 - t) • qPos u + t • qPos v := by
            rw [← hp_eq, hμ₂_zero]
            have hμ₀_eq : μ₀ = 1 - 2 * t := by dsimp [t]; linarith
            have hμ₁_eq : μ₁ = 2 * t := by dsimp [t]; ring
            rw [hμ₀_eq, hμ₁_eq]; module
          have hSegPerim : segment ℝ (qPos u) (qPos v) ⊆
              {q : ℝ × ℝ | q ∈ closedSquare2 1 ∧ max (|q.1|) (|q.2|) = 1} := by
            rintro q ⟨a, c, ha, hc, hac, rfl⟩
            have hq_sq : a • qPos u + c • qPos v ∈ closedSquare2 1 := by
              refine ⟨?_, ?_⟩
              · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
                exact le_trans (abs_add_le _ _) (by
                  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hc]
                  nlinarith [hqu_sq.1, hqv.1])
              · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
                exact le_trans (abs_add_le _ _) (by
                  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hc]
                  nlinarith [hqu_sq.2, hqv.2])
            refine ⟨hq_sq, le_antisymm (max_le hq_sq.1 hq_sq.2) ?_⟩
            have hp_or : |p.1| = 1 ∨ |p.2| = 1 := by
              rcases max_choice (|p.1|) (|p.2|) with hm | hm <;> [left; right] <;> linarith
            rcases hp_or with hp1 | hp2
            · refine le_trans ?_ (le_max_left _ _)
              rw [hp_uv] at hp1
              simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hp1 ⊢
              rcases abs_le.mp hqu_sq.1 with ⟨hu_lo, hu_hi⟩
              rcases abs_le.mp hqv.1 with ⟨hv_lo, hv_hi⟩
              rcases eq_or_eq_neg_of_abs_eq hp1 with hpos | hneg
              · have hu1 : (qPos u).1 = 1 := by nlinarith
                have hv1 : (qPos v).1 = 1 := by nlinarith
                rw [hu1, hv1, show a * 1 + c * 1 = 1 by linarith, abs_one]
              · have hu1 : (qPos u).1 = -1 := by nlinarith
                have hv1 : (qPos v).1 = -1 := by nlinarith
                rw [hu1, hv1, show a * (-1) + c * (-1) = -1 by linarith, abs_neg, abs_one]
            · refine le_trans ?_ (le_max_right _ _)
              rw [hp_uv] at hp2
              simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hp2 ⊢
              rcases abs_le.mp hqu_sq.2 with ⟨hu_lo, hu_hi⟩
              rcases abs_le.mp hqv.2 with ⟨hv_lo, hv_hi⟩
              rcases eq_or_eq_neg_of_abs_eq hp2 with hpos | hneg
              · have hu2 : (qPos u).2 = 1 := by nlinarith
                have hv2 : (qPos v).2 = 1 := by nlinarith
                rw [hu2, hv2, show a * 1 + c * 1 = 1 by linarith, abs_one]
              · have hu2 : (qPos u).2 = -1 := by nlinarith
                have hv2 : (qPos v).2 = -1 := by nlinarith
                rw [hu2, hv2, show a * (-1) + c * (-1) = -1 by linarith, abs_neg, abs_one]
          have huv_sub : ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          have hex_f := (hBdrySegIff u hu v hv_D hvu.symm ⟨τ, hτ, huv_sub⟩).mpr hSegPerim
          have hv_zs : v ∈ dStarVerts u := (hzs_mem v hv_D hvu).mpr ⟨τ, hτ, huv_sub⟩
          obtain ⟨k, hk, hzk⟩ := List.mem_iff_getElem.mp hv_zs
          have hk_end : k = 0 ∨ k + 1 = (dStarVerts u).length :=
            (hzs_bdry ⟨k, hk⟩).mp (by simpa only [hzk] using hex_f)
          rcases hk_end with rfl | hk_last
          · right
            refine ⟨μ₀, μ₁, hμ₀, le_of_lt hμ₁_pos, by linarith, ?_⟩
            rw [hzk, ← hp_eq, hμ₂_zero, zero_smul, add_zero]
          · left
            have hk_eq : k = (dStarVerts u).length - 1 := by omega
            subst hk_eq
            refine ⟨μ₁, μ₀, le_of_lt hμ₁_pos, hμ₀, by linarith, ?_⟩
            rw [hzk, ← hp_eq, hμ₂_zero, zero_smul, add_zero, add_comm]
      · rintro (hp_l | hp_f)
        · rw [segment_symm] at hp_l
          exact (hHalfPerim ⟨(dStarVerts u).length - 1, by omega⟩ (Or.inr (by dsimp; omega)) hp_l).2
        · exact (hHalfPerim ⟨0, by omega⟩ (Or.inl rfl) hp_f).2

  
  have hWRayTri : ∀ a p₁ p₂ x : ℝ × ℝ,
      wRay [a, p₁, p₂] x =
        edgeCrossInt a p₁ x + edgeCrossInt p₁ p₂ x - edgeCrossInt a p₂ x := by
    intro a p₁ p₂ x
    have hfr3 : List.finRange 3 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := by decide
    unfold wRay
    change ((List.finRange 3).map (fun i => edgeCrossInt ([a, p₁, p₂][i.val]'i.isLt)
      ([a, p₁, p₂][(i.val + 1) % 3]'(Nat.mod_lt _ (by decide))) x)).sum = _
    rw [hfr3]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    change edgeCrossInt a p₁ x + (edgeCrossInt p₁ p₂ x + (edgeCrossInt p₂ a x + 0)) = _
    have hskew := hOverlay.1.1 p₂ a x
    omega

  have hWRayRange : ∀ (Q : List (ℝ × ℝ)) (x : ℝ × ℝ),
      wRay Q x = ((List.range Q.length).map (fun i =>
        if h : i < Q.length then
          edgeCrossInt (Q[i]'h) (Q[(i + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h))) x
        else 0)).sum := by
    intro Q x
    unfold wRay
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      rw [List.getElem_map, List.getElem_map, List.getElem_finRange, List.getElem_range]
      have hiQ : i < Q.length := by simpa using hi₁
      simp [hiQ]

  have hLenLeSum : ∀ L : List (List ℝ), (∀ ts ∈ L, ts ≠ []) →
      L.length ≤ (L.map List.length).sum := by
    intro L hne
    induction L with
    | nil => simp
    | cons hd tl ih =>
      have hhd : 1 ≤ hd.length := List.length_pos_of_ne_nil (hne hd List.mem_cons_self)
      have htl : tl.length ≤ (tl.map List.length).sum :=
        ih (fun ts hts => hne ts (List.mem_cons_of_mem hd hts))
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega

  have hUnitSubdiv : ∀ (ts : List ℝ),
      ts ≠ [] ∧
      (∀ h0 : 0 < ts.length, ts[0]'h0 = 0) ∧
      (∀ m : ℕ, ∀ hm : m + 1 < ts.length, ts[m]'(Nat.lt_of_succ_lt hm) < ts[m + 1]'hm) ∧
      (∀ t ∈ ts, 0 ≤ t ∧ t < 1) →
      ∀ α ∈ Set.Icc (0 : ℝ) 1,
        ∃ (m : Fin ts.length) (β : ℝ),
          β ∈ Set.Icc (0 : ℝ) 1 ∧
          let t_lo := ts[m.val]'m.isLt
          let t_hi := if hm : m.val + 1 < ts.length then ts[m.val + 1]'hm else 1
          (1 - β) * t_lo + β * t_hi = α := by
    rintro ts ⟨hts_ne, hts0, hts_mono, hts_in⟩ α ⟨hα0, hα1⟩
    have hpos : 0 < ts.length := List.length_pos_of_ne_nil hts_ne
    let S : Finset (Fin ts.length) := Finset.univ.filter (fun k => ts[k.val]'k.isLt ≤ α)
    have h0_mem : ⟨0, hpos⟩ ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hts0 hpos]
      exact hα0
    let m : Fin ts.length := S.max' ⟨⟨0, hpos⟩, h0_mem⟩
    have hm_mem : m ∈ S := Finset.max'_mem S ⟨⟨0, hpos⟩, h0_mem⟩
    have ht_lo_le : ts[m.val]'m.isLt ≤ α := (Finset.mem_filter.mp hm_mem).2
    let t_lo : ℝ := ts[m.val]'m.isLt
    let t_hi : ℝ := if hm : m.val + 1 < ts.length then ts[m.val + 1]'hm else 1
    have ht_bounds : t_lo < t_hi ∧ α ≤ t_hi := by
      dsimp only [t_lo, t_hi]
      split_ifs with hm
      · refine ⟨hts_mono m.val hm, ?_⟩
        by_contra hgt
        have hle_α : ts[m.val + 1]'hm ≤ α := le_of_not_ge hgt
        have hm1_in : (⟨m.val + 1, hm⟩ : Fin ts.length) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle_α⟩
        have hle_m : (⟨m.val + 1, hm⟩ : Fin ts.length) ≤ m := Finset.le_max' S _ hm1_in
        change m.val + 1 ≤ m.val at hle_m
        omega
      · exact ⟨(hts_in _ (List.getElem_mem _)).2, hα1⟩
    let β : ℝ := (α - t_lo) / (t_hi - t_lo)
    have hdiff_pos : 0 < t_hi - t_lo := by linarith [ht_bounds.1]
    have hdiff_ne : t_hi - t_lo ≠ 0 := ne_of_gt hdiff_pos
    refine ⟨m, β, ⟨div_nonneg (by dsimp [t_lo]; linarith) (le_of_lt hdiff_pos),
      (div_le_one hdiff_pos).mpr (by dsimp [t_lo]; linarith [ht_bounds.2])⟩, ?_⟩
    change (1 - β) * t_lo + β * t_hi = α
    dsimp only [β]
    field_simp [hdiff_ne]
    ring

  have hFindBlock : ∀ (L : List (List ℝ)) (k : ℕ),
      k < (L.map List.length).sum →
      ∃ (r : ℕ) (hr : r < L.length) (mb : Fin (L[r]'hr).length),
        ((L.take r).map List.length).sum + mb.val = k := by
    intro L
    induction L with
    | nil => intro k hk; simp at hk
    | cons hd tl ih =>
      intro k hk
      simp only [List.map_cons, List.sum_cons] at hk
      by_cases hlt : k < hd.length
      · exact ⟨0, Nat.zero_lt_succ _, ⟨k, hlt⟩, by simp⟩
      · obtain ⟨r', hr', mb', heq'⟩ := ih (k - hd.length) (by omega)
        refine ⟨r' + 1, Nat.succ_lt_succ hr', mb', ?_⟩
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
        omega

  
  have hPerUB : ∀ u ∈ DVerts, ∀ b : Bool,
      ∃ (domTris2D_ub : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
        (Φ_lid2D_ub : ℝ × ℝ → (Fin K₁.n → ℝ)),
        DualStar2DLidData K₁ qPos dTris g₁ rimSegs u b (resFlags u b)
          domTris2D_ub Φ_lid2D_ub := by
    intro u hu b
    obtain ⟨hMaxLe1, hLt1_perim, hEq1_arc⟩ := hStarBdryProps u hu
    let rs := rimSegs u b
    let R := rs.length
    let domFan := rs.map (fun seg => (qPos u, seg.1, seg.2.1))
    obtain ⟨hrs_ne, hGam_eq, hStar_eq, hSeg_det, hRs_chain, hRimLt1, hRimEq1, _, _⟩ :=
      (hWall u hu b).2.2.2.2.2.2.2.2.2.2
    have hR_pos : 0 < R := List.length_pos_of_ne_nil hrs_ne
    have hDomFan_ne : domFan ≠ [] := by simp [domFan, rs, hrs_ne]
    have hDomFan_car : (⋃ T ∈ domFan, triHull2D T) = dualStar2D qPos dTris u := by
      rw [hStar_eq]
      ext p
      simp only [Set.mem_iUnion, domFan, rs, List.mem_map]
      constructor
      · rintro ⟨T, ⟨seg, hseg, rfl⟩, hp⟩; exact ⟨seg, hseg, hp⟩
      · rintro ⟨seg, hseg, hp⟩; exact ⟨(qPos u, seg.1, seg.2.1), ⟨seg, hseg, rfl⟩, hp⟩
    have hDomFan_det : ∀ T ∈ domFan, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) := by
      intro T hT
      rcases List.mem_map.mp hT with ⟨seg, hseg, rfl⟩
      exact hSeg_det seg hseg
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hBdryNil, hBdryGe2, _, _, hBdryProper⟩ :=
      hRes u hu b
    obtain ⟨hAlpha_len, hAlpha_wf, hQhat_simp, hQhat_len, hP_ne, hP_det, hP_disj,
      hP_bdryEdge, hP_intEdge, hCont_Θ, hBij_Θ, hAff_Θ, hEdge_Θ⟩ := hSlice u hu b
    let fullBdry := rs.map (fun s => (s.2.2.1, s.2.2.2)) ++ bdryChain u b
    have hR_le_alpha : R ≤ (alphas u b).length := by
      rw [hAlpha_len]
      simp [R, rs]

    
    have hFanTele : ∀ x : ℝ × ℝ,
        (domFan.map (fun T => wRay [T.1, T.2.1, T.2.2] x)).sum =
          (rs.map (fun seg => edgeCrossInt seg.1 seg.2.1 x)).sum +
          edgeCrossInt (qPos u) ((rs[0]'hR_pos).1) x -
          edgeCrossInt (qPos u) ((rs[R - 1]'(Nat.sub_lt hR_pos Nat.zero_lt_one)).2.1) x := by
      intro x
      have hPref : ∀ m : ℕ, 1 ≤ m → ∀ hm : m ≤ R,
          (((rs.take m).map (fun seg => wRay [qPos u, seg.1, seg.2.1] x)).sum) =
            (((rs.take m).map (fun seg => edgeCrossInt seg.1 seg.2.1 x)).sum) +
            edgeCrossInt (qPos u) ((rs[0]'hR_pos).1) x -
            edgeCrossInt (qPos u) ((rs[m - 1]'(by omega)).2.1) x := by
        intro m hm1 hmR
        induction m with
        | zero => omega
        | succ k ih =>
          by_cases hk0 : k = 0
          · subst hk0
            have htake1 : rs.take 1 = [rs[0]'hR_pos] := by
              rw [show (1 : ℕ) = 0 + 1 from rfl, List.take_add_one, List.take_zero,
                List.nil_append, List.getElem?_eq_getElem hR_pos, Option.toList_some]
            rw [htake1]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              Nat.sub_self]
            rw [hWRayTri]
            omega
          · have hk1 : 1 ≤ k := by omega
            have hkR : k < R := by omega
            have htake_succ : rs.take (k + 1) = rs.take k ++ [rs[k]'hkR] := by
              rw [List.take_add_one, List.getElem?_eq_getElem hkR, Option.toList_some]
            rw [htake_succ, List.map_append, List.sum_append, List.map_append, List.sum_append,
              ih hk1 (le_of_lt hkR)]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              Nat.add_sub_cancel]
            rw [hWRayTri]
            have hch : (rs[k - 1]'(by omega)).2.1 = (rs[k]'hkR).1 := by
              have hk_rs : k < (rimSegs u b).length := hkR
              simpa [show k - 1 + 1 = k by omega] using (hRs_chain (k - 1) (by omega)).1
            rw [hch]
            omega
      have hAtR := hPref R (by omega) le_rfl
      rw [show rs.take R = rs from List.take_length] at hAtR
      simpa only [domFan, List.map_map, Function.comp_def] using hAtR

    
    have hBaseExists : ∃ (Q_base : List (ℝ × ℝ)) (domAlphas : List (List ℝ)),
        IsPosOrientedSimplePoly2D Q_base ∧
        domAlphas.length = Q_base.length ∧
        (∀ ts ∈ domAlphas,
          ts ≠ [] ∧
          (∀ h0 : 0 < ts.length, ts[0]'h0 = 0) ∧
          (∀ m : ℕ, ∀ hm : m + 1 < ts.length, ts[m]'(Nat.lt_of_succ_lt hm) < ts[m + 1]'hm) ∧
          (∀ t ∈ ts, 0 ≤ t ∧ t < 1)) ∧
        (domAlphas.map List.length).sum = ((alphas u b).map List.length).sum ∧
        polyEdgeSet2D Q_base ⊆ (⋃ T ∈ domFan, triHull2D T) ∧
        (∀ x : ℝ × ℝ, (domFan.map (fun T => wRay [T.1, T.2.1, T.2.2] x)).sum = wRay Q_base x) ∧
        R ≤ Q_base.length ∧
        domAlphas.take R = (alphas u b).take R ∧
        (∀ j : Fin R, ∀ hjb : j.val < Q_base.length,
          Q_base[j.val]'hjb = (rs[j.val]'j.isLt).1 ∧
          Q_base[(j.val + 1) % Q_base.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hjb)) =
            (rs[j.val]'j.isLt).2.1) ∧
        (max (|(qPos u).1|) (|(qPos u).2|) = 1 →
          ∃ N_rem : ℕ, 1 ≤ N_rem ∧
            Q_base = rs.map (fun s => s.1) ++
              [(rs[R - 1]'(Nat.sub_lt hR_pos Nat.zero_lt_one)).2.1, qPos u] ∧
            domAlphas = (alphas u b).take R ++
              [[(0 : ℝ)], (List.range N_rem).map (fun m : ℕ => (m : ℝ) / (N_rem : ℝ))]) := by
      rcases lt_or_eq_of_le hMaxLe1 with hMaxLt | hMaxEq
      · 
        let Q_base := rs.map (fun s => s.1)
        let domAlphas := alphas u b
        obtain ⟨_, _, hPos_Qb, hClose_rs⟩ := hRimLt1 hMaxLt
        have hbc_nil : bdryChain u b = [] := hBdryNil hMaxLt
        have hAl_eq_R : (alphas u b).length = R := by
          rw [hAlpha_len]; simp [hbc_nil, R, rs]
        have hQb_len : Q_base.length = R := by simp [Q_base, R]
        have hQb_edge : ∀ j : Fin R, ∀ hjb : j.val < Q_base.length,
            Q_base[j.val]'hjb = (rs[j.val]'j.isLt).1 ∧
            Q_base[(j.val + 1) % Q_base.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hjb)) =
              (rs[j.val]'j.isLt).2.1 := by
          intro j hjb
          refine ⟨by simp [Q_base], ?_⟩
          by_cases hj1 : j.val + 1 < R
          · have hmod : (j.val + 1) % Q_base.length = j.val + 1 := by
              rw [hQb_len]; exact Nat.mod_eq_of_lt hj1
            simp only [hmod, Q_base, List.getElem_map]
            exact (hRs_chain j.val hj1).1.symm
          · have hj_last : j.val = R - 1 := by omega
            have hmod : (j.val + 1) % Q_base.length = 0 := by
              rw [hQb_len, show j.val + 1 = R by omega, Nat.mod_self]
            rw [hIdxEq Q_base _ 0 _ (Nat.zero_lt_of_lt hjb) hmod]
            simp only [Q_base, List.getElem_map, hj_last]
            dsimp only [R, rs]
            exact (hClose_rs hR_pos).1.symm
        refine ⟨Q_base, domAlphas, hPos_Qb, hAl_eq_R.trans hQb_len.symm, hAlpha_wf, rfl,
          ?_, ?_, le_of_eq hQb_len.symm, rfl, hQb_edge, fun hEq1 => absurd hEq1 (ne_of_lt hMaxLt)⟩
        · intro p hp
          rcases Set.mem_iUnion.mp hp with ⟨i, hp_seg⟩
          have hiR : i.val < R := hQb_len ▸ i.isLt
          obtain ⟨he1, he2⟩ := hQb_edge ⟨i.val, hiR⟩ i.isLt
          rw [he1, he2] at hp_seg
          refine Set.mem_iUnion₂.mpr ⟨(qPos u, (rs[i.val]'hiR).1, (rs[i.val]'hiR).2.1),
            List.mem_map.mpr ⟨rs[i.val]'hiR, List.getElem_mem _, rfl⟩, ?_⟩
          exact (convex_convexHull ℝ _).segment_subset
            (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hp_seg
        · intro x
          rw [hFanTele x, (hClose_rs hR_pos).1, sub_eq_add_neg, add_assoc, add_neg_cancel,
            add_zero, hWRayRange Q_base x]
          congr 1
          apply List.ext_getElem
          · simp [Q_base]
          · intro i hi₁ hi₂
            rw [List.getElem_map, List.getElem_map, List.getElem_range]
            have hiR : i < R := by simpa [Q_base, R] using hi₂
            have hiQb : i < Q_base.length := hQb_len.symm ▸ hiR
            obtain ⟨he1, he2⟩ := hQb_edge ⟨i, hiR⟩ hiQb
            simp [hiQb, he1, he2]
      · 
        let p_first := (rs[0]'hR_pos).1
        let p_last := (rs[R - 1]'(Nat.sub_lt hR_pos Nat.zero_lt_one)).2.1
        let Q_raw := [qPos u] ++ rs.map (fun s => s.1) ++ [p_last]
        let Q_base := rotList2D Q_raw 1
        obtain ⟨_, hPos_raw, _⟩ := hRimEq1 hMaxEq hR_pos
        have hPos_Qb : IsPosOrientedSimplePoly2D Q_base :=
          hOverlay.2.2.1 Q_raw 1 (by simp [Q_raw]) hPos_raw
        have hQb_eq : Q_base = rs.map (fun s => s.1) ++ [p_last, qPos u] := by
          simp [Q_base, Q_raw, rotList2D, List.append_assoc]
        have hQb_len : Q_base.length = R + 2 := by simp [hQb_eq, R]
        have hbc_ge2 : 2 ≤ (bdryChain u b).length := hBdryGe2 hMaxEq
        have hDrop_len : ((alphas u b).drop R).length = (bdryChain u b).length := by
          rw [List.length_drop, hAlpha_len]
          simp [R, rs]
        let K_bdry := (((alphas u b).drop R).map List.length).sum
        have hK_ge2 : 2 ≤ K_bdry := by
          have h1 := hLenLeSum ((alphas u b).drop R)
            (fun ts hts => (hAlpha_wf ts (List.mem_of_mem_drop hts)).1)
          omega
        let N_rem := K_bdry - 1
        have hN_rem1 : 1 ≤ N_rem := by omega
        have hN_rem_pos : 0 < N_rem := by omega
        have hN_rem_rpos : (0 : ℝ) < (N_rem : ℝ) := Nat.cast_pos.mpr hN_rem1
        let ts_last : List ℝ := (List.range N_rem).map (fun m : ℕ => (m : ℝ) / (N_rem : ℝ))
        let domAlphas := (alphas u b).take R ++ [[(0 : ℝ)], ts_last]
        have hDa_len : domAlphas.length = Q_base.length := by
          rw [hQb_len]
          simp [domAlphas, Nat.min_eq_left hR_le_alpha]
        have hDa_wf : ∀ ts ∈ domAlphas,
            ts ≠ [] ∧
            (∀ h0 : 0 < ts.length, ts[0]'h0 = 0) ∧
            (∀ m : ℕ, ∀ hm : m + 1 < ts.length, ts[m]'(Nat.lt_of_succ_lt hm) < ts[m + 1]'hm) ∧
            (∀ t ∈ ts, 0 ≤ t ∧ t < 1) := by
          intro ts hts
          rcases List.mem_append.mp hts with h_take | h_tail
          · exact hAlpha_wf ts (List.mem_of_mem_take h_take)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h_tail
            rcases h_tail with rfl | rfl
            · refine ⟨by simp, fun _ => rfl, fun m hm => by simp at hm, ?_⟩
              intro t ht; simp at ht; subst ht; norm_num
            · refine ⟨by simp [ts_last]; omega, ?_, ?_, ?_⟩
              · intro h0
                simp [ts_last]
              · intro m hm
                have hm_len : m + 1 < N_rem := by simpa [ts_last] using hm
                simp only [ts_last, List.getElem_map, List.getElem_range]
                exact div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self m) hN_rem_rpos
              · intro t ht
                rcases List.mem_map.mp ht with ⟨m, hm_r, rfl⟩
                have hm_lt : m < N_rem := List.mem_range.mp hm_r
                exact ⟨div_nonneg (Nat.cast_nonneg m) (le_of_lt hN_rem_rpos),
                  (div_lt_one hN_rem_rpos).mpr (by exact_mod_cast hm_lt)⟩
        have hDa_sum : (domAlphas.map List.length).sum = ((alphas u b).map List.length).sum := by
          have hsplit : ((alphas u b).map List.length).sum =
              (((alphas u b).take R).map List.length).sum + K_bdry := by
            conv_lhs => rw [← List.take_append_drop R (alphas u b)]
            rw [List.map_append, List.sum_append]
          rw [hsplit]
          simp only [domAlphas, List.map_append, List.sum_append, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, List.length_singleton, ts_last, List.length_map,
            List.length_range]
          omega
        have hQb_edge : ∀ j : Fin R, ∀ hjb : j.val < Q_base.length,
            Q_base[j.val]'hjb = (rs[j.val]'j.isLt).1 ∧
            Q_base[(j.val + 1) % Q_base.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hjb)) =
              (rs[j.val]'j.isLt).2.1 := by
          intro j hjb
          have hj_map : j.val < (rs.map (fun s => s.1)).length := by simp [R]
          have h1 : Q_base[j.val]'hjb = (rs[j.val]'j.isLt).1 := by
            simp only [hQb_eq]
            rw [List.getElem_append_left hj_map, List.getElem_map]
          refine ⟨h1, ?_⟩
          have hmod : (j.val + 1) % Q_base.length = j.val + 1 := by
            rw [hQb_len]; exact Nat.mod_eq_of_lt (by omega)
          have hStep : Q_base[(j.val + 1) % Q_base.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hjb)) =
              Q_base[j.val + 1]'(by omega) := by
            congr 1
          rw [hStep]
          simp only [hQb_eq]
          by_cases hj1 : j.val + 1 < R
          · have hj1_map : j.val + 1 < (rs.map (fun s => s.1)).length := by simp [R]; exact hj1
            rw [List.getElem_append_left hj1_map, List.getElem_map]
            exact (hRs_chain j.val hj1).1.symm
          · have hj_last : j.val = R - 1 := by omega
            have hge : (rs.map (fun s => s.1)).length ≤ j.val + 1 := by simp [R]; omega
            rw [List.getElem_append_right hge]
            have hsub0 : j.val + 1 - (rs.map (fun s => s.1)).length = 0 := by simp [R]
            rw [hIdxEq [p_last, qPos u] _ 0 _ (by simp) hsub0, List.getElem_cons_zero]
            dsimp only [p_last]
            rw [hIdxEq rs (R - 1) j.val _ j.isLt hj_last.symm]
        have hQb_R : ∀ hR0 : R < Q_base.length, Q_base[R]'hR0 = p_last := by
          intro hR0
          simp only [hQb_eq]
          rw [List.getElem_append_right (by simp [R])]
          simp [R]
        have hQb_R1 : ∀ hR1 : R + 1 < Q_base.length, Q_base[R + 1]'hR1 = qPos u := by
          intro hR1
          simp only [hQb_eq]
          rw [List.getElem_append_right (by simp [R])]
          have hsub1 : R + 1 - (rs.map (fun s => s.1)).length = 1 := by simp [R]
          simp only [hsub1]; rfl
        have hQb_0 : ∀ h0 : 0 < Q_base.length, Q_base[0]'h0 = p_first := by
          intro h0
          simpa only [p_first] using (hQb_edge ⟨0, hR_pos⟩ h0).1
        have hTakeDa : domAlphas.take R = (alphas u b).take R := by
          dsimp only [domAlphas]
          rw [List.take_append_of_le_length (by simp [Nat.min_eq_left hR_le_alpha]),
            List.take_take, Nat.min_self]
        refine ⟨Q_base, domAlphas, hPos_Qb, hDa_len, hDa_wf, hDa_sum, ?_, ?_,
          by omega, hTakeDa, hQb_edge, fun _ => ⟨N_rem, hN_rem1, hQb_eq, rfl⟩⟩
        · intro p hp
          rcases Set.mem_iUnion.mp hp with ⟨i, hp_seg⟩
          by_cases hiR : i.val < R
          · obtain ⟨he1, he2⟩ := hQb_edge ⟨i.val, hiR⟩ i.isLt
            rw [he1, he2] at hp_seg
            refine Set.mem_iUnion₂.mpr ⟨(qPos u, (rs[i.val]'hiR).1, (rs[i.val]'hiR).2.1),
              List.mem_map.mpr ⟨rs[i.val]'hiR, List.getElem_mem _, rfl⟩, ?_⟩
            exact (convex_convexHull ℝ _).segment_subset
              (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hp_seg
          · by_cases hiEqR : i.val = R
            · have hmod : (i.val + 1) % Q_base.length = R + 1 := by
                rw [hiEqR, hQb_len]; exact Nat.mod_eq_of_lt (by omega)
              have he1 : Q_base[i.val]'i.isLt = p_last := by simpa [hiEqR] using hQb_R (hiEqR ▸ i.isLt)
              have he2 : Q_base[(i.val + 1) % Q_base.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
                  qPos u := by simpa [hmod] using hQb_R1 (by omega)
              rw [he1, he2] at hp_seg
              let segL := rs[R - 1]'(Nat.sub_lt hR_pos Nat.zero_lt_one)
              refine Set.mem_iUnion₂.mpr ⟨(qPos u, segL.1, segL.2.1),
                List.mem_map.mpr ⟨segL, List.getElem_mem _, rfl⟩, ?_⟩
              exact (convex_convexHull ℝ _).segment_subset
                (subset_convexHull ℝ _ (by simp [segL, p_last]))
                (subset_convexHull ℝ _ (by simp)) hp_seg
            · have hiR1 : i.val = R + 1 := by omega
              have hmod : (i.val + 1) % Q_base.length = 0 := by
                rw [hiR1, hQb_len, show R + 1 + 1 = R + 2 by ring, Nat.mod_self]
              have he1 : Q_base[i.val]'i.isLt = qPos u := by simpa [hiR1] using hQb_R1 (hiR1 ▸ i.isLt)
              have he2 : Q_base[(i.val + 1) % Q_base.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
                  p_first := by simpa [hmod] using hQb_0 (by omega)
              rw [he1, he2] at hp_seg
              let seg0 := rs[0]'hR_pos
              refine Set.mem_iUnion₂.mpr ⟨(qPos u, seg0.1, seg0.2.1),
                List.mem_map.mpr ⟨seg0, List.getElem_mem _, rfl⟩, ?_⟩
              exact (convex_convexHull ℝ _).segment_subset
                (subset_convexHull ℝ _ (by simp))
                (subset_convexHull ℝ _ (by simp [seg0, p_first])) hp_seg
        · intro x
          rw [hFanTele x, hWRayRange Q_base x]
          have hRangeSplit : List.range Q_base.length = List.range R ++ [R, R + 1] := by
            rw [hQb_len, List.range_succ, List.range_succ, List.append_assoc]; rfl
          rw [hRangeSplit, List.map_append, List.sum_append]
          have hMapR : (List.range R).map (fun i =>
              if h : i < Q_base.length then
                edgeCrossInt (Q_base[i]'h)
                  (Q_base[(i + 1) % Q_base.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h))) x
              else 0) = rs.map (fun seg => edgeCrossInt seg.1 seg.2.1 x) := by
            apply List.ext_getElem
            · simp [R]
            · intro i hi₁ hi₂
              rw [List.getElem_map, List.getElem_map, List.getElem_range]
              have hiR : i < R := by simpa [R] using hi₂
              have hiQb : i < Q_base.length := by omega
              obtain ⟨he1, he2⟩ := hQb_edge ⟨i, hiR⟩ hiQb
              simp [hiQb, he1, he2]
          rw [hMapR]
          have hR_lt : R < Q_base.length := by omega
          have hR1_lt : R + 1 < Q_base.length := by omega
          have h0_lt : 0 < Q_base.length := by omega
          have hmodR : (R + 1) % Q_base.length = R + 1 := by
            rw [hQb_len]; exact Nat.mod_eq_of_lt (by omega)
          have hmodR1 : (R + 1 + 1) % Q_base.length = 0 := by
            rw [hQb_len, show R + 1 + 1 = R + 2 by ring, Nat.mod_self]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            hR_lt, hR1_lt, ↓reduceDIte]
          have heR : edgeCrossInt (Q_base[R]'hR_lt)
              (Q_base[(R + 1) % Q_base.length]'(Nat.mod_lt _ h0_lt)) x =
              edgeCrossInt p_last (qPos u) x := by
            congr 1
            · exact hQb_R hR_lt
            · simpa [hmodR] using hQb_R1 hR1_lt
          have heR1 : edgeCrossInt (Q_base[R + 1]'hR1_lt)
              (Q_base[(R + 1 + 1) % Q_base.length]'(Nat.mod_lt _ h0_lt)) x =
              edgeCrossInt (qPos u) p_first x := by
            congr 1
            · exact hQb_R1 hR1_lt
            · simpa [hmodR1] using hQb_0 h0_lt
          rw [heR, heR1]
          have hskew := hOverlay.1.1 (qPos u) p_last x
          dsimp only [p_first, p_last] at hskew ⊢
          omega

    obtain ⟨Q_base, domAlphas, hPos_Qb, hDa_len, hDa_wf, hDa_sum, hQb_sub, hFan_wRay,
      hR_le_Qb, hTake_Da, hQb_edge, hMax1_shape⟩ := hBaseExists

    
    have hDomFan_disj :
        List.Pairwise (fun T₁ T₂ => Disjoint (triInt2D T₁) (triInt2D T₂)) domFan := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      rw [Set.disjoint_left]
      intro x hxi hxj
      have hiR : i < R := by simpa [domFan, R] using hi
      have hjR : j < R := by simpa [domFan, R] using hj
      have hTi_eq : domFan[i]'hi = (qPos u, (rs[i]'hiR).1, (rs[i]'hiR).2.1) := by simp [domFan]
      have hTj_eq : domFan[j]'hj = (qPos u, (rs[j]'hjR).1, (rs[j]'hjR).2.1) := by simp [domFan]
      rw [hTi_eq] at hxi
      rw [hTj_eq] at hxj
      obtain ⟨s₁, hs₁, p₁, hp₁_seg, hp₁_ne1, hp₁_ne2, hx₁⟩ :=
        (hTriGeom _ (hSeg_det _ (List.getElem_mem _))).2 x hxi
      obtain ⟨s₂, hs₂, p₂, hp₂_seg, hp₂_ne1, hp₂_ne2, hx₂⟩ :=
        (hTriGeom _ (hSeg_det _ (List.getElem_mem _))).2 x hxj
      have hp₁_gam : p₁ ∈ dualGammaInt2D qPos dTris u := by
        rw [hGam_eq]; exact Set.mem_iUnion₂.mpr ⟨rs[i]'hiR, List.getElem_mem _, hp₁_seg⟩
      have hp₂_gam : p₂ ∈ dualGammaInt2D qPos dTris u := by
        rw [hGam_eq]; exact Set.mem_iUnion₂.mpr ⟨rs[j]'hjR, List.getElem_mem _, hp₂_seg⟩
      obtain ⟨_, hp_eq⟩ := hRayUniq u hu s₁ hs₁ s₂ hs₂ p₁ hp₁_gam p₂ hp₂_gam (hx₁.symm.trans hx₂)
      subst hp_eq
      have hSimp := hPos_Qb.1
      have hiN : i < Q_base.length := lt_of_lt_of_le hiR hR_le_Qb
      have hjN : j < Q_base.length := lt_of_lt_of_le hjR hR_le_Qb
      have hN_pos : 0 < Q_base.length := Nat.zero_lt_of_lt hiN
      obtain ⟨hei1, hei2⟩ := hQb_edge ⟨i, hiR⟩ hiN
      obtain ⟨hej1, hej2⟩ := hQb_edge ⟨j, hjR⟩ hjN
      dsimp only at hp₁_seg hp₁_ne1 hp₁_ne2 hp₂_seg hp₂_ne1 hp₂_ne2 hei1 hei2 hej1 hej2
      simp only [← hei1, ← hei2] at hp₁_seg hp₁_ne1 hp₁_ne2
      simp only [← hej1, ← hej2] at hp₂_seg hp₂_ne1 hp₂_ne2
      by_cases hAdj1 : (i + 1) % Q_base.length = j
      · have hmod2 : (j + 1) % Q_base.length = (i + 2) % Q_base.length := by
          rw [← hAdj1, Nat.mod_add_mod]
        have hp₂_seg' : p₁ ∈ segment ℝ
            (Q_base[(i + 1) % Q_base.length]'(Nat.mod_lt _ hN_pos))
            (Q_base[(i + 2) % Q_base.length]'(Nat.mod_lt _ hN_pos)) := by
          rwa [hIdxEq Q_base j _ hjN _ hAdj1.symm,
               hIdxEq Q_base ((j + 1) % Q_base.length) _ _ _ hmod2] at hp₂_seg
        have hmem_inter := hSimp.2.2.1 ⟨i, hiN⟩ ⟨hp₁_seg, hp₂_seg'⟩
        exact hp₁_ne2 (Set.mem_singleton_iff.mp hmem_inter)
      · by_cases hAdj2 : (j + 1) % Q_base.length = i
        · have hmod2 : (i + 1) % Q_base.length = (j + 2) % Q_base.length := by
            rw [← hAdj2, Nat.mod_add_mod]
          have hp₁_seg' : p₁ ∈ segment ℝ
              (Q_base[(j + 1) % Q_base.length]'(Nat.mod_lt _ hN_pos))
              (Q_base[(j + 2) % Q_base.length]'(Nat.mod_lt _ hN_pos)) := by
            rwa [hIdxEq Q_base i _ hiN _ hAdj2.symm,
                 hIdxEq Q_base ((i + 1) % Q_base.length) _ _ _ hmod2] at hp₁_seg
          have hmem_inter := hSimp.2.2.1 ⟨j, hjN⟩ ⟨hp₂_seg, hp₁_seg'⟩
          exact hp₂_ne2 (Set.mem_singleton_iff.mp hmem_inter)
        · exact Set.disjoint_left.mp
            (hSimp.2.2.2 ⟨i, hiN⟩ ⟨j, hjN⟩ (ne_of_lt hij) hAdj1 hAdj2) hp₁_seg hp₂_seg

    
    let N := Q_base.length
    have hN_pos : 0 < N := by have h3 := hPos_Qb.1.1; dsimp [N]; omega
    let block : Fin N → List (ℝ × ℝ) := fun j =>
      subdivSegPts (Q_base[j.val]'j.isLt)
        (Q_base[(j.val + 1) % N]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))
        (domAlphas.getD j.val [0])
    let Q_dom := (List.finRange N).flatMap block
    obtain ⟨hPos_Qdom, hQdom_len_sum, hQdom_edges, hQdom_wRay⟩ :=
      hOverlay.2.1 Q_base domAlphas hPos_Qb hDa_len hDa_wf
    have hQdom_eq_Qhat : Q_dom.length = (Q_hat u b).length := by
      change ((List.finRange Q_base.length).flatMap block).length = (Q_hat u b).length
      rw [hQdom_len_sum, hDa_sum, hQhat_len]

    have hBlockLen : ∀ j : Fin N, ∀ hj : j.val < domAlphas.length,
        (block j).length = (domAlphas[j.val]'hj).length := by
      intro j hj
      dsimp only [block, subdivSegPts]
      rw [List.getD_eq_getElem domAlphas [0] hj, List.length_map]

    have hPrefFlatLen : ∀ k : ℕ, k ≤ N →
        (((List.finRange N).take k).flatMap block).length =
          ((domAlphas.take k).map List.length).sum := by
      intro k hkN
      rw [List.length_flatMap]
      congr 1
      apply List.ext_getElem
      · simp [N, hDa_len, Nat.min_eq_left hkN]
      · intro r hr₁ hr₂
        rw [List.getElem_map, List.getElem_take, List.getElem_finRange,
          List.getElem_map, List.getElem_take]
        have hr_da : r < domAlphas.length := by
          have hrk : r < k := by simpa [N, Nat.min_eq_left hkN] using hr₁
          omega
        exact hBlockLen _ hr_da

    have hGetCongr : ∀ (L₁ L₂ : List (ℝ × ℝ)) (h : L₁ = L₂) (k : ℕ) (hk : k < L₁.length),
        L₁[k]'hk = L₂[k]'(h ▸ hk) := by
      rintro _ _ rfl _ _; rfl

    have hQdomElem : ∀ (j : Fin N) (hj : j.val < domAlphas.length)
        (m : Fin (domAlphas[j.val]'hj).length),
        let off := ((domAlphas.take j.val).map List.length).sum
        ∃ h_idx : off + m.val < Q_dom.length,
          Q_dom[off + m.val]'h_idx =
            (1 - (domAlphas[j.val]'hj)[m.val]'m.isLt) • (Q_base[j.val]'j.isLt) +
            ((domAlphas[j.val]'hj)[m.val]'m.isLt) •
              (Q_base[(j.val + 1) % N]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) := by
      intro j hj m
      let off := ((domAlphas.take j.val).map List.length).sum
      have hj_fr : j.val < (List.finRange N).length := by simp [N]
      have hfr_j : (List.finRange N)[j.val]'hj_fr = j := by
        rw [List.getElem_finRange]
        ext; rfl
      have hSplit : List.finRange N =
          (List.finRange N).take j.val ++ j :: (List.finRange N).drop (j.val + 1) := by
        conv_lhs => rw [← List.take_append_drop j.val (List.finRange N)]
        rw [List.drop_eq_getElem_cons hj_fr, hfr_j]
      have hQsplit : Q_dom =
          ((List.finRange N).take j.val).flatMap block ++
            (block j ++ ((List.finRange N).drop (j.val + 1)).flatMap block) := by
        dsimp only [Q_dom]
        conv_lhs => rw [hSplit]
        rw [List.flatMap_append, List.flatMap_cons]
      have hpre_len : (((List.finRange N).take j.val).flatMap block).length = off :=
        hPrefFlatLen j.val (le_of_lt j.isLt)
      have hm_bl : m.val < (block j).length := by rw [hBlockLen j hj]; exact m.isLt
      have h_idx : off + m.val < Q_dom.length := by
        rw [hQsplit, List.length_append, List.length_append, hpre_len]
        omega
      refine ⟨h_idx, ?_⟩
      have hget1 : Q_dom[off + m.val]'h_idx =
          (block j ++ ((List.finRange N).drop (j.val + 1)).flatMap block)[m.val]'(by
            rw [List.length_append]; omega) := by
        rw [hGetCongr Q_dom _ hQsplit (off + m.val) h_idx,
          List.getElem_append_right (by rw [hpre_len]; omega)]
        congr 1; omega
      rw [hget1, List.getElem_append_left hm_bl]
      dsimp only [block, subdivSegPts] at hm_bl ⊢
      simp only [List.getD_eq_getElem domAlphas [0] hj, List.getElem_map]

    have hFlatSeg : ∀ (j : Fin N) (hj : j.val < domAlphas.length)
        (m : Fin (domAlphas[j.val]'hj).length),
        let ts := domAlphas[j.val]'hj
        let off := ((domAlphas.take j.val).map List.length).sum
        let t_lo := ts[m.val]'m.isLt
        let t_hi := if hm : m.val + 1 < ts.length then ts[m.val + 1]'hm else 1
        let a := Q_base[j.val]'j.isLt
        let b_pt := Q_base[(j.val + 1) % N]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
        ∃ h_idx : off + m.val < Q_dom.length,
          Q_dom[off + m.val]'h_idx = (1 - t_lo) • a + t_lo • b_pt ∧
          Q_dom[(off + m.val + 1) % Q_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h_idx)) =
            (1 - t_hi) • a + t_hi • b_pt := by
      intro j hj m
      dsimp only
      let ts := domAlphas[j.val]'hj
      let off := ((domAlphas.take j.val).map List.length).sum
      let b_pt := Q_base[(j.val + 1) % N]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
      obtain ⟨h_idx, h_lo⟩ := hQdomElem j hj m
      refine ⟨h_idx, h_lo, ?_⟩
      by_cases hm : m.val + 1 < (domAlphas[j.val]'hj).length
      · obtain ⟨h_idx1, h_hi1⟩ := hQdomElem j hj ⟨m.val + 1, hm⟩
        have hmod : (off + m.val + 1) % Q_dom.length = off + (m.val + 1) := by
          rw [show off + m.val + 1 = off + (m.val + 1) by omega]
          exact Nat.mod_eq_of_lt h_idx1
        simp only [hm, ↓reduceDIte]
        simpa only [off, hmod] using h_hi1
      · have hm_lt : m.val < (domAlphas[j.val]'hj).length := m.isLt
        have hm_end : m.val + 1 = (domAlphas[j.val]'hj).length := by omega
        simp only [hm, ↓reduceDIte, sub_self, zero_smul, one_smul, zero_add]
        have hoff_next : off + m.val + 1 = ((domAlphas.take (j.val + 1)).map List.length).sum := by
          dsimp only [off]
          rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
            List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
          omega
        by_cases hj1 : j.val + 1 < N
        · have hj1_da : j.val + 1 < domAlphas.length := hDa_len ▸ hj1
          have hts1_pos : 0 < (domAlphas[j.val + 1]'hj1_da).length :=
            List.length_pos_of_ne_nil (hDa_wf _ (List.getElem_mem _)).1
          obtain ⟨h_idx1, h_next0⟩ := hQdomElem ⟨j.val + 1, hj1⟩ hj1_da ⟨0, hts1_pos⟩
          dsimp only at h_idx1 h_next0
          have hts1_0 : (domAlphas[j.val + 1]'hj1_da)[0]'hts1_pos = 0 :=
            (hDa_wf _ (List.getElem_mem _)).2.1 hts1_pos
          have hmod_Qdom : (off + m.val + 1) % Q_dom.length =
              ((domAlphas.take (j.val + 1)).map List.length).sum + 0 := by
            rw [hoff_next, Nat.add_zero]
            exact Nat.mod_eq_of_lt (by omega)
          have hmod_N : (j.val + 1) % N = j.val + 1 := Nat.mod_eq_of_lt hj1
          rw [hIdxEq Q_dom _ _ _ h_idx1 hmod_Qdom, h_next0, hts1_0,
              sub_zero, one_smul, zero_smul, add_zero]
          exact hIdxEq Q_base _ _ hj1 _ hmod_N.symm
        · have hj_last : j.val + 1 = N := by omega
          have hoff_M : off + m.val + 1 = Q_dom.length := by
            rw [hoff_next, hj_last]
            dsimp only [N]
            rw [← hDa_len, List.take_length]
            exact hQdom_len_sum.symm
          have h0_da : 0 < domAlphas.length := hDa_len ▸ hN_pos
          have hts0_pos : 0 < (domAlphas[0]'h0_da).length :=
            List.length_pos_of_ne_nil (hDa_wf _ (List.getElem_mem _)).1
          obtain ⟨h_idx00, h_00⟩ := hQdomElem ⟨0, hN_pos⟩ h0_da ⟨0, hts0_pos⟩
          dsimp only at h_idx00 h_00
          have hts0_0 : (domAlphas[0]'h0_da)[0]'hts0_pos = 0 :=
            (hDa_wf _ (List.getElem_mem _)).2.1 hts0_pos
          have hmod_Qdom : (off + m.val + 1) % Q_dom.length =
              ((domAlphas.take 0).map List.length).sum + 0 := by
            rw [hoff_M, Nat.mod_self]
            simp
          have hmod_N : (j.val + 1) % N = 0 := by rw [hj_last, Nat.mod_self]
          rw [hIdxEq Q_dom _ _ _ h_idx00 hmod_Qdom, h_00, hts0_0,
              sub_zero, one_smul, zero_smul, add_zero]
          exact hIdxEq Q_base _ _ hN_pos _ hmod_N.symm

    
    have hQdom_sub : polyEdgeSet2D Q_dom ⊆ (⋃ T ∈ domFan, triHull2D T) := by
      change polyEdgeSet2D ((List.finRange Q_base.length).flatMap block) ⊆ _
      rwa [hQdom_edges]
    have hFan_wRay_dom : ∀ x : ℝ × ℝ,
        (domFan.map (fun T => wRay [T.1, T.2.1, T.2.2] x)).sum = wRay Q_dom x := by
      intro x
      change _ = wRay ((List.finRange Q_base.length).flatMap block) x
      rw [hQdom_wRay x, hFan_wRay x]

    obtain ⟨domTris2D_ub, ψ_2d, hDT_ne, hDT_car_raw, hDT_det, hDT_disj,
      hCont_ψ_raw, hBij_ψ_raw, hAff_ψ, hEdge_ψ⟩ :=
      hOverlay.2.2.2 Q_dom (Q_hat u b) domFan (P_list u b)
        hPos_Qdom hQhat_simp hQdom_eq_Qhat hDomFan_ne hDomFan_det hDomFan_disj
        hQdom_sub hFan_wRay_dom hP_ne hP_det hP_disj hP_bdryEdge hP_intEdge

    let D_dom := dualStar2D qPos dTris u
    let P_car : Set (ℝ × ℝ) := ⋃ P ∈ P_list u b, triHull2D P
    let R_car : Set (Fin K₁.n → ℝ) := ⋃ r ∈ resFlags u b, flagTriHull r.2.2.2
    have hDT_car : (⋃ d ∈ domTris2D_ub, triHull2D d) = dualStar2D qPos dTris u :=
      hDT_car_raw.trans hDomFan_car
    have hCont_ψ : ContinuousOn ψ_2d D_dom := by dsimp only [D_dom]; rwa [← hDomFan_car]
    have hBij_ψ : Set.BijOn ψ_2d D_dom P_car := by dsimp only [D_dom]; rwa [← hDomFan_car]

    let Φ_lid2D_ub : ℝ × ℝ → (Fin K₁.n → ℝ) := fun p => Θ_inv u b (ψ_2d p)
    have hCont_Φ : ContinuousOn Φ_lid2D_ub D_dom := hCont_Θ.comp hCont_ψ hBij_ψ.mapsTo
    have hBij_Φ : Set.BijOn Φ_lid2D_ub D_dom R_car := hBij_Θ.comp hBij_ψ

    refine ⟨domTris2D_ub, Φ_lid2D_ub, hDT_ne, hDT_car, ?_, hDT_disj, hCont_Φ, hBij_Φ, ?_, ?_, ?_⟩
    · 
      intro d hd
      refine ⟨hDT_det d hd, ?_⟩
      apply hDomInt u hu d (hDT_det d hd)
      intro x hx
      rw [← hDT_car]
      exact Set.mem_iUnion₂.mpr ⟨d, hd, hx⟩
    · 
      intro d hd
      obtain ⟨⟨A_ψ, hEq_ψ⟩, ⟨P, hP_mem, hSub_ψ⟩⟩ := hAff_ψ d hd
      obtain ⟨⟨A_Θ, hEq_Θ⟩, ⟨r, hr_mem, hr_sub⟩⟩ := hAff_Θ P hP_mem
      refine ⟨⟨A_Θ.comp A_ψ, ?_⟩, ⟨r, hr_mem, ?_⟩⟩
      · intro p hp
        change Θ_inv u b (ψ_2d p) = A_Θ (A_ψ p)
        rw [hEq_Θ (hSub_ψ (Set.mem_image_of_mem _ hp)), hEq_ψ hp]
      · change (Θ_inv u b ∘ ψ_2d) '' (triHull2D d) ⊆ flagTriHull r.2.2.2
        rw [Set.image_comp]
        exact (Set.image_mono hSub_ψ).trans hr_sub
    · 
      intro seg hseg α hα
      obtain ⟨j_val, hj_rs, rfl⟩ := List.mem_iff_getElem.mp hseg
      have hjR : j_val < R := hj_rs
      have hjN : j_val < N := lt_of_lt_of_le hjR hR_le_Qb
      have hj_da : j_val < domAlphas.length := hDa_len ▸ hjN
      have hj_al : j_val < (alphas u b).length := lt_of_lt_of_le hjR hR_le_alpha
      have hj_fb : j_val < fullBdry.length := hAlpha_len ▸ hj_al
      have hDa_eq_Al : domAlphas[j_val]'hj_da = (alphas u b)[j_val]'hj_al := by
        have h1 : (domAlphas.take R)[j_val]'(by simp [Nat.min_eq_left (hDa_len ▸ hR_le_Qb), hjR]) =
            domAlphas[j_val]'hj_da := List.getElem_take
        have h2 : (((alphas u b).take R)[j_val]'(by simp [Nat.min_eq_left hR_le_alpha, hjR])) =
            (alphas u b)[j_val]'hj_al := List.getElem_take
        rw [← h1, ← h2]
        congr 1
      have hTake_j : domAlphas.take j_val = (alphas u b).take j_val := by
        have h1 : (domAlphas.take R).take j_val = domAlphas.take j_val := by
          rw [List.take_take, Nat.min_eq_left (le_of_lt hjR)]
        have h2 : ((alphas u b).take R).take j_val = (alphas u b).take j_val := by
          rw [List.take_take, Nat.min_eq_left (le_of_lt hjR)]
        rw [← h1, hTake_Da, h2]
      obtain ⟨m_al, β, hβ, hβ_comb⟩ :=
        hUnitSubdiv ((alphas u b)[j_val]'hj_al) (hAlpha_wf _ (List.getElem_mem _)) α hα
      let m_da : Fin (domAlphas[j_val]'hj_da).length := ⟨m_al.val, by rw [hDa_eq_Al]; exact m_al.isLt⟩
      obtain ⟨h_idx_dom, hQ_lo, hQ_hi⟩ := hFlatSeg ⟨j_val, hjN⟩ hj_da m_da
      obtain ⟨he1, he2⟩ := hQb_edge ⟨j_val, hjR⟩ hjN
      set t_lo : ℝ := ((alphas u b)[j_val]'hj_al)[m_al.val]'m_al.isLt
      set t_hi : ℝ := if hm : m_al.val + 1 < ((alphas u b)[j_val]'hj_al).length then
        ((alphas u b)[j_val]'hj_al)[m_al.val + 1]'hm else 1
      have ht_lo_da : (domAlphas[j_val]'hj_da)[m_da.val]'m_da.isLt = t_lo := by
        dsimp only [t_lo, m_da]; congr 1
      have ht_hi_da : (if hm : m_da.val + 1 < (domAlphas[j_val]'hj_da).length then
          (domAlphas[j_val]'hj_da)[m_da.val + 1]'hm else 1) = t_hi := by
        dsimp only [t_hi, m_da]
        by_cases hm_al : m_al.val + 1 < ((alphas u b)[j_val]'hj_al).length
        · have hm_da : m_al.val + 1 < (domAlphas[j_val]'hj_da).length := by rwa [hDa_eq_Al]
          simp only [hm_da, hm_al, ↓reduceDIte]
          congr 1
        · have hm_da : ¬ (m_al.val + 1 < (domAlphas[j_val]'hj_da).length) := by rwa [hDa_eq_Al]
          simp only [hm_da, hm_al, ↓reduceDIte]
      have hPt_eq : (1 - α) • (rs[j_val]'hj_rs).1 + α • (rs[j_val]'hj_rs).2.1 =
          (1 - β) • (Q_dom[(((domAlphas.take j_val).map List.length).sum) + m_da.val]'h_idx_dom) +
          β • (Q_dom[((((domAlphas.take j_val).map List.length).sum) + m_da.val + 1) % Q_dom.length]'(
            Nat.mod_lt _ (Nat.zero_lt_of_lt h_idx_dom))) := by
        rw [hQ_lo, hQ_hi, ht_lo_da, ht_hi_da, he1, he2]
        have hα_eq : α = (1 - β) * t_lo + β * t_hi := hβ_comb.symm
        rw [hα_eq]
        module
      let idx := (((alphas u b).take j_val).map List.length).sum + m_al.val
      have hidx_eq : ((domAlphas.take j_val).map List.length).sum + m_da.val = idx := by
        dsimp only [idx, m_da]; rw [hTake_j]
      have hidx_dom : idx < Q_dom.length := hidx_eq ▸ h_idx_dom
      have hidx_hat : idx < (Q_hat u b).length := hQdom_eq_Qhat ▸ hidx_dom
      have hnext_hat : (idx + 1) % Q_dom.length < (Q_hat u b).length :=
        hQdom_eq_Qhat ▸ Nat.mod_lt _ (Nat.zero_lt_of_lt hidx_dom)
      have hPt_idx : (1 - α) • (rs[j_val]'hj_rs).1 + α • (rs[j_val]'hj_rs).2.1 =
          (1 - β) • (Q_dom[idx]'hidx_dom) +
          β • (Q_dom[(idx + 1) % Q_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hidx_dom))) := by
        simpa only [hidx_eq] using hPt_eq
      have hj_fb_raw : j_val < ((rimSegs u b).map (fun s => (s.2.2.1, s.2.2.2)) ++ bdryChain u b).length :=
        hj_fb
      have hfb_j : ((rimSegs u b).map (fun s => (s.2.2.1, s.2.2.2)) ++ bdryChain u b)[j_val]'hj_fb_raw =
          (((rimSegs u b)[j_val]'hj_rs).2.2.1, ((rimSegs u b)[j_val]'hj_rs).2.2.2) := by
        rw [List.getElem_append_left (by simp [hj_rs]), List.getElem_map]
      dsimp only at hβ_comb
      change Θ_inv u b (ψ_2d ((1 - α) • (rs[j_val]'hj_rs).1 + α • (rs[j_val]'hj_rs).2.1)) = _
      rw [hPt_idx, hEdge_ψ ⟨idx, hidx_dom⟩ hidx_hat hnext_hat β hβ]
      dsimp only
      have hmod_eq : (idx + 1) % Q_dom.length = (idx + 1) % (Q_hat u b).length := by
        rw [hQdom_eq_Qhat]
      rw [hIdxEq (Q_hat u b) _ _ hnext_hat (Nat.mod_lt _ (Nat.zero_lt_of_lt hidx_hat)) hmod_eq]
      have hΘ_eval := hEdge_Θ ⟨j_val, hj_fb_raw⟩ hj_al m_al hidx_hat β hβ
      dsimp only [idx, rs]
      dsimp only at hΘ_eval
      rw [hΘ_eval, hfb_j]
      dsimp only
      rw [hβ_comb]
    · 
      intro p hp
      have hΦp_R : Φ_lid2D_ub p ∈ R_car := hBij_Φ.mapsTo hp
      rw [hBdryProper (Φ_lid2D_ub p) hΦp_R]
      rcases lt_or_eq_of_le hMaxLe1 with hMaxLt | hMaxEq
      · 
        rw [hBdryNil hMaxLt]
        have hlt : max (|p.1|) (|p.2|) < 1 := hLt1_perim hMaxLt p hp
        simp [ne_of_lt hlt]
      · 
        obtain ⟨hzs2, hArcIff⟩ := hEq1_arc hMaxEq
        obtain ⟨_, _, hRimPts⟩ := hRimEq1 hMaxEq hR_pos
        obtain ⟨hp_first_eq, hp_last_eq, _, _, _, _⟩ := hRimPts hzs2
        let p_first := (rs[0]'hR_pos).1
        let p_last := (rs[R - 1]'(Nat.sub_lt hR_pos Nat.zero_lt_one)).2.1
        let S_dom : Set (ℝ × ℝ) := segment ℝ p_last (qPos u) ∪ segment ℝ (qPos u) p_first
        let S_tar : Set (Fin K₁.n → ℝ) :=
          {z | ∃ e ∈ bdryChain u b, z ∈ segment ℝ (simpBarycenter K₁.n e.1) (simpBarycenter K₁.n e.2)}
        have hArc_p : max (|p.1|) (|p.2|) = 1 ↔ p ∈ S_dom := by
          dsimp only [S_dom, p_first, p_last]
          rw [hp_first_eq, hp_last_eq]
          exact hArcIff p hp
        rw [hArc_p]
        change Φ_lid2D_ub p ∈ S_tar ↔ p ∈ S_dom
        obtain ⟨N_rem, hN_rem1, hQb_eq, hDa_eq⟩ := hMax1_shape hMaxEq
        have hSdom_sub : S_dom ⊆ D_dom := by
          rintro q (hq_l | hq_f)
          · dsimp only [D_dom]
            rw [← hDomFan_car]
            let segL := rs[R - 1]'(Nat.sub_lt hR_pos Nat.zero_lt_one)
            refine Set.mem_iUnion₂.mpr ⟨(qPos u, segL.1, segL.2.1),
              List.mem_map.mpr ⟨segL, List.getElem_mem _, rfl⟩, ?_⟩
            exact (convex_convexHull ℝ _).segment_subset
              (subset_convexHull ℝ _ (by dsimp only [p_last, segL]; simp))
              (subset_convexHull ℝ _ (by simp)) hq_l
          · dsimp only [D_dom]
            rw [← hDomFan_car]
            let seg0 := rs[0]'hR_pos
            refine Set.mem_iUnion₂.mpr ⟨(qPos u, seg0.1, seg0.2.1),
              List.mem_map.mpr ⟨seg0, List.getElem_mem _, rfl⟩, ?_⟩
            exact (convex_convexHull ℝ _).segment_subset
              (subset_convexHull ℝ _ (by simp))
              (subset_convexHull ℝ _ (by dsimp only [p_first, seg0]; simp)) hq_f
        let R_off := (((alphas u b).take R).map List.length).sum
        have hQb_len2 : N = R + 2 := by dsimp only [N]; rw [hQb_eq]; simp [R]
        have hQb_R : ∀ h0 : R < N, Q_base[R]'h0 = p_last := by
          intro h0; simp only [hQb_eq]
          rw [List.getElem_append_right (by simp [R])]; simp [R, p_last]
        have hQb_R1 : ∀ h1 : R + 1 < N, Q_base[R + 1]'h1 = qPos u := by
          intro h1; simp only [hQb_eq]
          rw [List.getElem_append_right (by simp [R])]
          have hs : R + 1 - (rs.map (fun s => s.1)).length = 1 := by simp [R]
          simp only [hs]; rfl
        have hQb_0 : ∀ h0 : 0 < N, Q_base[0]'h0 = p_first := by
          intro h0; exact (hQb_edge ⟨0, hR_pos⟩ h0).1
        
        have hIdxToTar : ∀ (idx : ℕ) (hidx : idx < Q_dom.length), R_off ≤ idx →
            ∀ β ∈ Set.Icc (0 : ℝ) 1,
              Φ_lid2D_ub ((1 - β) • (Q_dom[idx]'hidx) +
                β • (Q_dom[(idx + 1) % Q_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)))) ∈ S_tar := by
          intro idx hidx hge β hβ
          have hSplitSum : ((alphas u b).map List.length).sum =
              R_off + (((alphas u b).drop R).map List.length).sum := by
            conv_lhs => rw [← List.take_append_drop R (alphas u b)]
            rw [List.map_append, List.sum_append]
          have hk_lt : idx - R_off < (((alphas u b).drop R).map List.length).sum := by
            have hM : idx < ((alphas u b).map List.length).sum := by
              rwa [← hQhat_len, ← hQdom_eq_Qhat]
            omega
          obtain ⟨r, hr_drop, mb_drop, hsum_r⟩ := hFindBlock ((alphas u b).drop R) (idx - R_off) hk_lt
          have hr_bc : r < (bdryChain u b).length := by
            rw [List.length_drop, hAlpha_len] at hr_drop
            simp only [List.length_append, List.length_map] at hr_drop
            dsimp only [R, rs] at hr_drop
            omega
          have hj_al : R + r < (alphas u b).length := by
            rw [List.length_drop] at hr_drop; omega
          have hj_fb : R + r < ((rimSegs u b).map (fun s => (s.2.2.1, s.2.2.2)) ++ bdryChain u b).length :=
            hAlpha_len ▸ hj_al
          have hAl_Rr : ((alphas u b).drop R)[r]'hr_drop = (alphas u b)[R + r]'hj_al :=
            List.getElem_drop
          let mb : Fin ((alphas u b)[R + r]'hj_al).length :=
            ⟨mb_drop.val, by rw [← hAl_Rr]; exact mb_drop.isLt⟩
          have hoff_Rr : (((alphas u b).take (R + r)).map List.length).sum + mb.val = idx := by
            rw [List.take_add, List.map_append, List.sum_append]
            dsimp only [mb, R_off] at hsum_r ⊢
            omega
          have hidx_hat : idx < (Q_hat u b).length := hQdom_eq_Qhat ▸ hidx
          have hfb_Rr : ((rimSegs u b).map (fun s => (s.2.2.1, s.2.2.2)) ++ bdryChain u b)[R + r]'hj_fb =
              (bdryChain u b)[r]'hr_bc := by
            rw [List.getElem_append_right (by simp [R, rs])]
            congr 1; simp [R, rs]
          change Θ_inv u b (ψ_2d _) ∈ S_tar
          rw [hEdge_ψ ⟨idx, hidx⟩ hidx_hat
            (hQdom_eq_Qhat ▸ Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)) β hβ]
          have hmod_eq : (idx + 1) % Q_dom.length = (idx + 1) % (Q_hat u b).length := by
            rw [hQdom_eq_Qhat]
          have hΘ_ev := hEdge_Θ ⟨R + r, hj_fb⟩ hj_al mb (hoff_Rr.symm ▸ hidx_hat) β hβ
          dsimp only at hΘ_ev
          simp only [hoff_Rr, ← hmod_eq] at hΘ_ev
          rw [hΘ_ev, hfb_Rr]
          let ts_r := (alphas u b)[R + r]'hj_al
          let t_lo := ts_r[mb.val]'mb.isLt
          let t_hi := if hm : mb.val + 1 < ts_r.length then ts_r[mb.val + 1]'hm else 1
          have ht_lo_in := (hAlpha_wf ts_r (List.getElem_mem _)).2.2.2 t_lo (List.getElem_mem _)
          have ht_hi_in : 0 ≤ t_hi ∧ t_hi ≤ 1 := by
            dsimp only [t_hi]
            split_ifs with hm
            · have h := (hAlpha_wf ts_r (List.getElem_mem hj_al)).2.2.2 (ts_r[mb.val + 1]'hm) (List.getElem_mem hm)
              exact ⟨h.1, le_of_lt h.2⟩
            · exact ⟨zero_le_one, le_rfl⟩
          let α_c := (1 - β) * t_lo + β * t_hi
          have hα_nn : 0 ≤ α_c := by dsimp [α_c]; nlinarith [hβ.1, hβ.2, ht_lo_in.1, ht_hi_in.1]
          have hα_le1 : α_c ≤ 1 := by dsimp [α_c]; nlinarith [hβ.1, hβ.2, ht_lo_in.2, ht_hi_in.2]
          exact ⟨(bdryChain u b)[r]'hr_bc, List.getElem_mem _,
            ⟨1 - α_c, α_c, by linarith, hα_nn, by ring, rfl⟩⟩

        
        let ts_last : List ℝ := (List.range N_rem).map (fun m : ℕ => (m : ℝ) / (N_rem : ℝ))
        have hR_lt_N : R < N := by omega
        have hR1_lt_N : R + 1 < N := by omega
        have hR_da : R < domAlphas.length := hDa_len ▸ hR_lt_N
        have hR1_da : R + 1 < domAlphas.length := hDa_len ▸ hR1_lt_N
        have hDa_R : domAlphas[R]'hR_da = [(0 : ℝ)] := by
          simp only [hDa_eq]
          rw [List.getElem_append_right (by simp [Nat.min_eq_left hR_le_alpha])]
          have hs0 : R - ((alphas u b).take R).length = 0 := by simp [Nat.min_eq_left hR_le_alpha]
          simp only [hs0]; rfl
        have hDa_R1 : domAlphas[R + 1]'hR1_da = ts_last := by
          simp only [hDa_eq]
          rw [List.getElem_append_right (by simp [Nat.min_eq_left hR_le_alpha])]
          have hs1 : R + 1 - ((alphas u b).take R).length = 1 := by
            simp [Nat.min_eq_left hR_le_alpha]
          simp only [hs1]; rfl
        have hOff_R : ((domAlphas.take R).map List.length).sum = R_off := by
          rw [hTake_Da]
        have hOff_R1 : ((domAlphas.take (R + 1)).map List.length).sum = R_off + 1 := by
          rw [List.take_add_one, List.getElem?_eq_getElem hR_da, Option.toList_some,
            List.map_append, List.sum_append, hOff_R, hDa_R]
          simp

        have hSeg_Roff : ∃ h_idx0 : R_off < Q_dom.length,
            Q_dom[R_off]'h_idx0 = p_last ∧
            Q_dom[(R_off + 1) % Q_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h_idx0)) = qPos u := by
          have hm0_lt : 0 < (domAlphas[R]'hR_da).length := by rw [hDa_R]; simp
          obtain ⟨h_raw, hlo_raw, hhi_raw⟩ := hFlatSeg ⟨R, hR_lt_N⟩ hR_da ⟨0, hm0_lt⟩
          dsimp only at h_raw hlo_raw hhi_raw
          have h_idx0 : R_off < Q_dom.length := by rwa [hOff_R, Nat.add_zero] at h_raw
          have hmodR : (R + 1) % N = R + 1 := by rw [hQb_len2]; exact Nat.mod_eq_of_lt (by omega)
          have ht0 : (domAlphas[R]'hR_da)[0]'hm0_lt = 0 := by simp [hDa_R]
          have ht1 : (if hm : 0 + 1 < (domAlphas[R]'hR_da).length then
              (domAlphas[R]'hR_da)[0 + 1]'hm else 1) = 1 := by
            split_ifs with hm
            · exfalso; rw [hDa_R] at hm; simp at hm
            · rfl
          refine ⟨h_idx0, ?_, ?_⟩
          · rw [hIdxEq Q_dom R_off _ h_idx0 h_raw (by rw [hOff_R, Nat.add_zero]),
                hlo_raw, ht0, hQb_R hR_lt_N, sub_zero, one_smul, zero_smul, add_zero]
          · have hmod_eq0 : (R_off + 1) % Q_dom.length =
                (((domAlphas.take R).map List.length).sum + 0 + 1) % Q_dom.length := by
              rw [hOff_R, Nat.add_zero]
            rw [hIdxEq Q_dom _ _ _ (Nat.mod_lt _ (Nat.zero_lt_of_lt h_raw)) hmod_eq0,
                hhi_raw, ht1, sub_self, zero_smul, one_smul, zero_add,
                hIdxEq Q_base _ (R + 1) _ hR1_lt_N hmodR, hQb_R1 hR1_lt_N]

        have hSeg_R1 : ∀ m : Fin ts_last.length,
            let t_lo := ts_last[m.val]'m.isLt
            let t_hi := if hm : m.val + 1 < ts_last.length then ts_last[m.val + 1]'hm else 1
            ∃ h_idxm : R_off + 1 + m.val < Q_dom.length,
              Q_dom[R_off + 1 + m.val]'h_idxm = (1 - t_lo) • qPos u + t_lo • p_first ∧
              Q_dom[(R_off + 1 + m.val + 1) % Q_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h_idxm)) =
                (1 - t_hi) • qPos u + t_hi • p_first := by
          intro m
          let m' : Fin (domAlphas[R + 1]'hR1_da).length := ⟨m.val, by rw [hDa_R1]; exact m.isLt⟩
          obtain ⟨h_raw, hlo_raw, hhi_raw⟩ := hFlatSeg ⟨R + 1, hR1_lt_N⟩ hR1_da m'
          dsimp only [m'] at h_raw hlo_raw hhi_raw
          have h_idxm : R_off + 1 + m.val < Q_dom.length := by rwa [hOff_R1] at h_raw
          have hmodR1 : (R + 1 + 1) % N = 0 := by
            rw [hQb_len2, show R + 1 + 1 = R + 2 by ring, Nat.mod_self]
          have hb_eq : Q_base[(R + 1 + 1) % N]'(Nat.mod_lt _ hN_pos) = p_first := by
            simpa only [hmodR1] using hQb_0 hN_pos
          have ht_lo_eq : (domAlphas[R + 1]'hR1_da)[m.val]'(by rw [hDa_R1]; exact m.isLt) =
              ts_last[m.val]'m.isLt := by
            congr 1
          have ht_hi_eq : (if hm : m.val + 1 < (domAlphas[R + 1]'hR1_da).length then
              (domAlphas[R + 1]'hR1_da)[m.val + 1]'hm else 1) =
              (if hm : m.val + 1 < ts_last.length then ts_last[m.val + 1]'hm else 1) := by
            by_cases hm_ts : m.val + 1 < ts_last.length
            · have hm_da : m.val + 1 < (domAlphas[R + 1]'hR1_da).length := by rwa [hDa_R1]
              simp only [hm_da, hm_ts, ↓reduceDIte]
              congr 1
            · have hm_da : ¬ (m.val + 1 < (domAlphas[R + 1]'hR1_da).length) := by rwa [hDa_R1]
              simp only [hm_da, hm_ts, ↓reduceDIte]
          refine ⟨h_idxm, ?_, ?_⟩
          · rw [ht_lo_eq, hQb_R1 hR1_lt_N, hb_eq] at hlo_raw
            simpa only [hOff_R1] using hlo_raw
          · rw [ht_hi_eq, hQb_R1 hR1_lt_N, hb_eq] at hhi_raw
            simpa only [hOff_R1] using hhi_raw

        
        have hFwd : ∀ q ∈ S_dom, Φ_lid2D_ub q ∈ S_tar := by
          rintro q (⟨a, c, ha, hc, hac, rfl⟩ | ⟨a, c, ha, hc, hac, rfl⟩)
          · obtain ⟨h_idx0, hQ0, hQ1⟩ := hSeg_Roff
            have hc_mem : c ∈ Set.Icc (0 : ℝ) 1 := ⟨hc, by linarith⟩
            have hq_eq : a • p_last + c • qPos u =
                (1 - c) • (Q_dom[R_off]'h_idx0) +
                c • (Q_dom[(R_off + 1) % Q_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h_idx0))) := by
              rw [hQ0, hQ1, show a = 1 - c by linarith]
            rw [hq_eq]
            exact hIdxToTar R_off h_idx0 le_rfl c hc_mem
          · have hc_mem : c ∈ Set.Icc (0 : ℝ) 1 := ⟨hc, by linarith⟩
            have hts_last_wf := hDa_wf ts_last (by simp [hDa_eq, ts_last])
            obtain ⟨m, β, hβ, hβ_comb⟩ := hUnitSubdiv ts_last hts_last_wf c hc_mem
            obtain ⟨h_idxm, hQm0, hQm1⟩ := hSeg_R1 m
            set t_lo_m : ℝ := ts_last[m.val]'m.isLt
            set t_hi_m : ℝ := if hm : m.val + 1 < ts_last.length then ts_last[m.val + 1]'hm else 1
            have hc_eq : c = (1 - β) * t_lo_m + β * t_hi_m := hβ_comb.symm
            have ha_eq : a = 1 - c := by linarith
            have hq_eq : a • qPos u + c • p_first =
                (1 - β) • (Q_dom[R_off + 1 + m.val]'h_idxm) +
                β • (Q_dom[(R_off + 1 + m.val + 1) % Q_dom.length]'(
                  Nat.mod_lt _ (Nat.zero_lt_of_lt h_idxm))) := by
              rw [hQm0, hQm1, ha_eq, hc_eq]
              dsimp only [t_lo_m, t_hi_m]
              module
            rw [hq_eq]
            exact hIdxToTar (R_off + 1 + m.val) h_idxm (by omega) β hβ

        
        have hBwd : ∀ z ∈ S_tar, ∃ q ∈ S_dom, Φ_lid2D_ub q = z := by
          rintro z ⟨e, he_bc, ⟨a, α, ha, hα0, haα, rfl⟩⟩
          obtain ⟨r, hr_bc, rfl⟩ := List.mem_iff_getElem.mp he_bc
          have hα_mem : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα0, by linarith⟩
          have hj_fb : R + r < ((rimSegs u b).map (fun s => (s.2.2.1, s.2.2.2)) ++ bdryChain u b).length := by
            simp [R, rs, hr_bc]
          have hj_al : R + r < (alphas u b).length := hAlpha_len.symm ▸ hj_fb
          obtain ⟨mb, β, hβ, hβ_comb⟩ :=
            hUnitSubdiv ((alphas u b)[R + r]'hj_al) (hAlpha_wf _ (List.getElem_mem _)) α hα_mem
          let idx := (((alphas u b).take (R + r)).map List.length).sum + mb.val
          have hge_Roff : R_off ≤ idx := by
            dsimp only [idx, R_off]
            rw [List.take_add, List.map_append, List.sum_append]
            omega
          have hidx_hat : idx < (Q_hat u b).length := by
            rw [hQhat_len]
            have hSplitAl : (alphas u b) =
                (alphas u b).take (R + r) ++ ((alphas u b)[R + r]'hj_al) :: (alphas u b).drop (R + r + 1) := by
              conv_lhs => rw [← List.take_append_drop (R + r) (alphas u b)]
              rw [List.drop_eq_getElem_cons hj_al]
            conv_rhs => rw [hSplitAl]
            rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
            dsimp only [idx]
            omega
          have hidx_dom : idx < Q_dom.length := hQdom_eq_Qhat.symm ▸ hidx_hat
          have hnext_hat : (idx + 1) % Q_dom.length < (Q_hat u b).length :=
            hQdom_eq_Qhat ▸ Nat.mod_lt _ (Nat.zero_lt_of_lt hidx_dom)
          let q := (1 - β) • (Q_dom[idx]'hidx_dom) +
            β • (Q_dom[(idx + 1) % Q_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hidx_dom)))
          have hq_Sdom : q ∈ S_dom := by
            by_cases hEqOff : idx = R_off
            · obtain ⟨_, hQ0, hQ1⟩ := hSeg_Roff
              left
              have hq0_eq : Q_dom[idx]'hidx_dom = p_last := by simpa only [hEqOff] using hQ0
              have hq1_eq : Q_dom[(idx + 1) % Q_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hidx_dom)) =
                  qPos u := by simpa only [hEqOff] using hQ1
              dsimp only [q]
              rw [hq0_eq, hq1_eq]
              exact ⟨1 - β, β, by linarith [hβ.2], hβ.1, by ring, rfl⟩
            · right
              have hm_lt : idx - (R_off + 1) < ts_last.length := by
                have hTot : Q_dom.length = R_off + 1 + ts_last.length := by
                  change ((List.finRange Q_base.length).flatMap block).length = _
                  rw [hQdom_len_sum, hDa_eq]
                  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
                    List.sum_cons, List.sum_nil, List.length_singleton]
                  dsimp only [R_off, ts_last]
                  omega
                omega
              let m : Fin ts_last.length := ⟨idx - (R_off + 1), hm_lt⟩
              obtain ⟨_, hQm0, hQm1⟩ := hSeg_R1 m
              have hidx_m : R_off + 1 + m.val = idx := by dsimp [m]; omega
              have hts_last_wf := hDa_wf ts_last (by simp [hDa_eq, ts_last])
              let t_lo_m := ts_last[m.val]'m.isLt
              let t_hi_m := if hm : m.val + 1 < ts_last.length then ts_last[m.val + 1]'hm else 1
              have ht_lo_in := hts_last_wf.2.2.2 t_lo_m (List.getElem_mem _)
              have ht_hi_in : 0 ≤ t_hi_m ∧ t_hi_m ≤ 1 := by
                dsimp only [t_hi_m]
                split_ifs with hm
                · have h := hts_last_wf.2.2.2 (ts_last[m.val + 1]'hm) (List.getElem_mem hm)
                  exact ⟨h.1, le_of_lt h.2⟩
                · exact ⟨zero_le_one, le_rfl⟩
              have hend0 : Q_dom[idx]'hidx_dom ∈ segment ℝ (qPos u) p_first := by
                have heq : Q_dom[idx]'hidx_dom = (1 - t_lo_m) • qPos u + t_lo_m • p_first := by
                  simpa only [hidx_m] using hQm0
                rw [heq]
                exact ⟨1 - t_lo_m, t_lo_m, by linarith [ht_lo_in.2], ht_lo_in.1, by ring, rfl⟩
              have hend1 : Q_dom[(idx + 1) % Q_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hidx_dom)) ∈
                  segment ℝ (qPos u) p_first := by
                have heq : Q_dom[(idx + 1) % Q_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hidx_dom)) =
                    (1 - t_hi_m) • qPos u + t_hi_m • p_first := by
                  simpa only [hidx_m] using hQm1
                rw [heq]
                exact ⟨1 - t_hi_m, t_hi_m, by linarith [ht_hi_in.2], ht_hi_in.1, by ring, rfl⟩
              exact (convex_segment (qPos u) p_first) hend0 hend1 (by linarith [hβ.2]) hβ.1 (by ring)
          refine ⟨q, hq_Sdom, ?_⟩
          have hfb_Rr : ((rimSegs u b).map (fun s => (s.2.2.1, s.2.2.2)) ++ bdryChain u b)[R + r]'hj_fb =
              (bdryChain u b)[r]'hr_bc := by
            rw [List.getElem_append_right (by simp [R, rs])]
            congr 1; simp [R, rs]
          dsimp only at hβ_comb
          change Θ_inv u b (ψ_2d q) = _
          dsimp only [q]
          rw [hEdge_ψ ⟨idx, hidx_dom⟩ hidx_hat hnext_hat β hβ]
          dsimp only
          have hmod_eq : (idx + 1) % Q_dom.length = (idx + 1) % (Q_hat u b).length := by
            rw [hQdom_eq_Qhat]
          rw [hIdxEq (Q_hat u b) _ _ hnext_hat (Nat.mod_lt _ (Nat.zero_lt_of_lt hidx_hat)) hmod_eq]
          have hΘ_ev := hEdge_Θ ⟨R + r, hj_fb⟩ hj_al mb hidx_hat β hβ
          dsimp only [idx]
          dsimp only at hΘ_ev
          rw [hΘ_ev, hfb_Rr, hβ_comb, show a = 1 - α by linarith]

        constructor
        · intro hΦp
          obtain ⟨q, hq_Sdom, hΦq⟩ := hBwd (Φ_lid2D_ub p) hΦp
          have hpq : p = q := hBij_Φ.injOn hp (hSdom_sub hq_Sdom) hΦq.symm
          rwa [hpq]
        · exact hFwd p

  
  let domTris2D : Fin K₁.n → Bool → List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    fun u b => if hu : u ∈ DVerts then Classical.choose (hPerUB u hu b) else []
  let Φ_lid2D : Fin K₁.n → Bool → (ℝ × ℝ) → (Fin K₁.n → ℝ) :=
    fun u b => if hu : u ∈ DVerts then
      Classical.choose (Classical.choose_spec (hPerUB u hu b)) else 0
  refine ⟨domTris2D, Φ_lid2D, ?_⟩
  intro u hu b
  dsimp only [domTris2D, Φ_lid2D]
  simp only [hu, ↓reduceDIte]
  exact Classical.choose_spec (Classical.choose_spec (hPerUB u hu b))

