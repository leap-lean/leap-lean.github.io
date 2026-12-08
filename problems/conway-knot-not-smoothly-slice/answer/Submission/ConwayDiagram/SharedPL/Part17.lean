import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part16

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem single_half_slab_wedge_cuts_and_velocities : ∀ (C₁ C₂ C₂_rim : List (ℝ × ℝ)) (ε₀ σ_side : ℝ) (Φ₂₁ : R3 → R3)
      (C₂_sub : List (ℝ × ℝ)) (T₀ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (isPos : Bool) (tets : List Tet3)
      (mainApex : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → R3)
      (edgeFan :
        ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) →
        ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) →
        (ℝ × ℝ) → (ℝ × ℝ) → List R3)
      (d_rim h_touch h_rim : ℝ) (M₀ : ℕ)
      (idx_base : Fin M₀ → Fin C₂_sub.length)
      (first_ring last_ring : Fin C₂_sub.length → Fin M₀)
      (u_base v_out : Fin M₀ → ℝ × ℝ)
      (Δ_ring : Fin M₀ → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))
      (W₁ : List (ℝ × ℝ)) (δ₀ : ℝ),
      jordanDisk2D C₂_rim ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} →
      jordanDisk2D C₂ ⊆ jordanInt2D C₂_rim →
      0 < ε₀ →
      (σ_side = 1 ∨ σ_side = -1) →
      (let B_col2 : Set (ℝ × ℝ) := jordanDisk2D C₂_rim \ jordanInt2D C₂
       let W_col2 : Set R3 := {x : R3 | (x 0, x 1) ∈ B_col2 ∧ |x 2| ≤ ε₀}
       Set.InjOn Φ₂₁ W_col2 →
       (∀ p ∈ polyEdgeSet2D C₂, (Φ₂₁ (mkCubePt p 0)) 2 = 0) →
       CollarBaseTriSpec C₂ C₂_rim Φ₂₁ C₂_sub T₀ →
       CollarHalfSlabMeshSpec C₂ C₂_rim ε₀ Φ₂₁ T₀ isPos tets mainApex edgeFan →
       CollarTouchingRingSpec C₁ C₂ C₂_rim σ_side Φ₂₁ C₂_sub T₀
         d_rim h_touch h_rim M₀ idx_base first_ring last_ring u_base v_out Δ_ring W₁ →
       δ₀ ∈ Set.Ioo (0 : ℝ) (min (h_touch / 4) (h_rim / 4)) →
       (let K₀ : List (ℝ × ℝ) := List.ofFn (fun k : Fin M₀ =>
          let hv := σ_side * (Φ₂₁ (mkCubePt (v_out k) 0)) 2
          (1 - δ₀ / hv) • u_base k + (δ₀ / hv) • v_out k)
        let Γ₀ : List (ℝ × ℝ) := List.ofFn (fun k : Fin M₀ =>
          let hv := σ_side * (Φ₂₁ (mkCubePt (v_out k) 0)) 2
          let qk := (1 - δ₀ / hv) • u_base k + (δ₀ / hv) • v_out k
          ((Φ₂₁ (mkCubePt qk 0)) 0, (Φ₂₁ (mkCubePt qk 0)) 1))
        ∃ (ε_half B_near : ℝ)
          (M_s : ℕ) (owner : Fin M_s → Fin K₀.length)
          (firstIdx lastIdx : Fin K₀.length → Fin M_s)
          (Q_half G_half : ℝ → ℝ → Fin M_s → ℝ × ℝ)
          (vDom_half vTgt_half : ℝ → Fin M_s → ℝ × ℝ)
          (ν_half : ℝ → Fin K₀.length → ℝ),
          HalfSlabWedgeSliceSpec C₂ C₂_rim ε₀ σ_side Φ₂₁ h_touch h_rim M₀ u_base v_out δ₀
            isPos ε_half B_near K₀ Γ₀ M_s owner firstIdx lastIdx
            Q_half G_half vDom_half vTgt_half ν_half)) :=
by
  have h_s3 : ShwTet3MinFaceProp ∧
      ∀ (L : ℕ) (fans : Fin L → List R3),
        0 < L → (∀ k : Fin L, 1 ≤ (fans k).length) →
        ∃ (M_s : ℕ) (owner : Fin M_s → Fin L)
          (firstIdx lastIdx : Fin L → Fin M_s) (W_top : Fin M_s → R3),
          L ≤ M_s ∧
          IsContigBlockIdx L M_s owner firstIdx lastIdx ∧
          (∀ k : Fin L,
            (lastIdx k).val - (firstIdx k).val + 1 = (fans k).length ∧
            ∀ (j : ℕ) (hj : j < (fans k).length),
              ∃ m : Fin M_s, m.val = (firstIdx k).val + j ∧ owner m = k ∧
                W_top m = (fans k)[j]'hj) ∧
          (∀ m : Fin M_s,
            let k := owner m
            ∃ (j : ℕ) (hj : j < (fans k).length),
              m.val = (firstIdx k).val + j ∧ W_top m = (fans k)[j]'hj) := by
    constructor
    · intro T hDet
      have hDet_ne : tetDet T ≠ 0 := ne_of_gt hDet
      have hInner3 : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
        intro u v
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        change v 0 * u 0 + v 1 * u 1 + v 2 * u 2 = _
        ring
      have hCross0 : ∀ u v : R3, (crossR3 u v) 0 = u 1 * v 2 - u 2 * v 1 := fun _ _ => rfl
      have hCross1 : ∀ u v : R3, (crossR3 u v) 1 = u 2 * v 0 - u 0 * v 2 := fun _ _ => rfl
      have hCross2 : ∀ u v : R3, (crossR3 u v) 2 = u 0 * v 1 - u 1 * v 0 := fun _ _ => rfl
      have hSub_apply : ∀ u v : R3, ∀ i : Fin 3, (u - v) i = u i - v i := fun _ _ _ => rfl
      have hN1_1 : inner ℝ (tetNormal1 T) (T.2.1 - T.1) = tetDet T := by
        unfold tetNormal1 tetDet det3Vec
        rw [hInner3, hCross0, hCross1, hCross2]
        simp only [hSub_apply]; ring
      have hN1_2 : inner ℝ (tetNormal1 T) (T.2.2.1 - T.1) = 0 := by
        unfold tetNormal1
        rw [hInner3, hCross0, hCross1, hCross2]
        simp only [hSub_apply]; ring
      have hN1_3 : inner ℝ (tetNormal1 T) (T.2.2.2 - T.1) = 0 := by
        unfold tetNormal1
        rw [hInner3, hCross0, hCross1, hCross2]
        simp only [hSub_apply]; ring
      have hN2_1 : inner ℝ (tetNormal2 T) (T.2.1 - T.1) = 0 := by
        unfold tetNormal2
        rw [hInner3, hCross0, hCross1, hCross2]
        simp only [hSub_apply]; ring
      have hN2_2 : inner ℝ (tetNormal2 T) (T.2.2.1 - T.1) = tetDet T := by
        unfold tetNormal2 tetDet det3Vec
        rw [hInner3, hCross0, hCross1, hCross2]
        simp only [hSub_apply]; ring
      have hN2_3 : inner ℝ (tetNormal2 T) (T.2.2.2 - T.1) = 0 := by
        unfold tetNormal2
        rw [hInner3, hCross0, hCross1, hCross2]
        simp only [hSub_apply]; ring
      have hN3_1 : inner ℝ (tetNormal3 T) (T.2.1 - T.1) = 0 := by
        unfold tetNormal3
        rw [hInner3, hCross0, hCross1, hCross2]
        simp only [hSub_apply]; ring
      have hN3_2 : inner ℝ (tetNormal3 T) (T.2.2.1 - T.1) = 0 := by
        unfold tetNormal3
        rw [hInner3, hCross0, hCross1, hCross2]
        simp only [hSub_apply]; ring
      have hN3_3 : inner ℝ (tetNormal3 T) (T.2.2.2 - T.1) = tetDet T := by
        unfold tetNormal3 tetDet det3Vec
        rw [hInner3, hCross0, hCross1, hCross2]
        simp only [hSub_apply]; ring

      have hBary_all : ∀ x : R3,
          tetBary0 T x + tetBary1 T x + tetBary2 T x + tetBary3 T x = 1 ∧
          tetBary0 T x • T.1 + tetBary1 T x • T.2.1 +
            tetBary2 T x • T.2.2.1 + tetBary3 T x • T.2.2.2 = x ∧
          (x ∈ polyCellSet (tetCell T) ↔
            0 ≤ tetBary0 T x ∧ 0 ≤ tetBary1 T x ∧ 0 ≤ tetBary2 T x ∧ 0 ≤ tetBary3 T x) := by
        intro x
        have hSum1 : tetBary0 T x + tetBary1 T x + tetBary2 T x + tetBary3 T x = 1 := by
          unfold tetBary0; ring
        have hRecon : tetBary0 T x • T.1 + tetBary1 T x • T.2.1 +
            tetBary2 T x • T.2.2.1 + tetBary3 T x • T.2.2.2 = x := by
          have hCramer : ∀ i : Fin 3,
              inner ℝ (tetNormal1 T) (x - T.1) * (T.2.1 i - T.1 i) +
              inner ℝ (tetNormal2 T) (x - T.1) * (T.2.2.1 i - T.1 i) +
              inner ℝ (tetNormal3 T) (x - T.1) * (T.2.2.2 i - T.1 i) =
              tetDet T * (x i - T.1 i) := by
            intro i
            unfold tetNormal1 tetNormal2 tetNormal3 tetDet det3Vec
            rw [hInner3, hInner3, hInner3]
            simp only [hCross0, hCross1, hCross2, hSub_apply]
            fin_cases i <;> dsimp <;> ring
          ext i
          change tetBary0 T x * T.1 i + tetBary1 T x * T.2.1 i +
            tetBary2 T x * T.2.2.1 i + tetBary3 T x * T.2.2.2 i = x i
          unfold tetBary0 tetBary1 tetBary2 tetBary3
          have hc := hCramer i
          field_simp [hDet_ne]
          linarith
        have hCell_iff : x ∈ polyCellSet (tetCell T) ↔
            0 ≤ tetBary0 T x ∧ 0 ≤ tetBary1 T x ∧ 0 ≤ tetBary2 T x ∧ 0 ≤ tetBary3 T x := by
          simp only [polyCellSet, tetCell, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
            or_false, forall_eq_or_imp, forall_eq, inner_neg_left]
          have h1 : (-inner ℝ (tetNormal1 T) x ≤ -inner ℝ (tetNormal1 T) T.1) ↔ 0 ≤ tetBary1 T x := by
            unfold tetBary1
            rw [le_div_iff₀ hDet, zero_mul, inner_sub_right]
            constructor <;> intro h <;> linarith
          have h2 : (-inner ℝ (tetNormal2 T) x ≤ -inner ℝ (tetNormal2 T) T.1) ↔ 0 ≤ tetBary2 T x := by
            unfold tetBary2
            rw [le_div_iff₀ hDet, zero_mul, inner_sub_right]
            constructor <;> intro h <;> linarith
          have h3 : (-inner ℝ (tetNormal3 T) x ≤ -inner ℝ (tetNormal3 T) T.1) ↔ 0 ≤ tetBary3 T x := by
            unfold tetBary3
            rw [le_div_iff₀ hDet, zero_mul, inner_sub_right]
            constructor <;> intro h <;> linarith
          have h0 : (inner ℝ (tetNormal0 T) x ≤ inner ℝ (tetNormal0 T) T.1 + tetDet T) ↔
              0 ≤ tetBary0 T x := by
            unfold tetBary0 tetBary1 tetBary2 tetBary3 tetNormal0
            have hadd : inner ℝ (tetNormal1 T + tetNormal2 T + tetNormal3 T) x -
                inner ℝ (tetNormal1 T + tetNormal2 T + tetNormal3 T) T.1 =
                inner ℝ (tetNormal1 T) (x - T.1) + inner ℝ (tetNormal2 T) (x - T.1) +
                inner ℝ (tetNormal3 T) (x - T.1) := by
              rw [← inner_sub_right, inner_add_left, inner_add_left]
            have hdiv : (1 - inner ℝ (tetNormal1 T) (x - T.1) / tetDet T -
                inner ℝ (tetNormal2 T) (x - T.1) / tetDet T -
                inner ℝ (tetNormal3 T) (x - T.1) / tetDet T) =
                (tetDet T - (inner ℝ (tetNormal1 T) (x - T.1) +
                  inner ℝ (tetNormal2 T) (x - T.1) +
                  inner ℝ (tetNormal3 T) (x - T.1))) / tetDet T := by
              field_simp [hDet_ne]; ring
            rw [hdiv, le_div_iff₀ hDet, zero_mul]
            constructor <;> intro h <;> linarith [hadd]
          rw [h1, h2, h3, h0]
          tauto
        exact ⟨hSum1, hRecon, hCell_iff⟩

      let p_std : Fin 4 → R3 := ![T.1, T.2.1, T.2.2.1, T.2.2.2]
      have hRange_std : Set.range p_std = tetVertSet3 T := by
        ext y
        simp only [Set.mem_range, tetVertSet3, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨i, rfl⟩
          fin_cases i <;> simp [p_std]
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩

      have hUniq_std : ∀ w : Fin 4 → ℝ,
          ∑ i : Fin 4, w i = 1 →
          ∀ x : R3, ∑ i : Fin 4, w i • p_std i = x →
            w 0 = tetBary0 T x ∧ w 1 = tetBary1 T x ∧ w 2 = tetBary2 T x ∧ w 3 = tetBary3 T x := by
        intro w hw_sum x hx
        rw [Fin.sum_univ_four] at hw_sum hx
        dsimp only [p_std, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hx
        have hdiff : x - T.1 = w 1 • (T.2.1 - T.1) + w 2 • (T.2.2.1 - T.1) + w 3 • (T.2.2.2 - T.1) := by
          have hw0 : w 0 = 1 - w 1 - w 2 - w 3 := by linarith
          rw [← hx, hw0]
          ext i
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        have hw1 : w 1 = tetBary1 T x := by
          unfold tetBary1
          rw [hdiff, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
            inner_smul_right, hN1_1, hN1_2, hN1_3]
          field_simp [hDet_ne]; ring
        have hw2 : w 2 = tetBary2 T x := by
          unfold tetBary2
          rw [hdiff, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
            inner_smul_right, hN2_1, hN2_2, hN2_3]
          field_simp [hDet_ne]; ring
        have hw3 : w 3 = tetBary3 T x := by
          unfold tetBary3
          rw [hdiff, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
            inner_smul_right, hN3_1, hN3_2, hN3_3]
          field_simp [hDet_ne]; ring
        have hw0 : w 0 = tetBary0 T x := by
          unfold tetBary0; linarith
        exact ⟨hw0, hw1, hw2, hw3⟩

      have hInj_std : Function.Injective p_std := by
        intro i j hij
        let wi : Fin 4 → ℝ := fun k => if k = i then 1 else 0
        let wj : Fin 4 → ℝ := fun k => if k = j then 1 else 0
        have hsi : ∑ k : Fin 4, wi k = 1 := by simp [wi]
        have hsj : ∑ k : Fin 4, wj k = 1 := by simp [wj]
        have hpi : ∑ k : Fin 4, wi k • p_std k = p_std i := by simp [wi]
        have hpj : ∑ k : Fin 4, wj k • p_std k = p_std i := by simp [wj, hij]
        have hui := hUniq_std wi hsi (p_std i) hpi
        have huj := hUniq_std wj hsj (p_std i) hpj
        have hweq : wi = wj := by
          funext k
          fin_cases k
          · exact hui.1.trans huj.1.symm
          · exact hui.2.1.trans huj.2.1.symm
          · exact hui.2.2.1.trans huj.2.2.1.symm
          · exact hui.2.2.2.trans huj.2.2.2.symm
        have h1 : wi i = wj i := congrFun hweq i
        simp only [wi, wj, ↓reduceIte] at h1
        split_ifs at h1 with hji
        · exact hji
        · norm_num at h1

      have hCell_eq_hull : polyCellSet (tetCell T) = convexHull ℝ (tetVertSet3 T) := by
        apply Set.Subset.antisymm
        · intro x hx
          obtain ⟨hsum, hrec, hiff⟩ := hBary_all x
          obtain ⟨hb0, hb1, hb2, hb3⟩ := hiff.mp hx
          let w : Fin 4 → ℝ := ![tetBary0 T x, tetBary1 T x, tetBary2 T x, tetBary3 T x]
          refine mem_convexHull_of_exists_fintype w p_std ?_ ?_ ?_ ?_
          · intro i; fin_cases i <;> exact (by assumption)
          · rw [Fin.sum_univ_four]; exact hsum
          · intro i; rw [← hRange_std]; exact Set.mem_range_self i
          · rw [Fin.sum_univ_four]; exact hrec
        · have hConv : Convex ℝ (polyCellSet (tetCell T)) := by
            intro x hx y hy a b ha hb hab p hp
            rw [inner_add_right, inner_smul_right, inner_smul_right]
            have hpx := hx p hp
            have hpy := hy p hp
            calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
                ≤ a * p.2 + b * p.2 := add_le_add (mul_le_mul_of_nonneg_left hpx ha)
                  (mul_le_mul_of_nonneg_left hpy hb)
              _ = (a + b) * p.2 := by ring
              _ = p.2 := by rw [hab, one_mul]
          refine convexHull_min ?_ hConv
          intro v hv
          rw [← hRange_std] at hv
          rcases hv with ⟨i, rfl⟩
          let wi : Fin 4 → ℝ := fun k => if k = i then 1 else 0
          have hsi : ∑ k : Fin 4, wi k = 1 := by simp [wi]
          have hpi : ∑ k : Fin 4, wi k • p_std k = p_std i := by simp [wi]
          obtain ⟨hb0, hb1, hb2, hb3⟩ := hUniq_std wi hsi (p_std i) hpi
          rw [(hBary_all (p_std i)).2.2, ← hb0, ← hb1, ← hb2, ← hb3]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> (dsimp [wi]; split_ifs <;> norm_num)

      refine ⟨hCell_eq_hull, hBary_all, ?_⟩
      intro a ha_range
      let _ : DecidableEq R3 := Classical.decEq R3
      have hImg_eq : Finset.univ.image a = Finset.univ.image p_std := by
        apply Finset.coe_inj.mp
        simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, ← ha_range, hRange_std]
      have hCard_a : (Finset.univ.image a).card = (Finset.univ : Finset (Fin 4)).card := by
        rw [hImg_eq, Finset.card_image_of_injective _ hInj_std]
      have hInjOn_a : Set.InjOn a ↑(Finset.univ : Finset (Fin 4)) :=
        Finset.card_image_iff.mp hCard_a
      have hInj_a : Function.Injective a := fun r₁ r₂ h =>
        hInjOn_a (Finset.mem_univ r₁) (Finset.mem_univ r₂) h

      have hEx_std : ∀ r : Fin 4, ∃ i : Fin 4, p_std i = a r := by
        intro r
        have hm : a r ∈ Set.range p_std := by rw [hRange_std, ha_range]; exact Set.mem_range_self r
        exact hm
      let σ : Fin 4 → Fin 4 := fun r => Classical.choose (hEx_std r)
      have hσ_spec : ∀ r : Fin 4, p_std (σ r) = a r := fun r => Classical.choose_spec (hEx_std r)
      have hInj_σ : Function.Injective σ := by
        intro r₁ r₂ h
        apply hInj_a
        rw [← hσ_spec r₁, ← hσ_spec r₂, h]
      have hBij_σ : Function.Bijective σ :=
        (Fintype.bijective_iff_injective_and_card σ).mpr ⟨hInj_σ, rfl⟩
      let e : Fin 4 ≃ Fin 4 := Equiv.ofBijective σ hBij_σ
      have he_spec : ∀ r : Fin 4, p_std (e r) = a r := hσ_spec

      have hEx_mu : ∀ x ∈ polyCellSet (tetCell T), ∃ μ : Fin 4 → ℝ,
          (∀ r : Fin 4, 0 ≤ μ r) ∧ ∑ r : Fin 4, μ r = 1 ∧ ∑ r : Fin 4, μ r • a r = x := by
        intro x hx
        obtain ⟨hsum, hrec, hiff⟩ := hBary_all x
        obtain ⟨hb0, hb1, hb2, hb3⟩ := hiff.mp hx
        let w_std : Fin 4 → ℝ := ![tetBary0 T x, tetBary1 T x, tetBary2 T x, tetBary3 T x]
        have hw_nonneg : ∀ i : Fin 4, 0 ≤ w_std i := by
          intro i; fin_cases i <;> exact (by assumption)
        refine ⟨fun r => w_std (e r), fun r => hw_nonneg (e r), ?_, ?_⟩
        · rw [e.sum_comp w_std, Fin.sum_univ_four]; exact hsum
        · have hcomp : (∑ r : Fin 4, w_std (e r) • a r) =
              ∑ r : Fin 4, w_std (e r) • p_std (e r) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [he_spec r]
          rw [hcomp, e.sum_comp (fun i => w_std i • p_std i), Fin.sum_univ_four]
          exact hrec

      have hUniq_a : ∀ μ₁ μ₂ : Fin 4 → ℝ,
          ∑ r : Fin 4, μ₁ r = 1 → ∑ r : Fin 4, μ₂ r = 1 →
          ∑ r : Fin 4, μ₁ r • a r = ∑ r : Fin 4, μ₂ r • a r → μ₁ = μ₂ := by
        intro μ₁ μ₂ h1 h2 heq
        let x := ∑ r : Fin 4, μ₁ r • a r
        let w₁ : Fin 4 → ℝ := fun i => μ₁ (e.symm i)
        let w₂ : Fin 4 → ℝ := fun i => μ₂ (e.symm i)
        have hw1_sum : ∑ i : Fin 4, w₁ i = 1 := by
          dsimp [w₁]; rw [e.symm.sum_comp μ₁]; exact h1
        have hw2_sum : ∑ i : Fin 4, w₂ i = 1 := by
          dsimp [w₂]; rw [e.symm.sum_comp μ₂]; exact h2
        have hw1_x : ∑ i : Fin 4, w₁ i • p_std i = x := by
          have htr : (∑ i : Fin 4, w₁ i • p_std i) =
              ∑ i : Fin 4, μ₁ (e.symm i) • a (e.symm i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp [w₁]; rw [← he_spec (e.symm i), e.apply_symm_apply]
          rw [htr, e.symm.sum_comp (fun r => μ₁ r • a r)]
        have hw2_x : ∑ i : Fin 4, w₂ i • p_std i = x := by
          have htr : (∑ i : Fin 4, w₂ i • p_std i) =
              ∑ i : Fin 4, μ₂ (e.symm i) • a (e.symm i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp [w₂]; rw [← he_spec (e.symm i), e.apply_symm_apply]
          rw [htr, e.symm.sum_comp (fun r => μ₂ r • a r)]
          exact heq.symm
        have hu1 := hUniq_std w₁ hw1_sum x hw1_x
        have hu2 := hUniq_std w₂ hw2_sum x hw2_x
        have hw_eq : w₁ = w₂ := by
          funext i
          fin_cases i
          · exact hu1.1.trans hu2.1.symm
          · exact hu1.2.1.trans hu2.2.1.symm
          · exact hu1.2.2.1.trans hu2.2.2.1.symm
          · exact hu1.2.2.2.trans hu2.2.2.2.symm
        funext r
        have hr : w₁ (e r) = w₂ (e r) := congrFun hw_eq (e r)
        simpa [w₁, w₂] using hr

      refine ⟨hInj_a, hEx_mu, hUniq_a, ?_⟩
      intro S hS_sub μ hμ_nn hμ_sum
      constructor
      · intro hx_hull r hr_pos
        let _ : DecidablePred (fun j : Fin 4 => a j ∈ S) := Classical.decPred _
        let F_S : Finset (Fin 4) := Finset.univ.filter (fun j : Fin 4 => a j ∈ S)
        let imgS : Finset R3 := F_S.image a
        have hCoe_imgS : (imgS : Set R3) = S := by
          ext y
          simp only [imgS, F_S, Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and,
            Set.mem_image, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact hj
          · intro hy
            have hy_r : y ∈ Set.range a := ha_range ▸ hS_sub hy
            rcases hy_r with ⟨j, rfl⟩
            exact ⟨j, hy, rfl⟩
        rw [← hCoe_imgS, Finset.mem_convexHull'] at hx_hull
        obtain ⟨w, hw_nn, hw_sum, hw_comb⟩ := hx_hull
        let μ' : Fin 4 → ℝ := fun j => if j ∈ F_S then w (a j) else 0
        have hInjOn_FS : Set.InjOn a ↑F_S := fun x _ y _ h => hInj_a h
        have hμ'_sum : ∑ j : Fin 4, μ' j = 1 := by
          have hsub : (∑ j : Fin 4, μ' j) = ∑ j ∈ F_S, w (a j) := by
            dsimp [μ']
            rw [← Finset.sum_filter]
            congr 1; ext j; simp
          rw [hsub, ← Finset.sum_image (f := w) hInjOn_FS]
          exact hw_sum
        have hμ'_comb : ∑ j : Fin 4, μ' j • a j = ∑ j : Fin 4, μ j • a j := by
          have hsub : (∑ j : Fin 4, μ' j • a j) = ∑ j ∈ F_S, w (a j) • a j := by
            dsimp [μ']
            have hite : ∀ j : Fin 4, (if j ∈ F_S then w (a j) else 0) • a j =
                if j ∈ F_S then w (a j) • a j else 0 := by
              intro j; split_ifs <;> simp
            simp_rw [hite, ← Finset.sum_filter]
            congr 1; ext j; simp
          rw [hsub, ← Finset.sum_image (f := fun y => w y • y) hInjOn_FS]
          exact hw_comb
        have h_eq := hUniq_a μ μ' hμ_sum hμ'_sum hμ'_comb.symm
        have hr_eq : μ r = μ' r := congrFun h_eq r
        rw [hr_eq] at hr_pos
        dsimp [μ'] at hr_pos
        split_ifs at hr_pos with hr_mem
        · exact (Finset.mem_filter.mp hr_mem).2
        · linarith
      · intro hall
        let F_pos : Finset (Fin 4) := Finset.univ.filter (fun r : Fin 4 => 0 < μ r)
        refine mem_convexHull_of_exists_fintype (fun r : ↥F_pos => μ r.1) (fun r : ↥F_pos => a r.1)
          ?_ ?_ ?_ ?_
        · intro r; exact hμ_nn r.1
        · rw [Finset.univ_eq_attach, Finset.sum_attach F_pos μ]
          have hsub : ∑ r ∈ F_pos, μ r = ∑ r : Fin 4, μ r := by
            refine Finset.sum_subset (Finset.subset_univ F_pos) fun r _ hr => ?_
            simp only [F_pos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hr
            exact le_antisymm hr (hμ_nn r)
          rw [hsub, hμ_sum]
        · intro r
          exact hall r.1 (Finset.mem_filter.mp r.2).2
        · rw [Finset.univ_eq_attach, Finset.sum_attach F_pos (fun r => μ r • a r)]
          refine Finset.sum_subset (Finset.subset_univ F_pos) fun r _ hr => ?_
          simp only [F_pos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hr
          have h0 : μ r = 0 := le_antisymm hr (hμ_nn r)
          rw [h0, zero_smul]

    · have hInd : ∀ (d : ℕ) (fans : Fin (d + 1) → List R3),
          (∀ k : Fin (d + 1), 1 ≤ (fans k).length) →
          ∃ (M_s : ℕ) (owner : Fin M_s → Fin (d + 1))
            (firstIdx lastIdx : Fin (d + 1) → Fin M_s) (W_top : Fin M_s → R3),
            d + 1 ≤ M_s ∧
            IsContigBlockIdx (d + 1) M_s owner firstIdx lastIdx ∧
            (∀ k : Fin (d + 1),
              (lastIdx k).val - (firstIdx k).val + 1 = (fans k).length ∧
              ∀ (j : ℕ) (hj : j < (fans k).length),
                ∃ m : Fin M_s, m.val = (firstIdx k).val + j ∧ owner m = k ∧
                  W_top m = (fans k)[j]'hj) ∧
            (∀ m : Fin M_s,
              let k := owner m
              ∃ (j : ℕ) (hj : j < (fans k).length),
                m.val = (firstIdx k).val + j ∧ W_top m = (fans k)[j]'hj) := by
        intro d
        induction d with
        | zero =>
            intro fans hlen
            let M_s := (fans 0).length
            have hM : 1 ≤ M_s := hlen 0
            let owner : Fin M_s → Fin 1 := fun _ => 0
            let firstIdx : Fin 1 → Fin M_s := fun _ => ⟨0, by omega⟩
            let lastIdx : Fin 1 → Fin M_s := fun _ => ⟨M_s - 1, by omega⟩
            let W_top : Fin M_s → R3 := fun m => (fans 0)[m.val]'m.isLt
            refine ⟨M_s, owner, firstIdx, lastIdx, W_top, hM, ?_, ?_, ?_⟩
            · refine ⟨fun _ _ _ => le_rfl, ?_, fun _ => rfl, fun k hk1 => by omega,
                fun _ => by dsimp [lastIdx]; omega⟩
              intro k
              have hk0 : k = 0 := Fin.ext (by omega)
              subst hk0
              refine ⟨by dsimp [firstIdx, lastIdx]; omega, fun m => ?_⟩
              dsimp [owner, firstIdx, lastIdx]
              constructor
              · intro _; exact ⟨Nat.zero_le _, by omega⟩
              · intro _; rfl
            · intro k
              have hk0 : k = 0 := Fin.ext (by omega)
              subst hk0
              refine ⟨by dsimp [firstIdx, lastIdx]; omega, fun j hj => ?_⟩
              exact ⟨⟨j, hj⟩, by dsimp [firstIdx]; omega, rfl, rfl⟩
            · intro m
              have hown0 : owner m = 0 := rfl
              refine ⟨m.val, ?_, ?_, ?_⟩
              · rw [hown0]; exact m.isLt
              · dsimp [firstIdx]; omega
              · rfl
        | succ d ih =>
            intro fans hlen
            let fans_init : Fin (d + 1) → List R3 := fun k => fans k.castSucc
            obtain ⟨M₀, own₀, f₀, l₀, W₀, hM₀, hCB₀, hFwd₀, hBwd₀⟩ :=
              ih fans_init (fun k => hlen k.castSucc)
            let f_last := fans (Fin.last (d + 1))
            let len_last := f_last.length
            have hlen_last : 1 ≤ len_last := hlen (Fin.last (d + 1))
            let M_s := M₀ + len_last
            have hMs_ge : d + 1 + 1 ≤ M_s := by omega
            let owner : Fin M_s → Fin (d + 1 + 1) := fun m =>
              if h : m.val < M₀ then (own₀ ⟨m.val, h⟩).castSucc else Fin.last (d + 1)
            let W_top : Fin M_s → R3 := fun m =>
              if h : m.val < M₀ then W₀ ⟨m.val, h⟩ else f_last[m.val - M₀]'(by omega)
            let firstIdx : Fin (d + 1 + 1) → Fin M_s :=
              Fin.lastCases ⟨M₀, by omega⟩ (fun k => ⟨(f₀ k).val, by omega⟩)
            let lastIdx : Fin (d + 1 + 1) → Fin M_s :=
              Fin.lastCases ⟨M₀ + len_last - 1, by omega⟩ (fun k => ⟨(l₀ k).val, by omega⟩)
            refine ⟨M_s, owner, firstIdx, lastIdx, W_top, hMs_ge, ?_, ?_, ?_⟩
            · refine ⟨?_, ?_, ?_, ?_, ?_⟩
              · intro m₁ m₂ hm
                change (owner m₁).val ≤ (owner m₂).val
                dsimp only [owner]
                split_ifs with h1 h2 h2
                · exact hCB₀.1 hm
                · exact le_of_lt (own₀ ⟨m₁.val, h1⟩).isLt
                · omega
                · exact le_rfl
              · intro k
                refine Fin.lastCases ?_ ?_ k
                · simp only [firstIdx, lastIdx, Fin.lastCases_last]
                  refine ⟨by omega, fun m => ?_⟩
                  dsimp only [owner]
                  split_ifs with hm
                  · constructor
                    · intro heq
                      exfalso
                      have hlt := (own₀ ⟨m.val, hm⟩).isLt
                      have hval := congrArg Fin.val heq
                      simp only [Fin.val_castSucc, Fin.val_last] at hval
                      omega
                    · intro hbounds; omega
                  · constructor
                    · intro _; omega
                    · intro _; rfl
                · intro k₀
                  simp only [firstIdx, lastIdx, Fin.lastCases_castSucc]
                  refine ⟨(hCB₀.2.1 k₀).1, fun m => ?_⟩
                  have hl₀_lt : (l₀ k₀).val < M₀ := (l₀ k₀).isLt
                  dsimp only [owner]
                  split_ifs with hm
                  · rw [Fin.castSucc_inj]
                    exact (hCB₀.2.1 k₀).2 ⟨m.val, hm⟩
                  · constructor
                    · intro heq
                      have hval := congrArg Fin.val heq
                      simp only [Fin.val_last, Fin.val_castSucc] at hval
                      have hk₀_lt := k₀.isLt
                      omega
                    · intro hbounds; omega
              · intro h0
                have h0_eq : (⟨0, h0⟩ : Fin (d + 1 + 1)) = (⟨0, Nat.succ_pos d⟩ : Fin (d + 1)).castSucc :=
                  Fin.ext rfl
                rw [h0_eq]
                simp only [firstIdx, Fin.lastCases_castSucc]
                exact hCB₀.2.2.1 (Nat.succ_pos d)
              · intro k hk1
                by_cases hk_eq : k.val < d + 1
                · let k₀ : Fin (d + 1) := ⟨k.val, hk_eq⟩
                  have hk_cs : k = k₀.castSucc := Fin.ext rfl
                  have hlk : (lastIdx k).val = (l₀ k₀).val := by
                    rw [hk_cs]
                    simp only [lastIdx, Fin.lastCases_castSucc]
                  rw [hlk]
                  by_cases hk_step : k.val + 1 < d + 1
                  · have hnext : (⟨k.val + 1, hk1⟩ : Fin (d + 1 + 1)) =
                        (⟨k.val + 1, hk_step⟩ : Fin (d + 1)).castSucc := Fin.ext rfl
                    rw [hnext]
                    simp only [firstIdx, Fin.lastCases_castSucc]
                    exact hCB₀.2.2.2.1 k₀ hk_step
                  · have hk_top : k.val = d := by omega
                    have hnext : (⟨k.val + 1, hk1⟩ : Fin (d + 1 + 1)) = Fin.last (d + 1) := by
                      apply Fin.ext; simp [Fin.val_last, hk_top]
                    rw [hnext]
                    simp only [firstIdx, Fin.lastCases_last]
                    have hk₀_top : k₀ = ⟨d + 1 - 1, Nat.sub_lt (Nat.succ_pos d) Nat.zero_lt_one⟩ := by
                      apply Fin.ext; dsimp [k₀]; omega
                    rw [hk₀_top]
                    exact hCB₀.2.2.2.2 (Nat.succ_pos d)
                · omega
              · intro hL
                have hlast_eq : (⟨d + 1 + 1 - 1, Nat.sub_lt hL Nat.zero_lt_one⟩ : Fin (d + 1 + 1)) =
                    Fin.last (d + 1) := Fin.ext (by simp)
                rw [hlast_eq]
                simp only [lastIdx, Fin.lastCases_last]
                omega
            · intro k
              refine Fin.lastCases ?_ ?_ k
              · simp only [firstIdx, lastIdx, Fin.lastCases_last]
                refine ⟨by change M₀ + f_last.length - 1 - M₀ + 1 = f_last.length; omega, fun j hj => ?_⟩
                let m : Fin M_s := ⟨M₀ + j, by dsimp [M_s, len_last, f_last]; omega⟩
                have hm_not : ¬ (m.val < M₀) := by dsimp [m]; omega
                refine ⟨m, rfl, ?_, ?_⟩
                · dsimp [owner]; exact dif_neg hm_not
                · dsimp [W_top]; rw [dif_neg hm_not]
                  congr 1; dsimp [m]; omega
              · intro k₀
                simp only [firstIdx, lastIdx, Fin.lastCases_castSucc]
                obtain ⟨hlen_k₀, hfwd_k₀⟩ := hFwd₀ k₀
                refine ⟨hlen_k₀, fun j hj => ?_⟩
                obtain ⟨m₀, hm₀_val, hm₀_own, hm₀_W⟩ := hfwd_k₀ j hj
                let m : Fin M_s := ⟨m₀.val, by omega⟩
                have hm_lt : m.val < M₀ := m₀.isLt
                refine ⟨m, hm₀_val, ?_, ?_⟩
                · dsimp [owner]; rw [dif_pos hm_lt]; exact congrArg Fin.castSucc hm₀_own
                · dsimp [W_top]; rw [dif_pos hm_lt]; exact hm₀_W
            · intro m
              dsimp only
              by_cases hm : m.val < M₀
              · have hown : owner m = (own₀ ⟨m.val, hm⟩).castSucc := dif_pos hm
                have hW : W_top m = W₀ ⟨m.val, hm⟩ := dif_pos hm
                obtain ⟨j, hj, hj_val, hj_W⟩ := hBwd₀ ⟨m.val, hm⟩
                dsimp only [fans_init] at hj hj_W
                have hj_val' : m.val = (firstIdx (owner m)).val + j := by
                  rw [hown]; simp only [firstIdx, Fin.lastCases_castSucc]; exact hj_val
                revert hj hj_W
                rw [← hown]
                intro hj hj_W
                exact ⟨j, hj, hj_val', hW.trans hj_W⟩
              · have hown : owner m = Fin.last (d + 1) := dif_neg hm
                have hW : W_top m = f_last[m.val - M₀]'(by omega) := dif_neg hm
                have hm_isLt : m.val < M₀ + (fans (Fin.last (d + 1))).length := m.isLt
                have hj_lt : m.val - M₀ < (fans (owner m)).length := by
                  rw [hown]; omega
                refine ⟨m.val - M₀, hj_lt, ?_, ?_⟩
                · rw [hown]; simp only [firstIdx, Fin.lastCases_last]; omega
                · rw [hW]
                  revert hj_lt
                  rw [hown]
                  intro _; rfl
      intro L fans hL hlen
      obtain ⟨d, rfl⟩ : ∃ d : ℕ, L = d + 1 := ⟨L - 1, by omega⟩
      exact hInd d fans hlen

  have h_s6 : ∀ (C₁ C₂ C₂_rim : List (ℝ × ℝ)) (ε₀ σ_side : ℝ) (Φ₂₁ : R3 → R3)
      (C₂_sub : List (ℝ × ℝ)) (T₀ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (isPos : Bool) (tets : List Tet3)
      (mainApex : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → R3)
      (edgeFan : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) →
        (ℝ × ℝ) → (ℝ × ℝ) → List R3)
      (d_rim h_touch h_rim : ℝ) (M₀ : ℕ)
      (idx_base : Fin M₀ → Fin C₂_sub.length)
      (first_ring last_ring : Fin C₂_sub.length → Fin M₀)
      (u_base v_out : Fin M₀ → ℝ × ℝ)
      (Δ_ring : Fin M₀ → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))
      (W₁ : List (ℝ × ℝ)) (δ₀ ε_half z_min M_h : ℝ)
      (M_s : ℕ) (owner : Fin M_s → Fin M₀)
      (firstIdx lastIdx : Fin M₀ → Fin M_s)
      (W_top : Fin M_s → R3) (T_of : Fin M_s → Tet3),
      0 < ε₀ → (σ_side = 1 ∨ σ_side = -1) →
      (∀ p ∈ polyEdgeSet2D C₂, (Φ₂₁ (mkCubePt p 0)) 2 = 0) →
      CollarBaseTriSpec C₂ C₂_rim Φ₂₁ C₂_sub T₀ →
      CollarHalfSlabMeshSpec C₂ C₂_rim ε₀ Φ₂₁ T₀ isPos tets mainApex edgeFan →
      CollarTouchingRingSpec C₁ C₂ C₂_rim σ_side Φ₂₁ C₂_sub T₀
        d_rim h_touch h_rim M₀ idx_base first_ring last_ring u_base v_out Δ_ring W₁ →
      ShwFanTetBundle isPos tets mainApex M₀ u_base v_out Δ_ring
        M_s owner firstIdx lastIdx W_top T_of →
      δ₀ ∈ Set.Ioo (0 : ℝ) (min (h_touch / 4) (h_rim / 4)) →
      ε_half ∈ Set.Ioo (0 : ℝ) ε₀ →
      ε_half ≤ δ₀ / 5 →
      0 < z_min → 1 ≤ M_h →
      ε_half / z_min ≤ 1 / 4 →
      (ε_half / z_min) * M_h ≤ δ₀ / 16 →
      (let sgn : ℝ := if isPos then 1 else -1
       let B_col2 : Set (ℝ × ℝ) := jordanDisk2D C₂_rim \ jordanInt2D C₂
       let Q_fn : ℝ → ℝ → Fin M_s → ℝ × ℝ := fun τ c m =>
         projXY (shwSlicePt3D σ_side sgn Φ₂₁ (u_base (owner m)) (v_out (owner m)) (W_top m) τ c)
       let G_fn : ℝ → ℝ → Fin M_s → ℝ × ℝ := fun τ c m =>
         projXY (Φ₂₁ (shwSlicePt3D σ_side sgn Φ₂₁ (u_base (owner m)) (v_out (owner m)) (W_top m) τ c))
       let vDom_fn : ℝ → Fin M_s → ℝ × ℝ := fun μ m =>
         projXY (shwDomVel3D σ_side sgn Φ₂₁ (u_base (owner m)) (v_out (owner m)) (W_top m) μ)
       let vTgt_fn : ℝ → Fin M_s → ℝ × ℝ := fun μ m =>
         projXY (shwTgtVel3D σ_side sgn Φ₂₁ (u_base (owner m)) (v_out (owner m)) (W_top m) μ)
       let ν_fn : ℝ → Fin M₀ → ℝ := fun μ k =>
         let kp1 : Fin M₀ := ⟨(k.val + 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
         shwNuScalar σ_side sgn Φ₂₁ (u_base k) (u_base kp1) (v_out k) (mainApex (Δ_ring k)) δ₀ μ
       (∀ m : Fin M_s, z_min ≤ sgn * ((W_top m) 2) ∧ |σ_side * (Φ₂₁ (W_top m)) 2| ≤ M_h) →
       (∀ τ ∈ Set.Icc (0 : ℝ) ε_half, ∀ c ∈ Set.Icc (δ₀ - ε_half) (δ₀ + ε_half),
         ∀ m : Fin M_s,
           let k0 := owner m
           let V_m := mkCubePt (v_out k0) 0
           let hv := σ_side * (Φ₂₁ V_m) 2
           let z_m := sgn * ((W_top m) 2)
           let h_m := σ_side * (Φ₂₁ (W_top m)) 2
           let γ := τ / z_m
           let β := (c - γ * h_m) / hv
           let α := 1 - β - γ
           0 < α ∧ 0 < β ∧ 0 ≤ γ ∧ (0 < τ → 0 < γ)) ∧
       (∀ m : Fin M_s,
         ContinuousOn (fun p : ℝ × ℝ => G_fn p.1 p.2 m)
           (Set.Icc 0 ε_half ×ˢ Set.Icc (δ₀ - ε_half) (δ₀ + ε_half))) ∧
       (∀ c ∈ Set.Icc (δ₀ - ε_half) (δ₀ + ε_half), ∀ m : Fin M_s,
         let k0 := owner m
         let hv := σ_side * (Φ₂₁ (mkCubePt (v_out k0) 0)) 2
         let qk := (1 - c / hv) • u_base k0 + (c / hv) • v_out k0
         G_fn 0 c m = projXY (Φ₂₁ (mkCubePt qk 0))) ∧
       (∀ τ ∈ Set.Icc (0 : ℝ) ε_half, ∀ c ∈ Set.Icc (δ₀ - ε_half) (δ₀ + ε_half),
         ∀ m : Fin M_s,
           let mp1 : Fin M_s := ⟨(m.val + 1) % M_s, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
           convexHull ℝ ({Q_fn 0 δ₀ m, Q_fn 0 δ₀ mp1, Q_fn τ c mp1, Q_fn τ c m} : Set (ℝ × ℝ)) ⊆
             B_col2 ∧
           ∀ α_seg ∈ Set.Icc (0 : ℝ) 1,
             let q_α := (1 - α_seg) • Q_fn τ c m + α_seg • Q_fn τ c mp1
             let g_α := (1 - α_seg) • G_fn τ c m + α_seg • G_fn τ c mp1
             q_α ∈ B_col2 ∧ Φ₂₁ (mkCubePt q_α (sgn * τ)) = mkCubePt g_α (σ_side * c)) ∧
       (∀ μ : ℝ, (μ = 1 ∨ μ = -1) →
         (∀ τ ∈ Set.Icc (0 : ℝ) ε_half, ∀ m : Fin M_s,
           Q_fn 0 δ₀ m + τ • vDom_fn μ m = Q_fn τ (δ₀ + μ * τ) m ∧
           G_fn 0 δ₀ m + τ • vTgt_fn μ m = G_fn τ (δ₀ + μ * τ) m) ∧
         (∀ k : Fin M₀,
           let kp1 : Fin M₀ := ⟨(k.val + 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
           let m₀ := lastIdx k
           let m₁ := firstIdx kp1
           vDom_fn μ m₁ - vDom_fn μ m₀ = (ν_fn μ k) • (Q_fn 0 δ₀ m₁ - Q_fn 0 δ₀ m₀) ∧
           vTgt_fn μ m₁ - vTgt_fn μ m₀ = (ν_fn μ k) • (G_fn 0 δ₀ m₁ - G_fn 0 δ₀ m₀)))) := by
    intro C₁ C₂ C₂_rim ε₀ σ_side Φ₂₁ C₂_sub T₀ isPos tets mainApex edgeFan
      d_rim h_touch h_rim M₀ idx_base first_ring last_ring u_base v_out Δ_ring W₁
      δ₀ ε_half z_min M_h M_s owner firstIdx lastIdx W_top T_of
      _hε₀ hσ_side hZero_C2 hBaseTri hMesh hRing hBundle hδ₀ hε_half hε_le5
      hz_min _hM_h hRatio_z hRatio_Mh
      sgn B_col2 Q_fn G_fn vDom_fn vTgt_fn ν_fn hW_bounds
    have hδ₀_pos : 0 < δ₀ := hδ₀.1
    have hδ₀_lt_ht4 : δ₀ < h_touch / 4 := lt_of_lt_of_le hδ₀.2 (min_le_left _ _)
    have hσ_sq : σ_side * σ_side = 1 := by
      rcases hσ_side with rfl | rfl <;> norm_num
    have hsgn_sq : sgn * sgn = 1 := by
      dsimp [sgn]; cases isPos <;> norm_num
    have hsgn_pow : sgn ^ 2 = 1 := by
      dsimp [sgn]; cases isPos <;> norm_num
    have hsgn_ne : sgn ≠ 0 := by
      dsimp [sgn]; cases isPos <;> norm_num

    have hAff_sub : ∀ (A : R3 →ᵃ[ℝ] R3) (X Y : R3), A.linear (X - Y) = A X - A Y := by
      intro A X Y
      have hv : X = (X - Y) +ᵥ Y := by simp [vadd_eq_add]
      have hmap := A.map_vadd Y (X - Y)
      rw [← hv, vadd_eq_add] at hmap
      exact eq_sub_of_add_eq hmap.symm

    have hAff3 : ∀ (A : R3 →ᵃ[ℝ] R3) (U V W : R3) (α β γ : ℝ),
        α + β + γ = 1 →
        A (α • U + β • V + γ • W) = α • A U + β • A V + γ • A W := by
      intro A U V W α β γ hsum
      have hα : α = 1 - β - γ := by linarith
      have hvadd : α • U + β • V + γ • W = (β • (V - U) + γ • (W - U)) +ᵥ U := by
        rw [hα, vadd_eq_add]
        ext i
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hvadd, A.map_vadd, vadd_eq_add, map_add, map_smul, map_smul,
        hAff_sub A V U, hAff_sub A W U, hα]
      ext i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring

    have hAff2 : ∀ (A : R3 →ᵃ[ℝ] R3) (X Y : R3) (t : ℝ),
        A ((1 - t) • X + t • Y) = (1 - t) • A X + t • A Y := by
      intro A X Y t
      have h3 := hAff3 A X Y 0 (1 - t) t 0 (by ring)
      simpa only [zero_smul, add_zero] using h3

    have hUbase_C2 : ∀ k : Fin M₀, u_base k ∈ polyEdgeSet2D C₂ := by
      intro k
      have hub_eq := (hRing.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k).1
      rw [← hBaseTri.2.1, hub_eq]
      exact Set.mem_iUnion.mpr ⟨idx_base k, left_mem_segment ℝ _ _⟩

    have hHv_ge : ∀ k : Fin M₀, h_touch ≤ σ_side * (Φ₂₁ (mkCubePt (v_out k) 0)) 2 := by
      intro k
      have hk_spec := hRing.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k
      have hv_not_C2 : v_out k ∉ polyEdgeSet2D C₂ := hk_spec.2.1.2
      have hΔ_mem : Δ_ring k ∈ T₀ := hk_spec.2.2.1
      have hv_tri : v_out k ∈ tri2Verts (Δ_ring k) := hk_spec.2.2.2.2.1 (Or.inr rfl)
      exact hRing.2.2.2.2.2.2.1 (Δ_ring k) hΔ_mem (v_out k) hv_tri hv_not_C2

    have hBary_bounds : ∀ τ ∈ Set.Icc (0 : ℝ) ε_half, ∀ c ∈ Set.Icc (δ₀ - ε_half) (δ₀ + ε_half),
        ∀ m : Fin M_s,
          let k0 := owner m
          let V_m := mkCubePt (v_out k0) 0
          let hv := σ_side * (Φ₂₁ V_m) 2
          let z_m := sgn * ((W_top m) 2)
          let h_m := σ_side * (Φ₂₁ (W_top m)) 2
          let γ := τ / z_m
          let β := (c - γ * h_m) / hv
          let α := 1 - β - γ
          0 < α ∧ 0 < β ∧ 0 ≤ γ ∧ (0 < τ → 0 < γ) := by
      intro τ hτ c hc m k0 V_m hv z_m h_m γ β α
      obtain ⟨hz_m_ge, hh_m_abs⟩ := hW_bounds m
      have hz_m_pos : 0 < z_m := lt_of_lt_of_le hz_min hz_m_ge
      have hhv_ge : h_touch ≤ hv := hHv_ge k0
      have hhv_gt : 4 * δ₀ < hv := by linarith [hδ₀_lt_ht4, hhv_ge]
      have hhv_pos : 0 < hv := by linarith
      have hc_lo : 4 * δ₀ / 5 ≤ c := by linarith [hc.1, hε_le5]
      have hc_hi : c ≤ 6 * δ₀ / 5 := by linarith [hc.2, hε_le5]
      have hγ_nn : 0 ≤ γ := div_nonneg hτ.1 (le_of_lt hz_m_pos)
      have hγ_le_ez : γ ≤ ε_half / z_min := by
        dsimp [γ]
        have h1 : τ / z_m ≤ ε_half / z_m :=
          div_le_div_of_nonneg_right hτ.2 (le_of_lt hz_m_pos)
        have h2 : ε_half / z_m ≤ ε_half / z_min :=
          div_le_div_of_nonneg_left (le_of_lt hε_half.1) hz_min hz_m_ge
        exact le_trans h1 h2
      have hγ_le_14 : γ ≤ 1 / 4 := le_trans hγ_le_ez hRatio_z
      have hγh_abs : |γ * h_m| ≤ δ₀ / 16 := by
        rw [abs_mul, abs_of_nonneg hγ_nn]
        calc γ * |h_m|
            ≤ (ε_half / z_min) * M_h :=
              mul_le_mul hγ_le_ez hh_m_abs (abs_nonneg _) (div_nonneg (le_of_lt hε_half.1) (le_of_lt hz_min))
          _ ≤ δ₀ / 16 := hRatio_Mh
      rcases abs_le.mp hγh_abs with ⟨hγh_lo, hγh_hi⟩
      have hnum_pos : 0 < c - γ * h_m := by linarith [hc_lo, hγh_hi, hδ₀_pos]
      have hnum_hi : c - γ * h_m ≤ 101 * δ₀ / 80 := by linarith [hc_hi, hγh_lo]
      have hβ_pos : 0 < β := div_pos hnum_pos hhv_pos
      have hβ_lt_38 : β < 3 / 8 := by
        dsimp [β]
        rw [div_lt_iff₀ hhv_pos]
        linarith [hnum_hi, hhv_gt, hδ₀_pos]
      have hα_pos : 0 < α := by
        dsimp [α]
        linarith [hβ_lt_38, hγ_le_14]
      exact ⟨hα_pos, hβ_pos, hγ_nn, fun hτ_pos => div_pos hτ_pos hz_m_pos⟩

    have hCell_eq_hull : ∀ T ∈ tets, polyCellSet (tetCell T) = convexHull ℝ (tetVertSet3 T) := by
      intro T hT
      have hinter := hMesh.2.2.2.2.1 T hT T hT
      simpa only [Set.inter_self] using hinter

    have hHull3_mem : ∀ {S : Set R3} {U V W : R3} {α β γ : ℝ},
        ({U, V, W} : Set R3) ⊆ S →
        0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
        α • U + β • V + γ • W ∈ convexHull ℝ S := by
      intro S U V W α β γ hSub hα hβ hγ hsum
      refine mem_convexHull_of_exists_fintype ![α, β, γ] ![U, V, W] ?_ ?_ ?_ ?_
      · intro i; fin_cases i <;> assumption
      · rw [Fin.sum_univ_three]; exact hsum
      · intro i
        fin_cases i
        · exact hSub (by simp)
        · exact hSub (by simp)
        · exact hSub (by simp)
      · rw [Fin.sum_univ_three]; rfl

    have hSlice_in_Tof : ∀ τ ∈ Set.Icc (0 : ℝ) ε_half, ∀ c ∈ Set.Icc (δ₀ - ε_half) (δ₀ + ε_half),
        ∀ m : Fin M_s,
          let mp1 : Fin M_s := ⟨(m.val + 1) % M_s, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
          shwSlicePt3D σ_side sgn Φ₂₁ (u_base (owner m)) (v_out (owner m)) (W_top m) τ c ∈
            polyCellSet (tetCell (T_of m)) ∧
          shwSlicePt3D σ_side sgn Φ₂₁ (u_base (owner mp1)) (v_out (owner mp1)) (W_top mp1) τ c ∈
            polyCellSet (tetCell (T_of m)) := by
      intro τ hτ c hc m mp1
      have hm_spec := hBundle.2.2.2.2.1 m
      have hT_mem : T_of m ∈ tets := hm_spec.2.1
      rw [hCell_eq_hull (T_of m) hT_mem]
      obtain ⟨hα0, hβ0, hγ0, _⟩ := hBary_bounds τ hτ c hc m
      obtain ⟨hα1, hβ1, hγ1, _⟩ := hBary_bounds τ hτ c hc mp1
      refine ⟨?_, ?_⟩
      · exact hHull3_mem hm_spec.2.2.1 (le_of_lt hα0) (le_of_lt hβ0) hγ0 (by ring)
      · exact hHull3_mem hm_spec.2.2.2.1 (le_of_lt hα1) (le_of_lt hβ1) hγ1 (by ring)

    have hVerts_in_Tof : ∀ m : Fin M_s,
        let mp1 : Fin M_s := ⟨(m.val + 1) % M_s, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
        let k0 := owner m
        let k1 := owner mp1
        mkCubePt (u_base k0) 0 ∈ polyCellSet (tetCell (T_of m)) ∧
        mkCubePt (v_out k0) 0 ∈ polyCellSet (tetCell (T_of m)) ∧
        W_top m ∈ polyCellSet (tetCell (T_of m)) ∧
        mkCubePt (u_base k1) 0 ∈ polyCellSet (tetCell (T_of m)) ∧
        mkCubePt (v_out k1) 0 ∈ polyCellSet (tetCell (T_of m)) ∧
        W_top mp1 ∈ polyCellSet (tetCell (T_of m)) := by
      intro m mp1 k0 k1
      have hm_spec := hBundle.2.2.2.2.1 m
      dsimp only at hm_spec
      rw [hCell_eq_hull (T_of m) hm_spec.2.1]
      have hsub := subset_convexHull ℝ (tetVertSet3 (T_of m))
      exact ⟨hsub (hm_spec.2.2.1 (Or.inl rfl)),
             hsub (hm_spec.2.2.1 (Or.inr (Or.inl rfl))),
             hsub (hm_spec.2.2.1 (Or.inr (Or.inr rfl))),
             hsub (hm_spec.2.2.2.1 (Or.inl rfl)),
             hsub (hm_spec.2.2.2.1 (Or.inr (Or.inl rfl))),
             hsub (hm_spec.2.2.2.1 (Or.inr (Or.inr rfl)))⟩

    have hSlice_coord2 : ∀ (k0 : Fin M₀) (W : R3) (τ c : ℝ),
        0 < sgn * (W 2) →
        (shwSlicePt3D σ_side sgn Φ₂₁ (u_base k0) (v_out k0) W τ c) 2 = sgn * τ := by
      intro k0 W τ c hW_pos
      have hW2_ne : W 2 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hW_pos; exact lt_irrefl 0 hW_pos
      unfold shwSlicePt3D
      change (1 - _ - τ / (sgn * W 2)) * (mkCubePt (u_base k0) 0) 2 +
        _ * (mkCubePt (v_out k0) 0) 2 + (τ / (sgn * W 2)) * W 2 = sgn * τ
      have hm0 : (mkCubePt (u_base k0) 0) 2 = 0 := rfl
      have hm1 : (mkCubePt (v_out k0) 0) 2 = 0 := rfl
      rw [hm0, hm1, mul_zero, mul_zero, zero_add, zero_add]
      field_simp [hsgn_ne, hW2_ne]
      rw [hsgn_pow, mul_one]

    have hΦ_slice : ∀ τ ∈ Set.Icc (0 : ℝ) ε_half, ∀ c ∈ Set.Icc (δ₀ - ε_half) (δ₀ + ε_half),
        ∀ m : Fin M_s,
          let k0 := owner m
          let U_m := mkCubePt (u_base k0) 0
          let V_m := mkCubePt (v_out k0) 0
          let hv := σ_side * (Φ₂₁ V_m) 2
          let z_m := sgn * ((W_top m) 2)
          let h_m := σ_side * (Φ₂₁ (W_top m)) 2
          let γ := τ / z_m
          let β := (c - γ * h_m) / hv
          let α := 1 - β - γ
          let Y_m := shwSlicePt3D σ_side sgn Φ₂₁ (u_base k0) (v_out k0) (W_top m) τ c
          Φ₂₁ Y_m = α • Φ₂₁ U_m + β • Φ₂₁ V_m + γ • Φ₂₁ (W_top m) ∧
          (Φ₂₁ Y_m) 2 = σ_side * c := by
      intro τ hτ c hc m k0 U_m V_m hv z_m h_m γ β α Y_m
      have hm_spec := hBundle.2.2.2.2.1 m
      obtain ⟨A, hA_eq⟩ := hMesh.2.2.2.2.2.1 (T_of m) hm_spec.2.1
      obtain ⟨hY_mem, _⟩ := hSlice_in_Tof τ hτ c hc m
      obtain ⟨hU_mem, hV_mem, hW_mem, _, _, _⟩ := hVerts_in_Tof m
      have hΦ_eq : Φ₂₁ Y_m = α • Φ₂₁ U_m + β • Φ₂₁ V_m + γ • Φ₂₁ (W_top m) := by
        rw [hA_eq hY_mem, hA_eq hU_mem, hA_eq hV_mem, hA_eq hW_mem]
        exact hAff3 A U_m V_m (W_top m) α β γ (by dsimp [α]; ring)
      refine ⟨hΦ_eq, ?_⟩
      have hhv_ge : h_touch ≤ hv := hHv_ge k0
      have hhv_ne : hv ≠ 0 := ne_of_gt (by linarith [hδ₀_lt_ht4, hδ₀_pos])
      have hU_z : (Φ₂₁ U_m) 2 = 0 := hZero_C2 (u_base k0) (hUbase_C2 k0)
      have h2 : σ_side * (Φ₂₁ Y_m) 2 = c := by
        rw [hΦ_eq]
        change σ_side * (α * (Φ₂₁ U_m) 2 + β * (Φ₂₁ V_m) 2 + γ * (Φ₂₁ (W_top m)) 2) = c
        rw [hU_z, mul_zero, zero_add]
        have hcalc : σ_side * (β * (Φ₂₁ V_m) 2 + γ * (Φ₂₁ (W_top m)) 2) =
            β * hv + γ * h_m := by
          dsimp [hv, h_m]; ring
        rw [hcalc]
        dsimp [β]
        field_simp [hhv_ne]
        ring
      calc (Φ₂₁ Y_m) 2 = (σ_side * σ_side) * (Φ₂₁ Y_m) 2 := by rw [hσ_sq, one_mul]
        _ = σ_side * (σ_side * (Φ₂₁ Y_m) 2) := by ring
        _ = σ_side * c := by rw [h2]

    refine ⟨hBary_bounds, ?_, ?_, ?_, ?_⟩

    
    · intro m
      let k0 := owner m
      let U_m := mkCubePt (u_base k0) 0
      let V_m := mkCubePt (v_out k0) 0
      let hv := σ_side * (Φ₂₁ V_m) 2
      let z_m := sgn * ((W_top m) 2)
      let h_m := σ_side * (Φ₂₁ (W_top m)) 2
      let γ_p : ℝ × ℝ → ℝ := fun p => p.1 / z_m
      let β_p : ℝ × ℝ → ℝ := fun p => (p.2 - γ_p p * h_m) / hv
      let α_p : ℝ × ℝ → ℝ := fun p => 1 - β_p p - γ_p p
      let g_lin : ℝ × ℝ → ℝ × ℝ := fun p =>
        α_p p • projXY (Φ₂₁ U_m) + β_p p • projXY (Φ₂₁ V_m) + γ_p p • projXY (Φ₂₁ (W_top m))
      have hCont_γ : Continuous γ_p := continuous_fst.div_const z_m
      have hCont_β : Continuous β_p := (continuous_snd.sub (hCont_γ.mul continuous_const)).div_const hv
      have hCont_α : Continuous α_p := (continuous_const.sub hCont_β).sub hCont_γ
      have hCont_glin : Continuous g_lin :=
        ((hCont_α.smul continuous_const).add (hCont_β.smul continuous_const)).add
          (hCont_γ.smul continuous_const)
      refine hCont_glin.continuousOn.congr ?_
      rintro ⟨τ, c⟩ ⟨hτ, hc⟩
      obtain ⟨hΦ_eq, _⟩ := hΦ_slice τ hτ c hc m
      dsimp only [G_fn, g_lin, α_p, β_p, γ_p, z_m, h_m, hv, U_m, V_m, k0] at hΦ_eq ⊢
      rw [hΦ_eq]
      ext <;> simp [projXY]

    
    · intro c _ m k0 hv qk
      dsimp only [G_fn]
      congr 2
      unfold shwSlicePt3D
      ext i
      fin_cases i <;>
        simp [qk, hv, k0, mkCubePt, BraidClosure.mkR3, zero_div, zero_mul, sub_zero, zero_smul, add_zero]

    
    · intro τ hτ c hc m mp1
      have h0_Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) ε_half := ⟨le_rfl, le_of_lt hε_half.1⟩
      have hδ_Icc : δ₀ ∈ Set.Icc (δ₀ - ε_half) (δ₀ + ε_half) :=
        ⟨by linarith [hε_half.1], by linarith [hε_half.1]⟩
      have hm_spec := hBundle.2.2.2.2.1 m
      have hT_mem : T_of m ∈ tets := hm_spec.2.1
      obtain ⟨hY0_m, hY0_mp1⟩ := hSlice_in_Tof 0 h0_Icc δ₀ hδ_Icc m
      obtain ⟨hY_m, hY_mp1⟩ := hSlice_in_Tof τ hτ c hc m
      have hConv_T : Convex ℝ (polyCellSet (tetCell (T_of m))) := by
        rw [hCell_eq_hull (T_of m) hT_mem]
        exact convex_convexHull ℝ _
      have hCell_sub_B : ∀ y ∈ polyCellSet (tetCell (T_of m)), (y 0, y 1) ∈ B_col2 := by
        intro y hy
        have hy_W : y ∈ ⋃ T ∈ tets, polyCellSet (tetCell T) :=
          Set.mem_biUnion hT_mem hy
        rw [hMesh.2.2.2.1] at hy_W
        exact hy_W.1
      refine ⟨?_, ?_⟩
      · let L_xy : R3 →ₗ[ℝ] ℝ × ℝ := {
          toFun := fun x => (x 0, x 1)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
        }
        let Y0_m := shwSlicePt3D σ_side sgn Φ₂₁ (u_base (owner m)) (v_out (owner m)) (W_top m) 0 δ₀
        let Y0_mp1 := shwSlicePt3D σ_side sgn Φ₂₁ (u_base (owner mp1)) (v_out (owner mp1)) (W_top mp1) 0 δ₀
        let Y_m := shwSlicePt3D σ_side sgn Φ₂₁ (u_base (owner m)) (v_out (owner m)) (W_top m) τ c
        let Y_mp1 := shwSlicePt3D σ_side sgn Φ₂₁ (u_base (owner mp1)) (v_out (owner mp1)) (W_top mp1) τ c
        have hImg_set : ({Q_fn 0 δ₀ m, Q_fn 0 δ₀ mp1, Q_fn τ c mp1, Q_fn τ c m} : Set (ℝ × ℝ)) =
            L_xy '' ({Y0_m, Y0_mp1, Y_mp1, Y_m} : Set R3) := by
          simp only [Set.image_insert_eq, Set.image_singleton]
          rfl
        rw [hImg_set, ← LinearMap.image_convexHull]
        rintro _ ⟨y, hy_hull, rfl⟩
        have hy_cell : y ∈ polyCellSet (tetCell (T_of m)) := by
          refine convexHull_min ?_ hConv_T hy_hull
          rintro z (rfl | rfl | rfl | rfl) <;> assumption
        exact hCell_sub_B y hy_cell
      · intro α_seg hα_seg q_α g_α
        let Y_m := shwSlicePt3D σ_side sgn Φ₂₁ (u_base (owner m)) (v_out (owner m)) (W_top m) τ c
        let Y_mp1 := shwSlicePt3D σ_side sgn Φ₂₁ (u_base (owner mp1)) (v_out (owner mp1)) (W_top mp1) τ c
        have hz_Ym : Y_m 2 = sgn * τ :=
          hSlice_coord2 (owner m) (W_top m) τ c (hBundle.2.2.2.2.1 m).1
        have hz_Ymp1 : Y_mp1 2 = sgn * τ :=
          hSlice_coord2 (owner mp1) (W_top mp1) τ c (hBundle.2.2.2.2.1 mp1).1
        have hComb_eq : mkCubePt q_α (sgn * τ) = (1 - α_seg) • Y_m + α_seg • Y_mp1 := by
          ext i
          fin_cases i
          · simp [mkCubePt, BraidClosure.mkR3, q_α, Q_fn, projXY, Y_m, Y_mp1]
          · simp [mkCubePt, BraidClosure.mkR3, q_α, Q_fn, projXY, Y_m, Y_mp1]
          · change sgn * τ = (1 - α_seg) * Y_m 2 + α_seg * Y_mp1 2
            rw [hz_Ym, hz_Ymp1]; ring
        have hComb_mem : (1 - α_seg) • Y_m + α_seg • Y_mp1 ∈ polyCellSet (tetCell (T_of m)) :=
          hConv_T hY_m hY_mp1 (by linarith [hα_seg.2]) hα_seg.1 (by ring)
        have hq_B : q_α ∈ B_col2 :=
          hCell_sub_B (mkCubePt q_α (sgn * τ)) (hComb_eq ▸ hComb_mem)
        obtain ⟨A, hA_eq⟩ := hMesh.2.2.2.2.2.1 (T_of m) hT_mem
        have hΦ_comb : Φ₂₁ (mkCubePt q_α (sgn * τ)) =
            (1 - α_seg) • Φ₂₁ Y_m + α_seg • Φ₂₁ Y_mp1 := by
          rw [hComb_eq, hA_eq hComb_mem, hA_eq hY_m, hA_eq hY_mp1]
          exact hAff2 A Y_m Y_mp1 α_seg
        obtain ⟨_, hΦz_m⟩ := hΦ_slice τ hτ c hc m
        obtain ⟨_, hΦz_mp1⟩ := hΦ_slice τ hτ c hc mp1
        refine ⟨hq_B, ?_⟩
        rw [hΦ_comb]
        ext i
        fin_cases i
        · simp [mkCubePt, BraidClosure.mkR3, g_α, G_fn, projXY, Y_m, Y_mp1]
        · simp [mkCubePt, BraidClosure.mkR3, g_α, G_fn, projXY, Y_m, Y_mp1]
        · change (1 - α_seg) * (Φ₂₁ Y_m) 2 + α_seg * (Φ₂₁ Y_mp1) 2 = σ_side * c
          rw [hΦz_m, hΦz_mp1]; ring

    
    · intro μ hμ
      have h0_Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) ε_half := ⟨le_rfl, le_of_lt hε_half.1⟩
      have hδ_Icc : δ₀ ∈ Set.Icc (δ₀ - ε_half) (δ₀ + ε_half) :=
        ⟨by linarith [hε_half.1], by linarith [hε_half.1]⟩
      have hDom_lin3D : ∀ (m : Fin M_s) (τ : ℝ),
          shwSlicePt3D σ_side sgn Φ₂₁ (u_base (owner m)) (v_out (owner m)) (W_top m) 0 δ₀ +
            τ • shwDomVel3D σ_side sgn Φ₂₁ (u_base (owner m)) (v_out (owner m)) (W_top m) μ =
          shwSlicePt3D σ_side sgn Φ₂₁ (u_base (owner m)) (v_out (owner m)) (W_top m) τ (δ₀ + μ * τ) := by
        intro m τ
        have hz_pos : 0 < sgn * ((W_top m) 2) := (hBundle.2.2.2.2.1 m).1
        have hhv_ge : h_touch ≤ σ_side * (Φ₂₁ (mkCubePt (v_out (owner m)) 0)) 2 := hHv_ge (owner m)
        unfold shwSlicePt3D shwDomVel3D
        dsimp only
        set z_m : ℝ := sgn * ((W_top m) 2)
        set hv : ℝ := σ_side * (Φ₂₁ (mkCubePt (v_out (owner m)) 0)) 2
        have hz_ne : z_m ≠ 0 := ne_of_gt hz_pos
        have hhv_ne : hv ≠ 0 := ne_of_gt (by linarith [hδ₀_lt_ht4, hδ₀_pos])
        ext i
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hz_ne, hhv_ne]
        ring

      have hVel_A_lin : ∀ (m : Fin M_s) (A : R3 →ᵃ[ℝ] R3),
          A (mkCubePt (u_base (owner m)) 0) = Φ₂₁ (mkCubePt (u_base (owner m)) 0) →
          A (mkCubePt (v_out (owner m)) 0) = Φ₂₁ (mkCubePt (v_out (owner m)) 0) →
          A (W_top m) = Φ₂₁ (W_top m) →
          A.linear (shwDomVel3D σ_side sgn Φ₂₁ (u_base (owner m)) (v_out (owner m)) (W_top m) μ) =
            shwTgtVel3D σ_side sgn Φ₂₁ (u_base (owner m)) (v_out (owner m)) (W_top m) μ := by
        intro m A hAU hAV hAW
        unfold shwDomVel3D shwTgtVel3D
        dsimp only
        rw [map_sub, map_smul, map_smul, hAff_sub, hAff_sub, hAU, hAV, hAW]

      refine ⟨?_, ?_⟩
      · intro τ hτ m
        have hc_μ : δ₀ + μ * τ ∈ Set.Icc (δ₀ - ε_half) (δ₀ + ε_half) := by
          rcases hμ with rfl | rfl
          · exact ⟨by linarith [hτ.1, hε_half.1], by linarith [hτ.2]⟩
          · exact ⟨by linarith [hτ.2], by linarith [hτ.1, hε_half.1]⟩
        have h3D := hDom_lin3D m τ
        refine ⟨?_, ?_⟩
        · dsimp only [Q_fn, vDom_fn]
          rw [← h3D]
          ext <;> simp [projXY]
        · have hm_spec := hBundle.2.2.2.2.1 m
          obtain ⟨A, hA_eq⟩ := hMesh.2.2.2.2.2.1 (T_of m) hm_spec.2.1
          obtain ⟨hY0_mem, _⟩ := hSlice_in_Tof 0 h0_Icc δ₀ hδ_Icc m
          obtain ⟨hYτ_mem, _⟩ := hSlice_in_Tof τ hτ (δ₀ + μ * τ) hc_μ m
          obtain ⟨hU_mem, hV_mem, hW_mem, _, _, _⟩ := hVerts_in_Tof m
          let Y0 := shwSlicePt3D σ_side sgn Φ₂₁ (u_base (owner m)) (v_out (owner m)) (W_top m) 0 δ₀
          let Yτ := shwSlicePt3D σ_side sgn Φ₂₁ (u_base (owner m)) (v_out (owner m)) (W_top m) τ (δ₀ + μ * τ)
          let Dm := shwDomVel3D σ_side sgn Φ₂₁ (u_base (owner m)) (v_out (owner m)) (W_top m) μ
          have hYτ_vadd : shwSlicePt3D σ_side sgn Φ₂₁ (u_base (owner m)) (v_out (owner m)) (W_top m) τ (δ₀ + μ * τ) =
              (τ • Dm) +ᵥ Y0 := by
            dsimp only [Y0, Dm]
            rw [vadd_eq_add, add_comm (τ • _) _]
            exact (hDom_lin3D m τ).symm
          have hΦ_lin : Φ₂₁ Yτ = Φ₂₁ Y0 +
              τ • shwTgtVel3D σ_side sgn Φ₂₁ (u_base (owner m)) (v_out (owner m)) (W_top m) μ := by
            dsimp only [Yτ]
            rw [hA_eq hYτ_mem, hA_eq hY0_mem, hYτ_vadd, A.map_vadd, vadd_eq_add,
              map_smul, hVel_A_lin m A (hA_eq hU_mem).symm (hA_eq hV_mem).symm (hA_eq hW_mem).symm,
              add_comm]
          dsimp only [G_fn, vTgt_fn]
          change projXY (Φ₂₁ Y0) + τ • projXY _ = projXY (Φ₂₁ Yτ)
          rw [hΦ_lin]
          ext <;> simp [projXY]

      · intro k kp1 m₀ m₁
        have hCB := hBundle.2.2.1
        have h0_M0 : 0 < M₀ := by linarith [hBundle.1]
        have hown_m0 : owner m₀ = k :=
          ((hCB.2.1 k).2 m₀).mpr ⟨(hCB.2.1 k).1, le_rfl⟩
        have hown_m1 : owner m₁ = kp1 :=
          ((hCB.2.1 kp1).2 m₁).mpr ⟨le_rfl, (hCB.2.1 kp1).1⟩
        have hmp1_eq : (⟨(m₀.val + 1) % M_s, Nat.mod_lt _ (Nat.zero_lt_of_lt m₀.isLt)⟩ : Fin M_s) = m₁ := by
          apply Fin.ext
          dsimp only [m₀, m₁, kp1]
          by_cases hk1 : k.val + 1 < M₀
          · have hmod_k : (k.val + 1) % M₀ = k.val + 1 := Nat.mod_eq_of_lt hk1
            have hstep := hCB.2.2.2.1 k hk1
            have hlt_Ms : (lastIdx k).val + 1 < M_s := by
              rw [hstep]; exact (firstIdx ⟨k.val + 1, hk1⟩).isLt
            rw [Nat.mod_eq_of_lt hlt_Ms, hstep]
            congr 2
            apply Fin.ext
            exact hmod_k.symm
          · have hk_top : k.val = M₀ - 1 := by omega
            have hk_eq : k = ⟨M₀ - 1, Nat.sub_lt h0_M0 Nat.zero_lt_one⟩ := Fin.ext hk_top
            have hlast_Ms : (lastIdx k).val + 1 = M_s := by
              rw [hk_eq]; exact hCB.2.2.2.2 h0_M0
            have hkp1_zero : (k.val + 1) % M₀ = 0 := by
              rw [show k.val + 1 = M₀ by omega, Nat.mod_self]
            have hkp1_eq : (⟨(k.val + 1) % M₀, Nat.mod_lt _ h0_M0⟩ : Fin M₀) = ⟨0, h0_M0⟩ :=
              Fin.ext hkp1_zero
            rw [hlast_Ms, Nat.mod_self, hkp1_eq, hCB.2.2.1 h0_M0]

        have hm0_spec := hBundle.2.2.2.2.1 m₀
        have hm0_last_eq : m₀ = lastIdx (owner m₀) := by rw [hown_m0]
        obtain ⟨hW0_ap, hW1_ap_raw, _⟩ := hm0_spec.2.2.2.2.1 hm0_last_eq
        rw [hown_m0] at hW0_ap
        rw [hmp1_eq, hown_m0] at hW1_ap_raw
        have hW0 : W_top m₀ = mainApex (Δ_ring k) := hW0_ap
        have hW1 : W_top m₁ = mainApex (Δ_ring k) := hW1_ap_raw

        have hz_top_pos : 0 < sgn * ((mainApex (Δ_ring k)) 2) := by
          rw [← hW0]; exact hm0_spec.1
        have hδ₀_ne : δ₀ ≠ 0 := ne_of_gt hδ₀_pos
        have hhv0_ge : h_touch ≤ σ_side * (Φ₂₁ (mkCubePt (v_out k) 0)) 2 := hHv_ge k
        have hhv1_ge : h_touch ≤ σ_side * (Φ₂₁ (mkCubePt (v_out kp1) 0)) 2 := hHv_ge kp1
        have hhv0_gt : 4 * δ₀ < σ_side * (Φ₂₁ (mkCubePt (v_out k) 0)) 2 := by
          linarith [hhv0_ge, hδ₀_lt_ht4]
        have hhv1_gt : 4 * δ₀ < σ_side * (Φ₂₁ (mkCubePt (v_out kp1) 0)) 2 := by
          linarith [hhv1_ge, hδ₀_lt_ht4]

        let D0 := shwDomVel3D σ_side sgn Φ₂₁ (u_base (owner m₀)) (v_out (owner m₀)) (W_top m₀) μ
        let D1 := shwDomVel3D σ_side sgn Φ₂₁ (u_base (owner m₁)) (v_out (owner m₁)) (W_top m₁) μ
        let Y0_0 := shwSlicePt3D σ_side sgn Φ₂₁ (u_base (owner m₀)) (v_out (owner m₀)) (W_top m₀) 0 δ₀
        let Y0_1 := shwSlicePt3D σ_side sgn Φ₂₁ (u_base (owner m₁)) (v_out (owner m₁)) (W_top m₁) 0 δ₀

        have hPar3D : D1 - D0 = (ν_fn μ k) • (Y0_1 - Y0_0) := by
          dsimp only [D0, D1, Y0_0, Y0_1, ν_fn]
          rw [hown_m0, hown_m1, hW0, hW1]
          unfold shwNuScalar shwDomVel3D shwSlicePt3D
          dsimp only
          set z_top : ℝ := sgn * ((mainApex (Δ_ring k)) 2)
          set h_top : ℝ := σ_side * (Φ₂₁ (mainApex (Δ_ring k))) 2
          set hv0 : ℝ := σ_side * (Φ₂₁ (mkCubePt (v_out k) 0)) 2
          set hv1 : ℝ := σ_side * (Φ₂₁ (mkCubePt (v_out kp1) 0)) 2
          have hz_top_ne : z_top ≠ 0 := ne_of_gt hz_top_pos
          have hhv0_ne : hv0 ≠ 0 := by linarith [hhv0_gt, hδ₀_pos]
          have hhv1_ne : hv1 ≠ 0 := by linarith [hhv1_gt, hδ₀_pos]
          by_cases hu_eq : u_base k = u_base kp1
          · rw [if_pos hu_eq, ← hu_eq]
            ext i
            simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
              zero_div, zero_mul, sub_zero]
            field_simp [hz_top_ne, hδ₀_ne, hhv0_ne, hhv1_ne]
            ring
          · rw [if_neg hu_eq]
            have hk_dichot := (hRing.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k).2.2.2.2.2
            have hv_eq : v_out k = v_out kp1 := by
              rcases hk_dichot with ⟨hu_c, _⟩ | ⟨hv_c, _⟩
              · exact absurd hu_c hu_eq
              · exact hv_c
            have hhv1_eq : hv1 = hv0 := by dsimp [hv1, hv0]; rw [hv_eq]
            rw [← hv_eq, hhv1_eq]
            have hhv_sub_ne : hv0 - δ₀ ≠ 0 := by linarith [hhv0_gt, hδ₀_pos]
            ext i
            simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
              zero_div, zero_mul, sub_zero]
            field_simp [hz_top_ne, hhv0_ne, hhv_sub_ne]
            ring

        refine ⟨?_, ?_⟩
        · dsimp only [vDom_fn, Q_fn]
          change projXY D1 - projXY D0 = (ν_fn μ k) • (projXY Y0_1 - projXY Y0_0)
          have hlin : projXY D1 - projXY D0 = projXY (D1 - D0) := by ext <;> rfl
          rw [hlin, hPar3D]
          ext <;> rfl
        · obtain ⟨A_k, hAk_eq⟩ := hMesh.2.2.2.2.2.1 (T_of m₀) hm0_spec.2.1
          obtain ⟨hY0_m0_mem, hY0_mp1_mem⟩ := hSlice_in_Tof 0 h0_Icc δ₀ hδ_Icc m₀
          rw [hmp1_eq] at hY0_mp1_mem
          obtain ⟨hU0_mem, hV0_mem, hW0_mem, hU1_mem_raw, hV1_mem_raw, hW1_mem_raw⟩ := hVerts_in_Tof m₀
          rw [hmp1_eq] at hU1_mem_raw hV1_mem_raw hW1_mem_raw
          let E0 := shwTgtVel3D σ_side sgn Φ₂₁ (u_base (owner m₀)) (v_out (owner m₀)) (W_top m₀) μ
          let E1 := shwTgtVel3D σ_side sgn Φ₂₁ (u_base (owner m₁)) (v_out (owner m₁)) (W_top m₁) μ
          have hE0_eq : A_k.linear D0 = E0 :=
            hVel_A_lin m₀ A_k (hAk_eq hU0_mem).symm (hAk_eq hV0_mem).symm (hAk_eq hW0_mem).symm
          have hE1_eq : A_k.linear D1 = E1 :=
            hVel_A_lin m₁ A_k (hAk_eq hU1_mem_raw).symm (hAk_eq hV1_mem_raw).symm (hAk_eq hW1_mem_raw).symm
          have hParTgt3D : E1 - E0 = (ν_fn μ k) • (Φ₂₁ Y0_1 - Φ₂₁ Y0_0) := by
            rw [← hE1_eq, ← hE0_eq, ← map_sub, hPar3D, map_smul, hAff_sub,
              hAk_eq hY0_mp1_mem, hAk_eq hY0_m0_mem]
          dsimp only [vTgt_fn, G_fn]
          change projXY E1 - projXY E0 = (ν_fn μ k) • (projXY (Φ₂₁ Y0_1) - projXY (Φ₂₁ Y0_0))
          have hlin : projXY E1 - projXY E0 = projXY (E1 - E0) := by ext <;> rfl
          rw [hlin, hParTgt3D]
          ext <;> rfl

  have h_s4 : ∀ (C₁ C₂ C₂_rim : List (ℝ × ℝ)) (ε₀ σ_side : ℝ) (Φ₂₁ : R3 → R3)
      (C₂_sub : List (ℝ × ℝ)) (T₀ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (isPos : Bool) (tets : List Tet3)
      (mainApex : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → R3)
      (edgeFan : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) →
        (ℝ × ℝ) → (ℝ × ℝ) → List R3)
      (d_rim h_touch h_rim : ℝ) (M₀ : ℕ)
      (idx_base : Fin M₀ → Fin C₂_sub.length)
      (first_ring last_ring : Fin C₂_sub.length → Fin M₀)
      (u_base v_out : Fin M₀ → ℝ × ℝ)
      (Δ_ring : Fin M₀ → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))
      (W₁ : List (ℝ × ℝ)),
      ShwTet3MinFaceProp →
      (let B_col2 : Set (ℝ × ℝ) := jordanDisk2D C₂_rim \ jordanInt2D C₂
       let W_col2 : Set R3 := {x : R3 | (x 0, x 1) ∈ B_col2 ∧ |x 2| ≤ ε₀}
       Set.InjOn Φ₂₁ W_col2 →
       CollarBaseTriSpec C₂ C₂_rim Φ₂₁ C₂_sub T₀ →
       CollarHalfSlabMeshSpec C₂ C₂_rim ε₀ Φ₂₁ T₀ isPos tets mainApex edgeFan →
       CollarTouchingRingSpec C₁ C₂ C₂_rim σ_side Φ₂₁ C₂_sub T₀
         d_rim h_touch h_rim M₀ idx_base first_ring last_ring u_base v_out Δ_ring W₁ →
       ((∀ k₁ k₂ : Fin M₀,
           ({u_base k₁, v_out k₁} : Set (ℝ × ℝ)) = {u_base k₂, v_out k₂} → k₁ = k₂) ∧
        (∀ Δ ∈ T₀, ∀ u v : ℝ × ℝ,
           u ∈ polyEdgeSet2D C₂ → v ∉ polyEdgeSet2D C₂ →
           ({u, v} : Set (ℝ × ℝ)) ⊆ tri2Verts Δ →
           ∃ k : Fin M₀, u = u_base k ∧ v = v_out k)) ∧
       ∀ (M_s : ℕ) (owner : Fin M_s → Fin M₀)
         (firstIdx lastIdx : Fin M₀ → Fin M_s)
         (W_top : Fin M_s → R3) (T_of : Fin M_s → Tet3),
         ShwFanTetBundle isPos tets mainApex M₀ u_base v_out Δ_ring
           M_s owner firstIdx lastIdx W_top T_of →
         ∀ (τ c : ℝ),
           let sgn : ℝ := if isPos then 1 else -1
           |sgn * τ| ≤ ε₀ →
           (∀ m : Fin M_s,
             let k0 := owner m
             let V_m := mkCubePt (v_out k0) 0
             let hv := σ_side * (Φ₂₁ V_m) 2
             let z_m := sgn * ((W_top m) 2)
             let h_m := σ_side * (Φ₂₁ (W_top m)) 2
             let γ := τ / z_m
             let β := (c - γ * h_m) / hv
             let α := 1 - β - γ
             0 < α ∧ 0 < β ∧ 0 < γ) →
           (∀ m : Fin M_s, ∀ α_seg ∈ Set.Icc (0 : ℝ) 1,
             let mp1 : Fin M_s := ⟨(m.val + 1) % M_s, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
             let Y_m := shwSlicePt3D σ_side sgn Φ₂₁ (u_base (owner m)) (v_out (owner m)) (W_top m) τ c
             let Y_mp1 := shwSlicePt3D σ_side sgn Φ₂₁ (u_base (owner mp1)) (v_out (owner mp1)) (W_top mp1) τ c
             let q_α := (1 - α_seg) • projXY Y_m + α_seg • projXY Y_mp1
             let g_α := (1 - α_seg) • projXY (Φ₂₁ Y_m) + α_seg • projXY (Φ₂₁ Y_mp1)
             q_α ∈ B_col2 ∧ Φ₂₁ (mkCubePt q_α (sgn * τ)) = mkCubePt g_α (σ_side * c)) →
           let Q_fn : Fin M_s → ℝ × ℝ := fun m =>
             projXY (shwSlicePt3D σ_side sgn Φ₂₁ (u_base (owner m)) (v_out (owner m)) (W_top m) τ c)
           let G_fn : Fin M_s → ℝ × ℝ := fun m =>
             projXY (Φ₂₁ (shwSlicePt3D σ_side sgn Φ₂₁ (u_base (owner m)) (v_out (owner m)) (W_top m) τ c))
           IsSimplePoly2D (List.ofFn Q_fn) ∧ IsSimplePoly2D (List.ofFn G_fn)) := by
    intro C₁ C₂ C₂_rim ε₀ σ_side Φ₂₁ C₂_sub T₀ isPos tets mainApex edgeFan
      d_rim h_touch h_rim M₀ idx_base first_ring last_ring u_base v_out Δ_ring W₁
      hMinFace B_col2 W_col2 hInj_Φ21 hBaseTri hMesh hRing
    have hM0_ge3 : 3 ≤ M₀ := hRing.2.2.2.1
    have h0_M0 : 0 < M₀ := by omega
    have hInj_Δring : Function.Injective Δ_ring :=
      hRing.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hRing_k := hRing.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hRing_iff := hRing.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

    have hUbase_mem_sub : ∀ k : Fin M₀, u_base k ∈ C₂_sub := by
      intro k
      rw [(hRing_k k).1]
      exact List.getElem_mem _

    have hUbase_C2 : ∀ k : Fin M₀, u_base k ∈ polyEdgeSet2D C₂ := by
      intro k
      rw [← hBaseTri.2.1, (hRing_k k).1]
      exact Set.mem_iUnion.mpr ⟨idx_base k, left_mem_segment ℝ _ _⟩

    have hVout_not_C2 : ∀ k : Fin M₀, v_out k ∉ polyEdgeSet2D C₂ :=
      fun k => (hRing_k k).2.1.2

    
    have hRad_inj : ∀ k₁ k₂ : Fin M₀,
        ({u_base k₁, v_out k₁} : Set (ℝ × ℝ)) = {u_base k₂, v_out k₂} → k₁ = k₂ := by
      intro k₁ k₂ hSet
      have hu_eq : u_base k₁ = u_base k₂ := by
        have hm : u_base k₁ ∈ ({u_base k₂, v_out k₂} : Set (ℝ × ℝ)) := by
          rw [← hSet]; exact Or.inl rfl
        rcases hm with h | h
        · exact h
        · exact absurd (h ▸ hUbase_C2 k₁) (hVout_not_C2 k₂)
      have hv_eq : v_out k₁ = v_out k₂ := by
        have hm : v_out k₁ ∈ ({u_base k₂, v_out k₂} : Set (ℝ × ℝ)) := by
          rw [← hSet]; exact Or.inr rfl
        rcases hm with h | h
        · exact absurd (h ▸ hUbase_C2 k₂) (hVout_not_C2 k₁)
        · exact h
      let u := u_base k₁
      let v := v_out k₁
      have hk1_s := hRing_k k₁
      have hk2_s := hRing_k k₂
      dsimp only at hk1_s hk2_s
      let km1₁ : Fin M₀ := ⟨(k₁.val + M₀ - 1) % M₀, Nat.mod_lt _ h0_M0⟩
      let km1₂ : Fin M₀ := ⟨(k₂.val + M₀ - 1) % M₀, Nat.mod_lt _ h0_M0⟩
      obtain ⟨Δ₁, _, Δ₂, _, _, _, _, hDeg2⟩ :=
        hBaseTri.2.2.2.2.2.2.2.2.2.2.2.1 u (hUbase_mem_sub k₁) v (hVout_not_C2 k₁)
          ⟨Δ_ring k₁, hk1_s.2.2.1, hk1_s.2.2.2.2.1⟩
      have hkm1_ne : ∀ k : Fin M₀,
          (⟨(k.val + M₀ - 1) % M₀, Nat.mod_lt _ h0_M0⟩ : Fin M₀) ≠ k := by
        intro k hk_eq
        have hval := congrArg Fin.val hk_eq
        dsimp only at hval
        by_cases hk0 : k.val = 0
        · rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hval
          omega
        · have hrew : k.val + M₀ - 1 = (k.val - 1) + M₀ := by omega
          rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval
          omega
      have hc1_km1 : Δ_ring km1₁ = Δ₁ ∨ Δ_ring km1₁ = Δ₂ :=
        hDeg2 (Δ_ring km1₁) (hRing_k km1₁).2.2.1 hk1_s.2.2.2.1
      have hc1_k : Δ_ring k₁ = Δ₁ ∨ Δ_ring k₁ = Δ₂ :=
        hDeg2 (Δ_ring k₁) hk1_s.2.2.1 hk1_s.2.2.2.2.1
      have hc2_km1 : Δ_ring km1₂ = Δ₁ ∨ Δ_ring km1₂ = Δ₂ := by
        refine hDeg2 (Δ_ring km1₂) (hRing_k km1₂).2.2.1 ?_
        dsimp only [u, v]; rw [hu_eq, hv_eq]; exact hk2_s.2.2.2.1
      have hc2_k : Δ_ring k₂ = Δ₁ ∨ Δ_ring k₂ = Δ₂ := by
        refine hDeg2 (Δ_ring k₂) hk2_s.2.2.1 ?_
        dsimp only [u, v]; rw [hu_eq, hv_eq]; exact hk2_s.2.2.2.2.1
      have hneq1 : Δ_ring km1₁ ≠ Δ_ring k₁ := fun h => hkm1_ne k₁ (hInj_Δring h)
      have hneq2 : Δ_ring km1₂ ≠ Δ_ring k₂ := fun h => hkm1_ne k₂ (hInj_Δring h)
      have hPair_eq : ({Δ_ring km1₁, Δ_ring k₁} : Set ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) =
          {Δ_ring km1₂, Δ_ring k₂} := by
        have hsub1 : ({Δ₁, Δ₂} : Set _) = {Δ_ring km1₁, Δ_ring k₁} := by
          rcases hc1_km1 with h1 | h1 <;> rcases hc1_k with h2 | h2
          · exact absurd (h1.trans h2.symm) hneq1
          · rw [h1, h2]
          · rw [h1, h2, Set.pair_comm]
          · exact absurd (h1.trans h2.symm) hneq1
        have hsub2 : ({Δ₁, Δ₂} : Set _) = {Δ_ring km1₂, Δ_ring k₂} := by
          rcases hc2_km1 with h1 | h1 <;> rcases hc2_k with h2 | h2
          · exact absurd (h1.trans h2.symm) hneq2
          · rw [h1, h2]
          · rw [h1, h2, Set.pair_comm]
          · exact absurd (h1.trans h2.symm) hneq2
        exact hsub1.symm.trans hsub2
      have hk1_mem : Δ_ring k₁ ∈ ({Δ_ring km1₂, Δ_ring k₂} : Set _) := by
        rw [← hPair_eq]; exact Or.inr rfl
      have hk2_mem : Δ_ring k₂ ∈ ({Δ_ring km1₁, Δ_ring k₁} : Set _) := by
        rw [hPair_eq]; exact Or.inr rfl
      rcases hk1_mem with h1 | h1
      · rcases hk2_mem with h2 | h2
        · have he1 : k₁ = km1₂ := hInj_Δring h1
          have he2 : k₂ = km1₁ := hInj_Δring h2
          exfalso
          have hv1 : k₁.val = (k₂.val + M₀ - 1) % M₀ := congrArg Fin.val he1
          have hv2 : k₂.val = (k₁.val + M₀ - 1) % M₀ := congrArg Fin.val he2
          have hp1 : ∀ a < M₀, (a + M₀ - 1) % M₀ = if a = 0 then M₀ - 1 else a - 1 := by
            intro a ha
            split_ifs with ha0
            · rw [ha0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
            · rw [show a + M₀ - 1 = (a - 1) + M₀ by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
          rw [hp1 k₂.val k₂.isLt] at hv1
          rw [hp1 k₁.val k₁.isLt] at hv2
          split_ifs at hv1 hv2 <;> omega
        · exact (hInj_Δring h2).symm
      · exact hInj_Δring h1

    
    have hRad_exh : ∀ Δ ∈ T₀, ∀ u v : ℝ × ℝ,
        u ∈ polyEdgeSet2D C₂ → v ∉ polyEdgeSet2D C₂ →
        ({u, v} : Set (ℝ × ℝ)) ⊆ tri2Verts Δ →
        ∃ k : Fin M₀, u = u_base k ∧ v = v_out k := by
      intro Δ hΔ u v hu_C2 hv_not_C2 huv_sub
      have hu_tri : u ∈ tri2Verts Δ := huv_sub (Or.inl rfl)
      have hv_tri : v ∈ tri2Verts Δ := huv_sub (Or.inr rfl)
      obtain ⟨k0, rfl⟩ := (hRing_iff Δ hΔ).mp ⟨u, hu_tri, hu_C2⟩
      let kp1 : Fin M₀ := ⟨(k0.val + 1) % M₀, Nat.mod_lt _ h0_M0⟩
      have hk0_dichot := (hRing_k k0).2.2.2.2.2
      rcases hk0_dichot with ⟨hu_kp1, _, htri_eq⟩ | ⟨hv_kp1, _, htri_eq⟩
      · rw [htri_eq] at hu_tri hv_tri
        have hu_eq : u = u_base k0 := by
          rcases hu_tri with rfl | rfl | rfl
          · rfl
          · exact absurd hu_C2 (hVout_not_C2 k0)
          · exact absurd hu_C2 (hVout_not_C2 kp1)
        rcases hv_tri with rfl | rfl | rfl
        · exact absurd (hUbase_C2 k0) hv_not_C2
        · exact ⟨k0, hu_eq, rfl⟩
        · exact ⟨kp1, hu_eq.trans hu_kp1, rfl⟩
      · rw [htri_eq] at hu_tri hv_tri
        have hv_eq : v = v_out k0 := by
          rcases hv_tri with rfl | rfl | rfl
          · exact absurd (hUbase_C2 k0) hv_not_C2
          · exact absurd (hUbase_C2 kp1) hv_not_C2
          · rfl
        rcases hu_tri with rfl | rfl | rfl
        · exact ⟨k0, rfl, hv_eq⟩
        · exact ⟨kp1, rfl, hv_eq.trans hv_kp1⟩
        · exact absurd hu_C2 (hVout_not_C2 k0)

    refine ⟨⟨hRad_inj, hRad_exh⟩, ?_⟩

    
    intro M_s owner firstIdx lastIdx W_top T_of hBundle τ c sgn hτ_le_ε0 hPos_bary hSeam Q_fn G_fn
    have hMs_ge3 : 3 ≤ M_s := le_trans hM0_ge3 hBundle.2.1
    have h0_Ms : 0 < M_s := by omega
    have hsgn_pow : sgn ^ 2 = 1 := by
      dsimp [sgn]; cases isPos <;> norm_num
    have hsgn_ne : sgn ≠ 0 := by
      dsimp [sgn]; cases isPos <;> norm_num

    have hRange_tet : ∀ T : Tet3,
        tetVertSet3 T = Set.range ![T.1, T.2.1, T.2.2.1, T.2.2.2] := by
      intro T
      ext y
      simp only [tetVertSet3, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp

    have hTri_eq_of_verts : ∀ Δ₁ ∈ T₀, ∀ Δ₂ ∈ T₀,
        tri2Verts Δ₁ = tri2Verts Δ₂ → Δ₁ = Δ₂ := by
      intro Δ₁ hΔ₁ Δ₂ hΔ₂ hVerts
      by_contra hne
      have hEdges_char : ∀ Δ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
          triEdges2D Δ = {x | ∃ p ∈ tri2Verts Δ, ∃ q ∈ tri2Verts Δ, x ∈ segment ℝ p q} := by
        intro Δ
        ext x
        simp only [triEdges2D, tri2Verts, Set.mem_union, Set.mem_ofPred_eq,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ((h | h) | h)
          · exact ⟨Δ.1, Or.inl rfl, Δ.2.1, Or.inr (Or.inl rfl), h⟩
          · exact ⟨Δ.2.1, Or.inr (Or.inl rfl), Δ.2.2, Or.inr (Or.inr rfl), h⟩
          · exact ⟨Δ.2.2, Or.inr (Or.inr rfl), Δ.1, Or.inl rfl, h⟩
        · rintro ⟨p, rfl | rfl | rfl, q, rfl | rfl | rfl, hseg⟩
          · rw [segment_same ℝ, Set.mem_singleton_iff] at hseg; subst hseg
            exact Or.inl (Or.inl (left_mem_segment ℝ _ _))
          · exact Or.inl (Or.inl hseg)
          · rw [segment_symm ℝ] at hseg; exact Or.inr hseg
          · rw [segment_symm ℝ] at hseg; exact Or.inl (Or.inl hseg)
          · rw [segment_same ℝ, Set.mem_singleton_iff] at hseg; subst hseg
            exact Or.inl (Or.inr (left_mem_segment ℝ _ _))
          · exact Or.inl (Or.inr hseg)
          · exact Or.inr hseg
          · rw [segment_symm ℝ] at hseg; exact Or.inl (Or.inr hseg)
          · rw [segment_same ℝ, Set.mem_singleton_iff] at hseg; subst hseg
            exact Or.inr (left_mem_segment ℝ _ _)
      have hInt_eq : triInt2D Δ₁ = triInt2D Δ₂ := by
        unfold triInt2D triHull2D
        change convexHull ℝ (tri2Verts Δ₁) \ triEdges2D Δ₁ =
          convexHull ℝ (tri2Verts Δ₂) \ triEdges2D Δ₂
        rw [hEdges_char Δ₁, hEdges_char Δ₂, hVerts]
      have hDet1 : 0 < det2D (Δ₁.2.1 - Δ₁.1) (Δ₁.2.2 - Δ₁.1) := hBaseTri.2.2.2.2.2.1 Δ₁ hΔ₁
      let q_c : ℝ × ℝ := (1 / 3 : ℝ) • Δ₁.1 + (1 / 3 : ℝ) • Δ₁.2.1 + (1 / 3 : ℝ) • Δ₁.2.2
      have hqc_hull : q_c ∈ triHull2D Δ₁ := by
        refine mem_convexHull_of_exists_fintype ![(1 / 3 : ℝ), 1 / 3, 1 / 3] ![Δ₁.1, Δ₁.2.1, Δ₁.2.2]
          ?_ ?_ ?_ ?_
        · intro i; fin_cases i <;> norm_num
        · rw [Fin.sum_univ_three]; norm_num
        · intro i; fin_cases i <;> simp
        · rw [Fin.sum_univ_three]; rfl
      have hqc_not_edge : q_c ∉ triEdges2D Δ₁ := by
        rintro ((h12 | h23) | h31)
        · rw [segment_eq_image ℝ] at h12
          rcases h12 with ⟨t, _, ht_eq⟩
          have hd0 : det2D (Δ₁.2.1 - Δ₁.1) (q_c - Δ₁.1) = 0 := by
            rw [← ht_eq]; dsimp [det2D]; ring
          have hd_pos : det2D (Δ₁.2.1 - Δ₁.1) (q_c - Δ₁.1) =
              det2D (Δ₁.2.1 - Δ₁.1) (Δ₁.2.2 - Δ₁.1) / 3 := by
            dsimp [q_c, det2D]; ring
          linarith
        · rw [segment_eq_image ℝ] at h23
          rcases h23 with ⟨t, _, ht_eq⟩
          have hd0 : det2D (Δ₁.2.2 - Δ₁.2.1) (q_c - Δ₁.2.1) = 0 := by
            rw [← ht_eq]; dsimp [det2D]; ring
          have hd_pos : det2D (Δ₁.2.2 - Δ₁.2.1) (q_c - Δ₁.2.1) =
              det2D (Δ₁.2.1 - Δ₁.1) (Δ₁.2.2 - Δ₁.1) / 3 := by
            dsimp [q_c, det2D]; ring
          linarith
        · rw [segment_eq_image ℝ] at h31
          rcases h31 with ⟨t, _, ht_eq⟩
          have hd0 : det2D (Δ₁.1 - Δ₁.2.2) (q_c - Δ₁.2.2) = 0 := by
            rw [← ht_eq]; dsimp [det2D]; ring
          have hd_pos : det2D (Δ₁.1 - Δ₁.2.2) (q_c - Δ₁.2.2) =
              det2D (Δ₁.2.1 - Δ₁.1) (Δ₁.2.2 - Δ₁.1) / 3 := by
            dsimp [q_c, det2D]; ring
          linarith
      have hqc_int1 : q_c ∈ triInt2D Δ₁ := ⟨hqc_hull, hqc_not_edge⟩
      have hqc_int2 : q_c ∈ triInt2D Δ₂ := hInt_eq ▸ hqc_int1
      obtain ⟨i₁, hi₁_lt, rfl⟩ := List.mem_iff_getElem.mp hΔ₁
      obtain ⟨i₂, hi₂_lt, rfl⟩ := List.mem_iff_getElem.mp hΔ₂
      have hi_ne : i₁ ≠ i₂ := fun h => by subst h; exact hne rfl
      have hPair := List.pairwise_iff_getElem.mp hBaseTri.2.2.2.2.2.2.1
      rcases lt_or_gt_of_ne hi_ne with hlt | hgt
      · exact Set.disjoint_left.mp (hPair i₁ i₂ hi₁_lt hi₂_lt hlt) hqc_int1 hqc_int2
      · exact Set.disjoint_left.mp (hPair i₂ i₁ hi₂_lt hi₁_lt hgt) hqc_int2 hqc_int1

    let S_face : Fin M_s → Set R3 := fun m =>
      {mkCubePt (u_base (owner m)) 0, mkCubePt (v_out (owner m)) 0, W_top m}
    let V_tet : Fin M_s → Set R3 := fun m => tetVertSet3 (T_of m)

    have hWz_ne : ∀ m : Fin M_s, (W_top m) 2 ≠ 0 := by
      intro m h0
      have hp := (hBundle.2.2.2.2.1 m).1
      dsimp only at hp
      rw [h0, mul_zero] at hp
      exact lt_irrefl 0 hp

    have hFace_distinct : ∀ m : Fin M_s,
        mkCubePt (u_base (owner m)) 0 ≠ mkCubePt (v_out (owner m)) 0 ∧
        mkCubePt (u_base (owner m)) 0 ≠ W_top m ∧
        mkCubePt (v_out (owner m)) 0 ≠ W_top m := by
      intro m
      refine ⟨?_, ?_, ?_⟩
      · intro h
        have hxy : projXY (mkCubePt (u_base (owner m)) 0) = projXY (mkCubePt (v_out (owner m)) 0) :=
          congrArg projXY h
        have hp_eq : u_base (owner m) = v_out (owner m) := by
          ext <;> [exact congrArg Prod.fst hxy; exact congrArg Prod.snd hxy]
        exact hVout_not_C2 (owner m) (hp_eq ▸ hUbase_C2 (owner m))
      · intro h
        have hz : (mkCubePt (u_base (owner m)) 0) 2 = (W_top m) 2 := congrArg (fun x => x 2) h
        exact hWz_ne m hz.symm
      · intro h
        have hz : (mkCubePt (v_out (owner m)) 0) 2 = (W_top m) 2 := congrArg (fun x => x 2) h
        exact hWz_ne m hz.symm

    have hFace_inj : ∀ a b : Fin M_s, S_face a = S_face b → a = b := by
      intro a b hEq
      have hUa_mem : mkCubePt (u_base (owner a)) 0 ∈ S_face b := by
        rw [← hEq]; exact Or.inl rfl
      have hVa_mem : mkCubePt (v_out (owner a)) 0 ∈ S_face b := by
        rw [← hEq]; exact Or.inr (Or.inl rfl)
      have hWa_mem : W_top a ∈ S_face b := by
        rw [← hEq]; exact Or.inr (Or.inr rfl)
      have hu_eq : u_base (owner a) = u_base (owner b) := by
        rcases hUa_mem with h | h | h
        · have hxy := congrArg projXY h
          ext <;> [exact congrArg Prod.fst hxy; exact congrArg Prod.snd hxy]
        · exfalso
          have hxy := congrArg projXY h
          have hp : u_base (owner a) = v_out (owner b) := by
            ext <;> [exact congrArg Prod.fst hxy; exact congrArg Prod.snd hxy]
          exact hVout_not_C2 (owner b) (hp ▸ hUbase_C2 (owner a))
        · exfalso
          exact hWz_ne b (congrArg (fun x => x 2) h).symm
      have hv_eq : v_out (owner a) = v_out (owner b) := by
        rcases hVa_mem with h | h | h
        · exfalso
          have hxy := congrArg projXY h
          have hp : v_out (owner a) = u_base (owner b) := by
            ext <;> [exact congrArg Prod.fst hxy; exact congrArg Prod.snd hxy]
          exact hVout_not_C2 (owner a) (hp.symm ▸ hUbase_C2 (owner b))
        · have hxy := congrArg projXY h
          ext <;> [exact congrArg Prod.fst hxy; exact congrArg Prod.snd hxy]
        · exfalso
          exact hWz_ne b (congrArg (fun x => x 2) h).symm
      have hW_eq : W_top a = W_top b := by
        rcases hWa_mem with h | h | h
        · exfalso; exact hWz_ne a (congrArg (fun x => x 2) h)
        · exfalso; exact hWz_ne a (congrArg (fun x => x 2) h)
        · exact h
      have hown_eq : owner a = owner b := by
        apply hRad_inj
        rw [hu_eq, hv_eq]
      exact hBundle.2.2.2.1 a b hown_eq hW_eq

    have hVtet_inj : ∀ m₁ m₂ : Fin M_s, V_tet m₁ = V_tet m₂ → m₁ = m₂ := by
      intro m₁ m₂ hV_eq
      have hZ0_proj : ∀ m : Fin M_s,
          projXY '' {x ∈ V_tet m | x 2 = 0} =
            if m = lastIdx (owner m) then tri2Verts (Δ_ring (owner m))
            else {u_base (owner m), v_out (owner m)} := by
        intro m
        have hm_s := hBundle.2.2.2.2.1 m
        dsimp only at hm_s
        by_cases hm_last : m = lastIdx (owner m)
        · rw [if_pos hm_last]
          obtain ⟨_, _, htv⟩ := hm_s.2.2.2.2.1 hm_last
          have hap_ne : (mainApex (Δ_ring (owner m))) 2 ≠ 0 := by
            have hp := (hMesh.2.2.2.2.2.2.2.1 (Δ_ring (owner m)) (hRing_k (owner m)).2.2.1).1
            intro h0; rw [h0, mul_zero] at hp; exact lt_irrefl 0 hp
          ext p
          dsimp only [V_tet]
          simp only [htv, tri2Verts, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨x, ⟨rfl | rfl | rfl | rfl, hz0⟩, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact absurd hz0 hap_ne
          · rintro (rfl | rfl | rfl)
            · exact ⟨mkCubePt (Δ_ring (owner m)).1 0, ⟨Or.inl rfl, rfl⟩, rfl⟩
            · exact ⟨mkCubePt (Δ_ring (owner m)).2.1 0, ⟨Or.inr (Or.inl rfl), rfl⟩, rfl⟩
            · exact ⟨mkCubePt (Δ_ring (owner m)).2.2 0, ⟨Or.inr (Or.inr (Or.inl rfl)), rfl⟩, rfl⟩
        · rw [if_neg hm_last]
          obtain ⟨_, htv⟩ := hm_s.2.2.2.2.2 hm_last
          let mp1 : Fin M_s := ⟨(m.val + 1) % M_s, Nat.mod_lt _ h0_Ms⟩
          ext p
          dsimp only [V_tet]
          simp only [htv, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨x, ⟨rfl | rfl | rfl | rfl, hz0⟩, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd hz0 (hWz_ne m)
            · exact absurd hz0 (hWz_ne mp1)
          · rintro (rfl | rfl)
            · exact ⟨mkCubePt (u_base (owner m)) 0, ⟨Or.inl rfl, rfl⟩, rfl⟩
            · exact ⟨mkCubePt (v_out (owner m)) 0, ⟨Or.inr (Or.inl rfl), rfl⟩, rfl⟩

      have hZ0_eq : projXY '' {x ∈ V_tet m₁ | x 2 = 0} = projXY '' {x ∈ V_tet m₂ | x 2 = 0} := by
        rw [hV_eq]
      rw [hZ0_proj m₁, hZ0_proj m₂] at hZ0_eq

      have hNo_3_eq_2 : ∀ (k_tri k_ed : Fin M₀),
          tri2Verts (Δ_ring k_tri) ≠ ({u_base k_ed, v_out k_ed} : Set (ℝ × ℝ)) := by
        intro k_tri k_ed hbad
        let Δ := Δ_ring k_tri
        have hDet_Δ : 0 < det2D (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1) :=
          hBaseTri.2.2.2.2.2.1 Δ (hRing_k k_tri).2.2.1
        have h12 : Δ.1 ≠ Δ.2.1 := fun h => by rw [h, sub_self] at hDet_Δ; simp [det2D] at hDet_Δ
        have h13 : Δ.1 ≠ Δ.2.2 := fun h => by rw [h, sub_self] at hDet_Δ; simp [det2D] at hDet_Δ
        have h23 : Δ.2.1 ≠ Δ.2.2 := fun h => by
          rw [h] at hDet_Δ
          have h0 : det2D (Δ.2.2 - Δ.1) (Δ.2.2 - Δ.1) = 0 := by dsimp [det2D]; ring
          linarith
        have hm1 : Δ.1 ∈ ({u_base k_ed, v_out k_ed} : Set _) := hbad ▸ Or.inl rfl
        have hm2 : Δ.2.1 ∈ ({u_base k_ed, v_out k_ed} : Set _) := hbad ▸ Or.inr (Or.inl rfl)
        have hm3 : Δ.2.2 ∈ ({u_base k_ed, v_out k_ed} : Set _) := hbad ▸ Or.inr (Or.inr rfl)
        rcases hm1 with e1 | e1 <;> rcases hm2 with e2 | e2 <;> rcases hm3 with e3 | e3
        · exact h12 (e1.trans e2.symm)
        · exact h12 (e1.trans e2.symm)
        · exact h13 (e1.trans e3.symm)
        · exact h23 (e2.trans e3.symm)
        · exact h23 (e2.trans e3.symm)
        · exact h13 (e1.trans e3.symm)
        · exact h12 (e1.trans e2.symm)
        · exact h12 (e1.trans e2.symm)

      by_cases hl1 : m₁ = lastIdx (owner m₁) <;> by_cases hl2 : m₂ = lastIdx (owner m₂)
      · rw [if_pos hl1, if_pos hl2] at hZ0_eq
        have hΔ_eq := hTri_eq_of_verts (Δ_ring (owner m₁)) (hRing_k (owner m₁)).2.2.1
          (Δ_ring (owner m₂)) (hRing_k (owner m₂)).2.2.1 hZ0_eq
        have hown_eq := hInj_Δring hΔ_eq
        rw [hl1, hl2, hown_eq]
      · rw [if_pos hl1, if_neg hl2] at hZ0_eq
        exact absurd hZ0_eq (hNo_3_eq_2 (owner m₁) (owner m₂))
      · rw [if_neg hl1, if_pos hl2] at hZ0_eq
        exact absurd hZ0_eq.symm (hNo_3_eq_2 (owner m₂) (owner m₁))
      · rw [if_neg hl1, if_neg hl2] at hZ0_eq
        have hown_eq : owner m₁ = owner m₂ := hRad_inj (owner m₁) (owner m₂) hZ0_eq
        let k := owner m₁
        have hCB := hBundle.2.2.1
        have hm1_le : m₁.val ≤ (lastIdx k).val := (((hCB.2.1 k).2 m₁).mp rfl).2
        have hm2_le : m₂.val ≤ (lastIdx k).val := (((hCB.2.1 k).2 m₂).mp hown_eq.symm).2
        have hm1_lt_last : m₁.val < (lastIdx k).val :=
          lt_of_le_of_ne hm1_le (fun hv => hl1 (Fin.ext hv))
        have hm2_lt_last : m₂.val < (lastIdx k).val :=
          lt_of_le_of_ne hm2_le (fun hv => hl2 (hown_eq ▸ Fin.ext hv))
        let mp1₁ : Fin M_s := ⟨(m₁.val + 1) % M_s, Nat.mod_lt _ h0_Ms⟩
        let mp1₂ : Fin M_s := ⟨(m₂.val + 1) % M_s, Nat.mod_lt _ h0_Ms⟩
        have hmp1₁_val : mp1₁.val = m₁.val + 1 :=
          Nat.mod_eq_of_lt (lt_of_le_of_lt hm1_lt_last (lastIdx k).isLt)
        have hmp1₂_val : mp1₂.val = m₂.val + 1 :=
          Nat.mod_eq_of_lt (lt_of_le_of_lt hm2_lt_last (lastIdx k).isLt)
        obtain ⟨hown_mp1₁, _⟩ := (hBundle.2.2.2.2.1 m₁).2.2.2.2.2 hl1
        obtain ⟨hown_mp1₂_r, _⟩ := (hBundle.2.2.2.2.1 m₂).2.2.2.2.2 hl2
        have hown_mp1₂ : owner mp1₂ = k := hown_mp1₂_r.trans hown_eq.symm
        have hTop_eq : {x ∈ V_tet m₁ | x 2 ≠ 0} = {x ∈ V_tet m₂ | x 2 ≠ 0} := by rw [hV_eq]
        have hTop_set : ∀ (m : Fin M_s) (hm_nl : m ≠ lastIdx (owner m)),
            let mp1 : Fin M_s := ⟨(m.val + 1) % M_s, Nat.mod_lt _ h0_Ms⟩
            {x ∈ V_tet m | x 2 ≠ 0} = {W_top m, W_top mp1} := by
          intro m hm_nl mp1
          obtain ⟨_, htv⟩ := (hBundle.2.2.2.2.1 m).2.2.2.2.2 hm_nl
          ext x
          dsimp only [V_tet]
          simp only [htv, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, hzne⟩
            · exact absurd rfl hzne
            · exact absurd rfl hzne
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hWz_ne m⟩
            · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hWz_ne mp1⟩
        rw [hTop_set m₁ hl1, hTop_set m₂ hl2] at hTop_eq
        have hW1_in : W_top m₁ ∈ ({W_top m₂, W_top mp1₂} : Set R3) := hTop_eq ▸ Or.inl rfl
        have hWmp1_in : W_top mp1₁ ∈ ({W_top m₂, W_top mp1₂} : Set R3) := hTop_eq ▸ Or.inr rfl
        rcases hW1_in with hw1 | hw1
        · exact hBundle.2.2.2.1 m₁ m₂ hown_eq hw1
        · rcases hWmp1_in with hw2 | hw2
          · have he1 : m₁ = mp1₂ := hBundle.2.2.2.1 m₁ mp1₂ (hown_mp1₂.symm) hw1
            have he2 : mp1₁ = m₂ := hBundle.2.2.2.1 mp1₁ m₂ (hown_mp1₁.trans hown_eq) hw2
            have hv1 := congrArg Fin.val he1
            have hv2 := congrArg Fin.val he2
            omega
          · have he : mp1₁ = mp1₂ := hBundle.2.2.2.1 mp1₁ mp1₂ (hown_mp1₁.trans hown_mp1₂.symm) hw2
            have hv := congrArg Fin.val he
            apply Fin.ext; omega

    have hFace_union_tet : ∀ m : Fin M_s,
        let mp1 : Fin M_s := ⟨(m.val + 1) % M_s, Nat.mod_lt _ h0_Ms⟩
        S_face m ∪ S_face mp1 = V_tet m := by
      intro m mp1
      have hm_s := hBundle.2.2.2.2.1 m
      dsimp only at hm_s
      apply Set.Subset.antisymm
      · exact Set.union_subset hm_s.2.2.1 hm_s.2.2.2.1
      · by_cases hm_last : m = lastIdx (owner m)
        · obtain ⟨hW0, _, htv⟩ := hm_s.2.2.2.2.1 hm_last
          have hCB := hBundle.2.2.1
          let k0 := owner m
          have hk0_lt : k0.val < M₀ := k0.isLt
          let kp1 : Fin M₀ := ⟨(k0.val + 1) % M₀, Nat.mod_lt _ h0_M0⟩
          have hmp1_eq : mp1 = firstIdx kp1 := by
            apply Fin.ext
            dsimp only [mp1, kp1]
            rw [hm_last]
            by_cases hk1 : k0.val + 1 < M₀
            · have hmod : (k0.val + 1) % M₀ = k0.val + 1 := Nat.mod_eq_of_lt hk1
              have hstep := hCB.2.2.2.1 k0 hk1
              have hlt_Ms : (lastIdx k0).val + 1 < M_s := by
                rw [hstep]; exact (firstIdx ⟨k0.val + 1, hk1⟩).isLt
              rw [Nat.mod_eq_of_lt hlt_Ms, hstep]
              congr 2; exact Fin.ext hmod.symm
            · have hk_top_val : k0.val = M₀ - 1 := by omega
              have hk_top : k0 = ⟨M₀ - 1, Nat.sub_lt h0_M0 Nat.zero_lt_one⟩ := Fin.ext hk_top_val
              have hlast_Ms : (lastIdx k0).val + 1 = M_s := by
                rw [hk_top]; exact hCB.2.2.2.2 h0_M0
              have hkp1_val : (k0.val + 1) % M₀ = 0 := by
                rw [show k0.val + 1 = M₀ by omega, Nat.mod_self]
              have hkp1_0 : (⟨(k0.val + 1) % M₀, Nat.mod_lt _ h0_M0⟩ : Fin M₀) = ⟨0, h0_M0⟩ :=
                Fin.ext hkp1_val
              rw [hlast_Ms, Nat.mod_self, hkp1_0, hCB.2.2.1 h0_M0]
          have hown_mp1 : owner mp1 = kp1 := by
            rw [hmp1_eq]
            exact ((hCB.2.1 kp1).2 (firstIdx kp1)).mpr ⟨le_rfl, (hCB.2.1 kp1).1⟩
          have hk0_dichot := (hRing_k k0).2.2.2.2.2
          have hTri_mem_union : ∀ p ∈ tri2Verts (Δ_ring k0),
              mkCubePt p 0 ∈ S_face m ∪ S_face mp1 := by
            intro p hp_mem
            rcases hk0_dichot with ⟨_, _, htri⟩ | ⟨_, _, htri⟩ <;> rw [htri] at hp_mem
            · rcases hp_mem with rfl | rfl | rfl
              · exact Or.inl (Or.inl rfl)
              · exact Or.inl (Or.inr (Or.inl rfl))
              · right; dsimp only [S_face]; rw [hown_mp1]; exact Or.inr (Or.inl rfl)
            · rcases hp_mem with rfl | rfl | rfl
              · exact Or.inl (Or.inl rfl)
              · right; dsimp only [S_face]; rw [hown_mp1]; exact Or.inl rfl
              · exact Or.inl (Or.inr (Or.inl rfl))
          intro x hx
          dsimp only [V_tet] at hx
          rw [htv] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact hTri_mem_union (Δ_ring k0).1 (Or.inl rfl)
          · exact hTri_mem_union (Δ_ring k0).2.1 (Or.inr (Or.inl rfl))
          · exact hTri_mem_union (Δ_ring k0).2.2 (Or.inr (Or.inr rfl))
          · left; dsimp only [S_face]; rw [← hW0]; exact Or.inr (Or.inr rfl)
        · obtain ⟨_, htv⟩ := hm_s.2.2.2.2.2 hm_last
          intro x hx
          dsimp only [V_tet] at hx
          rw [htv] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inl (Or.inr (Or.inr rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))

    let Y_pt : Fin M_s → R3 := fun m =>
      shwSlicePt3D σ_side sgn Φ₂₁ (u_base (owner m)) (v_out (owner m)) (W_top m) τ c

    have hY_z : ∀ m : Fin M_s, (Y_pt m) 2 = sgn * τ := by
      intro m
      have hW2_ne := hWz_ne m
      dsimp only [Y_pt]
      unfold shwSlicePt3D
      change (1 - _ - τ / (sgn * (W_top m) 2)) * (mkCubePt (u_base (owner m)) 0) 2 +
        _ * (mkCubePt (v_out (owner m)) 0) 2 + (τ / (sgn * (W_top m) 2)) * (W_top m) 2 = sgn * τ
      have hm0 : (mkCubePt (u_base (owner m)) 0) 2 = 0 := rfl
      have hm1 : (mkCubePt (v_out (owner m)) 0) 2 = 0 := rfl
      rw [hm0, hm1, mul_zero, mul_zero, zero_add, zero_add]
      field_simp [hsgn_ne, hW2_ne]
      rw [hsgn_pow, mul_one]

    have hY_mk : ∀ m : Fin M_s, mkCubePt (Q_fn m) (sgn * τ) = Y_pt m := by
      intro m
      ext i
      fin_cases i
      · rfl
      · rfl
      · exact (hY_z m).symm

    have hFace_weights_in_tet : ∀ (m m' : Fin M_s),
        S_face m' ⊆ V_tet m →
        let T := T_of m
        let a_m : Fin 4 → R3 := ![T.1, T.2.1, T.2.2.1, T.2.2.2]
        ∃ μ : Fin 4 → ℝ,
          (∀ r : Fin 4, 0 ≤ μ r) ∧
          ∑ r : Fin 4, μ r = 1 ∧
          ∑ r : Fin 4, μ r • a_m r = Y_pt m' ∧
          ∀ r : Fin 4, 0 < μ r ↔ a_m r ∈ S_face m' := by
      intro m m' hSub T a_m
      have hT_mem : T ∈ tets := (hBundle.2.2.2.2.1 m).2.1
      have hDet_T : 0 < tetDet T := (hMesh.2.2.1 T hT_mem).1
      have hRange_am : tetVertSet3 T = Set.range a_m := hRange_tet T
      obtain ⟨hInj_am, _, _, _⟩ := (hMinFace T hDet_T).2.2 a_m hRange_am
      let U := mkCubePt (u_base (owner m')) 0
      let V := mkCubePt (v_out (owner m')) 0
      let W := W_top m'
      have hU_in : U ∈ Set.range a_m := by rw [← hRange_am]; exact hSub (Or.inl rfl)
      have hV_in : V ∈ Set.range a_m := by rw [← hRange_am]; exact hSub (Or.inr (Or.inl rfl))
      have hW_in : W ∈ Set.range a_m := by rw [← hRange_am]; exact hSub (Or.inr (Or.inr rfl))
      obtain ⟨rU, hrU⟩ := hU_in
      obtain ⟨rV, hrV⟩ := hV_in
      obtain ⟨rW, hrW⟩ := hW_in
      obtain ⟨hα, hβ, hγ⟩ := hPos_bary m'
      dsimp only at hα hβ hγ
      set γ := τ / (sgn * (W 2))
      set β := (c - γ * (σ_side * (Φ₂₁ W) 2)) / (σ_side * (Φ₂₁ V) 2)
      set α := 1 - β - γ
      let μ : Fin 4 → ℝ := fun r =>
        (if r = rU then α else 0) + (if r = rV then β else 0) + (if r = rW then γ else 0)
      refine ⟨μ, ?_, ?_, ?_, ?_⟩
      · intro r
        dsimp only [μ]
        split_ifs <;> linarith
      · dsimp only [μ]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        dsimp only [α]; ring
      · dsimp only [μ, Y_pt]
        simp only [add_smul, ite_smul, zero_smul, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, hrU, hrV, hrW]
        rfl
      · intro r
        constructor
        · intro hpos
          by_contra hnot
          have hneU : r ≠ rU := fun h => hnot (Or.inl (h ▸ hrU))
          have hneV : r ≠ rV := fun h => hnot (Or.inr (Or.inl (h ▸ hrV)))
          have hneW : r ≠ rW := fun h => hnot (Or.inr (Or.inr (h ▸ hrW)))
          dsimp only [μ] at hpos
          rw [if_neg hneU, if_neg hneV, if_neg hneW] at hpos
          linarith
        · rintro (hU | hV | hW)
          · have hr : r = rU := hInj_am (hU.trans hrU.symm)
            subst hr; dsimp only [μ]; rw [if_pos rfl]; split_ifs <;> linarith
          · have hr : r = rV := hInj_am (hV.trans hrV.symm)
            subst hr; dsimp only [μ]; rw [if_pos rfl]; split_ifs <;> linarith
          · have hr : r = rW := hInj_am (hW.trans hrW.symm)
            subst hr; dsimp only [μ]; rw [if_pos rfl]; split_ifs <;> linarith

    have hVtet_eq_of_sub : ∀ m₁ m₂ : Fin M_s, V_tet m₁ ⊆ V_tet m₂ → V_tet m₁ = V_tet m₂ := by
      intro m₁ m₂ hSub
      apply Set.Subset.antisymm hSub
      let T₁ := T_of m₁
      let T₂ := T_of m₂
      let a₁ : Fin 4 → R3 := ![T₁.1, T₁.2.1, T₁.2.2.1, T₁.2.2.2]
      let a₂ : Fin 4 → R3 := ![T₂.1, T₂.2.1, T₂.2.2.1, T₂.2.2.2]
      have hR1 : tetVertSet3 T₁ = Set.range a₁ := hRange_tet T₁
      have hR2 : tetVertSet3 T₂ = Set.range a₂ := hRange_tet T₂
      have hDet1 : 0 < tetDet T₁ := (hMesh.2.2.1 T₁ (hBundle.2.2.2.2.1 m₁).2.1).1
      obtain ⟨hInj1, _, _, _⟩ := (hMinFace T₁ hDet1).2.2 a₁ hR1
      have hEx : ∀ i : Fin 4, ∃ j : Fin 4, a₂ j = a₁ i := by
        intro i
        have hm1 : a₁ i ∈ V_tet m₁ := by
          dsimp only [V_tet]; rw [hR1]; exact Set.mem_range_self i
        have hm2 : a₁ i ∈ Set.range a₂ := by
          rw [← hR2]; exact hSub hm1
        exact hm2
      let g : Fin 4 → Fin 4 := fun i => Classical.choose (hEx i)
      have hg : ∀ i : Fin 4, a₂ (g i) = a₁ i := fun i => Classical.choose_spec (hEx i)
      have hInj_g : Function.Injective g := fun i₁ i₂ h =>
        hInj1 ((hg i₁).symm.trans ((congrArg a₂ h).trans (hg i₂)))
      have hBij_g : Function.Bijective g :=
        (Fintype.bijective_iff_injective_and_card g).mpr ⟨hInj_g, rfl⟩
      intro y hy
      dsimp only [V_tet] at hy ⊢
      rw [hR2] at hy
      rcases hy with ⟨j, rfl⟩
      obtain ⟨i, rfl⟩ := hBij_g.2 j
      rw [hg i, hR1]
      exact Set.mem_range_self i

    have hY_mem_cell : ∀ m : Fin M_s,
        let mp1 : Fin M_s := ⟨(m.val + 1) % M_s, Nat.mod_lt _ h0_Ms⟩
        Y_pt m ∈ polyCellSet (tetCell (T_of m)) ∧
        Y_pt mp1 ∈ polyCellSet (tetCell (T_of m)) := by
      intro m mp1
      have hm_s := hBundle.2.2.2.2.1 m
      have hDet : 0 < tetDet (T_of m) := (hMesh.2.2.1 (T_of m) hm_s.2.1).1
      rw [(hMinFace (T_of m) hDet).1]
      obtain ⟨μ0, hμ0_nn, hμ0_sum, hμ0_eq, hμ0_supp⟩ := hFace_weights_in_tet m m hm_s.2.2.1
      obtain ⟨μ1, hμ1_nn, hμ1_sum, hμ1_eq, hμ1_supp⟩ := hFace_weights_in_tet m mp1 hm_s.2.2.2.1
      let T := T_of m
      let a_m : Fin 4 → R3 := ![T.1, T.2.1, T.2.2.1, T.2.2.2]
      have hR : tetVertSet3 T = Set.range a_m := hRange_tet T
      obtain ⟨_, _, _, hMin_iff⟩ := (hMinFace T hDet).2.2 a_m hR
      refine ⟨?_, ?_⟩
      · rw [← hμ0_eq]
        exact (hMin_iff (tetVertSet3 T) Set.Subset.rfl μ0 hμ0_nn hμ0_sum).mpr
          fun r hr => hm_s.2.2.1 ((hμ0_supp r).mp hr)
      · rw [← hμ1_eq]
        exact (hMin_iff (tetVertSet3 T) Set.Subset.rfl μ1 hμ1_nn hμ1_sum).mpr
          fun r hr => hm_s.2.2.2.1 ((hμ1_supp r).mp hr)

    have hInj_Qfn : Function.Injective Q_fn := by
      intro m₁ m₂ hQ_eq
      have hY_eq : Y_pt m₁ = Y_pt m₂ := by
        rw [← hY_mk m₁, ← hY_mk m₂, hQ_eq]
      by_contra hne
      have hInter_mem : Y_pt m₁ ∈ polyCellSet (tetCell (T_of m₁)) ∩ polyCellSet (tetCell (T_of m₂)) :=
        ⟨(hY_mem_cell m₁).1, hY_eq ▸ (hY_mem_cell m₂).1⟩
      rw [hMesh.2.2.2.2.1 (T_of m₁) (hBundle.2.2.2.2.1 m₁).2.1
            (T_of m₂) (hBundle.2.2.2.2.1 m₂).2.1] at hInter_mem
      have hSupp_sub : ∀ (a b : Fin M_s),
          Y_pt a ∈ convexHull ℝ (V_tet a ∩ V_tet b) → S_face a ⊆ V_tet a ∩ V_tet b := by
        intro a b hYa
        let T := T_of a
        let a_m : Fin 4 → R3 := ![T.1, T.2.1, T.2.2.1, T.2.2.2]
        have hR : tetVertSet3 T = Set.range a_m := hRange_tet T
        have hDet : 0 < tetDet T := (hMesh.2.2.1 T (hBundle.2.2.2.2.1 a).2.1).1
        obtain ⟨_, _, _, hMin_iff⟩ := (hMinFace T hDet).2.2 a_m hR
        obtain ⟨μ, hμ_nn, hμ_sum, hμ_eq, hμ_supp⟩ :=
          hFace_weights_in_tet a a (hBundle.2.2.2.2.1 a).2.2.1
        rw [← hμ_eq] at hYa
        have hall := (hMin_iff (V_tet a ∩ V_tet b) Set.inter_subset_left μ hμ_nn hμ_sum).mp hYa
        intro x hx
        have hx_r : x ∈ Set.range a_m := by
          rw [← hR]; exact (hBundle.2.2.2.2.1 a).2.2.1 hx
        obtain ⟨r, rfl⟩ := hx_r
        exact hall r ((hμ_supp r).mpr hx)
      have hSub1 : S_face m₁ ⊆ V_tet m₁ ∩ V_tet m₂ := hSupp_sub m₁ m₂ hInter_mem
      have hInter_symm : Y_pt m₂ ∈ convexHull ℝ (V_tet m₂ ∩ V_tet m₁) := by
        rw [Set.inter_comm, ← hY_eq]; exact hInter_mem
      have hSub2 : S_face m₂ ⊆ V_tet m₂ ∩ V_tet m₁ := hSupp_sub m₂ m₁ hInter_symm
      let T₁ := T_of m₁
      let a₁ : Fin 4 → R3 := ![T₁.1, T₁.2.1, T₁.2.2.1, T₁.2.2.2]
      have hR1 : tetVertSet3 T₁ = Set.range a₁ := hRange_tet T₁
      have hDet1 : 0 < tetDet T₁ := (hMesh.2.2.1 T₁ (hBundle.2.2.2.2.1 m₁).2.1).1
      obtain ⟨hInj1, _, _, _⟩ := (hMinFace T₁ hDet1).2.2 a₁ hR1
      let _ : DecidableEq R3 := Classical.decEq R3
      let I₁ : Finset (Fin 4) := Finset.univ.filter (fun r : Fin 4 => a₁ r ∈ S_face m₁)
      let I₂ : Finset (Fin 4) := Finset.univ.filter (fun r : Fin 4 => a₁ r ∈ S_face m₂)
      have hCard_3 : ∀ (m : Fin M_s) (hS_sub : S_face m ⊆ V_tet m₁),
          (Finset.univ.filter (fun r : Fin 4 => a₁ r ∈ S_face m)).card = 3 := by
        intro m hS_sub
        have hU_in : mkCubePt (u_base (owner m)) 0 ∈ Set.range a₁ := by
          rw [← hR1]; exact hS_sub (Or.inl rfl)
        have hV_in : mkCubePt (v_out (owner m)) 0 ∈ Set.range a₁ := by
          rw [← hR1]; exact hS_sub (Or.inr (Or.inl rfl))
        have hW_in : W_top m ∈ Set.range a₁ := by
          rw [← hR1]; exact hS_sub (Or.inr (Or.inr rfl))
        obtain ⟨rU, hrU⟩ := hU_in
        obtain ⟨rV, hrV⟩ := hV_in
        obtain ⟨rW, hrW⟩ := hW_in
        obtain ⟨hUV, hUW, hVW⟩ := hFace_distinct m
        have hrUV : rU ≠ rV := fun h => hUV (hrU.symm.trans ((congrArg a₁ h).trans hrV))
        have hrUW : rU ≠ rW := fun h => hUW (hrU.symm.trans ((congrArg a₁ h).trans hrW))
        have hrVW : rV ≠ rW := fun h => hVW (hrV.symm.trans ((congrArg a₁ h).trans hrW))
        have hFin_eq : Finset.univ.filter (fun r : Fin 4 => a₁ r ∈ S_face m) = {rU, rV, rW} := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_face,
            Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
          rw [← hrU, ← hrV, ← hrW, hInj1.eq_iff, hInj1.eq_iff, hInj1.eq_iff]
        rw [hFin_eq]
        simp [hrUV, hrUW, hrVW]
      have hC1 : I₁.card = 3 := hCard_3 m₁ (fun x hx => (hSub1 hx).1)
      have hC2 : I₂.card = 3 := hCard_3 m₂ (fun x hx => (hSub2 hx).2)
      have hI_ne : I₁ ≠ I₂ := by
        intro hI_eq
        apply hne
        apply hFace_inj
        ext x
        constructor
        · intro hx
          have hx_r : x ∈ Set.range a₁ := by rw [← hR1]; exact (hSub1 hx).1
          obtain ⟨r, rfl⟩ := hx_r
          have hr1 : r ∈ I₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hx⟩
          rw [hI_eq] at hr1
          exact (Finset.mem_filter.mp hr1).2
        · intro hx
          have hx_r : x ∈ Set.range a₁ := by rw [← hR1]; exact (hSub2 hx).2
          obtain ⟨r, rfl⟩ := hx_r
          have hr2 : r ∈ I₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hx⟩
          rw [← hI_eq] at hr2
          exact (Finset.mem_filter.mp hr2).2
      have hUnion_univ : I₁ ∪ I₂ = Finset.univ := by
        by_contra hnot_u
        have hex : ∃ r : Fin 4, r ∉ I₁ ∪ I₂ := by
          by_contra hall
          apply hnot_u
          apply Finset.eq_univ_iff_forall.mpr
          intro r
          by_contra hr; exact hall ⟨r, hr⟩
        rcases hex with ⟨r₀, hr₀⟩
        have h1_sub : I₁ ⊆ Finset.univ.erase r₀ := fun r hr =>
          Finset.mem_erase.mpr ⟨fun heq => hr₀ (heq ▸ Finset.mem_union_left _ hr), Finset.mem_univ r⟩
        have h2_sub : I₂ ⊆ Finset.univ.erase r₀ := fun r hr =>
          Finset.mem_erase.mpr ⟨fun heq => hr₀ (heq ▸ Finset.mem_union_right _ hr), Finset.mem_univ r⟩
        have hcard_er : (Finset.univ.erase r₀).card = 3 := by simp
        have he1 : I₁ = Finset.univ.erase r₀ :=
          Finset.eq_of_subset_of_card_le h1_sub (by omega)
        have he2 : I₂ = Finset.univ.erase r₀ :=
          Finset.eq_of_subset_of_card_le h2_sub (by omega)
        exact hI_ne (he1.trans he2.symm)
      have hV1_sub_V2 : V_tet m₁ ⊆ V_tet m₂ := by
        intro x hx
        have hx_r : x ∈ Set.range a₁ := by rw [← hR1]; exact hx
        obtain ⟨r, rfl⟩ := hx_r
        have hr_u : r ∈ I₁ ∪ I₂ := hUnion_univ.symm ▸ Finset.mem_univ r
        rcases Finset.mem_union.mp hr_u with hr1 | hr2
        · exact (hSub1 (Finset.mem_filter.mp hr1).2).2
        · exact (hSub2 (Finset.mem_filter.mp hr2).2).1
      exact hne (hVtet_inj m₁ m₂ (hVtet_eq_of_sub m₁ m₂ hV1_sub_V2))

    have hSeg_endpts : ∀ (m₁ m₂ : Fin M_s), m₁ ≠ m₂ →
        let mp1₁ : Fin M_s := ⟨(m₁.val + 1) % M_s, Nat.mod_lt _ h0_Ms⟩
        let mp1₂ : Fin M_s := ⟨(m₂.val + 1) % M_s, Nat.mod_lt _ h0_Ms⟩
        ∀ q ∈ segment ℝ (Q_fn m₁) (Q_fn mp1₁) ∩ segment ℝ (Q_fn m₂) (Q_fn mp1₂),
          (q = Q_fn m₁ ∨ q = Q_fn mp1₁) ∧ (q = Q_fn m₂ ∨ q = Q_fn mp1₂) := by
      intro m₁ m₂ hm_ne mp1₁ mp1₂ q ⟨hq1, hq2⟩
      rw [segment_eq_image ℝ] at hq1 hq2
      rcases hq1 with ⟨t₁, ht₁, hqt1⟩
      rcases hq2 with ⟨t₂, ht₂, hqt2⟩
      let P := mkCubePt q (sgn * τ)
      have hP1 : P = (1 - t₁) • Y_pt m₁ + t₁ • Y_pt mp1₁ := by
        ext i
        fin_cases i
        · change q.1 = (1 - t₁) * (Q_fn m₁).1 + t₁ * (Q_fn mp1₁).1
          rw [← hqt1]; rfl
        · change q.2 = (1 - t₁) * (Q_fn m₁).2 + t₁ * (Q_fn mp1₁).2
          rw [← hqt1]; rfl
        · change sgn * τ = (1 - t₁) * (Y_pt m₁) 2 + t₁ * (Y_pt mp1₁) 2
          rw [hY_z m₁, hY_z mp1₁]; ring
      have hP2 : P = (1 - t₂) • Y_pt m₂ + t₂ • Y_pt mp1₂ := by
        ext i
        fin_cases i
        · change q.1 = (1 - t₂) * (Q_fn m₂).1 + t₂ * (Q_fn mp1₂).1
          rw [← hqt2]; rfl
        · change q.2 = (1 - t₂) * (Q_fn m₂).2 + t₂ * (Q_fn mp1₂).2
          rw [← hqt2]; rfl
        · change sgn * τ = (1 - t₂) * (Y_pt m₂) 2 + t₂ * (Y_pt mp1₂) 2
          rw [hY_z m₂, hY_z mp1₂]; ring

      have hNo_interior : ∀ (a b : Fin M_s) (t : ℝ),
          a ≠ b →
          let ap1 : Fin M_s := ⟨(a.val + 1) % M_s, Nat.mod_lt _ h0_Ms⟩
          t ∈ Set.Ioo (0 : ℝ) 1 →
          (1 - t) • Y_pt a + t • Y_pt ap1 ∈ polyCellSet (tetCell (T_of b)) → False := by
        intro a b t hab ap1 ht_oo hMem_b
        have hConv_a : Convex ℝ (polyCellSet (tetCell (T_of a))) := by
          have hDet := (hMesh.2.2.1 (T_of a) (hBundle.2.2.2.2.1 a).2.1).1
          rw [(hMinFace (T_of a) hDet).1]
          exact convex_convexHull ℝ _
        have hMem_a : (1 - t) • Y_pt a + t • Y_pt ap1 ∈ polyCellSet (tetCell (T_of a)) :=
          hConv_a (hY_mem_cell a).1 (hY_mem_cell a).2 (by linarith [ht_oo.2]) (le_of_lt ht_oo.1) (by ring)
        have hInter : (1 - t) • Y_pt a + t • Y_pt ap1 ∈
            polyCellSet (tetCell (T_of a)) ∩ polyCellSet (tetCell (T_of b)) := ⟨hMem_a, hMem_b⟩
        rw [hMesh.2.2.2.2.1 (T_of a) (hBundle.2.2.2.2.1 a).2.1
              (T_of b) (hBundle.2.2.2.2.1 b).2.1] at hInter
        let T := T_of a
        let a_m : Fin 4 → R3 := ![T.1, T.2.1, T.2.2.1, T.2.2.2]
        have hR : tetVertSet3 T = Set.range a_m := hRange_tet T
        have hDet : 0 < tetDet T := (hMesh.2.2.1 T (hBundle.2.2.2.2.1 a).2.1).1
        obtain ⟨_, _, _, hMin_iff⟩ := (hMinFace T hDet).2.2 a_m hR
        obtain ⟨μ0, hμ0_nn, hμ0_sum, hμ0_eq, hμ0_supp⟩ :=
          hFace_weights_in_tet a a (hBundle.2.2.2.2.1 a).2.2.1
        obtain ⟨μ1, hμ1_nn, hμ1_sum, hμ1_eq, hμ1_supp⟩ :=
          hFace_weights_in_tet a ap1 (hBundle.2.2.2.2.1 a).2.2.2.1
        let μ_t : Fin 4 → ℝ := fun r => (1 - t) * μ0 r + t * μ1 r
        have hμt_nn : ∀ r : Fin 4, 0 ≤ μ_t r := fun r =>
          add_nonneg (mul_nonneg (by linarith [ht_oo.2]) (hμ0_nn r))
            (mul_nonneg (le_of_lt ht_oo.1) (hμ1_nn r))
        have hμt_sum : ∑ r : Fin 4, μ_t r = 1 := by
          dsimp only [μ_t]
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hμ0_sum, hμ1_sum]
          ring
        have hμt_eq : ∑ r : Fin 4, μ_t r • a_m r = (1 - t) • Y_pt a + t • Y_pt ap1 := by
          dsimp only [μ_t]
          simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
          rw [hμ0_eq, hμ1_eq]
        rw [← hμt_eq] at hInter
        have hall := (hMin_iff (V_tet a ∩ V_tet b) Set.inter_subset_left μ_t hμt_nn hμt_sum).mp hInter
        have hSub_Vab : V_tet a ⊆ V_tet b := by
          intro x hx
          rw [← hFace_union_tet a] at hx
          rcases hx with hx0 | hx1
          · have hx_r : x ∈ Set.range a_m := by rw [← hR]; exact (hBundle.2.2.2.2.1 a).2.2.1 hx0
            obtain ⟨r, rfl⟩ := hx_r
            have hpos0 : 0 < μ0 r := (hμ0_supp r).mpr hx0
            have hpos_t : 0 < μ_t r := by
              dsimp only [μ_t]
              have h1 : 0 < (1 - t) * μ0 r := mul_pos (by linarith [ht_oo.2]) hpos0
              have h2 : 0 ≤ t * μ1 r := mul_nonneg (le_of_lt ht_oo.1) (hμ1_nn r)
              linarith
            exact (hall r hpos_t).2
          · have hx_r : x ∈ Set.range a_m := by rw [← hR]; exact (hBundle.2.2.2.2.1 a).2.2.2.1 hx1
            obtain ⟨r, rfl⟩ := hx_r
            have hpos1 : 0 < μ1 r := (hμ1_supp r).mpr hx1
            have hpos_t : 0 < μ_t r := by
              dsimp only [μ_t]
              have h1 : 0 ≤ (1 - t) * μ0 r := mul_nonneg (by linarith [ht_oo.2]) (hμ0_nn r)
              have h2 : 0 < t * μ1 r := mul_pos ht_oo.1 hpos1
              linarith
            exact (hall r hpos_t).2
        exact hab (hVtet_inj a b (hVtet_eq_of_sub a b hSub_Vab))

      have hP_in_m2 : P ∈ polyCellSet (tetCell (T_of m₂)) := by
        rw [hP2]
        have hDet := (hMesh.2.2.1 (T_of m₂) (hBundle.2.2.2.2.1 m₂).2.1).1
        have hConv : Convex ℝ (polyCellSet (tetCell (T_of m₂))) := by
          rw [(hMinFace (T_of m₂) hDet).1]; exact convex_convexHull ℝ _
        exact hConv (hY_mem_cell m₂).1 (hY_mem_cell m₂).2 (by linarith [ht₂.2]) ht₂.1 (by ring)
      have hP_in_m1 : P ∈ polyCellSet (tetCell (T_of m₁)) := by
        rw [hP1]
        have hDet := (hMesh.2.2.1 (T_of m₁) (hBundle.2.2.2.2.1 m₁).2.1).1
        have hConv : Convex ℝ (polyCellSet (tetCell (T_of m₁))) := by
          rw [(hMinFace (T_of m₁) hDet).1]; exact convex_convexHull ℝ _
        exact hConv (hY_mem_cell m₁).1 (hY_mem_cell m₁).2 (by linarith [ht₁.2]) ht₁.1 (by ring)
      have ht1_end : t₁ = 0 ∨ t₁ = 1 := by
        by_contra hnot
        push_neg at hnot
        have ht1_oo : t₁ ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_ne ht₁.1 (Ne.symm hnot.1), lt_of_le_of_ne ht₁.2 hnot.2⟩
        exact hNo_interior m₁ m₂ t₁ hm_ne ht1_oo (hP1 ▸ hP_in_m2)
      have ht2_end : t₂ = 0 ∨ t₂ = 1 := by
        by_contra hnot
        push_neg at hnot
        have ht2_oo : t₂ ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_ne ht₂.1 (Ne.symm hnot.1), lt_of_le_of_ne ht₂.2 hnot.2⟩
        exact hNo_interior m₂ m₁ t₂ hm_ne.symm ht2_oo (hP2 ▸ hP_in_m1)
      refine ⟨?_, ?_⟩
      · rcases ht1_end with rfl | rfl
        · left; rw [← hqt1]; simp
        · right; rw [← hqt1]; simp
      · rcases ht2_end with rfl | rfl
        · left; rw [← hqt2]; simp
        · right; rw [← hqt2]; simp

    let P_Q := List.ofFn Q_fn
    have hLen_PQ : P_Q.length = M_s := List.length_ofFn
    have hGet_PQ : ∀ (n : ℕ) (hn : n < P_Q.length), P_Q[n]'hn = Q_fn ⟨n, hLen_PQ ▸ hn⟩ :=
      fun n hn => List.getElem_ofFn _
    have hGet_PQ_mod : ∀ (n k : ℕ) (h : (n + k) % P_Q.length < P_Q.length),
        P_Q[(n + k) % P_Q.length]'h = Q_fn ⟨(n + k) % M_s, Nat.mod_lt _ h0_Ms⟩ := by
      intro n k h
      rw [hGet_PQ]
      congr 1; apply Fin.ext; dsimp; rw [hLen_PQ]

    have hMod1_ne : ∀ a : ℕ, a < M_s → a ≠ (a + 1) % M_s := by
      intro a ha
      by_cases h1 : a + 1 < M_s
      · rw [Nat.mod_eq_of_lt h1]; omega
      · rw [show a + 1 = M_s by omega, Nat.mod_self]; omega

    have hMod2_ne : ∀ a : ℕ, a < M_s → a ≠ (a + 2) % M_s := by
      intro a ha
      by_cases h2 : a + 2 < M_s
      · rw [Nat.mod_eq_of_lt h2]; omega
      · rw [show a + 2 = (a + 2 - M_s) + M_s by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
        omega

    have hMod1_inj : ∀ a b : ℕ, a < M_s → b < M_s → (a + 1) % M_s = (b + 1) % M_s → a = b := by
      intro a b ha hb hmod
      by_cases ha1 : a + 1 < M_s <;> by_cases hb1 : b + 1 < M_s
      · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at hmod; omega
      · rw [Nat.mod_eq_of_lt ha1, show b + 1 = M_s by omega, Nat.mod_self] at hmod; omega
      · rw [show a + 1 = M_s by omega, Nat.mod_self, Nat.mod_eq_of_lt hb1] at hmod; omega
      · omega

    have hSimp_PQ : IsSimplePoly2D P_Q := by
      refine ⟨by rw [hLen_PQ]; exact hMs_ge3, ?_, ?_, ?_⟩
      · intro i
        rw [hGet_PQ i.val i.isLt, hGet_PQ ((i.val + 1) % P_Q.length) _]
        intro heq
        have hfin := hInj_Qfn heq
        have hval_raw : i.val = (i.val + 1) % P_Q.length := congrArg Fin.val hfin
        have hval : i.val = (i.val + 1) % M_s :=
          hval_raw.trans (congrArg (fun L => (i.val + 1) % L) hLen_PQ)
        exact hMod1_ne i.val (hLen_PQ ▸ i.isLt) hval
      · intro i q hq
        rw [Set.mem_singleton_iff]
        let m₁ : Fin M_s := ⟨i.val, hLen_PQ ▸ i.isLt⟩
        let m₂ : Fin M_s := ⟨(i.val + 1) % M_s, Nat.mod_lt _ h0_Ms⟩
        let m₃ : Fin M_s := ⟨(i.val + 2) % M_s, Nat.mod_lt _ h0_Ms⟩
        have hm12_ne : m₁ ≠ m₂ := fun h => hMod1_ne i.val (hLen_PQ ▸ i.isLt) (congrArg Fin.val h)
        have hm2p1 : (⟨(m₂.val + 1) % M_s, Nat.mod_lt _ h0_Ms⟩ : Fin M_s) = m₃ := by
          apply Fin.ext
          dsimp only [m₂, m₃]
          rw [Nat.add_mod ((i.val + 1) % M_s) 1 M_s, Nat.mod_mod, ← Nat.add_mod,
            show i.val + 1 + 1 = i.val + 2 by omega]
        rw [hGet_PQ i.val i.isLt, hGet_PQ_mod i.val 1, hGet_PQ_mod i.val 2] at hq
        change q ∈ segment ℝ (Q_fn m₁) (Q_fn m₂) ∩ segment ℝ (Q_fn m₂) (Q_fn m₃) at hq
        rw [← hm2p1] at hq
        obtain ⟨he1, he2⟩ := hSeg_endpts m₁ m₂ hm12_ne q hq
        rw [hGet_PQ_mod i.val 1]
        change q = Q_fn m₂
        have hm1p1 : (⟨(m₁.val + 1) % M_s, Nat.mod_lt _ h0_Ms⟩ : Fin M_s) = m₂ := rfl
        rw [hm1p1] at he1
        rw [hm2p1] at he2
        rcases he1 with rfl | rfl
        · rcases he2 with heq | heq
          · exact heq
          · exfalso
            have hf := hInj_Qfn heq
            exact hMod2_ne i.val (hLen_PQ ▸ i.isLt) (congrArg Fin.val hf)
        · rfl
      · intro i j hij hi1_ne hj1_ne
        rw [Set.disjoint_left]
        intro q hqi hqj
        let m₁ : Fin M_s := ⟨i.val, hLen_PQ ▸ i.isLt⟩
        let m₂ : Fin M_s := ⟨j.val, hLen_PQ ▸ j.isLt⟩
        have hm_ne : m₁ ≠ m₂ := by
          intro h
          have hv : m₁.val = m₂.val := congrArg Fin.val h
          exact hij hv
        rw [hGet_PQ i.val i.isLt, hGet_PQ_mod i.val 1] at hqi
        rw [hGet_PQ j.val j.isLt, hGet_PQ_mod j.val 1] at hqj
        obtain ⟨he1, he2⟩ := hSeg_endpts m₁ m₂ hm_ne q ⟨hqi, hqj⟩
        rcases he1 with rfl | rfl <;> rcases he2 with heq | heq
        · exact hm_ne (hInj_Qfn heq)
        · have hv := congrArg Fin.val (hInj_Qfn heq)
          dsimp [m₁, m₂] at hv
          rw [← hLen_PQ] at hv
          exact hj1_ne hv.symm
        · have hv := congrArg Fin.val (hInj_Qfn heq)
          dsimp [m₁, m₂] at hv
          rw [← hLen_PQ] at hv
          exact hi1_ne hv
        · have hv := congrArg Fin.val (hInj_Qfn heq)
          dsimp [m₁, m₂] at hv
          exact hij (hMod1_inj i.val j.val (hLen_PQ ▸ i.isLt) (hLen_PQ ▸ j.isLt) hv)

    let ψ : ℝ × ℝ → ℝ × ℝ := fun q => projXY (Φ₂₁ (mkCubePt q (sgn * τ)))
    have hψ_Q : ∀ m : Fin M_s, ψ (Q_fn m) = G_fn m := by
      intro m; dsimp only [ψ, G_fn]; rw [hY_mk m]
    have hSeg_sub : ∀ m : Fin M_s,
        let mp1 : Fin M_s := ⟨(m.val + 1) % M_s, Nat.mod_lt _ h0_Ms⟩
        segment ℝ (Q_fn m) (Q_fn mp1) ⊆ polyEdgeSet2D P_Q := by
      intro m mp1 q hq
      let i : Fin P_Q.length := ⟨m.val, hLen_PQ.symm ▸ m.isLt⟩
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      rw [hGet_PQ i.val i.isLt, hGet_PQ_mod i.val 1]
      exact hq
    have hEdge_props : ∀ q ∈ polyEdgeSet2D P_Q,
        mkCubePt q (sgn * τ) ∈ W_col2 ∧ (Φ₂₁ (mkCubePt q (sgn * τ))) 2 = σ_side * c := by
      intro q hq
      rcases Set.mem_iUnion.mp hq with ⟨i, hi⟩
      let m : Fin M_s := ⟨i.val, hLen_PQ ▸ i.isLt⟩
      let mp1 : Fin M_s := ⟨(m.val + 1) % M_s, Nat.mod_lt _ h0_Ms⟩
      rw [hGet_PQ i.val i.isLt, hGet_PQ_mod i.val 1, segment_eq_image ℝ] at hi
      rcases hi with ⟨α_seg, hα_seg, rfl⟩
      obtain ⟨hq_B, hΦ_eq⟩ := hSeam m α_seg hα_seg
      refine ⟨⟨hq_B, hτ_le_ε0⟩, ?_⟩
      change (Φ₂₁ (mkCubePt ((1 - α_seg) • Q_fn m + α_seg • Q_fn mp1) (sgn * τ))) 2 = σ_side * c
      rw [hΦ_eq]
      rfl
    have hInjOn_ψ : Set.InjOn ψ (polyEdgeSet2D P_Q) := by
      intro q₁ hq₁ q₂ hq₂ hψ_eq
      obtain ⟨hW1, hz1⟩ := hEdge_props q₁ hq₁
      obtain ⟨hW2, hz2⟩ := hEdge_props q₂ hq₂
      have hΦ_eq : Φ₂₁ (mkCubePt q₁ (sgn * τ)) = Φ₂₁ (mkCubePt q₂ (sgn * τ)) := by
        ext i
        fin_cases i
        · exact congrArg Prod.fst hψ_eq
        · exact congrArg Prod.snd hψ_eq
        · exact hz1.trans hz2.symm
      have hmk_eq := hInj_Φ21 hW1 hW2 hΦ_eq
      ext
      · exact congrArg (fun x => x 0) hmk_eq
      · exact congrArg (fun x => x 1) hmk_eq
    have hSeg_img : ∀ m : Fin M_s,
        let mp1 : Fin M_s := ⟨(m.val + 1) % M_s, Nat.mod_lt _ h0_Ms⟩
        segment ℝ (G_fn m) (G_fn mp1) = ψ '' segment ℝ (Q_fn m) (Q_fn mp1) := by
      intro m mp1
      rw [segment_eq_image ℝ, segment_eq_image ℝ, ← Set.image_comp]
      refine Set.image_congr fun α hα => ?_
      dsimp only [Function.comp_apply, ψ]
      obtain ⟨_, hΦ_eq⟩ := hSeam m α hα
      change _ = projXY (Φ₂₁ (mkCubePt ((1 - α) • Q_fn m + α • Q_fn mp1) (sgn * τ)))
      rw [hΦ_eq]
      rfl

    let P_G := List.ofFn G_fn
    have hLen_PG : P_G.length = M_s := List.length_ofFn
    have hGet_PG : ∀ (n : ℕ) (hn : n < P_G.length), P_G[n]'hn = G_fn ⟨n, hLen_PG ▸ hn⟩ :=
      fun n hn => List.getElem_ofFn _
    have hGet_PG_mod : ∀ (n k : ℕ) (h : (n + k) % P_G.length < P_G.length),
        P_G[(n + k) % P_G.length]'h = G_fn ⟨(n + k) % M_s, Nat.mod_lt _ h0_Ms⟩ := by
      intro n k h
      rw [hGet_PG]
      congr 1; apply Fin.ext; dsimp; rw [hLen_PG]

    have hSimp_PG : IsSimplePoly2D P_G := by
      refine ⟨by rw [hLen_PG]; exact hMs_ge3, ?_, ?_, ?_⟩
      · intro i
        let m : Fin M_s := ⟨i.val, hLen_PG ▸ i.isLt⟩
        let mp1 : Fin M_s := ⟨(m.val + 1) % M_s, Nat.mod_lt _ h0_Ms⟩
        rw [hGet_PG i.val i.isLt, hGet_PG_mod i.val 1]
        change G_fn m ≠ G_fn mp1
        rw [← hψ_Q m, ← hψ_Q mp1]
        intro hψ_eq
        have hm_in : Q_fn m ∈ polyEdgeSet2D P_Q := hSeg_sub m (left_mem_segment ℝ _ _)
        have hmp1_in : Q_fn mp1 ∈ polyEdgeSet2D P_Q := hSeg_sub m (right_mem_segment ℝ _ _)
        have hQ_eq : Q_fn m = Q_fn mp1 := hInjOn_ψ hm_in hmp1_in hψ_eq
        exact hMod1_ne i.val (hLen_PG ▸ i.isLt) (congrArg Fin.val (hInj_Qfn hQ_eq))
      · intro i g hg
        rw [Set.mem_singleton_iff]
        let m₁ : Fin M_s := ⟨i.val, hLen_PG ▸ i.isLt⟩
        let m₂ : Fin M_s := ⟨(i.val + 1) % M_s, Nat.mod_lt _ h0_Ms⟩
        let m₃ : Fin M_s := ⟨(i.val + 2) % M_s, Nat.mod_lt _ h0_Ms⟩
        have hm12_ne : m₁ ≠ m₂ := fun h => hMod1_ne i.val (hLen_PG ▸ i.isLt) (congrArg Fin.val h)
        have hm2p1 : (⟨(m₂.val + 1) % M_s, Nat.mod_lt _ h0_Ms⟩ : Fin M_s) = m₃ := by
          apply Fin.ext
          dsimp only [m₂, m₃]
          rw [Nat.add_mod ((i.val + 1) % M_s) 1 M_s, Nat.mod_mod, ← Nat.add_mod,
            show i.val + 1 + 1 = i.val + 2 by omega]
        rw [hGet_PG i.val i.isLt, hGet_PG_mod i.val 1, hGet_PG_mod i.val 2] at hg
        change g ∈ segment ℝ (G_fn m₁) (G_fn ⟨(m₁.val + 1) % M_s, Nat.mod_lt _ h0_Ms⟩) ∩
          segment ℝ (G_fn m₂) (G_fn m₃) at hg
        rw [← hm2p1, hSeg_img m₁, hSeg_img m₂] at hg
        rcases hg with ⟨⟨q₁, hq₁, rfl⟩, ⟨q₂, hq₂, hψ_eq⟩⟩
        have hq12 : q₂ = q₁ := hInjOn_ψ (hSeg_sub m₂ hq₂) (hSeg_sub m₁ hq₁) hψ_eq
        subst hq12
        obtain ⟨he1, he2⟩ := hSeg_endpts m₁ m₂ hm12_ne q₂ ⟨hq₁, hq₂⟩
        rw [hGet_PG_mod i.val 1]
        change ψ q₂ = G_fn m₂
        rw [← hψ_Q m₂]
        congr 1
        have hm1p1 : (⟨(m₁.val + 1) % M_s, Nat.mod_lt _ h0_Ms⟩ : Fin M_s) = m₂ := rfl
        rw [hm1p1] at he1
        rw [hm2p1] at he2
        rcases he1 with rfl | rfl
        · rcases he2 with heq | heq
          · exact heq
          · exfalso
            have hf := hInj_Qfn heq
            exact hMod2_ne i.val (hLen_PG ▸ i.isLt) (congrArg Fin.val hf)
        · rfl
      · intro i j hij hi1_ne hj1_ne
        rw [Set.disjoint_left]
        intro g hgi hgj
        let m₁ : Fin M_s := ⟨i.val, hLen_PG ▸ i.isLt⟩
        let m₂ : Fin M_s := ⟨j.val, hLen_PG ▸ j.isLt⟩
        have hm_ne : m₁ ≠ m₂ := by
          intro h
          have hv : m₁.val = m₂.val := congrArg Fin.val h
          exact hij hv
        rw [hGet_PG i.val i.isLt, hGet_PG_mod i.val 1] at hgi
        rw [hGet_PG j.val j.isLt, hGet_PG_mod j.val 1] at hgj
        rw [hSeg_img m₁] at hgi
        rw [hSeg_img m₂] at hgj
        rcases hgi with ⟨q₁, hq₁, rfl⟩
        rcases hgj with ⟨q₂, hq₂, hψ_eq⟩
        have hq_eq : q₂ = q₁ := hInjOn_ψ (hSeg_sub m₂ hq₂) (hSeg_sub m₁ hq₁) hψ_eq
        subst hq_eq
        obtain ⟨he1, he2⟩ := hSeg_endpts m₁ m₂ hm_ne q₂ ⟨hq₁, hq₂⟩
        rcases he1 with rfl | rfl <;> rcases he2 with heq | heq
        · exact hm_ne (hInj_Qfn heq)
        · have hv := congrArg Fin.val (hInj_Qfn heq)
          dsimp [m₁, m₂] at hv
          rw [← hLen_PG] at hv
          exact hj1_ne hv.symm
        · have hv := congrArg Fin.val (hInj_Qfn heq)
          dsimp [m₁, m₂] at hv
          rw [← hLen_PG] at hv
          exact hi1_ne hv
        · have hv := congrArg Fin.val (hInj_Qfn heq)
          dsimp [m₁, m₂] at hv
          exact hij (hMod1_inj i.val j.val (hLen_PG ▸ i.isLt) (hLen_PG ▸ j.isLt) hv)

    exact ⟨hSimp_PQ, hSimp_PG⟩

  have h_s5 : ∀ (C₁ C₂ C₂_rim : List (ℝ × ℝ)) (ε₀ σ_side : ℝ) (Φ₂₁ : R3 → R3)
      (C₂_sub : List (ℝ × ℝ)) (T₀ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (isPos : Bool) (tets : List Tet3)
      (mainApex : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → R3)
      (edgeFan : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) →
        (ℝ × ℝ) → (ℝ × ℝ) → List R3)
      (d_rim h_touch h_rim : ℝ) (M₀ : ℕ)
      (idx_base : Fin M₀ → Fin C₂_sub.length)
      (first_ring last_ring : Fin C₂_sub.length → Fin M₀)
      (u_base v_out : Fin M₀ → ℝ × ℝ)
      (Δ_ring : Fin M₀ → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))
      (W₁ : List (ℝ × ℝ)) (δ₀ ε_half z_min M_h : ℝ)
      (M_s : ℕ) (owner : Fin M_s → Fin M₀)
      (firstIdx lastIdx : Fin M₀ → Fin M_s)
      (W_top : Fin M_s → R3) (T_of : Fin M_s → Tet3),
      ShwTet3MinFaceProp →
      jordanDisk2D C₂_rim ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} →
      jordanDisk2D C₂ ⊆ jordanInt2D C₂_rim →
      0 < ε₀ → (σ_side = 1 ∨ σ_side = -1) →
      (∀ p ∈ polyEdgeSet2D C₂, (Φ₂₁ (mkCubePt p 0)) 2 = 0) →
      CollarBaseTriSpec C₂ C₂_rim Φ₂₁ C₂_sub T₀ →
      CollarHalfSlabMeshSpec C₂ C₂_rim ε₀ Φ₂₁ T₀ isPos tets mainApex edgeFan →
      CollarTouchingRingSpec C₁ C₂ C₂_rim σ_side Φ₂₁ C₂_sub T₀
        d_rim h_touch h_rim M₀ idx_base first_ring last_ring u_base v_out Δ_ring W₁ →
      ShwFanTetBundle isPos tets mainApex M₀ u_base v_out Δ_ring
        M_s owner firstIdx lastIdx W_top T_of →
      (∀ Δ ∈ T₀, ∀ u v : ℝ × ℝ,
        u ∈ polyEdgeSet2D C₂ → v ∉ polyEdgeSet2D C₂ →
        ({u, v} : Set (ℝ × ℝ)) ⊆ tri2Verts Δ →
        ∃ k : Fin M₀, u = u_base k ∧ v = v_out k) →
      δ₀ ∈ Set.Ioo (0 : ℝ) (min (h_touch / 4) (h_rim / 4)) →
      ε_half ∈ Set.Ioo (0 : ℝ) ε₀ →
      ε_half ≤ δ₀ / 5 →
      0 < z_min → 1 ≤ M_h →
      ε_half / z_min ≤ 1 / 4 →
      (ε_half / z_min) * M_h ≤ δ₀ / 16 →
      (let sgn : ℝ := if isPos then 1 else -1
       let B_col2 : Set (ℝ × ℝ) := jordanDisk2D C₂_rim \ jordanInt2D C₂
       let Q_fn : ℝ → ℝ → Fin M_s → ℝ × ℝ := fun τ c m =>
         projXY (shwSlicePt3D σ_side sgn Φ₂₁ (u_base (owner m)) (v_out (owner m)) (W_top m) τ c)
       let G_fn : ℝ → ℝ → Fin M_s → ℝ × ℝ := fun τ c m =>
         projXY (Φ₂₁ (shwSlicePt3D σ_side sgn Φ₂₁ (u_base (owner m)) (v_out (owner m)) (W_top m) τ c))
       (∀ T ∈ tets, ∀ v ∈ tetVertSet3 T,
         (0 < sgn * (v 2) → z_min ≤ sgn * (v 2)) ∧ |σ_side * (Φ₂₁ v) 2| ≤ M_h) →
       (∀ τ ∈ Set.Icc (0 : ℝ) ε_half, ∀ c ∈ Set.Icc (δ₀ - ε_half) (δ₀ + ε_half),
         ∀ m : Fin M_s, ∀ α_seg ∈ Set.Icc (0 : ℝ) 1,
           let mp1 : Fin M_s := ⟨(m.val + 1) % M_s, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
           let q_α := (1 - α_seg) • Q_fn τ c m + α_seg • Q_fn τ c mp1
           let g_α := (1 - α_seg) • G_fn τ c m + α_seg • G_fn τ c mp1
           q_α ∈ B_col2 ∧ Φ₂₁ (mkCubePt q_α (sgn * τ)) = mkCubePt g_α (σ_side * c)) →
       (∀ τ ∈ Set.Icc (0 : ℝ) ε_half, ∀ c ∈ Set.Icc (δ₀ - ε_half) (δ₀ + ε_half),
         polyEdgeSet2D (List.ofFn (Q_fn τ c)) =
           {q ∈ B_col2 | σ_side * (Φ₂₁ (mkCubePt q (sgn * τ))) 2 = c} ∧
         ∀ q ∈ B_col2,
           σ_side * (Φ₂₁ (mkCubePt q (sgn * τ))) 2 = c →
           projXY (Φ₂₁ (mkCubePt q (sgn * τ))) ∈ polyEdgeSet2D (List.ofFn (G_fn τ c))) ∧
       (∀ τ ∈ Set.Icc (0 : ℝ) ε_half, ∀ c ∈ Set.Icc (δ₀ - ε_half) (δ₀ + ε_half),
         ∀ q ∈ B_col2,
           σ_side * (Φ₂₁ (mkCubePt q (sgn * τ))) 2 < c →
           ∃ u₀ ∈ polyEdgeSet2D C₂, ∃ q_near ∈ B_col2,
             dist q_near u₀ ≤ (2 / z_min) * τ ∧
             ∀ θ ∈ Set.Icc (0 : ℝ) 1,
               let q_θ := (1 - θ) • q + θ • q_near
               q_θ ∈ B_col2 ∧ σ_side * (Φ₂₁ (mkCubePt q_θ (sgn * τ))) 2 < c) ∧
       (∀ τ ∈ Set.Icc (0 : ℝ) ε_half, ∀ c ∈ Set.Icc (δ₀ - ε_half) (δ₀ + ε_half),
         ∀ q ∈ B_col2,
           σ_side * (Φ₂₁ (mkCubePt q (sgn * τ))) 2 = c →
           ∃ p_v ∈ B_col2,
             h_touch ≤ σ_side * (Φ₂₁ (mkCubePt p_v 0)) 2 ∧
             ∀ lam ∈ Set.Icc (0 : ℝ) 1,
               let y_lam := (1 - lam) • mkCubePt q (sgn * τ) + lam • mkCubePt p_v 0
               (y_lam 0, y_lam 1) ∈ B_col2 ∧
               σ_side * (Φ₂₁ y_lam) 2 =
                 (1 - lam) * c + lam * (σ_side * (Φ₂₁ (mkCubePt p_v 0)) 2))) := by
    intro C₁ C₂ C₂_rim ε₀ σ_side Φ₂₁ C₂_sub T₀ isPos tets mainApex edgeFan
      d_rim h_touch h_rim M₀ idx_base first_ring last_ring u_base v_out Δ_ring W₁
      δ₀ ε_half z_min M_h M_s owner firstIdx lastIdx W_top T_of
      hMinFace hRim_sub hC2_sub_rim _hε₀ hσ_side hZero_C2 hBaseTri hMesh hRing
      hBundle hRad_exh hδ₀ hε_half hε_le5 hz_min _hM_h hRatio_z hRatio_Mh
      sgn B_col2 Q_fn G_fn hVert_bounds hSeam
    have hδ₀_pos : 0 < δ₀ := hδ₀.1
    have hδ₀_lt_ht4 : δ₀ < h_touch / 4 := lt_of_lt_of_le hδ₀.2 (min_le_left _ _)
    have hσ_sq : σ_side * σ_side = 1 := by rcases hσ_side with rfl | rfl <;> norm_num
    have hsgn_sq : sgn * sgn = 1 := by dsimp [sgn]; cases isPos <;> norm_num
    have hsgn_pow : sgn ^ 2 = 1 := by dsimp [sgn]; cases isPos <;> norm_num
    have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; cases isPos <;> norm_num
    have hsgn_ne : sgn ≠ 0 := by dsimp [sgn]; cases isPos <;> norm_num
    have h0_M0 : 0 < M₀ := by linarith [hBundle.1]
    have h0_Ms : 0 < M_s := lt_of_lt_of_le h0_M0 hBundle.2.1

    let ht : R3 → ℝ := fun y => σ_side * (Φ₂₁ y) 2

    have hAff_sub : ∀ (A : R3 →ᵃ[ℝ] R3) (X Y : R3), A.linear (X - Y) = A X - A Y := by
      intro A X Y
      have hv : X = (X - Y) +ᵥ Y := by simp [vadd_eq_add]
      have hmap := A.map_vadd Y (X - Y)
      rw [← hv, vadd_eq_add] at hmap
      exact eq_sub_of_add_eq hmap.symm

    have hAff4 : ∀ (A : R3 →ᵃ[ℝ] R3) (a : Fin 4 → R3) (μ : Fin 4 → ℝ),
        ∑ r : Fin 4, μ r = 1 →
        A (∑ r : Fin 4, μ r • a r) = ∑ r : Fin 4, μ r • A (a r) := by
      intro A a μ hsum
      have hsum4 : μ 0 + μ 1 + μ 2 + μ 3 = 1 := by
        simpa only [Fin.sum_univ_four] using hsum
      have hμ0 : μ 0 = 1 - μ 1 - μ 2 - μ 3 := by linarith
      have hvadd : μ 0 • a 0 + μ 1 • a 1 + μ 2 • a 2 + μ 3 • a 3 =
          (μ 1 • (a 1 - a 0) + μ 2 • (a 2 - a 0) + μ 3 • (a 3 - a 0)) +ᵥ a 0 := by
        rw [hμ0, vadd_eq_add]
        ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [Fin.sum_univ_four, Fin.sum_univ_four, hvadd, A.map_vadd, vadd_eq_add,
        map_add, map_add, map_smul, map_smul, map_smul, hAff_sub, hAff_sub, hAff_sub, hμ0]
      ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

    have hAff2 : ∀ (A : R3 →ᵃ[ℝ] R3) (X Y : R3) (t : ℝ),
        A ((1 - t) • X + t • Y) = (1 - t) • A X + t • A Y := by
      intro A X Y t
      have hsum2 : ∑ r : Fin 4, (![1 - t, t, 0, 0] : Fin 4 → ℝ) r = 1 := by
        rw [Fin.sum_univ_four]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      have h4 := hAff4 A ![X, Y, 0, 0] ![1 - t, t, 0, 0] hsum2
      rw [Fin.sum_univ_four, Fin.sum_univ_four] at h4
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        zero_smul, add_zero] using h4

    have hUbase_C2 : ∀ k : Fin M₀, u_base k ∈ polyEdgeSet2D C₂ := by
      intro k
      rw [← hBaseTri.2.1, (hRing.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k).1]
      exact Set.mem_iUnion.mpr ⟨idx_base k, left_mem_segment ℝ _ _⟩

    have hHv_ge : ∀ k : Fin M₀, h_touch ≤ ht (mkCubePt (v_out k) 0) := by
      intro k
      have hk_s := hRing.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k
      exact hRing.2.2.2.2.2.2.1 (Δ_ring k) hk_s.2.2.1 (v_out k) (hk_s.2.2.2.2.1 (Or.inr rfl)) hk_s.2.1.2

    have hTet_dichot : ∀ τ ∈ Set.Icc (0 : ℝ) ε_half, ∀ c ∈ Set.Icc (δ₀ - ε_half) (δ₀ + ε_half),
        ∀ q ∈ B_col2,
          let y := mkCubePt q (sgn * τ)
          ∃ T ∈ tets, ∃ Δ ∈ T₀,
            y ∈ polyCellSet (tetCell T) ∧
            Convex ℝ (polyCellSet (tetCell T)) ∧
            (∀ z ∈ polyCellSet (tetCell T), (z 0, z 1) ∈ B_col2) ∧
            (∀ X ∈ polyCellSet (tetCell T), ∀ Y ∈ polyCellSet (tetCell T), ∀ t : ℝ,
              t ∈ Set.Icc (0 : ℝ) 1 →
              (1 - t) • X + t • Y ∈ polyCellSet (tetCell T) ∧
              ht ((1 - t) • X + t • Y) = (1 - t) * ht X + t * ht Y) ∧
            (ht y ≤ c → ∃ u₀ ∈ tri2Verts Δ, u₀ ∈ polyEdgeSet2D C₂ ∧
              mkCubePt u₀ 0 ∈ tetVertSet3 T) ∧
            (c ≤ ht y → ∃ v₀ ∈ tri2Verts Δ, v₀ ∉ polyEdgeSet2D C₂ ∧ v₀ ∈ B_col2 ∧
              mkCubePt v₀ 0 ∈ tetVertSet3 T) := by
      intro τ hτ c hc q hq y
      have hy_Whalf : y ∈ ⋃ T ∈ tets, polyCellSet (tetCell T) := by
        rw [hMesh.2.2.2.1]
        refine ⟨hq, ?_, ?_⟩
        · change 0 ≤ sgn * (sgn * τ)
          rw [← mul_assoc, hsgn_sq, one_mul]; exact hτ.1
        · change |sgn * τ| ≤ ε₀
          rw [abs_mul, hsgn_abs, one_mul, abs_of_nonneg hτ.1]
          exact le_trans hτ.2 (le_of_lt hε_half.2)
      rcases Set.mem_iUnion₂.mp hy_Whalf with ⟨T, hT_mem, hy_cell⟩
      obtain ⟨hDet_T, hVz_nn, _⟩ := hMesh.2.2.1 T hT_mem
      obtain ⟨A_T, hAT_eq⟩ := hMesh.2.2.2.2.2.1 T hT_mem
      obtain ⟨Δ, hΔ_mem, hBot_sub⟩ := hMesh.2.2.2.2.2.2.1 T hT_mem
      obtain ⟨hCell_hull, hBary_T, _⟩ := hMinFace T hDet_T
      have hConv_T : Convex ℝ (polyCellSet (tetCell T)) := by
        rw [hCell_hull]; exact convex_convexHull ℝ _
      have hSub_hull : tetVertSet3 T ⊆ polyCellSet (tetCell T) := by
        rw [hCell_hull]; exact subset_convexHull ℝ _
      have hCell_B : ∀ z ∈ polyCellSet (tetCell T), (z 0, z 1) ∈ B_col2 := by
        intro z hz
        have hz_W : z ∈ ⋃ T' ∈ tets, polyCellSet (tetCell T') := Set.mem_biUnion hT_mem hz
        rw [hMesh.2.2.2.1] at hz_W
        exact hz_W.1
      have hSeg_ht : ∀ X ∈ polyCellSet (tetCell T), ∀ Y ∈ polyCellSet (tetCell T), ∀ t : ℝ,
          t ∈ Set.Icc (0 : ℝ) 1 →
          (1 - t) • X + t • Y ∈ polyCellSet (tetCell T) ∧
          ht ((1 - t) • X + t • Y) = (1 - t) * ht X + t * ht Y := by
        intro X hX Y hY t ht_Icc
        have hcomb : (1 - t) • X + t • Y ∈ polyCellSet (tetCell T) :=
          hConv_T hX hY (by linarith [ht_Icc.2]) ht_Icc.1 (by ring)
        refine ⟨hcomb, ?_⟩
        dsimp only [ht]
        rw [hAT_eq hcomb, hAT_eq hX, hAT_eq hY, hAff2 A_T X Y t]
        change σ_side * ((1 - t) * (A_T X) 2 + t * (A_T Y) 2) = _
        ring

      let p : Fin 4 → R3 := ![T.1, T.2.1, T.2.2.1, T.2.2.2]
      let w : Fin 4 → ℝ := ![tetBary0 T y, tetBary1 T y, tetBary2 T y, tetBary3 T y]
      obtain ⟨hw_sum_raw, hy_rec_raw, hy_iff⟩ := hBary_T y
      obtain ⟨hb0, hb1, hb2, hb3⟩ := hy_iff.mp hy_cell
      have hw_nn : ∀ r : Fin 4, 0 ≤ w r := by intro r; fin_cases r <;> assumption
      have hw_sum : ∑ r : Fin 4, w r = 1 := by rw [Fin.sum_univ_four]; exact hw_sum_raw
      have hy_rec : ∑ r : Fin 4, w r • p r = y := by rw [Fin.sum_univ_four]; exact hy_rec_raw
      have hp_vert : ∀ r : Fin 4, p r ∈ tetVertSet3 T := by
        intro r; fin_cases r <;> simp [p, tetVertSet3]
      have hhty_sum : ht y = ∑ r : Fin 4, w r * ht (p r) := by
        dsimp only [ht]
        rw [hAT_eq hy_cell, ← hy_rec, hAff4 A_T p w hw_sum]
        have hcoord : (∑ r : Fin 4, w r • A_T (p r)) 2 = ∑ r : Fin 4, w r * (Φ₂₁ (p r)) 2 := by
          rw [Fin.sum_univ_four, Fin.sum_univ_four]
          have h0 := hAT_eq (hSub_hull (hp_vert 0))
          have h1 := hAT_eq (hSub_hull (hp_vert 1))
          have h2 := hAT_eq (hSub_hull (hp_vert 2))
          have h3 := hAT_eq (hSub_hull (hp_vert 3))
          change w 0 * (A_T (p 0)) 2 + w 1 * (A_T (p 1)) 2 + w 2 * (A_T (p 2)) 2 + w 3 * (A_T (p 3)) 2 = _
          rw [← h0, ← h1, ← h2, ← h3]
        rw [hcoord, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring

      let I_bot : Finset (Fin 4) := Finset.univ.filter (fun r : Fin 4 => (p r) 2 = 0)
      let I_top : Finset (Fin 4) := Finset.univ.filter (fun r : Fin 4 => ¬ ((p r) 2 = 0))
      let Λ_bot : ℝ := ∑ r ∈ I_bot, w r
      let Λ_top : ℝ := ∑ r ∈ I_top, w r
      have hΛ_sum : Λ_bot + Λ_top = 1 := by
        dsimp only [Λ_bot, Λ_top, I_bot, I_top]
        rw [Finset.sum_filter_add_sum_filter_not, hw_sum]
      have hTop_z : ∀ r ∈ I_top, z_min ≤ sgn * ((p r) 2) := by
        intro r hr
        have hzne : (p r) 2 ≠ 0 := (Finset.mem_filter.mp hr).2
        have hnn : 0 ≤ sgn * ((p r) 2) := hVz_nn (p r) (hp_vert r)
        have hpos : 0 < sgn * ((p r) 2) :=
          lt_of_le_of_ne hnn (Ne.symm (mul_ne_zero hsgn_ne hzne))
        exact (hVert_bounds T hT_mem (p r) (hp_vert r)).1 hpos
      have hτ_eq : τ = ∑ r ∈ I_top, w r * (sgn * ((p r) 2)) := by
        have hy2 : sgn * (y 2) = τ := by
          change sgn * (sgn * τ) = τ
          rw [← mul_assoc, hsgn_sq, one_mul]
        rw [← hy2, ← hy_rec]
        have hz_sum : sgn * (∑ r : Fin 4, w r • p r) 2 = ∑ r : Fin 4, w r * (sgn * ((p r) 2)) := by
          rw [Fin.sum_univ_four, Fin.sum_univ_four]
          change sgn * (w 0 * (p 0) 2 + w 1 * (p 1) 2 + w 2 * (p 2) 2 + w 3 * (p 3) 2) = _
          ring
        rw [hz_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin 4 => (p r) 2 = 0)]
        have hbot0 : (∑ r ∈ I_bot, w r * (sgn * ((p r) 2))) = 0 := by
          refine Finset.sum_eq_zero fun r hr => ?_
          rw [(Finset.mem_filter.mp hr).2, mul_zero, mul_zero]
        change (∑ r ∈ I_bot, w r * (sgn * ((p r) 2))) + (∑ r ∈ I_top, w r * (sgn * ((p r) 2))) = _
        rw [hbot0, zero_add]
      have hΛ_top_mul : Λ_top * z_min ≤ τ := by
        rw [hτ_eq, Finset.sum_mul]
        exact Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hTop_z r hr) (hw_nn r)
      have hΛ_top_le_ez : Λ_top ≤ ε_half / z_min := by
        rw [le_div_iff₀ hz_min]
        exact le_trans hΛ_top_mul hτ.2
      have hΛ_top_le_14 : Λ_top ≤ 1 / 4 := le_trans hΛ_top_le_ez hRatio_z
      have hΛ_bot_ge : 3 / 4 ≤ Λ_bot := by linarith [hΛ_sum, hΛ_top_le_14]
      have hTop_ht_abs : |∑ r ∈ I_top, w r * ht (p r)| ≤ δ₀ / 16 := by
        calc |∑ r ∈ I_top, w r * ht (p r)|
            ≤ ∑ r ∈ I_top, |w r * ht (p r)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ r ∈ I_top, w r * |ht (p r)| := by
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [abs_mul, abs_of_nonneg (hw_nn r)]
          _ ≤ ∑ r ∈ I_top, w r * M_h := by
              refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
                (hVert_bounds T hT_mem (p r) (hp_vert r)).2 (hw_nn r)
          _ = Λ_top * M_h := (Finset.sum_mul _ _ _).symm
          _ ≤ (ε_half / z_min) * M_h :=
              mul_le_mul_of_nonneg_right hΛ_top_le_ez (by linarith [_hM_h])
          _ ≤ δ₀ / 16 := hRatio_Mh
      rcases abs_le.mp hTop_ht_abs with ⟨hTop_lo, hTop_hi⟩
      have hhty_split : ht y = (∑ r ∈ I_bot, w r * ht (p r)) + (∑ r ∈ I_top, w r * ht (p r)) := by
        rw [hhty_sum]
        exact (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun r : Fin 4 => (p r) 2 = 0) (fun r => w r * ht (p r))).symm

      have hBot_info : ∀ r ∈ I_bot,
          projXY (p r) ∈ tri2Verts Δ ∧ p r = mkCubePt (projXY (p r)) 0 ∧
          projXY (p r) ∈ B_col2 := by
        intro r hr
        have hz0 : (p r) 2 = 0 := (Finset.mem_filter.mp hr).2
        have hmem : p r ∈ {v ∈ tetVertSet3 T | v 2 = 0} := ⟨hp_vert r, hz0⟩
        rcases hBot_sub hmem with ⟨q_r, hqr_tri, hqr_eq⟩
        have hproj_eq : projXY (p r) = q_r := by
          rw [← hqr_eq]; rfl
        rw [hproj_eq]
        have hqr_B : q_r ∈ B_col2 := by
          dsimp only [B_col2]
          rw [← hBaseTri.2.2.2.2.2.2.2.1]
          exact Set.mem_biUnion hΔ_mem (subset_convexHull ℝ (tri2Verts Δ) hqr_tri)
        exact ⟨hqr_tri, hqr_eq.symm, hqr_B⟩

      have hc_lo : 4 * δ₀ / 5 ≤ c := by linarith [hc.1, hε_le5]
      have hc_hi : c ≤ 6 * δ₀ / 5 := by linarith [hc.2, hε_le5]

      refine ⟨T, hT_mem, Δ, hΔ_mem, hy_cell, hConv_T, hCell_B, hSeg_ht, ?_, ?_⟩
      · intro hle_c
        by_contra hno_u
        have hall_off : ∀ r ∈ I_bot, 4 * δ₀ ≤ ht (p r) := by
          intro r hr
          obtain ⟨htri, hmk, _⟩ := hBot_info r hr
          have hnot_C2 : projXY (p r) ∉ polyEdgeSet2D C₂ := fun hC2 =>
            hno_u ⟨projXY (p r), htri, hC2, hmk ▸ hp_vert r⟩
          have hge : h_touch ≤ ht (mkCubePt (projXY (p r)) 0) :=
            hRing.2.2.2.2.2.2.1 Δ hΔ_mem (projXY (p r)) htri hnot_C2
          rw [← hmk] at hge
          linarith [hδ₀_lt_ht4, hge]
        have hbot_ge : 3 * δ₀ ≤ ∑ r ∈ I_bot, w r * ht (p r) := by
          calc 3 * δ₀ = (3 / 4) * (4 * δ₀) := by ring
            _ ≤ Λ_bot * (4 * δ₀) := mul_le_mul_of_nonneg_right hΛ_bot_ge (by linarith [hδ₀_pos])
            _ = ∑ r ∈ I_bot, w r * (4 * δ₀) := Finset.sum_mul _ _ _
            _ ≤ ∑ r ∈ I_bot, w r * ht (p r) :=
                Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hall_off r hr) (hw_nn r)
        linarith [hhty_split, hbot_ge, hTop_lo, hc_hi, hδ₀_pos]
      · intro hge_c
        by_contra hno_v
        have hall_on : ∀ r ∈ I_bot, ht (p r) = 0 := by
          intro r hr
          obtain ⟨htri, hmk, hB⟩ := hBot_info r hr
          have hon_C2 : projXY (p r) ∈ polyEdgeSet2D C₂ := by
            by_contra hnot
            exact hno_v ⟨projXY (p r), htri, hnot, hB, hmk ▸ hp_vert r⟩
          dsimp only [ht]
          rw [hmk, hZero_C2 (projXY (p r)) hon_C2, mul_zero]
        have hbot_zero : (∑ r ∈ I_bot, w r * ht (p r)) = 0 := by
          refine Finset.sum_eq_zero fun r hr => ?_
          rw [hall_on r hr, mul_zero]
        linarith [hhty_split, hbot_zero, hTop_hi, hc_lo, hδ₀_pos]

    have hRange4 : ∀ (a₀ a₁ a₂ a₃ : R3),
        ({a₀, a₁, a₂, a₃} : Set R3) = Set.range ![a₀, a₁, a₂, a₃] := by
      intro a₀ a₁ a₂ a₃
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp

    refine ⟨?_, ?_, ?_⟩

    
    · intro τ hτ c hc
      have hLen_Q : (List.ofFn (Q_fn τ c)).length = M_s := List.length_ofFn
      have hLen_G : (List.ofFn (G_fn τ c)).length = M_s := List.length_ofFn
      have hInv : ∀ q ∈ B_col2, ht (mkCubePt q (sgn * τ)) = c →
          ∃ m : Fin M_s, ∃ t ∈ Set.Icc (0 : ℝ) 1,
            let mp1 : Fin M_s := ⟨(m.val + 1) % M_s, Nat.mod_lt _ h0_Ms⟩
            q = (1 - t) • Q_fn τ c m + t • Q_fn τ c mp1 := by
        intro q hq hht_eq
        obtain ⟨T, hT_mem, Δ, hΔ_mem, hy_cell, _, _, _, hEx_u, hEx_v⟩ :=
          hTet_dichot τ hτ c hc q hq
        obtain ⟨u, hu_tri, hu_C2, hu_T⟩ := hEx_u (le_of_eq hht_eq)
        obtain ⟨v, hv_tri, hv_not_C2, _, hv_T⟩ := hEx_v (ge_of_eq hht_eq)
        have huv_tri : ({u, v} : Set (ℝ × ℝ)) ⊆ tri2Verts Δ := by
          rintro x (rfl | rfl) <;> assumption
        obtain ⟨k_rad, rfl, rfl⟩ := hRad_exh Δ hΔ_mem u v hu_C2 hv_not_C2 huv_tri
        have huv_T : ({mkCubePt (u_base k_rad) 0, mkCubePt (v_out k_rad) 0} : Set R3) ⊆ tetVertSet3 T := by
          rintro x (rfl | rfl) <;> assumption
        have hEx_m : ∃ m : Fin M_s, tetVertSet3 T = tetVertSet3 (T_of m) := by
          rcases hBundle.2.2.2.2.2 k_rad T hT_mem huv_T with h1 | h2 | ⟨m, _, _, h3⟩
          · exact ⟨lastIdx ⟨(k_rad.val + M₀ - 1) % M₀, Nat.mod_lt _ h0_M0⟩, h1⟩
          · exact ⟨lastIdx k_rad, h2⟩
          · exact ⟨m, h3⟩
        obtain ⟨m, hVerts_Tm⟩ := hEx_m
        have hm_s := hBundle.2.2.2.2.1 m
        dsimp only at hm_s
        have hTm_mem : T_of m ∈ tets := hm_s.2.1
        have hDet_T : 0 < tetDet T := (hMesh.2.2.1 T hT_mem).1
        have hDet_Tm : 0 < tetDet (T_of m) := (hMesh.2.2.1 (T_of m) hTm_mem).1
        let y := mkCubePt q (sgn * τ)
        have hy_Tm : y ∈ polyCellSet (tetCell (T_of m)) := by
          rw [(hMinFace (T_of m) hDet_Tm).1, ← hVerts_Tm, ← (hMinFace T hDet_T).1]
          exact hy_cell
        obtain ⟨A_m, hAm_eq⟩ := hMesh.2.2.2.2.2.1 (T_of m) hTm_mem
        have hSub_Tm : tetVertSet3 (T_of m) ⊆ polyCellSet (tetCell (T_of m)) := by
          rw [(hMinFace (T_of m) hDet_Tm).1]; exact subset_convexHull ℝ _
        have hht_4 : ∀ (a : Fin 4 → R3) (μ : Fin 4 → ℝ),
            tetVertSet3 (T_of m) = Set.range a →
            ∑ r : Fin 4, μ r = 1 →
            ∑ r : Fin 4, μ r • a r = y →
            μ 0 * ht (a 0) + μ 1 * ht (a 1) + μ 2 * ht (a 2) + μ 3 * ht (a 3) = c := by
          intro a μ hRa hμ_sum hμ_y
          have hmem_a : ∀ i : Fin 4, a i ∈ polyCellSet (tetCell (T_of m)) := fun i =>
            hSub_Tm (hRa ▸ Set.mem_range_self i)
          have hAy : Φ₂₁ y = ∑ r : Fin 4, μ r • Φ₂₁ (a r) := by
            rw [hAm_eq hy_Tm, ← hμ_y, hAff4 A_m a μ hμ_sum]
            refine Finset.sum_congr rfl fun r _ => by rw [hAm_eq (hmem_a r)]
          rw [← hht_eq]
          dsimp only [ht]
          rw [hAy, Fin.sum_univ_four]
          change μ 0 * (σ_side * (Φ₂₁ (a 0)) 2) + μ 1 * (σ_side * (Φ₂₁ (a 1)) 2) +
            μ 2 * (σ_side * (Φ₂₁ (a 2)) 2) + μ 3 * (σ_side * (Φ₂₁ (a 3)) 2) =
            σ_side * (μ 0 * (Φ₂₁ (a 0)) 2 + μ 1 * (Φ₂₁ (a 1)) 2 +
              μ 2 * (Φ₂₁ (a 2)) 2 + μ 3 * (Φ₂₁ (a 3)) 2)
          ring
        have hz_4 : ∀ (a : Fin 4 → R3) (μ : Fin 4 → ℝ),
            ∑ r : Fin 4, μ r • a r = y →
            μ 0 * (sgn * (a 0) 2) + μ 1 * (sgn * (a 1) 2) +
              μ 2 * (sgn * (a 2) 2) + μ 3 * (sgn * (a 3) 2) = τ := by
          intro a μ hμ_y
          have hy2 : sgn * (y 2) = τ := by
            change sgn * (sgn * τ) = τ
            rw [← mul_assoc, hsgn_sq, one_mul]
          rw [← hy2, ← hμ_y, Fin.sum_univ_four]
          change _ = sgn * (μ 0 * (a 0) 2 + μ 1 * (a 1) 2 + μ 2 * (a 2) 2 + μ 3 * (a 3) 2)
          ring

        let k0 := owner m
        let mp1 : Fin M_s := ⟨(m.val + 1) % M_s, Nat.mod_lt _ h0_Ms⟩
        let Y_m := shwSlicePt3D σ_side sgn Φ₂₁ (u_base k0) (v_out k0) (W_top m) τ c
        let Y_mp1 := shwSlicePt3D σ_side sgn Φ₂₁ (u_base (owner mp1)) (v_out (owner mp1)) (W_top mp1) τ c

        have hSuff_3D : (∃ t ∈ Set.Icc (0 : ℝ) 1, y = (1 - t) • Y_m + t • Y_mp1) →
            ∃ m' : Fin M_s, ∃ t ∈ Set.Icc (0 : ℝ) 1,
              let mp1' : Fin M_s := ⟨(m'.val + 1) % M_s, Nat.mod_lt _ h0_Ms⟩
              q = (1 - t) • Q_fn τ c m' + t • Q_fn τ c mp1' := by
          rintro ⟨t, ht_Icc, hy_eq⟩
          refine ⟨m, t, ht_Icc, ?_⟩
          have hproj : projXY y = projXY ((1 - t) • Y_m + t • Y_mp1) := congrArg projXY hy_eq
          exact hproj
        apply hSuff_3D

        have hc_lo : 4 * δ₀ / 5 ≤ c := by linarith [hc.1, hε_le5]
        have hc_hi : c ≤ 6 * δ₀ / 5 := by linarith [hc.2, hε_le5]

        by_cases hm_last : m = lastIdx k0
        · obtain ⟨hW0_ap, hW1_ap, htv⟩ := hm_s.2.2.2.2.1 hm_last
          have hCB := hBundle.2.2.1
          have hk0_lt : k0.val < M₀ := k0.isLt
          let kp1 : Fin M₀ := ⟨(k0.val + 1) % M₀, Nat.mod_lt _ h0_M0⟩
          have hmp1_eq : mp1 = firstIdx kp1 := by
            apply Fin.ext
            dsimp only [mp1, kp1]
            rw [hm_last]
            by_cases hk1 : k0.val + 1 < M₀
            · have hmod : (k0.val + 1) % M₀ = k0.val + 1 := Nat.mod_eq_of_lt hk1
              have hstep := hCB.2.2.2.1 k0 hk1
              have hlt_Ms : (lastIdx k0).val + 1 < M_s := by
                rw [hstep]; exact (firstIdx ⟨k0.val + 1, hk1⟩).isLt
              rw [Nat.mod_eq_of_lt hlt_Ms, hstep]
              congr 2; exact Fin.ext hmod.symm
            · have hk_top : k0 = ⟨M₀ - 1, Nat.sub_lt h0_M0 Nat.zero_lt_one⟩ :=
                Fin.ext (by dsimp [k0]; omega)
              have hlast_Ms : (lastIdx k0).val + 1 = M_s := by
                rw [hk_top]; exact hCB.2.2.2.2 h0_M0
              have hkp1_0 : (⟨(k0.val + 1) % M₀, Nat.mod_lt _ h0_M0⟩ : Fin M₀) = ⟨0, h0_M0⟩ :=
                Fin.ext (by dsimp; rw [show k0.val + 1 = M₀ by omega, Nat.mod_self])
              rw [hlast_Ms, Nat.mod_self, hkp1_0, hCB.2.2.1 h0_M0]
          have hown_mp1 : owner mp1 = kp1 := by
            rw [hmp1_eq]
            exact ((hCB.2.1 kp1).2 (firstIdx kp1)).mpr ⟨le_rfl, (hCB.2.1 kp1).1⟩

          let W_ap := mainApex (Δ_ring k0)
          have hWap_in_Tm : W_ap ∈ tetVertSet3 (T_of m) := by
            rw [htv]; exact Or.inr (Or.inr (Or.inr rfl))
          have hz_pos_ap : 0 < sgn * (W_ap 2) := by
            dsimp only [W_ap, k0]
            rw [← hW0_ap]
            exact hm_s.1
          obtain ⟨hz_ge_ap, hh_abs_ap⟩ := hVert_bounds (T_of m) hTm_mem W_ap hWap_in_Tm
          have hz_min_ap : z_min ≤ sgn * (W_ap 2) := hz_ge_ap hz_pos_ap
          set z_top : ℝ := sgn * (W_ap 2)
          set h_top : ℝ := ht W_ap
          have hz_top_ne : z_top ≠ 0 := ne_of_gt hz_pos_ap
          let γ : ℝ := τ / z_top
          have hγ_nn : 0 ≤ γ := div_nonneg hτ.1 (le_of_lt hz_pos_ap)
          have hγ_le_ez : γ ≤ ε_half / z_min :=
            le_trans (div_le_div_of_nonneg_right hτ.2 (le_of_lt hz_pos_ap))
              (div_le_div_of_nonneg_left (le_of_lt hε_half.1) hz_min hz_min_ap)
          have hγ_le_14 : γ ≤ 1 / 4 := le_trans hγ_le_ez hRatio_z
          have hγh_abs : |γ * h_top| ≤ δ₀ / 16 := by
            rw [abs_mul, abs_of_nonneg hγ_nn]
            exact le_trans (mul_le_mul hγ_le_ez hh_abs_ap (abs_nonneg _)
              (div_nonneg (le_of_lt hε_half.1) (le_of_lt hz_min))) hRatio_Mh
          rcases abs_le.mp hγh_abs with ⟨hγh_lo, hγh_hi⟩
          have hnum_pos : 0 < c - γ * h_top := by linarith [hc_lo, hγh_hi, hδ₀_pos]
          have hnum_hi : c - γ * h_top ≤ 101 * δ₀ / 80 := by linarith [hc_hi, hγh_lo]

          have hk0_dichot := (hRing.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k0).2.2.2.2.2
          have hLift3_4 : ∀ (p₀ p₁ p₂ : ℝ × ℝ),
              tri2Verts (Δ_ring k0) = {p₀, p₁, p₂} →
              ({mkCubePt (Δ_ring k0).1 0, mkCubePt (Δ_ring k0).2.1 0,
                mkCubePt (Δ_ring k0).2.2 0, W_ap} : Set R3) =
              {mkCubePt p₀ 0, mkCubePt p₁ 0, mkCubePt p₂ 0, W_ap} := by
            intro p₀ p₁ p₂ hS
            have hmem : ∀ p : ℝ × ℝ, p ∈ tri2Verts (Δ_ring k0) ↔ p = p₀ ∨ p = p₁ ∨ p = p₂ := by
              intro p; rw [hS]; rfl
            ext x
            constructor
            · rintro (rfl | rfl | rfl | rfl)
              · rcases (hmem (Δ_ring k0).1).mp (Or.inl rfl) with rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inl rfl))
              · rcases (hmem (Δ_ring k0).2.1).mp (Or.inr (Or.inl rfl)) with rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inl rfl))
              · rcases (hmem (Δ_ring k0).2.2).mp (Or.inr (Or.inr rfl)) with rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr rfl))
            · rintro (rfl | rfl | rfl | rfl)
              · rcases (hmem p₀).mpr (Or.inl rfl) with h | h | h <;> rw [h]
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inl rfl))
              · rcases (hmem p₁).mpr (Or.inr (Or.inl rfl)) with h | h | h <;> rw [h]
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inl rfl))
              · rcases (hmem p₂).mpr (Or.inr (Or.inr rfl)) with h | h | h <;> rw [h]
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr rfl))

          rcases hk0_dichot with ⟨hu_eq, _, htri⟩ | ⟨hv_eq, _, htri⟩
          · let U0 := mkCubePt (u_base k0) 0
            let V0 := mkCubePt (v_out k0) 0
            let V1 := mkCubePt (v_out kp1) 0
            let a : Fin 4 → R3 := ![U0, V0, V1, W_ap]
            have hRa : tetVertSet3 (T_of m) = Set.range a := by
              rw [htv, hLift3_4 (u_base k0) (v_out k0) (v_out kp1) htri, ← hRange4 U0 V0 V1 W_ap]
            obtain ⟨_, hEx_mu, _, _⟩ := (hMinFace (T_of m) hDet_Tm).2.2 a hRa
            obtain ⟨μ, hμ_nn, hμ_sum, hμ_y⟩ := hEx_mu y hy_Tm
            have hz_eq := hz_4 a μ hμ_y
            have hht_a := hht_4 a μ hRa hμ_sum hμ_y
            dsimp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hz_eq hht_a
            have hU0_z : U0 2 = 0 := rfl
            have hV0_z : V0 2 = 0 := rfl
            have hV1_z : V1 2 = 0 := rfl
            simp only [hU0_z, hV0_z, hV1_z, mul_zero, zero_add] at hz_eq
            have hμ3 : μ 3 = γ := by
              dsimp [γ]; rw [eq_div_iff hz_top_ne]; exact hz_eq
            have hht_U0 : ht U0 = 0 := by
              dsimp [ht, U0]; rw [hZero_C2 (u_base k0) (hUbase_C2 k0), mul_zero]
            set hv0 := ht V0
            set hv1 := ht V1
            have hhv0_gt : 4 * δ₀ < hv0 := by linarith [hHv_ge k0, hδ₀_lt_ht4]
            have hhv1_gt : 4 * δ₀ < hv1 := by linarith [hHv_ge kp1, hδ₀_lt_ht4]
            have hhv0_pos : 0 < hv0 := by linarith
            have hhv1_pos : 0 < hv1 := by linarith
            have hhv0_ne : hv0 ≠ 0 := ne_of_gt hhv0_pos
            have hhv1_ne : hv1 ≠ 0 := ne_of_gt hhv1_pos
            rw [hht_U0, mul_zero, zero_add, hμ3] at hht_a
            let num := c - γ * h_top
            have hnum_ne : num ≠ 0 := ne_of_gt hnum_pos
            have hsum_v : μ 1 * hv0 + μ 2 * hv1 = num := by dsimp [num]; linarith
            let t : ℝ := (μ 2 * hv1) / num
            have ht_nn : 0 ≤ t := div_nonneg (mul_nonneg (hμ_nn 2) (le_of_lt hhv1_pos)) (le_of_lt hnum_pos)
            have ht_le1 : t ≤ 1 := by
              dsimp [t]; rw [div_le_one hnum_pos]
              have h1_nn : 0 ≤ μ 1 * hv0 := mul_nonneg (hμ_nn 1) (le_of_lt hhv0_pos)
              linarith
            refine ⟨t, ⟨ht_nn, ht_le1⟩, ?_⟩
            rw [Fin.sum_univ_four] at hμ_sum hμ_y
            dsimp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hμ_y
            dsimp only [Y_m, Y_mp1]
            rw [hW0_ap, hW1_ap, hown_mp1, ← hu_eq]
            unfold shwSlicePt3D
            change y = (1 - t) • ((1 - num / hv0 - γ) • U0 + (num / hv0) • V0 + γ • W_ap) +
              t • ((1 - num / hv1 - γ) • U0 + (num / hv1) • V1 + γ • W_ap)
            have h1t_β0 : (1 - t) * (num / hv0) = μ 1 := by
              dsimp [t]; field_simp [hnum_ne, hhv0_ne]; linarith [hsum_v]
            have ht_β1 : t * (num / hv1) = μ 2 := by
              dsimp [t]; field_simp [hnum_ne, hhv1_ne]
            have h_α : (1 - t) * (1 - num / hv0 - γ) + t * (1 - num / hv1 - γ) = μ 0 := by
              linarith [h1t_β0, ht_β1, hμ_sum, hμ3]
            rw [← hμ_y, hμ3, ← h_α, ← h1t_β0, ← ht_β1]
            ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

          · let U0 := mkCubePt (u_base k0) 0
            let U1 := mkCubePt (u_base kp1) 0
            let V0 := mkCubePt (v_out k0) 0
            let a : Fin 4 → R3 := ![U0, U1, V0, W_ap]
            have hRa : tetVertSet3 (T_of m) = Set.range a := by
              rw [htv, hLift3_4 (u_base k0) (u_base kp1) (v_out k0) htri, ← hRange4 U0 U1 V0 W_ap]
            obtain ⟨_, hEx_mu, _, _⟩ := (hMinFace (T_of m) hDet_Tm).2.2 a hRa
            obtain ⟨μ, hμ_nn, hμ_sum, hμ_y⟩ := hEx_mu y hy_Tm
            have hz_eq := hz_4 a μ hμ_y
            have hht_a := hht_4 a μ hRa hμ_sum hμ_y
            dsimp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hz_eq hht_a
            have hU0_z : U0 2 = 0 := rfl
            have hU1_z : U1 2 = 0 := rfl
            have hV0_z : V0 2 = 0 := rfl
            simp only [hU0_z, hU1_z, hV0_z, mul_zero, zero_add] at hz_eq
            have hμ3 : μ 3 = γ := by
              dsimp [γ]; rw [eq_div_iff hz_top_ne]; exact hz_eq
            have hht_U0 : ht U0 = 0 := by
              dsimp [ht, U0]; rw [hZero_C2 (u_base k0) (hUbase_C2 k0), mul_zero]
            have hht_U1 : ht U1 = 0 := by
              dsimp [ht, U1]; rw [hZero_C2 (u_base kp1) (hUbase_C2 kp1), mul_zero]
            set hv0 := ht V0
            have hhv0_gt : 4 * δ₀ < hv0 := by linarith [hHv_ge k0, hδ₀_lt_ht4]
            have hhv0_pos : 0 < hv0 := by linarith
            have hhv0_ne : hv0 ≠ 0 := ne_of_gt hhv0_pos
            rw [hht_U0, hht_U1, mul_zero, mul_zero, zero_add, zero_add, hμ3] at hht_a
            let β := (c - γ * h_top) / hv0
            have hμ2 : μ 2 = β := by
              dsimp [β]; rw [eq_div_iff hhv0_ne]; linarith [hht_a]
            have hβ_lt_38 : β < 3 / 8 := by
              dsimp [β]; rw [div_lt_iff₀ hhv0_pos]; linarith [hnum_hi, hhv0_gt, hδ₀_pos]
            let α := 1 - β - γ
            have hα_pos : 0 < α := by dsimp [α]; linarith [hβ_lt_38, hγ_le_14]
            have hα_ne : α ≠ 0 := ne_of_gt hα_pos
            rw [Fin.sum_univ_four] at hμ_sum hμ_y
            have hμ01 : μ 0 + μ 1 = α := by dsimp [α]; linarith [hμ_sum, hμ2, hμ3]
            let t : ℝ := μ 1 / α
            have ht_nn : 0 ≤ t := div_nonneg (hμ_nn 1) (le_of_lt hα_pos)
            have ht_le1 : t ≤ 1 := by
              dsimp [t]; rw [div_le_one hα_pos]; linarith [hμ_nn 0, hμ01]
            refine ⟨t, ⟨ht_nn, ht_le1⟩, ?_⟩
            dsimp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hμ_y
            dsimp only [Y_m, Y_mp1]
            rw [hW0_ap, hW1_ap, hown_mp1, ← hv_eq]
            unfold shwSlicePt3D
            change y = (1 - t) • (α • U0 + β • V0 + γ • W_ap) +
              t • (α • U1 + β • V0 + γ • W_ap)
            have h1t_α : (1 - t) * α = μ 0 := by
              dsimp [t]; field_simp [hα_ne]; linarith [hμ01]
            have ht_α : t * α = μ 1 := by
              dsimp [t]; field_simp [hα_ne]
            rw [← hμ_y, hμ2, hμ3, ← h1t_α, ← ht_α]
            ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

        · obtain ⟨hown_mp1, htv⟩ := hm_s.2.2.2.2.2 hm_last
          let U0 := mkCubePt (u_base k0) 0
          let V0 := mkCubePt (v_out k0) 0
          let W0 := W_top m
          let W1 := W_top mp1
          let a : Fin 4 → R3 := ![U0, V0, W0, W1]
          have hRa : tetVertSet3 (T_of m) = Set.range a := by
            rw [htv, ← hRange4 U0 V0 W0 W1]
          obtain ⟨_, hEx_mu, _, _⟩ := (hMinFace (T_of m) hDet_Tm).2.2 a hRa
          obtain ⟨μ, hμ_nn, hμ_sum, hμ_y⟩ := hEx_mu y hy_Tm
          have hz_eq := hz_4 a μ hμ_y
          have hht_a := hht_4 a μ hRa hμ_sum hμ_y
          dsimp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hz_eq hht_a
          have hU0_z : U0 2 = 0 := rfl
          have hV0_z : V0 2 = 0 := rfl
          simp only [hU0_z, hV0_z, mul_zero, zero_add] at hz_eq
          have hht_U0 : ht U0 = 0 := by
            dsimp [ht, U0]; rw [hZero_C2 (u_base k0) (hUbase_C2 k0), mul_zero]
          rw [hht_U0, mul_zero, zero_add] at hht_a
          set z0 := sgn * (W0 2)
          set z1 := sgn * (W1 2)
          set hv := ht V0
          set h0 := ht W0
          set h1 := ht W1
          have hz0_pos : 0 < z0 := hm_s.1
          have hz1_pos : 0 < z1 := (hBundle.2.2.2.2.1 mp1).1
          have hz0_ne : z0 ≠ 0 := ne_of_gt hz0_pos
          have hz1_ne : z1 ≠ 0 := ne_of_gt hz1_pos
          have hhv_gt : 4 * δ₀ < hv := by linarith [hHv_ge k0, hδ₀_lt_ht4]
          have hhv_ne : hv ≠ 0 := ne_of_gt (by linarith [hhv_gt, hδ₀_pos])
          rw [Fin.sum_univ_four] at hμ_sum hμ_y
          dsimp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hμ_y

          by_cases hτ0 : τ = 0
          · rw [hτ0] at hz_eq
            have hμ2_0 : μ 2 = 0 := by nlinarith [hμ_nn 2, hμ_nn 3, hz0_pos, hz1_pos, hz_eq]
            have hμ3_0 : μ 3 = 0 := by nlinarith [hμ_nn 2, hμ_nn 3, hz0_pos, hz1_pos, hz_eq]
            rw [hμ2_0, hμ3_0, zero_mul, zero_mul, add_zero, add_zero] at hht_a
            have hμ1_val : μ 1 = c / hv := by rw [eq_div_iff hhv_ne]; exact hht_a
            have hμ0_val : μ 0 = 1 - c / hv := by linarith [hμ_sum, hμ1_val, hμ2_0, hμ3_0]
            refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
            rw [sub_zero, one_smul, zero_smul, add_zero]
            dsimp only [Y_m]
            rw [hτ0]
            unfold shwSlicePt3D
            change y = (1 - (c - (0 / z0) * h0) / hv - 0 / z0) • U0 +
              ((c - (0 / z0) * h0) / hv) • V0 + (0 / z0) • W0
            rw [zero_div, zero_mul, sub_zero, sub_zero, zero_smul, add_zero, ← hμ0_val, ← hμ1_val,
              ← hμ_y, hμ2_0, hμ3_0, zero_smul, zero_smul, add_zero, add_zero]
          · have hτ_pos : 0 < τ := lt_of_le_of_ne hτ.1 (Ne.symm hτ0)
            have hτ_ne : τ ≠ 0 := hτ0
            let t : ℝ := (μ 3 * z1) / τ
            have ht_nn : 0 ≤ t := div_nonneg (mul_nonneg (hμ_nn 3) (le_of_lt hz1_pos)) (le_of_lt hτ_pos)
            have ht_le1 : t ≤ 1 := by
              dsimp [t]; rw [div_le_one hτ_pos]
              have h2_nn : 0 ≤ μ 2 * z0 := mul_nonneg (hμ_nn 2) (le_of_lt hz0_pos)
              linarith [hz_eq]
            refine ⟨t, ⟨ht_nn, ht_le1⟩, ?_⟩
            dsimp only [Y_m, Y_mp1]
            rw [hown_mp1]
            unfold shwSlicePt3D
            let γ0 := τ / z0
            let γ1 := τ / z1
            let β0 := (c - γ0 * h0) / hv
            let β1 := (c - γ1 * h1) / hv
            let α0 := 1 - β0 - γ0
            let α1 := 1 - β1 - γ1
            change y = (1 - t) • (α0 • U0 + β0 • V0 + γ0 • W0) +
              t • (α1 • U0 + β1 • V0 + γ1 • W1)
            have h1t_γ0 : (1 - t) * γ0 = μ 2 := by
              dsimp [t, γ0]; field_simp [hτ_ne, hz0_ne]; linarith [hz_eq]
            have ht_γ1 : t * γ1 = μ 3 := by
              dsimp [t, γ1]; field_simp [hτ_ne, hz1_ne]
            have h_β : (1 - t) * β0 + t * β1 = μ 1 := by
              dsimp [β0, β1]
              have hnum : (1 - t) * (c - γ0 * h0) + t * (c - γ1 * h1) = c - μ 2 * h0 - μ 3 * h1 := by
                calc (1 - t) * (c - γ0 * h0) + t * (c - γ1 * h1)
                    = c - ((1 - t) * γ0) * h0 - (t * γ1) * h1 := by ring
                  _ = c - μ 2 * h0 - μ 3 * h1 := by rw [h1t_γ0, ht_γ1]
              have hc_sub : c - μ 2 * h0 - μ 3 * h1 = μ 1 * hv := by linarith [hht_a]
              field_simp [hhv_ne]
              linarith [hnum, hc_sub]
            have h_α : (1 - t) * α0 + t * α1 = μ 0 := by
              dsimp [α0, α1]
              linarith [h_β, h1t_γ0, ht_γ1, hμ_sum]
            rw [← hμ_y, ← h_α, ← h_β, ← h1t_γ0, ← ht_γ1]
            ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

      have hGet_mod : ∀ (f : Fin M_s → ℝ × ℝ) (n : ℕ) (h : (n + 1) % (List.ofFn f).length < (List.ofFn f).length),
          (List.ofFn f)[(n + 1) % (List.ofFn f).length]'h = f ⟨(n + 1) % M_s, Nat.mod_lt _ h0_Ms⟩ := by
        intro f n h
        rw [List.getElem_ofFn]
        congr 1; apply Fin.ext; dsimp; rw [List.length_ofFn]
      refine ⟨?_, ?_⟩
      · apply Set.Subset.antisymm
        · intro q hq
          rcases Set.mem_iUnion.mp hq with ⟨i, hi⟩
          let m : Fin M_s := ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hLen_Q⟩
          let mp1 : Fin M_s := ⟨(m.val + 1) % M_s, Nat.mod_lt _ h0_Ms⟩
          have hg0 : (List.ofFn (Q_fn τ c))[i.val]'i.isLt = Q_fn τ c m := List.getElem_ofFn _
          rw [hg0, hGet_mod (Q_fn τ c) i.val, segment_eq_image ℝ] at hi
          rcases hi with ⟨α_seg, hα_seg, rfl⟩
          obtain ⟨hq_B, hΦ_eq⟩ := hSeam τ hτ c hc m α_seg hα_seg
          refine ⟨hq_B, ?_⟩
          change σ_side * (Φ₂₁ (mkCubePt ((1 - α_seg) • Q_fn τ c m + α_seg • Q_fn τ c mp1) (sgn * τ))) 2 = c
          rw [hΦ_eq]
          change σ_side * (σ_side * c) = c
          rw [← mul_assoc, hσ_sq, one_mul]
        · rintro q ⟨hq_B, hht_c⟩
          obtain ⟨m, t, ht_Icc, hq_eq⟩ := hInv q hq_B hht_c
          let i : Fin (List.ofFn (Q_fn τ c)).length := ⟨m.val, by rw [hLen_Q]; exact m.isLt⟩
          let mp1 : Fin M_s := ⟨(m.val + 1) % M_s, Nat.mod_lt _ h0_Ms⟩
          refine Set.mem_iUnion.mpr ⟨i, ?_⟩
          have hg0 : (List.ofFn (Q_fn τ c))[i.val]'i.isLt = Q_fn τ c m := List.getElem_ofFn _
          rw [hg0, hGet_mod (Q_fn τ c) i.val, segment_eq_image ℝ]
          exact ⟨t, ht_Icc, hq_eq.symm⟩
      · intro q hq_B hht_c
        obtain ⟨m, t, ht_Icc, hq_eq⟩ := hInv q hq_B hht_c
        let i : Fin (List.ofFn (G_fn τ c)).length := ⟨m.val, by rw [hLen_G]; exact m.isLt⟩
        let mp1 : Fin M_s := ⟨(m.val + 1) % M_s, Nat.mod_lt _ h0_Ms⟩
        obtain ⟨_, hΦ_eq⟩ := hSeam τ hτ c hc m t ht_Icc
        change q = (1 - t) • Q_fn τ c m + t • Q_fn τ c mp1 at hq_eq
        change Φ₂₁ (mkCubePt ((1 - t) • Q_fn τ c m + t • Q_fn τ c mp1) (sgn * τ)) = _ at hΦ_eq
        rw [← hq_eq] at hΦ_eq
        refine Set.mem_iUnion.mpr ⟨i, ?_⟩
        have hg0 : (List.ofFn (G_fn τ c))[i.val]'i.isLt = G_fn τ c m := List.getElem_ofFn _
        rw [hg0, hGet_mod (G_fn τ c) i.val, segment_eq_image ℝ]
        refine ⟨t, ht_Icc, ?_⟩
        rw [hΦ_eq]; rfl

    
    · intro τ hτ c hc q hq hht_lt
      obtain ⟨T, hT_mem, Δ, _, hy_cell, _, hCell_B, hSeg_ht, hEx_u, _⟩ :=
        hTet_dichot τ hτ c hc q hq
      obtain ⟨u₀, _, hu₀_C2, hu₀_T⟩ := hEx_u (le_of_lt hht_lt)
      obtain ⟨_, _, W₀, hW₀_T, hz₀_pos⟩ := hMesh.2.2.1 T hT_mem
      obtain ⟨hz₀_ge, hhW₀_abs⟩ := hVert_bounds T hT_mem W₀ hW₀_T
      have hz₀_min : z_min ≤ sgn * (W₀ 2) := hz₀_ge hz₀_pos
      set z₀ := sgn * (W₀ 2)
      have hW₀_z_ne : W₀ 2 ≠ 0 := fun h0 => by
        dsimp [z₀] at hz₀_pos; rw [h0, mul_zero] at hz₀_pos; exact lt_irrefl 0 hz₀_pos
      let lam₀ := τ / z₀
      have hlam₀_nn : 0 ≤ lam₀ := div_nonneg hτ.1 (le_of_lt hz₀_pos)
      have hlam₀_le_τz : lam₀ ≤ τ / z_min :=
        div_le_div_of_nonneg_left hτ.1 hz_min hz₀_min
      have hlam₀_le_ez : lam₀ ≤ ε_half / z_min :=
        le_trans hlam₀_le_τz (div_le_div_of_nonneg_right hτ.2 (le_of_lt hz_min))
      have hlam₀_le1 : lam₀ ≤ 1 := le_trans hlam₀_le_ez (le_trans hRatio_z (by norm_num))

      have hDet_T : 0 < tetDet T := (hMesh.2.2.1 T hT_mem).1
      have hSub_T : tetVertSet3 T ⊆ polyCellSet (tetCell T) := by
        rw [(hMinFace T hDet_T).1]; exact subset_convexHull ℝ _
      have hu₀_cell : mkCubePt u₀ 0 ∈ polyCellSet (tetCell T) := hSub_T hu₀_T
      have hW₀_cell : W₀ ∈ polyCellSet (tetCell T) := hSub_T hW₀_T

      let y_near := (1 - lam₀) • mkCubePt u₀ 0 + lam₀ • W₀
      let q_near : ℝ × ℝ := (y_near 0, y_near 1)
      obtain ⟨hy_near_cell, hht_near⟩ := hSeg_ht (mkCubePt u₀ 0) hu₀_cell W₀ hW₀_cell lam₀ ⟨hlam₀_nn, hlam₀_le1⟩
      have hq_near_B : q_near ∈ B_col2 := hCell_B y_near hy_near_cell
      have hy_near_mk : mkCubePt q_near (sgn * τ) = y_near := by
        ext i
        fin_cases i
        · rfl
        · rfl
        · change sgn * τ = (1 - lam₀) * (mkCubePt u₀ 0) 2 + lam₀ * W₀ 2
          have hm0 : (mkCubePt u₀ 0) 2 = 0 := rfl
          rw [hm0, mul_zero, zero_add]
          dsimp [lam₀, z₀]
          field_simp [hsgn_ne, hW₀_z_ne]
          rw [hsgn_pow, one_mul]

      have hht_u₀ : ht (mkCubePt u₀ 0) = 0 := by
        dsimp [ht]; rw [hZero_C2 u₀ hu₀_C2, mul_zero]
      have hc_lo : 4 * δ₀ / 5 ≤ c := by linarith [hc.1, hε_le5]
      have hht_near_lt : ht y_near < c := by
        rw [hht_near, hht_u₀, mul_zero, zero_add]
        have hle_abs : lam₀ * ht W₀ ≤ lam₀ * |ht W₀| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hlam₀_nn
        have hle_Mh : lam₀ * |ht W₀| ≤ (ε_half / z_min) * M_h :=
          mul_le_mul hlam₀_le_ez hhW₀_abs (abs_nonneg _)
            (div_nonneg (le_of_lt hε_half.1) (le_of_lt hz_min))
        linarith [hle_abs, hle_Mh, hRatio_Mh, hc_lo, hδ₀_pos]

      have hW₀_box : |W₀ 0| < 1 ∧ |W₀ 1| < 1 := hRim_sub (hCell_B W₀ hW₀_cell).1
      have hu₀_box : |u₀.1| < 1 ∧ |u₀.2| < 1 :=
        hRim_sub (Or.inr (hC2_sub_rim (Or.inl hu₀_C2)))
      have hDist_le : dist q_near u₀ ≤ (2 / z_min) * τ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        have hd1 : |q_near.1 - u₀.1| = lam₀ * |W₀ 0 - u₀.1| := by
          have hsub : q_near.1 - u₀.1 = lam₀ * (W₀ 0 - u₀.1) := by
            change ((1 - lam₀) * u₀.1 + lam₀ * W₀ 0) - u₀.1 = _
            ring
          rw [hsub, abs_mul, abs_of_nonneg hlam₀_nn]
        have hd2 : |q_near.2 - u₀.2| = lam₀ * |W₀ 1 - u₀.2| := by
          have hsub : q_near.2 - u₀.2 = lam₀ * (W₀ 1 - u₀.2) := by
            change ((1 - lam₀) * u₀.2 + lam₀ * W₀ 1) - u₀.2 = _
            ring
          rw [hsub, abs_mul, abs_of_nonneg hlam₀_nn]
        have hb1 : |W₀ 0 - u₀.1| ≤ 2 := by
          rcases abs_lt.mp hW₀_box.1 with ⟨_, _⟩
          rcases abs_lt.mp hu₀_box.1 with ⟨_, _⟩
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hb2 : |W₀ 1 - u₀.2| ≤ 2 := by
          rcases abs_lt.mp hW₀_box.2 with ⟨_, _⟩
          rcases abs_lt.mp hu₀_box.2 with ⟨_, _⟩
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        rw [hd1, hd2]
        have hm1 : lam₀ * |W₀ 0 - u₀.1| ≤ (2 / z_min) * τ := by
          calc lam₀ * |W₀ 0 - u₀.1| ≤ lam₀ * 2 := mul_le_mul_of_nonneg_left hb1 hlam₀_nn
            _ ≤ (τ / z_min) * 2 := mul_le_mul_of_nonneg_right hlam₀_le_τz (by norm_num)
            _ = (2 / z_min) * τ := by ring
        have hm2 : lam₀ * |W₀ 1 - u₀.2| ≤ (2 / z_min) * τ := by
          calc lam₀ * |W₀ 1 - u₀.2| ≤ lam₀ * 2 := mul_le_mul_of_nonneg_left hb2 hlam₀_nn
            _ ≤ (τ / z_min) * 2 := mul_le_mul_of_nonneg_right hlam₀_le_τz (by norm_num)
            _ = (2 / z_min) * τ := by ring
        exact max_le hm1 hm2

      refine ⟨u₀, hu₀_C2, q_near, hq_near_B, hDist_le, ?_⟩
      intro θ hθ q_θ
      let y := mkCubePt q (sgn * τ)
      have hy_θ : mkCubePt q_θ (sgn * τ) = (1 - θ) • y + θ • y_near := by
        rw [← hy_near_mk]
        ext i
        (fin_cases i <;> simp [mkCubePt, BraidClosure.mkR3, q_θ, y]); ring
      obtain ⟨hθ_cell, hht_θ⟩ := hSeg_ht y hy_cell y_near hy_near_cell θ hθ
      refine ⟨?_, ?_⟩
      · have hb := hCell_B (mkCubePt q_θ (sgn * τ)) (hy_θ ▸ hθ_cell)
        exact hb
      · change ht (mkCubePt q_θ (sgn * τ)) < c
        rw [hy_θ, hht_θ]
        have h1θ_nn : 0 ≤ 1 - θ := by linarith [hθ.2]
        rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
        · linarith [hht_lt]
        · nlinarith [h1θ_nn, hθ_pos, hht_lt, hht_near_lt]

    
    · intro τ hτ c hc q hq hht_c
      obtain ⟨T, hT_mem, Δ, hΔ_mem, hy_cell, _, hCell_B, hSeg_ht, _, hEx_v⟩ :=
        hTet_dichot τ hτ c hc q hq
      obtain ⟨p_v, hpv_tri, hpv_not_C2, hpv_B, hpv_T⟩ := hEx_v (ge_of_eq hht_c)
      have hDet_T : 0 < tetDet T := (hMesh.2.2.1 T hT_mem).1
      have hSub_T : tetVertSet3 T ⊆ polyCellSet (tetCell T) := by
        rw [(hMinFace T hDet_T).1]; exact subset_convexHull ℝ _
      have hpv_cell : mkCubePt p_v 0 ∈ polyCellSet (tetCell T) := hSub_T hpv_T
      have hhv_ge : h_touch ≤ ht (mkCubePt p_v 0) :=
        hRing.2.2.2.2.2.2.1 Δ hΔ_mem p_v hpv_tri hpv_not_C2
      refine ⟨p_v, hpv_B, hhv_ge, ?_⟩
      intro lam hlam y_lam
      obtain ⟨hlam_cell, hht_lam⟩ :=
        hSeg_ht (mkCubePt q (sgn * τ)) hy_cell (mkCubePt p_v 0) hpv_cell lam hlam
      refine ⟨hCell_B y_lam hlam_cell, ?_⟩
      change ht y_lam = (1 - lam) * c + lam * ht (mkCubePt p_v 0)
      rw [hht_lam]
      dsimp only [ht]
      rw [hht_c]

  intro C₁ C₂ C₂_rim ε₀ σ_side Φ₂₁ C₂_sub T₀ isPos tets mainApex edgeFan
    d_rim h_touch h_rim M₀ idx_base first_ring last_ring u_base v_out Δ_ring W₁ δ₀
    hRim_sub hC2_sub_rim hε₀ hσ_side
    B_col2 W_col2 hInj_Φ21 hZero_C2 hBaseTri hMesh hRing hδ₀ K₀ Γ₀

  obtain ⟨hMinFace, hFlatten⟩ := h_s3
  let sgn : ℝ := if isPos then 1 else -1
  have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; cases isPos <;> norm_num
  have hM0_ge3 : 3 ≤ M₀ := hRing.2.2.2.1
  have h0_M0 : 0 < M₀ := by omega
  have hδ₀_pos : 0 < δ₀ := hδ₀.1
  have hδ₀_lt_cap : δ₀ < min (h_touch / 4) (h_rim / 4) := hδ₀.2

  
  let _ : DecidableEq R3 := Classical.decEq R3
  let V_all : Finset R3 :=
    (tets.flatMap (fun T => [T.1, T.2.1, T.2.2.1, T.2.2.2])).toFinset
  have hMem_Vall : ∀ T ∈ tets, ∀ v ∈ tetVertSet3 T, v ∈ V_all := by
    intro T hT v hv
    rw [List.mem_toFinset, List.mem_flatMap]
    refine ⟨T, hT, ?_⟩
    rcases hv with rfl | rfl | rfl | rfl <;> simp

  let _ : DecidablePred (fun w : R3 => 0 < sgn * (w 2)) := Classical.decPred _
  let V_top_all : Finset R3 := V_all.filter (fun w => 0 < sgn * (w 2))
  have hVtop_ne : V_top_all.Nonempty := by
    obtain ⟨T₀_w, hT₀_w⟩ := List.exists_mem_of_ne_nil tets hMesh.1
    obtain ⟨_, _, v₀, hv₀_T, hv₀_pos⟩ := hMesh.2.2.1 T₀_w hT₀_w
    exact ⟨v₀, Finset.mem_filter.mpr ⟨hMem_Vall T₀_w hT₀_w v₀ hv₀_T, hv₀_pos⟩⟩

  obtain ⟨w_min, hw_min_mem, hw_min_le⟩ :=
    Finset.exists_min_image V_top_all (fun w => sgn * (w 2)) hVtop_ne
  let z_min : ℝ := sgn * (w_min 2)
  have hz_min_pos : 0 < z_min := (Finset.mem_filter.mp hw_min_mem).2

  let M_h : ℝ := 1 + ∑ v ∈ V_all, |σ_side * (Φ₂₁ v) 2|
  have hSum_Mh_nn : 0 ≤ ∑ v ∈ V_all, |σ_side * (Φ₂₁ v) 2| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hMh_ge1 : 1 ≤ M_h := by dsimp [M_h]; linarith
  have hMh_pos : 0 < M_h := by linarith

  have hVert_bounds : ∀ T ∈ tets, ∀ v ∈ tetVertSet3 T,
      (0 < sgn * (v 2) → z_min ≤ sgn * (v 2)) ∧ |σ_side * (Φ₂₁ v) 2| ≤ M_h := by
    intro T hT v hv
    have hv_all : v ∈ V_all := hMem_Vall T hT v hv
    refine ⟨fun hpos => hw_min_le v (Finset.mem_filter.mpr ⟨hv_all, hpos⟩), ?_⟩
    have hle : |σ_side * (Φ₂₁ v) 2| ≤ ∑ u ∈ V_all, |σ_side * (Φ₂₁ u) 2| :=
      Finset.single_le_sum (f := fun u : R3 => |σ_side * (Φ₂₁ u) 2|)
        (fun _ _ => abs_nonneg _) hv_all
    dsimp [M_h]; linarith

  let B_near : ℝ := 2 / z_min
  have hB_near_pos : 0 < B_near := div_pos (by norm_num) hz_min_pos
  let h_cap : ℝ := min (h_touch / 4) (h_rim / 4)
  let ε_half : ℝ := min (min (ε₀ / 2) (δ₀ / 5))
    (min ((h_cap - δ₀) / 2) (min (z_min / 4) ((z_min * δ₀) / (16 * M_h))))

  have hε_half_pos : 0 < ε_half := by
    refine lt_min (lt_min (by linarith) (by linarith))
      (lt_min (by dsimp [h_cap]; linarith [hδ₀_lt_cap])
        (lt_min (by linarith) (div_pos (mul_pos hz_min_pos hδ₀_pos) (by linarith))))
  have hε_le_e02 : ε_half ≤ ε₀ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε_le5 : ε_half ≤ δ₀ / 5 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hε_le_cap : ε_half ≤ (h_cap - δ₀) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε_le_z4 : ε_half ≤ z_min / 4 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε_le_zMh : ε_half ≤ (z_min * δ₀) / (16 * M_h) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))

  have hε_Ioo : ε_half ∈ Set.Ioo (0 : ℝ) ε₀ := ⟨hε_half_pos, by linarith [hε_le_e02, hε₀]⟩
  have hε_top : δ₀ + ε_half < min (h_touch / 4) (h_rim / 4) := by
    change δ₀ + ε_half < h_cap
    linarith [hε_le_cap, hδ₀_lt_cap]
  have hRatio_z : ε_half / z_min ≤ 1 / 4 := by
    rw [div_le_iff₀ hz_min_pos]; linarith [hε_le_z4]
  have hRatio_Mh : (ε_half / z_min) * M_h ≤ δ₀ / 16 := by
    have h1 : ε_half * (16 * M_h) ≤ z_min * δ₀ :=
      (le_div_iff₀ (by linarith [hMh_pos] : (0 : ℝ) < 16 * M_h)).mp hε_le_zMh
    have h2 : (ε_half * M_h) / z_min ≤ δ₀ / 16 := by
      rw [div_le_iff₀ hz_min_pos]; linarith
    calc (ε_half / z_min) * M_h = (ε_half * M_h) / z_min := by ring
      _ ≤ δ₀ / 16 := h2

  
  let km1_fn : Fin M₀ → Fin M₀ := fun k => ⟨(k.val + M₀ - 1) % M₀, Nat.mod_lt _ h0_M0⟩
  have hkm1_ne : ∀ k : Fin M₀, km1_fn k ≠ k := by
    intro k hk_eq
    have hval := congrArg Fin.val hk_eq
    dsimp [km1_fn] at hval
    by_cases hk0 : k.val = 0
    · rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hval; omega
    · rw [show k.val + M₀ - 1 = (k.val - 1) + M₀ by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hval
      omega

  have hkm1_kp1 : ∀ k : Fin M₀,
      km1_fn ⟨(k.val + 1) % M₀, Nat.mod_lt _ h0_M0⟩ = k := by
    intro k
    apply Fin.ext
    dsimp [km1_fn]
    by_cases hk1 : k.val + 1 < M₀
    · rw [Nat.mod_eq_of_lt hk1, show k.val + 1 + M₀ - 1 = k.val + M₀ by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
    · rw [show k.val + 1 = M₀ by omega, Nat.mod_self, Nat.zero_add,
        Nat.mod_eq_of_lt (by omega)]
      omega

  have hInj_Δring : Function.Injective Δ_ring :=
    hRing.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRing_k := hRing.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

  have hUbase_C2 : ∀ k : Fin M₀, u_base k ∈ polyEdgeSet2D C₂ := by
    intro k
    rw [← hBaseTri.2.1, (hRing_k k).1]
    exact Set.mem_iUnion.mpr ⟨idx_base k, left_mem_segment ℝ _ _⟩

  let fans : Fin M₀ → List R3 := fun k =>
    edgeFan (Δ_ring (km1_fn k)) (Δ_ring k) (u_base k) (v_out k)

  have hFan_spec : ∀ k : Fin M₀,
      1 ≤ (fans k).length ∧
      (fans k).Nodup ∧
      (∀ w ∈ fans k, 0 < sgn * (w 2)) ∧
      (∀ h0 : 0 < (fans k).length, (fans k)[0]'h0 = mainApex (Δ_ring (km1_fn k))) ∧
      (∀ hL : (fans k).length - 1 < (fans k).length,
        (fans k)[(fans k).length - 1]'hL = mainApex (Δ_ring k)) ∧
      (∀ (j : ℕ) (hj : j + 1 < (fans k).length),
        ∃ T ∈ tets, tetVertSet3 T =
          {mkCubePt (u_base k) 0, mkCubePt (v_out k) 0,
           (fans k)[j]'(Nat.lt_of_succ_lt hj), (fans k)[j + 1]'hj}) ∧
      (∀ T ∈ tets, ({mkCubePt (u_base k) 0, mkCubePt (v_out k) 0} : Set R3) ⊆ tetVertSet3 T →
        tetVertSet3 T = {mkCubePt (Δ_ring (km1_fn k)).1 0, mkCubePt (Δ_ring (km1_fn k)).2.1 0,
          mkCubePt (Δ_ring (km1_fn k)).2.2 0, mainApex (Δ_ring (km1_fn k))} ∨
        tetVertSet3 T = {mkCubePt (Δ_ring k).1 0, mkCubePt (Δ_ring k).2.1 0,
          mkCubePt (Δ_ring k).2.2 0, mainApex (Δ_ring k)} ∨
        ∃ (j : ℕ) (hj : j + 1 < (fans k).length),
          tetVertSet3 T =
            {mkCubePt (u_base k) 0, mkCubePt (v_out k) 0,
             (fans k)[j]'(Nat.lt_of_succ_lt hj), (fans k)[j + 1]'hj}) := by
    intro k
    have hk_s := hRing_k k
    exact hMesh.2.2.2.2.2.2.2.2 (Δ_ring (km1_fn k)) (hRing_k (km1_fn k)).2.2.1
      (Δ_ring k) hk_s.2.2.1 (fun h => hkm1_ne k (hInj_Δring h))
      (u_base k) (v_out k) (hUbase_C2 k) hk_s.2.1.2
      hk_s.2.2.2.1 hk_s.2.2.2.2.1

  obtain ⟨M_s, owner, firstIdx, lastIdx, W_top, hMs_ge_M0, hCB, hOff_fwd, hOff_bwd⟩ :=
    hFlatten M₀ fans h0_M0 (fun k => (hFan_spec k).1)
  have h0_Ms : 0 < M_s := lt_of_lt_of_le h0_M0 hMs_ge_M0

  have hW_inj_block : ∀ m₁ m₂ : Fin M_s,
      owner m₁ = owner m₂ → W_top m₁ = W_top m₂ → m₁ = m₂ := by
    intro m₁ m₂ hown hW_eq
    let k := owner m₁
    obtain ⟨j₁, hj₁, hm1_val, hW1⟩ := hOff_bwd m₁
    obtain ⟨j₂, hj₂, hm2_val, hW2⟩ := hOff_bwd m₂
    have hj2_k : j₂ < (fans k).length := by dsimp [k]; rw [hown]; exact hj₂
    have hW2_k : W_top m₂ = (fans k)[j₂]'hj2_k := by
      rw [hW2]
      clear hW2
      revert hj₂ hj2_k
      dsimp [k]; rw [hown]
      intro _ _; rfl
    have hget_eq : (fans k).get ⟨j₁, hj₁⟩ = (fans k).get ⟨j₂, hj2_k⟩ := by
      change (fans k)[j₁]'hj₁ = (fans k)[j₂]'hj2_k
      rw [← hW1, ← hW2_k, hW_eq]
    have hfin_eq := (List.nodup_iff_injective_get.mp (hFan_spec k).2.1) hget_eq
    have hj_eq : j₁ = j₂ := congrArg Fin.val hfin_eq
    apply Fin.ext
    rw [hm1_val, hm2_val, ← hown, hj_eq]

  have hW_zpos : ∀ m : Fin M_s, 0 < sgn * ((W_top m) 2) := by
    intro m
    obtain ⟨j, hj, _, hW_eq⟩ := hOff_bwd m
    rw [hW_eq]
    exact (hFan_spec (owner m)).2.2.1 _ (List.getElem_mem _)

  have hTri_sub_4 : ∀ (Δ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (p : ℝ × ℝ),
      p ∈ tri2Verts Δ →
      mkCubePt p 0 ∈ ({mkCubePt Δ.1 0, mkCubePt Δ.2.1 0, mkCubePt Δ.2.2 0, mainApex Δ} : Set R3) := by
    intro Δ p hp
    rcases hp with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))

  have hEx_Tof : ∀ m : Fin M_s,
      let mp1 : Fin M_s := ⟨(m.val + 1) % M_s, Nat.mod_lt _ h0_Ms⟩
      let k0 : Fin M₀ := owner m
      let k1 : Fin M₀ := owner mp1
      ∃ T ∈ tets,
        ({mkCubePt (u_base k0) 0, mkCubePt (v_out k0) 0, W_top m} : Set R3) ⊆ tetVertSet3 T ∧
        ({mkCubePt (u_base k1) 0, mkCubePt (v_out k1) 0, W_top mp1} : Set R3) ⊆ tetVertSet3 T ∧
        (m = lastIdx k0 →
          W_top m = mainApex (Δ_ring k0) ∧
          W_top mp1 = mainApex (Δ_ring k0) ∧
          tetVertSet3 T =
            {mkCubePt (Δ_ring k0).1 0, mkCubePt (Δ_ring k0).2.1 0,
             mkCubePt (Δ_ring k0).2.2 0, mainApex (Δ_ring k0)}) ∧
        (m ≠ lastIdx k0 →
          owner mp1 = k0 ∧
          tetVertSet3 T =
            {mkCubePt (u_base k0) 0, mkCubePt (v_out k0) 0, W_top m, W_top mp1}) := by
    intro m mp1 k0 k1
    by_cases hm_last : m = lastIdx k0
    · obtain ⟨_, ⟨T, ⟨hT_mem, _, hT_verts⟩, _⟩⟩ :=
        hMesh.2.2.2.2.2.2.2.1 (Δ_ring k0) (hRing_k k0).2.2.1
      let kp1 : Fin M₀ := ⟨(k0.val + 1) % M₀, Nat.mod_lt _ h0_M0⟩
      have hmp1_eq : mp1 = firstIdx kp1 := by
        apply Fin.ext
        dsimp only [mp1, kp1]
        rw [hm_last]
        by_cases hk1 : k0.val + 1 < M₀
        · have hmod : (k0.val + 1) % M₀ = k0.val + 1 := Nat.mod_eq_of_lt hk1
          have hstep := hCB.2.2.2.1 k0 hk1
          have hlt_Ms : (lastIdx k0).val + 1 < M_s := by
            rw [hstep]; exact (firstIdx ⟨k0.val + 1, hk1⟩).isLt
          rw [Nat.mod_eq_of_lt hlt_Ms, hstep]
          congr 2; exact Fin.ext hmod.symm
        · have hk0_lt : k0.val < M₀ := k0.isLt
          have hk_top : k0 = ⟨M₀ - 1, Nat.sub_lt h0_M0 Nat.zero_lt_one⟩ :=
            Fin.ext (by dsimp [k0]; omega)
          have hlast_Ms : (lastIdx k0).val + 1 = M_s := by
            rw [hk_top]; exact hCB.2.2.2.2 h0_M0
          have hkp1_0 : (⟨(k0.val + 1) % M₀, Nat.mod_lt _ h0_M0⟩ : Fin M₀) = ⟨0, h0_M0⟩ :=
            Fin.ext (by dsimp; rw [show k0.val + 1 = M₀ by omega, Nat.mod_self])
          rw [hlast_Ms, Nat.mod_self, hkp1_0, hCB.2.2.1 h0_M0]
      have hk1_eq : k1 = kp1 := by
        dsimp [k1]; rw [hmp1_eq]
        exact ((hCB.2.1 kp1).2 (firstIdx kp1)).mpr ⟨le_rfl, (hCB.2.1 kp1).1⟩
      obtain ⟨hlen_k0, hfwd_k0⟩ := hOff_fwd k0
      have hlen_pos_k0 : 1 ≤ (fans k0).length := (hFan_spec k0).1
      have hj_last : (fans k0).length - 1 < (fans k0).length := by omega
      obtain ⟨m_l, hml_val, _, hWl_eq⟩ := hfwd_k0 ((fans k0).length - 1) hj_last
      have hml_eq_m : m_l = m := by
        apply Fin.ext
        have hfl_le : (firstIdx k0).val ≤ (lastIdx k0).val := (hCB.2.1 k0).1
        rw [hm_last]; omega
      have hWm_ap : W_top m = mainApex (Δ_ring k0) := by
        rw [← hml_eq_m, hWl_eq, (hFan_spec k0).2.2.2.2.1 hj_last]
      obtain ⟨_, hfwd_kp1⟩ := hOff_fwd kp1
      have hj0_kp1 : 0 < (fans kp1).length := (hFan_spec kp1).1
      obtain ⟨m_f, hmf_val, _, hWf_eq⟩ := hfwd_kp1 0 hj0_kp1
      have hmf_eq_mp1 : m_f = mp1 := by
        rw [hmp1_eq]; apply Fin.ext; omega
      have hWmp1_ap : W_top mp1 = mainApex (Δ_ring k0) := by
        rw [← hmf_eq_mp1, hWf_eq, (hFan_spec kp1).2.2.2.1 hj0_kp1, hkm1_kp1 k0]
      refine ⟨T, hT_mem, ?_, ?_, fun _ => ⟨hWm_ap, hWmp1_ap, hT_verts⟩,
        fun hne => absurd hm_last hne⟩
      · rw [hT_verts, hWm_ap]
        rintro x (rfl | rfl | rfl)
        · exact hTri_sub_4 _ _ ((hRing_k k0).2.2.2.2.1 (Or.inl rfl))
        · exact hTri_sub_4 _ _ ((hRing_k k0).2.2.2.2.1 (Or.inr rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rw [hT_verts, hWmp1_ap, hk1_eq]
        have hsub_kp1 : ({u_base kp1, v_out kp1} : Set (ℝ × ℝ)) ⊆ tri2Verts (Δ_ring k0) := by
          have hs := (hRing_k kp1).2.2.2.1
          change {u_base kp1, v_out kp1} ⊆
            tri2Verts (Δ_ring (km1_fn ⟨(k0.val + 1) % M₀, Nat.mod_lt _ h0_M0⟩)) at hs
          rwa [hkm1_kp1 k0] at hs
        rintro x (rfl | rfl | rfl)
        · exact hTri_sub_4 _ _ (hsub_kp1 (Or.inl rfl))
        · exact hTri_sub_4 _ _ (hsub_kp1 (Or.inr rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
    · dsimp only [k0, mp1, k1] at *
      obtain ⟨hlen_k0, hfwd_k0⟩ := hOff_fwd (owner m)
      obtain ⟨j, hj, hm_val, hWm_eq⟩ := hOff_bwd m
      have hm_bounds := ((hCB.2.1 (owner m)).2 m).mp rfl
      have hm_lt_last : m.val < (lastIdx (owner m)).val :=
        lt_of_le_of_ne hm_bounds.2 (fun hv => hm_last (Fin.ext hv))
      have hj1_lt : j + 1 < (fans (owner m)).length := by omega
      have hmp1_val : (⟨(m.val + 1) % M_s, Nat.mod_lt _ h0_Ms⟩ : Fin M_s).val = m.val + 1 :=
        Nat.mod_eq_of_lt (lt_of_le_of_lt hm_lt_last (lastIdx (owner m)).isLt)
      have hk1_eq_k0 : owner ⟨(m.val + 1) % M_s, Nat.mod_lt _ h0_Ms⟩ = owner m :=
        ((hCB.2.1 (owner m)).2 ⟨(m.val + 1) % M_s, Nat.mod_lt _ h0_Ms⟩).mpr ⟨by omega, by omega⟩
      obtain ⟨m_n, hmn_val, _, hWn_eq⟩ := hfwd_k0 (j + 1) hj1_lt
      have hmn_eq_mp1 : m_n = ⟨(m.val + 1) % M_s, Nat.mod_lt _ h0_Ms⟩ := by apply Fin.ext; omega
      have hWmp1_eq : W_top ⟨(m.val + 1) % M_s, Nat.mod_lt _ h0_Ms⟩ = (fans (owner m))[j + 1]'hj1_lt := by
        rw [← hmn_eq_mp1, hWn_eq]
      obtain ⟨T, hT_mem, hT_verts⟩ := (hFan_spec (owner m)).2.2.2.2.2.1 j hj1_lt
      have hT_verts' : tetVertSet3 T =
          {mkCubePt (u_base (owner m)) 0, mkCubePt (v_out (owner m)) 0,
           W_top m, W_top ⟨(m.val + 1) % M_s, Nat.mod_lt _ h0_Ms⟩} := by
        rw [hT_verts, ← hWm_eq, ← hWmp1_eq]
      refine ⟨T, hT_mem, ?_, ?_, fun h_eq => absurd h_eq hm_last,
        fun _ => ⟨hk1_eq_k0, hT_verts'⟩⟩
      · rw [hT_verts']
        rintro x (rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      · rw [hT_verts', hk1_eq_k0]
        rintro x (rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr rfl))

  let T_of : Fin M_s → Tet3 := fun m => Classical.choose (hEx_Tof m)
  have hTof_spec : ∀ m : Fin M_s,
      let mp1 : Fin M_s := ⟨(m.val + 1) % M_s, Nat.mod_lt _ h0_Ms⟩
      let k0 : Fin M₀ := owner m
      let k1 : Fin M₀ := owner mp1
      T_of m ∈ tets ∧
      ({mkCubePt (u_base k0) 0, mkCubePt (v_out k0) 0, W_top m} : Set R3) ⊆ tetVertSet3 (T_of m) ∧
      ({mkCubePt (u_base k1) 0, mkCubePt (v_out k1) 0, W_top mp1} : Set R3) ⊆ tetVertSet3 (T_of m) ∧
      (m = lastIdx k0 →
        W_top m = mainApex (Δ_ring k0) ∧
        W_top mp1 = mainApex (Δ_ring k0) ∧
        tetVertSet3 (T_of m) =
          {mkCubePt (Δ_ring k0).1 0, mkCubePt (Δ_ring k0).2.1 0,
           mkCubePt (Δ_ring k0).2.2 0, mainApex (Δ_ring k0)}) ∧
      (m ≠ lastIdx k0 →
        owner mp1 = k0 ∧
        tetVertSet3 (T_of m) =
          {mkCubePt (u_base k0) 0, mkCubePt (v_out k0) 0, W_top m, W_top mp1}) :=
    fun m => Classical.choose_spec (hEx_Tof m)

  have hBundle : ShwFanTetBundle isPos tets mainApex M₀ u_base v_out Δ_ring
      M_s owner firstIdx lastIdx W_top T_of := by
    refine ⟨hM0_ge3, hMs_ge_M0, hCB, hW_inj_block,
      fun m => ⟨hW_zpos m, hTof_spec m⟩, ?_⟩
    intro k km1 T hT hSub_uv
    rcases (hFan_spec k).2.2.2.2.2.2 T hT hSub_uv with hL | hR | ⟨j, hj1, hWedge⟩
    · left
      have hown_lm1 : owner (lastIdx km1) = km1 :=
        ((hCB.2.1 km1).2 (lastIdx km1)).mpr ⟨(hCB.2.1 km1).1, le_rfl⟩
      have hlast_eq : lastIdx km1 = lastIdx (owner (lastIdx km1)) := by rw [hown_lm1]
      obtain ⟨_, _, htv⟩ := (hTof_spec (lastIdx km1)).2.2.2.1 hlast_eq
      rw [hown_lm1] at htv
      exact hL.trans htv.symm
    · right; left
      have hown_lk : owner (lastIdx k) = k :=
        ((hCB.2.1 k).2 (lastIdx k)).mpr ⟨(hCB.2.1 k).1, le_rfl⟩
      have hlast_eq : lastIdx k = lastIdx (owner (lastIdx k)) := by rw [hown_lk]
      obtain ⟨_, _, htv⟩ := (hTof_spec (lastIdx k)).2.2.2.1 hlast_eq
      rw [hown_lk] at htv
      exact hR.trans htv.symm
    · right; right
      obtain ⟨hlen_k, hfwd_k⟩ := hOff_fwd k
      obtain ⟨m, hm_val, hm_own, hWm⟩ := hfwd_k j (Nat.lt_of_succ_lt hj1)
      obtain ⟨m_n, hmn_val, _, hWmn⟩ := hfwd_k (j + 1) hj1
      have hfl_le : (firstIdx k).val ≤ (lastIdx k).val := (hCB.2.1 k).1
      have hm_lt_last : m.val < (lastIdx k).val := by omega
      have hm_ne_last : m ≠ lastIdx k := fun h => by
        have hv := congrArg Fin.val h; omega
      have hm_ne_own : m ≠ lastIdx (owner m) := by rw [hm_own]; exact hm_ne_last
      obtain ⟨_, htv⟩ := (hTof_spec m).2.2.2.2 hm_ne_own
      have hmp1_eq_mn : (⟨(m.val + 1) % M_s, Nat.mod_lt _ h0_Ms⟩ : Fin M_s) = m_n := by
        apply Fin.ext
        dsimp
        rw [Nat.mod_eq_of_lt (lt_of_le_of_lt hm_lt_last (lastIdx k).isLt)]
        omega
      refine ⟨m, hm_own, hm_ne_last, ?_⟩
      rw [hWedge, htv, hm_own, hWm, hmp1_eq_mn, hWmn]

  
  have hW_top_bounds : ∀ m : Fin M_s,
      z_min ≤ sgn * ((W_top m) 2) ∧ |σ_side * (Φ₂₁ (W_top m)) 2| ≤ M_h := by
    intro m
    have hm_T : W_top m ∈ tetVertSet3 (T_of m) :=
      (hTof_spec m).2.1 (Or.inr (Or.inr rfl))
    obtain ⟨hz, hM⟩ := hVert_bounds (T_of m) (hTof_spec m).1 (W_top m) hm_T
    exact ⟨hz (hW_zpos m), hM⟩

  obtain ⟨hBary_s6, hCont_s6, hZero_s6, hQuadSeam_s6, hVel_s6⟩ :=
    h_s6 C₁ C₂ C₂_rim ε₀ σ_side Φ₂₁ C₂_sub T₀ isPos tets mainApex edgeFan
      d_rim h_touch h_rim M₀ idx_base first_ring last_ring u_base v_out Δ_ring W₁
      δ₀ ε_half z_min M_h M_s owner firstIdx lastIdx W_top T_of
      hε₀ hσ_side hZero_C2 hBaseTri hMesh hRing hBundle hδ₀ hε_Ioo hε_le5
      hz_min_pos hMh_ge1 hRatio_z hRatio_Mh hW_top_bounds

  obtain ⟨⟨_, hRad_exh⟩, hSimp_s4⟩ :=
    h_s4 C₁ C₂ C₂_rim ε₀ σ_side Φ₂₁ C₂_sub T₀ isPos tets mainApex edgeFan
      d_rim h_touch h_rim M₀ idx_base first_ring last_ring u_base v_out Δ_ring W₁
      hMinFace hInj_Φ21 hBaseTri hMesh hRing

  obtain ⟨hCov_s5, hSub_s5, hSup_s5⟩ :=
    h_s5 C₁ C₂ C₂_rim ε₀ σ_side Φ₂₁ C₂_sub T₀ isPos tets mainApex edgeFan
      d_rim h_touch h_rim M₀ idx_base first_ring last_ring u_base v_out Δ_ring W₁
      δ₀ ε_half z_min M_h M_s owner firstIdx lastIdx W_top T_of
      hMinFace hRim_sub hC2_sub_rim hε₀ hσ_side hZero_C2 hBaseTri hMesh hRing
      hBundle hRad_exh hδ₀ hε_Ioo hε_le5 hz_min_pos hMh_ge1 hRatio_z hRatio_Mh
      hVert_bounds
      (fun τ hτ c hc m α_seg hα => (hQuadSeam_s6 τ hτ c hc m).2 α_seg hα)

  have hLen_K0 : K₀.length = M₀ := List.length_ofFn
  have hLen_Γ0 : Γ₀.length = M₀ := List.length_ofFn

  let owner_K0 : Fin M_s → Fin K₀.length := fun m => Fin.cast hLen_K0.symm (owner m)
  let firstIdx_K0 : Fin K₀.length → Fin M_s := fun k => firstIdx (Fin.cast hLen_K0 k)
  let lastIdx_K0 : Fin K₀.length → Fin M_s := fun k => lastIdx (Fin.cast hLen_K0 k)
  let Q_half : ℝ → ℝ → Fin M_s → ℝ × ℝ := fun τ c m =>
    projXY (shwSlicePt3D σ_side sgn Φ₂₁ (u_base (owner m)) (v_out (owner m)) (W_top m) τ c)
  let G_half : ℝ → ℝ → Fin M_s → ℝ × ℝ := fun τ c m =>
    projXY (Φ₂₁ (shwSlicePt3D σ_side sgn Φ₂₁ (u_base (owner m)) (v_out (owner m)) (W_top m) τ c))
  let vDom_half : ℝ → Fin M_s → ℝ × ℝ := fun μ m =>
    projXY (shwDomVel3D σ_side sgn Φ₂₁ (u_base (owner m)) (v_out (owner m)) (W_top m) μ)
  let vTgt_half : ℝ → Fin M_s → ℝ × ℝ := fun μ m =>
    projXY (shwTgtVel3D σ_side sgn Φ₂₁ (u_base (owner m)) (v_out (owner m)) (W_top m) μ)
  let ν_half : ℝ → Fin K₀.length → ℝ := fun μ k =>
    let k0 := Fin.cast hLen_K0 k
    let kp1 : Fin M₀ := ⟨(k0.val + 1) % M₀, Nat.mod_lt _ h0_M0⟩
    shwNuScalar σ_side sgn Φ₂₁ (u_base k0) (u_base kp1) (v_out k0) (mainApex (Δ_ring k0)) δ₀ μ

  have hCB_K0 : IsContigBlockIdx K₀.length M_s owner_K0 firstIdx_K0 lastIdx_K0 := by
    refine ⟨hCB.1, ?_, ?_, ?_, ?_⟩
    · intro k
      let k0 := Fin.cast hLen_K0 k
      refine ⟨(hCB.2.1 k0).1, fun m => ?_⟩
      change Fin.cast hLen_K0.symm (owner m) = k ↔ _
      have heq_iff : Fin.cast hLen_K0.symm (owner m) = k ↔ owner m = k0 := by
        have hv1 : (Fin.cast hLen_K0.symm (owner m)).val = (owner m).val := rfl
        have hv2 : k0.val = k.val := rfl
        constructor <;> (intro h; apply Fin.ext; have hv := congrArg Fin.val h; omega)
      rw [heq_iff]
      exact (hCB.2.1 k0).2 m
    · intro _
      exact hCB.2.2.1 h0_M0
    · intro k hk1
      have hk1' : (Fin.cast hLen_K0 k).val + 1 < M₀ := by
        change k.val + 1 < M₀
        omega
      exact hCB.2.2.2.1 (Fin.cast hLen_K0 k) hk1'
    · intro hL
      have hcast_last : Fin.cast hLen_K0 ⟨K₀.length - 1, Nat.sub_lt hL Nat.zero_lt_one⟩ =
          ⟨M₀ - 1, Nat.sub_lt h0_M0 Nat.zero_lt_one⟩ := by
        apply Fin.ext; dsimp; rw [hLen_K0]
      change (lastIdx (Fin.cast hLen_K0 ⟨K₀.length - 1, _⟩)).val + 1 = M_s
      rw [hcast_last]
      exact hCB.2.2.2.2 h0_M0

  have hK0_eq_Q0 : ∀ m : Fin M_s,
      K₀[(owner_K0 m).val]'(owner_K0 m).isLt = Q_half 0 δ₀ m := by
    intro m
    have hg : K₀[(owner_K0 m).val]'(owner_K0 m).isLt =
        (let hv := σ_side * (Φ₂₁ (mkCubePt (v_out (owner m)) 0)) 2
         (1 - δ₀ / hv) • u_base (owner m) + (δ₀ / hv) • v_out (owner m)) := by
      dsimp only [K₀]
      rw [List.getElem_ofFn]
      rfl
    rw [hg]
    dsimp only [Q_half]
    unfold shwSlicePt3D
    ext <;> simp [projXY, mkCubePt, BraidClosure.mkR3, zero_div, zero_mul, sub_zero, zero_smul, add_zero]

  have hδ_Icc : δ₀ ∈ Set.Icc (δ₀ - ε_half) (δ₀ + ε_half) :=
    ⟨by linarith [hε_half_pos], by linarith [hε_half_pos]⟩

  have hΓ0_eq_G0 : ∀ m : Fin M_s,
      Γ₀.getD (owner_K0 m).val (0, 0) = G_half 0 δ₀ m := by
    intro m
    have hlt_Γ : (owner_K0 m).val < Γ₀.length := by
      rw [hLen_Γ0]; exact (owner m).isLt
    rw [List.getD_eq_getElem Γ₀ (0, 0) hlt_Γ]
    have hg : Γ₀[(owner_K0 m).val]'hlt_Γ =
        (let hv := σ_side * (Φ₂₁ (mkCubePt (v_out (owner m)) 0)) 2
         let qk := (1 - δ₀ / hv) • u_base (owner m) + (δ₀ / hv) • v_out (owner m)
         projXY (Φ₂₁ (mkCubePt qk 0))) := by
      dsimp only [Γ₀]
      rw [List.getElem_ofFn]
      rfl
    rw [hg]
    exact (hZero_s6 δ₀ hδ_Icc m).symm

  refine ⟨ε_half, B_near, M_s, owner_K0, firstIdx_K0, lastIdx_K0,
    Q_half, G_half, vDom_half, vTgt_half, ν_half,
    hε_Ioo, hε_le5, hε_top, hB_near_pos,
    by rw [hLen_K0]; exact hMs_ge_M0,
    hCB_K0, hCont_s6, ?_, ?_, ?_, hCov_s5, hSub_s5, hSup_s5, ?_⟩

  
  · intro c hc Γ_c m
    have hlen_Γc : Γ_c.length = M₀ := List.length_ofFn
    have hlt_Γc : (owner_K0 m).val < Γ_c.length := by
      change (owner m).val < Γ_c.length
      rw [hlen_Γc]; exact (owner m).isLt
    rw [List.getD_eq_getElem Γ_c (0, 0) hlt_Γc]
    have hg : Γ_c[(owner_K0 m).val]'hlt_Γc =
        (let hv := σ_side * (Φ₂₁ (mkCubePt (v_out (owner m)) 0)) 2
         let qk := (1 - c / hv) • u_base (owner m) + (c / hv) • v_out (owner m)
         projXY (Φ₂₁ (mkCubePt qk 0))) := by
      dsimp only [Γ_c]
      rw [List.getElem_ofFn]
      rfl
    rw [hg]
    exact hZero_s6 c hc m

  
  · intro τ hτ c hc m mp1
    obtain ⟨hQuad, hSeam⟩ := hQuadSeam_s6 τ hτ c hc m
    rw [hK0_eq_Q0 m, hK0_eq_Q0 mp1]
    exact ⟨hQuad, hSeam⟩

  
  · intro τ hτ c hc
    have hτ_Icc : τ ∈ Set.Icc (0 : ℝ) ε_half := ⟨le_of_lt hτ.1, hτ.2⟩
    have hτ_abs : |sgn * τ| ≤ ε₀ := by
      rw [abs_mul, hsgn_abs, one_mul, abs_of_pos hτ.1]
      exact le_trans hτ.2 (le_of_lt hε_Ioo.2)
    refine hSimp_s4 M_s owner firstIdx lastIdx W_top T_of hBundle τ c hτ_abs ?_ ?_
    · intro m
      obtain ⟨hα, hβ, _, hγ_imp⟩ := hBary_s6 τ hτ_Icc c hc m
      exact ⟨hα, hβ, hγ_imp hτ.1⟩
    · intro m α_seg hα_seg
      exact (hQuadSeam_s6 τ hτ_Icc c hc m).2 α_seg hα_seg

  
  · intro μ hμ
    obtain ⟨hLin, hPar⟩ := hVel_s6 μ hμ
    refine ⟨?_, ?_⟩
    · intro τ hτ m
      rw [hK0_eq_Q0 m, hΓ0_eq_G0 m]
      exact hLin τ hτ m
    · intro k kp1 m₀ m₁
      let k0 : Fin M₀ := Fin.cast hLen_K0 k
      let kp1_0 : Fin M₀ := ⟨(k0.val + 1) % M₀, Nat.mod_lt _ h0_M0⟩
      have hcast_kp1 : Fin.cast hLen_K0 kp1 = kp1_0 := by
        apply Fin.ext
        exact congrArg (fun L => (k.val + 1) % L) hLen_K0
      have hm1_eq : m₁ = firstIdx kp1_0 := by
        dsimp [m₁, firstIdx_K0]; rw [hcast_kp1]
      have hown_m0 : owner_K0 m₀ = k :=
        ((hCB_K0.2.1 k).2 m₀).mpr ⟨(hCB_K0.2.1 k).1, le_rfl⟩
      have hown_m1 : owner_K0 m₁ = kp1 :=
        ((hCB_K0.2.1 kp1).2 m₁).mpr ⟨le_rfl, (hCB_K0.2.1 kp1).1⟩
      have hK_k : K₀[k.val]'k.isLt = Q_half 0 δ₀ m₀ := by
        have h := hK0_eq_Q0 m₀; simpa only [hown_m0] using h
      have hK_kp1 : K₀[kp1.val]'kp1.isLt = Q_half 0 δ₀ m₁ := by
        have h := hK0_eq_Q0 m₁; simpa only [hown_m1] using h
      have hΓ_k : Γ₀.getD k.val (0, 0) = G_half 0 δ₀ m₀ := by
        have h := hΓ0_eq_G0 m₀; simpa only [hown_m0] using h
      have hΓ_kp1 : Γ₀.getD kp1.val (0, 0) = G_half 0 δ₀ m₁ := by
        have h := hΓ0_eq_G0 m₁; simpa only [hown_m1] using h
      rw [hK_k, hK_kp1, hΓ_k, hΓ_kp1]
      dsimp only [m₀, lastIdx_K0]
      rw [hm1_eq]
      exact hPar k0


theorem planar_collar_sublevel_jordan_disk : ∀ (C₂ C₂_rim K₀ : List (ℝ × ℝ)) (M_s : ℕ)
      (owner : Fin M_s → Fin K₀.length)
      (firstIdx lastIdx : Fin K₀.length → Fin M_s)
      (q_vert : Fin M_s → ℝ × ℝ),
      IsSimplePoly2D C₂ →
      IsCompact (jordanDisk2D C₂) →
      IsOpen (jordanInt2D C₂_rim) →
      jordanDisk2D C₂ ⊆ jordanInt2D C₂_rim →
      (let B_col2 : Set (ℝ × ℝ) := jordanDisk2D C₂_rim \ jordanInt2D C₂
       let Ks : List (ℝ × ℝ) := List.ofFn q_vert
       IsCompact B_col2 →
       IsSimplePoly2D K₀ →
       (∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D K₀ → wRay K₀ x = 0 ∨ wRay K₀ x = 1) →
       polyEdgeSet2D K₀ ⊆ B_col2 →
       jordanDisk2D C₂ ⊆ jordanDisk2D K₀ →
       jordanDisk2D K₀ ⊆ jordanInt2D C₂_rim →
       IsContigBlockIdx K₀.length M_s owner firstIdx lastIdx →
       IsSimplePoly2D Ks →
       (∀ m : Fin M_s,
         let mp1 : Fin M_s := ⟨(m.val + 1) % M_s, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
         convexHull ℝ ({K₀[(owner m).val]'(owner m).isLt,
           K₀[(owner mp1).val]'(owner mp1).isLt, q_vert mp1, q_vert m} : Set (ℝ × ℝ)) ⊆ B_col2) →
       (∀ x : ℝ × ℝ, wRay Ks x = 0 ∨ wRay Ks x = 1) ∧
       ∀ (f : ℝ × ℝ → ℝ) (δ₀ d_sep : ℝ),
         0 < d_sep →
         ContinuousOn f B_col2 →
         polyEdgeSet2D Ks = {q ∈ B_col2 | f q = δ₀} →
         (∀ p ∈ polyEdgeSet2D C₂, f p < δ₀) →
         (∀ q ∈ polyEdgeSet2D C₂_rim, δ₀ < f q) →
         (∀ p ∈ polyEdgeSet2D C₂, ∀ q ∈ polyEdgeSet2D K₀, d_sep ≤ dist p q) →
         (∀ m : Fin M_s, dist (q_vert m) (K₀[(owner m).val]'(owner m).isLt) ≤ d_sep / 4) →
         (∀ q ∈ B_col2, f q < δ₀ →
           ∃ u₀ ∈ polyEdgeSet2D C₂, ∃ q_near ∈ B_col2,
             dist q_near u₀ ≤ d_sep / 4 ∧
             ∀ θ ∈ Set.Icc (0 : ℝ) 1,
               let q_θ := (1 - θ) • q + θ • q_near
               q_θ ∈ B_col2 ∧ f q_θ < δ₀) →
         jordanDisk2D Ks = jordanDisk2D C₂ ∪ {q ∈ B_col2 | f q ≤ δ₀}) :=
by
  classical
  
  
  
  have h_s5 :
      ∀ (K₀ : List (ℝ × ℝ)) (M_s : ℕ)
        (owner : Fin M_s → Fin K₀.length)
        (firstIdx lastIdx : Fin K₀.length → Fin M_s)
        (q_vert : Fin M_s → ℝ × ℝ),
        3 ≤ K₀.length →
        3 ≤ M_s →
        IsContigBlockIdx K₀.length M_s owner firstIdx lastIdx →
        (let Ks : List (ℝ × ℝ) := List.ofFn q_vert
         let quad : Fin M_s → Set (ℝ × ℝ) := fun m =>
           let mp1 : Fin M_s := ⟨(m.val + 1) % M_s, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
           convexHull ℝ ({K₀[(owner m).val]'(owner m).isLt,
             K₀[(owner mp1).val]'(owner mp1).isLt, q_vert mp1, q_vert m} : Set (ℝ × ℝ))
         polyEdgeSet2D Ks ⊆ (⋃ m : Fin M_s, quad m) ∧
         (∀ p : ℝ × ℝ, (∀ m : Fin M_s, p ∉ quad m) → wRay Ks p = wRay K₀ p) ∧
         ∀ (d_sep : ℝ) (u₀ q_near : ℝ × ℝ),
           0 < d_sep →
           (∀ q ∈ polyEdgeSet2D K₀, d_sep ≤ dist u₀ q) →
           (∀ m : Fin M_s, dist (q_vert m) (K₀[(owner m).val]'(owner m).isLt) ≤ d_sep / 4) →
           dist q_near u₀ ≤ d_sep / 4 →
           Disjoint (segment ℝ u₀ q_near) (polyEdgeSet2D K₀) ∧
           (∀ m : Fin M_s, q_near ∉ quad m) ∧
           wRay Ks q_near = wRay K₀ u₀) := by
    intro K₀ M_s owner firstIdx lastIdx q_vert hK0_3 hMs_3 hCB Ks quad
    obtain ⟨hAnti, hAdd, hConst, _, hTri, _⟩ := w_ray_engine_and_triangle
    have hL_pos : 0 < K₀.length := by omega
    have hMs_pos : 0 < M_s := by omega
    have hSelf : ∀ a x : ℝ × ℝ, edgeCrossInt a a x = 0 := by
      intro a x
      have h := hAnti a a x
      omega
    
    have hCB_step : ∀ m : Fin M_s,
        let mp1 : Fin M_s := ⟨(m.val + 1) % M_s, Nat.mod_lt _ hMs_pos⟩
        (m ≠ lastIdx (owner m) → owner mp1 = owner m) ∧
        (∀ k : Fin K₀.length, m = lastIdx k →
          mp1 = firstIdx ⟨(k.val + 1) % K₀.length, Nat.mod_lt _ hL_pos⟩ ∧
          owner mp1 = ⟨(k.val + 1) % K₀.length, Nat.mod_lt _ hL_pos⟩) := by
      intro m mp1
      refine ⟨?_, ?_⟩
      · intro hne
        let k := owner m
        have hmk : (firstIdx k).val ≤ m.val ∧ m.val ≤ (lastIdx k).val :=
          ((hCB.2.1 k).2 m).mp rfl
        have hval_ne : m.val ≠ (lastIdx k).val := fun heq => hne (Fin.ext heq)
        have hlt_last : m.val < (lastIdx k).val := by omega
        have hlt_M : m.val + 1 < M_s := Nat.lt_of_le_of_lt hlt_last (lastIdx k).isLt
        have hmp1_val : mp1.val = m.val + 1 := Nat.mod_eq_of_lt hlt_M
        exact ((hCB.2.1 k).2 mp1).mpr ⟨by omega, by omega⟩
      · intro k hm
        let kp1 : Fin K₀.length := ⟨(k.val + 1) % K₀.length, Nat.mod_lt _ hL_pos⟩
        have hown_first : owner (firstIdx kp1) = kp1 :=
          ((hCB.2.1 kp1).2 (firstIdx kp1)).mpr ⟨le_rfl, (hCB.2.1 kp1).1⟩
        by_cases hk1 : k.val + 1 < K₀.length
        · have hkp1_eq : kp1 = ⟨k.val + 1, hk1⟩ := Fin.ext (Nat.mod_eq_of_lt hk1)
          have hval : m.val + 1 = (firstIdx kp1).val := by
            rw [hm, hCB.2.2.2.1 k hk1, hkp1_eq]
          have hmp1_eq : mp1 = firstIdx kp1 := by
            apply Fin.ext
            change (m.val + 1) % M_s = (firstIdx kp1).val
            rw [hval]
            exact Nat.mod_eq_of_lt (firstIdx kp1).isLt
          exact ⟨hmp1_eq, hmp1_eq ▸ hown_first⟩
        · have hk_eq : k = ⟨K₀.length - 1, Nat.sub_lt hL_pos Nat.zero_lt_one⟩ :=
            Fin.ext (by change k.val = K₀.length - 1; omega)
          have hkp1_eq : kp1 = ⟨0, hL_pos⟩ := by
            apply Fin.ext
            change (k.val + 1) % K₀.length = 0
            rw [show k.val + 1 = K₀.length by omega, Nat.mod_self]
          have hm1_M : m.val + 1 = M_s := by
            rw [hm, hk_eq, hCB.2.2.2.2 hL_pos]
          have hmp1_eq : mp1 = firstIdx kp1 := by
            apply Fin.ext
            change (m.val + 1) % M_s = (firstIdx kp1).val
            rw [hm1_M, Nat.mod_self, hkp1_eq, hCB.2.2.1 hL_pos]
          exact ⟨hmp1_eq, hmp1_eq ▸ hown_first⟩
    
    have hLen_Ks : Ks.length = M_s := List.length_ofFn
    have hEdge_sub_quad : polyEdgeSet2D Ks ⊆ (⋃ m : Fin M_s, quad m) := by
      intro p hp
      rcases Set.mem_iUnion.mp hp with ⟨i, hi⟩
      let m : Fin M_s := ⟨i.val, hLen_Ks ▸ i.isLt⟩
      let mp1 : Fin M_s := ⟨(m.val + 1) % M_s, Nat.mod_lt _ hMs_pos⟩
      have hq0 : Ks[i.val]'i.isLt = q_vert m := List.getElem_ofFn _
      have hq1 : Ks[(i.val + 1) % Ks.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          q_vert mp1 := by
        change (List.ofFn q_vert)[(i.val + 1) % Ks.length]'_ = q_vert mp1
        rw [List.getElem_ofFn]
        congr 1
        apply Fin.ext
        change (m.val + 1) % Ks.length = (m.val + 1) % M_s
        rw [hLen_Ks]
      rw [hq0, hq1] at hi
      refine Set.mem_iUnion.mpr ⟨m, ?_⟩
      dsimp [quad]
      refine (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ ?_) (subset_convexHull ℝ _ ?_) hi
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inr (Or.inl rfl))
    
    have hTri3 : ∀ u v w p : ℝ × ℝ,
        p ∉ triHull2D (u, v, w) →
        edgeCrossInt u v p + edgeCrossInt v w p + edgeCrossInt w u p = 0 := by
      intro u v w p hp
      let d : ℝ := det2D (v - u) (w - u)
      by_cases hd : d = 0
      · by_cases hvu : v = u
        · rw [hvu, hSelf, hAnti u w p]
          omega
        · have hcoord : v.1 ≠ u.1 ∨ v.2 ≠ u.2 := by
            by_contra h
            rw [not_or, Classical.not_not, Classical.not_not] at h
            exact hvu (Prod.ext h.1 h.2)
          have hdet : (v.1 - u.1) * (w.2 - u.2) = (v.2 - u.2) * (w.1 - u.1) := by
            have hd' : (v.1 - u.1) * (w.2 - u.2) - (v.2 - u.2) * (w.1 - u.1) = 0 := hd
            linarith
          let t : ℝ := if v.1 ≠ u.1 then (w.1 - u.1) / (v.1 - u.1) else (w.2 - u.2) / (v.2 - u.2)
          have hw : w = (1 - t) • u + t • v := by
            by_cases h1 : v.1 ≠ u.1
            · have hsub1 : v.1 - u.1 ≠ 0 := sub_ne_zero.mpr h1
              have ht_eq : t = (w.1 - u.1) / (v.1 - u.1) := by simp [t, h1]
              rw [ht_eq]
              ext
              · dsimp
                field_simp [hsub1]
                ring
              · dsimp
                apply mul_left_cancel₀ hsub1
                calc (v.1 - u.1) * w.2
                    = (v.1 - u.1) * u.2 + (v.1 - u.1) * (w.2 - u.2) := by ring
                  _ = (v.1 - u.1) * u.2 + (v.2 - u.2) * (w.1 - u.1) := by rw [hdet]
                  _ = (v.1 - u.1) * ((1 - (w.1 - u.1) / (v.1 - u.1)) * u.2 +
                        ((w.1 - u.1) / (v.1 - u.1)) * v.2) := by
                      field_simp [hsub1]
                      ring
            · have h1_eq : v.1 = u.1 := Classical.not_not.mp h1
              have h2 : v.2 ≠ u.2 := hcoord.resolve_left h1
              have hsub2 : v.2 - u.2 ≠ 0 := sub_ne_zero.mpr h2
              have hw1 : w.1 = u.1 := by
                rw [h1_eq, sub_self, zero_mul] at hdet
                rcases mul_eq_zero.mp hdet.symm with hz | hz
                · exact absurd hz hsub2
                · linarith
              have ht_eq : t = (w.2 - u.2) / (v.2 - u.2) := by simp [t, h1_eq]
              rw [ht_eq]
              ext
              · dsimp
                rw [h1_eq, hw1]
                ring
              · dsimp
                field_simp [hsub2]
                ring
          by_cases ht0 : t < 0
          · have h1t_pos : 0 < 1 - t := by linarith
            have h1t_ne : 1 - t ≠ 0 := ne_of_gt h1t_pos
            let s : ℝ := -t / (1 - t)
            have hs0 : 0 ≤ s := div_nonneg (by linarith) (le_of_lt h1t_pos)
            have h1s0 : 0 ≤ 1 - s := by
              have h1s_eq : 1 - s = 1 / (1 - t) := by dsimp [s]; field_simp [h1t_ne]; ring
              rw [h1s_eq]
              exact div_nonneg zero_le_one (le_of_lt h1t_pos)
            have hu_seg : u ∈ segment ℝ w v := by
              refine ⟨1 - s, s, h1s0, hs0, by ring, ?_⟩
              rw [hw]
              ext <;> dsimp [s] <;> field_simp [h1t_ne] <;> ring
            have h1 := hAdd w v u p hu_seg
            have h2 := hAnti v w p
            omega
          · by_cases ht1 : 1 < t
            · have ht_pos : 0 < t := by linarith
              have ht_ne : t ≠ 0 := ne_of_gt ht_pos
              let s : ℝ := 1 / t
              have hs0 : 0 ≤ s := div_nonneg zero_le_one (le_of_lt ht_pos)
              have h1s0 : 0 ≤ 1 - s := by
                have h1s_eq : 1 - s = (t - 1) / t := by dsimp [s]; field_simp [ht_ne]
                rw [h1s_eq]
                exact div_nonneg (by linarith) (le_of_lt ht_pos)
              have hv_seg : v ∈ segment ℝ u w := by
                refine ⟨1 - s, s, h1s0, hs0, by ring, ?_⟩
                rw [hw]
                ext <;> dsimp [s] <;> field_simp [ht_ne] <;> ring
              have h1 := hAdd u w v p hv_seg
              have h2 := hAnti u w p
              omega
            · have hw_seg : w ∈ segment ℝ u v :=
                ⟨1 - t, t, by linarith, by linarith, by ring, hw.symm⟩
              have h1 := hAdd u v w p hw_seg
              have h2 := hAnti v w p
              have h3 := hAnti u w p
              omega
      · let ε : ℤ := if 0 < d then 1 else -1
        have hε : ε = 1 ∨ ε = -1 := by
          dsimp [ε]
          split_ifs <;> simp
        have hpos : 0 < (ε : ℝ) * det2D (v - u) (w - u) := by
          change 0 < (ε : ℝ) * d
          dsimp [ε]
          split_ifs with hlt
          · simp [hlt]
          · have hlt' : d < 0 := lt_of_le_of_ne (not_lt.mp hlt) hd
            push_cast
            linarith
        have hw0 : wRay [u, v, w] p = 0 := (hTri u v w ε hε hpos).1 p hp
        have hexp : wRay [u, v, w] p =
            edgeCrossInt u v p + edgeCrossInt v w p + edgeCrossInt w u p := by
          unfold wRay
          change (((List.finRange 3).map (fun i : Fin 3 =>
            edgeCrossInt ([u, v, w][i.val]'i.isLt)
              ([u, v, w][(i.val + 1) % 3]'(Nat.mod_lt _ (by decide))) p)).sum) = _
          have hfr : List.finRange 3 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := rfl
          rw [hfr]
          simp
          omega
        omega
    let A : Fin M_s → ℝ × ℝ := fun m => K₀[(owner m).val]'(owner m).isLt
    let σ : Fin M_s ≃ Fin M_s := {
      toFun := fun m => ⟨(m.val + 1) % M_s, Nat.mod_lt _ hMs_pos⟩
      invFun := fun m => ⟨(m.val + M_s - 1) % M_s, Nat.mod_lt _ hMs_pos⟩
      left_inv := fun m => by
        apply Fin.ext
        dsimp
        have h1 : m.val < M_s := m.isLt
        by_cases hm : m.val + 1 < M_s
        · have hmod1 : (m.val + 1) % M_s = m.val + 1 := Nat.mod_eq_of_lt hm
          rw [hmod1, show m.val + 1 + M_s - 1 = m.val + M_s by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt h1]
        · have hm_eq : m.val + 1 = M_s := by omega
          rw [hm_eq, Nat.mod_self, Nat.zero_add,
            Nat.mod_eq_of_lt (show M_s - 1 < M_s by omega)]
          omega
      right_inv := fun m => by
        apply Fin.ext
        dsimp
        have h1 : m.val < M_s := m.isLt
        by_cases hm : m.val = 0
        · have hmod1 : (M_s - 1) % M_s = M_s - 1 := Nat.mod_eq_of_lt (by omega)
          rw [hm, Nat.zero_add, hmod1, show M_s - 1 + 1 = M_s by omega, Nat.mod_self]
        · have hlt : m.val + M_s - 1 = (m.val - 1) + M_s := by omega
          have hmod1 : (m.val - 1) % M_s = m.val - 1 := Nat.mod_eq_of_lt (by omega)
          rw [hlt, Nat.add_mod_right, hmod1,
            show m.val - 1 + 1 = m.val by omega, Nat.mod_eq_of_lt h1]
    }
    have hwRay_rep : ∀ x : ℝ × ℝ, wRay (List.ofFn A) x = wRay K₀ x := by
      intro x
      let K_rep := List.ofFn A
      have hLen_rep : K_rep.length = M_s := List.length_ofFn
      have hGet_rep : ∀ i : Fin K_rep.length,
          let m : Fin M_s := ⟨i.val, hLen_rep ▸ i.isLt⟩
          K_rep[i.val]'i.isLt = A m ∧
          K_rep[(i.val + 1) % K_rep.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
            A (σ m) := by
        intro i m
        refine ⟨List.getElem_ofFn _, ?_⟩
        change (List.ofFn A)[(i.val + 1) % K_rep.length]'_ = A (σ m)
        rw [List.getElem_ofFn]
        congr 1
        apply Fin.ext
        change (m.val + 1) % K_rep.length = (m.val + 1) % M_s
        rw [hLen_rep]
      change wRay K_rep x = wRay K₀ x
      unfold wRay
      rw [← Fin.sum_univ_def, ← Fin.sum_univ_def]
      let g : Fin K₀.length → Fin K_rep.length := fun k =>
        ⟨(lastIdx k).val, hLen_rep.symm ▸ (lastIdx k).isLt⟩
      have hInj_g : Set.InjOn g ↑(Finset.univ : Finset (Fin K₀.length)) := by
        intro k₁ _ k₂ _ heq
        have hlast_eq : lastIdx k₁ = lastIdx k₂ := Fin.ext (Fin.mk.inj heq)
        have h1 : owner (lastIdx k₁) = k₁ :=
          ((hCB.2.1 k₁).2 (lastIdx k₁)).mpr ⟨(hCB.2.1 k₁).1, le_rfl⟩
        have h2 : owner (lastIdx k₂) = k₂ :=
          ((hCB.2.1 k₂).2 (lastIdx k₂)).mpr ⟨(hCB.2.1 k₂).1, le_rfl⟩
        rw [← h1, hlast_eq, h2]
      have hZero_off : ∀ i ∈ (Finset.univ : Finset (Fin K_rep.length)),
          i ∉ Finset.univ.image g →
          edgeCrossInt (K_rep[i.val]'i.isLt)
            (K_rep[(i.val + 1) % K_rep.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) x = 0 := by
        intro i _ hnot
        let m : Fin M_s := ⟨i.val, hLen_rep ▸ i.isLt⟩
        have hm_ne : m ≠ lastIdx (owner m) := by
          intro hm_eq
          apply hnot
          refine Finset.mem_image.mpr ⟨owner m, Finset.mem_univ _, ?_⟩
          apply Fin.ext
          change (lastIdx (owner m)).val = i.val
          rw [← hm_eq]
        obtain ⟨hg0, hg1⟩ := hGet_rep i
        rw [hg0, hg1]
        have hsame := (hCB_step m).1 hm_ne
        dsimp [A, σ]
        rw [hsame]
        exact hSelf _ x
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image g)) hZero_off,
        Finset.sum_image hInj_g]
      refine Finset.sum_congr rfl fun k _ => ?_
      let m : Fin M_s := lastIdx k
      have hown_m : owner m = k :=
        ((hCB.2.1 k).2 m).mpr ⟨(hCB.2.1 k).1, le_rfl⟩
      have hstep := ((hCB_step m).2 k rfl).2
      obtain ⟨hg0, hg1⟩ := hGet_rep (g k)
      rw [hg0, hg1]
      dsimp [A, σ, g, m]
      rw [hown_m, hstep]
    have hwRay_off : ∀ p : ℝ × ℝ, (∀ m : Fin M_s, p ∉ quad m) → wRay Ks p = wRay K₀ p := by
      intro p hAvoid
      have hStep : ∀ m : Fin M_s,
          edgeCrossInt (q_vert m) (q_vert (σ m)) p =
            edgeCrossInt (A m) (A (σ m)) p +
            (edgeCrossInt (A (σ m)) (q_vert (σ m)) p - edgeCrossInt (A m) (q_vert m) p) := by
        intro m
        have hSub1 : triHull2D (A m, A (σ m), q_vert (σ m)) ⊆ quad m := by
          dsimp [triHull2D, quad, A, σ]
          refine convexHull_mono fun z hz => ?_
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
          tauto
        have hSub2 : triHull2D (A m, q_vert (σ m), q_vert m) ⊆ quad m := by
          dsimp [triHull2D, quad, A, σ]
          refine convexHull_mono fun z hz => ?_
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
          tauto
        have z1 := hTri3 (A m) (A (σ m)) (q_vert (σ m)) p (fun h => hAvoid m (hSub1 h))
        have z2 := hTri3 (A m) (q_vert (σ m)) (q_vert m) p (fun h => hAvoid m (hSub2 h))
        have a1 := hAnti (A m) (q_vert (σ m)) p
        have a2 := hAnti (q_vert m) (q_vert (σ m)) p
        have a3 := hAnti (A m) (q_vert m) p
        omega
      have hwRay_ofFn : ∀ (F : Fin M_s → ℝ × ℝ),
          wRay (List.ofFn F) p = ∑ m : Fin M_s, edgeCrossInt (F m) (F (σ m)) p := by
        intro F
        unfold wRay
        rw [← Fin.sum_univ_def]
        let eLen : Fin M_s ≃ Fin (List.ofFn F).length := finCongr List.length_ofFn.symm
        rw [← Equiv.sum_comp eLen]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hg0 : (List.ofFn F)[(eLen m).val]'(eLen m).isLt = F m := by
          simp [eLen]
        have hg1 : (List.ofFn F)[((eLen m).val + 1) % (List.ofFn F).length]'(Nat.mod_lt _
            (Nat.zero_lt_of_lt (eLen m).isLt)) = F (σ m) := by
          rw [List.getElem_ofFn]
          congr 1
          apply Fin.ext
          change (m.val + 1) % (List.ofFn F).length = (m.val + 1) % M_s
          rw [List.length_ofFn]
        rw [hg0, hg1]
      change wRay (List.ofFn q_vert) p = wRay K₀ p
      rw [← hwRay_rep p, hwRay_ofFn q_vert, hwRay_ofFn A]
      have hSumStep : (∑ m : Fin M_s, edgeCrossInt (q_vert m) (q_vert (σ m)) p) =
          (∑ m : Fin M_s, edgeCrossInt (A m) (A (σ m)) p) +
          ((∑ m : Fin M_s, edgeCrossInt (A (σ m)) (q_vert (σ m)) p) -
           (∑ m : Fin M_s, edgeCrossInt (A m) (q_vert m) p)) := by
        simp_rw [hStep]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hTel : (∑ m : Fin M_s, edgeCrossInt (A (σ m)) (q_vert (σ m)) p) =
          ∑ m : Fin M_s, edgeCrossInt (A m) (q_vert m) p :=
        Equiv.sum_comp σ (fun m => edgeCrossInt (A m) (q_vert m) p)
      rw [hSumStep, hTel, sub_self, add_zero]
    
    refine ⟨hEdge_sub_quad, hwRay_off, ?_⟩
    intro d_sep u₀ q_near hd_sep hSep_u0 hVert_dist hqn_dist
    have hDisj_seg : Disjoint (segment ℝ u₀ q_near) (polyEdgeSet2D K₀) := by
      rw [Set.disjoint_left]
      rintro x ⟨α, β, hα, hβ, hαβ, rfl⟩ hx_K0
      have hdiff : α • u₀ + β • q_near - u₀ = β • (q_near - u₀) := by
        calc α • u₀ + β • q_near - u₀
            = α • u₀ + β • q_near - (α + β) • u₀ := by rw [hαβ, one_smul]
          _ = β • (q_near - u₀) := by rw [add_smul, smul_sub]; abel
      have hdist_le : dist (α • u₀ + β • q_near) u₀ ≤ d_sep / 4 := by
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hβ, ← dist_eq_norm]
        have hβ1 : β ≤ 1 := by linarith
        calc β * dist q_near u₀
            ≤ 1 * (d_sep / 4) := mul_le_mul hβ1 hqn_dist dist_nonneg zero_le_one
          _ = d_sep / 4 := one_mul _
      have hge : d_sep ≤ dist u₀ (α • u₀ + β • q_near) := hSep_u0 _ hx_K0
      rw [dist_comm] at hge
      linarith
    have hqn_not_quad : ∀ m : Fin M_s, q_near ∉ quad m := by
      intro m
      let mp1 : Fin M_s := ⟨(m.val + 1) % M_s, Nat.mod_lt _ hMs_pos⟩
      let a₀ : ℝ × ℝ := A m
      let a₁ : ℝ × ℝ := A mp1
      have hSeg_sub : segment ℝ a₀ a₁ ⊆ polyEdgeSet2D K₀ := by
        by_cases hm : m = lastIdx (owner m)
        · have hstep := ((hCB_step m).2 (owner m) hm).2
          intro y hy
          refine Set.mem_iUnion.mpr ⟨owner m, ?_⟩
          dsimp [a₀, a₁, A] at hy
          rw [hstep] at hy
          exact hy
        · have hsame := (hCB_step m).1 hm
          intro y hy
          dsimp [a₀, a₁, A] at hy
          rw [hsame, segment_same ℝ] at hy
          rw [Set.mem_singleton_iff.mp hy]
          exact Set.mem_iUnion.mpr ⟨owner m, left_mem_segment ℝ _ _⟩
      let T_tube : Set (ℝ × ℝ) := {x : ℝ × ℝ | ∃ y ∈ segment ℝ a₀ a₁, dist x y ≤ d_sep / 4}
      have hConv_T : Convex ℝ T_tube := by
        rintro x₁ ⟨y₁, hy₁, hd₁⟩ x₂ ⟨y₂, hy₂, hd₂⟩ α β hα hβ hαβ
        refine ⟨α • y₁ + β • y₂, convex_segment a₀ a₁ hy₁ hy₂ hα hβ hαβ, ?_⟩
        have hdiff : (α • x₁ + β • x₂) - (α • y₁ + β • y₂) =
            α • (x₁ - y₁) + β • (x₂ - y₂) := by
          rw [smul_sub, smul_sub]
          abel
        rw [dist_eq_norm, hdiff]
        calc ‖α • (x₁ - y₁) + β • (x₂ - y₂)‖
            ≤ ‖α • (x₁ - y₁)‖ + ‖β • (x₂ - y₂)‖ := norm_add_le _ _
          _ = α * ‖x₁ - y₁‖ + β * ‖x₂ - y₂‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
          _ = α * dist x₁ y₁ + β * dist x₂ y₂ := by rw [← dist_eq_norm, ← dist_eq_norm]
          _ ≤ α * (d_sep / 4) + β * (d_sep / 4) :=
              add_le_add (mul_le_mul_of_nonneg_left hd₁ hα) (mul_le_mul_of_nonneg_left hd₂ hβ)
          _ = (α + β) * (d_sep / 4) := by ring
          _ = d_sep / 4 := by rw [hαβ, one_mul]
      have hGen_T : ({a₀, a₁, q_vert mp1, q_vert m} : Set (ℝ × ℝ)) ⊆ T_tube := by
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact ⟨a₀, left_mem_segment ℝ a₀ a₁, by rw [dist_self]; positivity⟩
        · exact ⟨a₁, right_mem_segment ℝ a₀ a₁, by rw [dist_self]; positivity⟩
        · exact ⟨a₁, right_mem_segment ℝ a₀ a₁, hVert_dist mp1⟩
        · exact ⟨a₀, left_mem_segment ℝ a₀ a₁, hVert_dist m⟩
      have hQuad_sub : quad m ⊆ T_tube := convexHull_min hGen_T hConv_T
      intro hqn_quad
      obtain ⟨y, hy_seg, hy_dist⟩ := hQuad_sub hqn_quad
      have hy_K0 : y ∈ polyEdgeSet2D K₀ := hSeg_sub hy_seg
      have hge : d_sep ≤ dist u₀ y := hSep_u0 y hy_K0
      have htri : dist u₀ y ≤ dist u₀ q_near + dist q_near y := dist_triangle u₀ q_near y
      rw [dist_comm u₀ q_near] at htri
      linarith
    have hw_eq : wRay Ks q_near = wRay K₀ u₀ :=
      (hwRay_off q_near hqn_not_quad).trans
        (hConst K₀ hK0_3 (segment ℝ u₀ q_near) (convex_segment u₀ q_near).isPreconnected
          hDisj_seg q_near (right_mem_segment ℝ u₀ q_near) u₀ (left_mem_segment ℝ u₀ q_near))
    exact ⟨hDisj_seg, hqn_not_quad, hw_eq⟩

  
  
  
  
  have h_s6 :
      ∀ (Q : List (ℝ × ℝ)),
        IsSimplePoly2D Q →
        (jordanInt2D Q).Nonempty ∧
        ∀ p₀ : ℝ × ℝ, p₀ ∉ polyEdgeSet2D Q → wRay Q p₀ = 1 →
          (∀ x : ℝ × ℝ, wRay Q x = 0 ∨ wRay Q x = 1) ∧
          IsPreconnected (jordanInt2D Q) := by
    obtain ⟨_, _, hConst, hJump, _, _⟩ := w_ray_engine_and_triangle
    have hConvLo : ∀ {α β a c d : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → a ≤ c → a ≤ d →
        a ≤ α * c + β * d := by
      intro α β a c d hα hβ hαβ hc hd
      calc a = (α + β) * a := by rw [hαβ, one_mul]
        _ = α * a + β * a := by ring
        _ ≤ α * c + β * d :=
          add_le_add (mul_le_mul_of_nonneg_left hc hα) (mul_le_mul_of_nonneg_left hd hβ)
    have hConvHi : ∀ {α β b c d : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → c ≤ b → d ≤ b →
        α * c + β * d ≤ b := by
      intro α β b c d hα hβ hαβ hc hd
      calc α * c + β * d
          ≤ α * b + β * b :=
            add_le_add (mul_le_mul_of_nonneg_left hc hα) (mul_le_mul_of_nonneg_left hd hβ)
        _ = (α + β) * b := by ring
        _ = b := by rw [hαβ, one_mul]
    have hConvLtLo : ∀ {α β a c d : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → a < c → a < d →
        a < α * c + β * d := by
      intro α β a c d hα hβ hαβ hc hd
      by_cases hα0 : α = 0
      · have hβ1 : β = 1 := by linarith
        rw [hα0, hβ1]; linarith
      · have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
        calc a = (α + β) * a := by rw [hαβ, one_mul]
          _ = α * a + β * a := by ring
          _ < α * c + β * d :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hc hα_pos)
              (mul_le_mul_of_nonneg_left (le_of_lt hd) hβ)
    have hConvLtHi : ∀ {α β b c d : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → c < b → d < b →
        α * c + β * d < b := by
      intro α β b c d hα hβ hαβ hc hd
      by_cases hα0 : α = 0
      · have hβ1 : β = 1 := by linarith
        rw [hα0, hβ1]; linarith
      · have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
        calc α * c + β * d
            < α * b + β * b :=
              add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hc hα_pos)
                (mul_le_mul_of_nonneg_left (le_of_lt hd) hβ)
          _ = (α + β) * b := by ring
          _ = b := by rw [hαβ, one_mul]
    intro Q hSimp
    have hQ3 : 3 ≤ Q.length := hSimp.1
    have hQ_pos : 0 < Q.length := by omega
    
    have hNe : (jordanInt2D Q).Nonempty := by
      have hJumpWitness : ∀ p_plus p_neg : ℝ × ℝ,
          p_plus ∉ polyEdgeSet2D Q → p_neg ∉ polyEdgeSet2D Q →
          wRay Q p_plus - wRay Q p_neg = 1 → (jordanInt2D Q).Nonempty := by
        intro p_plus p_neg hp_plus hp_neg hdiff
        by_cases hw : wRay Q p_plus = 0
        · exact ⟨p_neg, hp_neg, by omega⟩
        · exact ⟨p_plus, hp_plus, hw⟩
      obtain ⟨δ₀, hδ₀_pos, hδ₀_jump⟩ := hJump Q hSimp ⟨0, hQ_pos⟩
      obtain ⟨hp_pos_not, hp_neg_not, hdiff1⟩ :=
        hδ₀_jump (δ₀ / 2) (by linarith) (by linarith)
      exact hJumpWitness _ _ hp_pos_not hp_neg_not hdiff1
    refine ⟨hNe, ?_⟩
    intro p₀ hp₀_not hw_p₀
    
    obtain ⟨ε_ori, tris, hTriData, _⟩ :=
      meisters_polygon_triangulation_and_parabola_homeo w_ray_engine_and_triangle Q hSimp
    have hε_eq1 : ε_ori = 1 := by
      have h_or := (hTriData.2.2.2.2.1 p₀ hp₀_not).2
      rw [hw_p₀] at h_or
      omega
    have hwRay_global : ∀ x : ℝ × ℝ, wRay Q x = 0 ∨ wRay Q x = 1 :=
      hTriData.2.2.2.2.2 hε_eq1
    
    let norms : List ℝ := Q.map (fun q : ℝ × ℝ => |q.1| + |q.2|)
    have hNorms_nn : ∀ r ∈ norms, (0 : ℝ) ≤ r := by
      intro r hr
      rcases List.mem_map.mp hr with ⟨q, _, rfl⟩
      positivity
    let S : ℝ := 1 + norms.sum
    have hS_ge1 : 1 ≤ S := by
      dsimp [S]
      linarith [List.sum_nonneg hNorms_nn]
    have hS_pos : 0 < S := by linarith
    have hS_ne : S ≠ 0 := ne_of_gt hS_pos
    let c : ℝ := 1 / S
    have hc_pos : 0 < c := div_pos one_pos hS_pos
    have hcS : c * S = 1 := one_div_mul_cancel hS_ne
    have hSc : S * c = 1 := mul_one_div_cancel hS_ne
    let scaleIn : ℝ × ℝ → ℝ × ℝ := fun p => c • p
    let scaleOut : ℝ × ℝ → ℝ × ℝ := fun y => S • y
    have hOutIn : ∀ p : ℝ × ℝ, scaleOut (scaleIn p) = p := fun p => by
      dsimp [scaleIn, scaleOut]
      rw [smul_smul, hSc, one_smul]
    have hInOut : ∀ y : ℝ × ℝ, scaleIn (scaleOut y) = y := fun y => by
      dsimp [scaleIn, scaleOut]
      rw [smul_smul, hcS, one_smul]
    have hCont_out : Continuous scaleOut :=
      (continuous_const : Continuous fun _ : ℝ × ℝ => S).smul continuous_id
    have hSeg_scale : ∀ (a b y : ℝ × ℝ),
        y ∈ segment ℝ (scaleIn a) (scaleIn b) ↔ scaleOut y ∈ segment ℝ a b := by
      intro a b y
      constructor
      · rintro ⟨u, v, hu, hv, huv, rfl⟩
        refine ⟨u, v, hu, hv, huv, ?_⟩
        dsimp [scaleIn, scaleOut]
        rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
          show S * u * c = (S * c) * u by ring,
          show S * v * c = (S * c) * v by ring,
          hSc, one_mul, one_mul]
      · rintro ⟨u, v, hu, hv, huv, heq⟩
        refine ⟨u, v, hu, hv, huv, ?_⟩
        calc u • scaleIn a + v • scaleIn b
            = scaleIn (u • a + v • b) := by dsimp [scaleIn]; ext <;> dsimp <;> ring
          _ = scaleIn (scaleOut y) := by rw [heq]
          _ = y := hInOut y
    let Q' : List (ℝ × ℝ) := Q.map scaleIn
    have hLen_Q' : Q'.length = Q.length := List.length_map _
    have hQ'_3 : 3 ≤ Q'.length := by omega
    have hQ'_pos : 0 < Q'.length := by omega
    have hInSq1_Q' : ∀ q' ∈ Q', |q'.1| < 1 ∧ |q'.2| < 1 := by
      intro q' hq'
      rcases List.mem_map.mp hq' with ⟨q, hq, rfl⟩
      have hle_sum : |q.1| + |q.2| ≤ norms.sum :=
        List.single_le_sum hNorms_nn (|q.1| + |q.2|) (List.mem_map.mpr ⟨q, hq, rfl⟩)
      have hlt_S : |q.1| + |q.2| < S := by dsimp [S]; linarith
      dsimp [scaleIn]
      rw [abs_mul, abs_mul, abs_of_pos hc_pos]
      have h1 : c * |q.1| ≤ c * (|q.1| + |q.2|) :=
        mul_le_mul_of_nonneg_left (by linarith [abs_nonneg q.2]) (le_of_lt hc_pos)
      have h2 : c * |q.2| ≤ c * (|q.1| + |q.2|) :=
        mul_le_mul_of_nonneg_left (by linarith [abs_nonneg q.1]) (le_of_lt hc_pos)
      have h3 : c * (|q.1| + |q.2|) < 1 := by
        calc c * (|q.1| + |q.2|) < c * S := mul_lt_mul_of_pos_left hlt_S hc_pos
          _ = 1 := hcS
      exact ⟨lt_of_le_of_lt h1 h3, lt_of_le_of_lt h2 h3⟩
    have hInSq4_Q' : ∀ q' ∈ Q', |q'.1| < 4 ∧ |q'.2| < 4 := by
      intro q' hq'
      obtain ⟨h1, h2⟩ := hInSq1_Q' q' hq'
      exact ⟨by linarith, by linarith⟩
    have hEdge_scale : ∀ y : ℝ × ℝ, y ∈ polyEdgeSet2D Q' ↔ scaleOut y ∈ polyEdgeSet2D Q := by
      intro y
      simp only [polyEdgeSet2D, Set.mem_iUnion]
      constructor
      · rintro ⟨i, hi⟩
        let iQ : Fin Q.length := ⟨i.val, hLen_Q' ▸ i.isLt⟩
        have hg0 : Q'[i.val]'i.isLt = scaleIn (Q[iQ.val]'iQ.isLt) := List.getElem_map _
        have hg1 : Q'[(i.val + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
            scaleIn (Q[(iQ.val + 1) % Q.length]'(Nat.mod_lt _ hQ_pos)) := by
          simp only [Q', List.getElem_map, hLen_Q', iQ]
        rw [hg0, hg1, hSeg_scale] at hi
        exact ⟨iQ, hi⟩
      · rintro ⟨iQ, hiQ⟩
        let i : Fin Q'.length := ⟨iQ.val, hLen_Q'.symm ▸ iQ.isLt⟩
        refine ⟨i, ?_⟩
        have hg0 : Q'[i.val]'i.isLt = scaleIn (Q[iQ.val]'iQ.isLt) := List.getElem_map _
        have hg1 : Q'[(i.val + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
            scaleIn (Q[(iQ.val + 1) % Q.length]'(Nat.mod_lt _ hQ_pos)) := by
          simp only [Q', List.getElem_map, hLen_Q', i]
        rw [hg0, hg1, hSeg_scale]
        exact hiQ
    have hSimp_Q' : IsSimplePoly2D Q' := by
      refine ⟨hQ'_3, ?_, ?_, ?_⟩
      · intro i heq
        let iQ : Fin Q.length := ⟨i.val, hLen_Q' ▸ i.isLt⟩
        have hg0 : Q'[i.val]'i.isLt = scaleIn (Q[iQ.val]'iQ.isLt) := List.getElem_map _
        have hg1 : Q'[(i.val + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
            scaleIn (Q[(iQ.val + 1) % Q.length]'(Nat.mod_lt _ hQ_pos)) := by
          simp only [Q', List.getElem_map, hLen_Q', iQ]
        rw [hg0, hg1] at heq
        exact hSimp.2.1 iQ (by rw [← hOutIn (Q[iQ.val]'_), heq, hOutIn])
      · intro i y hy
        let iQ : Fin Q.length := ⟨i.val, hLen_Q' ▸ i.isLt⟩
        have hg0 : Q'[i.val]'i.isLt = scaleIn (Q[iQ.val]'iQ.isLt) := List.getElem_map _
        have hg1 : Q'[(i.val + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
            scaleIn (Q[(iQ.val + 1) % Q.length]'(Nat.mod_lt _ hQ_pos)) := by
          simp only [Q', List.getElem_map, hLen_Q', iQ]
        have hg2 : Q'[(i.val + 2) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
            scaleIn (Q[(iQ.val + 2) % Q.length]'(Nat.mod_lt _ hQ_pos)) := by
          simp only [Q', List.getElem_map, hLen_Q', iQ]
        rcases hy with ⟨hy1, hy2⟩
        rw [hg0, hg1, hSeg_scale] at hy1
        rw [hg1, hg2, hSeg_scale] at hy2
        have hgy_eq : scaleOut y = Q[(iQ.val + 1) % Q.length]'(Nat.mod_lt _ hQ_pos) :=
          hSimp.2.2.1 iQ ⟨hy1, hy2⟩
        rw [Set.mem_singleton_iff, hg1, ← hInOut y, hgy_eq]
      · intro i j hij hij1 hji1
        rw [Set.disjoint_left]
        intro y hy1 hy2
        let iQ : Fin Q.length := ⟨i.val, hLen_Q' ▸ i.isLt⟩
        let jQ : Fin Q.length := ⟨j.val, hLen_Q' ▸ j.isLt⟩
        have hg_i0 : Q'[i.val]'i.isLt = scaleIn (Q[iQ.val]'iQ.isLt) := List.getElem_map _
        have hg_i1 : Q'[(i.val + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
            scaleIn (Q[(iQ.val + 1) % Q.length]'(Nat.mod_lt _ hQ_pos)) := by
          simp only [Q', List.getElem_map, hLen_Q', iQ]
        have hg_j0 : Q'[j.val]'j.isLt = scaleIn (Q[jQ.val]'jQ.isLt) := List.getElem_map _
        have hg_j1 : Q'[(j.val + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
            scaleIn (Q[(jQ.val + 1) % Q.length]'(Nat.mod_lt _ hQ_pos)) := by
          simp only [Q', List.getElem_map, hLen_Q', jQ]
        rw [hg_i0, hg_i1, hSeg_scale] at hy1
        rw [hg_j0, hg_j1, hSeg_scale] at hy2
        have hij1' : (iQ.val + 1) % Q.length ≠ jQ.val := by
          change (i.val + 1) % Q.length ≠ j.val
          rwa [← hLen_Q']
        have hji1' : (jQ.val + 1) % Q.length ≠ iQ.val := by
          change (j.val + 1) % Q.length ≠ i.val
          rwa [← hLen_Q']
        exact Set.disjoint_left.mp (hSimp.2.2.2 iQ jQ hij hij1' hji1') hy1 hy2
    have hEdgeCross_scale : ∀ a b x : ℝ × ℝ,
        edgeCrossInt (scaleIn a) (scaleIn b) (scaleIn x) = edgeCrossInt a b x := by
      intro a b x
      unfold edgeCrossInt
      dsimp [scaleIn]
      have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc_pos
      have hcond1 : (c * a.2 ≤ c * x.2 ∧ c * x.2 < c * b.2) ↔ (a.2 ≤ x.2 ∧ x.2 < b.2) :=
        ⟨fun ⟨h1, h2⟩ => ⟨(mul_le_mul_iff_right₀ hc_pos).mp h1, (mul_lt_mul_iff_right₀ hc_pos).mp h2⟩,
         fun ⟨h1, h2⟩ => ⟨(mul_le_mul_iff_right₀ hc_pos).mpr h1, (mul_lt_mul_iff_right₀ hc_pos).mpr h2⟩⟩
      have hcond2 : ((c * x.1 - c * a.1) * (c * b.2 - c * a.2) <
          (c * b.1 - c * a.1) * (c * x.2 - c * a.2)) ↔
          ((x.1 - a.1) * (b.2 - a.2) < (b.1 - a.1) * (x.2 - a.2)) := by
        rw [show (c * x.1 - c * a.1) * (c * b.2 - c * a.2) = c ^ 2 * ((x.1 - a.1) * (b.2 - a.2)) by ring,
          show (c * b.1 - c * a.1) * (c * x.2 - c * a.2) = c ^ 2 * ((b.1 - a.1) * (x.2 - a.2)) by ring]
        exact mul_lt_mul_iff_right₀ hc2_pos
      have hcond3 : (c * b.2 ≤ c * x.2 ∧ c * x.2 < c * a.2) ↔ (b.2 ≤ x.2 ∧ x.2 < a.2) :=
        ⟨fun ⟨h1, h2⟩ => ⟨(mul_le_mul_iff_right₀ hc_pos).mp h1, (mul_lt_mul_iff_right₀ hc_pos).mp h2⟩,
         fun ⟨h1, h2⟩ => ⟨(mul_le_mul_iff_right₀ hc_pos).mpr h1, (mul_lt_mul_iff_right₀ hc_pos).mpr h2⟩⟩
      have hcond4 : ((c * x.1 - c * b.1) * (c * a.2 - c * b.2) <
          (c * a.1 - c * b.1) * (c * x.2 - c * b.2)) ↔
          ((x.1 - b.1) * (a.2 - b.2) < (a.1 - b.1) * (x.2 - b.2)) := by
        rw [show (c * x.1 - c * b.1) * (c * a.2 - c * b.2) = c ^ 2 * ((x.1 - b.1) * (a.2 - b.2)) by ring,
          show (c * a.1 - c * b.1) * (c * x.2 - c * b.2) = c ^ 2 * ((a.1 - b.1) * (x.2 - b.2)) by ring]
        exact mul_lt_mul_iff_right₀ hc2_pos
      simp only [hcond1, hcond2, hcond3, hcond4]
    have hwRay_scale : ∀ x : ℝ × ℝ, wRay Q' (scaleIn x) = wRay Q x := by
      intro x
      unfold wRay
      rw [← Fin.sum_univ_def, ← Fin.sum_univ_def]
      let eL : Fin Q.length ≃ Fin Q'.length := finCongr hLen_Q'.symm
      rw [← Equiv.sum_comp eL]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hg0 : Q'[(eL i).val]'(eL i).isLt = scaleIn (Q[i.val]'i.isLt) := by
        simp [eL, Q']
      have hg1 : Q'[((eL i).val + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt (eL i).isLt)) =
          scaleIn (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ hQ_pos)) := by
        simp only [eL, Q', List.getElem_map, hLen_Q']
        rfl
      rw [hg0, hg1, hEdgeCross_scale]
    have hEdgeQ'_sub_sq1 : ∀ y ∈ polyEdgeSet2D Q', |y.1| < 1 ∧ |y.2| < 1 := by
      intro y hy
      rcases Set.mem_iUnion.mp hy with ⟨i, u, v, hu, hv, huv, rfl⟩
      obtain ⟨ha1, ha2⟩ := hInSq1_Q' _ (List.getElem_mem _)
      obtain ⟨hb1, hb2⟩ := hInSq1_Q' _ (List.getElem_mem _)
      rcases abs_lt.mp ha1 with ⟨ha1_lo, ha1_hi⟩
      rcases abs_lt.mp ha2 with ⟨ha2_lo, ha2_hi⟩
      rcases abs_lt.mp hb1 with ⟨hb1_lo, hb1_hi⟩
      rcases abs_lt.mp hb2 with ⟨hb2_lo, hb2_hi⟩
      exact ⟨abs_lt.mpr ⟨hConvLtLo hu hv huv ha1_lo hb1_lo, hConvLtHi hu hv huv ha1_hi hb1_hi⟩,
             abs_lt.mpr ⟨hConvLtLo hu hv huv ha2_lo hb2_lo, hConvLtHi hu hv huv ha2_hi hb2_hi⟩⟩
    obtain ⟨Φ₂, Φ₂_inv, hPA, hImgE'⟩ := ambient_pl_schoenflies_square4 Q' hSimp_Q' hInSq4_Q'
    rcases hPA with ⟨_, hCont_inv, hMaps_Φ, hMaps_inv, hLeft_Φ, hRight_Φ, hBdry4_Φ, _, _⟩
    let E' : Set (ℝ × ℝ) := polyEdgeSet2D Q'
    have hE'_sub4 : E' ⊆ closedSquare2 4 := by
      intro y hy
      obtain ⟨h1, h2⟩ := hEdgeQ'_sub_sq1 y hy
      exact ⟨by linarith, by linarith⟩
    have hMemE'_iff : ∀ y ∈ closedSquare2 4, y ∈ E' ↔ max (|(Φ₂ y).1|) (|(Φ₂ y).2|) = 2 := by
      intro y hy4
      constructor
      · intro hyE
        have hmem : Φ₂ y ∈ Φ₂ '' E' := Set.mem_image_of_mem Φ₂ hyE
        rw [hImgE'] at hmem
        exact hmem.2
      · intro hmax2
        have hmem : Φ₂ y ∈ Φ₂ '' E' := by
          rw [hImgE']
          exact ⟨hMaps_Φ hy4, hmax2⟩
        rcases hmem with ⟨z, hzE, hzeq⟩
        have hzy : z = y := by
          calc z = Φ₂_inv (Φ₂ z) := (hLeft_Φ z (hE'_sub4 hzE)).symm
            _ = Φ₂_inv (Φ₂ y) := by rw [hzeq]
            _ = y := hLeft_Φ y hy4
        rwa [← hzy]
    let U_sq : Set (ℝ × ℝ) := {u : ℝ × ℝ | max (|u.1|) (|u.2|) < 2}
    let U_ann : Set (ℝ × ℝ) := {u : ℝ × ℝ | u ∈ closedSquare2 4 ∧ 2 < max (|u.1|) (|u.2|)}
    let U_far : Set (ℝ × ℝ) := {y : ℝ × ℝ | 4 ≤ max (|y.1|) (|y.2|)}
    let Ω_in : Set (ℝ × ℝ) := Φ₂_inv '' U_sq
    let Ω_out : Set (ℝ × ℝ) := (Φ₂_inv '' U_ann) ∪ U_far
    have hUsq_sub4 : U_sq ⊆ closedSquare2 4 := by
      intro u hu
      have h1 : |u.1| < 2 := lt_of_le_of_lt (le_max_left _ _) hu
      have h2 : |u.2| < 2 := lt_of_le_of_lt (le_max_right _ _) hu
      exact ⟨by linarith, by linarith⟩
    have hUann_sub4 : U_ann ⊆ closedSquare2 4 := fun _ hu => hu.1
    have hConv_Usq : Convex ℝ U_sq := by
      intro x hx y hy α β hα hβ hαβ
      have hx' : max (|x.1|) (|x.2|) < 2 := hx
      have hy' : max (|y.1|) (|y.2|) < 2 := hy
      have hx1 := abs_lt.mp (lt_of_le_of_lt (le_max_left _ _) hx')
      have hx2 := abs_lt.mp (lt_of_le_of_lt (le_max_right _ _) hx')
      have hy1 := abs_lt.mp (lt_of_le_of_lt (le_max_left _ _) hy')
      have hy2 := abs_lt.mp (lt_of_le_of_lt (le_max_right _ _) hy')
      exact max_lt
        (abs_lt.mpr ⟨hConvLtLo hα hβ hαβ hx1.1 hy1.1, hConvLtHi hα hβ hαβ hx1.2 hy1.2⟩)
        (abs_lt.mpr ⟨hConvLtLo hα hβ hαβ hx2.1 hy2.1, hConvLtHi hα hβ hαβ hx2.2 hy2.2⟩)
    have hPre_Ωin : IsPreconnected Ω_in :=
      hConv_Usq.isPreconnected.image Φ₂_inv (hCont_inv.mono hUsq_sub4)
    have hPre_Uann : IsPreconnected U_ann := by
      let B_E : Set (ℝ × ℝ) := {u | 2 < u.1 ∧ u.1 ≤ 4 ∧ -4 ≤ u.2 ∧ u.2 ≤ 4}
      let B_N : Set (ℝ × ℝ) := {u | -4 ≤ u.1 ∧ u.1 ≤ 4 ∧ 2 < u.2 ∧ u.2 ≤ 4}
      let B_W : Set (ℝ × ℝ) := {u | -4 ≤ u.1 ∧ u.1 < -2 ∧ -4 ≤ u.2 ∧ u.2 ≤ 4}
      let B_S : Set (ℝ × ℝ) := {u | -4 ≤ u.1 ∧ u.1 ≤ 4 ∧ -4 ≤ u.2 ∧ u.2 < -2}
      have hPE : IsPreconnected B_E := by
        refine Convex.isPreconnected fun x hx y hy α β hα hβ hαβ =>
          ⟨hConvLtLo hα hβ hαβ hx.1 hy.1, hConvHi hα hβ hαβ hx.2.1 hy.2.1,
           hConvLo hα hβ hαβ hx.2.2.1 hy.2.2.1, hConvHi hα hβ hαβ hx.2.2.2 hy.2.2.2⟩
      have hPN : IsPreconnected B_N := by
        refine Convex.isPreconnected fun x hx y hy α β hα hβ hαβ =>
          ⟨hConvLo hα hβ hαβ hx.1 hy.1, hConvHi hα hβ hαβ hx.2.1 hy.2.1,
           hConvLtLo hα hβ hαβ hx.2.2.1 hy.2.2.1, hConvHi hα hβ hαβ hx.2.2.2 hy.2.2.2⟩
      have hPW : IsPreconnected B_W := by
        refine Convex.isPreconnected fun x hx y hy α β hα hβ hαβ =>
          ⟨hConvLo hα hβ hαβ hx.1 hy.1, hConvLtHi hα hβ hαβ hx.2.1 hy.2.1,
           hConvLo hα hβ hαβ hx.2.2.1 hy.2.2.1, hConvHi hα hβ hαβ hx.2.2.2 hy.2.2.2⟩
      have hPS : IsPreconnected B_S := by
        refine Convex.isPreconnected fun x hx y hy α β hα hβ hαβ =>
          ⟨hConvLo hα hβ hαβ hx.1 hy.1, hConvHi hα hβ hαβ hx.2.1 hy.2.1,
           hConvLo hα hβ hαβ hx.2.2.1 hy.2.2.1, hConvLtHi hα hβ hαβ hx.2.2.2 hy.2.2.2⟩
      have hEN : IsPreconnected (B_E ∪ B_N) :=
        hPE.union (3, 3) (by dsimp [B_E]; norm_num) (by dsimp [B_N]; norm_num) hPN
      have hENW : IsPreconnected ((B_E ∪ B_N) ∪ B_W) :=
        hEN.union (-3, 3) (Or.inr (by dsimp [B_N]; norm_num)) (by dsimp [B_W]; norm_num) hPW
      have hENWS : IsPreconnected (((B_E ∪ B_N) ∪ B_W) ∪ B_S) :=
        hENW.union (-3, -3) (Or.inr (by dsimp [B_W]; norm_num)) (by dsimp [B_S]; norm_num) hPS
      have hEq : U_ann = (((B_E ∪ B_N) ∪ B_W) ∪ B_S) := by
        ext u
        simp only [U_ann, closedSquare2, B_E, B_N, B_W, B_S, Set.mem_ofPred_eq, Set.mem_union]
        constructor
        · rintro ⟨⟨hu1, hu2⟩, hmax⟩
          rcases abs_le.mp hu1 with ⟨hu1_lo, hu1_hi⟩
          rcases abs_le.mp hu2 with ⟨hu2_lo, hu2_hi⟩
          rcases lt_max_iff.mp hmax with h1 | h2
          · rcases lt_abs.mp h1 with hpos | hneg
            · left; left; left; exact ⟨hpos, hu1_hi, hu2_lo, hu2_hi⟩
            · left; right; exact ⟨hu1_lo, by linarith, hu2_lo, hu2_hi⟩
          · rcases lt_abs.mp h2 with hpos | hneg
            · left; left; right; exact ⟨hu1_lo, hu1_hi, hpos, hu2_hi⟩
            · right; exact ⟨hu1_lo, hu1_hi, hu2_lo, by linarith⟩
        · rintro (((hE | hN) | hW) | hS)
          · exact ⟨⟨abs_le.mpr ⟨by linarith [hE.1], hE.2.1⟩, abs_le.mpr ⟨hE.2.2.1, hE.2.2.2⟩⟩,
              lt_of_lt_of_le (by linarith [le_abs_self u.1, hE.1]) (le_max_left _ _)⟩
          · exact ⟨⟨abs_le.mpr ⟨hN.1, hN.2.1⟩, abs_le.mpr ⟨by linarith [hN.2.2.1], hN.2.2.2⟩⟩,
              lt_of_lt_of_le (by linarith [le_abs_self u.2, hN.2.2.1]) (le_max_right _ _)⟩
          · exact ⟨⟨abs_le.mpr ⟨hW.1, by linarith [hW.2.1]⟩, abs_le.mpr ⟨hW.2.2.1, hW.2.2.2⟩⟩,
              lt_of_lt_of_le (by linarith [neg_le_abs u.1, hW.2.1]) (le_max_left _ _)⟩
          · exact ⟨⟨abs_le.mpr ⟨hS.1, hS.2.1⟩, abs_le.mpr ⟨hS.2.2.1, by linarith [hS.2.2.2]⟩⟩,
              lt_of_lt_of_le (by linarith [neg_le_abs u.2, hS.2.2.2]) (le_max_right _ _)⟩
      rw [hEq]
      exact hENWS
    have hPre_Ufar : IsPreconnected U_far := by
      let H_E : Set (ℝ × ℝ) := {y | 4 ≤ y.1}
      let H_N : Set (ℝ × ℝ) := {y | 4 ≤ y.2}
      let H_W : Set (ℝ × ℝ) := {y | y.1 ≤ -4}
      let H_S : Set (ℝ × ℝ) := {y | y.2 ≤ -4}
      have hPE : IsPreconnected H_E :=
        Convex.isPreconnected fun x hx y hy α β hα hβ hαβ => hConvLo hα hβ hαβ hx hy
      have hPN : IsPreconnected H_N :=
        Convex.isPreconnected fun x hx y hy α β hα hβ hαβ => hConvLo hα hβ hαβ hx hy
      have hPW : IsPreconnected H_W :=
        Convex.isPreconnected fun x hx y hy α β hα hβ hαβ => hConvHi hα hβ hαβ hx hy
      have hPS : IsPreconnected H_S :=
        Convex.isPreconnected fun x hx y hy α β hα hβ hαβ => hConvHi hα hβ hαβ hx hy
      have hEN : IsPreconnected (H_E ∪ H_N) :=
        hPE.union (4, 4) (by dsimp [H_E]; norm_num) (by dsimp [H_N]; norm_num) hPN
      have hENW : IsPreconnected ((H_E ∪ H_N) ∪ H_W) :=
        hEN.union (-4, 4) (Or.inr (by dsimp [H_N]; norm_num)) (by dsimp [H_W]; norm_num) hPW
      have hENWS : IsPreconnected (((H_E ∪ H_N) ∪ H_W) ∪ H_S) :=
        hENW.union (-4, -4) (Or.inr (by dsimp [H_W]; norm_num)) (by dsimp [H_S]; norm_num) hPS
      have hEq : U_far = (((H_E ∪ H_N) ∪ H_W) ∪ H_S) := by
        ext y
        simp only [U_far, H_E, H_N, H_W, H_S, Set.mem_ofPred_eq, Set.mem_union]
        constructor
        · intro hmax
          rcases le_max_iff.mp hmax with h1 | h2
          · rcases le_abs.mp h1 with hp | hn
            · left; left; left; exact hp
            · left; right; linarith
          · rcases le_abs.mp h2 with hp | hn
            · left; left; right; exact hp
            · right; linarith
        · rintro (((hE | hN) | hW) | hS)
          · exact le_trans (by linarith [le_abs_self y.1]) (le_max_left _ _)
          · exact le_trans (by linarith [le_abs_self y.2]) (le_max_right _ _)
          · exact le_trans (by linarith [neg_le_abs y.1]) (le_max_left _ _)
          · exact le_trans (by linarith [neg_le_abs y.2]) (le_max_right _ _)
      rw [hEq]
      exact hENWS
    have hPre_Ωout : IsPreconnected Ω_out := by
      have hPre_img : IsPreconnected (Φ₂_inv '' U_ann) :=
        hPre_Uann.image Φ₂_inv (hCont_inv.mono hUann_sub4)
      have h40_sq4 : ((4 : ℝ), (0 : ℝ)) ∈ closedSquare2 4 := by
        simp [closedSquare2]
      have h40_max : max (|((4 : ℝ), (0 : ℝ)).1|) (|((4 : ℝ), (0 : ℝ)).2|) = 4 := by norm_num
      have h40_ann : ((4 : ℝ), (0 : ℝ)) ∈ U_ann := ⟨h40_sq4, by rw [h40_max]; norm_num⟩
      have h40_fix : Φ₂_inv (4, 0) = (4, 0) := by
        calc Φ₂_inv (4, 0) = Φ₂_inv (Φ₂ (4, 0)) := by rw [hBdry4_Φ (4, 0) h40_sq4 h40_max]
          _ = (4, 0) := hLeft_Φ (4, 0) h40_sq4
      exact hPre_img.union (4, 0) ⟨(4, 0), h40_ann, h40_fix⟩
        (by dsimp [U_far]; rw [h40_max]) hPre_Ufar
    have hDisj_in_E' : Disjoint Ω_in E' := by
      rw [Set.disjoint_left]
      rintro _ ⟨u, hu, rfl⟩ hyE
      have hy4 : Φ₂_inv u ∈ closedSquare2 4 := hMaps_inv (hUsq_sub4 hu)
      have hmax2 := (hMemE'_iff (Φ₂_inv u) hy4).mp hyE
      rw [hRight_Φ u (hUsq_sub4 hu)] at hmax2
      have hlt2 : max (|u.1|) (|u.2|) < 2 := hu
      linarith
    have hDisj_out_E' : Disjoint Ω_out E' := by
      rw [Set.disjoint_left]
      rintro y (⟨u, hu, rfl⟩ | hy_far) hyE
      · have hy4 : Φ₂_inv u ∈ closedSquare2 4 := hMaps_inv hu.1
        have hmax2 := (hMemE'_iff (Φ₂_inv u) hy4).mp hyE
        rw [hRight_Φ u hu.1] at hmax2
        linarith [hu.2]
      · obtain ⟨hy1, hy2⟩ := hEdgeQ'_sub_sq1 y hyE
        have hlt1 : max (|y.1|) (|y.2|) < 1 := max_lt hy1 hy2
        have hge4 : 4 ≤ max (|y.1|) (|y.2|) := hy_far
        linarith
    have hComplE'_sub : E'ᶜ ⊆ Ω_in ∪ Ω_out := by
      intro y hy_notE
      by_cases hfar : 4 ≤ max (|y.1|) (|y.2|)
      · exact Or.inr (Or.inr hfar)
      · have hlt4 : max (|y.1|) (|y.2|) < 4 := not_le.mp hfar
        have hy4 : y ∈ closedSquare2 4 :=
          ⟨le_of_lt (lt_of_le_of_lt (le_max_left _ _) hlt4),
           le_of_lt (lt_of_le_of_lt (le_max_right _ _) hlt4)⟩
        have hne2 : max (|(Φ₂ y).1|) (|(Φ₂ y).2|) ≠ 2 :=
          fun h2 => hy_notE ((hMemE'_iff y hy4).mpr h2)
        rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
        · exact Or.inl ⟨Φ₂ y, hlt2, hLeft_Φ y hy4⟩
        · exact Or.inr (Or.inl ⟨Φ₂ y, ⟨hMaps_Φ hy4, hgt2⟩, hLeft_Φ y hy4⟩)
    have h05_out : ((0 : ℝ), (5 : ℝ)) ∈ Ω_out :=
      Or.inr (by dsimp [U_far]; norm_num)
    have hw05 : wRay Q' (0, 5) = 0 := by
      unfold wRay
      apply List.sum_eq_zero
      intro z hz
      rcases List.mem_map.mp hz with ⟨i, _, rfl⟩
      have ha2 : (Q'[i.val]'i.isLt).2 < 1 :=
        (abs_lt.mp (hInSq1_Q' _ (List.getElem_mem _)).2).2
      have hb2 : (Q'[(i.val + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))).2 < 1 :=
        (abs_lt.mp (hInSq1_Q' _ (List.getElem_mem _)).2).2
      unfold edgeCrossInt
      split_ifs with h1 _ h2 _
      · exact absurd h1.2 (by dsimp; linarith)
      · rfl
      · exact absurd h2.2 (by dsimp; linarith)
      · rfl
      · rfl
    have hw_out : ∀ y ∈ Ω_out, wRay Q' y = 0 := fun y hy =>
      (hConst Q' hQ'_3 Ω_out hPre_Ωout hDisj_out_E' y hy (0, 5) h05_out).trans hw05
    have hy₀_notE' : scaleIn p₀ ∉ E' := by
      intro hmem
      have hout := (hEdge_scale (scaleIn p₀)).mp hmem
      rw [hOutIn p₀] at hout
      exact hp₀_not hout
    have hwy₀ : wRay Q' (scaleIn p₀) = 1 := (hwRay_scale p₀).trans hw_p₀
    have hy₀_in : scaleIn p₀ ∈ Ω_in := by
      rcases hComplE'_sub hy₀_notE' with hin | hout
      · exact hin
      · exfalso
        have hz := hw_out (scaleIn p₀) hout
        omega
    have hw_in : ∀ y ∈ Ω_in, wRay Q' y = 1 := fun y hy =>
      (hConst Q' hQ'_3 Ω_in hPre_Ωin hDisj_in_E' y hy (scaleIn p₀) hy₀_in).trans hwy₀
    have hInt_Q'_eq : jordanInt2D Q' = Ω_in := by
      ext y
      constructor
      · rintro ⟨hy_notE, hy_wne⟩
        rcases hComplE'_sub hy_notE with hin | hout
        · exact hin
        · exact absurd (hw_out y hout) hy_wne
      · intro hy_in
        exact ⟨Set.disjoint_left.mp hDisj_in_E' hy_in, by rw [hw_in y hy_in]; norm_num⟩
    have hInt_Q_img : jordanInt2D Q = scaleOut '' jordanInt2D Q' := by
      ext x
      constructor
      · rintro ⟨hx_not, hx_wne⟩
        refine ⟨scaleIn x, ⟨?_, ?_⟩, hOutIn x⟩
        · intro hfE
          have hgE := (hEdge_scale (scaleIn x)).mp hfE
          rw [hOutIn x] at hgE
          exact hx_not hgE
        · rwa [hwRay_scale x]
      · rintro ⟨y, ⟨hy_not, hy_wne⟩, rfl⟩
        refine ⟨fun hgE => hy_not ((hEdge_scale y).mpr hgE), ?_⟩
        rw [← hwRay_scale (scaleOut y), hInOut y]
        exact hy_wne
    refine ⟨hwRay_global, ?_⟩
    rw [hInt_Q_img, hInt_Q'_eq]
    exact hPre_Ωin.image scaleOut hCont_out.continuousOn

  
  
  
  have h_s7 :
      ∀ (C₂ C₂_rim Ks : List (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (δ₀ : ℝ),
        3 ≤ Ks.length →
        IsCompact (jordanDisk2D C₂) →
        IsOpen (jordanInt2D C₂_rim) →
        jordanDisk2D C₂ ⊆ jordanInt2D C₂_rim →
        (let B_col2 : Set (ℝ × ℝ) := jordanDisk2D C₂_rim \ jordanInt2D C₂
         IsCompact B_col2 →
         (jordanInt2D C₂).Nonempty →
         IsPreconnected (jordanInt2D Ks) →
         jordanInt2D C₂ ⊆ jordanInt2D Ks →
         ContinuousOn f B_col2 →
         polyEdgeSet2D Ks = {q ∈ B_col2 | f q = δ₀} →
         (∀ p ∈ polyEdgeSet2D C₂, f p < δ₀) →
         (∀ q ∈ polyEdgeSet2D C₂_rim, δ₀ < f q) →
         (∀ q ∈ B_col2, f q < δ₀ →
           ∃ q_near ∈ jordanInt2D Ks,
             ∀ θ ∈ Set.Icc (0 : ℝ) 1,
               let q_θ := (1 - θ) • q + θ • q_near
               q_θ ∈ B_col2 ∧ f q_θ < δ₀) →
         jordanDisk2D Ks = jordanDisk2D C₂ ∪ {q ∈ B_col2 | f q ≤ δ₀}) := by
    intro C₂ C₂_rim Ks f δ₀ hKs_3 hComp_C2 hOpen_rim hC2_sub_rim B_col2
      hComp_Bcol2 hNe_C2 hPre_Ks hInt_C2_sub_Ks hCont_f hEdge_Ks hf_C2 hf_rim hSeg_sub
    obtain ⟨_, _, hConst, _, _, _⟩ := w_ray_engine_and_triangle
    let U_in : Set (ℝ × ℝ) := jordanInt2D C₂ ∪ {q ∈ B_col2 | f q < δ₀}
    let U_out : Set (ℝ × ℝ) := (jordanDisk2D C₂_rim)ᶜ ∪ {q ∈ B_col2 | δ₀ < f q}
    
    have hCompl_Uin : U_inᶜ = (jordanInt2D C₂_rim)ᶜ ∪ (B_col2 ∩ f ⁻¹' Set.Ici δ₀) := by
      ext x
      constructor
      · intro hx
        by_cases hx_rim : x ∈ jordanInt2D C₂_rim
        · right
          have hx_not_C2 : x ∉ jordanInt2D C₂ := fun h => hx (Or.inl h)
          have hx_B : x ∈ B_col2 := ⟨Or.inr hx_rim, hx_not_C2⟩
          have hnot_lt : ¬ f x < δ₀ := fun hlt => hx (Or.inr ⟨hx_B, hlt⟩)
          exact ⟨hx_B, not_lt.mp hnot_lt⟩
        · exact Or.inl hx_rim
      · rintro (hx_not_rim | ⟨hx_B, hge⟩)
        · rintro (hx_C2 | ⟨hx_B, hlt⟩)
          · exact hx_not_rim (hC2_sub_rim (Or.inr hx_C2))
          · rcases hx_B.1 with hx_edge_rim | hx_int_rim
            · exact absurd (hf_rim x hx_edge_rim) (not_lt.mpr (le_of_lt hlt))
            · exact hx_not_rim hx_int_rim
        · rintro (hx_C2 | ⟨_, hlt⟩)
          · exact hx_B.2 hx_C2
          · exact not_lt_of_ge hge hlt
    have hClosed_Uin_c : IsClosed U_inᶜ := by
      rw [hCompl_Uin]
      exact hOpen_rim.isClosed_compl.union
        (hCont_f.preimage_isClosed_of_isClosed hComp_Bcol2.isClosed isClosed_Ici)
    have hOpen_Uin : IsOpen U_in := by
      rw [← compl_compl U_in]
      exact hClosed_Uin_c.isOpen_compl
    
    have hCompl_Uout : U_outᶜ = jordanDisk2D C₂ ∪ (B_col2 ∩ f ⁻¹' Set.Iic δ₀) := by
      ext x
      constructor
      · intro hx
        have hx_rim_disk : x ∈ jordanDisk2D C₂_rim := by
          by_contra hnot
          exact hx (Or.inl hnot)
        by_cases hx_C2 : x ∈ jordanInt2D C₂
        · exact Or.inl (Or.inr hx_C2)
        · right
          have hx_B : x ∈ B_col2 := ⟨hx_rim_disk, hx_C2⟩
          have hnot_gt : ¬ δ₀ < f x := fun hgt => hx (Or.inr ⟨hx_B, hgt⟩)
          exact ⟨hx_B, not_lt.mp hnot_gt⟩
      · rintro (hx_C2_disk | ⟨hx_B, hle⟩)
        · rintro (hx_not_rim | ⟨hx_B, hgt⟩)
          · exact hx_not_rim ( Or.inr (hC2_sub_rim hx_C2_disk) )
          · rcases hx_C2_disk with hx_edge_C2 | hx_int_C2
            · exact absurd (hf_C2 x hx_edge_C2) (not_lt.mpr (le_of_lt hgt))
            · exact hx_B.2 hx_int_C2
        · rintro (hx_not_rim | ⟨_, hgt⟩)
          · exact hx_not_rim hx_B.1
          · exact not_lt_of_ge hle hgt
    have hClosed_Uout_c : IsClosed U_outᶜ := by
      rw [hCompl_Uout]
      exact hComp_C2.isClosed.union
        (hCont_f.preimage_isClosed_of_isClosed hComp_Bcol2.isClosed isClosed_Iic)
    have hOpen_Uout : IsOpen U_out := by
      rw [← compl_compl U_out]
      exact hClosed_Uout_c.isOpen_compl
    
    have hDisj_U : Disjoint U_in U_out := by
      rw [Set.disjoint_left]
      rintro x (hx_C2 | ⟨hx_B, hlt⟩) (hx_not_rim | ⟨hx_B', hgt⟩)
      · exact hx_not_rim (Or.inr (hC2_sub_rim (Or.inr hx_C2)))
      · exact hx_B'.2 hx_C2
      · exact hx_not_rim hx_B.1
      · linarith
    have hCov_Ks : jordanInt2D Ks ⊆ U_in ∪ U_out := by
      rintro x ⟨hx_not_edge, _⟩
      by_cases hx_rim : x ∈ jordanDisk2D C₂_rim
      · by_cases hx_C2 : x ∈ jordanInt2D C₂
        · exact Or.inl (Or.inl hx_C2)
        · have hx_B : x ∈ B_col2 := ⟨hx_rim, hx_C2⟩
          have hne : f x ≠ δ₀ := by
            intro heq
            apply hx_not_edge
            rw [hEdge_Ks]
            exact ⟨hx_B, heq⟩
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inl (Or.inr ⟨hx_B, hlt⟩)
          · exact Or.inr (Or.inr ⟨hx_B, hgt⟩)
      · exact Or.inr (Or.inl hx_rim)
    have hInter_ne : (jordanInt2D Ks ∩ U_in).Nonempty := by
      obtain ⟨p₀, hp₀⟩ := hNe_C2
      exact ⟨p₀, hInt_C2_sub_Ks hp₀, Or.inl hp₀⟩
    have hFwd : jordanInt2D Ks ⊆ U_in :=
      hPre_Ks.subset_left_of_subset_union hOpen_Uin hOpen_Uout hDisj_U hCov_Ks hInter_ne
    
    have hBwd : U_in ⊆ jordanInt2D Ks := by
      rintro x (hx_C2 | ⟨hx_B, hlt⟩)
      · exact hInt_C2_sub_Ks hx_C2
      · obtain ⟨q_near, hqn_int, hseg⟩ := hSeg_sub x hx_B hlt
        have hDisj_seg : Disjoint (segment ℝ x q_near) (polyEdgeSet2D Ks) := by
          rw [Set.disjoint_left]
          intro z hz hz_edge
          rw [segment_eq_image ℝ x q_near] at hz
          rcases hz with ⟨θ, hθ, rfl⟩
          have hz_lt : f ((1 - θ) • x + θ • q_near) < δ₀ := (hseg θ hθ).2
          rw [hEdge_Ks] at hz_edge
          linarith [hz_edge.2]
        have hx_not_edge : x ∉ polyEdgeSet2D Ks :=
          Set.disjoint_left.mp hDisj_seg (left_mem_segment ℝ x q_near)
        have hw_eq : wRay Ks x = wRay Ks q_near :=
          hConst Ks hKs_3 (segment ℝ x q_near) (convex_segment x q_near).isPreconnected
            hDisj_seg x (left_mem_segment ℝ x q_near) q_near (right_mem_segment ℝ x q_near)
        exact ⟨hx_not_edge, hw_eq ▸ hqn_int.2⟩
    have hInt_eq : jordanInt2D Ks = U_in := Set.Subset.antisymm hFwd hBwd
    
    have hUin_eq : U_in = jordanDisk2D C₂ ∪ {q ∈ B_col2 | f q < δ₀} := by
      ext x
      constructor
      · rintro (hx_C2 | hx_sub)
        · exact Or.inl (Or.inr hx_C2)
        · exact Or.inr hx_sub
      · rintro ((hx_edge_C2 | hx_int_C2) | hx_sub)
        · have hx_B : x ∈ B_col2 :=
            ⟨Or.inr (hC2_sub_rim (Or.inl hx_edge_C2)), fun hInt => hInt.1 hx_edge_C2⟩
          exact Or.inr ⟨hx_B, hf_C2 x hx_edge_C2⟩
        · exact Or.inl hx_int_C2
        · exact Or.inr hx_sub
    ext x
    change x ∈ polyEdgeSet2D Ks ∪ jordanInt2D Ks ↔
      x ∈ jordanDisk2D C₂ ∪ {q ∈ B_col2 | f q ≤ δ₀}
    rw [hInt_eq, hUin_eq, hEdge_Ks]
    simp only [Set.mem_union, Set.mem_sep_iff]
    constructor
    · rintro (⟨hx_B, rfl⟩ | (hx_C2 | ⟨hx_B, hlt⟩))
      · exact Or.inr ⟨hx_B, le_rfl⟩
      · exact Or.inl hx_C2
      · exact Or.inr ⟨hx_B, le_of_lt hlt⟩
    · rintro (hx_C2 | ⟨hx_B, hle⟩)
      · exact Or.inr (Or.inl hx_C2)
      · rcases lt_or_eq_of_le hle with hlt | heq
        · exact Or.inr (Or.inr ⟨hx_B, hlt⟩)
        · exact Or.inl ⟨hx_B, heq⟩

  
  
  
  intro C₂ C₂_rim K₀ M_s owner firstIdx lastIdx q_vert
    hSimp_C2 hComp_C2 hOpen_rim hC2_sub_rim B_col2 Ks
    hComp_Bcol2 hSimp_K0 hwRay_K0 hEdge_K0_B hDisk_C2_K0 _hDisk_K0_rim
    hCB hSimp_Ks hQuad_B
  have hK0_3 : 3 ≤ K₀.length := hSimp_K0.1
  have hLen_Ks : Ks.length = M_s := List.length_ofFn
  have hMs_3 : 3 ≤ M_s := hLen_Ks ▸ hSimp_Ks.1
  obtain ⟨hEdge_sub_quad, hwRay_off_quad, hTube_sep⟩ :=
    h_s5 K₀ M_s owner firstIdx lastIdx q_vert hK0_3 hMs_3 hCB
  have hEdge_Ks_B : polyEdgeSet2D Ks ⊆ B_col2 := by
    intro p hp
    rcases Set.mem_iUnion.mp (hEdge_sub_quad hp) with ⟨m, hm⟩
    exact hQuad_B m hm
  have hC2_int_prop : ∀ p ∈ jordanInt2D C₂, p ∉ polyEdgeSet2D Ks ∧ wRay Ks p = 1 := by
    intro p hp_C2
    have hp_not_B : p ∉ B_col2 := fun hB => hB.2 hp_C2
    have hp_not_Ks : p ∉ polyEdgeSet2D Ks := fun hE => hp_not_B (hEdge_Ks_B hE)
    have hp_not_quad : ∀ m : Fin M_s, p ∉ convexHull ℝ
        ({K₀[(owner m).val]'(owner m).isLt,
          K₀[(owner ⟨(m.val + 1) % M_s, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩).val]'
            (owner ⟨(m.val + 1) % M_s, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩).isLt,
          q_vert ⟨(m.val + 1) % M_s, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩,
          q_vert m} : Set (ℝ × ℝ)) :=
      fun m hm => hp_not_B (hQuad_B m hm)
    have hw_eq : wRay Ks p = wRay K₀ p := hwRay_off_quad p hp_not_quad
    have hp_not_K0 : p ∉ polyEdgeSet2D K₀ := fun hE => hp_not_B (hEdge_K0_B hE)
    have hp_in_K0 : p ∈ jordanDisk2D K₀ := hDisk_C2_K0 (Or.inr hp_C2)
    have hw_ne0 : wRay K₀ p ≠ 0 := by
      rcases hp_in_K0 with hE | hI
      · exact absurd hE hp_not_K0
      · exact hI.2
    have hw_K0_1 : wRay K₀ p = 1 := by
      rcases hwRay_K0 p hp_not_K0 with hz | h1
      · exact absurd hz hw_ne0
      · exact h1
    exact ⟨hp_not_Ks, hw_eq.trans hw_K0_1⟩
  have hInt_C2_sub_Ks : jordanInt2D C₂ ⊆ jordanInt2D Ks := by
    intro p hp
    obtain ⟨hnot, hw1⟩ := hC2_int_prop p hp
    exact ⟨hnot, by rw [hw1]; norm_num⟩
  obtain ⟨hNe_C2, _⟩ := h_s6 C₂ hSimp_C2
  obtain ⟨p₀, hp₀_C2⟩ := hNe_C2
  obtain ⟨hp₀_not_Ks, hw_Ks_p₀⟩ := hC2_int_prop p₀ hp₀_C2
  obtain ⟨hwRay_Ks, hPre_Ks⟩ := (h_s6 Ks hSimp_Ks).2 p₀ hp₀_not_Ks hw_Ks_p₀
  refine ⟨hwRay_Ks, ?_⟩
  intro f δ₀ d_sep hd_sep hCont_f hEdge_Ks hf_C2 hf_rim hSep hVert_dist hNear
  refine h_s7 C₂ C₂_rim Ks f δ₀ hSimp_Ks.1 hComp_C2 hOpen_rim hC2_sub_rim
    hComp_Bcol2 ⟨p₀, hp₀_C2⟩ hPre_Ks hInt_C2_sub_Ks hCont_f hEdge_Ks hf_C2 hf_rim ?_
  intro q hq hfq
  obtain ⟨u₀, hu₀, q_near, _hqn_B, hdist_u0, hseg⟩ := hNear q hq hfq
  obtain ⟨_, hqn_not_quad, hw_qn⟩ :=
    hTube_sep d_sep u₀ q_near hd_sep (hSep u₀ hu₀) hVert_dist hdist_u0
  have hqn_not_Ks : q_near ∉ polyEdgeSet2D Ks := by
    intro hE
    rcases Set.mem_iUnion.mp (hEdge_sub_quad hE) with ⟨m, hm⟩
    exact hqn_not_quad m hm
  have hu₀_not_K0 : u₀ ∉ polyEdgeSet2D K₀ := by
    intro hE
    have hge := hSep u₀ hu₀ u₀ hE
    rw [dist_self] at hge
    linarith
  have hu₀_in_K0 : u₀ ∈ jordanDisk2D K₀ := hDisk_C2_K0 (Or.inl hu₀)
  have hw_u0_ne0 : wRay K₀ u₀ ≠ 0 := by
    rcases hu₀_in_K0 with hE | hI
    · exact absurd hE hu₀_not_K0
    · exact hI.2
  have hw_u0_1 : wRay K₀ u₀ = 1 := by
    rcases hwRay_K0 u₀ hu₀_not_K0 with hz | h1
    · exact absurd hz hw_u0_ne0
    · exact h1
  have hqn_int : q_near ∈ jordanInt2D Ks :=
    ⟨hqn_not_Ks, by rw [hw_qn, hw_u0_1]; norm_num⟩
  exact ⟨q_near, hqn_int, hseg⟩

