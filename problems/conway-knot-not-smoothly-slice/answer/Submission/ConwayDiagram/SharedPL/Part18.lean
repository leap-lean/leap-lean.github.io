import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part17

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem half_slab_wedge_cuts_and_sublevel_slices : ∀ (C₁ C₂ C₂_rim : List (ℝ × ℝ)) (ε₀ σ_side : ℝ) (Φ₂₁ : R3 → R3)
      (C₂_sub : List (ℝ × ℝ)) (T₀ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (tets_pos tets_neg : List Tet3)
      (mainApex_pos mainApex_neg : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → R3)
      (edgeFan_pos edgeFan_neg :
        ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) →
        ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) →
        (ℝ × ℝ) → (ℝ × ℝ) → List R3)
      (d_rim h_touch h_rim : ℝ) (M₀ : ℕ)
      (idx_base : Fin M₀ → Fin C₂_sub.length)
      (first_ring last_ring : Fin C₂_sub.length → Fin M₀)
      (u_base v_out : Fin M₀ → ℝ × ℝ)
      (Δ_ring : Fin M₀ → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))
      (W₁ : List (ℝ × ℝ)) (δ₀ : ℝ),
      IsSimplePoly2D C₂ →
      IsSimplePoly2D C₂_rim →
      jordanDisk2D C₂_rim ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} →
      IsCompact (jordanDisk2D C₂) →
      IsCompact (jordanDisk2D C₂_rim) →
      IsOpen (jordanInt2D C₂) →
      IsOpen (jordanInt2D C₂_rim) →
      jordanDisk2D C₂ ⊆ jordanInt2D C₂_rim →
      0 < ε₀ → ε₀ < 1 →
      (σ_side = 1 ∨ σ_side = -1) →
      (let B_col2 : Set (ℝ × ℝ) := jordanDisk2D C₂_rim \ jordanInt2D C₂
       let W_col2 : Set R3 := {x : R3 | (x 0, x 1) ∈ B_col2 ∧ |x 2| ≤ ε₀}
       IsCompact B_col2 →
       IsPiecewiseAffineMapOn W_col2 Φ₂₁ →
       Set.InjOn Φ₂₁ W_col2 →
       (∀ p ∈ polyEdgeSet2D C₂, (Φ₂₁ (mkCubePt p 0)) 2 = 0) →
       CollarBaseTriSpec C₂ C₂_rim Φ₂₁ C₂_sub T₀ →
       CollarHalfSlabMeshSpec C₂ C₂_rim ε₀ Φ₂₁ T₀ true tets_pos mainApex_pos edgeFan_pos →
       CollarHalfSlabMeshSpec C₂ C₂_rim ε₀ Φ₂₁ T₀ false tets_neg mainApex_neg edgeFan_neg →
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
        ∃ (ε_raw : ℝ)
          (M_pos : ℕ) (owner_pos : Fin M_pos → Fin K₀.length)
          (first_pos last_pos : Fin K₀.length → Fin M_pos)
          (Q_pos G_pos : ℝ → ℝ → Fin M_pos → ℝ × ℝ)
          (M_neg : ℕ) (owner_neg : Fin M_neg → Fin K₀.length)
          (first_neg last_neg : Fin K₀.length → Fin M_neg)
          (Q_neg G_neg : ℝ → ℝ → Fin M_neg → ℝ × ℝ)
          (vDom_pos vTgt_pos : ℝ → Fin M_pos → ℝ × ℝ) (ν_pos : ℝ → Fin K₀.length → ℝ)
          (vDom_neg vTgt_neg : ℝ → Fin M_neg → ℝ × ℝ) (ν_neg : ℝ → Fin K₀.length → ℝ),
          ε_raw ∈ Set.Ioo (0 : ℝ) ε₀ ∧ ε_raw ≤ δ₀ / 5 ∧
          3 ≤ M_pos ∧ 3 ≤ M_neg ∧
          (∀ m : Fin M_pos,
            ContinuousOn (fun p : ℝ × ℝ => G_pos p.1 p.2 m)
              (Set.Icc 0 ε_raw ×ˢ Set.Icc (δ₀ - ε_raw) (δ₀ + ε_raw))) ∧
          (∀ m : Fin M_neg,
            ContinuousOn (fun p : ℝ × ℝ => G_neg p.1 p.2 m)
              (Set.Icc (-ε_raw) 0 ×ˢ Set.Icc (δ₀ - ε_raw) (δ₀ + ε_raw))) ∧
          (∀ m : Fin M_pos, G_pos 0 δ₀ m = Γ₀.getD (owner_pos m).val (0, 0)) ∧
          (∀ m : Fin M_neg, G_neg 0 δ₀ m = Γ₀.getD (owner_neg m).val (0, 0)) ∧
          (∀ c ∈ Set.Icc (δ₀ - ε_raw) (δ₀ + ε_raw),
            let Γ_c : List (ℝ × ℝ) := List.ofFn (fun k : Fin M₀ =>
              let hv := σ_side * (Φ₂₁ (mkCubePt (v_out k) 0)) 2
              let qk := (1 - c / hv) • u_base k + (c / hv) • v_out k
              ((Φ₂₁ (mkCubePt qk 0)) 0, (Φ₂₁ (mkCubePt qk 0)) 1))
            ∀ h0 : 0 < K₀.length,
              G_pos 0 c (last_pos ⟨0, h0⟩) = G_neg 0 c (last_neg ⟨0, h0⟩) ∧
              G_pos 0 c (first_pos ⟨1 % K₀.length, Nat.mod_lt _ h0⟩) =
                G_neg 0 c (first_neg ⟨1 % K₀.length, Nat.mod_lt _ h0⟩) ∧
              IsSimplePoly2D Γ_c ∧
              polyEdgeSet2D (List.ofFn (G_pos 0 c)) = polyEdgeSet2D Γ_c ∧
              (∀ x : ℝ × ℝ, wRay (List.ofFn (G_pos 0 c)) x = wRay Γ_c x) ∧
              polyEdgeSet2D (List.ofFn (G_neg 0 c)) = polyEdgeSet2D Γ_c ∧
              (∀ x : ℝ × ℝ, wRay (List.ofFn (G_neg 0 c)) x = wRay Γ_c x)) ∧
          (let Γ_raw : ℝ → ℝ → List (ℝ × ℝ) := fun s c =>
             if 0 ≤ s then List.ofFn (G_pos s c) else List.ofFn (G_neg s c)
           (∀ c ∈ Set.Icc (δ₀ - ε_raw) (δ₀ + ε_raw), ∀ s ∈ Set.Icc (-ε_raw) ε_raw,
             s ≠ 0 → IsSimplePoly2D (Γ_raw s c)) ∧
           (∀ c ∈ Set.Icc (δ₀ - ε_raw) (δ₀ + ε_raw),
             ∀ s₁ ∈ Set.Icc (-ε_raw) ε_raw, ∀ s₂ ∈ Set.Icc (-ε_raw) ε_raw,
             s₁ ≠ s₂ → Disjoint (polyEdgeSet2D (Γ_raw s₁ c)) (polyEdgeSet2D (Γ_raw s₂ c))) ∧
           (∀ c ∈ Set.Icc (δ₀ - ε_raw) (δ₀ + ε_raw), ∀ s ∈ Set.Icc (-ε_raw) ε_raw,
             ∀ q ∈ B_col2,
               σ_side * (Φ₂₁ (mkCubePt q s)) 2 = c →
               ((Φ₂₁ (mkCubePt q s)) 0, (Φ₂₁ (mkCubePt q s)) 1) ∈ polyEdgeSet2D (Γ_raw s c)) ∧
           (∀ κ : ℝ, (κ = 1 ∨ κ = -1) → ∀ ε₁ ∈ Set.Ioc (0 : ℝ) ε_raw,
             WedgeHalfSlabSpec K₀ Γ₀ ε₁ M_pos owner_pos first_pos last_pos
               (vDom_pos κ) (vTgt_pos κ) (ν_pos κ) ∧
             WedgeHalfSlabSpec K₀ Γ₀ ε₁ M_neg owner_neg first_neg last_neg
               (vDom_neg κ) (vTgt_neg κ) (ν_neg κ) ∧
             (∀ s ∈ Set.Icc (0 : ℝ) ε₁, ∀ m : Fin M_pos,
               K₀[(owner_pos m).val]'(owner_pos m).isLt + s • vDom_pos κ m =
                 Q_pos s (δ₀ + κ * s) m ∧
               Γ₀.getD (owner_pos m).val (0, 0) + s • vTgt_pos κ m =
                 G_pos s (δ₀ + κ * s) m) ∧
             (∀ s ∈ Set.Icc (-ε₁) 0, ∀ m : Fin M_neg,
               K₀[(owner_neg m).val]'(owner_neg m).isLt + (-s) • vDom_neg κ m =
                 Q_neg s (δ₀ + κ * s) m ∧
               Γ₀.getD (owner_neg m).val (0, 0) + (-s) • vTgt_neg κ m =
                 G_neg s (δ₀ + κ * s) m) ∧
             (∀ ε ∈ Set.Ioc (0 : ℝ) ε₁,
               let K_slice : ℝ → List (ℝ × ℝ) := fun z =>
                 if 0 ≤ z then
                   List.ofFn (fun m : Fin M_pos =>
                     K₀[(owner_pos m).val]'(owner_pos m).isLt + (ε * z) • vDom_pos κ m)
                 else
                   List.ofFn (fun m : Fin M_neg =>
                     K₀[(owner_neg m).val]'(owner_neg m).isLt + (-ε * z) • vDom_neg κ m)
               (∀ p ∈ jordanDisk2D C₂, ∀ z ∈ Set.Icc (-1 : ℝ) 1,
                 p ∈ polyEdgeSet2D C₂ →
                 collarCutHeight Φ₂₁ σ_side κ ε (mkCubePt p z) < δ₀) ∧
               (∀ q ∈ B_col2, ∀ z ∈ Set.Icc (-1 : ℝ) 1,
                 (∃ r ∈ (jordanInt2D C₂_rim)ᶜ, ‖mkCubePt q 0 - mkCubePt r 0‖ ≤ d_rim) →
                 δ₀ < collarCutHeight Φ₂₁ σ_side κ ε (mkCubePt q z)) ∧
               (∀ z ∈ Set.Icc (-1 : ℝ) 1,
                 jordanDisk2D (K_slice z) =
                   jordanDisk2D C₂ ∪
                     {q ∈ B_col2 | collarCutHeight Φ₂₁ σ_side κ ε (mkCubePt q z) ≤ δ₀} ∧
                 polyEdgeSet2D (K_slice z) =
                   {q ∈ B_col2 | collarCutHeight Φ₂₁ σ_side κ ε (mkCubePt q z) = δ₀}) ∧
               {x : R3 | x ∈ closedCube3 1 ∧ (x 0, x 1) ∈ B_col2 ∧
                 collarCutHeight Φ₂₁ σ_side κ ε x = δ₀} ⊆
                 closure {x : R3 | x ∈ closedCube3 1 ∧ (x 0, x 1) ∈ B_col2 ∧
                   δ₀ < collarCutHeight Φ₂₁ σ_side κ ε x} ∧
               (∀ z ∈ Set.Icc (0 : ℝ) 1, ∀ m : Fin M_pos, ∀ α ∈ Set.Icc (0 : ℝ) 1,
                 let mp1 : Fin M_pos :=
                   ⟨(m.val + 1) % M_pos, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
                 let q₀ := K₀[(owner_pos m).val]'(owner_pos m).isLt + (ε * z) • vDom_pos κ m
                 let q₁ := K₀[(owner_pos mp1).val]'(owner_pos mp1).isLt + (ε * z) • vDom_pos κ mp1
                 let g₀ := Γ₀.getD (owner_pos m).val (0, 0) + (ε * z) • vTgt_pos κ m
                 let g₁ := Γ₀.getD (owner_pos mp1).val (0, 0) + (ε * z) • vTgt_pos κ mp1
                 Φ₂₁ (mkCubePt ((1 - α) • q₀ + α • q₁) (ε * z)) =
                   mkCubePt ((1 - α) • g₀ + α • g₁) (σ_side * (δ₀ + κ * ε * z))) ∧
               (∀ z ∈ Set.Icc (-1 : ℝ) 0, ∀ m : Fin M_neg, ∀ α ∈ Set.Icc (0 : ℝ) 1,
                 let mp1 : Fin M_neg :=
                   ⟨(m.val + 1) % M_neg, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
                 let q₀ := K₀[(owner_neg m).val]'(owner_neg m).isLt + (-ε * z) • vDom_neg κ m
                 let q₁ := K₀[(owner_neg mp1).val]'(owner_neg mp1).isLt + (-ε * z) • vDom_neg κ mp1
                 let g₀ := Γ₀.getD (owner_neg m).val (0, 0) + (-ε * z) • vTgt_neg κ m
                 let g₁ := Γ₀.getD (owner_neg mp1).val (0, 0) + (-ε * z) • vTgt_neg κ mp1
                 Φ₂₁ (mkCubePt ((1 - α) • q₀ + α • q₁) (ε * z)) =
                   mkCubePt ((1 - α) • g₀ + α • g₁) (σ_side * (δ₀ + κ * ε * z)))))))) :=
by
  intro C₁ C₂ C₂_rim ε₀ σ_side Φ₂₁ C₂_sub T₀ tets_pos tets_neg
    mainApex_pos mainApex_neg edgeFan_pos edgeFan_neg
    d_rim h_touch h_rim M₀ idx_base first_ring last_ring u_base v_out Δ_ring W₁ δ₀
    hSimp_C2 _hSimp_rim hRim_sub hComp_C2 _hComp_rim _hOpen_C2 hOpen_rim
    hC2_sub_rim hε₀ _hε₀_lt1 hσ_side
    B_col2 W_col2 hComp_Bcol2 hPA_Φ21 hInj_Φ21 hZero_C2
    hBaseTri hMesh_pos hMesh_neg hRingSpec hδ₀_Ioo K₀ Γ₀

  
  have hMk_0 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 0 = p.1 := fun _ _ => rfl
  have hMk_1 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 1 = p.2 := fun _ _ => rfl
  have hMk_2 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 2 = z := fun _ _ => rfl
  have hMk_self : ∀ x : R3, mkCubePt (x 0, x 1) (x 2) = x := by
    intro x
    ext i
    fin_cases i <;> rfl
  have hMk_scale : ∀ (ε : ℝ) (x : R3), mkCubePt (x 0, x 1) (ε * (x 2)) = scaleZ3 ε x := by
    intro ε x
    ext i
    fin_cases i <;> rfl
  have hMem_Wcol2 : ∀ (p : ℝ × ℝ) (z : ℝ), p ∈ B_col2 → |z| ≤ ε₀ → mkCubePt p z ∈ W_col2 := by
    intro p z hp hz
    change ((mkCubePt p z) 0, (mkCubePt p z) 1) ∈ B_col2 ∧ |(mkCubePt p z) 2| ≤ ε₀
    rw [hMk_0, hMk_1, hMk_2]
    exact ⟨hp, hz⟩
  have hMk_z_norm : ∀ (p : ℝ × ℝ) (z : ℝ), ‖mkCubePt p z - mkCubePt p 0‖ = |z| := by
    intro p z
    have hsq : ‖mkCubePt p z - mkCubePt p 0‖ ^ 2 =
        ∑ i : Fin 3, ‖(mkCubePt p z - mkCubePt p 0).ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) _
    rw [Fin.sum_univ_three] at hsq
    have hc0 : ‖(mkCubePt p z - mkCubePt p 0).ofLp 0‖ ^ 2 = 0 := by
      change |mkCubePt p z 0 - mkCubePt p 0 0| ^ 2 = 0
      rw [hMk_0, hMk_0, sub_self, abs_zero]
      norm_num
    have hc1 : ‖(mkCubePt p z - mkCubePt p 0).ofLp 1‖ ^ 2 = 0 := by
      change |mkCubePt p z 1 - mkCubePt p 0 1| ^ 2 = 0
      rw [hMk_1, hMk_1, sub_self, abs_zero]
      norm_num
    have hc2 : ‖(mkCubePt p z - mkCubePt p 0).ofLp 2‖ ^ 2 = |z| ^ 2 := by
      change |mkCubePt p z 2 - mkCubePt p 0 2| ^ 2 = |z| ^ 2
      rw [hMk_2, hMk_2, sub_zero]
    rw [hc0, hc1, hc2, zero_add, zero_add] at hsq
    have hprod : (‖mkCubePt p z - mkCubePt p 0‖ - |z|) *
        (‖mkCubePt p z - mkCubePt p 0‖ + |z|) = 0 := by
      calc (‖mkCubePt p z - mkCubePt p 0‖ - |z|) * (‖mkCubePt p z - mkCubePt p 0‖ + |z|)
          = ‖mkCubePt p z - mkCubePt p 0‖ ^ 2 - |z| ^ 2 := by ring
        _ = 0 := by linarith [hsq]
    rcases mul_eq_zero.mp hprod with h1 | h2
    · linarith
    · linarith [norm_nonneg (mkCubePt p z - mkCubePt p 0), abs_nonneg z]
  have hCoord2_le_norm : ∀ x y : R3, |x 2 - y 2| ≤ ‖x - y‖ := by
    intro x y
    change |(x - y).ofLp 2| ≤ ‖x - y‖
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 2

  
  have hCB_step : ∀ {L M : ℕ} {owner : Fin M → Fin L} {firstIdx lastIdx : Fin L → Fin M},
      IsContigBlockIdx L M owner firstIdx lastIdx → ∀ hL : 0 < L, ∀ m : Fin M,
      let mp1 : Fin M := ⟨(m.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
      (m ≠ lastIdx (owner m) → owner mp1 = owner m) ∧
      (∀ k : Fin L, m = lastIdx k →
        mp1 = firstIdx ⟨(k.val + 1) % L, Nat.mod_lt _ hL⟩ ∧
        owner mp1 = ⟨(k.val + 1) % L, Nat.mod_lt _ hL⟩) := by
    intro L M owner firstIdx lastIdx hCB hL m mp1
    refine ⟨?_, ?_⟩
    · intro hne
      let k := owner m
      have hmk : (firstIdx k).val ≤ m.val ∧ m.val ≤ (lastIdx k).val :=
        ((hCB.2.1 k).2 m).mp rfl
      have hval_ne : m.val ≠ (lastIdx k).val := fun heq => hne (Fin.ext heq)
      have hlt_last : m.val < (lastIdx k).val := by omega
      have hlt_M : m.val + 1 < M := Nat.lt_of_le_of_lt hlt_last (lastIdx k).isLt
      have hmp1_val : mp1.val = m.val + 1 := Nat.mod_eq_of_lt hlt_M
      exact ((hCB.2.1 k).2 mp1).mpr ⟨by omega, by omega⟩
    · intro k hm
      let kp1 : Fin L := ⟨(k.val + 1) % L, Nat.mod_lt _ hL⟩
      have hown_first : owner (firstIdx kp1) = kp1 :=
        ((hCB.2.1 kp1).2 (firstIdx kp1)).mpr ⟨le_rfl, (hCB.2.1 kp1).1⟩
      by_cases hk1 : k.val + 1 < L
      · have hkp1_eq : kp1 = ⟨k.val + 1, hk1⟩ := Fin.ext (Nat.mod_eq_of_lt hk1)
        have hval : m.val + 1 = (firstIdx kp1).val := by
          rw [hm, hCB.2.2.2.1 k hk1, hkp1_eq]
        have hmp1_eq : mp1 = firstIdx kp1 := by
          apply Fin.ext
          change (m.val + 1) % M = (firstIdx kp1).val
          rw [hval]
          exact Nat.mod_eq_of_lt (firstIdx kp1).isLt
        exact ⟨hmp1_eq, hmp1_eq ▸ hown_first⟩
      · have hk_eq : k = ⟨L - 1, Nat.sub_lt hL Nat.zero_lt_one⟩ :=
          Fin.ext (by change k.val = L - 1; omega)
        have hkp1_eq : kp1 = ⟨0, hL⟩ := by
          apply Fin.ext
          change (k.val + 1) % L = 0
          rw [show k.val + 1 = L by omega, Nat.mod_self]
        have hm1_M : m.val + 1 = M := by
          rw [hm, hk_eq, hCB.2.2.2.2 hL]
        have hmp1_eq : mp1 = firstIdx kp1 := by
          apply Fin.ext
          change (m.val + 1) % M = (firstIdx kp1).val
          rw [hm1_M, Nat.mod_self, hkp1_eq, hCB.2.2.1 hL]
        exact ⟨hmp1_eq, hmp1_eq ▸ hown_first⟩

  have hEdgeSelf : ∀ a x : ℝ × ℝ, edgeCrossInt a a x = 0 := by
    intro a x
    unfold edgeCrossInt
    split_ifs <;> linarith

  have hCB_rep_jordan : ∀ (Q : List (ℝ × ℝ)) (M : ℕ)
      (owner : Fin M → Fin Q.length) (firstIdx lastIdx : Fin Q.length → Fin M),
      3 ≤ Q.length →
      IsContigBlockIdx Q.length M owner firstIdx lastIdx →
      let Q_rep := List.ofFn (fun m : Fin M => Q[(owner m).val]'(owner m).isLt)
      polyEdgeSet2D Q_rep = polyEdgeSet2D Q ∧
      (∀ x : ℝ × ℝ, wRay Q_rep x = wRay Q x) ∧
      jordanDisk2D Q_rep = jordanDisk2D Q := by
    intro Q M owner firstIdx lastIdx hQ3 hCB Q_rep
    have hQ_pos : 0 < Q.length := by omega
    let f_rep : Fin M → ℝ × ℝ := fun m => Q[(owner m).val]'(owner m).isLt
    have hLen_rep : Q_rep.length = M := List.length_ofFn
    have hGet_rep : ∀ (i : Fin Q_rep.length),
        let m : Fin M := ⟨i.val, hLen_rep ▸ i.isLt⟩
        let mp1 : Fin M := ⟨(m.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
        Q_rep[i.val]'i.isLt = Q[(owner m).val]'(owner m).isLt ∧
        Q_rep[(i.val + 1) % Q_rep.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          Q[(owner mp1).val]'(owner mp1).isLt := by
      intro i m mp1
      refine ⟨?_, ?_⟩
      · change (List.ofFn f_rep)[i.val]'i.isLt = f_rep m
        rw [List.getElem_ofFn]
      · change (List.ofFn f_rep)[(i.val + 1) % Q_rep.length]'_ = f_rep mp1
        rw [List.getElem_ofFn]
        congr 1
        apply Fin.ext
        change (m.val + 1) % Q_rep.length = (m.val + 1) % M
        rw [hLen_rep]
    have hEdge_eq : polyEdgeSet2D Q_rep = polyEdgeSet2D Q := by
      ext p
      constructor
      · intro hp
        rcases Set.mem_iUnion.mp hp with ⟨i, hi⟩
        let m : Fin M := ⟨i.val, hLen_rep ▸ i.isLt⟩
        obtain ⟨hg0, hg1⟩ := hGet_rep i
        rw [hg0, hg1] at hi
        by_cases hm : m = lastIdx (owner m)
        · have hstep := ((hCB_step hCB hQ_pos m).2 (owner m) hm).2
          rw [hstep] at hi
          exact Set.mem_iUnion.mpr ⟨owner m, hi⟩
        · have hsame := (hCB_step hCB hQ_pos m).1 hm
          rw [hsame, segment_same ℝ] at hi
          rw [Set.mem_singleton_iff.mp hi]
          exact Set.mem_iUnion.mpr ⟨owner m, left_mem_segment ℝ _ _⟩
      · intro hp
        rcases Set.mem_iUnion.mp hp with ⟨k, hk⟩
        let m : Fin M := lastIdx k
        let i : Fin Q_rep.length := ⟨m.val, hLen_rep.symm ▸ m.isLt⟩
        have hown_m : owner m = k :=
          ((hCB.2.1 k).2 m).mpr ⟨(hCB.2.1 k).1, le_rfl⟩
        have hstep := ((hCB_step hCB hQ_pos m).2 k rfl).2
        obtain ⟨hg0, hg1⟩ := hGet_rep i
        refine Set.mem_iUnion.mpr ⟨i, ?_⟩
        rw [hg0, hg1]
        change p ∈ segment ℝ (Q[(owner m).val]'(owner m).isLt)
          (Q[(owner ⟨(m.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩).val]'_)
        rw [hown_m, hstep]
        exact hk
    have hwRay_eq : ∀ x : ℝ × ℝ, wRay Q_rep x = wRay Q x := by
      intro x
      unfold wRay
      rw [← Fin.sum_univ_def, ← Fin.sum_univ_def]
      let g : Fin Q.length → Fin Q_rep.length := fun k =>
        ⟨(lastIdx k).val, hLen_rep.symm ▸ (lastIdx k).isLt⟩
      have hInj_g : Set.InjOn g ↑(Finset.univ : Finset (Fin Q.length)) := by
        intro k₁ _ k₂ _ heq
        have hlast_eq : lastIdx k₁ = lastIdx k₂ := Fin.ext (Fin.mk.inj heq)
        have h1 : owner (lastIdx k₁) = k₁ :=
          ((hCB.2.1 k₁).2 (lastIdx k₁)).mpr ⟨(hCB.2.1 k₁).1, le_rfl⟩
        have h2 : owner (lastIdx k₂) = k₂ :=
          ((hCB.2.1 k₂).2 (lastIdx k₂)).mpr ⟨(hCB.2.1 k₂).1, le_rfl⟩
        rw [← h1, hlast_eq, h2]
      have hZero_off : ∀ i ∈ (Finset.univ : Finset (Fin Q_rep.length)),
          i ∉ Finset.univ.image g →
          edgeCrossInt (Q_rep[i.val]'i.isLt)
            (Q_rep[(i.val + 1) % Q_rep.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) x = 0 := by
        intro i _ hnot
        let m : Fin M := ⟨i.val, hLen_rep ▸ i.isLt⟩
        have hm_ne : m ≠ lastIdx (owner m) := by
          intro hm_eq
          apply hnot
          refine Finset.mem_image.mpr ⟨owner m, Finset.mem_univ _, ?_⟩
          apply Fin.ext
          change (lastIdx (owner m)).val = i.val
          rw [← hm_eq]
        obtain ⟨hg0, hg1⟩ := hGet_rep i
        rw [hg0, hg1]
        have hsame := (hCB_step hCB hQ_pos m).1 hm_ne
        change edgeCrossInt (Q[(owner m).val]'(owner m).isLt)
          (Q[(owner ⟨(m.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩).val]'_) x = 0
        rw [hsame]
        exact hEdgeSelf _ x
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image g)) hZero_off,
        Finset.sum_image hInj_g]
      refine Finset.sum_congr rfl fun k _ => ?_
      let m : Fin M := lastIdx k
      have hown_m : owner m = k :=
        ((hCB.2.1 k).2 m).mpr ⟨(hCB.2.1 k).1, le_rfl⟩
      have hstep := ((hCB_step hCB hQ_pos m).2 k rfl).2
      obtain ⟨hg0, hg1⟩ := hGet_rep (g k)
      rw [hg0, hg1]
      change edgeCrossInt (Q[(owner m).val]'(owner m).isLt)
        (Q[(owner ⟨(m.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩).val]'_) x = _
      rw [hown_m, hstep]
    refine ⟨hEdge_eq, hwRay_eq, ?_⟩
    ext p
    simp only [jordanDisk2D, jordanInt2D, Set.mem_union, Set.mem_ofPred_eq, hEdge_eq, hwRay_eq]

  have hCB_cast : ∀ {L L' M : ℕ} {owner : Fin M → Fin L} {firstIdx lastIdx : Fin L → Fin M}
      (hEq : L = L'),
      IsContigBlockIdx L M owner firstIdx lastIdx →
      IsContigBlockIdx L' M (fun m => Fin.cast hEq (owner m))
        (fun k => firstIdx (Fin.cast hEq.symm k))
        (fun k => lastIdx (Fin.cast hEq.symm k)) := by
    intro L L' M owner firstIdx lastIdx hEq hCB
    subst hEq
    exact hCB

  
  rcases hRingSpec with ⟨hd_rim_pos, hh_touch_pos, hh_rim_pos, hM0_ge3,
    hC2_sep_rim, hh_rim_spec, hh_touch_spec, hSimp_W1, hLen_W1, hEdge_W1_C1, hW1_verts,
    hMono_ring, hBlock_ring, hFirst0_ring, hStep_ring, hLast_ring,
    hInj_Δring, hRing_k, hRing_iff, hBaseCurves⟩
  have hRingSpec_full : CollarTouchingRingSpec C₁ C₂ C₂_rim σ_side Φ₂₁ C₂_sub T₀
      d_rim h_touch h_rim M₀ idx_base first_ring last_ring u_base v_out Δ_ring W₁ :=
    ⟨hd_rim_pos, hh_touch_pos, hh_rim_pos, hM0_ge3, hC2_sep_rim, hh_rim_spec,
     hh_touch_spec, hSimp_W1, hLen_W1, hEdge_W1_C1, hW1_verts,
     hMono_ring, hBlock_ring, hFirst0_ring, hStep_ring, hLast_ring,
     hInj_Δring, hRing_k, hRing_iff, hBaseCurves⟩

  have hδ₀_pos : 0 < δ₀ := hδ₀_Ioo.1
  have hδ₀_lt_min : δ₀ < min (h_touch / 4) (h_rim / 4) := hδ₀_Ioo.2
  have hδ₀_lt_ht4 : δ₀ < h_touch / 4 := lt_of_lt_of_le hδ₀_lt_min (min_le_left _ _)
  have hδ₀_lt_hr4 : δ₀ < h_rim / 4 := lt_of_lt_of_le hδ₀_lt_min (min_le_right _ _)

  obtain ⟨hSimp_K0, hSimp_Γ0, hwRay_K0, hEdge_K0, hDisk_K0, hK0_sub_rim, _hK0_verts_M0⟩ :=
    hBaseCurves δ₀ hδ₀_Ioo
  have hLen_K0 : K₀.length = M₀ := List.length_ofFn
  have hLen_Γ0 : Γ₀.length = M₀ := List.length_ofFn
  have hLen_K0Γ0 : K₀.length = Γ₀.length := hLen_K0.trans hLen_Γ0.symm
  have hK0_ge3 : 3 ≤ K₀.length := hSimp_K0.1
  have hEdge_K0_sub_Bcol2 : polyEdgeSet2D K₀ ⊆ B_col2 := by
    intro q hq
    rw [hEdge_K0] at hq
    exact hq.1
  have hDisk_C2_sub_K0 : jordanDisk2D C₂ ⊆ jordanDisk2D K₀ := by
    rw [hDisk_K0]
    exact Set.subset_union_left

  
  have hEdgeCompNe : ∀ P : List (ℝ × ℝ), 3 ≤ P.length →
      IsCompact (polyEdgeSet2D P) ∧ (polyEdgeSet2D P).Nonempty := by
    intro P hP3
    have hP_pos : 0 < P.length := by omega
    refine ⟨?_, ?_⟩
    · have hEq : polyEdgeSet2D P =
          ⋃ i ∈ (Finset.univ : Finset (Fin P.length)),
            segment ℝ (P[i.val]'i.isLt)
              (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
        simp [polyEdgeSet2D]
      rw [hEq]
      refine (Finset.univ : Finset (Fin P.length)).finite_toSet.isCompact_biUnion fun i _ => ?_
      rw [segment_eq_image ℝ]
      exact isCompact_Icc.image
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const))
    · refine ⟨P[0]'hP_pos, Set.mem_iUnion.mpr ⟨⟨0, hP_pos⟩, ?_⟩⟩
      exact left_mem_segment ℝ _ _

  obtain ⟨hComp_eC2, hNe_eC2⟩ := hEdgeCompNe C₂ hSimp_C2.1
  obtain ⟨hComp_eK0, hNe_eK0⟩ := hEdgeCompNe K₀ hK0_ge3
  obtain ⟨⟨p_sep, q_sep⟩, ⟨hp_sep, hq_sep⟩, hMin_sep⟩ :=
    (hComp_eC2.prod hComp_eK0).exists_isMinOn (hNe_eC2.prod hNe_eK0) continuous_dist.continuousOn
  have hpq_sep_ne : p_sep ≠ q_sep := by
    intro heq
    have hq_in_K0 : p_sep ∈ polyEdgeSet2D K₀ := heq ▸ hq_sep
    rw [hEdge_K0] at hq_in_K0
    have hht : σ_side * (Φ₂₁ (mkCubePt p_sep 0)) 2 = δ₀ := hq_in_K0.2
    rw [hZero_C2 p_sep hp_sep, mul_zero] at hht
    linarith
  let d_sep : ℝ := dist p_sep q_sep
  have hd_sep_pos : 0 < d_sep := dist_pos.mpr hpq_sep_ne
  have hd_sep_spec : ∀ p ∈ polyEdgeSet2D C₂, ∀ q ∈ polyEdgeSet2D K₀, d_sep ≤ dist p q := by
    intro p hp q hq
    exact isMinOn_iff.mp hMin_sep (p, q) ⟨hp, hq⟩

  
  obtain ⟨ε_pos, B_pos, M_pos, owner_pos, first_pos, last_pos,
      Q_pos_h, G_pos_h, vDom_pos_h, vTgt_pos_h, ν_pos_h, hSpec_pos⟩ :=
    single_half_slab_wedge_cuts_and_velocities C₁ C₂ C₂_rim ε₀ σ_side Φ₂₁
      C₂_sub T₀ true tets_pos mainApex_pos edgeFan_pos
      d_rim h_touch h_rim M₀ idx_base first_ring last_ring u_base v_out Δ_ring W₁ δ₀
      hRim_sub hC2_sub_rim hε₀ hσ_side hInj_Φ21 hZero_C2
      hBaseTri hMesh_pos hRingSpec_full hδ₀_Ioo

  obtain ⟨ε_neg, B_neg, M_neg, owner_neg, first_neg, last_neg,
      Q_neg_h, G_neg_h, vDom_neg_h, vTgt_neg_h, ν_neg_h, hSpec_neg⟩ :=
    single_half_slab_wedge_cuts_and_velocities C₁ C₂ C₂_rim ε₀ σ_side Φ₂₁
      C₂_sub T₀ false tets_neg mainApex_neg edgeFan_neg
      d_rim h_touch h_rim M₀ idx_base first_ring last_ring u_base v_out Δ_ring W₁ δ₀
      hRim_sub hC2_sub_rim hε₀ hσ_side hInj_Φ21 hZero_C2
      hBaseTri hMesh_neg hRingSpec_full hδ₀_Ioo

  rcases hSpec_pos with ⟨hε_pos_Ioo, hε_pos_le5, hε_pos_top, hB_pos_pos,
    hMpos_ge_K0, hCB_pos, hCont_Gpos_h, hGpos_0c, hQuadSeam_pos,
    hSimp_pos, hCov_pos, hSub_pos, hSup_pos, hVel_pos⟩
  rcases hSpec_neg with ⟨hε_neg_Ioo, hε_neg_le5, hε_neg_top, hB_neg_pos,
    hMneg_ge_K0, hCB_neg, hCont_Gneg_h, hGneg_0c, hQuadSeam_neg,
    hSimp_neg, hCov_neg, hSub_neg, hSup_neg, hVel_neg⟩

  let Q_pos : ℝ → ℝ → Fin M_pos → ℝ × ℝ := Q_pos_h
  let G_pos : ℝ → ℝ → Fin M_pos → ℝ × ℝ := G_pos_h
  let vDom_pos : ℝ → Fin M_pos → ℝ × ℝ := vDom_pos_h
  let vTgt_pos : ℝ → Fin M_pos → ℝ × ℝ := vTgt_pos_h
  let ν_pos : ℝ → Fin K₀.length → ℝ := ν_pos_h

  let Q_neg : ℝ → ℝ → Fin M_neg → ℝ × ℝ := fun s c m => Q_neg_h (-s) c m
  let G_neg : ℝ → ℝ → Fin M_neg → ℝ × ℝ := fun s c m => G_neg_h (-s) c m
  let vDom_neg : ℝ → Fin M_neg → ℝ × ℝ := fun κ => vDom_neg_h (-κ)
  let vTgt_neg : ℝ → Fin M_neg → ℝ × ℝ := fun κ => vTgt_neg_h (-κ)
  let ν_neg : ℝ → Fin K₀.length → ℝ := fun κ => ν_neg_h (-κ)

  
  let mkMap : (ℝ × ℝ) × ℝ → R3 := fun pz => mkCubePt pz.1 pz.2
  have hCont_mkMap : Continuous mkMap := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [mkMap, mkCubePt, BraidClosure.mkR3]
    · exact continuous_fst.fst
    · exact continuous_fst.snd
    · exact continuous_snd
  have hWcol2_eq : W_col2 = mkMap '' (B_col2 ×ˢ Set.Icc (-ε₀) ε₀) := by
    ext x
    constructor
    · rintro ⟨hxB, hx2⟩
      exact ⟨((x 0, x 1), x 2), ⟨hxB, abs_le.mp hx2⟩, hMk_self x⟩
    · rintro ⟨⟨p, z⟩, ⟨hpB, hz⟩, rfl⟩
      exact hMem_Wcol2 p z hpB (abs_le.mpr hz)
  have hComp_Wcol2 : IsCompact W_col2 := by
    rw [hWcol2_eq]
    exact (hComp_Bcol2.prod isCompact_Icc).image hCont_mkMap

  let η_tol : ℝ := min (δ₀ / 4) (h_rim / 4)
  have hη_tol_pos : 0 < η_tol := lt_min (by linarith) (by linarith)
  obtain ⟨ρ_cut, hρ_cut_pos, hρ_cut_raw⟩ :=
    Metric.uniformContinuousOn_iff.mp
      (hComp_Wcol2.uniformContinuousOn_of_continuous hPA_Φ21.1)
      η_tol hη_tol_pos
  have hρ_cut_spec : ∀ y₁ ∈ W_col2, ∀ y₂ ∈ W_col2,
      ‖y₁ - y₂‖ < ρ_cut → ‖Φ₂₁ y₁ - Φ₂₁ y₂‖ < η_tol := by
    intro y₁ hy₁ y₂ hy₂ hlt
    rw [← dist_eq_norm] at hlt ⊢
    exact hρ_cut_raw y₁ hy₁ y₂ hy₂ hlt

  let ε_mesh : ℝ := min ε_pos ε_neg
  have hε_mesh_pos : 0 < ε_mesh := lt_min hε_pos_Ioo.1 hε_neg_Ioo.1
  let B_vel : ℝ := 1 + B_pos + B_neg +
    (∑ m : Fin M_pos, (‖vDom_pos 1 m‖ + ‖vDom_pos (-1) m‖)) +
    (∑ m : Fin M_neg, (‖vDom_neg 1 m‖ + ‖vDom_neg (-1) m‖))
  have hSum_vpos_nonneg : 0 ≤ ∑ m : Fin M_pos, (‖vDom_pos 1 m‖ + ‖vDom_pos (-1) m‖) :=
    Finset.sum_nonneg fun m _ => add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hSum_vneg_nonneg : 0 ≤ ∑ m : Fin M_neg, (‖vDom_neg 1 m‖ + ‖vDom_neg (-1) m‖) :=
    Finset.sum_nonneg fun m _ => add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hB_vel_pos : 0 < B_vel := by dsimp [B_vel]; linarith
  have hvDom_pos_le : ∀ (κ : ℝ), (κ = 1 ∨ κ = -1) → ∀ m : Fin M_pos,
      ‖vDom_pos κ m‖ ≤ B_vel := by
    intro κ hκ m
    have h1 : ‖vDom_pos κ m‖ ≤ ‖vDom_pos 1 m‖ + ‖vDom_pos (-1) m‖ := by
      rcases hκ with rfl | rfl <;> linarith [norm_nonneg (vDom_pos 1 m), norm_nonneg (vDom_pos (-1) m)]
    have h2 : ‖vDom_pos 1 m‖ + ‖vDom_pos (-1) m‖ ≤
        ∑ i : Fin M_pos, (‖vDom_pos 1 i‖ + ‖vDom_pos (-1) i‖) :=
      Finset.single_le_sum (f := fun i : Fin M_pos => ‖vDom_pos 1 i‖ + ‖vDom_pos (-1) i‖)
        (fun i _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ m)
    dsimp [B_vel]
    linarith
  have hvDom_neg_le : ∀ (κ : ℝ), (κ = 1 ∨ κ = -1) → ∀ m : Fin M_neg,
      ‖vDom_neg κ m‖ ≤ B_vel := by
    intro κ hκ m
    have h1 : ‖vDom_neg κ m‖ ≤ ‖vDom_neg 1 m‖ + ‖vDom_neg (-1) m‖ := by
      rcases hκ with rfl | rfl <;> linarith [norm_nonneg (vDom_neg 1 m), norm_nonneg (vDom_neg (-1) m)]
    have h2 : ‖vDom_neg 1 m‖ + ‖vDom_neg (-1) m‖ ≤
        ∑ i : Fin M_neg, (‖vDom_neg 1 i‖ + ‖vDom_neg (-1) i‖) :=
      Finset.single_le_sum (f := fun i : Fin M_neg => ‖vDom_neg 1 i‖ + ‖vDom_neg (-1) i‖)
        (fun i _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ m)
    dsimp [B_vel]
    linarith

  let ε_raw : ℝ := min (min ε_mesh (ρ_cut / 2)) (d_sep / (8 * B_vel))
  have hε_raw_pos : 0 < ε_raw :=
    lt_min (lt_min hε_mesh_pos (by linarith)) (div_pos hd_sep_pos (by linarith))
  have hε_raw_le_mesh : ε_raw ≤ ε_mesh := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε_raw_le_pos : ε_raw ≤ ε_pos := le_trans hε_raw_le_mesh (min_le_left _ _)
  have hε_raw_le_neg : ε_raw ≤ ε_neg := le_trans hε_raw_le_mesh (min_le_right _ _)
  have hε_raw_le_ρ2 : ε_raw ≤ ρ_cut / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hε_raw_le_sep : ε_raw ≤ d_sep / (8 * B_vel) := min_le_right _ _
  have hε_raw_Bvel_le : ε_raw * B_vel ≤ d_sep / 8 := by
    calc ε_raw * B_vel ≤ (d_sep / (8 * B_vel)) * B_vel :=
          mul_le_mul_of_nonneg_right hε_raw_le_sep (le_of_lt hB_vel_pos)
      _ = d_sep / 8 := by field_simp [ne_of_gt hB_vel_pos]
  have hε_raw_Ioo : ε_raw ∈ Set.Ioo (0 : ℝ) ε₀ :=
    ⟨hε_raw_pos, lt_of_le_of_lt hε_raw_le_pos hε_pos_Ioo.2⟩
  have hε_raw_le_δ5 : ε_raw ≤ δ₀ / 5 := le_trans hε_raw_le_pos hε_pos_le5
  have hMpos_ge3 : 3 ≤ M_pos := le_trans hK0_ge3 hMpos_ge_K0
  have hMneg_ge3 : 3 ≤ M_neg := le_trans hK0_ge3 hMneg_ge_K0

  have hc_in_pos : ∀ c ∈ Set.Icc (δ₀ - ε_raw) (δ₀ + ε_raw),
      c ∈ Set.Icc (δ₀ - ε_pos) (δ₀ + ε_pos) :=
    fun _ hc => ⟨by linarith [hc.1, hε_raw_le_pos], by linarith [hc.2, hε_raw_le_pos]⟩
  have hc_in_neg : ∀ c ∈ Set.Icc (δ₀ - ε_raw) (δ₀ + ε_raw),
      c ∈ Set.Icc (δ₀ - ε_neg) (δ₀ + ε_neg) :=
    fun _ hc => ⟨by linarith [hc.1, hε_raw_le_neg], by linarith [hc.2, hε_raw_le_neg]⟩
  have hc_in_ring : ∀ c ∈ Set.Icc (δ₀ - ε_raw) (δ₀ + ε_raw),
      c ∈ Set.Ioo (0 : ℝ) (min (h_touch / 4) (h_rim / 4)) := by
    intro c hc
    refine ⟨by linarith [hc.1, hε_raw_le_δ5, hδ₀_pos], ?_⟩
    exact lt_of_le_of_lt (by linarith [hc.2, hε_raw_le_pos]) hε_pos_top

  
  let Γ_raw : ℝ → ℝ → List (ℝ × ℝ) := fun s c =>
    if 0 ≤ s then List.ofFn (G_pos s c) else List.ofFn (G_neg s c)
  have hLift_Γraw : ∀ c ∈ Set.Icc (δ₀ - ε_raw) (δ₀ + ε_raw),
      ∀ s ∈ Set.Icc (-ε_raw) ε_raw,
      ∀ g ∈ polyEdgeSet2D (Γ_raw s c),
        ∃ q ∈ B_col2, Φ₂₁ (mkCubePt q s) = mkCubePt g (σ_side * c) := by
    intro c hc s hs g hg
    by_cases hs0 : 0 ≤ s
    · have hs_pos : s ∈ Set.Icc (0 : ℝ) ε_pos := ⟨hs0, le_trans hs.2 hε_raw_le_pos⟩
      have hΓ_eq : Γ_raw s c = List.ofFn (G_pos_h s c) := by
        dsimp [Γ_raw, G_pos]; simp only [hs0, ↓reduceIte]
      rw [hΓ_eq] at hg
      rcases Set.mem_iUnion.mp hg with ⟨i, hi⟩
      have hlen_p : (List.ofFn (G_pos_h s c)).length = M_pos := List.length_ofFn
      let m : Fin M_pos := ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hlen_p⟩
      let mp1 : Fin M_pos := ⟨(m.val + 1) % M_pos, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
      have hg0 : (List.ofFn (G_pos_h s c))[i.val]'i.isLt = G_pos_h s c m := List.getElem_ofFn _
      have hg1 : (List.ofFn (G_pos_h s c))[(i.val + 1) % (List.ofFn (G_pos_h s c)).length]'
          (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = G_pos_h s c mp1 := by
        rw [List.getElem_ofFn]
        congr 1
        apply Fin.ext
        change (m.val + 1) % (List.ofFn (G_pos_h s c)).length = (m.val + 1) % M_pos
        rw [hlen_p]
      rw [hg0, hg1, segment_eq_image ℝ] at hi
      rcases hi with ⟨α, hα, hg_eq⟩
      obtain ⟨hq_α, hΦ_α⟩ := (hQuadSeam_pos s hs_pos c (hc_in_pos c hc) m).2 α hα
      simp only [ite_true, one_mul] at hΦ_α
      refine ⟨_, hq_α, ?_⟩
      rw [← hg_eq]
      exact hΦ_α
    · have hs_lt0 : s < 0 := not_le.mp hs0
      have hns_neg : -s ∈ Set.Icc (0 : ℝ) ε_neg :=
        ⟨by linarith, by linarith [hs.1, hε_raw_le_neg]⟩
      have hΓ_eq : Γ_raw s c = List.ofFn (G_neg_h (-s) c) := by
        dsimp [Γ_raw, G_neg]; simp only [hs0, ↓reduceIte]
      rw [hΓ_eq] at hg
      rcases Set.mem_iUnion.mp hg with ⟨i, hi⟩
      have hlen_n : (List.ofFn (G_neg_h (-s) c)).length = M_neg := List.length_ofFn
      let m : Fin M_neg := ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hlen_n⟩
      let mp1 : Fin M_neg := ⟨(m.val + 1) % M_neg, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
      have hg0 : (List.ofFn (G_neg_h (-s) c))[i.val]'i.isLt = G_neg_h (-s) c m :=
        List.getElem_ofFn _
      have hg1 : (List.ofFn (G_neg_h (-s) c))[(i.val + 1) % (List.ofFn (G_neg_h (-s) c)).length]'
          (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = G_neg_h (-s) c mp1 := by
        rw [List.getElem_ofFn]
        congr 1
        apply Fin.ext
        change (m.val + 1) % (List.ofFn (G_neg_h (-s) c)).length = (m.val + 1) % M_neg
        rw [hlen_n]
      rw [hg0, hg1, segment_eq_image ℝ] at hi
      rcases hi with ⟨α, hα, hg_eq⟩
      obtain ⟨hq_α, hΦ_α⟩ := (hQuadSeam_neg (-s) hns_neg c (hc_in_neg c hc) m).2 α hα
      have hsgn_eq : (if false = true then (1 : ℝ) else -1) * (-s) = s := by norm_num
      rw [hsgn_eq] at hΦ_α
      refine ⟨_, hq_α, ?_⟩
      rw [← hg_eq]
      exact hΦ_α

  
  refine ⟨ε_raw, M_pos, owner_pos, first_pos, last_pos, Q_pos, G_pos,
    M_neg, owner_neg, first_neg, last_neg, Q_neg, G_neg,
    vDom_pos, vTgt_pos, ν_pos, vDom_neg, vTgt_neg, ν_neg,
    hε_raw_Ioo, hε_raw_le_δ5, hMpos_ge3, hMneg_ge3,
    ?_, ?_, ?_, ?_, ?_, ?_⟩

  
  · intro m
    refine (hCont_Gpos_h m).mono ?_
    rintro ⟨s, c⟩ ⟨hs, hc⟩
    exact ⟨⟨hs.1, le_trans hs.2 hε_raw_le_pos⟩, hc_in_pos c hc⟩

  
  · intro m
    have hCompEq : (fun p : ℝ × ℝ => G_neg p.1 p.2 m) =
        (fun q : ℝ × ℝ => G_neg_h q.1 q.2 m) ∘ (fun p : ℝ × ℝ => (-p.1, p.2)) := rfl
    rw [hCompEq]
    refine (hCont_Gneg_h m).comp (continuous_fst.neg.prodMk continuous_snd).continuousOn ?_
    rintro ⟨s, c⟩ ⟨hs, hc⟩
    exact ⟨⟨by linarith [hs.2], by linarith [hs.1, hε_raw_le_neg]⟩, hc_in_neg c hc⟩

  
  · intro m
    exact hGpos_0c δ₀ ⟨by linarith [hε_pos_Ioo.1], by linarith [hε_pos_Ioo.1]⟩ m

  
  · intro m
    dsimp [G_neg]
    rw [neg_zero]
    exact hGneg_0c δ₀ ⟨by linarith [hε_neg_Ioo.1], by linarith [hε_neg_Ioo.1]⟩ m

  
  · intro c hc Γ_c h0
    obtain ⟨_, hSimp_Γc, _, _, _, _, _⟩ := hBaseCurves c (hc_in_ring c hc)
    have hLen_Γc : Γ_c.length = M₀ := List.length_ofFn
    have hLen_K0Γc : K₀.length = Γ_c.length := hLen_K0.trans hLen_Γc.symm
    have hΓc_ge3 : 3 ≤ Γ_c.length := hSimp_Γc.1
    have hGp_c : ∀ m : Fin M_pos, G_pos 0 c m = Γ_c.getD (owner_pos m).val (0, 0) :=
      hGpos_0c c (hc_in_pos c hc)
    have hGn_c : ∀ m : Fin M_neg, G_neg 0 c m = Γ_c.getD (owner_neg m).val (0, 0) := by
      intro m
      dsimp [G_neg]
      rw [neg_zero]
      exact hGneg_0c c (hc_in_neg c hc) m
    let k0 : Fin K₀.length := ⟨0, h0⟩
    let k1 : Fin K₀.length := ⟨1 % K₀.length, Nat.mod_lt _ h0⟩
    have hown_lp0 : owner_pos (last_pos k0) = k0 :=
      ((hCB_pos.2.1 k0).2 (last_pos k0)).mpr ⟨(hCB_pos.2.1 k0).1, le_rfl⟩
    have hown_ln0 : owner_neg (last_neg k0) = k0 :=
      ((hCB_neg.2.1 k0).2 (last_neg k0)).mpr ⟨(hCB_neg.2.1 k0).1, le_rfl⟩
    have hown_fp1 : owner_pos (first_pos k1) = k1 :=
      ((hCB_pos.2.1 k1).2 (first_pos k1)).mpr ⟨le_rfl, (hCB_pos.2.1 k1).1⟩
    have hown_fn1 : owner_neg (first_neg k1) = k1 :=
      ((hCB_neg.2.1 k1).2 (first_neg k1)).mpr ⟨le_rfl, (hCB_neg.2.1 k1).1⟩
    have hEq_last0 : G_pos 0 c (last_pos k0) = G_neg 0 c (last_neg k0) := by
      rw [hGp_c (last_pos k0), hGn_c (last_neg k0), hown_lp0, hown_ln0]
    have hEq_first1 : G_pos 0 c (first_pos k1) = G_neg 0 c (first_neg k1) := by
      rw [hGp_c (first_pos k1), hGn_c (first_neg k1), hown_fp1, hown_fn1]
    let owner_pos_Γc : Fin M_pos → Fin Γ_c.length := fun m => Fin.cast hLen_K0Γc (owner_pos m)
    let owner_neg_Γc : Fin M_neg → Fin Γ_c.length := fun m => Fin.cast hLen_K0Γc (owner_neg m)
    have hList_pos : List.ofFn (G_pos 0 c) =
        List.ofFn (fun m : Fin M_pos => Γ_c[(owner_pos_Γc m).val]'(owner_pos_Γc m).isLt) := by
      congr 1
      funext m
      rw [hGp_c m]
      exact List.getD_eq_getElem Γ_c (0, 0) (owner_pos_Γc m).isLt
    have hList_neg : List.ofFn (G_neg 0 c) =
        List.ofFn (fun m : Fin M_neg => Γ_c[(owner_neg_Γc m).val]'(owner_neg_Γc m).isLt) := by
      congr 1
      funext m
      rw [hGn_c m]
      exact List.getD_eq_getElem Γ_c (0, 0) (owner_neg_Γc m).isLt
    obtain ⟨hEdge_p, hwRay_p, _⟩ := hCB_rep_jordan Γ_c M_pos owner_pos_Γc
      (fun k => first_pos (Fin.cast hLen_K0Γc.symm k))
      (fun k => last_pos (Fin.cast hLen_K0Γc.symm k))
      hΓc_ge3 (hCB_cast hLen_K0Γc hCB_pos)
    obtain ⟨hEdge_n, hwRay_n, _⟩ := hCB_rep_jordan Γ_c M_neg owner_neg_Γc
      (fun k => first_neg (Fin.cast hLen_K0Γc.symm k))
      (fun k => last_neg (Fin.cast hLen_K0Γc.symm k))
      hΓc_ge3 (hCB_cast hLen_K0Γc hCB_neg)
    rw [hList_pos, hList_neg]
    exact ⟨hEq_last0, hEq_first1, hSimp_Γc, hEdge_p, hwRay_p, hEdge_n, hwRay_n⟩

  
  · refine ⟨?_, ?_, ?_, ?_⟩
    
    · intro c hc s hs hs_ne
      by_cases hs0 : 0 ≤ s
      · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_ne)
        simp only [hs0, ↓reduceIte]
        exact (hSimp_pos s ⟨hs_pos, le_trans hs.2 hε_raw_le_pos⟩ c (hc_in_pos c hc)).2
      · have hs_neg : 0 < -s := by linarith [not_le.mp hs0]
        simp only [hs0, ↓reduceIte]
        exact (hSimp_neg (-s) ⟨hs_neg, by linarith [hs.1, hε_raw_le_neg]⟩ c (hc_in_neg c hc)).2

    
    · intro c hc s₁ hs₁ s₂ hs₂ hs_ne
      rw [Set.disjoint_left]
      intro g hg₁ hg₂
      obtain ⟨q₁, hq₁, hΦ₁⟩ := hLift_Γraw c hc s₁ hs₁ g hg₁
      obtain ⟨q₂, hq₂, hΦ₂⟩ := hLift_Γraw c hc s₂ hs₂ g hg₂
      have hy₁ : mkCubePt q₁ s₁ ∈ W_col2 :=
        hMem_Wcol2 q₁ s₁ hq₁ (le_trans (abs_le.mpr hs₁) (le_of_lt hε_raw_Ioo.2))
      have hy₂ : mkCubePt q₂ s₂ ∈ W_col2 :=
        hMem_Wcol2 q₂ s₂ hq₂ (le_trans (abs_le.mpr hs₂) (le_of_lt hε_raw_Ioo.2))
      have hEq_pt : mkCubePt q₁ s₁ = mkCubePt q₂ s₂ :=
        hInj_Φ21 hy₁ hy₂ (hΦ₁.trans hΦ₂.symm)
      have hs_eq : s₁ = s₂ := by
        calc s₁ = (mkCubePt q₁ s₁) 2 := rfl
          _ = (mkCubePt q₂ s₂) 2 := by rw [hEq_pt]
          _ = s₂ := rfl
      exact hs_ne hs_eq

    
    · intro c hc s hs q hq hht
      by_cases hs0 : 0 ≤ s
      · simp only [hs0, ↓reduceIte]
        have hs_pos : s ∈ Set.Icc (0 : ℝ) ε_pos := ⟨hs0, le_trans hs.2 hε_raw_le_pos⟩
        have hcov := (hCov_pos s hs_pos c (hc_in_pos c hc)).2 q hq
        simp only [ite_true, one_mul] at hcov
        exact hcov hht
      · simp only [hs0, ↓reduceIte]
        have hns_neg : -s ∈ Set.Icc (0 : ℝ) ε_neg :=
          ⟨by linarith [not_le.mp hs0], by linarith [hs.1, hε_raw_le_neg]⟩
        have hcov := (hCov_neg (-s) hns_neg c (hc_in_neg c hc)).2 q hq
        have hsgn_eq : (if false = true then (1 : ℝ) else -1) * (-s) = s := by norm_num
        rw [hsgn_eq] at hcov
        exact hcov hht

    
    · intro κ hκ ε₁ hε₁
      have hε₁_pos : 0 < ε₁ := hε₁.1
      have hε₁_le_raw : ε₁ ≤ ε_raw := hε₁.2
      have hneg_κ : -κ = 1 ∨ -κ = -1 := by
        rcases hκ with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (by ring)
      obtain ⟨hLin_pos_h, hPar_pos_h⟩ := hVel_pos κ hκ
      obtain ⟨hLin_neg_h, hPar_neg_h⟩ := hVel_neg (-κ) hneg_κ

      have hLin_pos : ∀ s ∈ Set.Icc (0 : ℝ) ε₁, ∀ m : Fin M_pos,
          K₀[(owner_pos m).val]'(owner_pos m).isLt + s • vDom_pos κ m =
            Q_pos s (δ₀ + κ * s) m ∧
          Γ₀.getD (owner_pos m).val (0, 0) + s • vTgt_pos κ m =
            G_pos s (δ₀ + κ * s) m :=
        fun s hs m => hLin_pos_h s ⟨hs.1, le_trans hs.2 (le_trans hε₁_le_raw hε_raw_le_pos)⟩ m

      have hLin_neg : ∀ s ∈ Set.Icc (-ε₁) 0, ∀ m : Fin M_neg,
          K₀[(owner_neg m).val]'(owner_neg m).isLt + (-s) • vDom_neg κ m =
            Q_neg s (δ₀ + κ * s) m ∧
          Γ₀.getD (owner_neg m).val (0, 0) + (-s) • vTgt_neg κ m =
            G_neg s (δ₀ + κ * s) m := by
        intro s hs m
        have hns : -s ∈ Set.Icc (0 : ℝ) ε_neg :=
          ⟨by linarith [hs.2], by linarith [hs.1, hε₁_le_raw, hε_raw_le_neg]⟩
        obtain ⟨hQ, hG⟩ := hLin_neg_h (-s) hns m
        have hc_eq : δ₀ + (-κ) * (-s) = δ₀ + κ * s := by ring
        rw [hc_eq] at hQ hG
        exact ⟨hQ, hG⟩

      refine ⟨?_, ?_, hLin_pos, hLin_neg, ?_⟩

      
      · refine ⟨hLen_K0Γ0, hK0_ge3, hMpos_ge_K0, hε₁_pos,
          hCB_pos.1, hCB_pos.2.1, hCB_pos.2.2.1, hCB_pos.2.2.2.1, hCB_pos.2.2.2.2,
          hPar_pos_h, ?_⟩
        intro s hs
        have hs_pos_Ioc : s ∈ Set.Ioc (0 : ℝ) ε_pos :=
          ⟨hs.1, le_trans hs.2 (le_trans hε₁_le_raw hε_raw_le_pos)⟩
        have hs_pos_Icc : s ∈ Set.Icc (0 : ℝ) ε_pos := ⟨le_of_lt hs.1, hs_pos_Ioc.2⟩
        let c : ℝ := δ₀ + κ * s
        have hc_pos : c ∈ Set.Icc (δ₀ - ε_pos) (δ₀ + ε_pos) := by
          dsimp [c]
          rcases hκ with rfl | rfl
          · exact ⟨by linarith [hs_pos_Icc.1], by linarith [hs_pos_Icc.2]⟩
          · exact ⟨by linarith [hs_pos_Icc.2], by linarith [hs_pos_Icc.1]⟩
        have hKs_eq : List.ofFn (fun m : Fin M_pos =>
            K₀[(owner_pos m).val]'(owner_pos m).isLt + s • vDom_pos κ m) =
            List.ofFn (Q_pos_h s c) := by
          congr 1; funext m; exact (hLin_pos s ⟨le_of_lt hs.1, hs.2⟩ m).1
        have hΓs_eq : List.ofFn (fun m : Fin M_pos =>
            Γ₀.getD (owner_pos m).val (0, 0) + s • vTgt_pos κ m) =
            List.ofFn (G_pos_h s c) := by
          congr 1; funext m; exact (hLin_pos s ⟨le_of_lt hs.1, hs.2⟩ m).2
        obtain ⟨hSimp_Ks, hSimp_Γs⟩ := hSimp_pos s hs_pos_Ioc c hc_pos
        have hwRay_Ks := (planar_collar_sublevel_jordan_disk C₂ C₂_rim K₀ M_pos
          owner_pos first_pos last_pos (Q_pos_h s c)
          hSimp_C2 hComp_C2 hOpen_rim hC2_sub_rim hComp_Bcol2 hSimp_K0 hwRay_K0
          hEdge_K0_sub_Bcol2 hDisk_C2_sub_K0 hK0_sub_rim hCB_pos hSimp_Ks
          (fun m => (hQuadSeam_pos s hs_pos_Icc c hc_pos m).1)).1
        refine ⟨?_, ?_, ?_⟩
        · rwa [hKs_eq]
        · rwa [hΓs_eq]
        · intro x _
          rw [hKs_eq]
          exact hwRay_Ks x

      
      · refine ⟨hLen_K0Γ0, hK0_ge3, hMneg_ge_K0, hε₁_pos,
          hCB_neg.1, hCB_neg.2.1, hCB_neg.2.2.1, hCB_neg.2.2.2.1, hCB_neg.2.2.2.2,
          hPar_neg_h, ?_⟩
        intro s hs
        have hs_neg_Ioc : s ∈ Set.Ioc (0 : ℝ) ε_neg :=
          ⟨hs.1, le_trans hs.2 (le_trans hε₁_le_raw hε_raw_le_neg)⟩
        have hs_neg_Icc : s ∈ Set.Icc (0 : ℝ) ε_neg := ⟨le_of_lt hs.1, hs_neg_Ioc.2⟩
        let c : ℝ := δ₀ + (-κ) * s
        have hc_neg : c ∈ Set.Icc (δ₀ - ε_neg) (δ₀ + ε_neg) := by
          dsimp [c]
          rcases hneg_κ with h1 | h1 <;> rw [h1]
          · exact ⟨by linarith [hs_neg_Icc.1], by linarith [hs_neg_Icc.2]⟩
          · exact ⟨by linarith [hs_neg_Icc.2], by linarith [hs_neg_Icc.1]⟩
        have hKs_eq : List.ofFn (fun m : Fin M_neg =>
            K₀[(owner_neg m).val]'(owner_neg m).isLt + s • vDom_neg κ m) =
            List.ofFn (Q_neg_h s c) := by
          congr 1; funext m; exact (hLin_neg_h s hs_neg_Icc m).1
        have hΓs_eq : List.ofFn (fun m : Fin M_neg =>
            Γ₀.getD (owner_neg m).val (0, 0) + s • vTgt_neg κ m) =
            List.ofFn (G_neg_h s c) := by
          congr 1; funext m; exact (hLin_neg_h s hs_neg_Icc m).2
        obtain ⟨hSimp_Ks, hSimp_Γs⟩ := hSimp_neg s hs_neg_Ioc c hc_neg
        have hwRay_Ks := (planar_collar_sublevel_jordan_disk C₂ C₂_rim K₀ M_neg
          owner_neg first_neg last_neg (Q_neg_h s c)
          hSimp_C2 hComp_C2 hOpen_rim hC2_sub_rim hComp_Bcol2 hSimp_K0 hwRay_K0
          hEdge_K0_sub_Bcol2 hDisk_C2_sub_K0 hK0_sub_rim hCB_neg hSimp_Ks
          (fun m => (hQuadSeam_neg s hs_neg_Icc c hc_neg m).1)).1
        refine ⟨?_, ?_, ?_⟩
        · rwa [hKs_eq]
        · rwa [hΓs_eq]
        · intro x _
          rw [hKs_eq]
          exact hwRay_Ks x

      
      · intro ε hε K_slice
        have hε_pos : 0 < ε := hε.1
        have hε_le_raw : ε ≤ ε_raw := le_trans hε.2 hε₁_le_raw

        
        have hBdry_C2 : ∀ p ∈ jordanDisk2D C₂, ∀ z ∈ Set.Icc (-1 : ℝ) 1,
            p ∈ polyEdgeSet2D C₂ →
            collarCutHeight Φ₂₁ σ_side κ ε (mkCubePt p z) < δ₀ := by
          intro p _ z hz hp_edge
          let s : ℝ := ε * z
          have hs_abs : |s| ≤ ε_raw := by
            dsimp [s]
            rw [abs_mul, abs_of_pos hε_pos]
            have hz_abs : |z| ≤ 1 := abs_le.mpr hz
            nlinarith [abs_nonneg z]
          have hp_B : p ∈ B_col2 :=
            ⟨Or.inr (hC2_sub_rim (Or.inl hp_edge)), fun hInt => hInt.1 hp_edge⟩
          have hy1 : mkCubePt p s ∈ W_col2 :=
            hMem_Wcol2 p s hp_B (le_trans hs_abs (le_of_lt hε_raw_Ioo.2))
          have hy0 : mkCubePt p 0 ∈ W_col2 :=
            hMem_Wcol2 p 0 hp_B (by rw [abs_zero]; exact le_of_lt hε₀)
          have hnorm_lt : ‖mkCubePt p s - mkCubePt p 0‖ < ρ_cut := by
            rw [hMk_z_norm]
            linarith [hs_abs, hε_raw_le_ρ2, hρ_cut_pos]
          have hΦ_diff : |(Φ₂₁ (mkCubePt p s)) 2 - (Φ₂₁ (mkCubePt p 0)) 2| < η_tol :=
            lt_of_le_of_lt (hCoord2_le_norm _ _) (hρ_cut_spec _ hy1 _ hy0 hnorm_lt)
          rw [hZero_C2 p hp_edge, sub_zero] at hΦ_diff
          have hΦ_lt : |(Φ₂₁ (mkCubePt p s)) 2| < δ₀ / 4 :=
            lt_of_lt_of_le hΦ_diff (min_le_left _ _)
          have hσ_val : σ_side * (Φ₂₁ (mkCubePt p s)) 2 < δ₀ / 4 := by
            rcases hσ_side with rfl | rfl
            · linarith [(abs_lt.mp hΦ_lt).2]
            · linarith [(abs_lt.mp hΦ_lt).1]
          have hκ_abs : |κ * s| ≤ δ₀ / 5 := by
            rcases hκ with rfl | rfl <;> simpa using le_trans hs_abs hε_raw_le_δ5
          have hscale_p : scaleZ3 ε (mkCubePt p z) = mkCubePt p s := (hMk_scale ε (mkCubePt p z)).symm
          unfold collarCutHeight
          rw [hscale_p, hMk_2]
          have hks : κ * ε * z = κ * s := by dsimp [s]; ring
          rw [hks]
          linarith [(abs_le.mp hκ_abs).1]

        
        have hRim_gt : ∀ q ∈ B_col2, ∀ z ∈ Set.Icc (-1 : ℝ) 1,
            (∃ r ∈ (jordanInt2D C₂_rim)ᶜ, ‖mkCubePt q 0 - mkCubePt r 0‖ ≤ d_rim) →
            δ₀ < collarCutHeight Φ₂₁ σ_side κ ε (mkCubePt q z) := by
          intro q hq z hz hnear
          let s : ℝ := ε * z
          have hs_abs : |s| ≤ ε_raw := by
            dsimp [s]
            rw [abs_mul, abs_of_pos hε_pos]
            have hz_abs : |z| ≤ 1 := abs_le.mpr hz
            nlinarith [abs_nonneg z]
          have h0_ge : h_rim ≤ σ_side * (Φ₂₁ (mkCubePt q 0)) 2 := hh_rim_spec q hq hnear
          have hy1 : mkCubePt q s ∈ W_col2 :=
            hMem_Wcol2 q s hq (le_trans hs_abs (le_of_lt hε_raw_Ioo.2))
          have hy0 : mkCubePt q 0 ∈ W_col2 :=
            hMem_Wcol2 q 0 hq (by rw [abs_zero]; exact le_of_lt hε₀)
          have hnorm_lt : ‖mkCubePt q s - mkCubePt q 0‖ < ρ_cut := by
            rw [hMk_z_norm]
            linarith [hs_abs, hε_raw_le_ρ2, hρ_cut_pos]
          have hΦ_diff : |(Φ₂₁ (mkCubePt q s)) 2 - (Φ₂₁ (mkCubePt q 0)) 2| < η_tol :=
            lt_of_le_of_lt (hCoord2_le_norm _ _) (hρ_cut_spec _ hy1 _ hy0 hnorm_lt)
          have hΦ_hr : |(Φ₂₁ (mkCubePt q s)) 2 - (Φ₂₁ (mkCubePt q 0)) 2| < h_rim / 4 :=
            lt_of_lt_of_le hΦ_diff (min_le_right _ _)
          have hσ_diff : |σ_side * (Φ₂₁ (mkCubePt q s)) 2 - σ_side * (Φ₂₁ (mkCubePt q 0)) 2| <
              h_rim / 4 := by
            rcases hσ_side with rfl | rfl
            · simpa only [one_mul] using hΦ_hr
            · have heq : (-1 : ℝ) * (Φ₂₁ (mkCubePt q s)) 2 - (-1 : ℝ) * (Φ₂₁ (mkCubePt q 0)) 2 =
                  -((Φ₂₁ (mkCubePt q s)) 2 - (Φ₂₁ (mkCubePt q 0)) 2) := by ring
              rw [heq, abs_neg]
              exact hΦ_hr
          have hκ_abs : |κ * s| ≤ δ₀ / 5 := by
            rcases hκ with rfl | rfl <;> simpa using le_trans hs_abs hε_raw_le_δ5
          have hscale_q : scaleZ3 ε (mkCubePt q z) = mkCubePt q s := (hMk_scale ε (mkCubePt q z)).symm
          unfold collarCutHeight
          rw [hscale_q, hMk_2]
          have hks : κ * ε * z = κ * s := by dsimp [s]; ring
          rw [hks]
          linarith [(abs_lt.mp hσ_diff).1, h0_ge, hδ₀_lt_hr4, (abs_le.mp hκ_abs).2]

        
        have hClosure_cut :
            {x : R3 | x ∈ closedCube3 1 ∧ (x 0, x 1) ∈ B_col2 ∧
              collarCutHeight Φ₂₁ σ_side κ ε x = δ₀} ⊆
            closure {x : R3 | x ∈ closedCube3 1 ∧ (x 0, x 1) ∈ B_col2 ∧
              δ₀ < collarCutHeight Φ₂₁ σ_side κ ε x} := by
          rintro x ⟨hx_cube, hx_B, hx_eq⟩
          let q : ℝ × ℝ := (x 0, x 1)
          let s : ℝ := ε * (x 2)
          let c : ℝ := δ₀ + κ * s
          have hx2_abs : |x 2| ≤ 1 := hx_cube 2
          have hs_abs : |s| ≤ ε_raw := by
            dsimp [s]
            rw [abs_mul, abs_of_pos hε_pos]
            nlinarith [abs_nonneg (x 2)]
          have hs_Icc : s ∈ Set.Icc (-ε_raw) ε_raw := abs_le.mp hs_abs
          have hc_Icc : c ∈ Set.Icc (δ₀ - ε_raw) (δ₀ + ε_raw) := by
            dsimp [c]
            rcases hκ with rfl | rfl
            · exact ⟨by linarith [hs_Icc.1], by linarith [hs_Icc.2]⟩
            · exact ⟨by linarith [hs_Icc.2], by linarith [hs_Icc.1]⟩
          have hht_c : σ_side * (Φ₂₁ (mkCubePt q s)) 2 = c := by
            have hsc : scaleZ3 ε x = mkCubePt q s := (hMk_scale ε x).symm
            unfold collarCutHeight at hx_eq
            rw [hsc] at hx_eq
            dsimp [c, s] at hx_eq ⊢
            linarith
          have hWitness : ∃ p_v ∈ B_col2,
              h_touch ≤ σ_side * (Φ₂₁ (mkCubePt p_v 0)) 2 ∧
              ∀ lam ∈ Set.Icc (0 : ℝ) 1,
                let y_lam := (1 - lam) • mkCubePt q s + lam • mkCubePt p_v 0
                (y_lam 0, y_lam 1) ∈ B_col2 ∧
                σ_side * (Φ₂₁ y_lam) 2 =
                  (1 - lam) * c + lam * (σ_side * (Φ₂₁ (mkCubePt p_v 0)) 2) := by
            by_cases hs0 : 0 ≤ s
            · have hs_pos : s ∈ Set.Icc (0 : ℝ) ε_pos := ⟨hs0, le_trans hs_Icc.2 hε_raw_le_pos⟩
              have hsup := hSup_pos s hs_pos c (hc_in_pos c hc_Icc) q hx_B
              simp only [ite_true, one_mul] at hsup
              exact hsup hht_c
            · have hns_neg : -s ∈ Set.Icc (0 : ℝ) ε_neg :=
                ⟨by linarith [not_le.mp hs0], by linarith [hs_Icc.1, hε_raw_le_neg]⟩
              have hsup := hSup_neg (-s) hns_neg c (hc_in_neg c hc_Icc) q hx_B
              have hsgn_eq : (if false = true then (1 : ℝ) else -1) * (-s) = s := by norm_num
              rw [hsgn_eq] at hsup
              exact hsup hht_c
          obtain ⟨p_v, hp_v_B, hhv_ge, hseg_lam⟩ := hWitness
          let V₀ : R3 := mkCubePt p_v 0
          have hV₀_cube : V₀ ∈ closedCube3 1 := by
            obtain ⟨hp1, hp2⟩ := hRim_sub hp_v_B.1
            intro i
            fin_cases i
            · change |p_v.1| ≤ 1; exact le_of_lt hp1
            · change |p_v.2| ≤ 1; exact le_of_lt hp2
            · change |(0 : ℝ)| ≤ 1; norm_num
          rw [Metric.mem_closure_iff]
          intro r hr
          have hden_pos : 0 < 2 * (‖V₀ - x‖ + 1) := by linarith [norm_nonneg (V₀ - x)]
          let lam : ℝ := min (1 / 2) (r / (2 * (‖V₀ - x‖ + 1)))
          have hlam_pos : 0 < lam := lt_min (by norm_num) (div_pos hr hden_pos)
          have hlam_le1 : lam ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
          have hlam_Icc : lam ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hlam_pos, hlam_le1⟩
          have h1lam_nonneg : 0 ≤ 1 - lam := by linarith
          let x_lam : R3 := (1 - lam) • x + lam • V₀
          let y_lam : R3 := (1 - lam) • mkCubePt q s + lam • V₀
          have hScale_xlam : scaleZ3 ε x_lam = y_lam := by
            ext i
            (fin_cases i <;> simp [x_lam, y_lam, V₀, q, s, scaleZ3, mkCubePt, BraidClosure.mkR3]); ring
          have hxy_01 : (x_lam 0, x_lam 1) = (y_lam 0, y_lam 1) := by
            ext <;> simp [x_lam, y_lam, V₀, q, mkCubePt, BraidClosure.mkR3]
          obtain ⟨hy_B, hy_ht⟩ := hseg_lam lam hlam_Icc
          refine ⟨x_lam, ⟨?_, ?_, ?_⟩, ?_⟩
          · intro i
            change |(1 - lam) * x i + lam * V₀ i| ≤ 1
            have htri := abs_add_le ((1 - lam) * x i) (lam * V₀ i)
            rw [abs_mul, abs_mul, abs_of_nonneg h1lam_nonneg, abs_of_pos hlam_pos] at htri
            have hxi := hx_cube i
            have hvi := hV₀_cube i
            calc |(1 - lam) * x i + lam * V₀ i|
                ≤ (1 - lam) * |x i| + lam * |V₀ i| := htri
              _ ≤ (1 - lam) * 1 + lam * 1 :=
                  add_le_add (mul_le_mul_of_nonneg_left hxi h1lam_nonneg)
                    (mul_le_mul_of_nonneg_left hvi (le_of_lt hlam_pos))
              _ = 1 := by ring
          · rw [hxy_01]
            exact hy_B
          · unfold collarCutHeight
            rw [hScale_xlam, hy_ht]
            have hx2_lam : x_lam 2 = (1 - lam) * (x 2) := by
              change (1 - lam) * x 2 + lam * V₀ 2 = (1 - lam) * (x 2)
              change (1 - lam) * x 2 + lam * 0 = (1 - lam) * (x 2)
              ring
            rw [hx2_lam]
            have hlin_eq : (1 - lam) * c + lam * (σ_side * (Φ₂₁ V₀) 2) -
                κ * ε * ((1 - lam) * x 2) =
                (1 - lam) * δ₀ + lam * (σ_side * (Φ₂₁ V₀) 2) := by
              dsimp [c, s]
              ring
            rw [hlin_eq]
            have hhv_gt4 : 4 * δ₀ < σ_side * (Φ₂₁ V₀) 2 := by linarith [hhv_ge, hδ₀_lt_ht4]
            nlinarith
          · have hdiff_eq : x - x_lam = -(lam • (V₀ - x)) := by
              dsimp [x_lam]
              rw [sub_smul, one_smul, smul_sub]
              abel
            rw [dist_eq_norm, hdiff_eq, norm_neg, norm_smul,
              Real.norm_of_nonneg (le_of_lt hlam_pos)]
            have hlam_le_r : lam ≤ r / (2 * (‖V₀ - x‖ + 1)) := min_le_right _ _
            calc lam * ‖V₀ - x‖
                ≤ (r / (2 * (‖V₀ - x‖ + 1))) * ‖V₀ - x‖ :=
                  mul_le_mul_of_nonneg_right hlam_le_r (norm_nonneg _)
              _ < (r / (2 * (‖V₀ - x‖ + 1))) * (2 * (‖V₀ - x‖ + 1)) :=
                  mul_lt_mul_of_pos_left (by linarith [norm_nonneg (V₀ - x)]) (div_pos hr hden_pos)
              _ = r := div_mul_cancel₀ r (ne_of_gt hden_pos)

        refine ⟨hBdry_C2, hRim_gt, ?_, hClosure_cut, ?_, ?_⟩

        
        · intro z hz
          
          let f_z : ℝ × ℝ → ℝ := fun q => collarCutHeight Φ₂₁ σ_side κ ε (mkCubePt q z)
          have hεz_abs : |ε * z| ≤ ε_raw := by
            rw [abs_mul, abs_of_pos hε_pos]
            have hz_abs : |z| ≤ 1 := abs_le.mpr hz
            nlinarith [abs_nonneg z]
          have hCont_fz : ContinuousOn f_z B_col2 := by
            have hCont_mkz : Continuous (fun q : ℝ × ℝ => mkCubePt q (ε * z)) := by
              refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
              fin_cases i <;> dsimp [mkCubePt, BraidClosure.mkR3]
              · exact continuous_fst
              · exact continuous_snd
              · exact continuous_const
            have hMaps_mkz : Set.MapsTo (fun q : ℝ × ℝ => mkCubePt q (ε * z)) B_col2 W_col2 :=
              fun q hq => hMem_Wcol2 q (ε * z) hq (le_trans hεz_abs (le_of_lt hε_raw_Ioo.2))
            have hCont_Φz : ContinuousOn (fun q : ℝ × ℝ => Φ₂₁ (mkCubePt q (ε * z))) B_col2 :=
              hPA_Φ21.1.comp hCont_mkz.continuousOn hMaps_mkz
            have hCont_coord2 : Continuous (fun y : R3 => y 2) :=
              PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2
            have hCont_ht : ContinuousOn
                (fun q : ℝ × ℝ => σ_side * (Φ₂₁ (mkCubePt q (ε * z))) 2 - κ * ε * z) B_col2 :=
              (continuousOn_const.mul (hCont_coord2.comp_continuousOn hCont_Φz)).sub
                continuousOn_const
            refine hCont_ht.congr fun q _ => ?_
            dsimp [f_z, collarCutHeight]
            rw [← hMk_scale ε (mkCubePt q z), hMk_0, hMk_1, hMk_2]
          have hRim_fz : ∀ q ∈ polyEdgeSet2D C₂_rim, δ₀ < f_z q := by
            intro q hq_rim
            have hq_not_int_rim : q ∉ jordanInt2D C₂_rim := fun hInt => hInt.1 hq_rim
            have hq_not_int_C2 : q ∉ jordanInt2D C₂ :=
              fun hInt2 => hq_not_int_rim (hC2_sub_rim (Or.inr hInt2))
            have hq_B : q ∈ B_col2 := ⟨Or.inl hq_rim, hq_not_int_C2⟩
            refine hRim_gt q hq_B z hz ⟨q, hq_not_int_rim, ?_⟩
            rw [sub_self, norm_zero]
            exact le_of_lt hd_rim_pos
          have hC2_fz : ∀ p ∈ polyEdgeSet2D C₂, f_z p < δ₀ :=
            fun p hp => hBdry_C2 p (Or.inl hp) z hz hp

          by_cases hz_zero : z = 0
          · 
            subst hz_zero
            have hKs0 : K_slice 0 =
                List.ofFn (fun m : Fin M_pos => K₀[(owner_pos m).val]'(owner_pos m).isLt) := by
              dsimp [K_slice]
              simp only [le_refl, ↓reduceIte, mul_zero, zero_smul, add_zero]
            obtain ⟨hEdge_rep, _, hDisk_rep⟩ :=
              hCB_rep_jordan K₀ M_pos owner_pos first_pos last_pos hK0_ge3 hCB_pos
            have hfz0 : ∀ q : ℝ × ℝ,
                collarCutHeight Φ₂₁ σ_side κ ε (mkCubePt q 0) =
                  σ_side * (Φ₂₁ (mkCubePt q 0)) 2 := by
              intro q
              unfold collarCutHeight
              rw [← hMk_scale ε (mkCubePt q 0), hMk_0, hMk_1, hMk_2, mul_zero, mul_zero, sub_zero]
            rw [hKs0, hDisk_rep, hEdge_rep, hDisk_K0, hEdge_K0]
            simp only [hfz0]
            exact ⟨rfl, rfl⟩
          · by_cases hz0 : 0 ≤ z
            · 
              have hz_pos : 0 < z := lt_of_le_of_ne hz0 (Ne.symm hz_zero)
              let τ : ℝ := ε * z
              let c : ℝ := δ₀ + κ * τ
              have hτ_pos : 0 < τ := mul_pos hε_pos hz_pos
              have hτ_le_raw : τ ≤ ε_raw := by
                have habs : |τ| ≤ ε_raw := hεz_abs
                rwa [abs_of_pos hτ_pos] at habs
              have hτ_Ioc : τ ∈ Set.Ioc (0 : ℝ) ε_pos :=
                ⟨hτ_pos, le_trans hτ_le_raw hε_raw_le_pos⟩
              have hτ_Icc : τ ∈ Set.Icc (0 : ℝ) ε_pos := ⟨le_of_lt hτ_pos, hτ_Ioc.2⟩
              have hc_pos : c ∈ Set.Icc (δ₀ - ε_pos) (δ₀ + ε_pos) := by
                dsimp [c]
                rcases hκ with rfl | rfl
                · exact ⟨by linarith [hτ_Icc.1], by linarith [hτ_Icc.2]⟩
                · exact ⟨by linarith [hτ_Icc.2], by linarith [hτ_Icc.1]⟩
              have hKs_eq : K_slice z = List.ofFn (Q_pos_h τ c) := by
                dsimp [K_slice]
                simp only [hz0, ↓reduceIte]
                congr 1; funext m
                exact (hLin_pos τ ⟨le_of_lt hτ_pos, by dsimp [τ]; nlinarith [hz.2, hε.2]⟩ m).1
              have hfz_iff_eq : ∀ q : ℝ × ℝ,
                  f_z q = δ₀ ↔ σ_side * (Φ₂₁ (mkCubePt q τ)) 2 = c := by
                intro q
                dsimp [f_z, collarCutHeight, c, τ]
                rw [← hMk_scale ε (mkCubePt q z), hMk_0, hMk_1, hMk_2]
                constructor <;> intro h <;> linarith
              have hfz_iff_lt : ∀ q : ℝ × ℝ,
                  f_z q < δ₀ ↔ σ_side * (Φ₂₁ (mkCubePt q τ)) 2 < c := by
                intro q
                dsimp [f_z, collarCutHeight, c, τ]
                rw [← hMk_scale ε (mkCubePt q z), hMk_0, hMk_1, hMk_2]
                constructor <;> intro h <;> linarith
              have hEdge_Ks : polyEdgeSet2D (List.ofFn (Q_pos_h τ c)) =
                  {q ∈ B_col2 | f_z q = δ₀} := by
                have heq := (hCov_pos τ hτ_Icc c hc_pos).1
                simp only [ite_true, one_mul] at heq
                rw [heq]
                ext q
                simp only [Set.mem_sep_iff, hfz_iff_eq]
                exact Iff.rfl
              have hDist_vert : ∀ m : Fin M_pos,
                  dist (Q_pos_h τ c m) (K₀[(owner_pos m).val]'(owner_pos m).isLt) ≤ d_sep / 4 := by
                intro m
                dsimp [c]
                rw [← (hLin_pos_h τ hτ_Icc m).1]
                rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt hτ_pos)]
                calc τ * ‖vDom_pos κ m‖
                    ≤ ε_raw * B_vel := mul_le_mul hτ_le_raw (hvDom_pos_le κ hκ m)
                        (norm_nonneg _) (le_of_lt hε_raw_pos)
                  _ ≤ d_sep / 8 := hε_raw_Bvel_le
                  _ ≤ d_sep / 4 := by linarith [hd_sep_pos]
              have hNear_sub : ∀ q ∈ B_col2, f_z q < δ₀ →
                  ∃ u₀ ∈ polyEdgeSet2D C₂, ∃ q_near ∈ B_col2,
                    dist q_near u₀ ≤ d_sep / 4 ∧
                    ∀ θ ∈ Set.Icc (0 : ℝ) 1,
                      let q_θ := (1 - θ) • q + θ • q_near
                      q_θ ∈ B_col2 ∧ f_z q_θ < δ₀ := by
                intro q hq hflt
                have hht_lt : σ_side * (Φ₂₁ (mkCubePt q ((if true = true then (1 : ℝ) else -1) * τ))) 2 < c := by
                  simp only [ite_true, one_mul]
                  exact (hfz_iff_lt q).mp hflt
                obtain ⟨u₀, hu₀, q_near, hqn_B, hdist_u0, hseg⟩ :=
                  hSub_pos τ hτ_Icc c hc_pos q hq hht_lt
                refine ⟨u₀, hu₀, q_near, hqn_B, ?_, ?_⟩
                · have hBp_le : B_pos ≤ B_vel := by
                    dsimp [B_vel]
                    linarith [hB_neg_pos, hSum_vpos_nonneg, hSum_vneg_nonneg]
                  calc dist q_near u₀ ≤ B_pos * τ := hdist_u0
                    _ ≤ B_vel * ε_raw := mul_le_mul hBp_le hτ_le_raw
                        (le_of_lt hτ_pos) (le_of_lt hB_vel_pos)
                    _ = ε_raw * B_vel := mul_comm _ _
                    _ ≤ d_sep / 8 := hε_raw_Bvel_le
                    _ ≤ d_sep / 4 := by linarith [hd_sep_pos]
                · intro θ hθ
                  obtain ⟨hqθ_B, hqθ_lt⟩ := hseg θ hθ
                  simp only [ite_true, one_mul] at hqθ_lt
                  exact ⟨hqθ_B, (hfz_iff_lt _).mpr hqθ_lt⟩
              have hDisk_Ks := (planar_collar_sublevel_jordan_disk C₂ C₂_rim K₀ M_pos
                owner_pos first_pos last_pos (Q_pos_h τ c)
                hSimp_C2 hComp_C2 hOpen_rim hC2_sub_rim hComp_Bcol2 hSimp_K0 hwRay_K0
                hEdge_K0_sub_Bcol2 hDisk_C2_sub_K0 hK0_sub_rim hCB_pos
                (hSimp_pos τ hτ_Ioc c hc_pos).1
                (fun m => (hQuadSeam_pos τ hτ_Icc c hc_pos m).1)).2
                f_z δ₀ d_sep hd_sep_pos hCont_fz hEdge_Ks hC2_fz hRim_fz
                hd_sep_spec hDist_vert hNear_sub
              rw [hKs_eq]
              exact ⟨hDisk_Ks, hEdge_Ks⟩
            · 
              have hz_neg : z < 0 := not_le.mp hz0
              let τ : ℝ := -ε * z
              let c : ℝ := δ₀ + (-κ) * τ
              have hτ_eq : τ = -(ε * z) := by dsimp [τ]; ring
              have hτ_pos : 0 < τ := by rw [hτ_eq]; exact neg_pos.mpr (mul_neg_of_pos_of_neg hε_pos hz_neg)
              have hτ_le_raw : τ ≤ ε_raw := by
                have habs : |ε * z| ≤ ε_raw := hεz_abs
                rw [← abs_neg, ← hτ_eq, abs_of_pos hτ_pos] at habs
                exact habs
              have hτ_Ioc : τ ∈ Set.Ioc (0 : ℝ) ε_neg :=
                ⟨hτ_pos, le_trans hτ_le_raw hε_raw_le_neg⟩
              have hτ_Icc : τ ∈ Set.Icc (0 : ℝ) ε_neg := ⟨le_of_lt hτ_pos, hτ_Ioc.2⟩
              have hc_neg : c ∈ Set.Icc (δ₀ - ε_neg) (δ₀ + ε_neg) := by
                dsimp [c]
                rcases hneg_κ with h1 | h1 <;> rw [h1]
                · exact ⟨by linarith [hτ_Icc.1], by linarith [hτ_Icc.2]⟩
                · exact ⟨by linarith [hτ_Icc.2], by linarith [hτ_Icc.1]⟩
              have hKs_eq : K_slice z = List.ofFn (Q_neg_h τ c) := by
                dsimp [K_slice]
                simp only [hz0, ↓reduceIte]
                congr 1; funext m
                exact (hLin_neg_h τ hτ_Icc m).1
              have hsgn_τ : (if false = true then (1 : ℝ) else -1) * τ = ε * z := by
                dsimp [τ]; norm_num
              have hfz_iff_eq : ∀ q : ℝ × ℝ,
                  f_z q = δ₀ ↔ σ_side * (Φ₂₁ (mkCubePt q (ε * z))) 2 = c := by
                intro q
                dsimp [f_z, collarCutHeight, c, τ]
                rw [← hMk_scale ε (mkCubePt q z), hMk_0, hMk_1, hMk_2]
                constructor <;> intro h <;> linarith
              have hfz_iff_lt : ∀ q : ℝ × ℝ,
                  f_z q < δ₀ ↔ σ_side * (Φ₂₁ (mkCubePt q (ε * z))) 2 < c := by
                intro q
                dsimp [f_z, collarCutHeight, c, τ]
                rw [← hMk_scale ε (mkCubePt q z), hMk_0, hMk_1, hMk_2]
                constructor <;> intro h <;> linarith
              have hEdge_Ks : polyEdgeSet2D (List.ofFn (Q_neg_h τ c)) =
                  {q ∈ B_col2 | f_z q = δ₀} := by
                have heq := (hCov_neg τ hτ_Icc c hc_neg).1
                rw [hsgn_τ] at heq
                rw [heq]
                ext q
                simp only [Set.mem_sep_iff, hfz_iff_eq]
                exact Iff.rfl
              have hDist_vert : ∀ m : Fin M_neg,
                  dist (Q_neg_h τ c m) (K₀[(owner_neg m).val]'(owner_neg m).isLt) ≤ d_sep / 4 := by
                intro m
                dsimp [c]
                rw [← (hLin_neg_h τ hτ_Icc m).1]
                rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt hτ_pos)]
                calc τ * ‖vDom_neg κ m‖
                    ≤ ε_raw * B_vel := mul_le_mul hτ_le_raw (hvDom_neg_le κ hκ m)
                        (norm_nonneg _) (le_of_lt hε_raw_pos)
                  _ ≤ d_sep / 8 := hε_raw_Bvel_le
                  _ ≤ d_sep / 4 := by linarith [hd_sep_pos]
              have hNear_sub : ∀ q ∈ B_col2, f_z q < δ₀ →
                  ∃ u₀ ∈ polyEdgeSet2D C₂, ∃ q_near ∈ B_col2,
                    dist q_near u₀ ≤ d_sep / 4 ∧
                    ∀ θ ∈ Set.Icc (0 : ℝ) 1,
                      let q_θ := (1 - θ) • q + θ • q_near
                      q_θ ∈ B_col2 ∧ f_z q_θ < δ₀ := by
                intro q hq hflt
                have hht_lt : σ_side * (Φ₂₁ (mkCubePt q ((if false = true then (1 : ℝ) else -1) * τ))) 2 < c := by
                  rw [hsgn_τ]
                  exact (hfz_iff_lt q).mp hflt
                obtain ⟨u₀, hu₀, q_near, hqn_B, hdist_u0, hseg⟩ :=
                  hSub_neg τ hτ_Icc c hc_neg q hq hht_lt
                refine ⟨u₀, hu₀, q_near, hqn_B, ?_, ?_⟩
                · have hBn_le : B_neg ≤ B_vel := by
                    dsimp [B_vel]
                    linarith [hB_pos_pos, hSum_vpos_nonneg, hSum_vneg_nonneg]
                  calc dist q_near u₀ ≤ B_neg * τ := hdist_u0
                    _ ≤ B_vel * ε_raw := mul_le_mul hBn_le hτ_le_raw
                        (le_of_lt hτ_pos) (le_of_lt hB_vel_pos)
                    _ = ε_raw * B_vel := mul_comm _ _
                    _ ≤ d_sep / 8 := hε_raw_Bvel_le
                    _ ≤ d_sep / 4 := by linarith [hd_sep_pos]
                · intro θ hθ
                  obtain ⟨hqθ_B, hqθ_lt⟩ := hseg θ hθ
                  rw [hsgn_τ] at hqθ_lt
                  exact ⟨hqθ_B, (hfz_iff_lt _).mpr hqθ_lt⟩
              have hDisk_Ks := (planar_collar_sublevel_jordan_disk C₂ C₂_rim K₀ M_neg
                owner_neg first_neg last_neg (Q_neg_h τ c)
                hSimp_C2 hComp_C2 hOpen_rim hC2_sub_rim hComp_Bcol2 hSimp_K0 hwRay_K0
                hEdge_K0_sub_Bcol2 hDisk_C2_sub_K0 hK0_sub_rim hCB_neg
                (hSimp_neg τ hτ_Ioc c hc_neg).1
                (fun m => (hQuadSeam_neg τ hτ_Icc c hc_neg m).1)).2
                f_z δ₀ d_sep hd_sep_pos hCont_fz hEdge_Ks hC2_fz hRim_fz
                hd_sep_spec hDist_vert hNear_sub
              rw [hKs_eq]
              exact ⟨hDisk_Ks, hEdge_Ks⟩

        
        · intro z hz m α hα
          let s : ℝ := ε * z
          let c : ℝ := δ₀ + κ * s
          have hs_Icc1 : s ∈ Set.Icc (0 : ℝ) ε₁ :=
            ⟨mul_nonneg (le_of_lt hε_pos) hz.1, by dsimp [s]; nlinarith [hz.2, hε.2]⟩
          have hs_pos : s ∈ Set.Icc (0 : ℝ) ε_pos :=
            ⟨hs_Icc1.1, le_trans hs_Icc1.2 (le_trans hε₁_le_raw hε_raw_le_pos)⟩
          have hc_pos : c ∈ Set.Icc (δ₀ - ε_pos) (δ₀ + ε_pos) := by
            dsimp [c]
            rcases hκ with rfl | rfl
            · exact ⟨by linarith [hs_pos.1], by linarith [hs_pos.2]⟩
            · exact ⟨by linarith [hs_pos.2], by linarith [hs_pos.1]⟩
          let mp1 : Fin M_pos := ⟨(m.val + 1) % M_pos, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
          obtain ⟨hq0, hg0⟩ := hLin_pos s hs_Icc1 m
          obtain ⟨hq1, hg1⟩ := hLin_pos s hs_Icc1 mp1
          obtain ⟨_, hΦ_seam⟩ := (hQuadSeam_pos s hs_pos c hc_pos m).2 α hα
          simp only [ite_true, one_mul] at hΦ_seam
          dsimp only
          rw [hq0, hq1, hg0, hg1]
          have hc_eq : δ₀ + κ * ε * z = c := by dsimp [c, s]; ring
          rw [hc_eq]
          exact hΦ_seam

        
        · intro z hz m α hα
          let τ : ℝ := -ε * z
          let c : ℝ := δ₀ + (-κ) * τ
          have hτ_Icc : τ ∈ Set.Icc (0 : ℝ) ε_neg :=
            ⟨by dsimp [τ]; nlinarith [hz.2],
             by dsimp [τ]; nlinarith [hz.1, hε.2, hε₁_le_raw, hε_raw_le_neg]⟩
          have hc_neg : c ∈ Set.Icc (δ₀ - ε_neg) (δ₀ + ε_neg) := by
            dsimp [c]
            rcases hneg_κ with h1 | h1 <;> rw [h1]
            · exact ⟨by linarith [hτ_Icc.1], by linarith [hτ_Icc.2]⟩
            · exact ⟨by linarith [hτ_Icc.2], by linarith [hτ_Icc.1]⟩
          let mp1 : Fin M_neg := ⟨(m.val + 1) % M_neg, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
          obtain ⟨hq0, hg0⟩ := hLin_neg_h τ hτ_Icc m
          obtain ⟨hq1, hg1⟩ := hLin_neg_h τ hτ_Icc mp1
          obtain ⟨_, hΦ_seam⟩ := (hQuadSeam_neg τ hτ_Icc c hc_neg m).2 α hα
          have hsgn_τ : (if false = true then (1 : ℝ) else -1) * τ = ε * z := by
            dsimp [τ]; norm_num
          rw [hsgn_τ] at hΦ_seam
          dsimp only
          change Φ₂₁ (mkCubePt ((1 - α) • (K₀[(owner_neg m).val]'(owner_neg m).isLt + τ • vDom_neg_h (-κ) m) +
              α • (K₀[(owner_neg mp1).val]'(owner_neg mp1).isLt + τ • vDom_neg_h (-κ) mp1)) (ε * z)) =
            mkCubePt ((1 - α) • (Γ₀.getD (owner_neg m).val (0, 0) + τ • vTgt_neg_h (-κ) m) +
              α • (Γ₀.getD (owner_neg mp1).val (0, 0) + τ • vTgt_neg_h (-κ) mp1))
              (σ_side * (δ₀ + κ * ε * z))
          rw [hq0, hq1, hg0, hg1]
          have hc_eq : δ₀ + κ * ε * z = c := by dsimp [c, τ]; ring
          rw [hc_eq]
          exact hΦ_seam


theorem collar_level_curves_and_monotone_nesting : ∀ (C₁ C₂ C₂_rim : List (ℝ × ℝ)) (U₁_in : Set (ℝ × ℝ))
      (r_U1 η_in ε₀ σ_side : ℝ) (cells_col2 : List PolyCell3) (Φ₂₁ : R3 → R3),
      IsSimplePoly2D C₁ →
      IsSimplePoly2D C₂ →
      IsSimplePoly2D C₂_rim →
      jordanDisk2D C₁ ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} →
      jordanDisk2D C₂_rim ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} →
      IsCompact (jordanDisk2D C₁) →
      IsCompact (jordanDisk2D C₂) →
      IsCompact (jordanDisk2D C₂_rim) →
      IsOpen (jordanInt2D C₁) →
      IsOpen (jordanInt2D C₂) →
      IsOpen (jordanInt2D C₂_rim) →
      (jordanInt2D C₁).Nonempty →
      jordanDisk2D C₂ ⊆ jordanInt2D C₂_rim →
      0 < r_U1 → 0 < η_in → 0 < ε₀ → ε₀ < 1 →
      (σ_side = 1 ∨ σ_side = -1) →
      U₁_in ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} →
      (∀ p₀ ∈ jordanDisk2D C₁, ∀ p : ℝ × ℝ,
        ‖mkCubePt p 0 - mkCubePt p₀ 0‖ ≤ r_U1 → p ∈ U₁_in) →
      (let B_col2 : Set (ℝ × ℝ) := jordanDisk2D C₂_rim \ jordanInt2D C₂
       let W_col2 : Set R3 := {x : R3 | (x 0, x 1) ∈ B_col2 ∧ |x 2| ≤ ε₀}
       IsCompact B_col2 →
       IsPolyCellPartition W_col2 cells_col2 →
       IsPiecewiseAffineMapOn W_col2 Φ₂₁ →
       Set.InjOn Φ₂₁ W_col2 →
       Φ₂₁ '' {mkCubePt q 0 | q ∈ polyEdgeSet2D C₂} = {mkCubePt p 0 | p ∈ polyEdgeSet2D C₁} →
       (∀ q ∈ B_col2 \ polyEdgeSet2D C₂, 0 < σ_side * (Φ₂₁ (mkCubePt q 0)) 2) →
       ∃ (δ₀ ε₁ d_rim κ : ℝ) (K₀ Γ₀ : List (ℝ × ℝ))
         (M_pos : ℕ) (owner_pos : Fin M_pos → Fin K₀.length)
         (first_pos last_pos : Fin K₀.length → Fin M_pos)
         (vDom_pos vTgt_pos : Fin M_pos → ℝ × ℝ) (ν_pos : Fin K₀.length → ℝ)
         (M_neg : ℕ) (owner_neg : Fin M_neg → Fin K₀.length)
         (first_neg last_neg : Fin K₀.length → Fin M_neg)
         (vDom_neg vTgt_neg : Fin M_neg → ℝ × ℝ) (ν_neg : Fin K₀.length → ℝ),
         0 < δ₀ ∧ δ₀ < η_in / 2 ∧
         ε₁ ∈ Set.Ioo (0 : ℝ) ε₀ ∧ ε₁ ≤ δ₀ / 5 ∧
         0 < d_rim ∧
         (∀ p ∈ jordanDisk2D C₂, ∀ r ∈ (jordanInt2D C₂_rim)ᶜ,
           d_rim ≤ ‖mkCubePt p 0 - mkCubePt r 0‖) ∧
         (κ = 1 ∨ κ = -1) ∧
         IsSimplePoly2D K₀ ∧ IsSimplePoly2D Γ₀ ∧ K₀.length = Γ₀.length ∧
         (∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D K₀ → wRay K₀ x = 0 ∨ wRay K₀ x = 1) ∧
         jordanDisk2D K₀ ⊆ jordanInt2D C₂_rim ∧
         jordanDisk2D Γ₀ ⊆ U₁_in ∧
         (∀ k : Fin K₀.length,
           K₀[k.val]'k.isLt ∈ B_col2 ∧
           Φ₂₁ (mkCubePt (K₀[k.val]'k.isLt) 0) =
             mkCubePt (Γ₀.getD k.val (0, 0)) (σ_side * δ₀)) ∧
         WedgeHalfSlabSpec K₀ Γ₀ ε₁ M_pos owner_pos first_pos last_pos
           vDom_pos vTgt_pos ν_pos ∧
         WedgeHalfSlabSpec K₀ Γ₀ ε₁ M_neg owner_neg first_neg last_neg
           vDom_neg vTgt_neg ν_neg ∧
         (∀ ε ∈ Set.Ioc (0 : ℝ) ε₁,
           let K_slice : ℝ → List (ℝ × ℝ) := fun z =>
             if 0 ≤ z then
               List.ofFn (fun m : Fin M_pos =>
                 K₀[(owner_pos m).val]'(owner_pos m).isLt + (ε * z) • vDom_pos m)
             else
               List.ofFn (fun m : Fin M_neg =>
                 K₀[(owner_neg m).val]'(owner_neg m).isLt + (-ε * z) • vDom_neg m)
           let Γ_slice : ℝ → List (ℝ × ℝ) := fun z =>
             if 0 ≤ z then
               List.ofFn (fun m : Fin M_pos =>
                 Γ₀.getD (owner_pos m).val (0, 0) + (ε * z) • vTgt_pos m)
             else
               List.ofFn (fun m : Fin M_neg =>
                 Γ₀.getD (owner_neg m).val (0, 0) + (-ε * z) • vTgt_neg m)
           (∀ p ∈ jordanDisk2D C₂, ∀ z ∈ Set.Icc (-1 : ℝ) 1,
             p ∈ polyEdgeSet2D C₂ →
             collarCutHeight Φ₂₁ σ_side κ ε (mkCubePt p z) < δ₀) ∧
           (∀ q ∈ B_col2, ∀ z ∈ Set.Icc (-1 : ℝ) 1,
             (∃ r ∈ (jordanInt2D C₂_rim)ᶜ, ‖mkCubePt q 0 - mkCubePt r 0‖ ≤ d_rim) →
             δ₀ < collarCutHeight Φ₂₁ σ_side κ ε (mkCubePt q z)) ∧
           (∀ z ∈ Set.Icc (-1 : ℝ) 1,
             jordanDisk2D (K_slice z) =
               jordanDisk2D C₂ ∪
                 {q ∈ B_col2 | collarCutHeight Φ₂₁ σ_side κ ε (mkCubePt q z) ≤ δ₀} ∧
             polyEdgeSet2D (K_slice z) =
               {q ∈ B_col2 | collarCutHeight Φ₂₁ σ_side κ ε (mkCubePt q z) = δ₀} ∧
             jordanDisk2D (Γ_slice z) ⊆ U₁_in) ∧
           {x : R3 | x ∈ closedCube3 1 ∧ (x 0, x 1) ∈ B_col2 ∧
             collarCutHeight Φ₂₁ σ_side κ ε x = δ₀} ⊆
             closure {x : R3 | x ∈ closedCube3 1 ∧ (x 0, x 1) ∈ B_col2 ∧
               δ₀ < collarCutHeight Φ₂₁ σ_side κ ε x} ∧
           (∀ z ∈ Set.Icc (0 : ℝ) 1, ∀ m : Fin M_pos, ∀ α ∈ Set.Icc (0 : ℝ) 1,
             let mp1 : Fin M_pos :=
               ⟨(m.val + 1) % M_pos, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
             let q₀ := K₀[(owner_pos m).val]'(owner_pos m).isLt + (ε * z) • vDom_pos m
             let q₁ := K₀[(owner_pos mp1).val]'(owner_pos mp1).isLt + (ε * z) • vDom_pos mp1
             let g₀ := Γ₀.getD (owner_pos m).val (0, 0) + (ε * z) • vTgt_pos m
             let g₁ := Γ₀.getD (owner_pos mp1).val (0, 0) + (ε * z) • vTgt_pos mp1
             Φ₂₁ (mkCubePt ((1 - α) • q₀ + α • q₁) (ε * z)) =
               mkCubePt ((1 - α) • g₀ + α • g₁) (σ_side * (δ₀ + κ * ε * z))) ∧
           (∀ z ∈ Set.Icc (-1 : ℝ) 0, ∀ m : Fin M_neg, ∀ α ∈ Set.Icc (0 : ℝ) 1,
             let mp1 : Fin M_neg :=
               ⟨(m.val + 1) % M_neg, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
             let q₀ := K₀[(owner_neg m).val]'(owner_neg m).isLt + (-ε * z) • vDom_neg m
             let q₁ := K₀[(owner_neg mp1).val]'(owner_neg mp1).isLt + (-ε * z) • vDom_neg mp1
             let g₀ := Γ₀.getD (owner_neg m).val (0, 0) + (-ε * z) • vTgt_neg m
             let g₁ := Γ₀.getD (owner_neg mp1).val (0, 0) + (-ε * z) • vTgt_neg mp1
             Φ₂₁ (mkCubePt ((1 - α) • q₀ + α • q₁) (ε * z)) =
               mkCubePt ((1 - α) • g₀ + α • g₁) (σ_side * (δ₀ + κ * ε * z))) ∧
           (∀ z_x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ closedCube3 1,
             (y 0, y 1) ∈ B_col2 →
             δ₀ ≤ collarCutHeight Φ₂₁ σ_side κ ε y →
             z_x ≠ y 2 →
             σ_side * (Φ₂₁ (scaleZ3 ε y)) 2 = δ₀ + κ * ε * z_x →
             ((Φ₂₁ (scaleZ3 ε y)) 0, (Φ₂₁ (scaleZ3 ε y)) 1) ∉
               jordanDisk2D (Γ_slice z_x)))) :=
by
  classical
  intro C₁ C₂ C₂_rim U₁_in r_U1 η_in ε₀ σ_side cells_col2 Φ₂₁
    hSimp_C1 hSimp_C2 hSimp_rim hSub_C1 hRim_sub
    hComp_C1 hComp_C2 hComp_rim hOpen_C1 hOpen_C2 hOpen_rim
    hNe_C1 hC2_sub_rim hr_U1 hη_in hε₀ hε₀_lt1 hσ_side
    hU1_sub hU1_nhd B_col2 W_col2 hComp_Bcol2 hPart_Wcol2 hPA_Φ21 hInj_Φ21
    hImgC2_Φ21 hSign_Φ21

  
  have hMk_self : ∀ x : R3, mkCubePt (x 0, x 1) (x 2) = x := by
    intro x
    ext i
    fin_cases i <;> rfl
  have hMk_scale : ∀ (ε : ℝ) (x : R3), mkCubePt (x 0, x 1) (ε * (x 2)) = scaleZ3 ε x := by
    intro ε x
    ext i
    fin_cases i <;> rfl
  have hMk_0 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 0 = p.1 := fun _ _ => rfl
  have hMk_1 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 1 = p.2 := fun _ _ => rfl
  have hMk_2 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 2 = z := fun _ _ => rfl
  have hMem_Wcol2 : ∀ (p : ℝ × ℝ) (z : ℝ), p ∈ B_col2 → |z| ≤ ε₀ → mkCubePt p z ∈ W_col2 := by
    intro p z hp hz
    change ((mkCubePt p z) 0, (mkCubePt p z) 1) ∈ B_col2 ∧ |(mkCubePt p z) 2| ≤ ε₀
    rw [hMk_0, hMk_1, hMk_2]
    exact ⟨hp, hz⟩
  have hMk_smul_sub : ∀ (a v : ℝ × ℝ) (s : ℝ),
      mkCubePt (a + s • v) 0 - mkCubePt a 0 = s • mkCubePt v 0 := by
    intro a v s
    ext i
    fin_cases i <;> simp [mkCubePt, BraidClosure.mkR3]
  have hProj_norm_le : ∀ x y : R3,
      ‖mkCubePt (x 0, x 1) 0 - mkCubePt (y 0, y 1) 0‖ ≤ ‖x - y‖ := by
    intro x y
    have hsq1 : ‖mkCubePt (x 0, x 1) 0 - mkCubePt (y 0, y 1) 0‖ ^ 2 =
        ∑ i : Fin 3, ‖(mkCubePt (x 0, x 1) 0 - mkCubePt (y 0, y 1) 0).ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) _
    have hsq2 : ‖x - y‖ ^ 2 = ∑ i : Fin 3, ‖(x - y).ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) _
    rw [Fin.sum_univ_three] at hsq1 hsq2
    have hc0 : ‖(mkCubePt (x 0, x 1) 0 - mkCubePt (y 0, y 1) 0).ofLp 0‖ ^ 2 = (x 0 - y 0) ^ 2 := by
      change |mkCubePt (x 0, x 1) 0 0 - mkCubePt (y 0, y 1) 0 0| ^ 2 = (x 0 - y 0) ^ 2
      rw [hMk_0, hMk_0, sq_abs]
    have hc1 : ‖(mkCubePt (x 0, x 1) 0 - mkCubePt (y 0, y 1) 0).ofLp 1‖ ^ 2 = (x 1 - y 1) ^ 2 := by
      change |mkCubePt (x 0, x 1) 0 1 - mkCubePt (y 0, y 1) 0 1| ^ 2 = (x 1 - y 1) ^ 2
      rw [hMk_1, hMk_1, sq_abs]
    have hc2 : ‖(mkCubePt (x 0, x 1) 0 - mkCubePt (y 0, y 1) 0).ofLp 2‖ ^ 2 = 0 := by
      change |mkCubePt (x 0, x 1) 0 2 - mkCubePt (y 0, y 1) 0 2| ^ 2 = 0
      rw [hMk_2, hMk_2]
      norm_num
    have hd0 : ‖(x - y).ofLp 0‖ ^ 2 = (x 0 - y 0) ^ 2 := by
      change |x 0 - y 0| ^ 2 = (x 0 - y 0) ^ 2; exact sq_abs _
    have hd1 : ‖(x - y).ofLp 1‖ ^ 2 = (x 1 - y 1) ^ 2 := by
      change |x 1 - y 1| ^ 2 = (x 1 - y 1) ^ 2; exact sq_abs _
    have hd2 : ‖(x - y).ofLp 2‖ ^ 2 = (x 2 - y 2) ^ 2 := by
      change |x 2 - y 2| ^ 2 = (x 2 - y 2) ^ 2; exact sq_abs _
    rw [hc0, hc1, hc2] at hsq1
    rw [hd0, hd1, hd2] at hsq2
    have hdiff2 : 0 ≤ (x 2 - y 2) ^ 2 := sq_nonneg _
    have hsq_le : ‖mkCubePt (x 0, x 1) 0 - mkCubePt (y 0, y 1) 0‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by linarith
    nlinarith [norm_nonneg (mkCubePt (x 0, x 1) 0 - mkCubePt (y 0, y 1) 0), norm_nonneg (x - y)]
  have hMk_z_norm : ∀ (p : ℝ × ℝ) (z : ℝ), ‖mkCubePt p z - mkCubePt p 0‖ = |z| := by
    intro p z
    have hsq : ‖mkCubePt p z - mkCubePt p 0‖ ^ 2 =
        ∑ i : Fin 3, ‖(mkCubePt p z - mkCubePt p 0).ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) _
    rw [Fin.sum_univ_three] at hsq
    have hc0 : ‖(mkCubePt p z - mkCubePt p 0).ofLp 0‖ ^ 2 = 0 := by
      change |mkCubePt p z 0 - mkCubePt p 0 0| ^ 2 = 0
      rw [hMk_0, hMk_0, sub_self, abs_zero]
      norm_num
    have hc1 : ‖(mkCubePt p z - mkCubePt p 0).ofLp 1‖ ^ 2 = 0 := by
      change |mkCubePt p z 1 - mkCubePt p 0 1| ^ 2 = 0
      rw [hMk_1, hMk_1, sub_self, abs_zero]
      norm_num
    have hc2 : ‖(mkCubePt p z - mkCubePt p 0).ofLp 2‖ ^ 2 = |z| ^ 2 := by
      change |mkCubePt p z 2 - mkCubePt p 0 2| ^ 2 = |z| ^ 2
      rw [hMk_2, hMk_2, sub_zero]
    rw [hc0, hc1, hc2, zero_add, zero_add] at hsq
    have hprod : (‖mkCubePt p z - mkCubePt p 0‖ - |z|) *
        (‖mkCubePt p z - mkCubePt p 0‖ + |z|) = 0 := by
      calc (‖mkCubePt p z - mkCubePt p 0‖ - |z|) * (‖mkCubePt p z - mkCubePt p 0‖ + |z|)
          = ‖mkCubePt p z - mkCubePt p 0‖ ^ 2 - |z| ^ 2 := by ring
        _ = 0 := by linarith [hsq]
    rcases mul_eq_zero.mp hprod with h1 | h2
    · linarith
    · linarith [norm_nonneg (mkCubePt p z - mkCubePt p 0), abs_nonneg z]
  have hBcol2_chord_lt3 : ∀ p ∈ B_col2, ∀ q ∈ B_col2,
      ‖mkCubePt p 0 - mkCubePt q 0‖ < 3 := by
    intro p hp q hq
    obtain ⟨hp1, hp2⟩ := hRim_sub hp.1
    obtain ⟨hq1, hq2⟩ := hRim_sub hq.1
    rcases abs_lt.mp hp1 with ⟨hp1_lo, hp1_hi⟩
    rcases abs_lt.mp hp2 with ⟨hp2_lo, hp2_hi⟩
    rcases abs_lt.mp hq1 with ⟨hq1_lo, hq1_hi⟩
    rcases abs_lt.mp hq2 with ⟨hq2_lo, hq2_hi⟩
    have hsq : ‖mkCubePt p 0 - mkCubePt q 0‖ ^ 2 =
        ∑ i : Fin 3, ‖(mkCubePt p 0 - mkCubePt q 0).ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) _
    rw [Fin.sum_univ_three] at hsq
    have hc0 : ‖(mkCubePt p 0 - mkCubePt q 0).ofLp 0‖ ^ 2 = (p.1 - q.1) ^ 2 := by
      change |mkCubePt p 0 0 - mkCubePt q 0 0| ^ 2 = (p.1 - q.1) ^ 2
      rw [hMk_0, hMk_0, sq_abs]
    have hc1 : ‖(mkCubePt p 0 - mkCubePt q 0).ofLp 1‖ ^ 2 = (p.2 - q.2) ^ 2 := by
      change |mkCubePt p 0 1 - mkCubePt q 0 1| ^ 2 = (p.2 - q.2) ^ 2
      rw [hMk_1, hMk_1, sq_abs]
    have hc2 : ‖(mkCubePt p 0 - mkCubePt q 0).ofLp 2‖ ^ 2 = 0 := by
      change |mkCubePt p 0 2 - mkCubePt q 0 2| ^ 2 = 0
      rw [hMk_2, hMk_2]
      norm_num
    rw [hc0, hc1, hc2] at hsq
    have h1_sq : (p.1 - q.1) ^ 2 < 4 := by nlinarith
    have h2_sq : (p.2 - q.2) ^ 2 < 4 := by nlinarith
    have hnorm_sq_lt : ‖mkCubePt p 0 - mkCubePt q 0‖ ^ 2 < 9 := by linarith
    by_contra hge
    have hge3 : 3 ≤ ‖mkCubePt p 0 - mkCubePt q 0‖ := not_lt.mp hge
    nlinarith

  let mkMap : (ℝ × ℝ) × ℝ → R3 := fun pz => mkCubePt pz.1 pz.2
  have hCont_mkMap : Continuous mkMap := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [mkMap, mkCubePt, BraidClosure.mkR3]
    · exact continuous_fst.fst
    · exact continuous_fst.snd
    · exact continuous_snd
  have hWcol2_eq : W_col2 = mkMap '' (B_col2 ×ˢ Set.Icc (-ε₀) ε₀) := by
    ext x
    constructor
    · rintro ⟨hxB, hx2⟩
      exact ⟨((x 0, x 1), x 2), ⟨hxB, abs_le.mp hx2⟩, hMk_self x⟩
    · rintro ⟨⟨p, z⟩, ⟨hpB, hz⟩, rfl⟩
      exact hMem_Wcol2 p z hpB (abs_le.mpr hz)
  have hComp_Wcol2 : IsCompact W_col2 := by
    rw [hWcol2_eq]
    exact (hComp_Bcol2.prod isCompact_Icc).image hCont_mkMap
  obtain ⟨ρ_U1, hρ_U1_pos, hρ_U1_raw⟩ :=
    Metric.uniformContinuousOn_iff.mp
      (hComp_Wcol2.uniformContinuousOn_of_continuous hPA_Φ21.1)
      (r_U1 / 2) (by linarith)
  have hρ_U1_spec : ∀ y₁ ∈ W_col2, ∀ y₂ ∈ W_col2,
      ‖y₁ - y₂‖ < ρ_U1 → ‖Φ₂₁ y₁ - Φ₂₁ y₂‖ ≤ r_U1 / 2 := by
    intro y₁ hy₁ y₂ hy₂ hlt
    rw [← dist_eq_norm] at hlt ⊢
    exact le_of_lt (hρ_U1_raw y₁ hy₁ y₂ hy₂ hlt)

  have hZero_C2 : ∀ p ∈ polyEdgeSet2D C₂, (Φ₂₁ (mkCubePt p 0)) 2 = 0 := by
    intro p hp
    have hmem : Φ₂₁ (mkCubePt p 0) ∈ Φ₂₁ '' {mkCubePt q 0 | q ∈ polyEdgeSet2D C₂} :=
      Set.mem_image_of_mem Φ₂₁ ⟨p, hp, rfl⟩
    rw [hImgC2_Φ21] at hmem
    rcases hmem with ⟨p₁, _, heq⟩
    rw [← heq, hMk_2]

  
  let IsContigBlock : ∀ (L M : ℕ), (Fin M → Fin L) → (Fin L → Fin M) → (Fin L → Fin M) → Prop :=
    fun L M owner firstIdx lastIdx =>
      Monotone (fun m : Fin M => (owner m).val) ∧
      (∀ k : Fin L,
        (firstIdx k).val ≤ (lastIdx k).val ∧
        (∀ m : Fin M, owner m = k ↔ (firstIdx k).val ≤ m.val ∧ m.val ≤ (lastIdx k).val)) ∧
      (∀ h0 : 0 < L, (firstIdx ⟨0, h0⟩).val = 0) ∧
      (∀ (k : Fin L) (hk1 : k.val + 1 < L),
        (lastIdx k).val + 1 = (firstIdx ⟨k.val + 1, hk1⟩).val) ∧
      (∀ hL : 0 < L,
        (lastIdx ⟨L - 1, Nat.sub_lt hL Nat.zero_lt_one⟩).val + 1 = M)

  have hCB_lt : ∀ {L M : ℕ} {owner : Fin M → Fin L} {firstIdx lastIdx : Fin L → Fin M},
      IsContigBlock L M owner firstIdx lastIdx →
      ∀ a b : Fin L, a.val < b.val → (lastIdx a).val < (firstIdx b).val := by
    intro L M owner firstIdx lastIdx hCB a b hab
    have haux : ∀ n : ℕ, ∀ hn : n < L, a.val < n → (lastIdx a).val < (firstIdx ⟨n, hn⟩).val := by
      intro n
      induction n with
      | zero =>
        intro _ ha
        omega
      | succ d ih =>
        intro hd1 ha
        have hd : d < L := Nat.lt_of_succ_lt hd1
        have hstep := hCB.2.2.2.1 ⟨d, hd⟩ hd1
        dsimp only at hstep
        by_cases had : a.val = d
        · have ha_eq : a = ⟨d, hd⟩ := Fin.ext had
          rw [ha_eq]
          omega
        · have halt : a.val < d := by omega
          have h1 := ih hd halt
          have h2 := (hCB.2.1 ⟨d, hd⟩).1
          omega
    exact haux b.val b.isLt hab

  have hCB_le : ∀ {L M : ℕ} {owner : Fin M → Fin L} {firstIdx lastIdx : Fin L → Fin M},
      IsContigBlock L M owner firstIdx lastIdx →
      ∀ a b : Fin L, a.val ≤ b.val → (firstIdx a).val ≤ (lastIdx b).val := by
    intro L M owner firstIdx lastIdx hCB a b hab
    rcases lt_or_eq_of_le hab with hlt | heq
    · have h1 := (hCB.2.1 a).1
      have h2 := hCB_lt hCB a b hlt
      have h3 := (hCB.2.1 b).1
      omega
    · have ha_eq : a = b := Fin.ext heq
      rw [ha_eq]
      exact (hCB.2.1 b).1

  have hCB_step : ∀ {L M : ℕ} {owner : Fin M → Fin L} {firstIdx lastIdx : Fin L → Fin M},
      IsContigBlock L M owner firstIdx lastIdx → ∀ hL : 0 < L, ∀ m : Fin M,
      let mp1 : Fin M := ⟨(m.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
      (m ≠ lastIdx (owner m) → owner mp1 = owner m) ∧
      (∀ k : Fin L, m = lastIdx k →
        mp1 = firstIdx ⟨(k.val + 1) % L, Nat.mod_lt _ hL⟩ ∧
        owner mp1 = ⟨(k.val + 1) % L, Nat.mod_lt _ hL⟩) := by
    intro L M owner firstIdx lastIdx hCB hL m mp1
    refine ⟨?_, ?_⟩
    · intro hne
      let k := owner m
      have hmk : (firstIdx k).val ≤ m.val ∧ m.val ≤ (lastIdx k).val :=
        ((hCB.2.1 k).2 m).mp rfl
      have hval_ne : m.val ≠ (lastIdx k).val := fun heq => hne (Fin.ext heq)
      have hlt_last : m.val < (lastIdx k).val := by omega
      have hlt_M : m.val + 1 < M := Nat.lt_of_le_of_lt hlt_last (lastIdx k).isLt
      have hmp1_val : mp1.val = m.val + 1 := Nat.mod_eq_of_lt hlt_M
      exact ((hCB.2.1 k).2 mp1).mpr ⟨by omega, by omega⟩
    · intro k hm
      let kp1 : Fin L := ⟨(k.val + 1) % L, Nat.mod_lt _ hL⟩
      have hown_first : owner (firstIdx kp1) = kp1 :=
        ((hCB.2.1 kp1).2 (firstIdx kp1)).mpr ⟨le_rfl, (hCB.2.1 kp1).1⟩
      by_cases hk1 : k.val + 1 < L
      · have hkp1_eq : kp1 = ⟨k.val + 1, hk1⟩ := Fin.ext (Nat.mod_eq_of_lt hk1)
        have hval : m.val + 1 = (firstIdx kp1).val := by
          rw [hm, hCB.2.2.2.1 k hk1, hkp1_eq]
        have hmp1_eq : mp1 = firstIdx kp1 := by
          apply Fin.ext
          change (m.val + 1) % M = (firstIdx kp1).val
          rw [hval]
          exact Nat.mod_eq_of_lt (firstIdx kp1).isLt
        exact ⟨hmp1_eq, hmp1_eq ▸ hown_first⟩
      · have hk_eq : k = ⟨L - 1, Nat.sub_lt hL Nat.zero_lt_one⟩ :=
          Fin.ext (by change k.val = L - 1; omega)
        have hkp1_eq : kp1 = ⟨0, hL⟩ := by
          apply Fin.ext
          change (k.val + 1) % L = 0
          rw [show k.val + 1 = L by omega, Nat.mod_self]
        have hm1_M : m.val + 1 = M := by
          rw [hm, hk_eq, hCB.2.2.2.2 hL]
        have hmp1_eq : mp1 = firstIdx kp1 := by
          apply Fin.ext
          change (m.val + 1) % M = (firstIdx kp1).val
          rw [hm1_M, Nat.mod_self, hkp1_eq, hCB.2.2.1 hL]
        exact ⟨hmp1_eq, hmp1_eq ▸ hown_first⟩

  have hCB_trans : ∀ {L M : ℕ} {owner : Fin M → Fin L} {firstIdx lastIdx : Fin L → Fin M},
      3 ≤ L → IsContigBlock L M owner firstIdx lastIdx →
      (∀ m : Fin M,
        let mp1 : Fin M := ⟨(m.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
        owner mp1 = owner m ∨ (owner mp1).val = ((owner m).val + 1) % L) ∧
      (∀ k : Fin L,
        ∃! m : Fin M,
          let mp1 : Fin M := ⟨(m.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
          owner m = k ∧ (owner mp1).val = (k.val + 1) % L) := by
    intro L M owner firstIdx lastIdx hL3 hCB
    have hL : 0 < L := by omega
    refine ⟨?_, ?_⟩
    · intro m
      by_cases hm : m = lastIdx (owner m)
      · exact Or.inr (congrArg Fin.val ((hCB_step hCB hL m).2 (owner m) hm).2)
      · exact Or.inl ((hCB_step hCB hL m).1 hm)
    · intro k
      refine ⟨lastIdx k, ?_, ?_⟩
      · have hown_last : owner (lastIdx k) = k :=
          ((hCB.2.1 k).2 (lastIdx k)).mpr ⟨(hCB.2.1 k).1, le_rfl⟩
        exact ⟨hown_last, congrArg Fin.val ((hCB_step hCB hL (lastIdx k)).2 k rfl).2⟩
      · rintro m ⟨hmk, hmp1_val⟩
        by_contra hne
        have hne' : m ≠ lastIdx (owner m) := by rwa [hmk]
        have hsame : owner ⟨(m.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩ = owner m :=
          (hCB_step hCB hL m).1 hne'
        have hk_mod : k.val = (k.val + 1) % L := by
          rw [← hmp1_val, hsame, hmk]
        by_cases hk1 : k.val + 1 < L
        · rw [Nat.mod_eq_of_lt hk1] at hk_mod
          omega
        · rw [show k.val + 1 = L by omega, Nat.mod_self] at hk_mod
          omega

  have hCB_cast : ∀ {L L' M : ℕ} {owner : Fin M → Fin L} {firstIdx lastIdx : Fin L → Fin M}
      (hEq : L = L'),
      IsContigBlock L M owner firstIdx lastIdx →
      IsContigBlock L' M (fun m => Fin.cast hEq (owner m))
        (fun k => firstIdx (Fin.cast hEq.symm k))
        (fun k => lastIdx (Fin.cast hEq.symm k)) := by
    intro L L' M owner firstIdx lastIdx hEq hCB
    subst hEq
    exact hCB

  have hCB_cast2 : ∀ {L L' M M' : ℕ} {owner : Fin M → Fin L} {firstIdx lastIdx : Fin L → Fin M}
      (hL : L = L') (hM : M = M'),
      IsContigBlock L M owner firstIdx lastIdx →
      IsContigBlock L' M'
        (fun m => Fin.cast hL (owner (Fin.cast hM.symm m)))
        (fun k => Fin.cast hM (firstIdx (Fin.cast hL.symm k)))
        (fun k => Fin.cast hM (lastIdx (Fin.cast hL.symm k))) := by
    intro L L' M M' owner firstIdx lastIdx hL hM hCB
    subst hL
    subst hM
    exact hCB

  have hCB_comp : ∀ {L₁ L₂ L₃ : ℕ}
      {own₁ : Fin L₂ → Fin L₁} {first₁ last₁ : Fin L₁ → Fin L₂}
      {own₂ : Fin L₃ → Fin L₂} {first₂ last₂ : Fin L₂ → Fin L₃},
      0 < L₁ → 0 < L₂ →
      IsContigBlock L₁ L₂ own₁ first₁ last₁ →
      IsContigBlock L₂ L₃ own₂ first₂ last₂ →
      IsContigBlock L₁ L₃ (fun m => own₁ (own₂ m))
        (fun j => first₂ (first₁ j)) (fun j => last₂ (last₁ j)) := by
    intro L₁ L₂ L₃ own₁ first₁ last₁ own₂ first₂ last₂ hL₁ hL₂ hCB₁ hCB₂
    dsimp only [IsContigBlock]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      exact hCB₁.1 (hCB₂.1 hab)
    · intro j
      refine ⟨hCB_le hCB₂ (first₁ j) (last₁ j) (hCB₁.2.1 j).1, ?_⟩
      intro m
      have hm2 : (first₂ (own₂ m)).val ≤ m.val ∧ m.val ≤ (last₂ (own₂ m)).val :=
        ((hCB₂.2.1 (own₂ m)).2 m).mp rfl
      constructor
      · intro hj
        obtain ⟨hj_lo, hj_hi⟩ := ((hCB₁.2.1 j).2 (own₂ m)).mp hj
        refine ⟨?_, ?_⟩
        · rcases lt_or_eq_of_le hj_lo with hlt | heq
          · have hlt' := hCB_lt hCB₂ (first₁ j) (own₂ m) hlt
            have hle' := (hCB₂.2.1 (first₁ j)).1
            omega
          · rw [Fin.ext heq]
            exact hm2.1
        · rcases lt_or_eq_of_le hj_hi with hlt | heq
          · have hlt' := hCB_lt hCB₂ (own₂ m) (last₁ j) hlt
            have hle' := (hCB₂.2.1 (last₁ j)).1
            omega
          · rw [← Fin.ext heq]
            exact hm2.2
      · rintro ⟨hlo, hhi⟩
        refine ((hCB₁.2.1 j).2 (own₂ m)).mpr ⟨?_, ?_⟩
        · by_contra hnot
          have hlt := hCB_lt hCB₂ (own₂ m) (first₁ j) (by omega)
          omega
        · by_contra hnot
          have hlt := hCB_lt hCB₂ (last₁ j) (own₂ m) (by omega)
          omega
    · intro _
      have hf1 : first₁ ⟨0, hL₁⟩ = ⟨0, hL₂⟩ := Fin.ext (hCB₁.2.2.1 hL₁)
      rw [hf1]
      exact hCB₂.2.2.1 hL₂
    · intro j hj1
      have hr1 : (last₁ j).val + 1 < L₂ := by
        rw [hCB₁.2.2.2.1 j hj1]
        exact (first₁ ⟨j.val + 1, hj1⟩).isLt
      have hfeq : (⟨(last₁ j).val + 1, hr1⟩ : Fin L₂) = first₁ ⟨j.val + 1, hj1⟩ :=
        Fin.ext (hCB₁.2.2.2.1 j hj1)
      rw [hCB₂.2.2.2.1 (last₁ j) hr1, hfeq]
    · intro _
      have hlast1 := hCB₁.2.2.2.2 hL₁
      have hl1_eq : last₁ ⟨L₁ - 1, Nat.sub_lt hL₁ Nat.zero_lt_one⟩ =
          ⟨L₂ - 1, Nat.sub_lt hL₂ Nat.zero_lt_one⟩ :=
        Fin.ext (by change (last₁ _).val = L₂ - 1; omega)
      rw [hl1_eq]
      exact hCB₂.2.2.2.2 hL₂

  have hEdgeSelf : ∀ a x : ℝ × ℝ, edgeCrossInt a a x = 0 := by
    intro a x
    unfold edgeCrossInt
    split_ifs <;> linarith

  have hCB_rep_jordan : ∀ (Q : List (ℝ × ℝ)) (M : ℕ)
      (owner : Fin M → Fin Q.length) (firstIdx lastIdx : Fin Q.length → Fin M),
      3 ≤ Q.length →
      IsContigBlock Q.length M owner firstIdx lastIdx →
      let Q_rep := List.ofFn (fun m : Fin M => Q[(owner m).val]'(owner m).isLt)
      polyEdgeSet2D Q_rep = polyEdgeSet2D Q ∧
      (∀ x : ℝ × ℝ, wRay Q_rep x = wRay Q x) ∧
      jordanDisk2D Q_rep = jordanDisk2D Q := by
    intro Q M owner firstIdx lastIdx hQ3 hCB Q_rep
    have hQ_pos : 0 < Q.length := by omega
    let f_rep : Fin M → ℝ × ℝ := fun m => Q[(owner m).val]'(owner m).isLt
    have hLen_rep : Q_rep.length = M := List.length_ofFn
    have hGet_rep : ∀ (i : Fin Q_rep.length),
        let m : Fin M := ⟨i.val, hLen_rep ▸ i.isLt⟩
        let mp1 : Fin M := ⟨(m.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
        Q_rep[i.val]'i.isLt = Q[(owner m).val]'(owner m).isLt ∧
        Q_rep[(i.val + 1) % Q_rep.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          Q[(owner mp1).val]'(owner mp1).isLt := by
      intro i m mp1
      refine ⟨?_, ?_⟩
      · change (List.ofFn f_rep)[i.val]'i.isLt = f_rep m
        rw [List.getElem_ofFn]
      · change (List.ofFn f_rep)[(i.val + 1) % Q_rep.length]'_ = f_rep mp1
        rw [List.getElem_ofFn]
        congr 1
        apply Fin.ext
        change (m.val + 1) % Q_rep.length = (m.val + 1) % M
        rw [hLen_rep]
    have hEdge_eq : polyEdgeSet2D Q_rep = polyEdgeSet2D Q := by
      ext p
      constructor
      · intro hp
        rcases Set.mem_iUnion.mp hp with ⟨i, hi⟩
        let m : Fin M := ⟨i.val, hLen_rep ▸ i.isLt⟩
        let mp1 : Fin M := ⟨(m.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
        obtain ⟨hg0, hg1⟩ := hGet_rep i
        rw [hg0, hg1] at hi
        by_cases hm : m = lastIdx (owner m)
        · have hstep := ((hCB_step hCB hQ_pos m).2 (owner m) hm).2
          rw [hstep] at hi
          exact Set.mem_iUnion.mpr ⟨owner m, hi⟩
        · have hsame := (hCB_step hCB hQ_pos m).1 hm
          rw [hsame, segment_same ℝ] at hi
          rw [Set.mem_singleton_iff.mp hi]
          exact Set.mem_iUnion.mpr ⟨owner m, left_mem_segment ℝ _ _⟩
      · intro hp
        rcases Set.mem_iUnion.mp hp with ⟨k, hk⟩
        let m : Fin M := lastIdx k
        let i : Fin Q_rep.length := ⟨m.val, hLen_rep.symm ▸ m.isLt⟩
        have hown_m : owner m = k :=
          ((hCB.2.1 k).2 m).mpr ⟨(hCB.2.1 k).1, le_rfl⟩
        have hstep := ((hCB_step hCB hQ_pos m).2 k rfl).2
        obtain ⟨hg0, hg1⟩ := hGet_rep i
        refine Set.mem_iUnion.mpr ⟨i, ?_⟩
        rw [hg0, hg1]
        change p ∈ segment ℝ (Q[(owner m).val]'(owner m).isLt)
          (Q[(owner ⟨(m.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩).val]'_)
        rw [hown_m, hstep]
        exact hk
    have hwRay_eq : ∀ x : ℝ × ℝ, wRay Q_rep x = wRay Q x := by
      intro x
      unfold wRay
      rw [← Fin.sum_univ_def, ← Fin.sum_univ_def]
      let g : Fin Q.length → Fin Q_rep.length := fun k =>
        ⟨(lastIdx k).val, hLen_rep.symm ▸ (lastIdx k).isLt⟩
      have hInj_g : Set.InjOn g ↑(Finset.univ : Finset (Fin Q.length)) := by
        intro k₁ _ k₂ _ heq
        have hlast_eq : lastIdx k₁ = lastIdx k₂ := Fin.ext (Fin.mk.inj heq)
        have h1 : owner (lastIdx k₁) = k₁ :=
          ((hCB.2.1 k₁).2 (lastIdx k₁)).mpr ⟨(hCB.2.1 k₁).1, le_rfl⟩
        have h2 : owner (lastIdx k₂) = k₂ :=
          ((hCB.2.1 k₂).2 (lastIdx k₂)).mpr ⟨(hCB.2.1 k₂).1, le_rfl⟩
        rw [← h1, hlast_eq, h2]
      have hZero_off : ∀ i ∈ (Finset.univ : Finset (Fin Q_rep.length)),
          i ∉ Finset.univ.image g →
          edgeCrossInt (Q_rep[i.val]'i.isLt)
            (Q_rep[(i.val + 1) % Q_rep.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) x = 0 := by
        intro i _ hnot
        let m : Fin M := ⟨i.val, hLen_rep ▸ i.isLt⟩
        have hm_ne : m ≠ lastIdx (owner m) := by
          intro hm_eq
          apply hnot
          refine Finset.mem_image.mpr ⟨owner m, Finset.mem_univ _, ?_⟩
          apply Fin.ext
          change (lastIdx (owner m)).val = i.val
          rw [← hm_eq]
        obtain ⟨hg0, hg1⟩ := hGet_rep i
        rw [hg0, hg1]
        have hsame := (hCB_step hCB hQ_pos m).1 hm_ne
        change edgeCrossInt (Q[(owner m).val]'(owner m).isLt)
          (Q[(owner ⟨(m.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩).val]'_) x = 0
        rw [hsame]
        exact hEdgeSelf _ x
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image g)) hZero_off,
        Finset.sum_image hInj_g]
      refine Finset.sum_congr rfl fun k _ => ?_
      let m : Fin M := lastIdx k
      have hown_m : owner m = k :=
        ((hCB.2.1 k).2 m).mpr ⟨(hCB.2.1 k).1, le_rfl⟩
      have hstep := ((hCB_step hCB hQ_pos m).2 k rfl).2
      obtain ⟨hg0, hg1⟩ := hGet_rep (g k)
      rw [hg0, hg1]
      change edgeCrossInt (Q[(owner m).val]'(owner m).isLt)
        (Q[(owner ⟨(m.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩).val]'_) x = _
      rw [hown_m, hstep]
    refine ⟨hEdge_eq, hwRay_eq, ?_⟩
    ext p
    simp only [jordanDisk2D, jordanInt2D, Set.mem_union, Set.mem_ofPred_eq, hEdge_eq, hwRay_eq]

  
  obtain ⟨C₂_sub, T₀, tets_pos, tets_neg, mainApex_pos, mainApex_neg,
      edgeFan_pos, edgeFan_neg, hBaseTri, hMesh_pos, hMesh_neg⟩ :=
    collar_half_slab_flag_triangulation C₂ C₂_rim ε₀ cells_col2 Φ₂₁
      hSimp_C2 hSimp_rim hRim_sub hComp_C2 hComp_rim hOpen_C2 hOpen_rim
      hC2_sub_rim hε₀ hε₀_lt1 hComp_Bcol2 hPart_Wcol2 hPA_Φ21

  
  have hInj_Wcol2_0 : Set.InjOn Φ₂₁ {mkCubePt q 0 | q ∈ B_col2} := by
    refine hInj_Φ21.mono ?_
    rintro x ⟨q, hq, rfl⟩
    exact hMem_Wcol2 q 0 hq (by rw [abs_zero]; exact le_of_lt hε₀)

  obtain ⟨d_rim, h_touch, h_rim, M₀, idx_base, first_ring, last_ring,
      u_base, v_out, Δ_ring, W₁, hRingSpec⟩ :=
    collar_touching_ring_and_base_curves C₁ C₂ C₂_rim σ_side Φ₂₁ C₂_sub T₀
      hSimp_C1 hSimp_C2 hSimp_rim hComp_C2 hComp_rim hOpen_C2 hOpen_rim
      hC2_sub_rim hσ_side hComp_Bcol2 hInj_Wcol2_0 hImgC2_Φ21 hSign_Φ21 hBaseTri

  rcases hRingSpec with ⟨hd_rim_pos, hh_touch_pos, hh_rim_pos, hM0_ge3,
    hC2_sep_rim, _hh_rim_spec, hh_touch_spec, hSimp_W1, hLen_W1, hEdge_W1_C1, hW1_verts,
    hMono_ring, hBlock_ring, hFirst0_ring, hStep_ring, hLast_ring,
    _hInj_Δring, hRing_k, _hRing_iff, hBaseCurves⟩

  have hCB_ring : IsContigBlock C₂_sub.length M₀ idx_base first_ring last_ring :=
    ⟨hMono_ring, hBlock_ring, hFirst0_ring, hStep_ring, hLast_ring⟩

  
  let B_δ : ℝ := min (min (h_touch / 4) (h_rim / 4)) (min (η_in / 2) ((ρ_U1 / 12) * h_touch))
  have hB_δ_pos : 0 < B_δ :=
    lt_min (lt_min (by linarith) (by linarith))
      (lt_min (by linarith) (mul_pos (by linarith) hh_touch_pos))
  let δ₀ : ℝ := B_δ / 2
  have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; linarith
  have hδ₀_lt_B : δ₀ < B_δ := by dsimp [δ₀]; linarith
  have hB_le_min4 : B_δ ≤ min (h_touch / 4) (h_rim / 4) := min_le_left _ _
  have hB_le_η2 : B_δ ≤ η_in / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hB_le_ρht : B_δ ≤ (ρ_U1 / 12) * h_touch := le_trans (min_le_right _ _) (min_le_right _ _)
  have hδ₀_lt_η2 : δ₀ < η_in / 2 := lt_of_lt_of_le hδ₀_lt_B hB_le_η2
  have hδ₀_Ioo : δ₀ ∈ Set.Ioo (0 : ℝ) (min (h_touch / 4) (h_rim / 4)) :=
    ⟨hδ₀_pos, lt_of_lt_of_le hδ₀_lt_B hB_le_min4⟩
  have hδ₀_le_ρht : δ₀ ≤ (ρ_U1 / 12) * h_touch := le_of_lt (lt_of_lt_of_le hδ₀_lt_B hB_le_ρht)

  let K₀ : List (ℝ × ℝ) := List.ofFn (fun k : Fin M₀ =>
    let hv := σ_side * (Φ₂₁ (mkCubePt (v_out k) 0)) 2
    (1 - δ₀ / hv) • u_base k + (δ₀ / hv) • v_out k)
  let Γ₀ : List (ℝ × ℝ) := List.ofFn (fun k : Fin M₀ =>
    let hv := σ_side * (Φ₂₁ (mkCubePt (v_out k) 0)) 2
    let qk := (1 - δ₀ / hv) • u_base k + (δ₀ / hv) • v_out k
    ((Φ₂₁ (mkCubePt qk 0)) 0, (Φ₂₁ (mkCubePt qk 0)) 1))

  obtain ⟨hSimp_K0, hSimp_Γ0, hwRay_K0, _hEdge_K0, _hDisk_K0, hK0_sub_rim, hK0_verts_M0⟩ :=
    hBaseCurves δ₀ hδ₀_Ioo

  have hLen_K0 : K₀.length = M₀ := List.length_ofFn
  have hLen_Γ0 : Γ₀.length = M₀ := List.length_ofFn
  have hLen_K0Γ0 : K₀.length = Γ₀.length := hLen_K0.trans hLen_Γ0.symm
  have hK0_ge3 : 3 ≤ K₀.length := by omega
  have h0_K0 : 0 < K₀.length := by omega

  have hK0_verts : ∀ k : Fin K₀.length,
      K₀[k.val]'k.isLt ∈ B_col2 ∧
      Φ₂₁ (mkCubePt (K₀[k.val]'k.isLt) 0) =
        mkCubePt (Γ₀.getD k.val (0, 0)) (σ_side * δ₀) := by
    intro k
    have hk_M0 : k.val < M₀ := hLen_K0 ▸ k.isLt
    obtain ⟨hB, hΦ⟩ := hK0_verts_M0 ⟨k.val, hk_M0⟩
    rw [List.getD_eq_getElem K₀ (0, 0) k.isLt] at hB hΦ
    exact ⟨hB, hΦ⟩

  have hUbase_in_Bcol2 : ∀ k : Fin M₀, u_base k ∈ B_col2 := by
    intro k
    have hub_eq := (hRing_k k).1
    have hub_mem_sub : u_base k ∈ polyEdgeSet2D C₂_sub := by
      rw [hub_eq]
      exact Set.mem_iUnion.mpr ⟨idx_base k, left_mem_segment ℝ _ _⟩
    have hub_mem_C2 : u_base k ∈ polyEdgeSet2D C₂ := by
      rwa [← hBaseTri.2.1]
    exact ⟨Or.inr (hC2_sub_rim (Or.inl hub_mem_C2)), fun hInt => hInt.1 hub_mem_C2⟩

  have hK0_ubase_dist : ∀ k : Fin K₀.length,
      ‖mkCubePt (K₀[k.val]'k.isLt) 0 -
        mkCubePt (u_base ⟨k.val, hLen_K0 ▸ k.isLt⟩) 0‖ < ρ_U1 / 4 := by
    intro k
    let k0 : Fin M₀ := ⟨k.val, hLen_K0 ▸ k.isLt⟩
    let hv : ℝ := σ_side * (Φ₂₁ (mkCubePt (v_out k0) 0)) 2
    obtain ⟨_, hv_Bdiff, hΔ_mem, _, huv_sub, _⟩ := hRing_k k0
    have hv_vert : v_out k0 ∈ tri2Verts (Δ_ring k0) := huv_sub (Or.inr rfl)
    have hhv_ge : h_touch ≤ hv := hh_touch_spec (Δ_ring k0) hΔ_mem (v_out k0) hv_vert hv_Bdiff.2
    have hhv_pos : 0 < hv := lt_of_lt_of_le hh_touch_pos hhv_ge
    have hK0_eq : K₀[k.val]'k.isLt = u_base k0 + (δ₀ / hv) • (v_out k0 - u_base k0) := by
      have hget : K₀[k.val]'k.isLt =
          (1 - δ₀ / hv) • u_base k0 + (δ₀ / hv) • v_out k0 := by
        change (List.ofFn _)[k.val]'k.isLt = _
        rw [List.getElem_ofFn]
      rw [hget]
      ext <;> dsimp <;> ring
    rw [hK0_eq, hMk_smul_sub, norm_smul, Real.norm_of_nonneg (div_nonneg (le_of_lt hδ₀_pos) (le_of_lt hhv_pos))]
    have hchord : ‖mkCubePt (v_out k0 - u_base k0) 0‖ =
        ‖mkCubePt (v_out k0) 0 - mkCubePt (u_base k0) 0‖ := by
      congr 1
      ext i
      fin_cases i <;> simp [mkCubePt, BraidClosure.mkR3]
    rw [hchord]
    have hlt3 : ‖mkCubePt (v_out k0) 0 - mkCubePt (u_base k0) 0‖ < 3 :=
      hBcol2_chord_lt3 (v_out k0) hv_Bdiff.1 (u_base k0) (hUbase_in_Bcol2 k0)
    have hdiv_le : δ₀ / hv ≤ ρ_U1 / 12 := by
      rw [div_le_iff₀ hhv_pos]
      calc δ₀ ≤ (ρ_U1 / 12) * h_touch := hδ₀_le_ρht
        _ ≤ (ρ_U1 / 12) * hv := mul_le_mul_of_nonneg_left hhv_ge (by linarith)
    have hdiv_pos : 0 < δ₀ / hv := div_pos hδ₀_pos hhv_pos
    nlinarith

  
  obtain ⟨ε_raw, M_pos, owner_pos, first_pos, last_pos, Q_pos, G_pos,
      M_neg, owner_neg, first_neg, last_neg, Q_neg, G_neg,
      vDom_pos, vTgt_pos, ν_pos, vDom_neg, vTgt_neg, ν_neg,
      hε_raw_Ioo, hε_raw_le_δ5, hMpos_ge3, hMneg_ge3,
      hCont_Gpos, hCont_Gneg, hGpos_0δ, hGneg_0δ, hG_zero_all,
      hSimp_Γraw, hDisj_Γraw, hCov_Γraw, hKappa_all⟩ :=
    half_slab_wedge_cuts_and_sublevel_slices C₁ C₂ C₂_rim ε₀ σ_side Φ₂₁
      C₂_sub T₀ tets_pos tets_neg mainApex_pos mainApex_neg edgeFan_pos edgeFan_neg
      d_rim h_touch h_rim M₀ idx_base first_ring last_ring u_base v_out Δ_ring W₁ δ₀
      hSimp_C2 hSimp_rim hRim_sub hComp_C2 hComp_rim hOpen_C2 hOpen_rim
      hC2_sub_rim hε₀ hε₀_lt1 hσ_side hComp_Bcol2 hPA_Φ21 hInj_Φ21 hZero_C2
      hBaseTri hMesh_pos hMesh_neg
      ⟨hd_rim_pos, hh_touch_pos, hh_rim_pos, hM0_ge3, hC2_sep_rim, _hh_rim_spec,
       hh_touch_spec, hSimp_W1, hLen_W1, hEdge_W1_C1, hW1_verts,
       hMono_ring, hBlock_ring, hFirst0_ring, hStep_ring, hLast_ring,
       _hInj_Δring, hRing_k, _hRing_iff, hBaseCurves⟩
      hδ₀_Ioo

  
  obtain ⟨hW_dum_pos, hW_dum_neg, _⟩ :=
    hKappa_all 1 (Or.inl rfl) ε_raw ⟨hε_raw_Ioo.1, le_rfl⟩
  have hCB_pos : IsContigBlock K₀.length M_pos owner_pos first_pos last_pos :=
    ⟨hW_dum_pos.2.2.2.2.1, hW_dum_pos.2.2.2.2.2.1, hW_dum_pos.2.2.2.2.2.2.1,
     hW_dum_pos.2.2.2.2.2.2.2.1, hW_dum_pos.2.2.2.2.2.2.2.2.1⟩
  have hCB_neg : IsContigBlock K₀.length M_neg owner_neg first_neg last_neg :=
    ⟨hW_dum_neg.2.2.2.2.1, hW_dum_neg.2.2.2.2.2.1, hW_dum_neg.2.2.2.2.2.2.1,
     hW_dum_neg.2.2.2.2.2.2.2.1, hW_dum_neg.2.2.2.2.2.2.2.2.1⟩

  
  let owner_pos_Γ : Fin M_pos → Fin Γ₀.length := fun m => Fin.cast hLen_K0Γ0 (owner_pos m)
  let owner_neg_Γ : Fin M_neg → Fin Γ₀.length := fun m => Fin.cast hLen_K0Γ0 (owner_neg m)
  have hCB_pos_Γ : IsContigBlock Γ₀.length M_pos owner_pos_Γ
      (fun k => first_pos (Fin.cast hLen_K0Γ0.symm k))
      (fun k => last_pos (Fin.cast hLen_K0Γ0.symm k)) :=
    hCB_cast hLen_K0Γ0 hCB_pos
  have hCB_neg_Γ : IsContigBlock Γ₀.length M_neg owner_neg_Γ
      (fun k => first_neg (Fin.cast hLen_K0Γ0.symm k))
      (fun k => last_neg (Fin.cast hLen_K0Γ0.symm k)) :=
    hCB_cast hLen_K0Γ0 hCB_neg
  have hΓ0_ge3 : 3 ≤ Γ₀.length := hSimp_Γ0.1
  obtain ⟨hDichot_pos_Γ, hUniq_pos_Γ⟩ := hCB_trans hΓ0_ge3 hCB_pos_Γ
  obtain ⟨hDichot_neg_Γ, hUniq_neg_Γ⟩ := hCB_trans hΓ0_ge3 hCB_neg_Γ

  let m₀_pos : Fin M_pos := last_pos ⟨0, h0_K0⟩
  let m₀_neg : Fin M_neg := last_neg ⟨0, h0_K0⟩
  let mp1_m0_pos : Fin M_pos :=
    ⟨(m₀_pos.val + 1) % M_pos, Nat.mod_lt _ (Nat.zero_lt_of_lt m₀_pos.isLt)⟩
  let mp1_m0_neg : Fin M_neg :=
    ⟨(m₀_neg.val + 1) % M_neg, Nat.mod_lt _ (Nat.zero_lt_of_lt m₀_neg.isLt)⟩

  have hm0_pos_step := (hCB_step hCB_pos h0_K0 m₀_pos).2 ⟨0, h0_K0⟩ rfl
  have hm0_neg_step := (hCB_step hCB_neg h0_K0 m₀_neg).2 ⟨0, h0_K0⟩ rfl
  have hm0_pos_props : (owner_pos_Γ m₀_pos).val = 0 ∧
      (owner_pos_Γ mp1_m0_pos).val = 1 % Γ₀.length := by
    have hown0 : owner_pos m₀_pos = ⟨0, h0_K0⟩ :=
      ((hCB_pos.2.1 ⟨0, h0_K0⟩).2 m₀_pos).mpr ⟨(hCB_pos.2.1 ⟨0, h0_K0⟩).1, le_rfl⟩
    refine ⟨congrArg Fin.val hown0, ?_⟩
    change (owner_pos mp1_m0_pos).val = 1 % Γ₀.length
    rw [hm0_pos_step.2]
    change (0 + 1) % K₀.length = 1 % Γ₀.length
    rw [Nat.zero_add, hLen_K0Γ0]
  have hm0_neg_props : (owner_neg_Γ m₀_neg).val = 0 ∧
      (owner_neg_Γ mp1_m0_neg).val = 1 % Γ₀.length := by
    have hown0 : owner_neg m₀_neg = ⟨0, h0_K0⟩ :=
      ((hCB_neg.2.1 ⟨0, h0_K0⟩).2 m₀_neg).mpr ⟨(hCB_neg.2.1 ⟨0, h0_K0⟩).1, le_rfl⟩
    refine ⟨congrArg Fin.val hown0, ?_⟩
    change (owner_neg mp1_m0_neg).val = 1 % Γ₀.length
    rw [hm0_neg_step.2]
    change (0 + 1) % K₀.length = 1 % Γ₀.length
    rw [Nat.zero_add, hLen_K0Γ0]

  let Γ_zero : ℝ → List (ℝ × ℝ) := fun c =>
    List.ofFn (fun k : Fin M₀ =>
      let hv := σ_side * (Φ₂₁ (mkCubePt (v_out k) 0)) 2
      let qk := (1 - c / hv) • u_base k + (c / hv) • v_out k
      ((Φ₂₁ (mkCubePt qk 0)) 0, (Φ₂₁ (mkCubePt qk 0)) 1))

  obtain ⟨ε_nest, hε_nest_Ioc, κ, hκ_cases, hNest_raw⟩ :=
    planar_quad_winding_and_cramer_nesting.2
      Γ₀ δ₀ ε_raw M_pos M_neg owner_pos_Γ m₀_pos owner_neg_Γ m₀_neg G_pos G_neg Γ_zero
      hSimp_Γ0 hε_raw_Ioo.1 hMpos_ge3 hMneg_ge3 hCont_Gpos hCont_Gneg
      (fun m => ⟨hDichot_pos_Γ m, by
        rw [hGpos_0δ m]
        exact List.getD_eq_getElem Γ₀ (0, 0) (owner_pos_Γ m).isLt⟩)
      hUniq_pos_Γ hm0_pos_props
      (fun m => ⟨hDichot_neg_Γ m, by
        rw [hGneg_0δ m]
        exact List.getD_eq_getElem Γ₀ (0, 0) (owner_neg_Γ m).isLt⟩)
      hUniq_neg_Γ hm0_neg_props
      (fun c hc => by
        obtain ⟨hEq0, hEq1, hS, hEp, hWp, hEn, hWn⟩ := hG_zero_all c hc h0_K0
        refine ⟨hEq0, ?_, hS, hEp, hWp, hEn, hWn⟩
        have hfp : mp1_m0_pos = first_pos ⟨1 % K₀.length, Nat.mod_lt _ h0_K0⟩ := by
          simpa only [Nat.zero_add] using hm0_pos_step.1
        have hfn : mp1_m0_neg = first_neg ⟨1 % K₀.length, Nat.mod_lt _ h0_K0⟩ := by
          simpa only [Nat.zero_add] using hm0_neg_step.1
        change G_pos 0 c mp1_m0_pos = G_neg 0 c mp1_m0_neg
        rw [hfp, hfn]
        exact hEq1)
      hSimp_Γraw hDisj_Γraw

  
  let B_V : ℝ := 1 +
    (∑ m : Fin M_pos, ‖mkCubePt (vDom_pos κ m) 0‖) +
    (∑ m : Fin M_neg, ‖mkCubePt (vDom_neg κ m) 0‖)
  have hSum_pos_nonneg : 0 ≤ ∑ m : Fin M_pos, ‖mkCubePt (vDom_pos κ m) 0‖ :=
    Finset.sum_nonneg fun m _ => norm_nonneg _
  have hSum_neg_nonneg : 0 ≤ ∑ m : Fin M_neg, ‖mkCubePt (vDom_neg κ m) 0‖ :=
    Finset.sum_nonneg fun m _ => norm_nonneg _
  have hBV_pos : 0 < B_V := by dsimp [B_V]; linarith
  have hvDom_pos_le : ∀ m : Fin M_pos, ‖mkCubePt (vDom_pos κ m) 0‖ ≤ B_V := by
    intro m
    have hle : ‖mkCubePt (vDom_pos κ m) 0‖ ≤ ∑ i : Fin M_pos, ‖mkCubePt (vDom_pos κ i) 0‖ :=
      Finset.single_le_sum (f := fun i : Fin M_pos => ‖mkCubePt (vDom_pos κ i) 0‖)
        (fun i _ => norm_nonneg _) (Finset.mem_univ m)
    dsimp [B_V]
    linarith
  have hvDom_neg_le : ∀ m : Fin M_neg, ‖mkCubePt (vDom_neg κ m) 0‖ ≤ B_V := by
    intro m
    have hle : ‖mkCubePt (vDom_neg κ m) 0‖ ≤ ∑ i : Fin M_neg, ‖mkCubePt (vDom_neg κ i) 0‖ :=
      Finset.single_le_sum (f := fun i : Fin M_neg => ‖mkCubePt (vDom_neg κ i) 0‖)
        (fun i _ => norm_nonneg _) (Finset.mem_univ m)
    dsimp [B_V]
    linarith

  let ε₁ : ℝ := min ε_nest (min (ρ_U1 / 4) (ρ_U1 / (4 * B_V)))
  have hε₁_pos : 0 < ε₁ :=
    lt_min hε_nest_Ioc.1 (lt_min (by linarith) (div_pos hρ_U1_pos (by linarith)))
  have hε₁_le_nest : ε₁ ≤ ε_nest := min_le_left _ _
  have hε₁_le_ρ4 : ε₁ ≤ ρ_U1 / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε₁_le_ρBV : ε₁ ≤ ρ_U1 / (4 * B_V) := le_trans (min_le_right _ _) (min_le_right _ _)
  have hε₁_le_raw : ε₁ ≤ ε_raw := le_trans hε₁_le_nest hε_nest_Ioc.2
  have hε₁_Ioo : ε₁ ∈ Set.Ioo (0 : ℝ) ε₀ := ⟨hε₁_pos, lt_of_le_of_lt hε₁_le_raw hε_raw_Ioo.2⟩
  have hε₁_le_δ5 : ε₁ ≤ δ₀ / 5 := le_trans hε₁_le_raw hε_raw_le_δ5

  obtain ⟨hWedge_pos, hWedge_neg, hLin_pos, hLin_neg, hSlice_s6⟩ :=
    hKappa_all κ hκ_cases ε₁ ⟨hε₁_pos, hε₁_le_raw⟩

  
  have hC2sub_ge3 : 3 ≤ C₂_sub.length := hBaseTri.1.1
  have hW1_ge3 : 3 ≤ W₁.length := hSimp_W1.1
  have h0_W1 : 0 < W₁.length := by omega
  have hCB_ring_W1 : IsContigBlock W₁.length K₀.length
      (fun k => Fin.cast hLen_W1.symm (idx_base (Fin.cast hLen_K0 k)))
      (fun j => Fin.cast hLen_K0.symm (first_ring (Fin.cast hLen_W1 j)))
      (fun j => Fin.cast hLen_K0.symm (last_ring (Fin.cast hLen_W1 j))) :=
    hCB_cast2 hLen_W1.symm hLen_K0.symm hCB_ring

  have hCB_pos_W1 : IsContigBlock W₁.length M_pos
      (fun m => Fin.cast hLen_W1.symm (idx_base (Fin.cast hLen_K0 (owner_pos m))))
      (fun j => first_pos (Fin.cast hLen_K0.symm (first_ring (Fin.cast hLen_W1 j))))
      (fun j => last_pos (Fin.cast hLen_K0.symm (last_ring (Fin.cast hLen_W1 j)))) :=
    hCB_comp h0_W1 h0_K0 hCB_ring_W1 hCB_pos
  have hCB_neg_W1 : IsContigBlock W₁.length M_neg
      (fun m => Fin.cast hLen_W1.symm (idx_base (Fin.cast hLen_K0 (owner_neg m))))
      (fun j => first_neg (Fin.cast hLen_K0.symm (first_ring (Fin.cast hLen_W1 j))))
      (fun j => last_neg (Fin.cast hLen_K0.symm (last_ring (Fin.cast hLen_W1 j)))) :=
    hCB_comp h0_W1 h0_K0 hCB_ring_W1 hCB_neg

  
  have hSlice_U1_all : ∀ ε ∈ Set.Ioc (0 : ℝ) ε₁, ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      let Γ_sz : List (ℝ × ℝ) :=
        if 0 ≤ z then
          List.ofFn (fun m : Fin M_pos =>
            Γ₀.getD (owner_pos m).val (0, 0) + (ε * z) • vTgt_pos κ m)
        else
          List.ofFn (fun m : Fin M_neg =>
            Γ₀.getD (owner_neg m).val (0, 0) + (-ε * z) • vTgt_neg κ m)
      jordanDisk2D Γ_sz ⊆ U₁_in := by
    intro ε hε z hz Γ_sz
    obtain ⟨_, _, hSlice_eq, _, hSeam_pos, hSeam_neg⟩ := hSlice_s6 ε hε
    have habs_z : |z| ≤ 1 := abs_le.mpr hz
    have hε_pos : 0 < ε := hε.1
    have hε_le1 : ε ≤ ε₁ := hε.2
    have hεz_abs : |ε * z| ≤ ε₁ := by
      rw [abs_mul, abs_of_pos hε_pos]
      nlinarith [abs_nonneg z]
    have hεz_le_ε0 : |ε * z| ≤ ε₀ := le_trans hεz_abs (le_of_lt hε₁_Ioo.2)
    have hεz_le_ρ4 : |ε * z| ≤ ρ_U1 / 4 := le_trans hεz_abs hε₁_le_ρ4
    have hεz_BV_le : |ε * z| * B_V ≤ ρ_U1 / 4 := by
      calc |ε * z| * B_V ≤ ε₁ * B_V := mul_le_mul_of_nonneg_right hεz_abs (le_of_lt hBV_pos)
        _ ≤ (ρ_U1 / (4 * B_V)) * B_V := mul_le_mul_of_nonneg_right hε₁_le_ρBV (le_of_lt hBV_pos)
        _ = ρ_U1 / 4 := by field_simp [ne_of_gt hBV_pos]
    by_cases hz0 : 0 ≤ z
    · let f_K : Fin M_pos → ℝ × ℝ := fun m =>
        K₀[(owner_pos m).val]'(owner_pos m).isLt + (ε * z) • vDom_pos κ m
      let f_Γ : Fin M_pos → ℝ × ℝ := fun m =>
        Γ₀.getD (owner_pos m).val (0, 0) + (ε * z) • vTgt_pos κ m
      have hΓ_eq : Γ_sz = List.ofFn f_Γ := by dsimp [Γ_sz]; simp only [hz0, ↓reduceIte]; rfl
      rw [hΓ_eq]
      let P := List.ofFn f_Γ
      have hLen_P : P.length = M_pos := List.length_ofFn
      have hCB_P : IsContigBlock W₁.length P.length
          (fun i => Fin.cast hLen_W1.symm
            (idx_base (Fin.cast hLen_K0 (owner_pos (Fin.cast hLen_P i)))))
          (fun j => Fin.cast hLen_P.symm
            (first_pos (Fin.cast hLen_K0.symm (first_ring (Fin.cast hLen_W1 j)))))
          (fun j => Fin.cast hLen_P.symm
            (last_pos (Fin.cast hLen_K0.symm (last_ring (Fin.cast hLen_W1 j))))) :=
        hCB_cast2 rfl hLen_P.symm hCB_pos_W1
      obtain ⟨hDichot_P, hUniq_P⟩ := hCB_trans hW1_ge3 hCB_P
      refine planar_quad_winding_and_cramer_nesting.1 C₁ W₁ P U₁_in r_U1 _
        hSimp_C1 hSimp_W1 hEdge_W1_C1 hr_U1 hU1_nhd (by omega) hDichot_P hUniq_P ?_
      intro i
      let m : Fin M_pos := Fin.cast hLen_P i
      let k : Fin K₀.length := owner_pos m
      let k0 : Fin M₀ := Fin.cast hLen_K0 k
      let j_sub : Fin C₂_sub.length := idx_base k0
      let j_W1 : Fin W₁.length := Fin.cast hLen_W1.symm j_sub
      have hPi : P[i.val]'i.isLt = f_Γ m := by
        change (List.ofFn f_Γ)[i.val]'i.isLt = f_Γ m
        rw [List.getElem_ofFn]
        rfl
      have hq_edge : f_K m ∈ polyEdgeSet2D (List.ofFn f_K) := by
        let iK : Fin (List.ofFn f_K).length := ⟨m.val, by rw [List.length_ofFn]; exact m.isLt⟩
        refine Set.mem_iUnion.mpr ⟨iK, ?_⟩
        have hg0 : (List.ofFn f_K)[iK.val]'iK.isLt = f_K m := List.getElem_ofFn _
        rw [hg0]
        exact left_mem_segment ℝ _ _
      have hKs_pos : (if 0 ≤ z then List.ofFn f_K else
          List.ofFn (fun m' : Fin M_neg =>
            K₀[(owner_neg m').val]'(owner_neg m').isLt + (-ε * z) • vDom_neg κ m')) =
          List.ofFn f_K := by simp only [hz0, ↓reduceIte]
      have hq_Bcol2 : f_K m ∈ B_col2 := by
        have hedge := (hSlice_eq z hz).2
        dsimp only at hedge
        rw [hKs_pos] at hedge
        rw [hedge] at hq_edge
        exact hq_edge.1
      have hy1_W : mkCubePt (f_K m) (ε * z) ∈ W_col2 :=
        hMem_Wcol2 (f_K m) (ε * z) hq_Bcol2 hεz_le_ε0
      have hy2_W : mkCubePt (u_base k0) 0 ∈ W_col2 :=
        hMem_Wcol2 (u_base k0) 0 (hUbase_in_Bcol2 k0) (by rw [abs_zero]; exact le_of_lt hε₀)
      have hdist_y : ‖mkCubePt (f_K m) (ε * z) - mkCubePt (u_base k0) 0‖ < ρ_U1 := by
        have hsplit : mkCubePt (f_K m) (ε * z) - mkCubePt (u_base k0) 0 =
            (mkCubePt (f_K m) (ε * z) - mkCubePt (f_K m) 0) +
            ((mkCubePt (f_K m) 0 - mkCubePt (K₀[k.val]'k.isLt) 0) +
             (mkCubePt (K₀[k.val]'k.isLt) 0 - mkCubePt (u_base k0) 0)) := by abel
        rw [hsplit]
        have htri1 := norm_add_le (mkCubePt (f_K m) (ε * z) - mkCubePt (f_K m) 0)
          ((mkCubePt (f_K m) 0 - mkCubePt (K₀[k.val]'k.isLt) 0) +
           (mkCubePt (K₀[k.val]'k.isLt) 0 - mkCubePt (u_base k0) 0))
        have htri2 := norm_add_le (mkCubePt (f_K m) 0 - mkCubePt (K₀[k.val]'k.isLt) 0)
          (mkCubePt (K₀[k.val]'k.isLt) 0 - mkCubePt (u_base k0) 0)
        have hn1 : ‖mkCubePt (f_K m) (ε * z) - mkCubePt (f_K m) 0‖ ≤ ρ_U1 / 4 := by
          rw [hMk_z_norm]
          exact hεz_le_ρ4
        have hn2 : ‖mkCubePt (f_K m) 0 - mkCubePt (K₀[k.val]'k.isLt) 0‖ ≤ ρ_U1 / 4 := by
          dsimp only [f_K]
          rw [hMk_smul_sub, norm_smul, Real.norm_eq_abs]
          calc |ε * z| * ‖mkCubePt (vDom_pos κ m) 0‖
              ≤ |ε * z| * B_V := mul_le_mul_of_nonneg_left (hvDom_pos_le m) (abs_nonneg _)
            _ ≤ ρ_U1 / 4 := hεz_BV_le
        have hn3 : ‖mkCubePt (K₀[k.val]'k.isLt) 0 - mkCubePt (u_base k0) 0‖ < ρ_U1 / 4 :=
          hK0_ubase_dist k
        linarith
      have hΦ_le : ‖Φ₂₁ (mkCubePt (f_K m) (ε * z)) - Φ₂₁ (mkCubePt (u_base k0) 0)‖ ≤ r_U1 / 2 :=
        hρ_U1_spec _ hy1_W _ hy2_W hdist_y
      have hΦ_y1 : Φ₂₁ (mkCubePt (f_K m) (ε * z)) =
          mkCubePt (f_Γ m) (σ_side * (δ₀ + κ * ε * z)) := by
        have hs0 := hSeam_pos z ⟨hz0, hz.2⟩ m 0 ⟨le_rfl, zero_le_one⟩
        simpa only [sub_zero, one_smul, zero_smul, add_zero] using hs0
      have hΦ_y2 : Φ₂₁ (mkCubePt (u_base k0) 0) =
          mkCubePt (W₁[j_W1.val]'j_W1.isLt) 0 := by
        rw [(hRing_k k0).1, hW1_verts j_sub]
        rw [← List.getD_eq_getElem W₁ (0, 0) j_W1.isLt]
        rfl
      rw [hPi]
      calc ‖mkCubePt (f_Γ m) 0 - mkCubePt (W₁[j_W1.val]'j_W1.isLt) 0‖
          = ‖mkCubePt ((Φ₂₁ (mkCubePt (f_K m) (ε * z))) 0,
              (Φ₂₁ (mkCubePt (f_K m) (ε * z))) 1) 0 -
            mkCubePt ((Φ₂₁ (mkCubePt (u_base k0) 0)) 0,
              (Φ₂₁ (mkCubePt (u_base k0) 0)) 1) 0‖ := by
            rw [hΦ_y1, hΦ_y2, hMk_0, hMk_1, hMk_0, hMk_1]
        _ ≤ ‖Φ₂₁ (mkCubePt (f_K m) (ε * z)) - Φ₂₁ (mkCubePt (u_base k0) 0)‖ :=
            hProj_norm_le _ _
        _ ≤ r_U1 / 2 := hΦ_le
    · have hz_le0 : z ≤ 0 := le_of_not_ge hz0
      let f_K : Fin M_neg → ℝ × ℝ := fun m =>
        K₀[(owner_neg m).val]'(owner_neg m).isLt + (-ε * z) • vDom_neg κ m
      let f_Γ : Fin M_neg → ℝ × ℝ := fun m =>
        Γ₀.getD (owner_neg m).val (0, 0) + (-ε * z) • vTgt_neg κ m
      have hΓ_eq : Γ_sz = List.ofFn f_Γ := by dsimp [Γ_sz]; simp only [hz0, ↓reduceIte]; rfl
      rw [hΓ_eq]
      let P := List.ofFn f_Γ
      have hLen_P : P.length = M_neg := List.length_ofFn
      have hCB_P : IsContigBlock W₁.length P.length
          (fun i => Fin.cast hLen_W1.symm
            (idx_base (Fin.cast hLen_K0 (owner_neg (Fin.cast hLen_P i)))))
          (fun j => Fin.cast hLen_P.symm
            (first_neg (Fin.cast hLen_K0.symm (first_ring (Fin.cast hLen_W1 j)))))
          (fun j => Fin.cast hLen_P.symm
            (last_neg (Fin.cast hLen_K0.symm (last_ring (Fin.cast hLen_W1 j))))) :=
        hCB_cast2 rfl hLen_P.symm hCB_neg_W1
      obtain ⟨hDichot_P, hUniq_P⟩ := hCB_trans hW1_ge3 hCB_P
      refine planar_quad_winding_and_cramer_nesting.1 C₁ W₁ P U₁_in r_U1 _
        hSimp_C1 hSimp_W1 hEdge_W1_C1 hr_U1 hU1_nhd (by omega) hDichot_P hUniq_P ?_
      intro i
      let m : Fin M_neg := Fin.cast hLen_P i
      let k : Fin K₀.length := owner_neg m
      let k0 : Fin M₀ := Fin.cast hLen_K0 k
      let j_sub : Fin C₂_sub.length := idx_base k0
      let j_W1 : Fin W₁.length := Fin.cast hLen_W1.symm j_sub
      have hPi : P[i.val]'i.isLt = f_Γ m := by
        change (List.ofFn f_Γ)[i.val]'i.isLt = f_Γ m
        rw [List.getElem_ofFn]
        rfl
      have hq_edge : f_K m ∈ polyEdgeSet2D (List.ofFn f_K) := by
        let iK : Fin (List.ofFn f_K).length := ⟨m.val, by rw [List.length_ofFn]; exact m.isLt⟩
        refine Set.mem_iUnion.mpr ⟨iK, ?_⟩
        have hg0 : (List.ofFn f_K)[iK.val]'iK.isLt = f_K m := List.getElem_ofFn _
        rw [hg0]
        exact left_mem_segment ℝ _ _
      have hKs_neg : (if 0 ≤ z then
          List.ofFn (fun m' : Fin M_pos =>
            K₀[(owner_pos m').val]'(owner_pos m').isLt + (ε * z) • vDom_pos κ m')
          else List.ofFn f_K) = List.ofFn f_K := by simp only [hz0, ↓reduceIte]
      have hq_Bcol2 : f_K m ∈ B_col2 := by
        have hedge := (hSlice_eq z hz).2
        dsimp only at hedge
        rw [hKs_neg] at hedge
        rw [hedge] at hq_edge
        exact hq_edge.1
      have hy1_W : mkCubePt (f_K m) (ε * z) ∈ W_col2 :=
        hMem_Wcol2 (f_K m) (ε * z) hq_Bcol2 hεz_le_ε0
      have hy2_W : mkCubePt (u_base k0) 0 ∈ W_col2 :=
        hMem_Wcol2 (u_base k0) 0 (hUbase_in_Bcol2 k0) (by rw [abs_zero]; exact le_of_lt hε₀)
      have hneg_abs : |-ε * z| = |ε * z| := by
        rw [show -ε * z = -(ε * z) by ring, abs_neg]
      have hdist_y : ‖mkCubePt (f_K m) (ε * z) - mkCubePt (u_base k0) 0‖ < ρ_U1 := by
        have hsplit : mkCubePt (f_K m) (ε * z) - mkCubePt (u_base k0) 0 =
            (mkCubePt (f_K m) (ε * z) - mkCubePt (f_K m) 0) +
            ((mkCubePt (f_K m) 0 - mkCubePt (K₀[k.val]'k.isLt) 0) +
             (mkCubePt (K₀[k.val]'k.isLt) 0 - mkCubePt (u_base k0) 0)) := by abel
        rw [hsplit]
        have htri1 := norm_add_le (mkCubePt (f_K m) (ε * z) - mkCubePt (f_K m) 0)
          ((mkCubePt (f_K m) 0 - mkCubePt (K₀[k.val]'k.isLt) 0) +
           (mkCubePt (K₀[k.val]'k.isLt) 0 - mkCubePt (u_base k0) 0))
        have htri2 := norm_add_le (mkCubePt (f_K m) 0 - mkCubePt (K₀[k.val]'k.isLt) 0)
          (mkCubePt (K₀[k.val]'k.isLt) 0 - mkCubePt (u_base k0) 0)
        have hn1 : ‖mkCubePt (f_K m) (ε * z) - mkCubePt (f_K m) 0‖ ≤ ρ_U1 / 4 := by
          rw [hMk_z_norm]
          exact hεz_le_ρ4
        have hn2 : ‖mkCubePt (f_K m) 0 - mkCubePt (K₀[k.val]'k.isLt) 0‖ ≤ ρ_U1 / 4 := by
          dsimp only [f_K]
          rw [hMk_smul_sub, norm_smul, Real.norm_eq_abs, hneg_abs]
          calc |ε * z| * ‖mkCubePt (vDom_neg κ m) 0‖
              ≤ |ε * z| * B_V := mul_le_mul_of_nonneg_left (hvDom_neg_le m) (abs_nonneg _)
            _ ≤ ρ_U1 / 4 := hεz_BV_le
        have hn3 : ‖mkCubePt (K₀[k.val]'k.isLt) 0 - mkCubePt (u_base k0) 0‖ < ρ_U1 / 4 :=
          hK0_ubase_dist k
        linarith
      have hΦ_le : ‖Φ₂₁ (mkCubePt (f_K m) (ε * z)) - Φ₂₁ (mkCubePt (u_base k0) 0)‖ ≤ r_U1 / 2 :=
        hρ_U1_spec _ hy1_W _ hy2_W hdist_y
      have hΦ_y1 : Φ₂₁ (mkCubePt (f_K m) (ε * z)) =
          mkCubePt (f_Γ m) (σ_side * (δ₀ + κ * ε * z)) := by
        have hs0 := hSeam_neg z ⟨hz.1, hz_le0⟩ m 0 ⟨le_rfl, zero_le_one⟩
        simpa only [sub_zero, one_smul, zero_smul, add_zero] using hs0
      have hΦ_y2 : Φ₂₁ (mkCubePt (u_base k0) 0) =
          mkCubePt (W₁[j_W1.val]'j_W1.isLt) 0 := by
        rw [(hRing_k k0).1, hW1_verts j_sub]
        rw [← List.getD_eq_getElem W₁ (0, 0) j_W1.isLt]
        rfl
      rw [hPi]
      calc ‖mkCubePt (f_Γ m) 0 - mkCubePt (W₁[j_W1.val]'j_W1.isLt) 0‖
          = ‖mkCubePt ((Φ₂₁ (mkCubePt (f_K m) (ε * z))) 0,
              (Φ₂₁ (mkCubePt (f_K m) (ε * z))) 1) 0 -
            mkCubePt ((Φ₂₁ (mkCubePt (u_base k0) 0)) 0,
              (Φ₂₁ (mkCubePt (u_base k0) 0)) 1) 0‖ := by
            rw [hΦ_y1, hΦ_y2, hMk_0, hMk_1, hMk_0, hMk_1]
        _ ≤ ‖Φ₂₁ (mkCubePt (f_K m) (ε * z)) - Φ₂₁ (mkCubePt (u_base k0) 0)‖ :=
            hProj_norm_le _ _
        _ ≤ r_U1 / 2 := hΦ_le

  
  have hΓ0_sub_U1 : jordanDisk2D Γ₀ ⊆ U₁_in := by
    have h0_sub := hSlice_U1_all ε₁ ⟨hε₁_pos, le_rfl⟩ 0 ⟨by norm_num, by norm_num⟩
    dsimp only at h0_sub
    simp only [le_refl, ↓reduceIte] at h0_sub
    have hList_eq : List.ofFn (fun m : Fin M_pos =>
        Γ₀.getD (owner_pos m).val (0, 0) + (ε₁ * 0) • vTgt_pos κ m) =
      List.ofFn (fun m : Fin M_pos => Γ₀[(owner_pos_Γ m).val]'(owner_pos_Γ m).isLt) := by
      congr 1
      funext m
      rw [mul_zero, zero_smul, add_zero]
      exact List.getD_eq_getElem Γ₀ (0, 0) (owner_pos_Γ m).isLt
    rw [hList_eq] at h0_sub
    have hRep := (hCB_rep_jordan Γ₀ M_pos owner_pos_Γ
      (fun k => first_pos (Fin.cast hLen_K0Γ0.symm k))
      (fun k => last_pos (Fin.cast hLen_K0Γ0.symm k)) hΓ0_ge3 hCB_pos_Γ).2.2
    rwa [hRep] at h0_sub

  
  refine ⟨δ₀, ε₁, d_rim, κ, K₀, Γ₀,
    M_pos, owner_pos, first_pos, last_pos, vDom_pos κ, vTgt_pos κ, ν_pos κ,
    M_neg, owner_neg, first_neg, last_neg, vDom_neg κ, vTgt_neg κ, ν_neg κ,
    hδ₀_pos, hδ₀_lt_η2, hε₁_Ioo, hε₁_le_δ5, hd_rim_pos, hC2_sep_rim, hκ_cases,
    hSimp_K0, hSimp_Γ0, hLen_K0Γ0, hwRay_K0, hK0_sub_rim, hΓ0_sub_U1, hK0_verts,
    hWedge_pos, hWedge_neg, ?_⟩

  intro ε hε
  obtain ⟨hBdry_C2, hRim_gt, hSlice_eq, hClos, hSeam_pos, hSeam_neg⟩ := hSlice_s6 ε hε
  refine ⟨hBdry_C2, hRim_gt, ?_, hClos, hSeam_pos, hSeam_neg, ?_⟩
  · intro z hz
    exact ⟨(hSlice_eq z hz).1, (hSlice_eq z hz).2, hSlice_U1_all ε hε z hz⟩
  · 
    intro z_x hzx y hy_cube hyB hy_cut hzx_ne hht_eq
    have hε_pos : 0 < ε := hε.1
    have hε_le_nest : ε ≤ ε_nest := le_trans hε.2 hε₁_le_nest
    have hε_le_raw : ε ≤ ε_raw := le_trans hε.2 hε₁_le_raw
    let s_x : ℝ := ε * z_x
    let s_y : ℝ := ε * (y 2)
    let c : ℝ := δ₀ + κ * s_x
    have hy2_Icc : y 2 ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (hy_cube 2)
    have hsx_nest : s_x ∈ Set.Icc (-ε_nest) ε_nest := by
      dsimp [s_x]
      exact ⟨by nlinarith [hzx.1], by nlinarith [hzx.2]⟩
    have hsy_nest : s_y ∈ Set.Icc (-ε_nest) ε_nest := by
      dsimp [s_y]
      exact ⟨by nlinarith [hy2_Icc.1], by nlinarith [hy2_Icc.2]⟩
    have hc_nest : c ∈ Set.Icc (δ₀ - ε_nest) (δ₀ + ε_nest) := by
      dsimp [c]
      rcases hκ_cases with rfl | rfl
      · exact ⟨by linarith [hsx_nest.1], by linarith [hsx_nest.2]⟩
      · exact ⟨by linarith [hsx_nest.2], by linarith [hsx_nest.1]⟩
    have hsy_raw : s_y ∈ Set.Icc (-ε_raw) ε_raw :=
      ⟨le_trans (neg_le_neg hε_nest_Ioc.2) hsy_nest.1, le_trans hsy_nest.2 hε_nest_Ioc.2⟩
    have hc_raw : c ∈ Set.Icc (δ₀ - ε_raw) (δ₀ + ε_raw) :=
      ⟨by linarith [hc_nest.1, hε_nest_Ioc.2], by linarith [hc_nest.2, hε_nest_Ioc.2]⟩
    have hcut_eq : collarCutHeight Φ₂₁ σ_side κ ε y = δ₀ + κ * s_x - κ * s_y := by
      unfold collarCutHeight
      rw [hht_eq]
      dsimp [s_x, s_y]
      ring
    have hκ_le : κ * s_y ≤ κ * s_x := by linarith [hy_cut, hcut_eq]
    have hsx_ne_sy : s_x ≠ s_y := fun heq => hzx_ne (mul_left_cancel₀ (ne_of_gt hε_pos) heq)
    have hκ_ne : κ * s_y ≠ κ * s_x := by
      rcases hκ_cases with rfl | rfl
      · intro h; exact hsx_ne_sy (by linarith)
      · intro h; exact hsx_ne_sy (by linarith)
    have hκ_lt : κ * s_y < κ * s_x := lt_of_le_of_ne hκ_le hκ_ne
    have hNest_xy := hNest_raw c hc_nest s_x hsx_nest s_y hsy_nest hκ_lt
    have hSlice_eq_raw :
        (if 0 ≤ z_x then
          List.ofFn (fun m : Fin M_pos =>
            Γ₀.getD (owner_pos m).val (0, 0) + (ε * z_x) • vTgt_pos κ m)
        else
          List.ofFn (fun m : Fin M_neg =>
            Γ₀.getD (owner_neg m).val (0, 0) + (-ε * z_x) • vTgt_neg κ m)) =
        (if 0 ≤ s_x then List.ofFn (G_pos s_x c) else List.ofFn (G_neg s_x c)) := by
      by_cases hzx0 : 0 ≤ z_x
      · have hsx0 : 0 ≤ s_x := mul_nonneg (le_of_lt hε_pos) hzx0
        have hsx_Icc : s_x ∈ Set.Icc (0 : ℝ) ε₁ := ⟨hsx0, by dsimp [s_x]; nlinarith [hzx.2, hε.2]⟩
        simp only [hzx0, hsx0, ↓reduceIte]
        congr 1
        funext m
        exact (hLin_pos s_x hsx_Icc m).2
      · have hsx_neg : ¬ (0 ≤ s_x) := fun hsx0 =>
          hzx0 (nonneg_of_mul_nonneg_right hsx0 hε_pos)
        have hsx_Icc : s_x ∈ Set.Icc (-ε₁) 0 :=
          ⟨by dsimp [s_x]; nlinarith [hzx.1, hε.2], le_of_not_ge hsx_neg⟩
        simp only [hzx0, hsx_neg, ↓reduceIte]
        congr 1
        funext m
        rw [show -ε * z_x = -s_x by dsimp [s_x]; ring]
        exact (hLin_neg s_x hsx_Icc m).2
    have hScale_y : scaleZ3 ε y = mkCubePt (y 0, y 1) s_y := (hMk_scale ε y).symm
    have hy_in_edge : ((Φ₂₁ (scaleZ3 ε y)) 0, (Φ₂₁ (scaleZ3 ε y)) 1) ∈
        polyEdgeSet2D (if 0 ≤ s_y then List.ofFn (G_pos s_y c) else List.ofFn (G_neg s_y c)) := by
      have hht_c : σ_side * (Φ₂₁ (mkCubePt (y 0, y 1) s_y)) 2 = c := by
        rw [← hScale_y, hht_eq]
        dsimp [c, s_x]
        ring
      rw [hScale_y]
      exact hCov_Γraw c hc_raw s_y hsy_raw (y 0, y 1) hyB hht_c
    intro hInDisk
    dsimp only at hInDisk
    rw [hSlice_eq_raw] at hInDisk
    exact (hNest_xy hInDisk).1 hy_in_edge


theorem tet3_slab_bary_and_trapezoid_seam : TetBarySpec ∧
    (∀ (A₀ B₀ C₀ D₁ A₀' B₀' C₀' D₁' : ℝ × ℝ) (z₀ slope : ℝ),
      let Td : Tet3 := (mkCubePt A₀ 0, mkCubePt B₀ 0, mkCubePt C₀ 0, mkCubePt D₁ 1)
      let Tt : Tet3 := (mkCubePt A₀' z₀, mkCubePt B₀' z₀, mkCubePt C₀' z₀, mkCubePt D₁' (z₀ + slope))
      tetDet Td = det2D (B₀ - A₀) (C₀ - A₀) ∧
      tetDet Tt = slope * det2D (B₀' - A₀') (C₀' - A₀') ∧
      (0 < tetDet Td →
        (∀ x : R3, (tetAffineMap Td Tt x) 2 = z₀ + slope * (x 2)) ∧
        (∀ x ∈ polyCellSet (tetCell Td), x 2 ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : ℝ × ℝ,
          (mkCubePt p t ∈ polyCellSet (tetCell Td) ↔
            ∃ β₀ β₁ β₂ : ℝ, 0 ≤ β₀ ∧ 0 ≤ β₁ ∧ 0 ≤ β₂ ∧ β₀ + β₁ + β₂ = 1 ∧
              p = β₀ • ((1 - t) • A₀ + t • D₁) +
                  β₁ • ((1 - t) • B₀ + t • D₁) +
                  β₂ • ((1 - t) • C₀ + t • D₁)) ∧
          (∀ β₀ β₁ β₂ : ℝ, β₀ + β₁ + β₂ = 1 →
            tetAffineMap Td Tt
              (mkCubePt (β₀ • ((1 - t) • A₀ + t • D₁) +
                         β₁ • ((1 - t) • B₀ + t • D₁) +
                         β₂ • ((1 - t) • C₀ + t • D₁)) t) =
              mkCubePt (β₀ • ((1 - t) • A₀' + t • D₁') +
                        β₁ • ((1 - t) • B₀' + t • D₁') +
                        β₂ • ((1 - t) • C₀' + t • D₁')) (z₀ + slope * t))))) ∧
    (∀ (A₀ B₀ C₁ D₁ A₀' B₀' C₁' D₁' : ℝ × ℝ) (z₀ slope : ℝ),
      let Td : Tet3 := (mkCubePt A₀ 0, mkCubePt B₀ 0, mkCubePt C₁ 1, mkCubePt D₁ 1)
      let Tt : Tet3 := (mkCubePt A₀' z₀, mkCubePt B₀' z₀, mkCubePt C₁' (z₀ + slope), mkCubePt D₁' (z₀ + slope))
      tetDet Td = det2D (B₀ - A₀) (C₁ - D₁) ∧
      tetDet Tt = slope * det2D (B₀' - A₀') (C₁' - D₁') ∧
      (0 < tetDet Td →
        (∀ x : R3, (tetAffineMap Td Tt x) 2 = z₀ + slope * (x 2)) ∧
        (∀ x ∈ polyCellSet (tetCell Td), x 2 ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ p : ℝ × ℝ,
          mkCubePt p 0 ∈ polyCellSet (tetCell Td) ↔
            ∃ β ∈ Set.Icc (0 : ℝ) 1, p = (1 - β) • A₀ + β • B₀ ∧
              tetAffineMap Td Tt (mkCubePt p 0) = mkCubePt ((1 - β) • A₀' + β • B₀') z₀) ∧
        (∀ p : ℝ × ℝ,
          mkCubePt p 1 ∈ polyCellSet (tetCell Td) ↔
            ∃ β ∈ Set.Icc (0 : ℝ) 1, p = (1 - β) • C₁ + β • D₁ ∧
              tetAffineMap Td Tt (mkCubePt p 1) = mkCubePt ((1 - β) • C₁' + β • D₁') (z₀ + slope)) ∧
        (∀ t ∈ Set.Ioo (0 : ℝ) 1,
          let Q₀₀ := (1 - t) • A₀ + t • D₁
          let Q₁₀ := (1 - t) • B₀ + t • D₁
          let Q₁₁ := (1 - t) • B₀ + t • C₁
          let Q₀₁ := (1 - t) • A₀ + t • C₁
          let Q₀₀' := (1 - t) • A₀' + t • D₁'
          let Q₁₀' := (1 - t) • B₀' + t • D₁'
          let Q₁₁' := (1 - t) • B₀' + t • C₁'
          let Q₀₁' := (1 - t) • A₀' + t • C₁'
          det2D (Q₁₀ - Q₀₀) (Q₁₁ - Q₀₀) = t * (1 - t) * det2D (B₀ - A₀) (C₁ - D₁) ∧
          det2D (Q₁₁ - Q₀₀) (Q₀₁ - Q₀₀) = t * (1 - t) * det2D (B₀ - A₀) (C₁ - D₁) ∧
          (∀ p : ℝ × ℝ,
            mkCubePt p t ∈ polyCellSet (tetCell Td) ↔
              p ∈ triHull2D (Q₀₀, Q₁₀, Q₁₁) ∪ triHull2D (Q₀₀, Q₁₁, Q₀₁)) ∧
          (∀ β₀ β₁ β₂ : ℝ, β₀ + β₁ + β₂ = 1 →
            tetAffineMap Td Tt (mkCubePt (β₀ • Q₀₀ + β₁ • Q₁₀ + β₂ • Q₁₁) t) =
              mkCubePt (β₀ • Q₀₀' + β₁ • Q₁₀' + β₂ • Q₁₁') (z₀ + slope * t) ∧
            tetAffineMap Td Tt (mkCubePt (β₀ • Q₀₀ + β₁ • Q₁₁ + β₂ • Q₀₁) t) =
              mkCubePt (β₀ • Q₀₀' + β₁ • Q₁₁' + β₂ • Q₀₁') (z₀ + slope * t))))) ∧
    (∀ (A₀ B₁ C₁ D₁ A₀' B₁' C₁' D₁' : ℝ × ℝ) (z₀ slope : ℝ),
      let Td : Tet3 := (mkCubePt A₀ 0, mkCubePt B₁ 1, mkCubePt C₁ 1, mkCubePt D₁ 1)
      let Tt : Tet3 := (mkCubePt A₀' z₀, mkCubePt B₁' (z₀ + slope), mkCubePt C₁' (z₀ + slope), mkCubePt D₁' (z₀ + slope))
      tetDet Td = det2D (C₁ - B₁) (D₁ - B₁) ∧
      tetDet Tt = slope * det2D (C₁' - B₁') (D₁' - B₁') ∧
      (0 < tetDet Td →
        (∀ x : R3, (tetAffineMap Td Tt x) 2 = z₀ + slope * (x 2)) ∧
        (∀ x ∈ polyCellSet (tetCell Td), x 2 ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ p : ℝ × ℝ,
          mkCubePt p 0 ∈ polyCellSet (tetCell Td) ↔
            p = A₀ ∧ tetAffineMap Td Tt (mkCubePt p 0) = mkCubePt A₀' z₀) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : ℝ × ℝ,
          (mkCubePt p t ∈ polyCellSet (tetCell Td) ↔
            ∃ β₀ β₁ β₂ : ℝ, 0 ≤ β₀ ∧ 0 ≤ β₁ ∧ 0 ≤ β₂ ∧ β₀ + β₁ + β₂ = 1 ∧
              p = β₀ • ((1 - t) • A₀ + t • B₁) +
                  β₁ • ((1 - t) • A₀ + t • C₁) +
                  β₂ • ((1 - t) • A₀ + t • D₁)) ∧
          (∀ β₀ β₁ β₂ : ℝ, β₀ + β₁ + β₂ = 1 →
            tetAffineMap Td Tt
              (mkCubePt (β₀ • ((1 - t) • A₀ + t • B₁) +
                         β₁ • ((1 - t) • A₀ + t • C₁) +
                         β₂ • ((1 - t) • A₀ + t • D₁)) t) =
              mkCubePt (β₀ • ((1 - t) • A₀' + t • B₁') +
                        β₁ • ((1 - t) • A₀' + t • C₁') +
                        β₂ • ((1 - t) • A₀' + t • D₁')) (z₀ + slope * t))))) ∧
    (∀ (A₀ B₀ A₁ B₁ A₀' B₀' A₁' B₁' : ℝ × ℝ) (μ z₀ slope : ℝ) (diagA : Bool),
      0 < μ →
      B₁ - A₁ = μ • (B₀ - A₀) →
      B₁' - A₁' = μ • (B₀' - A₀') →
      let P_pos := (2 / 3 : ℝ) • A₁ + (1 / 3 : ℝ) • B₁
      let P_neg := (1 / 3 : ℝ) • A₁ + (2 / 3 : ℝ) • B₁
      let P_pos' := (2 / 3 : ℝ) • A₁' + (1 / 3 : ℝ) • B₁'
      let P_neg' := (1 / 3 : ℝ) • A₁' + (2 / 3 : ℝ) • B₁'
      let panels : List ((R3 × R3 × R3) × (R3 × R3 × R3)) :=
        [((mkCubePt A₀ 0, mkCubePt A₁ 1, mkCubePt P_pos 1),
          (mkCubePt A₀' z₀, mkCubePt A₁' (z₀ + slope), mkCubePt P_pos' (z₀ + slope))),
         ((mkCubePt B₀ 0, mkCubePt P_neg 1, mkCubePt B₁ 1),
          (mkCubePt B₀' z₀, mkCubePt P_neg' (z₀ + slope), mkCubePt B₁' (z₀ + slope)))] ++
        (if diagA then
          [((mkCubePt A₀ 0, mkCubePt P_pos 1, mkCubePt P_neg 1),
            (mkCubePt A₀' z₀, mkCubePt P_pos' (z₀ + slope), mkCubePt P_neg' (z₀ + slope))),
           ((mkCubePt A₀ 0, mkCubePt B₀ 0, mkCubePt P_neg 1),
            (mkCubePt A₀' z₀, mkCubePt B₀' z₀, mkCubePt P_neg' (z₀ + slope)))]
         else
          [((mkCubePt A₀ 0, mkCubePt B₀ 0, mkCubePt P_pos 1),
            (mkCubePt A₀' z₀, mkCubePt B₀' z₀, mkCubePt P_pos' (z₀ + slope))),
           ((mkCubePt B₀ 0, mkCubePt P_pos 1, mkCubePt P_neg 1),
            (mkCubePt B₀' z₀, mkCubePt P_pos' (z₀ + slope), mkCubePt P_neg' (z₀ + slope)))])
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ α ∈ Set.Icc (0 : ℝ) 1,
        ∃ pan ∈ panels, ∃ c₀ c₁ c₂ : ℝ,
          0 ≤ c₀ ∧ 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ c₀ + c₁ + c₂ = 1 ∧
          mkCubePt ((1 - α) • ((1 - t) • A₀ + t • A₁) + α • ((1 - t) • B₀ + t • B₁)) t =
            c₀ • pan.1.1 + c₁ • pan.1.2.1 + c₂ • pan.1.2.2 ∧
          mkCubePt ((1 - α) • ((1 - t) • A₀' + t • A₁') + α • ((1 - t) • B₀' + t • B₁'))
              (z₀ + slope * t) =
            c₀ • pan.2.1 + c₁ • pan.2.2.1 + c₂ • pan.2.2.2) ∧
    (∀ (X : Set R3) (cells : List PolyCell3) (F : R3 → R3),
      (IsPolyCellPartition X cells →
        IsPolyCellPartition (reflectZ ⁻¹' X) (cells.map reflectZPolyCell)) ∧
      (IsPiecewiseAffineMapOn X F →
        IsPiecewiseAffineMapOn (reflectZ ⁻¹' X) (fun x => F (reflectZ x)))) :=
by
  have hAdd_i : ∀ (a b : R3) (i : Fin 3), (a + b) i = a i + b i := fun _ _ _ => rfl
  have hSub_i : ∀ (a b : R3) (i : Fin 3), (a - b) i = a i - b i := fun _ _ _ => rfl
  have hSmul_i : ∀ (r : ℝ) (a : R3) (i : Fin 3), (r • a) i = r * a i := fun _ _ _ => rfl
  have hMkR3_0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
  have hMkR3_1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
  have hMkR3_2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl
  have hMk_0 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 0 = p.1 := fun _ _ => rfl
  have hMk_1 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 1 = p.2 := fun _ _ => rfl
  have hMk_2 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 2 = z := fun _ _ => rfl

  have hR3_ext : ∀ {a b : R3}, a 0 = b 0 → a 1 = b 1 → a 2 = b 2 → a = b := by
    intro a b h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

  have hInner : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    ring

  have hMk_lin3 : ∀ (c₀ c₁ c₂ : ℝ) (p₀ p₁ p₂ : ℝ × ℝ) (z₀ z₁ z₂ : ℝ),
      c₀ • mkCubePt p₀ z₀ + c₁ • mkCubePt p₁ z₁ + c₂ • mkCubePt p₂ z₂ =
        mkCubePt (c₀ • p₀ + c₁ • p₁ + c₂ • p₂) (c₀ * z₀ + c₁ * z₁ + c₂ * z₂) := by
    intro c₀ c₁ c₂ p₀ p₁ p₂ z₀ z₁ z₂
    refine hR3_ext ?_ ?_ ?_ <;>
      simp only [hAdd_i, hSmul_i, hMk_0, hMk_1, hMk_2,
        Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]

  have hMk_lin4 : ∀ (b₀ b₁ b₂ b₃ : ℝ) (p₀ p₁ p₂ p₃ : ℝ × ℝ) (z₀ z₁ z₂ z₃ : ℝ),
      b₀ • mkCubePt p₀ z₀ + b₁ • mkCubePt p₁ z₁ + b₂ • mkCubePt p₂ z₂ + b₃ • mkCubePt p₃ z₃ =
        mkCubePt (b₀ • p₀ + b₁ • p₁ + b₂ • p₂ + b₃ • p₃)
                 (b₀ * z₀ + b₁ * z₁ + b₂ * z₂ + b₃ * z₃) := by
    intro b₀ b₁ b₂ b₃ p₀ p₁ p₂ p₃ z₀ z₁ z₂ z₃
    refine hR3_ext ?_ ?_ ?_ <;>
      simp only [hAdd_i, hSmul_i, hMk_0, hMk_1, hMk_2,
        Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]

  have hMk_inj : ∀ {p₁ p₂ : ℝ × ℝ} {z₁ z₂ : ℝ},
      mkCubePt p₁ z₁ = mkCubePt p₂ z₂ → p₁ = p₂ ∧ z₁ = z₂ := by
    intro p₁ p₂ z₁ z₂ h
    refine ⟨Prod.ext ?_ ?_, ?_⟩
    · simpa only [hMk_0] using congrArg (fun v : R3 => v 0) h
    · simpa only [hMk_1] using congrArg (fun v : R3 => v 1) h
    · simpa only [hMk_2] using congrArg (fun v : R3 => v 2) h

  have hTriHull_iff : ∀ (A B C p : ℝ × ℝ),
      p ∈ triHull2D (A, B, C) ↔
        ∃ c₀ c₁ c₂ : ℝ, 0 ≤ c₀ ∧ 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ c₀ + c₁ + c₂ = 1 ∧
          p = c₀ • A + c₁ • B + c₂ • C := by
    intro A B C p
    constructor
    · intro hp
      let S : Set (ℝ × ℝ) := {q | ∃ c₀ c₁ c₂ : ℝ,
        0 ≤ c₀ ∧ 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ c₀ + c₁ + c₂ = 1 ∧ q = c₀ • A + c₁ • B + c₂ • C}
      have hSub : ({A, B, C} : Set (ℝ × ℝ)) ⊆ S := by
        rintro q (rfl | rfl | rfl)
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hConvS : Convex ℝ S := by
        rintro x ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, ha, rfl⟩
               y ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hb, rfl⟩ u v hu hv huv
        refine ⟨u * a₀ + v * b₀, u * a₁ + v * b₁, u * a₂ + v * b₂,
          by positivity, by positivity, by positivity, by nlinarith, ?_⟩
        ext <;>
          simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;>
          ring
      exact convexHull_min hSub hConvS hp
    · rintro ⟨c₀, c₁, c₂, hc₀, hc₁, hc₂, hsum, rfl⟩
      have hA : A ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
      have hB : B ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
      have hC : C ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
      have hConv := convex_convexHull ℝ ({A, B, C} : Set (ℝ × ℝ))
      by_cases h12 : c₁ + c₂ = 0
      · have hc₁0 : c₁ = 0 := by linarith
        have hc₂0 : c₂ = 0 := by linarith
        have hc₀1 : c₀ = 1 := by linarith
        rw [hc₀1, hc₁0, hc₂0, one_smul, zero_smul, zero_smul, add_zero, add_zero]
        exact hA
      · have h12_pos : 0 < c₁ + c₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
        let M := (c₁ / (c₁ + c₂)) • B + (c₂ / (c₁ + c₂)) • C
        have hM : M ∈ triHull2D (A, B, C) :=
          hConv hB hC (div_nonneg hc₁ (le_of_lt h12_pos))
            (div_nonneg hc₂ (le_of_lt h12_pos)) (by field_simp)
        have hEqM : c₀ • A + c₁ • B + c₂ • C = c₀ • A + (c₁ + c₂) • M := by
          dsimp only [M]
          ext <;>
            simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;>
            field_simp <;> ring
        rw [hEqM]
        exact hConv hA hM hc₀ (le_of_lt h12_pos) (by linarith)

  
  have hTetBary : TetBarySpec := by
    intro T S hDet
    have hDet_ne : tetDet T ≠ 0 := ne_of_gt hDet
    let e₁ : R3 := T.2.1 - T.1
    let e₂ : R3 := T.2.2.1 - T.1
    let e₃ : R3 := T.2.2.2 - T.1

    have hCramerVec : ∀ u : R3,
        inner ℝ (tetNormal1 T) u • e₁ +
        inner ℝ (tetNormal2 T) u • e₂ +
        inner ℝ (tetNormal3 T) u • e₃ = tetDet T • u := by
      intro u
      refine hR3_ext ?_ ?_ ?_ <;>
      · simp only [tetNormal1, tetNormal2, tetNormal3, tetDet, crossR3, det3Vec,
          e₁, e₂, e₃, hInner, hAdd_i, hSmul_i, hMkR3_0, hMkR3_1, hMkR3_2]
        ring

    have hDualComb : ∀ b₁ b₂ b₃ : ℝ,
        let u := b₁ • e₁ + b₂ • e₂ + b₃ • e₃
        inner ℝ (tetNormal1 T) u = b₁ * tetDet T ∧
        inner ℝ (tetNormal2 T) u = b₂ * tetDet T ∧
        inner ℝ (tetNormal3 T) u = b₃ * tetDet T := by
      intro b₁ b₂ b₃
      refine ⟨?_, ?_, ?_⟩ <;>
      · simp only [tetNormal1, tetNormal2, tetNormal3, tetDet, crossR3, det3Vec,
          e₁, e₂, e₃, hInner, hAdd_i, hSmul_i, hMkR3_0, hMkR3_1, hMkR3_2]
        ring

    have hReconstruct : ∀ x : R3,
        x = tetBary0 T x • T.1 + tetBary1 T x • T.2.1 +
            tetBary2 T x • T.2.2.1 + tetBary3 T x • T.2.2.2 := by
      intro x
      have hcv := hCramerVec (x - T.1)
      have hc0 := congrArg (fun v : R3 => v 0) hcv
      have hc1 := congrArg (fun v : R3 => v 1) hcv
      have hc2 := congrArg (fun v : R3 => v 2) hcv
      simp only [e₁, e₂, e₃, hAdd_i, hSub_i, hSmul_i] at hc0 hc1 hc2
      refine hR3_ext ?_ ?_ ?_
      · simp only [tetBary0, tetBary1, tetBary2, tetBary3, hAdd_i, hSmul_i]
        field_simp [hDet_ne]
        linarith [hc0]
      · simp only [tetBary0, tetBary1, tetBary2, tetBary3, hAdd_i, hSmul_i]
        field_simp [hDet_ne]
        linarith [hc1]
      · simp only [tetBary0, tetBary1, tetBary2, tetBary3, hAdd_i, hSmul_i]
        field_simp [hDet_ne]
        linarith [hc2]

    have hCombEval : ∀ (b₀ b₁ b₂ b₃ : ℝ), b₀ + b₁ + b₂ + b₃ = 1 →
        let x := b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2
        tetBary0 T x = b₀ ∧ tetBary1 T x = b₁ ∧ tetBary2 T x = b₂ ∧ tetBary3 T x = b₃ ∧
        tetAffineMap T S x = b₀ • S.1 + b₁ • S.2.1 + b₂ • S.2.2.1 + b₃ • S.2.2.2 := by
      intro b₀ b₁ b₂ b₃ hsum
      let x := b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2
      have hb₀ : b₀ = 1 - b₁ - b₂ - b₃ := by linarith
      have hx_sub : x - T.1 = b₁ • e₁ + b₂ • e₂ + b₃ • e₃ := by
        refine hR3_ext ?_ ?_ ?_ <;>
        · simp only [x, e₁, e₂, e₃, hb₀, hAdd_i, hSub_i, hSmul_i]
          ring
      obtain ⟨hd1, hd2, hd3⟩ := hDualComb b₁ b₂ b₃
      have hb1 : tetBary1 T x = b₁ := by
        dsimp only [tetBary1]
        rw [hx_sub, hd1, mul_div_cancel_right₀ b₁ hDet_ne]
      have hb2 : tetBary2 T x = b₂ := by
        dsimp only [tetBary2]
        rw [hx_sub, hd2, mul_div_cancel_right₀ b₂ hDet_ne]
      have hb3 : tetBary3 T x = b₃ := by
        dsimp only [tetBary3]
        rw [hx_sub, hd3, mul_div_cancel_right₀ b₃ hDet_ne]
      have hb0 : tetBary0 T x = b₀ := by
        dsimp only [tetBary0]
        rw [hb1, hb2, hb3, hb₀]
      have hAff : tetAffineMap T S x = b₀ • S.1 + b₁ • S.2.1 + b₂ • S.2.2.1 + b₃ • S.2.2.2 := by
        have hLinEq : tetAffineMap T S x = S.1 + tetLinearPart T S (x - T.1) := by
          change tetLinearPart T S x + (S.1 - tetLinearPart T S T.1) = _
          rw [map_sub]
          abel
        rw [hLinEq]
        change S.1 +
          (tetBary1 T x • (S.2.1 - S.1) +
           tetBary2 T x • (S.2.2.1 - S.1) +
           tetBary3 T x • (S.2.2.2 - S.1)) = _
        rw [hb1, hb2, hb3]
        refine hR3_ext ?_ ?_ ?_ <;>
        · simp only [hb₀, hAdd_i, hSub_i, hSmul_i]
          ring
      exact ⟨hb0, hb1, hb2, hb3, hAff⟩

    have hCellIff : ∀ x : R3, x ∈ polyCellSet (tetCell T) ↔
        0 ≤ tetBary0 T x ∧ 0 ≤ tetBary1 T x ∧ 0 ≤ tetBary2 T x ∧ 0 ≤ tetBary3 T x := by
      intro x
      simp only [polyCellSet, tetCell, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, forall_eq]
      have hq : ∀ (n : R3),
          (inner ℝ (-n) x ≤ inner ℝ (-n) T.1) ↔ 0 ≤ inner ℝ n (x - T.1) / tetDet T := by
        intro n
        rw [inner_neg_left, inner_neg_left, le_div_iff₀ hDet, zero_mul, inner_sub_right]
        constructor <;> intro h <;> linarith
      rw [hq (tetNormal1 T), hq (tetNormal2 T), hq (tetNormal3 T)]
      change (0 ≤ tetBary1 T x ∧ 0 ≤ tetBary2 T x ∧ 0 ≤ tetBary3 T x ∧
        inner ℝ (tetNormal0 T) x ≤ inner ℝ (tetNormal0 T) T.1 + tetDet T) ↔ _
      have h0 : (inner ℝ (tetNormal0 T) x ≤ inner ℝ (tetNormal0 T) T.1 + tetDet T) ↔
          0 ≤ tetBary0 T x := by
        have hsub : (inner ℝ (tetNormal0 T) x ≤ inner ℝ (tetNormal0 T) T.1 + tetDet T) ↔
            inner ℝ (tetNormal0 T) (x - T.1) ≤ tetDet T := by
          rw [inner_sub_right]
          constructor <;> intro h <;> linarith
        rw [hsub]
        have hsum_n : inner ℝ (tetNormal0 T) (x - T.1) =
            inner ℝ (tetNormal1 T) (x - T.1) +
            inner ℝ (tetNormal2 T) (x - T.1) +
            inner ℝ (tetNormal3 T) (x - T.1) := by
          simp only [tetNormal0, inner_add_left]
        rw [hsum_n, ← div_le_one hDet, add_div, add_div]
        dsimp only [tetBary0, tetBary1, tetBary2, tetBary3]
        constructor <;> intro h <;> linarith
      rw [h0]
      tauto

    let O_T : Set R3 :=
      {x : R3 | 0 < tetBary0 T x ∧ 0 < tetBary1 T x ∧ 0 < tetBary2 T x ∧ 0 < tetBary3 T x}
    have hCont1 : Continuous (tetBary1 T) :=
      (continuous_const.inner (continuous_id.sub continuous_const)).div_const (tetDet T)
    have hCont2 : Continuous (tetBary2 T) :=
      (continuous_const.inner (continuous_id.sub continuous_const)).div_const (tetDet T)
    have hCont3 : Continuous (tetBary3 T) :=
      (continuous_const.inner (continuous_id.sub continuous_const)).div_const (tetDet T)
    have hCont0 : Continuous (tetBary0 T) :=
      (((continuous_const.sub hCont1).sub hCont2).sub hCont3)
    have hOpenOT : IsOpen O_T :=
      (isOpen_lt continuous_const hCont0).inter
        ((isOpen_lt continuous_const hCont1).inter
          ((isOpen_lt continuous_const hCont2).inter (isOpen_lt continuous_const hCont3)))
    have hOT_sub : O_T ⊆ interior (polyCellSet (tetCell T)) := by
      refine interior_maximal (fun x hx => ?_) hOpenOT
      rw [hCellIff x]
      exact ⟨le_of_lt hx.1, le_of_lt hx.2.1, le_of_lt hx.2.2.1, le_of_lt hx.2.2.2⟩

    let c_T : R3 :=
      (1 / 4 : ℝ) • T.1 + (1 / 4 : ℝ) • T.2.1 + (1 / 4 : ℝ) • T.2.2.1 + (1 / 4 : ℝ) • T.2.2.2
    have hcT_bary := hCombEval (1 / 4) (1 / 4) (1 / 4) (1 / 4) (by norm_num)
    have hcT_in_OT : c_T ∈ O_T := by
      change 0 < tetBary0 T c_T ∧ 0 < tetBary1 T c_T ∧ 0 < tetBary2 T c_T ∧ 0 < tetBary3 T c_T
      dsimp only [c_T]
      rw [hcT_bary.1, hcT_bary.2.1, hcT_bary.2.2.1, hcT_bary.2.2.2.1]
      norm_num
    have hIntNe : (interior (polyCellSet (tetCell T))).Nonempty :=
      ⟨c_T, hOT_sub hcT_in_OT⟩

    have hIntIff : ∀ x : R3, x ∈ interior (polyCellSet (tetCell T)) ↔
        0 < tetBary0 T x ∧ 0 < tetBary1 T x ∧ 0 < tetBary2 T x ∧ 0 < tetBary3 T x := by
      intro x
      constructor
      · intro hx
        obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
        have hPerturb : ∀ V : R3, ∃ δ : ℝ, 0 < δ ∧
            x + δ • (c_T - V) ∈ polyCellSet (tetCell T) := by
          intro V
          have hden_pos : 0 < ‖c_T - V‖ + 1 := by positivity
          let δ : ℝ := (ε / 2) / (‖c_T - V‖ + 1)
          have hδ_pos : 0 < δ := div_pos (half_pos hε) hden_pos
          refine ⟨δ, hδ_pos, interior_subset (hBall ?_)⟩
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_eq_abs, abs_of_pos hδ_pos]
          have hmul : δ * (‖c_T - V‖ + 1) = ε / 2 := div_mul_cancel₀ _ (ne_of_gt hden_pos)
          nlinarith [norm_nonneg (c_T - V)]
        let b₀ := tetBary0 T x
        let b₁ := tetBary1 T x
        let b₂ := tetBary2 T x
        let b₃ := tetBary3 T x
        have hbsum : b₀ + b₁ + b₂ + b₃ = 1 := by
          dsimp only [b₀, tetBary0, b₁, b₂, b₃]; ring
        have hx_rec : x = b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2 :=
          hReconstruct x
        refine ⟨?_, ?_, ?_, ?_⟩
        · obtain ⟨δ, hδ, hy_in⟩ := hPerturb T.1
          have hy_eq : x + δ • (c_T - T.1) =
              (b₀ - 3 / 4 * δ) • T.1 + (b₁ + 1 / 4 * δ) • T.2.1 +
              (b₂ + 1 / 4 * δ) • T.2.2.1 + (b₃ + 1 / 4 * δ) • T.2.2.2 := by
            rw [hx_rec]
            refine hR3_ext ?_ ?_ ?_ <;>
            · simp only [c_T, hAdd_i, hSub_i, hSmul_i]; ring
          have hEv := hCombEval (b₀ - 3 / 4 * δ) (b₁ + 1 / 4 * δ)
            (b₂ + 1 / 4 * δ) (b₃ + 1 / 4 * δ) (by linarith)
          have hnn : 0 ≤ tetBary0 T (x + δ • (c_T - T.1)) := ((hCellIff _).mp hy_in).1
          rw [hy_eq, hEv.1] at hnn
          linarith
        · obtain ⟨δ, hδ, hy_in⟩ := hPerturb T.2.1
          have hy_eq : x + δ • (c_T - T.2.1) =
              (b₀ + 1 / 4 * δ) • T.1 + (b₁ - 3 / 4 * δ) • T.2.1 +
              (b₂ + 1 / 4 * δ) • T.2.2.1 + (b₃ + 1 / 4 * δ) • T.2.2.2 := by
            rw [hx_rec]
            refine hR3_ext ?_ ?_ ?_ <;>
            · simp only [c_T, hAdd_i, hSub_i, hSmul_i]; ring
          have hEv := hCombEval (b₀ + 1 / 4 * δ) (b₁ - 3 / 4 * δ)
            (b₂ + 1 / 4 * δ) (b₃ + 1 / 4 * δ) (by linarith)
          have hnn : 0 ≤ tetBary1 T (x + δ • (c_T - T.2.1)) := ((hCellIff _).mp hy_in).2.1
          rw [hy_eq, hEv.2.1] at hnn
          linarith
        · obtain ⟨δ, hδ, hy_in⟩ := hPerturb T.2.2.1
          have hy_eq : x + δ • (c_T - T.2.2.1) =
              (b₀ + 1 / 4 * δ) • T.1 + (b₁ + 1 / 4 * δ) • T.2.1 +
              (b₂ - 3 / 4 * δ) • T.2.2.1 + (b₃ + 1 / 4 * δ) • T.2.2.2 := by
            rw [hx_rec]
            refine hR3_ext ?_ ?_ ?_ <;>
            · simp only [c_T, hAdd_i, hSub_i, hSmul_i]; ring
          have hEv := hCombEval (b₀ + 1 / 4 * δ) (b₁ + 1 / 4 * δ)
            (b₂ - 3 / 4 * δ) (b₃ + 1 / 4 * δ) (by linarith)
          have hnn : 0 ≤ tetBary2 T (x + δ • (c_T - T.2.2.1)) := ((hCellIff _).mp hy_in).2.2.1
          rw [hy_eq, hEv.2.2.1] at hnn
          linarith
        · obtain ⟨δ, hδ, hy_in⟩ := hPerturb T.2.2.2
          have hy_eq : x + δ • (c_T - T.2.2.2) =
              (b₀ + 1 / 4 * δ) • T.1 + (b₁ + 1 / 4 * δ) • T.2.1 +
              (b₂ + 1 / 4 * δ) • T.2.2.1 + (b₃ - 3 / 4 * δ) • T.2.2.2 := by
            rw [hx_rec]
            refine hR3_ext ?_ ?_ ?_ <;>
            · simp only [c_T, hAdd_i, hSub_i, hSmul_i]; ring
          have hEv := hCombEval (b₀ + 1 / 4 * δ) (b₁ + 1 / 4 * δ)
            (b₂ + 1 / 4 * δ) (b₃ - 3 / 4 * δ) (by linarith)
          have hnn : 0 ≤ tetBary3 T (x + δ • (c_T - T.2.2.2)) := ((hCellIff _).mp hy_in).2.2.2
          rw [hy_eq, hEv.2.2.2.1] at hnn
          linarith
      · intro hpos
        exact hOT_sub hpos

    exact ⟨hCellIff, hIntIff, hIntNe, hCombEval, hReconstruct⟩

  
  have hConj2 : ∀ (A₀ B₀ C₀ D₁ A₀' B₀' C₀' D₁' : ℝ × ℝ) (z₀ slope : ℝ),
      let Td : Tet3 := (mkCubePt A₀ 0, mkCubePt B₀ 0, mkCubePt C₀ 0, mkCubePt D₁ 1)
      let Tt : Tet3 := (mkCubePt A₀' z₀, mkCubePt B₀' z₀, mkCubePt C₀' z₀, mkCubePt D₁' (z₀ + slope))
      tetDet Td = det2D (B₀ - A₀) (C₀ - A₀) ∧
      tetDet Tt = slope * det2D (B₀' - A₀') (C₀' - A₀') ∧
      (0 < tetDet Td →
        (∀ x : R3, (tetAffineMap Td Tt x) 2 = z₀ + slope * (x 2)) ∧
        (∀ x ∈ polyCellSet (tetCell Td), x 2 ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : ℝ × ℝ,
          (mkCubePt p t ∈ polyCellSet (tetCell Td) ↔
            ∃ β₀ β₁ β₂ : ℝ, 0 ≤ β₀ ∧ 0 ≤ β₁ ∧ 0 ≤ β₂ ∧ β₀ + β₁ + β₂ = 1 ∧
              p = β₀ • ((1 - t) • A₀ + t • D₁) +
                  β₁ • ((1 - t) • B₀ + t • D₁) +
                  β₂ • ((1 - t) • C₀ + t • D₁)) ∧
          (∀ β₀ β₁ β₂ : ℝ, β₀ + β₁ + β₂ = 1 →
            tetAffineMap Td Tt
              (mkCubePt (β₀ • ((1 - t) • A₀ + t • D₁) +
                         β₁ • ((1 - t) • B₀ + t • D₁) +
                         β₂ • ((1 - t) • C₀ + t • D₁)) t) =
              mkCubePt (β₀ • ((1 - t) • A₀' + t • D₁') +
                        β₁ • ((1 - t) • B₀' + t • D₁') +
                        β₂ • ((1 - t) • C₀' + t • D₁')) (z₀ + slope * t)))) := by
    intro A₀ B₀ C₀ D₁ A₀' B₀' C₀' D₁' z₀ slope Td Tt
    have hDet_d : tetDet Td = det2D (B₀ - A₀) (C₀ - A₀) := by
      simp only [Td, tetDet, det3Vec, det2D, hSub_i, hMk_0, hMk_1, hMk_2,
        Prod.fst_sub, Prod.snd_sub]
      ring
    have hDet_t : tetDet Tt = slope * det2D (B₀' - A₀') (C₀' - A₀') := by
      simp only [Tt, tetDet, det3Vec, det2D, hSub_i, hMk_0, hMk_1, hMk_2,
        Prod.fst_sub, Prod.snd_sub]
      ring
    refine ⟨hDet_d, hDet_t, fun hDet => ?_⟩
    have hB := hTetBary Td Tt hDet
    have hZ_bary : ∀ x : R3, x 2 = tetBary3 Td x := by
      intro x
      have hx := hB.2.2.2.2 x
      have hx2 := congrArg (fun v : R3 => v 2) hx
      dsimp only [Td] at hx2
      rw [hMk_lin4, hMk_2] at hx2
      linarith
    have hHeight : ∀ x : R3, (tetAffineMap Td Tt x) 2 = z₀ + slope * (x 2) := by
      intro x
      let b₀ := tetBary0 Td x; let b₁ := tetBary1 Td x
      let b₂ := tetBary2 Td x; let b₃ := tetBary3 Td x
      have hbsum : b₀ + b₁ + b₂ + b₃ = 1 := by dsimp only [b₀, tetBary0, b₁, b₂, b₃]; ring
      have hx_eq : x = b₀ • Td.1 + b₁ • Td.2.1 + b₂ • Td.2.2.1 + b₃ • Td.2.2.2 := hB.2.2.2.2 x
      have hAff := (hB.2.2.2.1 b₀ b₁ b₂ b₃ hbsum).2.2.2.2
      rw [← hx_eq] at hAff
      have hAff2 := congrArg (fun v : R3 => v 2) hAff
      dsimp only [Tt] at hAff2
      rw [hMk_lin4, hMk_2] at hAff2
      rw [hAff2, hZ_bary x]
      dsimp only [b₀, b₁, b₂, b₃] at hbsum ⊢
      linear_combination z₀ * hbsum
    have hBound : ∀ x ∈ polyCellSet (tetCell Td), x 2 ∈ Set.Icc (0 : ℝ) 1 := by
      intro x hx
      obtain ⟨hb0, hb1, hb2, hb3⟩ := (hB.1 x).mp hx
      have hbsum : tetBary0 Td x + tetBary1 Td x + tetBary2 Td x + tetBary3 Td x = 1 := by
        dsimp only [tetBary0]; ring
      rw [hZ_bary x]
      exact ⟨hb3, by linarith⟩
    refine ⟨hHeight, hBound, fun t ht p => ?_⟩
    have hUniv : ∀ (β₀ β₁ β₂ : ℝ), β₀ + β₁ + β₂ = 1 →
        let b₀ := (1 - t) * β₀
        let b₁ := (1 - t) * β₁
        let b₂ := (1 - t) * β₂
        let b₃ := t
        b₀ + b₁ + b₂ + b₃ = 1 ∧
        mkCubePt (β₀ • ((1 - t) • A₀ + t • D₁) +
                  β₁ • ((1 - t) • B₀ + t • D₁) +
                  β₂ • ((1 - t) • C₀ + t • D₁)) t =
          b₀ • Td.1 + b₁ • Td.2.1 + b₂ • Td.2.2.1 + b₃ • Td.2.2.2 ∧
        mkCubePt (β₀ • ((1 - t) • A₀' + t • D₁') +
                  β₁ • ((1 - t) • B₀' + t • D₁') +
                  β₂ • ((1 - t) • C₀' + t • D₁')) (z₀ + slope * t) =
          b₀ • Tt.1 + b₁ • Tt.2.1 + b₂ • Tt.2.2.1 + b₃ • Tt.2.2.2 := by
      intro β₀ β₁ β₂ hβsum
      have hβ₀_eq : β₀ = 1 - β₁ - β₂ := by linarith
      have hbs : (1 - t) * β₀ + (1 - t) * β₁ + (1 - t) * β₂ + t = 1 := by
        rw [hβ₀_eq]; ring
      refine ⟨hbs, ?_, ?_⟩
      · dsimp only [Td]
        rw [hMk_lin4]
        congr 1
        · ext <;>
            simp only [hβ₀_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
              smul_eq_mul] <;> ring
        · ring
      · dsimp only [Tt]
        rw [hMk_lin4]
        congr 1
        · ext <;>
            simp only [hβ₀_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
              smul_eq_mul] <;> ring
        · rw [hβ₀_eq]; ring
    refine ⟨?_, ?_⟩
    · constructor
      · intro hx
        let x := mkCubePt p t
        obtain ⟨hb0, hb1, hb2, hb3⟩ := (hB.1 x).mp hx
        have hb3_t : tetBary3 Td x = t := by
          have hz := hZ_bary x
          dsimp only [x] at hz
          rw [hMk_2] at hz
          exact hz.symm
        have hb012 : tetBary0 Td x + tetBary1 Td x + tetBary2 Td x = 1 - t := by
          dsimp only [tetBary0]; linarith
        have hx_rec := hB.2.2.2.2 x
        dsimp only [Td] at hx_rec
        rw [hMk_lin4] at hx_rec
        have hp_eq : p = tetBary0 Td x • A₀ + tetBary1 Td x • B₀ +
            tetBary2 Td x • C₀ + t • D₁ := by
          have hp0 := (hMk_inj hx_rec).1
          rwa [hb3_t] at hp0
        rcases eq_or_lt_of_le ht.2 with rfl | ht_lt1
        · have hz0 : tetBary0 Td x = 0 := by linarith
          have hz1 : tetBary1 Td x = 0 := by linarith
          have hz2 : tetBary2 Td x = 0 := by linarith
          refine ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, ?_⟩
          rw [hp_eq, hz0, hz1, hz2]
          ext <;> simp
        · have h1mt : 0 < 1 - t := by linarith
          have h1mt_ne : 1 - t ≠ 0 := ne_of_gt h1mt
          refine ⟨tetBary0 Td x / (1 - t), tetBary1 Td x / (1 - t), tetBary2 Td x / (1 - t),
            div_nonneg hb0 (le_of_lt h1mt), div_nonneg hb1 (le_of_lt h1mt),
            div_nonneg hb2 (le_of_lt h1mt), by field_simp; linarith, ?_⟩
          rw [hp_eq]
          ext
          · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
            field_simp [h1mt_ne]
            linear_combination -t * D₁.1 * hb012
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            field_simp [h1mt_ne]
            linear_combination -t * D₁.2 * hb012
      · rintro ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, rfl⟩
        obtain ⟨hbs, hDom, _⟩ := hUniv β₀ β₁ β₂ hβsum
        have hEv := hB.2.2.2.1 ((1 - t) * β₀) ((1 - t) * β₁) ((1 - t) * β₂) t hbs
        rw [hDom, hB.1]
        rw [hEv.1, hEv.2.1, hEv.2.2.1, hEv.2.2.2.1]
        have h1mt_nn : 0 ≤ 1 - t := by linarith [ht.2]
        exact ⟨mul_nonneg h1mt_nn hβ₀, mul_nonneg h1mt_nn hβ₁, mul_nonneg h1mt_nn hβ₂, ht.1⟩
    · intro β₀ β₁ β₂ hβsum
      obtain ⟨hbs, hDom, hTgt⟩ := hUniv β₀ β₁ β₂ hβsum
      have hEv := hB.2.2.2.1 ((1 - t) * β₀) ((1 - t) * β₁) ((1 - t) * β₂) t hbs
      rw [hDom, hEv.2.2.2.2, ← hTgt]

  
  have hConj3 : ∀ (A₀ B₀ C₁ D₁ A₀' B₀' C₁' D₁' : ℝ × ℝ) (z₀ slope : ℝ),
      let Td : Tet3 := (mkCubePt A₀ 0, mkCubePt B₀ 0, mkCubePt C₁ 1, mkCubePt D₁ 1)
      let Tt : Tet3 := (mkCubePt A₀' z₀, mkCubePt B₀' z₀, mkCubePt C₁' (z₀ + slope), mkCubePt D₁' (z₀ + slope))
      tetDet Td = det2D (B₀ - A₀) (C₁ - D₁) ∧
      tetDet Tt = slope * det2D (B₀' - A₀') (C₁' - D₁') ∧
      (0 < tetDet Td →
        (∀ x : R3, (tetAffineMap Td Tt x) 2 = z₀ + slope * (x 2)) ∧
        (∀ x ∈ polyCellSet (tetCell Td), x 2 ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ p : ℝ × ℝ,
          mkCubePt p 0 ∈ polyCellSet (tetCell Td) ↔
            ∃ β ∈ Set.Icc (0 : ℝ) 1, p = (1 - β) • A₀ + β • B₀ ∧
              tetAffineMap Td Tt (mkCubePt p 0) = mkCubePt ((1 - β) • A₀' + β • B₀') z₀) ∧
        (∀ p : ℝ × ℝ,
          mkCubePt p 1 ∈ polyCellSet (tetCell Td) ↔
            ∃ β ∈ Set.Icc (0 : ℝ) 1, p = (1 - β) • C₁ + β • D₁ ∧
              tetAffineMap Td Tt (mkCubePt p 1) = mkCubePt ((1 - β) • C₁' + β • D₁') (z₀ + slope)) ∧
        (∀ t ∈ Set.Ioo (0 : ℝ) 1,
          let Q₀₀ := (1 - t) • A₀ + t • D₁
          let Q₁₀ := (1 - t) • B₀ + t • D₁
          let Q₁₁ := (1 - t) • B₀ + t • C₁
          let Q₀₁ := (1 - t) • A₀ + t • C₁
          let Q₀₀' := (1 - t) • A₀' + t • D₁'
          let Q₁₀' := (1 - t) • B₀' + t • D₁'
          let Q₁₁' := (1 - t) • B₀' + t • C₁'
          let Q₀₁' := (1 - t) • A₀' + t • C₁'
          det2D (Q₁₀ - Q₀₀) (Q₁₁ - Q₀₀) = t * (1 - t) * det2D (B₀ - A₀) (C₁ - D₁) ∧
          det2D (Q₁₁ - Q₀₀) (Q₀₁ - Q₀₀) = t * (1 - t) * det2D (B₀ - A₀) (C₁ - D₁) ∧
          (∀ p : ℝ × ℝ,
            mkCubePt p t ∈ polyCellSet (tetCell Td) ↔
              p ∈ triHull2D (Q₀₀, Q₁₀, Q₁₁) ∪ triHull2D (Q₀₀, Q₁₁, Q₀₁)) ∧
          (∀ β₀ β₁ β₂ : ℝ, β₀ + β₁ + β₂ = 1 →
            tetAffineMap Td Tt (mkCubePt (β₀ • Q₀₀ + β₁ • Q₁₀ + β₂ • Q₁₁) t) =
              mkCubePt (β₀ • Q₀₀' + β₁ • Q₁₀' + β₂ • Q₁₁') (z₀ + slope * t) ∧
            tetAffineMap Td Tt (mkCubePt (β₀ • Q₀₀ + β₁ • Q₁₁ + β₂ • Q₀₁) t) =
              mkCubePt (β₀ • Q₀₀' + β₁ • Q₁₁' + β₂ • Q₀₁') (z₀ + slope * t)))) := by
    intro A₀ B₀ C₁ D₁ A₀' B₀' C₁' D₁' z₀ slope Td Tt
    have hDet_d : tetDet Td = det2D (B₀ - A₀) (C₁ - D₁) := by
      simp only [Td, tetDet, det3Vec, det2D, hSub_i, hMk_0, hMk_1, hMk_2,
        Prod.fst_sub, Prod.snd_sub]
      ring
    have hDet_t : tetDet Tt = slope * det2D (B₀' - A₀') (C₁' - D₁') := by
      simp only [Tt, tetDet, det3Vec, det2D, hSub_i, hMk_0, hMk_1, hMk_2,
        Prod.fst_sub, Prod.snd_sub]
      ring
    refine ⟨hDet_d, hDet_t, fun hDet => ?_⟩
    have hB := hTetBary Td Tt hDet
    have hZ_bary : ∀ x : R3, x 2 = tetBary2 Td x + tetBary3 Td x := by
      intro x
      have hx := hB.2.2.2.2 x
      have hx2 := congrArg (fun v : R3 => v 2) hx
      dsimp only [Td] at hx2
      rw [hMk_lin4, hMk_2] at hx2
      linarith
    have hHeight : ∀ x : R3, (tetAffineMap Td Tt x) 2 = z₀ + slope * (x 2) := by
      intro x
      let b₀ := tetBary0 Td x; let b₁ := tetBary1 Td x
      let b₂ := tetBary2 Td x; let b₃ := tetBary3 Td x
      have hbsum : b₀ + b₁ + b₂ + b₃ = 1 := by dsimp only [b₀, tetBary0, b₁, b₂, b₃]; ring
      have hx_eq : x = b₀ • Td.1 + b₁ • Td.2.1 + b₂ • Td.2.2.1 + b₃ • Td.2.2.2 := hB.2.2.2.2 x
      have hAff := (hB.2.2.2.1 b₀ b₁ b₂ b₃ hbsum).2.2.2.2
      rw [← hx_eq] at hAff
      have hAff2 := congrArg (fun v : R3 => v 2) hAff
      dsimp only [Tt] at hAff2
      rw [hMk_lin4, hMk_2] at hAff2
      rw [hAff2, hZ_bary x]
      dsimp only [b₀, b₁, b₂, b₃] at hbsum ⊢
      linear_combination z₀ * hbsum
    have hBound : ∀ x ∈ polyCellSet (tetCell Td), x 2 ∈ Set.Icc (0 : ℝ) 1 := by
      intro x hx
      obtain ⟨hb0, hb1, hb2, hb3⟩ := (hB.1 x).mp hx
      have hbsum : tetBary0 Td x + tetBary1 Td x + tetBary2 Td x + tetBary3 Td x = 1 := by
        dsimp only [tetBary0]; ring
      rw [hZ_bary x]
      exact ⟨by linarith, by linarith⟩

    have hSlice0 : ∀ p : ℝ × ℝ,
        mkCubePt p 0 ∈ polyCellSet (tetCell Td) ↔
          ∃ β ∈ Set.Icc (0 : ℝ) 1, p = (1 - β) • A₀ + β • B₀ ∧
            tetAffineMap Td Tt (mkCubePt p 0) = mkCubePt ((1 - β) • A₀' + β • B₀') z₀ := by
      intro p
      constructor
      · intro hx
        let x := mkCubePt p 0
        obtain ⟨hb0, hb1, hb2, hb3⟩ := (hB.1 x).mp hx
        have hz23 : tetBary2 Td x + tetBary3 Td x = 0 := by
          have hz := hZ_bary x; dsimp only [x] at hz; rw [hMk_2] at hz; exact hz.symm
        have hb2_0 : tetBary2 Td x = 0 := by linarith
        have hb3_0 : tetBary3 Td x = 0 := by linarith
        have hb0_eq : tetBary0 Td x = 1 - tetBary1 Td x := by
          dsimp only [tetBary0]; linarith
        let β := tetBary1 Td x
        have hβ_Icc : β ∈ Set.Icc (0 : ℝ) 1 := ⟨hb1, by dsimp only [β]; linarith⟩
        have hx_comb : x = (1 - β) • Td.1 + β • Td.2.1 + (0 : ℝ) • Td.2.2.1 + (0 : ℝ) • Td.2.2.2 := by
          have hrec := hB.2.2.2.2 x
          rwa [hb0_eq, hb2_0, hb3_0] at hrec
        have hp_eq : p = (1 - β) • A₀ + β • B₀ := by
          have hx_mk := hx_comb
          dsimp only [Td] at hx_mk
          rw [hMk_lin4] at hx_mk
          have hp0 := (hMk_inj hx_mk).1
          simpa using hp0
        have hEv := hB.2.2.2.1 (1 - β) β (0 : ℝ) (0 : ℝ) (by ring)
        have hMap : tetAffineMap Td Tt x = mkCubePt ((1 - β) • A₀' + β • B₀') z₀ := by
          rw [hx_comb, hEv.2.2.2.2]
          dsimp only [Tt]
          rw [hMk_lin4]
          congr 1
          · simp
          · ring
        exact ⟨β, hβ_Icc, hp_eq, hMap⟩
      · rintro ⟨β, ⟨hβ0, hβ1⟩, rfl, _⟩
        have hx_comb : mkCubePt ((1 - β) • A₀ + β • B₀) 0 =
            (1 - β) • Td.1 + β • Td.2.1 + (0 : ℝ) • Td.2.2.1 + (0 : ℝ) • Td.2.2.2 := by
          dsimp only [Td]
          rw [hMk_lin4]
          congr 1 <;> simp
        have hEv := hB.2.2.2.1 (1 - β) β (0 : ℝ) (0 : ℝ) (by ring)
        rw [hx_comb, hB.1, hEv.1, hEv.2.1, hEv.2.2.1, hEv.2.2.2.1]
        exact ⟨by linarith, hβ0, le_rfl, le_rfl⟩

    have hSlice1 : ∀ p : ℝ × ℝ,
        mkCubePt p 1 ∈ polyCellSet (tetCell Td) ↔
          ∃ β ∈ Set.Icc (0 : ℝ) 1, p = (1 - β) • C₁ + β • D₁ ∧
            tetAffineMap Td Tt (mkCubePt p 1) = mkCubePt ((1 - β) • C₁' + β • D₁') (z₀ + slope) := by
      intro p
      constructor
      · intro hx
        let x := mkCubePt p 1
        obtain ⟨hb0, hb1, hb2, hb3⟩ := (hB.1 x).mp hx
        have hz23 : tetBary2 Td x + tetBary3 Td x = 1 := by
          have hz := hZ_bary x; dsimp only [x] at hz; rw [hMk_2] at hz; exact hz.symm
        have hb01 : tetBary0 Td x + tetBary1 Td x = 0 := by
          dsimp only [tetBary0]; linarith
        have hb0_0 : tetBary0 Td x = 0 := by linarith
        have hb1_0 : tetBary1 Td x = 0 := by linarith
        let β := tetBary3 Td x
        have hb2_eq : tetBary2 Td x = 1 - β := by dsimp only [β]; linarith
        have hβ_Icc : β ∈ Set.Icc (0 : ℝ) 1 := ⟨hb3, by dsimp only [β]; linarith⟩
        have hx_comb : x = (0 : ℝ) • Td.1 + (0 : ℝ) • Td.2.1 + (1 - β) • Td.2.2.1 + β • Td.2.2.2 := by
          have hrec := hB.2.2.2.2 x
          rwa [hb0_0, hb1_0, hb2_eq] at hrec
        have hp_eq : p = (1 - β) • C₁ + β • D₁ := by
          have hx_mk := hx_comb
          dsimp only [Td] at hx_mk
          rw [hMk_lin4] at hx_mk
          have hp1 := (hMk_inj hx_mk).1
          simpa using hp1
        have hEv := hB.2.2.2.1 (0 : ℝ) (0 : ℝ) (1 - β) β (by ring)
        have hMap : tetAffineMap Td Tt x = mkCubePt ((1 - β) • C₁' + β • D₁') (z₀ + slope) := by
          rw [hx_comb, hEv.2.2.2.2]
          dsimp only [Tt]
          rw [hMk_lin4]
          congr 1
          · simp
          · ring
        exact ⟨β, hβ_Icc, hp_eq, hMap⟩
      · rintro ⟨β, ⟨hβ0, hβ1⟩, rfl, _⟩
        have hx_comb : mkCubePt ((1 - β) • C₁ + β • D₁) 1 =
            (0 : ℝ) • Td.1 + (0 : ℝ) • Td.2.1 + (1 - β) • Td.2.2.1 + β • Td.2.2.2 := by
          dsimp only [Td]
          rw [hMk_lin4]
          congr 1
          · simp
          · ring
        have hEv := hB.2.2.2.1 (0 : ℝ) (0 : ℝ) (1 - β) β (by ring)
        rw [hx_comb, hB.1, hEv.1, hEv.2.1, hEv.2.2.1, hEv.2.2.2.1]
        exact ⟨le_rfl, le_rfl, by linarith, hβ0⟩

    refine ⟨hHeight, hBound, hSlice0, hSlice1, fun t ht => ?_⟩
    intro Q₀₀ Q₁₀ Q₁₁ Q₀₁ Q₀₀' Q₁₀' Q₁₁' Q₀₁'
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have h1mt : 0 < 1 - t := by linarith
    have ht_ne : t ≠ 0 := ne_of_gt ht0
    have h1mt_ne : 1 - t ≠ 0 := ne_of_gt h1mt

    have hSubDet1 : det2D (Q₁₀ - Q₀₀) (Q₁₁ - Q₀₀) = t * (1 - t) * det2D (B₀ - A₀) (C₁ - D₁) := by
      dsimp only [Q₀₀, Q₁₀, Q₁₁, det2D]
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hSubDet2 : det2D (Q₁₁ - Q₀₀) (Q₀₁ - Q₀₀) = t * (1 - t) * det2D (B₀ - A₀) (C₁ - D₁) := by
      dsimp only [Q₀₀, Q₁₁, Q₀₁, det2D]
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring

    have hTri1_univ : ∀ β₀ β₁ β₂ : ℝ, β₀ + β₁ + β₂ = 1 →
        let b₀ := (1 - t) * β₀
        let b₁ := (1 - t) * (β₁ + β₂)
        let b₂ := t * β₂
        let b₃ := t * (β₀ + β₁)
        b₀ + b₁ + b₂ + b₃ = 1 ∧
        mkCubePt (β₀ • Q₀₀ + β₁ • Q₁₀ + β₂ • Q₁₁) t =
          b₀ • Td.1 + b₁ • Td.2.1 + b₂ • Td.2.2.1 + b₃ • Td.2.2.2 ∧
        mkCubePt (β₀ • Q₀₀' + β₁ • Q₁₀' + β₂ • Q₁₁') (z₀ + slope * t) =
          b₀ • Tt.1 + b₁ • Tt.2.1 + b₂ • Tt.2.2.1 + b₃ • Tt.2.2.2 := by
      intro β₀ β₁ β₂ hβsum
      have hbs : (1 - t) * β₀ + (1 - t) * (β₁ + β₂) + t * β₂ + t * (β₀ + β₁) = 1 := by
        linear_combination hβsum
      refine ⟨hbs, ?_, ?_⟩
      · dsimp only [Td, Q₀₀, Q₁₀, Q₁₁]
        rw [hMk_lin4]
        congr 1
        · ext <;>
            simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
            ring
        · linear_combination -t * hβsum
      · dsimp only [Tt, Q₀₀', Q₁₀', Q₁₁']
        rw [hMk_lin4]
        congr 1
        · ext <;>
            simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
            ring
        · linear_combination -(z₀ + slope * t) * hβsum

    have hTri2_univ : ∀ β₀ β₁ β₂ : ℝ, β₀ + β₁ + β₂ = 1 →
        let b₀ := (1 - t) * (β₀ + β₂)
        let b₁ := (1 - t) * β₁
        let b₂ := t * (β₁ + β₂)
        let b₃ := t * β₀
        b₀ + b₁ + b₂ + b₃ = 1 ∧
        mkCubePt (β₀ • Q₀₀ + β₁ • Q₁₁ + β₂ • Q₀₁) t =
          b₀ • Td.1 + b₁ • Td.2.1 + b₂ • Td.2.2.1 + b₃ • Td.2.2.2 ∧
        mkCubePt (β₀ • Q₀₀' + β₁ • Q₁₁' + β₂ • Q₀₁') (z₀ + slope * t) =
          b₀ • Tt.1 + b₁ • Tt.2.1 + b₂ • Tt.2.2.1 + b₃ • Tt.2.2.2 := by
      intro β₀ β₁ β₂ hβsum
      have hbs : (1 - t) * (β₀ + β₂) + (1 - t) * β₁ + t * (β₁ + β₂) + t * β₀ = 1 := by
        linear_combination hβsum
      refine ⟨hbs, ?_, ?_⟩
      · dsimp only [Td, Q₀₀, Q₁₁, Q₀₁]
        rw [hMk_lin4]
        congr 1
        · ext <;>
            simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
            ring
        · linear_combination -t * hβsum
      · dsimp only [Tt, Q₀₀', Q₁₁', Q₀₁']
        rw [hMk_lin4]
        congr 1
        · ext <;>
            simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
            ring
        · linear_combination -(z₀ + slope * t) * hβsum

    refine ⟨hSubDet1, hSubDet2, fun p => ?_, fun β₀ β₁ β₂ hβsum => ?_⟩
    · constructor
      · intro hx
        let x := mkCubePt p t
        obtain ⟨hb0, hb1, hb2, hb3⟩ := (hB.1 x).mp hx
        have hb23 : tetBary2 Td x + tetBary3 Td x = t := by
          have hz := hZ_bary x; dsimp only [x] at hz; rw [hMk_2] at hz; exact hz.symm
        have hb01 : tetBary0 Td x + tetBary1 Td x = 1 - t := by
          dsimp only [tetBary0]; linarith
        have hx_rec := hB.2.2.2.2 x
        dsimp only [Td] at hx_rec
        rw [hMk_lin4] at hx_rec
        have hp_eq : p = tetBary0 Td x • A₀ + tetBary1 Td x • B₀ +
            tetBary2 Td x • C₁ + tetBary3 Td x • D₁ := (hMk_inj hx_rec).1
        let u : ℝ := tetBary1 Td x / (1 - t)
        let v : ℝ := tetBary2 Td x / t
        have hu0 : 0 ≤ u := div_nonneg hb1 (le_of_lt h1mt)
        have hu1 : u ≤ 1 := (div_le_one h1mt).mpr (by linarith)
        have hv0 : 0 ≤ v := div_nonneg hb2 (le_of_lt ht0)
        have hv1 : v ≤ 1 := (div_le_one ht0).mpr (by linarith)
        have hb1_u : tetBary1 Td x = (1 - t) * u := by
          dsimp only [u]; exact (mul_div_cancel₀ _ h1mt_ne).symm
        have hb0_u : tetBary0 Td x = (1 - t) * (1 - u) := by linarith
        have hb2_v : tetBary2 Td x = t * v := by
          dsimp only [v]; exact (mul_div_cancel₀ _ ht_ne).symm
        have hb3_v : tetBary3 Td x = t * (1 - v) := by linarith
        rcases le_total v u with hvu | huv
        · left
          rw [hTriHull_iff]
          refine ⟨1 - u, u - v, v, by linarith, by linarith, hv0, by ring, ?_⟩
          rw [hp_eq, hb0_u, hb1_u, hb2_v, hb3_v]
          dsimp only [Q₀₀, Q₁₀, Q₁₁]
          ext <;>
            simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
            ring
        · right
          rw [hTriHull_iff]
          refine ⟨1 - v, u, v - u, by linarith, hu0, by linarith, by ring, ?_⟩
          rw [hp_eq, hb0_u, hb1_u, hb2_v, hb3_v]
          dsimp only [Q₀₀, Q₁₁, Q₀₁]
          ext <;>
            simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
            ring
      · intro hp_union
        rcases hp_union with hp1 | hp2
        · obtain ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, rfl⟩ := (hTriHull_iff _ _ _ _).mp hp1
          obtain ⟨hbs, hDom, _⟩ := hTri1_univ β₀ β₁ β₂ hβsum
          have hEv := hB.2.2.2.1 ((1 - t) * β₀) ((1 - t) * (β₁ + β₂))
            (t * β₂) (t * (β₀ + β₁)) hbs
          rw [hDom, hB.1, hEv.1, hEv.2.1, hEv.2.2.1, hEv.2.2.2.1]
          exact ⟨by positivity, by positivity, by positivity, by positivity⟩
        · obtain ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, rfl⟩ := (hTriHull_iff _ _ _ _).mp hp2
          obtain ⟨hbs, hDom, _⟩ := hTri2_univ β₀ β₁ β₂ hβsum
          have hEv := hB.2.2.2.1 ((1 - t) * (β₀ + β₂)) ((1 - t) * β₁)
            (t * (β₁ + β₂)) (t * β₀) hbs
          rw [hDom, hB.1, hEv.1, hEv.2.1, hEv.2.2.1, hEv.2.2.2.1]
          exact ⟨by positivity, by positivity, by positivity, by positivity⟩
    · obtain ⟨hbs1, hDom1, hTgt1⟩ := hTri1_univ β₀ β₁ β₂ hβsum
      obtain ⟨hbs2, hDom2, hTgt2⟩ := hTri2_univ β₀ β₁ β₂ hβsum
      have hEv1 := hB.2.2.2.1 ((1 - t) * β₀) ((1 - t) * (β₁ + β₂))
        (t * β₂) (t * (β₀ + β₁)) hbs1
      have hEv2 := hB.2.2.2.1 ((1 - t) * (β₀ + β₂)) ((1 - t) * β₁)
        (t * (β₁ + β₂)) (t * β₀) hbs2
      exact ⟨by rw [hDom1, hEv1.2.2.2.2, ← hTgt1], by rw [hDom2, hEv2.2.2.2.2, ← hTgt2]⟩

  
  have hConj4 : ∀ (A₀ B₁ C₁ D₁ A₀' B₁' C₁' D₁' : ℝ × ℝ) (z₀ slope : ℝ),
      let Td : Tet3 := (mkCubePt A₀ 0, mkCubePt B₁ 1, mkCubePt C₁ 1, mkCubePt D₁ 1)
      let Tt : Tet3 := (mkCubePt A₀' z₀, mkCubePt B₁' (z₀ + slope), mkCubePt C₁' (z₀ + slope), mkCubePt D₁' (z₀ + slope))
      tetDet Td = det2D (C₁ - B₁) (D₁ - B₁) ∧
      tetDet Tt = slope * det2D (C₁' - B₁') (D₁' - B₁') ∧
      (0 < tetDet Td →
        (∀ x : R3, (tetAffineMap Td Tt x) 2 = z₀ + slope * (x 2)) ∧
        (∀ x ∈ polyCellSet (tetCell Td), x 2 ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ p : ℝ × ℝ,
          mkCubePt p 0 ∈ polyCellSet (tetCell Td) ↔
            p = A₀ ∧ tetAffineMap Td Tt (mkCubePt p 0) = mkCubePt A₀' z₀) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : ℝ × ℝ,
          (mkCubePt p t ∈ polyCellSet (tetCell Td) ↔
            ∃ β₀ β₁ β₂ : ℝ, 0 ≤ β₀ ∧ 0 ≤ β₁ ∧ 0 ≤ β₂ ∧ β₀ + β₁ + β₂ = 1 ∧
              p = β₀ • ((1 - t) • A₀ + t • B₁) +
                  β₁ • ((1 - t) • A₀ + t • C₁) +
                  β₂ • ((1 - t) • A₀ + t • D₁)) ∧
          (∀ β₀ β₁ β₂ : ℝ, β₀ + β₁ + β₂ = 1 →
            tetAffineMap Td Tt
              (mkCubePt (β₀ • ((1 - t) • A₀ + t • B₁) +
                         β₁ • ((1 - t) • A₀ + t • C₁) +
                         β₂ • ((1 - t) • A₀ + t • D₁)) t) =
              mkCubePt (β₀ • ((1 - t) • A₀' + t • B₁') +
                        β₁ • ((1 - t) • A₀' + t • C₁') +
                        β₂ • ((1 - t) • A₀' + t • D₁')) (z₀ + slope * t)))) := by
    intro A₀ B₁ C₁ D₁ A₀' B₁' C₁' D₁' z₀ slope Td Tt
    have hDet_d : tetDet Td = det2D (C₁ - B₁) (D₁ - B₁) := by
      simp only [Td, tetDet, det3Vec, det2D, hSub_i, hMk_0, hMk_1, hMk_2,
        Prod.fst_sub, Prod.snd_sub]
      ring
    have hDet_t : tetDet Tt = slope * det2D (C₁' - B₁') (D₁' - B₁') := by
      simp only [Tt, tetDet, det3Vec, det2D, hSub_i, hMk_0, hMk_1, hMk_2,
        Prod.fst_sub, Prod.snd_sub]
      ring
    refine ⟨hDet_d, hDet_t, fun hDet => ?_⟩
    have hB := hTetBary Td Tt hDet
    have hZ_bary : ∀ x : R3, x 2 = tetBary1 Td x + tetBary2 Td x + tetBary3 Td x := by
      intro x
      have hx := hB.2.2.2.2 x
      have hx2 := congrArg (fun v : R3 => v 2) hx
      dsimp only [Td] at hx2
      rw [hMk_lin4, hMk_2] at hx2
      linarith
    have hHeight : ∀ x : R3, (tetAffineMap Td Tt x) 2 = z₀ + slope * (x 2) := by
      intro x
      let b₀ := tetBary0 Td x; let b₁ := tetBary1 Td x
      let b₂ := tetBary2 Td x; let b₃ := tetBary3 Td x
      have hbsum : b₀ + b₁ + b₂ + b₃ = 1 := by dsimp only [b₀, tetBary0, b₁, b₂, b₃]; ring
      have hx_eq : x = b₀ • Td.1 + b₁ • Td.2.1 + b₂ • Td.2.2.1 + b₃ • Td.2.2.2 := hB.2.2.2.2 x
      have hAff := (hB.2.2.2.1 b₀ b₁ b₂ b₃ hbsum).2.2.2.2
      rw [← hx_eq] at hAff
      have hAff2 := congrArg (fun v : R3 => v 2) hAff
      dsimp only [Tt] at hAff2
      rw [hMk_lin4, hMk_2] at hAff2
      rw [hAff2, hZ_bary x]
      dsimp only [b₀, b₁, b₂, b₃] at hbsum ⊢
      linear_combination z₀ * hbsum
    have hBound : ∀ x ∈ polyCellSet (tetCell Td), x 2 ∈ Set.Icc (0 : ℝ) 1 := by
      intro x hx
      obtain ⟨hb0, hb1, hb2, hb3⟩ := (hB.1 x).mp hx
      have hbsum : tetBary0 Td x + tetBary1 Td x + tetBary2 Td x + tetBary3 Td x = 1 := by
        dsimp only [tetBary0]; ring
      rw [hZ_bary x]
      exact ⟨by linarith, by linarith⟩

    have hApex0 : ∀ p : ℝ × ℝ,
        mkCubePt p 0 ∈ polyCellSet (tetCell Td) ↔
          p = A₀ ∧ tetAffineMap Td Tt (mkCubePt p 0) = mkCubePt A₀' z₀ := by
      intro p
      have hA0_comb : mkCubePt A₀ 0 =
          (1 : ℝ) • Td.1 + (0 : ℝ) • Td.2.1 + (0 : ℝ) • Td.2.2.1 + (0 : ℝ) • Td.2.2.2 := by
        dsimp only [Td]; rw [hMk_lin4]; congr 1 <;> simp
      have hEv0 := hB.2.2.2.1 (1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (by norm_num)
      have hMapA0 : tetAffineMap Td Tt (mkCubePt A₀ 0) = mkCubePt A₀' z₀ := by
        rw [hA0_comb, hEv0.2.2.2.2]
        dsimp only [Tt]; rw [hMk_lin4]; congr 1 <;> simp
      constructor
      · intro hx
        let x := mkCubePt p 0
        obtain ⟨hb0, hb1, hb2, hb3⟩ := (hB.1 x).mp hx
        have hz123 : tetBary1 Td x + tetBary2 Td x + tetBary3 Td x = 0 := by
          have hz := hZ_bary x; dsimp only [x] at hz; rw [hMk_2] at hz; exact hz.symm
        have hb1_0 : tetBary1 Td x = 0 := by linarith
        have hb2_0 : tetBary2 Td x = 0 := by linarith
        have hb3_0 : tetBary3 Td x = 0 := by linarith
        have hb0_1 : tetBary0 Td x = 1 := by dsimp only [tetBary0]; linarith
        have hx_rec := hB.2.2.2.2 x
        rw [hb0_1, hb1_0, hb2_0, hb3_0] at hx_rec
        dsimp only [Td] at hx_rec
        rw [hMk_lin4] at hx_rec
        have hp_eq : p = A₀ := by simpa using (hMk_inj hx_rec).1
        exact ⟨hp_eq, hp_eq ▸ hMapA0⟩
      · rintro ⟨rfl, _⟩
        rw [hA0_comb, hB.1, hEv0.1, hEv0.2.1, hEv0.2.2.1, hEv0.2.2.2.1]
        exact ⟨zero_le_one, le_rfl, le_rfl, le_rfl⟩

    refine ⟨hHeight, hBound, hApex0, fun t ht p => ?_⟩
    have hUniv : ∀ (β₀ β₁ β₂ : ℝ), β₀ + β₁ + β₂ = 1 →
        let b₀ := 1 - t
        let b₁ := t * β₀
        let b₂ := t * β₁
        let b₃ := t * β₂
        b₀ + b₁ + b₂ + b₃ = 1 ∧
        mkCubePt (β₀ • ((1 - t) • A₀ + t • B₁) +
                  β₁ • ((1 - t) • A₀ + t • C₁) +
                  β₂ • ((1 - t) • A₀ + t • D₁)) t =
          b₀ • Td.1 + b₁ • Td.2.1 + b₂ • Td.2.2.1 + b₃ • Td.2.2.2 ∧
        mkCubePt (β₀ • ((1 - t) • A₀' + t • B₁') +
                  β₁ • ((1 - t) • A₀' + t • C₁') +
                  β₂ • ((1 - t) • A₀' + t • D₁')) (z₀ + slope * t) =
          b₀ • Tt.1 + b₁ • Tt.2.1 + b₂ • Tt.2.2.1 + b₃ • Tt.2.2.2 := by
      intro β₀ β₁ β₂ hβsum
      have hβ₀_eq : β₀ = 1 - β₁ - β₂ := by linarith
      have hbs : (1 - t) + t * β₀ + t * β₁ + t * β₂ = 1 := by
        rw [hβ₀_eq]; ring
      refine ⟨hbs, ?_, ?_⟩
      · dsimp only [Td]
        rw [hMk_lin4]
        congr 1
        · ext <;>
            simp only [hβ₀_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
              smul_eq_mul] <;> ring
        · rw [hβ₀_eq]; ring
      · dsimp only [Tt]
        rw [hMk_lin4]
        congr 1
        · ext <;>
            simp only [hβ₀_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
              smul_eq_mul] <;> ring
        · rw [hβ₀_eq]; ring
    refine ⟨?_, ?_⟩
    · constructor
      · intro hx
        let x := mkCubePt p t
        obtain ⟨hb0, hb1, hb2, hb3⟩ := (hB.1 x).mp hx
        have hb123 : tetBary1 Td x + tetBary2 Td x + tetBary3 Td x = t := by
          have hz := hZ_bary x; dsimp only [x] at hz; rw [hMk_2] at hz; exact hz.symm
        have hb0_t : tetBary0 Td x = 1 - t := by dsimp only [tetBary0]; linarith
        have hx_rec := hB.2.2.2.2 x
        dsimp only [Td] at hx_rec
        rw [hMk_lin4] at hx_rec
        have hp_eq : p = (1 - t) • A₀ + tetBary1 Td x • B₁ +
            tetBary2 Td x • C₁ + tetBary3 Td x • D₁ := by
          have hp0 := (hMk_inj hx_rec).1
          rwa [hb0_t] at hp0
        rcases eq_or_lt_of_le ht.1 with ht0_eq | ht_pos
        · subst ht0_eq
          have hz1 : tetBary1 Td x = 0 := by linarith
          have hz2 : tetBary2 Td x = 0 := by linarith
          have hz3 : tetBary3 Td x = 0 := by linarith
          refine ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, ?_⟩
          rw [hp_eq, hz1, hz2, hz3]
          ext <;> simp
        · have ht_ne : t ≠ 0 := ne_of_gt ht_pos
          refine ⟨tetBary1 Td x / t, tetBary2 Td x / t, tetBary3 Td x / t,
            div_nonneg hb1 (le_of_lt ht_pos), div_nonneg hb2 (le_of_lt ht_pos),
            div_nonneg hb3 (le_of_lt ht_pos), by field_simp; linarith, ?_⟩
          rw [hp_eq]
          ext
          · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
            field_simp [ht_ne]
            linear_combination -(1 - t) * A₀.1 * hb123
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            field_simp [ht_ne]
            linear_combination -(1 - t) * A₀.2 * hb123
      · rintro ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, rfl⟩
        obtain ⟨hbs, hDom, _⟩ := hUniv β₀ β₁ β₂ hβsum
        have hEv := hB.2.2.2.1 (1 - t) (t * β₀) (t * β₁) (t * β₂) hbs
        rw [hDom, hB.1, hEv.1, hEv.2.1, hEv.2.2.1, hEv.2.2.2.1]
        exact ⟨by linarith [ht.2], mul_nonneg ht.1 hβ₀, mul_nonneg ht.1 hβ₁, mul_nonneg ht.1 hβ₂⟩
    · intro β₀ β₁ β₂ hβsum
      obtain ⟨hbs, hDom, hTgt⟩ := hUniv β₀ β₁ β₂ hβsum
      have hEv := hB.2.2.2.1 (1 - t) (t * β₀) (t * β₁) (t * β₂) hbs
      rw [hDom, hEv.2.2.2.2, ← hTgt]

  
  have hConj5 : ∀ (A₀ B₀ A₁ B₁ A₀' B₀' A₁' B₁' : ℝ × ℝ) (μ z₀ slope : ℝ) (diagA : Bool),
      0 < μ →
      B₁ - A₁ = μ • (B₀ - A₀) →
      B₁' - A₁' = μ • (B₀' - A₀') →
      let P_pos := (2 / 3 : ℝ) • A₁ + (1 / 3 : ℝ) • B₁
      let P_neg := (1 / 3 : ℝ) • A₁ + (2 / 3 : ℝ) • B₁
      let P_pos' := (2 / 3 : ℝ) • A₁' + (1 / 3 : ℝ) • B₁'
      let P_neg' := (1 / 3 : ℝ) • A₁' + (2 / 3 : ℝ) • B₁'
      let panels : List ((R3 × R3 × R3) × (R3 × R3 × R3)) :=
        [((mkCubePt A₀ 0, mkCubePt A₁ 1, mkCubePt P_pos 1),
          (mkCubePt A₀' z₀, mkCubePt A₁' (z₀ + slope), mkCubePt P_pos' (z₀ + slope))),
         ((mkCubePt B₀ 0, mkCubePt P_neg 1, mkCubePt B₁ 1),
          (mkCubePt B₀' z₀, mkCubePt P_neg' (z₀ + slope), mkCubePt B₁' (z₀ + slope)))] ++
        (if diagA then
          [((mkCubePt A₀ 0, mkCubePt P_pos 1, mkCubePt P_neg 1),
            (mkCubePt A₀' z₀, mkCubePt P_pos' (z₀ + slope), mkCubePt P_neg' (z₀ + slope))),
           ((mkCubePt A₀ 0, mkCubePt B₀ 0, mkCubePt P_neg 1),
            (mkCubePt A₀' z₀, mkCubePt B₀' z₀, mkCubePt P_neg' (z₀ + slope)))]
         else
          [((mkCubePt A₀ 0, mkCubePt B₀ 0, mkCubePt P_pos 1),
            (mkCubePt A₀' z₀, mkCubePt B₀' z₀, mkCubePt P_pos' (z₀ + slope))),
           ((mkCubePt B₀ 0, mkCubePt P_pos 1, mkCubePt P_neg 1),
            (mkCubePt B₀' z₀, mkCubePt P_pos' (z₀ + slope), mkCubePt P_neg' (z₀ + slope)))])
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ α ∈ Set.Icc (0 : ℝ) 1,
        ∃ pan ∈ panels, ∃ c₀ c₁ c₂ : ℝ,
          0 ≤ c₀ ∧ 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ c₀ + c₁ + c₂ = 1 ∧
          mkCubePt ((1 - α) • ((1 - t) • A₀ + t • A₁) + α • ((1 - t) • B₀ + t • B₁)) t =
            c₀ • pan.1.1 + c₁ • pan.1.2.1 + c₂ • pan.1.2.2 ∧
          mkCubePt ((1 - α) • ((1 - t) • A₀' + t • A₁') + α • ((1 - t) • B₀' + t • B₁'))
              (z₀ + slope * t) =
            c₀ • pan.2.1 + c₁ • pan.2.2.1 + c₂ • pan.2.2.2 := by
    intro A₀ B₀ A₁ B₁ A₀' B₀' A₁' B₁' μ z₀ slope diagA
      hμ hPar hPar' P_pos P_neg P_pos' P_neg' panels t ⟨ht0, ht1⟩ α ⟨hα0, hα1⟩
    have hμ_ne : μ ≠ 0 := ne_of_gt hμ
    have hB1 : B₁ = A₁ + μ • (B₀ - A₀) := by rw [← hPar, add_sub_cancel]
    have hB1' : B₁' = A₁' + μ • (B₀' - A₀') := by rw [← hPar', add_sub_cancel]
    let s : ℝ := α * (1 - t + t * μ)
    have h1mt_nn : 0 ≤ 1 - t := by linarith
    have hw_nn : 0 ≤ 1 - t + t * μ := by nlinarith
    have hs_nn : 0 ≤ s := mul_nonneg hα0 hw_nn
    have hs_hi : s ≤ 1 - t + t * μ := by
      calc s = α * (1 - t + t * μ) := rfl
        _ ≤ 1 * (1 - t + t * μ) := mul_le_mul_of_nonneg_right hα1 hw_nn
        _ = 1 - t + t * μ := one_mul _

    by_cases hs1 : s ≤ (1 / 3 : ℝ) * t * μ
    · let pan0 := ((mkCubePt A₀ 0, mkCubePt A₁ 1, mkCubePt P_pos 1),
                   (mkCubePt A₀' z₀, mkCubePt A₁' (z₀ + slope), mkCubePt P_pos' (z₀ + slope)))
      have hMem : pan0 ∈ panels := List.mem_append_left _ List.mem_cons_self
      let c₀ : ℝ := 1 - t
      let c₁ : ℝ := t - 3 * s / μ
      let c₂ : ℝ := 3 * s / μ
      have hc₂ : 0 ≤ c₂ := div_nonneg (by linarith) (le_of_lt hμ)
      have hc₁ : 0 ≤ c₁ := by
        dsimp only [c₁]
        have hle : 3 * s / μ ≤ t := (div_le_iff₀ hμ).mpr (by linarith)
        linarith
      refine ⟨pan0, hMem, c₀, c₁, c₂, h1mt_nn, hc₁, hc₂, by dsimp only [c₀, c₁, c₂]; ring, ?_, ?_⟩
      · dsimp only [pan0]
        rw [hMk_lin3]
        congr 1
        · dsimp only [P_pos, c₀, c₁, c₂, s]
          rw [hB1]
          ext <;>
            simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
              Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
            field_simp [hμ_ne] <;> ring
        · dsimp only [c₀, c₁, c₂]; ring
      · dsimp only [pan0]
        rw [hMk_lin3]
        congr 1
        · dsimp only [P_pos', c₀, c₁, c₂, s]
          rw [hB1']
          ext <;>
            simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
              Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
            field_simp [hμ_ne] <;> ring
        · dsimp only [c₀, c₁, c₂]; ring
    · by_cases hs3 : 1 - t + (2 / 3 : ℝ) * t * μ ≤ s
      · let pan1 := ((mkCubePt B₀ 0, mkCubePt P_neg 1, mkCubePt B₁ 1),
                     (mkCubePt B₀' z₀, mkCubePt P_neg' (z₀ + slope), mkCubePt B₁' (z₀ + slope)))
        have hMem : pan1 ∈ panels :=
          List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
        let δ : ℝ := 1 - t + t * μ - s
        let c₀ : ℝ := 1 - t
        let c₁ : ℝ := 3 * δ / μ
        let c₂ : ℝ := t - 3 * δ / μ
        have hδ_nn : 0 ≤ δ := by dsimp only [δ]; linarith
        have hc₁ : 0 ≤ c₁ := div_nonneg (by linarith) (le_of_lt hμ)
        have hc₂ : 0 ≤ c₂ := by
          dsimp only [c₂]
          have hle : 3 * δ / μ ≤ t := (div_le_iff₀ hμ).mpr (by dsimp only [δ]; linarith)
          linarith
        refine ⟨pan1, hMem, c₀, c₁, c₂, h1mt_nn, hc₁, hc₂, by dsimp only [c₀, c₁, c₂]; ring, ?_, ?_⟩
        · dsimp only [pan1]
          rw [hMk_lin3]
          congr 1
          · dsimp only [P_neg, c₀, c₁, c₂, δ, s]
            rw [hB1]
            ext <;>
              simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
                Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
              field_simp [hμ_ne] <;> ring
          · dsimp only [c₀, c₁, c₂]; ring
        · dsimp only [pan1]
          rw [hMk_lin3]
          congr 1
          · dsimp only [P_neg', c₀, c₁, c₂, δ, s]
            rw [hB1']
            ext <;>
              simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
                Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
              field_simp [hμ_ne] <;> ring
          · dsimp only [c₀, c₁, c₂]; ring
      · have hs_gt1 : (1 / 3 : ℝ) * t * μ < s := lt_of_not_ge hs1
        have hs_lt3 : s < 1 - t + (2 / 3 : ℝ) * t * μ := lt_of_not_ge hs3
        cases diagA
        · by_cases hsmid : s ≤ 1 - t + (1 / 3 : ℝ) * t * μ
          · let pan2F := ((mkCubePt A₀ 0, mkCubePt B₀ 0, mkCubePt P_pos 1),
                          (mkCubePt A₀' z₀, mkCubePt B₀' z₀, mkCubePt P_pos' (z₀ + slope)))
            have hMem : pan2F ∈ panels := List.mem_append_right _ (by simp [pan2F])
            let c₀ : ℝ := 1 - t + (1 / 3 : ℝ) * t * μ - s
            let c₁ : ℝ := s - (1 / 3 : ℝ) * t * μ
            let c₂ : ℝ := t
            refine ⟨pan2F, hMem, c₀, c₁, c₂, by dsimp only [c₀]; linarith,
              by dsimp only [c₁]; linarith, ht0, by dsimp only [c₀, c₁, c₂]; ring, ?_, ?_⟩
            · dsimp only [pan2F]
              rw [hMk_lin3]
              congr 1
              · dsimp only [P_pos, c₀, c₁, c₂, s]
                rw [hB1]
                ext <;>
                  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
                    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
              · dsimp only [c₀, c₁, c₂]; ring
            · dsimp only [pan2F]
              rw [hMk_lin3]
              congr 1
              · dsimp only [P_pos', c₀, c₁, c₂, s]
                rw [hB1']
                ext <;>
                  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
                    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
              · dsimp only [c₀, c₁, c₂]; ring
          · let pan3F := ((mkCubePt B₀ 0, mkCubePt P_pos 1, mkCubePt P_neg 1),
                          (mkCubePt B₀' z₀, mkCubePt P_pos' (z₀ + slope), mkCubePt P_neg' (z₀ + slope)))
            have hMem : pan3F ∈ panels := List.mem_append_right _ (by simp [pan3F])
            let u : ℝ := s - (1 - t)
            let c₀ : ℝ := 1 - t
            let c₁ : ℝ := 2 * t - 3 * u / μ
            let c₂ : ℝ := 3 * u / μ - t
            have hc₁ : 0 ≤ c₁ := by
              dsimp only [c₁]
              have hle : 3 * u / μ ≤ 2 * t := (div_le_iff₀ hμ).mpr (by dsimp only [u]; linarith)
              linarith
            have hc₂ : 0 ≤ c₂ := by
              dsimp only [c₂]
              have hge : t ≤ 3 * u / μ := (le_div_iff₀ hμ).mpr (by dsimp only [u]; linarith)
              linarith
            refine ⟨pan3F, hMem, c₀, c₁, c₂, h1mt_nn, hc₁, hc₂,
              by dsimp only [c₀, c₁, c₂]; ring, ?_, ?_⟩
            · dsimp only [pan3F]
              rw [hMk_lin3]
              congr 1
              · dsimp only [P_pos, P_neg, c₀, c₁, c₂, u, s]
                rw [hB1]
                ext <;>
                  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
                    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
                  field_simp [hμ_ne] <;> ring
              · dsimp only [c₀, c₁, c₂]; ring
            · dsimp only [pan3F]
              rw [hMk_lin3]
              congr 1
              · dsimp only [P_pos', P_neg', c₀, c₁, c₂, u, s]
                rw [hB1']
                ext <;>
                  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
                    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
                  field_simp [hμ_ne] <;> ring
              · dsimp only [c₀, c₁, c₂]; ring
        · by_cases hsmid : s ≤ (2 / 3 : ℝ) * t * μ
          · let pan2T := ((mkCubePt A₀ 0, mkCubePt P_pos 1, mkCubePt P_neg 1),
                          (mkCubePt A₀' z₀, mkCubePt P_pos' (z₀ + slope), mkCubePt P_neg' (z₀ + slope)))
            have hMem : pan2T ∈ panels := List.mem_append_right _ (by simp [pan2T])
            let c₀ : ℝ := 1 - t
            let c₁ : ℝ := 2 * t - 3 * s / μ
            let c₂ : ℝ := 3 * s / μ - t
            have hc₁ : 0 ≤ c₁ := by
              dsimp only [c₁]
              have hle : 3 * s / μ ≤ 2 * t := (div_le_iff₀ hμ).mpr (by linarith)
              linarith
            have hc₂ : 0 ≤ c₂ := by
              dsimp only [c₂]
              have hge : t ≤ 3 * s / μ := (le_div_iff₀ hμ).mpr (by linarith)
              linarith
            refine ⟨pan2T, hMem, c₀, c₁, c₂, h1mt_nn, hc₁, hc₂,
              by dsimp only [c₀, c₁, c₂]; ring, ?_, ?_⟩
            · dsimp only [pan2T]
              rw [hMk_lin3]
              congr 1
              · dsimp only [P_pos, P_neg, c₀, c₁, c₂, s]
                rw [hB1]
                ext <;>
                  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
                    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
                  field_simp [hμ_ne] <;> ring
              · dsimp only [c₀, c₁, c₂]; ring
            · dsimp only [pan2T]
              rw [hMk_lin3]
              congr 1
              · dsimp only [P_pos', P_neg', c₀, c₁, c₂, s]
                rw [hB1']
                ext <;>
                  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
                    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
                  field_simp [hμ_ne] <;> ring
              · dsimp only [c₀, c₁, c₂]; ring
          · let pan3T := ((mkCubePt A₀ 0, mkCubePt B₀ 0, mkCubePt P_neg 1),
                          (mkCubePt A₀' z₀, mkCubePt B₀' z₀, mkCubePt P_neg' (z₀ + slope)))
            have hMem : pan3T ∈ panels := List.mem_append_right _ (by simp [pan3T])
            let c₀ : ℝ := 1 - t + (2 / 3 : ℝ) * t * μ - s
            let c₁ : ℝ := s - (2 / 3 : ℝ) * t * μ
            let c₂ : ℝ := t
            refine ⟨pan3T, hMem, c₀, c₁, c₂, by dsimp only [c₀]; linarith,
              by dsimp only [c₁]; linarith, ht0, by dsimp only [c₀, c₁, c₂]; ring, ?_, ?_⟩
            · dsimp only [pan3T]
              rw [hMk_lin3]
              congr 1
              · dsimp only [P_neg, c₀, c₁, c₂, s]
                rw [hB1]
                ext <;>
                  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
                    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
              · dsimp only [c₀, c₁, c₂]; ring
            · dsimp only [pan3T]
              rw [hMk_lin3]
              congr 1
              · dsimp only [P_neg', c₀, c₁, c₂, s]
                rw [hB1']
                ext <;>
                  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
                    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
              · dsimp only [c₀, c₁, c₂]; ring

  
  have hConj6 : ∀ (X : Set R3) (cells : List PolyCell3) (F : R3 → R3),
      (IsPolyCellPartition X cells →
        IsPolyCellPartition (reflectZ ⁻¹' X) (cells.map reflectZPolyCell)) ∧
      (IsPiecewiseAffineMapOn X F →
        IsPiecewiseAffineMapOn (reflectZ ⁻¹' X) (fun x => F (reflectZ x))) := by
    have hRefl_0 : ∀ x : R3, (reflectZ x) 0 = x 0 := fun _ => rfl
    have hRefl_1 : ∀ x : R3, (reflectZ x) 1 = x 1 := fun _ => rfl
    have hRefl_2 : ∀ x : R3, (reflectZ x) 2 = -(x 2) := fun _ => rfl
    have hRefl_invol : ∀ x : R3, reflectZ (reflectZ x) = x := by
      intro x
      refine hR3_ext (by rw [hRefl_0, hRefl_0]) (by rw [hRefl_1, hRefl_1]) ?_
      rw [hRefl_2, hRefl_2, neg_neg]
    let reflectZLin : R3 →ₗ[ℝ] R3 := {
      toFun := reflectZ
      map_add' := fun x y =>
        hR3_ext (by simp only [hAdd_i, hRefl_0])
          (by simp only [hAdd_i, hRefl_1])
          (by simp only [hAdd_i, hRefl_2]; ring)
      map_smul' := fun r x =>
        hR3_ext (by simp only [RingHom.id_apply, hSmul_i, hRefl_0])
          (by simp only [RingHom.id_apply, hSmul_i, hRefl_1])
          (by simp only [RingHom.id_apply, hSmul_i, hRefl_2]; ring)
    }
    have hRefl_cont : Continuous reflectZ := reflectZLin.continuous_of_finiteDimensional
    let reflectZHomeo : R3 ≃ₜ R3 := {
      toFun := reflectZ
      invFun := reflectZ
      left_inv := hRefl_invol
      right_inv := hRefl_invol
      continuous_toFun := hRefl_cont
      continuous_invFun := hRefl_cont
    }
    have hRefl_inner : ∀ n x : R3, inner ℝ (reflectZ n) x = inner ℝ n (reflectZ x) := by
      intro n x
      rw [hInner, hInner, hRefl_0, hRefl_1, hRefl_2, hRefl_0, hRefl_1, hRefl_2]
      ring
    have hCell_pre : ∀ H : PolyCell3,
        polyCellSet (reflectZPolyCell H) = reflectZ ⁻¹' polyCellSet H := by
      intro H
      ext x
      simp only [polyCellSet, reflectZPolyCell, Set.mem_ofPred_eq, Set.mem_preimage,
        List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, hRefl_inner]
    have hInt_pre : ∀ H : PolyCell3,
        interior (polyCellSet (reflectZPolyCell H)) =
          reflectZ ⁻¹' interior (polyCellSet H) := by
      intro H
      rw [hCell_pre H]
      exact (reflectZHomeo.preimage_interior (polyCellSet H)).symm

    have hPartPull : ∀ {Y : Set R3} {L : List PolyCell3},
        IsPolyCellPartition Y L →
        IsPolyCellPartition (reflectZ ⁻¹' Y) (L.map reflectZPolyCell) := by
      rintro Y L ⟨hNe, hDisj, hUnion⟩
      refine ⟨?_, ?_, ?_⟩
      · intro H' hH'
        rcases List.mem_map.mp hH' with ⟨H, hH, rfl⟩
        obtain ⟨y, hy⟩ := hNe H hH
        refine ⟨reflectZ y, ?_⟩
        rw [hInt_pre H, Set.mem_preimage, hRefl_invol y]
        exact hy
      · intro i j hij
        have hi_lt : i.val < L.length := by simpa [List.length_map] using i.isLt
        have hj_lt : j.val < L.length := by simpa [List.length_map] using j.isLt
        let i₀ : Fin L.length := ⟨i.val, hi_lt⟩
        let j₀ : Fin L.length := ⟨j.val, hj_lt⟩
        have hij₀ : i₀ ≠ j₀ :=
          fun h => hij (Fin.ext (congrArg (fun u : Fin L.length => u.val) h))
        have hgi : (L.map reflectZPolyCell)[i] = reflectZPolyCell (L[i₀]) := by
          simp [i₀]
        have hgj : (L.map reflectZPolyCell)[j] = reflectZPolyCell (L[j₀]) := by
          simp [j₀]
        rw [hgi, hgj, hInt_pre, hInt_pre]
        exact (hDisj i₀ j₀ hij₀).preimage reflectZ
      · ext x
        simp only [Set.mem_preimage, hUnion, Set.mem_ofPred_eq, List.mem_map,
          exists_exists_and_eq_and, hCell_pre]

    intro X cells F
    refine ⟨hPartPull, ?_⟩
    rintro ⟨hCont, cells_F, hPart_F, hAff_F⟩
    refine ⟨hCont.comp hRefl_cont.continuousOn (fun _ hx => hx),
      cells_F.map reflectZPolyCell, hPartPull hPart_F, ?_⟩
    intro H' hH'
    rcases List.mem_map.mp hH' with ⟨H, hH, rfl⟩
    obtain ⟨A, hEqA⟩ := hAff_F H hH
    refine ⟨A.comp reflectZLin.toAffineMap, ?_⟩
    intro x hx
    rw [hCell_pre H] at hx
    change F (reflectZ x) = (A.comp reflectZLin.toAffineMap) x
    rw [AffineMap.comp_apply]
    exact hEqA hx

  exact ⟨hTetBary, hConj2, hConj3, hConj4, hConj5, hConj6⟩


theorem subdiv_poly2d_simple_and_winding_invariance : ∀ (hWind : WindingEngineSpec) (Q : List (ℝ × ℝ)) (subPts : ℕ → List ℝ),
      IsSimplePoly2D Q →
      (∀ m : ℕ, m < Q.length → List.IsChain (· < ·) ((0 : ℝ) :: (subPts m ++ [1]))) →
      let Q_sub := subdivPoly2D Q subPts
      IsSimplePoly2D Q_sub ∧
      polyEdgeSet2D Q_sub = polyEdgeSet2D Q ∧
      (∀ x : ℝ × ℝ, wRay Q_sub x = wRay Q x) ∧
      jordanDisk2D Q_sub = jordanDisk2D Q :=
by
  intro hWind Q subPts hSimple hChain Q_sub
  obtain ⟨hL3, hNeQ, hAdjQ, hDisjQ⟩ := hSimple
  let L : ℕ := Q.length
  have hL_pos : 0 < L := by omega

  have hGetEq : ∀ {α : Type} (K : List α) {a b : ℕ} (ha : a < K.length) (hb : b < K.length),
      a = b → K[a]'ha = K[b]'hb := by
    intro α K a b _ _ hab
    subst hab
    rfl

  have hGetListEq : ∀ {α : Type} {l₁ l₂ : List α} (hl : l₁ = l₂) (i : ℕ)
      (h₁ : i < l₁.length) (h₂ : i < l₂.length), l₁[i]'h₁ = l₂[i]'h₂ := by
    intro α l₁ l₂ hl i _ _
    subst hl
    rfl

  have hGetD : ∀ (l : List ℝ) (i : ℕ) (hi : i < l.length), l.getD i 0 = l[i]'hi := by
    intro l i hi
    induction l generalizing i with
    | nil => cases hi
    | cons hd tl ih =>
      cases i with
      | zero => simp
      | succ j =>
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
        simpa using ih j hi

  have hFlatSum : ∀ {α β : Type} (xs : List α) (G : α → List β) (H : β → ℤ),
      ((xs.flatMap G).map H).sum = (xs.map (fun a => ((G a).map H).sum)).sum := by
    intro α β xs G H
    induction xs with
    | nil => rfl
    | cons hd tl ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

  have hCrossSame : ∀ (u x : ℝ × ℝ), edgeCrossInt u u x = 0 := by
    intro u x
    have hFalse : ¬ (u.2 ≤ x.2 ∧ x.2 < u.2) :=
      fun h => lt_irrefl u.2 (lt_of_le_of_lt h.1 h.2)
    simp only [edgeCrossInt, hFalse, ↓reduceIte]

  let phiPt : (ℝ × ℝ) → (ℝ × ℝ) → ℝ → ℝ × ℝ :=
    fun a b α => (1 - α) • a + α • b

  have hPhi0 : ∀ a b : ℝ × ℝ, phiPt a b 0 = a := by
    intro a b
    dsimp only [phiPt]
    simp

  have hPhi1 : ∀ a b : ℝ × ℝ, phiPt a b 1 = b := by
    intro a b
    dsimp only [phiPt]
    simp

  have hPhiComp : ∀ (a b : ℝ × ℝ) (α β θ : ℝ),
      (1 - θ) • phiPt a b α + θ • phiPt a b β = phiPt a b ((1 - θ) * α + θ * β) := by
    intro a b α β θ
    ext <;> dsimp only [phiPt] <;>
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;>
      ring

  have hPhiInj : ∀ {a b : ℝ × ℝ}, a ≠ b → Function.Injective (phiPt a b) := by
    intro a b hab α β hEq
    by_contra hne
    have hsub : α - β ≠ 0 := sub_ne_zero.mpr hne
    have h1 : (1 - α) * a.1 + α * b.1 = (1 - β) * a.1 + β * b.1 := by
      simpa only [phiPt, Prod.smul_fst, Prod.fst_add, smul_eq_mul] using congrArg Prod.fst hEq
    have h2 : (1 - α) * a.2 + α * b.2 = (1 - β) * a.2 + β * b.2 := by
      simpa only [phiPt, Prod.smul_snd, Prod.snd_add, smul_eq_mul] using congrArg Prod.snd hEq
    have hd1 : (α - β) * (b.1 - a.1) = 0 := by linarith
    have hd2 : (α - β) * (b.2 - a.2) = 0 := by linarith
    have hb1 : b.1 - a.1 = 0 := (mul_eq_zero.mp hd1).resolve_left hsub
    have hb2 : b.2 - a.2 = 0 := (mul_eq_zero.mp hd2).resolve_left hsub
    exact hab (Prod.ext (by linarith) (by linarith))

  have hSegPhiIff : ∀ (a b : ℝ × ℝ) {α β : ℝ}, α ≤ β → ∀ x : ℝ × ℝ,
      x ∈ segment ℝ (phiPt a b α) (phiPt a b β) ↔ ∃ τ ∈ Set.Icc α β, phiPt a b τ = x := by
    intro a b α β hαβ x
    constructor
    · rintro ⟨u, θ, hu, hθ, huθ, rfl⟩
      have hu_eq : u = 1 - θ := by linarith
      rw [hu_eq, hPhiComp]
      refine ⟨(1 - θ) * α + θ * β, ⟨?_, ?_⟩, rfl⟩
      · nlinarith
      · nlinarith
    · rintro ⟨τ, ⟨hlo, hhi⟩, rfl⟩
      rcases eq_or_lt_of_le hαβ with rfl | hlt
      · have hτ : τ = α := le_antisymm hhi hlo
        subst hτ
        exact left_mem_segment ℝ _ _
      · let θ : ℝ := (τ - α) / (β - α)
        have hpos : 0 < β - α := sub_pos.mpr hlt
        have hne : β - α ≠ 0 := ne_of_gt hpos
        have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hlo) (le_of_lt hpos)
        have hθ1 : θ ≤ 1 := (div_le_one hpos).mpr (sub_le_sub_right hhi α)
        refine ⟨1 - θ, θ, by linarith, hθ0, by ring, ?_⟩
        rw [hPhiComp]
        congr 1
        dsimp only [θ]
        field_simp
        ring

  let augPts : List ℝ → List ℝ := fun ts => (0 : ℝ) :: (ts ++ [1])
  let lam : List ℝ → ℕ → ℝ := fun ts s => (augPts ts).getD s 0
  let edgePt : (ℝ × ℝ) → (ℝ × ℝ) → List ℝ → ℕ → ℝ × ℝ :=
    fun a b ts s => phiPt a b (lam ts s)

  have hAugLen : ∀ ts : List ℝ, (augPts ts).length = ts.length + 2 := by
    intro ts
    simp [augPts]

  have hLam0 : ∀ ts : List ℝ, lam ts 0 = 0 := fun _ => rfl

  have hLamEnd : ∀ ts : List ℝ, lam ts (ts.length + 1) = 1 := by
    intro ts
    let B_par : List ℝ := (0 : ℝ) :: ts
    have hAugEq : augPts ts = B_par ++ [1] := rfl
    have hLenB : B_par.length = ts.length + 1 := rfl
    have hlt : ts.length + 1 < (B_par ++ [1]).length := by simp [B_par]
    dsimp only [lam]
    rw [hAugEq, hGetD (B_par ++ [1]) (ts.length + 1) hlt,
        List.getElem_append_right (by omega)]
    simp [B_par]

  have hLamLtB : ∀ (ts : List ℝ) (s : ℕ) (hs : s < ((0 : ℝ) :: ts).length),
      lam ts s = ((0 : ℝ) :: ts)[s]'hs := by
    intro ts s hs
    let B_par : List ℝ := (0 : ℝ) :: ts
    have hAugEq : augPts ts = B_par ++ [1] := rfl
    have hlt : s < (B_par ++ [1]).length := by
      rw [List.length_append]
      exact Nat.lt_of_lt_of_le hs (Nat.le_add_right _ _)
    dsimp only [lam]
    rw [hAugEq, hGetD (B_par ++ [1]) s hlt, List.getElem_append_left hs]

  have hLamLt : ∀ {ts : List ℝ}, List.IsChain (· < ·) (augPts ts) →
      ∀ {s₁ s₂ : ℕ}, s₁ < s₂ → s₂ ≤ ts.length + 1 → lam ts s₁ < lam ts s₂ := by
    intro ts hCh s₁ s₂ hs12 hs2
    have hPW : List.Pairwise (· < ·) (augPts ts) := List.isChain_iff_pairwise.mp hCh
    have h1 : s₁ < (augPts ts).length := by rw [hAugLen]; omega
    have h2 : s₂ < (augPts ts).length := by rw [hAugLen]; omega
    dsimp only [lam]
    rw [hGetD (augPts ts) s₁ h1, hGetD (augPts ts) s₂ h2]
    exact List.pairwise_iff_getElem.mp hPW s₁ s₂ h1 h2 hs12

  have hLamLe : ∀ {ts : List ℝ}, List.IsChain (· < ·) (augPts ts) →
      ∀ {s₁ s₂ : ℕ}, s₁ ≤ s₂ → s₂ ≤ ts.length + 1 → lam ts s₁ ≤ lam ts s₂ := by
    intro ts hCh s₁ s₂ hs12 hs2
    rcases eq_or_lt_of_le hs12 with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (hLamLt hCh hlt hs2)

  have hEdgePt0 : ∀ (a b : ℝ × ℝ) (ts : List ℝ), edgePt a b ts 0 = a := by
    intro a b ts
    dsimp only [edgePt]
    rw [hLam0, hPhi0]

  have hEdgePtEnd : ∀ (a b : ℝ × ℝ) (ts : List ℝ), edgePt a b ts (ts.length + 1) = b := by
    intro a b ts
    dsimp only [edgePt]
    rw [hLamEnd, hPhi1]

  have hBlockGet : ∀ (a b : ℝ × ℝ) (ts : List ℝ) (s : ℕ)
      (hs : s < (((0 : ℝ) :: ts).map (phiPt a b)).length),
      (((0 : ℝ) :: ts).map (phiPt a b))[s]'hs = edgePt a b ts s := by
    intro a b ts s hs
    rw [List.getElem_map]
    dsimp only [edgePt]
    congr 1
    exact (hLamLtB ts s (by simpa only [List.length_map] using hs)).symm

  have hSubNe : ∀ {a b : ℝ × ℝ} {ts : List ℝ}, a ≠ b → List.IsChain (· < ·) (augPts ts) →
      ∀ {s : ℕ}, s < ts.length + 1 → edgePt a b ts s ≠ edgePt a b ts (s + 1) := by
    intro a b ts hab hCh s hs hEq
    exact ne_of_lt (hLamLt hCh (Nat.lt_succ_self s) hs) (hPhiInj hab hEq)

  have hSubSub : ∀ {a b : ℝ × ℝ} {ts : List ℝ}, List.IsChain (· < ·) (augPts ts) →
      ∀ {s : ℕ}, s < ts.length + 1 →
      segment ℝ (edgePt a b ts s) (edgePt a b ts (s + 1)) ⊆ segment ℝ a b := by
    intro a b ts hCh s hs x hx
    have hle : lam ts s ≤ lam ts (s + 1) := hLamLe hCh (Nat.le_succ s) hs
    obtain ⟨τ, ⟨hτ_lo, hτ_hi⟩, rfl⟩ := (hSegPhiIff a b hle x).mp hx
    have h0_le : 0 ≤ τ := by
      have h0 : 0 ≤ lam ts s := by
        rw [← hLam0 ts]
        exact hLamLe hCh (Nat.zero_le s) (by omega)
      linarith
    have h_le1 : τ ≤ 1 := by
      have h1 : lam ts (s + 1) ≤ 1 := by
        rw [← hLamEnd ts]
        exact hLamLe hCh hs le_rfl
      linarith
    have hMem01 : phiPt a b τ ∈ segment ℝ (phiPt a b 0) (phiPt a b 1) :=
      (hSegPhiIff a b zero_le_one _).mpr ⟨τ, ⟨h0_le, h_le1⟩, rfl⟩
    rwa [hPhi0, hPhi1] at hMem01

  have hSubCover : ∀ {a b : ℝ × ℝ} {ts : List ℝ}, List.IsChain (· < ·) (augPts ts) →
      ∀ {x : ℝ × ℝ}, x ∈ segment ℝ a b →
      ∃ s : ℕ, s < ts.length + 1 ∧ x ∈ segment ℝ (edgePt a b ts s) (edgePt a b ts (s + 1)) := by
    intro a b ts hCh x hx
    have hx' : x ∈ segment ℝ (phiPt a b 0) (phiPt a b 1) := by
      rwa [hPhi0, hPhi1]
    obtain ⟨τ, ⟨hτ0, hτ1⟩, rfl⟩ := (hSegPhiIff a b zero_le_one x).mp hx'
    have hFind : ∀ k : ℕ, k ≤ ts.length + 1 → 1 ≤ k → τ ≤ lam ts k →
        ∃ s : ℕ, s < k ∧ lam ts s ≤ τ ∧ τ ≤ lam ts (s + 1) := by
      intro k
      induction k with
      | zero =>
        intro _ hk1 _
        omega
      | succ k' ih =>
        intro hk_le _ hτk
        rcases Nat.eq_zero_or_pos k' with rfl | hk'_pos
        · refine ⟨0, Nat.zero_lt_one, ?_, hτk⟩
          rw [hLam0]
          exact hτ0
        · rcases le_total τ (lam ts k') with hle | hge
          · obtain ⟨s, hs, h1, h2⟩ := ih (by omega) hk'_pos hle
            exact ⟨s, Nat.lt_succ_of_lt hs, h1, h2⟩
          · exact ⟨k', Nat.lt_succ_self k', hge, hτk⟩
    obtain ⟨s, hs, h1, h2⟩ := hFind (ts.length + 1) le_rfl (by omega) (by rwa [hLamEnd])
    refine ⟨s, hs, ?_⟩
    exact (hSegPhiIff a b (hLamLe hCh (Nat.le_succ s) hs) _).mpr ⟨τ, ⟨h1, h2⟩, rfl⟩

  have hSubAdj : ∀ {a b : ℝ × ℝ} {ts : List ℝ}, a ≠ b → List.IsChain (· < ·) (augPts ts) →
      ∀ {s : ℕ}, s + 1 < ts.length + 1 →
      segment ℝ (edgePt a b ts s) (edgePt a b ts (s + 1)) ∩
        segment ℝ (edgePt a b ts (s + 1)) (edgePt a b ts (s + 2)) ⊆
        {edgePt a b ts (s + 1)} := by
    intro a b ts hab hCh s hs1 x ⟨hx1, hx2⟩
    have hle1 : lam ts s ≤ lam ts (s + 1) := hLamLe hCh (Nat.le_succ s) (by omega)
    have hle2 : lam ts (s + 1) ≤ lam ts (s + 2) := hLamLe hCh (Nat.le_succ (s + 1)) hs1
    obtain ⟨τ₁, ⟨_, hτ₁_hi⟩, hEq1⟩ := (hSegPhiIff a b hle1 x).mp hx1
    obtain ⟨τ₂, ⟨hτ₂_lo, _⟩, hEq2⟩ := (hSegPhiIff a b hle2 x).mp hx2
    have hτ_eq : τ₁ = τ₂ := hPhiInj hab (hEq1.trans hEq2.symm)
    have hτ_mid : τ₁ = lam ts (s + 1) := by linarith
    rw [Set.mem_singleton_iff, ← hEq1, hτ_mid]

  have hSubDisj : ∀ {a b : ℝ × ℝ} {ts : List ℝ}, a ≠ b → List.IsChain (· < ·) (augPts ts) →
      ∀ {s₁ s₂ : ℕ}, s₁ + 1 < s₂ → s₂ < ts.length + 1 →
      Disjoint (segment ℝ (edgePt a b ts s₁) (edgePt a b ts (s₁ + 1)))
               (segment ℝ (edgePt a b ts s₂) (edgePt a b ts (s₂ + 1))) := by
    intro a b ts hab hCh s₁ s₂ hs12 hs2
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have hle1 : lam ts s₁ ≤ lam ts (s₁ + 1) := hLamLe hCh (Nat.le_succ s₁) (by omega)
    have hle2 : lam ts s₂ ≤ lam ts (s₂ + 1) := hLamLe hCh (Nat.le_succ s₂) hs2
    obtain ⟨τ₁, ⟨_, hτ₁_hi⟩, hEq1⟩ := (hSegPhiIff a b hle1 x).mp hx1
    obtain ⟨τ₂, ⟨hτ₂_lo, _⟩, hEq2⟩ := (hSegPhiIff a b hle2 x).mp hx2
    have hτ_eq : τ₁ = τ₂ := hPhiInj hab (hEq1.trans hEq2.symm)
    have hlt_mid : lam ts (s₁ + 1) < lam ts s₂ := hLamLt hCh hs12 (by omega)
    linarith

  have hSubEndA : ∀ {a b : ℝ × ℝ} {ts : List ℝ}, a ≠ b → List.IsChain (· < ·) (augPts ts) →
      ∀ {s : ℕ}, s < ts.length + 1 →
      a ∈ segment ℝ (edgePt a b ts s) (edgePt a b ts (s + 1)) → s = 0 := by
    intro a b ts hab hCh s hs ha_mem
    have hle : lam ts s ≤ lam ts (s + 1) := hLamLe hCh (Nat.le_succ s) hs
    obtain ⟨τ, ⟨hτ_lo, _⟩, hEq⟩ := (hSegPhiIff a b hle a).mp ha_mem
    have hτ0 : τ = 0 := hPhiInj hab (hEq.trans (hPhi0 a b).symm)
    by_contra hs_ne
    have hs_pos : 0 < s := Nat.pos_of_ne_zero hs_ne
    have hlt0 : 0 < lam ts s := by
      rw [← hLam0 ts]
      exact hLamLt hCh hs_pos (by omega)
    linarith

  have hSubEndB : ∀ {a b : ℝ × ℝ} {ts : List ℝ}, a ≠ b → List.IsChain (· < ·) (augPts ts) →
      ∀ {s : ℕ}, s < ts.length + 1 →
      b ∈ segment ℝ (edgePt a b ts s) (edgePt a b ts (s + 1)) → s + 1 = ts.length + 1 := by
    intro a b ts hab hCh s hs hb_mem
    have hle : lam ts s ≤ lam ts (s + 1) := hLamLe hCh (Nat.le_succ s) hs
    obtain ⟨τ, ⟨_, hτ_hi⟩, hEq⟩ := (hSegPhiIff a b hle b).mp hb_mem
    have hτ1 : τ = 1 := hPhiInj hab (hEq.trans (hPhi1 a b).symm)
    by_contra hs1_ne
    have hs1_lt : s + 1 < ts.length + 1 := Nat.lt_of_le_of_ne hs hs1_ne
    have hlt1 : lam ts (s + 1) < 1 := by
      rw [← hLamEnd ts]
      exact hLamLt hCh hs1_lt le_rfl
    linarith

  have hSubCrossSum : ∀ {a b : ℝ × ℝ} {ts : List ℝ}, List.IsChain (· < ·) (augPts ts) →
      ∀ x : ℝ × ℝ,
      ((List.range (ts.length + 1)).map
        (fun s => edgeCrossInt (edgePt a b ts s) (edgePt a b ts (s + 1)) x)).sum =
      edgeCrossInt a b x := by
    intro a b ts hCh x
    have hPref : ∀ k : ℕ, k ≤ ts.length + 1 →
        ((List.range k).map
          (fun s => edgeCrossInt (edgePt a b ts s) (edgePt a b ts (s + 1)) x)).sum =
        edgeCrossInt (edgePt a b ts 0) (edgePt a b ts k) x := by
      intro k
      induction k with
      | zero =>
        intro _
        simp [hCrossSame]
      | succ k ih =>
        intro hk1
        rw [List.range_succ, List.map_append, List.sum_append, List.map_cons,
            List.map_nil, List.sum_cons, List.sum_nil, add_zero, ih (by omega)]
        have hle01 : lam ts 0 ≤ lam ts (k + 1) := hLamLe hCh (Nat.zero_le (k + 1)) hk1
        have hMem : edgePt a b ts k ∈ segment ℝ (edgePt a b ts 0) (edgePt a b ts (k + 1)) :=
          (hSegPhiIff a b hle01 _).mpr
            ⟨lam ts k,
             ⟨hLamLe hCh (Nat.zero_le k) (by omega), hLamLe hCh (Nat.le_succ k) hk1⟩,
             rfl⟩
        exact hWind.2.1 _ _ _ x hMem
    rw [hPref (ts.length + 1) le_rfl, hEdgePt0, hEdgePtEnd]

  let q₀ : Fin L → ℝ × ℝ := fun m => Q[m.val]'m.isLt
  let q₁ : Fin L → ℝ × ℝ := fun m => Q[(m.val + 1) % L]'(Nat.mod_lt _ hL_pos)
  let B : Fin L → List (ℝ × ℝ) := fun m =>
    ((0 : ℝ) :: subPts m.val).map (phiPt (q₀ m) (q₁ m))
  let p : Fin L → ℕ → ℝ × ℝ := fun m s => edgePt (q₀ m) (q₁ m) (subPts m.val) s
  let d : ℕ → ℕ := fun j => (subPts j).length + 1
  let off : ℕ → ℕ := fun k => ((List.range k).map d).sum

  have hQsub_eq : Q_sub = (List.finRange L).flatMap B := rfl

  have hD_pos : ∀ j : ℕ, 1 ≤ d j := fun _ => Nat.le_add_left 1 _

  have hOff_succ : ∀ k : ℕ, off (k + 1) = off k + d k := by
    intro k
    simp [off, List.range_succ]

  have hLe_off : ∀ k : ℕ, k ≤ off k := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [hOff_succ]
      have hd_pos := hD_pos k
      omega

  have hOff_mono : ∀ {a b : ℕ}, a ≤ b → off a ≤ off b := by
    intro a b
    induction b with
    | zero =>
      intro ha
      have ha0 : a = 0 := Nat.eq_zero_of_le_zero ha
      subst ha0
      exact le_rfl
    | succ b ih =>
      intro ha
      rcases eq_or_lt_of_le ha with rfl | hlt
      · exact le_rfl
      · exact le_trans (ih (Nat.le_of_lt_succ hlt)) (by rw [hOff_succ]; omega)

  have hBLen : ∀ m : Fin L, (B m).length = d m.val := by
    intro m
    simp [B, d]

  let N : ℕ := Q_sub.length

  have hN_eq : N = off L := by
    dsimp only [N, off]
    rw [hQsub_eq, List.length_flatMap]
    congr 1
    refine List.ext_getElem (by simp [L]) (fun j hj1 hj2 => ?_)
    simp [L, hBLen]

  have hN3 : 3 ≤ N := by
    rw [hN_eq]
    exact le_trans hL3 (hLe_off L)

  have hN_pos : 0 < N := by omega

  have hBound : ∀ (m : Fin L) (s : ℕ), s < d m.val → off m.val + s < N := by
    intro m s hs
    rw [hN_eq]
    have hle : off (m.val + 1) ≤ off L := hOff_mono m.isLt
    rw [hOff_succ] at hle
    omega

  have hRangeOff : ∀ k : ℕ,
      List.range (off k) =
        (List.range k).flatMap (fun j => (List.range (d j)).map (fun s => off j + s)) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      calc List.range (off (k + 1))
          = List.range (off k + d k) := by rw [hOff_succ]
        _ = List.range (off k) ++ (List.range (d k)).map (fun s => off k + s) := List.range_add
        _ = (List.range k).flatMap (fun j => (List.range (d j)).map (fun s => off j + s)) ++
              (List.range (d k)).map (fun s => off k + s) := by rw [ih]
        _ = (List.range k ++ [k]).flatMap
              (fun j => (List.range (d j)).map (fun s => off j + s)) := by
              rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        _ = (List.range (k + 1)).flatMap
              (fun j => (List.range (d j)).map (fun s => off j + s)) := by
              rw [← List.range_succ]

  have hDecompIdx : ∀ r : ℕ, r < N → ∃ m : Fin L, ∃ s : ℕ, s < d m.val ∧ r = off m.val + s := by
    intro r hr
    have hr' : r ∈ List.range (off L) := List.mem_range.mpr (hN_eq ▸ hr)
    rw [hRangeOff L, List.mem_flatMap] at hr'
    rcases hr' with ⟨j, hj_mem, hr_map⟩
    have hj : j < L := List.mem_range.mp hj_mem
    rcases List.mem_map.mp hr_map with ⟨s, hs_mem, hs_eq⟩
    exact ⟨⟨j, hj⟩, s, List.mem_range.mp hs_mem, hs_eq.symm⟩

  have hLookup : ∀ (m : Fin L) (s : ℕ), s < d m.val →
      ∀ hr : off m.val + s < N, Q_sub[off m.val + s]'hr = p m s := by
    intro m s hs hr
    let M₀ : List (Fin L) := List.finRange L
    have hm_M0 : m.val < M₀.length := by simp [M₀]
    have hM0_get : M₀[m.val]'hm_M0 = m := by
      ext
      simp [M₀]
    have hM0_split : M₀ = M₀.take m.val ++ (m :: M₀.drop (m.val + 1)) := by
      conv_lhs => rw [← List.take_append_drop m.val M₀]
      rw [List.drop_eq_getElem_cons hm_M0, hM0_get]
    let pre : List (ℝ × ℝ) := (M₀.take m.val).flatMap B
    let post : List (ℝ × ℝ) := (M₀.drop (m.val + 1)).flatMap B
    have hQsub_split : Q_sub = pre ++ (B m ++ post) := by
      calc Q_sub = M₀.flatMap B := hQsub_eq
        _ = (M₀.take m.val ++ (m :: M₀.drop (m.val + 1))).flatMap B := by rw [← hM0_split]
        _ = pre ++ (B m ++ post) := by rw [List.flatMap_append, List.flatMap_cons]
    have hPreLen : pre.length = off m.val := by
      dsimp only [pre, off]
      rw [List.length_flatMap]
      congr 1
      refine List.ext_getElem (by simp [M₀, Nat.le_of_lt m.isLt]) (fun j hj1 hj2 => ?_)
      simp [M₀, hBLen]
    have hIdxLt : off m.val + s < (pre ++ (B m ++ post)).length := by
      rw [← hQsub_split]
      exact hr
    refine (hGetListEq hQsub_split (off m.val + s) hr hIdxLt).trans ?_
    have hGePre : pre.length ≤ off m.val + s := by omega
    rw [List.getElem_append_right hGePre]
    have hs_Bm : s < (B m).length := by rw [hBLen]; exact hs
    have hs_rest : s < (B m ++ post).length := by rw [List.length_append]; omega
    rw [hGetEq (B m ++ post) _ hs_rest (by omega), List.getElem_append_left hs_Bm]
    exact hBlockGet (q₀ m) (q₁ m) (subPts m.val) s hs_Bm

  have hSuccIntra : ∀ (m : Fin L) (s : ℕ), s + 1 < d m.val →
      ((off m.val + s) + 1) % N = off m.val + (s + 1) := by
    intro m s hs1
    have hEq : (off m.val + s) + 1 = off m.val + (s + 1) := by omega
    rw [hEq]
    exact Nat.mod_eq_of_lt (hBound m (s + 1) hs1)

  have hSuccBoundary : ∀ (m : Fin L) (s : ℕ), s + 1 = d m.val →
      ((off m.val + s) + 1) % N = off ((m.val + 1) % L) := by
    intro m s hs1
    have hSum : (off m.val + s) + 1 = off (m.val + 1) := by
      rw [hOff_succ]
      omega
    rw [hSum]
    have hm_le : m.val + 1 ≤ L := m.isLt
    rcases Nat.lt_or_eq_of_le hm_le with hm1 | hm1
    · rw [Nat.mod_eq_of_lt hm1]
      have hltN : off (m.val + 1) < N := by
        rw [hN_eq]
        have hle : off (m.val + 2) ≤ off L := hOff_mono hm1
        rw [hOff_succ] at hle
        have hd1 := hD_pos (m.val + 1)
        omega
      exact Nat.mod_eq_of_lt hltN
    · rw [hm1, Nat.mod_self, ← hN_eq, Nat.mod_self]
      rfl

  have hSuccVertex : ∀ (m : Fin L) (s : ℕ), s < d m.val →
      ∀ hr1 : ((off m.val + s) + 1) % N < N,
      Q_sub[((off m.val + s) + 1) % N]'hr1 = p m (s + 1) := by
    intro m s hs hr1
    have hs_le : s + 1 ≤ d m.val := hs
    rcases Nat.lt_or_eq_of_le hs_le with hs1 | hs1
    · have hr_in : off m.val + (s + 1) < N := hBound m (s + 1) hs1
      rw [hGetEq Q_sub hr1 hr_in (hSuccIntra m s hs1)]
      exact hLookup m (s + 1) hs1 hr_in
    · let m' : Fin L := ⟨(m.val + 1) % L, Nat.mod_lt _ hL_pos⟩
      have hd_m' : 0 < d m'.val := hD_pos m'.val
      have hr_m' : off m'.val + 0 < N := hBound m' 0 hd_m'
      have hIdxEq : ((off m.val + s) + 1) % N = off m'.val + 0 := by
        rw [hSuccBoundary m s hs1, Nat.add_zero]
        rfl
      rw [hGetEq Q_sub hr1 hr_m' hIdxEq, hLookup m' 0 hd_m' hr_m']
      have hp_m'0 : p m' 0 = q₁ m := hEdgePt0 (q₀ m') (q₁ m') (subPts m'.val)
      have hp_end : p m (d m.val) = q₁ m := hEdgePtEnd (q₀ m) (q₁ m) (subPts m.val)
      rw [hp_m'0, hs1, hp_end]

  have hEdgeEndpoints : ∀ (m : Fin L) (s : ℕ), s < d m.val →
      ∀ (r : ℕ), r = off m.val + s →
      ∀ (hr : r < N) (hr1 : (r + 1) % N < N),
      Q_sub[r]'hr = p m s ∧ Q_sub[(r + 1) % N]'hr1 = p m (s + 1) := by
    intro m s hs r hr_eq hr hr1
    subst hr_eq
    exact ⟨hLookup m s hs hr, hSuccVertex m s hs hr1⟩

  have hCrossCorner : ∀ (m_a m_b : Fin L) (sa sb : ℕ),
      (m_a.val + 1) % L = m_b.val →
      sa < d m_a.val → sb < d m_b.val →
      ((off m_a.val + sa) + 1) % N ≠ off m_b.val + sb →
      Disjoint (segment ℝ (p m_a sa) (p m_a (sa + 1)))
               (segment ℝ (p m_b sb) (p m_b (sb + 1))) := by
    intro m_a m_b sa sb hmb hsa hsb hNotNext
    rw [Set.disjoint_left]
    intro x hxa hxb
    have hCh_a := hChain m_a.val m_a.isLt
    have hCh_b := hChain m_b.val m_b.isLt
    have hx_Ea : x ∈ segment ℝ (q₀ m_a) (q₁ m_a) := hSubSub hCh_a hsa hxa
    have hx_Eb : x ∈ segment ℝ (q₀ m_b) (q₁ m_b) := hSubSub hCh_b hsb hxb
    have hq0b : q₀ m_b = q₁ m_a := hGetEq Q m_b.isLt (Nat.mod_lt _ hL_pos) hmb.symm
    have hq1b : q₁ m_b = Q[(m_a.val + 2) % L]'(Nat.mod_lt _ hL_pos) := by
      refine hGetEq Q (Nat.mod_lt _ hL_pos) (Nat.mod_lt _ hL_pos) ?_
      rw [← hmb, Nat.mod_add_mod]
    rw [hq0b, hq1b] at hx_Eb
    have hx_mid : x = q₁ m_a := Set.mem_singleton_iff.mp (hAdjQ m_a ⟨hx_Ea, hx_Eb⟩)
    rw [hx_mid] at hxa
    rw [hx_mid, ← hq0b] at hxb
    have hsa_end : sa + 1 = d m_a.val := hSubEndB (hNeQ m_a) hCh_a hsa hxa
    have hsb_zero : sb = 0 := hSubEndA (hNeQ m_b) hCh_b hsb hxb
    have hNextEq : ((off m_a.val + sa) + 1) % N = off m_b.val + sb := by
      rw [hSuccBoundary m_a sa hsa_end, hmb, hsb_zero, Nat.add_zero]
    exact hNotNext hNextEq

  have hSimpleSub : IsSimplePoly2D Q_sub := by
    refine ⟨hN3, ?_, ?_, ?_⟩
    · intro i
      obtain ⟨m, s, hs, hi_eq⟩ := hDecompIdx i.val i.isLt
      obtain ⟨he0, he1⟩ := hEdgeEndpoints m s hs i.val hi_eq i.isLt (Nat.mod_lt _ hN_pos)
      rw [he0, he1]
      exact hSubNe (hNeQ m) (hChain m.val m.isLt) hs
    · intro i
      let r₁ : ℕ := (i.val + 1) % N
      have hr₁ : r₁ < N := Nat.mod_lt _ hN_pos
      have hr₂_eq : (i.val + 2) % N = (r₁ + 1) % N := by
        dsimp only [r₁]
        rw [Nat.mod_add_mod]
      have hVert2 : Q_sub[(i.val + 2) % N]'(Nat.mod_lt _ hN_pos) =
          Q_sub[(r₁ + 1) % N]'(Nat.mod_lt _ hN_pos) :=
        hGetEq Q_sub _ _ hr₂_eq
      rw [hVert2]
      obtain ⟨m, s, hs, hi_eq⟩ := hDecompIdx i.val i.isLt
      obtain ⟨he0, he1⟩ := hEdgeEndpoints m s hs i.val hi_eq i.isLt hr₁
      have hCh_m := hChain m.val m.isLt
      have hs_le : s + 1 ≤ d m.val := hs
      rcases Nat.lt_or_eq_of_le hs_le with hs1 | hs1
      · have hr₁_eq : r₁ = off m.val + (s + 1) := by
          dsimp only [r₁]
          rw [hi_eq, hSuccIntra m s hs1]
        obtain ⟨hf0, hf1⟩ := hEdgeEndpoints m (s + 1) hs1 r₁ hr₁_eq hr₁ (Nat.mod_lt _ hN_pos)
        rw [he0, he1, hf1]
        exact hSubAdj (hNeQ m) hCh_m hs1
      · let m' : Fin L := ⟨(m.val + 1) % L, Nat.mod_lt _ hL_pos⟩
        have hr₁_eq : r₁ = off m'.val + 0 := by
          dsimp only [r₁]
          rw [hi_eq, hSuccBoundary m s hs1, Nat.add_zero]
          rfl
        obtain ⟨hf0, hf1⟩ :=
          hEdgeEndpoints m' 0 (hD_pos m'.val) r₁ hr₁_eq hr₁ (Nat.mod_lt _ hN_pos)
        intro x ⟨hx1, hx2⟩
        rw [he0, he1] at hx1
        have hx_Em : x ∈ segment ℝ (q₀ m) (q₁ m) := hSubSub hCh_m hs hx1
        have hx_Em' : x ∈ segment ℝ (q₀ m') (q₁ m') := by
          have hx2' : x ∈ segment ℝ (p m' 0) (p m' 1) := by
            rwa [← hf0, ← hf1]
          exact hSubSub (hChain m'.val m'.isLt) (hD_pos m'.val) hx2'
        have hq0m' : q₀ m' = q₁ m := rfl
        have hq1m' : q₁ m' = Q[(m.val + 2) % L]'(Nat.mod_lt _ hL_pos) := by
          refine hGetEq Q (Nat.mod_lt _ hL_pos) (Nat.mod_lt _ hL_pos) ?_
          dsimp only [m']
          rw [Nat.mod_add_mod]
        rw [hq0m', hq1m'] at hx_Em'
        have hx_mid : x = q₁ m := Set.mem_singleton_iff.mp (hAdjQ m ⟨hx_Em, hx_Em'⟩)
        rw [Set.mem_singleton_iff, hf0]
        dsimp only [p]
        rw [hEdgePt0]
        exact hx_mid
    · intro i j hij hi1 hj1
      obtain ⟨m₁, s₁, hs₁, hi_eq⟩ := hDecompIdx i.val i.isLt
      obtain ⟨m₂, s₂, hs₂, hj_eq⟩ := hDecompIdx j.val j.isLt
      obtain ⟨hi_v0, hi_v1⟩ := hEdgeEndpoints m₁ s₁ hs₁ i.val hi_eq i.isLt (Nat.mod_lt _ hN_pos)
      obtain ⟨hj_v0, hj_v1⟩ := hEdgeEndpoints m₂ s₂ hs₂ j.val hj_eq j.isLt (Nat.mod_lt _ hN_pos)
      rw [hi_v0, hi_v1, hj_v0, hj_v1]
      by_cases hm_eq : m₁ = m₂
      · subst hm_eq
        have hs_ne : s₁ ≠ s₂ := fun h => hij (by rw [hi_eq, hj_eq, h])
        rcases lt_or_gt_of_ne hs_ne with hlt | hgt
        · have hs12 : s₁ + 1 < s₂ := by
            have hle_s : s₁ + 1 ≤ s₂ := hlt
            rcases Nat.lt_or_eq_of_le hle_s with hlt2 | heq2
            · exact hlt2
            · exfalso
              apply hi1
              rw [hi_eq, hj_eq, ← heq2]
              exact hSuccIntra m₁ s₁ (by omega)
          exact hSubDisj (hNeQ m₁) (hChain m₁.val m₁.isLt) hs12 hs₂
        · have hs21 : s₂ + 1 < s₁ := by
            have hle_s : s₂ + 1 ≤ s₁ := hgt
            rcases Nat.lt_or_eq_of_le hle_s with hlt2 | heq2
            · exact hlt2
            · exfalso
              apply hj1
              rw [hj_eq, hi_eq, ← heq2]
              exact hSuccIntra m₁ s₂ (by omega)
          exact (hSubDisj (hNeQ m₁) (hChain m₁.val m₁.isLt) hs21 hs₁).symm
      · have hm_val_ne : m₁.val ≠ m₂.val := fun h => hm_eq (Fin.ext h)
        by_cases hm12 : (m₁.val + 1) % L = m₂.val
        · refine hCrossCorner m₁ m₂ s₁ s₂ hm12 hs₁ hs₂ ?_
          rwa [← hi_eq, ← hj_eq]
        · by_cases hm21 : (m₂.val + 1) % L = m₁.val
          · refine (hCrossCorner m₂ m₁ s₂ s₁ hm21 hs₂ hs₁ ?_).symm
            rwa [← hj_eq, ← hi_eq]
          · exact Disjoint.mono
              (hSubSub (hChain m₁.val m₁.isLt) hs₁)
              (hSubSub (hChain m₂.val m₂.isLt) hs₂)
              (hDisjQ m₁ m₂ hm_val_ne hm12 hm21)

  have hEdgeEq : polyEdgeSet2D Q_sub = polyEdgeSet2D Q := by
    ext x
    constructor
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
      obtain ⟨m, s, hs, hi_eq⟩ := hDecompIdx i.val i.isLt
      obtain ⟨he0, he1⟩ := hEdgeEndpoints m s hs i.val hi_eq i.isLt (Nat.mod_lt _ hN_pos)
      rw [he0, he1] at hxi
      exact Set.mem_iUnion.mpr ⟨m, hSubSub (hChain m.val m.isLt) hs hxi⟩
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨m, hxm⟩
      obtain ⟨s, hs, hxs⟩ := hSubCover (hChain m.val m.isLt) hxm
      have hr : off m.val + s < N := hBound m s hs
      obtain ⟨he0, he1⟩ := hEdgeEndpoints m s hs (off m.val + s) rfl hr (Nat.mod_lt _ hN_pos)
      refine Set.mem_iUnion.mpr ⟨⟨off m.val + s, hr⟩, ?_⟩
      dsimp only
      rwa [he0, he1]

  have hwRayEq : ∀ x : ℝ × ℝ, wRay Q_sub x = wRay Q x := by
    intro x
    let f : ℕ → ℤ := fun r =>
      if hr : r < N then
        edgeCrossInt (Q_sub[r]'hr) (Q_sub[(r + 1) % N]'(Nat.mod_lt _ hN_pos)) x
      else 0
    have hwSub : wRay Q_sub x = ((List.range N).map f).sum := by
      unfold wRay
      congr 1
      refine List.ext_getElem (by simp [N]) (fun r hr1 hr2 => ?_)
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
      have hr : r < N := by simpa [N] using hr1
      dsimp only [f]
      simp only [hr, ↓reduceDIte]
      rfl
    have hwRange : ((List.range N).map f).sum = ((List.range (off L)).map f).sum :=
      congrArg (fun n => ((List.range n).map f).sum) hN_eq
    rw [hwSub, hwRange, hRangeOff L, hFlatSum]
    unfold wRay
    congr 1
    refine List.ext_getElem (by simp [L]) (fun j hj1 hj2 => ?_)
    simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
    have hj : j < L := by simpa [L] using hj1
    let m : Fin L := ⟨j, hj⟩
    rw [List.map_map]
    have hInnerEq :
        (List.range (d j)).map (f ∘ fun s => off j + s) =
        (List.range (d j)).map (fun s => edgeCrossInt (p m s) (p m (s + 1)) x) := by
      refine List.ext_getElem (by simp) (fun s hs1 hs2 => ?_)
      simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
      have hs : s < d m.val := by simpa [m] using hs1
      have hr : off m.val + s < N := hBound m s hs
      obtain ⟨he0, he1⟩ := hEdgeEndpoints m s hs (off m.val + s) rfl hr (Nat.mod_lt _ hN_pos)
      change f (off m.val + s) = edgeCrossInt (p m s) (p m (s + 1)) x
      dsimp only [f]
      simp only [hr, ↓reduceDIte]
      rw [he0, he1]
    rw [hInnerEq]
    exact hSubCrossSum (hChain m.val m.isLt) x

  have hDiskEq : jordanDisk2D Q_sub = jordanDisk2D Q := by
    ext x
    simp only [jordanDisk2D, jordanInt2D, Set.mem_union, Set.mem_ofPred_eq, hEdgeEq, hwRayEq]

  exact ⟨hSimpleSub, hEdgeEq, hwRayEq, hDiskEq⟩


theorem indexed_mesh_winding_disjoint_and_coverage : ∀ (hWind : WindingEngineSpec)
      (hTriEx : ∀ Q : List (ℝ × ℝ), IsSimplePoly2D Q →
        ∃ (ε : ℤ) (tris_Q : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
          PolyTriangulationData Q ε tris_Q)
      (K : ℕ) (V : Fin K → ℝ × ℝ) (σ : ℤ) (Q_sub : List (ℝ × ℝ))
      (bdryIdx : ℕ → Fin K)
      (tris : List (Fin K × Fin K × Fin K))
      (intEdges : List (Fin K × Fin K)),
      (σ = 1 ∨ σ = -1) →
      IsSimplePoly2D Q_sub →
      tris ≠ [] →
      (∀ τ ∈ tris, 0 < (σ : ℝ) * det2D (V τ.2.1 - V τ.1) (V τ.2.2 - V τ.1)) →
      (∀ r : Fin Q_sub.length, V (bdryIdx r.val) = Q_sub[r.val]'r.isLt) →
      (let dirEdges := tris.flatMap (fun τ => [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)])
       let bdryEdges := (List.range Q_sub.length).map (fun r =>
         (bdryIdx r, bdryIdx ((r + 1) % Q_sub.length)))
       dirEdges.Nodup ∧ dirEdges.Perm (bdryEdges ++ intEdges ++ intEdges.map Prod.swap)) →
      ((∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D Q_sub → (wRay Q_sub x = 0 ∨ wRay Q_sub x = σ)) ∧
       (∃ x₀ ∉ polyEdgeSet2D Q_sub, wRay Q_sub x₀ = σ)) ∧
      tris.Nodup ∧
      (∀ τ ∈ tris, triInt2D (V τ.1, V τ.2.1, V τ.2.2) ⊆ jordanInt2D Q_sub) ∧
      List.Pairwise (fun τ₁ τ₂ =>
        Disjoint (triInt2D (V τ₁.1, V τ₁.2.1, V τ₁.2.2))
                 (triInt2D (V τ₂.1, V τ₂.2.1, V τ₂.2.2))) tris ∧
      (⋃ τ ∈ tris, triHull2D (V τ.1, V τ.2.1, V τ.2.2)) = jordanDisk2D Q_sub ∧
      (∀ r : Fin Q_sub.length, ∀ s₀ ∈ Set.Ioo (0 : ℝ) 1,
        let a := Q_sub[r.val]'r.isLt
        let b := Q_sub[(r.val + 1) % Q_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))
        let p₀ := (1 - s₀) • a + s₀ • b
        let nL := (-(b.2 - a.2), b.1 - a.1)
        ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ →
          p₀ + η • nL ∉ polyEdgeSet2D Q_sub ∧
          p₀ - η • nL ∉ polyEdgeSet2D Q_sub ∧
          wRay Q_sub (p₀ + η • nL) - wRay Q_sub (p₀ - η • nL) = 1) :=
by
  intro hWind hTriEx K V σ Q_sub bdryIdx tris intEdges hσ hSimple hTrisNe hDet hBdry hEdges
  rcases hWind with ⟨hW_anti, _hW_sub, hW_conn, hW_mid, hW_tri, _hW_sq⟩

  
  
  
  have hHullClosed : ∀ (A B C : ℝ × ℝ), IsClosed (triHull2D (A, B, C)) := by
    intro A B C
    exact (Set.Finite.isCompact_convexHull ℝ (Set.toFinite ({A, B, C} : Set (ℝ × ℝ)))).isClosed

  have hTriGeom : ∀ (A B C : ℝ × ℝ), det2D (B - A) (C - A) ≠ 0 →
      IsOpen (triInt2D (A, B, C)) ∧
      (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C ∈ triInt2D (A, B, C) ∧
      triHull2D (A, B, C) ⊆ closure (triInt2D (A, B, C)) := by
    intro A B C hD
    let D : ℝ := det2D (B - A) (C - A)
    have hD' : D ≠ 0 := hD
    let β : ℝ × ℝ → ℝ := fun z => det2D (z - A) (C - A) / D
    let γ : ℝ × ℝ → ℝ := fun z => det2D (B - A) (z - A) / D
    let α : ℝ × ℝ → ℝ := fun z => 1 - β z - γ z
    have hRec : ∀ z : ℝ × ℝ, α z • A + β z • B + γ z • C = z := by
      intro z
      ext <;> simp only [α, β, γ, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp [hD'] <;>
        simp only [D, det2D, Prod.fst_sub, Prod.snd_sub] <;> ring
    have hUniq : ∀ (c₀ c₁ c₂ : ℝ) (z : ℝ × ℝ),
        c₀ + c₁ + c₂ = 1 → z = c₀ • A + c₁ • B + c₂ • C →
        α z = c₀ ∧ β z = c₁ ∧ γ z = c₂ := by
      intro c₀ c₁ c₂ z hsum hz
      have hc₀ : c₀ = 1 - c₁ - c₂ := by linarith
      have hβ : β z = c₁ := by
        subst hz
        dsimp only [β]
        field_simp [hD']
        simp only [D, det2D, hc₀, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      have hγ : γ z = c₂ := by
        subst hz
        dsimp only [γ]
        field_simp [hD']
        simp only [D, det2D, hc₀, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      exact ⟨by dsimp only [α]; linarith, hβ, hγ⟩
    have hHullChar : ∀ z : ℝ × ℝ, z ∈ triHull2D (A, B, C) ↔ 0 ≤ α z ∧ 0 ≤ β z ∧ 0 ≤ γ z := by
      intro z
      constructor
      · intro hz
        let H : Set (ℝ × ℝ) := {w | 0 ≤ α w ∧ 0 ≤ β w ∧ 0 ≤ γ w}
        have hConvH : Convex ℝ H := by
          intro x hx y hy u v hu hv huv
          have hu' : u = 1 - v := by linarith
          have hβ_aff : β (u • x + v • y) = u * β x + v * β y := by
            simp only [β, det2D, hu', Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
              Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            ring
          have hγ_aff : γ (u • x + v • y) = u * γ x + v * γ y := by
            simp only [γ, det2D, hu', Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
              Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            ring
          have hα_aff : α (u • x + v • y) = u * α x + v * α y := by
            dsimp only [α]
            rw [hβ_aff, hγ_aff, hu']
            ring
          exact ⟨by rw [hα_aff]; exact add_nonneg (mul_nonneg hu hx.1) (mul_nonneg hv hy.1),
                 by rw [hβ_aff]; exact add_nonneg (mul_nonneg hu hx.2.1) (mul_nonneg hv hy.2.1),
                 by rw [hγ_aff]; exact add_nonneg (mul_nonneg hu hx.2.2) (mul_nonneg hv hy.2.2)⟩
        have hSubH : ({A, B, C} : Set (ℝ × ℝ)) ⊆ H := by
          intro p hp
          rcases hp with hpA | hpB | hpC
          · rw [Set.mem_singleton_iff.mp hpA]
            obtain ⟨h0, h1, h2⟩ := hUniq 1 0 0 A (by norm_num) (by simp)
            exact ⟨by linarith, by linarith, by linarith⟩
          · rw [Set.mem_singleton_iff.mp hpB]
            obtain ⟨h0, h1, h2⟩ := hUniq 0 1 0 B (by norm_num) (by simp)
            exact ⟨by linarith, by linarith, by linarith⟩
          · rw [Set.mem_singleton_iff.mp hpC]
            obtain ⟨h0, h1, h2⟩ := hUniq 0 0 1 C (by norm_num) (by simp)
            exact ⟨by linarith, by linarith, by linarith⟩
        exact convexHull_min hSubH hConvH hz
      · rintro ⟨hα0, hβ0, hγ0⟩
        have hConvT : Convex ℝ (triHull2D (A, B, C)) := convex_convexHull ℝ _
        have hA_mem : A ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
        have hB_mem : B ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
        have hC_mem : C ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
        by_cases hs : β z + γ z = 0
        · have hβz : β z = 0 := by linarith
          have hγz : γ z = 0 := by linarith
          have hαz : α z = 1 := by dsimp only [α]; linarith
          have hzA : z = A := by
            calc z = α z • A + β z • B + γ z • C := (hRec z).symm
              _ = A := by rw [hαz, hβz, hγz]; simp
          rwa [hzA]
        · have hs_pos : 0 < β z + γ z := lt_of_le_of_ne (by linarith) (Ne.symm hs)
          let s := β z + γ z
          have hs_ne : s ≠ 0 := ne_of_gt hs_pos
          let q := (β z / s) • B + (γ z / s) • C
          have hq_mem : q ∈ triHull2D (A, B, C) :=
            hConvT hB_mem hC_mem (div_nonneg hβ0 (le_of_lt hs_pos))
              (div_nonneg hγ0 (le_of_lt hs_pos)) (by field_simp [hs_ne]; dsimp only [s])
          have hz_eq : α z • A + s • q = z := by
            calc α z • A + s • q = α z • A + β z • B + γ z • C := by
                  ext <;> simp only [q, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                    smul_eq_mul] <;> field_simp [hs_ne] <;> ring
              _ = z := hRec z
          rw [← hz_eq]
          exact hConvT hA_mem hq_mem hα0 (le_of_lt hs_pos) (by dsimp only [α, s]; ring)
    have hIntChar : ∀ z : ℝ × ℝ, z ∈ triInt2D (A, B, C) ↔ 0 < α z ∧ 0 < β z ∧ 0 < γ z := by
      intro z
      constructor
      · rintro ⟨hz_hull, hz_not_edge⟩
        obtain ⟨hα0, hβ0, hγ0⟩ := (hHullChar z).mp hz_hull
        refine ⟨?_, ?_, ?_⟩
        · by_contra hna
          have hα_eq : α z = 0 := le_antisymm (not_lt.mp hna) hα0
          have hseg : z ∈ segment ℝ B C := by
            refine ⟨β z, γ z, hβ0, hγ0, by dsimp only [α] at hα_eq; linarith, ?_⟩
            calc β z • B + γ z • C = α z • A + β z • B + γ z • C := by rw [hα_eq]; simp
              _ = z := hRec z
          exact hz_not_edge (Or.inl (Or.inr hseg))
        · by_contra hnb
          have hβ_eq : β z = 0 := le_antisymm (not_lt.mp hnb) hβ0
          have hseg : z ∈ segment ℝ C A := by
            refine ⟨γ z, α z, hγ0, hα0, by dsimp only [α]; linarith, ?_⟩
            calc γ z • C + α z • A = α z • A + β z • B + γ z • C := by
                  rw [hβ_eq]; simp [add_comm]
              _ = z := hRec z
          exact hz_not_edge (Or.inr hseg)
        · by_contra hng
          have hγ_eq : γ z = 0 := le_antisymm (not_lt.mp hng) hγ0
          have hseg : z ∈ segment ℝ A B := by
            refine ⟨α z, β z, hα0, hβ0, by dsimp only [α]; linarith, ?_⟩
            calc α z • A + β z • B = α z • A + β z • B + γ z • C := by rw [hγ_eq]; simp
              _ = z := hRec z
          exact hz_not_edge (Or.inl (Or.inl hseg))
      · rintro ⟨hα_pos, hβ_pos, hγ_pos⟩
        refine ⟨(hHullChar z).mpr ⟨le_of_lt hα_pos, le_of_lt hβ_pos, le_of_lt hγ_pos⟩, ?_⟩
        rintro ((⟨u, v, _, _, huv, hz_eq⟩ | ⟨u, v, _, _, huv, hz_eq⟩) | ⟨u, v, _, _, huv, hz_eq⟩)
        · have h0 := (hUniq u v 0 z (by linarith) (by rw [← hz_eq]; simp)).2.2
          linarith
        · have h0 := (hUniq 0 u v z (by linarith) (by rw [← hz_eq]; simp)).1
          linarith
        · have h0 := (hUniq v 0 u z (by linarith)
            (by rw [← hz_eq]; simp [add_comm])).2.1
          linarith
    have hCont_β : Continuous β := by
      change Continuous (fun z : ℝ × ℝ =>
        ((z.1 - A.1) * (C.2 - A.2) - (z.2 - A.2) * (C.1 - A.1)) / D)
      exact (((continuous_fst.sub continuous_const).mul continuous_const).sub
        ((continuous_snd.sub continuous_const).mul continuous_const)).div_const D
    have hCont_γ : Continuous γ := by
      change Continuous (fun z : ℝ × ℝ =>
        ((B.1 - A.1) * (z.2 - A.2) - (B.2 - A.2) * (z.1 - A.1)) / D)
      exact (((continuous_const.mul (continuous_snd.sub continuous_const))).sub
        (continuous_const.mul (continuous_fst.sub continuous_const))).div_const D
    have hCont_α : Continuous α := (continuous_const.sub hCont_β).sub hCont_γ
    have hOpenInt : IsOpen (triInt2D (A, B, C)) := by
      have hEq : triInt2D (A, B, C) = {z | 0 < α z ∧ 0 < β z ∧ 0 < γ z} := by
        ext z; exact hIntChar z
      rw [hEq]
      exact (isOpen_lt continuous_const hCont_α).inter
        ((isOpen_lt continuous_const hCont_β).inter (isOpen_lt continuous_const hCont_γ))
    let c : ℝ × ℝ := (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
    have hc_int : c ∈ triInt2D (A, B, C) := by
      obtain ⟨hc0, hc1, hc2⟩ := hUniq (1 / 3) (1 / 3) (1 / 3) c (by norm_num) rfl
      exact (hIntChar c).mpr ⟨by linarith, by linarith, by linarith⟩
    have hDense : triHull2D (A, B, C) ⊆ closure (triInt2D (A, B, C)) := by
      intro y hy
      obtain ⟨hαy, hβy, hγy⟩ := (hHullChar y).mp hy
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hden_pos : 0 < 2 * (‖c - y‖ + 1) := by linarith [norm_nonneg (c - y)]
      let δ : ℝ := min (1 / 2) (ε / (2 * (‖c - y‖ + 1)))
      have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε hden_pos)
      have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
      have hδ_le_eps : δ ≤ ε / (2 * (‖c - y‖ + 1)) := min_le_right _ _
      have h1δ_pos : 0 < 1 - δ := by linarith
      let z_δ : ℝ × ℝ := (1 - δ) • y + δ • c
      have hz_bary : z_δ =
          ((1 - δ) * α y + δ * (1 / 3)) • A +
          ((1 - δ) * β y + δ * (1 / 3)) • B +
          ((1 - δ) * γ y + δ * (1 / 3)) • C := by
        have hy_eq := (hRec y).symm
        ext <;> simp only [z_δ, c, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul]
        · conv_lhs => rw [hy_eq]
          simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
        · conv_lhs => rw [hy_eq]
          simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
      have hz_sum :
          ((1 - δ) * α y + δ * (1 / 3)) +
          ((1 - δ) * β y + δ * (1 / 3)) +
          ((1 - δ) * γ y + δ * (1 / 3)) = 1 := by
        dsimp only [α]; ring
      obtain ⟨hαz, hβz, hγz⟩ := hUniq _ _ _ z_δ hz_sum hz_bary
      have hz_int : z_δ ∈ triInt2D (A, B, C) := by
        refine (hIntChar z_δ).mpr ⟨?_, ?_, ?_⟩
        · rw [hαz]; nlinarith
        · rw [hβz]; nlinarith
        · rw [hγz]; nlinarith
      refine ⟨z_δ, hz_int, ?_⟩
      have hsub_eq : y - z_δ = (-δ) • (c - y) := by
        ext <;> simp only [z_δ, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      rw [dist_eq_norm, hsub_eq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδ_pos]
      have hmul_le : δ * (2 * (‖c - y‖ + 1)) ≤ ε := (le_div_iff₀ hden_pos).mp hδ_le_eps
      nlinarith [norm_nonneg (c - y)]
    exact ⟨hOpenInt, hc_int, hDense⟩

  
  
  
  have hJumpOpen : ∀ r : Fin Q_sub.length, ∀ s₀ ∈ Set.Ioo (0 : ℝ) 1,
      let a := Q_sub[r.val]'r.isLt
      let b := Q_sub[(r.val + 1) % Q_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))
      let p₀ := (1 - s₀) • a + s₀ • b
      let nL := (-(b.2 - a.2), b.1 - a.1)
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ →
        p₀ + η • nL ∉ polyEdgeSet2D Q_sub ∧
        p₀ - η • nL ∉ polyEdgeSet2D Q_sub ∧
        wRay Q_sub (p₀ + η • nL) - wRay Q_sub (p₀ - η • nL) = 1 := by
    rcases hSimple with ⟨hL3, hNeAdj, hInterAdj, hDisjNonAdj⟩
    have hL_pos : 0 < Q_sub.length := by omega
    have hGetCongr : ∀ (i₁ i₂ : ℕ) (h₁ : i₁ < Q_sub.length) (h₂ : i₂ < Q_sub.length),
        i₁ = i₂ → Q_sub[i₁]'h₁ = Q_sub[i₂]'h₂ := by
      rintro i₁ _ h₁ _ rfl; rfl
    intro r s₀ hs₀ a b p₀ nL
    have hab : a ≠ b := hNeAdj r
    let mid : ℝ × ℝ := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
    let t_min : ℝ := min s₀ (1 / 2)
    let t_max : ℝ := max s₀ (1 / 2)
    have ht_min_pos : 0 < t_min := lt_min hs₀.1 (by norm_num)
    have ht_max_lt : t_max < 1 := max_lt hs₀.2 (by norm_num)
    let q_lo : ℝ × ℝ := (1 - t_min) • a + t_min • b
    let q_hi : ℝ × ℝ := (1 - t_max) • a + t_max • b
    let K₀ : Set (ℝ × ℝ) := segment ℝ q_lo q_hi
    have hComp_K₀ : IsCompact K₀ := by
      dsimp only [K₀]
      rw [← convexHull_pair q_lo q_hi]
      exact Set.Finite.isCompact_convexHull ℝ (Set.toFinite ({q_lo, q_hi} : Set (ℝ × ℝ)))
    have hShiftMem : ∀ c : ℝ,
        p₀ + c • nL ∈ segment ℝ (q_lo + c • nL) (q_hi + c • nL) ∧
        mid + c • nL ∈ segment ℝ (q_lo + c • nL) (q_hi + c • nL) := by
      intro c
      rcases le_total s₀ (1 / 2) with hs_le | hs_ge
      · have hlo : q_lo = p₀ := by
          dsimp only [q_lo, p₀, t_min]; rw [min_eq_left hs_le]
        have hhi : q_hi = mid := by
          have hmax : t_max = 1 / 2 := max_eq_right hs_le
          ext <;> simp only [q_hi, mid, hmax, Prod.fst_add, Prod.snd_add,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
        rw [hlo, hhi]
        exact ⟨left_mem_segment ℝ _ _, right_mem_segment ℝ _ _⟩
      · have hlo : q_lo = mid := by
          have hmin : t_min = 1 / 2 := min_eq_right hs_ge
          ext <;> simp only [q_lo, mid, hmin, Prod.fst_add, Prod.snd_add,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
        have hhi : q_hi = p₀ := by
          dsimp only [q_hi, p₀, t_max]; rw [max_eq_left hs_ge]
        rw [hlo, hhi]
        exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
    have hp₀_K₀ : p₀ ∈ K₀ := by
      simpa only [zero_smul, add_zero] using (hShiftMem 0).1
    have hK₀_param : ∀ z ∈ K₀, ∃ t : ℝ, 0 < t ∧ t < 1 ∧ z = (1 - t) • a + t • b ∧
        z ∈ segment ℝ a b ∧ z ≠ a ∧ z ≠ b := by
      rintro z ⟨u, v, hu, hv, huv, rfl⟩
      let t : ℝ := u * t_min + v * t_max
      have hu' : u = 1 - v := by linarith
      have ht_lo : t_min ≤ t := by
        have hle : t_min ≤ t_max := le_trans (min_le_right _ _) (le_max_right _ _)
        dsimp only [t]; rw [hu']; nlinarith
      have ht_hi : t ≤ t_max := by
        have hle : t_min ≤ t_max := le_trans (min_le_right _ _) (le_max_right _ _)
        dsimp only [t]; rw [hu']; nlinarith
      have ht0 : 0 < t := lt_of_lt_of_le ht_min_pos ht_lo
      have ht1 : t < 1 := lt_of_le_of_lt ht_hi ht_max_lt
      have hz_eq : u • q_lo + v • q_hi = (1 - t) • a + t • b := by
        ext <;> simp only [q_lo, q_hi, t, hu', Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      have hz_seg : u • q_lo + v • q_hi ∈ segment ℝ a b := by
        rw [hz_eq]
        exact ⟨1 - t, t, by linarith, le_of_lt ht0, by ring, rfl⟩
      have hz_ne_a : u • q_lo + v • q_hi ≠ a := by
        rw [hz_eq]
        intro hEq
        have h1 : t * (b.1 - a.1) = 0 := by
          have := congrArg Prod.fst hEq
          simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at this
          linarith
        have h2 : t * (b.2 - a.2) = 0 := by
          have := congrArg Prod.snd hEq
          simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at this
          linarith
        have hb1 := (mul_eq_zero.mp h1).resolve_left (ne_of_gt ht0)
        have hb2 := (mul_eq_zero.mp h2).resolve_left (ne_of_gt ht0)
        exact hab (Prod.ext (by linarith) (by linarith))
      have hz_ne_b : u • q_lo + v • q_hi ≠ b := by
        rw [hz_eq]
        intro hEq
        have h1 : (1 - t) * (b.1 - a.1) = 0 := by
          have := congrArg Prod.fst hEq
          simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at this
          linarith
        have h2 : (1 - t) * (b.2 - a.2) = 0 := by
          have := congrArg Prod.snd hEq
          simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at this
          linarith
        have ht1' : 1 - t ≠ 0 := by linarith
        have hb1 := (mul_eq_zero.mp h1).resolve_left ht1'
        have hb2 := (mul_eq_zero.mp h2).resolve_left ht1'
        exact hab (Prod.ext (by linarith) (by linarith))
      exact ⟨t, ht0, ht1, hz_eq, hz_seg, hz_ne_a, hz_ne_b⟩
    let E : Fin Q_sub.length → Set (ℝ × ℝ) := fun j =>
      segment ℝ (Q_sub[j.val]'j.isLt) (Q_sub[(j.val + 1) % Q_sub.length]'(Nat.mod_lt _ hL_pos))
    let S_other : Finset (Fin Q_sub.length) := Finset.univ.erase r
    let E_other : Set (ℝ × ℝ) := ⋃ j ∈ S_other, E j
    have hComp_Eother : IsCompact E_other := by
      refine S_other.finite_toSet.isCompact_biUnion (fun j _ => ?_)
      dsimp only [E]
      rw [← convexHull_pair _ _]
      exact Set.Finite.isCompact_convexHull ℝ (Set.toFinite _)
    let j₁ : Fin Q_sub.length := ⟨(r.val + 1) % Q_sub.length, Nat.mod_lt _ hL_pos⟩
    have hj₁_ne : j₁ ≠ r := by
      intro hEq
      have hval : (r.val + 1) % Q_sub.length = r.val := congrArg Fin.val hEq
      by_cases hlt : r.val + 1 < Q_sub.length
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · have hEqL : r.val + 1 = Q_sub.length := by have := r.isLt; omega
        rw [hEqL, Nat.mod_self] at hval; omega
    have hNonempty_Eother : E_other.Nonempty :=
      ⟨Q_sub[j₁.val]'j₁.isLt, Set.mem_biUnion (Finset.mem_erase.mpr ⟨hj₁_ne, Finset.mem_univ _⟩)
        (left_mem_segment ℝ _ _)⟩
    have hDisj_KE : Disjoint K₀ E_other := by
      rw [Set.disjoint_left]
      intro z hzK hzE
      obtain ⟨_, _, _, _, hz_Er, hz_ne_a, hz_ne_b⟩ := hK₀_param z hzK
      rcases Set.mem_iUnion₂.mp hzE with ⟨j, hj_mem, hz_Ej⟩
      have hj_ne : j ≠ r := (Finset.mem_erase.mp hj_mem).1
      have hj_val_ne : r.val ≠ j.val := fun h => hj_ne (Fin.ext h.symm)
      by_cases h1 : (r.val + 1) % Q_sub.length = j.val
      · have hmod2 : (j.val + 1) % Q_sub.length = (r.val + 2) % Q_sub.length := by
          rw [← h1, Nat.mod_add_mod]
        have hEj_eq : E j = segment ℝ b
            (Q_sub[(r.val + 2) % Q_sub.length]'(Nat.mod_lt _ hL_pos)) := by
          dsimp only [E, b]
          rw [hGetCongr _ _ _ _ h1.symm, hGetCongr _ _ _ _ hmod2]
        rw [hEj_eq] at hz_Ej
        have hzb : z = b := Set.mem_singleton_iff.mp (hInterAdj r ⟨hz_Er, hz_Ej⟩)
        exact hz_ne_b hzb
      · by_cases h2 : (j.val + 1) % Q_sub.length = r.val
        · have hmod2 : (r.val + 1) % Q_sub.length = (j.val + 2) % Q_sub.length := by
            rw [← h2, Nat.mod_add_mod]
          have hEr_eq : segment ℝ a b = segment ℝ
              (Q_sub[(j.val + 1) % Q_sub.length]'(Nat.mod_lt _ hL_pos))
              (Q_sub[(j.val + 2) % Q_sub.length]'(Nat.mod_lt _ hL_pos)) := by
            dsimp only [a, b]
            rw [hGetCongr _ _ _ _ h2.symm, hGetCongr _ _ _ _ hmod2]
          rw [hEr_eq] at hz_Er
          have hza_idx : z = Q_sub[(j.val + 1) % Q_sub.length]'(Nat.mod_lt _ hL_pos) :=
            Set.mem_singleton_iff.mp (hInterAdj j ⟨hz_Ej, hz_Er⟩)
          have hza : z = a := hza_idx.trans (hGetCongr _ _ _ _ h2)
          exact hz_ne_a hza
        · exact Set.disjoint_left.mp (hDisjNonAdj r j hj_val_ne h1 h2) hz_Er hz_Ej
    have hNonempty_K₀ : K₀.Nonempty := ⟨p₀, hp₀_K₀⟩
    obtain ⟨⟨z_star, w_star⟩, ⟨hz_star, hw_star⟩, hMin⟩ :=
      (hComp_K₀.prod hComp_Eother).exists_isMinOn
        (hNonempty_K₀.prod hNonempty_Eother) continuous_dist.continuousOn
    have hzw_ne : z_star ≠ w_star := fun hEq =>
      Set.disjoint_left.mp hDisj_KE hz_star (hEq ▸ hw_star)
    let d_min : ℝ := dist z_star w_star
    have hd_min_pos : 0 < d_min := dist_pos.mpr hzw_ne
    have hd_min_le : ∀ z ∈ K₀, ∀ w ∈ E_other, d_min ≤ dist z w :=
      fun z hz w hw => isMinOn_iff.mp hMin (z, w) ⟨hz, hw⟩
    obtain ⟨δ₀, hδ₀_pos, hMidJump⟩ :=
      hW_mid Q_sub ⟨hL3, hNeAdj, hInterAdj, hDisjNonAdj⟩ r
    have hnL_den_pos : 0 < ‖nL‖ + 1 := by linarith [norm_nonneg nL]
    let η₀ : ℝ := min δ₀ (d_min / (‖nL‖ + 1))
    have hη₀_pos : 0 < η₀ := lt_min hδ₀_pos (div_pos hd_min_pos hnL_den_pos)
    refine ⟨η₀, hη₀_pos, ?_⟩
    intro η hη_pos hη_lt
    have hη_lt_δ₀ : η < δ₀ := lt_of_lt_of_le hη_lt (min_le_left _ _)
    have hη_lt_sep : η < d_min / (‖nL‖ + 1) := lt_of_lt_of_le hη_lt (min_le_right _ _)
    have hη_norm_lt : η * ‖nL‖ < d_min := by
      have hmul : η * (‖nL‖ + 1) < d_min := (lt_div_iff₀ hnL_den_pos).mp hη_lt_sep
      nlinarith [norm_nonneg nL]
    have hsq_pos : 0 < (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 := by
      by_cases hx : b.1 - a.1 = 0
      · have hy : b.2 - a.2 ≠ 0 := by
          intro hy
          exact hab (Prod.ext (by linarith) (by linarith))
        have hpos : 0 < (b.2 - a.2) ^ 2 := sq_pos_of_ne_zero hy
        nlinarith
      · have hpos : 0 < (b.1 - a.1) ^ 2 := sq_pos_of_ne_zero hx
        nlinarith [sq_nonneg (b.2 - a.2)]
    have hStripDisj : ∀ c : ℝ, c ≠ 0 → |c| = η →
        Disjoint (segment ℝ (q_lo + c • nL) (q_hi + c • nL)) (polyEdgeSet2D Q_sub) := by
      intro c hc_ne hc_abs
      rw [Set.disjoint_left]
      rintro w ⟨u, v, hu, hv, huv, rfl⟩ hw_edge
      let z : ℝ × ℝ := u • q_lo + v • q_hi
      have hzK : z ∈ K₀ := ⟨u, v, hu, hv, huv, rfl⟩
      have hw_eq : u • (q_lo + c • nL) + v • (q_hi + c • nL) = z + c • nL := by
        have hu' : u = 1 - v := by linarith
        ext <;> simp only [z, hu', Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] <;> ring
      rw [hw_eq] at hw_edge
      rcases Set.mem_iUnion.mp hw_edge with ⟨j, hw_Ej⟩
      by_cases hj : j = r
      · subst hj
        change z + c • nL ∈ segment ℝ a b at hw_Ej
        rcases hw_Ej with ⟨u', v', _, _, huv', hw_ab⟩
        have hu'' : u' = 1 - v' := by linarith
        have hdet0 : det2D (b - a) ((z + c • nL) - a) = 0 := by
          rw [← hw_ab]
          simp only [det2D, hu'', Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        obtain ⟨t, _, _, hz_t, _, _, _⟩ := hK₀_param z hzK
        have hdet_val : det2D (b - a) ((z + c • nL) - a) =
            c * ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) := by
          rw [hz_t]
          simp only [det2D, nL, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        rw [hdet_val] at hdet0
        exact mul_ne_zero hc_ne (ne_of_gt hsq_pos) hdet0
      · have hw_other : z + c • nL ∈ E_other :=
          Set.mem_biUnion (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩) hw_Ej
        have hdist_ge : d_min ≤ dist z (z + c • nL) := hd_min_le z hzK (z + c • nL) hw_other
        have hdist_eq : dist z (z + c • nL) = η * ‖nL‖ := by
          rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, hc_abs]
        linarith
    have hDisj_pos := hStripDisj η (ne_of_gt hη_pos) (abs_of_pos hη_pos)
    have hDisj_neg := hStripDisj (-η) (neg_ne_zero.mpr (ne_of_gt hη_pos))
      (by rw [abs_neg, abs_of_pos hη_pos])
    have hp_pos_mem := (hShiftMem η).1
    have hm_pos_mem := (hShiftMem η).2
    have hp_neg_eq : p₀ - η • nL = p₀ + (-η) • nL := by rw [neg_smul, sub_eq_add_neg]
    have hm_neg_eq : mid - η • nL = mid + (-η) • nL := by rw [neg_smul, sub_eq_add_neg]
    have hp_neg_mem : p₀ - η • nL ∈ segment ℝ (q_lo + (-η) • nL) (q_hi + (-η) • nL) := by
      rw [hp_neg_eq]; exact (hShiftMem (-η)).1
    have hm_neg_mem : mid - η • nL ∈ segment ℝ (q_lo + (-η) • nL) (q_hi + (-η) • nL) := by
      rw [hm_neg_eq]; exact (hShiftMem (-η)).2
    have hp_pos_not : p₀ + η • nL ∉ polyEdgeSet2D Q_sub :=
      Set.disjoint_left.mp hDisj_pos hp_pos_mem
    have hp_neg_not : p₀ - η • nL ∉ polyEdgeSet2D Q_sub :=
      Set.disjoint_left.mp hDisj_neg hp_neg_mem
    have hw_pos : wRay Q_sub (p₀ + η • nL) = wRay Q_sub (mid + η • nL) :=
      hW_conn Q_sub hL3 _ (convex_segment _ _).isPreconnected hDisj_pos
        _ hp_pos_mem _ hm_pos_mem
    have hw_neg : wRay Q_sub (p₀ - η • nL) = wRay Q_sub (mid - η • nL) :=
      hW_conn Q_sub hL3 _ (convex_segment _ _).isPreconnected hDisj_neg
        _ hp_neg_mem _ hm_neg_mem
    have hmid_diff := (hMidJump η hη_pos hη_lt_δ₀).2.2
    exact ⟨hp_pos_not, hp_neg_not,
      by dsimp only [mid, a, b, nL] at hw_pos hw_neg hmid_diff ⊢; omega⟩

  
  
  
  have hL_pos : 0 < Q_sub.length := Nat.lt_of_lt_of_le (by decide : 0 < 3) hSimple.1
  have hNodup : tris.Nodup := by
    have hAux : ∀ l : List (Fin K × Fin K × Fin K),
        (l.flatMap (fun τ => [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)])).Nodup → l.Nodup := by
      intro l
      induction l with
      | nil => intro _; exact List.nodup_nil
      | cons τ tl ih =>
          intro hnd
          change ((τ.1, τ.2.1) :: (τ.2.1, τ.2.2) :: (τ.2.2, τ.1) ::
            tl.flatMap (fun τ' => [(τ'.1, τ'.2.1), (τ'.2.1, τ'.2.2), (τ'.2.2, τ'.1)])).Nodup at hnd
          obtain ⟨h1, hnd1⟩ := List.nodup_cons.mp hnd
          obtain ⟨_, hnd2⟩ := List.nodup_cons.mp hnd1
          obtain ⟨_, hnd3⟩ := List.nodup_cons.mp hnd2
          refine List.nodup_cons.mpr ⟨?_, ih hnd3⟩
          intro hmem
          have hin : (τ.1, τ.2.1) ∈
              tl.flatMap (fun τ' => [(τ'.1, τ'.2.1), (τ'.2.1, τ'.2.2), (τ'.2.2, τ'.1)]) :=
            List.mem_flatMap.mpr ⟨τ, hmem, by simp⟩
          exact h1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hin))
    exact hAux tris hEdges.1

  have hw3 : ∀ (a b c x : ℝ × ℝ),
      wRay [a, b, c] x = edgeCrossInt a b x + edgeCrossInt b c x + edgeCrossInt c a x := by
    intro a b c x
    have hGet3 : ∀ (i : ℕ) (h : i < [a, b, c].length),
        [a, b, c][i]'h = if i = 0 then a else if i = 1 then b else c := by
      intro i h
      rcases i with _ | _ | _ | i
      · simp
      · simp
      · simp
      · have hi : i + 3 < 3 := h
        omega
    have hfr : List.finRange 3 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := by decide
    unfold wRay
    change ((List.finRange 3).map _).sum = _
    rw [hfr]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hGet3]
    dsimp only [List.length_cons, List.length_nil]
    norm_num
    omega

  have hSum : ∀ x : ℝ × ℝ,
      (tris.map (fun τ => σ * wRay [V τ.1, V τ.2.1, V τ.2.2] x)).sum = σ * wRay Q_sub x := by
    intro x
    let g : Fin K × Fin K → ℤ := fun e => edgeCrossInt (V e.1) (V e.2) x
    have hDirSum : ∀ l : List (Fin K × Fin K × Fin K),
        ((l.flatMap (fun τ => [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)])).map g).sum =
          (l.map (fun τ => wRay [V τ.1, V τ.2.1, V τ.2.2] x)).sum := by
      intro l
      induction l with
      | nil => rfl
      | cons τ tl ih =>
          simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
            List.map_nil, List.sum_cons, List.sum_nil, ih, hw3]
          dsimp only [g]
          omega
    have hIntCancel : ∀ es : List (Fin K × Fin K),
        (es.map g).sum + ((es.map Prod.swap).map g).sum = 0 := by
      intro es
      induction es with
      | nil => rfl
      | cons e tl ih =>
          simp only [List.map_cons, List.sum_cons]
          have hanti : g (Prod.swap e) = -g e := hW_anti (V e.1) (V e.2) x
          rw [hanti]
          omega
    have hFinRange : (List.finRange Q_sub.length).map Fin.val = List.range Q_sub.length := by
      apply List.ext_getElem
      · rw [List.length_map, List.length_finRange, List.length_range]
      · intro i _ _
        simp only [List.getElem_map, List.getElem_finRange, List.getElem_range, Fin.val_cast]
    have hBdrySum :
        (((List.range Q_sub.length).map (fun r =>
          (bdryIdx r, bdryIdx ((r + 1) % Q_sub.length)))).map g).sum = wRay Q_sub x := by
      rw [← hFinRange, List.map_map, List.map_map]
      unfold wRay
      congr 1
      apply List.ext_getElem
      · simp only [List.length_map]
      · intro i hi1 hi2
        simp only [List.getElem_map, Function.comp_apply, g]
        let idx : Fin Q_sub.length := (List.finRange Q_sub.length)[i]'(by
          simpa only [List.length_map] using hi1)
        let idx_next : Fin Q_sub.length := ⟨(idx.val + 1) % Q_sub.length, Nat.mod_lt _ hL_pos⟩
        change edgeCrossInt (V (bdryIdx idx.val)) (V (bdryIdx idx_next.val)) x =
          edgeCrossInt (Q_sub[idx.val]'idx.isLt) (Q_sub[idx_next.val]'idx_next.isLt) x
        rw [hBdry idx, hBdry idx_next]
    have hPermEq := (hEdges.2.map g).sum_eq
    simp only [List.map_append, List.sum_append] at hPermEq
    have hRawSum : (tris.map (fun τ => wRay [V τ.1, V τ.2.1, V τ.2.2] x)).sum = wRay Q_sub x := by
      have h1 := (hDirSum tris).symm.trans hPermEq
      have h2 := hIntCancel intEdges
      rw [hBdrySum] at h1
      omega
    have hMulSum : ∀ M : List ℤ, (M.map (fun z => σ * z)).sum = σ * M.sum := by
      intro M
      induction M with
      | nil => simp
      | cons hd tl ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]
    rw [← hRawSum, ← hMulSum, List.map_map]
    rfl

  have hTriBounds : ∀ τ ∈ tris,
      (∀ x : ℝ × ℝ, x ∉ triHull2D (V τ.1, V τ.2.1, V τ.2.2) →
        wRay [V τ.1, V τ.2.1, V τ.2.2] x = 0) ∧
      (∀ x ∈ triInt2D (V τ.1, V τ.2.1, V τ.2.2),
        σ * wRay [V τ.1, V τ.2.1, V τ.2.2] x = 1) ∧
      (∀ x : ℝ × ℝ,
        σ * wRay [V τ.1, V τ.2.1, V τ.2.2] x = 0 ∨
        σ * wRay [V τ.1, V τ.2.1, V τ.2.2] x = 1) := by
    intro τ hτ
    let a := V τ.1; let b := V τ.2.1; let c := V τ.2.2
    obtain ⟨hOut, hIn, hPos01⟩ := hW_tri a b c σ hσ (hDet τ hτ)
    refine ⟨hOut, ?_, ?_⟩
    · intro x hx
      rw [hIn x hx]
      rcases hσ with rfl | rfl <;> norm_num
    · intro x
      rcases hσ with rfl | rfl
      · simpa only [one_mul] using hPos01 rfl x
      · have hDetFlip : 0 < ((1 : ℤ) : ℝ) * det2D (c - a) (b - a) := by
          have h0 := hDet τ hτ
          change 0 < ((-1 : ℤ) : ℝ) * det2D (b - a) (c - a) at h0
          unfold det2D at h0 ⊢
          push_cast at h0 ⊢
          linarith
        have hFlip01 := (hW_tri a c b 1 (Or.inl rfl) hDetFlip).2.2 rfl x
        have hFlipEq : (-1 : ℤ) * wRay [a, b, c] x = wRay [a, c, b] x := by
          rw [hw3 a b c x, hw3 a c b x, hW_anti c a x, hW_anti b c x, hW_anti a b x]
          omega
        rwa [hFlipEq]

  have hBdryCov : ∀ r : Fin Q_sub.length, ∃ τ ∈ tris,
      segment ℝ (Q_sub[r.val]'r.isLt)
        (Q_sub[(r.val + 1) % Q_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) ⊆
        triHull2D (V τ.1, V τ.2.1, V τ.2.2) := by
    intro r
    let r' : Fin Q_sub.length := ⟨(r.val + 1) % Q_sub.length, Nat.mod_lt _ hL_pos⟩
    let e_r : Fin K × Fin K := (bdryIdx r.val, bdryIdx r'.val)
    have he_bdry : e_r ∈ (List.range Q_sub.length).map (fun m =>
        (bdryIdx m, bdryIdx ((m + 1) % Q_sub.length))) :=
      List.mem_map.mpr ⟨r.val, List.mem_range.mpr r.isLt, rfl⟩
    have he_rhs : e_r ∈ (List.range Q_sub.length).map (fun m =>
        (bdryIdx m, bdryIdx ((m + 1) % Q_sub.length))) ++ intEdges ++ intEdges.map Prod.swap :=
      List.mem_append_left _ (List.mem_append_left _ he_bdry)
    have he_dir : e_r ∈ tris.flatMap (fun τ => [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)]) :=
      hEdges.2.mem_iff.mpr he_rhs
    rcases List.mem_flatMap.mp he_dir with ⟨τ, hτ, he_τ⟩
    refine ⟨τ, hτ, ?_⟩
    have hConv : Convex ℝ (triHull2D (V τ.1, V τ.2.1, V τ.2.2)) := convex_convexHull ℝ _
    have hV1 : V τ.1 ∈ triHull2D (V τ.1, V τ.2.1, V τ.2.2) := subset_convexHull ℝ _ (by simp)
    have hV2 : V τ.2.1 ∈ triHull2D (V τ.1, V τ.2.1, V τ.2.2) := subset_convexHull ℝ _ (by simp)
    have hV3 : V τ.2.2 ∈ triHull2D (V τ.1, V τ.2.1, V τ.2.2) := subset_convexHull ℝ _ (by simp)
    have hQr : Q_sub[r.val]'r.isLt = V (bdryIdx r.val) := (hBdry r).symm
    have hQr' : Q_sub[(r.val + 1) % Q_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) =
        V (bdryIdx r'.val) := (hBdry r').symm
    rw [hQr, hQr']
    simp only [e_r, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he_τ
    rcases he_τ with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact hConv.segment_subset hV1 hV2
    · rw [h1, h2]; exact hConv.segment_subset hV2 hV3
    · rw [h1, h2]; exact hConv.segment_subset hV3 hV1

  
  
  
  have hf_nonneg : ∀ τ ∈ tris, ∀ x : ℝ × ℝ,
      0 ≤ σ * wRay [V τ.1, V τ.2.1, V τ.2.2] x := by
    intro τ hτ x
    rcases (hTriBounds τ hτ).2.2 x with h0 | h1 <;> omega
  have hGeOne : ∀ τ ∈ tris, ∀ x ∈ triInt2D (V τ.1, V τ.2.1, V τ.2.2),
      1 ≤ σ * wRay Q_sub x := by
    intro τ hτ x hx
    let φ : Fin K × Fin K × Fin K → ℤ := fun τ' => σ * wRay [V τ'.1, V τ'.2.1, V τ'.2.2] x
    have hnn_map : ∀ y ∈ tris.map φ, 0 ≤ y := by
      intro y hy
      rcases List.mem_map.mp hy with ⟨τ', hτ', rfl⟩
      exact hf_nonneg τ' hτ' x
    have hf1 : φ τ = 1 := (hTriBounds τ hτ).2.1 x hx
    have hle : φ τ ≤ (tris.map φ).sum :=
      List.single_le_sum hnn_map (φ τ) (List.mem_map.mpr ⟨τ, hτ, rfl⟩)
    have hsum_x : (tris.map φ).sum = σ * wRay Q_sub x := hSum x
    omega
  have hDetNe : ∀ τ ∈ tris, det2D (V τ.2.1 - V τ.1) (V τ.2.2 - V τ.1) ≠ 0 := by
    intro τ hτ h0
    have hpos := hDet τ hτ
    rw [h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos

  obtain ⟨ε_Q, tris_Q, hε_Q, _hVerts_Q, _hPW_Q, hEdgeSub_Q, hOff_Q, _hPos_Q⟩ :=
    hTriEx Q_sub hSimple
  let D_Q : Set (ℝ × ℝ) := ⋃ t ∈ tris_Q, triHull2D t
  have hDQ_eq : D_Q = jordanDisk2D Q_sub := by
    ext x
    by_cases hx : x ∈ polyEdgeSet2D Q_sub
    · exact ⟨fun _ => Or.inl hx, fun _ => hEdgeSub_Q hx⟩
    · obtain ⟨hiff, hdich⟩ := hOff_Q x hx
      simp only [jordanDisk2D, jordanInt2D, Set.mem_union, Set.mem_ofPred_eq, hx, false_or,
        not_false_eq_true, true_and]
      rw [hiff]
      rcases hε_Q with rfl | rfl <;> omega
  have hClosedDisk : IsClosed (jordanDisk2D Q_sub) := by
    have hListClosed : ∀ M : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        IsClosed (⋃ t ∈ M, triHull2D t) := by
      intro M
      induction M with
      | nil => simp
      | cons hd tl ih =>
          simp only [List.mem_cons, Set.iUnion_iUnion_eq_or_left]
          exact (hHullClosed hd.1 hd.2.1 hd.2.2).union ih
    rw [← hDQ_eq]
    exact hListClosed tris_Q

  have hDisjIntEdge : ∀ τ ∈ tris,
      Disjoint (triInt2D (V τ.1, V τ.2.1, V τ.2.2)) (polyEdgeSet2D Q_sub) := by
    intro τ hτ
    rw [Set.disjoint_left]
    intro z₀ hz₀_int hz₀_edge
    have hOpen_τ : IsOpen (triInt2D (V τ.1, V τ.2.1, V τ.2.2)) :=
      (hTriGeom (V τ.1) (V τ.2.1) (V τ.2.2) (hDetNe τ hτ)).1
    obtain ⟨ρ_z, hρ_pos, hBall⟩ := Metric.isOpen_iff.mp hOpen_τ z₀ hz₀_int
    rcases Set.mem_iUnion.mp hz₀_edge with ⟨r, hz₀_seg⟩
    let a := Q_sub[r.val]'r.isLt
    let b := Q_sub[(r.val + 1) % Q_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))
    change z₀ ∈ segment ℝ a b at hz₀_seg
    rcases hz₀_seg with ⟨u₀, t₀, hu₀, ht₀, hut₀, hz₀_eq⟩
    have hu₀' : u₀ = 1 - t₀ := by linarith
    have ht₀_le : t₀ ≤ 1 := by linarith
    have hba_den_pos : 0 < 4 * (‖b - a‖ + 1) := by linarith [norm_nonneg (b - a)]
    let δ_s : ℝ := min (1 / 4) (ρ_z / (4 * (‖b - a‖ + 1)))
    have hδs_pos : 0 < δ_s := lt_min (by norm_num) (div_pos hρ_pos hba_den_pos)
    have hδs_le_q : δ_s ≤ 1 / 4 := min_le_left _ _
    have hδs_le_rho : δ_s ≤ ρ_z / (4 * (‖b - a‖ + 1)) := min_le_right _ _
    have hδs_norm_lt : δ_s * ‖b - a‖ < ρ_z / 2 := by
      have hmul : δ_s * (4 * (‖b - a‖ + 1)) ≤ ρ_z := (le_div_iff₀ hba_den_pos).mp hδs_le_rho
      nlinarith [norm_nonneg (b - a)]
    let s₀ : ℝ := (1 - δ_s) * t₀ + δ_s * (1 / 2)
    have hs₀_mem : s₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp only [s₀]; nlinarith, by dsimp only [s₀]; nlinarith⟩
    let p₀ : ℝ × ℝ := (1 - s₀) • a + s₀ • b
    have hp₀_sub : p₀ - z₀ = (s₀ - t₀) • (b - a) := by
      rw [← hz₀_eq, hu₀']
      ext <;> simp only [p₀, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    have hs₀_abs : |s₀ - t₀| ≤ δ_s := by
      dsimp only [s₀]
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hdist_p₀ : dist p₀ z₀ < ρ_z / 2 := by
      rw [dist_eq_norm, hp₀_sub, norm_smul, Real.norm_eq_abs]
      have hle : |s₀ - t₀| * ‖b - a‖ ≤ δ_s * ‖b - a‖ :=
        mul_le_mul_of_nonneg_right hs₀_abs (norm_nonneg (b - a))
      linarith
    let nL : ℝ × ℝ := (-(b.2 - a.2), b.1 - a.1)
    obtain ⟨η₀, hη₀_pos, hJump⟩ := hJumpOpen r s₀ hs₀_mem
    have hnL_den_pos : 0 < 4 * (‖nL‖ + 1) := by linarith [norm_nonneg nL]
    let η : ℝ := min (η₀ / 2) (ρ_z / (4 * (‖nL‖ + 1)))
    have hη_pos : 0 < η := lt_min (by linarith) (div_pos hρ_pos hnL_den_pos)
    have hη_lt : η < η₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hη_le_rho : η ≤ ρ_z / (4 * (‖nL‖ + 1)) := min_le_right _ _
    have hη_norm_lt : η * ‖nL‖ < ρ_z / 2 := by
      have hmul : η * (4 * (‖nL‖ + 1)) ≤ ρ_z := (le_div_iff₀ hnL_den_pos).mp hη_le_rho
      nlinarith [norm_nonneg nL]
    let z_pos : ℝ × ℝ := p₀ + η • nL
    let z_neg : ℝ × ℝ := p₀ - η • nL
    have hz_pos_ball : z_pos ∈ Metric.ball z₀ ρ_z := by
      rw [Metric.mem_ball]
      have hd1 : dist z_pos p₀ = η * ‖nL‖ := by
        dsimp only [z_pos]
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos]
      linarith [dist_triangle z_pos p₀ z₀]
    have hz_neg_ball : z_neg ∈ Metric.ball z₀ ρ_z := by
      rw [Metric.mem_ball]
      have hd1 : dist z_neg p₀ = η * ‖nL‖ := by
        dsimp only [z_neg]
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_pos hη_pos]
      linarith [dist_triangle z_neg p₀ z₀]
    have hz_pos_int := hBall hz_pos_ball
    have hz_neg_int := hBall hz_neg_ball
    obtain ⟨hz_pos_not, hz_neg_not, hw_diff⟩ := hJump η hη_pos hη_lt
    have hge_pos := hGeOne τ hτ z_pos hz_pos_int
    have hge_neg := hGeOne τ hτ z_neg hz_neg_int
    have hdich_pos := (hOff_Q z_pos hz_pos_not).2
    have hdich_neg := (hOff_Q z_neg hz_neg_not).2
    dsimp only [z_pos, z_neg, p₀, a, b, nL] at hge_pos hge_neg hdich_pos hdich_neg hw_diff
    rcases hσ with rfl | rfl <;> rcases hε_Q with rfl | rfl <;> omega

  obtain ⟨τ₀, hτ₀⟩ := List.exists_mem_of_ne_nil tris hTrisNe
  let x₀ : ℝ × ℝ := (1 / 3 : ℝ) • V τ₀.1 + (1 / 3 : ℝ) • V τ₀.2.1 + (1 / 3 : ℝ) • V τ₀.2.2
  have hx₀_int : x₀ ∈ triInt2D (V τ₀.1, V τ₀.2.1, V τ₀.2.2) :=
    (hTriGeom (V τ₀.1) (V τ₀.2.1) (V τ₀.2.2) (hDetNe τ₀ hτ₀)).2.1
  have hx₀_not : x₀ ∉ polyEdgeSet2D Q_sub :=
    Set.disjoint_left.mp (hDisjIntEdge τ₀ hτ₀) hx₀_int
  have hge_x₀ : 1 ≤ σ * wRay Q_sub x₀ := hGeOne τ₀ hτ₀ x₀ hx₀_int
  have hdich_x₀ := (hOff_Q x₀ hx₀_not).2
  have hPin : ε_Q = σ ∧ wRay Q_sub x₀ = σ := by
    rcases hσ with rfl | rfl <;> rcases hε_Q with rfl | rfl <;> omega

  have hW_dich : ∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D Q_sub →
      (wRay Q_sub x = 0 ∨ wRay Q_sub x = σ) := by
    intro x hx
    rw [← hPin.1]
    exact (hOff_Q x hx).2

  have hIntSub : ∀ τ ∈ tris, triInt2D (V τ.1, V τ.2.1, V τ.2.2) ⊆ jordanInt2D Q_sub := by
    intro τ hτ x hx
    have hx_not : x ∉ polyEdgeSet2D Q_sub :=
      Set.disjoint_left.mp (hDisjIntEdge τ hτ) hx
    have hge := hGeOne τ hτ x hx
    refine ⟨hx_not, ?_⟩
    intro hw0
    rw [hw0, mul_zero] at hge
    omega

  have hHullSub : ∀ τ ∈ tris, triHull2D (V τ.1, V τ.2.1, V τ.2.2) ⊆ jordanDisk2D Q_sub := by
    intro τ hτ
    have hDense := (hTriGeom (V τ.1) (V τ.2.1) (V τ.2.2) (hDetNe τ hτ)).2.2
    exact hDense.trans (closure_minimal ((hIntSub τ hτ).trans Set.subset_union_right) hClosedDisk)

  have hPW : List.Pairwise (fun τ₁ τ₂ =>
      Disjoint (triInt2D (V τ₁.1, V τ₁.2.1, V τ₁.2.2))
               (triInt2D (V τ₂.1, V τ₂.2.1, V τ₂.2.2))) tris := by
    have hTwoLeSum : ∀ (φ : Fin K × Fin K × Fin K → ℤ) (l : List (Fin K × Fin K × Fin K)),
        (∀ a ∈ l, 0 ≤ φ a) →
        ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length), i < j →
          φ (l[i]'hi) + φ (l[j]'hj) ≤ (l.map φ).sum := by
      intro φ l
      induction l with
      | nil => intro _ i _ hi; exact False.elim (Nat.not_lt_zero i hi)
      | cons hd tl ih =>
          intro hnn i j hi hj hij
          cases i with
          | zero =>
              cases j with
              | zero => omega
              | succ j' =>
                  have hj' : j' < tl.length := Nat.lt_of_succ_lt_succ hj
                  simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.map_cons,
                    List.sum_cons]
                  have hnn_tl : ∀ y ∈ tl.map φ, 0 ≤ y := by
                    intro y hy
                    rcases List.mem_map.mp hy with ⟨a, ha, rfl⟩
                    exact hnn a (List.mem_cons_of_mem _ ha)
                  have hle : φ (tl[j']'hj') ≤ (tl.map φ).sum :=
                    List.single_le_sum hnn_tl _ (List.mem_map.mpr ⟨tl[j']'hj', List.getElem_mem hj', rfl⟩)
                  omega
          | succ i' =>
              cases j with
              | zero => omega
              | succ j' =>
                  have hi' : i' < tl.length := Nat.lt_of_succ_lt_succ hi
                  have hj' : j' < tl.length := Nat.lt_of_succ_lt_succ hj
                  have hij' : i' < j' := Nat.lt_of_succ_lt_succ hij
                  simp only [List.getElem_cons_succ, List.map_cons, List.sum_cons]
                  have hhd : 0 ≤ φ hd := hnn hd List.mem_cons_self
                  have hih := ih (fun a ha => hnn a (List.mem_cons_of_mem _ ha)) i' j' hi' hj' hij'
                  omega
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    have hx_not : x ∉ polyEdgeSet2D Q_sub := (hIntSub tris[i] (List.getElem_mem hi) hxi).1
    have hwd := hW_dich x hx_not
    have hle1 : σ * wRay Q_sub x ≤ 1 := by
      rcases hσ with rfl | rfl <;> rcases hwd with hw0 | hws <;> omega
    let φ : Fin K × Fin K × Fin K → ℤ := fun τ => σ * wRay [V τ.1, V τ.2.1, V τ.2.2] x
    have hfi : φ (tris[i]'hi) = 1 :=
      (hTriBounds (tris[i]'hi) (List.getElem_mem hi)).2.1 x hxi
    have hfj : φ (tris[j]'hj) = 1 :=
      (hTriBounds (tris[j]'hj) (List.getElem_mem hj)).2.1 x hxj
    have hge2 : φ (tris[i]'hi) + φ (tris[j]'hj) ≤ (tris.map φ).sum :=
      hTwoLeSum φ tris (fun τ hτ => hf_nonneg τ hτ x) i j hi hj hij
    have hsum_x : (tris.map φ).sum = σ * wRay Q_sub x := hSum x
    omega

  have hCov : (⋃ τ ∈ tris, triHull2D (V τ.1, V τ.2.1, V τ.2.2)) = jordanDisk2D Q_sub := by
    apply Set.Subset.antisymm (Set.iUnion₂_subset hHullSub)
    intro x hx
    rcases hx with hx_edge | ⟨_hx_not, hw_ne⟩
    · rcases Set.mem_iUnion.mp hx_edge with ⟨r, hr_seg⟩
      obtain ⟨τ, hτ, hsub⟩ := hBdryCov r
      exact Set.mem_biUnion hτ (hsub hr_seg)
    · by_contra hnot
      let φ : Fin K × Fin K × Fin K → ℤ := fun τ => σ * wRay [V τ.1, V τ.2.1, V τ.2.2] x
      have hzero : ∀ y ∈ tris.map φ, y = 0 := by
        intro y hy
        rcases List.mem_map.mp hy with ⟨τ, hτ, rfl⟩
        have hx_out : x ∉ triHull2D (V τ.1, V τ.2.1, V τ.2.2) :=
          fun hmem => hnot (Set.mem_biUnion hτ hmem)
        dsimp only [φ]
        rw [(hTriBounds τ hτ).1 x hx_out, mul_zero]
      have hsum0 : (tris.map φ).sum = 0 := List.sum_eq_zero hzero
      have hsum_x : (tris.map φ).sum = σ * wRay Q_sub x := hSum x
      rw [hsum0] at hsum_x
      rcases hσ with rfl | rfl <;> omega

  exact ⟨⟨hW_dich, ⟨x₀, hx₀_not, hPin.2⟩⟩, hNodup, hIntSub, hPW, hCov, hJumpOpen⟩

