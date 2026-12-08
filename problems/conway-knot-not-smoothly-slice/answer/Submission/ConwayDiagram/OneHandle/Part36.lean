import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.OneHandle.Part35

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem prism_blister_cleaning_and_collar_reroute (_hTK : PAOrientedToolkitProp)
    (_hRel2D : RelPolyHomeo2DSpec)
    (_hCut : CutSurfByPlanesProp)
    (_hGenus : OrientedSurfGenusParityProp)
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
    (K_big : List AnnTri3)
    (ε_n : Fin 4 → Fin (128 * m - 1) → ℝ)
    (β_n β_n_inv : Fin 4 → Fin (128 * m - 1) → R3 → R3)
    (hK_big :
      let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
      let δ_x : ℝ := η / 16
      let R_m : ℝ := (4 * m : ℝ)
      let c_a : ℝ := c₁ - (7 / 4 : ℝ) * δ_x
      let c_b : ℝ := c₁ - (3 / 2 : ℝ) * δ_x
      IsSquareTubeAnnulus h_tilde h_tilde_inv c₁ c_a c_b (0, 0) R_m (1 / 256) K_big)
    (hNeck : ∀ (side : Fin 4) (k : Fin (128 * m - 1)),
      let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
      let δ_x : ℝ := η / 16
      let R_m : ℝ := (4 * m : ℝ)
      let c_c : ℝ := c₁ - (11 / 8 : ℝ) * δ_x
      let c_d : ℝ := c₁ - (5 / 4 : ℝ) * δ_x
      let s_k : ℝ := -R_m + ((k.val + 1 : ℕ) : ℝ) / 16
      let p := neckCenter R_m side s_k
      let ε := ε_n side k
      let C_n := sqTubeShellDom (c₁ + δ_x) p (1 / 128 - ε) (1 / 128 + ε)
      ε ∈ Set.Ioo (0 : ℝ) (1 / 512) ∧
      IsPLHomeoOn C_n (β_n side k '' C_n) (β_n side k) (β_n_inv side k) ∧
      (∀ x ∈ C_n, c_c ≤ |x 0| → β_n side k x = h_tilde x) ∧
      (∀ x ∈ C_n, |x 0| ≤ c_c → |h_tilde_inv (β_n side k x) 0| < c_d) ∧
      β_n side k '' sqTubeShellDom c₁ p (1 / 128 - ε) (1 / 128 + ε) ⊆
        h_tilde '' {u : R3 | |u 0| ≤ c₁ ∧ |u 1 - p.1| < 9 / 1024 ∧ |u 2 - p.2| < 9 / 1024} ∧
      (∀ x ∈ C_n, |x 0| ≤ c₁ →
        (match side.val with
         | 0 => x 2 = s_k ∧ x 1 ≤ R_m - 1 / 128 + ε
         | 1 => x 1 = s_k ∧ x 2 ≤ R_m - 1 / 128 + ε
         | 2 => x 2 = s_k ∧ -R_m + 1 / 128 - ε ≤ x 1
         | _ => x 1 = s_k ∧ -R_m + 1 / 128 - ε ≤ x 2) →
        max (|h_tilde_inv (β_n side k x) 1|) (|h_tilde_inv (β_n side k x) 2|) < R_m - 3 / 512) ∧
      (∀ x ∈ C_n, |x 0| ≤ c₁ →
        (match side.val with
         | 0 => x 2 = s_k ∧ R_m + 1 / 128 - ε ≤ x 1
         | 1 => x 1 = s_k ∧ R_m + 1 / 128 - ε ≤ x 2
         | 2 => x 2 = s_k ∧ x 1 ≤ -R_m - 1 / 128 + ε
         | _ => x 1 = s_k ∧ x 2 ≤ -R_m - 1 / 128 + ε) →
        R_m + 3 / 512 < max (|h_tilde_inv (β_n side k x) 1|) (|h_tilde_inv (β_n side k x) 2|))) :
    let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
    let δ_x : ℝ := η / 16
    let R_m : ℝ := (4 * m : ℝ)
    let c_d : ℝ := c₁ - (5 / 4 : ℝ) * δ_x
    ∃ (K_clean K_core domTris_col : List AnnTri3)
      (t_cut : Fin 4 → Fin (128 * m - 1) → ℝ)
      (Δ_map : Fin 4 → Fin (128 * m - 1) → ℝ × ℝ → R3)
      (γs : List (List R3)),
      K_clean ≠ [] ∧
      IsOrientedTriSurf2 K_clean ∧
      IsPreconnected (annSurfCarrier K_clean) ∧
      annSurfCarrier K_clean ⊆
        h_tilde '' {u : R3 | |u 0| ≤ c₁ ∧
          R_m - 1 / 32 < max (|u 1|) (|u 2|) ∧ max (|u 1|) (|u 2|) < R_m + 1 / 32} ∧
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
      (∀ (side : Fin 4) (k : Fin (128 * m - 1)),
        t_cut side k ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) ∧
        ContinuousOn (Δ_map side k) (Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1) ∧
        (let s_k : ℝ := -R_m + ((k.val + 1 : ℕ) : ℝ) / 16
         let p := neckCenter R_m side s_k
         Δ_map side k '' (Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1) ⊆
           h_tilde '' {u : R3 | |u 0| ≤ c₁ ∧ |u 1 - p.1| < 9 / 1024 ∧ |u 2 - p.2| < 9 / 1024} ∧
         (∀ w ∈ Set.Icc (-1 : ℝ) 1,
           (h_tilde_inv (Δ_map side k (c₁, w))) 0 = c₁ ∧
           (h_tilde_inv (Δ_map side k (-c₁, w))) 0 = -c₁) ∧
         (∀ x₀ ∈ Set.Icc (-c₁) c₁,
           max (|(h_tilde_inv (Δ_map side k (x₀, -1))) 1|)
               (|(h_tilde_inv (Δ_map side k (x₀, -1))) 2|) < R_m - 3 / 512 ∧
           R_m + 3 / 512 <
             max (|(h_tilde_inv (Δ_map side k (x₀, 1))) 1|)
                 (|(h_tilde_inv (Δ_map side k (x₀, 1))) 2|)))) ∧
      (∀ i : Fin (4 * (128 * m - 1)), ∀ hi : i.val < γs.length,
        let idx := perimNeckAt m i
        let s_k : ℝ := -R_m + ((idx.2.val + 1 : ℕ) : ℝ) / 16
        let r_t : ℝ := 1 / 128 + ε_n idx.1 idx.2 * t_cut idx.1 idx.2
        let s_i : ℝ := neckCutPerimVal R_m idx.1 s_k r_t
        annSurfCarrier K_core ∩
          (Δ_map idx.1 idx.2 '' (Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1)) =
            polyChain3D (γs[i.val]'hi) ∧
        IsChordlessSpanningArc K_core
          (h_tilde '' {x : R3 | x ∈ sqTubeDom c₁ (0, 0) R_m ∧ x 0 = -c_d})
          (h_tilde '' {x : R3 | x ∈ sqTubeDom c₁ (0, 0) R_m ∧ x 0 = c_d})
          (γs[i.val]'hi) ∧
        (∀ h0 : 0 < (γs[i.val]'hi).length,
          (γs[i.val]'hi)[0]'h0 = h_tilde (sqTubePerimPt (-c_d) (0, 0) R_m s_i)) ∧
        (∀ hL : (γs[i.val]'hi).length - 1 < (γs[i.val]'hi).length,
          (γs[i.val]'hi)[(γs[i.val]'hi).length - 1]'hL =
            h_tilde (sqTubePerimPt c_d (0, 0) R_m s_i))) ∧
      (∀ z₀ z₁ : R3, ∀ α : ℝ → R3,
        z₀ ∈ annSurfCarrier K_big →
        c_d ≤ |(h_tilde_inv z₀) 0| →
        z₁ ∈ annSurfCarrier K_core →
        ContinuousOn α (Set.Icc (0 : ℝ) 1) →
        α 0 = z₀ → α 1 = z₁ →
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          α t ∈ annSurfCarrier K_core \ ⋃ j : Fin γs.length, polyChain3D (γs[j.val]'j.isLt)) →
        (z₁ ∈ annSurfCarrier K_big ∧
          ∃ α' : ℝ → R3,
            ContinuousOn α' (Set.Icc (0 : ℝ) 1) ∧
            α' 0 = z₀ ∧ α' 1 = z₁ ∧
            ∀ t ∈ Set.Icc (0 : ℝ) 1,
              α' t ∈ annSurfCarrier K_big \
                ⋃ p_idx : Fin 4 × Fin (128 * m - 1),
                  Δ_map p_idx.1 p_idx.2 '' (Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1)) ∨
        (∃ (side : Fin 4) (k : Fin (128 * m - 1)),
          let s_k : ℝ := -R_m + ((k.val + 1 : ℕ) : ℝ) / 16
          let p := neckCenter R_m side s_k
          z₁ ∈ h_tilde '' {u : R3 | |u 0| ≤ c_d ∧
            |u 1 - p.1| < 9 / 1024 ∧ |u 2 - p.2| < 9 / 1024} ∧
          ∃ z₁' ∈ annSurfCarrier K_big ∩
              h_tilde '' {u : R3 | |u 0| ≤ c_d ∧
                |u 1 - p.1| < 9 / 1024 ∧ |u 2 - p.2| < 9 / 1024},
            ∃ α' : ℝ → R3,
              ContinuousOn α' (Set.Icc (0 : ℝ) 1) ∧
              α' 0 = z₀ ∧ α' 1 = z₁' ∧
              ∀ t ∈ Set.Icc (0 : ℝ) 1,
                α' t ∈ annSurfCarrier K_big \
                  ⋃ p_idx : Fin 4 × Fin (128 * m - 1),
                    Δ_map p_idx.1 p_idx.2 '' (Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1))) :=
by
  classical
  intro c₁ δ_x R_m c_d
  let c_a : ℝ := c₁ - (7 / 4 : ℝ) * δ_x
  let c_b : ℝ := c₁ - (3 / 2 : ℝ) * δ_x
  let c_c : ℝ := c₁ - (11 / 8 : ℝ) * δ_x
  let M : ℕ := 128 * m - 1

  have hη_pos : 0 < η := hη.1
  have hη_lt : η < 1 / 2 := hη.2
  have hδ_pos : 0 < δ_x := by dsimp [δ_x]; linarith
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; linarith
  have hca_pos : 0 < c_a := by dsimp [c_a, c₁, δ_x]; linarith
  have hcc_pos : 0 < c_c := by dsimp [c_c, c₁, δ_x]; linarith
  have hcd_pos : 0 < c_d := by dsimp [c_d, c₁, δ_x]; linarith
  have hca_lt_cc : c_a < c_c := by dsimp [c_a, c_c]; linarith
  have hcc_lt_cd : c_c < c_d := by dsimp [c_c, c_d]; linarith
  have hcd_lt_c1 : c_d < c₁ := by dsimp [c_d]; linarith
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hRm_ge4 : (4 : ℝ) ≤ R_m := by dsimp [R_m]; linarith
  have hM_ge127 : 127 ≤ M := by dsimp [M]; omega
  have hM_add1 : (M : ℝ) + 1 = 128 * (m : ℝ) := by
    have h_nat : (128 * m - 1 : ℕ) + 1 = 128 * m := by omega
    have h_cast : (((128 * m - 1 : ℕ) + 1 : ℕ) : ℝ) = ((128 * m : ℕ) : ℝ) := by
      exact_mod_cast h_nat
    dsimp only [M]
    push_cast at h_cast ⊢
    linarith

  let skFn : Fin M → ℝ := fun k => -R_m + ((k.val + 1 : ℕ) : ℝ) / 16
  have hSk_bounds : ∀ k : Fin M, -R_m + 1 / 16 ≤ skFn k ∧ skFn k ≤ R_m - 1 / 16 := by
    intro k
    have hk1 : (1 : ℝ) ≤ ((k.val + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k.val + 1)
    have hkM : ((k.val + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (by have := k.isLt; omega : k.val + 1 ≤ M)
    dsimp only [skFn, R_m]
    exact ⟨by linarith, by linarith⟩

  have hSk_diff : ∀ k₁ k₂ : Fin M,
      skFn k₂ - skFn k₁ = ((k₂.val : ℝ) - (k₁.val : ℝ)) / 16 := by
    intro k₁ k₂
    dsimp only [skFn]
    push_cast
    ring

  have hSideCases : ∀ s : Fin 4, s.val = 0 ∨ s.val = 1 ∨ s.val = 2 ∨ s.val = 3 := by
    intro s; have := s.isLt; omega

  have hInj_ht : Function.Injective h_tilde := Function.LeftInverse.injective hLeft_ht
  have hRight_ht : ∀ z ∈ h_tilde '' Set.univ, h_tilde (h_tilde_inv z) = z := by
    rintro z ⟨x, _, rfl⟩
    rw [hLeft_ht]

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  
  let perimNeckInv : Fin 4 × Fin M → Fin (4 * M) := fun idx =>
    if idx.1.val = 0 then ⟨idx.2.val, by have := idx.2.isLt; omega⟩
    else if idx.1.val = 1 then ⟨2 * M - 1 - idx.2.val, by have := idx.2.isLt; omega⟩
    else if idx.1.val = 2 then ⟨3 * M - 1 - idx.2.val, by have := idx.2.isLt; omega⟩
    else ⟨3 * M + idx.2.val, by have := idx.2.isLt; omega⟩

  have hRight_perim : ∀ idx : Fin 4 × Fin M, perimNeckAt m (perimNeckInv idx) = idx := by
    rintro ⟨s, k⟩
    have hk : k.val < M := k.isLt
    rcases hSideCases s with hs | hs | hs | hs
    · have hp : perimNeckInv (s, k) = ⟨k.val, by omega⟩ := by
        apply Fin.ext; dsimp only [perimNeckInv]; rw [hs]; simp
      rw [hp]; unfold perimNeckAt; dsimp only [M] at hk ⊢
      rw [dif_pos hk]
      exact Prod.ext (Fin.ext hs.symm) rfl
    · have hp : perimNeckInv (s, k) = ⟨2 * M - 1 - k.val, by omega⟩ := by
        apply Fin.ext; dsimp only [perimNeckInv]; rw [hs]; simp
      rw [hp]; unfold perimNeckAt
      have hnot0 : ¬ (2 * M - 1 - k.val < 128 * m - 1) := by dsimp [M] at hk ⊢; omega
      have hlt1 : 2 * M - 1 - k.val < 2 * (128 * m - 1) := by dsimp [M] at hk ⊢; omega
      rw [dif_neg hnot0, dif_pos hlt1]
      exact Prod.ext (Fin.ext hs.symm) (Fin.ext (by dsimp [M] at hk ⊢; omega))
    · have hp : perimNeckInv (s, k) = ⟨3 * M - 1 - k.val, by omega⟩ := by
        apply Fin.ext; dsimp only [perimNeckInv]; rw [hs]; simp
      rw [hp]; unfold perimNeckAt
      have hnot0 : ¬ (3 * M - 1 - k.val < 128 * m - 1) := by dsimp [M] at hk ⊢; omega
      have hnot1 : ¬ (3 * M - 1 - k.val < 2 * (128 * m - 1)) := by dsimp [M] at hk ⊢; omega
      have hlt2 : 3 * M - 1 - k.val < 3 * (128 * m - 1) := by dsimp [M] at hk ⊢; omega
      rw [dif_neg hnot0, dif_neg hnot1, dif_pos hlt2]
      exact Prod.ext (Fin.ext hs.symm) (Fin.ext (by dsimp [M] at hk ⊢; omega))
    · have hp : perimNeckInv (s, k) = ⟨3 * M + k.val, by omega⟩ := by
        apply Fin.ext; dsimp only [perimNeckInv]; rw [hs]; simp
      rw [hp]; unfold perimNeckAt
      have hnot0 : ¬ (3 * M + k.val < 128 * m - 1) := by dsimp [M] at hk ⊢; omega
      have hnot1 : ¬ (3 * M + k.val < 2 * (128 * m - 1)) := by dsimp [M] at hk ⊢; omega
      have hnot2 : ¬ (3 * M + k.val < 3 * (128 * m - 1)) := by dsimp [M] at hk ⊢; omega
      rw [dif_neg hnot0, dif_neg hnot1, dif_neg hnot2]
      exact Prod.ext (Fin.ext hs.symm) (Fin.ext (by dsimp [M] at hk ⊢; omega))

  have hLeft_perim : ∀ i : Fin (4 * M), perimNeckInv (perimNeckAt m i) = i := by
    intro i
    have hi : i.val < 4 * M := i.isLt
    by_cases h0 : i.val < 128 * m - 1
    · have hp : perimNeckAt m i = (⟨0, by decide⟩, ⟨i.val, h0⟩) := by
        unfold perimNeckAt; rw [dif_pos h0]
      rw [hp]; simp [perimNeckInv]
    · by_cases h1 : i.val < 2 * (128 * m - 1)
      · have hp : perimNeckAt m i = (⟨1, by decide⟩, ⟨2 * (128 * m - 1) - 1 - i.val, by omega⟩) := by
          unfold perimNeckAt; rw [dif_neg h0, dif_pos h1]
        rw [hp]; apply Fin.ext; simp only [perimNeckInv]; dsimp [M]; omega
      · by_cases h2 : i.val < 3 * (128 * m - 1)
        · have hp : perimNeckAt m i = (⟨2, by decide⟩, ⟨3 * (128 * m - 1) - 1 - i.val, by omega⟩) := by
            unfold perimNeckAt; rw [dif_neg h0, dif_neg h1, dif_pos h2]
          rw [hp]; apply Fin.ext; simp only [perimNeckInv]; dsimp [M]; omega
        · have hp : perimNeckAt m i = (⟨3, by decide⟩, ⟨i.val - 3 * (128 * m - 1), by dsimp [M] at hi; omega⟩) := by
            unfold perimNeckAt; rw [dif_neg h0, dif_neg h1, dif_neg h2]
          rw [hp]; apply Fin.ext; simp only [perimNeckInv]; dsimp [M] at hi ⊢; omega

  have hInj_perim : Function.Injective (perimNeckAt m) :=
    Function.LeftInverse.injective hLeft_perim

  
  let Box_of : Fin 4 → Fin M → Set R3 := fun s k =>
    let p := neckCenter R_m s (skFn k)
    h_tilde '' {u : R3 | |u 0| ≤ c₁ ∧ |u 1 - p.1| < 9 / 1024 ∧ |u 2 - p.2| < 9 / 1024}

  have hNeckBoxes_disj : ∀ (idx₁ idx₂ : Fin 4 × Fin M), idx₁ ≠ idx₂ →
      Disjoint (Box_of idx₁.1 idx₁.2) (Box_of idx₂.1 idx₂.2) := by
    rintro ⟨s₁, k₁⟩ ⟨s₂, k₂⟩ hne
    rw [Set.disjoint_left]
    rintro z ⟨u₁, ⟨_, h1a, h1b⟩, rfl⟩ ⟨u₂, ⟨_, h2a, h2b⟩, hEq⟩
    have hu_eq : u₁ = u₂ := hInj_ht hEq.symm
    subst hu_eq
    have hsk₁ := hSk_bounds k₁
    have hsk₂ := hSk_bounds k₂
    rcases abs_lt.mp h1a with ⟨h1a_lo, h1a_hi⟩
    rcases abs_lt.mp h1b with ⟨h1b_lo, h1b_hi⟩
    rcases abs_lt.mp h2a with ⟨h2a_lo, h2a_hi⟩
    rcases abs_lt.mp h2b with ⟨h2b_lo, h2b_hi⟩
    by_cases hs_eq : s₁ = s₂
    · subst hs_eq
      have hk_ne : k₁.val ≠ k₂.val := fun hk => hne (Prod.ext rfl (Fin.ext hk))
      have hk_gap : (1 / 16 : ℝ) ≤ |skFn k₁ - skFn k₂| := by
        rcases lt_or_gt_of_ne hk_ne with hlt | hgt
        · have hd := hSk_diff k₁ k₂
          have h1 : (1 : ℝ) ≤ (k₂.val : ℝ) - (k₁.val : ℝ) := by
            have hc : ((k₁.val + 1 : ℕ) : ℝ) ≤ (k₂.val : ℝ) := by exact_mod_cast hlt
            push_cast at hc; linarith
          rw [abs_sub_comm, hd, abs_of_pos (by linarith)]
          linarith
        · have hd := hSk_diff k₂ k₁
          have h1 : (1 : ℝ) ≤ (k₁.val : ℝ) - (k₂.val : ℝ) := by
            have hc : ((k₂.val + 1 : ℕ) : ℝ) ≤ (k₁.val : ℝ) := by exact_mod_cast hgt
            push_cast at hc; linarith
          rw [hd, abs_of_pos (by linarith)]
          linarith
      have h_close : |skFn k₁ - skFn k₂| ≤ 18 / 1024 := by
        rcases hSideCases s₁ with hs₁ | hs₁ | hs₁ | hs₁ <;>
          simp only [neckCenter, hs₁] at h1a_lo h1a_hi h1b_lo h1b_hi h2a_lo h2a_hi h2b_lo h2b_hi <;>
          exact abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    · rcases hSideCases s₁ with hs₁ | hs₁ | hs₁ | hs₁ <;>
        rcases hSideCases s₂ with hs₂ | hs₂ | hs₂ | hs₂ <;>
        try exact hs_eq (Fin.ext (hs₁.trans hs₂.symm))
      all_goals
        simp only [neckCenter, hs₁, hs₂] at h1a_lo h1a_hi h1b_lo h1b_hi h2a_lo h2a_hi h2b_lo h2b_hi
        linarith

  
  have hGPA_lat : (∀ (w : R3) (c : ℝ), IsGlobalPA (fun x => inner ℝ w x + c)) ∧
      (∀ (a : ℝ) (f : R3 → ℝ), IsGlobalPA f → IsGlobalPA (fun x => a * f x)) ∧
      (∀ f g : R3 → ℝ, IsGlobalPA f → IsGlobalPA g →
        IsGlobalPA (fun x => f x + g x) ∧
        IsGlobalPA (fun x => f x - g x) ∧
        IsGlobalPA (fun x => max (f x) (g x)) ∧
        IsGlobalPA (fun x => min (f x) (g x))) :=
    ⟨global_pa_lattice_and_mcshane_approx.1,
     global_pa_lattice_and_mcshane_approx.2.1,
     global_pa_lattice_and_mcshane_approx.2.2.1⟩

  have hChart_ex : ∀ (side : Fin 4) (k : Fin M),
      ∃ (Ψ Ψ_inv : R3 → R3) (c_fl : ℝ),
        pbPrismChartSpec h_tilde h_tilde_inv c₁ δ_x R_m c_c c_d side (skFn k) (ε_n side k)
          Ψ Ψ_inv c_fl := by
    intro side k
    obtain ⟨hε_sk, hRest_sk⟩ := hNeck side k
    exact u_arch_neck_prism_pl_chart _hTK farkas_pa_extension_and_collar_inverse.1
      global_pa_lattice_and_mcshane_approx.2.2.2.1 hGPA_lat
      h_tilde h_tilde_inv c₁ δ_x R_m c_c c_d side (skFn k) (ε_n side k)
      (β_n side k) (β_n_inv side k)
      hCont_ht hCont_inv hLeft_ht hcc_pos hcc_lt_cd hcd_lt_c1 hδ_pos hRm_ge4
      (hSk_bounds k).1 (hSk_bounds k).2 hε_sk hRest_sk

  let Ψ : Fin 4 → Fin M → R3 → R3 := fun s k => (hChart_ex s k).choose
  let Ψ_inv : Fin 4 → Fin M → R3 → R3 := fun s k => (hChart_ex s k).choose_spec.choose
  let c_fl_raw : Fin 4 → Fin M → ℝ := fun s k =>
    (hChart_ex s k).choose_spec.choose_spec.choose
  have hChart_raw : ∀ (s : Fin 4) (k : Fin M),
      pbPrismChartSpec h_tilde h_tilde_inv c₁ δ_x R_m c_c c_d s (skFn k) (ε_n s k)
        (Ψ s k) (Ψ_inv s k) (c_fl_raw s k) :=
    fun s k => (hChart_ex s k).choose_spec.choose_spec.choose_spec

  have hUniv_ne : (Finset.univ : Finset (Fin 4 × Fin M)).Nonempty :=
    ⟨(⟨0, by decide⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
  obtain ⟨idx_max, _, hMax_cfl⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin 4 × Fin M))
      (fun idx => c_fl_raw idx.1 idx.2) hUniv_ne
  let c_flat : ℝ := c_fl_raw idx_max.1 idx_max.2
  have hcflat_ge : c_c ≤ c_flat := (hChart_raw idx_max.1 idx_max.2).1
  have hcflat_lt_cd : c_flat < c_d := (hChart_raw idx_max.1 idx_max.2).2.1
  have hCharts : ∀ (s : Fin 4) (k : Fin M),
      pbPrismChartSpec h_tilde h_tilde_inv c₁ δ_x R_m c_c c_d s (skFn k) (ε_n s k)
        (Ψ s k) (Ψ_inv s k) c_flat := by
    intro s k
    have hle : c_fl_raw s k ≤ c_flat := hMax_cfl (s, k) (Finset.mem_univ _)
    obtain ⟨_, _, hPL, hOpen, hSub, hGt, hLe_raw, hCol, hCent, hFeet⟩ := hChart_raw s k
    exact ⟨hcflat_ge, hcflat_lt_cd, hPL, hOpen, hSub, hGt,
      fun u hu huc => le_trans (hLe_raw u hu huc) hle, hCol, hCent, hFeet⟩

  let c_mid : ℝ := (c_flat + c_d) / 2
  have hcflat_lt_cmid : c_flat < c_mid := by dsimp [c_mid]; linarith
  have hcmid_lt_cd : c_mid < c_d := by dsimp [c_mid]; linarith

  have hCapChi : pbCapAndClosedChiProp :=
    planar_poly_cap_tri_surf_and_closed_chi_bound _hRel2D _hCut
      w_ray_engine_and_triangle tri_surf_partition_valid_fans_and_chi_add
      closed_comb_surf_cohom_rank_and_cycle_orth

  
  have hClosedCarrier : ∀ S : List AnnTri3, IsClosed (annSurfCarrier S) := by
    intro S
    induction S with
    | nil =>
      have hEq : annSurfCarrier [] = ∅ := by ext z; simp [annSurfCarrier]
      rw [hEq]; exact isClosed_empty
    | cons t ts ih =>
      have hEq : annSurfCarrier (t :: ts) = annTriSet t ∪ annSurfCarrier ts := by
        ext z; simp [annSurfCarrier, List.mem_cons, or_and_right, exists_or]
      have hFin : ({t.1, t.2.1, t.2.2} : Set R3).Finite :=
        ((Set.finite_singleton t.2.2).insert t.2.1).insert t.1
      have hComp_t : IsCompact (annTriSet t) := by
        unfold annTriSet
        exact Set.Finite.isCompact_convexHull (𝕜 := ℝ) hFin
      rw [hEq]
      exact hComp_t.isClosed.union ih

  have hClosedCapList : ∀ L : List (Fin 4 × Fin M × Set R3 × List R3),
      (∀ c ∈ L, IsCompact c.2.2.1) → IsClosed (⋃ c ∈ L, c.2.2.1) := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons c cs ih =>
      intro hComp
      have hEq : (⋃ x ∈ c :: cs, x.2.2.1) = c.2.2.1 ∪ ⋃ x ∈ cs, x.2.2.1 := by
        ext y; simp [List.mem_cons, or_and_right, exists_or]
      rw [hEq]
      exact (hComp c List.mem_cons_self).isClosed.union
        (ih (fun c' hc' => hComp c' (List.mem_cons_of_mem c hc')))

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

  have hPreconnChain2D : ∀ A : List (ℝ × ℝ), IsPreconnected (polyChainSet2D A) := by
    intro A
    let segAt : Fin (A.length - 1) → Set (ℝ × ℝ) := fun i =>
      segment ℝ (A[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
        (A[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))
    have hPref : ∀ k : ℕ, k ≤ A.length - 1 →
        IsPreconnected (⋃ (i : Fin (A.length - 1)) (_ : i.val < k), segAt i) := by
      intro k
      induction k with
      | zero =>
        intro _
        have hEq : (⋃ (i : Fin (A.length - 1)) (_ : i.val < 0), segAt i) = ∅ := by
          ext q; simp
        rw [hEq]; exact isPreconnected_empty
      | succ k ih =>
        intro hk1
        by_cases hk0 : k = 0
        · subst hk0
          let i₀ : Fin (A.length - 1) := ⟨0, by omega⟩
          have hEq : (⋃ (i : Fin (A.length - 1)) (_ : i.val < 1), segAt i) = segAt i₀ := by
            ext q; simp only [Set.mem_iUnion]
            constructor
            · rintro ⟨i, hi, hq⟩
              have hi_eq : i = i₀ := Fin.ext (by dsimp [i₀]; omega)
              rwa [hi_eq] at hq
            · intro hq; exact ⟨i₀, by simp [i₀], hq⟩
          rw [hEq]; exact (convex_segment _ _).isPreconnected
        · let i_k : Fin (A.length - 1) := ⟨k, by omega⟩
          let i_prev : Fin (A.length - 1) := ⟨k - 1, by omega⟩
          have hEq : (⋃ (i : Fin (A.length - 1)) (_ : i.val < k + 1), segAt i) =
              (⋃ (i : Fin (A.length - 1)) (_ : i.val < k), segAt i) ∪ segAt i_k := by
            ext q; simp only [Set.mem_iUnion, Set.mem_union]
            constructor
            · rintro ⟨i, hi, hq⟩
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
              · exact Or.inl ⟨i, hlt, hq⟩
              · right; have hi_eq : i = i_k := Fin.ext heq; rwa [hi_eq] at hq
            · rintro (⟨i, hi, hq⟩ | hq)
              · exact ⟨i, Nat.lt_succ_of_lt hi, hq⟩
              · exact ⟨i_k, Nat.lt_succ_self k, hq⟩
          rw [hEq]
          refine (ih (by omega)).union (A[k]'(by omega)) ?_ ?_ (convex_segment _ _).isPreconnected
          · rw [Set.mem_iUnion]; refine ⟨i_prev, Set.mem_iUnion.mpr ⟨by dsimp [i_prev]; omega, ?_⟩⟩
            dsimp only [segAt, i_prev]
            have hidx : k - 1 + 1 = k := by omega
            have hpt : A[k - 1 + 1]'(by omega) = A[k]'(by omega) := by congr 1
            rw [← hpt]
            exact right_mem_segment ℝ _ _
          · dsimp only [segAt, i_k]
            exact left_mem_segment ℝ _ _
    have hEqChain : polyChainSet2D A =
        ⋃ (i : Fin (A.length - 1)) (_ : i.val < A.length - 1), segAt i := by
      ext q
      simp [polyChainSet2D, segAt]
    rw [hEqChain]
    exact hPref (A.length - 1) le_rfl

  have hSub_core_dom : pbPrismCoreBox c_c ⊆ pbPrismDom c₁ := by
    rintro u ⟨hu0, hu1, hu2⟩
    exact ⟨le_trans hu0 (le_of_lt (lt_trans hcc_lt_cd hcd_lt_c1)), hu1, by linarith⟩

  have hSub_dom_ext : pbPrismDom c₁ ⊆ pbPrismExtDom c₁ δ_x := by
    rintro u ⟨hu0, hu1, hu2⟩
    exact ⟨by linarith, hu1, hu2⟩

  let lift2D : ℝ → ℝ × ℝ → R3 := fun t q => BraidClosure.mkR3 q.1 q.2 t
  have hCont_lift2D : ∀ t : ℝ, Continuous (lift2D t) := by
    intro t
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun j => ?_)
    fin_cases j <;> dsimp [lift2D, BraidClosure.mkR3]
    · exact continuous_fst
    · exact continuous_snd
    · exact continuous_const

  
  let ΔSetAt : (Fin (4 * M) → ℝ) → Fin (4 * M) → Set R3 := fun t_fn j =>
    let idx := perimNeckAt m j
    (fun q : ℝ × ℝ => Ψ idx.1 idx.2 (lift2D (t_fn j) q)) ''
      (Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1)

  have hΔSet_in_box : ∀ (t_fn : Fin (4 * M) → ℝ) (j : Fin (4 * M)),
      t_fn j ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) →
      ΔSetAt t_fn j ⊆ Box_of (perimNeckAt m j).1 (perimNeckAt m j).2 := by
    intro t_fn j htj
    rintro z ⟨⟨q₁, q₂⟩, ⟨hq₁, hq₂⟩, rfl⟩
    refine (hCharts (perimNeckAt m j).1 (perimNeckAt m j).2).2.2.2.2.1 ?_
    refine ⟨lift2D (t_fn j) (q₁, q₂), ?_, rfl⟩
    change |q₁| ≤ c₁ ∧ |q₂| ≤ 1 ∧ |t_fn j| ≤ 1
    exact ⟨abs_le.mpr hq₁, abs_le.mpr hq₂, abs_le.mpr ⟨by linarith [htj.1], by linarith [htj.2]⟩⟩

  have hLoop : ∀ q : ℕ, q ≤ 4 * M →
      ∃ (K_q : List AnnTri3)
        (t_fn : Fin (4 * M) → ℝ)
        (A_fn : Fin (4 * M) → List (ℝ × ℝ))
        (caps_q : List (Fin 4 × Fin M × Set R3 × List R3)),
        K_q ≠ [] ∧
        IsOrientedTriSurf2 K_q ∧
        IsPreconnected (annSurfCarrier K_q) ∧
        annNegTwoChi K_q = 0 ∧
        annBdryCarrier K_q =
          h_tilde '' {x : R3 | |x 0| = c₁ ∧ max (|x 1|) (|x 2|) = R_m} ∧
        annSurfCarrier K_q ⊆
          h_tilde '' {u : R3 | |u 0| ≤ c₁ ∧
            R_m - 9 / 1024 < max (|u 1|) (|u 2|) ∧ max (|u 1|) (|u 2|) < R_m + 9 / 1024} ∧
        {z : R3 | z ∈ annSurfCarrier K_q ∧ c_mid ≤ |h_tilde_inv z 0|} =
          h_tilde '' {x : R3 | c_mid ≤ |x 0| ∧ |x 0| ≤ c₁ ∧ max (|x 1|) (|x 2|) = R_m} ∧
        (∀ j : Fin (4 * M), q ≤ j.val →
          let idx := perimNeckAt m j
          annSurfCarrier K_q ∩ (Ψ idx.1 idx.2 '' pbPrismDom c₁) ⊆ annSurfCarrier K_big ∧
          {z : R3 | z ∈ annSurfCarrier K_q ∩ (Ψ idx.1 idx.2 '' pbPrismDom c₁) ∧
              c_c ≤ |(Ψ_inv idx.1 idx.2 z) 0|} =
            Ψ idx.1 idx.2 '' {u : R3 | c_c ≤ |u 0| ∧ |u 0| ≤ c₁ ∧ u 1 = 0 ∧ |u 2| ≤ 1}) ∧
        (∀ j : Fin (4 * M), j.val < q →
          let idx := perimNeckAt m j
          let A := A_fn j
          t_fn j ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) ∧
          pbSimplePolyArc2D A ∧
          (∀ h0 : 0 < A.length, A[0]'h0 = (-c₁, 0)) ∧
          (∀ hL : A.length - 1 < A.length, A[A.length - 1]'hL = (c₁, 0)) ∧
          (∀ p ∈ polyChainSet2D A, |p.1| ≤ c₁ ∧ |p.2| < 1 ∧ (c_c ≤ |p.1| → p.2 = 0)) ∧
          ({p ∈ polyChainSet2D A | c_c ≤ |p.1|} =
            {p : ℝ × ℝ | c_c ≤ |p.1| ∧ |p.1| ≤ c₁ ∧ p.2 = 0}) ∧
          annSurfCarrier K_q ∩ ΔSetAt t_fn j =
            (fun p : ℝ × ℝ => Ψ idx.1 idx.2 (lift2D (t_fn j) p)) '' polyChainSet2D A) ∧
        caps_q.Pairwise (fun c₁ c₂ => Disjoint c₁.2.2.1 c₂.2.2.1) ∧
        (∀ c ∈ caps_q,
          (∃ j : Fin (4 * M), j.val < q ∧ perimNeckAt m j = (c.1, c.2.1)) ∧
          c.2.2.1 ⊆ Ψ c.1 c.2.1 '' pbPrismCoreBox c_c ∧
          pbIsValidCapOn m (annSurfCarrier K_q) (annSurfCarrier K_big)
            (⋃ (j : Fin (4 * M)) (_ : j.val < q), ΔSetAt t_fn j) c) ∧
        (annSurfCarrier K_q \ ⋃ c ∈ caps_q, (c.2.2.1 \ polyChain3D c.2.2.2)) ⊆
          annSurfCarrier K_big := by
    intro q
    induction q with
    | zero =>
      intro _
      obtain ⟨hKb_ne, hKb_ori, hKb_conn, hKb_chi, hKb_sub, _, hKb_col, hKb_bdry⟩ := hK_big
      refine ⟨K_big, fun _ => 0, fun _ => [], [],
        hKb_ne, hKb_ori, hKb_conn, hKb_chi, ?_, ?_, ?_, ?_, ?_,
        List.Pairwise.nil, ?_, ?_⟩
      · simpa [sub_zero] using hKb_bdry
      · refine Set.Subset.trans hKb_sub (Set.image_mono ?_)
        rintro u ⟨hu0, hlo, hhi⟩
        simp only [sub_zero] at hlo hhi
        exact ⟨hu0, by linarith, by linarith⟩
      · ext z
        simp only [Set.mem_setOf_eq, Set.mem_image]
        constructor
        · rintro ⟨hz, hge⟩
          have hz_ca : z ∈ {w : R3 | w ∈ annSurfCarrier K_big ∧ c_a ≤ |h_tilde_inv w 0|} :=
            ⟨hz, le_trans (le_of_lt (lt_trans hca_lt_cc (lt_of_le_of_lt hcflat_ge hcflat_lt_cmid))) hge⟩
          rw [hKb_col] at hz_ca
          rcases hz_ca with ⟨x, ⟨_, hx1, hmax⟩, rfl⟩
          rw [hLeft_ht] at hge
          simp only [sub_zero] at hmax
          exact ⟨x, ⟨hge, hx1, hmax⟩, rfl⟩
        · rintro ⟨x, ⟨hge, hx1, hmax⟩, rfl⟩
          have hx_ca : c_a ≤ |x 0| :=
            le_trans (le_of_lt (lt_trans hca_lt_cc (lt_of_le_of_lt hcflat_ge hcflat_lt_cmid))) hge
          have hz_ca : h_tilde x ∈ {w : R3 | w ∈ annSurfCarrier K_big ∧ c_a ≤ |h_tilde_inv w 0|} := by
            rw [hKb_col]
            exact ⟨x, ⟨hx_ca, hx1, by simpa [sub_zero] using hmax⟩, rfl⟩
          rw [hLeft_ht]
          exact ⟨hz_ca.1, hge⟩
      · intro j _ idx
        have hCh := hCharts idx.1 idx.2
        refine ⟨Set.inter_subset_left, ?_⟩
        ext z
        simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_image]
        constructor
        · rintro ⟨⟨hz_Kb, u, hu_dom, rfl⟩, hge_cc⟩
          have hu_inv : Ψ_inv idx.1 idx.2 (Ψ idx.1 idx.2 u) = u :=
            hCh.2.2.1.2.2.2.2.1 u (hSub_dom_ext hu_dom)
          rw [hu_inv] at hge_cc
          obtain ⟨hu0_eq, hmax_iff⟩ := hCh.2.2.2.2.2.2.2.1 u hu_dom hge_cc
          have hz_ca : Ψ idx.1 idx.2 u ∈
              {w : R3 | w ∈ annSurfCarrier K_big ∧ c_a ≤ |h_tilde_inv w 0|} := by
            refine ⟨hz_Kb, ?_⟩
            rw [hu0_eq]; exact le_trans (le_of_lt hca_lt_cc) hge_cc
          rw [hKb_col] at hz_ca
          rcases hz_ca with ⟨x, ⟨_, _, hmax⟩, hEq⟩
          simp only [sub_zero] at hmax
          have hinv_eq : h_tilde_inv (Ψ idx.1 idx.2 u) = x := by rw [← hEq, hLeft_ht]
          have hu1_0 : u 1 = 0 := hmax_iff.mp (by rwa [hinv_eq])
          exact ⟨u, ⟨hge_cc, hu_dom.1, hu1_0, hu_dom.2.2⟩, rfl⟩
        · rintro ⟨u, ⟨hge_cc, hu0_le, hu1_0, hu2_le⟩, rfl⟩
          have hu_dom : u ∈ pbPrismDom c₁ := ⟨hu0_le, by rw [hu1_0]; norm_num, hu2_le⟩
          have hu_inv : Ψ_inv idx.1 idx.2 (Ψ idx.1 idx.2 u) = u :=
            hCh.2.2.1.2.2.2.2.1 u (hSub_dom_ext hu_dom)
          obtain ⟨hu0_eq, hmax_iff⟩ := hCh.2.2.2.2.2.2.2.1 u hu_dom hge_cc
          have hSub_box := hCh.2.2.2.2.1 ⟨u, hu_dom, rfl⟩
          rcases hSub_box with ⟨v, _, hv_eq⟩
          have hv_inv : h_tilde_inv (Ψ idx.1 idx.2 u) = v := by rw [← hv_eq, hLeft_ht]
          have hmax_v : max (|v 1 - 0|) (|v 2 - 0|) = R_m := by
            simp only [sub_zero]; rw [← hv_inv]; exact hmax_iff.mpr hu1_0
          have hv0_eq : v 0 = u 0 := by rw [← hv_inv, hu0_eq]
          have hz_ca : Ψ idx.1 idx.2 u ∈
              {w : R3 | w ∈ annSurfCarrier K_big ∧ c_a ≤ |h_tilde_inv w 0|} := by
            rw [hKb_col]
            refine ⟨v, ⟨?_, ?_, hmax_v⟩, hv_eq⟩
            · rw [hv0_eq]; exact le_trans (le_of_lt hca_lt_cc) hge_cc
            · rw [hv0_eq]; exact hu0_le
          exact ⟨⟨hz_ca.1, u, hu_dom, rfl⟩, by rwa [hu_inv]⟩
      · intro j hj; omega
      · intro c hc; cases hc
      · intro z hz; exact hz.1
    | succ q ih =>
      intro hq1
      obtain ⟨K_q, t_fn, A_fn, caps_q,
          hKq_ne, hKq_ori, hKq_conn, hKq_chi, hKq_bdry, hKq_sub, hKq_deep,
          hUnvis, hVis, hPW_caps, hCaps_valid, hCaps_out⟩ := ih (by omega)
      let q_fin : Fin (4 * M) := ⟨q, by omega⟩
      let idx_q := perimNeckAt m q_fin
      obtain ⟨hSub_Kq_big, hPrismCol_q⟩ := hUnvis q_fin le_rfl
      have hSub_loc_q :
          annSurfCarrier K_q ∩ (Ψ idx_q.1 idx_q.2 '' pbPrismDom c₁) ⊆
            h_tilde '' {u : R3 | |u 0| ≤ c₁ ∧
              R_m - 1 / 256 < max (|u 1|) (|u 2|) ∧ max (|u 1|) (|u 2|) < R_m + 1 / 256} := by
        refine Set.Subset.trans hSub_Kq_big (Set.Subset.trans hK_big.2.2.2.2.1 (Set.image_mono ?_))
        rintro u ⟨hu0, hlo, hhi⟩
        simpa [sub_zero] using And.intro hu0 (And.intro hlo hhi)
      obtain ⟨t_q, K_next, A_q, F_disc, new_caps,
          ht_q, hKn_ne, hKn_ori, hKn_conn, hKn_chi, hKn_bdry_eq, hKn_sub, hKn_deep,
          hClosed_F, hDisj_Kn_F, hExc_cov,
          hArc_simple, hArc_0, hArc_L, hArc_in, hArc_col, hKn_inter_Δ,
          hNew_caps, hNew_disj, hKn_out_new⟩ :=
        single_prism_blister_cleaning_step
          _hTK _hCut _hGenus w_ray_engine_and_triangle
          inj_affine_map_preserves_tri_surf_and_chi.2 hCapChi
          m idx_q h_tilde h_tilde_inv (Ψ idx_q.1 idx_q.2) (Ψ_inv idx_q.1 idx_q.2)
          c₁ δ_x R_m c_c c_d c_flat c_mid (skFn idx_q.2) (ε_n idx_q.1 idx_q.2) K_q
          hCont_ht hCont_inv hLeft_ht
          hcc_pos hcflat_ge hcflat_lt_cmid hcmid_lt_cd hcd_lt_c1 hδ_pos hRm_ge4
          (hSk_bounds idx_q.2).1 (hSk_bounds idx_q.2).2 (hNeck idx_q.1 idx_q.2).1
          (hCharts idx_q.1 idx_q.2)
          hKq_ne hKq_ori hKq_conn hKq_chi hKq_bdry hKq_sub hSub_loc_q hPrismCol_q hKq_deep

      let t_fn' : Fin (4 * M) → ℝ := fun j => if j.val = q then t_q else t_fn j
      let A_fn' : Fin (4 * M) → List (ℝ × ℝ) := fun j => if j.val = q then A_q else A_fn j
      let kept_caps := caps_q.filter (fun c =>
        @decide ((c.2.2.1 ∩ annSurfCarrier K_next).Nonempty) (Classical.propDecidable _))
      let caps_next := kept_caps ++ new_caps

      have hΔSet_eq_lt : ∀ j : Fin (4 * M), j.val < q → ΔSetAt t_fn' j = ΔSetAt t_fn j := by
        intro j hj
        have hne : j.val ≠ q := by omega
        dsimp only [ΔSetAt, t_fn']
        rw [if_neg hne]

      have hΔSet_eq_q : ΔSetAt t_fn' q_fin =
          (fun p : ℝ × ℝ => Ψ idx_q.1 idx_q.2 (BraidClosure.mkR3 p.1 p.2 t_q)) ''
            (Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1) := by
        dsimp only [ΔSetAt, t_fn', q_fin, idx_q, lift2D]
        rw [if_pos rfl]

      have hUnionΔ_split :
          (⋃ (j : Fin (4 * M)) (_ : j.val < q + 1), ΔSetAt t_fn' j) =
            (⋃ (j : Fin (4 * M)) (_ : j.val < q), ΔSetAt t_fn j) ∪ ΔSetAt t_fn' q_fin := by
        ext z
        simp only [Set.mem_iUnion, Set.mem_union]
        constructor
        · rintro ⟨j, hj, hz⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
          · rw [hΔSet_eq_lt j hlt] at hz
            exact Or.inl ⟨j, hlt, hz⟩
          · right
            have hj_eq : j = q_fin := Fin.ext heq
            rwa [hj_eq] at hz
        · rintro (⟨j, hj, hz⟩ | hz)
          · refine ⟨j, Nat.lt_succ_of_lt hj, ?_⟩
            rwa [hΔSet_eq_lt j hj]
          · exact ⟨q_fin, Nat.lt_succ_self q, hz⟩

      have hCore_q_in_box : Ψ idx_q.1 idx_q.2 '' pbPrismCoreBox c_c ⊆ Box_of idx_q.1 idx_q.2 :=
        Set.Subset.trans (Set.image_mono hSub_core_dom) (hCharts idx_q.1 idx_q.2).2.2.2.2.1

      have hNew_in_box : ∀ c ∈ new_caps, c.2.2.1 ⊆ Box_of idx_q.1 idx_q.2 := by
        intro c hc
        exact Set.Subset.trans (hNew_caps c hc).2.2.1 hCore_q_in_box

      have hPt_in_Kn_col : ∀ (idx : Fin 4 × Fin M) (u₀ u₂ : ℝ),
          |u₀| = c₁ → |u₂| ≤ 1 →
          Ψ idx.1 idx.2 (BraidClosure.mkR3 u₀ 0 u₂) ∈ annSurfCarrier K_next := by
        intro idx u₀ u₂ hu₀ hu₂
        have hCh := hCharts idx.1 idx.2
        let u : R3 := BraidClosure.mkR3 u₀ 0 u₂
        have hu_dom : u ∈ pbPrismDom c₁ := ⟨by change |u₀| ≤ c₁; linarith, by change |(0 : ℝ)| ≤ 1; norm_num, hu₂⟩
        have hu_cc : c_c ≤ |u 0| := by change c_c ≤ |u₀|; linarith
        obtain ⟨hu0_eq, hmax_iff⟩ := hCh.2.2.2.2.2.2.2.1 u hu_dom hu_cc
        rcases hCh.2.2.2.2.1 ⟨u, hu_dom, rfl⟩ with ⟨v, _, hv_eq⟩
        have hv_inv : h_tilde_inv (Ψ idx.1 idx.2 u) = v := by rw [← hv_eq, hLeft_ht]
        have hv0 : |v 0| = c₁ := by rw [← hv_inv, hu0_eq]; exact hu₀
        have hv_max : max (|v 1|) (|v 2|) = R_m := by rw [← hv_inv]; exact hmax_iff.mpr rfl
        have hmem : Ψ idx.1 idx.2 u ∈
            {z : R3 | z ∈ annSurfCarrier K_next ∧ c_mid ≤ |h_tilde_inv z 0|} := by
          rw [hKn_deep]
          exact ⟨v, ⟨by linarith, by linarith, hv_max⟩, hv_eq⟩
        exact hmem.1

      refine ⟨K_next, t_fn', A_fn', caps_next,
        hKn_ne, hKn_ori, hKn_conn, hKn_chi, hKn_bdry_eq.trans hKq_bdry, hKn_sub, hKn_deep,
        ?_, ?_, ?_, ?_, ?_⟩
      · 
        intro j hj idx_j
        have hj_ne_q : j ≠ q_fin := fun h => by have := congrArg Fin.val h; dsimp [q_fin] at this; omega
        have hidx_ne : idx_j ≠ idx_q := fun h => hj_ne_q (hInj_perim h)
        have hDisj_jq : Disjoint (Box_of idx_j.1 idx_j.2) (Box_of idx_q.1 idx_q.2) :=
          hNeckBoxes_disj idx_j idx_q hidx_ne
        obtain ⟨hSub_j_prev, hCol_j_prev⟩ := hUnvis j (by omega)
        have hDom_j_in_box : Ψ idx_j.1 idx_j.2 '' pbPrismDom c₁ ⊆ Box_of idx_j.1 idx_j.2 :=
          (hCharts idx_j.1 idx_j.2).2.2.2.2.1
        have hSub_Kn_Kq_j :
            annSurfCarrier K_next ∩ (Ψ idx_j.1 idx_j.2 '' pbPrismDom c₁) ⊆
              annSurfCarrier K_q ∩ (Ψ idx_j.1 idx_j.2 '' pbPrismDom c₁) := by
          rintro z ⟨hz_Kn, hz_dom⟩
          refine ⟨hKn_out_new ⟨hz_Kn, ?_⟩, hz_dom⟩
          rw [Set.mem_iUnion₂]
          rintro ⟨c, hc, hzc⟩
          exact Set.disjoint_left.mp hDisj_jq (hDom_j_in_box hz_dom) (hNew_in_box c hc hzc.1)
        refine ⟨Set.Subset.trans hSub_Kn_Kq_j hSub_j_prev, ?_⟩
        apply Set.Subset.antisymm
        · intro z hz
          rw [← hCol_j_prev]
          exact ⟨hSub_Kn_Kq_j hz.1, hz.2⟩
        · rintro _ ⟨u, ⟨hge_cc, hu0_le, hu1_0, hu2_le⟩, rfl⟩
          have hu_dom : u ∈ pbPrismDom c₁ := ⟨hu0_le, by rw [hu1_0]; norm_num, hu2_le⟩
          have hu_inv : Ψ_inv idx_j.1 idx_j.2 (Ψ idx_j.1 idx_j.2 u) = u :=
            (hCharts idx_j.1 idx_j.2).2.2.1.2.2.2.2.1 u (hSub_dom_ext hu_dom)
          refine ⟨⟨?_, u, hu_dom, rfl⟩, by rwa [hu_inv]⟩
          have hCont_Ψj : ContinuousOn (Ψ idx_j.1 idx_j.2) (pbPrismDom c₁) :=
            (hCharts idx_j.1 idx_j.2).2.2.1.1.1.mono hSub_dom_ext
          rcases le_abs.mp hge_cc with hu0_pos | hu0_neg
          · let R_pos : Set R3 :=
              {w : R3 | c_c ≤ w 0 ∧ w 0 ≤ c₁ ∧ 0 ≤ w 1 ∧ w 1 ≤ 0 ∧ -1 ≤ w 2 ∧ w 2 ≤ 1}
            have hSub_R_dom : R_pos ⊆ pbPrismDom c₁ := by
              rintro w ⟨hw0a, hw0b, hw1a, hw1b, hw2a, hw2b⟩
              exact ⟨abs_le.mpr ⟨by linarith, hw0b⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
                abs_le.mpr ⟨hw2a, hw2b⟩⟩
            have hPre_R : IsPreconnected (Ψ idx_j.1 idx_j.2 '' R_pos) :=
              ((hBoxConv c_c c₁ 0 0 (-1) 1).isPreconnected).image _ (hCont_Ψj.mono hSub_R_dom)
            have hSub_R_Kq : Ψ idx_j.1 idx_j.2 '' R_pos ⊆ annSurfCarrier K_q := by
              rintro z ⟨w, ⟨hw0a, hw0b, hw1a, hw1b, hw2a, hw2b⟩, rfl⟩
              have hw_mem : Ψ idx_j.1 idx_j.2 w ∈
                  Ψ idx_j.1 idx_j.2 '' {v : R3 | c_c ≤ |v 0| ∧ |v 0| ≤ c₁ ∧ v 1 = 0 ∧ |v 2| ≤ 1} :=
                ⟨w, ⟨by linarith [le_abs_self (w 0)], abs_le.mpr ⟨by linarith, hw0b⟩,
                  le_antisymm hw1b hw1a, abs_le.mpr ⟨hw2a, hw2b⟩⟩, rfl⟩
              rw [← hCol_j_prev] at hw_mem
              exact hw_mem.1.1
            have hSub_R_union : Ψ idx_j.1 idx_j.2 '' R_pos ⊆ annSurfCarrier K_next ∪ F_disc := by
              intro z hz
              refine hExc_cov ⟨hSub_R_Kq hz, fun hz_core => ?_⟩
              exact Set.disjoint_left.mp hDisj_jq
                (hDom_j_in_box (Set.image_mono hSub_R_dom hz)) (hCore_q_in_box hz_core)
            have hTop_mem : Ψ idx_j.1 idx_j.2 (BraidClosure.mkR3 c₁ 0 0) ∈
                (Ψ idx_j.1 idx_j.2 '' R_pos) ∩ annSurfCarrier K_next := by
              refine ⟨⟨BraidClosure.mkR3 c₁ 0 0, ?_, rfl⟩,
                hPt_in_Kn_col idx_j c₁ 0 (abs_of_pos hc₁_pos) (by norm_num)⟩
              exact ⟨by change c_c ≤ c₁; linarith, le_rfl, le_rfl, le_rfl,
                by change (-1 : ℝ) ≤ 0; norm_num, by change (0 : ℝ) ≤ 1; norm_num⟩
            refine hClosedDichot hPre_R (hClosedCarrier K_next) hClosed_F hDisj_Kn_F
              hSub_R_union ⟨_, hTop_mem⟩ ⟨u, ?_, rfl⟩
            rcases abs_le.mp hu2_le with ⟨hu2a, hu2b⟩
            exact ⟨hu0_pos, (abs_le.mp hu0_le).2, by linarith, by linarith, hu2a, hu2b⟩
          · let R_neg : Set R3 :=
              {w : R3 | -c₁ ≤ w 0 ∧ w 0 ≤ -c_c ∧ 0 ≤ w 1 ∧ w 1 ≤ 0 ∧ -1 ≤ w 2 ∧ w 2 ≤ 1}
            have hSub_R_dom : R_neg ⊆ pbPrismDom c₁ := by
              rintro w ⟨hw0a, hw0b, hw1a, hw1b, hw2a, hw2b⟩
              exact ⟨abs_le.mpr ⟨hw0a, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
                abs_le.mpr ⟨hw2a, hw2b⟩⟩
            have hPre_R : IsPreconnected (Ψ idx_j.1 idx_j.2 '' R_neg) :=
              ((hBoxConv (-c₁) (-c_c) 0 0 (-1) 1).isPreconnected).image _ (hCont_Ψj.mono hSub_R_dom)
            have hSub_R_Kq : Ψ idx_j.1 idx_j.2 '' R_neg ⊆ annSurfCarrier K_q := by
              rintro z ⟨w, ⟨hw0a, hw0b, hw1a, hw1b, hw2a, hw2b⟩, rfl⟩
              have hw_mem : Ψ idx_j.1 idx_j.2 w ∈
                  Ψ idx_j.1 idx_j.2 '' {v : R3 | c_c ≤ |v 0| ∧ |v 0| ≤ c₁ ∧ v 1 = 0 ∧ |v 2| ≤ 1} :=
                ⟨w, ⟨by linarith [neg_le_abs (w 0)], abs_le.mpr ⟨hw0a, by linarith⟩,
                  le_antisymm hw1b hw1a, abs_le.mpr ⟨hw2a, hw2b⟩⟩, rfl⟩
              rw [← hCol_j_prev] at hw_mem
              exact hw_mem.1.1
            have hSub_R_union : Ψ idx_j.1 idx_j.2 '' R_neg ⊆ annSurfCarrier K_next ∪ F_disc := by
              intro z hz
              refine hExc_cov ⟨hSub_R_Kq hz, fun hz_core => ?_⟩
              exact Set.disjoint_left.mp hDisj_jq
                (hDom_j_in_box (Set.image_mono hSub_R_dom hz)) (hCore_q_in_box hz_core)
            have hBot_mem : Ψ idx_j.1 idx_j.2 (BraidClosure.mkR3 (-c₁) 0 0) ∈
                (Ψ idx_j.1 idx_j.2 '' R_neg) ∩ annSurfCarrier K_next := by
              refine ⟨⟨BraidClosure.mkR3 (-c₁) 0 0, ?_, rfl⟩,
                hPt_in_Kn_col idx_j (-c₁) 0 (by rw [abs_neg, abs_of_pos hc₁_pos]) (by norm_num)⟩
              exact ⟨le_rfl, by change -c₁ ≤ -c_c; linarith, le_rfl, le_rfl,
                by change (-1 : ℝ) ≤ 0; norm_num, by change (0 : ℝ) ≤ 1; norm_num⟩
            refine hClosedDichot hPre_R (hClosedCarrier K_next) hClosed_F hDisj_Kn_F
              hSub_R_union ⟨_, hBot_mem⟩ ⟨u, ?_, rfl⟩
            rcases abs_le.mp hu2_le with ⟨hu2a, hu2b⟩
            exact ⟨(abs_le.mp hu0_le).1, by linarith, by linarith, by linarith, hu2a, hu2b⟩
      · 
        intro j hj idx_j
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
        · have hj_ne : j.val ≠ q := by omega
          have hj_fin_ne : j ≠ q_fin := fun h => hj_ne (congrArg Fin.val h)
          have hidx_ne : idx_j ≠ idx_q := fun h => hj_fin_ne (hInj_perim h)
          have hDisj_jq : Disjoint (Box_of idx_j.1 idx_j.2) (Box_of idx_q.1 idx_q.2) :=
            hNeckBoxes_disj idx_j idx_q hidx_ne
          obtain ⟨ht_j, hSimp_j, h0_j, hL_j, hIn_j, hCol_j, hInter_j⟩ := hVis j hlt
          have ht'_eq : t_fn' j = t_fn j := if_neg hj_ne
          have hA'_eq : A_fn' j = A_fn j := if_neg hj_ne
          dsimp only
          rw [ht'_eq, hA'_eq, hΔSet_eq_lt j hlt]
          refine ⟨ht_j, hSimp_j, h0_j, hL_j, hIn_j, hCol_j, ?_⟩
          have hΔj_box : ΔSetAt t_fn j ⊆ Box_of idx_j.1 idx_j.2 := hΔSet_in_box t_fn j ht_j
          apply Set.Subset.antisymm
          · rintro z ⟨hz_Kn, hz_Δ⟩
            rw [← hInter_j]
            refine ⟨hKn_out_new ⟨hz_Kn, ?_⟩, hz_Δ⟩
            rw [Set.mem_iUnion₂]
            rintro ⟨c, hc, hzc⟩
            exact Set.disjoint_left.mp hDisj_jq (hΔj_box hz_Δ) (hNew_in_box c hc hzc.1)
          · let φ_j : ℝ × ℝ → R3 := fun p => Ψ idx_j.1 idx_j.2 (lift2D (t_fn j) p)
            have hChain_sub_sq : polyChainSet2D (A_fn j) ⊆ Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1 := by
              intro p hp
              obtain ⟨hp1, hp2, _⟩ := hIn_j p hp
              exact ⟨abs_le.mp hp1, abs_le.mp (le_of_lt hp2)⟩
            have hSub_Γ_Δ : φ_j '' polyChainSet2D (A_fn j) ⊆ ΔSetAt t_fn j :=
              Set.image_mono hChain_sub_sq
            have hSub_Γ_Kq : φ_j '' polyChainSet2D (A_fn j) ⊆ annSurfCarrier K_q := by
              intro z hz; rw [← hInter_j] at hz; exact hz.1
            have hCont_φj : ContinuousOn φ_j (polyChainSet2D (A_fn j)) := by
              refine ((hCharts idx_j.1 idx_j.2).2.2.1.1.1.comp (hCont_lift2D (t_fn j)).continuousOn ?_)
              intro p hp
              obtain ⟨hp1, hp2⟩ := hChain_sub_sq hp
              apply hSub_dom_ext
              change |p.1| ≤ c₁ ∧ |p.2| ≤ 1 ∧ |t_fn j| ≤ 1
              exact ⟨abs_le.mpr hp1, abs_le.mpr hp2,
                abs_le.mpr ⟨by linarith [ht_j.1], by linarith [ht_j.2]⟩⟩
            have hPre_Γ : IsPreconnected (φ_j '' polyChainSet2D (A_fn j)) :=
              (hPreconnChain2D (A_fn j)).image φ_j hCont_φj
            have hSub_Γ_union : φ_j '' polyChainSet2D (A_fn j) ⊆ annSurfCarrier K_next ∪ F_disc := by
              intro z hz
              refine hExc_cov ⟨hSub_Γ_Kq hz, fun hz_core => ?_⟩
              exact Set.disjoint_left.mp hDisj_jq (hΔj_box (hSub_Γ_Δ hz)) (hCore_q_in_box hz_core)
            have hEnd_in_chain : ((-c₁, (0 : ℝ)) : ℝ × ℝ) ∈ polyChainSet2D (A_fn j) := by
              have hmem : ((-c₁, (0 : ℝ)) : ℝ × ℝ) ∈
                  {p ∈ polyChainSet2D (A_fn j) | c_c ≤ |p.1|} := by
                rw [hCol_j]
                exact ⟨by dsimp; rw [abs_neg, abs_of_pos hc₁_pos]; linarith,
                  by dsimp; rw [abs_neg, abs_of_pos hc₁_pos], rfl⟩
              exact hmem.1
            have hNe_Γ : ((φ_j '' polyChainSet2D (A_fn j)) ∩ annSurfCarrier K_next).Nonempty :=
              ⟨φ_j (-c₁, 0), ⟨(-c₁, 0), hEnd_in_chain, rfl⟩,
                hPt_in_Kn_col idx_j (-c₁) (t_fn j)
                  (by rw [abs_neg, abs_of_pos hc₁_pos])
                  (abs_le.mpr ⟨by linarith [ht_j.1], by linarith [ht_j.2]⟩)⟩
            have hSub_Γ_Kn : φ_j '' polyChainSet2D (A_fn j) ⊆ annSurfCarrier K_next :=
              hClosedDichot hPre_Γ (hClosedCarrier K_next) hClosed_F hDisj_Kn_F hSub_Γ_union hNe_Γ
            intro z hz
            exact ⟨hSub_Γ_Kn hz, hSub_Γ_Δ hz⟩
        · have hj_eq_q : j = q_fin := Fin.ext heq
          subst hj_eq_q
          have ht'_eq : t_fn' q_fin = t_q := if_pos rfl
          have hA'_eq : A_fn' q_fin = A_q := if_pos rfl
          dsimp only
          rw [ht'_eq, hA'_eq, hΔSet_eq_q]
          exact ⟨ht_q, hArc_simple, hArc_0, hArc_L, hArc_in, hArc_col, hKn_inter_Δ⟩
      · 
        rw [List.pairwise_append]
        refine ⟨hPW_caps.filter _, List.pairwise_iff_getElem.mpr ?_, ?_⟩
        · intro a b ha hb hab
          exact hNew_disj ⟨a, ha⟩ ⟨b, hb⟩ (Fin.ne_of_lt hab)
        · intro c₁ hc₁ c₂ hc₂
          obtain ⟨⟨j₁, hj₁_lt, hp₁⟩, hc₁_sub, _⟩ := hCaps_valid c₁ (List.mem_filter.mp hc₁).1
          have hj₁_ne : j₁ ≠ q_fin := fun h => by have := congrArg Fin.val h; dsimp [q_fin] at this; omega
          have hidx_ne : (c₁.1, c₁.2.1) ≠ idx_q := by
            rw [← hp₁]; exact fun h => hj₁_ne (hInj_perim h)
          have hc₁_box : c₁.2.2.1 ⊆ Box_of c₁.1 c₁.2.1 :=
            Set.Subset.trans hc₁_sub
              (Set.Subset.trans (Set.image_mono hSub_core_dom) (hCharts c₁.1 c₁.2.1).2.2.2.2.1)
          exact (hNeckBoxes_disj (c₁.1, c₁.2.1) idx_q hidx_ne).mono hc₁_box (hNew_in_box c₂ hc₂)
      · 
        intro c hc
        rw [hUnionΔ_split]
        rcases List.mem_append.mp hc with hc_kept | hc_new
        · obtain ⟨hc_old, hc_dec⟩ := List.mem_filter.mp hc_kept
          have hc_ne : (c.2.2.1 ∩ annSurfCarrier K_next).Nonempty :=
            (@decide_eq_true_iff _ (Classical.propDecidable _)).mp hc_dec
          obtain ⟨⟨j_c, hj_c_lt, hp_c⟩, hc_core,
              ⟨hL2, hComp_D, hPre_D, hRim_sub_D, hD_sub_Kq, hClosed_Kq_U, hDisj_D_Δ, hRim_big⟩⟩ :=
            hCaps_valid c hc_old
          have hj_ne : j_c ≠ q_fin := fun h => by have := congrArg Fin.val h; dsimp [q_fin] at this; omega
          have hidx_ne : (c.1, c.2.1) ≠ idx_q := by
            rw [← hp_c]; exact fun h => hj_ne (hInj_perim h)
          have hDisj_cq : Disjoint (Box_of c.1 c.2.1) (Box_of idx_q.1 idx_q.2) :=
            hNeckBoxes_disj (c.1, c.2.1) idx_q hidx_ne
          have hD_in_box : c.2.2.1 ⊆ Box_of c.1 c.2.1 :=
            Set.Subset.trans hc_core
              (Set.Subset.trans (Set.image_mono hSub_core_dom) (hCharts c.1 c.2.1).2.2.2.2.1)
          have hD_sub_union : c.2.2.1 ⊆ annSurfCarrier K_next ∪ F_disc := by
            intro y hy
            refine hExc_cov ⟨hD_sub_Kq hy, fun hy_q => ?_⟩
            exact Set.disjoint_left.mp hDisj_cq (hD_in_box hy) (hCore_q_in_box hy_q)
          have hD_sub_Kn : c.2.2.1 ⊆ annSurfCarrier K_next :=
            hClosedDichot hPre_D (hClosedCarrier K_next) hClosed_F hDisj_Kn_F hD_sub_union hc_ne
          have hClosed_Kn_U : IsClosed (annSurfCarrier K_next \ (c.2.2.1 \ polyChain3D c.2.2.2)) := by
            let U := c.2.2.1 \ polyChain3D c.2.2.2
            have hEqSet : annSurfCarrier K_next \ U =
                annSurfCarrier K_next ∩ ((annSurfCarrier K_q \ U) ∪ ⋃ c' ∈ new_caps, c'.2.2.1) := by
              ext y
              simp only [Set.mem_diff, Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion, exists_prop]
              constructor
              · rintro ⟨hy_Kn, hy_notU⟩
                refine ⟨hy_Kn, ?_⟩
                by_cases hInNew : ∃ c' ∈ new_caps, y ∈ c'.2.2.1
                · exact Or.inr hInNew
                · left
                  refine ⟨hKn_out_new ⟨hy_Kn, ?_⟩, hy_notU⟩
                  rw [Set.mem_iUnion₂]
                  rintro ⟨c', hc', hy_c'⟩
                  exact hInNew ⟨c', hc', hy_c'.1⟩
              · rintro ⟨hy_Kn, hy_Kq_U | ⟨c', hc', hy_c'⟩⟩
                · exact ⟨hy_Kn, hy_Kq_U.2⟩
                · refine ⟨hy_Kn, fun hy_U => ?_⟩
                  exact Set.disjoint_left.mp hDisj_cq (hD_in_box hy_U.1) (hNew_in_box c' hc' hy_c')
            rw [hEqSet]
            exact (hClosedCarrier K_next).inter
              (hClosed_Kq_U.union (hClosedCapList new_caps
                (fun c' hc' => (hNew_caps c' hc').2.2.2.2.1)))
          have hΔq_in_box : ΔSetAt t_fn' q_fin ⊆ Box_of idx_q.1 idx_q.2 := by
            refine hΔSet_in_box t_fn' q_fin ?_
            dsimp only [t_fn', q_fin]; rw [if_pos rfl]; exact ht_q
          have hDisj_D_Δq : Disjoint c.2.2.1 (ΔSetAt t_fn' q_fin) :=
            hDisj_cq.mono hD_in_box hΔq_in_box
          refine ⟨⟨j_c, Nat.lt_succ_of_lt hj_c_lt, hp_c⟩, hc_core,
            hL2, hComp_D, hPre_D, hRim_sub_D, hD_sub_Kn, hClosed_Kn_U,
            hDisj_D_Δ.sup_right hDisj_D_Δq, ?_⟩
          intro y hy
          exact ⟨(hRim_big hy).1, fun hy_u =>
            hy_u.elim (hRim_big hy).2 (Set.disjoint_left.mp hDisj_D_Δq (hRim_sub_D hy))⟩
        · obtain ⟨hc1, hc2, hc_core,
              ⟨hL2, hComp_D, hPre_D, hRim_sub_D, hD_sub_Kn, hClosed_Kn_U, hDisj_D_Δq, hRim_Kq⟩⟩ :=
            hNew_caps c hc_new
          have hDisj_D_oldΔ : Disjoint c.2.2.1 (⋃ (j : Fin (4 * M)) (_ : j.val < q), ΔSetAt t_fn j) := by
            rw [Set.disjoint_iUnion₂_right]
            intro j hj
            have hj_ne : j ≠ q_fin := fun h => by have := congrArg Fin.val h; dsimp [q_fin] at this; omega
            have hidx_ne : idx_q ≠ perimNeckAt m j := fun h => hj_ne (hInj_perim h.symm)
            exact (hNeckBoxes_disj idx_q (perimNeckAt m j) hidx_ne).mono
              (hNew_in_box c hc_new) (hΔSet_in_box t_fn j (hVis j hj).1)
          have hDisj_D_Δq' : Disjoint c.2.2.1 (ΔSetAt t_fn' q_fin) := by
            rwa [hΔSet_eq_q]
          refine ⟨⟨q_fin, Nat.lt_succ_self q, Prod.ext hc1.symm hc2.symm⟩,
            by rw [hc1, hc2]; exact hc_core,
            hL2, hComp_D, hPre_D, hRim_sub_D, hD_sub_Kn, hClosed_Kn_U,
            hDisj_D_oldΔ.sup_right hDisj_D_Δq', ?_⟩
          intro y hy
          have hy_Kq : y ∈ annSurfCarrier K_q := (hRim_Kq hy).1
          have hy_dom : y ∈ Ψ idx_q.1 idx_q.2 '' pbPrismDom c₁ :=
            Set.image_mono hSub_core_dom (hc_core (hRim_sub_D hy))
          have hy_big : y ∈ annSurfCarrier K_big := hSub_Kq_big ⟨hy_Kq, hy_dom⟩
          refine ⟨hy_big, fun hy_u => ?_⟩
          rcases hy_u with hy_old | hy_cur
          · exact Set.disjoint_left.mp hDisj_D_oldΔ (hRim_sub_D hy) hy_old
          · rw [hΔSet_eq_q] at hy_cur
            exact (hRim_Kq hy).2 hy_cur
      · 
        rintro y ⟨hy_Kn, hy_not_next⟩
        have hy_not_new : y ∉ ⋃ c ∈ new_caps, (c.2.2.1 \ polyChain3D c.2.2.2) := by
          rw [Set.mem_iUnion₂]
          rintro ⟨c, hc, hyc⟩
          exact hy_not_next (Set.mem_iUnion₂.mpr ⟨c, List.mem_append_right _ hc, hyc⟩)
        have hy_Kq : y ∈ annSurfCarrier K_q := hKn_out_new ⟨hy_Kn, hy_not_new⟩
        refine hCaps_out ⟨hy_Kq, ?_⟩
        rw [Set.mem_iUnion₂]
        rintro ⟨c, hc_old, hy_U⟩
        by_cases hNe : (c.2.2.1 ∩ annSurfCarrier K_next).Nonempty
        · have hc_kept : c ∈ kept_caps :=
            List.mem_filter.mpr ⟨hc_old, (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr hNe⟩
          exact hy_not_next (Set.mem_iUnion₂.mpr ⟨c, List.mem_append_left _ hc_kept, hy_U⟩)
        · exact hNe ⟨y, hy_U.1, hy_Kn⟩

  
  obtain ⟨K_clean₀, t_fn, A_fn, caps_end,
      hKc0_ne, hKc0_ori, hKc0_conn, hKc0_chi, hKc0_bdry, hKc0_sub, hKc0_deep,
      _, hVis_all, hPW_end, hCaps_end, hOut_end⟩ :=
    hLoop (4 * M) le_rfl

  let t_cut : Fin 4 → Fin M → ℝ := fun s k => t_fn (perimNeckInv (s, k))
  let A_arcs : Fin 4 → Fin M → List (ℝ × ℝ) := fun s k => A_fn (perimNeckInv (s, k))
  let Δ_map : Fin 4 → Fin M → ℝ × ℝ → R3 := fun s k q =>
    Ψ s k (BraidClosure.mkR3 q.1 q.2 (t_cut s k))

  have hΔ_props : ∀ (side : Fin 4) (k : Fin M),
      t_cut side k ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) ∧
      ContinuousOn (Δ_map side k) (Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1) ∧
      (let s_k : ℝ := -R_m + ((k.val + 1 : ℕ) : ℝ) / 16
       let p := neckCenter R_m side s_k
       Δ_map side k '' (Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1) ⊆
         h_tilde '' {u : R3 | |u 0| ≤ c₁ ∧ |u 1 - p.1| < 9 / 1024 ∧ |u 2 - p.2| < 9 / 1024} ∧
       (∀ w ∈ Set.Icc (-1 : ℝ) 1,
         (h_tilde_inv (Δ_map side k (c₁, w))) 0 = c₁ ∧
         (h_tilde_inv (Δ_map side k (-c₁, w))) 0 = -c₁) ∧
       (∀ x₀ ∈ Set.Icc (-c₁) c₁,
         max (|(h_tilde_inv (Δ_map side k (x₀, -1))) 1|)
             (|(h_tilde_inv (Δ_map side k (x₀, -1))) 2|) < R_m - 3 / 512 ∧
         R_m + 3 / 512 <
           max (|(h_tilde_inv (Δ_map side k (x₀, 1))) 1|)
               (|(h_tilde_inv (Δ_map side k (x₀, 1))) 2|))) := by
    intro side k
    let i := perimNeckInv (side, k)
    have ht_sk : t_cut side k ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) := (hVis_all i i.isLt).1
    have ht_Icc : t_cut side k ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by linarith [ht_sk.1], by linarith [ht_sk.2]⟩
    have hCh := hCharts side k
    have hMaps_dom : Set.MapsTo (lift2D (t_cut side k))
        (Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1) (pbPrismDom c₁) :=
      fun q ⟨hq1, hq2⟩ => ⟨abs_le.mpr hq1, abs_le.mpr hq2, abs_le.mpr ht_Icc⟩
    refine ⟨ht_sk, ?_, ?_, ?_, ?_⟩
    · exact hCh.2.2.1.1.1.comp (hCont_lift2D (t_cut side k)).continuousOn
        (hMaps_dom.mono_right hSub_dom_ext)
    · refine Set.Subset.trans ?_ hCh.2.2.2.2.1
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨lift2D (t_cut side k) q, hMaps_dom hq, rfl⟩
    · intro w hw
      have hpos : BraidClosure.mkR3 c₁ w (t_cut side k) ∈ pbPrismDom c₁ :=
        ⟨by change |c₁| ≤ c₁; rw [abs_of_pos hc₁_pos], abs_le.mpr hw, abs_le.mpr ht_Icc⟩
      have hneg : BraidClosure.mkR3 (-c₁) w (t_cut side k) ∈ pbPrismDom c₁ :=
        ⟨by change |-c₁| ≤ c₁; rw [abs_neg, abs_of_pos hc₁_pos], abs_le.mpr hw, abs_le.mpr ht_Icc⟩
      refine ⟨?_, ?_⟩
      · exact (hCh.2.2.2.2.2.2.2.1 _ hpos
          (by change c_c ≤ |c₁|; rw [abs_of_pos hc₁_pos]; linarith)).1
      · exact (hCh.2.2.2.2.2.2.2.1 _ hneg
          (by change c_c ≤ |-c₁|; rw [abs_neg, abs_of_pos hc₁_pos]; linarith)).1
    · intro x₀ hx₀
      exact hCh.2.2.2.2.2.2.2.2.2 x₀ hx₀ (t_cut side k) ht_Icc

  obtain ⟨K_clean, K_core, domTris_col, γs,
      hKcl_ne, hKcl_ori, hKcl_car_eq,
      hKco_ne, hKco_ori, hKco_conn, hKco_chi, hKco_sub,
      hPA_col, hUnion_core_col, hBdry_core, hLen_γs, hArcs_core⟩ :=
    collar_buffered_trim_and_slice_arc_extract
      _hTK _hCut farkas_pa_extension_and_collar_inverse.1
      global_pa_lattice_and_mcshane_approx.2.2.2.1 hGPA_lat
      poly_cell_partition_restriction_and_pullback.1
      inj_affine_map_preserves_tri_surf_and_chi.2
      tri_surf_partition_valid_fans_and_chi_add
      planar_square_frame_tri_surf_zero_chi
      η hη h_tilde h_tilde_inv Φ_m Y_m cells_Ym m hm
      hCont_ht hOpen_ht hCont_inv hLeft_ht hPA_ht
      hComp_Y hPart_Y hSub_Y hGPA_Φ hY_props
      c_c c_flat c_mid c_d ε_n t_cut Ψ Ψ_inv A_arcs K_clean₀
      rfl rfl hcflat_ge hcflat_lt_cmid hcmid_lt_cd
      hKc0_ne hKc0_ori hKc0_conn hKc0_chi hKc0_bdry hKc0_sub hKc0_deep
      (by
        intro side k
        let i := perimNeckInv (side, k)
        have hi_eq : perimNeckAt m i = (side, k) := hRight_perim (side, k)
        obtain ⟨ht_i, hSimp_i, h0_i, hL_i, hIn_i, hCol_i, hInter_i⟩ := hVis_all i i.isLt
        have hΔ_eq : (fun q : ℝ × ℝ => Ψ side k (BraidClosure.mkR3 q.1 q.2 (t_cut side k))) ''
            (Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1) = ΔSetAt t_fn i := by
          dsimp only [ΔSetAt, t_cut, lift2D, i]
          rw [hi_eq]
        have hIm_eq : (fun q : ℝ × ℝ => Ψ side k (BraidClosure.mkR3 q.1 q.2 (t_cut side k))) ''
            polyChainSet2D (A_arcs side k) =
            (fun p : ℝ × ℝ => Ψ (perimNeckAt m i).1 (perimNeckAt m i).2 (lift2D (t_fn i) p)) ''
              polyChainSet2D (A_fn i) := by
          dsimp only [t_cut, A_arcs, lift2D, i]
          rw [hi_eq]
        exact ⟨(hNeck side k).1, ht_i, hCharts side k, hSimp_i, h0_i, hL_i, hIn_i, hCol_i,
          by rw [hΔ_eq, hIm_eq]; exact hInter_i⟩)

  have hSub_Kclean_32 : annSurfCarrier K_clean ⊆
      h_tilde '' {u : R3 | |u 0| ≤ c₁ ∧
        R_m - 1 / 32 < max (|u 1|) (|u 2|) ∧ max (|u 1|) (|u 2|) < R_m + 1 / 32} := by
    rw [hKcl_car_eq]
    refine Set.Subset.trans hKc0_sub (Set.image_mono ?_)
    rintro u ⟨hu0, hlo, hhi⟩
    exact ⟨hu0, by linarith, by linarith⟩

  refine ⟨K_clean, K_core, domTris_col, t_cut, Δ_map, γs,
    hKcl_ne, hKcl_ori, hKcl_car_eq ▸ hKc0_conn, hSub_Kclean_32,
    hKco_ne, hKco_ori, hKco_conn, hKco_chi, hKco_sub,
    hPA_col, hUnion_core_col, hBdry_core, hLen_γs,
    hΔ_props, hArcs_core, ?_⟩

  
  let Δ_union : Set R3 :=
    ⋃ p_idx : Fin 4 × Fin M, Δ_map p_idx.1 p_idx.2 '' (Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1)
  let Box_cd : Fin 4 → Fin M → Set R3 := fun side k =>
    let s_k : ℝ := -R_m + ((k.val + 1 : ℕ) : ℝ) / 16
    let p := neckCenter R_m side s_k
    h_tilde '' {u : R3 | |u 0| ≤ c_d ∧ |u 1 - p.1| < 9 / 1024 ∧ |u 2 - p.2| < 9 / 1024}

  have hΔ_union_eq : Δ_union = ⋃ (j : Fin (4 * M)) (_ : j.val < 4 * M), ΔSetAt t_fn j := by
    ext z
    simp only [Δ_union, ΔSetAt, Δ_map, t_cut, lift2D, Set.mem_iUnion]
    constructor
    · rintro ⟨idx, hz⟩
      refine ⟨perimNeckInv idx, (perimNeckInv idx).isLt, ?_⟩
      rwa [hRight_perim idx]
    · rintro ⟨j, _, hz⟩
      refine ⟨perimNeckAt m j, ?_⟩
      rwa [hLeft_perim j]

  have hCap_u0_lt : ∀ c ∈ caps_end, ∀ y ∈ c.2.2.1, |h_tilde_inv y 0| ≤ c_flat := by
    intro c hc y hy
    rcases (hCaps_end c hc).2.1 hy with ⟨u, hu_core, rfl⟩
    exact (hCharts c.1 c.2.1).2.2.2.2.2.2.1 u (hSub_dom_ext (hSub_core_dom hu_core)) hu_core.1

  have hCaps_core : ∀ c ∈ caps_end,
      pbIsValidCapOn m (annSurfCarrier K_core) (annSurfCarrier K_big) Δ_union c ∧
      c.2.2.1 ⊆ Box_cd c.1 c.2.1 := by
    intro c hc
    obtain ⟨_, hc_core, ⟨hL2, hComp_D, hPre_D, hRim_D, hD_Kc0, hCl_Kc0_U, hDisj_Δ, hRim_big⟩⟩ :=
      hCaps_end c hc
    rw [← hΔ_union_eq] at hDisj_Δ hRim_big
    have hD_sub_core : c.2.2.1 ⊆ annSurfCarrier K_core := by
      intro y hy
      have hy_cl : y ∈ annSurfCarrier K_clean := hKcl_car_eq.symm ▸ hD_Kc0 hy
      rw [← hUnion_core_col] at hy_cl
      rcases hy_cl with hy_co | ⟨x, ⟨_, hx_cd⟩, rfl⟩
      · exact hy_co
      · exfalso
        have hle_fl := hCap_u0_lt c hc (h_tilde x) hy
        rw [hLeft_ht] at hle_fl
        linarith
    have hCl_core_U : IsClosed (annSurfCarrier K_core \ (c.2.2.1 \ polyChain3D c.2.2.2)) := by
      have hSub_core_Kc0 : annSurfCarrier K_core ⊆ annSurfCarrier K_clean₀ := by
        rw [← hKcl_car_eq, ← hUnion_core_col]
        exact Set.subset_union_left
      have hEq : annSurfCarrier K_core \ (c.2.2.1 \ polyChain3D c.2.2.2) =
          annSurfCarrier K_core ∩ (annSurfCarrier K_clean₀ \ (c.2.2.1 \ polyChain3D c.2.2.2)) := by
        ext y
        simp only [Set.mem_diff, Set.mem_inter_iff]
        exact ⟨fun ⟨hy1, hy2⟩ => ⟨hy1, hSub_core_Kc0 hy1, hy2⟩,
          fun ⟨hy1, _, hy2⟩ => ⟨hy1, hy2⟩⟩
      rw [hEq]
      exact (hClosedCarrier K_core).inter hCl_Kc0_U
    refine ⟨⟨hL2, hComp_D, hPre_D, hRim_D, hD_sub_core, hCl_core_U, hDisj_Δ, hRim_big⟩, ?_⟩
    intro y hy
    have hy_box : y ∈ Box_of c.1 c.2.1 :=
      (hCharts c.1 c.2.1).2.2.2.2.1 (Set.image_mono hSub_core_dom (hc_core hy))
    rcases hy_box with ⟨u, ⟨_, hu1, hu2⟩, rfl⟩
    have hle_fl := hCap_u0_lt c hc (h_tilde u) hy
    rw [hLeft_ht] at hle_fl
    exact ⟨u, ⟨le_trans hle_fl (le_of_lt hcflat_lt_cd), hu1, hu2⟩, rfl⟩

  have hDisj_end_idx : ∀ a b : Fin caps_end.length, a ≠ b →
      Disjoint (caps_end[a.val]'a.isLt).2.2.1 (caps_end[b.val]'b.isLt).2.2.1 := by
    intro a b hab
    have hrel := List.pairwise_iff_getElem.mp hPW_end
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · exact hrel a.val b.val a.isLt b.isLt hlt
    · exact (hrel b.val a.val b.isLt a.isLt hgt).symm

  have hOut_core :
      (annSurfCarrier K_core \ ⋃ c ∈ caps_end, (c.2.2.1 \ polyChain3D c.2.2.2)) ⊆
        annSurfCarrier K_big := by
    have hSub_core_Kc0 : annSurfCarrier K_core ⊆ annSurfCarrier K_clean₀ := by
      rw [← hKcl_car_eq, ← hUnion_core_col]
      exact Set.subset_union_left
    exact fun y ⟨hy1, hy2⟩ => hOut_end ⟨hSub_core_Kc0 hy1, hy2⟩

  intro z₀ z₁ α hz₀_big hz₀_col hz₁_core hCont_α hα0 hα1 hα_av
  have hz₀_out : ∀ c ∈ caps_end, z₀ ∉ c.2.2.1 := by
    intro c hc hz₀_in
    linarith [hCap_u0_lt c hc z₀ hz₀_in]
  have hα_av_Δ : ∀ t ∈ Set.Icc (0 : ℝ) 1, α t ∈ annSurfCarrier K_core \ Δ_union := by
    intro t ht
    obtain ⟨hα_co, hα_not_γ⟩ := hα_av t ht
    refine ⟨hα_co, fun hα_Δ => ?_⟩
    rcases Set.mem_iUnion.mp hα_Δ with ⟨idx, hα_idx⟩
    let i := perimNeckInv idx
    have hi_γ : i.val < γs.length := by rw [hLen_γs]; exact i.isLt
    have hInter_i := (hArcs_core i hi_γ).1
    rw [hRight_perim idx] at hInter_i
    have hα_chain : α t ∈ polyChain3D (γs[i.val]'hi_γ) := by
      rw [← hInter_i]
      exact ⟨hα_co, hα_idx⟩
    exact hα_not_γ (Set.mem_iUnion.mpr ⟨⟨i.val, hi_γ⟩, hα_chain⟩)

  exact disjoint_caps_rim_splice_reroute m (annSurfCarrier K_core) (annSurfCarrier K_big)
    Δ_union Box_cd caps_end hCaps_core hDisj_end_idx hOut_core
    z₀ z₁ α hz₀_big hz₀_out hz₁_core hCont_α hα0 hα1 hα_av_Δ


theorem meridional_disk_blocks_tube_arc (c₁ : ℝ) (hc₁ : 0 < c₁)
    (F : ℝ × ℝ → R3) (β : ℝ → R3)
    (hCont_F : ContinuousOn F (Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1))
    (hF_box : ∀ x₀ ∈ Set.Icc (-c₁) c₁, ∀ w ∈ Set.Icc (-1 : ℝ) 1,
      |F (x₀, w) 0| ≤ c₁ ∧ |F (x₀, w) 2| < 9 / 1024)
    (hF_ends : ∀ w ∈ Set.Icc (-1 : ℝ) 1, F (c₁, w) 0 = c₁ ∧ F (-c₁, w) 0 = -c₁)
    (hF_sides : ∀ x₀ ∈ Set.Icc (-c₁) c₁,
      F (x₀, -1) 1 < -(3 / 512 : ℝ) ∧ (3 / 512 : ℝ) < F (x₀, 1) 1)
    (hCont_β : ContinuousOn β (Set.Icc (0 : ℝ) 1))
    (hβ_box : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |β t 0| ≤ c₁ ∧ |β t 1| < 1 / 256 ∧ |β t 2| ≤ 9 / 1024)
    (hβ_start : β 0 2 = -(9 / 1024 : ℝ))
    (hβ_end : β 1 2 = (9 / 1024 : ℝ)) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ q ∈ Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1,
      β t = F q :=
by
  classical
  
  have h_add_self : ∀ x : ZMod 2, x + x = 0 := by decide
  have h_two_zero : (2 : ZMod 2) = 0 := by decide
  have h_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide
  have hComb : ∃ (d1 : Fin 4 → ZMod 2)
      (d2 : Fin 4 → Fin 4 → ZMod 2)
      (d3 : Fin 4 → Fin 4 → Fin 4 → ZMod 2)
      (d4 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ZMod 2),
      (∀ a b d e : Fin 4,
        d4 a b d e = d3 b d e + d3 a d e + d3 a b e + d3 a b d) ∧
      (∀ a b d : Fin 4, a ≠ 0 → b ≠ 0 → d ≠ 0 →
        d3 a b d = d2 b d + d2 a d + d2 a b) ∧
      (∀ a b : Fin 4, a ≠ 0 → a ≠ 1 → b ≠ 0 → b ≠ 1 →
        d2 a b = d1 a + d1 b) ∧
      (∀ a b d : Fin 4, a.val ≤ 1 → b.val ≤ 1 → d.val ≤ 1 → d3 a b d = 0) ∧
      (∀ a b d : Fin 4, a ≠ 1 → b ≠ 1 → d ≠ 1 → d3 a b d = 0) ∧
      (∀ a b d : Fin 4, a ≠ 2 → b ≠ 2 → d ≠ 2 → d3 a b d = 0) ∧
      (∀ a b d : Fin 4, a ≠ 3 → b ≠ 3 → d ≠ 3 → d3 a b d = 0) ∧
      (∀ a b : Fin 4, a.val ≤ 1 → b.val ≤ 1 → d2 a b = 0) ∧
      (∀ a b : Fin 4, a ≠ 2 → b ≠ 2 → d2 a b = 0) ∧
      (∀ a b : Fin 4, a ≠ 3 → b ≠ 3 → d2 a b = 0) ∧
      (∀ a : Fin 4, a ≠ 0 → a ≠ 1 → a ≠ 2 → d1 a = 1) ∧
      (∀ a : Fin 4, a ≠ 3 → d1 a = 0) ∧
      (∀ a b d e : Fin 4, d4 a b d e ≠ 0 →
        ∀ m : Fin 4, a = m ∨ b = m ∨ d = m ∨ e = m) := by
    refine ⟨
      fun a => if a == 3 then 1 else 0,
      fun a b => if (a == 2 || b == 2) && (a == 3 || b == 3) then 1 else 0,
      fun a b d =>
        if (a == 1 || b == 1 || d == 1) &&
           (a == 2 || b == 2 || d == 2) &&
           (a == 3 || b == 3 || d == 3) then 1 else 0,
      fun a b d e =>
        if (a == 0 || b == 0 || d == 0 || e == 0) &&
           (a == 1 || b == 1 || d == 1 || e == 1) &&
           (a == 2 || b == 2 || d == 2 || e == 2) &&
           (a == 3 || b == 3 || d == 3 || e == 3) then 1 else 0,
      by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  obtain ⟨d1, d2, d3, d4, hd4_eq, hd3_eq, hd2_eq,
    hd3_le1, hd3_ne1, hd3_ne2, hd3_ne3,
    hd2_le1, hd2_ne2, hd2_ne3, hd1_3, hd1_ne3, hd4_pan⟩ := hComb

  
  have hTele : ∀ (N : ℕ) (g : ℕ → ZMod 2),
      ∑ m ∈ Finset.range N, (g m + g (m + 1)) = g 0 + g N := by
    intro N g
    induction N with
    | zero => simp [h_add_self]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      calc (g 0 + g n) + (g n + g (n + 1))
          = g 0 + (g n + g n) + g (n + 1) := by ring
        _ = g 0 + g (n + 1) := by simp [h_add_self]

  let IsCorner (i j k : ℕ) (p : ℕ × ℕ × ℕ) : Prop :=
    (p.1 = i ∨ p.1 = i + 1) ∧ (p.2.1 = j ∨ p.2.1 = j + 1) ∧ (p.2.2 = k ∨ p.2.2 = k + 1)

  have hKuhnSperner : ∀ (M : ℕ), 1 ≤ M → ∀ (c : ℕ × ℕ × ℕ → Fin 4),
      (∀ j ≤ M, ∀ k ≤ M, c (0, j, k) ≠ 0) →
      (∀ j ≤ M, ∀ k ≤ M, c (M, j, k) = 0) →
      (∀ i ≤ M, ∀ k ≤ M, c (i, 0, k) ≠ 1) →
      (∀ i ≤ M, ∀ k ≤ M, (c (i, M, k)).val ≤ 1) →
      (∀ i ≤ M, ∀ j ≤ M, c (i, j, 0) ≠ 2) →
      (∀ i ≤ M, ∀ j ≤ M, c (i, j, M) ≠ 3) →
      ∃ i < M, ∃ j < M, ∃ k < M, ∀ m : Fin 4, ∃ p : ℕ × ℕ × ℕ,
        IsCorner i j k p ∧ c p = m := by
    intro M hM1 c hc0_lo hc0_hi hc1_lo hc1_hi hc2_lo hc2_hi
    let S_cube (i j k : ℕ) : ZMod 2 :=
      d4 (c (i, j, k)) (c (i + 1, j, k)) (c (i + 1, j + 1, k)) (c (i + 1, j + 1, k + 1)) +
      d4 (c (i, j, k)) (c (i + 1, j, k)) (c (i + 1, j, k + 1)) (c (i + 1, j + 1, k + 1)) +
      d4 (c (i, j, k)) (c (i, j + 1, k)) (c (i + 1, j + 1, k)) (c (i + 1, j + 1, k + 1)) +
      d4 (c (i, j, k)) (c (i, j + 1, k)) (c (i, j + 1, k + 1)) (c (i + 1, j + 1, k + 1)) +
      d4 (c (i, j, k)) (c (i, j, k + 1)) (c (i + 1, j, k + 1)) (c (i + 1, j + 1, k + 1)) +
      d4 (c (i, j, k)) (c (i, j, k + 1)) (c (i, j + 1, k + 1)) (c (i + 1, j + 1, k + 1))
    let F_x (i j k : ℕ) : ZMod 2 :=
      d3 (c (i, j, k)) (c (i, j + 1, k)) (c (i, j + 1, k + 1)) +
      d3 (c (i, j, k)) (c (i, j, k + 1)) (c (i, j + 1, k + 1))
    let F_y (i j k : ℕ) : ZMod 2 :=
      d3 (c (i, j, k)) (c (i + 1, j, k)) (c (i + 1, j, k + 1)) +
      d3 (c (i, j, k)) (c (i, j, k + 1)) (c (i + 1, j, k + 1))
    let F_z (i j k : ℕ) : ZMod 2 :=
      d3 (c (i, j, k)) (c (i + 1, j, k)) (c (i + 1, j + 1, k)) +
      d3 (c (i, j, k)) (c (i, j + 1, k)) (c (i + 1, j + 1, k))
    have hScube_eq : ∀ i j k : ℕ,
        S_cube i j k =
          (F_x i j k + F_x (i + 1) j k) +
          ((F_y i j k + F_y i (j + 1) k) + (F_z i j k + F_z i j (k + 1))) := by
      intro i j k
      dsimp only [S_cube, F_x, F_y, F_z]
      rw [hd4_eq, hd4_eq, hd4_eq, hd4_eq, hd4_eq, hd4_eq]
      ring_nf
      simp only [h_two_zero, mul_zero, add_zero]

    have hSumZ : (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M,
        (F_z i j k + F_z i j (k + 1))) = 0 := by
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
      have hiM : i < M := Finset.mem_range.mp hi
      have hjM : j < M := Finset.mem_range.mp hj
      rw [hTele M (fun k => F_z i j k)]
      have hz0 : F_z i j 0 = 0 := by
        dsimp only [F_z]
        rw [hd3_ne2 _ _ _ (hc2_lo i (by omega) j (by omega))
              (hc2_lo (i + 1) (by omega) j (by omega))
              (hc2_lo (i + 1) (by omega) (j + 1) (by omega)),
            hd3_ne2 _ _ _ (hc2_lo i (by omega) j (by omega))
              (hc2_lo i (by omega) (j + 1) (by omega))
              (hc2_lo (i + 1) (by omega) (j + 1) (by omega))]
        rfl
      have hzM : F_z i j M = 0 := by
        dsimp only [F_z]
        rw [hd3_ne3 _ _ _ (hc2_hi i (by omega) j (by omega))
              (hc2_hi (i + 1) (by omega) j (by omega))
              (hc2_hi (i + 1) (by omega) (j + 1) (by omega)),
            hd3_ne3 _ _ _ (hc2_hi i (by omega) j (by omega))
              (hc2_hi i (by omega) (j + 1) (by omega))
              (hc2_hi (i + 1) (by omega) (j + 1) (by omega))]
        rfl
      rw [hz0, hzM, add_zero]

    have hSumY : (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M,
        (F_y i j k + F_y i (j + 1) k)) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hiM : i < M := Finset.mem_range.mp hi
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkM : k < M := Finset.mem_range.mp hk
      rw [hTele M (fun j => F_y i j k)]
      have hy0 : F_y i 0 k = 0 := by
        dsimp only [F_y]
        rw [hd3_ne1 _ _ _ (hc1_lo i (by omega) k (by omega))
              (hc1_lo (i + 1) (by omega) k (by omega))
              (hc1_lo (i + 1) (by omega) (k + 1) (by omega)),
            hd3_ne1 _ _ _ (hc1_lo i (by omega) k (by omega))
              (hc1_lo i (by omega) (k + 1) (by omega))
              (hc1_lo (i + 1) (by omega) (k + 1) (by omega))]
        rfl
      have hyM : F_y i M k = 0 := by
        dsimp only [F_y]
        rw [hd3_le1 _ _ _ (hc1_hi i (by omega) k (by omega))
              (hc1_hi (i + 1) (by omega) k (by omega))
              (hc1_hi (i + 1) (by omega) (k + 1) (by omega)),
            hd3_le1 _ _ _ (hc1_hi i (by omega) k (by omega))
              (hc1_hi i (by omega) (k + 1) (by omega))
              (hc1_hi (i + 1) (by omega) (k + 1) (by omega))]
        rfl
      rw [hy0, hyM, add_zero]

    have hSumX : (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M,
        (F_x i j k + F_x (i + 1) j k)) =
        ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M, F_x 0 j k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjM : j < M := Finset.mem_range.mp hj
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkM : k < M := Finset.mem_range.mp hk
      rw [hTele M (fun i => F_x i j k)]
      have hxM : F_x M j k = 0 := by
        dsimp only [F_x]
        have h0_ne3 : (0 : Fin 4) ≠ 3 := by decide
        rw [hd3_ne3 _ _ _ (hc0_hi j (by omega) k (by omega) ▸ h0_ne3)
              (hc0_hi (j + 1) (by omega) k (by omega) ▸ h0_ne3)
              (hc0_hi (j + 1) (by omega) (k + 1) (by omega) ▸ h0_ne3),
            hd3_ne3 _ _ _ (hc0_hi j (by omega) k (by omega) ▸ h0_ne3)
              (hc0_hi j (by omega) (k + 1) (by omega) ▸ h0_ne3)
              (hc0_hi (j + 1) (by omega) (k + 1) (by omega) ▸ h0_ne3)]
        rfl
      rw [hxM, add_zero]

    let E_y (j k : ℕ) : ZMod 2 := d2 (c (0, j, k)) (c (0, j, k + 1))
    let E_z (j k : ℕ) : ZMod 2 := d2 (c (0, j, k)) (c (0, j + 1, k))

    have hFx0_eq : ∀ j < M, ∀ k < M,
        F_x 0 j k = (E_y j k + E_y (j + 1) k) + (E_z j k + E_z j (k + 1)) := by
      intro j hjM k hkM
      dsimp only [F_x, E_y, E_z]
      rw [hd3_eq _ _ _ (hc0_lo j (by omega) k (by omega))
            (hc0_lo (j + 1) (by omega) k (by omega))
            (hc0_lo (j + 1) (by omega) (k + 1) (by omega)),
          hd3_eq _ _ _ (hc0_lo j (by omega) k (by omega))
            (hc0_lo j (by omega) (k + 1) (by omega))
            (hc0_lo (j + 1) (by omega) (k + 1) (by omega))]
      ring_nf
      simp only [h_two_zero, mul_zero, add_zero]

    have hSum2D : (∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M, F_x 0 j k) =
        ∑ k ∈ Finset.range M, E_y 0 k := by
      have hRewrite : (∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M, F_x 0 j k) =
          (∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M, (E_y j k + E_y (j + 1) k)) +
          (∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M, (E_z j k + E_z j (k + 1))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        exact hFx0_eq j (Finset.mem_range.mp hj) k (Finset.mem_range.mp hk)
      have hEz0 : (∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M, (E_z j k + E_z j (k + 1))) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjM : j < M := Finset.mem_range.mp hj
        rw [hTele M (fun k => E_z j k)]
        have hez0 : E_z j 0 = 0 :=
          hd2_ne2 _ _ (hc2_lo 0 (by omega) j (by omega)) (hc2_lo 0 (by omega) (j + 1) (by omega))
        have hezM : E_z j M = 0 :=
          hd2_ne3 _ _ (hc2_hi 0 (by omega) j (by omega)) (hc2_hi 0 (by omega) (j + 1) (by omega))
        rw [hez0, hezM, add_zero]
      rw [hRewrite, hEz0, add_zero, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkM : k < M := Finset.mem_range.mp hk
      rw [hTele M (fun j => E_y j k)]
      have heyM : E_y M k = 0 :=
        hd2_le1 _ _ (hc1_hi 0 (by omega) k (by omega)) (hc1_hi 0 (by omega) (k + 1) (by omega))
      rw [heyM, add_zero]

    have hSum1D : (∑ k ∈ Finset.range M, E_y 0 k) = 1 := by
      have hEq1 : (∑ k ∈ Finset.range M, E_y 0 k) =
          ∑ k ∈ Finset.range M, (d1 (c (0, 0, k)) + d1 (c (0, 0, k + 1))) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkM : k < M := Finset.mem_range.mp hk
        exact hd2_eq _ _
          (hc0_lo 0 (by omega) k (by omega))
          (hc1_lo 0 (by omega) k (by omega))
          (hc0_lo 0 (by omega) (k + 1) (by omega))
          (hc1_lo 0 (by omega) (k + 1) (by omega))
      rw [hEq1, hTele M (fun k => d1 (c (0, 0, k)))]
      have hd_0 : d1 (c (0, 0, 0)) = 1 :=
        hd1_3 _ (hc0_lo 0 (by omega) 0 (by omega))
          (hc1_lo 0 (by omega) 0 (by omega))
          (hc2_lo 0 (by omega) 0 (by omega))
      have hd_M : d1 (c (0, 0, M)) = 0 :=
        hd1_ne3 _ (hc2_hi 0 (by omega) 0 (by omega))
      rw [hd_0, hd_M, add_zero]

    have hTotal : (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M,
        S_cube i j k) = 1 := by
      have hSplit : (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M,
          S_cube i j k) =
          (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M,
            (F_x i j k + F_x (i + 1) j k)) +
          ((∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M,
            (F_y i j k + F_y i (j + 1) k)) +
           (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M,
            (F_z i j k + F_z i j (k + 1)))) := by
        simp only [hScube_eq, Finset.sum_add_distrib]
      rw [hSplit, hSumY, hSumZ, add_zero, add_zero, hSumX, hSum2D, hSum1D]

    have hExistsCell : ∃ i < M, ∃ j < M, ∃ k < M, S_cube i j k ≠ 0 := by
      by_contra hAll0
      have hZero : (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M,
          S_cube i j k) = 0 := by
        refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj =>
          Finset.sum_eq_zero fun k hk => ?_
        by_contra hne
        exact hAll0 ⟨i, Finset.mem_range.mp hi, j, Finset.mem_range.mp hj,
          k, Finset.mem_range.mp hk, hne⟩
      rw [hTotal] at hZero
      exact h_one_ne_zero hZero

    obtain ⟨i, hiM, j, hjM, k, hkM, hSc_ne⟩ := hExistsCell
    have hExtract : ∀ (q₀ q₁ q₂ q₃ : ℕ × ℕ × ℕ),
        IsCorner i j k q₀ → IsCorner i j k q₁ → IsCorner i j k q₂ → IsCorner i j k q₃ →
        d4 (c q₀) (c q₁) (c q₂) (c q₃) ≠ 0 →
        ∀ m : Fin 4, ∃ p : ℕ × ℕ × ℕ, IsCorner i j k p ∧ c p = m := by
      intro q₀ q₁ q₂ q₃ h0 h1 h2 h3 hne m
      rcases hd4_pan (c q₀) (c q₁) (c q₂) (c q₃) hne m with hm | hm | hm | hm
      · exact ⟨q₀, h0, hm⟩
      · exact ⟨q₁, h1, hm⟩
      · exact ⟨q₂, h2, hm⟩
      · exact ⟨q₃, h3, hm⟩
    have hc000 : IsCorner i j k (i, j, k) := ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl⟩
    have hc100 : IsCorner i j k (i + 1, j, k) := ⟨Or.inr rfl, Or.inl rfl, Or.inl rfl⟩
    have hc010 : IsCorner i j k (i, j + 1, k) := ⟨Or.inl rfl, Or.inr rfl, Or.inl rfl⟩
    have hc001 : IsCorner i j k (i, j, k + 1) := ⟨Or.inl rfl, Or.inl rfl, Or.inr rfl⟩
    have hc110 : IsCorner i j k (i + 1, j + 1, k) := ⟨Or.inr rfl, Or.inr rfl, Or.inl rfl⟩
    have hc101 : IsCorner i j k (i + 1, j, k + 1) := ⟨Or.inr rfl, Or.inl rfl, Or.inr rfl⟩
    have hc011 : IsCorner i j k (i, j + 1, k + 1) := ⟨Or.inl rfl, Or.inr rfl, Or.inr rfl⟩
    have hc111 : IsCorner i j k (i + 1, j + 1, k + 1) := ⟨Or.inr rfl, Or.inr rfl, Or.inr rfl⟩
    refine ⟨i, hiM, j, hjM, k, hkM, ?_⟩
    by_cases ht1 : d4 (c (i, j, k)) (c (i + 1, j, k)) (c (i + 1, j + 1, k)) (c (i + 1, j + 1, k + 1)) ≠ 0
    · exact hExtract _ _ _ _ hc000 hc100 hc110 hc111 ht1
    · by_cases ht2 : d4 (c (i, j, k)) (c (i + 1, j, k)) (c (i + 1, j, k + 1)) (c (i + 1, j + 1, k + 1)) ≠ 0
      · exact hExtract _ _ _ _ hc000 hc100 hc101 hc111 ht2
      · by_cases ht3 : d4 (c (i, j, k)) (c (i, j + 1, k)) (c (i + 1, j + 1, k)) (c (i + 1, j + 1, k + 1)) ≠ 0
        · exact hExtract _ _ _ _ hc000 hc010 hc110 hc111 ht3
        · by_cases ht4 : d4 (c (i, j, k)) (c (i, j + 1, k)) (c (i, j + 1, k + 1)) (c (i + 1, j + 1, k + 1)) ≠ 0
          · exact hExtract _ _ _ _ hc000 hc010 hc011 hc111 ht4
          · by_cases ht5 : d4 (c (i, j, k)) (c (i, j, k + 1)) (c (i + 1, j, k + 1)) (c (i + 1, j + 1, k + 1)) ≠ 0
            · exact hExtract _ _ _ _ hc000 hc001 hc101 hc111 ht5
            · by_cases ht6 : d4 (c (i, j, k)) (c (i, j, k + 1)) (c (i, j + 1, k + 1)) (c (i + 1, j + 1, k + 1)) ≠ 0
              · exact hExtract _ _ _ _ hc000 hc001 hc011 hc111 ht6
              · exfalso
                apply hSc_ne
                dsimp only [S_cube]
                rw [not_not.mp ht1, not_not.mp ht2, not_not.mp ht3,
                    not_not.mp ht4, not_not.mp ht5, not_not.mp ht6]
                rfl

  
  let I3 : Set (ℝ × (ℝ × ℝ)) :=
    Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
  let x₀_of (u : ℝ × (ℝ × ℝ)) : ℝ := -c₁ + 2 * c₁ * u.1
  let w_of (u : ℝ × (ℝ × ℝ)) : ℝ := -1 + 2 * u.2.1
  let t_of (u : ℝ × (ℝ × ℝ)) : ℝ := u.2.2
  let q_of (u : ℝ × (ℝ × ℝ)) : ℝ × ℝ := (x₀_of u, w_of u)

  have hq_mem : ∀ u ∈ I3, q_of u ∈ Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1 := by
    rintro u ⟨⟨hu0_lo, hu0_hi⟩, ⟨hu1_lo, hu1_hi⟩, _⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only [q_of, x₀_of, w_of] <;> nlinarith
  have ht_mem : ∀ u ∈ I3, t_of u ∈ Set.Icc (0 : ℝ) 1 := fun u hu => hu.2.2

  let Φ₀ (u : ℝ × (ℝ × ℝ)) : ℝ := F (q_of u) 0 - β (t_of u) 0
  let Φ₁ (u : ℝ × (ℝ × ℝ)) : ℝ := F (q_of u) 1 - β (t_of u) 1
  let Φ₂ (u : ℝ × (ℝ × ℝ)) : ℝ := β (t_of u) 2 - F (q_of u) 2

  have hCont_q : Continuous q_of :=
    (continuous_const.add (continuous_const.mul continuous_fst)).prodMk
      (continuous_const.add (continuous_const.mul (continuous_fst.comp continuous_snd)))
  have hCont_t : Continuous t_of := continuous_snd.comp continuous_snd
  have hCont_Fq : ContinuousOn (fun u => F (q_of u)) I3 :=
    hCont_F.comp hCont_q.continuousOn hq_mem
  have hCont_βt : ContinuousOn (fun u => β (t_of u)) I3 :=
    hCont_β.comp hCont_t.continuousOn ht_mem
  have hCont_coord : ∀ r : Fin 3, Continuous (fun v : R3 => v r) :=
    fun r => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) r
  have hCont_Φ₀ : ContinuousOn Φ₀ I3 :=
    ((hCont_coord 0).comp_continuousOn hCont_Fq).sub ((hCont_coord 0).comp_continuousOn hCont_βt)
  have hCont_Φ₁ : ContinuousOn Φ₁ I3 :=
    ((hCont_coord 1).comp_continuousOn hCont_Fq).sub ((hCont_coord 1).comp_continuousOn hCont_βt)
  have hCont_Φ₂ : ContinuousOn Φ₂ I3 :=
    ((hCont_coord 2).comp_continuousOn hCont_βt).sub ((hCont_coord 2).comp_continuousOn hCont_Fq)

  have hFace0_lo : ∀ u ∈ I3, u.1 = 0 → Φ₀ u ≤ 0 := by
    intro u hu hu0
    have hxq : q_of u = (-c₁, w_of u) :=
      Prod.ext (by dsimp only [q_of, x₀_of]; rw [hu0]; ring) rfl
    have hF0 : F (q_of u) 0 = -c₁ := by
      rw [hxq]; exact (hF_ends (w_of u) (hq_mem u hu).2).2
    have hβ0 : -c₁ ≤ β (t_of u) 0 := (abs_le.mp (hβ_box (t_of u) (ht_mem u hu)).1).1
    dsimp only [Φ₀]; linarith

  have hFace0_hi : ∀ u ∈ I3, u.1 = 1 → 0 ≤ Φ₀ u := by
    intro u hu hu0
    have hxq : q_of u = (c₁, w_of u) :=
      Prod.ext (by dsimp only [q_of, x₀_of]; rw [hu0]; ring) rfl
    have hF0 : F (q_of u) 0 = c₁ := by
      rw [hxq]; exact (hF_ends (w_of u) (hq_mem u hu).2).1
    have hβ0 : β (t_of u) 0 ≤ c₁ := (abs_le.mp (hβ_box (t_of u) (ht_mem u hu)).1).2
    dsimp only [Φ₀]; linarith

  have hFace1_lo : ∀ u ∈ I3, u.2.1 = 0 → Φ₁ u ≤ 0 := by
    intro u hu hu1
    have hxq : q_of u = (x₀_of u, -1) :=
      Prod.ext rfl (by dsimp only [q_of, w_of]; rw [hu1]; ring)
    have hF1 : F (q_of u) 1 < -(3 / 512 : ℝ) := by
      rw [hxq]; exact (hF_sides (x₀_of u) (hq_mem u hu).1).1
    have hβ1 : -(1 / 256 : ℝ) < β (t_of u) 1 :=
      (abs_lt.mp (hβ_box (t_of u) (ht_mem u hu)).2.1).1
    dsimp only [Φ₁]; linarith

  have hFace1_hi : ∀ u ∈ I3, u.2.1 = 1 → 0 ≤ Φ₁ u := by
    intro u hu hu1
    have hxq : q_of u = (x₀_of u, 1) :=
      Prod.ext rfl (by dsimp only [q_of, w_of]; rw [hu1]; ring)
    have hF1 : (3 / 512 : ℝ) < F (q_of u) 1 := by
      rw [hxq]; exact (hF_sides (x₀_of u) (hq_mem u hu).1).2
    have hβ1 : β (t_of u) 1 < (1 / 256 : ℝ) :=
      (abs_lt.mp (hβ_box (t_of u) (ht_mem u hu)).2.1).2
    dsimp only [Φ₁]; linarith

  have hFace2_lo : ∀ u ∈ I3, u.2.2 = 0 → Φ₂ u ≤ 0 := by
    intro u hu hu2
    have hβ2 : β (t_of u) 2 = -(9 / 1024 : ℝ) := by
      change β u.2.2 2 = _; rw [hu2]; exact hβ_start
    have hF2 : -(9 / 1024 : ℝ) < F (q_of u) 2 :=
      (abs_lt.mp (hF_box (x₀_of u) (hq_mem u hu).1 (w_of u) (hq_mem u hu).2).2).1
    dsimp only [Φ₂]; linarith

  have hFace2_hi : ∀ u ∈ I3, u.2.2 = 1 → 0 ≤ Φ₂ u := by
    intro u hu hu2
    have hβ2 : β (t_of u) 2 = (9 / 1024 : ℝ) := by
      change β u.2.2 2 = _; rw [hu2]; exact hβ_end
    have hF2 : F (q_of u) 2 < (9 / 1024 : ℝ) :=
      (abs_lt.mp (hF_box (x₀_of u) (hq_mem u hu).1 (w_of u) (hq_mem u hu).2).2).2
    dsimp only [Φ₂]; linarith

  
  by_contra hNoHit
  let μ (u : ℝ × (ℝ × ℝ)) : ℝ := max (|Φ₀ u|) (max (|Φ₁ u|) (|Φ₂ u|))
  have hCont_μ : ContinuousOn μ I3 :=
    (continuous_fst.max continuous_snd).comp_continuousOn
      (hCont_Φ₀.abs.prodMk
        ((continuous_fst.max continuous_snd).comp_continuousOn (hCont_Φ₁.abs.prodMk hCont_Φ₂.abs)))
  have hComp_I3 : IsCompact I3 :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hNe_I3 : I3.Nonempty :=
    ⟨(0, (0, 0)), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩
  obtain ⟨u_min, hu_min, hMin_μ⟩ := hComp_I3.exists_isMinOn hNe_I3 hCont_μ
  let δ : ℝ := μ u_min
  have hδ_le : ∀ u ∈ I3, δ ≤ μ u := isMinOn_iff.mp hMin_μ
  have hδ_nonneg : 0 ≤ δ := le_trans (abs_nonneg (Φ₀ u_min)) (le_max_left _ _)
  have hδ_pos : 0 < δ := by
    rcases lt_or_eq_of_le hδ_nonneg with hpos | hzero
    · exact hpos
    · exfalso
      have hm0 : |Φ₀ u_min| ≤ 0 :=
        le_trans (le_max_left _ _) (le_of_eq hzero.symm)
      have hm1 : |Φ₁ u_min| ≤ 0 :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_of_eq hzero.symm))
      have hm2 : |Φ₂ u_min| ≤ 0 :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_of_eq hzero.symm))
      have hz0 : Φ₀ u_min = 0 := abs_eq_zero.mp (le_antisymm hm0 (abs_nonneg _))
      have hz1 : Φ₁ u_min = 0 := abs_eq_zero.mp (le_antisymm hm1 (abs_nonneg _))
      have hz2 : Φ₂ u_min = 0 := abs_eq_zero.mp (le_antisymm hm2 (abs_nonneg _))
      apply hNoHit
      refine ⟨t_of u_min, ht_mem u_min hu_min, q_of u_min, hq_mem u_min hu_min, ?_⟩
      ext r
      fin_cases r
      · change β (t_of u_min) 0 = F (q_of u_min) 0
        dsimp only [Φ₀] at hz0; linarith
      · change β (t_of u_min) 1 = F (q_of u_min) 1
        dsimp only [Φ₁] at hz1; linarith
      · change β (t_of u_min) 2 = F (q_of u_min) 2
        dsimp only [Φ₂] at hz2; linarith

  let Ψ₀ (u : ℝ × (ℝ × ℝ)) : ℝ := -Φ₀ u + (δ / 2) * (1 - 2 * u.1)
  let Ψ₁ (u : ℝ × (ℝ × ℝ)) : ℝ := -Φ₁ u + (δ / 2) * (1 - 2 * u.2.1)
  let Ψ₂ (u : ℝ × (ℝ × ℝ)) : ℝ := -Φ₂ u + (δ / 2) * (1 - 2 * u.2.2)
  let Ψ (u : ℝ × (ℝ × ℝ)) : ℝ × (ℝ × ℝ) := (Ψ₀ u, (Ψ₁ u, Ψ₂ u))

  have hCont_Ψ₀ : ContinuousOn Ψ₀ I3 :=
    hCont_Φ₀.neg.add (continuousOn_const.mul
      (continuousOn_const.sub (continuousOn_const.mul continuous_fst.continuousOn)))
  have hCont_Ψ₁ : ContinuousOn Ψ₁ I3 :=
    hCont_Φ₁.neg.add (continuousOn_const.mul
      (continuousOn_const.sub (continuousOn_const.mul
        (continuous_fst.comp continuous_snd).continuousOn)))
  have hCont_Ψ₂ : ContinuousOn Ψ₂ I3 :=
    hCont_Φ₂.neg.add (continuousOn_const.mul
      (continuousOn_const.sub (continuousOn_const.mul
        (continuous_snd.comp continuous_snd).continuousOn)))
  have hCont_Ψ : ContinuousOn Ψ I3 := hCont_Ψ₀.prodMk (hCont_Ψ₁.prodMk hCont_Ψ₂)

  have hΨ_lb : ∀ u ∈ I3, δ / 2 ≤ |Ψ₀ u| ∨ δ / 2 ≤ |Ψ₁ u| ∨ δ / 2 ≤ |Ψ₂ u| := by
    intro u hu
    rcases hu with ⟨⟨hu0a, hu0b⟩, ⟨hu1a, hu1b⟩, ⟨hu2a, hu2b⟩⟩
    have hmu : δ ≤ μ u := hδ_le u ⟨⟨hu0a, hu0b⟩, ⟨hu1a, hu1b⟩, ⟨hu2a, hu2b⟩⟩
    have hPert : ∀ (φ s : ℝ), 0 ≤ s → s ≤ 1 → δ ≤ |φ| →
        δ / 2 ≤ |-φ + (δ / 2) * (1 - 2 * s)| := by
      intro φ s hs0 hs1 hφ
      have hp_lo : -(δ / 2) ≤ (δ / 2) * (1 - 2 * s) := by nlinarith
      have hp_hi : (δ / 2) * (1 - 2 * s) ≤ δ / 2 := by nlinarith
      rcases le_abs.mp hφ with hpos | hneg
      · exact le_trans (by linarith) (neg_le_abs _)
      · exact le_trans (by linarith) (le_abs_self _)
    rcases le_max_iff.mp hmu with hm0 | hm12
    · exact Or.inl (hPert (Φ₀ u) u.1 hu0a hu0b hm0)
    · rcases le_max_iff.mp hm12 with hm1 | hm2
      · exact Or.inr (Or.inl (hPert (Φ₁ u) u.2.1 hu1a hu1b hm1))
      · exact Or.inr (Or.inr (hPert (Φ₂ u) u.2.2 hu2a hu2b hm2))

  obtain ⟨η_u, hη_u_pos, hUC⟩ :=
    Metric.uniformContinuousOn_iff.mp
      (hComp_I3.uniformContinuousOn_of_continuous hCont_Ψ) (δ / 2) (by linarith)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / η_u)
  let M : ℕ := max N₀ 1
  have hM1 : 1 ≤ M := le_max_right N₀ 1
  have hM_pos : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
  have hMesh_lt : 1 / (M : ℝ) < η_u := by
    have hN₀_le : (N₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left N₀ 1
    have hgt : 1 / η_u < (M : ℝ) := lt_of_lt_of_le hN₀ hN₀_le
    exact (div_lt_iff₀ hM_pos).mpr ((div_lt_iff₀ hη_u_pos).mp hgt |>.trans_eq (mul_comm _ _))

  have hOsc : ∀ u ∈ I3, ∀ v ∈ I3,
      |u.1 - v.1| ≤ 1 / (M : ℝ) →
      |u.2.1 - v.2.1| ≤ 1 / (M : ℝ) →
      |u.2.2 - v.2.2| ≤ 1 / (M : ℝ) →
      |Ψ₀ u - Ψ₀ v| < δ / 2 ∧ |Ψ₁ u - Ψ₁ v| < δ / 2 ∧ |Ψ₂ u - Ψ₂ v| < δ / 2 := by
    intro u hu v hv hd0 hd1 hd2
    have hdist_uv : dist u v < η_u := by
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
      exact lt_of_le_of_lt (max_le hd0 (max_le hd1 hd2)) hMesh_lt
    have hdist_Ψ : dist (Ψ u) (Ψ v) < δ / 2 := hUC u hu v hv hdist_uv
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq] at hdist_Ψ
    exact ⟨lt_of_le_of_lt (le_max_left _ _) hdist_Ψ,
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hdist_Ψ,
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hdist_Ψ⟩

  
  let uPt (p : ℕ × ℕ × ℕ) : ℝ × (ℝ × ℝ) :=
    ((p.1 : ℝ) / (M : ℝ), ((p.2.1 : ℝ) / (M : ℝ), (p.2.2 : ℝ) / (M : ℝ)))
  have huPt_mem : ∀ p : ℕ × ℕ × ℕ, p.1 ≤ M → p.2.1 ≤ M → p.2.2 ≤ M → uPt p ∈ I3 := by
    intro p hp0 hp1 hp2
    have hCoord : ∀ a ≤ M, (a : ℝ) / (M : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      intro a ha
      have ha_r : (a : ℝ) ≤ (M : ℝ) := by exact_mod_cast ha
      exact ⟨div_nonneg (Nat.cast_nonneg a) (le_of_lt hM_pos), (div_le_one hM_pos).mpr ha_r⟩
    exact ⟨hCoord p.1 hp0, hCoord p.2.1 hp1, hCoord p.2.2 hp2⟩

  let col (p : ℕ × ℕ × ℕ) : Fin 4 :=
    if Ψ₀ (uPt p) < 0 then 0
    else if Ψ₁ (uPt p) < 0 then 1
    else if Ψ₂ (uPt p) < 0 then 2
    else 3

  have hc0_lo : ∀ j ≤ M, ∀ k ≤ M, col (0, j, k) ≠ 0 := by
    intro j hj k hk
    have hu : uPt (0, j, k) ∈ I3 := huPt_mem (0, j, k) (Nat.zero_le M) hj hk
    have hu1 : (uPt (0, j, k)).1 = 0 := by dsimp [uPt]; simp
    have hΦ : Φ₀ (uPt (0, j, k)) ≤ 0 := hFace0_lo _ hu hu1
    have hΨ_pos : 0 < Ψ₀ (uPt (0, j, k)) := by dsimp only [Ψ₀]; rw [hu1]; linarith
    have hnot : ¬ (Ψ₀ (uPt (0, j, k)) < 0) := not_lt.mpr (le_of_lt hΨ_pos)
    dsimp only [col]
    split_ifs <;> decide

  have hc0_hi : ∀ j ≤ M, ∀ k ≤ M, col (M, j, k) = 0 := by
    intro j hj k hk
    have hu : uPt (M, j, k) ∈ I3 := huPt_mem (M, j, k) le_rfl hj hk
    have hu1 : (uPt (M, j, k)).1 = 1 := by dsimp [uPt]; exact div_self hM_ne
    have hΦ : 0 ≤ Φ₀ (uPt (M, j, k)) := hFace0_hi _ hu hu1
    have hΨ_neg : Ψ₀ (uPt (M, j, k)) < 0 := by dsimp only [Ψ₀]; rw [hu1]; linarith
    dsimp only [col]
    split_ifs; rfl

  have hc1_lo : ∀ i ≤ M, ∀ k ≤ M, col (i, 0, k) ≠ 1 := by
    intro i hi k hk
    have hu : uPt (i, 0, k) ∈ I3 := huPt_mem (i, 0, k) hi (Nat.zero_le M) hk
    have hu2 : (uPt (i, 0, k)).2.1 = 0 := by dsimp [uPt]; simp
    have hΦ : Φ₁ (uPt (i, 0, k)) ≤ 0 := hFace1_lo _ hu hu2
    have hΨ_pos : 0 < Ψ₁ (uPt (i, 0, k)) := by dsimp only [Ψ₁]; rw [hu2]; linarith
    have hnot : ¬ (Ψ₁ (uPt (i, 0, k)) < 0) := not_lt.mpr (le_of_lt hΨ_pos)
    dsimp only [col]
    split_ifs with h0
    · decide
    · decide
    · decide

  have hc1_hi : ∀ i ≤ M, ∀ k ≤ M, (col (i, M, k)).val ≤ 1 := by
    intro i hi k hk
    have hu : uPt (i, M, k) ∈ I3 := huPt_mem (i, M, k) hi le_rfl hk
    have hu2 : (uPt (i, M, k)).2.1 = 1 := by dsimp [uPt]; exact div_self hM_ne
    have hΦ : 0 ≤ Φ₁ (uPt (i, M, k)) := hFace1_hi _ hu hu2
    have hΨ_neg : Ψ₁ (uPt (i, M, k)) < 0 := by dsimp only [Ψ₁]; rw [hu2]; linarith
    dsimp only [col]
    split_ifs with h0
    · decide
    · decide

  have hc2_lo : ∀ i ≤ M, ∀ j ≤ M, col (i, j, 0) ≠ 2 := by
    intro i hi j hj
    have hu : uPt (i, j, 0) ∈ I3 := huPt_mem (i, j, 0) hi hj (Nat.zero_le M)
    have hu3 : (uPt (i, j, 0)).2.2 = 0 := by dsimp [uPt]; simp
    have hΦ : Φ₂ (uPt (i, j, 0)) ≤ 0 := hFace2_lo _ hu hu3
    have hΨ_pos : 0 < Ψ₂ (uPt (i, j, 0)) := by dsimp only [Ψ₂]; rw [hu3]; linarith
    have hnot : ¬ (Ψ₂ (uPt (i, j, 0)) < 0) := not_lt.mpr (le_of_lt hΨ_pos)
    dsimp only [col]
    split_ifs <;> decide

  have hc2_hi : ∀ i ≤ M, ∀ j ≤ M, col (i, j, M) ≠ 3 := by
    intro i hi j hj
    have hu : uPt (i, j, M) ∈ I3 := huPt_mem (i, j, M) hi hj le_rfl
    have hu3 : (uPt (i, j, M)).2.2 = 1 := by dsimp [uPt]; exact div_self hM_ne
    have hΦ : 0 ≤ Φ₂ (uPt (i, j, M)) := hFace2_hi _ hu hu3
    have hΨ_neg : Ψ₂ (uPt (i, j, M)) < 0 := by dsimp only [Ψ₂]; rw [hu3]; linarith
    dsimp only [col]
    split_ifs <;> decide

  obtain ⟨i, hiM, j, hjM, k, hkM, hp⟩ :=
    hKuhnSperner M hM1 col hc0_lo hc0_hi hc1_lo hc1_hi hc2_lo hc2_hi
  obtain ⟨p₀, hp₀_cor, hp₀_col⟩ := hp 0
  obtain ⟨p₁, hp₁_cor, hp₁_col⟩ := hp 1
  obtain ⟨p₂, hp₂_cor, hp₂_col⟩ := hp 2
  obtain ⟨p₃, hp₃_cor, hp₃_col⟩ := hp 3

  have hCornerMem : ∀ p : ℕ × ℕ × ℕ, IsCorner i j k p → uPt p ∈ I3 := by
    rintro p ⟨h0, h1, h2⟩
    refine huPt_mem p ?_ ?_ ?_
    · rcases h0 with h | h <;> omega
    · rcases h1 with h | h <;> omega
    · rcases h2 with h | h <;> omega

  have hStepDist : ∀ (a b m : ℕ), (a = m ∨ a = m + 1) → (b = m ∨ b = m + 1) →
      |(a : ℝ) / (M : ℝ) - (b : ℝ) / (M : ℝ)| ≤ 1 / (M : ℝ) := by
    intro a b m ha hb
    rw [← sub_div, abs_div, abs_of_pos hM_pos]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hM_pos)
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> push_cast <;>
      exact abs_le.mpr ⟨by linarith, by linarith⟩

  have hCornerOsc : ∀ p : ℕ × ℕ × ℕ, IsCorner i j k p →
      |Ψ₀ (uPt p₃) - Ψ₀ (uPt p)| < δ / 2 ∧
      |Ψ₁ (uPt p₃) - Ψ₁ (uPt p)| < δ / 2 ∧
      |Ψ₂ (uPt p₃) - Ψ₂ (uPt p)| < δ / 2 := by
    intro p hp_cor
    exact hOsc (uPt p₃) (hCornerMem p₃ hp₃_cor) (uPt p) (hCornerMem p hp_cor)
      (hStepDist p₃.1 p.1 i hp₃_cor.1 hp_cor.1)
      (hStepDist p₃.2.1 p.2.1 j hp₃_cor.2.1 hp_cor.2.1)
      (hStepDist p₃.2.2 p.2.2 k hp₃_cor.2.2 hp_cor.2.2)

  have hp₃_nonneg : 0 ≤ Ψ₀ (uPt p₃) ∧ 0 ≤ Ψ₁ (uPt p₃) ∧ 0 ≤ Ψ₂ (uPt p₃) := by
    dsimp only [col] at hp₃_col
    split_ifs at hp₃_col with h0 h1 h2
    · exact absurd hp₃_col (by decide)
    · exact absurd hp₃_col (by decide)
    · exact absurd hp₃_col (by decide)
    · exact ⟨not_lt.mp h0, not_lt.mp h1, not_lt.mp h2⟩

  have hp₀_neg : Ψ₀ (uPt p₀) < 0 := by
    dsimp only [col] at hp₀_col
    split_ifs at hp₀_col with h0
    · exact h0
    · exact absurd hp₀_col (by decide)
    · exact absurd hp₀_col (by decide)
    · exact absurd hp₀_col (by decide)

  have hp₁_neg : Ψ₁ (uPt p₁) < 0 := by
    dsimp only [col] at hp₁_col
    split_ifs at hp₁_col with h0 h1
    · exact absurd hp₁_col (by decide)
    · exact h1
    · exact absurd hp₁_col (by decide)
    · exact absurd hp₁_col (by decide)

  have hp₂_neg : Ψ₂ (uPt p₂) < 0 := by
    dsimp only [col] at hp₂_col
    split_ifs at hp₂_col with h0 h1 h2
    · exact absurd hp₂_col (by decide)
    · exact absurd hp₂_col (by decide)
    · exact h2
    · exact absurd hp₂_col (by decide)

  have hd0 := (hCornerOsc p₀ hp₀_cor).1
  have hd1 := (hCornerOsc p₁ hp₁_cor).2.1
  have hd2 := (hCornerOsc p₂ hp₂_cor).2.2
  rcases abs_lt.mp hd0 with ⟨_, hd0_hi⟩
  rcases abs_lt.mp hd1 with ⟨_, hd1_hi⟩
  rcases abs_lt.mp hd2 with ⟨_, hd2_hi⟩
  have hlt0 : |Ψ₀ (uPt p₃)| < δ / 2 := abs_lt.mpr ⟨by linarith [hp₃_nonneg.1], by linarith⟩
  have hlt1 : |Ψ₁ (uPt p₃)| < δ / 2 := abs_lt.mpr ⟨by linarith [hp₃_nonneg.2.1], by linarith⟩
  have hlt2 : |Ψ₂ (uPt p₃)| < δ / 2 := abs_lt.mpr ⟨by linarith [hp₃_nonneg.2.2], by linarith⟩
  rcases hΨ_lb (uPt p₃) (hCornerMem p₃ hp₃_cor) with hge0 | hge1 | hge2
  · linarith
  · linarith
  · linarith


theorem neck_prism_circle_cleaning_and_strip_annulus_param (_hTK : PAOrientedToolkitProp)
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
      (∀ z ∈ Y_m, ∀ i : Fin 3, |Φ_m z i - h_tilde_inv z i| < min (η / 64) (1 / 4096))) :
    let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
    let δ_x : ℝ := η / 16
    let R_m : ℝ := (4 * m : ℝ)
    let c_a : ℝ := c₁ - (7 / 4 : ℝ) * δ_x
    let c_b : ℝ := c₁ - (3 / 2 : ℝ) * δ_x
    let c_c : ℝ := c₁ - (11 / 8 : ℝ) * δ_x
    let c_d : ℝ := c₁ - (5 / 4 : ℝ) * δ_x
    (∀ (side : Fin 4) (k : Fin (128 * m - 1)) (K_neck : List AnnTri3),
      let s_k : ℝ := -R_m + ((k.val + 1 : ℕ) : ℝ) / 16
      let p := neckCenter R_m side s_k
      IsSquareTubeAnnulus h_tilde h_tilde_inv c₁ c_a c_b p (1 / 128) (1 / 1024) K_neck →
      ∃ (domTris_n : List AnnTri3) (f_n : R3 → R3),
        IsPAOnTriSurf domTris_n (sqTubeDom c₁ p (1 / 128)) f_n ∧
        Set.InjOn f_n (sqTubeDom c₁ p (1 / 128)) ∧
        f_n '' sqTubeDom c₁ p (1 / 128) = annSurfCarrier K_neck ∧
        (∀ x ∈ sqTubeDom c₁ p (1 / 128), c_b ≤ |x 0| → f_n x = h_tilde x) ∧
        (∀ x ∈ sqTubeDom c₁ p (1 / 128), |x 0| ≤ c_b →
          f_n x ∈ h_tilde '' {u : R3 | |u 0| ≤ c_b}) ∧
        (∀ x ∈ sqTubeDom c₁ p (1 / 128),
          (match side.val with
           | 0 => x 2 = s_k ∧ x 1 = R_m - 1 / 128
           | 1 => x 1 = s_k ∧ x 2 = R_m - 1 / 128
           | 2 => x 2 = s_k ∧ x 1 = -R_m + 1 / 128
           | _ => x 1 = s_k ∧ x 2 = -R_m + 1 / 128) →
          max (|h_tilde_inv (f_n x) 1|) (|h_tilde_inv (f_n x) 2|) < R_m - 7 / 1024) ∧
        (∀ x ∈ sqTubeDom c₁ p (1 / 128),
          (match side.val with
           | 0 => x 2 = s_k ∧ x 1 = R_m + 1 / 128
           | 1 => x 1 = s_k ∧ x 2 = R_m + 1 / 128
           | 2 => x 2 = s_k ∧ x 1 = -R_m - 1 / 128
           | _ => x 1 = s_k ∧ x 2 = -R_m - 1 / 128) →
          R_m + 7 / 1024 < max (|h_tilde_inv (f_n x) 1|) (|h_tilde_inv (f_n x) 2|))) ∧
    (∀ (K_big : List AnnTri3)
      (ε_n : Fin 4 → Fin (128 * m - 1) → ℝ)
      (β_n β_n_inv : Fin 4 → Fin (128 * m - 1) → R3 → R3),
      IsSquareTubeAnnulus h_tilde h_tilde_inv c₁ c_a c_b (0, 0) R_m (1 / 256) K_big →
      (∀ (side : Fin 4) (k : Fin (128 * m - 1)),
        let s_k : ℝ := -R_m + ((k.val + 1 : ℕ) : ℝ) / 16
        let p := neckCenter R_m side s_k
        let ε := ε_n side k
        let C_n := sqTubeShellDom (c₁ + δ_x) p (1 / 128 - ε) (1 / 128 + ε)
        ε ∈ Set.Ioo (0 : ℝ) (1 / 512) ∧
        IsPLHomeoOn C_n (β_n side k '' C_n) (β_n side k) (β_n_inv side k) ∧
        (∀ x ∈ C_n, c_c ≤ |x 0| → β_n side k x = h_tilde x) ∧
        (∀ x ∈ C_n, |x 0| ≤ c_c → |h_tilde_inv (β_n side k x) 0| < c_d) ∧
        β_n side k '' sqTubeShellDom c₁ p (1 / 128 - ε) (1 / 128 + ε) ⊆
          h_tilde '' {u : R3 | |u 0| ≤ c₁ ∧ |u 1 - p.1| < 9 / 1024 ∧ |u 2 - p.2| < 9 / 1024} ∧
        (∀ x ∈ C_n, |x 0| ≤ c₁ →
          (match side.val with
           | 0 => x 2 = s_k ∧ x 1 ≤ R_m - 1 / 128 + ε
           | 1 => x 1 = s_k ∧ x 2 ≤ R_m - 1 / 128 + ε
           | 2 => x 2 = s_k ∧ -R_m + 1 / 128 - ε ≤ x 1
           | _ => x 1 = s_k ∧ -R_m + 1 / 128 - ε ≤ x 2) →
          max (|h_tilde_inv (β_n side k x) 1|) (|h_tilde_inv (β_n side k x) 2|) < R_m - 3 / 512) ∧
        (∀ x ∈ C_n, |x 0| ≤ c₁ →
          (match side.val with
           | 0 => x 2 = s_k ∧ R_m + 1 / 128 - ε ≤ x 1
           | 1 => x 1 = s_k ∧ R_m + 1 / 128 - ε ≤ x 2
           | 2 => x 2 = s_k ∧ x 1 ≤ -R_m - 1 / 128 + ε
           | _ => x 1 = s_k ∧ x 2 ≤ -R_m - 1 / 128 + ε) →
          R_m + 3 / 512 < max (|h_tilde_inv (β_n side k x) 1|) (|h_tilde_inv (β_n side k x) 2|))) →
      ∃ (K_clean domTris_c : List AnnTri3) (f_c : R3 → R3),
        K_clean ≠ [] ∧
        IsOrientedTriSurf2 K_clean ∧
        IsPreconnected (annSurfCarrier K_clean) ∧
        annSurfCarrier K_clean ⊆
          h_tilde '' {u : R3 | |u 0| ≤ c₁ ∧
            R_m - 1 / 32 < max (|u 1|) (|u 2|) ∧ max (|u 1|) (|u 2|) < R_m + 1 / 32} ∧
        IsPAOnTriSurf domTris_c (sqTubeDom c₁ (0, 0) R_m) f_c ∧
        Set.InjOn f_c (sqTubeDom c₁ (0, 0) R_m) ∧
        f_c '' sqTubeDom c₁ (0, 0) R_m = annSurfCarrier K_clean ∧
        (∀ x ∈ sqTubeDom c₁ (0, 0) R_m, c_d ≤ |x 0| → f_c x = h_tilde x) ∧
        (∀ x ∈ sqTubeDom c₁ (0, 0) R_m, |x 0| ≤ c_d →
          f_c x ∈ h_tilde '' {u : R3 | |u 0| ≤ c_d}) ∧
        (∀ x ∈ sqTubeDom c₁ (0, 0) R_m,
          |h_tilde_inv (f_c x) 1 - x 1| ≤ 41 / 512 ∧
          |h_tilde_inv (f_c x) 2 - x 2| ≤ 41 / 512)) :=
by
  classical
  intro c₁ δ_x R_m c_a c_b c_c c_d
  have hSideCases : ∀ s : Fin 4, s.val = 0 ∨ s.val = 1 ∨ s.val = 2 ∨ s.val = 3 := by
    intro s; have := s.isLt; omega
  have hNeckCenter_eval : ∀ (Rm : ℝ) (s : Fin 4) (t : ℝ),
      (s.val = 0 → neckCenter Rm s t = (Rm, t)) ∧
      (s.val = 1 → neckCenter Rm s t = (t, Rm)) ∧
      (s.val = 2 → neckCenter Rm s t = (-Rm, t)) ∧
      (s.val = 3 → neckCenter Rm s t = (t, -Rm)) := by
    intro Rm s t
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hs <;> simp [neckCenter, hs]
  have hη_pos : 0 < η := hη.1
  have hη_lt : η < 1 / 2 := hη.2
  have hδ_pos : 0 < δ_x := by dsimp [δ_x]; linarith
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; linarith
  have hca_pos : 0 < c_a := by dsimp [c_a, c₁, δ_x]; linarith
  have hcd_pos : 0 < c_d := by dsimp [c_d, c₁, δ_x]; linarith
  have hca_lt_cb : c_a < c_b := by dsimp [c_a, c_b]; linarith
  have hcb_lt_cc : c_b < c_c := by dsimp [c_b, c_c]; linarith
  have hcc_lt_cd : c_c < c_d := by dsimp [c_c, c_d]; linarith
  have hcd_lt_c1 : c_d < c₁ := by dsimp [c_d]; linarith
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hRm_ge4 : (4 : ℝ) ≤ R_m := by dsimp [R_m]; linarith
  have hRm_pos : 0 < R_m := by linarith
  have hInj_ht : Function.Injective h_tilde := Function.LeftInverse.injective hLeft_ht
  have hRight_ht_univ : ∀ z ∈ h_tilde '' Set.univ, h_tilde (h_tilde_inv z) = z := by
    rintro z ⟨x, _, rfl⟩
    rw [hLeft_ht]
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hPerimPt0 : ∀ x₀ : ℝ, ∀ p : ℝ × ℝ, ∀ r₀ s : ℝ,
      (sqTubePerimPt x₀ p r₀ s) 0 = x₀ := fun _ _ _ _ => rfl
  have hPerimPt1 : ∀ x₀ : ℝ, ∀ p : ℝ × ℝ, ∀ r₀ s : ℝ,
      (sqTubePerimPt x₀ p r₀ s) 1 = p.1 + (sqPerimParam r₀ s).1 := fun _ _ _ _ => rfl
  have hPerimPt2 : ∀ x₀ : ℝ, ∀ p : ℝ × ℝ, ∀ r₀ s : ℝ,
      (sqTubePerimPt x₀ p r₀ s) 2 = p.2 + (sqPerimParam r₀ s).2 := fun _ _ _ _ => rfl

  have hSqPerim_eval : ∀ {r s : ℝ}, 0 < r → 0 ≤ s → s < 8 * r →
      sqPerimParam r s =
        if s < 2 * r then (r, -r + s)
        else if s < 4 * r then (3 * r - s, r)
        else if s < 6 * r then (-r, 5 * r - s)
        else (-7 * r + s, -r) := by
    intro r s hr hs0 hs8
    have hr_not_le : ¬ r ≤ 0 := not_le.mpr hr
    have h8r_pos : 0 < 8 * r := by linarith
    have hfl : Int.floor (s / (8 * r)) = 0 := by
      rw [Int.floor_eq_iff]
      exact ⟨by simpa using div_nonneg hs0 (le_of_lt h8r_pos),
        by simpa using (div_lt_one h8r_pos).mpr hs8⟩
    unfold sqPerimParam
    rw [if_neg hr_not_le]
    dsimp only
    rw [hfl]
    simp

  have hSqPerim_max : ∀ {r : ℝ} (s : ℝ), 0 < r →
      max (|(sqPerimParam r s).1|) (|(sqPerimParam r s).2|) = r := by
    intro r s hr
    have hr_not_le : ¬ r ≤ 0 := not_le.mpr hr
    have h8r_pos : 0 < 8 * r := by linarith
    unfold sqPerimParam
    rw [if_neg hr_not_le]
    dsimp only
    set u : ℝ := s - 8 * r * (Int.floor (s / (8 * r)) : ℝ)
    have hu_lo : 0 ≤ u := by
      have h1 : (Int.floor (s / (8 * r)) : ℝ) * (8 * r) ≤ s :=
        (le_div_iff₀ h8r_pos).mp (Int.floor_le (s / (8 * r)))
      dsimp only [u]; linarith
    have hu_hi : u < 8 * r := by
      have h1 : s < ((Int.floor (s / (8 * r)) : ℝ) + 1) * (8 * r) :=
        (div_lt_iff₀ h8r_pos).mp (Int.lt_floor_add_one (s / (8 * r)))
      dsimp only [u]; linarith
    split_ifs with h2 h4 h6
    · dsimp only
      rw [abs_of_pos hr]
      exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
    · dsimp only
      rw [abs_of_pos hr]
      exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
    · dsimp only
      rw [abs_neg, abs_of_pos hr]
      exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
    · dsimp only
      rw [abs_neg, abs_of_pos hr]
      exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)

  have hPerimPt_mem_dom : ∀ {c r : ℝ} {x₀ : ℝ} (p : ℝ × ℝ) (s : ℝ),
      0 < r → |x₀| ≤ c → sqTubePerimPt x₀ p r s ∈ sqTubeDom c p r := by
    intro c r x₀ p s hr hx₀
    refine ⟨hx₀, ?_⟩
    rw [hPerimPt1, hPerimPt2, add_sub_cancel_left, add_sub_cancel_left]
    exact hSqPerim_max s hr

  have hSqPerim_period : ∀ {r : ℝ} (s : ℝ), 0 < r →
      sqPerimParam r (s + 8 * r) = sqPerimParam r s := by
    intro r s hr
    have hr_not_le : ¬ r ≤ 0 := not_le.mpr hr
    have h8r_ne : (8 * r : ℝ) ≠ 0 := ne_of_gt (by linarith)
    have hdiv : (s + 8 * r) / (8 * r) = s / (8 * r) + 1 := by
      field_simp [h8r_ne]
    unfold sqPerimParam
    rw [if_neg hr_not_le, if_neg hr_not_le]
    dsimp only
    rw [hdiv, Int.floor_add_one]
    push_cast
    have hsub : s + 8 * r - 8 * r * ((Int.floor (s / (8 * r)) : ℝ) + 1) =
        s - 8 * r * (Int.floor (s / (8 * r)) : ℝ) := by ring
    rw [hsub]

  have hSqPerim_coord : ∀ {r w₁ w₂ : ℝ}, 0 < r → max (|w₁|) (|w₂|) = r →
      0 ≤ (sqPerimCoord w₁ w₂).2 ∧ (sqPerimCoord w₁ w₂).2 < 8 * r ∧
      sqPerimParam r (sqPerimCoord w₁ w₂).2 = (w₁, w₂) := by
    intro r w₁ w₂ hr hmax
    have hr_ne : r ≠ 0 := ne_of_gt hr
    rcases max_le_iff.mp (le_of_eq hmax) with ⟨hw₁_abs, hw₂_abs⟩
    rcases abs_le.mp hw₁_abs with ⟨hw₁_lo, hw₁_hi⟩
    rcases abs_le.mp hw₂_abs with ⟨hw₂_lo, hw₂_hi⟩
    unfold sqPerimCoord
    dsimp only
    rw [hmax, if_neg hr_ne]
    split_ifs with hB1 hB2 hB3
    · rcases hB1 with ⟨rfl, hw₂_lt⟩
      refine ⟨by linarith, by linarith, ?_⟩
      rw [hSqPerim_eval hr (by linarith) (by linarith), if_pos (by linarith)]
      ext <;> dsimp <;> ring
    · rcases hB2 with ⟨rfl, hw₁_gt⟩
      refine ⟨by linarith, by linarith, ?_⟩
      rw [hSqPerim_eval hr (by linarith) (by linarith),
        if_neg (by linarith), if_pos (by linarith)]
      ext <;> dsimp <;> ring
    · rcases hB3 with ⟨hw₁_eq, hw₂_gt⟩
      refine ⟨by linarith, by linarith, ?_⟩
      rw [hSqPerim_eval hr (by linarith) (by linarith),
        if_neg (by linarith), if_neg (by linarith), if_pos (by linarith)]
      ext <;> dsimp <;> linarith
    · have hw₂_eq : w₂ = -r := by
        rcases max_choice (|w₁|) (|w₂|) with hm1 | hm2
        · rw [hm1] at hmax
          rcases (abs_eq (le_of_lt hr)).mp hmax with h1p | h1n
          · exfalso
            rcases lt_or_eq_of_le hw₂_hi with hlt | heq
            · exact hB1 ⟨h1p, hlt⟩
            · exact hB2 ⟨heq, by linarith⟩
          · have hnot : ¬ (-r < w₂) := fun hgt => hB3 ⟨h1n, hgt⟩
            linarith
        · rw [hm2] at hmax
          rcases (abs_eq (le_of_lt hr)).mp hmax with h2p | h2n
          · exfalso
            rcases lt_or_eq_of_le hw₁_lo with hlt | heq
            · exact hB2 ⟨h2p, hlt⟩
            · exact hB3 ⟨heq.symm, by linarith⟩
          · exact h2n
      have hw₁_lt : w₁ < r := by
        rcases lt_or_eq_of_le hw₁_hi with hlt | heq
        · exact hlt
        · exfalso; exact hB1 ⟨heq, by linarith⟩
      refine ⟨by linarith, by linarith, ?_⟩
      rw [hSqPerim_eval hr (by linarith) (by linarith),
        if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
      ext <;> dsimp <;> linarith

  refine ⟨?_, ?_⟩
  · 
    intro side k K_neck s_k p hK_neck
    let c_cut : ℝ := (c_a + c_b) / 2
    let s_0 : ℝ := if side.val = 0 ∨ side.val = 2 then 1 / 128 else 3 / 128
    let s_1 : ℝ := if side.val = 0 ∨ side.val = 2 then 5 / 128 else 7 / 128
    have hccut_pos : 0 < c_cut := by dsimp [c_cut]; linarith
    have hccut_lt_cb : c_cut < c_b := by dsimp [c_cut]; linarith
    have hccut_lt_c1 : c_cut < c₁ := by linarith
    obtain ⟨K_core, domTris_col, g_col, γ₀, γ₁,
        hKne, hOri_K, hConn_K, hChi_K, hSub_K, hPA_col, hInj_col, hUnion_K,
        hEq_cb, hCol_col, hBdry_K, hArc0, hArc1, hDisj01,
        hγ0_bot, hγ0_top, hγ1_bot, hγ1_top, hFoot_bundle⟩ :=
      neck_annulus_clopen_slice_and_collar_shear_bound
        _hTK cut_surf_by_planes_preserves_surf_and_chi
        η hη h_tilde h_tilde_inv Φ_m Y_m cells_Ym m hm
        hCont_ht hOpen_ht hCont_inv hLeft_ht hPA_ht
        hComp_Y hPart_Y hSub_Y hGPA_Φ hY_props side k K_neck hK_neck
    obtain ⟨hArc_in_foot, hArc_out_foot, hCol_in_foot, hCol_out_foot⟩ := hFoot_bundle
    have hs0_lt_s1 : s_0 < s_1 := by
      dsimp only [s_0, s_1]
      split_ifs <;> norm_num
    have hSorted_n : List.IsChain (· < ·) [s_0, s_1] :=
      List.isChain_cons_cons.mpr ⟨hs0_lt_s1, List.isChain_singleton _⟩
    have hValid_sn : ∀ s ∈ ([s_0, s_1] : List ℝ),
        0 < s ∧ s < 8 * (1 / 128 : ℝ) ∧
        s ≠ 2 * (1 / 128 : ℝ) ∧ s ≠ 4 * (1 / 128 : ℝ) ∧ s ≠ 6 * (1 / 128 : ℝ) := by
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs'
      · dsimp only [s_0]; split_ifs <;> norm_num
      · rcases List.mem_singleton.mp hs' with rfl
        dsimp only [s_1]; split_ifs <;> norm_num
    obtain ⟨domTris_n, f_n, hPA_fn, hInj_fn, hImg_fn, hCol_fn, hCore_fn, hSeam_fn, _⟩ :=
      multi_arc_winding_slit_annulus_strip_param
        comb_disk2_square_pl_param cut_surf_by_planes_preserves_surf_and_chi
        c_cut c₁ p (1 / 128) h_tilde h_tilde_inv g_col K_core domTris_col
        [s_0, s_1] [γ₀, γ₁]
        hccut_pos hccut_lt_c1 (by norm_num)
        hCont_ht hCont_inv hLeft_ht
        hKne hOri_K hConn_K hChi_K hSub_K
        hPA_col hInj_col hCol_col hBdry_K
        (by simp) rfl hSorted_n hValid_sn
        (by
          intro i hi
          fin_cases i
          · exact ⟨hArc0, hγ0_bot, hγ0_top⟩
          · exact ⟨hArc1, hγ1_bot, hγ1_top⟩)
        (by
          intro i j hij
          fin_cases i <;> fin_cases j
          · exact absurd rfl hij
          · exact hDisj01
          · exact hDisj01.symm
          · exact absurd rfl hij)
    have hPerim_s0 : ∀ x₀ : ℝ,
        sqTubePerimPt x₀ p (1 / 128) s_0 =
          if side.val = 0 ∨ side.val = 2 then
            BraidClosure.mkR3 x₀ (p.1 + 1 / 128) p.2
          else
            BraidClosure.mkR3 x₀ p.1 (p.2 + 1 / 128) := by
      intro x₀
      by_cases h02 : side.val = 0 ∨ side.val = 2
      · have hs0_eq : s_0 = 1 / 128 := if_pos h02
        rw [if_pos h02, hs0_eq]
        ext j
        fin_cases j
        · rfl
        · change p.1 + (sqPerimParam (1 / 128) (1 / 128)).1 = p.1 + 1 / 128
          rw [hSqPerim_eval (by norm_num) (by norm_num) (by norm_num), if_pos (by norm_num)]
        · change p.2 + (sqPerimParam (1 / 128) (1 / 128)).2 = p.2
          rw [hSqPerim_eval (by norm_num) (by norm_num) (by norm_num), if_pos (by norm_num)]
          ring
      · have hs0_eq : s_0 = 3 / 128 := if_neg h02
        rw [if_neg h02, hs0_eq]
        ext j
        fin_cases j
        · rfl
        · change p.1 + (sqPerimParam (1 / 128) (3 / 128)).1 = p.1
          rw [hSqPerim_eval (by norm_num) (by norm_num) (by norm_num),
            if_neg (by norm_num), if_pos (by norm_num)]
          ring
        · change p.2 + (sqPerimParam (1 / 128) (3 / 128)).2 = p.2 + 1 / 128
          rw [hSqPerim_eval (by norm_num) (by norm_num) (by norm_num),
            if_neg (by norm_num), if_pos (by norm_num)]
    have hPerim_s1 : ∀ x₀ : ℝ,
        sqTubePerimPt x₀ p (1 / 128) s_1 =
          if side.val = 0 ∨ side.val = 2 then
            BraidClosure.mkR3 x₀ (p.1 - 1 / 128) p.2
          else
            BraidClosure.mkR3 x₀ p.1 (p.2 - 1 / 128) := by
      intro x₀
      by_cases h02 : side.val = 0 ∨ side.val = 2
      · have hs1_eq : s_1 = 5 / 128 := if_pos h02
        rw [if_pos h02, hs1_eq]
        ext j
        fin_cases j
        · rfl
        · change p.1 + (sqPerimParam (1 / 128) (5 / 128)).1 = p.1 - 1 / 128
          rw [hSqPerim_eval (by norm_num) (by norm_num) (by norm_num),
            if_neg (by norm_num), if_neg (by norm_num), if_pos (by norm_num)]
          ring
        · change p.2 + (sqPerimParam (1 / 128) (5 / 128)).2 = p.2
          rw [hSqPerim_eval (by norm_num) (by norm_num) (by norm_num),
            if_neg (by norm_num), if_neg (by norm_num), if_pos (by norm_num)]
          ring
      · have hs1_eq : s_1 = 7 / 128 := if_neg h02
        rw [if_neg h02, hs1_eq]
        ext j
        fin_cases j
        · rfl
        · change p.1 + (sqPerimParam (1 / 128) (7 / 128)).1 = p.1
          rw [hSqPerim_eval (by norm_num) (by norm_num) (by norm_num),
            if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num)]
          ring
        · change p.2 + (sqPerimParam (1 / 128) (7 / 128)).2 = p.2 - 1 / 128
          rw [hSqPerim_eval (by norm_num) (by norm_num) (by norm_num),
            if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num)]
          ring
    refine ⟨domTris_n, f_n, hPA_fn, hInj_fn, hImg_fn.trans hUnion_K, ?_, ?_, ?_, ?_⟩
    · intro x hx hge_cb
      rw [hCol_fn x hx (by linarith), hEq_cb x hx hge_cb]
    · intro x hx hle_cb
      rcases le_total (|x 0|) c_cut with hle_cut | hge_cut
      · rcases hSub_K (hCore_fn x hx hle_cut) with ⟨u, ⟨hu0, _⟩, hEq_u⟩
        refine ⟨u, ?_, hEq_u⟩
        dsimp only [Set.mem_setOf_eq]
        dsimp [c_cut, c_b, c_a, c₁, δ_x] at hu0 hccut_lt_cb ⊢
        linarith
      · rw [hCol_fn x hx hge_cut]
        rcases hCol_col x hx hge_cut with ⟨u, ⟨hu0, _⟩, hEq_u⟩
        refine ⟨u, ?_, hEq_u⟩
        change |u 0| ≤ c_b
        rw [hu0]
        exact hle_cb
    · intro x hx hFoot
      rcases le_total c_cut (|x 0|) with hge_cut | hle_cut
      · rw [hCol_fn x hx hge_cut]
        exact hCol_in_foot x hx hge_cut hFoot
      · have hx0_Icc : x 0 ∈ Set.Icc (-c_cut) c_cut := abs_le.mp hle_cut
        apply hArc_in_foot
        rcases hSideCases side with hs | hs | hs | hs
        · have hp_eq : p = (R_m, s_k) := (hNeckCenter_eval R_m side s_k).1 hs
          rw [hs] at hFoot ⊢
          dsimp only at hFoot
          have hx_eq : x = sqTubePerimPt (x 0) p (1 / 128) s_1 := by
            rw [hPerim_s1 (x 0), if_pos (Or.inl hs), hp_eq]
            ext j; fin_cases j <;> simp [BraidClosure.mkR3, hFoot.1, hFoot.2]
          rw [hx_eq]
          simpa using hSeam_fn ⟨1, by simp⟩ (by simp) (x 0) hx0_Icc
        · have hp_eq : p = (s_k, R_m) := (hNeckCenter_eval R_m side s_k).2.1 hs
          rw [hs] at hFoot ⊢
          dsimp only at hFoot
          have hx_eq : x = sqTubePerimPt (x 0) p (1 / 128) s_1 := by
            rw [hPerim_s1 (x 0), if_neg (by rw [hs]; decide), hp_eq]
            ext j; fin_cases j <;> simp [BraidClosure.mkR3, hFoot.1, hFoot.2]
          rw [hx_eq]
          simpa using hSeam_fn ⟨1, by simp⟩ (by simp) (x 0) hx0_Icc
        · have hp_eq : p = (-R_m, s_k) := (hNeckCenter_eval R_m side s_k).2.2.1 hs
          rw [hs] at hFoot ⊢
          dsimp only at hFoot
          have hx_eq : x = sqTubePerimPt (x 0) p (1 / 128) s_0 := by
            rw [hPerim_s0 (x 0), if_pos (Or.inr hs), hp_eq]
            ext j; fin_cases j <;> simp [BraidClosure.mkR3, hFoot.1, hFoot.2]
          rw [hx_eq]
          simpa using hSeam_fn ⟨0, by simp⟩ (by simp) (x 0) hx0_Icc
        · have hp_eq : p = (s_k, -R_m) := (hNeckCenter_eval R_m side s_k).2.2.2 hs
          rw [hs] at hFoot ⊢
          dsimp only at hFoot
          have hx_eq : x = sqTubePerimPt (x 0) p (1 / 128) s_0 := by
            rw [hPerim_s0 (x 0), if_neg (by rw [hs]; decide), hp_eq]
            ext j; fin_cases j <;> simp [BraidClosure.mkR3, hFoot.1, hFoot.2]
          rw [hx_eq]
          simpa using hSeam_fn ⟨0, by simp⟩ (by simp) (x 0) hx0_Icc
    · intro x hx hFoot
      rcases le_total c_cut (|x 0|) with hge_cut | hle_cut
      · rw [hCol_fn x hx hge_cut]
        exact hCol_out_foot x hx hge_cut hFoot
      · have hx0_Icc : x 0 ∈ Set.Icc (-c_cut) c_cut := abs_le.mp hle_cut
        apply hArc_out_foot
        rcases hSideCases side with hs | hs | hs | hs
        · have hp_eq : p = (R_m, s_k) := (hNeckCenter_eval R_m side s_k).1 hs
          rw [hs] at hFoot ⊢
          dsimp only at hFoot
          have hx_eq : x = sqTubePerimPt (x 0) p (1 / 128) s_0 := by
            rw [hPerim_s0 (x 0), if_pos (Or.inl hs), hp_eq]
            ext j; fin_cases j <;> simp [BraidClosure.mkR3, hFoot.1, hFoot.2]
          rw [hx_eq]
          simpa using hSeam_fn ⟨0, by simp⟩ (by simp) (x 0) hx0_Icc
        · have hp_eq : p = (s_k, R_m) := (hNeckCenter_eval R_m side s_k).2.1 hs
          rw [hs] at hFoot ⊢
          dsimp only at hFoot
          have hx_eq : x = sqTubePerimPt (x 0) p (1 / 128) s_0 := by
            rw [hPerim_s0 (x 0), if_neg (by rw [hs]; decide), hp_eq]
            ext j; fin_cases j <;> simp [BraidClosure.mkR3, hFoot.1, hFoot.2]
          rw [hx_eq]
          simpa using hSeam_fn ⟨0, by simp⟩ (by simp) (x 0) hx0_Icc
        · have hp_eq : p = (-R_m, s_k) := (hNeckCenter_eval R_m side s_k).2.2.1 hs
          rw [hs] at hFoot ⊢
          dsimp only at hFoot
          have hx_eq : x = sqTubePerimPt (x 0) p (1 / 128) s_1 := by
            rw [hPerim_s1 (x 0), if_pos (Or.inr hs), hp_eq]
            ext j; fin_cases j <;> simp [BraidClosure.mkR3, hFoot.1, hFoot.2]
          rw [hx_eq]
          simpa using hSeam_fn ⟨1, by simp⟩ (by simp) (x 0) hx0_Icc
        · have hp_eq : p = (s_k, -R_m) := (hNeckCenter_eval R_m side s_k).2.2.2 hs
          rw [hs] at hFoot ⊢
          dsimp only at hFoot
          have hx_eq : x = sqTubePerimPt (x 0) p (1 / 128) s_1 := by
            rw [hPerim_s1 (x 0), if_neg (by rw [hs]; decide), hp_eq]
            ext j; fin_cases j <;> simp [BraidClosure.mkR3, hFoot.1, hFoot.2]
          rw [hx_eq]
          simpa using hSeam_fn ⟨1, by simp⟩ (by simp) (x 0) hx0_Icc
  · 
    intro K_big ε_n β_n β_n_inv hK_big hNeck
    obtain ⟨K_clean, K_core, domTris_col, t_cut, Δ_map, γs,
        hKcl_ne, hOri_Kcl, hConn_Kcl, hSub_Kcl,
        hKco_ne, hOri_Kco, hConn_Kco, hChi_Kco, hSub_Kco,
        hPA_col, hUnion_Kcl, hBdry_Kco, hLen_γs,
        hΔ_props, hArc_props, hReroute⟩ :=
      prism_blister_cleaning_and_collar_reroute
        _hTK planar_polygon_schoenflies_and_extruded_bicone.2.2.1
        cut_surf_by_planes_preserves_surf_and_chi
        oriented_tri_surf_bdry_cycles_and_genus_parity
        η hη h_tilde h_tilde_inv Φ_m Y_m cells_Ym m hm
        hCont_ht hOpen_ht hCont_inv hLeft_ht hPA_ht
        hComp_Y hPart_Y hSub_Y hGPA_Φ hY_props
        K_big ε_n β_n β_n_inv hK_big hNeck

    let M : ℕ := 128 * m - 1
    have hM_ge127 : 127 ≤ M := by dsimp [M]; omega
    have h4M_ge2 : 2 ≤ 4 * M := by omega
    have hM_add1 : (M : ℝ) + 1 = 128 * (m : ℝ) := by
      have h_nat : (128 * m - 1 : ℕ) + 1 = 128 * m := by omega
      have h_cast : (((128 * m - 1 : ℕ) + 1 : ℕ) : ℝ) = ((128 * m : ℕ) : ℝ) := by
        exact_mod_cast h_nat
      dsimp only [M]
      push_cast at h_cast ⊢
      linarith

    let skFn : Fin M → ℝ := fun k => -R_m + ((k.val + 1 : ℕ) : ℝ) / 16
    let rtFn : Fin 4 → Fin M → ℝ := fun s k => 1 / 128 + ε_n s k * t_cut s k
    let sCutFn : Fin (4 * M) → ℝ := fun i =>
      let idx := perimNeckAt m i
      neckCutPerimVal R_m idx.1 (skFn idx.2) (rtFn idx.1 idx.2)
    let s_cuts : List ℝ := List.ofFn sCutFn

    have hSk_bounds : ∀ k : Fin M, -R_m + 1 / 16 ≤ skFn k ∧ skFn k ≤ R_m - 1 / 16 := by
      intro k
      have hk1 : (1 : ℝ) ≤ ((k.val + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k.val + 1)
      have hkM : ((k.val + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by have := k.isLt; omega : k.val + 1 ≤ M)
      dsimp only [skFn, R_m]
      exact ⟨by linarith, by linarith⟩

    have hSk_diff : ∀ k₁ k₂ : Fin M,
        skFn k₂ - skFn k₁ = (((k₂.val : ℝ) - (k₁.val : ℝ)) / 16) := by
      intro k₁ k₂
      dsimp only [skFn]
      push_cast
      ring

    have hRt_bounds : ∀ (s : Fin 4) (k : Fin M),
        7 / 1024 < rtFn s k ∧ rtFn s k < 9 / 1024 := by
      intro s k
      have hε : ε_n s k ∈ Set.Ioo (0 : ℝ) (1 / 512) := (hNeck s k).1
      have ht : t_cut s k ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) := (hΔ_props s k).1
      rcases hε with ⟨hε0, hε1⟩
      rcases ht with ⟨ht0, ht1⟩
      dsimp only [rtFn]
      exact ⟨by nlinarith, by nlinarith⟩

    have hPerimNeck_blocks : ∀ i : Fin (4 * M),
        (∀ h0 : i.val < M,
          perimNeckAt m i = (⟨0, by decide⟩, ⟨i.val, h0⟩) ∧
          0 < sCutFn i ∧ sCutFn i < 2 * R_m) ∧
        (∀ (hge1 : M ≤ i.val) (hlt2 : i.val < 2 * M),
          perimNeckAt m i = (⟨1, by decide⟩, ⟨2 * M - 1 - i.val, by omega⟩) ∧
          2 * R_m < sCutFn i ∧ sCutFn i < 4 * R_m) ∧
        (∀ (hge2 : 2 * M ≤ i.val) (hlt3 : i.val < 3 * M),
          perimNeckAt m i = (⟨2, by decide⟩, ⟨3 * M - 1 - i.val, by omega⟩) ∧
          4 * R_m < sCutFn i ∧ sCutFn i < 6 * R_m) ∧
        (∀ hge3 : 3 * M ≤ i.val,
          perimNeckAt m i = (⟨3, by decide⟩, ⟨i.val - 3 * M, by have := i.isLt; omega⟩) ∧
          6 * R_m < sCutFn i ∧ sCutFn i < 8 * R_m) := by
      intro i
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h0
        have hp : perimNeckAt m i = (⟨0, by decide⟩, ⟨i.val, h0⟩) := by
          unfold perimNeckAt; dsimp only; rw [dif_pos h0]
        refine ⟨hp, ?_⟩
        dsimp only [sCutFn]; rw [hp]; unfold neckCutPerimVal; simp only [↓reduceIte]
        have hsk := hSk_bounds ⟨i.val, h0⟩
        have hrt := hRt_bounds ⟨0, by decide⟩ ⟨i.val, h0⟩
        exact ⟨by linarith, by linarith⟩
      · intro hge1 hlt2
        have hnot0 : ¬ i.val < M := not_lt.mpr hge1
        have hp : perimNeckAt m i = (⟨1, by decide⟩, ⟨2 * M - 1 - i.val, by omega⟩) := by
          unfold perimNeckAt; dsimp only; rw [dif_neg hnot0, dif_pos hlt2]
        refine ⟨hp, ?_⟩
        dsimp only [sCutFn]; rw [hp]; unfold neckCutPerimVal
        simp only [show ¬ (1 : ℕ) = 0 by decide, ↓reduceIte]
        have hsk := hSk_bounds ⟨2 * M - 1 - i.val, by omega⟩
        have hrt := hRt_bounds ⟨1, by decide⟩ ⟨2 * M - 1 - i.val, by omega⟩
        exact ⟨by linarith, by linarith⟩
      · intro hge2 hlt3
        have hnot0 : ¬ i.val < M := by omega
        have hnot1 : ¬ i.val < 2 * M := not_lt.mpr hge2
        have hp : perimNeckAt m i = (⟨2, by decide⟩, ⟨3 * M - 1 - i.val, by omega⟩) := by
          unfold perimNeckAt; dsimp only; rw [dif_neg hnot0, dif_neg hnot1, dif_pos hlt3]
        refine ⟨hp, ?_⟩
        dsimp only [sCutFn]; rw [hp]; unfold neckCutPerimVal
        simp only [show ¬ (2 : ℕ) = 0 by decide, show ¬ (2 : ℕ) = 1 by decide, ↓reduceIte]
        have hsk := hSk_bounds ⟨3 * M - 1 - i.val, by omega⟩
        have hrt := hRt_bounds ⟨2, by decide⟩ ⟨3 * M - 1 - i.val, by omega⟩
        exact ⟨by linarith, by linarith⟩
      · intro hge3
        have hnot0 : ¬ i.val < M := by omega
        have hnot1 : ¬ i.val < 2 * M := by omega
        have hnot2 : ¬ i.val < 3 * M := not_lt.mpr hge3
        have hp : perimNeckAt m i = (⟨3, by decide⟩, ⟨i.val - 3 * M, by have := i.isLt; omega⟩) := by
          unfold perimNeckAt; dsimp only; rw [dif_neg hnot0, dif_neg hnot1, dif_neg hnot2]
        refine ⟨hp, ?_⟩
        dsimp only [sCutFn]; rw [hp]; unfold neckCutPerimVal
        simp only [show ¬ (3 : ℕ) = 0 by decide, show ¬ (3 : ℕ) = 1 by decide,
          show ¬ (3 : ℕ) = 2 by decide, ↓reduceIte]
        have hsk := hSk_bounds ⟨i.val - 3 * M, by have := i.isLt; omega⟩
        have hrt := hRt_bounds ⟨3, by decide⟩ ⟨i.val - 3 * M, by have := i.isLt; omega⟩
        exact ⟨by linarith, by linarith⟩

    have hStrictMono_sCut : StrictMono sCutFn := by
      intro i j hij
      have hlt_val : i.val < j.val := hij
      obtain ⟨hB0_i, hB1_i, hB2_i, hB3_i⟩ := hPerimNeck_blocks i
      obtain ⟨hB0_j, hB1_j, hB2_j, hB3_j⟩ := hPerimNeck_blocks j
      by_cases hi0 : i.val < M
      · by_cases hj0 : j.val < M
        · obtain ⟨hpi, _⟩ := hB0_i hi0
          obtain ⟨hpj, _⟩ := hB0_j hj0
          dsimp only [sCutFn]; rw [hpi, hpj]; unfold neckCutPerimVal; simp only [↓reduceIte]
          have hk_diff := hSk_diff ⟨i.val, hi0⟩ ⟨j.val, hj0⟩
          have hk_ge1 : (1 : ℝ) ≤ (j.val : ℝ) - (i.val : ℝ) := by
            have : i.val + 1 ≤ j.val := hlt_val
            have hc : ((i.val + 1 : ℕ) : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast this
            push_cast at hc; linarith
          have hrt_i := hRt_bounds ⟨0, by decide⟩ ⟨i.val, hi0⟩
          have hrt_j := hRt_bounds ⟨0, by decide⟩ ⟨j.val, hj0⟩
          dsimp only at hk_diff
          linarith
        · by_cases hj1 : j.val < 2 * M
          · linarith [(hB0_i hi0).2.2, (hB1_j (not_lt.mp hj0) hj1).2.1]
          · by_cases hj2 : j.val < 3 * M
            · linarith [(hB0_i hi0).2.2, (hB2_j (not_lt.mp hj1) hj2).2.1]
            · linarith [(hB0_i hi0).2.2, (hB3_j (not_lt.mp hj2)).2.1]
      · by_cases hi1 : i.val < 2 * M
        · by_cases hj1 : j.val < 2 * M
          · obtain ⟨hpi, _⟩ := hB1_i (not_lt.mp hi0) hi1
            obtain ⟨hpj, _⟩ := hB1_j (by omega) hj1
            dsimp only [sCutFn]; rw [hpi, hpj]; unfold neckCutPerimVal
            simp only [show ¬ (1 : ℕ) = 0 by decide, ↓reduceIte]
            have hk_diff := hSk_diff ⟨2 * M - 1 - j.val, by omega⟩ ⟨2 * M - 1 - i.val, by omega⟩
            have hk_ge1 : (1 : ℝ) ≤ ((2 * M - 1 - i.val : ℕ) : ℝ) - ((2 * M - 1 - j.val : ℕ) : ℝ) := by
              have : (2 * M - 1 - j.val) + 1 ≤ 2 * M - 1 - i.val := by omega
              have hc : (((2 * M - 1 - j.val : ℕ) + 1 : ℕ) : ℝ) ≤ ((2 * M - 1 - i.val : ℕ) : ℝ) := by
                exact_mod_cast this
              push_cast at hc; linarith
            have hrt_i := hRt_bounds ⟨1, by decide⟩ ⟨2 * M - 1 - i.val, by omega⟩
            have hrt_j := hRt_bounds ⟨1, by decide⟩ ⟨2 * M - 1 - j.val, by omega⟩
            dsimp only at hk_diff
            linarith
          · by_cases hj2 : j.val < 3 * M
            · linarith [(hB1_i (not_lt.mp hi0) hi1).2.2, (hB2_j (not_lt.mp hj1) hj2).2.1]
            · linarith [(hB1_i (not_lt.mp hi0) hi1).2.2, (hB3_j (not_lt.mp hj2)).2.1]
        · by_cases hi2 : i.val < 3 * M
          · by_cases hj2 : j.val < 3 * M
            · obtain ⟨hpi, _⟩ := hB2_i (not_lt.mp hi1) hi2
              obtain ⟨hpj, _⟩ := hB2_j (by omega) hj2
              dsimp only [sCutFn]; rw [hpi, hpj]; unfold neckCutPerimVal
              simp only [show ¬ (2 : ℕ) = 0 by decide, show ¬ (2 : ℕ) = 1 by decide, ↓reduceIte]
              have hk_diff := hSk_diff ⟨3 * M - 1 - j.val, by omega⟩ ⟨3 * M - 1 - i.val, by omega⟩
              have hk_ge1 : (1 : ℝ) ≤ ((3 * M - 1 - i.val : ℕ) : ℝ) - ((3 * M - 1 - j.val : ℕ) : ℝ) := by
                have : (3 * M - 1 - j.val) + 1 ≤ 3 * M - 1 - i.val := by omega
                have hc : (((3 * M - 1 - j.val : ℕ) + 1 : ℕ) : ℝ) ≤ ((3 * M - 1 - i.val : ℕ) : ℝ) := by
                  exact_mod_cast this
                push_cast at hc; linarith
              have hrt_i := hRt_bounds ⟨2, by decide⟩ ⟨3 * M - 1 - i.val, by omega⟩
              have hrt_j := hRt_bounds ⟨2, by decide⟩ ⟨3 * M - 1 - j.val, by omega⟩
              dsimp only at hk_diff
              linarith
            · linarith [(hB2_i (not_lt.mp hi1) hi2).2.2, (hB3_j (not_lt.mp hj2)).2.1]
          · obtain ⟨hpi, _⟩ := hB3_i (not_lt.mp hi2)
            obtain ⟨hpj, _⟩ := hB3_j (by omega)
            dsimp only [sCutFn]; rw [hpi, hpj]; unfold neckCutPerimVal
            simp only [show ¬ (3 : ℕ) = 0 by decide, show ¬ (3 : ℕ) = 1 by decide,
              show ¬ (3 : ℕ) = 2 by decide, ↓reduceIte]
            have hk_diff := hSk_diff ⟨i.val - 3 * M, by have := i.isLt; omega⟩
              ⟨j.val - 3 * M, by have := j.isLt; omega⟩
            have hk_ge1 : (1 : ℝ) ≤ ((j.val - 3 * M : ℕ) : ℝ) - ((i.val - 3 * M : ℕ) : ℝ) := by
              have : (i.val - 3 * M) + 1 ≤ j.val - 3 * M := by omega
              have hc : (((i.val - 3 * M : ℕ) + 1 : ℕ) : ℝ) ≤ ((j.val - 3 * M : ℕ) : ℝ) := by
                exact_mod_cast this
              push_cast at hc; linarith
            have hrt_i := hRt_bounds ⟨3, by decide⟩ ⟨i.val - 3 * M, by have := i.isLt; omega⟩
            have hrt_j := hRt_bounds ⟨3, by decide⟩ ⟨j.val - 3 * M, by have := j.isLt; omega⟩
            dsimp only at hk_diff
            linarith

    have hSorted_c : List.IsChain (· < ·) s_cuts := by
      dsimp only [s_cuts]
      rw [List.isChain_ofFn]
      intro i hi
      exact hStrictMono_sCut (by simp)

    have hValid_sc : ∀ s ∈ s_cuts,
        0 < s ∧ s < 8 * R_m ∧ s ≠ 2 * R_m ∧ s ≠ 4 * R_m ∧ s ≠ 6 * R_m := by
      intro s hs
      rcases List.mem_ofFn.mp hs with ⟨i, rfl⟩
      obtain ⟨hB0, hB1, hB2, hB3⟩ := hPerimNeck_blocks i
      by_cases h0 : i.val < M
      · obtain ⟨_, hlo, hhi⟩ := hB0 h0
        exact ⟨hlo, by linarith, by linarith, by linarith, by linarith⟩
      · by_cases h1 : i.val < 2 * M
        · obtain ⟨_, hlo, hhi⟩ := hB1 (not_lt.mp h0) h1
          exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
        · by_cases h2 : i.val < 3 * M
          · obtain ⟨_, hlo, hhi⟩ := hB2 (not_lt.mp h1) h2
            exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
          · obtain ⟨_, hlo, hhi⟩ := hB3 (not_lt.mp h2)
            exact ⟨by linarith, hhi, by linarith, by linarith, by linarith⟩

    have hInj_perimNeck : Function.Injective (perimNeckAt m) := by
      intro i j hij
      obtain ⟨hB0_i, hB1_i, hB2_i, hB3_i⟩ := hPerimNeck_blocks i
      obtain ⟨hB0_j, hB1_j, hB2_j, hB3_j⟩ := hPerimNeck_blocks j
      have h1 : (perimNeckAt m i).1.val = (perimNeckAt m j).1.val :=
        congrArg (fun q => q.1.val) hij
      have h2 : (perimNeckAt m i).2.val = (perimNeckAt m j).2.val :=
        congrArg (fun q => q.2.val) hij
      by_cases hi0 : i.val < M <;> by_cases hj0 : j.val < M
      · rw [(hB0_i hi0).1, (hB0_j hj0).1] at h2; exact Fin.ext h2
      · exfalso
        rw [(hB0_i hi0).1] at h1
        by_cases hj1 : j.val < 2 * M
        · rw [(hB1_j (not_lt.mp hj0) hj1).1] at h1; simp at h1
        · by_cases hj2 : j.val < 3 * M
          · rw [(hB2_j (not_lt.mp hj1) hj2).1] at h1; simp at h1
          · rw [(hB3_j (not_lt.mp hj2)).1] at h1; simp at h1
      · exfalso
        rw [(hB0_j hj0).1] at h1
        by_cases hi1 : i.val < 2 * M
        · rw [(hB1_i (not_lt.mp hi0) hi1).1] at h1; simp at h1
        · by_cases hi2 : i.val < 3 * M
          · rw [(hB2_i (not_lt.mp hi1) hi2).1] at h1; simp at h1
          · rw [(hB3_i (not_lt.mp hi2)).1] at h1; simp at h1
      · by_cases hi1 : i.val < 2 * M <;> by_cases hj1 : j.val < 2 * M
        · rw [(hB1_i (not_lt.mp hi0) hi1).1, (hB1_j (not_lt.mp hj0) hj1).1] at h2
          dsimp only at h2; exact Fin.ext (by omega)
        · exfalso
          rw [(hB1_i (not_lt.mp hi0) hi1).1] at h1
          by_cases hj2 : j.val < 3 * M
          · rw [(hB2_j (not_lt.mp hj1) hj2).1] at h1; simp at h1
          · rw [(hB3_j (not_lt.mp hj2)).1] at h1; simp at h1
        · exfalso
          rw [(hB1_j (not_lt.mp hj0) hj1).1] at h1
          by_cases hi2 : i.val < 3 * M
          · rw [(hB2_i (not_lt.mp hi1) hi2).1] at h1; simp at h1
          · rw [(hB3_i (not_lt.mp hi2)).1] at h1; simp at h1
        · by_cases hi2 : i.val < 3 * M <;> by_cases hj2 : j.val < 3 * M
          · rw [(hB2_i (not_lt.mp hi1) hi2).1, (hB2_j (not_lt.mp hj1) hj2).1] at h2
            dsimp only at h2; exact Fin.ext (by omega)
          · exfalso
            rw [(hB2_i (not_lt.mp hi1) hi2).1, (hB3_j (not_lt.mp hj2)).1] at h1
            simp at h1
          · exfalso
            rw [(hB3_i (not_lt.mp hi2)).1, (hB2_j (not_lt.mp hj1) hj2).1] at h1
            simp at h1
          · rw [(hB3_i (not_lt.mp hi2)).1, (hB3_j (not_lt.mp hj2)).1] at h2
            dsimp only at h2
            have := i.isLt; have := j.isLt
            exact Fin.ext (by omega)

    have hNeckBoxes_disj : ∀ (idx₁ idx₂ : Fin 4 × Fin M), idx₁ ≠ idx₂ →
        let p₁ := neckCenter R_m idx₁.1 (skFn idx₁.2)
        let p₂ := neckCenter R_m idx₂.1 (skFn idx₂.2)
        Disjoint
          (h_tilde '' {u : R3 | |u 0| ≤ c₁ ∧ |u 1 - p₁.1| < 9 / 1024 ∧ |u 2 - p₁.2| < 9 / 1024})
          (h_tilde '' {u : R3 | |u 0| ≤ c₁ ∧ |u 1 - p₂.1| < 9 / 1024 ∧ |u 2 - p₂.2| < 9 / 1024}) := by
      intro ⟨s₁, k₁⟩ ⟨s₂, k₂⟩ hne
      dsimp only
      rw [Set.disjoint_left]
      rintro y ⟨u₁, ⟨_, h1a, h1b⟩, rfl⟩ ⟨u₂, ⟨_, h2a, h2b⟩, hEq⟩
      have hu_eq : u₁ = u₂ := hInj_ht hEq.symm
      subst hu_eq
      have hsk1 := hSk_bounds k₁
      have hsk2 := hSk_bounds k₂
      rcases abs_lt.mp h1a with ⟨h1a_lo, h1a_hi⟩
      rcases abs_lt.mp h1b with ⟨h1b_lo, h1b_hi⟩
      rcases abs_lt.mp h2a with ⟨h2a_lo, h2a_hi⟩
      rcases abs_lt.mp h2b with ⟨h2b_lo, h2b_hi⟩
      by_cases hs_eq : s₁ = s₂
      · subst hs_eq
        have hk_ne : k₁.val ≠ k₂.val := fun hk => hne (Prod.ext rfl (Fin.ext hk))
        have hk_gap : (1 / 16 : ℝ) ≤ |skFn k₁ - skFn k₂| := by
          rcases lt_or_gt_of_ne hk_ne with hlt | hgt
          · have hd := hSk_diff k₁ k₂
            have h1 : (1 : ℝ) ≤ (k₂.val : ℝ) - (k₁.val : ℝ) := by
              have hc : ((k₁.val + 1 : ℕ) : ℝ) ≤ (k₂.val : ℝ) := by exact_mod_cast hlt
              push_cast at hc; linarith
            rw [abs_sub_comm, hd, abs_of_pos (by linarith)]
            linarith
          · have hd := hSk_diff k₂ k₁
            have h1 : (1 : ℝ) ≤ (k₁.val : ℝ) - (k₂.val : ℝ) := by
              have hc : ((k₂.val + 1 : ℕ) : ℝ) ≤ (k₁.val : ℝ) := by exact_mod_cast hgt
              push_cast at hc; linarith
            rw [hd, abs_of_pos (by linarith)]
            linarith
        have h_close : |skFn k₁ - skFn k₂| ≤ 18 / 1024 := by
          rcases hSideCases s₁ with hs₁ | hs₁ | hs₁ | hs₁ <;>
            simp only [neckCenter, hs₁] at h1a_lo h1a_hi h1b_lo h1b_hi h2a_lo h2a_hi h2b_lo h2b_hi <;>
            exact abs_le.mpr ⟨by linarith, by linarith⟩
        linarith
      · rcases hSideCases s₁ with hs₁ | hs₁ | hs₁ | hs₁ <;>
          rcases hSideCases s₂ with hs₂ | hs₂ | hs₂ | hs₂ <;>
          try exact hs_eq (Fin.ext (hs₁.trans hs₂.symm))
        all_goals
          simp only [neckCenter, hs₁, hs₂] at h1a_lo h1a_hi h1b_lo h1b_hi h2a_lo h2a_hi h2b_lo h2b_hi
          linarith

    have hLen_scuts : s_cuts.length = 4 * M := List.length_ofFn

    have hChain_in_box : ∀ (i : Fin (4 * M)) (hi : i.val < γs.length),
        let idx := perimNeckAt m i
        let p := neckCenter R_m idx.1 (skFn idx.2)
        polyChain3D (γs[i.val]'hi) ⊆
          h_tilde '' {u : R3 | |u 0| ≤ c₁ ∧ |u 1 - p.1| < 9 / 1024 ∧ |u 2 - p.2| < 9 / 1024} := by
      intro i hi idx p y hy
      have hInter := (hArc_props i hi).1
      have hy_in_Δ : y ∈ Δ_map idx.1 idx.2 '' (Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1) := by
        have hy' : y ∈ annSurfCarrier K_core ∩
            (Δ_map idx.1 idx.2 '' (Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1)) := by
          rwa [hInter]
        exact hy'.2
      exact (hΔ_props idx.1 idx.2).2.2.1 hy_in_Δ

    obtain ⟨domTris_c, f_c, hPA_fc, hInj_fc, hImg_fc, hCol_fc, hCore_fc, _, hStrip_fc⟩ :=
      multi_arc_winding_slit_annulus_strip_param
        comb_disk2_square_pl_param cut_surf_by_planes_preserves_surf_and_chi
        c_d c₁ (0, 0) R_m h_tilde h_tilde_inv h_tilde K_core domTris_col
        s_cuts γs
        hcd_pos hcd_lt_c1 hRm_pos
        hCont_ht hCont_inv hLeft_ht
        hKco_ne hOri_Kco hConn_Kco hChi_Kco
        (by
          refine Set.Subset.trans hSub_Kco (Set.image_mono ?_)
          rintro u ⟨hu0, hur⟩
          simpa [sub_zero] using And.intro hu0 hur)
        hPA_col hInj_ht.injOn
        (fun x _ _ => ⟨x, ⟨rfl, by simp [sub_self, div_pos hRm_pos zero_lt_two]⟩, rfl⟩)
        hBdry_Kco
        (by rw [hLen_scuts]; exact h4M_ge2)
        (by rw [hLen_γs, hLen_scuts])
        hSorted_c hValid_sc
        (by
          intro i hi
          let i' : Fin (4 * M) := ⟨i.val, by rw [← hLen_scuts]; exact i.isLt⟩
          have hs_eq : s_cuts[i.val]'i.isLt = sCutFn i' := by
            dsimp only [s_cuts, i']
            simp [List.getElem_ofFn]
          obtain ⟨_, hArc_i, hBot_i, hTop_i⟩ := hArc_props i' hi
          rw [hs_eq]
          exact ⟨hArc_i, hBot_i, hTop_i⟩)
        (by
          intro i j hij
          let i' : Fin (4 * M) := ⟨i.val, by rw [← hLen_γs]; exact i.isLt⟩
          let j' : Fin (4 * M) := ⟨j.val, by rw [← hLen_γs]; exact j.isLt⟩
          have hij' : i' ≠ j' := fun h => hij (Fin.ext (congrArg (fun x : Fin (4 * M) => x.val) h))
          exact (hNeckBoxes_disj (perimNeckAt m i') (perimNeckAt m j')
            (fun hp => hij' (hInj_perimNeck hp))).mono
            (hChain_in_box i' i.isLt) (hChain_in_box j' j.isLt))

    refine ⟨K_clean, domTris_c, f_c, hKcl_ne, hOri_Kcl, hConn_Kcl, hSub_Kcl,
      hPA_fc, hInj_fc, hImg_fc.trans hUnion_Kcl, hCol_fc, ?_, ?_⟩
    · intro x hx hle_cd
      rcases hSub_Kco (hCore_fc x hx hle_cd) with ⟨u, ⟨hu0, _⟩, hEq_u⟩
      exact ⟨u, hu0, hEq_u⟩
    · 
      have hSub_Kbig_univ : annSurfCarrier K_big ⊆ h_tilde '' Set.univ := by
        intro z hz
        rcases hK_big.2.2.2.2.1 hz with ⟨u, _, hEq⟩
        exact ⟨u, Set.mem_univ u, hEq⟩

      have hCrossUp : ∀ {φ : ℝ → ℝ} {t₁ a b : ℝ},
          Continuous φ → 0 ≤ t₁ → a < b → φ 0 < a → b ≤ φ t₁ →
          ∃ t_a t_b : ℝ, 0 ≤ t_a ∧ t_a < t_b ∧ t_b ≤ t₁ ∧
            φ t_a = a ∧ φ t_b = b ∧
            ∀ t ∈ Set.Icc t_a t_b, a ≤ φ t ∧ φ t ≤ b := by
        intro φ t₁ a b hCont ht₁ hab h0 h1
        let S_le : Set ℝ := Set.Icc 0 t₁ ∩ {t : ℝ | φ t ≤ a}
        have hComp_le : IsCompact S_le :=
          isCompact_Icc.inter_right (isClosed_le hCont continuous_const)
        have hNe_le : S_le.Nonempty := ⟨0, ⟨le_rfl, ht₁⟩, le_of_lt h0⟩
        obtain ⟨t_a, ⟨⟨hta0, hta1⟩, hφ_ta_le⟩, hMax_ta⟩ :=
          hComp_le.exists_isMaxOn hNe_le continuous_id.continuousOn
        change φ t_a ≤ a at hφ_ta_le
        have hMax_ta' : ∀ t ∈ S_le, t ≤ t_a := isMaxOn_iff.mp hMax_ta
        have hta_lt_t1 : t_a < t₁ := by
          rcases lt_or_eq_of_le hta1 with hlt | rfl
          · exact hlt
          · exfalso; linarith
        have hφ_ta_eq : φ t_a = a := by
          rcases lt_or_eq_of_le hφ_ta_le with hlt | heq
          · obtain ⟨t_s, ⟨hts_lo, hts_hi⟩, hφ_ts⟩ :=
              intermediate_value_Icc (le_of_lt hta_lt_t1) hCont.continuousOn
                ⟨le_of_lt hlt, le_trans (le_of_lt hab) h1⟩
            have hts_le : t_s ≤ t_a := hMax_ta' t_s ⟨⟨le_trans hta0 hts_lo, hts_hi⟩, le_of_eq hφ_ts⟩
            have hts_eq : t_s = t_a := le_antisymm hts_le hts_lo
            rwa [← hts_eq]
          · exact heq
        let S_ge : Set ℝ := Set.Icc t_a t₁ ∩ {t : ℝ | b ≤ φ t}
        have hComp_ge : IsCompact S_ge :=
          isCompact_Icc.inter_right (isClosed_le continuous_const hCont)
        have hNe_ge : S_ge.Nonempty := ⟨t₁, ⟨le_of_lt hta_lt_t1, le_rfl⟩, h1⟩
        obtain ⟨t_b, ⟨⟨htb_lo, htb_hi⟩, hφ_tb_ge⟩, hMin_tb⟩ :=
          hComp_ge.exists_isMinOn hNe_ge continuous_id.continuousOn
        change b ≤ φ t_b at hφ_tb_ge
        have hMin_tb' : ∀ t ∈ S_ge, t_b ≤ t := isMinOn_iff.mp hMin_tb
        have hta_lt_tb : t_a < t_b := by
          rcases lt_or_eq_of_le htb_lo with hlt | rfl
          · exact hlt
          · exfalso; linarith
        have hφ_tb_eq : φ t_b = b := by
          rcases lt_or_eq_of_le hφ_tb_ge with hgt | heq
          · obtain ⟨t_s, ⟨hts_lo, hts_hi⟩, hφ_ts⟩ :=
              intermediate_value_Icc (le_of_lt hta_lt_tb) hCont.continuousOn
                ⟨by linarith, le_of_lt hgt⟩
            have htb_le : t_b ≤ t_s :=
              hMin_tb' t_s ⟨⟨hts_lo, le_trans hts_hi htb_hi⟩, le_of_eq hφ_ts.symm⟩
            have hts_eq : t_s = t_b := le_antisymm hts_hi htb_le
            rwa [← hts_eq]
          · exact heq.symm
        refine ⟨t_a, t_b, hta0, hta_lt_tb, htb_hi, hφ_ta_eq, hφ_tb_eq, ?_⟩
        intro t ⟨ht_lo, ht_hi⟩
        refine ⟨?_, ?_⟩
        · by_contra hlt
          have ht_le : t ≤ t_a :=
            hMax_ta' t ⟨⟨le_trans hta0 ht_lo, le_trans ht_hi htb_hi⟩, le_of_lt (not_le.mp hlt)⟩
          have ht_eq : t = t_a := le_antisymm ht_le ht_lo
          rw [ht_eq, hφ_ta_eq] at hlt
          exact hlt le_rfl
        · by_contra hgt
          have htb_le : t_b ≤ t :=
            hMin_tb' t ⟨⟨ht_lo, le_trans ht_hi htb_hi⟩, le_of_lt (not_le.mp hgt)⟩
          have ht_eq : t = t_b := le_antisymm ht_hi htb_le
          rw [ht_eq, hφ_tb_eq] at hgt
          exact hgt le_rfl

      have hCrossDown : ∀ {φ : ℝ → ℝ} {t₁ a b : ℝ},
          Continuous φ → 0 ≤ t₁ → a < b → b < φ 0 → φ t₁ ≤ a →
          ∃ t_a t_b : ℝ, 0 ≤ t_a ∧ t_a < t_b ∧ t_b ≤ t₁ ∧
            φ t_a = b ∧ φ t_b = a ∧
            ∀ t ∈ Set.Icc t_a t_b, a ≤ φ t ∧ φ t ≤ b := by
        intro φ t₁ a b hCont ht₁ hab h0 h1
        obtain ⟨t_a, t_b, hta0, hlt, htb1, ha_eq, hb_eq, hmid⟩ :=
          hCrossUp hCont.neg ht₁ (neg_lt_neg hab) (neg_lt_neg h0) (neg_le_neg h1)
        simp only [Pi.neg_apply] at ha_eq hb_eq hmid
        refine ⟨t_a, t_b, hta0, hlt, htb1, by linarith, by linarith, ?_⟩
        intro t ht
        obtain ⟨h1', h2'⟩ := hmid t ht
        exact ⟨by linarith, by linarith⟩

      let radCoord : Fin 4 → R3 → ℝ := fun s u =>
        match s.val with
        | 0 => u 1
        | 1 => u 2
        | 2 => -u 1
        | _ => -u 2
      let tanCoord : Fin 4 → R3 → ℝ := fun s u =>
        match s.val with
        | 0 => u 2
        | 1 => u 1
        | 2 => u 2
        | _ => u 1

      have hCont_rad : ∀ s : Fin 4, Continuous (radCoord s) := by
        intro s
        fin_cases s <;> dsimp [radCoord]
        · exact hCont_coord 1
        · exact hCont_coord 2
        · exact (hCont_coord 1).neg
        · exact (hCont_coord 2).neg

      have hCont_tan : ∀ s : Fin 4, Continuous (tanCoord s) := by
        intro s
        fin_cases s <;> dsimp [tanCoord]
        · exact hCont_coord 2
        · exact hCont_coord 1
        · exact hCont_coord 2
        · exact hCont_coord 1

      have hRadTan_max : ∀ (s : Fin 4) (u : R3),
          max (|radCoord s u|) (|tanCoord s u|) = max (|u 1|) (|u 2|) := by
        intro s u
        fin_cases s <;> dsimp [radCoord, tanCoord] <;> simp [abs_neg, max_comm]

      have hRadTan_inj : ∀ (s : Fin 4) (u v : R3),
          u 0 = v 0 → radCoord s u = radCoord s v → tanCoord s u = tanCoord s v → u = v := by
        intro s u v h0 hr ht
        rcases hSideCases s with hs | hs | hs | hs <;>
          simp only [radCoord, tanCoord, hs] at hr ht
        · ext j; fin_cases j
          · exact h0
          · exact hr
          · exact ht
        · ext j; fin_cases j
          · exact h0
          · exact ht
          · exact hr
        · have hr' : u 1 = v 1 := by linarith
          ext j; fin_cases j
          · exact h0
          · exact hr'
          · exact ht
        · have hr' : u 2 = v 2 := by linarith
          ext j; fin_cases j
          · exact h0
          · exact ht
          · exact hr'

      have hRad_perim : ∀ (x₀ r s : ℝ),
          radCoord ⟨0, by decide⟩ (sqTubePerimPt x₀ (0, 0) r s) = (sqPerimParam r s).1 ∧
          tanCoord ⟨0, by decide⟩ (sqTubePerimPt x₀ (0, 0) r s) = (sqPerimParam r s).2 ∧
          radCoord ⟨1, by decide⟩ (sqTubePerimPt x₀ (0, 0) r s) = (sqPerimParam r s).2 ∧
          tanCoord ⟨1, by decide⟩ (sqTubePerimPt x₀ (0, 0) r s) = (sqPerimParam r s).1 ∧
          radCoord ⟨2, by decide⟩ (sqTubePerimPt x₀ (0, 0) r s) = -(sqPerimParam r s).1 ∧
          tanCoord ⟨2, by decide⟩ (sqTubePerimPt x₀ (0, 0) r s) = (sqPerimParam r s).2 ∧
          radCoord ⟨3, by decide⟩ (sqTubePerimPt x₀ (0, 0) r s) = -(sqPerimParam r s).2 ∧
          tanCoord ⟨3, by decide⟩ (sqTubePerimPt x₀ (0, 0) r s) = (sqPerimParam r s).1 := by
        intro x₀ r s
        simp [radCoord, tanCoord, hPerimPt1, hPerimPt2]

      have hRadTan_box_iff : ∀ (s : Fin 4) (k : Fin M) (u : R3),
          let p := neckCenter R_m s (skFn k)
          (|u 1 - p.1| < 9 / 1024 ∧ |u 2 - p.2| < 9 / 1024) ↔
          (|radCoord s u - R_m| < 9 / 1024 ∧ |tanCoord s u - skFn k| < 9 / 1024) := by
        intro s k u
        dsimp only
        rcases hSideCases s with hs | hs | hs | hs
        · simp only [radCoord, tanCoord, neckCenter, hs]
        · simp only [radCoord, tanCoord, neckCenter, hs]
          exact and_comm
        · simp only [radCoord, tanCoord, neckCenter, hs]
          constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, h2⟩ <;>
            (rw [abs_lt] at h1 ⊢; constructor <;> linarith)
        · simp only [radCoord, tanCoord, neckCenter, hs]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨?_, h1⟩
            rw [abs_lt] at h2 ⊢; constructor <;> linarith
          · rintro ⟨h1, h2⟩
            refine ⟨h2, ?_⟩
            rw [abs_lt] at h1 ⊢; constructor <;> linarith

      have hSideBarrier : ∀ (s : Fin 4) (k : Fin M) (α' : ℝ → R3) (t_a t_b : ℝ),
          ContinuousOn α' (Set.Icc (0 : ℝ) 1) →
          (∀ t ∈ Set.Icc (0 : ℝ) 1,
            α' t ∈ annSurfCarrier K_big \
              ⋃ p_idx : Fin 4 × Fin M,
                Δ_map p_idx.1 p_idx.2 '' (Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1)) →
          0 ≤ t_a → t_a < t_b → t_b ≤ 1 →
          (∀ t ∈ Set.Icc t_a t_b,
            0 ≤ radCoord s (h_tilde_inv (α' t)) ∧
            |tanCoord s (h_tilde_inv (α' t)) - skFn k| ≤ 9 / 1024) →
          ((tanCoord s (h_tilde_inv (α' t_a)) = skFn k - 9 / 1024 ∧
            tanCoord s (h_tilde_inv (α' t_b)) = skFn k + 9 / 1024) ∨
           (tanCoord s (h_tilde_inv (α' t_a)) = skFn k + 9 / 1024 ∧
            tanCoord s (h_tilde_inv (α' t_b)) = skFn k - 9 / 1024)) →
          False := by
        intro s k α' t_a t_b hCont_α' hAvoid hta0 hlt htb1 hSub_ab hEnds_ab
        obtain ⟨_, hCont_Δ, hSub_Δ, hEnds_Δ, hSides_Δ⟩ := hΔ_props s k
        let D_dom : Set (ℝ × ℝ) := Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1
        have hMaps_Δ_univ : Set.MapsTo (Δ_map s k) D_dom (h_tilde '' Set.univ) := by
          intro q hq
          rcases hSub_Δ (Set.mem_image_of_mem (Δ_map s k) hq) with ⟨u, _, hEq⟩
          exact ⟨u, Set.mem_univ u, hEq⟩
        let uΔ : ℝ × ℝ → R3 := fun q => h_tilde_inv (Δ_map s k q)
        have hCont_uΔ : ContinuousOn uΔ D_dom := hCont_inv.comp hCont_Δ hMaps_Δ_univ
        let F_disk : ℝ × ℝ → R3 := fun q =>
          BraidClosure.mkR3 (uΔ q 0) (radCoord s (uΔ q) - R_m) (tanCoord s (uΔ q) - skFn k)
        have hCont_F : ContinuousOn F_disk D_dom := by
          refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_continuousOn
            (continuousOn_pi.mpr fun j => ?_)
          fin_cases j
          · exact (hCont_coord 0).comp_continuousOn hCont_uΔ
          · exact ((hCont_rad s).comp_continuousOn hCont_uΔ).sub continuousOn_const
          · exact ((hCont_tan s).comp_continuousOn hCont_uΔ).sub continuousOn_const
        have hSk_k := hSk_bounds k
        have hF_box : ∀ x₀ ∈ Set.Icc (-c₁) c₁, ∀ w ∈ Set.Icc (-1 : ℝ) 1,
            |F_disk (x₀, w) 0| ≤ c₁ ∧ |F_disk (x₀, w) 2| < 9 / 1024 := by
          intro x₀ hx₀ w hw
          have hxw_mem : (x₀, w) ∈ D_dom := ⟨hx₀, hw⟩
          rcases hSub_Δ (Set.mem_image_of_mem (Δ_map s k) hxw_mem) with ⟨u, ⟨hu0, hu1, hu2⟩, hEq⟩
          have hu_eq : uΔ (x₀, w) = u := by dsimp [uΔ]; rw [← hEq, hLeft_ht]
          obtain ⟨_, htan⟩ := (hRadTan_box_iff s k u).mp ⟨hu1, hu2⟩
          change |uΔ (x₀, w) 0| ≤ c₁ ∧ |tanCoord s (uΔ (x₀, w)) - skFn k| < 9 / 1024
          rw [hu_eq]
          exact ⟨hu0, htan⟩
        have hF_ends : ∀ w ∈ Set.Icc (-1 : ℝ) 1,
            F_disk (c₁, w) 0 = c₁ ∧ F_disk (-c₁, w) 0 = -c₁ :=
          fun w hw => hEnds_Δ w hw
        have hF_sides : ∀ x₀ ∈ Set.Icc (-c₁) c₁,
            F_disk (x₀, -1) 1 < -(3 / 512 : ℝ) ∧ (3 / 512 : ℝ) < F_disk (x₀, 1) 1 := by
          intro x₀ hx₀
          obtain ⟨h_in, h_out⟩ := hSides_Δ x₀ hx₀
          refine ⟨?_, ?_⟩
          · rw [← hRadTan_max s (uΔ (x₀, -1))] at h_in
            have hle : radCoord s (uΔ (x₀, -1)) ≤ |radCoord s (uΔ (x₀, -1))| := le_abs_self _
            have hlt_r : |radCoord s (uΔ (x₀, -1))| < R_m - 3 / 512 :=
              lt_of_le_of_lt (le_max_left _ _) h_in
            change radCoord s (uΔ (x₀, -1)) - R_m < -(3 / 512 : ℝ)
            linarith
          · have hw1_mem : (x₀, (1 : ℝ)) ∈ D_dom := ⟨hx₀, by norm_num, le_rfl⟩
            rcases hSub_Δ (Set.mem_image_of_mem (Δ_map s k) hw1_mem) with ⟨u, ⟨_, hu1, hu2⟩, hEq⟩
            have hu_eq : uΔ (x₀, 1) = u := by dsimp [uΔ]; rw [← hEq, hLeft_ht]
            obtain ⟨hrad_box, htan_box⟩ := (hRadTan_box_iff s k u).mp ⟨hu1, hu2⟩
            rw [← hu_eq] at hrad_box htan_box
            rw [← hRadTan_max s (uΔ (x₀, 1))] at h_out
            have htan_abs : |tanCoord s (uΔ (x₀, 1))| < R_m + 3 / 512 := by
              rcases abs_lt.mp htan_box with ⟨ht_lo, ht_hi⟩
              exact abs_lt.mpr ⟨by linarith, by linarith⟩
            have hrad_abs_gt : R_m + 3 / 512 < |radCoord s (uΔ (x₀, 1))| := by
              rcases max_choice (|radCoord s (uΔ (x₀, 1))|) (|tanCoord s (uΔ (x₀, 1))|) with hm1 | hm2
              · rwa [hm1] at h_out
              · rw [hm2] at h_out; exfalso; linarith
            have hrad_pos : 0 < radCoord s (uΔ (x₀, 1)) := by
              rcases abs_lt.mp hrad_box with ⟨hr_lo, _⟩; linarith
            rw [abs_of_pos hrad_pos] at hrad_abs_gt
            change (3 / 512 : ℝ) < radCoord s (uΔ (x₀, 1)) - R_m
            linarith
        let isFwd : Prop :=
          tanCoord s (h_tilde_inv (α' t_a)) = skFn k - 9 / 1024 ∧
          tanCoord s (h_tilde_inv (α' t_b)) = skFn k + 9 / 1024
        let τ : ℝ → ℝ := fun θ =>
          if isFwd then t_a + θ * (t_b - t_a) else t_b - θ * (t_b - t_a)
        have hCont_τ : Continuous τ := by
          dsimp only [τ]
          split_ifs
          · exact continuous_const.add (continuous_id.mul continuous_const)
          · exact continuous_const.sub (continuous_id.mul continuous_const)
        have hMaps_τ_ab : ∀ θ ∈ Set.Icc (0 : ℝ) 1, τ θ ∈ Set.Icc t_a t_b := by
          intro θ ⟨hθ0, hθ1⟩
          dsimp only [τ]
          split_ifs <;> exact ⟨by nlinarith, by nlinarith⟩
        have hMaps_τ_01 : Set.MapsTo τ (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) :=
          fun θ hθ => ⟨le_trans hta0 (hMaps_τ_ab θ hθ).1, le_trans (hMaps_τ_ab θ hθ).2 htb1⟩
        let uβ : ℝ → R3 := fun θ => h_tilde_inv (α' (τ θ))
        have hCont_uβ : ContinuousOn uβ (Set.Icc (0 : ℝ) 1) := by
          refine hCont_inv.comp (hCont_α'.comp hCont_τ.continuousOn hMaps_τ_01) ?_
          intro θ hθ
          exact hSub_Kbig_univ (hAvoid (τ θ) (hMaps_τ_01 hθ)).1
        let β_arc : ℝ → R3 := fun θ =>
          BraidClosure.mkR3 (uβ θ 0) (radCoord s (uβ θ) - R_m) (tanCoord s (uβ θ) - skFn k)
        have hCont_β : ContinuousOn β_arc (Set.Icc (0 : ℝ) 1) := by
          refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_continuousOn
            (continuousOn_pi.mpr fun j => ?_)
          fin_cases j
          · exact (hCont_coord 0).comp_continuousOn hCont_uβ
          · exact ((hCont_rad s).comp_continuousOn hCont_uβ).sub continuousOn_const
          · exact ((hCont_tan s).comp_continuousOn hCont_uβ).sub continuousOn_const
        have hβ_box : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
            |β_arc θ 0| ≤ c₁ ∧ |β_arc θ 1| < 1 / 256 ∧ |β_arc θ 2| ≤ 9 / 1024 := by
          intro θ hθ
          have hτ_ab := hMaps_τ_ab θ hθ
          have hτ_01 := hMaps_τ_01 hθ
          obtain ⟨hrad_nn, htan_le⟩ := hSub_ab (τ θ) hτ_ab
          rcases hK_big.2.2.2.2.1 (hAvoid (τ θ) hτ_01).1 with ⟨u, ⟨hu0, hlo, hhi⟩, hEq⟩
          simp only [sub_zero] at hlo hhi
          have hu_eq : uβ θ = u := by dsimp [uβ]; rw [← hEq, hLeft_ht]
          rw [← hu_eq, ← hRadTan_max s (uβ θ)] at hlo hhi
          have htan_abs : |tanCoord s (uβ θ)| < R_m - 1 / 256 := by
            rcases abs_le.mp htan_le with ⟨ht1, ht2⟩
            exact abs_lt.mpr ⟨by linarith, by linarith⟩
          have hrad_gt : R_m - 1 / 256 < |radCoord s (uβ θ)| := by
            rcases max_choice (|radCoord s (uβ θ)|) (|tanCoord s (uβ θ)|) with hm1 | hm2
            · rwa [hm1] at hlo
            · rw [hm2] at hlo; exfalso; linarith
          have hrad_lt : |radCoord s (uβ θ)| < R_m + 1 / 256 :=
            lt_of_le_of_lt (le_max_left _ _) hhi
          rw [abs_of_nonneg hrad_nn] at hrad_gt hrad_lt
          change |uβ θ 0| ≤ c₁ ∧ |radCoord s (uβ θ) - R_m| < 1 / 256 ∧
            |tanCoord s (uβ θ) - skFn k| ≤ 9 / 1024
          exact ⟨hu_eq ▸ hu0, abs_lt.mpr ⟨by linarith, by linarith⟩, htan_le⟩
        have hβ_ends : β_arc 0 2 = -(9 / 1024 : ℝ) ∧ β_arc 1 2 = (9 / 1024 : ℝ) := by
          change tanCoord s (h_tilde_inv (α' (τ 0))) - skFn k = -(9 / 1024 : ℝ) ∧
            tanCoord s (h_tilde_inv (α' (τ 1))) - skFn k = (9 / 1024 : ℝ)
          by_cases hF : isFwd
          · have h0_eq : τ 0 = t_a := by dsimp [τ]; rw [if_pos hF]; ring
            have h1_eq : τ 1 = t_b := by dsimp [τ]; rw [if_pos hF]; ring
            rw [h0_eq, h1_eq]
            exact ⟨by linarith [hF.1], by linarith [hF.2]⟩
          · rcases hEnds_ab with h1 | h2
            · exact absurd h1 hF
            · have h0_eq : τ 0 = t_b := by dsimp [τ]; rw [if_neg hF]; ring
              have h1_eq : τ 1 = t_a := by dsimp [τ]; rw [if_neg hF]; ring
              rw [h0_eq, h1_eq]
              exact ⟨by linarith [h2.2], by linarith [h2.1]⟩
        obtain ⟨θ, hθ, q, hq, hHit⟩ :=
          meridional_disk_blocks_tube_arc c₁ hc₁_pos F_disk β_arc
            hCont_F hF_box hF_ends hF_sides hCont_β hβ_box hβ_ends.1 hβ_ends.2
        have hHit0 : uβ θ 0 = uΔ q 0 := by
          simpa [β_arc, F_disk, BraidClosure.mkR3] using
            @congrArg R3 ℝ (β_arc θ) (F_disk q) (fun v => v 0) hHit
        have hHit1 : radCoord s (uβ θ) - R_m = radCoord s (uΔ q) - R_m := by
          simpa [β_arc, F_disk, BraidClosure.mkR3] using
            @congrArg R3 ℝ (β_arc θ) (F_disk q) (fun v => v 1) hHit
        have hHit2 : tanCoord s (uβ θ) - skFn k = tanCoord s (uΔ q) - skFn k := by
          simpa [β_arc, F_disk, BraidClosure.mkR3] using
            @congrArg R3 ℝ (β_arc θ) (F_disk q) (fun v => v 2) hHit
        have hu_eq_q : uβ θ = uΔ q :=
          hRadTan_inj s (uβ θ) (uΔ q) hHit0 (by linarith) (by linarith)
        have hα_eq_Δ : α' (τ θ) = Δ_map s k q := by
          calc α' (τ θ)
              = h_tilde (h_tilde_inv (α' (τ θ))) :=
                (hRight_ht_univ _ (hSub_Kbig_univ (hAvoid (τ θ) (hMaps_τ_01 hθ)).1)).symm
            _ = h_tilde (uΔ q) := congrArg h_tilde hu_eq_q
            _ = Δ_map s k q := hRight_ht_univ _ (hMaps_Δ_univ hq)
        exact (hAvoid (τ θ) (hMaps_τ_01 hθ)).2
          (Set.mem_iUnion.mpr ⟨(s, k), ⟨q, hq, hα_eq_Δ.symm⟩⟩)

      have hStraightConfine : ∀ (s : Fin 4) (k₀ k₁ : Fin M) (α' : ℝ → R3),
          k₁.val = k₀.val + 1 →
          ContinuousOn α' (Set.Icc (0 : ℝ) 1) →
          (∀ t ∈ Set.Icc (0 : ℝ) 1,
            α' t ∈ annSurfCarrier K_big \
              ⋃ p_idx : Fin 4 × Fin M,
                Δ_map p_idx.1 p_idx.2 '' (Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1)) →
          0 < radCoord s (h_tilde_inv (α' 0)) →
          skFn k₀ + 9 / 1024 < tanCoord s (h_tilde_inv (α' 0)) →
          tanCoord s (h_tilde_inv (α' 0)) < skFn k₁ - 9 / 1024 →
          |radCoord s (h_tilde_inv (α' 1)) - R_m| < 9 / 1024 ∧
          skFn k₀ - 9 / 1024 < tanCoord s (h_tilde_inv (α' 1)) ∧
          tanCoord s (h_tilde_inv (α' 1)) < skFn k₁ + 9 / 1024 := by
        intro s k₀ k₁ α' hk01 hCont_α' hAvoid hrad0 htan0_lo htan0_hi
        let clamp01 : ℝ → ℝ := fun t => max 0 (min 1 t)
        have hCont_cl : Continuous clamp01 :=
          continuous_const.max (continuous_const.min continuous_id)
        have hMem_cl : ∀ t : ℝ, clamp01 t ∈ Set.Icc (0 : ℝ) 1 :=
          fun _ => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
        let u_cl : ℝ → R3 := fun t => h_tilde_inv (α' (clamp01 t))
        have hCont_ucl : Continuous u_cl :=
          hCont_inv.comp_continuous (hCont_α'.comp_continuous hCont_cl hMem_cl)
            (fun t => hSub_Kbig_univ (hAvoid _ (hMem_cl t)).1)
        have hucl_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, u_cl t = h_tilde_inv (α' t) := by
          intro t ⟨ht0, ht1⟩
          dsimp only [u_cl, clamp01]
          rw [min_eq_right ht1, max_eq_right ht0]
        let f_r : ℝ → ℝ := fun t => radCoord s (u_cl t)
        let f_t : ℝ → ℝ := fun t => tanCoord s (u_cl t)
        have hCont_fr : Continuous f_r := (hCont_rad s).comp hCont_ucl
        have hCont_ft : Continuous f_t := (hCont_tan s).comp hCont_ucl
        have hfr0 : 0 < f_r 0 := by dsimp [f_r]; rwa [hucl_eq 0 ⟨le_rfl, zero_le_one⟩]
        have hft0_lo : skFn k₀ + 9 / 1024 < f_t 0 := by
          dsimp [f_t]; rwa [hucl_eq 0 ⟨le_rfl, zero_le_one⟩]
        have hft0_hi : f_t 0 < skFn k₁ - 9 / 1024 := by
          dsimp [f_t]; rwa [hucl_eq 0 ⟨le_rfl, zero_le_one⟩]
        let B_bad : Set ℝ := Set.Icc (0 : ℝ) 1 ∩
          ({t : ℝ | f_r t ≤ 0} ∪
           ({t : ℝ | f_t t ≤ skFn k₀ - 9 / 1024} ∪ {t : ℝ | skFn k₁ + 9 / 1024 ≤ f_t t}))
        have hClosed_bad : IsClosed
            ({t : ℝ | f_r t ≤ 0} ∪
             ({t : ℝ | f_t t ≤ skFn k₀ - 9 / 1024} ∪ {t : ℝ | skFn k₁ + 9 / 1024 ≤ f_t t})) :=
          (isClosed_le hCont_fr continuous_const).union
            ((isClosed_le hCont_ft continuous_const).union (isClosed_le continuous_const hCont_ft))
        have hEmpty_bad : ¬ B_bad.Nonempty := by
          intro hNe
          obtain ⟨t₁, ⟨⟨ht₁0, ht₁1⟩, hBad1⟩, hMin⟩ :=
            (isCompact_Icc.inter_right hClosed_bad).exists_isMinOn hNe continuous_id.continuousOn
          simp only [Set.mem_union, Set.mem_setOf_eq] at hBad1
          have hMin' : ∀ t ∈ B_bad, t₁ ≤ t := isMinOn_iff.mp hMin
          have ht₁_pos : 0 < t₁ := by
            rcases lt_or_eq_of_le ht₁0 with hpos | rfl
            · exact hpos
            · exfalso
              rcases hBad1 with h1 | h2 | h3 <;> linarith
          have hOn_0t1 : ∀ t ∈ Set.Icc 0 t₁,
              0 ≤ f_r t ∧ skFn k₀ - 9 / 1024 ≤ f_t t ∧ f_t t ≤ skFn k₁ + 9 / 1024 := by
            intro t ⟨ht0, htt₁⟩
            rcases lt_or_eq_of_le htt₁ with hlt | heq
            · by_contra hnot
              push_neg at hnot
              have ht_in : t ∈ B_bad := by
                refine ⟨⟨ht0, le_trans htt₁ ht₁1⟩, ?_⟩
                by_cases h1 : f_r t ≤ 0
                · exact Or.inl h1
                · by_cases h2 : f_t t ≤ skFn k₀ - 9 / 1024
                  · exact Or.inr (Or.inl h2)
                  · exact Or.inr (Or.inr (le_of_lt (hnot (le_of_lt (not_le.mp h1)) (le_of_lt (not_le.mp h2)))))
              linarith [hMin' t ht_in]
            · subst t
              refine ⟨?_, ?_, ?_⟩
              · by_contra hlt_r
                obtain ⟨t_s, ⟨hts0, hts1⟩, hfr_s⟩ :=
                  intermediate_value_Icc' ht₁0 hCont_fr.continuousOn
                    ⟨le_of_lt (not_le.mp hlt_r), le_of_lt hfr0⟩
                have hts_ge : t₁ ≤ t_s :=
                  hMin' t_s ⟨⟨hts0, le_trans hts1 ht₁1⟩, Or.inl (le_of_eq hfr_s)⟩
                have hts_eq : t_s = t₁ := le_antisymm hts1 hts_ge
                rw [hts_eq] at hfr_s; linarith [not_le.mp hlt_r]
              · by_contra hlt_t
                obtain ⟨t_s, ⟨hts0, hts1⟩, hft_s⟩ :=
                  intermediate_value_Icc' ht₁0 hCont_ft.continuousOn
                    ⟨le_of_lt (not_le.mp hlt_t), by linarith⟩
                have hts_ge : t₁ ≤ t_s :=
                  hMin' t_s ⟨⟨hts0, le_trans hts1 ht₁1⟩, Or.inr (Or.inl (le_of_eq hft_s))⟩
                have hts_eq : t_s = t₁ := le_antisymm hts1 hts_ge
                rw [hts_eq] at hft_s; linarith [not_le.mp hlt_t]
              · by_contra hgt_t
                obtain ⟨t_s, ⟨hts0, hts1⟩, hft_s⟩ :=
                  intermediate_value_Icc ht₁0 hCont_ft.continuousOn
                    ⟨by linarith, le_of_lt (not_le.mp hgt_t)⟩
                have hts_ge : t₁ ≤ t_s :=
                  hMin' t_s ⟨⟨hts0, le_trans hts1 ht₁1⟩, Or.inr (Or.inr (le_of_eq hft_s.symm))⟩
                have hts_eq : t_s = t₁ := le_antisymm hts1 hts_ge
                rw [hts_eq] at hft_s; linarith [not_le.mp hgt_t]
          have hfr_t1_pos : 0 < f_r t₁ := by
            obtain ⟨hfr_nn, hft_lo, hft_hi⟩ := hOn_0t1 t₁ ⟨ht₁0, le_rfl⟩
            rcases hK_big.2.2.2.2.1 (hAvoid t₁ ⟨ht₁0, ht₁1⟩).1 with ⟨u, ⟨_, hlo, _⟩, hEq⟩
            simp only [sub_zero] at hlo
            have hu_eq : u_cl t₁ = u := by
              rw [hucl_eq t₁ ⟨ht₁0, ht₁1⟩, ← hEq, hLeft_ht]
            have hsk0 := hSk_bounds k₀
            have hsk1 := hSk_bounds k₁
            have hft_abs : |f_t t₁| < R_m - 1 / 256 :=
              abs_lt.mpr ⟨by linarith, by linarith⟩
            rw [← hu_eq, ← hRadTan_max s (u_cl t₁)] at hlo
            have hfr_abs : R_m - 1 / 256 < |f_r t₁| := by
              rcases max_choice (|f_r t₁|) (|f_t t₁|) with hm1 | hm2
              · rwa [hm1] at hlo
              · rw [hm2] at hlo; exfalso; linarith
            rw [abs_of_nonneg hfr_nn] at hfr_abs
            linarith
          rcases hBad1 with h1 | h2 | h3
          · linarith
          · obtain ⟨t_a, t_b, hta0, hlt_ab, htb1, ha_eq, hb_eq, hmid⟩ :=
              hCrossDown hCont_ft ht₁0 (by linarith : skFn k₀ - 9 / 1024 < skFn k₀ + 9 / 1024)
                hft0_lo h2
            refine hSideBarrier s k₀ α' t_a t_b hCont_α' hAvoid hta0 hlt_ab
              (le_trans htb1 ht₁1) (fun t ht => ?_) (Or.inr ?_)
            · have ht_01 : t ∈ Set.Icc (0 : ℝ) 1 :=
                ⟨le_trans hta0 ht.1, le_trans ht.2 (le_trans htb1 ht₁1)⟩
              have ht_0t1 : t ∈ Set.Icc 0 t₁ := ⟨le_trans hta0 ht.1, le_trans ht.2 htb1⟩
              rw [← hucl_eq t ht_01]
              exact ⟨(hOn_0t1 t ht_0t1).1,
                abs_le.mpr ⟨by linarith [(hmid t ht).1], by linarith [(hmid t ht).2]⟩⟩
            · rw [← hucl_eq t_a ⟨hta0, le_trans (le_of_lt hlt_ab) (le_trans htb1 ht₁1)⟩,
                  ← hucl_eq t_b ⟨le_trans hta0 (le_of_lt hlt_ab), le_trans htb1 ht₁1⟩]
              exact ⟨ha_eq, hb_eq⟩
          · obtain ⟨t_a, t_b, hta0, hlt_ab, htb1, ha_eq, hb_eq, hmid⟩ :=
              hCrossUp hCont_ft ht₁0 (by linarith : skFn k₁ - 9 / 1024 < skFn k₁ + 9 / 1024)
                hft0_hi h3
            refine hSideBarrier s k₁ α' t_a t_b hCont_α' hAvoid hta0 hlt_ab
              (le_trans htb1 ht₁1) (fun t ht => ?_) (Or.inl ?_)
            · have ht_01 : t ∈ Set.Icc (0 : ℝ) 1 :=
                ⟨le_trans hta0 ht.1, le_trans ht.2 (le_trans htb1 ht₁1)⟩
              have ht_0t1 : t ∈ Set.Icc 0 t₁ := ⟨le_trans hta0 ht.1, le_trans ht.2 htb1⟩
              rw [← hucl_eq t ht_01]
              exact ⟨(hOn_0t1 t ht_0t1).1,
                abs_le.mpr ⟨by linarith [(hmid t ht).1], by linarith [(hmid t ht).2]⟩⟩
            · rw [← hucl_eq t_a ⟨hta0, le_trans (le_of_lt hlt_ab) (le_trans htb1 ht₁1)⟩,
                  ← hucl_eq t_b ⟨le_trans hta0 (le_of_lt hlt_ab), le_trans htb1 ht₁1⟩]
              exact ⟨ha_eq, hb_eq⟩
        have hNot1 : (1 : ℝ) ∉ B_bad := fun h1 => hEmpty_bad ⟨1, h1⟩
        have hGood1 : 0 < f_r 1 ∧ skFn k₀ - 9 / 1024 < f_t 1 ∧ f_t 1 < skFn k₁ + 9 / 1024 := by
          refine ⟨?_, ?_, ?_⟩
          · by_contra h; exact hNot1 ⟨⟨zero_le_one, le_rfl⟩, Or.inl (not_lt.mp h)⟩
          · by_contra h; exact hNot1 ⟨⟨zero_le_one, le_rfl⟩, Or.inr (Or.inl (not_lt.mp h))⟩
          · by_contra h; exact hNot1 ⟨⟨zero_le_one, le_rfl⟩, Or.inr (Or.inr (not_lt.mp h))⟩
        have hucl1 : u_cl 1 = h_tilde_inv (α' 1) := hucl_eq 1 ⟨zero_le_one, le_rfl⟩
        rcases hK_big.2.2.2.2.1 (hAvoid 1 ⟨zero_le_one, le_rfl⟩).1 with ⟨u, ⟨_, hlo, hhi⟩, hEq⟩
        simp only [sub_zero] at hlo hhi
        have hu1_eq : u_cl 1 = u := by rw [hucl1, ← hEq, hLeft_ht]
        rw [← hu1_eq, ← hRadTan_max s (u_cl 1)] at hlo hhi
        have hsk0 := hSk_bounds k₀
        have hsk1 := hSk_bounds k₁
        have hft1_abs : |f_t 1| < R_m - 1 / 256 :=
          abs_lt.mpr ⟨by linarith [hGood1.2.1], by linarith [hGood1.2.2]⟩
        have hfr1_gt : R_m - 1 / 256 < |f_r 1| := by
          rcases max_choice (|f_r 1|) (|f_t 1|) with hm1 | hm2
          · rwa [hm1] at hlo
          · rw [hm2] at hlo; exfalso; linarith
        have hfr1_lt : |f_r 1| < R_m + 1 / 256 := lt_of_le_of_lt (le_max_left _ _) hhi
        rw [abs_of_pos hGood1.1] at hfr1_gt hfr1_lt
        dsimp only [f_r, f_t] at hfr1_gt hfr1_lt hGood1
        rw [hucl1] at hfr1_gt hfr1_lt hGood1
        exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, hGood1.2.1, hGood1.2.2⟩

      have hStraightBoxQuant : ∀ (s s' : Fin 4) (k₀ k₁ k' : Fin M) (u' u : R3),
          k₁.val = k₀.val + 1 →
          |u' 1 - (neckCenter R_m s' (skFn k')).1| < 9 / 1024 →
          |u' 2 - (neckCenter R_m s' (skFn k')).2| < 9 / 1024 →
          |u 1 - (neckCenter R_m s' (skFn k')).1| < 9 / 1024 →
          |u 2 - (neckCenter R_m s' (skFn k')).2| < 9 / 1024 →
          |radCoord s u' - R_m| < 9 / 1024 →
          skFn k₀ - 9 / 1024 < tanCoord s u' →
          tanCoord s u' < skFn k₁ + 9 / 1024 →
          |radCoord s u - R_m| < 9 / 1024 ∧
          skFn k₀ - 9 / 1024 < tanCoord s u ∧
          tanCoord s u < skFn k₁ + 9 / 1024 := by
        intro s s' k₀ k₁ k' u' u hk01 hu'1 hu'2 hu1 hu2 hrad_u' htan_lo htan_hi
        have hsk0 := hSk_bounds k₀
        have hsk1 := hSk_bounds k₁
        have hsk' := hSk_bounds k'
        have hs_eq : s' = s := by
          rcases abs_lt.mp hu'1 with ⟨hu'1a, hu'1b⟩
          rcases abs_lt.mp hu'2 with ⟨hu'2a, hu'2b⟩
          rcases abs_lt.mp hrad_u' with ⟨hr_a, hr_b⟩
          rcases hSideCases s with hs | hs | hs | hs <;>
            rcases hSideCases s' with hs' | hs' | hs' | hs' <;>
            try exact Fin.ext (hs'.trans hs.symm)
          all_goals
            simp only [radCoord, tanCoord, neckCenter, hs, hs'] at hu'1a hu'1b hu'2a hu'2b hr_a hr_b htan_lo htan_hi
            exfalso; linarith
        rw [hs_eq] at hu'1 hu'2 hu1 hu2
        obtain ⟨_, htan_u'_box⟩ := (hRadTan_box_iff s k' u').mp ⟨hu'1, hu'2⟩
        obtain ⟨hrad_u_box, htan_u_box⟩ := (hRadTan_box_iff s k' u).mp ⟨hu1, hu2⟩
        rcases abs_lt.mp htan_u'_box with ⟨ht'_a, ht'_b⟩
        rcases abs_lt.mp htan_u_box with ⟨ht_a, ht_b⟩
        have h_diff0 : -(18 / 1024 : ℝ) < skFn k' - skFn k₀ := by linarith
        have h_diff1 : skFn k' - skFn k₁ < 18 / 1024 := by linarith
        rw [hSk_diff k₀ k'] at h_diff0
        rw [hSk_diff k₁ k'] at h_diff1
        have hk0_le : k₀.val ≤ k'.val := by
          by_contra hlt
          have hge1 : (1 : ℝ) ≤ (k₀.val : ℝ) - (k'.val : ℝ) := by
            have : k'.val + 1 ≤ k₀.val := Nat.lt_of_not_ge hlt
            have hc : ((k'.val + 1 : ℕ) : ℝ) ≤ (k₀.val : ℝ) := by exact_mod_cast this
            push_cast at hc; linarith
          linarith
        have hk1_ge : k'.val ≤ k₁.val := by
          by_contra hgt
          have hge1 : (1 : ℝ) ≤ (k'.val : ℝ) - (k₁.val : ℝ) := by
            have : k₁.val + 1 ≤ k'.val := Nat.lt_of_not_ge hgt
            have hc : ((k₁.val + 1 : ℕ) : ℝ) ≤ (k'.val : ℝ) := by exact_mod_cast this
            push_cast at hc; linarith
          linarith
        have hsk_lo : skFn k₀ ≤ skFn k' := by
          have hc : (k₀.val : ℝ) ≤ (k'.val : ℝ) := by exact_mod_cast hk0_le
          have hd := hSk_diff k₀ k'
          linarith
        have hsk_hi : skFn k' ≤ skFn k₁ := by
          have hc : (k'.val : ℝ) ≤ (k₁.val : ℝ) := by exact_mod_cast hk1_ge
          have hd := hSk_diff k' k₁
          linarith
        exact ⟨hrad_u_box, by linarith, by linarith⟩

      have hGridSnap : ∀ (σ : ℝ) (k' : Fin M),
          (σ = 1 ∨ σ = -1) → R_m - 82 / 1024 < σ * skFn k' →
          σ * skFn k' = R_m - 1 / 16 := by
        intro σ k' hσ hgt
        rcases hσ with rfl | rfl
        · have h2Rm : 2 * R_m = ((M : ℝ) + 1) / 16 := by
            rw [hM_add1]; dsimp [R_m]; ring
          have hk_gt : (M : ℝ) - 18 / 64 < ((k'.val + 1 : ℕ) : ℝ) := by
            dsimp only [skFn] at hgt
            linarith
          push_cast at hk_gt
          have hk_eq : k'.val + 1 = M := by
            have hle : k'.val + 1 ≤ M := k'.isLt
            by_contra hne
            have hlt : k'.val + 2 ≤ M := by omega
            have hc : (((k'.val + 1 : ℕ) + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hlt
            push_cast at hc
            linarith
          dsimp only [skFn]
          rw [hk_eq]
          linarith
        · have hk_lt : ((k'.val + 1 : ℕ) : ℝ) < 82 / 64 := by
            dsimp only [skFn] at hgt
            linarith
          push_cast at hk_lt
          have hk_eq0 : k'.val = 0 := by
            by_contra hne
            have hge2 : 2 ≤ k'.val + 1 := by omega
            have hc : (2 : ℝ) ≤ ((k'.val + 1 : ℕ) : ℝ) := by exact_mod_cast hge2
            push_cast at hc
            linarith
          dsimp only [skFn]
          rw [hk_eq0]
          norm_num
          ring

      have hCornerConfine : ∀ (σ₁ σ₂ : ℝ) (α' : ℝ → R3),
          (σ₁ = 1 ∨ σ₁ = -1) → (σ₂ = 1 ∨ σ₂ = -1) →
          ContinuousOn α' (Set.Icc (0 : ℝ) 1) →
          (∀ t ∈ Set.Icc (0 : ℝ) 1,
            α' t ∈ annSurfCarrier K_big \
              ⋃ p_idx : Fin 4 × Fin M,
                Δ_map p_idx.1 p_idx.2 '' (Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1)) →
          R_m - 55 / 1024 < σ₁ * (h_tilde_inv (α' 0) 1) →
          R_m - 55 / 1024 < σ₂ * (h_tilde_inv (α' 0) 2) →
          R_m - 73 / 1024 < σ₁ * (h_tilde_inv (α' 1) 1) ∧
          σ₁ * (h_tilde_inv (α' 1) 1) < R_m + 9 / 1024 ∧
          R_m - 73 / 1024 < σ₂ * (h_tilde_inv (α' 1) 2) ∧
          σ₂ * (h_tilde_inv (α' 1) 2) < R_m + 9 / 1024 := by
        intro σ₁ σ₂ α' hσ₁ hσ₂ hCont_α' hAvoid h0_1 h0_2
        let clamp01 : ℝ → ℝ := fun t => max 0 (min 1 t)
        have hCont_cl : Continuous clamp01 :=
          continuous_const.max (continuous_const.min continuous_id)
        have hMem_cl : ∀ t : ℝ, clamp01 t ∈ Set.Icc (0 : ℝ) 1 :=
          fun _ => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
        let u_cl : ℝ → R3 := fun t => h_tilde_inv (α' (clamp01 t))
        have hCont_ucl : Continuous u_cl :=
          hCont_inv.comp_continuous (hCont_α'.comp_continuous hCont_cl hMem_cl)
            (fun t => hSub_Kbig_univ (hAvoid _ (hMem_cl t)).1)
        have hucl_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, u_cl t = h_tilde_inv (α' t) := by
          intro t ⟨ht0, ht1⟩
          dsimp only [u_cl, clamp01]
          rw [min_eq_right ht1, max_eq_right ht0]
        let g₁ : ℝ → ℝ := fun t => σ₁ * (u_cl t 1)
        let g₂ : ℝ → ℝ := fun t => σ₂ * (u_cl t 2)
        have hCont_g1 : Continuous g₁ := continuous_const.mul ((hCont_coord 1).comp hCont_ucl)
        have hCont_g2 : Continuous g₂ := continuous_const.mul ((hCont_coord 2).comp hCont_ucl)
        have hg1_0 : R_m - 55 / 1024 < g₁ 0 := by dsimp [g₁]; rwa [hucl_eq 0 ⟨le_rfl, zero_le_one⟩]
        have hg2_0 : R_m - 55 / 1024 < g₂ 0 := by dsimp [g₂]; rwa [hucl_eq 0 ⟨le_rfl, zero_le_one⟩]
        let B_bad : Set ℝ := Set.Icc (0 : ℝ) 1 ∩
          ({t : ℝ | g₁ t ≤ R_m - 73 / 1024} ∪ {t : ℝ | g₂ t ≤ R_m - 73 / 1024})
        have hClosed_bad : IsClosed
            ({t : ℝ | g₁ t ≤ R_m - 73 / 1024} ∪ {t : ℝ | g₂ t ≤ R_m - 73 / 1024}) :=
          (isClosed_le hCont_g1 continuous_const).union (isClosed_le hCont_g2 continuous_const)
        have hSk_end : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
            let k_c : Fin M := if σ = 1 then ⟨M - 1, by omega⟩ else ⟨0, by omega⟩
            skFn k_c = σ * (R_m - 1 / 16) := by
          intro σ hσ
          rcases hσ with rfl | rfl
          · dsimp only; rw [if_pos rfl]
            dsimp only [skFn]
            have hcast : ((M - 1 + 1 : ℕ) : ℝ) = (M : ℝ) := by
              exact_mod_cast (by omega : M - 1 + 1 = M)
            rw [hcast]
            have h2Rm : 2 * R_m = ((M : ℝ) + 1) / 16 := by rw [hM_add1]; dsimp [R_m]; ring
            linarith
          · dsimp only; rw [if_neg (by norm_num : (-1 : ℝ) ≠ 1)]
            dsimp only [skFn]; norm_num; ring
        have hEmpty_bad : ¬ B_bad.Nonempty := by
          intro hNe
          obtain ⟨t₁, ⟨⟨ht₁0, ht₁1⟩, hBad1⟩, hMin⟩ :=
            (isCompact_Icc.inter_right hClosed_bad).exists_isMinOn hNe continuous_id.continuousOn
          simp only [Set.mem_union, Set.mem_setOf_eq] at hBad1
          have hMin' : ∀ t ∈ B_bad, t₁ ≤ t := isMinOn_iff.mp hMin
          have hOn_0t1 : ∀ t ∈ Set.Icc 0 t₁,
              R_m - 73 / 1024 ≤ g₁ t ∧ R_m - 73 / 1024 ≤ g₂ t := by
            intro t ⟨ht0, htt₁⟩
            rcases lt_or_eq_of_le htt₁ with hlt | heq
            · by_contra hnot
              push_neg at hnot
              have ht_in : t ∈ B_bad := by
                refine ⟨⟨ht0, le_trans htt₁ ht₁1⟩, ?_⟩
                by_cases h1 : g₁ t ≤ R_m - 73 / 1024
                · exact Or.inl h1
                · exact Or.inr (le_of_lt (hnot (le_of_lt (not_le.mp h1))))
              linarith [hMin' t ht_in]
            · subst t
              refine ⟨?_, ?_⟩
              · by_contra hlt1
                obtain ⟨t_s, ⟨hts0, hts1⟩, hg_s⟩ :=
                  intermediate_value_Icc' ht₁0 hCont_g1.continuousOn
                    ⟨le_of_lt (not_le.mp hlt1), by linarith⟩
                have hts_ge : t₁ ≤ t_s :=
                  hMin' t_s ⟨⟨hts0, le_trans hts1 ht₁1⟩, Or.inl (le_of_eq hg_s)⟩
                have hts_eq : t_s = t₁ := le_antisymm hts1 hts_ge
                rw [hts_eq] at hg_s; linarith [not_le.mp hlt1]
              · by_contra hlt2
                obtain ⟨t_s, ⟨hts0, hts1⟩, hg_s⟩ :=
                  intermediate_value_Icc' ht₁0 hCont_g2.continuousOn
                    ⟨le_of_lt (not_le.mp hlt2), by linarith⟩
                have hts_ge : t₁ ≤ t_s :=
                  hMin' t_s ⟨⟨hts0, le_trans hts1 ht₁1⟩, Or.inr (le_of_eq hg_s)⟩
                have hts_eq : t_s = t₁ := le_antisymm hts1 hts_ge
                rw [hts_eq] at hg_s; linarith [not_le.mp hlt2]
          rcases hBad1 with h1 | h2
          · obtain ⟨t_a, t_b, hta0, hlt_ab, htb1, ha_eq, hb_eq, hmid⟩ :=
              hCrossDown hCont_g1 ht₁0 (by linarith : R_m - 73 / 1024 < R_m - 55 / 1024) hg1_0 h1
            let s_h : Fin 4 := if σ₂ = 1 then ⟨1, by decide⟩ else ⟨3, by decide⟩
            let k_h : Fin M := if σ₁ = 1 then ⟨M - 1, by omega⟩ else ⟨0, by omega⟩
            have hsk_h : skFn k_h = σ₁ * (R_m - 1 / 16) := hSk_end σ₁ hσ₁
            have hrad_h : ∀ w : R3, radCoord s_h w = σ₂ * w 2 := by
              intro w
              rcases hσ₂ with rfl | rfl
              · have hs_h : s_h = ⟨1, by decide⟩ := if_pos rfl
                simp [hs_h, radCoord]
              · have hs_h : s_h = ⟨3, by decide⟩ := if_neg (by norm_num)
                simp [hs_h, radCoord]
            have htan_h : ∀ w : R3, tanCoord s_h w = w 1 := by
              intro w
              rcases hσ₂ with rfl | rfl
              · have hs_h : s_h = ⟨1, by decide⟩ := if_pos rfl
                simp [hs_h, tanCoord]
              · have hs_h : s_h = ⟨3, by decide⟩ := if_neg (by norm_num)
                simp [hs_h, tanCoord]
            refine hSideBarrier s_h k_h α' t_a t_b hCont_α' hAvoid hta0 hlt_ab
              (le_trans htb1 ht₁1) (fun t ht => ?_) ?_
            · have ht_01 : t ∈ Set.Icc (0 : ℝ) 1 :=
                ⟨le_trans hta0 ht.1, le_trans ht.2 (le_trans htb1 ht₁1)⟩
              have ht_0t1 : t ∈ Set.Icc 0 t₁ := ⟨le_trans hta0 ht.1, le_trans ht.2 htb1⟩
              rw [hrad_h, htan_h, ← hucl_eq t ht_01, hsk_h]
              have hg2_ge := (hOn_0t1 t ht_0t1).2
              obtain ⟨hm_lo, hm_hi⟩ := hmid t ht
              dsimp [g₁, g₂] at hg2_ge hm_lo hm_hi
              refine ⟨by linarith, ?_⟩
              rcases hσ₁ with rfl | rfl <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
            · rw [htan_h, htan_h, hsk_h,
                  ← hucl_eq t_a ⟨hta0, le_trans (le_of_lt hlt_ab) (le_trans htb1 ht₁1)⟩,
                  ← hucl_eq t_b ⟨le_trans hta0 (le_of_lt hlt_ab), le_trans htb1 ht₁1⟩]
              dsimp [g₁] at ha_eq hb_eq
              rcases hσ₁ with rfl | rfl
              · exact Or.inr ⟨by linarith, by linarith⟩
              · exact Or.inl ⟨by linarith, by linarith⟩
          · obtain ⟨t_a, t_b, hta0, hlt_ab, htb1, ha_eq, hb_eq, hmid⟩ :=
              hCrossDown hCont_g2 ht₁0 (by linarith : R_m - 73 / 1024 < R_m - 55 / 1024) hg2_0 h2
            let s_v : Fin 4 := if σ₁ = 1 then ⟨0, by decide⟩ else ⟨2, by decide⟩
            let k_v : Fin M := if σ₂ = 1 then ⟨M - 1, by omega⟩ else ⟨0, by omega⟩
            have hsk_v : skFn k_v = σ₂ * (R_m - 1 / 16) := hSk_end σ₂ hσ₂
            have hrad_v : ∀ w : R3, radCoord s_v w = σ₁ * w 1 := by
              intro w
              rcases hσ₁ with rfl | rfl
              · have hs_v : s_v = ⟨0, by decide⟩ := if_pos rfl
                simp [hs_v, radCoord]
              · have hs_v : s_v = ⟨2, by decide⟩ := if_neg (by norm_num)
                simp [hs_v, radCoord]
            have htan_v : ∀ w : R3, tanCoord s_v w = w 2 := by
              intro w
              rcases hσ₁ with rfl | rfl
              · have hs_v : s_v = ⟨0, by decide⟩ := if_pos rfl
                simp [hs_v, tanCoord]
              · have hs_v : s_v = ⟨2, by decide⟩ := if_neg (by norm_num)
                simp [hs_v, tanCoord]
            refine hSideBarrier s_v k_v α' t_a t_b hCont_α' hAvoid hta0 hlt_ab
              (le_trans htb1 ht₁1) (fun t ht => ?_) ?_
            · have ht_01 : t ∈ Set.Icc (0 : ℝ) 1 :=
                ⟨le_trans hta0 ht.1, le_trans ht.2 (le_trans htb1 ht₁1)⟩
              have ht_0t1 : t ∈ Set.Icc 0 t₁ := ⟨le_trans hta0 ht.1, le_trans ht.2 htb1⟩
              rw [hrad_v, htan_v, ← hucl_eq t ht_01, hsk_v]
              have hg1_ge := (hOn_0t1 t ht_0t1).1
              obtain ⟨hm_lo, hm_hi⟩ := hmid t ht
              dsimp [g₁, g₂] at hg1_ge hm_lo hm_hi
              refine ⟨by linarith, ?_⟩
              rcases hσ₂ with rfl | rfl <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
            · rw [htan_v, htan_v, hsk_v,
                  ← hucl_eq t_a ⟨hta0, le_trans (le_of_lt hlt_ab) (le_trans htb1 ht₁1)⟩,
                  ← hucl_eq t_b ⟨le_trans hta0 (le_of_lt hlt_ab), le_trans htb1 ht₁1⟩]
              dsimp [g₂] at ha_eq hb_eq
              rcases hσ₂ with rfl | rfl
              · exact Or.inr ⟨by linarith, by linarith⟩
              · exact Or.inl ⟨by linarith, by linarith⟩
        have hNot1 : (1 : ℝ) ∉ B_bad := fun h1 => hEmpty_bad ⟨1, h1⟩
        have hg1_1 : R_m - 73 / 1024 < g₁ 1 := by
          by_contra h; exact hNot1 ⟨⟨zero_le_one, le_rfl⟩, Or.inl (not_lt.mp h)⟩
        have hg2_1 : R_m - 73 / 1024 < g₂ 1 := by
          by_contra h; exact hNot1 ⟨⟨zero_le_one, le_rfl⟩, Or.inr (not_lt.mp h)⟩
        have hucl1 : u_cl 1 = h_tilde_inv (α' 1) := hucl_eq 1 ⟨zero_le_one, le_rfl⟩
        rcases hK_big.2.2.2.2.1 (hAvoid 1 ⟨zero_le_one, le_rfl⟩).1 with ⟨u, ⟨_, _, hhi⟩, hEq⟩
        simp only [sub_zero] at hhi
        have hu1_eq : h_tilde_inv (α' 1) = u := by rw [← hEq, hLeft_ht]
        have habs1 : |h_tilde_inv (α' 1) 1| < R_m + 1 / 256 :=
          hu1_eq ▸ lt_of_le_of_lt (le_max_left _ _) hhi
        have habs2 : |h_tilde_inv (α' 1) 2| < R_m + 1 / 256 :=
          hu1_eq ▸ lt_of_le_of_lt (le_max_right _ _) hhi
        dsimp only [g₁, g₂] at hg1_1 hg2_1
        rw [hucl1] at hg1_1 hg2_1
        refine ⟨hg1_1, ?_, hg2_1, ?_⟩
        · rcases abs_lt.mp habs1 with ⟨ha, hb⟩
          rcases hσ₁ with rfl | rfl <;> linarith
        · rcases abs_lt.mp habs2 with ⟨ha, hb⟩
          rcases hσ₂ with rfl | rfl <;> linarith

      have hCornerBoxQuant : ∀ (σ₁ σ₂ : ℝ) (s' : Fin 4) (k' : Fin M) (u' u : R3),
          (σ₁ = 1 ∨ σ₁ = -1) → (σ₂ = 1 ∨ σ₂ = -1) →
          |u' 1 - (neckCenter R_m s' (skFn k')).1| < 9 / 1024 →
          |u' 2 - (neckCenter R_m s' (skFn k')).2| < 9 / 1024 →
          |u 1 - (neckCenter R_m s' (skFn k')).1| < 9 / 1024 →
          |u 2 - (neckCenter R_m s' (skFn k')).2| < 9 / 1024 →
          R_m - 73 / 1024 < σ₁ * u' 1 →
          R_m - 73 / 1024 < σ₂ * u' 2 →
          R_m - 73 / 1024 ≤ σ₁ * u 1 ∧ σ₁ * u 1 ≤ R_m + 9 / 1024 ∧
          R_m - 73 / 1024 ≤ σ₂ * u 2 ∧ σ₂ * u 2 ≤ R_m + 9 / 1024 := by
        intro σ₁ σ₂ s' k' u' u hσ₁ hσ₂ hu'1 hu'2 hu1 hu2 hg1' hg2'
        rcases abs_lt.mp hu'1 with ⟨hu'1a, hu'1b⟩
        rcases abs_lt.mp hu'2 with ⟨hu'2a, hu'2b⟩
        rcases abs_lt.mp hu1 with ⟨hu1a, hu1b⟩
        rcases abs_lt.mp hu2 with ⟨hu2a, hu2b⟩
        rcases hSideCases s' with hs' | hs' | hs' | hs' <;>
          simp only [neckCenter, hs'] at hu'1a hu'1b hu'2a hu'2b hu1a hu1b hu2a hu2b
        · have hσ₁_eq : σ₁ = 1 := by rcases hσ₁ with rfl | rfl; rfl; exfalso; linarith
          subst hσ₁_eq
          have hsnap : σ₂ * skFn k' = R_m - 1 / 16 :=
            hGridSnap σ₂ k' hσ₂ (by rcases hσ₂ with rfl | rfl <;> linarith)
          rcases hσ₂ with rfl | rfl <;>
            exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        · have hσ₂_eq : σ₂ = 1 := by rcases hσ₂ with rfl | rfl; rfl; exfalso; linarith
          subst hσ₂_eq
          have hsnap : σ₁ * skFn k' = R_m - 1 / 16 :=
            hGridSnap σ₁ k' hσ₁ (by rcases hσ₁ with rfl | rfl <;> linarith)
          rcases hσ₁ with rfl | rfl <;>
            exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        · have hσ₁_eq : σ₁ = -1 := by rcases hσ₁ with rfl | rfl; exfalso; linarith; rfl
          subst hσ₁_eq
          have hsnap : σ₂ * skFn k' = R_m - 1 / 16 :=
            hGridSnap σ₂ k' hσ₂ (by rcases hσ₂ with rfl | rfl <;> linarith)
          rcases hσ₂ with rfl | rfl <;>
            exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        · have hσ₂_eq : σ₂ = -1 := by rcases hσ₂ with rfl | rfl; exfalso; linarith; rfl
          subst hσ₂_eq
          have hsnap : σ₁ * skFn k' = R_m - 1 / 16 :=
            hGridSnap σ₁ k' hσ₁ (by rcases hσ₁ with rfl | rfl <;> linarith)
          rcases hσ₁ with rfl | rfl <;>
            exact ⟨by linarith, by linarith, by linarith, by linarith⟩

      have hFinishStraight : ∀ (s : Fin 4) (k₀ k₁ : Fin M) (x z₁ : R3),
          k₁.val = k₀.val + 1 →
          radCoord s x = R_m →
          skFn k₀ + 7 / 1024 ≤ tanCoord s x →
          tanCoord s x ≤ skFn k₁ + 9 / 1024 →
          ((|h_tilde_inv z₁ 1 - (neckCenter R_m s (skFn k₀)).1| < 9 / 1024 ∧
            |h_tilde_inv z₁ 2 - (neckCenter R_m s (skFn k₀)).2| < 9 / 1024) ∨
           (|h_tilde_inv z₁ 1 - (neckCenter R_m s (skFn k₁)).1| < 9 / 1024 ∧
            |h_tilde_inv z₁ 2 - (neckCenter R_m s (skFn k₁)).2| < 9 / 1024) ∨
           (∃ (z₀ : R3) (α : ℝ → R3),
             z₀ ∈ annSurfCarrier K_big ∧
             c_d ≤ |(h_tilde_inv z₀) 0| ∧
             z₁ ∈ annSurfCarrier K_core ∧
             ContinuousOn α (Set.Icc (0 : ℝ) 1) ∧
             α 0 = z₀ ∧ α 1 = z₁ ∧
             (∀ t ∈ Set.Icc (0 : ℝ) 1,
               α t ∈ annSurfCarrier K_core \ ⋃ j : Fin γs.length, polyChain3D (γs[j.val]'j.isLt)) ∧
             0 < radCoord s (h_tilde_inv z₀) ∧
             skFn k₀ + 9 / 1024 < tanCoord s (h_tilde_inv z₀) ∧
             tanCoord s (h_tilde_inv z₀) < skFn k₁ - 9 / 1024)) →
          |h_tilde_inv z₁ 1 - x 1| ≤ 41 / 512 ∧ |h_tilde_inv z₁ 2 - x 2| ≤ 41 / 512 := by
        intro s k₀ k₁ x z₁ hk01 hrx htx_lo htx_hi hCases
        have hsk_step : skFn k₁ - skFn k₀ = 1 / 16 := by
          rw [hSk_diff k₀ k₁, hk01]
          push_cast
          ring
        have hu_bounds : |radCoord s (h_tilde_inv z₁) - R_m| < 9 / 1024 ∧
            skFn k₀ - 9 / 1024 < tanCoord s (h_tilde_inv z₁) ∧
            tanCoord s (h_tilde_inv z₁) < skFn k₁ + 9 / 1024 := by
          rcases hCases with hB0 | hB1 | ⟨z₀, α, hz₀_big, hz₀_col, hz₁_co, hCont_α, hα0, hα1, hα_av, hzr, hzt_lo, hzt_hi⟩
          · obtain ⟨hr, ht⟩ := (hRadTan_box_iff s k₀ (h_tilde_inv z₁)).mp hB0
            rcases abs_lt.mp ht with ⟨hta, htb⟩
            exact ⟨hr, by linarith, by linarith⟩
          · obtain ⟨hr, ht⟩ := (hRadTan_box_iff s k₁ (h_tilde_inv z₁)).mp hB1
            rcases abs_lt.mp ht with ⟨hta, htb⟩
            exact ⟨hr, by linarith, by linarith⟩
          · rcases hReroute z₀ z₁ α hz₀_big hz₀_col hz₁_co hCont_α hα0 hα1 hα_av with
              ⟨_, α', hCont_α', hα'0, hα'1, hAv'⟩ |
              ⟨s', k', hz₁_box, z₁', ⟨_, hz₁'_box⟩, α', hCont_α', hα'0, hα'1, hAv'⟩
            · have hC := hStraightConfine s k₀ k₁ α' hk01 hCont_α' hAv'
                (by rwa [hα'0]) (by rwa [hα'0]) (by rwa [hα'0])
              rwa [hα'1] at hC
            · have hC := hStraightConfine s k₀ k₁ α' hk01 hCont_α' hAv'
                (by rwa [hα'0]) (by rwa [hα'0]) (by rwa [hα'0])
              rw [hα'1] at hC
              rcases hz₁_box with ⟨u_z, ⟨_, huz1, huz2⟩, hEq_z⟩
              rcases hz₁'_box with ⟨u_z', ⟨_, huz'1, huz'2⟩, hEq_z'⟩
              have hu_z_eq : h_tilde_inv z₁ = u_z := by rw [← hEq_z, hLeft_ht]
              have hu_z'_eq : h_tilde_inv z₁' = u_z' := by rw [← hEq_z', hLeft_ht]
              rw [← hu_z_eq] at huz1 huz2
              rw [← hu_z'_eq] at huz'1 huz'2
              exact hStraightBoxQuant s s' k₀ k₁ k' (h_tilde_inv z₁') (h_tilde_inv z₁)
                hk01 huz'1 huz'2 huz1 huz2 hC.1 hC.2.1 hC.2.2
        rcases abs_lt.mp hu_bounds.1 with ⟨hra, hrb⟩
        have hdr : |radCoord s (h_tilde_inv z₁) - radCoord s x| ≤ 41 / 512 := by
          rw [hrx]; exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hdt : |tanCoord s (h_tilde_inv z₁) - tanCoord s x| ≤ 41 / 512 :=
          abs_le.mpr ⟨by linarith [hu_bounds.2.1], by linarith [hu_bounds.2.2]⟩
        rcases hSideCases s with hs | hs | hs | hs <;> simp only [radCoord, tanCoord, hs] at hdr hdt
        · exact ⟨hdr, hdt⟩
        · exact ⟨hdt, hdr⟩
        · refine ⟨?_, hdt⟩
          rw [show -h_tilde_inv z₁ 1 - -x 1 = -(h_tilde_inv z₁ 1 - x 1) by ring, abs_neg] at hdr
          exact hdr
        · refine ⟨hdt, ?_⟩
          rw [show -h_tilde_inv z₁ 2 - -x 2 = -(h_tilde_inv z₁ 2 - x 2) by ring, abs_neg] at hdr
          exact hdr

      have hFinishCorner : ∀ (σ₁ σ₂ : ℝ) (x z₁ : R3),
          (σ₁ = 1 ∨ σ₁ = -1) → (σ₂ = 1 ∨ σ₂ = -1) →
          R_m - 73 / 1024 ≤ σ₁ * x 1 → σ₁ * x 1 ≤ R_m + 9 / 1024 →
          R_m - 73 / 1024 ≤ σ₂ * x 2 → σ₂ * x 2 ≤ R_m + 9 / 1024 →
          ((R_m - 73 / 1024 ≤ σ₁ * (h_tilde_inv z₁ 1) ∧ σ₁ * (h_tilde_inv z₁ 1) ≤ R_m + 9 / 1024 ∧
            R_m - 73 / 1024 ≤ σ₂ * (h_tilde_inv z₁ 2) ∧ σ₂ * (h_tilde_inv z₁ 2) ≤ R_m + 9 / 1024) ∨
           (∃ (z₀ : R3) (α : ℝ → R3),
             z₀ ∈ annSurfCarrier K_big ∧
             c_d ≤ |(h_tilde_inv z₀) 0| ∧
             z₁ ∈ annSurfCarrier K_core ∧
             ContinuousOn α (Set.Icc (0 : ℝ) 1) ∧
             α 0 = z₀ ∧ α 1 = z₁ ∧
             (∀ t ∈ Set.Icc (0 : ℝ) 1,
               α t ∈ annSurfCarrier K_core \ ⋃ j : Fin γs.length, polyChain3D (γs[j.val]'j.isLt)) ∧
             R_m - 55 / 1024 < σ₁ * (h_tilde_inv z₀ 1) ∧
             R_m - 55 / 1024 < σ₂ * (h_tilde_inv z₀ 2))) →
          |h_tilde_inv z₁ 1 - x 1| ≤ 41 / 512 ∧ |h_tilde_inv z₁ 2 - x 2| ≤ 41 / 512 := by
        intro σ₁ σ₂ x z₁ hσ₁ hσ₂ hx1_lo hx1_hi hx2_lo hx2_hi hCases
        have hu_bounds :
            R_m - 73 / 1024 ≤ σ₁ * (h_tilde_inv z₁ 1) ∧ σ₁ * (h_tilde_inv z₁ 1) ≤ R_m + 9 / 1024 ∧
            R_m - 73 / 1024 ≤ σ₂ * (h_tilde_inv z₁ 2) ∧ σ₂ * (h_tilde_inv z₁ 2) ≤ R_m + 9 / 1024 := by
          rcases hCases with hDirect | ⟨z₀, α, hz₀_big, hz₀_col, hz₁_co, hCont_α, hα0, hα1, hα_av, hz1, hz2⟩
          · exact hDirect
          · rcases hReroute z₀ z₁ α hz₀_big hz₀_col hz₁_co hCont_α hα0 hα1 hα_av with
              ⟨_, α', hCont_α', hα'0, hα'1, hAv'⟩ |
              ⟨s', k', hz₁_box, z₁', ⟨_, hz₁'_box⟩, α', hCont_α', hα'0, hα'1, hAv'⟩
            · obtain ⟨h1a, h1b, h2a, h2b⟩ :=
                hCornerConfine σ₁ σ₂ α' hσ₁ hσ₂ hCont_α' hAv' (by rwa [hα'0]) (by rwa [hα'0])
              rw [hα'1] at h1a h1b h2a h2b
              exact ⟨le_of_lt h1a, le_of_lt h1b, le_of_lt h2a, le_of_lt h2b⟩
            · obtain ⟨h1a, _, h2a, _⟩ :=
                hCornerConfine σ₁ σ₂ α' hσ₁ hσ₂ hCont_α' hAv' (by rwa [hα'0]) (by rwa [hα'0])
              rw [hα'1] at h1a h2a
              rcases hz₁_box with ⟨u_z, ⟨_, huz1, huz2⟩, hEq_z⟩
              rcases hz₁'_box with ⟨u_z', ⟨_, huz'1, huz'2⟩, hEq_z'⟩
              have hu_z_eq : h_tilde_inv z₁ = u_z := by rw [← hEq_z, hLeft_ht]
              have hu_z'_eq : h_tilde_inv z₁' = u_z' := by rw [← hEq_z', hLeft_ht]
              rw [← hu_z_eq] at huz1 huz2
              rw [← hu_z'_eq] at huz'1 huz'2
              exact hCornerBoxQuant σ₁ σ₂ s' k' (h_tilde_inv z₁') (h_tilde_inv z₁)
                hσ₁ hσ₂ huz'1 huz'2 huz1 huz2 h1a h2a
        rcases hu_bounds with ⟨hu1_lo, hu1_hi, hu2_lo, hu2_hi⟩
        refine ⟨?_, ?_⟩
        · rcases hσ₁ with rfl | rfl
          · exact abs_le.mpr ⟨by linarith, by linarith⟩
          · exact abs_le.mpr ⟨by linarith, by linarith⟩
        · rcases hσ₂ with rfl | rfl
          · exact abs_le.mpr ⟨by linarith, by linarith⟩
          · exact abs_le.mpr ⟨by linarith, by linarith⟩

      intro x hx
      rcases le_total c_d (|x 0|) with hge_cd | hle_cd
      · rw [hCol_fc x hx hge_cd, hLeft_ht]
        simp only [sub_self, abs_zero]
        norm_num
      · have hx0_Icc : x 0 ∈ Set.Icc (-c_d) c_d := abs_le.mp hle_cd
        have hx_max : max (|x 1|) (|x 2|) = R_m := by simpa [sub_zero] using hx.2
        obtain ⟨hsx_lo, hsx_hi, hsx_param⟩ := hSqPerim_coord hRm_pos hx_max
        let s_x : ℝ := (sqPerimCoord (x 1) (x 2)).2
        have hx_eq_sx : x = sqTubePerimPt (x 0) (0, 0) R_m s_x := by
          ext j; fin_cases j
          · rfl
          · change x 1 = 0 + (sqPerimParam R_m s_x).1
            rw [zero_add, hsx_param]
          · change x 2 = 0 + (sqPerimParam R_m s_x).2
            rw [zero_add, hsx_param]

        have hFindStrip : ∃ (i : Fin (4 * M)) (s_star : ℝ),
            let i_nxt : Fin (4 * M) := ⟨(i.val + 1) % (4 * M), Nat.mod_lt _ (by omega)⟩
            let s_lo : ℝ := sCutFn i
            let s_hi : ℝ := if i.val + 1 < 4 * M then sCutFn i_nxt else sCutFn ⟨0, by omega⟩ + 8 * R_m
            s_star ∈ Set.Icc s_lo s_hi ∧ x = sqTubePerimPt (x 0) (0, 0) R_m s_star := by
          let i0 : Fin (4 * M) := ⟨0, by omega⟩
          let iL : Fin (4 * M) := ⟨4 * M - 1, by omega⟩
          have hiL_not_lt : ¬ (iL.val + 1 < 4 * M) := by dsimp [iL]; omega
          have hCut_last_lt : sCutFn iL < 8 * R_m :=
            (hPerimNeck_blocks iL).2.2.2 (by dsimp [iL]; omega) |>.2.2
          have hCut_0_pos : 0 < sCutFn i0 :=
            (hPerimNeck_blocks i0).1 (by dsimp [i0]; omega) |>.2.1
          by_cases hlt0 : s_x < sCutFn i0
          · refine ⟨iL, s_x + 8 * R_m, ?_, ?_⟩
            · rw [if_neg hiL_not_lt]
              exact ⟨by linarith, by linarith⟩
            · nth_rw 1 [hx_eq_sx]
              ext j; fin_cases j <;> simp [sqTubePerimPt, BraidClosure.mkR3, hSqPerim_period s_x hRm_pos]
          · by_cases hgeL : sCutFn iL ≤ s_x
            · refine ⟨iL, s_x, ?_, hx_eq_sx⟩
              rw [if_neg hiL_not_lt]
              exact ⟨hgeL, by linarith⟩
            · let S_fin : Finset (Fin (4 * M)) :=
                Finset.univ.filter (fun j : Fin (4 * M) => sCutFn j ≤ s_x)
              have hS_ne : S_fin.Nonempty :=
                ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hlt0⟩⟩
              let i_star : Fin (4 * M) := S_fin.max' hS_ne
              have hi_mem : i_star ∈ S_fin := Finset.max'_mem S_fin hS_ne
              have hi_le : sCutFn i_star ≤ s_x := (Finset.mem_filter.mp hi_mem).2
              have hi_lt_4M : i_star.val + 1 < 4 * M := by
                have hneL : i_star ≠ iL := fun hEq => hgeL (hEq ▸ hi_le)
                have hval_ne : i_star.val ≠ 4 * M - 1 := fun hv => hneL (Fin.ext hv)
                have := i_star.isLt
                omega
              let i_nxt : Fin (4 * M) := ⟨(i_star.val + 1) % (4 * M), Nat.mod_lt _ (by omega)⟩
              have hi_nxt_val : i_nxt.val = i_star.val + 1 := Nat.mod_eq_of_lt hi_lt_4M
              have hsx_lt_nxt : s_x < sCutFn i_nxt := by
                by_contra hge_nxt
                have hmem_nxt : i_nxt ∈ S_fin :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge_nxt⟩
                have hle_max : i_nxt ≤ i_star := Finset.le_max' S_fin i_nxt hmem_nxt
                have hval_le : i_nxt.val ≤ i_star.val := hle_max
                omega
              refine ⟨i_star, s_x, ?_, hx_eq_sx⟩
              rw [if_pos hi_lt_4M]
              exact ⟨hi_le, le_of_lt hsx_lt_nxt⟩

        obtain ⟨i, s_star, hs_star_Icc, hx_eq_star⟩ := hFindStrip
        let i_sc : Fin s_cuts.length := ⟨i.val, by rw [hLen_scuts]; exact i.isLt⟩
        have hi_γ : i.val < γs.length := by rw [hLen_γs]; exact i.isLt
        let i_nxt : Fin (4 * M) := ⟨(i.val + 1) % (4 * M), Nat.mod_lt _ (by omega)⟩
        have hi_nxt_γ : i_nxt.val < γs.length := by rw [hLen_γs]; exact i_nxt.isLt
        let s_lo : ℝ := sCutFn i
        let s_hi : ℝ := if i.val + 1 < 4 * M then sCutFn i_nxt else sCutFn ⟨0, by omega⟩ + 8 * R_m
        have hs_star_lo : s_lo ≤ s_star := hs_star_Icc.1
        have hs_star_hi : s_star ≤ s_hi := hs_star_Icc.2
        have hs_lo_eq : s_cuts[i_sc.val]'i_sc.isLt = s_lo := by
          dsimp only [s_cuts, i_sc, s_lo]; simp [List.getElem_ofFn]
        have hs_hi_eq :
            (if i_sc.val + 1 < s_cuts.length then
              s_cuts[(⟨(i_sc.val + 1) % s_cuts.length,
                Nat.mod_lt _ (Nat.zero_lt_of_lt i_sc.isLt)⟩ : Fin s_cuts.length).val]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i_sc.isLt))
             else s_cuts[0]'(Nat.zero_lt_of_lt i_sc.isLt) + 8 * R_m) = s_hi := by
          dsimp only [i_sc, s_hi]
          simp only [hLen_scuts]
          split_ifs with hlt
          · dsimp only [s_cuts, i_nxt]; simp [List.getElem_ofFn]
          · dsimp only [s_cuts]; simp [List.getElem_ofFn]
        have hx_strip : x ∈ sqTubeStripDom c_d (0, 0) R_m s_lo s_hi :=
          ⟨x 0, hx0_Icc, s_star, hs_star_Icc, hx_eq_star⟩
        have hStrip_i := hStrip_fc i_sc hi_γ
        dsimp only at hStrip_i
        rw [hs_lo_eq, hs_hi_eq] at hStrip_i
        have h_inxt_idx : (i_sc.val + 1) % s_cuts.length = i_nxt.val := by
          dsimp only [i_sc, i_nxt]; rw [hLen_scuts]
        have hDichot :
            f_c x ∈ polyChain3D (γs[i.val]'hi_γ) ∪ polyChain3D (γs[i_nxt.val]'hi_nxt_γ) ∨
            ∃ α : ℝ → R3,
              ContinuousOn α (Set.Icc (0 : ℝ) 1) ∧
              α 0 = h_tilde (sqTubePerimPt c_d (0, 0) R_m ((s_lo + s_hi) / 2)) ∧
              α 1 = f_c x ∧
              ∀ t ∈ Set.Icc (0 : ℝ) 1,
                α t ∈ annSurfCarrier K_core \ ⋃ j : Fin γs.length, polyChain3D (γs[j.val]'j.isLt) := by
          have hraw := hStrip_i x hx_strip
          have hγR_eq : (γs[(i_sc.val + 1) % s_cuts.length]'(by omega)) = (γs[i_nxt.val]'hi_nxt_γ) := by
            congr 1
          simpa only [hγR_eq] using hraw

        let u_mid : R3 := sqTubePerimPt c_d (0, 0) R_m ((s_lo + s_hi) / 2)
        have hz0_big : h_tilde u_mid ∈ annSurfCarrier K_big := by
          have hum_dom : u_mid ∈ sqTubeDom c₁ (0, 0) R_m :=
            hPerimPt_mem_dom (0, 0) ((s_lo + s_hi) / 2) hRm_pos
              (by rw [abs_of_pos hcd_pos]; exact le_of_lt hcd_lt_c1)
          have hmem_col : h_tilde u_mid ∈
              {z : R3 | z ∈ annSurfCarrier K_big ∧ c_a ≤ |h_tilde_inv z 0|} := by
            rw [hK_big.2.2.2.2.2.2.1]
            refine ⟨u_mid, ⟨?_, hum_dom.1, hum_dom.2⟩, rfl⟩
            rw [hPerimPt0, abs_of_pos hcd_pos]; linarith
          exact hmem_col.1
        have hz0_col : c_d ≤ |(h_tilde_inv (h_tilde u_mid)) 0| := by
          rw [hLeft_ht, hPerimPt0, abs_of_pos hcd_pos]
        have hfc_core : f_c x ∈ annSurfCarrier K_core := hCore_fc x hx hle_cd

        have hChain_u_box : ∀ (j : Fin (4 * M)) (hj : j.val < γs.length),
            f_c x ∈ polyChain3D (γs[j.val]'hj) →
            let idx := perimNeckAt m j
            |h_tilde_inv (f_c x) 1 - (neckCenter R_m idx.1 (skFn idx.2)).1| < 9 / 1024 ∧
            |h_tilde_inv (f_c x) 2 - (neckCenter R_m idx.1 (skFn idx.2)).2| < 9 / 1024 := by
          intro j hj hmem
          rcases hChain_in_box j hj hmem with ⟨u, ⟨_, hu1, hu2⟩, hEq⟩
          have hu_eq : h_tilde_inv (f_c x) = u := by rw [← hEq, hLeft_ht]
          rw [hu_eq]
          exact ⟨hu1, hu2⟩

        have hSk_0 : skFn ⟨0, by omega⟩ = -R_m + 1 / 16 := by
          dsimp [skFn]; norm_num
        have hSk_M1 : skFn ⟨M - 1, by omega⟩ = R_m - 1 / 16 := by
          dsimp only [skFn]
          have hcast : ((M - 1 + 1 : ℕ) : ℝ) = (M : ℝ) := by
            exact_mod_cast (by omega : M - 1 + 1 = M)
          rw [hcast]
          have h2Rm : 2 * R_m = ((M : ℝ) + 1) / 16 := by rw [hM_add1]; dsimp [R_m]; ring
          linarith

        by_cases hB0 : i.val < M
        · by_cases hLast0 : i.val + 1 < M
          · 
            let s0 : Fin 4 := ⟨0, by decide⟩
            let k₀ : Fin M := ⟨i.val, hB0⟩
            let k₁ : Fin M := ⟨i.val + 1, hLast0⟩
            have hp_i : perimNeckAt m i = (s0, k₀) := (hPerimNeck_blocks i).1 hB0 |>.1
            have hi_lt4 : i.val + 1 < 4 * M := by omega
            have hinxt_val : i_nxt.val = i.val + 1 := Nat.mod_eq_of_lt hi_lt4
            have hp_nxt : perimNeckAt m i_nxt = (s0, k₁) := by
              obtain ⟨hp, _⟩ := (hPerimNeck_blocks i_nxt).1 (by rw [hinxt_val]; exact hLast0)
              exact hp.trans (Prod.ext rfl (Fin.ext hinxt_val))
            have hslo_val : s_lo = R_m + (skFn k₀ + rtFn s0 k₀) := by
              dsimp only [s_lo, sCutFn]; rw [hp_i]; unfold neckCutPerimVal; dsimp only [s0]; simp
            have hshi_val : s_hi = R_m + (skFn k₁ + rtFn s0 k₁) := by
              dsimp only [s_hi]; rw [if_pos hi_lt4]; dsimp only [sCutFn]; rw [hp_nxt]
              unfold neckCutPerimVal; dsimp only [s0]; simp
            have hsk0 := hSk_bounds k₀; have hsk1 := hSk_bounds k₁
            have hrt0 := hRt_bounds s0 k₀; have hrt1 := hRt_bounds s0 k₁
            have hsk_step : skFn k₁ = skFn k₀ + 1 / 16 := by
              have := hSk_diff k₀ k₁; dsimp [k₀, k₁] at this; push_cast at this; linarith
            have hx_eval := @hSqPerim_eval R_m s_star hRm_pos (by linarith) (by linarith)
            rw [if_pos (by linarith)] at hx_eval
            have hrx : radCoord s0 x = R_m := by
              rw [hx_eq_star]; dsimp only [s0]; rw [(hRad_perim _ _ _).1, hx_eval]
            have htx_lo : skFn k₀ + 7 / 1024 ≤ tanCoord s0 x := by
              rw [hx_eq_star]; dsimp only [s0]; rw [(hRad_perim _ _ _).2.1, hx_eval]; dsimp only; linarith
            have htx_hi : tanCoord s0 x ≤ skFn k₁ + 9 / 1024 := by
              rw [hx_eq_star]; dsimp only [s0]; rw [(hRad_perim _ _ _).2.1, hx_eval]; dsimp only; linarith
            refine hFinishStraight s0 k₀ k₁ x (f_c x) rfl hrx htx_lo htx_hi ?_
            rcases hDichot with (hL | hR) | ⟨α, hCont_α, hα0, hα1, hα_av⟩
            · have hb := hChain_u_box i hi_γ hL; rw [hp_i] at hb; exact Or.inl hb
            · have hb := hChain_u_box i_nxt hi_nxt_γ hR; rw [hp_nxt] at hb; exact Or.inr (Or.inl hb)
            · right; right
              have hm_eval := hSqPerim_eval hRm_pos
                (show 0 ≤ (s_lo + s_hi) / 2 by linarith) (show (s_lo + s_hi) / 2 < 8 * R_m by linarith)
              rw [if_pos (by linarith)] at hm_eval
              refine ⟨h_tilde u_mid, α, hz0_big, hz0_col, hfc_core, hCont_α, hα0, hα1, hα_av, ?_, ?_, ?_⟩
              · rw [hLeft_ht]; dsimp only [s0, u_mid]; rw [(hRad_perim _ _ _).1, hm_eval]; dsimp only; linarith
              · rw [hLeft_ht]; dsimp only [s0, u_mid]; rw [(hRad_perim _ _ _).2.1, hm_eval]; dsimp only; linarith
              · rw [hLeft_ht]; dsimp only [s0, u_mid]; rw [(hRad_perim _ _ _).2.1, hm_eval]; dsimp only; linarith
          · 
            have hi_eq : i.val = M - 1 := by omega
            let kM : Fin M := ⟨M - 1, by omega⟩
            have hp_i : perimNeckAt m i = (⟨0, by decide⟩, kM) := by
              obtain ⟨hp, _⟩ := (hPerimNeck_blocks i).1 hB0
              exact hp.trans (Prod.ext rfl (Fin.ext hi_eq))
            have hi_lt4 : i.val + 1 < 4 * M := by omega
            have hinxt_val : i_nxt.val = M := by
              change (i.val + 1) % (4 * M) = M; rw [Nat.mod_eq_of_lt hi_lt4]; omega
            have hp_nxt : perimNeckAt m i_nxt = (⟨1, by decide⟩, kM) := by
              obtain ⟨hp, _⟩ := (hPerimNeck_blocks i_nxt).2.1 (by omega) (by omega)
              exact hp.trans (Prod.ext rfl (Fin.ext (by dsimp [kM]; omega)))
            have hslo_val : s_lo = 2 * R_m - 1 / 16 + rtFn ⟨0, by decide⟩ kM := by
              dsimp only [s_lo, sCutFn]; rw [hp_i]; unfold neckCutPerimVal; simp only [↓reduceIte]
              rw [hSk_M1]; ring
            have hshi_val : s_hi = 2 * R_m + 1 / 16 - rtFn ⟨1, by decide⟩ kM := by
              dsimp only [s_hi]; rw [if_pos hi_lt4]; dsimp only [sCutFn]; rw [hp_nxt]
              unfold neckCutPerimVal; simp only [show ¬ (1 : ℕ) = 0 by decide, ↓reduceIte]
              rw [hSk_M1]; ring
            have hrtL := hRt_bounds ⟨0, by decide⟩ kM
            have hrtR := hRt_bounds ⟨1, by decide⟩ kM
            have hx_eval := @hSqPerim_eval R_m s_star hRm_pos (by linarith) (by linarith)
            have hx_box : R_m - 73 / 1024 ≤ (1 : ℝ) * x 1 ∧ (1 : ℝ) * x 1 ≤ R_m + 9 / 1024 ∧
                R_m - 73 / 1024 ≤ (1 : ℝ) * x 2 ∧ (1 : ℝ) * x 2 ≤ R_m + 9 / 1024 := by
              rw [hx_eq_star]; dsimp [sqTubePerimPt, BraidClosure.mkR3]
              rw [hx_eval]
              by_cases hs2 : s_star < 2 * R_m
              · rw [if_pos hs2]; dsimp only
                exact ⟨by linarith, by linarith, by linarith, by linarith⟩
              · rw [if_neg hs2, if_pos (by linarith)]; dsimp only
                exact ⟨by linarith, by linarith, by linarith, by linarith⟩
            refine hFinishCorner 1 1 x (f_c x) (Or.inl rfl) (Or.inl rfl)
              hx_box.1 hx_box.2.1 hx_box.2.2.1 hx_box.2.2.2 ?_
            rcases hDichot with (hL | hR) | ⟨α, hCont_α, hα0, hα1, hα_av⟩
            · left
              have hb := hChain_u_box i hi_γ hL; rw [hp_i] at hb
              simp only [neckCenter] at hb; rw [hSk_M1] at hb
              rcases abs_lt.mp hb.1 with ⟨h1a, h1b⟩; rcases abs_lt.mp hb.2 with ⟨h2a, h2b⟩
              exact ⟨by linarith, by linarith, by linarith, by linarith⟩
            · left
              have hb := hChain_u_box i_nxt hi_nxt_γ hR; rw [hp_nxt] at hb
              simp only [neckCenter] at hb; rw [hSk_M1] at hb
              rcases abs_lt.mp hb.1 with ⟨h1a, h1b⟩; rcases abs_lt.mp hb.2 with ⟨h2a, h2b⟩
              exact ⟨by linarith, by linarith, by linarith, by linarith⟩
            · right
              have hm_eval := hSqPerim_eval hRm_pos
                (show 0 ≤ (s_lo + s_hi) / 2 by linarith) (show (s_lo + s_hi) / 2 < 8 * R_m by linarith)
              refine ⟨h_tilde u_mid, α, hz0_big, hz0_col, hfc_core, hCont_α, hα0, hα1, hα_av, ?_⟩
              rw [hLeft_ht]; dsimp [u_mid, sqTubePerimPt, BraidClosure.mkR3]; rw [hm_eval]
              by_cases hm2 : (s_lo + s_hi) / 2 < 2 * R_m
              · rw [if_pos hm2]; dsimp only; exact ⟨by linarith, by linarith⟩
              · rw [if_neg hm2, if_pos (by linarith)]; dsimp only; exact ⟨by linarith, by linarith⟩
        · by_cases hB1 : i.val < 2 * M
          · by_cases hLast1 : i.val + 1 < 2 * M
            · 
              let s1 : Fin 4 := ⟨1, by decide⟩
              let k₀ : Fin M := ⟨2 * M - 1 - (i.val + 1), by omega⟩
              let k₁ : Fin M := ⟨2 * M - 1 - i.val, by omega⟩
              have hk01 : k₁.val = k₀.val + 1 := by dsimp [k₀, k₁]; omega
              have hp_i : perimNeckAt m i = (s1, k₁) :=
                (hPerimNeck_blocks i).2.1 (not_lt.mp hB0) hB1 |>.1
              have hi_lt4 : i.val + 1 < 4 * M := by omega
              have hinxt_val : i_nxt.val = i.val + 1 := Nat.mod_eq_of_lt hi_lt4
              have hp_nxt : perimNeckAt m i_nxt = (s1, k₀) := by
                obtain ⟨hp, _⟩ := (hPerimNeck_blocks i_nxt).2.1 (by omega) (by omega)
                exact hp.trans (Prod.ext rfl (Fin.ext (by dsimp [k₀]; omega)))
              have hslo_val : s_lo = 3 * R_m - (skFn k₁ + rtFn s1 k₁) := by
                dsimp only [s_lo, sCutFn]; rw [hp_i]
                unfold neckCutPerimVal; dsimp only [s1]; simp
              have hshi_val : s_hi = 3 * R_m - (skFn k₀ + rtFn s1 k₀) := by
                dsimp only [s_hi]; rw [if_pos hi_lt4]; dsimp only [sCutFn]; rw [hp_nxt]
                unfold neckCutPerimVal; dsimp only [s1]; simp
              have hsk0 := hSk_bounds k₀; have hsk1 := hSk_bounds k₁
              have hrt0 := hRt_bounds s1 k₀; have hrt1 := hRt_bounds s1 k₁
              have hsk_step : skFn k₁ = skFn k₀ + 1 / 16 := by
                have := hSk_diff k₀ k₁; rw [hk01] at this; push_cast at this; linarith
              have hx_eval := @hSqPerim_eval R_m s_star hRm_pos (by linarith) (by linarith)
              rw [if_neg (by linarith), if_pos (by linarith)] at hx_eval
              have hrx : radCoord s1 x = R_m := by
                rw [hx_eq_star]; dsimp only [s1]; rw [(hRad_perim _ _ _).2.2.1, hx_eval]
              have htx_lo : skFn k₀ + 7 / 1024 ≤ tanCoord s1 x := by
                rw [hx_eq_star]; dsimp only [s1]; rw [(hRad_perim _ _ _).2.2.2.1, hx_eval]; dsimp only; linarith
              have htx_hi : tanCoord s1 x ≤ skFn k₁ + 9 / 1024 := by
                rw [hx_eq_star]; dsimp only [s1]; rw [(hRad_perim _ _ _).2.2.2.1, hx_eval]; dsimp only; linarith
              refine hFinishStraight s1 k₀ k₁ x (f_c x) hk01 hrx htx_lo htx_hi ?_
              rcases hDichot with (hL | hR) | ⟨α, hCont_α, hα0, hα1, hα_av⟩
              · have hb := hChain_u_box i hi_γ hL; rw [hp_i] at hb; exact Or.inr (Or.inl hb)
              · have hb := hChain_u_box i_nxt hi_nxt_γ hR; rw [hp_nxt] at hb; exact Or.inl hb
              · right; right
                have hm_eval := hSqPerim_eval hRm_pos
                  (show 0 ≤ (s_lo + s_hi) / 2 by linarith) (show (s_lo + s_hi) / 2 < 8 * R_m by linarith)
                rw [if_neg (by linarith), if_pos (by linarith)] at hm_eval
                refine ⟨h_tilde u_mid, α, hz0_big, hz0_col, hfc_core, hCont_α, hα0, hα1, hα_av, ?_, ?_, ?_⟩
                · rw [hLeft_ht]; dsimp only [s1, u_mid]; rw [(hRad_perim _ _ _).2.2.1, hm_eval]; dsimp only; linarith
                · rw [hLeft_ht]; dsimp only [s1, u_mid]; rw [(hRad_perim _ _ _).2.2.2.1, hm_eval]; dsimp only; linarith
                · rw [hLeft_ht]; dsimp only [s1, u_mid]; rw [(hRad_perim _ _ _).2.2.2.1, hm_eval]; dsimp only; linarith
            · 
              have hi_eq : i.val = 2 * M - 1 := by omega
              let kZ : Fin M := ⟨0, by omega⟩
              let kM : Fin M := ⟨M - 1, by omega⟩
              have hp_i : perimNeckAt m i = (⟨1, by decide⟩, kZ) := by
                obtain ⟨hp, _⟩ := (hPerimNeck_blocks i).2.1 (not_lt.mp hB0) hB1
                exact hp.trans (Prod.ext rfl (Fin.ext (by dsimp [kZ]; omega)))
              have hi_lt4 : i.val + 1 < 4 * M := by omega
              have hinxt_val : i_nxt.val = 2 * M := by
                change (i.val + 1) % (4 * M) = 2 * M; rw [Nat.mod_eq_of_lt hi_lt4]; omega
              have hp_nxt : perimNeckAt m i_nxt = (⟨2, by decide⟩, kM) := by
                obtain ⟨hp, _⟩ := (hPerimNeck_blocks i_nxt).2.2.1 (by omega) (by omega)
                exact hp.trans (Prod.ext rfl (Fin.ext (by dsimp [kM]; omega)))
              have hslo_val : s_lo = 4 * R_m - 1 / 16 - rtFn ⟨1, by decide⟩ kZ := by
                dsimp only [s_lo, sCutFn]; rw [hp_i]; unfold neckCutPerimVal
                simp only [show ¬ (1 : ℕ) = 0 by decide, ↓reduceIte]; rw [hSk_0]; ring
              have hshi_val : s_hi = 4 * R_m + 1 / 16 - rtFn ⟨2, by decide⟩ kM := by
                dsimp only [s_hi]; rw [if_pos hi_lt4]; dsimp only [sCutFn]; rw [hp_nxt]
                unfold neckCutPerimVal
                simp only [show ¬ (2 : ℕ) = 0 by decide, show ¬ (2 : ℕ) = 1 by decide, ↓reduceIte]
                rw [hSk_M1]; ring
              have hrtL := hRt_bounds ⟨1, by decide⟩ kZ
              have hrtR := hRt_bounds ⟨2, by decide⟩ kM
              have hx_eval := @hSqPerim_eval R_m s_star hRm_pos (by linarith) (by linarith)
              have hx_box : R_m - 73 / 1024 ≤ (-1 : ℝ) * x 1 ∧ (-1 : ℝ) * x 1 ≤ R_m + 9 / 1024 ∧
                  R_m - 73 / 1024 ≤ (1 : ℝ) * x 2 ∧ (1 : ℝ) * x 2 ≤ R_m + 9 / 1024 := by
                rw [hx_eq_star]; dsimp [sqTubePerimPt, BraidClosure.mkR3]
                rw [hx_eval, if_neg (by linarith)]
                by_cases hs4 : s_star < 4 * R_m
                · rw [if_pos hs4]; dsimp only
                  exact ⟨by linarith, by linarith, by linarith, by linarith⟩
                · rw [if_neg hs4, if_pos (by linarith)]; dsimp only
                  exact ⟨by linarith, by linarith, by linarith, by linarith⟩
              refine hFinishCorner (-1) 1 x (f_c x) (Or.inr rfl) (Or.inl rfl)
                hx_box.1 hx_box.2.1 hx_box.2.2.1 hx_box.2.2.2 ?_
              rcases hDichot with (hL | hR) | ⟨α, hCont_α, hα0, hα1, hα_av⟩
              · left
                have hb := hChain_u_box i hi_γ hL; rw [hp_i] at hb
                simp only [neckCenter] at hb; rw [hSk_0] at hb
                rcases abs_lt.mp hb.1 with ⟨h1a, h1b⟩; rcases abs_lt.mp hb.2 with ⟨h2a, h2b⟩
                exact ⟨by linarith, by linarith, by linarith, by linarith⟩
              · left
                have hb := hChain_u_box i_nxt hi_nxt_γ hR; rw [hp_nxt] at hb
                simp only [neckCenter] at hb; rw [hSk_M1] at hb
                rcases abs_lt.mp hb.1 with ⟨h1a, h1b⟩; rcases abs_lt.mp hb.2 with ⟨h2a, h2b⟩
                exact ⟨by linarith, by linarith, by linarith, by linarith⟩
              · right
                have hm_eval := hSqPerim_eval hRm_pos
                  (show 0 ≤ (s_lo + s_hi) / 2 by linarith) (show (s_lo + s_hi) / 2 < 8 * R_m by linarith)
                rw [if_neg (by linarith)] at hm_eval
                refine ⟨h_tilde u_mid, α, hz0_big, hz0_col, hfc_core, hCont_α, hα0, hα1, hα_av, ?_⟩
                rw [hLeft_ht]; dsimp [u_mid, sqTubePerimPt, BraidClosure.mkR3]; rw [hm_eval]
                by_cases hm4 : (s_lo + s_hi) / 2 < 4 * R_m
                · rw [if_pos hm4]; dsimp only; exact ⟨by linarith, by linarith⟩
                · rw [if_neg hm4, if_pos (by linarith)]; dsimp only; exact ⟨by linarith, by linarith⟩
          · by_cases hB2 : i.val < 3 * M
            · by_cases hLast2 : i.val + 1 < 3 * M
              · 
                let s2 : Fin 4 := ⟨2, by decide⟩
                let k₀ : Fin M := ⟨3 * M - 1 - (i.val + 1), by omega⟩
                let k₁ : Fin M := ⟨3 * M - 1 - i.val, by omega⟩
                have hk01 : k₁.val = k₀.val + 1 := by dsimp [k₀, k₁]; omega
                have hp_i : perimNeckAt m i = (s2, k₁) :=
                  (hPerimNeck_blocks i).2.2.1 (not_lt.mp hB1) hB2 |>.1
                have hi_lt4 : i.val + 1 < 4 * M := by omega
                have hinxt_val : i_nxt.val = i.val + 1 := Nat.mod_eq_of_lt hi_lt4
                have hp_nxt : perimNeckAt m i_nxt = (s2, k₀) := by
                  obtain ⟨hp, _⟩ := (hPerimNeck_blocks i_nxt).2.2.1 (by omega) (by omega)
                  exact hp.trans (Prod.ext rfl (Fin.ext (by dsimp [k₀]; omega)))
                have hslo_val : s_lo = 5 * R_m - (skFn k₁ + rtFn s2 k₁) := by
                  dsimp only [s_lo, sCutFn]; rw [hp_i]; unfold neckCutPerimVal; dsimp only [s2]; simp
                have hshi_val : s_hi = 5 * R_m - (skFn k₀ + rtFn s2 k₀) := by
                  dsimp only [s_hi]; rw [if_pos hi_lt4]; dsimp only [sCutFn]; rw [hp_nxt]
                  unfold neckCutPerimVal; dsimp only [s2]; simp
                have hsk0 := hSk_bounds k₀; have hsk1 := hSk_bounds k₁
                have hrt0 := hRt_bounds s2 k₀; have hrt1 := hRt_bounds s2 k₁
                have hsk_step : skFn k₁ = skFn k₀ + 1 / 16 := by
                  have := hSk_diff k₀ k₁; rw [hk01] at this; push_cast at this; linarith
                have hx_eval := @hSqPerim_eval R_m s_star hRm_pos (by linarith) (by linarith)
                rw [if_neg (by linarith), if_neg (by linarith), if_pos (by linarith)] at hx_eval
                have hrx : radCoord s2 x = R_m := by
                  rw [hx_eq_star]; dsimp only [s2]; rw [(hRad_perim _ _ _).2.2.2.2.1, hx_eval]; dsimp only; ring
                have htx_lo : skFn k₀ + 7 / 1024 ≤ tanCoord s2 x := by
                  rw [hx_eq_star]; dsimp only [s2]; rw [(hRad_perim _ _ _).2.2.2.2.2.1, hx_eval]; dsimp only; linarith
                have htx_hi : tanCoord s2 x ≤ skFn k₁ + 9 / 1024 := by
                  rw [hx_eq_star]; dsimp only [s2]; rw [(hRad_perim _ _ _).2.2.2.2.2.1, hx_eval]; dsimp only; linarith
                refine hFinishStraight s2 k₀ k₁ x (f_c x) hk01 hrx htx_lo htx_hi ?_
                rcases hDichot with (hL | hR) | ⟨α, hCont_α, hα0, hα1, hα_av⟩
                · have hb := hChain_u_box i hi_γ hL; rw [hp_i] at hb; exact Or.inr (Or.inl hb)
                · have hb := hChain_u_box i_nxt hi_nxt_γ hR; rw [hp_nxt] at hb; exact Or.inl hb
                · right; right
                  have hm_eval := hSqPerim_eval hRm_pos
                    (show 0 ≤ (s_lo + s_hi) / 2 by linarith) (show (s_lo + s_hi) / 2 < 8 * R_m by linarith)
                  rw [if_neg (by linarith), if_neg (by linarith), if_pos (by linarith)] at hm_eval
                  refine ⟨h_tilde u_mid, α, hz0_big, hz0_col, hfc_core, hCont_α, hα0, hα1, hα_av, ?_, ?_, ?_⟩
                  · rw [hLeft_ht]; dsimp only [s2, u_mid]; rw [(hRad_perim _ _ _).2.2.2.2.1, hm_eval]; dsimp only; linarith
                  · rw [hLeft_ht]; dsimp only [s2, u_mid]; rw [(hRad_perim _ _ _).2.2.2.2.2.1, hm_eval]; dsimp only; linarith
                  · rw [hLeft_ht]; dsimp only [s2, u_mid]; rw [(hRad_perim _ _ _).2.2.2.2.2.1, hm_eval]; dsimp only; linarith
              · 
                have hi_eq : i.val = 3 * M - 1 := by omega
                let kZ : Fin M := ⟨0, by omega⟩
                have hp_i : perimNeckAt m i = (⟨2, by decide⟩, kZ) := by
                  obtain ⟨hp, _⟩ := (hPerimNeck_blocks i).2.2.1 (not_lt.mp hB1) hB2
                  exact hp.trans (Prod.ext rfl (Fin.ext (by dsimp [kZ]; omega)))
                have hi_lt4 : i.val + 1 < 4 * M := by omega
                have hinxt_val : i_nxt.val = 3 * M := by
                  change (i.val + 1) % (4 * M) = 3 * M; rw [Nat.mod_eq_of_lt hi_lt4]; omega
                have hp_nxt : perimNeckAt m i_nxt = (⟨3, by decide⟩, kZ) := by
                  obtain ⟨hp, _⟩ := (hPerimNeck_blocks i_nxt).2.2.2 (by omega)
                  exact hp.trans (Prod.ext rfl (Fin.ext (by dsimp [kZ]; omega)))
                have hslo_val : s_lo = 6 * R_m - 1 / 16 - rtFn ⟨2, by decide⟩ kZ := by
                  dsimp only [s_lo, sCutFn]; rw [hp_i]; unfold neckCutPerimVal
                  simp only [show ¬ (2 : ℕ) = 0 by decide, show ¬ (2 : ℕ) = 1 by decide, ↓reduceIte]
                  rw [hSk_0]; ring
                have hshi_val : s_hi = 6 * R_m + 1 / 16 + rtFn ⟨3, by decide⟩ kZ := by
                  dsimp only [s_hi]; rw [if_pos hi_lt4]; dsimp only [sCutFn]; rw [hp_nxt]
                  unfold neckCutPerimVal
                  simp only [show ¬ (3 : ℕ) = 0 by decide, show ¬ (3 : ℕ) = 1 by decide,
                    show ¬ (3 : ℕ) = 2 by decide, ↓reduceIte]
                  rw [hSk_0]; ring
                have hrtL := hRt_bounds ⟨2, by decide⟩ kZ
                have hrtR := hRt_bounds ⟨3, by decide⟩ kZ
                have hx_eval := @hSqPerim_eval R_m s_star hRm_pos (by linarith) (by linarith)
                have hx_box : R_m - 73 / 1024 ≤ (-1 : ℝ) * x 1 ∧ (-1 : ℝ) * x 1 ≤ R_m + 9 / 1024 ∧
                    R_m - 73 / 1024 ≤ (-1 : ℝ) * x 2 ∧ (-1 : ℝ) * x 2 ≤ R_m + 9 / 1024 := by
                  rw [hx_eq_star]; dsimp [sqTubePerimPt, BraidClosure.mkR3]
                  rw [hx_eval, if_neg (by linarith), if_neg (by linarith)]
                  by_cases hs6 : s_star < 6 * R_m
                  · rw [if_pos hs6]; dsimp only
                    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
                  · rw [if_neg hs6]; dsimp only
                    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
                refine hFinishCorner (-1) (-1) x (f_c x) (Or.inr rfl) (Or.inr rfl)
                  hx_box.1 hx_box.2.1 hx_box.2.2.1 hx_box.2.2.2 ?_
                rcases hDichot with (hL | hR) | ⟨α, hCont_α, hα0, hα1, hα_av⟩
                · left
                  have hb := hChain_u_box i hi_γ hL; rw [hp_i] at hb
                  simp only [neckCenter] at hb; rw [hSk_0] at hb
                  rcases abs_lt.mp hb.1 with ⟨h1a, h1b⟩; rcases abs_lt.mp hb.2 with ⟨h2a, h2b⟩
                  exact ⟨by linarith, by linarith, by linarith, by linarith⟩
                · left
                  have hb := hChain_u_box i_nxt hi_nxt_γ hR; rw [hp_nxt] at hb
                  simp only [neckCenter] at hb; rw [hSk_0] at hb
                  rcases abs_lt.mp hb.1 with ⟨h1a, h1b⟩; rcases abs_lt.mp hb.2 with ⟨h2a, h2b⟩
                  exact ⟨by linarith, by linarith, by linarith, by linarith⟩
                · right
                  have hm_eval := hSqPerim_eval hRm_pos
                    (show 0 ≤ (s_lo + s_hi) / 2 by linarith) (show (s_lo + s_hi) / 2 < 8 * R_m by linarith)
                  rw [if_neg (by linarith), if_neg (by linarith)] at hm_eval
                  refine ⟨h_tilde u_mid, α, hz0_big, hz0_col, hfc_core, hCont_α, hα0, hα1, hα_av, ?_⟩
                  rw [hLeft_ht]; dsimp [u_mid, sqTubePerimPt, BraidClosure.mkR3]; rw [hm_eval]
                  by_cases hm6 : (s_lo + s_hi) / 2 < 6 * R_m
                  · rw [if_pos hm6]; dsimp only; exact ⟨by linarith, by linarith⟩
                  · rw [if_neg hm6]; dsimp only; exact ⟨by linarith, by linarith⟩
            · by_cases hLast3 : i.val + 1 < 4 * M
              · 
                let s3 : Fin 4 := ⟨3, by decide⟩
                let k₀ : Fin M := ⟨i.val - 3 * M, by have := i.isLt; omega⟩
                let k₁ : Fin M := ⟨i.val + 1 - 3 * M, by omega⟩
                have hk01 : k₁.val = k₀.val + 1 := by dsimp [k₀, k₁]; omega
                have hp_i : perimNeckAt m i = (s3, k₀) :=
                  (hPerimNeck_blocks i).2.2.2 (not_lt.mp hB2) |>.1
                have hinxt_val : i_nxt.val = i.val + 1 := Nat.mod_eq_of_lt hLast3
                have hp_nxt : perimNeckAt m i_nxt = (s3, k₁) := by
                  obtain ⟨hp, _⟩ := (hPerimNeck_blocks i_nxt).2.2.2 (by omega)
                  exact hp.trans (Prod.ext rfl (Fin.ext (by dsimp [k₁]; omega)))
                have hslo_val : s_lo = 7 * R_m + (skFn k₀ + rtFn s3 k₀) := by
                  dsimp only [s_lo, sCutFn]; rw [hp_i]; unfold neckCutPerimVal; dsimp only [s3]; simp
                have hshi_val : s_hi = 7 * R_m + (skFn k₁ + rtFn s3 k₁) := by
                  dsimp only [s_hi]; rw [if_pos hLast3]; dsimp only [sCutFn]; rw [hp_nxt]
                  unfold neckCutPerimVal; dsimp only [s3]; simp
                have hsk0 := hSk_bounds k₀; have hsk1 := hSk_bounds k₁
                have hrt0 := hRt_bounds s3 k₀; have hrt1 := hRt_bounds s3 k₁
                have hsk_step : skFn k₁ = skFn k₀ + 1 / 16 := by
                  have := hSk_diff k₀ k₁; rw [hk01] at this; push_cast at this; linarith
                have hx_eval := @hSqPerim_eval R_m s_star hRm_pos (by linarith) (by linarith)
                rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)] at hx_eval
                have hrx : radCoord s3 x = R_m := by
                  rw [hx_eq_star]; dsimp only [s3]; rw [(hRad_perim _ _ _).2.2.2.2.2.2.1, hx_eval]; dsimp only; ring
                have htx_lo : skFn k₀ + 7 / 1024 ≤ tanCoord s3 x := by
                  rw [hx_eq_star]; dsimp only [s3]; rw [(hRad_perim _ _ _).2.2.2.2.2.2.2, hx_eval]; dsimp only; linarith
                have htx_hi : tanCoord s3 x ≤ skFn k₁ + 9 / 1024 := by
                  rw [hx_eq_star]; dsimp only [s3]; rw [(hRad_perim _ _ _).2.2.2.2.2.2.2, hx_eval]; dsimp only; linarith
                refine hFinishStraight s3 k₀ k₁ x (f_c x) hk01 hrx htx_lo htx_hi ?_
                rcases hDichot with (hL | hR) | ⟨α, hCont_α, hα0, hα1, hα_av⟩
                · have hb := hChain_u_box i hi_γ hL; rw [hp_i] at hb; exact Or.inl hb
                · have hb := hChain_u_box i_nxt hi_nxt_γ hR; rw [hp_nxt] at hb; exact Or.inr (Or.inl hb)
                · right; right
                  have hm_eval := hSqPerim_eval hRm_pos
                    (show 0 ≤ (s_lo + s_hi) / 2 by linarith) (show (s_lo + s_hi) / 2 < 8 * R_m by linarith)
                  rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)] at hm_eval
                  refine ⟨h_tilde u_mid, α, hz0_big, hz0_col, hfc_core, hCont_α, hα0, hα1, hα_av, ?_, ?_, ?_⟩
                  · rw [hLeft_ht]; dsimp only [s3, u_mid]; rw [(hRad_perim _ _ _).2.2.2.2.2.2.1, hm_eval]; dsimp only; linarith
                  · rw [hLeft_ht]; dsimp only [s3, u_mid]; rw [(hRad_perim _ _ _).2.2.2.2.2.2.2, hm_eval]; dsimp only; linarith
                  · rw [hLeft_ht]; dsimp only [s3, u_mid]; rw [(hRad_perim _ _ _).2.2.2.2.2.2.2, hm_eval]; dsimp only; linarith
              · 
                have hi_eq : i.val = 4 * M - 1 := by have := i.isLt; omega
                let kZ : Fin M := ⟨0, by omega⟩
                let kM : Fin M := ⟨M - 1, by omega⟩
                have hp_i : perimNeckAt m i = (⟨3, by decide⟩, kM) := by
                  obtain ⟨hp, _⟩ := (hPerimNeck_blocks i).2.2.2 (not_lt.mp hB2)
                  exact hp.trans (Prod.ext rfl (Fin.ext (by dsimp [kM]; omega)))
                have hinxt_eq : i_nxt = ⟨0, by omega⟩ := by
                  apply Fin.ext
                  change (i.val + 1) % (4 * M) = 0
                  rw [show i.val + 1 = 4 * M by omega, Nat.mod_self]
                have hp_nxt : perimNeckAt m i_nxt = (⟨0, by decide⟩, kZ) := by
                  rw [hinxt_eq]
                  exact (hPerimNeck_blocks ⟨0, by omega⟩).1 (by simp; omega) |>.1
                have hslo_val : s_lo = 8 * R_m - 1 / 16 + rtFn ⟨3, by decide⟩ kM := by
                  dsimp only [s_lo, sCutFn]; rw [hp_i]; unfold neckCutPerimVal
                  simp only [show ¬ (3 : ℕ) = 0 by decide, show ¬ (3 : ℕ) = 1 by decide,
                    show ¬ (3 : ℕ) = 2 by decide, ↓reduceIte]
                  rw [hSk_M1]; ring
                have hshi_val : s_hi = 8 * R_m + 1 / 16 + rtFn ⟨0, by decide⟩ kZ := by
                  dsimp only [s_hi]; rw [if_neg hLast3]; dsimp only [sCutFn]
                  rw [(hPerimNeck_blocks ⟨0, by omega⟩).1 (by simp; omega) |>.1]
                  unfold neckCutPerimVal; simp only [↓reduceIte]; rw [hSk_0]; ring
                have hrtL := hRt_bounds ⟨3, by decide⟩ kM
                have hrtR := hRt_bounds ⟨0, by decide⟩ kZ
                have hx_box : R_m - 73 / 1024 ≤ (1 : ℝ) * x 1 ∧ (1 : ℝ) * x 1 ≤ R_m + 9 / 1024 ∧
                    R_m - 73 / 1024 ≤ (-1 : ℝ) * x 2 ∧ (-1 : ℝ) * x 2 ≤ R_m + 9 / 1024 := by
                  rw [hx_eq_star]; dsimp [sqTubePerimPt, BraidClosure.mkR3]
                  by_cases hs8 : s_star < 8 * R_m
                  · have hx_eval := @hSqPerim_eval R_m s_star hRm_pos (by linarith) hs8
                    rw [hx_eval, if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
                    dsimp only
                    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
                  · have hshift : sqPerimParam R_m s_star = sqPerimParam R_m (s_star - 8 * R_m) := by
                      have := hSqPerim_period (s_star - 8 * R_m) hRm_pos
                      rwa [sub_add_cancel] at this
                    have hx_eval := @hSqPerim_eval R_m (s_star - 8 * R_m) hRm_pos
                      (by linarith) (by linarith)
                    rw [hshift, hx_eval, if_pos (by linarith)]
                    dsimp only
                    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
                refine hFinishCorner 1 (-1) x (f_c x) (Or.inl rfl) (Or.inr rfl)
                  hx_box.1 hx_box.2.1 hx_box.2.2.1 hx_box.2.2.2 ?_
                rcases hDichot with (hL | hR) | ⟨α, hCont_α, hα0, hα1, hα_av⟩
                · left
                  have hb := hChain_u_box i hi_γ hL; rw [hp_i] at hb
                  simp only [neckCenter] at hb; rw [hSk_M1] at hb
                  rcases abs_lt.mp hb.1 with ⟨h1a, h1b⟩; rcases abs_lt.mp hb.2 with ⟨h2a, h2b⟩
                  exact ⟨by linarith, by linarith, by linarith, by linarith⟩
                · left
                  have hb := hChain_u_box i_nxt hi_nxt_γ hR; rw [hp_nxt] at hb
                  simp only [neckCenter] at hb; rw [hSk_0] at hb
                  rcases abs_lt.mp hb.1 with ⟨h1a, h1b⟩; rcases abs_lt.mp hb.2 with ⟨h2a, h2b⟩
                  exact ⟨by linarith, by linarith, by linarith, by linarith⟩
                · right
                  have hm_shift : sqPerimParam R_m ((s_lo + s_hi) / 2) =
                      sqPerimParam R_m ((s_lo + s_hi) / 2 - 8 * R_m) := by
                    have := hSqPerim_period ((s_lo + s_hi) / 2 - 8 * R_m) hRm_pos
                    rwa [sub_add_cancel] at this
                  have hm_eval := hSqPerim_eval hRm_pos
                    (show 0 ≤ (s_lo + s_hi) / 2 - 8 * R_m by linarith)
                    (show (s_lo + s_hi) / 2 - 8 * R_m < 8 * R_m by linarith)
                  rw [if_pos (by linarith)] at hm_eval
                  refine ⟨h_tilde u_mid, α, hz0_big, hz0_col, hfc_core, hCont_α, hα0, hα1, hα_av, ?_⟩
                  rw [hLeft_ht]; dsimp [u_mid, sqTubePerimPt, BraidClosure.mkR3]
                  rw [hm_shift, hm_eval]; dsimp only
                  exact ⟨by linarith, by linarith⟩


theorem two_sided_annulus_cap_sphere_collar (_hTK : PAOrientedToolkitProp)
    (η : ℝ) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (h_tilde h_tilde_inv : R3 → R3)
    (m : ℕ) (hm : 1 ≤ m)
    (hLeft_ht : ∀ x : R3, h_tilde_inv (h_tilde x) = x)
    (hPA_ht : ∀ N : ℕ, 1 ≤ N →
      IsPiecewiseAffineMapOn
        {x : R3 | 1 - η ≤ |x 0| ∧ |x 0| ≤ 1 ∧ |x 1| ≤ (N : ℝ) ∧ |x 2| ≤ (N : ℝ)} h_tilde)
    (α_m α_m_inv : R3 → R3)
    (hα :
      let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
      let δ_x : ℝ := η / 16
      let R_m : ℝ := (4 * m : ℝ)
      let C_ann : Set R3 := oneHandleAnnCollarDom c₁ δ_x R_m (1 / 8)
      IsPLHomeoOn C_ann (α_m '' C_ann) α_m α_m_inv ∧
      α_m '' C_ann ⊆ h_tilde '' {x : R3 | |x 0| ≤ c₁ + δ_x ∧
        R_m - 1 / 2 < max (|x 1|) (|x 2|) ∧ max (|x 1|) (|x 2|) < R_m + 1 / 2} ∧
      α_m '' {x : R3 | |x 0| ≤ c₁ ∧ max (|x 1|) (|x 2|) = R_m} ⊆
        h_tilde '' {x : R3 | |x 0| ≤ c₁ ∧
          R_m - 1 / 32 < max (|x 1|) (|x 2|) ∧ max (|x 1|) (|x 2|) < R_m + 1 / 32} ∧
      (∀ x ∈ C_ann, c₁ - δ_x ≤ |x 0| → α_m x = h_tilde x) ∧
      (∀ x ∈ C_ann, |x 0| < c₁ - δ_x → |h_tilde_inv (α_m x) 0| < c₁ - δ_x) ∧
      (∀ x ∈ C_ann, |h_tilde_inv (α_m x) 0 - x 0| ≤ 2 ∧
        |h_tilde_inv (α_m x) 1 - x 1| ≤ 1 / 4 ∧
        |h_tilde_inv (α_m x) 2 - x 2| ≤ 1 / 4)) :
    let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
    let δ_x : ℝ := η / 16
    let R_m : ℝ := (4 * m : ℝ)
    let C_ann : Set R3 := oneHandleAnnCollarDom c₁ δ_x R_m (1 / 8)
    let Φ_scale : R3 → R3 := senc_phiScale c₁ δ_x R_m
    let Φ_scale_inv : R3 → R3 := senc_phiScaleInv c₁ δ_x R_m
    IsGlobalPLHomeoR3 Φ_scale Φ_scale_inv ∧
    (∀ (L δ s : ℝ), 0 < δ → δ < L →
      (|senc_sScale1DInv L δ s| ≤ 7 / 8 ↔ |s| ≤ L - δ) ∧
      (|senc_sScale1DInv L δ s| < 7 / 8 ↔ |s| < L - δ) ∧
      (|senc_sScale1DInv L δ s| ≤ 1 ↔ |s| ≤ L) ∧
      (|senc_sScale1DInv L δ s| < 1 ↔ |s| < L) ∧
      (|senc_sScale1DInv L δ s| ≤ 9 / 8 ↔ |s| ≤ L + δ) ∧
      (|senc_sScale1DInv L δ s| < 9 / 8 ↔ |s| < L + δ)) ∧
    ∃ b_two : R3 → R3,
      IsPiecewiseAffineMapOn (closedCube3 (9 / 8) \ openCube3 (7 / 8)) b_two ∧
      IsPiecewiseAffineMapOn (closedCube3 (9 / 8) \ openCube3 1) b_two ∧
      Set.InjOn b_two (closedCube3 (9 / 8) \ openCube3 (7 / 8)) ∧
      b_two '' plCubeBdry 1 =
        α_m '' {x : R3 | |x 0| ≤ c₁ ∧ max (|x 1|) (|x 2|) = R_m} ∪
        h_tilde '' {x : R3 | |x 0| = c₁ ∧ max (|x 1|) (|x 2|) ≤ R_m} ∧
      (∀ x ∈ C_ann, b_two (Φ_scale_inv x) = α_m x) ∧
      (∀ x : R3, c₁ - δ_x ≤ |x 0| → |x 0| ≤ c₁ + δ_x →
        max (|x 1|) (|x 2|) ≤ R_m + 1 / 8 → b_two (Φ_scale_inv x) = h_tilde x) :=
by
  classical
  have hη_pos : 0 < η := hη.1
  have hη_lt : η < 1 / 2 := hη.2
  let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
  let δ_x : ℝ := η / 16
  let R_m : ℝ := (4 * m : ℝ)
  let C_ann : Set R3 := oneHandleAnnCollarDom c₁ δ_x R_m (1 / 8)
  let Φ_scale : R3 → R3 := senc_phiScale c₁ δ_x R_m
  let Φ_scale_inv : R3 → R3 := senc_phiScaleInv c₁ δ_x R_m

  obtain ⟨hPL_Cann, _, _, hα_col, hα_guard_dx, _⟩ := hα
  have hRestrPA : ∀ (X Y : Set R3) (cells_X : List PolyCell3) (F : R3 → R3),
      IsPolyCellPartition X cells_X → X ⊆ Y → IsPiecewiseAffineMapOn Y F →
      IsPiecewiseAffineMapOn X F := by
    intro X Y cells_X F hPartX hSub hPA_Y
    exact _hTK.1 X Y (fun x => x) F
      ⟨continuousOn_id, cells_X, hPartX, fun _ _ => ⟨AffineMap.id ℝ R3, fun _ _ => rfl⟩⟩
      (fun _ hx => hSub hx) hPA_Y

  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hRm_ge4 : (4 : ℝ) ≤ R_m := by dsimp [R_m]; linarith
  have hδx_pos : 0 < δ_x := by dsimp [δ_x]; linarith
  have hc1_sub_pos : 0 < c₁ - δ_x := by dsimp [c₁, δ_x]; linarith
  have hδx_lt_c1 : δ_x < c₁ := by dsimp [c₁, δ_x]; linarith
  have hc1_lo_col : 1 - η ≤ c₁ - δ_x := by dsimp [c₁, δ_x]; linarith
  have hc1_hi_col : c₁ + δ_x ≤ 1 := by dsimp [c₁, δ_x]; linarith
  have h18_pos : (0 : ℝ) < 1 / 8 := by norm_num
  have h18_lt_Rm : (1 / 8 : ℝ) < R_m := by linarith
  have hRm_sub_pos : 0 < R_m - 1 / 8 := by linarith

  have hScale_odd : ∀ L δ t : ℝ, senc_sScale1D L δ (-t) = -senc_sScale1D L δ t := by
    intro L δ t
    unfold senc_sScale1D
    rw [show -(-t) - 7 / 8 = t - 7 / 8 by ring]
    ring

  have hScaleInv_odd : ∀ L δ s : ℝ, senc_sScale1DInv L δ (-s) = -senc_sScale1DInv L δ s := by
    intro L δ s
    unfold senc_sScale1DInv
    rw [show -(-s) - (L - δ) = s - (L - δ) by ring]
    ring

  have hFwd_lo : ∀ L δ t : ℝ, 0 < δ → δ < L → 0 ≤ t → t ≤ 7 / 8 →
      senc_sScale1D L δ t = ((8 / 7 : ℝ) * (L - δ)) * t ∧
      0 ≤ senc_sScale1D L δ t ∧ senc_sScale1D L δ t ≤ L - δ := by
    intro L δ t _ hδL ht0 ht78
    have hSlope_nonneg : 0 ≤ (8 / 7 : ℝ) * (L - δ) := by linarith
    have hEq : senc_sScale1D L δ t = ((8 / 7 : ℝ) * (L - δ)) * t := by
      unfold senc_sScale1D
      rw [max_eq_left (by linarith : t - 7 / 8 ≤ 0),
          max_eq_left (by linarith : -t - 7 / 8 ≤ 0)]
      ring
    rw [hEq]
    refine ⟨rfl, mul_nonneg hSlope_nonneg ht0, ?_⟩
    calc ((8 / 7 : ℝ) * (L - δ)) * t
        ≤ ((8 / 7 : ℝ) * (L - δ)) * (7 / 8) := mul_le_mul_of_nonneg_left ht78 hSlope_nonneg
      _ = L - δ := by ring

  have hFwd_hi : ∀ L δ t : ℝ, 0 < δ → δ < L → 7 / 8 ≤ t →
      senc_sScale1D L δ t = (L - δ) + 8 * δ * (t - 7 / 8) ∧
      L - δ ≤ senc_sScale1D L δ t := by
    intro L δ t hδ _ ht78
    have hEq : senc_sScale1D L δ t = (L - δ) + 8 * δ * (t - 7 / 8) := by
      unfold senc_sScale1D
      rw [max_eq_right (by linarith : 0 ≤ t - 7 / 8),
          max_eq_left (by linarith : -t - 7 / 8 ≤ 0)]
      ring
    rw [hEq]
    have hprod : 0 ≤ 8 * δ * (t - 7 / 8) := mul_nonneg (by linarith) (by linarith)
    exact ⟨rfl, by linarith⟩

  have hInv_lo : ∀ L δ s : ℝ, 0 < δ → δ < L → 0 ≤ s → s ≤ L - δ →
      senc_sScale1DInv L δ s = ((7 / 8 : ℝ) * (L - δ)⁻¹) * s ∧
      0 ≤ senc_sScale1DInv L δ s ∧ senc_sScale1DInv L δ s ≤ 7 / 8 := by
    intro L δ s _ hδL hs0 hs_hi
    have hLδ : 0 < L - δ := by linarith
    have hLδ_ne : L - δ ≠ 0 := ne_of_gt hLδ
    have hInv_nonneg : 0 ≤ (7 / 8 : ℝ) * (L - δ)⁻¹ :=
      mul_nonneg (by norm_num) (inv_nonneg.mpr (le_of_lt hLδ))
    have hEq : senc_sScale1DInv L δ s = ((7 / 8 : ℝ) * (L - δ)⁻¹) * s := by
      unfold senc_sScale1DInv
      rw [max_eq_left (by linarith : s - (L - δ) ≤ 0),
          max_eq_left (by linarith : -s - (L - δ) ≤ 0)]
      ring
    rw [hEq]
    refine ⟨rfl, mul_nonneg hInv_nonneg hs0, ?_⟩
    calc ((7 / 8 : ℝ) * (L - δ)⁻¹) * s
        ≤ ((7 / 8 : ℝ) * (L - δ)⁻¹) * (L - δ) := mul_le_mul_of_nonneg_left hs_hi hInv_nonneg
      _ = (7 / 8 : ℝ) * ((L - δ)⁻¹ * (L - δ)) := by ring
      _ = 7 / 8 := by rw [inv_mul_cancel₀ hLδ_ne, mul_one]

  have hInv_hi : ∀ L δ s : ℝ, 0 < δ → δ < L → L - δ ≤ s →
      senc_sScale1DInv L δ s = 7 / 8 + (8 * δ)⁻¹ * (s - (L - δ)) ∧
      7 / 8 ≤ senc_sScale1DInv L δ s := by
    intro L δ s hδ hδL hs_lo
    have hLδ : 0 < L - δ := by linarith
    have hLδ_ne : L - δ ≠ 0 := ne_of_gt hLδ
    have h8δ_pos : 0 < 8 * δ := by linarith
    have hEq : senc_sScale1DInv L δ s = 7 / 8 + (8 * δ)⁻¹ * (s - (L - δ)) := by
      unfold senc_sScale1DInv
      rw [max_eq_right (by linarith : 0 ≤ s - (L - δ)),
          max_eq_left (by linarith : -s - (L - δ) ≤ 0)]
      calc ((7 / 8 : ℝ) * (L - δ)⁻¹) * s +
            ((8 * δ)⁻¹ - (7 / 8 : ℝ) * (L - δ)⁻¹) * (s - (L - δ)) -
            ((8 * δ)⁻¹ - (7 / 8 : ℝ) * (L - δ)⁻¹) * 0
          = (7 / 8 : ℝ) * ((L - δ)⁻¹ * (L - δ)) + (8 * δ)⁻¹ * (s - (L - δ)) := by ring
        _ = 7 / 8 + (8 * δ)⁻¹ * (s - (L - δ)) := by rw [inv_mul_cancel₀ hLδ_ne, mul_one]
    rw [hEq]
    have hprod : 0 ≤ (8 * δ)⁻¹ * (s - (L - δ)) :=
      mul_nonneg (inv_nonneg.mpr (le_of_lt h8δ_pos)) (by linarith)
    exact ⟨rfl, by linarith⟩

  have hScale_left_nonneg : ∀ L δ t : ℝ, 0 < δ → δ < L → 0 ≤ t →
      senc_sScale1DInv L δ (senc_sScale1D L δ t) = t := by
    intro L δ t hδ hδL ht0
    rcases le_total t (7 / 8) with ht78 | ht78
    · obtain ⟨hf, hs0, hs_hi⟩ := hFwd_lo L δ t hδ hδL ht0 ht78
      rw [(hInv_lo L δ _ hδ hδL hs0 hs_hi).1, hf]
      calc ((7 / 8 : ℝ) * (L - δ)⁻¹) * (((8 / 7 : ℝ) * (L - δ)) * t)
          = ((L - δ)⁻¹ * (L - δ)) * t := by ring
        _ = t := by rw [inv_mul_cancel₀ (ne_of_gt (by linarith : 0 < L - δ)), one_mul]
    · obtain ⟨hf, hs_lo⟩ := hFwd_hi L δ t hδ hδL ht78
      rw [(hInv_hi L δ _ hδ hδL hs_lo).1, hf]
      calc 7 / 8 + (8 * δ)⁻¹ * ((L - δ) + 8 * δ * (t - 7 / 8) - (L - δ))
          = 7 / 8 + ((8 * δ)⁻¹ * (8 * δ)) * (t - 7 / 8) := by ring
        _ = 7 / 8 + 1 * (t - 7 / 8) := by
            rw [inv_mul_cancel₀ (ne_of_gt (by linarith : 0 < 8 * δ))]
        _ = t := by ring

  have hScale_left : ∀ L δ t : ℝ, 0 < δ → δ < L →
      senc_sScale1DInv L δ (senc_sScale1D L δ t) = t := by
    intro L δ t hδ hδL
    rcases le_total 0 t with ht0 | ht0
    · exact hScale_left_nonneg L δ t hδ hδL ht0
    · have hneg := hScale_left_nonneg L δ (-t) hδ hδL (by linarith)
      rw [hScale_odd, hScaleInv_odd] at hneg
      linarith

  have hScale_right_nonneg : ∀ L δ s : ℝ, 0 < δ → δ < L → 0 ≤ s →
      senc_sScale1D L δ (senc_sScale1DInv L δ s) = s := by
    intro L δ s hδ hδL hs0
    rcases le_total s (L - δ) with hs_hi | hs_lo
    · obtain ⟨hi, ht0, ht78⟩ := hInv_lo L δ s hδ hδL hs0 hs_hi
      rw [(hFwd_lo L δ _ hδ hδL ht0 ht78).1, hi]
      calc ((8 / 7 : ℝ) * (L - δ)) * (((7 / 8 : ℝ) * (L - δ)⁻¹) * s)
          = ((L - δ) * (L - δ)⁻¹) * s := by ring
        _ = s := by rw [mul_inv_cancel₀ (ne_of_gt (by linarith : 0 < L - δ)), one_mul]
    · obtain ⟨hi, ht78⟩ := hInv_hi L δ s hδ hδL hs_lo
      rw [(hFwd_hi L δ _ hδ hδL ht78).1, hi]
      calc (L - δ) + 8 * δ * (7 / 8 + (8 * δ)⁻¹ * (s - (L - δ)) - 7 / 8)
          = (L - δ) + ((8 * δ) * (8 * δ)⁻¹) * (s - (L - δ)) := by ring
        _ = (L - δ) + 1 * (s - (L - δ)) := by
            rw [mul_inv_cancel₀ (ne_of_gt (by linarith : 0 < 8 * δ))]
        _ = s := by ring

  have hScale_right : ∀ L δ s : ℝ, 0 < δ → δ < L →
      senc_sScale1D L δ (senc_sScale1DInv L δ s) = s := by
    intro L δ s hδ hδL
    rcases le_total 0 s with hs0 | hs0
    · exact hScale_right_nonneg L δ s hδ hδL hs0
    · have hneg := hScale_right_nonneg L δ (-s) hδ hδL (by linarith)
      rw [hScaleInv_odd, hScale_odd] at hneg
      linarith

  have hInv_nonneg : ∀ L δ s : ℝ, 0 < δ → δ < L → 0 ≤ s →
      0 ≤ senc_sScale1DInv L δ s := by
    intro L δ s hδ hδL hs0
    rcases le_total s (L - δ) with hs_hi | hs_lo
    · exact (hInv_lo L δ s hδ hδL hs0 hs_hi).2.1
    · exact le_trans (by norm_num) (hInv_hi L δ s hδ hδL hs_lo).2

  have hInv_abs : ∀ L δ s : ℝ, 0 < δ → δ < L →
      |senc_sScale1DInv L δ s| = senc_sScale1DInv L δ (|s|) := by
    intro L δ s hδ hδL
    rcases le_total 0 s with hs | hs
    · rw [abs_of_nonneg hs, abs_of_nonneg (hInv_nonneg L δ s hδ hδL hs)]
    · have hEq_s : senc_sScale1DInv L δ s = -senc_sScale1DInv L δ (-s) := by
        linarith [hScaleInv_odd L δ s]
      rw [abs_of_nonpos hs, hEq_s, abs_neg,
          abs_of_nonneg (hInv_nonneg L δ (-s) hδ hδL (by linarith))]

  have hVal_78 : ∀ L δ : ℝ, 0 < δ → δ < L → senc_sScale1DInv L δ (L - δ) = 7 / 8 := by
    intro L δ hδ hδL
    rw [(hInv_hi L δ (L - δ) hδ hδL le_rfl).1, sub_self, mul_zero, add_zero]

  have hVal_1 : ∀ L δ : ℝ, 0 < δ → δ < L → senc_sScale1DInv L δ L = 1 := by
    intro L δ hδ hδL
    rw [(hInv_hi L δ L hδ hδL (by linarith)).1]
    calc 7 / 8 + (8 * δ)⁻¹ * (L - (L - δ))
        = 7 / 8 + (1 / 8 : ℝ) * ((8 * δ)⁻¹ * (8 * δ)) := by ring
      _ = 7 / 8 + (1 / 8 : ℝ) * 1 := by
          rw [inv_mul_cancel₀ (ne_of_gt (by linarith : 0 < 8 * δ))]
      _ = 1 := by norm_num

  have hVal_98 : ∀ L δ : ℝ, 0 < δ → δ < L → senc_sScale1DInv L δ (L + δ) = 9 / 8 := by
    intro L δ hδ hδL
    rw [(hInv_hi L δ (L + δ) hδ hδL (by linarith)).1]
    calc 7 / 8 + (8 * δ)⁻¹ * (L + δ - (L - δ))
        = 7 / 8 + (2 / 8 : ℝ) * ((8 * δ)⁻¹ * (8 * δ)) := by ring
      _ = 7 / 8 + (2 / 8 : ℝ) * 1 := by
          rw [inv_mul_cancel₀ (ne_of_gt (by linarith : 0 < 8 * δ))]
      _ = 9 / 8 := by norm_num

  have hMonoInv : ∀ L δ : ℝ, 0 < δ → δ < L →
      StrictMonoOn (senc_sScale1DInv L δ) (Set.Ici 0) := by
    intro L δ hδ hδL
    have hLoLt : ∀ {a b : ℝ}, 0 ≤ a → b ≤ L - δ → a < b →
        senc_sScale1DInv L δ a < senc_sScale1DInv L δ b := by
      intro a b ha hb hab
      rw [(hInv_lo L δ a hδ hδL ha (by linarith)).1,
          (hInv_lo L δ b hδ hδL (by linarith) hb).1]
      exact mul_lt_mul_of_pos_left hab
        (mul_pos (by norm_num) (inv_pos.mpr (by linarith : 0 < L - δ)))
    have hHiLt : ∀ {a b : ℝ}, L - δ ≤ a → a < b →
        senc_sScale1DInv L δ a < senc_sScale1DInv L δ b := by
      intro a b ha hab
      rw [(hInv_hi L δ a hδ hδL ha).1, (hInv_hi L δ b hδ hδL (by linarith)).1]
      have hlt : (8 * δ)⁻¹ * (a - (L - δ)) < (8 * δ)⁻¹ * (b - (L - δ)) :=
        mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr (by linarith : 0 < 8 * δ))
      linarith
    intro s₁ hs₁ s₂ _ hs
    have hs₁0 : 0 ≤ s₁ := hs₁
    rcases le_or_gt s₂ (L - δ) with hs₂ | hs₂
    · exact hLoLt hs₁0 hs₂ hs
    · rcases le_or_gt (L - δ) s₁ with hs₁_ge | hs₁_lt
      · exact hHiLt hs₁_ge hs
      · exact lt_trans (hLoLt hs₁0 le_rfl hs₁_lt) (hHiLt le_rfl hs₂)

  have hScale_iff : ∀ (L δ s : ℝ), 0 < δ → δ < L →
      (|senc_sScale1DInv L δ s| ≤ 7 / 8 ↔ |s| ≤ L - δ) ∧
      (|senc_sScale1DInv L δ s| < 7 / 8 ↔ |s| < L - δ) ∧
      (|senc_sScale1DInv L δ s| ≤ 1 ↔ |s| ≤ L) ∧
      (|senc_sScale1DInv L δ s| < 1 ↔ |s| < L) ∧
      (|senc_sScale1DInv L δ s| ≤ 9 / 8 ↔ |s| ≤ L + δ) ∧
      (|senc_sScale1DInv L δ s| < 9 / 8 ↔ |s| < L + δ) := by
    intro L δ s hδ hδL
    have hM := hMonoInv L δ hδ hδL
    have hs_mem : |s| ∈ Set.Ici (0 : ℝ) := abs_nonneg s
    have h1_mem : L - δ ∈ Set.Ici (0 : ℝ) := show 0 ≤ L - δ by linarith
    have h2_mem : L ∈ Set.Ici (0 : ℝ) := show 0 ≤ L by linarith
    have h3_mem : L + δ ∈ Set.Ici (0 : ℝ) := show 0 ≤ L + δ by linarith
    rw [hInv_abs L δ s hδ hδL]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hVal_78 L δ hδ hδL]; exact hM.le_iff_le hs_mem h1_mem
    · rw [← hVal_78 L δ hδ hδL]; exact hM.lt_iff_lt hs_mem h1_mem
    · rw [← hVal_1 L δ hδ hδL]; exact hM.le_iff_le hs_mem h2_mem
    · rw [← hVal_1 L δ hδ hδL]; exact hM.lt_iff_lt hs_mem h2_mem
    · rw [← hVal_98 L δ hδ hδL]; exact hM.le_iff_le hs_mem h3_mem
    · rw [← hVal_98 L δ hδ hδL]; exact hM.lt_iff_lt hs_mem h3_mem

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hNorm_le_two_sup : ∀ (u : R3) (B : ℝ), 0 ≤ B → (∀ i : Fin 3, |u i| ≤ B) → ‖u‖ ≤ 2 * B := by
    intro u B hB hle
    have hsq : ∀ i : Fin 3, |u i| ^ 2 ≤ B ^ 2 := by
      intro i; have hi := hle i; have h0 : 0 ≤ |u i| := abs_nonneg _; nlinarith
    have hnorm_sq : ‖u‖ ^ 2 = ∑ i : Fin 3, ‖u.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖u.ofLp 0‖ ^ 2 = |u 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖u.ofLp 1‖ ^ 2 = |u 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖u.ofLp 2‖ ^ 2 = |u 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hnorm_nonneg : 0 ≤ ‖u‖ := norm_nonneg u
    nlinarith

  have hClosedBox : ∀ a b : R3, IsClosed (closedBox3 a b) := by
    intro a b
    have hEq : closedBox3 a b = ⋂ i : Fin 3, ({x : R3 | a i ≤ x i} ∩ {x : R3 | x i ≤ b i}) := by
      ext x; simp [closedBox3]
    rw [hEq]
    exact isClosed_iInter fun i =>
      (isClosed_le continuous_const (hCont_coord i)).inter
        (isClosed_le (hCont_coord i) continuous_const)

  have hOpenBox : ∀ a b : R3, IsOpen (openBox3 a b) := by
    intro a b
    have hEq : openBox3 a b = ⋂ i : Fin 3, ({x : R3 | a i < x i} ∩ {x : R3 | x i < b i}) := by
      ext x; simp [openBox3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const (hCont_coord i)).inter
        (isOpen_lt (hCont_coord i) continuous_const)

  have hBoxCellSet : ∀ a b : R3, polyCellSet (boxPolyCell a b) = closedBox3 a b := by
    intro a b
    ext x
    simp only [polyCellSet, boxPolyCell, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, closedBox3, Set.mem_setOf_eq]
    have hInner : ∀ (d₀ d₁ d₂ : ℝ),
        inner ℝ (BraidClosure.mkR3 d₀ d₁ d₂) x = d₀ * x 0 + d₁ * x 1 + d₂ * x 2 := by
      intro d₀ d₁ d₂
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      change x 0 * d₀ + x 1 * d₁ + x 2 * d₂ = d₀ * x 0 + d₁ * x 1 + d₂ * x 2
      ring
    simp only [hInner]
    constructor
    · rintro ⟨h0b, h0a, h1b, h1a, h2b, h2a⟩ i
      fin_cases i <;> dsimp <;> constructor <;> linarith
    · intro h
      have h0 := h 0; have h1 := h 1; have h2 := h 2
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

  have hIntBox : ∀ a b : R3, (∀ i : Fin 3, a i < b i) →
      interior (closedBox3 a b) = openBox3 a b ∧ (openBox3 a b).Nonempty := by
    intro a b hab
    refine ⟨?_, ?_⟩
    · apply Set.Subset.antisymm
      · intro x hx
        obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
        intro i
        let v : R3 := WithLp.toLp 2 (fun j : Fin 3 => if j = i then ε / 4 else 0)
        have hv_norm : ‖v‖ < ε := by
          have hv_le : ‖v‖ ≤ 2 * (ε / 4) := by
            refine hNorm_le_two_sup v (ε / 4) (by linarith) (fun j => ?_)
            change |if j = i then ε / 4 else 0| ≤ ε / 4
            split_ifs
            · rw [abs_of_pos (by linarith)]
            · rw [abs_zero]; linarith
          linarith
        have h_plus : x + v ∈ closedBox3 a b :=
          interior_subset (hBall (by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hv_norm))
        have h_minus : x - v ∈ closedBox3 a b :=
          interior_subset (hBall (by
            rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hv_norm))
        have hvi : v i = ε / 4 := by change (if i = i then ε / 4 else 0) = ε / 4; simp
        have h1 : a i ≤ (x - v) i := (h_minus i).1
        have h2 : (x + v) i ≤ b i := (h_plus i).2
        change a i ≤ x i - v i at h1; change x i + v i ≤ b i at h2
        rw [hvi] at h1 h2
        exact ⟨by linarith, by linarith⟩
      · exact interior_maximal (fun x hx i => ⟨le_of_lt (hx i).1, le_of_lt (hx i).2⟩) (hOpenBox a b)
    · refine ⟨(1 / 2 : ℝ) • (a + b), fun i => ?_⟩
      have hi := hab i
      change a i < (1 / 2 : ℝ) * (a i + b i) ∧ (1 / 2 : ℝ) * (a i + b i) < b i
      exact ⟨by linarith, by linarith⟩

  have hBoxListPart : ∀ {α : Type} (L : List α) (lo hi : α → R3),
      L.Nodup →
      (∀ a ∈ L, ∀ i : Fin 3, lo a i < hi a i) →
      (∀ a ∈ L, ∀ b ∈ L, a ≠ b → Disjoint (openBox3 (lo a) (hi a)) (openBox3 (lo b) (hi b))) →
      IsPolyCellPartition {x : R3 | ∃ a ∈ L, x ∈ closedBox3 (lo a) (hi a)}
        (L.map (fun a => boxPolyCell (lo a) (hi a))) := by
    intro α L lo hi hNodup hLt hDisj
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_map.mp hH with ⟨a, ha, rfl⟩
      rw [hBoxCellSet]
      obtain ⟨hIntEq, hNe⟩ := hIntBox (lo a) (hi a) (hLt a ha)
      rwa [hIntEq]
    · intro i j hij
      have hiL : i.val < L.length := by simpa using i.isLt
      have hjL : j.val < L.length := by simpa using j.isLt
      change Disjoint
        (interior (polyCellSet ((L.map (fun a => boxPolyCell (lo a) (hi a)))[i.val]'i.isLt)))
        (interior (polyCellSet ((L.map (fun a => boxPolyCell (lo a) (hi a)))[j.val]'j.isLt)))
      rw [List.getElem_map, List.getElem_map, hBoxCellSet, hBoxCellSet]
      rw [(hIntBox _ _ (hLt _ (List.getElem_mem hiL))).1,
          (hIntBox _ _ (hLt _ (List.getElem_mem hjL))).1]
      refine hDisj _ (List.getElem_mem hiL) _ (List.getElem_mem hjL) ?_
      intro hEq
      exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hNodup).mp hEq))
    · ext x
      simp only [List.mem_map]
      constructor
      · rintro ⟨a, ha, hx⟩
        exact ⟨boxPolyCell (lo a) (hi a), ⟨a, ha, rfl⟩, by rwa [hBoxCellSet]⟩
      · rintro ⟨H, ⟨a, ha, rfl⟩, hx⟩
        exact ⟨a, ha, by rwa [← hBoxCellSet]⟩

  have hShellPart : ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ →
      ∃ cells : List PolyCell3, IsPolyCellPartition (closedCube3 r₂ \ openCube3 r₁) cells := by
    intro r₁ r₂ hr₁ hr₁₂
    let loS : Fin 6 → R3 := fun k =>
      match k.val with
      | 0 => BraidClosure.mkR3 r₁ (-r₂) (-r₂)
      | 1 => BraidClosure.mkR3 (-r₂) (-r₂) (-r₂)
      | 2 => BraidClosure.mkR3 (-r₁) r₁ (-r₂)
      | 3 => BraidClosure.mkR3 (-r₁) (-r₂) (-r₂)
      | 4 => BraidClosure.mkR3 (-r₁) (-r₁) r₁
      | _ => BraidClosure.mkR3 (-r₁) (-r₁) (-r₂)
    let hiS : Fin 6 → R3 := fun k =>
      match k.val with
      | 0 => BraidClosure.mkR3 r₂ r₂ r₂
      | 1 => BraidClosure.mkR3 (-r₁) r₂ r₂
      | 2 => BraidClosure.mkR3 r₁ r₂ r₂
      | 3 => BraidClosure.mkR3 r₁ (-r₁) r₂
      | 4 => BraidClosure.mkR3 r₁ r₁ r₂
      | _ => BraidClosure.mkR3 r₁ r₁ (-r₁)
    have hPartS := hBoxListPart (List.finRange 6) loS hiS (List.nodup_finRange 6)
      (by
        intro k _ i
        fin_cases k <;> fin_cases i <;> simp [loS, hiS, BraidClosure.mkR3] <;> linarith)
      (by
        intro k₁ _ k₂ _ hne
        rw [Set.disjoint_left]
        intro x hx₁ hx₂
        have h10 := hx₁ 0; have h11 := hx₁ 1; have h12 := hx₁ 2
        have h20 := hx₂ 0; have h21 := hx₂ 1; have h22 := hx₂ 2
        fin_cases k₁ <;> fin_cases k₂ <;>
          simp [loS, hiS, BraidClosure.mkR3] at hne h10 h11 h12 h20 h21 h22 <;> linarith)
    have hSetEq : closedCube3 r₂ \ openCube3 r₁ =
        {x : R3 | ∃ k ∈ List.finRange 6, x ∈ closedBox3 (loS k) (hiS k)} := by
      ext x
      simp only [List.mem_finRange, true_and, Set.mem_diff, Set.mem_setOf_eq]
      constructor
      · rintro ⟨hCl, hNotOp⟩
        rcases abs_le.mp (hCl 0) with ⟨h0_lo, h0_hi⟩
        rcases abs_le.mp (hCl 1) with ⟨h1_lo, h1_hi⟩
        rcases abs_le.mp (hCl 2) with ⟨h2_lo, h2_hi⟩
        by_cases hx0p : r₁ ≤ x 0
        · refine ⟨⟨0, by decide⟩, fun i => ?_⟩
          fin_cases i <;> simp [loS, hiS, BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
        · by_cases hx0m : x 0 ≤ -r₁
          · refine ⟨⟨1, by decide⟩, fun i => ?_⟩
            fin_cases i <;> simp [loS, hiS, BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
          · by_cases hx1p : r₁ ≤ x 1
            · refine ⟨⟨2, by decide⟩, fun i => ?_⟩
              fin_cases i <;> simp [loS, hiS, BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
            · by_cases hx1m : x 1 ≤ -r₁
              · refine ⟨⟨3, by decide⟩, fun i => ?_⟩
                fin_cases i <;> simp [loS, hiS, BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
              · have hx0_abs : |x 0| < r₁ := abs_lt.mpr ⟨by linarith, by linarith⟩
                have hx1_abs : |x 1| < r₁ := abs_lt.mpr ⟨by linarith, by linarith⟩
                have hx2_ge : r₁ ≤ |x 2| := by
                  by_contra hlt
                  rw [not_le] at hlt
                  exact hNotOp (fun i => by fin_cases i <;> assumption)
                rcases le_abs.mp hx2_ge with hx2p | hx2m
                · refine ⟨⟨4, by decide⟩, fun i => ?_⟩
                  fin_cases i <;> simp [loS, hiS, BraidClosure.mkR3] <;>
                    exact ⟨by linarith, by linarith⟩
                · refine ⟨⟨5, by decide⟩, fun i => ?_⟩
                  fin_cases i <;> simp [loS, hiS, BraidClosure.mkR3] <;>
                    exact ⟨by linarith, by linarith⟩
      · rintro ⟨k, hk⟩
        have hk0 := hk 0; have hk1 := hk 1; have hk2 := hk 2
        fin_cases k <;> simp [loS, hiS, BraidClosure.mkR3] at hk0 hk1 hk2 <;>
          refine ⟨fun i => by
              fin_cases i
              · change |x 0| ≤ r₂; exact abs_le.mpr ⟨by linarith, by linarith⟩
              · change |x 1| ≤ r₂; exact abs_le.mpr ⟨by linarith, by linarith⟩
              · change |x 2| ≤ r₂; exact abs_le.mpr ⟨by linarith, by linarith⟩,
            fun hop => by
              have hop0 := abs_lt.mp (hop 0)
              have hop1 := abs_lt.mp (hop 1)
              have hop2 := abs_lt.mp (hop 2)
              linarith⟩
    rw [hSetEq]
    exact ⟨_, hPartS⟩

  let E_caps : Set R3 :=
    {x : R3 | c₁ - δ_x ≤ |x 0| ∧ |x 0| ≤ c₁ + δ_x ∧ max (|x 1|) (|x 2|) ≤ R_m - 1 / 8}
  have hClosed_Ecaps : IsClosed E_caps :=
    (isClosed_le continuous_const (hCont_coord 0).abs).inter
      ((isClosed_le (hCont_coord 0).abs continuous_const).inter
        (isClosed_le ((hCont_coord 1).abs.max (hCont_coord 2).abs) continuous_const))

  have hPart_Ecaps_ex : ∃ cells : List PolyCell3, IsPolyCellPartition E_caps cells := by
    let loC : Bool → R3 := fun b =>
      if b then BraidClosure.mkR3 (c₁ - δ_x) (-(R_m - 1 / 8)) (-(R_m - 1 / 8))
      else BraidClosure.mkR3 (-(c₁ + δ_x)) (-(R_m - 1 / 8)) (-(R_m - 1 / 8))
    let hiC : Bool → R3 := fun b =>
      if b then BraidClosure.mkR3 (c₁ + δ_x) (R_m - 1 / 8) (R_m - 1 / 8)
      else BraidClosure.mkR3 (-(c₁ - δ_x)) (R_m - 1 / 8) (R_m - 1 / 8)
    have hnd : ([false, true] : List Bool).Nodup := by decide
    have hPartC := hBoxListPart [false, true] loC hiC hnd
      (by
        intro b _ i
        cases b <;> fin_cases i <;> simp [loC, hiC, BraidClosure.mkR3] <;> linarith)
      (by
        intro b₁ _ b₂ _ hne
        rw [Set.disjoint_left]
        intro x hx₁ hx₂
        have h1 := hx₁ 0; have h2 := hx₂ 0
        cases b₁ <;> cases b₂ <;> simp [loC, hiC, BraidClosure.mkR3] at hne h1 h2 <;> linarith)
    have hEq : E_caps =
        {x : R3 | ∃ b ∈ ([false, true] : List Bool), x ∈ closedBox3 (loC b) (hiC b)} := by
      ext x
      simp only [E_caps, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, Set.mem_setOf_eq]
      constructor
      · rintro ⟨h0lo, h0hi, hxr⟩
        rcases abs_le.mp h0hi with ⟨h0_ge, h0_le⟩
        rcases max_le_iff.mp hxr with ⟨h1_abs, h2_abs⟩
        rcases abs_le.mp h1_abs with ⟨h1_ge, h1_le⟩
        rcases abs_le.mp h2_abs with ⟨h2_ge, h2_le⟩
        rcases le_abs.mp h0lo with hpos | hneg
        · right; intro i; fin_cases i <;> simp [loC, hiC, BraidClosure.mkR3] <;>
            exact ⟨by linarith, by linarith⟩
        · left; intro i; fin_cases i <;> simp [loC, hiC, BraidClosure.mkR3] <;>
            exact ⟨by linarith, by linarith⟩
      · rintro (hL | hR)
        · have h0 : -(c₁ + δ_x) ≤ x 0 ∧ x 0 ≤ -(c₁ - δ_x) := hL 0
          have h1 : -(R_m - 1 / 8) ≤ x 1 ∧ x 1 ≤ R_m - 1 / 8 := hL 1
          have h2 : -(R_m - 1 / 8) ≤ x 2 ∧ x 2 ≤ R_m - 1 / 8 := hL 2
          exact ⟨le_trans (by linarith) (neg_le_abs (x 0)),
            abs_le.mpr ⟨h0.1, by linarith⟩,
            max_le (abs_le.mpr h1) (abs_le.mpr h2)⟩
        · have h0 : c₁ - δ_x ≤ x 0 ∧ x 0 ≤ c₁ + δ_x := hR 0
          have h1 : -(R_m - 1 / 8) ≤ x 1 ∧ x 1 ≤ R_m - 1 / 8 := hR 1
          have h2 : -(R_m - 1 / 8) ≤ x 2 ∧ x 2 ≤ R_m - 1 / 8 := hR 2
          exact ⟨le_trans h0.1 (le_abs_self (x 0)),
            abs_le.mpr ⟨by linarith, h0.2⟩,
            max_le (abs_le.mpr h1) (abs_le.mpr h2)⟩
    rw [hEq]
    exact ⟨_, hPartC⟩
  obtain ⟨cells_Ecaps, hPart_Ecaps⟩ := hPart_Ecaps_ex

  let twoPiece1D : ℝ → ℝ → ℝ → ℝ → ℝ := fun b k₀ k₁ t =>
    k₀ * t + k₁ * max 0 (t - b) - k₁ * max 0 (-t - b)

  have hCont_twoPiece1D : ∀ b k₀ k₁ : ℝ, Continuous (twoPiece1D b k₀ k₁) := by
    intro b k₀ k₁
    dsimp only [twoPiece1D]
    exact ((continuous_const.mul continuous_id).add
      (continuous_const.mul (continuous_const.max (continuous_id.sub continuous_const)))).sub
      (continuous_const.mul (continuous_const.max (continuous_id.neg.sub continuous_const)))

  have hCont_mkR3 : ∀ {f₀ f₁ f₂ : R3 → ℝ},
      Continuous f₀ → Continuous f₁ → Continuous f₂ →
      Continuous (fun x : R3 => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)) := by
    intro f₀ f₁ f₂ hf₀ hf₁ hf₂
    unfold BraidClosure.mkR3
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact hf₀
    · exact hf₁
    · exact hf₂

  let ivs1D : ℝ → ℝ → List (ℝ × ℝ) := fun R b =>
    if b < R then [(-R, -b), (-b, b), (b, R)] else [(-R, R)]

  have hIvs_props : ∀ (R b : ℝ), 0 < R → 0 < b →
      (ivs1D R b).Nodup ∧
      (∀ p ∈ ivs1D R b, p.1 < p.2) ∧
      (∀ p ∈ ivs1D R b, ∀ q ∈ ivs1D R b, p ≠ q →
        ∀ t : ℝ, ¬ (p.1 < t ∧ t < p.2 ∧ q.1 < t ∧ t < q.2)) ∧
      (∀ t : ℝ, |t| ≤ R ↔ ∃ p ∈ ivs1D R b, p.1 ≤ t ∧ t ≤ p.2) ∧
      (∀ (k₀ k₁ : ℝ), ∀ p ∈ ivs1D R b, ∃ m_s q_s : ℝ,
        ∀ t : ℝ, p.1 ≤ t → t ≤ p.2 → twoPiece1D b k₀ k₁ t = m_s * t + q_s) := by
    intro R b hR hb_pos
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [ivs1D]
      split_ifs with hb
      · rw [List.nodup_cons, List.nodup_cons]
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, Prod.mk.injEq,
          List.nodup_singleton, and_true]
        exact ⟨⟨fun h => by linarith [h.1], fun h => by linarith [h.1]⟩,
          fun h => by linarith [h.1]⟩
      · exact List.nodup_singleton _
    · dsimp only [ivs1D]
      split_ifs with hb
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> dsimp <;> linarith
      · intro p hp
        rcases List.mem_singleton.mp hp with rfl
        dsimp; linarith
    · dsimp only [ivs1D]
      split_ifs with hb
      · intro p hp q hq hne t ⟨hp1, hp2, hq1, hq2⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
        rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
          dsimp at hp1 hp2 hq1 hq2
        · exact hne rfl
        · linarith
        · linarith
        · linarith
        · exact hne rfl
        · linarith
        · linarith
        · linarith
        · exact hne rfl
      · intro p hp q hq hne
        rcases List.mem_singleton.mp hp with rfl
        rcases List.mem_singleton.mp hq with rfl
        exact False.elim (hne rfl)
    · intro t
      dsimp only [ivs1D]
      split_ifs with hb
      · constructor
        · intro ht
          rcases abs_le.mp ht with ⟨hlo, hhi⟩
          by_cases h1 : t ≤ -b
          · exact ⟨(-R, -b), by simp, hlo, h1⟩
          · by_cases h2 : t ≤ b
            · exact ⟨(-b, b), by simp, by linarith, h2⟩
            · exact ⟨(b, R), by simp, by linarith, hhi⟩
        · rintro ⟨p, hp, hp1, hp2⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl <;> dsimp at hp1 hp2 <;>
            exact abs_le.mpr ⟨by linarith, by linarith⟩
      · simp [abs_le]
    · intro k₀ k₁ p hp
      dsimp only [ivs1D] at hp
      split_ifs at hp with hb
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · refine ⟨k₀ + k₁, k₁ * b, fun t _ ht2 => ?_⟩
          dsimp at ht2
          dsimp only [twoPiece1D]
          rw [max_eq_left (by linarith : t - b ≤ 0),
              max_eq_right (by linarith : 0 ≤ -t - b)]
          ring
        · refine ⟨k₀, 0, fun t ht1 ht2 => ?_⟩
          dsimp at ht1 ht2
          dsimp only [twoPiece1D]
          rw [max_eq_left (by linarith : t - b ≤ 0),
              max_eq_left (by linarith : -t - b ≤ 0)]
          ring
        · refine ⟨k₀ + k₁, -(k₁ * b), fun t ht1 _ => ?_⟩
          dsimp at ht1
          dsimp only [twoPiece1D]
          rw [max_eq_right (by linarith : 0 ≤ t - b),
              max_eq_left (by linarith : -t - b ≤ 0)]
          ring
      · rcases List.mem_singleton.mp hp with rfl
        refine ⟨k₀, 0, fun t ht1 ht2 => ?_⟩
        dsimp at ht1 ht2
        dsimp only [twoPiece1D]
        rw [max_eq_left (by linarith : t - b ≤ 0),
            max_eq_left (by linarith : -t - b ≤ 0)]
        ring

  let prodList : ∀ {α β : Type}, List α → List β → List (α × β) :=
    fun A B => A.flatMap (fun a => B.map (fun b => (a, b)))

  have hProdMem : ∀ {α β : Type} (A : List α) (B : List β) (x : α × β),
      x ∈ prodList A B ↔ x.1 ∈ A ∧ x.2 ∈ B := by
    rintro α β A B ⟨a, b⟩
    simp only [prodList, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨a', ha', b', hb', rfl, rfl⟩; exact ⟨ha', hb'⟩
    · rintro ⟨ha, hb⟩; exact ⟨a, ha, b, hb, rfl, rfl⟩

  have hProdNodup : ∀ {α β : Type} {A : List α} {B : List β},
      A.Nodup → B.Nodup → (prodList A B).Nodup := by
    intro α β A B hA hB
    induction A with
    | nil => exact List.nodup_nil
    | cons a as ih =>
      rcases List.nodup_cons.mp hA with ⟨ha_not, has_nd⟩
      dsimp only [prodList]
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨hB.map (fun b₁ b₂ h => (Prod.mk.inj h).2), ih has_nd, ?_⟩
      intro x hx₁ y hy hxy
      subst hxy
      rcases List.mem_map.mp hx₁ with ⟨b, _, rfl⟩
      rcases List.mem_flatMap.mp hy with ⟨a', ha', hy'⟩
      rcases List.mem_map.mp hy' with ⟨_, _, hEq⟩
      exact ha_not ((Prod.mk.inj hEq).1 ▸ ha')

  let diagLin : ℝ → ℝ → ℝ → (R3 →ₗ[ℝ] R3) := fun m₀ m₁ m₂ => {
    toFun := fun x => BraidClosure.mkR3 (m₀ * x 0) (m₁ * x 1) (m₂ * x 2)
    map_add' := fun x y => by
      ext i; fin_cases i <;> (simp [BraidClosure.mkR3, PiLp.add_apply]; ring)
    map_smul' := fun r x => by
      ext i; fin_cases i <;> (simp [BraidClosure.mkR3, PiLp.smul_apply, smul_eq_mul]; ring)
  }

  let diagAff : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → (R3 →ᵃ[ℝ] R3) := fun m₀ m₁ m₂ q₀ q₁ q₂ =>
    (diagLin m₀ m₁ m₂).toAffineMap + AffineMap.const ℝ R3 (BraidClosure.mkR3 q₀ q₁ q₂)

  have hDiagAff_apply : ∀ (m₀ m₁ m₂ q₀ q₁ q₂ : ℝ) (x : R3),
      diagAff m₀ m₁ m₂ q₀ q₁ q₂ x =
        BraidClosure.mkR3 (m₀ * x 0 + q₀) (m₁ * x 1 + q₁) (m₂ * x 2 + q₂) := by
    intro m₀ m₁ m₂ q₀ q₁ q₂ x
    ext i
    fin_cases i <;> simp [diagAff, diagLin, BraidClosure.mkR3]

  have hCubeTwoPiecePA : ∀ (R b₀ b₁ b₂ k₀₀ k₁₀ k₀₁ k₁₁ k₀₂ k₁₂ : ℝ),
      0 < R → 0 < b₀ → 0 < b₁ → 0 < b₂ →
      IsPiecewiseAffineMapOn (closedCube3 R) (fun x : R3 =>
        BraidClosure.mkR3
          (twoPiece1D b₀ k₀₀ k₁₀ (x 0))
          (twoPiece1D b₁ k₀₁ k₁₁ (x 1))
          (twoPiece1D b₂ k₀₂ k₁₂ (x 2))) := by
    intro R b₀ b₁ b₂ k₀₀ k₁₀ k₀₁ k₁₁ k₀₂ k₁₂ hR hb₀ hb₁ hb₂
    have h0 := hIvs_props R b₀ hR hb₀
    have h1 := hIvs_props R b₁ hR hb₁
    have h2 := hIvs_props R b₂ hR hb₂
    let L₀ := ivs1D R b₀
    let L₁ := ivs1D R b₁
    let L₂ := ivs1D R b₂
    let L3 := prodList L₀ (prodList L₁ L₂)
    have hMemL3 : ∀ q : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
        q ∈ L3 ↔ q.1 ∈ L₀ ∧ q.2.1 ∈ L₁ ∧ q.2.2 ∈ L₂ :=
      fun q => (hProdMem L₀ _ q).trans (and_congr_right fun _ => hProdMem L₁ L₂ q.2)
    have hNodupL3 : L3.Nodup := hProdNodup h0.1 (hProdNodup h1.1 h2.1)
    let lo3 : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) → R3 :=
      fun q => BraidClosure.mkR3 q.1.1 q.2.1.1 q.2.2.1
    let hi3 : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) → R3 :=
      fun q => BraidClosure.mkR3 q.1.2 q.2.1.2 q.2.2.2
    have hPart3 := hBoxListPart L3 lo3 hi3 hNodupL3
      (by
        intro q hq i
        obtain ⟨hq0, hq1, hq2⟩ := (hMemL3 q).mp hq
        fin_cases i
        · exact h0.2.1 q.1 hq0
        · exact h1.2.1 q.2.1 hq1
        · exact h2.2.1 q.2.2 hq2)
      (by
        intro q₁ hq₁ q₂ hq₂ hne
        rw [Set.disjoint_left]
        intro x hx₁ hx₂
        obtain ⟨hq₁0, hq₁1, hq₁2⟩ := (hMemL3 q₁).mp hq₁
        obtain ⟨hq₂0, hq₂1, hq₂2⟩ := (hMemL3 q₂).mp hq₂
        by_cases he0 : q₁.1 = q₂.1
        · by_cases he1 : q₁.2.1 = q₂.2.1
          · have he2 : q₁.2.2 ≠ q₂.2.2 := fun he2 =>
              hne (Prod.ext he0 (Prod.ext he1 he2))
            exact h2.2.2.1 q₁.2.2 hq₁2 q₂.2.2 hq₂2 he2 (x 2)
              ⟨(hx₁ 2).1, (hx₁ 2).2, (hx₂ 2).1, (hx₂ 2).2⟩
          · exact h1.2.2.1 q₁.2.1 hq₁1 q₂.2.1 hq₂1 he1 (x 1)
              ⟨(hx₁ 1).1, (hx₁ 1).2, (hx₂ 1).1, (hx₂ 1).2⟩
        · exact h0.2.2.1 q₁.1 hq₁0 q₂.1 hq₂0 he0 (x 0)
            ⟨(hx₁ 0).1, (hx₁ 0).2, (hx₂ 0).1, (hx₂ 0).2⟩)
    have hCubeEq : closedCube3 R =
        {x : R3 | ∃ q ∈ L3, x ∈ closedBox3 (lo3 q) (hi3 q)} := by
      ext x
      constructor
      · intro hx
        obtain ⟨p₀, hp₀, hx0⟩ := (h0.2.2.2.1 (x 0)).mp (hx 0)
        obtain ⟨p₁, hp₁, hx1⟩ := (h1.2.2.2.1 (x 1)).mp (hx 1)
        obtain ⟨p₂, hp₂, hx2⟩ := (h2.2.2.2.1 (x 2)).mp (hx 2)
        refine ⟨(p₀, p₁, p₂), (hMemL3 _).mpr ⟨hp₀, hp₁, hp₂⟩, fun i => ?_⟩
        fin_cases i
        · exact hx0
        · exact hx1
        · exact hx2
      · rintro ⟨q, hq, hxq⟩
        obtain ⟨hq0, hq1, hq2⟩ := (hMemL3 q).mp hq
        intro i
        fin_cases i
        · exact (h0.2.2.2.1 (x 0)).mpr ⟨q.1, hq0, hxq 0⟩
        · exact (h1.2.2.2.1 (x 1)).mpr ⟨q.2.1, hq1, hxq 1⟩
        · exact (h2.2.2.2.1 (x 2)).mpr ⟨q.2.2, hq2, hxq 2⟩
    refine ⟨(hCont_mkR3
        ((hCont_twoPiece1D b₀ k₀₀ k₁₀).comp (hCont_coord 0))
        ((hCont_twoPiece1D b₁ k₀₁ k₁₁).comp (hCont_coord 1))
        ((hCont_twoPiece1D b₂ k₀₂ k₁₂).comp (hCont_coord 2))).continuousOn,
      L3.map (fun q => boxPolyCell (lo3 q) (hi3 q)),
      hCubeEq.symm ▸ hPart3,
      ?_⟩
    intro H hH
    rcases List.mem_map.mp hH with ⟨q, hq, rfl⟩
    obtain ⟨hq0, hq1, hq2⟩ := (hMemL3 q).mp hq
    obtain ⟨m₀, c₀, ha₀⟩ := h0.2.2.2.2 k₀₀ k₁₀ q.1 hq0
    obtain ⟨m₁, c₁', ha₁⟩ := h1.2.2.2.2 k₀₁ k₁₁ q.2.1 hq1
    obtain ⟨m₂, c₂, ha₂⟩ := h2.2.2.2.2 k₀₂ k₁₂ q.2.2 hq2
    refine ⟨diagAff m₀ m₁ m₂ c₀ c₁' c₂, fun x hx => ?_⟩
    rw [hBoxCellSet] at hx
    rw [hDiagAff_apply]
    ext i
    fin_cases i
    · change twoPiece1D b₀ k₀₀ k₁₀ (x 0) = m₀ * x 0 + c₀
      exact ha₀ (x 0) (hx 0).1 (hx 0).2
    · change twoPiece1D b₁ k₀₁ k₁₁ (x 1) = m₁ * x 1 + c₁'
      exact ha₁ (x 1) (hx 1).1 (hx 1).2
    · change twoPiece1D b₂ k₀₂ k₁₂ (x 2) = m₂ * x 2 + c₂
      exact ha₂ (x 2) (hx 2).1 (hx 2).2

  have hPL_scale : IsGlobalPLHomeoR3 Φ_scale Φ_scale_inv := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact hCont_mkR3
        ((hCont_twoPiece1D (7 / 8) ((8 / 7 : ℝ) * (c₁ - δ_x))
          (8 * δ_x - (8 / 7 : ℝ) * (c₁ - δ_x))).comp (hCont_coord 0))
        ((hCont_twoPiece1D (7 / 8) ((8 / 7 : ℝ) * (R_m - 1 / 8))
          (8 * (1 / 8) - (8 / 7 : ℝ) * (R_m - 1 / 8))).comp (hCont_coord 1))
        ((hCont_twoPiece1D (7 / 8) ((8 / 7 : ℝ) * (R_m - 1 / 8))
          (8 * (1 / 8) - (8 / 7 : ℝ) * (R_m - 1 / 8))).comp (hCont_coord 2))
    · exact hCont_mkR3
        ((hCont_twoPiece1D (c₁ - δ_x) ((7 / 8 : ℝ) * (c₁ - δ_x)⁻¹)
          ((8 * δ_x)⁻¹ - (7 / 8 : ℝ) * (c₁ - δ_x)⁻¹)).comp (hCont_coord 0))
        ((hCont_twoPiece1D (R_m - 1 / 8) ((7 / 8 : ℝ) * (R_m - 1 / 8)⁻¹)
          ((8 * (1 / 8))⁻¹ - (7 / 8 : ℝ) * (R_m - 1 / 8)⁻¹)).comp (hCont_coord 1))
        ((hCont_twoPiece1D (R_m - 1 / 8) ((7 / 8 : ℝ) * (R_m - 1 / 8)⁻¹)
          ((8 * (1 / 8))⁻¹ - (7 / 8 : ℝ) * (R_m - 1 / 8)⁻¹)).comp (hCont_coord 2))
    · intro u
      ext i
      fin_cases i
      · change senc_sScale1DInv c₁ δ_x (senc_sScale1D c₁ δ_x (u 0)) = u 0
        exact hScale_left c₁ δ_x (u 0) hδx_pos hδx_lt_c1
      · change senc_sScale1DInv R_m (1 / 8) (senc_sScale1D R_m (1 / 8) (u 1)) = u 1
        exact hScale_left R_m (1 / 8) (u 1) h18_pos h18_lt_Rm
      · change senc_sScale1DInv R_m (1 / 8) (senc_sScale1D R_m (1 / 8) (u 2)) = u 2
        exact hScale_left R_m (1 / 8) (u 2) h18_pos h18_lt_Rm
    · intro x
      ext i
      fin_cases i
      · change senc_sScale1D c₁ δ_x (senc_sScale1DInv c₁ δ_x (x 0)) = x 0
        exact hScale_right c₁ δ_x (x 0) hδx_pos hδx_lt_c1
      · change senc_sScale1D R_m (1 / 8) (senc_sScale1DInv R_m (1 / 8) (x 1)) = x 1
        exact hScale_right R_m (1 / 8) (x 1) h18_pos h18_lt_Rm
      · change senc_sScale1D R_m (1 / 8) (senc_sScale1DInv R_m (1 / 8) (x 2)) = x 2
        exact hScale_right R_m (1 / 8) (x 2) h18_pos h18_lt_Rm
    · intro R hR
      exact ⟨hCubeTwoPiecePA R (7 / 8) (7 / 8) (7 / 8)
          ((8 / 7 : ℝ) * (c₁ - δ_x)) (8 * δ_x - (8 / 7 : ℝ) * (c₁ - δ_x))
          ((8 / 7 : ℝ) * (R_m - 1 / 8)) (8 * (1 / 8) - (8 / 7 : ℝ) * (R_m - 1 / 8))
          ((8 / 7 : ℝ) * (R_m - 1 / 8)) (8 * (1 / 8) - (8 / 7 : ℝ) * (R_m - 1 / 8))
          hR (by norm_num) (by norm_num) (by norm_num),
        hCubeTwoPiecePA R (c₁ - δ_x) (R_m - 1 / 8) (R_m - 1 / 8)
          ((7 / 8 : ℝ) * (c₁ - δ_x)⁻¹) ((8 * δ_x)⁻¹ - (7 / 8 : ℝ) * (c₁ - δ_x)⁻¹)
          ((7 / 8 : ℝ) * (R_m - 1 / 8)⁻¹) ((8 * (1 / 8))⁻¹ - (7 / 8 : ℝ) * (R_m - 1 / 8)⁻¹)
          ((7 / 8 : ℝ) * (R_m - 1 / 8)⁻¹) ((8 * (1 / 8))⁻¹ - (7 / 8 : ℝ) * (R_m - 1 / 8)⁻¹)
          hR hc1_sub_pos hRm_sub_pos hRm_sub_pos⟩

  have hClosed_Cann : IsClosed C_ann :=
    (isClosed_le (hCont_coord 0).abs continuous_const).inter
      ((isClosed_le continuous_const ((hCont_coord 1).abs.max (hCont_coord 2).abs)).inter
        (isClosed_le ((hCont_coord 1).abs.max (hCont_coord 2).abs) continuous_const))

  have hPA_Ecaps : IsPiecewiseAffineMapOn E_caps h_tilde := by
    refine hRestrPA E_caps
      {x : R3 | 1 - η ≤ |x 0| ∧ |x 0| ≤ 1 ∧
        |x 1| ≤ ((4 * m + 1 : ℕ) : ℝ) ∧ |x 2| ≤ ((4 * m + 1 : ℕ) : ℝ)}
      cells_Ecaps h_tilde hPart_Ecaps ?_ (hPA_ht (4 * m + 1) (by omega))
    rintro x ⟨h0_lo, h0_hi, hxr⟩
    rcases max_le_iff.mp hxr with ⟨h1, h2⟩
    have hcast : ((4 * m + 1 : ℕ) : ℝ) = R_m + 1 := by dsimp [R_m]; push_cast; ring
    rw [hcast]
    exact ⟨le_trans hc1_lo_col h0_lo, le_trans h0_hi hc1_hi_col, by linarith, by linarith⟩

  have hDisj_int_Csph : Disjoint (interior C_ann) (interior E_caps) := by
    rw [Set.disjoint_left]
    intro x hxC hxE
    have hxr_ge : R_m - 1 / 8 ≤ max (|x 1|) (|x 2|) := (interior_subset hxC).2.1
    obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hxE
    let s : ℝ := ε / 4
    have hs_pos : 0 < s := by dsimp [s]; linarith
    let z₁ : R3 := BraidClosure.mkR3 (x 0) (if 0 ≤ x 1 then x 1 + s else x 1 - s) (x 2)
    let z₂ : R3 := BraidClosure.mkR3 (x 0) (x 1) (if 0 ≤ x 2 then x 2 + s else x 2 - s)
    have hz₁_ball : z₁ ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hle : ‖z₁ - x‖ ≤ 2 * s := by
        refine hNorm_le_two_sup (z₁ - x) s (le_of_lt hs_pos) (fun i => ?_)
        fin_cases i
        · change |x 0 - x 0| ≤ s; rw [sub_self, abs_zero]; exact le_of_lt hs_pos
        · change |(if 0 ≤ x 1 then x 1 + s else x 1 - s) - x 1| ≤ s
          split_ifs
          · rw [add_sub_cancel_left, abs_of_pos hs_pos]
          · rw [sub_sub_cancel_left, abs_neg, abs_of_pos hs_pos]
        · change |x 2 - x 2| ≤ s; rw [sub_self, abs_zero]; exact le_of_lt hs_pos
      dsimp [s] at hle; linarith
    have hz₂_ball : z₂ ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hle : ‖z₂ - x‖ ≤ 2 * s := by
        refine hNorm_le_two_sup (z₂ - x) s (le_of_lt hs_pos) (fun i => ?_)
        fin_cases i
        · change |x 0 - x 0| ≤ s; rw [sub_self, abs_zero]; exact le_of_lt hs_pos
        · change |x 1 - x 1| ≤ s; rw [sub_self, abs_zero]; exact le_of_lt hs_pos
        · change |(if 0 ≤ x 2 then x 2 + s else x 2 - s) - x 2| ≤ s
          split_ifs
          · rw [add_sub_cancel_left, abs_of_pos hs_pos]
          · rw [sub_sub_cancel_left, abs_neg, abs_of_pos hs_pos]
      dsimp [s] at hle; linarith
    have hz₁_E : z₁ ∈ E_caps := interior_subset (hBall hz₁_ball)
    have hz₂_E : z₂ ∈ E_caps := interior_subset (hBall hz₂_ball)
    have hz₁_abs : |z₁ 1| = |x 1| + s := by
      change |if 0 ≤ x 1 then x 1 + s else x 1 - s| = |x 1| + s
      split_ifs with hnonneg
      · rw [abs_of_pos (by linarith), abs_of_nonneg hnonneg]
      · have hneg : x 1 < 0 := not_le.mp hnonneg
        rw [abs_of_neg (by linarith), abs_of_neg hneg]; ring
    have hz₂_abs : |z₂ 2| = |x 2| + s := by
      change |if 0 ≤ x 2 then x 2 + s else x 2 - s| = |x 2| + s
      split_ifs with hnonneg
      · rw [abs_of_pos (by linarith), abs_of_nonneg hnonneg]
      · have hneg : x 2 < 0 := not_le.mp hnonneg
        rw [abs_of_neg (by linarith), abs_of_neg hneg]; ring
    have hx1_le : |x 1| + s ≤ R_m - 1 / 8 := by
      rw [← hz₁_abs]; exact le_trans (le_max_left _ _) hz₁_E.2.2
    have hx2_le : |x 2| + s ≤ R_m - 1 / 8 := by
      rw [← hz₂_abs]; exact le_trans (le_max_right _ _) hz₂_E.2.2
    have hmax_lt : max (|x 1|) (|x 2|) < R_m - 1 / 8 :=
      max_lt (by linarith) (by linarith)
    linarith

  let β_sph : R3 → R3 := fun x => if x ∈ E_caps then h_tilde x else α_m x

  have hEqOn_Ecaps : Set.EqOn β_sph h_tilde E_caps := by
    intro x hx
    dsimp only [β_sph]
    simp only [hx, ↓reduceIte]

  have hEqOn_Cann : Set.EqOn β_sph α_m C_ann := by
    intro x hx
    dsimp only [β_sph]
    by_cases hxE : x ∈ E_caps
    · simp only [hxE, ↓reduceIte]
      exact (hα_col x hx hxE.1).symm
    · simp only [hxE, ↓reduceIte]

  have hβ_on_ht : ∀ x : R3, c₁ - δ_x ≤ |x 0| → |x 0| ≤ c₁ + δ_x →
      max (|x 1|) (|x 2|) ≤ R_m + 1 / 8 → β_sph x = h_tilde x := by
    intro x h0_lo h0_hi hxr_hi
    by_cases hxr_lo : max (|x 1|) (|x 2|) ≤ R_m - 1 / 8
    · exact hEqOn_Ecaps ⟨h0_lo, h0_hi, hxr_lo⟩
    · have hxC : x ∈ C_ann := ⟨h0_hi, le_of_lt (not_le.mp hxr_lo), hxr_hi⟩
      rw [hEqOn_Cann hxC, hα_col x hxC h0_lo]

  have hPA_Csph : IsPiecewiseAffineMapOn (C_ann ∪ E_caps) β_sph :=
    _hTK.2.1 C_ann E_caps β_sph α_m h_tilde
      hClosed_Cann hClosed_Ecaps hDisj_int_Csph hPL_Cann.1 hPA_Ecaps hEqOn_Cann hEqOn_Ecaps

  have hInj_ht : Function.Injective h_tilde :=
    Function.LeftInverse.injective hLeft_ht

  have hInj_αm : Set.InjOn α_m C_ann := by
    intro x₁ hx₁ x₂ hx₂ hEq
    calc x₁ = α_m_inv (α_m x₁) := (hPL_Cann.2.2.2.2.1 x₁ hx₁).symm
      _ = α_m_inv (α_m x₂) := by rw [hEq]
      _ = x₂ := hPL_Cann.2.2.2.2.1 x₂ hx₂

  have hInj_Csph : Set.InjOn β_sph (C_ann ∪ E_caps) := by
    have hBounds : ∀ z ∈ C_ann ∪ E_caps,
        |z 0| ≤ c₁ + δ_x ∧ max (|z 1|) (|z 2|) ≤ R_m + 1 / 8 := by
      rintro z (hzC | hzE)
      · exact ⟨hzC.1, hzC.2.2⟩
      · exact ⟨hzE.2.1, by linarith [hzE.2.2]⟩
    have hLt_Cann : ∀ z ∈ C_ann ∪ E_caps, |z 0| < c₁ - δ_x → z ∈ C_ann := by
      rintro z (hzC | hzE) hlt
      · exact hzC
      · exact absurd hzE.1 (not_le.mpr hlt)
    intro x₁ hx₁ x₂ hx₂ hEq
    obtain ⟨hx₁_0, hx₁_r⟩ := hBounds x₁ hx₁
    obtain ⟨hx₂_0, hx₂_r⟩ := hBounds x₂ hx₂
    by_cases h1 : c₁ - δ_x ≤ |x₁ 0| <;> by_cases h2 : c₁ - δ_x ≤ |x₂ 0|
    · rw [hβ_on_ht x₁ h1 hx₁_0 hx₁_r, hβ_on_ht x₂ h2 hx₂_0 hx₂_r] at hEq
      exact hInj_ht hEq
    · exfalso
      have hx₂C : x₂ ∈ C_ann := hLt_Cann x₂ hx₂ (not_le.mp h2)
      rw [hβ_on_ht x₁ h1 hx₁_0 hx₁_r, hEqOn_Cann hx₂C] at hEq
      have hx₁_eq : x₁ = h_tilde_inv (α_m x₂) := by rw [← hEq, hLeft_ht]
      have hlt : |h_tilde_inv (α_m x₂) 0| < c₁ - δ_x := hα_guard_dx x₂ hx₂C (not_le.mp h2)
      rw [← hx₁_eq] at hlt
      linarith
    · exfalso
      have hx₁C : x₁ ∈ C_ann := hLt_Cann x₁ hx₁ (not_le.mp h1)
      rw [hEqOn_Cann hx₁C, hβ_on_ht x₂ h2 hx₂_0 hx₂_r] at hEq
      have hx₂_eq : x₂ = h_tilde_inv (α_m x₁) := by rw [hEq, hLeft_ht]
      have hlt : |h_tilde_inv (α_m x₁) 0| < c₁ - δ_x := hα_guard_dx x₁ hx₁C (not_le.mp h1)
      rw [← hx₂_eq] at hlt
      linarith
    · have hx₁C : x₁ ∈ C_ann := hLt_Cann x₁ hx₁ (not_le.mp h1)
      have hx₂C : x₂ ∈ C_ann := hLt_Cann x₂ hx₂ (not_le.mp h2)
      rw [hEqOn_Cann hx₁C, hEqOn_Cann hx₂C] at hEq
      exact hInj_αm hx₁C hx₂C hEq

  let K_shell : Set R3 := closedCube3 (9 / 8) \ openCube3 (7 / 8)
  let K_out : Set R3 := closedCube3 (9 / 8) \ openCube3 1
  let b_two : R3 → R3 := fun u => β_sph (Φ_scale u)

  have hInv0 : ∀ x : R3, (Φ_scale_inv x) 0 = senc_sScale1DInv c₁ δ_x (x 0) := fun _ => rfl
  have hInv1 : ∀ x : R3, (Φ_scale_inv x) 1 = senc_sScale1DInv R_m (1 / 8) (x 1) := fun _ => rfl
  have hInv2 : ∀ x : R3, (Φ_scale_inv x) 2 = senc_sScale1DInv R_m (1 / 8) (x 2) := fun _ => rfl

  have hMaps_shell : Set.MapsTo Φ_scale K_shell (C_ann ∪ E_caps) := by
    intro u ⟨hu_cl, hu_nop⟩
    set x : R3 := Φ_scale u
    have hinv_u : Φ_scale_inv x = u := hPL_scale.2.2.1 u
    have h0 := hScale_iff c₁ δ_x (x 0) hδx_pos hδx_lt_c1
    have h1 := hScale_iff R_m (1 / 8) (x 1) h18_pos h18_lt_Rm
    have h2 := hScale_iff R_m (1 / 8) (x 2) h18_pos h18_lt_Rm
    have hx0_hi : |x 0| ≤ c₁ + δ_x :=
      h0.2.2.2.2.1.mp (by simpa only [← hinv_u, hInv0] using hu_cl 0)
    have hx1_hi : |x 1| ≤ R_m + 1 / 8 :=
      h1.2.2.2.2.1.mp (by simpa only [← hinv_u, hInv1] using hu_cl 1)
    have hx2_hi : |x 2| ≤ R_m + 1 / 8 :=
      h2.2.2.2.2.1.mp (by simpa only [← hinv_u, hInv2] using hu_cl 2)
    have hxr_hi : max (|x 1|) (|x 2|) ≤ R_m + 1 / 8 := max_le hx1_hi hx2_hi
    by_cases hxr_lo : R_m - 1 / 8 ≤ max (|x 1|) (|x 2|)
    · exact Or.inl ⟨hx0_hi, hxr_lo, hxr_hi⟩
    · have hxr_lt : max (|x 1|) (|x 2|) < R_m - 1 / 8 := not_le.mp hxr_lo
      have hx0_lo : c₁ - δ_x ≤ |x 0| := by
        by_contra hlt
        rw [not_le] at hlt
        apply hu_nop
        rw [← hinv_u]
        intro i
        fin_cases i
        · change |senc_sScale1DInv c₁ δ_x (x 0)| < 7 / 8
          exact h0.2.1.mpr hlt
        · change |senc_sScale1DInv R_m (1 / 8) (x 1)| < 7 / 8
          exact h1.2.1.mpr (lt_of_le_of_lt (le_max_left _ _) hxr_lt)
        · change |senc_sScale1DInv R_m (1 / 8) (x 2)| < 7 / 8
          exact h2.2.1.mpr (lt_of_le_of_lt (le_max_right _ _) hxr_lt)
      exact Or.inr ⟨hx0_lo, hx0_hi, le_of_lt hxr_lt⟩

  obtain ⟨cells_Kshell, hPart_Kshell⟩ :=
    hShellPart (7 / 8) (9 / 8) (by norm_num) (by norm_num)
  have hPA_Φ_Kshell : IsPiecewiseAffineMapOn K_shell Φ_scale :=
    hRestrPA K_shell (closedCube3 (9 / 8)) cells_Kshell Φ_scale hPart_Kshell Set.diff_subset
      (hPL_scale.2.2.2.2 (9 / 8) (by norm_num)).1
  have hPA_two : IsPiecewiseAffineMapOn K_shell b_two :=
    _hTK.1 K_shell (C_ann ∪ E_caps) Φ_scale β_sph hPA_Φ_Kshell hMaps_shell hPA_Csph

  obtain ⟨cells_Kout, hPart_Kout⟩ :=
    hShellPart 1 (9 / 8) (by norm_num) (by norm_num)
  have hSub_out_shell : K_out ⊆ K_shell := by
    intro u ⟨hu_cl, hu_nop⟩
    refine ⟨hu_cl, fun hu_78 => hu_nop ?_⟩
    intro i; exact lt_trans (hu_78 i) (by norm_num)
  have hPA_out : IsPiecewiseAffineMapOn K_out b_two :=
    hRestrPA K_out K_shell cells_Kout b_two hPart_Kout hSub_out_shell hPA_two

  have hInj_two : Set.InjOn b_two K_shell :=
    hInj_Csph.comp ((Function.LeftInverse.injective hPL_scale.2.2.1).injOn) hMaps_shell

  let A_mid : Set R3 := {x : R3 | |x 0| ≤ c₁ ∧ max (|x 1|) (|x 2|) = R_m}
  let A_end : Set R3 := {x : R3 | |x 0| = c₁ ∧ max (|x 1|) (|x 2|) ≤ R_m}

  have hImg_bdry_Φ : Φ_scale '' plCubeBdry 1 = A_mid ∪ A_end := by
    apply Set.Subset.antisymm
    · rintro _ ⟨u, ⟨hu_cl, hu_nop⟩, rfl⟩
      set x : R3 := Φ_scale u
      have hinv_u : Φ_scale_inv x = u := hPL_scale.2.2.1 u
      have h0 := hScale_iff c₁ δ_x (x 0) hδx_pos hδx_lt_c1
      have h1 := hScale_iff R_m (1 / 8) (x 1) h18_pos h18_lt_Rm
      have h2 := hScale_iff R_m (1 / 8) (x 2) h18_pos h18_lt_Rm
      have hx0_le : |x 0| ≤ c₁ :=
        h0.2.2.1.mp (by simpa only [← hinv_u, hInv0] using hu_cl 0)
      have hx1_le : |x 1| ≤ R_m :=
        h1.2.2.1.mp (by simpa only [← hinv_u, hInv1] using hu_cl 1)
      have hx2_le : |x 2| ≤ R_m :=
        h2.2.2.1.mp (by simpa only [← hinv_u, hInv2] using hu_cl 2)
      have hxr_le : max (|x 1|) (|x 2|) ≤ R_m := max_le hx1_le hx2_le
      rcases eq_or_lt_of_le hx0_le with hx0_eq | hx0_lt
      · exact Or.inr ⟨hx0_eq, hxr_le⟩
      · rcases eq_or_lt_of_le hxr_le with hxr_eq | hxr_lt
        · exact Or.inl ⟨hx0_le, hxr_eq⟩
        · exfalso
          apply hu_nop
          rw [← hinv_u]
          intro i
          fin_cases i
          · change |senc_sScale1DInv c₁ δ_x (x 0)| < 1
            exact h0.2.2.2.1.mpr hx0_lt
          · change |senc_sScale1DInv R_m (1 / 8) (x 1)| < 1
            exact h1.2.2.2.1.mpr (lt_of_le_of_lt (le_max_left _ _) hxr_lt)
          · change |senc_sScale1DInv R_m (1 / 8) (x 2)| < 1
            exact h2.2.2.2.1.mpr (lt_of_le_of_lt (le_max_right _ _) hxr_lt)
    · intro x hx
      have hx_le : |x 0| ≤ c₁ ∧ max (|x 1|) (|x 2|) ≤ R_m := by
        rcases hx with ⟨hx0, hxr⟩ | ⟨hx0, hxr⟩
        · exact ⟨hx0, le_of_eq hxr⟩
        · exact ⟨le_of_eq hx0, hxr⟩
      have h0 := hScale_iff c₁ δ_x (x 0) hδx_pos hδx_lt_c1
      have h1 := hScale_iff R_m (1 / 8) (x 1) h18_pos h18_lt_Rm
      have h2 := hScale_iff R_m (1 / 8) (x 2) h18_pos h18_lt_Rm
      rcases max_le_iff.mp hx_le.2 with ⟨hx1_le, hx2_le⟩
      refine ⟨Φ_scale_inv x, ⟨?_, ?_⟩, hPL_scale.2.2.2.1 x⟩
      · intro i
        fin_cases i
        · change |senc_sScale1DInv c₁ δ_x (x 0)| ≤ 1; exact h0.2.2.1.mpr hx_le.1
        · change |senc_sScale1DInv R_m (1 / 8) (x 1)| ≤ 1; exact h1.2.2.1.mpr hx1_le
        · change |senc_sScale1DInv R_m (1 / 8) (x 2)| ≤ 1; exact h2.2.2.1.mpr hx2_le
      · intro hop
        have hx0_lt : |x 0| < c₁ :=
          h0.2.2.2.1.mp (by simpa only [hInv0] using hop 0)
        have hx1_lt : |x 1| < R_m :=
          h1.2.2.2.1.mp (by simpa only [hInv1] using hop 1)
        have hx2_lt : |x 2| < R_m :=
          h2.2.2.2.1.mp (by simpa only [hInv2] using hop 2)
        have hxr_lt : max (|x 1|) (|x 2|) < R_m := max_lt hx1_lt hx2_lt
        rcases hx with ⟨_, hxr_eq⟩ | ⟨hx0_eq, _⟩ <;> linarith

  have hb_bdry : b_two '' plCubeBdry 1 = α_m '' A_mid ∪ h_tilde '' A_end := by
    have hSub_mid : A_mid ⊆ C_ann := by
      rintro x ⟨hx0, hxr⟩
      exact ⟨by linarith, by linarith, by linarith⟩
    have hEqOn_end : Set.EqOn β_sph h_tilde A_end := by
      rintro x ⟨hx0, hxr⟩
      exact hβ_on_ht x (by linarith) (by linarith) (by linarith)
    calc b_two '' plCubeBdry 1
        = (β_sph ∘ Φ_scale) '' plCubeBdry 1 := rfl
      _ = β_sph '' (Φ_scale '' plCubeBdry 1) := Set.image_comp β_sph Φ_scale (plCubeBdry 1)
      _ = β_sph '' (A_mid ∪ A_end) := by rw [hImg_bdry_Φ]
      _ = β_sph '' A_mid ∪ β_sph '' A_end := Set.image_union β_sph A_mid A_end
      _ = α_m '' A_mid ∪ h_tilde '' A_end := by
          rw [(hEqOn_Cann.mono hSub_mid).image_eq, hEqOn_end.image_eq]

  have hb_on_Cann : ∀ x ∈ C_ann, b_two (Φ_scale_inv x) = α_m x := by
    intro x hx
    change β_sph (Φ_scale (Φ_scale_inv x)) = α_m x
    rw [hPL_scale.2.2.2.1 x]
    exact hEqOn_Cann hx

  have hb_on_ht : ∀ x : R3, c₁ - δ_x ≤ |x 0| → |x 0| ≤ c₁ + δ_x →
      max (|x 1|) (|x 2|) ≤ R_m + 1 / 8 → b_two (Φ_scale_inv x) = h_tilde x := by
    intro x h0_lo h0_hi hxr_hi
    change β_sph (Φ_scale (Φ_scale_inv x)) = h_tilde x
    rw [hPL_scale.2.2.2.1 x]
    exact hβ_on_ht x h0_lo h0_hi hxr_hi

  exact ⟨hPL_scale, hScale_iff,
    ⟨b_two, hPA_two, hPA_out, hInj_two, hb_bdry, hb_on_Cann, hb_on_ht⟩⟩

