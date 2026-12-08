import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part08

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem spb_ssa_crossed_tris_orient_and_slice_segs : ∀ (Ψ Ψ_inv : R3 → R3) (c₁ δ_x t_cut ε₀ : ℝ) (K₀ : List AnnTri3),
      0 < c₁ → 0 < δ_x →
      (∀ u ∈ pbPrismExtDom c₁ δ_x, Ψ_inv (Ψ u) = u) →
      (∀ z ∈ Ψ '' pbPrismExtDom c₁ δ_x, Ψ (Ψ_inv z) = z) →
      IsOrientedTriSurf2 K₀ →
      t_cut ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4) →
      ε₀ ∈ Set.Ioc (0 : ℝ) (1 / 4) →
      (∀ v ∈ annSurfVerts K₀, |(Ψ_inv v) 2 - t_cut| > ε₀) →
      (∀ τ ∈ K₀,
        (annTriSet τ ∩ (Ψ '' {u : R3 | u ∈ pbPrismExtDom c₁ δ_x ∧ |u 2| ≤ 3 / 4})).Nonempty →
        annTriSet τ ⊆ Ψ '' {u : R3 | |u 0| ≤ c₁ ∧ |u 1| < 1 ∧ |u 2| < 7 / 8} ∧
        (∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn Ψ_inv B (annTriSet τ)) ∧
        (∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Ψ A (Ψ_inv '' annTriSet τ))) →
      ∃ (T_cross : List AnnTri3) (E_up : List (R3 × R3)) (e_in e_out : AnnTri3 → R3 × R3),
        let t_lo := t_cut - ε₀
        let t_hi := t_cut + ε₀
        let φ_s : ℝ → ℝ × ℝ → R3 := fun s q => Ψ (BraidClosure.mkR3 q.1 q.2 s)
        let Δ_at : ℝ → Set R3 := fun s => φ_s s '' (Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1)
        T_cross.Nodup ∧
        E_up.Nodup ∧
        (∀ τ ∈ T_cross,
          τ ∈ K₀ ∧
          (annTriSet τ ∩ Δ_at t_cut).Nonempty ∧
          (annTriSet τ ∩ (Ψ '' {u : R3 | u ∈ pbPrismExtDom c₁ δ_x ∧ |u 2| ≤ 3 / 4})).Nonempty ∧
          (∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn Ψ_inv B (annTriSet τ))) ∧
        (∀ s ∈ Set.Icc t_lo t_hi, ∀ τ ∈ K₀, (annTriSet τ ∩ Δ_at s).Nonempty ↔ τ ∈ T_cross) ∧
        (∀ τ ∈ T_cross,
          e_in τ ∈ E_up ∧ e_out τ ∈ E_up ∧ e_in τ ≠ e_out τ ∧
          spb_ssa_IsTriOrientPair τ (e_in τ) (e_out τ)) ∧
        (∀ τ₁ ∈ T_cross, ∀ τ₂ ∈ T_cross,
          ({e_in τ₁, e_out τ₁} : Set (R3 × R3)) = {e_in τ₂, e_out τ₂} → τ₁ = τ₂) ∧
        (∀ τ₁ ∈ T_cross, ∀ τ₂ ∈ T_cross, e_in τ₁ = e_in τ₂ → τ₁ = τ₂) ∧
        (∀ τ₁ ∈ T_cross, ∀ τ₂ ∈ T_cross, e_out τ₁ = e_out τ₂ → τ₁ = τ₂) ∧
        (∀ e ∈ E_up,
          (Ψ_inv e.1) 2 < t_lo ∧ t_hi < (Ψ_inv e.2) 2 ∧
          ((∃ τ ∈ T_cross, e_in τ = e) ↔ (e.1, e.2) ∈ annDirEdges K₀) ∧
          ((∃ τ ∈ T_cross, e_out τ = e) ↔ (e.2, e.1) ∈ annDirEdges K₀) ∧
          (∃ τ ∈ T_cross, e_in τ = e ∨ e_out τ = e) ∧
          (∀ t ∈ K₀, ({e.1, e.2} : Set R3) ⊆ spbTriVertSet t →
            t ∈ T_cross ∧ (e_in t = e ∨ e_out t = e)) ∧
          (((e.1, e.2) ∈ annBdryEdges K₀ ∨ (e.2, e.1) ∈ annBdryEdges K₀) →
            ∀ s ∈ Set.Icc t_lo t_hi, φ_s s (spbEdgePt2D Ψ_inv e s) ∈ annBdryCarrier K₀)) ∧
        (∀ z ∈ annBdryCarrier K₀ ∩ Δ_at t_cut,
          ∃ e ∈ E_up,
            ((e.1, e.2) ∈ annBdryEdges K₀ ∨ (e.2, e.1) ∈ annBdryEdges K₀) ∧
            z = φ_s t_cut (spbEdgePt2D Ψ_inv e t_cut)) ∧
        (∀ s ∈ Set.Icc t_lo t_hi,
          (∀ e ∈ E_up,
            |(spbEdgePt2D Ψ_inv e s).1| ≤ c₁ ∧
            |(spbEdgePt2D Ψ_inv e s).2| < 1 ∧
            φ_s s (spbEdgePt2D Ψ_inv e s) = spbEdgePt3D Ψ_inv e s) ∧
          (∀ e₁ ∈ E_up, ∀ e₂ ∈ E_up,
            spbEdgePt2D Ψ_inv e₁ s = spbEdgePt2D Ψ_inv e₂ s → e₁ = e₂) ∧
          (∀ τ ∈ T_cross,
            annTriSet τ ∩ Δ_at s =
              φ_s s '' segment ℝ (spbEdgePt2D Ψ_inv (e_in τ) s) (spbEdgePt2D Ψ_inv (e_out τ) s)) ∧
          (∀ τ₁ ∈ T_cross, ∀ τ₂ ∈ T_cross, τ₁ ≠ τ₂ →
            ∀ q ∈ segment ℝ (spbEdgePt2D Ψ_inv (e_in τ₁) s) (spbEdgePt2D Ψ_inv (e_out τ₁) s) ∩
                  segment ℝ (spbEdgePt2D Ψ_inv (e_in τ₂) s) (spbEdgePt2D Ψ_inv (e_out τ₂) s),
              ∃ e_sh ∈ ({e_in τ₁, e_out τ₁} : Set (R3 × R3)) ∩ {e_in τ₂, e_out τ₂},
                q = spbEdgePt2D Ψ_inv e_sh s)) :=
by
  intro Ψ Ψ_inv c₁ δ_x t_cut ε₀ K₀ hc₁_pos hδ_pos hLeft_Ψ hRight_Ψ hOri ht_cut hε₀ hNoVert hLocal
  classical
  obtain ⟨hK_nd, hDir_nd, hNonColl, hConform, hFans⟩ := hOri
  let t_lo : ℝ := t_cut - ε₀
  let t_hi : ℝ := t_cut + ε₀
  let φ_s : ℝ → ℝ × ℝ → R3 := fun s q => Ψ (BraidClosure.mkR3 q.1 q.2 s)
  let Rect2D : Set (ℝ × ℝ) := Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1
  let Δ_at : ℝ → Set R3 := fun s => φ_s s '' Rect2D
  let W_34 : Set R3 := Ψ '' {u : R3 | u ∈ pbPrismExtDom c₁ δ_x ∧ |u 2| ≤ 3 / 4}
  let Box_78 : Set R3 := {u : R3 | |u 0| ≤ c₁ ∧ |u 1| < 1 ∧ |u 2| < 7 / 8}
  let triDir : AnnTri3 → List (R3 × R3) := fun τ => [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)]

  have ht_lo_lt_hi : t_lo < t_hi := by dsimp [t_lo, t_hi]; linarith [hε₀.1]
  have ht_cut_mem : t_cut ∈ Set.Icc t_lo t_hi :=
    ⟨by dsimp [t_lo]; linarith [hε₀.1], by dsimp [t_hi]; linarith [hε₀.1]⟩

  have hMkR3_0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := by
    intro a b c; simp [BraidClosure.mkR3]
  have hMkR3_1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := by
    intro a b c; simp [BraidClosure.mkR3]
  have hMkR3_2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := by
    intro a b c; simp [BraidClosure.mkR3]

  
  
  
  have hVertDist : ∀ τ ∈ K₀, τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1 := by
    intro τ hτ
    have hnc := hNonColl τ hτ
    refine ⟨?_, ?_, ?_⟩
    · intro heq; apply hnc
      refine (collinear_pair ℝ τ.2.1 τ.2.2).subset ?_
      intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      rcases hx with rfl | rfl | rfl
      · exact Or.inl heq
      · exact Or.inl rfl
      · exact Or.inr rfl
    · intro heq; apply hnc
      refine (collinear_pair ℝ τ.1 τ.2.2).subset ?_
      intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      rcases hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr heq
      · exact Or.inr rfl
    · intro heq; apply hnc
      refine (collinear_pair ℝ τ.1 τ.2.1).subset ?_
      intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      rcases hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inl heq

  have hVertMem : ∀ τ ∈ K₀, ∀ v ∈ spbTriVertSet τ, v ∈ annSurfVerts K₀ := by
    intro τ hτ v hv
    unfold annSurfVerts
    rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
    refine ⟨τ, hτ, ?_⟩
    simp only [spbTriVertSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with h | h | h <;> simp [h]

  have hVertGap : ∀ τ ∈ K₀, ∀ v ∈ spbTriVertSet τ,
      (Ψ_inv v) 2 < t_lo ∨ t_hi < (Ψ_inv v) 2 := by
    intro τ hτ v hv
    have hgt : ε₀ < |(Ψ_inv v) 2 - t_cut| := hNoVert v (hVertMem τ hτ v hv)
    rcases lt_abs.mp hgt with hpos | hneg
    · exact Or.inr (by dsimp [t_hi]; linarith)
    · exact Or.inl (by dsimp [t_lo]; linarith)

  have hDirMem : ∀ d : R3 × R3, d ∈ annDirEdges K₀ ↔ ∃ τ ∈ K₀, d ∈ triDir τ := by
    intro d; unfold annDirEdges; exact List.mem_flatMap

  have hDirUnique : ∀ τ₁ ∈ K₀, ∀ τ₂ ∈ K₀, ∀ d : R3 × R3,
      d ∈ triDir τ₁ → d ∈ triDir τ₂ → τ₁ = τ₂ := by
    have hAux : ∀ L : List AnnTri3, (annDirEdges L).Nodup →
        ∀ τ₁ ∈ L, ∀ τ₂ ∈ L, ∀ d : R3 × R3, d ∈ triDir τ₁ → d ∈ triDir τ₂ → τ₁ = τ₂ := by
      intro L
      induction L with
      | nil => intro _ τ₁ h₁; cases h₁
      | cons t ts ih =>
        intro hnd τ₁ h₁ τ₂ h₂ d hd₁ hd₂
        have hEq : annDirEdges (t :: ts) = triDir t ++ annDirEdges ts := rfl
        rw [hEq, List.nodup_append] at hnd
        rcases hnd with ⟨_, hnd_ts, hdisj⟩
        rcases List.mem_cons.mp h₁ with rfl | h₁_ts <;>
          rcases List.mem_cons.mp h₂ with rfl | h₂_ts
        · rfl
        · exact False.elim (hdisj d hd₁ d (List.mem_flatMap.mpr ⟨τ₂, h₂_ts, hd₂⟩) rfl)
        · exact False.elim (hdisj d hd₂ d (List.mem_flatMap.mpr ⟨τ₁, h₁_ts, hd₁⟩) rfl)
        · exact ih hnd_ts τ₁ h₁_ts τ₂ h₂_ts d hd₁ hd₂
    exact hAux K₀ hDir_nd

  have hNoOppArrow : ∀ v ∈ annSurfVerts K₀, ∀ b c : R3,
      (b, c) ∈ annLinkArrows K₀ v → (c, b) ∉ annLinkArrows K₀ v := by
    intro v hv b c hbc hcb
    obtain ⟨us, hus_nd, _, hFan⟩ := hFans v hv
    rcases hFan with ⟨hk3, hPerm⟩ | ⟨hk2, hPerm⟩
    · rcases List.mem_map.mp ((hPerm.mem_iff).mp hbc) with ⟨i, _, hi_eq⟩
      rcases List.mem_map.mp ((hPerm.mem_iff).mp hcb) with ⟨j, _, hj_eq⟩
      have hi1 : us[i.val]'i.isLt = b := congrArg Prod.fst hi_eq
      have hi2 : us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = c :=
        congrArg Prod.snd hi_eq
      have hj1 : us[j.val]'j.isLt = c := congrArg Prod.fst hj_eq
      have hj2 : us[(j.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) = b :=
        congrArg Prod.snd hj_eq
      have heq_j : j.val = (i.val + 1) % us.length :=
        (hus_nd.getElem_inj_iff).mp (hj1.trans hi2.symm)
      have heq_i : i.val = (j.val + 1) % us.length :=
        (hus_nd.getElem_inj_iff).mp (hi1.trans hj2.symm)
      have hi_lt : i.val < us.length := i.isLt
      by_cases hlt1 : i.val + 1 < us.length
      · rw [Nat.mod_eq_of_lt hlt1] at heq_j
        by_cases hlt2 : j.val + 1 < us.length
        · rw [Nat.mod_eq_of_lt hlt2] at heq_i; omega
        · have hj_top : j.val + 1 = us.length := by omega
          rw [hj_top, Nat.mod_self] at heq_i; omega
      · have hi_top : i.val + 1 = us.length := by omega
        rw [hi_top, Nat.mod_self] at heq_j
        have h1_lt : 0 + 1 < us.length := by omega
        rw [heq_j, Nat.mod_eq_of_lt h1_lt] at heq_i; omega
    · rcases List.mem_map.mp ((hPerm.mem_iff).mp hbc) with ⟨i, _, hi_eq⟩
      rcases List.mem_map.mp ((hPerm.mem_iff).mp hcb) with ⟨j, _, hj_eq⟩
      have hi1 : us[i.val]'(by omega) = b := congrArg Prod.fst hi_eq
      have hi2 : us[i.val + 1]'(by omega) = c := congrArg Prod.snd hi_eq
      have hj1 : us[j.val]'(by omega) = c := congrArg Prod.fst hj_eq
      have hj2 : us[j.val + 1]'(by omega) = b := congrArg Prod.snd hj_eq
      have heq_j : j.val = i.val + 1 := (hus_nd.getElem_inj_iff).mp (hj1.trans hi2.symm)
      have heq_i : i.val = j.val + 1 := (hus_nd.getElem_inj_iff).mp (hi1.trans hj2.symm)
      omega

  have hLinkEmit : ∀ t ∈ K₀,
      (t.2.1, t.2.2) ∈ annLinkArrows K₀ t.1 ∧
      (t.2.2, t.1) ∈ annLinkArrows K₀ t.2.1 ∧
      (t.1, t.2.1) ∈ annLinkArrows K₀ t.2.2 := by
    intro t ht
    obtain ⟨h12, h23, h31⟩ := hVertDist t ht
    refine ⟨?_, ?_, ?_⟩
    · unfold annLinkArrows; rw [List.mem_filterMap]; exact ⟨t, ht, by simp⟩
    · unfold annLinkArrows; rw [List.mem_filterMap]
      exact ⟨t, ht, by simp [h12.symm]⟩
    · unfold annLinkArrows; rw [List.mem_filterMap]
      exact ⟨t, ht, by simp [h31, h23.symm]⟩

  have hVertSetInj : ∀ τ₁ ∈ K₀, ∀ τ₂ ∈ K₀,
      spbTriVertSet τ₁ = spbTriVertSet τ₂ → τ₁ = τ₂ := by
    rintro ⟨p₀, p₁, p₂⟩ hτ₁ ⟨q₀, q₁, q₂⟩ hτ₂ hEqV
    obtain ⟨hq12, hq23, hq31⟩ := hVertDist (q₀, q₁, q₂) hτ₂
    have hp0_surf : p₀ ∈ annSurfVerts K₀ :=
      hVertMem (p₀, p₁, p₂) hτ₁ p₀ (by simp [spbTriVertSet])
    have hp0_arr : (p₁, p₂) ∈ annLinkArrows K₀ p₀ := (hLinkEmit (p₀, p₁, p₂) hτ₁).1
    have hEmit₂ := hLinkEmit (q₀, q₁, q₂) hτ₂
    have hq0 : q₀ = p₀ ∨ q₀ = p₁ ∨ q₀ = p₂ := by
      have hmem : q₀ ∈ spbTriVertSet (p₀, p₁, p₂) := by rw [hEqV]; simp [spbTriVertSet]
      simpa [spbTriVertSet] using hmem
    have hq1 : q₁ = p₀ ∨ q₁ = p₁ ∨ q₁ = p₂ := by
      have hmem : q₁ ∈ spbTriVertSet (p₀, p₁, p₂) := by rw [hEqV]; simp [spbTriVertSet]
      simpa [spbTriVertSet] using hmem
    have hq2 : q₂ = p₀ ∨ q₂ = p₁ ∨ q₂ = p₂ := by
      have hmem : q₂ ∈ spbTriVertSet (p₀, p₁, p₂) := by rw [hEqV]; simp [spbTriVertSet]
      simpa [spbTriVertSet] using hmem
    dsimp only at hq12 hq23 hq31 hEmit₂
    rcases hq0 with h0 | h0 | h0 <;>
      rcases hq1 with h1 | h1 | h1 <;>
      rcases hq2 with h2 | h2 | h2 <;>
      simp only [h0, h1, h2] at hq12 hq23 hq31 hτ₂ hEmit₂ ⊢ <;>
      first
      | exact False.elim (hq12 rfl)
      | exact False.elim (hq23 rfl)
      | exact False.elim (hq31 rfl)
      | exact False.elim (hNoOppArrow p₀ hp0_surf p₁ p₂ hp0_arr hEmit₂.1)
      | exact False.elim (hNoOppArrow p₀ hp0_surf p₁ p₂ hp0_arr hEmit₂.2.1)
      | exact False.elim (hNoOppArrow p₀ hp0_surf p₁ p₂ hp0_arr hEmit₂.2.2)
      | exact hDirUnique (p₀, p₁, p₂) hτ₁ _ hτ₂ (p₀, p₁)
          (by simp [triDir]) (by simp [triDir])

  have hNonCollSeg : ∀ (x₀ x₁ x₂ y : R3) (t : ℝ),
      ¬ Collinear ℝ ({x₀, x₁, x₂} : Set R3) →
      y ∈ ({x₀, x₁, x₂} : Set R3) →
      0 < t → t < 1 →
      (1 - t) • x₀ + t • y ∉ segment ℝ x₁ x₂ := by
    intro x₀ x₁ x₂ y t hnc hy ht0 ht1 hseg
    rcases hseg with ⟨a₁, a₂, _, _, ha12, hEq⟩
    have h1t_ne : 1 - t ≠ 0 := by linarith
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with hy_eq | hy_eq | hy_eq
    · rw [hy_eq] at hEq
      have hx₀_eq : x₀ = AffineMap.lineMap x₁ x₂ a₂ := by
        ext i
        have hi := congrArg (fun v : R3 => v i) hEq
        simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul] at hi ⊢
        calc x₀ i = (1 - t) * x₀ i + t * x₀ i := by ring
          _ = a₁ * x₁ i + a₂ * x₂ i := hi.symm
          _ = (1 - a₂) * x₁ i + a₂ * x₂ i := by rw [show a₁ = 1 - a₂ by linarith]
      have hmem : x₀ ∈ line[ℝ, x₁, x₂] := by
        rw [hx₀_eq]; exact AffineMap.lineMap_mem_affineSpan_pair a₂ x₁ x₂
      exact hnc (collinear_insert_of_mem_affineSpan_pair hmem)
    · rw [hy_eq] at hEq
      let r : ℝ := a₂ / (1 - t)
      have hx₀_eq : x₀ = AffineMap.lineMap x₁ x₂ r := by
        ext i
        have hi := congrArg (fun v : R3 => v i) hEq
        simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul] at hi ⊢
        have hmul : (1 - t) * x₀ i = (1 - t - a₂) * x₁ i + a₂ * x₂ i := by
          rw [show a₁ = 1 - a₂ by linarith] at hi
          linear_combination hi.symm
        calc x₀ i = ((1 - t) * x₀ i) / (1 - t) := by rw [mul_div_cancel_left₀ _ h1t_ne]
          _ = ((1 - t - a₂) * x₁ i + a₂ * x₂ i) / (1 - t) := by rw [hmul]
          _ = (1 - r) * x₁ i + r * x₂ i := by dsimp [r]; field_simp [h1t_ne]
      have hmem : x₀ ∈ line[ℝ, x₁, x₂] := by
        rw [hx₀_eq]; exact AffineMap.lineMap_mem_affineSpan_pair r x₁ x₂
      exact hnc (collinear_insert_of_mem_affineSpan_pair hmem)
    · rw [hy_eq] at hEq
      let r : ℝ := a₁ / (1 - t)
      have hx₀_eq : x₀ = AffineMap.lineMap x₂ x₁ r := by
        ext i
        have hi := congrArg (fun v : R3 => v i) hEq
        simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul] at hi ⊢
        have hmul : (1 - t) * x₀ i = (1 - t - a₁) * x₂ i + a₁ * x₁ i := by
          rw [show a₂ = 1 - a₁ by linarith] at hi
          linear_combination hi.symm
        calc x₀ i = ((1 - t) * x₀ i) / (1 - t) := by rw [mul_div_cancel_left₀ _ h1t_ne]
          _ = ((1 - t - a₁) * x₂ i + a₁ * x₁ i) / (1 - t) := by rw [hmul]
          _ = (1 - r) * x₂ i + r * x₁ i := by dsimp [r]; field_simp [h1t_ne]
      have hmem : x₀ ∈ line[ℝ, x₂, x₁] := by
        rw [hx₀_eq]; exact AffineMap.lineMap_mem_affineSpan_pair r x₂ x₁
      have hcoll : Collinear ℝ ({x₀, x₂, x₁} : Set R3) :=
        collinear_insert_of_mem_affineSpan_pair hmem
      exact hnc (hcoll.subset (by intro z hz; simp at hz ⊢; tauto))

  have hHullSupport : ∀ τ₁ ∈ K₀, ∀ τ₂ ∈ K₀, ∀ a b c d : R3, ∀ lam : ℝ,
      a ∈ spbTriVertSet τ₁ → b ∈ spbTriVertSet τ₁ →
      ({c, d} : Set R3) ⊆ spbTriVertSet τ₂ →
      0 < lam → lam < 1 →
      (1 - lam) • a + lam • b ∈ segment ℝ c d →
      a ∈ ({c, d} : Set R3) ∧ b ∈ ({c, d} : Set R3) := by
    intro τ₁ hτ₁ τ₂ hτ₂ a b c d lam ha hb hcd hlam0 hlam1 hp_cd
    have hCrossVert : ∀ u v : R3, ∀ μ : ℝ,
        u ∈ spbTriVertSet τ₁ → v ∈ spbTriVertSet τ₁ →
        0 < μ → μ < 1 → (1 - μ) • u + μ • v ∈ annTriSet τ₂ →
        u ∈ spbTriVertSet τ₂ := by
      intro u v μ hu hv hμ0 hμ1 hq_τ₂
      have hu_hull : u ∈ annTriSet τ₁ := subset_convexHull ℝ _ hu
      have hv_hull : v ∈ annTriSet τ₁ := subset_convexHull ℝ _ hv
      have hq_seg : (1 - μ) • u + μ • v ∈ segment ℝ u v :=
        ⟨1 - μ, μ, by linarith, by linarith, by ring, rfl⟩
      have hq_τ₁ : (1 - μ) • u + μ • v ∈ annTriSet τ₁ :=
        (convex_convexHull ℝ _).segment_subset hu_hull hv_hull hq_seg
      have hq_inter : (1 - μ) • u + μ • v ∈
          convexHull ℝ (spbTriVertSet τ₁ ∩ spbTriVertSet τ₂) := by
        have h := hConform τ₁ hτ₁ τ₂ hτ₂
        exact h ▸ ⟨hq_τ₁, hq_τ₂⟩
      by_contra hu_not
      simp only [spbTriVertSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl
      · have hsub : spbTriVertSet τ₁ ∩ spbTriVertSet τ₂ ⊆ segment ℝ τ₁.2.1 τ₁.2.2 := by
          rintro z ⟨hz1, hz2⟩
          simp only [spbTriVertSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hz1
          rcases hz1 with rfl | rfl | rfl
          · exact False.elim (hu_not hz2)
          · exact left_mem_segment ℝ _ _
          · exact right_mem_segment ℝ _ _
        exact hNonCollSeg τ₁.1 τ₁.2.1 τ₁.2.2 v μ (hNonColl τ₁ hτ₁) hv hμ0 hμ1
          (convexHull_min hsub (convex_segment _ _) hq_inter)
      · have hsub : spbTriVertSet τ₁ ∩ spbTriVertSet τ₂ ⊆ segment ℝ τ₁.1 τ₁.2.2 := by
          rintro z ⟨hz1, hz2⟩
          simp only [spbTriVertSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hz1
          rcases hz1 with rfl | rfl | rfl
          · exact left_mem_segment ℝ _ _
          · exact False.elim (hu_not hz2)
          · exact right_mem_segment ℝ _ _
        have hnc' : ¬ Collinear ℝ ({τ₁.2.1, τ₁.1, τ₁.2.2} : Set R3) := fun hc =>
          hNonColl τ₁ hτ₁ (hc.subset (by intro z hz; simp at hz ⊢; tauto))
        exact hNonCollSeg τ₁.2.1 τ₁.1 τ₁.2.2 v μ hnc'
          (by simp only [spbTriVertSet] at hv; simp at hv ⊢; tauto) hμ0 hμ1
          (convexHull_min hsub (convex_segment _ _) hq_inter)
      · have hsub : spbTriVertSet τ₁ ∩ spbTriVertSet τ₂ ⊆ segment ℝ τ₁.1 τ₁.2.1 := by
          rintro z ⟨hz1, hz2⟩
          simp only [spbTriVertSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hz1
          rcases hz1 with rfl | rfl | rfl
          · exact left_mem_segment ℝ _ _
          · exact right_mem_segment ℝ _ _
          · exact False.elim (hu_not hz2)
        have hnc' : ¬ Collinear ℝ ({τ₁.2.2, τ₁.1, τ₁.2.1} : Set R3) := fun hc =>
          hNonColl τ₁ hτ₁ (hc.subset (by intro z hz; simp at hz ⊢; tauto))
        exact hNonCollSeg τ₁.2.2 τ₁.1 τ₁.2.1 v μ hnc'
          (by simp only [spbTriVertSet] at hv; simp at hv ⊢; tauto) hμ0 hμ1
          (convexHull_min hsub (convex_segment _ _) hq_inter)
    have hc_τ₂ : c ∈ annTriSet τ₂ := subset_convexHull ℝ _ (hcd (by simp))
    have hd_τ₂ : d ∈ annTriSet τ₂ := subset_convexHull ℝ _ (hcd (by simp))
    have hp_τ₂ : (1 - lam) • a + lam • b ∈ annTriSet τ₂ :=
      (convex_convexHull ℝ _).segment_subset hc_τ₂ hd_τ₂ hp_cd
    have h_swap_eq : (1 - (1 - lam)) • b + (1 - lam) • a = (1 - lam) • a + lam • b := by
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have ha_V₂ : a ∈ spbTriVertSet τ₂ := hCrossVert a b lam ha hb hlam0 hlam1 hp_τ₂
    have hb_V₂ : b ∈ spbTriVertSet τ₂ :=
      hCrossVert b a (1 - lam) hb ha (by linarith) (by linarith) (h_swap_eq.symm ▸ hp_τ₂)
    have hInEdge : ∀ u v : R3, ∀ μ : ℝ,
        u ∈ spbTriVertSet τ₂ → v ∈ spbTriVertSet τ₂ →
        0 < μ → μ < 1 → (1 - μ) • u + μ • v ∈ segment ℝ c d →
        u ∈ ({c, d} : Set R3) := by
      intro u v μ hu hv hμ0 hμ1 hq_cd
      by_contra hu_not
      have hc_ne_u : c ≠ u := fun h => hu_not (by simp [h])
      have hd_ne_u : d ≠ u := fun h => hu_not (by simp [h])
      have hc_V₂ : c ∈ spbTriVertSet τ₂ := hcd (by simp)
      have hd_V₂ : d ∈ spbTriVertSet τ₂ := hcd (by simp)
      simp only [spbTriVertSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hc_V₂ hd_V₂
      rcases hu with rfl | rfl | rfl
      · have hc_seg : c ∈ segment ℝ τ₂.2.1 τ₂.2.2 := by
          rcases hc_V₂ with rfl | rfl | rfl
          · exact False.elim (hc_ne_u rfl)
          · exact left_mem_segment ℝ _ _
          · exact right_mem_segment ℝ _ _
        have hd_seg : d ∈ segment ℝ τ₂.2.1 τ₂.2.2 := by
          rcases hd_V₂ with rfl | rfl | rfl
          · exact False.elim (hd_ne_u rfl)
          · exact left_mem_segment ℝ _ _
          · exact right_mem_segment ℝ _ _
        exact hNonCollSeg τ₂.1 τ₂.2.1 τ₂.2.2 v μ (hNonColl τ₂ hτ₂) hv hμ0 hμ1
          ((convex_segment _ _).segment_subset hc_seg hd_seg hq_cd)
      · have hc_seg : c ∈ segment ℝ τ₂.1 τ₂.2.2 := by
          rcases hc_V₂ with rfl | rfl | rfl
          · exact left_mem_segment ℝ _ _
          · exact False.elim (hc_ne_u rfl)
          · exact right_mem_segment ℝ _ _
        have hd_seg : d ∈ segment ℝ τ₂.1 τ₂.2.2 := by
          rcases hd_V₂ with rfl | rfl | rfl
          · exact left_mem_segment ℝ _ _
          · exact False.elim (hd_ne_u rfl)
          · exact right_mem_segment ℝ _ _
        have hnc' : ¬ Collinear ℝ ({τ₂.2.1, τ₂.1, τ₂.2.2} : Set R3) := fun hc =>
          hNonColl τ₂ hτ₂ (hc.subset (by intro z hz; simp at hz ⊢; tauto))
        exact hNonCollSeg τ₂.2.1 τ₂.1 τ₂.2.2 v μ hnc'
          (by simp only [spbTriVertSet] at hv; simp at hv ⊢; tauto) hμ0 hμ1
          ((convex_segment _ _).segment_subset hc_seg hd_seg hq_cd)
      · have hc_seg : c ∈ segment ℝ τ₂.1 τ₂.2.1 := by
          rcases hc_V₂ with rfl | rfl | rfl
          · exact left_mem_segment ℝ _ _
          · exact right_mem_segment ℝ _ _
          · exact False.elim (hc_ne_u rfl)
        have hd_seg : d ∈ segment ℝ τ₂.1 τ₂.2.1 := by
          rcases hd_V₂ with rfl | rfl | rfl
          · exact left_mem_segment ℝ _ _
          · exact right_mem_segment ℝ _ _
          · exact False.elim (hd_ne_u rfl)
        have hnc' : ¬ Collinear ℝ ({τ₂.2.2, τ₂.1, τ₂.2.1} : Set R3) := fun hc =>
          hNonColl τ₂ hτ₂ (hc.subset (by intro z hz; simp at hz ⊢; tauto))
        exact hNonCollSeg τ₂.2.2 τ₂.1 τ₂.2.1 v μ hnc'
          (by simp only [spbTriVertSet] at hv; simp at hv ⊢; tauto) hμ0 hμ1
          ((convex_segment _ _).segment_subset hc_seg hd_seg hq_cd)
    exact ⟨hInEdge a b lam ha_V₂ hb_V₂ hlam0 hlam1 hp_cd,
      hInEdge b a (1 - lam) hb_V₂ ha_V₂ (by linarith) (by linarith) (h_swap_eq.symm ▸ hp_cd)⟩

  have hInterDich : ∀ τ₁ ∈ K₀, ∀ τ₂ ∈ K₀, τ₁ ≠ τ₂ →
      ∀ p ∈ annTriSet τ₁ ∩ annTriSet τ₂,
      (∃ v ∈ spbTriVertSet τ₁ ∩ spbTriVertSet τ₂, p = v) ∨
      (∃ u w : R3, u ≠ w ∧
        ({u, w} : Set R3) ⊆ spbTriVertSet τ₁ ∩ spbTriVertSet τ₂ ∧ p ∈ segment ℝ u w) := by
    intro τ₁ hτ₁ τ₂ hτ₂ hne p hp
    obtain ⟨hd12, hd23, hd31⟩ := hVertDist τ₁ hτ₁
    have hNotSub : ¬ (spbTriVertSet τ₁ ⊆ spbTriVertSet τ₂) := by
      intro hSub
      apply hne
      apply hVertSetInj τ₁ hτ₁ τ₂ hτ₂
      refine Set.Subset.antisymm hSub ?_
      intro w hw
      by_contra hw_not
      have hp0 := hSub (by simp [spbTriVertSet] : τ₁.1 ∈ spbTriVertSet τ₁)
      have hp1 := hSub (by simp [spbTriVertSet] : τ₁.2.1 ∈ spbTriVertSet τ₁)
      have hp2 := hSub (by simp [spbTriVertSet] : τ₁.2.2 ∈ spbTriVertSet τ₁)
      have hne0 : τ₁.1 ≠ w := fun h => hw_not (by simp [spbTriVertSet, h])
      have hne1 : τ₁.2.1 ≠ w := fun h => hw_not (by simp [spbTriVertSet, h])
      have hne2 : τ₁.2.2 ≠ w := fun h => hw_not (by simp [spbTriVertSet, h])
      have hPigeon : ∀ r₁ r₂ : R3,
          (τ₁.1 = r₁ ∨ τ₁.1 = r₂) → (τ₁.2.1 = r₁ ∨ τ₁.2.1 = r₂) →
          (τ₁.2.2 = r₁ ∨ τ₁.2.2 = r₂) → False := by
        rintro r₁ r₂ (h0 | h0) (h1 | h1) (h2 | h2)
        · exact hd12 (h0.trans h1.symm)
        · exact hd12 (h0.trans h1.symm)
        · exact hd31 (h2.trans h0.symm)
        · exact hd23 (h1.trans h2.symm)
        · exact hd23 (h1.trans h2.symm)
        · exact hd31 (h2.trans h0.symm)
        · exact hd12 (h0.trans h1.symm)
        · exact hd12 (h0.trans h1.symm)
      simp only [spbTriVertSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hw hp0 hp1 hp2
      rcases hw with rfl | rfl | rfl
      · exact hPigeon τ₂.2.1 τ₂.2.2
          (hp0.resolve_left hne0) (hp1.resolve_left hne1) (hp2.resolve_left hne2)
      · exact hPigeon τ₂.1 τ₂.2.2
          (by rcases hp0 with h | h | h; exact Or.inl h; exact False.elim (hne0 h); exact Or.inr h)
          (by rcases hp1 with h | h | h; exact Or.inl h; exact False.elim (hne1 h); exact Or.inr h)
          (by rcases hp2 with h | h | h; exact Or.inl h; exact False.elim (hne2 h); exact Or.inr h)
      · exact hPigeon τ₂.1 τ₂.2.1
          (by rcases hp0 with h | h | h; exact Or.inl h; exact Or.inr h; exact False.elim (hne0 h))
          (by rcases hp1 with h | h | h; exact Or.inl h; exact Or.inr h; exact False.elim (hne1 h))
          (by rcases hp2 with h | h | h; exact Or.inl h; exact Or.inr h; exact False.elim (hne2 h))
    have hPairConfine : ∃ x y : R3, x ≠ y ∧
        ({x, y} : Set R3) ⊆ spbTriVertSet τ₁ ∧
        spbTriVertSet τ₁ ∩ spbTriVertSet τ₂ ⊆ ({x, y} : Set R3) := by
      by_cases h0 : τ₁.1 ∈ spbTriVertSet τ₂
      · by_cases h1 : τ₁.2.1 ∈ spbTriVertSet τ₂
        · have h2 : τ₁.2.2 ∉ spbTriVertSet τ₂ := fun h2 =>
            hNotSub (by intro z hz; simp [spbTriVertSet] at hz; rcases hz with rfl | rfl | rfl <;> assumption)
          refine ⟨τ₁.1, τ₁.2.1, hd12, by intro z hz; simp at hz; rcases hz with rfl | rfl <;> simp [spbTriVertSet], ?_⟩
          rintro z ⟨hz1, hz2⟩
          simp only [spbTriVertSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hz1 ⊢
          rcases hz1 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact False.elim (h2 hz2)
        · refine ⟨τ₁.1, τ₁.2.2, hd31.symm, by intro z hz; simp at hz; rcases hz with rfl | rfl <;> simp [spbTriVertSet], ?_⟩
          rintro z ⟨hz1, hz2⟩
          simp only [spbTriVertSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hz1 ⊢
          rcases hz1 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact False.elim (h1 hz2)
          · exact Or.inr rfl
      · refine ⟨τ₁.2.1, τ₁.2.2, hd23, by intro z hz; simp at hz; rcases hz with rfl | rfl <;> simp [spbTriVertSet], ?_⟩
        rintro z ⟨hz1, hz2⟩
        simp only [spbTriVertSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hz1 ⊢
        rcases hz1 with rfl | rfl | rfl
        · exact False.elim (h0 hz2)
        · exact Or.inl rfl
        · exact Or.inr rfl
    obtain ⟨x, y, hxy, hxy_V1, hI_sub⟩ := hPairConfine
    have hx_V1 : x ∈ spbTriVertSet τ₁ := hxy_V1 (by simp)
    have hy_V1 : y ∈ spbTriVertSet τ₁ := hxy_V1 (by simp)
    have hp_hull : p ∈ convexHull ℝ (spbTriVertSet τ₁ ∩ spbTriVertSet τ₂) := by
      have h := hConform τ₁ hτ₁ τ₂ hτ₂
      exact h ▸ hp
    by_cases hx2 : x ∈ spbTriVertSet τ₂
    · by_cases hy2 : y ∈ spbTriVertSet τ₂
      · have hI_eq : spbTriVertSet τ₁ ∩ spbTriVertSet τ₂ = ({x, y} : Set R3) := by
          refine Set.Subset.antisymm hI_sub ?_
          intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl
          · exact ⟨hx_V1, hx2⟩
          · exact ⟨hy_V1, hy2⟩
        rw [hI_eq, convexHull_pair] at hp_hull
        exact Or.inr ⟨x, y, hxy, hI_eq ▸ Set.Subset.rfl, hp_hull⟩
      · have hI_eq : spbTriVertSet τ₁ ∩ spbTriVertSet τ₂ = ({x} : Set R3) := by
          ext z; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
          constructor
          · intro hz
            rcases hI_sub hz with rfl | rfl
            · rfl
            · exact False.elim (hy2 hz.2)
          · rintro rfl; exact ⟨hx_V1, hx2⟩
        rw [hI_eq, convexHull_singleton, Set.mem_singleton_iff] at hp_hull
        exact Or.inl ⟨x, ⟨hx_V1, hx2⟩, hp_hull⟩
    · by_cases hy2 : y ∈ spbTriVertSet τ₂
      · have hI_eq : spbTriVertSet τ₁ ∩ spbTriVertSet τ₂ = ({y} : Set R3) := by
          ext z; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
          constructor
          · intro hz
            rcases hI_sub hz with rfl | rfl
            · exact False.elim (hx2 hz.2)
            · rfl
          · rintro rfl; exact ⟨hy_V1, hy2⟩
        rw [hI_eq, convexHull_singleton, Set.mem_singleton_iff] at hp_hull
        exact Or.inl ⟨y, ⟨hy_V1, hy2⟩, hp_hull⟩
      · have hI_eq : spbTriVertSet τ₁ ∩ spbTriVertSet τ₂ = (∅ : Set R3) := by
          ext z; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
          intro hz
          rcases hI_sub hz with rfl | rfl
          · exact hx2 hz.2
          · exact hy2 hz.2
        rw [hI_eq, convexHull_empty] at hp_hull
        exact False.elim hp_hull

  
  
  
  let TriOrientSpec : AnnTri3 → (R3 × R3) × (R3 × R3) → Prop := fun τ p =>
    let e₁ := p.1
    let e₂ := p.2
    e₁ ≠ e₂ ∧
    spb_ssa_IsTriOrientPair τ e₁ e₂ ∧
    ({e₁.1, e₁.2, e₂.1, e₂.2} : Set R3) = spbTriVertSet τ ∧
    (Ψ_inv e₁.1) 2 < t_lo ∧ t_hi < (Ψ_inv e₁.2) 2 ∧
    (Ψ_inv e₂.1) 2 < t_lo ∧ t_hi < (Ψ_inv e₂.2) 2 ∧
    (e₁.1, e₁.2) ∈ triDir τ ∧
    (e₂.2, e₂.1) ∈ triDir τ ∧
    (∀ e : R3 × R3, ({e.1, e.2} : Set R3) ⊆ spbTriVertSet τ →
      (Ψ_inv e.1) 2 < t_lo → t_hi < (Ψ_inv e.2) 2 →
      (e = e₁ ∨ e = e₂) ∧
      (e = e₁ ↔ (e.1, e.2) ∈ triDir τ) ∧
      (e = e₂ ↔ (e.2, e.1) ∈ triDir τ))

  have hOrientCase1 : ∀ (τ : AnnTri3) (a b c : R3),
      a ≠ b → b ≠ c → c ≠ a →
      (Ψ_inv a) 2 < t_lo → t_hi < (Ψ_inv b) 2 → t_hi < (Ψ_inv c) 2 →
      (τ = (a, b, c) ∨ τ = (b, c, a) ∨ τ = (c, a, b)) →
      TriOrientSpec τ ((a, b), (a, c)) := by
    intro τ a b c hab hbc hca ha hb hc hrot
    have hVertEq : spbTriVertSet τ = ({a, b, c} : Set R3) := by
      rcases hrot with rfl | rfl | rfl <;>
        · ext z; simp [spbTriVertSet]; try tauto
    have hDirEq : ∀ d : R3 × R3, d ∈ triDir τ ↔ d = (a, b) ∨ d = (b, c) ∨ d = (c, a) := by
      intro d
      rcases hrot with rfl | rfl | rfl <;>
        · simp [triDir]; try tauto
    refine ⟨fun h => hbc (Prod.mk.inj h).2, Or.inl ⟨rfl, hrot⟩, ?_, ha, hb, ha, hc,
      (hDirEq (a, b)).mpr (Or.inl rfl), (hDirEq (c, a)).mpr (Or.inr (Or.inr rfl)), ?_⟩
    · rw [hVertEq]; ext z; simp; tauto
    · rintro ⟨x, y⟩ hxy hx_lo hy_hi
      rw [hVertEq] at hxy
      have hx_mem : x ∈ ({a, b, c} : Set R3) := hxy (by simp)
      have hy_mem : y ∈ ({a, b, c} : Set R3) := hxy (by simp)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx_mem hy_mem
      have hx_eq : x = a := by
        rcases hx_mem with hx | hx | hx
        · exact hx
        · rw [hx] at hx_lo; linarith
        · rw [hx] at hx_lo; linarith
      rw [hx_eq]
      have hy_bc : y = b ∨ y = c := by
        rcases hy_mem with hy | hy | hy
        · rw [hy] at hy_hi; linarith
        · exact Or.inl hy
        · exact Or.inr hy
      have h_ac_not : (a, c) ∉ triDir τ := by
        rw [hDirEq]
        rintro (h | h | h)
        · exact hbc (Prod.mk.inj h).2.symm
        · exact hab (Prod.mk.inj h).1
        · exact hca (Prod.mk.inj h).1.symm
      have h_ba_not : (b, a) ∉ triDir τ := by
        rw [hDirEq]
        rintro (h | h | h)
        · exact hab (Prod.mk.inj h).1.symm
        · exact hca (Prod.mk.inj h).2.symm
        · exact hbc (Prod.mk.inj h).1
      rcases hy_bc with hy | hy <;> rw [hy]
      · refine ⟨Or.inl rfl, ?_, ?_⟩
        · exact ⟨fun _ => (hDirEq (a, b)).mpr (Or.inl rfl), fun _ => rfl⟩
        · exact ⟨fun h => False.elim (hbc (Prod.mk.inj h).2), fun h => False.elim (h_ba_not h)⟩
      · refine ⟨Or.inr rfl, ?_, ?_⟩
        · exact ⟨fun h => False.elim (hbc (Prod.mk.inj h).2.symm), fun h => False.elim (h_ac_not h)⟩
        · exact ⟨fun _ => (hDirEq (c, a)).mpr (Or.inr (Or.inr rfl)), fun _ => rfl⟩

  have hOrientCase2 : ∀ (τ : AnnTri3) (a b c : R3),
      a ≠ b → b ≠ c → c ≠ a →
      t_hi < (Ψ_inv a) 2 → (Ψ_inv b) 2 < t_lo → (Ψ_inv c) 2 < t_lo →
      (τ = (a, b, c) ∨ τ = (b, c, a) ∨ τ = (c, a, b)) →
      TriOrientSpec τ ((c, a), (b, a)) := by
    intro τ a b c hab hbc hca ha hb hc hrot
    have hVertEq : spbTriVertSet τ = ({a, b, c} : Set R3) := by
      rcases hrot with rfl | rfl | rfl <;>
        · ext z; simp [spbTriVertSet]; try tauto
    have hDirEq : ∀ d : R3 × R3, d ∈ triDir τ ↔ d = (a, b) ∨ d = (b, c) ∨ d = (c, a) := by
      intro d
      rcases hrot with rfl | rfl | rfl <;>
        · simp [triDir]; try tauto
    refine ⟨fun h => hbc.symm (Prod.mk.inj h).1, Or.inr ⟨rfl, hrot⟩, ?_, hc, ha, hb, ha,
      (hDirEq (c, a)).mpr (Or.inr (Or.inr rfl)), (hDirEq (a, b)).mpr (Or.inl rfl), ?_⟩
    · rw [hVertEq]; ext z; simp; tauto
    · rintro ⟨x, y⟩ hxy hx_lo hy_hi
      rw [hVertEq] at hxy
      have hx_mem : x ∈ ({a, b, c} : Set R3) := hxy (by simp)
      have hy_mem : y ∈ ({a, b, c} : Set R3) := hxy (by simp)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx_mem hy_mem
      have hy_eq : y = a := by
        rcases hy_mem with hy | hy | hy
        · exact hy
        · rw [hy] at hy_hi; linarith
        · rw [hy] at hy_hi; linarith
      rw [hy_eq]
      have hx_cb : x = c ∨ x = b := by
        rcases hx_mem with hx | hx | hx
        · rw [hx] at hx_lo; linarith
        · exact Or.inr hx
        · exact Or.inl hx
      have h_ba_not : (b, a) ∉ triDir τ := by
        rw [hDirEq]
        rintro (h | h | h)
        · exact hab (Prod.mk.inj h).1.symm
        · exact hca (Prod.mk.inj h).2.symm
        · exact hbc (Prod.mk.inj h).1
      have h_ac_not : (a, c) ∉ triDir τ := by
        rw [hDirEq]
        rintro (h | h | h)
        · exact hbc (Prod.mk.inj h).2.symm
        · exact hab (Prod.mk.inj h).1
        · exact hca (Prod.mk.inj h).1.symm
      rcases hx_cb with hx | hx <;> rw [hx]
      · refine ⟨Or.inl rfl, ?_, ?_⟩
        · exact ⟨fun _ => (hDirEq (c, a)).mpr (Or.inr (Or.inr rfl)), fun _ => rfl⟩
        · exact ⟨fun h => False.elim (hbc.symm (Prod.mk.inj h).1), fun h => False.elim (h_ac_not h)⟩
      · refine ⟨Or.inr rfl, ?_, ?_⟩
        · exact ⟨fun h => False.elim (hbc (Prod.mk.inj h).1), fun h => False.elim (h_ba_not h)⟩
        · exact ⟨fun _ => (hDirEq (a, b)).mpr (Or.inl rfl), fun _ => rfl⟩

  have hSingleTriOrient : ∀ τ ∈ K₀,
      (∃ v_lo ∈ spbTriVertSet τ, (Ψ_inv v_lo) 2 < t_lo) →
      (∃ v_hi ∈ spbTriVertSet τ, t_hi < (Ψ_inv v_hi) 2) →
      ∃ p : (R3 × R3) × (R3 × R3), TriOrientSpec τ p := by
    rintro ⟨p₀, p₁, p₂⟩ hτ ⟨v_lo, hv_lo, hlo⟩ ⟨v_hi, hv_hi, hhi⟩
    obtain ⟨hd01, hd12, hd20⟩ := hVertDist (p₀, p₁, p₂) hτ
    have hg0 := hVertGap (p₀, p₁, p₂) hτ p₀ (by simp [spbTriVertSet])
    have hg1 := hVertGap (p₀, p₁, p₂) hτ p₁ (by simp [spbTriVertSet])
    have hg2 := hVertGap (p₀, p₁, p₂) hτ p₂ (by simp [spbTriVertSet])
    rcases hg0 with h0_lo | h0_hi <;>
      rcases hg1 with h1_lo | h1_hi <;>
      rcases hg2 with h2_lo | h2_hi
    · exfalso
      simp only [spbTriVertSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hv_hi
      rcases hv_hi with h | h | h <;> (rw [h] at hhi; linarith)
    · exact ⟨((p₁, p₂), (p₀, p₂)),
        hOrientCase2 (p₀, p₁, p₂) p₂ p₀ p₁ hd20 hd01 hd12 h2_hi h0_lo h1_lo (Or.inr (Or.inl rfl))⟩
    · exact ⟨((p₀, p₁), (p₂, p₁)),
        hOrientCase2 (p₀, p₁, p₂) p₁ p₂ p₀ hd12 hd20 hd01 h1_hi h2_lo h0_lo (Or.inr (Or.inr rfl))⟩
    · exact ⟨((p₀, p₁), (p₀, p₂)),
        hOrientCase1 (p₀, p₁, p₂) p₀ p₁ p₂ hd01 hd12 hd20 h0_lo h1_hi h2_hi (Or.inl rfl)⟩
    · exact ⟨((p₂, p₀), (p₁, p₀)),
        hOrientCase2 (p₀, p₁, p₂) p₀ p₁ p₂ hd01 hd12 hd20 h0_hi h1_lo h2_lo (Or.inl rfl)⟩
    · exact ⟨((p₁, p₂), (p₁, p₀)),
        hOrientCase1 (p₀, p₁, p₂) p₁ p₂ p₀ hd12 hd20 hd01 h1_lo h2_hi h0_hi (Or.inr (Or.inr rfl))⟩
    · exact ⟨((p₂, p₀), (p₂, p₁)),
        hOrientCase1 (p₀, p₁, p₂) p₂ p₀ p₁ hd20 hd01 hd12 h2_lo h0_hi h1_hi (Or.inr (Or.inl rfl))⟩
    · exfalso
      simp only [spbTriVertSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hv_lo
      rcases hv_lo with h | h | h <;> (rw [h] at hlo; linarith)

  
  
  
  have hs_abs_le : ∀ s ∈ Set.Icc t_lo t_hi, |s| ≤ 3 / 4 ∧ |s| ≤ 1 := by
    intro s ⟨hs1, hs2⟩
    refine ⟨abs_le.mpr ⟨by dsimp [t_lo] at hs1; linarith [ht_cut.1, hε₀.2],
      by dsimp [t_hi] at hs2; linarith [ht_cut.2, hε₀.2]⟩,
      abs_le.mpr ⟨by dsimp [t_lo] at hs1; linarith [ht_cut.1, hε₀.2],
      by dsimp [t_hi] at hs2; linarith [ht_cut.2, hε₀.2]⟩⟩

  have hLift_in_ext : ∀ s ∈ Set.Icc t_lo t_hi, ∀ q ∈ Rect2D,
      BraidClosure.mkR3 q.1 q.2 s ∈ pbPrismExtDom c₁ δ_x ∧
      |(BraidClosure.mkR3 q.1 q.2 s) 2| ≤ 3 / 4 := by
    intro s hs q ⟨hq1, hq2⟩
    obtain ⟨hs34, hs1⟩ := hs_abs_le s hs
    have h0_le : |q.1| ≤ c₁ := abs_le.mpr hq1
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [hMkR3_0]; linarith
    · rw [hMkR3_1]; exact abs_le.mpr hq2
    · rw [hMkR3_2]; exact hs1
    · rw [hMkR3_2]; exact hs34

  have hDelta_sub_W34 : ∀ s ∈ Set.Icc t_lo t_hi, Δ_at s ⊆ W_34 := by
    rintro s hs _ ⟨q, hq, rfl⟩
    exact ⟨BraidClosure.mkR3 q.1 q.2 s, hLift_in_ext s hs q hq, rfl⟩

  have hInv_phi : ∀ s ∈ Set.Icc t_lo t_hi, ∀ q ∈ Rect2D,
      Ψ_inv (φ_s s q) = BraidClosure.mkR3 q.1 q.2 s := by
    intro s hs q hq
    exact hLeft_Ψ _ (hLift_in_ext s hs q hq).1

  have hInj_phi : ∀ s ∈ Set.Icc t_lo t_hi, Set.InjOn (φ_s s) Rect2D := by
    intro s hs q₁ hq₁ q₂ hq₂ hEq
    have hInvEq : BraidClosure.mkR3 q₁.1 q₁.2 s = BraidClosure.mkR3 q₂.1 q₂.2 s := by
      rw [← hInv_phi s hs q₁ hq₁, ← hInv_phi s hs q₂ hq₂, hEq]
    ext
    · have h0 := congrArg (fun v : R3 => v 0) hInvEq
      simpa [hMkR3_0] using h0
    · have h1 := congrArg (fun v : R3 => v 1) hInvEq
      simpa [hMkR3_1] using h1

  have hDelta_z : ∀ s ∈ Set.Icc t_lo t_hi, ∀ z ∈ Δ_at s, (Ψ_inv z) 2 = s := by
    rintro s hs _ ⟨q, hq, rfl⟩
    rw [hInv_phi s hs q hq, hMkR3_2]

  have hBox78_sub_ext : Box_78 ⊆ pbPrismExtDom c₁ δ_x := by
    rintro u ⟨hu0, hu1, hu2⟩
    exact ⟨by linarith, le_of_lt hu1, by linarith⟩

  have hBox78_inv : ∀ y ∈ Ψ '' Box_78, Ψ_inv y ∈ Box_78 ∧ Ψ (Ψ_inv y) = y := by
    rintro _ ⟨u, hu, rfl⟩
    have hu_ext : u ∈ pbPrismExtDom c₁ δ_x := hBox78_sub_ext hu
    rw [hLeft_Ψ u hu_ext]
    exact ⟨hu, rfl⟩

  have hConv_Rect2D : Convex ℝ Rect2D := by
    rintro ⟨x₁, x₂⟩ ⟨⟨hx1a, hx1b⟩, ⟨hx2a, hx2b⟩⟩ ⟨y₁, y₂⟩ ⟨⟨hy1a, hy1b⟩, ⟨hy2a, hy2b⟩⟩
      a b ha hb hab
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp <;> nlinarith

  have hAff2 : ∀ (B : R3 →ᵃ[ℝ] R3) (x y : R3) (a b : ℝ),
      a + b = 1 → B (a • x + b • y) = a • B x + b • B y := by
    intro B x y a b hab
    have ha : a = 1 - b := by linarith
    have h1 : a • x + b • y = AffineMap.lineMap x y b := by
      rw [AffineMap.lineMap_apply_module, ha]
    have h2 : a • B x + b • B y = AffineMap.lineMap (B x) (B y) b := by
      rw [AffineMap.lineMap_apply_module, ha]
    rw [h1, h2]
    exact B.apply_lineMap x y b

  have hAff3 : ∀ (B : R3 →ᵃ[ℝ] R3) (x₀ x₁ x₂ : R3) (a₀ a₁ a₂ : ℝ),
      0 ≤ a₁ → 0 ≤ a₂ → a₀ + a₁ + a₂ = 1 →
      B (a₀ • x₀ + a₁ • x₁ + a₂ • x₂) = a₀ • B x₀ + a₁ • B x₁ + a₂ • B x₂ := by
    intro B x₀ x₁ x₂ a₀ a₁ a₂ ha₁ ha₂ hsum
    by_cases h12 : a₁ + a₂ = 0
    · have hz1 : a₁ = 0 := by linarith
      have hz2 : a₂ = 0 := by linarith
      have hz0 : a₀ = 1 := by linarith
      subst hz0; subst hz1; subst hz2
      simp
    · let s₁₂ : ℝ := a₁ + a₂
      have hs12_ne : s₁₂ ≠ 0 := h12
      let w : R3 := (a₁ / s₁₂) • x₁ + (a₂ / s₁₂) • x₂
      have hcomb : a₀ • x₀ + a₁ • x₁ + a₂ • x₂ = a₀ • x₀ + s₁₂ • w := by
        ext i
        simp only [w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hs12_ne,
            ← mul_assoc, mul_div_cancel₀ _ hs12_ne]
        ring
      have hw_sum : a₁ / s₁₂ + a₂ / s₁₂ = 1 := by
        rw [← add_div]; exact div_self hs12_ne
      rw [hcomb, hAff2 B x₀ w a₀ s₁₂ (by dsimp [s₁₂]; linarith),
          hAff2 B x₁ x₂ (a₁ / s₁₂) (a₂ / s₁₂) hw_sum]
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hs12_ne,
          ← mul_assoc, mul_div_cancel₀ _ hs12_ne]
      ring

  have hTriHull3 : ∀ (v₀ v₁ v₂ y : R3),
      y ∈ convexHull ℝ ({v₀, v₁, v₂} : Set R3) →
      ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
        y = α₀ • v₀ + α₁ • v₁ + α₂ • v₂ := by
    intro v₀ v₁ v₂ y hy
    have hne : ({v₁, v₂} : Set R3).Nonempty := ⟨v₁, by simp⟩
    rw [convexHull_insert hne, convexHull_pair, mem_convexJoin] at hy
    rcases hy with ⟨u, hu, w, hw, hy_seg⟩
    rw [Set.mem_singleton_iff] at hu; subst hu
    rcases hy_seg with ⟨a, b, ha, hb, hab, rfl⟩
    rcases hw with ⟨c₁', c₂', hc₁, hc₂, hc12, rfl⟩
    refine ⟨a, b * c₁', b * c₂', ha, mul_nonneg hb hc₁, mul_nonneg hb hc₂, ?_, ?_⟩
    · calc a + b * c₁' + b * c₂' = a + b * (c₁' + c₂') := by ring
        _ = a + b * 1 := by rw [hc12]
        _ = 1 := by linarith
    · ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

  have hEdgePtProps : ∀ (τ : AnnTri3) (B : R3 →ᵃ[ℝ] R3),
      annTriSet τ ⊆ Ψ '' Box_78 →
      Set.EqOn Ψ_inv B (annTriSet τ) →
      ∀ s ∈ Set.Icc t_lo t_hi, ∀ e : R3 × R3,
        ({e.1, e.2} : Set R3) ⊆ spbTriVertSet τ →
        (Ψ_inv e.1) 2 < t_lo → t_hi < (Ψ_inv e.2) 2 →
        0 < spbEdgeLam Ψ_inv e s ∧ spbEdgeLam Ψ_inv e s < 1 ∧
        spbEdgePt3D Ψ_inv e s ∈ segment ℝ e.1 e.2 ∧
        spbEdgePt3D Ψ_inv e s ∈ annTriSet τ ∧
        Ψ_inv (spbEdgePt3D Ψ_inv e s) =
          BraidClosure.mkR3 (spbEdgePt2D Ψ_inv e s).1 (spbEdgePt2D Ψ_inv e s).2 s ∧
        |(spbEdgePt2D Ψ_inv e s).1| ≤ c₁ ∧
        |(spbEdgePt2D Ψ_inv e s).2| < 1 ∧
        spbEdgePt2D Ψ_inv e s ∈ Rect2D ∧
        φ_s s (spbEdgePt2D Ψ_inv e s) = spbEdgePt3D Ψ_inv e s ∧
        spbEdgePt3D Ψ_inv e s ∈ Δ_at s ∧
        (∀ z ∈ segment ℝ e.1 e.2, (Ψ_inv z) 2 = s → z = spbEdgePt3D Ψ_inv e s) := by
    intro τ B hSub_box hB s ⟨hs_lo, hs_hi⟩ e he_sub he1_lo he2_hi
    let lam := spbEdgeLam Ψ_inv e s
    have hden_pos : 0 < (Ψ_inv e.2) 2 - (Ψ_inv e.1) 2 := by linarith
    have hden_ne : (Ψ_inv e.2) 2 - (Ψ_inv e.1) 2 ≠ 0 := ne_of_gt hden_pos
    have hlam0 : 0 < lam := div_pos (by linarith) hden_pos
    have hlam1 : lam < 1 := (div_lt_one hden_pos).mpr (by linarith)
    have he1_τ : e.1 ∈ annTriSet τ := subset_convexHull ℝ _ (he_sub (by simp))
    have he2_τ : e.2 ∈ annTriSet τ := subset_convexHull ℝ _ (he_sub (by simp))
    have hP3_seg : spbEdgePt3D Ψ_inv e s ∈ segment ℝ e.1 e.2 :=
      ⟨1 - lam, lam, by linarith, le_of_lt hlam0, by ring, rfl⟩
    have hP3_τ : spbEdgePt3D Ψ_inv e s ∈ annTriSet τ :=
      (convex_convexHull ℝ _).segment_subset he1_τ he2_τ hP3_seg
    have hInv_comb : Ψ_inv (spbEdgePt3D Ψ_inv e s) = (1 - lam) • Ψ_inv e.1 + lam • Ψ_inv e.2 := by
      rw [hB hP3_τ]
      change B ((1 - lam) • e.1 + lam • e.2) = _
      rw [hAff2 B e.1 e.2 (1 - lam) lam (by ring), ← hB he1_τ, ← hB he2_τ]
    have hInv_mk : Ψ_inv (spbEdgePt3D Ψ_inv e s) =
        BraidClosure.mkR3 (spbEdgePt2D Ψ_inv e s).1 (spbEdgePt2D Ψ_inv e s).2 s := by
      rw [hInv_comb]
      ext i; fin_cases i
      · simp [spbEdgePt2D, BraidClosure.mkR3, lam]
      · simp [spbEdgePt2D, BraidClosure.mkR3, lam]
      · simp only [Fin.reduceFinMk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        change (1 - lam) * (Ψ_inv e.1) 2 + lam * (Ψ_inv e.2) 2 =
          (BraidClosure.mkR3 (spbEdgePt2D Ψ_inv e s).1 (spbEdgePt2D Ψ_inv e s).2 s) 2
        rw [hMkR3_2]
        dsimp [lam, spbEdgeLam]
        field_simp [hden_ne]; ring
    obtain ⟨hInBox, hPsiInv⟩ := hBox78_inv _ (hSub_box hP3_τ)
    have hAbs1 : |(spbEdgePt2D Ψ_inv e s).1| ≤ c₁ := by
      have h0 := hInBox.1
      rwa [hInv_mk, hMkR3_0] at h0
    have hAbs2 : |(spbEdgePt2D Ψ_inv e s).2| < 1 := by
      have h1 := hInBox.2.1
      rwa [hInv_mk, hMkR3_1] at h1
    have hInRect : spbEdgePt2D Ψ_inv e s ∈ Rect2D :=
      ⟨abs_le.mp hAbs1, abs_le.mp (le_of_lt hAbs2)⟩
    have hPhiEq : φ_s s (spbEdgePt2D Ψ_inv e s) = spbEdgePt3D Ψ_inv e s := by
      dsimp [φ_s]; rw [← hInv_mk]; exact hPsiInv
    refine ⟨hlam0, hlam1, hP3_seg, hP3_τ, hInv_mk, hAbs1, hAbs2, hInRect, hPhiEq,
      ⟨spbEdgePt2D Ψ_inv e s, hInRect, hPhiEq⟩, ?_⟩
    rintro z ⟨a, b, ha, hb, hab, rfl⟩ hz_s
    have hz_τ : a • e.1 + b • e.2 ∈ annTriSet τ :=
      (convex_convexHull ℝ _).segment_subset he1_τ he2_τ ⟨a, b, ha, hb, hab, rfl⟩
    have hz_inv : Ψ_inv (a • e.1 + b • e.2) = a • Ψ_inv e.1 + b • Ψ_inv e.2 := by
      rw [hB hz_τ, hAff2 B e.1 e.2 a b hab, ← hB he1_τ, ← hB he2_τ]
    have hb_eq : b = lam := by
      have hz2 : a * (Ψ_inv e.1) 2 + b * (Ψ_inv e.2) 2 = s := by
        have h := congrArg (fun v : R3 => v 2) hz_inv
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h
        linarith [hz_s, h]
      have hlin : b * ((Ψ_inv e.2) 2 - (Ψ_inv e.1) 2) = s - (Ψ_inv e.1) 2 := by
        rw [show a = 1 - b by linarith] at hz2; linear_combination hz2
      dsimp [lam, spbEdgeLam]
      exact (eq_div_iff hden_ne).mpr hlin
    have ha_eq : a = 1 - lam := by linarith
    change a • e.1 + b • e.2 = (1 - lam) • e.1 + lam • e.2
    rw [ha_eq, hb_eq]

  have hConvLt : ∀ {a b x y m : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → x < m → y < m →
      a * x + b * y < m := by
    intro a b x y m ha hb hab hx hy
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · have h1 := mul_lt_mul_of_pos_left hx ha_pos
      have h2 := mul_le_mul_of_nonneg_left (le_of_lt hy) hb
      have hsum : a * m + b * m = m := by linear_combination m * hab
      linarith

  have hConvGt : ∀ {a b x y m : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → m < x → m < y →
      m < a * x + b * y := by
    intro a b x y m ha hb hab hx hy
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · have h1 := mul_lt_mul_of_pos_left hx ha_pos
      have h2 := mul_le_mul_of_nonneg_left (le_of_lt hy) hb
      have hsum : a * m + b * m = m := by linear_combination m * hab
      linarith

  have hSegStraddle : ∀ (τ : AnnTri3) (B : R3 →ᵃ[ℝ] R3),
      τ ∈ K₀ →
      Set.EqOn Ψ_inv B (annTriSet τ) →
      ∀ s ∈ Set.Icc t_lo t_hi, ∀ u w : R3,
        ({u, w} : Set R3) ⊆ spbTriVertSet τ →
        ∀ z ∈ segment ℝ u w, (Ψ_inv z) 2 = s →
        ((Ψ_inv u) 2 < t_lo ∧ t_hi < (Ψ_inv w) 2) ∨
        ((Ψ_inv w) 2 < t_lo ∧ t_hi < (Ψ_inv u) 2) := by
    rintro τ B hτ hB s ⟨hs_lo, hs_hi⟩ u w huw z ⟨a, b, ha, hb, hab, rfl⟩ hz_s
    have hu_V : u ∈ spbTriVertSet τ := huw (by simp)
    have hw_V : w ∈ spbTriVertSet τ := huw (by simp)
    have hu_τ : u ∈ annTriSet τ := subset_convexHull ℝ _ hu_V
    have hw_τ : w ∈ annTriSet τ := subset_convexHull ℝ _ hw_V
    have hz_τ : a • u + b • w ∈ annTriSet τ :=
      (convex_convexHull ℝ _).segment_subset hu_τ hw_τ ⟨a, b, ha, hb, hab, rfl⟩
    have hz2 : a * (Ψ_inv u) 2 + b * (Ψ_inv w) 2 = s := by
      have h : Ψ_inv (a • u + b • w) = a • Ψ_inv u + b • Ψ_inv w := by
        rw [hB hz_τ, hAff2 B u w a b hab, ← hB hu_τ, ← hB hw_τ]
      have h2 := congrArg (fun v : R3 => v 2) h
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h2
      linarith [hz_s, h2]
    rcases hVertGap τ hτ u hu_V with hu_lo | hu_hi <;>
      rcases hVertGap τ hτ w hw_V with hw_lo | hw_hi
    · exfalso
      linarith [hConvLt ha hb hab hu_lo hw_lo]
    · exact Or.inl ⟨hu_lo, hw_hi⟩
    · exact Or.inr ⟨hw_lo, hu_hi⟩
    · exfalso
      linarith [hConvGt ha hb hab hu_hi hw_hi]

  have hTriStraddle : ∀ τ ∈ K₀, ∀ s ∈ Set.Icc t_lo t_hi,
      (annTriSet τ ∩ Δ_at s).Nonempty →
      (∃ v_lo ∈ spbTriVertSet τ, (Ψ_inv v_lo) 2 < t_lo) ∧
      (∃ v_hi ∈ spbTriVertSet τ, t_hi < (Ψ_inv v_hi) 2) ∧
      ∀ s' ∈ Set.Icc t_lo t_hi, (annTriSet τ ∩ Δ_at s').Nonempty := by
    intro τ hτ s hs hne_s
    have hne_W34 : (annTriSet τ ∩ W_34).Nonempty :=
      hne_s.mono (Set.inter_subset_inter_right _ (hDelta_sub_W34 s hs))
    obtain ⟨hSub_box, ⟨B, hB⟩, _⟩ := hLocal τ hτ hne_W34
    rcases hne_s with ⟨y, hy_τ, hy_Δ⟩
    have hy_B2 : (B y) 2 = s := by
      rw [← hB hy_τ]
      exact hDelta_z s hs y hy_Δ
    have hExLo : ∃ v_lo ∈ spbTriVertSet τ, (Ψ_inv v_lo) 2 < t_lo := by
      by_contra! hAllGe
      have hH_conv : Convex ℝ {x : R3 | t_hi < (B x) 2} := by
        intro x₁ hx₁ x₂ hx₂ a b ha hb hab
        change t_hi < (B x₁) 2 at hx₁
        change t_hi < (B x₂) 2 at hx₂
        change t_hi < (B (a • x₁ + b • x₂)) 2
        rw [hAff2 B x₁ x₂ a b hab]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        exact hConvGt ha hb hab hx₁ hx₂
      have hV_sub : spbTriVertSet τ ⊆ {x : R3 | t_hi < (B x) 2} := by
        intro v hv
        change t_hi < (B v) 2
        rw [← hB (subset_convexHull ℝ _ hv)]
        exact (hVertGap τ hτ v hv).resolve_left (not_lt.mpr (hAllGe v hv))
      have hy_gt : t_hi < (B y) 2 := convexHull_min hV_sub hH_conv hy_τ
      linarith [hs.2, hy_B2, hy_gt]
    have hExHi : ∃ v_hi ∈ spbTriVertSet τ, t_hi < (Ψ_inv v_hi) 2 := by
      by_contra! hAllLe
      have hH_conv : Convex ℝ {x : R3 | (B x) 2 < t_lo} := by
        intro x₁ hx₁ x₂ hx₂ a b ha hb hab
        change (B x₁) 2 < t_lo at hx₁
        change (B x₂) 2 < t_lo at hx₂
        change (B (a • x₁ + b • x₂)) 2 < t_lo
        rw [hAff2 B x₁ x₂ a b hab]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        exact hConvLt ha hb hab hx₁ hx₂
      have hV_sub : spbTriVertSet τ ⊆ {x : R3 | (B x) 2 < t_lo} := by
        intro v hv
        change (B v) 2 < t_lo
        rw [← hB (subset_convexHull ℝ _ hv)]
        exact (hVertGap τ hτ v hv).resolve_right (not_lt.mpr (hAllLe v hv))
      have hy_lt : (B y) 2 < t_lo := convexHull_min hV_sub hH_conv hy_τ
      linarith [hs.1, hy_B2, hy_lt]
    refine ⟨hExLo, hExHi, ?_⟩
    intro s' hs'
    rcases hExLo with ⟨v_lo, hv_lo, hlo⟩
    rcases hExHi with ⟨v_hi, hv_hi, hhi⟩
    have hsub_pair : ({v_lo, v_hi} : Set R3) ⊆ spbTriVertSet τ := by
      intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl <;> assumption
    obtain ⟨_, _, _, hP3_τ, _, _, _, _, _, hP3_Δ, _⟩ :=
      hEdgePtProps τ B hSub_box hB s' hs' (v_lo, v_hi) hsub_pair hlo hhi
    exact ⟨spbEdgePt3D Ψ_inv (v_lo, v_hi) s', hP3_τ, hP3_Δ⟩

  have hTriSliceSeg : ∀ (τ : AnnTri3) (B : R3 →ᵃ[ℝ] R3) (e₁ e₂ : R3 × R3),
      annTriSet τ ⊆ Ψ '' Box_78 →
      Set.EqOn Ψ_inv B (annTriSet τ) →
      spb_ssa_IsTriOrientPair τ e₁ e₂ →
      (Ψ_inv e₁.1) 2 < t_lo → t_hi < (Ψ_inv e₁.2) 2 →
      (Ψ_inv e₂.1) 2 < t_lo → t_hi < (Ψ_inv e₂.2) 2 →
      ∀ s ∈ Set.Icc t_lo t_hi,
        annTriSet τ ∩ Δ_at s =
          φ_s s '' segment ℝ (spbEdgePt2D Ψ_inv e₁ s) (spbEdgePt2D Ψ_inv e₂ s) := by
    intro τ B e₁ e₂ hSub_box hB hOriPair he1_lo he1_hi he2_lo he2_hi s hs
    have he1_sub : ({e₁.1, e₁.2} : Set R3) ⊆ spbTriVertSet τ := by
      rcases hOriPair with ⟨heq, rfl | rfl | rfl⟩ | ⟨heq, rfl | rfl | rfl⟩ <;>
        · intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl <;> simp [spbTriVertSet]
    have he2_sub : ({e₂.1, e₂.2} : Set R3) ⊆ spbTriVertSet τ := by
      rcases hOriPair with ⟨heq, rfl | rfl | rfl⟩ | ⟨heq, rfl | rfl | rfl⟩ <;>
        · intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl <;> simp [spbTriVertSet, heq.symm]
    obtain ⟨hlam1_0, hlam1_1, _, hP1_τ, hInv1, _, _, hq1_rect, _, _, _⟩ :=
      hEdgePtProps τ B hSub_box hB s hs e₁ he1_sub he1_lo he1_hi
    obtain ⟨hlam2_0, hlam2_1, _, hP2_τ, hInv2, _, _, hq2_rect, _, _, _⟩ :=
      hEdgePtProps τ B hSub_box hB s hs e₂ he2_sub he2_lo he2_hi
    let q₁ := spbEdgePt2D Ψ_inv e₁ s
    let q₂ := spbEdgePt2D Ψ_inv e₂ s
    let P₁ := spbEdgePt3D Ψ_inv e₁ s
    let P₂ := spbEdgePt3D Ψ_inv e₂ s
    have hBridge : ∀ θ₁ θ₂ : ℝ, 0 ≤ θ₁ → 0 ≤ θ₂ → θ₁ + θ₂ = 1 →
        θ₁ • P₁ + θ₂ • P₂ ∈ annTriSet τ ∧
        θ₁ • q₁ + θ₂ • q₂ ∈ Rect2D ∧
        φ_s s (θ₁ • q₁ + θ₂ • q₂) = θ₁ • P₁ + θ₂ • P₂ := by
      intro θ₁ θ₂ hθ₁ hθ₂ hθ12
      have hPθ_τ : θ₁ • P₁ + θ₂ • P₂ ∈ annTriSet τ :=
        (convex_convexHull ℝ _) hP1_τ hP2_τ hθ₁ hθ₂ hθ12
      have hqθ_rect : θ₁ • q₁ + θ₂ • q₂ ∈ Rect2D :=
        hConv_Rect2D hq1_rect hq2_rect hθ₁ hθ₂ hθ12
      have hInv_Pθ : Ψ_inv (θ₁ • P₁ + θ₂ • P₂) =
          BraidClosure.mkR3 (θ₁ • q₁ + θ₂ • q₂).1 (θ₁ • q₁ + θ₂ • q₂).2 s := by
        have hLin : Ψ_inv (θ₁ • P₁ + θ₂ • P₂) = θ₁ • Ψ_inv P₁ + θ₂ • Ψ_inv P₂ := by
          rw [hB hPθ_τ, hAff2 B P₁ P₂ θ₁ θ₂ hθ12, ← hB hP1_τ, ← hB hP2_τ]
        rw [hLin, hInv1, hInv2]
        ext i; fin_cases i
        · simp [BraidClosure.mkR3, q₁, q₂]
        · simp [BraidClosure.mkR3, q₁, q₂]
        · simp only [Fin.reduceFinMk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          change θ₁ * (BraidClosure.mkR3 q₁.1 q₁.2 s) 2 + θ₂ * (BraidClosure.mkR3 q₂.1 q₂.2 s) 2 =
            (BraidClosure.mkR3 (θ₁ • q₁ + θ₂ • q₂).1 (θ₁ • q₁ + θ₂ • q₂).2 s) 2
          rw [hMkR3_2, hMkR3_2, hMkR3_2]
          linear_combination s * hθ12
      obtain ⟨_, hPsiInv_θ⟩ := hBox78_inv _ (hSub_box hPθ_τ)
      have hPhi_eq : φ_s s (θ₁ • q₁ + θ₂ • q₂) = θ₁ • P₁ + θ₂ • P₂ := by
        change Ψ (BraidClosure.mkR3 (θ₁ • q₁ + θ₂ • q₂).1 (θ₁ • q₁ + θ₂ • q₂).2 s) = _
        rw [← hInv_Pθ]; exact hPsiInv_θ
      exact ⟨hPθ_τ, hqθ_rect, hPhi_eq⟩
    refine Set.Subset.antisymm ?_ ?_
    · rintro y ⟨hy_τ, hy_Δ⟩
      have hy_s : (Ψ_inv y) 2 = s := hDelta_z s hs y hy_Δ
      rcases hOriPair with ⟨heq1, hrot⟩ | ⟨heq2, hrot⟩
      · let v₀ := e₁.1; let v₁ := e₁.2; let v₂ := e₂.2
        have he₁_eq : e₁ = (v₀, v₁) := Prod.ext rfl rfl
        have he₂_eq : e₂ = (v₀, v₂) := Prod.ext heq1.symm rfl
        have hHullEq : annTriSet τ = convexHull ℝ ({v₀, v₁, v₂} : Set R3) := by
          unfold annTriSet
          congr 1
          rcases hrot with rfl | rfl | rfl <;>
            · ext z; simp [v₀, v₁, v₂]; try tauto
        obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hα_sum, rfl⟩ := hTriHull3 v₀ v₁ v₂ y (hHullEq ▸ hy_τ)
        have hv₀_τ : v₀ ∈ annTriSet τ := hHullEq.symm ▸ subset_convexHull ℝ _ (by simp)
        have hv₁_τ : v₁ ∈ annTriSet τ := hHullEq.symm ▸ subset_convexHull ℝ _ (by simp)
        have hv₂_τ : v₂ ∈ annTriSet τ := hHullEq.symm ▸ subset_convexHull ℝ _ (by simp)
        have hz_bary : α₀ * (Ψ_inv v₀) 2 + α₁ * (Ψ_inv v₁) 2 + α₂ * (Ψ_inv v₂) 2 = s := by
          have h : Ψ_inv (α₀ • v₀ + α₁ • v₁ + α₂ • v₂) =
              α₀ • Ψ_inv v₀ + α₁ • Ψ_inv v₁ + α₂ • Ψ_inv v₂ := by
            rw [hB hy_τ, hAff3 B v₀ v₁ v₂ α₀ α₁ α₂ hα₁ hα₂ hα_sum,
              ← hB hv₀_τ, ← hB hv₁_τ, ← hB hv₂_τ]
          have h2 := congrArg (fun x : R3 => x 2) h
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h2
          linarith [hy_s, h2]
        let lam₁ := spbEdgeLam Ψ_inv e₁ s
        let lam₂ := spbEdgeLam Ψ_inv e₂ s
        have hlam1_ne : lam₁ ≠ 0 := ne_of_gt hlam1_0
        have hlam2_ne : lam₂ ≠ 0 := ne_of_gt hlam2_0
        have hd1_pos : 0 < (Ψ_inv v₁) 2 - (Ψ_inv v₀) 2 := by dsimp [v₀, v₁]; linarith [hs.1, hs.2]
        have hd2_pos : 0 < (Ψ_inv v₂) 2 - (Ψ_inv v₀) 2 := by
          dsimp [v₀, v₂]; rw [heq1]; linarith [hs.1, hs.2]
        have hs0_pos : 0 < s - (Ψ_inv v₀) 2 := by dsimp [v₀]; linarith [hs.1]
        let θ₁ : ℝ := α₁ / lam₁
        let θ₂ : ℝ := α₂ / lam₂
        have hθ₁ : 0 ≤ θ₁ := div_nonneg hα₁ (le_of_lt hlam1_0)
        have hθ₂ : 0 ≤ θ₂ := div_nonneg hα₂ (le_of_lt hlam2_0)
        have hθ_sum : θ₁ + θ₂ = 1 := by
          have hrel : α₁ * ((Ψ_inv v₁) 2 - (Ψ_inv v₀) 2) + α₂ * ((Ψ_inv v₂) 2 - (Ψ_inv v₀) 2) =
              s - (Ψ_inv v₀) 2 := by
            rw [show α₀ = 1 - α₁ - α₂ by linarith] at hz_bary; linear_combination hz_bary
          have hlam1_val : lam₁ = (s - (Ψ_inv v₀) 2) / ((Ψ_inv v₁) 2 - (Ψ_inv v₀) 2) := rfl
          have hlam2_val : lam₂ = (s - (Ψ_inv v₀) 2) / ((Ψ_inv v₂) 2 - (Ψ_inv v₀) 2) := by
            dsimp [lam₂, spbEdgeLam, v₀, v₂]; rw [heq1]
          have hs0_ne : s - (Ψ_inv v₀) 2 ≠ 0 := ne_of_gt hs0_pos
          have hθ1_eq : θ₁ = α₁ * ((Ψ_inv v₁) 2 - (Ψ_inv v₀) 2) / (s - (Ψ_inv v₀) 2) := by
            dsimp [θ₁]; rw [hlam1_val, div_div_eq_mul_div]
          have hθ2_eq : θ₂ = α₂ * ((Ψ_inv v₂) 2 - (Ψ_inv v₀) 2) / (s - (Ψ_inv v₀) 2) := by
            dsimp [θ₂]; rw [hlam2_val, div_div_eq_mul_div]
          rw [hθ1_eq, hθ2_eq, ← add_div, hrel, div_self hs0_ne]
        have hP_comb : θ₁ • P₁ + θ₂ • P₂ = α₀ • v₀ + α₁ • v₁ + α₂ • v₂ := by
          have hP1_def : P₁ = (1 - lam₁) • v₀ + lam₁ • v₁ := rfl
          have hP2_def : P₂ = (1 - lam₂) • v₀ + lam₂ • v₂ := by
            dsimp [P₂, spbEdgePt3D, lam₂]; rw [he₂_eq]
          rw [hP1_def, hP2_def]
          have hm1 : θ₁ * lam₁ = α₁ := div_mul_cancel₀ α₁ hlam1_ne
          have hm2 : θ₂ * lam₂ = α₂ := div_mul_cancel₀ α₂ hlam2_ne
          have hm0 : θ₁ * (1 - lam₁) + θ₂ * (1 - lam₂) = α₀ := by
            linear_combination hθ_sum - hm1 - hm2 - hα_sum
          ext i
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          calc θ₁ * ((1 - lam₁) * v₀ i + lam₁ * v₁ i) + θ₂ * ((1 - lam₂) * v₀ i + lam₂ * v₂ i)
              = (θ₁ * (1 - lam₁) + θ₂ * (1 - lam₂)) * v₀ i +
                (θ₁ * lam₁) * v₁ i + (θ₂ * lam₂) * v₂ i := by ring
            _ = α₀ * v₀ i + α₁ * v₁ i + α₂ * v₂ i := by rw [hm0, hm1, hm2]
        refine ⟨θ₁ • q₁ + θ₂ • q₂, ⟨θ₁, θ₂, hθ₁, hθ₂, hθ_sum, rfl⟩, ?_⟩
        rw [(hBridge θ₁ θ₂ hθ₁ hθ₂ hθ_sum).2.2, hP_comb]
      · let v₀ := e₁.2; let v₁ := e₁.1; let v₂ := e₂.1
        have he₁_eq : e₁ = (v₁, v₀) := Prod.ext rfl rfl
        have he₂_eq : e₂ = (v₂, v₀) := Prod.ext rfl heq2.symm
        have hHullEq : annTriSet τ = convexHull ℝ ({v₀, v₁, v₂} : Set R3) := by
          unfold annTriSet
          congr 1
          rcases hrot with rfl | rfl | rfl <;>
            · ext z; simp [v₀, v₁, v₂]; try tauto
        obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hα_sum, rfl⟩ := hTriHull3 v₀ v₁ v₂ y (hHullEq ▸ hy_τ)
        have hv₀_τ : v₀ ∈ annTriSet τ := hHullEq.symm ▸ subset_convexHull ℝ _ (by simp)
        have hv₁_τ : v₁ ∈ annTriSet τ := hHullEq.symm ▸ subset_convexHull ℝ _ (by simp)
        have hv₂_τ : v₂ ∈ annTriSet τ := hHullEq.symm ▸ subset_convexHull ℝ _ (by simp)
        have hz_bary : α₀ * (Ψ_inv v₀) 2 + α₁ * (Ψ_inv v₁) 2 + α₂ * (Ψ_inv v₂) 2 = s := by
          have h : Ψ_inv (α₀ • v₀ + α₁ • v₁ + α₂ • v₂) =
              α₀ • Ψ_inv v₀ + α₁ • Ψ_inv v₁ + α₂ • Ψ_inv v₂ := by
            rw [hB hy_τ, hAff3 B v₀ v₁ v₂ α₀ α₁ α₂ hα₁ hα₂ hα_sum,
              ← hB hv₀_τ, ← hB hv₁_τ, ← hB hv₂_τ]
          have h2 := congrArg (fun x : R3 => x 2) h
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h2
          linarith [hy_s, h2]
        let lam₁ := spbEdgeLam Ψ_inv e₁ s
        let lam₂ := spbEdgeLam Ψ_inv e₂ s
        have h1lam1_pos : 0 < 1 - lam₁ := by linarith
        have h1lam2_pos : 0 < 1 - lam₂ := by linarith
        have h1lam1_ne : 1 - lam₁ ≠ 0 := ne_of_gt h1lam1_pos
        have h1lam2_ne : 1 - lam₂ ≠ 0 := ne_of_gt h1lam2_pos
        have hd1_pos : 0 < (Ψ_inv v₀) 2 - (Ψ_inv v₁) 2 := by dsimp [v₀, v₁]; linarith [hs.1, hs.2]
        have hd2_pos : 0 < (Ψ_inv v₀) 2 - (Ψ_inv v₂) 2 := by
          dsimp [v₀, v₂]; linarith [hs.1, hs.2]
        have h0s_pos : 0 < (Ψ_inv v₀) 2 - s := by dsimp [v₀]; linarith [hs.2]
        let θ₁ : ℝ := α₁ / (1 - lam₁)
        let θ₂ : ℝ := α₂ / (1 - lam₂)
        have hθ₁ : 0 ≤ θ₁ := div_nonneg hα₁ (le_of_lt h1lam1_pos)
        have hθ₂ : 0 ≤ θ₂ := div_nonneg hα₂ (le_of_lt h1lam2_pos)
        have hθ_sum : θ₁ + θ₂ = 1 := by
          have hrel : α₁ * ((Ψ_inv v₀) 2 - (Ψ_inv v₁) 2) + α₂ * ((Ψ_inv v₀) 2 - (Ψ_inv v₂) 2) =
              (Ψ_inv v₀) 2 - s := by
            rw [show α₀ = 1 - α₁ - α₂ by linarith] at hz_bary; linear_combination -hz_bary
          have hd1_ne : (Ψ_inv v₀) 2 - (Ψ_inv v₁) 2 ≠ 0 := ne_of_gt hd1_pos
          have hd2_ne : (Ψ_inv v₀) 2 - (Ψ_inv v₂) 2 ≠ 0 := ne_of_gt hd2_pos
          have h1lam1_val : 1 - lam₁ = ((Ψ_inv v₀) 2 - s) / ((Ψ_inv v₀) 2 - (Ψ_inv v₁) 2) := by
            apply (eq_div_iff hd1_ne).mpr
            dsimp [lam₁, spbEdgeLam, v₀, v₁]
            rw [sub_mul, one_mul, div_mul_cancel₀ _ hd1_ne]
            ring
          have h1lam2_val : 1 - lam₂ = ((Ψ_inv v₀) 2 - s) / ((Ψ_inv v₀) 2 - (Ψ_inv v₂) 2) := by
            apply (eq_div_iff hd2_ne).mpr
            dsimp [lam₂, spbEdgeLam, v₀, v₂]
            rw [← heq2, sub_mul, one_mul, div_mul_cancel₀ _ hd2_ne]
            ring
          have h0s_ne : (Ψ_inv v₀) 2 - s ≠ 0 := ne_of_gt h0s_pos
          have hθ1_eq : θ₁ = α₁ * ((Ψ_inv v₀) 2 - (Ψ_inv v₁) 2) / ((Ψ_inv v₀) 2 - s) := by
            dsimp [θ₁]; rw [h1lam1_val, div_div_eq_mul_div]
          have hθ2_eq : θ₂ = α₂ * ((Ψ_inv v₀) 2 - (Ψ_inv v₂) 2) / ((Ψ_inv v₀) 2 - s) := by
            dsimp [θ₂]; rw [h1lam2_val, div_div_eq_mul_div]
          rw [hθ1_eq, hθ2_eq, ← add_div, hrel, div_self h0s_ne]
        have hP_comb : θ₁ • P₁ + θ₂ • P₂ = α₀ • v₀ + α₁ • v₁ + α₂ • v₂ := by
          have hP1_def : P₁ = (1 - lam₁) • v₁ + lam₁ • v₀ := rfl
          have hP2_def : P₂ = (1 - lam₂) • v₂ + lam₂ • v₀ := by
            dsimp [P₂, spbEdgePt3D, lam₂]; rw [he₂_eq]
          rw [hP1_def, hP2_def]
          have hm1 : θ₁ * (1 - lam₁) = α₁ := div_mul_cancel₀ α₁ h1lam1_ne
          have hm2 : θ₂ * (1 - lam₂) = α₂ := div_mul_cancel₀ α₂ h1lam2_ne
          have hm0 : θ₁ * lam₁ + θ₂ * lam₂ = α₀ := by
            linear_combination hθ_sum - hm1 - hm2 - hα_sum
          ext i
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          calc θ₁ * ((1 - lam₁) * v₁ i + lam₁ * v₀ i) + θ₂ * ((1 - lam₂) * v₂ i + lam₂ * v₀ i)
              = (θ₁ * lam₁ + θ₂ * lam₂) * v₀ i +
                (θ₁ * (1 - lam₁)) * v₁ i + (θ₂ * (1 - lam₂)) * v₂ i := by ring
            _ = α₀ * v₀ i + α₁ * v₁ i + α₂ * v₂ i := by rw [hm0, hm1, hm2]
        refine ⟨θ₁ • q₁ + θ₂ • q₂, ⟨θ₁, θ₂, hθ₁, hθ₂, hθ_sum, rfl⟩, ?_⟩
        rw [(hBridge θ₁ θ₂ hθ₁ hθ₂ hθ_sum).2.2, hP_comb]
    · rintro _ ⟨q, ⟨θ₁, θ₂, hθ₁, hθ₂, hθ_sum, rfl⟩, rfl⟩
      obtain ⟨hPθ_τ, hqθ_rect, hPhi_eq⟩ := hBridge θ₁ θ₂ hθ₁ hθ₂ hθ_sum
      exact ⟨hPhi_eq ▸ hPθ_τ, ⟨θ₁ • q₁ + θ₂ • q₂, hqθ_rect, rfl⟩⟩

  
  
  
  let T_cross : List AnnTri3 := K₀.filter fun τ =>
    @decide (annTriSet τ ∩ Δ_at t_cut).Nonempty (Classical.propDecidable _)

  have hT_nd : T_cross.Nodup := hK_nd.filter _

  have hT_iff_tcut : ∀ τ : AnnTri3, τ ∈ T_cross ↔ τ ∈ K₀ ∧ (annTriSet τ ∩ Δ_at t_cut).Nonempty := by
    intro τ
    dsimp [T_cross]
    rw [List.mem_filter]
    simp

  have hClause3 : ∀ τ ∈ T_cross,
      τ ∈ K₀ ∧
      (annTriSet τ ∩ Δ_at t_cut).Nonempty ∧
      (annTriSet τ ∩ W_34).Nonempty ∧
      (∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn Ψ_inv B (annTriSet τ)) := by
    intro τ hτ
    obtain ⟨hτ_K0, hne_tcut⟩ := (hT_iff_tcut τ).mp hτ
    have hne_W34 : (annTriSet τ ∩ W_34).Nonempty :=
      hne_tcut.mono (Set.inter_subset_inter_right _ (hDelta_sub_W34 t_cut ht_cut_mem))
    obtain ⟨_, hB, _⟩ := hLocal τ hτ_K0 hne_W34
    exact ⟨hτ_K0, hne_tcut, hne_W34, hB⟩

  have hClause4 : ∀ s ∈ Set.Icc t_lo t_hi, ∀ τ ∈ K₀,
      (annTriSet τ ∩ Δ_at s).Nonempty ↔ τ ∈ T_cross := by
    intro s hs τ hτ_K0
    rw [hT_iff_tcut]
    constructor
    · intro hne_s
      exact ⟨hτ_K0, (hTriStraddle τ hτ_K0 s hs hne_s).2.2 t_cut ht_cut_mem⟩
    · rintro ⟨_, hne_tcut⟩
      exact (hTriStraddle τ hτ_K0 t_cut ht_cut_mem hne_tcut).2.2 s hs

  have hExOrient : ∀ τ ∈ T_cross, ∃ p : (R3 × R3) × (R3 × R3), TriOrientSpec τ p := by
    intro τ hτ
    obtain ⟨hτ_K0, hne_tcut⟩ := (hT_iff_tcut τ).mp hτ
    obtain ⟨hExLo, hExHi, _⟩ := hTriStraddle τ hτ_K0 t_cut ht_cut_mem hne_tcut
    exact hSingleTriOrient τ hτ_K0 hExLo hExHi

  let pair_of : AnnTri3 → (R3 × R3) × (R3 × R3) := fun τ =>
    if h : τ ∈ T_cross then Classical.choose (hExOrient τ h) else ((0, 0), (0, 0))
  let e_in : AnnTri3 → R3 × R3 := fun τ => (pair_of τ).1
  let e_out : AnnTri3 → R3 × R3 := fun τ => (pair_of τ).2

  have hPairSpec : ∀ τ ∈ T_cross, TriOrientSpec τ (e_in τ, e_out τ) := by
    intro τ hτ
    have hEq : (e_in τ, e_out τ) = Classical.choose (hExOrient τ hτ) := by
      simp [e_in, e_out, pair_of, hτ]
    rw [hEq]
    exact Classical.choose_spec (hExOrient τ hτ)

  let E_up : List (R3 × R3) :=
    @List.dedup (R3 × R3) (Classical.decEq (R3 × R3)) (T_cross.flatMap fun τ => [e_in τ, e_out τ])

  have hE_nd : E_up.Nodup := @List.nodup_dedup (R3 × R3) (Classical.decEq (R3 × R3)) _

  have hE_iff : ∀ e : R3 × R3, e ∈ E_up ↔ ∃ τ ∈ T_cross, e_in τ = e ∨ e_out τ = e := by
    intro e
    dsimp [E_up]
    rw [@List.mem_dedup (R3 × R3) (Classical.decEq (R3 × R3)), List.mem_flatMap]
    constructor
    · rintro ⟨τ, hτ, he⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with h | h
      · exact ⟨τ, hτ, Or.inl h.symm⟩
      · exact ⟨τ, hτ, Or.inr h.symm⟩
    · rintro ⟨τ, hτ, h | h⟩
      · exact ⟨τ, hτ, by simp [h]⟩
      · exact ⟨τ, hτ, by simp [h]⟩

  have hClause5 : ∀ τ ∈ T_cross,
      e_in τ ∈ E_up ∧ e_out τ ∈ E_up ∧ e_in τ ≠ e_out τ ∧
      spb_ssa_IsTriOrientPair τ (e_in τ) (e_out τ) := by
    intro τ hτ
    obtain ⟨hne_eo, hOriP, _⟩ := hPairSpec τ hτ
    exact ⟨(hE_iff _).mpr ⟨τ, hτ, Or.inl rfl⟩,
      (hE_iff _).mpr ⟨τ, hτ, Or.inr rfl⟩, hne_eo, hOriP⟩

  have hClause6 : ∀ τ₁ ∈ T_cross, ∀ τ₂ ∈ T_cross,
      ({e_in τ₁, e_out τ₁} : Set (R3 × R3)) = {e_in τ₂, e_out τ₂} → τ₁ = τ₂ := by
    intro τ₁ hτ₁ τ₂ hτ₂ hSetEq
    have hFourEq : ∀ p₁ p₂ : R3 × R3,
        ({p₁.1, p₁.2, p₂.1, p₂.2} : Set R3) =
          {v : R3 | ∃ e ∈ ({p₁, p₂} : Set (R3 × R3)), v = e.1 ∨ v = e.2} := by
      intro p₁ p₂; ext v
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      change (v = p₁.1 ∨ v = p₁.2 ∨ v = p₂.1 ∨ v = p₂.2) ↔
        ∃ e, (e = p₁ ∨ e = p₂) ∧ (v = e.1 ∨ v = e.2)
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨p₁, Or.inl rfl, Or.inl rfl⟩
        · exact ⟨p₁, Or.inl rfl, Or.inr rfl⟩
        · exact ⟨p₂, Or.inr rfl, Or.inl rfl⟩
        · exact ⟨p₂, Or.inr rfl, Or.inr rfl⟩
      · rintro ⟨e, rfl | rfl, rfl | rfl⟩ <;> simp
    have hV₁ := (hPairSpec τ₁ hτ₁).2.2.1
    have hV₂ := (hPairSpec τ₂ hτ₂).2.2.1
    have hEqV : spbTriVertSet τ₁ = spbTriVertSet τ₂ := by
      rw [← hV₁, ← hV₂, hFourEq, hFourEq, hSetEq]
    exact hVertSetInj τ₁ (hClause3 τ₁ hτ₁).1 τ₂ (hClause3 τ₂ hτ₂).1 hEqV

  have hClause7 : ∀ τ₁ ∈ T_cross, ∀ τ₂ ∈ T_cross, e_in τ₁ = e_in τ₂ → τ₁ = τ₂ := by
    intro τ₁ hτ₁ τ₂ hτ₂ hEq
    have hd₁ : ((e_in τ₁).1, (e_in τ₁).2) ∈ triDir τ₁ :=
      (hPairSpec τ₁ hτ₁).2.2.2.2.2.2.2.1
    have hd₂ : ((e_in τ₁).1, (e_in τ₁).2) ∈ triDir τ₂ := by
      rw [hEq]; exact (hPairSpec τ₂ hτ₂).2.2.2.2.2.2.2.1
    exact hDirUnique τ₁ (hClause3 τ₁ hτ₁).1 τ₂ (hClause3 τ₂ hτ₂).1 _ hd₁ hd₂

  have hClause8 : ∀ τ₁ ∈ T_cross, ∀ τ₂ ∈ T_cross, e_out τ₁ = e_out τ₂ → τ₁ = τ₂ := by
    intro τ₁ hτ₁ τ₂ hτ₂ hEq
    have hd₁ : ((e_out τ₁).2, (e_out τ₁).1) ∈ triDir τ₁ :=
      (hPairSpec τ₁ hτ₁).2.2.2.2.2.2.2.2.1
    have hd₂ : ((e_out τ₁).2, (e_out τ₁).1) ∈ triDir τ₂ := by
      rw [hEq]; exact (hPairSpec τ₂ hτ₂).2.2.2.2.2.2.2.2.1
    exact hDirUnique τ₁ (hClause3 τ₁ hτ₁).1 τ₂ (hClause3 τ₂ hτ₂).1 _ hd₁ hd₂

  have hE_geom : ∀ e ∈ E_up,
      (Ψ_inv e.1) 2 < t_lo ∧ t_hi < (Ψ_inv e.2) 2 ∧
      ∀ s ∈ Set.Icc t_lo t_hi,
        0 < spbEdgeLam Ψ_inv e s ∧ spbEdgeLam Ψ_inv e s < 1 ∧
        spbEdgePt3D Ψ_inv e s ∈ segment ℝ e.1 e.2 ∧
        |(spbEdgePt2D Ψ_inv e s).1| ≤ c₁ ∧
        |(spbEdgePt2D Ψ_inv e s).2| < 1 ∧
        spbEdgePt2D Ψ_inv e s ∈ Rect2D ∧
        φ_s s (spbEdgePt2D Ψ_inv e s) = spbEdgePt3D Ψ_inv e s ∧
        spbEdgePt3D Ψ_inv e s ∈ Δ_at s := by
    intro e he
    obtain ⟨τ₀, hτ₀, h_eo⟩ := (hE_iff e).mp he
    obtain ⟨hτ₀_K0, _, hne_W34, ⟨B₀, hB₀⟩⟩ := hClause3 τ₀ hτ₀
    obtain ⟨hSub_box, _, _⟩ := hLocal τ₀ hτ₀_K0 hne_W34
    obtain ⟨_, hOriP, hV_eq, h1_lo, h1_hi, h2_lo, h2_hi, _⟩ := hPairSpec τ₀ hτ₀
    have he_sub : ({e.1, e.2} : Set R3) ⊆ spbTriVertSet τ₀ := by
      rw [← hV_eq]
      rcases h_eo with h | h <;> rw [← h] <;>
        · intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto
    have he_lo : (Ψ_inv e.1) 2 < t_lo := by rcases h_eo with h | h <;> rwa [← h]
    have he_hi : t_hi < (Ψ_inv e.2) 2 := by rcases h_eo with h | h <;> rwa [← h]
    refine ⟨he_lo, he_hi, ?_⟩
    intro s hs
    obtain ⟨hl0, hl1, hP3_seg, _, _, hAbs1, hAbs2, hInRect, hPhiEq, hP3_Δ, _⟩ :=
      hEdgePtProps τ₀ B₀ hSub_box hB₀ s hs e he_sub he_lo he_hi
    exact ⟨hl0, hl1, hP3_seg, hAbs1, hAbs2, hInRect, hPhiEq, hP3_Δ⟩

  have hClause9 : ∀ e ∈ E_up,
      (Ψ_inv e.1) 2 < t_lo ∧ t_hi < (Ψ_inv e.2) 2 ∧
      ((∃ τ ∈ T_cross, e_in τ = e) ↔ (e.1, e.2) ∈ annDirEdges K₀) ∧
      ((∃ τ ∈ T_cross, e_out τ = e) ↔ (e.2, e.1) ∈ annDirEdges K₀) ∧
      (∃ τ ∈ T_cross, e_in τ = e ∨ e_out τ = e) ∧
      (∀ t ∈ K₀, ({e.1, e.2} : Set R3) ⊆ spbTriVertSet t →
        t ∈ T_cross ∧ (e_in t = e ∨ e_out t = e)) ∧
      (((e.1, e.2) ∈ annBdryEdges K₀ ∨ (e.2, e.1) ∈ annBdryEdges K₀) →
        ∀ s ∈ Set.Icc t_lo t_hi, φ_s s (spbEdgePt2D Ψ_inv e s) ∈ annBdryCarrier K₀) := by
    intro e he
    obtain ⟨he_lo, he_hi, hGeom⟩ := hE_geom e he
    have hOwner : ∀ t ∈ K₀, ({e.1, e.2} : Set R3) ⊆ spbTriVertSet t →
        t ∈ T_cross ∧ (e_in t = e ∨ e_out t = e) := by
      intro t ht_K0 he_sub_t
      obtain ⟨_, _, hP3_seg, _, _, _, _, hP3_Δ⟩ := hGeom t_cut ht_cut_mem
      have hP3_t : spbEdgePt3D Ψ_inv e t_cut ∈ annTriSet t :=
        (convex_convexHull ℝ _).segment_subset
          (subset_convexHull ℝ _ (he_sub_t (by simp)))
          (subset_convexHull ℝ _ (he_sub_t (by simp))) hP3_seg
      have ht_cross : t ∈ T_cross :=
        (hT_iff_tcut t).mpr ⟨ht_K0, ⟨_, hP3_t, hP3_Δ⟩⟩
      have hConv := (hPairSpec t ht_cross).2.2.2.2.2.2.2.2.2 e he_sub_t he_lo he_hi
      rcases hConv.1 with rfl | rfl
      · exact ⟨ht_cross, Or.inl rfl⟩
      · exact ⟨ht_cross, Or.inr rfl⟩
    refine ⟨he_lo, he_hi, ?_, ?_, (hE_iff e).mp he, hOwner, ?_⟩
    · constructor
      · rintro ⟨τ, hτ, rfl⟩
        exact (hDirMem _).mpr ⟨τ, (hClause3 τ hτ).1, (hPairSpec τ hτ).2.2.2.2.2.2.2.1⟩
      · intro hmem
        obtain ⟨t, ht_K0, hd_t⟩ := (hDirMem _).mp hmem
        have he_sub_t : ({e.1, e.2} : Set R3) ⊆ spbTriVertSet t := by
          simp only [triDir, List.mem_cons, List.not_mem_nil, or_false] at hd_t
          rcases hd_t with h | h | h <;>
            · intro z hz
              have h1 := (Prod.mk.inj h).1; have h2 := (Prod.mk.inj h).2
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
              rcases hz with rfl | rfl <;> simp [spbTriVertSet, h1, h2]
        obtain ⟨ht_cross, _⟩ := hOwner t ht_K0 he_sub_t
        have hConv := (hPairSpec t ht_cross).2.2.2.2.2.2.2.2.2 e he_sub_t he_lo he_hi
        exact ⟨t, ht_cross, (hConv.2.1.mpr hd_t).symm⟩
    · constructor
      · rintro ⟨τ, hτ, rfl⟩
        exact (hDirMem _).mpr ⟨τ, (hClause3 τ hτ).1, (hPairSpec τ hτ).2.2.2.2.2.2.2.2.1⟩
      · intro hmem
        obtain ⟨t, ht_K0, hd_t⟩ := (hDirMem _).mp hmem
        have he_sub_t : ({e.1, e.2} : Set R3) ⊆ spbTriVertSet t := by
          simp only [triDir, List.mem_cons, List.not_mem_nil, or_false] at hd_t
          rcases hd_t with h | h | h <;>
            · intro z hz
              have h1 := (Prod.mk.inj h).1; have h2 := (Prod.mk.inj h).2
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
              rcases hz with rfl | rfl <;> simp [spbTriVertSet, h1, h2]
        obtain ⟨ht_cross, _⟩ := hOwner t ht_K0 he_sub_t
        have hConv := (hPairSpec t ht_cross).2.2.2.2.2.2.2.2.2 e he_sub_t he_lo he_hi
        exact ⟨t, ht_cross, (hConv.2.2.mpr hd_t).symm⟩
    · intro hBdry s hs
      obtain ⟨_, _, hP3_seg, _, _, _, hPhiEq, _⟩ := hGeom s hs
      rw [hPhiEq]
      rcases hBdry with hb1 | hb2
      · exact ⟨(e.1, e.2), hb1, hP3_seg⟩
      · exact ⟨(e.2, e.1), hb2, (segment_symm ℝ e.1 e.2) ▸ hP3_seg⟩

  have hClause10 : ∀ z ∈ annBdryCarrier K₀ ∩ Δ_at t_cut,
      ∃ e ∈ E_up,
        ((e.1, e.2) ∈ annBdryEdges K₀ ∨ (e.2, e.1) ∈ annBdryEdges K₀) ∧
        z = φ_s t_cut (spbEdgePt2D Ψ_inv e t_cut) := by
    rintro z ⟨⟨d, hd_bdry, hz_seg⟩, hz_Δ⟩
    have hd_dir : d ∈ annDirEdges K₀ := List.mem_of_mem_filter hd_bdry
    obtain ⟨τ, hτ_K0, hd_τ⟩ := (hDirMem d).mp hd_dir
    have hd_sub : ({d.1, d.2} : Set R3) ⊆ spbTriVertSet τ := by
      simp only [triDir, List.mem_cons, List.not_mem_nil, or_false] at hd_τ
      rcases hd_τ with h | h | h <;>
        · intro x hx
          have h1 := (Prod.mk.inj h).1; have h2 := (Prod.mk.inj h).2
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl <;> simp [spbTriVertSet, h1, h2]
    have hz_τ : z ∈ annTriSet τ :=
      (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (hd_sub (by simp)))
        (subset_convexHull ℝ _ (hd_sub (by simp))) hz_seg
    have hτ_cross : τ ∈ T_cross := (hT_iff_tcut τ).mpr ⟨hτ_K0, ⟨z, hz_τ, hz_Δ⟩⟩
    obtain ⟨_, _, hne_W34, ⟨B, hB⟩⟩ := hClause3 τ hτ_cross
    obtain ⟨hSub_box, _, _⟩ := hLocal τ hτ_K0 hne_W34
    have hz_tcut : (Ψ_inv z) 2 = t_cut := hDelta_z t_cut ht_cut_mem z hz_Δ
    rcases hSegStraddle τ B hτ_K0 hB t_cut ht_cut_mem d.1 d.2 hd_sub z hz_seg hz_tcut with
      ⟨h1_lo, h2_hi⟩ | ⟨h2_lo, h1_hi⟩
    · let e : R3 × R3 := (d.1, d.2)
      have he_conv := ((hPairSpec τ hτ_cross).2.2.2.2.2.2.2.2.2 e hd_sub h1_lo h2_hi).1
      have he_E : e ∈ E_up := by
        rw [hE_iff]
        rcases he_conv with h | h
        · exact ⟨τ, hτ_cross, Or.inl h.symm⟩
        · exact ⟨τ, hτ_cross, Or.inr h.symm⟩
      obtain ⟨_, _, _, _, _, _, _, _, hPhiEq, _, hUniq⟩ :=
        hEdgePtProps τ B hSub_box hB t_cut ht_cut_mem e hd_sub h1_lo h2_hi
      have hd_eta : (e.1, e.2) = d := Prod.ext rfl rfl
      exact ⟨e, he_E, Or.inl (hd_eta ▸ hd_bdry), (hUniq z hz_seg hz_tcut).trans hPhiEq.symm⟩
    · let e : R3 × R3 := (d.2, d.1)
      have he_sub : ({e.1, e.2} : Set R3) ⊆ spbTriVertSet τ := by
        intro x hx; apply hd_sub
        simp only [e, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto
      have hz_seg_e : z ∈ segment ℝ e.1 e.2 := (segment_symm ℝ d.1 d.2) ▸ hz_seg
      have he_conv := ((hPairSpec τ hτ_cross).2.2.2.2.2.2.2.2.2 e he_sub h2_lo h1_hi).1
      have he_E : e ∈ E_up := by
        rw [hE_iff]
        rcases he_conv with h | h
        · exact ⟨τ, hτ_cross, Or.inl h.symm⟩
        · exact ⟨τ, hτ_cross, Or.inr h.symm⟩
      obtain ⟨_, _, _, _, _, _, _, _, hPhiEq, _, hUniq⟩ :=
        hEdgePtProps τ B hSub_box hB t_cut ht_cut_mem e he_sub h2_lo h1_hi
      have hd_eta : (e.2, e.1) = d := Prod.ext rfl rfl
      exact ⟨e, he_E, Or.inr (hd_eta ▸ hd_bdry), (hUniq z hz_seg_e hz_tcut).trans hPhiEq.symm⟩

  have hClause11 : ∀ s ∈ Set.Icc t_lo t_hi,
      (∀ e ∈ E_up,
        |(spbEdgePt2D Ψ_inv e s).1| ≤ c₁ ∧
        |(spbEdgePt2D Ψ_inv e s).2| < 1 ∧
        φ_s s (spbEdgePt2D Ψ_inv e s) = spbEdgePt3D Ψ_inv e s) ∧
      (∀ e₁ ∈ E_up, ∀ e₂ ∈ E_up,
        spbEdgePt2D Ψ_inv e₁ s = spbEdgePt2D Ψ_inv e₂ s → e₁ = e₂) ∧
      (∀ τ ∈ T_cross,
        annTriSet τ ∩ Δ_at s =
          φ_s s '' segment ℝ (spbEdgePt2D Ψ_inv (e_in τ) s) (spbEdgePt2D Ψ_inv (e_out τ) s)) ∧
      (∀ τ₁ ∈ T_cross, ∀ τ₂ ∈ T_cross, τ₁ ≠ τ₂ →
        ∀ q ∈ segment ℝ (spbEdgePt2D Ψ_inv (e_in τ₁) s) (spbEdgePt2D Ψ_inv (e_out τ₁) s) ∩
              segment ℝ (spbEdgePt2D Ψ_inv (e_in τ₂) s) (spbEdgePt2D Ψ_inv (e_out τ₂) s),
          ∃ e_sh ∈ ({e_in τ₁, e_out τ₁} : Set (R3 × R3)) ∩ {e_in τ₂, e_out τ₂},
            q = spbEdgePt2D Ψ_inv e_sh s) := by
    intro s hs
    have h11_1 : ∀ e ∈ E_up,
        |(spbEdgePt2D Ψ_inv e s).1| ≤ c₁ ∧
        |(spbEdgePt2D Ψ_inv e s).2| < 1 ∧
        φ_s s (spbEdgePt2D Ψ_inv e s) = spbEdgePt3D Ψ_inv e s := by
      intro e he
      obtain ⟨_, _, hGeom⟩ := hE_geom e he
      obtain ⟨_, _, _, hAbs1, hAbs2, _, hPhiEq, _⟩ := hGeom s hs
      exact ⟨hAbs1, hAbs2, hPhiEq⟩
    have h11_2 : ∀ e₁ ∈ E_up, ∀ e₂ ∈ E_up,
        spbEdgePt2D Ψ_inv e₁ s = spbEdgePt2D Ψ_inv e₂ s → e₁ = e₂ := by
      intro e₁ he₁ e₂ he₂ hEq2D
      obtain ⟨he1_lo, he1_hi, hG1⟩ := hE_geom e₁ he₁
      obtain ⟨he2_lo, he2_hi, hG2⟩ := hE_geom e₂ he₂
      obtain ⟨hl1_0, hl1_1, _, _, _, _, hPhi1, _⟩ := hG1 s hs
      obtain ⟨_, _, hP2_seg, _, _, _, hPhi2, _⟩ := hG2 s hs
      have hEq3D : spbEdgePt3D Ψ_inv e₁ s = spbEdgePt3D Ψ_inv e₂ s := by
        rw [← hPhi1, ← hPhi2, hEq2D]
      obtain ⟨τ₁, hτ₁, h_eo₁⟩ := (hE_iff e₁).mp he₁
      obtain ⟨τ₂, hτ₂, h_eo₂⟩ := (hE_iff e₂).mp he₂
      have hV₁ := (hPairSpec τ₁ hτ₁).2.2.1
      have hV₂ := (hPairSpec τ₂ hτ₂).2.2.1
      have he1_sub : ({e₁.1, e₁.2} : Set R3) ⊆ spbTriVertSet τ₁ := by
        rw [← hV₁]
        rcases h_eo₁ with h | h <;> rw [← h] <;>
          · intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto
      have he2_sub : ({e₂.1, e₂.2} : Set R3) ⊆ spbTriVertSet τ₂ := by
        rw [← hV₂]
        rcases h_eo₂ with h | h <;> rw [← h] <;>
          · intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto
      have hp_in_seg2 : (1 - spbEdgeLam Ψ_inv e₁ s) • e₁.1 + (spbEdgeLam Ψ_inv e₁ s) • e₁.2 ∈
          segment ℝ e₂.1 e₂.2 := by
        change spbEdgePt3D Ψ_inv e₁ s ∈ segment ℝ e₂.1 e₂.2
        rw [hEq3D]; exact hP2_seg
      obtain ⟨h1_in, h2_in⟩ := hHullSupport τ₁ (hClause3 τ₁ hτ₁).1 τ₂ (hClause3 τ₂ hτ₂).1
        e₁.1 e₁.2 e₂.1 e₂.2 (spbEdgeLam Ψ_inv e₁ s)
        (he1_sub (by simp)) (he1_sub (by simp)) he2_sub hl1_0 hl1_1 hp_in_seg2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1_in h2_in
      have hf1 : e₁.1 = e₂.1 := by
        rcases h1_in with h | h
        · exact h
        · exfalso; rw [h] at he1_lo; linarith
      have hf2 : e₁.2 = e₂.2 := by
        rcases h2_in with h | h
        · exfalso; rw [h] at he1_hi; linarith
        · exact h
      exact Prod.ext hf1 hf2
    have h11_3 : ∀ τ ∈ T_cross,
        annTriSet τ ∩ Δ_at s =
          φ_s s '' segment ℝ (spbEdgePt2D Ψ_inv (e_in τ) s) (spbEdgePt2D Ψ_inv (e_out τ) s) := by
      intro τ hτ
      obtain ⟨hτ_K0, _, hne_W34, ⟨B, hB⟩⟩ := hClause3 τ hτ
      obtain ⟨hSub_box, _, _⟩ := hLocal τ hτ_K0 hne_W34
      obtain ⟨_, hOriP, _, h1_lo, h1_hi, h2_lo, h2_hi, _⟩ := hPairSpec τ hτ
      exact hTriSliceSeg τ B (e_in τ) (e_out τ) hSub_box hB hOriP h1_lo h1_hi h2_lo h2_hi s hs
    refine ⟨h11_1, h11_2, h11_3, ?_⟩
    intro τ₁ hτ₁ τ₂ hτ₂ hne q ⟨hq1, hq2⟩
    have hτ₁_K0 : τ₁ ∈ K₀ := (hClause3 τ₁ hτ₁).1
    have hτ₂_K0 : τ₂ ∈ K₀ := (hClause3 τ₂ hτ₂).1
    have hq_rect : q ∈ Rect2D := by
      have hin1 := (hE_geom (e_in τ₁) (hClause5 τ₁ hτ₁).1).2.2 s hs
      have hout1 := (hE_geom (e_out τ₁) (hClause5 τ₁ hτ₁).2.1).2.2 s hs
      exact hConv_Rect2D.segment_subset hin1.2.2.2.2.2.1 hout1.2.2.2.2.2.1 hq1
    let p : R3 := φ_s s q
    have hp_τ₁ : p ∈ annTriSet τ₁ := by
      have h : p ∈ annTriSet τ₁ ∩ Δ_at s := (h11_3 τ₁ hτ₁).symm ▸ ⟨q, hq1, rfl⟩
      exact h.1
    have hp_τ₂ : p ∈ annTriSet τ₂ := by
      have h : p ∈ annTriSet τ₂ ∩ Δ_at s := (h11_3 τ₂ hτ₂).symm ▸ ⟨q, hq2, rfl⟩
      exact h.1
    have hp_z : (Ψ_inv p) 2 = s := hDelta_z s hs p ⟨q, hq_rect, rfl⟩
    rcases hInterDich τ₁ hτ₁_K0 τ₂ hτ₂_K0 hne p ⟨hp_τ₁, hp_τ₂⟩ with
      ⟨v, ⟨hv1, _⟩, hp_eq_v⟩ | ⟨u, w, huw_ne, huw_sub, hp_seg⟩
    · exfalso
      rcases hVertGap τ₁ hτ₁_K0 v hv1 with hv_lo | hv_hi <;>
        · rw [← hp_eq_v, hp_z] at *
          linarith [hs.1, hs.2]
    · obtain ⟨_, _, hne_W34_1, ⟨B₁, hB₁⟩⟩ := hClause3 τ₁ hτ₁
      obtain ⟨hSub_box1, _, _⟩ := hLocal τ₁ hτ₁_K0 hne_W34_1
      have huw_V1 : ({u, w} : Set R3) ⊆ spbTriVertSet τ₁ := fun x hx => (huw_sub hx).1
      have huw_V2 : ({u, w} : Set R3) ⊆ spbTriVertSet τ₂ := fun x hx => (huw_sub hx).2
      rcases hSegStraddle τ₁ B₁ hτ₁_K0 hB₁ s hs u w huw_V1 p hp_seg hp_z with
        ⟨hu_lo, hw_hi⟩ | ⟨hw_lo, hu_hi⟩
      · let e_sh : R3 × R3 := (u, w)
        have hc1 := ((hPairSpec τ₁ hτ₁).2.2.2.2.2.2.2.2.2 e_sh huw_V1 hu_lo hw_hi).1
        have hc2 := ((hPairSpec τ₂ hτ₂).2.2.2.2.2.2.2.2.2 e_sh huw_V2 hu_lo hw_hi).1
        have he_sh_inter : e_sh ∈ ({e_in τ₁, e_out τ₁} : Set (R3 × R3)) ∩ {e_in τ₂, e_out τ₂} :=
          ⟨by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hc1,
           by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hc2⟩
        obtain ⟨_, _, _, _, _, _, _, hq_sh_rect, hPhi_sh, _, hUniq_sh⟩ :=
          hEdgePtProps τ₁ B₁ hSub_box1 hB₁ s hs e_sh huw_V1 hu_lo hw_hi
        have hp_eq : φ_s s q = φ_s s (spbEdgePt2D Ψ_inv e_sh s) :=
          (hUniq_sh p hp_seg hp_z).trans hPhi_sh.symm
        exact ⟨e_sh, he_sh_inter, hInj_phi s hs hq_rect hq_sh_rect hp_eq⟩
      · let e_sh : R3 × R3 := (w, u)
        have he_V1 : ({e_sh.1, e_sh.2} : Set R3) ⊆ spbTriVertSet τ₁ := by
          intro x hx; apply huw_V1
          simp only [e_sh, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto
        have he_V2 : ({e_sh.1, e_sh.2} : Set R3) ⊆ spbTriVertSet τ₂ := by
          intro x hx; apply huw_V2
          simp only [e_sh, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto
        have hp_seg_e : p ∈ segment ℝ e_sh.1 e_sh.2 := (segment_symm ℝ u w) ▸ hp_seg
        have hc1 := ((hPairSpec τ₁ hτ₁).2.2.2.2.2.2.2.2.2 e_sh he_V1 hw_lo hu_hi).1
        have hc2 := ((hPairSpec τ₂ hτ₂).2.2.2.2.2.2.2.2.2 e_sh he_V2 hw_lo hu_hi).1
        have he_sh_inter : e_sh ∈ ({e_in τ₁, e_out τ₁} : Set (R3 × R3)) ∩ {e_in τ₂, e_out τ₂} :=
          ⟨by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hc1,
           by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hc2⟩
        obtain ⟨_, _, _, _, _, _, _, hq_sh_rect, hPhi_sh, _, hUniq_sh⟩ :=
          hEdgePtProps τ₁ B₁ hSub_box1 hB₁ s hs e_sh he_V1 hw_lo hu_hi
        have hp_eq : φ_s s q = φ_s s (spbEdgePt2D Ψ_inv e_sh s) :=
          (hUniq_sh p hp_seg_e hp_z).trans hPhi_sh.symm
        exact ⟨e_sh, he_sh_inter, hInj_phi s hs hq_rect hq_sh_rect hp_eq⟩

  exact ⟨T_cross, E_up, e_in, e_out,
    hT_nd, hE_nd, hClause3, hClause4, hClause5, hClause6, hClause7, hClause8,
    hClause9, hClause10, hClause11⟩


theorem spb_ssa_dir_deg_one_two_path_and_cycles : ∀ (α β : Type) (E_up : List α) (T_cross : List β) (e_in e_out : β → α) (e_bot e_top : α),
      E_up.Nodup → T_cross.Nodup →
      e_bot ∈ E_up → e_top ∈ E_up → e_bot ≠ e_top →
      (∀ τ ∈ T_cross, e_in τ ∈ E_up ∧ e_out τ ∈ E_up ∧ e_in τ ≠ e_out τ) →
      (∀ τ₁ ∈ T_cross, ∀ τ₂ ∈ T_cross,
        ({e_in τ₁, e_out τ₁} : Set α) = {e_in τ₂, e_out τ₂} → τ₁ = τ₂) →
      (∀ τ₁ ∈ T_cross, ∀ τ₂ ∈ T_cross, e_in τ₁ = e_in τ₂ → τ₁ = τ₂) →
      (∀ τ₁ ∈ T_cross, ∀ τ₂ ∈ T_cross, e_out τ₁ = e_out τ₂ → τ₁ = τ₂) →
      (∀ e ∈ E_up, e ≠ e_bot → e ≠ e_top →
        (∃ τ ∈ T_cross, e_in τ = e) ∧ (∃ τ ∈ T_cross, e_out τ = e)) →
      (((∃ τ ∈ T_cross, e_in τ = e_bot) ∧ ¬ (∃ τ ∈ T_cross, e_out τ = e_bot)) ∨
       (¬ (∃ τ ∈ T_cross, e_in τ = e_bot) ∧ (∃ τ ∈ T_cross, e_out τ = e_bot))) →
      (((∃ τ ∈ T_cross, e_in τ = e_top) ∧ ¬ (∃ τ ∈ T_cross, e_out τ = e_top)) ∨
       (¬ (∃ τ ∈ T_cross, e_in τ = e_top) ∧ (∃ τ ∈ T_cross, e_out τ = e_top))) →
      ∃ (arc_edges : List α) (tris_arc : List β) (loops : List (List α × List β)),
        2 ≤ arc_edges.length ∧
        tris_arc.length + 1 = arc_edges.length ∧
        arc_edges.Nodup ∧
        tris_arc.Nodup ∧
        (∀ e ∈ arc_edges, e ∈ E_up) ∧
        (∀ τ ∈ tris_arc, τ ∈ T_cross) ∧
        (∀ h0 : 0 < arc_edges.length, arc_edges[0]'h0 = e_bot) ∧
        (∀ hL : arc_edges.length - 1 < arc_edges.length, arc_edges[arc_edges.length - 1]'hL = e_top) ∧
        (∀ (i : Fin tris_arc.length) (hi0 : i.val < arc_edges.length)
           (hi1 : i.val + 1 < arc_edges.length),
          ({e_in (tris_arc[i.val]'i.isLt), e_out (tris_arc[i.val]'i.isLt)} : Set α) =
            {arc_edges[i.val]'hi0, arc_edges[i.val + 1]'hi1}) ∧
        (∀ L ∈ loops,
          let M := L.1.length
          3 ≤ M ∧
          L.2.length = M ∧
          L.1.Nodup ∧
          L.2.Nodup ∧
          (∀ e ∈ L.1, e ∈ E_up ∧ e ≠ e_bot ∧ e ≠ e_top) ∧
          (∀ τ ∈ L.2, τ ∈ T_cross) ∧
          (∀ (m : Fin M) (hm : m.val < L.2.length),
            let mp1 : Fin M := ⟨(m.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
            e_in (L.2[m.val]'hm) = L.1[m.val]'m.isLt ∧
            e_out (L.2[m.val]'hm) = L.1[mp1.val]'mp1.isLt) ∧
          Disjoint {e | e ∈ L.1} {e | e ∈ arc_edges} ∧
          Disjoint {τ | τ ∈ L.2} {τ | τ ∈ tris_arc}) ∧
        (∀ i j : Fin loops.length, i ≠ j →
          Disjoint {e | e ∈ (loops[i.val]'i.isLt).1} {e | e ∈ (loops[j.val]'j.isLt).1} ∧
          Disjoint {τ | τ ∈ (loops[i.val]'i.isLt).2} {τ | τ ∈ (loops[j.val]'j.isLt).2}) ∧
        (∀ τ ∈ T_cross, τ ∈ tris_arc ∨ ∃ L ∈ loops, τ ∈ L.2) :=
by
  intro α β E_up T_cross e_in e_out e_bot e_top hE_nd hT_nd he_bot he_top hne_bt
    hEnds hPairInj hInInj hOutInj hInt hBotXor hTopXor
  classical
  have getElem_eq_of_idx : ∀ {γ : Type} (l : List γ) {a b : ℕ}
      (ha : a < l.length) (hb : b < l.length), a = b → l[a]'ha = l[b]'hb := by
    intro γ l a b ha hb h
    subst h
    rfl
  
  have h_s1 :
      ((∃ τ ∈ T_cross, e_in τ = e_bot) ∧ ¬ (∃ τ ∈ T_cross, e_out τ = e_bot) ∧
       ¬ (∃ τ ∈ T_cross, e_in τ = e_top) ∧ (∃ τ ∈ T_cross, e_out τ = e_top)) ∨
      (¬ (∃ τ ∈ T_cross, e_in τ = e_bot) ∧ (∃ τ ∈ T_cross, e_out τ = e_bot) ∧
       (∃ τ ∈ T_cross, e_in τ = e_top) ∧ ¬ (∃ τ ∈ T_cross, e_out τ = e_top)) := by
    let S_E : Finset α := E_up.toFinset
    let S_T : Finset β := T_cross.toFinset
    let Im_in : Finset α := S_T.image e_in
    let Im_out : Finset α := S_T.image e_out
    have hCard_in : Im_in.card = S_T.card := by
      apply Finset.card_image_of_injOn
      intro τ₁ hτ₁ τ₂ hτ₂ hEq
      exact hInInj τ₁ (List.mem_toFinset.mp hτ₁) τ₂ (List.mem_toFinset.mp hτ₂) hEq
    have hCard_out : Im_out.card = S_T.card := by
      apply Finset.card_image_of_injOn
      intro τ₁ hτ₁ τ₂ hτ₂ hEq
      exact hOutInj τ₁ (List.mem_toFinset.mp hτ₁) τ₂ (List.mem_toFinset.mp hτ₂) hEq
    have hSub_in : Im_in ⊆ S_E := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨τ, hτ, rfl⟩
      exact List.mem_toFinset.mpr (hEnds τ (List.mem_toFinset.mp hτ)).1
    have hSub_out : Im_out ⊆ S_E := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨τ, hτ, rfl⟩
      exact List.mem_toFinset.mpr (hEnds τ (List.mem_toFinset.mp hτ)).2.1
    rcases hBotXor with ⟨hBotIn, hBotNoOut⟩ | ⟨hBotNoIn, hBotOut⟩ <;>
      rcases hTopXor with ⟨hTopIn, hTopNoOut⟩ | ⟨hTopNoIn, hTopOut⟩
    · exfalso
      have hSE_sub_in : S_E ⊆ Im_in := by
        intro e he
        have he_list : e ∈ E_up := List.mem_toFinset.mp he
        by_cases heB : e = e_bot
        · subst heB
          rcases hBotIn with ⟨τ, hτ, hEq⟩
          exact Finset.mem_image.mpr ⟨τ, List.mem_toFinset.mpr hτ, hEq⟩
        · by_cases heT : e = e_top
          · subst heT
            rcases hTopIn with ⟨τ, hτ, hEq⟩
            exact Finset.mem_image.mpr ⟨τ, List.mem_toFinset.mpr hτ, hEq⟩
          · rcases (hInt e he_list heB heT).1 with ⟨τ, hτ, hEq⟩
            exact Finset.mem_image.mpr ⟨τ, List.mem_toFinset.mpr hτ, hEq⟩
      have hLe : S_E.card ≤ Im_in.card := Finset.card_le_card hSE_sub_in
      have hLt : Im_out.card < S_E.card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hSub_out, ?_⟩
        intro hEqSet
        have hBotMem : e_bot ∈ Im_out := by
          rw [hEqSet]
          exact List.mem_toFinset.mpr he_bot
        rcases Finset.mem_image.mp hBotMem with ⟨τ, hτ, hEq⟩
        exact hBotNoOut ⟨τ, List.mem_toFinset.mp hτ, hEq⟩
      omega
    · exact Or.inl ⟨hBotIn, hBotNoOut, hTopNoIn, hTopOut⟩
    · exact Or.inr ⟨hBotNoIn, hBotOut, hTopIn, hTopNoOut⟩
    · exfalso
      have hSE_sub_out : S_E ⊆ Im_out := by
        intro e he
        have he_list : e ∈ E_up := List.mem_toFinset.mp he
        by_cases heB : e = e_bot
        · subst heB
          rcases hBotOut with ⟨τ, hτ, hEq⟩
          exact Finset.mem_image.mpr ⟨τ, List.mem_toFinset.mpr hτ, hEq⟩
        · by_cases heT : e = e_top
          · subst heT
            rcases hTopOut with ⟨τ, hτ, hEq⟩
            exact Finset.mem_image.mpr ⟨τ, List.mem_toFinset.mpr hτ, hEq⟩
          · rcases (hInt e he_list heB heT).2 with ⟨τ, hτ, hEq⟩
            exact Finset.mem_image.mpr ⟨τ, List.mem_toFinset.mpr hτ, hEq⟩
      have hLe : S_E.card ≤ Im_out.card := Finset.card_le_card hSE_sub_out
      have hLt : Im_in.card < S_E.card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hSub_in, ?_⟩
        intro hEqSet
        have hBotMem : e_bot ∈ Im_in := by
          rw [hEqSet]
          exact List.mem_toFinset.mpr he_bot
        rcases Finset.mem_image.mp hBotMem with ⟨τ, hτ, hEq⟩
        exact hBotNoIn ⟨τ, List.mem_toFinset.mp hτ, hEq⟩
      omega
  
  have h_s2 : ∀ (e_snk : α) (n : ℕ) (E : List α) (T : List β) (e_src : α),
      T.length = n →
      E.Nodup → T.Nodup →
      e_src ∈ E → e_snk ∈ E → e_src ≠ e_snk →
      (∀ τ ∈ T, e_in τ ∈ E ∧ e_out τ ∈ E ∧ e_in τ ≠ e_out τ) →
      (∀ τ₁ ∈ T, ∀ τ₂ ∈ T, e_in τ₁ = e_in τ₂ → τ₁ = τ₂) →
      (∀ τ₁ ∈ T, ∀ τ₂ ∈ T, e_out τ₁ = e_out τ₂ → τ₁ = τ₂) →
      (∃ τ ∈ T, e_in τ = e_src) →
      ¬ (∃ τ ∈ T, e_out τ = e_src) →
      ¬ (∃ τ ∈ T, e_in τ = e_snk) →
      (∃ τ ∈ T, e_out τ = e_snk) →
      (∀ e ∈ E, e ≠ e_src → e ≠ e_snk → (∃ τ ∈ T, e_in τ = e) ∧ (∃ τ ∈ T, e_out τ = e)) →
      ∃ (path_edges : List α) (path_tris : List β) (E_rem : List α) (T_rem : List β),
        2 ≤ path_edges.length ∧
        path_tris.length + 1 = path_edges.length ∧
        path_edges.Nodup ∧
        path_tris.Nodup ∧
        (∀ e ∈ path_edges, e ∈ E) ∧
        (∀ τ ∈ path_tris, τ ∈ T) ∧
        (∀ h0 : 0 < path_edges.length, path_edges[0]'h0 = e_src) ∧
        (∀ hL : path_edges.length - 1 < path_edges.length, path_edges[path_edges.length - 1]'hL = e_snk) ∧
        (∀ (i : Fin path_tris.length) (hi0 : i.val < path_edges.length)
           (hi1 : i.val + 1 < path_edges.length),
          e_in (path_tris[i.val]'i.isLt) = path_edges[i.val]'hi0 ∧
          e_out (path_tris[i.val]'i.isLt) = path_edges[i.val + 1]'hi1) ∧
        E_rem.Nodup ∧
        T_rem.Nodup ∧
        (∀ e ∈ E_rem, e ∈ E ∧ e ≠ e_src ∧ e ≠ e_snk) ∧
        Disjoint {e | e ∈ E_rem} {e | e ∈ path_edges} ∧
        (∀ τ ∈ T_rem, τ ∈ T) ∧
        Disjoint {τ | τ ∈ T_rem} {τ | τ ∈ path_tris} ∧
        (∀ τ ∈ T, τ ∈ path_tris ∨ τ ∈ T_rem) ∧
        (∀ τ ∈ T_rem, e_in τ ∈ E_rem ∧ e_out τ ∈ E_rem ∧ e_in τ ≠ e_out τ) ∧
        (∀ e ∈ E_rem, (∃ τ ∈ T_rem, e_in τ = e) ∧ (∃ τ ∈ T_rem, e_out τ = e)) := by
    intro e_snk n
    induction n with
    | zero =>
      intro E T e_src hLen _ _ _ _ _ _ _ _ hSrcIn _ _ _ _
      rcases hSrcIn with ⟨τ₀, hτ₀, _⟩
      have hPos : 0 < T.length := List.length_pos_of_mem hτ₀
      omega
    | succ n ih =>
      intro E T e_src hLen hEd hTd he_src he_snk hne_ss hEndsT hInT hOutT
        hSrcIn hSrcNoOut hSnkNoIn hSnkOut hIntT
      rcases hSrcIn with ⟨τ₀, hτ₀_T, hτ₀_in⟩
      let e₁ : α := e_out τ₀
      have he₁_E : e₁ ∈ E := (hEndsT τ₀ hτ₀_T).2.1
      have he₁_ne_src : e₁ ≠ e_src := by
        intro hEq
        exact (hEndsT τ₀ hτ₀_T).2.2 (hτ₀_in.trans hEq.symm)
      let E' : List α := E.erase e_src
      let T' : List β := T.erase τ₀
      have hE'_nd : E'.Nodup := hEd.erase e_src
      have hT'_nd : T'.Nodup := hTd.erase τ₀
      have hE'_iff : ∀ x, x ∈ E' ↔ x ≠ e_src ∧ x ∈ E := fun _ => hEd.mem_erase_iff
      have hT'_iff : ∀ τ, τ ∈ T' ↔ τ ≠ τ₀ ∧ τ ∈ T := fun _ => hTd.mem_erase_iff
      have hT'_len : T'.length = n := by
        have hEraseLen : (T.erase τ₀).length + 1 = T.length := List.length_erase_add_one hτ₀_T
        dsimp only [T']
        omega
      have hEnds' : ∀ τ ∈ T', e_in τ ∈ E' ∧ e_out τ ∈ E' ∧ e_in τ ≠ e_out τ := by
        intro τ hτ'
        rcases (hT'_iff τ).mp hτ' with ⟨hτ_ne, hτ_T⟩
        obtain ⟨hinE, houtE, hneIO⟩ := hEndsT τ hτ_T
        have hin_ne : e_in τ ≠ e_src := by
          intro hEq
          exact hτ_ne (hInT τ hτ_T τ₀ hτ₀_T (hEq.trans hτ₀_in.symm))
        have hout_ne : e_out τ ≠ e_src := fun hEq => hSrcNoOut ⟨τ, hτ_T, hEq⟩
        exact ⟨(hE'_iff _).mpr ⟨hin_ne, hinE⟩, (hE'_iff _).mpr ⟨hout_ne, houtE⟩, hneIO⟩
      by_cases he₁_snk : e₁ = e_snk
      · 
        let E_rem : List α := E'.erase e_snk
        have hErem_nd : E_rem.Nodup := hE'_nd.erase e_snk
        have hErem_iff : ∀ x, x ∈ E_rem ↔ x ≠ e_snk ∧ x ≠ e_src ∧ x ∈ E := by
          intro x
          rw [show E_rem = E'.erase e_snk from rfl, hE'_nd.mem_erase_iff, hE'_iff]
        refine ⟨[e_src, e_snk], [τ₀], E_rem, T',
          by simp, by simp, ?_, by simp, ?_, ?_, ?_, ?_, ?_,
          hErem_nd, hT'_nd, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [hne_ss]
        · intro e he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact he_src
          · exact he_snk
        · intro τ hτ
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
          subst hτ
          exact hτ₀_T
        · intro _; rfl
        · intro _; rfl
        · intro ⟨i_val, hi_lt⟩ hi0 hi1
          have hi0_eq : i_val = 0 := by simp at hi_lt; omega
          subst hi0_eq
          exact ⟨hτ₀_in, he₁_snk⟩
        · intro e he
          rcases (hErem_iff e).mp he with ⟨hne_snk, hne_src, he_E⟩
          exact ⟨he_E, hne_src, hne_snk⟩
        · rw [Set.disjoint_left]
          intro e he_rem he_path
          rcases (hErem_iff e).mp he_rem with ⟨hne_snk, hne_src, _⟩
          simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at he_path
          rcases he_path with rfl | rfl
          · exact hne_src rfl
          · exact hne_snk rfl
        · intro τ hτ'
          exact ((hT'_iff τ).mp hτ').2
        · rw [Set.disjoint_left]
          intro τ hτ' hτ_path
          have hτ_ne : τ ≠ τ₀ := ((hT'_iff τ).mp hτ').1
          simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hτ_path
          exact hτ_ne hτ_path
        · intro τ hτ
          by_cases hEq : τ = τ₀
          · exact Or.inl (by simp [hEq])
          · exact Or.inr ((hT'_iff τ).mpr ⟨hEq, hτ⟩)
        · intro τ hτ'
          rcases (hT'_iff τ).mp hτ' with ⟨hτ_ne, hτ_T⟩
          obtain ⟨hinE', houtE', hneIO⟩ := hEnds' τ hτ'
          have hin_ne_snk : e_in τ ≠ e_snk := fun hEq => hSnkNoIn ⟨τ, hτ_T, hEq⟩
          have hout_ne_snk : e_out τ ≠ e_snk := by
            intro hEq
            have hτ₀_out : e_out τ₀ = e_snk := he₁_snk
            exact hτ_ne (hOutT τ hτ_T τ₀ hτ₀_T (hEq.trans hτ₀_out.symm))
          exact ⟨hE'_nd.mem_erase_iff.mpr ⟨hin_ne_snk, hinE'⟩,
                 hE'_nd.mem_erase_iff.mpr ⟨hout_ne_snk, houtE'⟩, hneIO⟩
        · intro e he
          rcases (hErem_iff e).mp he with ⟨hne_snk, hne_src, he_E⟩
          obtain ⟨⟨τ_i, hτ_i_T, hτ_i_in⟩, ⟨τ_o, hτ_o_T, hτ_o_out⟩⟩ :=
            hIntT e he_E hne_src hne_snk
          have hτ_i_ne : τ_i ≠ τ₀ := by
            intro hEq; subst hEq; exact hne_src (hτ_i_in.symm.trans hτ₀_in)
          have hτ_o_ne : τ_o ≠ τ₀ := by
            intro hEq; subst hEq; exact hne_snk (hτ_o_out.symm.trans he₁_snk)
          exact ⟨⟨τ_i, (hT'_iff τ_i).mpr ⟨hτ_i_ne, hτ_i_T⟩, hτ_i_in⟩,
                 ⟨τ_o, (hT'_iff τ_o).mpr ⟨hτ_o_ne, hτ_o_T⟩, hτ_o_out⟩⟩
      · 
        have he₁_E' : e₁ ∈ E' := (hE'_iff e₁).mpr ⟨he₁_ne_src, he₁_E⟩
        have hsnk_E' : e_snk ∈ E' := (hE'_iff e_snk).mpr ⟨hne_ss.symm, he_snk⟩
        have hIn' : ∀ τ₁ ∈ T', ∀ τ₂ ∈ T', e_in τ₁ = e_in τ₂ → τ₁ = τ₂ :=
          fun τ₁ h₁ τ₂ h₂ hEq => hInT τ₁ ((hT'_iff τ₁).mp h₁).2 τ₂ ((hT'_iff τ₂).mp h₂).2 hEq
        have hOut' : ∀ τ₁ ∈ T', ∀ τ₂ ∈ T', e_out τ₁ = e_out τ₂ → τ₁ = τ₂ :=
          fun τ₁ h₁ τ₂ h₂ hEq => hOutT τ₁ ((hT'_iff τ₁).mp h₁).2 τ₂ ((hT'_iff τ₂).mp h₂).2 hEq
        have hSrcIn' : ∃ τ ∈ T', e_in τ = e₁ := by
          rcases (hIntT e₁ he₁_E he₁_ne_src he₁_snk).1 with ⟨τ₁, hτ₁_T, hτ₁_in⟩
          have hτ₁_ne : τ₁ ≠ τ₀ := by
            intro hEq; subst hEq; exact he₁_ne_src (hτ₁_in.symm.trans hτ₀_in)
          exact ⟨τ₁, (hT'_iff τ₁).mpr ⟨hτ₁_ne, hτ₁_T⟩, hτ₁_in⟩
        have hSrcNoOut' : ¬ (∃ τ ∈ T', e_out τ = e₁) := by
          rintro ⟨τ, hτ', hτ_out⟩
          rcases (hT'_iff τ).mp hτ' with ⟨hτ_ne, hτ_T⟩
          exact hτ_ne (hOutT τ hτ_T τ₀ hτ₀_T hτ_out)
        have hSnkNoIn' : ¬ (∃ τ ∈ T', e_in τ = e_snk) := by
          rintro ⟨τ, hτ', hτ_in⟩
          exact hSnkNoIn ⟨τ, ((hT'_iff τ).mp hτ').2, hτ_in⟩
        have hSnkOut' : ∃ τ ∈ T', e_out τ = e_snk := by
          rcases hSnkOut with ⟨τ_s, hτ_s_T, hτ_s_out⟩
          have hτ_s_ne : τ_s ≠ τ₀ := by
            intro hEq; subst hEq; exact he₁_snk hτ_s_out
          exact ⟨τ_s, (hT'_iff τ_s).mpr ⟨hτ_s_ne, hτ_s_T⟩, hτ_s_out⟩
        have hInt' : ∀ e ∈ E', e ≠ e₁ → e ≠ e_snk →
            (∃ τ ∈ T', e_in τ = e) ∧ (∃ τ ∈ T', e_out τ = e) := by
          intro e he' hne_e₁ hne_snk
          rcases (hE'_iff e).mp he' with ⟨hne_src, he_E⟩
          obtain ⟨⟨τ_i, hτ_i_T, hτ_i_in⟩, ⟨τ_o, hτ_o_T, hτ_o_out⟩⟩ :=
            hIntT e he_E hne_src hne_snk
          have hτ_i_ne : τ_i ≠ τ₀ := by
            intro hEq; subst hEq; exact hne_src (hτ_i_in.symm.trans hτ₀_in)
          have hτ_o_ne : τ_o ≠ τ₀ := by
            intro hEq; subst hEq; exact hne_e₁ hτ_o_out.symm
          exact ⟨⟨τ_i, (hT'_iff τ_i).mpr ⟨hτ_i_ne, hτ_i_T⟩, hτ_i_in⟩,
                 ⟨τ_o, (hT'_iff τ_o).mpr ⟨hτ_o_ne, hτ_o_T⟩, hτ_o_out⟩⟩
        obtain ⟨pe', pt', E_rem, T_rem, hpe'_len2, hpt'_len, hpe'_nd, hpt'_nd,
          hpe'_sub, hpt'_sub, hpe'_0, hpe'_end, hpe'_step, hErem_nd, hTrem_nd,
          hErem_sub, hDisj_Erem, hTrem_sub, hDisj_Trem, hPart_T', hEnds_rem, hReg_rem⟩ :=
          ih E' T' e₁ hT'_len hE'_nd hT'_nd he₁_E' hsnk_E' he₁_snk hEnds' hIn' hOut'
            hSrcIn' hSrcNoOut' hSnkNoIn' hSnkOut' hInt'
        refine ⟨e_src :: pe', τ₀ :: pt', E_rem, T_rem,
          by simp; omega, by simp; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          hErem_nd, hTrem_nd, ?_, ?_, ?_, ?_, ?_, hEnds_rem, hReg_rem⟩
        · rw [List.nodup_cons]
          refine ⟨?_, hpe'_nd⟩
          intro hMem
          exact ((hE'_iff e_src).mp (hpe'_sub e_src hMem)).1 rfl
        · rw [List.nodup_cons]
          refine ⟨?_, hpt'_nd⟩
          intro hMem
          exact ((hT'_iff τ₀).mp (hpt'_sub τ₀ hMem)).1 rfl
        · intro e he
          rcases List.mem_cons.mp he with rfl | he'
          · exact he_src
          · exact ((hE'_iff e).mp (hpe'_sub e he')).2
        · intro τ hτ
          rcases List.mem_cons.mp hτ with rfl | hτ'
          · exact hτ₀_T
          · exact ((hT'_iff τ).mp (hpt'_sub τ hτ')).2
        · intro _; rfl
        · intro hL
          let r : ℕ := pe'.length - 1
          have hr_lt : r < pe'.length := by omega
          have hr1_cons : r + 1 < (e_src :: pe').length := by simp; exact hr_lt
          have h_idx : (e_src :: pe').length - 1 = r + 1 := by simp [r]; omega
          calc (e_src :: pe')[(e_src :: pe').length - 1]'hL
              = (e_src :: pe')[r + 1]'hr1_cons :=
                getElem_eq_of_idx (e_src :: pe') hL hr1_cons h_idx
            _ = pe'[r]'hr_lt := List.getElem_cons_succ e_src pe' r hr1_cons
            _ = e_snk := hpe'_end hr_lt
        · intro ⟨i_val, hi_lt⟩ hi0 hi1
          cases i_val with
          | zero =>
            have h0_pe' : 0 < pe'.length := by omega
            have h_out_eq : (e_src :: pe')[1]'hi1 = e₁ := by
              calc (e_src :: pe')[1]'hi1
                  = pe'[0]'h0_pe' := List.getElem_cons_succ e_src pe' 0 hi1
                _ = e₁ := hpe'_0 h0_pe'
            exact ⟨hτ₀_in, h_out_eq.symm⟩
          | succ k =>
            have hk_pt : k < pt'.length := by simp at hi_lt; omega
            have hk0 : k < pe'.length := by simp at hi0; omega
            have hk1 : k + 1 < pe'.length := by simp at hi1; omega
            obtain ⟨hStepIn, hStepOut⟩ := hpe'_step ⟨k, hk_pt⟩ hk0 hk1
            have h_tr : (τ₀ :: pt')[k + 1]'hi_lt = pt'[k]'hk_pt :=
              List.getElem_cons_succ τ₀ pt' k hi_lt
            have h_e0 : (e_src :: pe')[k + 1]'hi0 = pe'[k]'hk0 :=
              List.getElem_cons_succ e_src pe' k hi0
            have h_e1 : (e_src :: pe')[k + 1 + 1]'hi1 = pe'[k + 1]'hk1 :=
              List.getElem_cons_succ e_src pe' (k + 1) hi1
            rw [h_tr, h_e0, h_e1]
            exact ⟨hStepIn, hStepOut⟩
        · intro e he
          obtain ⟨he_E', _, hne_snk⟩ := hErem_sub e he
          rcases (hE'_iff e).mp he_E' with ⟨hne_src, he_E⟩
          exact ⟨he_E, hne_src, hne_snk⟩
        · rw [Set.disjoint_left]
          intro e he_rem he_cons
          rcases List.mem_cons.mp he_cons with rfl | he_pe'
          · exact ((hE'_iff e).mp (hErem_sub e he_rem).1).1 rfl
          · exact Set.disjoint_left.mp hDisj_Erem he_rem he_pe'
        · intro τ hτ
          exact ((hT'_iff τ).mp (hTrem_sub τ hτ)).2
        · rw [Set.disjoint_left]
          intro τ hτ_rem hτ_cons
          rcases List.mem_cons.mp hτ_cons with rfl | hτ_pt'
          · exact ((hT'_iff τ).mp (hTrem_sub τ hτ_rem)).1 rfl
          · exact Set.disjoint_left.mp hDisj_Trem hτ_rem hτ_pt'
        · intro τ hτ
          by_cases hEq : τ = τ₀
          · subst hEq; exact Or.inl List.mem_cons_self
          · rcases hPart_T' τ ((hT'_iff τ).mpr ⟨hEq, hτ⟩) with hInPt | hInRem
            · exact Or.inl (List.mem_cons_of_mem τ₀ hInPt)
            · exact Or.inr hInRem
  
  have h_s3 : ∀ (E : List α) (T : List β),
      E.Nodup → T.Nodup →
      (∀ τ ∈ T, e_in τ ∈ E ∧ e_out τ ∈ E ∧ e_in τ ≠ e_out τ) →
      (∀ τ₁ ∈ T, ∀ τ₂ ∈ T, ({e_in τ₁, e_out τ₁} : Set α) = {e_in τ₂, e_out τ₂} → τ₁ = τ₂) →
      (∀ τ₁ ∈ T, ∀ τ₂ ∈ T, e_in τ₁ = e_in τ₂ → τ₁ = τ₂) →
      (∀ τ₁ ∈ T, ∀ τ₂ ∈ T, e_out τ₁ = e_out τ₂ → τ₁ = τ₂) →
      (∀ e ∈ E, (∃ τ ∈ T, e_in τ = e) ∧ (∃ τ ∈ T, e_out τ = e)) →
      ∃ (loops : List (List α × List β)),
        (∀ L ∈ loops,
          let M := L.1.length
          3 ≤ M ∧
          L.2.length = M ∧
          L.1.Nodup ∧
          L.2.Nodup ∧
          (∀ e ∈ L.1, e ∈ E) ∧
          (∀ τ ∈ L.2, τ ∈ T) ∧
          (∀ (m : Fin M) (hm : m.val < L.2.length),
            let mp1 : Fin M := ⟨(m.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
            e_in (L.2[m.val]'hm) = L.1[m.val]'m.isLt ∧
            e_out (L.2[m.val]'hm) = L.1[mp1.val]'mp1.isLt)) ∧
        (∀ i j : Fin loops.length, i ≠ j →
          Disjoint {e | e ∈ (loops[i.val]'i.isLt).1} {e | e ∈ (loops[j.val]'j.isLt).1} ∧
          Disjoint {τ | τ ∈ (loops[i.val]'i.isLt).2} {τ | τ ∈ (loops[j.val]'j.isLt).2}) ∧
        (∀ τ ∈ T, ∃ L ∈ loops, τ ∈ L.2) := by
    intro E T _ _ hEndsT hPairT hInT hOutT hReg
    let π : α → α := fun x =>
      if hx : ∃ τ ∈ T, e_in τ = x then e_out (Classical.choose hx) else x
    have hπ_of_mem : ∀ τ ∈ T, π (e_in τ) = e_out τ := by
      intro τ hτ
      have hx : ∃ τ' ∈ T, e_in τ' = e_in τ := ⟨τ, hτ, rfl⟩
      have hEq : Classical.choose hx = τ :=
        hInT _ (Classical.choose_spec hx).1 τ hτ (Classical.choose_spec hx).2
      dsimp only [π]
      simp only [hx, ↓reduceDIte, hEq]
    have hπ_outside : ∀ x, x ∉ E → π x = x := by
      intro x hx_not
      have hNo : ¬ (∃ τ ∈ T, e_in τ = x) := by
        rintro ⟨τ, hτ, rfl⟩
        exact hx_not (hEndsT τ hτ).1
      dsimp only [π]
      simp only [hNo, ↓reduceDIte]
    have hπ_mem_E : ∀ x, x ∈ E ↔ π x ∈ E := by
      intro x
      constructor
      · intro hx
        rcases (hReg x hx).1 with ⟨τ, hτ, hEq⟩
        rw [← hEq, hπ_of_mem τ hτ]
        exact (hEndsT τ hτ).2.1
      · intro hπx
        by_contra hx_not
        rw [hπ_outside x hx_not] at hπx
        exact hx_not hπx
    have hπ_inj : Function.Injective π := by
      intro x₁ x₂ hEq
      by_cases hx₁ : x₁ ∈ E
      · have hx₂ : x₂ ∈ E := (hπ_mem_E x₂).mpr (hEq ▸ (hπ_mem_E x₁).mp hx₁)
        rcases (hReg x₁ hx₁).1 with ⟨τ₁, hτ₁, hin₁⟩
        rcases (hReg x₂ hx₂).1 with ⟨τ₂, hτ₂, hin₂⟩
        have hout_eq : e_out τ₁ = e_out τ₂ := by
          calc e_out τ₁ = π (e_in τ₁) := (hπ_of_mem τ₁ hτ₁).symm
            _ = π x₁ := by rw [hin₁]
            _ = π x₂ := hEq
            _ = π (e_in τ₂) := by rw [hin₂]
            _ = e_out τ₂ := hπ_of_mem τ₂ hτ₂
        have hτ_eq : τ₁ = τ₂ := hOutT τ₁ hτ₁ τ₂ hτ₂ hout_eq
        rw [← hin₁, ← hin₂, hτ_eq]
      · have hx₂ : x₂ ∉ E := fun hx₂ => hx₁ ((hπ_mem_E x₁).mpr (hEq.symm ▸ (hπ_mem_E x₂).mp hx₂))
        calc x₁ = π x₁ := (hπ_outside x₁ hx₁).symm
          _ = π x₂ := hEq
          _ = x₂ := hπ_outside x₂ hx₂
    
    have h_peel : ∀ (n : ℕ) (S : Finset α),
        S.card = n →
        S ⊆ E.toFinset →
        (∀ u ∈ S, ∀ r : ℕ, (π^[r]) u ∈ S) →
        ∃ (loops : List (List α × List β)),
          (∀ L ∈ loops,
            let M := L.1.length
            3 ≤ M ∧
            L.2.length = M ∧
            L.1.Nodup ∧
            L.2.Nodup ∧
            (∀ e ∈ L.1, e ∈ S) ∧
            (∀ τ ∈ L.2, τ ∈ T) ∧
            (∀ (m : Fin M) (hm : m.val < L.2.length),
              let mp1 : Fin M := ⟨(m.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
              e_in (L.2[m.val]'hm) = L.1[m.val]'m.isLt ∧
              e_out (L.2[m.val]'hm) = L.1[mp1.val]'mp1.isLt)) ∧
          (∀ i j : Fin loops.length, i ≠ j →
            Disjoint {e | e ∈ (loops[i.val]'i.isLt).1} {e | e ∈ (loops[j.val]'j.isLt).1}) ∧
          (∀ u ∈ S, ∃ L ∈ loops, u ∈ L.1) := by
      intro n
      refine Nat.strongRecOn n ?_
      intro k ih S hCard hS_sub hS_closed
      rcases Finset.eq_empty_or_nonempty S with rfl | ⟨u₀, hu₀_S⟩
      · refine ⟨[], ?_, ?_, ?_⟩
        · intro L hL; cases hL
        · intro i; exact Fin.elim0 i
        · intro u hu; exact absurd hu (Finset.notMem_empty u)
      · have hu₀_E : u₀ ∈ E := List.mem_toFinset.mp (hS_sub hu₀_S)
        rcases (hReg u₀ hu₀_E).1 with ⟨τ_dflt, hτ_dflt_T, _⟩
        let τ_of : α → β := fun x =>
          if hx : ∃ τ ∈ T, e_in τ = x then Classical.choose hx else τ_dflt
        have hτ_of_spec : ∀ x ∈ E, τ_of x ∈ T ∧ e_in (τ_of x) = x ∧ e_out (τ_of x) = π x := by
          intro x hx_E
          have hx : ∃ τ ∈ T, e_in τ = x := (hReg x hx_E).1
          dsimp only [τ_of, π]
          simp only [hx, ↓reduceDIte]
          exact ⟨(Classical.choose_spec hx).1, (Classical.choose_spec hx).2, trivial⟩
        
        let f_orb : Fin (S.card + 1) → ↥S :=
          fun i => ⟨(π^[i.val]) u₀, hS_closed u₀ hu₀_S i.val⟩
        have hNotInj : ¬ Function.Injective f_orb := by
          intro hInj
          have hLe : Fintype.card (Fin (S.card + 1)) ≤ Fintype.card ↥S :=
            Fintype.card_le_of_injective f_orb hInj
          rw [Fintype.card_fin, Fintype.card_coe] at hLe
          omega
        have hPair : ∃ a b : ℕ, a < b ∧ (π^[a]) u₀ = (π^[b]) u₀ := by
          have hEx : ∃ i j : Fin (S.card + 1), f_orb i = f_orb j ∧ i ≠ j := by
            by_contra hAll
            exact hNotInj fun i j hEq =>
              Classical.byContradiction fun hNe => hAll ⟨i, j, hEq, hNe⟩
          rcases hEx with ⟨i, j, hij_eq, hij_ne⟩
          have hValEq : (π^[i.val]) u₀ = (π^[j.val]) u₀ := Subtype.ext_iff.mp hij_eq
          have hValNe : i.val ≠ j.val := fun h => hij_ne (Fin.ext h)
          rcases lt_trichotomy i.val j.val with hlt | heq | hgt
          · exact ⟨i.val, j.val, hlt, hValEq⟩
          · exact absurd heq hValNe
          · exact ⟨j.val, i.val, hgt, hValEq.symm⟩
        have h_ret : ∃ d : ℕ, 1 ≤ d ∧ (π^[d]) u₀ = u₀ := by
          rcases hPair with ⟨a, b, hab, hab_eq⟩
          refine ⟨b - a, by omega, ?_⟩
          have hb_split : b = a + (b - a) := (Nat.add_sub_of_le (le_of_lt hab)).symm
          rw [hb_split, Function.iterate_add_apply] at hab_eq
          exact ((hπ_inj.iterate a) hab_eq).symm
        let M : ℕ := Nat.find h_ret
        have hM_spec : 1 ≤ M ∧ (π^[M]) u₀ = u₀ := Nat.find_spec h_ret
        have hM_pos : 1 ≤ M := hM_spec.1
        have hM_per : (π^[M]) u₀ = u₀ := hM_spec.2
        have hM_min : ∀ d : ℕ, d < M → ¬ (1 ≤ d ∧ (π^[d]) u₀ = u₀) :=
          fun d hd => Nat.find_min h_ret hd
        have hM_mul : ∀ q : ℕ, (π^[M * q]) u₀ = u₀ := by
          intro q
          induction q with
          | zero => simp
          | succ q ihq =>
            have hMulEq : M * (q + 1) = M * q + M := Nat.mul_succ M q
            rw [hMulEq, Function.iterate_add_apply, hM_per, ihq]
        have hIterMod : ∀ r : ℕ, (π^[r]) u₀ = (π^[r % M]) u₀ := by
          intro r
          conv_lhs => rw [(Nat.mod_add_div r M).symm]
          rw [Function.iterate_add_apply, hM_mul (r / M)]
        let cyc_edges : List α := (List.range M).map (fun m => (π^[m]) u₀)
        let cyc_tris : List β := cyc_edges.map τ_of
        have hCE_len : cyc_edges.length = M := by simp [cyc_edges]
        have hCT_len : cyc_tris.length = M := by simp [cyc_tris, cyc_edges]
        have hCE_get : ∀ (m : ℕ) (hm : m < cyc_edges.length),
            cyc_edges[m]'hm = (π^[m]) u₀ := by
          intro m hm
          simp [cyc_edges]
        have hCT_get : ∀ (m : ℕ) (hm : m < cyc_tris.length),
            cyc_tris[m]'hm = τ_of ((π^[m]) u₀) := by
          intro m hm
          simp [cyc_tris, cyc_edges]
        have hCE_sub_S : ∀ e ∈ cyc_edges, e ∈ S := by
          intro e he
          rcases List.mem_map.mp he with ⟨m, _, rfl⟩
          exact hS_closed u₀ hu₀_S m
        have hCT_sub_T : ∀ τ ∈ cyc_tris, τ ∈ T := by
          intro τ hτ
          rcases List.mem_map.mp hτ with ⟨e, he, rfl⟩
          exact (hτ_of_spec e (List.mem_toFinset.mp (hS_sub (hCE_sub_S e he)))).1
        have hCE_nd : cyc_edges.Nodup := by
          rw [List.nodup_iff_injective_getElem]
          intro i j hij
          have hiM : i.val < M := hCE_len ▸ i.isLt
          have hjM : j.val < M := hCE_len ▸ j.isLt
          have hEqIter : (π^[i.val]) u₀ = (π^[j.val]) u₀ := by
            simpa [cyc_edges] using hij
          by_contra hNe
          have hValNe : i.val ≠ j.val := fun h => hNe (Fin.ext h)
          rcases lt_trichotomy i.val j.val with hlt | heq | hgt
          · have hj_split : j.val = i.val + (j.val - i.val) :=
              (Nat.add_sub_of_le (le_of_lt hlt)).symm
            rw [hj_split, Function.iterate_add_apply] at hEqIter
            have hRetSub : (π^[j.val - i.val]) u₀ = u₀ := ((hπ_inj.iterate i.val) hEqIter).symm
            exact hM_min (j.val - i.val) (by omega) ⟨by omega, hRetSub⟩
          · exact hValNe heq
          · have hi_split : i.val = j.val + (i.val - j.val) :=
              (Nat.add_sub_of_le (le_of_lt hgt)).symm
            have hEqSymm := hEqIter.symm
            rw [hi_split, Function.iterate_add_apply] at hEqSymm
            have hRetSub : (π^[i.val - j.val]) u₀ = u₀ := ((hπ_inj.iterate j.val) hEqSymm).symm
            exact hM_min (i.val - j.val) (by omega) ⟨by omega, hRetSub⟩
        have hCyc_step : ∀ (m : Fin cyc_edges.length) (hm : m.val < cyc_tris.length),
            let mp1 : Fin cyc_edges.length :=
              ⟨(m.val + 1) % cyc_edges.length, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
            e_in (cyc_tris[m.val]'hm) = cyc_edges[m.val]'m.isLt ∧
            e_out (cyc_tris[m.val]'hm) = cyc_edges[mp1.val]'mp1.isLt := by
          intro m hm
          let mp1 : Fin cyc_edges.length :=
            ⟨(m.val + 1) % cyc_edges.length, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
          have hx_E : (π^[m.val]) u₀ ∈ E :=
            List.mem_toFinset.mp (hS_sub (hS_closed u₀ hu₀_S m.val))
          obtain ⟨_, h_in, h_out⟩ := hτ_of_spec ((π^[m.val]) u₀) hx_E
          refine ⟨?_, ?_⟩
          · rw [hCT_get m.val hm, hCE_get m.val m.isLt]
            exact h_in
          · rw [hCT_get m.val hm, hCE_get mp1.val mp1.isLt]
            dsimp only [mp1]
            let mv : ℕ := m.val
            have hModEq : (mv + 1) % cyc_edges.length = (mv + 1) % M := by rw [hCE_len]
            calc e_out (τ_of ((π^[mv]) u₀))
                = π ((π^[mv]) u₀) := h_out
              _ = (π^[mv + 1]) u₀ := (Function.iterate_succ_apply' π mv u₀).symm
              _ = (π^[(mv + 1) % M]) u₀ := hIterMod (mv + 1)
              _ = (π^[(mv + 1) % cyc_edges.length]) u₀ := by rw [← hModEq]
        have hCT_nd : cyc_tris.Nodup := by
          rw [List.nodup_iff_injective_getElem]
          intro i j hij
          have hi_ce : i.val < cyc_edges.length := by omega
          have hj_ce : j.val < cyc_edges.length := by omega
          have h_in_i : e_in (cyc_tris[i.val]'i.isLt) = cyc_edges[i.val]'hi_ce :=
            (hCyc_step ⟨i.val, hi_ce⟩ i.isLt).1
          have h_in_j : e_in (cyc_tris[j.val]'j.isLt) = cyc_edges[j.val]'hj_ce :=
            (hCyc_step ⟨j.val, hj_ce⟩ j.isLt).1
          have hCE_eq : cyc_edges[i.val]'hi_ce = cyc_edges[j.val]'hj_ce := by
            dsimp only at hij
            rw [← h_in_i, ← h_in_j, hij]
          have hIdxEq : i.val = j.val := (hCE_nd.getElem_inj_iff).mp hCE_eq
          exact Fin.ext hIdxEq
        have hM_ge3 : 3 ≤ M := by
          have hM_ne1 : M ≠ 1 := by
            intro hM1
            obtain ⟨hτ₀_T, h_in₀, h_out₀⟩ := hτ_of_spec u₀ hu₀_E
            have hπ_u₀ : π u₀ = u₀ := by
              have h1 := hM_per
              rw [hM1] at h1
              simpa using h1
            exact (hEndsT (τ_of u₀) hτ₀_T).2.2 (h_in₀.trans (hπ_u₀.symm.trans h_out₀.symm))
          have hM_ne2 : M ≠ 2 := by
            intro hM2
            let u₁ : α := π u₀
            have hu₁_E : u₁ ∈ E := (hπ_mem_E u₀).mp hu₀_E
            have hπ_u₁ : π u₁ = u₀ := by
              have h2 := hM_per
              rw [hM2] at h2
              simpa [u₁, Function.iterate_succ_apply'] using h2
            obtain ⟨hτ₀_T, h_in₀, h_out₀⟩ := hτ_of_spec u₀ hu₀_E
            obtain ⟨hτ₁_T, h_in₁, h_out₁⟩ := hτ_of_spec u₁ hu₁_E
            have hPairEq : ({e_in (τ_of u₀), e_out (τ_of u₀)} : Set α) =
                {e_in (τ_of u₁), e_out (τ_of u₁)} := by
              rw [h_in₀, h_out₀, h_in₁, h_out₁, hπ_u₁]
              exact Set.pair_comm u₀ u₁
            have hτ_eq : τ_of u₀ = τ_of u₁ := hPairT _ hτ₀_T _ hτ₁_T hPairEq
            have hu_eq : u₀ = u₁ := by rw [← h_in₀, ← h_in₁, hτ_eq]
            have hRet1 : (π^[1]) u₀ = u₀ := by simpa [u₁] using hu_eq.symm
            exact hM_min 1 (by omega) ⟨le_rfl, hRet1⟩
          omega
        
        let S' : Finset α := S \ cyc_edges.toFinset
        have hu₀_ce : u₀ ∈ cyc_edges := by
          refine List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), ?_⟩
          simp
        have hCard_lt : S'.card < k := by
          rw [← hCard]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.sdiff_subset, ?_⟩
          intro hEqS
          have hu₀_S' : u₀ ∈ S' := hEqS ▸ hu₀_S
          exact (Finset.mem_sdiff.mp hu₀_S').2 (List.mem_toFinset.mpr hu₀_ce)
        have hPreimg_ce : ∀ x : α, π x ∈ cyc_edges → x ∈ cyc_edges := by
          intro x hπx
          rcases List.mem_map.mp hπx with ⟨m, hm_range, hm_eq⟩
          have hm_lt : m < M := List.mem_range.mp hm_range
          cases m with
          | zero =>
            have hπx_u₀ : π x = u₀ := by simpa using hm_eq.symm
            have hM_pred : π ((π^[M - 1]) u₀) = u₀ := by
              calc π ((π^[M - 1]) u₀)
                  = (π^[(M - 1) + 1]) u₀ := (Function.iterate_succ_apply' π (M - 1) u₀).symm
                _ = (π^[M]) u₀ := by rw [show (M - 1) + 1 = M by omega]
                _ = u₀ := hM_per
            have hx_eq : x = (π^[M - 1]) u₀ := hπ_inj (hπx_u₀.trans hM_pred.symm)
            exact List.mem_map.mpr ⟨M - 1, List.mem_range.mpr (by omega), hx_eq.symm⟩
          | succ m' =>
            have hπx_succ : π x = π ((π^[m']) u₀) := by
              calc π x = (π^[m' + 1]) u₀ := hm_eq.symm
                _ = π ((π^[m']) u₀) := Function.iterate_succ_apply' π m' u₀
            have hx_eq : x = (π^[m']) u₀ := hπ_inj hπx_succ
            exact List.mem_map.mpr ⟨m', List.mem_range.mpr (by omega), hx_eq.symm⟩
        have hNotCe_iter : ∀ v : α, v ∉ cyc_edges → ∀ r : ℕ, (π^[r]) v ∉ cyc_edges := by
          intro v hv_not r
          induction r with
          | zero => simpa using hv_not
          | succ r ihr =>
            intro hMem
            rw [Function.iterate_succ_apply'] at hMem
            exact ihr (hPreimg_ce _ hMem)
        have hS'_sub : S' ⊆ E.toFinset := Finset.Subset.trans Finset.sdiff_subset hS_sub
        have hS'_closed : ∀ u ∈ S', ∀ r : ℕ, (π^[r]) u ∈ S' := by
          intro u hu r
          rcases Finset.mem_sdiff.mp hu with ⟨hu_S, hu_not_tf⟩
          have hu_not_ce : u ∉ cyc_edges := fun h => hu_not_tf (List.mem_toFinset.mpr h)
          exact Finset.mem_sdiff.mpr ⟨hS_closed u hu_S r,
            fun h => hNotCe_iter u hu_not_ce r (List.mem_toFinset.mp h)⟩
        obtain ⟨loops', hLoops'_spec, hLoops'_disj, hLoops'_cov⟩ :=
          ih S'.card hCard_lt S' rfl hS'_sub hS'_closed
        refine ⟨(cyc_edges, cyc_tris) :: loops', ?_, ?_, ?_⟩
        · intro L hL
          rcases List.mem_cons.mp hL with rfl | hL'
          · refine ⟨hCE_len.symm ▸ hM_ge3, hCT_len.trans hCE_len.symm,
              hCE_nd, hCT_nd, hCE_sub_S, hCT_sub_T, hCyc_step⟩
          · obtain ⟨h3, hL2M, hNd1, hNd2, hSubS', hSubT, hStep⟩ := hLoops'_spec L hL'
            exact ⟨h3, hL2M, hNd1, hNd2,
              fun e he => (Finset.mem_sdiff.mp (hSubS' e he)).1, hSubT, hStep⟩
        · intro ⟨i_val, hi_lt⟩ ⟨j_val, hj_lt⟩ hij
          have hij_val : i_val ≠ j_val := fun h => hij (Fin.ext h)
          cases i_val with
          | zero =>
            cases j_val with
            | zero => exact absurd rfl hij_val
            | succ j' =>
              have hj'_lt : j' < loops'.length := by simp at hj_lt; omega
              rw [Set.disjoint_left]
              intro e he_ce he_j
              have he_ce' : e ∈ cyc_edges := he_ce
              have he_Lj : e ∈ (loops'[j']'hj'_lt).1 := by
                simpa [List.getElem_cons_succ] using he_j
              have he_S' : e ∈ S' :=
                (hLoops'_spec (loops'[j']'hj'_lt) (List.getElem_mem hj'_lt)).2.2.2.2.1 e he_Lj
              exact (Finset.mem_sdiff.mp he_S').2 (List.mem_toFinset.mpr he_ce')
          | succ i' =>
            cases j_val with
            | zero =>
              have hi'_lt : i' < loops'.length := by simp at hi_lt; omega
              rw [Set.disjoint_left]
              intro e he_i he_ce
              have he_Li : e ∈ (loops'[i']'hi'_lt).1 := by
                simpa [List.getElem_cons_succ] using he_i
              have he_S' : e ∈ S' :=
                (hLoops'_spec (loops'[i']'hi'_lt) (List.getElem_mem hi'_lt)).2.2.2.2.1 e he_Li
              exact (Finset.mem_sdiff.mp he_S').2 (List.mem_toFinset.mpr he_ce)
            | succ j' =>
              have hi'_lt : i' < loops'.length := by simp at hi_lt; omega
              have hj'_lt : j' < loops'.length := by simp at hj_lt; omega
              have hij' : (⟨i', hi'_lt⟩ : Fin loops'.length) ≠ ⟨j', hj'_lt⟩ := by
                intro h
                injection h with hv
                exact hij_val (congrArg Nat.succ hv)
              simpa [List.getElem_cons_succ] using hLoops'_disj ⟨i', hi'_lt⟩ ⟨j', hj'_lt⟩ hij'
        · intro u hu_S
          by_cases hu_ce : u ∈ cyc_edges
          · exact ⟨(cyc_edges, cyc_tris), List.mem_cons_self, hu_ce⟩
          · have hu_S' : u ∈ S' :=
              Finset.mem_sdiff.mpr ⟨hu_S, fun h => hu_ce (List.mem_toFinset.mp h)⟩
            rcases hLoops'_cov u hu_S' with ⟨L, hL', hu_L⟩
            exact ⟨L, List.mem_cons_of_mem _ hL', hu_L⟩
    
    have hE_closed : ∀ u ∈ E.toFinset, ∀ r : ℕ, (π^[r]) u ∈ E.toFinset := by
      intro u hu r
      induction r with
      | zero => simpa using hu
      | succ r ihr =>
        rw [Function.iterate_succ_apply']
        exact List.mem_toFinset.mpr ((hπ_mem_E _).mp (List.mem_toFinset.mp ihr))
    obtain ⟨loops, hLoops_spec, hLoops_vdisj, hLoops_vcov⟩ :=
      h_peel E.toFinset.card E.toFinset rfl Finset.Subset.rfl hE_closed
    refine ⟨loops, ?_, ?_, ?_⟩
    · intro L hL
      obtain ⟨h3, hL2M, hNd1, hNd2, hSubtf, hSubT, hStep⟩ := hLoops_spec L hL
      exact ⟨h3, hL2M, hNd1, hNd2, fun e he => List.mem_toFinset.mp (hSubtf e he), hSubT, hStep⟩
    · intro i j hij
      have hVDisj := hLoops_vdisj i j hij
      refine ⟨hVDisj, ?_⟩
      rw [Set.disjoint_left]
      intro τ hτ_i hτ_j
      let L_i := loops[i.val]'i.isLt
      let L_j := loops[j.val]'j.isLt
      obtain ⟨_, hLen_i, _, _, _, _, hStep_i⟩ := hLoops_spec L_i (List.getElem_mem i.isLt)
      obtain ⟨_, hLen_j, _, _, _, _, hStep_j⟩ := hLoops_spec L_j (List.getElem_mem j.isLt)
      rcases List.mem_iff_getElem.mp hτ_i with ⟨m₁, hm₁_lt, rfl⟩
      rcases List.mem_iff_getElem.mp hτ_j with ⟨m₂, hm₂_lt, hEq_τ⟩
      have hm₁_M : m₁ < L_i.1.length := hLen_i ▸ hm₁_lt
      have hm₂_M : m₂ < L_j.1.length := hLen_j ▸ hm₂_lt
      have hin_i : e_in (L_i.2[m₁]'hm₁_lt) ∈ L_i.1 := by
        rw [(hStep_i ⟨m₁, hm₁_M⟩ hm₁_lt).1]
        exact List.getElem_mem hm₁_M
      have hin_j : e_in (L_i.2[m₁]'hm₁_lt) ∈ L_j.1 := by
        rw [← hEq_τ, (hStep_j ⟨m₂, hm₂_M⟩ hm₂_lt).1]
        exact List.getElem_mem hm₂_M
      exact Set.disjoint_left.mp hVDisj hin_i hin_j
    · intro τ hτ
      have hin_tf : e_in τ ∈ E.toFinset := List.mem_toFinset.mpr (hEndsT τ hτ).1
      rcases hLoops_vcov (e_in τ) hin_tf with ⟨L, hL, hin_L1⟩
      obtain ⟨_, hLen2, _, _, _, hSubT, hStep⟩ := hLoops_spec L hL
      rcases List.mem_iff_getElem.mp hin_L1 with ⟨m, hm_M, hm_eq⟩
      have hm_2 : m < L.2.length := hLen2.symm ▸ hm_M
      have hin_Lm : e_in (L.2[m]'hm_2) = e_in τ :=
        ((hStep ⟨m, hm_M⟩ hm_2).1).trans hm_eq
      have hτ_eq : τ = L.2[m]'hm_2 :=
        hInT τ hτ (L.2[m]'hm_2) (hSubT _ (List.getElem_mem hm_2)) hin_Lm.symm
      exact ⟨L, hL, hτ_eq ▸ List.getElem_mem hm_2⟩
  
  have hFromSrcSnk : ∀ (e_src e_snk : α),
      ((e_src = e_bot ∧ e_snk = e_top) ∨ (e_src = e_top ∧ e_snk = e_bot)) →
      (∃ τ ∈ T_cross, e_in τ = e_src) →
      ¬ (∃ τ ∈ T_cross, e_out τ = e_src) →
      ¬ (∃ τ ∈ T_cross, e_in τ = e_snk) →
      (∃ τ ∈ T_cross, e_out τ = e_snk) →
      ∃ (path_edges : List α) (path_tris : List β) (loops : List (List α × List β)),
        2 ≤ path_edges.length ∧
        path_tris.length + 1 = path_edges.length ∧
        path_edges.Nodup ∧
        path_tris.Nodup ∧
        (∀ e ∈ path_edges, e ∈ E_up) ∧
        (∀ τ ∈ path_tris, τ ∈ T_cross) ∧
        (∀ h0 : 0 < path_edges.length, path_edges[0]'h0 = e_src) ∧
        (∀ hL : path_edges.length - 1 < path_edges.length, path_edges[path_edges.length - 1]'hL = e_snk) ∧
        (∀ (i : Fin path_tris.length) (hi0 : i.val < path_edges.length)
           (hi1 : i.val + 1 < path_edges.length),
          e_in (path_tris[i.val]'i.isLt) = path_edges[i.val]'hi0 ∧
          e_out (path_tris[i.val]'i.isLt) = path_edges[i.val + 1]'hi1) ∧
        (∀ L ∈ loops,
          let M := L.1.length
          3 ≤ M ∧
          L.2.length = M ∧
          L.1.Nodup ∧
          L.2.Nodup ∧
          (∀ e ∈ L.1, e ∈ E_up ∧ e ≠ e_bot ∧ e ≠ e_top) ∧
          (∀ τ ∈ L.2, τ ∈ T_cross) ∧
          (∀ (m : Fin M) (hm : m.val < L.2.length),
            let mp1 : Fin M := ⟨(m.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
            e_in (L.2[m.val]'hm) = L.1[m.val]'m.isLt ∧
            e_out (L.2[m.val]'hm) = L.1[mp1.val]'mp1.isLt) ∧
          Disjoint {e | e ∈ L.1} {e | e ∈ path_edges} ∧
          Disjoint {τ | τ ∈ L.2} {τ | τ ∈ path_tris}) ∧
        (∀ i j : Fin loops.length, i ≠ j →
          Disjoint {e | e ∈ (loops[i.val]'i.isLt).1} {e | e ∈ (loops[j.val]'j.isLt).1} ∧
          Disjoint {τ | τ ∈ (loops[i.val]'i.isLt).2} {τ | τ ∈ (loops[j.val]'j.isLt).2}) ∧
        (∀ τ ∈ T_cross, τ ∈ path_tris ∨ ∃ L ∈ loops, τ ∈ L.2) := by
    intro e_src e_snk hBdryPair hSrcIn hSrcNoOut hSnkNoIn hSnkOut
    have he_src_mem : e_src ∈ E_up := by
      rcases hBdryPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have he_snk_mem : e_snk ∈ E_up := by
      rcases hBdryPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hne_ss : e_src ≠ e_snk := by
      rcases hBdryPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne_bt
      · exact hne_bt.symm
    have hInt_ss : ∀ e ∈ E_up, e ≠ e_src → e ≠ e_snk →
        (∃ τ ∈ T_cross, e_in τ = e) ∧ (∃ τ ∈ T_cross, e_out τ = e) := by
      intro e he h1 h2
      rcases hBdryPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hInt e he h1 h2
      · exact hInt e he h2 h1
    obtain ⟨path_edges, path_tris, E_rem, T_rem, hPE_len2, hPT_len, hPE_nd, hPT_nd,
      hPE_sub, hPT_sub, hPE_0, hPE_end, hPE_step, hErem_nd, hTrem_nd,
      hErem_sub, hDisj_Erem, hTrem_sub, hDisj_Trem, hPart_T, hEnds_rem, hReg_rem⟩ :=
      h_s2 e_snk T_cross.length E_up T_cross e_src rfl hE_nd hT_nd
        he_src_mem he_snk_mem hne_ss hEnds hInInj hOutInj
        hSrcIn hSrcNoOut hSnkNoIn hSnkOut hInt_ss
    have hPair_rem : ∀ τ₁ ∈ T_rem, ∀ τ₂ ∈ T_rem,
        ({e_in τ₁, e_out τ₁} : Set α) = {e_in τ₂, e_out τ₂} → τ₁ = τ₂ :=
      fun τ₁ h₁ τ₂ h₂ hEq => hPairInj τ₁ (hTrem_sub τ₁ h₁) τ₂ (hTrem_sub τ₂ h₂) hEq
    have hIn_rem : ∀ τ₁ ∈ T_rem, ∀ τ₂ ∈ T_rem, e_in τ₁ = e_in τ₂ → τ₁ = τ₂ :=
      fun τ₁ h₁ τ₂ h₂ hEq => hInInj τ₁ (hTrem_sub τ₁ h₁) τ₂ (hTrem_sub τ₂ h₂) hEq
    have hOut_rem : ∀ τ₁ ∈ T_rem, ∀ τ₂ ∈ T_rem, e_out τ₁ = e_out τ₂ → τ₁ = τ₂ :=
      fun τ₁ h₁ τ₂ h₂ hEq => hOutInj τ₁ (hTrem_sub τ₁ h₁) τ₂ (hTrem_sub τ₂ h₂) hEq
    obtain ⟨loops, hLoops_spec, hLoops_disj, hLoops_cov⟩ :=
      h_s3 E_rem T_rem hErem_nd hTrem_nd hEnds_rem hPair_rem hIn_rem hOut_rem hReg_rem
    refine ⟨path_edges, path_tris, loops, hPE_len2, hPT_len, hPE_nd, hPT_nd,
      hPE_sub, hPT_sub, hPE_0, hPE_end, hPE_step, ?_, hLoops_disj, ?_⟩
    · intro L hL
      obtain ⟨h3, hL2M, hNd1, hNd2, hSubE, hSubT, hStep⟩ := hLoops_spec L hL
      refine ⟨h3, hL2M, hNd1, hNd2, ?_, ?_, hStep, ?_, ?_⟩
      · intro e he
        obtain ⟨he_E, hne_src, hne_snk⟩ := hErem_sub e (hSubE e he)
        rcases hBdryPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨he_E, hne_src, hne_snk⟩
        · exact ⟨he_E, hne_snk, hne_src⟩
      · intro τ hτ
        exact hTrem_sub τ (hSubT τ hτ)
      · rw [Set.disjoint_left]
        intro e he_L he_pe
        exact Set.disjoint_left.mp hDisj_Erem (hSubE e he_L) he_pe
      · rw [Set.disjoint_left]
        intro τ hτ_L hτ_pt
        exact Set.disjoint_left.mp hDisj_Trem (hSubT τ hτ_L) hτ_pt
    · intro τ hτ
      rcases hPart_T τ hτ with hInPT | hInRem
      · exact Or.inl hInPT
      · exact Or.inr (hLoops_cov τ hInRem)
  
  rcases h_s1 with ⟨hBotIn, hBotNoOut, hTopNoIn, hTopOut⟩ | ⟨hBotNoIn, hBotOut, hTopIn, hTopNoOut⟩
  · 
    obtain ⟨path_edges, path_tris, loops, hPE_len2, hPT_len, hPE_nd, hPT_nd,
      hPE_sub, hPT_sub, hPE_0, hPE_end, hPE_step, hLoops_spec, hLoops_disj, hPart⟩ :=
      hFromSrcSnk e_bot e_top (Or.inl ⟨rfl, rfl⟩) hBotIn hBotNoOut hTopNoIn hTopOut
    refine ⟨path_edges, path_tris, loops, hPE_len2, hPT_len, hPE_nd, hPT_nd,
      hPE_sub, hPT_sub, hPE_0, hPE_end, ?_, hLoops_spec, hLoops_disj, hPart⟩
    intro i hi0 hi1
    obtain ⟨hIn_i, hOut_i⟩ := hPE_step i hi0 hi1
    rw [hIn_i, hOut_i]
  · 
    obtain ⟨path_edges, path_tris, loops, hPE_len2, hPT_len, hPE_nd, hPT_nd,
      hPE_sub, hPT_sub, hPE_0, hPE_end, hPE_step, hLoops_spec, hLoops_disj, hPart⟩ :=
      hFromSrcSnk e_top e_bot (Or.inr ⟨rfl, rfl⟩) hTopIn hTopNoOut hBotNoIn hBotOut
    refine ⟨path_edges.reverse, path_tris.reverse, loops,
      by simp [hPE_len2], by simp [hPT_len], List.nodup_reverse.mpr hPE_nd,
      List.nodup_reverse.mpr hPT_nd, ?_, ?_, ?_, ?_, ?_, ?_, hLoops_disj, ?_⟩
    · intro e he
      exact hPE_sub e (List.mem_reverse.mp he)
    · intro τ hτ
      exact hPT_sub τ (List.mem_reverse.mp hτ)
    · intro h0
      have hLast : path_edges.length - 1 < path_edges.length := by omega
      calc (path_edges.reverse)[0]'h0
          = path_edges[path_edges.length - 1 - 0]'(by omega) := List.getElem_reverse h0
        _ = path_edges[path_edges.length - 1]'hLast :=
            getElem_eq_of_idx path_edges _ hLast (by omega)
        _ = e_bot := hPE_end hLast
    · intro hL
      have hZero : 0 < path_edges.length := by omega
      calc (path_edges.reverse)[path_edges.reverse.length - 1]'hL
          = path_edges[path_edges.length - 1 - (path_edges.reverse.length - 1)]'(by simp; omega) :=
            List.getElem_reverse hL
        _ = path_edges[0]'hZero :=
            getElem_eq_of_idx path_edges _ hZero (by simp)
        _ = e_top := hPE_0 hZero
    · intro i hi0 hi1
      let K : ℕ := path_edges.length
      have hi_pt : i.val < path_tris.length := by simpa using i.isLt
      let r : ℕ := K - 2 - i.val
      have hr_pt : r < path_tris.length := by dsimp [r, K]; omega
      have hr0 : r < path_edges.length := by dsimp [r, K]; omega
      have hr1 : r + 1 < path_edges.length := by dsimp [r, K]; omega
      have h_tr_eq : (path_tris.reverse)[i.val]'i.isLt = path_tris[r]'hr_pt := by
        calc (path_tris.reverse)[i.val]'i.isLt
            = path_tris[path_tris.length - 1 - i.val]'(by omega) := List.getElem_reverse i.isLt
          _ = path_tris[r]'hr_pt := getElem_eq_of_idx path_tris _ hr_pt (by dsimp [r, K]; omega)
      have h_e0_eq : (path_edges.reverse)[i.val]'hi0 = path_edges[r + 1]'hr1 := by
        calc (path_edges.reverse)[i.val]'hi0
            = path_edges[path_edges.length - 1 - i.val]'(by simp at hi0; omega) :=
              List.getElem_reverse hi0
          _ = path_edges[r + 1]'hr1 :=
              getElem_eq_of_idx path_edges _ hr1 (by simp at hi0; dsimp [r, K]; omega)
      have h_e1_eq : (path_edges.reverse)[i.val + 1]'hi1 = path_edges[r]'hr0 := by
        calc (path_edges.reverse)[i.val + 1]'hi1
            = path_edges[path_edges.length - 1 - (i.val + 1)]'(by simp at hi1; omega) :=
              List.getElem_reverse hi1
          _ = path_edges[r]'hr0 :=
              getElem_eq_of_idx path_edges _ hr0 (by simp at hi1; dsimp [r, K]; omega)
      obtain ⟨hIn_r, hOut_r⟩ := hPE_step ⟨r, hr_pt⟩ hr0 hr1
      rw [h_tr_eq, h_e0_eq, h_e1_eq, hIn_r, hOut_r]
      exact Set.pair_comm (path_edges[r]'hr0) (path_edges[r + 1]'hr1)
    · intro L hL
      obtain ⟨h3, hL2M, hNd1, hNd2, hSubE, hSubT, hStep, hDisj1, hDisj2⟩ := hLoops_spec L hL
      refine ⟨h3, hL2M, hNd1, hNd2, hSubE, hSubT, hStep, ?_, ?_⟩
      · rw [Set.disjoint_left]
        intro e he_L he_rev
        exact Set.disjoint_left.mp hDisj1 he_L (List.mem_reverse.mp he_rev)
      · rw [Set.disjoint_left]
        intro τ hτ_L hτ_rev
        exact Set.disjoint_left.mp hDisj2 hτ_L (List.mem_reverse.mp hτ_rev)
    · intro τ hτ
      rcases hPart τ hτ with hInPT | hInLoops
      · exact Or.inl (List.mem_reverse.mpr hInPT)
      · exact Or.inr hInLoops


theorem spb_ssa_bdry_endpoints_and_collar_split : ∀ (h_tilde h_tilde_inv Ψ Ψ_inv : R3 → R3)
      (c₁ δ_x R_m c_c c_d c_flat : ℝ) (side : Fin 4) (s_k ε t_cut ε₀ : ℝ)
      (S_surf B_bdry : Set R3),
      (∀ x : R3, h_tilde_inv (h_tilde x) = x) →
      0 < c_c → c_c < c₁ → c_d < c₁ → 0 < δ_x →
      pbPrismChartSpec h_tilde h_tilde_inv c₁ δ_x R_m c_c c_d side s_k ε Ψ Ψ_inv c_flat →
      B_bdry = h_tilde '' {x : R3 | |x 0| = c₁ ∧ max (|x 1|) (|x 2|) = R_m} →
      {z : R3 | z ∈ S_surf ∩ (Ψ '' pbPrismDom c₁) ∧ c_c ≤ |(Ψ_inv z) 0|} =
        Ψ '' {u : R3 | c_c ≤ |u 0| ∧ |u 0| ≤ c₁ ∧ u 1 = 0 ∧ |u 2| ≤ 1} →
      t_cut ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4) →
      ε₀ ∈ Set.Ioc (0 : ℝ) (1 / 4) →
      (let t_lo := t_cut - ε₀
       let t_hi := t_cut + ε₀
       let φ_s : ℝ → ℝ × ℝ → R3 := fun s q => Ψ (BraidClosure.mkR3 q.1 q.2 s)
       let Δ_at : ℝ → Set R3 := fun s => φ_s s '' (Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1)
       (∀ s ∈ Set.Icc t_lo t_hi, Set.InjOn (φ_s s) (Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1)) ∧
       φ_s t_cut (-c₁, 0) ∈ B_bdry ∩ Δ_at t_cut ∧
       φ_s t_cut (c₁, 0) ∈ B_bdry ∩ Δ_at t_cut ∧
       (∀ s ∈ Set.Icc t_lo t_hi, ∀ q ∈ Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1,
         φ_s s q ∈ B_bdry → q = (-c₁, 0) ∨ q = (c₁, 0)) ∧
       (∀ e : R3 × R3,
         (∀ s ∈ Set.Icc t_lo t_hi,
           spbEdgePt2D Ψ_inv e s = (-c₁, 0) ∨ spbEdgePt2D Ψ_inv e s = (c₁, 0)) →
         ∀ s ∈ Set.Icc t_lo t_hi, spbEdgePt2D Ψ_inv e s = spbEdgePt2D Ψ_inv e t_cut) ∧
       (∀ s ∈ Set.Icc t_lo t_hi, ∀ (A_s : List (ℝ × ℝ)) (Qs : List (List (ℝ × ℝ))),
         2 ≤ A_s.length →
         (∀ h0 : 0 < A_s.length, A_s[0]'h0 = (-c₁, 0)) →
         (∀ hL : A_s.length - 1 < A_s.length, A_s[A_s.length - 1]'hL = (c₁, 0)) →
         (∀ q ∈ polyChainSet2D A_s ∪ (⋃ Q ∈ Qs, polyEdgeSet2D Q), |q.1| ≤ c₁ ∧ |q.2| < 1) →
         (∀ Q ∈ Qs, Disjoint (polyEdgeSet2D Q) (polyChainSet2D A_s)) →
         S_surf ∩ Δ_at s = φ_s s '' (polyChainSet2D A_s ∪ (⋃ Q ∈ Qs, polyEdgeSet2D Q)) →
         IsPreconnected (polyChainSet2D A_s) ∧
         (c₁, 0) ∈ polyChainSet2D A_s ∧
         (∀ q ∈ polyChainSet2D A_s, |q.1| ≤ c₁ ∧ |q.2| < 1 ∧ (c_c ≤ |q.1| → q.2 = 0)) ∧
         ({q ∈ polyChainSet2D A_s | c_c ≤ |q.1|} =
           {q : ℝ × ℝ | c_c ≤ |q.1| ∧ |q.1| ≤ c₁ ∧ q.2 = 0}) ∧
         (∀ Q ∈ Qs, ∀ q ∈ polyEdgeSet2D Q, |q.1| < c_c ∧ |q.2| < 1))) :=
by
  intro h_tilde h_tilde_inv Ψ Ψ_inv c₁ δ_x R_m c_c c_d c_flat side s_k ε t_cut ε₀ S_surf B_bdry
    hLeft_ht hcc_pos hcc_lt_c1 hcd_lt_c1 hδ_pos hChart hBdry hPrismCol ht_cut hε₀
    t_lo t_hi φ_s Δ_at
  have hc₁_pos : 0 < c₁ := lt_trans hcc_pos hcc_lt_c1
  have hMkR3_0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := by
    intro a b c; simp [BraidClosure.mkR3]
  have hMkR3_1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := by
    intro a b c; simp [BraidClosure.mkR3]
  have hMkR3_2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := by
    intro a b c; simp [BraidClosure.mkR3]
  have ⟨_, hcflat_lt_cd, hPL_Ψ, _, hDom_in_box, _, hLe_cflat_Ψ, hCol_Ψ, _, _⟩ := hChart
  obtain ⟨_, _, _, _, hLeft_Ψ, _⟩ := hPL_Ψ
  have hSub_dom_ext : pbPrismDom c₁ ⊆ pbPrismExtDom c₁ δ_x := by
    rintro u ⟨hu0, hu1, hu2⟩
    exact ⟨by linarith, hu1, hu2⟩
  have hInj_Ψ : Set.InjOn Ψ (pbPrismExtDom c₁ δ_x) := by
    intro u₁ hu₁ u₂ hu₂ hEq
    calc u₁ = Ψ_inv (Ψ u₁) := (hLeft_Ψ u₁ hu₁).symm
      _ = Ψ_inv (Ψ u₂) := by rw [hEq]
      _ = u₂ := hLeft_Ψ u₂ hu₂
  have ht_cut_mem : t_cut ∈ Set.Icc t_lo t_hi :=
    ⟨by dsimp [t_lo]; linarith [hε₀.1], by dsimp [t_hi]; linarith [hε₀.1]⟩
  have hs_abs_le : ∀ s ∈ Set.Icc t_lo t_hi, |s| ≤ 1 := by
    rintro s ⟨hs_lo, hs_hi⟩
    dsimp [t_lo, t_hi] at hs_lo hs_hi
    exact abs_le.mpr ⟨by linarith [ht_cut.1, hε₀.2], by linarith [ht_cut.2, hε₀.2]⟩
  have hLift_in_dom : ∀ s ∈ Set.Icc t_lo t_hi,
      ∀ q ∈ Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1,
      BraidClosure.mkR3 q.1 q.2 s ∈ pbPrismDom c₁ := by
    rintro s hs ⟨q₁, q₂⟩ ⟨hq₁, hq₂⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hMkR3_0]; exact abs_le.mpr hq₁
    · rw [hMkR3_1]; exact abs_le.mpr hq₂
    · rw [hMkR3_2]; exact hs_abs_le s hs
  have hInj_φ : ∀ s ∈ Set.Icc t_lo t_hi,
      Set.InjOn (φ_s s) (Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1) := by
    intro s hs q hq q' hq' hEq
    have hu : BraidClosure.mkR3 q.1 q.2 s ∈ pbPrismExtDom c₁ δ_x :=
      hSub_dom_ext (hLift_in_dom s hs q hq)
    have hu' : BraidClosure.mkR3 q'.1 q'.2 s ∈ pbPrismExtDom c₁ δ_x :=
      hSub_dom_ext (hLift_in_dom s hs q' hq')
    have hu_eq : BraidClosure.mkR3 q.1 q.2 s = BraidClosure.mkR3 q'.1 q'.2 s :=
      hInj_Ψ hu hu' hEq
    have h1 : q.1 = q'.1 := by
      have := congrArg (fun x : R3 => x 0) hu_eq
      simpa only [hMkR3_0] using this
    have h2 : q.2 = q'.2 := by
      have := congrArg (fun x : R3 => x 1) hu_eq
      simpa only [hMkR3_1] using this
    exact Prod.ext h1 h2
  have hEnd_bdry : ∀ σ : ℝ, |σ| = c₁ → φ_s t_cut (σ, 0) ∈ B_bdry ∩ Δ_at t_cut := by
    intro σ hσ
    have hq_rect : (σ, (0 : ℝ)) ∈ Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1 :=
      ⟨abs_le.mp (le_of_eq hσ), by rw [Set.mem_Icc]; norm_num⟩
    refine ⟨?_, ⟨(σ, 0), hq_rect, rfl⟩⟩
    let u : R3 := BraidClosure.mkR3 σ 0 t_cut
    have hu_dom : u ∈ pbPrismDom c₁ := hLift_in_dom t_cut ht_cut_mem (σ, 0) hq_rect
    have hu_cc : c_c ≤ |u 0| := by
      dsimp [u]; rw [hMkR3_0, hσ]; exact le_of_lt hcc_lt_c1
    obtain ⟨hu0_eq, hmax_iff⟩ := hCol_Ψ u hu_dom hu_cc
    rcases hDom_in_box ⟨u, hu_dom, rfl⟩ with ⟨v, _, hv_eq⟩
    have hv_inv : h_tilde_inv (Ψ u) = v := by rw [← hv_eq, hLeft_ht]
    have hv0_abs : |v 0| = c₁ := by
      have hv0 : v 0 = σ := by rw [← hv_inv, hu0_eq]; exact hMkR3_0 σ 0 t_cut
      rw [hv0, hσ]
    have hv_max : max (|v 1|) (|v 2|) = R_m := by
      rw [← hv_inv]
      exact hmax_iff.mpr (hMkR3_1 σ 0 t_cut)
    rw [hBdry]
    exact ⟨v, ⟨hv0_abs, hv_max⟩, hv_eq⟩
  have hBdry_loc : ∀ s ∈ Set.Icc t_lo t_hi,
      ∀ q ∈ Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1,
      φ_s s q ∈ B_bdry → q = (-c₁, 0) ∨ q = (c₁, 0) := by
    intro s hs q hq hMem
    let u : R3 := BraidClosure.mkR3 q.1 q.2 s
    have hu_dom : u ∈ pbPrismDom c₁ := hLift_in_dom s hs q hq
    have hu_ext : u ∈ pbPrismExtDom c₁ δ_x := hSub_dom_ext hu_dom
    rw [hBdry] at hMem
    rcases hMem with ⟨x, ⟨hx0_abs, hx_max⟩, hx_eq⟩
    have hx_inv : h_tilde_inv (Ψ u) = x := by
      dsimp [u]
      change h_tilde_inv (φ_s s q) = x
      rw [← hx_eq, hLeft_ht]
    have hu_cc : c_c ≤ |u 0| := by
      by_contra hNot
      have hle : |u 0| ≤ c_c := by linarith
      have hflat : |(h_tilde_inv (Ψ u)) 0| ≤ c_flat := hLe_cflat_Ψ u hu_ext hle
      rw [hx_inv, hx0_abs] at hflat
      linarith [hcflat_lt_cd, hcd_lt_c1]
    obtain ⟨hu0_eq, hmax_iff⟩ := hCol_Ψ u hu_dom hu_cc
    have hq1_abs : |q.1| = c₁ := by
      have hq1_eq : q.1 = x 0 := by
        calc q.1 = u 0 := (hMkR3_0 q.1 q.2 s).symm
          _ = (h_tilde_inv (Ψ u)) 0 := hu0_eq.symm
          _ = x 0 := by rw [hx_inv]
      rw [hq1_eq, hx0_abs]
    have hq2_zero : q.2 = 0 := by
      have hu1_zero : u 1 = 0 := by
        apply hmax_iff.mp
        rwa [hx_inv]
      calc q.2 = u 1 := (hMkR3_1 q.1 q.2 s).symm
        _ = 0 := hu1_zero
    rcases (abs_eq (le_of_lt hc₁_pos)).mp hq1_abs with hq1_pos | hq1_neg
    · exact Or.inr (Prod.ext hq1_pos hq2_zero)
    · exact Or.inl (Prod.ext hq1_neg hq2_zero)
  have hEdge_const : ∀ e : R3 × R3,
      (∀ s ∈ Set.Icc t_lo t_hi,
        spbEdgePt2D Ψ_inv e s = (-c₁, 0) ∨ spbEdgePt2D Ψ_inv e s = (c₁, 0)) →
      ∀ s ∈ Set.Icc t_lo t_hi, spbEdgePt2D Ψ_inv e s = spbEdgePt2D Ψ_inv e t_cut := by
    intro e hEnds s hs
    let s_mid : ℝ := (s + t_cut) / 2
    have hmid_mem : s_mid ∈ Set.Icc t_lo t_hi :=
      ⟨by dsimp [s_mid]; linarith [hs.1, ht_cut_mem.1],
       by dsimp [s_mid]; linarith [hs.2, ht_cut_mem.2]⟩
    have hMid_fst :
        (spbEdgePt2D Ψ_inv e s_mid).1 =
          ((spbEdgePt2D Ψ_inv e s).1 + (spbEdgePt2D Ψ_inv e t_cut).1) / 2 := by
      dsimp [s_mid]
      simp only [spbEdgePt2D, spbEdgeLam, smul_eq_mul,
        PiLp.add_apply, PiLp.smul_apply, div_eq_mul_inv]
      ring
    rcases hEnds s hs with hs_neg | hs_pos <;>
    rcases hEnds t_cut ht_cut_mem with ht_neg | ht_pos
    · rw [hs_neg, ht_neg]
    · exfalso
      rcases hEnds s_mid hmid_mem with hm_neg | hm_pos
      · have hm1 : (spbEdgePt2D Ψ_inv e s_mid).1 = -c₁ := congrArg Prod.fst hm_neg
        have hs1 : (spbEdgePt2D Ψ_inv e s).1 = -c₁ := congrArg Prod.fst hs_neg
        have ht1 : (spbEdgePt2D Ψ_inv e t_cut).1 = c₁ := congrArg Prod.fst ht_pos
        linarith
      · have hm1 : (spbEdgePt2D Ψ_inv e s_mid).1 = c₁ := congrArg Prod.fst hm_pos
        have hs1 : (spbEdgePt2D Ψ_inv e s).1 = -c₁ := congrArg Prod.fst hs_neg
        have ht1 : (spbEdgePt2D Ψ_inv e t_cut).1 = c₁ := congrArg Prod.fst ht_pos
        linarith
    · exfalso
      rcases hEnds s_mid hmid_mem with hm_neg | hm_pos
      · have hm1 : (spbEdgePt2D Ψ_inv e s_mid).1 = -c₁ := congrArg Prod.fst hm_neg
        have hs1 : (spbEdgePt2D Ψ_inv e s).1 = c₁ := congrArg Prod.fst hs_pos
        have ht1 : (spbEdgePt2D Ψ_inv e t_cut).1 = -c₁ := congrArg Prod.fst ht_neg
        linarith
      · have hm1 : (spbEdgePt2D Ψ_inv e s_mid).1 = c₁ := congrArg Prod.fst hm_pos
        have hs1 : (spbEdgePt2D Ψ_inv e s).1 = c₁ := congrArg Prod.fst hs_pos
        have ht1 : (spbEdgePt2D Ψ_inv e t_cut).1 = -c₁ := congrArg Prod.fst ht_neg
        linarith
    · rw [hs_pos, ht_pos]
  refine ⟨hInj_φ,
    hEnd_bdry (-c₁) (by rw [abs_neg, abs_of_pos hc₁_pos]),
    hEnd_bdry c₁ (abs_of_pos hc₁_pos),
    hBdry_loc,
    hEdge_const,
    ?_⟩
  intro s hs A_s Qs hLen hA0 hAL hStrip hDisj_Qs hSlice
  let T : Set (ℝ × ℝ) := polyChainSet2D A_s
  let T' : Set (ℝ × ℝ) := ⋃ Q ∈ Qs, polyEdgeSet2D Q
  let m : ℕ := A_s.length - 1
  have hm_pos : 0 < m := by dsimp [m]; omega
  let seg_i : Fin m → Set (ℝ × ℝ) := fun i =>
    segment ℝ (A_s[i.val]'(by have := i.isLt; dsimp [m] at this; omega))
      (A_s[i.val + 1]'(by have := i.isLt; dsimp [m] at this; omega))
  have hT_eq_iUnion : T = ⋃ i : Fin m, seg_i i := by
    ext x; simp [T, polyChainSet2D, seg_i, m]
  have h0_lt_len : 0 < A_s.length := by omega
  have hMem_left : (-c₁, (0 : ℝ)) ∈ T := by
    rw [hT_eq_iUnion, Set.mem_iUnion]
    refine ⟨⟨0, hm_pos⟩, ?_⟩
    dsimp [seg_i]
    rw [hA0 h0_lt_len]
    exact left_mem_segment ℝ _ _
  let P_pref : ℕ → Set (ℝ × ℝ) := fun k => ⋃ (i : Fin m) (_ : i.val ≤ k), seg_i i
  have hPref_ind : ∀ k : ℕ, ∀ hk : k < m,
      IsPreconnected (P_pref k) ∧
      A_s[k + 1]'(by dsimp [m] at hk; omega) ∈ P_pref k := by
    intro k
    induction k with
    | zero =>
      intro hk0
      have hP0 : P_pref 0 = seg_i ⟨0, hk0⟩ := by
        ext x
        simp only [P_pref, Set.mem_iUnion]
        constructor
        · rintro ⟨i, hi, hx⟩
          have hi_val : i.val = 0 := by omega
          have hi0 : i = ⟨0, hk0⟩ := Fin.ext hi_val
          rwa [← hi0]
        · intro hx
          exact ⟨⟨0, hk0⟩, le_rfl, hx⟩
      rw [hP0]
      exact ⟨(convex_segment _ _).isPreconnected, right_mem_segment ℝ _ _⟩
    | succ k ih =>
      intro hk1
      have hk : k < m := by omega
      obtain ⟨hPre_k, hMem_k⟩ := ih hk
      have hPk1 : P_pref (k + 1) = P_pref k ∪ seg_i ⟨k + 1, hk1⟩ := by
        ext x
        simp only [P_pref, Set.mem_iUnion, Set.mem_union]
        constructor
        · rintro ⟨i, hi, hx⟩
          have hSplit : i.val ≤ k ∨ i.val = k + 1 := by omega
          rcases hSplit with hle | heq
          · exact Or.inl ⟨i, hle, hx⟩
          · have hi_eq : i = ⟨k + 1, hk1⟩ := Fin.ext heq
            rw [hi_eq] at hx
            exact Or.inr hx
        · rintro (⟨i, hi, hx⟩ | hx)
          · exact ⟨i, by omega, hx⟩
          · exact ⟨⟨k + 1, hk1⟩, le_rfl, hx⟩
      rw [hPk1]
      have hMem_seg_left : A_s[k + 1]'(by dsimp [m] at hk1; omega) ∈ seg_i ⟨k + 1, hk1⟩ :=
        left_mem_segment ℝ _ _
      have hPre_seg : IsPreconnected (seg_i ⟨k + 1, hk1⟩) :=
        (convex_segment _ _).isPreconnected
      refine ⟨hPre_k.union _ hMem_k hMem_seg_left hPre_seg, ?_⟩
      exact Or.inr (right_mem_segment ℝ _ _)
  have hm1_lt : m - 1 < m := by dsimp [m]; omega
  have hPm1_eq_T : P_pref (m - 1) = T := by
    rw [hT_eq_iUnion]
    ext x
    simp only [P_pref, Set.mem_iUnion]
    constructor
    · rintro ⟨i, _, hx⟩
      exact ⟨i, hx⟩
    · rintro ⟨i, hx⟩
      exact ⟨i, by have := i.isLt; omega, hx⟩
  obtain ⟨hPre_Pm1, hMem_Pm1⟩ := hPref_ind (m - 1) hm1_lt
  have hPre_T : IsPreconnected T := by rwa [hPm1_eq_T] at hPre_Pm1
  have hMem_right : (c₁, (0 : ℝ)) ∈ T := by
    rw [hPm1_eq_T] at hMem_Pm1
    have hIdx : m - 1 + 1 = A_s.length - 1 := by dsimp [m]; omega
    have hL_lt : A_s.length - 1 < A_s.length := by omega
    simp only [hIdx] at hMem_Pm1
    rwa [hAL hL_lt] at hMem_Pm1
  have hCol_2D : {q : ℝ × ℝ | q ∈ T ∪ T' ∧ c_c ≤ |q.1|} =
      {q : ℝ × ℝ | c_c ≤ |q.1| ∧ |q.1| ≤ c₁ ∧ q.2 = 0} := by
    ext q
    simp only [Set.mem_setOf]
    constructor
    · rintro ⟨hq_mem, hq_cc⟩
      obtain ⟨hq1_le, hq2_lt⟩ := hStrip q hq_mem
      have hq_rect : q ∈ Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1 :=
        ⟨abs_le.mp hq1_le, abs_le.mp (le_of_lt hq2_lt)⟩
      let u : R3 := BraidClosure.mkR3 q.1 q.2 s
      have hu_dom : u ∈ pbPrismDom c₁ := hLift_in_dom s hs q hq_rect
      have hu_ext : u ∈ pbPrismExtDom c₁ δ_x := hSub_dom_ext hu_dom
      have hz_inter : φ_s s q ∈ S_surf ∩ Δ_at s := by
        rw [hSlice]
        exact ⟨q, hq_mem, rfl⟩
      have hz_col : φ_s s q ∈ {z : R3 | z ∈ S_surf ∩ (Ψ '' pbPrismDom c₁) ∧ c_c ≤ |(Ψ_inv z) 0|} := by
        refine ⟨⟨hz_inter.1, ⟨u, hu_dom, rfl⟩⟩, ?_⟩
        change c_c ≤ |(Ψ_inv (Ψ u)) 0|
        rw [hLeft_Ψ u hu_ext, hMkR3_0]
        exact hq_cc
      rw [hPrismCol] at hz_col
      rcases hz_col with ⟨u', ⟨_, hu'0_hi, hu'1_zero, hu'2_le⟩, hu'_eq⟩
      have hu'_dom : u' ∈ pbPrismDom c₁ :=
        ⟨hu'0_hi, by rw [hu'1_zero]; norm_num, hu'2_le⟩
      have hu'_ext : u' ∈ pbPrismExtDom c₁ δ_x := hSub_dom_ext hu'_dom
      have hu'_eq_u : u' = u := hInj_Ψ hu'_ext hu_ext hu'_eq
      have hq2_zero : q.2 = 0 := by
        calc q.2 = u 1 := (hMkR3_1 q.1 q.2 s).symm
          _ = u' 1 := by rw [hu'_eq_u]
          _ = 0 := hu'1_zero
      exact ⟨hq_cc, hq1_le, hq2_zero⟩
    · rintro ⟨hq_cc, hq1_le, hq2_zero⟩
      have hq_rect : q ∈ Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1 :=
        ⟨abs_le.mp hq1_le, by rw [hq2_zero, Set.mem_Icc]; norm_num⟩
      let u : R3 := BraidClosure.mkR3 q.1 q.2 s
      have hz_rhs : φ_s s q ∈ Ψ '' {u : R3 | c_c ≤ |u 0| ∧ |u 0| ≤ c₁ ∧ u 1 = 0 ∧ |u 2| ≤ 1} := by
        refine ⟨u, ⟨?_, ?_, ?_, ?_⟩, rfl⟩
        · dsimp [u]; rw [hMkR3_0]; exact hq_cc
        · dsimp [u]; rw [hMkR3_0]; exact hq1_le
        · dsimp [u]; rw [hMkR3_1]; exact hq2_zero
        · dsimp [u]; rw [hMkR3_2]; exact hs_abs_le s hs
      rw [← hPrismCol] at hz_rhs
      have hz_inter : φ_s s q ∈ S_surf ∩ Δ_at s :=
        ⟨hz_rhs.1.1, ⟨q, hq_rect, rfl⟩⟩
      rw [hSlice] at hz_inter
      rcases hz_inter with ⟨q', hq'_mem, hq'_eq⟩
      obtain ⟨hq'1_le, hq'2_lt⟩ := hStrip q' hq'_mem
      have hq'_rect : q' ∈ Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1 :=
        ⟨abs_le.mp hq'1_le, abs_le.mp (le_of_lt hq'2_lt)⟩
      have hq'_eq_q : q' = q := hInj_φ s hs hq'_rect hq_rect hq'_eq
      rw [← hq'_eq_q]
      exact ⟨hq'_mem, by rw [hq'_eq_q]; exact hq_cc⟩
  have hClosed_seg : ∀ a b : ℝ × ℝ, IsClosed (segment ℝ a b) := by
    intro a b
    rw [← convexHull_pair a b]
    exact (((Set.finite_singleton b).insert a).isCompact_convexHull ℝ).isClosed
  have hClosed_T : IsClosed T := by
    rw [hT_eq_iUnion]
    exact isClosed_iUnion_of_finite fun i => hClosed_seg _ _
  have hClosed_edge : ∀ Q : List (ℝ × ℝ), IsClosed (polyEdgeSet2D Q) := by
    intro Q
    unfold polyEdgeSet2D
    exact isClosed_iUnion_of_finite fun i => hClosed_seg _ _
  have hClosed_list : ∀ L : List (List (ℝ × ℝ)), IsClosed (⋃ Q ∈ L, polyEdgeSet2D Q) := by
    intro L
    induction L with
    | nil =>
      have hEq : (⋃ Q ∈ ([] : List (List (ℝ × ℝ))), polyEdgeSet2D Q) = ∅ := by simp
      rw [hEq]
      exact isClosed_empty
    | cons Q₀ Qs' ih =>
      have hEq : (⋃ Q ∈ Q₀ :: Qs', polyEdgeSet2D Q) =
          polyEdgeSet2D Q₀ ∪ ⋃ Q ∈ Qs', polyEdgeSet2D Q := by
        ext x; simp [List.mem_cons]
      rw [hEq]
      exact (hClosed_edge Q₀).union ih
  have hClosed_T' : IsClosed T' := hClosed_list Qs
  have hDisj_TT' : Disjoint T T' := by
    rw [Set.disjoint_left]
    intro x hxT hxT'
    dsimp [T'] at hxT'
    simp only [Set.mem_iUnion] at hxT'
    rcases hxT' with ⟨Q, hQ, hxQ⟩
    exact Set.disjoint_left.mp (hDisj_Qs Q hQ) hxQ hxT
  have hClosedDichot2D : ∀ {S A B : Set (ℝ × ℝ)},
      IsPreconnected S → IsClosed A → IsClosed B → Disjoint A B →
      S ⊆ A ∪ B → (S ∩ A).Nonempty → S ⊆ A := by
    intro S A B hPre hCA hCB hDisj hSub hNeA x hx
    by_contra hxA
    have hxB : x ∈ B := (hSub hx).resolve_left hxA
    obtain ⟨y, _, hyAB⟩ := isPreconnected_closed_iff.mp hPre A B hCA hCB hSub hNeA ⟨x, hx, hxB⟩
    exact Set.disjoint_left.mp hDisj hyAB.1 hyAB.2
  let C_minus : Set (ℝ × ℝ) := Set.Icc (-c₁) (-c_c) ×ˢ ({0} : Set ℝ)
  let C_plus : Set (ℝ × ℝ) := Set.Icc c_c c₁ ×ˢ ({0} : Set ℝ)
  have hPre_Cminus : IsPreconnected C_minus :=
    ((convex_Icc (-c₁) (-c_c)).prod (convex_singleton (0 : ℝ))).isPreconnected
  have hPre_Cplus : IsPreconnected C_plus :=
    ((convex_Icc c_c c₁).prod (convex_singleton (0 : ℝ))).isPreconnected
  have hCol_eq_union : {q : ℝ × ℝ | c_c ≤ |q.1| ∧ |q.1| ≤ c₁ ∧ q.2 = 0} = C_minus ∪ C_plus := by
    ext ⟨q₁, q₂⟩
    simp only [C_minus, C_plus, Set.mem_setOf, Set.mem_union, Set.mem_prod,
      Set.mem_Icc, Set.mem_singleton_iff, le_abs, abs_le]
    constructor
    · rintro ⟨hcc | hcc_neg, ⟨hlo, hhi⟩, hq2⟩
      · exact Or.inr ⟨⟨hcc, hhi⟩, hq2⟩
      · exact Or.inl ⟨⟨hlo, by linarith⟩, hq2⟩
    · rintro (⟨⟨hlo, hhi⟩, hq2⟩ | ⟨⟨hlo, hhi⟩, hq2⟩)
      · exact ⟨Or.inr (by linarith), ⟨hlo, by linarith⟩, hq2⟩
      · exact ⟨Or.inl hlo, ⟨by linarith, hhi⟩, hq2⟩
  have hUnion_sub : C_minus ∪ C_plus ⊆ T ∪ T' := by
    intro q hq
    rw [← hCol_eq_union, ← hCol_2D] at hq
    exact hq.1
  have hCminus_sub_T : C_minus ⊆ T := by
    refine hClosedDichot2D hPre_Cminus hClosed_T hClosed_T' hDisj_TT'
      (Set.Subset.trans Set.subset_union_left hUnion_sub) ?_
    refine ⟨(-c₁, 0), ?_, hMem_left⟩
    exact ⟨⟨le_rfl, by linarith⟩, rfl⟩
  have hCplus_sub_T : C_plus ⊆ T := by
    refine hClosedDichot2D hPre_Cplus hClosed_T hClosed_T' hDisj_TT'
      (Set.Subset.trans Set.subset_union_right hUnion_sub) ?_
    refine ⟨(c₁, 0), ?_, hMem_right⟩
    exact ⟨⟨le_of_lt hcc_lt_c1, le_rfl⟩, rfl⟩
  have hCol_sub_T : {q : ℝ × ℝ | c_c ≤ |q.1| ∧ |q.1| ≤ c₁ ∧ q.2 = 0} ⊆ T := by
    rw [hCol_eq_union]
    exact Set.union_subset hCminus_sub_T hCplus_sub_T
  refine ⟨hPre_T, hMem_right, ?_, ?_, ?_⟩
  · intro q hqT
    obtain ⟨hq1, hq2⟩ := hStrip q (Or.inl hqT)
    refine ⟨hq1, hq2, fun hq_cc => ?_⟩
    have hq_col : q ∈ {p : ℝ × ℝ | p ∈ T ∪ T' ∧ c_c ≤ |p.1|} := ⟨Or.inl hqT, hq_cc⟩
    rw [hCol_2D] at hq_col
    exact hq_col.2.2
  · ext q
    simp only [Set.mem_setOf]
    constructor
    · rintro ⟨hqT, hq_cc⟩
      have hq_col : q ∈ {p : ℝ × ℝ | p ∈ T ∪ T' ∧ c_c ≤ |p.1|} := ⟨Or.inl hqT, hq_cc⟩
      rwa [hCol_2D] at hq_col
    · intro hq_rhs
      exact ⟨hCol_sub_T hq_rhs, hq_rhs.1⟩
  · intro Q hQ q hqQ
    have hqT' : q ∈ T' := by
      dsimp [T']
      rw [Set.mem_iUnion]; refine ⟨Q, ?_⟩
      rw [Set.mem_iUnion]; exact ⟨hQ, hqQ⟩
    obtain ⟨_, hq2⟩ := hStrip q (Or.inr hqT')
    refine ⟨?_, hq2⟩
    by_contra hNot
    have hq_cc : c_c ≤ |q.1| := by linarith
    have hq_col : q ∈ {p : ℝ × ℝ | p ∈ T ∪ T' ∧ c_c ≤ |p.1|} := ⟨Or.inr hqT', hq_cc⟩
    rw [hCol_2D] at hq_col
    have hqT : q ∈ T := hCol_sub_T hq_col
    exact Set.disjoint_left.mp hDisj_TT' hqT hqT'


theorem spb_ssa_nodup_arc_and_loops_simple_2d : ∀ (α : Type) (E_up arc_edges : List α) (cyc_list : List (List α))
      (P : α → ℝ × ℝ) (IsChord : α → α → Prop),
      Set.InjOn P {e | e ∈ E_up} →
      (∀ a₁ b₁ a₂ b₂ : α, IsChord a₁ b₁ → IsChord a₂ b₂ →
        ({a₁, b₁} : Set α) ≠ {a₂, b₂} →
        ∀ q ∈ segment ℝ (P a₁) (P b₁) ∩ segment ℝ (P a₂) (P b₂),
          ∃ e_sh ∈ ({a₁, b₁} : Set α) ∩ {a₂, b₂}, q = P e_sh) →
      2 ≤ arc_edges.length →
      arc_edges.Nodup →
      (∀ e ∈ arc_edges, e ∈ E_up) →
      (∀ i : Fin (arc_edges.length - 1),
        IsChord (arc_edges[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
                (arc_edges[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))) →
      (∀ C ∈ cyc_list,
        3 ≤ C.length ∧
        C.Nodup ∧
        (∀ e ∈ C, e ∈ E_up) ∧
        (∀ m : Fin C.length,
          IsChord (C[m.val]'m.isLt)
                  (C[(m.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)))) ∧
        Disjoint {e | e ∈ C} {e | e ∈ arc_edges}) →
      (∀ i j : Fin cyc_list.length, i ≠ j →
        Disjoint {e | e ∈ cyc_list[i.val]'i.isLt} {e | e ∈ cyc_list[j.val]'j.isLt}) →
      pbSimplePolyArc2D (arc_edges.map P) ∧
      (∀ C ∈ cyc_list,
        IsSimplePoly2D (C.map P) ∧
        Disjoint (polyEdgeSet2D (C.map P)) (polyChainSet2D (arc_edges.map P))) ∧
      (∀ i j : Fin cyc_list.length, i ≠ j →
        Disjoint (polyEdgeSet2D ((cyc_list[i.val]'i.isLt).map P))
                 (polyEdgeSet2D ((cyc_list[j.val]'j.isLt).map P))) :=
by
  intro α E_up arc_edges cyc_list P IsChord
    hInjP hChord hArcLen hArcNodup hArcSubE hArcChord hCyc hCycDisj
  have hMapMod : ∀ (L : List α) (num : ℕ)
      (h₁ : num % (L.map P).length < (L.map P).length)
      (h₂ : num % L.length < L.length),
      (L.map P)[num % (L.map P).length]'h₁ = P (L[num % L.length]'h₂) := by
    intro L num h₁ h₂
    rw [List.getElem_map]
    congr 2
    rw [List.length_map]
  have hInj_ne : ∀ {a b : α}, a ∈ E_up → b ∈ E_up → a ≠ b → P a ≠ P b := by
    intro a b ha hb hab hEq
    exact hab (hInjP ha hb hEq)
  have hChord_adj : ∀ {a b c : α},
      IsChord a b → IsChord b c → a ≠ b → a ≠ c →
      segment ℝ (P a) (P b) ∩ segment ℝ (P b) (P c) ⊆ {P b} := by
    intro a b c hCab hCbc hab hac
    have hNePair : ({a, b} : Set α) ≠ {b, c} := by
      intro hEq
      have ha_mem : a ∈ ({a, b} : Set α) := Set.mem_insert a {b}
      rw [hEq] at ha_mem
      rcases Set.mem_insert_iff.mp ha_mem with hab' | ha_sing
      · exact hab hab'
      · exact hac (Set.mem_singleton_iff.mp ha_sing)
    intro q hq
    obtain ⟨e_sh, ⟨he1, he2⟩, rfl⟩ := hChord a b b c hCab hCbc hNePair q hq
    rcases Set.mem_insert_iff.mp he1 with he_a | he_b
    · rw [he_a] at he2
      rcases Set.mem_insert_iff.mp he2 with hab' | hac'
      · exact (hab hab').elim
      · exact (hac (Set.mem_singleton_iff.mp hac')).elim
    · rw [Set.mem_singleton_iff.mp he_b]
      exact Set.mem_singleton (P b)
  have hChord_disj : ∀ {a₁ b₁ a₂ b₂ : α},
      IsChord a₁ b₁ → IsChord a₂ b₂ →
      (∀ x : α, (x = a₁ ∨ x = b₁) → (x = a₂ ∨ x = b₂) → False) →
      Disjoint (segment ℝ (P a₁) (P b₁)) (segment ℝ (P a₂) (P b₂)) := by
    intro a₁ b₁ a₂ b₂ hC1 hC2 hDisjV
    have hNePair : ({a₁, b₁} : Set α) ≠ {a₂, b₂} := by
      intro hEq
      have ha_mem : a₁ ∈ ({a₁, b₁} : Set α) := Set.mem_insert a₁ {b₁}
      rw [hEq] at ha_mem
      have ha2 : a₁ = a₂ ∨ a₁ = b₂ := by
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using ha_mem
      exact hDisjV a₁ (Or.inl rfl) ha2
    rw [Set.disjoint_left]
    intro q hq1 hq2
    obtain ⟨e_sh, ⟨he1, he2⟩, _⟩ := hChord a₁ b₁ a₂ b₂ hC1 hC2 hNePair q ⟨hq1, hq2⟩
    have h1 : e_sh = a₁ ∨ e_sh = b₁ := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using he1
    have h2 : e_sh = a₂ ∨ e_sh = b₂ := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using he2
    exact hDisjV e_sh h1 h2
  have hMod_adj_ne : ∀ {M : ℕ}, 3 ≤ M → ∀ k : ℕ, k < M →
      k ≠ (k + 1) % M ∧ k ≠ (k + 2) % M := by
    intro M hM3 k hk
    by_cases h2 : k + 2 < M
    · rw [Nat.mod_eq_of_lt (by omega : k + 1 < M), Nat.mod_eq_of_lt h2]
      omega
    · by_cases h2eq : k + 2 = M
      · rw [Nat.mod_eq_of_lt (by omega : k + 1 < M), h2eq, Nat.mod_self]
        omega
      · have hk1 : k + 1 = M := by omega
        have hk2 : k + 2 = 1 + M := by omega
        have hmod1 : (k + 1) % M = 0 := by
          rw [hk1, Nat.mod_self]
        have hmod2 : (k + 2) % M = 1 := by
          rw [hk2, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < M), Nat.mod_self,
              Nat.add_zero, Nat.mod_eq_of_lt (by omega : 1 < M)]
        rw [hmod1, hmod2]
        omega
  have hMod_succ_inj : ∀ {M : ℕ}, 3 ≤ M → ∀ i j : ℕ, i < M → j < M →
      (i + 1) % M = (j + 1) % M → i = j := by
    intro M _ i j hi hj hEq
    by_cases hi1 : i + 1 < M <;> by_cases hj1 : j + 1 < M
    · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at hEq
      omega
    · have hjM : j + 1 = M := by omega
      rw [Nat.mod_eq_of_lt hi1, hjM, Nat.mod_self] at hEq
      omega
    · have hiM : i + 1 = M := by omega
      rw [hiM, Nat.mod_self, Nat.mod_eq_of_lt hj1] at hEq
      omega
    · omega
  refine ⟨?_, ?_, ?_⟩
  · unfold pbSimplePolyArc2D
    have hLenA : (arc_edges.map P).length = arc_edges.length := List.length_map P
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hLenA]
      exact hArcLen
    · intro i
      have hi0 : i.val < arc_edges.length := by omega
      have hi1 : i.val + 1 < arc_edges.length := by omega
      simp only [List.getElem_map]
      refine hInj_ne (hArcSubE _ (List.getElem_mem hi0)) (hArcSubE _ (List.getElem_mem hi1)) ?_
      intro hEq
      have := hArcNodup.getElem_inj_iff.mp hEq
      omega
    · intro i j hij
      have hi_lt : i.val < arc_edges.length - 1 := by omega
      have hj_lt : j.val < arc_edges.length - 1 := by omega
      have hi0 : i.val < arc_edges.length := by omega
      have hi1 : i.val + 1 < arc_edges.length := by omega
      have hj0 : j.val < arc_edges.length := by omega
      have hj1 : j.val + 1 < arc_edges.length := by omega
      simp only [List.getElem_map]
      have hbj : arc_edges[j.val]'hj0 = arc_edges[i.val + 1]'hi1 := by
        simp only [← hij]
      rw [hbj]
      have hCab : IsChord (arc_edges[i.val]'hi0) (arc_edges[i.val + 1]'hi1) :=
        hArcChord ⟨i.val, hi_lt⟩
      have hCbc : IsChord (arc_edges[i.val + 1]'hi1) (arc_edges[j.val + 1]'hj1) := by
        rw [← hbj]
        exact hArcChord ⟨j.val, hj_lt⟩
      have hab : arc_edges[i.val]'hi0 ≠ arc_edges[i.val + 1]'hi1 := by
        intro hEq
        have := hArcNodup.getElem_inj_iff.mp hEq
        omega
      have hac : arc_edges[i.val]'hi0 ≠ arc_edges[j.val + 1]'hj1 := by
        intro hEq
        have := hArcNodup.getElem_inj_iff.mp hEq
        omega
      exact hChord_adj hCab hCbc hab hac
    · intro i j hij2
      have hi_lt : i.val < arc_edges.length - 1 := by omega
      have hj_lt : j.val < arc_edges.length - 1 := by omega
      simp only [List.getElem_map]
      refine hChord_disj (hArcChord ⟨i.val, hi_lt⟩) (hArcChord ⟨j.val, hj_lt⟩) ?_
      intro x hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with hEq | hEq <;>
        (have := hArcNodup.getElem_inj_iff.mp hEq; omega)
  · intro C hC
    obtain ⟨hM3, hCNodup, hCSubE, hCChord, hCDisjArc⟩ := hCyc C hC
    have hLenQ : (C.map P).length = C.length := List.length_map P
    refine ⟨?_, ?_⟩
    · unfold IsSimplePoly2D
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hLenQ]
        exact hM3
      · intro i
        have hi : i.val < C.length := by omega
        have hi1 : (i.val + 1) % C.length < C.length := Nat.mod_lt _ (by omega)
        rw [hMapMod C (i.val + 1) _ hi1]
        simp only [List.getElem_map]
        refine hInj_ne (hCSubE _ (List.getElem_mem hi)) (hCSubE _ (List.getElem_mem hi1)) ?_
        intro hEq
        exact (hMod_adj_ne hM3 i.val hi).1 (hCNodup.getElem_inj_iff.mp hEq)
      · intro i
        have hi : i.val < C.length := by omega
        have hi1 : (i.val + 1) % C.length < C.length := Nat.mod_lt _ (by omega)
        have hi2 : (i.val + 2) % C.length < C.length := Nat.mod_lt _ (by omega)
        rw [hMapMod C (i.val + 1) _ hi1, hMapMod C (i.val + 2) _ hi2]
        simp only [List.getElem_map]
        have hCab : IsChord (C[i.val]'hi) (C[(i.val + 1) % C.length]'hi1) :=
          hCChord ⟨i.val, hi⟩
        have hMod2 : ((i.val + 1) % C.length + 1) % C.length = (i.val + 2) % C.length := by
          rw [Nat.mod_add_mod, Nat.add_assoc]
        have hCbc : IsChord (C[(i.val + 1) % C.length]'hi1) (C[(i.val + 2) % C.length]'hi2) := by
          have hRaw := hCChord ⟨(i.val + 1) % C.length, hi1⟩
          dsimp only at hRaw
          have hEqC :
              C[((i.val + 1) % C.length + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi1)) =
              C[(i.val + 2) % C.length]'hi2 := by
            simp only [hMod2]
          rwa [hEqC] at hRaw
        obtain ⟨hne1, hne2⟩ := hMod_adj_ne hM3 i.val hi
        have hab : C[i.val]'hi ≠ C[(i.val + 1) % C.length]'hi1 :=
          fun hEq => hne1 (hCNodup.getElem_inj_iff.mp hEq)
        have hac : C[i.val]'hi ≠ C[(i.val + 2) % C.length]'hi2 :=
          fun hEq => hne2 (hCNodup.getElem_inj_iff.mp hEq)
        exact hChord_adj hCab hCbc hab hac
      · intro i j hij hij1 hji1
        have hi : i.val < C.length := by omega
        have hj : j.val < C.length := by omega
        have hi1 : (i.val + 1) % C.length < C.length := Nat.mod_lt _ (by omega)
        have hj1 : (j.val + 1) % C.length < C.length := Nat.mod_lt _ (by omega)
        have hij1' : (i.val + 1) % C.length ≠ j.val := by
          have hmod_eq : (i.val + 1) % (C.map P).length = (i.val + 1) % C.length :=
            congrArg (fun n => (i.val + 1) % n) hLenQ
          rwa [hmod_eq] at hij1
        have hji1' : (j.val + 1) % C.length ≠ i.val := by
          have hmod_eq : (j.val + 1) % (C.map P).length = (j.val + 1) % C.length :=
            congrArg (fun n => (j.val + 1) % n) hLenQ
          rwa [hmod_eq] at hji1
        have hi1j1 : (i.val + 1) % C.length ≠ (j.val + 1) % C.length :=
          fun hEq => hij (hMod_succ_inj hM3 i.val j.val hi hj hEq)
        rw [hMapMod C (i.val + 1) _ hi1, hMapMod C (j.val + 1) _ hj1]
        simp only [List.getElem_map]
        refine hChord_disj (hCChord ⟨i.val, hi⟩) (hCChord ⟨j.val, hj⟩) ?_
        intro x hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with hEq | hEq
        · exact hij (hCNodup.getElem_inj_iff.mp hEq)
        · exact hji1' (hCNodup.getElem_inj_iff.mp hEq).symm
        · exact hij1' (hCNodup.getElem_inj_iff.mp hEq)
        · exact hi1j1 (hCNodup.getElem_inj_iff.mp hEq)
    · unfold polyEdgeSet2D polyChainSet2D
      rw [Set.disjoint_iUnion_left]
      intro m
      rw [Set.disjoint_iUnion_right]
      intro i
      have hm0 : m.val < C.length := by simpa only [List.length_map] using m.isLt
      have hm1 : (m.val + 1) % C.length < C.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hm0)
      have hi_lt : i.val < arc_edges.length - 1 := by simpa only [List.length_map] using i.isLt
      rw [hMapMod C (m.val + 1) _ hm1]
      simp only [List.getElem_map]
      refine hChord_disj (hCChord ⟨m.val, hm0⟩) (hArcChord ⟨i.val, hi_lt⟩) ?_
      intro x hxC hxA
      have hmemC : x ∈ C := by
        rcases hxC with rfl | rfl <;> exact List.getElem_mem _
      have hmemA : x ∈ arc_edges := by
        rcases hxA with rfl | rfl <;> exact List.getElem_mem _
      exact Set.disjoint_left.mp hCDisjArc hmemC hmemA
  · intro i j hij
    let C₁ := cyc_list[i.val]'i.isLt
    let C₂ := cyc_list[j.val]'j.isLt
    have hC₁Chord := (hCyc C₁ (List.getElem_mem i.isLt)).2.2.2.1
    have hC₂Chord := (hCyc C₂ (List.getElem_mem j.isLt)).2.2.2.1
    have hDisj12 : Disjoint {e | e ∈ C₁} {e | e ∈ C₂} := hCycDisj i j hij
    change Disjoint (polyEdgeSet2D (C₁.map P)) (polyEdgeSet2D (C₂.map P))
    unfold polyEdgeSet2D
    rw [Set.disjoint_iUnion_left]
    intro m₁
    rw [Set.disjoint_iUnion_right]
    intro m₂
    have hm₁0 : m₁.val < C₁.length := by simpa only [List.length_map] using m₁.isLt
    have hm₁1 : (m₁.val + 1) % C₁.length < C₁.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hm₁0)
    have hm₂0 : m₂.val < C₂.length := by simpa only [List.length_map] using m₂.isLt
    have hm₂1 : (m₂.val + 1) % C₂.length < C₂.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hm₂0)
    rw [hMapMod C₁ (m₁.val + 1) _ hm₁1, hMapMod C₂ (m₂.val + 1) _ hm₂1]
    simp only [List.getElem_map]
    refine hChord_disj (hC₁Chord ⟨m₁.val, hm₁0⟩) (hC₂Chord ⟨m₂.val, hm₂0⟩) ?_
    intro x hx1 hx2
    have hmem1 : x ∈ C₁ := by
      rcases hx1 with rfl | rfl <;> exact List.getElem_mem _
    have hmem2 : x ∈ C₂ := by
      rcases hx2 with rfl | rfl <;> exact List.getElem_mem _
    exact Set.disjoint_left.mp hDisj12 hmem1 hmem2


theorem spb_slab_slice_arc_and_sign_plus_loops : ∀ (h_tilde h_tilde_inv Ψ Ψ_inv : R3 → R3)
      (c₁ δ_x R_m c_c c_d c_flat : ℝ)
      (side : Fin 4) (s_k ε t_cut ε₀ : ℝ) (K₀ : List AnnTri3),
      (∀ x : R3, h_tilde_inv (h_tilde x) = x) →
      0 < c_c → c_c < c₁ → c_d < c₁ → 0 < δ_x →
      pbPrismChartSpec h_tilde h_tilde_inv c₁ δ_x R_m c_c c_d side s_k ε Ψ Ψ_inv c_flat →
      IsOrientedTriSurf2 K₀ →
      annBdryCarrier K₀ =
        h_tilde '' {x : R3 | |x 0| = c₁ ∧ max (|x 1|) (|x 2|) = R_m} →
      {z : R3 | z ∈ annSurfCarrier K₀ ∩ (Ψ '' pbPrismDom c₁) ∧ c_c ≤ |(Ψ_inv z) 0|} =
        Ψ '' {u : R3 | c_c ≤ |u 0| ∧ |u 0| ≤ c₁ ∧ u 1 = 0 ∧ |u 2| ≤ 1} →
      t_cut ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4) →
      ε₀ ∈ Set.Ioc (0 : ℝ) (1 / 4) →
      (∀ v ∈ annSurfVerts K₀, |(Ψ_inv v) 2 - t_cut| > ε₀) →
      (∀ τ ∈ K₀,
        (annTriSet τ ∩ (Ψ '' {u : R3 | u ∈ pbPrismExtDom c₁ δ_x ∧ |u 2| ≤ 3 / 4})).Nonempty →
        annTriSet τ ⊆ Ψ '' {u : R3 | |u 0| ≤ c₁ ∧ |u 1| < 1 ∧ |u 2| < 7 / 8} ∧
        (∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn Ψ_inv B (annTriSet τ)) ∧
        (∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Ψ A (Ψ_inv '' annTriSet τ))) →
      ∃ (arc_edges : List (R3 × R3)) (tris_arc : List AnnTri3)
        (loops : List (List (R3 × R3) × List AnnTri3)),
        let A_at : ℝ → List (ℝ × ℝ) := fun s => arc_edges.map (fun e => spbEdgePt2D Ψ_inv e s)
        let A_full := A_at t_cut
        2 ≤ arc_edges.length ∧
        tris_arc.length + 1 = arc_edges.length ∧
        (∀ τ ∈ tris_arc,
          τ ∈ K₀ ∧
          (annTriSet τ ∩
            ((fun q : ℝ × ℝ => Ψ (BraidClosure.mkR3 q.1 q.2 t_cut)) ''
              (Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1))).Nonempty) ∧
        pbSimplePolyArc2D A_full ∧
        (∀ s ∈ Set.Icc (t_cut - ε₀) (t_cut + ε₀),
          (∀ h0 : 0 < (A_at s).length, (A_at s)[0]'h0 = (-c₁, 0)) ∧
          (∀ hL : (A_at s).length - 1 < (A_at s).length,
            (A_at s)[(A_at s).length - 1]'hL = (c₁, 0)) ∧
          IsPreconnected (polyChainSet2D (A_at s)) ∧
          (c₁, 0) ∈ polyChainSet2D (A_at s) ∧
          (∀ q ∈ polyChainSet2D (A_at s), |q.1| ≤ c₁ ∧ |q.2| < 1 ∧ (c_c ≤ |q.1| → q.2 = 0)) ∧
          ({q ∈ polyChainSet2D (A_at s) | c_c ≤ |q.1|} =
            {q : ℝ × ℝ | c_c ≤ |q.1| ∧ |q.1| ≤ c₁ ∧ q.2 = 0}) ∧
          annSurfCarrier tris_arc ∩
            ((fun q : ℝ × ℝ => Ψ (BraidClosure.mkR3 q.1 q.2 s)) ''
              (Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1)) =
            (fun q : ℝ × ℝ => Ψ (BraidClosure.mkR3 q.1 q.2 s)) '' polyChainSet2D (A_at s)) ∧
        (∀ L ∈ loops,
          spbIsSignPlusCycle K₀ Ψ_inv (t_cut - ε₀) (t_cut + ε₀) L.1 L.2 ∧
          (∀ τ ∈ L.2,
            (annTriSet τ ∩ (Ψ '' {u : R3 | u ∈ pbPrismExtDom c₁ δ_x ∧ |u 2| ≤ 3 / 4})).Nonempty) ∧
          Disjoint {τ | τ ∈ L.2} {τ | τ ∈ tris_arc}) ∧
        (∀ i j : Fin loops.length, i ≠ j →
          Disjoint {τ | τ ∈ (loops[i.val]'i.isLt).2} {τ | τ ∈ (loops[j.val]'j.isLt).2}) ∧
        (∀ s ∈ Set.Icc (t_cut - ε₀) (t_cut + ε₀),
          (∀ τ ∈ K₀,
            (annTriSet τ ∩
              ((fun q : ℝ × ℝ => Ψ (BraidClosure.mkR3 q.1 q.2 s)) ''
                (Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1))).Nonempty →
            τ ∈ tris_arc ∨ ∃ L ∈ loops, τ ∈ L.2) ∧
          (∀ L ∈ loops,
            let Q_s := L.1.map (fun e => spbEdgePt2D Ψ_inv e s)
            IsSimplePoly2D Q_s ∧
            (∀ q ∈ polyEdgeSet2D Q_s, |q.1| < c_c ∧ |q.2| < 1) ∧
            Disjoint (polyEdgeSet2D Q_s) (polyChainSet2D (A_at s)) ∧
            annSurfCarrier L.2 ∩
              ((fun q : ℝ × ℝ => Ψ (BraidClosure.mkR3 q.1 q.2 s)) ''
                (Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1)) =
              (fun q : ℝ × ℝ => Ψ (BraidClosure.mkR3 q.1 q.2 s)) '' polyEdgeSet2D Q_s) ∧
          (∀ i j : Fin loops.length, i ≠ j →
            Disjoint
              (polyEdgeSet2D ((loops[i.val]'i.isLt).1.map (fun e => spbEdgePt2D Ψ_inv e s)))
              (polyEdgeSet2D ((loops[j.val]'j.isLt).1.map (fun e => spbEdgePt2D Ψ_inv e s))))) :=
by
  intro h_tilde h_tilde_inv Ψ Ψ_inv c₁ δ_x R_m c_c c_d c_flat side s_k ε t_cut ε₀ K₀
    hLeft_ht hcc_pos hcc_lt hcd_lt hδ_pos hChart hOri hBdry hPrismCol ht_cut hε₀ hNoVert hLocal
  classical
  have hc₁_pos : 0 < c₁ := lt_trans hcc_pos hcc_lt
  have ⟨_, _, ⟨_, _, _, _, hLeft_Ψ, hRight_Ψ⟩, _⟩ := hChart
  let t_lo : ℝ := t_cut - ε₀
  let t_hi : ℝ := t_cut + ε₀
  let φ_s : ℝ → ℝ × ℝ → R3 := fun s q => Ψ (BraidClosure.mkR3 q.1 q.2 s)
  let Δ_at : ℝ → Set R3 := fun s => φ_s s '' (Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1)
  have ht_cut_mem : t_cut ∈ Set.Icc t_lo t_hi :=
    ⟨by dsimp [t_lo]; linarith [hε₀.1], by dsimp [t_hi]; linarith [hε₀.1]⟩
  obtain ⟨T_cross, E_up, e_in, e_out,
    hT_nd, hE_nd, hT_mem, hT_iff, hT_ori, hT_pair_inj, hT_in_inj, hT_out_inj,
    hE_props, hBdry_tcut, hSlice_s⟩ :=
    spb_ssa_crossed_tris_orient_and_slice_segs Ψ Ψ_inv c₁ δ_x t_cut ε₀ K₀
      hc₁_pos hδ_pos hLeft_Ψ hRight_Ψ hOri ht_cut hε₀ hNoVert hLocal
  obtain ⟨hInj_φ, hBot_bdry, hTop_bdry, hBdry_only, hMid_const, hCollar_split⟩ :=
    spb_ssa_bdry_endpoints_and_collar_split h_tilde h_tilde_inv Ψ Ψ_inv
      c₁ δ_x R_m c_c c_d c_flat side s_k ε t_cut ε₀ (annSurfCarrier K₀) (annBdryCarrier K₀)
      hLeft_ht hcc_pos hcc_lt hcd_lt hδ_pos hChart hBdry hPrismCol ht_cut hε₀
  have hBot_in_rect : ((-c₁, (0 : ℝ)) : ℝ × ℝ) ∈ Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1 :=
    ⟨⟨le_rfl, by linarith⟩, ⟨by norm_num, by norm_num⟩⟩
  have hTop_in_rect : ((c₁, (0 : ℝ)) : ℝ × ℝ) ∈ Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1 :=
    ⟨⟨by linarith, le_rfl⟩, ⟨by norm_num, by norm_num⟩⟩
  have hEdgePt_in_rect : ∀ s ∈ Set.Icc t_lo t_hi, ∀ e ∈ E_up,
      spbEdgePt2D Ψ_inv e s ∈ Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-1 : ℝ) 1 := by
    intro s hs e he
    obtain ⟨h1, h2, _⟩ := (hSlice_s s hs).1 e he
    exact ⟨abs_le.mp h1, abs_le.mp (le_of_lt h2)⟩
  obtain ⟨e_bot, he_bot_E, he_bot_bdry, he_bot_φ⟩ := hBdry_tcut _ hBot_bdry
  obtain ⟨e_top, he_top_E, he_top_bdry, he_top_φ⟩ := hBdry_tcut _ hTop_bdry
  have he_bot_tcut : spbEdgePt2D Ψ_inv e_bot t_cut = (-c₁, 0) :=
    (hInj_φ t_cut ht_cut_mem hBot_in_rect (hEdgePt_in_rect t_cut ht_cut_mem e_bot he_bot_E)
      he_bot_φ).symm
  have he_top_tcut : spbEdgePt2D Ψ_inv e_top t_cut = (c₁, 0) :=
    (hInj_φ t_cut ht_cut_mem hTop_in_rect (hEdgePt_in_rect t_cut ht_cut_mem e_top he_top_E)
      he_top_φ).symm
  have he_bot_ne_top : e_bot ≠ e_top := by
    intro hEq
    have hpt : ((-c₁, (0 : ℝ)) : ℝ × ℝ) = (c₁, 0) := by
      rw [← he_bot_tcut, ← he_top_tcut, hEq]
    have hc_eq : -c₁ = c₁ := congrArg Prod.fst hpt
    linarith
  have hBdryEdge_const : ∀ e ∈ E_up,
      ((e.1, e.2) ∈ annBdryEdges K₀ ∨ (e.2, e.1) ∈ annBdryEdges K₀) →
      (∀ s ∈ Set.Icc t_lo t_hi, spbEdgePt2D Ψ_inv e s = spbEdgePt2D Ψ_inv e t_cut) ∧
      (e = e_bot ∨ e = e_top) := by
    intro e he hBe
    have hDich : ∀ s ∈ Set.Icc t_lo t_hi,
        spbEdgePt2D Ψ_inv e s = (-c₁, 0) ∨ spbEdgePt2D Ψ_inv e s = (c₁, 0) := by
      intro s hs
      exact hBdry_only s hs (spbEdgePt2D Ψ_inv e s) (hEdgePt_in_rect s hs e he)
        ((hE_props e he).2.2.2.2.2.2 hBe s hs)
    refine ⟨hMid_const e hDich, ?_⟩
    rcases hDich t_cut ht_cut_mem with hEqB | hEqT
    · left
      exact (hSlice_s t_cut ht_cut_mem).2.1 e he e_bot he_bot_E (hEqB.trans he_bot_tcut.symm)
    · right
      exact (hSlice_s t_cut ht_cut_mem).2.1 e he e_top he_top_E (hEqT.trans he_top_tcut.symm)
  have he_bot_pt : ∀ s ∈ Set.Icc t_lo t_hi, spbEdgePt2D Ψ_inv e_bot s = (-c₁, 0) := by
    intro s hs
    rw [(hBdryEdge_const e_bot he_bot_E he_bot_bdry).1 s hs, he_bot_tcut]
  have he_top_pt : ∀ s ∈ Set.Icc t_lo t_hi, spbEdgePt2D Ψ_inv e_top s = (c₁, 0) := by
    intro s hs
    rw [(hBdryEdge_const e_top he_top_E he_top_bdry).1 s hs, he_top_tcut]
  have hInt_not_bdry : ∀ e ∈ E_up, e ≠ e_bot → e ≠ e_top →
      (e.1, e.2) ∉ annBdryEdges K₀ ∧ (e.2, e.1) ∉ annBdryEdges K₀ := by
    intro e he hneB hneT
    refine ⟨fun h1 => ?_, fun h2 => ?_⟩
    · rcases (hBdryEdge_const e he (Or.inl h1)).2 with rfl | rfl
      · exact hneB rfl
      · exact hneT rfl
    · rcases (hBdryEdge_const e he (Or.inr h2)).2 with rfl | rfl
      · exact hneB rfl
      · exact hneT rfl
  have hMem_bdry_iff : ∀ d : R3 × R3,
      d ∈ annBdryEdges K₀ ↔ d ∈ annDirEdges K₀ ∧ (d.2, d.1) ∉ annDirEdges K₀ := by
    intro d
    simp only [annBdryEdges, List.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (@decide_eq_true_iff _ (Classical.propDecidable _)).mp h2⟩,
           fun ⟨h1, h2⟩ => ⟨h1, (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr h2⟩⟩
  have hInt_deg : ∀ e ∈ E_up, e ≠ e_bot → e ≠ e_top →
      (∃ τ ∈ T_cross, e_in τ = e) ∧ (∃ τ ∈ T_cross, e_out τ = e) := by
    intro e he hneB hneT
    obtain ⟨hnb1, hnb2⟩ := hInt_not_bdry e he hneB hneT
    obtain ⟨_, _, hIn_iff, hOut_iff, hEx, _, _⟩ := hE_props e he
    rcases hEx with ⟨τ, hτ, hIn | hOut⟩
    · have hd1 : (e.1, e.2) ∈ annDirEdges K₀ := hIn_iff.mp ⟨τ, hτ, hIn⟩
      have hd2 : (e.2, e.1) ∈ annDirEdges K₀ := by
        by_contra hnot
        exact hnb1 ((hMem_bdry_iff (e.1, e.2)).mpr ⟨hd1, hnot⟩)
      exact ⟨⟨τ, hτ, hIn⟩, hOut_iff.mpr hd2⟩
    · have hd2 : (e.2, e.1) ∈ annDirEdges K₀ := hOut_iff.mp ⟨τ, hτ, hOut⟩
      have hd1 : (e.1, e.2) ∈ annDirEdges K₀ := by
        by_contra hnot
        exact hnb2 ((hMem_bdry_iff (e.2, e.1)).mpr ⟨hd2, hnot⟩)
      exact ⟨hIn_iff.mpr hd1, ⟨τ, hτ, hOut⟩⟩
  have hBdry_xor : ∀ e ∈ E_up,
      ((e.1, e.2) ∈ annBdryEdges K₀ ∨ (e.2, e.1) ∈ annBdryEdges K₀) →
      (((∃ τ ∈ T_cross, e_in τ = e) ∧ ¬ (∃ τ ∈ T_cross, e_out τ = e)) ∨
       (¬ (∃ τ ∈ T_cross, e_in τ = e) ∧ (∃ τ ∈ T_cross, e_out τ = e))) := by
    intro e he hBe
    obtain ⟨_, _, hIn_iff, hOut_iff, _, _, _⟩ := hE_props e he
    rcases hBe with h1 | h2
    · obtain ⟨hd1, hnd2⟩ := (hMem_bdry_iff (e.1, e.2)).mp h1
      exact Or.inl ⟨hIn_iff.mpr hd1, fun hex => hnd2 (hOut_iff.mp hex)⟩
    · obtain ⟨hd2, hnd1⟩ := (hMem_bdry_iff (e.2, e.1)).mp h2
      exact Or.inr ⟨fun hex => hnd1 (hIn_iff.mp hex), hOut_iff.mpr hd2⟩
  obtain ⟨arc_edges, tris_arc, loops,
    hArc_len2, hTris_len, hArc_nd, hTris_nd, hArc_subE, hTris_subT,
    hArc_0_ebot, hArc_L_etop, hTris_adj,
    hLoops_spec, hLoops_disj, hT_part⟩ :=
    spb_ssa_dir_deg_one_two_path_and_cycles (R3 × R3) AnnTri3
      E_up T_cross e_in e_out e_bot e_top
      hE_nd hT_nd he_bot_E he_top_E he_bot_ne_top
      (fun τ hτ => ⟨(hT_ori τ hτ).1, (hT_ori τ hτ).2.1, (hT_ori τ hτ).2.2.1⟩)
      hT_pair_inj hT_in_inj hT_out_inj
      hInt_deg
      (hBdry_xor e_bot he_bot_E he_bot_bdry)
      (hBdry_xor e_top he_top_E he_top_bdry)
  have hSeg_of_pair : ∀ (x y u v : R3 × R3) (f : R3 × R3 → ℝ × ℝ),
      ({x, y} : Set (R3 × R3)) = {u, v} →
      segment ℝ (f x) (f y) = segment ℝ (f u) (f v) := by
    intro x y u v f hEq
    rw [← convexHull_pair, ← convexHull_pair]
    congr 1
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    have hx : x = u ∨ x = v := by
      have : x ∈ ({u, v} : Set (R3 × R3)) := hEq ▸ Set.mem_insert x {y}
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
    have hy : y = u ∨ y = v := by
      have : y ∈ ({u, v} : Set (R3 × R3)) := hEq ▸ Set.mem_insert_of_mem x (Set.mem_singleton y)
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
    have hu : u = x ∨ u = y := by
      have : u ∈ ({x, y} : Set (R3 × R3)) := hEq.symm ▸ Set.mem_insert u {v}
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
    have hv : v = x ∨ v = y := by
      have : v ∈ ({x, y} : Set (R3 × R3)) := hEq.symm ▸ Set.mem_insert_of_mem u (Set.mem_singleton v)
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
    constructor
    · rintro (rfl | rfl)
      · rcases hx with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
      · rcases hy with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
    · rintro (rfl | rfl)
      · rcases hu with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
      · rcases hv with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
  let IsChord : (R3 × R3) → (R3 × R3) → Prop :=
    fun a b => ∃ τ ∈ T_cross, ({e_in τ, e_out τ} : Set (R3 × R3)) = {a, b}
  let A_at : ℝ → List (ℝ × ℝ) := fun s => arc_edges.map (fun e => spbEdgePt2D Ψ_inv e s)
  have hS4_at : ∀ s ∈ Set.Icc t_lo t_hi,
      let P_s : R3 × R3 → ℝ × ℝ := fun e => spbEdgePt2D Ψ_inv e s
      pbSimplePolyArc2D (A_at s) ∧
      (∀ C ∈ loops.map Prod.fst,
        IsSimplePoly2D (C.map P_s) ∧
        Disjoint (polyEdgeSet2D (C.map P_s)) (polyChainSet2D (A_at s))) ∧
      (∀ i j : Fin (loops.map Prod.fst).length, i ≠ j →
        Disjoint (polyEdgeSet2D (((loops.map Prod.fst)[i.val]'i.isLt).map P_s))
                 (polyEdgeSet2D (((loops.map Prod.fst)[j.val]'j.isLt).map P_s))) := by
    intro s hs
    let P_s : R3 × R3 → ℝ × ℝ := fun e => spbEdgePt2D Ψ_inv e s
    refine spb_ssa_nodup_arc_and_loops_simple_2d (R3 × R3) E_up arc_edges (loops.map Prod.fst)
      P_s IsChord ?_ ?_ hArc_len2 hArc_nd hArc_subE ?_ ?_ ?_
    · intro e₁ he₁ e₂ he₂ hEqP
      exact (hSlice_s s hs).2.1 e₁ he₁ e₂ he₂ hEqP
    · rintro a₁ b₁ a₂ b₂ ⟨τ₁, hτ₁, hPair₁⟩ ⟨τ₂, hτ₂, hPair₂⟩ hNePair q ⟨hq₁, hq₂⟩
      have hτ_ne : τ₁ ≠ τ₂ := by
        intro hEqτ
        subst hEqτ
        exact hNePair (hPair₁.symm.trans hPair₂)
      have hq₁' : q ∈ segment ℝ (P_s (e_in τ₁)) (P_s (e_out τ₁)) := by
        rwa [hSeg_of_pair (e_in τ₁) (e_out τ₁) a₁ b₁ P_s hPair₁]
      have hq₂' : q ∈ segment ℝ (P_s (e_in τ₂)) (P_s (e_out τ₂)) := by
        rwa [hSeg_of_pair (e_in τ₂) (e_out τ₂) a₂ b₂ P_s hPair₂]
      obtain ⟨e_sh, he_sh, hq_eq⟩ :=
        (hSlice_s s hs).2.2.2 τ₁ hτ₁ τ₂ hτ₂ hτ_ne q ⟨hq₁', hq₂'⟩
      rw [hPair₁, hPair₂] at he_sh
      exact ⟨e_sh, he_sh, hq_eq⟩
    · intro i
      have hi_tr : i.val < tris_arc.length := by omega
      exact ⟨tris_arc[i.val]'hi_tr, hTris_subT _ (List.getElem_mem hi_tr),
        hTris_adj ⟨i.val, hi_tr⟩ (Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _))
          (Nat.add_lt_of_lt_sub i.isLt)⟩
    · intro C hC
      rcases List.mem_map.mp hC with ⟨L, hL, rfl⟩
      obtain ⟨hM3, hLen2, hL1_nd, _, hL1_E, hL2_T, hL_step, hDisj_L1_arc, _⟩ := hLoops_spec L hL
      refine ⟨hM3, hL1_nd, fun e he => (hL1_E e he).1, ?_, hDisj_L1_arc⟩
      intro m
      have hm_tr : m.val < L.2.length := by rw [hLen2]; exact m.isLt
      obtain ⟨hIn_m, hOut_m⟩ := hL_step m hm_tr
      refine ⟨L.2[m.val]'hm_tr, hL2_T _ (List.getElem_mem hm_tr), ?_⟩
      rw [hIn_m, hOut_m]
    · intro i j hij
      have hi_l : i.val < loops.length := by simpa using i.isLt
      have hj_l : j.val < loops.length := by simpa using j.isLt
      have hij_l : (⟨i.val, hi_l⟩ : Fin loops.length) ≠ ⟨j.val, hj_l⟩ := by
        intro h; injection h with hv; exact hij (Fin.ext hv)
      simpa only [List.getElem_map] using (hLoops_disj ⟨i.val, hi_l⟩ ⟨j.val, hj_l⟩ hij_l).1
  have hArc_slice_at : ∀ s ∈ Set.Icc t_lo t_hi,
      annSurfCarrier tris_arc ∩ Δ_at s = φ_s s '' polyChainSet2D (A_at s) := by
    intro s hs
    let P_s : R3 × R3 → ℝ × ℝ := fun e => spbEdgePt2D Ψ_inv e s
    have hLenA : (A_at s).length = arc_edges.length := List.length_map _
    ext z
    simp only [annSurfCarrier, polyChainSet2D, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨⟨τ, hτ_mem, hz_τ⟩, hz_Δ⟩
      rcases List.mem_iff_getElem.mp hτ_mem with ⟨i, hi_lt, rfl⟩
      have hi0 : i < arc_edges.length := by omega
      have hi1 : i + 1 < arc_edges.length := by omega
      have hi_fin : i < (A_at s).length - 1 := by omega
      have hτ_T : tris_arc[i]'hi_lt ∈ T_cross := hTris_subT _ (List.getElem_mem hi_lt)
      have hz_inter : z ∈ annTriSet (tris_arc[i]'hi_lt) ∩ Δ_at s := ⟨hz_τ, hz_Δ⟩
      rw [(hSlice_s s hs).2.2.1 _ hτ_T,
          hSeg_of_pair _ _ _ _ P_s (hTris_adj ⟨i, hi_lt⟩ hi0 hi1)] at hz_inter
      rcases hz_inter with ⟨q, hq_seg, rfl⟩
      refine ⟨q, ⟨⟨i, hi_fin⟩, ?_⟩, rfl⟩
      simpa only [A_at, P_s, List.getElem_map] using hq_seg
    · rintro ⟨q, ⟨i, hq_seg⟩, rfl⟩
      have hi_tr : i.val < tris_arc.length := by omega
      have hi0 : i.val < arc_edges.length := by omega
      have hi1 : i.val + 1 < arc_edges.length := by omega
      have hτ_T : tris_arc[i.val]'hi_tr ∈ T_cross := hTris_subT _ (List.getElem_mem hi_tr)
      have hq_seg' : q ∈ segment ℝ (P_s (arc_edges[i.val]'hi0)) (P_s (arc_edges[i.val + 1]'hi1)) := by
        simpa only [A_at, P_s, List.getElem_map] using hq_seg
      have hz_inter : φ_s s q ∈ annTriSet (tris_arc[i.val]'hi_tr) ∩ Δ_at s := by
        rw [(hSlice_s s hs).2.2.1 _ hτ_T,
            hSeg_of_pair _ _ _ _ P_s (hTris_adj ⟨i.val, hi_tr⟩ hi0 hi1)]
        exact ⟨q, hq_seg', rfl⟩
      exact ⟨⟨tris_arc[i.val]'hi_tr, List.getElem_mem hi_tr, hz_inter.1⟩, hz_inter.2⟩
  have hLoop_slice_at : ∀ s ∈ Set.Icc t_lo t_hi, ∀ L ∈ loops,
      let Q_s := L.1.map (fun e => spbEdgePt2D Ψ_inv e s)
      annSurfCarrier L.2 ∩ Δ_at s = φ_s s '' polyEdgeSet2D Q_s := by
    intro s hs L hL
    let P_s : R3 × R3 → ℝ × ℝ := fun e => spbEdgePt2D Ψ_inv e s
    let Q_s := L.1.map P_s
    obtain ⟨_, hLen2, _, _, _, hL2_T, hL_step, _, _⟩ := hLoops_spec L hL
    have hLenQ : Q_s.length = L.1.length := List.length_map _
    ext z
    simp only [annSurfCarrier, polyEdgeSet2D, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨⟨τ, hτ_mem, hz_τ⟩, hz_Δ⟩
      rcases List.mem_iff_getElem.mp hτ_mem with ⟨m, hm_lt, rfl⟩
      have hm_L1 : m < L.1.length := by rw [← hLen2]; exact hm_lt
      have hm_Q : m < Q_s.length := by rw [hLenQ]; exact hm_L1
      have hmp1_L1 : (m + 1) % L.1.length < L.1.length :=
        Nat.mod_lt _ (Nat.zero_lt_of_lt hm_L1)
      have hmp1_Q : (m + 1) % Q_s.length < Q_s.length :=
        Nat.mod_lt _ (Nat.zero_lt_of_lt hm_Q)
      have hτ_T : L.2[m]'hm_lt ∈ T_cross := hL2_T _ (List.getElem_mem hm_lt)
      obtain ⟨hIn_m, hOut_m⟩ := hL_step ⟨m, hm_L1⟩ hm_lt
      have hz_inter : z ∈ annTriSet (L.2[m]'hm_lt) ∩ Δ_at s := ⟨hz_τ, hz_Δ⟩
      rw [(hSlice_s s hs).2.2.1 _ hτ_T, hIn_m, hOut_m] at hz_inter
      rcases hz_inter with ⟨q, hq_seg, rfl⟩
      have hPt1 : Q_s[m]'hm_Q = P_s (L.1[m]'hm_L1) := List.getElem_map _
      have hPt2 : Q_s[(m + 1) % Q_s.length]'hmp1_Q = P_s (L.1[(m + 1) % L.1.length]'hmp1_L1) := by
        dsimp only [Q_s]
        rw [List.getElem_map]
        congr 2
        rw [hLenQ]
      refine ⟨q, ⟨⟨m, hm_Q⟩, ?_⟩, rfl⟩
      rw [hPt1, hPt2]
      exact hq_seg
    · rintro ⟨q, ⟨m, hq_seg⟩, rfl⟩
      have hm_L1 : m.val < L.1.length := by rw [← hLenQ]; exact m.isLt
      have hm_L2 : m.val < L.2.length := by rw [hLen2]; exact hm_L1
      have hmp1_L1 : (m.val + 1) % L.1.length < L.1.length :=
        Nat.mod_lt _ (Nat.zero_lt_of_lt hm_L1)
      have hτ_T : L.2[m.val]'hm_L2 ∈ T_cross := hL2_T _ (List.getElem_mem hm_L2)
      obtain ⟨hIn_m, hOut_m⟩ := hL_step ⟨m.val, hm_L1⟩ hm_L2
      have hPt1 : Q_s[m.val]'m.isLt = P_s (L.1[m.val]'hm_L1) := List.getElem_map _
      have hPt2 : Q_s[(m.val + 1) % Q_s.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)) =
          P_s (L.1[(m.val + 1) % L.1.length]'hmp1_L1) := by
        dsimp only [Q_s]
        rw [List.getElem_map]
        congr 2
        exact congrArg (fun n => (m.val + 1) % n) hLenQ
      rw [hPt1, hPt2] at hq_seg
      have hz_inter : φ_s s q ∈ annTriSet (L.2[m.val]'hm_L2) ∩ Δ_at s := by
        rw [(hSlice_s s hs).2.2.1 _ hτ_T, hIn_m, hOut_m]
        exact ⟨q, hq_seg, rfl⟩
      exact ⟨⟨L.2[m.val]'hm_L2, List.getElem_mem hm_L2, hz_inter.1⟩, hz_inter.2⟩
  have hSeg_in_strip : ∀ p₁ p₂ q : ℝ × ℝ,
      (|p₁.1| ≤ c₁ ∧ |p₁.2| < 1) →
      (|p₂.1| ≤ c₁ ∧ |p₂.2| < 1) →
      q ∈ segment ℝ p₁ p₂ →
      |q.1| ≤ c₁ ∧ |q.2| < 1 := by
    rintro p₁ p₂ q ⟨hp₁1, hp₁2⟩ ⟨hp₂1, hp₂2⟩ ⟨a, b, ha, hb, hab, rfl⟩
    rcases abs_le.mp hp₁1 with ⟨hp₁1_lo, hp₁1_hi⟩
    rcases abs_lt.mp hp₁2 with ⟨hp₁2_lo, hp₁2_hi⟩
    rcases abs_le.mp hp₂1 with ⟨hp₂1_lo, hp₂1_hi⟩
    rcases abs_lt.mp hp₂2 with ⟨hp₂2_lo, hp₂2_hi⟩
    have hq1 : (a • p₁ + b • p₂).1 = a * p₁.1 + b * p₂.1 := rfl
    have hq2 : (a • p₁ + b • p₂).2 = a * p₁.2 + b * p₂.2 := rfl
    rw [hq1, hq2]
    refine ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩, abs_lt.mpr ⟨?_, ?_⟩⟩
    · by_cases ha0 : a = 0
      · subst ha0
        have hb1 : b = 1 := by linarith
        subst hb1
        linarith
      · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        nlinarith
    · by_cases ha0 : a = 0
      · subst ha0
        have hb1 : b = 1 := by linarith
        subst hb1
        linarith
      · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        nlinarith
  have hArc_end0 : ∀ s ∈ Set.Icc t_lo t_hi,
      ∀ h0 : 0 < (A_at s).length, (A_at s)[0]'h0 = (-c₁, 0) := by
    intro s hs h0
    have h0' : 0 < arc_edges.length := by simpa [A_at] using h0
    calc (A_at s)[0]'h0 = spbEdgePt2D Ψ_inv (arc_edges[0]'h0') s := List.getElem_map _
      _ = spbEdgePt2D Ψ_inv e_bot s := by rw [hArc_0_ebot h0']
      _ = (-c₁, 0) := he_bot_pt s hs
  have hArc_endL : ∀ s ∈ Set.Icc t_lo t_hi,
      ∀ hL : (A_at s).length - 1 < (A_at s).length,
        (A_at s)[(A_at s).length - 1]'hL = (c₁, 0) := by
    intro s hs hL
    have hLen_eq : (A_at s).length = arc_edges.length := List.length_map _
    have hL' : arc_edges.length - 1 < arc_edges.length := by omega
    have hGet : (A_at s)[(A_at s).length - 1]'hL =
        spbEdgePt2D Ψ_inv (arc_edges[arc_edges.length - 1]'hL') s := by
      dsimp only [A_at]
      rw [List.getElem_map]
      congr 2
      rw [hLen_eq]
    rw [hGet, hArc_L_etop hL', he_top_pt s hs]
  have hCollar_at : ∀ s ∈ Set.Icc t_lo t_hi,
      let P_s : R3 × R3 → ℝ × ℝ := fun e => spbEdgePt2D Ψ_inv e s
      let Qs_s : List (List (ℝ × ℝ)) := loops.map (fun L => L.1.map P_s)
      IsPreconnected (polyChainSet2D (A_at s)) ∧
      (c₁, 0) ∈ polyChainSet2D (A_at s) ∧
      (∀ q ∈ polyChainSet2D (A_at s), |q.1| ≤ c₁ ∧ |q.2| < 1 ∧ (c_c ≤ |q.1| → q.2 = 0)) ∧
      ({q ∈ polyChainSet2D (A_at s) | c_c ≤ |q.1|} =
        {q : ℝ × ℝ | c_c ≤ |q.1| ∧ |q.1| ≤ c₁ ∧ q.2 = 0}) ∧
      (∀ Q ∈ Qs_s, ∀ q ∈ polyEdgeSet2D Q, |q.1| < c_c ∧ |q.2| < 1) := by
    intro s hs
    let P_s : R3 × R3 → ℝ × ℝ := fun e => spbEdgePt2D Ψ_inv e s
    let Qs_s : List (List (ℝ × ℝ)) := loops.map (fun L => L.1.map P_s)
    have hLenA2 : 2 ≤ (A_at s).length := by
      dsimp only [A_at]; rw [List.length_map]; exact hArc_len2
    refine hCollar_split s hs (A_at s) Qs_s hLenA2
      (hArc_end0 s hs) (hArc_endL s hs) ?_ ?_ ?_
    · rintro q (hqA | hqQ)
      · rw [polyChainSet2D, Set.mem_iUnion] at hqA
        rcases hqA with ⟨i, hq_seg⟩
        have hLen_eq : (A_at s).length = arc_edges.length := List.length_map _
        have hi0 : i.val < arc_edges.length := by omega
        have hi1 : i.val + 1 < arc_edges.length := by omega
        have he0 : arc_edges[i.val]'hi0 ∈ E_up := hArc_subE _ (List.getElem_mem hi0)
        have he1 : arc_edges[i.val + 1]'hi1 ∈ E_up := hArc_subE _ (List.getElem_mem hi1)
        have hq_seg' : q ∈ segment ℝ (P_s (arc_edges[i.val]'hi0))
            (P_s (arc_edges[i.val + 1]'hi1)) := by
          simpa only [A_at, P_s, List.getElem_map] using hq_seg
        exact hSeg_in_strip _ _ q
          ⟨((hSlice_s s hs).1 _ he0).1, ((hSlice_s s hs).1 _ he0).2.1⟩
          ⟨((hSlice_s s hs).1 _ he1).1, ((hSlice_s s hs).1 _ he1).2.1⟩
          hq_seg'
      · rw [Set.mem_iUnion₂] at hqQ
        rcases hqQ with ⟨Q, hQ_mem, hq_edge⟩
        rcases List.mem_map.mp hQ_mem with ⟨L, hL, rfl⟩
        obtain ⟨_, _, _, _, hL1_E, _, _, _, _⟩ := hLoops_spec L hL
        rw [polyEdgeSet2D, Set.mem_iUnion] at hq_edge
        rcases hq_edge with ⟨m, hq_seg⟩
        have hLenQ : (L.1.map P_s).length = L.1.length := List.length_map _
        have hm0 : m.val < L.1.length := by rw [← hLenQ]; exact m.isLt
        have hm1 : (m.val + 1) % L.1.length < L.1.length :=
          Nat.mod_lt _ (Nat.zero_lt_of_lt hm0)
        have he0 : L.1[m.val]'hm0 ∈ E_up := (hL1_E _ (List.getElem_mem hm0)).1
        have he1 : L.1[(m.val + 1) % L.1.length]'hm1 ∈ E_up := (hL1_E _ (List.getElem_mem hm1)).1
        have hPt1 : (L.1.map P_s)[m.val]'m.isLt = P_s (L.1[m.val]'hm0) := List.getElem_map _
        have hPt2 : (L.1.map P_s)[(m.val + 1) % (L.1.map P_s).length]'(Nat.mod_lt _
            (Nat.zero_lt_of_lt m.isLt)) = P_s (L.1[(m.val + 1) % L.1.length]'hm1) := by
          rw [List.getElem_map]
          congr 2
          exact congrArg (fun n => (m.val + 1) % n) hLenQ
        rw [hPt1, hPt2] at hq_seg
        exact hSeg_in_strip _ _ q
          ⟨((hSlice_s s hs).1 _ he0).1, ((hSlice_s s hs).1 _ he0).2.1⟩
          ⟨((hSlice_s s hs).1 _ he1).1, ((hSlice_s s hs).1 _ he1).2.1⟩
          hq_seg
    · intro Q hQ
      rcases List.mem_map.mp hQ with ⟨L, hL, rfl⟩
      exact ((hS4_at s hs).2.1 L.1 (List.mem_map_of_mem hL)).2
    · ext z
      constructor
      · rintro ⟨⟨τ, hτ_K0, hz_τ⟩, hz_Δ⟩
        have hτ_T : τ ∈ T_cross := (hT_iff s hs τ hτ_K0).mp ⟨z, hz_τ, hz_Δ⟩
        rcases hT_part τ hτ_T with hτ_arc | ⟨L, hL, hτ_L⟩
        · have hz_arc : z ∈ annSurfCarrier tris_arc ∩ Δ_at s := ⟨⟨τ, hτ_arc, hz_τ⟩, hz_Δ⟩
          rw [hArc_slice_at s hs] at hz_arc
          rcases hz_arc with ⟨q, hqA, rfl⟩
          exact ⟨q, Or.inl hqA, rfl⟩
        · have hz_L : z ∈ annSurfCarrier L.2 ∩ Δ_at s := ⟨⟨τ, hτ_L, hz_τ⟩, hz_Δ⟩
          rw [hLoop_slice_at s hs L hL] at hz_L
          rcases hz_L with ⟨q, hqL, rfl⟩
          exact ⟨q, Or.inr (Set.mem_iUnion₂.mpr ⟨L.1.map P_s, List.mem_map_of_mem hL, hqL⟩), rfl⟩
      · rintro ⟨q, hqA | hqQ, rfl⟩
        · have hz_arc : φ_s s q ∈ annSurfCarrier tris_arc ∩ Δ_at s := by
            rw [hArc_slice_at s hs]
            exact ⟨q, hqA, rfl⟩
          rcases hz_arc with ⟨⟨τ, hτ_arc, hz_τ⟩, hz_Δ⟩
          exact ⟨⟨τ, (hT_mem τ (hTris_subT τ hτ_arc)).1, hz_τ⟩, hz_Δ⟩
        · rw [Set.mem_iUnion₂] at hqQ
          rcases hqQ with ⟨Q, hQ_mem, hq_edge⟩
          rcases List.mem_map.mp hQ_mem with ⟨L, hL, rfl⟩
          have hz_L : φ_s s q ∈ annSurfCarrier L.2 ∩ Δ_at s := by
            rw [hLoop_slice_at s hs L hL]
            exact ⟨q, hq_edge, rfl⟩
          rcases hz_L with ⟨⟨τ, hτ_L, hz_τ⟩, hz_Δ⟩
          have hτ_T : τ ∈ T_cross := (hLoops_spec L hL).2.2.2.2.2.1 τ hτ_L
          exact ⟨⟨τ, (hT_mem τ hτ_T).1, hz_τ⟩, hz_Δ⟩
  refine ⟨arc_edges, tris_arc, loops,
    hArc_len2, hTris_len, ?_, (hS4_at t_cut ht_cut_mem).1, ?_, ?_, ?_, ?_⟩
  · intro τ hτ
    have hτ_T : τ ∈ T_cross := hTris_subT τ hτ
    exact ⟨(hT_mem τ hτ_T).1, (hT_mem τ hτ_T).2.1⟩
  · intro s hs
    obtain ⟨hPre_s, hC1_mem_s, hChain_bd_s, hChain_col_s, _⟩ := hCollar_at s hs
    exact ⟨hArc_end0 s hs, hArc_endL s hs, hPre_s, hC1_mem_s, hChain_bd_s, hChain_col_s,
      hArc_slice_at s hs⟩
  · intro L hL
    obtain ⟨hM3, hLen2, hL1_nd, hL2_nd, hL1_E, hL2_T, hL_step, _, hDisj_L2_arc⟩ :=
      hLoops_spec L hL
    refine ⟨?_, ?_, hDisj_L2_arc⟩
    · refine ⟨hM3, hLen2, hL1_nd, hL2_nd, ?_, ?_⟩
      · intro τ hτ
        have hτ_T : τ ∈ T_cross := hL2_T τ hτ
        exact ⟨(hT_mem τ hτ_T).1, (hT_mem τ hτ_T).2.2.2⟩
      · intro m hm
        let M := L.1.length
        let mp1 : Fin M := ⟨(m.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
        let e_m := L.1[m.val]'m.isLt
        let e_mp1 := L.1[mp1.val]'mp1.isLt
        let τ_m := L.2[m.val]'hm
        obtain ⟨he_m_E, he_m_neB, he_m_neT⟩ := hL1_E e_m (List.getElem_mem m.isLt)
        obtain ⟨he_m_nb1, he_m_nb2⟩ := hInt_not_bdry e_m he_m_E he_m_neB he_m_neT
        obtain ⟨he_m_lo, he_m_hi, _, _, _, he_m_iso, _⟩ := hE_props e_m he_m_E
        have hτ_m_T : τ_m ∈ T_cross := hL2_T τ_m (List.getElem_mem hm)
        obtain ⟨hIn_m, hOut_m⟩ := hL_step m hm
        have hOri_m : spb_ssa_IsTriOrientPair τ_m e_m e_mp1 := by
          have h0 := (hT_ori τ_m hτ_m_T).2.2.2
          rwa [hIn_m, hOut_m] at h0
        refine ⟨he_m_lo, he_m_hi, he_m_nb1, he_m_nb2, hOri_m, ?_⟩
        intro t ht_K0 ht_not_L2 hSubV
        obtain ⟨ht_T, ht_in | ht_out⟩ := he_m_iso t ht_K0 hSubV
        · have ht_eq : t = τ_m := hT_in_inj t ht_T τ_m hτ_m_T (ht_in.trans hIn_m.symm)
          exact ht_not_L2 (ht_eq ▸ List.getElem_mem hm)
        · let mm1 : Fin M := ⟨(m.val + M - 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
          have hmm1_nxt : (mm1.val + 1) % M = m.val := by
            dsimp only [mm1]
            by_cases hm0 : m.val = 0
            · rw [hm0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : M - 1 < M),
                show M - 1 + 1 = M by omega, Nat.mod_self]
            · have h1 : m.val + M - 1 = (m.val - 1) + M := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : m.val - 1 < M),
                show m.val - 1 + 1 = m.val by omega, Nat.mod_eq_of_lt m.isLt]
          have hmm1_L2 : mm1.val < L.2.length := by rw [hLen2]; exact mm1.isLt
          let τ_prev := L.2[mm1.val]'hmm1_L2
          have hτ_prev_T : τ_prev ∈ T_cross := hL2_T τ_prev (List.getElem_mem hmm1_L2)
          obtain ⟨_, hOut_prev⟩ := hL_step mm1 hmm1_L2
          have hmp_prev : (⟨(mm1.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt mm1.isLt)⟩ :
              Fin M) = m := Fin.ext hmm1_nxt
          have hOut_prev_eq : e_out τ_prev = e_m := by
            dsimp only [τ_prev, e_m]
            rw [hOut_prev]
            congr 1
          have ht_eq : t = τ_prev := hT_out_inj t ht_T τ_prev hτ_prev_T (ht_out.trans hOut_prev_eq.symm)
          exact ht_not_L2 (ht_eq ▸ List.getElem_mem hmm1_L2)
    · intro τ hτ
      exact (hT_mem τ (hL2_T τ hτ)).2.2.1
  · intro i j hij
    exact (hLoops_disj i j hij).2
  · intro s hs
    refine ⟨?_, ?_, ?_⟩
    · intro τ hτ_K0 hNe
      exact hT_part τ ((hT_iff s hs τ hτ_K0).mp hNe)
    · intro L hL
      let P_s : R3 × R3 → ℝ × ℝ := fun e => spbEdgePt2D Ψ_inv e s
      obtain ⟨hSimp_L, hDisj_L_arc⟩ := (hS4_at s hs).2.1 L.1 (List.mem_map_of_mem hL)
      have hCore_L : ∀ q ∈ polyEdgeSet2D (L.1.map P_s), |q.1| < c_c ∧ |q.2| < 1 :=
        (hCollar_at s hs).2.2.2.2 (L.1.map P_s)
          (List.mem_map.mpr ⟨L, hL, rfl⟩)
      exact ⟨hSimp_L, hCore_L, hDisj_L_arc, hLoop_slice_at s hs L hL⟩
    · intro i j hij
      let P_s : R3 × R3 → ℝ × ℝ := fun e => spbEdgePt2D Ψ_inv e s
      have hi_m : i.val < (loops.map Prod.fst).length := by simp
      have hj_m : j.val < (loops.map Prod.fst).length := by simp
      have hij_m : (⟨i.val, hi_m⟩ : Fin (loops.map Prod.fst).length) ≠ ⟨j.val, hj_m⟩ := by
        intro h; injection h with hv; exact hij (Fin.ext hv)
      simpa only [List.getElem_map] using (hS4_at s hs).2.2 ⟨i.val, hi_m⟩ ⟨j.val, hj_m⟩ hij_m


theorem spb_innermost_loop_window_and_cap_disjointness : ∀ (_hWind : WindingEngineSpec)
      (c_c c₁ ε_prev : ℝ)
      (loops_aff : List (List ((ℝ × ℝ) × (ℝ × ℝ))))
      (P_arc : ℝ → Set (ℝ × ℝ)),
      0 < c_c → c_c < c₁ → 0 < ε_prev →
      loops_aff ≠ [] →
      (∀ δ ∈ Set.Icc (-ε_prev) ε_prev,
        IsPreconnected (P_arc δ) ∧
        (c₁, 0) ∈ P_arc δ ∧
        (∀ L ∈ loops_aff,
          let Q := spbEvalAffLoop2D L δ
          IsSimplePoly2D Q ∧
          (∀ q ∈ polyEdgeSet2D Q, |q.1| < c_c ∧ |q.2| < 1) ∧
          Disjoint (polyEdgeSet2D Q) (P_arc δ)) ∧
        (∀ i j : Fin loops_aff.length, i ≠ j →
          Disjoint
            (polyEdgeSet2D (spbEvalAffLoop2D (loops_aff[i.val]'i.isLt) δ))
            (polyEdgeSet2D (spbEvalAffLoop2D (loops_aff[j.val]'j.isLt) δ)))) →
      ∃ (j_star : Fin loops_aff.length) (ε_trim : ℝ),
        ε_trim ∈ Set.Ioc (0 : ℝ) (ε_prev / 3) ∧
        ∀ δ : ℝ, (δ = -ε_trim ∨ δ = ε_trim) →
          let Q_star := spbEvalAffLoop2D (loops_aff[j_star.val]'j_star.isLt) δ
          ∀ D_Q : Set (ℝ × ℝ),
            polyEdgeSet2D Q_star ⊆ D_Q →
            D_Q ⊆ convexHull ℝ {q : ℝ × ℝ | q ∈ Q_star} →
            (∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D Q_star → (x ∈ D_Q ↔ wRay Q_star x ≠ 0)) →
            (∀ q ∈ D_Q, |q.1| < c_c ∧ |q.2| < 1) ∧
            Disjoint D_Q (P_arc δ) ∧
            (∀ j : Fin loops_aff.length, j ≠ j_star →
              Disjoint D_Q (polyEdgeSet2D (spbEvalAffLoop2D (loops_aff[j.val]'j.isLt) δ))) :=
by
  classical
  intro _hWind c_c c₁ ε_prev loops_aff P_arc hcc_pos hcc_c1 hε_pos hLoops_ne hSlab

  
  have hVertMemEdge : ∀ (Q : List (ℝ × ℝ)), ∀ q ∈ Q, q ∈ polyEdgeSet2D Q := by
    intro Q q hq
    rcases List.mem_iff_getElem.mp hq with ⟨k, hk, rfl⟩
    unfold polyEdgeSet2D
    refine Set.mem_iUnion.mpr ⟨⟨k, hk⟩, ?_⟩
    exact left_mem_segment ℝ _ _

  have hEdgePreconn : ∀ (Q : List (ℝ × ℝ)), 1 ≤ Q.length → IsPreconnected (polyEdgeSet2D Q) := by
    intro Q hQ
    let segAt : Fin Q.length → Set (ℝ × ℝ) := fun i =>
      segment ℝ (Q[i.val]'i.isLt)
        (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
    have hSegPre : ∀ i : Fin Q.length, IsPreconnected (segAt i) :=
      fun i => (convex_segment _ _).isPreconnected
    let U : ℕ → Set (ℝ × ℝ) := fun m => ⋃ (i : Fin Q.length) (_ : i.val ≤ m), segAt i
    have hPref : ∀ m : ℕ, m < Q.length → IsPreconnected (U m) := by
      intro m
      induction m with
      | zero =>
        intro hm
        let i₀ : Fin Q.length := ⟨0, hm⟩
        have hEq0 : U 0 = segAt i₀ := by
          ext x
          simp only [U, Set.mem_iUnion]
          constructor
          · rintro ⟨i, hi, hx⟩
            have hi_eq : i = i₀ := Fin.ext (Nat.eq_zero_of_le_zero hi)
            rwa [hi_eq] at hx
          · intro hx
            exact ⟨i₀, le_rfl, hx⟩
        rw [hEq0]
        exact hSegPre i₀
      | succ m ih =>
        intro hm1
        have hm : m < Q.length := Nat.lt_of_succ_lt hm1
        let i_prev : Fin Q.length := ⟨m, hm⟩
        let i_cur : Fin Q.length := ⟨m + 1, hm1⟩
        have hEqS : U (m + 1) = U m ∪ segAt i_cur := by
          ext x
          simp only [U, Set.mem_iUnion, Set.mem_union]
          constructor
          · rintro ⟨i, hi, hx⟩
            rcases Nat.le_succ_iff.mp hi with hle | heq
            · exact Or.inl ⟨i, hle, hx⟩
            · have hi_eq : i = i_cur := Fin.ext heq
              rw [hi_eq] at hx
              exact Or.inr hx
          · rintro (⟨i, hi, hx⟩ | hx)
            · exact ⟨i, Nat.le_succ_of_le hi, hx⟩
            · exact ⟨i_cur, le_rfl, hx⟩
        rw [hEqS]
        let v : ℝ × ℝ := Q[m + 1]'hm1
        have hv_Um : v ∈ U m := by
          simp only [U, Set.mem_iUnion]
          refine ⟨i_prev, le_rfl, ?_⟩
          have hmod : (i_prev.val + 1) % Q.length = m + 1 := Nat.mod_eq_of_lt hm1
          have hget : Q[(i_prev.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i_prev.isLt)) = v := by
            simp only [v, hmod]
          dsimp only [segAt]
          rw [hget]
          exact right_mem_segment ℝ _ _
        have hv_cur : v ∈ segAt i_cur := by
          dsimp only [segAt, i_cur, v]
          exact left_mem_segment ℝ _ _
        exact (ih hm).union v hv_Um hv_cur (hSegPre i_cur)
    have hEqAll : polyEdgeSet2D Q = U (Q.length - 1) := by
      ext x
      simp only [polyEdgeSet2D, U, segAt, Set.mem_iUnion]
      constructor
      · rintro ⟨i, hx⟩
        exact ⟨i, by omega, hx⟩
      · rintro ⟨i, _, hx⟩
        exact ⟨i, hx⟩
    rw [hEqAll]
    exact hPref (Q.length - 1) (by omega)

  
  have hCrossEastZero : ∀ a b x : ℝ × ℝ, a.1 ≤ x.1 → b.1 ≤ x.1 → edgeCrossInt a b x = 0 := by
    intro a b x ha hb
    unfold edgeCrossInt
    split_ifs with h1 h2 h3 h4
    · exfalso
      have hident : (x.1 - a.1) * (b.2 - a.2) - (b.1 - a.1) * (x.2 - a.2) =
          (x.1 - a.1) * (b.2 - x.2) + (x.1 - b.1) * (x.2 - a.2) := by ring
      have hp1 : 0 ≤ (x.1 - a.1) * (b.2 - x.2) :=
        mul_nonneg (by linarith) (by linarith [h1.2])
      have hp2 : 0 ≤ (x.1 - b.1) * (x.2 - a.2) :=
        mul_nonneg (by linarith) (by linarith [h1.1])
      linarith
    · rfl
    · exfalso
      have hident : (x.1 - b.1) * (a.2 - b.2) - (a.1 - b.1) * (x.2 - b.2) =
          (x.1 - b.1) * (a.2 - x.2) + (x.1 - a.1) * (x.2 - b.2) := by ring
      have hp1 : 0 ≤ (x.1 - b.1) * (a.2 - x.2) :=
        mul_nonneg (by linarith) (by linarith [h3.2])
      have hp2 : 0 ≤ (x.1 - a.1) * (x.2 - b.2) :=
        mul_nonneg (by linarith) (by linarith [h3.1])
      linarith
    · rfl
    · rfl

  have hWRayEastZero : ∀ (Q : List (ℝ × ℝ)) (x : ℝ × ℝ),
      (∀ q ∈ polyEdgeSet2D Q, q.1 ≤ x.1) → wRay Q x = 0 := by
    intro Q x hEast
    unfold wRay
    apply List.sum_eq_zero
    intro z hz
    rcases List.mem_map.mp hz with ⟨i, _, rfl⟩
    have ha_mem : Q[i.val]'i.isLt ∈ polyEdgeSet2D Q :=
      hVertMemEdge Q _ (List.getElem_mem i.isLt)
    have hb_mem : Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) ∈
        polyEdgeSet2D Q :=
      hVertMemEdge Q _ (List.getElem_mem _)
    exact hCrossEastZero _ _ x (hEast _ ha_mem) (hEast _ hb_mem)

  
  have hFoldPos : ∀ ds : List ℝ, (∀ d ∈ ds, 0 < d) → 0 < ds.foldr min 1 := by
    intro ds
    induction ds with
    | nil =>
      intro _
      exact zero_lt_one
    | cons a as ih =>
      intro h
      exact lt_min (h a List.mem_cons_self) (ih fun d hd => h d (List.mem_cons_of_mem a hd))

  have hFoldLe : ∀ ds : List ℝ, ∀ d ∈ ds, ds.foldr min 1 ≤ d := by
    intro ds
    induction ds with
    | nil =>
      intro d hd
      nomatch hd
    | cons a as ih =>
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hmem
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (ih d hmem)

  have h0_Icc : (0 : ℝ) ∈ Set.Icc (-ε_prev) ε_prev := ⟨by linarith, by linarith⟩
  let V₀ : List (ℝ × ℝ) := loops_aff.flatMap (fun L => spbEvalAffLoop2D L 0)
  have hV0_y : ∀ p ∈ V₀, |p.2| < 1 := by
    intro p hp
    rcases List.mem_flatMap.mp hp with ⟨L, hL, hp_Q⟩
    have hp_edge : p ∈ polyEdgeSet2D (spbEvalAffLoop2D L 0) := hVertMemEdge _ p hp_Q
    exact (((hSlab 0 h0_Icc).2.2.1 L hL).2.1 p hp_edge).2

  let posDiffs : List ℝ :=
    (V₀.flatMap (fun p => V₀.map (fun q => |p.1 - q.1|))).filter
      (fun d => @decide (0 < d) (Classical.propDecidable _))
  let Δ_x : ℝ := posDiffs.foldr min 1
  have hΔx_pos : 0 < Δ_x := by
    apply hFoldPos
    intro d hd
    exact (@decide_eq_true_iff _ (Classical.propDecidable _)).mp (List.mem_filter.mp hd).2
  let θ : ℝ := Δ_x / 4
  have hθ_pos : 0 < θ := by dsimp [θ]; linarith
  let ℓ : ℝ × ℝ → ℝ := fun u => u.1 + θ * u.2

  have hInj_ℓ : ∀ p ∈ V₀, ∀ q ∈ V₀, ℓ p = ℓ q → p = q := by
    intro p hp q hq heq
    dsimp only [ℓ] at heq
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 = q.2 := by
        have hmul : θ * (p.2 - q.2) = 0 := by linarith
        rcases mul_eq_zero.mp hmul with hθ0 | hsub0
        · linarith
        · linarith
      exact Prod.ext h1 h2
    · exfalso
      have hdiff_pos : 0 < |p.1 - q.1| := abs_pos.mpr (sub_ne_zero.mpr h1)
      have hmem_pos : |p.1 - q.1| ∈ posDiffs := by
        refine List.mem_filter.mpr ⟨?_, (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr hdiff_pos⟩
        exact List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨q, hq, rfl⟩⟩
      have hΔ_le : Δ_x ≤ |p.1 - q.1| := hFoldLe posDiffs _ hmem_pos
      have hp2 := abs_lt.mp (hV0_y p hp)
      have hq2 := abs_lt.mp (hV0_y q hq)
      have hy_diff : |p.2 - q.2| < 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have h_eq_abs : |p.1 - q.1| = θ * |p.2 - q.2| := by
        have hsub : p.1 - q.1 = -(θ * (p.2 - q.2)) := by linarith
        rw [hsub, abs_neg, abs_mul, abs_of_pos hθ_pos]
      have h_lt : θ * |p.2 - q.2| < θ * 2 := mul_lt_mul_of_pos_left hy_diff hθ_pos
      have hθ_eq : θ * 2 = Δ_x / 2 := by dsimp [θ]; ring
      linarith

  
  let L_of : Fin loops_aff.length → List ((ℝ × ℝ) × (ℝ × ℝ)) :=
    fun j => loops_aff[j.val]'j.isLt
  have hLenPos : ∀ j : Fin loops_aff.length, 0 < (L_of j).length := by
    intro j
    have hSimp0 := ((hSlab 0 h0_Icc).2.2.1 (L_of j) (List.getElem_mem j.isLt)).1
    have h3 : 3 ≤ (spbEvalAffLoop2D (L_of j) 0).length := hSimp0.1
    simp only [spbEvalAffLoop2D, List.length_map] at h3
    omega
  have hUniv_ne : ∀ j : Fin loops_aff.length,
      (Finset.univ : Finset (Fin (L_of j).length)).Nonempty :=
    fun j => ⟨⟨0, hLenPos j⟩, Finset.mem_univ _⟩

  let q_at : (j : Fin loops_aff.length) → Fin (L_of j).length → ℝ → ℝ × ℝ :=
    fun j k δ => ((L_of j)[k.val]'k.isLt).1 + δ • ((L_of j)[k.val]'k.isLt).2

  have hQat_mem : ∀ j k δ, q_at j k δ ∈ spbEvalAffLoop2D (L_of j) δ := by
    intro j k δ
    unfold spbEvalAffLoop2D
    exact List.mem_map.mpr ⟨(L_of j)[k.val]'k.isLt, List.getElem_mem k.isLt, rfl⟩

  have hMem_qat : ∀ j δ, ∀ q ∈ spbEvalAffLoop2D (L_of j) δ,
      ∃ k : Fin (L_of j).length, q = q_at j k δ := by
    intro j δ q hq
    unfold spbEvalAffLoop2D at hq
    rcases List.mem_map.mp hq with ⟨pd, hpd, rfl⟩
    rcases List.mem_iff_getElem.mp hpd with ⟨k, hk, rfl⟩
    exact ⟨⟨k, hk⟩, rfl⟩

  let M : Fin loops_aff.length → ℝ → ℝ :=
    fun j δ => (Finset.univ : Finset (Fin (L_of j).length)).sup' (hUniv_ne j)
      (fun k => ℓ (q_at j k δ))

  have hM_ge : ∀ j δ, ∀ q ∈ spbEvalAffLoop2D (L_of j) δ, ℓ q ≤ M j δ := by
    intro j δ q hq
    rcases hMem_qat j δ q hq with ⟨k, rfl⟩
    exact Finset.le_sup' (fun k' => ℓ (q_at j k' δ)) (Finset.mem_univ k)

  have hM_att : ∀ j δ, ∃ k : Fin (L_of j).length, M j δ = ℓ (q_at j k δ) := by
    intro j δ
    rcases Finset.exists_mem_eq_sup' (hUniv_ne j) (fun k => ℓ (q_at j k δ)) with ⟨k, _, hk⟩
    exact ⟨k, hk⟩

  have hM0_inj : ∀ i j : Fin loops_aff.length, i ≠ j → M i 0 ≠ M j 0 := by
    intro i j hij hEqM
    obtain ⟨ki, hki⟩ := hM_att i 0
    obtain ⟨kj, hkj⟩ := hM_att j 0
    have hqi_V0 : q_at i ki 0 ∈ V₀ :=
      List.mem_flatMap.mpr ⟨L_of i, List.getElem_mem i.isLt, hQat_mem i ki 0⟩
    have hqj_V0 : q_at j kj 0 ∈ V₀ :=
      List.mem_flatMap.mpr ⟨L_of j, List.getElem_mem j.isLt, hQat_mem j kj 0⟩
    have hq_eq : q_at i ki 0 = q_at j kj 0 :=
      hInj_ℓ _ hqi_V0 _ hqj_V0 (by linarith)
    have hqi_edge : q_at i ki 0 ∈ polyEdgeSet2D (spbEvalAffLoop2D (L_of i) 0) :=
      hVertMemEdge _ _ (hQat_mem i ki 0)
    have hqj_edge : q_at j kj 0 ∈ polyEdgeSet2D (spbEvalAffLoop2D (L_of j) 0) :=
      hVertMemEdge _ _ (hQat_mem j kj 0)
    rw [hq_eq] at hqi_edge
    exact Set.disjoint_left.mp ((hSlab 0 h0_Icc).2.2.2 i j hij) hqi_edge hqj_edge

  let loopLip : List ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ :=
    fun L => (L.map (fun pd => |ℓ pd.2|)).sum
  have hLoopLip_nonneg : ∀ L, 0 ≤ loopLip L := by
    intro L
    apply List.sum_nonneg
    intro x hx
    rcases List.mem_map.mp hx with ⟨pd, _, rfl⟩
    exact abs_nonneg _
  let L_max : ℝ := 1 + (loops_aff.map loopLip).sum
  have hLoopsSum_nonneg : 0 ≤ (loops_aff.map loopLip).sum := by
    apply List.sum_nonneg
    intro x hx
    rcases List.mem_map.mp hx with ⟨L, _, rfl⟩
    exact hLoopLip_nonneg L
  have hLmax_pos : 0 < L_max := by dsimp [L_max]; linarith

  have hPt_lip : ∀ (j : Fin loops_aff.length) (k : Fin (L_of j).length) (δ : ℝ),
      |ℓ (q_at j k δ) - ℓ (q_at j k 0)| ≤ L_max * |δ| := by
    intro j k δ
    let pd := (L_of j)[k.val]'k.isLt
    have hpd_le1 : |ℓ pd.2| ≤ loopLip (L_of j) := by
      refine List.single_le_sum ?_ |ℓ pd.2| (List.mem_map_of_mem (List.getElem_mem k.isLt))
      intro x hx
      rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
      exact abs_nonneg _
    have hpd_le2 : loopLip (L_of j) ≤ (loops_aff.map loopLip).sum := by
      refine List.single_le_sum ?_ (loopLip (L_of j))
        (List.mem_map_of_mem (List.getElem_mem j.isLt))
      intro x hx
      rcases List.mem_map.mp hx with ⟨L, _, rfl⟩
      exact hLoopLip_nonneg L
    have hpd_le : |ℓ pd.2| ≤ L_max := by dsimp [L_max]; linarith
    have hlin : ℓ (q_at j k δ) - ℓ (q_at j k 0) = δ * ℓ pd.2 := by
      dsimp only [ℓ, q_at, pd]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [hlin, abs_mul]
    calc |δ| * |ℓ pd.2| ≤ |δ| * L_max := mul_le_mul_of_nonneg_left hpd_le (abs_nonneg δ)
      _ = L_max * |δ| := mul_comm _ _

  have hM_lip : ∀ (j : Fin loops_aff.length) (δ : ℝ),
      M j δ ≤ M j 0 + L_max * |δ| ∧ M j 0 ≤ M j δ + L_max * |δ| := by
    intro j δ
    constructor
    · refine Finset.sup'_le (hUniv_ne j) (fun k => ℓ (q_at j k δ)) ?_
      intro k _
      have h1 := (abs_sub_le_iff.mp (hPt_lip j k δ)).1
      have h2 := Finset.le_sup' (fun k' => ℓ (q_at j k' 0)) (Finset.mem_univ k)
      change ℓ (q_at j k 0) ≤ M j 0 at h2
      linarith
    · refine Finset.sup'_le (hUniv_ne j) (fun k => ℓ (q_at j k 0)) ?_
      intro k _
      have h1 := (abs_sub_le_iff.mp (hPt_lip j k δ)).2
      have h2 := Finset.le_sup' (fun k' => ℓ (q_at j k' δ)) (Finset.mem_univ k)
      change ℓ (q_at j k δ) ≤ M j δ at h2
      linarith

  
  have hLoopsLenPos : 0 < loops_aff.length := List.length_pos_of_ne_nil hLoops_ne
  have hLoopsUniv_ne : (Finset.univ : Finset (Fin loops_aff.length)).Nonempty :=
    ⟨⟨0, hLoopsLenPos⟩, Finset.mem_univ _⟩
  obtain ⟨j_star, _, hj_star_min⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin loops_aff.length)) (fun j => M j 0) hLoopsUniv_ne

  have hM0_lt : ∀ j : Fin loops_aff.length, j ≠ j_star → M j_star 0 < M j 0 := by
    intro j hj_ne
    exact lt_of_le_of_ne (hj_star_min j (Finset.mem_univ j)) (hM0_inj j_star j hj_ne.symm)

  let other_loops : Finset (Fin loops_aff.length) := Finset.univ.erase j_star
  have hWindow : ∃ ε_trim : ℝ,
      ε_trim ∈ Set.Ioc (0 : ℝ) (ε_prev / 3) ∧
      ∀ δ : ℝ, (δ = -ε_trim ∨ δ = ε_trim) →
        ∀ j : Fin loops_aff.length, j ≠ j_star → M j_star δ < M j δ := by
    by_cases hOther : other_loops.Nonempty
    · let η_gap : ℝ := other_loops.inf' hOther (fun j => M j 0 - M j_star 0)
      have hη_pos : 0 < η_gap := by
        rcases Finset.exists_mem_eq_inf' hOther (fun j => M j 0 - M j_star 0) with ⟨j₀, hj₀, hEq⟩
        have hj₀_ne : j₀ ≠ j_star := (Finset.mem_erase.mp hj₀).1
        have hlt := hM0_lt j₀ hj₀_ne
        linarith
      let ε_trim : ℝ := min (ε_prev / 3) (η_gap / (4 * L_max))
      have h4L_pos : 0 < 4 * L_max := by linarith
      have hε_trim_pos : 0 < ε_trim :=
        lt_min (by linarith) (div_pos hη_pos h4L_pos)
      have hε_trim_hi : ε_trim ≤ ε_prev / 3 := min_le_left _ _
      have hL_eps : L_max * ε_trim ≤ η_gap / 4 := by
        have hle : ε_trim ≤ η_gap / (4 * L_max) := min_le_right _ _
        have hmul : ε_trim * (4 * L_max) ≤ η_gap := (le_div_iff₀ h4L_pos).mp hle
        linarith
      refine ⟨ε_trim, ⟨hε_trim_pos, hε_trim_hi⟩, ?_⟩
      intro δ hδ_cases j hj_ne
      have hδ_abs : |δ| = ε_trim := by
        rcases hδ_cases with rfl | rfl
        · rw [abs_neg, abs_of_pos hε_trim_pos]
        · exact abs_of_pos hε_trim_pos
      have hj_mem : j ∈ other_loops := Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ j⟩
      have hgap_le : η_gap ≤ M j 0 - M j_star 0 :=
        Finset.inf'_le (fun j' => M j' 0 - M j_star 0) hj_mem
      have hlip_star := (hM_lip j_star δ).1
      have hlip_j := (hM_lip j δ).2
      rw [hδ_abs] at hlip_star hlip_j
      linarith
    · refine ⟨ε_prev / 3, ⟨by linarith, le_rfl⟩, ?_⟩
      intro δ _ j hj_ne
      exfalso
      exact hOther ⟨j, Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ j⟩⟩

  obtain ⟨ε_trim, hε_trim, hSep⟩ := hWindow
  refine ⟨j_star, ε_trim, hε_trim, ?_⟩

  
  intro δ hδ_cases Q_star D_Q hEdge_DQ hHull_DQ hRay_DQ
  have hδ_Icc : δ ∈ Set.Icc (-ε_prev) ε_prev := by
    rcases hδ_cases with rfl | rfl <;> exact ⟨by linarith [hε_trim.1, hε_trim.2],
      by linarith [hε_trim.1, hε_trim.2]⟩
  obtain ⟨hPre_arc, hc1_arc, hLoops_δ, hDisj_δ⟩ := hSlab δ hδ_Icc
  obtain ⟨hSimp_star, hBox_star, hDisj_star_arc⟩ :=
    hLoops_δ (L_of j_star) (List.getElem_mem j_star.isLt)
  change IsSimplePoly2D Q_star at hSimp_star
  change ∀ q ∈ polyEdgeSet2D Q_star, |q.1| < c_c ∧ |q.2| < 1 at hBox_star
  change Disjoint (polyEdgeSet2D Q_star) (P_arc δ) at hDisj_star_arc
  have hLen3_star : 3 ≤ Q_star.length := hSimp_star.1

  refine ⟨?_, ?_, ?_⟩
  · 
    let Box_open : Set (ℝ × ℝ) := Set.Ioo (-c_c) c_c ×ˢ Set.Ioo (-1 : ℝ) 1
    have hConv_box : Convex ℝ Box_open :=
      (convex_Ioo (-c_c) c_c).prod (convex_Ioo (-1 : ℝ) 1)
    have hSub_box : {q : ℝ × ℝ | q ∈ Q_star} ⊆ Box_open := by
      intro q hq
      obtain ⟨hq1, hq2⟩ := hBox_star q (hVertMemEdge Q_star q hq)
      exact ⟨abs_lt.mp hq1, abs_lt.mp hq2⟩
    have hDQ_box : D_Q ⊆ Box_open :=
      Set.Subset.trans hHull_DQ (convexHull_min hSub_box hConv_box)
    intro q hq
    obtain ⟨hq1, hq2⟩ := hDQ_box hq
    exact ⟨abs_lt.mpr hq1, abs_lt.mpr hq2⟩

  · 
    have hWRay_c1 : wRay Q_star (c₁, 0) = 0 := by
      apply hWRayEastZero Q_star (c₁, 0)
      intro q hq
      have hq1 : |q.1| < c_c := (hBox_star q hq).1
      have hle : q.1 ≤ |q.1| := le_abs_self q.1
      change q.1 ≤ c₁
      linarith
    rw [Set.disjoint_left]
    intro x hx_DQ hx_arc
    have hWRay_eq : wRay Q_star (c₁, 0) = wRay Q_star x :=
      _hWind.2.2.1 Q_star hLen3_star (P_arc δ) hPre_arc hDisj_star_arc.symm
        (c₁, 0) hc1_arc x hx_arc
    have hWRay_x : wRay Q_star x = 0 := by linarith
    have hx_not_edge : x ∉ polyEdgeSet2D Q_star :=
      Set.disjoint_left.mp hDisj_star_arc.symm hx_arc
    exact ((hRay_DQ x hx_not_edge).mp hx_DQ) hWRay_x

  · 
    intro j hj_ne
    let Q_j := spbEvalAffLoop2D (L_of j) δ
    obtain ⟨hSimp_j, _, _⟩ := hLoops_δ (L_of j) (List.getElem_mem j.isLt)
    have hLen1_j : 1 ≤ Q_j.length := le_trans (by norm_num : 1 ≤ 3) hSimp_j.1
    have hPre_Qj : IsPreconnected (polyEdgeSet2D Q_j) := hEdgePreconn Q_j hLen1_j
    have hDisj_Qj_star : Disjoint (polyEdgeSet2D Q_j) (polyEdgeSet2D Q_star) :=
      hDisj_δ j j_star hj_ne

    let H_le : Set (ℝ × ℝ) := {y : ℝ × ℝ | ℓ y ≤ M j_star δ}
    have hConv_H : Convex ℝ H_le := by
      intro x hx y hy a b ha hb hab
      change ℓ (a • x + b • y) ≤ M j_star δ
      change ℓ x ≤ M j_star δ at hx
      change ℓ y ≤ M j_star δ at hy
      have hlin : ℓ (a • x + b • y) = a * ℓ x + b * ℓ y := by
        dsimp only [ℓ]
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [hlin]
      calc a * ℓ x + b * ℓ y
          ≤ a * M j_star δ + b * M j_star δ :=
            add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
        _ = (a + b) * M j_star δ := by ring
        _ = M j_star δ := by rw [hab, one_mul]
    have hSub_H : {q : ℝ × ℝ | q ∈ Q_star} ⊆ H_le :=
      fun q hq => hM_ge j_star δ q hq
    have hDQ_sub_H : D_Q ⊆ H_le :=
      Set.Subset.trans hHull_DQ (convexHull_min hSub_H hConv_H)

    obtain ⟨k_max, hk_max⟩ := hM_att j δ
    let q_max : ℝ × ℝ := q_at j k_max δ
    have hqmax_edge : q_max ∈ polyEdgeSet2D Q_j :=
      hVertMemEdge Q_j q_max (hQat_mem j k_max δ)
    have hqmax_gt : M j_star δ < ℓ q_max := by
      have hsep_j := hSep δ hδ_cases j hj_ne
      dsimp only [q_max]
      linarith
    have hqmax_not_DQ : q_max ∉ D_Q := by
      intro hIn
      have hle : ℓ q_max ≤ M j_star δ := hDQ_sub_H hIn
      linarith
    have hqmax_not_star : q_max ∉ polyEdgeSet2D Q_star :=
      Set.disjoint_left.mp hDisj_Qj_star hqmax_edge
    have hWRay_qmax : wRay Q_star q_max = 0 := by
      by_contra hne
      exact hqmax_not_DQ ((hRay_DQ q_max hqmax_not_star).mpr hne)

    rw [Set.disjoint_left]
    intro x hx_DQ hx_Qj
    have hWRay_eq : wRay Q_star q_max = wRay Q_star x :=
      _hWind.2.2.1 Q_star hLen3_star (polyEdgeSet2D Q_j) hPre_Qj hDisj_Qj_star
        q_max hqmax_edge x hx_Qj
    have hWRay_x : wRay Q_star x = 0 := by linarith
    have hx_not_star : x ∉ polyEdgeSet2D Q_star :=
      Set.disjoint_left.mp hDisj_Qj_star hx_Qj
    exact ((hRay_DQ x hx_not_star).mp hx_DQ) hWRay_x


theorem spb_single_tri_double_cut_and_trapezoid : ∀ (Ψ_inv : R3 → R3) (B : R3 →ᵃ[ℝ] R3) (t_minus t_plus : ℝ)
      (e_m e_mp1 : R3 × R3) (τ : AnnTri3),
      ¬ Collinear ℝ (spbTriVertSet τ) →
      Set.EqOn Ψ_inv B (annTriSet τ) →
      t_minus < t_plus →
      (Ψ_inv e_m.1) 2 < t_minus →
      t_plus < (Ψ_inv e_m.2) 2 →
      (Ψ_inv e_mp1.1) 2 < t_minus →
      t_plus < (Ψ_inv e_mp1.2) 2 →
      ((e_m.1 = e_mp1.1 ∧ spbTriVertSet τ = {e_m.1, e_m.2, e_mp1.2}) ∨
       (e_m.2 = e_mp1.2 ∧ spbTriVertSet τ = {e_m.2, e_mp1.1, e_m.1})) →
      (let a_m := spbEdgePt3D Ψ_inv e_m t_minus
       let a_mp1 := spbEdgePt3D Ψ_inv e_mp1 t_minus
       let b_m := spbEdgePt3D Ψ_inv e_m t_plus
       let b_mp1 := spbEdgePt3D Ψ_inv e_mp1 t_plus
       let pcs := spbExPieceAt Ψ_inv t_minus t_plus e_m e_mp1
       let Q := convexHull ℝ ({a_m, a_mp1, b_m, b_mp1} : Set R3)
       pcs.Nodup ∧
       (∀ σ ∈ pcs, ¬ Collinear ℝ (spbTriVertSet σ) ∧ annTriSet σ ⊆ annTriSet τ) ∧
       (∀ σ ∈ pcs,
         (∀ y ∈ annTriSet σ, (Ψ_inv y) 2 ≤ t_minus) ∨
         (∀ y ∈ annTriSet σ, t_plus ≤ (Ψ_inv y) 2)) ∧
       (∀ σ₁ ∈ pcs, ∀ σ₂ ∈ pcs,
         annTriSet σ₁ ∩ annTriSet σ₂ =
           convexHull ℝ (spbTriVertSet σ₁ ∩ spbTriVertSet σ₂)) ∧
       Q = {y ∈ annTriSet τ | t_minus ≤ (Ψ_inv y) 2 ∧ (Ψ_inv y) 2 ≤ t_plus} ∧
       annTriSet τ = annSurfCarrier pcs ∪ Q ∧
       (∀ σ ∈ pcs,
         {y ∈ annTriSet σ | (Ψ_inv y) 2 = t_minus} =
           convexHull ℝ (spbTriVertSet σ ∩ ({a_m, a_mp1} : Set R3)) ∧
         {y ∈ annTriSet σ | (Ψ_inv y) 2 = t_plus} =
           convexHull ℝ (spbTriVertSet σ ∩ ({b_m, b_mp1} : Set R3)))) :=
by
  
  have hComb2 : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (q₀ q₁ : E) (w₀ w₁ : ℝ),
      0 ≤ w₀ → 0 ≤ w₁ → w₀ + w₁ = 1 →
      w₀ • q₀ + w₁ • q₁ ∈ convexHull ℝ ({q₀, q₁} : Set E) := by
    intro E _ _ q₀ q₁ w₀ w₁ hw₀ hw₁ hsum
    exact convex_convexHull ℝ ({q₀, q₁} : Set E)
      (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp))
      hw₀ hw₁ hsum

  have hComb3 : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (q₀ q₁ q₂ : E) (w₀ w₁ w₂ : ℝ),
      0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → w₀ + w₁ + w₂ = 1 →
      w₀ • q₀ + w₁ • q₁ + w₂ • q₂ ∈ convexHull ℝ ({q₀, q₁, q₂} : Set E) := by
    intro E _ _ q₀ q₁ q₂ w₀ w₁ w₂ hw₀ hw₁ hw₂ hsum
    by_cases hw12 : w₁ + w₂ = 0
    · have hw₁0 : w₁ = 0 := by linarith
      have hw₂0 : w₂ = 0 := by linarith
      have hw₀1 : w₀ = 1 := by linarith
      rw [hw₀1, hw₁0, hw₂0, one_smul, zero_smul, zero_smul, add_zero, add_zero]
      exact subset_convexHull ℝ _ (by simp)
    · have hw12_pos : 0 < w₁ + w₂ := lt_of_le_of_ne (by linarith) (Ne.symm hw12)
      let α : ℝ := w₁ / (w₁ + w₂)
      let β : ℝ := w₂ / (w₁ + w₂)
      have hα0 : 0 ≤ α := div_nonneg hw₁ (le_of_lt hw12_pos)
      have hβ0 : 0 ≤ β := div_nonneg hw₂ (le_of_lt hw12_pos)
      have hαβ : α + β = 1 := by
        dsimp only [α, β]
        rw [← add_div, div_self hw12]
      have hz : α • q₁ + β • q₂ ∈ convexHull ℝ ({q₀, q₁, q₂} : Set E) :=
        convex_convexHull ℝ _
          (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp))
          hα0 hβ0 hαβ
      have hcomb : w₀ • q₀ + (w₁ + w₂) • (α • q₁ + β • q₂) ∈
          convexHull ℝ ({q₀, q₁, q₂} : Set E) :=
        convex_convexHull ℝ _
          (subset_convexHull ℝ _ (by simp))
          hz hw₀ (le_of_lt hw12_pos) (by linarith)
      have hEq : w₀ • q₀ + (w₁ + w₂) • (α • q₁ + β • q₂) =
          w₀ • q₀ + w₁ • q₁ + w₂ • q₂ := by
        rw [smul_add, smul_smul, smul_smul]
        have h1 : (w₁ + w₂) * α = w₁ := mul_div_cancel₀ w₁ hw12
        have h2 : (w₁ + w₂) * β = w₂ := mul_div_cancel₀ w₂ hw12
        rw [h1, h2, add_assoc]
      rwa [hEq] at hcomb

  have hComb4_trap : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (q₀ q₁ q₂ q₃ : E) (μ θ : ℝ),
      0 ≤ μ → μ ≤ 1 → 0 ≤ θ → θ ≤ 1 →
      (1 - μ) • (θ • q₀ + (1 - θ) • q₁) + μ • (θ • q₂ + (1 - θ) • q₃) ∈
        convexHull ℝ ({q₀, q₁, q₂, q₃} : Set E) := by
    intro E _ _ q₀ q₁ q₂ q₃ μ θ hμ0 hμ1 hθ0 hθ1
    have hu_m : θ • q₀ + (1 - θ) • q₁ ∈ convexHull ℝ ({q₀, q₁, q₂, q₃} : Set E) :=
      convex_convexHull ℝ _
        (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp))
        hθ0 (by linarith) (by ring)
    have hu_p : θ • q₂ + (1 - θ) • q₃ ∈ convexHull ℝ ({q₀, q₁, q₂, q₃} : Set E) :=
      convex_convexHull ℝ _
        (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp))
        hθ0 (by linarith) (by ring)
    exact convex_convexHull ℝ _ hu_m hu_p (by linarith) hμ0 (by ring)

  have hHalfLe2D : ∀ c₁ c₂ d : ℝ, Convex ℝ {x : ℝ × ℝ | c₁ * x.1 + c₂ * x.2 ≤ d} := by
    intro c₁ c₂ d x hx y hy α β hα hβ hαβ
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    calc c₁ * (α * x.1 + β * y.1) + c₂ * (α * x.2 + β * y.2)
        = α * (c₁ * x.1 + c₂ * x.2) + β * (c₁ * y.1 + c₂ * y.2) := by ring
      _ ≤ α * d + β * d :=
          add_le_add (mul_le_mul_of_nonneg_left hx hα) (mul_le_mul_of_nonneg_left hy hβ)
      _ = (α + β) * d := by ring
      _ = d := by rw [hαβ, one_mul]

  have hHalfGe2D : ∀ c₁ c₂ d : ℝ, Convex ℝ {x : ℝ × ℝ | d ≤ c₁ * x.1 + c₂ * x.2} := by
    intro c₁ c₂ d x hx y hy α β hα hβ hαβ
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    calc d = (α + β) * d := by rw [hαβ, one_mul]
      _ = α * d + β * d := by ring
      _ ≤ α * (c₁ * x.1 + c₂ * x.2) + β * (c₁ * y.1 + c₂ * y.2) :=
          add_le_add (mul_le_mul_of_nonneg_left hx hα) (mul_le_mul_of_nonneg_left hy hβ)
      _ = c₁ * (α * x.1 + β * y.1) + c₂ * (α * x.2 + β * y.2) := by ring

  
  have hCase1 : ∀ (Ψ_inv : R3 → R3) (B : R3 →ᵃ[ℝ] R3) (t_minus t_plus : ℝ)
      (e_m e_mp1 : R3 × R3) (τ : AnnTri3),
      ¬ Collinear ℝ (spbTriVertSet τ) →
      Set.EqOn Ψ_inv B (annTriSet τ) →
      t_minus < t_plus →
      (Ψ_inv e_m.1) 2 < t_minus →
      t_plus < (Ψ_inv e_m.2) 2 →
      t_plus < (Ψ_inv e_mp1.2) 2 →
      e_m.1 = e_mp1.1 →
      spbTriVertSet τ = {e_m.1, e_m.2, e_mp1.2} →
      (let a_m := spbEdgePt3D Ψ_inv e_m t_minus
       let a_mp1 := spbEdgePt3D Ψ_inv e_mp1 t_minus
       let b_m := spbEdgePt3D Ψ_inv e_m t_plus
       let b_mp1 := spbEdgePt3D Ψ_inv e_mp1 t_plus
       let pcs := spbExPieceAt Ψ_inv t_minus t_plus e_m e_mp1
       let Q := convexHull ℝ ({a_m, a_mp1, b_m, b_mp1} : Set R3)
       pcs.Nodup ∧
       (∀ σ ∈ pcs, ¬ Collinear ℝ (spbTriVertSet σ) ∧ annTriSet σ ⊆ annTriSet τ) ∧
       (∀ σ ∈ pcs,
         (∀ y ∈ annTriSet σ, (Ψ_inv y) 2 ≤ t_minus) ∨
         (∀ y ∈ annTriSet σ, t_plus ≤ (Ψ_inv y) 2)) ∧
       (∀ σ₁ ∈ pcs, ∀ σ₂ ∈ pcs,
         annTriSet σ₁ ∩ annTriSet σ₂ =
           convexHull ℝ (spbTriVertSet σ₁ ∩ spbTriVertSet σ₂)) ∧
       Q = {y ∈ annTriSet τ | t_minus ≤ (Ψ_inv y) 2 ∧ (Ψ_inv y) 2 ≤ t_plus} ∧
       annTriSet τ = annSurfCarrier pcs ∪ Q ∧
       (∀ σ ∈ pcs,
         {y ∈ annTriSet σ | (Ψ_inv y) 2 = t_minus} =
           convexHull ℝ (spbTriVertSet σ ∩ ({a_m, a_mp1} : Set R3)) ∧
         {y ∈ annTriSet σ | (Ψ_inv y) 2 = t_plus} =
           convexHull ℝ (spbTriVertSet σ ∩ ({b_m, b_mp1} : Set R3)))) := by
    intro Ψ_inv B t_minus t_plus e_m e_mp1 τ hNC hEqOn ht_mp hlo_m hhi_m hhi_mp1 he1 hVτ
    dsimp only
    let p₀ : R3 := e_m.1
    let p₁ : R3 := e_m.2
    let p₂ : R3 := e_mp1.2
    have hNC_p : ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) := by
      rwa [hVτ] at hNC
    have hAnnτ_eq : annTriSet τ = convexHull ℝ ({p₀, p₁, p₂} : Set R3) := by
      change convexHull ℝ (spbTriVertSet τ) = _
      rw [hVτ]
    have hp₀_mem : p₀ ∈ annTriSet τ := by rw [hAnnτ_eq]; exact subset_convexHull ℝ _ (by simp)
    have hp₁_mem : p₁ ∈ annTriSet τ := by rw [hAnnτ_eq]; exact subset_convexHull ℝ _ (by simp)
    have hp₂_mem : p₂ ∈ annTriSet τ := by rw [hAnnτ_eq]; exact subset_convexHull ℝ _ (by simp)

    let h₀ : ℝ := (B p₀) 2
    let h₁ : ℝ := (B p₁) 2
    let h₂ : ℝ := (B p₂) 2
    have hh₀_eq : (Ψ_inv e_m.1) 2 = h₀ := congrArg (fun v : R3 => v 2) (hEqOn hp₀_mem)
    have hh₀_eq' : (Ψ_inv e_mp1.1) 2 = h₀ := by rw [← he1]; exact hh₀_eq
    have hh₁_eq : (Ψ_inv e_m.2) 2 = h₁ := congrArg (fun v : R3 => v 2) (hEqOn hp₁_mem)
    have hh₂_eq : (Ψ_inv e_mp1.2) 2 = h₂ := congrArg (fun v : R3 => v 2) (hEqOn hp₂_mem)

    have hh₀_lt_tm : h₀ < t_minus := by linarith
    have htp_lt_h₁ : t_plus < h₁ := by linarith
    have htp_lt_h₂ : t_plus < h₂ := by linarith
    have htm_sub_pos : 0 < t_minus - h₀ := by linarith
    have htp_sub_pos : 0 < t_plus - h₀ := by linarith
    have hh₁_sub_pos : 0 < h₁ - h₀ := by linarith
    have hh₂_sub_pos : 0 < h₂ - h₀ := by linarith

    let lam1_m : ℝ := spbEdgeLam Ψ_inv e_m t_minus
    let lam1_p : ℝ := spbEdgeLam Ψ_inv e_m t_plus
    let lam2_m : ℝ := spbEdgeLam Ψ_inv e_mp1 t_minus
    let lam2_p : ℝ := spbEdgeLam Ψ_inv e_mp1 t_plus
    let κ : ℝ := (t_minus - h₀) / (t_plus - h₀)

    have hlam1_m_val : lam1_m = (t_minus - h₀) / (h₁ - h₀) := by
      dsimp only [lam1_m, spbEdgeLam]; rw [hh₀_eq, hh₁_eq]
    have hlam1_p_val : lam1_p = (t_plus - h₀) / (h₁ - h₀) := by
      dsimp only [lam1_p, spbEdgeLam]; rw [hh₀_eq, hh₁_eq]
    have hlam2_m_val : lam2_m = (t_minus - h₀) / (h₂ - h₀) := by
      dsimp only [lam2_m, spbEdgeLam]; rw [hh₀_eq', hh₂_eq]
    have hlam2_p_val : lam2_p = (t_plus - h₀) / (h₂ - h₀) := by
      dsimp only [lam2_p, spbEdgeLam]; rw [hh₀_eq', hh₂_eq]

    have hlam1_m_pos : 0 < lam1_m := by rw [hlam1_m_val]; exact div_pos htm_sub_pos hh₁_sub_pos
    have hlam1_p_pos : 0 < lam1_p := by rw [hlam1_p_val]; exact div_pos htp_sub_pos hh₁_sub_pos
    have hlam1_p_lt1 : lam1_p < 1 := by
      rw [hlam1_p_val, div_lt_one hh₁_sub_pos]; linarith
    have hlam2_m_pos : 0 < lam2_m := by rw [hlam2_m_val]; exact div_pos htm_sub_pos hh₂_sub_pos
    have hlam2_p_pos : 0 < lam2_p := by rw [hlam2_p_val]; exact div_pos htp_sub_pos hh₂_sub_pos
    have hlam2_p_lt1 : lam2_p < 1 := by
      rw [hlam2_p_val, div_lt_one hh₂_sub_pos]; linarith
    have hκ_pos : 0 < κ := div_pos htm_sub_pos htp_sub_pos
    have hκ_lt1 : κ < 1 := by dsimp only [κ]; rw [div_lt_one htp_sub_pos]; linarith
    have hlam1_m_κ : lam1_m = κ * lam1_p := by
      rw [hlam1_m_val, hlam1_p_val]; dsimp only [κ]
      field_simp [ne_of_gt htp_sub_pos, ne_of_gt hh₁_sub_pos]
    have hlam2_m_κ : lam2_m = κ * lam2_p := by
      rw [hlam2_m_val, hlam2_p_val]; dsimp only [κ]
      field_simp [ne_of_gt htp_sub_pos, ne_of_gt hh₂_sub_pos]
    have hlam1_m_lt1 : lam1_m < 1 := by
      calc lam1_m = κ * lam1_p := hlam1_m_κ
        _ < 1 * 1 := mul_lt_mul'' hκ_lt1 hlam1_p_lt1 (le_of_lt hκ_pos) (le_of_lt hlam1_p_pos)
        _ = 1 := one_mul 1
    have hlam2_m_lt1 : lam2_m < 1 := by
      calc lam2_m = κ * lam2_p := hlam2_m_κ
        _ < 1 * 1 := mul_lt_mul'' hκ_lt1 hlam2_p_lt1 (le_of_lt hκ_pos) (le_of_lt hlam2_p_pos)
        _ = 1 := one_mul 1

    
    let q₀ : ℝ × ℝ := (0, 0)
    let q₁ : ℝ × ℝ := (1, 0)
    let q₂ : ℝ × ℝ := (0, 1)
    let a₁_hat : ℝ × ℝ := (lam1_m, 0)
    let a₂_hat : ℝ × ℝ := (0, lam2_m)
    let b₁_hat : ℝ × ℝ := (lam1_p, 0)
    let b₂_hat : ℝ × ℝ := (0, lam2_p)
    let r_fn : ℝ × ℝ → ℝ := fun x => x.1 / lam1_p + x.2 / lam2_p

    let V₁ : Set (ℝ × ℝ) := {q₀, a₁_hat, a₂_hat}
    let V₂ : Set (ℝ × ℝ) := {b₁_hat, q₁, q₂}
    let V₃ : Set (ℝ × ℝ) := {b₁_hat, q₂, b₂_hat}
    let A_cut : Set (ℝ × ℝ) := {a₁_hat, a₂_hat}
    let B_cut : Set (ℝ × ℝ) := {b₁_hat, b₂_hat}

    let τ_hat : Set (ℝ × ℝ) := convexHull ℝ ({q₀, q₁, q₂} : Set (ℝ × ℝ))
    let σ₁_hat : Set (ℝ × ℝ) := convexHull ℝ V₁
    let σ₂_hat : Set (ℝ × ℝ) := convexHull ℝ V₂
    let σ₃_hat : Set (ℝ × ℝ) := convexHull ℝ V₃
    let Q_hat : Set (ℝ × ℝ) := convexHull ℝ ({a₁_hat, a₂_hat, b₁_hat, b₂_hat} : Set (ℝ × ℝ))

    have hr_conv_le : ∀ d : ℝ, Convex ℝ {x : ℝ × ℝ | r_fn x ≤ d} := by
      intro d
      have hEq : {x : ℝ × ℝ | r_fn x ≤ d} =
          {x : ℝ × ℝ | (1 / lam1_p) * x.1 + (1 / lam2_p) * x.2 ≤ d} := by
        ext x; simp only [r_fn, Set.mem_ofPred_eq]; ring_nf
      rw [hEq]; exact hHalfLe2D _ _ _

    have hr_conv_ge : ∀ d : ℝ, Convex ℝ {x : ℝ × ℝ | d ≤ r_fn x} := by
      intro d
      have hEq : {x : ℝ × ℝ | d ≤ r_fn x} =
          {x : ℝ × ℝ | d ≤ (1 / lam1_p) * x.1 + (1 / lam2_p) * x.2} := by
        ext x; simp only [r_fn, Set.mem_ofPred_eq]; ring_nf
      rw [hEq]; exact hHalfGe2D _ _ _

    have hr_a1 : r_fn a₁_hat = κ := by
      dsimp only [r_fn, a₁_hat]; rw [hlam1_m_κ]; field_simp [ne_of_gt hlam1_p_pos]; ring
    have hr_a2 : r_fn a₂_hat = κ := by
      dsimp only [r_fn, a₂_hat]; rw [hlam2_m_κ]; field_simp [ne_of_gt hlam2_p_pos]; ring
    have hr_b1 : r_fn b₁_hat = 1 := by
      dsimp only [r_fn, b₁_hat]; field_simp [ne_of_gt hlam1_p_pos]; ring
    have hr_b2 : r_fn b₂_hat = 1 := by
      dsimp only [r_fn, b₂_hat]; field_simp [ne_of_gt hlam2_p_pos]; ring

    have hτ_hat_H : τ_hat = {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1} := by
      apply Set.Subset.antisymm
      · refine convexHull_min ?_ ?_
        · rintro x (rfl | rfl | rfl) <;> simp [q₀, q₁, q₂]
        · have hEq : {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1} =
              {x : ℝ × ℝ | 0 ≤ 1 * x.1 + 0 * x.2} ∩
              ({x : ℝ × ℝ | 0 ≤ 0 * x.1 + 1 * x.2} ∩
               {x : ℝ × ℝ | 1 * x.1 + 1 * x.2 ≤ 1}) := by
            ext x; simp
          rw [hEq]
          exact (hHalfGe2D 1 0 0).inter ((hHalfGe2D 0 1 0).inter (hHalfLe2D 1 1 1))
      · rintro ⟨u, v⟩ ⟨hu, hv, huv⟩
        have hmem := hComb3 q₀ q₁ q₂ (1 - u - v) u v (by linarith) hu hv (by ring)
        have hpt : (1 - u - v) • q₀ + u • q₁ + v • q₂ = (u, v) := by
          ext <;> simp [q₀, q₁, q₂]
        rwa [hpt] at hmem

    have hσ₁_hat_H : σ₁_hat = {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ r_fn x ≤ κ} := by
      apply Set.Subset.antisymm
      · refine convexHull_min ?_ ?_
        · rintro x (rfl | rfl | rfl)
          · exact ⟨le_rfl, le_rfl, by simp [r_fn, q₀, le_of_lt hκ_pos]⟩
          · exact ⟨le_of_lt hlam1_m_pos, le_rfl, le_of_eq hr_a1⟩
          · exact ⟨le_rfl, le_of_lt hlam2_m_pos, le_of_eq hr_a2⟩
        · have hEq : {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ r_fn x ≤ κ} =
              {x : ℝ × ℝ | 0 ≤ 1 * x.1 + 0 * x.2} ∩
              ({x : ℝ × ℝ | 0 ≤ 0 * x.1 + 1 * x.2} ∩
               {x : ℝ × ℝ | r_fn x ≤ κ}) := by
            ext x; simp
          rw [hEq]
          exact (hHalfGe2D 1 0 0).inter ((hHalfGe2D 0 1 0).inter (hr_conv_le κ))
      · rintro ⟨u, v⟩ ⟨hu, hv, hr_le⟩
        have hsum_le : u / lam1_m + v / lam2_m ≤ 1 := by
          have hEq : u / lam1_m + v / lam2_m = r_fn (u, v) / κ := by
            dsimp only [r_fn]
            rw [hlam1_m_κ, hlam2_m_κ]
            field_simp [ne_of_gt hκ_pos, ne_of_gt hlam1_p_pos, ne_of_gt hlam2_p_pos]
          rw [hEq, div_le_one hκ_pos]
          exact hr_le
        have hv1 : 0 ≤ u / lam1_m := div_nonneg hu (le_of_lt hlam1_m_pos)
        have hv2 : 0 ≤ v / lam2_m := div_nonneg hv (le_of_lt hlam2_m_pos)
        have hmem := hComb3 q₀ a₁_hat a₂_hat (1 - u / lam1_m - v / lam2_m)
          (u / lam1_m) (v / lam2_m) (by linarith) hv1 hv2 (by ring)
        have hpt : (1 - u / lam1_m - v / lam2_m) • q₀ +
            (u / lam1_m) • a₁_hat + (v / lam2_m) • a₂_hat = (u, v) := by
          ext <;> simp [q₀, a₁_hat, a₂_hat]
          · exact div_mul_cancel₀ u (ne_of_gt hlam1_m_pos)
          · exact div_mul_cancel₀ v (ne_of_gt hlam2_m_pos)
        rwa [hpt] at hmem

    have hσ₂_hat_H : σ₂_hat =
        {x : ℝ × ℝ | 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1 ∧ lam1_p * (1 - x.2) ≤ x.1} := by
      apply Set.Subset.antisymm
      · refine convexHull_min ?_ ?_
        · rintro x (rfl | rfl | rfl)
          · exact ⟨le_rfl, by simp [b₁_hat, le_of_lt hlam1_p_lt1], by simp [b₁_hat]⟩
          · exact ⟨le_rfl, by simp [q₁], by simp [q₁, le_of_lt hlam1_p_lt1]⟩
          · exact ⟨by norm_num [q₂], by norm_num [q₂], by simp [q₂]⟩
        · have hEq : {x : ℝ × ℝ | 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1 ∧ lam1_p * (1 - x.2) ≤ x.1} =
              {x : ℝ × ℝ | 0 ≤ 0 * x.1 + 1 * x.2} ∩
              ({x : ℝ × ℝ | 1 * x.1 + 1 * x.2 ≤ 1} ∩
               {x : ℝ × ℝ | lam1_p ≤ 1 * x.1 + lam1_p * x.2}) := by
            ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, zero_mul, zero_add, one_mul]
            exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, by linarith⟩,
              fun ⟨h1, h2, h3⟩ => ⟨h1, h2, by linarith⟩⟩
          rw [hEq]
          exact (hHalfGe2D 0 1 0).inter ((hHalfLe2D 1 1 1).inter (hHalfGe2D 1 lam1_p lam1_p))
      · rintro ⟨u, v⟩ ⟨hv, huv, hsep⟩
        have h1m : 0 < 1 - lam1_p := by linarith
        let w₀ : ℝ := (1 - u - v) / (1 - lam1_p)
        let w₁ : ℝ := (u - lam1_p * (1 - v)) / (1 - lam1_p)
        let w₂ : ℝ := v
        have hw₀ : 0 ≤ w₀ := div_nonneg (by linarith) (le_of_lt h1m)
        have hw₁ : 0 ≤ w₁ := div_nonneg (by linarith) (le_of_lt h1m)
        have hwsum : w₀ + w₁ + w₂ = 1 := by
          dsimp only [w₀, w₁, w₂]; field_simp [ne_of_gt h1m]; ring
        have hmem := hComb3 b₁_hat q₁ q₂ w₀ w₁ w₂ hw₀ hw₁ hv hwsum
        have hpt : w₀ • b₁_hat + w₁ • q₁ + w₂ • q₂ = (u, v) := by
          ext <;> simp [b₁_hat, q₁, q₂, w₀, w₁, w₂]
          field_simp [ne_of_gt h1m]; ring
        rwa [hpt] at hmem

    have hσ₃_hat_H : σ₃_hat =
        {x : ℝ × ℝ | 0 ≤ x.1 ∧ x.1 ≤ lam1_p * (1 - x.2) ∧ 1 ≤ r_fn x} := by
      apply Set.Subset.antisymm
      · refine convexHull_min ?_ ?_
        · rintro x (rfl | rfl | rfl)
          · exact ⟨le_of_lt hlam1_p_pos, by simp [b₁_hat], le_of_eq hr_b1.symm⟩
          · refine ⟨by simp [q₂], by simp [q₂], ?_⟩
            dsimp only [r_fn, q₂]
            rw [zero_div, zero_add, one_le_div hlam2_p_pos]
            exact le_of_lt hlam2_p_lt1
          · refine ⟨by simp [b₂_hat], ?_, le_of_eq hr_b2.symm⟩
            dsimp only [b₂_hat]
            exact mul_nonneg (le_of_lt hlam1_p_pos) (by linarith)
        · have hEq : {x : ℝ × ℝ | 0 ≤ x.1 ∧ x.1 ≤ lam1_p * (1 - x.2) ∧ 1 ≤ r_fn x} =
              {x : ℝ × ℝ | 0 ≤ 1 * x.1 + 0 * x.2} ∩
              ({x : ℝ × ℝ | 1 * x.1 + lam1_p * x.2 ≤ lam1_p} ∩
               {x : ℝ × ℝ | 1 ≤ r_fn x}) := by
            ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, one_mul, zero_mul, add_zero]
            exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, by linarith, h3⟩,
              fun ⟨h1, h2, h3⟩ => ⟨h1, by linarith, h3⟩⟩
          rw [hEq]
          exact (hHalfGe2D 1 0 0).inter ((hHalfLe2D 1 lam1_p lam1_p).inter (hr_conv_ge 1))
      · rintro ⟨u, v⟩ ⟨hu, hsep, hr_ge⟩
        have h1m2 : 0 < 1 - lam2_p := by linarith
        let η₀ : ℝ := u / lam1_p
        let η₁ : ℝ := (lam2_p / (1 - lam2_p)) * (r_fn (u, v) - 1)
        let η₂ : ℝ := (lam1_p * (1 - v) - u) / (lam1_p * (1 - lam2_p))
        have hη₀ : 0 ≤ η₀ := div_nonneg hu (le_of_lt hlam1_p_pos)
        have hη₁ : 0 ≤ η₁ :=
          mul_nonneg (div_nonneg (le_of_lt hlam2_p_pos) (le_of_lt h1m2)) (by linarith)
        have hη₂ : 0 ≤ η₂ :=
          div_nonneg (by linarith) (le_of_lt (mul_pos hlam1_p_pos h1m2))
        have hηsum : η₀ + η₁ + η₂ = 1 := by
          dsimp only [η₀, η₁, η₂, r_fn]
          field_simp [ne_of_gt hlam1_p_pos, ne_of_gt hlam2_p_pos, ne_of_gt h1m2]
          ring
        have hmem := hComb3 b₁_hat q₂ b₂_hat η₀ η₁ η₂ hη₀ hη₁ hη₂ hηsum
        have hpt : η₀ • b₁_hat + η₁ • q₂ + η₂ • b₂_hat = (u, v) := by
          ext <;> simp [b₁_hat, q₂, b₂_hat, η₀, η₁, η₂, r_fn]
          · exact div_mul_cancel₀ u (ne_of_gt hlam1_p_pos)
          · field_simp [ne_of_gt hlam1_p_pos, ne_of_gt hlam2_p_pos, ne_of_gt h1m2]
            ring
        rwa [hpt] at hmem

    have hQ_hat_H : Q_hat = {x ∈ τ_hat | κ ≤ r_fn x ∧ r_fn x ≤ 1} := by
      apply Set.Subset.antisymm
      · refine convexHull_min ?_ ?_
        · rintro x (rfl | rfl | rfl | rfl)
          · rw [Set.mem_ofPred_eq, hτ_hat_H]
            exact ⟨⟨le_of_lt hlam1_m_pos, le_rfl, by simp [a₁_hat, le_of_lt hlam1_m_lt1]⟩,
              le_of_eq hr_a1.symm, hr_a1 ▸ le_of_lt hκ_lt1⟩
          · rw [Set.mem_ofPred_eq, hτ_hat_H]
            exact ⟨⟨le_rfl, le_of_lt hlam2_m_pos, by simp [a₂_hat, le_of_lt hlam2_m_lt1]⟩,
              le_of_eq hr_a2.symm, hr_a2 ▸ le_of_lt hκ_lt1⟩
          · rw [Set.mem_ofPred_eq, hτ_hat_H]
            exact ⟨⟨le_of_lt hlam1_p_pos, le_rfl, by simp [b₁_hat, le_of_lt hlam1_p_lt1]⟩,
              hr_b1 ▸ le_of_lt hκ_lt1, le_of_eq hr_b1⟩
          · rw [Set.mem_ofPred_eq, hτ_hat_H]
            exact ⟨⟨le_rfl, le_of_lt hlam2_p_pos, by simp [b₂_hat, le_of_lt hlam2_p_lt1]⟩,
              hr_b2 ▸ le_of_lt hκ_lt1, le_of_eq hr_b2⟩
        · have hEq : {x ∈ τ_hat | κ ≤ r_fn x ∧ r_fn x ≤ 1} =
              τ_hat ∩ ({x : ℝ × ℝ | κ ≤ r_fn x} ∩ {x : ℝ × ℝ | r_fn x ≤ 1}) := by
            ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
          rw [hEq]
          exact (convex_convexHull ℝ _).inter ((hr_conv_ge κ).inter (hr_conv_le 1))
      · rintro ⟨u, v⟩ ⟨hmem_τ, hr_ge, hr_le⟩
        rw [hτ_hat_H] at hmem_τ
        rcases hmem_τ with ⟨hu, hv, _⟩
        let R : ℝ := r_fn (u, v)
        have hR_pos : 0 < R := lt_of_lt_of_le hκ_pos hr_ge
        have hR_ne : R ≠ 0 := ne_of_gt hR_pos
        have h1mk : 0 < 1 - κ := by linarith
        let μ : ℝ := (R - κ) / (1 - κ)
        let θ : ℝ := (u / lam1_p) / R
        have hμ0 : 0 ≤ μ := div_nonneg (by dsimp only [R]; linarith) (le_of_lt h1mk)
        have hμ1 : μ ≤ 1 := by dsimp only [μ, R]; rw [div_le_one h1mk]; linarith
        have hθ0 : 0 ≤ θ := div_nonneg (div_nonneg hu (le_of_lt hlam1_p_pos)) (le_of_lt hR_pos)
        have h1mθ_eq : 1 - θ = (v / lam2_p) / R := by
          have hR_def : R - u / lam1_p = v / lam2_p := by dsimp only [R, r_fn]; ring
          calc 1 - θ = (R - u / lam1_p) / R := by dsimp only [θ]; rw [sub_div, div_self hR_ne]
            _ = (v / lam2_p) / R := by rw [hR_def]
        have hθ1 : θ ≤ 1 := by
          have h1mθ_nonneg : 0 ≤ 1 - θ := by
            rw [h1mθ_eq]
            exact div_nonneg (div_nonneg hv (le_of_lt hlam2_p_pos)) (le_of_lt hR_pos)
          linarith
        have hμ_comb : (1 - μ) * κ + μ = R := by
          dsimp only [μ]; field_simp [ne_of_gt h1mk]; ring
        have hmem := hComb4_trap a₁_hat a₂_hat b₁_hat b₂_hat μ θ hμ0 hμ1 hθ0 hθ1
        have hpt : (1 - μ) • (θ • a₁_hat + (1 - θ) • a₂_hat) +
            μ • (θ • b₁_hat + (1 - θ) • b₂_hat) = (u, v) := by
          ext
          · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul,
              a₁_hat, a₂_hat, b₁_hat, b₂_hat, hlam1_m_κ]
            calc (1 - μ) * (θ * (κ * lam1_p) + (1 - θ) * 0) +
                   μ * (θ * lam1_p + (1 - θ) * 0)
                = θ * lam1_p * ((1 - μ) * κ + μ) := by ring
              _ = ((u / lam1_p) / R) * lam1_p * R := by rw [hμ_comb]
              _ = u := by field_simp [hR_ne, ne_of_gt hlam1_p_pos]
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul,
              a₁_hat, a₂_hat, b₁_hat, b₂_hat, hlam2_m_κ]
            calc (1 - μ) * (θ * 0 + (1 - θ) * (κ * lam2_p)) +
                   μ * (θ * 0 + (1 - θ) * lam2_p)
                = (1 - θ) * lam2_p * ((1 - μ) * κ + μ) := by ring
              _ = ((v / lam2_p) / R) * lam2_p * R := by rw [h1mθ_eq, hμ_comb]
              _ = v := by field_simp [hR_ne, ne_of_gt hlam2_p_pos]
        rwa [hpt] at hmem

    
    have hSub_σ1_τ : σ₁_hat ⊆ τ_hat := by
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      rintro x (rfl | rfl | rfl) <;> rw [hτ_hat_H]
      · simp [q₀]
      · simp [a₁_hat, le_of_lt hlam1_m_pos, le_of_lt hlam1_m_lt1]
      · simp [a₂_hat, le_of_lt hlam2_m_pos, le_of_lt hlam2_m_lt1]

    have hSub_σ2_τ : σ₂_hat ⊆ τ_hat := by
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      rintro x (rfl | rfl | rfl) <;> rw [hτ_hat_H]
      · simp [b₁_hat, le_of_lt hlam1_p_pos, le_of_lt hlam1_p_lt1]
      · simp [q₁]
      · norm_num [q₂]

    have hSub_σ3_τ : σ₃_hat ⊆ τ_hat := by
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      rintro x (rfl | rfl | rfl) <;> rw [hτ_hat_H]
      · simp [b₁_hat, le_of_lt hlam1_p_pos, le_of_lt hlam1_p_lt1]
      · norm_num [q₂]
      · simp [b₂_hat, le_of_lt hlam2_p_pos, le_of_lt hlam2_p_lt1]

    have hσ₂_r_ge1 : ∀ x ∈ σ₂_hat, 1 ≤ r_fn x ∧ (r_fn x = 1 → x = b₁_hat) := by
      rintro ⟨u, v⟩ hx
      rw [hσ₂_hat_H] at hx
      rcases hx with ⟨hv0, _, hsep⟩
      have hterm1 : 1 - v ≤ u / lam1_p := (le_div_iff₀ hlam1_p_pos).mpr (by linarith)
      have hcoef : 0 < (1 - lam2_p) / lam2_p := div_pos (by linarith) hlam2_p_pos
      have hterm2 : 0 ≤ ((1 - lam2_p) / lam2_p) * v := mul_nonneg (le_of_lt hcoef) hv0
      have hr_id : r_fn (u, v) - 1 = (u / lam1_p - (1 - v)) + ((1 - lam2_p) / lam2_p) * v := by
        dsimp only [r_fn]
        field_simp [ne_of_gt hlam1_p_pos, ne_of_gt hlam2_p_pos]
        ring
      refine ⟨by linarith, fun hr1 => ?_⟩
      have hv_zero : v = 0 := by
        rcases eq_or_lt_of_le hv0 with h0 | hv_pos
        · exact h0.symm
        · exfalso
          have hpos2 : 0 < ((1 - lam2_p) / lam2_p) * v := mul_pos hcoef hv_pos
          linarith
      have hu_eq : u = lam1_p := by
        dsimp only [r_fn] at hr1
        rw [hv_zero, zero_div, add_zero, div_eq_one_iff_eq (ne_of_gt hlam1_p_pos)] at hr1
        exact hr1
      ext <;> simp [b₁_hat, hu_eq, hv_zero]

    have hPart2D : τ_hat = (σ₁_hat ∪ σ₂_hat ∪ σ₃_hat) ∪ Q_hat := by
      apply Set.Subset.antisymm
      · intro x hx
        have hxH : 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1 := by rwa [hτ_hat_H] at hx
        rcases le_or_gt (r_fn x) κ with hr_le_k | hr_gt_k
        · left; left; left
          rw [hσ₁_hat_H]; exact ⟨hxH.1, hxH.2.1, hr_le_k⟩
        · rcases le_or_gt (r_fn x) 1 with hr_le_1 | hr_gt_1
          · right
            rw [hQ_hat_H]; exact ⟨hx, le_of_lt hr_gt_k, hr_le_1⟩
          · rcases le_total (lam1_p * (1 - x.2)) x.1 with hsep2 | hsep3
            · left; left; right
              rw [hσ₂_hat_H]; exact ⟨hxH.2.1, hxH.2.2, hsep2⟩
            · left; right
              rw [hσ₃_hat_H]; exact ⟨hxH.1, hsep3, le_of_lt hr_gt_1⟩
      · rintro x (((hx | hx) | hx) | hx)
        · exact hSub_σ1_τ hx
        · exact hSub_σ2_τ hx
        · exact hSub_σ3_τ hx
        · rw [hQ_hat_H] at hx; exact hx.1

    have hInter2D : ∀ {A B : Set (ℝ × ℝ)},
        convexHull ℝ A ∩ convexHull ℝ B ⊆ convexHull ℝ (A ∩ B) →
        convexHull ℝ A ∩ convexHull ℝ B = convexHull ℝ (A ∩ B) := by
      intro A B hsub
      exact Set.Subset.antisymm hsub (fun x hx =>
        ⟨convexHull_mono Set.inter_subset_left hx, convexHull_mono Set.inter_subset_right hx⟩)

    have hInter_12 : σ₁_hat ∩ σ₂_hat = convexHull ℝ (V₁ ∩ V₂) := by
      apply hInter2D
      rintro x ⟨hx1, hx2⟩
      change x ∈ σ₁_hat at hx1
      rw [hσ₁_hat_H] at hx1
      have hge1 := (hσ₂_r_ge1 x hx2).1
      linarith [hx1.2.2]

    have hInter_13 : σ₁_hat ∩ σ₃_hat = convexHull ℝ (V₁ ∩ V₃) := by
      apply hInter2D
      rintro x ⟨hx1, hx3⟩
      change x ∈ σ₁_hat at hx1
      change x ∈ σ₃_hat at hx3
      rw [hσ₁_hat_H] at hx1
      rw [hσ₃_hat_H] at hx3
      linarith [hx1.2.2, hx3.2.2]

    have hInter_23_sub : σ₂_hat ∩ σ₃_hat ⊆ convexHull ℝ ({b₁_hat, q₂} : Set (ℝ × ℝ)) := by
      rintro ⟨u, v⟩ ⟨hx2, hx3⟩
      rw [hσ₂_hat_H] at hx2
      rw [hσ₃_hat_H] at hx3
      have hu_eq : u = lam1_p * (1 - v) := le_antisymm hx3.2.1 hx2.2.2
      have hv_le1 : v ≤ 1 := by
        have hmul_nonneg : 0 ≤ lam1_p * (1 - v) := hu_eq ▸ hx3.1
        have h1mv : 0 ≤ 1 - v := nonneg_of_mul_nonneg_right hmul_nonneg hlam1_p_pos
        linarith
      have hmem := hComb2 b₁_hat q₂ (1 - v) v (by linarith) hx2.1 (by ring)
      have hpt : (1 - v) • b₁_hat + v • q₂ = (u, v) := by
        ext <;> simp [b₁_hat, q₂, hu_eq]; ring
      rwa [hpt] at hmem

    have hInter_23 : σ₂_hat ∩ σ₃_hat = convexHull ℝ (V₂ ∩ V₃) := by
      apply hInter2D
      refine Set.Subset.trans hInter_23_sub (convexHull_mono ?_)
      rintro x (rfl | rfl) <;> simp [V₂, V₃]

    have hSliceRev : ∀ (V C : Set (ℝ × ℝ)) (c : ℝ),
        (∀ p ∈ C, r_fn p = c) →
        convexHull ℝ (V ∩ C) ⊆ {x ∈ convexHull ℝ V | r_fn x = c} := by
      intro V C c hC
      have hConv : Convex ℝ {x ∈ convexHull ℝ V | r_fn x = c} := by
        have hEq : {x ∈ convexHull ℝ V | r_fn x = c} =
            convexHull ℝ V ∩ ({x : ℝ × ℝ | r_fn x ≤ c} ∩ {x : ℝ × ℝ | c ≤ r_fn x}) := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, le_of_eq h2, le_of_eq h2.symm⟩,
            fun ⟨h1, h2, h3⟩ => ⟨h1, le_antisymm h2 h3⟩⟩
        rw [hEq]
        exact (convex_convexHull ℝ V).inter ((hr_conv_le c).inter (hr_conv_ge c))
      exact convexHull_min (fun p ⟨hpV, hpC⟩ => ⟨subset_convexHull ℝ V hpV, hC p hpC⟩) hConv

    have hA_cut_r : ∀ p ∈ A_cut, r_fn p = κ := by
      rintro p (rfl | rfl); exact hr_a1; exact hr_a2
    have hB_cut_r : ∀ p ∈ B_cut, r_fn p = 1 := by
      rintro p (rfl | rfl); exact hr_b1; exact hr_b2

    have hSl_1_m : {x ∈ σ₁_hat | r_fn x = κ} = convexHull ℝ (V₁ ∩ A_cut) := by
      refine Set.Subset.antisymm ?_ (hSliceRev V₁ A_cut κ hA_cut_r)
      rintro ⟨u, v⟩ ⟨hx1, hr_eq⟩
      rw [hσ₁_hat_H] at hx1
      have hw1 : 0 ≤ u / lam1_m := div_nonneg hx1.1 (le_of_lt hlam1_m_pos)
      have hw2 : 0 ≤ v / lam2_m := div_nonneg hx1.2.1 (le_of_lt hlam2_m_pos)
      have hwsum : u / lam1_m + v / lam2_m = 1 := by
        dsimp only [r_fn] at hr_eq
        rw [hlam1_m_κ, hlam2_m_κ]
        field_simp [ne_of_gt hκ_pos, ne_of_gt hlam1_p_pos, ne_of_gt hlam2_p_pos] at hr_eq ⊢
        linarith
      have hmem := hComb2 a₁_hat a₂_hat (u / lam1_m) (v / lam2_m) hw1 hw2 hwsum
      have hpt : (u / lam1_m) • a₁_hat + (v / lam2_m) • a₂_hat = (u, v) := by
        ext <;> simp [a₁_hat, a₂_hat]
        · exact div_mul_cancel₀ u (ne_of_gt hlam1_m_pos)
        · exact div_mul_cancel₀ v (ne_of_gt hlam2_m_pos)
      rw [hpt] at hmem
      refine convexHull_mono ?_ hmem
      rintro p (rfl | rfl) <;> simp [V₁, A_cut]

    have hSl_1_p : {x ∈ σ₁_hat | r_fn x = 1} = convexHull ℝ (V₁ ∩ B_cut) := by
      refine Set.Subset.antisymm ?_ (hSliceRev V₁ B_cut 1 hB_cut_r)
      rintro x ⟨hx1, hr_eq⟩
      rw [hσ₁_hat_H] at hx1
      linarith [hx1.2.2]

    have hSl_2_m : {x ∈ σ₂_hat | r_fn x = κ} = convexHull ℝ (V₂ ∩ A_cut) := by
      refine Set.Subset.antisymm ?_ (hSliceRev V₂ A_cut κ hA_cut_r)
      rintro x ⟨hx2, hr_eq⟩
      have hge1 := (hσ₂_r_ge1 x hx2).1
      linarith

    have hSl_2_p : {x ∈ σ₂_hat | r_fn x = 1} = convexHull ℝ (V₂ ∩ B_cut) := by
      refine Set.Subset.antisymm ?_ (hSliceRev V₂ B_cut 1 hB_cut_r)
      rintro x ⟨hx2, hr_eq⟩
      have hx_b1 : x = b₁_hat := (hσ₂_r_ge1 x hx2).2 hr_eq
      rw [hx_b1]
      exact subset_convexHull ℝ _ (by simp [V₂, B_cut])

    have hSl_3_m : {x ∈ σ₃_hat | r_fn x = κ} = convexHull ℝ (V₃ ∩ A_cut) := by
      refine Set.Subset.antisymm ?_ (hSliceRev V₃ A_cut κ hA_cut_r)
      rintro x ⟨hx3, hr_eq⟩
      rw [hσ₃_hat_H] at hx3
      linarith [hx3.2.2]

    have hSl_3_p : {x ∈ σ₃_hat | r_fn x = 1} = convexHull ℝ (V₃ ∩ B_cut) := by
      refine Set.Subset.antisymm ?_ (hSliceRev V₃ B_cut 1 hB_cut_r)
      rintro ⟨u, v⟩ ⟨hx3, hr_eq⟩
      have hx_τ : 0 ≤ u ∧ 0 ≤ v ∧ u + v ≤ 1 := by
        have hmem_τ := hSub_σ3_τ hx3
        rwa [hτ_hat_H] at hmem_τ
      have hw1 : 0 ≤ u / lam1_p := div_nonneg hx_τ.1 (le_of_lt hlam1_p_pos)
      have hw2 : 0 ≤ v / lam2_p := div_nonneg hx_τ.2.1 (le_of_lt hlam2_p_pos)
      have hmem := hComb2 b₁_hat b₂_hat (u / lam1_p) (v / lam2_p) hw1 hw2 hr_eq
      have hpt : (u / lam1_p) • b₁_hat + (v / lam2_p) • b₂_hat = (u, v) := by
        ext <;> simp [b₁_hat, b₂_hat]
        · exact div_mul_cancel₀ u (ne_of_gt hlam1_p_pos)
        · exact div_mul_cancel₀ v (ne_of_gt hlam2_p_pos)
      rw [hpt] at hmem
      refine convexHull_mono ?_ hmem
      rintro p (rfl | rfl) <;> simp [V₃, B_cut]

    
    let L_F : (ℝ × ℝ) →ₗ[ℝ] R3 :=
      (LinearMap.fst ℝ ℝ ℝ).smulRight (p₁ - p₀) +
      (LinearMap.snd ℝ ℝ ℝ).smulRight (p₂ - p₀)
    let F : (ℝ × ℝ) →ᵃ[ℝ] R3 :=
      L_F.toAffineMap + AffineMap.const ℝ (ℝ × ℝ) p₀

    have hLF_apply : ∀ x : ℝ × ℝ, L_F x = x.1 • (p₁ - p₀) + x.2 • (p₂ - p₀) := by
      intro x; simp [L_F]
    have hF_apply : ∀ x : ℝ × ℝ, F x = x.1 • (p₁ - p₀) + x.2 • (p₂ - p₀) + p₀ := by
      intro x; simp [F, L_F]

    have hLF_ker : ∀ c : ℝ × ℝ, L_F c = 0 → c = 0 := by
      rintro ⟨c₁, c₂⟩ hc
      rw [hLF_apply] at hc
      dsimp only at hc
      by_cases hc₁ : c₁ = 0
      · subst hc₁
        rw [zero_smul, zero_add] at hc
        by_cases hc₂ : c₂ = 0
        · ext <;> simp [hc₂]
        · exfalso
          have hp20 : p₂ - p₀ = 0 := (smul_eq_zero.mp hc).resolve_left hc₂
          have hp2_eq : p₂ = p₀ := sub_eq_zero.mp hp20
          apply hNC_p
          have hpair : ({p₀, p₁, p₂} : Set R3) = {p₀, p₁} := by
            rw [hp2_eq]; ext x; simp; tauto
          rw [hpair]
          exact collinear_pair ℝ p₀ p₁
      · exfalso
        apply hNC_p
        rw [collinear_iff_of_mem (by simp : p₀ ∈ ({p₀, p₁, p₂} : Set R3))]
        refine ⟨p₂ - p₀, fun q hq => ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl
        · exact ⟨0, by simp⟩
        · refine ⟨-c₂ / c₁, ?_⟩
          ext i
          have hi := congrArg (fun v : R3 => v i) hc
          simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
            PiLp.zero_apply, smul_eq_mul] at hi
          simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          have hci : c₁ * (p₁ i - p₀ i) = -c₂ * (p₂ i - p₀ i) := by linarith
          calc p₁ i = (c₁ * (p₁ i - p₀ i)) / c₁ + p₀ i := by field_simp [hc₁]; ring
            _ = (-c₂ / c₁) * (p₂ i - p₀ i) + p₀ i := by rw [hci]; ring
        · exact ⟨1, by simp⟩

    have hInjLF : Function.Injective L_F := by
      intro x y hxy
      have h0 : x - y = 0 := hLF_ker (x - y) (by rw [map_sub, hxy, sub_self])
      exact sub_eq_zero.mp h0

    have hInjF : Function.Injective F := by
      intro x y hxy
      rw [hF_apply, hF_apply] at hxy
      exact hInjLF (add_right_cancel hxy)

    have hNC_F : ∀ z₀ z₁ z₂ : ℝ × ℝ,
        (z₁.1 - z₀.1) * (z₂.2 - z₀.2) - (z₁.2 - z₀.2) * (z₂.1 - z₀.1) ≠ 0 →
        ¬ Collinear ℝ ({F z₀, F z₁, F z₂} : Set R3) := by
      intro z₀ z₁ z₂ hDet hCol
      rw [collinear_iff_of_mem (by simp : F z₀ ∈ ({F z₀, F z₁, F z₂} : Set R3))] at hCol
      rcases hCol with ⟨w, hw⟩
      obtain ⟨r₁, hr₁⟩ := hw (F z₁) (by simp)
      obtain ⟨r₂, hr₂⟩ := hw (F z₂) (by simp)
      have hLz1 : L_F (z₁ - z₀) = r₁ • w := by
        calc L_F (z₁ - z₀) = L_F z₁ - L_F z₀ := map_sub L_F z₁ z₀
          _ = F z₁ - F z₀ := by simp [F]
          _ = (r₁ • w + F z₀) - F z₀ := by rw [hr₁]; rfl
          _ = r₁ • w := add_sub_cancel_right _ _
      have hLz2 : L_F (z₂ - z₀) = r₂ • w := by
        calc L_F (z₂ - z₀) = L_F z₂ - L_F z₀ := map_sub L_F z₂ z₀
          _ = F z₂ - F z₀ := by simp [F]
          _ = (r₂ • w + F z₀) - F z₀ := by rw [hr₂]; rfl
          _ = r₂ • w := add_sub_cancel_right _ _
      have hLin0 : L_F (r₂ • (z₁ - z₀) - r₁ • (z₂ - z₀)) = 0 := by
        rw [map_sub, map_smul, map_smul, hLz1, hLz2, smul_smul, smul_smul, mul_comm r₂ r₁, sub_self]
      have hVec0 := hLF_ker _ hLin0
      have he1 : r₂ * (z₁.1 - z₀.1) - r₁ * (z₂.1 - z₀.1) = 0 := by
        simpa using congrArg Prod.fst hVec0
      have he2 : r₂ * (z₁.2 - z₀.2) - r₁ * (z₂.2 - z₀.2) = 0 := by
        simpa using congrArg Prod.snd hVec0
      have hr₁D : r₁ * ((z₁.1 - z₀.1) * (z₂.2 - z₀.2) - (z₁.2 - z₀.2) * (z₂.1 - z₀.1)) = 0 := by
        calc r₁ * ((z₁.1 - z₀.1) * (z₂.2 - z₀.2) - (z₁.2 - z₀.2) * (z₂.1 - z₀.1))
            = (z₁.2 - z₀.2) * (r₂ * (z₁.1 - z₀.1) - r₁ * (z₂.1 - z₀.1)) -
              (z₁.1 - z₀.1) * (r₂ * (z₁.2 - z₀.2) - r₁ * (z₂.2 - z₀.2)) := by ring
          _ = 0 := by rw [he1, he2]; ring
      have hr₁0 : r₁ = 0 := (mul_eq_zero.mp hr₁D).resolve_right hDet
      rw [hr₁0, zero_smul] at hLz1
      have hz10 : z₁ - z₀ = 0 := hLF_ker _ hLz1
      have hz1_eq : z₁ = z₀ := sub_eq_zero.mp hz10
      rw [hz1_eq] at hDet
      exact hDet (by ring)

    let a_m := spbEdgePt3D Ψ_inv e_m t_minus
    let a_mp1 := spbEdgePt3D Ψ_inv e_mp1 t_minus
    let b_m := spbEdgePt3D Ψ_inv e_m t_plus
    let b_mp1 := spbEdgePt3D Ψ_inv e_mp1 t_plus

    have hFq0 : F q₀ = p₀ := by simp [hF_apply, q₀]
    have hFq1 : F q₁ = p₁ := by simp [hF_apply, q₁]
    have hFq2 : F q₂ = p₂ := by simp [hF_apply, q₂]
    have hFa1 : F a₁_hat = a_m := by
      ext i
      simp only [hF_apply, a₁_hat, a_m, spbEdgePt3D, lam1_m, p₀, p₁,
        PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    have hFa2 : F a₂_hat = a_mp1 := by
      ext i
      simp only [hF_apply, a₂_hat, a_mp1, spbEdgePt3D, lam2_m, p₀, p₂, he1,
        PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    have hFb1 : F b₁_hat = b_m := by
      ext i
      simp only [hF_apply, b₁_hat, b_m, spbEdgePt3D, lam1_p, p₀, p₁,
        PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    have hFb2 : F b₂_hat = b_mp1 := by
      ext i
      simp only [hF_apply, b₂_hat, b_mp1, spbEdgePt3D, lam2_p, p₀, p₂, he1,
        PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring

    let σ₁ : AnnTri3 := (p₀, a_m, a_mp1)
    let σ₂ : AnnTri3 := (b_m, p₁, p₂)
    let σ₃ : AnnTri3 := (b_m, p₂, b_mp1)

    have hpcs_eq : spbExPieceAt Ψ_inv t_minus t_plus e_m e_mp1 = [σ₁, σ₂, σ₃] := by
      unfold spbExPieceAt
      have hdec : @decide (e_m.1 = e_mp1.1) (Classical.propDecidable _) = true :=
        @decide_eq_true _ (Classical.propDecidable _) he1
      simp only [hdec, ↓reduceIte]
      rfl

    have hVert_σ1 : spbTriVertSet σ₁ = F '' V₁ := by
      simp [spbTriVertSet, σ₁, V₁, Set.image_insert_eq, hFq0, hFa1, hFa2]
    have hVert_σ2 : spbTriVertSet σ₂ = F '' V₂ := by
      simp [spbTriVertSet, σ₂, V₂, Set.image_insert_eq, hFb1, hFq1, hFq2]
    have hVert_σ3 : spbTriVertSet σ₃ = F '' V₃ := by
      simp [spbTriVertSet, σ₃, V₃, Set.image_insert_eq, hFb1, hFq2, hFb2]
    have hAcut_img : ({a_m, a_mp1} : Set R3) = F '' A_cut := by
      simp [A_cut, Set.image_insert_eq, hFa1, hFa2]
    have hBcut_img : ({b_m, b_mp1} : Set R3) = F '' B_cut := by
      simp [B_cut, Set.image_insert_eq, hFb1, hFb2]

    have hImg_τ : annTriSet τ = F '' τ_hat := by
      rw [hAnnτ_eq]
      dsimp only [τ_hat]
      rw [AffineMap.image_convexHull]
      simp [Set.image_insert_eq, hFq0, hFq1, hFq2]
    have hImg_σ1 : annTriSet σ₁ = F '' σ₁_hat := by
      change convexHull ℝ (spbTriVertSet σ₁) = F '' convexHull ℝ V₁
      rw [hVert_σ1, AffineMap.image_convexHull]
    have hImg_σ2 : annTriSet σ₂ = F '' σ₂_hat := by
      change convexHull ℝ (spbTriVertSet σ₂) = F '' convexHull ℝ V₂
      rw [hVert_σ2, AffineMap.image_convexHull]
    have hImg_σ3 : annTriSet σ₃ = F '' σ₃_hat := by
      change convexHull ℝ (spbTriVertSet σ₃) = F '' convexHull ℝ V₃
      rw [hVert_σ3, AffineMap.image_convexHull]
    have hImg_Q : convexHull ℝ ({a_m, a_mp1, b_m, b_mp1} : Set R3) = F '' Q_hat := by
      dsimp only [Q_hat]
      rw [AffineMap.image_convexHull]
      simp [Set.image_insert_eq, hFa1, hFa2, hFb1, hFb2]

    have hBF_z : ∀ x : ℝ × ℝ, (B (F x)) 2 = h₀ + (t_plus - h₀) * r_fn x := by
      intro x
      have hVadd : F x = (x.1 • (p₁ -ᵥ p₀) + x.2 • (p₂ -ᵥ p₀)) +ᵥ p₀ := by
        simpa [vsub_eq_sub, vadd_eq_add] using hF_apply x
      have hBF_vec : B (F x) = x.1 • (B p₁ - B p₀) + x.2 • (B p₂ - B p₀) + B p₀ := by
        rw [hVadd, AffineMap.map_vadd, map_add, map_smul, map_smul,
          AffineMap.linear_apply_vsub, AffineMap.linear_apply_vsub]
        simp [vsub_eq_sub, vadd_eq_add]
      rw [hBF_vec]
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      change x.1 * (h₁ - h₀) + x.2 * (h₂ - h₀) + h₀ = h₀ + (t_plus - h₀) * r_fn x
      dsimp only [r_fn]
      rw [hlam1_p_val, hlam2_p_val]
      field_simp [ne_of_gt htp_sub_pos, ne_of_gt hh₁_sub_pos, ne_of_gt hh₂_sub_pos]
      ring

    have hΨF_z : ∀ x ∈ τ_hat, (Ψ_inv (F x)) 2 = h₀ + (t_plus - h₀) * r_fn x := by
      intro x hx
      have hFx_mem : F x ∈ annTriSet τ := by rw [hImg_τ]; exact Set.mem_image_of_mem F hx
      rw [hEqOn hFx_mem]
      exact hBF_z x

    have htm_id : t_minus = h₀ + (t_plus - h₀) * κ := by
      dsimp only [κ]; field_simp [ne_of_gt htp_sub_pos]; ring
    have htp_id : t_plus = h₀ + (t_plus - h₀) * 1 := by ring

    
    have hNodup : [σ₁, σ₂, σ₃].Nodup := by
      rw [List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, List.nodup_singleton _⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro (h12 | h13)
        · have hp0_bm : F q₀ = F b₁_hat := by
            rw [hFq0, hFb1]; exact congrArg Prod.fst h12
          have hq_eq : q₀ = b₁_hat := hInjF hp0_bm
          have h0 : (0 : ℝ) = lam1_p := congrArg Prod.fst hq_eq
          linarith
        · have hp0_bm : F q₀ = F b₁_hat := by
            rw [hFq0, hFb1]; exact congrArg Prod.fst h13
          have hq_eq : q₀ = b₁_hat := hInjF hp0_bm
          have h0 : (0 : ℝ) = lam1_p := congrArg Prod.fst hq_eq
          linarith
      · simp only [List.mem_singleton]
        intro h23
        have hp1_p2 : F q₁ = F q₂ := by
          rw [hFq1, hFq2]; exact congrArg (fun t : AnnTri3 => t.2.1) h23
        have hq_eq : q₁ = q₂ := hInjF hp1_p2
        have h10 : (1 : ℝ) = 0 := congrArg Prod.fst hq_eq
        norm_num at h10

    
    have hNC_1 : ¬ Collinear ℝ (spbTriVertSet σ₁) := by
      change ¬ Collinear ℝ ({p₀, a_m, a_mp1} : Set R3)
      rw [← hFq0, ← hFa1, ← hFa2]
      apply hNC_F
      dsimp only [q₀, a₁_hat, a₂_hat]
      have hpos : 0 < lam1_m * lam2_m := mul_pos hlam1_m_pos hlam2_m_pos
      linarith
    have hNC_2 : ¬ Collinear ℝ (spbTriVertSet σ₂) := by
      change ¬ Collinear ℝ ({b_m, p₁, p₂} : Set R3)
      rw [← hFb1, ← hFq1, ← hFq2]
      apply hNC_F
      dsimp only [b₁_hat, q₁, q₂]
      linarith
    have hNC_3 : ¬ Collinear ℝ (spbTriVertSet σ₃) := by
      change ¬ Collinear ℝ ({b_m, p₂, b_mp1} : Set R3)
      rw [← hFb1, ← hFq2, ← hFb2]
      apply hNC_F
      dsimp only [b₁_hat, q₂, b₂_hat]
      have hpos : 0 < lam1_p * (1 - lam2_p) := mul_pos hlam1_p_pos (by linarith)
      linarith

    have hSub_1 : annTriSet σ₁ ⊆ annTriSet τ := by
      rw [hImg_σ1, hImg_τ]; exact Set.image_mono hSub_σ1_τ
    have hSub_2 : annTriSet σ₂ ⊆ annTriSet τ := by
      rw [hImg_σ2, hImg_τ]; exact Set.image_mono hSub_σ2_τ
    have hSub_3 : annTriSet σ₃ ⊆ annTriSet τ := by
      rw [hImg_σ3, hImg_τ]; exact Set.image_mono hSub_σ3_τ

    
    have hSide_1 : ∀ y ∈ annTriSet σ₁, (Ψ_inv y) 2 ≤ t_minus := by
      rw [hImg_σ1]
      rintro _ ⟨x, hx, rfl⟩
      rw [hΨF_z x (hSub_σ1_τ hx), htm_id]
      rw [hσ₁_hat_H] at hx
      nlinarith [hx.2.2]
    have hSide_2 : ∀ y ∈ annTriSet σ₂, t_plus ≤ (Ψ_inv y) 2 := by
      rw [hImg_σ2]
      rintro _ ⟨x, hx, rfl⟩
      rw [hΨF_z x (hSub_σ2_τ hx), htp_id]
      have hge1 := (hσ₂_r_ge1 x hx).1
      nlinarith
    have hSide_3 : ∀ y ∈ annTriSet σ₃, t_plus ≤ (Ψ_inv y) 2 := by
      rw [hImg_σ3]
      rintro _ ⟨x, hx, rfl⟩
      rw [hΨF_z x (hSub_σ3_τ hx), htp_id]
      rw [hσ₃_hat_H] at hx
      nlinarith [hx.2.2]

    
    have hLiftInter : ∀ (V_a V_b : Set (ℝ × ℝ)),
        convexHull ℝ V_a ∩ convexHull ℝ V_b = convexHull ℝ (V_a ∩ V_b) →
        convexHull ℝ (F '' V_a) ∩ convexHull ℝ (F '' V_b) =
          convexHull ℝ ((F '' V_a) ∩ (F '' V_b)) := by
      intro V_a V_b h2D
      calc convexHull ℝ (F '' V_a) ∩ convexHull ℝ (F '' V_b)
          = F '' convexHull ℝ V_a ∩ F '' convexHull ℝ V_b := by
              rw [← AffineMap.image_convexHull, ← AffineMap.image_convexHull]
        _ = F '' (convexHull ℝ V_a ∩ convexHull ℝ V_b) := (Set.image_inter hInjF).symm
        _ = F '' convexHull ℝ (V_a ∩ V_b) := by rw [h2D]
        _ = convexHull ℝ (F '' (V_a ∩ V_b)) := AffineMap.image_convexHull F _
        _ = convexHull ℝ ((F '' V_a) ∩ (F '' V_b)) := by rw [Set.image_inter hInjF]

    
    have hQ_eq : convexHull ℝ ({a_m, a_mp1, b_m, b_mp1} : Set R3) =
        {y ∈ annTriSet τ | t_minus ≤ (Ψ_inv y) 2 ∧ (Ψ_inv y) 2 ≤ t_plus} := by
      rw [hImg_Q, hImg_τ]
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [hQ_hat_H] at hx
        refine ⟨Set.mem_image_of_mem F hx.1, ?_, ?_⟩
        · rw [hΨF_z x hx.1, htm_id]; nlinarith [hx.2.1]
        · rw [hΨF_z x hx.1, htp_id]; nlinarith [hx.2.2]
      · rintro ⟨⟨x, hx_τ, rfl⟩, hge_tm, hle_tp⟩
        refine ⟨x, ?_, rfl⟩
        rw [hQ_hat_H]
        rw [hΨF_z x hx_τ, htm_id] at hge_tm
        rw [hΨF_z x hx_τ, htp_id] at hle_tp
        exact ⟨hx_τ, by nlinarith, by nlinarith⟩

    
    have hPart_eq : annTriSet τ =
        annSurfCarrier [σ₁, σ₂, σ₃] ∪ convexHull ℝ ({a_m, a_mp1, b_m, b_mp1} : Set R3) := by
      have hCar_eq : annSurfCarrier [σ₁, σ₂, σ₃] =
          annTriSet σ₁ ∪ annTriSet σ₂ ∪ annTriSet σ₃ := by
        ext y
        simp only [annSurfCarrier, List.mem_cons, List.not_mem_nil, or_false,
          Set.mem_ofPred_eq, Set.mem_union]
        constructor
        · rintro ⟨t, rfl | rfl | rfl, hy⟩
          · exact Or.inl (Or.inl hy)
          · exact Or.inl (Or.inr hy)
          · exact Or.inr hy
        · rintro ((hy | hy) | hy)
          · exact ⟨σ₁, Or.inl rfl, hy⟩
          · exact ⟨σ₂, Or.inr (Or.inl rfl), hy⟩
          · exact ⟨σ₃, Or.inr (Or.inr rfl), hy⟩
      rw [hCar_eq, hImg_τ, hImg_σ1, hImg_σ2, hImg_σ3, hImg_Q, hPart2D]
      simp only [Set.image_union]

    
    have hLiftSlice : ∀ (V_s C_s : Set (ℝ × ℝ)) (t_c r_c : ℝ),
        convexHull ℝ V_s ⊆ τ_hat →
        t_c = h₀ + (t_plus - h₀) * r_c →
        {x ∈ convexHull ℝ V_s | r_fn x = r_c} = convexHull ℝ (V_s ∩ C_s) →
        {y ∈ convexHull ℝ (F '' V_s) | (Ψ_inv y) 2 = t_c} =
          convexHull ℝ ((F '' V_s) ∩ (F '' C_s)) := by
      intro V_s C_s t_c r_c hSub_s htc_eq hSl2D
      have hLhs : {y ∈ convexHull ℝ (F '' V_s) | (Ψ_inv y) 2 = t_c} =
          F '' {x ∈ convexHull ℝ V_s | r_fn x = r_c} := by
        rw [← AffineMap.image_convexHull]
        ext y
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, hyz⟩
          refine ⟨x, ⟨hx, ?_⟩, rfl⟩
          rw [hΨF_z x (hSub_s hx), htc_eq] at hyz
          nlinarith
        · rintro ⟨x, ⟨hx, hrx⟩, rfl⟩
          refine ⟨Set.mem_image_of_mem F hx, ?_⟩
          rw [hΨF_z x (hSub_s hx), htc_eq, hrx]
      rw [hLhs, hSl2D, AffineMap.image_convexHull, Set.image_inter hInjF]

    rw [hpcs_eq]
    refine ⟨hNodup, ?_, ?_, ?_, hQ_eq, hPart_eq, ?_⟩
    · intro σ hσ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
      rcases hσ with rfl | rfl | rfl
      · exact ⟨hNC_1, hSub_1⟩
      · exact ⟨hNC_2, hSub_2⟩
      · exact ⟨hNC_3, hSub_3⟩
    · intro σ hσ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
      rcases hσ with rfl | rfl | rfl
      · exact Or.inl hSide_1
      · exact Or.inr hSide_2
      · exact Or.inr hSide_3
    · intro σ_a hσ_a σ_b hσ_b
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ_a hσ_b
      rcases hσ_a with rfl | rfl | rfl <;> rcases hσ_b with rfl | rfl | rfl
      · simp [annTriSet, spbTriVertSet]
      · change convexHull ℝ (spbTriVertSet σ₁) ∩ convexHull ℝ (spbTriVertSet σ₂) = _
        rw [hVert_σ1, hVert_σ2]; exact hLiftInter V₁ V₂ hInter_12
      · change convexHull ℝ (spbTriVertSet σ₁) ∩ convexHull ℝ (spbTriVertSet σ₃) = _
        rw [hVert_σ1, hVert_σ3]; exact hLiftInter V₁ V₃ hInter_13
      · rw [Set.inter_comm (annTriSet σ₂), Set.inter_comm (spbTriVertSet σ₂)]
        change convexHull ℝ (spbTriVertSet σ₁) ∩ convexHull ℝ (spbTriVertSet σ₂) = _
        rw [hVert_σ1, hVert_σ2]; exact hLiftInter V₁ V₂ hInter_12
      · simp [annTriSet, spbTriVertSet]
      · change convexHull ℝ (spbTriVertSet σ₂) ∩ convexHull ℝ (spbTriVertSet σ₃) = _
        rw [hVert_σ2, hVert_σ3]; exact hLiftInter V₂ V₃ hInter_23
      · rw [Set.inter_comm (annTriSet σ₃), Set.inter_comm (spbTriVertSet σ₃)]
        change convexHull ℝ (spbTriVertSet σ₁) ∩ convexHull ℝ (spbTriVertSet σ₃) = _
        rw [hVert_σ1, hVert_σ3]; exact hLiftInter V₁ V₃ hInter_13
      · rw [Set.inter_comm (annTriSet σ₃), Set.inter_comm (spbTriVertSet σ₃)]
        change convexHull ℝ (spbTriVertSet σ₂) ∩ convexHull ℝ (spbTriVertSet σ₃) = _
        rw [hVert_σ2, hVert_σ3]; exact hLiftInter V₂ V₃ hInter_23
      · simp [annTriSet, spbTriVertSet]
    · intro σ hσ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
      rcases hσ with rfl | rfl | rfl
      · change ({y ∈ convexHull ℝ (spbTriVertSet σ₁) | (Ψ_inv y) 2 = t_minus} = _) ∧
               ({y ∈ convexHull ℝ (spbTriVertSet σ₁) | (Ψ_inv y) 2 = t_plus} = _)
        rw [hVert_σ1, hAcut_img, hBcut_img]
        exact ⟨hLiftSlice V₁ A_cut t_minus κ hSub_σ1_τ htm_id hSl_1_m,
               hLiftSlice V₁ B_cut t_plus 1 hSub_σ1_τ htp_id hSl_1_p⟩
      · change ({y ∈ convexHull ℝ (spbTriVertSet σ₂) | (Ψ_inv y) 2 = t_minus} = _) ∧
               ({y ∈ convexHull ℝ (spbTriVertSet σ₂) | (Ψ_inv y) 2 = t_plus} = _)
        rw [hVert_σ2, hAcut_img, hBcut_img]
        exact ⟨hLiftSlice V₂ A_cut t_minus κ hSub_σ2_τ htm_id hSl_2_m,
               hLiftSlice V₂ B_cut t_plus 1 hSub_σ2_τ htp_id hSl_2_p⟩
      · change ({y ∈ convexHull ℝ (spbTriVertSet σ₃) | (Ψ_inv y) 2 = t_minus} = _) ∧
               ({y ∈ convexHull ℝ (spbTriVertSet σ₃) | (Ψ_inv y) 2 = t_plus} = _)
        rw [hVert_σ3, hAcut_img, hBcut_img]
        exact ⟨hLiftSlice V₃ A_cut t_minus κ hSub_σ3_τ htm_id hSl_3_m,
               hLiftSlice V₃ B_cut t_plus 1 hSub_σ3_τ htp_id hSl_3_p⟩

  
  have hEdgePt_neg : ∀ (Ψ_inv : R3 → R3) (u v : R3) (s : ℝ),
      (Ψ_inv u) 2 ≠ (Ψ_inv v) 2 →
      spbEdgePt3D (fun y => -Ψ_inv y) (v, u) (-s) = spbEdgePt3D Ψ_inv (u, v) s := by
    intro Ψ_inv u v s hne
    have hsub_ne : (Ψ_inv v) 2 - (Ψ_inv u) 2 ≠ 0 := sub_ne_zero.mpr hne.symm
    have hlam : spbEdgeLam (fun y => -Ψ_inv y) (v, u) (-s) = 1 - spbEdgeLam Ψ_inv (u, v) s := by
      dsimp only [spbEdgeLam]
      have hu2 : (-Ψ_inv u) 2 = -((Ψ_inv u) 2) := PiLp.neg_apply _ (Ψ_inv u) 2
      have hv2 : (-Ψ_inv v) 2 = -((Ψ_inv v) 2) := PiLp.neg_apply _ (Ψ_inv v) 2
      rw [hu2, hv2]
      have hsub_ne' : -((Ψ_inv u) 2) - -((Ψ_inv v) 2) ≠ 0 := by
        intro h0; apply hsub_ne; linarith
      field_simp [hsub_ne, hsub_ne']
      ring
    dsimp only [spbEdgePt3D]
    rw [hlam]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  
  intro Ψ_inv B t_minus t_plus e_m e_mp1 τ hNC hEqOn ht_mp hlo_m hhi_m hlo_mp1 hhi_mp1 hCases
  rcases hCases with ⟨he1, hVτ⟩ | ⟨he2, hVτ⟩
  · exact hCase1 Ψ_inv B t_minus t_plus e_m e_mp1 τ hNC hEqOn ht_mp hlo_m hhi_m hhi_mp1 he1 hVτ
  · dsimp only
    let Ψ_inv' : R3 → R3 := fun y => -Ψ_inv y
    let B' : R3 →ᵃ[ℝ] R3 := -B
    let e₁' : R3 × R3 := (e_m.2, e_mp1.1)
    let e₂' : R3 × R3 := (e_m.2, e_m.1)

    have he1_ne : e_m.1 ≠ e_mp1.1 := by
      intro hEq_e1
      apply hNC
      have hpair : ({e_m.2, e_mp1.1, e_m.1} : Set R3) = {e_m.2, e_m.1} := by
        rw [← hEq_e1]; ext x; simp
      rw [hVτ, hpair]
      exact collinear_pair ℝ e_m.2 e_m.1

    have hEqOn' : Set.EqOn Ψ_inv' B' (annTriSet τ) := by
      intro y hy
      dsimp only [Ψ_inv', B']
      rw [AffineMap.coe_neg, Pi.neg_apply, hEqOn hy]

    have hlo_1' : (Ψ_inv' e₁'.1) 2 < -t_plus := by
      have hneg : (Ψ_inv' e_m.2) 2 = -((Ψ_inv e_m.2) 2) := PiLp.neg_apply _ (Ψ_inv e_m.2) 2
      dsimp only [e₁']
      rw [hneg]; linarith
    have hhi_1' : -t_minus < (Ψ_inv' e₁'.2) 2 := by
      have hneg : (Ψ_inv' e_mp1.1) 2 = -((Ψ_inv e_mp1.1) 2) := PiLp.neg_apply _ (Ψ_inv e_mp1.1) 2
      dsimp only [e₁']
      rw [hneg]; linarith
    have hhi_2' : -t_minus < (Ψ_inv' e₂'.2) 2 := by
      have hneg : (Ψ_inv' e_m.1) 2 = -((Ψ_inv e_m.1) 2) := PiLp.neg_apply _ (Ψ_inv e_m.1) 2
      dsimp only [e₂']
      rw [hneg]; linarith

    obtain ⟨hNd', hNC_Sub', hSides', hConf', hQ_eq', hPart', hSlices'⟩ :=
      hCase1 Ψ_inv' B' (-t_plus) (-t_minus) e₁' e₂' τ hNC hEqOn'
        (by linarith) hlo_1' hhi_1' hhi_2' rfl hVτ

    let a_m := spbEdgePt3D Ψ_inv e_m t_minus
    let a_mp1 := spbEdgePt3D Ψ_inv e_mp1 t_minus
    let b_m := spbEdgePt3D Ψ_inv e_m t_plus
    let b_mp1 := spbEdgePt3D Ψ_inv e_mp1 t_plus

    have ha1'_eq : spbEdgePt3D Ψ_inv' e₁' (-t_plus) = b_mp1 := by
      have he1'_rw : e₁' = (e_mp1.2, e_mp1.1) := by dsimp only [e₁']; rw [he2]
      rw [he1'_rw]
      exact hEdgePt_neg Ψ_inv e_mp1.1 e_mp1.2 t_plus (by linarith)
    have ha2'_eq : spbEdgePt3D Ψ_inv' e₂' (-t_plus) = b_m :=
      hEdgePt_neg Ψ_inv e_m.1 e_m.2 t_plus (by linarith)
    have hb1'_eq : spbEdgePt3D Ψ_inv' e₁' (-t_minus) = a_mp1 := by
      have he1'_rw : e₁' = (e_mp1.2, e_mp1.1) := by dsimp only [e₁']; rw [he2]
      rw [he1'_rw]
      exact hEdgePt_neg Ψ_inv e_mp1.1 e_mp1.2 t_minus (by linarith)
    have hb2'_eq : spbEdgePt3D Ψ_inv' e₂' (-t_minus) = a_m :=
      hEdgePt_neg Ψ_inv e_m.1 e_m.2 t_minus (by linarith)

    have hpcs_eq_neg : spbExPieceAt Ψ_inv' (-t_plus) (-t_minus) e₁' e₂' =
        spbExPieceAt Ψ_inv t_minus t_plus e_m e_mp1 := by
      unfold spbExPieceAt
      have hdec_pos : @decide (e₁'.1 = e₂'.1) (Classical.propDecidable _) = true :=
        @decide_eq_true _ (Classical.propDecidable _) rfl
      have hdec_neg : @decide (e_m.1 = e_mp1.1) (Classical.propDecidable _) = false :=
        @decide_eq_false _ (Classical.propDecidable _) he1_ne
      simp only [hdec_pos, hdec_neg, Bool.false_eq_true, ↓reduceIte,
        ha1'_eq, ha2'_eq, hb1'_eq, hb2'_eq]
      rfl

    have hQ_set_eq :
        ({spbEdgePt3D Ψ_inv' e₁' (-t_plus), spbEdgePt3D Ψ_inv' e₂' (-t_plus),
          spbEdgePt3D Ψ_inv' e₁' (-t_minus), spbEdgePt3D Ψ_inv' e₂' (-t_minus)} : Set R3) =
        ({a_m, a_mp1, b_m, b_mp1} : Set R3) := by
      rw [ha1'_eq, ha2'_eq, hb1'_eq, hb2'_eq]
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto

    rw [hpcs_eq_neg] at hNd' hNC_Sub' hSides' hConf' hPart' hSlices'
    rw [hQ_set_eq] at hQ_eq' hPart'

    refine ⟨hNd', hNC_Sub', ?_, hConf', ?_, hPart', ?_⟩
    · intro σ hσ
      rcases hSides' σ hσ with hLe | hGe
      · right
        intro y hy
        have h1 := hLe y hy
        have hneg : (Ψ_inv' y) 2 = -((Ψ_inv y) 2) := PiLp.neg_apply _ (Ψ_inv y) 2
        rw [hneg] at h1; linarith
      · left
        intro y hy
        have h1 := hGe y hy
        have hneg : (Ψ_inv' y) 2 = -((Ψ_inv y) 2) := PiLp.neg_apply _ (Ψ_inv y) 2
        rw [hneg] at h1; linarith
    · rw [hQ_eq']
      ext y
      simp only [Set.mem_ofPred_eq]
      have hneg : (Ψ_inv' y) 2 = -((Ψ_inv y) 2) := PiLp.neg_apply _ (Ψ_inv y) 2
      rw [hneg]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, by linarith, by linarith⟩,
        fun ⟨h1, h2, h3⟩ => ⟨h1, by linarith, by linarith⟩⟩
    · intro σ hσ
      obtain ⟨hSl_p, hSl_m⟩ := hSlices' σ hσ
      rw [ha1'_eq, ha2'_eq, Set.pair_comm b_mp1 b_m] at hSl_p
      rw [hb1'_eq, hb2'_eq, Set.pair_comm a_mp1 a_m] at hSl_m
      refine ⟨?_, ?_⟩
      · rw [← hSl_m]
        ext y
        simp only [Set.mem_ofPred_eq]
        have hneg : (Ψ_inv' y) 2 = -((Ψ_inv y) 2) := PiLp.neg_apply _ (Ψ_inv y) 2
        rw [hneg]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ => ⟨h1, by linarith⟩⟩
      · rw [← hSl_p]
        ext y
        simp only [Set.mem_ofPred_eq]
        have hneg : (Ψ_inv' y) 2 = -((Ψ_inv y) 2) := PiLp.neg_apply _ (Ψ_inv y) 2
        rw [hneg]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ => ⟨h1, by linarith⟩⟩

