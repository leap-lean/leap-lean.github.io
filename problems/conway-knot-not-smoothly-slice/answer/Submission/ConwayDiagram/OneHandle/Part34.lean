import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.OneHandle.Part33

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem spb_excision_pts_disjoint_and_inter_tri_conforming : ∀ (K_cur : List AnnTri3) (Ψ_inv : R3 → R3) (t_minus t_plus : ℝ)
      (cyc_up : List (R3 × R3)) (cyc_tris : List AnnTri3),
      IsOrientedTriSurf2 K_cur →
      t_minus < t_plus →
      spbIsSignPlusCycle K_cur Ψ_inv t_minus t_plus cyc_up cyc_tris →
      (let M := cyc_up.length
       let a_list := cyc_up.map (fun e => spbEdgePt3D Ψ_inv e t_minus)
       let b_list := cyc_up.map (fun e => spbEdgePt3D Ψ_inv e t_plus)
       let pcsOf : Fin M → List AnnTri3 := fun m =>
         spbExPieceAt Ψ_inv t_minus t_plus (cyc_up[m.val]'m.isLt)
           (cyc_up[(m.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)))
       a_list.Nodup ∧
       b_list.Nodup ∧
       Disjoint {x : R3 | x ∈ a_list} {x : R3 | x ∈ b_list} ∧
       Disjoint ({x : R3 | x ∈ a_list} ∪ {x : R3 | x ∈ b_list})
         {v : R3 | v ∈ annSurfVerts K_cur} ∧
       (∀ t ∈ K_cur, t ∉ cyc_tris → ∀ m : Fin M, ∀ σ ∈ pcsOf m,
         annTriSet t ∩ annTriSet σ =
           convexHull ℝ (spbTriVertSet t ∩ spbTriVertSet σ)) ∧
       (∀ m₁ m₂ : Fin M, m₁ ≠ m₂ → ∀ σ₁ ∈ pcsOf m₁, ∀ σ₂ ∈ pcsOf m₂,
         annTriSet σ₁ ∩ annTriSet σ₂ =
           convexHull ℝ (spbTriVertSet σ₁ ∩ spbTriVertSet σ₂))) :=
by
  classical
  intro K_cur Ψ_inv t_minus t_plus cyc_up cyc_tris hOri ht_mp hCyc
  dsimp only

  
  
  
  have hHull2_supp : ∀ (x₀ x₁ : R3) (S : Set R3) (a₀ a₁ : ℝ),
      0 ≤ a₀ → 0 ≤ a₁ → a₀ + a₁ = 1 →
      (0 < a₀ → x₀ ∈ S) → (0 < a₁ → x₁ ∈ S) →
      a₀ • x₀ + a₁ • x₁ ∈ convexHull ℝ S := by
    intro x₀ x₁ S a₀ a₁ ha₀ ha₁ hsum hx₀ hx₁
    rcases eq_or_lt_of_le ha₀ with rfl | ha₀_pos
    · have ha₁_eq : a₁ = 1 := by linarith
      subst ha₁_eq
      simp only [zero_smul, one_smul, zero_add]
      exact subset_convexHull ℝ S (hx₁ one_pos)
    · rcases eq_or_lt_of_le ha₁ with rfl | ha₁_pos
      · have ha₀_eq : a₀ = 1 := by linarith
        subst ha₀_eq
        simp only [one_smul, zero_smul, add_zero]
        exact subset_convexHull ℝ S (hx₀ one_pos)
      · exact (convex_convexHull ℝ S) (subset_convexHull ℝ S (hx₀ ha₀_pos))
          (subset_convexHull ℝ S (hx₁ ha₁_pos)) ha₀ ha₁ hsum

  have hHull3_supp : ∀ (u₀ u₁ u₂ : R3) (S : Set R3) (w₀ w₁ w₂ : ℝ),
      0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → w₀ + w₁ + w₂ = 1 →
      (0 < w₀ → u₀ ∈ S) → (0 < w₁ → u₁ ∈ S) → (0 < w₂ → u₂ ∈ S) →
      w₀ • u₀ + w₁ • u₁ + w₂ • u₂ ∈ convexHull ℝ S := by
    intro u₀ u₁ u₂ S w₀ w₁ w₂ hw₀ hw₁ hw₂ hsum hu₀ hu₁ hu₂
    rcases eq_or_lt_of_le hw₀ with rfl | hw₀_pos
    · simp only [zero_smul, zero_add]
      exact hHull2_supp u₁ u₂ S w₁ w₂ hw₁ hw₂ (by linarith) hu₁ hu₂
    · let s : ℝ := w₁ + w₂
      have hs_nonneg : 0 ≤ s := by dsimp [s]; linarith
      rcases eq_or_lt_of_le hs_nonneg with hs_zero | hs_pos
      · have hw₁_z : w₁ = 0 := by dsimp [s] at hs_zero; linarith
        have hw₂_z : w₂ = 0 := by dsimp [s] at hs_zero; linarith
        have hw₀_one : w₀ = 1 := by linarith
        rw [hw₀_one, hw₁_z, hw₂_z]
        simp only [one_smul, zero_smul, add_zero]
        exact subset_convexHull ℝ S (hu₀ hw₀_pos)
      · have hs_ne : s ≠ 0 := ne_of_gt hs_pos
        let q : R3 := (w₁ / s) • u₁ + (w₂ / s) • u₂
        have hq_mem : q ∈ convexHull ℝ S := by
          refine hHull2_supp u₁ u₂ S (w₁ / s) (w₂ / s)
            (div_nonneg hw₁ hs_nonneg) (div_nonneg hw₂ hs_nonneg)
            (by dsimp [s]; rw [← add_div, div_self hs_ne])
            (fun h => hu₁ (by
              by_contra hn
              have hw1z : w₁ = 0 := by linarith
              rw [hw1z, zero_div] at h
              linarith))
            (fun h => hu₂ (by
              by_contra hn
              have hw2z : w₂ = 0 := by linarith
              rw [hw2z, zero_div] at h
              linarith))
        have hcomb : w₀ • u₀ + s • q ∈ convexHull ℝ S :=
          (convex_convexHull ℝ S) (subset_convexHull ℝ S (hu₀ hw₀_pos)) hq_mem
            hw₀ hs_nonneg (by dsimp [s]; linarith)
        have hEq : w₀ • u₀ + s • q = w₀ • u₀ + w₁ • u₁ + w₂ • u₂ := by
          dsimp [q]
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs_ne, mul_div_cancel₀ _ hs_ne,
            add_assoc]
        rwa [hEq] at hcomb

  have hHull2_decomp : ∀ (u₀ u₁ y : R3),
      y ∈ convexHull ℝ ({u₀, u₁} : Set R3) →
      ∃ c₀ c₁ : ℝ, 0 ≤ c₀ ∧ 0 ≤ c₁ ∧ c₀ + c₁ = 1 ∧ c₀ • u₀ + c₁ • u₁ = y := by
    intro u₀ u₁ y hy
    let H : Set R3 := {z : R3 | ∃ c₀ c₁ : ℝ, 0 ≤ c₀ ∧ 0 ≤ c₁ ∧ c₀ + c₁ = 1 ∧
      c₀ • u₀ + c₁ • u₁ = z}
    have hSub : ({u₀, u₁} : Set R3) ⊆ H := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact ⟨1, 0, zero_le_one, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 1, le_rfl, zero_le_one, by norm_num, by simp⟩
    have hConv : Convex ℝ H := by
      rintro x ⟨a₀, a₁, ha₀, ha₁, hasum, rfl⟩ z ⟨b₀, b₁, hb₀, hb₁, hbsum, rfl⟩ α β hα hβ hαβ
      refine ⟨α * a₀ + β * b₀, α * a₁ + β * b₁,
        add_nonneg (mul_nonneg hα ha₀) (mul_nonneg hβ hb₀),
        add_nonneg (mul_nonneg hα ha₁) (mul_nonneg hβ hb₁),
        by calc (α * a₀ + β * b₀) + (α * a₁ + β * b₁)
            = α * (a₀ + a₁) + β * (b₀ + b₁) := by ring
          _ = α * 1 + β * 1 := by rw [hasum, hbsum]
          _ = 1 := by linarith,
        by module⟩
    exact convexHull_min hSub hConv hy

  have hHull3_decomp : ∀ (u₀ u₁ u₂ y : R3),
      y ∈ convexHull ℝ ({u₀, u₁, u₂} : Set R3) →
      ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
        w₀ • u₀ + w₁ • u₁ + w₂ • u₂ = y := by
    intro u₀ u₁ u₂ y hy
    let H : Set R3 := {z : R3 | ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧
      w₀ + w₁ + w₂ = 1 ∧ w₀ • u₀ + w₁ • u₁ + w₂ • u₂ = z}
    have hSub : ({u₀, u₁, u₂} : Set R3) ⊆ H := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩
    have hConv : Convex ℝ H := by
      rintro x ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hasum, rfl⟩
        z ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hbsum, rfl⟩ α β hα hβ hαβ
      refine ⟨α * a₀ + β * b₀, α * a₁ + β * b₁, α * a₂ + β * b₂,
        add_nonneg (mul_nonneg hα ha₀) (mul_nonneg hβ hb₀),
        add_nonneg (mul_nonneg hα ha₁) (mul_nonneg hβ hb₁),
        add_nonneg (mul_nonneg hα ha₂) (mul_nonneg hβ hb₂),
        by calc (α * a₀ + β * b₀) + (α * a₁ + β * b₁) + (α * a₂ + β * b₂)
            = α * (a₀ + a₁ + a₂) + β * (b₀ + b₁ + b₂) := by ring
          _ = α * 1 + β * 1 := by rw [hasum, hbsum]
          _ = 1 := by linarith,
        by module⟩
    exact convexHull_min hSub hConv hy

  have hS1 : ∀ (τ : AnnTri3), ¬ Collinear ℝ (spbTriVertSet τ) →
      (∀ v ∈ spbTriVertSet τ, ∀ I : Set R3, I ⊆ spbTriVertSet τ →
        (v ∈ convexHull ℝ I ↔ v ∈ I)) ∧
      (∀ B₁ B₂ : Set R3, B₁ ⊆ spbTriVertSet τ → B₂ ⊆ spbTriVertSet τ →
        convexHull ℝ B₁ ∩ convexHull ℝ B₂ = convexHull ℝ (B₁ ∩ B₂)) ∧
      (∀ u ∈ spbTriVertSet τ, ∀ w ∈ spbTriVertSet τ, u ≠ w →
        ∀ lam : ℝ, 0 < lam → lam < 1 →
        (let p := (1 - lam) • u + lam • w
         p ∉ spbTriVertSet τ ∧
         ∀ I : Set R3, I ⊆ spbTriVertSet τ → (p ∈ convexHull ℝ I ↔ u ∈ I ∧ w ∈ I))) ∧
      (∀ σ : AnnTri3, spbTriVertSet σ ⊆ annTriSet τ →
        ∀ I : Set R3, I ⊆ spbTriVertSet τ →
        annTriSet σ ∩ convexHull ℝ I =
          convexHull ℝ (spbTriVertSet σ ∩ convexHull ℝ I)) := by
    intro τ hNC
    let p₀ := τ.1
    let p₁ := τ.2.1
    let p₂ := τ.2.2
    have hVτ : spbTriVertSet τ = ({p₀, p₁, p₂} : Set R3) := rfl
    have hNC3 : ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) := hNC
    have hp₀₂ : p₀ ≠ p₂ := by
      intro hEq
      apply hNC3
      refine (collinear_pair ℝ p₀ p₁).subset ?_
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      rcases hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inl hEq.symm
    have hUniq : ∀ (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ),
        a₀ + a₁ + a₂ = 1 → b₀ + b₁ + b₂ = 1 →
        a₀ • p₀ + a₁ • p₁ + a₂ • p₂ = b₀ • p₀ + b₁ • p₁ + b₂ • p₂ →
        a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ := by
      intro a₀ a₁ a₂ b₀ b₁ b₂ ha hb hEq
      let c₁ : ℝ := a₁ - b₁
      let c₂ : ℝ := a₂ - b₂
      have hrel : c₁ • (p₁ - p₀) + c₂ • (p₂ - p₀) = 0 := by
        have ha0 : a₀ = 1 - a₁ - a₂ := by linarith
        have hb0 : b₀ = 1 - b₁ - b₂ := by linarith
        rw [ha0, hb0] at hEq
        have hsub := sub_eq_zero.mpr hEq
        calc c₁ • (p₁ - p₀) + c₂ • (p₂ - p₀)
            = ((1 - a₁ - a₂) • p₀ + a₁ • p₁ + a₂ • p₂) -
              ((1 - b₁ - b₂) • p₀ + b₁ • p₁ + b₂ • p₂) := by dsimp [c₁, c₂]; module
          _ = 0 := hsub
      have hc₁_zero : c₁ = 0 := by
        by_contra hc₁_ne
        apply hNC3
        rw [collinear_iff_of_mem (show p₀ ∈ ({p₀, p₁, p₂} : Set R3) by simp)]
        refine ⟨p₂ - p₀, ?_⟩
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with hxEq | hxEq | hxEq
        · subst hxEq; exact ⟨0, by simp⟩
        · subst hxEq
          refine ⟨-c₂ / c₁, ?_⟩
          change p₁ = (-c₂ / c₁) • (p₂ - p₀) + p₀
          have hmul : c₁⁻¹ • (c₁ • (p₁ - p₀) + c₂ • (p₂ - p₀)) = 0 := by
            rw [hrel, smul_zero]
          rw [smul_add, smul_smul, inv_mul_cancel₀ hc₁_ne, one_smul, smul_smul] at hmul
          have hp1 : p₁ - p₀ = (-(c₁⁻¹ * c₂)) • (p₂ - p₀) := by
            rw [neg_smul]
            exact eq_neg_of_add_eq_zero_left hmul
          have hcoef : -c₂ / c₁ = -(c₁⁻¹ * c₂) := by ring
          symm
          rw [hcoef, ← hp1, sub_add_cancel]
        · subst hxEq
          exact ⟨1, by change p₂ = (1 : ℝ) • (p₂ - p₀) + p₀; simp⟩
      rw [hc₁_zero, zero_smul, zero_add] at hrel
      have hp₂₀_ne : p₂ - p₀ ≠ 0 := sub_ne_zero.mpr hp₀₂.symm
      have hc₂_zero : c₂ = 0 := (smul_eq_zero.mp hrel).resolve_right hp₂₀_ne
      have ha₁b₁ : a₁ = b₁ := by dsimp [c₁] at hc₁_zero; linarith
      have ha₂b₂ : a₂ = b₂ := by dsimp [c₂] at hc₂_zero; linarith
      exact ⟨by linarith, ha₁b₁, ha₂b₂⟩

    have hFaceSupp : ∀ (I : Set R3), I ⊆ ({p₀, p₁, p₂} : Set R3) →
        ∀ (w₀ w₁ w₂ : ℝ), 0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → w₀ + w₁ + w₂ = 1 →
        (w₀ • p₀ + w₁ • p₁ + w₂ • p₂ ∈ convexHull ℝ I ↔
          (p₀ ∉ I → w₀ = 0) ∧ (p₁ ∉ I → w₁ = 0) ∧ (p₂ ∉ I → w₂ = 0)) := by
      intro I hI w₀ w₁ w₂ hw₀ hw₁ hw₂ hwsum
      constructor
      · intro hy
        let F_I : Set R3 := {z : R3 | ∃ a₀ a₁ a₂ : ℝ, 0 ≤ a₀ ∧ 0 ≤ a₁ ∧ 0 ≤ a₂ ∧
          a₀ + a₁ + a₂ = 1 ∧
          (p₀ ∉ I → a₀ = 0) ∧ (p₁ ∉ I → a₁ = 0) ∧ (p₂ ∉ I → a₂ = 0) ∧
          a₀ • p₀ + a₁ • p₁ + a₂ • p₂ = z}
        have hSubI : I ⊆ F_I := by
          intro x hxI
          have hxV := hI hxI
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxV
          rcases hxV with hxEq | hxEq | hxEq
          · subst hxEq
            exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num,
              fun h => False.elim (h hxI), fun _ => rfl, fun _ => rfl, by simp⟩
          · subst hxEq
            exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num,
              fun _ => rfl, fun h => False.elim (h hxI), fun _ => rfl, by simp⟩
          · subst hxEq
            exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num,
              fun _ => rfl, fun _ => rfl, fun h => False.elim (h hxI), by simp⟩
        have hConvF : Convex ℝ F_I := by
          rintro x ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hasum, hz0a, hz1a, hz2a, rfl⟩
            z ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hbsum, hz0b, hz1b, hz2b, rfl⟩ α β hα hβ hαβ
          refine ⟨α * a₀ + β * b₀, α * a₁ + β * b₁, α * a₂ + β * b₂,
            add_nonneg (mul_nonneg hα ha₀) (mul_nonneg hβ hb₀),
            add_nonneg (mul_nonneg hα ha₁) (mul_nonneg hβ hb₁),
            add_nonneg (mul_nonneg hα ha₂) (mul_nonneg hβ hb₂),
            by calc (α * a₀ + β * b₀) + (α * a₁ + β * b₁) + (α * a₂ + β * b₂)
                = α * (a₀ + a₁ + a₂) + β * (b₀ + b₁ + b₂) := by ring
              _ = α * 1 + β * 1 := by rw [hasum, hbsum]
              _ = 1 := by linarith,
            fun h => by rw [hz0a h, hz0b h]; ring,
            fun h => by rw [hz1a h, hz1b h]; ring,
            fun h => by rw [hz2a h, hz2b h]; ring,
            by module⟩
        rcases convexHull_min hSubI hConvF hy with
          ⟨a₀, a₁, a₂, _, _, _, hasum, hz0, hz1, hz2, hEq⟩
        obtain ⟨he0, he1, he2⟩ := hUniq w₀ w₁ w₂ a₀ a₁ a₂ hwsum hasum hEq.symm
        exact ⟨fun h => he0.trans (hz0 h), fun h => he1.trans (hz1 h), fun h => he2.trans (hz2 h)⟩
      · rintro ⟨hz0, hz1, hz2⟩
        refine hHull3_supp p₀ p₁ p₂ I w₀ w₁ w₂ hw₀ hw₁ hw₂ hwsum
          (fun hpos => by by_contra hn; linarith [hz0 hn])
          (fun hpos => by by_contra hn; linarith [hz1 hn])
          (fun hpos => by by_contra hn; linarith [hz2 hn])

    have hNotVert_of_lt1 : ∀ (w₀ w₁ w₂ : ℝ),
        w₀ + w₁ + w₂ = 1 → w₀ < 1 → w₁ < 1 → w₂ < 1 →
        w₀ • p₀ + w₁ • p₁ + w₂ • p₂ ∉ ({p₀, p₁, p₂} : Set R3) := by
      intro w₀ w₁ w₂ hwsum hl0 hl1 hl2 hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with hEq | hEq | hEq
      · have h := hUniq w₀ w₁ w₂ 1 0 0 hwsum (by norm_num) (by simpa using hEq)
        linarith [h.1]
      · have h := hUniq w₀ w₁ w₂ 0 1 0 hwsum (by norm_num) (by simpa using hEq)
        linarith [h.2.1]
      · have h := hUniq w₀ w₁ w₂ 0 0 1 hwsum (by norm_num) (by simpa using hEq)
        linarith [h.2.2]

    refine ⟨?_, ?_, ?_, ?_⟩
    · 
      intro v hv I hI
      rw [hVτ] at hv hI
      constructor
      · intro hv_hull
        by_contra hv_not
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        rcases hv with hvEq | hvEq | hvEq
        · subst hvEq
          have hh : (1 : ℝ) • p₀ + (0 : ℝ) • p₁ + (0 : ℝ) • p₂ ∈ convexHull ℝ I := by
            simpa using hv_hull
          have hz := (hFaceSupp I hI 1 0 0 zero_le_one le_rfl le_rfl (by norm_num)).mp hh
          linarith [hz.1 hv_not]
        · subst hvEq
          have hh : (0 : ℝ) • p₀ + (1 : ℝ) • p₁ + (0 : ℝ) • p₂ ∈ convexHull ℝ I := by
            simpa using hv_hull
          have hz := (hFaceSupp I hI 0 1 0 le_rfl zero_le_one le_rfl (by norm_num)).mp hh
          linarith [hz.2.1 hv_not]
        · subst hvEq
          have hh : (0 : ℝ) • p₀ + (0 : ℝ) • p₁ + (1 : ℝ) • p₂ ∈ convexHull ℝ I := by
            simpa using hv_hull
          have hz := (hFaceSupp I hI 0 0 1 le_rfl le_rfl zero_le_one (by norm_num)).mp hh
          linarith [hz.2.2 hv_not]
      · exact fun hvI => subset_convexHull ℝ I hvI

    · 
      intro B₁ B₂ hB₁ hB₂
      rw [hVτ] at hB₁ hB₂
      apply Set.Subset.antisymm
      · intro y ⟨hy₁, hy₂⟩
        have hyτ : y ∈ convexHull ℝ ({p₀, p₁, p₂} : Set R3) := convexHull_mono hB₁ hy₁
        obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hwsum, rfl⟩ := hHull3_decomp p₀ p₁ p₂ y hyτ
        have hz₁ := (hFaceSupp B₁ hB₁ w₀ w₁ w₂ hw₀ hw₁ hw₂ hwsum).mp hy₁
        have hz₂ := (hFaceSupp B₂ hB₂ w₀ w₁ w₂ hw₀ hw₁ hw₂ hwsum).mp hy₂
        refine (hFaceSupp (B₁ ∩ B₂) (Set.Subset.trans Set.inter_subset_left hB₁)
          w₀ w₁ w₂ hw₀ hw₁ hw₂ hwsum).mpr ⟨?_, ?_, ?_⟩
        · intro h; by_cases hp : p₀ ∈ B₁
          · exact hz₂.1 (fun hp2 => h ⟨hp, hp2⟩)
          · exact hz₁.1 hp
        · intro h; by_cases hp : p₁ ∈ B₁
          · exact hz₂.2.1 (fun hp2 => h ⟨hp, hp2⟩)
          · exact hz₁.2.1 hp
        · intro h; by_cases hp : p₂ ∈ B₁
          · exact hz₂.2.2 (fun hp2 => h ⟨hp, hp2⟩)
          · exact hz₁.2.2 hp
      · exact convexHull_min
          (fun x ⟨hx1, hx2⟩ => ⟨subset_convexHull ℝ B₁ hx1, subset_convexHull ℝ B₂ hx2⟩)
          ((convex_convexHull ℝ B₁).inter (convex_convexHull ℝ B₂))

    · 
      intro u hu w hw huw lam hlam0 hlam1
      dsimp only
      rw [hVτ] at hu hw ⊢
      have h1lam0 : 0 < 1 - lam := by linarith
      have h1lam1 : 1 - lam < 1 := by linarith
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hw
      have hPtRep :
          (1 - lam) • u + lam • w ∉ ({p₀, p₁, p₂} : Set R3) ∧
          ∀ I : Set R3, I ⊆ ({p₀, p₁, p₂} : Set R3) →
            (1 - lam) • u + lam • w ∈ convexHull ℝ I → u ∈ I ∧ w ∈ I := by
        rcases hu with huEq | huEq | huEq <;> rcases hw with hwEq | hwEq | hwEq
        · exact absurd (huEq.trans hwEq.symm) huw
        · rw [huEq, hwEq]
          have hEqP : (1 - lam) • p₀ + lam • p₁ =
              (1 - lam) • p₀ + lam • p₁ + (0 : ℝ) • p₂ := by simp
          refine ⟨fun hm => hNotVert_of_lt1 (1 - lam) lam 0 (by ring) h1lam1 hlam1 zero_lt_one
            (hEqP ▸ hm), fun I hI hp => ?_⟩
          have hz := (hFaceSupp I hI (1 - lam) lam 0
            (le_of_lt h1lam0) (le_of_lt hlam0) le_rfl (by ring)).mp (hEqP ▸ hp)
          exact ⟨by by_contra hn; linarith [hz.1 hn], by by_contra hn; linarith [hz.2.1 hn]⟩
        · rw [huEq, hwEq]
          have hEqP : (1 - lam) • p₀ + lam • p₂ =
              (1 - lam) • p₀ + (0 : ℝ) • p₁ + lam • p₂ := by module
          refine ⟨fun hm => hNotVert_of_lt1 (1 - lam) 0 lam (by ring) h1lam1 zero_lt_one hlam1
            (hEqP ▸ hm), fun I hI hp => ?_⟩
          have hz := (hFaceSupp I hI (1 - lam) 0 lam
            (le_of_lt h1lam0) le_rfl (le_of_lt hlam0) (by ring)).mp (hEqP ▸ hp)
          exact ⟨by by_contra hn; linarith [hz.1 hn], by by_contra hn; linarith [hz.2.2 hn]⟩
        · rw [huEq, hwEq]
          have hEqP : (1 - lam) • p₁ + lam • p₀ =
              lam • p₀ + (1 - lam) • p₁ + (0 : ℝ) • p₂ := by module
          refine ⟨fun hm => hNotVert_of_lt1 lam (1 - lam) 0 (by ring) hlam1 h1lam1 zero_lt_one
            (hEqP ▸ hm), fun I hI hp => ?_⟩
          have hz := (hFaceSupp I hI lam (1 - lam) 0
            (le_of_lt hlam0) (le_of_lt h1lam0) le_rfl (by ring)).mp (hEqP ▸ hp)
          exact ⟨by by_contra hn; linarith [hz.2.1 hn], by by_contra hn; linarith [hz.1 hn]⟩
        · exact absurd (huEq.trans hwEq.symm) huw
        · rw [huEq, hwEq]
          have hEqP : (1 - lam) • p₁ + lam • p₂ =
              (0 : ℝ) • p₀ + (1 - lam) • p₁ + lam • p₂ := by module
          refine ⟨fun hm => hNotVert_of_lt1 0 (1 - lam) lam (by ring) zero_lt_one h1lam1 hlam1
            (hEqP ▸ hm), fun I hI hp => ?_⟩
          have hz := (hFaceSupp I hI 0 (1 - lam) lam
            le_rfl (le_of_lt h1lam0) (le_of_lt hlam0) (by ring)).mp (hEqP ▸ hp)
          exact ⟨by by_contra hn; linarith [hz.2.1 hn], by by_contra hn; linarith [hz.2.2 hn]⟩
        · rw [huEq, hwEq]
          have hEqP : (1 - lam) • p₂ + lam • p₀ =
              lam • p₀ + (0 : ℝ) • p₁ + (1 - lam) • p₂ := by module
          refine ⟨fun hm => hNotVert_of_lt1 lam 0 (1 - lam) (by ring) hlam1 zero_lt_one h1lam1
            (hEqP ▸ hm), fun I hI hp => ?_⟩
          have hz := (hFaceSupp I hI lam 0 (1 - lam)
            (le_of_lt hlam0) le_rfl (le_of_lt h1lam0) (by ring)).mp (hEqP ▸ hp)
          exact ⟨by by_contra hn; linarith [hz.2.2 hn], by by_contra hn; linarith [hz.1 hn]⟩
        · rw [huEq, hwEq]
          have hEqP : (1 - lam) • p₂ + lam • p₁ =
              (0 : ℝ) • p₀ + lam • p₁ + (1 - lam) • p₂ := by module
          refine ⟨fun hm => hNotVert_of_lt1 0 lam (1 - lam) (by ring) zero_lt_one hlam1 h1lam1
            (hEqP ▸ hm), fun I hI hp => ?_⟩
          have hz := (hFaceSupp I hI 0 lam (1 - lam)
            le_rfl (le_of_lt hlam0) (le_of_lt h1lam0) (by ring)).mp (hEqP ▸ hp)
          exact ⟨by by_contra hn; linarith [hz.2.2 hn], by by_contra hn; linarith [hz.2.1 hn]⟩
        · exact absurd (huEq.trans hwEq.symm) huw
      refine ⟨hPtRep.1, fun I hI => ⟨hPtRep.2 I hI, fun ⟨huI, hwI⟩ => ?_⟩⟩
      exact (convex_convexHull ℝ I) (subset_convexHull ℝ I huI) (subset_convexHull ℝ I hwI)
        (le_of_lt h1lam0) (le_of_lt hlam0) (by ring)

    · 
      intro σ hσ_sub I hI
      rw [hVτ] at hI
      apply Set.Subset.antisymm
      · intro y ⟨hy_σ, hy_I⟩
        let q₀ := σ.1
        let q₁ := σ.2.1
        let q₂ := σ.2.2
        obtain ⟨c₀, c₁, c₂, hc₀, hc₁, hc₂, hcsum, rfl⟩ := hHull3_decomp q₀ q₁ q₂ y hy_σ
        have hq₀_τ : q₀ ∈ convexHull ℝ ({p₀, p₁, p₂} : Set R3) :=
          hσ_sub (by simp [spbTriVertSet, q₀])
        have hq₁_τ : q₁ ∈ convexHull ℝ ({p₀, p₁, p₂} : Set R3) :=
          hσ_sub (by simp [spbTriVertSet, q₁])
        have hq₂_τ : q₂ ∈ convexHull ℝ ({p₀, p₁, p₂} : Set R3) :=
          hσ_sub (by simp [spbTriVertSet, q₂])
        obtain ⟨w₀₀, w₀₁, w₀₂, hw₀₀, hw₀₁, hw₀₂, hw₀sum, hq₀_eq⟩ :=
          hHull3_decomp p₀ p₁ p₂ q₀ hq₀_τ
        obtain ⟨w₁₀, w₁₁, w₁₂, hw₁₀, hw₁₁, hw₁₂, hw₁sum, hq₁_eq⟩ :=
          hHull3_decomp p₀ p₁ p₂ q₁ hq₁_τ
        obtain ⟨w₂₀, w₂₁, w₂₂, hw₂₀, hw₂₁, hw₂₂, hw₂sum, hq₂_eq⟩ :=
          hHull3_decomp p₀ p₁ p₂ q₂ hq₂_τ
        let W₀ : ℝ := c₀ * w₀₀ + c₁ * w₁₀ + c₂ * w₂₀
        let W₁ : ℝ := c₀ * w₀₁ + c₁ * w₁₁ + c₂ * w₂₁
        let W₂ : ℝ := c₀ * w₀₂ + c₁ * w₁₂ + c₂ * w₂₂
        have hW₀ : 0 ≤ W₀ := add_nonneg (add_nonneg (mul_nonneg hc₀ hw₀₀) (mul_nonneg hc₁ hw₁₀))
          (mul_nonneg hc₂ hw₂₀)
        have hW₁ : 0 ≤ W₁ := add_nonneg (add_nonneg (mul_nonneg hc₀ hw₀₁) (mul_nonneg hc₁ hw₁₁))
          (mul_nonneg hc₂ hw₂₁)
        have hW₂ : 0 ≤ W₂ := add_nonneg (add_nonneg (mul_nonneg hc₀ hw₀₂) (mul_nonneg hc₁ hw₁₂))
          (mul_nonneg hc₂ hw₂₂)
        have hWsum : W₀ + W₁ + W₂ = 1 := by
          calc W₀ + W₁ + W₂
              = c₀ * (w₀₀ + w₀₁ + w₀₂) + c₁ * (w₁₀ + w₁₁ + w₁₂) + c₂ * (w₂₀ + w₂₁ + w₂₂) := by
                dsimp [W₀, W₁, W₂]; ring
            _ = c₀ * 1 + c₁ * 1 + c₂ * 1 := by rw [hw₀sum, hw₁sum, hw₂sum]
            _ = 1 := by linarith
        have hy_W : W₀ • p₀ + W₁ • p₁ + W₂ • p₂ = c₀ • q₀ + c₁ • q₁ + c₂ • q₂ := by
          rw [← hq₀_eq, ← hq₁_eq, ← hq₂_eq]
          dsimp [W₀, W₁, W₂]
          module
        have hzW := (hFaceSupp I hI W₀ W₁ W₂ hW₀ hW₁ hW₂ hWsum).mp (hy_W.symm ▸ hy_I)
        have hZeroWeight : ∀ {c w b₁ b₂ : ℝ}, 0 < c → 0 ≤ w → 0 ≤ b₁ → 0 ≤ b₂ →
            c * w ≤ -(b₁ + b₂) → w = 0 := by
          intro c w b₁ b₂ hc hw hb₁ hb₂ hle
          have hcw_le : c * w ≤ 0 := by linarith
          have hcw_ge : 0 ≤ c * w := mul_nonneg (le_of_lt hc) hw
          exact (mul_eq_zero.mp (le_antisymm hcw_le hcw_ge)).resolve_left (ne_of_gt hc)
        refine hHull3_supp q₀ q₁ q₂ (spbTriVertSet σ ∩ convexHull ℝ I)
          c₀ c₁ c₂ hc₀ hc₁ hc₂ hcsum ?_ ?_ ?_
        · intro hc₀_pos
          refine ⟨by simp [spbTriVertSet, q₀], ?_⟩
          rw [← hq₀_eq]
          refine (hFaceSupp I hI w₀₀ w₀₁ w₀₂ hw₀₀ hw₀₁ hw₀₂ hw₀sum).mpr ⟨?_, ?_, ?_⟩
          · intro h0; have := hzW.1 h0; dsimp [W₀] at this
            exact hZeroWeight hc₀_pos hw₀₀ (mul_nonneg hc₁ hw₁₀) (mul_nonneg hc₂ hw₂₀) (by linarith)
          · intro h1; have := hzW.2.1 h1; dsimp [W₁] at this
            exact hZeroWeight hc₀_pos hw₀₁ (mul_nonneg hc₁ hw₁₁) (mul_nonneg hc₂ hw₂₁) (by linarith)
          · intro h2; have := hzW.2.2 h2; dsimp [W₂] at this
            exact hZeroWeight hc₀_pos hw₀₂ (mul_nonneg hc₁ hw₁₂) (mul_nonneg hc₂ hw₂₂) (by linarith)
        · intro hc₁_pos
          refine ⟨by simp [spbTriVertSet, q₁], ?_⟩
          rw [← hq₁_eq]
          refine (hFaceSupp I hI w₁₀ w₁₁ w₁₂ hw₁₀ hw₁₁ hw₁₂ hw₁sum).mpr ⟨?_, ?_, ?_⟩
          · intro h0; have := hzW.1 h0; dsimp [W₀] at this
            exact hZeroWeight hc₁_pos hw₁₀ (mul_nonneg hc₀ hw₀₀) (mul_nonneg hc₂ hw₂₀) (by linarith)
          · intro h1; have := hzW.2.1 h1; dsimp [W₁] at this
            exact hZeroWeight hc₁_pos hw₁₁ (mul_nonneg hc₀ hw₀₁) (mul_nonneg hc₂ hw₂₁) (by linarith)
          · intro h2; have := hzW.2.2 h2; dsimp [W₂] at this
            exact hZeroWeight hc₁_pos hw₁₂ (mul_nonneg hc₀ hw₀₂) (mul_nonneg hc₂ hw₂₂) (by linarith)
        · intro hc₂_pos
          refine ⟨by simp [spbTriVertSet, q₂], ?_⟩
          rw [← hq₂_eq]
          refine (hFaceSupp I hI w₂₀ w₂₁ w₂₂ hw₂₀ hw₂₁ hw₂₂ hw₂sum).mpr ⟨?_, ?_, ?_⟩
          · intro h0; have := hzW.1 h0; dsimp [W₀] at this
            exact hZeroWeight hc₂_pos hw₂₀ (mul_nonneg hc₀ hw₀₀) (mul_nonneg hc₁ hw₁₀) (by linarith)
          · intro h1; have := hzW.2.1 h1; dsimp [W₁] at this
            exact hZeroWeight hc₂_pos hw₂₁ (mul_nonneg hc₀ hw₀₁) (mul_nonneg hc₁ hw₁₁) (by linarith)
          · intro h2; have := hzW.2.2 h2; dsimp [W₂] at this
            exact hZeroWeight hc₂_pos hw₂₂ (mul_nonneg hc₀ hw₀₂) (mul_nonneg hc₁ hw₁₂) (by linarith)
      · exact convexHull_min
          (fun x ⟨hx1, hx2⟩ => ⟨subset_convexHull ℝ _ hx1, hx2⟩)
          ((convex_convexHull ℝ _).inter (convex_convexHull ℝ I))

  
  
  
  have hLineInj : ∀ (u w : R3), u ≠ w → ∀ t₁ t₂ : ℝ,
      (1 - t₁) • u + t₁ • w = (1 - t₂) • u + t₂ • w → t₁ = t₂ := by
    intro u w huw t₁ t₂ hEq
    have hsub := sub_eq_zero.mpr hEq
    have hsmul : (t₁ - t₂) • (w - u) = 0 := by
      calc (t₁ - t₂) • (w - u)
          = ((1 - t₁) • u + t₁ • w) - ((1 - t₂) • u + t₂ • w) := by module
        _ = 0 := hsub
    have hwu : w - u ≠ 0 := sub_ne_zero.mpr huw.symm
    have ht : t₁ - t₂ = 0 := (smul_eq_zero.mp hsmul).resolve_right hwu
    linarith

  have hPairSubLattice : ∀ (p q : R3), p ≠ q →
      ∀ S₁ S₂ : Set R3, S₁ ⊆ ({p, q} : Set R3) → S₂ ⊆ ({p, q} : Set R3) →
        convexHull ℝ S₁ ∩ convexHull ℝ S₂ = convexHull ℝ (S₁ ∩ S₂) := by
    have hSingCase : ∀ (x y : R3), x ≠ y → ∀ S₁ S₂ : Set R3,
        S₁ = ({x} : Set R3) → S₂ ⊆ ({x, y} : Set R3) →
        convexHull ℝ S₁ ∩ convexHull ℝ S₂ = convexHull ℝ (S₁ ∩ S₂) := by
      intro x y hxy S₁ S₂ hS₁_eq hS₂
      subst hS₁_eq
      rw [convexHull_singleton]
      by_cases hx2 : x ∈ S₂
      · have hInter : ({x} : Set R3) ∩ S₂ = {x} := by
          ext z; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
          exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hx2⟩⟩
        rw [hInter, convexHull_singleton]
        ext z; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
        exact ⟨fun h => h.1, fun h => ⟨h, h ▸ subset_convexHull ℝ S₂ hx2⟩⟩
      · have hInter : ({x} : Set R3) ∩ S₂ = ∅ := by
          ext z; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
            iff_false, not_and]
          rintro rfl; exact hx2
        have hSub_y : S₂ ⊆ ({y} : Set R3) := by
          intro z hz
          rcases hS₂ hz with rfl | hzy
          · exact False.elim (hx2 hz)
          · exact hzy
        have hHull_sub : convexHull ℝ S₂ ⊆ ({y} : Set R3) := by
          have h1 : convexHull ℝ S₂ ⊆ convexHull ℝ ({y} : Set R3) := convexHull_mono hSub_y
          rwa [convexHull_singleton] at h1
        rw [hInter, convexHull_empty]
        ext z; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false, not_and]
        rintro rfl hz2
        exact hxy (Set.mem_singleton_iff.mp (hHull_sub hz2))
    intro p q hpq S₁ S₂ hS₁ hS₂
    by_cases hp1 : p ∈ S₁ <;> by_cases hq1 : q ∈ S₁
    · have hS₁_eq : S₁ = ({p, q} : Set R3) := by
        refine Set.Subset.antisymm hS₁ ?_
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl <;> assumption
      have hInter : S₁ ∩ S₂ = S₂ := Set.inter_eq_right.mpr (hS₁_eq ▸ hS₂)
      rw [hInter]
      exact Set.inter_eq_right.mpr (convexHull_mono (hS₁_eq ▸ hS₂))
    · have hS₁_eq : S₁ = ({p} : Set R3) := by
        ext z; simp only [Set.mem_singleton_iff]
        exact ⟨fun hz => (hS₁ hz).resolve_right (fun h => hq1 (Set.mem_singleton_iff.mp h ▸ hz)),
          fun h => h ▸ hp1⟩
      exact hSingCase p q hpq S₁ S₂ hS₁_eq hS₂
    · have hS₁_eq : S₁ = ({q} : Set R3) := by
        ext z; simp only [Set.mem_singleton_iff]
        exact ⟨fun hz => Set.mem_singleton_iff.mp ((hS₁ hz).resolve_left (fun h => hp1 (h ▸ hz))),
          fun h => h ▸ hq1⟩
      have hS₂' : S₂ ⊆ ({q, p} : Set R3) := by rwa [Set.pair_comm]
      exact hSingCase q p hpq.symm S₁ S₂ hS₁_eq hS₂'
    · have hS₁_eq : S₁ = ∅ := by
        ext z; simp only [Set.mem_empty_iff_false, iff_false]
        intro hz
        rcases hS₁ hz with rfl | hzq
        · exact hp1 hz
        · exact hq1 (Set.mem_singleton_iff.mp hzq ▸ hz)
      subst hS₁_eq
      simp [convexHull_empty]

  have hS2 : ∀ (u w : R3) (lam_a lam_b : ℝ),
      u ≠ w → 0 < lam_a → lam_a < lam_b → lam_b < 1 →
      (let a := (1 - lam_a) • u + lam_a • w
       let b := (1 - lam_b) • u + lam_b • w
       ∀ A₁ A₂ : Set R3,
         (A₁ ⊆ ({u, a} : Set R3) ∨ A₁ ⊆ ({b, w} : Set R3)) →
         (A₂ ⊆ ({u, a} : Set R3) ∨ A₂ ⊆ ({b, w} : Set R3)) →
         convexHull ℝ A₁ ∩ convexHull ℝ A₂ = convexHull ℝ (A₁ ∩ A₂)) := by
    intro u w lam_a lam_b huw h0a hab hb1
    dsimp only
    intro A₁ A₂ hA₁ hA₂
    let a := (1 - lam_a) • u + lam_a • w
    let b := (1 - lam_b) • u + lam_b • w
    have hua : u ≠ a := by
      intro hEq
      have h0eq : (1 - (0 : ℝ)) • u + (0 : ℝ) • w = (1 - lam_a) • u + lam_a • w := by
        simpa [a] using hEq
      linarith [hLineInj u w huw 0 lam_a h0eq]
    have hbw : b ≠ w := by
      intro hEq
      have h1eq : (1 - lam_b) • u + lam_b • w = (1 - (1 : ℝ)) • u + (1 : ℝ) • w := by
        simpa [b] using hEq
      linarith [hLineInj u w huw lam_b 1 h1eq]
    have hDisj_ends : Disjoint (convexHull ℝ ({u, a} : Set R3))
        (convexHull ℝ ({b, w} : Set R3)) := by
      rw [Set.disjoint_left]
      intro y hy_ua hy_bw
      obtain ⟨c₀, c₁, hc₀, hc₁, hcsum, hy_c⟩ := hHull2_decomp u a y hy_ua
      obtain ⟨d₀, d₁, hd₀, hd₁, hdsum, hy_d⟩ := hHull2_decomp b w y hy_bw
      let t₁ : ℝ := c₁ * lam_a
      let t₂ : ℝ := d₀ * lam_b + d₁
      have ht₁_eq : (1 - t₁) • u + t₁ • w = y := by
        rw [← hy_c]
        have hc0_eq : c₀ = 1 - c₁ := by linarith
        dsimp [a, t₁]
        rw [hc0_eq]
        module
      have ht₂_eq : (1 - t₂) • u + t₂ • w = y := by
        rw [← hy_d]
        have hd0_eq : d₀ = 1 - d₁ := by linarith
        dsimp [b, t₂]
        rw [hd0_eq]
        module
      have ht_same : t₁ = t₂ := hLineInj u w huw t₁ t₂ (ht₁_eq.trans ht₂_eq.symm)
      have ht₁_le : t₁ ≤ lam_a := by
        dsimp [t₁]
        have hc₁_le : c₁ ≤ 1 := by linarith
        nlinarith
      have ht₂_ge : lam_b ≤ t₂ := by
        dsimp [t₂]
        calc lam_b = (d₀ + d₁) * lam_b := by rw [hdsum, one_mul]
          _ = d₀ * lam_b + d₁ * lam_b := by ring
          _ ≤ d₀ * lam_b + d₁ * 1 :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_of_lt hb1) hd₁)
          _ = d₀ * lam_b + d₁ := by ring
      linarith
    rcases hA₁ with h1_ua | h1_bw <;> rcases hA₂ with h2_ua | h2_bw
    · exact hPairSubLattice u a hua A₁ A₂ h1_ua h2_ua
    · have hHull_disj : Disjoint (convexHull ℝ A₁) (convexHull ℝ A₂) :=
        hDisj_ends.mono (convexHull_mono h1_ua) (convexHull_mono h2_bw)
      have hSet_disj : Disjoint A₁ A₂ :=
        hHull_disj.mono (subset_convexHull ℝ A₁) (subset_convexHull ℝ A₂)
      rw [hHull_disj.inter_eq, hSet_disj.inter_eq, convexHull_empty]
    · have hHull_disj : Disjoint (convexHull ℝ A₁) (convexHull ℝ A₂) :=
        hDisj_ends.symm.mono (convexHull_mono h1_bw) (convexHull_mono h2_ua)
      have hSet_disj : Disjoint A₁ A₂ :=
        hHull_disj.mono (subset_convexHull ℝ A₁) (subset_convexHull ℝ A₂)
      rw [hHull_disj.inter_eq, hSet_disj.inter_eq, convexHull_empty]
    · exact hPairSubLattice b w hbw A₁ A₂ h1_bw h2_bw

  
  
  
  obtain ⟨hM_ge3, hLen_tris, hUp_nd, _, hTris_in_cur, hCyc_step⟩ := hCyc
  let M := cyc_up.length
  have hM_pos : 0 < M := by omega
  have hUp_inj := List.nodup_iff_injective_getElem.mp hUp_nd

  have hSet3_rot1 : ∀ x y z : R3, ({y, z, x} : Set R3) = {x, y, z} := by
    intro x y z; rw [Set.pair_comm z x, Set.insert_comm y x]
  have hSet3_rot2 : ∀ x y z : R3, ({z, x, y} : Set R3) = {x, y, z} := by
    intro x y z; rw [Set.insert_comm z x, Set.pair_comm z y]

  have hEdgePt_eq : ∀ (e : R3 × R3) (s : ℝ),
      spbEdgePt3D Ψ_inv e s =
        (1 - spbEdgeLam Ψ_inv e s) • e.1 + (spbEdgeLam Ψ_inv e s) • e.2 := by
    intro e s
    unfold spbEdgePt3D
    module

  have hModSucc_ne : ∀ m : Fin M, (m.val + 1) % M ≠ m.val := by
    intro m hEq
    by_cases hm1 : m.val + 1 < M
    · rw [Nat.mod_eq_of_lt hm1] at hEq; omega
    · have hm_eq : m.val + 1 = M := by have := m.isLt; omega
      rw [hm_eq, Nat.mod_self] at hEq; omega

  have hEdgeBounds : ∀ m : Fin M,
      let e_m := cyc_up[m.val]'m.isLt
      (Ψ_inv e_m.1) 2 < t_minus ∧
      t_plus < (Ψ_inv e_m.2) 2 ∧
      e_m.1 ≠ e_m.2 ∧
      0 < spbEdgeLam Ψ_inv e_m t_minus ∧
      spbEdgeLam Ψ_inv e_m t_minus < spbEdgeLam Ψ_inv e_m t_plus ∧
      spbEdgeLam Ψ_inv e_m t_plus < 1 := by
    intro m
    dsimp only
    have hm_tr : m.val < cyc_tris.length := by rw [hLen_tris]; exact m.isLt
    obtain ⟨hlo, hhi, _, _, _, _⟩ := hCyc_step m hm_tr
    have hne : (cyc_up[m.val]'m.isLt).1 ≠ (cyc_up[m.val]'m.isLt).2 := by
      intro hEq; rw [hEq] at hlo; linarith
    have hd : 0 < (Ψ_inv (cyc_up[m.val]'m.isLt).2) 2 -
        (Ψ_inv (cyc_up[m.val]'m.isLt).1) 2 := by linarith
    refine ⟨hlo, hhi, hne, ?_, ?_, ?_⟩
    · unfold spbEdgeLam; exact div_pos (by linarith) hd
    · unfold spbEdgeLam; exact div_lt_div_of_pos_right (by linarith) hd
    · unfold spbEdgeLam; exact (div_lt_one hd).mpr (by linarith)

  have hTriCases : ∀ (m : Fin M) (hm : m.val < cyc_tris.length),
      let mp1 : Fin M := ⟨(m.val + 1) % M, Nat.mod_lt _ hM_pos⟩
      let e_m := cyc_up[m.val]'m.isLt
      let e_mp1 := cyc_up[mp1.val]'mp1.isLt
      let τ_m := cyc_tris[m.val]'hm
      (e_m.1 = e_mp1.1 ∧ spbTriVertSet τ_m = {e_m.1, e_m.2, e_mp1.2}) ∨
      (e_m.2 = e_mp1.2 ∧ spbTriVertSet τ_m = {e_m.2, e_mp1.1, e_m.1}) := by
    intro m hm
    dsimp only
    obtain ⟨_, _, _, _, hraw, _⟩ := hCyc_step m hm
    rcases hraw with ⟨h1, hEq | hEq | hEq⟩ | ⟨h2, hEq | hEq | hEq⟩
    · exact Or.inl ⟨h1, by rw [hEq]; rfl⟩
    · exact Or.inl ⟨h1, by rw [hEq]; exact hSet3_rot1 _ _ _⟩
    · exact Or.inl ⟨h1, by rw [hEq]; exact hSet3_rot2 _ _ _⟩
    · exact Or.inr ⟨h2, by rw [hEq]; rfl⟩
    · exact Or.inr ⟨h2, by rw [hEq]; exact hSet3_rot1 _ _ _⟩
    · exact Or.inr ⟨h2, by rw [hEq]; exact hSet3_rot2 _ _ _⟩

  have hCycleEdgesInTri : ∀ (m : Fin M) (hm : m.val < cyc_tris.length),
      let mp1 : Fin M := ⟨(m.val + 1) % M, Nat.mod_lt _ hM_pos⟩
      let e_m := cyc_up[m.val]'m.isLt
      let e_mp1 := cyc_up[mp1.val]'mp1.isLt
      let τ_m := cyc_tris[m.val]'hm
      ({e_m.1, e_m.2} : Set R3) ⊆ spbTriVertSet τ_m ∧
      ({e_mp1.1, e_mp1.2} : Set R3) ⊆ spbTriVertSet τ_m := by
    intro m hm
    dsimp only
    rcases hTriCases m hm with ⟨h1, hV⟩ | ⟨h2, hV⟩
    · rw [hV]
      refine ⟨?_, ?_⟩ <;> intro x hx <;>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      · rcases hx with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · rcases hx with rfl | rfl
        · exact Or.inl h1.symm
        · exact Or.inr (Or.inr rfl)
    · rw [hV]
      refine ⟨?_, ?_⟩ <;> intro x hx <;>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      · rcases hx with rfl | rfl
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl rfl
      · rcases hx with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl h2.symm

  have hPieceProps : ∀ (m : Fin M) (hm : m.val < cyc_tris.length),
      let mp1 : Fin M := ⟨(m.val + 1) % M, Nat.mod_lt _ hM_pos⟩
      let e_m := cyc_up[m.val]'m.isLt
      let e_mp1 := cyc_up[mp1.val]'mp1.isLt
      let τ_m := cyc_tris[m.val]'hm
      let a_m := spbEdgePt3D Ψ_inv e_m t_minus
      let a_mp1 := spbEdgePt3D Ψ_inv e_mp1 t_minus
      let b_m := spbEdgePt3D Ψ_inv e_m t_plus
      let b_mp1 := spbEdgePt3D Ψ_inv e_mp1 t_plus
      ∀ σ ∈ spbExPieceAt Ψ_inv t_minus t_plus e_m e_mp1,
        spbTriVertSet σ ⊆ annTriSet τ_m ∧
        (spbTriVertSet σ ⊆ ({e_m.1, e_mp1.1, a_m, a_mp1} : Set R3) ∨
         spbTriVertSet σ ⊆ ({b_m, b_mp1, e_m.2, e_mp1.2} : Set R3)) := by
    intro m hm
    dsimp only
    intro σ hσ
    let mp1 : Fin M := ⟨(m.val + 1) % M, Nat.mod_lt _ hM_pos⟩
    obtain ⟨hem_sub, hemp1_sub⟩ := hCycleEdgesInTri m hm
    obtain ⟨_, _, _, h0_m, hmp_m, h1_m⟩ := hEdgeBounds m
    obtain ⟨_, _, _, h0_mp1, hmp_mp1, h1_mp1⟩ := hEdgeBounds mp1
    have hEdgePt_in_τ : ∀ (e : R3 × R3) (s : ℝ),
        ({e.1, e.2} : Set R3) ⊆ spbTriVertSet (cyc_tris[m.val]'hm) →
        0 < spbEdgeLam Ψ_inv e s → spbEdgeLam Ψ_inv e s < 1 →
        spbEdgePt3D Ψ_inv e s ∈ annTriSet (cyc_tris[m.val]'hm) := by
      intro e s he_sub hlam0 hlam1
      rw [hEdgePt_eq]
      exact (convex_convexHull ℝ _)
        (subset_convexHull ℝ _ (he_sub (Set.mem_insert _ _)))
        (subset_convexHull ℝ _ (he_sub (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
        (by linarith) (by linarith) (by ring)
    have ham_in := hEdgePt_in_τ (cyc_up[m.val]'m.isLt) t_minus hem_sub h0_m (lt_trans hmp_m h1_m)
    have hbm_in := hEdgePt_in_τ (cyc_up[m.val]'m.isLt) t_plus hem_sub (lt_trans h0_m hmp_m) h1_m
    have hamp1_in := hEdgePt_in_τ (cyc_up[mp1.val]'mp1.isLt) t_minus hemp1_sub
      h0_mp1 (lt_trans hmp_mp1 h1_mp1)
    have hbmp1_in := hEdgePt_in_τ (cyc_up[mp1.val]'mp1.isLt) t_plus hemp1_sub
      (lt_trans h0_mp1 hmp_mp1) h1_mp1
    have hem1_in : (cyc_up[m.val]'m.isLt).1 ∈ annTriSet (cyc_tris[m.val]'hm) :=
      subset_convexHull ℝ _ (hem_sub (Set.mem_insert _ _))
    have hem2_in : (cyc_up[m.val]'m.isLt).2 ∈ annTriSet (cyc_tris[m.val]'hm) :=
      subset_convexHull ℝ _ (hem_sub (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have hemp11_in : (cyc_up[mp1.val]'mp1.isLt).1 ∈ annTriSet (cyc_tris[m.val]'hm) :=
      subset_convexHull ℝ _ (hemp1_sub (Set.mem_insert _ _))
    have hemp12_in : (cyc_up[mp1.val]'mp1.isLt).2 ∈ annTriSet (cyc_tris[m.val]'hm) :=
      subset_convexHull ℝ _ (hemp1_sub (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have he_ne : cyc_up[m.val]'m.isLt ≠ cyc_up[mp1.val]'mp1.isLt := by
      intro hEq
      have hfin : m = mp1 := hUp_inj hEq
      exact hModSucc_ne m (congrArg Fin.val hfin).symm
    rcases hTriCases m hm with ⟨h1, _⟩ | ⟨h2, _⟩
    · have hdec : @decide ((cyc_up[m.val]'m.isLt).1 = (cyc_up[(m.val + 1) % M]'(Nat.mod_lt _ hM_pos)).1)
          (Classical.propDecidable _) = true :=
        (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr h1
      dsimp only [spbExPieceAt] at hσ
      simp only [hdec, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hσ
      rcases hσ with rfl | rfl | rfl
      · refine ⟨?_, Or.inl ?_⟩ <;> intro q hq <;>
          simp only [spbTriVertSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢
        · rcases hq with rfl | rfl | rfl; exacts [hem1_in, ham_in, hamp1_in]
        · rcases hq with rfl | rfl | rfl <;> simp
      · refine ⟨?_, Or.inr ?_⟩ <;> intro q hq <;>
          simp only [spbTriVertSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢
        · rcases hq with rfl | rfl | rfl; exacts [hbm_in, hem2_in, hemp12_in]
        · rcases hq with rfl | rfl | rfl <;> simp
      · refine ⟨?_, Or.inr ?_⟩ <;> intro q hq <;>
          simp only [spbTriVertSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢
        · rcases hq with rfl | rfl | rfl; exacts [hbm_in, hemp12_in, hbmp1_in]
        · rcases hq with rfl | rfl | rfl <;> simp
    · have h1_ne : (cyc_up[m.val]'m.isLt).1 ≠
          (cyc_up[(m.val + 1) % M]'(Nat.mod_lt _ hM_pos)).1 :=
        fun h1 => he_ne (Prod.ext h1 h2)
      have hdec : (@decide ((cyc_up[m.val]'m.isLt).1 =
          (cyc_up[(m.val + 1) % M]'(Nat.mod_lt _ hM_pos)).1)
          (Classical.propDecidable _)) = false :=
        @decide_eq_false _ (Classical.propDecidable _) h1_ne
      dsimp only [spbExPieceAt] at hσ
      simp only [hdec, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
        or_false] at hσ
      rcases hσ with rfl | rfl | rfl
      · refine ⟨?_, Or.inr ?_⟩ <;> intro q hq <;>
          simp only [spbTriVertSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢
        · rcases hq with rfl | rfl | rfl; exacts [hem2_in, hbmp1_in, hbm_in]
        · rcases hq with rfl | rfl | rfl <;> simp
      · refine ⟨?_, Or.inl ?_⟩ <;> intro q hq <;>
          simp only [spbTriVertSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢
        · rcases hq with rfl | rfl | rfl; exacts [hamp1_in, hemp11_in, hem1_in]
        · rcases hq with rfl | rfl | rfl <;> simp
      · refine ⟨?_, Or.inl ?_⟩ <;> intro q hq <;>
          simp only [spbTriVertSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢
        · rcases hq with rfl | rfl | rfl; exacts [hamp1_in, hem1_in, ham_in]
        · rcases hq with rfl | rfl | rfl <;> simp

  have hCrossPairInCyc : ∀ (m : Fin M) (hm : m.val < cyc_tris.length),
      let mp1 : Fin M := ⟨(m.val + 1) % M, Nat.mod_lt _ hM_pos⟩
      ∀ u ∈ spbTriVertSet (cyc_tris[m.val]'hm),
      ∀ w ∈ spbTriVertSet (cyc_tris[m.val]'hm),
      (Ψ_inv u) 2 < t_minus → t_plus < (Ψ_inv w) 2 →
      (u, w) = cyc_up[m.val]'m.isLt ∨ (u, w) = cyc_up[mp1.val]'mp1.isLt := by
    intro m hm mp1 u hu w hw hu_lo hw_hi
    obtain ⟨hlo_m, hhi_m, _, _, _, _⟩ := hEdgeBounds m
    obtain ⟨hlo_mp1, hhi_mp1, _, _, _, _⟩ := hEdgeBounds mp1
    rcases hTriCases m hm with ⟨h1, hV⟩ | ⟨h2, hV⟩
    · rw [hV] at hu hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hw
      have hu_eq : u = (cyc_up[m.val]'m.isLt).1 := by
        rcases hu with rfl | rfl | rfl
        · rfl
        · linarith
        · linarith
      rcases hw with rfl | rfl | rfl
      · linarith
      · exact Or.inl (Prod.ext hu_eq rfl)
      · exact Or.inr (Prod.ext (hu_eq.trans h1) rfl)
    · rw [hV] at hu hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hw
      have hw_eq : w = (cyc_up[m.val]'m.isLt).2 := by
        rcases hw with rfl | rfl | rfl
        · rfl
        · linarith
        · linarith
      rcases hu with rfl | rfl | rfl
      · linarith
      · exact Or.inr (Prod.ext rfl (hw_eq.trans h2))
      · exact Or.inl (Prod.ext rfl hw_eq)

  have hVertHeightDichot : ∀ (m : Fin M) (hm : m.val < cyc_tris.length),
      ∀ z ∈ spbTriVertSet (cyc_tris[m.val]'hm),
      (Ψ_inv z) 2 < t_minus ∨ t_plus < (Ψ_inv z) 2 := by
    intro m hm z hz
    let mp1 : Fin M := ⟨(m.val + 1) % M, Nat.mod_lt _ hM_pos⟩
    obtain ⟨hlo_m, hhi_m, _, _, _, _⟩ := hEdgeBounds m
    obtain ⟨hlo_mp1, hhi_mp1, _, _, _, _⟩ := hEdgeBounds mp1
    rcases hTriCases m hm with ⟨_, hV⟩ | ⟨_, hV⟩
    · rw [hV] at hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact Or.inl hlo_m
      · exact Or.inr hhi_m
      · exact Or.inr hhi_mp1
    · rw [hV] at hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact Or.inr hhi_m
      · exact Or.inl hlo_mp1
      · exact Or.inl hlo_m

  have hSharedDichot : ∀ (m₁ m₂ : Fin M)
      (hm₁ : m₁.val < cyc_tris.length) (hm₂ : m₂.val < cyc_tris.length),
      m₁ ≠ m₂ →
      let I := spbTriVertSet (cyc_tris[m₁.val]'hm₁) ∩ spbTriVertSet (cyc_tris[m₂.val]'hm₂)
      (¬ ∃ u ∈ I, ∃ w ∈ I, (Ψ_inv u) 2 < t_minus ∧ t_plus < (Ψ_inv w) 2) ∨
      (∃ k : Fin M, I = {(cyc_up[k.val]'k.isLt).1, (cyc_up[k.val]'k.isLt).2}) := by
    intro m₁ m₂ hm₁ hm₂ hm₁₂ I
    by_cases hCross : ∃ u ∈ I, ∃ w ∈ I, (Ψ_inv u) 2 < t_minus ∧ t_plus < (Ψ_inv w) 2
    · right
      rcases hCross with ⟨u, huI, w, hwI, hu_lo, hw_hi⟩
      let mp1_1 : Fin M := ⟨(m₁.val + 1) % M, Nat.mod_lt _ hM_pos⟩
      let mp1_2 : Fin M := ⟨(m₂.val + 1) % M, Nat.mod_lt _ hM_pos⟩
      have hk_ex : ∃ k : Fin M, (u, w) = cyc_up[k.val]'k.isLt := by
        rcases hCrossPairInCyc m₁ hm₁ u huI.1 w hwI.1 hu_lo hw_hi with hEq | hEq
        · exact ⟨m₁, hEq⟩
        · exact ⟨mp1_1, hEq⟩
      rcases hk_ex with ⟨k, hkuw⟩
      refine ⟨k, ?_⟩
      have hu_k : (cyc_up[k.val]'k.isLt).1 = u := (congrArg Prod.fst hkuw).symm
      have hw_k : (cyc_up[k.val]'k.isLt).2 = w := (congrArg Prod.snd hkuw).symm
      rw [hu_k, hw_k]
      have hNoTwoPairs : ∀ p₁ p₂ : R3 × R3, p₁ ≠ p₂ →
          (p₁ = cyc_up[m₁.val]'m₁.isLt ∨ p₁ = cyc_up[mp1_1.val]'mp1_1.isLt) →
          (p₂ = cyc_up[m₁.val]'m₁.isLt ∨ p₂ = cyc_up[mp1_1.val]'mp1_1.isLt) →
          (p₁ = cyc_up[m₂.val]'m₂.isLt ∨ p₁ = cyc_up[mp1_2.val]'mp1_2.isLt) →
          (p₂ = cyc_up[m₂.val]'m₂.isLt ∨ p₂ = cyc_up[mp1_2.val]'mp1_2.isLt) →
          False := by
        intro p₁ p₂ hp₁₂ h1a h1b h2a h2b
        have hSub12 :
            (cyc_up[m₁.val]'m₁.isLt = cyc_up[m₂.val]'m₂.isLt ∨
             cyc_up[m₁.val]'m₁.isLt = cyc_up[mp1_2.val]'mp1_2.isLt) ∧
            (cyc_up[mp1_1.val]'mp1_1.isLt = cyc_up[m₂.val]'m₂.isLt ∨
             cyc_up[mp1_1.val]'mp1_1.isLt = cyc_up[mp1_2.val]'mp1_2.isLt) := by
          rcases h1a with h1a' | h1a' <;> rcases h1b with h1b' | h1b'
          · exact False.elim (hp₁₂ (h1a'.trans h1b'.symm))
          · exact ⟨h1a' ▸ h2a, h1b' ▸ h2b⟩
          · exact ⟨h1b' ▸ h2b, h1a' ▸ h2a⟩
          · exact False.elim (hp₁₂ (h1a'.trans h1b'.symm))
        have hm1_eq : m₁ = mp1_2 := by
          rcases hSub12.1 with hEq | hEq
          · exact False.elim (hm₁₂ (hUp_inj hEq))
          · exact hUp_inj hEq
        have hmp1_eq : mp1_1 = m₂ := by
          rcases hSub12.2 with hEq | hEq
          · exact hUp_inj hEq
          · have hsame : mp1_1 = m₁ := (hUp_inj hEq).trans hm1_eq.symm
            exact False.elim (hModSucc_ne m₁ (congrArg Fin.val hsame))
        have hv1 : m₁.val = (m₂.val + 1) % M := congrArg Fin.val hm1_eq
        have hv2 : (m₁.val + 1) % M = m₂.val := congrArg Fin.val hmp1_eq
        by_cases hc2 : m₂.val + 1 < M <;> by_cases hc1 : m₁.val + 1 < M
        · rw [Nat.mod_eq_of_lt hc2] at hv1
          rw [Nat.mod_eq_of_lt hc1] at hv2
          omega
        · rw [Nat.mod_eq_of_lt hc2] at hv1
          have hm1_top : m₁.val + 1 = M := by have := m₁.isLt; omega
          rw [hm1_top, Nat.mod_self] at hv2
          omega
        · have hm2_top : m₂.val + 1 = M := by have := m₂.isLt; omega
          rw [hm2_top, Nat.mod_self] at hv1
          rw [Nat.mod_eq_of_lt hc1] at hv2
          omega
        · have hm2_top : m₂.val + 1 = M := by have := m₂.isLt; omega
          have hm1_top : m₁.val + 1 = M := by have := m₁.isLt; omega
          exact hm₁₂ (Fin.ext (by omega))
      apply Set.Subset.antisymm
      · intro z hzI
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        by_contra hnot
        simp only [not_or] at hnot
        obtain ⟨hzu, hzw⟩ := hnot
        have hp1_m1 := hCrossPairInCyc m₁ hm₁ u huI.1 w hwI.1 hu_lo hw_hi
        have hp1_m2 := hCrossPairInCyc m₂ hm₂ u huI.2 w hwI.2 hu_lo hw_hi
        rcases hVertHeightDichot m₁ hm₁ z hzI.1 with hz_lo | hz_hi
        · exact hNoTwoPairs (u, w) (z, w)
            (fun h => hzu (congrArg Prod.fst h).symm)
            hp1_m1 (hCrossPairInCyc m₁ hm₁ z hzI.1 w hwI.1 hz_lo hw_hi)
            hp1_m2 (hCrossPairInCyc m₂ hm₂ z hzI.2 w hwI.2 hz_lo hw_hi)
        · exact hNoTwoPairs (u, w) (u, z)
            (fun h => hzw (congrArg Prod.snd h).symm)
            hp1_m1 (hCrossPairInCyc m₁ hm₁ u huI.1 z hzI.1 hu_lo hz_hi)
            hp1_m2 (hCrossPairInCyc m₂ hm₂ u huI.2 z hzI.2 hu_lo hz_hi)
      · intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl <;> assumption
    · exact Or.inl hCross

  
  
  
  have hNonCol_cur : ∀ t ∈ K_cur, ¬ Collinear ℝ (spbTriVertSet t) := hOri.2.2.1
  have hConf_cur : ∀ t₁ ∈ K_cur, ∀ t₂ ∈ K_cur,
      annTriSet t₁ ∩ annTriSet t₂ = convexHull ℝ (spbTriVertSet t₁ ∩ spbTriVertSet t₂) :=
    hOri.2.2.2.1
  let a_list := cyc_up.map (fun e => spbEdgePt3D Ψ_inv e t_minus)
  let b_list := cyc_up.map (fun e => spbEdgePt3D Ψ_inv e t_plus)
  let pcsOf : Fin M → List AnnTri3 := fun m =>
    spbExPieceAt Ψ_inv t_minus t_plus (cyc_up[m.val]'m.isLt)
      (cyc_up[(m.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)))

  
  have hCrossEdgePtUniq : ∀ (m₁ m₂ : Fin M) (lam₁ lam₂ : ℝ),
      0 < lam₁ → lam₁ < 1 → 0 < lam₂ → lam₂ < 1 →
      (1 - lam₁) • (cyc_up[m₁.val]'m₁.isLt).1 + lam₁ • (cyc_up[m₁.val]'m₁.isLt).2 =
        (1 - lam₂) • (cyc_up[m₂.val]'m₂.isLt).1 + lam₂ • (cyc_up[m₂.val]'m₂.isLt).2 →
      m₁ = m₂ ∧ lam₁ = lam₂ := by
    intro m₁ m₂ lam₁ lam₂ h1_0 h1_1 h2_0 h2_1 hEqP
    have hm₁_tr : m₁.val < cyc_tris.length := by rw [hLen_tris]; exact m₁.isLt
    have hm₂_tr : m₂.val < cyc_tris.length := by rw [hLen_tris]; exact m₂.isLt
    let e₁ := cyc_up[m₁.val]'m₁.isLt
    let e₂ := cyc_up[m₂.val]'m₂.isLt
    let τ₁ := cyc_tris[m₁.val]'hm₁_tr
    let τ₂ := cyc_tris[m₂.val]'hm₂_tr
    have hτ₁_cur : τ₁ ∈ K_cur := (hTris_in_cur τ₁ (List.getElem_mem hm₁_tr)).1
    have hτ₂_cur : τ₂ ∈ K_cur := (hTris_in_cur τ₂ (List.getElem_mem hm₂_tr)).1
    obtain ⟨he₁_sub, _⟩ := hCycleEdgesInTri m₁ hm₁_tr
    obtain ⟨he₂_sub, _⟩ := hCycleEdgesInTri m₂ hm₂_tr
    obtain ⟨hlo₁, hhi₁, he₁_ne, _, _, _⟩ := hEdgeBounds m₁
    obtain ⟨hlo₂, hhi₂, _, _, _, _⟩ := hEdgeBounds m₂
    let p := (1 - lam₁) • e₁.1 + lam₁ • e₁.2
    have hp_τ₁ : p ∈ annTriSet τ₁ :=
      (convex_convexHull ℝ _)
        (subset_convexHull ℝ _ (he₁_sub (Set.mem_insert _ _)))
        (subset_convexHull ℝ _ (he₁_sub (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
        (by linarith) (by linarith) (by ring)
    have hp_e₂ : p ∈ convexHull ℝ ({e₂.1, e₂.2} : Set R3) := by
      change (1 - lam₁) • e₁.1 + lam₁ • e₁.2 ∈ convexHull ℝ ({e₂.1, e₂.2} : Set R3)
      rw [hEqP]
      exact (convex_convexHull ℝ _)
        (subset_convexHull ℝ _ (Set.mem_insert _ _))
        (subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        (by linarith) (by linarith) (by ring)
    have hp_τ₂ : p ∈ annTriSet τ₂ := convexHull_mono he₂_sub hp_e₂
    have hp_inter : p ∈ convexHull ℝ (spbTriVertSet τ₁ ∩ spbTriVertSet τ₂) := by
      have hmem : p ∈ annTriSet τ₁ ∩ annTriSet τ₂ := ⟨hp_τ₁, hp_τ₂⟩
      rwa [hConf_cur τ₁ hτ₁_cur τ₂ hτ₂_cur] at hmem
    obtain ⟨_, _, hEdge₁, _⟩ := hS1 τ₁ (hNonCol_cur τ₁ hτ₁_cur)
    have he₁_in_I : e₁.1 ∈ spbTriVertSet τ₁ ∩ spbTriVertSet τ₂ ∧
        e₁.2 ∈ spbTriVertSet τ₁ ∩ spbTriVertSet τ₂ :=
      ((hEdge₁ e₁.1 (he₁_sub (Set.mem_insert _ _))
        e₁.2 (he₁_sub (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        he₁_ne lam₁ h1_0 h1_1).2 _ Set.inter_subset_left).mp hp_inter
    obtain ⟨_, _, hEdge₂, _⟩ := hS1 τ₂ (hNonCol_cur τ₂ hτ₂_cur)
    have he₁_in_e₂ : e₁.1 ∈ ({e₂.1, e₂.2} : Set R3) ∧ e₁.2 ∈ ({e₂.1, e₂.2} : Set R3) :=
      ((hEdge₂ e₁.1 he₁_in_I.1.2 e₁.2 he₁_in_I.2.2 he₁_ne lam₁ h1_0 h1_1).2
        ({e₂.1, e₂.2} : Set R3) he₂_sub).mp hp_e₂
    have he₁_fst : e₁.1 = e₂.1 := by
      rcases he₁_in_e₂.1 with hEq | hEq
      · exact hEq
      · exfalso; have hEq' : e₁.1 = e₂.2 := Set.mem_singleton_iff.mp hEq
        rw [show (cyc_up[m₁.val]'m₁.isLt).1 = (cyc_up[m₂.val]'m₂.isLt).2 from hEq'] at hlo₁
        linarith
    have he₁_snd : e₁.2 = e₂.2 := by
      rcases he₁_in_e₂.2 with hEq | hEq
      · exfalso
        rw [show (cyc_up[m₁.val]'m₁.isLt).2 = (cyc_up[m₂.val]'m₂.isLt).1 from hEq] at hhi₁
        linarith
      · exact Set.mem_singleton_iff.mp hEq
    have he_eq : e₁ = e₂ := Prod.ext he₁_fst he₁_snd
    have hm_eq : m₁ = m₂ := hUp_inj he_eq
    subst hm_eq
    exact ⟨rfl, hLineInj e₁.1 e₁.2 he₁_ne lam₁ lam₂ hEqP⟩

  
  have ha_nd : a_list.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    let m₁ : Fin M := ⟨i.val, by simpa [a_list, M] using i.isLt⟩
    let m₂ : Fin M := ⟨j.val, by simpa [a_list, M] using j.isLt⟩
    obtain ⟨_, _, _, h0_1, hmp_1, h1_1⟩ := hEdgeBounds m₁
    obtain ⟨_, _, _, h0_2, hmp_2, h1_2⟩ := hEdgeBounds m₂
    have hpt : spbEdgePt3D Ψ_inv (cyc_up[m₁.val]'m₁.isLt) t_minus =
        spbEdgePt3D Ψ_inv (cyc_up[m₂.val]'m₂.isLt) t_minus := by
      simpa [a_list, m₁, m₂] using hij
    rw [hEdgePt_eq, hEdgePt_eq] at hpt
    have hm_eq : m₁ = m₂ := (hCrossEdgePtUniq m₁ m₂ _ _
      h0_1 (lt_trans hmp_1 h1_1) h0_2 (lt_trans hmp_2 h1_2) hpt).1
    have hval : m₁.val = m₂.val := congrArg (@Fin.val M) hm_eq
    exact Fin.ext hval

  
  have hb_nd : b_list.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    let m₁ : Fin M := ⟨i.val, by simpa [b_list, M] using i.isLt⟩
    let m₂ : Fin M := ⟨j.val, by simpa [b_list, M] using j.isLt⟩
    obtain ⟨_, _, _, h0_1, hmp_1, h1_1⟩ := hEdgeBounds m₁
    obtain ⟨_, _, _, h0_2, hmp_2, h1_2⟩ := hEdgeBounds m₂
    have hpt : spbEdgePt3D Ψ_inv (cyc_up[m₁.val]'m₁.isLt) t_plus =
        spbEdgePt3D Ψ_inv (cyc_up[m₂.val]'m₂.isLt) t_plus := by
      simpa [b_list, m₁, m₂] using hij
    rw [hEdgePt_eq, hEdgePt_eq] at hpt
    have hm_eq : m₁ = m₂ := (hCrossEdgePtUniq m₁ m₂ _ _
      (lt_trans h0_1 hmp_1) h1_1 (lt_trans h0_2 hmp_2) h1_2 hpt).1
    have hval : m₁.val = m₂.val := congrArg (@Fin.val M) hm_eq
    exact Fin.ext hval

  
  have hDisj_ab : Disjoint {x : R3 | x ∈ a_list} {x : R3 | x ∈ b_list} := by
    rw [Set.disjoint_left]
    intro x hxa hxb
    rcases List.mem_iff_getElem.mp hxa with ⟨i, hi, rfl⟩
    rcases List.mem_iff_getElem.mp hxb with ⟨j, hj, hEq⟩
    let m₁ : Fin M := ⟨i, by simpa [a_list, M] using hi⟩
    let m₂ : Fin M := ⟨j, by simpa [b_list, M] using hj⟩
    obtain ⟨_, _, _, h0_1, hmp_1, h1_1⟩ := hEdgeBounds m₁
    obtain ⟨_, _, _, h0_2, hmp_2, h1_2⟩ := hEdgeBounds m₂
    have hpt : spbEdgePt3D Ψ_inv (cyc_up[m₁.val]'m₁.isLt) t_minus =
        spbEdgePt3D Ψ_inv (cyc_up[m₂.val]'m₂.isLt) t_plus := by
      simpa [a_list, b_list, m₁, m₂] using hEq.symm
    rw [hEdgePt_eq, hEdgePt_eq] at hpt
    obtain ⟨hm_eq, hlam_eq⟩ := hCrossEdgePtUniq m₁ m₂ _ _
      h0_1 (lt_trans hmp_1 h1_1) (lt_trans h0_2 hmp_2) h1_2 hpt
    have hij : i = j := congrArg Fin.val hm_eq
    subst hij
    dsimp [m₁, m₂] at hmp_1 hlam_eq
    linarith

  
  have hMemVerts_iff : ∀ v : R3,
      v ∈ annSurfVerts K_cur ↔ ∃ t ∈ K_cur, v ∈ spbTriVertSet t := by
    intro v
    unfold annSurfVerts spbTriVertSet
    rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
    simp only [List.mem_cons, List.not_mem_nil, or_false,
      Set.mem_insert_iff, Set.mem_singleton_iff]

  have hEdgePtNotSurfVert : ∀ (m : Fin M) (lam : ℝ), 0 < lam → lam < 1 →
      (1 - lam) • (cyc_up[m.val]'m.isLt).1 + lam • (cyc_up[m.val]'m.isLt).2 ∉
        annSurfVerts K_cur := by
    intro m lam hlam0 hlam1 hmem
    rcases (hMemVerts_iff _).mp hmem with ⟨t, ht_cur, hpt_vt⟩
    have hm_tr : m.val < cyc_tris.length := by rw [hLen_tris]; exact m.isLt
    let e_m := cyc_up[m.val]'m.isLt
    let τ_m := cyc_tris[m.val]'hm_tr
    have hτ_cur : τ_m ∈ K_cur := (hTris_in_cur τ_m (List.getElem_mem hm_tr)).1
    obtain ⟨hem_sub, _⟩ := hCycleEdgesInTri m hm_tr
    obtain ⟨_, _, hem_ne, _, _, _⟩ := hEdgeBounds m
    let p := (1 - lam) • e_m.1 + lam • e_m.2
    have hp_t : p ∈ annTriSet t := subset_convexHull ℝ _ hpt_vt
    have hp_τ : p ∈ annTriSet τ_m :=
      (convex_convexHull ℝ _)
        (subset_convexHull ℝ _ (hem_sub (Set.mem_insert _ _)))
        (subset_convexHull ℝ _ (hem_sub (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
        (by linarith) (by linarith) (by ring)
    have hp_inter : p ∈ convexHull ℝ (spbTriVertSet t ∩ spbTriVertSet τ_m) := by
      have hm_in : p ∈ annTriSet t ∩ annTriSet τ_m := ⟨hp_t, hp_τ⟩
      rwa [hConf_cur t ht_cur τ_m hτ_cur] at hm_in
    obtain ⟨_, _, hEdge_τ, _⟩ := hS1 τ_m (hNonCol_cur τ_m hτ_cur)
    have hem_in_t : e_m.1 ∈ spbTriVertSet t ∩ spbTriVertSet τ_m ∧
        e_m.2 ∈ spbTriVertSet t ∩ spbTriVertSet τ_m :=
      ((hEdge_τ e_m.1 (hem_sub (Set.mem_insert _ _))
        e_m.2 (hem_sub (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        hem_ne lam hlam0 hlam1).2 _ Set.inter_subset_right).mp hp_inter
    obtain ⟨_, _, hEdge_t, _⟩ := hS1 t (hNonCol_cur t ht_cur)
    exact (hEdge_t e_m.1 hem_in_t.1.1 e_m.2 hem_in_t.2.1 hem_ne lam hlam0 hlam1).1 hpt_vt

  have hDisj_ab_Vcur :
      Disjoint ({x : R3 | x ∈ a_list} ∪ {x : R3 | x ∈ b_list})
        {v : R3 | v ∈ annSurfVerts K_cur} := by
    rw [Set.disjoint_left]
    rintro x (hxa | hxb) hxV
    · rcases List.mem_iff_getElem.mp hxa with ⟨i, hi, rfl⟩
      let m : Fin M := ⟨i, by simpa [a_list, M] using hi⟩
      obtain ⟨_, _, _, h0_m, hmp_m, h1_m⟩ := hEdgeBounds m
      have hx_eq : a_list[i]'hi =
          (1 - spbEdgeLam Ψ_inv (cyc_up[m.val]'m.isLt) t_minus) •
            (cyc_up[m.val]'m.isLt).1 +
          (spbEdgeLam Ψ_inv (cyc_up[m.val]'m.isLt) t_minus) •
            (cyc_up[m.val]'m.isLt).2 := by
        simpa [a_list, m] using hEdgePt_eq (cyc_up[m.val]'m.isLt) t_minus
      exact hEdgePtNotSurfVert m _ h0_m (lt_trans hmp_m h1_m) (hx_eq ▸ hxV)
    · rcases List.mem_iff_getElem.mp hxb with ⟨i, hi, rfl⟩
      let m : Fin M := ⟨i, by simpa [b_list, M] using hi⟩
      obtain ⟨_, _, _, h0_m, hmp_m, h1_m⟩ := hEdgeBounds m
      have hx_eq : b_list[i]'hi =
          (1 - spbEdgeLam Ψ_inv (cyc_up[m.val]'m.isLt) t_plus) •
            (cyc_up[m.val]'m.isLt).1 +
          (spbEdgeLam Ψ_inv (cyc_up[m.val]'m.isLt) t_plus) •
            (cyc_up[m.val]'m.isLt).2 := by
        simpa [b_list, m] using hEdgePt_eq (cyc_up[m.val]'m.isLt) t_plus
      exact hEdgePtNotSurfVert m _ (lt_trans h0_m hmp_m) h1_m (hx_eq ▸ hxV)

  
  have hUncrossedTrace : ∀ (m : Fin M) (hm : m.val < cyc_tris.length)
      (σ : AnnTri3), σ ∈ pcsOf m →
      ∀ I : Set R3, I ⊆ spbTriVertSet (cyc_tris[m.val]'hm) →
      let mp1 : Fin M := ⟨(m.val + 1) % M, Nat.mod_lt _ hM_pos⟩
      let e_m := cyc_up[m.val]'m.isLt
      let e_mp1 := cyc_up[mp1.val]'mp1.isLt
      ¬ (({e_m.1, e_m.2} : Set R3) ⊆ I) →
      ¬ (({e_mp1.1, e_mp1.2} : Set R3) ⊆ I) →
      spbTriVertSet σ ∩ convexHull ℝ I = spbTriVertSet σ ∩ I := by
    intro m hm σ hσ I hI
    dsimp only
    intro hnot_m hnot_mp1
    let mp1 : Fin M := ⟨(m.val + 1) % M, Nat.mod_lt _ hM_pos⟩
    let τ_m := cyc_tris[m.val]'hm
    have hτ_cur : τ_m ∈ K_cur := (hTris_in_cur τ_m (List.getElem_mem hm)).1
    obtain ⟨hVert_τ, _, hEdge_τ, _⟩ := hS1 τ_m (hNonCol_cur τ_m hτ_cur)
    obtain ⟨hem_sub, hemp1_sub⟩ := hCycleEdgesInTri m hm
    obtain ⟨_, _, hem_ne, h0_m, hmp_m, h1_m⟩ := hEdgeBounds m
    obtain ⟨_, _, hemp1_ne, h0_mp1, hmp_mp1, h1_mp1⟩ := hEdgeBounds mp1
    obtain ⟨_, hσ_sides⟩ := hPieceProps m hm σ hσ
    have hPairSub_of_and : ∀ {x y : R3}, x ∈ I ∧ y ∈ I → ({x, y} : Set R3) ⊆ I := by
      rintro x y ⟨hx, hy⟩ z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl <;> assumption
    apply Set.Subset.antisymm
    · intro q ⟨hq_σ, hq_hull⟩
      refine ⟨hq_σ, ?_⟩
      rcases hσ_sides with hLo | hHi
      · have hq_mem := hLo hq_σ
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq_mem
        rcases hq_mem with rfl | rfl | rfl | rfl
        · exact (hVert_τ _ (hem_sub (Set.mem_insert _ _)) I hI).mp hq_hull
        · exact (hVert_τ _ (hemp1_sub (Set.mem_insert _ _)) I hI).mp hq_hull
        · exfalso
          rw [hEdgePt_eq] at hq_hull
          exact hnot_m (hPairSub_of_and (((hEdge_τ _ (hem_sub (Set.mem_insert _ _))
            _ (hem_sub (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
            hem_ne _ h0_m (lt_trans hmp_m h1_m)).2 I hI).mp hq_hull))
        · exfalso
          rw [hEdgePt_eq] at hq_hull
          exact hnot_mp1 (hPairSub_of_and (((hEdge_τ _ (hemp1_sub (Set.mem_insert _ _))
            _ (hemp1_sub (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
            hemp1_ne _ h0_mp1 (lt_trans hmp_mp1 h1_mp1)).2 I hI).mp hq_hull))
      · have hq_mem := hHi hq_σ
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq_mem
        rcases hq_mem with rfl | rfl | rfl | rfl
        · exfalso
          rw [hEdgePt_eq] at hq_hull
          exact hnot_m (hPairSub_of_and (((hEdge_τ _ (hem_sub (Set.mem_insert _ _))
            _ (hem_sub (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
            hem_ne _ (lt_trans h0_m hmp_m) h1_m).2 I hI).mp hq_hull))
        · exfalso
          rw [hEdgePt_eq] at hq_hull
          exact hnot_mp1 (hPairSub_of_and (((hEdge_τ _ (hemp1_sub (Set.mem_insert _ _))
            _ (hemp1_sub (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
            hemp1_ne _ (lt_trans h0_mp1 hmp_mp1) h1_mp1).2 I hI).mp hq_hull))
        · exact (hVert_τ _ (hem_sub (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
            I hI).mp hq_hull
        · exact (hVert_τ _ (hemp1_sub (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
            I hI).mp hq_hull
    · exact fun q ⟨hq1, hq2⟩ => ⟨hq1, subset_convexHull ℝ I hq2⟩

  
  have hConf_keep_pcs : ∀ t ∈ K_cur, t ∉ cyc_tris → ∀ m : Fin M, ∀ σ ∈ pcsOf m,
      annTriSet t ∩ annTriSet σ =
        convexHull ℝ (spbTriVertSet t ∩ spbTriVertSet σ) := by
    intro t ht_cur ht_not m σ hσ
    have hm_tr : m.val < cyc_tris.length := by rw [hLen_tris]; exact m.isLt
    let mp1 : Fin M := ⟨(m.val + 1) % M, Nat.mod_lt _ hM_pos⟩
    have hmp1_tr : mp1.val < cyc_tris.length := by rw [hLen_tris]; exact mp1.isLt
    let τ_m := cyc_tris[m.val]'hm_tr
    have hτ_cur : τ_m ∈ K_cur := (hTris_in_cur τ_m (List.getElem_mem hm_tr)).1
    obtain ⟨hσ_sub_τ, hσ_sides⟩ := hPieceProps m hm_tr σ hσ
    have hσ_car_sub : annTriSet σ ⊆ annTriSet τ_m :=
      convexHull_min hσ_sub_τ (convex_convexHull ℝ _)
    let I := spbTriVertSet t ∩ spbTriVertSet τ_m
    have hInter1 : annTriSet t ∩ annTriSet σ = annTriSet σ ∩ convexHull ℝ I := by
      calc annTriSet t ∩ annTriSet σ
          = (annTriSet t ∩ annTriSet τ_m) ∩ annTriSet σ := by
            ext y; simp only [Set.mem_inter_iff]
            exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, hσ_car_sub h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
        _ = convexHull ℝ I ∩ annTriSet σ := by rw [hConf_cur t ht_cur τ_m hτ_cur]
        _ = annTriSet σ ∩ convexHull ℝ I := Set.inter_comm _ _
    obtain ⟨_, _, _, hRestr_τ⟩ := hS1 τ_m (hNonCol_cur τ_m hτ_cur)
    rw [hInter1, hRestr_τ σ hσ_sub_τ I Set.inter_subset_right]
    have hnot_m : ¬ (({(cyc_up[m.val]'m.isLt).1, (cyc_up[m.val]'m.isLt).2} : Set R3) ⊆ I) :=
      fun h => (hCyc_step m hm_tr).2.2.2.2.2 t ht_cur ht_not
        (Set.Subset.trans h Set.inter_subset_left)
    have hnot_mp1 : ¬ (({(cyc_up[mp1.val]'mp1.isLt).1,
        (cyc_up[mp1.val]'mp1.isLt).2} : Set R3) ⊆ I) :=
      fun h => (hCyc_step mp1 hmp1_tr).2.2.2.2.2 t ht_cur ht_not
        (Set.Subset.trans h Set.inter_subset_left)
    rw [hUncrossedTrace m hm_tr σ hσ I Set.inter_subset_right hnot_m hnot_mp1]
    congr 1
    ext q
    simp only [I, Set.mem_inter_iff]
    constructor
    · exact fun ⟨hq_σ, hq_t, _⟩ => ⟨hq_t, hq_σ⟩
    · rintro ⟨hq_t, hq_σ⟩
      refine ⟨hq_σ, hq_t, ?_⟩
      have hq_Vcur : q ∈ annSurfVerts K_cur := (hMemVerts_iff q).mpr ⟨t, ht_cur, hq_t⟩
      have hq_not_ab : q ∉ ({x : R3 | x ∈ a_list} ∪ {x : R3 | x ∈ b_list}) :=
        fun hab => Set.disjoint_right.mp hDisj_ab_Vcur hq_Vcur hab
      obtain ⟨hem_sub, hemp1_sub⟩ := hCycleEdgesInTri m hm_tr
      rcases hσ_sides with hLo | hHi
      · have hq_mem := hLo hq_σ
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq_mem
        rcases hq_mem with rfl | rfl | rfl | rfl
        · exact hem_sub (Set.mem_insert _ _)
        · exact hemp1_sub (Set.mem_insert _ _)
        · exact False.elim (hq_not_ab (Or.inl (List.mem_map.mpr ⟨_, List.getElem_mem m.isLt, rfl⟩)))
        · exact False.elim (hq_not_ab (Or.inl (List.mem_map.mpr ⟨_, List.getElem_mem mp1.isLt, rfl⟩)))
      · have hq_mem := hHi hq_σ
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq_mem
        rcases hq_mem with rfl | rfl | rfl | rfl
        · exact False.elim (hq_not_ab (Or.inr (List.mem_map.mpr ⟨_, List.getElem_mem m.isLt, rfl⟩)))
        · exact False.elim (hq_not_ab (Or.inr (List.mem_map.mpr ⟨_, List.getElem_mem mp1.isLt, rfl⟩)))
        · exact hem_sub (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        · exact hemp1_sub (Set.mem_insert_of_mem _ (Set.mem_singleton _))

  
  have hConf_pcs_pcs : ∀ m₁ m₂ : Fin M, m₁ ≠ m₂ → ∀ σ₁ ∈ pcsOf m₁, ∀ σ₂ ∈ pcsOf m₂,
      annTriSet σ₁ ∩ annTriSet σ₂ =
        convexHull ℝ (spbTriVertSet σ₁ ∩ spbTriVertSet σ₂) := by
    intro m₁ m₂ hm₁₂ σ₁ hσ₁ σ₂ hσ₂
    have hm₁_tr : m₁.val < cyc_tris.length := by rw [hLen_tris]; exact m₁.isLt
    have hm₂_tr : m₂.val < cyc_tris.length := by rw [hLen_tris]; exact m₂.isLt
    let τ₁ := cyc_tris[m₁.val]'hm₁_tr
    let τ₂ := cyc_tris[m₂.val]'hm₂_tr
    have hτ₁_cur : τ₁ ∈ K_cur := (hTris_in_cur τ₁ (List.getElem_mem hm₁_tr)).1
    have hτ₂_cur : τ₂ ∈ K_cur := (hTris_in_cur τ₂ (List.getElem_mem hm₂_tr)).1
    obtain ⟨hσ₁_sub_τ, _⟩ := hPieceProps m₁ hm₁_tr σ₁ hσ₁
    obtain ⟨hσ₂_sub_τ, _⟩ := hPieceProps m₂ hm₂_tr σ₂ hσ₂
    have hσ₁_car : annTriSet σ₁ ⊆ annTriSet τ₁ :=
      convexHull_min hσ₁_sub_τ (convex_convexHull ℝ _)
    have hσ₂_car : annTriSet σ₂ ⊆ annTriSet τ₂ :=
      convexHull_min hσ₂_sub_τ (convex_convexHull ℝ _)
    let I := spbTriVertSet τ₁ ∩ spbTriVertSet τ₂
    let A₁ := spbTriVertSet σ₁ ∩ convexHull ℝ I
    let A₂ := spbTriVertSet σ₂ ∩ convexHull ℝ I
    obtain ⟨_, hFaceInter₁, _, hRestr₁⟩ := hS1 τ₁ (hNonCol_cur τ₁ hτ₁_cur)
    obtain ⟨_, _, _, hRestr₂⟩ := hS1 τ₂ (hNonCol_cur τ₂ hτ₂_cur)
    have hInter_A : annTriSet σ₁ ∩ annTriSet σ₂ = convexHull ℝ A₁ ∩ convexHull ℝ A₂ := by
      have hEq1 : annTriSet σ₁ ∩ annTriSet σ₂ =
          (annTriSet σ₁ ∩ (annTriSet τ₁ ∩ annTriSet τ₂)) ∩
          (annTriSet σ₂ ∩ (annTriSet τ₁ ∩ annTriSet τ₂)) := by
        ext y; simp only [Set.mem_inter_iff]
        exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, hσ₁_car h1, hσ₂_car h2⟩, ⟨h2, hσ₁_car h1, hσ₂_car h2⟩⟩,
          fun ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ => ⟨h1, h2⟩⟩
      rw [hEq1, hConf_cur τ₁ hτ₁_cur τ₂ hτ₂_cur,
        hRestr₁ σ₁ hσ₁_sub_τ I Set.inter_subset_left,
        hRestr₂ σ₂ hσ₂_sub_τ I Set.inter_subset_right]
    have hA_cap : A₁ ∩ A₂ = spbTriVertSet σ₁ ∩ spbTriVertSet σ₂ := by
      ext q; simp only [A₁, A₂, Set.mem_inter_iff]
      constructor
      · exact fun ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ => ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        have hq_I : q ∈ convexHull ℝ I := by
          have hq_inter : q ∈ annTriSet τ₁ ∩ annTriSet τ₂ :=
            ⟨hσ₁_car (subset_convexHull ℝ _ h1), hσ₂_car (subset_convexHull ℝ _ h2)⟩
          rwa [hConf_cur τ₁ hτ₁_cur τ₂ hτ₂_cur] at hq_inter
        exact ⟨⟨h1, hq_I⟩, ⟨h2, hq_I⟩⟩
    rw [hInter_A, ← hA_cap]
    rcases hSharedDichot m₁ m₂ hm₁_tr hm₂_tr hm₁₂ with hNoCross | ⟨k, hI_eq⟩
    · have hNoEdgeSub : ∀ j : Fin M,
          ¬ (({(cyc_up[j.val]'j.isLt).1, (cyc_up[j.val]'j.isLt).2} : Set R3) ⊆ I) := by
        intro j hj_sub
        obtain ⟨hlo_j, hhi_j, _, _, _, _⟩ := hEdgeBounds j
        exact hNoCross ⟨(cyc_up[j.val]'j.isLt).1, hj_sub (by simp),
          (cyc_up[j.val]'j.isLt).2, hj_sub (by simp), hlo_j, hhi_j⟩
      have hA₁_eq : A₁ = spbTriVertSet σ₁ ∩ I :=
        hUncrossedTrace m₁ hm₁_tr σ₁ hσ₁ I Set.inter_subset_left
          (hNoEdgeSub m₁) (hNoEdgeSub ⟨(m₁.val + 1) % M, Nat.mod_lt _ hM_pos⟩)
      have hA₂_eq : A₂ = spbTriVertSet σ₂ ∩ I :=
        hUncrossedTrace m₂ hm₂_tr σ₂ hσ₂ I Set.inter_subset_right
          (hNoEdgeSub m₂) (hNoEdgeSub ⟨(m₂.val + 1) % M, Nat.mod_lt _ hM_pos⟩)
      rw [hA₁_eq, hA₂_eq]
      exact hFaceInter₁ _ _
        (Set.Subset.trans Set.inter_subset_right Set.inter_subset_left)
        (Set.Subset.trans Set.inter_subset_right Set.inter_subset_left)
    · let e_k := cyc_up[k.val]'k.isLt
      obtain ⟨hlo_k, hhi_k, hek_ne, h0_k, hmp_k, h1_k⟩ := hEdgeBounds k
      let lam_a := spbEdgeLam Ψ_inv e_k t_minus
      let lam_b := spbEdgeLam Ψ_inv e_k t_plus
      let a_k := (1 - lam_a) • e_k.1 + lam_a • e_k.2
      let b_k := (1 - lam_b) • e_k.1 + lam_b • e_k.2
      have hTraceOnSharedEdge : ∀ (m : Fin M) (hm : m.val < cyc_tris.length)
          (σ : AnnTri3), σ ∈ pcsOf m →
          ({e_k.1, e_k.2} : Set R3) ⊆ spbTriVertSet (cyc_tris[m.val]'hm) →
          let A := spbTriVertSet σ ∩ convexHull ℝ ({e_k.1, e_k.2} : Set R3)
          A ⊆ ({e_k.1, a_k} : Set R3) ∨ A ⊆ ({b_k, e_k.2} : Set R3) := by
        intro m hm σ hσ hek_sub
        dsimp only
        let mp1 : Fin M := ⟨(m.val + 1) % M, Nat.mod_lt _ hM_pos⟩
        let τ_m := cyc_tris[m.val]'hm
        have hτ_cur : τ_m ∈ K_cur := (hTris_in_cur τ_m (List.getElem_mem hm)).1
        obtain ⟨hVert_τ, _, hEdge_τ, _⟩ := hS1 τ_m (hNonCol_cur τ_m hτ_cur)
        obtain ⟨hem_sub, hemp1_sub⟩ := hCycleEdgesInTri m hm
        obtain ⟨hlo_m, hhi_m, hem_ne, h0_m, hmp_m, h1_m⟩ := hEdgeBounds m
        obtain ⟨hlo_mp1, hhi_mp1, hemp1_ne, h0_mp1, hmp_mp1, h1_mp1⟩ := hEdgeBounds mp1
        obtain ⟨_, hσ_sides⟩ := hPieceProps m hm σ hσ
        have hMatchEdge : ∀ j : Fin M,
            (cyc_up[j.val]'j.isLt).1 ∈ ({e_k.1, e_k.2} : Set R3) ∧
              (cyc_up[j.val]'j.isLt).2 ∈ ({e_k.1, e_k.2} : Set R3) →
            cyc_up[j.val]'j.isLt = e_k := by
          rintro j ⟨hj1, hj2⟩
          obtain ⟨hlo_j, hhi_j, _, _, _, _⟩ := hEdgeBounds j
          have hf : (cyc_up[j.val]'j.isLt).1 = e_k.1 := by
            rcases hj1 with hEq | hEq
            · exact hEq
            · exfalso; have hEq' := Set.mem_singleton_iff.mp hEq
              rw [hEq'] at hlo_j; linarith
          have hs : (cyc_up[j.val]'j.isLt).2 = e_k.2 := by
            rcases hj2 with hEq | hEq
            · exfalso; rw [hEq] at hhi_j; linarith
            · exact Set.mem_singleton_iff.mp hEq
          exact Prod.ext hf hs
        rcases hσ_sides with hLo | hHi
        · left
          intro q ⟨hq_σ, hq_hull⟩
          have hq_mem := hLo hq_σ
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq_mem ⊢
          rcases hq_mem with rfl | rfl | rfl | rfl
          · have hq_in := (hVert_τ _ (hem_sub (Set.mem_insert _ _)) _ hek_sub).mp hq_hull
            rcases hq_in with hEq | hEq
            · exact Or.inl hEq
            · exfalso; have hEq' := Set.mem_singleton_iff.mp hEq
              rw [hEq'] at hlo_m; linarith
          · have hq_in := (hVert_τ _ (hemp1_sub (Set.mem_insert _ _)) _ hek_sub).mp hq_hull
            rcases hq_in with hEq | hEq
            · exact Or.inl hEq
            · exfalso; have hEq' := Set.mem_singleton_iff.mp hEq
              rw [hEq'] at hlo_mp1; linarith
          · right
            rw [hEdgePt_eq] at hq_hull ⊢
            have he_eq := hMatchEdge m (((hEdge_τ _ (hem_sub (Set.mem_insert _ _))
              _ (hem_sub (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
              hem_ne _ h0_m (lt_trans hmp_m h1_m)).2 _ hek_sub).mp hq_hull)
            dsimp only [a_k, lam_a]
            rw [he_eq]
          · right
            rw [hEdgePt_eq] at hq_hull ⊢
            have he_eq : cyc_up[(m.val + 1) % M]'(Nat.mod_lt _ hM_pos) = e_k :=
              hMatchEdge mp1 (((hEdge_τ _ (hemp1_sub (Set.mem_insert _ _))
                _ (hemp1_sub (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
                hemp1_ne _ h0_mp1 (lt_trans hmp_mp1 h1_mp1)).2 _ hek_sub).mp hq_hull)
            dsimp only [a_k, lam_a]
            rw [he_eq]
        · right
          intro q ⟨hq_σ, hq_hull⟩
          have hq_mem := hHi hq_σ
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq_mem ⊢
          rcases hq_mem with rfl | rfl | rfl | rfl
          · left
            rw [hEdgePt_eq] at hq_hull ⊢
            have he_eq := hMatchEdge m (((hEdge_τ _ (hem_sub (Set.mem_insert _ _))
              _ (hem_sub (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
              hem_ne _ (lt_trans h0_m hmp_m) h1_m).2 _ hek_sub).mp hq_hull)
            dsimp only [b_k, lam_b]
            rw [he_eq]
          · left
            rw [hEdgePt_eq] at hq_hull ⊢
            have he_eq : cyc_up[(m.val + 1) % M]'(Nat.mod_lt _ hM_pos) = e_k :=
              hMatchEdge mp1 (((hEdge_τ _ (hemp1_sub (Set.mem_insert _ _))
                _ (hemp1_sub (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
                hemp1_ne _ (lt_trans h0_mp1 hmp_mp1) h1_mp1).2 _ hek_sub).mp hq_hull)
            dsimp only [b_k, lam_b]
            rw [he_eq]
          · have hq_in := (hVert_τ _ (hem_sub (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
              _ hek_sub).mp hq_hull
            rcases hq_in with hEq | hEq
            · exfalso; rw [hEq] at hhi_m; linarith
            · exact Or.inr (Set.mem_singleton_iff.mp hEq)
          · have hq_in := (hVert_τ _ (hemp1_sub (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
              _ hek_sub).mp hq_hull
            rcases hq_in with hEq | hEq
            · exfalso; rw [hEq] at hhi_mp1; linarith
            · exact Or.inr (Set.mem_singleton_iff.mp hEq)
      have hek_sub₁ : ({e_k.1, e_k.2} : Set R3) ⊆ spbTriVertSet τ₁ :=
        hI_eq ▸ Set.inter_subset_left
      have hek_sub₂ : ({e_k.1, e_k.2} : Set R3) ⊆ spbTriVertSet τ₂ :=
        hI_eq ▸ Set.inter_subset_right
      have hA₁_cases : A₁ ⊆ ({e_k.1, a_k} : Set R3) ∨ A₁ ⊆ ({b_k, e_k.2} : Set R3) := by
        dsimp only [A₁, I, τ₁, τ₂]; rw [hI_eq]
        exact hTraceOnSharedEdge m₁ hm₁_tr σ₁ hσ₁ hek_sub₁
      have hA₂_cases : A₂ ⊆ ({e_k.1, a_k} : Set R3) ∨ A₂ ⊆ ({b_k, e_k.2} : Set R3) := by
        dsimp only [A₂, I, τ₁, τ₂]; rw [hI_eq]
        exact hTraceOnSharedEdge m₂ hm₂_tr σ₂ hσ₂ hek_sub₂
      exact hS2 e_k.1 e_k.2 lam_a lam_b hek_ne h0_k hmp_k h1_k A₁ A₂ hA₁_cases hA₂_cases

  exact ⟨ha_nd, hb_nd, hDisj_ab, hDisj_ab_Vcur, hConf_keep_pcs, hConf_pcs_pcs⟩


theorem spb_excision_comb_fans_bdry_and_chi : ∀ (K_cur : List AnnTri3) (Ψ_inv : R3 → R3) (t_minus t_plus : ℝ)
      (cyc_up : List (R3 × R3)) (cyc_tris : List AnnTri3),
      IsOrientedTriSurf2 K_cur →
      t_minus < t_plus →
      spbIsSignPlusCycle K_cur Ψ_inv t_minus t_plus cyc_up cyc_tris →
      (let a_list := cyc_up.map (fun e => spbEdgePt3D Ψ_inv e t_minus)
       let b_list := cyc_up.map (fun e => spbEdgePt3D Ψ_inv e t_plus)
       a_list.Nodup ∧
       b_list.Nodup ∧
       Disjoint {x : R3 | x ∈ a_list} {x : R3 | x ∈ b_list} ∧
       Disjoint ({x : R3 | x ∈ a_list} ∪ {x : R3 | x ∈ b_list})
         {v : R3 | v ∈ annSurfVerts K_cur}) →
      (let a_list := cyc_up.map (fun e => spbEdgePt3D Ψ_inv e t_minus)
       let b_list := cyc_up.map (fun e => spbEdgePt3D Ψ_inv e t_plus)
       let K_rem := spbExRemSurf K_cur Ψ_inv t_minus t_plus cyc_up cyc_tris
       K_rem.Nodup ∧
       (annDirEdges K_rem).Nodup ∧
       (∀ v ∈ annSurfVerts K_rem, IsValidVertexFan (annLinkArrows K_rem v) v) ∧
       (annBdryEdges K_rem).Perm
         (annBdryEdges K_cur ++ cycleDirEdges a_list ++ cycleDirEdges b_list.reverse) ∧
       {v : R3 | v ∈ annSurfVerts K_rem} =
         {v : R3 | v ∈ annSurfVerts K_cur} ∪ {x : R3 | x ∈ a_list} ∪ {x : R3 | x ∈ b_list} ∧
       annNegTwoChi K_rem = annNegTwoChi K_cur ∧
       (∀ e ∈ annDirEdges K_rem, e.1 ∈ a_list → e.2 ∈ a_list → e ∈ cycleDirEdges a_list) ∧
       (∀ σ ∈ K_rem, ¬ (spbTriVertSet σ ⊆ {x : R3 | x ∈ a_list})) ∧
       (∀ e ∈ annDirEdges K_rem, e.1 ∈ b_list.reverse → e.2 ∈ b_list.reverse →
         e ∈ cycleDirEdges b_list.reverse) ∧
       (∀ σ ∈ K_rem, ¬ (spbTriVertSet σ ⊆ {x : R3 | x ∈ b_list.reverse}))) :=
by
  classical
  intro K_cur Ψ_inv t_minus t_plus cyc_up cyc_tris hOri_cur ht_mp hCyc hDisj_hyp
  obtain ⟨hKcur_nd, hDir_cur_nd, hNC_cur, _, hFans_cur⟩ := hOri_cur
  obtain ⟨hM_ge3, hLen_tris, hUp_nd, hTris_nd, hTris_in_cur, hCyc_step⟩ := hCyc
  rcases hDisj_hyp with ⟨ha_nd, hb_nd, hDisj_ab, hDisj_ab_Vcur⟩

  let M : ℕ := cyc_up.length
  have hM_ge3' : 3 ≤ M := hM_ge3
  have hM_pos : 0 < M := by omega
  let a_list : List R3 := cyc_up.map (fun e => spbEdgePt3D Ψ_inv e t_minus)
  let b_list : List R3 := cyc_up.map (fun e => spbEdgePt3D Ψ_inv e t_plus)
  let K_keep : List AnnTri3 :=
    K_cur.filter (fun t => @decide (t ∉ cyc_tris) (Classical.propDecidable _))
  let nxt : Fin M → Fin M := fun m => ⟨(m.val + 1) % M, Nat.mod_lt _ hM_pos⟩
  let prv : Fin M → Fin M := fun m => ⟨(m.val + M - 1) % M, Nat.mod_lt _ hM_pos⟩
  let eAt : Fin M → R3 × R3 := fun m => cyc_up[m.val]'m.isLt
  let τAt : Fin M → AnnTri3 := fun m => cyc_tris[m.val]'(by rw [hLen_tris]; exact m.isLt)
  let aAt : Fin M → R3 := fun m => a_list[m.val]'(by simp [a_list, M])
  let bAt : Fin M → R3 := fun m => b_list[m.val]'(by simp [b_list, M])
  let pcsOf : Fin M → List AnnTri3 := fun m =>
    spbExPieceAt Ψ_inv t_minus t_plus (eAt m) (eAt (nxt m))
  let K_new : List AnnTri3 := (List.finRange M).flatMap pcsOf
  let K_rem : List AnnTri3 := spbExRemSurf K_cur Ψ_inv t_minus t_plus cyc_up cyc_tris
  have hKrem_def : K_rem = K_keep ++ K_new := rfl

  
  
  
  have hPull : ∀ {α : Type} (x : α) (l₁ l₂ : List α),
      (l₁ ++ x :: l₂).Perm (x :: (l₁ ++ l₂)) := by
    intro α x l₁ l₂
    induction l₁ with
    | nil => exact List.Perm.refl _
    | cons y ys ih => exact (List.Perm.cons y ih).trans (List.Perm.swap x y _)

  have hFlatAppPerm : ∀ {α β : Type} (L : List α) (f g : α → List β),
      (L.flatMap (fun x => f x ++ g x)).Perm (L.flatMap f ++ L.flatMap g) := by
    intro α β L f g
    induction L with
    | nil => exact List.Perm.refl _
    | cons hd tl ih =>
      simp only [List.flatMap_cons]
      have p1 : (f hd ++ g hd ++ tl.flatMap (fun x => f x ++ g x)).Perm
          (f hd ++ (g hd ++ tl.flatMap f) ++ tl.flatMap g) := by
        simpa only [List.append_assoc] using List.Perm.append_left (f hd ++ g hd) ih
      have p2 : (f hd ++ (g hd ++ tl.flatMap f) ++ tl.flatMap g).Perm
          ((f hd ++ tl.flatMap f) ++ (g hd ++ tl.flatMap g)) := by
        simpa only [List.append_assoc] using
          (List.Perm.append_left (f hd) List.perm_append_comm).append_right (tl.flatMap g)
      exact p1.trans p2

  have hOneSupp : ∀ {α β : Type} (L : List α) (f : α → List β) (y : α),
      L.Nodup → y ∈ L → (∀ z ∈ L, z ≠ y → f z = []) → L.flatMap f = f y := by
    intro α β L f y hnd hy hzero
    induction L with
    | nil => cases hy
    | cons hd tl ih =>
      obtain ⟨hhd_not, htl_nd⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp hy with rfl | hy_tl
      · have htl_zero : tl.flatMap f = [] := by
          rw [List.flatMap_eq_nil_iff]
          intro z hz
          exact hzero z (List.mem_cons_of_mem _ hz) (fun hEq => hhd_not (hEq ▸ hz))
        simp [List.flatMap_cons, htl_zero]
      · have hhd_ne : hd ≠ y := fun hEq => hhd_not (hEq ▸ hy_tl)
        rw [List.flatMap_cons, hzero hd List.mem_cons_self hhd_ne, List.nil_append]
        exact ih htl_nd hy_tl (fun z hz hzy => hzero z (List.mem_cons_of_mem _ hz) hzy)

  have hTwoSupp : ∀ {α β : Type} (L : List α) (f : α → List β) (x y : α),
      L.Nodup → x ∈ L → y ∈ L → x ≠ y →
      (∀ z ∈ L, z ≠ x → z ≠ y → f z = []) →
      (L.flatMap f).Perm (f x ++ f y) := by
    intro α β L f x y hnd hx hy hxy hzero
    induction L with
    | nil => cases hx
    | cons hd tl ih =>
      obtain ⟨hhd_not, htl_nd⟩ := List.nodup_cons.mp hnd
      by_cases hhx : hd = x
      · subst hhx
        have hy_tl : y ∈ tl := by
          rcases List.mem_cons.mp hy with hEq | hmem
          · exact absurd hEq.symm hxy
          · exact hmem
        have htl_eq : tl.flatMap f = f y :=
          hOneSupp tl f y htl_nd hy_tl (fun z hz hzy =>
            hzero z (List.mem_cons_of_mem _ hz) (fun hzx => hhd_not (hzx ▸ hz)) hzy)
        rw [List.flatMap_cons, htl_eq]
      · by_cases hhy : hd = y
        · subst hhy
          have hx_tl : x ∈ tl := by
            rcases List.mem_cons.mp hx with hEq | hmem
            · exact absurd hEq hxy
            · exact hmem
          have htl_eq : tl.flatMap f = f x :=
            hOneSupp tl f x htl_nd hx_tl (fun z hz hzx =>
              hzero z (List.mem_cons_of_mem _ hz) hzx (fun hzy => hhd_not (hzy ▸ hz)))
          rw [List.flatMap_cons, htl_eq]
          exact List.perm_append_comm
        · have hx_tl : x ∈ tl := by
            rcases List.mem_cons.mp hx with hEq | hmem
            · exact absurd hEq.symm hhx
            · exact hmem
          have hy_tl : y ∈ tl := by
            rcases List.mem_cons.mp hy with hEq | hmem
            · exact absurd hEq.symm hhy
            · exact hmem
          rw [List.flatMap_cons, hzero hd List.mem_cons_self hhx hhy, List.nil_append]
          exact ih htl_nd hx_tl hy_tl (fun z hz => hzero z (List.mem_cons_of_mem _ hz))

  have hFlatFlat : ∀ {α β γ : Type} (L : List α) (f : α → List β) (g : β → List γ),
      (L.flatMap f).flatMap g = L.flatMap (fun x => (f x).flatMap g) := by
    intro α β γ L f g
    induction L with
    | nil => rfl
    | cons hd tl ih => rw [List.flatMap_cons, List.flatMap_append, List.flatMap_cons, ih]

  have hNodupMapOn : ∀ {α β : Type} {L : List α} {f : α → β},
      L.Nodup → (∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) → (L.map f).Nodup := by
    intro α β L f hnd hinj
    induction L with
    | nil => exact List.nodup_nil
    | cons hd tl ih =>
      obtain ⟨hhd, htl⟩ := List.nodup_cons.mp hnd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih htl (fun x hx y hy =>
        hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨y, hy, hyEq⟩
      have hEq := hinj y (List.mem_cons_of_mem _ hy) hd List.mem_cons_self hyEq
      exact hhd (hEq ▸ hy)

  have hDecTrue : ∀ {P : Prop}, P → @decide P (Classical.propDecidable P) = true :=
    fun h => (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr h

  have hDecFalse : ∀ {P : Prop}, ¬ P → @decide P (Classical.propDecidable P) = false :=
    fun h => (@decide_eq_false_iff_not _ (Classical.propDecidable _)).mpr h

  have hIfPos : ∀ {α : Type} {P : Prop} {a b : α}, P →
      (if @decide P (Classical.propDecidable P) then a else b) = a := by
    intro α P a b h; rw [hDecTrue h]; rfl

  have hIfNeg : ∀ {α : Type} {P : Prop} {a b : α}, ¬ P →
      (if @decide P (Classical.propDecidable P) then a else b) = b := by
    intro α P a b h; rw [hDecFalse h]; rfl

  have hMem3 : ∀ {α : Type} {x a b c : α}, x ∈ [a, b, c] ↔ x = a ∨ x = b ∨ x = c := by
    intro α x a b c; simp

  have hMem4 : ∀ {α : Type} {x a b c d : α},
      x ∈ [a, b, c, d] ↔ x = a ∨ x = b ∨ x = c ∨ x = d := by
    intro α x a b c d; simp

  have hNodup2 : ∀ {α : Type} {a b : α}, a ≠ b → [a, b].Nodup := by
    intro α a b h; simp [h]

  have hNodup3 : ∀ {α : Type} {a b c : α}, a ≠ b → a ≠ c → b ≠ c → [a, b, c].Nodup := by
    intro α a b c h1 h2 h3; simp [h1, h2, h3]

  have hNodup4 : ∀ {α : Type} {a b c d : α},
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → [a, b, c, d].Nodup := by
    intro α a b c d h1 h2 h3 h4 h5 h6; simp [h1, h2, h3, h4, h5, h6]

  have hSymCancel : ∀ {D S C : List (R3 × R3)},
      D.Perm (S ++ C) →
      (S ++ C).Nodup →
      (∀ x : R3 × R3, x ∈ C ↔ (x.2, x.1) ∈ C) →
      ∀ e : R3 × R3,
        (e ∈ D ∧ (e.2, e.1) ∉ D) ↔ (e ∈ S ∧ (e.2, e.1) ∉ S) := by
    intro D S C hPerm hNd hSym e
    have hDisj : ∀ x ∈ S, ∀ y ∈ C, x ≠ y := (List.nodup_append.mp hNd).2.2
    have hMem : ∀ z : R3 × R3, z ∈ D ↔ z ∈ S ∨ z ∈ C := fun z => by
      rw [hPerm.mem_iff, List.mem_append]
    rw [hMem e, hMem (e.2, e.1)]
    by_cases heC : e ∈ C
    · have hswC : (e.2, e.1) ∈ C := (hSym e).mp heC
      have heNotS : e ∉ S := fun heS => hDisj e heS e heC rfl
      exact ⟨fun ⟨_, h2⟩ => False.elim (h2 (Or.inr hswC)),
        fun ⟨heS, _⟩ => False.elim (heNotS heS)⟩
    · have hswNotC : (e.2, e.1) ∉ C := fun hsw =>
        heC (by simpa using (hSym (e.2, e.1)).mp hsw)
      simp only [heC, hswNotC, or_false]

  have hTriDist : ∀ {p q r : R3},
      ¬ Collinear ℝ ({p, q, r} : Set R3) → p ≠ q ∧ q ≠ r ∧ r ≠ p := by
    intro p q r hnc
    refine ⟨?_, ?_, ?_⟩
    · intro h; subst h
      exact hnc ((collinear_pair ℝ p r).subset (by intro x hx; simp at hx ⊢; exact hx))
    · intro h; subst h
      exact hnc ((collinear_pair ℝ p q).subset (by intro x hx; simp at hx ⊢; exact hx))
    · intro h; subst h
      exact hnc ((collinear_pair ℝ r q).subset (by intro x hx; simp at hx ⊢; tauto))

  have hMem_verts_iff : ∀ (S : List AnnTri3) (v : R3),
      v ∈ annSurfVerts S ↔ ∃ t ∈ S, v ∈ spbTriVertSet t := by
    intro S v
    unfold annSurfVerts spbTriVertSet
    rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
    simp only [List.mem_cons, List.not_mem_nil, or_false,
      Set.mem_insert_iff, Set.mem_singleton_iff]

  
  have hNxt_prv : ∀ m : Fin M, nxt (prv m) = m := by
    intro m; apply Fin.ext; dsimp only [nxt, prv]
    by_cases hm0 : m.val = 0
    · rw [hm0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : M - 1 < M),
        show M - 1 + 1 = M by omega, Nat.mod_self]
    · have h1 : m.val + M - 1 = (m.val - 1) + M := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : m.val - 1 < M),
        show m.val - 1 + 1 = m.val by omega, Nat.mod_eq_of_lt m.isLt]

  have hPrv_nxt : ∀ m : Fin M, prv (nxt m) = m := by
    intro m; apply Fin.ext; dsimp only [nxt, prv]
    by_cases hm1 : m.val + 1 < M
    · rw [Nat.mod_eq_of_lt hm1, show m.val + 1 + M - 1 = m.val + M by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt m.isLt]
    · have heq : m.val + 1 = M := by have := m.isLt; omega
      rw [heq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : M - 1 < M)]
      omega

  have hInj_nxt : Function.Injective nxt := fun m₁ m₂ h => by
    have := congrArg prv h; rwa [hPrv_nxt, hPrv_nxt] at this

  have hNxt_ne : ∀ m : Fin M, nxt m ≠ m := by
    intro m hEq
    have hv : (m.val + 1) % M = m.val := congrArg Fin.val hEq
    by_cases hm1 : m.val + 1 < M
    · rw [Nat.mod_eq_of_lt hm1] at hv; omega
    · have heq : m.val + 1 = M := by have := m.isLt; omega
      rw [heq, Nat.mod_self] at hv; omega

  have hPrv_ne : ∀ m : Fin M, prv m ≠ m := fun m hEq =>
    hNxt_ne (prv m) (by rw [hNxt_prv]; exact hEq.symm)

  have hNxt_ne_prv : ∀ m : Fin M, nxt m ≠ prv m := by
    intro m hEq
    have hv : (m.val + 1) % M = (m.val + M - 1) % M := congrArg Fin.val hEq
    by_cases hm0 : m.val = 0
    · rw [hm0, Nat.zero_add, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < M),
        Nat.mod_eq_of_lt (by omega : M - 1 < M)] at hv
      omega
    · by_cases hm1 : m.val + 1 < M
      · have hp : m.val + M - 1 = (m.val - 1) + M := by omega
        rw [Nat.mod_eq_of_lt hm1, hp, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : m.val - 1 < M)] at hv
        omega
      · have heq : m.val + 1 = M := by have := m.isLt; omega
        have hp : m.val + M - 1 = (M - 2) + M := by omega
        rw [heq, Nat.mod_self, hp, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : M - 2 < M)] at hv
        omega

  have hFinRange_nxt_perm : ((List.finRange M).map nxt).Perm (List.finRange M) := by
    refine (List.perm_ext_iff_of_nodup
      ((List.nodup_finRange M).map hInj_nxt) (List.nodup_finRange M)).mpr (fun m => ?_)
    simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
    exact ⟨prv m, hNxt_prv m⟩

  
  have hInj_eAt : Function.Injective eAt := fun m₁ m₂ h => by
    have hInj := List.nodup_iff_injective_getElem.mp hUp_nd
    exact Fin.ext (congrArg Fin.val (hInj h))

  have hInj_aAt : Function.Injective aAt := fun m₁ m₂ h => by
    have hInj := List.nodup_iff_injective_getElem.mp ha_nd
    have hf : (⟨m₁.val, by simp [a_list, M]⟩ : Fin a_list.length) =
        ⟨m₂.val, by simp [a_list, M]⟩ := hInj h
    exact Fin.ext (Fin.mk.inj hf)

  have hInj_bAt : Function.Injective bAt := fun m₁ m₂ h => by
    have hInj := List.nodup_iff_injective_getElem.mp hb_nd
    have hf : (⟨m₁.val, by simp [b_list, M]⟩ : Fin b_list.length) =
        ⟨m₂.val, by simp [b_list, M]⟩ := hInj h
    exact Fin.ext (Fin.mk.inj hf)

  have haAt_eq : ∀ m : Fin M, aAt m = spbEdgePt3D Ψ_inv (eAt m) t_minus := fun m => by
    simp [aAt, a_list, eAt]
  have hbAt_eq : ∀ m : Fin M, bAt m = spbEdgePt3D Ψ_inv (eAt m) t_plus := fun m => by
    simp [bAt, b_list, eAt]
  have haAt_mem : ∀ m : Fin M, aAt m ∈ a_list := fun m => List.getElem_mem _
  have hbAt_mem : ∀ m : Fin M, bAt m ∈ b_list := fun m => List.getElem_mem _
  have hτAt_mem_cyc : ∀ m : Fin M, τAt m ∈ cyc_tris := fun m => List.getElem_mem _
  have hτAt_mem_cur : ∀ m : Fin M, τAt m ∈ K_cur := fun m =>
    (hTris_in_cur (τAt m) (hτAt_mem_cyc m)).1

  have hDisj_A_B : ∀ x ∈ a_list, x ∉ b_list := fun x hxa hxb =>
    Set.disjoint_left.mp hDisj_ab hxa hxb
  have hDisj_A_V : ∀ x ∈ a_list, x ∉ annSurfVerts K_cur := fun x hxa hxv =>
    Set.disjoint_left.mp hDisj_ab_Vcur (Or.inl hxa) hxv
  have hDisj_B_V : ∀ x ∈ b_list, x ∉ annSurfVerts K_cur := fun x hxb hxv =>
    Set.disjoint_left.mp hDisj_ab_Vcur (Or.inr hxb) hxv

  
  have hStep : ∀ m : Fin M,
      (Ψ_inv (eAt m).1) 2 < t_minus ∧
      t_plus < (Ψ_inv (eAt m).2) 2 ∧
      (((eAt m).1 = (eAt (nxt m)).1 ∧ (eAt m).2 ≠ (eAt (nxt m)).2 ∧
        (τAt m = ((eAt m).1, (eAt m).2, (eAt (nxt m)).2) ∨
         τAt m = ((eAt m).2, (eAt (nxt m)).2, (eAt m).1) ∨
         τAt m = ((eAt (nxt m)).2, (eAt m).1, (eAt m).2))) ∨
       ((eAt m).1 ≠ (eAt (nxt m)).1 ∧ (eAt m).2 = (eAt (nxt m)).2 ∧
        (τAt m = ((eAt m).2, (eAt (nxt m)).1, (eAt m).1) ∨
         τAt m = ((eAt (nxt m)).1, (eAt m).1, (eAt m).2) ∨
         τAt m = ((eAt m).1, (eAt m).2, (eAt (nxt m)).1)))) ∧
      (∀ t ∈ K_cur, t ∉ cyc_tris → ¬ ({(eAt m).1, (eAt m).2} : Set R3) ⊆ spbTriVertSet t) := by
    intro m
    have hm_tr : m.val < cyc_tris.length := by rw [hLen_tris]; exact m.isLt
    obtain ⟨hlo, hhi, _, _, hCases, hNotSub⟩ := hCyc_step m hm_tr
    have hNC_m := hNC_cur (τAt m) (hτAt_mem_cur m)
    have hDist := hTriDist hNC_m
    refine ⟨hlo, hhi, ?_, hNotSub⟩
    rcases hCases with ⟨heq1, h1 | h2 | h3⟩ | ⟨heq2, h1 | h2 | h3⟩
    · left
      have hne2 : (eAt m).2 ≠ (eAt (nxt m)).2 := by change τAt m = _ at h1; rw [h1] at hDist; exact hDist.2.1
      exact ⟨heq1, hne2, Or.inl h1⟩
    · left
      have hne2 : (eAt m).2 ≠ (eAt (nxt m)).2 := by change τAt m = _ at h2; rw [h2] at hDist; exact hDist.1
      exact ⟨heq1, hne2, Or.inr (Or.inl h2)⟩
    · left
      have hne2 : (eAt m).2 ≠ (eAt (nxt m)).2 := by
        change τAt m = _ at h3; rw [h3] at hDist; dsimp only at hDist; exact hDist.2.2
      exact ⟨heq1, hne2, Or.inr (Or.inr h3)⟩
    · right
      have hne1 : (eAt m).1 ≠ (eAt (nxt m)).1 := by
        change τAt m = _ at h1; rw [h1] at hDist; dsimp only at hDist; exact hDist.2.1.symm
      exact ⟨hne1, heq2, Or.inl h1⟩
    · right
      have hne1 : (eAt m).1 ≠ (eAt (nxt m)).1 := by
        change τAt m = _ at h2; rw [h2] at hDist; dsimp only at hDist; exact hDist.1.symm
      exact ⟨hne1, heq2, Or.inr (Or.inl h2)⟩
    · right
      have hne1 : (eAt m).1 ≠ (eAt (nxt m)).1 := by
        change τAt m = _ at h3; rw [h3] at hDist; dsimp only at hDist; exact hDist.2.2.symm
      exact ⟨hne1, heq2, Or.inr (Or.inr h3)⟩

  have heAt_in_Vcur : ∀ m : Fin M,
      (eAt m).1 ∈ annSurfVerts K_cur ∧ (eAt m).2 ∈ annSurfVerts K_cur := by
    intro m
    rw [hMem_verts_iff, hMem_verts_iff]
    rcases (hStep m).2.2.1 with ⟨_, _, h1 | h2 | h3⟩ | ⟨_, _, h1 | h2 | h3⟩
    · exact ⟨⟨τAt m, hτAt_mem_cur m, by rw [h1]; simp [spbTriVertSet]⟩,
             ⟨τAt m, hτAt_mem_cur m, by rw [h1]; simp [spbTriVertSet]⟩⟩
    · exact ⟨⟨τAt m, hτAt_mem_cur m, by rw [h2]; simp [spbTriVertSet]⟩,
             ⟨τAt m, hτAt_mem_cur m, by rw [h2]; simp [spbTriVertSet]⟩⟩
    · exact ⟨⟨τAt m, hτAt_mem_cur m, by rw [h3]; simp [spbTriVertSet]⟩,
             ⟨τAt m, hτAt_mem_cur m, by rw [h3]; simp [spbTriVertSet]⟩⟩
    · exact ⟨⟨τAt m, hτAt_mem_cur m, by rw [h1]; simp [spbTriVertSet]⟩,
             ⟨τAt m, hτAt_mem_cur m, by rw [h1]; simp [spbTriVertSet]⟩⟩
    · exact ⟨⟨τAt m, hτAt_mem_cur m, by rw [h2]; simp [spbTriVertSet]⟩,
             ⟨τAt m, hτAt_mem_cur m, by rw [h2]; simp [spbTriVertSet]⟩⟩
    · exact ⟨⟨τAt m, hτAt_mem_cur m, by rw [h3]; simp [spbTriVertSet]⟩,
             ⟨τAt m, hτAt_mem_cur m, by rw [h3]; simp [spbTriVertSet]⟩⟩

  
  have hCyc_eq_map : cyc_tris = (List.finRange M).map τAt := by
    apply List.ext_getElem
    · simp [hLen_tris, M]
    · intro i hi1 hi2; simp [τAt]

  have hKcur_perm : K_cur.Perm (K_keep ++ cyc_tris) := by
    let p : AnnTri3 → Bool := fun t => @decide (t ∉ cyc_tris) (Classical.propDecidable _)
    have h1 : (K_cur.filter p ++ K_cur.filter (fun t => !p t)).Perm K_cur :=
      List.filter_append_perm p K_cur
    have h2 : (K_cur.filter (fun t => !p t)).Perm cyc_tris := by
      refine (List.perm_ext_iff_of_nodup (hKcur_nd.filter _) hTris_nd).mpr (fun t => ?_)
      simp only [List.mem_filter, p, Bool.not_eq_true', decide_eq_false_iff_not, not_not]
      exact ⟨fun h => h.2, fun h => ⟨(hTris_in_cur t h).1, h⟩⟩
    exact h1.symm.trans (List.Perm.append_left K_keep h2)

  
  
  
  let eUnc : Fin M → R3 × R3 := fun m =>
    if @decide ((eAt m).1 = (eAt (nxt m)).1) (Classical.propDecidable _) then
      ((eAt m).2, (eAt (nxt m)).2)
    else
      ((eAt (nxt m)).1, (eAt m).1)

  let diagAt : Fin M → R3 × R3 := fun m =>
    if @decide ((eAt m).1 = (eAt (nxt m)).1) (Classical.propDecidable _) then
      (bAt m, (eAt (nxt m)).2)
    else
      (aAt (nxt m), (eAt m).1)

  have hTauDir_perm : ∀ m : Fin M,
      (annDirEdges [τAt m]).Perm
        [eUnc m, ((eAt m).1, (eAt m).2), ((eAt (nxt m)).2, (eAt (nxt m)).1)] := by
    intro m
    unfold annDirEdges
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rcases (hStep m).2.2.1 with ⟨heq1, _, hτ⟩ | ⟨hne1, heq2, hτ⟩
    · have hU : eUnc m = ((eAt m).2, (eAt (nxt m)).2) := hIfPos heq1
      rw [hU, ← heq1]
      rcases hτ with hEq | hEq | hEq
      · rw [hEq]
        exact (hPull ((eAt m).2, (eAt (nxt m)).2) [((eAt m).1, (eAt m).2)]
          [((eAt (nxt m)).2, (eAt m).1)])
      · rw [hEq]
        exact List.Perm.cons _ (List.Perm.swap _ _ [])
      · rw [hEq]
        exact (hPull ((eAt m).2, (eAt (nxt m)).2)
          [((eAt (nxt m)).2, (eAt m).1), ((eAt m).1, (eAt m).2)] []).trans
          (List.Perm.cons _ (List.Perm.swap _ _ []))
    · have hU : eUnc m = ((eAt (nxt m)).1, (eAt m).1) := hIfNeg hne1
      rw [hU, ← heq2]
      rcases hτ with hEq | hEq | hEq
      · rw [hEq]
        exact (hPull ((eAt (nxt m)).1, (eAt m).1) [((eAt m).2, (eAt (nxt m)).1)]
          [((eAt m).1, (eAt m).2)]).trans (List.Perm.cons _ (List.Perm.swap _ _ []))
      · rw [hEq]
      · rw [hEq]
        exact (hPull ((eAt (nxt m)).1, (eAt m).1)
          [((eAt m).1, (eAt m).2), ((eAt m).2, (eAt (nxt m)).1)] [])

  let E_survive : List (R3 × R3) := annDirEdges K_keep ++ (List.finRange M).map eUnc
  let upEdges : List (R3 × R3) := (List.finRange M).map (fun m => ((eAt m).1, (eAt m).2))
  let downEdges : List (R3 × R3) := (List.finRange M).map (fun m => ((eAt m).2, (eAt m).1))
  let E_cancel_cur : List (R3 × R3) := upEdges ++ downEdges

  have hDir_cur_perm : (annDirEdges K_cur).Perm (E_survive ++ E_cancel_cur) := by
    have h1 : (annDirEdges K_cur).Perm (annDirEdges K_keep ++ annDirEdges cyc_tris) := by
      unfold annDirEdges
      rw [← List.flatMap_append]
      exact List.Perm.flatMap_right _ hKcur_perm
    have h2 : (annDirEdges cyc_tris).Perm
        ((List.finRange M).map eUnc ++ upEdges ++ downEdges) := by
      rw [hCyc_eq_map]
      unfold annDirEdges
      rw [List.flatMap_map]
      have hStepP : ((List.finRange M).flatMap (fun m =>
          [(τAt m).1, (τAt m).2.1, (τAt m).2.2] |> fun _ =>
          [((τAt m).1, (τAt m).2.1), ((τAt m).2.1, (τAt m).2.2), ((τAt m).2.2, (τAt m).1)])).Perm
          ((List.finRange M).flatMap (fun m =>
            [eUnc m] ++ ([((eAt m).1, (eAt m).2)] ++ [((eAt (nxt m)).2, (eAt (nxt m)).1)]))) :=
        List.Perm.flatMap_left (List.finRange M) (fun m _ => hTauDir_perm m)
      have hSplit1 := hFlatAppPerm (List.finRange M)
        (fun m => [eUnc m])
        (fun m => [((eAt m).1, (eAt m).2)] ++ [((eAt (nxt m)).2, (eAt (nxt m)).1)])
      have hSplit2 := hFlatAppPerm (List.finRange M)
        (fun m => [((eAt m).1, (eAt m).2)])
        (fun m => [((eAt (nxt m)).2, (eAt (nxt m)).1)])
      have hMapEq : ∀ {β : Type} (g : Fin M → β),
          (List.finRange M).flatMap (fun m => [g m]) = (List.finRange M).map g := by
        intro β g; induction (List.finRange M) <;> simp [*]
      rw [hMapEq] at hSplit1
      rw [hMapEq, hMapEq] at hSplit2
      have hReidx : ((List.finRange M).map (fun m => ((eAt (nxt m)).2, (eAt (nxt m)).1))).Perm
          downEdges := by
        dsimp only [downEdges]
        rw [show (fun m => ((eAt (nxt m)).2, (eAt (nxt m)).1)) =
            (fun m => ((eAt m).2, (eAt m).1)) ∘ nxt from rfl, ← List.map_map]
        exact hFinRange_nxt_perm.map (fun m => ((eAt m).2, (eAt m).1))
      have pA := hStepP.trans (hSplit1.trans (List.Perm.append_left _
        (hSplit2.trans (List.Perm.append_left _ hReidx))))
      simpa only [List.append_assoc] using pA
    simpa only [E_survive, E_cancel_cur, List.append_assoc] using
      h1.trans (List.Perm.append_left _ h2)

  have hCur_decomp_nd : (E_survive ++ E_cancel_cur).Nodup :=
    hDir_cur_perm.nodup_iff.mp hDir_cur_nd

  have hEsurvive_nd : E_survive.Nodup := (List.nodup_append.mp hCur_decomp_nd).1

  have hBdry_cur_iff : ∀ e : R3 × R3,
      e ∈ annBdryEdges K_cur ↔ e ∈ E_survive ∧ (e.2, e.1) ∉ E_survive := by
    intro e
    unfold annBdryEdges
    rw [List.mem_filter, @decide_eq_true_iff _ (Classical.propDecidable _)]
    refine hSymCancel hDir_cur_perm hCur_decomp_nd ?_ e
    intro x
    simp only [E_cancel_cur, upEdges, downEdges, List.mem_append, List.mem_map, List.mem_finRange,
      true_and]
    constructor
    · rintro (⟨m, hm⟩ | ⟨m, hm⟩)
      · right; refine ⟨m, ?_⟩; rw [← hm]
      · left; refine ⟨m, ?_⟩; rw [← hm]
    · rintro (⟨m, hm⟩ | ⟨m, hm⟩)
      · right; exact ⟨m, Prod.ext (congrArg Prod.snd hm) (congrArg Prod.fst hm)⟩
      · left; exact ⟨m, Prod.ext (congrArg Prod.snd hm) (congrArg Prod.fst hm)⟩

  have hEsurvive_verts : ∀ e ∈ E_survive,
      e.1 ∈ annSurfVerts K_cur ∧ e.2 ∈ annSurfVerts K_cur := by
    intro e he
    have he_cur : e ∈ annDirEdges K_cur :=
      hDir_cur_perm.mem_iff.mpr (List.mem_append_left _ he)
    rcases List.mem_flatMap.mp he_cur with ⟨t, ht, het⟩
    rw [hMem3] at het
    rw [hMem_verts_iff, hMem_verts_iff]
    rcases het with rfl | rfl | rfl <;>
      exact ⟨⟨t, ht, by simp [spbTriVertSet]⟩, ⟨t, ht, by simp [spbTriVertSet]⟩⟩

  
  have hPcsDir_perm : ∀ m : Fin M,
      (annDirEdges (pcsOf m)).Perm
        ([eUnc m, (aAt m, aAt (nxt m)), (bAt (nxt m), bAt m)] ++
         [((eAt m).1, aAt m), (aAt (nxt m), (eAt (nxt m)).1),
          (bAt m, (eAt m).2), ((eAt (nxt m)).2, bAt (nxt m)),
          diagAt m, ((diagAt m).2, (diagAt m).1)]) := by
    intro m
    dsimp only [pcsOf, spbExPieceAt]
    rw [← haAt_eq m, ← haAt_eq (nxt m), ← hbAt_eq m, ← hbAt_eq (nxt m)]
    rcases (hStep m).2.2.1 with ⟨heq1, _, _⟩ | ⟨hne1, heq2, _⟩
    · have hU : eUnc m = ((eAt m).2, (eAt (nxt m)).2) := hIfPos heq1
      have hD : diagAt m = (bAt m, (eAt (nxt m)).2) := hIfPos heq1
      rw [hIfPos heq1, hU, hD]
      dsimp only [annDirEdges, List.flatMap_cons, List.flatMap_nil, List.append_cons,
        List.nil_append, List.append_nil]
      rw [← heq1]
      refine (hPull ((eAt m).2, (eAt (nxt m)).2)
        [((eAt m).1, aAt m), (aAt m, aAt (nxt m)), (aAt (nxt m), (eAt m).1), (bAt m, (eAt m).2)]
        [((eAt (nxt m)).2, bAt m), (bAt m, (eAt (nxt m)).2),
         ((eAt (nxt m)).2, bAt (nxt m)), (bAt (nxt m), bAt m)]).trans (List.Perm.cons _ ?_)
      refine (hPull (aAt m, aAt (nxt m))
        [((eAt m).1, aAt m)]
        [(aAt (nxt m), (eAt m).1), (bAt m, (eAt m).2), ((eAt (nxt m)).2, bAt m),
         (bAt m, (eAt (nxt m)).2), ((eAt (nxt m)).2, bAt (nxt m)),
         (bAt (nxt m), bAt m)]).trans (List.Perm.cons _ ?_)
      refine (hPull (bAt (nxt m), bAt m)
        [((eAt m).1, aAt m), (aAt (nxt m), (eAt m).1), (bAt m, (eAt m).2),
         ((eAt (nxt m)).2, bAt m), (bAt m, (eAt (nxt m)).2), ((eAt (nxt m)).2, bAt (nxt m))]
        []).trans (List.Perm.cons _ ?_)
      refine List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ ?_))
      refine (hPull ((eAt (nxt m)).2, bAt (nxt m))
        [((eAt (nxt m)).2, bAt m), (bAt m, (eAt (nxt m)).2)] []).trans (List.Perm.cons _ ?_)
      exact List.Perm.swap _ _ []
    · have hU : eUnc m = ((eAt (nxt m)).1, (eAt m).1) := hIfNeg hne1
      have hD : diagAt m = (aAt (nxt m), (eAt m).1) := hIfNeg hne1
      rw [hIfNeg hne1, hU, hD, ← heq2]
      dsimp only [annDirEdges, List.flatMap_cons, List.flatMap_nil, List.append_cons,
        List.nil_append, List.append_nil]
      refine (hPull ((eAt (nxt m)).1, (eAt m).1)
        [((eAt m).2, bAt (nxt m)), (bAt (nxt m), bAt m), (bAt m, (eAt m).2),
         (aAt (nxt m), (eAt (nxt m)).1)]
        [((eAt m).1, aAt (nxt m)), (aAt (nxt m), (eAt m).1),
         ((eAt m).1, aAt m), (aAt m, aAt (nxt m))]).trans (List.Perm.cons _ ?_)
      refine (hPull (aAt m, aAt (nxt m))
        [((eAt m).2, bAt (nxt m)), (bAt (nxt m), bAt m), (bAt m, (eAt m).2),
         (aAt (nxt m), (eAt (nxt m)).1), ((eAt m).1, aAt (nxt m)),
         (aAt (nxt m), (eAt m).1), ((eAt m).1, aAt m)]
        []).trans (List.Perm.cons _ ?_)
      refine (hPull (bAt (nxt m), bAt m)
        [((eAt m).2, bAt (nxt m))]
        [(bAt m, (eAt m).2), (aAt (nxt m), (eAt (nxt m)).1), ((eAt m).1, aAt (nxt m)),
         (aAt (nxt m), (eAt m).1), ((eAt m).1, aAt m)]).trans (List.Perm.cons _ ?_)
      refine (hPull ((eAt m).1, aAt m)
        [((eAt m).2, bAt (nxt m)), (bAt m, (eAt m).2), (aAt (nxt m), (eAt (nxt m)).1),
         ((eAt m).1, aAt (nxt m)), (aAt (nxt m), (eAt m).1)]
        []).trans (List.Perm.cons _ ?_)
      refine (hPull (aAt (nxt m), (eAt (nxt m)).1)
        [((eAt m).2, bAt (nxt m)), (bAt m, (eAt m).2)]
        [((eAt m).1, aAt (nxt m)), (aAt (nxt m), (eAt m).1)]).trans (List.Perm.cons _ ?_)
      refine (hPull (bAt m, (eAt m).2)
        [((eAt m).2, bAt (nxt m))]
        [((eAt m).1, aAt (nxt m)), (aAt (nxt m), (eAt m).1)]).trans (List.Perm.cons _ ?_)
      exact List.Perm.cons _ (List.Perm.swap _ _ [])

  let revBEdges : List (R3 × R3) := (List.finRange M).map (fun m => (bAt (nxt m), bAt m))
  let L_va : List (R3 × R3) := (List.finRange M).map (fun m => ((eAt m).1, aAt m))
  let L_av : List (R3 × R3) := (List.finRange M).map (fun m => (aAt m, (eAt m).1))
  let L_bv : List (R3 × R3) := (List.finRange M).map (fun m => (bAt m, (eAt m).2))
  let L_vb : List (R3 × R3) := (List.finRange M).map (fun m => ((eAt m).2, bAt m))
  let L_diag : List (R3 × R3) := (List.finRange M).map diagAt
  let L_diag_sw : List (R3 × R3) := (List.finRange M).map (fun m => ((diagAt m).2, (diagAt m).1))
  let E_survive_rem : List (R3 × R3) := E_survive ++ cycleDirEdges a_list ++ revBEdges
  let E_cancel_rem : List (R3 × R3) := L_va ++ L_av ++ L_bv ++ L_vb ++ L_diag ++ L_diag_sw

  have hCycA_eq : cycleDirEdges a_list = (List.finRange M).map (fun m => (aAt m, aAt (nxt m))) := by
    apply List.ext_getElem
    · simp [cycleDirEdges, a_list, M]
    · intro i hi1 hi2
      have hlen : a_list.length = M := by simp [a_list, M]
      have hmod : (i + 1) % a_list.length = (i + 1) % M := by rw [hlen]
      simp [cycleDirEdges, aAt, nxt, hmod]

  have hDir_rem_perm : (annDirEdges K_rem).Perm (E_survive_rem ++ E_cancel_rem) := by
    have hMapEq : ∀ (g : Fin M → R3 × R3),
        (List.finRange M).flatMap (fun m => [g m]) = (List.finRange M).map g := by
      intro g; induction (List.finRange M) <;> simp [*]
    have hKnew_dir : annDirEdges K_new = (List.finRange M).flatMap (fun m => annDirEdges (pcsOf m)) := by
      dsimp only [K_new, annDirEdges]
      exact hFlatFlat _ _ _
    have h1 : (annDirEdges K_rem).Perm
        (annDirEdges K_keep ++
          (List.finRange M).flatMap (fun m =>
            [eUnc m] ++ ([(aAt m, aAt (nxt m))] ++ ([(bAt (nxt m), bAt m)] ++
              ([((eAt m).1, aAt m)] ++ ([(aAt (nxt m), (eAt (nxt m)).1)] ++
                ([(bAt m, (eAt m).2)] ++ ([((eAt (nxt m)).2, bAt (nxt m))] ++
                  ([diagAt m] ++ [((diagAt m).2, (diagAt m).1)]))))))))) := by
      rw [hKrem_def]
      unfold annDirEdges
      rw [List.flatMap_append]
      change (annDirEdges K_keep ++ annDirEdges K_new).Perm _
      rw [hKnew_dir]
      exact List.Perm.append_left _ (List.Perm.flatMap_left _ (fun m _ => hPcsDir_perm m))
    have s1 := hFlatAppPerm (List.finRange M) (fun m => [eUnc m])
      (fun m => [(aAt m, aAt (nxt m))] ++ ([(bAt (nxt m), bAt m)] ++
        ([((eAt m).1, aAt m)] ++ ([(aAt (nxt m), (eAt (nxt m)).1)] ++
          ([(bAt m, (eAt m).2)] ++ ([((eAt (nxt m)).2, bAt (nxt m))] ++
            ([diagAt m] ++ [((diagAt m).2, (diagAt m).1)])))))))
    have s2 := hFlatAppPerm (List.finRange M) (fun m => [(aAt m, aAt (nxt m))])
      (fun m => [(bAt (nxt m), bAt m)] ++
        ([((eAt m).1, aAt m)] ++ ([(aAt (nxt m), (eAt (nxt m)).1)] ++
          ([(bAt m, (eAt m).2)] ++ ([((eAt (nxt m)).2, bAt (nxt m))] ++
            ([diagAt m] ++ [((diagAt m).2, (diagAt m).1)]))))))
    have s3 := hFlatAppPerm (List.finRange M) (fun m => [(bAt (nxt m), bAt m)])
      (fun m => [((eAt m).1, aAt m)] ++ ([(aAt (nxt m), (eAt (nxt m)).1)] ++
        ([(bAt m, (eAt m).2)] ++ ([((eAt (nxt m)).2, bAt (nxt m))] ++
          ([diagAt m] ++ [((diagAt m).2, (diagAt m).1)])))))
    have s4 := hFlatAppPerm (List.finRange M) (fun m => [((eAt m).1, aAt m)])
      (fun m => [(aAt (nxt m), (eAt (nxt m)).1)] ++
        ([(bAt m, (eAt m).2)] ++ ([((eAt (nxt m)).2, bAt (nxt m))] ++
          ([diagAt m] ++ [((diagAt m).2, (diagAt m).1)]))))
    have s5 := hFlatAppPerm (List.finRange M) (fun m => [(aAt (nxt m), (eAt (nxt m)).1)])
      (fun m => [(bAt m, (eAt m).2)] ++ ([((eAt (nxt m)).2, bAt (nxt m))] ++
        ([diagAt m] ++ [((diagAt m).2, (diagAt m).1)])))
    have s6 := hFlatAppPerm (List.finRange M) (fun m => [(bAt m, (eAt m).2)])
      (fun m => [((eAt (nxt m)).2, bAt (nxt m))] ++
        ([diagAt m] ++ [((diagAt m).2, (diagAt m).1)]))
    have s7 := hFlatAppPerm (List.finRange M) (fun m => [((eAt (nxt m)).2, bAt (nxt m))])
      (fun m => [diagAt m] ++ [((diagAt m).2, (diagAt m).1)])
    have s8 := hFlatAppPerm (List.finRange M) (fun m => [diagAt m])
      (fun m => [((diagAt m).2, (diagAt m).1)])
    simp only [hMapEq] at s1 s2 s3 s4 s5 s6 s7 s8
    have hRe_av : ((List.finRange M).map (fun m => (aAt (nxt m), (eAt (nxt m)).1))).Perm L_av := by
      dsimp only [L_av]
      rw [show (fun m => (aAt (nxt m), (eAt (nxt m)).1)) =
          (fun m => (aAt m, (eAt m).1)) ∘ nxt from rfl, ← List.map_map]
      exact hFinRange_nxt_perm.map _
    have hRe_vb : ((List.finRange M).map (fun m => ((eAt (nxt m)).2, bAt (nxt m)))).Perm L_vb := by
      dsimp only [L_vb]
      rw [show (fun m => ((eAt (nxt m)).2, bAt (nxt m))) =
          (fun m => ((eAt m).2, bAt m)) ∘ nxt from rfl, ← List.map_map]
      exact hFinRange_nxt_perm.map _
    have hAll9 : ((List.finRange M).flatMap (fun m =>
        [eUnc m] ++ ([(aAt m, aAt (nxt m))] ++ ([(bAt (nxt m), bAt m)] ++
          ([((eAt m).1, aAt m)] ++ ([(aAt (nxt m), (eAt (nxt m)).1)] ++
            ([(bAt m, (eAt m).2)] ++ ([((eAt (nxt m)).2, bAt (nxt m))] ++
              ([diagAt m] ++ [((diagAt m).2, (diagAt m).1)]))))))))).Perm
        ((List.finRange M).map eUnc ++
          (cycleDirEdges a_list ++ (revBEdges ++
            (L_va ++ (L_av ++ (L_bv ++ (L_vb ++ (L_diag ++ L_diag_sw)))))))) := by
      rw [hCycA_eq]
      exact s1.trans (List.Perm.append_left _
        (s2.trans (List.Perm.append_left _
          (s3.trans (List.Perm.append_left _
            (s4.trans (List.Perm.append_left _
              (s5.trans (List.Perm.append hRe_av
                (s6.trans (List.Perm.append_left _
                   (s7.trans (List.Perm.append hRe_vb s8)))))))))))))
    refine h1.trans ((List.Perm.append_left (annDirEdges K_keep) hAll9).trans ?_)
    simp only [E_survive_rem, E_survive, E_cancel_rem, List.append_assoc]
    exact List.Perm.refl _

  
  have hCycA_nd : (cycleDirEdges a_list).Nodup := by
    rw [hCycA_eq]
    exact (List.nodup_finRange M).map (fun m₁ m₂ h => hInj_aAt (congrArg Prod.fst h))

  have hRevB_nd : revBEdges.Nodup :=
    (List.nodup_finRange M).map (fun m₁ m₂ h => hInj_bAt (congrArg Prod.snd h))

  have hLav_nd : L_av.Nodup :=
    (List.nodup_finRange M).map (fun m₁ m₂ h => hInj_aAt (congrArg Prod.fst h))

  have hLva_nd : L_va.Nodup :=
    (List.nodup_finRange M).map (fun m₁ m₂ h => hInj_aAt (congrArg Prod.snd h))

  have hLbv_nd : L_bv.Nodup :=
    (List.nodup_finRange M).map (fun m₁ m₂ h => hInj_bAt (congrArg Prod.fst h))

  have hLvb_nd : L_vb.Nodup :=
    (List.nodup_finRange M).map (fun m₁ m₂ h => hInj_bAt (congrArg Prod.snd h))

  have hDiag_inj : Function.Injective diagAt := by
    intro m₁ m₂ hEq
    dsimp only [diagAt] at hEq
    split_ifs at hEq with h1 h2 h2
    · exact hInj_bAt (congrArg Prod.fst hEq)
    · exfalso
      have hba : bAt m₁ = aAt (nxt m₂) := congrArg Prod.fst hEq
      exact hDisj_A_B _ (haAt_mem (nxt m₂)) (hba ▸ hbAt_mem m₁)
    · exfalso
      have hab : aAt (nxt m₁) = bAt m₂ := congrArg Prod.fst hEq
      exact hDisj_A_B _ (haAt_mem (nxt m₁)) (hab ▸ hbAt_mem m₂)
    · exact hInj_nxt (hInj_aAt (congrArg Prod.fst hEq))

  have hLdiag_nd : L_diag.Nodup := (List.nodup_finRange M).map hDiag_inj

  have hLdiag_sw_nd : L_diag_sw.Nodup := by
    refine (List.nodup_finRange M).map (fun m₁ m₂ hEq => hDiag_inj ?_)
    exact Prod.ext (congrArg Prod.snd hEq) (congrArg Prod.fst hEq)

  
  let blkOf : R3 → ℕ := fun x =>
    if @decide (x ∈ a_list) (Classical.propDecidable _) then 1
    else if @decide (x ∈ b_list) (Classical.propDecidable _) then 2
    else 0

  have hBlk_V : ∀ x ∈ annSurfVerts K_cur, blkOf x = 0 := by
    intro x hx
    have hna : x ∉ a_list := fun ha => hDisj_A_V x ha hx
    have hnb : x ∉ b_list := fun hb => hDisj_B_V x hb hx
    simp [blkOf, hna, hnb]
  have hBlk_A : ∀ x ∈ a_list, blkOf x = 1 := by
    intro x hx; simp [blkOf, hx]
  have hBlk_B : ∀ x ∈ b_list, blkOf x = 2 := by
    intro x hx
    have hna : x ∉ a_list := fun ha => hDisj_A_B x ha hx
    simp [blkOf, hna, hx]

  let eBlk : R3 × R3 → ℕ × ℕ := fun e => (blkOf e.1, blkOf e.2)

  have hEBlk_surv : ∀ e ∈ E_survive, eBlk e = (0, 0) := fun e he =>
    Prod.ext (hBlk_V _ (hEsurvive_verts e he).1) (hBlk_V _ (hEsurvive_verts e he).2)
  have hEBlk_cycA : ∀ e ∈ cycleDirEdges a_list, eBlk e = (1, 1) := by
    rw [hCycA_eq]; intro e he; rcases List.mem_map.mp he with ⟨m, _, rfl⟩
    exact Prod.ext (hBlk_A _ (haAt_mem m)) (hBlk_A _ (haAt_mem (nxt m)))
  have hEBlk_revB : ∀ e ∈ revBEdges, eBlk e = (2, 2) := by
    intro e he; rcases List.mem_map.mp he with ⟨m, _, rfl⟩
    exact Prod.ext (hBlk_B _ (hbAt_mem (nxt m))) (hBlk_B _ (hbAt_mem m))
  have hEBlk_va : ∀ e ∈ L_va, eBlk e = (0, 1) := by
    intro e he; rcases List.mem_map.mp he with ⟨m, _, rfl⟩
    exact Prod.ext (hBlk_V _ (heAt_in_Vcur m).1) (hBlk_A _ (haAt_mem m))
  have hEBlk_av : ∀ e ∈ L_av, eBlk e = (1, 0) := by
    intro e he; rcases List.mem_map.mp he with ⟨m, _, rfl⟩
    exact Prod.ext (hBlk_A _ (haAt_mem m)) (hBlk_V _ (heAt_in_Vcur m).1)
  have hEBlk_bv : ∀ e ∈ L_bv, eBlk e = (2, 0) := by
    intro e he; rcases List.mem_map.mp he with ⟨m, _, rfl⟩
    exact Prod.ext (hBlk_B _ (hbAt_mem m)) (hBlk_V _ (heAt_in_Vcur m).2)
  have hEBlk_vb : ∀ e ∈ L_vb, eBlk e = (0, 2) := by
    intro e he; rcases List.mem_map.mp he with ⟨m, _, rfl⟩
    exact Prod.ext (hBlk_V _ (heAt_in_Vcur m).2) (hBlk_B _ (hbAt_mem m))
  have hEBlk_diag : ∀ e ∈ L_diag, eBlk e = (2, 0) ∨ eBlk e = (1, 0) := by
    intro e he; rcases List.mem_map.mp he with ⟨m, _, rfl⟩
    dsimp only [diagAt]
    split_ifs with hdec
    · exact Or.inl (Prod.ext (hBlk_B _ (hbAt_mem m)) (hBlk_V _ (heAt_in_Vcur (nxt m)).2))
    · exact Or.inr (Prod.ext (hBlk_A _ (haAt_mem (nxt m))) (hBlk_V _ (heAt_in_Vcur m).1))
  have hEBlk_diag_sw : ∀ e ∈ L_diag_sw, eBlk e = (0, 2) ∨ eBlk e = (0, 1) := by
    intro e he; rcases List.mem_map.mp he with ⟨m, _, rfl⟩
    dsimp only [diagAt]
    split_ifs with hdec
    · exact Or.inl (Prod.ext (hBlk_V _ (heAt_in_Vcur (nxt m)).2) (hBlk_B _ (hbAt_mem m)))
    · exact Or.inr (Prod.ext (hBlk_V _ (heAt_in_Vcur m).1) (hBlk_A _ (haAt_mem (nxt m))))

  have hDisj_diag_av : ∀ x ∈ L_av, ∀ y ∈ L_diag, x ≠ y := by
    intro x hx y hy hEq
    rcases List.mem_map.mp hx with ⟨m₁, _, rfl⟩
    rcases List.mem_map.mp hy with ⟨m₂, _, rfl⟩
    dsimp only [diagAt] at hEq
    split_ifs at hEq with hdec
    · have := congrArg eBlk hEq
      have h1 : eBlk (aAt m₁, (eAt m₁).1) = (1, 0) :=
        Prod.ext (hBlk_A _ (haAt_mem m₁)) (hBlk_V _ (heAt_in_Vcur m₁).1)
      have h2 : eBlk (bAt m₂, (eAt (nxt m₂)).2) = (2, 0) :=
        Prod.ext (hBlk_B _ (hbAt_mem m₂)) (hBlk_V _ (heAt_in_Vcur (nxt m₂)).2)
      rw [h1, h2] at this; simp at this
    · have hm : m₁ = nxt m₂ := hInj_aAt (congrArg Prod.fst hEq)
      have he : (eAt m₁).1 = (eAt m₂).1 := congrArg Prod.snd hEq
      rw [hm] at he
      exact hdec (hDecTrue he.symm)

  have hDisj_diag_bv : ∀ x ∈ L_bv, ∀ y ∈ L_diag, x ≠ y := by
    intro x hx y hy hEq
    rcases List.mem_map.mp hx with ⟨m₁, _, rfl⟩
    rcases List.mem_map.mp hy with ⟨m₂, _, rfl⟩
    dsimp only [diagAt] at hEq
    split_ifs at hEq with hdec
    · have hm : m₁ = m₂ := hInj_bAt (congrArg Prod.fst hEq)
      subst hm
      have he1 : (eAt m₁).1 = (eAt (nxt m₁)).1 :=
        (@decide_eq_true_iff _ (Classical.propDecidable _)).mp hdec
      rcases (hStep m₁).2.2.1 with ⟨_, hne2, _⟩ | ⟨hne1, _, _⟩
      · exact hne2 (Prod.ext_iff.mp hEq).2
      · exact hne1 he1
    · have := congrArg eBlk hEq
      have h1 : eBlk (bAt m₁, (eAt m₁).2) = (2, 0) :=
        Prod.ext (hBlk_B _ (hbAt_mem m₁)) (hBlk_V _ (heAt_in_Vcur m₁).2)
      have h2 : eBlk (aAt (nxt m₂), (eAt m₂).1) = (1, 0) :=
        Prod.ext (hBlk_A _ (haAt_mem (nxt m₂))) (hBlk_V _ (heAt_in_Vcur m₂).1)
      rw [h1, h2] at this; simp at this

  have hDisj_diag_va : ∀ x ∈ L_va, ∀ y ∈ L_diag_sw, x ≠ y := by
    intro x hx y hy hEq
    rcases List.mem_map.mp hx with ⟨m₁, _, rfl⟩
    rcases List.mem_map.mp hy with ⟨m₂, _, rfl⟩
    have hsw : (aAt m₁, (eAt m₁).1) = diagAt m₂ :=
      Prod.ext (congrArg Prod.snd hEq) (congrArg Prod.fst hEq)
    exact hDisj_diag_av _ (List.mem_map_of_mem (List.mem_finRange m₁))
      _ (List.mem_map_of_mem (List.mem_finRange m₂)) hsw

  have hDisj_diag_vb : ∀ x ∈ L_vb, ∀ y ∈ L_diag_sw, x ≠ y := by
    intro x hx y hy hEq
    rcases List.mem_map.mp hx with ⟨m₁, _, rfl⟩
    rcases List.mem_map.mp hy with ⟨m₂, _, rfl⟩
    have hsw : (bAt m₁, (eAt m₁).2) = diagAt m₂ :=
      Prod.ext (congrArg Prod.snd hEq) (congrArg Prod.fst hEq)
    exact hDisj_diag_bv _ (List.mem_map_of_mem (List.mem_finRange m₁))
      _ (List.mem_map_of_mem (List.mem_finRange m₂)) hsw

  have hEsurvive_rem_nd : E_survive_rem.Nodup := by
    have h12 : (E_survive ++ cycleDirEdges a_list).Nodup := by
      refine List.nodup_append.mpr ⟨hEsurvive_nd, hCycA_nd, fun x hx y hy hxy => ?_⟩
      have := congrArg eBlk hxy; rw [hEBlk_surv x hx, hEBlk_cycA y hy] at this; simp at this
    refine List.nodup_append.mpr ⟨h12, hRevB_nd, fun x hx y hy hxy => ?_⟩
    have := congrArg eBlk hxy; rw [hEBlk_revB y hy] at this
    rcases List.mem_append.mp hx with hx1 | hx2
    · rw [hEBlk_surv x hx1] at this; simp at this
    · rw [hEBlk_cycA x hx2] at this; simp at this

  have hEcancel_rem_nd : E_cancel_rem.Nodup := by
    have h1 : (L_va ++ L_av).Nodup := by
      refine List.nodup_append.mpr ⟨hLva_nd, hLav_nd, fun x hx y hy hxy => ?_⟩
      have := congrArg eBlk hxy; rw [hEBlk_va x hx, hEBlk_av y hy] at this; simp at this
    have h2 : (L_va ++ L_av ++ L_bv).Nodup := by
      refine List.nodup_append.mpr ⟨h1, hLbv_nd, fun x hx y hy hxy => ?_⟩
      have := congrArg eBlk hxy; rw [hEBlk_bv y hy] at this
      rcases List.mem_append.mp hx with hx1 | hx2
      · rw [hEBlk_va x hx1] at this; simp at this
      · rw [hEBlk_av x hx2] at this; simp at this
    have h3 : (L_va ++ L_av ++ L_bv ++ L_vb).Nodup := by
      refine List.nodup_append.mpr ⟨h2, hLvb_nd, fun x hx y hy hxy => ?_⟩
      have := congrArg eBlk hxy; rw [hEBlk_vb y hy] at this
      simp only [List.mem_append] at hx
      rcases hx with (hx1 | hx2) | hx3
      · rw [hEBlk_va x hx1] at this; simp at this
      · rw [hEBlk_av x hx2] at this; simp at this
      · rw [hEBlk_bv x hx3] at this; simp at this
    have h4 : (L_va ++ L_av ++ L_bv ++ L_vb ++ L_diag).Nodup := by
      refine List.nodup_append.mpr ⟨h3, hLdiag_nd, fun x hx y hy hxy => ?_⟩
      simp only [List.mem_append] at hx
      rcases hx with ((hx1 | hx2) | hx3) | hx4
      · have := congrArg eBlk hxy; rw [hEBlk_va x hx1] at this
        rcases hEBlk_diag y hy with h | h <;> (rw [h] at this; simp at this)
      · exact hDisj_diag_av x hx2 y hy hxy
      · exact hDisj_diag_bv x hx3 y hy hxy
      · have := congrArg eBlk hxy; rw [hEBlk_vb x hx4] at this
        rcases hEBlk_diag y hy with h | h <;> (rw [h] at this; simp at this)
    refine List.nodup_append.mpr ⟨h4, hLdiag_sw_nd, fun x hx y hy hxy => ?_⟩
    simp only [List.mem_append] at hx
    rcases hx with (((hx1 | hx2) | hx3) | hx4) | hx5
    · exact hDisj_diag_va x hx1 y hy hxy
    · have := congrArg eBlk hxy; rw [hEBlk_av x hx2] at this
      rcases hEBlk_diag_sw y hy with h | h <;> (rw [h] at this; simp at this)
    · have := congrArg eBlk hxy; rw [hEBlk_bv x hx3] at this
      rcases hEBlk_diag_sw y hy with h | h <;> (rw [h] at this; simp at this)
    · exact hDisj_diag_vb x hx4 y hy hxy
    · have := congrArg eBlk hxy
      rcases hEBlk_diag x hx5 with h1 | h1 <;> rcases hEBlk_diag_sw y hy with h2 | h2 <;>
        (rw [h1, h2] at this; simp at this)

  have hRem_decomp_nd : (E_survive_rem ++ E_cancel_rem).Nodup := by
    refine List.nodup_append.mpr ⟨hEsurvive_rem_nd, hEcancel_rem_nd, fun x hx y hy hxy => ?_⟩
    have hbx : eBlk x = (0, 0) ∨ eBlk x = (1, 1) ∨ eBlk x = (2, 2) := by
      simp only [E_survive_rem, List.mem_append] at hx
      rcases hx with (hx1 | hx2) | hx3
      · exact Or.inl (hEBlk_surv x hx1)
      · exact Or.inr (Or.inl (hEBlk_cycA x hx2))
      · exact Or.inr (Or.inr (hEBlk_revB x hx3))
    have hby : eBlk y = (0, 1) ∨ eBlk y = (1, 0) ∨ eBlk y = (2, 0) ∨ eBlk y = (0, 2) := by
      simp only [E_cancel_rem, List.mem_append] at hy
      rcases hy with ((((hy1 | hy2) | hy3) | hy4) | hy5) | hy6
      · exact Or.inl (hEBlk_va y hy1)
      · exact Or.inr (Or.inl (hEBlk_av y hy2))
      · exact Or.inr (Or.inr (Or.inl (hEBlk_bv y hy3)))
      · exact Or.inr (Or.inr (Or.inr (hEBlk_vb y hy4)))
      · rcases hEBlk_diag y hy5 with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inl h)
      · rcases hEBlk_diag_sw y hy6 with h | h
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inl h
    have := congrArg eBlk hxy
    rcases hbx with hx' | hx' | hx' <;> rcases hby with hy' | hy' | hy' | hy' <;>
      (rw [hx', hy'] at this; simp at this)

  
  have hDir_rem_nd : (annDirEdges K_rem).Nodup :=
    hDir_rem_perm.nodup_iff.mpr hRem_decomp_nd

  
  have hKrem_nd : K_rem.Nodup := by
    have hFromDir : ∀ L : List AnnTri3, (annDirEdges L).Nodup → L.Nodup := by
      intro L hnd
      induction L with
      | nil => exact List.nodup_nil
      | cons t ts ih =>
        unfold annDirEdges at hnd
        rw [List.flatMap_cons, List.nodup_append] at hnd
        refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih hnd.2.1⟩
        exact hnd.2.2 (t.1, t.2.1) (by simp) (t.1, t.2.1)
          (List.mem_flatMap.mpr ⟨t, hmem, by simp⟩) rfl
    exact hFromDir K_rem hDir_rem_nd

  
  have hRevCycB_iff : ∀ e : R3 × R3, e ∈ cycleDirEdges b_list.reverse ↔ e ∈ revBEdges := by
    intro e
    have hb_len : b_list.length = M := by simp [b_list, M]
    have hrev_len : b_list.reverse.length = M := by rw [List.length_reverse, hb_len]
    unfold cycleDirEdges
    simp only [revBEdges, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨k, rfl⟩
      let kv : ℕ := k.val
      have hk_M : kv < M := hrev_len ▸ k.isLt
      let m_raw : Fin M := ⟨M - 1 - kv, by omega⟩
      let m : Fin M := prv m_raw
      refine ⟨m, ?_⟩
      have hnxt_m : nxt m = m_raw := hNxt_prv m_raw
      have hfst : b_list.reverse[k.val]'k.isLt = bAt (nxt m) := by
        rw [hnxt_m, List.getElem_reverse]
        dsimp only [bAt, m_raw, kv]
        congr 1; omega
      have hsnd : b_list.reverse[(k.val + 1) % b_list.reverse.length]'(Nat.mod_lt _
          (Nat.zero_lt_of_lt k.isLt)) = bAt m := by
        have hmod_eq : (k.val + 1) % b_list.reverse.length = (kv + 1) % M :=
          congrArg ((kv + 1) % ·) hrev_len
        rw [List.getElem_reverse]
        dsimp only [bAt, m, prv, m_raw]
        congr 1
        rw [hmod_eq, hb_len]
        by_cases hk1 : kv + 1 < M
        · rw [Nat.mod_eq_of_lt hk1]
          have h1 : M - 1 - kv + M - 1 = (M - 1 - (kv + 1)) + M := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · have heq : kv + 1 = M := by omega
          have hL : M - 1 - (kv + 1) % M = M - 1 := by
            rw [heq, Nat.mod_self]; omega
          have hR : (M - 1 - kv + M - 1) % M = M - 1 := by
            rw [show M - 1 - kv + M - 1 = M - 1 by omega]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hL, hR]
      exact (Prod.ext hfst hsnd).symm
    · rintro ⟨m, rfl⟩
      let nm := nxt m
      have hprv_nm : prv nm = m := hPrv_nxt m
      let kval : ℕ := M - 1 - nm.val
      have hk_lt : kval < b_list.reverse.length := by rw [hrev_len]; have := nm.isLt; omega
      refine ⟨⟨kval, hk_lt⟩, ?_⟩
      have hfst : b_list.reverse[kval]'hk_lt = bAt nm := by
        rw [List.getElem_reverse]
        dsimp only [bAt, kval]
        congr 1; have := nm.isLt; omega
      have hsnd : b_list.reverse[(kval + 1) % b_list.reverse.length]'(Nat.mod_lt _
          (Nat.zero_lt_of_lt hk_lt)) = bAt m := by
        have hmod_eq : (kval + 1) % b_list.reverse.length = (kval + 1) % M :=
          congrArg ((kval + 1) % ·) hrev_len
        rw [← hprv_nm, List.getElem_reverse]
        dsimp only [bAt, prv, kval]
        congr 1
        rw [hmod_eq, hb_len]
        by_cases hnm0 : nm.val = 0
        · have hL : M - 1 - (M - 1 - nm.val + 1) % M = M - 1 := by
            rw [show M - 1 - nm.val + 1 = M by omega, Nat.mod_self]; omega
          have hR : (nm.val + M - 1) % M = M - 1 := by
            rw [show nm.val + M - 1 = M - 1 by omega]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hL, hR]
        · have hlt : M - 1 - nm.val + 1 < M := by have := nm.isLt; omega
          have hp : nm.val + M - 1 = (nm.val - 1) + M := by omega
          rw [Nat.mod_eq_of_lt hlt, hp, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : nm.val - 1 < M)]
          have := nm.isLt; omega
      dsimp only
      exact Prod.ext hfst hsnd

  have hRevCycB_perm : (cycleDirEdges b_list.reverse).Perm revBEdges := by
    have hCycBrev_nd : (cycleDirEdges b_list.reverse).Nodup := by
      have hrev_nd : b_list.reverse.Nodup := List.nodup_reverse.mpr hb_nd
      have hInj := List.nodup_iff_injective_getElem.mp hrev_nd
      unfold cycleDirEdges
      exact (List.nodup_finRange _).map (fun i₁ i₂ h => hInj (congrArg Prod.fst h))
    exact (List.perm_ext_iff_of_nodup hCycBrev_nd hRevB_nd).mpr hRevCycB_iff

  
  have hChord_a : ∀ e ∈ annDirEdges K_rem,
      e.1 ∈ a_list → e.2 ∈ a_list → e ∈ cycleDirEdges a_list := by
    intro e he he1 he2
    have hbe : eBlk e = (1, 1) := Prod.ext (hBlk_A _ he1) (hBlk_A _ he2)
    rcases List.mem_append.mp (hDir_rem_perm.mem_iff.mp he) with hS | hC
    · simp only [E_survive_rem, List.mem_append] at hS
      rcases hS with (h1 | h2) | h3
      · exfalso; have := hEBlk_surv e h1; rw [hbe] at this; simp at this
      · exact h2
      · exfalso; have := hEBlk_revB e h3; rw [hbe] at this; simp at this
    · exfalso
      simp only [E_cancel_rem, List.mem_append] at hC
      rcases hC with ((((h1 | h2) | h3) | h4) | h5) | h6
      · have := hEBlk_va e h1; rw [hbe] at this; simp at this
      · have := hEBlk_av e h2; rw [hbe] at this; simp at this
      · have := hEBlk_bv e h3; rw [hbe] at this; simp at this
      · have := hEBlk_vb e h4; rw [hbe] at this; simp at this
      · rcases hEBlk_diag e h5 with h | h <;> (rw [hbe] at h; simp at h)
      · rcases hEBlk_diag_sw e h6 with h | h <;> (rw [hbe] at h; simp at h)

  have hChord_brev : ∀ e ∈ annDirEdges K_rem,
      e.1 ∈ b_list.reverse → e.2 ∈ b_list.reverse → e ∈ cycleDirEdges b_list.reverse := by
    intro e he he1 he2
    rw [hRevCycB_iff]
    have hbe : eBlk e = (2, 2) :=
      Prod.ext (hBlk_B _ (List.mem_reverse.mp he1)) (hBlk_B _ (List.mem_reverse.mp he2))
    rcases List.mem_append.mp (hDir_rem_perm.mem_iff.mp he) with hS | hC
    · simp only [E_survive_rem, List.mem_append] at hS
      rcases hS with (h1 | h2) | h3
      · exfalso; have := hEBlk_surv e h1; rw [hbe] at this; simp at this
      · exfalso; have := hEBlk_cycA e h2; rw [hbe] at this; simp at this
      · exact h3
    · exfalso
      simp only [E_cancel_rem, List.mem_append] at hC
      rcases hC with ((((h1 | h2) | h3) | h4) | h5) | h6
      · have := hEBlk_va e h1; rw [hbe] at this; simp at this
      · have := hEBlk_av e h2; rw [hbe] at this; simp at this
      · have := hEBlk_bv e h3; rw [hbe] at this; simp at this
      · have := hEBlk_vb e h4; rw [hbe] at this; simp at this
      · rcases hEBlk_diag e h5 with h | h <;> (rw [hbe] at h; simp at h)
      · rcases hEBlk_diag_sw e h6 with h | h <;> (rw [hbe] at h; simp at h)

  
  have hBdry_rem_perm :
      (annBdryEdges K_rem).Perm
        (annBdryEdges K_cur ++ cycleDirEdges a_list ++ cycleDirEdges b_list.reverse) := by
    have hBdry_rem_iff : ∀ e : R3 × R3,
        e ∈ annBdryEdges K_rem ↔ e ∈ E_survive_rem ∧ (e.2, e.1) ∉ E_survive_rem := by
      intro e
      unfold annBdryEdges
      rw [List.mem_filter, @decide_eq_true_iff _ (Classical.propDecidable _)]
      refine hSymCancel hDir_rem_perm hRem_decomp_nd ?_ e
      intro x
      have hva_av : x ∈ L_va ↔ (x.2, x.1) ∈ L_av := by
        simp only [L_va, L_av, List.mem_map, List.mem_finRange, true_and]
        exact ⟨fun ⟨m, hm⟩ => ⟨m, by rw [← hm]⟩,
          fun ⟨m, hm⟩ => ⟨m, Prod.ext (congrArg Prod.snd hm) (congrArg Prod.fst hm)⟩⟩
      have hav_va : x ∈ L_av ↔ (x.2, x.1) ∈ L_va := by
        simp only [L_va, L_av, List.mem_map, List.mem_finRange, true_and]
        exact ⟨fun ⟨m, hm⟩ => ⟨m, by rw [← hm]⟩,
          fun ⟨m, hm⟩ => ⟨m, Prod.ext (congrArg Prod.snd hm) (congrArg Prod.fst hm)⟩⟩
      have hbv_vb : x ∈ L_bv ↔ (x.2, x.1) ∈ L_vb := by
        simp only [L_bv, L_vb, List.mem_map, List.mem_finRange, true_and]
        exact ⟨fun ⟨m, hm⟩ => ⟨m, by rw [← hm]⟩,
          fun ⟨m, hm⟩ => ⟨m, Prod.ext (congrArg Prod.snd hm) (congrArg Prod.fst hm)⟩⟩
      have hvb_bv : x ∈ L_vb ↔ (x.2, x.1) ∈ L_bv := by
        simp only [L_bv, L_vb, List.mem_map, List.mem_finRange, true_and]
        exact ⟨fun ⟨m, hm⟩ => ⟨m, by rw [← hm]⟩,
          fun ⟨m, hm⟩ => ⟨m, Prod.ext (congrArg Prod.snd hm) (congrArg Prod.fst hm)⟩⟩
      have hd_dsw : x ∈ L_diag ↔ (x.2, x.1) ∈ L_diag_sw := by
        simp only [L_diag, L_diag_sw, List.mem_map, List.mem_finRange, true_and]
        exact ⟨fun ⟨m, hm⟩ => ⟨m, by rw [← hm]⟩,
          fun ⟨m, hm⟩ => ⟨m, Prod.ext (congrArg Prod.snd hm) (congrArg Prod.fst hm)⟩⟩
      have hdsw_d : x ∈ L_diag_sw ↔ (x.2, x.1) ∈ L_diag := by
        simp only [L_diag, L_diag_sw, List.mem_map, List.mem_finRange, true_and]
        exact ⟨fun ⟨m, hm⟩ => ⟨m, Prod.ext (congrArg Prod.snd hm) (congrArg Prod.fst hm)⟩,
          fun ⟨m, hm⟩ => ⟨m, Prod.ext (congrArg Prod.snd hm) (congrArg Prod.fst hm)⟩⟩
      simp only [E_cancel_rem, List.mem_append]
      rw [hva_av, hav_va, hbv_vb, hvb_bv, hd_dsw, hdsw_d]
      constructor
      · rintro (((((h1 | h2) | h3) | h4) | h5) | h6)
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h1))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h2))))
        · exact Or.inl (Or.inl (Or.inr h3))
        · exact Or.inl (Or.inl (Or.inl (Or.inr h4)))
        · exact Or.inr h5
        · exact Or.inl (Or.inr h6)
      · rintro (((((h1 | h2) | h3) | h4) | h5) | h6)
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h1))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h2))))
        · exact Or.inl (Or.inl (Or.inr h3))
        · exact Or.inl (Or.inl (Or.inl (Or.inr h4)))
        · exact Or.inr h5
        · exact Or.inl (Or.inr h6)
    have hNoRevA : ∀ e ∈ cycleDirEdges a_list, (e.2, e.1) ∉ cycleDirEdges a_list := by
      rw [hCycA_eq]
      intro e he hsw
      rcases List.mem_map.mp he with ⟨m, _, rfl⟩
      rcases List.mem_map.mp hsw with ⟨m', _, hEq⟩
      have h1 : nxt m = m' := hInj_aAt (congrArg Prod.fst hEq).symm
      have h2 : m = nxt m' := hInj_aAt (congrArg Prod.snd hEq).symm
      have h3 : prv m = m' := by rw [h2, hPrv_nxt]
      exact hNxt_ne_prv m (h1.trans h3.symm)
    have hNoRevB : ∀ e ∈ revBEdges, (e.2, e.1) ∉ revBEdges := by
      intro e he hsw
      rcases List.mem_map.mp he with ⟨m, _, rfl⟩
      rcases List.mem_map.mp hsw with ⟨m', _, hEq⟩
      dsimp only at hEq
      have h1 : m = nxt m' := hInj_bAt (Prod.ext_iff.mp hEq).1.symm
      have h2 : nxt m = m' := hInj_bAt (Prod.ext_iff.mp hEq).2.symm
      have h3 : prv m = m' := by rw [h1, hPrv_nxt]
      exact hNxt_ne_prv m (h2.trans h3.symm)
    have hBdry_rem_to_rev :
        (annBdryEdges K_rem).Perm
          (annBdryEdges K_cur ++ cycleDirEdges a_list ++ revBEdges) := by
      have hBcur_nd : (annBdryEdges K_cur).Nodup := hDir_cur_nd.filter _
      have hBcur_sub : ∀ e ∈ annBdryEdges K_cur, e ∈ E_survive :=
        fun e he => ((hBdry_cur_iff e).mp he).1
      have hTgt_nd : (annBdryEdges K_cur ++ cycleDirEdges a_list ++ revBEdges).Nodup := by
        have h12 : (annBdryEdges K_cur ++ cycleDirEdges a_list).Nodup := by
          refine List.nodup_append.mpr ⟨hBcur_nd, hCycA_nd, fun x hx y hy hxy => ?_⟩
          have := congrArg eBlk hxy
          rw [hEBlk_surv x (hBcur_sub x hx), hEBlk_cycA y hy] at this; simp at this
        refine List.nodup_append.mpr ⟨h12, hRevB_nd, fun x hx y hy hxy => ?_⟩
        have := congrArg eBlk hxy; rw [hEBlk_revB y hy] at this
        rcases List.mem_append.mp hx with hx1 | hx2
        · rw [hEBlk_surv x (hBcur_sub x hx1)] at this; simp at this
        · rw [hEBlk_cycA x hx2] at this; simp at this
      have hBrem_nd : (annBdryEdges K_rem).Nodup := hDir_rem_nd.filter _
      refine (List.perm_ext_iff_of_nodup hBrem_nd hTgt_nd).mpr (fun e => ?_)
      have hRHS : e ∈ annBdryEdges K_cur ++ cycleDirEdges a_list ++ revBEdges ↔
          ((e ∈ E_survive ∧ (e.2, e.1) ∉ E_survive) ∨ e ∈ cycleDirEdges a_list) ∨ e ∈ revBEdges := by
        rw [List.mem_append, List.mem_append, hBdry_cur_iff]
      rw [hBdry_rem_iff, hRHS]
      have hSwBlk : ∀ z : R3 × R3, eBlk (z.2, z.1) = ((eBlk z).2, (eBlk z).1) := fun _ => rfl
      constructor
      · rintro ⟨he_in, he_not⟩
        simp only [E_survive_rem, List.mem_append] at he_in
        rcases he_in with (heS | heA) | heB
        · left; left
          exact ⟨heS, fun hsw => he_not (List.mem_append_left _ (List.mem_append_left _ hsw))⟩
        · left; right; exact heA
        · right; exact heB
      · rintro ((⟨heS, hsw_notS⟩ | heA) | heB)
        · refine ⟨List.mem_append_left _ (List.mem_append_left _ heS), fun hsw => ?_⟩
          have hb_sw : eBlk (e.2, e.1) = (0, 0) := by
            rw [hSwBlk, hEBlk_surv e heS]
          simp only [E_survive_rem, List.mem_append] at hsw
          rcases hsw with (h1 | h2) | h3
          · exact hsw_notS h1
          · have := hEBlk_cycA _ h2; rw [hb_sw] at this; simp at this
          · have := hEBlk_revB _ h3; rw [hb_sw] at this; simp at this
        · refine ⟨List.mem_append_left _ (List.mem_append_right _ heA), fun hsw => ?_⟩
          have hb_sw : eBlk (e.2, e.1) = (1, 1) := by
            rw [hSwBlk, hEBlk_cycA e heA]
          simp only [E_survive_rem, List.mem_append] at hsw
          rcases hsw with (h1 | h2) | h3
          · have := hEBlk_surv _ h1; rw [hb_sw] at this; simp at this
          · exact hNoRevA e heA h2
          · have := hEBlk_revB _ h3; rw [hb_sw] at this; simp at this
        · refine ⟨List.mem_append_right _ heB, fun hsw => ?_⟩
          have hb_sw : eBlk (e.2, e.1) = (2, 2) := by
            rw [hSwBlk, hEBlk_revB e heB]
          simp only [E_survive_rem, List.mem_append] at hsw
          rcases hsw with (h1 | h2) | h3
          · have := hEBlk_surv _ h1; rw [hb_sw] at this; simp at this
          · have := hEBlk_cycA _ h2; rw [hb_sw] at this; simp at this
          · exact hNoRevB e heB h3
    exact hBdry_rem_to_rev.trans (List.Perm.append_left _ hRevCycB_perm.symm)

  
  
  
  have hPcs_verts_sub : ∀ (m : Fin M), ∀ σ ∈ pcsOf m, ∀ v ∈ spbTriVertSet σ,
      v ∈ annSurfVerts K_cur ∨ v ∈ a_list ∨ v ∈ b_list := by
    intro m σ hσ v hv
    dsimp only [pcsOf, spbExPieceAt] at hσ
    rw [← haAt_eq m, ← haAt_eq (nxt m), ← hbAt_eq m, ← hbAt_eq (nxt m)] at hσ
    split_ifs at hσ with hdec
    · rw [hMem3] at hσ
      rcases hσ with rfl | rfl | rfl <;>
        (simp only [spbTriVertSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hv;
         rcases hv with rfl | rfl | rfl)
      · exact Or.inl (heAt_in_Vcur m).1
      · exact Or.inr (Or.inl (haAt_mem m))
      · exact Or.inr (Or.inl (haAt_mem (nxt m)))
      · exact Or.inr (Or.inr (hbAt_mem m))
      · exact Or.inl (heAt_in_Vcur m).2
      · exact Or.inl (heAt_in_Vcur (nxt m)).2
      · exact Or.inr (Or.inr (hbAt_mem m))
      · exact Or.inl (heAt_in_Vcur (nxt m)).2
      · exact Or.inr (Or.inr (hbAt_mem (nxt m)))
    · rw [hMem3] at hσ
      rcases hσ with rfl | rfl | rfl <;>
        (simp only [spbTriVertSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hv;
         rcases hv with rfl | rfl | rfl)
      · exact Or.inl (heAt_in_Vcur m).2
      · exact Or.inr (Or.inr (hbAt_mem (nxt m)))
      · exact Or.inr (Or.inr (hbAt_mem m))
      · exact Or.inr (Or.inl (haAt_mem (nxt m)))
      · exact Or.inl (heAt_in_Vcur (nxt m)).1
      · exact Or.inl (heAt_in_Vcur m).1
      · exact Or.inr (Or.inl (haAt_mem (nxt m)))
      · exact Or.inl (heAt_in_Vcur m).1
      · exact Or.inr (Or.inl (haAt_mem m))

  
  have hVerts_eq :
      {v : R3 | v ∈ annSurfVerts K_rem} =
        {v : R3 | v ∈ annSurfVerts K_cur} ∪ {x : R3 | x ∈ a_list} ∪ {x : R3 | x ∈ b_list} := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_union]
    rw [hMem_verts_iff]
    constructor
    · rintro ⟨σ, hσ, hv⟩
      rw [hKrem_def, List.mem_append] at hσ
      rcases hσ with hkeep | hnew
      · left; left
        rw [hMem_verts_iff]
        exact ⟨σ, (List.mem_filter.mp hkeep).1, hv⟩
      · rcases List.mem_flatMap.mp hnew with ⟨m, _, hσ_m⟩
        rcases hPcs_verts_sub m σ hσ_m v hv with hV | hA | hB
        · exact Or.inl (Or.inl hV)
        · exact Or.inl (Or.inr hA)
        · exact Or.inr hB
    · rintro ((hv_cur | hv_a) | hv_b)
      · rcases (hMem_verts_iff K_cur v).mp hv_cur with ⟨t, ht_cur, hvt⟩
        by_cases ht_cyc : t ∈ cyc_tris
        · rcases List.mem_iff_getElem.mp ht_cyc with ⟨k, hk, rfl⟩
          let m : Fin M := ⟨k, by dsimp [M]; rw [← hLen_tris]; exact hk⟩
          have ht_eq : cyc_tris[k]'hk = τAt m := rfl
          rw [ht_eq] at hvt
          rcases (hStep m).2.2.1 with ⟨heq1, _, hτ⟩ | ⟨hne1, _, hτ⟩
          · have hv3 : v = (eAt m).1 ∨ v = (eAt m).2 ∨ v = (eAt (nxt m)).2 := by
              rcases hτ with h | h | h <;>
                (rw [h] at hvt; simp only [spbTriVertSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hvt)
              · exact hvt
              · rcases hvt with h1 | h2 | h3
                · exact Or.inr (Or.inl h1)
                · exact Or.inr (Or.inr h2)
                · exact Or.inl h3
              · rcases hvt with h1 | h2 | h3
                · exact Or.inr (Or.inr h1)
                · exact Or.inl h2
                · exact Or.inr (Or.inl h3)
            rcases hv3 with rfl | rfl | rfl
            · refine ⟨((eAt m).1, aAt m, aAt (nxt m)), ?_, by simp [spbTriVertSet]⟩
              rw [hKrem_def]; apply List.mem_append_right
              refine List.mem_flatMap.mpr ⟨m, List.mem_finRange m, ?_⟩
              dsimp only [pcsOf, spbExPieceAt]; rw [hIfPos heq1, ← haAt_eq m, ← haAt_eq (nxt m)]
              simp
            · refine ⟨(bAt m, (eAt m).2, (eAt (nxt m)).2), ?_, by simp [spbTriVertSet]⟩
              rw [hKrem_def]; apply List.mem_append_right
              refine List.mem_flatMap.mpr ⟨m, List.mem_finRange m, ?_⟩
              dsimp only [pcsOf, spbExPieceAt]; rw [hIfPos heq1, ← hbAt_eq m]
              simp
            · refine ⟨(bAt m, (eAt m).2, (eAt (nxt m)).2), ?_, by simp [spbTriVertSet]⟩
              rw [hKrem_def]; apply List.mem_append_right
              refine List.mem_flatMap.mpr ⟨m, List.mem_finRange m, ?_⟩
              dsimp only [pcsOf, spbExPieceAt]; rw [hIfPos heq1, ← hbAt_eq m]
              simp
          · have hv3 : v = (eAt m).2 ∨ v = (eAt (nxt m)).1 ∨ v = (eAt m).1 := by
              rcases hτ with h | h | h <;>
                (rw [h] at hvt; simp only [spbTriVertSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hvt)
              · exact hvt
              · rcases hvt with h1 | h2 | h3
                · exact Or.inr (Or.inl h1)
                · exact Or.inr (Or.inr h2)
                · exact Or.inl h3
              · rcases hvt with h1 | h2 | h3
                · exact Or.inr (Or.inr h1)
                · exact Or.inl h2
                · exact Or.inr (Or.inl h3)
            rcases hv3 with rfl | rfl | rfl
            · refine ⟨((eAt m).2, bAt (nxt m), bAt m), ?_, by simp [spbTriVertSet]⟩
              rw [hKrem_def]; apply List.mem_append_right
              refine List.mem_flatMap.mpr ⟨m, List.mem_finRange m, ?_⟩
              dsimp only [pcsOf, spbExPieceAt]; rw [hIfNeg hne1, ← hbAt_eq m, ← hbAt_eq (nxt m)]
              simp
            · refine ⟨(aAt (nxt m), (eAt (nxt m)).1, (eAt m).1), ?_, by simp [spbTriVertSet]⟩
              rw [hKrem_def]; apply List.mem_append_right
              refine List.mem_flatMap.mpr ⟨m, List.mem_finRange m, ?_⟩
              dsimp only [pcsOf, spbExPieceAt]; rw [hIfNeg hne1, ← haAt_eq (nxt m)]
              simp
            · refine ⟨(aAt (nxt m), (eAt (nxt m)).1, (eAt m).1), ?_, by simp [spbTriVertSet]⟩
              rw [hKrem_def]; apply List.mem_append_right
              refine List.mem_flatMap.mpr ⟨m, List.mem_finRange m, ?_⟩
              dsimp only [pcsOf, spbExPieceAt]; rw [hIfNeg hne1, ← haAt_eq (nxt m)]
              simp
        · refine ⟨t, ?_, hvt⟩
          rw [hKrem_def]; apply List.mem_append_left
          exact List.mem_filter.mpr ⟨ht_cur, hDecTrue ht_cyc⟩
      · rcases List.mem_iff_getElem.mp hv_a with ⟨k, hk, rfl⟩
        let m : Fin M := ⟨k, by simpa [a_list, M] using hk⟩
        change ∃ σ ∈ K_rem, aAt m ∈ spbTriVertSet σ
        by_cases h1 : (eAt m).1 = (eAt (nxt m)).1
        · refine ⟨((eAt m).1, aAt m, aAt (nxt m)), ?_, by simp [spbTriVertSet]⟩
          rw [hKrem_def]; apply List.mem_append_right
          refine List.mem_flatMap.mpr ⟨m, List.mem_finRange m, ?_⟩
          dsimp only [pcsOf, spbExPieceAt]; rw [hIfPos h1, ← haAt_eq m, ← haAt_eq (nxt m)]; simp
        · refine ⟨(aAt (nxt m), (eAt m).1, aAt m), ?_, by simp [spbTriVertSet]⟩
          rw [hKrem_def]; apply List.mem_append_right
          refine List.mem_flatMap.mpr ⟨m, List.mem_finRange m, ?_⟩
          dsimp only [pcsOf, spbExPieceAt]; rw [hIfNeg h1, ← haAt_eq m, ← haAt_eq (nxt m)]; simp
      · rcases List.mem_iff_getElem.mp hv_b with ⟨k, hk, rfl⟩
        let m : Fin M := ⟨k, by simpa [b_list, M] using hk⟩
        change ∃ σ ∈ K_rem, bAt m ∈ spbTriVertSet σ
        by_cases h1 : (eAt m).1 = (eAt (nxt m)).1
        · refine ⟨(bAt m, (eAt m).2, (eAt (nxt m)).2), ?_, by simp [spbTriVertSet]⟩
          rw [hKrem_def]; apply List.mem_append_right
          refine List.mem_flatMap.mpr ⟨m, List.mem_finRange m, ?_⟩
          dsimp only [pcsOf, spbExPieceAt]; rw [hIfPos h1, ← hbAt_eq m]; simp
        · refine ⟨((eAt m).2, bAt (nxt m), bAt m), ?_, by simp [spbTriVertSet]⟩
          rw [hKrem_def]; apply List.mem_append_right
          refine List.mem_flatMap.mpr ⟨m, List.mem_finRange m, ?_⟩
          dsimp only [pcsOf, spbExPieceAt]; rw [hIfNeg h1, ← hbAt_eq m, ← hbAt_eq (nxt m)]; simp

  
  have hHasOldVert : ∀ σ ∈ K_rem, ∃ w ∈ spbTriVertSet σ, w ∈ annSurfVerts K_cur := by
    intro σ hσ
    rw [hKrem_def, List.mem_append] at hσ
    rcases hσ with hkeep | hnew
    · refine ⟨σ.1, by simp [spbTriVertSet], ?_⟩
      rw [hMem_verts_iff]
      exact ⟨σ, (List.mem_filter.mp hkeep).1, by simp [spbTriVertSet]⟩
    · rcases List.mem_flatMap.mp hnew with ⟨m, _, hσ_m⟩
      dsimp only [pcsOf, spbExPieceAt] at hσ_m
      split_ifs at hσ_m with hdec <;>
        (rw [hMem3] at hσ_m;
         rcases hσ_m with rfl | rfl | rfl)
      · exact ⟨(eAt m).1, by simp [spbTriVertSet], (heAt_in_Vcur m).1⟩
      · exact ⟨(eAt m).2, by simp [spbTriVertSet], (heAt_in_Vcur m).2⟩
      · exact ⟨(eAt (nxt m)).2, by simp [spbTriVertSet], (heAt_in_Vcur (nxt m)).2⟩
      · exact ⟨(eAt m).2, by simp [spbTriVertSet], (heAt_in_Vcur m).2⟩
      · exact ⟨(eAt m).1, by simp [spbTriVertSet], (heAt_in_Vcur m).1⟩
      · exact ⟨(eAt m).1, by simp [spbTriVertSet], (heAt_in_Vcur m).1⟩

  have hNoAll_a : ∀ σ ∈ K_rem, ¬ (spbTriVertSet σ ⊆ {x : R3 | x ∈ a_list}) := by
    intro σ hσ hSub
    obtain ⟨w, hw_σ, hw_V⟩ := hHasOldVert σ hσ
    exact hDisj_A_V w (hSub hw_σ) hw_V

  have hNoAll_brev : ∀ σ ∈ K_rem, ¬ (spbTriVertSet σ ⊆ {x : R3 | x ∈ b_list.reverse}) := by
    intro σ hσ hSub
    obtain ⟨w, hw_σ, hw_V⟩ := hHasOldVert σ hσ
    exact hDisj_B_V w (List.mem_reverse.mp (hSub hw_σ)) hw_V

  
  have hChi_eq : annNegTwoChi K_rem = annNegTwoChi K_cur := by
    have hKcur_len : K_cur.length = K_keep.length + M := by
      have := hKcur_perm.length_eq
      rw [List.length_append, hLen_tris] at this
      exact this
    have hKnew_len : K_new.length = 3 * M := by
      have h3 : ∀ (L : List (Fin M)), (L.flatMap pcsOf).length = 3 * L.length := by
        intro L
        induction L with
        | nil => simp
        | cons m ms ih =>
          have hm3 : (pcsOf m).length = 3 := by dsimp [pcsOf, spbExPieceAt]; split_ifs <;> rfl
          rw [List.flatMap_cons, List.length_append, hm3, ih, List.length_cons]
          omega
      have := h3 (List.finRange M)
      rwa [List.length_finRange] at this
    have hKrem_len : K_rem.length = K_cur.length + 2 * M := by
      rw [hKrem_def, List.length_append, hKnew_len, hKcur_len]; omega
    have hBdry_len : (annBdryEdges K_rem).length = (annBdryEdges K_cur).length + 2 * M := by
      have := hBdry_rem_perm.length_eq
      rw [List.length_append, List.length_append] at this
      have hcA : (cycleDirEdges a_list).length = M := by simp [cycleDirEdges, a_list, M]
      have hcB : (cycleDirEdges b_list.reverse).length = M := by simp [cycleDirEdges, b_list, M]
      rw [hcA, hcB] at this; omega
    have hVrem_nd : (annSurfVerts K_rem).Nodup := by
      unfold annSurfVerts; exact @List.nodup_dedup R3 (Classical.decEq R3) _
    have hVcur_nd : (annSurfVerts K_cur).Nodup := by
      unfold annSurfVerts; exact @List.nodup_dedup R3 (Classical.decEq R3) _
    have hV_union_nd : (annSurfVerts K_cur ++ a_list ++ b_list).Nodup := by
      have h12 : (annSurfVerts K_cur ++ a_list).Nodup :=
        List.nodup_append.mpr ⟨hVcur_nd, ha_nd, fun x hx y hy hxy => hDisj_A_V y hy (hxy ▸ hx)⟩
      refine List.nodup_append.mpr ⟨h12, hb_nd, fun x hx y hy hxy => ?_⟩
      rcases List.mem_append.mp hx with hxV | hxA
      · exact hDisj_B_V y hy (hxy ▸ hxV)
      · exact hDisj_A_B x hxA (hxy.symm ▸ hy)
    have hV_perm : (annSurfVerts K_rem).Perm (annSurfVerts K_cur ++ a_list ++ b_list) := by
      refine (List.perm_ext_iff_of_nodup hVrem_nd hV_union_nd).mpr (fun v => ?_)
      have hSet := Set.ext_iff.mp hVerts_eq v
      simpa only [Set.mem_setOf_eq, Set.mem_union, List.mem_append] using hSet
    have hVrem_len : (annSurfVerts K_rem).length = (annSurfVerts K_cur).length + 2 * M := by
      have := hV_perm.length_eq
      rw [List.length_append, List.length_append] at this
      have haL : a_list.length = M := by simp [a_list, M]
      have hbL : b_list.length = M := by simp [b_list, M]
      rw [haL, hbL] at this; omega
    unfold annNegTwoChi
    rw [hKrem_len, hBdry_len, hVrem_len]
    push_cast
    omega

  
  
  
  let linFanArrows : List R3 → List (R3 × R3) := fun L =>
    (List.finRange (L.length - 1)).map fun i => (L[i.val]'(by omega), L[i.val + 1]'(by omega))

  have hLinCons : ∀ (x y : R3) (zs : List R3),
      linFanArrows (x :: y :: zs) = (x, y) :: linFanArrows (y :: zs) := by
    intro x y zs
    change (List.finRange (zs.length + 1)).map
        (fun i => ((x :: y :: zs)[i.val]'(by simp),
                   (x :: y :: zs)[i.val + 1]'(by simp; omega))) =
      (x, y) :: (List.finRange zs.length).map
        (fun j => ((y :: zs)[j.val]'(by simp),
                   (y :: zs)[j.val + 1]'(by simp)))
    rw [List.finRange_succ, List.map_cons, List.map_map]
    rfl

  have hCyc_as_lin : ∀ (c₀ : R3) (cs : List R3),
      cycleDirEdges (c₀ :: cs) = linFanArrows ((c₀ :: cs) ++ [c₀]) := by
    intro c₀ cs
    let C := c₀ :: cs
    have hlen_app : (C ++ [c₀]).length - 1 = C.length := by simp [C]
    apply List.ext_getElem
    · simp [cycleDirEdges, linFanArrows]
    · intro i hi1 hi2
      have hiC : i < C.length := by simpa [cycleDirEdges, C] using hi1
      simp only [cycleDirEdges, linFanArrows, List.getElem_map, List.getElem_finRange]
      have hfst : C[i]'hiC = (C ++ [c₀])[i]'(by simp [C] at hiC ⊢; omega) :=
        (List.getElem_append_left hiC).symm
      have hsnd : C[(i + 1) % C.length]'(Nat.mod_lt _ (by simp [C])) =
          (C ++ [c₀])[i + 1]'(by simp [C] at hiC ⊢; omega) := by
        by_cases hlt1 : i + 1 < C.length
        · rw [List.getElem_append_left hlt1]
          congr 1; exact Nat.mod_eq_of_lt hlt1
        · have heq : i + 1 = C.length := by omega
          rw [List.getElem_append_right (by omega)]
          simp [heq, C]
      exact Prod.ext hfst hsnd

  have hAbstractFan : ∀ (arrows_old arrows_new : List (R3 × R3)) (v : R3)
      (ρ : R3 → R3) (μ : R3 → Option R3),
      IsValidVertexFan arrows_old v →
      arrows_new.Perm (arrows_old.flatMap (fun e =>
        match μ (ρ e.1) with
        | some w => [(ρ e.1, w), (w, ρ e.2)]
        | none => [(ρ e.1, ρ e.2)])) →
      Set.InjOn ρ {u : R3 | ∃ e ∈ arrows_old, u = e.1 ∨ u = e.2} →
      (∀ e ∈ arrows_old, ρ e.1 ≠ v ∧ ρ e.2 ≠ v) →
      (∀ e ∈ arrows_old, ∀ w : R3, μ (ρ e.1) = some w →
        w ≠ v ∧ ∀ e' ∈ arrows_old, w ≠ ρ e'.1 ∧ w ≠ ρ e'.2) →
      (∀ u₁ u₂ w : R3, μ u₁ = some w → μ u₂ = some w → u₁ = u₂) →
      IsValidVertexFan arrows_new v := by
    intro arrows_old arrows_new v ρ μ hFan hPerm_new hInj_ρ hNe_v hFresh hInj_μ
    let stepV : R3 → List R3 := fun a =>
      match μ a with
      | some w => [a, w]
      | none => [a]
    let expE : R3 × R3 → List (R3 × R3) := fun e =>
      match μ e.1 with
      | some w => [(e.1, w), (w, e.2)]
      | none => [e]
    have hHead_same : ∀ (R : List R3) (z : R3),
        ∃ (b : R3) (t₁ t₂ : List R3),
          R ++ [z] = b :: t₁ ∧ R.flatMap stepV ++ [z] = b :: t₂ := by
      intro R z
      cases R with
      | nil => exact ⟨z, [], [], rfl, rfl⟩
      | cons b rs =>
        rw [List.cons_append, List.flatMap_cons]
        dsimp only [stepV]
        cases hμ : μ b with
        | none => exact ⟨b, rs ++ [z], rs.flatMap stepV ++ [z], rfl, rfl⟩
        | some w => exact ⟨b, rs ++ [z], w :: (rs.flatMap stepV ++ [z]), rfl, rfl⟩
    have hSubdiv_lin : ∀ (I : List R3) (z : R3),
        linFanArrows (I.flatMap stepV ++ [z]) = (linFanArrows (I ++ [z])).flatMap expE := by
      intro I z
      induction I with
      | nil => rfl
      | cons a rest ih =>
        obtain ⟨b, t₁, t₂, ht₁, ht₂⟩ := hHead_same rest z
        have hR : linFanArrows ((a :: rest) ++ [z]) = (a, b) :: linFanArrows (rest ++ [z]) := by
          rw [List.cons_append, ht₁, hLinCons, ← ht₁]
        rw [hR, List.flatMap_cons, List.flatMap_cons, List.append_assoc, ht₂]
        dsimp only [stepV, expE]
        cases μ a with
        | none =>
          change linFanArrows (a :: b :: t₂) = (a, b) :: (linFanArrows (rest ++ [z])).flatMap expE
          rw [hLinCons, ← ht₂, ih]
        | some w =>
          change linFanArrows (a :: w :: b :: t₂) =
            (a, w) :: (w, b) :: (linFanArrows (rest ++ [z])).flatMap expE
          rw [hLinCons, hLinCons, ← ht₂, ih]
    have hFlat_len_le : ∀ (L : List R3), L.length ≤ (L.flatMap stepV).length := by
      intro L
      induction L with
      | nil => simp
      | cons a tl ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons]
        have ha1 : 1 ≤ (stepV a).length := by dsimp [stepV]; cases μ a <;> simp
        omega
    have hExp_comp : arrows_old.flatMap (fun e =>
        match μ (ρ e.1) with
        | some w => [(ρ e.1, w), (w, ρ e.2)]
        | none => [(ρ e.1, ρ e.2)]) =
        (arrows_old.map (fun e => (ρ e.1, ρ e.2))).flatMap expE := by
      rw [List.flatMap_map]

    obtain ⟨us, hus_nd, hv_not_us, hBranches⟩ := hFan
    let us₁ : List R3 := us.map ρ
    have hus_in_dom : ∀ u ∈ us, ∃ e ∈ arrows_old, u = e.1 ∨ u = e.2 := by
      intro u hu
      rcases List.mem_iff_getElem.mp hu with ⟨k, hk, rfl⟩
      rcases hBranches with ⟨h3, hP⟩ | ⟨h2, hP⟩
      · have he_mem : (us[k]'hk, us[(k + 1) % us.length]'(Nat.mod_lt _ (by omega))) ∈ arrows_old :=
          hP.mem_iff.mpr (List.mem_map.mpr ⟨⟨k, hk⟩, List.mem_finRange _, rfl⟩)
        exact ⟨_, he_mem, Or.inl rfl⟩
      · by_cases hk_sub : k < us.length - 1
        · have he_mem : (us[k]'hk, us[k + 1]'(by omega)) ∈ arrows_old :=
            hP.mem_iff.mpr (List.mem_map.mpr ⟨⟨k, hk_sub⟩, List.mem_finRange _, rfl⟩)
          exact ⟨_, he_mem, Or.inl rfl⟩
        · have hk_eq : k = us.length - 1 := by omega
          have hidx_eq : us.length - 2 + 1 = us.length - 1 := by omega
          have he_mem : (us[us.length - 2]'(by omega), us[us.length - 1]'(by omega)) ∈ arrows_old :=
            hP.mem_iff.mpr (List.mem_map.mpr ⟨⟨us.length - 2, by omega⟩, List.mem_finRange _,
              Prod.ext rfl (by simp only [hidx_eq])⟩)
          exact ⟨_, he_mem, Or.inr (by simp [hk_eq])⟩

    have hus₁_nd : us₁.Nodup :=
      hNodupMapOn hus_nd (fun x hx y hy hEq => hInj_ρ (hus_in_dom x hx) (hus_in_dom y hy) hEq)

    have hv_not_us₁ : v ∉ us₁ := by
      intro hv_in
      rcases List.mem_map.mp hv_in with ⟨u, hu, rfl⟩
      rcases hus_in_dom u hu with ⟨e, he, rfl | rfl⟩
      · exact (hNe_v e he).1 rfl
      · exact (hNe_v e he).2 rfl

    have hus₁_not_w : ∀ {x w : R3},
        (∃ e ∈ arrows_old, x = ρ e.1) → μ x = some w → w ≠ v ∧ w ∉ us₁ := by
      rintro x w ⟨e, he, rfl⟩ hμw
      obtain ⟨hw_ne_v, hw_ne_all⟩ := hFresh e he w hμw
      refine ⟨hw_ne_v, ?_⟩
      intro hw_in
      rcases List.mem_map.mp hw_in with ⟨u, hu, hEq⟩
      rcases hus_in_dom u hu with ⟨e', he', rfl | rfl⟩
      · exact (hw_ne_all e' he').1 hEq.symm
      · exact (hw_ne_all e' he').2 hEq.symm

    have hStepV_nd : ∀ (L : List R3), L.Nodup →
        (∀ x ∈ L, x ∈ us₁ ∧ ∃ e ∈ arrows_old, x = ρ e.1) →
        (L.flatMap stepV).Nodup ∧ v ∉ L.flatMap stepV := by
      intro L hL_nd hL_dom
      refine ⟨?_, ?_⟩
      · induction L with
        | nil => exact List.nodup_nil
        | cons x xs ih =>
          obtain ⟨hx_not_xs, hxs_nd⟩ := List.nodup_cons.mp hL_nd
          rw [List.flatMap_cons]
          have hstep_x_nd : (stepV x).Nodup := by
            dsimp only [stepV]
            cases hμx : μ x with
            | none => exact List.nodup_singleton x
            | some w =>
              obtain ⟨_, hw_not⟩ := hus₁_not_w (hL_dom x List.mem_cons_self).2 hμx
              exact hNodup2 (fun hxw => hw_not (hxw ▸ (hL_dom x List.mem_cons_self).1))
          refine List.nodup_append.mpr
            ⟨hstep_x_nd, ih hxs_nd (fun y hy => hL_dom y (List.mem_cons_of_mem _ hy)), ?_⟩
          intro z hzx z' hz' hzz'
          subst hzz'
          rcases List.mem_flatMap.mp hz' with ⟨y, hy_xs, hzy⟩
          have hx_mem : x ∈ x :: xs := List.mem_cons_self
          have hy_mem : y ∈ x :: xs := List.mem_cons_of_mem _ hy_xs
          have hxy : x ≠ y := fun hEq => hx_not_xs (hEq ▸ hy_xs)
          have hzx' : z = x ∨ μ x = some z := by
            dsimp [stepV] at hzx
            cases hμ : μ x <;> simp [hμ] at hzx
            · exact Or.inl hzx
            · exact hzx.elim Or.inl (fun h => Or.inr (h ▸ rfl))
          have hzy' : z = y ∨ μ y = some z := by
            dsimp [stepV] at hzy
            cases hμ : μ y <;> simp [hμ] at hzy
            · exact Or.inl hzy
            · exact hzy.elim Or.inl (fun h => Or.inr (h ▸ rfl))
          rcases hzx' with rfl | hμx <;> rcases hzy' with hEq | hμy
          · exact hxy hEq
          · exact (hus₁_not_w (hL_dom y hy_mem).2 hμy).2 (hL_dom z hx_mem).1
          · exact (hus₁_not_w (hL_dom x hx_mem).2 hμx).2 (hEq ▸ (hL_dom y hy_mem).1)
          · exact hxy (hInj_μ x y z hμx hμy)
      · intro hv_mem
        rcases List.mem_flatMap.mp hv_mem with ⟨x, hx, hvx⟩
        dsimp only [stepV] at hvx
        cases hμ : μ x with
        | none =>
          rw [hμ, List.mem_singleton] at hvx
          exact hv_not_us₁ (hvx ▸ (hL_dom x hx).1)
        | some w =>
          rw [hμ, List.mem_cons, List.mem_singleton] at hvx
          rcases hvx with rfl | rfl
          · exact hv_not_us₁ (hL_dom v hx).1
          · exact (hus₁_not_w (hL_dom x hx).2 hμ).1 rfl

    rcases hBranches with ⟨h3, hP_cyc⟩ | ⟨h2, hP_lin⟩
    · 
      have hMap_cyc : (cycleDirEdges us).map (fun e => (ρ e.1, ρ e.2)) = cycleDirEdges us₁ := by
        apply List.ext_getElem
        · simp [cycleDirEdges, us₁]
        · intro i hi1 hi2
          have hlen1 : us₁.length = us.length := by simp [us₁]
          simp [cycleDirEdges, us₁]
      have hDom_all : ∀ x ∈ us₁, x ∈ us₁ ∧ ∃ e ∈ arrows_old, x = ρ e.1 := by
        intro x hx
        refine ⟨hx, ?_⟩
        rcases List.mem_iff_getElem.mp hx with ⟨k, hk, rfl⟩
        have hk_us : k < us.length := by simpa [us₁] using hk
        have he_mem : (us[k]'hk_us, us[(k + 1) % us.length]'(Nat.mod_lt _ (by omega))) ∈ arrows_old :=
          hP_cyc.mem_iff.mpr (List.mem_map.mpr ⟨⟨k, hk_us⟩, List.mem_finRange _, rfl⟩)
        exact ⟨_, he_mem, by simp [us₁]⟩
      obtain ⟨hNew_nd, hv_not_new⟩ := hStepV_nd us₁ hus₁_nd hDom_all
      have hLen3_us₁ : 3 ≤ us₁.length := by simpa [us₁] using h3
      have hLen3_new : 3 ≤ (us₁.flatMap stepV).length := le_trans hLen3_us₁ (hFlat_len_le us₁)
      cases hus₁_eq : us₁ with
      | nil => simp [hus₁_eq] at hLen3_us₁
      | cons u₀ rest =>
        have hNew_head : ∃ tl_new, (u₀ :: rest).flatMap stepV = u₀ :: tl_new := by
          rw [List.flatMap_cons]
          dsimp only [stepV]
          cases μ u₀ with
          | none => exact ⟨rest.flatMap stepV, rfl⟩
          | some w => exact ⟨w :: rest.flatMap stepV, rfl⟩
        obtain ⟨tl_new, htl_new⟩ := hNew_head
        have hEdges_eq : cycleDirEdges ((u₀ :: rest).flatMap stepV) =
            (cycleDirEdges (u₀ :: rest)).flatMap expE := by
          rw [htl_new, hCyc_as_lin u₀ tl_new, ← htl_new, hSubdiv_lin (u₀ :: rest) u₀,
            ← hCyc_as_lin u₀ rest]
        rw [← hus₁_eq] at hEdges_eq
        refine ⟨us₁.flatMap stepV, hNew_nd, hv_not_new, Or.inl ⟨hLen3_new, ?_⟩⟩
        change arrows_new.Perm (cycleDirEdges (us₁.flatMap stepV))
        rw [hEdges_eq, ← hMap_cyc]
        exact (hExp_comp ▸ hPerm_new).trans (List.Perm.flatMap_right expE (hP_cyc.map _))
    · 
      have hMap_lin : (linFanArrows us).map (fun e => (ρ e.1, ρ e.2)) = linFanArrows us₁ := by
        apply List.ext_getElem
        · simp [linFanArrows, us₁]
        · intro i hi1 hi2; simp [linFanArrows, us₁]
      have hLen2_us₁ : 2 ≤ us₁.length := by simpa [us₁] using h2
      have hus₁_ne : us₁ ≠ [] := by intro h; simp [h] at hLen2_us₁
      let init := us₁.dropLast
      let z := us₁.getLast hus₁_ne
      have hus₁_split : init ++ [z] = us₁ := List.dropLast_append_getLast hus₁_ne
      have hInit_nd : init.Nodup := by
        rw [← hus₁_split] at hus₁_nd; exact (List.nodup_append.mp hus₁_nd).1
      have hz_mem_us₁ : z ∈ us₁ := List.getLast_mem hus₁_ne
      have hz_not_init : ∀ x ∈ init, x ≠ z := by
        rw [← hus₁_split] at hus₁_nd
        intro x hx; exact (List.nodup_append.mp hus₁_nd).2.2 x hx z (List.mem_singleton_self z)
      have hDom_init : ∀ x ∈ init, x ∈ us₁ ∧ ∃ e ∈ arrows_old, x = ρ e.1 := by
        intro x hx
        have hx_us₁ : x ∈ us₁ := by rw [← hus₁_split]; exact List.mem_append_left _ hx
        rcases List.mem_iff_getElem.mp hx with ⟨k, hk, rfl⟩
        have hk_sub : k < us.length - 1 := by
          have hlen_dl : us₁.dropLast.length = us₁.length - 1 := List.length_dropLast
          dsimp [init] at hk; rw [hlen_dl] at hk; simpa [us₁] using hk
        have he_mem : (us[k]'(by omega), us[k + 1]'(by omega)) ∈ arrows_old :=
          hP_lin.mem_iff.mpr (List.mem_map.mpr ⟨⟨k, hk_sub⟩, List.mem_finRange _, rfl⟩)
        exact ⟨hx_us₁, _, he_mem, by simp [init, us₁]⟩
      obtain ⟨hSubInit_nd, hv_not_subInit⟩ := hStepV_nd init hInit_nd hDom_init
      let us_new := init.flatMap stepV ++ [z]
      have hus_new_nd : us_new.Nodup := by
        refine List.nodup_append.mpr ⟨hSubInit_nd, List.nodup_singleton z, ?_⟩
        intro y hy b hb hyb
        rw [List.mem_singleton] at hb; subst hb; subst hyb
        rcases List.mem_flatMap.mp hy with ⟨x, hx, hzx⟩
        dsimp only [stepV] at hzx
        cases hμ : μ x with
        | none =>
          rw [hμ, List.mem_singleton] at hzx
          exact hz_not_init x hx hzx.symm
        | some w =>
          rw [hμ, List.mem_cons, List.mem_singleton] at hzx
          rcases hzx with hEq | hEq
          · exact hz_not_init x hx hEq.symm
          · exact (hus₁_not_w (hDom_init x hx).2 hμ).2 (hEq ▸ hz_mem_us₁)
      have hv_not_new : v ∉ us_new := by
        intro hv_in
        rcases List.mem_append.mp hv_in with h1 | h2
        · exact hv_not_subInit h1
        · rw [List.mem_singleton] at h2
          exact hv_not_us₁ (h2 ▸ hz_mem_us₁)
      have hLen2_new : 2 ≤ us_new.length := by
        dsimp only [us_new]
        rw [List.length_append, List.length_singleton]
        have h1 : init.length ≤ (init.flatMap stepV).length := hFlat_len_le init
        have h2' : init.length = us₁.length - 1 := List.length_dropLast
        omega
      refine ⟨us_new, hus_new_nd, hv_not_new, Or.inr ⟨hLen2_new, ?_⟩⟩
      change arrows_new.Perm (linFanArrows us_new)
      dsimp only [us_new]
      rw [hSubdiv_lin init z, hus₁_split, ← hMap_lin]
      exact (hExp_comp ▸ hPerm_new).trans (List.Perm.flatMap_right expE (hP_lin.map _))

  
  
  
  have hLink_append : ∀ (A B : List AnnTri3) (v : R3),
      annLinkArrows (A ++ B) v = annLinkArrows A v ++ annLinkArrows B v := by
    intro A B v; unfold annLinkArrows; exact List.filterMap_append

  have hLink_flatMap : ∀ {α : Type} (L : List α) (f : α → List AnnTri3) (v : R3),
      annLinkArrows (L.flatMap f) v = L.flatMap (fun x => annLinkArrows (f x) v) := by
    intro α L f v
    induction L with
    | nil => rfl
    | cons hd tl ih => rw [List.flatMap_cons, hLink_append, List.flatMap_cons, ih]

  have hLink_eq_flat : ∀ (S : List AnnTri3) (v : R3),
      annLinkArrows S v = S.flatMap (fun t => annLinkArrows [t] v) := by
    intro S v
    induction S with
    | nil => rfl
    | cons t ts ih =>
      rw [List.flatMap_cons, ← ih]
      exact hLink_append [t] ts v

  have hLink_empty : ∀ (S : List AnnTri3) (v : R3),
      (∀ t ∈ S, v ∉ spbTriVertSet t) → annLinkArrows S v = [] := by
    intro S v hnot
    unfold annLinkArrows
    rw [List.filterMap_eq_nil_iff]
    intro t ht
    have hv := hnot t ht
    have h1 : v ≠ t.1 := fun h => hv (by simp [spbTriVertSet, h])
    have h2 : v ≠ t.2.1 := fun h => hv (by simp [spbTriVertSet, h])
    have h3 : v ≠ t.2.2 := fun h => hv (by simp [spbTriVertSet, h])
    simp [h1, h2, h3]

  have hLink_single : ∀ {v x y : R3} {t : AnnTri3},
      v ≠ x → v ≠ y →
      (t = (v, x, y) ∨ t = (x, y, v) ∨ t = (y, v, x)) →
      annLinkArrows [t] v = [(x, y)] := by
    intro v x y t hvx hvy ht
    unfold annLinkArrows
    rcases ht with rfl | rfl | rfl
    · simp
    · simp [hvx, hvy]
    · simp [hvy]

  have hLink_none : ∀ {v x y z : R3},
      v ≠ x → v ≠ y → v ≠ z → annLinkArrows [(x, y, z)] v = [] := by
    intro v x y z h1 h2 h3
    unfold annLinkArrows
    simp [h1, h2, h3]

  have hArrow_verts_cur : ∀ {v : R3} {e : R3 × R3},
      e ∈ annLinkArrows K_cur v →
      (e.1 ∈ annSurfVerts K_cur ∧ e.2 ∈ annSurfVerts K_cur ∧ e.1 ≠ v ∧ e.2 ≠ v) := by
    intro v e he
    unfold annLinkArrows at he
    rcases List.mem_filterMap.mp he with ⟨t, ht_cur, hopt⟩
    have hDist := hTriDist (hNC_cur t ht_cur)
    have ht1 : t.1 ∈ annSurfVerts K_cur :=
      (hMem_verts_iff K_cur t.1).mpr ⟨t, ht_cur, by simp [spbTriVertSet]⟩
    have ht2 : t.2.1 ∈ annSurfVerts K_cur :=
      (hMem_verts_iff K_cur t.2.1).mpr ⟨t, ht_cur, by simp [spbTriVertSet]⟩
    have ht3 : t.2.2 ∈ annSurfVerts K_cur :=
      (hMem_verts_iff K_cur t.2.2).mpr ⟨t, ht_cur, by simp [spbTriVertSet]⟩
    split_ifs at hopt with h1 h2 h3
    · injection hopt with hEq; subst hEq
      have hv1 : v = t.1 := (@decide_eq_true_iff _ (Classical.propDecidable _)).mp h1
      subst hv1; exact ⟨ht2, ht3, hDist.1.symm, hDist.2.2⟩
    · injection hopt with hEq; subst hEq
      have hv2 : v = t.2.1 := (@decide_eq_true_iff _ (Classical.propDecidable _)).mp h2
      subst hv2; exact ⟨ht3, ht1, hDist.2.1.symm, hDist.1⟩
    · injection hopt with hEq; subst hEq
      have hv3 : v = t.2.2 := (@decide_eq_true_iff _ (Classical.propDecidable _)).mp h3
      subst hv3; exact ⟨ht1, ht2, hDist.2.2.symm, hDist.2.1⟩

  have hLin3_eval : ∀ x₁ x₂ x₃ : R3,
      linFanArrows [x₁, x₂, x₃] = [(x₁, x₂), (x₂, x₃)] := by
    intro x₁ x₂ x₃; rw [hLinCons, hLinCons]; rfl

  have hLin4_eval : ∀ x₁ x₂ x₃ x₄ : R3,
      linFanArrows [x₁, x₂, x₃, x₄] = [(x₁, x₂), (x₂, x₃), (x₃, x₄)] := by
    intro x₁ x₂ x₃ x₄; rw [hLinCons, hLinCons, hLinCons]; rfl

  
  have hAllFans : ∀ v ∈ annSurfVerts K_rem, IsValidVertexFan (annLinkArrows K_rem v) v := by
    intro v hv_rem
    have hv_union : v ∈ {w : R3 | w ∈ annSurfVerts K_cur} ∪ {x : R3 | x ∈ a_list} ∪
        {x : R3 | x ∈ b_list} := by
      rw [← hVerts_eq]; exact hv_rem
    rcases hv_union with (hv_cur | hv_a) | hv_b
    · 
      
      
      have hFan_cur : IsValidVertexFan (annLinkArrows K_cur v) v := hFans_cur v hv_cur
      have hv_not_a : v ∉ a_list := fun ha => hDisj_A_V v ha hv_cur
      have hv_not_b : v ∉ b_list := fun hb => hDisj_B_V v hb hv_cur
      by_cases hInCyc : ∃ m₀ : Fin M, v ∈ spbTriVertSet (τAt m₀)
      · obtain ⟨m₀, hvm₀⟩ := hInCyc
        have hv_side : (Ψ_inv v) 2 < t_minus ∨ t_plus < (Ψ_inv v) 2 := by
          obtain ⟨hlo0, hhi0, hC0, _⟩ := hStep m₀
          obtain ⟨hlo1, hhi1, _, _⟩ := hStep (nxt m₀)
          rcases hC0 with ⟨_, _, h1 | h2 | h3⟩ | ⟨_, _, h1 | h2 | h3⟩ <;>
            (first | rw [h1] at hvm₀ | rw [h2] at hvm₀ | rw [h3] at hvm₀) <;>
            simp only [spbTriVertSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hvm₀
          · rcases hvm₀ with rfl | rfl | rfl
            · exact Or.inl hlo0
            · exact Or.inr hhi0
            · exact Or.inr hhi1
          · rcases hvm₀ with rfl | rfl | rfl
            · exact Or.inr hhi0
            · exact Or.inr hhi1
            · exact Or.inl hlo0
          · rcases hvm₀ with rfl | rfl | rfl
            · exact Or.inr hhi1
            · exact Or.inl hlo0
            · exact Or.inr hhi0
          · rcases hvm₀ with rfl | rfl | rfl
            · exact Or.inr hhi0
            · exact Or.inl hlo1
            · exact Or.inl hlo0
          · rcases hvm₀ with rfl | rfl | rfl
            · exact Or.inl hlo1
            · exact Or.inl hlo0
            · exact Or.inr hhi0
          · rcases hvm₀ with rfl | rfl | rfl
            · exact Or.inl hlo0
            · exact Or.inr hhi0
            · exact Or.inl hlo1

        rcases hv_side with hv_lt_tm | hv_gt_tp
        · 
          let ρ : R3 → R3 := fun u =>
            if h : ∃ k : Fin M, eAt k = (v, u) then aAt (Classical.choose h) else u
          let μ : R3 → Option R3 := fun u₁ =>
            if h : ∃ m : Fin M, u₁ = aAt m ∧ (eAt m).1 ≠ (eAt (nxt m)).1 then
              some (aAt (nxt (Classical.choose h)))
            else none
          let fExp : R3 × R3 → List (R3 × R3) := fun e =>
            match μ (ρ e.1) with
            | some w => [(ρ e.1, w), (w, ρ e.2)]
            | none => [(ρ e.1, ρ e.2)]

          have hρ_hit : ∀ (k : Fin M) (u : R3), eAt k = (v, u) → ρ u = aAt k := by
            intro k u hk
            have hex : ∃ k' : Fin M, eAt k' = (v, u) := ⟨k, hk⟩
            dsimp only [ρ]; rw [dif_pos hex]
            exact congrArg aAt (hInj_eAt ((Classical.choose_spec hex).trans hk.symm))
          have hρ_miss : ∀ u : R3, (∀ k : Fin M, eAt k ≠ (v, u)) → ρ u = u := by
            intro u hno
            have hnot : ¬ ∃ k : Fin M, eAt k = (v, u) := fun ⟨k, hk⟩ => hno k hk
            dsimp only [ρ]; exact dif_neg hnot

          have hμ_hit : ∀ m : Fin M, (eAt m).1 ≠ (eAt (nxt m)).1 →
              μ (aAt m) = some (aAt (nxt m)) := by
            intro m hne
            have hex : ∃ m' : Fin M, aAt m = aAt m' ∧ (eAt m').1 ≠ (eAt (nxt m')).1 :=
              ⟨m, rfl, hne⟩
            dsimp only [μ]; rw [dif_pos hex]
            have hm_eq : Classical.choose hex = m :=
              (hInj_aAt (Classical.choose_spec hex).1).symm
            rw [hm_eq]
          have hμ_miss_eq : ∀ m : Fin M, (eAt m).1 = (eAt (nxt m)).1 → μ (aAt m) = none := by
            intro m heq
            have hnot : ¬ ∃ m' : Fin M, aAt m = aAt m' ∧ (eAt m').1 ≠ (eAt (nxt m')).1 := by
              rintro ⟨m', hm', hne'⟩
              have := hInj_aAt hm'; subst this; exact hne' heq
            dsimp only [μ]; exact dif_neg hnot
          have hμ_not_a : ∀ u₁ : R3, u₁ ∉ a_list → μ u₁ = none := by
            intro u₁ hna
            have hnot : ¬ ∃ m : Fin M, u₁ = aAt m ∧ (eAt m).1 ≠ (eAt (nxt m)).1 := by
              rintro ⟨m, rfl, _⟩; exact hna (haAt_mem m)
            dsimp only [μ]; exact dif_neg hnot

          have hKeep_local : ∀ t ∈ K_keep,
              (annLinkArrows [t] v).Perm ((annLinkArrows [t] v).flatMap fExp) := by
            intro t ht
            obtain ⟨ht_cur, ht_dec⟩ := List.mem_filter.mp ht
            have ht_not_cyc : t ∉ cyc_tris :=
              (@decide_eq_true_iff _ (Classical.propDecidable _)).mp ht_dec
            have hDist := hTriDist (hNC_cur t ht_cur)
            by_cases hvt : v ∈ spbTriVertSet t
            · have hNoPair : ∀ x ∈ spbTriVertSet t, ∀ k : Fin M, eAt k ≠ (v, x) := by
                intro x hx k hk
                apply (hStep k).2.2.2 t ht_cur ht_not_cyc
                rw [hk]; intro z hz
                rcases Set.mem_insert_iff.mp hz with rfl | hz'
                · exact hvt
                · rw [Set.mem_singleton_iff.mp hz']; exact hx
              simp only [spbTriVertSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hvt
              rcases hvt with rfl | rfl | rfl
              · have hl := hLink_single hDist.1 hDist.2.2.symm (Or.inl rfl : t = (t.1, t.2.1, t.2.2) ∨ _)
                rw [hl, List.flatMap_cons, List.flatMap_nil, List.append_nil]
                have hρ1 : ρ t.2.1 = t.2.1 := hρ_miss _ (hNoPair _ (by simp [spbTriVertSet]))
                have hρ2 : ρ t.2.2 = t.2.2 := hρ_miss _ (hNoPair _ (by simp [spbTriVertSet]))
                have hμ1 : μ t.2.1 = none := hμ_not_a _ (fun ha => hDisj_A_V _ ha
                  ((hMem_verts_iff K_cur _).mpr ⟨t, ht_cur, by simp [spbTriVertSet]⟩))
                dsimp only [fExp]; rw [hρ1, hρ2, hμ1]
              · have hl := hLink_single hDist.2.1 hDist.1.symm
                  (Or.inr (Or.inr rfl) : t = (t.2.1, t.2.2, t.1) ∨ _)
                rw [hl, List.flatMap_cons, List.flatMap_nil, List.append_nil]
                have hρ1 : ρ t.2.2 = t.2.2 := hρ_miss _ (hNoPair _ (by simp [spbTriVertSet]))
                have hρ2 : ρ t.1 = t.1 := hρ_miss _ (hNoPair _ (by simp [spbTriVertSet]))
                have hμ1 : μ t.2.2 = none := hμ_not_a _ (fun ha => hDisj_A_V _ ha
                  ((hMem_verts_iff K_cur _).mpr ⟨t, ht_cur, by simp [spbTriVertSet]⟩))
                dsimp only [fExp]; rw [hρ1, hρ2, hμ1]
              · have hl := hLink_single hDist.2.2 hDist.2.1.symm
                  (Or.inr (Or.inl rfl) : t = (t.2.2, t.1, t.2.1) ∨ _)
                rw [hl, List.flatMap_cons, List.flatMap_nil, List.append_nil]
                have hρ1 : ρ t.1 = t.1 := hρ_miss _ (hNoPair _ (by simp [spbTriVertSet]))
                have hρ2 : ρ t.2.1 = t.2.1 := hρ_miss _ (hNoPair _ (by simp [spbTriVertSet]))
                have hμ1 : μ t.1 = none := hμ_not_a _ (fun ha => hDisj_A_V _ ha
                  ((hMem_verts_iff K_cur _).mpr ⟨t, ht_cur, by simp [spbTriVertSet]⟩))
                dsimp only [fExp]; rw [hρ1, hρ2, hμ1]
            · rw [hLink_empty [t] v (fun _ h => by simp at h; subst h; exact hvt)]
              simp

          have hCyc_local : ∀ m : Fin M,
              (annLinkArrows (pcsOf m) v).Perm ((annLinkArrows [τAt m] v).flatMap fExp) := by
            intro m
            let q := nxt m
            obtain ⟨hlo_m, hhi_m, hCases_m, _⟩ := hStep m
            obtain ⟨hlo_q, hhi_q, _, _⟩ := hStep q
            have hv_ne_em2 : v ≠ (eAt m).2 := fun h => by subst h; linarith
            have hv_ne_eq2 : v ≠ (eAt q).2 := fun h => by subst h; linarith
            have hv_ne_am : v ≠ aAt m := fun h => hv_not_a (h ▸ haAt_mem m)
            have hv_ne_aq : v ≠ aAt q := fun h => hv_not_a (h ▸ haAt_mem q)
            have hv_ne_bm : v ≠ bAt m := fun h => hv_not_b (h ▸ hbAt_mem m)
            have hv_ne_bq : v ≠ bAt q := fun h => hv_not_b (h ▸ hbAt_mem q)
            dsimp only [pcsOf, spbExPieceAt]
            rw [← haAt_eq m, ← haAt_eq q, ← hbAt_eq m, ← hbAt_eq q]
            rcases hCases_m with ⟨heq1, _, hτ⟩ | ⟨hne1, heq2, hτ⟩
            · rw [hIfPos heq1]
              have h2_empty : annLinkArrows [(bAt m, (eAt m).2, (eAt q).2)] v = [] :=
                hLink_none hv_ne_bm hv_ne_em2 hv_ne_eq2
              have h3_empty : annLinkArrows [(bAt m, (eAt q).2, bAt q)] v = [] :=
                hLink_none hv_ne_bm hv_ne_eq2 hv_ne_bq
              by_cases hv_em1 : v = (eAt m).1
              · have hl_tau : annLinkArrows [τAt m] v = [((eAt m).2, (eAt q).2)] := by
                  subst hv_em1; exact hLink_single hv_ne_em2 hv_ne_eq2 hτ
                have hl_pcs : annLinkArrows
                    [((eAt m).1, aAt m, aAt q), (bAt m, (eAt m).2, (eAt q).2),
                     (bAt m, (eAt q).2, bAt q)] v = [(aAt m, aAt q)] := by
                  rw [hLink_eq_flat]; simp only [List.flatMap_cons, List.flatMap_nil,
                    h2_empty, h3_empty, List.append_nil]
                  subst hv_em1; exact hLink_single hv_ne_am hv_ne_aq (Or.inl rfl)
                rw [hl_pcs, hl_tau, List.flatMap_cons, List.flatMap_nil, List.append_nil]
                have hρ1 : ρ (eAt m).2 = aAt m :=
                  hρ_hit m _ (Prod.ext hv_em1.symm rfl)
                have hρ2 : ρ (eAt q).2 = aAt q :=
                  hρ_hit q _ (Prod.ext (hv_em1.trans heq1).symm rfl)
                have hμ1 : μ (aAt m) = none := hμ_miss_eq m heq1
                dsimp only [fExp]; rw [hρ1, hρ2, hμ1]
              · have hl_tau : annLinkArrows [τAt m] v = [] := by
                  rcases hτ with h | h | h <;> rw [h]
                  · exact hLink_none hv_em1 hv_ne_em2 hv_ne_eq2
                  · exact hLink_none hv_ne_em2 hv_ne_eq2 hv_em1
                  · exact hLink_none hv_ne_eq2 hv_em1 hv_ne_em2
                have hl_pcs : annLinkArrows
                    [((eAt m).1, aAt m, aAt q), (bAt m, (eAt m).2, (eAt q).2),
                     (bAt m, (eAt q).2, bAt q)] v = [] := by
                  rw [hLink_eq_flat]; simp [hLink_none hv_em1 hv_ne_am hv_ne_aq, h2_empty, h3_empty]
                rw [hl_pcs, hl_tau]; simp
            · rw [hIfNeg hne1]
              have h1_empty : annLinkArrows [((eAt m).2, bAt q, bAt m)] v = [] :=
                hLink_none hv_ne_em2 hv_ne_bq hv_ne_bm
              by_cases hv_eq1 : v = (eAt q).1
              · 
                have hv_ne_em1 : v ≠ (eAt m).1 := fun h => hne1 (h.symm.trans hv_eq1)
                have hl_tau : annLinkArrows [τAt m] v = [((eAt m).1, (eAt m).2)] := by
                  refine hLink_single hv_ne_em1 hv_ne_em2 ?_
                  rcases hτ with h | h | h
                  · exact Or.inr (Or.inr (by rwa [← hv_eq1] at h))
                  · exact Or.inl (by rwa [← hv_eq1] at h)
                  · exact Or.inr (Or.inl (by rwa [← hv_eq1] at h))
                have hl_pcs : annLinkArrows [((eAt m).2, bAt q, bAt m),
                    (aAt q, (eAt q).1, (eAt m).1), (aAt q, (eAt m).1, aAt m)] v =
                    [((eAt m).1, aAt q)] := by
                  rw [hLink_eq_flat]
                  have h2_eq : annLinkArrows [(aAt q, (eAt q).1, (eAt m).1)] v =
                      [((eAt m).1, aAt q)] := by
                    rw [← hv_eq1]
                    exact hLink_single hv_ne_em1 hv_ne_aq (Or.inr (Or.inr rfl))
                  have h3_eq : annLinkArrows [(aAt q, (eAt m).1, aAt m)] v = [] :=
                    hLink_none hv_ne_aq hv_ne_em1 hv_ne_am
                  simp [h1_empty, h2_eq, h3_eq]
                rw [hl_pcs, hl_tau, List.flatMap_cons, List.flatMap_nil, List.append_nil]
                have hρ1 : ρ (eAt m).1 = (eAt m).1 := by
                  apply hρ_miss; intro k hk
                  have hk_hi := (hStep k).2.1
                  rw [hk] at hk_hi; dsimp only at hk_hi; linarith
                have hρ2 : ρ (eAt m).2 = aAt q :=
                  hρ_hit q _ (Prod.ext hv_eq1.symm heq2.symm)
                have hμ1 : μ (eAt m).1 = none :=
                  hμ_not_a _ (fun ha => hDisj_A_V _ ha (heAt_in_Vcur m).1)
                dsimp only [fExp]; rw [hρ1, hρ2, hμ1]
              · by_cases hv_em1 : v = (eAt m).1
                · 
                  have hl_tau : annLinkArrows [τAt m] v = [((eAt m).2, (eAt q).1)] := by
                    refine hLink_single hv_ne_em2 hv_eq1 ?_
                    rcases hτ with h | h | h
                    · exact Or.inr (Or.inl (by rwa [← hv_em1] at h))
                    · exact Or.inr (Or.inr (by rwa [← hv_em1] at h))
                    · exact Or.inl (by rwa [← hv_em1] at h)
                  have hl_pcs : annLinkArrows [((eAt m).2, bAt q, bAt m),
                      (aAt q, (eAt q).1, (eAt m).1), (aAt q, (eAt m).1, aAt m)] v =
                      [(aAt q, (eAt q).1), (aAt m, aAt q)] := by
                    rw [hLink_eq_flat]
                    have h2_eq : annLinkArrows [(aAt q, (eAt q).1, (eAt m).1)] v =
                        [(aAt q, (eAt q).1)] := by
                      rw [← hv_em1]
                      exact hLink_single hv_ne_aq hv_eq1 (Or.inr (Or.inl rfl))
                    have h3_eq : annLinkArrows [(aAt q, (eAt m).1, aAt m)] v =
                        [(aAt m, aAt q)] := by
                      rw [← hv_em1]
                      exact hLink_single hv_ne_am hv_ne_aq (Or.inr (Or.inr rfl))
                    simp [h1_empty, h2_eq, h3_eq]
                  rw [hl_pcs, hl_tau, List.flatMap_cons, List.flatMap_nil, List.append_nil]
                  have hρ1 : ρ (eAt m).2 = aAt m := hρ_hit m _ (Prod.ext hv_em1.symm rfl)
                  have hρ2 : ρ (eAt q).1 = (eAt q).1 := by
                    apply hρ_miss; intro k hk
                    have hk_hi := (hStep k).2.1
                    rw [hk] at hk_hi; dsimp only at hk_hi; linarith
                  have hμ1 : μ (aAt m) = some (aAt q) := hμ_hit m hne1
                  dsimp only [fExp]; rw [hρ1, hρ2, hμ1]
                  exact List.Perm.swap _ _ []
                · 
                  have hl_tau : annLinkArrows [τAt m] v = [] := by
                    rcases hτ with h | h | h <;> rw [h]
                    · exact hLink_none hv_ne_em2 hv_eq1 hv_em1
                    · exact hLink_none hv_eq1 hv_em1 hv_ne_em2
                    · exact hLink_none hv_em1 hv_ne_em2 hv_eq1
                  have hl_pcs : annLinkArrows [((eAt m).2, bAt q, bAt m),
                      (aAt q, (eAt q).1, (eAt m).1), (aAt q, (eAt m).1, aAt m)] v = [] := by
                    rw [hLink_eq_flat]
                    simp [h1_empty, hLink_none hv_ne_aq hv_eq1 hv_em1,
                      hLink_none hv_ne_aq hv_em1 hv_ne_am]
                  rw [hl_pcs, hl_tau]; simp

          have hArrows_perm :
              (annLinkArrows K_rem v).Perm ((annLinkArrows K_cur v).flatMap fExp) := by
            have hL_rem : annLinkArrows K_rem v =
                annLinkArrows K_keep v ++ (List.finRange M).flatMap (fun m => annLinkArrows (pcsOf m) v) := by
              rw [hKrem_def, hLink_append, hLink_flatMap]
            have hL_keep_exp : (annLinkArrows K_keep v).Perm
                ((annLinkArrows K_keep v).flatMap fExp) := by
              rw [hLink_eq_flat K_keep v, hFlatFlat]
              exact List.Perm.flatMap_left K_keep hKeep_local
            have hL_cyc_exp : ((List.finRange M).flatMap (fun m => annLinkArrows (pcsOf m) v)).Perm
                ((annLinkArrows cyc_tris v).flatMap fExp) := by
              rw [hCyc_eq_map, hLink_eq_flat ((List.finRange M).map τAt) v,
                List.flatMap_map, hFlatFlat]
              exact List.Perm.flatMap_left (List.finRange M) (fun m _ => hCyc_local m)
            have hL_cur_split : ((annLinkArrows K_cur v).flatMap fExp).Perm
                ((annLinkArrows K_keep v).flatMap fExp ++ (annLinkArrows cyc_tris v).flatMap fExp) := by
              rw [← List.flatMap_append, ← hLink_append]
              exact List.Perm.flatMap_right fExp (hKcur_perm.filterMap _)
            rw [hL_rem]
            exact (List.Perm.append hL_keep_exp hL_cyc_exp).trans hL_cur_split.symm

          refine hAbstractFan (annLinkArrows K_cur v) (annLinkArrows K_rem v) v ρ μ
            hFan_cur hArrows_perm ?_ ?_ ?_ ?_
          · 
            rintro u₁ ⟨e₁, he₁, h1⟩ u₂ ⟨e₂, he₂, h2⟩ hEq
            have hu₁_V : u₁ ∈ annSurfVerts K_cur := by
              rcases h1 with rfl | rfl
              · exact (hArrow_verts_cur he₁).1
              · exact (hArrow_verts_cur he₁).2.1
            have hu₂_V : u₂ ∈ annSurfVerts K_cur := by
              rcases h2 with rfl | rfl
              · exact (hArrow_verts_cur he₂).1
              · exact (hArrow_verts_cur he₂).2.1
            by_cases hx1 : ∃ k₁ : Fin M, eAt k₁ = (v, u₁)
            · rcases hx1 with ⟨k₁, hk₁⟩
              rw [hρ_hit k₁ u₁ hk₁] at hEq
              by_cases hx2 : ∃ k₂ : Fin M, eAt k₂ = (v, u₂)
              · rcases hx2 with ⟨k₂, hk₂⟩
                rw [hρ_hit k₂ u₂ hk₂] at hEq
                have hk_eq : k₁ = k₂ := hInj_aAt hEq
                subst hk_eq
                exact congrArg Prod.snd (hk₁.symm.trans hk₂)
              · push_neg at hx2
                rw [hρ_miss u₂ hx2] at hEq
                exact False.elim (hDisj_A_V _ (hEq ▸ haAt_mem k₁) hu₂_V)
            · push_neg at hx1
              rw [hρ_miss u₁ hx1] at hEq
              by_cases hx2 : ∃ k₂ : Fin M, eAt k₂ = (v, u₂)
              · rcases hx2 with ⟨k₂, hk₂⟩
                rw [hρ_hit k₂ u₂ hk₂] at hEq
                exact False.elim (hDisj_A_V _ (hEq.symm ▸ haAt_mem k₂) hu₁_V)
              · push_neg at hx2
                rwa [hρ_miss u₂ hx2] at hEq
          · 
            intro e he
            obtain ⟨he1V, he2V, he1v, he2v⟩ := hArrow_verts_cur he
            have hNeV : ∀ u : R3, u ≠ v → ρ u ≠ v := by
              intro u huv hEq
              dsimp only [ρ] at hEq
              split_ifs at hEq with hex
              · exact hv_not_a (hEq ▸ haAt_mem _)
              · exact huv hEq
            exact ⟨hNeV e.1 he1v, hNeV e.2 he2v⟩
          · 
            intro e he w hμw
            obtain ⟨he1V, _, _, _⟩ := hArrow_verts_cur he
            dsimp only [μ] at hμw
            split_ifs at hμw with hex
            have hSome : aAt (nxt (Classical.choose hex)) = w := Option.some.inj hμw
            subst hSome
            let m := Classical.choose hex
            obtain ⟨hρ_am, hne_m⟩ : ρ e.1 = aAt m ∧ (eAt m).1 ≠ (eAt (nxt m)).1 :=
              Classical.choose_spec hex
            have hm_v : (eAt m).1 = v := by
              dsimp only [ρ] at hρ_am
              split_ifs at hρ_am with hex_k
              · have hk_eq : Classical.choose hex_k = m := hInj_aAt hρ_am
                have hk_sp := Classical.choose_spec hex_k
                rw [hk_eq] at hk_sp
                exact congrArg Prod.fst hk_sp
              · exact False.elim (hDisj_A_V _ (hρ_am ▸ haAt_mem m) he1V)
            have hv_ne_nxt : v ≠ (eAt (nxt m)).1 := hm_v ▸ hne_m
            refine ⟨fun hEq => hv_not_a (hEq ▸ haAt_mem (nxt m)), fun e' he' => ?_⟩
            obtain ⟨he'1V, he'2V, _, _⟩ := hArrow_verts_cur he'
            have hNotRho : ∀ u ∈ annSurfVerts K_cur, aAt (nxt m) ≠ ρ u := by
              intro u huV hEq
              dsimp only [ρ] at hEq
              split_ifs at hEq with hex_u
              · have hk_eq : nxt m = Classical.choose hex_u := hInj_aAt hEq
                have hk_sp := Classical.choose_spec hex_u
                rw [← hk_eq] at hk_sp
                exact hv_ne_nxt (congrArg Prod.fst hk_sp).symm
              · exact hDisj_A_V _ (hEq ▸ haAt_mem (nxt m)) huV
            exact ⟨hNotRho e'.1 he'1V, hNotRho e'.2 he'2V⟩
          · 
            intro u₁ u₂ w h1 h2
            dsimp only [μ] at h1 h2
            split_ifs at h1 with hex1
            split_ifs at h2 with hex2
            have hw1 : aAt (nxt (Classical.choose hex1)) = w := Option.some.inj h1
            have hw2 : aAt (nxt (Classical.choose hex2)) = w := Option.some.inj h2
            have hm_eq : Classical.choose hex1 = Classical.choose hex2 :=
              hInj_nxt (hInj_aAt (hw1.trans hw2.symm))
            rw [(Classical.choose_spec hex1).1, (Classical.choose_spec hex2).1, hm_eq]

        · 
          let ρ : R3 → R3 := fun u =>
            if h : ∃ k : Fin M, eAt k = (u, v) then bAt (Classical.choose h) else u
          let μ : R3 → Option R3 := fun u₁ =>
            if h : ∃ m : Fin M, u₁ = bAt (nxt m) ∧ (eAt m).1 = (eAt (nxt m)).1 then
              some (bAt (Classical.choose h))
            else none
          let fExp : R3 × R3 → List (R3 × R3) := fun e =>
            match μ (ρ e.1) with
            | some w => [(ρ e.1, w), (w, ρ e.2)]
            | none => [(ρ e.1, ρ e.2)]

          have hρ_hit : ∀ (k : Fin M) (u : R3), eAt k = (u, v) → ρ u = bAt k := by
            intro k u hk
            have hex : ∃ k' : Fin M, eAt k' = (u, v) := ⟨k, hk⟩
            dsimp only [ρ]; rw [dif_pos hex]
            exact congrArg bAt (hInj_eAt ((Classical.choose_spec hex).trans hk.symm))
          have hρ_miss : ∀ u : R3, (∀ k : Fin M, eAt k ≠ (u, v)) → ρ u = u := by
            intro u hno
            have hnot : ¬ ∃ k : Fin M, eAt k = (u, v) := fun ⟨k, hk⟩ => hno k hk
            dsimp only [ρ]; exact dif_neg hnot

          have hμ_hit : ∀ m : Fin M, (eAt m).1 = (eAt (nxt m)).1 →
              μ (bAt (nxt m)) = some (bAt m) := by
            intro m heq
            have hex : ∃ m' : Fin M, bAt (nxt m) = bAt (nxt m') ∧ (eAt m').1 = (eAt (nxt m')).1 :=
              ⟨m, rfl, heq⟩
            dsimp only [μ]; rw [dif_pos hex]
            have hm_eq : Classical.choose hex = m :=
              (hInj_nxt (hInj_bAt (Classical.choose_spec hex).1)).symm
            rw [hm_eq]
          have hμ_miss_ne : ∀ m : Fin M, (eAt m).1 ≠ (eAt (nxt m)).1 →
              μ (bAt (nxt m)) = none := by
            intro m hne
            have hnot : ¬ ∃ m' : Fin M,
                bAt (nxt m) = bAt (nxt m') ∧ (eAt m').1 = (eAt (nxt m')).1 := by
              rintro ⟨m', hm', heq'⟩
              have := hInj_nxt (hInj_bAt hm'); subst this; exact hne heq'
            dsimp only [μ]; exact dif_neg hnot
          have hμ_not_b : ∀ u₁ : R3, u₁ ∉ b_list → μ u₁ = none := by
            intro u₁ hnb
            have hnot : ¬ ∃ m : Fin M, u₁ = bAt (nxt m) ∧ (eAt m).1 = (eAt (nxt m)).1 := by
              rintro ⟨m, rfl, _⟩; exact hnb (hbAt_mem (nxt m))
            dsimp only [μ]; exact dif_neg hnot

          have hKeep_local : ∀ t ∈ K_keep,
              (annLinkArrows [t] v).Perm ((annLinkArrows [t] v).flatMap fExp) := by
            intro t ht
            obtain ⟨ht_cur, ht_dec⟩ := List.mem_filter.mp ht
            have ht_not_cyc : t ∉ cyc_tris :=
              (@decide_eq_true_iff _ (Classical.propDecidable _)).mp ht_dec
            have hDist := hTriDist (hNC_cur t ht_cur)
            by_cases hvt : v ∈ spbTriVertSet t
            · have hNoPair : ∀ x ∈ spbTriVertSet t, ∀ k : Fin M, eAt k ≠ (x, v) := by
                intro x hx k hk
                apply (hStep k).2.2.2 t ht_cur ht_not_cyc
                rw [hk]; intro z hz
                rcases Set.mem_insert_iff.mp hz with rfl | hz'
                · exact hx
                · rw [Set.mem_singleton_iff.mp hz']; exact hvt
              simp only [spbTriVertSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hvt
              rcases hvt with rfl | rfl | rfl
              · have hl := hLink_single hDist.1 hDist.2.2.symm (Or.inl rfl : t = (t.1, t.2.1, t.2.2) ∨ _)
                rw [hl, List.flatMap_cons, List.flatMap_nil, List.append_nil]
                have hρ1 : ρ t.2.1 = t.2.1 := hρ_miss _ (hNoPair _ (by simp [spbTriVertSet]))
                have hρ2 : ρ t.2.2 = t.2.2 := hρ_miss _ (hNoPair _ (by simp [spbTriVertSet]))
                have hμ1 : μ t.2.1 = none := hμ_not_b _ (fun hb => hDisj_B_V _ hb
                  ((hMem_verts_iff K_cur _).mpr ⟨t, ht_cur, by simp [spbTriVertSet]⟩))
                dsimp only [fExp]; rw [hρ1, hρ2, hμ1]
              · have hl := hLink_single hDist.2.1 hDist.1.symm
                  (Or.inr (Or.inr rfl) : t = (t.2.1, t.2.2, t.1) ∨ _)
                rw [hl, List.flatMap_cons, List.flatMap_nil, List.append_nil]
                have hρ1 : ρ t.2.2 = t.2.2 := hρ_miss _ (hNoPair _ (by simp [spbTriVertSet]))
                have hρ2 : ρ t.1 = t.1 := hρ_miss _ (hNoPair _ (by simp [spbTriVertSet]))
                have hμ1 : μ t.2.2 = none := hμ_not_b _ (fun hb => hDisj_B_V _ hb
                  ((hMem_verts_iff K_cur _).mpr ⟨t, ht_cur, by simp [spbTriVertSet]⟩))
                dsimp only [fExp]; rw [hρ1, hρ2, hμ1]
              · have hl := hLink_single hDist.2.2 hDist.2.1.symm
                  (Or.inr (Or.inl rfl) : t = (t.2.2, t.1, t.2.1) ∨ _)
                rw [hl, List.flatMap_cons, List.flatMap_nil, List.append_nil]
                have hρ1 : ρ t.1 = t.1 := hρ_miss _ (hNoPair _ (by simp [spbTriVertSet]))
                have hρ2 : ρ t.2.1 = t.2.1 := hρ_miss _ (hNoPair _ (by simp [spbTriVertSet]))
                have hμ1 : μ t.1 = none := hμ_not_b _ (fun hb => hDisj_B_V _ hb
                  ((hMem_verts_iff K_cur _).mpr ⟨t, ht_cur, by simp [spbTriVertSet]⟩))
                dsimp only [fExp]; rw [hρ1, hρ2, hμ1]
            · rw [hLink_empty [t] v (fun _ h => by simp at h; subst h; exact hvt)]
              simp

          have hCyc_local : ∀ m : Fin M,
              (annLinkArrows (pcsOf m) v).Perm ((annLinkArrows [τAt m] v).flatMap fExp) := by
            intro m
            let q := nxt m
            obtain ⟨hlo_m, hhi_m, hCases_m, _⟩ := hStep m
            obtain ⟨hlo_q, hhi_q, _, _⟩ := hStep q
            have hv_ne_em1 : v ≠ (eAt m).1 := fun h => by subst h; linarith
            have hv_ne_eq1 : v ≠ (eAt q).1 := fun h => by subst h; linarith
            have hv_ne_am : v ≠ aAt m := fun h => hv_not_a (h ▸ haAt_mem m)
            have hv_ne_aq : v ≠ aAt q := fun h => hv_not_a (h ▸ haAt_mem q)
            have hv_ne_bm : v ≠ bAt m := fun h => hv_not_b (h ▸ hbAt_mem m)
            have hv_ne_bq : v ≠ bAt q := fun h => hv_not_b (h ▸ hbAt_mem q)
            dsimp only [pcsOf, spbExPieceAt]
            rw [← haAt_eq m, ← haAt_eq q, ← hbAt_eq m, ← hbAt_eq q]
            rcases hCases_m with ⟨heq1, hne2, hτ⟩ | ⟨hne1, heq2, hτ⟩
            · rw [hIfPos heq1]
              have h1_empty : annLinkArrows [((eAt m).1, aAt m, aAt q)] v = [] :=
                hLink_none hv_ne_em1 hv_ne_am hv_ne_aq
              by_cases hv_em2 : v = (eAt m).2
              · 
                have hv_ne_eq2 : v ≠ (eAt q).2 := hv_em2 ▸ hne2
                have hl_tau : annLinkArrows [τAt m] v = [((eAt q).2, (eAt m).1)] := by
                  refine hLink_single hv_ne_eq2 hv_ne_em1 ?_
                  rcases hτ with h | h | h
                  · exact Or.inr (Or.inr (by rwa [← hv_em2] at h))
                  · exact Or.inl (by rwa [← hv_em2] at h)
                  · exact Or.inr (Or.inl (by rwa [← hv_em2] at h))
                have hl_pcs : annLinkArrows [((eAt m).1, aAt m, aAt q),
                    (bAt m, (eAt m).2, (eAt q).2), (bAt m, (eAt q).2, bAt q)] v =
                    [((eAt q).2, bAt m)] := by
                  rw [hLink_eq_flat]
                  have h2_eq : annLinkArrows [(bAt m, (eAt m).2, (eAt q).2)] v =
                      [((eAt q).2, bAt m)] := by
                    rw [← hv_em2]
                    exact hLink_single hv_ne_eq2 hv_ne_bm (Or.inr (Or.inr rfl))
                  have h3_eq : annLinkArrows [(bAt m, (eAt q).2, bAt q)] v = [] :=
                    hLink_none hv_ne_bm hv_ne_eq2 hv_ne_bq
                  simp [h1_empty, h2_eq, h3_eq]
                rw [hl_pcs, hl_tau, List.flatMap_cons, List.flatMap_nil, List.append_nil]
                have hρ1 : ρ (eAt q).2 = (eAt q).2 := by
                  apply hρ_miss; intro k hk
                  have hk_lo := (hStep k).1
                  rw [hk] at hk_lo; dsimp only at hk_lo; linarith
                have hρ2 : ρ (eAt m).1 = bAt m := hρ_hit m _ (Prod.ext rfl hv_em2.symm)
                have hμ1 : μ (eAt q).2 = none :=
                  hμ_not_b _ (fun hb => hDisj_B_V _ hb (heAt_in_Vcur q).2)
                dsimp only [fExp]; rw [hρ1, hρ2, hμ1]
              · by_cases hv_eq2 : v = (eAt q).2
                · 
                  have hl_tau : annLinkArrows [τAt m] v = [((eAt m).1, (eAt m).2)] := by
                    refine hLink_single hv_ne_em1 hv_em2 ?_
                    rcases hτ with h | h | h
                    · exact Or.inr (Or.inl (by rwa [← hv_eq2] at h))
                    · exact Or.inr (Or.inr (by rwa [← hv_eq2] at h))
                    · exact Or.inl (by rwa [← hv_eq2] at h)
                  have hl_pcs : annLinkArrows [((eAt m).1, aAt m, aAt q),
                      (bAt m, (eAt m).2, (eAt q).2), (bAt m, (eAt q).2, bAt q)] v =
                      [(bAt m, (eAt m).2), (bAt q, bAt m)] := by
                    rw [hLink_eq_flat]
                    have h2_eq : annLinkArrows [(bAt m, (eAt m).2, (eAt q).2)] v =
                        [(bAt m, (eAt m).2)] := by
                      rw [← hv_eq2]
                      exact hLink_single hv_ne_bm hv_em2 (Or.inr (Or.inl rfl))
                    have h3_eq : annLinkArrows [(bAt m, (eAt q).2, bAt q)] v =
                        [(bAt q, bAt m)] := by
                      rw [← hv_eq2]
                      exact hLink_single hv_ne_bq hv_ne_bm (Or.inr (Or.inr rfl))
                    simp [h1_empty, h2_eq, h3_eq]
                  rw [hl_pcs, hl_tau, List.flatMap_cons, List.flatMap_nil, List.append_nil]
                  have hρ1 : ρ (eAt m).1 = bAt q :=
                    hρ_hit q _ (Prod.ext heq1.symm hv_eq2.symm)
                  have hρ2 : ρ (eAt m).2 = (eAt m).2 := by
                    apply hρ_miss; intro k hk
                    have hk_lo := (hStep k).1
                    rw [hk] at hk_lo; dsimp only at hk_lo; linarith
                  have hμ1 : μ (bAt q) = some (bAt m) := hμ_hit m heq1
                  dsimp only [fExp]; rw [hρ1, hρ2, hμ1]
                  exact List.Perm.swap _ _ []
                · 
                  have hl_tau : annLinkArrows [τAt m] v = [] := by
                    rcases hτ with h | h | h <;> rw [h]
                    · exact hLink_none hv_ne_em1 hv_em2 hv_eq2
                    · exact hLink_none hv_em2 hv_eq2 hv_ne_em1
                    · exact hLink_none hv_eq2 hv_ne_em1 hv_em2
                  have hl_pcs : annLinkArrows [((eAt m).1, aAt m, aAt q),
                      (bAt m, (eAt m).2, (eAt q).2), (bAt m, (eAt q).2, bAt q)] v = [] := by
                    rw [hLink_eq_flat]
                    simp [h1_empty, hLink_none hv_ne_bm hv_em2 hv_eq2,
                      hLink_none hv_ne_bm hv_eq2 hv_ne_bq]
                  rw [hl_pcs, hl_tau]; simp
            · 
              rw [hIfNeg hne1]
              have h2_empty : annLinkArrows [(aAt q, (eAt q).1, (eAt m).1)] v = [] :=
                hLink_none hv_ne_aq hv_ne_eq1 hv_ne_em1
              have h3_empty : annLinkArrows [(aAt q, (eAt m).1, aAt m)] v = [] :=
                hLink_none hv_ne_aq hv_ne_em1 hv_ne_am
              by_cases hv_em2 : v = (eAt m).2
              · have hl_tau : annLinkArrows [τAt m] v = [((eAt q).1, (eAt m).1)] := by
                  subst hv_em2; exact hLink_single hv_ne_eq1 hv_ne_em1 hτ
                have hl_pcs : annLinkArrows [((eAt m).2, bAt q, bAt m),
                    (aAt q, (eAt q).1, (eAt m).1), (aAt q, (eAt m).1, aAt m)] v =
                    [(bAt q, bAt m)] := by
                  rw [hLink_eq_flat]
                  simp only [List.flatMap_cons, List.flatMap_nil, h2_empty, h3_empty,
                    List.append_nil]
                  subst hv_em2; exact hLink_single hv_ne_bq hv_ne_bm (Or.inl rfl)
                rw [hl_pcs, hl_tau, List.flatMap_cons, List.flatMap_nil, List.append_nil]
                have hρ1 : ρ (eAt q).1 = bAt q :=
                  hρ_hit q _ (Prod.ext rfl (hv_em2.trans heq2).symm)
                have hρ2 : ρ (eAt m).1 = bAt m := hρ_hit m _ (Prod.ext rfl hv_em2.symm)
                have hμ1 : μ (bAt q) = none := hμ_miss_ne m hne1
                dsimp only [fExp]; rw [hρ1, hρ2, hμ1]
              · have hl_tau : annLinkArrows [τAt m] v = [] := by
                  rcases hτ with h | h | h <;> rw [h]
                  · exact hLink_none hv_em2 hv_ne_eq1 hv_ne_em1
                  · exact hLink_none hv_ne_eq1 hv_ne_em1 hv_em2
                  · exact hLink_none hv_ne_em1 hv_em2 hv_ne_eq1
                have hl_pcs : annLinkArrows [((eAt m).2, bAt q, bAt m),
                    (aAt q, (eAt q).1, (eAt m).1), (aAt q, (eAt m).1, aAt m)] v = [] := by
                  rw [hLink_eq_flat]
                  simp [hLink_none hv_em2 hv_ne_bq hv_ne_bm, h2_empty, h3_empty]
                rw [hl_pcs, hl_tau]; simp

          have hArrows_perm :
              (annLinkArrows K_rem v).Perm ((annLinkArrows K_cur v).flatMap fExp) := by
            have hL_rem : annLinkArrows K_rem v =
                annLinkArrows K_keep v ++ (List.finRange M).flatMap (fun m => annLinkArrows (pcsOf m) v) := by
              rw [hKrem_def, hLink_append, hLink_flatMap]
            have hL_keep_exp : (annLinkArrows K_keep v).Perm
                ((annLinkArrows K_keep v).flatMap fExp) := by
              rw [hLink_eq_flat K_keep v, hFlatFlat]
              exact List.Perm.flatMap_left K_keep hKeep_local
            have hL_cyc_exp : ((List.finRange M).flatMap (fun m => annLinkArrows (pcsOf m) v)).Perm
                ((annLinkArrows cyc_tris v).flatMap fExp) := by
              rw [hCyc_eq_map, hLink_eq_flat ((List.finRange M).map τAt) v,
                List.flatMap_map, hFlatFlat]
              exact List.Perm.flatMap_left (List.finRange M) (fun m _ => hCyc_local m)
            have hL_cur_split : ((annLinkArrows K_cur v).flatMap fExp).Perm
                ((annLinkArrows K_keep v).flatMap fExp ++ (annLinkArrows cyc_tris v).flatMap fExp) := by
              rw [← List.flatMap_append, ← hLink_append]
              exact List.Perm.flatMap_right fExp (hKcur_perm.filterMap _)
            rw [hL_rem]
            exact (List.Perm.append hL_keep_exp hL_cyc_exp).trans hL_cur_split.symm

          refine hAbstractFan (annLinkArrows K_cur v) (annLinkArrows K_rem v) v ρ μ
            hFan_cur hArrows_perm ?_ ?_ ?_ ?_
          · 
            rintro u₁ ⟨e₁, he₁, h1⟩ u₂ ⟨e₂, he₂, h2⟩ hEq
            have hu₁_V : u₁ ∈ annSurfVerts K_cur := by
              rcases h1 with rfl | rfl
              · exact (hArrow_verts_cur he₁).1
              · exact (hArrow_verts_cur he₁).2.1
            have hu₂_V : u₂ ∈ annSurfVerts K_cur := by
              rcases h2 with rfl | rfl
              · exact (hArrow_verts_cur he₂).1
              · exact (hArrow_verts_cur he₂).2.1
            by_cases hx1 : ∃ k₁ : Fin M, eAt k₁ = (u₁, v)
            · rcases hx1 with ⟨k₁, hk₁⟩
              rw [hρ_hit k₁ u₁ hk₁] at hEq
              by_cases hx2 : ∃ k₂ : Fin M, eAt k₂ = (u₂, v)
              · rcases hx2 with ⟨k₂, hk₂⟩
                rw [hρ_hit k₂ u₂ hk₂] at hEq
                have hk_eq : k₁ = k₂ := hInj_bAt hEq
                subst hk_eq
                exact congrArg Prod.fst (hk₁.symm.trans hk₂)
              · push_neg at hx2
                rw [hρ_miss u₂ hx2] at hEq
                exact False.elim (hDisj_B_V _ (hEq ▸ hbAt_mem k₁) hu₂_V)
            · push_neg at hx1
              rw [hρ_miss u₁ hx1] at hEq
              by_cases hx2 : ∃ k₂ : Fin M, eAt k₂ = (u₂, v)
              · rcases hx2 with ⟨k₂, hk₂⟩
                rw [hρ_hit k₂ u₂ hk₂] at hEq
                exact False.elim (hDisj_B_V _ (hEq.symm ▸ hbAt_mem k₂) hu₁_V)
              · push_neg at hx2
                rwa [hρ_miss u₂ hx2] at hEq
          · 
            intro e he
            obtain ⟨_, _, he1v, he2v⟩ := hArrow_verts_cur he
            have hNeV : ∀ u : R3, u ≠ v → ρ u ≠ v := by
              intro u huv hEq
              dsimp only [ρ] at hEq
              split_ifs at hEq with hex
              · exact hv_not_b (hEq ▸ hbAt_mem _)
              · exact huv hEq
            exact ⟨hNeV e.1 he1v, hNeV e.2 he2v⟩
          · 
            intro e he w hμw
            obtain ⟨he1V, _, _, _⟩ := hArrow_verts_cur he
            dsimp only [μ] at hμw
            split_ifs at hμw with hex
            have hSome : bAt (Classical.choose hex) = w := Option.some.inj hμw
            subst hSome
            let m := Classical.choose hex
            obtain ⟨hρ_bqm, heq1_m⟩ : ρ e.1 = bAt (nxt m) ∧ (eAt m).1 = (eAt (nxt m)).1 :=
              Classical.choose_spec hex
            have hne2_m : (eAt m).2 ≠ (eAt (nxt m)).2 := by
              rcases (hStep m).2.2.1 with ⟨_, hne2, _⟩ | ⟨hne1, _, _⟩
              · exact hne2
              · exact absurd heq1_m hne1
            have hqm_v : (eAt (nxt m)).2 = v := by
              dsimp only [ρ] at hρ_bqm
              split_ifs at hρ_bqm with hex_k
              · have hk_eq : Classical.choose hex_k = nxt m := hInj_bAt hρ_bqm
                have hk_sp := Classical.choose_spec hex_k
                rw [hk_eq] at hk_sp
                exact congrArg Prod.snd hk_sp
              · exact False.elim (hDisj_B_V _ (hρ_bqm ▸ hbAt_mem (nxt m)) he1V)
            have hv_ne_em2 : v ≠ (eAt m).2 := hqm_v ▸ hne2_m.symm
            refine ⟨fun hEq => hv_not_b (hEq ▸ hbAt_mem m), fun e' he' => ?_⟩
            obtain ⟨he'1V, he'2V, _, _⟩ := hArrow_verts_cur he'
            have hNotRho : ∀ u ∈ annSurfVerts K_cur, bAt m ≠ ρ u := by
              intro u huV hEq
              dsimp only [ρ] at hEq
              split_ifs at hEq with hex_u
              · have hk_eq : m = Classical.choose hex_u := hInj_bAt hEq
                have hk_sp := Classical.choose_spec hex_u
                rw [← hk_eq] at hk_sp
                exact hv_ne_em2 (congrArg Prod.snd hk_sp).symm
              · exact hDisj_B_V _ (hEq ▸ hbAt_mem m) huV
            exact ⟨hNotRho e'.1 he'1V, hNotRho e'.2 he'2V⟩
          · 
            intro u₁ u₂ w h1 h2
            dsimp only [μ] at h1 h2
            split_ifs at h1 with hex1
            split_ifs at h2 with hex2
            have hw1 : bAt (Classical.choose hex1) = w := Option.some.inj h1
            have hw2 : bAt (Classical.choose hex2) = w := Option.some.inj h2
            have hm_eq : Classical.choose hex1 = Classical.choose hex2 :=
              hInj_bAt (hw1.trans hw2.symm)
            rw [(Classical.choose_spec hex1).1, (Classical.choose_spec hex2).1, hm_eq]

      · 
        push_neg at hInCyc
        have hNotIn_eAt : ∀ m : Fin M, v ≠ (eAt m).1 ∧ v ≠ (eAt m).2 := by
          intro m
          have hvm := hInCyc m
          rcases (hStep m).2.2.1 with ⟨_, _, h1 | h2 | h3⟩ | ⟨_, _, h1 | h2 | h3⟩ <;>
            (first | rw [h1] at hvm | rw [h2] at hvm | rw [h3] at hvm) <;>
            exact ⟨fun h => hvm (by simp [spbTriVertSet, h]),
                   fun h => hvm (by simp [spbTriVertSet, h])⟩
        have hCyc_empty : annLinkArrows cyc_tris v = [] := by
          apply hLink_empty
          rw [hCyc_eq_map]
          intro t ht
          rcases List.mem_map.mp ht with ⟨m, _, rfl⟩
          exact hInCyc m
        have hKnew_empty : annLinkArrows K_new v = [] := by
          apply hLink_empty
          intro σ hσ
          rcases List.mem_flatMap.mp hσ with ⟨m, _, hσ_m⟩
          dsimp only [pcsOf, spbExPieceAt] at hσ_m
          rw [← haAt_eq m, ← haAt_eq (nxt m), ← hbAt_eq m, ← hbAt_eq (nxt m)] at hσ_m
          intro hv_σ
          split_ifs at hσ_m with hdec <;>
            (rw [hMem3] at hσ_m;
             rcases hσ_m with rfl | rfl | rfl;
             simp only [spbTriVertSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hv_σ)
          · rcases hv_σ with rfl | rfl | rfl
            · exact (hNotIn_eAt m).1 rfl
            · exact hv_not_a (haAt_mem m)
            · exact hv_not_a (haAt_mem (nxt m))
          · rcases hv_σ with rfl | rfl | rfl
            · exact hv_not_b (hbAt_mem m)
            · exact (hNotIn_eAt m).2 rfl
            · exact (hNotIn_eAt (nxt m)).2 rfl
          · rcases hv_σ with rfl | rfl | rfl
            · exact hv_not_b (hbAt_mem m)
            · exact (hNotIn_eAt (nxt m)).2 rfl
            · exact hv_not_b (hbAt_mem (nxt m))
          · rcases hv_σ with rfl | rfl | rfl
            · exact (hNotIn_eAt m).2 rfl
            · exact hv_not_b (hbAt_mem (nxt m))
            · exact hv_not_b (hbAt_mem m)
          · rcases hv_σ with rfl | rfl | rfl
            · exact hv_not_a (haAt_mem (nxt m))
            · exact (hNotIn_eAt (nxt m)).1 rfl
            · exact (hNotIn_eAt m).1 rfl
          · rcases hv_σ with rfl | rfl | rfl
            · exact hv_not_a (haAt_mem (nxt m))
            · exact (hNotIn_eAt m).1 rfl
            · exact hv_not_a (haAt_mem m)
        have hSame : (annLinkArrows K_rem v).Perm (annLinkArrows K_cur v) := by
          have h1 : annLinkArrows K_rem v = annLinkArrows K_keep v := by
            rw [hKrem_def, hLink_append, hKnew_empty, List.append_nil]
          have h2 : (annLinkArrows K_cur v).Perm (annLinkArrows K_keep v) := by
            have h2a : (annLinkArrows K_cur v).Perm (annLinkArrows (K_keep ++ cyc_tris) v) :=
              hKcur_perm.filterMap _
            rwa [hLink_append, hCyc_empty, List.append_nil] at h2a
          rw [h1]; exact h2.symm
        obtain ⟨us, hnd, hnv, hbr⟩ := hFan_cur
        refine ⟨us, hnd, hnv, ?_⟩
        rcases hbr with ⟨h3, hP⟩ | ⟨h2, hP⟩
        · exact Or.inl ⟨h3, hSame.trans hP⟩
        · exact Or.inr ⟨h2, hSame.trans hP⟩

    · 
      
      
      rcases List.mem_iff_getElem.mp hv_a with ⟨k, hk, rfl⟩
      let m : Fin M := ⟨k, by simpa [a_list, M] using hk⟩
      change IsValidVertexFan (annLinkArrows K_rem (aAt m)) (aAt m)
      let p := prv m
      let q := nxt m
      have hnp_m : nxt p = m := hNxt_prv m
      have hpm : m ≠ p := (hPrv_ne m).symm
      have hqm : aAt m ≠ aAt q := fun h => hNxt_ne m (hInj_aAt h).symm
      have hmp : aAt m ≠ aAt p := fun h => hpm (hInj_aAt h)
      have hqp : aAt q ≠ aAt p := fun h => hNxt_ne_prv m (hInj_aAt h)
      have ham_not_V : aAt m ∉ annSurfVerts K_cur := hDisj_A_V _ (haAt_mem m)
      have ham_not_B : aAt m ∉ b_list := hDisj_A_B _ (haAt_mem m)
      have hKeep_nil : annLinkArrows K_keep (aAt m) = [] := by
        apply hLink_empty
        intro t ht hvt
        exact ham_not_V ((hMem_verts_iff K_cur _).mpr ⟨t, (List.mem_filter.mp ht).1, hvt⟩)
      have hOther_nil : ∀ j ∈ List.finRange M, j ≠ m → j ≠ p →
          annLinkArrows (pcsOf j) (aAt m) = [] := by
        intro j _ hjm hjp
        apply hLink_empty
        intro σ hσ hvt
        have hnj : nxt j ≠ m := fun h => hjp (by dsimp [p]; rw [← h, hPrv_nxt])
        dsimp only [pcsOf, spbExPieceAt] at hσ
        rw [← haAt_eq j, ← haAt_eq (nxt j), ← hbAt_eq j, ← hbAt_eq (nxt j)] at hσ
        split_ifs at hσ with hdec <;>
          rw [hMem3] at hσ <;>
          rcases hσ with rfl | rfl | rfl <;>
          simp only [spbTriVertSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hvt <;>
          rcases hvt with h | h | h
        · exact ham_not_V (h ▸ (heAt_in_Vcur j).1)
        · exact hjm (hInj_aAt h).symm
        · exact hnj (hInj_aAt h).symm
        · exact ham_not_B (h ▸ hbAt_mem j)
        · exact ham_not_V (h ▸ (heAt_in_Vcur j).2)
        · exact ham_not_V (h ▸ (heAt_in_Vcur (nxt j)).2)
        · exact ham_not_B (h ▸ hbAt_mem j)
        · exact ham_not_V (h ▸ (heAt_in_Vcur (nxt j)).2)
        · exact ham_not_B (h ▸ hbAt_mem (nxt j))
        · exact ham_not_V (h ▸ (heAt_in_Vcur j).2)
        · exact ham_not_B (h ▸ hbAt_mem (nxt j))
        · exact ham_not_B (h ▸ hbAt_mem j)
        · exact hnj (hInj_aAt h).symm
        · exact ham_not_V (h ▸ (heAt_in_Vcur (nxt j)).1)
        · exact ham_not_V (h ▸ (heAt_in_Vcur j).1)
        · exact hnj (hInj_aAt h).symm
        · exact ham_not_V (h ▸ (heAt_in_Vcur j).1)
        · exact hjm (hInj_aAt h).symm
      have hTwo : (annLinkArrows K_rem (aAt m)).Perm
          (annLinkArrows (pcsOf m) (aAt m) ++ annLinkArrows (pcsOf p) (aAt m)) := by
        rw [hKrem_def, hLink_append, hKeep_nil, List.nil_append, hLink_flatMap]
        exact hTwoSupp (List.finRange M) (fun j => annLinkArrows (pcsOf j) (aAt m)) m p
          (List.nodup_finRange M) (List.mem_finRange m) (List.mem_finRange p) hpm hOther_nil
      have hAt_m : annLinkArrows (pcsOf m) (aAt m) = [(aAt q, (eAt m).1)] := by
        dsimp only [pcsOf, spbExPieceAt, q]
        rw [← haAt_eq m, ← haAt_eq (nxt m), ← hbAt_eq m, ← hbAt_eq (nxt m)]
        have hne_V1 : aAt m ≠ (eAt m).1 := fun h => ham_not_V (h ▸ (heAt_in_Vcur m).1)
        have hne_Vq1 : aAt m ≠ (eAt (nxt m)).1 := fun h => ham_not_V (h ▸ (heAt_in_Vcur (nxt m)).1)
        have hne_V2 : aAt m ≠ (eAt m).2 := fun h => ham_not_V (h ▸ (heAt_in_Vcur m).2)
        have hne_Vq2 : aAt m ≠ (eAt (nxt m)).2 := fun h => ham_not_V (h ▸ (heAt_in_Vcur (nxt m)).2)
        have hne_bm : aAt m ≠ bAt m := fun h => ham_not_B (h ▸ hbAt_mem m)
        have hne_bq : aAt m ≠ bAt (nxt m) := fun h => ham_not_B (h ▸ hbAt_mem (nxt m))
        have hqm' : aAt m ≠ aAt (nxt m) := hqm
        split_ifs with hdec
        · rw [hLink_eq_flat]
          simp [hLink_single hqm' hne_V1 (Or.inr (Or.inr rfl)),
            hLink_none hne_bm hne_V2 hne_Vq2, hLink_none hne_bm hne_Vq2 hne_bq]
        · rw [hLink_eq_flat]
          simp [hLink_none hne_V2 hne_bq hne_bm, hLink_none hqm' hne_Vq1 hne_V1,
            hLink_single hqm' hne_V1 (Or.inr (Or.inl rfl))]
      
      have hAt_p_def : pcsOf p = spbExPieceAt Ψ_inv t_minus t_plus (eAt p) (eAt m) := by
        dsimp only [pcsOf]; rw [hnp_m]
      rcases (hStep p).2.2.1 with ⟨heq1_p, _, _⟩ | ⟨hne1_p, _, _⟩
      · rw [hnp_m] at heq1_p
        have hAt_p : annLinkArrows (pcsOf p) (aAt m) = [((eAt m).1, aAt p)] := by
          rw [hAt_p_def]; dsimp only [spbExPieceAt]
          rw [hIfPos heq1_p, ← haAt_eq p, ← haAt_eq m, ← hbAt_eq p, ← hbAt_eq m, heq1_p,
            hLink_eq_flat]
          have hne_V1 : aAt m ≠ (eAt m).1 := fun h => ham_not_V (h ▸ (heAt_in_Vcur m).1)
          have hne_Vp2 : aAt m ≠ (eAt p).2 := fun h => ham_not_V (h ▸ (heAt_in_Vcur p).2)
          have hne_Vm2 : aAt m ≠ (eAt m).2 := fun h => ham_not_V (h ▸ (heAt_in_Vcur m).2)
          have hne_bp : aAt m ≠ bAt p := fun h => ham_not_B (h ▸ hbAt_mem p)
          have hne_bm : aAt m ≠ bAt m := fun h => ham_not_B (h ▸ hbAt_mem m)
          simp [hLink_single hne_V1 hmp (Or.inr (Or.inl rfl)),
            hLink_none hne_bp hne_Vp2 hne_Vm2, hLink_none hne_bp hne_Vm2 hne_bm]
        refine ⟨[aAt q, (eAt m).1, aAt p], ?_, ?_, Or.inr ⟨by simp, ?_⟩⟩
        · exact hNodup3
            (fun h => hDisj_A_V _ (h ▸ haAt_mem q) (heAt_in_Vcur m).1)
            hqp
            (fun h => hDisj_A_V _ (h.symm ▸ haAt_mem p) (heAt_in_Vcur m).1)
        · rw [hMem3]; rintro (h | h | h)
          · exact hqm h
          · exact ham_not_V (h ▸ (heAt_in_Vcur m).1)
          · exact hmp h
        · change (annLinkArrows K_rem (aAt m)).Perm (linFanArrows [aAt q, (eAt m).1, aAt p])
          rw [hLin3_eval]; rw [hAt_m, hAt_p] at hTwo; exact hTwo
      · rw [hnp_m] at hne1_p
        have hAt_p : annLinkArrows (pcsOf p) (aAt m) =
            [((eAt m).1, (eAt p).1), ((eAt p).1, aAt p)] := by
          rw [hAt_p_def]; dsimp only [spbExPieceAt]
          rw [hIfNeg hne1_p, ← haAt_eq p, ← haAt_eq m, ← hbAt_eq p, ← hbAt_eq m, hLink_eq_flat]
          have hne_Vm1 : aAt m ≠ (eAt m).1 := fun h => ham_not_V (h ▸ (heAt_in_Vcur m).1)
          have hne_Vp1 : aAt m ≠ (eAt p).1 := fun h => ham_not_V (h ▸ (heAt_in_Vcur p).1)
          have hne_Vp2 : aAt m ≠ (eAt p).2 := fun h => ham_not_V (h ▸ (heAt_in_Vcur p).2)
          have hne_bp : aAt m ≠ bAt p := fun h => ham_not_B (h ▸ hbAt_mem p)
          have hne_bm : aAt m ≠ bAt m := fun h => ham_not_B (h ▸ hbAt_mem m)
          simp [hLink_none hne_Vp2 hne_bm hne_bp,
            hLink_single hne_Vm1 hne_Vp1 (Or.inl rfl),
            hLink_single hne_Vp1 hmp (Or.inl rfl)]
        refine ⟨[aAt q, (eAt m).1, (eAt p).1, aAt p], ?_, ?_, Or.inr ⟨by simp, ?_⟩⟩
        · exact hNodup4
            (fun h => hDisj_A_V _ (h ▸ haAt_mem q) (heAt_in_Vcur m).1)
            (fun h => hDisj_A_V _ (h ▸ haAt_mem q) (heAt_in_Vcur p).1)
            hqp
            hne1_p.symm
            (fun h => hDisj_A_V _ (h.symm ▸ haAt_mem p) (heAt_in_Vcur m).1)
            (fun h => hDisj_A_V _ (h.symm ▸ haAt_mem p) (heAt_in_Vcur p).1)
        · rw [hMem4]; rintro (h | h | h | h)
          · exact hqm h
          · exact ham_not_V (h ▸ (heAt_in_Vcur m).1)
          · exact ham_not_V (h ▸ (heAt_in_Vcur p).1)
          · exact hmp h
        · change (annLinkArrows K_rem (aAt m)).Perm
            (linFanArrows [aAt q, (eAt m).1, (eAt p).1, aAt p])
          rw [hLin4_eval]; rw [hAt_m, hAt_p] at hTwo; exact hTwo

    · 
      
      
      rcases List.mem_iff_getElem.mp hv_b with ⟨k, hk, rfl⟩
      let m : Fin M := ⟨k, by simpa [b_list, M] using hk⟩
      change IsValidVertexFan (annLinkArrows K_rem (bAt m)) (bAt m)
      let p := prv m
      let q := nxt m
      have hnp_m : nxt p = m := hNxt_prv m
      have hpm : p ≠ m := hPrv_ne m
      have hbm_bq : bAt m ≠ bAt q := fun h => hNxt_ne m (hInj_bAt h).symm
      have hbm_bp : bAt m ≠ bAt p := fun h => hpm (hInj_bAt h).symm
      have hbp_bq : bAt p ≠ bAt q := fun h => (hNxt_ne_prv m).symm (hInj_bAt h)
      have hbm_not_V : bAt m ∉ annSurfVerts K_cur := hDisj_B_V _ (hbAt_mem m)
      have hbm_not_A : bAt m ∉ a_list := fun ha => hDisj_A_B _ ha (hbAt_mem m)
      have hKeep_nil : annLinkArrows K_keep (bAt m) = [] := by
        apply hLink_empty
        intro t ht hvt
        exact hbm_not_V ((hMem_verts_iff K_cur _).mpr ⟨t, (List.mem_filter.mp ht).1, hvt⟩)
      have hOther_nil : ∀ j ∈ List.finRange M, j ≠ p → j ≠ m →
          annLinkArrows (pcsOf j) (bAt m) = [] := by
        intro j _ hjp hjm
        apply hLink_empty
        intro σ hσ hvt
        have hnj : nxt j ≠ m := fun h => hjp (by dsimp [p]; rw [← h, hPrv_nxt])
        dsimp only [pcsOf, spbExPieceAt] at hσ
        rw [← haAt_eq j, ← haAt_eq (nxt j), ← hbAt_eq j, ← hbAt_eq (nxt j)] at hσ
        split_ifs at hσ with hdec <;>
          rw [hMem3] at hσ <;>
          rcases hσ with rfl | rfl | rfl <;>
          simp only [spbTriVertSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hvt <;>
          rcases hvt with h | h | h
        · exact hbm_not_V (h ▸ (heAt_in_Vcur j).1)
        · exact hbm_not_A (h ▸ haAt_mem j)
        · exact hbm_not_A (h ▸ haAt_mem (nxt j))
        · exact hjm (hInj_bAt h).symm
        · exact hbm_not_V (h ▸ (heAt_in_Vcur j).2)
        · exact hbm_not_V (h ▸ (heAt_in_Vcur (nxt j)).2)
        · exact hjm (hInj_bAt h).symm
        · exact hbm_not_V (h ▸ (heAt_in_Vcur (nxt j)).2)
        · exact hnj (hInj_bAt h).symm
        · exact hbm_not_V (h ▸ (heAt_in_Vcur j).2)
        · exact hnj (hInj_bAt h).symm
        · exact hjm (hInj_bAt h).symm
        · exact hbm_not_A (h ▸ haAt_mem (nxt j))
        · exact hbm_not_V (h ▸ (heAt_in_Vcur (nxt j)).1)
        · exact hbm_not_V (h ▸ (heAt_in_Vcur j).1)
        · exact hbm_not_A (h ▸ haAt_mem (nxt j))
        · exact hbm_not_V (h ▸ (heAt_in_Vcur j).1)
        · exact hbm_not_A (h ▸ haAt_mem j)
      have hTwo : (annLinkArrows K_rem (bAt m)).Perm
          (annLinkArrows (pcsOf p) (bAt m) ++ annLinkArrows (pcsOf m) (bAt m)) := by
        rw [hKrem_def, hLink_append, hKeep_nil, List.nil_append, hLink_flatMap]
        exact hTwoSupp (List.finRange M) (fun j => annLinkArrows (pcsOf j) (bAt m)) p m
          (List.nodup_finRange M) (List.mem_finRange p) (List.mem_finRange m) hpm hOther_nil
      have hAt_p : annLinkArrows (pcsOf p) (bAt m) = [(bAt p, (eAt m).2)] := by
        have hAt_p_def : pcsOf p = spbExPieceAt Ψ_inv t_minus t_plus (eAt p) (eAt m) := by
          dsimp only [pcsOf]; rw [hnp_m]
        rw [hAt_p_def]
        have hne_Vp1 : bAt m ≠ (eAt p).1 := fun h => hbm_not_V (h ▸ (heAt_in_Vcur p).1)
        have hne_Vm1 : bAt m ≠ (eAt m).1 := fun h => hbm_not_V (h ▸ (heAt_in_Vcur m).1)
        have hne_Vp2 : bAt m ≠ (eAt p).2 := fun h => hbm_not_V (h ▸ (heAt_in_Vcur p).2)
        have hne_Vm2 : bAt m ≠ (eAt m).2 := fun h => hbm_not_V (h ▸ (heAt_in_Vcur m).2)
        have hne_ap : bAt m ≠ aAt p := fun h => hbm_not_A (h ▸ haAt_mem p)
        have hne_am : bAt m ≠ aAt m := fun h => hbm_not_A (h ▸ haAt_mem m)
        rcases (hStep p).2.2.1 with ⟨heq1_p, _, _⟩ | ⟨hne1_p, heq2_p, _⟩
        · rw [hnp_m] at heq1_p
          dsimp only [spbExPieceAt]
          rw [hIfPos heq1_p, ← haAt_eq p, ← haAt_eq m, ← hbAt_eq p, ← hbAt_eq m, hLink_eq_flat]
          simp [hLink_none hne_Vp1 hne_ap hne_am, hLink_none hbm_bp hne_Vp2 hne_Vm2,
            hLink_single hbm_bp hne_Vm2 (Or.inr (Or.inl rfl))]
        · rw [hnp_m] at hne1_p heq2_p
          dsimp only [spbExPieceAt]
          rw [hIfNeg hne1_p, ← haAt_eq p, ← haAt_eq m, ← hbAt_eq p, ← hbAt_eq m, heq2_p, hLink_eq_flat]
          simp [hLink_single hbm_bp hne_Vm2 (Or.inr (Or.inr rfl)),
            hLink_none hne_am hne_Vm1 hne_Vp1, hLink_none hne_am hne_Vp1 hne_ap]
      
      rcases (hStep m).2.2.1 with ⟨heq1_m, hne2_m, _⟩ | ⟨hne1_m, _, _⟩
      · have hAt_m : annLinkArrows (pcsOf m) (bAt m) =
            [((eAt m).2, (eAt q).2), ((eAt q).2, bAt q)] := by
          dsimp only [pcsOf, spbExPieceAt, q]
          rw [hIfPos heq1_m, ← haAt_eq m, ← haAt_eq (nxt m), ← hbAt_eq m, ← hbAt_eq (nxt m),
            hLink_eq_flat]
          have hne_Vm1 : bAt m ≠ (eAt m).1 := fun h => hbm_not_V (h ▸ (heAt_in_Vcur m).1)
          have hne_Vm2 : bAt m ≠ (eAt m).2 := fun h => hbm_not_V (h ▸ (heAt_in_Vcur m).2)
          have hne_Vq2 : bAt m ≠ (eAt (nxt m)).2 := fun h => hbm_not_V (h ▸ (heAt_in_Vcur (nxt m)).2)
          have hne_am : bAt m ≠ aAt m := fun h => hbm_not_A (h ▸ haAt_mem m)
          have hne_aq : bAt m ≠ aAt (nxt m) := fun h => hbm_not_A (h ▸ haAt_mem (nxt m))
          have hbm_bq' : bAt m ≠ bAt (nxt m) := hbm_bq
          simp [hLink_none hne_Vm1 hne_am hne_aq,
            hLink_single hne_Vm2 hne_Vq2 (Or.inl rfl),
            hLink_single hne_Vq2 hbm_bq' (Or.inl rfl)]
        refine ⟨[bAt p, (eAt m).2, (eAt q).2, bAt q], ?_, ?_, Or.inr ⟨by simp, ?_⟩⟩
        · exact hNodup4
            (fun h => hDisj_B_V _ (h ▸ hbAt_mem p) (heAt_in_Vcur m).2)
            (fun h => hDisj_B_V _ (h ▸ hbAt_mem p) (heAt_in_Vcur q).2)
            hbp_bq
            hne2_m
            (fun h => hDisj_B_V _ (h.symm ▸ hbAt_mem q) (heAt_in_Vcur m).2)
            (fun h => hDisj_B_V _ (h.symm ▸ hbAt_mem q) (heAt_in_Vcur q).2)
        · rw [hMem4]; rintro (h | h | h | h)
          · exact hbm_bp h
          · exact hbm_not_V (h ▸ (heAt_in_Vcur m).2)
          · exact hbm_not_V (h ▸ (heAt_in_Vcur q).2)
          · exact hbm_bq h
        · change (annLinkArrows K_rem (bAt m)).Perm
            (linFanArrows [bAt p, (eAt m).2, (eAt q).2, bAt q])
          rw [hLin4_eval]; rw [hAt_p, hAt_m] at hTwo; exact hTwo
      · have hAt_m : annLinkArrows (pcsOf m) (bAt m) = [((eAt m).2, bAt q)] := by
          dsimp only [pcsOf, spbExPieceAt, q]
          rw [hIfNeg hne1_m, ← haAt_eq m, ← haAt_eq (nxt m), ← hbAt_eq m, ← hbAt_eq (nxt m),
            hLink_eq_flat]
          have hne_Vm1 : bAt m ≠ (eAt m).1 := fun h => hbm_not_V (h ▸ (heAt_in_Vcur m).1)
          have hne_Vq1 : bAt m ≠ (eAt (nxt m)).1 := fun h => hbm_not_V (h ▸ (heAt_in_Vcur (nxt m)).1)
          have hne_Vm2 : bAt m ≠ (eAt m).2 := fun h => hbm_not_V (h ▸ (heAt_in_Vcur m).2)
          have hne_am : bAt m ≠ aAt m := fun h => hbm_not_A (h ▸ haAt_mem m)
          have hne_aq : bAt m ≠ aAt (nxt m) := fun h => hbm_not_A (h ▸ haAt_mem (nxt m))
          have hbm_bq' : bAt m ≠ bAt (nxt m) := hbm_bq
          simp [hLink_single hne_Vm2 hbm_bq' (Or.inr (Or.inl rfl)),
            hLink_none hne_aq hne_Vq1 hne_Vm1, hLink_none hne_aq hne_Vm1 hne_am]
        refine ⟨[bAt p, (eAt m).2, bAt q], ?_, ?_, Or.inr ⟨by simp, ?_⟩⟩
        · exact hNodup3
            (fun h => hDisj_B_V _ (h ▸ hbAt_mem p) (heAt_in_Vcur m).2)
            hbp_bq
            (fun h => hDisj_B_V _ (h.symm ▸ hbAt_mem q) (heAt_in_Vcur m).2)
        · rw [hMem3]; rintro (h | h | h)
          · exact hbm_bp h
          · exact hbm_not_V (h ▸ (heAt_in_Vcur m).2)
          · exact hbm_bq h
        · change (annLinkArrows K_rem (bAt m)).Perm (linFanArrows [bAt p, (eAt m).2, bAt q])
          rw [hLin3_eval]; rw [hAt_p, hAt_m] at hTwo; exact hTwo

  exact ⟨hKrem_nd, hDir_rem_nd, hAllFans, hBdry_rem_perm, hVerts_eq, hChi_eq,
    hChord_a, hNoAll_a, hChord_brev, hNoAll_brev⟩


theorem spb_glue_oriented_surf_along_bdry_cycle : ∀ (S₁ S₂ : List AnnTri3) (C : List R3) (B_rest : List (R3 × R3)),
      IsOrientedTriSurf2 S₁ →
      IsOrientedTriSurf2 S₂ →
      3 ≤ C.length →
      C.Nodup →
      (annBdryEdges S₁).Perm (B_rest ++ cycleDirEdges C) →
      (annBdryEdges S₂).Perm (cycleDirEdges C.reverse) →
      {v : R3 | v ∈ annSurfVerts S₁} ∩ {v : R3 | v ∈ annSurfVerts S₂} = {x : R3 | x ∈ C} →
      (∀ e ∈ annDirEdges S₁, e.1 ∈ C → e.2 ∈ C → e ∈ cycleDirEdges C) →
      (∀ t ∈ S₁, ¬ (spbTriVertSet t ⊆ {x : R3 | x ∈ C})) →
      (∀ t₁ ∈ S₁, ∀ t₂ ∈ S₂,
        annTriSet t₁ ∩ annTriSet t₂ =
          convexHull ℝ (spbTriVertSet t₁ ∩ spbTriVertSet t₂)) →
      IsOrientedTriSurf2 (S₁ ++ S₂) ∧
      (annBdryEdges (S₁ ++ S₂)).Perm B_rest ∧
      annNegTwoChi (S₁ ++ S₂) = annNegTwoChi S₁ + annNegTwoChi S₂ ∧
      {v : R3 | v ∈ annSurfVerts (S₁ ++ S₂)} =
        {v : R3 | v ∈ annSurfVerts S₁} ∪ {v : R3 | v ∈ annSurfVerts S₂} :=
by
  intro S₁ S₂ C B_rest hOri₁ hOri₂ hLenC hNdC hBdry₁ hBdry₂ hInterV hChord₁ hNoAllC₁ hCrossConf

  have hGetEq : ∀ {α : Type} (L : List α) {i j : ℕ} (hi : i < L.length) (hj : j < L.length),
      i = j → L[i]'hi = L[j]'hj := by
    rintro α L i j hi hj rfl; rfl

  
  
  
  have hMemVerts : ∀ (K : List AnnTri3) (v : R3),
      v ∈ annSurfVerts K ↔ ∃ t ∈ K, v = t.1 ∨ v = t.2.1 ∨ v = t.2.2 := by
    intro K v
    unfold annSurfVerts
    rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
    simp only [List.mem_cons, List.not_mem_nil, or_false]

  have hVertsUnion : {v : R3 | v ∈ annSurfVerts (S₁ ++ S₂)} =
      {v : R3 | v ∈ annSurfVerts S₁} ∪ {v : R3 | v ∈ annSurfVerts S₂} := by
    ext v
    change v ∈ annSurfVerts (S₁ ++ S₂) ↔ v ∈ annSurfVerts S₁ ∨ v ∈ annSurfVerts S₂
    simp only [hMemVerts, List.mem_append]
    constructor
    · rintro ⟨t, ht | ht, hv⟩
      · exact Or.inl ⟨t, ht, hv⟩
      · exact Or.inr ⟨t, ht, hv⟩
    · rintro (⟨t, ht, hv⟩ | ⟨t, ht, hv⟩)
      · exact ⟨t, Or.inl ht, hv⟩
      · exact ⟨t, Or.inr ht, hv⟩

  have hDirEnds : ∀ (K : List AnnTri3) (e : R3 × R3),
      e ∈ annDirEdges K → e.1 ∈ annSurfVerts K ∧ e.2 ∈ annSurfVerts K := by
    intro K e he
    unfold annDirEdges at he
    rcases List.mem_flatMap.mp he with ⟨t, ht, het⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at het
    rw [hMemVerts, hMemVerts]
    rcases het with rfl | rfl | rfl
    · exact ⟨⟨t, ht, Or.inl rfl⟩, ⟨t, ht, Or.inr (Or.inl rfl)⟩⟩
    · exact ⟨⟨t, ht, Or.inr (Or.inl rfl)⟩, ⟨t, ht, Or.inr (Or.inr rfl)⟩⟩
    · exact ⟨⟨t, ht, Or.inr (Or.inr rfl)⟩, ⟨t, ht, Or.inl rfl⟩⟩

  have hMemBdry : ∀ (K : List AnnTri3) (e : R3 × R3),
      e ∈ annBdryEdges K ↔ e ∈ annDirEdges K ∧ (e.2, e.1) ∉ annDirEdges K := by
    intro K e
    unfold annBdryEdges
    rw [List.mem_filter, @decide_eq_true_iff]

  have hDirAppend : annDirEdges (S₁ ++ S₂) = annDirEdges S₁ ++ annDirEdges S₂ := by
    unfold annDirEdges
    exact List.flatMap_append

  have hInterV_iff : ∀ x : R3, (x ∈ annSurfVerts S₁ ∧ x ∈ annSurfVerts S₂) ↔ x ∈ C := by
    intro x
    exact Set.ext_iff.mp hInterV x

  let M : ℕ := C.length
  have hM_pos : 0 < M := by omega
  let σ : Fin M → Fin M := fun k =>
    if hk : k.val + 1 < M then ⟨M - 2 - k.val, by omega⟩ else ⟨M - 1, by omega⟩
  have hσ_inv : Function.LeftInverse σ σ := by
    intro k
    apply Fin.ext
    by_cases hk : k.val + 1 < M
    · have hσk : σ k = ⟨M - 2 - k.val, by omega⟩ := by simp only [σ, hk, ↓reduceDIte]
      rw [hσk]
      have hk' : (M - 2 - k.val) + 1 < M := by omega
      have hσ2 : σ ⟨M - 2 - k.val, by omega⟩ = ⟨M - 2 - (M - 2 - k.val), by omega⟩ := by
        simp only [σ, hk', ↓reduceDIte]
      rw [hσ2]
      dsimp only
      omega
    · have hσk : σ k = ⟨M - 1, by omega⟩ := by simp only [σ, hk, ↓reduceDIte]
      rw [hσk]
      have hk' : ¬ ((M - 1) + 1 < M) := by omega
      have hσ2 : σ ⟨M - 1, by omega⟩ = ⟨M - 1, by omega⟩ := by
        simp only [σ, hk', ↓reduceDIte]
      rw [hσ2]
      dsimp only
      have := k.isLt
      omega
  have hPerm_σ : ((List.finRange M).map σ).Perm (List.finRange M) := by
    rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange M).map hσ_inv.injective) (List.nodup_finRange M)]
    intro x
    constructor
    · intro _; exact List.mem_finRange x
    · intro _; rw [List.mem_map]; exact ⟨σ x, List.mem_finRange (σ x), hσ_inv x⟩

  let g : Fin M → R3 × R3 := fun i =>
    (C[(i.val + 1) % M]'(Nat.mod_lt _ hM_pos), C[i.val]'i.isLt)
  have hSwapEqMap : (cycleDirEdges C).map Prod.swap = (List.finRange M).map g := by
    unfold cycleDirEdges
    rw [List.map_map]
    rfl
  have hMapσEqRev : (((List.finRange M).map σ).map g) = cycleDirEdges C.reverse := by
    apply List.ext_getElem
    · simp [cycleDirEdges, M]
    · intro k hk1 hk2
      unfold cycleDirEdges
      simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, List.getElem_reverse,
        List.length_reverse]
      dsimp only [g, M]
      have hkM : k < M := by simpa [M] using hk1
      have hCastEq : (Fin.cast (List.length_finRange) ⟨k, by simpa using hk1⟩ : Fin M) = ⟨k, hkM⟩ :=
        Fin.ext (by simp)
      rw [hCastEq]
      by_cases hk_lt : k + 1 < C.length
      · have hk_lt' : (⟨k, hkM⟩ : Fin M).val + 1 < M := hk_lt
        have hσ_val : (σ ⟨k, hkM⟩).val = C.length - 2 - k := by
          simp only [σ, hk_lt', ↓reduceDIte, M]
        apply Prod.ext <;> dsimp only
        · apply hGetEq C
          rw [hσ_val, show C.length - 2 - k + 1 = C.length - 1 - k from by omega,
            Nat.mod_eq_of_lt (by omega)]
        · apply hGetEq C
          rw [hσ_val, Nat.mod_eq_of_lt hk_lt]
          omega
      · have hk_lt' : ¬ ((⟨k, hkM⟩ : Fin M).val + 1 < M) := hk_lt
        have hσ_val : (σ ⟨k, hkM⟩).val = C.length - 1 := by
          simp only [σ, hk_lt', ↓reduceDIte, M]
        apply Prod.ext <;> dsimp only
        · apply hGetEq C
          rw [hσ_val, show C.length - 1 + 1 = C.length from by omega, Nat.mod_self]
          omega
        · apply hGetEq C
          rw [hσ_val, show k + 1 = C.length from by omega, Nat.mod_self]
          omega

  have hSwapPerm : ((cycleDirEdges C).map Prod.swap).Perm (cycleDirEdges C.reverse) := by
    rw [hSwapEqMap, ← hMapσEqRev]
    exact hPerm_σ.symm.map g

  have hSwapMem : ∀ u w : R3, (u, w) ∈ cycleDirEdges C ↔ (w, u) ∈ cycleDirEdges C.reverse := by
    intro u w
    rw [← hSwapPerm.mem_iff, List.mem_map]
    constructor
    · intro huw
      exact ⟨(u, w), huw, rfl⟩
    · rintro ⟨⟨a, b⟩, hab, heq⟩
      simp only [Prod.swap, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact hab

  have hDisjDir : ∀ e ∈ annDirEdges S₁, ∀ e' ∈ annDirEdges S₂, e ≠ e' := by
    rintro ⟨u, w⟩ he₁ _ he₂ rfl
    have hEnds₁ := hDirEnds S₁ (u, w) he₁
    have hEnds₂ := hDirEnds S₂ (u, w) he₂
    have huC : u ∈ C := (hInterV_iff u).mp ⟨hEnds₁.1, hEnds₂.1⟩
    have hwC : w ∈ C := (hInterV_iff w).mp ⟨hEnds₁.2, hEnds₂.2⟩
    have hInCyc : (u, w) ∈ cycleDirEdges C := hChord₁ (u, w) he₁ huC hwC
    have hInRev : (w, u) ∈ cycleDirEdges C.reverse := (hSwapMem u w).mp hInCyc
    have hInBdry₂ : (w, u) ∈ annBdryEdges S₂ := hBdry₂.mem_iff.mpr hInRev
    exact ((hMemBdry S₂ (w, u)).mp hInBdry₂).2 he₂

  have hDir₁₂ : (annDirEdges (S₁ ++ S₂)).Nodup := by
    rw [hDirAppend]
    exact List.nodup_append.mpr ⟨hOri₁.2.1, hOri₂.2.1, hDisjDir⟩

  have hTris₁₂ : (S₁ ++ S₂).Nodup := by
    refine List.nodup_append.mpr ⟨hOri₁.1, hOri₂.1, ?_⟩
    rintro t ht₁ _ ht₂ rfl
    have he₁ : (t.1, t.2.1) ∈ annDirEdges S₁ :=
      List.mem_flatMap.mpr ⟨t, ht₁, by simp⟩
    have he₂ : (t.1, t.2.1) ∈ annDirEdges S₂ :=
      List.mem_flatMap.mpr ⟨t, ht₂, by simp⟩
    exact hDisjDir (t.1, t.2.1) he₁ (t.1, t.2.1) he₂ rfl

  have hNdBdry₁_rhs : (B_rest ++ cycleDirEdges C).Nodup :=
    hBdry₁.nodup_iff.mp (hOri₁.2.1.filter _)
  obtain ⟨hNdBrest, _, hDisjBrestC⟩ := List.nodup_append.mp hNdBdry₁_rhs

  have hBdry₁₂ : (annBdryEdges (S₁ ++ S₂)).Perm B_rest := by
    rw [List.perm_ext_iff_of_nodup (show (annBdryEdges (S₁ ++ S₂)).Nodup from hDir₁₂.filter _) hNdBrest]
    rintro ⟨u, w⟩
    rw [hMemBdry, hDirAppend, List.mem_append, List.mem_append]
    constructor
    · rintro ⟨huw₁ | huw₂, hnot⟩
      · have hwu₁ : (w, u) ∉ annDirEdges S₁ := fun h => hnot (Or.inl h)
        have hwu₂ : (w, u) ∉ annDirEdges S₂ := fun h => hnot (Or.inr h)
        have hInB₁ : (u, w) ∈ annBdryEdges S₁ := (hMemBdry S₁ (u, w)).mpr ⟨huw₁, hwu₁⟩
        rcases List.mem_append.mp (hBdry₁.mem_iff.mp hInB₁) with hB | hC
        · exact hB
        · exfalso
          have hInB₂ : (w, u) ∈ annBdryEdges S₂ :=
            hBdry₂.mem_iff.mpr ((hSwapMem u w).mp hC)
          exact hwu₂ ((hMemBdry S₂ (w, u)).mp hInB₂).1
      · exfalso
        have hwu₁ : (w, u) ∉ annDirEdges S₁ := fun h => hnot (Or.inl h)
        have hwu₂ : (w, u) ∉ annDirEdges S₂ := fun h => hnot (Or.inr h)
        have hInB₂ : (u, w) ∈ annBdryEdges S₂ := (hMemBdry S₂ (u, w)).mpr ⟨huw₂, hwu₂⟩
        have hRev : (u, w) ∈ cycleDirEdges C.reverse := hBdry₂.mem_iff.mp hInB₂
        have hC : (w, u) ∈ cycleDirEdges C := (hSwapMem w u).mpr hRev
        have hInB₁ : (w, u) ∈ annBdryEdges S₁ :=
          hBdry₁.mem_iff.mpr (List.mem_append_right _ hC)
        exact hwu₁ ((hMemBdry S₁ (w, u)).mp hInB₁).1
    · intro hB
      have hInB₁ : (u, w) ∈ annBdryEdges S₁ :=
        hBdry₁.mem_iff.mpr (List.mem_append_left _ hB)
      obtain ⟨huw₁, hwu₁⟩ := (hMemBdry S₁ (u, w)).mp hInB₁
      refine ⟨Or.inl huw₁, ?_⟩
      rintro (h | hwu₂)
      · exact hwu₁ h
      · have hEnds₁ := hDirEnds S₁ (u, w) huw₁
        have hEnds₂ := hDirEnds S₂ (w, u) hwu₂
        have huC : u ∈ C := (hInterV_iff u).mp ⟨hEnds₁.1, hEnds₂.2⟩
        have hwC : w ∈ C := (hInterV_iff w).mp ⟨hEnds₁.2, hEnds₂.1⟩
        have hC : (u, w) ∈ cycleDirEdges C := hChord₁ (u, w) huw₁ huC hwC
        exact hDisjBrestC (u, w) hB (u, w) hC rfl

  have hChi₁₂ : annNegTwoChi (S₁ ++ S₂) = annNegTwoChi S₁ + annNegTwoChi S₂ := by
    let _ : DecidableEq R3 := Classical.decEq R3
    let V₁₂ : Finset R3 := (annSurfVerts (S₁ ++ S₂)).toFinset
    let V₁ : Finset R3 := (annSurfVerts S₁).toFinset
    let V₂ : Finset R3 := (annSurfVerts S₂).toFinset
    let V_C : Finset R3 := C.toFinset
    have hCard₁₂ : V₁₂.card = (annSurfVerts (S₁ ++ S₂)).length :=
      List.toFinset_card_of_nodup (@List.nodup_dedup R3 (Classical.decEq R3) _)
    have hCard₁ : V₁.card = (annSurfVerts S₁).length :=
      List.toFinset_card_of_nodup (@List.nodup_dedup R3 (Classical.decEq R3) _)
    have hCard₂ : V₂.card = (annSurfVerts S₂).length :=
      List.toFinset_card_of_nodup (@List.nodup_dedup R3 (Classical.decEq R3) _)
    have hCardC : V_C.card = C.length := List.toFinset_card_of_nodup hNdC
    have hFinUnion : V₁ ∪ V₂ = V₁₂ := by
      ext x
      simp only [V₁, V₂, V₁₂, Finset.mem_union, List.mem_toFinset]
      exact (Set.ext_iff.mp hVertsUnion x).symm
    have hFinInter : V₁ ∩ V₂ = V_C := by
      ext x
      simp only [V₁, V₂, V_C, Finset.mem_inter, List.mem_toFinset]
      exact hInterV_iff x
    have hVertSum : (annSurfVerts (S₁ ++ S₂)).length + C.length =
        (annSurfVerts S₁).length + (annSurfVerts S₂).length := by
      have hCU := Finset.card_union_add_card_inter V₁ V₂
      rw [hFinUnion, hFinInter, hCard₁₂, hCardC, hCard₁, hCard₂] at hCU
      exact hCU
    have hLenB₁ : (annBdryEdges S₁).length = B_rest.length + C.length := by
      rw [hBdry₁.length_eq, List.length_append]
      simp [cycleDirEdges]
    have hLenB₂ : (annBdryEdges S₂).length = C.length := by
      rw [hBdry₂.length_eq]
      simp [cycleDirEdges]
    have hLenB₁₂ : (annBdryEdges (S₁ ++ S₂)).length = B_rest.length :=
      hBdry₁₂.length_eq
    unfold annNegTwoChi
    rw [List.length_append, hLenB₁₂, hLenB₁, hLenB₂]
    omega

  
  
  
  have hPinLinear : ∀ (S : List AnnTri3) (v u_in u_out : R3),
      IsOrientedTriSurf2 S →
      (u_in, v) ∈ annBdryEdges S →
      (v, u_out) ∈ annBdryEdges S →
      ∃ (us : List R3) (h2 : 2 ≤ us.length),
        us.Nodup ∧
        v ∉ us ∧
        (annLinkArrows S v).Perm
          ((List.finRange (us.length - 1)).map fun i =>
            (us[i.val]'(by omega), us[i.val + 1]'(by omega))) ∧
        us[0]'(by omega) = u_out ∧
        us[us.length - 1]'(by omega) = u_in ∧
        (∀ x ∈ us, x ∈ annSurfVerts S) ∧
        (∀ r : ℕ, (hr : r < us.length - 1) →
          (v, us[r]'(Nat.lt_of_lt_of_le hr (Nat.sub_le _ _))) ∈ annDirEdges S) ∧
        (us.length = 2 → ∃ t ∈ S, spbTriVertSet t = {v, u_out, u_in}) := by
    intro S v u_in u_out hOri hb_in hb_out
    have hTriDist : ∀ t ∈ S, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
      intro t ht
      have hnc := hOri.2.2.1 t ht
      refine ⟨?_, ?_, ?_⟩
      · intro hEq
        apply hnc
        refine (collinear_pair ℝ t.2.1 t.2.2).subset ?_
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl | rfl
        · exact Or.inl hEq
        · exact Or.inl rfl
        · exact Or.inr rfl
      · intro hEq
        apply hnc
        refine (collinear_pair ℝ t.1 t.2.2).subset ?_
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr hEq
        · exact Or.inr rfl
      · intro hEq
        apply hnc
        refine (collinear_pair ℝ t.1 t.2.1).subset ?_
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inl hEq

    have hMemLink : ∀ a b : R3, (a, b) ∈ annLinkArrows S v ↔
        ∃ t ∈ S,
          ((v = t.1 ∧ a = t.2.1 ∧ b = t.2.2) ∨
           (v ≠ t.1 ∧ v = t.2.1 ∧ a = t.2.2 ∧ b = t.1) ∨
           (v ≠ t.1 ∧ v ≠ t.2.1 ∧ v = t.2.2 ∧ a = t.1 ∧ b = t.2.1)) := by
      intro a b
      unfold annLinkArrows
      rw [List.mem_filterMap]
      constructor
      · rintro ⟨t, ht, hopt⟩
        refine ⟨t, ht, ?_⟩
        by_cases h1 : v = t.1
        · have hd1 : @decide (v = t.1) (Classical.propDecidable _) = true :=
            @decide_eq_true _ (Classical.propDecidable _) h1
          rw [hd1] at hopt
          simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hopt
          exact Or.inl ⟨h1, hopt.1.symm, hopt.2.symm⟩
        · have hd1 : @decide (v = t.1) (Classical.propDecidable _) = false :=
            @decide_eq_false _ (Classical.propDecidable _) h1
          rw [hd1] at hopt
          by_cases h2 : v = t.2.1
          · have hd2 : @decide (v = t.2.1) (Classical.propDecidable _) = true :=
              @decide_eq_true _ (Classical.propDecidable _) h2
            rw [hd2] at hopt
            simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hopt
            exact Or.inr (Or.inl ⟨h1, h2, hopt.1.symm, hopt.2.symm⟩)
          · have hd2 : @decide (v = t.2.1) (Classical.propDecidable _) = false :=
              @decide_eq_false _ (Classical.propDecidable _) h2
            rw [hd2] at hopt
            by_cases h3 : v = t.2.2
            · have hd3 : @decide (v = t.2.2) (Classical.propDecidable _) = true :=
                @decide_eq_true _ (Classical.propDecidable _) h3
              rw [hd3] at hopt
              simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hopt
              exact Or.inr (Or.inr ⟨h1, h2, h3, hopt.1.symm, hopt.2.symm⟩)
            · have hd3 : @decide (v = t.2.2) (Classical.propDecidable _) = false :=
                @decide_eq_false _ (Classical.propDecidable _) h3
              rw [hd3] at hopt
              simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hopt
      · rintro ⟨t, ht, ⟨h1, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩ | ⟨h1, h2, h3, rfl, rfl⟩⟩
        · refine ⟨t, ht, ?_⟩
          rw [@decide_eq_true _ (Classical.propDecidable _) h1]
          simp only [↓reduceIte]
        · refine ⟨t, ht, ?_⟩
          rw [@decide_eq_false _ (Classical.propDecidable _) h1,
              @decide_eq_true _ (Classical.propDecidable _) h2]
          simp only [Bool.false_eq_true, ↓reduceIte]
        · refine ⟨t, ht, ?_⟩
          rw [@decide_eq_false _ (Classical.propDecidable _) h1,
              @decide_eq_false _ (Classical.propDecidable _) h2,
              @decide_eq_true _ (Classical.propDecidable _) h3]
          simp only [Bool.false_eq_true, ↓reduceIte]

    have hDictOut : ∀ x : R3, (v, x) ∈ annDirEdges S ↔ ∃ y : R3, (x, y) ∈ annLinkArrows S v := by
      intro x
      constructor
      · intro hx
        unfold annDirEdges at hx
        rcases List.mem_flatMap.mp hx with ⟨t, ht, het⟩
        obtain ⟨hd12, hd23, hd31⟩ := hTriDist t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at het
        rcases het with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨t.2.2, (hMemLink t.2.1 t.2.2).mpr ⟨t, ht, Or.inl ⟨rfl, rfl, rfl⟩⟩⟩
        · exact ⟨t.1, (hMemLink t.2.2 t.1).mpr ⟨t, ht, Or.inr (Or.inl ⟨hd12.symm, rfl, rfl, rfl⟩)⟩⟩
        · exact ⟨t.2.1, (hMemLink t.1 t.2.1).mpr
            ⟨t, ht, Or.inr (Or.inr ⟨hd31, hd23.symm, rfl, rfl, rfl⟩)⟩⟩
      · rintro ⟨y, hy⟩
        rcases (hMemLink x y).mp hy with ⟨t, ht, ⟨h1, rfl, rfl⟩ | ⟨_, h2, rfl, rfl⟩ | ⟨_, _, h3, rfl, rfl⟩⟩
        · exact List.mem_flatMap.mpr ⟨t, ht, by simp [h1]⟩
        · exact List.mem_flatMap.mpr ⟨t, ht, by simp [h2]⟩
        · exact List.mem_flatMap.mpr ⟨t, ht, by simp [h3]⟩

    have hDictIn : ∀ x : R3, (x, v) ∈ annDirEdges S ↔ ∃ z : R3, (z, x) ∈ annLinkArrows S v := by
      intro x
      constructor
      · intro hx
        unfold annDirEdges at hx
        rcases List.mem_flatMap.mp hx with ⟨t, ht, het⟩
        obtain ⟨hd12, hd23, hd31⟩ := hTriDist t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at het
        rcases het with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨t.2.2, (hMemLink t.2.2 t.1).mpr ⟨t, ht, Or.inr (Or.inl ⟨hd12.symm, rfl, rfl, rfl⟩)⟩⟩
        · exact ⟨t.1, (hMemLink t.1 t.2.1).mpr
            ⟨t, ht, Or.inr (Or.inr ⟨hd31, hd23.symm, rfl, rfl, rfl⟩)⟩⟩
        · exact ⟨t.2.1, (hMemLink t.2.1 t.2.2).mpr ⟨t, ht, Or.inl ⟨rfl, rfl, rfl⟩⟩⟩
      · rintro ⟨z, hz⟩
        rcases (hMemLink z x).mp hz with ⟨t, ht, ⟨h1, rfl, rfl⟩ | ⟨_, h2, rfl, rfl⟩ | ⟨_, _, h3, rfl, rfl⟩⟩
        · exact List.mem_flatMap.mpr ⟨t, ht, by simp [h1]⟩
        · exact List.mem_flatMap.mpr ⟨t, ht, by simp [h2]⟩
        · exact List.mem_flatMap.mpr ⟨t, ht, by simp [h3]⟩

    have hDictTri : ∀ a b : R3, (a, b) ∈ annLinkArrows S v →
        ∃ t ∈ S, spbTriVertSet t = {v, a, b} := by
      intro a b hab
      rcases (hMemLink a b).mp hab with ⟨t, ht, ⟨h1, rfl, rfl⟩ | ⟨_, h2, rfl, rfl⟩ | ⟨_, _, h3, rfl, rfl⟩⟩
      · refine ⟨t, ht, ?_⟩
        ext w
        change (w = t.1 ∨ w = t.2.1 ∨ w = t.2.2) ↔ (w = v ∨ w = t.2.1 ∨ w = t.2.2)
        rw [h1]
      · refine ⟨t, ht, ?_⟩
        ext w
        change (w = t.1 ∨ w = t.2.1 ∨ w = t.2.2) ↔ (w = v ∨ w = t.2.2 ∨ w = t.1)
        rw [h2]; tauto
      · refine ⟨t, ht, ?_⟩
        ext w
        change (w = t.1 ∨ w = t.2.1 ∨ w = t.2.2) ↔ (w = v ∨ w = t.1 ∨ w = t.2.1)
        rw [h3]; tauto

    obtain ⟨hd_out, hnd_out⟩ := (hMemBdry S (v, u_out)).mp hb_out
    obtain ⟨hd_in, hnd_in⟩ := (hMemBdry S (u_in, v)).mp hb_in
    have hv_mem : v ∈ annSurfVerts S := (hDirEnds S (v, u_out) hd_out).1
    have hu_in_mem : u_in ∈ annSurfVerts S := (hDirEnds S (u_in, v) hd_in).1
    obtain ⟨y₀, hy₀⟩ := (hDictOut u_out).mp hd_out
    have hNoToOut : ∀ z : R3, (z, u_out) ∉ annLinkArrows S v :=
      fun z hz => hnd_out ((hDictIn u_out).mpr ⟨z, hz⟩)
    obtain ⟨z₀, hz₀⟩ := (hDictIn u_in).mp hd_in
    have hNoFromIn : ∀ y : R3, (u_in, y) ∉ annLinkArrows S v :=
      fun y hy => hnd_in ((hDictOut u_in).mpr ⟨y, hy⟩)

    obtain ⟨us, hus_nd, hv_not, hFan⟩ := hOri.2.2.2.2 v hv_mem
    rcases hFan with ⟨h3, hPermCyc⟩ | ⟨h2, hPermLin⟩
    · exfalso
      have hMemMap := hPermCyc.mem_iff.mp hy₀
      rcases List.mem_map.mp hMemMap with ⟨i, _, hi_eq⟩
      simp only [Prod.mk.injEq] at hi_eq
      let prev : Fin us.length := ⟨(i.val + us.length - 1) % us.length, Nat.mod_lt _ (by omega)⟩
      have hprev_next : (prev.val + 1) % us.length = i.val := by
        dsimp only [prev]
        by_cases hi0 : i.val = 0
        · rw [hi0, zero_add, Nat.mod_eq_of_lt (a := us.length - 1) (b := us.length) (by omega),
            show us.length - 1 + 1 = us.length from by omega, Nat.mod_self]
        · rw [show i.val + us.length - 1 = (i.val - 1) + us.length from by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (a := i.val - 1) (b := us.length) (by omega),
            show i.val - 1 + 1 = i.val from by omega, Nat.mod_eq_of_lt i.isLt]
      have hPrevMap : (us[prev.val]'prev.isLt, u_out) ∈
          (List.finRange us.length).map (fun j =>
            (us[j.val]'j.isLt,
             us[(j.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))) := by
        rw [List.mem_map]
        refine ⟨prev, List.mem_finRange prev, ?_⟩
        apply Prod.ext
        · rfl
        · dsimp only
          rw [← hi_eq.1]
          exact hGetEq us _ _ hprev_next
      exact hNoToOut (us[prev.val]'prev.isLt) (hPermCyc.mem_iff.mpr hPrevMap)
    · have hFirst : us[0]'(by omega) = u_out := by
        have hMemMap := hPermLin.mem_iff.mp hy₀
        rcases List.mem_map.mp hMemMap with ⟨j, _, hj_eq⟩
        simp only [Prod.mk.injEq] at hj_eq
        by_cases hj0 : j.val = 0
        · rw [← hj_eq.1]
          exact hGetEq us _ _ hj0.symm
        · exfalso
          let j' : Fin (us.length - 1) := ⟨j.val - 1, by omega⟩
          have hj'_mem : (us[j'.val]'(by omega), u_out) ∈
              (List.finRange (us.length - 1)).map (fun k =>
                (us[k.val]'(by omega), us[k.val + 1]'(by omega))) := by
            rw [List.mem_map]
            refine ⟨j', List.mem_finRange j', ?_⟩
            apply Prod.ext
            · rfl
            · dsimp only [j']
              rw [← hj_eq.1]
              exact hGetEq us _ _ (by omega)
          exact hNoToOut _ (hPermLin.mem_iff.mpr hj'_mem)
      have hLast : us[us.length - 1]'(by omega) = u_in := by
        have hMemMap := hPermLin.mem_iff.mp hz₀
        rcases List.mem_map.mp hMemMap with ⟨i, _, hi_eq⟩
        simp only [Prod.mk.injEq] at hi_eq
        by_cases hi_end : i.val + 1 = us.length - 1
        · rw [← hi_eq.2]
          exact hGetEq us _ _ hi_end.symm
        · exfalso
          have hi_lt : i.val + 1 < us.length - 1 := by have := i.isLt; omega
          let i' : Fin (us.length - 1) := ⟨i.val + 1, hi_lt⟩
          have hi'_mem : (u_in, us[i'.val + 1]'(by omega)) ∈
              (List.finRange (us.length - 1)).map (fun k =>
                (us[k.val]'(by omega), us[k.val + 1]'(by omega))) := by
            rw [List.mem_map]
            refine ⟨i', List.mem_finRange i', ?_⟩
            apply Prod.ext
            · dsimp only [i']
              exact hi_eq.2
            · rfl
          exact hNoFromIn _ (hPermLin.mem_iff.mpr hi'_mem)
      have hOutEdges : ∀ r : ℕ, (hr : r < us.length - 1) →
          (v, us[r]'(Nat.lt_of_lt_of_le hr (Nat.sub_le _ _))) ∈ annDirEdges S := by
        intro r hr
        rw [hDictOut]
        refine ⟨us[r + 1]'(by omega), hPermLin.mem_iff.mpr ?_⟩
        rw [List.mem_map]
        exact ⟨⟨r, hr⟩, List.mem_finRange _, rfl⟩
      have hAllInVerts : ∀ x ∈ us, x ∈ annSurfVerts S := by
        intro x hx
        rcases List.mem_iff_getElem.mp hx with ⟨k, hk, rfl⟩
        by_cases hk_lt : k < us.length - 1
        · exact (hDirEnds S _ (hOutEdges k hk_lt)).2
        · have hk_eq : k = us.length - 1 := by omega
          have hxk : us[k]'hk = u_in := by
            rw [← hLast]
            exact hGetEq us _ _ hk_eq
          rw [hxk]
          exact hu_in_mem
      have hLen2Tri : us.length = 2 → ∃ t ∈ S, spbTriVertSet t = {v, u_out, u_in} := by
        intro hlen2
        apply hDictTri
        apply hPermLin.mem_iff.mpr
        rw [List.mem_map]
        refine ⟨⟨0, by omega⟩, List.mem_finRange _, ?_⟩
        apply Prod.ext
        · exact hFirst
        · dsimp only
          rw [← hLast]
          exact hGetEq us _ _ (by omega)
      exact ⟨us, h2, hus_nd, hv_not, hPermLin, hFirst, hLast, hAllInVerts, hOutEdges, hLen2Tri⟩

  
  
  
  have hSpliceFans : ∀ (v : R3) (arrows₁ arrows₂ : List (R3 × R3)) (us₁ us₂ : List R3)
      (h1 : 3 ≤ us₁.length) (h2 : 2 ≤ us₂.length),
      us₁.Nodup →
      us₂.Nodup →
      v ∉ us₁ →
      v ∉ us₂ →
      arrows₁.Perm
        ((List.finRange (us₁.length - 1)).map fun i =>
          (us₁[i.val]'(by omega), us₁[i.val + 1]'(by omega))) →
      arrows₂.Perm
        ((List.finRange (us₂.length - 1)).map fun i =>
          (us₂[i.val]'(by omega), us₂[i.val + 1]'(by omega))) →
      us₁[0]'(by omega) = us₂[us₂.length - 1]'(by omega) →
      us₁[us₁.length - 1]'(by omega) = us₂[0]'(by omega) →
      (∀ r : ℕ, (hr : r < us₁.length - 1) → 0 < r →
        us₁[r]'(Nat.lt_of_lt_of_le hr (Nat.sub_le _ _)) ∉ us₂) →
      IsValidVertexFan (arrows₁ ++ arrows₂) v := by
    intro v arrows₁ arrows₂ us₁ us₂ h1 h2 hus₁_nd hus₂_nd hv₁ hv₂ hP₁ hP₂ hEnd₁ hEnd₂ hIntDisj
    let k₁ : ℕ := us₁.length - 1
    let k₂ : ℕ := us₂.length - 1
    let L₁ : List R3 := us₁.take k₁
    let L₂ : List R3 := us₂.take k₂
    let us : List R3 := L₁ ++ L₂
    have hk₁_ge : 2 ≤ k₁ := by omega
    have hk₂_ge : 1 ≤ k₂ := by omega
    have hL₁_len : L₁.length = k₁ := by simp [L₁, k₁]
    have hL₂_len : L₂.length = k₂ := by simp [L₂, k₂]
    have hus_len : us.length = k₁ + k₂ := by simp [us, hL₁_len, hL₂_len]
    have hus_ge3 : 3 ≤ us.length := by omega
    have hv_not_us : v ∉ us := by
      intro hv_in
      rcases List.mem_append.mp hv_in with hvL₁ | hvL₂
      · exact hv₁ (List.mem_of_mem_take hvL₁)
      · exact hv₂ (List.mem_of_mem_take hvL₂)
    have hus_nd : us.Nodup := by
      refine List.nodup_append.mpr ⟨(List.take_sublist k₁ us₁).nodup hus₁_nd,
        (List.take_sublist k₂ us₂).nodup hus₂_nd, ?_⟩
      intro x hx y hy hxy
      rcases List.mem_iff_getElem.mp hx with ⟨r, hr, rfl⟩
      rcases List.mem_iff_getElem.mp hy with ⟨s, hs, rfl⟩
      rw [List.getElem_take] at hxy
      rw [List.getElem_take] at hxy
      have hr_k₁ : r < k₁ := by simpa [hL₁_len] using hr
      have hs_k₂ : s < k₂ := by simpa [hL₂_len] using hs
      by_cases hr0 : r = 0
      · have hs_eq_end : us₂[s]'(by omega) = us₂[us₂.length - 1]'(by omega) := by
          rw [← hxy, ← hEnd₁]
          exact hGetEq us₁ _ _ hr0
        have hs_idx := (hus₂_nd.getElem_inj_iff).mp hs_eq_end
        omega
      · have hr_pos : 0 < r := by omega
        exact hIntDisj r hr_k₁ hr_pos (by rw [hxy]; exact List.getElem_mem _)

    have hus_left : ∀ (a : ℕ) (ha : a < k₁),
        us[a]'(by omega) = us₁[a]'(by omega) := by
      intro a ha
      dsimp only [us]
      rw [List.getElem_append_left (by rw [hL₁_len]; exact ha), List.getElem_take]
    have hus_right : ∀ (a : ℕ) (ha1 : k₁ ≤ a) (ha2 : a < k₁ + k₂),
        us[a]'(by omega) = us₂[a - k₁]'(by omega) := by
      intro a ha1 ha2
      dsimp only [us]
      rw [List.getElem_append_right (by rw [hL₁_len]; exact ha1), List.getElem_take]
      exact hGetEq us₂ _ _ (by rw [hL₁_len])

    let cycPairs := (List.finRange us.length).map fun i =>
      (us[i.val]'i.isLt,
       us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
    let lin₁ := (List.finRange (us₁.length - 1)).map fun i =>
      (us₁[i.val]'(by omega), us₁[i.val + 1]'(by omega))
    let lin₂ := (List.finRange (us₂.length - 1)).map fun i =>
      (us₂[i.val]'(by omega), us₂[i.val + 1]'(by omega))
    have hlin₁_len : lin₁.length = k₁ := by simp [lin₁, k₁]
    have hlin₂_len : lin₂.length = k₂ := by simp [lin₂, k₂]
    have hCycEqAppend : cycPairs = lin₁ ++ lin₂ := by
      apply List.ext_getElem
      · simp [cycPairs, hlin₁_len, hlin₂_len, hus_len]
      · intro i hi1 hi2
        have hi_tot : i < k₁ + k₂ := by simpa [cycPairs, hus_len] using hi1
        dsimp only [cycPairs]
        simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
        by_cases hlt1 : i < k₁ - 1
        · rw [List.getElem_append_left (as := lin₁) (bs := lin₂) (by rw [hlin₁_len]; omega)]
          dsimp only [lin₁]
          simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
          apply Prod.ext <;> dsimp only
          · exact hus_left i (by omega)
          · have hmod : (i + 1) % us.length = i + 1 := Nat.mod_eq_of_lt (by omega)
            rw [← hus_left (i + 1) (by omega)]
            exact hGetEq us _ _ hmod
        · by_cases heq1 : i = k₁ - 1
          · rw [List.getElem_append_left (as := lin₁) (bs := lin₂) (by rw [hlin₁_len]; omega)]
            dsimp only [lin₁]
            simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
            apply Prod.ext <;> dsimp only
            · exact hus_left i (by omega)
            · have hmod : (i + 1) % us.length = k₁ := by
                rw [show i + 1 = k₁ from by omega]
                exact Nat.mod_eq_of_lt (by omega)
              have hu_k₁ : us[(i + 1) % us.length]'(Nat.mod_lt _ (by omega)) =
                  us₂[0]'(by omega) := by
                calc us[(i + 1) % us.length]'(Nat.mod_lt _ (by omega))
                    = us[k₁]'(by omega) := hGetEq us _ _ hmod
                  _ = us₂[k₁ - k₁]'(by omega) := hus_right k₁ le_rfl (by omega)
                  _ = us₂[0]'(by omega) := hGetEq us₂ _ _ (Nat.sub_self k₁)
              rw [hu_k₁, ← hEnd₂]
              exact hGetEq us₁ _ _ (by omega)
          · have hge1 : k₁ ≤ i := by omega
            rw [List.getElem_append_right (as := lin₁) (bs := lin₂) (by rw [hlin₁_len]; exact hge1)]
            dsimp only [lin₂]
            simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
            by_cases hlt2 : i < k₁ + k₂ - 1
            · apply Prod.ext <;> dsimp only
              · rw [hus_right i hge1 hi_tot]
                exact hGetEq us₂ _ _ (by rw [hlin₁_len])
              · have hmod : (i + 1) % us.length = i + 1 := Nat.mod_eq_of_lt (by omega)
                calc us[(i + 1) % us.length]'(Nat.mod_lt _ (by omega))
                    = us[i + 1]'(by omega) := hGetEq us _ _ hmod
                  _ = us₂[(i + 1) - k₁]'(by omega) := hus_right (i + 1) (by omega) (by omega)
                  _ = us₂[i - lin₁.length + 1]'(by omega) := hGetEq us₂ _ _ (by rw [hlin₁_len]; omega)
            · have heq2 : i = k₁ + k₂ - 1 := by omega
              apply Prod.ext <;> dsimp only
              · rw [hus_right i hge1 hi_tot]
                exact hGetEq us₂ _ _ (by rw [hlin₁_len])
              · have hmod : (i + 1) % us.length = 0 := by
                  rw [show i + 1 = us.length from by omega]
                  exact Nat.mod_self us.length
                calc us[(i + 1) % us.length]'(Nat.mod_lt _ (by omega))
                    = us[0]'(by omega) := hGetEq us _ _ hmod
                  _ = us₁[0]'(by omega) := hus_left 0 (by omega)
                  _ = us₂[us₂.length - 1]'(by omega) := hEnd₁
                  _ = us₂[i - lin₁.length + 1]'(by omega) := hGetEq us₂ _ _ (by rw [hlin₁_len]; omega)

    refine ⟨us, hus_nd, hv_not_us, Or.inl ⟨hus_ge3, ?_⟩⟩
    rw [show ((List.finRange us.length).map fun i =>
      (us[i.val]'i.isLt,
       us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) = cycPairs from rfl,
      hCycEqAppend]
    exact hP₁.append hP₂

  
  
  
  have hNonCol₁₂ : ∀ t ∈ S₁ ++ S₂, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) := by
    intro t ht
    rcases List.mem_append.mp ht with ht₁ | ht₂
    · exact hOri₁.2.2.1 t ht₁
    · exact hOri₂.2.2.1 t ht₂

  have hConf₁₂ : ∀ t₁ ∈ S₁ ++ S₂, ∀ t₂ ∈ S₁ ++ S₂,
      annTriSet t₁ ∩ annTriSet t₂ =
        convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)) := by
    intro t₁ ht₁ t₂ ht₂
    rcases List.mem_append.mp ht₁ with ht₁ | ht₁ <;>
      rcases List.mem_append.mp ht₂ with ht₂ | ht₂
    · exact hOri₁.2.2.2.1 t₁ ht₁ t₂ ht₂
    · exact hCrossConf t₁ ht₁ t₂ ht₂
    · rw [Set.inter_comm (annTriSet t₁) (annTriSet t₂), hCrossConf t₂ ht₂ t₁ ht₁,
        Set.inter_comm (spbTriVertSet t₂) (spbTriVertSet t₁)]
      rfl
    · exact hOri₂.2.2.2.1 t₁ ht₁ t₂ ht₂

  have hLinkNil : ∀ (K : List AnnTri3) (v : R3),
      v ∉ annSurfVerts K → annLinkArrows K v = [] := by
    intro K v hv_not
    rw [List.eq_nil_iff_forall_not_mem]
    intro p hp
    unfold annLinkArrows at hp
    rcases List.mem_filterMap.mp hp with ⟨t, ht, hopt⟩
    apply hv_not
    rw [hMemVerts]
    refine ⟨t, ht, ?_⟩
    by_cases h1 : v = t.1
    · exact Or.inl h1
    · by_cases h2 : v = t.2.1
      · exact Or.inr (Or.inl h2)
      · by_cases h3 : v = t.2.2
        · exact Or.inr (Or.inr h3)
        · simp [h1, h2, h3] at hopt

  have hFans₁₂ : ∀ v ∈ annSurfVerts (S₁ ++ S₂),
      IsValidVertexFan (annLinkArrows (S₁ ++ S₂) v) v := by
    intro v hv_all
    have hv_or : v ∈ annSurfVerts S₁ ∨ v ∈ annSurfVerts S₂ :=
      (Set.ext_iff.mp hVertsUnion v).mp hv_all
    have hLinkApp : annLinkArrows (S₁ ++ S₂) v = annLinkArrows S₁ v ++ annLinkArrows S₂ v := by
      unfold annLinkArrows
      exact List.filterMap_append
    rw [hLinkApp]
    by_cases hv₁ : v ∈ annSurfVerts S₁
    · by_cases hv₂ : v ∈ annSurfVerts S₂
      · 
        have hvC : v ∈ C := (hInterV_iff v).mp ⟨hv₁, hv₂⟩
        rcases List.mem_iff_getElem.mp hvC with ⟨m_val, hm_lt, hm_eq⟩
        let m : Fin M := ⟨m_val, hm_lt⟩
        let p : Fin M := ⟨(m.val + M - 1) % M, Nat.mod_lt _ hM_pos⟩
        let q : Fin M := ⟨(m.val + 1) % M, Nat.mod_lt _ hM_pos⟩
        let c_m : R3 := C[m.val]'m.isLt
        let c_p : R3 := C[p.val]'p.isLt
        let c_q : R3 := C[q.val]'q.isLt
        have hcm_eq : c_m = v := hm_eq
        have hp_next : (p.val + 1) % M = m.val := by
          dsimp only [p]
          by_cases hm0 : m.val = 0
          · rw [hm0, zero_add, Nat.mod_eq_of_lt (a := M - 1) (b := M) (by omega),
              show M - 1 + 1 = M from by omega, Nat.mod_self]
          · rw [show m.val + M - 1 = (m.val - 1) + M from by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (a := m.val - 1) (b := M) (by omega),
              show m.val - 1 + 1 = m.val from by omega, Nat.mod_eq_of_lt m.isLt]
        have hpm_cyc : (c_p, c_m) ∈ cycleDirEdges C := by
          unfold cycleDirEdges
          rw [List.mem_map]
          refine ⟨p, List.mem_finRange p, ?_⟩
          apply Prod.ext
          · rfl
          · exact hGetEq C _ _ hp_next
        have hmq_cyc : (c_m, c_q) ∈ cycleDirEdges C := by
          unfold cycleDirEdges
          rw [List.mem_map]
          exact ⟨m, List.mem_finRange m, rfl⟩
        have hb1_in : (c_p, c_m) ∈ annBdryEdges S₁ :=
          hBdry₁.mem_iff.mpr (List.mem_append_right _ hpm_cyc)
        have hb1_out : (c_m, c_q) ∈ annBdryEdges S₁ :=
          hBdry₁.mem_iff.mpr (List.mem_append_right _ hmq_cyc)
        have hb2_out : (c_m, c_p) ∈ annBdryEdges S₂ :=
          hBdry₂.mem_iff.mpr ((hSwapMem c_p c_m).mp hpm_cyc)
        have hb2_in : (c_q, c_m) ∈ annBdryEdges S₂ :=
          hBdry₂.mem_iff.mpr ((hSwapMem c_m c_q).mp hmq_cyc)
        obtain ⟨us₁, h2₁, hus₁_nd, hv_not₁, hP₁, hFirst₁, hLast₁, hMemV₁, hOut₁, hLen2_₁⟩ :=
          hPinLinear S₁ c_m c_p c_q hOri₁ hb1_in hb1_out
        obtain ⟨us₂, h2₂, hus₂_nd, hv_not₂, hP₂, hFirst₂, hLast₂, hMemV₂, _, _⟩ :=
          hPinLinear S₂ c_m c_q c_p hOri₂ hb2_in hb2_out
        have h3₁ : 3 ≤ us₁.length := by
          by_contra hlt3
          have hlen2 : us₁.length = 2 := by omega
          obtain ⟨t, ht, hvt⟩ := hLen2_₁ hlen2
          apply hNoAllC₁ t ht
          rw [hvt]
          intro w hw
          change w = c_m ∨ w = c_q ∨ w = c_p at hw
          change w ∈ C
          rcases hw with rfl | rfl | rfl
          · exact List.getElem_mem _
          · exact List.getElem_mem _
          · exact List.getElem_mem _
        have hIntDisj : ∀ r : ℕ, (hr : r < us₁.length - 1) → 0 < r →
            us₁[r]'(Nat.lt_of_lt_of_le hr (Nat.sub_le _ _)) ∉ us₂ := by
          intro r hr hr_pos hIn₂
          set u_r := us₁[r]'(Nat.lt_of_lt_of_le hr (Nat.sub_le _ _))
          have hur_S₁ : u_r ∈ annSurfVerts S₁ := hMemV₁ u_r (List.getElem_mem _)
          have hur_S₂ : u_r ∈ annSurfVerts S₂ := hMemV₂ u_r hIn₂
          have hur_C : u_r ∈ C := (hInterV_iff u_r).mp ⟨hur_S₁, hur_S₂⟩
          have hcm_C : c_m ∈ C := List.getElem_mem _
          have he_dir : (c_m, u_r) ∈ annDirEdges S₁ := hOut₁ r hr
          have he_cyc : (c_m, u_r) ∈ cycleDirEdges C := hChord₁ (c_m, u_r) he_dir hcm_C hur_C
          unfold cycleDirEdges at he_cyc
          rcases List.mem_map.mp he_cyc with ⟨j, _, hj_eq⟩
          simp only [Prod.mk.injEq] at hj_eq
          have hjm : j.val = m.val := (hNdC.getElem_inj_iff).mp hj_eq.1
          have hur_eq_cq : u_r = c_q := by
            rw [← hj_eq.2]
            exact hGetEq C _ _ (by dsimp only [q, M]; rw [hjm])
          have hur_eq_0 : us₁[r]'(by omega) = us₁[0]'(by omega) := by
            calc us₁[r]'(by omega) = c_q := hur_eq_cq
              _ = us₁[0]'(by omega) := hFirst₁.symm
          have hr_eq_0 := (hus₁_nd.getElem_inj_iff).mp hur_eq_0
          omega
        have hSpl := hSpliceFans c_m (annLinkArrows S₁ c_m) (annLinkArrows S₂ c_m) us₁ us₂
          h3₁ h2₂ hus₁_nd hus₂_nd hv_not₁ hv_not₂ hP₁ hP₂
          (hFirst₁.trans hLast₂.symm) (hLast₁.trans hFirst₂.symm) hIntDisj
        rwa [hcm_eq] at hSpl
      · rw [hLinkNil S₂ v hv₂, List.append_nil]
        exact hOri₁.2.2.2.2 v hv₁
    · have hv₂ : v ∈ annSurfVerts S₂ := hv_or.resolve_left hv₁
      rw [hLinkNil S₁ v hv₁, List.nil_append]
      exact hOri₂.2.2.2.2 v hv₂

  exact ⟨⟨hTris₁₂, hDir₁₂, hNonCol₁₂, hConf₁₂, hFans₁₂⟩, hBdry₁₂, hChi₁₂, hVertsUnion⟩


theorem spb_local_trapezoid_excision_and_cap_glue : ∀ (K_cur : List AnnTri3) (Ψ_inv : R3 → R3)
      (t_minus t_plus : ℝ)
      (cyc_up : List (R3 × R3))
      (cyc_tris D_minus D_plus : List AnnTri3),
      IsOrientedTriSurf2 K_cur →
      t_minus < t_plus →
      spbIsSignPlusCycle K_cur Ψ_inv t_minus t_plus cyc_up cyc_tris →
      (let a_list := cyc_up.map (fun e => spbEdgePt3D Ψ_inv e t_minus)
       let b_list := cyc_up.map (fun e => spbEdgePt3D Ψ_inv e t_plus)
       IsOrientedTriSurf2 D_minus ∧
       annNegTwoChi D_minus = -2 ∧
       (annBdryEdges D_minus).Perm (cycleDirEdges a_list.reverse) ∧
       (∀ y ∈ annSurfCarrier D_minus, (Ψ_inv y) 2 = t_minus) ∧
       IsOrientedTriSurf2 D_plus ∧
       annNegTwoChi D_plus = -2 ∧
       (annBdryEdges D_plus).Perm (cycleDirEdges b_list) ∧
       (∀ y ∈ annSurfCarrier D_plus, (Ψ_inv y) 2 = t_plus) ∧
       (∀ t ∈ K_cur, t ∉ cyc_tris →
         Disjoint (annTriSet t) (annSurfCarrier D_minus) ∧
         Disjoint (annTriSet t) (annSurfCarrier D_plus))) →
      ∃ (K_rem : List AnnTri3) (T_mid : Set R3),
        let a_list := cyc_up.map (fun e => spbEdgePt3D Ψ_inv e t_minus)
        let b_list := cyc_up.map (fun e => spbEdgePt3D Ψ_inv e t_plus)
        let L_minus := a_list ++ a_list.take 1
        let L_plus := b_list ++ b_list.take 1
        let K_all := K_rem ++ D_minus ++ D_plus
        IsOrientedTriSurf2 K_rem ∧
        annNegTwoChi K_rem = annNegTwoChi K_cur ∧
        (∀ t ∈ K_cur, t ∉ cyc_tris → t ∈ K_rem) ∧
        (∀ σ ∈ K_rem, (∀ t ∈ K_cur, t ∉ cyc_tris → σ ≠ t) →
          (∀ y ∈ annTriSet σ, (Ψ_inv y) 2 ≤ t_minus) ∨
          (∀ y ∈ annTriSet σ, t_plus ≤ (Ψ_inv y) 2)) ∧
        IsCompact T_mid ∧
        T_mid ⊆ annSurfCarrier K_cur ∧
        T_mid ⊆ ⋃ m : Fin cyc_up.length,
          convexHull ℝ ({
            a_list[m.val]'(by simp [a_list]),
            a_list[(m.val + 1) % cyc_up.length]'(by
              simp [a_list]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)),
            b_list[m.val]'(by simp [b_list]),
            b_list[(m.val + 1) % cyc_up.length]'(by
              simp [b_list]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))} : Set R3) ∧
        annSurfCarrier K_rem ⊆ annSurfCarrier K_cur ∧
        annSurfCarrier K_cur ⊆ annSurfCarrier K_rem ∪ T_mid ∧
        annSurfCarrier K_rem ∩ T_mid ⊆ annSurfCarrier D_minus ∪ annSurfCarrier D_plus ∧
        (T_mid ∩ annSurfCarrier D_minus).Nonempty ∧
        IsOrientedTriSurf2 K_all ∧
        annNegTwoChi K_all = annNegTwoChi K_cur - 4 ∧
        (annBdryEdges K_all).Perm (annBdryEdges K_cur) ∧
        annBdryCarrier K_all = annBdryCarrier K_cur ∧
        polyChain3D L_minus = annBdryCarrier D_minus ∧
        polyChain3D L_plus = annBdryCarrier D_plus ∧
        annSurfCarrier K_all \ (annSurfCarrier D_minus \ polyChain3D L_minus) =
          annSurfCarrier (K_rem ++ D_plus) ∧
        annSurfCarrier K_all \ (annSurfCarrier D_plus \ polyChain3D L_plus) =
          annSurfCarrier (K_rem ++ D_minus) :=
by
  classical
  intro K_cur Ψ_inv t_minus t_plus cyc_up cyc_tris D_minus D_plus
    hOri_cur ht_mp hCyc hCaps
  rcases hCaps with ⟨hDm_ori, hDm_chi, hDm_bdry, hDm_z,
    hDp_ori, hDp_chi, hDp_bdry, hDp_z, hCaps_disj⟩
  have ⟨hM_ge3, hLen_tris, hUp_nd, hTris_nd, hTris_in_cur, hCyc_step⟩ := hCyc
  have hM_pos : 0 < cyc_up.length := by omega

  let a_list : List R3 := cyc_up.map (fun e => spbEdgePt3D Ψ_inv e t_minus)
  let b_list : List R3 := cyc_up.map (fun e => spbEdgePt3D Ψ_inv e t_plus)
  let L_minus : List R3 := a_list ++ a_list.take 1
  let L_plus : List R3 := b_list ++ b_list.take 1
  let K_rem : List AnnTri3 := spbExRemSurf K_cur Ψ_inv t_minus t_plus cyc_up cyc_tris
  let K_all : List AnnTri3 := K_rem ++ D_minus ++ D_plus
  let pcsOf : Fin cyc_up.length → List AnnTri3 := fun m =>
    spbExPieceAt Ψ_inv t_minus t_plus (cyc_up[m.val]'m.isLt)
      (cyc_up[(m.val + 1) % cyc_up.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)))
  let Q_of : Fin cyc_up.length → Set R3 := fun m =>
    convexHull ℝ ({
      a_list[m.val]'(by simp [a_list]),
      a_list[(m.val + 1) % cyc_up.length]'(by
        simp [a_list]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)),
      b_list[m.val]'(by simp [b_list]),
      b_list[(m.val + 1) % cyc_up.length]'(by
        simp [b_list]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))} : Set R3)
  let T_mid : Set R3 := ⋃ m : Fin cyc_up.length, Q_of m

  
  have hSet3_rot1 : ∀ a b c : R3, ({b, c, a} : Set R3) = {a, b, c} := by
    intro a b c; rw [Set.pair_comm c a, Set.insert_comm b a]
  have hSet3_rot2 : ∀ a b c : R3, ({c, a, b} : Set R3) = {a, b, c} := by
    intro a b c; rw [Set.insert_comm c a, Set.pair_comm c b]
  have hTriVertCases : ∀ {τ : AnnTri3} {e₁ e₂ : R3 × R3},
      ((e₁.1 = e₂.1 ∧
        (τ = (e₁.1, e₁.2, e₂.2) ∨ τ = (e₁.2, e₂.2, e₁.1) ∨ τ = (e₂.2, e₁.1, e₁.2))) ∨
       (e₁.2 = e₂.2 ∧
        (τ = (e₁.2, e₂.1, e₁.1) ∨ τ = (e₂.1, e₁.1, e₁.2) ∨ τ = (e₁.1, e₁.2, e₂.1)))) →
      (e₁.1 = e₂.1 ∧ spbTriVertSet τ = {e₁.1, e₁.2, e₂.2}) ∨
      (e₁.2 = e₂.2 ∧ spbTriVertSet τ = {e₁.2, e₂.1, e₁.1}) := by
    intro τ e₁ e₂ h
    rcases h with ⟨h1, rfl | rfl | rfl⟩ | ⟨h2, rfl | rfl | rfl⟩
    · exact Or.inl ⟨h1, rfl⟩
    · exact Or.inl ⟨h1, hSet3_rot1 _ _ _⟩
    · exact Or.inl ⟨h1, hSet3_rot2 _ _ _⟩
    · exact Or.inr ⟨h2, rfl⟩
    · exact Or.inr ⟨h2, hSet3_rot1 _ _ _⟩
    · exact Or.inr ⟨h2, hSet3_rot2 _ _ _⟩

  
  have hMem_verts_iff : ∀ (S : List AnnTri3) (v : R3),
      v ∈ annSurfVerts S ↔ ∃ t ∈ S, v ∈ spbTriVertSet t := by
    intro S v
    unfold annSurfVerts spbTriVertSet
    rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
    simp only [List.mem_cons, List.not_mem_nil, or_false,
      Set.mem_insert_iff, Set.mem_singleton_iff]

  have hVert_in_carrier : ∀ (S : List AnnTri3) (v : R3),
      v ∈ annSurfVerts S → v ∈ annSurfCarrier S := by
    intro S v hv
    rcases (hMem_verts_iff S v).mp hv with ⟨t, ht, hvt⟩
    exact ⟨t, ht, subset_convexHull ℝ _ hvt⟩

  have hBdrySubCarrier : ∀ S : List AnnTri3, annBdryCarrier S ⊆ annSurfCarrier S := by
    rintro S y ⟨e, he_bdry, hy_seg⟩
    have he_dir : e ∈ annDirEdges S := (List.mem_filter.mp he_bdry).1
    rcases List.mem_flatMap.mp he_dir with ⟨t, ht, het⟩
    refine ⟨t, ht, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at het
    rcases het with rfl | rfl | rfl <;>
      exact (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)) hy_seg

  have hCarrier_append : ∀ A B : List AnnTri3,
      annSurfCarrier (A ++ B) = annSurfCarrier A ∪ annSurfCarrier B := by
    intro A B
    ext y
    simp only [annSurfCarrier, List.mem_append, Set.mem_setOf_eq, Set.mem_union]
    exact ⟨fun ⟨t, ht, hy⟩ => ht.elim (fun h => Or.inl ⟨t, h, hy⟩) (fun h => Or.inr ⟨t, h, hy⟩),
      fun h => h.elim (fun ⟨t, ht, hy⟩ => ⟨t, Or.inl ht, hy⟩)
        (fun ⟨t, ht, hy⟩ => ⟨t, Or.inr ht, hy⟩)⟩

  
  obtain ⟨ha_nd, hb_nd, hDisj_ab, hDisj_ab_Vcur, hConf_keep_pcs, hConf_pcs_pcs⟩ :=
    spb_excision_pts_disjoint_and_inter_tri_conforming K_cur Ψ_inv t_minus t_plus
      cyc_up cyc_tris hOri_cur ht_mp hCyc

  obtain ⟨hKrem_nd, hKrem_dir_nd, hKrem_fans, hKrem_bdry_perm,
      hKrem_verts_eq, hKrem_chi, hChord_a, hNoAll_a, hChord_brev, hNoAll_brev⟩ :=
    spb_excision_comb_fans_bdry_and_chi K_cur Ψ_inv t_minus t_plus
      cyc_up cyc_tris hOri_cur ht_mp hCyc ⟨ha_nd, hb_nd, hDisj_ab, hDisj_ab_Vcur⟩

  have hMem_Krem_iff : ∀ σ : AnnTri3,
      σ ∈ K_rem ↔ (σ ∈ K_cur ∧ σ ∉ cyc_tris) ∨ ∃ m : Fin cyc_up.length, σ ∈ pcsOf m := by
    intro σ
    dsimp only [K_rem, spbExRemSurf, pcsOf]
    rw [List.mem_append, List.mem_filter, List.mem_flatMap]
    simp only [decide_eq_true_eq, List.mem_finRange, true_and]

  
  have hS1_at : ∀ m : Fin cyc_up.length,
      let hm_tr : m.val < cyc_tris.length := by rw [hLen_tris]; exact m.isLt
      let τ_m := cyc_tris[m.val]'hm_tr
      let am := a_list[m.val]'(by simp [a_list])
      let amp1 := a_list[(m.val + 1) % cyc_up.length]'(by
        simp [a_list]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))
      let bm := b_list[m.val]'(by simp [b_list])
      let bmp1 := b_list[(m.val + 1) % cyc_up.length]'(by
        simp [b_list]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))
      τ_m ∈ K_cur ∧
      (∀ σ ∈ pcsOf m, ¬ Collinear ℝ (spbTriVertSet σ) ∧ annTriSet σ ⊆ annTriSet τ_m) ∧
      (∀ σ ∈ pcsOf m,
        (∀ y ∈ annTriSet σ, (Ψ_inv y) 2 ≤ t_minus) ∨
        (∀ y ∈ annTriSet σ, t_plus ≤ (Ψ_inv y) 2)) ∧
      (∀ σ₁ ∈ pcsOf m, ∀ σ₂ ∈ pcsOf m,
        annTriSet σ₁ ∩ annTriSet σ₂ =
          convexHull ℝ (spbTriVertSet σ₁ ∩ spbTriVertSet σ₂)) ∧
      Q_of m = {y ∈ annTriSet τ_m | t_minus ≤ (Ψ_inv y) 2 ∧ (Ψ_inv y) 2 ≤ t_plus} ∧
      annTriSet τ_m = annSurfCarrier (pcsOf m) ∪ Q_of m ∧
      (∀ σ ∈ pcsOf m,
        {y ∈ annTriSet σ | (Ψ_inv y) 2 = t_minus} =
          convexHull ℝ (spbTriVertSet σ ∩ ({am, amp1} : Set R3)) ∧
        {y ∈ annTriSet σ | (Ψ_inv y) 2 = t_plus} =
          convexHull ℝ (spbTriVertSet σ ∩ ({bm, bmp1} : Set R3))) := by
    intro m hm_tr τ_m am amp1 bm bmp1
    let mp1 : Fin cyc_up.length := ⟨(m.val + 1) % cyc_up.length, Nat.mod_lt _ hM_pos⟩
    have hmp1_tr : mp1.val < cyc_tris.length := by rw [hLen_tris]; exact mp1.isLt
    obtain ⟨hτ_Kcur, B_m, hBm⟩ := hTris_in_cur τ_m (List.getElem_mem hm_tr)
    obtain ⟨hlo_m, hhi_m, _, _, hCases_raw, _⟩ := hCyc_step m hm_tr
    obtain ⟨hlo_mp1, hhi_mp1, _, _, _, _⟩ := hCyc_step mp1 hmp1_tr
    have hCases_set := hTriVertCases hCases_raw
    obtain ⟨_, hP1, hP2, hP3, hQ_eq, hPart, hSlices⟩ :=
      spb_single_tri_double_cut_and_trapezoid Ψ_inv B_m t_minus t_plus
        (cyc_up[m.val]'m.isLt) (cyc_up[mp1.val]'mp1.isLt) τ_m
        (hOri_cur.2.2.1 τ_m hτ_Kcur) hBm ht_mp hlo_m hhi_m hlo_mp1 hhi_mp1 hCases_set
    have ham_eq : am = spbEdgePt3D Ψ_inv (cyc_up[m.val]'m.isLt) t_minus := by simp [am, a_list]
    have hamp1_eq : amp1 = spbEdgePt3D Ψ_inv (cyc_up[mp1.val]'mp1.isLt) t_minus := by
      simp [amp1, a_list, mp1]
    have hbm_eq : bm = spbEdgePt3D Ψ_inv (cyc_up[m.val]'m.isLt) t_plus := by simp [bm, b_list]
    have hbmp1_eq : bmp1 = spbEdgePt3D Ψ_inv (cyc_up[mp1.val]'mp1.isLt) t_plus := by
      simp [bmp1, b_list, mp1]
    have hQ_same : Q_of m = convexHull ℝ ({
        spbEdgePt3D Ψ_inv (cyc_up[m.val]'m.isLt) t_minus,
        spbEdgePt3D Ψ_inv (cyc_up[mp1.val]'mp1.isLt) t_minus,
        spbEdgePt3D Ψ_inv (cyc_up[m.val]'m.isLt) t_plus,
        spbEdgePt3D Ψ_inv (cyc_up[mp1.val]'mp1.isLt) t_plus} : Set R3) := by
      dsimp only [Q_of]
      rw [← ham_eq, ← hamp1_eq, ← hbm_eq, ← hbmp1_eq]
    refine ⟨hτ_Kcur, hP1, hP2, hP3, hQ_same.trans hQ_eq, hQ_same ▸ hPart, ?_⟩
    intro σ hσ
    rw [ham_eq, hamp1_eq, hbm_eq, hbmp1_eq]
    exact hSlices σ hσ

  
  have hZa : ∀ x ∈ a_list, (Ψ_inv x) 2 = t_minus := by
    intro x hx
    rcases List.mem_iff_getElem.mp hx with ⟨k, hk, rfl⟩
    let m : Fin cyc_up.length := ⟨k, by simpa [a_list] using hk⟩
    have hm_tr : m.val < cyc_tris.length := by rw [hLen_tris]; exact m.isLt
    obtain ⟨hlo_m, _, _, _, _, _⟩ := hCyc_step m hm_tr
    obtain ⟨_, _, hSides_m, _, hQ_m, _, _⟩ := hS1_at m
    have hx_in_Q : a_list[m.val]'(by simp [a_list]) ∈ Q_of m :=
      subset_convexHull ℝ _ (by simp)
    rw [hQ_m] at hx_in_Q
    have hge : t_minus ≤ (Ψ_inv (a_list[m.val]'(by simp [a_list]))) 2 := hx_in_Q.2.1
    let e_m := cyc_up[m.val]'m.isLt
    let e_mp1 := cyc_up[(m.val + 1) % cyc_up.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))
    have ham_eq : a_list[m.val]'(by simp [a_list]) = spbEdgePt3D Ψ_inv e_m t_minus := by
      simp [a_list, e_m]
    have hle : (Ψ_inv (a_list[m.val]'(by simp [a_list]))) 2 ≤ t_minus := by
      by_cases hdec : @decide (e_m.1 = e_mp1.1) (Classical.propDecidable _) = true
      · let σ₀ : AnnTri3 := (e_m.1, spbEdgePt3D Ψ_inv e_m t_minus, spbEdgePt3D Ψ_inv e_mp1 t_minus)
        have hσ₀_mem : σ₀ ∈ pcsOf m := by
          dsimp only [pcsOf, spbExPieceAt]; rw [if_pos hdec]; simp [σ₀, e_m, e_mp1]
        rcases hSides_m σ₀ hσ₀_mem with hLe | hGe
        · rw [ham_eq]; exact hLe _ (subset_convexHull ℝ _ (by simp [σ₀]))
        · exfalso
          have := hGe e_m.1 (subset_convexHull ℝ _ (by simp [σ₀]))
          linarith
      · let σ₀ : AnnTri3 := (spbEdgePt3D Ψ_inv e_mp1 t_minus, e_m.1, spbEdgePt3D Ψ_inv e_m t_minus)
        have hσ₀_mem : σ₀ ∈ pcsOf m := by
          dsimp only [pcsOf, spbExPieceAt]; rw [if_neg hdec]; simp [σ₀, e_m, e_mp1]
        rcases hSides_m σ₀ hσ₀_mem with hLe | hGe
        · rw [ham_eq]; exact hLe _ (subset_convexHull ℝ _ (by simp [σ₀]))
        · exfalso
          have := hGe e_m.1 (subset_convexHull ℝ _ (by simp [σ₀]))
          linarith
    exact le_antisymm hle hge

  have hZb : ∀ x ∈ b_list, (Ψ_inv x) 2 = t_plus := by
    intro x hx
    rcases List.mem_iff_getElem.mp hx with ⟨k, hk, rfl⟩
    let m : Fin cyc_up.length := ⟨k, by simpa [b_list] using hk⟩
    have hm_tr : m.val < cyc_tris.length := by rw [hLen_tris]; exact m.isLt
    obtain ⟨_, hhi_m, _, _, _, _⟩ := hCyc_step m hm_tr
    obtain ⟨_, _, hSides_m, _, hQ_m, _, _⟩ := hS1_at m
    have hx_in_Q : b_list[m.val]'(by simp [b_list]) ∈ Q_of m :=
      subset_convexHull ℝ _ (by simp)
    rw [hQ_m] at hx_in_Q
    have hle : (Ψ_inv (b_list[m.val]'(by simp [b_list]))) 2 ≤ t_plus := hx_in_Q.2.2
    let e_m := cyc_up[m.val]'m.isLt
    let e_mp1 := cyc_up[(m.val + 1) % cyc_up.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))
    have hbm_eq : b_list[m.val]'(by simp [b_list]) = spbEdgePt3D Ψ_inv e_m t_plus := by
      simp [b_list, e_m]
    have hge : t_plus ≤ (Ψ_inv (b_list[m.val]'(by simp [b_list]))) 2 := by
      by_cases hdec : @decide (e_m.1 = e_mp1.1) (Classical.propDecidable _) = true
      · let σ₀ : AnnTri3 := (spbEdgePt3D Ψ_inv e_m t_plus, e_m.2, e_mp1.2)
        have hσ₀_mem : σ₀ ∈ pcsOf m := by
          dsimp only [pcsOf, spbExPieceAt]; rw [if_pos hdec]; simp [σ₀, e_m, e_mp1]
        rcases hSides_m σ₀ hσ₀_mem with hLe | hGe
        · exfalso
          have := hLe e_m.2 (subset_convexHull ℝ _ (by simp [σ₀]))
          linarith
        · rw [hbm_eq]; exact hGe _ (subset_convexHull ℝ _ (by simp [σ₀]))
      · let σ₀ : AnnTri3 := (e_m.2, spbEdgePt3D Ψ_inv e_mp1 t_plus, spbEdgePt3D Ψ_inv e_m t_plus)
        have hσ₀_mem : σ₀ ∈ pcsOf m := by
          dsimp only [pcsOf, spbExPieceAt]; rw [if_neg hdec]; simp [σ₀, e_m, e_mp1]
        rcases hSides_m σ₀ hσ₀_mem with hLe | hGe
        · exfalso
          have := hLe e_m.2 (subset_convexHull ℝ _ (by simp [σ₀]))
          linarith
        · rw [hbm_eq]; exact hGe _ (subset_convexHull ℝ _ (by simp [σ₀]))
    exact le_antisymm hle hge

  
  have hOri_Krem : IsOrientedTriSurf2 K_rem := by
    refine ⟨hKrem_nd, hKrem_dir_nd, ?_, ?_, hKrem_fans⟩
    · intro σ hσ
      rcases (hMem_Krem_iff σ).mp hσ with ⟨hσ_cur, _⟩ | ⟨m, hσ_pcs⟩
      · exact hOri_cur.2.2.1 σ hσ_cur
      · exact ((hS1_at m).2.1 σ hσ_pcs).1
    · intro σ₁ hσ₁ σ₂ hσ₂
      rcases (hMem_Krem_iff σ₁).mp hσ₁ with ⟨h1_cur, h1_not⟩ | ⟨m₁, h1_pcs⟩ <;>
      rcases (hMem_Krem_iff σ₂).mp hσ₂ with ⟨h2_cur, h2_not⟩ | ⟨m₂, h2_pcs⟩
      · exact hOri_cur.2.2.2.1 σ₁ h1_cur σ₂ h2_cur
      · exact hConf_keep_pcs σ₁ h1_cur h1_not m₂ σ₂ h2_pcs
      · rw [Set.inter_comm (annTriSet σ₁),
            Set.inter_comm ({σ₁.1, σ₁.2.1, σ₁.2.2} : Set R3)]
        exact hConf_keep_pcs σ₂ h2_cur h2_not m₁ σ₁ h1_pcs
      · by_cases hm : m₁ = m₂
        · subst hm
          exact (hS1_at m₁).2.2.2.1 σ₁ h1_pcs σ₂ h2_pcs
        · exact hConf_pcs_pcs m₁ m₂ hm σ₁ h1_pcs σ₂ h2_pcs

  
  have hKeep_in_Krem : ∀ t ∈ K_cur, t ∉ cyc_tris → t ∈ K_rem :=
    fun t ht hnot => (hMem_Krem_iff t).mpr (Or.inl ⟨ht, hnot⟩)

  have hNew_sides : ∀ σ ∈ K_rem, (∀ t ∈ K_cur, t ∉ cyc_tris → σ ≠ t) →
      (∀ y ∈ annTriSet σ, (Ψ_inv y) 2 ≤ t_minus) ∨
      (∀ y ∈ annTriSet σ, t_plus ≤ (Ψ_inv y) 2) := by
    intro σ hσ hNotKeep
    rcases (hMem_Krem_iff σ).mp hσ with ⟨hσ_cur, hσ_not⟩ | ⟨m, hσ_pcs⟩
    · exact False.elim (hNotKeep σ hσ_cur hσ_not rfl)
    · exact (hS1_at m).2.2.1 σ hσ_pcs

  
  have hComp_Tmid : IsCompact T_mid := by
    refine isCompact_iUnion fun m => ?_
    exact Set.Finite.isCompact_convexHull (𝕜 := ℝ)
      ((((Set.finite_singleton _).insert _).insert _).insert _)

  have hTmid_sub_Kcur : T_mid ⊆ annSurfCarrier K_cur := by
    intro y hy
    rcases Set.mem_iUnion.mp hy with ⟨m, hy_Qm⟩
    obtain ⟨hτ_cur, _, _, _, hQ_eq, _, _⟩ := hS1_at m
    rw [hQ_eq] at hy_Qm
    exact ⟨_, hτ_cur, hy_Qm.1⟩

  have hKrem_sub_Kcur : annSurfCarrier K_rem ⊆ annSurfCarrier K_cur := by
    rintro y ⟨σ, hσ, hy_σ⟩
    rcases (hMem_Krem_iff σ).mp hσ with ⟨hσ_cur, _⟩ | ⟨m, hσ_pcs⟩
    · exact ⟨σ, hσ_cur, hy_σ⟩
    · exact ⟨_, (hS1_at m).1, ((hS1_at m).2.1 σ hσ_pcs).2 hy_σ⟩

  have hKcur_sub_union : annSurfCarrier K_cur ⊆ annSurfCarrier K_rem ∪ T_mid := by
    rintro y ⟨t, ht_cur, hy_t⟩
    by_cases ht_cyc : t ∈ cyc_tris
    · rcases List.mem_iff_getElem.mp ht_cyc with ⟨k, hk_tr, rfl⟩
      let m : Fin cyc_up.length := ⟨k, by rw [← hLen_tris]; exact hk_tr⟩
      obtain ⟨_, _, _, _, _, hPart_m, _⟩ := hS1_at m
      have hy_part : y ∈ annSurfCarrier (pcsOf m) ∪ Q_of m := by
        rwa [← hPart_m]
      rcases hy_part with ⟨σ, hσ_pcs, hy_σ⟩ | hy_Qm
      · exact Or.inl ⟨σ, (hMem_Krem_iff σ).mpr (Or.inr ⟨m, hσ_pcs⟩), hy_σ⟩
      · exact Or.inr (Set.mem_iUnion.mpr ⟨m, hy_Qm⟩)
    · exact Or.inl ⟨t, hKeep_in_Krem t ht_cur ht_cyc, hy_t⟩

  
  have hRevCyc_iff : ∀ (L : List R3) (hL3 : 3 ≤ L.length) (e : R3 × R3),
      e ∈ cycleDirEdges L.reverse ↔
        ∃ m : Fin L.length,
          e = (L[(m.val + 1) % L.length]'(Nat.mod_lt _ (by omega)), L[m.val]'m.isLt) := by
    intro L hL3 e
    have hL_pos : 0 < L.length := by omega
    have hLen_rev : L.reverse.length = L.length := List.length_reverse
    unfold cycleDirEdges
    rw [List.mem_map]
    constructor
    · rintro ⟨k, _, rfl⟩
      have hk_lt : k.val < L.length := hLen_rev ▸ k.isLt
      let knxt : ℕ := (k.val + 1) % L.length
      have hknxt_lt : knxt < L.length := Nat.mod_lt _ hL_pos
      let m : Fin L.length := ⟨L.length - 1 - knxt, by omega⟩
      refine ⟨m, ?_⟩
      have hfst : L.reverse[k.val]'k.isLt =
          L[(m.val + 1) % L.length]'(Nat.mod_lt _ hL_pos) := by
        rw [List.getElem_reverse]
        have hIdx : L.length - 1 - k.val = (m.val + 1) % L.length := by
          by_cases hk1 : k.val + 1 < L.length
          · have hkn_eq : knxt = k.val + 1 := Nat.mod_eq_of_lt hk1
            have hm1_eq : m.val + 1 = L.length - 1 - k.val := by dsimp only [m]; omega
            rw [hm1_eq, Nat.mod_eq_of_lt (by omega)]
          · have hk_eq : k.val = L.length - 1 := by omega
            have hkn_eq : knxt = 0 := by
              dsimp only [knxt]; rw [show k.val + 1 = L.length by omega, Nat.mod_self]
            have hm1_eq : m.val + 1 = L.length := by dsimp only [m]; omega
            rw [hm1_eq, Nat.mod_self]; omega
        simp only [hIdx]
      have hsnd : L.reverse[(k.val + 1) % L.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
          L[m.val]'m.isLt := by
        rw [List.getElem_reverse]
        have hmod_eq : (k.val + 1) % L.reverse.length = knxt :=
          congrArg ((k.val + 1) % ·) hLen_rev
        have hIdx : L.length - 1 - ((k.val + 1) % L.reverse.length) = m.val := by
          rw [hmod_eq]
        simp only [hIdx]
      exact Prod.ext hfst hsnd
    · rintro ⟨m, rfl⟩
      let k_val : ℕ := if m.val + 1 < L.length then L.length - 2 - m.val else L.length - 1
      have hk_lt_L : k_val < L.length := by dsimp only [k_val]; split_ifs <;> omega
      have hk_lt_rev : k_val < L.reverse.length := hLen_rev.symm ▸ hk_lt_L
      refine ⟨⟨k_val, hk_lt_rev⟩, List.mem_finRange _, ?_⟩
      have hfst : L.reverse[k_val]'hk_lt_rev =
          L[(m.val + 1) % L.length]'(Nat.mod_lt _ hL_pos) := by
        rw [List.getElem_reverse]
        have hIdx : L.length - 1 - k_val = (m.val + 1) % L.length := by
          by_cases hm1 : m.val + 1 < L.length
          · have hk_eq : k_val = L.length - 2 - m.val := if_pos hm1
            rw [Nat.mod_eq_of_lt hm1]; omega
          · have hk_eq : k_val = L.length - 1 := if_neg hm1
            have hm_eq : m.val + 1 = L.length := by have := m.isLt; omega
            rw [hm_eq, Nat.mod_self]; omega
        simp only [hIdx]
      have hsnd : L.reverse[(k_val + 1) % L.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk_lt_rev)) =
          L[m.val]'m.isLt := by
        rw [List.getElem_reverse]
        have hIdx : L.length - 1 - ((k_val + 1) % L.reverse.length) = m.val := by
          rw [hLen_rev]
          by_cases hm1 : m.val + 1 < L.length
          · have hk_eq : k_val = L.length - 2 - m.val := if_pos hm1
            have hk1_eq : k_val + 1 = L.length - 1 - m.val := by omega
            rw [hk1_eq, Nat.mod_eq_of_lt (by omega)]; omega
          · have hk_eq : k_val = L.length - 1 := if_neg hm1
            have hk1_eq : k_val + 1 = L.length := by omega
            rw [hk1_eq, Nat.mod_self]; have := m.isLt; omega
        simp only [hIdx]
      exact Prod.ext hfst hsnd

  have hMem_cycRevA : ∀ m : Fin cyc_up.length,
      (a_list[(m.val + 1) % cyc_up.length]'(by
        simp [a_list]; exact Nat.mod_lt _ hM_pos),
       a_list[m.val]'(by simp [a_list])) ∈ cycleDirEdges a_list.reverse := by
    intro m
    rw [hRevCyc_iff a_list (by simpa [a_list] using hM_ge3)]
    exact ⟨⟨m.val, by simp [a_list]⟩, by simp [a_list]⟩

  have hFrom_cycRevA : ∀ e ∈ cycleDirEdges a_list.reverse,
      ∃ m : Fin cyc_up.length,
        e = (a_list[(m.val + 1) % cyc_up.length]'(by
          simp [a_list]; exact Nat.mod_lt _ hM_pos),
         a_list[m.val]'(by simp [a_list])) := by
    intro e he
    rw [hRevCyc_iff a_list (by simpa [a_list] using hM_ge3)] at he
    rcases he with ⟨m, rfl⟩
    exact ⟨⟨m.val, by simpa [a_list] using m.isLt⟩, by simp [a_list]⟩

  have hMem_cycB : ∀ m : Fin cyc_up.length,
      (b_list[m.val]'(by simp [b_list]),
       b_list[(m.val + 1) % cyc_up.length]'(by
        simp [b_list]; exact Nat.mod_lt _ hM_pos)) ∈ cycleDirEdges b_list := by
    intro m
    unfold cycleDirEdges
    rw [List.mem_map]
    refine ⟨⟨m.val, by simp [b_list]⟩, List.mem_finRange _, ?_⟩
    simp [b_list]

  have hChain_eq : ∀ (pts : List R3) (hpts : 3 ≤ pts.length),
      polyChain3D (pts ++ pts.take 1) =
        {y : R3 | ∃ m : Fin pts.length,
          y ∈ segment ℝ (pts[m.val]'m.isLt)
            (pts[(m.val + 1) % pts.length]'(Nat.mod_lt _ (by omega)))} := by
    intro pts hpts
    have hlen_app : (pts ++ pts.take 1).length = pts.length + 1 := by
      rw [List.length_append, List.length_take]; omega
    ext y
    unfold polyChain3D
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨i, hy_seg⟩
      have hi_lt : i.val < pts.length := by have := i.isLt; omega
      refine ⟨⟨i.val, hi_lt⟩, ?_⟩
      have h0 : (pts ++ pts.take 1)[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)) =
          pts[i.val]'hi_lt := List.getElem_append_left hi_lt
      have h1 : (pts ++ pts.take 1)[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt) =
          pts[(i.val + 1) % pts.length]'(Nat.mod_lt _ (by omega)) := by
        by_cases hlt1 : i.val + 1 < pts.length
        · rw [List.getElem_append_left hlt1]
          congr 1; exact (Nat.mod_eq_of_lt hlt1).symm
        · have heq1 : i.val + 1 = pts.length := by omega
          rw [List.getElem_append_right (by omega)]
          simp [heq1]
      rwa [h0, h1] at hy_seg
    · rintro ⟨m, hy_seg⟩
      have hm_sub : m.val < (pts ++ pts.take 1).length - 1 := by omega
      refine ⟨⟨m.val, hm_sub⟩, ?_⟩
      have h0 : (pts ++ pts.take 1)[m.val]'(Nat.lt_of_lt_of_le hm_sub (Nat.sub_le _ _)) =
          pts[m.val]'m.isLt := List.getElem_append_left m.isLt
      have h1 : (pts ++ pts.take 1)[m.val + 1]'(Nat.add_lt_of_lt_sub hm_sub) =
          pts[(m.val + 1) % pts.length]'(Nat.mod_lt _ (by omega)) := by
        by_cases hlt1 : m.val + 1 < pts.length
        · rw [List.getElem_append_left hlt1]
          congr 1; exact (Nat.mod_eq_of_lt hlt1).symm
        · have heq1 : m.val + 1 = pts.length := by omega
          rw [List.getElem_append_right (by omega)]
          simp [heq1]
      rwa [h0, h1]

  have hLm_eq_bdry : polyChain3D L_minus = annBdryCarrier D_minus := by
    have ha_len3 : 3 ≤ a_list.length := by simpa [a_list] using hM_ge3
    rw [hChain_eq a_list ha_len3]
    ext y
    simp only [annBdryCarrier, Set.mem_setOf_eq]
    constructor
    · rintro ⟨m, hy_seg⟩
      let m' : Fin cyc_up.length := ⟨m.val, by simpa [a_list] using m.isLt⟩
      have he_rev := hMem_cycRevA m'
      have he_bdry : (a_list[(m'.val + 1) % cyc_up.length]'(by
          simp [a_list]; exact Nat.mod_lt _ hM_pos),
          a_list[m'.val]'(by simp [a_list])) ∈ annBdryEdges D_minus :=
        hDm_bdry.mem_iff.mpr he_rev
      refine ⟨_, he_bdry, ?_⟩
      rw [segment_symm]
      simpa [m', a_list] using hy_seg
    · rintro ⟨e, he_bdry, hy_seg⟩
      have he_rev : e ∈ cycleDirEdges a_list.reverse := hDm_bdry.mem_iff.mp he_bdry
      obtain ⟨m, rfl⟩ := hFrom_cycRevA e he_rev
      refine ⟨⟨m.val, by simp [a_list]⟩, ?_⟩
      rw [segment_symm] at hy_seg
      simpa [a_list] using hy_seg

  have hLp_eq_bdry : polyChain3D L_plus = annBdryCarrier D_plus := by
    have hb_len3 : 3 ≤ b_list.length := by simpa [b_list] using hM_ge3
    rw [hChain_eq b_list hb_len3]
    ext y
    simp only [annBdryCarrier, Set.mem_setOf_eq]
    constructor
    · rintro ⟨m, hy_seg⟩
      let m' : Fin cyc_up.length := ⟨m.val, by simpa [b_list] using m.isLt⟩
      have he_bdry : (b_list[m'.val]'(by simp [b_list]),
          b_list[(m'.val + 1) % cyc_up.length]'(by
            simp [b_list]; exact Nat.mod_lt _ hM_pos)) ∈ annBdryEdges D_plus :=
        hDp_bdry.mem_iff.mpr (hMem_cycB m')
      refine ⟨_, he_bdry, ?_⟩
      simpa [m', b_list] using hy_seg
    · rintro ⟨e, he_bdry, hy_seg⟩
      have he_cyc : e ∈ cycleDirEdges b_list := hDp_bdry.mem_iff.mp he_bdry
      unfold cycleDirEdges at he_cyc
      rcases List.mem_map.mp he_cyc with ⟨m, _, rfl⟩
      exact ⟨m, hy_seg⟩

  
  have hConvLt : ∀ (B : R3 →ᵃ[ℝ] R3) (c : ℝ), Convex ℝ {z : R3 | (B z) 2 < c} := by
    intro B c x hx y hy α β hα hβ hαβ
    change (B (α • x + β • y)) 2 < c
    change (B x) 2 < c at hx
    change (B y) 2 < c at hy
    rw [Convex.combo_affine_apply hαβ]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · have hβ1 : β = 1 := by linarith
      subst hβ1; linarith
    · calc α * (B x) 2 + β * (B y) 2
          < α * c + β * c :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx hα_pos)
              (mul_le_mul_of_nonneg_left (le_of_lt hy) hβ)
        _ = (α + β) * c := by ring
        _ = c := by rw [hαβ, one_mul]

  have hConvGt : ∀ (B : R3 →ᵃ[ℝ] R3) (c : ℝ), Convex ℝ {z : R3 | c < (B z) 2} := by
    intro B c x hx y hy α β hα hβ hαβ
    change c < (B (α • x + β • y)) 2
    change c < (B x) 2 at hx
    change c < (B y) 2 at hy
    rw [Convex.combo_affine_apply hαβ]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · have hβ1 : β = 1 := by linarith
      subst hβ1; linarith
    · calc c = (α + β) * c := by rw [hαβ, one_mul]
        _ = α * c + β * c := by ring
        _ < α * (B x) 2 + β * (B y) 2 :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx hα_pos)
              (mul_le_mul_of_nonneg_left (le_of_lt hy) hβ)

  have hInter_Krem_Tmid :
      annSurfCarrier K_rem ∩ T_mid ⊆ annSurfCarrier D_minus ∪ annSurfCarrier D_plus := by
    rintro y ⟨⟨σ, hσ, hy_σ⟩, hy_Tmid⟩
    rcases Set.mem_iUnion.mp hy_Tmid with ⟨m', hy_Qm'⟩
    obtain ⟨hτ'_cur, _, _, _, hQ'_eq, _, _⟩ := hS1_at m'
    rw [hQ'_eq] at hy_Qm'
    rcases hy_Qm' with ⟨hy_τ', hy_ge_tm, hy_le_tp⟩
    rcases (hMem_Krem_iff σ).mp hσ with ⟨hσ_cur, hσ_not⟩ | ⟨m, hσ_pcs⟩
    · exfalso
      let hm'_tr : m'.val < cyc_tris.length := by rw [hLen_tris]; exact m'.isLt
      let mp1' : Fin cyc_up.length := ⟨(m'.val + 1) % cyc_up.length, Nat.mod_lt _ hM_pos⟩
      let hmp1'_tr : mp1'.val < cyc_tris.length := by rw [hLen_tris]; exact mp1'.isLt
      let τ' := cyc_tris[m'.val]'hm'_tr
      obtain ⟨_, B', hB'⟩ := hTris_in_cur τ' (List.getElem_mem hm'_tr)
      obtain ⟨hlo_1, hhi_1, _, _, hCases', hNotSub_1⟩ := hCyc_step m' hm'_tr
      obtain ⟨hlo_2, hhi_2, _, _, _, hNotSub_2⟩ := hCyc_step mp1' hmp1'_tr
      have hy_inter : y ∈ annTriSet σ ∩ annTriSet τ' := ⟨hy_σ, hy_τ'⟩
      rw [hOri_cur.2.2.2.1 σ hσ_cur τ' hτ'_cur] at hy_inter
      let I : Set R3 := ({σ.1, σ.2.1, σ.2.2} : Set R3) ∩ {τ'.1, τ'.2.1, τ'.2.2}
      change y ∈ convexHull ℝ I at hy_inter
      have hNo1 : ¬ ({(cyc_up[m'.val]'m'.isLt).1, (cyc_up[m'.val]'m'.isLt).2} : Set R3) ⊆
          spbTriVertSet σ := hNotSub_1 σ hσ_cur hσ_not
      have hNo2 : ¬ ({(cyc_up[mp1'.val]'mp1'.isLt).1, (cyc_up[mp1'.val]'mp1'.isLt).2} : Set R3) ⊆
          spbTriVertSet σ := hNotSub_2 σ hσ_cur hσ_not
      have hVτ'_sub : spbTriVertSet τ' ⊆ annTriSet τ' := subset_convexHull ℝ _
      have hy_B' : (B' y) 2 = (Ψ_inv y) 2 := congrArg (fun v : R3 => v 2) (hB' hy_τ').symm
      have hSide_I : (∀ w ∈ I, (B' w) 2 < t_minus) ∨ (∀ w ∈ I, t_plus < (B' w) 2) := by
        let e₁ := cyc_up[m'.val]'m'.isLt
        let e₂ := cyc_up[mp1'.val]'mp1'.isLt
        have hVτ'_eq := hTriVertCases hCases'
        rcases hVτ'_eq with ⟨he12, hVeq⟩ | ⟨he12, hVeq⟩
        · by_cases hin : e₁.1 ∈ I
          · left
            intro w hw
            have hw_σ : w ∈ spbTriVertSet σ := hw.1
            have hw_τ : w ∈ ({e₁.1, e₁.2, e₂.2} : Set R3) := hVeq ▸ hw.2
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw_τ
            rcases hw_τ with rfl | rfl | rfl
            · rw [← hB' (hVτ'_sub hin.2)]; exact hlo_1
            · exfalso; apply hNo1; intro z hz
              rcases Set.mem_insert_iff.mp hz with rfl | hz'
              · exact hin.1
              · rw [Set.mem_singleton_iff.mp hz']; exact hw_σ
            · exfalso; apply hNo2; intro z hz
              rcases Set.mem_insert_iff.mp hz with rfl | hz'
              · change e₂.1 ∈ spbTriVertSet σ; rw [← he12]; exact hin.1
              · rw [Set.mem_singleton_iff.mp hz']; exact hw_σ
          · right
            intro w hw
            have hw_τ_orig : w ∈ spbTriVertSet τ' := hw.2
            have hw_τ : w ∈ ({e₁.1, e₁.2, e₂.2} : Set R3) := hVeq ▸ hw.2
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw_τ
            rcases hw_τ with rfl | rfl | rfl
            · exact False.elim (hin hw)
            · rw [← hB' (hVτ'_sub hw_τ_orig)]; exact hhi_1
            · rw [← hB' (hVτ'_sub hw_τ_orig)]; exact hhi_2
        · by_cases hin : e₁.2 ∈ I
          · right
            intro w hw
            have hw_σ : w ∈ spbTriVertSet σ := hw.1
            have hw_τ : w ∈ ({e₁.2, e₂.1, e₁.1} : Set R3) := hVeq ▸ hw.2
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw_τ
            rcases hw_τ with rfl | rfl | rfl
            · rw [← hB' (hVτ'_sub hin.2)]; exact hhi_1
            · exfalso; apply hNo2; intro z hz
              rcases Set.mem_insert_iff.mp hz with rfl | hz'
              · exact hw_σ
              · rw [Set.mem_singleton_iff.mp hz']; change e₂.2 ∈ spbTriVertSet σ
                rw [← he12]; exact hin.1
            · exfalso; apply hNo1; intro z hz
              rcases Set.mem_insert_iff.mp hz with rfl | hz'
              · exact hw_σ
              · rw [Set.mem_singleton_iff.mp hz']; exact hin.1
          · left
            intro w hw
            have hw_τ_orig : w ∈ spbTriVertSet τ' := hw.2
            have hw_τ : w ∈ ({e₁.2, e₂.1, e₁.1} : Set R3) := hVeq ▸ hw.2
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw_τ
            rcases hw_τ with rfl | rfl | rfl
            · exact False.elim (hin hw)
            · rw [← hB' (hVτ'_sub hw_τ_orig)]; exact hlo_2
            · rw [← hB' (hVτ'_sub hw_τ_orig)]; exact hlo_1
      rcases hSide_I with hAllLt | hAllGt
      · have hy_lt : (B' y) 2 < t_minus :=
          convexHull_min hAllLt (hConvLt B' t_minus) hy_inter
        linarith
      · have hy_gt : t_plus < (B' y) 2 :=
          convexHull_min hAllGt (hConvGt B' t_plus) hy_inter
        linarith
    · obtain ⟨_, _, hSides_m, _, _, _, hSlices_m⟩ := hS1_at m
      rcases hSides_m σ hσ_pcs with hLe_tm | hGe_tp
      · left
        have hz_eq : (Ψ_inv y) 2 = t_minus := le_antisymm (hLe_tm y hy_σ) hy_ge_tm
        have hy_sl : y ∈ {z ∈ annTriSet σ | (Ψ_inv z) 2 = t_minus} := ⟨hy_σ, hz_eq⟩
        rw [(hSlices_m σ hσ_pcs).1] at hy_sl
        have hy_seg : y ∈ segment ℝ (a_list[m.val]'(by simp [a_list]))
            (a_list[(m.val + 1) % cyc_up.length]'(by
              simp [a_list]; exact Nat.mod_lt _ hM_pos)) := by
          rw [← convexHull_pair]
          exact convexHull_mono Set.inter_subset_right hy_sl
        apply hBdrySubCarrier D_minus
        rw [← hLm_eq_bdry, hChain_eq a_list (by simpa [a_list] using hM_ge3)]
        refine ⟨⟨m.val, by simp [a_list]⟩, ?_⟩
        simpa [a_list] using hy_seg
      · right
        have hz_eq : (Ψ_inv y) 2 = t_plus := le_antisymm hy_le_tp (hGe_tp y hy_σ)
        have hy_sl : y ∈ {z ∈ annTriSet σ | (Ψ_inv z) 2 = t_plus} := ⟨hy_σ, hz_eq⟩
        rw [(hSlices_m σ hσ_pcs).2] at hy_sl
        have hy_seg : y ∈ segment ℝ (b_list[m.val]'(by simp [b_list]))
            (b_list[(m.val + 1) % cyc_up.length]'(by
              simp [b_list]; exact Nat.mod_lt _ hM_pos)) := by
          rw [← convexHull_pair]
          exact convexHull_mono Set.inter_subset_right hy_sl
        apply hBdrySubCarrier D_plus
        rw [← hLp_eq_bdry, hChain_eq b_list (by simpa [b_list] using hM_ge3)]
        refine ⟨⟨m.val, by simp [b_list]⟩, ?_⟩
        simpa [b_list] using hy_seg

  
  have hTmid_Dm_ne : (T_mid ∩ annSurfCarrier D_minus).Nonempty := by
    let m0 : Fin cyc_up.length := ⟨0, hM_pos⟩
    let a0 : R3 := a_list[m0.val]'(by simp [a_list])
    refine ⟨a0, ?_, ?_⟩
    · exact Set.mem_iUnion.mpr ⟨m0, subset_convexHull ℝ _ (by simp [a0, m0])⟩
    · apply hBdrySubCarrier D_minus
      rw [← hLm_eq_bdry, hChain_eq a_list (by simpa [a_list] using hM_ge3)]
      exact ⟨⟨0, by simpa [a_list] using hM_pos⟩, left_mem_segment ℝ _ _⟩

  
  have hVertNotSeg : ∀ {x u w : R3},
      ¬ Collinear ℝ ({x, u, w} : Set R3) → x ∉ segment ℝ u w := by
    rintro x u w hnc ⟨a, b, _, _, hab, hEq⟩
    apply hnc
    rw [collinear_iff_of_mem (by simp : u ∈ ({x, u, w} : Set R3))]
    refine ⟨w - u, fun p hp => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · refine ⟨b, ?_⟩
      have ha : a = 1 - b := by linarith
      rw [← hEq, ha]
      ext i
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

  have hTwoEdgesInter : ∀ {x u w : R3},
      ¬ Collinear ℝ ({x, u, w} : Set R3) →
      segment ℝ x u ∩ segment ℝ x w ⊆ {x} := by
    rintro x u w hnc y ⟨⟨a₁, b₁, _, _, hab₁, hy₁⟩, ⟨a₂, b₂, _, _, hab₂, hy₂⟩⟩
    rw [Set.mem_singleton_iff]
    by_cases hb₁ : b₁ = 0
    · have ha₁ : a₁ = 1 := by linarith
      rw [← hy₁, ha₁, hb₁, one_smul, zero_smul, add_zero]
    · exfalso
      apply hnc
      rw [collinear_iff_of_mem (by simp : x ∈ ({x, u, w} : Set R3))]
      refine ⟨w - x, fun p hp => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with hpx | hpu | hpw
      · subst p; exact ⟨0, by simp⟩
      · subst p
        refine ⟨b₂ / b₁, ?_⟩
        have ha₁ : a₁ = 1 - b₁ := by linarith
        have ha₂ : a₂ = 1 - b₂ := by linarith
        have hEq_y : (1 - b₁) • x + b₁ • u = (1 - b₂) • x + b₂ • w := by
          rw [← ha₁, ← ha₂, hy₁, hy₂]
        ext i
        have hi := congrArg (fun q : R3 => q i) hEq_y
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi
        simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        have hbi : b₁ * (u i - x i) = b₂ * (w i - x i) := by linarith
        calc u i = (b₁ * (u i - x i)) / b₁ + x i := by field_simp [hb₁]; ring
          _ = (b₂ / b₁) * (w i - x i) + x i := by rw [hbi]; ring
      · subst p; exact ⟨1, by simp⟩

  have hEdgeInterSub : ∀ {τ_star : AnnTri3} {u w : R3} {A B : Set R3},
      ¬ Collinear ℝ (spbTriVertSet τ_star) →
      u ∈ spbTriVertSet τ_star →
      w ∈ spbTriVertSet τ_star →
      u ≠ w →
      A ⊆ ({u, w} : Set R3) →
      B ⊆ spbTriVertSet τ_star →
      convexHull ℝ A ∩ convexHull ℝ B ⊆ convexHull ℝ (A ∩ B) := by
    intro τ_star u w A B hNC hu hw huw hA hB y ⟨hyA, hyB⟩
    have hFindZ : ∃ z : R3, spbTriVertSet τ_star = {u, w, z} := by
      simp only [spbTriVertSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hw
      rcases hu with hu1 | hu2 | hu3 <;> rcases hw with hw1 | hw2 | hw3
      · exact absurd (hu1.trans hw1.symm) huw
      · refine ⟨τ_star.2.2, ?_⟩; rw [hu1, hw2]; rfl
      · refine ⟨τ_star.2.1, ?_⟩; rw [hu1, hw3]; dsimp only [spbTriVertSet]; rw [Set.pair_comm]
      · refine ⟨τ_star.2.2, ?_⟩; rw [hu2, hw1]; dsimp only [spbTriVertSet]; rw [Set.insert_comm]
      · exact absurd (hu2.trans hw2.symm) huw
      · refine ⟨τ_star.1, ?_⟩; rw [hu2, hw3]; exact (hSet3_rot1 _ _ _).symm
      · refine ⟨τ_star.2.1, ?_⟩; rw [hu3, hw1]; exact (hSet3_rot2 _ _ _).symm
      · refine ⟨τ_star.1, ?_⟩; rw [hu3, hw2]; dsimp only [spbTriVertSet]
        rw [Set.insert_comm τ_star.1 τ_star.2.1, Set.pair_comm τ_star.1 τ_star.2.2,
            Set.insert_comm τ_star.2.1 τ_star.2.2]
      · exact absurd (hu3.trans hw3.symm) huw
    obtain ⟨z, hV_eq⟩ := hFindZ
    have hNC_uwz : ¬ Collinear ℝ ({u, w, z} : Set R3) := hV_eq ▸ hNC
    have hB_uwz : B ⊆ ({u, w, z} : Set R3) := hV_eq ▸ hB
    by_cases huB : u ∈ B <;> by_cases hwB : w ∈ B
    · have hAB : A ⊆ A ∩ B := fun q hq =>
        ⟨hq, by rcases hA hq with hq_u | hq_w <;> (subst q; assumption)⟩
      exact convexHull_mono hAB hyA
    · have hB_uz : B ⊆ ({u, z} : Set R3) := by
        intro q hq
        rcases hB_uwz hq with hqu | hqw | hqz
        · subst q; simp
        · subst q; exact False.elim (hwB hq)
        · subst q; simp
      have hy_seg1 : y ∈ segment ℝ u w := by
        rw [← convexHull_pair]; exact convexHull_mono hA hyA
      have hy_seg2 : y ∈ segment ℝ u z := by
        rw [← convexHull_pair]; exact convexHull_mono hB_uz hyB
      have hy_eq_u : y = u := Set.mem_singleton_iff.mp
        (hTwoEdgesInter hNC_uwz ⟨hy_seg1, hy_seg2⟩)
      subst y
      have huA : u ∈ A := by
        by_contra hnot
        have hA_w : A ⊆ {w} := fun q hq => by
          rcases hA hq with hqu | hqw
          · subst q; exact False.elim (hnot hq)
          · exact hqw
        have hu_in_w : u ∈ convexHull ℝ ({w} : Set R3) := convexHull_mono hA_w hyA
        rw [convexHull_singleton, Set.mem_singleton_iff] at hu_in_w
        exact huw hu_in_w
      exact subset_convexHull ℝ (A ∩ B) ⟨huA, huB⟩
    · have hB_wz : B ⊆ ({w, z} : Set R3) := by
        intro q hq
        rcases hB_uwz hq with hqu | hqw | hqz
        · subst q; exact False.elim (huB hq)
        · subst q; simp
        · subst q; simp
      have hNC_wuz : ¬ Collinear ℝ ({w, u, z} : Set R3) := by
        rwa [Set.insert_comm w u {z}]
      have hy_seg1 : y ∈ segment ℝ w u := by
        rw [segment_symm, ← convexHull_pair]; exact convexHull_mono hA hyA
      have hy_seg2 : y ∈ segment ℝ w z := by
        rw [← convexHull_pair]; exact convexHull_mono hB_wz hyB
      have hy_eq_w : y = w := Set.mem_singleton_iff.mp
        (hTwoEdgesInter hNC_wuz ⟨hy_seg1, hy_seg2⟩)
      subst y
      have hwA : w ∈ A := by
        by_contra hnot
        have hA_u : A ⊆ {u} := fun q hq => by
          rcases hA hq with hqu | hqw
          · exact hqu
          · subst q; exact False.elim (hnot hq)
        have hw_in_u : w ∈ convexHull ℝ ({u} : Set R3) := convexHull_mono hA_u hyA
        rw [convexHull_singleton, Set.mem_singleton_iff] at hw_in_u
        exact huw hw_in_u.symm
      exact subset_convexHull ℝ (A ∩ B) ⟨hwA, hwB⟩
    · exfalso
      have hB_z : B ⊆ {z} := by
        intro q hq
        rcases hB_uwz hq with hqu | hqw | hqz
        · subst q; exact False.elim (huB hq)
        · subst q; exact False.elim (hwB hq)
        · exact hqz
      have hy_z : y ∈ convexHull ℝ ({z} : Set R3) := convexHull_mono hB_z hyB
      rw [convexHull_singleton, Set.mem_singleton_iff] at hy_z
      subst y
      have hy_seg : z ∈ segment ℝ u w := by
        rw [← convexHull_pair]; exact convexHull_mono hA hyA
      have hNC_zuw : ¬ Collinear ℝ ({z, u, w} : Set R3) := by
        rwa [hSet3_rot2 u w z]
      exact hVertNotSeg hNC_zuw hy_seg

  
  have hDisj_Dm_Dp : Disjoint (annSurfCarrier D_minus) (annSurfCarrier D_plus) := by
    rw [Set.disjoint_left]
    intro y hy_m hy_p
    have h1 := hDm_z y hy_m
    have h2 := hDp_z y hy_p
    linarith

  have hVcur_not_Dm : ∀ v ∈ annSurfVerts K_cur, v ∉ annSurfCarrier D_minus := by
    intro v hv hy_Dm
    rcases (hMem_verts_iff K_cur v).mp hv with ⟨t₀, ht₀_cur, hv_t₀⟩
    by_cases ht₀_cyc : t₀ ∈ cyc_tris
    · rcases List.mem_iff_getElem.mp ht₀_cyc with ⟨k, hk_tr, rfl⟩
      let m : Fin cyc_up.length := ⟨k, by rw [← hLen_tris]; exact hk_tr⟩
      let mp1 : Fin cyc_up.length := ⟨(m.val + 1) % cyc_up.length, Nat.mod_lt _ hM_pos⟩
      have hmp1_tr : mp1.val < cyc_tris.length := by rw [hLen_tris]; exact mp1.isLt
      obtain ⟨hlo_m, hhi_m, _, _, hCases_m, _⟩ := hCyc_step m hk_tr
      obtain ⟨hlo_mp1, hhi_mp1, _, _, _, _⟩ := hCyc_step mp1 hmp1_tr
      have hz_v : (Ψ_inv v) 2 = t_minus := hDm_z v hy_Dm
      rcases hCases_m with ⟨_, hEq | hEq | hEq⟩ | ⟨_, hEq | hEq | hEq⟩ <;>
        (rw [hEq] at hv_t₀;
         simp only [spbTriVertSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hv_t₀;
         rcases hv_t₀ with rfl | rfl | rfl <;> linarith)
    · exact Set.disjoint_left.mp (hCaps_disj t₀ ht₀_cur ht₀_cyc).1
        (subset_convexHull ℝ _ hv_t₀) hy_Dm

  have hVcur_not_Dp : ∀ v ∈ annSurfVerts K_cur, v ∉ annSurfCarrier D_plus := by
    intro v hv hy_Dp
    rcases (hMem_verts_iff K_cur v).mp hv with ⟨t₀, ht₀_cur, hv_t₀⟩
    by_cases ht₀_cyc : t₀ ∈ cyc_tris
    · rcases List.mem_iff_getElem.mp ht₀_cyc with ⟨k, hk_tr, rfl⟩
      let m : Fin cyc_up.length := ⟨k, by rw [← hLen_tris]; exact hk_tr⟩
      let mp1 : Fin cyc_up.length := ⟨(m.val + 1) % cyc_up.length, Nat.mod_lt _ hM_pos⟩
      have hmp1_tr : mp1.val < cyc_tris.length := by rw [hLen_tris]; exact mp1.isLt
      obtain ⟨hlo_m, hhi_m, _, _, hCases_m, _⟩ := hCyc_step m hk_tr
      obtain ⟨hlo_mp1, hhi_mp1, _, _, _, _⟩ := hCyc_step mp1 hmp1_tr
      have hz_v : (Ψ_inv v) 2 = t_plus := hDp_z v hy_Dp
      rcases hCases_m with ⟨_, hEq | hEq | hEq⟩ | ⟨_, hEq | hEq | hEq⟩ <;>
        (rw [hEq] at hv_t₀;
         simp only [spbTriVertSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hv_t₀;
         rcases hv_t₀ with rfl | rfl | rfl <;> linarith)
    · exact Set.disjoint_left.mp (hCaps_disj t₀ ht₀_cur ht₀_cyc).2
        (subset_convexHull ℝ _ hv_t₀) hy_Dp

  
  have hBdry_Krem_reord :
      (annBdryEdges K_rem).Perm
        ((annBdryEdges K_cur ++ cycleDirEdges b_list.reverse) ++ cycleDirEdges a_list) := by
    refine hKrem_bdry_perm.trans ?_
    rw [List.append_assoc, List.append_assoc]
    exact List.Perm.append_left (annBdryEdges K_cur) List.perm_append_comm

  have hVertInter_1 :
      {v : R3 | v ∈ annSurfVerts K_rem} ∩ {v : R3 | v ∈ annSurfVerts D_minus} =
        {x : R3 | x ∈ a_list} := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hv_rem, hv_Dm⟩
      have hv_rem_set : v ∈ {w : R3 | w ∈ annSurfVerts K_rem} := hv_rem
      rw [hKrem_verts_eq] at hv_rem_set
      have hy_Dm : v ∈ annSurfCarrier D_minus := hVert_in_carrier D_minus v hv_Dm
      rcases hv_rem_set with (hv_cur | hv_a) | hv_b
      · exact False.elim (hVcur_not_Dm v hv_cur hy_Dm)
      · exact hv_a
      · exfalso
        have h1 := hDm_z v hy_Dm
        have h2 := hZb v hv_b
        linarith
    · intro hv_a
      have hv_rem : v ∈ {w : R3 | w ∈ annSurfVerts K_rem} := by
        rw [hKrem_verts_eq]; exact Or.inl (Or.inr hv_a)
      refine ⟨hv_rem, ?_⟩
      rcases List.mem_iff_getElem.mp hv_a with ⟨k, hk, rfl⟩
      let m : Fin cyc_up.length := ⟨k, by simpa [a_list] using hk⟩
      have he_bdry : (a_list[(m.val + 1) % cyc_up.length]'(by
          simp [a_list]; exact Nat.mod_lt _ hM_pos),
          a_list[m.val]'(by simp [a_list])) ∈ annBdryEdges D_minus :=
        hDm_bdry.mem_iff.mpr (hMem_cycRevA m)
      have he_dir : (a_list[(m.val + 1) % cyc_up.length]'(by
          simp [a_list]; exact Nat.mod_lt _ hM_pos),
          a_list[m.val]'(by simp [a_list])) ∈ annDirEdges D_minus :=
        (List.mem_filter.mp he_bdry).1
      rcases List.mem_flatMap.mp he_dir with ⟨τ_s, hτ_s, het⟩
      rw [hMem_verts_iff]
      refine ⟨τ_s, hτ_s, ?_⟩
      dsimp only [m] at het
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at het
      rcases het with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp [spbTriVertSet, h2]

  have hCrossConf_1 : ∀ t₁ ∈ K_rem, ∀ t₂ ∈ D_minus,
      annTriSet t₁ ∩ annTriSet t₂ =
        convexHull ℝ (spbTriVertSet t₁ ∩ spbTriVertSet t₂) := by
    intro t₁ ht₁ t₂ ht₂
    apply Set.Subset.antisymm
    · intro y ⟨hy₁, hy₂⟩
      rcases (hMem_Krem_iff t₁).mp ht₁ with ⟨ht₁_cur, ht₁_not⟩ | ⟨m, ht₁_pcs⟩
      · exfalso
        exact Set.disjoint_left.mp (hCaps_disj t₁ ht₁_cur ht₁_not).1 hy₁ ⟨t₂, ht₂, hy₂⟩
      · have hz_y : (Ψ_inv y) 2 = t_minus := hDm_z y ⟨t₂, ht₂, hy₂⟩
        obtain ⟨_, _, _, _, _, _, hSlices_m⟩ := hS1_at m
        have hy_sl : y ∈ {z ∈ annTriSet t₁ | (Ψ_inv z) 2 = t_minus} := ⟨hy₁, hz_y⟩
        rw [(hSlices_m t₁ ht₁_pcs).1] at hy_sl
        let am := a_list[m.val]'(by simp [a_list])
        let amp1 := a_list[(m.val + 1) % cyc_up.length]'(by
          simp [a_list]; exact Nat.mod_lt _ hM_pos)
        have ham_ne : am ≠ amp1 := by
          intro hEq
          have hInj := List.nodup_iff_injective_getElem.mp ha_nd
          have hfin : (⟨m.val, by simp [a_list]⟩ : Fin a_list.length) =
              ⟨(m.val + 1) % cyc_up.length, by simp [a_list]; exact Nat.mod_lt _ hM_pos⟩ :=
            hInj hEq
          have hval : m.val = (m.val + 1) % cyc_up.length := congrArg Fin.val hfin
          by_cases hm1 : m.val + 1 < cyc_up.length
          · rw [Nat.mod_eq_of_lt hm1] at hval; omega
          · have : m.val + 1 = cyc_up.length := by have := m.isLt; omega
            rw [this, Nat.mod_self] at hval; omega
        have he_dir : (amp1, am) ∈ annDirEdges D_minus :=
          (List.mem_filter.mp (hDm_bdry.mem_iff.mpr (hMem_cycRevA m))).1
        rcases List.mem_flatMap.mp he_dir with ⟨τ_s, hτ_s, het⟩
        have hSub_τs : ({am, amp1} : Set R3) ⊆ spbTriVertSet τ_s := by
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at het
          intro q hq
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
          rcases het with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            rcases hq with rfl | rfl <;> simp [spbTriVertSet, h1, h2]
        have hy_τs : y ∈ annTriSet τ_s :=
          convexHull_mono (Set.Subset.trans Set.inter_subset_right hSub_τs) hy_sl
        have hy_cap_inter : y ∈ annTriSet τ_s ∩ annTriSet t₂ := ⟨hy_τs, hy₂⟩
        rw [hDm_ori.2.2.2.1 τ_s hτ_s t₂ ht₂] at hy_cap_inter
        have hy_both := hEdgeInterSub (hDm_ori.2.2.1 τ_s hτ_s)
          (hSub_τs (by simp)) (hSub_τs (by simp)) ham_ne
          Set.inter_subset_right Set.inter_subset_left ⟨hy_sl, hy_cap_inter⟩
        refine convexHull_mono ?_ hy_both
        rintro q ⟨hq1, hq2⟩
        exact ⟨hq1.1, hq2.2⟩
    · exact convexHull_min
        (fun q ⟨hq1, hq2⟩ => ⟨subset_convexHull ℝ _ hq1, subset_convexHull ℝ _ hq2⟩)
        ((convex_convexHull ℝ _).inter (convex_convexHull ℝ _))

  obtain ⟨hOri_K1, hBdry_K1_perm, hChi_K1, hVerts_K1_eq⟩ :=
    spb_glue_oriented_surf_along_bdry_cycle K_rem D_minus a_list
      (annBdryEdges K_cur ++ cycleDirEdges b_list.reverse)
      hOri_Krem hDm_ori (by simpa [a_list] using hM_ge3) ha_nd
      hBdry_Krem_reord hDm_bdry hVertInter_1 hChord_a hNoAll_a hCrossConf_1

  
  have hDp_bdry_rev : (annBdryEdges D_plus).Perm (cycleDirEdges (b_list.reverse).reverse) := by
    rwa [List.reverse_reverse]

  have hVertInter_2 :
      {v : R3 | v ∈ annSurfVerts (K_rem ++ D_minus)} ∩
        {v : R3 | v ∈ annSurfVerts D_plus} =
        {x : R3 | x ∈ b_list.reverse} := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, List.mem_reverse]
    constructor
    · rintro ⟨hv_K1, hv_Dp⟩
      have hv_K1_set : v ∈ {w : R3 | w ∈ annSurfVerts (K_rem ++ D_minus)} := hv_K1
      rw [hVerts_K1_eq, hKrem_verts_eq] at hv_K1_set
      have hy_Dp : v ∈ annSurfCarrier D_plus := hVert_in_carrier D_plus v hv_Dp
      rcases hv_K1_set with ((hv_cur | hv_a) | hv_b) | hv_Dm
      · exact False.elim (hVcur_not_Dp v hv_cur hy_Dp)
      · exfalso
        have h1 := hZa v hv_a
        have h2 := hDp_z v hy_Dp
        linarith
      · exact hv_b
      · exact False.elim (Set.disjoint_left.mp hDisj_Dm_Dp
          (hVert_in_carrier D_minus v hv_Dm) hy_Dp)
    · intro hv_b
      have hv_K1 : v ∈ {w : R3 | w ∈ annSurfVerts (K_rem ++ D_minus)} := by
        rw [hVerts_K1_eq, hKrem_verts_eq]
        exact Or.inl (Or.inr hv_b)
      refine ⟨hv_K1, ?_⟩
      rcases List.mem_iff_getElem.mp hv_b with ⟨k, hk, rfl⟩
      let m : Fin cyc_up.length := ⟨k, by simpa [b_list] using hk⟩
      have he_dir : (b_list[m.val]'(by simp [b_list]),
          b_list[(m.val + 1) % cyc_up.length]'(by
            simp [b_list]; exact Nat.mod_lt _ hM_pos)) ∈ annDirEdges D_plus :=
        (List.mem_filter.mp (hDp_bdry.mem_iff.mpr (hMem_cycB m))).1
      rcases List.mem_flatMap.mp he_dir with ⟨τ_s, hτ_s, het⟩
      rw [hMem_verts_iff]
      refine ⟨τ_s, hτ_s, ?_⟩
      dsimp only [m] at het
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at het
      rcases het with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [spbTriVertSet, h1]

  have hChord_K1 : ∀ e ∈ annDirEdges (K_rem ++ D_minus),
      e.1 ∈ b_list.reverse → e.2 ∈ b_list.reverse → e ∈ cycleDirEdges b_list.reverse := by
    intro e he he1 he2
    unfold annDirEdges at he
    rw [List.flatMap_append] at he
    rcases List.mem_append.mp he with he_rem | he_Dm
    · exact hChord_brev e he_rem he1 he2
    · exfalso
      rcases List.mem_flatMap.mp he_Dm with ⟨t, ht_Dm, het⟩
      have he1_Dm : e.1 ∈ annSurfCarrier D_minus := by
        refine ⟨t, ht_Dm, subset_convexHull ℝ _ ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at het
        rcases het with hEq | hEq | hEq <;> simp [hEq]
      have hz1 := hDm_z e.1 he1_Dm
      have hz2 := hZb e.1 (List.mem_reverse.mp he1)
      linarith

  have hNoAll_K1 : ∀ t ∈ K_rem ++ D_minus,
      ¬ (spbTriVertSet t ⊆ {x : R3 | x ∈ b_list.reverse}) := by
    intro t ht hSub
    rcases List.mem_append.mp ht with ht_rem | ht_Dm
    · exact hNoAll_brev t ht_rem hSub
    · have ht1_b : t.1 ∈ b_list := List.mem_reverse.mp (hSub (by simp [spbTriVertSet]))
      have ht1_Dm : t.1 ∈ annSurfCarrier D_minus :=
        ⟨t, ht_Dm, subset_convexHull ℝ _ (by simp)⟩
      have hz1 := hDm_z t.1 ht1_Dm
      have hz2 := hZb t.1 ht1_b
      linarith

  have hCrossConf_2 : ∀ t₁ ∈ K_rem ++ D_minus, ∀ t₂ ∈ D_plus,
      annTriSet t₁ ∩ annTriSet t₂ =
        convexHull ℝ (spbTriVertSet t₁ ∩ spbTriVertSet t₂) := by
    intro t₁ ht₁ t₂ ht₂
    apply Set.Subset.antisymm
    · intro y ⟨hy₁, hy₂⟩
      rcases List.mem_append.mp ht₁ with ht₁_rem | ht₁_Dm
      · rcases (hMem_Krem_iff t₁).mp ht₁_rem with ⟨ht₁_cur, ht₁_not⟩ | ⟨m, ht₁_pcs⟩
        · exfalso
          exact Set.disjoint_left.mp (hCaps_disj t₁ ht₁_cur ht₁_not).2 hy₁ ⟨t₂, ht₂, hy₂⟩
        · have hz_y : (Ψ_inv y) 2 = t_plus := hDp_z y ⟨t₂, ht₂, hy₂⟩
          obtain ⟨_, _, _, _, _, _, hSlices_m⟩ := hS1_at m
          have hy_sl : y ∈ {z ∈ annTriSet t₁ | (Ψ_inv z) 2 = t_plus} := ⟨hy₁, hz_y⟩
          rw [(hSlices_m t₁ ht₁_pcs).2] at hy_sl
          let bm := b_list[m.val]'(by simp [b_list])
          let bmp1 := b_list[(m.val + 1) % cyc_up.length]'(by
            simp [b_list]; exact Nat.mod_lt _ hM_pos)
          have hbm_ne : bm ≠ bmp1 := by
            intro hEq
            have hInj := List.nodup_iff_injective_getElem.mp hb_nd
            have hfin : (⟨m.val, by simp [b_list]⟩ : Fin b_list.length) =
                ⟨(m.val + 1) % cyc_up.length, by simp [b_list]; exact Nat.mod_lt _ hM_pos⟩ :=
              hInj hEq
            have hval : m.val = (m.val + 1) % cyc_up.length := congrArg Fin.val hfin
            by_cases hm1 : m.val + 1 < cyc_up.length
            · rw [Nat.mod_eq_of_lt hm1] at hval; omega
            · have : m.val + 1 = cyc_up.length := by have := m.isLt; omega
              rw [this, Nat.mod_self] at hval; omega
          have he_dir : (bm, bmp1) ∈ annDirEdges D_plus :=
            (List.mem_filter.mp (hDp_bdry.mem_iff.mpr (hMem_cycB m))).1
          rcases List.mem_flatMap.mp he_dir with ⟨τ_s, hτ_s, het⟩
          have hSub_τs : ({bm, bmp1} : Set R3) ⊆ spbTriVertSet τ_s := by
            simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at het
            intro q hq
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
            rcases het with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              rcases hq with rfl | rfl <;> simp [spbTriVertSet, h1, h2]
          have hy_τs : y ∈ annTriSet τ_s :=
            convexHull_mono (Set.Subset.trans Set.inter_subset_right hSub_τs) hy_sl
          have hy_cap_inter : y ∈ annTriSet τ_s ∩ annTriSet t₂ := ⟨hy_τs, hy₂⟩
          rw [hDp_ori.2.2.2.1 τ_s hτ_s t₂ ht₂] at hy_cap_inter
          have hy_both := hEdgeInterSub (hDp_ori.2.2.1 τ_s hτ_s)
            (hSub_τs (by simp)) (hSub_τs (by simp)) hbm_ne
            Set.inter_subset_right Set.inter_subset_left ⟨hy_sl, hy_cap_inter⟩
          refine convexHull_mono ?_ hy_both
          rintro q ⟨hq1, hq2⟩
          exact ⟨hq1.1, hq2.2⟩
      · exfalso
        exact Set.disjoint_left.mp hDisj_Dm_Dp ⟨t₁, ht₁_Dm, hy₁⟩ ⟨t₂, ht₂, hy₂⟩
    · exact convexHull_min
        (fun q ⟨hq1, hq2⟩ => ⟨subset_convexHull ℝ _ hq1, subset_convexHull ℝ _ hq2⟩)
        ((convex_convexHull ℝ _).inter (convex_convexHull ℝ _))

  obtain ⟨hOri_Kall, hBdry_Kall_perm, hChi_Kall_raw, _⟩ :=
    spb_glue_oriented_surf_along_bdry_cycle (K_rem ++ D_minus) D_plus b_list.reverse
      (annBdryEdges K_cur)
      hOri_K1 hDp_ori
      (by rw [List.length_reverse]; simpa [b_list] using hM_ge3)
      (List.nodup_reverse.mpr hb_nd)
      hBdry_K1_perm hDp_bdry_rev hVertInter_2 hChord_K1 hNoAll_K1 hCrossConf_2

  have hChi_Kall : annNegTwoChi K_all = annNegTwoChi K_cur - 4 := by
    change annNegTwoChi ((K_rem ++ D_minus) ++ D_plus) = annNegTwoChi K_cur - 4
    rw [hChi_Kall_raw, hChi_K1, hKrem_chi, hDm_chi, hDp_chi]
    omega

  have hBdryCar_Kall : annBdryCarrier K_all = annBdryCarrier K_cur := by
    ext y
    simp only [annBdryCarrier, Set.mem_setOf_eq]
    exact ⟨fun ⟨e, he, hy⟩ => ⟨e, hBdry_Kall_perm.mem_iff.mp he, hy⟩,
      fun ⟨e, he, hy⟩ => ⟨e, hBdry_Kall_perm.mem_iff.mpr he, hy⟩⟩

  
  have hLm_sub_Krem : polyChain3D L_minus ⊆ annSurfCarrier K_rem := by
    intro y hy
    rw [hChain_eq a_list (by simpa [a_list] using hM_ge3)] at hy
    rcases hy with ⟨m, hy_seg⟩
    let m' : Fin cyc_up.length := ⟨m.val, by simpa [a_list] using m.isLt⟩
    have he_bdry : (a_list[m'.val]'(by simp [a_list]),
        a_list[(m'.val + 1) % cyc_up.length]'(by
          simp [a_list]; exact Nat.mod_lt _ hM_pos)) ∈ annBdryEdges K_rem := by
      refine hKrem_bdry_perm.mem_iff.mpr ?_
      apply List.mem_append_left
      apply List.mem_append_right
      unfold cycleDirEdges
      rw [List.mem_map]
      exact ⟨⟨m'.val, by simp [a_list]⟩, List.mem_finRange _, by simp [a_list, m']⟩
    apply hBdrySubCarrier K_rem
    refine ⟨_, he_bdry, ?_⟩
    simpa [a_list, m'] using hy_seg

  have hLp_sub_Krem : polyChain3D L_plus ⊆ annSurfCarrier K_rem := by
    intro y hy
    have hb_len3 : 3 ≤ b_list.length := by simpa [b_list] using hM_ge3
    have hb_pos : 0 < b_list.length := by omega
    rw [hChain_eq b_list hb_len3] at hy
    rcases hy with ⟨m, hy_seg⟩
    have he_brev : (b_list[(m.val + 1) % b_list.length]'(Nat.mod_lt _ hb_pos),
        b_list[m.val]'m.isLt) ∈ cycleDirEdges b_list.reverse := by
      rw [hRevCyc_iff b_list hb_len3]
      exact ⟨m, rfl⟩
    have he_bdry : (b_list[(m.val + 1) % b_list.length]'(Nat.mod_lt _ hb_pos),
        b_list[m.val]'m.isLt) ∈ annBdryEdges K_rem :=
      hKrem_bdry_perm.mem_iff.mpr (List.mem_append_right _ he_brev)
    apply hBdrySubCarrier K_rem
    refine ⟨_, he_bdry, ?_⟩
    rwa [segment_symm]

  have hInter_Krem_Dm : annSurfCarrier K_rem ∩ annSurfCarrier D_minus ⊆ polyChain3D L_minus := by
    rintro y ⟨⟨σ, hσ, hy_σ⟩, hy_Dm⟩
    rcases (hMem_Krem_iff σ).mp hσ with ⟨hσ_cur, hσ_not⟩ | ⟨m, hσ_pcs⟩
    · exact False.elim (Set.disjoint_left.mp (hCaps_disj σ hσ_cur hσ_not).1 hy_σ hy_Dm)
    · have hz_y : (Ψ_inv y) 2 = t_minus := hDm_z y hy_Dm
      obtain ⟨_, _, _, _, _, _, hSlices_m⟩ := hS1_at m
      have hy_sl : y ∈ {z ∈ annTriSet σ | (Ψ_inv z) 2 = t_minus} := ⟨hy_σ, hz_y⟩
      rw [(hSlices_m σ hσ_pcs).1] at hy_sl
      have hy_seg : y ∈ segment ℝ (a_list[m.val]'(by simp [a_list]))
          (a_list[(m.val + 1) % cyc_up.length]'(by
            simp [a_list]; exact Nat.mod_lt _ hM_pos)) := by
        rw [← convexHull_pair]
        exact convexHull_mono Set.inter_subset_right hy_sl
      rw [hChain_eq a_list (by simpa [a_list] using hM_ge3)]
      refine ⟨⟨m.val, by simp [a_list]⟩, ?_⟩
      simpa [a_list] using hy_seg

  have hInter_Krem_Dp : annSurfCarrier K_rem ∩ annSurfCarrier D_plus ⊆ polyChain3D L_plus := by
    rintro y ⟨⟨σ, hσ, hy_σ⟩, hy_Dp⟩
    rcases (hMem_Krem_iff σ).mp hσ with ⟨hσ_cur, hσ_not⟩ | ⟨m, hσ_pcs⟩
    · exact False.elim (Set.disjoint_left.mp (hCaps_disj σ hσ_cur hσ_not).2 hy_σ hy_Dp)
    · have hz_y : (Ψ_inv y) 2 = t_plus := hDp_z y hy_Dp
      obtain ⟨_, _, _, _, _, _, hSlices_m⟩ := hS1_at m
      have hy_sl : y ∈ {z ∈ annTriSet σ | (Ψ_inv z) 2 = t_plus} := ⟨hy_σ, hz_y⟩
      rw [(hSlices_m σ hσ_pcs).2] at hy_sl
      have hy_seg : y ∈ segment ℝ (b_list[m.val]'(by simp [b_list]))
          (b_list[(m.val + 1) % cyc_up.length]'(by
            simp [b_list]; exact Nat.mod_lt _ hM_pos)) := by
        rw [← convexHull_pair]
        exact convexHull_mono Set.inter_subset_right hy_sl
      rw [hChain_eq b_list (by simpa [b_list] using hM_ge3)]
      refine ⟨⟨m.val, by simp [b_list]⟩, ?_⟩
      simpa [b_list] using hy_seg

  have hCapComp_m :
      annSurfCarrier K_all \ (annSurfCarrier D_minus \ polyChain3D L_minus) =
        annSurfCarrier (K_rem ++ D_plus) := by
    dsimp only [K_all]
    rw [hCarrier_append, hCarrier_append, hCarrier_append]
    ext y
    simp only [Set.mem_diff, Set.mem_union]
    constructor
    · rintro ⟨(hy_rem | hy_Dm) | hy_Dp, hy_not⟩
      · exact Or.inl hy_rem
      · by_cases hy_Lm : y ∈ polyChain3D L_minus
        · exact Or.inl (hLm_sub_Krem hy_Lm)
        · exact False.elim (hy_not ⟨hy_Dm, hy_Lm⟩)
      · exact Or.inr hy_Dp
    · rintro (hy_rem | hy_Dp)
      · refine ⟨Or.inl (Or.inl hy_rem), ?_⟩
        rintro ⟨hy_Dm, hy_not_Lm⟩
        exact hy_not_Lm (hInter_Krem_Dm ⟨hy_rem, hy_Dm⟩)
      · refine ⟨Or.inr hy_Dp, ?_⟩
        rintro ⟨hy_Dm, _⟩
        exact Set.disjoint_left.mp hDisj_Dm_Dp hy_Dm hy_Dp

  have hCapComp_p :
      annSurfCarrier K_all \ (annSurfCarrier D_plus \ polyChain3D L_plus) =
        annSurfCarrier (K_rem ++ D_minus) := by
    dsimp only [K_all]
    rw [hCarrier_append, hCarrier_append]
    ext y
    simp only [Set.mem_diff, Set.mem_union]
    constructor
    · rintro ⟨(hy_rem | hy_Dm) | hy_Dp, hy_not⟩
      · exact Or.inl hy_rem
      · exact Or.inr hy_Dm
      · by_cases hy_Lp : y ∈ polyChain3D L_plus
        · exact Or.inl (hLp_sub_Krem hy_Lp)
        · exact False.elim (hy_not ⟨hy_Dp, hy_Lp⟩)
    · rintro (hy_rem | hy_Dm)
      · refine ⟨Or.inl (Or.inl hy_rem), ?_⟩
        rintro ⟨hy_Dp, hy_not_Lp⟩
        exact hy_not_Lp (hInter_Krem_Dp ⟨hy_rem, hy_Dp⟩)
      · refine ⟨Or.inl (Or.inr hy_Dm), ?_⟩
        rintro ⟨hy_Dp, _⟩
        exact Set.disjoint_left.mp hDisj_Dm_Dp hy_Dm hy_Dp

  refine ⟨K_rem, T_mid, ?_⟩
  exact ⟨hOri_Krem, hKrem_chi, hKeep_in_Krem, hNew_sides,
    hComp_Tmid, hTmid_sub_Kcur, Set.Subset.rfl,
    hKrem_sub_Kcur, hKcur_sub_union, hInter_Krem_Tmid, hTmid_Dm_ne,
    hOri_Kall, hChi_Kall, hBdry_Kall_perm, hBdryCar_Kall,
    hLm_eq_bdry, hLp_eq_bdry, hCapComp_m, hCapComp_p⟩

