import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part07

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem bicollar_comb_faces_bdry_and_nodup : ∀ (V_2d : List (ℝ × ℝ))
      (M_act : Finset (Fin V_2d.length))
      (all_tris : List (Fin V_2d.length × Fin V_2d.length × Fin V_2d.length)),
      V_2d.Nodup →
      IsConforming2DTriList (all_tris.map (eval2DTri V_2d)) →
      (∀ t ∈ all_tris, t.1 ∈ M_act ∨ t.2.1 ∈ M_act ∨ t.2.2 ∈ M_act) →
      (∀ f : Fin V_2d.length × Fin V_2d.length, f.1 ≠ f.2 →
        (∃! t : Fin V_2d.length × Fin V_2d.length × Fin V_2d.length,
          t ∈ all_tris ∧
          (f.1 = t.1 ∨ f.1 = t.2.1 ∨ f.1 = t.2.2) ∧
          (f.2 = t.1 ∨ f.2 = t.2.1 ∨ f.2 = t.2.2)) →
        f.1 ∉ M_act ∧ f.2 ∉ M_act) →
      let tets := bicollarCombTets V_2d M_act all_tris
      tets ≠ [] ∧
      (tets.map tetFinset).Nodup ∧
      (∀ q ∈ tets, ∃ r : Fin all_tris.length,
        q ∈ bicollarCombTets V_2d M_act [all_tris[r.val]'r.isLt]) ∧
      (∀ r₁ r₂ : Fin all_tris.length, r₁ ≠ r₂ →
        let t₁ := all_tris[r₁.val]'r₁.isLt
        let t₂ := all_tris[r₂.val]'r₂.isLt
        (({t₁.1, t₁.2.1, t₁.2.2} : Finset (Fin V_2d.length)) ∩ {t₂.1, t₂.2.1, t₂.2.2}).card ≤ 1 ∨
        ∃ a b c₁ c₂ : Fin V_2d.length,
          a.val < b.val ∧ c₁ ≠ a ∧ c₁ ≠ b ∧ c₂ ≠ a ∧ c₂ ≠ b ∧ c₁ ≠ c₂ ∧
          ({t₁.1, t₁.2.1, t₁.2.2} : Finset (Fin V_2d.length)) = {a, b, c₁} ∧
          ({t₂.1, t₂.2.1, t₂.2.2} : Finset (Fin V_2d.length)) = {a, b, c₂} ∧
          det2D (V_2d[b.val]'b.isLt - V_2d[a.val]'a.isLt) (V_2d[c₁.val]'c₁.isLt - V_2d[a.val]'a.isLt) *
            det2D (V_2d[b.val]'b.isLt - V_2d[a.val]'a.isLt) (V_2d[c₂.val]'c₂.isLt - V_2d[a.val]'a.isLt) < 0) ∧
      (∀ f : Finset (Fin (3 * V_2d.length)), f.card = 3 →
        (∃! q : Fin (3 * V_2d.length) × Fin (3 * V_2d.length) × Fin (3 * V_2d.length) × Fin (3 * V_2d.length),
          q ∈ tets ∧ f ⊆ tetFinset q) →
        ∀ v ∈ f, (⟨v.val / 3, by omega⟩ : Fin V_2d.length) ∉ M_act ∨ v.val % 3 = 0 ∨ v.val % 3 = 2) ∧
      (∀ t ∈ all_tris, ∃ q ∈ tets,
        ({bicIdx M_act t.1 ⟨1, by decide⟩,
          bicIdx M_act t.2.1 ⟨1, by decide⟩,
          bicIdx M_act t.2.2 ⟨1, by decide⟩} : Finset (Fin (3 * V_2d.length))) ⊆ tetFinset q) ∧
      (∀ (isHi : Bool) (a b : Fin V_2d.length), a ≠ b →
        (∃ s ∈ all_tris,
          (a = s.1 ∨ a = s.2.1 ∨ a = s.2.2) ∧
          (b = s.1 ∨ b = s.2.1 ∨ b = s.2.2)) →
        let ℓ_lo : Fin 3 := if isHi then ⟨1, by decide⟩ else ⟨0, by decide⟩
        let ℓ_hi : Fin 3 := if isHi then ⟨2, by decide⟩ else ⟨1, by decide⟩
        (a ∈ M_act → b ∈ M_act →
          let i₀ := if a.val < b.val then a else b
          let i₁ := if a.val < b.val then b else a
          (∃ q₁ ∈ tets,
            ({bicIdx M_act i₀ ℓ_lo, bicIdx M_act i₁ ℓ_lo, bicIdx M_act i₁ ℓ_hi} :
              Finset (Fin (3 * V_2d.length))) ⊆ tetFinset q₁) ∧
          (∃ q₂ ∈ tets,
            ({bicIdx M_act i₀ ℓ_lo, bicIdx M_act i₁ ℓ_hi, bicIdx M_act i₀ ℓ_hi} :
              Finset (Fin (3 * V_2d.length))) ⊆ tetFinset q₂)) ∧
        (a ∉ M_act → b ∈ M_act →
          ∃ q ∈ tets,
            ({bicIdx M_act a ⟨1, by decide⟩, bicIdx M_act b ℓ_lo, bicIdx M_act b ℓ_hi} :
              Finset (Fin (3 * V_2d.length))) ⊆ tetFinset q)) :=
by
  intro V_2d M_act all_tris hNodup hConf2D hAllAct hBdryPinch
  dsimp only
  generalize hTets_def : bicollarCombTets V_2d M_act all_tris = tets

  
  
  
  have hAllNe : all_tris ≠ [] := by
    rintro rfl
    exact hConf2D.1 rfl

  have hTriDist : ∀ t ∈ all_tris,
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
      ({t.1, t.2.1, t.2.2} : Finset (Fin V_2d.length)).card = 3 := by
    intro t ht
    have hDet : 0 < det2D ((eval2DTri V_2d t).2.1 - (eval2DTri V_2d t).1)
        ((eval2DTri V_2d t).2.2 - (eval2DTri V_2d t).1) :=
      hConf2D.2.1 _ (List.mem_map_of_mem ht)
    have ht12 : t.1 ≠ t.2.1 := by
      intro h
      have h0 : det2D ((eval2DTri V_2d t).2.1 - (eval2DTri V_2d t).1)
          ((eval2DTri V_2d t).2.2 - (eval2DTri V_2d t).1) = 0 := by
        simp only [eval2DTri, det2D, h, Prod.fst_sub, Prod.snd_sub]; ring
      linarith
    have ht13 : t.1 ≠ t.2.2 := by
      intro h
      have h0 : det2D ((eval2DTri V_2d t).2.1 - (eval2DTri V_2d t).1)
          ((eval2DTri V_2d t).2.2 - (eval2DTri V_2d t).1) = 0 := by
        simp only [eval2DTri, det2D, h, Prod.fst_sub, Prod.snd_sub]; ring
      linarith
    have ht23 : t.2.1 ≠ t.2.2 := by
      intro h
      have h0 : det2D ((eval2DTri V_2d t).2.1 - (eval2DTri V_2d t).1)
          ((eval2DTri V_2d t).2.2 - (eval2DTri V_2d t).1) = 0 := by
        simp only [eval2DTri, det2D, h, Prod.fst_sub, Prod.snd_sub]; ring
      linarith
    refine ⟨ht12, ht13, ht23, ?_⟩
    rw [Finset.card_insert_of_notMem (by simp [ht12, ht13]),
        Finset.card_insert_of_notMem (by simp [ht23]),
        Finset.card_singleton]

  have hCard3 : ∀ t ∈ all_tris,
      ({t.1, t.2.1, t.2.2} : Finset (Fin V_2d.length)).card = 3 :=
    fun t ht => (hTriDist t ht).2.2.2

  have hNotSeg : ∀ (u v q : ℝ × ℝ), det2D (v - u) (q - u) ≠ 0 → q ∉ segment ℝ u v := by
    intro u v q hne hmem
    rw [segment_eq_image₂] at hmem
    rcases hmem with ⟨⟨a, b⟩, ⟨_, _, hab⟩, rfl⟩
    apply hne
    have ha : a = 1 - b := by linarith
    subst ha
    simp only [det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

  have hBaryInt : ∀ (p₀ p₁ p₂ : ℝ × ℝ) (w₀ w₁ w₂ : ℝ),
      det2D (p₁ - p₀) (p₂ - p₀) ≠ 0 →
      0 < w₀ → 0 < w₁ → 0 < w₂ → w₀ + w₁ + w₂ = 1 →
      w₀ • p₀ + w₁ • p₁ + w₂ • p₂ ∈ triInt2D (p₀, p₁, p₂) := by
    intro p₀ p₁ p₂ w₀ w₁ w₂ hD hw₀ hw₁ hw₂ hsum
    refine ⟨?_, ?_⟩
    · have hw : 0 < w₁ + w₂ := by linarith
      have hw_ne : w₁ + w₂ ≠ 0 := ne_of_gt hw
      let m := (w₁ / (w₁ + w₂)) • p₁ + (w₂ / (w₁ + w₂)) • p₂
      have hp₀ : p₀ ∈ triHull2D (p₀, p₁, p₂) := subset_convexHull ℝ _ (by simp)
      have hp₁ : p₁ ∈ triHull2D (p₀, p₁, p₂) := subset_convexHull ℝ _ (by simp)
      have hp₂ : p₂ ∈ triHull2D (p₀, p₁, p₂) := subset_convexHull ℝ _ (by simp)
      have hm : m ∈ triHull2D (p₀, p₁, p₂) :=
        (convex_convexHull ℝ _) hp₁ hp₂
          (div_nonneg (le_of_lt hw₁) (le_of_lt hw))
          (div_nonneg (le_of_lt hw₂) (le_of_lt hw))
          (by rw [← add_div, div_self hw_ne])
      have hq_eq : w₀ • p₀ + w₁ • p₁ + w₂ • p₂ = w₀ • p₀ + (w₁ + w₂) • m := by
        dsimp only [m]
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;>
          field_simp [hw_ne] <;> ring
      rw [hq_eq]
      exact (convex_convexHull ℝ _) hp₀ hm (le_of_lt hw₀) (le_of_lt hw) (by linarith)
    · rintro ((h01 | h12) | h20)
      · refine hNotSeg p₀ p₁ _ ?_ h01
        have hEq : det2D (p₁ - p₀) ((w₀ • p₀ + w₁ • p₁ + w₂ • p₂) - p₀) =
            w₂ * det2D (p₁ - p₀) (p₂ - p₀) := by
          have h0 : w₀ = 1 - w₁ - w₂ := by linarith
          rw [h0]
          simp only [det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        rw [hEq]; exact mul_ne_zero (ne_of_gt hw₂) hD
      · refine hNotSeg p₁ p₂ _ ?_ h12
        have hEq : det2D (p₂ - p₁) ((w₀ • p₀ + w₁ • p₁ + w₂ • p₂) - p₁) =
            w₀ * det2D (p₁ - p₀) (p₂ - p₀) := by
          have h1 : w₁ = 1 - w₀ - w₂ := by linarith
          rw [h1]
          simp only [det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        rw [hEq]; exact mul_ne_zero (ne_of_gt hw₀) hD
      · refine hNotSeg p₂ p₀ _ ?_ h20
        have hEq : det2D (p₀ - p₂) ((w₀ • p₀ + w₁ • p₁ + w₂ • p₂) - p₂) =
            w₁ * det2D (p₁ - p₀) (p₂ - p₀) := by
          have h2 : w₂ = 1 - w₀ - w₁ := by linarith
          rw [h2]
          simp only [det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        rw [hEq]; exact mul_ne_zero (ne_of_gt hw₁) hD

  have hTriRot : ∀ (x y z : ℝ × ℝ),
      triInt2D (y, z, x) = triInt2D (x, y, z) ∧
      (det2D (z - y) (x - y)) ^ 2 = (det2D (y - x) (z - x)) ^ 2 := by
    intro x y z
    refine ⟨?_, by simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring⟩
    have hH : triHull2D (y, z, x) = triHull2D (x, y, z) := by
      dsimp only [triHull2D]; congr 1
      ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | rfl | rfl) <;> simp
      · rintro (rfl | rfl | rfl) <;> simp
    have hE : triEdges2D (y, z, x) = triEdges2D (x, y, z) := by
      dsimp only [triEdges2D]
      ext w; simp only [Set.mem_union]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
        · exact Or.inl (Or.inl h)
      · rintro ((h | h) | h)
        · exact Or.inr h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
    dsimp only [triInt2D]; rw [hH, hE]

  have hTriSwap : ∀ (x y z : ℝ × ℝ),
      triInt2D (x, z, y) = triInt2D (x, y, z) ∧
      (det2D (z - x) (y - x)) ^ 2 = (det2D (y - x) (z - x)) ^ 2 := by
    intro x y z
    refine ⟨?_, by simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring⟩
    have hH : triHull2D (x, z, y) = triHull2D (x, y, z) := by
      dsimp only [triHull2D]; congr 1
      ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | rfl | rfl) <;> simp
      · rintro (rfl | rfl | rfl) <;> simp
    have hE : triEdges2D (x, z, y) = triEdges2D (x, y, z) := by
      dsimp only [triEdges2D]
      rw [segment_symm ℝ x z, segment_symm ℝ z y, segment_symm ℝ y x]
      ext w; simp only [Set.mem_union]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl h)
      · rintro ((h | h) | h)
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl h)
    dsimp only [triInt2D]; rw [hH, hE]

  have hPerm3 : ∀ (i₀ i₁ i₂ a b c : Fin V_2d.length),
      a ≠ b → a ≠ c → b ≠ c →
      ({i₀, i₁, i₂} : Finset (Fin V_2d.length)) = {a, b, c} →
      triInt2D (V_2d[a.val]'a.isLt, V_2d[b.val]'b.isLt, V_2d[c.val]'c.isLt) =
        triInt2D (V_2d[i₀.val]'i₀.isLt, V_2d[i₁.val]'i₁.isLt, V_2d[i₂.val]'i₂.isLt) ∧
      (det2D (V_2d[b.val]'b.isLt - V_2d[a.val]'a.isLt)
             (V_2d[c.val]'c.isLt - V_2d[a.val]'a.isLt)) ^ 2 =
        (det2D (V_2d[i₁.val]'i₁.isLt - V_2d[i₀.val]'i₀.isLt)
               (V_2d[i₂.val]'i₂.isLt - V_2d[i₀.val]'i₀.isLt)) ^ 2 := by
    intro i₀ i₁ i₂ a b c hab hac hbc hEq
    have ha : a = i₀ ∨ a = i₁ ∨ a = i₂ := by
      have : a ∈ ({i₀, i₁, i₂} : Finset (Fin V_2d.length)) := by rw [hEq]; simp
      simpa using this
    have hb : b = i₀ ∨ b = i₁ ∨ b = i₂ := by
      have : b ∈ ({i₀, i₁, i₂} : Finset (Fin V_2d.length)) := by rw [hEq]; simp
      simpa using this
    have hc : c = i₀ ∨ c = i₁ ∨ c = i₂ := by
      have : c ∈ ({i₀, i₁, i₂} : Finset (Fin V_2d.length)) := by rw [hEq]; simp
      simpa using this
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl
    all_goals try (exfalso; exact hab rfl)
    all_goals try (exfalso; exact hac rfl)
    all_goals try (exfalso; exact hbc rfl)
    · exact ⟨rfl, rfl⟩
    · exact hTriSwap (V_2d[a.val]'a.isLt) (V_2d[c.val]'c.isLt) (V_2d[b.val]'b.isLt)
    · exact ⟨(hTriSwap (V_2d[a.val]'a.isLt) (V_2d[c.val]'c.isLt) (V_2d[b.val]'b.isLt)).1.trans
               (hTriRot (V_2d[b.val]'b.isLt) (V_2d[a.val]'a.isLt) (V_2d[c.val]'c.isLt)).1,
             by simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring⟩
    · exact hTriRot (V_2d[c.val]'c.isLt) (V_2d[a.val]'a.isLt) (V_2d[b.val]'b.isLt)
    · have r := hTriRot (V_2d[a.val]'a.isLt) (V_2d[b.val]'b.isLt) (V_2d[c.val]'c.isLt)
      exact ⟨r.1.symm, r.2.symm⟩
    · exact ⟨(hTriSwap (V_2d[a.val]'a.isLt) (V_2d[c.val]'c.isLt) (V_2d[b.val]'b.isLt)).1.trans
               (hTriRot (V_2d[a.val]'a.isLt) (V_2d[c.val]'c.isLt) (V_2d[b.val]'b.isLt)).1.symm,
             by simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring⟩

  have hDisjTri : ∀ r₁ r₂ : Fin all_tris.length, r₁ ≠ r₂ →
      Disjoint (triInt2D (eval2DTri V_2d (all_tris[r₁.val]'r₁.isLt)))
               (triInt2D (eval2DTri V_2d (all_tris[r₂.val]'r₂.isLt))) := by
    intro r₁ r₂ hne
    have hPW := List.pairwise_iff_getElem.mp hConf2D.2.2.1
    have hLen : (all_tris.map (eval2DTri V_2d)).length = all_tris.length := List.length_map _
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have h := hPW r₁.val r₂.val (hLen.symm ▸ r₁.isLt) (hLen.symm ▸ r₂.isLt) hlt
      simpa only [List.getElem_map] using h
    · have h := hPW r₂.val r₁.val (hLen.symm ▸ r₂.isLt) (hLen.symm ▸ r₁.isLt) hgt
      have h' : Disjoint (triInt2D (eval2DTri V_2d (all_tris[r₂.val]'r₂.isLt)))
                         (triInt2D (eval2DTri V_2d (all_tris[r₁.val]'r₁.isLt))) := by
        simpa only [List.getElem_map] using h
      exact h'.symm

  have hSetNe : ∀ r₁ r₂ : Fin all_tris.length, r₁ ≠ r₂ →
      let t₁ := all_tris[r₁.val]'r₁.isLt
      let t₂ := all_tris[r₂.val]'r₂.isLt
      ({t₁.1, t₁.2.1, t₁.2.2} : Finset (Fin V_2d.length)) ≠ {t₂.1, t₂.2.1, t₂.2.2} := by
    intro r₁ r₂ hne t₁ t₂ hEq
    have ht₁ : t₁ ∈ all_tris := List.getElem_mem r₁.isLt
    have ht₂ : t₂ ∈ all_tris := List.getElem_mem r₂.isLt
    obtain ⟨h2_12, h2_13, h2_23, _⟩ := hTriDist t₂ ht₂
    have hIntEq : triInt2D (eval2DTri V_2d t₂) = triInt2D (eval2DTri V_2d t₁) :=
      (hPerm3 t₁.1 t₁.2.1 t₁.2.2 t₂.1 t₂.2.1 t₂.2.2 h2_12 h2_13 h2_23 hEq).1
    have hDet₁ : 0 < det2D ((eval2DTri V_2d t₁).2.1 - (eval2DTri V_2d t₁).1)
        ((eval2DTri V_2d t₁).2.2 - (eval2DTri V_2d t₁).1) :=
      hConf2D.2.1 _ (List.mem_map_of_mem ht₁)
    have hc_mem : (1 / 3 : ℝ) • (eval2DTri V_2d t₁).1 + (1 / 3 : ℝ) • (eval2DTri V_2d t₁).2.1 +
        (1 / 3 : ℝ) • (eval2DTri V_2d t₁).2.2 ∈ triInt2D (eval2DTri V_2d t₁) :=
      hBaryInt _ _ _ (1 / 3) (1 / 3) (1 / 3) (ne_of_gt hDet₁)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact Set.disjoint_left.mp (hDisjTri r₁ r₂ hne) hc_mem (hIntEq.symm ▸ hc_mem)

  have hPair2D : ∀ r₁ r₂ : Fin all_tris.length, r₁ ≠ r₂ →
      let t₁ := all_tris[r₁.val]'r₁.isLt
      let t₂ := all_tris[r₂.val]'r₂.isLt
      (({t₁.1, t₁.2.1, t₁.2.2} : Finset (Fin V_2d.length)) ∩ {t₂.1, t₂.2.1, t₂.2.2}).card ≤ 1 ∨
      ∃ a b c₁ c₂ : Fin V_2d.length,
        a.val < b.val ∧ c₁ ≠ a ∧ c₁ ≠ b ∧ c₂ ≠ a ∧ c₂ ≠ b ∧ c₁ ≠ c₂ ∧
        ({t₁.1, t₁.2.1, t₁.2.2} : Finset (Fin V_2d.length)) = {a, b, c₁} ∧
        ({t₂.1, t₂.2.1, t₂.2.2} : Finset (Fin V_2d.length)) = {a, b, c₂} ∧
        det2D (V_2d[b.val]'b.isLt - V_2d[a.val]'a.isLt) (V_2d[c₁.val]'c₁.isLt - V_2d[a.val]'a.isLt) *
          det2D (V_2d[b.val]'b.isLt - V_2d[a.val]'a.isLt) (V_2d[c₂.val]'c₂.isLt - V_2d[a.val]'a.isLt) < 0 := by
    intro r₁ r₂ hne t₁ t₂
    let S₁ : Finset (Fin V_2d.length) := {t₁.1, t₁.2.1, t₁.2.2}
    let S₂ : Finset (Fin V_2d.length) := {t₂.1, t₂.2.1, t₂.2.2}
    by_cases hle1 : (S₁ ∩ S₂).card ≤ 1
    · exact Or.inl hle1
    · right
      have ht₁ : t₁ ∈ all_tris := List.getElem_mem r₁.isLt
      have ht₂ : t₂ ∈ all_tris := List.getElem_mem r₂.isLt
      have hS₁_card : S₁.card = 3 := hCard3 t₁ ht₁
      have hS₂_card : S₂.card = 3 := hCard3 t₂ ht₂
      have hS_ne : S₁ ≠ S₂ := hSetNe r₁ r₂ hne
      have hInter_le3 : (S₁ ∩ S₂).card ≤ 3 :=
        hS₁_card ▸ Finset.card_le_card Finset.inter_subset_left
      have hInter_ne3 : (S₁ ∩ S₂).card ≠ 3 := by
        intro h3
        have hEq1 : S₁ ∩ S₂ = S₁ :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have hEq2 : S₁ ∩ S₂ = S₂ :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        exact hS_ne (hEq1.symm.trans hEq2)
      have hInter_card2 : (S₁ ∩ S₂).card = 2 := by omega
      obtain ⟨u, v, huv, huv_eq⟩ := Finset.card_eq_two.mp hInter_card2
      let a : Fin V_2d.length := if u.val < v.val then u else v
      let b : Fin V_2d.length := if u.val < v.val then v else u
      have hab_lt : a.val < b.val := by
        dsimp only [a, b]
        have hv_ne : u.val ≠ v.val := Fin.val_ne_of_ne huv
        split_ifs <;> omega
      have hab_ne : a ≠ b := fun h => (ne_of_lt hab_lt) (congrArg Fin.val h)
      have hInter_ab : S₁ ∩ S₂ = {a, b} := by
        rw [huv_eq]; dsimp only [a, b]
        split_ifs
        · rfl
        · exact Finset.pair_comm u v
      have hab_card : ({a, b} : Finset (Fin V_2d.length)).card = 2 := by
        rw [Finset.card_insert_of_notMem (by simp [hab_ne]), Finset.card_singleton]
      have hSub₁ : ({a, b} : Finset (Fin V_2d.length)) ⊆ S₁ := hInter_ab ▸ Finset.inter_subset_left
      have hSub₂ : ({a, b} : Finset (Fin V_2d.length)) ⊆ S₂ := hInter_ab ▸ Finset.inter_subset_right
      have hSdiff₁_card : (S₁ \ {a, b}).card = 1 := by
        have := Finset.card_sdiff_add_card_eq_card hSub₁; omega
      have hSdiff₂_card : (S₂ \ {a, b}).card = 1 := by
        have := Finset.card_sdiff_add_card_eq_card hSub₂; omega
      obtain ⟨c₁, hc₁_eq⟩ := Finset.card_eq_one.mp hSdiff₁_card
      obtain ⟨c₂, hc₂_eq⟩ := Finset.card_eq_one.mp hSdiff₂_card
      have hc₁_mem : c₁ ∈ S₁ \ {a, b} := by rw [hc₁_eq]; simp
      have hc₂_mem : c₂ ∈ S₂ \ {a, b} := by rw [hc₂_eq]; simp
      have hc₁_ab : c₁ ∉ ({a, b} : Finset (Fin V_2d.length)) := (Finset.mem_sdiff.mp hc₁_mem).2
      have hc₂_ab : c₂ ∉ ({a, b} : Finset (Fin V_2d.length)) := (Finset.mem_sdiff.mp hc₂_mem).2
      have hc₁a : c₁ ≠ a := by intro h; exact hc₁_ab (by simp [h])
      have hc₁b : c₁ ≠ b := by intro h; exact hc₁_ab (by simp [h])
      have hc₂a : c₂ ≠ a := by intro h; exact hc₂_ab (by simp [h])
      have hc₂b : c₂ ≠ b := by intro h; exact hc₂_ab (by simp [h])
      have hS₁_eq : S₁ = {a, b, c₁} := by
        ext x; constructor
        · intro hx
          by_cases hxab : x ∈ ({a, b} : Finset (Fin V_2d.length))
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hxab ⊢
            rcases hxab with rfl | rfl <;> simp
          · have hxs : x ∈ S₁ \ {a, b} := Finset.mem_sdiff.mpr ⟨hx, hxab⟩
            rw [hc₁_eq, Finset.mem_singleton] at hxs
            simp [hxs]
        · intro hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact hSub₁ (by simp)
          · exact hSub₁ (by simp)
          · exact (Finset.mem_sdiff.mp hc₁_mem).1
      have hS₂_eq : S₂ = {a, b, c₂} := by
        ext x; constructor
        · intro hx
          by_cases hxab : x ∈ ({a, b} : Finset (Fin V_2d.length))
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hxab ⊢
            rcases hxab with rfl | rfl <;> simp
          · have hxs : x ∈ S₂ \ {a, b} := Finset.mem_sdiff.mpr ⟨hx, hxab⟩
            rw [hc₂_eq, Finset.mem_singleton] at hxs
            simp [hxs]
        · intro hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact hSub₂ (by simp)
          · exact hSub₂ (by simp)
          · exact (Finset.mem_sdiff.mp hc₂_mem).1
      have hc₁₂ : c₁ ≠ c₂ := by
        intro h; exact hS_ne (by rw [hS₁_eq, hS₂_eq, h])
      refine ⟨a, b, c₁, c₂, hab_lt, hc₁a, hc₁b, hc₂a, hc₂b, hc₁₂, hS₁_eq, hS₂_eq, ?_⟩
      let p_a := V_2d[a.val]'a.isLt
      let p_b := V_2d[b.val]'b.isLt
      let p_c₁ := V_2d[c₁.val]'c₁.isLt
      let p_c₂ := V_2d[c₂.val]'c₂.isLt
      let D₂₁ := det2D (p_b - p_a) (p_c₁ - p_a)
      let D₂₂ := det2D (p_b - p_a) (p_c₂ - p_a)
      have hPerm₁ := hPerm3 t₁.1 t₁.2.1 t₁.2.2 a b c₁ hab_ne hc₁a.symm hc₁b.symm hS₁_eq
      have hPerm₂ := hPerm3 t₂.1 t₂.2.1 t₂.2.2 a b c₂ hab_ne hc₂a.symm hc₂b.symm hS₂_eq
      have hDet₁_pos : 0 < det2D ((eval2DTri V_2d t₁).2.1 - (eval2DTri V_2d t₁).1)
          ((eval2DTri V_2d t₁).2.2 - (eval2DTri V_2d t₁).1) :=
        hConf2D.2.1 _ (List.mem_map_of_mem ht₁)
      have hDet₂_pos : 0 < det2D ((eval2DTri V_2d t₂).2.1 - (eval2DTri V_2d t₂).1)
          ((eval2DTri V_2d t₂).2.2 - (eval2DTri V_2d t₂).1) :=
        hConf2D.2.1 _ (List.mem_map_of_mem ht₂)
      have hD₂₁_sq : 0 < D₂₁ ^ 2 := by
        dsimp only [D₂₁, p_a, p_b, p_c₁]
        rw [hPerm₁.2]
        exact sq_pos_of_pos hDet₁_pos
      have hD₂₂_sq : 0 < D₂₂ ^ 2 := by
        dsimp only [D₂₂, p_a, p_b, p_c₂]
        rw [hPerm₂.2]
        exact sq_pos_of_pos hDet₂_pos
      have hD₂₁_ne : D₂₁ ≠ 0 := by intro h; rw [h] at hD₂₁_sq; norm_num at hD₂₁_sq
      have hD₂₂_ne : D₂₂ ≠ 0 := by intro h; rw [h] at hD₂₂_sq; norm_num at hD₂₂_sq
      by_contra hNotNeg
      have hProdPos : 0 < D₂₁ * D₂₂ := by
        rcases lt_trichotomy (D₂₁ * D₂₂) 0 with hlt | hzero | hgt
        · exact absurd hlt hNotNeg
        · exact absurd hzero (mul_ne_zero hD₂₁_ne hD₂₂_ne)
        · exact hgt
      let σ : ℝ := if 0 < D₂₁ then 1 else -1
      have hσ_cases : σ = 1 ∨ σ = -1 := by dsimp only [σ]; split_ifs <;> simp
      have hσD₁ : 0 < σ * D₂₁ := by
        dsimp only [σ]; split_ifs with h1
        · linarith
        · have : D₂₁ < 0 := lt_of_le_of_ne (not_lt.mp h1) hD₂₁_ne
          linarith
      have hσD₂ : 0 < σ * D₂₂ := by
        dsimp only [σ]; split_ifs with h1
        · nlinarith
        · have : D₂₁ < 0 := lt_of_le_of_ne (not_lt.mp h1) hD₂₁_ne
          nlinarith
      have hp_ne : p_b ≠ p_a := by
        intro hEqP
        have hIdx := (hNodup.getElem_inj_iff).mp hEqP
        omega
      let N_ab : ℝ := (p_b.1 - p_a.1) ^ 2 + (p_b.2 - p_a.2) ^ 2
      have hNab_pos : 0 < N_ab := by
        by_contra hle
        have h1 : p_b.1 - p_a.1 = 0 := by
          nlinarith [sq_nonneg (p_b.1 - p_a.1), sq_nonneg (p_b.2 - p_a.2)]
        have h2 : p_b.2 - p_a.2 = 0 := by
          nlinarith [sq_nonneg (p_b.1 - p_a.1), sq_nonneg (p_b.2 - p_a.2)]
        apply hp_ne; ext <;> linarith
      let n_perp : ℝ × ℝ := (σ * -(p_b.2 - p_a.2), σ * (p_b.1 - p_a.1))
      let r₁_v : ℝ := det2D n_perp (p_c₁ - p_a) / D₂₁
      let r₂_v : ℝ := det2D n_perp (p_c₂ - p_a) / D₂₂
      let s₁_v : ℝ := N_ab / (σ * D₂₁)
      let s₂_v : ℝ := N_ab / (σ * D₂₂)
      have hs₁_pos : 0 < s₁_v := div_pos hNab_pos hσD₁
      have hs₂_pos : 0 < s₂_v := div_pos hNab_pos hσD₂
      have hM_pos_raw : 0 < max (|r₁_v| + s₁_v) (|r₂_v| + s₂_v) + 1 :=
        add_pos_of_nonneg_of_pos
          (le_trans (add_nonneg (abs_nonneg _) (le_of_lt hs₁_pos)) (le_max_left _ _))
          one_pos
      have hLtM₁ : |r₁_v| + s₁_v < max (|r₁_v| + s₁_v) (|r₂_v| + s₂_v) + 1 :=
        lt_add_of_le_of_pos (le_max_left _ _) one_pos
      have hLtM₂ : |r₂_v| + s₂_v < max (|r₁_v| + s₁_v) (|r₂_v| + s₂_v) + 1 :=
        lt_add_of_le_of_pos (le_max_right _ _) one_pos
      generalize hM_def : max (|r₁_v| + s₁_v) (|r₂_v| + s₂_v) + 1 = M_bound at hM_pos_raw hLtM₁ hLtM₂
      have hM_pos : 0 < M_bound := hM_pos_raw
      let τ : ℝ := 1 / (4 * M_bound)
      have hτ_pos : 0 < τ := div_pos one_pos (by linarith)
      let q_mid : ℝ × ℝ := (1 / 2 : ℝ) • p_a + (1 / 2 : ℝ) • p_b + τ • n_perp
      have hNudge : ∀ (p_c : ℝ × ℝ) (D : ℝ),
          D = det2D (p_b - p_a) (p_c - p_a) →
          0 < σ * D →
          |det2D n_perp (p_c - p_a) / D| + N_ab / (σ * D) < M_bound →
          q_mid ∈ triInt2D (p_a, p_b, p_c) := by
        intro p_c D hD_def hσD hBound
        have hD_ne : D ≠ 0 := by intro h0; rw [h0, mul_zero] at hσD; exact lt_irrefl 0 hσD
        have hσ_ne : σ ≠ 0 := by rcases hσ_cases with hσ | hσ <;> simp [hσ]
        generalize hrv_def : det2D n_perp (p_c - p_a) / D = rv at hBound
        generalize hsv_def : N_ab / (σ * D) = sv at hBound
        have hs_pos : 0 < sv := hsv_def ▸ div_pos hNab_pos hσD
        let w_c : ℝ := τ * sv
        let w_b : ℝ := 1 / 2 + τ * rv
        let w_a : ℝ := 1 - w_b - w_c
        have hProdLt : τ * (|rv| + sv) < 1 / 4 := by
          dsimp only [τ]
          have h4M : 0 < 4 * M_bound := by linarith
          calc (1 / (4 * M_bound)) * (|rv| + sv)
              < (1 / (4 * M_bound)) * M_bound :=
                mul_lt_mul_of_pos_left hBound (div_pos one_pos h4M)
            _ = 1 / 4 := by field_simp [ne_of_gt hM_pos]
        have hr_le : -|rv| ≤ rv ∧ rv ≤ |rv| := ⟨neg_abs_le _, le_abs_self _⟩
        have hτr_lo : -(1 / 4 : ℝ) < τ * rv := by
          have h1 : -(|rv| + sv) ≤ rv := by linarith [hr_le.1]
          have h2 : τ * -(|rv| + sv) ≤ τ * rv :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt hτ_pos)
          linarith
        have hτrs_hi : τ * rv + τ * sv < 1 / 4 := by
          have h1 : rv + sv ≤ |rv| + sv := by linarith [hr_le.2]
          have h2 : τ * (rv + sv) ≤ τ * (|rv| + sv) :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt hτ_pos)
          linarith
        have hwc_pos : 0 < w_c := mul_pos hτ_pos hs_pos
        have hwb_pos : 0 < w_b := by dsimp only [w_b]; linarith
        have hwa_pos : 0 < w_a := by dsimp only [w_a, w_b, w_c]; linarith
        have hComb : w_a • p_a + w_b • p_b + w_c • p_c = q_mid := by
          dsimp only [q_mid, w_a, w_b, w_c]
          rw [← hrv_def, ← hsv_def]
          dsimp only [n_perp, N_ab]
          ext
          · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
            field_simp [hD_ne, hσ_ne]
            rw [hD_def]
            rcases hσ_cases with hσ | hσ <;> rw [hσ] <;>
              (simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring)
          · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
            field_simp [hD_ne, hσ_ne]
            rw [hD_def]
            rcases hσ_cases with hσ | hσ <;> rw [hσ] <;>
              (simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring)
        rw [← hComb]
        exact hBaryInt p_a p_b p_c w_a w_b w_c (hD_def ▸ hD_ne)
          hwa_pos hwb_pos hwc_pos (by dsimp only [w_a]; ring)
      have hq₁ : q_mid ∈ triInt2D (eval2DTri V_2d t₁) := by
        dsimp only [eval2DTri]
        rw [← hPerm₁.1]
        exact hNudge p_c₁ D₂₁ rfl hσD₁ hLtM₁
      have hq₂ : q_mid ∈ triInt2D (eval2DTri V_2d t₂) := by
        dsimp only [eval2DTri]
        rw [← hPerm₂.1]
        exact hNudge p_c₂ D₂₂ rfl hσD₂ hLtM₂
      exact Set.disjoint_left.mp (hDisjTri r₁ r₂ hne) hq₁ hq₂

  
  
  
  let π : Fin (3 * V_2d.length) → Fin V_2d.length := fun v => ⟨v.val / 3, by omega⟩

  have hBicPi : ∀ (i : Fin V_2d.length) (ℓ : Fin 3), π (bicIdx M_act i ℓ) = i := by
    intro i ℓ
    apply Fin.ext
    dsimp only [π, bicIdx]
    split_ifs <;> simp <;> omega

  have hBicModAct : ∀ {i : Fin V_2d.length}, i ∈ M_act → ∀ (ℓ : Fin 3),
      (bicIdx M_act i ℓ).val % 3 = ℓ.val := by
    intro i hi ℓ
    simp only [bicIdx, hi, ↓reduceIte]
    omega

  have hBicInactEq : ∀ {p : Fin V_2d.length}, p ∉ M_act → ∀ (ℓ : Fin 3),
      bicIdx M_act p ℓ = bicIdx M_act p ⟨1, by decide⟩ := by
    intro p hp ℓ
    simp only [bicIdx, hp, ↓reduceIte]

  have hBicModInact : ∀ {p : Fin V_2d.length}, p ∉ M_act →
      (bicIdx M_act p ⟨1, by decide⟩).val % 3 = 1 := by
    intro p hp
    simp only [bicIdx, hp, ↓reduceIte]
    omega

  have hNePi : ∀ {i j : Fin V_2d.length}, i ≠ j → ∀ (ℓ₁ ℓ₂ : Fin 3),
      bicIdx M_act i ℓ₁ ≠ bicIdx M_act j ℓ₂ := by
    intro i j hij ℓ₁ ℓ₂ hEq
    exact hij (by simpa only [hBicPi] using congrArg π hEq)

  have hNeSlot : ∀ {i : Fin V_2d.length}, i ∈ M_act → ∀ {ℓ₁ ℓ₂ : Fin 3}, ℓ₁ ≠ ℓ₂ →
      bicIdx M_act i ℓ₁ ≠ bicIdx M_act i ℓ₂ := by
    intro i hi ℓ₁ ℓ₂ hℓ hEq
    apply hℓ; apply Fin.ext
    simpa only [hBicModAct hi] using congrArg (fun v : Fin (3 * V_2d.length) => v.val % 3) hEq

  have hNotZeroSlot : ∀ {i₀ : Fin V_2d.length}, i₀ ∈ M_act →
      ∀ (j : Fin V_2d.length) (ℓ : Fin 3), ℓ.val ≠ 0 →
      bicIdx M_act j ℓ ≠ bicIdx M_act i₀ ⟨0, by decide⟩ := by
    intro i₀ hi₀ j ℓ hℓ hEq
    have hmod_rhs : (bicIdx M_act i₀ ⟨0, by decide⟩).val % 3 = 0 := hBicModAct hi₀ ⟨0, by decide⟩
    have hmod_eq := congrArg (fun v : Fin (3 * V_2d.length) => v.val % 3) hEq
    rw [hmod_rhs] at hmod_eq
    by_cases hj : j ∈ M_act
    · rw [hBicModAct hj] at hmod_eq; exact hℓ hmod_eq
    · rw [hBicInactEq hj, hBicModInact hj] at hmod_eq; omega

  have hSwapFin : ∀ {m : ℕ} (c : Bool) (q : Fin m × Fin m × Fin m × Fin m),
      tetFinset (if c then q else (q.1, q.2.1, q.2.2.2, q.2.2.1)) = tetFinset q := by
    intro m c q
    cases c
    · ext x
      simp only [Bool.false_eq_true, ↓reduceIte, tetFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl) <;> simp
      · rintro (rfl | rfl | rfl | rfl) <;> simp
    · rfl

  have hThreeOfFour : ∀ {α : Type} [DecidableEq α] {a₀ a₁ a₂ a₃ : α},
      a₀ ≠ a₁ → a₀ ≠ a₂ → a₀ ≠ a₃ → a₁ ≠ a₂ → a₁ ≠ a₃ → a₂ ≠ a₃ →
      ∀ (f : Finset α), f.card = 3 → f ⊆ ({a₀, a₁, a₂, a₃} : Finset α) →
      f = {a₁, a₂, a₃} ∨ f = {a₀, a₂, a₃} ∨ f = {a₀, a₁, a₃} ∨ f = {a₀, a₁, a₂} := by
    intro α _ a₀ a₁ a₂ a₃ h01 h02 h03 h12 h13 h23 f hf3 hSub
    have hA4 : ({a₀, a₁, a₂, a₃} : Finset α).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
          Finset.card_insert_of_notMem (by simp [h12, h13]),
          Finset.card_insert_of_notMem (by simp [h23]),
          Finset.card_singleton]
    have hDiff1 : (({a₀, a₁, a₂, a₃} : Finset α) \ f).card = 1 := by
      have hAdd := Finset.card_sdiff_add_card_eq_card hSub
      omega
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hDiff1
    have hw_sdiff : w ∈ ({a₀, a₁, a₂, a₃} : Finset α) \ f := by rw [hw_eq]; simp
    have hwA : w ∈ ({a₀, a₁, a₂, a₃} : Finset α) := (Finset.mem_sdiff.mp hw_sdiff).1
    have hwf : w ∉ f := (Finset.mem_sdiff.mp hw_sdiff).2
    have hf_sub_er : f ⊆ ({a₀, a₁, a₂, a₃} : Finset α).erase w := fun x hx =>
      Finset.mem_erase.mpr ⟨fun hxw => hwf (hxw ▸ hx), hSub hx⟩
    have hEr_card : (({a₀, a₁, a₂, a₃} : Finset α).erase w).card = 3 := by
      rw [Finset.card_erase_of_mem hwA, hA4]
    have hf_er : f = ({a₀, a₁, a₂, a₃} : Finset α).erase w :=
      Finset.eq_of_subset_of_card_le hf_sub_er (by omega)
    rw [hf_er]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwA
    rcases hwA with rfl | rfl | rfl | rfl
    · left
      exact Finset.erase_insert (by simp [h01, h02, h03])
    · right; left
      rw [Finset.insert_comm a₀ w]
      exact Finset.erase_insert (by simp [h01.symm, h12, h13])
    · right; right; left
      rw [Finset.insert_comm a₁ w, Finset.insert_comm a₀ w]
      exact Finset.erase_insert (by simp [h02.symm, h12.symm, h23])
    · right; right; right
      have hPerm : ({a₀, a₁, a₂, w} : Finset α) = {w, a₀, a₁, a₂} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl | rfl) <;> simp
        · rintro (rfl | rfl | rfl | rfl) <;> simp
      rw [hPerm]
      exact Finset.erase_insert (by simp [h03.symm, h13.symm, h23.symm])

  have hSub3Of4 : ∀ {α : Type} [DecidableEq α] {u v w a₀ a₁ a₂ a₃ : α},
      (u = a₀ ∨ u = a₁ ∨ u = a₂ ∨ u = a₃) →
      (v = a₀ ∨ v = a₁ ∨ v = a₂ ∨ v = a₃) →
      (w = a₀ ∨ w = a₁ ∨ w = a₂ ∨ w = a₃) →
      ({u, v, w} : Finset α) ⊆ {a₀, a₁, a₂, a₃} := by
    intro α _ u v w a₀ a₁ a₂ a₃ hu hv hw x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl
    · exact hu
    · exact hv
    · exact hw

  have hNodup3 : ∀ {α : Type} {A B C : Finset α} {x y : α},
      x ∈ A → x ∉ B → x ∉ C → y ∈ B → y ∉ C → ([A, B, C] : List (Finset α)).Nodup := by
    intro α A B C x y hxA hxB hxC hyB hyC
    rw [List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, List.nodup_singleton C⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (rfl | rfl)
      · exact hxB hxA
      · exact hxC hxA
    · simp only [List.mem_singleton]
      rintro rfl
      exact hyC hyB

  have hNodup2 : ∀ {α : Type} {A B : Finset α} {x : α},
      x ∈ A → x ∉ B → ([A, B] : List (Finset α)).Nodup := by
    intro α A B x hxA hxB
    rw [List.nodup_cons]
    refine ⟨?_, List.nodup_singleton B⟩
    simp only [List.mem_singleton]
    rintro rfl
    exact hxB hxA

  have hFlatSingle : ∀ {α β : Type} (L : List α) (g : α → List β),
      L.flatMap g = L.flatMap (fun x => [x].flatMap g) := by
    intro α β L g
    congr 1
    funext x
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]

  have hSingleTri : ∀ t : Fin V_2d.length × Fin V_2d.length × Fin V_2d.length,
      ({t.1, t.2.1, t.2.2} : Finset (Fin V_2d.length)).card = 3 →
      (t.1 ∈ M_act ∨ t.2.1 ∈ M_act ∨ t.2.2 ∈ M_act) →
      let S_t : Finset (Fin V_2d.length) := {t.1, t.2.1, t.2.2}
      let tri_tets := bicollarCombTets V_2d M_act [t]
      tri_tets ≠ [] ∧
      (tri_tets.map tetFinset).Nodup ∧
      (∀ q ∈ tri_tets, (tetFinset q).image π = S_t) ∧
      (∃ q ∈ tri_tets,
        ({bicIdx M_act t.1 ⟨1, by decide⟩,
          bicIdx M_act t.2.1 ⟨1, by decide⟩,
          bicIdx M_act t.2.2 ⟨1, by decide⟩} : Finset (Fin (3 * V_2d.length))) ⊆ tetFinset q) ∧
      (∀ (isHi : Bool) (a b : Fin V_2d.length), a ≠ b → a ∈ S_t → b ∈ S_t →
        let ℓ_lo : Fin 3 := if isHi then ⟨1, by decide⟩ else ⟨0, by decide⟩
        let ℓ_hi : Fin 3 := if isHi then ⟨2, by decide⟩ else ⟨1, by decide⟩
        (a ∈ M_act → b ∈ M_act →
          let j₀ := if a.val < b.val then a else b
          let j₁ := if a.val < b.val then b else a
          (∃ q₁ ∈ tri_tets,
            ({bicIdx M_act j₀ ℓ_lo, bicIdx M_act j₁ ℓ_lo, bicIdx M_act j₁ ℓ_hi} :
              Finset (Fin (3 * V_2d.length))) ⊆ tetFinset q₁) ∧
          (∃ q₂ ∈ tri_tets,
            ({bicIdx M_act j₀ ℓ_lo, bicIdx M_act j₁ ℓ_hi, bicIdx M_act j₀ ℓ_hi} :
              Finset (Fin (3 * V_2d.length))) ⊆ tetFinset q₂)) ∧
        (a ∉ M_act → b ∈ M_act →
          ∃ q ∈ tri_tets,
            ({bicIdx M_act a ⟨1, by decide⟩, bicIdx M_act b ℓ_lo, bicIdx M_act b ℓ_hi} :
              Finset (Fin (3 * V_2d.length))) ⊆ tetFinset q)) ∧
      (∀ q ∈ tri_tets, ∀ f : Finset (Fin (3 * V_2d.length)), f.card = 3 → f ⊆ tetFinset q →
        (∃ v ∈ f, π v ∈ M_act ∧ v.val % 3 = 1) →
        (∃ q' ∈ tri_tets, tetFinset q' ≠ tetFinset q ∧ f ⊆ tetFinset q') ∨
        (∃ (isHi : Bool) (a b : Fin V_2d.length),
          a.val < b.val ∧ a ∈ S_t ∧ b ∈ S_t ∧ a ∈ M_act ∧ b ∈ M_act ∧
          let ℓ_lo : Fin 3 := if isHi then ⟨1, by decide⟩ else ⟨0, by decide⟩
          let ℓ_hi : Fin 3 := if isHi then ⟨2, by decide⟩ else ⟨1, by decide⟩
          (f = {bicIdx M_act a ℓ_lo, bicIdx M_act b ℓ_lo, bicIdx M_act b ℓ_hi} ∨
           f = {bicIdx M_act a ℓ_lo, bicIdx M_act b ℓ_hi, bicIdx M_act a ℓ_hi})) ∨
        (∃ (isHi : Bool) (p b : Fin V_2d.length),
          p ∈ S_t ∧ b ∈ S_t ∧ p ∉ M_act ∧ b ∈ M_act ∧
          let ℓ_lo : Fin 3 := if isHi then ⟨1, by decide⟩ else ⟨0, by decide⟩
          let ℓ_hi : Fin 3 := if isHi then ⟨2, by decide⟩ else ⟨1, by decide⟩
          f = {bicIdx M_act p ⟨1, by decide⟩, bicIdx M_act b ℓ_lo, bicIdx M_act b ℓ_hi})) := by
    intro t hScard hActT
    dsimp only
    generalize hTriTets_def : bicollarCombTets V_2d M_act [t] = tri_tets
    generalize hSt_def : ({t.1, t.2.1, t.2.2} : Finset (Fin V_2d.length)) = S_t at hScard ⊢
    let inT : Fin V_2d.length → Bool := fun i => decide (i = t.1 ∨ i = t.2.1 ∨ i = t.2.2)
    let act : List (Fin V_2d.length) := (List.finRange V_2d.length).filter (fun i => inT i && decide (i ∈ M_act))
    let pinch : List (Fin V_2d.length) := (List.finRange V_2d.length).filter (fun i => inT i && decide (i ∉ M_act))
    have hMemAct : ∀ i : Fin V_2d.length, i ∈ act ↔ i ∈ S_t ∧ i ∈ M_act := by
      intro i
      rw [← hSt_def]
      simp only [act, inT, List.mem_filter, List.mem_finRange, true_and,
        Bool.and_eq_true, decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton]
    have hMemPinch : ∀ i : Fin V_2d.length, i ∈ pinch ↔ i ∈ S_t ∧ i ∉ M_act := by
      intro i
      rw [← hSt_def]
      simp only [pinch, inT, List.mem_filter, List.mem_finRange, true_and,
        Bool.and_eq_true, decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton]
    have hNodupAct : act.Nodup := (List.nodup_finRange V_2d.length).filter _
    have hNodupPinch : pinch.Nodup := (List.nodup_finRange V_2d.length).filter _
    have hLtAct : List.Pairwise (· < ·) act := (List.pairwise_lt_finRange V_2d.length).filter _
    have hLtPinch : List.Pairwise (· < ·) pinch := (List.pairwise_lt_finRange V_2d.length).filter _
    have hNodupAP : (act ++ pinch).Nodup := by
      rw [List.nodup_append]
      refine ⟨hNodupAct, hNodupPinch, ?_⟩
      intro x hx y hy hxy
      subst hxy
      exact (hMemPinch x).mp hy |>.2 ((hMemAct x).mp hx |>.2)
    have hToFinAP : (act ++ pinch).toFinset = S_t := by
      ext i
      simp only [List.toFinset_append, Finset.mem_union, List.mem_toFinset, hMemAct, hMemPinch]
      by_cases hi : i ∈ M_act <;> simp [hi]
    have hLenSum : act.length + pinch.length = 3 := by
      have h1 : (act ++ pinch).toFinset.card = (act ++ pinch).length :=
        List.toFinset_card_of_nodup hNodupAP
      rw [hToFinAP, hScard, List.length_append] at h1
      exact h1.symm
    have hActNonempty : 1 ≤ act.length := by
      rcases hActT with h1 | h2 | h3
      · exact List.length_pos_of_mem ((hMemAct t.1).mpr ⟨by rw [← hSt_def]; simp, h1⟩)
      · exact List.length_pos_of_mem ((hMemAct t.2.1).mpr ⟨by rw [← hSt_def]; simp, h2⟩)
      · exact List.length_pos_of_mem ((hMemAct t.2.2).mpr ⟨by rw [← hSt_def]; simp, h3⟩)
    let ℓ_lo_of : Bool → Fin 3 := fun isHi => if isHi then ⟨1, by decide⟩ else ⟨0, by decide⟩
    let ℓ_hi_of : Bool → Fin 3 := fun isHi => if isHi then ⟨2, by decide⟩ else ⟨1, by decide⟩
    have hLoTrue : ℓ_lo_of true = ⟨1, by decide⟩ := rfl
    have hHiFalse : ℓ_hi_of false = ⟨1, by decide⟩ := rfl
    have hℓ_ne : ∀ isHi : Bool, ℓ_lo_of isHi ≠ ℓ_hi_of isHi := by
      intro isHi; cases isHi <;> decide
    let d_of : Bool → Fin V_2d.length → Fin (3 * V_2d.length) :=
      fun isHi i => bicIdx M_act i (ℓ_lo_of isHi)
    let u_of : Bool → Fin V_2d.length → Fin (3 * V_2d.length) :=
      fun isHi i => bicIdx M_act i (ℓ_hi_of isHi)
    let P_of : Fin V_2d.length → Fin (3 * V_2d.length) :=
      fun p => bicIdx M_act p ⟨1, by decide⟩
    have hActRfl : (List.finRange V_2d.length).filter
        (fun i => decide (i = t.1 ∨ i = t.2.1 ∨ i = t.2.2) && decide (i ∈ M_act)) = act := rfl
    have hPinchRfl : (List.finRange V_2d.length).filter
        (fun i => decide (i = t.1 ∨ i = t.2.1 ∨ i = t.2.2) && decide (i ∉ M_act)) = pinch := rfl

    rcases hActEq : act with _ | ⟨i₀, _ | ⟨i₁, _ | ⟨i₂, _ | ⟨i₃, restA⟩⟩⟩⟩
    · rw [hActEq] at hActNonempty; simp at hActNonempty
    · 
      
      
      have hPinchLen : pinch.length = 2 := by rw [hActEq] at hLenSum; simp only [List.length_cons, List.length_nil] at hLenSum; omega
      rcases hPinchEq : pinch with _ | ⟨p₀, _ | ⟨p₁, _ | _⟩⟩ <;>
        try (rw [hPinchEq] at hPinchLen; simp only [List.length_cons, List.length_nil] at hPinchLen; omega)
      have hp_lt : p₀.val < p₁.val := by
        rw [hPinchEq] at hLtPinch
        exact (List.pairwise_cons.mp hLtPinch).1 p₁ (by simp)
      have hp01 : p₀ ≠ p₁ := fun h => (ne_of_lt hp_lt) (congrArg Fin.val h)
      have hi₀_mem : i₀ ∈ S_t ∧ i₀ ∈ M_act := (hMemAct i₀).mp (by simp [hActEq])
      have hp₀_mem : p₀ ∈ S_t ∧ p₀ ∉ M_act := (hMemPinch p₀).mp (by simp [hPinchEq])
      have hp₁_mem : p₁ ∈ S_t ∧ p₁ ∉ M_act := (hMemPinch p₁).mp (by simp [hPinchEq])
      have hi₀_act : i₀ ∈ M_act := hi₀_mem.2
      have hp₀_inact : p₀ ∉ M_act := hp₀_mem.2
      have hp₁_inact : p₁ ∉ M_act := hp₁_mem.2
      have hp₀i₀ : p₀ ≠ i₀ := fun h => hp₀_inact (h ▸ hi₀_act)
      have hp₁i₀ : p₁ ≠ i₀ := fun h => hp₁_inact (h ▸ hi₀_act)
      have hSt_eq : S_t = {p₀, p₁, i₀} := by
        rw [← hToFinAP, hActEq, hPinchEq]
        ext x
        simp only [List.cons_append, List.nil_append, List.toFinset_cons, List.toFinset_nil,
          insert_empty_eq, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl) <;> simp
        · rintro (rfl | rfl | rfl) <;> simp
      let c_sgn : Bool := @decide
        (0 < det2D (V_2d[p₁.val]'p₁.isLt - V_2d[p₀.val]'p₀.isLt)
                   (V_2d[i₀.val]'i₀.isLt - V_2d[p₀.val]'p₀.isLt))
        (Classical.propDecidable _)
      let q₁ : Bool → Fin (3 * V_2d.length) × Fin (3 * V_2d.length) ×
          Fin (3 * V_2d.length) × Fin (3 * V_2d.length) :=
        fun isHi =>
          let q := (P_of p₀, P_of p₁, d_of isHi i₀, u_of isHi i₀)
          if c_sgn then q else (q.1, q.2.1, q.2.2.2, q.2.2.1)
      have hEmit : tri_tets = [q₁ false, q₁ true] := by
        rw [← hTriTets_def]
        unfold bicollarCombTets
        dsimp only
        rw [List.flatMap_cons, List.flatMap_nil, List.append_nil,
            hActRfl, hPinchRfl, hActEq, hPinchEq]
        rfl
      let H₁ : Bool → Finset (Fin (3 * V_2d.length)) :=
        fun isHi => {P_of p₀, P_of p₁, d_of isHi i₀, u_of isHi i₀}
      have hFin₁ : ∀ isHi : Bool, tetFinset (q₁ isHi) = H₁ isHi :=
        fun isHi => hSwapFin c_sgn _
      have hFalseNeTrue : H₁ false ≠ H₁ true := by
        intro hEq
        have hz_in : d_of false i₀ ∈ H₁ false := by dsimp only [H₁]; simp
        rw [hEq] at hz_in
        dsimp only [H₁] at hz_in
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in
        rcases hz_in with h | h | h | h
        · exact hNotZeroSlot hi₀_act p₀ ⟨1, by decide⟩ (by decide) h.symm
        · exact hNotZeroSlot hi₀_act p₁ ⟨1, by decide⟩ (by decide) h.symm
        · exact hNotZeroSlot hi₀_act i₀ (ℓ_lo_of true) (by decide) h.symm
        · exact hNotZeroSlot hi₀_act i₀ (ℓ_hi_of true) (by decide) h.symm
      refine ⟨by rw [hEmit]; simp, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hEmit]; simp only [List.map_cons, List.map_nil, hFin₁]
        exact hNodup2 (x := d_of false i₀) (by dsimp only [H₁]; simp) (fun hm => by
          dsimp only [H₁] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h
          · exact hNotZeroSlot hi₀_act p₀ ⟨1, by decide⟩ (by decide) h.symm
          · exact hNotZeroSlot hi₀_act p₁ ⟨1, by decide⟩ (by decide) h.symm
          · exact hNotZeroSlot hi₀_act i₀ (ℓ_lo_of true) (by decide) h.symm
          · exact hNotZeroSlot hi₀_act i₀ (ℓ_hi_of true) (by decide) h.symm)
      · intro q hq
        rw [hEmit] at hq
        have hSetH1 : ({p₀, p₁, i₀, i₀} : Finset (Fin V_2d.length)) = S_t := by
          rw [hSt_eq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl | rfl) <;> simp
          · rintro (rfl | rfl | rfl) <;> simp
        rcases List.mem_cons.mp hq with rfl | hq'
        · rw [hFin₁ false]; dsimp only [H₁, P_of, d_of, u_of]
          simp only [Finset.image_insert, Finset.image_singleton, hBicPi, hSetH1]
        · rcases List.mem_singleton.mp hq' with rfl
          rw [hFin₁ true]; dsimp only [H₁, P_of, d_of, u_of]
          simp only [Finset.image_insert, Finset.image_singleton, hBicPi, hSetH1]
      · refine ⟨q₁ false, by rw [hEmit]; simp, ?_⟩
        rw [hFin₁ false]
        have ht1 : t.1 ∈ ({p₀, p₁, i₀} : Finset (Fin V_2d.length)) := by
          rw [← hSt_eq, ← hSt_def]; simp
        have ht2 : t.2.1 ∈ ({p₀, p₁, i₀} : Finset (Fin V_2d.length)) := by
          rw [← hSt_eq, ← hSt_def]; simp
        have ht3 : t.2.2 ∈ ({p₀, p₁, i₀} : Finset (Fin V_2d.length)) := by
          rw [← hSt_eq, ← hSt_def]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht1 ht2 ht3
        change ({bicIdx M_act t.1 ⟨1, by decide⟩,
                 bicIdx M_act t.2.1 ⟨1, by decide⟩,
                 bicIdx M_act t.2.2 ⟨1, by decide⟩} : Finset _) ⊆
          {bicIdx M_act p₀ ⟨1, by decide⟩, bicIdx M_act p₁ ⟨1, by decide⟩,
           d_of false i₀, bicIdx M_act i₀ ⟨1, by decide⟩}
        apply hSub3Of4
        · rcases ht1 with rfl | rfl | rfl <;> simp
        · rcases ht2 with rfl | rfl | rfl <;> simp
        · rcases ht3 with rfl | rfl | rfl <;> simp
      · intro isHi a b hab haS hbS
        let ℓ_lo : Fin 3 := if isHi then ⟨1, by decide⟩ else ⟨0, by decide⟩
        let ℓ_hi : Fin 3 := if isHi then ⟨2, by decide⟩ else ⟨1, by decide⟩
        rw [hSt_eq] at haS hbS
        simp only [Finset.mem_insert, Finset.mem_singleton] at haS hbS
        refine ⟨?_, ?_⟩
        · intro haAct hbAct
          exfalso
          have ha_i : a = i₀ := by
            rcases haS with rfl | rfl | rfl
            · exact absurd haAct hp₀_inact
            · exact absurd haAct hp₁_inact
            · rfl
          have hb_i : b = i₀ := by
            rcases hbS with rfl | rfl | rfl
            · exact absurd hbAct hp₀_inact
            · exact absurd hbAct hp₁_inact
            · rfl
          exact hab (ha_i.trans hb_i.symm)
        · intro haInact hbAct
          have hb_i : b = i₀ := by
            rcases hbS with rfl | rfl | rfl
            · exact absurd hbAct hp₀_inact
            · exact absurd hbAct hp₁_inact
            · rfl
          subst hb_i
          have ha_p : a = p₀ ∨ a = p₁ := by
            rcases haS with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd hi₀_act haInact
          refine ⟨q₁ isHi, by rw [hEmit]; cases isHi <;> simp, ?_⟩
          rw [hFin₁ isHi]
          dsimp only [H₁, P_of, d_of, u_of, ℓ_lo_of, ℓ_hi_of, ℓ_lo, ℓ_hi]
          rcases ha_p with rfl | rfl
          · exact hSub3Of4 (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl)))
          · exact hSub3Of4 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl)))
      · intro q hq f hf3 hSub ⟨v, hv_f, hv_act, hv_mod⟩
        have hq_layer : ∃ isHi : Bool, q = q₁ isHi := by
          rw [hEmit] at hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact ⟨false, rfl⟩
          · exact ⟨true, List.mem_singleton.mp hq'⟩
        obtain ⟨isHi, rfl⟩ := hq_layer
        rw [hFin₁ isHi] at hSub
        dsimp only [H₁] at hSub
        have hFaces := hThreeOfFour
          (hNePi hp01 _ _) (hNePi hp₀i₀ _ _) (hNePi hp₀i₀ _ _)
          (hNePi hp₁i₀ _ _) (hNePi hp₁i₀ _ _) (hNeSlot hi₀_act (hℓ_ne isHi))
          f hf3 hSub
        rcases hFaces with rfl | rfl | rfl | rfl
        · right; right
          exact ⟨isHi, p₁, i₀, hp₁_mem.1, hi₀_mem.1, hp₁_inact, hi₀_act, rfl⟩
        · right; right
          exact ⟨isHi, p₀, i₀, hp₀_mem.1, hi₀_mem.1, hp₀_inact, hi₀_act, rfl⟩
        · cases isHi
          · left
            refine ⟨q₁ true, by rw [hEmit]; simp, ?_, ?_⟩
            · rw [hFin₁ true, hFin₁ false]; exact hFalseNeTrue.symm
            · rw [hFin₁ true]; dsimp only [H₁, P_of, d_of, u_of]; rw [hHiFalse, hLoTrue]
              exact hSub3Of4 (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))
          · exfalso
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv_f
            rcases hv_f with rfl | rfl | rfl
            · exact hp₀_inact (by simpa only [P_of, hBicPi] using hv_act)
            · exact hp₁_inact (by simpa only [P_of, hBicPi] using hv_act)
            · have := hBicModAct hi₀_act (ℓ_hi_of true)
              rw [this] at hv_mod; revert hv_mod; decide
        · cases isHi
          · exfalso
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv_f
            rcases hv_f with rfl | rfl | rfl
            · exact hp₀_inact (by simpa only [P_of, hBicPi] using hv_act)
            · exact hp₁_inact (by simpa only [P_of, hBicPi] using hv_act)
            · have := hBicModAct hi₀_act (ℓ_lo_of false)
              rw [this] at hv_mod; revert hv_mod; decide
          · left
            refine ⟨q₁ false, by rw [hEmit]; simp, ?_, ?_⟩
            · rw [hFin₁ false, hFin₁ true]; exact hFalseNeTrue
            · rw [hFin₁ false]; dsimp only [H₁, P_of, d_of, u_of]; rw [hLoTrue, hHiFalse]
              exact hSub3Of4 (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl)))

    · 
      
      
      have hPinchLen : pinch.length = 1 := by rw [hActEq] at hLenSum; simp only [List.length_cons, List.length_nil] at hLenSum; omega
      rcases hPinchEq : pinch with _ | ⟨p₀, _ | _⟩ <;>
        try (rw [hPinchEq] at hPinchLen; simp only [List.length_cons, List.length_nil] at hPinchLen; omega)
      have hi_lt : i₀.val < i₁.val := by
        rw [hActEq] at hLtAct
        exact (List.pairwise_cons.mp hLtAct).1 i₁ (by simp)
      have hi01 : i₀ ≠ i₁ := fun h => (ne_of_lt hi_lt) (congrArg Fin.val h)
      have hi₀_mem : i₀ ∈ S_t ∧ i₀ ∈ M_act := (hMemAct i₀).mp (by simp [hActEq])
      have hi₁_mem : i₁ ∈ S_t ∧ i₁ ∈ M_act := (hMemAct i₁).mp (by simp [hActEq])
      have hp₀_mem : p₀ ∈ S_t ∧ p₀ ∉ M_act := (hMemPinch p₀).mp (by simp [hPinchEq])
      have hi₀_act : i₀ ∈ M_act := hi₀_mem.2
      have hi₁_act : i₁ ∈ M_act := hi₁_mem.2
      have hp₀_inact : p₀ ∉ M_act := hp₀_mem.2
      have hp₀i₀ : p₀ ≠ i₀ := fun h => hp₀_inact (h ▸ hi₀_act)
      have hp₀i₁ : p₀ ≠ i₁ := fun h => hp₀_inact (h ▸ hi₁_act)
      have hSt_eq : S_t = {p₀, i₀, i₁} := by
        rw [← hToFinAP, hActEq, hPinchEq]
        ext x
        simp only [List.cons_append, List.nil_append, List.toFinset_cons, List.toFinset_nil,
          insert_empty_eq, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl) <;> simp
        · rintro (rfl | rfl | rfl) <;> simp
      let c_sgn : Bool := @decide
        (0 < det2D (V_2d[i₀.val]'i₀.isLt - V_2d[p₀.val]'p₀.isLt)
                   (V_2d[i₁.val]'i₁.isLt - V_2d[p₀.val]'p₀.isLt))
        (Classical.propDecidable _)
      let q₁ : Bool → Fin (3 * V_2d.length) × Fin (3 * V_2d.length) ×
          Fin (3 * V_2d.length) × Fin (3 * V_2d.length) :=
        fun isHi =>
          let q := (P_of p₀, d_of isHi i₀, d_of isHi i₁, u_of isHi i₁)
          if c_sgn then q else (q.1, q.2.1, q.2.2.2, q.2.2.1)
      let q₂ : Bool → Fin (3 * V_2d.length) × Fin (3 * V_2d.length) ×
          Fin (3 * V_2d.length) × Fin (3 * V_2d.length) :=
        fun isHi =>
          let q := (P_of p₀, d_of isHi i₀, u_of isHi i₁, u_of isHi i₀)
          if c_sgn then q else (q.1, q.2.1, q.2.2.2, q.2.2.1)
      have hEmit : tri_tets = [q₁ false, q₂ false, q₁ true, q₂ true] := by
        rw [← hTriTets_def]
        unfold bicollarCombTets
        dsimp only
        rw [List.flatMap_cons, List.flatMap_nil, List.append_nil,
            hActRfl, hPinchRfl, hActEq, hPinchEq]
        rfl
      let G₁ : Bool → Finset (Fin (3 * V_2d.length)) :=
        fun isHi => {P_of p₀, d_of isHi i₀, d_of isHi i₁, u_of isHi i₁}
      let G₂ : Bool → Finset (Fin (3 * V_2d.length)) :=
        fun isHi => {P_of p₀, d_of isHi i₀, u_of isHi i₁, u_of isHi i₀}
      have hFin₁ : ∀ isHi : Bool, tetFinset (q₁ isHi) = G₁ isHi :=
        fun isHi => hSwapFin c_sgn _
      have hFin₂ : ∀ isHi : Bool, tetFinset (q₂ isHi) = G₂ isHi :=
        fun isHi => hSwapFin c_sgn _
      have hd₁_not_G₂ : ∀ isHi : Bool, d_of isHi i₁ ∉ G₂ isHi := by
        intro isHi hm
        dsimp only [G₂] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h | h
        · exact hNePi hp₀i₁.symm _ _ h
        · exact hNePi hi01.symm _ _ h
        · exact hNeSlot hi₁_act (hℓ_ne isHi) h
        · exact hNePi hi01.symm _ _ h
      have hG12_ne : ∀ isHi : Bool, G₁ isHi ≠ G₂ isHi :=
        fun isHi hEq => hd₁_not_G₂ isHi (hEq ▸ by dsimp only [G₁]; simp)
      have hNotInTrueG : ∀ B ∈ ([G₁ true, G₂ true] : List (Finset (Fin (3 * V_2d.length)))),
          d_of false i₀ ∉ B := by
        intro B hB hm
        rcases List.mem_cons.mp hB with rfl | hB'
        · dsimp only [G₁] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h
          · exact hNotZeroSlot hi₀_act p₀ ⟨1, by decide⟩ (by decide) h.symm
          · exact hNotZeroSlot hi₀_act i₀ (ℓ_lo_of true) (by decide) h.symm
          · exact hNotZeroSlot hi₀_act i₁ (ℓ_lo_of true) (by decide) h.symm
          · exact hNotZeroSlot hi₀_act i₁ (ℓ_hi_of true) (by decide) h.symm
        · rcases List.mem_singleton.mp hB' with rfl
          dsimp only [G₂] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h
          · exact hNotZeroSlot hi₀_act p₀ ⟨1, by decide⟩ (by decide) h.symm
          · exact hNotZeroSlot hi₀_act i₀ (ℓ_lo_of true) (by decide) h.symm
          · exact hNotZeroSlot hi₀_act i₁ (ℓ_hi_of true) (by decide) h.symm
          · exact hNotZeroSlot hi₀_act i₀ (ℓ_hi_of true) (by decide) h.symm
      refine ⟨by rw [hEmit]; simp, ?_, ?_, ?_, ?_, ?_⟩
      · have hMapEq : tri_tets.map tetFinset = [G₁ false, G₂ false] ++ [G₁ true, G₂ true] := by
          rw [hEmit]; simp [hFin₁, hFin₂]
        rw [hMapEq, List.nodup_append]
        refine ⟨hNodup2 (by dsimp only [G₁]; simp) (hd₁_not_G₂ false),
                hNodup2 (by dsimp only [G₁]; simp) (hd₁_not_G₂ true), ?_⟩
        intro A hA B hB hEq
        have hzA : d_of false i₀ ∈ A := by
          rcases List.mem_cons.mp hA with rfl | hA'
          · dsimp only [G₁]; simp
          · rcases List.mem_singleton.mp hA' with rfl; dsimp only [G₂]; simp
        exact hNotInTrueG B hB (hEq ▸ hzA)
      · intro q hq
        rw [hEmit] at hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        have hSetG1 : ({p₀, i₀, i₁, i₁} : Finset (Fin V_2d.length)) = S_t := by
          rw [hSt_eq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl | rfl) <;> simp
          · rintro (rfl | rfl | rfl) <;> simp
        have hSetG2 : ({p₀, i₀, i₁, i₀} : Finset (Fin V_2d.length)) = S_t := by
          rw [hSt_eq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl | rfl) <;> simp
          · rintro (rfl | rfl | rfl) <;> simp
        rcases hq with rfl | rfl | rfl | rfl
        · rw [hFin₁ false]; dsimp only [G₁, P_of, d_of, u_of]
          simp only [Finset.image_insert, Finset.image_singleton, hBicPi, hSetG1]
        · rw [hFin₂ false]; dsimp only [G₂, P_of, d_of, u_of]
          simp only [Finset.image_insert, Finset.image_singleton, hBicPi, hSetG2]
        · rw [hFin₁ true]; dsimp only [G₁, P_of, d_of, u_of]
          simp only [Finset.image_insert, Finset.image_singleton, hBicPi, hSetG1]
        · rw [hFin₂ true]; dsimp only [G₂, P_of, d_of, u_of]
          simp only [Finset.image_insert, Finset.image_singleton, hBicPi, hSetG2]
      · refine ⟨q₂ false, by rw [hEmit]; simp, ?_⟩
        rw [hFin₂ false]
        have ht1 : t.1 ∈ ({p₀, i₀, i₁} : Finset (Fin V_2d.length)) := by
          rw [← hSt_eq, ← hSt_def]; simp
        have ht2 : t.2.1 ∈ ({p₀, i₀, i₁} : Finset (Fin V_2d.length)) := by
          rw [← hSt_eq, ← hSt_def]; simp
        have ht3 : t.2.2 ∈ ({p₀, i₀, i₁} : Finset (Fin V_2d.length)) := by
          rw [← hSt_eq, ← hSt_def]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht1 ht2 ht3
        change ({bicIdx M_act t.1 ⟨1, by decide⟩,
                 bicIdx M_act t.2.1 ⟨1, by decide⟩,
                 bicIdx M_act t.2.2 ⟨1, by decide⟩} : Finset _) ⊆
          {bicIdx M_act p₀ ⟨1, by decide⟩, d_of false i₀,
           bicIdx M_act i₁ ⟨1, by decide⟩, bicIdx M_act i₀ ⟨1, by decide⟩}
        apply hSub3Of4
        · rcases ht1 with rfl | rfl | rfl <;> simp
        · rcases ht2 with rfl | rfl | rfl <;> simp
        · rcases ht3 with rfl | rfl | rfl <;> simp
      · intro isHi a b hab haS hbS
        let ℓ_lo : Fin 3 := if isHi then ⟨1, by decide⟩ else ⟨0, by decide⟩
        let ℓ_hi : Fin 3 := if isHi then ⟨2, by decide⟩ else ⟨1, by decide⟩
        rw [hSt_eq] at haS hbS
        simp only [Finset.mem_insert, Finset.mem_singleton] at haS hbS
        refine ⟨?_, ?_⟩
        · intro haAct hbAct
          let j₀ := if a.val < b.val then a else b
          let j₁ := if a.val < b.val then b else a
          have hj_lt : j₀.val < j₁.val := by
            dsimp only [j₀, j₁]
            have := Fin.val_ne_of_ne hab
            split_ifs <;> omega
          have hj₀_i : j₀ = i₀ ∨ j₀ = i₁ := by
            dsimp only [j₀]; split_ifs
            · rcases haS with rfl | rfl | rfl
              · exact absurd haAct hp₀_inact
              · exact Or.inl rfl
              · exact Or.inr rfl
            · rcases hbS with rfl | rfl | rfl
              · exact absurd hbAct hp₀_inact
              · exact Or.inl rfl
              · exact Or.inr rfl
          have hj₁_i : j₁ = i₀ ∨ j₁ = i₁ := by
            dsimp only [j₁]; split_ifs
            · rcases hbS with rfl | rfl | rfl
              · exact absurd hbAct hp₀_inact
              · exact Or.inl rfl
              · exact Or.inr rfl
            · rcases haS with rfl | rfl | rfl
              · exact absurd haAct hp₀_inact
              · exact Or.inl rfl
              · exact Or.inr rfl
          have hj_eq : j₀ = i₀ ∧ j₁ = i₁ := by
            rcases hj₀_i with h0 | h0 <;> rcases hj₁_i with h1 | h1
            · rw [h0, h1] at hj_lt; omega
            · exact ⟨h0, h1⟩
            · rw [h0, h1] at hj_lt; omega
            · rw [h0, h1] at hj_lt; omega
          change (∃ q_a ∈ tri_tets, ({bicIdx M_act j₀ ℓ_lo, bicIdx M_act j₁ ℓ_lo, bicIdx M_act j₁ ℓ_hi} : Finset _) ⊆ tetFinset q_a) ∧
                 (∃ q_b ∈ tri_tets, ({bicIdx M_act j₀ ℓ_lo, bicIdx M_act j₁ ℓ_hi, bicIdx M_act j₀ ℓ_hi} : Finset _) ⊆ tetFinset q_b)
          rw [hj_eq.1, hj_eq.2]
          refine ⟨⟨q₁ isHi, by rw [hEmit]; cases isHi <;> simp, ?_⟩,
                  ⟨q₂ isHi, by rw [hEmit]; cases isHi <;> simp, ?_⟩⟩
          · rw [hFin₁ isHi]; dsimp only [G₁, d_of, u_of, ℓ_lo_of, ℓ_hi_of, ℓ_lo, ℓ_hi]
            exact hSub3Of4 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl)))
          · rw [hFin₂ isHi]; dsimp only [G₂, d_of, u_of, ℓ_lo_of, ℓ_hi_of, ℓ_lo, ℓ_hi]
            exact hSub3Of4 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl)))
        · intro haInact hbAct
          have ha_p : a = p₀ := by
            rcases haS with rfl | rfl | rfl
            · rfl
            · exact absurd hi₀_act haInact
            · exact absurd hi₁_act haInact
          subst ha_p
          have hb_i : b = i₀ ∨ b = i₁ := by
            rcases hbS with rfl | rfl | rfl
            · exact absurd hbAct hp₀_inact
            · exact Or.inl rfl
            · exact Or.inr rfl
          rcases hb_i with rfl | rfl
          · refine ⟨q₂ isHi, by rw [hEmit]; cases isHi <;> simp, ?_⟩
            rw [hFin₂ isHi]; dsimp only [G₂, P_of, d_of, u_of, ℓ_lo_of, ℓ_hi_of, ℓ_lo, ℓ_hi]
            exact hSub3Of4 (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl)))
          · refine ⟨q₁ isHi, by rw [hEmit]; cases isHi <;> simp, ?_⟩
            rw [hFin₁ isHi]; dsimp only [G₁, P_of, d_of, u_of, ℓ_lo_of, ℓ_hi_of, ℓ_lo, ℓ_hi]
            exact hSub3Of4 (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl)))
      · intro q hq f hf3 hSub ⟨v, hv_f, hv_act, hv_mod⟩
        have hq_cases : (∃ isHi : Bool, q = q₁ isHi) ∨ (∃ isHi : Bool, q = q₂ isHi) := by
          rw [hEmit] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · exact Or.inl ⟨false, rfl⟩
          · exact Or.inr ⟨false, rfl⟩
          · exact Or.inl ⟨true, rfl⟩
          · exact Or.inr ⟨true, rfl⟩
        rcases hq_cases with ⟨isHi, rfl⟩ | ⟨isHi, rfl⟩
        · rw [hFin₁ isHi] at hSub
          dsimp only [G₁] at hSub
          have hFaces := hThreeOfFour
            (hNePi hp₀i₀ _ _) (hNePi hp₀i₁ _ _) (hNePi hp₀i₁ _ _)
            (hNePi hi01 _ _) (hNePi hi01 _ _) (hNeSlot hi₁_act (hℓ_ne isHi))
            f hf3 hSub
          rcases hFaces with rfl | rfl | rfl | rfl
          · right; left
            exact ⟨isHi, i₀, i₁, hi_lt, hi₀_mem.1, hi₁_mem.1, hi₀_act, hi₁_act, Or.inl rfl⟩
          · right; right
            exact ⟨isHi, p₀, i₁, hp₀_mem.1, hi₁_mem.1, hp₀_inact, hi₁_act, rfl⟩
          · left
            refine ⟨q₂ isHi, by rw [hEmit]; cases isHi <;> simp, ?_, ?_⟩
            · rw [hFin₂ isHi, hFin₁ isHi]; exact (hG12_ne isHi).symm
            · rw [hFin₂ isHi]; dsimp only [G₂]
              exact hSub3Of4 (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))
          · cases isHi
            · exfalso
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv_f
              rcases hv_f with rfl | rfl | rfl
              · exact hp₀_inact (by simpa only [P_of, hBicPi] using hv_act)
              · have := hBicModAct hi₀_act (ℓ_lo_of false)
                rw [this] at hv_mod; revert hv_mod; decide
              · have := hBicModAct hi₁_act (ℓ_lo_of false)
                rw [this] at hv_mod; revert hv_mod; decide
            · left
              refine ⟨q₂ false, by rw [hEmit]; simp, ?_, ?_⟩
              · rw [hFin₂ false, hFin₁ true]
                intro hEq; exact hNotInTrueG (G₁ true) (by simp) (hEq ▸ by dsimp only [G₂]; simp)
              · rw [hFin₂ false]; dsimp only [G₂, P_of, d_of, u_of]; rw [hLoTrue, hHiFalse]
                exact hSub3Of4 (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl)))
        · rw [hFin₂ isHi] at hSub
          dsimp only [G₂] at hSub
          have hFaces := hThreeOfFour
            (hNePi hp₀i₀ _ _) (hNePi hp₀i₁ _ _) (hNePi hp₀i₀ _ _)
            (hNePi hi01 _ _) (hNeSlot hi₀_act (hℓ_ne isHi)) (hNePi hi01.symm _ _)
            f hf3 hSub
          rcases hFaces with rfl | rfl | rfl | rfl
          · right; left
            exact ⟨isHi, i₀, i₁, hi_lt, hi₀_mem.1, hi₁_mem.1, hi₀_act, hi₁_act, Or.inr rfl⟩
          · cases isHi
            · left
              refine ⟨q₁ true, by rw [hEmit]; simp, ?_, ?_⟩
              · rw [hFin₁ true, hFin₂ false]
                intro hEq; exact hNotInTrueG (G₁ true) (by simp) (hEq.symm ▸ by dsimp only [G₂]; simp)
              · rw [hFin₁ true]; dsimp only [G₁, P_of, d_of, u_of]; rw [hHiFalse, hLoTrue]
                exact hSub3Of4 (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl))
            · exfalso
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv_f
              rcases hv_f with rfl | rfl | rfl
              · exact hp₀_inact (by simpa only [P_of, hBicPi] using hv_act)
              · have := hBicModAct hi₁_act (ℓ_hi_of true)
                rw [this] at hv_mod; revert hv_mod; decide
              · have := hBicModAct hi₀_act (ℓ_hi_of true)
                rw [this] at hv_mod; revert hv_mod; decide
          · right; right
            exact ⟨isHi, p₀, i₀, hp₀_mem.1, hi₀_mem.1, hp₀_inact, hi₀_act, rfl⟩
          · left
            refine ⟨q₁ isHi, by rw [hEmit]; cases isHi <;> simp, ?_, ?_⟩
            · rw [hFin₁ isHi, hFin₂ isHi]; exact hG12_ne isHi
            · rw [hFin₁ isHi]; dsimp only [G₁]
              exact hSub3Of4 (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl)))

    · 
      
      
      have hPinchLen : pinch.length = 0 := by rw [hActEq] at hLenSum; simp only [List.length_cons, List.length_nil] at hLenSum; omega
      rcases hPinchEq : pinch with _ | _ <;>
        try (rw [hPinchEq] at hPinchLen; simp only [List.length_cons, List.length_nil] at hPinchLen; omega)
      have hi_lt01 : i₀.val < i₁.val := by
        rw [hActEq] at hLtAct
        exact (List.pairwise_cons.mp hLtAct).1 i₁ (by simp)
      have hi_lt12 : i₁.val < i₂.val := by
        rw [hActEq] at hLtAct
        have hTail := (List.pairwise_cons.mp hLtAct).2
        exact (List.pairwise_cons.mp hTail).1 i₂ (by simp)
      have hi_lt02 : i₀.val < i₂.val := Nat.lt_trans hi_lt01 hi_lt12
      have hi01 : i₀ ≠ i₁ := fun h => (ne_of_lt hi_lt01) (congrArg Fin.val h)
      have hi02 : i₀ ≠ i₂ := fun h => (ne_of_lt hi_lt02) (congrArg Fin.val h)
      have hi12 : i₁ ≠ i₂ := fun h => (ne_of_lt hi_lt12) (congrArg Fin.val h)
      have hi₀_mem : i₀ ∈ S_t ∧ i₀ ∈ M_act := (hMemAct i₀).mp (by simp [hActEq])
      have hi₁_mem : i₁ ∈ S_t ∧ i₁ ∈ M_act := (hMemAct i₁).mp (by simp [hActEq])
      have hi₂_mem : i₂ ∈ S_t ∧ i₂ ∈ M_act := (hMemAct i₂).mp (by simp [hActEq])
      have hi₀_act : i₀ ∈ M_act := hi₀_mem.2
      have hi₁_act : i₁ ∈ M_act := hi₁_mem.2
      have hi₂_act : i₂ ∈ M_act := hi₂_mem.2
      have hSt_eq : S_t = {i₀, i₁, i₂} := by
        rw [← hToFinAP, hActEq, hPinchEq]
        ext x
        simp only [List.append_nil, List.toFinset_cons, List.toFinset_nil,
          insert_empty_eq, Finset.mem_insert, Finset.mem_singleton]
      let c_sgn : Bool := @decide
        (0 < det2D (V_2d[i₁.val]'i₁.isLt - V_2d[i₀.val]'i₀.isLt)
                   (V_2d[i₂.val]'i₂.isLt - V_2d[i₀.val]'i₀.isLt))
        (Classical.propDecidable _)
      let q₁ : Bool → Fin (3 * V_2d.length) × Fin (3 * V_2d.length) ×
          Fin (3 * V_2d.length) × Fin (3 * V_2d.length) :=
        fun isHi =>
          let q := (d_of isHi i₀, d_of isHi i₁, d_of isHi i₂, u_of isHi i₂)
          if c_sgn then q else (q.1, q.2.1, q.2.2.2, q.2.2.1)
      let q₂ : Bool → Fin (3 * V_2d.length) × Fin (3 * V_2d.length) ×
          Fin (3 * V_2d.length) × Fin (3 * V_2d.length) :=
        fun isHi =>
          let q := (d_of isHi i₀, d_of isHi i₁, u_of isHi i₂, u_of isHi i₁)
          if c_sgn then q else (q.1, q.2.1, q.2.2.2, q.2.2.1)
      let q₃ : Bool → Fin (3 * V_2d.length) × Fin (3 * V_2d.length) ×
          Fin (3 * V_2d.length) × Fin (3 * V_2d.length) :=
        fun isHi =>
          let q := (d_of isHi i₀, u_of isHi i₁, u_of isHi i₂, u_of isHi i₀)
          if c_sgn then q else (q.1, q.2.1, q.2.2.2, q.2.2.1)
      have hEmit : tri_tets = [q₁ false, q₂ false, q₃ false, q₁ true, q₂ true, q₃ true] := by
        rw [← hTriTets_def]
        unfold bicollarCombTets
        dsimp only
        rw [List.flatMap_cons, List.flatMap_nil, List.append_nil,
            hActRfl, hPinchRfl, hActEq, hPinchEq]
        rfl
      let F₁ : Bool → Finset (Fin (3 * V_2d.length)) :=
        fun isHi => {d_of isHi i₀, d_of isHi i₁, d_of isHi i₂, u_of isHi i₂}
      let F₂ : Bool → Finset (Fin (3 * V_2d.length)) :=
        fun isHi => {d_of isHi i₀, d_of isHi i₁, u_of isHi i₂, u_of isHi i₁}
      let F₃ : Bool → Finset (Fin (3 * V_2d.length)) :=
        fun isHi => {d_of isHi i₀, u_of isHi i₁, u_of isHi i₂, u_of isHi i₀}
      have hFin₁ : ∀ isHi : Bool, tetFinset (q₁ isHi) = F₁ isHi :=
        fun isHi => hSwapFin c_sgn _
      have hFin₂ : ∀ isHi : Bool, tetFinset (q₂ isHi) = F₂ isHi :=
        fun isHi => hSwapFin c_sgn _
      have hFin₃ : ∀ isHi : Bool, tetFinset (q₃ isHi) = F₃ isHi :=
        fun isHi => hSwapFin c_sgn _
      have hd₂_not_F₂ : ∀ isHi : Bool, d_of isHi i₂ ∉ F₂ isHi := by
        intro isHi hm
        dsimp only [F₂] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h | h
        · exact hNePi hi02.symm _ _ h
        · exact hNePi hi12.symm _ _ h
        · exact hNeSlot hi₂_act (hℓ_ne isHi) h
        · exact hNePi hi12.symm _ _ h
      have hd₂_not_F₃ : ∀ isHi : Bool, d_of isHi i₂ ∉ F₃ isHi := by
        intro isHi hm
        dsimp only [F₃] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h | h
        · exact hNePi hi02.symm _ _ h
        · exact hNePi hi12.symm _ _ h
        · exact hNeSlot hi₂_act (hℓ_ne isHi) h
        · exact hNePi hi02.symm _ _ h
      have hd₁_not_F₃ : ∀ isHi : Bool, d_of isHi i₁ ∉ F₃ isHi := by
        intro isHi hm
        dsimp only [F₃] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h | h
        · exact hNePi hi01.symm _ _ h
        · exact hNeSlot hi₁_act (hℓ_ne isHi) h
        · exact hNePi hi12 _ _ h
        · exact hNePi hi01.symm _ _ h
      have hF12_ne : ∀ isHi : Bool, F₁ isHi ≠ F₂ isHi :=
        fun isHi hEq => hd₂_not_F₂ isHi (hEq ▸ by dsimp only [F₁]; simp)
      have hF23_ne : ∀ isHi : Bool, F₂ isHi ≠ F₃ isHi :=
        fun isHi hEq => hd₁_not_F₃ isHi (hEq ▸ by dsimp only [F₂]; simp)
      have hNotInTrueF : ∀ B ∈ ([F₁ true, F₂ true, F₃ true] : List (Finset (Fin (3 * V_2d.length)))),
          d_of false i₀ ∉ B := by
        intro B hB hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with rfl | rfl | rfl
        · dsimp only [F₁] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h
          · exact hNotZeroSlot hi₀_act i₀ (ℓ_lo_of true) (by decide) h.symm
          · exact hNotZeroSlot hi₀_act i₁ (ℓ_lo_of true) (by decide) h.symm
          · exact hNotZeroSlot hi₀_act i₂ (ℓ_lo_of true) (by decide) h.symm
          · exact hNotZeroSlot hi₀_act i₂ (ℓ_hi_of true) (by decide) h.symm
        · dsimp only [F₂] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h
          · exact hNotZeroSlot hi₀_act i₀ (ℓ_lo_of true) (by decide) h.symm
          · exact hNotZeroSlot hi₀_act i₁ (ℓ_lo_of true) (by decide) h.symm
          · exact hNotZeroSlot hi₀_act i₂ (ℓ_hi_of true) (by decide) h.symm
          · exact hNotZeroSlot hi₀_act i₁ (ℓ_hi_of true) (by decide) h.symm
        · dsimp only [F₃] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h
          · exact hNotZeroSlot hi₀_act i₀ (ℓ_lo_of true) (by decide) h.symm
          · exact hNotZeroSlot hi₀_act i₁ (ℓ_hi_of true) (by decide) h.symm
          · exact hNotZeroSlot hi₀_act i₂ (ℓ_hi_of true) (by decide) h.symm
          · exact hNotZeroSlot hi₀_act i₀ (ℓ_hi_of true) (by decide) h.symm
      refine ⟨by rw [hEmit]; simp, ?_, ?_, ?_, ?_, ?_⟩
      · have hMapEq : tri_tets.map tetFinset =
            [F₁ false, F₂ false, F₃ false] ++ [F₁ true, F₂ true, F₃ true] := by
          rw [hEmit]; simp [hFin₁, hFin₂, hFin₃]
        rw [hMapEq, List.nodup_append]
        refine ⟨hNodup3 (by dsimp only [F₁]; simp) (hd₂_not_F₂ false) (hd₂_not_F₃ false)
                  (by dsimp only [F₂]; simp) (hd₁_not_F₃ false),
                hNodup3 (by dsimp only [F₁]; simp) (hd₂_not_F₂ true) (hd₂_not_F₃ true)
                  (by dsimp only [F₂]; simp) (hd₁_not_F₃ true), ?_⟩
        intro A hA B hB hEq
        have hzA : d_of false i₀ ∈ A := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
          rcases hA with rfl | rfl | rfl <;> (dsimp only [F₁, F₂, F₃]; simp)
        exact hNotInTrueF B hB (hEq ▸ hzA)
      · intro q hq
        rw [hEmit] at hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        have hSetF1 : ({i₀, i₁, i₂, i₂} : Finset (Fin V_2d.length)) = S_t := by
          rw [hSt_eq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl | rfl) <;> simp
          · rintro (rfl | rfl | rfl) <;> simp
        have hSetF2 : ({i₀, i₁, i₂, i₁} : Finset (Fin V_2d.length)) = S_t := by
          rw [hSt_eq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl | rfl) <;> simp
          · rintro (rfl | rfl | rfl) <;> simp
        have hSetF3 : ({i₀, i₁, i₂, i₀} : Finset (Fin V_2d.length)) = S_t := by
          rw [hSt_eq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl | rfl) <;> simp
          · rintro (rfl | rfl | rfl) <;> simp
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hFin₁ false]; dsimp only [F₁, d_of, u_of]
          simp only [Finset.image_insert, Finset.image_singleton, hBicPi, hSetF1]
        · rw [hFin₂ false]; dsimp only [F₂, d_of, u_of]
          simp only [Finset.image_insert, Finset.image_singleton, hBicPi, hSetF2]
        · rw [hFin₃ false]; dsimp only [F₃, d_of, u_of]
          simp only [Finset.image_insert, Finset.image_singleton, hBicPi, hSetF3]
        · rw [hFin₁ true]; dsimp only [F₁, d_of, u_of]
          simp only [Finset.image_insert, Finset.image_singleton, hBicPi, hSetF1]
        · rw [hFin₂ true]; dsimp only [F₂, d_of, u_of]
          simp only [Finset.image_insert, Finset.image_singleton, hBicPi, hSetF2]
        · rw [hFin₃ true]; dsimp only [F₃, d_of, u_of]
          simp only [Finset.image_insert, Finset.image_singleton, hBicPi, hSetF3]
      · refine ⟨q₃ false, by rw [hEmit]; simp, ?_⟩
        rw [hFin₃ false]
        have ht1 : t.1 ∈ ({i₀, i₁, i₂} : Finset (Fin V_2d.length)) := by
          rw [← hSt_eq, ← hSt_def]; simp
        have ht2 : t.2.1 ∈ ({i₀, i₁, i₂} : Finset (Fin V_2d.length)) := by
          rw [← hSt_eq, ← hSt_def]; simp
        have ht3 : t.2.2 ∈ ({i₀, i₁, i₂} : Finset (Fin V_2d.length)) := by
          rw [← hSt_eq, ← hSt_def]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht1 ht2 ht3
        change ({bicIdx M_act t.1 ⟨1, by decide⟩,
                 bicIdx M_act t.2.1 ⟨1, by decide⟩,
                 bicIdx M_act t.2.2 ⟨1, by decide⟩} : Finset _) ⊆
          {d_of false i₀, bicIdx M_act i₁ ⟨1, by decide⟩,
           bicIdx M_act i₂ ⟨1, by decide⟩, bicIdx M_act i₀ ⟨1, by decide⟩}
        apply hSub3Of4
        · rcases ht1 with rfl | rfl | rfl <;> simp
        · rcases ht2 with rfl | rfl | rfl <;> simp
        · rcases ht3 with rfl | rfl | rfl <;> simp
      · intro isHi a b hab haS hbS
        let ℓ_lo : Fin 3 := if isHi then ⟨1, by decide⟩ else ⟨0, by decide⟩
        let ℓ_hi : Fin 3 := if isHi then ⟨2, by decide⟩ else ⟨1, by decide⟩
        rw [hSt_eq] at haS hbS
        simp only [Finset.mem_insert, Finset.mem_singleton] at haS hbS
        refine ⟨?_, ?_⟩
        · intro _ _
          let j₀ := if a.val < b.val then a else b
          let j₁ := if a.val < b.val then b else a
          have hj_lt : j₀.val < j₁.val := by
            dsimp only [j₀, j₁]
            have := Fin.val_ne_of_ne hab
            split_ifs <;> omega
          have hj₀_i : j₀ = i₀ ∨ j₀ = i₁ ∨ j₀ = i₂ := by
            dsimp only [j₀]; split_ifs <;> assumption
          have hj₁_i : j₁ = i₀ ∨ j₁ = i₁ ∨ j₁ = i₂ := by
            dsimp only [j₁]; split_ifs <;> assumption
          change (∃ q_a ∈ tri_tets, ({bicIdx M_act j₀ ℓ_lo, bicIdx M_act j₁ ℓ_lo, bicIdx M_act j₁ ℓ_hi} : Finset _) ⊆ tetFinset q_a) ∧
                 (∃ q_b ∈ tri_tets, ({bicIdx M_act j₀ ℓ_lo, bicIdx M_act j₁ ℓ_hi, bicIdx M_act j₀ ℓ_hi} : Finset _) ⊆ tetFinset q_b)
          rcases hj₀_i with h0 | h0 | h0 <;> rcases hj₁_i with h1 | h1 | h1 <;>
            rw [h0, h1] at hj_lt ⊢ <;> try (omega)
          · refine ⟨⟨q₂ isHi, by rw [hEmit]; cases isHi <;> simp, ?_⟩,
                    ⟨q₃ isHi, by rw [hEmit]; cases isHi <;> simp, ?_⟩⟩
            · rw [hFin₂ isHi]; dsimp only [F₂, d_of, u_of, ℓ_lo_of, ℓ_hi_of, ℓ_lo, ℓ_hi]
              exact hSub3Of4 (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl)))
            · rw [hFin₃ isHi]; dsimp only [F₃, d_of, u_of, ℓ_lo_of, ℓ_hi_of, ℓ_lo, ℓ_hi]
              exact hSub3Of4 (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl)))
          · refine ⟨⟨q₁ isHi, by rw [hEmit]; cases isHi <;> simp, ?_⟩,
                    ⟨q₃ isHi, by rw [hEmit]; cases isHi <;> simp, ?_⟩⟩
            · rw [hFin₁ isHi]; dsimp only [F₁, d_of, u_of, ℓ_lo_of, ℓ_hi_of, ℓ_lo, ℓ_hi]
              exact hSub3Of4 (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl)))
            · rw [hFin₃ isHi]; dsimp only [F₃, d_of, u_of, ℓ_lo_of, ℓ_hi_of, ℓ_lo, ℓ_hi]
              exact hSub3Of4 (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl)))
          · refine ⟨⟨q₁ isHi, by rw [hEmit]; cases isHi <;> simp, ?_⟩,
                    ⟨q₂ isHi, by rw [hEmit]; cases isHi <;> simp, ?_⟩⟩
            · rw [hFin₁ isHi]; dsimp only [F₁, d_of, u_of, ℓ_lo_of, ℓ_hi_of, ℓ_lo, ℓ_hi]
              exact hSub3Of4 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl)))
            · rw [hFin₂ isHi]; dsimp only [F₂, d_of, u_of, ℓ_lo_of, ℓ_hi_of, ℓ_lo, ℓ_hi]
              exact hSub3Of4 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl)))
        · intro haInact _
          exfalso
          rcases haS with rfl | rfl | rfl
          · exact haInact hi₀_act
          · exact haInact hi₁_act
          · exact haInact hi₂_act
      · intro q hq f hf3 hSub ⟨v, hv_f, _, hv_mod⟩
        have hq_cases : (∃ isHi : Bool, q = q₁ isHi) ∨
                        (∃ isHi : Bool, q = q₂ isHi) ∨
                        (∃ isHi : Bool, q = q₃ isHi) := by
          rw [hEmit] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl ⟨false, rfl⟩
          · exact Or.inr (Or.inl ⟨false, rfl⟩)
          · exact Or.inr (Or.inr ⟨false, rfl⟩)
          · exact Or.inl ⟨true, rfl⟩
          · exact Or.inr (Or.inl ⟨true, rfl⟩)
          · exact Or.inr (Or.inr ⟨true, rfl⟩)
        rcases hq_cases with ⟨isHi, rfl⟩ | ⟨isHi, rfl⟩ | ⟨isHi, rfl⟩
        · rw [hFin₁ isHi] at hSub
          dsimp only [F₁] at hSub
          have hFaces := hThreeOfFour
            (hNePi hi01 _ _) (hNePi hi02 _ _) (hNePi hi02 _ _)
            (hNePi hi12 _ _) (hNePi hi12 _ _) (hNeSlot hi₂_act (hℓ_ne isHi))
            f hf3 hSub
          rcases hFaces with rfl | rfl | rfl | rfl
          · right; left
            exact ⟨isHi, i₁, i₂, hi_lt12, hi₁_mem.1, hi₂_mem.1, hi₁_act, hi₂_act, Or.inl rfl⟩
          · right; left
            exact ⟨isHi, i₀, i₂, hi_lt02, hi₀_mem.1, hi₂_mem.1, hi₀_act, hi₂_act, Or.inl rfl⟩
          · left
            refine ⟨q₂ isHi, by rw [hEmit]; cases isHi <;> simp, ?_, ?_⟩
            · rw [hFin₂ isHi, hFin₁ isHi]; exact (hF12_ne isHi).symm
            · rw [hFin₂ isHi]; dsimp only [F₂]
              exact hSub3Of4 (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))
          · cases isHi
            · exfalso
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv_f
              rcases hv_f with rfl | rfl | rfl
              · have := hBicModAct hi₀_act (ℓ_lo_of false)
                rw [this] at hv_mod; revert hv_mod; decide
              · have := hBicModAct hi₁_act (ℓ_lo_of false)
                rw [this] at hv_mod; revert hv_mod; decide
              · have := hBicModAct hi₂_act (ℓ_lo_of false)
                rw [this] at hv_mod; revert hv_mod; decide
            · left
              refine ⟨q₃ false, by rw [hEmit]; simp, ?_, ?_⟩
              · rw [hFin₃ false, hFin₁ true]
                intro hEq; exact hNotInTrueF (F₁ true) (by simp) (hEq ▸ by dsimp only [F₃]; simp)
              · rw [hFin₃ false]; dsimp only [F₃, d_of, u_of]; rw [hLoTrue, hHiFalse]
                exact hSub3Of4 (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))
        · rw [hFin₂ isHi] at hSub
          dsimp only [F₂] at hSub
          have hFaces := hThreeOfFour
            (hNePi hi01 _ _) (hNePi hi02 _ _) (hNePi hi01 _ _)
            (hNePi hi12 _ _) (hNeSlot hi₁_act (hℓ_ne isHi)) (hNePi hi12.symm _ _)
            f hf3 hSub
          rcases hFaces with rfl | rfl | rfl | rfl
          · right; left
            exact ⟨isHi, i₁, i₂, hi_lt12, hi₁_mem.1, hi₂_mem.1, hi₁_act, hi₂_act, Or.inr rfl⟩
          · left
            refine ⟨q₃ isHi, by rw [hEmit]; cases isHi <;> simp, ?_, ?_⟩
            · rw [hFin₃ isHi, hFin₂ isHi]; exact (hF23_ne isHi).symm
            · rw [hFin₃ isHi]; dsimp only [F₃]
              exact hSub3Of4 (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl))
          · right; left
            exact ⟨isHi, i₀, i₁, hi_lt01, hi₀_mem.1, hi₁_mem.1, hi₀_act, hi₁_act, Or.inl rfl⟩
          · left
            refine ⟨q₁ isHi, by rw [hEmit]; cases isHi <;> simp, ?_, ?_⟩
            · rw [hFin₁ isHi, hFin₂ isHi]; exact hF12_ne isHi
            · rw [hFin₁ isHi]; dsimp only [F₁]
              exact hSub3Of4 (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl)))
        · rw [hFin₃ isHi] at hSub
          dsimp only [F₃] at hSub
          have hFaces := hThreeOfFour
            (hNePi hi01 _ _) (hNePi hi02 _ _) (hNeSlot hi₀_act (hℓ_ne isHi))
            (hNePi hi12 _ _) (hNePi hi01.symm _ _) (hNePi hi02.symm _ _)
            f hf3 hSub
          rcases hFaces with rfl | rfl | rfl | rfl
          · cases isHi
            · left
              refine ⟨q₁ true, by rw [hEmit]; simp, ?_, ?_⟩
              · rw [hFin₁ true, hFin₃ false]
                intro hEq; exact hNotInTrueF (F₁ true) (by simp) (hEq.symm ▸ by dsimp only [F₃]; simp)
              · rw [hFin₁ true]; dsimp only [F₁, d_of, u_of]; rw [hHiFalse, hLoTrue]
                exact hSub3Of4 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl)
            · exfalso
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv_f
              rcases hv_f with rfl | rfl | rfl
              · have := hBicModAct hi₁_act (ℓ_hi_of true)
                rw [this] at hv_mod; revert hv_mod; decide
              · have := hBicModAct hi₂_act (ℓ_hi_of true)
                rw [this] at hv_mod; revert hv_mod; decide
              · have := hBicModAct hi₀_act (ℓ_hi_of true)
                rw [this] at hv_mod; revert hv_mod; decide
          · right; left
            exact ⟨isHi, i₀, i₂, hi_lt02, hi₀_mem.1, hi₂_mem.1, hi₀_act, hi₂_act, Or.inr rfl⟩
          · right; left
            exact ⟨isHi, i₀, i₁, hi_lt01, hi₀_mem.1, hi₁_mem.1, hi₀_act, hi₁_act, Or.inr rfl⟩
          · left
            refine ⟨q₂ isHi, by rw [hEmit]; cases isHi <;> simp, ?_, ?_⟩
            · rw [hFin₂ isHi, hFin₃ isHi]; exact hF23_ne isHi
            · rw [hFin₂ isHi]; dsimp only [F₂]
              exact hSub3Of4 (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl)))
    · rw [hActEq] at hLenSum; simp at hLenSum; omega

  
  
  
  have hTetsFlat : tets = all_tris.flatMap (fun t => bicollarCombTets V_2d M_act [t]) := by
    rw [← hTets_def]
    exact hFlatSingle all_tris _

  have hMemTri : ∀ q ∈ tets, ∃ r : Fin all_tris.length,
      q ∈ bicollarCombTets V_2d M_act [all_tris[r.val]'r.isLt] := by
    intro q hq
    rw [hTetsFlat, List.mem_flatMap] at hq
    rcases hq with ⟨t, ht, hqt⟩
    rcases List.mem_iff_getElem.mp ht with ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, hqt⟩

  have hLiftMem : ∀ {t : Fin V_2d.length × Fin V_2d.length × Fin V_2d.length}, t ∈ all_tris →
      ∀ {q}, q ∈ bicollarCombTets V_2d M_act [t] → q ∈ tets := by
    intro t ht q hqt
    rw [hTetsFlat, List.mem_flatMap]
    exact ⟨t, ht, hqt⟩

  have hTetsNe : tets ≠ [] := by
    obtain ⟨t₀, ht₀⟩ := List.exists_mem_of_ne_nil all_tris hAllNe
    have hTriNe := (hSingleTri t₀ (hCard3 t₀ ht₀) (hAllAct t₀ ht₀)).1
    obtain ⟨q₀, hq₀⟩ := List.exists_mem_of_ne_nil _ hTriNe
    intro hNil
    have := hLiftMem ht₀ hq₀
    rw [hNil] at this
    exact List.not_mem_nil this

  have hMapNodup : (tets.map tetFinset).Nodup := by
    rw [hTetsFlat, List.map_flatMap, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro t ht
      exact (hSingleTri t (hCard3 t ht) (hAllAct t ht)).2.1
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      dsimp only [Function.onFun]
      rw [List.disjoint_left]
      intro A hAi hAj
      rcases List.mem_map.mp hAi with ⟨q₁, hq₁, rfl⟩
      rcases List.mem_map.mp hAj with ⟨q₂, hq₂, hFinEq⟩
      let r₁ : Fin all_tris.length := ⟨i, hi⟩
      let r₂ : Fin all_tris.length := ⟨j, hj⟩
      have hne : r₁ ≠ r₂ := fun h => (ne_of_lt hij) (congrArg Fin.val h)
      have hImg₁ := (hSingleTri (all_tris[i]'hi)
        (hCard3 _ (List.getElem_mem hi)) (hAllAct _ (List.getElem_mem hi))).2.2.1 q₁ hq₁
      have hImg₂ := (hSingleTri (all_tris[j]'hj)
        (hCard3 _ (List.getElem_mem hj)) (hAllAct _ (List.getElem_mem hj))).2.2.1 q₂ hq₂
      have hSetEq : ({(all_tris[i]'hi).1, (all_tris[i]'hi).2.1, (all_tris[i]'hi).2.2} :
            Finset (Fin V_2d.length)) =
          {(all_tris[j]'hj).1, (all_tris[j]'hj).2.1, (all_tris[j]'hj).2.2} := by
        rw [← hImg₁, ← hFinEq, hImg₂]
      exact hSetNe r₁ r₂ hne hSetEq

  have hMidCap : ∀ t ∈ all_tris, ∃ q ∈ tets,
      ({bicIdx M_act t.1 ⟨1, by decide⟩,
        bicIdx M_act t.2.1 ⟨1, by decide⟩,
        bicIdx M_act t.2.2 ⟨1, by decide⟩} : Finset (Fin (3 * V_2d.length))) ⊆ tetFinset q := by
    intro t ht
    obtain ⟨q, hq, hSub⟩ := (hSingleTri t (hCard3 t ht) (hAllAct t ht)).2.2.2.1
    exact ⟨q, hLiftMem ht hq, hSub⟩

  have hWallFaces : ∀ (isHi : Bool) (a b : Fin V_2d.length), a ≠ b →
      (∃ s ∈ all_tris,
        (a = s.1 ∨ a = s.2.1 ∨ a = s.2.2) ∧
        (b = s.1 ∨ b = s.2.1 ∨ b = s.2.2)) →
      let ℓ_lo : Fin 3 := if isHi then ⟨1, by decide⟩ else ⟨0, by decide⟩
      let ℓ_hi : Fin 3 := if isHi then ⟨2, by decide⟩ else ⟨1, by decide⟩
      (a ∈ M_act → b ∈ M_act →
        let i₀ := if a.val < b.val then a else b
        let i₁ := if a.val < b.val then b else a
        (∃ q₁ ∈ tets,
          ({bicIdx M_act i₀ ℓ_lo, bicIdx M_act i₁ ℓ_lo, bicIdx M_act i₁ ℓ_hi} :
            Finset (Fin (3 * V_2d.length))) ⊆ tetFinset q₁) ∧
        (∃ q₂ ∈ tets,
          ({bicIdx M_act i₀ ℓ_lo, bicIdx M_act i₁ ℓ_hi, bicIdx M_act i₀ ℓ_hi} :
            Finset (Fin (3 * V_2d.length))) ⊆ tetFinset q₂)) ∧
      (a ∉ M_act → b ∈ M_act →
        ∃ q ∈ tets,
          ({bicIdx M_act a ⟨1, by decide⟩, bicIdx M_act b ℓ_lo, bicIdx M_act b ℓ_hi} :
            Finset (Fin (3 * V_2d.length))) ⊆ tetFinset q) := by
    intro isHi a b hab ⟨s, hs, hsa, hsb⟩
    have haS : a ∈ ({s.1, s.2.1, s.2.2} : Finset (Fin V_2d.length)) := by simp [hsa]
    have hbS : b ∈ ({s.1, s.2.1, s.2.2} : Finset (Fin V_2d.length)) := by simp [hsb]
    have hWF := (hSingleTri s (hCard3 s hs) (hAllAct s hs)).2.2.2.2.1 isHi a b hab haS hbS
    refine ⟨?_, ?_⟩
    · intro ha hb
      obtain ⟨⟨q₁, hq₁, hSub₁⟩, ⟨q₂, hq₂, hSub₂⟩⟩ := hWF.1 ha hb
      exact ⟨⟨q₁, hLiftMem hs hq₁, hSub₁⟩, ⟨q₂, hLiftMem hs hq₂, hSub₂⟩⟩
    · intro ha hb
      obtain ⟨q, hq, hSub⟩ := hWF.2 ha hb
      exact ⟨q, hLiftMem hs hq, hSub⟩

  have hBdrySlot : ∀ f : Finset (Fin (3 * V_2d.length)), f.card = 3 →
      (∃! q : Fin (3 * V_2d.length) × Fin (3 * V_2d.length) ×
        Fin (3 * V_2d.length) × Fin (3 * V_2d.length),
        q ∈ tets ∧ f ⊆ tetFinset q) →
      ∀ v ∈ f, π v ∉ M_act ∨ v.val % 3 = 0 ∨ v.val % 3 = 2 := by
    intro f hf3 ⟨q₀, ⟨hq₀_mem, hf_sub₀⟩, hOnly⟩ v hv_f
    by_cases hOut : π v ∉ M_act ∨ v.val % 3 = 0 ∨ v.val % 3 = 2
    · exact hOut
    · exfalso
      have hv_act : π v ∈ M_act := by_contra (fun h => hOut (Or.inl h))
      have hv_ne0 : v.val % 3 ≠ 0 := fun h => hOut (Or.inr (Or.inl h))
      have hv_ne2 : v.val % 3 ≠ 2 := fun h => hOut (Or.inr (Or.inr h))
      have hv_mod1 : v.val % 3 = 1 := by omega
      obtain ⟨r₀, hq₀_r⟩ := hMemTri q₀ hq₀_mem
      let t₀ := all_tris[r₀.val]'r₀.isLt
      have ht₀ : t₀ ∈ all_tris := List.getElem_mem r₀.isLt
      have hST₀ := hSingleTri t₀ (hCard3 t₀ ht₀) (hAllAct t₀ ht₀)
      have hImg₀ : (tetFinset q₀).image π = {t₀.1, t₀.2.1, t₀.2.2} :=
        hST₀.2.2.1 q₀ hq₀_r
      have hCases := hST₀.2.2.2.2.2 q₀ hq₀_r f hf3 hf_sub₀ ⟨v, hv_f, hv_act, hv_mod1⟩
      rcases hCases with ⟨q', hq'_r, hFinNe, hf_sub'⟩ |
        ⟨isHi, a, b, hab_lt, haS, hbS, haAct, hbAct, hf_wall⟩ |
        ⟨isHi, p, b, hpS, hbS, hpInact, hbAct, hf_wall⟩
      · have hEqQ : q' = q₀ := hOnly q' ⟨hLiftMem ht₀ hq'_r, hf_sub'⟩
        exact hFinNe (congrArg tetFinset hEqQ)
      · have hab_ne : a ≠ b := fun h => (ne_of_lt hab_lt) (congrArg Fin.val h)
        have ha_tup : a = t₀.1 ∨ a = t₀.2.1 ∨ a = t₀.2.2 := by simpa using haS
        have hb_tup : b = t₀.1 ∨ b = t₀.2.1 ∨ b = t₀.2.2 := by simpa using hbS
        have hOtherTri : ∃ t' ∈ all_tris, t' ≠ t₀ ∧
            (a = t'.1 ∨ a = t'.2.1 ∨ a = t'.2.2) ∧
            (b = t'.1 ∨ b = t'.2.1 ∨ b = t'.2.2) := by
          by_contra hNo
          have hUniqT : ∃! t' : Fin V_2d.length × Fin V_2d.length × Fin V_2d.length,
              t' ∈ all_tris ∧
              (a = t'.1 ∨ a = t'.2.1 ∨ a = t'.2.2) ∧
              (b = t'.1 ∨ b = t'.2.1 ∨ b = t'.2.2) :=
            ⟨t₀, ⟨ht₀, ha_tup, hb_tup⟩, fun t' ⟨ht', ha', hb'⟩ =>
              by_contra (fun hne => hNo ⟨t', ht', hne, ha', hb'⟩)⟩
          exact (hBdryPinch (a, b) hab_ne hUniqT).1 haAct
        obtain ⟨t', ht', ht'_ne, ha', hb'⟩ := hOtherTri
        rcases List.mem_iff_getElem.mp ht' with ⟨j, hj, hGetJ⟩
        let r' : Fin all_tris.length := ⟨j, hj⟩
        have hr_ne : r' ≠ r₀ := fun h => ht'_ne (by rw [← hGetJ]; congr 1; exact congrArg Fin.val h)
        have hST' := hSingleTri t' (hCard3 t' ht') (hAllAct t' ht')
        have haS' : a ∈ ({t'.1, t'.2.1, t'.2.2} : Finset (Fin V_2d.length)) := by simp [ha']
        have hbS' : b ∈ ({t'.1, t'.2.1, t'.2.2} : Finset (Fin V_2d.length)) := by simp [hb']
        have hWF' := (hST'.2.2.2.2.1 isHi a b hab_ne haS' hbS').1 haAct hbAct
        simp only [hab_lt, ↓reduceIte] at hWF'
        rcases hf_wall with rfl | rfl
        · obtain ⟨q', hq'_t', hSub'⟩ := hWF'.1
          have hEqQ : q' = q₀ := hOnly q' ⟨hLiftMem ht' hq'_t', hSub'⟩
          have hImg' := hST'.2.2.1 q' hq'_t'
          rw [hEqQ, hImg₀, ← hGetJ] at hImg'
          exact hSetNe r' r₀ hr_ne hImg'.symm
        · obtain ⟨q', hq'_t', hSub'⟩ := hWF'.2
          have hEqQ : q' = q₀ := hOnly q' ⟨hLiftMem ht' hq'_t', hSub'⟩
          have hImg' := hST'.2.2.1 q' hq'_t'
          rw [hEqQ, hImg₀, ← hGetJ] at hImg'
          exact hSetNe r' r₀ hr_ne hImg'.symm
      · have hpb_ne : p ≠ b := fun h => hpInact (h ▸ hbAct)
        have hp_tup : p = t₀.1 ∨ p = t₀.2.1 ∨ p = t₀.2.2 := by simpa using hpS
        have hb_tup : b = t₀.1 ∨ b = t₀.2.1 ∨ b = t₀.2.2 := by simpa using hbS
        have hOtherTri : ∃ t' ∈ all_tris, t' ≠ t₀ ∧
            (p = t'.1 ∨ p = t'.2.1 ∨ p = t'.2.2) ∧
            (b = t'.1 ∨ b = t'.2.1 ∨ b = t'.2.2) := by
          by_contra hNo
          have hUniqT : ∃! t' : Fin V_2d.length × Fin V_2d.length × Fin V_2d.length,
              t' ∈ all_tris ∧
              (p = t'.1 ∨ p = t'.2.1 ∨ p = t'.2.2) ∧
              (b = t'.1 ∨ b = t'.2.1 ∨ b = t'.2.2) :=
            ⟨t₀, ⟨ht₀, hp_tup, hb_tup⟩, fun t' ⟨ht', hp', hb'⟩ =>
              by_contra (fun hne => hNo ⟨t', ht', hne, hp', hb'⟩)⟩
          exact (hBdryPinch (p, b) hpb_ne hUniqT).2 hbAct
        obtain ⟨t', ht', ht'_ne, hp', hb'⟩ := hOtherTri
        rcases List.mem_iff_getElem.mp ht' with ⟨j, hj, hGetJ⟩
        let r' : Fin all_tris.length := ⟨j, hj⟩
        have hr_ne : r' ≠ r₀ := fun h => ht'_ne (by rw [← hGetJ]; congr 1; exact congrArg Fin.val h)
        have hST' := hSingleTri t' (hCard3 t' ht') (hAllAct t' ht')
        have hpS' : p ∈ ({t'.1, t'.2.1, t'.2.2} : Finset (Fin V_2d.length)) := by simp [hp']
        have hbS' : b ∈ ({t'.1, t'.2.1, t'.2.2} : Finset (Fin V_2d.length)) := by simp [hb']
        obtain ⟨q', hq'_t', hSub'⟩ := (hST'.2.2.2.2.1 isHi p b hpb_ne hpS' hbS').2 hpInact hbAct
        subst hf_wall
        have hEqQ : q' = q₀ := hOnly q' ⟨hLiftMem ht' hq'_t', hSub'⟩
        have hImg' := hST'.2.2.1 q' hq'_t'
        rw [hEqQ, hImg₀, ← hGetJ] at hImg'
        exact hSetNe r' r₀ hr_ne hImg'.symm

  exact ⟨hTetsNe, hMapNodup, hMemTri, hPair2D, hBdrySlot, hMidCap, hWallFaces⟩


theorem bicollar_single_tri_det_prism_and_intra_sep : ∀ (c_min : ℝ) (V_2d : List (ℝ × ℝ))
      (M_act : Finset (Fin V_2d.length))
      (slopes : Fin V_2d.length → ℝ × ℝ)
      (t : Fin V_2d.length × Fin V_2d.length × Fin V_2d.length),
      0 < det2D ((eval2DTri V_2d t).2.1 - (eval2DTri V_2d t).1)
                ((eval2DTri V_2d t).2.2 - (eval2DTri V_2d t).1) →
      (t.1 ∈ M_act ∨ t.2.1 ∈ M_act ∨ t.2.2 ∈ M_act) →
      ∃ δ_t : ℝ, 0 < δ_t ∧ ∀ δ ∈ Set.Ioo (0 : ℝ) δ_t,
        ∀ z_mid : Fin V_2d.length → ℝ,
          (∀ i ∈ M_act, z_mid i ∈ Set.Ioo (c_min - δ) (c_min + δ)) →
          (∀ i ∉ M_act, z_mid i = c_min) →
          let pos := bicEval c_min V_2d M_act slopes δ z_mid
          let tri_tets := bicollarCombTets V_2d M_act [t]
          (∀ q ∈ tri_tets, 0 < tetDet (evalCombTet pos q)) ∧
          (∀ q ∈ tri_tets,
            convexHull ℝ (pos '' ↑(tetFinset q)) ⊆ prismHullAt c_min V_2d M_act slopes δ t) ∧
          (∀ q₁ ∈ tri_tets, ∀ q₂ ∈ tri_tets,
            tetFinset q₁ ≠ tetFinset q₂ → HasRelaxedTetSep pos q₁ q₂) :=
by
  intro c_min V_2d M_act slopes t hDet2D hAct
  let n : ℕ := V_2d.length
  let p₀ : ℝ × ℝ := V_2d[t.1.val]'t.1.isLt
  let p₁ : ℝ × ℝ := V_2d[t.2.1.val]'t.2.1.isLt
  let p₂ : ℝ × ℝ := V_2d[t.2.2.val]'t.2.2.isLt
  let D_t : ℝ := det2D (p₁ - p₀) (p₂ - p₀)
  have hDt_pos : 0 < D_t := hDet2D
  let S_t : Finset (Fin n) := {t.1, t.2.1, t.2.2}

  have ht12 : t.1 ≠ t.2.1 := by
    intro h
    have hp : p₁ = p₀ := by dsimp only [p₀, p₁]; rw [h]
    have h0 : D_t = 0 := by simp only [D_t, det2D, hp, Prod.fst_sub, Prod.snd_sub]; ring
    linarith
  have ht13 : t.1 ≠ t.2.2 := by
    intro h
    have hp : p₂ = p₀ := by dsimp only [p₀, p₂]; rw [h]
    have h0 : D_t = 0 := by simp only [D_t, det2D, hp, Prod.fst_sub, Prod.snd_sub]; ring
    linarith
  have ht23 : t.2.1 ≠ t.2.2 := by
    intro h
    have hp : p₁ = p₂ := by dsimp only [p₁, p₂]; rw [h]
    have h0 : D_t = 0 := by simp only [D_t, det2D, hp, Prod.fst_sub, Prod.snd_sub]; ring
    linarith
  have hCardSt : S_t.card = 3 := by
    dsimp only [S_t]
    rw [Finset.card_insert_of_notMem (by simp [ht12, ht13]),
        Finset.card_insert_of_notMem (by simp [ht23]),
        Finset.card_singleton]
  have hPermDet : ∀ a b c : Fin n,
      a ≠ b → a ≠ c → b ≠ c →
      ({a, b, c} : Finset (Fin n)) = S_t →
      |det2D (V_2d[b.val]'b.isLt - V_2d[a.val]'a.isLt)
             (V_2d[c.val]'c.isLt - V_2d[a.val]'a.isLt)| = D_t := by
    intro a b c hab hac hbc hEq
    have ha : a ∈ S_t := by rw [← hEq]; simp
    have hb : b ∈ S_t := by rw [← hEq]; simp
    have hc : c ∈ S_t := by rw [← hEq]; simp
    simp only [S_t, Finset.mem_insert, Finset.mem_singleton] at ha hb hc
    have hProd0 :
        (det2D (V_2d[b.val]'b.isLt - V_2d[a.val]'a.isLt)
               (V_2d[c.val]'c.isLt - V_2d[a.val]'a.isLt) - D_t) *
        (det2D (V_2d[b.val]'b.isLt - V_2d[a.val]'a.isLt)
               (V_2d[c.val]'c.isLt - V_2d[a.val]'a.isLt) + D_t) = 0 := by
      rcases ha with rfl | rfl | rfl <;>
        rcases hb with rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl
      all_goals first
        | exact absurd rfl hab
        | exact absurd rfl hac
        | exact absurd rfl hbc
        | (dsimp only [D_t, p₀, p₁, p₂, det2D];
           simp only [Prod.fst_sub, Prod.snd_sub];
           ring)
    rcases mul_eq_zero.mp hProd0 with hSub | hAdd
    · have hPos : det2D (V_2d[b.val]'b.isLt - V_2d[a.val]'a.isLt)
          (V_2d[c.val]'c.isLt - V_2d[a.val]'a.isLt) = D_t := by linarith
      rw [hPos, abs_of_pos hDt_pos]
    · have hNeg : det2D (V_2d[b.val]'b.isLt - V_2d[a.val]'a.isLt)
          (V_2d[c.val]'c.isLt - V_2d[a.val]'a.isLt) = -D_t := by linarith
      rw [hNeg, abs_neg, abs_of_pos hDt_pos]

  let inT : Fin n → Bool := fun i => decide (i = t.1 ∨ i = t.2.1 ∨ i = t.2.2)
  let act : List (Fin n) := (List.finRange n).filter (fun i => inT i && decide (i ∈ M_act))
  let pinch : List (Fin n) := (List.finRange n).filter (fun i => inT i && decide (i ∉ M_act))
  let orientSwap : ℝ →
      (Fin (3 * n) × Fin (3 * n) × Fin (3 * n) × Fin (3 * n)) →
      (Fin (3 * n) × Fin (3 * n) × Fin (3 * n) × Fin (3 * n)) :=
    fun D₂ q =>
      if @decide (0 < D₂) (Classical.propDecidable _) then q else (q.1, q.2.1, q.2.2.2, q.2.2.1)
  let layer : Bool → List (Fin (3 * n) × Fin (3 * n) × Fin (3 * n) × Fin (3 * n)) :=
    fun isHi =>
      let ℓ_lo : Fin 3 := if isHi then ⟨1, by decide⟩ else ⟨0, by decide⟩
      let ℓ_hi : Fin 3 := if isHi then ⟨2, by decide⟩ else ⟨1, by decide⟩
      let d := fun i => bicIdx M_act i ℓ_lo
      let u := fun i => bicIdx M_act i ℓ_hi
      let P := fun p => bicIdx M_act p ⟨1, by decide⟩
      match act, pinch with
      | [i₀, i₁, i₂], [] =>
          let D₂ := det2D (V_2d[i₁.val]'i₁.isLt - V_2d[i₀.val]'i₀.isLt)
                          (V_2d[i₂.val]'i₂.isLt - V_2d[i₀.val]'i₀.isLt)
          [(d i₀, d i₁, d i₂, u i₂),
           (d i₀, d i₁, u i₂, u i₁),
           (d i₀, u i₁, u i₂, u i₀)].map (orientSwap D₂)
      | [i₀, i₁], [p₀] =>
          let D₂ := det2D (V_2d[i₀.val]'i₀.isLt - V_2d[p₀.val]'p₀.isLt)
                          (V_2d[i₁.val]'i₁.isLt - V_2d[p₀.val]'p₀.isLt)
          [(P p₀, d i₀, d i₁, u i₁),
           (P p₀, d i₀, u i₁, u i₀)].map (orientSwap D₂)
      | [i₀], [p₀, p₁] =>
          let D₂ := det2D (V_2d[p₁.val]'p₁.isLt - V_2d[p₀.val]'p₀.isLt)
                          (V_2d[i₀.val]'i₀.isLt - V_2d[p₀.val]'p₀.isLt)
          [orientSwap D₂ (P p₀, P p₁, d i₀, u i₀)]
      | _, _ => []
  have hTriTetsEq : bicollarCombTets V_2d M_act [t] = layer false ++ layer true := by
    simp only [bicollarCombTets, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl
  have hNodupAct : act.Nodup := (List.nodup_finRange n).filter _
  have hNodupPinch : pinch.Nodup := (List.nodup_finRange n).filter _
  have hMemAct : ∀ i : Fin n, i ∈ act ↔ i ∈ S_t ∧ i ∈ M_act := by
    intro i
    simp [act, inT, S_t, List.mem_finRange]
  have hMemPinch : ∀ i : Fin n, i ∈ pinch ↔ i ∈ S_t ∧ i ∉ M_act := by
    intro i
    simp [pinch, inT, S_t, List.mem_finRange]
  have hToFinsetUnion : act.toFinset ∪ pinch.toFinset = S_t := by
    ext i
    simp only [Finset.mem_union, List.mem_toFinset, hMemAct, hMemPinch]
    by_cases hm : i ∈ M_act <;> tauto
  have hToFinsetDisj : Disjoint act.toFinset pinch.toFinset := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    exact ((hMemPinch i).mp (List.mem_toFinset.mp hi2)).2
      ((hMemAct i).mp (List.mem_toFinset.mp hi1)).2
  have hLenSum : act.length + pinch.length = 3 := by
    have hCard : act.toFinset.card + pinch.toFinset.card = 3 := by
      rw [← Finset.card_union_of_disjoint hToFinsetDisj, hToFinsetUnion, hCardSt]
    rwa [List.toFinset_card_of_nodup hNodupAct, List.toFinset_card_of_nodup hNodupPinch] at hCard
  have hActPos : 1 ≤ act.length := by
    by_contra h0
    have hlen0 : act.length = 0 := by omega
    rw [List.length_eq_zero_iff] at hlen0
    rcases hAct with h1 | h2 | h3
    · have hm : t.1 ∈ act := (hMemAct t.1).mpr ⟨by simp [S_t], h1⟩
      rw [hlen0] at hm; cases hm
    · have hm : t.2.1 ∈ act := (hMemAct t.2.1).mpr ⟨by simp [S_t], h2⟩
      rw [hlen0] at hm; cases hm
    · have hm : t.2.2 ∈ act := (hMemAct t.2.2).mpr ⟨by simp [S_t], h3⟩
      rw [hlen0] at hm; cases hm
  have hBranches :
      (∃ i₀ i₁ i₂ : Fin n,
        act = [i₀, i₁, i₂] ∧ pinch = [] ∧
        i₀ ∈ M_act ∧ i₁ ∈ M_act ∧ i₂ ∈ M_act ∧
        i₀ ∈ S_t ∧ i₁ ∈ S_t ∧ i₂ ∈ S_t ∧
        i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₁ ≠ i₂ ∧
        |det2D (V_2d[i₁.val]'i₁.isLt - V_2d[i₀.val]'i₀.isLt)
               (V_2d[i₂.val]'i₂.isLt - V_2d[i₀.val]'i₀.isLt)| = D_t) ∨
      (∃ i₀ i₁ p_a : Fin n,
        act = [i₀, i₁] ∧ pinch = [p_a] ∧
        i₀ ∈ M_act ∧ i₁ ∈ M_act ∧ p_a ∉ M_act ∧
        i₀ ∈ S_t ∧ i₁ ∈ S_t ∧ p_a ∈ S_t ∧
        i₀ ≠ i₁ ∧ p_a ≠ i₀ ∧ p_a ≠ i₁ ∧
        |det2D (V_2d[i₀.val]'i₀.isLt - V_2d[p_a.val]'p_a.isLt)
               (V_2d[i₁.val]'i₁.isLt - V_2d[p_a.val]'p_a.isLt)| = D_t) ∨
      (∃ i₀ p_a p_b : Fin n,
        act = [i₀] ∧ pinch = [p_a, p_b] ∧
        i₀ ∈ M_act ∧ p_a ∉ M_act ∧ p_b ∉ M_act ∧
        i₀ ∈ S_t ∧ p_a ∈ S_t ∧ p_b ∈ S_t ∧
        p_a ≠ p_b ∧ i₀ ≠ p_a ∧ i₀ ≠ p_b ∧
        |det2D (V_2d[p_b.val]'p_b.isLt - V_2d[p_a.val]'p_a.isLt)
               (V_2d[i₀.val]'i₀.isLt - V_2d[p_a.val]'p_a.isLt)| = D_t) := by
    have hLenCases : (act.length = 3 ∧ pinch.length = 0) ∨
        (act.length = 2 ∧ pinch.length = 1) ∨
        (act.length = 1 ∧ pinch.length = 2) := by omega
    rcases hLenCases with ⟨ha3, hp0⟩ | ⟨ha2, hp1⟩ | ⟨ha1, hp2⟩
    · left
      obtain ⟨i₀, i₁, i₂, hA⟩ := List.length_eq_three.mp ha3
      have hP : pinch = [] := List.length_eq_zero_iff.mp hp0
      have hm0 := (hMemAct i₀).mp (by rw [hA]; simp)
      have hm1 := (hMemAct i₁).mp (by rw [hA]; simp)
      have hm2 := (hMemAct i₂).mp (by rw [hA]; simp)
      have hnd : ([i₀, i₁, i₂] : List (Fin n)).Nodup := hA ▸ hNodupAct
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      have hSet : ({i₀, i₁, i₂} : Finset (Fin n)) = S_t := by
        rw [← hToFinsetUnion, hA, hP]; ext x; simp
      exact ⟨i₀, i₁, i₂, hA, hP, hm0.2, hm1.2, hm2.2, hm0.1, hm1.1, hm2.1,
        hnd.1.1, hnd.1.2, hnd.2.1, hPermDet i₀ i₁ i₂ hnd.1.1 hnd.1.2 hnd.2.1 hSet⟩
    · right; left
      obtain ⟨i₀, i₁, hA⟩ := List.length_eq_two.mp ha2
      obtain ⟨p_a, hP⟩ := List.length_eq_one_iff.mp hp1
      have hm0 := (hMemAct i₀).mp (by rw [hA]; simp)
      have hm1 := (hMemAct i₁).mp (by rw [hA]; simp)
      have hmp := (hMemPinch p_a).mp (by rw [hP]; simp)
      have hnd : ([i₀, i₁] : List (Fin n)).Nodup := hA ▸ hNodupAct
      simp only [List.nodup_cons, List.mem_singleton] at hnd
      have hp0 : p_a ≠ i₀ := fun h => hmp.2 (h ▸ hm0.2)
      have hp1 : p_a ≠ i₁ := fun h => hmp.2 (h ▸ hm1.2)
      have hSet : ({p_a, i₀, i₁} : Finset (Fin n)) = S_t := by
        rw [← hToFinsetUnion, hA, hP]; ext x; simp [or_left_comm, or_comm]
      exact ⟨i₀, i₁, p_a, hA, hP, hm0.2, hm1.2, hmp.2, hm0.1, hm1.1, hmp.1,
        hnd.1, hp0, hp1, hPermDet p_a i₀ i₁ hp0 hp1 hnd.1 hSet⟩
    · right; right
      obtain ⟨i₀, hA⟩ := List.length_eq_one_iff.mp ha1
      obtain ⟨p_a, p_b, hP⟩ := List.length_eq_two.mp hp2
      have hm0 := (hMemAct i₀).mp (by rw [hA]; simp)
      have hmpa := (hMemPinch p_a).mp (by rw [hP]; simp)
      have hmpb := (hMemPinch p_b).mp (by rw [hP]; simp)
      have hnd : ([p_a, p_b] : List (Fin n)).Nodup := hP ▸ hNodupPinch
      simp only [List.nodup_cons, List.mem_singleton] at hnd
      have hi_pa : i₀ ≠ p_a := fun h => hmpa.2 (h ▸ hm0.2)
      have hi_pb : i₀ ≠ p_b := fun h => hmpb.2 (h ▸ hm0.2)
      have hSet : ({p_a, p_b, i₀} : Finset (Fin n)) = S_t := by
        rw [← hToFinsetUnion, hA, hP]; ext x; simp [or_left_comm, or_comm]
      exact ⟨i₀, p_a, p_b, hA, hP, hm0.2, hmpa.2, hmpb.2, hm0.1, hmpa.1, hmpb.1,
        hnd.1, hi_pa, hi_pb, hPermDet p_a p_b i₀ hnd.1 hi_pa.symm hi_pb.symm hSet⟩

  let R_max : ℝ :=
    1 + |p₁.1 - p₀.1| + |p₁.2 - p₀.2| +
        |p₂.1 - p₀.1| + |p₂.2 - p₀.2| +
        |p₂.1 - p₁.1| + |p₂.2 - p₁.2|
  let S_max : ℝ :=
    1 + |(slopes t.1).1| + |(slopes t.1).2| +
        |(slopes t.2.1).1| + |(slopes t.2.1).2| +
        |(slopes t.2.2).1| + |(slopes t.2.2).2|
  have hR_ge1 : 1 ≤ R_max := by
    dsimp only [R_max]
    linarith [abs_nonneg (p₁.1 - p₀.1), abs_nonneg (p₁.2 - p₀.2),
              abs_nonneg (p₂.1 - p₀.1), abs_nonneg (p₂.2 - p₀.2),
              abs_nonneg (p₂.1 - p₁.1), abs_nonneg (p₂.2 - p₁.2)]
  have hS_ge1 : 1 ≤ S_max := by
    dsimp only [S_max]
    linarith [abs_nonneg (slopes t.1).1, abs_nonneg (slopes t.1).2,
              abs_nonneg (slopes t.2.1).1, abs_nonneg (slopes t.2.1).2,
              abs_nonneg (slopes t.2.2).1, abs_nonneg (slopes t.2.2).2]
  have hDenomPos : 0 < 64 * R_max * S_max + 256 * S_max ^ 2 := by nlinarith
  let δ_t : ℝ := min 1 (D_t / (64 * R_max * S_max + 256 * S_max ^ 2))
  have hδt_pos : 0 < δ_t := lt_min one_pos (div_pos hDt_pos hDenomPos)

  have hEdgeBound : ∀ a ∈ S_t, ∀ b ∈ S_t,
      |(V_2d[b.val]'b.isLt - V_2d[a.val]'a.isLt).1| ≤ R_max ∧
      |(V_2d[b.val]'b.isLt - V_2d[a.val]'a.isLt).2| ≤ R_max := by
    intro a ha b hb
    simp only [S_t, Finset.mem_insert, Finset.mem_singleton] at ha hb
    have hnn : 0 ≤ |p₁.1 - p₀.1| ∧ 0 ≤ |p₁.2 - p₀.2| ∧
        0 ≤ |p₂.1 - p₀.1| ∧ 0 ≤ |p₂.2 - p₀.2| ∧
        0 ≤ |p₂.1 - p₁.1| ∧ 0 ≤ |p₂.2 - p₁.2| :=
      ⟨abs_nonneg _, abs_nonneg _, abs_nonneg _, abs_nonneg _, abs_nonneg _, abs_nonneg _⟩
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · simp only [sub_self, Prod.fst_zero, Prod.snd_zero, abs_zero]
      exact ⟨by linarith, by linarith⟩
    · change |p₁.1 - p₀.1| ≤ R_max ∧ |p₁.2 - p₀.2| ≤ R_max
      dsimp only [R_max]; exact ⟨by linarith, by linarith⟩
    · change |p₂.1 - p₀.1| ≤ R_max ∧ |p₂.2 - p₀.2| ≤ R_max
      dsimp only [R_max]; exact ⟨by linarith, by linarith⟩
    · change |p₀.1 - p₁.1| ≤ R_max ∧ |p₀.2 - p₁.2| ≤ R_max
      rw [abs_sub_comm p₀.1 p₁.1, abs_sub_comm p₀.2 p₁.2]
      dsimp only [R_max]; exact ⟨by linarith, by linarith⟩
    · simp only [sub_self, Prod.fst_zero, Prod.snd_zero, abs_zero]
      exact ⟨by linarith, by linarith⟩
    · change |p₂.1 - p₁.1| ≤ R_max ∧ |p₂.2 - p₁.2| ≤ R_max
      dsimp only [R_max]; exact ⟨by linarith, by linarith⟩
    · change |p₀.1 - p₂.1| ≤ R_max ∧ |p₀.2 - p₂.2| ≤ R_max
      rw [abs_sub_comm p₀.1 p₂.1, abs_sub_comm p₀.2 p₂.2]
      dsimp only [R_max]; exact ⟨by linarith, by linarith⟩
    · change |p₁.1 - p₂.1| ≤ R_max ∧ |p₁.2 - p₂.2| ≤ R_max
      rw [abs_sub_comm p₁.1 p₂.1, abs_sub_comm p₁.2 p₂.2]
      dsimp only [R_max]; exact ⟨by linarith, by linarith⟩
    · simp only [sub_self, Prod.fst_zero, Prod.snd_zero, abs_zero]
      exact ⟨by linarith, by linarith⟩

  have hSlopeBound : ∀ j ∈ S_t, |(slopes j).1| ≤ S_max ∧ |(slopes j).2| ≤ S_max := by
    intro j hj
    simp only [S_t, Finset.mem_insert, Finset.mem_singleton] at hj
    have hnn : 0 ≤ |(slopes t.1).1| ∧ 0 ≤ |(slopes t.1).2| ∧
        0 ≤ |(slopes t.2.1).1| ∧ 0 ≤ |(slopes t.2.1).2| ∧
        0 ≤ |(slopes t.2.2).1| ∧ 0 ≤ |(slopes t.2.2).2| :=
      ⟨abs_nonneg _, abs_nonneg _, abs_nonneg _, abs_nonneg _, abs_nonneg _, abs_nonneg _⟩
    rcases hj with rfl | rfl | rfl <;>
      (dsimp only [S_max]; exact ⟨by linarith, by linarith⟩)

  have hDet2DPerturb : ∀ (δ : ℝ), δ ∈ Set.Ioo (0 : ℝ) δ_t →
      ∀ w₁ w₂ η₁ η₂ : ℝ × ℝ,
        |w₁.1| ≤ R_max → |w₁.2| ≤ R_max → |w₂.1| ≤ R_max → |w₂.2| ≤ R_max →
        |η₁.1| ≤ 8 * δ * S_max → |η₁.2| ≤ 8 * δ * S_max →
        |η₂.1| ≤ 8 * δ * S_max → |η₂.2| ≤ 8 * δ * S_max →
        |det2D (w₁ + η₁) (w₂ + η₂) - det2D w₁ w₂| < D_t / 2 := by
    intro δ ⟨hδ_pos, hδ_lt⟩ w₁ w₂ η₁ η₂ hw11 hw12 hw21 hw22 hη11 hη12 hη21 hη22
    have hδ_le1 : δ ≤ 1 := le_of_lt (lt_of_lt_of_le hδ_lt (min_le_left _ _))
    have hδ_lt_frac : δ < D_t / (64 * R_max * S_max + 256 * S_max ^ 2) :=
      lt_of_lt_of_le hδ_lt (min_le_right _ _)
    have hδ_mul : δ * (64 * R_max * S_max + 256 * S_max ^ 2) < D_t :=
      (lt_div_iff₀ hDenomPos).mp hδ_lt_frac
    have hExpand : det2D (w₁ + η₁) (w₂ + η₂) - det2D w₁ w₂ =
        (w₁.1 * η₂.2 + η₁.1 * w₂.2 + η₁.1 * η₂.2) -
        (w₁.2 * η₂.1 + η₁.2 * w₂.1 + η₁.2 * η₂.1) := by
      dsimp only [det2D, Prod.fst_add, Prod.snd_add]; ring
    have hMulBound : ∀ {x y A B : ℝ}, 0 ≤ A → |x| ≤ A → |y| ≤ B → |x * y| ≤ A * B := by
      intro x y A B hA hx hy
      rw [abs_mul]
      exact mul_le_mul hx hy (abs_nonneg _) hA
    have h1 : |w₁.1 * η₂.2| ≤ R_max * (8 * δ * S_max) :=
      hMulBound (by linarith) hw11 hη22
    have h2 : |η₁.1 * w₂.2| ≤ (8 * δ * S_max) * R_max :=
      hMulBound (by nlinarith) hη11 hw22
    have h3 : |η₁.1 * η₂.2| ≤ (8 * δ * S_max) * (8 * δ * S_max) :=
      hMulBound (by nlinarith) hη11 hη22
    have h4 : |w₁.2 * η₂.1| ≤ R_max * (8 * δ * S_max) :=
      hMulBound (by linarith) hw12 hη21
    have h5 : |η₁.2 * w₂.1| ≤ (8 * δ * S_max) * R_max :=
      hMulBound (by nlinarith) hη12 hw21
    have h6 : |η₁.2 * η₂.1| ≤ (8 * δ * S_max) * (8 * δ * S_max) :=
      hMulBound (by nlinarith) hη12 hη21
    have hδ2 : δ ^ 2 ≤ δ := by nlinarith
    have hQuad : (8 * δ * S_max) * (8 * δ * S_max) ≤ 64 * δ * S_max ^ 2 := by
      have hS2 : 0 ≤ S_max ^ 2 := sq_nonneg S_max
      nlinarith
    have hTri : |det2D (w₁ + η₁) (w₂ + η₂) - det2D w₁ w₂| ≤
        |w₁.1 * η₂.2| + |η₁.1 * w₂.2| + |η₁.1 * η₂.2| +
        |w₁.2 * η₂.1| + |η₁.2 * w₂.1| + |η₁.2 * η₂.1| := by
      rw [hExpand]
      have t1 := abs_sub (w₁.1 * η₂.2 + η₁.1 * w₂.2 + η₁.1 * η₂.2)
                         (w₁.2 * η₂.1 + η₁.2 * w₂.1 + η₁.2 * η₂.1)
      have t2 := abs_add_le (w₁.1 * η₂.2 + η₁.1 * w₂.2) (η₁.1 * η₂.2)
      have t3 := abs_add_le (w₁.1 * η₂.2) (η₁.1 * w₂.2)
      have t4 := abs_add_le (w₁.2 * η₂.1 + η₁.2 * w₂.1) (η₁.2 * η₂.1)
      have t5 := abs_add_le (w₁.2 * η₂.1) (η₁.2 * w₂.1)
      linarith
    linarith

  have hRowShear : ∀ (u v : R3) (sx sy : ℝ),
      det3Vec u v (BraidClosure.mkR3 sx sy 1) =
        det2D (u 0 - u 2 * sx, u 1 - u 2 * sy) (v 0 - v 2 * sx, v 1 - v 2 * sy) := by
    intro u v sx sy
    unfold det3Vec det2D
    have h0 : (BraidClosure.mkR3 sx sy 1) 0 = sx := rfl
    have h1 : (BraidClosure.mkR3 sx sy 1) 1 = sy := rfl
    have h2 : (BraidClosure.mkR3 sx sy 1) 2 = 1 := rfl
    rw [h0, h1, h2]
    ring

  let L := liftPtAtZ c_min V_2d M_act slopes
  let zEff : Fin n → ℝ → ℝ := fun j z => if j ∈ M_act then z else c_min
  have hLiftCoord : ∀ (j : Fin n) (z : ℝ),
      (L j z) 0 = (V_2d[j.val]'j.isLt).1 + (zEff j z - c_min) * (slopes j).1 ∧
      (L j z) 1 = (V_2d[j.val]'j.isLt).2 + (zEff j z - c_min) * (slopes j).2 ∧
      (L j z) 2 = zEff j z := by
    intro j z
    dsimp only [L, liftPtAtZ, embedXYAtZ, zEff]
    by_cases hj : j ∈ M_act
    · simp only [hj, ↓reduceIte, BraidClosure.mkR3]
      exact ⟨rfl, rfl, rfl⟩
    · simp only [hj, ↓reduceIte, sub_self, zero_mul, add_zero, BraidClosure.mkR3]
      exact ⟨rfl, rfl, rfl⟩

  have hLiftDiffAct : ∀ (j : Fin n) (z₁ z₂ : ℝ),
      j ∈ M_act →
      L j z₂ - L j z₁ = (z₂ - z₁) • BraidClosure.mkR3 (slopes j).1 (slopes j).2 1 := by
    intro j z₁ z₂ hj
    have c1 := hLiftCoord j z₁
    have c2 := hLiftCoord j z₂
    have hz1 : zEff j z₁ = z₁ := by simp only [zEff, hj, ↓reduceIte]
    have hz2 : zEff j z₂ = z₂ := by simp only [zEff, hj, ↓reduceIte]
    rw [hz1] at c1
    rw [hz2] at c2
    ext m
    fin_cases m
    · change (L j z₂) 0 - (L j z₁) 0 =
        (z₂ - z₁) * (BraidClosure.mkR3 (slopes j).1 (slopes j).2 1) 0
      rw [c2.1, c1.1]; change _ = (z₂ - z₁) * (slopes j).1; ring
    · change (L j z₂) 1 - (L j z₁) 1 =
        (z₂ - z₁) * (BraidClosure.mkR3 (slopes j).1 (slopes j).2 1) 1
      rw [c2.2.1, c1.2.1]; change _ = (z₂ - z₁) * (slopes j).2; ring
    · change (L j z₂) 2 - (L j z₁) 2 =
        (z₂ - z₁) * (BraidClosure.mkR3 (slopes j).1 (slopes j).2 1) 2
      rw [c2.2.2, c1.2.2]; change _ = (z₂ - z₁) * 1; ring

  have hShear4Pillar : ∀ (δ : ℝ), δ ∈ Set.Ioo (0 : ℝ) δ_t →
      ∀ a ∈ S_t, ∀ b ∈ S_t, ∀ c ∈ S_t, ∀ k ∈ S_t,
      ∀ za zb zc : ℝ,
        |za - c_min| ≤ 2 * δ → |zb - c_min| ≤ 2 * δ → |zc - c_min| ≤ 2 * δ →
        |det3Vec (L b zb - L a za) (L c zc - L a za)
            (BraidClosure.mkR3 (slopes k).1 (slopes k).2 1) -
          det2D (V_2d[b.val]'b.isLt - V_2d[a.val]'a.isLt)
                (V_2d[c.val]'c.isLt - V_2d[a.val]'a.isLt)| < D_t / 2 := by
    intro δ hδ a ha b hb c hc k hk za zb zc hza hzb hzc
    have hδ_pos : 0 < δ := hδ.1
    have hza' : |zEff a za - c_min| ≤ 2 * δ := by
      dsimp only [zEff]
      split_ifs
      · exact hza
      · rw [sub_self, abs_zero]; linarith
    have hzb' : |zEff b zb - c_min| ≤ 2 * δ := by
      dsimp only [zEff]
      split_ifs
      · exact hzb
      · rw [sub_self, abs_zero]; linarith
    have hzc' : |zEff c zc - c_min| ≤ 2 * δ := by
      dsimp only [zEff]
      split_ifs
      · exact hzc
      · rw [sub_self, abs_zero]; linarith
    have hzba : |zEff b zb - zEff a za| ≤ 4 * δ := by
      calc |zEff b zb - zEff a za|
          = |(zEff b zb - c_min) - (zEff a za - c_min)| := by ring_nf
        _ ≤ |zEff b zb - c_min| + |zEff a za - c_min| := abs_sub _ _
        _ ≤ 4 * δ := by linarith
    have hzca : |zEff c zc - zEff a za| ≤ 4 * δ := by
      calc |zEff c zc - zEff a za|
          = |(zEff c zc - c_min) - (zEff a za - c_min)| := by ring_nf
        _ ≤ |zEff c zc - c_min| + |zEff a za - c_min| := abs_sub _ _
        _ ≤ 4 * δ := by linarith
    let w₁ : ℝ × ℝ := V_2d[b.val]'b.isLt - V_2d[a.val]'a.isLt
    let w₂ : ℝ × ℝ := V_2d[c.val]'c.isLt - V_2d[a.val]'a.isLt
    let η₁ : ℝ × ℝ :=
      ((zEff b zb - c_min) * (slopes b).1 - (zEff a za - c_min) * (slopes a).1 -
        (zEff b zb - zEff a za) * (slopes k).1,
       (zEff b zb - c_min) * (slopes b).2 - (zEff a za - c_min) * (slopes a).2 -
        (zEff b zb - zEff a za) * (slopes k).2)
    let η₂ : ℝ × ℝ :=
      ((zEff c zc - c_min) * (slopes c).1 - (zEff a za - c_min) * (slopes a).1 -
        (zEff c zc - zEff a za) * (slopes k).1,
       (zEff c zc - c_min) * (slopes c).2 - (zEff a za - c_min) * (slopes a).2 -
        (zEff c zc - zEff a za) * (slopes k).2)
    have hEqShear : det3Vec (L b zb - L a za) (L c zc - L a za)
        (BraidClosure.mkR3 (slopes k).1 (slopes k).2 1) = det2D (w₁ + η₁) (w₂ + η₂) := by
      rw [hRowShear]
      have ca := hLiftCoord a za
      have cb := hLiftCoord b zb
      have cc := hLiftCoord c zc
      congr 1 <;> ext <;>
        simp only [PiLp.sub_apply, ca.1, ca.2.1, ca.2.2, cb.1, cb.2.1, cb.2.2,
                   cc.1, cc.2.1, cc.2.2, w₁, w₂, η₁, η₂, Prod.fst_add, Prod.snd_add,
                   Prod.fst_sub, Prod.snd_sub] <;> ring
    have hEtaTerm : ∀ {d₁ d₂ d₃ s₁ s₂ s₃ : ℝ},
        |d₁| ≤ 2 * δ → |d₂| ≤ 2 * δ → |d₃| ≤ 4 * δ →
        |s₁| ≤ S_max → |s₂| ≤ S_max → |s₃| ≤ S_max →
        |d₁ * s₁ - d₂ * s₂ - d₃ * s₃| ≤ 8 * δ * S_max := by
      intro d₁ d₂ d₃ s₁ s₂ s₃ hd1 hd2 hd3 hs1 hs2 hs3
      have hm1 : |d₁ * s₁| ≤ (2 * δ) * S_max := by
        rw [abs_mul]; exact mul_le_mul hd1 hs1 (abs_nonneg _) (by linarith)
      have hm2 : |d₂ * s₂| ≤ (2 * δ) * S_max := by
        rw [abs_mul]; exact mul_le_mul hd2 hs2 (abs_nonneg _) (by linarith)
      have hm3 : |d₃ * s₃| ≤ (4 * δ) * S_max := by
        rw [abs_mul]; exact mul_le_mul hd3 hs3 (abs_nonneg _) (by linarith)
      have t1 := abs_sub (d₁ * s₁ - d₂ * s₂) (d₃ * s₃)
      have t2 := abs_sub (d₁ * s₁) (d₂ * s₂)
      linarith
    have hsa := hSlopeBound a ha
    have hsb := hSlopeBound b hb
    have hsc := hSlopeBound c hc
    have hsk := hSlopeBound k hk
    have hw1 := hEdgeBound a ha b hb
    have hw2 := hEdgeBound a ha c hc
    rw [hEqShear]
    exact hDet2DPerturb δ hδ w₁ w₂ η₁ η₂ hw1.1 hw1.2 hw2.1 hw2.2
      (hEtaTerm hzb' hza' hzba hsb.1 hsa.1 hsk.1)
      (hEtaTerm hzb' hza' hzba hsb.2 hsa.2 hsk.2)
      (hEtaTerm hzc' hza' hzca hsc.1 hsa.1 hsk.1)
      (hEtaTerm hzc' hza' hzca hsc.2 hsa.2 hsk.2)

  have hSepSymm : ∀ {N : ℕ} (pos : Fin N → R3)
      (q₁ q₂ : Fin N × Fin N × Fin N × Fin N),
      HasRelaxedTetSep pos q₁ q₂ → HasRelaxedTetSep pos q₂ q₁ := by
    rintro N pos q₁ q₂ ⟨U_p, U_n, φ, hSw, hRest⟩
    exact ⟨U_p, U_n, φ, hSw.symm, hRest⟩

  have hOrientFinset : ∀ (D₂ : ℝ)
      (q : Fin (3 * n) × Fin (3 * n) × Fin (3 * n) × Fin (3 * n)),
      tetFinset (orientSwap D₂ q) = tetFinset q := by
    intro D₂ q
    dsimp only [orientSwap, tetFinset]
    split_ifs
    · rfl
    · ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

  have hBicDiv : ∀ (j : Fin n) (ℓ : Fin 3), (bicIdx M_act j ℓ).val / 3 = j.val := by
    intro j ℓ
    have hℓ := ℓ.isLt
    by_cases hj : j ∈ M_act <;> simp only [bicIdx, hj, ↓reduceIte] <;> omega
  have hBicModAct : ∀ (j : Fin n) (ℓ : Fin 3),
      j ∈ M_act → (bicIdx M_act j ℓ).val % 3 = ℓ.val := by
    intro j ℓ hj
    have hℓ := ℓ.isLt
    simp only [bicIdx, hj, ↓reduceIte]
    omega
  have hBicModOne : ∀ (j : Fin n), (bicIdx M_act j ⟨1, by decide⟩).val % 3 = 1 := by
    intro j
    by_cases hj : j ∈ M_act <;> simp only [bicIdx, hj, ↓reduceIte] <;> omega
  have hBicNeJ : ∀ {j₁ j₂ : Fin n} (ℓ₁ ℓ₂ : Fin 3),
      j₁ ≠ j₂ → bicIdx M_act j₁ ℓ₁ ≠ bicIdx M_act j₂ ℓ₂ := by
    intro j₁ j₂ ℓ₁ ℓ₂ hne hEq
    apply hne; ext; rw [← hBicDiv j₁ ℓ₁, ← hBicDiv j₂ ℓ₂, hEq]
  have hBicNeL : ∀ {j : Fin n} {ℓ₁ ℓ₂ : Fin 3},
      j ∈ M_act → ℓ₁ ≠ ℓ₂ → bicIdx M_act j ℓ₁ ≠ bicIdx M_act j ℓ₂ := by
    intro j ℓ₁ ℓ₂ hj hne hEq
    apply hne; ext; rw [← hBicModAct j ℓ₁ hj, ← hBicModAct j ℓ₂ hj, hEq]

  have hDetAff : ∀ (u v q₀ x y : R3) (a b : ℝ),
      a + b = 1 →
      det3Vec u v ((a • x + b • y) - q₀) =
        a * det3Vec u v (x - q₀) + b * det3Vec u v (y - q₀) := by
    intro u v q₀ x y a b hab
    have ha : a = 1 - b := by linarith
    rw [ha]
    unfold det3Vec
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have hDetCol3 : ∀ (A B C M : R3) (c : ℝ),
      det3Vec (B - A) (C - A) ((C + c • M) - A) = c * det3Vec (B - A) (C - A) M := by
    intro A B C M c
    unfold det3Vec
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have hDetCol2 : ∀ (A B D M : R3) (c : ℝ),
      det3Vec (B - A) (D - A) ((B + c • M) - A) = c * det3Vec (B - A) (D - A) M := by
    intro A B D M c
    unfold det3Vec
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have hDetCol1 : ∀ (A B D M : R3) (c : ℝ),
      det3Vec (B - A) (D - A) ((A + c • M) - A) = c * det3Vec (B - A) (D - A) M := by
    intro A B D M c
    unfold det3Vec
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have hDetSwap23 : ∀ (u v w : R3), det3Vec u w v = -det3Vec u v w := by
    intro u v w; unfold det3Vec; ring

  have hDetSwap13 : ∀ (u v w : R3), det3Vec w v u = -det3Vec u v w := by
    intro u v w; unfold det3Vec; ring

  have hOrientPos : ∀ (pos : Fin (3 * n) → R3) (D₂ : ℝ)
      (q : Fin (3 * n) × Fin (3 * n) × Fin (3 * n) × Fin (3 * n)),
      let σ : ℝ := if 0 < D₂ then 1 else -1
      0 < σ * tetDet (evalCombTet pos q) →
      0 < tetDet (evalCombTet pos (orientSwap D₂ q)) := by
    intro pos D₂ q σ hPos
    dsimp only [orientSwap, σ] at hPos ⊢
    by_cases hD : 0 < D₂
    · have hDec : @decide (0 < D₂) (Classical.propDecidable _) = true := by
        cases Classical.propDecidable (0 < D₂) with
        | isTrue _ => rfl
        | isFalse hn => exact absurd hD hn
      rw [hDec]
      simp only [hD, ↓reduceIte, one_mul] at hPos ⊢
      exact hPos
    · have hDec : @decide (0 < D₂) (Classical.propDecidable _) = false := by
        cases Classical.propDecidable (0 < D₂) with
        | isTrue hp => exact absurd hp hD
        | isFalse _ => rfl
      rw [hDec]
      simp only [Bool.false_eq_true, ↓reduceIte]
      simp only [hD, ↓reduceIte] at hPos
      change 0 < det3Vec (pos q.2.1 - pos q.1) (pos q.2.2.2 - pos q.1) (pos q.2.2.1 - pos q.1)
      rw [hDetSwap23]
      change 0 < -tetDet (evalCombTet pos q)
      linarith

  have hLiftInPrism : ∀ (δ : ℝ), 0 < δ → ∀ j ∈ S_t, ∀ z : ℝ,
      c_min - 2 * δ ≤ z → z ≤ c_min + 2 * δ →
      L j z ∈ prismHullAt c_min V_2d M_act slopes δ t := by
    intro δ hδ j hj z hz_lo hz_hi
    have h4δ : (4 * δ : ℝ) ≠ 0 := by linarith
    let α : ℝ := ((c_min + 2 * δ) - z) / (4 * δ)
    let β : ℝ := (z - (c_min - 2 * δ)) / (4 * δ)
    have hα : 0 ≤ α := div_nonneg (by linarith) (by linarith)
    have hβ : 0 ≤ β := div_nonneg (by linarith) (by linarith)
    have hαβ : α + β = 1 := by dsimp only [α, β]; field_simp [h4δ]; ring
    have hComb : α • L j (c_min - 2 * δ) + β • L j (c_min + 2 * δ) = L j z := by
      have cLo := hLiftCoord j (c_min - 2 * δ)
      have cHi := hLiftCoord j (c_min + 2 * δ)
      have cZ := hLiftCoord j z
      have hzEff : α * zEff j (c_min - 2 * δ) + β * zEff j (c_min + 2 * δ) = zEff j z := by
        dsimp only [zEff]
        split_ifs
        · dsimp only [α, β]; field_simp [h4δ]; ring
        · linear_combination c_min * hαβ
      ext m
      fin_cases m
      · change α * (L j (c_min - 2 * δ)) 0 + β * (L j (c_min + 2 * δ)) 0 = (L j z) 0
        rw [cLo.1, cHi.1, cZ.1]
        linear_combination (slopes j).1 * hzEff +
          ((V_2d[j.val]'j.isLt).1 - c_min * (slopes j).1) * hαβ
      · change α * (L j (c_min - 2 * δ)) 1 + β * (L j (c_min + 2 * δ)) 1 = (L j z) 1
        rw [cLo.2.1, cHi.2.1, cZ.2.1]
        linear_combination (slopes j).2 * hzEff +
          ((V_2d[j.val]'j.isLt).2 - c_min * (slopes j).2) * hαβ
      · change α * (L j (c_min - 2 * δ)) 2 + β * (L j (c_min + 2 * δ)) 2 = (L j z) 2
        rw [cLo.2.2, cHi.2.2, cZ.2.2]
        exact hzEff
    have hSeg : L j z ∈ segment ℝ (L j (c_min - 2 * δ)) (L j (c_min + 2 * δ)) := by
      rw [segment_eq_image₂]
      exact ⟨(α, β), ⟨hα, hβ, hαβ⟩, hComb⟩
    have hEnds : L j (c_min - 2 * δ) ∈ prismHullAt c_min V_2d M_act slopes δ t ∧
        L j (c_min + 2 * δ) ∈ prismHullAt c_min V_2d M_act slopes δ t := by
      simp only [S_t, Finset.mem_insert, Finset.mem_singleton] at hj
      dsimp only [prismHullAt]
      rcases hj with rfl | rfl | rfl
      · exact ⟨subset_convexHull ℝ _ (by simp [L]), subset_convexHull ℝ _ (by simp [L])⟩
      · exact ⟨subset_convexHull ℝ _ (by simp [L]), subset_convexHull ℝ _ (by simp [L])⟩
      · exact ⟨subset_convexHull ℝ _ (by simp [L]), subset_convexHull ℝ _ (by simp [L])⟩
    exact (convex_convexHull ℝ _).segment_subset hEnds.1 hEnds.2 hSeg

  refine ⟨δ_t, hδt_pos, ?_⟩
  intro δ hδ z_mid hz_act hz_inact
  have hδ_pos : 0 < δ := hδ.1
  let pos := bicEval c_min V_2d M_act slopes δ z_mid

  have hL_inact : ∀ (j : Fin n) (z : ℝ), j ∉ M_act → L j z = L j c_min := by
    intro j z hj; dsimp only [L, liftPtAtZ]; simp only [hj, ↓reduceIte]
  have hPos0 : ∀ (j : Fin n), pos (bicIdx M_act j ⟨0, by decide⟩) = L j (c_min - 2 * δ) := by
    intro j
    have hfin : (⟨(bicIdx M_act j ⟨0, by decide⟩).val / 3, by omega⟩ : Fin n) = j :=
      Fin.ext (hBicDiv j ⟨0, by decide⟩)
    dsimp only [pos, bicEval]
    rw [hfin]
    by_cases hj : j ∈ M_act
    · rw [hBicModAct j ⟨0, by decide⟩ hj]; simp only [hj, ↓reduceIte]; rfl
    · simp only [hj, ↓reduceIte]; exact (hL_inact j (c_min - 2 * δ) hj).symm
  have hPos1 : ∀ (j : Fin n), pos (bicIdx M_act j ⟨1, by decide⟩) = L j (z_mid j) := by
    intro j
    have hfin : (⟨(bicIdx M_act j ⟨1, by decide⟩).val / 3, by omega⟩ : Fin n) = j :=
      Fin.ext (hBicDiv j ⟨1, by decide⟩)
    dsimp only [pos, bicEval]
    rw [hfin]
    by_cases hj : j ∈ M_act
    · rw [hBicModOne j]; simp [hj]; rfl
    · simp only [hj, ↓reduceIte, hz_inact j hj]; rfl
  have hPos2 : ∀ (j : Fin n), pos (bicIdx M_act j ⟨2, by decide⟩) = L j (c_min + 2 * δ) := by
    intro j
    have hfin : (⟨(bicIdx M_act j ⟨2, by decide⟩).val / 3, by omega⟩ : Fin n) = j :=
      Fin.ext (hBicDiv j ⟨2, by decide⟩)
    dsimp only [pos, bicEval]
    rw [hfin]
    by_cases hj : j ∈ M_act
    · have hm : (bicIdx M_act j ⟨2, by decide⟩).val % 3 = 2 := hBicModAct j ⟨2, by decide⟩ hj
      have hm0 : (bicIdx M_act j ⟨2, by decide⟩).val % 3 ≠ 0 := by omega
      have hm1 : (bicIdx M_act j ⟨2, by decide⟩).val % 3 ≠ 1 := by omega
      simp only [hj, hm0, hm1, ↓reduceIte]; rfl
    · simp only [hj, ↓reduceIte]; exact (hL_inact j (c_min + 2 * δ) hj).symm

  have hzMidBound : ∀ (j : Fin n), |z_mid j - c_min| ≤ 2 * δ := by
    intro j
    by_cases hj : j ∈ M_act
    · have h := hz_act j hj
      exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
    · rw [hz_inact j hj, sub_self, abs_zero]; linarith

  have hSignedShearPos : ∀ {a b c k : Fin n} {za zb zc dz D₂ : ℝ},
      a ∈ S_t → b ∈ S_t → c ∈ S_t → k ∈ S_t →
      |za - c_min| ≤ 2 * δ → |zb - c_min| ≤ 2 * δ → |zc - c_min| ≤ 2 * δ →
      D₂ = det2D (V_2d[b.val]'b.isLt - V_2d[a.val]'a.isLt)
                 (V_2d[c.val]'c.isLt - V_2d[a.val]'a.isLt) →
      |D₂| = D_t →
      δ < dz →
      let σ : ℝ := if 0 < D₂ then 1 else -1
      0 < σ * (dz * det3Vec (L b zb - L a za) (L c zc - L a za)
        (BraidClosure.mkR3 (slopes k).1 (slopes k).2 1)) := by
    intro a b c k za zb zc dz D₂ ha hb hc hk hza hzb hzc hD₂ hAbs hdz σ
    have hPert := abs_lt.mp (hShear4Pillar δ hδ a ha b hb c hc k hk za zb zc hza hzb hzc)
    rw [← hD₂] at hPert
    let S_val := det3Vec (L b zb - L a za) (L c zc - L a za)
      (BraidClosure.mkR3 (slopes k).1 (slopes k).2 1)
    have hdz_pos : 0 < dz := lt_trans hδ_pos hdz
    have hSigPos : 0 < σ * S_val := by
      dsimp only [σ]
      by_cases hDpos : 0 < D₂
      · simp only [hDpos, ↓reduceIte, one_mul]
        have hEq : D₂ = D_t := by rwa [abs_of_pos hDpos] at hAbs
        linarith [hPert.1]
      · simp only [hDpos, ↓reduceIte]
        have hDneg : D₂ < 0 := by
          rcases lt_trichotomy D₂ 0 with hlt | rfl | hgt
          · exact hlt
          · rw [abs_zero] at hAbs; linarith
          · exact absurd hgt hDpos
        have hEq : -D₂ = D_t := by rwa [abs_of_neg hDneg] at hAbs
        linarith [hPert.2]
    have hRewrite : σ * (dz * S_val) = dz * (σ * S_val) := by ring
    rw [hRewrite]
    exact mul_pos hdz_pos hSigPos

  have hSingleLayer : ∀ isHi : Bool,
      (∀ q ∈ layer isHi, 0 < tetDet (evalCombTet pos q)) ∧
      (∀ q₁ ∈ layer isHi, ∀ q₂ ∈ layer isHi,
        tetFinset q₁ ≠ tetFinset q₂ → HasRelaxedTetSep pos q₁ q₂) := by
    intro isHi
    let ℓ_lo : Fin 3 := if isHi then ⟨1, by decide⟩ else ⟨0, by decide⟩
    let ℓ_hi : Fin 3 := if isHi then ⟨2, by decide⟩ else ⟨1, by decide⟩
    have hℓ_ne : ℓ_lo ≠ ℓ_hi := by cases isHi <;> decide
    let d := fun i => bicIdx M_act i ℓ_lo
    let u := fun i => bicIdx M_act i ℓ_hi
    let P := fun p => bicIdx M_act p ⟨1, by decide⟩
    let z_lo : Fin n → ℝ := fun i => if isHi then z_mid i else c_min - 2 * δ
    let z_hi : Fin n → ℝ := fun i => if isHi then c_min + 2 * δ else z_mid i
    have hPosD : ∀ i : Fin n, pos (d i) = L i (z_lo i) := by
      intro i; dsimp only [d, ℓ_lo, z_lo]; cases isHi
      · exact hPos0 i
      · exact hPos1 i
    have hPosU : ∀ i : Fin n, pos (u i) = L i (z_hi i) := by
      intro i; dsimp only [u, ℓ_hi, z_hi]; cases isHi
      · exact hPos1 i
      · exact hPos2 i
    have hZloB : ∀ i : Fin n, |z_lo i - c_min| ≤ 2 * δ := by
      intro i; dsimp only [z_lo]; cases isHi
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show c_min - 2 * δ - c_min = -(2 * δ) by ring, abs_neg, abs_of_pos (by linarith)]
      · simp only [↓reduceIte]; exact hzMidBound i
    have hZhiB : ∀ i : Fin n, |z_hi i - c_min| ≤ 2 * δ := by
      intro i; dsimp only [z_hi]; cases isHi
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hzMidBound i
      · simp only [↓reduceIte]
        rw [show c_min + 2 * δ - c_min = 2 * δ by ring, abs_of_pos (by linarith)]
    have hDzGt : ∀ i ∈ M_act, δ < z_hi i - z_lo i := by
      intro i hi
      have hm := hz_act i hi
      dsimp only [z_lo, z_hi]; cases isHi <;> simp <;> linarith [hm.1, hm.2]
    have hPosUD : ∀ i ∈ M_act,
        pos (u i) - pos (d i) =
          (z_hi i - z_lo i) • BraidClosure.mkR3 (slopes i).1 (slopes i).2 1 := by
      intro i hi
      rw [hPosU i, hPosD i, hLiftDiffAct i (z_lo i) (z_hi i) hi]
    have hPosUEq : ∀ i ∈ M_act,
        pos (u i) =
          pos (d i) + (z_hi i - z_lo i) • BraidClosure.mkR3 (slopes i).1 (slopes i).2 1 := by
      intro i hi
      rw [← hPosUD i hi, add_sub_cancel]

    rcases hBranches with
      ⟨i₀, i₁, i₂, hA, hP, hm0, hm1, hm2, hs0, hs1, hs2, h01, h02, h12, hAbs⟩ |
      ⟨i₀, i₁, p_a, hA, hP, hm0, hm1, hmp, hs0, hs1, hsp, h01, hp0, hp1, hAbs⟩ |
      ⟨i₀, p_a, p_b, hA, hP, hm0, hmpa, hmpb, hs0, hspa, hspb, hpab, hi_pa, hi_pb, hAbs⟩
    · let D₂ := det2D (V_2d[i₁.val]'i₁.isLt - V_2d[i₀.val]'i₀.isLt)
                      (V_2d[i₂.val]'i₂.isLt - V_2d[i₀.val]'i₀.isLt)
      let σ : ℝ := if 0 < D₂ then 1 else -1
      let raw₀ := (d i₀, d i₁, d i₂, u i₂)
      let raw₁ := (d i₀, d i₁, u i₂, u i₁)
      let raw₂ := (d i₀, u i₁, u i₂, u i₀)
      let q₀ := orientSwap D₂ raw₀
      let q₁ := orientSwap D₂ raw₁
      let q₂ := orientSwap D₂ raw₂
      have hLay : layer isHi = [q₀, q₁, q₂] := by
        dsimp only [layer]; rw [hA, hP]; rfl
      have hRaw0 : 0 < σ * tetDet (evalCombTet pos raw₀) := by
        change 0 < σ * det3Vec (pos (d i₁) - pos (d i₀)) (pos (d i₂) - pos (d i₀))
          (pos (u i₂) - pos (d i₀))
        rw [hPosUEq i₂ hm2, hDetCol3, hPosD i₀, hPosD i₁, hPosD i₂]
        exact hSignedShearPos hs0 hs1 hs2 hs2 (hZloB i₀) (hZloB i₁) (hZloB i₂) rfl hAbs (hDzGt i₂ hm2)
      have hRaw1 : 0 < σ * tetDet (evalCombTet pos raw₁) := by
        change 0 < σ * det3Vec (pos (d i₁) - pos (d i₀)) (pos (u i₂) - pos (d i₀))
          (pos (u i₁) - pos (d i₀))
        rw [hPosUEq i₁ hm1, hDetCol2, hPosD i₀, hPosD i₁, hPosU i₂]
        exact hSignedShearPos hs0 hs1 hs2 hs1 (hZloB i₀) (hZloB i₁) (hZhiB i₂) rfl hAbs (hDzGt i₁ hm1)
      have hRaw2 : 0 < σ * tetDet (evalCombTet pos raw₂) := by
        change 0 < σ * det3Vec (pos (u i₁) - pos (d i₀)) (pos (u i₂) - pos (d i₀))
          (pos (u i₀) - pos (d i₀))
        rw [hPosUEq i₀ hm0, hDetCol1, hPosD i₀, hPosU i₁, hPosU i₂]
        exact hSignedShearPos hs0 hs1 hs2 hs0 (hZloB i₀) (hZhiB i₁) (hZhiB i₂) rfl hAbs (hDzGt i₀ hm0)
      have hDiag02 : 0 < σ * det3Vec (pos (d i₁) - pos (d i₀)) (pos (u i₂) - pos (d i₀))
          (pos (u i₀) - pos (d i₀)) := by
        rw [hPosUEq i₀ hm0, hDetCol1, hPosD i₀, hPosD i₁, hPosU i₂]
        exact hSignedShearPos hs0 hs1 hs2 hs0 (hZloB i₀) (hZloB i₁) (hZhiB i₂) rfl hAbs (hDzGt i₀ hm0)
      rw [hLay]
      refine ⟨?_, ?_⟩
      · intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact hOrientPos pos D₂ raw₀ hRaw0
        · exact hOrientPos pos D₂ raw₁ hRaw1
        · exact hOrientPos pos D₂ raw₂ hRaw2
      · let φ₀₁ : R3 → ℝ := fun x =>
          σ * det3Vec (pos (d i₁) - pos (d i₀)) (pos (u i₂) - pos (d i₀)) (x - pos (d i₀))
        let φ₁₂ : R3 → ℝ := fun x =>
          σ * det3Vec (pos (u i₁) - pos (d i₀)) (pos (u i₂) - pos (d i₀)) (x - pos (d i₀))
        have hAff01 : ∀ x y a b, a + b = 1 → φ₀₁ (a • x + b • y) = a * φ₀₁ x + b * φ₀₁ y := by
          intro x y a b hab; dsimp only [φ₀₁]; rw [hDetAff _ _ _ x y a b hab]; ring
        have hAff12 : ∀ x y a b, a + b = 1 → φ₁₂ (a • x + b • y) = a * φ₁₂ x + b * φ₁₂ y := by
          intro x y a b hab; dsimp only [φ₁₂]; rw [hDetAff _ _ _ x y a b hab]; ring
        have hφ01_d0 : φ₀₁ (pos (d i₀)) = 0 := by
          dsimp only [φ₀₁]; unfold det3Vec; simp only [PiLp.sub_apply]; ring
        have hφ01_d1 : φ₀₁ (pos (d i₁)) = 0 := by
          dsimp only [φ₀₁]; unfold det3Vec; simp only [PiLp.sub_apply]; ring
        have hφ01_u2 : φ₀₁ (pos (u i₂)) = 0 := by
          dsimp only [φ₀₁]; unfold det3Vec; simp only [PiLp.sub_apply]; ring
        have hφ01_u1 : 0 < φ₀₁ (pos (u i₁)) := hRaw1
        have hφ01_u0 : 0 < φ₀₁ (pos (u i₀)) := hDiag02
        have hφ01_d2 : φ₀₁ (pos (d i₂)) < 0 := by
          dsimp only [φ₀₁]
          rw [hDetSwap23]
          change σ * (-tetDet (evalCombTet pos raw₀)) < 0
          linarith [hRaw0]
        have hφ12_d0 : φ₁₂ (pos (d i₀)) = 0 := by
          dsimp only [φ₁₂]; unfold det3Vec; simp only [PiLp.sub_apply]; ring
        have hφ12_u1 : φ₁₂ (pos (u i₁)) = 0 := by
          dsimp only [φ₁₂]; unfold det3Vec; simp only [PiLp.sub_apply]; ring
        have hφ12_u2 : φ₁₂ (pos (u i₂)) = 0 := by
          dsimp only [φ₁₂]; unfold det3Vec; simp only [PiLp.sub_apply]; ring
        have hφ12_u0 : 0 < φ₁₂ (pos (u i₀)) := hRaw2
        have hφ12_d1 : φ₁₂ (pos (d i₁)) < 0 := by
          dsimp only [φ₁₂]
          rw [hDetSwap13]
          change σ * (-tetDet (evalCombTet pos raw₁)) < 0
          linarith [hRaw1]
        have hu1_not_0 : u i₁ ∉ tetFinset raw₀ := by
          simp only [raw₀, tetFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hBicNeJ _ _ h01.symm, hBicNeL hm1 hℓ_ne.symm,
                 hBicNeJ _ _ h12, hBicNeJ _ _ h12⟩
        have hu0_not_0 : u i₀ ∉ tetFinset raw₀ := by
          simp only [raw₀, tetFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hBicNeL hm0 hℓ_ne.symm, hBicNeJ _ _ h01,
                 hBicNeJ _ _ h02, hBicNeJ _ _ h02⟩
        have hu0_not_1 : u i₀ ∉ tetFinset raw₁ := by
          simp only [raw₁, tetFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hBicNeL hm0 hℓ_ne.symm, hBicNeJ _ _ h01,
                 hBicNeJ _ _ h02, hBicNeJ _ _ h01⟩
        have hSep01 : HasRelaxedTetSep pos q₀ q₁ := by
          refine ⟨tetFinset q₁, tetFinset q₀, φ₀₁, Or.inr ⟨rfl, rfl⟩, hAff01, ?_, ?_, ?_, ?_⟩
          · rw [hOrientFinset, hOrientFinset]
            exact ⟨u i₁, Finset.mem_sdiff.mpr ⟨by simp [raw₁, tetFinset], hu1_not_0⟩⟩
          · intro v hv
            rw [hOrientFinset, hOrientFinset, Finset.mem_inter] at hv
            rcases hv with ⟨hv1, hv0⟩
            simp only [raw₁, tetFinset, Finset.mem_insert, Finset.mem_singleton] at hv1
            rcases hv1 with rfl | rfl | rfl | rfl
            · exact hφ01_d0
            · exact hφ01_d1
            · exact hφ01_u2
            · exact absurd hv0 hu1_not_0
          · intro v hv
            rw [hOrientFinset, hOrientFinset, Finset.mem_sdiff] at hv
            rcases hv with ⟨hv1, hv0⟩
            simp only [raw₁, tetFinset, Finset.mem_insert, Finset.mem_singleton] at hv1
            rcases hv1 with rfl | rfl | rfl | rfl
            · exact absurd (by simp [raw₀, tetFinset]) hv0
            · exact absurd (by simp [raw₀, tetFinset]) hv0
            · exact absurd (by simp [raw₀, tetFinset]) hv0
            · exact hφ01_u1
          · intro v hv
            rw [hOrientFinset] at hv
            simp only [raw₀, tetFinset, Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl | rfl <;> linarith
        have hSep02 : HasRelaxedTetSep pos q₀ q₂ := by
          refine ⟨tetFinset q₂, tetFinset q₀, φ₀₁, Or.inr ⟨rfl, rfl⟩, hAff01, ?_, ?_, ?_, ?_⟩
          · rw [hOrientFinset, hOrientFinset]
            exact ⟨u i₁, Finset.mem_sdiff.mpr ⟨by simp [raw₂, tetFinset], hu1_not_0⟩⟩
          · intro v hv
            rw [hOrientFinset, hOrientFinset, Finset.mem_inter] at hv
            rcases hv with ⟨hv2, hv0⟩
            simp only [raw₂, tetFinset, Finset.mem_insert, Finset.mem_singleton] at hv2
            rcases hv2 with rfl | rfl | rfl | rfl
            · exact hφ01_d0
            · exact absurd hv0 hu1_not_0
            · exact hφ01_u2
            · exact absurd hv0 hu0_not_0
          · intro v hv
            rw [hOrientFinset, hOrientFinset, Finset.mem_sdiff] at hv
            rcases hv with ⟨hv2, hv0⟩
            simp only [raw₂, tetFinset, Finset.mem_insert, Finset.mem_singleton] at hv2
            rcases hv2 with rfl | rfl | rfl | rfl
            · exact absurd (by simp [raw₀, tetFinset]) hv0
            · exact hφ01_u1
            · exact absurd (by simp [raw₀, tetFinset]) hv0
            · exact hφ01_u0
          · intro v hv
            rw [hOrientFinset] at hv
            simp only [raw₀, tetFinset, Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl | rfl <;> linarith
        have hSep12 : HasRelaxedTetSep pos q₁ q₂ := by
          refine ⟨tetFinset q₂, tetFinset q₁, φ₁₂, Or.inr ⟨rfl, rfl⟩, hAff12, ?_, ?_, ?_, ?_⟩
          · rw [hOrientFinset, hOrientFinset]
            exact ⟨u i₀, Finset.mem_sdiff.mpr ⟨by simp [raw₂, tetFinset], hu0_not_1⟩⟩
          · intro v hv
            rw [hOrientFinset, hOrientFinset, Finset.mem_inter] at hv
            rcases hv with ⟨hv2, hv1⟩
            simp only [raw₂, tetFinset, Finset.mem_insert, Finset.mem_singleton] at hv2
            rcases hv2 with rfl | rfl | rfl | rfl
            · exact hφ12_d0
            · exact hφ12_u1
            · exact hφ12_u2
            · exact absurd hv1 hu0_not_1
          · intro v hv
            rw [hOrientFinset, hOrientFinset, Finset.mem_sdiff] at hv
            rcases hv with ⟨hv2, hv1⟩
            simp only [raw₂, tetFinset, Finset.mem_insert, Finset.mem_singleton] at hv2
            rcases hv2 with rfl | rfl | rfl | rfl
            · exact absurd (by simp [raw₁, tetFinset]) hv1
            · exact absurd (by simp [raw₁, tetFinset]) hv1
            · exact absurd (by simp [raw₁, tetFinset]) hv1
            · exact hφ12_u0
          · intro v hv
            rw [hOrientFinset] at hv
            simp only [raw₁, tetFinset, Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl | rfl <;> linarith
        intro qa hqa qb hqb hNe
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hqa hqb
        rcases hqa with rfl | rfl | rfl <;> rcases hqb with rfl | rfl | rfl
        · exact absurd rfl hNe
        · exact hSep01
        · exact hSep02
        · exact hSepSymm pos q₀ q₁ hSep01
        · exact absurd rfl hNe
        · exact hSep12
        · exact hSepSymm pos q₀ q₂ hSep02
        · exact hSepSymm pos q₁ q₂ hSep12
        · exact absurd rfl hNe

    · let D₂ := det2D (V_2d[i₀.val]'i₀.isLt - V_2d[p_a.val]'p_a.isLt)
                      (V_2d[i₁.val]'i₁.isLt - V_2d[p_a.val]'p_a.isLt)
      let σ : ℝ := if 0 < D₂ then 1 else -1
      let raw₀ := (P p_a, d i₀, d i₁, u i₁)
      let raw₁ := (P p_a, d i₀, u i₁, u i₀)
      let q₀ := orientSwap D₂ raw₀
      let q₁ := orientSwap D₂ raw₁
      have hLay : layer isHi = [q₀, q₁] := by
        dsimp only [layer]; rw [hA, hP]; rfl
      have hRaw0 : 0 < σ * tetDet (evalCombTet pos raw₀) := by
        change 0 < σ * det3Vec (pos (d i₀) - pos (P p_a)) (pos (d i₁) - pos (P p_a))
          (pos (u i₁) - pos (P p_a))
        rw [hPosUEq i₁ hm1, hDetCol3, hPos1 p_a, hPosD i₀, hPosD i₁]
        exact hSignedShearPos hsp hs0 hs1 hs1 (hzMidBound p_a) (hZloB i₀) (hZloB i₁)
          rfl hAbs (hDzGt i₁ hm1)
      have hRaw1 : 0 < σ * tetDet (evalCombTet pos raw₁) := by
        change 0 < σ * det3Vec (pos (d i₀) - pos (P p_a)) (pos (u i₁) - pos (P p_a))
          (pos (u i₀) - pos (P p_a))
        rw [hPosUEq i₀ hm0, hDetCol2, hPos1 p_a, hPosD i₀, hPosU i₁]
        exact hSignedShearPos hsp hs0 hs1 hs0 (hzMidBound p_a) (hZloB i₀) (hZhiB i₁)
          rfl hAbs (hDzGt i₀ hm0)
      rw [hLay]
      refine ⟨?_, ?_⟩
      · intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact hOrientPos pos D₂ raw₀ hRaw0
        · exact hOrientPos pos D₂ raw₁ hRaw1
      · let φ : R3 → ℝ := fun x =>
          σ * det3Vec (pos (d i₀) - pos (P p_a)) (pos (u i₁) - pos (P p_a)) (x - pos (P p_a))
        have hAff : ∀ x y a b, a + b = 1 → φ (a • x + b • y) = a * φ x + b * φ y := by
          intro x y a b hab; dsimp only [φ]; rw [hDetAff _ _ _ x y a b hab]; ring
        have hφ_p : φ (pos (P p_a)) = 0 := by
          dsimp only [φ]; unfold det3Vec; simp only [PiLp.sub_apply]; ring
        have hφ_d0 : φ (pos (d i₀)) = 0 := by
          dsimp only [φ]; unfold det3Vec; simp only [PiLp.sub_apply]; ring
        have hφ_u1 : φ (pos (u i₁)) = 0 := by
          dsimp only [φ]; unfold det3Vec; simp only [PiLp.sub_apply]; ring
        have hφ_u0 : 0 < φ (pos (u i₀)) := hRaw1
        have hφ_d1 : φ (pos (d i₁)) < 0 := by
          dsimp only [φ]
          rw [hDetSwap23]
          change σ * (-tetDet (evalCombTet pos raw₀)) < 0
          linarith [hRaw0]
        have hu0_not_0 : u i₀ ∉ tetFinset raw₀ := by
          simp only [raw₀, tetFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hBicNeJ _ _ hp0.symm, hBicNeL hm0 hℓ_ne.symm,
                 hBicNeJ _ _ h01, hBicNeJ _ _ h01⟩
        have hSep01 : HasRelaxedTetSep pos q₀ q₁ := by
          refine ⟨tetFinset q₁, tetFinset q₀, φ, Or.inr ⟨rfl, rfl⟩, hAff, ?_, ?_, ?_, ?_⟩
          · rw [hOrientFinset, hOrientFinset]
            exact ⟨u i₀, Finset.mem_sdiff.mpr ⟨by simp [raw₁, tetFinset], hu0_not_0⟩⟩
          · intro v hv
            rw [hOrientFinset, hOrientFinset, Finset.mem_inter] at hv
            rcases hv with ⟨hv1, hv0⟩
            simp only [raw₁, tetFinset, Finset.mem_insert, Finset.mem_singleton] at hv1
            rcases hv1 with rfl | rfl | rfl | rfl
            · exact hφ_p
            · exact hφ_d0
            · exact hφ_u1
            · exact absurd hv0 hu0_not_0
          · intro v hv
            rw [hOrientFinset, hOrientFinset, Finset.mem_sdiff] at hv
            rcases hv with ⟨hv1, hv0⟩
            simp only [raw₁, tetFinset, Finset.mem_insert, Finset.mem_singleton] at hv1
            rcases hv1 with rfl | rfl | rfl | rfl
            · exact absurd (by simp [raw₀, tetFinset]) hv0
            · exact absurd (by simp [raw₀, tetFinset]) hv0
            · exact absurd (by simp [raw₀, tetFinset]) hv0
            · exact hφ_u0
          · intro v hv
            rw [hOrientFinset] at hv
            simp only [raw₀, tetFinset, Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl | rfl <;> linarith
        intro qa hqa qb hqb hNe
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hqa hqb
        rcases hqa with rfl | rfl <;> rcases hqb with rfl | rfl
        · exact absurd rfl hNe
        · exact hSep01
        · exact hSepSymm pos q₀ q₁ hSep01
        · exact absurd rfl hNe

    · let D₂ := det2D (V_2d[p_b.val]'p_b.isLt - V_2d[p_a.val]'p_a.isLt)
                      (V_2d[i₀.val]'i₀.isLt - V_2d[p_a.val]'p_a.isLt)
      let σ : ℝ := if 0 < D₂ then 1 else -1
      let raw₀ := (P p_a, P p_b, d i₀, u i₀)
      let q₀ := orientSwap D₂ raw₀
      have hLay : layer isHi = [q₀] := by
        dsimp only [layer]; rw [hA, hP]
      have hRaw0 : 0 < σ * tetDet (evalCombTet pos raw₀) := by
        change 0 < σ * det3Vec (pos (P p_b) - pos (P p_a)) (pos (d i₀) - pos (P p_a))
          (pos (u i₀) - pos (P p_a))
        rw [hPosUEq i₀ hm0, hDetCol3, hPos1 p_a, hPos1 p_b, hPosD i₀]
        exact hSignedShearPos hspa hspb hs0 hs0 (hzMidBound p_a) (hzMidBound p_b) (hZloB i₀)
          rfl hAbs (hDzGt i₀ hm0)
      rw [hLay]
      refine ⟨?_, ?_⟩
      · intro q hq
        simp only [List.mem_singleton] at hq
        subst hq
        exact hOrientPos pos D₂ raw₀ hRaw0
      · intro qa hqa qb hqb hNe
        simp only [List.mem_singleton] at hqa hqb
        rw [hqa, hqb] at hNe
        exact absurd rfl hNe

  let m₀ : Fin (3 * n) := bicIdx M_act t.1 ⟨1, by decide⟩
  let m₁ : Fin (3 * n) := bicIdx M_act t.2.1 ⟨1, by decide⟩
  let m₂ : Fin (3 * n) := bicIdx M_act t.2.2 ⟨1, by decide⟩
  let M_t : Finset (Fin (3 * n)) := {m₀, m₁, m₂}
  have hMemMt : ∀ j ∈ S_t, bicIdx M_act j ⟨1, by decide⟩ ∈ M_t := by
    intro j hj
    simp only [S_t, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> simp [M_t, m₀, m₁, m₂]

  have hLoVerts : ∀ q ∈ layer false, ∀ v ∈ tetFinset q,
      v ∈ M_t ∨ ∃ j ∈ S_t, j ∈ M_act ∧ v = bicIdx M_act j ⟨0, by decide⟩ := by
    rcases hBranches with
      ⟨i₀, i₁, i₂, hA, hP, hm0, hm1, hm2, hs0, hs1, hs2, _, _, _, _⟩ |
      ⟨i₀, i₁, p_a, hA, hP, hm0, hm1, _, hs0, hs1, hsp, _, _, _, _⟩ |
      ⟨i₀, p_a, p_b, hA, hP, hm0, _, _, hs0, hspa, hspb, _, _, _, _⟩
    · dsimp only [layer]; rw [hA, hP]
      intro q hq v hv
      simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;>
        (rw [hOrientFinset] at hv;
         simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hv)
      · rcases hv with rfl | rfl | rfl | rfl
        · exact Or.inr ⟨i₀, hs0, hm0, rfl⟩
        · exact Or.inr ⟨i₁, hs1, hm1, rfl⟩
        · exact Or.inr ⟨i₂, hs2, hm2, rfl⟩
        · exact Or.inl (hMemMt i₂ hs2)
      · rcases hv with rfl | rfl | rfl | rfl
        · exact Or.inr ⟨i₀, hs0, hm0, rfl⟩
        · exact Or.inr ⟨i₁, hs1, hm1, rfl⟩
        · exact Or.inl (hMemMt i₂ hs2)
        · exact Or.inl (hMemMt i₁ hs1)
      · rcases hv with rfl | rfl | rfl | rfl
        · exact Or.inr ⟨i₀, hs0, hm0, rfl⟩
        · exact Or.inl (hMemMt i₁ hs1)
        · exact Or.inl (hMemMt i₂ hs2)
        · exact Or.inl (hMemMt i₀ hs0)
    · dsimp only [layer]; rw [hA, hP]
      intro q hq v hv
      simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;>
        (rw [hOrientFinset] at hv;
         simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hv)
      · rcases hv with rfl | rfl | rfl | rfl
        · exact Or.inl (hMemMt p_a hsp)
        · exact Or.inr ⟨i₀, hs0, hm0, rfl⟩
        · exact Or.inr ⟨i₁, hs1, hm1, rfl⟩
        · exact Or.inl (hMemMt i₁ hs1)
      · rcases hv with rfl | rfl | rfl | rfl
        · exact Or.inl (hMemMt p_a hsp)
        · exact Or.inr ⟨i₀, hs0, hm0, rfl⟩
        · exact Or.inl (hMemMt i₁ hs1)
        · exact Or.inl (hMemMt i₀ hs0)
    · dsimp only [layer]; rw [hA, hP]
      intro q hq v hv
      simp only [List.mem_singleton] at hq
      subst hq
      rw [hOrientFinset] at hv
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact Or.inl (hMemMt p_a hspa)
      · exact Or.inl (hMemMt p_b hspb)
      · exact Or.inr ⟨i₀, hs0, hm0, rfl⟩
      · exact Or.inl (hMemMt i₀ hs0)

  have hHiVerts : ∀ q ∈ layer true,
      (∀ v ∈ tetFinset q,
        v ∈ M_t ∨ ∃ j ∈ S_t, j ∈ M_act ∧ v = bicIdx M_act j ⟨2, by decide⟩) ∧
      (∃ j ∈ S_t, j ∈ M_act ∧ bicIdx M_act j ⟨2, by decide⟩ ∈ tetFinset q) := by
    rcases hBranches with
      ⟨i₀, i₁, i₂, hA, hP, hm0, hm1, hm2, hs0, hs1, hs2, _, _, _, _⟩ |
      ⟨i₀, i₁, p_a, hA, hP, hm0, hm1, _, hs0, hs1, hsp, _, _, _, _⟩ |
      ⟨i₀, p_a, p_b, hA, hP, hm0, _, _, hs0, hspa, hspb, _, _, _, _⟩
    · dsimp only [layer]; rw [hA, hP]
      intro q hq
      simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · rw [hOrientFinset]
        refine ⟨?_, i₂, hs2, hm2, by simp [tetFinset]⟩
        intro v hv
        simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact Or.inl (hMemMt i₀ hs0)
        · exact Or.inl (hMemMt i₁ hs1)
        · exact Or.inl (hMemMt i₂ hs2)
        · exact Or.inr ⟨i₂, hs2, hm2, rfl⟩
      · rw [hOrientFinset]
        refine ⟨?_, i₂, hs2, hm2, by simp [tetFinset]⟩
        intro v hv
        simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact Or.inl (hMemMt i₀ hs0)
        · exact Or.inl (hMemMt i₁ hs1)
        · exact Or.inr ⟨i₂, hs2, hm2, rfl⟩
        · exact Or.inr ⟨i₁, hs1, hm1, rfl⟩
      · rw [hOrientFinset]
        refine ⟨?_, i₀, hs0, hm0, by simp [tetFinset]⟩
        intro v hv
        simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact Or.inl (hMemMt i₀ hs0)
        · exact Or.inr ⟨i₁, hs1, hm1, rfl⟩
        · exact Or.inr ⟨i₂, hs2, hm2, rfl⟩
        · exact Or.inr ⟨i₀, hs0, hm0, rfl⟩
    · dsimp only [layer]; rw [hA, hP]
      intro q hq
      simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [hOrientFinset]
        refine ⟨?_, i₁, hs1, hm1, by simp [tetFinset]⟩
        intro v hv
        simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact Or.inl (hMemMt p_a hsp)
        · exact Or.inl (hMemMt i₀ hs0)
        · exact Or.inl (hMemMt i₁ hs1)
        · exact Or.inr ⟨i₁, hs1, hm1, rfl⟩
      · rw [hOrientFinset]
        refine ⟨?_, i₁, hs1, hm1, by simp [tetFinset]⟩
        intro v hv
        simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact Or.inl (hMemMt p_a hsp)
        · exact Or.inl (hMemMt i₀ hs0)
        · exact Or.inr ⟨i₁, hs1, hm1, rfl⟩
        · exact Or.inr ⟨i₀, hs0, hm0, rfl⟩
    · dsimp only [layer]; rw [hA, hP]
      intro q hq
      simp only [List.mem_singleton] at hq
      subst hq
      rw [hOrientFinset]
      refine ⟨?_, i₀, hs0, hm0, by simp [tetFinset]⟩
      intro v hv
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact Or.inl (hMemMt p_a hspa)
      · exact Or.inl (hMemMt p_b hspb)
      · exact Or.inl (hMemMt i₀ hs0)
      · exact Or.inr ⟨i₀, hs0, hm0, rfl⟩

  have hMtInPrism : ∀ v ∈ M_t, pos v ∈ prismHullAt c_min V_2d M_act slopes δ t := by
    intro v hv
    simp only [M_t, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · dsimp only [m₀]; rw [hPos1 t.1]
      have hb := abs_le.mp (hzMidBound t.1)
      exact hLiftInPrism δ hδ_pos t.1 (by simp [S_t]) (z_mid t.1) (by linarith) (by linarith)
    · dsimp only [m₁]; rw [hPos1 t.2.1]
      have hb := abs_le.mp (hzMidBound t.2.1)
      exact hLiftInPrism δ hδ_pos t.2.1 (by simp [S_t]) (z_mid t.2.1) (by linarith) (by linarith)
    · dsimp only [m₂]; rw [hPos1 t.2.2]
      have hb := abs_le.mp (hzMidBound t.2.2)
      exact hLiftInPrism δ hδ_pos t.2.2 (by simp [S_t]) (z_mid t.2.2) (by linarith) (by linarith)

  have hOppLayer : ∀ q_lo ∈ layer false, ∀ q_hi ∈ layer true,
      HasRelaxedTetSep pos q_lo q_hi := by
    intro q_lo hq_lo q_hi hq_hi
    let U_lo := tetFinset q_lo
    let U_hi := tetFinset q_hi
    let S := U_hi ∩ U_lo
    have hLo := hLoVerts q_lo hq_lo
    obtain ⟨hHi, j_w, _, hj_w_act, hw_hi⟩ := hHiVerts q_hi hq_hi

    have hModMt : ∀ m ∈ M_t, m.val % 3 = 1 := by
      intro m hm
      simp only [M_t, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact hBicModOne t.1
      · exact hBicModOne t.2.1
      · exact hBicModOne t.2.2

    have hSubMt : ∀ v ∈ S, v ∈ M_t := by
      intro v hv
      rcases Finset.mem_inter.mp hv with ⟨hv_hi, hv_lo⟩
      rcases hHi v hv_hi with hm | ⟨j₂, _, hj₂_act, rfl⟩
      · exact hm
      · exfalso
        have hmod2 : (bicIdx M_act j₂ ⟨2, by decide⟩).val % 3 = 2 :=
          hBicModAct j₂ ⟨2, by decide⟩ hj₂_act
        rcases hLo _ hv_lo with hm_lo | ⟨j₀, _, hj₀_act, hEq⟩
        · have hmod1 := hModMt _ hm_lo; omega
        · have hmod0 : (bicIdx M_act j₀ ⟨0, by decide⟩).val % 3 = 0 :=
            hBicModAct j₀ ⟨0, by decide⟩ hj₀_act
          rw [hEq] at hmod2; omega

    have hDiffNe : (U_hi \ U_lo).Nonempty := by
      refine ⟨bicIdx M_act j_w ⟨2, by decide⟩, Finset.mem_sdiff.mpr ⟨hw_hi, ?_⟩⟩
      intro hw_lo
      have hmod2 : (bicIdx M_act j_w ⟨2, by decide⟩).val % 3 = 2 :=
        hBicModAct j_w ⟨2, by decide⟩ hj_w_act
      rcases hLo _ hw_lo with hm_lo | ⟨j₀, _, hj₀_act, hEq⟩
      · have hmod1 := hModMt _ hm_lo; omega
      · have hmod0 : (bicIdx M_act j₀ ⟨0, by decide⟩).val % 3 = 0 :=
          hBicModAct j₀ ⟨0, by decide⟩ hj₀_act
        rw [hEq] at hmod2; omega

    let pm₀ : R3 := pos m₀
    let pm₁ : R3 := pos m₁
    let pm₂ : R3 := pos m₂
    let ψ_t : R3 → ℝ := fun x => det3Vec (pm₁ - pm₀) (pm₂ - pm₀) (x - pm₀)
    have hψ_m0 : ψ_t pm₀ = 0 := by dsimp only [ψ_t]; unfold det3Vec; simp only [PiLp.sub_apply]; ring
    have hψ_m1 : ψ_t pm₁ = 0 := by dsimp only [ψ_t]; unfold det3Vec; simp only [PiLp.sub_apply]; ring
    have hψ_m2 : ψ_t pm₂ = 0 := by dsimp only [ψ_t]; unfold det3Vec; simp only [PiLp.sub_apply]; ring
    have hψ_Mt : ∀ m ∈ M_t, ψ_t (pos m) = 0 := by
      intro m hm
      simp only [M_t, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact hψ_m0
      · exact hψ_m1
      · exact hψ_m2

    have hψ_slope : ∀ j ∈ S_t,
        D_t / 2 < det3Vec (pm₁ - pm₀) (pm₂ - pm₀)
          (BraidClosure.mkR3 (slopes j).1 (slopes j).2 1) := by
      intro j hj
      have hpm0 : pm₀ = L t.1 (z_mid t.1) := hPos1 t.1
      have hpm1 : pm₁ = L t.2.1 (z_mid t.2.1) := hPos1 t.2.1
      have hpm2 : pm₂ = L t.2.2 (z_mid t.2.2) := hPos1 t.2.2
      rw [hpm0, hpm1, hpm2]
      have hPert := abs_lt.mp (hShear4Pillar δ hδ t.1 (by simp [S_t]) t.2.1 (by simp [S_t])
        t.2.2 (by simp [S_t]) j hj (z_mid t.1) (z_mid t.2.1) (z_mid t.2.2)
        (hzMidBound t.1) (hzMidBound t.2.1) (hzMidBound t.2.2))
      have hLoPert : -(D_t / 2) <
          det3Vec (L t.2.1 (z_mid t.2.1) - L t.1 (z_mid t.1))
                  (L t.2.2 (z_mid t.2.2) - L t.1 (z_mid t.1))
                  (BraidClosure.mkR3 (slopes j).1 (slopes j).2 1) - D_t := hPert.1
      linarith

    have hψ_diff : ∀ x y : R3, ψ_t x - ψ_t y = det3Vec (pm₁ - pm₀) (pm₂ - pm₀) (x - y) := by
      intro x y; dsimp only [ψ_t]; unfold det3Vec; simp only [PiLp.sub_apply]; ring

    have hψ_hi_out : ∀ v ∈ U_hi, v ∉ M_t → δ * D_t / 2 < ψ_t (pos v) := by
      intro v hv hv_not
      rcases hHi v hv with hm | ⟨j, hj_S, hj_act, rfl⟩
      · exact absurd hm hv_not
      · let mj := bicIdx M_act j ⟨1, by decide⟩
        have hmj : ψ_t (pos mj) = 0 := hψ_Mt mj (hMemMt j hj_S)
        have hdiff : pos (bicIdx M_act j ⟨2, by decide⟩) - pos mj =
            ((c_min + 2 * δ) - z_mid j) • BraidClosure.mkR3 (slopes j).1 (slopes j).2 1 := by
          dsimp only [mj]; rw [hPos2 j, hPos1 j, hLiftDiffAct j (z_mid j) (c_min + 2 * δ) hj_act]
        have hLin : ψ_t (pos (bicIdx M_act j ⟨2, by decide⟩)) =
            ((c_min + 2 * δ) - z_mid j) *
              det3Vec (pm₁ - pm₀) (pm₂ - pm₀)
                (BraidClosure.mkR3 (slopes j).1 (slopes j).2 1) := by
          calc ψ_t (pos (bicIdx M_act j ⟨2, by decide⟩))
              = ψ_t (pos (bicIdx M_act j ⟨2, by decide⟩)) - ψ_t (pos mj) := by rw [hmj, sub_zero]
            _ = det3Vec (pm₁ - pm₀) (pm₂ - pm₀) (pos (bicIdx M_act j ⟨2, by decide⟩) - pos mj) :=
                  hψ_diff _ _
            _ = _ := by
                  rw [hdiff]; unfold det3Vec; simp only [PiLp.smul_apply, smul_eq_mul]; ring
        have hdz : δ < (c_min + 2 * δ) - z_mid j := by linarith [(hz_act j hj_act).2]
        have hSl := hψ_slope j hj_S
        rw [hLin]
        nlinarith

    have hψ_lo_out : ∀ v ∈ U_lo, v ∉ M_t → ψ_t (pos v) < -(δ * D_t / 2) := by
      intro v hv hv_not
      rcases hLo v hv with hm | ⟨j, hj_S, hj_act, rfl⟩
      · exact absurd hm hv_not
      · let mj := bicIdx M_act j ⟨1, by decide⟩
        have hmj : ψ_t (pos mj) = 0 := hψ_Mt mj (hMemMt j hj_S)
        have hdiff : pos (bicIdx M_act j ⟨0, by decide⟩) - pos mj =
            ((c_min - 2 * δ) - z_mid j) • BraidClosure.mkR3 (slopes j).1 (slopes j).2 1 := by
          dsimp only [mj]; rw [hPos0 j, hPos1 j, hLiftDiffAct j (z_mid j) (c_min - 2 * δ) hj_act]
        have hLin : ψ_t (pos (bicIdx M_act j ⟨0, by decide⟩)) =
            ((c_min - 2 * δ) - z_mid j) *
              det3Vec (pm₁ - pm₀) (pm₂ - pm₀)
                (BraidClosure.mkR3 (slopes j).1 (slopes j).2 1) := by
          calc ψ_t (pos (bicIdx M_act j ⟨0, by decide⟩))
              = ψ_t (pos (bicIdx M_act j ⟨0, by decide⟩)) - ψ_t (pos mj) := by rw [hmj, sub_zero]
            _ = det3Vec (pm₁ - pm₀) (pm₂ - pm₀) (pos (bicIdx M_act j ⟨0, by decide⟩) - pos mj) :=
                  hψ_diff _ _
            _ = _ := by
                  rw [hdiff]; unfold det3Vec; simp only [PiLp.smul_apply, smul_eq_mul]; ring
        have hdz : (c_min - 2 * δ) - z_mid j < -δ := by linarith [(hz_act j hj_act).1]
        have hSl := hψ_slope j hj_S
        rw [hLin]
        nlinarith

    let qm₀ : ℝ × ℝ := projXY pm₀
    let qm₁ : ℝ × ℝ := projXY pm₁
    let qm₂ : ℝ × ℝ := projXY pm₂
    let D_mid : ℝ := det2D (qm₁ - qm₀) (qm₂ - qm₀)
    have hDmid_pos : D_t / 2 < D_mid := by
      let η₁ : ℝ × ℝ :=
        ((zEff t.2.1 (z_mid t.2.1) - c_min) * (slopes t.2.1).1 -
          (zEff t.1 (z_mid t.1) - c_min) * (slopes t.1).1,
         (zEff t.2.1 (z_mid t.2.1) - c_min) * (slopes t.2.1).2 -
          (zEff t.1 (z_mid t.1) - c_min) * (slopes t.1).2)
      let η₂ : ℝ × ℝ :=
        ((zEff t.2.2 (z_mid t.2.2) - c_min) * (slopes t.2.2).1 -
          (zEff t.1 (z_mid t.1) - c_min) * (slopes t.1).1,
         (zEff t.2.2 (z_mid t.2.2) - c_min) * (slopes t.2.2).2 -
          (zEff t.1 (z_mid t.1) - c_min) * (slopes t.1).2)
      have hDecomp1 : qm₁ - qm₀ = (p₁ - p₀) + η₁ := by
        have c0 := hLiftCoord t.1 (z_mid t.1)
        have c1 := hLiftCoord t.2.1 (z_mid t.2.1)
        dsimp only [qm₀, qm₁, pm₀, pm₁]
        rw [hPos1 t.1, hPos1 t.2.1]
        ext <;> simp only [projXY, c0.1, c0.2.1, c1.1, c1.2.1, p₀, p₁, η₁,
          Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> ring
      have hDecomp2 : qm₂ - qm₀ = (p₂ - p₀) + η₂ := by
        have c0 := hLiftCoord t.1 (z_mid t.1)
        have c2 := hLiftCoord t.2.2 (z_mid t.2.2)
        dsimp only [qm₀, qm₂, pm₀, pm₂]
        rw [hPos1 t.1, hPos1 t.2.2]
        ext <;> simp only [projXY, c0.1, c0.2.1, c2.1, c2.2.1, p₀, p₂, η₂,
          Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> ring
      have hzEffB : ∀ j : Fin n, |zEff j (z_mid j) - c_min| ≤ 2 * δ := by
        intro j; dsimp only [zEff]; split_ifs
        · exact hzMidBound j
        · rw [sub_self, abs_zero]; linarith
      have hEta2 : ∀ {d₁ d₂ s₁ s₂ : ℝ},
          |d₁| ≤ 2 * δ → |d₂| ≤ 2 * δ → |s₁| ≤ S_max → |s₂| ≤ S_max →
          |d₁ * s₁ - d₂ * s₂| ≤ 8 * δ * S_max := by
        intro d₁ d₂ s₁ s₂ hd1 hd2 hs1 hs2
        have hm1 : |d₁ * s₁| ≤ (2 * δ) * S_max := by
          rw [abs_mul]; exact mul_le_mul hd1 hs1 (abs_nonneg _) (by linarith)
        have hm2 : |d₂ * s₂| ≤ (2 * δ) * S_max := by
          rw [abs_mul]; exact mul_le_mul hd2 hs2 (abs_nonneg _) (by linarith)
        have hSub := abs_sub (d₁ * s₁) (d₂ * s₂)
        nlinarith
      have hs0 := hSlopeBound t.1 (by simp [S_t])
      have hs1 := hSlopeBound t.2.1 (by simp [S_t])
      have hs2 := hSlopeBound t.2.2 (by simp [S_t])
      have hw1 := hEdgeBound t.1 (by simp [S_t]) t.2.1 (by simp [S_t])
      have hw2 := hEdgeBound t.1 (by simp [S_t]) t.2.2 (by simp [S_t])
      have hPert : |D_mid - D_t| < D_t / 2 := by
        dsimp only [D_mid, D_t]
        rw [hDecomp1, hDecomp2]
        exact hDet2DPerturb δ hδ (p₁ - p₀) (p₂ - p₀) η₁ η₂ hw1.1 hw1.2 hw2.1 hw2.2
          (hEta2 (hzEffB t.2.1) (hzEffB t.1) hs1.1 hs0.1)
          (hEta2 (hzEffB t.2.1) (hzEffB t.1) hs1.2 hs0.2)
          (hEta2 (hzEffB t.2.2) (hzEffB t.1) hs2.1 hs0.1)
          (hEta2 (hzEffB t.2.2) (hzEffB t.1) hs2.2 hs0.2)
      linarith [(abs_lt.mp hPert).1]
    have hDmid_ne : D_mid ≠ 0 := ne_of_gt (lt_trans (half_pos hDt_pos) hDmid_pos)

    let ν : Fin (3 * n) → ℝ := fun m =>
      if m ∈ S then 0 else if m ∈ U_hi then 1 else -1
    let b₁ : R3 → ℝ := fun x => det2D (projXY x - qm₀) (qm₂ - qm₀) / D_mid
    let b₂ : R3 → ℝ := fun x => det2D (qm₁ - qm₀) (projXY x - qm₀) / D_mid
    let lam_S : R3 → ℝ := fun x =>
      ν m₀ * (1 - b₁ x - b₂ x) + ν m₁ * b₁ x + ν m₂ * b₂ x
    have hLamAff : ∀ x y a b, a + b = 1 →
        lam_S (a • x + b • y) = a * lam_S x + b * lam_S y := by
      intro x y a b hab
      have ha : a = 1 - b := by linarith
      rw [ha]
      dsimp only [lam_S, b₁, b₂, det2D, projXY]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Prod.fst_sub, Prod.snd_sub]
      field_simp [hDmid_ne]
      ring
    have hDetSelf2D : ∀ u : ℝ × ℝ, det2D u u = 0 := by
      intro u; dsimp only [det2D]; ring
    have hDetZeroL : ∀ u : ℝ × ℝ, det2D (0 : ℝ × ℝ) u = 0 := by
      intro u; simp [det2D]
    have hDetZeroR : ∀ u : ℝ × ℝ, det2D u (0 : ℝ × ℝ) = 0 := by
      intro u; simp [det2D]
    have hb1_0 : b₁ pm₀ = 0 := by
      change det2D (qm₀ - qm₀) (qm₂ - qm₀) / D_mid = 0
      rw [sub_self, hDetZeroL, zero_div]
    have hb2_0 : b₂ pm₀ = 0 := by
      change det2D (qm₁ - qm₀) (qm₀ - qm₀) / D_mid = 0
      rw [sub_self, hDetZeroR, zero_div]
    have hb1_1 : b₁ pm₁ = 1 := by
      change D_mid / D_mid = 1
      exact div_self hDmid_ne
    have hb2_1 : b₂ pm₁ = 0 := by
      change det2D (qm₁ - qm₀) (qm₁ - qm₀) / D_mid = 0
      rw [hDetSelf2D, zero_div]
    have hb1_2 : b₁ pm₂ = 0 := by
      change det2D (qm₂ - qm₀) (qm₂ - qm₀) / D_mid = 0
      rw [hDetSelf2D, zero_div]
    have hb2_2 : b₂ pm₂ = 1 := by
      change D_mid / D_mid = 1
      exact div_self hDmid_ne
    have hLam0 : lam_S pm₀ = ν m₀ := by
      dsimp only [lam_S]; rw [hb1_0, hb2_0]; ring
    have hLam1 : lam_S pm₁ = ν m₁ := by
      dsimp only [lam_S]; rw [hb1_1, hb2_1]; ring
    have hLam2 : lam_S pm₂ = ν m₂ := by
      dsimp only [lam_S]; rw [hb1_2, hb2_2]; ring
    have hLamMt : ∀ m ∈ M_t, lam_S (pos m) = ν m := by
      intro m hm
      simp only [M_t, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact hLam0
      · exact hLam1
      · exact hLam2

    let B_lam : ℝ := 1 + ∑ v ∈ U_hi ∪ U_lo, |lam_S (pos v)|
    have hSumNn : 0 ≤ ∑ v ∈ U_hi ∪ U_lo, |lam_S (pos v)| :=
      Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have hBlam_pos : 0 < B_lam := by dsimp only [B_lam]; linarith
    have hBlam_ne : B_lam ≠ 0 := ne_of_gt hBlam_pos
    have hδDt_pos : 0 < δ * D_t := mul_pos hδ_pos hDt_pos
    let κ : ℝ := (δ * D_t) / (4 * B_lam)
    have hκ_pos : 0 < κ := div_pos hδDt_pos (by linarith)
    let φ : R3 → ℝ := fun x => ψ_t x + κ * lam_S x

    have hφAff : ∀ x y a b, a + b = 1 → φ (a • x + b • y) = a * φ x + b * φ y := by
      intro x y a b hab
      dsimp only [φ, ψ_t]
      rw [hDetAff _ _ _ x y a b hab, hLamAff x y a b hab]
      ring

    have hPertSmall : ∀ v ∈ U_hi ∪ U_lo, |κ * lam_S (pos v)| < δ * D_t / 4 := by
      intro v hv
      have hle : |lam_S (pos v)| ≤ ∑ w ∈ U_hi ∪ U_lo, |lam_S (pos w)| :=
        Finset.single_le_sum (f := fun w => |lam_S (pos w)|) (fun _ _ => abs_nonneg _) hv
      have hlt : |lam_S (pos v)| < B_lam := by dsimp only [B_lam]; linarith
      rw [abs_mul, abs_of_pos hκ_pos]
      calc κ * |lam_S (pos v)|
          < κ * B_lam := mul_lt_mul_of_pos_left hlt hκ_pos
        _ = δ * D_t / 4 := by dsimp only [κ]; field_simp [hBlam_ne]

    refine ⟨U_hi, U_lo, φ, Or.inr ⟨rfl, rfl⟩, hφAff, hDiffNe, ?_, ?_, ?_⟩
    · intro v hv
      have hv_S : v ∈ S := hv
      have hv_Mt : v ∈ M_t := hSubMt v hv_S
      dsimp only [φ]
      rw [hψ_Mt v hv_Mt, hLamMt v hv_Mt]
      dsimp only [ν]
      simp only [hv_S, ↓reduceIte]; linarith
    · intro v hv
      rcases Finset.mem_sdiff.mp hv with ⟨hv_hi, hv_not_lo⟩
      have hv_not_S : v ∉ S := fun hs => hv_not_lo (Finset.mem_inter.mp hs).2
      by_cases hv_Mt : v ∈ M_t
      · dsimp only [φ]
        rw [hψ_Mt v hv_Mt, hLamMt v hv_Mt]
        dsimp only [ν]
        simp only [hv_not_S, hv_hi, ↓reduceIte]
        linarith
      · have h1 : δ * D_t / 2 < ψ_t (pos v) := hψ_hi_out v hv_hi hv_Mt
        have h2 := (abs_lt.mp (hPertSmall v (Finset.mem_union_left _ hv_hi))).1
        dsimp only [φ]
        linarith
    · intro v hv_lo
      by_cases hv_S : v ∈ S
      · have hv_Mt : v ∈ M_t := hSubMt v hv_S
        dsimp only [φ]
        rw [hψ_Mt v hv_Mt, hLamMt v hv_Mt]
        dsimp only [ν]
        simp only [hv_S, ↓reduceIte]; linarith
      · have hv_not_hi : v ∉ U_hi := fun h_hi => hv_S (Finset.mem_inter.mpr ⟨h_hi, hv_lo⟩)
        by_cases hv_Mt : v ∈ M_t
        · dsimp only [φ]
          rw [hψ_Mt v hv_Mt, hLamMt v hv_Mt]
          dsimp only [ν]
          simp only [hv_S, hv_not_hi, ↓reduceIte]
          linarith
        · have h1 : ψ_t (pos v) < -(δ * D_t / 2) := hψ_lo_out v hv_lo hv_Mt
          have h2 := (abs_lt.mp (hPertSmall v (Finset.mem_union_right _ hv_lo))).2
          dsimp only [φ]
          linarith

  rw [hTriTetsEq]
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    rcases List.mem_append.mp hq with hq_lo | hq_hi
    · exact (hSingleLayer false).1 q hq_lo
    · exact (hSingleLayer true).1 q hq_hi
  · intro q hq
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro _ ⟨v, hv, rfl⟩
    rcases List.mem_append.mp hq with hq_lo | hq_hi
    · rcases hLoVerts q hq_lo v hv with hm | ⟨j, hj_S, _, rfl⟩
      · exact hMtInPrism v hm
      · change pos (bicIdx M_act j ⟨0, by decide⟩) ∈ prismHullAt c_min V_2d M_act slopes δ t
        rw [hPos0 j]
        exact hLiftInPrism δ hδ_pos j hj_S (c_min - 2 * δ) le_rfl (by linarith)
    · rcases (hHiVerts q hq_hi).1 v hv with hm | ⟨j, hj_S, _, rfl⟩
      · exact hMtInPrism v hm
      · change pos (bicIdx M_act j ⟨2, by decide⟩) ∈ prismHullAt c_min V_2d M_act slopes δ t
        rw [hPos2 j]
        exact hLiftInPrism δ hδ_pos j hj_S (c_min + 2 * δ) (by linarith) le_rfl
  · intro q₁ hq₁ q₂ hq₂ hNe
    rcases List.mem_append.mp hq₁ with hq₁_lo | hq₁_hi <;>
      rcases List.mem_append.mp hq₂ with hq₂_lo | hq₂_hi
    · exact (hSingleLayer false).2 q₁ hq₁_lo q₂ hq₂_lo hNe
    · exact hOppLayer q₁ hq₁_lo q₂ hq₂_hi
    · exact hSepSymm pos q₂ q₁ (hOppLayer q₂ hq₂_lo q₁ hq₁_hi)
    · exact (hSingleLayer true).2 q₁ hq₁_hi q₂ hq₂_hi hNe


theorem bicollar_disjoint_and_vertex_sep : ∀ (c_min : ℝ) (V_2d : List (ℝ × ℝ))
      (M_act : Finset (Fin V_2d.length))
      (slopes : Fin V_2d.length → ℝ × ℝ)
      (t₁ t₂ : Fin V_2d.length × Fin V_2d.length × Fin V_2d.length),
      V_2d.Nodup →
      0 < det2D ((eval2DTri V_2d t₁).2.1 - (eval2DTri V_2d t₁).1)
                ((eval2DTri V_2d t₁).2.2 - (eval2DTri V_2d t₁).1) →
      0 < det2D ((eval2DTri V_2d t₂).2.1 - (eval2DTri V_2d t₂).1)
                ((eval2DTri V_2d t₂).2.2 - (eval2DTri V_2d t₂).1) →
      triHull2D (eval2DTri V_2d t₁) ∩ triHull2D (eval2DTri V_2d t₂) =
        convexHull ℝ (({(eval2DTri V_2d t₁).1, (eval2DTri V_2d t₁).2.1, (eval2DTri V_2d t₁).2.2} : Set (ℝ × ℝ)) ∩
                      {(eval2DTri V_2d t₂).1, (eval2DTri V_2d t₂).2.1, (eval2DTri V_2d t₂).2.2}) →
      (t₁.1 ∈ M_act ∨ t₁.2.1 ∈ M_act ∨ t₁.2.2 ∈ M_act) →
      (t₂.1 ∈ M_act ∨ t₂.2.1 ∈ M_act ∨ t₂.2.2 ∈ M_act) →
      (({t₁.1, t₁.2.1, t₁.2.2} : Finset (Fin V_2d.length)) ∩ {t₂.1, t₂.2.1, t₂.2.2}).card ≤ 1 →
      ∃ δ_pair : ℝ, 0 < δ_pair ∧ ∀ δ ∈ Set.Ioo (0 : ℝ) δ_pair,
        ∀ z_mid : Fin V_2d.length → ℝ,
          (∀ i ∈ M_act, z_mid i ∈ Set.Ioo (c_min - δ) (c_min + δ)) →
          (∀ i ∉ M_act, z_mid i = c_min) →
          let pos := bicEval c_min V_2d M_act slopes δ z_mid
          ∀ q₁ ∈ bicollarCombTets V_2d M_act [t₁],
          ∀ q₂ ∈ bicollarCombTets V_2d M_act [t₂],
            HasRelaxedTetSep pos q₁ q₂ :=
by
  intro c_min V_2d M_act slopes t₁ t₂ hNodup hDet₁ hDet₂ hInter _ _ hCardLe1

  
  
  
  have hBicDiv : ∀ {n : ℕ} (M : Finset (Fin n)) (i : Fin n) (ℓ : Fin 3),
      (⟨(bicIdx M i ℓ).val / 3, by omega⟩ : Fin n) = i := by
    intro n M i ℓ
    apply Fin.ext
    simp only [bicIdx]
    split_ifs <;> simp <;> omega

  have hBicMod : ∀ {n : ℕ} (M : Finset (Fin n)) (i : Fin n) (ℓ : Fin 3),
      (bicIdx M i ℓ).val % 3 = if i ∈ M then ℓ.val else 1 := by
    intro n M i ℓ
    simp only [bicIdx]
    split_ifs <;> simp

  have hSwapFinset : ∀ {N : ℕ} (c : Bool) (r : Fin N × Fin N × Fin N × Fin N),
      tetFinset (if c then r else (r.1, r.2.1, r.2.2.2, r.2.2.1)) = tetFinset r := by
    intro N c r
    cases c
    · ext x; simp [tetFinset]; tauto
    · rfl

  have hLevelOne : ∀ {n : ℕ} (M : Finset (Fin n)) (isHi : Bool) (x : Fin n) (ℓ : Fin 3),
      let ℓ_lo : Fin 3 := if isHi then ⟨1, by decide⟩ else ⟨0, by decide⟩
      let ℓ_hi : Fin 3 := if isHi then ⟨2, by decide⟩ else ⟨1, by decide⟩
      (ℓ = ℓ_lo ∨ ℓ = ℓ_hi ∨ ℓ = (⟨1, by decide⟩ : Fin 3)) →
      if isHi then ((bicIdx M x ℓ).val % 3 = 1 ∨ (bicIdx M x ℓ).val % 3 = 2)
      else ((bicIdx M x ℓ).val % 3 = 0 ∨ (bicIdx M x ℓ).val % 3 = 1) := by
    intro n M isHi x ℓ ℓ_lo ℓ_hi hℓ
    rw [hBicMod]
    cases isHi <;>
      simp only [ℓ_lo, ℓ_hi, Bool.false_eq_true, ↓reduceIte] at hℓ ⊢ <;>
      split_ifs <;> rcases hℓ with rfl | rfl | rfl <;> simp

  have hTupleAnatomy : ∀ {n : ℕ} (M S_t : Finset (Fin n)) (isHi : Bool)
      (x₀ x₁ x₂ x₃ : Fin n) (ℓ₀ ℓ₁ ℓ₂ ℓ₃ : Fin 3)
      (q : Fin (3 * n) × Fin (3 * n) × Fin (3 * n) × Fin (3 * n)),
      let ℓ_lo : Fin 3 := if isHi then ⟨1, by decide⟩ else ⟨0, by decide⟩
      let ℓ_hi : Fin 3 := if isHi then ⟨2, by decide⟩ else ⟨1, by decide⟩
      let ℓ_mid : Fin 3 := ⟨1, by decide⟩
      tetFinset q = tetFinset (bicIdx M x₀ ℓ₀, bicIdx M x₁ ℓ₁, bicIdx M x₂ ℓ₂, bicIdx M x₃ ℓ₃) →
      x₀ ∈ S_t → x₁ ∈ S_t → x₂ ∈ S_t → x₃ ∈ S_t →
      (∀ j ∈ S_t, j = x₀ ∨ j = x₁ ∨ j = x₂) →
      (ℓ₀ = ℓ_lo ∨ ℓ₀ = ℓ_hi ∨ ℓ₀ = ℓ_mid) →
      (ℓ₁ = ℓ_lo ∨ ℓ₁ = ℓ_hi ∨ ℓ₁ = ℓ_mid) →
      (ℓ₂ = ℓ_lo ∨ ℓ₂ = ℓ_hi ∨ ℓ₂ = ℓ_mid) →
      (ℓ₃ = ℓ_lo ∨ ℓ₃ = ℓ_hi ∨ ℓ₃ = ℓ_mid) →
      (∀ v ∈ tetFinset q, (⟨v.val / 3, by omega⟩ : Fin n) ∈ S_t) ∧
      (∀ j ∈ S_t, ∃ v ∈ tetFinset q, (⟨v.val / 3, by omega⟩ : Fin n) = j) ∧
      (∀ v ∈ tetFinset q, (⟨v.val / 3, by omega⟩ : Fin n) ∉ M → v.val % 3 = 1) ∧
      ((∀ v ∈ tetFinset q, v.val % 3 = 0 ∨ v.val % 3 = 1) ∨
       (∀ v ∈ tetFinset q, v.val % 3 = 1 ∨ v.val % 3 = 2)) := by
    intro n M S_t isHi x₀ x₁ x₂ x₃ ℓ₀ ℓ₁ ℓ₂ ℓ₃ q ℓ_lo ℓ_hi ℓ_mid
      hq_eq hx₀ hx₁ hx₂ hx₃ hCov hℓ₀ hℓ₁ hℓ₂ hℓ₃
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v hv
      rw [hq_eq] at hv
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> rw [hBicDiv] <;> assumption
    · intro j hj
      rcases hCov j hj with h | h | h
      · rw [h]
        refine ⟨bicIdx M x₀ ℓ₀, ?_, hBicDiv M x₀ ℓ₀⟩
        rw [hq_eq]; simp [tetFinset]
      · rw [h]
        refine ⟨bicIdx M x₁ ℓ₁, ?_, hBicDiv M x₁ ℓ₁⟩
        rw [hq_eq]; simp [tetFinset]
      · rw [h]
        refine ⟨bicIdx M x₂ ℓ₂, ?_, hBicDiv M x₂ ℓ₂⟩
        rw [hq_eq]; simp [tetFinset]
    · intro v hv hNotM
      rw [hq_eq] at hv
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;>
        (rw [hBicDiv] at hNotM; rw [hBicMod, ite_eq_right_iff.mpr (fun h => absurd h hNotM)])
    · cases isHi
      · left
        intro v hv
        rw [hq_eq] at hv
        simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact hLevelOne M false x₀ ℓ₀ hℓ₀
        · exact hLevelOne M false x₁ ℓ₁ hℓ₁
        · exact hLevelOne M false x₂ ℓ₂ hℓ₂
        · exact hLevelOne M false x₃ ℓ₃ hℓ₃
      · right
        intro v hv
        rw [hq_eq] at hv
        simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact hLevelOne M true x₀ ℓ₀ hℓ₀
        · exact hLevelOne M true x₁ ℓ₁ hℓ₁
        · exact hLevelOne M true x₂ ℓ₂ hℓ₂
        · exact hLevelOne M true x₃ ℓ₃ hℓ₃

  have hAnatomy : ∀ (t : Fin V_2d.length × Fin V_2d.length × Fin V_2d.length)
      (q : Fin (3 * V_2d.length) × Fin (3 * V_2d.length) × Fin (3 * V_2d.length) × Fin (3 * V_2d.length)),
      q ∈ bicollarCombTets V_2d M_act [t] →
      let S_t : Finset (Fin V_2d.length) := {t.1, t.2.1, t.2.2}
      (∀ v ∈ tetFinset q, (⟨v.val / 3, by omega⟩ : Fin V_2d.length) ∈ S_t) ∧
      (∀ j ∈ S_t, ∃ v ∈ tetFinset q, (⟨v.val / 3, by omega⟩ : Fin V_2d.length) = j) ∧
      (∀ v ∈ tetFinset q, (⟨v.val / 3, by omega⟩ : Fin V_2d.length) ∉ M_act → v.val % 3 = 1) ∧
      ((∀ v ∈ tetFinset q, v.val % 3 = 0 ∨ v.val % 3 = 1) ∨
       (∀ v ∈ tetFinset q, v.val % 3 = 1 ∨ v.val % 3 = 2)) := by
    intro t q hq
    let n := V_2d.length
    let S_t : Finset (Fin n) := {t.1, t.2.1, t.2.2}
    let inT : Fin n → Bool := fun i => decide (i = t.1 ∨ i = t.2.1 ∨ i = t.2.2)
    let act := (List.finRange n).filter (fun i => inT i && decide (i ∈ M_act))
    let pinch := (List.finRange n).filter (fun i => inT i && decide (i ∉ M_act))
    have hActSub : ∀ x ∈ act, x ∈ S_t := by
      intro x hx
      simp only [act, inT, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hx
      simpa [S_t] using hx.2.1
    have hPinchSub : ∀ x ∈ pinch, x ∈ S_t := by
      intro x hx
      simp only [pinch, inT, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hx
      simpa [S_t] using hx.2.1
    have hStCov : ∀ j ∈ S_t, j ∈ act ∨ j ∈ pinch := by
      intro j hj
      have hj' : j = t.1 ∨ j = t.2.1 ∨ j = t.2.2 := by simpa [S_t] using hj
      by_cases hM : j ∈ M_act
      · left
        simp [act, inT, List.mem_finRange, hj', hM]
      · right
        simp [pinch, inT, List.mem_finRange, hj', hM]
    change q ∈ (([false, true] : List Bool).flatMap fun isHi =>
      let ℓ_lo : Fin 3 := if isHi then ⟨1, by decide⟩ else ⟨0, by decide⟩
      let ℓ_hi : Fin 3 := if isHi then ⟨2, by decide⟩ else ⟨1, by decide⟩
      let d := fun i => bicIdx M_act i ℓ_lo
      let u := fun i => bicIdx M_act i ℓ_hi
      let P := fun p => bicIdx M_act p ⟨1, by decide⟩
      match act, pinch with
      | [i₀, i₁, i₂], [] =>
          let D₂ := det2D (V_2d[i₁.val]'i₁.isLt - V_2d[i₀.val]'i₀.isLt)
                          (V_2d[i₂.val]'i₂.isLt - V_2d[i₀.val]'i₀.isLt)
          let raw := [(d i₀, d i₁, d i₂, u i₂),
                      (d i₀, d i₁, u i₂, u i₁),
                      (d i₀, u i₁, u i₂, u i₀)]
          raw.map fun q =>
            if @decide (0 < D₂) (Classical.propDecidable _) then q else (q.1, q.2.1, q.2.2.2, q.2.2.1)
      | [i₀, i₁], [p₀] =>
          let D₂ := det2D (V_2d[i₀.val]'i₀.isLt - V_2d[p₀.val]'p₀.isLt)
                          (V_2d[i₁.val]'i₁.isLt - V_2d[p₀.val]'p₀.isLt)
          let raw := [(P p₀, d i₀, d i₁, u i₁),
                      (P p₀, d i₀, u i₁, u i₀)]
          raw.map fun q =>
            if @decide (0 < D₂) (Classical.propDecidable _) then q else (q.1, q.2.1, q.2.2.2, q.2.2.1)
      | [i₀], [p₀, p₁] =>
          let D₂ := det2D (V_2d[p₁.val]'p₁.isLt - V_2d[p₀.val]'p₀.isLt)
                          (V_2d[i₀.val]'i₀.isLt - V_2d[p₀.val]'p₀.isLt)
          let q := (P p₀, P p₁, d i₀, u i₀)
          [if @decide (0 < D₂) (Classical.propDecidable _) then q else (q.1, q.2.1, q.2.2.2, q.2.2.1)]
      | _, _ => []) ++ [] at hq
    rw [List.append_nil, List.mem_flatMap] at hq
    rcases hq with ⟨isHi, _, hq_m⟩
    let ℓ_lo : Fin 3 := if isHi then ⟨1, by decide⟩ else ⟨0, by decide⟩
    let ℓ_hi : Fin 3 := if isHi then ⟨2, by decide⟩ else ⟨1, by decide⟩
    let d := fun i => bicIdx M_act i ℓ_lo
    let u := fun i => bicIdx M_act i ℓ_hi
    let P := fun p => bicIdx M_act p ⟨1, by decide⟩
    change q ∈ (match act, pinch with
      | [i₀, i₁, i₂], [] =>
          let D₂ := det2D (V_2d[i₁.val]'i₁.isLt - V_2d[i₀.val]'i₀.isLt)
                          (V_2d[i₂.val]'i₂.isLt - V_2d[i₀.val]'i₀.isLt)
          let raw := [(d i₀, d i₁, d i₂, u i₂),
                      (d i₀, d i₁, u i₂, u i₁),
                      (d i₀, u i₁, u i₂, u i₀)]
          raw.map fun q =>
            if @decide (0 < D₂) (Classical.propDecidable _) then q else (q.1, q.2.1, q.2.2.2, q.2.2.1)
      | [i₀, i₁], [p₀] =>
          let D₂ := det2D (V_2d[i₀.val]'i₀.isLt - V_2d[p₀.val]'p₀.isLt)
                          (V_2d[i₁.val]'i₁.isLt - V_2d[p₀.val]'p₀.isLt)
          let raw := [(P p₀, d i₀, d i₁, u i₁),
                      (P p₀, d i₀, u i₁, u i₀)]
          raw.map fun q =>
            if @decide (0 < D₂) (Classical.propDecidable _) then q else (q.1, q.2.1, q.2.2.2, q.2.2.1)
      | [i₀], [p₀, p₁] =>
          let D₂ := det2D (V_2d[p₁.val]'p₁.isLt - V_2d[p₀.val]'p₀.isLt)
                          (V_2d[i₀.val]'i₀.isLt - V_2d[p₀.val]'p₀.isLt)
          let q := (P p₀, P p₁, d i₀, u i₀)
          [if @decide (0 < D₂) (Classical.propDecidable _) then q else (q.1, q.2.1, q.2.2.2, q.2.2.1)]
      | _, _ => []) at hq_m
    generalize h_act : act = L_act at hq_m
    generalize h_pinch : pinch = L_pinch at hq_m
    split at hq_m
    · rename_i i₀ i₁ i₂
      have hi₀ : i₀ ∈ S_t := hActSub i₀ (by rw [h_act]; simp)
      have hi₁ : i₁ ∈ S_t := hActSub i₁ (by rw [h_act]; simp)
      have hi₂ : i₂ ∈ S_t := hActSub i₂ (by rw [h_act]; simp)
      have hCov : ∀ j ∈ S_t, j = i₀ ∨ j = i₁ ∨ j = i₂ := by
        intro j hj
        have h := hStCov j hj
        rw [h_act, h_pinch] at h
        simpa using h
      simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hq_m
      rcases hq_m with ⟨r, rfl | rfl | rfl, rfl⟩
      · exact hTupleAnatomy M_act S_t isHi i₀ i₁ i₂ i₂ _ _ _ _ _
          (hSwapFinset _ _) hi₀ hi₁ hi₂ hi₂ hCov
          (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inl rfl))
      · exact hTupleAnatomy M_act S_t isHi i₀ i₁ i₂ i₁ _ _ _ _ _
          (hSwapFinset _ _) hi₀ hi₁ hi₂ hi₁ hCov
          (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
      · exact hTupleAnatomy M_act S_t isHi i₀ i₁ i₂ i₀ _ _ _ _ _
          (hSwapFinset _ _) hi₀ hi₁ hi₂ hi₀ hCov
          (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
    · rename_i i₀ i₁ p₀
      have hp₀ : p₀ ∈ S_t := hPinchSub p₀ (by rw [h_pinch]; simp)
      have hi₀ : i₀ ∈ S_t := hActSub i₀ (by rw [h_act]; simp)
      have hi₁ : i₁ ∈ S_t := hActSub i₁ (by rw [h_act]; simp)
      have hCov : ∀ j ∈ S_t, j = p₀ ∨ j = i₀ ∨ j = i₁ := by
        intro j hj
        have h := hStCov j hj
        rw [h_act, h_pinch] at h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        tauto
      simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hq_m
      rcases hq_m with ⟨r, rfl | rfl, rfl⟩
      · exact hTupleAnatomy M_act S_t isHi p₀ i₀ i₁ i₁ _ _ _ _ _
          (hSwapFinset _ _) hp₀ hi₀ hi₁ hi₁ hCov
          (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inl rfl))
      · exact hTupleAnatomy M_act S_t isHi p₀ i₀ i₁ i₀ _ _ _ _ _
          (hSwapFinset _ _) hp₀ hi₀ hi₁ hi₀ hCov
          (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
    · rename_i i₀ p₀ p₁
      have hp₀ : p₀ ∈ S_t := hPinchSub p₀ (by rw [h_pinch]; simp)
      have hp₁ : p₁ ∈ S_t := hPinchSub p₁ (by rw [h_pinch]; simp)
      have hi₀ : i₀ ∈ S_t := hActSub i₀ (by rw [h_act]; simp)
      have hCov : ∀ j ∈ S_t, j = p₀ ∨ j = p₁ ∨ j = i₀ := by
        intro j hj
        have h := hStCov j hj
        rw [h_act, h_pinch] at h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        tauto
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_m
      subst hq_m
      exact hTupleAnatomy M_act S_t isHi p₀ p₁ i₀ i₀ _ _ _ _ _
        (hSwapFinset _ _) hp₀ hp₁ hi₀ hi₀ hCov
        (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl))
    · simp at hq_m

  
  
  
  have hLin2D : ∀ (f : (ℝ × ℝ) →L[ℝ] ℝ) (w : ℝ × ℝ),
      f w = f (1, 0) * w.1 + f (0, 1) * w.2 := by
    intro f w
    have hw : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm w.1, mul_comm w.2]

  have hComb3Mem : ∀ (a b c : ℝ × ℝ) (α β γ : ℝ),
      0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      α • a + β • b + γ • c ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) := by
    intro a b c α β γ hα hβ hγ hsum
    have ha_mem : a ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) :=
      subset_convexHull ℝ _ (by simp)
    have hb_mem : b ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) :=
      subset_convexHull ℝ _ (by simp)
    have hc_mem : c ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) :=
      subset_convexHull ℝ _ (by simp)
    let s : ℝ := β + γ
    have hs_nn : 0 ≤ s := add_nonneg hβ hγ
    rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
    · have hβ0 : β = 0 := by dsimp only [s] at hs0; linarith
      have hγ0 : γ = 0 := by dsimp only [s] at hs0; linarith
      have hα1 : α = 1 := by linarith
      rw [hα1, hβ0, hγ0]
      simpa using ha_mem
    · have hs_ne : s ≠ 0 := ne_of_gt hs_pos
      let m : ℝ × ℝ := (β / s) • b + (γ / s) • c
      have hm_mem : m ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) := by
        refine (convex_convexHull ℝ _) hb_mem hc_mem
          (div_nonneg hβ (le_of_lt hs_pos)) (div_nonneg hγ (le_of_lt hs_pos)) ?_
        dsimp only [s]
        rw [← add_div, div_self hs_ne]
      have hEq : α • a + β • b + γ • c = α • a + s • m := by
        ext <;> simp [m] <;> field_simp [hs_ne] <;> ring
      rw [hEq]
      exact (convex_convexHull ℝ _) ha_mem hm_mem hα (le_of_lt hs_pos) (by dsimp only [s]; linarith)

  have hCycTri2D : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (p_a : ℝ × ℝ),
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
      p_a ∈ ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) →
      ∃ u v : ℝ × ℝ,
        ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) = {p_a, u, v} ∧
        0 < det2D (u - p_a) (v - p_a) := by
    intro T p_a hDet hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨T.2.1, T.2.2, rfl, hDet⟩
    · refine ⟨T.2.2, T.1, ?_, ?_⟩
      · ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      · have hEq : det2D (T.2.2 - T.2.1) (T.1 - T.2.1) = det2D (T.2.1 - T.1) (T.2.2 - T.1) := by
          dsimp [det2D]; ring
        linarith
    · refine ⟨T.1, T.2.1, ?_, ?_⟩
      · ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      · have hEq : det2D (T.1 - T.2.2) (T.2.1 - T.2.2) = det2D (T.2.1 - T.1) (T.2.2 - T.1) := by
          dsimp [det2D]; ring
        linarith

  let T₁ := eval2DTri V_2d t₁
  let T₂ := eval2DTri V_2d t₂
  let V_set₁ : Set (ℝ × ℝ) := {T₁.1, T₁.2.1, T₁.2.2}
  let V_set₂ : Set (ℝ × ℝ) := {T₂.1, T₂.2.1, T₂.2.2}

  have hPlanarDisj : V_set₁ ∩ V_set₂ = ∅ →
      ∃ (c_x c_y τ γ : ℝ), 0 < γ ∧
        (∀ p ∈ V_set₁, γ < c_x * p.1 + c_y * p.2 - τ) ∧
        (∀ q ∈ V_set₂, c_x * q.1 + c_y * q.2 - τ < -γ) := by
    intro hEmpty
    have hDisj : Disjoint (triHull2D T₂) (triHull2D T₁) := by
      rw [Set.disjoint_iff_inter_eq_empty, Set.inter_comm, hInter]
      change convexHull ℝ (V_set₁ ∩ V_set₂) = ∅
      rw [hEmpty, convexHull_empty]
    have hConv₁ : Convex ℝ (triHull2D T₁) := convex_convexHull ℝ V_set₁
    have hConv₂ : Convex ℝ (triHull2D T₂) := convex_convexHull ℝ V_set₂
    have hComp₁ : IsCompact (convexHull ℝ V_set₁) :=
      Set.Finite.isCompact_convexHull ℝ (Set.toFinite V_set₁)
    have hComp₂ : IsCompact (convexHull ℝ V_set₂) :=
      Set.Finite.isCompact_convexHull ℝ (Set.toFinite V_set₂)
    obtain ⟨f, u, v, hfu, huv, hfv⟩ :=
      geometric_hahn_banach_compact_closed hConv₂ hComp₂ hConv₁ hComp₁.isClosed hDisj
    refine ⟨f (1, 0), f (0, 1), (u + v) / 2, (v - u) / 2, by linarith, ?_, ?_⟩
    · intro p hp
      have hfp : v < f p := hfv p (subset_convexHull ℝ V_set₁ hp)
      rw [hLin2D f p] at hfp
      linarith
    · intro q hq
      have hfq : f q < u := hfu q (subset_convexHull ℝ V_set₂ hq)
      rw [hLin2D f q] at hfq
      linarith

  have hPlanarShared : ∀ p_a : ℝ × ℝ, V_set₁ ∩ V_set₂ = {p_a} →
      ∃ (c_x c_y γ : ℝ), 0 < γ ∧
        (∀ p ∈ V_set₁, p ≠ p_a → γ < c_x * (p.1 - p_a.1) + c_y * (p.2 - p_a.2)) ∧
        (∀ q ∈ V_set₂, q ≠ p_a → c_x * (q.1 - p_a.1) + c_y * (q.2 - p_a.2) < -γ) := by
    intro p_a hSingle
    have hp_inter : p_a ∈ V_set₁ ∩ V_set₂ := by rw [hSingle]; exact Set.mem_singleton p_a
    obtain ⟨u₁, v₁, hV₁_eq, hDet_u₁⟩ := hCycTri2D T₁ p_a hDet₁ hp_inter.1
    obtain ⟨u₂, v₂, hV₂_eq, hDet_u₂⟩ := hCycTri2D T₂ p_a hDet₂ hp_inter.2
    let g₀ : ℝ × ℝ := u₁ - p_a
    let g₁ : ℝ × ℝ := v₁ - p_a
    let g₂ : ℝ × ℝ := p_a - u₂
    let g₃ : ℝ × ℝ := p_a - v₂
    let G : Set (ℝ × ℝ) := {g₀, g₁, g₂, g₃}
    let C₄ : Set (ℝ × ℝ) := {z | ∃ w₀ w₁ w₂ w₃ : ℝ,
      0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧ w₀ + w₁ + w₂ + w₃ = 1 ∧
      z = w₀ • g₀ + w₁ • g₁ + w₂ • g₂ + w₃ • g₃}
    have hSubC₄ : G ⊆ C₄ := by
      intro z hz
      simp only [G, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact ⟨1, 0, 0, 0, zero_le_one, le_rfl, le_rfl, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, 0, le_rfl, zero_le_one, le_rfl, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, 0, le_rfl, le_rfl, zero_le_one, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 0, 0, 1, le_rfl, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩
    have hConvC₄ : Convex ℝ C₄ := by
      rintro x ⟨a₀, a₁, a₂, a₃, ha₀, ha₁, ha₂, ha₃, ha_sum, rfl⟩
             y ⟨b₀, b₁, b₂, b₃, hb₀, hb₁, hb₂, hb₃, hb_sum, rfl⟩ α β hα hβ hαβ
      refine ⟨α * a₀ + β * b₀, α * a₁ + β * b₁, α * a₂ + β * b₂, α * a₃ + β * b₃,
        by positivity, by positivity, by positivity, by positivity, ?_, ?_⟩
      · linear_combination α * ha_sum + β * hb_sum + hαβ
      · ext <;> simp <;> ring
    have hHullSubC₄ : convexHull ℝ G ⊆ C₄ := convexHull_min hSubC₄ hConvC₄
    have hZeroNotMem : ((0 : ℝ), (0 : ℝ)) ∉ convexHull ℝ G := by
      intro h0_mem
      obtain ⟨w₀, w₁, w₂, w₃, hw₀, hw₁, hw₂, hw₃, hw_sum, h0_eq⟩ := hHullSubC₄ h0_mem
      let q_star : ℝ × ℝ := (w₂ + w₃) • p_a + w₀ • u₁ + w₁ • v₁
      have hq_eq₂ : q_star = (w₀ + w₁) • p_a + w₂ • u₂ + w₃ • v₂ := by
        have h0_1 : (0 : ℝ) = (w₀ • g₀ + w₁ • g₁ + w₂ • g₂ + w₃ • g₃).1 :=
          congrArg Prod.fst h0_eq
        have h0_2 : (0 : ℝ) = (w₀ • g₀ + w₁ • g₁ + w₂ • g₂ + w₃ • g₃).2 :=
          congrArg Prod.snd h0_eq
        simp [g₀, g₁, g₂, g₃] at h0_1 h0_2
        ext
        · simp [q_star]; linarith
        · simp [q_star]; linarith
      have hq_in₁ : q_star ∈ triHull2D T₁ := by
        change q_star ∈ convexHull ℝ {T₁.1, T₁.2.1, T₁.2.2}
        rw [hV₁_eq]
        exact hComb3Mem p_a u₁ v₁ (w₂ + w₃) w₀ w₁ (add_nonneg hw₂ hw₃) hw₀ hw₁ (by linarith)
      have hq_in₂ : q_star ∈ triHull2D T₂ := by
        change q_star ∈ convexHull ℝ {T₂.1, T₂.2.1, T₂.2.2}
        rw [hV₂_eq, hq_eq₂]
        exact hComb3Mem p_a u₂ v₂ (w₀ + w₁) w₂ w₃ (add_nonneg hw₀ hw₁) hw₂ hw₃ (by linarith)
      have hq_inter : q_star ∈ triHull2D T₁ ∩ triHull2D T₂ := ⟨hq_in₁, hq_in₂⟩
      rw [hInter] at hq_inter
      change q_star ∈ convexHull ℝ (V_set₁ ∩ V_set₂) at hq_inter
      rw [hSingle, convexHull_singleton, Set.mem_singleton_iff] at hq_inter
      have hComb₁ : w₀ • (u₁ - p_a) + w₁ • (v₁ - p_a) = (0, 0) := by
        have h1 := congrArg Prod.fst hq_inter
        have h2 := congrArg Prod.snd hq_inter
        simp [q_star] at h1 h2
        ext
        · simp; linear_combination h1 - p_a.1 * hw_sum
        · simp; linear_combination h2 - p_a.2 * hw_sum
      have hComb₂ : w₂ • (u₂ - p_a) + w₃ • (v₂ - p_a) = (0, 0) := by
        have hq_eq₂' : (w₀ + w₁) • p_a + w₂ • u₂ + w₃ • v₂ = p_a := hq_eq₂.symm.trans hq_inter
        have h1 := congrArg Prod.fst hq_eq₂'
        have h2 := congrArg Prod.snd hq_eq₂'
        simp at h1 h2
        ext
        · simp; linear_combination h1 - p_a.1 * hw_sum
        · simp; linear_combination h2 - p_a.2 * hw_sum
      have hDetId : ∀ (s t : ℝ) (d e : ℝ × ℝ),
          (s + t) * det2D d e = det2D (s • d + t • e) (e - d) := by
        intro s t d e
        dsimp [det2D]
        ring
      have hw01_det : (w₀ + w₁) * det2D (u₁ - p_a) (v₁ - p_a) = 0 := by
        rw [hDetId w₀ w₁ (u₁ - p_a) (v₁ - p_a), hComb₁]
        simp [det2D]
      have hw23_det : (w₂ + w₃) * det2D (u₂ - p_a) (v₂ - p_a) = 0 := by
        rw [hDetId w₂ w₃ (u₂ - p_a) (v₂ - p_a), hComb₂]
        simp [det2D]
      have hw01_zero : w₀ + w₁ = 0 :=
        (mul_eq_zero.mp hw01_det).resolve_right (ne_of_gt hDet_u₁)
      have hw23_zero : w₂ + w₃ = 0 :=
        (mul_eq_zero.mp hw23_det).resolve_right (ne_of_gt hDet_u₂)
      linarith
    have hCompG : IsCompact (convexHull ℝ G) :=
      Set.Finite.isCompact_convexHull ℝ (Set.toFinite G)
    obtain ⟨f₀, u₀, hf₀_lt, hu₀_lt⟩ :=
      geometric_hahn_banach_closed_point (convex_convexHull ℝ G) hCompG.isClosed hZeroNotMem
    have hf₀_zero : f₀ (0, 0) = 0 := f₀.map_zero
    rw [hf₀_zero] at hu₀_lt
    refine ⟨-f₀ (1, 0), -f₀ (0, 1), -u₀, by linarith, ?_, ?_⟩
    · intro p hp hp_ne
      dsimp only [V_set₁] at hp
      rw [hV₁_eq] at hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      have hpG : p - p_a ∈ G := by
        rcases hp with rfl | rfl | rfl
        · exact absurd rfl hp_ne
        · simp [G, g₀]
        · simp [G, g₁]
      have hlt : f₀ (p - p_a) < u₀ := hf₀_lt (p - p_a) (subset_convexHull ℝ G hpG)
      rw [hLin2D f₀ (p - p_a)] at hlt
      simp only [Prod.fst_sub, Prod.snd_sub] at hlt
      linarith
    · intro q hq hq_ne
      dsimp only [V_set₂] at hq
      rw [hV₂_eq] at hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      have hqG : p_a - q ∈ G := by
        rcases hq with rfl | rfl | rfl
        · exact absurd rfl hq_ne
        · simp [G, g₂]
        · simp [G, g₃]
      have hlt : f₀ (p_a - q) < u₀ := hf₀_lt (p_a - q) (subset_convexHull ℝ G hqG)
      rw [hLin2D f₀ (p_a - q)] at hlt
      simp only [Prod.fst_sub, Prod.snd_sub] at hlt
      linarith

  
  
  
  have hFin3Sep : ∀ (z : Fin 3 → ℝ) (A₁ A₂ : Finset (Fin 3)),
      z 0 < z 1 → z 1 < z 2 →
      A₁.Nonempty → A₂.Nonempty →
      ¬ ((0 : Fin 3) ∈ A₁ ∧ (2 : Fin 3) ∈ A₁) →
      ¬ ((0 : Fin 3) ∈ A₂ ∧ (2 : Fin 3) ∈ A₂) →
      ∃ α β : ℝ,
        (∀ ℓ ∈ A₁ ∩ A₂, α * z ℓ + β = 0) ∧
        (∀ ℓ ∈ A₁ \ A₂, 0 < α * z ℓ + β) ∧
        (∀ ℓ ∈ A₂ \ A₁, α * z ℓ + β < 0) := by
    intro z A₁ A₂ hz01 hz12 hNe₁ hNe₂ hNo₁ hNo₂
    have hMemOr : ∀ A : Finset (Fin 3), A.Nonempty →
        (0 : Fin 3) ∈ A ∨ (1 : Fin 3) ∈ A ∨ (2 : Fin 3) ∈ A := by
      rintro A ⟨x, hx⟩
      fin_cases x <;> tauto
    have hExt3 : ∀ A B : Finset (Fin 3),
        ((0 : Fin 3) ∈ A ↔ (0 : Fin 3) ∈ B) →
        ((1 : Fin 3) ∈ A ↔ (1 : Fin 3) ∈ B) →
        ((2 : Fin 3) ∈ A ↔ (2 : Fin 3) ∈ B) → A = B := by
      intro A B h0 h1 h2
      ext x
      fin_cases x <;> assumption
    have hBuildSep : ∀ (α β : ℝ),
        ((0 : Fin 3) ∈ A₁ → (0 : Fin 3) ∈ A₂ → α * z 0 + β = 0) →
        ((1 : Fin 3) ∈ A₁ → (1 : Fin 3) ∈ A₂ → α * z 1 + β = 0) →
        ((2 : Fin 3) ∈ A₁ → (2 : Fin 3) ∈ A₂ → α * z 2 + β = 0) →
        ((0 : Fin 3) ∈ A₁ → (0 : Fin 3) ∉ A₂ → 0 < α * z 0 + β) →
        ((1 : Fin 3) ∈ A₁ → (1 : Fin 3) ∉ A₂ → 0 < α * z 1 + β) →
        ((2 : Fin 3) ∈ A₁ → (2 : Fin 3) ∉ A₂ → 0 < α * z 2 + β) →
        ((0 : Fin 3) ∉ A₁ → (0 : Fin 3) ∈ A₂ → α * z 0 + β < 0) →
        ((1 : Fin 3) ∉ A₁ → (1 : Fin 3) ∈ A₂ → α * z 1 + β < 0) →
        ((2 : Fin 3) ∉ A₁ → (2 : Fin 3) ∈ A₂ → α * z 2 + β < 0) →
        (∀ ℓ ∈ A₁ ∩ A₂, α * z ℓ + β = 0) ∧
        (∀ ℓ ∈ A₁ \ A₂, 0 < α * z ℓ + β) ∧
        (∀ ℓ ∈ A₂ \ A₁, α * z ℓ + β < 0) := by
      intro α β h00 h11 h22 hp0 hp1 hp2 hn0 hn1 hn2
      refine ⟨?_, ?_, ?_⟩
      · intro ℓ hℓ
        rcases Finset.mem_inter.mp hℓ with ⟨h1, h2⟩
        fin_cases ℓ
        · exact h00 h1 h2
        · exact h11 h1 h2
        · exact h22 h1 h2
      · intro ℓ hℓ
        rcases Finset.mem_sdiff.mp hℓ with ⟨h1, h2⟩
        fin_cases ℓ
        · exact hp0 h1 h2
        · exact hp1 h1 h2
        · exact hp2 h1 h2
      · intro ℓ hℓ
        rcases Finset.mem_sdiff.mp hℓ with ⟨h2, h1⟩
        fin_cases ℓ
        · exact hn0 h1 h2
        · exact hn1 h1 h2
        · exact hn2 h1 h2
    by_cases hEq : A₁ = A₂
    · subst hEq
      refine ⟨0, 0, ?_, ?_, ?_⟩ <;> simp
    · by_cases h0Both : (0 : Fin 3) ∈ A₁ ∧ (0 : Fin 3) ∈ A₂
      · rcases h0Both with ⟨h0_1, h0_2⟩
        have h2_1 : (2 : Fin 3) ∉ A₁ := fun h => hNo₁ ⟨h0_1, h⟩
        have h2_2 : (2 : Fin 3) ∉ A₂ := fun h => hNo₂ ⟨h0_2, h⟩
        by_cases h1_1 : (1 : Fin 3) ∈ A₁
        · have h1_2 : (1 : Fin 3) ∉ A₂ := fun h =>
            hEq (hExt3 A₁ A₂ ⟨fun _ => h0_2, fun _ => h0_1⟩ ⟨fun _ => h, fun _ => h1_1⟩
              ⟨fun h' => absurd h' h2_1, fun h' => absurd h' h2_2⟩)
          refine ⟨1, -z 0, hBuildSep 1 (-z 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
            (intro _ _; first | contradiction | linarith)
        · have h1_2 : (1 : Fin 3) ∈ A₂ := by
            by_contra h
            exact hEq (hExt3 A₁ A₂ ⟨fun _ => h0_2, fun _ => h0_1⟩
              ⟨fun h' => absurd h' h1_1, fun h' => absurd h' h⟩
              ⟨fun h' => absurd h' h2_1, fun h' => absurd h' h2_2⟩)
          refine ⟨-1, z 0, hBuildSep (-1) (z 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
            (intro _ _; first | contradiction | linarith)
      · by_cases h2Both : (2 : Fin 3) ∈ A₁ ∧ (2 : Fin 3) ∈ A₂
        · rcases h2Both with ⟨h2_1, h2_2⟩
          have h0_1 : (0 : Fin 3) ∉ A₁ := fun h => hNo₁ ⟨h, h2_1⟩
          have h0_2 : (0 : Fin 3) ∉ A₂ := fun h => hNo₂ ⟨h, h2_2⟩
          by_cases h1_1 : (1 : Fin 3) ∈ A₁
          · have h1_2 : (1 : Fin 3) ∉ A₂ := fun h =>
              hEq (hExt3 A₁ A₂ ⟨fun h' => absurd h' h0_1, fun h' => absurd h' h0_2⟩
                ⟨fun _ => h, fun _ => h1_1⟩ ⟨fun _ => h2_2, fun _ => h2_1⟩)
            refine ⟨-1, z 2, hBuildSep (-1) (z 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
              (intro _ _; first | contradiction | linarith)
          · have h1_2 : (1 : Fin 3) ∈ A₂ := by
              by_contra h
              exact hEq (hExt3 A₁ A₂ ⟨fun h' => absurd h' h0_1, fun h' => absurd h' h0_2⟩
                ⟨fun h' => absurd h' h1_1, fun h' => absurd h' h⟩
                ⟨fun _ => h2_2, fun _ => h2_1⟩)
            refine ⟨1, -z 2, hBuildSep 1 (-z 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
              (intro _ _; first | contradiction | linarith)
        · by_cases h1Both : (1 : Fin 3) ∈ A₁ ∧ (1 : Fin 3) ∈ A₂
          · rcases h1Both with ⟨h1_1, h1_2⟩
            by_cases hSide : (0 : Fin 3) ∈ A₁ ∨ (2 : Fin 3) ∈ A₂
            · have h2_1 : (2 : Fin 3) ∉ A₁ := by
                rcases hSide with h0_1 | h2_2
                · exact fun h => hNo₁ ⟨h0_1, h⟩
                · exact fun h => h2Both ⟨h, h2_2⟩
              have h0_2 : (0 : Fin 3) ∉ A₂ := by
                rcases hSide with h0_1 | h2_2
                · exact fun h => h0Both ⟨h0_1, h⟩
                · exact fun h => hNo₂ ⟨h, h2_2⟩
              refine ⟨-1, z 1, hBuildSep (-1) (z 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
                (intro _ _; first | contradiction | linarith)
            · rcases not_or.mp hSide with ⟨h0_1, h2_2⟩
              refine ⟨1, -z 1, hBuildSep 1 (-z 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
                (intro _ _; first | contradiction | linarith)
          · by_cases h0_1 : (0 : Fin 3) ∈ A₁
            · have h2_1 : (2 : Fin 3) ∉ A₁ := fun h => hNo₁ ⟨h0_1, h⟩
              have h0_2 : (0 : Fin 3) ∉ A₂ := fun h => h0Both ⟨h0_1, h⟩
              by_cases h1_1 : (1 : Fin 3) ∈ A₁
              · have h1_2 : (1 : Fin 3) ∉ A₂ := fun h => h1Both ⟨h1_1, h⟩
                refine ⟨-1, (z 1 + z 2) / 2, hBuildSep (-1) ((z 1 + z 2) / 2)
                  ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
                  (intro _ _; first | contradiction | linarith)
              · refine ⟨-1, (z 0 + z 1) / 2, hBuildSep (-1) ((z 0 + z 1) / 2)
                  ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
                  (intro _ _; first | contradiction | linarith)
            · by_cases h0_2 : (0 : Fin 3) ∈ A₂
              · have h2_2 : (2 : Fin 3) ∉ A₂ := fun h => hNo₂ ⟨h0_2, h⟩
                by_cases h1_2 : (1 : Fin 3) ∈ A₂
                · have h1_1 : (1 : Fin 3) ∉ A₁ := fun h => h1Both ⟨h, h1_2⟩
                  refine ⟨1, -(z 1 + z 2) / 2, hBuildSep 1 (-(z 1 + z 2) / 2)
                    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
                    (intro _ _; first | contradiction | linarith)
                · refine ⟨1, -(z 0 + z 1) / 2, hBuildSep 1 (-(z 0 + z 1) / 2)
                    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
                    (intro _ _; first | contradiction | linarith)
              · by_cases h1_1 : (1 : Fin 3) ∈ A₁
                · have h1_2 : (1 : Fin 3) ∉ A₂ := fun h => h1Both ⟨h1_1, h⟩
                  have h2_2 : (2 : Fin 3) ∈ A₂ := by
                    rcases hMemOr A₂ hNe₂ with h | h | h
                    · exact absurd h h0_2
                    · exact absurd h h1_2
                    · exact h
                  have h2_1 : (2 : Fin 3) ∉ A₁ := fun h => h2Both ⟨h, h2_2⟩
                  refine ⟨-1, (z 1 + z 2) / 2, hBuildSep (-1) ((z 1 + z 2) / 2)
                    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
                    (intro _ _; first | contradiction | linarith)
                · have h2_1 : (2 : Fin 3) ∈ A₁ := by
                    rcases hMemOr A₁ hNe₁ with h | h | h
                    · exact absurd h h0_1
                    · exact absurd h h1_1
                    · exact h
                  have h2_2 : (2 : Fin 3) ∉ A₂ := fun h => h2Both ⟨h2_1, h⟩
                  refine ⟨1, -(z 1 + z 2) / 2, hBuildSep 1 (-(z 1 + z 2) / 2)
                    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
                    (intro _ _; first | contradiction | linarith)

  
  
  
  let n := V_2d.length
  let S₁ : Finset (Fin n) := {t₁.1, t₁.2.1, t₁.2.2}
  let S₂ : Finset (Fin n) := {t₂.1, t₂.2.1, t₂.2.2}
  let I₂ : Finset (Fin n) := S₁ ∩ S₂

  
  have ht₁_ne : t₁.1 ≠ t₁.2.1 := by
    intro hEq
    have hPtEq : T₁.2.1 = T₁.1 :=
      congrArg (fun idx : Fin n => V_2d[idx.val]'idx.isLt) hEq.symm
    change 0 < det2D (T₁.2.1 - T₁.1) (T₁.2.2 - T₁.1) at hDet₁
    rw [hPtEq, sub_self] at hDet₁
    simp [det2D] at hDet₁
  have hExOutS₂ : ∃ j_star ∈ S₁, j_star ∉ S₂ := by
    by_cases h1 : t₁.1 ∈ S₂
    · refine ⟨t₁.2.1, by simp [S₁], ?_⟩
      intro h2
      have hm1 : t₁.1 ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Finset (Fin n)) ∩ {t₂.1, t₂.2.1, t₂.2.2} :=
        Finset.mem_inter.mpr ⟨by simp, h1⟩
      have hm2 : t₁.2.1 ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Finset (Fin n)) ∩ {t₂.1, t₂.2.1, t₂.2.2} :=
        Finset.mem_inter.mpr ⟨by simp, h2⟩
      exact ht₁_ne (Finset.card_le_one.mp hCardLe1 t₁.1 hm1 t₁.2.1 hm2)
    · exact ⟨t₁.1, by simp [S₁], h1⟩

  have hDiffNonempty : ∀ q₁ ∈ bicollarCombTets V_2d M_act [t₁],
      ∀ q₂ ∈ bicollarCombTets V_2d M_act [t₂],
        (tetFinset q₁ \ tetFinset q₂).Nonempty := by
    intro q₁ hq₁ q₂ hq₂
    obtain ⟨j_star, hj_S₁, hj_not_S₂⟩ := hExOutS₂
    obtain ⟨v_star, hv_q₁, hv_proj⟩ := (hAnatomy t₁ q₁ hq₁).2.1 j_star hj_S₁
    refine ⟨v_star, Finset.mem_sdiff.mpr ⟨hv_q₁, ?_⟩⟩
    intro hv_q₂
    have hv_in_S₂ := (hAnatomy t₂ q₂ hq₂).1 v_star hv_q₂
    rw [hv_proj] at hv_in_S₂
    exact hj_not_S₂ hv_in_S₂

  
  let s_tilde : Fin n → ℝ × ℝ := fun j => if j ∈ M_act then slopes j else (0, 0)
  let S_bound : ℝ := 1 + ∑ j : Fin n, (|(slopes j).1| + |(slopes j).2|)
  have hS_bound_pos : 0 < S_bound := by
    have hSum_nn : 0 ≤ ∑ j : Fin n, (|(slopes j).1| + |(slopes j).2|) :=
      Finset.sum_nonneg (fun j _ => by positivity)
    dsimp only [S_bound]
    linarith
  have hSlopeLe : ∀ j : Fin n, |(s_tilde j).1| + |(s_tilde j).2| ≤ S_bound := by
    intro j
    dsimp only [s_tilde]
    split_ifs with hj
    · have hSingle : |(slopes j).1| + |(slopes j).2| ≤
          ∑ i : Fin n, (|(slopes i).1| + |(slopes i).2|) :=
        Finset.single_le_sum (f := fun i : Fin n => |(slopes i).1| + |(slopes i).2|)
          (fun i _ => by positivity) (Finset.mem_univ j)
      dsimp only [S_bound]
      linarith
    · simp only [abs_zero, add_zero]
      exact le_of_lt hS_bound_pos

  have hLiftCoords : ∀ (j : Fin n) (z_val : ℝ),
      let pt := liftPtAtZ c_min V_2d M_act slopes j z_val
      pt 0 = (V_2d[j.val]'j.isLt).1 + (pt 2 - c_min) * (s_tilde j).1 ∧
      pt 1 = (V_2d[j.val]'j.isLt).2 + (pt 2 - c_min) * (s_tilde j).2 ∧
      pt 2 = (if j ∈ M_act then z_val else c_min) := by
    intro j z_val
    dsimp only [liftPtAtZ, s_tilde, embedXYAtZ]
    split_ifs with hj
    · exact ⟨rfl, rfl, rfl⟩
    · refine ⟨?_, ?_, rfl⟩ <;> (dsimp [BraidClosure.mkR3]; ring)

  have hBicEvalCoords : ∀ (δ : ℝ), 0 < δ →
      ∀ (z_mid : Fin n → ℝ),
        (∀ i ∈ M_act, z_mid i ∈ Set.Ioo (c_min - δ) (c_min + δ)) →
        ∀ (v : Fin (3 * n)),
          let pos := bicEval c_min V_2d M_act slopes δ z_mid
          let j : Fin n := ⟨v.val / 3, by omega⟩
          (pos v) 0 = (V_2d[j.val]'j.isLt).1 + ((pos v) 2 - c_min) * (s_tilde j).1 ∧
          (pos v) 1 = (V_2d[j.val]'j.isLt).2 + ((pos v) 2 - c_min) * (s_tilde j).2 ∧
          |(pos v) 2 - c_min| ≤ 2 * δ := by
    intro δ hδ_pos z_mid hz_act v
    let j : Fin n := ⟨v.val / 3, by omega⟩
    let r : ℕ := v.val % 3
    let z_of_v : ℝ :=
      if j ∈ M_act then
        if r = 0 then c_min - 2 * δ else if r = 1 then z_mid j else c_min + 2 * δ
      else c_min
    have hEqLift : bicEval c_min V_2d M_act slopes δ z_mid v =
        liftPtAtZ c_min V_2d M_act slopes j z_of_v := by
      dsimp only [bicEval, j, r, z_of_v]
      split_ifs <;> rfl
    obtain ⟨h0, h1, h2⟩ := hLiftCoords j z_of_v
    dsimp only
    rw [hEqLift]
    refine ⟨h0, h1, ?_⟩
    rw [h2]
    dsimp only [z_of_v]
    by_cases hj : j ∈ M_act
    · simp only [hj, ↓reduceIte]
      split_ifs with hr0 hr1
      · exact abs_le.mpr ⟨by linarith, by linarith⟩
      · rcases hz_act j hj with ⟨hlo, hhi⟩
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · exact abs_le.mpr ⟨by linarith, by linarith⟩
    · simp only [hj, ↓reduceIte, sub_self, abs_zero]
      linarith

  have hLinPerturb : ∀ (c_x c_y dx dy t B_t B_s : ℝ),
      |t| ≤ B_t → 0 ≤ B_s → |dx| + |dy| ≤ B_s →
      |t * (c_x * dx + c_y * dy)| ≤ B_t * (|c_x| + |c_y| + 1) * B_s := by
    intro c_x c_y dx dy t B_t B_s ht hBs hd
    have ht_nn : 0 ≤ B_t := le_trans (abs_nonneg t) ht
    have hCf_nn : 0 ≤ |c_x| + |c_y| + 1 := by positivity
    have h1 : |c_x * dx + c_y * dy| ≤ (|c_x| + |c_y| + 1) * (|dx| + |dy|) := by
      calc |c_x * dx + c_y * dy|
          ≤ |c_x * dx| + |c_y * dy| := abs_add_le _ _
        _ = |c_x| * |dx| + |c_y| * |dy| := by rw [abs_mul, abs_mul]
        _ ≤ (|c_x| + |c_y| + 1) * (|dx| + |dy|) := by
            have := abs_nonneg c_x; have := abs_nonneg c_y
            have := abs_nonneg dx; have := abs_nonneg dy
            nlinarith
    calc |t * (c_x * dx + c_y * dy)|
        = |t| * |c_x * dx + c_y * dy| := abs_mul _ _
      _ ≤ B_t * ((|c_x| + |c_y| + 1) * (|dx| + |dy|)) :=
          mul_le_mul ht h1 (abs_nonneg _) ht_nn
      _ ≤ B_t * ((|c_x| + |c_y| + 1) * B_s) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hCf_nn) ht_nn
      _ = B_t * (|c_x| + |c_y| + 1) * B_s := by ring

  
  have hVInj : ∀ i j : Fin n, V_2d[i.val]'i.isLt = V_2d[j.val]'j.isLt → i = j := by
    intro i j hEq
    exact Fin.ext ((hNodup.getElem_inj_iff).mp hEq)
  have hMemV₁ : ∀ p : ℝ × ℝ, p ∈ V_set₁ ↔ ∃ i ∈ S₁, V_2d[i.val]'i.isLt = p := by
    intro p
    simp only [V_set₁, T₁, eval2DTri, S₁, Set.mem_insert_iff, Set.mem_singleton_iff,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨t₁.1, Or.inl rfl, rfl⟩
      · exact ⟨t₁.2.1, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨t₁.2.2, Or.inr (Or.inr rfl), rfl⟩
    · rintro ⟨i, rfl | rfl | rfl, rfl⟩ <;> simp
  have hMemV₂ : ∀ p : ℝ × ℝ, p ∈ V_set₂ ↔ ∃ i ∈ S₂, V_2d[i.val]'i.isLt = p := by
    intro p
    simp only [V_set₂, T₂, eval2DTri, S₂, Set.mem_insert_iff, Set.mem_singleton_iff,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨t₂.1, Or.inl rfl, rfl⟩
      · exact ⟨t₂.2.1, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨t₂.2.2, Or.inr (Or.inr rfl), rfl⟩
    · rintro ⟨i, rfl | rfl | rfl, rfl⟩ <;> simp
  have hInterVset : ∀ p : ℝ × ℝ,
      p ∈ V_set₁ ∩ V_set₂ ↔ ∃ i ∈ I₂, V_2d[i.val]'i.isLt = p := by
    intro p
    constructor
    · rintro ⟨hp₁, hp₂⟩
      obtain ⟨i₁, hi₁, rfl⟩ := (hMemV₁ p).mp hp₁
      obtain ⟨i₂, hi₂, hEq⟩ := (hMemV₂ _).mp hp₂
      have hij : i₁ = i₂ := hVInj i₁ i₂ hEq.symm
      subst hij
      exact ⟨i₁, Finset.mem_inter.mpr ⟨hi₁, hi₂⟩, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Finset.mem_inter.mp hi with ⟨hi₁, hi₂⟩
      exact ⟨(hMemV₁ _).mpr ⟨i, hi₁, rfl⟩, (hMemV₂ _).mpr ⟨i, hi₂, rfl⟩⟩

  
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hCardLe1 with hCard0 | hCard1
  · 
    
    
    have hI₂_empty : I₂ = ∅ := Finset.card_eq_zero.mp hCard0
    have hVInterEmpty : V_set₁ ∩ V_set₂ = ∅ := by
      ext p
      rw [hInterVset]
      simp [hI₂_empty]
    obtain ⟨c_x, c_y, τ, γ, hγ_pos, hSep₁, hSep₂⟩ := hPlanarDisj hVInterEmpty
    let C_f : ℝ := |c_x| + |c_y| + 1
    have hCf_pos : 0 < C_f := by dsimp only [C_f]; positivity
    let δ_pair : ℝ := γ / (8 * C_f * S_bound)
    have hDen_pos : 0 < 8 * C_f * S_bound := by positivity
    refine ⟨δ_pair, div_pos hγ_pos hDen_pos, ?_⟩
    intro δ hδ z_mid hz_act _
    have hδ_pos : 0 < δ := hδ.1
    have hδ_lt : δ < δ_pair := hδ.2
    have hMargin : 2 * δ * C_f * S_bound < γ / 4 := by
      have hmul : δ * (8 * C_f * S_bound) < δ_pair * (8 * C_f * S_bound) :=
        mul_lt_mul_of_pos_right hδ_lt hDen_pos
      have hrhs : δ_pair * (8 * C_f * S_bound) = γ :=
        div_mul_cancel₀ γ (ne_of_gt hDen_pos)
      linarith
    intro pos q₁ hq₁ q₂ hq₂
    let φ : R3 → ℝ := fun x => c_x * x 0 + c_y * x 1 - τ
    refine ⟨tetFinset q₁, tetFinset q₂, φ, Or.inl ⟨rfl, rfl⟩, ?_,
      hDiffNonempty q₁ hq₁ q₂ hq₂, ?_, ?_, ?_⟩
    · intro x y a b hab
      have ha : a = 1 - b := by linarith
      change c_x * (a * x 0 + b * y 0) + c_y * (a * x 1 + b * y 1) - τ =
        a * (c_x * x 0 + c_y * x 1 - τ) + b * (c_x * y 0 + c_y * y 1 - τ)
      rw [ha]
      ring
    · intro v hv
      rcases Finset.mem_inter.mp hv with ⟨hv₁, hv₂⟩
      have hj₁ := (hAnatomy t₁ q₁ hq₁).1 v hv₁
      have hj₂ := (hAnatomy t₂ q₂ hq₂).1 v hv₂
      have hj_I₂ : (⟨v.val / 3, by omega⟩ : Fin n) ∈ I₂ := Finset.mem_inter.mpr ⟨hj₁, hj₂⟩
      rw [hI₂_empty] at hj_I₂
      simp at hj_I₂
    · intro v hv
      have hv₁ : v ∈ tetFinset q₁ := (Finset.mem_sdiff.mp hv).1
      let j : Fin n := ⟨v.val / 3, by omega⟩
      have hj₁ : j ∈ S₁ := (hAnatomy t₁ q₁ hq₁).1 v hv₁
      have hp_mem : V_2d[j.val]'j.isLt ∈ V_set₁ := (hMemV₁ _).mpr ⟨j, hj₁, rfl⟩
      have hBase := hSep₁ _ hp_mem
      obtain ⟨h0, h1, hz_le⟩ := hBicEvalCoords δ hδ_pos z_mid hz_act v
      have hDiffEq : φ (pos v) - (c_x * (V_2d[j.val]'j.isLt).1 + c_y * (V_2d[j.val]'j.isLt).2 - τ) =
          ((pos v) 2 - c_min) * (c_x * (s_tilde j).1 + c_y * (s_tilde j).2) := by
        dsimp only [φ, pos]
        rw [h0, h1]
        ring
      have hErrLe : |φ (pos v) - (c_x * (V_2d[j.val]'j.isLt).1 + c_y * (V_2d[j.val]'j.isLt).2 - τ)| ≤
          2 * δ * C_f * S_bound := by
        rw [hDiffEq]
        exact hLinPerturb c_x c_y (s_tilde j).1 (s_tilde j).2 ((pos v) 2 - c_min)
          (2 * δ) S_bound hz_le (le_of_lt hS_bound_pos) (hSlopeLe j)
      have hLo := (abs_le.mp hErrLe).1
      linarith
    · intro v hv₂
      let j : Fin n := ⟨v.val / 3, by omega⟩
      have hj₂ : j ∈ S₂ := (hAnatomy t₂ q₂ hq₂).1 v hv₂
      have hq_mem : V_2d[j.val]'j.isLt ∈ V_set₂ := (hMemV₂ _).mpr ⟨j, hj₂, rfl⟩
      have hBase := hSep₂ _ hq_mem
      obtain ⟨h0, h1, hz_le⟩ := hBicEvalCoords δ hδ_pos z_mid hz_act v
      have hDiffEq : φ (pos v) - (c_x * (V_2d[j.val]'j.isLt).1 + c_y * (V_2d[j.val]'j.isLt).2 - τ) =
          ((pos v) 2 - c_min) * (c_x * (s_tilde j).1 + c_y * (s_tilde j).2) := by
        dsimp only [φ, pos]
        rw [h0, h1]
        ring
      have hErrLe : |φ (pos v) - (c_x * (V_2d[j.val]'j.isLt).1 + c_y * (V_2d[j.val]'j.isLt).2 - τ)| ≤
          2 * δ * C_f * S_bound := by
        rw [hDiffEq]
        exact hLinPerturb c_x c_y (s_tilde j).1 (s_tilde j).2 ((pos v) 2 - c_min)
          (2 * δ) S_bound hz_le (le_of_lt hS_bound_pos) (hSlopeLe j)
      have hHi := (abs_le.mp hErrLe).2
      linarith

  · 
    
    
    obtain ⟨a, hI₂_single⟩ := Finset.card_eq_one.mp hCard1
    have hI₂_eq : I₂ = {a} := hI₂_single
    have ha_in_I₂ : a ∈ I₂ := by rw [hI₂_eq]; exact Finset.mem_singleton_self a
    rcases Finset.mem_inter.mp ha_in_I₂ with ⟨ha_S₁, ha_S₂⟩
    let p_a : ℝ × ℝ := V_2d[a.val]'a.isLt
    have hVInterSingle : V_set₁ ∩ V_set₂ = {p_a} := by
      ext p
      rw [hInterVset, Set.mem_singleton_iff]
      simp only [hI₂_eq, Finset.mem_singleton, exists_eq_left]
      exact eq_comm
    obtain ⟨c_x, c_y, γ, hγ_pos, hSep₁, hSep₂⟩ := hPlanarShared p_a hVInterSingle
    let C_f : ℝ := |c_x| + |c_y| + 1
    have hCf_pos : 0 < C_f := by dsimp only [C_f]; positivity
    let δ_pair : ℝ := γ / (16 * C_f * S_bound)
    have hDen_pos : 0 < 16 * C_f * S_bound := by positivity
    refine ⟨δ_pair, div_pos hγ_pos hDen_pos, ?_⟩
    intro δ hδ z_mid hz_act _
    have hδ_pos : 0 < δ := hδ.1
    have hδ_lt : δ < δ_pair := hδ.2
    have hMargin : 2 * δ * C_f * (2 * S_bound) < γ / 4 := by
      have hmul : δ * (16 * C_f * S_bound) < δ_pair * (16 * C_f * S_bound) :=
        mul_lt_mul_of_pos_right hδ_lt hDen_pos
      have hrhs : δ_pair * (16 * C_f * S_bound) = γ :=
        div_mul_cancel₀ γ (ne_of_gt hDen_pos)
      linarith
    intro pos q₁ hq₁ q₂ hq₂
    let ψ_a : R3 → ℝ := fun x =>
      c_x * (x 0 - (x 2 - c_min) * (s_tilde a).1 - p_a.1) +
      c_y * (x 1 - (x 2 - c_min) * (s_tilde a).2 - p_a.2)
    have hψ_aff : ∀ (x y : R3) (α β : ℝ), α + β = 1 →
        ψ_a (α • x + β • y) = α * ψ_a x + β * ψ_a y := by
      intro x y α β hab
      have hα : α = 1 - β := by linarith
      change c_x * ((α * x 0 + β * y 0) - ((α * x 2 + β * y 2) - c_min) * (s_tilde a).1 - p_a.1) +
             c_y * ((α * x 1 + β * y 1) - ((α * x 2 + β * y 2) - c_min) * (s_tilde a).2 - p_a.2) =
             α * ψ_a x + β * ψ_a y
      dsimp only [ψ_a]
      rw [hα]
      ring
    have hψ_at_a : ∀ v : Fin (3 * n),
        (⟨v.val / 3, by omega⟩ : Fin n) = a → ψ_a (pos v) = 0 := by
      intro v hv_a
      obtain ⟨h0, h1, _⟩ := hBicEvalCoords δ hδ_pos z_mid hz_act v
      have hp_eq : V_2d[(⟨v.val / 3, by omega⟩ : Fin n).val]'(by omega) = p_a :=
        congrArg (fun idx : Fin n => V_2d[idx.val]'idx.isLt) hv_a
      dsimp only [ψ_a, pos]
      rw [h0, h1]
      change c_x * ((V_2d[(⟨v.val / 3, by omega⟩ : Fin n).val]'(by omega)).1 +
              ((pos v) 2 - c_min) * (s_tilde ⟨v.val / 3, by omega⟩).1 -
              ((pos v) 2 - c_min) * (s_tilde a).1 - p_a.1) +
             c_y * ((V_2d[(⟨v.val / 3, by omega⟩ : Fin n).val]'(by omega)).2 +
              ((pos v) 2 - c_min) * (s_tilde ⟨v.val / 3, by omega⟩).2 -
              ((pos v) 2 - c_min) * (s_tilde a).2 - p_a.2) = 0
      rw [hp_eq, hv_a]
      ring
    have hSlopeDiffLe : ∀ j : Fin n,
        |(s_tilde j).1 - (s_tilde a).1| + |(s_tilde j).2 - (s_tilde a).2| ≤ 2 * S_bound := by
      intro j
      have h1 : |(s_tilde j).1 - (s_tilde a).1| ≤ |(s_tilde j).1| + |(s_tilde a).1| :=
        abs_sub _ _
      have h2 : |(s_tilde j).2 - (s_tilde a).2| ≤ |(s_tilde j).2| + |(s_tilde a).2| :=
        abs_sub _ _
      linarith [hSlopeLe j, hSlopeLe a]
    have hψ_pos_off : ∀ v ∈ tetFinset q₁,
        (⟨v.val / 3, by omega⟩ : Fin n) ≠ a → γ / 2 < ψ_a (pos v) := by
      intro v hv₁ hj_ne
      let j : Fin n := ⟨v.val / 3, by omega⟩
      have hj₁ : j ∈ S₁ := (hAnatomy t₁ q₁ hq₁).1 v hv₁
      have hp_mem : V_2d[j.val]'j.isLt ∈ V_set₁ := (hMemV₁ _).mpr ⟨j, hj₁, rfl⟩
      have hp_ne : V_2d[j.val]'j.isLt ≠ p_a := fun hEq => hj_ne (hVInj j a hEq)
      have hBase := hSep₁ _ hp_mem hp_ne
      obtain ⟨h0, h1, hz_le⟩ := hBicEvalCoords δ hδ_pos z_mid hz_act v
      have hDiffEq : ψ_a (pos v) -
          (c_x * ((V_2d[j.val]'j.isLt).1 - p_a.1) + c_y * ((V_2d[j.val]'j.isLt).2 - p_a.2)) =
          ((pos v) 2 - c_min) *
            (c_x * ((s_tilde j).1 - (s_tilde a).1) + c_y * ((s_tilde j).2 - (s_tilde a).2)) := by
        dsimp only [ψ_a, pos]
        rw [h0, h1]
        ring
      have hErrLe : |ψ_a (pos v) -
          (c_x * ((V_2d[j.val]'j.isLt).1 - p_a.1) + c_y * ((V_2d[j.val]'j.isLt).2 - p_a.2))| ≤
          2 * δ * C_f * (2 * S_bound) := by
        rw [hDiffEq]
        exact hLinPerturb c_x c_y ((s_tilde j).1 - (s_tilde a).1) ((s_tilde j).2 - (s_tilde a).2)
          ((pos v) 2 - c_min) (2 * δ) (2 * S_bound) hz_le (by positivity) (hSlopeDiffLe j)
      have hLo := (abs_le.mp hErrLe).1
      linarith
    have hψ_neg_off : ∀ v ∈ tetFinset q₂,
        (⟨v.val / 3, by omega⟩ : Fin n) ≠ a → ψ_a (pos v) < -(γ / 2) := by
      intro v hv₂ hj_ne
      let j : Fin n := ⟨v.val / 3, by omega⟩
      have hj₂ : j ∈ S₂ := (hAnatomy t₂ q₂ hq₂).1 v hv₂
      have hq_mem : V_2d[j.val]'j.isLt ∈ V_set₂ := (hMemV₂ _).mpr ⟨j, hj₂, rfl⟩
      have hq_ne : V_2d[j.val]'j.isLt ≠ p_a := fun hEq => hj_ne (hVInj j a hEq)
      have hBase := hSep₂ _ hq_mem hq_ne
      obtain ⟨h0, h1, hz_le⟩ := hBicEvalCoords δ hδ_pos z_mid hz_act v
      have hDiffEq : ψ_a (pos v) -
          (c_x * ((V_2d[j.val]'j.isLt).1 - p_a.1) + c_y * ((V_2d[j.val]'j.isLt).2 - p_a.2)) =
          ((pos v) 2 - c_min) *
            (c_x * ((s_tilde j).1 - (s_tilde a).1) + c_y * ((s_tilde j).2 - (s_tilde a).2)) := by
        dsimp only [ψ_a, pos]
        rw [h0, h1]
        ring
      have hErrLe : |ψ_a (pos v) -
          (c_x * ((V_2d[j.val]'j.isLt).1 - p_a.1) + c_y * ((V_2d[j.val]'j.isLt).2 - p_a.2))| ≤
          2 * δ * C_f * (2 * S_bound) := by
        rw [hDiffEq]
        exact hLinPerturb c_x c_y ((s_tilde j).1 - (s_tilde a).1) ((s_tilde j).2 - (s_tilde a).2)
          ((pos v) 2 - c_min) (2 * δ) (2 * S_bound) hz_le (by positivity) (hSlopeDiffLe j)
      have hHi := (abs_le.mp hErrLe).2
      linarith

    by_cases ha_act : a ∈ M_act
    · 
      let A₁ : Finset (Fin 3) := Finset.univ.filter (fun ℓ => bicIdx M_act a ℓ ∈ tetFinset q₁)
      let A₂ : Finset (Fin 3) := Finset.univ.filter (fun ℓ => bicIdx M_act a ℓ ∈ tetFinset q₂)
      let z : Fin 3 → ℝ := fun ℓ =>
        if ℓ.val = 0 then c_min - 2 * δ
        else if ℓ.val = 1 then z_mid a
        else c_min + 2 * δ
      have hz_a := hz_act a ha_act
      have hz01 : z 0 < z 1 := by
        change c_min - 2 * δ < z_mid a
        linarith [hz_a.1]
      have hz12 : z 1 < z 2 := by
        change z_mid a < c_min + 2 * δ
        linarith [hz_a.2]
      have hBicOfPillar : ∀ v : Fin (3 * n),
          (⟨v.val / 3, by omega⟩ : Fin n) = a →
          bicIdx M_act a ⟨v.val % 3, by omega⟩ = v := by
        intro v hv_a
        apply Fin.ext
        simp only [bicIdx, ha_act, ↓reduceIte]
        have hva : v.val / 3 = a.val := congrArg Fin.val hv_a
        omega
      have hPosZOnPillar : ∀ ℓ : Fin 3, (pos (bicIdx M_act a ℓ)) 2 = z ℓ := by
        intro ℓ
        dsimp only [pos, bicEval, z]
        have hdiv := hBicDiv M_act a ℓ
        have hmod : (bicIdx M_act a ℓ).val % 3 = ℓ.val := by
          rw [hBicMod]; simp [ha_act]
        change (let i : Fin n := ⟨(bicIdx M_act a ℓ).val / 3, _⟩
                let r : ℕ := (bicIdx M_act a ℓ).val % 3
                if i ∈ M_act then
                  if r = 0 then liftPtAtZ c_min V_2d M_act slopes i (c_min - 2 * δ)
                  else if r = 1 then liftPtAtZ c_min V_2d M_act slopes i (z_mid i)
                  else liftPtAtZ c_min V_2d M_act slopes i (c_min + 2 * δ)
                else liftPtAtZ c_min V_2d M_act slopes i c_min) 2 = _
        rw [hdiv, hmod]
        simp only [ha_act, ↓reduceIte]
        split_ifs <;> exact (hLiftCoords a _).2.2.trans (by simp [ha_act])
      have hA₁_ne : A₁.Nonempty := by
        obtain ⟨v₁, hv₁, hv₁_a⟩ := (hAnatomy t₁ q₁ hq₁).2.1 a ha_S₁
        refine ⟨⟨v₁.val % 3, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        rwa [hBicOfPillar v₁ hv₁_a]
      have hA₂_ne : A₂.Nonempty := by
        obtain ⟨v₂, hv₂, hv₂_a⟩ := (hAnatomy t₂ q₂ hq₂).2.1 a ha_S₂
        refine ⟨⟨v₂.val % 3, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        rwa [hBicOfPillar v₂ hv₂_a]
      have hNo02_1 : ¬ ((0 : Fin 3) ∈ A₁ ∧ (2 : Fin 3) ∈ A₁) := by
        rintro ⟨h0, h2⟩
        have hv0 : bicIdx M_act a 0 ∈ tetFinset q₁ := (Finset.mem_filter.mp h0).2
        have hv2 : bicIdx M_act a 2 ∈ tetFinset q₁ := (Finset.mem_filter.mp h2).2
        rcases (hAnatomy t₁ q₁ hq₁).2.2.2 with hLo | hHi
        · have hm2 := hLo _ hv2
          rw [hBicMod] at hm2
          simp [ha_act] at hm2
        · have hm0 := hHi _ hv0
          rw [hBicMod] at hm0
          simp [ha_act] at hm0
      have hNo02_2 : ¬ ((0 : Fin 3) ∈ A₂ ∧ (2 : Fin 3) ∈ A₂) := by
        rintro ⟨h0, h2⟩
        have hv0 : bicIdx M_act a 0 ∈ tetFinset q₂ := (Finset.mem_filter.mp h0).2
        have hv2 : bicIdx M_act a 2 ∈ tetFinset q₂ := (Finset.mem_filter.mp h2).2
        rcases (hAnatomy t₂ q₂ hq₂).2.2.2 with hLo | hHi
        · have hm2 := hLo _ hv2
          rw [hBicMod] at hm2
          simp [ha_act] at hm2
        · have hm0 := hHi _ hv0
          rw [hBicMod] at hm0
          simp [ha_act] at hm0
      obtain ⟨α, β, hZetaZero, hZetaPos, hZetaNeg⟩ :=
        hFin3Sep z A₁ A₂ hz01 hz12 hA₁_ne hA₂_ne hNo02_1 hNo02_2
      let ζ : R3 → ℝ := fun x => α * x 2 + β
      let U_all : Finset (Fin (3 * n)) := tetFinset q₁ ∪ tetFinset q₂
      let B_ζ : ℝ := 1 + ∑ w ∈ U_all, |ζ (pos w)|
      have hBζ_pos : 0 < B_ζ := by
        have hnn : 0 ≤ ∑ w ∈ U_all, |ζ (pos w)| := Finset.sum_nonneg (fun w _ => abs_nonneg _)
        dsimp only [B_ζ]; linarith
      let κ : ℝ := γ / (8 * B_ζ)
      have hκ_pos : 0 < κ := div_pos hγ_pos (by positivity)
      have hκZetaBound : ∀ v ∈ U_all, |κ * ζ (pos v)| ≤ γ / 8 := by
        intro v hv_all
        have hle_sum : |ζ (pos v)| ≤ ∑ w ∈ U_all, |ζ (pos w)| :=
          Finset.single_le_sum (f := fun w : Fin (3 * n) => |ζ (pos w)|)
            (fun w _ => abs_nonneg _) hv_all
        have hle_B : |ζ (pos v)| ≤ B_ζ := by dsimp only [B_ζ]; linarith
        rw [abs_mul, abs_of_pos hκ_pos]
        calc κ * |ζ (pos v)|
            ≤ κ * B_ζ := mul_le_mul_of_nonneg_left hle_B (le_of_lt hκ_pos)
          _ = γ / 8 := by
              dsimp only [κ]
              field_simp [ne_of_gt hBζ_pos]
      let φ : R3 → ℝ := fun x => ψ_a x + κ * ζ x
      refine ⟨tetFinset q₁, tetFinset q₂, φ, Or.inl ⟨rfl, rfl⟩, ?_,
        hDiffNonempty q₁ hq₁ q₂ hq₂, ?_, ?_, ?_⟩
      · intro x y c₁ c₂ hc
        have hc₁ : c₁ = 1 - c₂ := by linarith
        dsimp only [φ]
        rw [hψ_aff x y c₁ c₂ hc]
        dsimp only [ζ]
        change c₁ * ψ_a x + c₂ * ψ_a y + κ * (α * (c₁ * x 2 + c₂ * y 2) + β) =
          c₁ * (ψ_a x + κ * (α * x 2 + β)) + c₂ * (ψ_a y + κ * (α * y 2 + β))
        rw [hc₁]
        ring
      · intro v hv
        rcases Finset.mem_inter.mp hv with ⟨hv₁, hv₂⟩
        have hj_I₂ : (⟨v.val / 3, by omega⟩ : Fin n) ∈ I₂ :=
          Finset.mem_inter.mpr ⟨(hAnatomy t₁ q₁ hq₁).1 v hv₁, (hAnatomy t₂ q₂ hq₂).1 v hv₂⟩
        rw [hI₂_eq, Finset.mem_singleton] at hj_I₂
        let ℓ_v : Fin 3 := ⟨v.val % 3, by omega⟩
        have hbic_eq : bicIdx M_act a ℓ_v = v := hBicOfPillar v hj_I₂
        have hℓ_inter : ℓ_v ∈ A₁ ∩ A₂ := Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbic_eq.symm ▸ hv₁⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbic_eq.symm ▸ hv₂⟩⟩
        have hz_eq : (pos v) 2 = z ℓ_v := by
          rw [← hbic_eq, hPosZOnPillar ℓ_v]
        dsimp only [φ, ζ]
        rw [hψ_at_a v hj_I₂, hz_eq, hZetaZero ℓ_v hℓ_inter]
        ring
      · intro v hv
        rcases Finset.mem_sdiff.mp hv with ⟨hv₁, hv_not₂⟩
        by_cases hj_a : (⟨v.val / 3, by omega⟩ : Fin n) = a
        · let ℓ_v : Fin 3 := ⟨v.val % 3, by omega⟩
          have hbic_eq : bicIdx M_act a ℓ_v = v := hBicOfPillar v hj_a
          have hℓ_sdiff : ℓ_v ∈ A₁ \ A₂ := Finset.mem_sdiff.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbic_eq.symm ▸ hv₁⟩,
             fun h₂ => hv_not₂ (hbic_eq ▸ (Finset.mem_filter.mp h₂).2)⟩
          have hz_eq : (pos v) 2 = z ℓ_v := by
            rw [← hbic_eq, hPosZOnPillar ℓ_v]
          dsimp only [φ, ζ]
          rw [hψ_at_a v hj_a, zero_add, hz_eq]
          exact mul_pos hκ_pos (hZetaPos ℓ_v hℓ_sdiff)
        · have hψ_gt := hψ_pos_off v hv₁ hj_a
          have hκ_le := (abs_le.mp (hκZetaBound v (Finset.mem_union_left _ hv₁))).1
          dsimp only [φ]
          linarith
      · intro v hv₂
        by_cases hj_a : (⟨v.val / 3, by omega⟩ : Fin n) = a
        · by_cases hv₁ : v ∈ tetFinset q₁
          · let ℓ_v : Fin 3 := ⟨v.val % 3, by omega⟩
            have hbic_eq : bicIdx M_act a ℓ_v = v := hBicOfPillar v hj_a
            have hℓ_inter : ℓ_v ∈ A₁ ∩ A₂ := Finset.mem_inter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbic_eq.symm ▸ hv₁⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbic_eq.symm ▸ hv₂⟩⟩
            have hz_eq : (pos v) 2 = z ℓ_v := by
              rw [← hbic_eq, hPosZOnPillar ℓ_v]
            dsimp only [φ, ζ]
            rw [hψ_at_a v hj_a, hz_eq, hZetaZero ℓ_v hℓ_inter]
            linarith
          · let ℓ_v : Fin 3 := ⟨v.val % 3, by omega⟩
            have hbic_eq : bicIdx M_act a ℓ_v = v := hBicOfPillar v hj_a
            have hℓ_sdiff : ℓ_v ∈ A₂ \ A₁ := Finset.mem_sdiff.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbic_eq.symm ▸ hv₂⟩,
               fun h₁ => hv₁ (hbic_eq ▸ (Finset.mem_filter.mp h₁).2)⟩
            have hz_eq : (pos v) 2 = z ℓ_v := by
              rw [← hbic_eq, hPosZOnPillar ℓ_v]
            dsimp only [φ, ζ]
            rw [hψ_at_a v hj_a, zero_add, hz_eq]
            exact le_of_lt (mul_neg_of_pos_of_neg hκ_pos (hZetaNeg ℓ_v hℓ_sdiff))
        · have hψ_lt := hψ_neg_off v hv₂ hj_a
          have hκ_hi := (abs_le.mp (hκZetaBound v (Finset.mem_union_right _ hv₂))).2
          dsimp only [φ]
          linarith

    · 
      obtain ⟨v_a₂, hv_a₂_mem, hv_a₂_proj⟩ := (hAnatomy t₂ q₂ hq₂).2.1 a ha_S₂
      have hv_a₂_mod : v_a₂.val % 3 = 1 :=
        (hAnatomy t₂ q₂ hq₂).2.2.1 v_a₂ hv_a₂_mem (hv_a₂_proj.symm ▸ ha_act)
      refine ⟨tetFinset q₁, tetFinset q₂, ψ_a, Or.inl ⟨rfl, rfl⟩, hψ_aff,
        hDiffNonempty q₁ hq₁ q₂ hq₂, ?_, ?_, ?_⟩
      · intro v hv
        rcases Finset.mem_inter.mp hv with ⟨hv₁, hv₂⟩
        have hj_I₂ : (⟨v.val / 3, by omega⟩ : Fin n) ∈ I₂ :=
          Finset.mem_inter.mpr ⟨(hAnatomy t₁ q₁ hq₁).1 v hv₁, (hAnatomy t₂ q₂ hq₂).1 v hv₂⟩
        rw [hI₂_eq, Finset.mem_singleton] at hj_I₂
        exact hψ_at_a v hj_I₂
      · intro v hv
        rcases Finset.mem_sdiff.mp hv with ⟨hv₁, hv_not₂⟩
        have hj_ne_a : (⟨v.val / 3, by omega⟩ : Fin n) ≠ a := by
          intro hj_a
          have hv_mod : v.val % 3 = 1 :=
            (hAnatomy t₁ q₁ hq₁).2.2.1 v hv₁ (hj_a.symm ▸ ha_act)
          have hv_eq_va₂ : v = v_a₂ := by
            apply Fin.ext
            have hd1 : v.val / 3 = a.val := congrArg Fin.val hj_a
            have hd2 : v_a₂.val / 3 = a.val := congrArg Fin.val hv_a₂_proj
            omega
          exact hv_not₂ (hv_eq_va₂ ▸ hv_a₂_mem)
        linarith [hψ_pos_off v hv₁ hj_ne_a]
      · intro v hv₂
        by_cases hj_a : (⟨v.val / 3, by omega⟩ : Fin n) = a
        · rw [hψ_at_a v hj_a]
        · linarith [hψ_neg_off v hv₂ hj_a]


theorem bicollar_pinched_edge_sep : ∀ (c_min : ℝ) (V_2d : List (ℝ × ℝ))
      (M_act : Finset (Fin V_2d.length))
      (slopes : Fin V_2d.length → ℝ × ℝ)
      (t₁ t₂ : Fin V_2d.length × Fin V_2d.length × Fin V_2d.length)
      (a b c₁ c₂ : Fin V_2d.length),
      V_2d.Nodup →
      a.val < b.val →
      c₁ ≠ a → c₁ ≠ b → c₂ ≠ a → c₂ ≠ b → c₁ ≠ c₂ →
      ({t₁.1, t₁.2.1, t₁.2.2} : Finset (Fin V_2d.length)) = {a, b, c₁} →
      ({t₂.1, t₂.2.1, t₂.2.2} : Finset (Fin V_2d.length)) = {a, b, c₂} →
      det2D (V_2d[b.val]'b.isLt - V_2d[a.val]'a.isLt) (V_2d[c₁.val]'c₁.isLt - V_2d[a.val]'a.isLt) *
        det2D (V_2d[b.val]'b.isLt - V_2d[a.val]'a.isLt) (V_2d[c₂.val]'c₂.isLt - V_2d[a.val]'a.isLt) < 0 →
      (t₁.1 ∈ M_act ∨ t₁.2.1 ∈ M_act ∨ t₁.2.2 ∈ M_act) →
      (t₂.1 ∈ M_act ∨ t₂.2.1 ∈ M_act ∨ t₂.2.2 ∈ M_act) →
      ¬ (a ∈ M_act ∧ b ∈ M_act) →
      ∃ δ_pair : ℝ, 0 < δ_pair ∧ ∀ δ ∈ Set.Ioo (0 : ℝ) δ_pair,
        ∀ z_mid : Fin V_2d.length → ℝ,
          (∀ i ∈ M_act, z_mid i ∈ Set.Ioo (c_min - δ) (c_min + δ)) →
          (∀ i ∉ M_act, z_mid i = c_min) →
          let pos := bicEval c_min V_2d M_act slopes δ z_mid
          ∀ q₁ ∈ bicollarCombTets V_2d M_act [t₁],
          ∀ q₂ ∈ bicollarCombTets V_2d M_act [t₂],
            HasRelaxedTetSep pos q₁ q₂ :=
by
  have hSwap12 : ∀ {α : Type} [DecidableEq α] (x₀ x₁ x₂ x₃ : α),
      ({x₁, x₀, x₂, x₃} : Finset α) = {x₀, x₁, x₂, x₃} := by
    intro α _ x₀ x₁ x₂ x₃; exact Finset.insert_comm x₁ x₀ {x₂, x₃}
  have hU_2_13 : ∀ {α : Type} [DecidableEq α] (x₀ x₁ x₂ x₃ : α),
      ({x₀, x₁, x₂, x₃} : Finset α) = {x₀} ∪ {x₁} ∪ {x₂, x₃} := by
    intro α _ x₀ x₁ x₂ x₃; ext v; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hU_23_1 : ∀ {α : Type} [DecidableEq α] (x₀ x₁ x₂ x₃ : α),
      ({x₀, x₁, x₂, x₃} : Finset α) = {x₀} ∪ {x₂, x₃} ∪ {x₁} := by
    intro α _ x₀ x₁ x₂ x₃; ext v; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hU_2_13' : ∀ {α : Type} [DecidableEq α] (x₀ x₁ x₂ x₃ : α),
      ({x₀, x₁, x₂, x₃} : Finset α) = {x₀} ∪ {x₂} ∪ {x₁, x₃} := by
    intro α _ x₀ x₁ x₂ x₃; ext v; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hU_13_2 : ∀ {α : Type} [DecidableEq α] (x₀ x₁ x₂ x₃ : α),
      ({x₀, x₁, x₂, x₃} : Finset α) = {x₀} ∪ {x₁, x₃} ∪ {x₂} := by
    intro α _ x₀ x₁ x₂ x₃; ext v; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  intro c_min V_2d M_act slopes t₁ t₂ a b c₁ c₂
    _hNodup hab_lt hc₁a hc₁b hc₂a hc₂b hc₁₂ hS₁ hS₂ hDetNeg hAct₁ hAct₂ hNotBoth
  have hab : a ≠ b := fun h => Nat.ne_of_lt hab_lt (congrArg Fin.val h)
  let pOf : Fin V_2d.length → ℝ × ℝ := fun j => V_2d[j.val]'j.isLt
  let D₂₁ : ℝ := det2D (pOf b - pOf a) (pOf c₁ - pOf a)
  let D₂₂ : ℝ := det2D (pOf b - pOf a) (pOf c₂ - pOf a)
  have hDetCases : (0 < D₂₁ ∧ D₂₂ < 0) ∨ (D₂₁ < 0 ∧ 0 < D₂₂) :=
    mul_neg_iff.mp hDetNeg
  have hD₂₁_ne : D₂₁ ≠ 0 := by
    rcases hDetCases with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  have hD₂₂_ne : D₂₂ ≠ 0 := by
    rcases hDetCases with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
  let D_pair : ℝ := min |D₂₁| |D₂₂|
  have hD_pair_pos : 0 < D_pair :=
    lt_min (abs_pos.mpr hD₂₁_ne) (abs_pos.mpr hD₂₂_ne)
  have hD_le₁ : D_pair ≤ |D₂₁| := min_le_left _ _
  have hD_le₂ : D_pair ≤ |D₂₂| := min_le_right _ _
  let M_ab : ℝ := 1 + |(pOf b).1 - (pOf a).1| + |(pOf b).2 - (pOf a).2|
  have hM_ab_pos : 0 < M_ab := by
    dsimp only [M_ab]
    linarith [abs_nonneg ((pOf b).1 - (pOf a).1), abs_nonneg ((pOf b).2 - (pOf a).2)]
  let S_pair : ℝ :=
    1 + |(slopes a).1| + |(slopes a).2| +
        |(slopes b).1| + |(slopes b).2| +
        |(slopes c₁).1| + |(slopes c₁).2| +
        |(slopes c₂).1| + |(slopes c₂).2|
  have hS_pair_pos : 0 < S_pair := by
    dsimp only [S_pair]
    linarith [abs_nonneg (slopes a).1, abs_nonneg (slopes a).2,
              abs_nonneg (slopes b).1, abs_nonneg (slopes b).2,
              abs_nonneg (slopes c₁).1, abs_nonneg (slopes c₁).2,
              abs_nonneg (slopes c₂).1, abs_nonneg (slopes c₂).2]
  let δ_pair : ℝ := D_pair / (8 * M_ab * S_pair)
  have hDen_pos : 0 < 8 * M_ab * S_pair := by positivity
  refine ⟨δ_pair, div_pos hD_pair_pos hDen_pos, ?_⟩
  intro δ hδ z_mid hz_act _hz_inact
  dsimp only
  intro q₁ hq₁ q₂ hq₂
  let pos := bicEval c_min V_2d M_act slopes δ z_mid
  have hδ_pos : 0 < δ := hδ.1
  have hδ_lt : δ < δ_pair := hδ.2
  have hPerturbBound : 2 * δ * M_ab * S_pair < (1 / 4) * D_pair := by
    have hmul : δ * (8 * M_ab * S_pair) < D_pair := by
      have h1 := mul_lt_mul_of_pos_right hδ_lt hDen_pos
      dsimp only [δ_pair] at h1
      rwa [div_mul_cancel₀ _ (ne_of_gt hDen_pos)] at h1
    linarith

  
  let P : Fin V_2d.length → Fin (3 * V_2d.length) :=
    fun j => bicIdx M_act j ⟨1, by decide⟩
  let z_lvl : Fin V_2d.length → Fin 3 → ℝ := fun j ℓ =>
    if ℓ.val = 0 then c_min - 2 * δ
    else if ℓ.val = 1 then z_mid j
    else c_min + 2 * δ
  have hBicDiv : ∀ (j : Fin V_2d.length) (ℓ : Fin 3),
      (bicIdx M_act j ℓ).val / 3 = j.val := by
    intro j ℓ
    have hℓ := ℓ.isLt
    by_cases hj : j ∈ M_act <;> simp only [bicIdx, hj, ↓reduceIte] <;> omega
  have hBicPillarInj : ∀ (j₁ j₂ : Fin V_2d.length) (ℓ₁ ℓ₂ : Fin 3),
      bicIdx M_act j₁ ℓ₁ = bicIdx M_act j₂ ℓ₂ → j₁ = j₂ := by
    intro j₁ j₂ ℓ₁ ℓ₂ hEq
    apply Fin.ext
    rw [← hBicDiv j₁ ℓ₁, ← hBicDiv j₂ ℓ₂, hEq]
  have hBicModAct : ∀ (j : Fin V_2d.length), j ∈ M_act → ∀ (ℓ : Fin 3),
      (bicIdx M_act j ℓ).val % 3 = ℓ.val := by
    intro j hj ℓ
    have hℓ := ℓ.isLt
    simp only [bicIdx, hj, ↓reduceIte]
    omega
  have hBicLvlInj : ∀ (j : Fin V_2d.length), j ∈ M_act → ∀ (ℓ₁ ℓ₂ : Fin 3),
      bicIdx M_act j ℓ₁ = bicIdx M_act j ℓ₂ → ℓ₁ = ℓ₂ := by
    intro j hj ℓ₁ ℓ₂ hEq
    apply Fin.ext
    rw [← hBicModAct j hj ℓ₁, ← hBicModAct j hj ℓ₂, hEq]
  have hPosInact : ∀ (j : Fin V_2d.length), j ∉ M_act → ∀ (ℓ : Fin 3),
      (pos (bicIdx M_act j ℓ)) 0 = (pOf j).1 ∧
      (pos (bicIdx M_act j ℓ)) 1 = (pOf j).2 ∧
      (pos (bicIdx M_act j ℓ)) 2 = c_min := by
    intro j hj ℓ
    have hfin : (⟨(bicIdx M_act j ℓ).val / 3, by omega⟩ : Fin V_2d.length) = j :=
      Fin.ext (hBicDiv j ℓ)
    have hev : pos (bicIdx M_act j ℓ) = embedXYAtZ c_min (pOf j) := by
      dsimp only [pos, bicEval]
      rw [hfin]
      simp only [hj, ↓reduceIte, liftPtAtZ]
      rfl
    rw [hev]
    exact ⟨rfl, rfl, rfl⟩
  have hPosAct : ∀ (j : Fin V_2d.length), j ∈ M_act → ∀ (ℓ : Fin 3),
      (pos (bicIdx M_act j ℓ)) 0 = (pOf j).1 + (z_lvl j ℓ - c_min) * (slopes j).1 ∧
      (pos (bicIdx M_act j ℓ)) 1 = (pOf j).2 + (z_lvl j ℓ - c_min) * (slopes j).2 ∧
      (pos (bicIdx M_act j ℓ)) 2 = z_lvl j ℓ ∧
      |z_lvl j ℓ - c_min| ≤ 2 * δ := by
    intro j hj ℓ
    have hfin : (⟨(bicIdx M_act j ℓ).val / 3, by omega⟩ : Fin V_2d.length) = j :=
      Fin.ext (hBicDiv j ℓ)
    have hmod : (bicIdx M_act j ℓ).val % 3 = ℓ.val := hBicModAct j hj ℓ
    have hev : pos (bicIdx M_act j ℓ) = liftPtAtZ c_min V_2d M_act slopes j (z_lvl j ℓ) := by
      dsimp only [pos, bicEval, z_lvl]
      rw [hfin, hmod]
      simp only [hj, ↓reduceIte]
      split_ifs <;> rfl
    have hlift : liftPtAtZ c_min V_2d M_act slopes j (z_lvl j ℓ) =
        BraidClosure.mkR3 ((pOf j).1 + (z_lvl j ℓ - c_min) * (slopes j).1)
          ((pOf j).2 + (z_lvl j ℓ - c_min) * (slopes j).2) (z_lvl j ℓ) := by
      simp only [liftPtAtZ, hj, ↓reduceIte]
      rfl
    have hz_bd : |z_lvl j ℓ - c_min| ≤ 2 * δ := by
      have hzj := hz_act j hj
      fin_cases ℓ <;> dsimp only [z_lvl] <;> simp <;>
        exact abs_le.mpr ⟨by linarith [hzj.1], by linarith [hzj.2]⟩
    rw [hev, hlift]
    exact ⟨rfl, rfl, rfl, hz_bd⟩

  
  have hTetOrient : ∀ (c : Bool)
      (r : Fin (3 * V_2d.length) × Fin (3 * V_2d.length) × Fin (3 * V_2d.length) × Fin (3 * V_2d.length)),
      tetFinset (if c then r else (r.1, r.2.1, r.2.2.2, r.2.2.1)) = tetFinset r := by
    intro c r
    cases c
    · simp only [Bool.false_eq_true, ↓reduceIte, tetFinset]
      rw [Finset.pair_comm r.2.2.2 r.2.2.1]
    · rfl

  let tagSet : Fin 5 → Finset (Fin 3) := fun τ =>
    if τ.val = 0 then {0}
    else if τ.val = 1 then {1}
    else if τ.val = 2 then {2}
    else if τ.val = 3 then {0, 1}
    else {1, 2}

  have hUnpackDouble : ∀ (t : Fin V_2d.length × Fin V_2d.length × Fin V_2d.length)
      (u₀ u₁ u₂ : Fin V_2d.length)
      (q : Fin (3 * V_2d.length) × Fin (3 * V_2d.length) × Fin (3 * V_2d.length) × Fin (3 * V_2d.length)),
      u₀ ≠ u₁ →
      ({t.1, t.2.1, t.2.2} : Finset (Fin V_2d.length)) = {u₀, u₁, u₂} →
      (t.1 ∈ M_act ∨ t.2.1 ∈ M_act ∨ t.2.2 ∈ M_act) →
      u₀ ∉ M_act → u₁ ∉ M_act →
      q ∈ bicollarCombTets V_2d M_act [t] →
      u₂ ∈ M_act ∧ ∃ (ℓ_lo ℓ_hi : Fin 3),
        tetFinset q = {P u₀, P u₁, bicIdx M_act u₂ ℓ_lo, bicIdx M_act u₂ ℓ_hi} := by
    intro t u₀ u₁ u₂ q hu₀₁ hSt hActT hu₀_out hu₁_out hq
    have hMemT : ∀ j : Fin V_2d.length,
        (j = t.1 ∨ j = t.2.1 ∨ j = t.2.2) ↔ (j = u₀ ∨ j = u₁ ∨ j = u₂) := by
      intro j
      have hiff : j ∈ ({t.1, t.2.1, t.2.2} : Finset (Fin V_2d.length)) ↔
          j ∈ ({u₀, u₁, u₂} : Finset (Fin V_2d.length)) := by rw [hSt]
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hiff
    have hu₂_in : u₂ ∈ M_act := by
      rcases hActT with h1 | h2 | h3
      · rcases (hMemT t.1).mp (Or.inl rfl) with rfl | rfl | rfl
        · exact absurd h1 hu₀_out
        · exact absurd h1 hu₁_out
        · exact h1
      · rcases (hMemT t.2.1).mp (Or.inr (Or.inl rfl)) with rfl | rfl | rfl
        · exact absurd h2 hu₀_out
        · exact absurd h2 hu₁_out
        · exact h2
      · rcases (hMemT t.2.2).mp (Or.inr (Or.inr rfl)) with rfl | rfl | rfl
        · exact absurd h3 hu₀_out
        · exact absurd h3 hu₁_out
        · exact h3
    refine ⟨hu₂_in, ?_⟩
    dsimp only [bicollarCombTets] at hq
    rw [List.flatMap_singleton] at hq
    set inT : Fin V_2d.length → Bool := fun i => decide (i = t.1 ∨ i = t.2.1 ∨ i = t.2.2)
    set L_act := (List.finRange V_2d.length).filter (fun i => inT i && decide (i ∈ M_act))
    set L_pinch := (List.finRange V_2d.length).filter (fun i => inT i && decide (i ∉ M_act))
    have hMemAct : ∀ j : Fin V_2d.length,
        j ∈ L_act ↔ (j = u₀ ∨ j = u₁ ∨ j = u₂) ∧ j ∈ M_act := by
      intro j
      simp only [L_act, inT, List.mem_filter, List.mem_finRange, true_and,
                 Bool.and_eq_true, decide_eq_true_eq, hMemT]
    have hMemPinch : ∀ j : Fin V_2d.length,
        j ∈ L_pinch ↔ (j = u₀ ∨ j = u₁ ∨ j = u₂) ∧ j ∉ M_act := by
      intro j
      simp only [L_pinch, inT, List.mem_filter, List.mem_finRange, true_and,
                 Bool.and_eq_true, decide_eq_true_eq, hMemT]
    have hu₀_p : u₀ ∈ L_pinch := (hMemPinch u₀).mpr ⟨Or.inl rfl, hu₀_out⟩
    have hu₁_p : u₁ ∈ L_pinch := (hMemPinch u₁).mpr ⟨Or.inr (Or.inl rfl), hu₁_out⟩
    rw [List.mem_flatMap] at hq
    rcases hq with ⟨isHi, _, hq_hi⟩
    let ℓ_lo : Fin 3 := if isHi then ⟨1, by decide⟩ else ⟨0, by decide⟩
    let ℓ_hi : Fin 3 := if isHi then ⟨2, by decide⟩ else ⟨1, by decide⟩
    rcases hA : L_act with _ | ⟨i₀, _ | ⟨i₁, _ | ⟨i₂, _ | ⟨i₃, restA⟩⟩⟩⟩ <;>
      rcases hP : L_pinch with _ | ⟨p₀, _ | ⟨p₁, _ | ⟨p₂, restP⟩⟩⟩
    all_goals (rw [hA, hP] at hq_hi; dsimp only at hq_hi; try exact False.elim (List.not_mem_nil hq_hi))
    · 
      rw [hA] at hMemAct
      rw [hP] at hMemPinch hu₀_p hu₁_p
      have hi₀_mem : i₀ ∈ [i₀] := List.mem_singleton.mpr rfl
      rcases (hMemAct i₀).mp hi₀_mem with ⟨hi₀_u, hi₀_in⟩
      have hi₀_eq : i₀ = u₂ := by
        rcases hi₀_u with rfl | rfl | rfl
        · exact absurd hi₀_in hu₀_out
        · exact absurd hi₀_in hu₁_out
        · rfl
      have hp₀_u : p₀ = u₀ ∨ p₀ = u₁ := by
        rcases (hMemPinch p₀).mp (List.mem_cons_self) with ⟨hp_u, hp_out⟩
        rcases hp_u with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hu₂_in hp_out
      have hp₁_u : p₁ = u₀ ∨ p₁ = u₁ := by
        rcases (hMemPinch p₁).mp (List.Mem.tail _ List.mem_cons_self) with ⟨hp_u, hp_out⟩
        rcases hp_u with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hu₂_in hp_out
      have hpOrder : (p₀ = u₀ ∧ p₁ = u₁) ∨ (p₀ = u₁ ∧ p₁ = u₀) := by
        rcases hp₀_u with hp0 | hp0
        · left
          refine ⟨hp0, ?_⟩
          rcases List.mem_cons.mp hu₁_p with h | h
          · exact absurd (hp0.symm.trans h.symm) hu₀₁
          · exact (List.mem_singleton.mp h).symm
        · right
          refine ⟨hp0, ?_⟩
          rcases List.mem_cons.mp hu₀_p with h | h
          · exact absurd (h.trans hp0) hu₀₁
          · exact (List.mem_singleton.mp h).symm
      refine ⟨ℓ_lo, ℓ_hi, ?_⟩
      rw [List.mem_singleton.mp hq_hi, hTetOrient, hi₀_eq]
      dsimp only [tetFinset, P, ℓ_lo, ℓ_hi]
      rcases hpOrder with ⟨hp0, hp1⟩ | ⟨hp0, hp1⟩
      · rw [hp0, hp1]
      · rw [hp0, hp1]; exact hSwap12 _ _ _ _
    · 
      rw [hP] at hu₀_p hu₁_p
      simp only [List.mem_singleton] at hu₀_p hu₁_p
      exact absurd (hu₀_p.trans hu₁_p.symm) hu₀₁
    · 
      rw [hP] at hu₀_p
      cases hu₀_p

  have hUnpackHalf : ∀ (t : Fin V_2d.length × Fin V_2d.length × Fin V_2d.length)
      (u₀ u₁ u₂ : Fin V_2d.length)
      (q : Fin (3 * V_2d.length) × Fin (3 * V_2d.length) × Fin (3 * V_2d.length) × Fin (3 * V_2d.length)),
      u₂ ≠ u₀ → u₂ ≠ u₁ →
      ({t.1, t.2.1, t.2.2} : Finset (Fin V_2d.length)) = {u₀, u₁, u₂} →
      u₀ ∉ M_act → u₁ ∈ M_act →
      q ∈ bicollarCombTets V_2d M_act [t] →
      ∃ (τ : Fin 5) (C : Finset (Fin (3 * V_2d.length))),
        C.Nonempty ∧
        (∀ w ∈ C, ∃ ℓ : Fin 3, w = bicIdx M_act u₂ ℓ) ∧
        tetFinset q = {P u₀} ∪ C ∪ (tagSet τ).image (bicIdx M_act u₁) := by
    intro t u₀ u₁ u₂ q hu₂₀ hu₂₁ hSt hu₀_out hu₁_in hq
    have hMemT : ∀ j : Fin V_2d.length,
        (j = t.1 ∨ j = t.2.1 ∨ j = t.2.2) ↔ (j = u₀ ∨ j = u₁ ∨ j = u₂) := by
      intro j
      have hiff : j ∈ ({t.1, t.2.1, t.2.2} : Finset (Fin V_2d.length)) ↔
          j ∈ ({u₀, u₁, u₂} : Finset (Fin V_2d.length)) := by rw [hSt]
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hiff
    dsimp only [bicollarCombTets] at hq
    rw [List.flatMap_singleton] at hq
    set inT : Fin V_2d.length → Bool := fun i => decide (i = t.1 ∨ i = t.2.1 ∨ i = t.2.2)
    set L_act := (List.finRange V_2d.length).filter (fun i => inT i && decide (i ∈ M_act))
    set L_pinch := (List.finRange V_2d.length).filter (fun i => inT i && decide (i ∉ M_act))
    have hMemAct : ∀ j : Fin V_2d.length,
        j ∈ L_act ↔ (j = u₀ ∨ j = u₁ ∨ j = u₂) ∧ j ∈ M_act := by
      intro j
      simp only [L_act, inT, List.mem_filter, List.mem_finRange, true_and,
                 Bool.and_eq_true, decide_eq_true_eq, hMemT]
    have hMemPinch : ∀ j : Fin V_2d.length,
        j ∈ L_pinch ↔ (j = u₀ ∨ j = u₁ ∨ j = u₂) ∧ j ∉ M_act := by
      intro j
      simp only [L_pinch, inT, List.mem_filter, List.mem_finRange, true_and,
                 Bool.and_eq_true, decide_eq_true_eq, hMemT]
    have hu₀_p : u₀ ∈ L_pinch := (hMemPinch u₀).mpr ⟨Or.inl rfl, hu₀_out⟩
    have hu₁_a : u₁ ∈ L_act := (hMemAct u₁).mpr ⟨Or.inr (Or.inl rfl), hu₁_in⟩
    rw [List.mem_flatMap] at hq
    rcases hq with ⟨isHi, _, hq_hi⟩
    let ℓ_lo : Fin 3 := if isHi then ⟨1, by decide⟩ else ⟨0, by decide⟩
    let ℓ_hi : Fin 3 := if isHi then ⟨2, by decide⟩ else ⟨1, by decide⟩
    let τ_lo : Fin 5 := if isHi then ⟨1, by decide⟩ else ⟨0, by decide⟩
    let τ_hi : Fin 5 := if isHi then ⟨2, by decide⟩ else ⟨1, by decide⟩
    let τ_both : Fin 5 := if isHi then ⟨4, by decide⟩ else ⟨3, by decide⟩
    have hImgLo : (tagSet τ_lo).image (bicIdx M_act u₁) = {bicIdx M_act u₁ ℓ_lo} := by
      cases isHi <;> simp [tagSet, τ_lo, ℓ_lo]
    have hImgHi : (tagSet τ_hi).image (bicIdx M_act u₁) = {bicIdx M_act u₁ ℓ_hi} := by
      cases isHi <;> simp [tagSet, τ_hi, ℓ_hi]
    have hImgBoth : (tagSet τ_both).image (bicIdx M_act u₁) =
        {bicIdx M_act u₁ ℓ_lo, bicIdx M_act u₁ ℓ_hi} := by
      cases isHi <;> simp [tagSet, τ_both, ℓ_lo, ℓ_hi, Finset.image_insert, Finset.image_singleton]
    rcases hA : L_act with _ | ⟨i₀, _ | ⟨i₁, _ | ⟨i₂, _ | ⟨i₃, restA⟩⟩⟩⟩ <;>
      rcases hP : L_pinch with _ | ⟨p₀, _ | ⟨p₁, _ | ⟨p₂, restP⟩⟩⟩
    all_goals (rw [hA, hP] at hq_hi; dsimp only at hq_hi; try exact False.elim (List.not_mem_nil hq_hi))
    · 
      rw [hA] at hMemAct hu₁_a
      rw [hP] at hMemPinch hu₀_p
      have hi₀_eq : i₀ = u₁ := (List.mem_singleton.mp hu₁_a).symm
      have hu₂_out : u₂ ∉ M_act := by
        intro hu₂_in
        have hu₂_a : u₂ ∈ [i₀] := (hMemAct u₂).mpr ⟨Or.inr (Or.inr rfl), hu₂_in⟩
        rw [List.mem_singleton, hi₀_eq] at hu₂_a
        exact hu₂₁ hu₂_a
      have hu₂_p : u₂ ∈ [p₀, p₁] := (hMemPinch u₂).mpr ⟨Or.inr (Or.inr rfl), hu₂_out⟩
      have hp₀_u : p₀ = u₀ ∨ p₀ = u₂ := by
        rcases (hMemPinch p₀).mp List.mem_cons_self with ⟨hp_u, hp_out⟩
        rcases hp_u with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hu₁_in hp_out
        · exact Or.inr rfl
      have hp₁_u : p₁ = u₀ ∨ p₁ = u₂ := by
        rcases (hMemPinch p₁).mp (List.Mem.tail _ List.mem_cons_self) with ⟨hp_u, hp_out⟩
        rcases hp_u with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hu₁_in hp_out
        · exact Or.inr rfl
      have hpOrder : (p₀ = u₀ ∧ p₁ = u₂) ∨ (p₀ = u₂ ∧ p₁ = u₀) := by
        rcases hp₀_u with hp0 | hp0
        · left
          refine ⟨hp0, ?_⟩
          rcases List.mem_cons.mp hu₂_p with h | h
          · exact absurd (h.trans hp0) hu₂₀
          · exact (List.mem_singleton.mp h).symm
        · right
          refine ⟨hp0, ?_⟩
          rcases List.mem_cons.mp hu₀_p with h | h
          · exact absurd (hp0.symm.trans h.symm) hu₂₀
          · exact (List.mem_singleton.mp h).symm
      simp only [List.mem_singleton] at hq_hi
      refine ⟨τ_both, {P u₂}, Finset.singleton_nonempty _, ?_, ?_⟩
      · intro w hw
        rw [Finset.mem_singleton.mp hw]
        exact ⟨⟨1, by decide⟩, rfl⟩
      · rw [hq_hi, hTetOrient, hi₀_eq, hImgBoth]
        dsimp only [tetFinset, P, ℓ_lo, ℓ_hi]
        rcases hpOrder with ⟨hp0, hp1⟩ | ⟨hp0, hp1⟩
        · rw [hp0, hp1]; exact hU_2_13 _ _ _ _
        · rw [hp0, hp1]; exact (hSwap12 _ _ _ _).trans (hU_2_13 _ _ _ _)
    · 
      rw [hA] at hMemAct hu₁_a
      rw [hP] at hMemPinch hu₀_p
      have hp₀_eq : p₀ = u₀ := (List.mem_singleton.mp hu₀_p).symm
      have hu₂_in : u₂ ∈ M_act := by
        by_contra hu₂_out
        have hu₂_p : u₂ ∈ [p₀] := (hMemPinch u₂).mpr ⟨Or.inr (Or.inr rfl), hu₂_out⟩
        rw [List.mem_singleton, hp₀_eq] at hu₂_p
        exact hu₂₀ hu₂_p
      have hu₂_a : u₂ ∈ [i₀, i₁] := (hMemAct u₂).mpr ⟨Or.inr (Or.inr rfl), hu₂_in⟩
      have hi₀_u : i₀ = u₁ ∨ i₀ = u₂ := by
        rcases (hMemAct i₀).mp List.mem_cons_self with ⟨hi_u, hi_in⟩
        rcases hi_u with rfl | rfl | rfl
        · exact absurd hi_in hu₀_out
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hi₁_u : i₁ = u₁ ∨ i₁ = u₂ := by
        rcases (hMemAct i₁).mp (List.Mem.tail _ List.mem_cons_self) with ⟨hi_u, hi_in⟩
        rcases hi_u with rfl | rfl | rfl
        · exact absurd hi_in hu₀_out
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hOrder : (i₀ = u₁ ∧ i₁ = u₂) ∨ (i₀ = u₂ ∧ i₁ = u₁) := by
        rcases hi₀_u with hi0 | hi0
        · left
          refine ⟨hi0, ?_⟩
          rcases List.mem_cons.mp hu₂_a with h | h
          · exact absurd (h.trans hi0) hu₂₁
          · exact (List.mem_singleton.mp h).symm
        · right
          refine ⟨hi0, ?_⟩
          rcases List.mem_cons.mp hu₁_a with h | h
          · exact absurd (hi0.symm.trans h.symm) hu₂₁
          · exact (List.mem_singleton.mp h).symm
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq_hi
      rcases hOrder with ⟨hi0, hi1⟩ | ⟨hi0, hi1⟩ <;> rcases hq_hi with hq_eq | hq_eq
      · 
        refine ⟨τ_lo, {bicIdx M_act u₂ ℓ_lo, bicIdx M_act u₂ ℓ_hi}, Finset.insert_nonempty _ _, ?_, ?_⟩
        · intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact ⟨ℓ_lo, rfl⟩
          · rw [Finset.mem_singleton.mp hw']; exact ⟨ℓ_hi, rfl⟩
        · rw [hq_eq, hTetOrient, hp₀_eq, hi0, hi1, hImgLo]
          exact hU_23_1 _ _ _ _
      · 
        refine ⟨τ_both, {bicIdx M_act u₂ ℓ_hi}, Finset.singleton_nonempty _, ?_, ?_⟩
        · intro w hw
          rw [Finset.mem_singleton.mp hw]; exact ⟨ℓ_hi, rfl⟩
        · rw [hq_eq, hTetOrient, hp₀_eq, hi0, hi1, hImgBoth]
          exact hU_2_13' _ _ _ _
      · 
        refine ⟨τ_both, {bicIdx M_act u₂ ℓ_lo}, Finset.singleton_nonempty _, ?_, ?_⟩
        · intro w hw
          rw [Finset.mem_singleton.mp hw]; exact ⟨ℓ_lo, rfl⟩
        · rw [hq_eq, hTetOrient, hp₀_eq, hi0, hi1, hImgBoth]
          exact hU_2_13 _ _ _ _
      · 
        refine ⟨τ_hi, {bicIdx M_act u₂ ℓ_lo, bicIdx M_act u₂ ℓ_hi}, Finset.insert_nonempty _ _, ?_, ?_⟩
        · intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact ⟨ℓ_lo, rfl⟩
          · rw [Finset.mem_singleton.mp hw']; exact ⟨ℓ_hi, rfl⟩
        · rw [hq_eq, hTetOrient, hp₀_eq, hi0, hi1, hImgHi]
          exact hU_13_2 _ _ _ _
    · 
      rw [hP] at hu₀_p
      cases hu₀_p

  
  have hTagSep : ∀ (h : Fin 3 → ℝ), h 0 < h 1 → h 1 < h 2 →
      ∀ (τ₁ τ₂ : Fin 5), ∃ α β : ℝ,
        (∀ ℓ ∈ tagSet τ₁ ∩ tagSet τ₂, α * h ℓ + β = 0) ∧
        (∀ ℓ ∈ tagSet τ₁ \ tagSet τ₂, 0 < α * h ℓ + β) ∧
        (∀ ℓ ∈ tagSet τ₂, α * h ℓ + β ≤ 0) := by
    intro h hh01 hh12 τ₁ τ₂
    let tagBounds : Fin 5 → Fin 3 × Fin 3 := fun τ =>
      if τ.val = 0 then (0, 0)
      else if τ.val = 1 then (1, 1)
      else if τ.val = 2 then (2, 2)
      else if τ.val = 3 then (0, 1)
      else (1, 2)
    let b₁ := tagBounds τ₁
    let b₂ := tagBounds τ₂
    let ab : ℝ × ℝ :=
      if τ₁ = τ₂ then (0, 0)
      else if b₁.2.val < b₂.1.val then (-1, (h b₁.2 + h b₂.1) / 2)
      else if b₂.2.val < b₁.1.val then (1, -(h b₂.2 + h b₁.1) / 2)
      else if b₁.1.val + b₁.2.val < b₂.1.val + b₂.2.val then (-1, h b₁.2)
      else (1, -h b₂.2)
    refine ⟨ab.1, ab.2, ?_⟩
    fin_cases τ₁ <;> fin_cases τ₂ <;>
      (dsimp only [ab, b₁, b₂, tagBounds, tagSet];
       refine ⟨fun ℓ hℓ => ?_, fun ℓ hℓ => ?_, fun ℓ hℓ => ?_⟩ <;>
         (fin_cases ℓ <;> simp at hℓ ⊢ <;> linarith))

  
  have hDetSwap : ∀ (u_a u_b w : ℝ × ℝ),
      det2D (u_a - u_b) (w - u_b) = -det2D (u_b - u_a) (w - u_a) := by
    intro u_a u_b w
    dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]
    ring
  have hDetPerturb : ∀ (v w p₀ η : ℝ × ℝ) (B : ℝ),
      0 ≤ B → |η.1| ≤ B → |η.2| ≤ B →
      |det2D v ((w + η) - p₀) - det2D v (w - p₀)| ≤ (|v.1| + |v.2|) * B := by
    intro v w p₀ η B _hB hη1 hη2
    have hdiff : det2D v ((w + η) - p₀) - det2D v (w - p₀) = v.1 * η.2 - v.2 * η.1 := by
      dsimp only [det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
      ring
    rw [hdiff]
    calc |v.1 * η.2 - v.2 * η.1|
        = |v.1 * η.2 + -(v.2 * η.1)| := by ring_nf
      _ ≤ |v.1 * η.2| + |-(v.2 * η.1)| := abs_add_le _ _
      _ = |v.1| * |η.2| + |v.2| * |η.1| := by rw [abs_neg, abs_mul, abs_mul]
      _ ≤ |v.1| * B + |v.2| * B :=
          add_le_add (mul_le_mul_of_nonneg_left hη2 (abs_nonneg _))
                     (mul_le_mul_of_nonneg_left hη1 (abs_nonneg _))
      _ = (|v.1| + |v.2|) * B := by ring
  have hR3Comb : ∀ (x y : R3) (r_a r_b : ℝ) (k : Fin 3),
      (r_a • x + r_b • y) k = r_a * x k + r_b * y k := by
    intro x y r_a r_b k
    simp [PiLp.add_apply, PiLp.smul_apply]

  
  have hHalfPinch : ∀ (p i : Fin V_2d.length),
      ((p = a ∧ i = b) ∨ (p = b ∧ i = a)) →
      p ∉ M_act → i ∈ M_act → HasRelaxedTetSep pos q₁ q₂ := by
    intro p i hOrient hp_out hi_in
    have hpi_ne : p ≠ i := by
      rcases hOrient with ⟨hp, hi⟩ | ⟨hp, hi⟩ <;> rw [hp, hi]
      · exact hab
      · exact hab.symm
    have hc₁p : c₁ ≠ p := by rcases hOrient with ⟨hp, _⟩ | ⟨hp, _⟩ <;> rw [hp] <;> assumption
    have hc₁i : c₁ ≠ i := by rcases hOrient with ⟨_, hi⟩ | ⟨_, hi⟩ <;> rw [hi] <;> assumption
    have hc₂p : c₂ ≠ p := by rcases hOrient with ⟨hp, _⟩ | ⟨hp, _⟩ <;> rw [hp] <;> assumption
    have hc₂i : c₂ ≠ i := by rcases hOrient with ⟨_, hi⟩ | ⟨_, hi⟩ <;> rw [hi] <;> assumption
    have hS₁' : ({t₁.1, t₁.2.1, t₁.2.2} : Finset (Fin V_2d.length)) = {p, i, c₁} := by
      rcases hOrient with ⟨hp, hi⟩ | ⟨hp, hi⟩ <;> rw [hp, hi]
      · exact hS₁
      · rw [hS₁]; exact Finset.insert_comm a b {c₁}
    have hS₂' : ({t₂.1, t₂.2.1, t₂.2.2} : Finset (Fin V_2d.length)) = {p, i, c₂} := by
      rcases hOrient with ⟨hp, hi⟩ | ⟨hp, hi⟩ <;> rw [hp, hi]
      · exact hS₂
      · rw [hS₂]; exact Finset.insert_comm a b {c₂}
    let Dtilde₁ : ℝ := det2D (pOf i - pOf p) (pOf c₁ - pOf p)
    let Dtilde₂ : ℝ := det2D (pOf i - pOf p) (pOf c₂ - pOf p)
    have hDtildeProd : Dtilde₁ * Dtilde₂ < 0 := by
      rcases hOrient with ⟨hp, hi⟩ | ⟨hp, hi⟩
      · dsimp only [Dtilde₁, Dtilde₂]; rw [hp, hi]; exact hDetNeg
      · dsimp only [Dtilde₁, Dtilde₂]; rw [hp, hi]
        rw [hDetSwap (pOf a) (pOf b) (pOf c₁), hDetSwap (pOf a) (pOf b) (pOf c₂), neg_mul_neg]
        exact hDetNeg
    have hDtildeAbs₁ : D_pair ≤ |Dtilde₁| := by
      rcases hOrient with ⟨hp, hi⟩ | ⟨hp, hi⟩
      · dsimp only [Dtilde₁]; rw [hp, hi]; exact hD_le₁
      · dsimp only [Dtilde₁]; rw [hp, hi, hDetSwap (pOf a) (pOf b) (pOf c₁), abs_neg]; exact hD_le₁
    have hDtildeAbs₂ : D_pair ≤ |Dtilde₂| := by
      rcases hOrient with ⟨hp, hi⟩ | ⟨hp, hi⟩
      · dsimp only [Dtilde₂]; rw [hp, hi]; exact hD_le₂
      · dsimp only [Dtilde₂]; rw [hp, hi, hDetSwap (pOf a) (pOf b) (pOf c₂), abs_neg]; exact hD_le₂
    have hL1_pi : |(pOf i).1 - (pOf p).1| + |(pOf i).2 - (pOf p).2| ≤ M_ab := by
      rcases hOrient with ⟨hp, hi⟩ | ⟨hp, hi⟩ <;> rw [hp, hi]
      · dsimp only [M_ab]; linarith
      · dsimp only [M_ab]
        rw [abs_sub_comm ((pOf a).1) ((pOf b).1), abs_sub_comm ((pOf a).2) ((pOf b).2)]
        linarith
    have hpi_coord_ne : (pOf i).1 - (pOf p).1 ≠ 0 ∨ (pOf i).2 - (pOf p).2 ≠ 0 := by
      by_contra hBothZero
      rcases not_or.mp hBothZero with ⟨hz1, hz2⟩
      have hz1' : (pOf i).1 - (pOf p).1 = 0 := not_not.mp hz1
      have hz2' : (pOf i).2 - (pOf p).2 = 0 := not_not.mp hz2
      have hDt0 : Dtilde₁ = 0 := by
        dsimp only [Dtilde₁, det2D, Prod.fst_sub, Prod.snd_sub]
        rw [hz1', hz2']
        ring
      rw [hDt0, abs_zero] at hDtildeAbs₁
      linarith
    let σ_tilde : ℝ := if 0 < Dtilde₁ then 1 else -1
    have hDtildeSigns : D_pair ≤ σ_tilde * Dtilde₁ ∧ σ_tilde * Dtilde₂ ≤ -D_pair := by
      rcases mul_neg_iff.mp hDtildeProd with ⟨hpos1, hneg2⟩ | ⟨hneg1, hpos2⟩
      · have hσ : σ_tilde = 1 := by simp only [σ_tilde, hpos1, ↓reduceIte]
        rw [hσ, one_mul, one_mul]
        have ha1 : |Dtilde₁| = Dtilde₁ := abs_of_pos hpos1
        have ha2 : |Dtilde₂| = -Dtilde₂ := abs_of_neg hneg2
        exact ⟨by linarith, by linarith⟩
      · have hσ : σ_tilde = -1 := by simp only [σ_tilde, not_lt_of_gt hneg1, ↓reduceIte]
        rw [hσ, neg_one_mul, neg_one_mul]
        have ha1 : |Dtilde₁| = -Dtilde₁ := abs_of_neg hneg1
        have ha2 : |Dtilde₂| = Dtilde₂ := abs_of_pos hpos2
        exact ⟨by linarith, by linarith⟩
    obtain ⟨τ₁, C₁, hC₁_ne, hC₁_fib, hU₁⟩ :=
      hUnpackHalf t₁ p i c₁ q₁ hc₁p hc₁i hS₁' hp_out hi_in hq₁
    obtain ⟨τ₂, C₂, hC₂_ne, hC₂_fib, hU₂⟩ :=
      hUnpackHalf t₂ p i c₂ q₂ hc₂p hc₂i hS₂' hp_out hi_in hq₂
    let Pi_i : R3 → ℝ × ℝ := fun x =>
      (x 0 - (x 2 - c_min) * (slopes i).1, x 1 - (x 2 - c_min) * (slopes i).2)
    let ψ : R3 → ℝ := fun x => σ_tilde * det2D (pOf i - pOf p) (Pi_i x - pOf p)
    have hPi_p : Pi_i (pos (P p)) = pOf p := by
      obtain ⟨hx0, hx1, hx2⟩ := hPosInact p hp_out ⟨1, by decide⟩
      dsimp only [Pi_i, P]
      rw [hx0, hx1, hx2]
      ext <;> dsimp <;> ring
    have hψ_p : ψ (pos (P p)) = 0 := by
      dsimp only [ψ]
      rw [hPi_p]
      dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]
      ring
    have hPi_i : ∀ ℓ : Fin 3, Pi_i (pos (bicIdx M_act i ℓ)) = pOf i := by
      intro ℓ
      obtain ⟨hx0, hx1, hx2, _⟩ := hPosAct i hi_in ℓ
      dsimp only [Pi_i]
      rw [hx0, hx1, hx2]
      ext <;> dsimp <;> ring
    have hψ_i : ∀ ℓ : Fin 3, ψ (pos (bicIdx M_act i ℓ)) = 0 := by
      intro ℓ
      dsimp only [ψ]
      rw [hPi_i ℓ]
      dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]
      ring
    have hPillarPerturb : ∀ (ck : Fin V_2d.length), (ck = c₁ ∨ ck = c₂) → ∀ ℓ : Fin 3,
        |det2D (pOf i - pOf p) (Pi_i (pos (bicIdx M_act ck ℓ)) - pOf p) -
          det2D (pOf i - pOf p) (pOf ck - pOf p)| < (1 / 4) * D_pair := by
      intro ck hck ℓ
      have hSlopeDiff : |(slopes ck).1 - (slopes i).1| ≤ S_pair ∧
          |(slopes ck).2 - (slopes i).2| ≤ S_pair := by
        have htri1 : |(slopes ck).1 - (slopes i).1| ≤ |(slopes ck).1| + |(slopes i).1| := by
          calc |(slopes ck).1 - (slopes i).1|
              = |(slopes ck).1 + -(slopes i).1| := by ring_nf
            _ ≤ |(slopes ck).1| + |-(slopes i).1| := abs_add_le _ _
            _ = |(slopes ck).1| + |(slopes i).1| := by rw [abs_neg]
        have htri2 : |(slopes ck).2 - (slopes i).2| ≤ |(slopes ck).2| + |(slopes i).2| := by
          calc |(slopes ck).2 - (slopes i).2|
              = |(slopes ck).2 + -(slopes i).2| := by ring_nf
            _ ≤ |(slopes ck).2| + |-(slopes i).2| := abs_add_le _ _
            _ = |(slopes ck).2| + |(slopes i).2| := by rw [abs_neg]
        rcases hOrient with ⟨_, hi⟩ | ⟨_, hi⟩ <;> rcases hck with hck_eq | hck_eq <;>
          (rw [hi, hck_eq] at htri1 htri2 ⊢;
           dsimp only [S_pair];
           exact ⟨by linarith [abs_nonneg (slopes a).1, abs_nonneg (slopes a).2,
                               abs_nonneg (slopes b).1, abs_nonneg (slopes b).2,
                               abs_nonneg (slopes c₁).1, abs_nonneg (slopes c₁).2,
                               abs_nonneg (slopes c₂).1, abs_nonneg (slopes c₂).2],
                  by linarith [abs_nonneg (slopes a).1, abs_nonneg (slopes a).2,
                               abs_nonneg (slopes b).1, abs_nonneg (slopes b).2,
                               abs_nonneg (slopes c₁).1, abs_nonneg (slopes c₁).2,
                               abs_nonneg (slopes c₂).1, abs_nonneg (slopes c₂).2]⟩)
      have h2δS_nn : 0 ≤ 2 * δ * S_pair := by positivity
      by_cases hck_act : ck ∈ M_act
      · obtain ⟨hx0, hx1, hx2, hz_bd⟩ := hPosAct ck hck_act ℓ
        let η : ℝ × ℝ :=
          ((z_lvl ck ℓ - c_min) * ((slopes ck).1 - (slopes i).1),
           (z_lvl ck ℓ - c_min) * ((slopes ck).2 - (slopes i).2))
        have hPi_eq : Pi_i (pos (bicIdx M_act ck ℓ)) = pOf ck + η := by
          dsimp only [Pi_i, η]
          rw [hx0, hx1, hx2]
          ext <;> dsimp <;> ring
        have hη1 : |η.1| ≤ 2 * δ * S_pair := by
          dsimp only [η]
          rw [abs_mul]
          calc |z_lvl ck ℓ - c_min| * |(slopes ck).1 - (slopes i).1|
              ≤ (2 * δ) * S_pair :=
                mul_le_mul hz_bd hSlopeDiff.1 (abs_nonneg _) (by positivity)
            _ = 2 * δ * S_pair := by ring
        have hη2 : |η.2| ≤ 2 * δ * S_pair := by
          dsimp only [η]
          rw [abs_mul]
          calc |z_lvl ck ℓ - c_min| * |(slopes ck).2 - (slopes i).2|
              ≤ (2 * δ) * S_pair :=
                mul_le_mul hz_bd hSlopeDiff.2 (abs_nonneg _) (by positivity)
            _ = 2 * δ * S_pair := by ring
        rw [hPi_eq]
        have h1 := hDetPerturb (pOf i - pOf p) (pOf ck) (pOf p) η (2 * δ * S_pair) h2δS_nn hη1 hη2
        have h2 : (|(pOf i - pOf p).1| + |(pOf i - pOf p).2|) * (2 * δ * S_pair) ≤
            2 * δ * M_ab * S_pair := by
          have hsub : |(pOf i - pOf p).1| + |(pOf i - pOf p).2| ≤ M_ab := hL1_pi
          calc (|(pOf i - pOf p).1| + |(pOf i - pOf p).2|) * (2 * δ * S_pair)
              ≤ M_ab * (2 * δ * S_pair) := mul_le_mul_of_nonneg_right hsub h2δS_nn
            _ = 2 * δ * M_ab * S_pair := by ring
        linarith
      · obtain ⟨hx0, hx1, hx2⟩ := hPosInact ck hck_act ℓ
        have hPi_eq : Pi_i (pos (bicIdx M_act ck ℓ)) = pOf ck := by
          dsimp only [Pi_i]
          rw [hx0, hx1, hx2]
          ext <;> dsimp <;> ring
        rw [hPi_eq, sub_self, abs_zero]
        linarith [hD_pair_pos]
    have hψ_C₁ : ∀ v ∈ C₁, (1 / 2) * D_pair < ψ (pos v) := by
      intro v hv
      obtain ⟨ℓ, rfl⟩ := hC₁_fib v hv
      have hbd := abs_lt.mp (hPillarPerturb c₁ (Or.inl rfl) ℓ)
      dsimp only [ψ]
      by_cases hpos1 : 0 < Dtilde₁
      · have hσ : σ_tilde = 1 := by simp only [σ_tilde, hpos1, ↓reduceIte]
        have hDt : σ_tilde * Dtilde₁ = det2D (pOf i - pOf p) (pOf c₁ - pOf p) := by
          rw [hσ, one_mul]
        rw [hσ, one_mul]
        linarith [hDtildeSigns.1, hDt, hbd.1]
      · have hσ : σ_tilde = -1 := by simp only [σ_tilde, hpos1, ↓reduceIte]
        have hDt : σ_tilde * Dtilde₁ = -det2D (pOf i - pOf p) (pOf c₁ - pOf p) := by
          rw [hσ]; dsimp only [Dtilde₁]; ring
        rw [hσ, neg_one_mul]
        linarith [hDtildeSigns.1, hDt, hbd.2]
    have hψ_C₂ : ∀ v ∈ C₂, ψ (pos v) < -(1 / 2) * D_pair := by
      intro v hv
      obtain ⟨ℓ, rfl⟩ := hC₂_fib v hv
      have hbd := abs_lt.mp (hPillarPerturb c₂ (Or.inr rfl) ℓ)
      dsimp only [ψ]
      by_cases hpos1 : 0 < Dtilde₁
      · have hσ : σ_tilde = 1 := by simp only [σ_tilde, hpos1, ↓reduceIte]
        have hDt : σ_tilde * Dtilde₂ = det2D (pOf i - pOf p) (pOf c₂ - pOf p) := by
          rw [hσ, one_mul]
        rw [hσ, one_mul]
        linarith [hDtildeSigns.2, hDt, hbd.2]
      · have hσ : σ_tilde = -1 := by simp only [σ_tilde, hpos1, ↓reduceIte]
        have hDt : σ_tilde * Dtilde₂ = -det2D (pOf i - pOf p) (pOf c₂ - pOf p) := by
          rw [hσ]; dsimp only [Dtilde₂]; ring
        rw [hσ, neg_one_mul]
        linarith [hDtildeSigns.2, hDt, hbd.1]

    let h_lvl : Fin 3 → ℝ := fun ℓ =>
      if ℓ.val = 0 then -2 * δ
      else if ℓ.val = 1 then z_mid i - c_min
      else 2 * δ
    have hh01 : h_lvl 0 < h_lvl 1 := by
      dsimp only [h_lvl]; norm_num; linarith [(hz_act i hi_in).1]
    have hh12 : h_lvl 1 < h_lvl 2 := by
      dsimp only [h_lvl]; norm_num; linarith [(hz_act i hi_in).2]
    have hZlvlDiff : ∀ ℓ : Fin 3, z_lvl i ℓ - c_min = h_lvl ℓ := by
      intro ℓ; fin_cases ℓ <;> dsimp only [z_lvl, h_lvl] <;> simp
    obtain ⟨α, β, hSepInt, hSepDiff, hSepNeg⟩ := hTagSep h_lvl hh01 hh12 τ₁ τ₂
    let denom : ℝ := ((pOf i).1 - (pOf p).1) ^ 2 + ((pOf i).2 - (pOf p).2) ^ 2
    have hdenom_pos : 0 < denom := by
      dsimp only [denom]
      rcases hpi_coord_ne with h1 | h2
      · linarith [sq_pos_of_ne_zero h1, sq_nonneg ((pOf i).2 - (pOf p).2)]
      · linarith [sq_nonneg ((pOf i).1 - (pOf p).1), sq_pos_of_ne_zero h2]
    have hdenom_ne : denom ≠ 0 := ne_of_gt hdenom_pos
    let ζ_tilde : R3 → ℝ := fun x =>
      α * (x 2 - c_min) +
      β * ((((pOf i).1 - (pOf p).1) * ((Pi_i x).1 - (pOf p).1) +
            ((pOf i).2 - (pOf p).2) * ((Pi_i x).2 - (pOf p).2)) / denom)
    have hζ_p : ζ_tilde (pos (P p)) = 0 := by
      obtain ⟨_, _, hx2⟩ := hPosInact p hp_out ⟨1, by decide⟩
      dsimp only [ζ_tilde]
      rw [hPi_p]
      change α * ((pos (bicIdx M_act p ⟨1, by decide⟩)) 2 - c_min) + _ = 0
      rw [hx2]
      ring
    have hζ_i : ∀ ℓ : Fin 3, ζ_tilde (pos (bicIdx M_act i ℓ)) = α * h_lvl ℓ + β := by
      intro ℓ
      obtain ⟨_, _, hx2, _⟩ := hPosAct i hi_in ℓ
      dsimp only [ζ_tilde]
      rw [hx2, hZlvlDiff ℓ, hPi_i ℓ]
      have hnum : ((pOf i).1 - (pOf p).1) * ((pOf i).1 - (pOf p).1) +
          ((pOf i).2 - (pOf p).2) * ((pOf i).2 - (pOf p).2) = denom := by
        dsimp only [denom]; ring
      rw [hnum, div_self hdenom_ne, mul_one]
    let B_ζ : ℝ :=
      1 + |ζ_tilde (pos q₁.1)| + |ζ_tilde (pos q₁.2.1)| +
          |ζ_tilde (pos q₁.2.2.1)| + |ζ_tilde (pos q₁.2.2.2)| +
          |ζ_tilde (pos q₂.1)| + |ζ_tilde (pos q₂.2.1)| +
          |ζ_tilde (pos q₂.2.2.1)| + |ζ_tilde (pos q₂.2.2.2)|
    have hB_pos : 0 < B_ζ := by
      dsimp only [B_ζ]
      linarith [abs_nonneg (ζ_tilde (pos q₁.1)), abs_nonneg (ζ_tilde (pos q₁.2.1)),
                abs_nonneg (ζ_tilde (pos q₁.2.2.1)), abs_nonneg (ζ_tilde (pos q₁.2.2.2)),
                abs_nonneg (ζ_tilde (pos q₂.1)), abs_nonneg (ζ_tilde (pos q₂.2.1)),
                abs_nonneg (ζ_tilde (pos q₂.2.2.1)), abs_nonneg (ζ_tilde (pos q₂.2.2.2))]
    let κ : ℝ := D_pair / (4 * B_ζ)
    have hκ_pos : 0 < κ := div_pos hD_pair_pos (by linarith)
    have hκ_bound : ∀ v ∈ tetFinset q₁ ∪ tetFinset q₂,
        -(1 / 4) * D_pair < κ * ζ_tilde (pos v) ∧ κ * ζ_tilde (pos v) < (1 / 4) * D_pair := by
      intro v hv
      have hv_lt : |ζ_tilde (pos v)| < B_ζ := by
        simp only [Finset.mem_union, tetFinset, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;>
          (dsimp only [B_ζ];
           linarith [abs_nonneg (ζ_tilde (pos q₁.1)), abs_nonneg (ζ_tilde (pos q₁.2.1)),
                     abs_nonneg (ζ_tilde (pos q₁.2.2.1)), abs_nonneg (ζ_tilde (pos q₁.2.2.2)),
                     abs_nonneg (ζ_tilde (pos q₂.1)), abs_nonneg (ζ_tilde (pos q₂.2.1)),
                     abs_nonneg (ζ_tilde (pos q₂.2.2.1)), abs_nonneg (ζ_tilde (pos q₂.2.2.2))])
      have hmul : |κ * ζ_tilde (pos v)| < (1 / 4) * D_pair := by
        rw [abs_mul, abs_of_pos hκ_pos]
        calc κ * |ζ_tilde (pos v)|
            < κ * B_ζ := mul_lt_mul_of_pos_left hv_lt hκ_pos
          _ = (1 / 4) * D_pair := by
              dsimp only [κ]
              field_simp [ne_of_gt hB_pos]
      have habs := abs_lt.mp hmul
      exact ⟨by linarith [habs.1], habs.2⟩

    have hC₁_disj_U₂ : ∀ w ∈ C₁, w ∉ tetFinset q₂ := by
      intro w hw hw_in
      obtain ⟨ℓ₁, rfl⟩ := hC₁_fib w hw
      rw [hU₂] at hw_in
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hw_in
      rcases hw_in with (heq | hC₂) | ⟨ℓ₂, _, heq⟩
      · exact hc₁p (hBicPillarInj c₁ p ℓ₁ ⟨1, by decide⟩ heq)
      · obtain ⟨ℓ₂, hEq2⟩ := hC₂_fib _ hC₂
        exact hc₁₂ (hBicPillarInj c₁ c₂ ℓ₁ ℓ₂ hEq2)
      · exact hc₁i (hBicPillarInj c₁ i ℓ₁ ℓ₂ heq.symm)

    let φ : R3 → ℝ := fun x => ψ x + κ * ζ_tilde x
    refine ⟨tetFinset q₁, tetFinset q₂, φ, Or.inl ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y r_a r_b hab_sum
      have hra : r_a = 1 - r_b := by linarith
      have h0 := hR3Comb x y r_a r_b 0
      have h1 := hR3Comb x y r_a r_b 1
      have h2 := hR3Comb x y r_a r_b 2
      dsimp only [φ, ψ, ζ_tilde, Pi_i, det2D, Prod.fst_sub, Prod.snd_sub]
      rw [h0, h1, h2, hra]
      ring
    · rcases hC₁_ne with ⟨w₁, hw₁⟩
      refine ⟨w₁, Finset.mem_sdiff.mpr ⟨?_, hC₁_disj_U₂ w₁ hw₁⟩⟩
      rw [hU₁]
      exact Finset.mem_union_left _ (Finset.mem_union_right _ hw₁)
    · intro v hv
      rcases Finset.mem_inter.mp hv with ⟨hv₁, hv₂⟩
      rw [hU₁] at hv₁
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hv₁
      rcases hv₁ with (rfl | hvC₁) | ⟨ℓ₁, hℓ₁, rfl⟩
      · dsimp only [φ]
        rw [hψ_p, hζ_p]
        ring
      · exact absurd hv₂ (hC₁_disj_U₂ v hvC₁)
      · rw [hU₂] at hv₂
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hv₂
        rcases hv₂ with (heq | hvC₂) | ⟨ℓ₂, hℓ₂, heq⟩
        · exact absurd (hBicPillarInj i p ℓ₁ ⟨1, by decide⟩ heq).symm hpi_ne
        · obtain ⟨ℓ_c, hEqc⟩ := hC₂_fib _ hvC₂
          exact absurd (hBicPillarInj i c₂ ℓ₁ ℓ_c hEqc).symm hc₂i
        · have hℓ_eq : ℓ₂ = ℓ₁ := hBicLvlInj i hi_in ℓ₂ ℓ₁ heq
          have hℓ_inter : ℓ₁ ∈ tagSet τ₁ ∩ tagSet τ₂ :=
            Finset.mem_inter.mpr ⟨hℓ₁, hℓ_eq ▸ hℓ₂⟩
          dsimp only [φ]
          rw [hψ_i ℓ₁, hζ_i ℓ₁, hSepInt ℓ₁ hℓ_inter]
          ring
    · intro v hv
      rcases Finset.mem_sdiff.mp hv with ⟨hv₁, hv_not₂⟩
      have hv_union : v ∈ tetFinset q₁ ∪ tetFinset q₂ := Finset.mem_union_left _ hv₁
      rw [hU₁] at hv₁
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hv₁
      rcases hv₁ with (rfl | hvC₁) | ⟨ℓ₁, hℓ₁, rfl⟩
      · exfalso
        apply hv_not₂
        rw [hU₂]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
      · have h1 := hψ_C₁ v hvC₁
        have h2 := (hκ_bound v hv_union).1
        dsimp only [φ]
        linarith
      · have hℓ₁_not₂ : ℓ₁ ∉ tagSet τ₂ := by
          intro hℓ₂
          apply hv_not₂
          rw [hU₂]
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hℓ₂)
        have hpos_sep : 0 < α * h_lvl ℓ₁ + β :=
          hSepDiff ℓ₁ (Finset.mem_sdiff.mpr ⟨hℓ₁, hℓ₁_not₂⟩)
        dsimp only [φ]
        rw [hψ_i ℓ₁, hζ_i ℓ₁, zero_add]
        exact mul_pos hκ_pos hpos_sep
    · intro v hv₂
      have hv_union : v ∈ tetFinset q₁ ∪ tetFinset q₂ := Finset.mem_union_right _ hv₂
      rw [hU₂] at hv₂
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hv₂
      rcases hv₂ with (rfl | hvC₂) | ⟨ℓ₂, hℓ₂, rfl⟩
      · dsimp only [φ]
        rw [hψ_p, hζ_p]
        linarith
      · have h1 := hψ_C₂ v hvC₂
        have h2 := (hκ_bound v hv_union).2
        dsimp only [φ]
        linarith
      · have hle_sep : α * h_lvl ℓ₂ + β ≤ 0 := hSepNeg ℓ₂ hℓ₂
        dsimp only [φ]
        rw [hψ_i ℓ₂, hζ_i ℓ₂, zero_add]
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hκ_pos) hle_sep

  
  by_cases ha : a ∈ M_act <;> by_cases hb : b ∈ M_act
  · exact absurd ⟨ha, hb⟩ hNotBoth
  · exact hHalfPinch b a (Or.inr ⟨rfl, rfl⟩) hb ha
  · exact hHalfPinch a b (Or.inl ⟨rfl, rfl⟩) ha hb
  · 
    obtain ⟨hc₁_in, ℓ_lo₁, ℓ_hi₁, hU₁⟩ :=
      hUnpackDouble t₁ a b c₁ q₁ hab hS₁ hAct₁ ha hb hq₁
    obtain ⟨hc₂_in, ℓ_lo₂, ℓ_hi₂, hU₂⟩ :=
      hUnpackDouble t₂ a b c₂ q₂ hab hS₂ hAct₂ ha hb hq₂
    let σ : ℝ := if 0 < D₂₁ then 1 else -1
    have hDSigns : D_pair ≤ σ * D₂₁ ∧ σ * D₂₂ ≤ -D_pair := by
      rcases hDetCases with ⟨hpos1, hneg2⟩ | ⟨hneg1, hpos2⟩
      · have hσ : σ = 1 := by simp only [σ, hpos1, ↓reduceIte]
        rw [hσ, one_mul, one_mul]
        have ha1 : |D₂₁| = D₂₁ := abs_of_pos hpos1
        have ha2 : |D₂₂| = -D₂₂ := abs_of_neg hneg2
        exact ⟨by linarith, by linarith⟩
      · have hσ : σ = -1 := by simp only [σ, not_lt_of_gt hneg1, ↓reduceIte]
        rw [hσ, neg_one_mul, neg_one_mul]
        have ha1 : |D₂₁| = -D₂₁ := abs_of_neg hneg1
        have ha2 : |D₂₂| = D₂₂ := abs_of_pos hpos2
        exact ⟨by linarith, by linarith⟩
    let φ : R3 → ℝ := fun x => σ * det2D (pOf b - pOf a) (projXY x - pOf a)
    have hφ_Pa : φ (pos (P a)) = 0 := by
      obtain ⟨hx0, hx1, _⟩ := hPosInact a ha ⟨1, by decide⟩
      dsimp only [φ, projXY, P, det2D, Prod.fst_sub, Prod.snd_sub]
      rw [hx0, hx1]
      ring
    have hφ_Pb : φ (pos (P b)) = 0 := by
      obtain ⟨hx0, hx1, _⟩ := hPosInact b hb ⟨1, by decide⟩
      dsimp only [φ, projXY, P, det2D, Prod.fst_sub, Prod.snd_sub]
      rw [hx0, hx1]
      ring
    have hDoublePerturb : ∀ (ck : Fin V_2d.length), ck ∈ M_act → (ck = c₁ ∨ ck = c₂) → ∀ ℓ : Fin 3,
        |det2D (pOf b - pOf a) (projXY (pos (bicIdx M_act ck ℓ)) - pOf a) -
          det2D (pOf b - pOf a) (pOf ck - pOf a)| < (1 / 4) * D_pair := by
      intro ck hck_in hck ℓ
      obtain ⟨hx0, hx1, _, hz_bd⟩ := hPosAct ck hck_in ℓ
      have hSlopeCk : |(slopes ck).1| ≤ S_pair ∧ |(slopes ck).2| ≤ S_pair := by
        rcases hck with hck_eq | hck_eq <;>
          (rw [hck_eq];
           dsimp only [S_pair];
           exact ⟨by linarith [abs_nonneg (slopes a).1, abs_nonneg (slopes a).2,
                               abs_nonneg (slopes b).1, abs_nonneg (slopes b).2,
                               abs_nonneg (slopes c₁).1, abs_nonneg (slopes c₁).2,
                               abs_nonneg (slopes c₂).1, abs_nonneg (slopes c₂).2],
                  by linarith [abs_nonneg (slopes a).1, abs_nonneg (slopes a).2,
                               abs_nonneg (slopes b).1, abs_nonneg (slopes b).2,
                               abs_nonneg (slopes c₁).1, abs_nonneg (slopes c₁).2,
                               abs_nonneg (slopes c₂).1, abs_nonneg (slopes c₂).2]⟩)
      have h2δS_nn : 0 ≤ 2 * δ * S_pair := by positivity
      let η : ℝ × ℝ := ((z_lvl ck ℓ - c_min) * (slopes ck).1, (z_lvl ck ℓ - c_min) * (slopes ck).2)
      have hProjEq : projXY (pos (bicIdx M_act ck ℓ)) = pOf ck + η := by
        dsimp only [projXY, η]
        rw [hx0, hx1]
        ext <;> dsimp
      have hη1 : |η.1| ≤ 2 * δ * S_pair := by
        dsimp only [η]
        rw [abs_mul]
        calc |z_lvl ck ℓ - c_min| * |(slopes ck).1|
            ≤ (2 * δ) * S_pair := mul_le_mul hz_bd hSlopeCk.1 (abs_nonneg _) (by positivity)
          _ = 2 * δ * S_pair := by ring
      have hη2 : |η.2| ≤ 2 * δ * S_pair := by
        dsimp only [η]
        rw [abs_mul]
        calc |z_lvl ck ℓ - c_min| * |(slopes ck).2|
            ≤ (2 * δ) * S_pair := mul_le_mul hz_bd hSlopeCk.2 (abs_nonneg _) (by positivity)
          _ = 2 * δ * S_pair := by ring
      rw [hProjEq]
      have h1 := hDetPerturb (pOf b - pOf a) (pOf ck) (pOf a) η (2 * δ * S_pair) h2δS_nn hη1 hη2
      have h2 : (|(pOf b - pOf a).1| + |(pOf b - pOf a).2|) * (2 * δ * S_pair) ≤
          2 * δ * M_ab * S_pair := by
        have hsub : |(pOf b - pOf a).1| + |(pOf b - pOf a).2| ≤ M_ab := by
          dsimp only [M_ab, Prod.fst_sub, Prod.snd_sub]; linarith
        calc (|(pOf b - pOf a).1| + |(pOf b - pOf a).2|) * (2 * δ * S_pair)
            ≤ M_ab * (2 * δ * S_pair) := mul_le_mul_of_nonneg_right hsub h2δS_nn
          _ = 2 * δ * M_ab * S_pair := by ring
      linarith
    have hc₁_not_U₂ : ∀ ℓ : Fin 3, bicIdx M_act c₁ ℓ ∉ tetFinset q₂ := by
      intro ℓ h_in
      rw [hU₂] at h_in
      simp only [Finset.mem_insert, Finset.mem_singleton] at h_in
      rcases h_in with heq | heq | heq | heq
      · exact hc₁a (hBicPillarInj c₁ a ℓ ⟨1, by decide⟩ heq)
      · exact hc₁b (hBicPillarInj c₁ b ℓ ⟨1, by decide⟩ heq)
      · exact hc₁₂ (hBicPillarInj c₁ c₂ ℓ ℓ_lo₂ heq)
      · exact hc₁₂ (hBicPillarInj c₁ c₂ ℓ ℓ_hi₂ heq)
    refine ⟨tetFinset q₁, tetFinset q₂, φ, Or.inl ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y r_a r_b hab_sum
      have hra : r_a = 1 - r_b := by linarith
      have h0 := hR3Comb x y r_a r_b 0
      have h1 := hR3Comb x y r_a r_b 1
      dsimp only [φ, projXY, det2D, Prod.fst_sub, Prod.snd_sub]
      rw [h0, h1, hra]
      ring
    · refine ⟨bicIdx M_act c₁ ℓ_lo₁, Finset.mem_sdiff.mpr ⟨?_, hc₁_not_U₂ ℓ_lo₁⟩⟩
      rw [hU₁]
      simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
    · intro v hv
      rcases Finset.mem_inter.mp hv with ⟨hv₁, hv₂⟩
      rw [hU₁] at hv₁
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv₁
      rcases hv₁ with rfl | rfl | rfl | rfl
      · exact hφ_Pa
      · exact hφ_Pb
      · exact absurd hv₂ (hc₁_not_U₂ ℓ_lo₁)
      · exact absurd hv₂ (hc₁_not_U₂ ℓ_hi₁)
    · intro v hv
      rcases Finset.mem_sdiff.mp hv with ⟨hv₁, hv_not₂⟩
      rw [hU₁] at hv₁
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv₁
      have h_c₁_pos : ∀ ℓ : Fin 3, 0 < φ (pos (bicIdx M_act c₁ ℓ)) := by
        intro ℓ
        have hbd := abs_lt.mp (hDoublePerturb c₁ hc₁_in (Or.inl rfl) ℓ)
        dsimp only [φ]
        by_cases hpos1 : 0 < D₂₁
        · have hσ : σ = 1 := by simp only [σ, hpos1, ↓reduceIte]
          have hDt : σ * D₂₁ = det2D (pOf b - pOf a) (pOf c₁ - pOf a) := by
            rw [hσ, one_mul]
          rw [hσ, one_mul]
          linarith [hDSigns.1, hDt, hbd.1]
        · have hσ : σ = -1 := by simp only [σ, hpos1, ↓reduceIte]
          have hDt : σ * D₂₁ = -det2D (pOf b - pOf a) (pOf c₁ - pOf a) := by
            rw [hσ]; dsimp only [D₂₁]; ring
          rw [hσ, neg_one_mul]
          linarith [hDSigns.1, hDt, hbd.2]
      rcases hv₁ with rfl | rfl | rfl | rfl
      · exfalso; apply hv_not₂; rw [hU₂]; simp
      · exfalso; apply hv_not₂; rw [hU₂]; simp
      · exact h_c₁_pos ℓ_lo₁
      · exact h_c₁_pos ℓ_hi₁
    · intro v hv₂
      rw [hU₂] at hv₂
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv₂
      have h_c₂_le : ∀ ℓ : Fin 3, φ (pos (bicIdx M_act c₂ ℓ)) ≤ 0 := by
        intro ℓ
        have hbd := abs_lt.mp (hDoublePerturb c₂ hc₂_in (Or.inr rfl) ℓ)
        dsimp only [φ]
        by_cases hpos1 : 0 < D₂₁
        · have hσ : σ = 1 := by simp only [σ, hpos1, ↓reduceIte]
          have hDt : σ * D₂₂ = det2D (pOf b - pOf a) (pOf c₂ - pOf a) := by
            rw [hσ, one_mul]
          rw [hσ, one_mul]
          linarith [hDSigns.2, hDt, hbd.2]
        · have hσ : σ = -1 := by simp only [σ, hpos1, ↓reduceIte]
          have hDt : σ * D₂₂ = -det2D (pOf b - pOf a) (pOf c₂ - pOf a) := by
            rw [hσ]; dsimp only [D₂₂]; ring
          rw [hσ, neg_one_mul]
          linarith [hDSigns.2, hDt, hbd.1]
      rcases hv₂ with rfl | rfl | rfl | rfl
      · linarith [hφ_Pa]
      · linarith [hφ_Pb]
      · exact h_c₂_le ℓ_lo₂
      · exact h_c₂_le ℓ_hi₂

