import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.OneHandle.Part16

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem sd2_planar_cycle_orientation_and_simple_poly : (∀ {α : Type} {N : ℕ} (F A B : Finset (Fin N))
       (minV : α → Finset (Fin N))
       (y_corner : Finset (Fin N) → α)
       (chOf : Finset (Fin N) → List α),
      F.card = 4 →
      A.Nonempty →
      B.Nonempty →
      Disjoint A B →
      F = A ∪ B →
      (∀ E : Finset (Fin N),
        E ⊆ F → (E ∩ A).Nonempty → (E ∩ B).Nonempty → E.card = 2 →
          minV (y_corner E) = E) →
      (∀ F' : Finset (Fin N),
        F' ⊆ F → (F' ∩ A).Nonempty → (F' ∩ B).Nonempty → F'.card = 3 →
        (let ch := chOf F';
         2 ≤ ch.length ∧
         ch.Nodup ∧
         (∀ (h0 : 0 < ch.length) (hL : ch.length - 1 < ch.length) (v : α),
           (v = ch[0]'h0 ∨ v = ch[ch.length - 1]'hL) ↔
             (∃ E : Finset (Fin N),
               E ⊆ F' ∧ (E ∩ A).Nonempty ∧ (E ∩ B).Nonempty ∧ E.card = 2 ∧
                 v = y_corner E)) ∧
         (∀ (k : ℕ) (hk : k < ch.length),
           0 < k → k < ch.length - 1 → minV (ch[k]'hk) = F'))) →
      ∃ C : List α,
        3 ≤ C.length ∧
        C.Nodup ∧
        (∀ v ∈ C, ∃ F' : Finset (Fin N),
          F' ⊆ F ∧ (F' ∩ A).Nonempty ∧ (F' ∩ B).Nonempty ∧ F'.card = 3 ∧ v ∈ chOf F') ∧
        (∀ S : Set α,
          (∃ i : Fin C.length,
            S = {C[i.val]'i.isLt,
                 C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))}) ↔
          (∃ F' : Finset (Fin N),
            F' ⊆ F ∧ (F' ∩ A).Nonempty ∧ (F' ∩ B).Nonempty ∧ F'.card = 3 ∧
              ∃ (k : ℕ) (hk : k + 1 < (chOf F').length),
                S = {(chOf F')[k]'(Nat.lt_of_succ_lt hk), (chOf F')[k + 1]'hk}))) ∧
    (∀ (tris₂ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (C : List (ℝ × ℝ)),
      tris₂ ≠ [] →
      tris₂.Nodup →
      (let dirE : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
         tris₂.flatMap (fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]);
       dirE.Nodup →
       (∀ t ∈ tris₂, 0 < det2D (t.2.1 - t.1) (t.2.2 - t.1)) →
       (∀ t₁ ∈ tris₂, ∀ t₂ ∈ tris₂,
         triHull2D t₁ ∩ triHull2D t₂ =
           convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set (ℝ × ℝ)) ∩
                         {t₂.1, t₂.2.1, t₂.2.2})) →
       3 ≤ C.length →
       C.Nodup →
       (∀ d ∈ dirE, (d.2, d.1) ∉ dirE →
         ∃ i : Fin C.length,
           ({d.1, d.2} : Set (ℝ × ℝ)) =
             {C[i.val]'i.isLt,
              C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))}) →
       (∀ i : Fin C.length,
         ∃ d ∈ dirE, (d.2, d.1) ∉ dirE ∧
           ({d.1, d.2} : Set (ℝ × ℝ)) =
             {C[i.val]'i.isLt,
              C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))}) →
       ∃ Q : List (ℝ × ℝ),
         IsSimplePoly2D Q ∧
         (∀ i : Fin Q.length,
           (Q[i.val]'i.isLt,
            Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∈ dirE) ∧
         (∀ e ∈ dirE,
           (e.2, e.1) ∉ dirE ↔
             ∃ i : Fin Q.length,
               e = (Q[i.val]'i.isLt,
                    Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))))) :=
by
  have s1_transport : ∀ {N : ℕ} (F A B : Finset (Fin N))
      (g : Fin 4 ↪ Fin N) (A₀ B₀ : Finset (Fin 4))
      (K : ℕ) (_ : 3 ≤ K) (E₀ F₀ : Fin K → Finset (Fin 4)),
      F = Finset.univ.map g →
      A = A₀.map g →
      B = B₀.map g →
      (∀ r₁ r₂ : Fin K, E₀ r₁ = E₀ r₂ → r₁ = r₂) →
      (∀ r₁ r₂ : Fin K, F₀ r₁ = F₀ r₂ → r₁ = r₂) →
      (∀ r : Fin K,
        (E₀ r ∩ A₀).Nonempty ∧ (E₀ r ∩ B₀).Nonempty ∧ (E₀ r).card = 2) →
      (∀ S₀ : Finset (Fin 4),
        ((S₀ ∩ A₀).Nonempty ∧ (S₀ ∩ B₀).Nonempty ∧ S₀.card = 3) ↔
          ∃ r : Fin K, S₀ = F₀ r) →
      (∀ (r : Fin K) (S₀ : Finset (Fin 4)),
        (S₀ ⊆ F₀ r ∧ (S₀ ∩ A₀).Nonempty ∧ (S₀ ∩ B₀).Nonempty ∧ S₀.card = 2) ↔
          (S₀ = E₀ r ∨
           S₀ = E₀ ⟨(r.val + 1) % K, Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)⟩)) →
      ∃ (K' : ℕ) (_ : 3 ≤ K') (E_seq F_seq : Fin K' → Finset (Fin N)),
        Function.Injective E_seq ∧
        Function.Injective F_seq ∧
        (∀ r : Fin K',
          E_seq r ⊆ F ∧ (E_seq r ∩ A).Nonempty ∧ (E_seq r ∩ B).Nonempty ∧ (E_seq r).card = 2) ∧
        (∀ F' : Finset (Fin N),
          (F' ⊆ F ∧ (F' ∩ A).Nonempty ∧ (F' ∩ B).Nonempty ∧ F'.card = 3) ↔
            ∃ r : Fin K', F' = F_seq r) ∧
        (∀ (r : Fin K') (E : Finset (Fin N)),
          (E ⊆ F_seq r ∧ (E ∩ A).Nonempty ∧ (E ∩ B).Nonempty ∧ E.card = 2) ↔
            (E = E_seq r ∨
             E = E_seq ⟨(r.val + 1) % K', Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)⟩)) := by
    intro N F A B g A₀ B₀ K hK E₀ F₀ hF hA hB hE₀_inj hF₀_inj hE₀_prop hF₀_iff hEF₀_iff
    have hInterNe : ∀ X₀ Y₀ : Finset (Fin 4),
        ((X₀.map g) ∩ (Y₀.map g)).Nonempty ↔ (X₀ ∩ Y₀).Nonempty := by
      intro X₀ Y₀
      constructor
      · rintro ⟨x, hx⟩
        rcases Finset.mem_inter.mp hx with ⟨hxX, hxY⟩
        rcases Finset.mem_map.mp hxX with ⟨i, hiX, rfl⟩
        rcases Finset.mem_map.mp hxY with ⟨j, hjY, hij⟩
        cases g.injective hij
        exact ⟨i, Finset.mem_inter.mpr ⟨hiX, hjY⟩⟩
      · rintro ⟨i, hi⟩
        rcases Finset.mem_inter.mp hi with ⟨hiX, hiY⟩
        exact ⟨g i, Finset.mem_inter.mpr ⟨Finset.mem_map_of_mem g hiX, Finset.mem_map_of_mem g hiY⟩⟩
    have hPull : ∀ S : Finset (Fin N), S ⊆ F → ∃ S₀ : Finset (Fin 4), S = S₀.map g := by
      intro S hSF
      refine ⟨Finset.univ.filter (fun i : Fin 4 => g i ∈ S), ?_⟩
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx
        have hxF : x ∈ Finset.univ.map g := hF ▸ hSF hx
        rcases Finset.mem_map.mp hxF with ⟨i, _, rfl⟩
        exact ⟨i, hx, rfl⟩
      · rintro ⟨i, hiS, rfl⟩
        exact hiS
    let E_seq : Fin K → Finset (Fin N) := fun r => (E₀ r).map g
    let F_seq : Fin K → Finset (Fin N) := fun r => (F₀ r).map g
    refine ⟨K, hK, E_seq, F_seq, ?_, ?_, ?_, ?_, ?_⟩
    · intro r₁ r₂ hEq
      exact hE₀_inj r₁ r₂ (Finset.map_inj.mp hEq)
    · intro r₁ r₂ hEq
      exact hF₀_inj r₁ r₂ (Finset.map_inj.mp hEq)
    · intro r
      obtain ⟨hEA, hEB, hEc⟩ := hE₀_prop r
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hF]; exact Finset.map_subset_map.mpr (Finset.subset_univ _)
      · rw [hA]; exact (hInterNe (E₀ r) A₀).mpr hEA
      · rw [hB]; exact (hInterNe (E₀ r) B₀).mpr hEB
      · rw [Finset.card_map]; exact hEc
    · intro F'
      constructor
      · rintro ⟨hF'F, hF'A, hF'B, hF'c⟩
        obtain ⟨S₀, rfl⟩ := hPull F' hF'F
        rw [hA] at hF'A; rw [hB] at hF'B; rw [Finset.card_map] at hF'c
        obtain ⟨r, rfl⟩ := (hF₀_iff S₀).mp ⟨(hInterNe S₀ A₀).mp hF'A, (hInterNe S₀ B₀).mp hF'B, hF'c⟩
        exact ⟨r, rfl⟩
      · rintro ⟨r, rfl⟩
        obtain ⟨hFA, hFB, hFc⟩ := (hF₀_iff (F₀ r)).mpr ⟨r, rfl⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hF]; exact Finset.map_subset_map.mpr (Finset.subset_univ _)
        · rw [hA]; exact (hInterNe (F₀ r) A₀).mpr hFA
        · rw [hB]; exact (hInterNe (F₀ r) B₀).mpr hFB
        · rw [Finset.card_map]; exact hFc
    · intro r E
      constructor
      · rintro ⟨hEF_r, hEA, hEB, hEc⟩
        have hFrF : F_seq r ⊆ F := by
          rw [hF]; exact Finset.map_subset_map.mpr (Finset.subset_univ _)
        obtain ⟨S₀, rfl⟩ := hPull E (Finset.Subset.trans hEF_r hFrF)
        have hSub₀ : S₀ ⊆ F₀ r := Finset.map_subset_map.mp hEF_r
        rw [hA] at hEA; rw [hB] at hEB; rw [Finset.card_map] at hEc
        have hOr := (hEF₀_iff r S₀).mp ⟨hSub₀, (hInterNe S₀ A₀).mp hEA, (hInterNe S₀ B₀).mp hEB, hEc⟩
        rcases hOr with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · intro hOr
        have hS₀ : ∃ S₀ : Finset (Fin 4), E = S₀.map g ∧
            (S₀ = E₀ r ∨ S₀ = E₀ ⟨(r.val + 1) % K, Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)⟩) := by
          rcases hOr with rfl | rfl
          · exact ⟨E₀ r, rfl, Or.inl rfl⟩
          · exact ⟨E₀ ⟨(r.val + 1) % K, Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)⟩, rfl, Or.inr rfl⟩
        rcases hS₀ with ⟨S₀, rfl, hOr₀⟩
        obtain ⟨hSub₀, hEA₀, hEB₀, hEc₀⟩ := (hEF₀_iff r S₀).mpr hOr₀
        refine ⟨Finset.map_subset_map.mpr hSub₀, ?_, ?_, ?_⟩
        · rw [hA]; exact (hInterNe S₀ A₀).mpr hEA₀
        · rw [hB]; exact (hInterNe S₀ B₀).mpr hEB₀
        · rw [Finset.card_map]; exact hEc₀
  constructor
  · 
    intro α N F A B minV y_corner chOf hF4 hAne hBne hDisj hUnion hCorner hChain
    have hS1 : ∃ (K : ℕ) (_ : 3 ≤ K) (E_seq F_seq : Fin K → Finset (Fin N)),
        Function.Injective E_seq ∧
        Function.Injective F_seq ∧
        (∀ r : Fin K,
          E_seq r ⊆ F ∧ (E_seq r ∩ A).Nonempty ∧ (E_seq r ∩ B).Nonempty ∧ (E_seq r).card = 2) ∧
        (∀ F' : Finset (Fin N),
          (F' ⊆ F ∧ (F' ∩ A).Nonempty ∧ (F' ∩ B).Nonempty ∧ F'.card = 3) ↔
            ∃ r : Fin K, F' = F_seq r) ∧
        (∀ (r : Fin K) (E : Finset (Fin N)),
          (E ⊆ F_seq r ∧ (E ∩ A).Nonempty ∧ (E ∩ B).Nonempty ∧ E.card = 2) ↔
            (E = E_seq r ∨
             E = E_seq ⟨(r.val + 1) % K, Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)⟩)) := by
      have h31 : ∀ (F' A' B' : Finset (Fin N)),
          A'.card = 3 → B'.card = 1 → Disjoint A' B' → F' = A' ∪ B' →
          ∃ (K : ℕ) (_ : 3 ≤ K) (E_seq F_seq : Fin K → Finset (Fin N)),
            Function.Injective E_seq ∧
            Function.Injective F_seq ∧
            (∀ r : Fin K,
              E_seq r ⊆ F' ∧ (E_seq r ∩ A').Nonempty ∧ (E_seq r ∩ B').Nonempty ∧ (E_seq r).card = 2) ∧
            (∀ G : Finset (Fin N),
              (G ⊆ F' ∧ (G ∩ A').Nonempty ∧ (G ∩ B').Nonempty ∧ G.card = 3) ↔
                ∃ r : Fin K, G = F_seq r) ∧
            (∀ (r : Fin K) (E : Finset (Fin N)),
              (E ⊆ F_seq r ∧ (E ∩ A').Nonempty ∧ (E ∩ B').Nonempty ∧ E.card = 2) ↔
                (E = E_seq r ∨
                 E = E_seq ⟨(r.val + 1) % K, Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)⟩)) := by
        intro F' A' B' hA3 hB1 hDisj' hUnion'
        rcases Finset.card_eq_three.mp hA3 with ⟨a₀, a₁, a₂, ha01, ha02, ha12, rfl⟩
        rcases Finset.card_eq_one.mp hB1 with ⟨b₀, rfl⟩
        have hb_not : b₀ ∉ ({a₀, a₁, a₂} : Finset (Fin N)) :=
          Finset.disjoint_singleton_right.mp hDisj'
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb_not
        rcases hb_not with ⟨hb0, hb1, hb2⟩
        let fn : Fin 4 → Fin N := ![a₀, a₁, a₂, b₀]
        have hInj : Function.Injective fn := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp [fn] at hij ⊢ <;> tauto
        let g : Fin 4 ↪ Fin N := ⟨fn, hInj⟩
        let A₀ : Finset (Fin 4) := {0, 1, 2}
        let B₀ : Finset (Fin 4) := {3}
        let E₀ : Fin 3 → Finset (Fin 4) := ![{0, 3}, {1, 3}, {2, 3}]
        let F₀ : Fin 3 → Finset (Fin 4) := ![{0, 1, 3}, {1, 2, 3}, {2, 0, 3}]
        have hA_eq : ({a₀, a₁, a₂} : Finset (Fin N)) = A₀.map g := by
          ext x; simp [A₀, g, fn]
        have hB_eq : ({b₀} : Finset (Fin N)) = B₀.map g := by
          ext x; simp [B₀, g, fn]
        have hF_eq : F' = Finset.univ.map g := by
          rw [hUnion']; ext x; simp [g, fn, Fin.exists_fin_succ]; tauto
        exact s1_transport F' {a₀, a₁, a₂} {b₀} g A₀ B₀ 3 (by decide) E₀ F₀
          hF_eq hA_eq hB_eq (by decide) (by decide) (by decide) (by decide) (by decide)
      have hSum : A.card + B.card = 4 := by
        rw [← Finset.card_union_of_disjoint hDisj, ← hUnion, hF4]
      have hAp : 1 ≤ A.card := Finset.card_pos.mpr hAne
      have hBp : 1 ≤ B.card := Finset.card_pos.mpr hBne
      have hCases : (A.card = 3 ∧ B.card = 1) ∨ (A.card = 1 ∧ B.card = 3) ∨ (A.card = 2 ∧ B.card = 2) := by
        omega
      rcases hCases with ⟨hA3, hB1⟩ | ⟨hA1, hB3⟩ | ⟨hA2, hB2⟩
      · exact h31 F A B hA3 hB1 hDisj hUnion
      · obtain ⟨K, hK, E_seq, F_seq, hEi, hFi, hEp, hFiff, hEFiff⟩ :=
          h31 F B A hB3 hA1 hDisj.symm (by rw [hUnion, Finset.union_comm])
        refine ⟨K, hK, E_seq, F_seq, hEi, hFi, ?_, ?_, ?_⟩
        · intro r; obtain ⟨h1, h2, h3, h4⟩ := hEp r; exact ⟨h1, h3, h2, h4⟩
        · intro F'; rw [← hFiff F']; tauto
        · intro r E; rw [← hEFiff r E]; tauto
      · rcases Finset.card_eq_two.mp hA2 with ⟨a₀, a₁, ha01, rfl⟩
        rcases Finset.card_eq_two.mp hB2 with ⟨b₀, b₁, hb01, rfl⟩
        have hb0_not : b₀ ∉ ({a₀, a₁} : Finset (Fin N)) :=
          Finset.disjoint_right.mp hDisj (by simp)
        have hb1_not : b₁ ∉ ({a₀, a₁} : Finset (Fin N)) :=
          Finset.disjoint_right.mp hDisj (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb0_not hb1_not
        let fn : Fin 4 → Fin N := ![a₀, a₁, b₀, b₁]
        have hInj : Function.Injective fn := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp [fn] at hij ⊢ <;> tauto
        let g : Fin 4 ↪ Fin N := ⟨fn, hInj⟩
        let A₀ : Finset (Fin 4) := {0, 1}
        let B₀ : Finset (Fin 4) := {2, 3}
        let E₀ : Fin 4 → Finset (Fin 4) := ![{0, 2}, {1, 2}, {1, 3}, {0, 3}]
        let F₀ : Fin 4 → Finset (Fin 4) := ![{0, 1, 2}, {1, 2, 3}, {0, 1, 3}, {0, 2, 3}]
        have hA_eq : ({a₀, a₁} : Finset (Fin N)) = A₀.map g := by
          ext x; simp [A₀, g, fn]
        have hB_eq : ({b₀, b₁} : Finset (Fin N)) = B₀.map g := by
          ext x; simp [B₀, g, fn]
        have hF_eq : F = Finset.univ.map g := by
          rw [hUnion]; ext x; simp [g, fn, Fin.exists_fin_succ]; tauto
        exact s1_transport F {a₀, a₁} {b₀, b₁} g A₀ B₀ 4 (by decide) E₀ F₀
          hF_eq hA_eq hB_eq (by decide) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨K, hK, E_seq, F_seq, hEi, hFi, hEp, hFiff, hEFiff⟩ := hS1
    classical
    let c : Fin K → α := fun r => y_corner (E_seq r)
    let rawCh : Fin K → List α := fun r => chOf (F_seq r)
    have hF_prop : ∀ r : Fin K,
        F_seq r ⊆ F ∧ (F_seq r ∩ A).Nonempty ∧ (F_seq r ∩ B).Nonempty ∧ (F_seq r).card = 3 :=
      fun r => (hFiff (F_seq r)).mpr ⟨r, rfl⟩
    have hefDisj : ∀ r₁ r₂ : Fin K, E_seq r₁ ≠ F_seq r₂ := by
      intro r₁ r₂ hEq
      have hc2 := (hEp r₁).2.2.2
      have hc3 := (hF_prop r₂).2.2.2
      rw [hEq] at hc2
      omega
    have hcTag : ∀ r : Fin K, minV (c r) = E_seq r := by
      intro r
      obtain ⟨h1, h2, h3, h4⟩ := hEp r
      exact hCorner (E_seq r) h1 h2 h3 h4
    have hRaw : ∀ r : Fin K,
        let ch := rawCh r
        2 ≤ ch.length ∧
        ch.Nodup ∧
        (∀ (h0 : 0 < ch.length) (hL : ch.length - 1 < ch.length) (v : α),
          (v = ch[0]'h0 ∨ v = ch[ch.length - 1]'hL) ↔
            (v = c r ∨ v = c ⟨(r.val + 1) % K, Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)⟩)) ∧
        (∀ (k : ℕ) (hk : k < ch.length),
          0 < k → k < ch.length - 1 → minV (ch[k]'hk) = F_seq r) := by
      intro r
      obtain ⟨h1, h2, h3, h4⟩ := hF_prop r
      obtain ⟨hLen, hNd, hEnds, hInt⟩ := hChain (F_seq r) h1 h2 h3 h4
      refine ⟨hLen, hNd, ?_, hInt⟩
      intro h0 hL v
      rw [hEnds h0 hL v]
      constructor
      · rintro ⟨E, hEF, hEA, hEB, hEc, rfl⟩
        rcases (hEFiff r E).mp ⟨hEF, hEA, hEB, hEc⟩ with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · obtain ⟨hEF, hEA, hEB, hEc⟩ := (hEFiff r (E_seq r)).mpr (Or.inl rfl)
          exact ⟨E_seq r, hEF, hEA, hEB, hEc, rfl⟩
        · let r_nxt : Fin K := ⟨(r.val + 1) % K, Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)⟩
          obtain ⟨hEF, hEA, hEB, hEc⟩ := (hEFiff r (E_seq r_nxt)).mpr (Or.inr rfl)
          exact ⟨E_seq r_nxt, hEF, hEA, hEB, hEc, rfl⟩
    
    let adjPair : List α → Set α → Prop := fun L S =>
      ∃ (k : ℕ) (hk : k + 1 < L.length), S = {L[k]'(Nat.lt_of_succ_lt hk), L[k + 1]'hk}
    have hAdjRevFwd : ∀ (L : List α) (S : Set α), adjPair L S → adjPair L.reverse S := by
      rintro L S ⟨k, hk, rfl⟩
      let k' := L.length - 2 - k
      have hk' : k' + 1 < L.reverse.length := by rw [List.length_reverse]; omega
      refine ⟨k', hk', ?_⟩
      have h1 : L.reverse[k']'(Nat.lt_of_succ_lt hk') = L[k + 1]'hk := by
        rw [List.getElem_reverse]; congr 1; omega
      have h2 : L.reverse[k' + 1]'hk' = L[k]'(Nat.lt_of_succ_lt hk) := by
        rw [List.getElem_reverse]; congr 1; omega
      rw [h1, h2, Set.pair_comm]
    have hAdjRev : ∀ (L : List α) (S : Set α), adjPair L.reverse S ↔ adjPair L S :=
      fun L S => ⟨fun h => by simpa only [List.reverse_reverse] using hAdjRevFwd L.reverse S h,
        hAdjRevFwd L S⟩
    have hAdjSplit : ∀ (A' B' : List α) (x : α) (S : Set α),
        adjPair (A' ++ x :: B') S ↔ adjPair (A' ++ [x]) S ∨ adjPair (x :: B') S := by
      intro A' B' x S
      have hPref : ∀ (j : ℕ) (hj1 : j < (A' ++ x :: B').length) (hj2 : j < (A' ++ [x]).length),
          (A' ++ x :: B')[j]'hj1 = (A' ++ [x])[j]'hj2 := by
        intro j hj1 hj2
        have hj_le : j ≤ A'.length := by simp at hj2; omega
        rcases lt_or_eq_of_le hj_le with hj_lt | rfl
        · rw [List.getElem_append_left hj_lt, List.getElem_append_left hj_lt]
        · rw [List.getElem_append_right le_rfl, List.getElem_append_right le_rfl]; simp
      have hSuf : ∀ (m : ℕ) (hm1 : A'.length + m < (A' ++ x :: B').length) (hm2 : m < (x :: B').length),
          (A' ++ x :: B')[A'.length + m]'hm1 = (x :: B')[m]'hm2 := by
        intro m hm1 hm2
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        congr 1; omega
      constructor
      · rintro ⟨k, hk, rfl⟩
        by_cases hkA : k < A'.length
        · left
          have hk2 : k + 1 < (A' ++ [x]).length := by simp; omega
          refine ⟨k, hk2, ?_⟩
          rw [hPref k (Nat.lt_of_succ_lt hk) (Nat.lt_of_succ_lt hk2), hPref (k + 1) hk hk2]
        · right
          let m := k - A'.length
          have hm_eq : A'.length + m = k := by omega
          have hm2 : m + 1 < (x :: B').length := by simp at hk ⊢; omega
          refine ⟨m, hm2, ?_⟩
          have hk0 : A'.length + m < (A' ++ x :: B').length := hm_eq ▸ Nat.lt_of_succ_lt hk
          have hk1 : A'.length + (m + 1) < (A' ++ x :: B').length := by
            simpa only [← Nat.add_assoc, hm_eq] using hk
          have heq0 : (A' ++ x :: B')[k]'(Nat.lt_of_succ_lt hk) = (x :: B')[m]'(Nat.lt_of_succ_lt hm2) := by
            simpa only [hm_eq] using hSuf m hk0 (Nat.lt_of_succ_lt hm2)
          have heq1 : (A' ++ x :: B')[k + 1]'hk = (x :: B')[m + 1]'hm2 := by
            simpa only [← Nat.add_assoc, hm_eq] using hSuf (m + 1) hk1 hm2
          rw [heq0, heq1]
      · rintro (⟨k, hk, rfl⟩ | ⟨m, hm, rfl⟩)
        · have hk1 : k + 1 < (A' ++ x :: B').length := by simp at hk ⊢; omega
          refine ⟨k, hk1, ?_⟩
          rw [hPref k (Nat.lt_of_succ_lt hk1) (Nat.lt_of_succ_lt hk), hPref (k + 1) hk1 hk]
        · have hm1 : (A'.length + m) + 1 < (A' ++ x :: B').length := by simp at hm ⊢; omega
          refine ⟨A'.length + m, hm1, ?_⟩
          have h0 := hSuf m (Nat.lt_of_succ_lt hm1) (Nat.lt_of_succ_lt hm)
          have h1 : (A' ++ x :: B')[(A'.length + m) + 1]'hm1 = (x :: B')[m + 1]'hm := by
            simpa only [Nat.add_assoc] using hSuf (m + 1) (by simpa only [Nat.add_assoc] using hm1) hm
          rw [h0, h1]
    have hcInj : Function.Injective c := by
      intro r₁ r₂ hEq
      apply hEi
      rw [← hcTag r₁, ← hcTag r₂, hEq]
    let nxt : Fin K → Fin K := fun r => ⟨(r.val + 1) % K, Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)⟩
    have hNxtNe : ∀ r : Fin K, c r ≠ c (nxt r) := by
      intro r hEq
      have hr_eq : r = nxt r := hcInj hEq
      have hval : r.val = (r.val + 1) % K := congrArg Fin.val hr_eq
      by_cases hlt : r.val + 1 < K
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · have hrK : r.val + 1 = K := by omega
        rw [hrK, Nat.mod_self] at hval; omega
    let ch' : Fin K → List α := fun r =>
      let ch := rawCh r
      have h0 : 0 < ch.length := Nat.lt_of_lt_of_le (by decide) (hRaw r).1
      if ch[0]'h0 = c r then ch else ch.reverse
    have hCh'_props : ∀ r : Fin K,
        2 ≤ (ch' r).length ∧
        (ch' r).Nodup ∧
        (∀ v, v ∈ ch' r ↔ v ∈ rawCh r) ∧
        (∀ S, adjPair (ch' r) S ↔ adjPair (rawCh r) S) ∧
        (∀ (h0 : 0 < (ch' r).length), (ch' r)[0]'h0 = c r) ∧
        (∀ (hL : (ch' r).length - 1 < (ch' r).length), (ch' r)[(ch' r).length - 1]'hL = c (nxt r)) ∧
        (∀ (k : ℕ) (hk : k < (ch' r).length),
          0 < k → k < (ch' r).length - 1 → minV ((ch' r)[k]'hk) = F_seq r) := by
      intro r
      obtain ⟨hLen, hNd, hEnds, hInt⟩ := hRaw r
      have h0 : 0 < (rawCh r).length := by omega
      have hL : (rawCh r).length - 1 < (rawCh r).length := by omega
      have hc_mem : c r = (rawCh r)[0]'h0 ∨ c r = (rawCh r)[(rawCh r).length - 1]'hL :=
        (hEnds h0 hL (c r)).mpr (Or.inl rfl)
      have hcn_mem : c (nxt r) = (rawCh r)[0]'h0 ∨ c (nxt r) = (rawCh r)[(rawCh r).length - 1]'hL :=
        (hEnds h0 hL (c (nxt r))).mpr (Or.inr rfl)
      have h0_val : (rawCh r)[0]'h0 = c r ∨ (rawCh r)[0]'h0 = c (nxt r) :=
        (hEnds h0 hL _).mp (Or.inl rfl)
      by_cases hFirst : (rawCh r)[0]'h0 = c r
      · have hEq : ch' r = rawCh r := if_pos hFirst
        have hLast : (rawCh r)[(rawCh r).length - 1]'hL = c (nxt r) := by
          rcases hcn_mem with h1 | h2
          · exact absurd (hFirst.symm.trans h1.symm) (hNxtNe r)
          · exact h2.symm
        rw [hEq]
        exact ⟨hLen, hNd, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => hFirst, fun _ => hLast, hInt⟩
      · have hEq : ch' r = (rawCh r).reverse := if_neg hFirst
        have hLast_cr : (rawCh r)[(rawCh r).length - 1]'hL = c r := by
          rcases hc_mem with h1 | h2
          · exact absurd h1.symm hFirst
          · exact h2.symm
        have hFirst_cn : (rawCh r)[0]'h0 = c (nxt r) := by
          rcases h0_val with h1 | h2
          · exact absurd h1 hFirst
          · exact h2
        rw [hEq]
        refine ⟨by rw [List.length_reverse]; exact hLen,
          List.nodup_reverse.mpr hNd,
          fun v => List.mem_reverse,
          fun S => hAdjRev (rawCh r) S,
          fun h0' => ?_,
          fun hL' => ?_,
          fun k hk hk_pos hk_lt => ?_⟩
        · rw [List.getElem_reverse]
          convert hLast_cr using 2
        · rw [List.getElem_reverse]
          convert hFirst_cn using 2
          rw [List.length_reverse]; omega
        · rw [List.getElem_reverse]
          rw [List.length_reverse] at hk hk_lt
          exact hInt ((rawCh r).length - 1 - k) (by omega) (by omega) (by omega)
    let blk : Fin K → List α := fun r => (ch' r).take ((ch' r).length - 1)
    have hBlk_len : ∀ r : Fin K, 1 ≤ (blk r).length := by
      intro r
      have h2 := (hCh'_props r).1
      simp only [blk, List.length_take]; omega
    have hBlk_decomp : ∀ r : Fin K, blk r ++ [c (nxt r)] = ch' r := by
      intro r
      obtain ⟨h2, _, _, _, _, hLast, _⟩ := hCh'_props r
      apply List.ext_getElem
      · simp only [blk, List.length_append, List.length_take, List.length_singleton]; omega
      · intro i hi1 hi2
        by_cases hi : i < (blk r).length
        · rw [List.getElem_append_left hi]
          simp only [blk, List.getElem_take]
        · rw [List.getElem_append_right (Nat.le_of_not_lt hi)]
          have hi_eq : i = (ch' r).length - 1 := by
            simp only [blk, List.length_take] at hi; omega
          subst hi_eq
          simp only [blk, List.length_take, Nat.min_eq_left (by omega : (ch' r).length - 1 ≤ (ch' r).length),
            Nat.sub_self, List.getElem_singleton]
          exact (hLast hi2).symm
    have hBlk_head : ∀ r : Fin K, blk r = c r :: (blk r).tail := by
      intro r
      have hlen := hBlk_len r
      obtain ⟨h2, _, _, _, hFirst, _, _⟩ := hCh'_props r
      cases hEq : blk r with
      | nil => rw [hEq] at hlen; simp at hlen
      | cons x xs =>
        have hx : x = (blk r)[0]'(by omega) := by simp [hEq]
        have h0_blk : (blk r)[0]'(by omega) = (ch' r)[0]'(by omega) := by simp [blk]
        rw [hx, h0_blk, hFirst (by omega)]
        simp [hEq]
    have hBlk_tag : ∀ r : Fin K, ∀ x ∈ blk r, minV x = E_seq r ∨ minV x = F_seq r := by
      intro r x hx
      obtain ⟨h2, _, _, _, hFirst, _, hInt⟩ := hCh'_props r
      rcases List.mem_iff_getElem.mp hx with ⟨k, hk, rfl⟩
      have hk_lt : k < (ch' r).length - 1 := by simp [blk] at hk; omega
      have hk_ch : (blk r)[k]'hk = (ch' r)[k]'(by omega) := by simp [blk]
      rw [hk_ch]
      by_cases hk0 : k = 0
      · subst hk0; left; rw [hFirst (by omega), hcTag r]
      · right; exact hInt k (by omega) (by omega) hk_lt
    let C : List α := (List.finRange K).flatMap blk
    have hC_nodup : C.Nodup := by
      have hFlNd : ∀ l : List (Fin K), l.Nodup → (l.flatMap blk).Nodup := by
        intro l hl
        induction l with
        | nil => simp
        | cons r₁ rs ih =>
          rcases List.nodup_cons.mp hl with ⟨hr₁_not, hrs_nd⟩
          simp only [List.flatMap_cons, List.nodup_append]
          refine ⟨((hCh'_props r₁).2.1).sublist (List.take_sublist _ _), ih hrs_nd, ?_⟩
          intro x hx₁ y hy_rest hxy
          subst hxy
          rcases List.mem_flatMap.mp hy_rest with ⟨r₂, hr₂_rs, hx₂⟩
          have hne : r₁ ≠ r₂ := fun h => hr₁_not (h ▸ hr₂_rs)
          have ht1 := hBlk_tag r₁ x hx₁
          have ht2 := hBlk_tag r₂ x hx₂
          rcases ht1 with h1 | h1 <;> rcases ht2 with h2 | h2
          · exact hne (hEi (h1.symm.trans h2))
          · exact hefDisj r₁ r₂ (h1.symm.trans h2)
          · exact hefDisj r₂ r₁ (h2.symm.trans h1)
          · exact hne (hFi (h1.symm.trans h2))
      exact hFlNd (List.finRange K) (List.nodup_finRange K)
    have hC_len : 3 ≤ C.length := by
      have hge : ∀ l : List (Fin K), l.length ≤ (l.flatMap blk).length := by
        intro l
        induction l with
        | nil => simp
        | cons r rs ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          have := hBlk_len r; omega
      have hfr := hge (List.finRange K)
      rw [List.length_finRange] at hfr
      exact le_trans hK hfr
    let P : ℕ → List α := fun n =>
      ((List.finRange K).take n).flatMap blk ++ [c ⟨n % K, Nat.mod_lt _ (by omega)⟩]
    have hP_ind : ∀ (n : ℕ), n ≤ K → ∀ S : Set α,
        adjPair (P n) S ↔ ∃ r : Fin K, r.val < n ∧ adjPair (ch' r) S := by
      intro n
      induction n with
      | zero =>
        intro _ S
        simp only [P, List.take_zero, List.flatMap_nil, List.nil_append, Nat.not_lt_zero, false_and,
          exists_false, iff_false]
        rintro ⟨k, hk, _⟩; simp at hk
      | succ n ih =>
        intro hn1 S
        have hn_lt : n < K := by omega
        have htake : (List.finRange K).take (n + 1) = (List.finRange K).take n ++ [⟨n, hn_lt⟩] := by
          apply List.ext_getElem
          · simp [List.length_finRange]; omega
          · intro i hi1 hi2
            by_cases hi : i < n
            · have hi_rhs : i < ((List.finRange K).take n).length := by
                simp [List.length_finRange]; omega
              rw [List.getElem_append_left hi_rhs]; simp
            · have hi_eq : i = n := by simp [List.length_finRange] at hi1; omega
              have hle_rhs : ((List.finRange K).take n).length ≤ i := by
                simp [List.length_finRange]; omega
              rw [List.getElem_append_right hle_rhs]
              have hidx0 : i - ((List.finRange K).take n).length = 0 := by
                simp [List.length_finRange]; omega
              simp [hidx0, hi_eq]
        let A_p := ((List.finRange K).take n).flatMap blk
        let r : Fin K := ⟨n, hn_lt⟩
        let B_p := (blk r).tail ++ [c (nxt r)]
        have hPn : P n = A_p ++ [c r] := by
          dsimp only [P, A_p, r]
          have hr_mod : (⟨n % K, Nat.mod_lt _ (by omega)⟩ : Fin K) = ⟨n, hn_lt⟩ := by
            ext; exact Nat.mod_eq_of_lt hn_lt
          rw [hr_mod]
        have hCh_r : c r :: B_p = ch' r := by
          dsimp only [B_p]; rw [← List.cons_append, ← hBlk_head r]; exact hBlk_decomp r
        have hPn1 : P (n + 1) = A_p ++ c r :: B_p := by
          dsimp only [P]
          rw [htake, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
          dsimp only [A_p, B_p, r, nxt]
          rw [← List.cons_append, ← hBlk_head ⟨n, hn_lt⟩]
        rw [hPn1, hAdjSplit A_p B_p (c r) S, ← hPn, hCh_r, ih (by omega) S]
        constructor
        · rintro (⟨r', hr', hS⟩ | hS)
          · exact ⟨r', by omega, hS⟩
          · exact ⟨r, Nat.lt_succ_self n, hS⟩
        · rintro ⟨r', hr', hS⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hr' with hlt | heq
          · exact Or.inl ⟨r', hlt, hS⟩
          · right; have hr_eq : r' = r := Fin.ext heq; rwa [← hr_eq]
    have hC_zero : C[0]'(by omega) = c ⟨0, by omega⟩ := by
      have h1 : C[0]? = some (C[0]'(by omega)) := List.getElem?_eq_getElem (by omega)
      have hfr_get : (List.finRange K)[0]? = some ⟨0, by omega⟩ := by
        rw [List.getElem?_eq_getElem (by simp; omega)]; simp
      cases hfr : List.finRange K with
      | nil => rw [hfr] at hfr_get; simp at hfr_get
      | cons r₀ rs =>
        rw [hfr] at hfr_get
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hfr_get
        subst hfr_get
        have hC_eq : C = c ⟨0, by omega⟩ :: ((blk ⟨0, by omega⟩).tail ++ rs.flatMap blk) := by
          calc C = blk ⟨0, by omega⟩ ++ rs.flatMap blk := by simp [C, hfr]
            _ = (c ⟨0, by omega⟩ :: (blk ⟨0, by omega⟩).tail) ++ rs.flatMap blk :=
                congrArg (· ++ rs.flatMap blk) (hBlk_head ⟨0, by omega⟩)
            _ = c ⟨0, by omega⟩ :: ((blk ⟨0, by omega⟩).tail ++ rs.flatMap blk) := rfl
        have h2 : C[0]? = some (c ⟨0, by omega⟩) := by
          rw [hC_eq, List.getElem?_cons_zero]
        exact Option.some.inj (h1.symm.trans h2)
    have hPK_eq : P K = C ++ [C[0]'(by omega)] := by
      dsimp only [P, C]
      have htakeK : (List.finRange K).take K = List.finRange K :=
        List.take_of_length_le (by simp)
      rw [htakeK, hC_zero]; simp [Nat.mod_self]
    refine ⟨C, hC_len, hC_nodup, ?_, ?_⟩
    · intro v hv
      rcases List.mem_flatMap.mp hv with ⟨r, _, hv_blk⟩
      obtain ⟨h1, h2, h3, h4⟩ := hF_prop r
      exact ⟨F_seq r, h1, h2, h3, h4, ((hCh'_props r).2.2.1 v).mp (List.mem_of_mem_take hv_blk)⟩
    · intro S
      have hCyc : (∃ i : Fin C.length,
          S = {C[i.val]'i.isLt, C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))}) ↔
          adjPair (C ++ [C[0]'(by omega)]) S := by
        constructor
        · rintro ⟨i, rfl⟩
          have hi1 : i.val + 1 < (C ++ [C[0]'(by omega)]).length := by simp
          refine ⟨i.val, hi1, ?_⟩
          have hg0 : (C ++ [C[0]'(by omega)])[i.val]'(Nat.lt_of_succ_lt hi1) = C[i.val]'i.isLt :=
            List.getElem_append_left i.isLt
          rw [hg0]
          by_cases hlt : i.val + 1 < C.length
          · have hg1 : (C ++ [C[0]'(by omega)])[i.val + 1]'hi1 = C[i.val + 1]'hlt :=
              List.getElem_append_left hlt
            have hm : (i.val + 1) % C.length = i.val + 1 := Nat.mod_eq_of_lt hlt
            rw [hg1]; simp only [hm]
          · have heq : i.val + 1 = C.length := by omega
            have hg1 : (C ++ [C[0]'(by omega)])[i.val + 1]'hi1 = C[0]'(by omega) := by
              rw [List.getElem_append_right (by omega)]; simp [heq]
            have hm : (i.val + 1) % C.length = 0 := by rw [heq, Nat.mod_self]
            rw [hg1]; simp only [hm]
        · rintro ⟨k, hk, rfl⟩
          have hk_lt : k < C.length := by simp at hk; omega
          refine ⟨⟨k, hk_lt⟩, ?_⟩
          have hg0 : (C ++ [C[0]'(by omega)])[k]'(Nat.lt_of_succ_lt hk) = C[k]'hk_lt :=
            List.getElem_append_left hk_lt
          rw [hg0]
          by_cases hlt : k + 1 < C.length
          · have hg1 : (C ++ [C[0]'(by omega)])[k + 1]'hk = C[k + 1]'hlt :=
              List.getElem_append_left hlt
            have hm : (k + 1) % C.length = k + 1 := Nat.mod_eq_of_lt hlt
            rw [hg1]; simp only [hm]
          · have heq : k + 1 = C.length := by omega
            have hg1 : (C ++ [C[0]'(by omega)])[k + 1]'hk = C[0]'(by omega) := by
              rw [List.getElem_append_right (by omega)]; simp [heq]
            have hm : (k + 1) % C.length = 0 := by rw [heq, Nat.mod_self]
            rw [hg1]; simp only [hm]
      rw [hCyc, ← hPK_eq, hP_ind K le_rfl S]
      constructor
      · rintro ⟨r, _, hS⟩
        obtain ⟨h1, h2, h3, h4⟩ := hF_prop r
        exact ⟨F_seq r, h1, h2, h3, h4, ((hCh'_props r).2.2.2.1 S).mp hS⟩
      · rintro ⟨F', h1, h2, h3, h4, hS⟩
        obtain ⟨r, rfl⟩ := (hFiff F').mp ⟨h1, h2, h3, h4⟩
        exact ⟨r, r.isLt, ((hCh'_props r).2.2.2.1 S).mpr hS⟩
  · 
    intro tris₂ C _ _ dirE hdirE_nd hdet hhull hC3 hCnd hBdryToC hCToBdry
    classical
    
    let M := C.length
    have hM3 : 3 ≤ M := hC3
    have hDirNe : ∀ d ∈ dirE, d.1 ≠ d.2 := by
      intro d hd hEq
      rcases List.mem_flatMap.mp hd with ⟨t, ht, hd_t⟩
      have hpos := hdet t ht
      dsimp only [det2D, Prod.fst_sub, Prod.snd_sub] at hpos
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_t
      rcases hd_t with rfl | rfl | rfl
      · dsimp at hEq; rw [hEq] at hpos; linarith
      · dsimp at hEq; rw [hEq] at hpos; linarith
      · dsimp at hEq; rw [hEq] at hpos; linarith
    let u : Fin M → ℝ × ℝ := fun i => C[i.val]'i.isLt
    let v : Fin M → ℝ × ℝ := fun i => C[(i.val + 1) % M]'(Nat.mod_lt _ (by omega))
    have huv_ne : ∀ i : Fin M, u i ≠ v i := by
      intro i hEq
      have hidx := (List.Nodup.getElem_inj_iff hCnd).mp hEq
      by_cases hlt : i.val + 1 < M
      · rw [Nat.mod_eq_of_lt hlt] at hidx; omega
      · have hiM : i.val + 1 = M := by omega
        rw [hiM, Nat.mod_self] at hidx; omega
    have hPairInj : ∀ i j : Fin M, ({u i, v i} : Set (ℝ × ℝ)) = {u j, v j} → i = j := by
      intro i j hEq
      have hui : u i ∈ ({u j, v j} : Set (ℝ × ℝ)) := hEq ▸ Set.mem_insert (u i) _
      rcases Set.mem_insert_iff.mp hui with huij | huivj
      · exact Fin.ext ((List.Nodup.getElem_inj_iff hCnd).mp huij)
      · exfalso
        have hvi : v i ∈ ({u j, v j} : Set (ℝ × ℝ)) :=
          hEq ▸ Set.mem_insert_of_mem (u i) (Set.mem_singleton (v i))
        rcases Set.mem_insert_iff.mp hvi with hviuj | hvivj
        · have hi_eq : i.val = (j.val + 1) % M := (List.Nodup.getElem_inj_iff hCnd).mp huivj
          have hj_eq : (i.val + 1) % M = j.val := (List.Nodup.getElem_inj_iff hCnd).mp hviuj
          by_cases h1 : i.val + 1 < M <;> by_cases h2 : j.val + 1 < M
          · rw [Nat.mod_eq_of_lt h1] at hj_eq
            rw [Nat.mod_eq_of_lt h2] at hi_eq
            omega
          · have hjM : j.val + 1 = M := by omega
            rw [hjM, Nat.mod_self] at hi_eq
            rw [Nat.mod_eq_of_lt h1] at hj_eq
            omega
          · have hiM : i.val + 1 = M := by omega
            rw [hiM, Nat.mod_self] at hj_eq
            rw [Nat.mod_eq_of_lt h2] at hi_eq
            omega
          · have hiM : i.val + 1 = M := by omega
            have hjM : j.val + 1 = M := by omega
            rw [hjM, Nat.mod_self] at hi_eq
            omega
        · have hv_eq : v j = v i := (Set.mem_singleton_iff.mp hvivj).symm
          exact huv_ne i (huivj.trans hv_eq)
    have hSetPairCases : ∀ (d : (ℝ × ℝ) × (ℝ × ℝ)) (a b : ℝ × ℝ),
        d.1 ≠ d.2 → ({d.1, d.2} : Set (ℝ × ℝ)) = {a, b} → d = (a, b) ∨ d = (b, a) := by
      intro d a b hd_ne hEq
      have hd1 : d.1 ∈ ({a, b} : Set (ℝ × ℝ)) := hEq ▸ Set.mem_insert d.1 _
      have hd2 : d.2 ∈ ({a, b} : Set (ℝ × ℝ)) :=
        hEq ▸ Set.mem_insert_of_mem d.1 (Set.mem_singleton d.2)
      rcases Set.mem_insert_iff.mp hd1 with h1a | h1b
      · rcases Set.mem_insert_iff.mp hd2 with h2a | h2b
        · exact absurd (h1a.trans h2a.symm) hd_ne
        · left; exact Prod.ext h1a (Set.mem_singleton_iff.mp h2b)
      · have h1b_eq : d.1 = b := Set.mem_singleton_iff.mp h1b
        rcases Set.mem_insert_iff.mp hd2 with h2a | h2b
        · right; exact Prod.ext h1b_eq h2a
        · exact absurd (h1b_eq.trans (Set.mem_singleton_iff.mp h2b).symm) hd_ne
    let isBdry : ((ℝ × ℝ) × (ℝ × ℝ)) → Prop := fun e => e ∈ dirE ∧ (e.2, e.1) ∉ dirE
    let fwd : Fin M → Bool := fun i => decide (isBdry (u i, v i))
    let edgeOf : Fin M → (ℝ × ℝ) × (ℝ × ℝ) :=
      fun i => if fwd i then (u i, v i) else (v i, u i)
    have hEdgePair : ∀ i : Fin M, ({(edgeOf i).1, (edgeOf i).2} : Set (ℝ × ℝ)) = {u i, v i} := by
      intro i
      dsimp only [edgeOf]
      split_ifs
      · rfl
      · exact Set.pair_comm (v i) (u i)
    have hEdgeBdry : ∀ i : Fin M, isBdry (edgeOf i) := by
      intro i
      dsimp only [edgeOf, fwd]
      by_cases hf : isBdry (u i, v i)
      · simp [hf]
      · simp only [hf, decide_false, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨d, hd_mem, hd_not, hd_set⟩ := hCToBdry i
        rcases hSetPairCases d (u i) (v i) (hDirNe d hd_mem) hd_set with rfl | rfl
        · exact absurd ⟨hd_mem, hd_not⟩ hf
        · exact ⟨hd_mem, hd_not⟩
    have hEdgeInj : Function.Injective edgeOf := by
      intro i j hEq
      apply hPairInj i j
      rw [← hEdgePair i, ← hEdgePair j, hEq]
    have hBdryIff : ∀ e : (ℝ × ℝ) × (ℝ × ℝ), isBdry e ↔ ∃ i : Fin M, e = edgeOf i := by
      intro e
      constructor
      · rintro ⟨he_mem, he_not⟩
        obtain ⟨i, hi_set⟩ := hBdryToC e he_mem he_not
        refine ⟨i, ?_⟩
        rcases hSetPairCases e (u i) (v i) (hDirNe e he_mem) hi_set with rfl | rfl
        · have hf : fwd i = true := decide_eq_true ⟨he_mem, he_not⟩
          simp [edgeOf, hf]
        · have hf : fwd i = false :=
            decide_eq_false (fun h => h.2 he_mem)
          simp [edgeOf, hf]
      · rintro ⟨i, rfl⟩
        exact hEdgeBdry i
    let netFlux : (ℝ × ℝ) → ((ℝ × ℝ) × (ℝ × ℝ)) → ℤ := fun x e =>
      (if e.1 = x then 1 else 0) - (if e.2 = x then 1 else 0)
    have hSumToFinset : ∀ (l : List ((ℝ × ℝ) × (ℝ × ℝ))), l.Nodup →
        ∀ f : ((ℝ × ℝ) × (ℝ × ℝ)) → ℤ, ∑ e ∈ l.toFinset, f e = (l.map f).sum := by
      intro l hl f
      induction l with
      | nil => simp
      | cons a as ih =>
        rcases List.nodup_cons.mp hl with ⟨ha_not, has_nd⟩
        simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
        rw [Finset.sum_insert (by simpa only [List.mem_toFinset] using ha_not), ih has_nd]
    have hSumFlat : ∀ (x : ℝ × ℝ) (l : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
        ((l.flatMap (fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)])).map (netFlux x)).sum = 0 := by
      intro x l
      induction l with
      | nil => simp
      | cons t ts ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, add_zero,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        dsimp only [netFlux]
        ring
    have hSumDirE : ∀ x : ℝ × ℝ, (dirE.map (netFlux x)).sum = 0 :=
      fun x => hSumFlat x tris₂
    let D_fin := dirE.toFinset
    let B_fin := D_fin.filter (fun e => (e.2, e.1) ∉ dirE)
    let I_fin := D_fin.filter (fun e => (e.2, e.1) ∈ dirE)
    have hBfin_eq : B_fin = Finset.univ.image edgeOf := by
      ext e
      simp only [B_fin, D_fin, Finset.mem_filter, List.mem_toFinset, Finset.mem_image,
        Finset.mem_univ, true_and]
      rw [show (e ∈ dirE ∧ (e.2, e.1) ∉ dirE) ↔ isBdry e from Iff.rfl, hBdryIff e]
      exact ⟨fun ⟨i, hi⟩ => ⟨i, hi.symm⟩, fun ⟨i, hi⟩ => ⟨i, hi.symm⟩⟩
    have hSumCycleFlux : ∀ x : ℝ × ℝ, ∑ i : Fin M, netFlux x (edgeOf i) = 0 := by
      intro x
      have hTot : ∑ e ∈ D_fin, netFlux x e = 0 := by
        rw [hSumToFinset dirE hdirE_nd (netFlux x), hSumDirE x]
      have hDisjBI : Disjoint B_fin I_fin := by
        rw [Finset.disjoint_left]
        intro e heB heI
        exact (Finset.mem_filter.mp heB).2 (Finset.mem_filter.mp heI).2
      have hUnionBI : B_fin ∪ I_fin = D_fin := by
        ext e
        simp only [B_fin, I_fin, Finset.mem_union, Finset.mem_filter]
        by_cases h : (e.2, e.1) ∈ dirE <;> tauto
      have hSwapInj : Function.Injective (@Prod.swap (ℝ × ℝ) (ℝ × ℝ)) := by
        rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ h
        simp only [Prod.swap, Prod.mk.injEq] at h
        exact Prod.ext h.2 h.1
      have hSwapImg : I_fin.image Prod.swap = I_fin := by
        ext e
        simp only [I_fin, D_fin, Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
        constructor
        · rintro ⟨f, ⟨h1, h2⟩, rfl⟩; exact ⟨h2, h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨(e.2, e.1), ⟨h2, h1⟩, Prod.ext rfl rfl⟩
      have hSumI_swap : ∑ e ∈ I_fin, netFlux x e = ∑ e ∈ I_fin, netFlux x (Prod.swap e) := by
        conv_lhs => rw [← hSwapImg]
        exact Finset.sum_image (fun a _ b _ h => hSwapInj h)
      have hSwapNeg : ∀ e : (ℝ × ℝ) × (ℝ × ℝ), netFlux x (Prod.swap e) = -netFlux x e := by
        intro e; dsimp only [netFlux, Prod.swap]; ring
      simp_rw [hSwapNeg, Finset.sum_neg_distrib] at hSumI_swap
      have hSumI_zero : ∑ e ∈ I_fin, netFlux x e = 0 := by omega
      have hSumB_zero : ∑ e ∈ B_fin, netFlux x e = 0 := by
        rw [← hUnionBI, Finset.sum_union hDisjBI, hSumI_zero, add_zero] at hTot
        exact hTot
      rw [← Finset.sum_image (fun a _ b _ h => hEdgeInj h), ← hBfin_eq]
      exact hSumB_zero
    let prev : Fin M → Fin M := fun k =>
      if hk : k.val = 0 then ⟨M - 1, by omega⟩ else ⟨k.val - 1, by omega⟩
    have hPrevNe : ∀ k : Fin M, k ≠ prev k := by
      intro k hEq
      have hval := congrArg Fin.val hEq
      dsimp only [prev] at hval
      by_cases hk : k.val = 0
      · rw [dif_pos hk] at hval; dsimp at hval; omega
      · rw [dif_neg hk] at hval; dsimp at hval; omega
    have hPrevNext : ∀ k : Fin M, ((prev k).val + 1) % M = k.val := by
      intro k
      dsimp only [prev]
      split_ifs with hk
      · dsimp; rw [show M - 1 + 1 = M from by omega, Nat.mod_self, hk]
      · dsimp; rw [show k.val - 1 + 1 = k.val from by omega, Nat.mod_eq_of_lt k.isLt]
    have hNextEqIff : ∀ i k : Fin M, (i.val + 1) % M = k.val ↔ i = prev k := by
      intro i k
      constructor
      · intro hmod
        dsimp only [prev]
        by_cases hi : i.val + 1 < M
        · rw [Nat.mod_eq_of_lt hi] at hmod
          rw [dif_neg (by omega)]
          ext; dsimp; omega
        · have hiM : i.val + 1 = M := by omega
          rw [hiM, Nat.mod_self] at hmod
          rw [dif_pos hmod.symm]
          ext; dsimp; omega
      · rintro rfl
        exact hPrevNext k
    have hFwdPrev : ∀ k : Fin M, fwd (prev k) = fwd k := by
      intro k
      let x := u k
      have hZeroOut : ∀ i ∈ (Finset.univ : Finset (Fin M)),
          i ∉ ({k, prev k} : Finset (Fin M)) → netFlux x (edgeOf i) = 0 := by
        intro i _ hi_not
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi_not
        rcases hi_not with ⟨hik, hip⟩
        have hui_ne : u i ≠ x := by
          intro hEq
          exact hik (Fin.ext ((List.Nodup.getElem_inj_iff hCnd).mp hEq))
        have hvi_ne : v i ≠ x := by
          intro hEq
          have hmod := (List.Nodup.getElem_inj_iff hCnd).mp hEq
          exact hip ((hNextEqIff i k).mp hmod)
        have hx_not_pair : x ∉ ({(edgeOf i).1, (edgeOf i).2} : Set (ℝ × ℝ)) := by
          rw [hEdgePair i]
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨hui_ne.symm, hvi_ne.symm⟩
        have h1 : (edgeOf i).1 ≠ x := fun h => hx_not_pair (by simp [h])
        have h2 : (edgeOf i).2 ≠ x := fun h => hx_not_pair (by simp [h])
        simp [netFlux, h1, h2]
      have hPairSum : netFlux x (edgeOf k) + netFlux x (edgeOf (prev k)) = 0 := by
        have hsub := Finset.sum_subset (s₁ := ({k, prev k} : Finset (Fin M)))
          (s₂ := Finset.univ) (Finset.subset_univ _) hZeroOut
        rw [hSumCycleFlux x, Finset.sum_insert (by simp [hPrevNe k]), Finset.sum_singleton] at hsub
        exact hsub
      have hv_prev : v (prev k) = x := by
        dsimp only [v, x, u]
        simp only [hPrevNext k]
      have hu_prev_ne : u (prev k) ≠ x := by
        rw [← hv_prev]; exact huv_ne (prev k)
      have hv_k_ne : v k ≠ x := (huv_ne k).symm
      have hFlux_k : netFlux x (edgeOf k) = if fwd k then 1 else -1 := by
        dsimp only [edgeOf, netFlux]
        cases fwd k <;> simp [x, hv_k_ne]
      have hFlux_prev : netFlux x (edgeOf (prev k)) = if fwd (prev k) then -1 else 1 := by
        dsimp only [edgeOf, netFlux]
        cases fwd (prev k) <;> simp [hv_prev, hu_prev_ne]
      rw [hFlux_k, hFlux_prev] at hPairSum
      cases hfk : fwd k <;> cases hfp : fwd (prev k) <;> simp [hfk, hfp] at hPairSum ⊢
    have hFwdNat : ∀ (j : ℕ) (hj : j < M), fwd ⟨j, hj⟩ = fwd ⟨0, by omega⟩ := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j ih =>
        intro hj1
        have hp : prev ⟨j + 1, hj1⟩ = ⟨j, by omega⟩ := by
          dsimp only [prev]
          rw [dif_neg (by omega)]
          ext; dsimp
        have hstep := hFwdPrev ⟨j + 1, hj1⟩
        rw [hp] at hstep
        exact hstep.symm.trans (ih (by omega))
    have hFwdConst : ∀ i : Fin M, fwd i = fwd ⟨0, by omega⟩ :=
      fun i => hFwdNat i.val i.isLt
    have hOrient : ∃ Q : List (ℝ × ℝ),
        3 ≤ Q.length ∧
        Q.Nodup ∧
        (∀ i : Fin Q.length,
          (Q[i.val]'i.isLt,
           Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∈ dirE) ∧
        (∀ e ∈ dirE,
          (e.2, e.1) ∉ dirE ↔
            ∃ i : Fin Q.length,
              e = (Q[i.val]'i.isLt,
                   Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) := by
      cases h0 : fwd ⟨0, by omega⟩
      · 
        let i_of_rev : Fin M → Fin M := fun j =>
          if h : j.val + 1 < M then ⟨M - 2 - j.val, by omega⟩ else ⟨M - 1, by omega⟩
        have hInv : ∀ j : Fin M, i_of_rev (i_of_rev j) = j := by
          intro j
          dsimp only [i_of_rev]
          by_cases hj : j.val + 1 < M
          · rw [dif_pos hj, dif_pos (by dsimp; omega)]
            ext; dsimp; omega
          · rw [dif_neg hj, dif_neg (by dsimp; omega)]
            ext; dsimp; omega
        have hEdgeFalse : ∀ i : Fin M, edgeOf i = (v i, u i) := by
          intro i; simp [edgeOf, hFwdConst i, h0]
        have hRevLen : C.reverse.length = M := List.length_reverse
        have hGetEq : ∀ {a b : ℕ} (ha : a < C.length) (hb : b < C.length),
            a = b → C[a]'ha = C[b]'hb := by
          rintro a _ ha _ rfl; rfl
        have hRevEdge : ∀ j : Fin C.reverse.length,
            (C.reverse[j.val]'j.isLt,
             C.reverse[(j.val + 1) % C.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) =
            edgeOf (i_of_rev ⟨j.val, hRevLen ▸ j.isLt⟩) := by
          intro j
          have hjM : j.val < M := hRevLen ▸ j.isLt
          let jM : Fin M := ⟨j.val, hjM⟩
          rw [hEdgeFalse (i_of_rev jM)]
          by_cases hj1 : j.val + 1 < M
          · have hir : i_of_rev jM = ⟨M - 2 - j.val, by omega⟩ := dif_pos hj1
            rw [hir]
            have hm : (M - 2 - j.val + 1) % M = M - 1 - j.val := by
              rw [show M - 2 - j.val + 1 = M - 1 - j.val from by omega]
              exact Nat.mod_eq_of_lt (by omega)
            have hmodR : (j.val + 1) % C.reverse.length = j.val + 1 := by
              rw [congrArg (fun n => (j.val + 1) % n) hRevLen]
              exact Nat.mod_eq_of_lt hj1
            refine Prod.ext ?_ ?_
            · dsimp only [v]
              rw [List.getElem_reverse]
              refine hGetEq _ _ ?_
              rw [hm]
            · dsimp only [u]
              rw [List.getElem_reverse]
              refine hGetEq _ _ ?_
              rw [hmodR]
              dsimp only [M] at hj1 ⊢
              omega
          · have hir : i_of_rev jM = ⟨M - 1, by omega⟩ := dif_neg hj1
            rw [hir]
            have hmodR : (j.val + 1) % C.reverse.length = 0 := by
              rw [congrArg (fun n => (j.val + 1) % n) hRevLen,
                show j.val + 1 = M from by omega, Nat.mod_self]
            have hm : (M - 1 + 1) % M = 0 := by
              rw [show M - 1 + 1 = M from by omega, Nat.mod_self]
            refine Prod.ext ?_ ?_
            · dsimp only [v]
              rw [List.getElem_reverse]
              refine hGetEq _ _ ?_
              rw [hm]
              dsimp only [M] at hjM hj1 ⊢
              omega
            · dsimp only [u]
              rw [List.getElem_reverse]
              refine hGetEq _ _ ?_
              rw [hmodR]
              dsimp only [M]
              omega
        refine ⟨C.reverse, by rw [List.length_reverse]; exact hC3, List.nodup_reverse.mpr hCnd, ?_, ?_⟩
        · intro j
          rw [hRevEdge j]
          exact (hEdgeBdry _).1
        · intro e he_mem
          rw [show ((e.2, e.1) ∉ dirE) ↔ isBdry e from ⟨fun h => ⟨he_mem, h⟩, fun h => h.2⟩,
            hBdryIff e]
          constructor
          · rintro ⟨i, rfl⟩
            let k := i_of_rev i
            let j : Fin C.reverse.length := ⟨k.val, hRevLen.symm ▸ k.isLt⟩
            refine ⟨j, ?_⟩
            rw [hRevEdge j]
            have hk_eq : (⟨j.val, hRevLen ▸ j.isLt⟩ : Fin M) = k := by ext; rfl
            rw [hk_eq, hInv i]
          · rintro ⟨j, rfl⟩
            rw [hRevEdge j]
            exact ⟨_, rfl⟩
      · 
        have hEdgeTrue : ∀ i : Fin M, edgeOf i = (u i, v i) := by
          intro i; simp [edgeOf, hFwdConst i, h0]
        refine ⟨C, hC3, hCnd, ?_, ?_⟩
        · intro i
          have hEq : (C[i.val]'i.isLt, C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
              edgeOf i := (hEdgeTrue i).symm
          rw [hEq]
          exact (hEdgeBdry i).1
        · intro e he_mem
          rw [show ((e.2, e.1) ∉ dirE) ↔ isBdry e from ⟨fun h => ⟨he_mem, h⟩, fun h => h.2⟩,
            hBdryIff e]
          constructor
          · rintro ⟨i, rfl⟩; exact ⟨i, hEdgeTrue i⟩
          · rintro ⟨i, rfl⟩; exact ⟨i, (hEdgeTrue i).symm⟩
    obtain ⟨Q, hQ3, hQnd, hQdir, hQiff⟩ := hOrient
    refine ⟨Q, ?_, hQdir, hQiff⟩
    
    let H3 : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → Set (ℝ × ℝ) → Set (ℝ × ℝ) :=
      fun p₀ p₁ p₂ S =>
        {x | ∃ u₀ u₁ u₂ : ℝ,
          0 ≤ u₀ ∧ 0 ≤ u₁ ∧ 0 ≤ u₂ ∧ u₀ + u₁ + u₂ = 1 ∧
          (0 < u₀ → p₀ ∈ S) ∧ (0 < u₁ → p₁ ∈ S) ∧ (0 < u₂ → p₂ ∈ S) ∧
          x = u₀ • p₀ + u₁ • p₁ + u₂ • p₂}
    have hHullSubH3 : ∀ (p₀ p₁ p₂ : ℝ × ℝ) (S : Set (ℝ × ℝ)),
        S ⊆ ({p₀, p₁, p₂} : Set (ℝ × ℝ)) → convexHull ℝ S ⊆ H3 p₀ p₁ p₂ S := by
      intro p₀ p₁ p₂ S hS
      refine convexHull_min ?_ ?_
      · intro y hy
        have hy3 := hS hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy3
        rcases hy3 with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num,
            fun _ => hy, fun h => absurd h (lt_irrefl 0), fun h => absurd h (lt_irrefl 0), by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num,
            fun h => absurd h (lt_irrefl 0), fun _ => hy, fun h => absurd h (lt_irrefl 0), by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num,
            fun h => absurd h (lt_irrefl 0), fun h => absurd h (lt_irrefl 0), fun _ => hy, by simp⟩
      · rintro x ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, husum, hp₀u, hp₁u, hp₂u, rfl⟩
          y ⟨v₀, v₁, v₂, hv₀, hv₁, hv₂, hvsum, hp₀v, hp₁v, hp₂v, rfl⟩ a b ha hb hab
        refine ⟨a * u₀ + b * v₀, a * u₁ + b * v₁, a * u₂ + b * v₂,
          by positivity, by positivity, by positivity, by nlinarith, ?_, ?_, ?_, ?_⟩
        · intro hpos; by_contra hnot
          have : u₀ ≤ 0 := le_of_not_gt (fun h => hnot (hp₀u h))
          have : v₀ ≤ 0 := le_of_not_gt (fun h => hnot (hp₀v h))
          nlinarith
        · intro hpos; by_contra hnot
          have : u₁ ≤ 0 := le_of_not_gt (fun h => hnot (hp₁u h))
          have : v₁ ≤ 0 := le_of_not_gt (fun h => hnot (hp₁v h))
          nlinarith
        · intro hpos; by_contra hnot
          have : u₂ ≤ 0 := le_of_not_gt (fun h => hnot (hp₂u h))
          have : v₂ ≤ 0 := le_of_not_gt (fun h => hnot (hp₂v h))
          nlinarith
        · ext <;> simp <;> ring
    have hWeightsMemHull : ∀ (p₀ p₁ p₂ : ℝ × ℝ) (T : Set (ℝ × ℝ)) (u₀ u₁ u₂ : ℝ),
        0 ≤ u₀ → 0 ≤ u₁ → 0 ≤ u₂ → u₀ + u₁ + u₂ = 1 →
        (0 < u₀ → p₀ ∈ T) → (0 < u₁ → p₁ ∈ T) → (0 < u₂ → p₂ ∈ T) →
        u₀ • p₀ + u₁ • p₁ + u₂ • p₂ ∈ convexHull ℝ T := by
      intro p₀ p₁ p₂ T u₀ u₁ u₂ hu₀ hu₁ hu₂ husum hp₀ hp₁ hp₂
      have hW2 : ∀ (q₁ q₂ : ℝ × ℝ) (a₁ a₂ : ℝ),
          0 ≤ a₁ → 0 ≤ a₂ → a₁ + a₂ = 1 →
          (0 < a₁ → q₁ ∈ convexHull ℝ T) → (0 < a₂ → q₂ ∈ convexHull ℝ T) →
          a₁ • q₁ + a₂ • q₂ ∈ convexHull ℝ T := by
        intro q₁ q₂ a₁ a₂ ha₁ ha₂ ha12 hq₁ hq₂
        rcases eq_or_lt_of_le ha₁ with rfl | ha₁_pos
        · have ha₂1 : a₂ = 1 := by linarith
          subst ha₂1; simpa using hq₂ one_pos
        · rcases eq_or_lt_of_le ha₂ with rfl | ha₂_pos
          · have ha₁1 : a₁ = 1 := by linarith
            subst ha₁1; simpa using hq₁ one_pos
          · exact (convex_convexHull ℝ T) (hq₁ ha₁_pos) (hq₂ ha₂_pos) ha₁ ha₂ ha12
      by_cases h12 : u₁ + u₂ = 0
      · have hu₁0 : u₁ = 0 := by linarith
        have hu₂0 : u₂ = 0 := by linarith
        have hu₀1 : u₀ = 1 := by linarith
        subst hu₁0; subst hu₂0; subst hu₀1
        simpa using subset_convexHull ℝ T (hp₀ one_pos)
      · have h12_pos : 0 < u₁ + u₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
        let q := (u₁ / (u₁ + u₂)) • p₁ + (u₂ / (u₁ + u₂)) • p₂
        have hq : q ∈ convexHull ℝ T := by
          refine hW2 p₁ p₂ (u₁ / (u₁ + u₂)) (u₂ / (u₁ + u₂))
            (div_nonneg hu₁ (le_of_lt h12_pos)) (div_nonneg hu₂ (le_of_lt h12_pos))
            (by rw [← add_div, div_self (ne_of_gt h12_pos)]) ?_ ?_
          · intro hpos
            have hu₁_pos : 0 < u₁ := by
              by_contra hle; have hu₁0 : u₁ = 0 := by linarith
              rw [hu₁0, zero_div] at hpos; exact lt_irrefl 0 hpos
            exact subset_convexHull ℝ T (hp₁ hu₁_pos)
          · intro hpos
            have hu₂_pos : 0 < u₂ := by
              by_contra hle; have hu₂0 : u₂ = 0 := by linarith
              rw [hu₂0, zero_div] at hpos; exact lt_irrefl 0 hpos
            exact subset_convexHull ℝ T (hp₂ hu₂_pos)
        have hcomb : u₀ • p₀ + (u₁ + u₂) • q ∈ convexHull ℝ T :=
          hW2 p₀ q u₀ (u₁ + u₂) hu₀ (le_of_lt h12_pos) (by linarith)
            (fun h => subset_convexHull ℝ T (hp₀ h)) (fun _ => hq)
        have heq_q : u₀ • p₀ + (u₁ + u₂) • q = u₀ • p₀ + u₁ • p₁ + u₂ • p₂ := by
          dsimp only [q]
          rw [smul_add, smul_smul, smul_smul,
            mul_div_cancel₀ u₁ (ne_of_gt h12_pos),
            mul_div_cancel₀ u₂ (ne_of_gt h12_pos), ← add_assoc]
        rwa [← heq_q]
    have hCramer : ∀ (p₀ p₁ p₂ : ℝ × ℝ), 0 < det2D (p₁ - p₀) (p₂ - p₀) →
        ∀ (w₀ w₁ w₂ u₀ u₁ u₂ : ℝ),
          w₀ + w₁ + w₂ = 1 → u₀ + u₁ + u₂ = 1 →
          w₀ • p₀ + w₁ • p₁ + w₂ • p₂ = u₀ • p₀ + u₁ • p₁ + u₂ • p₂ →
          w₀ = u₀ ∧ w₁ = u₁ ∧ w₂ = u₂ := by
      intro p₀ p₁ p₂ hdet_pos w₀ w₁ w₂ u₀ u₁ u₂ hw hu heq
      have heq1 : (w₀ • p₀ + w₁ • p₁ + w₂ • p₂).1 = (u₀ • p₀ + u₁ • p₁ + u₂ • p₂).1 :=
        congrArg Prod.fst heq
      have heq2 : (w₀ • p₀ + w₁ • p₁ + w₂ • p₂).2 = (u₀ • p₀ + u₁ • p₁ + u₂ • p₂).2 :=
        congrArg Prod.snd heq
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at heq1 heq2
      dsimp only [det2D, Prod.fst_sub, Prod.snd_sub] at hdet_pos
      have hw0 : w₀ = 1 - w₁ - w₂ := by linarith
      have hu0 : u₀ = 1 - u₁ - u₂ := by linarith
      rw [hw0, hu0] at heq1 heq2
      have hd1 : (w₁ - u₁) * ((p₁.1 - p₀.1) * (p₂.2 - p₀.2) - (p₁.2 - p₀.2) * (p₂.1 - p₀.1)) = 0 := by
        linear_combination (p₂.2 - p₀.2) * heq1 - (p₂.1 - p₀.1) * heq2
      have hd2 : (w₂ - u₂) * ((p₁.1 - p₀.1) * (p₂.2 - p₀.2) - (p₁.2 - p₀.2) * (p₂.1 - p₀.1)) = 0 := by
        linear_combination (p₁.1 - p₀.1) * heq2 - (p₁.2 - p₀.2) * heq1
      have hw1 : w₁ = u₁ := by
        rcases mul_eq_zero.mp hd1 with h | h <;> linarith
      have hw2 : w₂ = u₂ := by
        rcases mul_eq_zero.mp hd2 with h | h <;> linarith
      exact ⟨by linarith, hw1, hw2⟩
    have hSegInter : ∀ {a₁ b₁ a₂ b₂ x : ℝ × ℝ},
        (a₁, b₁) ∈ dirE → (a₂, b₂) ∈ dirE →
        x ∈ segment ℝ a₁ b₁ → x ∈ segment ℝ a₂ b₂ →
        x ∈ convexHull ℝ (({a₁, b₁} : Set (ℝ × ℝ)) ∩ {a₂, b₂}) := by
      intro a₁ b₁ a₂ b₂ x he₁ he₂ hx₁ hx₂
      have hEdgeSub : ∀ {a b : ℝ × ℝ} {t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)},
          (a, b) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] →
          ({a, b} : Set (ℝ × ℝ)) ⊆ {t.1, t.2.1, t.2.2} := by
        intro a b t hmem y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
      rcases List.mem_flatMap.mp he₁ with ⟨t₁, ht₁, hmem₁⟩
      rcases List.mem_flatMap.mp he₂ with ⟨t₂, ht₂, hmem₂⟩
      let V₁ : Set (ℝ × ℝ) := {t₁.1, t₁.2.1, t₁.2.2}
      let V₂ : Set (ℝ × ℝ) := {t₂.1, t₂.2.1, t₂.2.2}
      have hsub₁ : ({a₁, b₁} : Set (ℝ × ℝ)) ⊆ V₁ := hEdgeSub hmem₁
      have hsub₂ : ({a₂, b₂} : Set (ℝ × ℝ)) ⊆ V₂ := hEdgeSub hmem₂
      rw [← convexHull_pair] at hx₁ hx₂
      have hx_tri₁ : x ∈ triHull2D t₁ := convexHull_mono hsub₁ hx₁
      have hx_tri₂ : x ∈ triHull2D t₂ := convexHull_mono hsub₂ hx₂
      have hx_inter : x ∈ convexHull ℝ (V₁ ∩ V₂) := by
        rw [← hhull t₁ ht₁ t₂ ht₂]
        exact ⟨hx_tri₁, hx_tri₂⟩
      
      obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hw_sum, hw_p₀, hw_p₁, hw_p₂, hx_w⟩ :=
        hHullSubH3 t₁.1 t₁.2.1 t₁.2.2 {a₁, b₁} hsub₁ hx₁
      obtain ⟨u₀, u₁, u₂, _, _, _, hu_sum, hu_p₀, hu_p₁, hu_p₂, hx_u⟩ :=
        hHullSubH3 t₁.1 t₁.2.1 t₁.2.2 (V₁ ∩ V₂) Set.inter_subset_left hx_inter
      obtain ⟨rfl, rfl, rfl⟩ :=
        hCramer t₁.1 t₁.2.1 t₁.2.2 (hdet t₁ ht₁) w₀ w₁ w₂ u₀ u₁ u₂ hw_sum hu_sum
          (hx_w.symm.trans hx_u)
      have hx_mid : x ∈ convexHull ℝ (({a₁, b₁} : Set (ℝ × ℝ)) ∩ V₂) := by
        rw [hx_w]
        exact hWeightsMemHull t₁.1 t₁.2.1 t₁.2.2 ({a₁, b₁} ∩ V₂) w₀ w₁ w₂ hw₀ hw₁ hw₂ hw_sum
          (fun h => ⟨hw_p₀ h, (hu_p₀ h).2⟩)
          (fun h => ⟨hw_p₁ h, (hu_p₁ h).2⟩)
          (fun h => ⟨hw_p₂ h, (hu_p₂ h).2⟩)
      
      obtain ⟨v₀, v₁, v₂, _, _, _, hv_sum, hv_q₀, hv_q₁, hv_q₂, hx_v⟩ :=
        hHullSubH3 t₂.1 t₂.2.1 t₂.2.2 ({a₁, b₁} ∩ V₂) Set.inter_subset_right hx_mid
      obtain ⟨z₀, z₁, z₂, hz₀, hz₁, hz₂, hz_sum, hz_q₀, hz_q₁, hz_q₂, hx_z⟩ :=
        hHullSubH3 t₂.1 t₂.2.1 t₂.2.2 {a₂, b₂} hsub₂ hx₂
      obtain ⟨rfl, rfl, rfl⟩ :=
        hCramer t₂.1 t₂.2.1 t₂.2.2 (hdet t₂ ht₂) v₀ v₁ v₂ z₀ z₁ z₂ hv_sum hz_sum
          (hx_v.symm.trans hx_z)
      rw [hx_z]
      exact hWeightsMemHull t₂.1 t₂.2.1 t₂.2.2 ({a₁, b₁} ∩ {a₂, b₂}) v₀ v₁ v₂ hz₀ hz₁ hz₂ hv_sum
        (fun h => ⟨(hv_q₀ h).1, hz_q₀ h⟩)
        (fun h => ⟨(hv_q₁ h).1, hz_q₁ h⟩)
        (fun h => ⟨(hv_q₂ h).1, hz_q₂ h⟩)
    
    refine ⟨hQ3, ?_, ?_, ?_⟩
    · intro i hEq
      have hidx := (List.Nodup.getElem_inj_iff hQnd).mp hEq
      by_cases hlt : i.val + 1 < Q.length
      · rw [Nat.mod_eq_of_lt hlt] at hidx; omega
      · have hiQ : i.val + 1 = Q.length := by omega
        rw [hiQ, Nat.mod_self] at hidx; omega
    · intro i x hx
      let m₁ := (i.val + 1) % Q.length
      let m₂ := (i.val + 2) % Q.length
      let j₁ : Fin Q.length := ⟨m₁, Nat.mod_lt _ (by omega)⟩
      have hj₁_next : (j₁.val + 1) % Q.length = m₂ := by
        dsimp only [j₁, m₁, m₂]
        calc ((i.val + 1) % Q.length + 1) % Q.length
            = ((i.val + 1) % Q.length + 1 % Q.length) % Q.length := by
              rw [Nat.mod_eq_of_lt (by omega : 1 < Q.length)]
          _ = (i.val + 1 + 1) % Q.length := (Nat.add_mod _ _ _).symm
          _ = (i.val + 2) % Q.length := rfl
      have he₁ : (Q[i.val]'i.isLt, Q[m₁]'(Nat.mod_lt _ (by omega))) ∈ dirE := hQdir i
      have he₂ : (Q[m₁]'(Nat.mod_lt _ (by omega)), Q[m₂]'(Nat.mod_lt _ (by omega))) ∈ dirE := by
        have hd := hQdir j₁
        have hGetQ : ∀ {a b : ℕ} (ha : a < Q.length) (hb : b < Q.length),
            a = b → Q[a]'ha = Q[b]'hb := by
          rintro a _ ha _ rfl; rfl
        have hEqQ : Q[(j₁.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j₁.isLt)) =
            Q[m₂]'(Nat.mod_lt _ (by omega)) :=
          hGetQ _ _ hj₁_next
        rw [hEqQ] at hd
        exact hd
      have h_i_ne_m₂ : i.val ≠ m₂ := by
        dsimp only [m₂]
        intro hEq
        by_cases hlt2 : i.val + 2 < Q.length
        · rw [Nat.mod_eq_of_lt hlt2] at hEq; omega
        · let d := i.val + 2 - Q.length
          have hd_lt : d < Q.length := by dsimp only [d]; omega
          have hsplit : i.val + 2 = Q.length + d := by dsimp only [d]; omega
          have hmod2 : (i.val + 2) % Q.length = d := by
            rw [hsplit, Nat.add_mod_left, Nat.mod_eq_of_lt hd_lt]
          rw [hmod2] at hEq; dsimp only [d] at hEq; omega
      have hQi_ne_Qm₂ : Q[i.val]'i.isLt ≠ Q[m₂]'(Nat.mod_lt _ (by omega)) :=
        fun h => h_i_ne_m₂ ((List.Nodup.getElem_inj_iff hQnd).mp h)
      have hInterEq :
          (({Q[i.val]'i.isLt, Q[m₁]'(Nat.mod_lt _ (by omega))} : Set (ℝ × ℝ)) ∩
           {Q[m₁]'(Nat.mod_lt _ (by omega)), Q[m₂]'(Nat.mod_lt _ (by omega))}) =
          {Q[m₁]'(Nat.mod_lt _ (by omega))} := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨h1 | h1, h2 | h2⟩
          · exact h2
          · exact absurd (h1.symm.trans h2) hQi_ne_Qm₂
          · exact h1
          · exact h1
        · rintro rfl
          exact ⟨Or.inr rfl, Or.inl rfl⟩
      have hx_hull := hSegInter he₁ he₂ hx.1 hx.2
      rwa [hInterEq, convexHull_singleton] at hx_hull
    · intro i j hij hij1 hji1
      rw [Set.disjoint_iff_inter_eq_empty]
      ext x
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hx₁, hx₂⟩
      have hi1j1 : (i.val + 1) % Q.length ≠ (j.val + 1) % Q.length := by
        intro hEq
        by_cases h1 : i.val + 1 < Q.length <;> by_cases h2 : j.val + 1 < Q.length
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hEq; exact hij (by omega)
        · have hjQ : j.val + 1 = Q.length := by omega
          rw [Nat.mod_eq_of_lt h1, hjQ, Nat.mod_self] at hEq; omega
        · have hiQ : i.val + 1 = Q.length := by omega
          rw [hiQ, Nat.mod_self, Nat.mod_eq_of_lt h2] at hEq; omega
        · exact hij (by omega)
      have hInterEmpty :
          (({Q[i.val]'i.isLt, Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (by omega))} : Set (ℝ × ℝ)) ∩
           {Q[j.val]'j.isLt, Q[(j.val + 1) % Q.length]'(Nat.mod_lt _ (by omega))}) = ∅ := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨rfl | rfl, h2 | h2⟩
        · exact hij ((List.Nodup.getElem_inj_iff hQnd).mp h2)
        · exact hji1 ((List.Nodup.getElem_inj_iff hQnd).mp h2.symm)
        · exact hij1 ((List.Nodup.getElem_inj_iff hQnd).mp h2)
        · exact hi1j1 ((List.Nodup.getElem_inj_iff hQnd).mp h2)
      have hx_hull := hSegInter (hQdir i) (hQdir j) hx₁ hx₂
      rwa [hInterEmpty, convexHull_empty] at hx_hull


theorem sd2_join_simplex_slice_euler_one : ∀ (hPlanarEuler :
        ∀ (Q : List (ℝ × ℝ)) (tris₂ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
          IsSimplePoly2D Q →
          tris₂ ≠ [] →
          tris₂.Nodup →
          (let dirE : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
             tris₂.flatMap (fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]);
           dirE.Nodup →
           (∀ t ∈ tris₂, 0 < det2D (t.2.1 - t.1) (t.2.2 - t.1)) →
           (∀ t₁ ∈ tris₂, ∀ t₂ ∈ tris₂,
             triHull2D t₁ ∩ triHull2D t₂ =
               convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set (ℝ × ℝ)) ∩ {t₂.1, t₂.2.1, t₂.2.2})) →
           (∀ i : Fin Q.length,
             (Q[i.val]'i.isLt,
              Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∈ dirE) →
           (∀ e ∈ dirE,
             (e.2, e.1) ∉ dirE ↔
               ∃ i : Fin Q.length,
                 e = (Q[i.val]'i.isLt,
                      Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) →
           ((sd2PlanarVerts tris₂).card : ℤ) - ((sd2PlanarUndirEdges tris₂).card : ℤ) +
             (tris₂.length : ℤ) = 1))
      (h_tilde Φ_step : R3 → R3) (Y_m : Set R3)
      (p : ℝ × ℝ) (r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ : ℝ) (K : List AnnTri3)
      (c_shell c_slit η₀ R_box ε_top ε_bot : ℝ)
      (Ψ_K Φ_bic f₂_fn : R3 → ℝ) (π₀ ρ_out : R3 → R3)
      (cells_core cells_MK : List PolyCell3)
      (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
      (S₀ : List (Fin K₀.n × Fin K₀.n × Fin K₀.n))
      (sideOfSimp : Finset (Fin K₀.n) → ℝ)
      (cellsOfTet₁ : (Fin (combSd K₀).n × Fin (combSd K₀).n ×
                      Fin (combSd K₀).n × Fin (combSd K₀).n) → List PolyCell3)
      (planes_1 planes_2 : List (R3 × ℝ)) (G₁ : R3 → ℝ)
      (sgn : ℝ) (S_raw : List AnnTri3),
      (∀ i : Fin 3, IsGlobalPA (fun z => Φ_step z i)) →
      0 < δ_r → 4 * δ_r ≤ r₀ → 0 < μ_r → 2 * μ_r ≤ δ_r →
      0 < ℓ_a → ℓ_a < ℓ_b → ℓ_b < ℓ₁' → ℓ₁' < ℓ₂ →
      (sgn = 1 ∨ sgn = -1) →
      IsSd2CoreSlitBundle h_tilde Φ_step Y_m p r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ K
        c_shell c_slit η₀ R_box ε_top ε_bot Ψ_K Φ_bic f₂_fn π₀ ρ_out
        cells_core cells_MK K₀ V_S₀ S₀ sideOfSimp cellsOfTet₁ planes_1 planes_2 G₁ →
      IsSd2SignedSliceStarBundle K₀ V_S₀ sideOfSimp cellsOfTet₁ Ψ_K c_slit sgn S_raw →
      (let K₁ := combSd K₀;
       let J_sgn := sd2JoinSimps K₀ V_S₀ sideOfSimp sgn;
       ∃ (minSimpV : R3 → Finset (Fin K₁.n))
         (minSimpE : Finset R3 → Finset (Fin K₁.n))
         (minSimpT : AnnTri3 → Finset (Fin K₁.n)),
         (∀ v ∈ sd2AnnVertFinset S_raw, minSimpV v ∈ J_sgn ∧
           ∀ F ∈ J_sgn, v ∈ K₁.geomMap '' simplexCarrier K₁.n F ↔ minSimpV v ⊆ F) ∧
         (∀ e ∈ annUndirEdges S_raw, minSimpE e ∈ J_sgn ∧
           ∀ F ∈ J_sgn, (e : Set R3) ⊆ K₁.geomMap '' simplexCarrier K₁.n F ↔ minSimpE e ⊆ F) ∧
         (∀ t ∈ sd2AnnTriFinset S_raw, minSimpT t ∈ J_sgn ∧
           ∀ F ∈ J_sgn,
             ({t.1, t.2.1, t.2.2} : Set R3) ⊆ K₁.geomMap '' simplexCarrier K₁.n F ↔
               minSimpT t ⊆ F) ∧
         (∀ F ∈ J_sgn,
           (((sd2AnnVertFinset S_raw).filter (fun v => minSimpV v ⊆ F)).card : ℤ) -
           (((annUndirEdges S_raw).filter (fun e => minSimpE e ⊆ F)).card : ℤ) +
           (((sd2AnnTriFinset S_raw).filter (fun t => minSimpT t ⊆ F)).card : ℤ) = 1)) :=
by
  intro hPlanarEuler h_tilde Φ_step Y_m p r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ K
    c_shell c_slit η₀ R_box ε_top ε_bot Ψ_K Φ_bic f₂_fn π₀ ρ_out
    cells_core cells_MK K₀ V_S₀ S₀ sideOfSimp cellsOfTet₁ planes_1 planes_2 G₁
    sgn S_raw hGPA_Φ hδ_pos hr₀_ge hμ_pos hμ_le hℓa_pos hℓab hℓb1 hℓ12
    hsgn hCore hStar
  classical
  let K₁ := combSd K₀
  let eV₁ : ↥(combManSimps K₀) ≃ Fin K₁.n := (combManSimps K₀).equivFin
  let V_S₁ : Finset (Fin K₁.n) := Finset.univ.filter (fun u => (eV₁.symm u).1 ⊆ V_S₀)
  let J_sgn := sd2JoinSimps K₀ V_S₀ sideOfSimp sgn
  obtain ⟨stars, minSimpV, minSimpE, minSimpT, hSpec⟩ :=
    sd2_join_ray_mono_and_min_simp_support
      h_tilde Φ_step Y_m p r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ K
      c_shell c_slit η₀ R_box ε_top ε_bot Ψ_K Φ_bic f₂_fn π₀ ρ_out
      cells_core cells_MK K₀ V_S₀ S₀ sideOfSimp cellsOfTet₁ planes_1 planes_2 G₁
      sgn S_raw hGPA_Φ hδ_pos hr₀_ge hμ_pos hμ_le hℓa_pos hℓab hℓb1 hℓ12
      hsgn hCore hStar
  have hSpec' := hSpec
  rcases hSpec' with
    ⟨_, _, _, _, _, _, hJ_sub, hJ_ext, hJ_down, hTet_prop, _, _, _, _,
     hMinV_spec, hMinE_spec, hMinT_spec, _⟩
  obtain ⟨hEdgeSlice, hFaceSlice⟩ :=
    sd2_join_edge_and_face_chain_slices K₁ V_S₁ J_sgn cellsOfTet₁ Ψ_K c_slit S_raw
      stars minSimpV minSimpE minSimpT hSpec
  obtain ⟨hCycleGlue, hPolyOrient⟩ := sd2_planar_cycle_orientation_and_simple_poly
  have hCardBounds : ∀ G ∈ J_sgn, 2 ≤ G.card ∧ G.card ≤ 4 := by
    intro G hG
    obtain ⟨hGA, hGB, t₁, ht₁_mem, hG_sub, ht₁_J⟩ := hJ_ext G hG
    have h1 : 1 ≤ (G ∩ V_S₁).card := Finset.card_pos.mpr hGA
    have h2 : 1 ≤ (G \ V_S₁).card := Finset.card_pos.mpr hGB
    have hsum : (G ∩ V_S₁).card + (G \ V_S₁).card = G.card :=
      Finset.card_inter_add_card_sdiff G V_S₁
    have hle4 : G.card ≤ (tetFinset t₁).card := Finset.card_le_card hG_sub
    have hcard4 : (tetFinset t₁).card = 4 := (hTet_prop t₁ ht₁_mem ht₁_J).1
    omega
  refine ⟨minSimpV, minSimpE, minSimpT, ?_, ?_, ?_, ?_⟩
  · intro v hv
    exact ⟨(hMinV_spec v hv).2.1, fun F hF => (hMinV_spec v hv).2.2 F (hJ_sub hF)⟩
  · intro e he
    exact ⟨(hMinE_spec e he).2.1, fun F hF => (hMinE_spec e he).2.2 F (hJ_sub hF)⟩
  · intro t ht
    exact ⟨(hMinT_spec t ht).2.2.1, fun F hF => (hMinT_spec t ht).2.2.2 F (hJ_sub hF)⟩
  · intro F hF
    have hF_bds := hCardBounds F hF
    have hF_cases : F.card = 2 ∨ F.card = 3 ∨ F.card = 4 := by omega
    rcases hF_cases with hC2 | hC3 | hC4
    · exact (hEdgeSlice F hF hC2).2
    · exact (hFaceSlice F hF hC3).2
    · obtain ⟨hFA, hFB, t₁, ht₁_mem, hF_sub, ht₁_J⟩ := hJ_ext F hF
      have ht₁_card4 : (tetFinset t₁).card = 4 := (hTet_prop t₁ ht₁_mem ht₁_J).1
      have hF_eq : F = tetFinset t₁ :=
        Finset.eq_of_subset_of_card_le hF_sub (by omega)
      rw [hF_eq]
      let F₄ := tetFinset t₁
      let T_tet : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
      have hTet_all := hTet_prop t₁ ht₁_mem ht₁_J
      have hPolyEq : polyCellSet (tetCell T_tet) = K₁.geomMap '' simplexCarrier K₁.n F₄ :=
        hTet_all.2.2.1
      let A := F₄ ∩ V_S₁
      let B := F₄ \ V_S₁
      have hA_ne : A.Nonempty := (hJ_ext F₄ ht₁_J).1
      have hB_ne : B.Nonempty := (hJ_ext F₄ ht₁_J).2.1
      have hDisj_AB : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro u huA huB
        exact (Finset.mem_sdiff.mp huB).2 (Finset.mem_inter.mp huA).2
      have hUnion_AB : F₄ = A ∪ B := by
        ext u
        simp only [A, B, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
      have hSubJoin : ∀ S : Finset (Fin K₁.n),
          S ⊆ F₄ → (S ∩ A).Nonempty → (S ∩ B).Nonempty → S ∈ J_sgn := by
        intro S hS hSA hSB
        have hSV : (S ∩ V_S₁).Nonempty := by
          rcases hSA with ⟨u, hu⟩
          exact ⟨u, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hu).1,
            (Finset.mem_inter.mp (Finset.mem_inter.mp hu).2).2⟩⟩
        have hSD : (S \ V_S₁).Nonempty := by
          rcases hSB with ⟨u, hu⟩
          exact ⟨u, Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hu).1,
            (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu).2).2⟩⟩
        exact hJ_down F₄ ht₁_J S hS hSV hSD
      have hJoinSub : ∀ S : Finset (Fin K₁.n),
          S ⊆ F₄ → S ∈ J_sgn → (S ∩ A).Nonempty ∧ (S ∩ B).Nonempty := by
        intro S hS hSJ
        obtain ⟨hSV, hSD, _⟩ := hJ_ext S hSJ
        constructor
        · rcases hSV with ⟨u, hu⟩
          rcases Finset.mem_inter.mp hu with ⟨huS, huV⟩
          exact ⟨u, Finset.mem_inter.mpr ⟨huS, Finset.mem_inter.mpr ⟨hS huS, huV⟩⟩⟩
        · rcases hSD with ⟨u, hu⟩
          rcases Finset.mem_sdiff.mp hu with ⟨huS, huV⟩
          exact ⟨u, Finset.mem_inter.mpr ⟨huS, Finset.mem_sdiff.mpr ⟨hS huS, huV⟩⟩⟩
      let y_corner : Finset (Fin K₁.n) → R3 := fun E =>
        if h : E ∈ J_sgn ∧ E.card = 2 then
          Classical.choose (hEdgeSlice E h.1 h.2).1
        else 0
      let chOf : Finset (Fin K₁.n) → List R3 := fun F' =>
        if h : F' ∈ J_sgn ∧ F'.card = 3 then
          Classical.choose (hFaceSlice F' h.1 h.2).1
        else []
      have hy_corner_spec : ∀ E : Finset (Fin K₁.n),
          E ∈ J_sgn → E.card = 2 →
          y_corner E ∈ sd2AnnVertFinset S_raw ∧ minSimpV (y_corner E) = E ∧
          ∀ v : R3, v ∈ (sd2AnnVertFinset S_raw).filter (fun v => minSimpV v ⊆ E) ↔
            v = y_corner E := by
        intro E hEJ hE2
        have hcond : E ∈ J_sgn ∧ E.card = 2 := ⟨hEJ, hE2⟩
        have hEq : y_corner E = Classical.choose (hEdgeSlice E hEJ hE2).1 := dif_pos hcond
        have hch := Classical.choose_spec (hEdgeSlice E hEJ hE2).1
        rw [← hEq] at hch
        have hmem_filt : y_corner E ∈ (sd2AnnVertFinset S_raw).filter (fun v => minSimpV v ⊆ E) :=
          (hch.2.1 (y_corner E)).mpr rfl
        rcases Finset.mem_filter.mp hmem_filt with ⟨hv_raw, hsub_E⟩
        have hv_J : minSimpV (y_corner E) ∈ J_sgn := (hMinV_spec (y_corner E) hv_raw).2.1
        have hv_ge2 : 2 ≤ (minSimpV (y_corner E)).card := (hCardBounds _ hv_J).1
        have hmin_eq : minSimpV (y_corner E) = E :=
          Finset.eq_of_subset_of_card_le hsub_E (by omega)
        exact ⟨hv_raw, hmin_eq, hch.2.1⟩
      have hchOf_spec : ∀ F' : Finset (Fin K₁.n),
          F' ∈ J_sgn → F'.card = 3 →
          (let ch := chOf F';
           2 ≤ ch.length ∧
           ch.Nodup ∧
           (∀ v : R3,
             v ∈ ch ↔ v ∈ (sd2AnnVertFinset S_raw).filter (fun v => minSimpV v ⊆ F')) ∧
           (∀ e : Finset R3,
             e ∈ (annUndirEdges S_raw).filter (fun e => minSimpE e ⊆ F') ↔
               ∃ (k : ℕ) (hk : k + 1 < ch.length),
                 (e : Set R3) = {ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk}) ∧
           (∀ (h0 : 0 < ch.length) (hL : ch.length - 1 < ch.length) (v : R3),
             (v = ch[0]'h0 ∨ v = ch[ch.length - 1]'hL) ↔
               (v ∈ ch ∧ (minSimpV v).card = 2)) ∧
           (∀ (k : ℕ) (hk : k < ch.length),
             0 < k → k < ch.length - 1 → minSimpV (ch[k]'hk) = F')) := by
        intro F' hF'J hF'3
        have hcond : F' ∈ J_sgn ∧ F'.card = 3 := ⟨hF'J, hF'3⟩
        have hEq : chOf F' = Classical.choose (hFaceSlice F' hF'J hF'3).1 := dif_pos hcond
        have hch := Classical.choose_spec (hFaceSlice F' hF'J hF'3).1
        rw [← hEq] at hch
        exact ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1, hch.2.2.2.2.2.1, hch.2.2.2.2.2.2⟩
      obtain ⟨C_F, hCF_len, hCF_nodup, hCF_verts, hCF_edges⟩ :=
        hCycleGlue F₄ A B minSimpV y_corner chOf ht₁_card4 hA_ne hB_ne hDisj_AB hUnion_AB
          (fun E hEF hEA hEB hE2 =>
            (hy_corner_spec E (hSubJoin E hEF hEA hEB) hE2).2.1)
          (fun F' hF'F hF'A hF'B hF'3 => by
            have hF'J : F' ∈ J_sgn := hSubJoin F' hF'F hF'A hF'B
            obtain ⟨hLen, hNod, hMem, _, hEnds, hInt⟩ := hchOf_spec F' hF'J hF'3
            refine ⟨hLen, hNod, ?_, hInt⟩
            intro h0 hL v
            rw [hEnds h0 hL v]
            constructor
            · rintro ⟨hv_ch, hv_c2⟩
              have hv_filt := (hMem v).mp hv_ch
              rcases Finset.mem_filter.mp hv_filt with ⟨hv_raw, hv_subF'⟩
              let E := minSimpV v
              have hEJ : E ∈ J_sgn := (hMinV_spec v hv_raw).2.1
              have hEF : E ⊆ F₄ := Finset.Subset.trans hv_subF' hF'F
              obtain ⟨hEA, hEB⟩ := hJoinSub E hEF hEJ
              have hv_in_E : v ∈ (sd2AnnVertFinset S_raw).filter (fun w => minSimpV w ⊆ E) :=
                Finset.mem_filter.mpr ⟨hv_raw, Finset.Subset.rfl⟩
              have hv_eq : v = y_corner E :=
                ((hy_corner_spec E hEJ hv_c2).2.2 v).mp hv_in_E
              exact ⟨E, hv_subF', hEA, hEB, hv_c2, hv_eq⟩
            · rintro ⟨E, hEF', hEA, hEB, hE2, rfl⟩
              have hEJ : E ∈ J_sgn := hSubJoin E (Finset.Subset.trans hEF' hF'F) hEA hEB
              obtain ⟨hy_raw, hy_min, _⟩ := hy_corner_spec E hEJ hE2
              have hy_filt : y_corner E ∈ (sd2AnnVertFinset S_raw).filter
                  (fun w => minSimpV w ⊆ F') :=
                Finset.mem_filter.mpr ⟨hy_raw, hy_min.symm ▸ hEF'⟩
              exact ⟨(hMem (y_corner E)).mpr hy_filt, hy_min.symm ▸ hE2⟩)
      have hCF_in_KF : ∀ v ∈ C_F, v ∈ {y : R3 | y ∈ polyCellSet (tetCell T_tet) ∧ Ψ_K y = c_slit} := by
        intro v hv
        obtain ⟨F', hF'F, hF'A, hF'B, hF'3, hv_ch⟩ := hCF_verts v hv
        have hF'J : F' ∈ J_sgn := hSubJoin F' hF'F hF'A hF'B
        obtain ⟨_, _, hMem, _, _, _⟩ := hchOf_spec F' hF'J hF'3
        have hv_filt := (hMem v).mp hv_ch
        rcases Finset.mem_filter.mp hv_filt with ⟨hv_raw, hv_subF'⟩
        have hv_c : Ψ_K v = c_slit := (hMinV_spec v hv_raw).1
        have hv_subF4 : minSimpV v ⊆ F₄ := Finset.Subset.trans hv_subF' hF'F
        have hv_car : v ∈ K₁.geomMap '' simplexCarrier K₁.n F₄ :=
          ((hMinV_spec v hv_raw).2.2 F₄ (hJ_sub ht₁_J)).mpr hv_subF4
        rw [← hPolyEq] at hv_car
        exact ⟨hv_car, hv_c⟩
      let S_F : List AnnTri3 :=
        (stars.filter (fun s => decide (s.1 = t₁))).flatMap
          (fun s => pullbackStarTris s.2.2.1 s.2.2.2)
      obtain ⟨π_2D, _, _, _, hInj_π, hSF_verts, hTris2_props, hBdry_fwd, hBdry_bwd⟩ :=
        sd2_tet_slice_bdry_edges_and_2d_proj K₁ V_S₁ J_sgn cellsOfTet₁ Ψ_K c_slit S_raw
          stars minSimpV minSimpE minSimpT t₁ hSpec ht₁_mem ht₁_J
      let tris₂ := S_F.map (fun t => (π_2D t.1, π_2D t.2.1, π_2D t.2.2))
      let dirE := tris₂.flatMap (fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)])
      rcases hTris2_props with
        ⟨htris₂_ne, htris₂_nodup, hdirE_nodup, htris₂_det, htris₂_hull,
         hCardV_eq, hCardE_eq, hCardT_eq⟩
      have hDirE_map : dirE = (annDirEdges S_F).map (fun d => (π_2D d.1, π_2D d.2)) := by
        dsimp only [dirE, tris₂, annDirEdges]
        rw [List.flatMap_map, List.map_flatMap]
        congr 1
      have hDirSF_in_KF : ∀ d ∈ annDirEdges S_F,
          d.1 ∈ {y : R3 | y ∈ polyCellSet (tetCell T_tet) ∧ Ψ_K y = c_slit} ∧
          d.2 ∈ {y : R3 | y ∈ polyCellSet (tetCell T_tet) ∧ Ψ_K y = c_slit} := by
        intro d hd
        rcases List.mem_flatMap.mp hd with ⟨t, htSF, hd_t⟩
        have ht1_mem : t.1 ∈ sd2AnnVertFinset S_F := by
          simp only [sd2AnnVertFinset, annSurfVerts, List.mem_toFinset, List.mem_dedup,
            List.mem_flatMap]
          exact ⟨t, htSF, by simp⟩
        have ht2_mem : t.2.1 ∈ sd2AnnVertFinset S_F := by
          simp only [sd2AnnVertFinset, annSurfVerts, List.mem_toFinset, List.mem_dedup,
            List.mem_flatMap]
          exact ⟨t, htSF, by simp⟩
        have ht3_mem : t.2.2 ∈ sd2AnnVertFinset S_F := by
          simp only [sd2AnnVertFinset, annSurfVerts, List.mem_toFinset, List.mem_dedup,
            List.mem_flatMap]
          exact ⟨t, htSF, by simp⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_t
        rcases hd_t with rfl | rfl | rfl
        · exact ⟨hSF_verts t.1 ht1_mem, hSF_verts t.2.1 ht2_mem⟩
        · exact ⟨hSF_verts t.2.1 ht2_mem, hSF_verts t.2.2 ht3_mem⟩
        · exact ⟨hSF_verts t.2.2 ht3_mem, hSF_verts t.1 ht1_mem⟩
      have hSwap_not_mem : ∀ d ∈ annDirEdges S_F,
          ((π_2D d.2, π_2D d.1) ∉ dirE ↔ (d.2, d.1) ∉ annDirEdges S_F) := by
        intro d hd
        rw [hDirE_map]
        constructor
        · intro hnot hmem
          exact hnot (List.mem_map.mpr ⟨(d.2, d.1), hmem, rfl⟩)
        · intro hnot hmem
          rcases List.mem_map.mp hmem with ⟨d', hd', heq⟩
          have hd_K := hDirSF_in_KF d hd
          have hd'_K := hDirSF_in_KF d' hd'
          have h1 : d'.1 = d.2 := hInj_π hd'_K.1 hd_K.2 (Prod.mk.inj heq).1
          have h2 : d'.2 = d.1 := hInj_π hd'_K.2 hd_K.1 (Prod.mk.inj heq).2
          have hd'_eq : d' = (d.2, d.1) := Prod.ext h1 h2
          exact hnot (hd'_eq ▸ hd')
      let C : List (ℝ × ℝ) := C_F.map π_2D
      have hC_len_eq : C.length = C_F.length := List.length_map _
      have hC_len3 : 3 ≤ C.length := by rw [hC_len_eq]; exact hCF_len
      have hC_nodup : C.Nodup :=
        hCF_nodup.map_on (fun x hx y hy hxy => hInj_π (hCF_in_KF x hx) (hCF_in_KF y hy) hxy)
      obtain ⟨Q, hQ_simple, hQ_in_dirE, hQ_bdry_iff⟩ :=
        hPolyOrient tris₂ C htris₂_ne htris₂_nodup hdirE_nodup htris₂_det htris₂_hull
          hC_len3 hC_nodup
          (fun d₂ hd₂ hnot₂ => by
            change d₂ ∈ dirE at hd₂
            change (d₂.2, d₂.1) ∉ dirE at hnot₂
            rw [hDirE_map] at hd₂
            rcases List.mem_map.mp hd₂ with ⟨d, hd, rfl⟩
            have hnot3 : (d.2, d.1) ∉ annDirEdges S_F := (hSwap_not_mem d hd).mp hnot₂
            obtain ⟨u_opp, hu_opp, hF'J, e, he_filt, he_set⟩ := (hBdry_fwd d hd).mp hnot3
            let F' := F₄ \ {u_opp}
            have hF'_sub : F' ⊆ F₄ := Finset.sdiff_subset
            have hF'_card3 : F'.card = 3 := by
              have hcs := Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hu_opp)
              dsimp only [F']
              rw [hcs, show F₄.card = 4 from ht₁_card4, Finset.card_singleton]
            obtain ⟨hF'A, hF'B⟩ := hJoinSub F' hF'_sub hF'J
            obtain ⟨_, _, _, hEdgeIff, _, _⟩ := hchOf_spec F' hF'J hF'_card3
            obtain ⟨k, hk, he_ch⟩ := (hEdgeIff e).mp he_filt
            have hd_pair : ({d.1, d.2} : Set R3) =
                {(chOf F')[k]'(Nat.lt_of_succ_lt hk), (chOf F')[k + 1]'hk} := by
              rw [← he_set, he_ch]
            obtain ⟨i, hi_pair⟩ :=
              (hCF_edges ({d.1, d.2} : Set R3)).mpr ⟨F', hF'_sub, hF'A, hF'B, hF'_card3, k, hk, hd_pair⟩
            refine ⟨⟨i.val, by rw [hC_len_eq]; exact i.isLt⟩, ?_⟩
            have himg := congrArg (fun S : Set R3 => π_2D '' S) hi_pair
            simp only [Set.image_insert_eq, Set.image_singleton] at himg
            have hget0 : C[i.val]'(by rw [hC_len_eq]; exact i.isLt) = π_2D (C_F[i.val]'i.isLt) :=
              List.getElem_map _
            have hmod_eq : (i.val + 1) % C.length = (i.val + 1) % C_F.length := by
              rw [hC_len_eq]
            have hget1 : C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by rw [hC_len_eq]; exact Nat.zero_lt_of_lt i.isLt)) =
                π_2D (C_F[(i.val + 1) % C_F.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
              simp only [C, List.getElem_map, hmod_eq]
            rw [hget0, hget1]
            exact himg)
          (fun i' => by
            let i : Fin C_F.length := ⟨i'.val, by rw [← hC_len_eq]; exact i'.isLt⟩
            let S : Set R3 :=
              {C_F[i.val]'i.isLt,
               C_F[(i.val + 1) % C_F.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))}
            obtain ⟨F', hF'_sub, hF'A, hF'B, hF'_card3, k, hk, hS_eq⟩ :=
              (hCF_edges S).mp ⟨i, rfl⟩
            have hF'J : F' ∈ J_sgn := hSubJoin F' hF'_sub hF'A hF'B
            have hdiff_card1 : (F₄ \ F').card = 1 := by
              have hcs := Finset.card_sdiff_of_subset hF'_sub
              rw [hcs, show F₄.card = 4 from ht₁_card4, hF'_card3]
            obtain ⟨u_opp, hu_diff_eq⟩ := Finset.card_eq_one.mp hdiff_card1
            have hu_mem_diff : u_opp ∈ F₄ \ F' := by
              rw [hu_diff_eq]
              exact Finset.mem_singleton_self u_opp
            have hu_opp : u_opp ∈ F₄ := (Finset.mem_sdiff.mp hu_mem_diff).1
            have hF'_eq_sdiff : F' = F₄ \ {u_opp} := by
              ext w
              simp only [Finset.mem_sdiff, Finset.mem_singleton]
              constructor
              · intro hw
                refine ⟨hF'_sub hw, ?_⟩
                intro hw_eq
                subst hw_eq
                exact (Finset.mem_sdiff.mp hu_mem_diff).2 hw
              · rintro ⟨hwF4, hw_ne⟩
                by_contra hnw
                have hw_in : w ∈ F₄ \ F' := Finset.mem_sdiff.mpr ⟨hwF4, hnw⟩
                rw [hu_diff_eq, Finset.mem_singleton] at hw_in
                exact hw_ne hw_in
            obtain ⟨_, _, _, hEdgeIff, _, _⟩ := hchOf_spec F' hF'J hF'_card3
            let a_pt := (chOf F')[k]'(Nat.lt_of_succ_lt hk)
            let b_pt := (chOf F')[k + 1]'hk
            let e : Finset R3 := {a_pt, b_pt}
            have he_coe : (e : Set R3) = {a_pt, b_pt} := by
              ext z
              simp [e]
            have he_filt : e ∈ (annUndirEdges S_raw).filter (fun e => minSimpE e ⊆ F') :=
              (hEdgeIff e).mpr ⟨k, hk, he_coe⟩
            have he_filt' : e ∈ (annUndirEdges S_raw).filter
                (fun e => minSimpE e ⊆ F₄ \ {u_opp}) := by
              rwa [← hF'_eq_sdiff]
            have hF4_sdiff_J : F₄ \ {u_opp} ∈ J_sgn := hF'_eq_sdiff ▸ hF'J
            obtain ⟨d, hd_mem, hd_not, hd_pair⟩ := hBdry_bwd u_opp hu_opp hF4_sdiff_J e he_filt'
            refine ⟨(π_2D d.1, π_2D d.2), ?_, (hSwap_not_mem d hd_mem).mpr hd_not, ?_⟩
            · change (π_2D d.1, π_2D d.2) ∈ dirE
              rw [hDirE_map]
              exact List.mem_map.mpr ⟨d, hd_mem, rfl⟩
            · have hpair3 : ({d.1, d.2} : Set R3) = S := by
                rw [← hd_pair, he_coe, ← hS_eq]
              have himg := congrArg (fun X : Set R3 => π_2D '' X) hpair3
              simp only [S, Set.image_insert_eq, Set.image_singleton] at himg
              have hget0 : C[i'.val]'i'.isLt = π_2D (C_F[i.val]'i.isLt) :=
                List.getElem_map _
              have hmod_eq : (i'.val + 1) % C.length = (i.val + 1) % C_F.length :=
                congrArg (fun n => (i'.val + 1) % n) hC_len_eq
              have hget1 : C[(i'.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt)) =
                  π_2D (C_F[(i.val + 1) % C_F.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
                simp only [C, List.getElem_map, hmod_eq]
              rw [hget0, hget1]
              exact himg)
      have hEuler2D :=
        hPlanarEuler Q tris₂ hQ_simple htris₂_ne htris₂_nodup hdirE_nodup
          htris₂_det htris₂_hull hQ_in_dirE hQ_bdry_iff
      rw [hCardV_eq, hCardE_eq, hCardT_eq] at hEuler2D
      exact hEuler2D


theorem sd2_join_poset_mobius_factorization : ∀ (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
      (sideOfSimp : Finset (Fin K₀.n) → ℝ) (sgn : ℝ)
      (χ_rel : Finset (Fin (combSd K₀).n) → ℤ),
      (∀ σ ∈ combManSimps K₀, σ ⊆ V_S₀ → σ.card ≤ 3) →
      (∀ σ ∈ combManSimps K₀, σ ⊆ V_S₀ → sd2PosetChi K₀ V_S₀ sideOfSimp sgn σ = 1) →
      (∀ F ∈ sd2JoinSimps K₀ V_S₀ sideOfSimp sgn,
        ∑ F' ∈ (sd2JoinSimps K₀ V_S₀ sideOfSimp sgn).filter (fun F' => F' ⊆ F), χ_rel F' = 1) →
      ∑ F ∈ sd2JoinSimps K₀ V_S₀ sideOfSimp sgn, χ_rel F =
        ∑ σ ∈ (combManSimps K₀).filter (fun σ => σ ⊆ V_S₀), (-1 : ℤ) ^ (σ.card - 1) :=
by
  intro K₀ V_S₀ sideOfSimp sgn χ_rel _hCardLe3 hPoset hCum
  let S_all : Finset (Finset (Fin K₀.n)) := combManSimps K₀
  let K₁ : CombMan3 := combSd K₀
  let eV₁ : ↥S_all ≃ Fin K₁.n := S_all.equivFin
  let simpOf : Fin K₁.n → Finset (Fin K₀.n) := fun u => (eV₁.symm u).1
  let V_S₁ : Finset (Fin K₁.n) := Finset.univ.filter (fun u => simpOf u ⊆ V_S₀)
  let J_sgn : Finset (Finset (Fin K₁.n)) := sd2JoinSimps K₀ V_S₀ sideOfSimp sgn
  let S₀_simps : Finset (Finset (Fin K₀.n)) := S_all.filter (fun σ => σ ⊆ V_S₀)
  let chainsEndingAt : Finset (Fin K₀.n) → Finset (Finset (Finset (Fin K₀.n))) :=
    fun S => (S.powerset.erase ∅).powerset.filter (fun C =>
      S ∈ C ∧ ∀ a ∈ C, ∀ b ∈ C, a ⊆ b ∨ b ⊆ a)
  
  have hSimpMem : ∀ u : Fin K₁.n, simpOf u ∈ S_all := fun u => (eV₁.symm u).2
  have hSimpInj : Function.Injective simpOf := by
    intro u v hEq
    exact eV₁.symm.injective (Subtype.ext hEq)
  have hSimpApply : ∀ (s : Finset (Fin K₀.n)) (hs : s ∈ S_all), simpOf (eV₁ ⟨s, hs⟩) = s := by
    intro s hs
    dsimp only [simpOf]
    rw [eV₁.symm_apply_apply]
  have hSimpDown : ∀ {M : CombMan3} {s τ : Finset (Fin M.n)},
      s ∈ combManSimps M → τ.Nonempty → τ ⊆ s → τ ∈ combManSimps M := by
    intro M s τ hs hτ hsub
    dsimp only [combManSimps] at hs ⊢
    rcases Finset.mem_biUnion.mp hs with ⟨t, ht, hst⟩
    rw [Finset.mem_erase, Finset.mem_powerset] at hst
    exact Finset.mem_biUnion.mpr ⟨t, ht,
      Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp hτ,
        Finset.mem_powerset.mpr (hsub.trans hst.2)⟩⟩
  have hSimpNe : ∀ {M : CombMan3} {s : Finset (Fin M.n)},
      s ∈ combManSimps M → s.Nonempty := by
    intro M s hs
    dsimp only [combManSimps] at hs
    rcases Finset.mem_biUnion.mp hs with ⟨t, _, hst⟩
    exact Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hst).1
  have hMemVS₁ : ∀ u : Fin K₁.n, u ∈ V_S₁ ↔ simpOf u ⊆ V_S₀ := by
    intro u
    simp only [V_S₁, Finset.mem_filter, Finset.mem_univ, true_and]
  have hMemJoin : ∀ F : Finset (Fin K₁.n),
      F ∈ J_sgn ↔ F ∈ combManSimps K₁ ∧ (F ∩ V_S₁).Nonempty ∧ (F \ V_S₁).Nonempty ∧
        ∀ u ∈ F \ V_S₁, sideOfSimp (simpOf u) = sgn := by
    intro F
    dsimp only [J_sgn, sd2JoinSimps]
    exact @Finset.mem_filter _ _ _ _ _
  have hMemPosetVerts : ∀ (σ : Finset (Fin K₀.n)) (u : Fin K₁.n),
      u ∈ sd2PosetVerts K₀ V_S₀ sideOfSimp sgn σ ↔
        σ ⊂ simpOf u ∧ ¬ (simpOf u ⊆ V_S₀) ∧ sideOfSimp (simpOf u) = sgn := by
    intro σ u
    dsimp only [sd2PosetVerts]
    rw [@Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    rfl
  have hMemPosetSimps : ∀ (σ : Finset (Fin K₀.n)) (β : Finset (Fin K₁.n)),
      β ∈ sd2PosetSimps K₀ V_S₀ sideOfSimp sgn σ ↔
        β ∈ combManSimps K₁ ∧ β ⊆ sd2PosetVerts K₀ V_S₀ sideOfSimp sgn σ := by
    intro σ β
    dsimp only [sd2PosetSimps, combManSimps]
    exact @Finset.mem_filter _ _ _ _ _
  
  have hPowAlt : ∀ {α : Type} [DecidableEq α] (γ : Finset α),
      γ.Nonempty → ∑ γ' ∈ γ.powerset.erase ∅, (-1 : ℤ) ^ γ'.card = -1 := by
    intro α _ γ ⟨x₀, hx₀⟩
    let g : (a : Finset α) → a ∈ γ.powerset → Finset α :=
      fun a _ => if x₀ ∈ a then a.erase x₀ else insert x₀ a
    have hg_mem : ∀ (a : Finset α) (ha : a ∈ γ.powerset), g a ha ∈ γ.powerset := by
      intro a ha
      rw [Finset.mem_powerset] at ha ⊢
      dsimp only [g]
      split_ifs with hx
      · exact (Finset.erase_subset x₀ a).trans ha
      · exact Finset.insert_subset_iff.mpr ⟨hx₀, ha⟩
    have hFull : ∑ a ∈ γ.powerset, (-1 : ℤ) ^ a.card = 0 := by
      refine Finset.sum_involution g ?_ ?_ hg_mem ?_
      · intro a _
        dsimp only [g]
        split_ifs with hx
        · have hcard : (a.erase x₀).card + 1 = a.card := Finset.card_erase_add_one hx
          rw [← hcard, pow_add, pow_one]
          ring
        · rw [Finset.card_insert_of_notMem hx, pow_add, pow_one]
          ring
      · intro a _ _ hEq
        dsimp only [g] at hEq
        split_ifs at hEq with hx
        · have hmem : x₀ ∈ a.erase x₀ := hEq.symm ▸ hx
          exact Finset.notMem_erase x₀ a hmem
        · have hmem : x₀ ∈ insert x₀ a := Finset.mem_insert_self x₀ a
          rw [hEq] at hmem
          exact hx hmem
      · intro a _
        dsimp only [g]
        by_cases hx : x₀ ∈ a
        · have hnot : x₀ ∉ a.erase x₀ := Finset.notMem_erase x₀ a
          simp only [hx, hnot, ↓reduceIte, Finset.insert_erase hx]
        · have hin : x₀ ∈ insert x₀ a := Finset.mem_insert_self x₀ a
          simp only [hx, hin, ↓reduceIte, Finset.erase_insert hx]
    have hSplit := Finset.add_sum_erase γ.powerset (fun a => (-1 : ℤ) ^ a.card)
      (Finset.empty_mem_powerset γ)
    rw [Finset.card_empty, pow_zero, hFull] at hSplit
    omega
  
  have hIdeal : ∀ F ∈ J_sgn, ∀ F' : Finset (Fin K₁.n), F' ⊆ F →
      (F' ∈ J_sgn ↔ (F' ∩ V_S₁).Nonempty ∧ (F' \ V_S₁).Nonempty) := by
    intro F hF F' hSub
    rw [hMemJoin F] at hF
    rw [hMemJoin F']
    constructor
    · rintro ⟨_, h1, h2, _⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      have hF'_ne : F'.Nonempty := by
        rcases h1 with ⟨u, hu⟩
        exact ⟨u, (Finset.mem_inter.mp hu).1⟩
      refine ⟨hSimpDown hF.1 hF'_ne hSub, h1, h2, fun u hu => ?_⟩
      rw [Finset.mem_sdiff] at hu
      exact hF.2.2.2 u (Finset.mem_sdiff.mpr ⟨hSub hu.1, hu.2⟩)
  have hAltIdeal : ∀ F ∈ J_sgn,
      ∑ F' ∈ J_sgn.filter (fun F' => F' ⊆ F), (-1 : ℤ) ^ F'.card = 1 := by
    intro F hF
    let α := F ∩ V_S₁
    let β := F \ V_S₁
    have hF' := (hMemJoin F).mp hF
    have hα : α.Nonempty := hF'.2.1
    have hβ : β.Nonempty := hF'.2.2.1
    let P := (α.powerset.erase ∅) ×ˢ (β.powerset.erase ∅)
    let J_F := J_sgn.filter (fun F' => F' ⊆ F)
    have hBij : ∑ F' ∈ J_F, (-1 : ℤ) ^ F'.card =
        ∑ p ∈ P, (-1 : ℤ) ^ p.1.card * (-1 : ℤ) ^ p.2.card := by
      refine Finset.sum_bij (fun F' _ => (F' ∩ V_S₁, F' \ V_S₁)) ?_ ?_ ?_ ?_
      · intro F' hF'_mem
        rcases Finset.mem_filter.mp hF'_mem with ⟨hF'_J, hF'_sub⟩
        have hF'_j := (hMemJoin F').mp hF'_J
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · refine Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp hF'_j.2.1, ?_⟩
          rw [Finset.mem_powerset]
          intro u hu
          rw [Finset.mem_inter] at hu ⊢
          exact ⟨hF'_sub hu.1, hu.2⟩
        · refine Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp hF'_j.2.2.1, ?_⟩
          rw [Finset.mem_powerset]
          intro u hu
          rw [Finset.mem_sdiff] at hu ⊢
          exact ⟨hF'_sub hu.1, hu.2⟩
      · intro F₁ _ F₂ _ hEq
        rcases Prod.mk.inj hEq with ⟨hEq1, hEq2⟩
        ext u
        by_cases hu : u ∈ V_S₁
        · have hiff : (u ∈ F₁ ∩ V_S₁) ↔ (u ∈ F₂ ∩ V_S₁) := by rw [hEq1]
          simpa only [Finset.mem_inter, hu, and_true] using hiff
        · have hiff : (u ∈ F₁ \ V_S₁) ↔ (u ∈ F₂ \ V_S₁) := by rw [hEq2]
          simpa only [Finset.mem_sdiff, hu, not_false_eq_true, and_true] using hiff
      · rintro ⟨a', b'⟩ hp
        rcases Finset.mem_product.mp hp with ⟨ha', hb'⟩
        rcases Finset.mem_erase.mp ha' with ⟨ha'_ne, ha'_sub⟩
        rcases Finset.mem_erase.mp hb' with ⟨hb'_ne, hb'_sub⟩
        rw [Finset.mem_powerset] at ha'_sub hb'_sub
        let F' := a' ∪ b'
        have hF'_sub : F' ⊆ F := Finset.union_subset
          (ha'_sub.trans Finset.inter_subset_left) (hb'_sub.trans Finset.sdiff_subset)
        have hInter : F' ∩ V_S₁ = a' := by
          ext u
          simp only [F', Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hu | hu, huV⟩
            · exact hu
            · exfalso
              exact (Finset.mem_sdiff.mp (hb'_sub hu)).2 huV
          · intro hu
            exact ⟨Or.inl hu, (Finset.mem_inter.mp (ha'_sub hu)).2⟩
        have hSdiff : F' \ V_S₁ = b' := by
          ext u
          simp only [F', Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hu | hu, huV⟩
            · exfalso
              exact huV (Finset.mem_inter.mp (ha'_sub hu)).2
            · exact hu
          · intro hu
            exact ⟨Or.inr hu, (Finset.mem_sdiff.mp (hb'_sub hu)).2⟩
        have hF'_J : F' ∈ J_sgn := (hIdeal F hF F' hF'_sub).mpr
          ⟨hInter.symm ▸ Finset.nonempty_iff_ne_empty.mpr ha'_ne,
           hSdiff.symm ▸ Finset.nonempty_iff_ne_empty.mpr hb'_ne⟩
        exact ⟨F', Finset.mem_filter.mpr ⟨hF'_J, hF'_sub⟩, Prod.ext hInter hSdiff⟩
      · intro F' _
        rw [← pow_add, Finset.card_inter_add_card_sdiff]
    rw [hBij, Finset.sum_product]
    dsimp only
    rw [← Finset.sum_mul_sum, hPowAlt α hα, hPowAlt β hβ]
    norm_num
  have hMobAux : ∀ k : ℕ, ∀ F ∈ J_sgn, F.card = k → χ_rel F = (-1 : ℤ) ^ F.card := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro F hF hk
      let J_F := J_sgn.filter (fun F' => F' ⊆ F)
      have hF_in : F ∈ J_F := Finset.mem_filter.mpr ⟨hF, Finset.Subset.rfl⟩
      have h1 := Finset.add_sum_erase J_F χ_rel hF_in
      rw [hCum F hF] at h1
      have h2 := Finset.add_sum_erase J_F (fun F' => (-1 : ℤ) ^ F'.card) hF_in
      rw [hAltIdeal F hF] at h2
      have hEqRest : ∑ F' ∈ J_F.erase F, χ_rel F' =
          ∑ F' ∈ J_F.erase F, (-1 : ℤ) ^ F'.card := by
        refine Finset.sum_congr rfl (fun F' hF' => ?_)
        rcases Finset.mem_erase.mp hF' with ⟨hne, hF'_JF⟩
        rcases Finset.mem_filter.mp hF'_JF with ⟨hF'_J, hF'_sub⟩
        have hlt : F'.card < k := by
          rw [← hk]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hF'_sub, hne⟩)
        exact ih F'.card hlt F' hF'_J rfl
      omega
  have hMob : ∀ F ∈ J_sgn, χ_rel F = (-1 : ℤ) ^ F.card :=
    fun F hF => hMobAux F.card F hF rfl
  
  have hChainAltAux : ∀ k : ℕ, ∀ S : Finset (Fin K₀.n), S.Nonempty → S.card = k →
      ∑ C ∈ chainsEndingAt S, (-1 : ℤ) ^ (C.card - 1) = (-1 : ℤ) ^ (S.card - 1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro S hS hk
      have hS_ne_empty : S ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hS
      have hSingMem : ({S} : Finset (Finset (Fin K₀.n))) ∈ chainsEndingAt S := by
        simp only [chainsEndingAt, Finset.mem_filter, Finset.mem_powerset,
          Finset.singleton_subset_iff, Finset.mem_erase, Finset.mem_singleton]
        refine ⟨⟨hS_ne_empty, Finset.Subset.rfl⟩, trivial, ?_⟩
        intro a ha b hb
        rw [ha, hb]
        exact Or.inl Finset.Subset.rfl
      let R_S := (chainsEndingAt S).erase {S}
      let P_prop := (S.powerset.erase ∅).erase S
      let secondMax : Finset (Finset (Fin K₀.n)) → Finset (Fin K₀.n) :=
        fun C => (C.erase S).sup id
      have hSplitSing := Finset.add_sum_erase (chainsEndingAt S)
        (fun C => (-1 : ℤ) ^ (C.card - 1)) hSingMem
      rw [Finset.card_singleton, Nat.sub_self, pow_zero] at hSplitSing
      have hR_struct : ∀ C ∈ R_S, secondMax C ∈ C.erase S ∧ secondMax C ∈ P_prop := by
        intro C hC
        rcases Finset.mem_erase.mp hC with ⟨hC_ne_sing, hC_ch⟩
        simp only [chainsEndingAt, Finset.mem_filter, Finset.mem_powerset] at hC_ch
        rcases hC_ch with ⟨hC_sub, hS_in_C, hC_comp⟩
        have hCE_ne : (C.erase S).Nonempty := by
          by_contra hEmpty
          rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
          apply hC_ne_sing
          ext X
          simp only [Finset.mem_singleton]
          constructor
          · intro hX
            by_contra hX_ne_S
            have hX_er : X ∈ C.erase S := Finset.mem_erase.mpr ⟨hX_ne_S, hX⟩
            rw [hEmpty] at hX_er
            exact Finset.notMem_empty X hX_er
          · rintro rfl
            exact hS_in_C
        obtain ⟨T_max, hT_er, hT_max⟩ := Finset.exists_max_image (C.erase S) Finset.card hCE_ne
        have hSupEq : secondMax C = T_max := by
          apply le_antisymm
          · refine Finset.sup_le (fun X hX => ?_)
            have hXC : X ∈ C := Finset.erase_subset S C hX
            have hTC : T_max ∈ C := Finset.erase_subset S C hT_er
            rcases hC_comp X hXC T_max hTC with hXT | hTX
            · exact hXT
            · exact le_of_eq (Finset.eq_of_subset_of_card_le hTX (hT_max X hX)).symm
          · exact Finset.le_sup (f := id) hT_er
        rw [hSupEq]
        refine ⟨hT_er, ?_⟩
        rcases Finset.mem_erase.mp hT_er with ⟨hT_ne_S, hTC⟩
        exact Finset.mem_erase.mpr ⟨hT_ne_S, hC_sub hTC⟩
      have hMapsSec : ∀ C ∈ R_S, secondMax C ∈ P_prop :=
        fun C hC => (hR_struct C hC).2
      have hFibSum : ∑ C ∈ R_S, (-1 : ℤ) ^ (C.card - 1) =
          ∑ T ∈ P_prop, (-1 : ℤ) ^ T.card := by
        rw [← Finset.sum_fiberwise_of_maps_to hMapsSec]
        refine Finset.sum_congr rfl (fun T hT => ?_)
        rcases Finset.mem_erase.mp hT with ⟨hT_ne_S, hT_pow⟩
        rcases Finset.mem_erase.mp hT_pow with ⟨hT_ne_empty, hT_sub_pow⟩
        rw [Finset.mem_powerset] at hT_sub_pow
        have hT_ne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT_ne_empty
        have hT_ssub : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hT_sub_pow, hT_ne_S⟩
        have hT_lt : T.card < k := by
          rw [← hk]
          exact Finset.card_lt_card hT_ssub
        have hBijT : ∑ C ∈ R_S.filter (fun C => secondMax C = T), (-1 : ℤ) ^ (C.card - 1) =
            ∑ C' ∈ chainsEndingAt T, -((-1 : ℤ) ^ (C'.card - 1)) := by
          refine Finset.sum_bij (fun C _ => C.erase S) ?_ ?_ ?_ ?_
          · intro C hCF
            rcases Finset.mem_filter.mp hCF with ⟨hC_R, hSecEq⟩
            have hT_in_CE : T ∈ C.erase S := hSecEq ▸ (hR_struct C hC_R).1
            rcases Finset.mem_erase.mp hC_R with ⟨_, hC_ch⟩
            simp only [chainsEndingAt, Finset.mem_filter, Finset.mem_powerset] at hC_ch ⊢
            rcases hC_ch with ⟨hC_sub, _, hC_comp⟩
            refine ⟨?_, hT_in_CE, ?_⟩
            · intro X hX
              have hXC : X ∈ C := Finset.erase_subset S C hX
              have hX_ne : X ≠ ∅ := (Finset.mem_erase.mp (hC_sub hXC)).1
              have hX_le : X ⊆ T := by
                rw [← hSecEq]
                exact Finset.le_sup (f := id) hX
              exact Finset.mem_erase.mpr ⟨hX_ne, Finset.mem_powerset.mpr hX_le⟩
            · intro a ha b hb
              exact hC_comp a (Finset.erase_subset S C ha) b (Finset.erase_subset S C hb)
          · intro C₁ hCF₁ C₂ hCF₂ hEq
            have hC₁_ch := (Finset.mem_erase.mp (Finset.mem_filter.mp hCF₁).1).2
            have hC₂_ch := (Finset.mem_erase.mp (Finset.mem_filter.mp hCF₂).1).2
            simp only [chainsEndingAt, Finset.mem_filter] at hC₁_ch hC₂_ch
            rw [← Finset.insert_erase hC₁_ch.2.1, ← Finset.insert_erase hC₂_ch.2.1, hEq]
          · intro C' hC'
            simp only [chainsEndingAt, Finset.mem_filter, Finset.mem_powerset] at hC'
            rcases hC' with ⟨hC'_sub, hT_in_C', hC'_comp⟩
            have hS_not_in_C' : S ∉ C' := by
              intro hS_mem
              have hS_sub_T : S ⊆ T :=
                Finset.mem_powerset.mp (Finset.mem_erase.mp (hC'_sub hS_mem)).2
              exact absurd (hS_sub_T.trans hT_sub_pow) (by
                intro _
                exact hT_ne_S (Finset.Subset.antisymm hT_sub_pow hS_sub_T))
            let C := insert S C'
            have hCE_eq : C.erase S = C' := Finset.erase_insert hS_not_in_C'
            have hC_ne_sing : C ≠ {S} := by
              intro hEqSing
              have hT_in_C : T ∈ C := Finset.mem_insert_of_mem hT_in_C'
              rw [hEqSing, Finset.mem_singleton] at hT_in_C
              exact hT_ne_S hT_in_C
            have hC_in_ch : C ∈ chainsEndingAt S := by
              simp only [chainsEndingAt, Finset.mem_filter, Finset.mem_powerset]
              refine ⟨?_, Finset.mem_insert_self S C', ?_⟩
              · intro X hX
                rcases Finset.mem_insert.mp hX with rfl | hXC'
                · exact Finset.mem_erase.mpr ⟨hS_ne_empty, Finset.mem_powerset.mpr Finset.Subset.rfl⟩
                · rcases Finset.mem_erase.mp (hC'_sub hXC') with ⟨hX_ne, hX_pow⟩
                  exact Finset.mem_erase.mpr ⟨hX_ne,
                    Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hX_pow).trans hT_sub_pow)⟩
              · intro a ha b hb
                rcases Finset.mem_insert.mp ha with rfl | haC'
                · rcases Finset.mem_insert.mp hb with rfl | hbC'
                  · exact Or.inl Finset.Subset.rfl
                  · exact Or.inr ((Finset.mem_powerset.mp (Finset.mem_erase.mp (hC'_sub hbC')).2).trans hT_sub_pow)
                · rcases Finset.mem_insert.mp hb with rfl | hbC'
                  · exact Or.inl ((Finset.mem_powerset.mp (Finset.mem_erase.mp (hC'_sub haC')).2).trans hT_sub_pow)
                  · exact hC'_comp a haC' b hbC'
            have hSecC : secondMax C = T := by
              dsimp only [secondMax]
              rw [hCE_eq]
              apply le_antisymm
              · exact Finset.sup_le (fun X hX =>
                  Finset.mem_powerset.mp (Finset.mem_erase.mp (hC'_sub hX)).2)
              · exact Finset.le_sup (f := id) hT_in_C'
            exact ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hC_ne_sing, hC_in_ch⟩, hSecC⟩,
              hCE_eq⟩
          · intro C hCF
            rcases Finset.mem_filter.mp hCF with ⟨hC_R, hSecEq⟩
            have hT_in_CE : T ∈ C.erase S := hSecEq ▸ (hR_struct C hC_R).1
            have hS_in_C : S ∈ C := by
              have hC_ch := (Finset.mem_erase.mp hC_R).2
              simp only [chainsEndingAt, Finset.mem_filter] at hC_ch
              exact hC_ch.2.1
            have hCardC : (C.erase S).card + 1 = C.card := Finset.card_erase_add_one hS_in_C
            have hCE_pos : 1 ≤ (C.erase S).card := Finset.card_pos.mpr ⟨T, hT_in_CE⟩
            have hExp : C.card - 1 = ((C.erase S).card - 1) + 1 := by omega
            rw [hExp, pow_add, pow_one]
            ring
        have hT_pos : 1 ≤ T.card := Finset.card_pos.mpr hT_ne
        have hT_exp : T.card = (T.card - 1) + 1 := by omega
        rw [hBijT, Finset.sum_neg_distrib, ih T.card hT_lt T hT_ne rfl]
        conv_rhs => rw [hT_exp, pow_add, pow_one]
        ring
      have hPowS := hPowAlt S hS
      have hS_in_pow : S ∈ S.powerset.erase ∅ :=
        Finset.mem_erase.mpr ⟨hS_ne_empty, Finset.mem_powerset.mpr Finset.Subset.rfl⟩
      have hSplitPow : (-1 : ℤ) ^ S.card + ∑ T ∈ P_prop, (-1 : ℤ) ^ T.card = -1 := by
        simpa only [P_prop, hPowS] using
          Finset.add_sum_erase (S.powerset.erase ∅) (fun T => (-1 : ℤ) ^ T.card) hS_in_pow
      have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr hS
      have hS_exp : S.card = (S.card - 1) + 1 := by omega
      have hPowCardS : (-1 : ℤ) ^ S.card = -((-1 : ℤ) ^ (S.card - 1)) := by
        conv_lhs => rw [hS_exp, pow_add, pow_one]
        ring
      rw [hPowCardS] at hSplitPow
      rw [← hSplitSing, hFibSum]
      omega
  have hChainAlt : ∀ S : Finset (Fin K₀.n), S.Nonempty →
      ∑ C ∈ chainsEndingAt S, (-1 : ℤ) ^ (C.card - 1) = (-1 : ℤ) ^ (S.card - 1) :=
    fun S hS => hChainAltAux S.card S hS rfl
  
  have hSdTets :
      (∀ t₁ ∈ K₁.tets, ∃ (t₀ : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n)
        (FL : Finset (Fin K₀.n) × Finset (Fin K₀.n) × Finset (Fin K₀.n) × Finset (Fin K₀.n))
        (h0 : FL.1 ∈ S_all) (h1 : FL.2.1 ∈ S_all)
        (h2 : FL.2.2.1 ∈ S_all) (h3 : FL.2.2.2 ∈ S_all),
        t₀ ∈ K₀.tets ∧ FL.2.2.2 = tetFinset t₀ ∧ IsCombFlag4 FL ∧
        tetFinset t₁ = {eV₁ ⟨FL.1, h0⟩, eV₁ ⟨FL.2.1, h1⟩, eV₁ ⟨FL.2.2.1, h2⟩, eV₁ ⟨FL.2.2.2, h3⟩}) ∧
      (∀ (t₀ : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n)
        (FL : Finset (Fin K₀.n) × Finset (Fin K₀.n) × Finset (Fin K₀.n) × Finset (Fin K₀.n)),
        t₀ ∈ K₀.tets → FL.2.2.2 = tetFinset t₀ → IsCombFlag4 FL →
        ∃ t₁ ∈ K₁.tets, ∃ (h0 : FL.1 ∈ S_all) (h1 : FL.2.1 ∈ S_all)
          (h2 : FL.2.2.1 ∈ S_all) (h3 : FL.2.2.2 ∈ S_all),
          tetFinset t₁ = {eV₁ ⟨FL.1, h0⟩, eV₁ ⟨FL.2.1, h1⟩, eV₁ ⟨FL.2.2.1, h2⟩, eV₁ ⟨FL.2.2.2, h3⟩}) := by
    have hTetSwap : ∀ (a b c d : Fin K₁.n),
        tetFinset (a, c, b, d) = ({a, b, c, d} : Finset (Fin K₁.n)) := by
      intro a b c d
      ext w
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]
      tauto
    constructor
    · intro t₁ ht₁
      dsimp only [K₁, combSd] at ht₁
      rcases List.mem_map.mp ht₁ with ⟨⟨FL, hFL⟩, _, ht₁_eq⟩
      rcases Finset.mem_biUnion.mp hFL with ⟨t₀, ht₀_fin, hFL_tet⟩
      have ht₀ : t₀ ∈ K₀.tets := List.mem_toFinset.mp ht₀_fin
      rcases (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hFL_tet with ⟨hFL_prod, hIsF⟩
      simp only [Finset.mem_product, Finset.mem_singleton] at hFL_prod
      have hF4 : FL.2.2.2 = tetFinset t₀ := hFL_prod.2.2.2
      have hSubS : ∀ s : Finset (Fin K₀.n), s.Nonempty → s ⊆ FL.2.2.2 → s ∈ S_all := by
        intro s hs hsub
        rw [hF4] at hsub
        exact Finset.mem_biUnion.mpr ⟨t₀, List.mem_toFinset.mpr ht₀,
          Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp hs, Finset.mem_powerset.mpr hsub⟩⟩
      have h0 : FL.1 ∈ S_all := hSubS FL.1 (Finset.card_pos.mp (by linarith [hIsF.1]))
        (hIsF.2.2.2.2.1.trans (hIsF.2.2.2.2.2.1.trans hIsF.2.2.2.2.2.2))
      have h1 : FL.2.1 ∈ S_all := hSubS FL.2.1 (Finset.card_pos.mp (by linarith [hIsF.2.1]))
        (hIsF.2.2.2.2.2.1.trans hIsF.2.2.2.2.2.2)
      have h2 : FL.2.2.1 ∈ S_all := hSubS FL.2.2.1 (Finset.card_pos.mp (by linarith [hIsF.2.2.1]))
        hIsF.2.2.2.2.2.2
      have h3 : FL.2.2.2 ∈ S_all := hSubS FL.2.2.2 (Finset.card_pos.mp (by linarith [hIsF.2.2.2.1]))
        Finset.Subset.rfl
      refine ⟨t₀, FL, h0, h1, h2, h3, ht₀, hF4, hIsF, ?_⟩
      rw [← ht₁_eq]
      split_ifs
      · rfl
      · exact hTetSwap _ _ _ _
    · intro t₀ FL ht₀ hF4 hIsF
      let flagsOfTet (s₄ : Finset (Fin K₀.n)) :
          Finset (Finset (Fin K₀.n) × Finset (Fin K₀.n) × Finset (Fin K₀.n) × Finset (Fin K₀.n)) :=
        @Finset.filter _ IsCombFlag4 (Classical.decPred _)
          (s₄.powerset ×ˢ (s₄.powerset ×ˢ (s₄.powerset ×ˢ {s₄})))
      let allFlags := K₀.tets.toFinset.biUnion (fun t => flagsOfTet (tetFinset t))
      have hFL : FL ∈ allFlags := by
        refine Finset.mem_biUnion.mpr ⟨t₀, List.mem_toFinset.mpr ht₀, ?_⟩
        refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨?_, hIsF⟩
        simp only [Finset.mem_product, Finset.mem_powerset, Finset.mem_singleton, ← hF4]
        exact ⟨hIsF.2.2.2.2.1.trans (hIsF.2.2.2.2.2.1.trans hIsF.2.2.2.2.2.2),
          hIsF.2.2.2.2.2.1.trans hIsF.2.2.2.2.2.2, hIsF.2.2.2.2.2.2, trivial⟩
      have hSubS : ∀ s : Finset (Fin K₀.n), s.Nonempty → s ⊆ FL.2.2.2 → s ∈ S_all := by
        intro s hs hsub
        rw [hF4] at hsub
        exact Finset.mem_biUnion.mpr ⟨t₀, List.mem_toFinset.mpr ht₀,
          Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp hs, Finset.mem_powerset.mpr hsub⟩⟩
      have h0 : FL.1 ∈ S_all := hSubS FL.1 (Finset.card_pos.mp (by linarith [hIsF.1]))
        (hIsF.2.2.2.2.1.trans (hIsF.2.2.2.2.2.1.trans hIsF.2.2.2.2.2.2))
      have h1 : FL.2.1 ∈ S_all := hSubS FL.2.1 (Finset.card_pos.mp (by linarith [hIsF.2.1]))
        (hIsF.2.2.2.2.2.1.trans hIsF.2.2.2.2.2.2)
      have h2 : FL.2.2.1 ∈ S_all := hSubS FL.2.2.1 (Finset.card_pos.mp (by linarith [hIsF.2.2.1]))
        hIsF.2.2.2.2.2.2
      have h3 : FL.2.2.2 ∈ S_all := hSubS FL.2.2.2 (Finset.card_pos.mp (by linarith [hIsF.2.2.2.1]))
        Finset.Subset.rfl
      dsimp only [K₁, combSd]
      refine ⟨_, List.mem_map.mpr ⟨⟨FL, hFL⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩,
        h0, h1, h2, h3, ?_⟩
      split_ifs
      · rfl
      · exact hTetSwap _ _ _ _
  have hSdSimpIff : ∀ G : Finset (Fin K₁.n),
      G ∈ combManSimps K₁ ↔
        G.Nonempty ∧
        (∀ u ∈ G, ∀ v ∈ G, simpOf u ⊆ simpOf v ∨ simpOf v ⊆ simpOf u) ∧
        (∃ t₀ ∈ K₀.tets, (tetFinset t₀).card = 4 ∧ ∀ u ∈ G, simpOf u ⊆ tetFinset t₀) := by
    intro G
    constructor
    · intro hG
      have hG_ne : G.Nonempty := hSimpNe hG
      dsimp only [combManSimps] at hG
      rcases Finset.mem_biUnion.mp hG with ⟨t₁, ht₁_fin, hG_sub⟩
      have ht₁ : t₁ ∈ K₁.tets := List.mem_toFinset.mp ht₁_fin
      have hG_tet : G ⊆ tetFinset t₁ := Finset.mem_powerset.mp (Finset.mem_erase.mp hG_sub).2
      obtain ⟨t₀, FL, h0, h1, h2, h3, ht₀, hF4, hIsF, hTetEq⟩ := hSdTets.1 t₁ ht₁
      rcases hIsF with ⟨hC1, hC2, hC3, hC4, hS12, hS23, hS34⟩
      have hMem4 : ∀ u ∈ G,
          simpOf u = FL.1 ∨ simpOf u = FL.2.1 ∨ simpOf u = FL.2.2.1 ∨ simpOf u = FL.2.2.2 := by
        intro u hu
        have hu_tet : u ∈ tetFinset t₁ := hG_tet hu
        rw [hTetEq] at hu_tet
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_tet
        rcases hu_tet with rfl | rfl | rfl | rfl
        · exact Or.inl (hSimpApply FL.1 h0)
        · exact Or.inr (Or.inl (hSimpApply FL.2.1 h1))
        · exact Or.inr (Or.inr (Or.inl (hSimpApply FL.2.2.1 h2)))
        · exact Or.inr (Or.inr (Or.inr (hSimpApply FL.2.2.2 h3)))
      refine ⟨hG_ne, ?_, ⟨t₀, ht₀, hF4 ▸ hC4, ?_⟩⟩
      · intro u hu v hv
        rcases hMem4 u hu with hu | hu | hu | hu <;>
        rcases hMem4 v hv with hv | hv | hv | hv <;>
        rw [hu, hv] <;>
        first
        | exact Or.inl Finset.Subset.rfl
        | exact Or.inl hS12 | exact Or.inr hS12
        | exact Or.inl hS23 | exact Or.inr hS23
        | exact Or.inl hS34 | exact Or.inr hS34
        | exact Or.inl (hS12.trans hS23) | exact Or.inr (hS12.trans hS23)
        | exact Or.inl (hS23.trans hS34) | exact Or.inr (hS23.trans hS34)
        | exact Or.inl (hS12.trans (hS23.trans hS34))
        | exact Or.inr (hS12.trans (hS23.trans hS34))
      · intro u hu
        rw [← hF4]
        rcases hMem4 u hu with hu0 | hu1 | hu2 | hu3
        · rw [hu0]; exact hS12.trans (hS23.trans hS34)
        · rw [hu1]; exact hS23.trans hS34
        · rw [hu2]; exact hS34
        · rw [hu3]
    · rintro ⟨hG_ne, hChain, ⟨t₀, ht₀, hCard4, hSub4⟩⟩
      have hInterSub : ∀ (m b : Finset (Fin K₀.n)) (k : ℕ),
          m ⊆ b → m.card ≤ k → k ≤ b.card →
          ∃ s : Finset (Fin K₀.n), m ⊆ s ∧ s ⊆ b ∧ s.card = k := by
        intro m b k hmb hmk hkb
        have hsd := Finset.card_sdiff_add_card_eq_card hmb
        obtain ⟨d, hd_sub, hd_card⟩ := Finset.exists_subset_card_eq (s := b \ m) (n := k - m.card)
          (by omega)
        have hdisj : Disjoint m d :=
          Finset.disjoint_of_subset_right hd_sub Finset.disjoint_sdiff
        refine ⟨m ∪ d, Finset.subset_union_left,
          Finset.union_subset hmb (hd_sub.trans Finset.sdiff_subset), ?_⟩
        rw [Finset.card_union_of_disjoint hdisj, hd_card]
        omega
      let D := G.image simpOf
      have hD_chain : ∀ a ∈ D, ∀ b ∈ D, a ⊆ b ∨ b ⊆ a := by
        intro a ha b hb
        rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨v, hv, rfl⟩
        exact hChain u hu v hv
      have hSupBound : ∀ (r : ℕ) (b : Finset (Fin K₀.n)),
          (∀ a ∈ D, a.card ≤ r → a ⊆ b) →
          let D_r := D.filter (fun a => a.card ≤ r)
          (D_r.sup id) ⊆ b ∧ (D_r.sup id).card ≤ r ∧ ∀ a ∈ D, a.card ≤ r → a ⊆ D_r.sup id := by
        intro r b hb
        let D_r := D.filter (fun a => a.card ≤ r)
        refine ⟨Finset.sup_le (fun a ha => hb a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2),
          ?_, fun a ha har => Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨ha, har⟩)⟩
        by_cases hDr : D_r.Nonempty
        · obtain ⟨a_max, ha_max, hMax⟩ := Finset.exists_max_image D_r Finset.card hDr
          have hSubMax : D_r.sup id ⊆ a_max := by
            refine Finset.sup_le (fun a ha => ?_)
            rcases hD_chain a (Finset.mem_filter.mp ha).1 a_max (Finset.mem_filter.mp ha_max).1
              with h1 | h2
            · exact h1
            · exact le_of_eq (Finset.eq_of_subset_of_card_le h2 (hMax a ha)).symm
          exact (Finset.card_le_card hSubMax).trans (Finset.mem_filter.mp ha_max).2
        · rw [Finset.not_nonempty_iff_eq_empty] at hDr
          change (D_r.sup id).card ≤ r
          rw [hDr]
          simp only [Finset.sup_empty, Finset.bot_eq_empty, Finset.card_empty, Nat.zero_le]
      let s₄ := tetFinset t₀
      have hs4_card : s₄.card = 4 := hCard4
      have hB3 := hSupBound 3 s₄ (fun a ha _ => by
        rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
        exact hSub4 u hu)
      obtain ⟨s₃, hm3_s3, hs3_s4, hCard3⟩ :=
        hInterSub _ s₄ 3 hB3.1 hB3.2.1 (by omega)
      have hIn3 : ∀ a ∈ D, a.card ≤ 3 → a ⊆ s₃ :=
        fun a ha har => (hB3.2.2 a ha har).trans hm3_s3
      have hB2 := hSupBound 2 s₃ (fun a ha har => hIn3 a ha (by omega))
      obtain ⟨s₂, hm2_s2, hs2_s3, hCard2⟩ :=
        hInterSub _ s₃ 2 hB2.1 hB2.2.1 (by omega)
      have hIn2 : ∀ a ∈ D, a.card ≤ 2 → a ⊆ s₂ :=
        fun a ha har => (hB2.2.2 a ha har).trans hm2_s2
      have hB1 := hSupBound 1 s₂ (fun a ha har => hIn2 a ha (by omega))
      obtain ⟨s₁, hm1_s1, hs1_s2, hCard1⟩ :=
        hInterSub _ s₂ 1 hB1.1 hB1.2.1 (by omega)
      have hIn1 : ∀ a ∈ D, a.card ≤ 1 → a ⊆ s₁ :=
        fun a ha har => (hB1.2.2 a ha har).trans hm1_s1
      let FL := (s₁, s₂, s₃, s₄)
      have hIsF : IsCombFlag4 FL :=
        ⟨hCard1, hCard2, hCard3, hCard4, hs1_s2, hs2_s3, hs3_s4⟩
      obtain ⟨t₁, ht₁, h0, h1, h2, h3, hTetEq⟩ := hSdTets.2 t₀ FL ht₀ rfl hIsF
      dsimp only [combManSimps]
      refine Finset.mem_biUnion.mpr ⟨t₁, List.mem_toFinset.mpr ht₁,
        Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp hG_ne, Finset.mem_powerset.mpr ?_⟩⟩
      intro u hu
      rw [hTetEq]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have ha_D : simpOf u ∈ D := Finset.mem_image_of_mem simpOf hu
      have ha_pos : 1 ≤ (simpOf u).card := Finset.card_pos.mpr (hSimpNe (hSimpMem u))
      have ha_le4 : (simpOf u).card ≤ 4 := by
        rw [← hCard4]
        exact Finset.card_le_card (hSub4 u hu)
      have hCases : (simpOf u).card = 1 ∨ (simpOf u).card = 2 ∨
          (simpOf u).card = 3 ∨ (simpOf u).card = 4 := by omega
      rcases hCases with hc1 | hc2 | hc3 | hc4
      · left
        apply hSimpInj
        rw [hSimpApply s₁ h0]
        exact Finset.eq_of_subset_of_card_le (hIn1 _ ha_D (by omega)) (by omega)
      · right; left
        apply hSimpInj
        rw [hSimpApply s₂ h1]
        exact Finset.eq_of_subset_of_card_le (hIn2 _ ha_D (by omega)) (by omega)
      · right; right; left
        apply hSimpInj
        rw [hSimpApply s₃ h2]
        exact Finset.eq_of_subset_of_card_le (hIn3 _ ha_D (by omega)) (by omega)
      · right; right; right
        apply hSimpInj
        rw [hSimpApply s₄ h3]
        exact Finset.eq_of_subset_of_card_le (hSub4 u hu) (by omega)
  let maxSimp : Finset (Fin K₁.n) → Finset (Fin K₀.n) :=
    fun F => (F ∩ V_S₁).sup simpOf
  have hMaxExists : ∀ F ∈ J_sgn, ∃ u_max ∈ F ∩ V_S₁,
      maxSimp F = simpOf u_max ∧ ∀ u ∈ F ∩ V_S₁, simpOf u ⊆ simpOf u_max := by
    intro F hF
    have hFJ := (hMemJoin F).mp hF
    have hChainF := (hSdSimpIff F).mp hFJ.1
    obtain ⟨u_max, hu_max, hMaxCard⟩ :=
      Finset.exists_max_image (F ∩ V_S₁) (fun u => (simpOf u).card) hFJ.2.1
    have hAllSub : ∀ u ∈ F ∩ V_S₁, simpOf u ⊆ simpOf u_max := by
      intro u hu
      rcases hChainF.2.1 u (Finset.inter_subset_left hu)
        u_max (Finset.inter_subset_left hu_max) with h1 | h2
      · exact h1
      · exact le_of_eq (Finset.eq_of_subset_of_card_le h2 (hMaxCard u hu)).symm
    refine ⟨u_max, hu_max, ?_, hAllSub⟩
    exact le_antisymm (Finset.sup_le hAllSub) (Finset.le_sup (f := simpOf) hu_max)
  have hMapsMax : ∀ F ∈ J_sgn, maxSimp F ∈ S₀_simps := by
    intro F hF
    obtain ⟨u_max, hu_max, hEq, _⟩ := hMaxExists F hF
    rw [hEq]
    exact Finset.mem_filter.mpr ⟨hSimpMem u_max, (hMemVS₁ u_max).mp (Finset.mem_inter.mp hu_max).2⟩
  have hFlagFact : ∑ F ∈ J_sgn, (-1 : ℤ) ^ F.card =
      ∑ σ ∈ S₀_simps,
        (∑ C ∈ chainsEndingAt σ, (-1 : ℤ) ^ (C.card - 1)) *
          sd2PosetChi K₀ V_S₀ sideOfSimp sgn σ := by
    rw [← Finset.sum_fiberwise_of_maps_to hMapsMax]
    refine Finset.sum_congr rfl (fun σ hσ => ?_)
    rcases Finset.mem_filter.mp hσ with ⟨hσ_Sall, hσ_sub⟩
    let fib := J_sgn.filter (fun F => maxSimp F = σ)
    let P_σ := (chainsEndingAt σ) ×ˢ (sd2PosetSimps K₀ V_S₀ sideOfSimp sgn σ)
    have hBijFib : ∑ F ∈ fib, (-1 : ℤ) ^ F.card =
        ∑ p ∈ P_σ, (-1 : ℤ) ^ (p.1.card - 1) * (-1 : ℤ) ^ (p.2.card - 1) := by
      refine Finset.sum_bij (fun F _ => ((F ∩ V_S₁).image simpOf, F \ V_S₁)) ?_ ?_ ?_ ?_
      · intro F hF_fib
        rcases Finset.mem_filter.mp hF_fib with ⟨hF_J, hMaxEq⟩
        have hFJ := (hMemJoin F).mp hF_J
        have hChainF := ((hSdSimpIff F).mp hFJ.1).2.1
        obtain ⟨u_max, hu_max, hMaxU, hAllSub⟩ := hMaxExists F hF_J
        have hu_σ : simpOf u_max = σ := hMaxU.symm.trans hMaxEq
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · simp only [chainsEndingAt, Finset.mem_filter, Finset.mem_powerset]
          refine ⟨?_, ?_, ?_⟩
          · intro X hX
            rcases Finset.mem_image.mp hX with ⟨u, hu, rfl⟩
            exact Finset.mem_erase.mpr
              ⟨Finset.nonempty_iff_ne_empty.mp (hSimpNe (hSimpMem u)),
               Finset.mem_powerset.mpr (hu_σ ▸ hAllSub u hu)⟩
          · rw [← hu_σ]
            exact Finset.mem_image_of_mem simpOf hu_max
          · intro a ha b hb
            rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
            rcases Finset.mem_image.mp hb with ⟨v, hv, rfl⟩
            exact hChainF u (Finset.inter_subset_left hu) v (Finset.inter_subset_left hv)
        · rw [hMemPosetSimps]
          refine ⟨hSimpDown hFJ.1 hFJ.2.2.1 Finset.sdiff_subset, fun v hv => ?_⟩
          rw [hMemPosetVerts]
          have hv_F : v ∈ F := Finset.sdiff_subset hv
          have hv_not : ¬ (simpOf v ⊆ V_S₀) := by
            rw [← hMemVS₁]
            exact (Finset.mem_sdiff.mp hv).2
          have hv_side : sideOfSimp (simpOf v) = sgn := hFJ.2.2.2 v hv
          rcases hChainF u_max (Finset.inter_subset_left hu_max) v hv_F with h1 | h2
          · rw [hu_σ] at h1
            have hne : σ ≠ simpOf v := by
              intro hEq
              exact hv_not (hEq ▸ hσ_sub)
            exact ⟨Finset.ssubset_iff_subset_ne.mpr ⟨h1, hne⟩, hv_not, hv_side⟩
          · exfalso
            rw [hu_σ] at h2
            exact hv_not (h2.trans hσ_sub)
      · intro F₁ _ F₂ _ hEq
        rcases Prod.mk.inj hEq with ⟨hImgEq, hSdiffEq⟩
        have hInterEq : F₁ ∩ V_S₁ = F₂ ∩ V_S₁ := Finset.image_injective hSimpInj hImgEq
        ext u
        by_cases hu : u ∈ V_S₁
        · have hiff : (u ∈ F₁ ∩ V_S₁) ↔ (u ∈ F₂ ∩ V_S₁) := by rw [hInterEq]
          simpa only [Finset.mem_inter, hu, and_true] using hiff
        · have hiff : (u ∈ F₁ \ V_S₁) ↔ (u ∈ F₂ \ V_S₁) := by rw [hSdiffEq]
          simpa only [Finset.mem_sdiff, hu, not_false_eq_true, and_true] using hiff
      · rintro ⟨C, β⟩ hp
        rcases Finset.mem_product.mp hp with ⟨hC, hβ⟩
        simp only [chainsEndingAt, Finset.mem_filter, Finset.mem_powerset] at hC
        rcases hC with ⟨hC_sub, hσ_in_C, hC_comp⟩
        rw [hMemPosetSimps] at hβ
        rcases hβ with ⟨hβ_simp, hβ_verts⟩
        rcases (hSdSimpIff β).mp hβ_simp with ⟨⟨v₀, hv₀⟩, hβ_chain, ⟨t₀, ht₀, hCard4, hβ_tet⟩⟩
        let α : Finset (Fin K₁.n) := Finset.univ.filter (fun u => simpOf u ∈ C)
        let F : Finset (Fin K₁.n) := α ∪ β
        have hC_in_Sall : ∀ X ∈ C, X ∈ S_all ∧ X ⊆ σ := by
          intro X hX
          rcases Finset.mem_erase.mp (hC_sub hX) with ⟨hX_ne, hX_pow⟩
          have hX_sub : X ⊆ σ := Finset.mem_powerset.mp hX_pow
          exact ⟨hSimpDown hσ_Sall (Finset.nonempty_iff_ne_empty.mpr hX_ne) hX_sub, hX_sub⟩
        have hα_img : α.image simpOf = C := by
          ext X
          simp only [α, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨u, huC, rfl⟩
            exact huC
          · intro hX
            have hX_Sall : X ∈ S_all := (hC_in_Sall X hX).1
            exact ⟨eV₁ ⟨X, hX_Sall⟩, by rw [hSimpApply X hX_Sall]; exact hX, hSimpApply X hX_Sall⟩
        have hα_sub_V : α ⊆ V_S₁ := by
          intro u hu
          rw [hMemVS₁]
          have huC : simpOf u ∈ C := (Finset.mem_filter.mp hu).2
          exact (hC_in_Sall (simpOf u) huC).2.trans hσ_sub
        have hβ_disj_V : ∀ v ∈ β, v ∉ V_S₁ := by
          intro v hv hvV
          have hv_pv := (hMemPosetVerts σ v).mp (hβ_verts hv)
          exact hv_pv.2.1 ((hMemVS₁ v).mp hvV)
        have hF_inter : F ∩ V_S₁ = α := by
          ext u
          simp only [F, Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hu | hu, huV⟩
            · exact hu
            · exfalso; exact hβ_disj_V u hu huV
          · intro hu
            exact ⟨Or.inl hu, hα_sub_V hu⟩
        have hF_sdiff : F \ V_S₁ = β := by
          ext u
          simp only [F, Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hu | hu, huV⟩
            · exfalso; exact huV (hα_sub_V hu)
            · exact hu
          · intro hu
            exact ⟨Or.inr hu, hβ_disj_V u hu⟩
        have hα_ne : α.Nonempty := by
          refine ⟨eV₁ ⟨σ, hσ_Sall⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          rw [hSimpApply σ hσ_Sall]
          exact hσ_in_C
        have hF_simp : F ∈ combManSimps K₁ := by
          rw [hSdSimpIff]
          refine ⟨⟨v₀, Finset.mem_union_right _ hv₀⟩, ?_, ⟨t₀, ht₀, hCard4, ?_⟩⟩
          · intro w₁ hw₁ w₂ hw₂
            rcases Finset.mem_union.mp hw₁ with h1α | h1β <;>
            rcases Finset.mem_union.mp hw₂ with h2α | h2β
            · exact hC_comp _ (Finset.mem_filter.mp h1α).2 _ (Finset.mem_filter.mp h2α).2
            · left
              have h1_sub : simpOf w₁ ⊆ σ := (hC_in_Sall _ (Finset.mem_filter.mp h1α).2).2
              have h2_sup : σ ⊆ simpOf w₂ :=
                ((hMemPosetVerts σ w₂).mp (hβ_verts h2β)).1.1
              exact h1_sub.trans h2_sup
            · right
              have h2_sub : simpOf w₂ ⊆ σ := (hC_in_Sall _ (Finset.mem_filter.mp h2α).2).2
              have h1_sup : σ ⊆ simpOf w₁ :=
                ((hMemPosetVerts σ w₁).mp (hβ_verts h1β)).1.1
              exact h2_sub.trans h1_sup
            · exact hβ_chain w₁ h1β w₂ h2β
          · intro w hw
            rcases Finset.mem_union.mp hw with hwα | hwβ
            · have hw_sub : simpOf w ⊆ σ := (hC_in_Sall _ (Finset.mem_filter.mp hwα).2).2
              have hv₀_sup : σ ⊆ simpOf v₀ :=
                ((hMemPosetVerts σ v₀).mp (hβ_verts hv₀)).1.1
              exact (hw_sub.trans hv₀_sup).trans (hβ_tet v₀ hv₀)
            · exact hβ_tet w hwβ
        have hF_J : F ∈ J_sgn := by
          rw [hMemJoin]
          refine ⟨hF_simp, hF_inter.symm ▸ hα_ne, hF_sdiff.symm ▸ ⟨v₀, hv₀⟩, ?_⟩
          rw [hF_sdiff]
          intro v hv
          exact ((hMemPosetVerts σ v).mp (hβ_verts hv)).2.2
        have hMaxF : maxSimp F = σ := by
          dsimp only [maxSimp]
          rw [hF_inter]
          apply le_antisymm
          · exact Finset.sup_le (fun u hu => (hC_in_Sall _ (Finset.mem_filter.mp hu).2).2)
          · have hu_σ : eV₁ ⟨σ, hσ_Sall⟩ ∈ α := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rw [hSimpApply σ hσ_Sall]
              exact hσ_in_C
            calc σ = simpOf (eV₁ ⟨σ, hσ_Sall⟩) := (hSimpApply σ hσ_Sall).symm
              _ ≤ α.sup simpOf := Finset.le_sup (f := simpOf) hu_σ
        exact ⟨F, Finset.mem_filter.mpr ⟨hF_J, hMaxF⟩,
          Prod.ext (by rw [hF_inter, hα_img]) hF_sdiff⟩
      · intro F hF_fib
        have hFJ := (hMemJoin F).mp (Finset.mem_filter.mp hF_fib).1
        have hCardImg : ((F ∩ V_S₁).image simpOf).card = (F ∩ V_S₁).card :=
          Finset.card_image_of_injective _ hSimpInj
        have hCardSum : (F ∩ V_S₁).card + (F \ V_S₁).card = F.card :=
          Finset.card_inter_add_card_sdiff F V_S₁
        have hPos1 : 1 ≤ (F ∩ V_S₁).card := Finset.card_pos.mpr hFJ.2.1
        have hPos2 : 1 ≤ (F \ V_S₁).card := Finset.card_pos.mpr hFJ.2.2.1
        rw [hCardImg]
        have hExp : F.card = ((F ∩ V_S₁).card - 1) + ((F \ V_S₁).card - 1) + 2 := by omega
        rw [hExp, pow_add, pow_add]
        norm_num
    rw [hBijFib, Finset.sum_product]
    dsimp only
    rw [← Finset.sum_mul_sum]
    rfl
  
  calc ∑ F ∈ J_sgn, χ_rel F
      = ∑ F ∈ J_sgn, (-1 : ℤ) ^ F.card := Finset.sum_congr rfl hMob
    _ = ∑ σ ∈ S₀_simps,
          (∑ C ∈ chainsEndingAt σ, (-1 : ℤ) ^ (C.card - 1)) *
            sd2PosetChi K₀ V_S₀ sideOfSimp sgn σ := hFlagFact
    _ = ∑ σ ∈ S₀_simps, (-1 : ℤ) ^ (σ.card - 1) := by
        refine Finset.sum_congr rfl (fun σ hσ => ?_)
        rcases Finset.mem_filter.mp hσ with ⟨hσ_mem, hσ_sub⟩
        rw [hChainAlt σ (hSimpNe hσ_mem), hPoset σ hσ_mem hσ_sub, mul_one]


theorem sd2_slice_star_bundle_euler_conservation : ∀ (hWind : WindingEngineSpec)
      (hMeisters : ∀ (Q : List (ℝ × ℝ)), IsSimplePoly2D Q →
        ∃ (ε : ℤ) (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
          PolyTriangulationData Q ε tris ∧
          (ε = 1 →
            ∃ (uTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (Φ : ℝ × ℝ → ℝ × ℝ),
              ParabolaHomeoData Q tris uTris Φ))
      (h_tilde Φ_step : R3 → R3) (Y_m : Set R3)
      (p : ℝ × ℝ) (r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ : ℝ) (K : List AnnTri3)
      (c_shell c_slit η₀ R_box ε_top ε_bot : ℝ)
      (Ψ_K Φ_bic f₂_fn : R3 → ℝ) (π₀ ρ_out : R3 → R3)
      (cells_core cells_MK : List PolyCell3)
      (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
      (S₀ : List (Fin K₀.n × Fin K₀.n × Fin K₀.n))
      (sideOfSimp : Finset (Fin K₀.n) → ℝ)
      (cellsOfTet₁ : (Fin (combSd K₀).n × Fin (combSd K₀).n ×
                      Fin (combSd K₀).n × Fin (combSd K₀).n) → List PolyCell3)
      (planes_1 planes_2 : List (R3 × ℝ)) (G₁ : R3 → ℝ)
      (sgn : ℝ) (S_raw : List AnnTri3),
      (∀ i : Fin 3, IsGlobalPA (fun z => Φ_step z i)) →
      0 < δ_r → 4 * δ_r ≤ r₀ → 0 < μ_r → 2 * μ_r ≤ δ_r →
      0 < ℓ_a → ℓ_a < ℓ_b → ℓ_b < ℓ₁' → ℓ₁' < ℓ₂ →
      (sgn = 1 ∨ sgn = -1) →
      IsSd2CoreSlitBundle h_tilde Φ_step Y_m p r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ K
        c_shell c_slit η₀ R_box ε_top ε_bot Ψ_K Φ_bic f₂_fn π₀ ρ_out
        cells_core cells_MK K₀ V_S₀ S₀ sideOfSimp cellsOfTet₁ planes_1 planes_2 G₁ →
      IsSd2SignedSliceStarBundle K₀ V_S₀ sideOfSimp cellsOfTet₁ Ψ_K c_slit sgn S_raw →
      (∀ σ ∈ combManSimps K₀, σ ⊆ V_S₀ → sd2PosetChi K₀ V_S₀ sideOfSimp sgn σ = 1) →
      annNegTwoChi S_raw = annNegTwoChi K :=
by
  intro hWind hMeisters h_tilde Φ_step Y_m p r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ K
    c_shell c_slit η₀ R_box ε_top ε_bot Ψ_K Φ_bic f₂_fn π₀ ρ_out
    cells_core cells_MK K₀ V_S₀ S₀ sideOfSimp cellsOfTet₁ planes_1 planes_2 G₁
    sgn S_raw hGPA_Φ hδ_pos hr₀_ge hμ_pos hμ_le hℓa_pos hℓab hℓb1 hℓ12
    hsgn hCore hStar hPoset
  classical
  let ρ_step : R3 → ℝ := fun z => max (|Φ_step z 1 - p.1|) (|Φ_step z 2 - p.2|)
  let W_core : Set R3 := {z : R3 | z ∈ Y_m ∧ |Φ_step z 0| ≤ ℓ₂ ∧ |ρ_step z - r₀| ≤ c_shell}
  let F_core : Set R3 := {z : R3 | z ∈ annSurfCarrier K ∧ |Φ_step z 0| ≤ ℓ₂}
  let S_base : List AnnTri3 := S₀.map (fun τ => (K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2))
  have hCore' := hCore
  dsimp only [IsSd2CoreSlitBundle] at hCore'
  rcases hCore' with
    ⟨_, _, _, _, _, _, _, _,
     hMan_K₀, hInj_K₀, _, _, _, _, _, _, _, _, _, _,
     hFull_VS₀, hOri_Sbase, hCar_Sbase, hChi_Sbase_K, _, hTet_S₀_sgn, _⟩
  have hTet_S₀ : ∀ τ ∈ S₀, ∃ t₀ ∈ K₀.tets, dTriFinset τ ⊆ tetFinset t₀ := by
    intro τ hτ
    obtain ⟨t₀, ⟨ht₀_mem, hsub, _⟩, _⟩ := hTet_S₀_sgn τ hτ 1 (Or.inl rfl)
    exact ⟨t₀, ht₀_mem, hsub⟩
  have hOri_Sraw : IsOrientedTriSurf2 S_raw := hStar.1
  obtain ⟨hDoubleEdge, hBaseSimp⟩ := oriented_tri_surf_double_edge_euler_eq
  obtain ⟨hCardLe3, hSimpSum_eq_Base⟩ :=
    hBaseSimp W_core F_core K₀ V_S₀ S₀ hMan_K₀ hInj_K₀ hFull_VS₀ hTet_S₀ hOri_Sbase hCar_Sbase
  obtain ⟨minSimpV, minSimpE, minSimpT, hMinV, hMinE, hMinT, hSliceOne⟩ :=
    sd2_join_simplex_slice_euler_one
      (planar_polygon_triangulation_euler_one hWind hMeisters)
      h_tilde Φ_step Y_m p r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ K
      c_shell c_slit η₀ R_box ε_top ε_bot Ψ_K Φ_bic f₂_fn π₀ ρ_out
      cells_core cells_MK K₀ V_S₀ S₀ sideOfSimp cellsOfTet₁ planes_1 planes_2 G₁
      sgn S_raw hGPA_Φ hδ_pos hr₀_ge hμ_pos hμ_le hℓa_pos hℓab hℓb1 hℓ12
      hsgn hCore hStar
  let K₁ := combSd K₀
  let J_sgn := sd2JoinSimps K₀ V_S₀ sideOfSimp sgn
  let χ_rel : Finset (Fin K₁.n) → ℤ := fun F =>
    (((sd2AnnVertFinset S_raw).filter (fun v => minSimpV v = F)).card : ℤ) -
    (((annUndirEdges S_raw).filter (fun e => minSimpE e = F)).card : ℤ) +
    (((sd2AnnTriFinset S_raw).filter (fun t => minSimpT t = F)).card : ℤ)
  have hFiberGlobal : ∀ {α : Type} (X : Finset α) (f : α → Finset (Fin K₁.n)),
      (∀ x ∈ X, f x ∈ J_sgn) →
      (X.card : ℤ) = ∑ F ∈ J_sgn, ((X.filter (fun x => f x = F)).card : ℤ) := by
    intro α X f hf
    have hNat : X.card = ∑ F ∈ J_sgn, (X.filter (fun x => f x = F)).card :=
      Finset.card_eq_sum_card_fiberwise (fun x hx => hf x hx)
    exact_mod_cast hNat
  have hFiberSub : ∀ {α : Type} (X : Finset α) (f : α → Finset (Fin K₁.n)),
      (∀ x ∈ X, f x ∈ J_sgn) →
      ∀ F ∈ J_sgn,
        ((X.filter (fun x => f x ⊆ F)).card : ℤ) =
          ∑ F' ∈ J_sgn.filter (fun F' => F' ⊆ F),
            ((X.filter (fun x => f x = F')).card : ℤ) := by
    intro α X f hf F _
    let subF := J_sgn.filter (fun F' => F' ⊆ F)
    have hMaps : Set.MapsTo f ↑(X.filter (fun x => f x ⊆ F)) ↑subF := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxX, hsub⟩
      exact Finset.mem_filter.mpr ⟨hf x hxX, hsub⟩
    have hNat : (X.filter (fun x => f x ⊆ F)).card =
        ∑ F' ∈ subF, ((X.filter (fun x => f x ⊆ F)).filter (fun x => f x = F')).card :=
      Finset.card_eq_sum_card_fiberwise hMaps
    have hCongr :
        ∑ F' ∈ subF, ((X.filter (fun x => f x ⊆ F)).filter (fun x => f x = F')).card =
        ∑ F' ∈ subF, (X.filter (fun x => f x = F')).card := by
      refine Finset.sum_congr rfl (fun F' hF' => ?_)
      have hsub' : F' ⊆ F := (Finset.mem_filter.mp hF').2
      congr 1
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hxX, _⟩, heq⟩
        exact ⟨hxX, heq⟩
      · rintro ⟨hxX, heq⟩
        exact ⟨⟨hxX, heq ▸ hsub'⟩, heq⟩
    rw [hCongr] at hNat
    exact_mod_cast hNat
  have hV_glob := hFiberGlobal (sd2AnnVertFinset S_raw) minSimpV (fun v hv => (hMinV v hv).1)
  have hE_glob := hFiberGlobal (annUndirEdges S_raw) minSimpE (fun e he => (hMinE e he).1)
  have hT_glob := hFiberGlobal (sd2AnnTriFinset S_raw) minSimpT (fun t ht => (hMinT t ht).1)
  have hSum_χrel_eq_Sraw :
      ∑ F ∈ J_sgn, χ_rel F =
        (((sd2AnnVertFinset S_raw).card : ℤ) -
          ((annUndirEdges S_raw).card : ℤ) +
          ((sd2AnnTriFinset S_raw).card : ℤ)) := by
    dsimp only [χ_rel]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← hV_glob, ← hE_glob, ← hT_glob]
  have hCum_χrel : ∀ F ∈ J_sgn,
      ∑ F' ∈ J_sgn.filter (fun F' => F' ⊆ F), χ_rel F' = 1 := by
    intro F hF
    have hVf := hFiberSub (sd2AnnVertFinset S_raw) minSimpV (fun v hv => (hMinV v hv).1) F hF
    have hEf := hFiberSub (annUndirEdges S_raw) minSimpE (fun e he => (hMinE e he).1) F hF
    have hTf := hFiberSub (sd2AnnTriFinset S_raw) minSimpT (fun t ht => (hMinT t ht).1) F hF
    dsimp only [χ_rel]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← hVf, ← hEf, ← hTf]
    exact hSliceOne F hF
  have hMobius :=
    sd2_join_poset_mobius_factorization K₀ V_S₀ sideOfSimp sgn χ_rel hCardLe3 hPoset hCum_χrel
  have hChi_Sraw_eq_Sbase :
      (((sd2AnnVertFinset S_raw).card : ℤ) -
        ((annUndirEdges S_raw).card : ℤ) +
        ((sd2AnnTriFinset S_raw).card : ℤ)) =
      (((sd2AnnVertFinset S_base).card : ℤ) -
        ((annUndirEdges S_base).card : ℤ) +
        ((sd2AnnTriFinset S_base).card : ℤ)) := by
    calc (((sd2AnnVertFinset S_raw).card : ℤ) -
            ((annUndirEdges S_raw).card : ℤ) +
            ((sd2AnnTriFinset S_raw).card : ℤ))
        = ∑ F ∈ J_sgn, χ_rel F := hSum_χrel_eq_Sraw.symm
      _ = ∑ σ ∈ (combManSimps K₀).filter (fun σ => σ ⊆ V_S₀), (-1 : ℤ) ^ (σ.card - 1) := hMobius
      _ = (((sd2AnnVertFinset S_base).card : ℤ) -
            ((annUndirEdges S_base).card : ℤ) +
            ((sd2AnnTriFinset S_base).card : ℤ)) := hSimpSum_eq_Base
  calc annNegTwoChi S_raw
      = -2 * (((sd2AnnVertFinset S_raw).card : ℤ) -
          ((annUndirEdges S_raw).card : ℤ) + ((sd2AnnTriFinset S_raw).card : ℤ)) :=
        hDoubleEdge S_raw hOri_Sraw
    _ = -2 * (((sd2AnnVertFinset S_base).card : ℤ) -
          ((annUndirEdges S_base).card : ℤ) + ((sd2AnnTriFinset S_base).card : ℤ)) := by
        rw [hChi_Sraw_eq_Sbase]
    _ = annNegTwoChi S_base := (hDoubleEdge S_base hOri_Sbase).symm
    _ = annNegTwoChi K := hChi_Sbase_K


theorem sd2_level_sheet_barycentric_homeo : ∀ (h_tilde Φ_step : R3 → R3) (Y_m : Set R3)
      (p : ℝ × ℝ) (r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ : ℝ) (K : List AnnTri3)
      (c_shell c_slit η₀ R_box ε_top ε_bot : ℝ)
      (Ψ_K Φ_bic f₂_fn : R3 → ℝ) (π₀ ρ_out : R3 → R3)
      (cells_core cells_MK : List PolyCell3)
      (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
      (S₀ : List (Fin K₀.n × Fin K₀.n × Fin K₀.n))
      (sideOfSimp : Finset (Fin K₀.n) → ℝ)
      (cellsOfTet₁ : (Fin (combSd K₀).n × Fin (combSd K₀).n ×
                      Fin (combSd K₀).n × Fin (combSd K₀).n) → List PolyCell3)
      (planes_1 planes_2 : List (R3 × ℝ)) (G₁ : R3 → ℝ)
      (sgn : ℝ),
      0 < δ_r → 4 * δ_r ≤ r₀ → 0 < μ_r → 2 * μ_r ≤ δ_r →
      0 < ℓ_a → ℓ_a < ℓ_b → ℓ_b < ℓ₁' → ℓ₁' < ℓ₂ →
      (sgn = 1 ∨ sgn = -1) →
      IsSd2CoreSlitBundle h_tilde Φ_step Y_m p r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ K
        c_shell c_slit η₀ R_box ε_top ε_bot Ψ_K Φ_bic f₂_fn π₀ ρ_out
        cells_core cells_MK K₀ V_S₀ S₀ sideOfSimp cellsOfTet₁ planes_1 planes_2 G₁ →
      (let W_core : Set R3 :=
         {z : R3 | z ∈ Y_m ∧ |Φ_step z 0| ≤ ℓ₂ ∧
           |max (|Φ_step z 1 - p.1|) (|Φ_step z 2 - p.2|) - r₀| ≤ c_shell};
       let F_core : Set R3 := {z : R3 | z ∈ annSurfCarrier K ∧ |Φ_step z 0| ≤ ℓ₂};
       let Y_sgn : Set R3 := {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = sgn * c_slit};
       (K₀.tets ≠ [] ∧ ∀ t₀ ∈ K₀.tets, (tetFinset t₀).card = 4) ∧
       (∀ τ ∈ S₀,
         (dTriFinset τ).card = 3 ∧ dTriFinset τ ∈ combManSimps K₀ ∧ dTriFinset τ ⊆ V_S₀) ∧
       (∀ w₀ ∈ sd2BaryBase K₀ V_S₀,
         ∃ τ ∈ S₀, ∃ e : Finset (Fin K₀.n), ∃ v : Fin K₀.n,
           e ⊆ dTriFinset τ ∧ e.card = 2 ∧ v ∈ e ∧
           w₀ ∈ simplexCarrier (combSd K₀).n (sd2FlagSet K₀ v e (dTriFinset τ))) ∧
       ContinuousOn π₀ Y_sgn ∧
       Set.MapsTo π₀ Y_sgn F_core ∧
       ∃ (φ_base_inv : R3 → (Fin (combSd K₀).n → ℝ))
         (Γ_inv : R3 → (Fin (combSd K₀).n → ℝ))
         (Γ_fwd : (Fin (combSd K₀).n → ℝ) → R3),
         ContinuousOn φ_base_inv F_core ∧
         Set.MapsTo φ_base_inv F_core (sd2BaryBase K₀ V_S₀) ∧
         (∀ w₀ ∈ sd2BaryBase K₀ V_S₀, φ_base_inv ((combSd K₀).geomMap w₀) = w₀) ∧
         (∀ z ∈ F_core, (combSd K₀).geomMap (φ_base_inv z) = z) ∧
         ContinuousOn Γ_inv Y_sgn ∧
         Set.MapsTo Γ_inv Y_sgn (sd2BarySheet K₀ V_S₀ sideOfSimp sgn) ∧
         ContinuousOn Γ_fwd (sd2BarySheet K₀ V_S₀ sideOfSimp sgn) ∧
         Set.MapsTo Γ_fwd (sd2BarySheet K₀ V_S₀ sideOfSimp sgn) Y_sgn ∧
         (∀ y ∈ Y_sgn, Γ_fwd (Γ_inv y) = y) ∧
         (∀ x ∈ sd2BarySheet K₀ V_S₀ sideOfSimp sgn, Γ_inv (Γ_fwd x) = x) ∧
         (∀ y ∈ Y_sgn, π₀ y = (combSd K₀).geomMap (sd2BaryProj K₀ V_S₀ (Γ_inv y)))) :=
by
  intro h_tilde Φ_step Y_m p r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ K
    c_shell c_slit η₀ R_box ε_top ε_bot Ψ_K Φ_bic f₂_fn π₀ ρ_out
    cells_core cells_MK K₀ V_S₀ S₀ sideOfSimp cellsOfTet₁ planes_1 planes_2 G₁ sgn
    _hδ_pos _hr₀_ge _hμ_pos _hμ_le _hℓa_pos _hℓab _hℓb1 _hℓ12 hSgn hBundle
    W_core F_core Y_sgn
  let K₁ : CombMan3 := combSd K₀
  let eV₁ : ↥(combManSimps K₀) ≃ Fin K₁.n := (combManSimps K₀).equivFin
  let V_S₁ : Finset (Fin K₁.n) := Finset.univ.filter (fun u => (eV₁.symm u).1 ⊆ V_S₀)
  rcases hBundle with
    ⟨_hc_shell, hc_slit, _hη₀_pos, _hη₀_slit, _hRbox, _hYm, _hε_top, _hε_bot,
     hLoc_K₀, hInj_K₀, hImg_K₀, _hBdry_K₀, _holdBdry_K₀, _hSimpBdry_K₀,
     _hLoc_K₁, hInj_K₁, hImg_K₁, _hBdry_K₁,
     _hVert_VS₀, _hVertBdry_VS₀, hVS₀_full, _hOri_S₀, hCar_S₀, _hChi_S₀,
     hSimp3_S₀, hCoOri_S₀, _hSide_pm, _hSide_mono, _hLkConn, _hCollar_VS₁,
     hCont_f₂, hf₂_bary, _hΨ_eq, hCont_Ψ, hBounds_Ψ, hZero_Ψ,
     _hGuard_Ψ, _hCol_inv, _hSlit_bdry, _hCol_fwd,
     hCont_bic, hAbs_bic, hBic_tet, hCells_eq, _hPart_W, hTet1_props, hCell_props,
     _hComp_MK, _hPart_MK, _hGPA_G₁, _hG₁_eq,
     _hGrid₁, _hCells_G₁, _hGen_G₁, _hGrid₂, _hCells_G₂, _hGen_G₂,
     hCont_π, hMaps_π, _hId_π, hπ_bary, _hRest_ρ⟩
  change K₀.geomMap '' K₀.carrier = W_core at hImg_K₀
  change Set.InjOn K₁.geomMap K₁.carrier at hInj_K₁
  change K₁.geomMap '' K₁.carrier = W_core at hImg_K₁
  change ∀ s ∈ combManSimps K₀, s ⊆ V_S₀ ↔ K₀.geomMap '' simplexCarrier K₀.n s ⊆ F_core at hVS₀_full
  change annSurfCarrier (S₀.map (fun τ => (K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2))) = F_core at hCar_S₀
  change ContinuousOn f₂_fn W_core at hCont_f₂
  change ∀ w ∈ K₁.carrier, f₂_fn (K₁.geomMap w) = ∑ u ∈ Finset.univ \ V_S₁, w u at hf₂_bary
  change ContinuousOn Ψ_K W_core at hCont_Ψ
  change ∀ y ∈ W_core, 0 ≤ f₂_fn y ∧ f₂_fn y ≤ Ψ_K y ∧ Ψ_K y ≤ 1 at hBounds_Ψ
  change ∀ y ∈ W_core, Ψ_K y = 0 ↔ y ∈ F_core at hZero_Ψ
  change ContinuousOn Φ_bic {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 3 / 4} at hCont_bic
  change ∀ y ∈ W_core, Ψ_K y ≤ 3 / 4 → |Φ_bic y| = Ψ_K y at hAbs_bic
  change ∀ t₁ ∈ K₁.tets, ∀ w ∈ simplexCarrier K₁.n (tetFinset t₁),
    Ψ_K (K₁.geomMap w) ≤ 3 / 4 → ∀ u ∈ tetFinset t₁ \ V_S₁, 0 < w u →
    Φ_bic (K₁.geomMap w) = sideOfSimp (eV₁.symm u).1 * Ψ_K (K₁.geomMap w) at hBic_tet
  change cells_core = K₁.tets.flatMap cellsOfTet₁ at hCells_eq
  change ContinuousOn π₀ {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ c_slit} at hCont_π
  change Set.MapsTo π₀ {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ c_slit} F_core at hMaps_π
  change ∀ w ∈ K₁.carrier, f₂_fn (K₁.geomMap w) < 1 →
    π₀ (K₁.geomMap w) =
      K₁.geomMap (fun u => if u ∈ V_S₁ then w u / (1 - f₂_fn (K₁.geomMap w)) else 0) at hπ_bary
  have hc_slit_pos : 0 < c_slit := by linarith [hc_slit.1]
  have hc_slit_lt34 : c_slit < 3 / 4 := by linarith [hc_slit.2]
  have hc_slit_lt1 : c_slit < 1 := by linarith [hc_slit.2]
  
  
  
  have hDet_zero1 : ∀ v w : R3, det3Vec 0 v w = 0 := fun _ _ => by simp [det3Vec]
  have hDet_zero2 : ∀ u w : R3, det3Vec u 0 w = 0 := fun _ _ => by simp [det3Vec]
  have hDet_zero3 : ∀ u v : R3, det3Vec u v 0 = 0 := fun _ _ => by simp [det3Vec]
  have hDet_eq12 : ∀ u w : R3, det3Vec u u w = 0 := fun _ _ => by unfold det3Vec; ring
  have hDet_eq13 : ∀ u v : R3, det3Vec u v u = 0 := fun _ _ => by unfold det3Vec; ring
  have hDet_eq23 : ∀ u v : R3, det3Vec u v v = 0 := fun _ _ => by unfold det3Vec; ring
  have hTet4 : K₀.tets ≠ [] ∧ ∀ t₀ ∈ K₀.tets, (tetFinset t₀).card = 4 := by
    refine ⟨hLoc_K₀.1, ?_⟩
    intro ⟨a, b, c, d⟩ ht₀
    have hpos : 0 < det3Vec (K₀.pos b - K₀.pos a) (K₀.pos c - K₀.pos a) (K₀.pos d - K₀.pos a) :=
      hLoc_K₀.2.2.2.1 (a, b, c, d) ht₀
    have hab : a ≠ b := by intro h; subst h; rw [sub_self, hDet_zero1] at hpos; linarith
    have hac : a ≠ c := by intro h; subst h; rw [sub_self, hDet_zero2] at hpos; linarith
    have had : a ≠ d := by intro h; subst h; rw [sub_self, hDet_zero3] at hpos; linarith
    have hbc : b ≠ c := by intro h; subst h; rw [hDet_eq12] at hpos; linarith
    have hbd : b ≠ d := by intro h; subst h; rw [hDet_eq13] at hpos; linarith
    have hcd : c ≠ d := by intro h; subst h; rw [hDet_eq23] at hpos; linarith
    dsimp [tetFinset]
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
        Finset.card_insert_of_notMem (by simp [hbc, hbd]),
        Finset.card_insert_of_notMem (by simp [hcd]),
        Finset.card_singleton]
  have hTriS₀ : ∀ τ ∈ S₀,
      (dTriFinset τ).card = 3 ∧ dTriFinset τ ∈ combManSimps K₀ ∧ dTriFinset τ ⊆ V_S₀ := by
    intro ⟨a, b, c⟩ hτ
    obtain ⟨t₀, ⟨ht₀, hSub, _, hw⟩, _⟩ := hCoOri_S₀ (a, b, c) hτ 1 (Or.inl rfl)
    have hCard_le3 : (dTriFinset (a, b, c)).card ≤ 3 := by
      dsimp [dTriFinset]
      have h1 := Finset.card_insert_le a ({b, c} : Finset (Fin K₀.n))
      have h2 := Finset.card_insert_le b ({c} : Finset (Fin K₀.n))
      rw [Finset.card_singleton] at h2
      omega
    have hCard_t₀ : (tetFinset t₀).card = 4 := hTet4.2 t₀ ht₀
    have hDiff_ne : (tetFinset t₀ \ dTriFinset (a, b, c)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hEmp
      have hSub' := Finset.sdiff_eq_empty_iff_subset.mp hEmp
      have hle := Finset.card_le_card hSub'
      omega
    rcases hDiff_ne with ⟨w, hwm⟩
    have hpos : 0 < det3Vec (K₀.pos b - K₀.pos a) (K₀.pos w - K₀.pos a) (K₀.pos c - K₀.pos a) := by
      have := (hw w hwm).2
      linarith
    have hab : a ≠ b := by intro h; subst h; rw [sub_self, hDet_zero1] at hpos; linarith
    have hac : a ≠ c := by intro h; subst h; rw [sub_self, hDet_zero3] at hpos; linarith
    have hbc : b ≠ c := by intro h; subst h; rw [hDet_eq13] at hpos; linarith
    have hCard3 : (dTriFinset (a, b, c)).card = 3 := by
      dsimp [dTriFinset]
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
          Finset.card_insert_of_notMem (by simp [hbc]),
          Finset.card_singleton]
    have hNe : (dTriFinset (a, b, c)).Nonempty := Finset.card_pos.mp (by omega)
    have hMemSimp : dTriFinset (a, b, c) ∈ combManSimps K₀ :=
      Finset.mem_biUnion.mpr ⟨t₀, List.mem_toFinset.mpr ht₀,
        Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp hNe, Finset.mem_powerset.mpr hSub⟩⟩
    have hIsSimp : K₀.isSimplexOf (dTriFinset (a, b, c)) := ⟨hNe, t₀, ht₀, hSub⟩
    exact ⟨hCard3, hMemSimp, (hSimp3_S₀ _ hCard3 hIsSimp).mpr ⟨(a, b, c), hτ, rfl⟩⟩
  have hGeom_lin : ∀ (M : CombMan3) (a b : ℝ) (w₁ w₂ : Fin M.n → ℝ),
      M.geomMap (a • w₁ + b • w₂) = a • M.geomMap w₁ + b • M.geomMap w₂ := by
    intro M a b w₁ w₂
    dsimp [CombMan3.geomMap]
    simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
  have hConv_simp : ∀ (n : ℕ) (s : Finset (Fin n)), Convex ℝ (simplexCarrier n s) := by
    intro n s w₁ hw₁ w₂ hw₂ a b ha hb hab
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hw₁.1 i)) (mul_nonneg hb (hw₂.1 i)), ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hw₁.2.1, hw₂.2.1, mul_one, hab]
    · intro i hi
      simp [hw₁.2.2 i hi, hw₂.2.2 i hi]
  have hConv_geomSimp : ∀ (M : CombMan3) (s : Finset (Fin M.n)),
      Convex ℝ (M.geomMap '' simplexCarrier M.n s) := by
    rintro M s _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ a b ha hb hab
    exact ⟨a • w₁ + b • w₂, hConv_simp M.n s hw₁ hw₂ ha hb hab,
      hGeom_lin M a b w₁ w₂⟩
  have hSingle_mem : ∀ (M : CombMan3) (s : Finset (Fin M.n)) (v : Fin M.n),
      v ∈ s → Pi.single v (1 : ℝ) ∈ simplexCarrier M.n s ∧
        M.geomMap (Pi.single v (1 : ℝ)) = M.pos v := by
    intro M s v hvs
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro i
      by_cases h : i = v <;> simp [h]
    · simp
    · intro i hi
      have hne : i ≠ v := fun h => hi (h ▸ hvs)
      exact Pi.single_eq_of_ne hne 1
    · dsimp [CombMan3.geomMap]
      rw [Finset.sum_eq_single v]
      · simp
      · intro i _ hne
        simp [Pi.single_eq_of_ne hne]
      · intro hv_abs
        exact False.elim (hv_abs (Finset.mem_univ v))
  have hTriHull_sub : ∀ τ ∈ S₀,
      annTriSet (K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2) ⊆
        K₀.geomMap '' simplexCarrier K₀.n (dTriFinset τ) := by
    intro τ hτ
    refine convexHull_min ?_ (hConv_geomSimp K₀ (dTriFinset τ))
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · obtain ⟨hm, heq⟩ := hSingle_mem K₀ (dTriFinset τ) τ.1 (by simp [dTriFinset])
      exact ⟨_, hm, heq⟩
    · obtain ⟨hm, heq⟩ := hSingle_mem K₀ (dTriFinset τ) τ.2.1 (by simp [dTriFinset])
      exact ⟨_, hm, heq⟩
    · obtain ⟨hm, heq⟩ := hSingle_mem K₀ (dTriFinset τ) τ.2.2 (by simp [dTriFinset])
      exact ⟨_, hm, heq⟩
  have hSimp_sub_car : ∀ (M : CombMan3) (s : Finset (Fin M.n)),
      s ∈ combManSimps M → simplexCarrier M.n s ⊆ M.carrier := by
    intro M s hs w hw
    rcases Finset.mem_biUnion.mp hs with ⟨t, ht_fin, hs_pow⟩
    have ht : t ∈ M.tets := List.mem_toFinset.mp ht_fin
    have hsub : s ⊆ tetFinset t := Finset.mem_powerset.mp (Finset.mem_erase.mp hs_pow).2
    exact ⟨t, ht, hw.1, hw.2.1, fun i hi => hw.2.2 i (fun his => hi (hsub his))⟩
  have hF_sub_W : F_core ⊆ W_core := by
    intro z hz
    rw [← hCar_S₀] at hz
    rcases hz with ⟨t, ht_map, hz_tri⟩
    rcases List.mem_map.mp ht_map with ⟨τ, hτ, rfl⟩
    rcases hTriHull_sub τ hτ hz_tri with ⟨w, hw_simp, rfl⟩
    rw [← hImg_K₀]
    exact ⟨w, hSimp_sub_car K₀ (dTriFinset τ) (hTriS₀ τ hτ).2.1 hw_simp, rfl⟩
  have hBary_mem : ∀ (n : ℕ) (s : Finset (Fin n)),
      s.Nonempty → simpBarycenter n s ∈ simplexCarrier n s := by
    intro n s hs
    have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hs)
    refine ⟨?_, ?_, ?_⟩
    · intro i
      dsimp [simpBarycenter]
      split_ifs
      · positivity
      · exact le_rfl
    · dsimp [simpBarycenter]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
          mul_one_div_cancel (ne_of_gt hcard_pos)]
    · intro i hi
      simp [simpBarycenter, hi]
  have hVS₀_sub_tri : ∀ s ∈ combManSimps K₀, s ⊆ V_S₀ → ∃ τ ∈ S₀, s ⊆ dTriFinset τ := by
    intro s hs hs_sub
    have hs_ne : s.Nonempty := by
      rcases Finset.mem_biUnion.mp hs with ⟨t, _, hs_pow⟩
      exact Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hs_pow).1
    let w_s := simpBarycenter K₀.n s
    have hws_simp : w_s ∈ simplexCarrier K₀.n s := hBary_mem K₀.n s hs_ne
    have hws_car : w_s ∈ K₀.carrier := hSimp_sub_car K₀ s hs hws_simp
    have hgeom_F : K₀.geomMap w_s ∈ F_core :=
      (hVS₀_full s hs).mp hs_sub ⟨w_s, hws_simp, rfl⟩
    rw [← hCar_S₀] at hgeom_F
    rcases hgeom_F with ⟨_, ht_map, hz_tri⟩
    rcases List.mem_map.mp ht_map with ⟨τ, hτ, rfl⟩
    rcases hTriHull_sub τ hτ hz_tri with ⟨w', hw'_simp, hw'_eq⟩
    have hw'_car : w' ∈ K₀.carrier :=
      hSimp_sub_car K₀ (dTriFinset τ) (hTriS₀ τ hτ).2.1 hw'_simp
    have hw_eq : w' = w_s := hInj_K₀ hw'_car hws_car hw'_eq
    refine ⟨τ, hτ, ?_⟩
    intro v hvs
    by_contra hv_not
    have h0 : w' v = 0 := hw'_simp.2.2 v hv_not
    rw [hw_eq] at h0
    dsimp [w_s, simpBarycenter] at h0
    simp only [hvs, ↓reduceIte] at h0
    have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hs_ne)
    have hpos : (0 : ℝ) < 1 / (s.card : ℝ) := div_pos one_pos hcard_pos
    linarith
  have hTetSwap : ∀ {n : ℕ} (c : Prop) [Decidable c] (a b d e : Fin n),
      tetFinset (if c then (a, b, d, e) else (a, d, b, e)) = {a, b, d, e} := by
    intro n c _ a b d e
    split_ifs
    · rfl
    · ext x
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]
      tauto
  have hTet₁_flag : ∀ t₁ ∈ K₁.tets,
      ∃ (s₁ s₂ s₃ s₄ : Finset (Fin K₀.n)) (v₀ v₁ v₂ v₃ : Fin K₁.n),
        s₁ ∈ combManSimps K₀ ∧ s₂ ∈ combManSimps K₀ ∧
        s₃ ∈ combManSimps K₀ ∧ s₄ ∈ combManSimps K₀ ∧
        s₁.card = 1 ∧ s₂.card = 2 ∧ s₃.card = 3 ∧ s₄.card = 4 ∧
        s₁ ⊆ s₂ ∧ s₂ ⊆ s₃ ∧ s₃ ⊆ s₄ ∧
        (eV₁.symm v₀).1 = s₁ ∧ (eV₁.symm v₁).1 = s₂ ∧
        (eV₁.symm v₂).1 = s₃ ∧ (eV₁.symm v₃).1 = s₄ ∧
        tetFinset t₁ = {v₀, v₁, v₂, v₃} := by
    intro t₁ ht₁
    change t₁ ∈ (combSd K₀).tets at ht₁
    dsimp only [combSd] at ht₁
    rcases List.mem_map.mp ht₁ with ⟨⟨F, hF⟩, _, rfl⟩
    have hMem : ∃ t ∈ K₀.tets,
        F ∈ @Finset.filter _ IsCombFlag4 (Classical.decPred _)
          ((tetFinset t).powerset ×ˢ ((tetFinset t).powerset ×ˢ
            ((tetFinset t).powerset ×ˢ {tetFinset t}))) := by
      simpa only [Finset.mem_biUnion, List.mem_toFinset] using hF
    rcases hMem with ⟨t, ht, hFt⟩
    have hFt' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hFt
    have hIsF : IsCombFlag4 F := hFt'.2
    have hF4 : F.2.2.2 = tetFinset t := by
      simp only [Finset.mem_product, Finset.mem_singleton] at hFt'
      exact hFt'.1.2.2.2
    have hSub : ∀ s : Finset (Fin K₀.n), s.Nonempty → s ⊆ F.2.2.2 → s ∈ combManSimps K₀ := by
      intro s hs hsub
      rw [hF4] at hsub
      exact Finset.mem_biUnion.mpr ⟨t, List.mem_toFinset.mpr ht,
        Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp hs, Finset.mem_powerset.mpr hsub⟩⟩
    have hc1 : F.1.card = 1 := hIsF.1
    have hc2 : F.2.1.card = 2 := hIsF.2.1
    have hc3 : F.2.2.1.card = 3 := hIsF.2.2.1
    have hc4 : F.2.2.2.card = 4 := hIsF.2.2.2.1
    have hs12 : F.1 ⊆ F.2.1 := hIsF.2.2.2.2.1
    have hs23 : F.2.1 ⊆ F.2.2.1 := hIsF.2.2.2.2.2.1
    have hs34 : F.2.2.1 ⊆ F.2.2.2 := hIsF.2.2.2.2.2.2
    have h0 : F.1 ∈ combManSimps K₀ := hSub F.1 (Finset.card_pos.mp (by omega))
      (Finset.Subset.trans hs12 (Finset.Subset.trans hs23 hs34))
    have h1 : F.2.1 ∈ combManSimps K₀ := hSub F.2.1 (Finset.card_pos.mp (by omega))
      (Finset.Subset.trans hs23 hs34)
    have h2 : F.2.2.1 ∈ combManSimps K₀ := hSub F.2.2.1 (Finset.card_pos.mp (by omega)) hs34
    have h3 : F.2.2.2 ∈ combManSimps K₀ := hSub F.2.2.2 (Finset.card_pos.mp (by omega))
      Finset.Subset.rfl
    let v₀ : Fin K₁.n := eV₁ ⟨F.1, h0⟩
    let v₁ : Fin K₁.n := eV₁ ⟨F.2.1, h1⟩
    let v₂ : Fin K₁.n := eV₁ ⟨F.2.2.1, h2⟩
    let v₃ : Fin K₁.n := eV₁ ⟨F.2.2.2, h3⟩
    refine ⟨F.1, F.2.1, F.2.2.1, F.2.2.2, v₀, v₁, v₂, v₃,
      h0, h1, h2, h3, hc1, hc2, hc3, hc4, hs12, hs23, hs34,
      congrArg Subtype.val (eV₁.symm_apply_apply ⟨F.1, h0⟩),
      congrArg Subtype.val (eV₁.symm_apply_apply ⟨F.2.1, h1⟩),
      congrArg Subtype.val (eV₁.symm_apply_apply ⟨F.2.2.1, h2⟩),
      congrArg Subtype.val (eV₁.symm_apply_apply ⟨F.2.2.2, h3⟩),
      hTetSwap _ v₀ v₁ v₂ v₃⟩
  have hChain_K₁ : ∀ t₁ ∈ K₁.tets, ∀ u₀ ∈ tetFinset t₁, ∀ u₁ ∈ tetFinset t₁,
      (eV₁.symm u₀).1 ⊆ (eV₁.symm u₁).1 ∨ (eV₁.symm u₁).1 ⊆ (eV₁.symm u₀).1 := by
    intro t₁ ht₁ u₀ hu₀ u₁ hu₁
    obtain ⟨s₁, s₂, s₃, s₄, v₀, v₁, v₂, v₃, _, _, _, _, _, _, _, _,
      hs12, hs23, hs34, hv₀, hv₁, hv₂, hv₃, htet⟩ := hTet₁_flag t₁ ht₁
    rw [htet] at hu₀ hu₁
    have hs13 : s₁ ⊆ s₃ := Finset.Subset.trans hs12 hs23
    have hs14 : s₁ ⊆ s₄ := Finset.Subset.trans hs13 hs34
    have hs24 : s₂ ⊆ s₄ := Finset.Subset.trans hs23 hs34
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu₀ hu₁
    rcases hu₀ with rfl | rfl | rfl | rfl <;> rcases hu₁ with rfl | rfl | rfl | rfl <;>
      simp only [hv₀, hv₁, hv₂, hv₃] <;>
      first | exact Or.inl Finset.Subset.rfl | exact Or.inl hs12 | exact Or.inl hs13
            | exact Or.inl hs14 | exact Or.inl hs23 | exact Or.inl hs24 | exact Or.inl hs34
            | exact Or.inr hs12 | exact Or.inr hs13 | exact Or.inr hs14
            | exact Or.inr hs23 | exact Or.inr hs24 | exact Or.inr hs34
  have hVS₁_mem : ∀ u : Fin K₁.n, u ∈ V_S₁ ↔ (eV₁.symm u).1 ⊆ V_S₀ := by
    intro u
    simp [V_S₁]
  have hBase_iff : ∀ w₀ : Fin K₁.n → ℝ,
      w₀ ∈ sd2BaryBase K₀ V_S₀ ↔ w₀ ∈ K₁.carrier ∧ ∀ u : Fin K₁.n, u ∉ V_S₁ → w₀ u = 0 := by
    intro w₀
    simp [sd2BaryBase, K₁, eV₁, V_S₁]
  have hBaseCover : ∀ w₀ ∈ sd2BaryBase K₀ V_S₀,
      K₁.geomMap w₀ ∈ F_core ∧
      ∃ τ ∈ S₀, ∃ e : Finset (Fin K₀.n), ∃ v : Fin K₀.n,
        e ⊆ dTriFinset τ ∧ e.card = 2 ∧ v ∈ e ∧
        w₀ ∈ simplexCarrier K₁.n (sd2FlagSet K₀ v e (dTriFinset τ)) := by
    intro w₀ hw₀_base
    obtain ⟨⟨t₁, ht₁, hw₀_tet⟩, hw₀_out⟩ := (hBase_iff w₀).mp hw₀_base
    obtain ⟨s₁, s₂, s₃, s₄, v₀, v₁, v₂, v₃, hs₁, hs₂, hs₃, hs₄,
      hc1, hc2, hc3, hc4, hs12, hs23, hs34, hv₀, hv₁, hv₂, hv₃, htet⟩ := hTet₁_flag t₁ ht₁
    have hv₃_not : v₃ ∉ V_S₁ := by
      intro hv₃_in
      have hs₄_sub : s₄ ⊆ V_S₀ := hv₃ ▸ (hVS₁_mem v₃).mp hv₃_in
      obtain ⟨τ, hτ, hsub_τ⟩ := hVS₀_sub_tri s₄ hs₄ hs₄_sub
      have hle := Finset.card_le_card hsub_τ
      have hcard_τ := (hTriS₀ τ hτ).1
      omega
    have hw₀_v₃ : w₀ v₃ = 0 := hw₀_out v₃ hv₃_not
    rcases Finset.card_eq_one.mp hc1 with ⟨v, rfl⟩
    have hv_in_s₂ : v ∈ s₂ := hs12 (Finset.mem_singleton_self v)
    have hFlag_ex : ∃ τ ∈ S₀, ∃ e : Finset (Fin K₀.n),
        e ⊆ dTriFinset τ ∧ e.card = 2 ∧ v ∈ e ∧
        w₀ ∈ simplexCarrier K₁.n (sd2FlagSet K₀ v e (dTriFinset τ)) := by
      by_cases hv₂_in : v₂ ∈ V_S₁
      · have hs₃_sub : s₃ ⊆ V_S₀ := hv₂ ▸ (hVS₁_mem v₂).mp hv₂_in
        obtain ⟨τ, hτ, hsub_τ⟩ := hVS₀_sub_tri s₃ hs₃ hs₃_sub
        have hs₃_eq : s₃ = dTriFinset τ :=
          Finset.eq_of_subset_of_card_le hsub_τ (by rw [(hTriS₀ τ hτ).1, hc3])
        refine ⟨τ, hτ, s₂, hs₃_eq ▸ hs23, hc2, hv_in_s₂, hw₀_tet.1, hw₀_tet.2.1, ?_⟩
        intro u hu_not
        by_cases hu_tet : u ∈ tetFinset t₁
        · rw [htet] at hu_tet
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu_tet
          rcases hu_tet with rfl | rfl | rfl | rfl
          · exfalso; apply hu_not; simp [sd2FlagSet, eV₁, hv₀]
          · exfalso; apply hu_not; simp [sd2FlagSet, eV₁, hv₁]
          · exfalso; apply hu_not; simp [sd2FlagSet, eV₁, hv₂, hs₃_eq]
          · exact hw₀_v₃
        · exact hw₀_tet.2.2 u hu_tet
      · have hw₀_v₂ : w₀ v₂ = 0 := hw₀_out v₂ hv₂_in
        by_cases hv₁_in : v₁ ∈ V_S₁
        · have hs₂_sub : s₂ ⊆ V_S₀ := hv₁ ▸ (hVS₁_mem v₁).mp hv₁_in
          obtain ⟨τ, hτ, hsub_τ⟩ := hVS₀_sub_tri s₂ hs₂ hs₂_sub
          refine ⟨τ, hτ, s₂, hsub_τ, hc2, hv_in_s₂, hw₀_tet.1, hw₀_tet.2.1, ?_⟩
          intro u hu_not
          by_cases hu_tet : u ∈ tetFinset t₁
          · rw [htet] at hu_tet
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu_tet
            rcases hu_tet with rfl | rfl | rfl | rfl
            · exfalso; apply hu_not; simp [sd2FlagSet, eV₁, hv₀]
            · exfalso; apply hu_not; simp [sd2FlagSet, eV₁, hv₁]
            · exact hw₀_v₂
            · exact hw₀_v₃
          · exact hw₀_tet.2.2 u hu_tet
        · have hw₀_v₁ : w₀ v₁ = 0 := hw₀_out v₁ hv₁_in
          have hv₀_in : v₀ ∈ V_S₁ := by
            by_contra hv₀_not
            have hw₀_v₀ : w₀ v₀ = 0 := hw₀_out v₀ hv₀_not
            have hAll0 : ∀ u : Fin K₁.n, w₀ u = 0 := by
              intro u
              by_cases hu_tet : u ∈ tetFinset t₁
              · rw [htet] at hu_tet
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu_tet
                rcases hu_tet with rfl | rfl | rfl | rfl
                · exact hw₀_v₀
                · exact hw₀_v₁
                · exact hw₀_v₂
                · exact hw₀_v₃
              · exact hw₀_tet.2.2 u hu_tet
            have hSum1 := hw₀_tet.2.1
            simp [hAll0] at hSum1
          have hs₁_sub : ({v} : Finset (Fin K₀.n)) ⊆ V_S₀ := hv₀ ▸ (hVS₁_mem v₀).mp hv₀_in
          obtain ⟨τ, hτ, hsub_τ⟩ := hVS₀_sub_tri {v} hs₁ hs₁_sub
          have hv_in_τ : v ∈ dTriFinset τ := hsub_τ (Finset.mem_singleton_self v)
          have hErase_card : ((dTriFinset τ).erase v).card = 2 := by
            rw [Finset.card_erase_of_mem hv_in_τ, (hTriS₀ τ hτ).1]
          rcases Finset.card_pos.mp (by omega : 0 < ((dTriFinset τ).erase v).card) with ⟨v', hv'_er⟩
          have hv'_ne : v' ≠ v := (Finset.mem_erase.mp hv'_er).1
          have hv'_in : v' ∈ dTriFinset τ := (Finset.mem_erase.mp hv'_er).2
          let e : Finset (Fin K₀.n) := {v, v'}
          have he_sub : e ⊆ dTriFinset τ := by
            intro z hz
            simp only [e, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          have he_card : e.card = 2 := Finset.card_pair hv'_ne.symm
          refine ⟨τ, hτ, e, he_sub, he_card, Finset.mem_insert_self v {v'},
            hw₀_tet.1, hw₀_tet.2.1, ?_⟩
          intro u hu_not
          by_cases hu_tet : u ∈ tetFinset t₁
          · rw [htet] at hu_tet
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu_tet
            rcases hu_tet with rfl | rfl | rfl | rfl
            · exfalso; apply hu_not; simp [sd2FlagSet, eV₁, hv₀]
            · exact hw₀_v₁
            · exact hw₀_v₂
            · exact hw₀_v₃
          · exact hw₀_tet.2.2 u hu_tet
    rcases hFlag_ex with ⟨τ, hτ, e, he_sub, he_card, hv_in_e, hw₀_flag⟩
    refine ⟨?_, τ, hτ, e, v, he_sub, he_card, hv_in_e, hw₀_flag⟩
    let f := dTriFinset τ
    let S_flag := sd2FlagSet K₀ v e f
    have hf_props := hTriS₀ τ hτ
    have hf_F : K₀.geomMap '' simplexCarrier K₀.n f ⊆ F_core :=
      (hVS₀_full f hf_props.2.1).mp hf_props.2.2
    have hPos_in_Cf : ∀ u ∈ S_flag, K₁.pos u ∈ K₀.geomMap '' simplexCarrier K₀.n f := by
      intro u hu
      have hu_or : (eV₁.symm u).1 = {v} ∨ (eV₁.symm u).1 = e ∨ (eV₁.symm u).1 = f := by
        simpa [S_flag, sd2FlagSet, eV₁] using hu
      have hη_mem : (eV₁.symm u).1 ∈ combManSimps K₀ := (eV₁.symm u).2
      have hη_ne : (eV₁.symm u).1.Nonempty := by
        rcases Finset.mem_biUnion.mp hη_mem with ⟨_, _, hpow⟩
        exact Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hpow).1
      have hη_sub : (eV₁.symm u).1 ⊆ f := by
        rcases hu_or with hEq | hEq | hEq
        · rw [hEq]
          intro z hz
          rw [Finset.mem_singleton.mp hz]
          exact he_sub hv_in_e
        · rw [hEq]; exact he_sub
        · rw [hEq]
      have hbary_η := hBary_mem K₀.n (eV₁.symm u).1 hη_ne
      have hbary_f : simpBarycenter K₀.n (eV₁.symm u).1 ∈ simplexCarrier K₀.n f :=
        ⟨hbary_η.1, hbary_η.2.1, fun i hi => hbary_η.2.2 i (fun hiη => hi (hη_sub hiη))⟩
      exact ⟨simpBarycenter K₀.n (eV₁.symm u).1, hbary_f, rfl⟩
    have hSum_flag : ∑ u ∈ S_flag, w₀ u = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ S_flag) (fun u _ hu => hw₀_flag.2.2 u hu)]
      exact hw₀_flag.2.1
    have hGeom_eq : K₁.geomMap w₀ = ∑ u ∈ S_flag, w₀ u • K₁.pos u := by
      dsimp [CombMan3.geomMap]
      exact (Finset.sum_subset (Finset.subset_univ S_flag)
        (fun u _ hu => by simp [hw₀_flag.2.2 u hu])).symm
    rw [hGeom_eq]
    exact hf_F ((hConv_geomSimp K₀ f).sum_mem (fun u _ => hw₀_flag.1 u) hSum_flag hPos_in_Cf)
  
  
  
  have hComp_simp₁ : ∀ s : Finset (Fin K₁.n), IsCompact (simplexCarrier K₁.n s) := by
    intro s
    let Cube : Set (Fin K₁.n → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)
    have hComp_cube : IsCompact Cube := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hClosed_s : IsClosed (simplexCarrier K₁.n s) := by
      have hEq : simplexCarrier K₁.n s =
          (⋂ i : Fin K₁.n, {w | 0 ≤ w i}) ∩
          ({w | ∑ i : Fin K₁.n, w i = 1} ∩
           (⋂ (i : Fin K₁.n) (_ : i ∉ s), {w | w i = 0})) := by
        ext w
        simp [simplexCarrier]
      rw [hEq]
      exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        ((isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
            continuous_const).inter
          (isClosed_iInter fun i => isClosed_iInter fun _ =>
            isClosed_eq (continuous_apply i) continuous_const))
    refine IsCompact.of_isClosed_subset hComp_cube hClosed_s ?_
    intro w hw i _
    exact ⟨hw.1 i, hw.2.1 ▸ Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)⟩
  have hComp_K₁ : IsCompact K₁.carrier := by
    have hEq : K₁.carrier = ⋃ t₁ ∈ K₁.tets.toFinset, simplexCarrier K₁.n (tetFinset t₁) := by
      ext w
      simp [CombMan3.carrier]
    rw [hEq]
    exact K₁.tets.toFinset.isCompact_biUnion (fun t₁ _ => hComp_simp₁ (tetFinset t₁))
  have hCont_geom₁ : Continuous K₁.geomMap :=
    continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).smul continuous_const
  have hComp_W : IsCompact W_core := by
    rw [← hImg_K₁]
    exact hComp_K₁.image hCont_geom₁
  have hExists_ginv : ∃ g_inv : R3 → (Fin K₁.n → ℝ),
      ContinuousOn g_inv W_core ∧
      Set.MapsTo g_inv W_core K₁.carrier ∧
      (∀ w ∈ K₁.carrier, g_inv (K₁.geomMap w) = w) ∧
      (∀ y ∈ W_core, K₁.geomMap (g_inv y) = y) := by
    classical
    have hb_geom : Set.BijOn K₁.geomMap K₁.carrier W_core :=
      ⟨fun w hw => hImg_K₁ ▸ Set.mem_image_of_mem _ hw, hInj_K₁,
       fun y hy => by rwa [hImg_K₁]⟩
    let e_eqv : ↥K₁.carrier ≃ ↥W_core := hb_geom.equiv
    have hCont_eqv : Continuous e_eqv :=
      Continuous.subtype_mk (hCont_geom₁.comp continuous_subtype_val) _
    have : CompactSpace ↥K₁.carrier := isCompact_iff_compactSpace.mp hComp_K₁
    let e_homeo : ↥K₁.carrier ≃ₜ ↥W_core := Continuous.homeoOfEquivCompactToT2 hCont_eqv
    let g_inv : R3 → (Fin K₁.n → ℝ) :=
      fun y => if hy : y ∈ W_core then (e_homeo.symm ⟨y, hy⟩).1 else 0
    refine ⟨g_inv, ?_, ?_, ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have hDom : W_core.domRestrict g_inv = fun y : ↥W_core => (e_homeo.symm y).1 := by
        ext y i
        simp [Set.domRestrict, g_inv, y.2]
      rw [hDom]
      exact continuous_subtype_val.comp e_homeo.symm.continuous
    · intro y hy
      simp only [g_inv, hy, ↓reduceDIte]
      exact (e_homeo.symm ⟨y, hy⟩).2
    · intro w hw
      have hy : K₁.geomMap w ∈ W_core := hb_geom.mapsTo hw
      simp only [g_inv, hy, ↓reduceDIte]
      exact congrArg Subtype.val (e_homeo.left_inv ⟨w, hw⟩)
    · intro y hy
      simp only [g_inv, hy, ↓reduceDIte]
      exact congrArg Subtype.val (e_homeo.right_inv ⟨y, hy⟩)
  rcases hExists_ginv with ⟨g_inv, hCont_ginv, hMaps_ginv, hLeft_ginv, hRight_ginv⟩
  have hInner_cross : ∀ u v z : R3, inner ℝ (crossR3 u v) z = det3Vec z u v := by
    intro u v z
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [crossR3, BraidClosure.mkR3, det3Vec, WithLp.ofLp_toLp,
      Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte,
      one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, RCLike.inner_apply, conj_trivial]
    ring
  have hConv_polyCell : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
    intro H x hx y hy a b ha hb hab p hp
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
        ≤ a * p.2 + b * p.2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx p hp) ha)
            (mul_le_mul_of_nonneg_left (hy p hp) hb)
      _ = (a + b) * p.2 := by ring
      _ = p.2 := by rw [hab, one_mul]
  have hTetCell_K₁ : ∀ t₁ ∈ K₁.tets,
      let T : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
      ∀ w ∈ simplexCarrier K₁.n (tetFinset t₁), K₁.geomMap w ∈ polyCellSet (tetCell T) := by
    intro t₁ ht₁ T w hw
    have hDet_pos : 0 < tetDet T := (hTet1_props t₁ ht₁).1
    have hVert_mem : ∀ q : R3,
        0 ≤ inner ℝ (tetNormal1 T) (q - T.1) →
        0 ≤ inner ℝ (tetNormal2 T) (q - T.1) →
        0 ≤ inner ℝ (tetNormal3 T) (q - T.1) →
        inner ℝ (tetNormal1 T) (q - T.1) + inner ℝ (tetNormal2 T) (q - T.1) +
          inner ℝ (tetNormal3 T) (q - T.1) ≤ tetDet T →
        q ∈ polyCellSet (tetCell T) := by
      intro q h1 h2 h3 h0 p hp
      rw [inner_sub_right] at h1 h2 h3
      rw [inner_sub_right, inner_sub_right, inner_sub_right] at h0
      simp only [tetCell, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · simp only [inner_neg_left]; linarith
      · simp only [inner_neg_left]; linarith
      · simp only [inner_neg_left]; linarith
      · simp only [tetNormal0, inner_add_left]
        linarith
    have hN1 : ∀ z : R3, inner ℝ (tetNormal1 T) z = det3Vec z (T.2.2.1 - T.1) (T.2.2.2 - T.1) :=
      fun z => hInner_cross _ _ z
    have hN2 : ∀ z : R3, inner ℝ (tetNormal2 T) z = det3Vec z (T.2.2.2 - T.1) (T.2.1 - T.1) :=
      fun z => hInner_cross _ _ z
    have hN3 : ∀ z : R3, inner ℝ (tetNormal3 T) z = det3Vec z (T.2.1 - T.1) (T.2.2.1 - T.1) :=
      fun z => hInner_cross _ _ z
    have hCyc2 : det3Vec (T.2.2.1 - T.1) (T.2.2.2 - T.1) (T.2.1 - T.1) = tetDet T := by
      dsimp [tetDet, det3Vec]; ring
    have hCyc3 : det3Vec (T.2.2.2 - T.1) (T.2.1 - T.1) (T.2.2.1 - T.1) = tetDet T := by
      dsimp [tetDet, det3Vec]; ring
    have hp0 : T.1 ∈ polyCellSet (tetCell T) := by
      apply hVert_mem <;> simp [hN1, hN2, hN3, hDet_zero1, le_of_lt hDet_pos]
    have hp1 : T.2.1 ∈ polyCellSet (tetCell T) := by
      apply hVert_mem
      · rw [hN1]; exact le_of_lt hDet_pos
      · rw [hN2, hDet_eq13]
      · rw [hN3, hDet_eq12]
      · rw [hN1, hN2, hN3, hDet_eq13, hDet_eq12]; dsimp [tetDet]; linarith
    have hp2 : T.2.2.1 ∈ polyCellSet (tetCell T) := by
      apply hVert_mem
      · rw [hN1, hDet_eq12]
      · rw [hN2, hCyc2]; exact le_of_lt hDet_pos
      · rw [hN3, hDet_eq13]
      · rw [hN1, hN2, hN3, hDet_eq12, hCyc2, hDet_eq13]; linarith
    have hp3 : T.2.2.2 ∈ polyCellSet (tetCell T) := by
      apply hVert_mem
      · rw [hN1, hDet_eq13]
      · rw [hN2, hDet_eq12]
      · rw [hN3, hCyc3]; exact le_of_lt hDet_pos
      · rw [hN1, hN2, hN3, hDet_eq13, hDet_eq12, hCyc3]; linarith
    have hSum_tet : ∑ u ∈ tetFinset t₁, w u = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ (tetFinset t₁)) (fun u _ hu => hw.2.2 u hu)]
      exact hw.2.1
    have hGeom_tet : K₁.geomMap w = ∑ u ∈ tetFinset t₁, w u • K₁.pos u := by
      dsimp [CombMan3.geomMap]
      exact (Finset.sum_subset (Finset.subset_univ (tetFinset t₁))
        (fun u _ hu => by simp [hw.2.2 u hu])).symm
    rw [hGeom_tet]
    refine (hConv_polyCell (tetCell T)).sum_mem (fun u _ => hw.1 u) hSum_tet ?_
    intro u hu
    simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact hp0
    · exact hp1
    · exact hp2
    · exact hp3
  
  
  
  have hRayUnique : ∀ (t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
      t₁ ∈ K₁.tets →
      ∀ (q₀ q₁ : R3),
      q₀ ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁ ∩ V_S₁) →
      q₁ ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁ \ V_S₁) →
      Ψ_K q₀ = 0 →
      Ψ_K q₁ = 1 →
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        (1 - s) • q₀ + s • q₁ ∈ W_core ∧
        (1 - s) • q₀ + s • q₁ ∈
          polyCellSet (tetCell (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)) ∧
        Ψ_K ((1 - s) • q₀ + s • q₁) ≤ 1) →
      ∃! s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 ∧ Ψ_K ((1 - s) • q₀ + s • q₁) = c_slit := by
    intro t₁ ht₁ q₀ q₁ hq₀_mem hq₁_mem hΨ0 hΨ1 hRay
    let T : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
    let y : ℝ → R3 := fun s => (1 - s) • q₀ + s • q₁
    let g : ℝ → ℝ := fun s => Ψ_K (y s)
    have hCont_y : Continuous y :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hCont_g : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
      hCont_Ψ.comp hCont_y.continuousOn (fun s hs => (hRay s hs).1)
    have hg0 : g 0 = 0 := by
      dsimp [g, y]
      simpa using hΨ0
    have hg1 : g 1 = 1 := by
      dsimp [g, y]
      simpa using hΨ1
    have hEx : ∃ s₀ ∈ Set.Icc (0 : ℝ) 1, g s₀ = c_slit := by
      have hc_in : c_slit ∈ Set.Icc (g 0) (g 1) := by
        rw [hg0, hg1]
        exact ⟨le_of_lt hc_slit_pos, le_of_lt hc_slit_lt1⟩
      exact intermediate_value_Icc zero_le_one hCont_g hc_in
    have hClosed_cell : ∀ H : PolyCell3, IsClosed {s : ℝ | y s ∈ polyCellSet H} := by
      intro H
      have hEq : {s : ℝ | y s ∈ polyCellSet H} =
          ⋂ (p : R3 × ℝ) (_ : p ∈ H), {s : ℝ | inner ℝ p.1 (y s) ≤ p.2} := by
        ext s
        simp [polyCellSet]
      rw [hEq]
      exact isClosed_iInter fun p => isClosed_iInter fun _ =>
        isClosed_le (continuous_const.inner hCont_y) continuous_const
    have hStrictBelow1 : ∀ (a b : ℝ), 0 ≤ a → a < b → b ≤ 1 →
        (∀ s ∈ Set.Icc a b, g s < 1) → g a < g b := by
      intro a b ha0 hab hb1 hg_lt1
      by_contra hnot_lt
      have hgb_le : g b ≤ g a := not_lt.mp hnot_lt
      let h : ℝ → ℝ := fun s => g s - (1 / 5 : ℝ) * s
      have hSub_ab : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc ha0 hb1
      have hCont_h : ContinuousOn h (Set.Icc a b) :=
        (hCont_g.mono hSub_ab).sub (continuous_const.mul continuous_id).continuousOn
      obtain ⟨s_star, hs_star, hMin⟩ :=
        isCompact_Icc.exists_isMinOn ⟨a, Set.left_mem_Icc.mpr (le_of_lt hab)⟩ hCont_h
      have hMin' : ∀ s ∈ Set.Icc a b, h s_star ≤ h s := isMinOn_iff.mp hMin
      have hb_lt_ha : h b < h a := by
        dsimp [h]
        linarith
      have hs_ne_a : s_star ≠ a := by
        intro hEq
        have := hMin' b (Set.right_mem_Icc.mpr (le_of_lt hab))
        rw [hEq] at this
        linarith
      have ha_lt_star : a < s_star := lt_of_le_of_ne hs_star.1 hs_ne_a.symm
      let S_bad : Set PolyCell3 := {H | H ∈ cellsOfTet₁ t₁ ∧ y s_star ∉ polyCellSet H}
      have hFin_bad : S_bad.Finite := (cellsOfTet₁ t₁).finite_toSet.subset (fun _ hH => hH.1)
      let Bad : Set ℝ := ⋃ H ∈ S_bad, {s : ℝ | y s ∈ polyCellSet H}
      have hClosed_Bad : IsClosed Bad := hFin_bad.isClosed_biUnion (fun H _ => hClosed_cell H)
      have hs_not_Bad : s_star ∉ Bad := by
        intro hIn
        rcases Set.mem_iUnion₂.mp hIn with ⟨H, hH_bad, hInH⟩
        exact hH_bad.2 hInH
      obtain ⟨δ, hδ_pos, hBall⟩ :=
        Metric.isOpen_iff.mp hClosed_Bad.isOpen_compl s_star hs_not_Bad
      let s' : ℝ := max a (s_star - δ / 2)
      have ha_le_s' : a ≤ s' := le_max_left _ _
      have hs'_lt_star : s' < s_star := max_lt ha_lt_star (by linarith)
      have hs'_mem_ab : s' ∈ Set.Icc a b := ⟨ha_le_s', le_trans (le_of_lt hs'_lt_star) hs_star.2⟩
      have hs'_dist : dist s' s_star < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs'_lt_star)]
        have : s_star - δ / 2 ≤ s' := le_max_right _ _
        linarith
      have hs'_not_Bad : s' ∉ Bad := hBall (Metric.mem_ball.mpr hs'_dist)
      have hPart_T : IsPolyCellPartition (polyCellSet (tetCell T)) (cellsOfTet₁ t₁) :=
        (hTet1_props t₁ ht₁).2.2.2.1
      have hys'_in_T : y s' ∈ polyCellSet (tetCell T) := (hRay s' (hSub_ab hs'_mem_ab)).2.1
      rw [hPart_T.2.2] at hys'_in_T
      rcases hys'_in_T with ⟨H, hH_tet, hys'_H⟩
      have hys_star_H : y s_star ∈ polyCellSet H := by
        by_contra hnot_H
        exact hs'_not_Bad (Set.mem_iUnion₂.mpr ⟨H, ⟨hH_tet, hnot_H⟩, hys'_H⟩)
      have hH_core : H ∈ cells_core := by
        rw [hCells_eq]
        exact List.mem_flatMap.mpr ⟨t₁, ht₁, hH_tet⟩
      obtain ⟨w_H, d_H, hAff_H⟩ := (hCell_props H hH_core).2.2.2.2.1
      have hg_star_lt1 : Ψ_K (y s_star) < 1 := hg_lt1 s_star hs_star
      have hSlope : (3 / 10 : ℝ) ≤ inner ℝ w_H (q₁ - q₀) :=
        (hTet1_props t₁ ht₁).2.2.2.2.2 H hH_tet ⟨y s_star, hys_star_H, hg_star_lt1⟩
          w_H d_H hAff_H q₀ hq₀_mem q₁ hq₁_mem
      have hy_diff : y s_star - y s' = (s_star - s') • (q₁ - q₀) := by
        dsimp [y]
        ext i
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hg_diff : g s_star - g s' = (s_star - s') * inner ℝ w_H (q₁ - q₀) := by
        dsimp [g]
        rw [hAff_H (y s_star) hys_star_H, hAff_H (y s') hys'_H]
        have hlin : (inner ℝ w_H (y s_star) + d_H) - (inner ℝ w_H (y s') + d_H) =
            inner ℝ w_H (y s_star - y s') := by
          rw [inner_sub_right]; ring
        rw [hlin, hy_diff, inner_smul_right]
      have hpos_step : 0 < s_star - s' := by linarith
      have hg_step : (3 / 10 : ℝ) * (s_star - s') ≤ g s_star - g s' := by
        rw [hg_diff]
        nlinarith
      have hh_min : h s_star ≤ h s' := hMin' s' hs'_mem_ab
      dsimp [h] at hh_min
      linarith
    have hNoTwo : ∀ s₁ s₂ : ℝ,
        s₁ ∈ Set.Icc (0 : ℝ) 1 → s₂ ∈ Set.Icc (0 : ℝ) 1 →
        s₁ < s₂ → g s₁ = c_slit → g s₂ = c_slit → False := by
      intro s₁ s₂ hs₁ hs₂ hs12 hg_s₁ hg_s₂
      let K_one : Set ℝ := Set.Icc s₁ s₂ ∩ g ⁻¹' {(1 : ℝ)}
      by_cases hNe : K_one.Nonempty
      · have hSub_12 : Set.Icc s₁ s₂ ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc hs₁.1 hs₂.2
        have hClosed_K1 : IsClosed K_one :=
          ContinuousOn.preimage_isClosed_of_isClosed (hCont_g.mono hSub_12)
            isClosed_Icc isClosed_singleton
        have hComp_K1 : IsCompact K_one :=
          IsCompact.of_isClosed_subset isCompact_Icc hClosed_K1 Set.inter_subset_left
        obtain ⟨s_last, hs_last_mem, hs_last_max⟩ :=
          hComp_K1.exists_isMaxOn hNe continuousOn_id
        have hs_last_le : ∀ s ∈ K_one, s ≤ s_last := isMaxOn_iff.mp hs_last_max
        have hg_last : g s_last = 1 := hs_last_mem.2
        have hs_last_ne_s2 : s_last ≠ s₂ := by
          intro hEq
          rw [hEq, hg_s₂] at hg_last
          linarith
        have hs_last_lt_s2 : s_last < s₂ := lt_of_le_of_ne hs_last_mem.1.2 hs_last_ne_s2
        have hSub_last2 : Set.Icc s_last s₂ ⊆ Set.Icc (0 : ℝ) 1 :=
          Set.Icc_subset_Icc (le_trans hs₁.1 hs_last_mem.1.1) hs₂.2
        have h34_mem : (3 / 4 : ℝ) ∈ Set.Icc (g s₂) (g s_last) := by
          rw [hg_s₂, hg_last]
          exact ⟨le_of_lt hc_slit_lt34, by norm_num⟩
        obtain ⟨s_a, hs_a_mem, hg_sa⟩ :=
          intermediate_value_Icc' (le_of_lt hs_last_lt_s2) (hCont_g.mono hSub_last2) h34_mem
        have hsa_ne_last : s_a ≠ s_last := by
          intro hEq
          rw [hEq, hg_last] at hg_sa
          norm_num at hg_sa
        have hsa_ne_s2 : s_a ≠ s₂ := by
          intro hEq
          rw [hEq, hg_s₂] at hg_sa
          linarith
        have hlast_lt_sa : s_last < s_a := lt_of_le_of_ne hs_a_mem.1 hsa_ne_last.symm
        have hsa_lt_s2 : s_a < s₂ := lt_of_le_of_ne hs_a_mem.2 hsa_ne_s2
        have hg_lt1_on : ∀ s ∈ Set.Icc s_a s₂, g s < 1 := by
          intro s hs
          have hs_01 : s ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨le_trans hs₁.1 (le_trans hs_last_mem.1.1 (le_trans (le_of_lt hlast_lt_sa) hs.1)),
             le_trans hs.2 hs₂.2⟩
          have hg_le1 : g s ≤ 1 := (hRay s hs_01).2.2
          have hg_ne1 : g s ≠ 1 := by
            intro hg1_eq
            have hs_K1 : s ∈ K_one :=
              ⟨⟨le_trans hs_last_mem.1.1 (le_trans (le_of_lt hlast_lt_sa) hs.1), hs.2⟩, hg1_eq⟩
            have := hs_last_le s hs_K1
            linarith [hs.1]
          exact lt_of_le_of_ne hg_le1 hg_ne1
        have hlt := hStrictBelow1 s_a s₂
          (le_trans hs₁.1 (le_trans hs_last_mem.1.1 (le_of_lt hlast_lt_sa)))
          hsa_lt_s2 hs₂.2 hg_lt1_on
        linarith
      · have hg_lt1_all : ∀ s ∈ Set.Icc s₁ s₂, g s < 1 := by
          intro s hs
          have hs_01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hs₁.1 hs.1, le_trans hs.2 hs₂.2⟩
          have hg_le1 : g s ≤ 1 := (hRay s hs_01).2.2
          have hg_ne1 : g s ≠ 1 := by
            intro hg1_eq
            exact hNe ⟨s, hs, hg1_eq⟩
          exact lt_of_le_of_ne hg_le1 hg_ne1
        have hlt := hStrictBelow1 s₁ s₂ hs₁.1 hs12 hs₂.2 hg_lt1_all
        linarith
    rcases hEx with ⟨s₀, hs₀_mem, hg_s₀⟩
    refine ⟨s₀, ⟨hs₀_mem, hg_s₀⟩, ?_⟩
    intro s ⟨hs_mem, hg_s⟩
    rcases lt_trichotomy s s₀ with hlt | heq | hgt
    · exact False.elim (hNoTwo s s₀ hs_mem hs₀_mem hlt hg_s hg_s₀)
    · exact heq
    · exact False.elim (hNoTwo s₀ s hs₀_mem hs_mem hgt hg_s₀ hg_s)
  
  
  
  have hCont_φinv : ContinuousOn g_inv F_core := hCont_ginv.mono hF_sub_W
  have hMaps_φinv : Set.MapsTo g_inv F_core (sd2BaryBase K₀ V_S₀) := by
    intro z hz
    have hzW : z ∈ W_core := hF_sub_W hz
    have hw_car : g_inv z ∈ K₁.carrier := hMaps_ginv hzW
    have hΨ_z : Ψ_K z = 0 := (hZero_Ψ z hzW).mpr hz
    have hf₂_bounds := hBounds_Ψ z hzW
    have hf₂_z : f₂_fn z = 0 := by linarith
    have hSum0 : ∑ u ∈ Finset.univ \ V_S₁, g_inv z u = 0 := by
      rw [← hf₂_bary (g_inv z) hw_car, hRight_ginv z hzW, hf₂_z]
    rcases hw_car with ⟨t₁, ht₁, hw_tet⟩
    rw [hBase_iff]
    refine ⟨⟨t₁, ht₁, hw_tet⟩, ?_⟩
    intro u hu_not
    have hu_mem : u ∈ Finset.univ \ V_S₁ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu_not⟩
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => hw_tet.1 v)).mp hSum0 u hu_mem
  have hLeft_φ : ∀ w₀ ∈ sd2BaryBase K₀ V_S₀, g_inv (K₁.geomMap w₀) = w₀ :=
    fun w₀ hw₀ => hLeft_ginv w₀ ((hBase_iff w₀).mp hw₀).1
  have hRight_φ : ∀ z ∈ F_core, K₁.geomMap (g_inv z) = z :=
    fun z hz => hRight_ginv z (hF_sub_W hz)
  have hAbs_sgn_slit : |sgn * c_slit| = c_slit := by
    rcases hSgn with rfl | rfl <;> simp [abs_of_pos hc_slit_pos]
  have hΨ_on_Y : ∀ y ∈ Y_sgn, Ψ_K y = c_slit := by
    intro y hy
    have habs := hAbs_bic y hy.1 hy.2.1
    rw [hy.2.2, hAbs_sgn_slit] at habs
    exact habs.symm
  have hY_sub_slit : Y_sgn ⊆ {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ c_slit} :=
    fun y hy => ⟨hy.1, le_of_eq (hΨ_on_Y y hy)⟩
  have hCont_π_Y : ContinuousOn π₀ Y_sgn := hCont_π.mono hY_sub_slit
  have hMaps_π_Y : Set.MapsTo π₀ Y_sgn F_core := hMaps_π.mono_left hY_sub_slit
  have hComp_Ysgn : IsCompact Y_sgn := by
    let W_34 : Set R3 := {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 3 / 4}
    have hClosed_W34 : IsClosed W_34 := by
      have hEq : W_34 = W_core ∩ Ψ_K ⁻¹' Set.Iic (3 / 4) := rfl
      rw [hEq]
      exact ContinuousOn.preimage_isClosed_of_isClosed hCont_Ψ hComp_W.isClosed isClosed_Iic
    have hClosed_Y : IsClosed Y_sgn := by
      have hEq : Y_sgn = W_34 ∩ Φ_bic ⁻¹' {sgn * c_slit} := by
        ext y
        exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
      rw [hEq]
      exact ContinuousOn.preimage_isClosed_of_isClosed hCont_bic hClosed_W34 isClosed_singleton
    exact IsCompact.of_isClosed_subset hComp_W hClosed_Y (fun _ hy => hy.1)
  have hf₂_Ioo : ∀ y ∈ Y_sgn, 0 < f₂_fn y ∧ f₂_fn y < 1 := by
    intro y hy
    have hB := hBounds_Ψ y hy.1
    have hΨ_eq := hΨ_on_Y y hy
    refine ⟨?_, by linarith⟩
    rcases lt_or_eq_of_le hB.1 with hpos | hzero
    · exact hpos
    · exfalso
      let w := g_inv y
      have hw_car : w ∈ K₁.carrier := hMaps_ginv hy.1
      have hSum0 : ∑ u ∈ Finset.univ \ V_S₁, w u = 0 := by
        rw [← hf₂_bary w hw_car, hRight_ginv y hy.1, ← hzero]
      rcases hw_car with ⟨t₁, ht₁, hw_tet⟩
      have hw_base : w ∈ sd2BaryBase K₀ V_S₀ := by
        rw [hBase_iff]
        refine ⟨⟨t₁, ht₁, hw_tet⟩, fun u hu => ?_⟩
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => hw_tet.1 v)).mp hSum0 u
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩)
      have hy_F : y ∈ F_core := by
        rw [← hRight_ginv y hy.1]
        exact (hBaseCover w hw_base).1
      have hΨ0 : Ψ_K y = 0 := (hZero_Ψ y hy.1).mpr hy_F
      linarith
  classical
  let L_sgn : Finset (Fin K₁.n) := Finset.univ.filter (fun u =>
    ((eV₁.symm u).1 ∩ V_S₀).Nonempty ∧ ¬ ((eV₁.symm u).1 ⊆ V_S₀) ∧
    sideOfSimp (eV₁.symm u).1 = sgn)
  have hLsgn_sub : L_sgn ⊆ Finset.univ \ V_S₁ := by
    intro u hu
    simp only [L_sgn, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun h => hu.2.1 ((hVS₁_mem u).mp h)⟩
  have hSheet_iff : ∀ x : Fin K₁.n → ℝ,
      x ∈ sd2BarySheet K₀ V_S₀ sideOfSimp sgn ↔
        x ∈ K₁.carrier ∧ ∑ u ∈ V_S₁, x u = 1 / 2 ∧ ∑ u ∈ L_sgn, x u = 1 / 2 := by
    intro x
    simp only [sd2BarySheet, K₁, eV₁, V_S₁, L_sgn, Set.mem_ofPred_eq]
  have hProj_eq : ∀ x : Fin K₁.n → ℝ,
      sd2BaryProj K₀ V_S₀ x = fun u => if u ∈ V_S₁ then 2 * x u else 0 := by
    intro x
    ext u
    simp [sd2BaryProj, K₁, eV₁, V_S₁]
  have hFiber_eq : ∀ x : Fin K₁.n → ℝ,
      sd2BaryFiber K₀ V_S₀ x = fun u => if u ∈ V_S₁ then 0 else 2 * x u := by
    intro x
    ext u
    simp [sd2BaryFiber, K₁, eV₁, V_S₁]
  let Γ_inv : R3 → (Fin K₁.n → ℝ) := fun y u =>
    if u ∈ V_S₁ then g_inv y u / (2 * (1 - f₂_fn y)) else g_inv y u / (2 * f₂_fn y)
  have hY_sub_W : Y_sgn ⊆ W_core := fun _ hy => hy.1
  have hCont_Γinv : ContinuousOn Γ_inv Y_sgn := by
    rw [continuousOn_pi]
    intro u
    have hgu : ContinuousOn (fun y => g_inv y u) Y_sgn :=
      (continuous_apply u).comp_continuousOn (hCont_ginv.mono hY_sub_W)
    have hf₂Y : ContinuousOn f₂_fn Y_sgn := hCont_f₂.mono hY_sub_W
    by_cases hu : u ∈ V_S₁
    · simp only [Γ_inv, hu, ↓reduceIte]
      exact hgu.div (continuousOn_const.mul (continuousOn_const.sub hf₂Y))
        (fun y hy => by linarith [(hf₂_Ioo y hy).2])
    · simp only [Γ_inv, hu, ↓reduceIte]
      exact hgu.div (continuousOn_const.mul hf₂Y)
        (fun y hy => by linarith [(hf₂_Ioo y hy).1])
  have hMaps_Γinv : Set.MapsTo Γ_inv Y_sgn (sd2BarySheet K₀ V_S₀ sideOfSimp sgn) := by
    intro y hy
    let w := g_inv y
    have hw_car : w ∈ K₁.carrier := hMaps_ginv hy.1
    have hgw : K₁.geomMap w = y := hRight_ginv y hy.1
    let t := f₂_fn y
    obtain ⟨ht0, ht1⟩ := hf₂_Ioo y hy
    have hSum_comp : ∑ u ∈ Finset.univ \ V_S₁, w u = t := by
      rw [← hf₂_bary w hw_car, hgw]
    rcases hw_car with ⟨t₁, ht₁, hw_tet⟩
    have hSum_VS1 : ∑ u ∈ V_S₁, w u = 1 - t := by
      have hs := Finset.sum_sdiff (Finset.subset_univ V_S₁) (f := w)
      rw [hSum_comp, hw_tet.2.1] at hs
      linarith
    have hΓ_VS1 : ∑ u ∈ V_S₁, Γ_inv y u = 1 / 2 := by
      have hcongr : ∑ u ∈ V_S₁, Γ_inv y u = ∑ u ∈ V_S₁, w u / (2 * (1 - t)) :=
        Finset.sum_congr rfl (fun u hu => by simp [Γ_inv, hu, w, t])
      rw [hcongr, ← Finset.sum_div, hSum_VS1]
      have hne : 1 - t ≠ 0 := by linarith
      field_simp
    have hΓ_comp : ∑ u ∈ Finset.univ \ V_S₁, Γ_inv y u = 1 / 2 := by
      have hcongr : ∑ u ∈ Finset.univ \ V_S₁, Γ_inv y u =
          ∑ u ∈ Finset.univ \ V_S₁, w u / (2 * t) :=
        Finset.sum_congr rfl (fun u hu => by
          have hu' : u ∉ V_S₁ := (Finset.mem_sdiff.mp hu).2
          simp [Γ_inv, hu', w, t])
      rw [hcongr, ← Finset.sum_div, hSum_comp]
      have hne : t ≠ 0 := by linarith
      field_simp
    have hΓ_tet : Γ_inv y ∈ simplexCarrier K₁.n (tetFinset t₁) := by
      refine ⟨?_, ?_, ?_⟩
      · intro u
        dsimp [Γ_inv]
        split_ifs
        · exact div_nonneg (hw_tet.1 u) (by linarith)
        · exact div_nonneg (hw_tet.1 u) (by linarith)
      · have hs := Finset.sum_sdiff (Finset.subset_univ V_S₁) (f := Γ_inv y)
        linarith
      · intro u hu
        have hw0 : w u = 0 := hw_tet.2.2 u hu
        dsimp [Γ_inv]
        split_ifs <;> simp [w, hw0]
    have hΓ_Lsgn : ∑ u ∈ L_sgn, Γ_inv y u = 1 / 2 := by
      rw [← hΓ_comp]
      refine Finset.sum_subset hLsgn_sub ?_
      intro u₁ hu₁_comp hu₁_notL
      by_contra hne0
      have hu₁_notV : u₁ ∉ V_S₁ := (Finset.mem_sdiff.mp hu₁_comp).2
      have hw_u₁_ne : w u₁ ≠ 0 := by
        intro hw0
        apply hne0
        simp [Γ_inv, hu₁_notV, w, hw0]
      have hw_u₁_pos : 0 < w u₁ := lt_of_le_of_ne (hw_tet.1 u₁) hw_u₁_ne.symm
      have hu₁_tet : u₁ ∈ tetFinset t₁ := by
        by_contra hnot
        exact hw_u₁_ne (hw_tet.2.2 u₁ hnot)
      obtain ⟨u₀, hu₀_V, hw_u₀_ne⟩ :=
        Finset.exists_ne_zero_of_sum_ne_zero (by linarith : ∑ u ∈ V_S₁, w u ≠ 0)
      have hu₀_tet : u₀ ∈ tetFinset t₁ := by
        by_contra hnot
        exact hw_u₀_ne (hw_tet.2.2 u₀ hnot)
      have hu₀_sub : (eV₁.symm u₀).1 ⊆ V_S₀ := (hVS₁_mem u₀).mp hu₀_V
      have hu₁_nsub : ¬ ((eV₁.symm u₁).1 ⊆ V_S₀) := fun h => hu₁_notV ((hVS₁_mem u₁).mpr h)
      have hSub01 : (eV₁.symm u₀).1 ⊆ (eV₁.symm u₁).1 := by
        rcases hChain_K₁ t₁ ht₁ u₀ hu₀_tet u₁ hu₁_tet with h1 | h2
        · exact h1
        · exact False.elim (hu₁_nsub (Finset.Subset.trans h2 hu₀_sub))
      have hη₀_ne : (eV₁.symm u₀).1.Nonempty := by
        rcases Finset.mem_biUnion.mp (eV₁.symm u₀).2 with ⟨_, _, hpow⟩
        exact Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hpow).1
      rcases hη₀_ne with ⟨v₀, hv₀⟩
      have hInter_ne : ((eV₁.symm u₁).1 ∩ V_S₀).Nonempty :=
        ⟨v₀, Finset.mem_inter.mpr ⟨hSub01 hv₀, hu₀_sub hv₀⟩⟩
      have hBic_eq := hBic_tet t₁ ht₁ w hw_tet (by rw [hgw]; exact hy.2.1)
        u₁ (Finset.mem_sdiff.mpr ⟨hu₁_tet, hu₁_notV⟩) hw_u₁_pos
      rw [hgw, hy.2.2, hΨ_on_Y y hy] at hBic_eq
      have hSide_eq : sideOfSimp (eV₁.symm u₁).1 = sgn :=
        (mul_left_inj' (ne_of_gt hc_slit_pos)).mp hBic_eq.symm
      exact hu₁_notL (Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, hInter_ne, hu₁_nsub, hSide_eq⟩)
    rw [hSheet_iff]
    exact ⟨⟨t₁, ht₁, hΓ_tet⟩, hΓ_VS1, hΓ_Lsgn⟩
  have hComm_π : ∀ y ∈ Y_sgn, π₀ y = K₁.geomMap (sd2BaryProj K₀ V_S₀ (Γ_inv y)) := by
    intro y hy
    let w := g_inv y
    have hw_car : w ∈ K₁.carrier := hMaps_ginv hy.1
    have hgw : K₁.geomMap w = y := hRight_ginv y hy.1
    have ht1 : f₂_fn (K₁.geomMap w) < 1 := by rw [hgw]; exact (hf₂_Ioo y hy).2
    have hπ := hπ_bary w hw_car ht1
    rw [hgw] at hπ
    rw [hπ]
    congr 1
    ext u
    rw [hProj_eq]
    by_cases hu : u ∈ V_S₁
    · simp only [hu, ↓reduceIte, Γ_inv, w]
      have hne : 1 - f₂_fn y ≠ 0 := by linarith [(hf₂_Ioo y hy).2]
      field_simp
    · simp [hu]
  
  have hSheetRay : ∀ x ∈ sd2BarySheet K₀ V_S₀ sideOfSimp sgn,
      let q₀ := K₁.geomMap (sd2BaryProj K₀ V_S₀ x)
      let q₁ := K₁.geomMap (sd2BaryFiber K₀ V_S₀ x)
      (∃ s ∈ Set.Ioo (0 : ℝ) 1, ∃ y ∈ Y_sgn, Γ_inv y = x ∧ f₂_fn y = s) ∧
      (∃! s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 ∧ Ψ_K ((1 - s) • q₀ + s • q₁) = c_slit) := by
    intro x hx
    obtain ⟨⟨t₁, ht₁, hx_tet⟩, hx_VS1, hx_Lsgn⟩ := (hSheet_iff x).mp hx
    have hx_comp : ∑ u ∈ Finset.univ \ V_S₁, x u = 1 / 2 := by
      have hs := Finset.sum_sdiff (Finset.subset_univ V_S₁) (f := x)
      rw [hx_VS1, hx_tet.2.1] at hs
      linarith
    have hx_out_Lsgn : ∀ u ∈ Finset.univ \ V_S₁, u ∉ L_sgn → x u = 0 := by
      have hs := Finset.sum_sdiff hLsgn_sub (f := x)
      rw [hx_Lsgn, hx_comp] at hs
      have h0 : ∑ u ∈ (Finset.univ \ V_S₁) \ L_sgn, x u = 0 := by linarith
      intro u hu_comp hu_notL
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => hx_tet.1 v)).mp h0 u
        (Finset.mem_sdiff.mpr ⟨hu_comp, hu_notL⟩)
    let w₀ := sd2BaryProj K₀ V_S₀ x
    let w₁ := sd2BaryFiber K₀ V_S₀ x
    have hw₀_simp : w₀ ∈ simplexCarrier K₁.n (tetFinset t₁ ∩ V_S₁) := by
      refine ⟨?_, ?_, ?_⟩
      · intro u; dsimp only [w₀]; rw [hProj_eq]; dsimp; split_ifs <;> linarith [hx_tet.1 u]
      · have heq : ∀ u : Fin K₁.n, w₀ u = if u ∈ V_S₁ then 2 * x u else 0 :=
          fun u => congrFun (hProj_eq x) u
        simp_rw [heq]
        rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum, hx_VS1]
        norm_num
      · intro u hu
        dsimp only [w₀]; rw [hProj_eq]; dsimp
        split_ifs with huV
        · have hu_ntet : u ∉ tetFinset t₁ := fun h => hu (Finset.mem_inter.mpr ⟨h, huV⟩)
          simp [hx_tet.2.2 u hu_ntet]
        · rfl
    have hw₁_simp : w₁ ∈ simplexCarrier K₁.n (tetFinset t₁ \ V_S₁) := by
      refine ⟨?_, ?_, ?_⟩
      · intro u; dsimp only [w₁]; rw [hFiber_eq]; dsimp; split_ifs <;> linarith [hx_tet.1 u]
      · have heq : ∀ u : Fin K₁.n, w₁ u = if u ∉ V_S₁ then 2 * x u else 0 := by
          intro u; dsimp only [w₁]; rw [hFiber_eq]; by_cases hu : u ∈ V_S₁ <;> simp [hu]
        have heq' : ∀ u : Fin K₁.n, w₁ u = if u ∈ Finset.univ \ V_S₁ then 2 * x u else 0 := by
          intro u; rw [heq]; simp
        simp_rw [heq']
        rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum, hx_comp]
        norm_num
      · intro u hu
        dsimp only [w₁]; rw [hFiber_eq]; dsimp
        split_ifs with huV
        · rfl
        · have hu_ntet : u ∉ tetFinset t₁ := fun h => hu (Finset.mem_sdiff.mpr ⟨h, huV⟩)
          simp [hx_tet.2.2 u hu_ntet]
    have hw₀_tet : w₀ ∈ simplexCarrier K₁.n (tetFinset t₁) :=
      ⟨hw₀_simp.1, hw₀_simp.2.1,
       fun u hu => hw₀_simp.2.2 u (fun h => hu (Finset.mem_inter.mp h).1)⟩
    have hw₁_tet : w₁ ∈ simplexCarrier K₁.n (tetFinset t₁) :=
      ⟨hw₁_simp.1, hw₁_simp.2.1,
       fun u hu => hw₁_simp.2.2 u (fun h => hu (Finset.mem_sdiff.mp h).1)⟩
    have hw₀_base : w₀ ∈ sd2BaryBase K₀ V_S₀ := by
      rw [hBase_iff]
      refine ⟨⟨t₁, ht₁, hw₀_tet⟩, fun u hu => ?_⟩
      dsimp only [w₀]; rw [hProj_eq]; simp [hu]
    let q₀ := K₁.geomMap w₀
    let q₁ := K₁.geomMap w₁
    have hq₀_F : q₀ ∈ F_core := (hBaseCover w₀ hw₀_base).1
    have hq₀_W : q₀ ∈ W_core := hF_sub_W hq₀_F
    have hΨ0 : Ψ_K q₀ = 0 := (hZero_Ψ q₀ hq₀_W).mpr hq₀_F
    have hq₁_W : q₁ ∈ W_core := hImg_K₁ ▸ ⟨w₁, ⟨t₁, ht₁, hw₁_tet⟩, rfl⟩
    have hf₂_q₁ : f₂_fn q₁ = 1 := by
      rw [hf₂_bary w₁ ⟨t₁, ht₁, hw₁_tet⟩]
      have hsub : ∑ u ∈ Finset.univ \ V_S₁, w₁ u = ∑ u : Fin K₁.n, w₁ u := by
        refine Finset.sum_subset (Finset.subset_univ _) (fun u _ hu => ?_)
        have huV : u ∈ V_S₁ := by
          by_contra hnot
          exact hu (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hnot⟩)
        dsimp only [w₁]; rw [hFiber_eq]; simp [huV]
      rw [hsub, hw₁_simp.2.1]
    have hΨ1 : Ψ_K q₁ = 1 := by
      have hB := hBounds_Ψ q₁ hq₁_W
      linarith
    have hRayProps : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (1 - s) • q₀ + s • q₁ ∈ W_core ∧
        (1 - s) • q₀ + s • q₁ ∈
          polyCellSet (tetCell (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)) ∧
        Ψ_K ((1 - s) • q₀ + s • q₁) ≤ 1 := by
      intro s hs
      let ws := (1 - s) • w₀ + s • w₁
      have hws_tet : ws ∈ simplexCarrier K₁.n (tetFinset t₁) :=
        hConv_simp K₁.n (tetFinset t₁) hw₀_tet hw₁_tet
          (by linarith [hs.2]) hs.1 (by ring)
      have hws_geom : K₁.geomMap ws = (1 - s) • q₀ + s • q₁ :=
        hGeom_lin K₁ (1 - s) s w₀ w₁
      have hW : (1 - s) • q₀ + s • q₁ ∈ W_core := by
        rw [← hws_geom, ← hImg_K₁]
        exact ⟨ws, ⟨t₁, ht₁, hws_tet⟩, rfl⟩
      have hCell : (1 - s) • q₀ + s • q₁ ∈
          polyCellSet (tetCell (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)) := by
        rw [← hws_geom]
        exact hTetCell_K₁ t₁ ht₁ ws hws_tet
      exact ⟨hW, hCell, (hBounds_Ψ _ hW).2.2⟩
    have hUniq := hRayUnique t₁ ht₁ q₀ q₁ ⟨w₀, hw₀_simp, rfl⟩ ⟨w₁, hw₁_simp, rfl⟩
      hΨ0 hΨ1 hRayProps
    refine ⟨?_, hUniq⟩
    obtain ⟨s_star, ⟨hs_mem, hΨ_star⟩, _⟩ := hUniq
    have hs_ne0 : s_star ≠ 0 := by
      intro h0; rw [h0] at hΨ_star; simp [hΨ0] at hΨ_star; linarith
    have hs_ne1 : s_star ≠ 1 := by
      intro h1; rw [h1] at hΨ_star; simp [hΨ1] at hΨ_star; linarith
    have hs_pos : 0 < s_star := lt_of_le_of_ne hs_mem.1 hs_ne0.symm
    have hs_lt1 : s_star < 1 := lt_of_le_of_ne hs_mem.2 hs_ne1
    let w_star := (1 - s_star) • w₀ + s_star • w₁
    have hw_star_tet : w_star ∈ simplexCarrier K₁.n (tetFinset t₁) :=
      hConv_simp K₁.n (tetFinset t₁) hw₀_tet hw₁_tet
        (by linarith) (le_of_lt hs_pos) (by ring)
    have hw_star_car : w_star ∈ K₁.carrier := ⟨t₁, ht₁, hw_star_tet⟩
    let y_star := K₁.geomMap w_star
    have hy_star_eq : y_star = (1 - s_star) • q₀ + s_star • q₁ :=
      hGeom_lin K₁ (1 - s_star) s_star w₀ w₁
    have hy_star_W : y_star ∈ W_core := by
      rw [hy_star_eq]; exact (hRayProps s_star hs_mem).1
    have hΨ_ystar : Ψ_K y_star = c_slit := by
      rw [hy_star_eq]; exact hΨ_star
    obtain ⟨u₁, _, hw₁_u₁_ne⟩ :=
      Finset.exists_ne_zero_of_sum_ne_zero (by rw [hw₁_simp.2.1]; norm_num : ∑ u : Fin K₁.n, w₁ u ≠ 0)
    have hu₁_sdiff : u₁ ∈ tetFinset t₁ \ V_S₁ := by
      by_contra hnot
      exact hw₁_u₁_ne (hw₁_simp.2.2 u₁ hnot)
    have hu₁_notV : u₁ ∉ V_S₁ := (Finset.mem_sdiff.mp hu₁_sdiff).2
    have hw₁_u₁_pos : 0 < w₁ u₁ := lt_of_le_of_ne (hw₁_simp.1 u₁) hw₁_u₁_ne.symm
    have hx_u₁_ne : x u₁ ≠ 0 := by
      intro hx0
      have : w₁ u₁ = 0 := by dsimp [w₁]; rw [hFiber_eq]; simp [hu₁_notV, hx0]
      linarith
    have hu₁_Lsgn : u₁ ∈ L_sgn := by
      by_contra hnotL
      exact hx_u₁_ne (hx_out_Lsgn u₁ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u₁, hu₁_notV⟩) hnotL)
    have hSide_u₁ : sideOfSimp (eV₁.symm u₁).1 = sgn :=
      (Finset.mem_filter.mp hu₁_Lsgn).2.2.2
    have hw_star_u₁ : 0 < w_star u₁ := by
      dsimp [w_star, w₀, w₁]
      rw [hProj_eq, hFiber_eq]
      simp only [hu₁_notV, ↓reduceIte, mul_zero, zero_add]
      have : w₁ u₁ = 2 * x u₁ := by dsimp [w₁]; rw [hFiber_eq]; simp [hu₁_notV]
      nlinarith
    have hBic_ystar : Φ_bic y_star = sgn * c_slit := by
      have hbic := hBic_tet t₁ ht₁ w_star hw_star_tet
        (by dsimp [y_star] at hΨ_ystar ⊢; linarith) u₁ hu₁_sdiff hw_star_u₁
      change Φ_bic y_star = _ at hbic
      rw [hbic, hSide_u₁, hΨ_ystar]
    have hy_star_Y : y_star ∈ Y_sgn :=
      ⟨hy_star_W, by linarith, hBic_ystar⟩
    have hf₂_ystar : f₂_fn y_star = s_star := by
      dsimp [y_star]
      rw [hf₂_bary w_star hw_star_car]
      have hcongr : ∑ u ∈ Finset.univ \ V_S₁, w_star u =
          ∑ u ∈ Finset.univ \ V_S₁, s_star * w₁ u := by
        refine Finset.sum_congr rfl (fun u hu => ?_)
        have hu' : u ∉ V_S₁ := (Finset.mem_sdiff.mp hu).2
        dsimp [w_star, w₀]
        rw [hProj_eq]
        simp [hu']
      rw [hcongr, ← Finset.mul_sum]
      have hsum1 : ∑ u ∈ Finset.univ \ V_S₁, w₁ u = 1 := by
        rw [← hf₂_bary w₁ ⟨t₁, ht₁, hw₁_tet⟩]
        exact hf₂_q₁
      rw [hsum1, mul_one]
    have hΓ_ystar : Γ_inv y_star = x := by
      have hginv_eq : g_inv y_star = w_star := hLeft_ginv w_star hw_star_car
      ext u
      dsimp [Γ_inv]
      rw [hginv_eq, hf₂_ystar]
      by_cases hu : u ∈ V_S₁
      · simp only [hu, ↓reduceIte]
        dsimp [w_star, w₀, w₁]
        rw [hProj_eq, hFiber_eq]
        simp only [hu, ↓reduceIte, mul_zero, add_zero]
        have hne : 1 - s_star ≠ 0 := by linarith
        field_simp
      · simp only [hu, ↓reduceIte]
        dsimp [w_star, w₀, w₁]
        rw [hProj_eq, hFiber_eq]
        simp only [hu, ↓reduceIte, mul_zero, zero_add]
        have hne : s_star ≠ 0 := by linarith
        field_simp
    exact ⟨s_star, ⟨hs_pos, hs_lt1⟩, y_star, hy_star_Y, hΓ_ystar, hf₂_ystar⟩
  have hRayRecon : ∀ y ∈ Y_sgn,
      y = (1 - f₂_fn y) • K₁.geomMap (sd2BaryProj K₀ V_S₀ (Γ_inv y)) +
            f₂_fn y • K₁.geomMap (sd2BaryFiber K₀ V_S₀ (Γ_inv y)) := by
    intro y hy
    obtain ⟨hs0, hs1⟩ := hf₂_Ioo y hy
    have hw_eq : g_inv y =
        (1 - f₂_fn y) • sd2BaryProj K₀ V_S₀ (Γ_inv y) +
          f₂_fn y • sd2BaryFiber K₀ V_S₀ (Γ_inv y) := by
      ext u
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hProj_eq, hFiber_eq]
      dsimp [Γ_inv]
      by_cases hu : u ∈ V_S₁
      · simp only [hu, ↓reduceIte, mul_zero, add_zero]
        have hne : 1 - f₂_fn y ≠ 0 := by linarith
        field_simp
      · simp only [hu, ↓reduceIte, mul_zero, zero_add]
        have hne : f₂_fn y ≠ 0 := by linarith
        field_simp
    calc y = K₁.geomMap (g_inv y) := (hRight_ginv y hy.1).symm
      _ = K₁.geomMap ((1 - f₂_fn y) • sd2BaryProj K₀ V_S₀ (Γ_inv y) +
            f₂_fn y • sd2BaryFiber K₀ V_S₀ (Γ_inv y)) := by rw [hw_eq]
      _ = (1 - f₂_fn y) • K₁.geomMap (sd2BaryProj K₀ V_S₀ (Γ_inv y)) +
            f₂_fn y • K₁.geomMap (sd2BaryFiber K₀ V_S₀ (Γ_inv y)) :=
          hGeom_lin K₁ _ _ _ _
  have hBij_Γ : Set.BijOn Γ_inv Y_sgn (sd2BarySheet K₀ V_S₀ sideOfSimp sgn) := by
    refine ⟨hMaps_Γinv, ?_, ?_⟩
    · intro y₁ hy₁ y₂ hy₂ hEq
      let x := Γ_inv y₁
      have hx : x ∈ sd2BarySheet K₀ V_S₀ sideOfSimp sgn := hMaps_Γinv hy₁
      obtain ⟨_, _, _, hUniq⟩ := hSheetRay x hx
      have hy₁_eq : y₁ = (1 - f₂_fn y₁) • K₁.geomMap (sd2BaryProj K₀ V_S₀ x) +
          f₂_fn y₁ • K₁.geomMap (sd2BaryFiber K₀ V_S₀ x) := hRayRecon y₁ hy₁
      have hy₂_eq : y₂ = (1 - f₂_fn y₂) • K₁.geomMap (sd2BaryProj K₀ V_S₀ x) +
          f₂_fn y₂ • K₁.geomMap (sd2BaryFiber K₀ V_S₀ x) := by
        simpa only [x, hEq] using hRayRecon y₂ hy₂
      have hs₁_sol : f₂_fn y₁ ∈ Set.Icc (0 : ℝ) 1 ∧
          Ψ_K ((1 - f₂_fn y₁) • K₁.geomMap (sd2BaryProj K₀ V_S₀ x) +
            f₂_fn y₁ • K₁.geomMap (sd2BaryFiber K₀ V_S₀ x)) = c_slit := by
        refine ⟨⟨le_of_lt (hf₂_Ioo y₁ hy₁).1, le_of_lt (hf₂_Ioo y₁ hy₁).2⟩, ?_⟩
        rw [← hy₁_eq]
        exact hΨ_on_Y y₁ hy₁
      have hs₂_sol : f₂_fn y₂ ∈ Set.Icc (0 : ℝ) 1 ∧
          Ψ_K ((1 - f₂_fn y₂) • K₁.geomMap (sd2BaryProj K₀ V_S₀ x) +
            f₂_fn y₂ • K₁.geomMap (sd2BaryFiber K₀ V_S₀ x)) = c_slit := by
        refine ⟨⟨le_of_lt (hf₂_Ioo y₂ hy₂).1, le_of_lt (hf₂_Ioo y₂ hy₂).2⟩, ?_⟩
        rw [← hy₂_eq]
        exact hΨ_on_Y y₂ hy₂
      have hs_eq : f₂_fn y₁ = f₂_fn y₂ :=
        (hUniq (f₂_fn y₁) hs₁_sol).trans (hUniq (f₂_fn y₂) hs₂_sol).symm
      rw [hy₁_eq, hy₂_eq, hs_eq]
    · intro x hx
      obtain ⟨⟨_, _, y, hy, hΓy, _⟩, _⟩ := hSheetRay x hx
      exact ⟨y, hy, hΓy⟩
  let e_Γ_eqv : ↥Y_sgn ≃ ↥(sd2BarySheet K₀ V_S₀ sideOfSimp sgn) := hBij_Γ.equiv
  have hCont_eΓ : Continuous e_Γ_eqv :=
    Continuous.subtype_mk (hCont_Γinv.comp_continuous continuous_subtype_val (fun y => y.2)) _
  have : CompactSpace ↥Y_sgn := isCompact_iff_compactSpace.mp hComp_Ysgn
  let e_Γ : ↥Y_sgn ≃ₜ ↥(sd2BarySheet K₀ V_S₀ sideOfSimp sgn) :=
    Continuous.homeoOfEquivCompactToT2 hCont_eΓ
  let Γ_fwd : (Fin K₁.n → ℝ) → R3 :=
    fun x => if hx : x ∈ sd2BarySheet K₀ V_S₀ sideOfSimp sgn then (e_Γ.symm ⟨x, hx⟩).1 else 0
  have hCont_Γfwd : ContinuousOn Γ_fwd (sd2BarySheet K₀ V_S₀ sideOfSimp sgn) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hDom : (sd2BarySheet K₀ V_S₀ sideOfSimp sgn).domRestrict Γ_fwd =
        fun x : ↥(sd2BarySheet K₀ V_S₀ sideOfSimp sgn) => (e_Γ.symm x).1 := by
      ext x i
      simp [Set.domRestrict, Γ_fwd, x.2]
    rw [hDom]
    exact continuous_subtype_val.comp e_Γ.symm.continuous
  have hMaps_Γfwd : Set.MapsTo Γ_fwd (sd2BarySheet K₀ V_S₀ sideOfSimp sgn) Y_sgn := by
    intro x hx
    simp only [Γ_fwd, hx, ↓reduceDIte]
    exact (e_Γ.symm ⟨x, hx⟩).2
  have hLeft_Γ : ∀ y ∈ Y_sgn, Γ_fwd (Γ_inv y) = y := by
    intro y hy
    have hx : Γ_inv y ∈ sd2BarySheet K₀ V_S₀ sideOfSimp sgn := hMaps_Γinv hy
    simp only [Γ_fwd, hx, ↓reduceDIte]
    exact congrArg Subtype.val (e_Γ.left_inv ⟨y, hy⟩)
  have hRight_Γ : ∀ x ∈ sd2BarySheet K₀ V_S₀ sideOfSimp sgn, Γ_inv (Γ_fwd x) = x := by
    intro x hx
    simp only [Γ_fwd, hx, ↓reduceDIte]
    exact congrArg Subtype.val (e_Γ.right_inv ⟨x, hx⟩)
  refine ⟨hTet4, hTriS₀, fun w₀ hw₀ => (hBaseCover w₀ hw₀).2, hCont_π_Y, hMaps_π_Y,
    g_inv, Γ_inv, Γ_fwd,
    hCont_φinv, hMaps_φinv, hLeft_φ, hRight_φ,
    hCont_Γinv, hMaps_Γinv, hCont_Γfwd, hMaps_Γfwd, hLeft_Γ, hRight_Γ, hComm_π⟩


theorem sd2_poset_charts_and_join_chains : ∀ (hCombDisk : CombDisk2SquareParamProp)
      (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
      (S₀ : List (Fin K₀.n × Fin K₀.n × Fin K₀.n))
      (sideOfSimp : Finset (Fin K₀.n) → ℝ) (sgn : ℝ),
      (sgn = 1 ∨ sgn = -1) →
      (K₀.tets ≠ [] ∧ ∀ t₀ ∈ K₀.tets, (tetFinset t₀).card = 4) →
      (∀ τ ∈ S₀,
        (dTriFinset τ).card = 3 ∧ dTriFinset τ ∈ combManSimps K₀ ∧ dTriFinset τ ⊆ V_S₀) →
      IsSd2PosetLinkBundle K₀ V_S₀ S₀ sideOfSimp sgn →
      IsSd2PosetParamAtlas K₀ V_S₀ S₀ sideOfSimp sgn :=
by
  intro hCombDisk K₀ V_S₀ S₀ sideOfSimp sgn _hSgn hTet4 hTriS₀ hPoset
  let K₁ : CombMan3 := combSd K₀
  let eV₁ : ↥(combManSimps K₀) ≃ Fin K₁.n := (combManSimps K₀).equivFin
  let simpOf : Fin K₁.n → Finset (Fin K₀.n) := fun u => (eV₁.symm u).1
  let V_S₁ : Finset (Fin K₁.n) :=
    @Finset.filter _ (fun u : Fin K₁.n => simpOf u ⊆ V_S₀) (Classical.decPred _) Finset.univ
  let L_sgn : Finset (Fin K₁.n) :=
    @Finset.filter _ (fun u : Fin K₁.n =>
      (simpOf u ∩ V_S₀).Nonempty ∧ ¬ (simpOf u ⊆ V_S₀) ∧ sideOfSimp (simpOf u) = sgn)
      (Classical.decPred _) Finset.univ

  have hMemTet4 : ∀ {m : ℕ} (a b c d x : Fin m),
      x ∈ tetFinset (a, b, c, d) ↔ x = a ∨ x = b ∨ x = c ∨ x = d := by
    intro m a b c d x
    simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]

  have hSimpMono : ∀ {m : ℕ} {s₁ s₂ : Finset (Fin m)},
      s₁ ⊆ s₂ → simplexCarrier m s₁ ⊆ simplexCarrier m s₂ := by
    intro m s₁ s₂ hsub w hw
    exact ⟨hw.1, hw.2.1, fun i hi => hw.2.2 i (fun hs1 => hi (hsub hs1))⟩

  have hMemCombSimps : ∀ s : Finset (Fin K₀.n),
      s ∈ combManSimps K₀ ↔ s.Nonempty ∧ ∃ t₀ ∈ K₀.tets, s ⊆ tetFinset t₀ := by
    intro s
    simp only [combManSimps, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_erase,
      Finset.mem_powerset, Finset.nonempty_iff_ne_empty]
    tauto

  have hSimpOf_mem : ∀ u : Fin K₁.n, simpOf u ∈ combManSimps K₀ :=
    fun u => (eV₁.symm u).2

  have hSimpOf_apply : ∀ (s : Finset (Fin K₀.n)) (hs : s ∈ combManSimps K₀),
      simpOf ((combManSimps K₀).equivFin ⟨s, hs⟩) = s :=
    fun s hs => congr_arg Subtype.val (eV₁.symm_apply_apply ⟨s, hs⟩)

  have hSimpOf_inj : Function.Injective simpOf :=
    Subtype.val_injective.comp eV₁.symm.injective

  have hEqVert : ∀ (u : Fin K₁.n) (s : Finset (Fin K₀.n)) (hs : s ∈ combManSimps K₀),
      simpOf u = s → (combManSimps K₀).equivFin ⟨s, hs⟩ = u := by
    intro u s hs hEq
    have hSub : (⟨s, hs⟩ : ↥(combManSimps K₀)) = eV₁.symm u := Subtype.ext hEq.symm
    change eV₁ ⟨s, hs⟩ = u
    rw [hSub, eV₁.apply_symm_apply]

  have hMemVS1 : ∀ u : Fin K₁.n, u ∈ V_S₁ ↔ simpOf u ⊆ V_S₀ := by
    intro u
    simp only [V_S₁, Finset.mem_filter, Finset.mem_univ, true_and]

  have hMemLsgn : ∀ u : Fin K₁.n, u ∈ L_sgn ↔
      (simpOf u ∩ V_S₀).Nonempty ∧ ¬ (simpOf u ⊆ V_S₀) ∧ sideOfSimp (simpOf u) = sgn := by
    intro u
    simp only [L_sgn, Finset.mem_filter, Finset.mem_univ, true_and]

  
  have hFlagComplete : ∀ (s₄ : Finset (Fin K₀.n)), s₄.card = 4 →
      ∀ (C : Finset (Finset (Fin K₀.n))),
        (∀ a ∈ C, a.Nonempty ∧ a ⊆ s₄) →
        (∀ a ∈ C, ∀ b ∈ C, a ⊆ b ∨ b ⊆ a) →
        ∃ s₁ s₂ s₃ : Finset (Fin K₀.n),
          IsCombFlag4 (s₁, s₂, s₃, s₄) ∧
          ∀ a ∈ C, a = s₁ ∨ a = s₂ ∨ a = s₃ ∨ a = s₄ := by
    intro s₄ hs₄ C hC_sub hC_chain
    have hExtend : ∀ (lo hi : Finset (Fin K₀.n)) (k : ℕ),
        lo ⊆ hi → lo.card ≤ k → k ≤ hi.card →
        ∃ mid : Finset (Fin K₀.n), lo ⊆ mid ∧ mid ⊆ hi ∧ mid.card = k := by
      intro lo hi k hlo_hi hlo_k hk_hi
      have hdiff : k - lo.card ≤ (hi \ lo).card := by
        have hcard_sdiff : (hi \ lo).card = hi.card - (lo ∩ hi).card := Finset.card_sdiff
        rw [Finset.inter_eq_left.mpr hlo_hi] at hcard_sdiff
        omega
      obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq hdiff
      refine ⟨lo ∪ A, Finset.subset_union_left,
        Finset.union_subset hlo_hi (hA_sub.trans Finset.sdiff_subset), ?_⟩
      have hdisj : Disjoint lo A :=
        Finset.disjoint_left.mpr fun x hxlo hxA => (Finset.mem_sdiff.mp (hA_sub hxA)).2 hxlo
      rw [Finset.card_union_of_disjoint hdisj, hA_card]
      omega
    have hCmp : ∀ a ∈ C, ∀ b ∈ C, a.card ≤ b.card → a ⊆ b := by
      intro a ha b hb hle
      rcases hC_chain a ha b hb with hab | hba
      · exact hab
      · rw [Finset.eq_of_subset_of_card_le hba hle]
    have hUnionBound : ∀ (k : ℕ) (hi : Finset (Fin K₀.n)),
        (∀ a ∈ C, a.card ≤ k → a ⊆ hi) →
        let U := (C.filter (fun a => a.card ≤ k)).biUnion id
        U ⊆ hi ∧ U.card ≤ k ∧ (∀ a ∈ C, a.card ≤ k → a ⊆ U) := by
      intro k hi hsub_hi U
      have hU_sub_hi : U ⊆ hi :=
        Finset.biUnion_subset.mpr fun a ha =>
          hsub_hi a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
      have hU_mem : ∀ a ∈ C, a.card ≤ k → a ⊆ U := fun a ha hk =>
        Finset.subset_biUnion_of_mem id (Finset.mem_filter.mpr ⟨ha, hk⟩)
      have hU_card : U.card ≤ k := by
        by_cases hne : (C.filter (fun a => a.card ≤ k)).Nonempty
        · obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image _ Finset.card hne
          have hU_sub_m : U ⊆ m :=
            Finset.biUnion_subset.mpr fun a ha =>
              hCmp a (Finset.mem_filter.mp ha).1 m (Finset.mem_filter.mp hm_mem).1 (hm_max a ha)
          exact le_trans (Finset.card_le_card hU_sub_m) (Finset.mem_filter.mp hm_mem).2
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          have hU_emp : U = ∅ := by simp [U, hne]
          rw [hU_emp, Finset.card_empty]
          exact Nat.zero_le k
      exact ⟨hU_sub_hi, hU_card, hU_mem⟩
    obtain ⟨hU3_hi, hU3_card, hU3_mem⟩ :=
      hUnionBound 3 s₄ (fun a ha _ => (hC_sub a ha).2)
    obtain ⟨s₃, hU3_s3, hs3_s4, hs3_card⟩ :=
      hExtend _ s₄ 3 hU3_hi hU3_card (by omega)
    obtain ⟨hU2_hi, hU2_card, hU2_mem⟩ :=
      hUnionBound 2 s₃ (fun a ha hk => (hU3_mem a ha (by omega)).trans hU3_s3)
    obtain ⟨s₂, hU2_s2, hs2_s3, hs2_card⟩ :=
      hExtend _ s₃ 2 hU2_hi hU2_card (by omega)
    obtain ⟨hU1_hi, hU1_card, hU1_mem⟩ :=
      hUnionBound 1 s₂ (fun a ha hk => (hU2_mem a ha (by omega)).trans hU2_s2)
    obtain ⟨s₁, hU1_s1, hs1_s2, hs1_card⟩ :=
      hExtend _ s₂ 1 hU1_hi hU1_card (by omega)
    refine ⟨s₁, s₂, s₃, ⟨hs1_card, hs2_card, hs3_card, hs₄, hs1_s2, hs2_s3, hs3_s4⟩, ?_⟩
    intro a ha
    have ha_pos : 1 ≤ a.card := Finset.card_pos.mpr (hC_sub a ha).1
    have ha_le4 : a.card ≤ 4 := hs₄ ▸ Finset.card_le_card (hC_sub a ha).2
    have hcases : a.card = 1 ∨ a.card = 2 ∨ a.card = 3 ∨ a.card = 4 := by omega
    rcases hcases with h1 | h2 | h3 | h4
    · left
      exact Finset.eq_of_subset_of_card_le ((hU1_mem a ha (by omega)).trans hU1_s1) (by omega)
    · right; left
      exact Finset.eq_of_subset_of_card_le ((hU2_mem a ha (by omega)).trans hU2_s2) (by omega)
    · right; right; left
      exact Finset.eq_of_subset_of_card_le ((hU3_mem a ha (by omega)).trans hU3_s3) (by omega)
    · right; right; right
      exact Finset.eq_of_subset_of_card_le (hC_sub a ha).2 (by omega)

  have hTet₁_iff : ∀ B : Finset (Fin K₁.n),
      (∃ t₁ ∈ K₁.tets, B ⊆ tetFinset t₁) ↔
      (∀ u ∈ B, ∀ v ∈ B, simpOf u ⊆ simpOf v ∨ simpOf v ⊆ simpOf u) := by
    intro B
    have hFlagCmp : ∀ {F : Finset (Fin K₀.n) × Finset (Fin K₀.n) ×
                           Finset (Fin K₀.n) × Finset (Fin K₀.n)},
        IsCombFlag4 F → ∀ a b : Finset (Fin K₀.n),
          (a = F.1 ∨ a = F.2.1 ∨ a = F.2.2.1 ∨ a = F.2.2.2) →
          (b = F.1 ∨ b = F.2.1 ∨ b = F.2.2.1 ∨ b = F.2.2.2) →
          a ⊆ b ∨ b ⊆ a := by
      intro F hFlag a b ha hb
      obtain ⟨_, _, _, _, h12, h23, h34⟩ := hFlag
      have h13 : F.1 ⊆ F.2.2.1 := h12.trans h23
      have h14 : F.1 ⊆ F.2.2.2 := h13.trans h34
      have h24 : F.2.1 ⊆ F.2.2.2 := h23.trans h34
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
      all_goals first | exact Or.inl Finset.Subset.rfl | exact Or.inl ‹_› | exact Or.inr ‹_›
    constructor
    · rintro ⟨t₁, ht₁, hB⟩
      rcases List.mem_map.mp ht₁ with ⟨⟨F, hF⟩, _, ht₁_eq⟩
      have hFlag : IsCombFlag4 F := by
        rcases Finset.mem_biUnion.mp hF with ⟨t₀, _, hFt⟩
        exact ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hFt).2
      have hMemB : ∀ w ∈ B,
          simpOf w = F.1 ∨ simpOf w = F.2.1 ∨ simpOf w = F.2.2.1 ∨ simpOf w = F.2.2.2 := by
        intro w hw
        have hw_tet : w ∈ tetFinset t₁ := hB hw
        rw [← ht₁_eq] at hw_tet
        dsimp only at hw_tet
        split_ifs at hw_tet <;> {
          rcases (hMemTet4 _ _ _ _ w).mp hw_tet with rfl | rfl | rfl | rfl
          all_goals
            rw [hSimpOf_apply]
            tauto
        }
      intro u hu v hv
      exact hFlagCmp hFlag (simpOf u) (simpOf v) (hMemB u hu) (hMemB v hv)
    · intro hChain
      have hExT₀ : ∃ t₀ ∈ K₀.tets, ∀ u ∈ B, simpOf u ⊆ tetFinset t₀ := by
        by_cases hB_ne : B.Nonempty
        · obtain ⟨u_max, hu_max_mem, hu_max⟩ :=
            Finset.exists_max_image B (fun u => (simpOf u).card) hB_ne
          obtain ⟨_, t₀, ht₀, hut₀⟩ := (hMemCombSimps (simpOf u_max)).mp (hSimpOf_mem u_max)
          refine ⟨t₀, ht₀, fun u hu => ?_⟩
          rcases hChain u hu u_max hu_max_mem with hle | hge
          · exact hle.trans hut₀
          · rw [← Finset.eq_of_subset_of_card_le hge (hu_max u hu)]
            exact hut₀
        · rw [Finset.not_nonempty_iff_eq_empty] at hB_ne
          obtain ⟨t₀, ht₀⟩ := List.exists_mem_of_ne_nil K₀.tets hTet4.1
          exact ⟨t₀, ht₀, by simp [hB_ne]⟩
      obtain ⟨t₀, ht₀, ht₀_sub⟩ := hExT₀
      let s₄ : Finset (Fin K₀.n) := tetFinset t₀
      have hs₄ : s₄.card = 4 := hTet4.2 t₀ ht₀
      let C : Finset (Finset (Fin K₀.n)) := B.image simpOf
      have hC_sub : ∀ a ∈ C, a.Nonempty ∧ a ⊆ s₄ := by
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
        exact ⟨((hMemCombSimps (simpOf u)).mp (hSimpOf_mem u)).1, ht₀_sub u hu⟩
      have hC_chain : ∀ a ∈ C, ∀ b ∈ C, a ⊆ b ∨ b ⊆ a := by
        intro a ha b hb
        rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨v, hv, rfl⟩
        exact hChain u hu v hv
      obtain ⟨s₁, s₂, s₃, hFlag, hC_mem⟩ := hFlagComplete s₄ hs₄ C hC_sub hC_chain
      have hF_mem : (s₁, s₂, s₃, s₄) ∈ K₀.tets.toFinset.biUnion (fun t =>
          @Finset.filter _ IsCombFlag4 (Classical.decPred _)
            ((tetFinset t).powerset ×ˢ
              ((tetFinset t).powerset ×ˢ ((tetFinset t).powerset ×ˢ {tetFinset t})))) := by
        refine Finset.mem_biUnion.mpr ⟨t₀, List.mem_toFinset.mpr ht₀, ?_⟩
        refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨?_, hFlag⟩
        obtain ⟨_, _, _, _, h12, h23, h34⟩ := hFlag
        simp only [Finset.mem_product, Finset.mem_powerset, Finset.mem_singleton]
        exact ⟨h12.trans (h23.trans h34), h23.trans h34, h34, rfl⟩
      refine ⟨_, List.mem_map_of_mem
        (Finset.mem_toList.mpr (Finset.mem_attach _ ⟨(s₁, s₂, s₃, s₄), hF_mem⟩)), ?_⟩
      intro u hu
      have hu4 := hC_mem (simpOf u) (Finset.mem_image_of_mem simpOf hu)
      dsimp only
      split_ifs <;> {
        refine (hMemTet4 _ _ _ _ u).mpr ?_
        rcases hu4 with h1 | h2 | h3 | h4
        · exact Or.inl (hEqVert u s₁ _ h1).symm
        · first
          | exact Or.inr (Or.inl (hEqVert u s₂ _ h2).symm)
          | exact Or.inr (Or.inr (Or.inl (hEqVert u s₂ _ h2).symm))
        · first
          | exact Or.inr (Or.inr (Or.inl (hEqVert u s₃ _ h3).symm))
          | exact Or.inr (Or.inl (hEqVert u s₃ _ h3).symm)
        · exact Or.inr (Or.inr (Or.inr (hEqVert u s₄ _ h4).symm))
      }

  have hCarrier_iff : ∀ w : Fin K₁.n → ℝ,
      w ∈ K₁.carrier ↔
        (∀ u : Fin K₁.n, 0 ≤ w u) ∧
        (∑ u : Fin K₁.n, w u = 1) ∧
        (∀ u v : Fin K₁.n, 0 < w u → 0 < w v → simpOf u ⊆ simpOf v ∨ simpOf v ⊆ simpOf u) := by
    intro w
    constructor
    · rintro ⟨t₁, ht₁, hnonneg, hsum, hzero⟩
      refine ⟨hnonneg, hsum, fun u v hu hv => ?_⟩
      have hu_mem : u ∈ tetFinset t₁ := by
        by_contra hnu
        linarith [hzero u hnu]
      have hv_mem : v ∈ tetFinset t₁ := by
        by_contra hnv
        linarith [hzero v hnv]
      exact (hTet₁_iff (tetFinset t₁)).mp ⟨t₁, ht₁, Finset.Subset.rfl⟩ u hu_mem v hv_mem
    · rintro ⟨hnonneg, hsum, hchain⟩
      let B : Finset (Fin K₁.n) :=
        @Finset.filter _ (fun u : Fin K₁.n => 0 < w u) (Classical.decPred _) Finset.univ
      have hB_chain : ∀ u ∈ B, ∀ v ∈ B, simpOf u ⊆ simpOf v ∨ simpOf v ⊆ simpOf u := by
        intro u hu v hv
        exact hchain u v
          ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hu).2
          ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hv).2
      obtain ⟨t₁, ht₁, hB_sub⟩ := (hTet₁_iff B).mpr hB_chain
      refine ⟨t₁, ht₁, hnonneg, hsum, fun u hnu => ?_⟩
      have hnotpos : ¬ (0 < w u) := fun hpos =>
        hnu (hB_sub ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
          ⟨Finset.mem_univ u, hpos⟩))
      linarith [hnonneg u]

  
  have hClosedSimp : ∀ s : Finset (Fin K₁.n), IsClosed (simplexCarrier K₁.n s) := by
    intro s
    have hEq : simplexCarrier K₁.n s =
        ((⋂ i : Fin K₁.n, {w : Fin K₁.n → ℝ | 0 ≤ w i}) ∩
         {w : Fin K₁.n → ℝ | ∑ i : Fin K₁.n, w i = 1}) ∩
        (⋂ i : Fin K₁.n, ⋂ (_ : i ∉ s), {w : Fin K₁.n → ℝ | w i = 0}) := by
      ext w
      simp only [simplexCarrier, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, and_assoc]
    rw [hEq]
    exact ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
        continuous_const)).inter
      (isClosed_iInter fun i =>
        isClosed_iInter fun _ => isClosed_eq (continuous_apply i) continuous_const)

  have hClosedCarrier : IsClosed K₁.carrier := by
    have hEq : K₁.carrier = ⋃ t₁ ∈ K₁.tets.toFinset, simplexCarrier K₁.n (tetFinset t₁) := by
      ext w
      simp only [CombMan3.carrier, Set.mem_ofPred_eq, Set.mem_iUnion, List.mem_toFinset,
        exists_prop]
    rw [hEq]
    exact K₁.tets.toFinset.finite_toSet.isClosed_biUnion fun t₁ _ => hClosedSimp (tetFinset t₁)

  have hClosedBase : IsClosed (sd2BaryBase K₀ V_S₀) := by
    have hEq : sd2BaryBase K₀ V_S₀ =
        K₁.carrier ∩
        (⋂ u : Fin K₁.n, ⋂ (_ : ¬ (simpOf u ⊆ V_S₀)), {w₀ : Fin K₁.n → ℝ | w₀ u = 0}) := by
      ext w₀
      simp only [sd2BaryBase, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    rw [hEq]
    exact hClosedCarrier.inter
      (isClosed_iInter fun u =>
        isClosed_iInter fun _ => isClosed_eq (continuous_apply u) continuous_const)

  have hSheet_iff : ∀ x : Fin K₁.n → ℝ,
      x ∈ sd2BarySheet K₀ V_S₀ sideOfSimp sgn ↔
        x ∈ K₁.carrier ∧ ∑ u ∈ V_S₁, x u = 1 / 2 ∧ ∑ u ∈ L_sgn, x u = 1 / 2 := by
    intro x
    dsimp only [sd2BarySheet, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨hc, h1, h2⟩ <;> refine ⟨hc, ?_, ?_⟩
    · rw [← h1]
      refine Finset.sum_congr (Finset.ext fun u => ?_) fun _ _ => rfl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hMemVS1]
      rfl
    · rw [← h2]
      refine Finset.sum_congr (Finset.ext fun u => ?_) fun _ _ => rfl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hMemLsgn]
      rfl
    · rw [← h1]
      refine Finset.sum_congr (Finset.ext fun u => ?_) fun _ _ => rfl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hMemVS1]
      rfl
    · rw [← h2]
      refine Finset.sum_congr (Finset.ext fun u => ?_) fun _ _ => rfl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hMemLsgn]
      rfl

  have hBase_iff : ∀ w₀ : Fin K₁.n → ℝ,
      w₀ ∈ sd2BaryBase K₀ V_S₀ ↔
        w₀ ∈ K₁.carrier ∧ ∀ u : Fin K₁.n, u ∉ V_S₁ → w₀ u = 0 := by
    intro w₀
    dsimp only [sd2BaryBase, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨hc, hvan⟩ <;> refine ⟨hc, fun u hu => hvan u fun hm => hu ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hMemVS1] at hm ⊢
      exact hm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hMemVS1] at hm ⊢
      exact hm

  have hProj_apply : ∀ (x : Fin K₁.n → ℝ) (u : Fin K₁.n),
      sd2BaryProj K₀ V_S₀ x u = if u ∈ V_S₁ then 2 * x u else 0 := by
    intro x u
    dsimp only [sd2BaryProj]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hMemVS1] at h1 h2
      exact h2 h1
    · exfalso
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hMemVS1] at h1 h2
      exact h1 h2
    · rfl

  have hFiber_apply : ∀ (x : Fin K₁.n → ℝ) (u : Fin K₁.n),
      sd2BaryFiber K₀ V_S₀ x u = if u ∈ V_S₁ then 0 else 2 * x u := by
    intro x u
    dsimp only [sd2BaryFiber]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hMemVS1] at h1 h2
      exact h2 h1
    · exfalso
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hMemVS1] at h1 h2
      exact h1 h2
    · rfl

  have hClosedSheet : IsClosed (sd2BarySheet K₀ V_S₀ sideOfSimp sgn) := by
    have hEq : sd2BarySheet K₀ V_S₀ sideOfSimp sgn =
        K₁.carrier ∩
        ({x : Fin K₁.n → ℝ | ∑ u ∈ V_S₁, x u = 1 / 2} ∩
         {x : Fin K₁.n → ℝ | ∑ u ∈ L_sgn, x u = 1 / 2}) := by
      ext x
      rw [hSheet_iff]
      rfl
    rw [hEq]
    exact hClosedCarrier.inter
      ((isClosed_eq (continuous_finsetSum V_S₁ fun u _ => continuous_apply u)
          continuous_const).inter
       (isClosed_eq (continuous_finsetSum L_sgn fun u _ => continuous_apply u)
          continuous_const))

  have hDisj_VL : Disjoint V_S₁ L_sgn := by
    refine Finset.disjoint_left.mpr fun u huV huL => ?_
    exact (hMemLsgn u).mp huL |>.2.1 ((hMemVS1 u).mp huV)

  have hSheetZeroOut : ∀ x ∈ sd2BarySheet K₀ V_S₀ sideOfSimp sgn,
      ∀ u : Fin K₁.n, u ∉ V_S₁ → u ∉ L_sgn → x u = 0 := by
    intro x hx u huV huL
    obtain ⟨hx_car, hsumV, hsumL⟩ := (hSheet_iff x).mp hx
    obtain ⟨hnonneg, hsum1, _⟩ := (hCarrier_iff x).mp hx_car
    have hsumVL : ∑ v ∈ V_S₁ ∪ L_sgn, x v = 1 := by
      rw [Finset.sum_union hDisj_VL, hsumV, hsumL]
      norm_num
    have huniv : (Finset.univ : Finset (Fin K₁.n)) =
        (V_S₁ ∪ L_sgn) ∪ (Finset.univ \ (V_S₁ ∪ L_sgn)) := by
      ext v
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]
      exact em _
    have hdisj_rem : Disjoint (V_S₁ ∪ L_sgn) (Finset.univ \ (V_S₁ ∪ L_sgn)) :=
      Finset.disjoint_sdiff
    have hsumRem : ∑ v ∈ Finset.univ \ (V_S₁ ∪ L_sgn), x v = 0 := by
      have htot : ∑ v : Fin K₁.n, x v =
          (∑ v ∈ V_S₁ ∪ L_sgn, x v) + (∑ v ∈ Finset.univ \ (V_S₁ ∪ L_sgn), x v) := by
        conv_lhs => rw [huniv]
        exact Finset.sum_union hdisj_rem
      linarith
    have hzeroRem := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hnonneg v).mp hsumRem
    exact hzeroRem u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u,
      fun hu_union => (Finset.mem_union.mp hu_union).elim huV huL⟩)

  have hSumSub : ∀ (s : Finset (Fin K₁.n)) (w : Fin K₁.n → ℝ),
      (∀ u : Fin K₁.n, u ∉ s → w u = 0) → ∑ u ∈ s, w u = ∑ u : Fin K₁.n, w u := by
    intro s w hzero
    exact Finset.sum_subset (Finset.subset_univ s) (fun u _ hnu => hzero u hnu)

  have hMapsProj : Set.MapsTo (sd2BaryProj K₀ V_S₀)
      (sd2BarySheet K₀ V_S₀ sideOfSimp sgn) (sd2BaryBase K₀ V_S₀) := by
    intro x hx
    obtain ⟨hx_car, hsumV, _⟩ := (hSheet_iff x).mp hx
    obtain ⟨hx_nonneg, _, hx_chain⟩ := (hCarrier_iff x).mp hx_car
    rw [hBase_iff]
    have hvanish : ∀ u : Fin K₁.n, u ∉ V_S₁ → sd2BaryProj K₀ V_S₀ x u = 0 := by
      intro u hu
      rw [hProj_apply, if_neg hu]
    refine ⟨(hCarrier_iff _).mpr ⟨?_, ?_, ?_⟩, hvanish⟩
    · intro u
      rw [hProj_apply]
      split_ifs
      · linarith [hx_nonneg u]
      · exact le_rfl
    · rw [← hSumSub V_S₁ _ hvanish]
      have hcongr : ∑ u ∈ V_S₁, sd2BaryProj K₀ V_S₀ x u = ∑ u ∈ V_S₁, 2 * x u := by
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [hProj_apply, if_pos hu]
      rw [hcongr, ← Finset.mul_sum, hsumV]
      norm_num
    · intro u v hu hv
      have hu_pos : 0 < x u := by
        rw [hProj_apply] at hu
        by_cases hm : u ∈ V_S₁
        · rw [if_pos hm] at hu; linarith
        · rw [if_neg hm] at hu; linarith
      have hv_pos : 0 < x v := by
        rw [hProj_apply] at hv
        by_cases hm : v ∈ V_S₁
        · rw [if_pos hm] at hv; linarith
        · rw [if_neg hm] at hv; linarith
      exact hx_chain u v hu_pos hv_pos

  have hStage1 : ∀ x ∈ sd2BarySheet K₀ V_S₀ sideOfSimp sgn,
      ∀ w₀' ∈ sd2BaryBase K₀ V_S₀,
      (∀ u : Fin K₁.n, 0 < w₀' u → 0 < sd2BaryProj K₀ V_S₀ x u) →
      ∀ σ ∈ Set.Icc (0 : ℝ) 1,
        (1 / 2 : ℝ) • ((1 - σ) • sd2BaryProj K₀ V_S₀ x + σ • w₀') +
          (1 / 2 : ℝ) • sd2BaryFiber K₀ V_S₀ x ∈
          sd2BarySheet K₀ V_S₀ sideOfSimp sgn := by
    intro x hx w₀' hw₀' hSupp σ hσ
    let w₀ := sd2BaryProj K₀ V_S₀ x
    let w₁ := sd2BaryFiber K₀ V_S₀ x
    let y : Fin K₁.n → ℝ := (1 / 2 : ℝ) • ((1 - σ) • w₀ + σ • w₀') + (1 / 2 : ℝ) • w₁
    have hw₀_base : w₀ ∈ sd2BaryBase K₀ V_S₀ := hMapsProj hx
    obtain ⟨hw₀_car, hw₀_van⟩ := (hBase_iff w₀).mp hw₀_base
    obtain ⟨hw₀_nonneg, hw₀_sum1, _⟩ := (hCarrier_iff w₀).mp hw₀_car
    obtain ⟨hw₀'_car, hw₀'_van⟩ := (hBase_iff w₀').mp hw₀'
    obtain ⟨hw₀'_nonneg, hw₀'_sum1, _⟩ := (hCarrier_iff w₀').mp hw₀'_car
    obtain ⟨hx_car, _, hsumL_x⟩ := (hSheet_iff x).mp hx
    obtain ⟨hx_nonneg, _, hx_chain⟩ := (hCarrier_iff x).mp hx_car
    have hy_in_V : ∀ u ∈ V_S₁, y u = (1 / 2 : ℝ) * ((1 - σ) * w₀ u + σ * w₀' u) := by
      intro u hu
      dsimp only [y, w₁]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hFiber_apply, if_pos hu]
      ring
    have hy_out_V : ∀ u : Fin K₁.n, u ∉ V_S₁ → y u = x u := by
      intro u hu
      dsimp only [y, w₀, w₁]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hProj_apply, hFiber_apply,
        if_neg hu, hw₀'_van u hu]
      ring
    have hy_nonneg : ∀ u : Fin K₁.n, 0 ≤ y u := by
      intro u
      by_cases hu : u ∈ V_S₁
      · rw [hy_in_V u hu]
        have h1 : 0 ≤ 1 - σ := by linarith [hσ.2]
        have h2 : 0 ≤ σ := hσ.1
        nlinarith [hw₀_nonneg u, hw₀'_nonneg u]
      · rw [hy_out_V u hu]
        exact hx_nonneg u
    have hy_supp_x : ∀ u : Fin K₁.n, 0 < y u → 0 < x u := by
      intro u hyu
      by_cases hu : u ∈ V_S₁
      · rw [hy_in_V u hu] at hyu
        have hpos_w₀ : 0 < w₀ u := by
          by_cases hw₀_pos : 0 < w₀ u
          · exact hw₀_pos
          · have hw₀'_pos : 0 < w₀' u := by
              by_contra hw₀'_le
              have h1 : 0 ≤ 1 - σ := by linarith [hσ.2]
              have h2 : 0 ≤ σ := hσ.1
              nlinarith
            exact hSupp u hw₀'_pos
        dsimp only [w₀] at hpos_w₀
        rw [hProj_apply, if_pos hu] at hpos_w₀
        linarith
      · rwa [hy_out_V u hu] at hyu
    have hy_sumV : ∑ u ∈ V_S₁, y u = 1 / 2 := by
      have hcongr : ∑ u ∈ V_S₁, y u =
          ∑ u ∈ V_S₁, ((1 / 2 : ℝ) * (1 - σ) * w₀ u + (1 / 2 : ℝ) * σ * w₀' u) := by
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [hy_in_V u hu]
        ring
      rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hSumSub V_S₁ w₀ hw₀_van, hSumSub V_S₁ w₀' hw₀'_van, hw₀_sum1, hw₀'_sum1]
      ring
    have hy_sumL : ∑ u ∈ L_sgn, y u = 1 / 2 := by
      have hcongr : ∑ u ∈ L_sgn, y u = ∑ u ∈ L_sgn, x u := by
        refine Finset.sum_congr rfl fun u huL => ?_
        exact hy_out_V u (Finset.disjoint_right.mp hDisj_VL huL)
      rw [hcongr, hsumL_x]
    have hy_vanish : ∀ u : Fin K₁.n, u ∉ V_S₁ ∪ L_sgn → y u = 0 := by
      intro u hu
      have huV : u ∉ V_S₁ := fun h => hu (Finset.mem_union_left _ h)
      have huL : u ∉ L_sgn := fun h => hu (Finset.mem_union_right _ h)
      rw [hy_out_V u huV]
      exact hSheetZeroOut x hx u huV huL
    have hy_sum1 : ∑ u : Fin K₁.n, y u = 1 := by
      rw [← hSumSub (V_S₁ ∪ L_sgn) y hy_vanish, Finset.sum_union hDisj_VL, hy_sumV, hy_sumL]
      norm_num
    exact (hSheet_iff y).mpr ⟨(hCarrier_iff y).mpr
      ⟨hy_nonneg, hy_sum1, fun u v hu hv => hx_chain u v (hy_supp_x u hu) (hy_supp_x v hv)⟩,
      hy_sumV, hy_sumL⟩

  
  have hEdgeChart : ∀ (e : Finset (Fin K₀.n)) (W_e : List (Fin K₁.n)),
      e.card = 2 →
      2 ≤ W_e.length →
      W_e.Nodup →
      (∀ u : Fin K₁.n, u ∈ W_e ↔ u ∈ sd2PosetVerts K₀ V_S₀ sideOfSimp sgn e) →
      (∀ β : Finset (Fin K₁.n), β.card = 2 →
        (β ∈ sd2PosetSimps K₀ V_S₀ sideOfSimp sgn e ↔
          ∃ (k : ℕ) (hk : k + 1 < W_e.length),
            β = {W_e[k]'(Nat.lt_of_succ_lt hk), W_e[k + 1]'hk})) →
      ∃ (α_e : ℝ → (Fin K₁.n → ℝ)) (α_e_inv : (Fin K₁.n → ℝ) → ℝ),
        ContinuousOn α_e (Set.Icc (0 : ℝ) 1) ∧
        ContinuousOn α_e_inv (sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn e) ∧
        Set.MapsTo α_e (Set.Icc (0 : ℝ) 1) (sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn e) ∧
        Set.MapsTo α_e_inv (sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn e) (Set.Icc (0 : ℝ) 1) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, α_e_inv (α_e s) = s) ∧
        (∀ w₁ ∈ sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn e, α_e (α_e_inv w₁) = w₁) := by
    intro e W_e he_card hLen hNodup hVerts hSimps2
    have hSegCover : ∀ w₁ : Fin K₁.n → ℝ,
        w₁ ∈ sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn e ↔
          ∃ (k : ℕ) (hk : k + 1 < W_e.length),
            w₁ ∈ simplexCarrier K₁.n {W_e[k]'(Nat.lt_of_succ_lt hk), W_e[k + 1]'hk} := by
      intro w₁
      constructor
      · rintro ⟨β, hβ_mem, hw₁_β⟩
        have hβ_unpack : β ≠ ∅ ∧ (∃ t₁ ∈ K₁.tets, β ⊆ tetFinset t₁) ∧
            β ⊆ sd2PosetVerts K₀ V_S₀ sideOfSimp sgn e := by
          dsimp only [sd2PosetSimps] at hβ_mem
          rcases Finset.mem_filter.mp hβ_mem with ⟨hbi, hsub_pv⟩
          rcases Finset.mem_biUnion.mp hbi with ⟨t₁, ht₁_fin, her⟩
          rcases Finset.mem_erase.mp her with ⟨hne, hpow⟩
          exact ⟨hne, ⟨t₁, List.mem_toFinset.mp ht₁_fin, Finset.mem_powerset.mp hpow⟩, hsub_pv⟩
        obtain ⟨hβ_ne, hβ_tet, hβ_pv⟩ := hβ_unpack
        have hβ_chain := (hTet₁_iff β).mp hβ_tet
        have hβ_pos : 1 ≤ β.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hβ_ne)
        have hβ_le2 : β.card ≤ 2 := by
          have hImgSub : β.image (fun u => (simpOf u).card) ⊆ ({3, 4} : Finset ℕ) := by
            intro c hc
            rcases Finset.mem_image.mp hc with ⟨u, hu, rfl⟩
            have hu_pv := hβ_pv hu
            dsimp only [sd2PosetVerts] at hu_pv
            have he_ssub : e ⊂ simpOf u := (Finset.mem_filter.mp hu_pv).2.1
            have hgt2 : 2 < (simpOf u).card := he_card ▸ Finset.card_lt_card he_ssub
            obtain ⟨_, t₀, ht₀, hut₀⟩ := (hMemCombSimps (simpOf u)).mp (hSimpOf_mem u)
            have hle4 : (simpOf u).card ≤ 4 :=
              hTet4.2 t₀ ht₀ ▸ Finset.card_le_card hut₀
            have h34 : (simpOf u).card = 3 ∨ (simpOf u).card = 4 := by omega
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact h34
          have hInjCard : Set.InjOn (fun u : Fin K₁.n => (simpOf u).card) ↑β := by
            intro u hu v hv hcard_eq
            dsimp only at hcard_eq
            have h_eq : simpOf u = simpOf v := by
              rcases hβ_chain u hu v hv with hsub | hsup
              · exact Finset.eq_of_subset_of_card_le hsub (by omega)
              · exact (Finset.eq_of_subset_of_card_le hsup (by omega)).symm
            exact hSimpOf_inj h_eq
          calc β.card = (β.image (fun u => (simpOf u).card)).card :=
                (Finset.card_image_of_injOn hInjCard).symm
            _ ≤ ({3, 4} : Finset ℕ).card := Finset.card_le_card hImgSub
            _ ≤ 2 := by decide
        have hcases : β.card = 1 ∨ β.card = 2 := by omega
        rcases hcases with h1 | h2
        · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h1
          have hu_pv : u ∈ sd2PosetVerts K₀ V_S₀ sideOfSimp sgn e :=
            hβ_pv (Finset.mem_singleton_self u)
          have hu_W : u ∈ W_e := (hVerts u).mpr hu_pv
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu_W
          by_cases hi1 : i + 1 < W_e.length
          · refine ⟨i, hi1, hSimpMono ?_ hw₁_β⟩
            intro x hx
            rw [Finset.mem_singleton.mp hx]
            exact Finset.mem_insert_self _ _
          · have hk : W_e.length - 2 + 1 < W_e.length := by omega
            have hidx : W_e.length - 2 + 1 = i := by omega
            subst hidx
            refine ⟨W_e.length - 2, hk, hSimpMono ?_ hw₁_β⟩
            intro x hx
            rw [Finset.mem_singleton.mp hx]
            simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
        · obtain ⟨k, hk, rfl⟩ := (hSimps2 β h2).mp hβ_mem
          exact ⟨k, hk, hw₁_β⟩
      · rintro ⟨k, hk, hw₁_seg⟩
        have hne : W_e[k]'(Nat.lt_of_succ_lt hk) ≠ W_e[k + 1]'hk := by
          intro hEq
          have hidx := (hNodup.getElem_inj_iff).mp hEq
          omega
        have hcard2 : ({W_e[k]'(Nat.lt_of_succ_lt hk), W_e[k + 1]'hk} : Finset (Fin K₁.n)).card = 2 :=
          Finset.card_pair hne
        exact ⟨_, (hSimps2 _ hcard2).mpr ⟨k, hk, rfl⟩, hw₁_seg⟩

    let L : ℕ := W_e.length - 1
    have hL_ge1 : 1 ≤ L := by omega
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hL_ne : (L : ℝ) ≠ 0 := ne_of_gt hL_pos
    let p : ℕ → (Fin K₁.n → ℝ) := fun k =>
      if hk : k < W_e.length then Pi.single (W_e[k]'hk) (1 : ℝ) else 0
    let α_e : ℝ → (Fin K₁.n → ℝ) := fun s =>
      p 0 + ∑ k ∈ Finset.range L,
        max (0 : ℝ) (min 1 ((L : ℝ) * s - (k : ℝ))) • (p (k + 1) - p k)
    let α_e_inv : (Fin K₁.n → ℝ) → ℝ := fun w₁ =>
      ∑ j : Fin W_e.length, ((j.val : ℝ) / (L : ℝ)) * w₁ (W_e[j.val]'j.isLt)

    have hCont_α : Continuous α_e := by
      refine continuous_const.add (continuous_finsetSum (Finset.range L) fun k _ => ?_)
      exact (continuous_const.max
        (continuous_const.min ((continuous_const.mul continuous_id).sub continuous_const))).smul
        continuous_const

    have hCont_inv : Continuous α_e_inv :=
      continuous_finsetSum Finset.univ fun j _ =>
        continuous_const.mul (continuous_apply (W_e[j.val]'j.isLt))

    have hSegEval : ∀ (m : ℕ), m < L → ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
        α_e (((m : ℝ) + ξ) / (L : ℝ)) = (1 - ξ) • p m + ξ • p (m + 1) := by
      intro m hm ξ hξ
      let s : ℝ := ((m : ℝ) + ξ) / (L : ℝ)
      have hLs : (L : ℝ) * s = (m : ℝ) + ξ := mul_div_cancel₀ _ hL_ne
      let g : ℕ → (Fin K₁.n → ℝ) := fun k =>
        max (0 : ℝ) (min 1 ((L : ℝ) * s - (k : ℝ))) • (p (k + 1) - p k)
      change p 0 + ∑ k ∈ Finset.range L, g k = (1 - ξ) • p m + ξ • p (m + 1)
      have hL_split : L = (m + 1) + (L - (m + 1)) := by omega
      rw [hL_split, Finset.sum_range_add]
      have hTail : ∑ i ∈ Finset.range (L - (m + 1)), g (m + 1 + i) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        dsimp only [g]
        have hle0 : (L : ℝ) * s - ((m + 1 + i : ℕ) : ℝ) ≤ 0 := by
          rw [hLs]; push_cast; linarith [hξ.2]
        have hmin : min (1 : ℝ) ((L : ℝ) * s - ((m + 1 + i : ℕ) : ℝ)) ≤ 0 :=
          le_trans (min_le_right _ _) hle0
        rw [max_eq_left hmin, zero_smul]
      rw [hTail, add_zero, Finset.sum_range_succ]
      have hMid : g m = ξ • (p (m + 1) - p m) := by
        dsimp only [g]
        have hdiff : (L : ℝ) * s - (m : ℝ) = ξ := by linarith
        rw [hdiff, min_eq_right hξ.2, max_eq_right hξ.1]
      have hHead : ∑ k ∈ Finset.range m, g k = p m - p 0 := by
        calc ∑ k ∈ Finset.range m, g k
            = ∑ k ∈ Finset.range m, (p (k + 1) - p k) := by
              refine Finset.sum_congr rfl fun k hk => ?_
              have hk_lt : k < m := Finset.mem_range.mp hk
              have hk_le : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hk_lt
              dsimp only [g]
              have hge1 : (1 : ℝ) ≤ (L : ℝ) * s - (k : ℝ) := by linarith [hξ.1]
              rw [min_eq_left hge1, max_eq_right zero_le_one, one_smul]
          _ = p m - p 0 := Finset.sum_range_sub p m
      rw [hHead, hMid]
      ext u
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring

    have hInvP : ∀ (k : ℕ) (hk : k < W_e.length), α_e_inv (p k) = (k : ℝ) / (L : ℝ) := by
      intro k hk
      dsimp only [α_e_inv, p]
      simp only [hk, ↓reduceDIte]
      rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin W_e.length)]
      · simp only [Pi.single_eq_same, mul_one]
      · intro j _ hj_ne
        have hne_val : W_e[j.val]'j.isLt ≠ W_e[k]'hk := fun hEq =>
          hj_ne (Fin.ext ((hNodup.getElem_inj_iff).mp hEq))
        rw [Pi.single_eq_of_ne hne_val, mul_zero]
      · intro hnotmem
        exact absurd (Finset.mem_univ _) hnotmem

    have hInvLin : ∀ (a b : ℝ) (u v : Fin K₁.n → ℝ),
        α_e_inv (a • u + b • v) = a * α_e_inv u + b * α_e_inv v := by
      intro a b u v
      dsimp only [α_e_inv]
      have hcongr : ∑ j : Fin W_e.length,
          ((j.val : ℝ) / (L : ℝ)) * (a • u + b • v) (W_e[j.val]'j.isLt) =
          ∑ j : Fin W_e.length,
            (a * (((j.val : ℝ) / (L : ℝ)) * u (W_e[j.val]'j.isLt)) +
             b * (((j.val : ℝ) / (L : ℝ)) * v (W_e[j.val]'j.isLt))) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

    have hInvSeg : ∀ (m : ℕ), m < L → ∀ ξ : ℝ,
        α_e_inv ((1 - ξ) • p m + ξ • p (m + 1)) = ((m : ℝ) + ξ) / (L : ℝ) := by
      intro m hm ξ
      have hm0 : m < W_e.length := by omega
      have hm1 : m + 1 < W_e.length := by omega
      rw [hInvLin, hInvP m hm0, hInvP (m + 1) hm1]
      push_cast
      ring

    have hMemSeg : ∀ (m : ℕ) (hm1 : m + 1 < W_e.length) (ξ : ℝ),
        ξ ∈ Set.Icc (0 : ℝ) 1 →
        (1 - ξ) • p m + ξ • p (m + 1) ∈
          simplexCarrier K₁.n {W_e[m]'(Nat.lt_of_succ_lt hm1), W_e[m + 1]'hm1} := by
      intro m hm1 ξ hξ
      have hm0 : m < W_e.length := Nat.lt_of_succ_lt hm1
      have hp0 : p m = Pi.single (W_e[m]'hm0) (1 : ℝ) := by simp only [p, hm0, ↓reduceDIte]
      have hp1 : p (m + 1) = Pi.single (W_e[m + 1]'hm1) (1 : ℝ) := by
        simp only [p, hm1, ↓reduceDIte]
      refine ⟨?_, ?_, ?_⟩
      · intro i
        rw [hp0, hp1]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        have h1 : 0 ≤ 1 - ξ := by linarith [hξ.2]
        have h2 : 0 ≤ ξ := hξ.1
        split_ifs <;> linarith
      · rw [hp0, hp1]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, Fintype.sum_pi_single']
        ring
      · intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rw [hp0, hp1]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_of_ne hi.1, Pi.single_eq_of_ne hi.2]
        ring

    have hSplitS : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ∃ (m : ℕ), m < L ∧ ∃ ξ ∈ Set.Icc (0 : ℝ) 1, s = ((m : ℝ) + ξ) / (L : ℝ) := by
      intro s hs
      by_cases hs1 : s = 1
      · refine ⟨L - 1, by omega, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
        rw [hs1]
        have hcast : ((L - 1 : ℕ) : ℝ) + 1 = (L : ℝ) := by exact_mod_cast Nat.sub_add_cancel hL_ge1
        rw [hcast, div_self hL_ne]
      · have hs_lt1 : s < 1 := lt_of_le_of_ne hs.2 hs1
        have hLs_nonneg : 0 ≤ (L : ℝ) * s := mul_nonneg (le_of_lt hL_pos) hs.1
        have hLs_lt : (L : ℝ) * s < (L : ℝ) := by nlinarith
        let z : ℤ := Int.floor ((L : ℝ) * s)
        have hz_nonneg : 0 ≤ z := Int.floor_nonneg.mpr hLs_nonneg
        have hz_lt : z < (L : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hLs_lt)
        let m : ℕ := z.toNat
        have hm_z : (m : ℤ) = z := Int.toNat_of_nonneg hz_nonneg
        have hm_lt : m < L := by omega
        have hm_r : (m : ℝ) = (z : ℝ) := by exact_mod_cast hm_z
        let ξ : ℝ := (L : ℝ) * s - (m : ℝ)
        have hξ0 : 0 ≤ ξ := by
          dsimp only [ξ]; rw [hm_r]; linarith [Int.floor_le ((L : ℝ) * s)]
        have hξ1 : ξ ≤ 1 := by
          dsimp only [ξ]; rw [hm_r]; linarith [Int.lt_floor_add_one ((L : ℝ) * s)]
        refine ⟨m, hm_lt, ξ, ⟨hξ0, hξ1⟩, ?_⟩
        dsimp only [ξ]
        rw [add_sub_cancel, mul_div_cancel_left₀ s hL_ne]

    refine ⟨α_e, α_e_inv, hCont_α.continuousOn, hCont_inv.continuousOn, ?_, ?_, ?_, ?_⟩
    · intro s hs
      obtain ⟨m, hm, ξ, hξ, rfl⟩ := hSplitS s hs
      rw [hSegEval m hm ξ hξ]
      have hm1 : m + 1 < W_e.length := by omega
      exact (hSegCover _).mpr ⟨m, hm1, hMemSeg m hm1 ξ hξ⟩
    · intro w₁ hw₁
      obtain ⟨m, hm1, hw₁_seg⟩ := (hSegCover w₁).mp hw₁
      have hm : m < L := by omega
      have hm0 : m < W_e.length := Nat.lt_of_succ_lt hm1
      have hne : W_e[m]'hm0 ≠ W_e[m + 1]'hm1 := fun hEq => by
        have hidx := (hNodup.getElem_inj_iff).mp hEq
        omega
      let ξ : ℝ := w₁ (W_e[m + 1]'hm1)
      have hsum_pair : w₁ (W_e[m]'hm0) + ξ = 1 := by
        calc w₁ (W_e[m]'hm0) + ξ
            = ∑ u ∈ ({W_e[m]'hm0, W_e[m + 1]'hm1} : Finset (Fin K₁.n)), w₁ u :=
              (Finset.sum_pair hne).symm
          _ = ∑ u : Fin K₁.n, w₁ u := hSumSub _ w₁ hw₁_seg.2.2
          _ = 1 := hw₁_seg.2.1
      have hξ0 : 0 ≤ ξ := hw₁_seg.1 _
      have hξ1 : ξ ≤ 1 := by linarith [hw₁_seg.1 (W_e[m]'hm0)]
      have hw₁_eq : w₁ = (1 - ξ) • p m + ξ • p (m + 1) := by
        ext u
        have hp0 : p m = Pi.single (W_e[m]'hm0) (1 : ℝ) := by simp only [p, hm0, ↓reduceDIte]
        have hp1 : p (m + 1) = Pi.single (W_e[m + 1]'hm1) (1 : ℝ) := by
          simp only [p, hm1, ↓reduceDIte]
        rw [hp0, hp1]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases hu0 : u = W_e[m]'hm0
        · subst hu0
          rw [if_pos rfl, if_neg hne]
          linarith
        · by_cases hu1 : u = W_e[m + 1]'hm1
          · subst hu1
            rw [if_neg hne.symm, if_pos rfl]
            ring
          · rw [if_neg hu0, if_neg hu1]
            have hnotmem : u ∉ ({W_e[m]'hm0, W_e[m + 1]'hm1} : Finset (Fin K₁.n)) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hu0, hu1⟩
            rw [hw₁_seg.2.2 u hnotmem]
            ring
      rw [hw₁_eq, hInvSeg m hm ξ]
      have hm_le : (m : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast hm
      have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      exact ⟨div_nonneg (by linarith) (le_of_lt hL_pos),
        (div_le_one hL_pos).mpr (by linarith)⟩
    · intro s hs
      obtain ⟨m, hm, ξ, hξ, rfl⟩ := hSplitS s hs
      rw [hSegEval m hm ξ hξ, hInvSeg m hm ξ]
    · intro w₁ hw₁
      obtain ⟨m, hm1, hw₁_seg⟩ := (hSegCover w₁).mp hw₁
      have hm : m < L := by omega
      have hm0 : m < W_e.length := Nat.lt_of_succ_lt hm1
      have hne : W_e[m]'hm0 ≠ W_e[m + 1]'hm1 := fun hEq => by
        have hidx := (hNodup.getElem_inj_iff).mp hEq
        omega
      let ξ : ℝ := w₁ (W_e[m + 1]'hm1)
      have hsum_pair : w₁ (W_e[m]'hm0) + ξ = 1 := by
        calc w₁ (W_e[m]'hm0) + ξ
            = ∑ u ∈ ({W_e[m]'hm0, W_e[m + 1]'hm1} : Finset (Fin K₁.n)), w₁ u :=
              (Finset.sum_pair hne).symm
          _ = ∑ u : Fin K₁.n, w₁ u := hSumSub _ w₁ hw₁_seg.2.2
          _ = 1 := hw₁_seg.2.1
      have hξ : ξ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨hw₁_seg.1 _, by linarith [hw₁_seg.1 (W_e[m]'hm0)]⟩
      have hw₁_eq : w₁ = (1 - ξ) • p m + ξ • p (m + 1) := by
        ext u
        have hp0 : p m = Pi.single (W_e[m]'hm0) (1 : ℝ) := by simp only [p, hm0, ↓reduceDIte]
        have hp1 : p (m + 1) = Pi.single (W_e[m + 1]'hm1) (1 : ℝ) := by
          simp only [p, hm1, ↓reduceDIte]
        rw [hp0, hp1]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases hu0 : u = W_e[m]'hm0
        · subst hu0; rw [if_pos rfl, if_neg hne]; linarith
        · by_cases hu1 : u = W_e[m + 1]'hm1
          · subst hu1; rw [if_neg hne.symm, if_pos rfl]; ring
          · rw [if_neg hu0, if_neg hu1]
            have hnotmem : u ∉ ({W_e[m]'hm0, W_e[m + 1]'hm1} : Finset (Fin K₁.n)) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hu0, hu1⟩
            rw [hw₁_seg.2.2 u hnotmem]; ring
      rw [hw₁_eq, hInvSeg m hm ξ, hSegEval m hm ξ hξ]

  
  have hInvertSq : ∀ (Y : Set (Fin K₁.n → ℝ)) (Φ : ℝ × ℝ → (Fin K₁.n → ℝ)),
      ContinuousOn Φ (closedSquare2 1) →
      Set.InjOn Φ (closedSquare2 1) →
      Φ '' (closedSquare2 1) = Y →
      ∃ Φ_inv : (Fin K₁.n → ℝ) → ℝ × ℝ,
        ContinuousOn Φ_inv Y ∧
        Set.MapsTo Φ_inv Y (closedSquare2 1) ∧
        (∀ q ∈ closedSquare2 1, Φ_inv (Φ q) = q) ∧
        (∀ w₁ ∈ Y, Φ (Φ_inv w₁) = w₁) := by
    intro Y Φ hCont hInj hImg
    classical
    have hSqEq : closedSquare2 1 = Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
      ext ⟨x, y⟩
      simp only [closedSquare2, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, abs_le]
    have hCompSq : IsCompact (closedSquare2 1) := by
      rw [hSqEq]
      exact isCompact_Icc.prod isCompact_Icc
    have : CompactSpace ↥(closedSquare2 1) := isCompact_iff_compactSpace.mp hCompSq
    have hBij : Set.BijOn Φ (closedSquare2 1) Y :=
      ⟨by rw [← hImg]; exact Set.mapsTo_image Φ (closedSquare2 1),
       hInj,
       by rw [← hImg]; exact Set.surjOn_image Φ (closedSquare2 1)⟩
    let e_sq : ↥(closedSquare2 1) ≃ ↥Y := hBij.equiv
    have hCont_esq : Continuous e_sq := by
      refine Continuous.subtype_mk ?_ (fun q => hBij.mapsTo q.2)
      exact hCont.comp_continuous continuous_subtype_val (fun q => q.2)
    let hHomeo : ↥(closedSquare2 1) ≃ₜ ↥Y := hCont_esq.homeoOfEquivCompactToT2
    let Φ_inv : (Fin K₁.n → ℝ) → ℝ × ℝ := fun w₁ =>
      if hw : w₁ ∈ Y then (hHomeo.symm ⟨w₁, hw⟩).1 else (0, 0)
    refine ⟨Φ_inv, ?_, ?_, ?_, ?_⟩
    · refine continuousOn_iff_continuous_domRestrict.mpr ?_
      have hEq : Y.domRestrict Φ_inv = fun y : ↥Y => (hHomeo.symm y).1 := by
        funext y
        simp only [Set.domRestrict, Φ_inv, y.2, ↓reduceDIte]
      rw [hEq]
      exact continuous_subtype_val.comp hHomeo.symm.continuous
    · intro w₁ hw₁
      simp only [Φ_inv, hw₁, ↓reduceDIte]
      exact (hHomeo.symm ⟨w₁, hw₁⟩).2
    · intro q hq
      have hqY : Φ q ∈ Y := hBij.mapsTo hq
      simp only [Φ_inv, hqY, ↓reduceDIte]
      have hApp : (⟨Φ q, hqY⟩ : ↥Y) = hHomeo ⟨q, hq⟩ := rfl
      rw [hApp, hHomeo.symm_apply_apply]
    · intro w₁ hw₁
      simp only [Φ_inv, hw₁, ↓reduceDIte]
      exact congr_arg Subtype.val (hHomeo.apply_symm_apply ⟨w₁, hw₁⟩)

  
  have hPosetMono : ∀ {σ₁ σ₂ : Finset (Fin K₀.n)},
      σ₁ ⊆ σ₂ →
      sd2PosetVerts K₀ V_S₀ sideOfSimp sgn σ₂ ⊆ sd2PosetVerts K₀ V_S₀ sideOfSimp sgn σ₁ ∧
      sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn σ₂ ⊆ sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn σ₁ := by
    intro σ₁ σ₂ hsub
    have hpv : sd2PosetVerts K₀ V_S₀ sideOfSimp sgn σ₂ ⊆
        sd2PosetVerts K₀ V_S₀ sideOfSimp sgn σ₁ := by
      intro u hu
      dsimp only [sd2PosetVerts] at hu ⊢
      rcases Finset.mem_filter.mp hu with ⟨_, hssub, hnV, hside⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ u, Finset.ssubset_of_subset_of_ssubset hsub hssub, hnV, hside⟩
    refine ⟨hpv, ?_⟩
    rintro w₁ ⟨β, hβ, hw₁_β⟩
    refine ⟨β, ?_, hw₁_β⟩
    dsimp only [sd2PosetSimps] at hβ ⊢
    rcases Finset.mem_filter.mp hβ with ⟨hbi, hβ_sub⟩
    exact Finset.mem_filter.mpr ⟨hbi, hβ_sub.trans hpv⟩

  have hFwdJoin : ∀ (σ : Finset (Fin K₀.n)) (F_b : Finset (Fin K₁.n)),
      σ ∈ combManSimps K₀ →
      σ ⊆ V_S₀ →
      (∀ u ∈ F_b, ∀ u' ∈ F_b, simpOf u ⊆ simpOf u' ∨ simpOf u' ⊆ simpOf u) →
      (∀ u ∈ F_b, simpOf u ⊆ σ) →
      ∀ w₀ ∈ simplexCarrier K₁.n F_b,
      ∀ w₁ ∈ sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn σ,
        w₀ ∈ sd2BaryBase K₀ V_S₀ ∧
        (1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w₁ ∈ sd2BarySheet K₀ V_S₀ sideOfSimp sgn := by
    intro σ F_b hσ_simp hσ_V hFb_chain hFb_sub w₀ hw₀ w₁ ⟨β, hβ_mem, hw₁⟩
    have hFb_VS1 : F_b ⊆ V_S₁ := fun u hu =>
      (hMemVS1 u).mpr ((hFb_sub u hu).trans hσ_V)
    obtain ⟨t₁_b, ht₁_b, hFb_tet⟩ := (hTet₁_iff F_b).mpr hFb_chain
    have hw₀_car : w₀ ∈ K₁.carrier := ⟨t₁_b, ht₁_b, hSimpMono hFb_tet hw₀⟩
    have hw₀_van : ∀ u : Fin K₁.n, u ∉ V_S₁ → w₀ u = 0 :=
      fun u hnu => hw₀.2.2 u (fun huF => hnu (hFb_VS1 huF))
    have hw₀_base : w₀ ∈ sd2BaryBase K₀ V_S₀ := (hBase_iff w₀).mpr ⟨hw₀_car, hw₀_van⟩
    have hβ_unpack : (∃ t₁ ∈ K₁.tets, β ⊆ tetFinset t₁) ∧
        β ⊆ sd2PosetVerts K₀ V_S₀ sideOfSimp sgn σ := by
      dsimp only [sd2PosetSimps] at hβ_mem
      rcases Finset.mem_filter.mp hβ_mem with ⟨hbi, hsub_pv⟩
      rcases Finset.mem_biUnion.mp hbi with ⟨t₁, ht₁_fin, her⟩
      exact ⟨⟨t₁, List.mem_toFinset.mp ht₁_fin,
        Finset.mem_powerset.mp (Finset.mem_erase.mp her).2⟩, hsub_pv⟩
    obtain ⟨hβ_tet, hβ_pv⟩ := hβ_unpack
    have hβ_chain := (hTet₁_iff β).mp hβ_tet
    have hσ_ne : σ.Nonempty := ((hMemCombSimps σ).mp hσ_simp).1
    have hβ_Lsgn : β ⊆ L_sgn := by
      intro u₁ hu₁
      have hpv := hβ_pv hu₁
      dsimp only [sd2PosetVerts] at hpv
      rcases Finset.mem_filter.mp hpv with ⟨_, hssub, hnV, hside⟩
      obtain ⟨x₀, hx₀⟩ := hσ_ne
      have hinter : (simpOf u₁ ∩ V_S₀).Nonempty :=
        ⟨x₀, Finset.mem_inter.mpr ⟨hssub.1 hx₀, hσ_V hx₀⟩⟩
      exact (hMemLsgn u₁).mpr ⟨hinter, hnV, hside⟩
    have hUnionChain : ∀ a ∈ F_b ∪ β, ∀ b ∈ F_b ∪ β,
        simpOf a ⊆ simpOf b ∨ simpOf b ⊆ simpOf a := by
      intro a ha b hb
      rcases Finset.mem_union.mp ha with haF | haB <;>
        rcases Finset.mem_union.mp hb with hbF | hbB
      · exact hFb_chain a haF b hbF
      · have hpv := hβ_pv hbB
        dsimp only [sd2PosetVerts] at hpv
        exact Or.inl ((hFb_sub a haF).trans (Finset.mem_filter.mp hpv).2.1.1)
      · have hpv := hβ_pv haB
        dsimp only [sd2PosetVerts] at hpv
        exact Or.inr ((hFb_sub b hbF).trans (Finset.mem_filter.mp hpv).2.1.1)
      · exact hβ_chain a haB b hbB
    let z : Fin K₁.n → ℝ := (1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w₁
    have hz_nonneg : ∀ u : Fin K₁.n, 0 ≤ z u := by
      intro u
      dsimp only [z]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [hw₀.1 u, hw₁.1 u]
    have hz_sum1 : ∑ u : Fin K₁.n, z u = 1 := by
      have hw₁_sum : ∑ u : Fin K₁.n, w₁ u = 1 := hw₁.2.1
      dsimp only [z]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hw₀.2.1, hw₁_sum]
      norm_num
    have hz_supp : ∀ u : Fin K₁.n, 0 < z u → u ∈ F_b ∪ β := by
      intro u hzu
      by_contra hnot
      simp only [Finset.mem_union, not_or] at hnot
      dsimp only [z] at hzu
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hw₀.2.2 u hnot.1, hw₁.2.2 u hnot.2] at hzu
      linarith
    have hz_sumV : ∑ u ∈ V_S₁, z u = 1 / 2 := by
      have hcongr : ∑ u ∈ V_S₁, z u = ∑ u ∈ V_S₁, (1 / 2 : ℝ) * w₀ u := by
        refine Finset.sum_congr rfl fun u huV => ?_
        have hnuB : u ∉ β := fun huB =>
          Finset.disjoint_left.mp hDisj_VL huV (hβ_Lsgn huB)
        dsimp only [z]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw₁.2.2 u hnuB]
        ring
      rw [hcongr, ← Finset.mul_sum, hSumSub V_S₁ w₀ hw₀_van, hw₀.2.1]
      norm_num
    have hz_sumL : ∑ u ∈ L_sgn, z u = 1 / 2 := by
      have hw₁_vanL : ∀ u : Fin K₁.n, u ∉ L_sgn → w₁ u = 0 :=
        fun u hnu => hw₁.2.2 u (fun huB => hnu (hβ_Lsgn huB))
      have hcongr : ∑ u ∈ L_sgn, z u = ∑ u ∈ L_sgn, (1 / 2 : ℝ) * w₁ u := by
        refine Finset.sum_congr rfl fun u huL => ?_
        have hnuF : u ∉ F_b := fun huF =>
          Finset.disjoint_right.mp hDisj_VL huL (hFb_VS1 huF)
        dsimp only [z]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw₀.2.2 u hnuF]
        ring
      rw [hcongr, ← Finset.mul_sum, hSumSub L_sgn w₁ hw₁_vanL, hw₁.2.1]
      norm_num
    exact ⟨hw₀_base, (hSheet_iff z).mpr ⟨(hCarrier_iff z).mpr
      ⟨hz_nonneg, hz_sum1, fun u v hu hv => hUnionChain u (hz_supp u hu) v (hz_supp v hv)⟩,
      hz_sumV, hz_sumL⟩⟩

  
  let w_tri : Finset (Fin K₀.n) → (Fin K₁.n → ℝ) := fun f =>
    if h : (sd2PosetVerts K₀ V_S₀ sideOfSimp sgn f).Nonempty then
      Pi.single h.choose (1 : ℝ)
    else 0

  let edgeChartChoice : ∀ (e : Finset (Fin K₀.n)),
      (e ∈ combManSimps K₀ ∧ e ⊆ V_S₀ ∧ e.card = 2) →
      ∃ p : (ℝ → (Fin K₁.n → ℝ)) × ((Fin K₁.n → ℝ) → ℝ),
        ContinuousOn p.1 (Set.Icc (0 : ℝ) 1) ∧
        ContinuousOn p.2 (sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn e) ∧
        Set.MapsTo p.1 (Set.Icc (0 : ℝ) 1) (sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn e) ∧
        Set.MapsTo p.2 (sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn e) (Set.Icc (0 : ℝ) 1) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, p.2 (p.1 s) = s) ∧
        (∀ w₁ ∈ sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn e, p.1 (p.2 w₁) = w₁) := by
    intro e ⟨he_simp, he_V, he_card⟩
    obtain ⟨W_e, hLen, hNodup, hVerts, hSimps2⟩ := hPoset.2.2.1 e he_simp he_V he_card
    obtain ⟨α_e, α_e_inv, h1, h2, h3, h4, h5, h6⟩ :=
      hEdgeChart e W_e he_card hLen hNodup hVerts hSimps2
    exact ⟨(α_e, α_e_inv), h1, h2, h3, h4, h5, h6⟩

  let edgePair : Finset (Fin K₀.n) → (ℝ → (Fin K₁.n → ℝ)) × ((Fin K₁.n → ℝ) → ℝ) := fun e =>
    if he : e ∈ combManSimps K₀ ∧ e ⊆ V_S₀ ∧ e.card = 2 then
      (edgeChartChoice e he).choose
    else ((fun _ => 0), (fun _ => 0))

  let α_edge : Finset (Fin K₀.n) → ℝ → (Fin K₁.n → ℝ) := fun e => (edgePair e).1
  let α_edge_inv : Finset (Fin K₀.n) → (Fin K₁.n → ℝ) → ℝ := fun e => (edgePair e).2

  let vertChartChoice : ∀ (v : Fin K₀.n), v ∈ V_S₀ →
      ∃ p : (ℝ × ℝ → (Fin K₁.n → ℝ)) × ((Fin K₁.n → ℝ) → ℝ × ℝ),
        ContinuousOn p.1 (closedSquare2 1) ∧
        ContinuousOn p.2 (sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn {v}) ∧
        Set.MapsTo p.1 (closedSquare2 1) (sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn {v}) ∧
        Set.MapsTo p.2 (sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn {v}) (closedSquare2 1) ∧
        (∀ q ∈ closedSquare2 1, p.2 (p.1 q) = q) ∧
        (∀ w₁ ∈ sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn {v}, p.1 (p.2 w₁) = w₁) := by
    intro v hv
    obtain ⟨tris_v, cyc_v, hDisk, hWalk, hCar⟩ := hPoset.2.2.2 v hv
    obtain ⟨_, Φ_v, _, _, hCont_v, hInj_v, hImg_v, _⟩ :=
      hCombDisk K₁.n tris_v cyc_v hDisk hWalk
    have hImg : Φ_v '' (closedSquare2 1) = sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn {v} :=
      hImg_v.trans hCar
    obtain ⟨Φ_v_inv, hCont_inv, hMaps_inv, hLeft, hRight⟩ :=
      hInvertSq (sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn {v}) Φ_v hCont_v hInj_v hImg
    have hMaps_v : Set.MapsTo Φ_v (closedSquare2 1)
        (sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn {v}) := by
      rw [← hImg]
      exact Set.mapsTo_image Φ_v (closedSquare2 1)
    exact ⟨(Φ_v, Φ_v_inv), hCont_v, hCont_inv, hMaps_v, hMaps_inv, hLeft, hRight⟩

  let vertPair : Fin K₀.n → (ℝ × ℝ → (Fin K₁.n → ℝ)) × ((Fin K₁.n → ℝ) → ℝ × ℝ) := fun v =>
    if hv : v ∈ V_S₀ then
      (vertChartChoice v hv).choose
    else ((fun _ => 0), (fun _ => (0, 0)))

  let Φ_vert : Fin K₀.n → ℝ × ℝ → (Fin K₁.n → ℝ) := fun v => (vertPair v).1
  let Φ_vert_inv : Fin K₀.n → (Fin K₁.n → ℝ) → ℝ × ℝ := fun v => (vertPair v).2

  
  refine ⟨hClosedBase, hClosedSheet, hMapsProj, hStage1,
    w_tri, α_edge, α_edge_inv, Φ_vert, Φ_vert_inv, ?_⟩
  intro τ hτ e v f he_sub he_card hv_mem
  obtain ⟨hf_card, hf_simp, hf_V⟩ := hTriS₀ τ hτ
  obtain ⟨_, t₀_f, ht₀_f, hf_t₀⟩ := (hMemCombSimps f).mp hf_simp
  have hv_sub_e : ({v} : Finset (Fin K₀.n)) ⊆ e := Finset.singleton_subset_iff.mpr hv_mem
  have hv_simp : ({v} : Finset (Fin K₀.n)) ∈ combManSimps K₀ :=
    (hMemCombSimps {v}).mpr ⟨Finset.singleton_nonempty v, t₀_f, ht₀_f,
      hv_sub_e.trans (he_sub.trans hf_t₀)⟩
  have he_simp : e ∈ combManSimps K₀ :=
    (hMemCombSimps e).mpr ⟨⟨v, hv_mem⟩, t₀_f, ht₀_f, he_sub.trans hf_t₀⟩
  have he_V : e ⊆ V_S₀ := he_sub.trans hf_V
  have hv_V : v ∈ V_S₀ := he_V hv_mem

  
  obtain ⟨u_τ, hu_τ_mem, hu_τ_uniq⟩ := hPoset.2.1 τ hτ
  have hne_f : (sd2PosetVerts K₀ V_S₀ sideOfSimp sgn f).Nonempty := ⟨u_τ, hu_τ_mem⟩
  let u_f : Fin K₁.n := hne_f.choose
  have hu_f_mem : u_f ∈ sd2PosetVerts K₀ V_S₀ sideOfSimp sgn f := hne_f.choose_spec
  have hu_f_uniq : ∀ u' ∈ sd2PosetVerts K₀ V_S₀ sideOfSimp sgn f, u' = u_f :=
    fun u' hu' => (hu_τ_uniq u' hu').trans (hu_τ_uniq u_f hu_f_mem).symm
  have hw_tri_eq : w_tri f = Pi.single u_f (1 : ℝ) := by
    simp only [w_tri, hne_f, ↓reduceDIte, u_f]

  have hw_tri_in_f : w_tri f ∈ sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn f := by
    rw [hw_tri_eq]
    obtain ⟨t₁_uf, ht₁_uf, huf_tet⟩ :=
      (hTet₁_iff {u_f}).mpr (fun a ha b hb => by
        rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
        exact Or.inl Finset.Subset.rfl)
    have huf_simp : ({u_f} : Finset (Fin K₁.n)) ∈ sd2PosetSimps K₀ V_S₀ sideOfSimp sgn f := by
      dsimp only [sd2PosetSimps]
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨t₁_uf,
        List.mem_toFinset.mpr ht₁_uf, Finset.mem_erase.mpr
          ⟨Finset.singleton_ne_empty u_f, Finset.mem_powerset.mpr huf_tet⟩⟩,
        Finset.singleton_subset_iff.mpr hu_f_mem⟩
    refine ⟨{u_f}, huf_simp, ?_, Fintype.sum_pi_single' u_f (1 : ℝ), ?_⟩
    · intro i
      simp only [Pi.single_apply]
      split_ifs <;> norm_num
    · intro i hi
      by_cases hEq : i = u_f
      · exact absurd (Finset.mem_singleton.mpr hEq) hi
      · simp only [Pi.single_apply, hEq, ↓reduceIte]

  have hw_tri_in_e : w_tri f ∈ sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn e :=
    (hPosetMono he_sub).2 hw_tri_in_f

  have hCar_e_sub_v : sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn e ⊆
      sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn {v} :=
    (hPosetMono hv_sub_e).2

  
  have he_cond : e ∈ combManSimps K₀ ∧ e ⊆ V_S₀ ∧ e.card = 2 := ⟨he_simp, he_V, he_card⟩
  have hEdgeSpec := (edgeChartChoice e he_cond).choose_spec
  have hα_eq : α_edge e = (edgeChartChoice e he_cond).choose.1 := by
    dsimp only [α_edge, edgePair]
    split_ifs
    rfl
  have hα_inv_eq : α_edge_inv e = (edgeChartChoice e he_cond).choose.2 := by
    dsimp only [α_edge_inv, edgePair]
    split_ifs
    rfl

  have hVertSpec := (vertChartChoice v hv_V).choose_spec
  have hΦ_eq : Φ_vert v = (vertChartChoice v hv_V).choose.1 := by
    simp only [Φ_vert, vertPair, hv_V, ↓reduceDIte]
  have hΦ_inv_eq : Φ_vert_inv v = (vertChartChoice v hv_V).choose.2 := by
    simp only [Φ_vert_inv, vertPair, hv_V, ↓reduceDIte]

  
  have hFlagSetProps : ∀ {a b : Finset (Fin K₀.n)},
      ({v} : Finset (Fin K₀.n)) ⊆ a → a ⊆ b →
      (∀ u ∈ sd2FlagSet K₀ v a b, ∀ u' ∈ sd2FlagSet K₀ v a b,
        simpOf u ⊆ simpOf u' ∨ simpOf u' ⊆ simpOf u) ∧
      (∀ u ∈ sd2FlagSet K₀ v a b, simpOf u ⊆ b) := by
    intro a b hva hab
    have hMemFl : ∀ u ∈ sd2FlagSet K₀ v a b,
        simpOf u = {v} ∨ simpOf u = a ∨ simpOf u = b := by
      intro u hu
      dsimp only [sd2FlagSet] at hu
      exact (Finset.mem_filter.mp hu).2
    have hvb : ({v} : Finset (Fin K₀.n)) ⊆ b := hva.trans hab
    refine ⟨?_, ?_⟩
    · intro u hu u' hu'
      rcases hMemFl u hu with hu1 | hu2 | hu3 <;>
        rcases hMemFl u' hu' with hv1 | hv2 | hv3
      · rw [hu1, hv1]; exact Or.inl Finset.Subset.rfl
      · rw [hu1, hv2]; exact Or.inl hva
      · rw [hu1, hv3]; exact Or.inl hvb
      · rw [hu2, hv1]; exact Or.inr hva
      · rw [hu2, hv2]; exact Or.inl Finset.Subset.rfl
      · rw [hu2, hv3]; exact Or.inl hab
      · rw [hu3, hv1]; exact Or.inr hvb
      · rw [hu3, hv2]; exact Or.inr hab
      · rw [hu3, hv3]; exact Or.inl Finset.Subset.rfl
    · intro u hu
      rcases hMemFl u hu with hu1 | hu2 | hu3
      · rw [hu1]; exact hvb
      · rw [hu2]; exact hab
      · rw [hu3]

  obtain ⟨hFl_vef_ch, hFl_vef_sub⟩ := hFlagSetProps hv_sub_e he_sub
  obtain ⟨hFl_vee_ch, hFl_vee_sub⟩ := hFlagSetProps hv_sub_e Finset.Subset.rfl
  obtain ⟨hFl_vvv_ch, hFl_vvv_sub⟩ :=
    hFlagSetProps (Finset.Subset.refl ({v} : Finset (Fin K₀.n))) Finset.Subset.rfl

  refine ⟨hv_simp, he_simp, hf_simp, hf_card, hf_V, hw_tri_in_e, hCar_e_sub_v,
    hα_eq ▸ hEdgeSpec.1, hα_inv_eq ▸ hEdgeSpec.2.1,
    hα_eq ▸ hEdgeSpec.2.2.1, hα_inv_eq ▸ hEdgeSpec.2.2.2.1,
    by rw [hα_eq, hα_inv_eq]; exact hEdgeSpec.2.2.2.2.1,
    by rw [hα_eq, hα_inv_eq]; exact hEdgeSpec.2.2.2.2.2,
    hΦ_eq ▸ hVertSpec.1, hΦ_inv_eq ▸ hVertSpec.2.1,
    hΦ_eq ▸ hVertSpec.2.2.1, hΦ_inv_eq ▸ hVertSpec.2.2.2.1,
    by rw [hΦ_eq, hΦ_inv_eq]; exact hVertSpec.2.2.2.2.1,
    by rw [hΦ_eq, hΦ_inv_eq]; exact hVertSpec.2.2.2.2.2,
    fun w₀ hw₀ => hFwdJoin f (sd2FlagSet K₀ v e f) hf_simp hf_V
      hFl_vef_ch hFl_vef_sub w₀ hw₀ (w_tri f) hw_tri_in_f,
    fun w₀ hw₀ w₁ hw₁ => (hFwdJoin e (sd2FlagSet K₀ v e e) he_simp he_V
      hFl_vee_ch hFl_vee_sub w₀ hw₀ w₁ hw₁).2,
    fun w₀ hw₀ w₁ hw₁ => (hFwdJoin {v} (sd2FlagSet K₀ v {v} {v}) hv_simp
      (Finset.singleton_subset_iff.mpr hv_V) hFl_vvv_ch hFl_vvv_sub w₀ hw₀ w₁ hw₁).2,
    ?_⟩

  
  intro x hx w₀ w₁ hw₀_flag
  obtain ⟨hx_car, _, hsumL_x⟩ := (hSheet_iff x).mp hx
  obtain ⟨hx_nonneg, _, hx_chain⟩ := (hCarrier_iff x).mp hx_car
  have hx_decomp : x = (1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w₁ := by
    ext u
    dsimp only [w₀, w₁]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hProj_apply, hFiber_apply]
    by_cases hu : u ∈ V_S₁
    · rw [if_pos hu, if_pos hu]; ring
    · rw [if_neg hu, if_neg hu]; ring

  let β : Finset (Fin K₁.n) :=
    @Finset.filter _ (fun u : Fin K₁.n => u ∉ V_S₁ ∧ 0 < x u) (Classical.decPred _) Finset.univ
  have hMemβ : ∀ u : Fin K₁.n, u ∈ β ↔ u ∉ V_S₁ ∧ 0 < x u := by
    intro u
    simp only [β, Finset.mem_filter, Finset.mem_univ, true_and]
  have hβ_Lsgn : β ⊆ L_sgn := by
    intro u hu
    obtain ⟨huV, hpos⟩ := (hMemβ u).mp hu
    by_contra huL
    linarith [hSheetZeroOut x hx u huV huL]
  have hw₁_van : ∀ u : Fin K₁.n, u ∉ β → w₁ u = 0 := by
    intro u hnu
    dsimp only [w₁]
    rw [hFiber_apply]
    by_cases huV : u ∈ V_S₁
    · rw [if_pos huV]
    · rw [if_neg huV]
      have hnotpos : ¬ (0 < x u) := fun hp => hnu ((hMemβ u).mpr ⟨huV, hp⟩)
      linarith [hx_nonneg u]
  have hw₁_sum1 : ∑ u : Fin K₁.n, w₁ u = 1 := by
    have hw₁_vanL : ∀ u : Fin K₁.n, u ∉ L_sgn → w₁ u = 0 :=
      fun u hnu => hw₁_van u (fun huB => hnu (hβ_Lsgn huB))
    rw [← hSumSub L_sgn w₁ hw₁_vanL]
    have hcongr : ∑ u ∈ L_sgn, w₁ u = ∑ u ∈ L_sgn, 2 * x u := by
      refine Finset.sum_congr rfl fun u huL => ?_
      dsimp only [w₁]
      rw [hFiber_apply, if_neg (Finset.disjoint_right.mp hDisj_VL huL)]
    rw [hcongr, ← Finset.mul_sum, hsumL_x]
    norm_num
  have hw₁_β : w₁ ∈ simplexCarrier K₁.n β := by
    refine ⟨?_, hw₁_sum1, hw₁_van⟩
    intro u
    dsimp only [w₁]
    rw [hFiber_apply]
    split_ifs <;> linarith [hx_nonneg u]
  have hβ_ne : β ≠ ∅ := by
    intro hemp
    have h0 : ∑ u : Fin K₁.n, w₁ u = 0 :=
      Finset.sum_eq_zero fun u _ => hw₁_van u (by simp [hemp])
    linarith
  obtain ⟨t₁_β, ht₁_β, hβ_tet⟩ :=
    (hTet₁_iff β).mpr fun a ha b hb =>
      hx_chain a b ((hMemβ a).mp ha).2 ((hMemβ b).mp hb).2

  have hLiftFiber : ∀ (σ : Finset (Fin K₀.n)) (u₀ : Fin K₁.n),
      0 < w₀ u₀ →
      σ ⊆ simpOf u₀ →
      simpOf u₀ ⊆ V_S₀ →
      β ⊆ sd2PosetVerts K₀ V_S₀ sideOfSimp sgn σ := by
    intro σ u₀ hw₀_pos hσ_u0 hu0_V u₁ hu₁
    have hx_u0 : 0 < x u₀ := by
      dsimp only [w₀] at hw₀_pos
      rw [hProj_apply] at hw₀_pos
      by_cases hm : u₀ ∈ V_S₁
      · rw [if_pos hm] at hw₀_pos; linarith
      · rw [if_neg hm] at hw₀_pos; linarith
    have hx_u1 : 0 < x u₁ := ((hMemβ u₁).mp hu₁).2
    obtain ⟨_, hu1_nV, hu1_side⟩ := (hMemLsgn u₁).mp (hβ_Lsgn hu₁)
    have hu0_sub_u1 : simpOf u₀ ⊆ simpOf u₁ := by
      rcases hx_chain u₀ u₁ hx_u0 hx_u1 with hle | hge
      · exact hle
      · exfalso; exact hu1_nV (hge.trans hu0_V)
    have hu0_ssub_u1 : simpOf u₀ ⊂ simpOf u₁ :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨hu0_sub_u1, fun hEq => hu1_nV (hEq ▸ hu0_V)⟩
    dsimp only [sd2PosetVerts]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ u₁, Finset.ssubset_of_subset_of_ssubset hσ_u0 hu0_ssub_u1,
       hu1_nV, hu1_side⟩

  have hβ_in_simps : ∀ {σ : Finset (Fin K₀.n)},
      β ⊆ sd2PosetVerts K₀ V_S₀ sideOfSimp sgn σ →
      β ∈ sd2PosetSimps K₀ V_S₀ sideOfSimp sgn σ := by
    intro σ hsub
    dsimp only [sd2PosetSimps]
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨t₁_β,
      List.mem_toFinset.mpr ht₁_β,
      Finset.mem_erase.mpr ⟨hβ_ne, Finset.mem_powerset.mpr hβ_tet⟩⟩, hsub⟩

  
  have hw₁_in_v : w₁ ∈ sd2PosetCarrier K₀ V_S₀ sideOfSimp sgn {v} := by
    have hExPos : ∃ u₀ ∈ sd2FlagSet K₀ v e f, 0 < w₀ u₀ := by
      by_contra hnone
      push_neg at hnone
      have hzero_sum : ∑ u ∈ sd2FlagSet K₀ v e f, w₀ u = 0 :=
        Finset.sum_eq_zero fun u hu => le_antisymm (hnone u hu) (hw₀_flag.1 u)
      have h1 := hw₀_flag.2.1
      rw [← hSumSub (sd2FlagSet K₀ v e f) w₀ hw₀_flag.2.2] at h1
      linarith
    obtain ⟨u₀, hu₀_fl, hu₀_pos⟩ := hExPos
    have hu₀_or : simpOf u₀ = {v} ∨ simpOf u₀ = e ∨ simpOf u₀ = f := by
      dsimp only [sd2FlagSet] at hu₀_fl
      exact (Finset.mem_filter.mp hu₀_fl).2
    have hv_u0 : ({v} : Finset (Fin K₀.n)) ⊆ simpOf u₀ := by
      rcases hu₀_or with h1 | h2 | h3
      · rw [h1]
      · rw [h2]; exact hv_sub_e
      · rw [h3]; exact hv_sub_e.trans he_sub
    have hu0_V : simpOf u₀ ⊆ V_S₀ := (hFl_vef_sub u₀ hu₀_fl).trans hf_V
    exact ⟨β, hβ_in_simps (hLiftFiber {v} u₀ hu₀_pos hv_u0 hu0_V), hw₁_β⟩

  have hWeightPos : ∀ (s : Finset (Fin K₀.n)) (hs : s ∈ combManSimps K₀),
      0 < sd2SimpWeight K₀ s w₀ → 0 < w₀ (eV₁ ⟨s, hs⟩) := by
    intro s hs hpos
    dsimp only [sd2SimpWeight] at hpos
    by_cases hs' : s ∈ combManSimps K₀
    · simp only [hs', ↓reduceDIte] at hpos
      exact hpos
    · exact absurd hs hs'

  
  refine ⟨hx_decomp, hw₁_in_v, ?_, ?_⟩
  · rintro (he_w | hf_w)
    · have hu0_pos := hWeightPos e he_simp he_w
      have hsim : simpOf (eV₁ ⟨e, he_simp⟩) = e := hSimpOf_apply e he_simp
      exact ⟨β, hβ_in_simps (hLiftFiber e (eV₁ ⟨e, he_simp⟩) hu0_pos
        (by rw [hsim]) (by rw [hsim]; exact he_V)), hw₁_β⟩
    · have hu0_pos := hWeightPos f hf_simp hf_w
      have hsim : simpOf (eV₁ ⟨f, hf_simp⟩) = f := hSimpOf_apply f hf_simp
      exact ⟨β, hβ_in_simps (hLiftFiber e (eV₁ ⟨f, hf_simp⟩) hu0_pos
        (by rw [hsim]; exact he_sub) (by rw [hsim]; exact hf_V)), hw₁_β⟩
  · intro hf_w
    have hu0_pos := hWeightPos f hf_simp hf_w
    have hsim : simpOf (eV₁ ⟨f, hf_simp⟩) = f := hSimpOf_apply f hf_simp
    have hβ_sub_f : β ⊆ sd2PosetVerts K₀ V_S₀ sideOfSimp sgn f :=
      hLiftFiber f (eV₁ ⟨f, hf_simp⟩) hu0_pos (by rw [hsim]) (by rw [hsim]; exact hf_V)
    have hw₁_ne_zero : ∀ u : Fin K₁.n, u ≠ u_f → w₁ u = 0 := by
      intro u hne
      exact hw₁_van u (fun huB => hne (hu_f_uniq u (hβ_sub_f huB)))
    have hw₁_uf : w₁ u_f = 1 := by
      have h1 := hw₁_sum1
      rw [Finset.sum_eq_single u_f (fun u _ hne => hw₁_ne_zero u hne)
        (fun hnot => absurd (Finset.mem_univ u_f) hnot)] at h1
      exact h1
    rw [hw_tri_eq]
    ext u
    by_cases hu : u = u_f
    · subst hu
      rw [hw₁_uf, Pi.single_eq_same]
    · rw [hw₁_ne_zero u hu, Pi.single_eq_of_ne hu]

