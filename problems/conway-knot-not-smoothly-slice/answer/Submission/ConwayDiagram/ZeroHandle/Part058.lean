import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part08

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem pecs_band_skeleton_sign_and_prism_anatomy : ∀ (M : ZHCombMan3) (u : Fin M.n → ℝ) (c_star ε_star : ℝ),
      0 < ε_star →
      M.tets ≠ [] →
      (∀ t ∈ M.tets, (zhTetFinset t).card = 4) →
      (∀ v : Fin M.n, ∃ t ∈ M.tets, v ∈ zhTetFinset t) →
      (∀ v : Fin M.n, u v ∉ Set.Icc (c_star - 2 * ε_star) (c_star + 2 * ε_star)) →
      let N_sl := pecsBandMan M u c_star ε_star
      let π_sl := pecsBandProj M u c_star ε_star
      let R := (pecsBandCrossEdges M u c_star ε_star).length
      let C := pecsBandCutFin M u c_star ε_star
      let O := pecsBandOrigFin M u c_star ε_star
      N_sl.tets ≠ [] ∧
      (∀ t ∈ M.tets, ((pecsBandEmitTets M u c_star ε_star t).map zhTetFinset).Nodup) ∧
      (∀ t' ∈ N_sl.tets, (zhTetFinset t').card = 4) ∧
      (∀ v' : Fin N_sl.n, ∃ t' ∈ N_sl.tets, v' ∈ zhTetFinset t') ∧
      (∀ t' ∈ N_sl.tets, ∀ m : Fin 5,
        let c_m := c_star + ((m.val : ℝ) - 2) * ε_star
        ((∀ v' ∈ zhTetFinset t', pecsLinEval u (π_sl (Pi.single v' 1)) ≤ c_m) ∨
         (∀ v' ∈ zhTetFinset t', c_m ≤ pecsLinEval u (π_sl (Pi.single v' 1)))) ∧
        ¬ (∀ v' ∈ zhTetFinset t', pecsLinEval u (π_sl (Pi.single v' 1)) = c_m)) ∧
      (∀ t ∈ M.tets, ∀ f ⊆ zhTetFinset t, f.card = 3 →
        ((∀ v ∈ f, u v < c_star - 2 * ε_star) ∨ (∀ v ∈ f, c_star + 2 * ε_star < u v)) →
        ∃ t' ∈ N_sl.tets, f.image O ⊆ zhTetFinset t') ∧
      (∀ t' ∈ N_sl.tets, ∀ v : Fin M.n, O v ∈ zhTetFinset t' →
        (u v < c_star - 2 * ε_star ∧
          ∀ v' ∈ zhTetFinset t', pecsLinEval u (π_sl (Pi.single v' 1)) ≤ c_star - 2 * ε_star) ∨
        (c_star + 2 * ε_star < u v ∧
          ∀ v' ∈ zhTetFinset t', c_star + 2 * ε_star ≤ pecsLinEval u (π_sl (Pi.single v' 1)))) ∧
      (∀ t' ∈ N_sl.tets, ∀ r₁ r₂ : Fin R, ∀ m₁ m₂ : Fin 5,
        C r₁ m₁ ∈ zhTetFinset t' → C r₂ m₂ ∈ zhTetFinset t' →
        ∃ s₁ s₂ : Finset (Fin N_sl.n),
          s₁.card = 3 ∧ s₂.card = 3 ∧
          (∃ t₁ ∈ N_sl.tets, s₁ ⊆ zhTetFinset t₁) ∧
          (∃ t₂ ∈ N_sl.tets, s₂ ⊆ zhTetFinset t₂) ∧
          (∀ x ∈ s₁ ∪ s₂, pecsLinEval u (π_sl (Pi.single x 1)) = c_star) ∧
          C r₁ 2 ∈ s₁ ∧ C r₂ 2 ∈ s₂ ∧ (s₁ ∩ s₂).Nonempty) ∧
      (∀ s₀_tri : Finset (Fin N_sl.n),
        s₀_tri.card = 3 →
        (∃ t₀ ∈ N_sl.tets, s₀_tri ⊆ zhTetFinset t₀) →
        (∀ x ∈ s₀_tri, pecsLinEval u (π_sl (Pi.single x 1)) = c_star) →
        ∃ r₀ r₁ r₂ : Fin R,
          r₀ < r₁ ∧ r₁ < r₂ ∧ s₀_tri = {C r₀ 2, C r₁ 2, C r₂ 2} ∧
          ∀ m : Fin 4, ∃ posPar : Bool,
            ∀ tp ∈ kstPrism3
              (C r₀ ⟨m.val, by omega⟩, C r₁ ⟨m.val, by omega⟩, C r₂ ⟨m.val, by omega⟩)
              (C r₀ ⟨m.val + 1, by omega⟩, C r₁ ⟨m.val + 1, by omega⟩, C r₂ ⟨m.val + 1, by omega⟩)
              posPar, tp ∈ N_sl.tets) ∧
      (∀ z ∈ N_sl.carrier, (∀ v : Fin M.n, z (O v) = 0) →
        ∃ r₀ r₁ r₂ : Fin R, ∃ m : Fin 4, ∃ posPar : Bool,
          r₀ < r₁ ∧ r₁ < r₂ ∧
          (∃ t₀ ∈ N_sl.tets, ({C r₀ 2, C r₁ 2, C r₂ 2} : Finset (Fin N_sl.n)) ⊆ zhTetFinset t₀) ∧
          ∃ tp ∈ kstPrism3
            (C r₀ ⟨m.val, by omega⟩, C r₁ ⟨m.val, by omega⟩, C r₂ ⟨m.val, by omega⟩)
            (C r₀ ⟨m.val + 1, by omega⟩, C r₁ ⟨m.val + 1, by omega⟩, C r₂ ⟨m.val + 1, by omega⟩)
            posPar, z ∈ zhSimplexCarrier N_sl.n (zhTetFinset tp)) :=
by
  have hMemTet4 : ∀ {N : ℕ} (q : Fin N × Fin N × Fin N × Fin N) (x : Fin N),
      x ∈ zhTetFinset q ↔ x = q.1 ∨ x = q.2.1 ∨ x = q.2.2.1 ∨ x = q.2.2.2 := by
    intro N q x
    simp [zhTetFinset]
  have hMemSet3 : ∀ {N : ℕ} (a b c x : Fin N),
      x ∈ ({a, b, c} : Finset (Fin N)) ↔ x = a ∨ x = b ∨ x = c := by
    intro N a b c x
    simp
  have hCardSet2_le : ∀ {N : ℕ} (a b : Fin N),
      ({a, b} : Finset (Fin N)).card ≤ 2 := fun a b =>
    le_trans (Finset.card_insert_le a {b}) (by simp)
  have hCardSet3 : ∀ {N : ℕ} {a b c : Fin N},
      a.val ≠ b.val → a.val ≠ c.val → b.val ≠ c.val →
      ({a, b, c} : Finset (Fin N)).card = 3 := by
    intro N a b c hab hac hbc
    have hab' : a ≠ b := fun h => hab (congrArg Fin.val h)
    have hac' : a ≠ c := fun h => hac (congrArg Fin.val h)
    have hbc' : b ≠ c := fun h => hbc (congrArg Fin.val h)
    rw [Finset.card_insert_of_notMem (by simp [hab', hac']),
        Finset.card_insert_of_notMem (by simp [hbc']),
        Finset.card_singleton]
  have hCardTet4 : ∀ {N : ℕ} (q : Fin N × Fin N × Fin N × Fin N),
      q.1.val ≠ q.2.1.val → q.1.val ≠ q.2.2.1.val → q.1.val ≠ q.2.2.2.val →
      q.2.1.val ≠ q.2.2.1.val → q.2.1.val ≠ q.2.2.2.val →
      q.2.2.1.val ≠ q.2.2.2.val →
      (zhTetFinset q).card = 4 := by
    intro N q h01 h02 h03 h12 h13 h23
    have n01 : q.1 ≠ q.2.1 := fun h => h01 (congrArg Fin.val h)
    have n02 : q.1 ≠ q.2.2.1 := fun h => h02 (congrArg Fin.val h)
    have n03 : q.1 ≠ q.2.2.2 := fun h => h03 (congrArg Fin.val h)
    have n12 : q.2.1 ≠ q.2.2.1 := fun h => h12 (congrArg Fin.val h)
    have n13 : q.2.1 ≠ q.2.2.2 := fun h => h13 (congrArg Fin.val h)
    have n23 : q.2.2.1 ≠ q.2.2.2 := fun h => h23 (congrArg Fin.val h)
    dsimp [zhTetFinset]
    rw [Finset.card_insert_of_notMem (by simp [n01, n02, n03]),
        Finset.card_insert_of_notMem (by simp [n12, n13]),
        Finset.card_insert_of_notMem (by simp [n23]),
        Finset.card_singleton]
  have hNeOfCard4 : ∀ {N : ℕ} (q : Fin N × Fin N × Fin N × Fin N),
      (zhTetFinset q).card = 4 →
      q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
      q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2 := by
    intro N q h4
    dsimp [zhTetFinset] at h4
    have hc3 : ∀ a b c : Fin N, ({a, b, c} : Finset (Fin N)).card ≤ 3 := fun a b c =>
      le_trans (Finset.card_insert_le a {b, c})
        (Nat.add_le_add_right (hCardSet2_le b c) 1)
    have hn0 : q.1 ∉ ({q.2.1, q.2.2.1, q.2.2.2} : Finset (Fin N)) := by
      intro hm; rw [Finset.insert_eq_of_mem hm] at h4; have := hc3 q.2.1 q.2.2.1 q.2.2.2; omega
    rw [Finset.card_insert_of_notMem hn0] at h4
    have hn1 : q.2.1 ∉ ({q.2.2.1, q.2.2.2} : Finset (Fin N)) := by
      intro hm; rw [Finset.insert_eq_of_mem hm] at h4
      have := hCardSet2_le q.2.2.1 q.2.2.2; omega
    rw [Finset.card_insert_of_notMem hn1] at h4
    have hn2 : q.2.2.1 ∉ ({q.2.2.2} : Finset (Fin N)) := by
      intro hm; rw [Finset.insert_eq_of_mem hm] at h4; simp at h4
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn0 hn1 hn2
    exact ⟨hn0.1, hn0.2.1, hn0.2.2, hn1.1, hn1.2, hn2⟩
  have hOrientFinset : ∀ {N : ℕ} (q : Fin N × Fin N × Fin N × Fin N) (b : Bool),
      zhTetFinset (kstOrientFix q b) = zhTetFinset q := by
    intro N q b
    cases b <;> ext x <;> simp [kstOrientFix, zhTetFinset] <;> tauto
  have hPrism6 : ∀ {N : ℕ} (B₀ B₁ B₂ T₀ T₁ T₂ : Fin N) (posPar : Bool),
      B₀.val ≠ B₁.val → B₀.val ≠ B₂.val → B₀.val ≠ T₀.val → B₀.val ≠ T₁.val → B₀.val ≠ T₂.val →
      B₁.val ≠ B₂.val → B₁.val ≠ T₀.val → B₁.val ≠ T₁.val → B₁.val ≠ T₂.val →
      B₂.val ≠ T₀.val → B₂.val ≠ T₁.val → B₂.val ≠ T₂.val →
      T₀.val ≠ T₁.val → T₀.val ≠ T₂.val →
      T₁.val ≠ T₂.val →
      let L := kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar
      (L.map zhTetFinset).Nodup ∧
      (∀ τ ∈ L, (zhTetFinset τ).card = 4 ∧
        B₀ ∈ zhTetFinset τ ∧ T₂ ∈ zhTetFinset τ ∧
        (∀ x ∈ zhTetFinset τ, x = B₀ ∨ x = B₁ ∨ x = B₂ ∨ x = T₀ ∨ x = T₁ ∨ x = T₂) ∧
        (zhTetFinset τ = {B₀, B₁, B₂, T₂} ∨
         zhTetFinset τ = {B₀, B₁, T₂, T₁} ∨
         zhTetFinset τ = {B₀, T₀, T₁, T₂})) ∧
      (∀ z : Fin N, (z = B₀ ∨ z = B₁ ∨ z = B₂ ∨ z = T₀ ∨ z = T₁ ∨ z = T₂) →
        ∃ τ ∈ L, z ∈ zhTetFinset τ) := by
    intro N B₀ B₁ B₂ T₀ T₁ T₂ posPar
      h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 L
    have hMap : L.map zhTetFinset =
        [{B₀, B₁, B₂, T₂}, {B₀, B₁, T₂, T₁}, {B₀, T₀, T₁, T₂}] := by
      simp only [L, kstPrism3, List.map_cons, List.map_nil, hOrientFinset]
      rfl
    have hNe12 : ({B₀, B₁, B₂, T₂} : Finset (Fin N)) ≠ {B₀, B₁, T₂, T₁} := by
      intro hEq
      have hm : B₂ ∈ ({B₀, B₁, T₂, T₁} : Finset (Fin N)) := by
        rw [← hEq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> omega
    have hNe13 : ({B₀, B₁, B₂, T₂} : Finset (Fin N)) ≠ {B₀, T₀, T₁, T₂} := by
      intro hEq
      have hm : B₂ ∈ ({B₀, T₀, T₁, T₂} : Finset (Fin N)) := by
        rw [← hEq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> omega
    have hNe23 : ({B₀, B₁, T₂, T₁} : Finset (Fin N)) ≠ {B₀, T₀, T₁, T₂} := by
      intro hEq
      have hm : B₁ ∈ ({B₀, T₀, T₁, T₂} : Finset (Fin N)) := by
        rw [← hEq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> omega
    refine ⟨?_, ?_, ?_⟩
    · rw [hMap]
      simp [hNe12, hNe13, hNe23]
    · intro τ hτ
      simp only [L, kstPrism3, List.mem_cons, List.not_mem_nil, or_false] at hτ
      rcases hτ with rfl | rfl | rfl
      · rw [hOrientFinset]
        refine ⟨hCardTet4 _ h01 h02 h05 h12 h15 h25, by simp [zhTetFinset],
          by simp [zhTetFinset], ?_, Or.inl rfl⟩
        intro x hx; rw [hMemTet4] at hx; rcases hx with rfl | rfl | rfl | rfl <;> tauto
      · rw [hOrientFinset]
        refine ⟨hCardTet4 _ h01 h05 h04 h15 h14 h45.symm, by simp [zhTetFinset],
          by simp [zhTetFinset], ?_, Or.inr (Or.inl rfl)⟩
        intro x hx; rw [hMemTet4] at hx; rcases hx with rfl | rfl | rfl | rfl <;> tauto
      · rw [hOrientFinset]
        refine ⟨hCardTet4 _ h03 h04 h05 h34 h35 h45, by simp [zhTetFinset],
          by simp [zhTetFinset], ?_, Or.inr (Or.inr rfl)⟩
        intro x hx; rw [hMemTet4] at hx; rcases hx with rfl | rfl | rfl | rfl <;> tauto
    · intro z hz
      rcases hz with h | h | h | h | h | h <;> rw [h]
      · refine ⟨kstOrientFix (B₀, B₁, B₂, T₂) posPar, by simp [L, kstPrism3], ?_⟩
        rw [hOrientFinset]; simp [zhTetFinset]
      · refine ⟨kstOrientFix (B₀, B₁, B₂, T₂) posPar, by simp [L, kstPrism3], ?_⟩
        rw [hOrientFinset]; simp [zhTetFinset]
      · refine ⟨kstOrientFix (B₀, B₁, B₂, T₂) posPar, by simp [L, kstPrism3], ?_⟩
        rw [hOrientFinset]; simp [zhTetFinset]
      · refine ⟨kstOrientFix (B₀, T₀, T₁, T₂) posPar, by simp [L, kstPrism3], ?_⟩
        rw [hOrientFinset]; simp [zhTetFinset]
      · refine ⟨kstOrientFix (B₀, T₀, T₁, T₂) posPar, by simp [L, kstPrism3], ?_⟩
        rw [hOrientFinset]; simp [zhTetFinset]
      · refine ⟨kstOrientFix (B₀, B₁, B₂, T₂) posPar, by simp [L, kstPrism3], ?_⟩
        rw [hOrientFinset]; simp [zhTetFinset]
  have hNodup_app2 : ∀ {α : Type} {L₁ L₂ : List α},
      L₁.Nodup → L₂.Nodup → (∀ x ∈ L₁, x ∉ L₂) → (L₁ ++ L₂).Nodup := by
    intro α L₁ L₂ h1 h2 hd
    exact List.nodup_append.mpr ⟨h1, h2, fun x hx y hy hxy => hd x hx (hxy ▸ hy)⟩
  have hNodup_app3 : ∀ {α : Type} {L₁ L₂ L₃ : List α},
      L₁.Nodup → L₂.Nodup → L₃.Nodup →
      (∀ x ∈ L₁, x ∉ L₂) → (∀ x ∈ L₁, x ∉ L₃) → (∀ x ∈ L₂, x ∉ L₃) →
      (L₁ ++ L₂ ++ L₃).Nodup := by
    intro α L₁ L₂ L₃ h1 h2 h3 d12 d13 d23
    refine hNodup_app2 (hNodup_app2 h1 h2 d12) h3 (fun x hx12 hx3 => ?_)
    rcases List.mem_append.mp hx12 with hx1 | hx2
    · exact d13 x hx1 hx3
    · exact d23 x hx2 hx3
  have hNodup_flatMap4 : ∀ {α : Type} (f : Fin 4 → List α),
      (∀ m : Fin 4, (f m).Nodup) →
      (∀ m₁ m₂ : Fin 4, m₁.val < m₂.val → ∀ x ∈ f m₁, x ∉ f m₂) →
      ((List.finRange 4).flatMap f).Nodup := by
    intro α f hNod hDisj
    rw [List.nodup_flatMap]
    refine ⟨fun m _ => hNod m, ?_⟩
    refine (List.pairwise_lt_finRange 4).imp (fun {m₁ m₂} hlt => ?_)
    intro x hx1 hx2
    exact hDisj m₁ m₂ hlt x hx1 hx2
  have hFindSome : ∀ {α : Type} [DecidableEq α] (l : List α) (x : α) (r : Fin l.length),
      kstFindFin l x = some r → l[r.val]'r.isLt = x := by
    intro α _ l x r h
    dsimp [kstFindFin] at h
    have hs := List.find?_some h
    exact beq_iff_eq.mp hs
  have hFindMem : ∀ {α : Type} [DecidableEq α] (l : List α) (x : α),
      x ∈ l → ∃ r : Fin l.length, kstFindFin l x = some r ∧ l[r.val]'r.isLt = x := by
    intro α _ l x hx
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hx
    cases hfind : kstFindFin l x with
    | some r => exact ⟨r, rfl, hFindSome l x r hfind⟩
    | none =>
      exfalso
      dsimp [kstFindFin] at hfind
      have hnone := List.find?_eq_none.mp hfind ⟨k, hk⟩ (List.mem_finRange ⟨k, hk⟩)
      exact hnone (beq_iff_eq.mpr hget)
  have hGridLex : ∀ (n : ℕ),
      let lexLt (p q : Fin n × Fin n) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)
      List.Pairwise lexLt
        ((List.finRange n).flatMap fun a => (List.finRange n).map fun b => (a, b)) := by
    intro n lexLt
    rw [List.pairwise_flatMap]
    refine ⟨?_, ?_⟩
    · intro a _
      rw [List.pairwise_map]
      exact (List.pairwise_lt_finRange n).imp (fun h => Or.inr ⟨rfl, h⟩)
    · refine (List.pairwise_lt_finRange n).imp (fun ha p hp q hq => ?_)
      rcases List.mem_map.mp hp with ⟨b1, _, rfl⟩
      rcases List.mem_map.mp hq with ⟨b2, _, rfl⟩
      exact Or.inl ha
  have hDecMem : ∀ (n : ℕ) (P : Fin n → Prop) (x : Fin n),
      x ∈ (List.finRange n).filter (fun v => @decide (P v) (Classical.propDecidable _)) ↔ P x := by
    intro n P x
    rw [List.mem_filter]
    simp only [List.mem_finRange, true_and]
    exact @decide_eq_true_iff (P x) (Classical.propDecidable _)
  have hTetMem1 : ∀ {N : ℕ} (q : Fin N × Fin N × Fin N × Fin N), q.1 ∈ zhTetFinset q :=
    fun _ => by simp [zhTetFinset]
  have hTetMem2 : ∀ {N : ℕ} (q : Fin N × Fin N × Fin N × Fin N), q.2.1 ∈ zhTetFinset q :=
    fun _ => by simp [zhTetFinset]
  have hTetMem3 : ∀ {N : ℕ} (q : Fin N × Fin N × Fin N × Fin N), q.2.2.1 ∈ zhTetFinset q :=
    fun _ => by simp [zhTetFinset]
  have hTetMem4 : ∀ {N : ℕ} (q : Fin N × Fin N × Fin N × Fin N), q.2.2.2 ∈ zhTetFinset q :=
    fun _ => by simp [zhTetFinset]
  have hMapTet4 : ∀ {M₁ M₂ : ℕ} (g : Fin M₁ → Fin M₂)
      (t : Fin M₁ × Fin M₁ × Fin M₁ × Fin M₁) {v : Fin M₁},
      v ∈ zhTetFinset t → g v ∈ zhTetFinset (g t.1, g t.2.1, g t.2.2.1, g t.2.2.2) := by
    intro M₁ M₂ g t v hv
    simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    rcases hv with rfl | rfl | rfl | rfl <;> tauto
  have hPrismMem1 : ∀ {N : ℕ} (B₀ B₁ B₂ T₀ T₁ T₂ : Fin N) (b : Bool),
      kstOrientFix (B₀, B₁, B₂, T₂) b ∈ kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) b :=
    fun _ _ _ _ _ _ _ => by simp [kstPrism3]
  have hPrismMem3 : ∀ {N : ℕ} (B₀ B₁ B₂ T₀ T₁ T₂ : Fin N) (b : Bool),
      kstOrientFix (B₀, T₀, T₁, T₂) b ∈ kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) b :=
    fun _ _ _ _ _ _ _ => by simp [kstPrism3]
  have hGrid3x2 : ∀ {α β γ : Type} (g : α → β → γ) {r r₀ r₁ r₂ : α} {m m₀ m₁ : β},
      (r = r₀ ∨ r = r₁ ∨ r = r₂) → (m = m₀ ∨ m = m₁) →
      g r m = g r₀ m₀ ∨ g r m = g r₁ m₀ ∨ g r m = g r₂ m₀ ∨
      g r m = g r₀ m₁ ∨ g r m = g r₁ m₁ ∨ g r m = g r₂ m₁ := by
    intro α β γ g r r₀ r₁ r₂ m m₀ m₁ hr hm
    rcases hr with rfl | rfl | rfl <;> rcases hm with rfl | rfl <;> tauto
  have hMapOr3 : ∀ {α β : Type} (g : α → β) {x a b c : α},
      (x = a ∨ x = b ∨ x = c) → (g x = g a ∨ g x = g b ∨ g x = g c) := by
    intro α β g x a b c h
    rcases h with rfl | rfl | rfl <;> tauto
  have hUnion13 : ∀ {N : ℕ} (a₀ b₀ b₁ b₂ : Fin N),
      ([a₀] : List (Fin N)).toFinset ∪ ([b₀, b₁, b₂] : List (Fin N)).toFinset =
        ({a₀, b₀, b₁, b₂} : Finset (Fin N)) := by
    intro N a₀ b₀ b₁ b₂; ext v; simp; tauto
  have hUnion22 : ∀ {N : ℕ} (a₀ a₁ b₀ b₁ : Fin N),
      ([a₀, a₁] : List (Fin N)).toFinset ∪ ([b₀, b₁] : List (Fin N)).toFinset =
        ({a₀, a₁, b₀, b₁} : Finset (Fin N)) := by
    intro N a₀ a₁ b₀ b₁; ext v; simp; tauto
  have hUnion31 : ∀ {N : ℕ} (a₀ a₁ a₂ b₀ : Fin N),
      ([a₀, a₁, a₂] : List (Fin N)).toFinset ∪ ([b₀] : List (Fin N)).toFinset =
        ({a₀, a₁, a₂, b₀} : Finset (Fin N)) := by
    intro N a₀ a₁ a₂ b₀; ext v; simp

  
  intro M u c_star ε_star hε hNe hCard4 hNoOrph hAvoid
  dsimp only [pecsBandMan, pecsBandProj, ZHCombMan3.carrier]
  let E := pecsBandCrossEdges M u c_star ε_star
  let R := E.length
  let N_n := pecsBandNumVerts M u c_star ε_star
  obtain ⟨tets_sl, hTets_sl⟩ :
      ∃ l : List (Fin N_n × Fin N_n × Fin N_n × Fin N_n),
        M.tets.flatMap (pecsBandEmitTets M u c_star ε_star) = l := ⟨_, rfl⟩
  rw [hTets_sl]
  have hMemTetsSl : ∀ t', t' ∈ tets_sl ↔ ∃ t ∈ M.tets, t' ∈ pecsBandEmitTets M u c_star ε_star t := by
    intro t'; rw [← hTets_sl, List.mem_flatMap]
  have hTetsNe_of_mem : ∀ {t'}, t' ∈ tets_sl → tets_sl ≠ [] := by
    intro t' hmem hNil; rw [hNil] at hmem; exact List.not_mem_nil hmem
  clear hTets_sl
  let C := pecsBandCutFin M u c_star ε_star
  let O := pecsBandOrigFin M u c_star ε_star
  let c_lo : ℝ := c_star - 2 * ε_star
  let c_hi : ℝ := c_star + 2 * ε_star
  have hc_lt : c_lo < c_hi := by dsimp only [c_lo, c_hi]; linarith
  have hAvoid' : ∀ v : Fin M.n, u v < c_lo ∨ c_hi < u v := by
    intro v
    have hv := hAvoid v
    rw [Set.mem_Icc, not_and_or] at hv
    rcases hv with h1 | h2
    · exact Or.inl (by dsimp only [c_lo]; linarith)
    · exact Or.inr (by dsimp only [c_hi]; linarith)

  
  have hC_val : ∀ (r : Fin R) (m : Fin 5), (C r m).val = 5 * r.val + m.val :=
    fun _ _ => rfl
  have hO_val : ∀ (v : Fin M.n), (O v).val = 5 * R + v.val :=
    fun _ => rfl
  have hC_lt : ∀ (r : Fin R) (m : Fin 5), (C r m).val < 5 * R := by
    intro r m; rw [hC_val]; have := r.isLt; have := m.isLt; omega
  have hO_ge : ∀ (v : Fin M.n), 5 * R ≤ (O v).val := by
    intro v; rw [hO_val]; omega
  have hC_ne_O : ∀ (r : Fin R) (m : Fin 5) (v : Fin M.n), C r m ≠ O v := by
    intro r m v h
    have h1 := hC_lt r m
    have h2 := hO_ge v
    rw [h] at h1
    omega
  have hC_inj : ∀ {r₁ r₂ : Fin R} {m₁ m₂ : Fin 5},
      C r₁ m₁ = C r₂ m₂ → r₁ = r₂ ∧ m₁ = m₂ := by
    intro r₁ r₂ m₁ m₂ h
    have hv : 5 * r₁.val + m₁.val = 5 * r₂.val + m₂.val := congrArg Fin.val h
    have := m₁.isLt; have := m₂.isLt
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  have hO_inj : ∀ {v₁ v₂ : Fin M.n}, O v₁ = O v₂ → v₁ = v₂ := by
    intro v₁ v₂ h
    have hv : 5 * R + v₁.val = 5 * R + v₂.val := congrArg Fin.val h
    exact Fin.ext (by omega)
  have hVertDich : ∀ v' : Fin N_n,
      (∃ (r : Fin R) (m : Fin 5), v' = C r m) ∨ (∃ v : Fin M.n, v' = O v) := by
    intro v'
    have hlt_tot : v'.val < 5 * R + M.n := v'.isLt
    by_cases hv : v'.val < 5 * R
    · exact Or.inl ⟨⟨v'.val / 5, by omega⟩, ⟨v'.val % 5, by omega⟩,
        Fin.ext (by rw [hC_val]; dsimp only; omega)⟩
    · exact Or.inr ⟨⟨v'.val - 5 * R, by omega⟩,
        Fin.ext (by rw [hO_val]; dsimp only; omega)⟩

  
  have hMemE : ∀ ab : Fin M.n × Fin M.n,
      ab ∈ E ↔
        u ab.1 < c_lo ∧ c_hi < u ab.2 ∧
          ∃ t ∈ M.tets, ab.1 ∈ zhTetFinset t ∧ ab.2 ∈ zhTetFinset t := by
    intro ab
    dsimp only [E, pecsBandCrossEdges, c_lo, c_hi]
    rw [List.mem_filter]
    have hGridMem : ab ∈ ((List.finRange M.n).flatMap fun a =>
        (List.finRange M.n).map fun b => (a, b)) :=
      List.mem_flatMap.mpr ⟨ab.1, List.mem_finRange ab.1,
        List.mem_map.mpr ⟨ab.2, List.mem_finRange ab.2, Prod.mk.eta⟩⟩
    simp only [hGridMem, true_and]
    exact @decide_eq_true_iff _ (Classical.propDecidable _)

  let lexLt (p q : Fin M.n × Fin M.n) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)
  have hLexIrrefl : ∀ p : Fin M.n × Fin M.n, ¬ lexLt p p := by
    rintro p (h1 | ⟨_, h2⟩)
    · exact lt_irrefl p.1 h1
    · exact lt_irrefl p.2 h2
  have hLexAsymm : ∀ {p q : Fin M.n × Fin M.n}, lexLt p q → ¬ lexLt q p := by
    rintro p q (h1 | ⟨heq, h2⟩) (g1 | ⟨geq, g2⟩)
    · exact lt_asymm h1 g1
    · rw [geq] at h1; exact lt_irrefl _ h1
    · rw [heq] at g1; exact lt_irrefl _ g1
    · exact lt_asymm h2 g2
  have hPairE : List.Pairwise lexLt E := (hGridLex M.n).filter _
  have hE_lt_of_lex : ∀ {r₁ r₂ : Fin R},
      lexLt (E[r₁.val]'r₁.isLt) (E[r₂.val]'r₂.isLt) → r₁ < r₂ := by
    intro r₁ r₂ hlex
    by_cases hlt : r₁.val < r₂.val
    · exact hlt
    · exfalso
      by_cases heq : r₁.val = r₂.val
      · have hr : r₁ = r₂ := Fin.ext heq
        subst hr
        exact hLexIrrefl _ hlex
      · have hgt : r₂.val < r₁.val := by omega
        have hrev := List.pairwise_iff_getElem.mp hPairE r₂.val r₁.val r₂.isLt r₁.isLt hgt
        exact hLexAsymm hlex hrev
  have hE_inj : ∀ {r₁ r₂ : Fin R},
      E[r₁.val]'r₁.isLt = E[r₂.val]'r₂.isLt → r₁ = r₂ := by
    intro r₁ r₂ heq
    by_cases h1 : r₁.val < r₂.val
    · exfalso
      have hlex := List.pairwise_iff_getElem.mp hPairE r₁.val r₂.val r₁.isLt r₂.isLt h1
      rw [heq] at hlex
      exact hLexIrrefl _ hlex
    · by_cases h2 : r₁.val = r₂.val
      · exact Fin.ext h2
      · exfalso
        have hgt : r₂.val < r₁.val := by omega
        have hlex := List.pairwise_iff_getElem.mp hPairE r₂.val r₁.val r₂.isLt r₁.isLt hgt
        rw [heq] at hlex
        exact hLexIrrefl _ hlex

  
  let cOf (m : Fin 5) : ℝ := c_star + ((m.val : ℝ) - 2) * ε_star
  obtain ⟨htOf, hHtOf_eq⟩ :
      ∃ f : Fin N_n → ℝ,
        (fun v' : Fin N_n =>
          pecsLinEval u ((Fintype.linearCombination ℝ (pecsBandVertImg M u c_star ε_star))
            (Pi.single v' 1))) = f :=
    ⟨_, rfl⟩
  have hHtEval_eq : ∀ v' : Fin N_n,
      pecsLinEval u ((Fintype.linearCombination ℝ (pecsBandVertImg M u c_star ε_star))
        (Pi.single v' 1)) = htOf v' :=
    congrFun hHtOf_eq
  clear hHtOf_eq
  have hc0 : cOf 0 = c_lo := by dsimp only [cOf, c_lo]; norm_num; ring
  have hc2 : cOf 2 = c_star := by dsimp only [cOf]; norm_num
  have hc4 : cOf 4 = c_hi := by dsimp only [cOf, c_hi]; norm_num
  have hc_mono : ∀ {m₁ m₂ : Fin 5}, m₁.val ≤ m₂.val → cOf m₁ ≤ cOf m₂ := by
    intro m₁ m₂ hle
    have hle_r : (m₁.val : ℝ) ≤ (m₂.val : ℝ) := Nat.cast_le.mpr hle
    dsimp only [cOf]
    nlinarith
  have hc_strict : ∀ {m₁ m₂ : Fin 5}, m₁.val < m₂.val → cOf m₁ < cOf m₂ := by
    intro m₁ m₂ hlt
    have hlt_r : (m₁.val : ℝ) < (m₂.val : ℝ) := Nat.cast_lt.mpr hlt
    dsimp only [cOf]
    nlinarith
  have hπ_single : ∀ v' : Fin N_n,
      (Fintype.linearCombination ℝ (pecsBandVertImg M u c_star ε_star))
        (Pi.single v' (1 : ℝ)) = pecsBandVertImg M u c_star ε_star v' := by
    intro v'
    rw [Fintype.linearCombination_apply, Finset.sum_eq_single v']
    · simp
    · intro i _ hiv; simp [Pi.single_eq_of_ne hiv]
    · intro hv'; exact absurd (Finset.mem_univ v') hv'
  have hLin_single : ∀ x : Fin M.n, pecsLinEval u (Pi.single x (1 : ℝ)) = u x := by
    intro x
    dsimp only [pecsLinEval]
    rw [Finset.sum_eq_single x]
    · simp
    · intro i _ hix; simp [Pi.single_eq_of_ne hix]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  have hLin_linear : ∀ (α β : ℝ) (x y : Fin M.n → ℝ),
      pecsLinEval u (α • x + β • y) = α * pecsLinEval u x + β * pecsLinEval u y := by
    intro α β x y
    dsimp only [pecsLinEval]
    calc ∑ i : Fin M.n, u i * (α • x + β • y) i
        = ∑ i : Fin M.n, (α * (u i * x i) + β * (u i * y i)) :=
          Finset.sum_congr rfl (fun i _ => by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
      _ = α * (∑ i : Fin M.n, u i * x i) + β * (∑ i : Fin M.n, u i * y i) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hHtO : ∀ v : Fin M.n, htOf (O v) = u v := by
    intro v
    rw [← hHtEval_eq (O v), hπ_single (O v)]
    dsimp only [pecsBandVertImg]
    have hnot : ¬ ((O v).val < 5 * (pecsBandCrossEdges M u c_star ε_star).length) := by
      change ¬ (5 * R + v.val < 5 * R)
      omega
    rw [dif_neg hnot, hLin_single]
    congr 1
    ext
    change 5 * R + v.val - 5 * R = v.val
    omega
  have hHtC : ∀ (r : Fin R) (m : Fin 5), htOf (C r m) = cOf m := by
    intro r m
    rw [← hHtEval_eq (C r m), hπ_single (C r m)]
    dsimp only [pecsBandVertImg]
    have hlt_c : (C r m).val < 5 * (pecsBandCrossEdges M u c_star ε_star).length := hC_lt r m
    rw [dif_pos hlt_c, hLin_linear, hLin_single, hLin_single]
    have hr_div : (C r m).val / 5 < (pecsBandCrossEdges M u c_star ε_star).length := by
      have := r.isLt; have := m.isLt
      change (5 * r.val + m.val) / 5 < R
      omega
    let ab := (pecsBandCrossEdges M u c_star ε_star)[(C r m).val / 5]'hr_div
    have hab_mem : ab ∈ E := List.getElem_mem hr_div
    obtain ⟨hab1, hab2, _⟩ := (hMemE ab).mp hab_mem
    have hne : u ab.2 - u ab.1 ≠ 0 := by linarith
    have hmod : (C r m).val % 5 = m.val := by
      have := m.isLt
      change (5 * r.val + m.val) % 5 = m.val
      omega
    let cm' : ℝ := c_star + ((((C r m).val % 5 : ℕ) : ℝ) - 2) * ε_star
    have hcm_eq : cm' = cOf m := by
      dsimp only [cm', cOf]
      rw [hmod]
    change ((u ab.2 - cm') / (u ab.2 - u ab.1)) * u ab.1 +
      ((cm' - u ab.1) / (u ab.2 - u ab.1)) * u ab.2 = cOf m
    rw [hcm_eq]
    field_simp [hne]
    ring
  clear hπ_single hLin_single hLin_linear
  have hHtSigma : ∀ x : Fin N_n, htOf x = c_star ↔ ∃ r : Fin R, x = C r 2 := by
    intro x
    constructor
    · intro hx
      rcases hVertDich x with ⟨r, m, rfl⟩ | ⟨v, rfl⟩
      · rw [hHtC r m] at hx
        dsimp only [cOf] at hx
        have hmul0 : ((m.val : ℝ) - 2) * ε_star = 0 := by linarith
        have hsub0 : (m.val : ℝ) - 2 = 0 := (mul_eq_zero.mp hmul0).resolve_right (ne_of_gt hε)
        have hm_real : (m.val : ℝ) = ((2 : ℕ) : ℝ) := by norm_num; linarith
        have hm_val : m.val = 2 := Nat.cast_injective hm_real
        exact ⟨r, congrArg (C r) (Fin.ext hm_val)⟩
      · rw [hHtO v] at hx
        exfalso
        exact hAvoid v ⟨by linarith, by linarith⟩
    · rintro ⟨r, rfl⟩
      rw [hHtC r 2, hc2]

  
  let A_of (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n) : List (Fin M.n) :=
    (List.finRange M.n).filter
      (fun v => @decide (v ∈ zhTetFinset t ∧ u v < c_star - 2 * ε_star) (Classical.propDecidable _))
  let Bp_of (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n) : List (Fin M.n) :=
    (List.finRange M.n).filter
      (fun v => @decide (v ∈ zhTetFinset t ∧ c_star + 2 * ε_star < u v) (Classical.propDecidable _))

  have hSplit5 : ∀ t ∈ M.tets,
      ((∀ v ∈ zhTetFinset t, u v < c_lo) ∧
        pecsBandEmitTets M u c_star ε_star t = [(O t.1, O t.2.1, O t.2.2.1, O t.2.2.2)]) ∨
      ((∀ v ∈ zhTetFinset t, c_hi < u v) ∧
        pecsBandEmitTets M u c_star ε_star t = [(O t.1, O t.2.1, O t.2.2.1, O t.2.2.2)]) ∨
      (∃ (a₀ b₀ b₁ b₂ : Fin M.n) (r₀ r₁ r₂ : Fin R) (posPar : Bool),
        b₀ < b₁ ∧ b₁ < b₂ ∧ r₀ < r₁ ∧ r₁ < r₂ ∧
        u a₀ < c_lo ∧ c_hi < u b₀ ∧ c_hi < u b₁ ∧ c_hi < u b₂ ∧
        zhTetFinset t = {a₀, b₀, b₁, b₂} ∧
        E[r₀.val]'r₀.isLt = (a₀, b₀) ∧
        E[r₁.val]'r₁.isLt = (a₀, b₁) ∧
        E[r₂.val]'r₂.isLt = (a₀, b₂) ∧
        pecsBandEmitTets M u c_star ε_star t =
          [kstOrientFix (O a₀, C r₀ 0, C r₁ 0, C r₂ 0) posPar] ++
          (List.finRange 4).flatMap (fun m =>
            kstPrism3
              (C r₀ ⟨m.val, by omega⟩, C r₁ ⟨m.val, by omega⟩, C r₂ ⟨m.val, by omega⟩)
              (C r₀ ⟨m.val + 1, by omega⟩, C r₁ ⟨m.val + 1, by omega⟩, C r₂ ⟨m.val + 1, by omega⟩)
              posPar) ++
          kstPrism3 (C r₀ 4, C r₁ 4, C r₂ 4) (O b₀, O b₁, O b₂) posPar) ∨
      (∃ (a₀ a₁ a₂ b₀ : Fin M.n) (r₀ r₁ r₂ : Fin R) (posPar : Bool),
        a₀ < a₁ ∧ a₁ < a₂ ∧ r₀ < r₁ ∧ r₁ < r₂ ∧
        u a₀ < c_lo ∧ u a₁ < c_lo ∧ u a₂ < c_lo ∧ c_hi < u b₀ ∧
        zhTetFinset t = {a₀, a₁, a₂, b₀} ∧
        E[r₀.val]'r₀.isLt = (a₀, b₀) ∧
        E[r₁.val]'r₁.isLt = (a₁, b₀) ∧
        E[r₂.val]'r₂.isLt = (a₂, b₀) ∧
        pecsBandEmitTets M u c_star ε_star t =
          kstPrism3 (C r₀ 0, C r₁ 0, C r₂ 0) (O a₀, O a₁, O a₂) (!posPar) ++
          (List.finRange 4).flatMap (fun m =>
            kstPrism3
              (C r₀ ⟨m.val, by omega⟩, C r₁ ⟨m.val, by omega⟩, C r₂ ⟨m.val, by omega⟩)
              (C r₀ ⟨m.val + 1, by omega⟩, C r₁ ⟨m.val + 1, by omega⟩, C r₂ ⟨m.val + 1, by omega⟩)
              posPar) ++
          [kstOrientFix (C r₀ 4, C r₁ 4, C r₂ 4, O b₀) posPar]) ∨
      (∃ (a₀ a₁ b₀ b₁ : Fin M.n) (r₀₀ r₀₁ r₁₀ r₁₁ : Fin R) (posPar : Bool),
        a₀ < a₁ ∧ b₀ < b₁ ∧ r₀₀ < r₀₁ ∧ r₀₁ < r₁₀ ∧ r₁₀ < r₁₁ ∧
        u a₀ < c_lo ∧ u a₁ < c_lo ∧ c_hi < u b₀ ∧ c_hi < u b₁ ∧
        zhTetFinset t = {a₀, a₁, b₀, b₁} ∧
        E[r₀₀.val]'r₀₀.isLt = (a₀, b₀) ∧
        E[r₀₁.val]'r₀₁.isLt = (a₀, b₁) ∧
        E[r₁₀.val]'r₁₀.isLt = (a₁, b₀) ∧
        E[r₁₁.val]'r₁₁.isLt = (a₁, b₁) ∧
        pecsBandEmitTets M u c_star ε_star t =
          kstPrism3 (C r₀₀ 0, C r₀₁ 0, O a₀) (C r₁₀ 0, C r₁₁ 0, O a₁) posPar ++
          (List.finRange 4).flatMap (fun m =>
            kstPrism3
              (C r₀₀ ⟨m.val, by omega⟩, C r₀₁ ⟨m.val, by omega⟩, C r₁₁ ⟨m.val, by omega⟩)
              (C r₀₀ ⟨m.val + 1, by omega⟩, C r₀₁ ⟨m.val + 1, by omega⟩, C r₁₁ ⟨m.val + 1, by omega⟩)
              posPar ++
            kstPrism3
              (C r₀₀ ⟨m.val, by omega⟩, C r₁₀ ⟨m.val, by omega⟩, C r₁₁ ⟨m.val, by omega⟩)
              (C r₀₀ ⟨m.val + 1, by omega⟩, C r₁₀ ⟨m.val + 1, by omega⟩, C r₁₁ ⟨m.val + 1, by omega⟩)
              (!posPar)) ++
          kstPrism3 (C r₀₀ 4, C r₁₀ 4, O b₀) (C r₀₁ 4, C r₁₁ 4, O b₁) posPar) := by
    intro t ht
    have hMemA : ∀ v : Fin M.n, v ∈ A_of t ↔ v ∈ zhTetFinset t ∧ u v < c_lo :=
      fun v => hDecMem M.n (fun w => w ∈ zhTetFinset t ∧ u w < c_star - 2 * ε_star) v
    have hMemBp : ∀ v : Fin M.n, v ∈ Bp_of t ↔ v ∈ zhTetFinset t ∧ c_hi < u v :=
      fun v => hDecMem M.n (fun w => w ∈ zhTetFinset t ∧ c_star + 2 * ε_star < u w) v
    have hNodA : (A_of t).Nodup := (List.nodup_finRange M.n).filter _
    have hNodBp : (Bp_of t).Nodup := (List.nodup_finRange M.n).filter _
    have hPairA : List.Pairwise (· < ·) (A_of t) := (List.pairwise_lt_finRange M.n).filter _
    have hPairBp : List.Pairwise (· < ·) (Bp_of t) := (List.pairwise_lt_finRange M.n).filter _
    have hDisjAB : Disjoint (A_of t).toFinset (Bp_of t).toFinset := by
      rw [Finset.disjoint_left]
      intro v hvA hvB
      rw [List.mem_toFinset, hMemA] at hvA
      rw [List.mem_toFinset, hMemBp] at hvB
      linarith
    have hUnionAB : (A_of t).toFinset ∪ (Bp_of t).toFinset = zhTetFinset t := by
      ext v
      simp only [Finset.mem_union, List.mem_toFinset, hMemA, hMemBp]
      constructor
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
      · intro hv
        rcases hAvoid' v with hlo | hhi
        · exact Or.inl ⟨hv, hlo⟩
        · exact Or.inr ⟨hv, hhi⟩
    have hLenSum : (A_of t).length + (Bp_of t).length = 4 := by
      have hcard := hCard4 t ht
      rw [← hUnionAB, Finset.card_union_of_disjoint hDisjAB,
          List.toFinset_card_of_nodup hNodA, List.toFinset_card_of_nodup hNodBp] at hcard
      exact hcard
    have hEmitEq : pecsBandEmitTets M u c_star ε_star t =
        let rawPar := kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2
        match A_of t, Bp_of t with
        | [_, _, _, _], [] => [(O t.1, O t.2.1, O t.2.2.1, O t.2.2.2)]
        | [], [_, _, _, _] => [(O t.1, O t.2.1, O t.2.2.1, O t.2.2.2)]
        | [a₀], [b₀, b₁, b₂] =>
            let posPar := decide (rawPar = kstInvCount4 a₀.val b₀.val b₁.val b₂.val % 2)
            match kstFindFin E (a₀, b₀), kstFindFin E (a₀, b₁), kstFindFin E (a₀, b₂) with
            | some r₀, some r₁, some r₂ =>
                [kstOrientFix (O a₀, C r₀ 0, C r₁ 0, C r₂ 0) posPar] ++
                (List.finRange 4).flatMap (fun m =>
                  let m0 : Fin 5 := ⟨m.val, by omega⟩
                  let m1 : Fin 5 := ⟨m.val + 1, by omega⟩
                  kstPrism3 (C r₀ m0, C r₁ m0, C r₂ m0) (C r₀ m1, C r₁ m1, C r₂ m1) posPar) ++
                kstPrism3 (C r₀ 4, C r₁ 4, C r₂ 4) (O b₀, O b₁, O b₂) posPar
            | _, _, _ => []
        | [a₀, a₁, a₂], [b₀] =>
            let posPar := decide (rawPar = kstInvCount4 a₀.val a₁.val a₂.val b₀.val % 2)
            match kstFindFin E (a₀, b₀), kstFindFin E (a₁, b₀), kstFindFin E (a₂, b₀) with
            | some r₀, some r₁, some r₂ =>
                kstPrism3 (C r₀ 0, C r₁ 0, C r₂ 0) (O a₀, O a₁, O a₂) (!posPar) ++
                (List.finRange 4).flatMap (fun m =>
                  let m0 : Fin 5 := ⟨m.val, by omega⟩
                  let m1 : Fin 5 := ⟨m.val + 1, by omega⟩
                  kstPrism3 (C r₀ m0, C r₁ m0, C r₂ m0) (C r₀ m1, C r₁ m1, C r₂ m1) posPar) ++
                [kstOrientFix (C r₀ 4, C r₁ 4, C r₂ 4, O b₀) posPar]
            | _, _, _ => []
        | [a₀, a₁], [b₀, b₁] =>
            let posPar := decide (rawPar = kstInvCount4 a₀.val a₁.val b₀.val b₁.val % 2)
            match kstFindFin E (a₀, b₀), kstFindFin E (a₀, b₁),
                  kstFindFin E (a₁, b₀), kstFindFin E (a₁, b₁) with
            | some r₀₀, some r₀₁, some r₁₀, some r₁₁ =>
                kstPrism3 (C r₀₀ 0, C r₀₁ 0, O a₀) (C r₁₀ 0, C r₁₁ 0, O a₁) posPar ++
                (List.finRange 4).flatMap (fun m =>
                  let m0 : Fin 5 := ⟨m.val, by omega⟩
                  let m1 : Fin 5 := ⟨m.val + 1, by omega⟩
                  kstPrism3 (C r₀₀ m0, C r₀₁ m0, C r₁₁ m0) (C r₀₀ m1, C r₀₁ m1, C r₁₁ m1) posPar ++
                  kstPrism3 (C r₀₀ m0, C r₁₀ m0, C r₁₁ m0) (C r₀₀ m1, C r₁₀ m1, C r₁₁ m1) (!posPar)) ++
                kstPrism3 (C r₀₀ 4, C r₁₀ 4, O b₀) (C r₀₁ 4, C r₁₁ 4, O b₁) posPar
            | _, _, _, _ => []
        | _, _ => [] := rfl
    rcases hA : A_of t with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | ⟨a₄, restA⟩⟩⟩⟩⟩
    · 
      rw [hA] at hLenSum
      rcases hBp : Bp_of t with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, _ | ⟨b₄, restB⟩⟩⟩⟩⟩ <;>
        (rw [hBp] at hLenSum; try (simp only [List.length] at hLenSum; omega))
      refine Or.inr (Or.inl ⟨?_, ?_⟩)
      · intro v hv
        rw [← hUnionAB, hA] at hv
        simp only [List.toFinset_nil, Finset.empty_union, List.mem_toFinset] at hv
        exact ((hMemBp v).mp hv).2
      · rw [hEmitEq, hA, hBp]
    · 
      rw [hA] at hLenSum
      rcases hBp : Bp_of t with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, restB⟩⟩⟩⟩ <;>
        (rw [hBp] at hLenSum; try (simp only [List.length] at hLenSum; omega))
      rw [hBp] at hPairBp
      have hb01 : b₀ < b₁ := (List.pairwise_cons.mp hPairBp).1 b₁ (by simp)
      have hb12 : b₁ < b₂ := (List.pairwise_cons.mp (List.pairwise_cons.mp hPairBp).2).1 b₂ (by simp)
      have ha₀_mem : a₀ ∈ zhTetFinset t ∧ u a₀ < c_lo := (hMemA a₀).mp (by rw [hA]; simp)
      have hb₀_mem : b₀ ∈ zhTetFinset t ∧ c_hi < u b₀ := (hMemBp b₀).mp (by rw [hBp]; simp)
      have hb₁_mem : b₁ ∈ zhTetFinset t ∧ c_hi < u b₁ := (hMemBp b₁).mp (by rw [hBp]; simp)
      have hb₂_mem : b₂ ∈ zhTetFinset t ∧ c_hi < u b₂ := (hMemBp b₂).mp (by rw [hBp]; simp)
      obtain ⟨r₀, hr₀, hEr₀⟩ := hFindMem E (a₀, b₀)
        ((hMemE (a₀, b₀)).mpr ⟨ha₀_mem.2, hb₀_mem.2, t, ht, ha₀_mem.1, hb₀_mem.1⟩)
      obtain ⟨r₁, hr₁, hEr₁⟩ := hFindMem E (a₀, b₁)
        ((hMemE (a₀, b₁)).mpr ⟨ha₀_mem.2, hb₁_mem.2, t, ht, ha₀_mem.1, hb₁_mem.1⟩)
      obtain ⟨r₂, hr₂, hEr₂⟩ := hFindMem E (a₀, b₂)
        ((hMemE (a₀, b₂)).mpr ⟨ha₀_mem.2, hb₂_mem.2, t, ht, ha₀_mem.1, hb₂_mem.1⟩)
      have hr01 : r₀ < r₁ := hE_lt_of_lex (by rw [hEr₀, hEr₁]; exact Or.inr ⟨rfl, hb01⟩)
      have hr12 : r₁ < r₂ := hE_lt_of_lex (by rw [hEr₁, hEr₂]; exact Or.inr ⟨rfl, hb12⟩)
      have hs_eq : zhTetFinset t = {a₀, b₀, b₁, b₂} := by
        rw [← hUnionAB, hA, hBp]; exact hUnion13 a₀ b₀ b₁ b₂
      refine Or.inr (Or.inr (Or.inl ⟨a₀, b₀, b₁, b₂, r₀, r₁, r₂,
        decide (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2 =
          kstInvCount4 a₀.val b₀.val b₁.val b₂.val % 2),
        hb01, hb12, hr01, hr12, ha₀_mem.2, hb₀_mem.2, hb₁_mem.2, hb₂_mem.2,
        hs_eq, hEr₀, hEr₁, hEr₂, ?_⟩))
      rw [hEmitEq, hA, hBp]
      dsimp only
      rw [hr₀, hr₁, hr₂]
    · 
      rw [hA] at hLenSum
      rcases hBp : Bp_of t with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, restB⟩⟩⟩ <;>
        (rw [hBp] at hLenSum; try (simp only [List.length] at hLenSum; omega))
      rw [hA] at hPairA
      rw [hBp] at hPairBp
      have ha01 : a₀ < a₁ := (List.pairwise_cons.mp hPairA).1 a₁ (by simp)
      have hb01 : b₀ < b₁ := (List.pairwise_cons.mp hPairBp).1 b₁ (by simp)
      have ha₀_mem : a₀ ∈ zhTetFinset t ∧ u a₀ < c_lo := (hMemA a₀).mp (by rw [hA]; simp)
      have ha₁_mem : a₁ ∈ zhTetFinset t ∧ u a₁ < c_lo := (hMemA a₁).mp (by rw [hA]; simp)
      have hb₀_mem : b₀ ∈ zhTetFinset t ∧ c_hi < u b₀ := (hMemBp b₀).mp (by rw [hBp]; simp)
      have hb₁_mem : b₁ ∈ zhTetFinset t ∧ c_hi < u b₁ := (hMemBp b₁).mp (by rw [hBp]; simp)
      obtain ⟨r₀₀, hr₀₀, hEr₀₀⟩ := hFindMem E (a₀, b₀)
        ((hMemE (a₀, b₀)).mpr ⟨ha₀_mem.2, hb₀_mem.2, t, ht, ha₀_mem.1, hb₀_mem.1⟩)
      obtain ⟨r₀₁, hr₀₁, hEr₀₁⟩ := hFindMem E (a₀, b₁)
        ((hMemE (a₀, b₁)).mpr ⟨ha₀_mem.2, hb₁_mem.2, t, ht, ha₀_mem.1, hb₁_mem.1⟩)
      obtain ⟨r₁₀, hr₁₀, hEr₁₀⟩ := hFindMem E (a₁, b₀)
        ((hMemE (a₁, b₀)).mpr ⟨ha₁_mem.2, hb₀_mem.2, t, ht, ha₁_mem.1, hb₀_mem.1⟩)
      obtain ⟨r₁₁, hr₁₁, hEr₁₁⟩ := hFindMem E (a₁, b₁)
        ((hMemE (a₁, b₁)).mpr ⟨ha₁_mem.2, hb₁_mem.2, t, ht, ha₁_mem.1, hb₁_mem.1⟩)
      have hr00_01 : r₀₀ < r₀₁ := hE_lt_of_lex (by rw [hEr₀₀, hEr₀₁]; exact Or.inr ⟨rfl, hb01⟩)
      have hr01_10 : r₀₁ < r₁₀ := hE_lt_of_lex (by rw [hEr₀₁, hEr₁₀]; exact Or.inl ha01)
      have hr10_11 : r₁₀ < r₁₁ := hE_lt_of_lex (by rw [hEr₁₀, hEr₁₁]; exact Or.inr ⟨rfl, hb01⟩)
      have hs_eq : zhTetFinset t = {a₀, a₁, b₀, b₁} := by
        rw [← hUnionAB, hA, hBp]; exact hUnion22 a₀ a₁ b₀ b₁
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨a₀, a₁, b₀, b₁, r₀₀, r₀₁, r₁₀, r₁₁,
        decide (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2 =
          kstInvCount4 a₀.val a₁.val b₀.val b₁.val % 2),
        ha01, hb01, hr00_01, hr01_10, hr10_11,
        ha₀_mem.2, ha₁_mem.2, hb₀_mem.2, hb₁_mem.2,
        hs_eq, hEr₀₀, hEr₀₁, hEr₁₀, hEr₁₁, ?_⟩)))
      rw [hEmitEq, hA, hBp]
      dsimp only
      rw [hr₀₀, hr₀₁, hr₁₀, hr₁₁]
    · 
      rw [hA] at hLenSum
      rcases hBp : Bp_of t with _ | ⟨b₀, _ | ⟨b₁, restB⟩⟩ <;>
        (rw [hBp] at hLenSum; try (simp only [List.length] at hLenSum; omega))
      rw [hA] at hPairA
      have ha01 : a₀ < a₁ := (List.pairwise_cons.mp hPairA).1 a₁ (by simp)
      have ha12 : a₁ < a₂ := (List.pairwise_cons.mp (List.pairwise_cons.mp hPairA).2).1 a₂ (by simp)
      have ha₀_mem : a₀ ∈ zhTetFinset t ∧ u a₀ < c_lo := (hMemA a₀).mp (by rw [hA]; simp)
      have ha₁_mem : a₁ ∈ zhTetFinset t ∧ u a₁ < c_lo := (hMemA a₁).mp (by rw [hA]; simp)
      have ha₂_mem : a₂ ∈ zhTetFinset t ∧ u a₂ < c_lo := (hMemA a₂).mp (by rw [hA]; simp)
      have hb₀_mem : b₀ ∈ zhTetFinset t ∧ c_hi < u b₀ := (hMemBp b₀).mp (by rw [hBp]; simp)
      obtain ⟨r₀, hr₀, hEr₀⟩ := hFindMem E (a₀, b₀)
        ((hMemE (a₀, b₀)).mpr ⟨ha₀_mem.2, hb₀_mem.2, t, ht, ha₀_mem.1, hb₀_mem.1⟩)
      obtain ⟨r₁, hr₁, hEr₁⟩ := hFindMem E (a₁, b₀)
        ((hMemE (a₁, b₀)).mpr ⟨ha₁_mem.2, hb₀_mem.2, t, ht, ha₁_mem.1, hb₀_mem.1⟩)
      obtain ⟨r₂, hr₂, hEr₂⟩ := hFindMem E (a₂, b₀)
        ((hMemE (a₂, b₀)).mpr ⟨ha₂_mem.2, hb₀_mem.2, t, ht, ha₂_mem.1, hb₀_mem.1⟩)
      have hr01 : r₀ < r₁ := hE_lt_of_lex (by rw [hEr₀, hEr₁]; exact Or.inl ha01)
      have hr12 : r₁ < r₂ := hE_lt_of_lex (by rw [hEr₁, hEr₂]; exact Or.inl ha12)
      have hs_eq : zhTetFinset t = {a₀, a₁, a₂, b₀} := by
        rw [← hUnionAB, hA, hBp]; exact hUnion31 a₀ a₁ a₂ b₀
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨a₀, a₁, a₂, b₀, r₀, r₁, r₂,
        decide (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2 =
          kstInvCount4 a₀.val a₁.val a₂.val b₀.val % 2),
        ha01, ha12, hr01, hr12, ha₀_mem.2, ha₁_mem.2, ha₂_mem.2, hb₀_mem.2,
        hs_eq, hEr₀, hEr₁, hEr₂, ?_⟩)))
      rw [hEmitEq, hA, hBp]
      dsimp only
      rw [hr₀, hr₁, hr₂]
    · 
      rw [hA] at hLenSum
      rcases hBp : Bp_of t with _ | ⟨b₀, restB⟩ <;>
        (rw [hBp] at hLenSum; try (simp only [List.length] at hLenSum; omega))
      refine Or.inl ⟨?_, ?_⟩
      · intro v hv
        rw [← hUnionAB, hBp] at hv
        simp only [List.toFinset_nil, Finset.union_empty, List.mem_toFinset] at hv
        exact ((hMemA v).mp hv).2
      · rw [hEmitEq, hA, hBp]
    · 
      rw [hA] at hLenSum
      simp only [List.length] at hLenSum
      omega
  clear A_of Bp_of hGridLex hDecMem hFindSome hFindMem lexLt hLexIrrefl hLexAsymm hPairE
    hE_lt_of_lex hUnion13 hUnion22 hUnion31

  
  have hSlabPrismProps : ∀ (r₀ r₁ r₂ : Fin R) (m : Fin 4) (posPar : Bool),
      r₀ < r₁ → r₁ < r₂ →
      let m0 : Fin 5 := ⟨m.val, by omega⟩
      let m1 : Fin 5 := ⟨m.val + 1, by omega⟩
      let P := kstPrism3 (C r₀ m0, C r₁ m0, C r₂ m0) (C r₀ m1, C r₁ m1, C r₂ m1) posPar
      (P.map zhTetFinset).Nodup ∧
      (∀ τ ∈ P, (zhTetFinset τ).card = 4 ∧
        C r₀ m0 ∈ zhTetFinset τ ∧ C r₂ m1 ∈ zhTetFinset τ ∧
        (∀ x ∈ zhTetFinset τ,
          x = C r₀ m0 ∨ x = C r₁ m0 ∨ x = C r₂ m0 ∨
          x = C r₀ m1 ∨ x = C r₁ m1 ∨ x = C r₂ m1) ∧
        (zhTetFinset τ = {C r₀ m0, C r₁ m0, C r₂ m0, C r₂ m1} ∨
         zhTetFinset τ = {C r₀ m0, C r₁ m0, C r₂ m1, C r₁ m1} ∨
         zhTetFinset τ = {C r₀ m0, C r₀ m1, C r₁ m1, C r₂ m1})) ∧
      (∀ z : Fin N_n,
        (z = C r₀ m0 ∨ z = C r₁ m0 ∨ z = C r₂ m0 ∨
         z = C r₀ m1 ∨ z = C r₁ m1 ∨ z = C r₂ m1) →
        ∃ τ ∈ P, z ∈ zhTetFinset τ) := by
    intro r₀ r₁ r₂ m posPar hr01 hr12 m0 m1 P
    have hm : m.val < 4 := m.isLt
    have h01 : r₀.val < r₁.val := hr01
    have h12 : r₁.val < r₂.val := hr12
    exact hPrism6 (C r₀ m0) (C r₁ m0) (C r₂ m0) (C r₀ m1) (C r₁ m1) (C r₂ m1) posPar
      (by rw [hC_val, hC_val]; dsimp only [m0]; omega)
      (by rw [hC_val, hC_val]; dsimp only [m0]; omega)
      (by rw [hC_val, hC_val]; dsimp only [m0, m1]; omega)
      (by rw [hC_val, hC_val]; dsimp only [m0, m1]; omega)
      (by rw [hC_val, hC_val]; dsimp only [m0, m1]; omega)
      (by rw [hC_val, hC_val]; dsimp only [m0]; omega)
      (by rw [hC_val, hC_val]; dsimp only [m0, m1]; omega)
      (by rw [hC_val, hC_val]; dsimp only [m0, m1]; omega)
      (by rw [hC_val, hC_val]; dsimp only [m0, m1]; omega)
      (by rw [hC_val, hC_val]; dsimp only [m0, m1]; omega)
      (by rw [hC_val, hC_val]; dsimp only [m0, m1]; omega)
      (by rw [hC_val, hC_val]; dsimp only [m0, m1]; omega)
      (by rw [hC_val, hC_val]; dsimp only [m1]; omega)
      (by rw [hC_val, hC_val]; dsimp only [m1]; omega)
      (by rw [hC_val, hC_val]; dsimp only [m1]; omega)

  have hTowerSlabsNodup : ∀ (r₀ r₁ r₂ : Fin R) (posPar : Bool),
      r₀ < r₁ → r₁ < r₂ →
      (((List.finRange 4).flatMap (fun m =>
        kstPrism3
          (C r₀ ⟨m.val, by omega⟩, C r₁ ⟨m.val, by omega⟩, C r₂ ⟨m.val, by omega⟩)
          (C r₀ ⟨m.val + 1, by omega⟩, C r₁ ⟨m.val + 1, by omega⟩, C r₂ ⟨m.val + 1, by omega⟩)
          posPar)).map zhTetFinset).Nodup := by
    intro r₀ r₁ r₂ posPar hr01 hr12
    rw [List.map_flatMap]
    refine hNodup_flatMap4 _
      (fun m => (hSlabPrismProps r₀ r₁ r₂ m posPar hr01 hr12).1) ?_
    intro m₁ m₂ hlt S hS1 hS2
    rcases List.mem_map.mp hS1 with ⟨τ₁, hτ₁, hS_eq1⟩
    rcases List.mem_map.mp hS2 with ⟨τ₂, hτ₂, hS_eq2⟩
    have hP1 := (hSlabPrismProps r₀ r₁ r₂ m₁ posPar hr01 hr12).2.1 τ₁ hτ₁
    have hP2 := (hSlabPrismProps r₀ r₁ r₂ m₂ posPar hr01 hr12).2.1 τ₂ hτ₂
    have hT2_in : C r₂ ⟨m₂.val + 1, by omega⟩ ∈ zhTetFinset τ₁ := by
      rw [hS_eq1, ← hS_eq2]
      exact hP2.2.2.1
    have hSix := hP1.2.2.2.1 _ hT2_in
    have hm1 := m₁.isLt; have hm2 := m₂.isLt
    rcases hSix with h | h | h | h | h | h <;>
      (have hv := (hC_inj h).2; have hvv := congrArg Fin.val hv; dsimp only at hvv; omega)

  
  have hN_ne : tets_sl ≠ [] := by
    obtain ⟨t₀, ht₀⟩ := List.exists_mem_of_ne_nil M.tets hNe
    have hEmitNe : pecsBandEmitTets M u c_star ε_star t₀ ≠ [] := by
      rcases hSplit5 t₀ ht₀ with ⟨_, hE0⟩ | ⟨_, hE0⟩ |
          ⟨a₀, b₀, b₁, b₂, r₀, r₁, r₂, posPar, _, _, _, _, _, _, _, _, _, _, _, _, hE0⟩ |
          ⟨a₀, a₁, a₂, b₀, r₀, r₁, r₂, posPar, _, _, _, _, _, _, _, _, _, _, _, _, hE0⟩ |
          ⟨a₀, a₁, b₀, b₁, r₀₀, r₀₁, r₁₀, r₁₁, posPar, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hE0⟩ <;>
        (rw [hE0]; simp [kstPrism3])
    obtain ⟨t', ht'⟩ := List.exists_mem_of_ne_nil _ hEmitNe
    exact hTetsNe_of_mem ((hMemTetsSl t').mpr ⟨t₀, ht₀, ht'⟩)

  
  have hLocNodupAndCard4 :
      (∀ t ∈ M.tets, ((pecsBandEmitTets M u c_star ε_star t).map zhTetFinset).Nodup) ∧
      (∀ t' ∈ tets_sl, (zhTetFinset t').card = 4) := by
    have hPerTet : ∀ t ∈ M.tets,
        ((pecsBandEmitTets M u c_star ε_star t).map zhTetFinset).Nodup ∧
        (∀ t' ∈ pecsBandEmitTets M u c_star ε_star t, (zhTetFinset t').card = 4) := by
      intro t ht
      rcases hSplit5 t ht with ⟨_, hE0⟩ | ⟨_, hE0⟩ |
          ⟨a₀, b₀, b₁, b₂, r₀, r₁, r₂, posPar, hb01, hb12, hr01, hr12,
           hua₀, hub₀, hub₁, hub₂, _, _, _, _, hE0⟩ |
          ⟨a₀, a₁, a₂, b₀, r₀, r₁, r₂, posPar, ha01, ha12, hr01, hr12,
           hua₀, hua₁, hua₂, hub₀, _, _, _, _, hE0⟩ |
          ⟨a₀, a₁, b₀, b₁, r₀₀, r₀₁, r₁₀, r₁₁, posPar, ha01, hb01, hr00_01, hr01_10, hr10_11,
           hua₀, hua₁, hub₀, hub₁, _, _, _, _, _, hE0⟩
      · 
        rw [hE0]
        obtain ⟨n01, n02, n03, n12, n13, n23⟩ := hNeOfCard4 t (hCard4 t ht)
        refine ⟨by simp, fun t' ht' => ?_⟩
        simp only [List.mem_singleton] at ht'
        subst ht'
        exact hCardTet4 _
          (fun h => n01 (Fin.ext (by dsimp only at h; rw [hO_val, hO_val] at h; omega)))
          (fun h => n02 (Fin.ext (by dsimp only at h; rw [hO_val, hO_val] at h; omega)))
          (fun h => n03 (Fin.ext (by dsimp only at h; rw [hO_val, hO_val] at h; omega)))
          (fun h => n12 (Fin.ext (by dsimp only at h; rw [hO_val, hO_val] at h; omega)))
          (fun h => n13 (Fin.ext (by dsimp only at h; rw [hO_val, hO_val] at h; omega)))
          (fun h => n23 (Fin.ext (by dsimp only at h; rw [hO_val, hO_val] at h; omega)))
      · 
        rw [hE0]
        obtain ⟨n01, n02, n03, n12, n13, n23⟩ := hNeOfCard4 t (hCard4 t ht)
        refine ⟨by simp, fun t' ht' => ?_⟩
        simp only [List.mem_singleton] at ht'
        subst ht'
        exact hCardTet4 _
          (fun h => n01 (Fin.ext (by dsimp only at h; rw [hO_val, hO_val] at h; omega)))
          (fun h => n02 (Fin.ext (by dsimp only at h; rw [hO_val, hO_val] at h; omega)))
          (fun h => n03 (Fin.ext (by dsimp only at h; rw [hO_val, hO_val] at h; omega)))
          (fun h => n12 (Fin.ext (by dsimp only at h; rw [hO_val, hO_val] at h; omega)))
          (fun h => n13 (Fin.ext (by dsimp only at h; rw [hO_val, hO_val] at h; omega)))
          (fun h => n23 (Fin.ext (by dsimp only at h; rw [hO_val, hO_val] at h; omega)))
      · 
        rw [hE0]
        have hTop := hPrism6 (C r₀ 4) (C r₁ 4) (C r₂ 4) (O b₀) (O b₁) (O b₂) posPar
          (by rw [hC_val, hC_val]; have : r₀.val < r₁.val := hr01; omega)
          (by rw [hC_val, hC_val]; have : r₀.val < r₁.val := hr01; have : r₁.val < r₂.val := hr12; omega)
          (by have := hC_lt r₀ 4; have := hO_ge b₀; omega)
          (by have := hC_lt r₀ 4; have := hO_ge b₁; omega)
          (by have := hC_lt r₀ 4; have := hO_ge b₂; omega)
          (by rw [hC_val, hC_val]; have : r₁.val < r₂.val := hr12; omega)
          (by have := hC_lt r₁ 4; have := hO_ge b₀; omega)
          (by have := hC_lt r₁ 4; have := hO_ge b₁; omega)
          (by have := hC_lt r₁ 4; have := hO_ge b₂; omega)
          (by have := hC_lt r₂ 4; have := hO_ge b₀; omega)
          (by have := hC_lt r₂ 4; have := hO_ge b₁; omega)
          (by have := hC_lt r₂ 4; have := hO_ge b₂; omega)
          (by rw [hO_val, hO_val]; have : b₀.val < b₁.val := hb01; omega)
          (by rw [hO_val, hO_val]; have : b₀.val < b₁.val := hb01; have : b₁.val < b₂.val := hb12; omega)
          (by rw [hO_val, hO_val]; have : b₁.val < b₂.val := hb12; omega)
        have hBotCard : (zhTetFinset (kstOrientFix (O a₀, C r₀ 0, C r₁ 0, C r₂ 0) posPar)).card = 4 := by
          rw [hOrientFinset]
          exact hCardTet4 _
            (by dsimp only; have := hO_ge a₀; have := hC_lt r₀ 0; omega)
            (by dsimp only; have := hO_ge a₀; have := hC_lt r₁ 0; omega)
            (by dsimp only; have := hO_ge a₀; have := hC_lt r₂ 0; omega)
            (by dsimp only; rw [hC_val, hC_val]; have : r₀.val < r₁.val := hr01; omega)
            (by dsimp only; rw [hC_val, hC_val]; have : r₀.val < r₁.val := hr01; have : r₁.val < r₂.val := hr12; omega)
            (by dsimp only; rw [hC_val, hC_val]; have : r₁.val < r₂.val := hr12; omega)
        refine ⟨?_, ?_⟩
        · rw [List.map_append, List.map_append]
          refine hNodup_app3 (by simp) (hTowerSlabsNodup r₀ r₁ r₂ posPar hr01 hr12) hTop.1
            ?_ ?_ ?_
          · intro S hS1 hS2
            simp only [List.map_cons, List.map_nil, List.mem_singleton] at hS1
            rcases List.mem_map.mp hS2 with ⟨τ, hτ, hSeq⟩
            rcases List.mem_flatMap.mp hτ with ⟨m, _, hτm⟩
            have hOa : O a₀ ∈ zhTetFinset τ := by
              rw [hSeq, hS1, hOrientFinset]; simp [zhTetFinset]
            have hSix := ((hSlabPrismProps r₀ r₁ r₂ m posPar hr01 hr12).2.1 τ hτm).2.2.2.1 _ hOa
            rcases hSix with h | h | h | h | h | h <;> exact hC_ne_O _ _ _ h.symm
          · intro S hS1 hS3
            simp only [List.map_cons, List.map_nil, List.mem_singleton] at hS1
            rcases List.mem_map.mp hS3 with ⟨τ, hτ, hSeq⟩
            have hOa : O a₀ ∈ zhTetFinset τ := by
              rw [hSeq, hS1, hOrientFinset]; simp [zhTetFinset]
            have hSix := (hTop.2.1 τ hτ).2.2.2.1 _ hOa
            rcases hSix with h | h | h | h | h | h
            · exact hC_ne_O _ _ _ h.symm
            · exact hC_ne_O _ _ _ h.symm
            · exact hC_ne_O _ _ _ h.symm
            · have heq := hO_inj h; subst heq; linarith
            · have heq := hO_inj h; subst heq; linarith
            · have heq := hO_inj h; subst heq; linarith
          · intro S hS2 hS3
            rcases List.mem_map.mp hS2 with ⟨τ₂, hτ₂, hSeq2⟩
            rcases List.mem_flatMap.mp hτ₂ with ⟨m, _, hτm⟩
            rcases List.mem_map.mp hS3 with ⟨τ₃, hτ₃, hSeq3⟩
            have hOb₂ : O b₂ ∈ zhTetFinset τ₂ := by
              rw [hSeq2, ← hSeq3]; exact (hTop.2.1 τ₃ hτ₃).2.2.1
            have hSix := ((hSlabPrismProps r₀ r₁ r₂ m posPar hr01 hr12).2.1 τ₂ hτm).2.2.2.1 _ hOb₂
            rcases hSix with h | h | h | h | h | h <;> exact hC_ne_O _ _ _ h.symm
        · intro t' ht'
          rcases List.mem_append.mp ht' with ht12 | ht3
          · rcases List.mem_append.mp ht12 with ht1 | ht2
            · simp only [List.mem_singleton] at ht1; subst ht1; exact hBotCard
            · rcases List.mem_flatMap.mp ht2 with ⟨m, _, htm⟩
              exact ((hSlabPrismProps r₀ r₁ r₂ m posPar hr01 hr12).2.1 t' htm).1
          · exact (hTop.2.1 t' ht3).1
      · 
        rw [hE0]
        have hBot := hPrism6 (C r₀ 0) (C r₁ 0) (C r₂ 0) (O a₀) (O a₁) (O a₂) (!posPar)
          (by rw [hC_val, hC_val]; have : r₀.val < r₁.val := hr01; omega)
          (by rw [hC_val, hC_val]; have : r₀.val < r₁.val := hr01; have : r₁.val < r₂.val := hr12; omega)
          (by have := hC_lt r₀ 0; have := hO_ge a₀; omega)
          (by have := hC_lt r₀ 0; have := hO_ge a₁; omega)
          (by have := hC_lt r₀ 0; have := hO_ge a₂; omega)
          (by rw [hC_val, hC_val]; have : r₁.val < r₂.val := hr12; omega)
          (by have := hC_lt r₁ 0; have := hO_ge a₀; omega)
          (by have := hC_lt r₁ 0; have := hO_ge a₁; omega)
          (by have := hC_lt r₁ 0; have := hO_ge a₂; omega)
          (by have := hC_lt r₂ 0; have := hO_ge a₀; omega)
          (by have := hC_lt r₂ 0; have := hO_ge a₁; omega)
          (by have := hC_lt r₂ 0; have := hO_ge a₂; omega)
          (by rw [hO_val, hO_val]; have : a₀.val < a₁.val := ha01; omega)
          (by rw [hO_val, hO_val]; have : a₀.val < a₁.val := ha01; have : a₁.val < a₂.val := ha12; omega)
          (by rw [hO_val, hO_val]; have : a₁.val < a₂.val := ha12; omega)
        have hTopCard : (zhTetFinset (kstOrientFix (C r₀ 4, C r₁ 4, C r₂ 4, O b₀) posPar)).card = 4 := by
          rw [hOrientFinset]
          exact hCardTet4 _
            (by dsimp only; rw [hC_val, hC_val]; have : r₀.val < r₁.val := hr01; omega)
            (by dsimp only; rw [hC_val, hC_val]; have : r₀.val < r₁.val := hr01; have : r₁.val < r₂.val := hr12; omega)
            (by dsimp only; have := hC_lt r₀ 4; have := hO_ge b₀; omega)
            (by dsimp only; rw [hC_val, hC_val]; have : r₁.val < r₂.val := hr12; omega)
            (by dsimp only; have := hC_lt r₁ 4; have := hO_ge b₀; omega)
            (by dsimp only; have := hC_lt r₂ 4; have := hO_ge b₀; omega)
        refine ⟨?_, ?_⟩
        · rw [List.map_append, List.map_append]
          refine hNodup_app3 hBot.1 (hTowerSlabsNodup r₀ r₁ r₂ posPar hr01 hr12) (by simp)
            ?_ ?_ ?_
          · intro S hS1 hS2
            rcases List.mem_map.mp hS1 with ⟨τ₁, hτ₁, hSeq1⟩
            rcases List.mem_map.mp hS2 with ⟨τ₂, hτ₂, hSeq2⟩
            rcases List.mem_flatMap.mp hτ₂ with ⟨m, _, hτm⟩
            have hOa₂ : O a₂ ∈ zhTetFinset τ₂ := by
              rw [hSeq2, ← hSeq1]; exact (hBot.2.1 τ₁ hτ₁).2.2.1
            have hSix := ((hSlabPrismProps r₀ r₁ r₂ m posPar hr01 hr12).2.1 τ₂ hτm).2.2.2.1 _ hOa₂
            rcases hSix with h | h | h | h | h | h <;> exact hC_ne_O _ _ _ h.symm
          · intro S hS1 hS3
            rcases List.mem_map.mp hS1 with ⟨τ₁, hτ₁, hSeq1⟩
            simp only [List.map_cons, List.map_nil, List.mem_singleton] at hS3
            have hOa₂ : O a₂ ∈ zhTetFinset (kstOrientFix (C r₀ 4, C r₁ 4, C r₂ 4, O b₀) posPar) := by
              rw [← hS3, ← hSeq1]; exact (hBot.2.1 τ₁ hτ₁).2.2.1
            rw [hOrientFinset, hMemTet4] at hOa₂
            rcases hOa₂ with h | h | h | h
            · exact hC_ne_O _ _ _ h.symm
            · exact hC_ne_O _ _ _ h.symm
            · exact hC_ne_O _ _ _ h.symm
            · have heq := hO_inj h; subst heq; linarith
          · intro S hS2 hS3
            rcases List.mem_map.mp hS2 with ⟨τ₂, hτ₂, hSeq2⟩
            rcases List.mem_flatMap.mp hτ₂ with ⟨m, _, hτm⟩
            simp only [List.map_cons, List.map_nil, List.mem_singleton] at hS3
            have hOb₀ : O b₀ ∈ zhTetFinset τ₂ := by
              rw [hSeq2, hS3, hOrientFinset]; simp [zhTetFinset]
            have hSix := ((hSlabPrismProps r₀ r₁ r₂ m posPar hr01 hr12).2.1 τ₂ hτm).2.2.2.1 _ hOb₀
            rcases hSix with h | h | h | h | h | h <;> exact hC_ne_O _ _ _ h.symm
        · intro t' ht'
          rcases List.mem_append.mp ht' with ht12 | ht3
          · rcases List.mem_append.mp ht12 with ht1 | ht2
            · exact (hBot.2.1 t' ht1).1
            · rcases List.mem_flatMap.mp ht2 with ⟨m, _, htm⟩
              exact ((hSlabPrismProps r₀ r₁ r₂ m posPar hr01 hr12).2.1 t' htm).1
          · simp only [List.mem_singleton] at ht3; subst ht3; exact hTopCard
      · 
        rw [hE0]
        have hr01_11 : r₀₁ < r₁₁ := lt_trans hr01_10 hr10_11
        have hr00_10 : r₀₀ < r₁₀ := lt_trans hr00_01 hr01_10
        have hBot := hPrism6 (C r₀₀ 0) (C r₀₁ 0) (O a₀) (C r₁₀ 0) (C r₁₁ 0) (O a₁) posPar
          (by rw [hC_val, hC_val]; have : r₀₀.val < r₀₁.val := hr00_01; omega)
          (by have := hC_lt r₀₀ 0; have := hO_ge a₀; omega)
          (by rw [hC_val, hC_val]; have : r₀₀.val < r₁₀.val := hr00_10; omega)
          (by rw [hC_val, hC_val]; have : r₀₀.val < r₀₁.val := hr00_01; have : r₀₁.val < r₁₁.val := hr01_11; omega)
          (by have := hC_lt r₀₀ 0; have := hO_ge a₁; omega)
          (by have := hC_lt r₀₁ 0; have := hO_ge a₀; omega)
          (by rw [hC_val, hC_val]; have : r₀₁.val < r₁₀.val := hr01_10; omega)
          (by rw [hC_val, hC_val]; have : r₀₁.val < r₁₁.val := hr01_11; omega)
          (by have := hC_lt r₀₁ 0; have := hO_ge a₁; omega)
          (by have := hO_ge a₀; have := hC_lt r₁₀ 0; omega)
          (by have := hO_ge a₀; have := hC_lt r₁₁ 0; omega)
          (by rw [hO_val, hO_val]; have : a₀.val < a₁.val := ha01; omega)
          (by rw [hC_val, hC_val]; have : r₁₀.val < r₁₁.val := hr10_11; omega)
          (by have := hC_lt r₁₀ 0; have := hO_ge a₁; omega)
          (by have := hC_lt r₁₁ 0; have := hO_ge a₁; omega)
        have hTop := hPrism6 (C r₀₀ 4) (C r₁₀ 4) (O b₀) (C r₀₁ 4) (C r₁₁ 4) (O b₁) posPar
          (by rw [hC_val, hC_val]; have : r₀₀.val < r₁₀.val := hr00_10; omega)
          (by have := hC_lt r₀₀ 4; have := hO_ge b₀; omega)
          (by rw [hC_val, hC_val]; have : r₀₀.val < r₀₁.val := hr00_01; omega)
          (by rw [hC_val, hC_val]; have : r₀₀.val < r₀₁.val := hr00_01; have : r₀₁.val < r₁₁.val := hr01_11; omega)
          (by have := hC_lt r₀₀ 4; have := hO_ge b₁; omega)
          (by have := hC_lt r₁₀ 4; have := hO_ge b₀; omega)
          (by rw [hC_val, hC_val]; have : r₀₁.val < r₁₀.val := hr01_10; omega)
          (by rw [hC_val, hC_val]; have : r₁₀.val < r₁₁.val := hr10_11; omega)
          (by have := hC_lt r₁₀ 4; have := hO_ge b₁; omega)
          (by have := hO_ge b₀; have := hC_lt r₀₁ 4; omega)
          (by have := hO_ge b₀; have := hC_lt r₁₁ 4; omega)
          (by rw [hO_val, hO_val]; have : b₀.val < b₁.val := hb01; omega)
          (by rw [hC_val, hC_val]; have : r₀₁.val < r₁₁.val := hr01_11; omega)
          (by have := hC_lt r₀₁ 4; have := hO_ge b₁; omega)
          (by have := hC_lt r₁₁ 4; have := hO_ge b₁; omega)
        have hSlab22Nodup : (((List.finRange 4).flatMap (fun m =>
            kstPrism3
              (C r₀₀ ⟨m.val, by omega⟩, C r₀₁ ⟨m.val, by omega⟩, C r₁₁ ⟨m.val, by omega⟩)
              (C r₀₀ ⟨m.val + 1, by omega⟩, C r₀₁ ⟨m.val + 1, by omega⟩, C r₁₁ ⟨m.val + 1, by omega⟩)
              posPar ++
            kstPrism3
              (C r₀₀ ⟨m.val, by omega⟩, C r₁₀ ⟨m.val, by omega⟩, C r₁₁ ⟨m.val, by omega⟩)
              (C r₀₀ ⟨m.val + 1, by omega⟩, C r₁₀ ⟨m.val + 1, by omega⟩, C r₁₁ ⟨m.val + 1, by omega⟩)
              (!posPar))).map zhTetFinset).Nodup := by
          rw [List.map_flatMap]
          refine hNodup_flatMap4 _ ?_ ?_
          · intro m
            rw [List.map_append]
            have hP1 := hSlabPrismProps r₀₀ r₀₁ r₁₁ m posPar hr00_01 hr01_11
            have hP2 := hSlabPrismProps r₀₀ r₁₀ r₁₁ m (!posPar) hr00_10 hr10_11
            refine hNodup_app2 hP1.1 hP2.1 (fun S hS1 hS2 => ?_)
            rcases List.mem_map.mp hS1 with ⟨τ₁, hτ₁, hSeq1⟩
            rcases List.mem_map.mp hS2 with ⟨τ₂, hτ₂, hSeq2⟩
            have hThree := (hP1.2.1 τ₁ hτ₁).2.2.2.2
            have hHas01 : C r₀₁ ⟨m.val, by omega⟩ ∈ zhTetFinset τ₁ ∨
                C r₀₁ ⟨m.val + 1, by omega⟩ ∈ zhTetFinset τ₁ := by
              rcases hThree with hEq | hEq | hEq <;> rw [hEq]
              · exact Or.inl (by simp)
              · exact Or.inl (by simp)
              · exact Or.inr (by simp)
            have h00 : r₀₀.val < r₀₁.val := hr00_01
            have h01 : r₀₁.val < r₁₀.val := hr01_10
            have h10 : r₁₀.val < r₁₁.val := hr10_11
            rcases hHas01 with hm0 | hm1
            · rw [hSeq1, ← hSeq2] at hm0
              have hSix := (hP2.2.1 τ₂ hτ₂).2.2.2.1 _ hm0
              rcases hSix with h | h | h | h | h | h <;>
                (have hr_eq := congrArg Fin.val (hC_inj h).1; omega)
            · rw [hSeq1, ← hSeq2] at hm1
              have hSix := (hP2.2.1 τ₂ hτ₂).2.2.2.1 _ hm1
              rcases hSix with h | h | h | h | h | h <;>
                (have hr_eq := congrArg Fin.val (hC_inj h).1; omega)
          · intro m₁ m₂ hlt S hS1 hS2
            rcases List.mem_map.mp hS1 with ⟨τ₁, hτ₁, hSeq1⟩
            rcases List.mem_map.mp hS2 with ⟨τ₂, hτ₂, hSeq2⟩
            have hT2_in : C r₁₁ ⟨m₂.val + 1, by omega⟩ ∈ zhTetFinset τ₂ := by
              rcases List.mem_append.mp hτ₂ with h2a | h2b
              · exact ((hSlabPrismProps r₀₀ r₀₁ r₁₁ m₂ posPar hr00_01 hr01_11).2.1 τ₂ h2a).2.2.1
              · exact ((hSlabPrismProps r₀₀ r₁₀ r₁₁ m₂ (!posPar) hr00_10 hr10_11).2.1 τ₂ h2b).2.2.1
            rw [hSeq2, ← hSeq1] at hT2_in
            have hm1 := m₁.isLt; have hm2 := m₂.isLt
            rcases List.mem_append.mp hτ₁ with h1a | h1b
            · have hSix := ((hSlabPrismProps r₀₀ r₀₁ r₁₁ m₁ posPar hr00_01 hr01_11).2.1 τ₁ h1a).2.2.2.1 _ hT2_in
              rcases hSix with h | h | h | h | h | h <;>
                (have hv := congrArg Fin.val (hC_inj h).2; dsimp only at hv; omega)
            · have hSix := ((hSlabPrismProps r₀₀ r₁₀ r₁₁ m₁ (!posPar) hr00_10 hr10_11).2.1 τ₁ h1b).2.2.2.1 _ hT2_in
              rcases hSix with h | h | h | h | h | h <;>
                (have hv := congrArg Fin.val (hC_inj h).2; dsimp only at hv; omega)
        refine ⟨?_, ?_⟩
        · rw [List.map_append, List.map_append]
          refine hNodup_app3 hBot.1 hSlab22Nodup hTop.1 ?_ ?_ ?_
          · intro S hS1 hS2
            rcases List.mem_map.mp hS1 with ⟨τ₁, hτ₁, hSeq1⟩
            rcases List.mem_map.mp hS2 with ⟨τ₂, hτ₂, hSeq2⟩
            rcases List.mem_flatMap.mp hτ₂ with ⟨m, _, hτm⟩
            have hOa₁ : O a₁ ∈ zhTetFinset τ₂ := by
              rw [hSeq2, ← hSeq1]; exact (hBot.2.1 τ₁ hτ₁).2.2.1
            rcases List.mem_append.mp hτm with hma | hmb
            · have hSix := ((hSlabPrismProps r₀₀ r₀₁ r₁₁ m posPar hr00_01 hr01_11).2.1 τ₂ hma).2.2.2.1 _ hOa₁
              rcases hSix with h | h | h | h | h | h <;> exact hC_ne_O _ _ _ h.symm
            · have hSix := ((hSlabPrismProps r₀₀ r₁₀ r₁₁ m (!posPar) hr00_10 hr10_11).2.1 τ₂ hmb).2.2.2.1 _ hOa₁
              rcases hSix with h | h | h | h | h | h <;> exact hC_ne_O _ _ _ h.symm
          · intro S hS1 hS3
            rcases List.mem_map.mp hS1 with ⟨τ₁, hτ₁, hSeq1⟩
            rcases List.mem_map.mp hS3 with ⟨τ₃, hτ₃, hSeq3⟩
            have hOa₁ : O a₁ ∈ zhTetFinset τ₃ := by
              rw [hSeq3, ← hSeq1]; exact (hBot.2.1 τ₁ hτ₁).2.2.1
            have hSix := (hTop.2.1 τ₃ hτ₃).2.2.2.1 _ hOa₁
            rcases hSix with h | h | h | h | h | h
            · exact hC_ne_O _ _ _ h.symm
            · exact hC_ne_O _ _ _ h.symm
            · have heq := hO_inj h; subst heq; linarith
            · exact hC_ne_O _ _ _ h.symm
            · exact hC_ne_O _ _ _ h.symm
            · have heq := hO_inj h; subst heq; linarith
          · intro S hS2 hS3
            rcases List.mem_map.mp hS2 with ⟨τ₂, hτ₂, hSeq2⟩
            rcases List.mem_flatMap.mp hτ₂ with ⟨m, _, hτm⟩
            rcases List.mem_map.mp hS3 with ⟨τ₃, hτ₃, hSeq3⟩
            have hOb₁ : O b₁ ∈ zhTetFinset τ₂ := by
              rw [hSeq2, ← hSeq3]; exact (hTop.2.1 τ₃ hτ₃).2.2.1
            rcases List.mem_append.mp hτm with hma | hmb
            · have hSix := ((hSlabPrismProps r₀₀ r₀₁ r₁₁ m posPar hr00_01 hr01_11).2.1 τ₂ hma).2.2.2.1 _ hOb₁
              rcases hSix with h | h | h | h | h | h <;> exact hC_ne_O _ _ _ h.symm
            · have hSix := ((hSlabPrismProps r₀₀ r₁₀ r₁₁ m (!posPar) hr00_10 hr10_11).2.1 τ₂ hmb).2.2.2.1 _ hOb₁
              rcases hSix with h | h | h | h | h | h <;> exact hC_ne_O _ _ _ h.symm
        · intro t' ht'
          rcases List.mem_append.mp ht' with ht12 | ht3
          · rcases List.mem_append.mp ht12 with ht1 | ht2
            · exact (hBot.2.1 t' ht1).1
            · rcases List.mem_flatMap.mp ht2 with ⟨m, _, htm⟩
              rcases List.mem_append.mp htm with hma | hmb
              · exact ((hSlabPrismProps r₀₀ r₀₁ r₁₁ m posPar hr00_01 hr01_11).2.1 t' hma).1
              · exact ((hSlabPrismProps r₀₀ r₁₀ r₁₁ m (!posPar) hr00_10 hr10_11).2.1 t' hmb).1
          · exact (hTop.2.1 t' ht3).1
    refine ⟨fun t ht => (hPerTet t ht).1, fun t' ht' => ?_⟩
    rcases (hMemTetsSl t').mp ht' with ⟨t, ht, ht'_emit⟩
    exact (hPerTet t ht).2 t' ht'_emit

  
  have hN_no_orphan : ∀ v' : Fin N_n, ∃ t' ∈ tets_sl, v' ∈ zhTetFinset t' := by
    intro v'
    rcases hVertDich v' with ⟨r, m, rfl⟩ | ⟨v, rfl⟩
    · 
      let ab := E[r.val]'r.isLt
      obtain ⟨hu1, hu2, t, ht, hab1, hab2⟩ := (hMemE ab).mp (List.getElem_mem r.isLt)
      obtain ⟨k, hm_k⟩ : ∃ k : Fin 4,
          m = ⟨k.val, by omega⟩ ∨ m = ⟨k.val + 1, by omega⟩ := by
        by_cases hm : m.val < 4
        · exact ⟨⟨m.val, hm⟩, Or.inl (Fin.ext rfl)⟩
        · exact ⟨⟨3, by omega⟩, Or.inr (Fin.ext (by have := m.isLt; dsimp only; omega))⟩
      rcases hSplit5 t ht with ⟨hAllLo, _⟩ | ⟨hAllHi, _⟩ |
          ⟨a₀, b₀, b₁, b₂, r₀, r₁, r₂, posPar, _, _, hr01, hr12,
           hua₀, hub₀, hub₁, hub₂, hs_eq, hEr₀, hEr₁, hEr₂, hE0⟩ |
          ⟨a₀, a₁, a₂, b₀, r₀, r₁, r₂, posPar, _, _, hr01, hr12,
           hua₀, hua₁, hua₂, hub₀, hs_eq, hEr₀, hEr₁, hEr₂, hE0⟩ |
          ⟨a₀, a₁, b₀, b₁, r₀₀, r₀₁, r₁₀, r₁₁, posPar, _, _, hr00_01, hr01_10, hr10_11,
           hua₀, hua₁, hub₀, hub₁, hs_eq, hEr₀₀, hEr₀₁, hEr₁₀, hEr₁₁, hE0⟩
      · exfalso; linarith [hAllLo ab.2 hab2]
      · exfalso; linarith [hAllHi ab.1 hab1]
      · rw [hs_eq] at hab1 hab2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hab1 hab2
        have ha_eq : ab.1 = a₀ := by
          rcases hab1 with h | h | h | h <;> (try exact h) <;> (rw [h] at hu1; linarith)
        have hr_in : r = r₀ ∨ r = r₁ ∨ r = r₂ := by
          rcases hab2 with h | h | h | h
          · rw [h] at hu2; linarith
          · exact Or.inl (@hE_inj r r₀ (by rw [hEr₀]; exact Prod.ext ha_eq h))
          · exact Or.inr (Or.inl (@hE_inj r r₁ (by rw [hEr₁]; exact Prod.ext ha_eq h)))
          · exact Or.inr (Or.inr (@hE_inj r r₂ (by rw [hEr₂]; exact Prod.ext ha_eq h)))
        obtain ⟨τ, hτ, hmem⟩ :=
          (hSlabPrismProps r₀ r₁ r₂ k posPar hr01 hr12).2.2 (C r m) (hGrid3x2 C hr_in hm_k)
        refine ⟨τ, (hMemTetsSl τ).mpr ⟨t, ht, ?_⟩, hmem⟩
        rw [hE0]
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, hτ⟩))
      · rw [hs_eq] at hab1 hab2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hab1 hab2
        have hb_eq : ab.2 = b₀ := by
          rcases hab2 with h | h | h | h <;> (try exact h) <;> (rw [h] at hu2; linarith)
        have hr_in : r = r₀ ∨ r = r₁ ∨ r = r₂ := by
          rcases hab1 with h | h | h | h
          · exact Or.inl (@hE_inj r r₀ (by rw [hEr₀]; exact Prod.ext h hb_eq))
          · exact Or.inr (Or.inl (@hE_inj r r₁ (by rw [hEr₁]; exact Prod.ext h hb_eq)))
          · exact Or.inr (Or.inr (@hE_inj r r₂ (by rw [hEr₂]; exact Prod.ext h hb_eq)))
          · rw [h] at hu1; linarith
        obtain ⟨τ, hτ, hmem⟩ :=
          (hSlabPrismProps r₀ r₁ r₂ k posPar hr01 hr12).2.2 (C r m) (hGrid3x2 C hr_in hm_k)
        refine ⟨τ, (hMemTetsSl τ).mpr ⟨t, ht, ?_⟩, hmem⟩
        rw [hE0]
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, hτ⟩))
      · rw [hs_eq] at hab1 hab2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hab1 hab2
        have ha_in : ab.1 = a₀ ∨ ab.1 = a₁ := by
          rcases hab1 with h | h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · rw [h] at hu1; linarith
          · rw [h] at hu1; linarith
        have hb_in : ab.2 = b₀ ∨ ab.2 = b₁ := by
          rcases hab2 with h | h | h | h
          · rw [h] at hu2; linarith
          · rw [h] at hu2; linarith
          · exact Or.inl h
          · exact Or.inr h
        have hr_in : (r = r₀₀ ∨ r = r₀₁ ∨ r = r₁₁) ∨ (r = r₀₀ ∨ r = r₁₀ ∨ r = r₁₁) := by
          rcases ha_in with ha | ha <;> rcases hb_in with hb | hb
          · exact Or.inl (Or.inl (@hE_inj r r₀₀ (by rw [hEr₀₀]; exact Prod.ext ha hb)))
          · exact Or.inl (Or.inr (Or.inl (@hE_inj r r₀₁ (by rw [hEr₀₁]; exact Prod.ext ha hb))))
          · exact Or.inr (Or.inr (Or.inl (@hE_inj r r₁₀ (by rw [hEr₁₀]; exact Prod.ext ha hb))))
          · exact Or.inl (Or.inr (Or.inr (@hE_inj r r₁₁ (by rw [hEr₁₁]; exact Prod.ext ha hb))))
        rcases hr_in with hr1 | hr2
        · obtain ⟨τ, hτ, hmem⟩ :=
            (hSlabPrismProps r₀₀ r₀₁ r₁₁ k posPar hr00_01 (lt_trans hr01_10 hr10_11)).2.2
              (C r m) (hGrid3x2 C hr1 hm_k)
          refine ⟨τ, (hMemTetsSl τ).mpr ⟨t, ht, ?_⟩, hmem⟩
          rw [hE0]
          exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, List.mem_append_left _ hτ⟩))
        · obtain ⟨τ, hτ, hmem⟩ :=
            (hSlabPrismProps r₀₀ r₁₀ r₁₁ k (!posPar) (lt_trans hr00_01 hr01_10) hr10_11).2.2
              (C r m) (hGrid3x2 C hr2 hm_k)
          refine ⟨τ, (hMemTetsSl τ).mpr ⟨t, ht, ?_⟩, hmem⟩
          rw [hE0]
          exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, List.mem_append_right _ hτ⟩))
    · 
      obtain ⟨t, ht, hv_in⟩ := hNoOrph v
      rcases hSplit5 t ht with ⟨_, hE0⟩ | ⟨_, hE0⟩ |
          ⟨a₀, b₀, b₁, b₂, r₀, r₁, r₂, posPar, _, _, _, _, _, _, _, _, hs_eq, _, _, _, hE0⟩ |
          ⟨a₀, a₁, a₂, b₀, r₀, r₁, r₂, posPar, _, _, _, _, _, _, _, _, hs_eq, _, _, _, hE0⟩ |
          ⟨a₀, a₁, b₀, b₁, r₀₀, r₀₁, r₁₀, r₁₁, posPar, _, _, _, _, _, _, _, _, _, hs_eq, _, _, _, _, hE0⟩
      · exact ⟨(O t.1, O t.2.1, O t.2.2.1, O t.2.2.2),
          (hMemTetsSl _).mpr ⟨t, ht, by rw [hE0]; exact List.mem_singleton_self _⟩,
          hMapTet4 O t hv_in⟩
      · exact ⟨(O t.1, O t.2.1, O t.2.2.1, O t.2.2.2),
          (hMemTetsSl _).mpr ⟨t, ht, by rw [hE0]; exact List.mem_singleton_self _⟩,
          hMapTet4 O t hv_in⟩
      · rw [hs_eq] at hv_in
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
        rcases hv_in with rfl | hv_b | hv_b | hv_b
        · refine ⟨kstOrientFix (O v, C r₀ 0, C r₁ 0, C r₂ 0) posPar,
            (hMemTetsSl _).mpr ⟨t, ht, by
              rw [hE0]
              exact List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _))⟩, ?_⟩
          rw [hOrientFinset]; exact hTetMem1 _
        · refine ⟨kstOrientFix (C r₀ 4, O b₀, O b₁, O b₂) posPar,
            (hMemTetsSl _).mpr ⟨t, ht, by
              rw [hE0]
              exact List.mem_append_right _ (hPrismMem3 _ _ _ _ _ _ _)⟩, ?_⟩
          rw [hOrientFinset, hv_b]; exact hTetMem2 _
        · refine ⟨kstOrientFix (C r₀ 4, O b₀, O b₁, O b₂) posPar,
            (hMemTetsSl _).mpr ⟨t, ht, by
              rw [hE0]
              exact List.mem_append_right _ (hPrismMem3 _ _ _ _ _ _ _)⟩, ?_⟩
          rw [hOrientFinset, hv_b]; exact hTetMem3 _
        · refine ⟨kstOrientFix (C r₀ 4, O b₀, O b₁, O b₂) posPar,
            (hMemTetsSl _).mpr ⟨t, ht, by
              rw [hE0]
              exact List.mem_append_right _ (hPrismMem3 _ _ _ _ _ _ _)⟩, ?_⟩
          rw [hOrientFinset, hv_b]; exact hTetMem4 _
      · rw [hs_eq] at hv_in
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
        rcases hv_in with hv_a | hv_a | hv_a | rfl
        · refine ⟨kstOrientFix (C r₀ 0, O a₀, O a₁, O a₂) (!posPar),
            (hMemTetsSl _).mpr ⟨t, ht, by
              rw [hE0]
              exact List.mem_append_left _ (List.mem_append_left _ (hPrismMem3 _ _ _ _ _ _ _))⟩, ?_⟩
          rw [hOrientFinset, hv_a]; exact hTetMem2 _
        · refine ⟨kstOrientFix (C r₀ 0, O a₀, O a₁, O a₂) (!posPar),
            (hMemTetsSl _).mpr ⟨t, ht, by
              rw [hE0]
              exact List.mem_append_left _ (List.mem_append_left _ (hPrismMem3 _ _ _ _ _ _ _))⟩, ?_⟩
          rw [hOrientFinset, hv_a]; exact hTetMem3 _
        · refine ⟨kstOrientFix (C r₀ 0, O a₀, O a₁, O a₂) (!posPar),
            (hMemTetsSl _).mpr ⟨t, ht, by
              rw [hE0]
              exact List.mem_append_left _ (List.mem_append_left _ (hPrismMem3 _ _ _ _ _ _ _))⟩, ?_⟩
          rw [hOrientFinset, hv_a]; exact hTetMem4 _
        · refine ⟨kstOrientFix (C r₀ 4, C r₁ 4, C r₂ 4, O v) posPar,
            (hMemTetsSl _).mpr ⟨t, ht, by
              rw [hE0]
              exact List.mem_append_right _ (List.mem_singleton_self _)⟩, ?_⟩
          rw [hOrientFinset]; exact hTetMem4 _
      · rw [hs_eq] at hv_in
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
        rcases hv_in with hv_a | hv_a | hv_b | hv_b
        · refine ⟨kstOrientFix (C r₀₀ 0, C r₀₁ 0, O a₀, O a₁) posPar,
            (hMemTetsSl _).mpr ⟨t, ht, by
              rw [hE0]
              exact List.mem_append_left _ (List.mem_append_left _ (hPrismMem1 _ _ _ _ _ _ _))⟩, ?_⟩
          rw [hOrientFinset, hv_a]; exact hTetMem3 _
        · refine ⟨kstOrientFix (C r₀₀ 0, C r₀₁ 0, O a₀, O a₁) posPar,
            (hMemTetsSl _).mpr ⟨t, ht, by
              rw [hE0]
              exact List.mem_append_left _ (List.mem_append_left _ (hPrismMem1 _ _ _ _ _ _ _))⟩, ?_⟩
          rw [hOrientFinset, hv_a]; exact hTetMem4 _
        · refine ⟨kstOrientFix (C r₀₀ 4, C r₁₀ 4, O b₀, O b₁) posPar,
            (hMemTetsSl _).mpr ⟨t, ht, by
              rw [hE0]
              exact List.mem_append_right _ (hPrismMem1 _ _ _ _ _ _ _)⟩, ?_⟩
          rw [hOrientFinset, hv_b]; exact hTetMem3 _
        · refine ⟨kstOrientFix (C r₀₀ 4, C r₁₀ 4, O b₀, O b₁) posPar,
            (hMemTetsSl _).mpr ⟨t, ht, by
              rw [hE0]
              exact List.mem_append_right _ (hPrismMem1 _ _ _ _ _ _ _)⟩, ?_⟩
          rw [hOrientFinset, hv_b]; exact hTetMem4 _

  
  have hUnsplitFace : ∀ t ∈ M.tets, ∀ f ⊆ zhTetFinset t, f.card = 3 →
      ((∀ v ∈ f, u v < c_lo) ∨ (∀ v ∈ f, c_hi < u v)) →
      ∃ t' ∈ tets_sl, f.image O ⊆ zhTetFinset t' := by
    intro t ht f hf_sub hf_card hf_mono
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < f.card)
    rcases hf_mono with hf_lo | hf_hi
    · rcases hSplit5 t ht with ⟨_, hE0⟩ | ⟨hAllHi, _⟩ |
          ⟨a₀, b₀, b₁, b₂, _, _, _, _, _, _, _, _, _, hub₀, hub₁, hub₂, hs_eq, _, _, _, _⟩ |
          ⟨a₀, a₁, a₂, b₀, r₀, r₁, r₂, posPar, _, _, _, _, _, _, _, hub₀, hs_eq, _, _, _, hE0⟩ |
          ⟨a₀, a₁, b₀, b₁, _, _, _, _, _, _, _, _, _, _, _, _, hub₀, hub₁, hs_eq, _, _, _, _, _⟩
      · refine ⟨(O t.1, O t.2.1, O t.2.2.1, O t.2.2.2),
          (hMemTetsSl _).mpr ⟨t, ht, by rw [hE0]; exact List.mem_singleton_self _⟩, ?_⟩
        rw [Finset.image_subset_iff]
        exact fun v hv => hMapTet4 O t (hf_sub hv)
      · exfalso; linarith [hf_lo v₀ hv₀, hAllHi v₀ (hf_sub hv₀)]
      · exfalso
        have hsub1 : f ⊆ ({a₀} : Finset (Fin M.n)) := by
          intro v hv
          have hvt := hf_sub hv
          rw [hs_eq] at hvt
          simp only [Finset.mem_insert, Finset.mem_singleton] at hvt ⊢
          rcases hvt with h | h | h | h
          · exact h
          · linarith [hf_lo v hv, h ▸ hub₀]
          · linarith [hf_lo v hv, h ▸ hub₁]
          · linarith [hf_lo v hv, h ▸ hub₂]
        have hle := Finset.card_le_card hsub1
        simp only [Finset.card_singleton] at hle
        omega
      · refine ⟨kstOrientFix (C r₀ 0, O a₀, O a₁, O a₂) (!posPar),
          (hMemTetsSl _).mpr ⟨t, ht, by
            rw [hE0]
            exact List.mem_append_left _ (List.mem_append_left _ (hPrismMem3 _ _ _ _ _ _ _))⟩, ?_⟩
        rw [hOrientFinset, Finset.image_subset_iff]
        intro v hv
        have hvt := hf_sub hv
        rw [hs_eq] at hvt
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvt
        rw [hMemTet4]
        rcases hvt with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exfalso; linarith [hf_lo v hv]
      · exfalso
        have hsub2 : f ⊆ ({a₀, a₁} : Finset (Fin M.n)) := by
          intro v hv
          have hvt := hf_sub hv
          rw [hs_eq] at hvt
          simp only [Finset.mem_insert, Finset.mem_singleton] at hvt ⊢
          rcases hvt with h | h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · linarith [hf_lo v hv, h ▸ hub₀]
          · linarith [hf_lo v hv, h ▸ hub₁]
        have hle := le_trans (Finset.card_le_card hsub2) (hCardSet2_le a₀ a₁)
        omega
    · rcases hSplit5 t ht with ⟨hAllLo, _⟩ | ⟨_, hE0⟩ |
          ⟨a₀, b₀, b₁, b₂, r₀, r₁, r₂, posPar, _, _, _, _, hua₀, _, _, _, hs_eq, _, _, _, hE0⟩ |
          ⟨a₀, a₁, a₂, b₀, _, _, _, _, _, _, _, _, hua₀, hua₁, hua₂, _, hs_eq, _, _, _, _⟩ |
          ⟨a₀, a₁, b₀, b₁, _, _, _, _, _, _, _, _, _, _, hua₀, hua₁, _, _, hs_eq, _, _, _, _, _⟩
      · exfalso; linarith [hf_hi v₀ hv₀, hAllLo v₀ (hf_sub hv₀)]
      · refine ⟨(O t.1, O t.2.1, O t.2.2.1, O t.2.2.2),
          (hMemTetsSl _).mpr ⟨t, ht, by rw [hE0]; exact List.mem_singleton_self _⟩, ?_⟩
        rw [Finset.image_subset_iff]
        exact fun v hv => hMapTet4 O t (hf_sub hv)
      · refine ⟨kstOrientFix (C r₀ 4, O b₀, O b₁, O b₂) posPar,
          (hMemTetsSl _).mpr ⟨t, ht, by
            rw [hE0]
            exact List.mem_append_right _ (hPrismMem3 _ _ _ _ _ _ _)⟩, ?_⟩
        rw [hOrientFinset, Finset.image_subset_iff]
        intro v hv
        have hvt := hf_sub hv
        rw [hs_eq] at hvt
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvt
        rw [hMemTet4]
        rcases hvt with rfl | rfl | rfl | rfl
        · exfalso; linarith [hf_hi v hv]
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · exfalso
        have hsub1 : f ⊆ ({b₀} : Finset (Fin M.n)) := by
          intro v hv
          have hvt := hf_sub hv
          rw [hs_eq] at hvt
          simp only [Finset.mem_insert, Finset.mem_singleton] at hvt ⊢
          rcases hvt with h | h | h | h
          · linarith [hf_hi v hv, h ▸ hua₀]
          · linarith [hf_hi v hv, h ▸ hua₁]
          · linarith [hf_hi v hv, h ▸ hua₂]
          · exact h
        have hle := Finset.card_le_card hsub1
        simp only [Finset.card_singleton] at hle
        omega
      · exfalso
        have hsub2 : f ⊆ ({b₀, b₁} : Finset (Fin M.n)) := by
          intro v hv
          have hvt := hf_sub hv
          rw [hs_eq] at hvt
          simp only [Finset.mem_insert, Finset.mem_singleton] at hvt ⊢
          rcases hvt with h | h | h | h
          · linarith [hf_hi v hv, h ▸ hua₀]
          · linarith [hf_hi v hv, h ▸ hua₁]
          · exact Or.inl h
          · exact Or.inr h
        have hle := le_trans (Finset.card_le_card hsub2) (hCardSet2_le b₀ b₁)
        omega

  
  have hProfile : ∀ t' ∈ tets_sl,
      ((∀ v' ∈ zhTetFinset t', htOf v' ≤ cOf 0) ∧
        (∃ w' ∈ zhTetFinset t', htOf w' < cOf 0)) ∨
      ((∀ v' ∈ zhTetFinset t', cOf 4 ≤ htOf v') ∧
        (∃ w' ∈ zhTetFinset t', cOf 4 < htOf w')) ∨
      (∃ k : Fin 4,
        (∀ v' ∈ zhTetFinset t',
          cOf ⟨k.val, by omega⟩ ≤ htOf v' ∧ htOf v' ≤ cOf ⟨k.val + 1, by omega⟩) ∧
        (∀ v : Fin M.n, O v ∉ zhTetFinset t') ∧
        (∃ w₀ ∈ zhTetFinset t', htOf w₀ = cOf ⟨k.val, by omega⟩) ∧
        (∃ w₁ ∈ zhTetFinset t', htOf w₁ = cOf ⟨k.val + 1, by omega⟩)) := by
    intro t' ht'
    rcases (hMemTetsSl t').mp ht' with ⟨t, ht, ht'_emit⟩
    have hSlabProf : ∀ (ra rb rc : Fin R) (k : Fin 4) (par : Bool),
        ra < rb → rb < rc →
        t' ∈ kstPrism3
          (C ra ⟨k.val, by omega⟩, C rb ⟨k.val, by omega⟩, C rc ⟨k.val, by omega⟩)
          (C ra ⟨k.val + 1, by omega⟩, C rb ⟨k.val + 1, by omega⟩, C rc ⟨k.val + 1, by omega⟩)
          par →
        (∀ v' ∈ zhTetFinset t',
          cOf ⟨k.val, by omega⟩ ≤ htOf v' ∧ htOf v' ≤ cOf ⟨k.val + 1, by omega⟩) ∧
        (∀ v : Fin M.n, O v ∉ zhTetFinset t') ∧
        (∃ w₀ ∈ zhTetFinset t', htOf w₀ = cOf ⟨k.val, by omega⟩) ∧
        (∃ w₁ ∈ zhTetFinset t', htOf w₁ = cOf ⟨k.val + 1, by omega⟩) := by
      intro ra rb rc k par h1 h2 hmem
      have hP := (hSlabPrismProps ra rb rc k par h1 h2).2.1 t' hmem
      have hle01 : cOf ⟨k.val, by omega⟩ ≤ cOf ⟨k.val + 1, by omega⟩ :=
        hc_mono (by dsimp only; omega)
      refine ⟨?_, ?_, ⟨_, hP.2.1, hHtC ra ⟨k.val, by omega⟩⟩,
        ⟨_, hP.2.2.1, hHtC rc ⟨k.val + 1, by omega⟩⟩⟩
      · intro v' hv'
        rcases hP.2.2.2.1 v' hv' with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (rw [hHtC]; exact ⟨by linarith, by linarith⟩)
      · intro v hvO
        rcases hP.2.2.2.1 (O v) hvO with h | h | h | h | h | h <;> exact hC_ne_O _ _ _ h.symm
    rcases hSplit5 t ht with ⟨hAllLo, hE0⟩ | ⟨hAllHi, hE0⟩ |
        ⟨a₀, b₀, b₁, b₂, r₀, r₁, r₂, posPar, hb01, hb12, hr01, hr12,
         hua₀, hub₀, hub₁, hub₂, _, _, _, _, hE0⟩ |
        ⟨a₀, a₁, a₂, b₀, r₀, r₁, r₂, posPar, ha01, ha12, hr01, hr12,
         hua₀, hua₁, hua₂, hub₀, _, _, _, _, hE0⟩ |
        ⟨a₀, a₁, b₀, b₁, r₀₀, r₀₁, r₁₀, r₁₁, posPar, ha01, hb01, hr00_01, hr01_10, hr10_11,
         hua₀, hua₁, hub₀, hub₁, _, _, _, _, _, hE0⟩
    · rw [hE0, List.mem_singleton] at ht'_emit; subst ht'_emit
      left
      refine ⟨?_, O t.1, hTetMem1 _, by rw [hHtO, hc0]; exact hAllLo t.1 (hTetMem1 t)⟩
      intro v' hv'; rw [hMemTet4] at hv'
      rcases hv' with rfl | rfl | rfl | rfl
      · rw [hHtO, hc0]; exact le_of_lt (hAllLo _ (hTetMem1 t))
      · rw [hHtO, hc0]; exact le_of_lt (hAllLo _ (hTetMem2 t))
      · rw [hHtO, hc0]; exact le_of_lt (hAllLo _ (hTetMem3 t))
      · rw [hHtO, hc0]; exact le_of_lt (hAllLo _ (hTetMem4 t))
    · rw [hE0, List.mem_singleton] at ht'_emit; subst ht'_emit
      right; left
      refine ⟨?_, O t.1, hTetMem1 _, by rw [hHtO, hc4]; exact hAllHi t.1 (hTetMem1 t)⟩
      intro v' hv'; rw [hMemTet4] at hv'
      rcases hv' with rfl | rfl | rfl | rfl
      · rw [hHtO, hc4]; exact le_of_lt (hAllHi _ (hTetMem1 t))
      · rw [hHtO, hc4]; exact le_of_lt (hAllHi _ (hTetMem2 t))
      · rw [hHtO, hc4]; exact le_of_lt (hAllHi _ (hTetMem3 t))
      · rw [hHtO, hc4]; exact le_of_lt (hAllHi _ (hTetMem4 t))
    · rw [hE0] at ht'_emit
      rcases List.mem_append.mp ht'_emit with ht12 | ht3
      · rcases List.mem_append.mp ht12 with ht1 | ht2
        · simp only [List.mem_singleton] at ht1; subst ht1
          left
          rw [hOrientFinset]
          refine ⟨?_, O a₀, hTetMem1 _, by rw [hHtO, hc0]; exact hua₀⟩
          intro v' hv'; rw [hMemTet4] at hv'; dsimp only at hv'
          rcases hv' with rfl | rfl | rfl | rfl
          · rw [hHtO, hc0]; exact le_of_lt hua₀
          · rw [hHtC]
          · rw [hHtC]
          · rw [hHtC]
        · rcases List.mem_flatMap.mp ht2 with ⟨k, _, htk⟩
          exact Or.inr (Or.inr ⟨k, hSlabProf r₀ r₁ r₂ k posPar hr01 hr12 htk⟩)
      · right; left
        simp only [kstPrism3, List.mem_cons, List.not_mem_nil, or_false] at ht3
        rcases ht3 with rfl | rfl | rfl
        · rw [hOrientFinset]
          refine ⟨?_, O b₂, hTetMem4 _, by rw [hHtO, hc4]; exact hub₂⟩
          intro v' hv'; rw [hMemTet4] at hv'; dsimp only at hv'
          rcases hv' with rfl | rfl | rfl | rfl <;>
            first | rw [hHtC] | (rw [hHtO, hc4]; linarith)
        · rw [hOrientFinset]
          refine ⟨?_, O b₂, hTetMem3 _, by rw [hHtO, hc4]; exact hub₂⟩
          intro v' hv'; rw [hMemTet4] at hv'; dsimp only at hv'
          rcases hv' with rfl | rfl | rfl | rfl <;>
            first | rw [hHtC] | (rw [hHtO, hc4]; linarith)
        · rw [hOrientFinset]
          refine ⟨?_, O b₂, hTetMem4 _, by rw [hHtO, hc4]; exact hub₂⟩
          intro v' hv'; rw [hMemTet4] at hv'; dsimp only at hv'
          rcases hv' with rfl | rfl | rfl | rfl <;>
            first | rw [hHtC] | (rw [hHtO, hc4]; linarith)
    · rw [hE0] at ht'_emit
      rcases List.mem_append.mp ht'_emit with ht12 | ht3
      · rcases List.mem_append.mp ht12 with ht1 | ht2
        · left
          simp only [kstPrism3, List.mem_cons, List.not_mem_nil, or_false] at ht1
          rcases ht1 with rfl | rfl | rfl
          · rw [hOrientFinset]
            refine ⟨?_, O a₂, hTetMem4 _, by rw [hHtO, hc0]; exact hua₂⟩
            intro v' hv'; rw [hMemTet4] at hv'; dsimp only at hv'
            rcases hv' with rfl | rfl | rfl | rfl <;>
              first | rw [hHtC] | (rw [hHtO, hc0]; linarith)
          · rw [hOrientFinset]
            refine ⟨?_, O a₂, hTetMem3 _, by rw [hHtO, hc0]; exact hua₂⟩
            intro v' hv'; rw [hMemTet4] at hv'; dsimp only at hv'
            rcases hv' with rfl | rfl | rfl | rfl <;>
              first | rw [hHtC] | (rw [hHtO, hc0]; linarith)
          · rw [hOrientFinset]
            refine ⟨?_, O a₂, hTetMem4 _, by rw [hHtO, hc0]; exact hua₂⟩
            intro v' hv'; rw [hMemTet4] at hv'; dsimp only at hv'
            rcases hv' with rfl | rfl | rfl | rfl <;>
              first | rw [hHtC] | (rw [hHtO, hc0]; linarith)
        · rcases List.mem_flatMap.mp ht2 with ⟨k, _, htk⟩
          exact Or.inr (Or.inr ⟨k, hSlabProf r₀ r₁ r₂ k posPar hr01 hr12 htk⟩)
      · simp only [List.mem_singleton] at ht3; subst ht3
        right; left
        rw [hOrientFinset]
        refine ⟨?_, O b₀, hTetMem4 _, by rw [hHtO, hc4]; exact hub₀⟩
        intro v' hv'; rw [hMemTet4] at hv'; dsimp only at hv'
        rcases hv' with rfl | rfl | rfl | rfl
        · rw [hHtC]
        · rw [hHtC]
        · rw [hHtC]
        · rw [hHtO, hc4]; exact le_of_lt hub₀
    · rw [hE0] at ht'_emit
      rcases List.mem_append.mp ht'_emit with ht12 | ht3
      · rcases List.mem_append.mp ht12 with ht1 | ht2
        · left
          simp only [kstPrism3, List.mem_cons, List.not_mem_nil, or_false] at ht1
          rcases ht1 with rfl | rfl | rfl
          · rw [hOrientFinset]
            refine ⟨?_, O a₁, hTetMem4 _, by rw [hHtO, hc0]; exact hua₁⟩
            intro v' hv'; rw [hMemTet4] at hv'; dsimp only at hv'
            rcases hv' with rfl | rfl | rfl | rfl <;>
              first | rw [hHtC] | (rw [hHtO, hc0]; linarith)
          · rw [hOrientFinset]
            refine ⟨?_, O a₁, hTetMem3 _, by rw [hHtO, hc0]; exact hua₁⟩
            intro v' hv'; rw [hMemTet4] at hv'; dsimp only at hv'
            rcases hv' with rfl | rfl | rfl | rfl <;>
              first | rw [hHtC] | (rw [hHtO, hc0]; linarith)
          · rw [hOrientFinset]
            refine ⟨?_, O a₁, hTetMem4 _, by rw [hHtO, hc0]; exact hua₁⟩
            intro v' hv'; rw [hMemTet4] at hv'; dsimp only at hv'
            rcases hv' with rfl | rfl | rfl | rfl <;>
              first | rw [hHtC] | (rw [hHtO, hc0]; linarith)
        · rcases List.mem_flatMap.mp ht2 with ⟨k, _, htk⟩
          rcases List.mem_append.mp htk with htka | htkb
          · exact Or.inr (Or.inr ⟨k, hSlabProf r₀₀ r₀₁ r₁₁ k posPar hr00_01
              (lt_trans hr01_10 hr10_11) htka⟩)
          · exact Or.inr (Or.inr ⟨k, hSlabProf r₀₀ r₁₀ r₁₁ k (!posPar)
              (lt_trans hr00_01 hr01_10) hr10_11 htkb⟩)
      · right; left
        simp only [kstPrism3, List.mem_cons, List.not_mem_nil, or_false] at ht3
        rcases ht3 with rfl | rfl | rfl
        · rw [hOrientFinset]
          refine ⟨?_, O b₁, hTetMem4 _, by rw [hHtO, hc4]; exact hub₁⟩
          intro v' hv'; rw [hMemTet4] at hv'; dsimp only at hv'
          rcases hv' with rfl | rfl | rfl | rfl <;>
            first | rw [hHtC] | (rw [hHtO, hc4]; linarith)
        · rw [hOrientFinset]
          refine ⟨?_, O b₁, hTetMem3 _, by rw [hHtO, hc4]; exact hub₁⟩
          intro v' hv'; rw [hMemTet4] at hv'; dsimp only at hv'
          rcases hv' with rfl | rfl | rfl | rfl <;>
            first | rw [hHtC] | (rw [hHtO, hc4]; linarith)
        · rw [hOrientFinset]
          refine ⟨?_, O b₁, hTetMem4 _, by rw [hHtO, hc4]; exact hub₁⟩
          intro v' hv'; rw [hMemTet4] at hv'; dsimp only at hv'
          rcases hv' with rfl | rfl | rfl | rfl <;>
            first | rw [hHtC] | (rw [hHtO, hc4]; linarith)

  
  let IsEmittedTower (r₀ r₁ r₂ : Fin R) (posPar : Bool) : Prop :=
    r₀ < r₁ ∧ r₁ < r₂ ∧
    ∀ m : Fin 4,
      ∀ tp ∈ kstPrism3
        (C r₀ ⟨m.val, by omega⟩, C r₁ ⟨m.val, by omega⟩, C r₂ ⟨m.val, by omega⟩)
        (C r₀ ⟨m.val + 1, by omega⟩, C r₁ ⟨m.val + 1, by omega⟩, C r₂ ⟨m.val + 1, by omega⟩)
        posPar, tp ∈ tets_sl

  have hTowerTri : ∀ {r₀ r₁ r₂ : Fin R} {posPar : Bool},
      IsEmittedTower r₀ r₁ r₂ posPar →
      ({C r₀ 2, C r₁ 2, C r₂ 2} : Finset (Fin N_n)).card = 3 ∧
      (∃ t₀ ∈ tets_sl, ({C r₀ 2, C r₁ 2, C r₂ 2} : Finset (Fin N_n)) ⊆ zhTetFinset t₀) ∧
      (∀ x ∈ ({C r₀ 2, C r₁ 2, C r₂ 2} : Finset (Fin N_n)), htOf x = c_star) := by
    intro r₀ r₁ r₂ posPar ⟨hr01, hr12, hSlabs⟩
    have h01 : r₀.val < r₁.val := hr01
    have h12 : r₁.val < r₂.val := hr12
    refine ⟨hCardSet3
      (by rw [hC_val, hC_val]; omega)
      (by rw [hC_val, hC_val]; omega)
      (by rw [hC_val, hC_val]; omega), ?_, ?_⟩
    · let tp₂ := kstOrientFix (C r₀ 2, C r₁ 2, C r₂ 2, C r₂ 3) posPar
      have htp₂_mem : tp₂ ∈ tets_sl :=
        hSlabs ⟨2, by omega⟩ tp₂ (hPrismMem1 _ _ _ _ _ _ _)
      refine ⟨tp₂, htp₂_mem, fun x hx => ?_⟩
      dsimp only [tp₂]
      rw [hOrientFinset, hMemTet4]
      rw [hMemSet3] at hx
      rcases hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · intro x hx
      rw [hMemSet3] at hx
      rcases hx with rfl | rfl | rfl <;> rw [hHtC, hc2]

  have hTetTower : ∀ t' ∈ tets_sl,
      (∀ v' ∈ zhTetFinset t', ∃ v : Fin M.n, v' = O v) ∨
      (∃ (r₀ r₁ r₂ : Fin R) (m : Fin 4) (posPar : Bool)
         (tp : Fin N_n × Fin N_n × Fin N_n × Fin N_n),
        IsEmittedTower r₀ r₁ r₂ posPar ∧
        tp ∈ kstPrism3
          (C r₀ ⟨m.val, by omega⟩, C r₁ ⟨m.val, by omega⟩, C r₂ ⟨m.val, by omega⟩)
          (C r₀ ⟨m.val + 1, by omega⟩, C r₁ ⟨m.val + 1, by omega⟩, C r₂ ⟨m.val + 1, by omega⟩)
          posPar ∧
        (∀ r : Fin R, ∀ l : Fin 5, C r l ∈ zhTetFinset t' →
          (r = r₀ ∨ r = r₁ ∨ r = r₂) ∧ C r l ∈ zhTetFinset tp)) := by
    intro t' ht'
    rcases (hMemTetsSl t').mp ht' with ⟨t, ht, ht'_emit⟩
    have hCutSlab : ∀ (ra rb rc : Fin R) (k : Fin 4) (par : Bool),
        ra < rb → rb < rc →
        t' ∈ kstPrism3
          (C ra ⟨k.val, by omega⟩, C rb ⟨k.val, by omega⟩, C rc ⟨k.val, by omega⟩)
          (C ra ⟨k.val + 1, by omega⟩, C rb ⟨k.val + 1, by omega⟩, C rc ⟨k.val + 1, by omega⟩)
          par →
        ∀ r : Fin R, ∀ l : Fin 5, C r l ∈ zhTetFinset t' →
          (r = ra ∨ r = rb ∨ r = rc) ∧ C r l ∈ zhTetFinset t' := by
      intro ra rb rc k par h1 h2 hmem r l hCmem
      refine ⟨?_, hCmem⟩
      have hSix := ((hSlabPrismProps ra rb rc k par h1 h2).2.1 t' hmem).2.2.2.1 _ hCmem
      rcases hSix with h | h | h | h | h | h
      · exact Or.inl (hC_inj h).1
      · exact Or.inr (Or.inl (hC_inj h).1)
      · exact Or.inr (Or.inr (hC_inj h).1)
      · exact Or.inl (hC_inj h).1
      · exact Or.inr (Or.inl (hC_inj h).1)
      · exact Or.inr (Or.inr (hC_inj h).1)
    rcases hSplit5 t ht with ⟨_, hE0⟩ | ⟨_, hE0⟩ |
        ⟨a₀, b₀, b₁, b₂, r₀, r₁, r₂, posPar, _, _, hr01, hr12, _, _, _, _, _, _, _, _, hE0⟩ |
        ⟨a₀, a₁, a₂, b₀, r₀, r₁, r₂, posPar, _, _, hr01, hr12, _, _, _, _, _, _, _, _, hE0⟩ |
        ⟨a₀, a₁, b₀, b₁, r₀₀, r₀₁, r₁₀, r₁₁, posPar, _, _, hr00_01, hr01_10, hr10_11,
         _, _, _, _, _, _, _, _, _, hE0⟩
    · rw [hE0, List.mem_singleton] at ht'_emit; subst ht'_emit
      left
      intro v' hv'; rw [hMemTet4] at hv'
      rcases hv' with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    · rw [hE0, List.mem_singleton] at ht'_emit; subst ht'_emit
      left
      intro v' hv'; rw [hMemTet4] at hv'
      rcases hv' with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    · 
      have hEm : IsEmittedTower r₀ r₁ r₂ posPar := ⟨hr01, hr12, fun m tp htp =>
        (hMemTetsSl tp).mpr ⟨t, ht, by
          rw [hE0]
          exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨m, List.mem_finRange m, htp⟩))⟩⟩
      right
      rw [hE0] at ht'_emit
      rcases List.mem_append.mp ht'_emit with ht12 | ht3
      · rcases List.mem_append.mp ht12 with ht1 | ht2
        · simp only [List.mem_singleton] at ht1; subst ht1
          refine ⟨r₀, r₁, r₂, ⟨0, by omega⟩, posPar,
            kstOrientFix (C r₀ 0, C r₁ 0, C r₂ 0, C r₂ 1) posPar,
            hEm, hPrismMem1 _ _ _ _ _ _ _, ?_⟩
          intro r l hCmem
          rw [hOrientFinset, hMemTet4] at hCmem ⊢
          rcases hCmem with h | h | h | h
          · exact False.elim (hC_ne_O r l a₀ h)
          · exact ⟨Or.inl (hC_inj h).1, Or.inl h⟩
          · exact ⟨Or.inr (Or.inl (hC_inj h).1), Or.inr (Or.inl h)⟩
          · exact ⟨Or.inr (Or.inr (hC_inj h).1), Or.inr (Or.inr (Or.inl h))⟩
        · rcases List.mem_flatMap.mp ht2 with ⟨k, _, htk⟩
          exact ⟨r₀, r₁, r₂, k, posPar, t', hEm, htk,
            hCutSlab r₀ r₁ r₂ k posPar hr01 hr12 htk⟩
      · refine ⟨r₀, r₁, r₂, ⟨3, by omega⟩, posPar,
          kstOrientFix (C r₀ 3, C r₀ 4, C r₁ 4, C r₂ 4) posPar,
          hEm, hPrismMem3 _ _ _ _ _ _ _, ?_⟩
        intro r l hCmem
        rw [hOrientFinset, hMemTet4]
        simp only [kstPrism3, List.mem_cons, List.not_mem_nil, or_false] at ht3
        rcases ht3 with rfl | rfl | rfl
        · rw [hOrientFinset, hMemTet4] at hCmem
          rcases hCmem with h | h | h | h
          · exact ⟨Or.inl (hC_inj h).1, Or.inr (Or.inl h)⟩
          · exact ⟨Or.inr (Or.inl (hC_inj h).1), Or.inr (Or.inr (Or.inl h))⟩
          · exact ⟨Or.inr (Or.inr (hC_inj h).1), Or.inr (Or.inr (Or.inr h))⟩
          · exact False.elim (hC_ne_O r l _ h)
        · rw [hOrientFinset, hMemTet4] at hCmem
          rcases hCmem with h | h | h | h
          · exact ⟨Or.inl (hC_inj h).1, Or.inr (Or.inl h)⟩
          · exact ⟨Or.inr (Or.inl (hC_inj h).1), Or.inr (Or.inr (Or.inl h))⟩
          · exact False.elim (hC_ne_O r l _ h)
          · exact False.elim (hC_ne_O r l _ h)
        · rw [hOrientFinset, hMemTet4] at hCmem
          rcases hCmem with h | h | h | h
          · exact ⟨Or.inl (hC_inj h).1, Or.inr (Or.inl h)⟩
          · exact False.elim (hC_ne_O r l _ h)
          · exact False.elim (hC_ne_O r l _ h)
          · exact False.elim (hC_ne_O r l _ h)
    · 
      have hEm : IsEmittedTower r₀ r₁ r₂ posPar := ⟨hr01, hr12, fun m tp htp =>
        (hMemTetsSl tp).mpr ⟨t, ht, by
          rw [hE0]
          exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨m, List.mem_finRange m, htp⟩))⟩⟩
      right
      rw [hE0] at ht'_emit
      rcases List.mem_append.mp ht'_emit with ht12 | ht3
      · rcases List.mem_append.mp ht12 with ht1 | ht2
        · refine ⟨r₀, r₁, r₂, ⟨0, by omega⟩, posPar,
            kstOrientFix (C r₀ 0, C r₁ 0, C r₂ 0, C r₂ 1) posPar,
            hEm, hPrismMem1 _ _ _ _ _ _ _, ?_⟩
          intro r l hCmem
          rw [hOrientFinset, hMemTet4]
          simp only [kstPrism3, List.mem_cons, List.not_mem_nil, or_false] at ht1
          rcases ht1 with rfl | rfl | rfl
          · rw [hOrientFinset, hMemTet4] at hCmem
            rcases hCmem with h | h | h | h
            · exact ⟨Or.inl (hC_inj h).1, Or.inl h⟩
            · exact ⟨Or.inr (Or.inl (hC_inj h).1), Or.inr (Or.inl h)⟩
            · exact ⟨Or.inr (Or.inr (hC_inj h).1), Or.inr (Or.inr (Or.inl h))⟩
            · exact False.elim (hC_ne_O r l _ h)
          · rw [hOrientFinset, hMemTet4] at hCmem
            rcases hCmem with h | h | h | h
            · exact ⟨Or.inl (hC_inj h).1, Or.inl h⟩
            · exact ⟨Or.inr (Or.inl (hC_inj h).1), Or.inr (Or.inl h)⟩
            · exact False.elim (hC_ne_O r l _ h)
            · exact False.elim (hC_ne_O r l _ h)
          · rw [hOrientFinset, hMemTet4] at hCmem
            rcases hCmem with h | h | h | h
            · exact ⟨Or.inl (hC_inj h).1, Or.inl h⟩
            · exact False.elim (hC_ne_O r l _ h)
            · exact False.elim (hC_ne_O r l _ h)
            · exact False.elim (hC_ne_O r l _ h)
        · rcases List.mem_flatMap.mp ht2 with ⟨k, _, htk⟩
          exact ⟨r₀, r₁, r₂, k, posPar, t', hEm, htk,
            hCutSlab r₀ r₁ r₂ k posPar hr01 hr12 htk⟩
      · simp only [List.mem_singleton] at ht3; subst ht3
        refine ⟨r₀, r₁, r₂, ⟨3, by omega⟩, posPar,
          kstOrientFix (C r₀ 3, C r₀ 4, C r₁ 4, C r₂ 4) posPar,
          hEm, hPrismMem3 _ _ _ _ _ _ _, ?_⟩
        intro r l hCmem
        rw [hOrientFinset, hMemTet4] at hCmem ⊢
        rcases hCmem with h | h | h | h
        · exact ⟨Or.inl (hC_inj h).1, Or.inr (Or.inl h)⟩
        · exact ⟨Or.inr (Or.inl (hC_inj h).1), Or.inr (Or.inr (Or.inl h))⟩
        · exact ⟨Or.inr (Or.inr (hC_inj h).1), Or.inr (Or.inr (Or.inr h))⟩
        · exact False.elim (hC_ne_O r l b₀ h)
    · 
      have hr01_11 : r₀₁ < r₁₁ := lt_trans hr01_10 hr10_11
      have hr00_10 : r₀₀ < r₁₀ := lt_trans hr00_01 hr01_10
      have hEm1 : IsEmittedTower r₀₀ r₀₁ r₁₁ posPar := ⟨hr00_01, hr01_11, fun m tp htp =>
        (hMemTetsSl tp).mpr ⟨t, ht, by
          rw [hE0]
          exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨m, List.mem_finRange m, List.mem_append_left _ htp⟩))⟩⟩
      have hEm2 : IsEmittedTower r₀₀ r₁₀ r₁₁ (!posPar) := ⟨hr00_10, hr10_11, fun m tp htp =>
        (hMemTetsSl tp).mpr ⟨t, ht, by
          rw [hE0]
          exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨m, List.mem_finRange m, List.mem_append_right _ htp⟩))⟩⟩
      right
      rw [hE0] at ht'_emit
      rcases List.mem_append.mp ht'_emit with ht12 | ht3
      · rcases List.mem_append.mp ht12 with ht1 | ht2
        · 
          simp only [kstPrism3, List.mem_cons, List.not_mem_nil, or_false] at ht1
          rcases ht1 with rfl | rfl | rfl
          · 
            refine ⟨r₀₀, r₀₁, r₁₁, ⟨0, by omega⟩, posPar,
              kstOrientFix (C r₀₀ 0, C r₀₁ 0, C r₁₁ 0, C r₁₁ 1) posPar,
              hEm1, hPrismMem1 _ _ _ _ _ _ _, ?_⟩
            intro r l hCmem
            rw [hOrientFinset, hMemTet4] at hCmem ⊢
            rcases hCmem with h | h | h | h
            · exact ⟨Or.inl (hC_inj h).1, Or.inl h⟩
            · exact ⟨Or.inr (Or.inl (hC_inj h).1), Or.inr (Or.inl h)⟩
            · exact False.elim (hC_ne_O r l a₀ h)
            · exact False.elim (hC_ne_O r l a₁ h)
          · 
            refine ⟨r₀₀, r₀₁, r₁₁, ⟨0, by omega⟩, posPar,
              kstOrientFix (C r₀₀ 0, C r₀₁ 0, C r₁₁ 0, C r₁₁ 1) posPar,
              hEm1, hPrismMem1 _ _ _ _ _ _ _, ?_⟩
            intro r l hCmem
            rw [hOrientFinset, hMemTet4] at hCmem ⊢
            rcases hCmem with h | h | h | h
            · exact ⟨Or.inl (hC_inj h).1, Or.inl h⟩
            · exact ⟨Or.inr (Or.inl (hC_inj h).1), Or.inr (Or.inl h)⟩
            · exact False.elim (hC_ne_O r l a₁ h)
            · exact ⟨Or.inr (Or.inr (hC_inj h).1), Or.inr (Or.inr (Or.inl h))⟩
          · 
            refine ⟨r₀₀, r₁₀, r₁₁, ⟨0, by omega⟩, !posPar,
              kstOrientFix (C r₀₀ 0, C r₁₀ 0, C r₁₁ 0, C r₁₁ 1) (!posPar),
              hEm2, hPrismMem1 _ _ _ _ _ _ _, ?_⟩
            intro r l hCmem
            rw [hOrientFinset, hMemTet4] at hCmem ⊢
            rcases hCmem with h | h | h | h
            · exact ⟨Or.inl (hC_inj h).1, Or.inl h⟩
            · exact ⟨Or.inr (Or.inl (hC_inj h).1), Or.inr (Or.inl h)⟩
            · exact ⟨Or.inr (Or.inr (hC_inj h).1), Or.inr (Or.inr (Or.inl h))⟩
            · exact False.elim (hC_ne_O r l a₁ h)
        · 
          rcases List.mem_flatMap.mp ht2 with ⟨k, _, htk⟩
          rcases List.mem_append.mp htk with htka | htkb
          · exact ⟨r₀₀, r₀₁, r₁₁, k, posPar, t', hEm1, htka,
              hCutSlab r₀₀ r₀₁ r₁₁ k posPar hr00_01 hr01_11 htka⟩
          · exact ⟨r₀₀, r₁₀, r₁₁, k, !posPar, t', hEm2, htkb,
              hCutSlab r₀₀ r₁₀ r₁₁ k (!posPar) hr00_10 hr10_11 htkb⟩
      · 
        simp only [kstPrism3, List.mem_cons, List.not_mem_nil, or_false] at ht3
        rcases ht3 with rfl | rfl | rfl
        · 
          refine ⟨r₀₀, r₁₀, r₁₁, ⟨3, by omega⟩, !posPar,
            kstOrientFix (C r₀₀ 3, C r₀₀ 4, C r₁₀ 4, C r₁₁ 4) (!posPar),
            hEm2, hPrismMem3 _ _ _ _ _ _ _, ?_⟩
          intro r l hCmem
          rw [hOrientFinset, hMemTet4] at hCmem ⊢
          rcases hCmem with h | h | h | h
          · exact ⟨Or.inl (hC_inj h).1, Or.inr (Or.inl h)⟩
          · exact ⟨Or.inr (Or.inl (hC_inj h).1), Or.inr (Or.inr (Or.inl h))⟩
          · exact False.elim (hC_ne_O r l b₀ h)
          · exact False.elim (hC_ne_O r l b₁ h)
        · 
          refine ⟨r₀₀, r₁₀, r₁₁, ⟨3, by omega⟩, !posPar,
            kstOrientFix (C r₀₀ 3, C r₀₀ 4, C r₁₀ 4, C r₁₁ 4) (!posPar),
            hEm2, hPrismMem3 _ _ _ _ _ _ _, ?_⟩
          intro r l hCmem
          rw [hOrientFinset, hMemTet4] at hCmem ⊢
          rcases hCmem with h | h | h | h
          · exact ⟨Or.inl (hC_inj h).1, Or.inr (Or.inl h)⟩
          · exact ⟨Or.inr (Or.inl (hC_inj h).1), Or.inr (Or.inr (Or.inl h))⟩
          · exact False.elim (hC_ne_O r l b₁ h)
          · exact ⟨Or.inr (Or.inr (hC_inj h).1), Or.inr (Or.inr (Or.inr h))⟩
        · 
          refine ⟨r₀₀, r₀₁, r₁₁, ⟨3, by omega⟩, posPar,
            kstOrientFix (C r₀₀ 3, C r₀₀ 4, C r₀₁ 4, C r₁₁ 4) posPar,
            hEm1, hPrismMem3 _ _ _ _ _ _ _, ?_⟩
          intro r l hCmem
          rw [hOrientFinset, hMemTet4] at hCmem ⊢
          rcases hCmem with h | h | h | h
          · exact ⟨Or.inl (hC_inj h).1, Or.inr (Or.inl h)⟩
          · exact ⟨Or.inr (Or.inl (hC_inj h).1), Or.inr (Or.inr (Or.inl h))⟩
          · exact ⟨Or.inr (Or.inr (hC_inj h).1), Or.inr (Or.inr (Or.inr h))⟩
          · exact False.elim (hC_ne_O r l b₁ h)

  
  clear hSplit5 hMemTetsSl hSlabPrismProps hTowerSlabsNodup hPrism6

  
  have hSignDef : ∀ t' ∈ tets_sl, ∀ m : Fin 5,
      let c_m := c_star + ((m.val : ℝ) - 2) * ε_star
      ((∀ v' ∈ zhTetFinset t', htOf v' ≤ c_m) ∨
       (∀ v' ∈ zhTetFinset t', c_m ≤ htOf v')) ∧
      ¬ (∀ v' ∈ zhTetFinset t', htOf v' = c_m) := by
    intro t' ht' m
    change ((∀ v' ∈ zhTetFinset t', htOf v' ≤ cOf m) ∨
            (∀ v' ∈ zhTetFinset t', cOf m ≤ htOf v')) ∧
           ¬ (∀ v' ∈ zhTetFinset t', htOf v' = cOf m)
    rcases hProfile t' ht' with ⟨hLe0, w', hw', hw'_lt⟩ | ⟨hGe4, w', hw', hw'_gt⟩ |
        ⟨k, hInSlab, _, ⟨w₀, hw₀, hw₀_eq⟩, ⟨w₁, hw₁, hw₁_eq⟩⟩
    · have hc0m : cOf 0 ≤ cOf m := hc_mono (Nat.zero_le m.val)
      refine ⟨Or.inl (fun v' hv' => le_trans (hLe0 v' hv') hc0m), fun hAllEq => ?_⟩
      linarith [hAllEq w' hw']
    · have hcm4 : cOf m ≤ cOf 4 := hc_mono (by have := m.isLt; omega)
      refine ⟨Or.inr (fun v' hv' => le_trans hcm4 (hGe4 v' hv')), fun hAllEq => ?_⟩
      linarith [hAllEq w' hw']
    · by_cases hmk : m.val ≤ k.val
      · have hcm_le : cOf m ≤ cOf ⟨k.val, by omega⟩ := hc_mono hmk
        have hk_lt : cOf ⟨k.val, by omega⟩ < cOf ⟨k.val + 1, by omega⟩ :=
          hc_strict (by dsimp only; omega)
        refine ⟨Or.inr (fun v' hv' => le_trans hcm_le (hInSlab v' hv').1), fun hAllEq => ?_⟩
        linarith [hAllEq w₁ hw₁, hw₁_eq]
      · have hkm : k.val + 1 ≤ m.val := by omega
        have hle_cm : cOf ⟨k.val + 1, by omega⟩ ≤ cOf m := hc_mono hkm
        have hk_lt : cOf ⟨k.val, by omega⟩ < cOf ⟨k.val + 1, by omega⟩ :=
          hc_strict (by dsimp only; omega)
        refine ⟨Or.inl (fun v' hv' => le_trans (hInSlab v' hv').2 hle_cm), fun hAllEq => ?_⟩
        linarith [hAllEq w₀ hw₀, hw₀_eq]

  
  have hOrigIso : ∀ t' ∈ tets_sl, ∀ v : Fin M.n, O v ∈ zhTetFinset t' →
      (u v < c_lo ∧ ∀ v' ∈ zhTetFinset t', htOf v' ≤ c_lo) ∨
      (c_hi < u v ∧ ∀ v' ∈ zhTetFinset t', c_hi ≤ htOf v') := by
    intro t' ht' v hvO
    rcases hProfile t' ht' with ⟨hLe0, _⟩ | ⟨hGe4, _⟩ | ⟨_, _, hNoO, _⟩
    · left
      have huv_le : u v ≤ c_lo := by rw [← hHtO v, ← hc0]; exact hLe0 (O v) hvO
      have huv_lt : u v < c_lo := by
        rcases hAvoid' v with hlo | hhi
        · exact hlo
        · exfalso; linarith
      exact ⟨huv_lt, fun v' hv' => by rw [← hc0]; exact hLe0 v' hv'⟩
    · right
      have huv_ge : c_hi ≤ u v := by rw [← hHtO v, ← hc4]; exact hGe4 (O v) hvO
      have huv_gt : c_hi < u v := by
        rcases hAvoid' v with hlo | hhi
        · exfalso; linarith
        · exact hhi
      exact ⟨huv_gt, fun v' hv' => by rw [← hc4]; exact hGe4 v' hv'⟩
    · exact False.elim (hNoO v hvO)

  
  have hLink2 : ∀ t' ∈ tets_sl, ∀ r₁ r₂ : Fin R, ∀ m₁ m₂ : Fin 5,
      C r₁ m₁ ∈ zhTetFinset t' → C r₂ m₂ ∈ zhTetFinset t' →
      ∃ s₁ s₂ : Finset (Fin N_n),
        s₁.card = 3 ∧ s₂.card = 3 ∧
        (∃ t₁ ∈ tets_sl, s₁ ⊆ zhTetFinset t₁) ∧
        (∃ t₂ ∈ tets_sl, s₂ ⊆ zhTetFinset t₂) ∧
        (∀ x ∈ s₁ ∪ s₂, htOf x = c_star) ∧
        C r₁ 2 ∈ s₁ ∧ C r₂ 2 ∈ s₂ ∧ (s₁ ∩ s₂).Nonempty := by
    intro t' ht' r₁ r₂ m₁ m₂ hC1 hC2
    rcases hTetTower t' ht' with hPure | ⟨ra, rb, rc, _, posPar, _, hEm, _, hCut⟩
    · obtain ⟨v, hv⟩ := hPure (C r₁ m₁) hC1
      exact False.elim (hC_ne_O r₁ m₁ v hv)
    · obtain ⟨hCard_tri, hEx_tri, hEv_tri⟩ := hTowerTri hEm
      have hr1 := (hCut r₁ m₁ hC1).1
      have hr2 := (hCut r₂ m₂ hC2).1
      let s_tri : Finset (Fin N_n) := {C ra 2, C rb 2, C rc 2}
      refine ⟨s_tri, s_tri, hCard_tri, hCard_tri, hEx_tri, hEx_tri, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rw [Finset.union_self] at hx
        exact hEv_tri x hx
      · dsimp only [s_tri]; rw [hMemSet3]
        exact hMapOr3 (fun r => C r 2) hr1
      · dsimp only [s_tri]; rw [hMemSet3]
        exact hMapOr3 (fun r => C r 2) hr2
      · rw [Finset.inter_self]
        exact ⟨C ra 2, by dsimp only [s_tri]; rw [hMemSet3]; exact Or.inl rfl⟩

  
  have hTri2Prism : ∀ s₀_tri : Finset (Fin N_n),
      s₀_tri.card = 3 →
      (∃ t₀ ∈ tets_sl, s₀_tri ⊆ zhTetFinset t₀) →
      (∀ x ∈ s₀_tri, htOf x = c_star) →
      ∃ r₀ r₁ r₂ : Fin R,
        r₀ < r₁ ∧ r₁ < r₂ ∧ s₀_tri = {C r₀ 2, C r₁ 2, C r₂ 2} ∧
        ∀ m : Fin 4, ∃ posPar : Bool,
          ∀ tp ∈ kstPrism3
            (C r₀ ⟨m.val, by omega⟩, C r₁ ⟨m.val, by omega⟩, C r₂ ⟨m.val, by omega⟩)
            (C r₀ ⟨m.val + 1, by omega⟩, C r₁ ⟨m.val + 1, by omega⟩, C r₂ ⟨m.val + 1, by omega⟩)
            posPar, tp ∈ tets_sl := by
    intro s₀_tri hs_card ⟨t₀, ht₀, hs_sub⟩ hs_eval
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < s₀_tri.card)
    obtain ⟨rx₀, hrx₀⟩ := (hHtSigma x₀).mp (hs_eval x₀ hx₀)
    rcases hTetTower t₀ ht₀ with hPure | ⟨r₀, r₁, r₂, _, posPar, _, hEm, _, hCut⟩
    · obtain ⟨v, hv⟩ := hPure (C rx₀ 2) (hs_sub (hrx₀ ▸ hx₀))
      exact False.elim (hC_ne_O rx₀ 2 v hv)
    · obtain ⟨hCard_tri, _, _⟩ := hTowerTri hEm
      have hsub_tri : s₀_tri ⊆ ({C r₀ 2, C r₁ 2, C r₂ 2} : Finset (Fin N_n)) := by
        intro x hx
        obtain ⟨rx, rfl⟩ := (hHtSigma x).mp (hs_eval x hx)
        have hrx_in := (hCut rx 2 (hs_sub hx)).1
        rw [hMemSet3]
        exact hMapOr3 (fun r => C r 2) hrx_in
      have heq_tri : s₀_tri = {C r₀ 2, C r₁ 2, C r₂ 2} :=
        Finset.eq_of_subset_of_card_le hsub_tri (by omega)
      exact ⟨r₀, r₁, r₂, hEm.1, hEm.2.1, heq_tri, fun m => ⟨posPar, hEm.2.2 m⟩⟩

  
  have hCollarCover : ∀ z ∈ {w : Fin N_n → ℝ | ∃ t' ∈ tets_sl, w ∈ zhSimplexCarrier N_n (zhTetFinset t')},
      (∀ v : Fin M.n, z (O v) = 0) →
      ∃ r₀ r₁ r₂ : Fin R, ∃ m : Fin 4, ∃ posPar : Bool,
        r₀ < r₁ ∧ r₁ < r₂ ∧
        (∃ t₀ ∈ tets_sl, ({C r₀ 2, C r₁ 2, C r₂ 2} : Finset (Fin N_n)) ⊆ zhTetFinset t₀) ∧
        ∃ tp ∈ kstPrism3
          (C r₀ ⟨m.val, by omega⟩, C r₁ ⟨m.val, by omega⟩, C r₂ ⟨m.val, by omega⟩)
          (C r₀ ⟨m.val + 1, by omega⟩, C r₁ ⟨m.val + 1, by omega⟩, C r₂ ⟨m.val + 1, by omega⟩)
          posPar, z ∈ zhSimplexCarrier N_n (zhTetFinset tp) := by
    intro z ⟨t', ht', hz_simp⟩ hzO
    rcases hTetTower t' ht' with hPure | ⟨r₀, r₁, r₂, m, posPar, tp, hEm, htp_mem, hCut⟩
    · exfalso
      have hz_zero : ∀ i : Fin N_n, z i = 0 := by
        intro i
        by_cases hi : i ∈ zhTetFinset t'
        · obtain ⟨v, rfl⟩ := hPure i hi
          exact hzO v
        · exact hz_simp.2.2 i hi
      have hsum0 : ∑ i : Fin N_n, z i = 0 :=
        Finset.sum_eq_zero (fun i _ => hz_zero i)
      linarith [hz_simp.2.1]
    · obtain ⟨_, hEx_tri, _⟩ := hTowerTri hEm
      refine ⟨r₀, r₁, r₂, m, posPar, hEm.1, hEm.2.1, hEx_tri, tp, htp_mem,
        hz_simp.1, hz_simp.2.1, ?_⟩
      intro i hi_not_tp
      by_cases hi_t' : i ∈ zhTetFinset t'
      · rcases hVertDich i with ⟨r, l, rfl⟩ | ⟨v, rfl⟩
        · exact absurd (hCut r l hi_t').2 hi_not_tp
        · exact hzO v
      · exact hz_simp.2.2 i hi_t'

  exact ⟨hN_ne, hLocNodupAndCard4.1, hLocNodupAndCard4.2, hN_no_orphan,
    (fun t' ht' m =>
      let ⟨hOr, hNeAll⟩ := hSignDef t' ht' m
      ⟨hOr.imp
        (fun hLe v' hv' => le_trans (le_of_eq (hHtEval_eq v')) (hLe v' hv'))
        (fun hGe v' hv' => le_trans (hGe v' hv') (le_of_eq (hHtEval_eq v').symm)),
       fun hAll => hNeAll (fun v' hv' => (hHtEval_eq v').symm.trans (hAll v' hv'))⟩),
    hUnsplitFace,
    (fun t' ht' v hvO =>
      (hOrigIso t' ht' v hvO).imp
        (fun ⟨h1, h2⟩ => ⟨h1, fun v' hv' => le_trans (le_of_eq (hHtEval_eq v')) (h2 v' hv')⟩)
        (fun ⟨h1, h2⟩ => ⟨h1, fun v' hv' => le_trans (h2 v' hv') (le_of_eq (hHtEval_eq v').symm)⟩)),
    (fun t' ht' r₁ r₂ m₁ m₂ hC1 hC2 =>
      let ⟨s₁, s₂, hc1, hc2, hex1, hex2, hev, hm1, hm2, hne⟩ :=
        hLink2 t' ht' r₁ r₂ m₁ m₂ hC1 hC2
      ⟨s₁, s₂, hc1, hc2, hex1, hex2,
       fun x hx => (hHtEval_eq x).trans (hev x hx), hm1, hm2, hne⟩),
    (fun s₀_tri hcard hsub heval =>
      hTri2Prism s₀_tri hcard hsub (fun x hx => (hHtEval_eq x).symm.trans (heval x hx))),
    hCollarCover⟩


theorem pecs_band_pos_refinement_and_global_nodup : ∀ (M : ZHCombMan3) (u : Fin M.n → ℝ) (c_star ε_star : ℝ),
      0 < ε_star →
      (M.tets.map zhTetFinset).Nodup →
      (∀ t ∈ M.tets, (zhTetFinset t).card = 4) →
      (∀ v : Fin M.n, u v ∉ Set.Icc (c_star - 2 * ε_star) (c_star + 2 * ε_star)) →
      let N_sl := pecsBandMan M u c_star ε_star
      let π_sl := pecsBandProj M u c_star ε_star
      (∀ t ∈ M.tets, ∀ t' ∈ pecsBandEmitTets M u c_star ε_star t, pecsTetRefinesPos π_sl t' t) ∧
      ((∀ t ∈ M.tets, ((pecsBandEmitTets M u c_star ε_star t).map zhTetFinset).Nodup) →
        (N_sl.tets.map zhTetFinset).Nodup) :=
by
  
  
  
  have hDet3MkR3 : ∀ (x₀ y₀ z₀ x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ : ℝ),
      det3Vec (BraidClosure.mkR3 x₁ y₁ z₁ - BraidClosure.mkR3 x₀ y₀ z₀)
              (BraidClosure.mkR3 x₂ y₂ z₂ - BraidClosure.mkR3 x₀ y₀ z₀)
              (BraidClosure.mkR3 x₃ y₃ z₃ - BraidClosure.mkR3 x₀ y₀ z₀) =
      (x₁ - x₀) * ((y₂ - y₀) * (z₃ - z₀) - (z₂ - z₀) * (y₃ - y₀)) -
      (y₁ - y₀) * ((x₂ - x₀) * (z₃ - z₀) - (z₂ - z₀) * (x₃ - x₀)) +
      (z₁ - z₀) * ((x₂ - x₀) * (y₃ - y₀) - (y₂ - y₀) * (x₃ - x₀)) := by
    intro x₀ y₀ z₀ x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃
    simp [det3Vec, BraidClosure.mkR3, PiLp.sub_apply]

  have hDet3Swap23 : ∀ (u₁ u₂ u₃ : R3), det3Vec u₁ u₃ u₂ = - det3Vec u₁ u₂ u₃ := by
    intro u₁ u₂ u₃
    unfold det3Vec
    ring

  let rawPrism3 {α : Type} (B T : α × α × α) : List (α × α × α × α) :=
    [(B.1, B.2.1, B.2.2, T.2.2), (B.1, B.2.1, T.2.2, T.2.1), (B.1, T.1, T.2.1, T.2.2)]

  have hKstPrismEqMap : ∀ {N : ℕ} (B T : Fin N × Fin N × Fin N) (b : Bool),
      kstPrism3 B T b = (rawPrism3 B T).map (fun τ => kstOrientFix τ b) := by
    intro N B T b
    rfl

  have hMapRawPrism3 : ∀ {α β : Type} (g : α → β) (B T : α × α × α) (τ : α × α × α × α),
      τ ∈ rawPrism3 B T →
      (g τ.1, g τ.2.1, g τ.2.2.1, g τ.2.2.2) ∈
        rawPrism3 (g B.1, g B.2.1, g B.2.2) (g T.1, g T.2.1, g T.2.2) := by
    intro α β g B T τ hτ
    rcases List.mem_cons.mp hτ with rfl | hτ
    · exact List.mem_cons_self
    · rcases List.mem_cons.mp hτ with rfl | hτ
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_singleton.mp hτ with rfl
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

  have hRawPrismVerts : ∀ {α : Type} (P : α → Prop) (B T : α × α × α),
      P B.1 → P B.2.1 → P B.2.2 → P T.1 → P T.2.1 → P T.2.2 →
      ∀ τ ∈ rawPrism3 B T, P τ.1 ∧ P τ.2.1 ∧ P τ.2.2.1 ∧ P τ.2.2.2 := by
    intro α P B T hB1 hB2 hB3 hT1 hT2 hT3 τ hτ
    rcases List.mem_cons.mp hτ with rfl | hτ
    · exact ⟨hB1, hB2, hB3, hT3⟩
    · rcases List.mem_cons.mp hτ with rfl | hτ
      · exact ⟨hB1, hB2, hT3, hT2⟩
      · rcases List.mem_singleton.mp hτ with rfl
        exact ⟨hB1, hT1, hT2, hT3⟩

  have hNodup3Ne : ∀ {α : Type} {x y z : α}, [x, y, z].Nodup → x ≠ y ∧ x ≠ z ∧ y ≠ z := by
    intro α x y z h
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at h
    tauto

  have hDivLt : ∀ {a b d : ℝ}, a < b → 0 < d → a / d < b / d := by
    intro a b d hab hd
    have hpos : 0 < (b - a) / d := div_pos (sub_pos.mpr hab) hd
    rw [sub_div] at hpos
    linarith

  have hDivLtOne : ∀ {a d : ℝ}, a < d → 0 < d → a / d < 1 := by
    intro a d had hd
    have h1 : d / d = 1 := div_self (ne_of_gt hd)
    linarith [hDivLt had hd]

  have hDiagPrismPos : ∀ (p₀ p₁ p₂ q₀ q₁ q₂ : ℝ),
      0 < p₀ → 0 < p₁ → 0 < p₂ → 0 < q₀ → 0 < q₁ → 0 < q₂ →
      p₀ < q₀ → p₁ < q₁ → p₂ < q₂ →
      ∀ τ ∈ rawPrism3
        (BraidClosure.mkR3 p₀ 0 0, BraidClosure.mkR3 0 p₁ 0, BraidClosure.mkR3 0 0 p₂)
        (BraidClosure.mkR3 q₀ 0 0, BraidClosure.mkR3 0 q₁ 0, BraidClosure.mkR3 0 0 q₂),
        0 < det3Vec (τ.2.1 - τ.1) (τ.2.2.1 - τ.1) (τ.2.2.2 - τ.1) := by
    intro p₀ p₁ p₂ q₀ q₁ q₂ hp₀ hp₁ hp₂ _hq₀ hq₁ hq₂ hlt₀ hlt₁ hlt₂ τ hτ
    have hd₀ : 0 < q₀ - p₀ := sub_pos.mpr hlt₀
    have hd₁ : 0 < q₁ - p₁ := sub_pos.mpr hlt₁
    have hd₂ : 0 < q₂ - p₂ := sub_pos.mpr hlt₂
    rcases List.mem_cons.mp hτ with rfl | hτ
    · rw [hDet3MkR3]
      refine lt_of_lt_of_eq (b := p₀ * p₁ * (q₂ - p₂)) (by positivity) ?_
      ring
    · rcases List.mem_cons.mp hτ with rfl | hτ
      · rw [hDet3MkR3]
        refine lt_of_lt_of_eq (b := p₀ * (q₁ - p₁) * q₂) (by positivity) ?_
        ring
      · rcases List.mem_singleton.mp hτ with rfl
        rw [hDet3MkR3]
        refine lt_of_lt_of_eq (b := (q₀ - p₀) * q₁ * q₂) (by positivity) ?_
        ring

  have hDiagPrismNeg : ∀ (p₀ p₁ p₂ q₀ q₁ q₂ : ℝ),
      0 < p₀ → 0 < p₁ → 0 < p₂ → 0 < q₀ → 0 < q₁ → 0 < q₂ →
      q₀ < p₀ → q₁ < p₁ → q₂ < p₂ →
      ∀ τ ∈ rawPrism3
        (BraidClosure.mkR3 p₀ 0 0, BraidClosure.mkR3 0 p₁ 0, BraidClosure.mkR3 0 0 p₂)
        (BraidClosure.mkR3 q₀ 0 0, BraidClosure.mkR3 0 q₁ 0, BraidClosure.mkR3 0 0 q₂),
        det3Vec (τ.2.1 - τ.1) (τ.2.2.1 - τ.1) (τ.2.2.2 - τ.1) < 0 := by
    intro p₀ p₁ p₂ q₀ q₁ q₂ hp₀ hp₁ _hp₂ _hq₀ hq₁ hq₂ hlt₀ hlt₁ hlt₂ τ hτ
    have hd₀ : 0 < p₀ - q₀ := sub_pos.mpr hlt₀
    have hd₁ : 0 < p₁ - q₁ := sub_pos.mpr hlt₁
    have hd₂ : 0 < p₂ - q₂ := sub_pos.mpr hlt₂
    rcases List.mem_cons.mp hτ with rfl | hτ
    · rw [hDet3MkR3]
      refine lt_of_eq_of_lt (b := -(p₀ * p₁ * (p₂ - q₂))) ?_ (neg_neg_of_pos (by positivity))
      ring
    · rcases List.mem_cons.mp hτ with rfl | hτ
      · rw [hDet3MkR3]
        refine lt_of_eq_of_lt (b := -(p₀ * (p₁ - q₁) * q₂)) ?_ (neg_neg_of_pos (by positivity))
        ring
      · rcases List.mem_singleton.mp hτ with rfl
        rw [hDet3MkR3]
        refine lt_of_eq_of_lt (b := -((p₀ - q₀) * q₁ * q₂)) ?_ (neg_neg_of_pos (by positivity))
        ring

  
  have hTwoTwoBotPos : ∀ (α₀ α₁ β₀ β₁ : ℝ),
      0 < α₀ → 0 < α₁ → 0 < β₀ → 0 < β₁ →
      let D₀₀ := α₀ + β₀
      let D₀₁ := α₀ + β₁
      let D₁₀ := α₁ + β₀
      let D₁₁ := α₁ + β₁
      ∀ τ ∈ rawPrism3
        (BraidClosure.mkR3 0 (α₀ / D₀₀) 0,
         BraidClosure.mkR3 0 0 (α₀ / D₀₁),
         BraidClosure.mkR3 0 0 0)
        (BraidClosure.mkR3 (β₀ / D₁₀) (α₁ / D₁₀) 0,
         BraidClosure.mkR3 (β₁ / D₁₁) 0 (α₁ / D₁₁),
         BraidClosure.mkR3 1 0 0),
        0 < det3Vec (τ.2.1 - τ.1) (τ.2.2.1 - τ.1) (τ.2.2.2 - τ.1) := by
    intro α₀ α₁ β₀ β₁ hα₀ hα₁ hβ₀ hβ₁ D₀₀ D₀₁ D₁₀ D₁₁ τ hτ
    have hD₀₀ : 0 < D₀₀ := by dsimp [D₀₀]; linarith
    have hD₀₁ : 0 < D₀₁ := by dsimp [D₀₁]; linarith
    have hD₁₀ : 0 < D₁₀ := by dsimp [D₁₀]; linarith
    have hD₁₁ : 0 < D₁₁ := by dsimp [D₁₁]; linarith
    rcases List.mem_cons.mp hτ with rfl | hτ
    · rw [hDet3MkR3]
      refine lt_of_lt_of_eq (b := α₀ ^ 2 / (D₀₀ * D₀₁)) (by positivity) ?_
      dsimp only [D₀₀, D₀₁]; field_simp; ring
    · rcases List.mem_cons.mp hτ with rfl | hτ
      · rw [hDet3MkR3]
        refine lt_of_lt_of_eq (b := (α₀ * α₁ * β₁) / (D₀₀ * D₀₁ * D₁₁)) (by positivity) ?_
        dsimp only [D₀₀, D₀₁, D₁₁]; field_simp; ring
      · rcases List.mem_singleton.mp hτ with rfl
        rw [hDet3MkR3]
        refine lt_of_lt_of_eq (b := (α₁ ^ 2 * β₀) / (D₀₀ * D₁₀ * D₁₁)) (by positivity) ?_
        dsimp only [D₀₀, D₁₀, D₁₁]; field_simp; ring

  have hTwoTwoTopPos : ∀ (α₀ α₁ β₀ β₁ : ℝ),
      0 < α₀ → 0 < α₁ → 0 < β₀ → 0 < β₁ →
      let D₀₀ := α₀ + β₀
      let D₀₁ := α₀ + β₁
      let D₁₀ := α₁ + β₀
      let D₁₁ := α₁ + β₁
      ∀ τ ∈ rawPrism3
        (BraidClosure.mkR3 0 (α₀ / D₀₀) 0,
         BraidClosure.mkR3 (β₀ / D₁₀) (α₁ / D₁₀) 0,
         BraidClosure.mkR3 0 1 0)
        (BraidClosure.mkR3 0 0 (α₀ / D₀₁),
         BraidClosure.mkR3 (β₁ / D₁₁) 0 (α₁ / D₁₁),
         BraidClosure.mkR3 0 0 1),
        0 < det3Vec (τ.2.1 - τ.1) (τ.2.2.1 - τ.1) (τ.2.2.2 - τ.1) := by
    intro α₀ α₁ β₀ β₁ hα₀ hα₁ hβ₀ hβ₁ D₀₀ D₀₁ D₁₀ D₁₁ τ hτ
    have hD₀₀ : 0 < D₀₀ := by dsimp [D₀₀]; linarith
    have hD₀₁ : 0 < D₀₁ := by dsimp [D₀₁]; linarith
    have hD₁₀ : 0 < D₁₀ := by dsimp [D₁₀]; linarith
    have hD₁₁ : 0 < D₁₁ := by dsimp [D₁₁]; linarith
    rcases List.mem_cons.mp hτ with rfl | hτ
    · rw [hDet3MkR3]
      refine lt_of_lt_of_eq (b := β₀ ^ 2 / (D₀₀ * D₁₀)) (by positivity) ?_
      dsimp only [D₀₀, D₁₀]; field_simp; ring
    · rcases List.mem_cons.mp hτ with rfl | hτ
      · rw [hDet3MkR3]
        refine lt_of_lt_of_eq (b := (α₁ * β₀ * β₁) / (D₀₀ * D₁₀ * D₁₁)) (by positivity) ?_
        dsimp only [D₀₀, D₁₀, D₁₁]; field_simp; ring
      · rcases List.mem_singleton.mp hτ with rfl
        rw [hDet3MkR3]
        refine lt_of_lt_of_eq (b := (α₀ * β₁ ^ 2) / (D₀₀ * D₀₁ * D₁₁)) (by positivity) ?_
        dsimp only [D₀₀, D₀₁, D₁₁]; field_simp; ring

  have hTwoTwoSlab1Pos : ∀ (α₀ α₁ bp₀ bp₁ ε : ℝ),
      0 < α₀ → 0 < α₁ → 0 < bp₀ → 0 < bp₁ → 0 < ε →
      let D₀₀ := α₀ + bp₀ + ε
      let D₀₁ := α₀ + bp₁ + ε
      let D₁₁ := α₁ + bp₁ + ε
      ∀ τ ∈ rawPrism3
        (BraidClosure.mkR3 0 (α₀ / D₀₀) 0,
         BraidClosure.mkR3 0 0 (α₀ / D₀₁),
         BraidClosure.mkR3 ((bp₁ + ε) / D₁₁) 0 (α₁ / D₁₁))
        (BraidClosure.mkR3 0 ((α₀ + ε) / D₀₀) 0,
         BraidClosure.mkR3 0 0 ((α₀ + ε) / D₀₁),
         BraidClosure.mkR3 (bp₁ / D₁₁) 0 ((α₁ + ε) / D₁₁)),
        0 < det3Vec (τ.2.1 - τ.1) (τ.2.2.1 - τ.1) (τ.2.2.2 - τ.1) := by
    intro α₀ α₁ bp₀ bp₁ ε hα₀ hα₁ hbp₀ hbp₁ hε D₀₀ D₀₁ D₁₁ τ hτ
    have hD₀₀ : 0 < D₀₀ := by dsimp [D₀₀]; linarith
    have hD₀₁ : 0 < D₀₁ := by dsimp [D₀₁]; linarith
    have hD₁₁ : 0 < D₁₁ := by dsimp [D₁₁]; linarith
    rcases List.mem_cons.mp hτ with rfl | hτ
    · rw [hDet3MkR3]
      refine lt_of_lt_of_eq (b := (ε * α₀ * (bp₁ + ε)) / (D₀₀ * D₀₁ * D₁₁)) (by positivity) ?_
      dsimp only [D₀₀, D₀₁, D₁₁]; field_simp; ring
    · rcases List.mem_cons.mp hτ with rfl | hτ
      · rw [hDet3MkR3]
        refine lt_of_lt_of_eq (b := (ε * α₀ * bp₁) / (D₀₀ * D₀₁ * D₁₁)) (by positivity) ?_
        dsimp only [D₀₀, D₀₁, D₁₁]; field_simp; ring
      · rcases List.mem_singleton.mp hτ with rfl
        rw [hDet3MkR3]
        refine lt_of_lt_of_eq (b := (ε * (α₀ + ε) * bp₁) / (D₀₀ * D₀₁ * D₁₁)) (by positivity) ?_
        dsimp only [D₀₀, D₀₁, D₁₁]; field_simp; ring

  have hTwoTwoSlab2Neg : ∀ (α₀ α₁ bp₀ bp₁ ε : ℝ),
      0 < α₀ → 0 < α₁ → 0 < bp₀ → 0 < bp₁ → 0 < ε →
      let D₀₀ := α₀ + bp₀ + ε
      let D₁₀ := α₁ + bp₀ + ε
      let D₁₁ := α₁ + bp₁ + ε
      ∀ τ ∈ rawPrism3
        (BraidClosure.mkR3 0 (α₀ / D₀₀) 0,
         BraidClosure.mkR3 ((bp₀ + ε) / D₁₀) (α₁ / D₁₀) 0,
         BraidClosure.mkR3 ((bp₁ + ε) / D₁₁) 0 (α₁ / D₁₁))
        (BraidClosure.mkR3 0 ((α₀ + ε) / D₀₀) 0,
         BraidClosure.mkR3 (bp₀ / D₁₀) ((α₁ + ε) / D₁₀) 0,
         BraidClosure.mkR3 (bp₁ / D₁₁) 0 ((α₁ + ε) / D₁₁)),
        det3Vec (τ.2.1 - τ.1) (τ.2.2.1 - τ.1) (τ.2.2.2 - τ.1) < 0 := by
    intro α₀ α₁ bp₀ bp₁ ε hα₀ hα₁ hbp₀ hbp₁ hε D₀₀ D₁₀ D₁₁ τ hτ
    have hD₀₀ : 0 < D₀₀ := by dsimp [D₀₀]; linarith
    have hD₁₀ : 0 < D₁₀ := by dsimp [D₁₀]; linarith
    have hD₁₁ : 0 < D₁₁ := by dsimp [D₁₁]; linarith
    rcases List.mem_cons.mp hτ with rfl | hτ
    · rw [hDet3MkR3]
      refine lt_of_eq_of_lt (b := -((ε * (bp₀ + ε) * α₁) / (D₀₀ * D₁₀ * D₁₁))) ?_
        (neg_neg_of_pos (by positivity))
      dsimp only [D₀₀, D₁₀, D₁₁]; field_simp; ring
    · rcases List.mem_cons.mp hτ with rfl | hτ
      · rw [hDet3MkR3]
        refine lt_of_eq_of_lt (b := -((ε * (bp₀ + ε) * (α₁ + ε)) / (D₀₀ * D₁₀ * D₁₁))) ?_
          (neg_neg_of_pos (by positivity))
        dsimp only [D₀₀, D₁₀, D₁₁]; field_simp; ring
      · rcases List.mem_singleton.mp hτ with rfl
        rw [hDet3MkR3]
        refine lt_of_eq_of_lt (b := -((ε * bp₀ * (α₁ + ε)) / (D₀₀ * D₁₀ * D₁₁))) ?_
          (neg_neg_of_pos (by positivity))
        dsimp only [D₀₀, D₁₀, D₁₁]; field_simp; ring

  
  
  
  have hOrientFixFinset : ∀ {a : ℕ} (τ : Fin a × Fin a × Fin a × Fin a) (b : Bool),
      zhTetFinset (kstOrientFix τ b) = zhTetFinset τ := by
    intro a τ b
    cases b
    · ext x; simp [kstOrientFix, zhTetFinset]; tauto
    · rfl

  have hSimpConv : ∀ {a b : ℕ} (π : (Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ))
      (s' : Finset (Fin a)) (s : Finset (Fin b)),
      (∀ v' ∈ s', π (Pi.single v' 1) ∈ zhSimplexCarrier b s) →
      π '' zhSimplexCarrier a s' ⊆ zhSimplexCarrier b s := by
    rintro a b π s' s hVerts _ ⟨z, hz, rfl⟩
    have hz_eq : z = ∑ i ∈ s', z i • (Pi.single i (1 : ℝ) : Fin a → ℝ) := by
      ext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hk : k ∈ s'
      · rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hik; simp [Pi.single_eq_of_ne hik.symm]
        · intro hns; exact absurd hk hns
      · rw [hz.2.2 k hk, Finset.sum_eq_zero]
        intro i hi
        have hki : k ≠ i := fun heq => hk (heq ▸ hi)
        simp [Pi.single_eq_of_ne hki]
    have hz_sum : ∑ i ∈ s', z i = 1 := by
      rw [← hz.2.1]
      exact Finset.sum_subset (Finset.subset_univ s') (fun i _ hi => hz.2.2 i hi)
    have hπz : π z = ∑ i ∈ s', z i • π (Pi.single i 1) := by
      conv_lhs => rw [hz_eq]
      rw [map_sum]
      exact Finset.sum_congr rfl (fun i _ => map_smul π (z i) _)
    refine ⟨?_, ?_, ?_⟩
    · intro j
      rw [hπz]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_nonneg (fun i hi => mul_nonneg (hz.1 i) ((hVerts i hi).1 j))
    · rw [hπz]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      calc ∑ j : Fin b, ∑ i ∈ s', z i * (π (Pi.single i 1)) j
          = ∑ i ∈ s', ∑ j : Fin b, z i * (π (Pi.single i 1)) j := Finset.sum_comm
        _ = ∑ i ∈ s', z i * (∑ j : Fin b, (π (Pi.single i 1)) j) :=
            Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)
        _ = ∑ i ∈ s', z i * 1 :=
            Finset.sum_congr rfl (fun i hi => by rw [(hVerts i hi).2.1])
        _ = 1 := by simp [hz_sum]
    · intro j hj
      rw [hπz]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_eq_zero (fun i hi => by rw [(hVerts i hi).2.2 j hj, mul_zero])

  have hCard3Le : ∀ {b : ℕ} (x y z : Fin b), ({x, y, z} : Finset (Fin b)).card ≤ 3 := by
    intro b x y z
    have h1 := Finset.card_insert_le x ({y, z} : Finset (Fin b))
    have h2 := Finset.card_insert_le y ({z} : Finset (Fin b))
    have h3 : ({z} : Finset (Fin b)).card = 1 := Finset.card_singleton z
    omega

  have hCard4Distinct : ∀ {b : ℕ} (P : Fin b × Fin b × Fin b × Fin b),
      (zhTetFinset P).card = 4 →
      P.1 ≠ P.2.1 ∧ P.1 ≠ P.2.2.1 ∧ P.1 ≠ P.2.2.2 ∧
      P.2.1 ≠ P.2.2.1 ∧ P.2.1 ≠ P.2.2.2 ∧ P.2.2.1 ≠ P.2.2.2 := by
    intro b P hcard
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq
    · have hsub : zhTetFinset P = {P.2.1, P.2.2.1, P.2.2.2} := by
        ext x; simp [zhTetFinset, heq]
      rw [hsub] at hcard; have hle := hCard3Le P.2.1 P.2.2.1 P.2.2.2; omega
    · have hsub : zhTetFinset P = {P.2.1, P.2.2.1, P.2.2.2} := by
        ext x; simp [zhTetFinset, heq]
      rw [hsub] at hcard; have hle := hCard3Le P.2.1 P.2.2.1 P.2.2.2; omega
    · have hsub : zhTetFinset P = {P.2.1, P.2.2.1, P.2.2.2} := by
        ext x; simp [zhTetFinset, heq]
      rw [hsub] at hcard; have hle := hCard3Le P.2.1 P.2.2.1 P.2.2.2; omega
    · have hsub : zhTetFinset P = {P.1, P.2.2.1, P.2.2.2} := by
        ext x; simp [zhTetFinset, heq]
      rw [hsub] at hcard; have hle := hCard3Le P.1 P.2.2.1 P.2.2.2; omega
    · have hsub : zhTetFinset P = {P.1, P.2.2.1, P.2.2.2} := by
        ext x; simp [zhTetFinset, heq]
      rw [hsub] at hcard; have hle := hCard3Le P.1 P.2.2.1 P.2.2.2; omega
    · have hsub : zhTetFinset P = {P.1, P.2.1, P.2.2.2} := by
        ext x; simp [zhTetFinset, heq]
      rw [hsub] at hcard; have hle := hCard3Le P.1 P.2.1 P.2.2.2; omega

  have hDistinctCard4 : ∀ {b : ℕ} (p₀ p₁ p₂ p₃ : Fin b),
      p₀ ≠ p₁ → p₀ ≠ p₂ → p₀ ≠ p₃ → p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ →
      ({p₀, p₁, p₂, p₃} : Finset (Fin b)).card = 4 := by
    intro b p₀ p₁ p₂ p₃ h01 h02 h03 h12 h13 h23
    have hm0 : p₀ ∉ ({p₁, p₂, p₃} : Finset (Fin b)) := by simp [h01, h02, h03]
    have hm1 : p₁ ∉ ({p₂, p₃} : Finset (Fin b)) := by simp [h12, h13]
    have hm2 : p₂ ∉ ({p₃} : Finset (Fin b)) := by simp [h23]
    rw [Finset.card_insert_of_notMem hm0, Finset.card_insert_of_notMem hm1,
        Finset.card_insert_of_notMem hm2, Finset.card_singleton]

  have hSimpSum4 : ∀ {b : ℕ} (P : Fin b × Fin b × Fin b × Fin b) (z : Fin b → ℝ),
      (zhTetFinset P).card = 4 →
      z ∈ zhSimplexCarrier b (zhTetFinset P) →
      z P.1 + z P.2.1 + z P.2.2.1 + z P.2.2.2 = 1 := by
    intro b P z hcard hz
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hCard4Distinct P hcard
    have hsum_sub : ∑ i ∈ zhTetFinset P, z i = 1 := by
      rw [← hz.2.1]
      exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hz.2.2 i hi)
    have hm0 : P.1 ∉ ({P.2.1, P.2.2.1, P.2.2.2} : Finset (Fin b)) := by simp [h01, h02, h03]
    have hm1 : P.2.1 ∉ ({P.2.2.1, P.2.2.2} : Finset (Fin b)) := by simp [h12, h13]
    have hm2 : P.2.2.1 ∉ ({P.2.2.2} : Finset (Fin b)) := by simp [h23]
    dsimp [zhTetFinset] at hsum_sub
    rw [Finset.sum_insert hm0, Finset.sum_insert hm1, Finset.sum_insert hm2,
        Finset.sum_singleton] at hsum_sub
    linarith

  
  have hRefinesFromQ : ∀ {a b : ℕ} (π : (Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ))
      (t Q : Fin b × Fin b × Fin b × Fin b)
      (τ : Fin a × Fin a × Fin a × Fin a) (orientPar : Bool),
      (zhTetFinset t).card = 4 →
      zhTetFinset t = zhTetFinset Q →
      (π (Pi.single τ.1 1) ∈ zhSimplexCarrier b (zhTetFinset t) ∧
       π (Pi.single τ.2.1 1) ∈ zhSimplexCarrier b (zhTetFinset t) ∧
       π (Pi.single τ.2.2.1 1) ∈ zhSimplexCarrier b (zhTetFinset t) ∧
       π (Pi.single τ.2.2.2 1) ∈ zhSimplexCarrier b (zhTetFinset t)) →
      (let posPar := decide (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2 =
                             kstInvCount4 Q.1.val Q.2.1.val Q.2.2.1.val Q.2.2.2.val % 2)
       let p_Q : (Fin b → ℝ) → R3 := fun w => BraidClosure.mkR3 (w Q.2.1) (w Q.2.2.1) (w Q.2.2.2)
       let q₀ := p_Q (π (Pi.single τ.1 1))
       let q₁ := p_Q (π (Pi.single τ.2.1 1))
       let q₂ := p_Q (π (Pi.single τ.2.2.1 1))
       let q₃ := p_Q (π (Pi.single τ.2.2.2 1))
       if orientPar = posPar then 0 < det3Vec (q₁ - q₀) (q₂ - q₀) (q₃ - q₀)
       else det3Vec (q₁ - q₀) (q₂ - q₀) (q₃ - q₀) < 0) →
      pecsTetRefinesPos π (kstOrientFix τ orientPar) t := by
    intro a b π t Q τ orientPar hCardT hSetEq ⟨hz₀_in, hz₁_in, hz₂_in, hz₃_in⟩ hSign
    have hVerts : ∀ v' ∈ zhTetFinset τ, π (Pi.single v' 1) ∈ zhSimplexCarrier b (zhTetFinset t) := by
      intro v' hv'
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv'
      rcases hv' with rfl | rfl | rfl | rfl <;> assumption
    have hSub : π '' zhSimplexCarrier a (zhTetFinset (kstOrientFix τ orientPar)) ⊆
        zhSimplexCarrier b (zhTetFinset t) := by
      rw [hOrientFixFinset]
      exact hSimpConv π (zhTetFinset τ) (zhTetFinset t) hVerts
    refine ⟨hSub, ?_⟩
    let z₀ : Fin b → ℝ := π (Pi.single τ.1 1)
    let z₁ : Fin b → ℝ := π (Pi.single τ.2.1 1)
    let z₂ : Fin b → ℝ := π (Pi.single τ.2.2.1 1)
    let z₃ : Fin b → ℝ := π (Pi.single τ.2.2.2 1)
    have hz₀ : z₀ ∈ zhSimplexCarrier b (zhTetFinset t) := hz₀_in
    have hz₁ : z₁ ∈ zhSimplexCarrier b (zhTetFinset t) := hz₁_in
    have hz₂ : z₂ ∈ zhSimplexCarrier b (zhTetFinset t) := hz₂_in
    have hz₃ : z₃ ∈ zhSimplexCarrier b (zhTetFinset t) := hz₃_in
    let projOf (P : Fin b × Fin b × Fin b × Fin b) (w : Fin b → ℝ) : R3 :=
      BraidClosure.mkR3 (w P.2.1) (w P.2.2.1) (w P.2.2.2)
    let jacOf (P : Fin b × Fin b × Fin b × Fin b) : ℝ :=
      det3Vec (projOf P z₁ - projOf P z₀) (projOf P z₂ - projOf P z₀) (projOf P z₃ - projOf P z₀)
    let invOf (P : Fin b × Fin b × Fin b × Fin b) : ℕ :=
      kstInvCount4 P.1.val P.2.1.val P.2.2.1.val P.2.2.2.val
    let phiOf (P : Fin b × Fin b × Fin b × Fin b) : ℝ :=
      (if invOf P % 2 = 0 then (1 : ℝ) else -1) * jacOf P
    let cmp01 (P : Fin b × Fin b × Fin b × Fin b) : Fin b × Fin b × Fin b × Fin b :=
      if P.2.1 < P.1 then (P.2.1, P.1, P.2.2.1, P.2.2.2) else P
    let cmp12 (P : Fin b × Fin b × Fin b × Fin b) : Fin b × Fin b × Fin b × Fin b :=
      if P.2.2.1 < P.2.1 then (P.1, P.2.2.1, P.2.1, P.2.2.2) else P
    let cmp23 (P : Fin b × Fin b × Fin b × Fin b) : Fin b × Fin b × Fin b × Fin b :=
      if P.2.2.2 < P.2.2.1 then (P.1, P.2.1, P.2.2.2, P.2.2.1) else P

    have hCmp01 : ∀ P, zhTetFinset P = zhTetFinset t →
        zhTetFinset (cmp01 P) = zhTetFinset t ∧ phiOf (cmp01 P) = phiOf P := by
      intro P hPset
      dsimp only [cmp01]
      split_ifs with hlt
      · have hCardP : (zhTetFinset P).card = 4 := by rw [hPset]; exact hCardT
        have hSet' : zhTetFinset (P.2.1, P.1, P.2.2.1, P.2.2.2) = zhTetFinset t := by
          rw [← hPset]; ext x; simp [zhTetFinset]; tauto
        refine ⟨hSet', ?_⟩
        have hne_val : P.1.val ≠ P.2.1.val := ne_of_gt hlt
        have hinv : invOf (P.2.1, P.1, P.2.2.1, P.2.2.2) % 2 = 1 - invOf P % 2 := by
          dsimp only [invOf, kstInvCount4]; split_ifs <;> omega
        have hs0 := hSimpSum4 P z₀ hCardP (hPset.symm ▸ hz₀)
        have hs1 := hSimpSum4 P z₁ hCardP (hPset.symm ▸ hz₁)
        have hs2 := hSimpSum4 P z₂ hCardP (hPset.symm ▸ hz₂)
        have hs3 := hSimpSum4 P z₃ hCardP (hPset.symm ▸ hz₃)
        have hjac : jacOf (P.2.1, P.1, P.2.2.1, P.2.2.2) = - jacOf P := by
          dsimp only [jacOf, projOf]
          rw [hDet3MkR3, hDet3MkR3]
          have e0 : z₀ P.1 = 1 - z₀ P.2.1 - z₀ P.2.2.1 - z₀ P.2.2.2 := by linarith
          have e1 : z₁ P.1 = 1 - z₁ P.2.1 - z₁ P.2.2.1 - z₁ P.2.2.2 := by linarith
          have e2 : z₂ P.1 = 1 - z₂ P.2.1 - z₂ P.2.2.1 - z₂ P.2.2.2 := by linarith
          have e3 : z₃ P.1 = 1 - z₃ P.2.1 - z₃ P.2.2.1 - z₃ P.2.2.2 := by linarith
          rw [e0, e1, e2, e3]; ring
        dsimp only [phiOf]
        rw [hinv, hjac]
        by_cases hpar : invOf P % 2 = 0
        · rw [hpar]; norm_num
        · have hpar1 : invOf P % 2 = 1 := by omega
          rw [hpar1]; norm_num
      · exact ⟨hPset, rfl⟩

    have hCmp12 : ∀ P, zhTetFinset P = zhTetFinset t →
        zhTetFinset (cmp12 P) = zhTetFinset t ∧ phiOf (cmp12 P) = phiOf P := by
      intro P hPset
      dsimp only [cmp12]
      split_ifs with hlt
      · have hSet' : zhTetFinset (P.1, P.2.2.1, P.2.1, P.2.2.2) = zhTetFinset t := by
          rw [← hPset]; ext x; simp [zhTetFinset]; tauto
        refine ⟨hSet', ?_⟩
        have hne_val : P.2.1.val ≠ P.2.2.1.val := ne_of_gt hlt
        have hinv : invOf (P.1, P.2.2.1, P.2.1, P.2.2.2) % 2 = 1 - invOf P % 2 := by
          dsimp only [invOf, kstInvCount4]; split_ifs <;> omega
        have hjac : jacOf (P.1, P.2.2.1, P.2.1, P.2.2.2) = - jacOf P := by
          dsimp only [jacOf, projOf]
          rw [hDet3MkR3, hDet3MkR3]; ring
        dsimp only [phiOf]
        rw [hinv, hjac]
        by_cases hpar : invOf P % 2 = 0
        · rw [hpar]; norm_num
        · have hpar1 : invOf P % 2 = 1 := by omega
          rw [hpar1]; norm_num
      · exact ⟨hPset, rfl⟩

    have hCmp23 : ∀ P, zhTetFinset P = zhTetFinset t →
        zhTetFinset (cmp23 P) = zhTetFinset t ∧ phiOf (cmp23 P) = phiOf P := by
      intro P hPset
      dsimp only [cmp23]
      split_ifs with hlt
      · have hSet' : zhTetFinset (P.1, P.2.1, P.2.2.2, P.2.2.1) = zhTetFinset t := by
          rw [← hPset]; ext x; simp [zhTetFinset]; tauto
        refine ⟨hSet', ?_⟩
        have hne_val : P.2.2.1.val ≠ P.2.2.2.val := ne_of_gt hlt
        have hinv : invOf (P.1, P.2.1, P.2.2.2, P.2.2.1) % 2 = 1 - invOf P % 2 := by
          dsimp only [invOf, kstInvCount4]; split_ifs <;> omega
        have hjac : jacOf (P.1, P.2.1, P.2.2.2, P.2.2.1) = - jacOf P := by
          dsimp only [jacOf, projOf]
          rw [hDet3MkR3, hDet3MkR3]; ring
        dsimp only [phiOf]
        rw [hinv, hjac]
        by_cases hpar : invOf P % 2 = 0
        · rw [hpar]; norm_num
        · have hpar1 : invOf P % 2 = 1 := by omega
          rw [hpar1]; norm_num
      · exact ⟨hPset, rfl⟩

    let sort4 (P : Fin b × Fin b × Fin b × Fin b) : Fin b × Fin b × Fin b × Fin b :=
      cmp01 (cmp12 (cmp01 (cmp23 (cmp12 (cmp01 P)))))

    have hSort4Prop : ∀ P, zhTetFinset P = zhTetFinset t →
        zhTetFinset (sort4 P) = zhTetFinset t ∧
        phiOf (sort4 P) = phiOf P ∧
        (sort4 P).1 < (sort4 P).2.1 ∧
        (sort4 P).2.1 < (sort4 P).2.2.1 ∧
        (sort4 P).2.2.1 < (sort4 P).2.2.2 := by
      intro P hP0
      obtain ⟨hS1, hPhi1⟩ := hCmp01 P hP0
      obtain ⟨hS2, hPhi2⟩ := hCmp12 _ hS1
      obtain ⟨hS3, hPhi3⟩ := hCmp23 _ hS2
      obtain ⟨hS4, hPhi4⟩ := hCmp01 _ hS3
      obtain ⟨hS5, hPhi5⟩ := hCmp12 _ hS4
      obtain ⟨hS6, hPhi6⟩ := hCmp01 _ hS5
      let P₁ := cmp23 (cmp12 (cmp01 P))
      have hPass1 : P₁.1 ≤ P₁.2.2.2 ∧ P₁.2.1 ≤ P₁.2.2.2 ∧ P₁.2.2.1 ≤ P₁.2.2.2 := by
        dsimp only [P₁, cmp01, cmp12, cmp23]
        split_ifs <;> simp only [Fin.le_def, Fin.lt_def] at * <;> omega
      let P₂ := cmp12 (cmp01 P₁)
      have hPass2 : P₂.1 ≤ P₂.2.2.1 ∧ P₂.2.1 ≤ P₂.2.2.1 ∧ P₂.2.2.1 ≤ P₂.2.2.2 := by
        dsimp only [P₂, cmp01, cmp12]
        split_ifs <;> simp only [Fin.le_def, Fin.lt_def] at * <;> omega
      let S := cmp01 P₂
      have hPass3 : S.1 ≤ S.2.1 ∧ S.2.1 ≤ S.2.2.1 ∧ S.2.2.1 ≤ S.2.2.2 := by
        dsimp only [S, cmp01]
        split_ifs <;> simp only [Fin.le_def, Fin.lt_def] at * <;> omega
      have hCardS : (zhTetFinset (sort4 P)).card = 4 := by rw [hS6]; exact hCardT
      obtain ⟨hne01, _, _, hne12, _, hne23⟩ := hCard4Distinct (sort4 P) hCardS
      refine ⟨hS6, hPhi6.trans (hPhi5.trans (hPhi4.trans (hPhi3.trans (hPhi2.trans hPhi1)))),
        lt_of_le_of_ne hPass3.1 hne01,
        lt_of_le_of_ne hPass3.2.1 hne12,
        lt_of_le_of_ne hPass3.2.2 hne23⟩

    obtain ⟨hSt_set, hSt_phi, ht01, ht12, ht23⟩ := hSort4Prop t rfl
    obtain ⟨hSQ_set, hSQ_phi, hQ01, hQ12, hQ23⟩ := hSort4Prop Q hSetEq.symm
    have hSetSortedEq : zhTetFinset (sort4 t) = zhTetFinset (sort4 Q) := hSt_set.trans hSQ_set.symm
    have hMem_iff : ∀ x,
        (x = (sort4 t).1 ∨ x = (sort4 t).2.1 ∨ x = (sort4 t).2.2.1 ∨ x = (sort4 t).2.2.2) ↔
        (x = (sort4 Q).1 ∨ x = (sort4 Q).2.1 ∨ x = (sort4 Q).2.2.1 ∨ x = (sort4 Q).2.2.2) := by
      intro x
      have h := Finset.ext_iff.mp hSetSortedEq x
      simpa only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] using h
    have hSortEq : sort4 t = sort4 Q := by
      have hm_t1 := (hMem_iff (sort4 t).1).mp (Or.inl rfl)
      have hm_Q1 := (hMem_iff (sort4 Q).1).mpr (Or.inl rfl)
      have heq1 : (sort4 t).1 = (sort4 Q).1 := by
        apply Fin.ext
        rcases hm_t1 with h | h | h | h <;> rcases hm_Q1 with g | g | g | g <;>
          simp only [Fin.ext_iff, Fin.lt_def] at h g ht01 ht12 ht23 hQ01 hQ12 hQ23 ⊢ <;> omega
      have hm_t2 := (hMem_iff (sort4 t).2.1).mp (Or.inr (Or.inl rfl))
      have hm_Q2 := (hMem_iff (sort4 Q).2.1).mpr (Or.inr (Or.inl rfl))
      have heq2 : (sort4 t).2.1 = (sort4 Q).2.1 := by
        apply Fin.ext
        rcases hm_t2 with h | h | h | h <;> rcases hm_Q2 with g | g | g | g <;>
          simp only [Fin.ext_iff, Fin.lt_def] at heq1 h g ht01 ht12 ht23 hQ01 hQ12 hQ23 ⊢ <;> omega
      have hm_t3 := (hMem_iff (sort4 t).2.2.1).mp (Or.inr (Or.inr (Or.inl rfl)))
      have hm_Q3 := (hMem_iff (sort4 Q).2.2.1).mpr (Or.inr (Or.inr (Or.inl rfl)))
      have heq3 : (sort4 t).2.2.1 = (sort4 Q).2.2.1 := by
        apply Fin.ext
        rcases hm_t3 with h | h | h | h <;> rcases hm_Q3 with g | g | g | g <;>
          simp only [Fin.ext_iff, Fin.lt_def] at heq1 heq2 h g ht01 ht12 ht23 hQ01 hQ12 hQ23 ⊢ <;> omega
      have hm_t4 := (hMem_iff (sort4 t).2.2.2).mp (Or.inr (Or.inr (Or.inr rfl)))
      have hm_Q4 := (hMem_iff (sort4 Q).2.2.2).mpr (Or.inr (Or.inr (Or.inr rfl)))
      have heq4 : (sort4 t).2.2.2 = (sort4 Q).2.2.2 := by
        apply Fin.ext
        rcases hm_t4 with h | h | h | h <;> rcases hm_Q4 with g | g | g | g <;>
          simp only [Fin.ext_iff, Fin.lt_def] at heq1 heq2 heq3 h g ht01 ht12 ht23 hQ01 hQ12 hQ23 ⊢ <;> omega
      exact Prod.ext heq1 (Prod.ext heq2 (Prod.ext heq3 heq4))

    have hPhiEq : phiOf t = phiOf Q := by
      rw [← hSt_phi, hSortEq, hSQ_phi]
    let posPar := decide (invOf t % 2 = invOf Q % 2)
    have hJacRel : jacOf t = (if posPar then (1 : ℝ) else -1) * jacOf Q := by
      dsimp only [phiOf] at hPhiEq
      by_cases ht0 : invOf t % 2 = 0 <;> by_cases hQ0 : invOf Q % 2 = 0
      · have hpp : posPar = true := by dsimp only [posPar]; simp [ht0, hQ0]
        rw [ht0, hQ0] at hPhiEq; norm_num at hPhiEq
        rw [hpp]; simp; linarith
      · have hQ1 : invOf Q % 2 = 1 := by omega
        have hpp : posPar = false := by dsimp only [posPar]; simp [ht0, hQ1]
        rw [ht0, hQ1] at hPhiEq; norm_num at hPhiEq
        rw [hpp]; simp; linarith
      · have ht1 : invOf t % 2 = 1 := by omega
        have hpp : posPar = false := by dsimp only [posPar]; simp [ht1, hQ0]
        rw [ht1, hQ0] at hPhiEq; norm_num at hPhiEq
        rw [hpp]; simp; linarith
      · have ht1 : invOf t % 2 = 1 := by omega
        have hQ1 : invOf Q % 2 = 1 := by omega
        have hpp : posPar = true := by dsimp only [posPar]; simp [ht1, hQ1]
        rw [ht1, hQ1] at hPhiEq; norm_num at hPhiEq
        rw [hpp]; simp; linarith

    change (if orientPar = posPar then 0 < jacOf Q else jacOf Q < 0) at hSign
    cases orientPar
    · dsimp only [kstOrientFix]
      change 0 < det3Vec (projOf t z₁ - projOf t z₀)
        (projOf t z₃ - projOf t z₀) (projOf t z₂ - projOf t z₀)
      rw [hDet3Swap23]
      change 0 < - jacOf t
      rw [hJacRel]
      cases hpp : posPar
      · rw [hpp] at hSign; simp at hSign ⊢; linarith
      · rw [hpp] at hSign; simp at hSign ⊢; linarith
    · dsimp only [kstOrientFix]
      change 0 < jacOf t
      rw [hJacRel]
      cases hpp : posPar
      · rw [hpp] at hSign; simp at hSign ⊢; linarith
      · rw [hpp] at hSign; simp at hSign ⊢; linarith

  have hRefinesPos : ∀ {a b : ℕ} (π : (Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ))
      (t Q : Fin b × Fin b × Fin b × Fin b)
      (τ : Fin a × Fin a × Fin a × Fin a),
      (zhTetFinset t).card = 4 →
      zhTetFinset t = zhTetFinset Q →
      (π (Pi.single τ.1 1) ∈ zhSimplexCarrier b (zhTetFinset t) ∧
       π (Pi.single τ.2.1 1) ∈ zhSimplexCarrier b (zhTetFinset t) ∧
       π (Pi.single τ.2.2.1 1) ∈ zhSimplexCarrier b (zhTetFinset t) ∧
       π (Pi.single τ.2.2.2 1) ∈ zhSimplexCarrier b (zhTetFinset t)) →
      (let p_Q : (Fin b → ℝ) → R3 := fun w => BraidClosure.mkR3 (w Q.2.1) (w Q.2.2.1) (w Q.2.2.2)
       let q₀ := p_Q (π (Pi.single τ.1 1))
       let q₁ := p_Q (π (Pi.single τ.2.1 1))
       let q₂ := p_Q (π (Pi.single τ.2.2.1 1))
       let q₃ := p_Q (π (Pi.single τ.2.2.2 1))
       0 < det3Vec (q₁ - q₀) (q₂ - q₀) (q₃ - q₀)) →
      pecsTetRefinesPos π
        (kstOrientFix τ (decide (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2 =
                                 kstInvCount4 Q.1.val Q.2.1.val Q.2.2.1.val Q.2.2.2.val % 2))) t := by
    intro a b π t Q τ hCardT hSetEq hV4 hDetPos
    refine hRefinesFromQ π t Q τ _ hCardT hSetEq hV4 ?_
    dsimp only
    rw [if_pos rfl]
    exact hDetPos

  have hRefinesNeg : ∀ {a b : ℕ} (π : (Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ))
      (t Q : Fin b × Fin b × Fin b × Fin b)
      (τ : Fin a × Fin a × Fin a × Fin a),
      (zhTetFinset t).card = 4 →
      zhTetFinset t = zhTetFinset Q →
      (π (Pi.single τ.1 1) ∈ zhSimplexCarrier b (zhTetFinset t) ∧
       π (Pi.single τ.2.1 1) ∈ zhSimplexCarrier b (zhTetFinset t) ∧
       π (Pi.single τ.2.2.1 1) ∈ zhSimplexCarrier b (zhTetFinset t) ∧
       π (Pi.single τ.2.2.2 1) ∈ zhSimplexCarrier b (zhTetFinset t)) →
      (let p_Q : (Fin b → ℝ) → R3 := fun w => BraidClosure.mkR3 (w Q.2.1) (w Q.2.2.1) (w Q.2.2.2)
       let q₀ := p_Q (π (Pi.single τ.1 1))
       let q₁ := p_Q (π (Pi.single τ.2.1 1))
       let q₂ := p_Q (π (Pi.single τ.2.2.1 1))
       let q₃ := p_Q (π (Pi.single τ.2.2.2 1))
       det3Vec (q₁ - q₀) (q₂ - q₀) (q₃ - q₀) < 0) →
      pecsTetRefinesPos π
        (kstOrientFix τ (!decide (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2 =
                                  kstInvCount4 Q.1.val Q.2.1.val Q.2.2.1.val Q.2.2.2.val % 2))) t := by
    intro a b π t Q τ hCardT hSetEq hV4 hDetNeg
    refine hRefinesFromQ π t Q τ _ hCardT hSetEq hV4 ?_
    dsimp only
    have hne : (!decide (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2 =
                         kstInvCount4 Q.1.val Q.2.1.val Q.2.2.1.val Q.2.2.2.val % 2)) ≠
               (decide (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2 =
                        kstInvCount4 Q.1.val Q.2.1.val Q.2.2.1.val Q.2.2.2.val % 2)) := by
      cases decide (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2 =
                    kstInvCount4 Q.1.val Q.2.1.val Q.2.2.1.val Q.2.2.2.val % 2) <;> decide
    rw [if_neg hne]
    exact hDetNeg

  
  have hSingleInSimp : ∀ {n₀ : ℕ} {s : Finset (Fin n₀)} {v : Fin n₀},
      v ∈ s → (Pi.single v (1 : ℝ) : Fin n₀ → ℝ) ∈ zhSimplexCarrier n₀ s := by
    intro n₀ s v hv
    refine ⟨?_, ?_, ?_⟩
    · intro i
      by_cases h : i = v
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    · rw [Finset.sum_eq_single v]
      · simp
      · intro i _ hiv; simp [Pi.single_eq_of_ne hiv]
      · intro hns; exact absurd (Finset.mem_univ v) hns
    · intro i hi
      have hne : i ≠ v := fun heq => hi (heq ▸ hv)
      simp [Pi.single_eq_of_ne hne]

  have hDisjointRef : ∀ {a b : ℕ} (π : (Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ))
      (t₁ t₂ : Fin b × Fin b × Fin b × Fin b)
      (t₁' t₂' : Fin a × Fin a × Fin a × Fin a),
      (zhTetFinset t₁).card = 4 →
      (zhTetFinset t₂).card = 4 →
      zhTetFinset t₁ ≠ zhTetFinset t₂ →
      pecsTetRefinesPos π t₁' t₁ →
      pecsTetRefinesPos π t₂' t₂ →
      zhTetFinset t₁' ≠ zhTetFinset t₂' := by
    intro a b π t₁ t₂ t₁' t₂' hCard1 hCard2 hNe12 hRef1 hRef2 hEq'
    have hNotSub : ¬ (zhTetFinset t₁ ⊆ zhTetFinset t₂) := by
      intro hsub
      exact hNe12 (Finset.eq_of_subset_of_card_le hsub (by omega))
    obtain ⟨y, hy1, hy2⟩ := Finset.not_subset.mp hNotSub
    have hInBoth : ∀ v' ∈ zhTetFinset t₁',
        π (Pi.single v' 1) ∈ zhSimplexCarrier b (zhTetFinset t₁) ∧
        π (Pi.single v' 1) ∈ zhSimplexCarrier b (zhTetFinset t₂) := by
      intro v' hv'
      have h1 : π (Pi.single v' 1) ∈ zhSimplexCarrier b (zhTetFinset t₁) :=
        hRef1.1 ⟨Pi.single v' 1, hSingleInSimp hv', rfl⟩
      have h2 : π (Pi.single v' 1) ∈ zhSimplexCarrier b (zhTetFinset t₂) :=
        hRef2.1 ⟨Pi.single v' 1, hSingleInSimp (hEq' ▸ hv'), rfl⟩
      exact ⟨h1, h2⟩
    let z₀ := π (Pi.single t₁'.1 1)
    let z₁ := π (Pi.single t₁'.2.1 1)
    let z₂ := π (Pi.single t₁'.2.2.1 1)
    let z₃ := π (Pi.single t₁'.2.2.2 1)
    obtain ⟨hz₀_1, hz₀_2⟩ := hInBoth t₁'.1 (by simp [zhTetFinset])
    obtain ⟨hz₁_1, hz₁_2⟩ := hInBoth t₁'.2.1 (by simp [zhTetFinset])
    obtain ⟨hz₂_1, hz₂_2⟩ := hInBoth t₁'.2.2.1 (by simp [zhTetFinset])
    obtain ⟨hz₃_1, hz₃_2⟩ := hInBoth t₁'.2.2.2 (by simp [zhTetFinset])
    have hy_z0 : z₀ y = 0 := hz₀_2.2.2 y hy2
    have hy_z1 : z₁ y = 0 := hz₁_2.2.2 y hy2
    have hy_z2 : z₂ y = 0 := hz₂_2.2.2 y hy2
    have hy_z3 : z₃ y = 0 := hz₃_2.2.2 y hy2
    have hs0 := hSimpSum4 t₁ z₀ hCard1 hz₀_1
    have hs1 := hSimpSum4 t₁ z₁ hCard1 hz₁_1
    have hs2 := hSimpSum4 t₁ z₂ hCard1 hz₂_1
    have hs3 := hSimpSum4 t₁ z₃ hCard1 hz₃_1
    have hPos : 0 < det3Vec
        (BraidClosure.mkR3 (z₁ t₁.2.1) (z₁ t₁.2.2.1) (z₁ t₁.2.2.2) -
         BraidClosure.mkR3 (z₀ t₁.2.1) (z₀ t₁.2.2.1) (z₀ t₁.2.2.2))
        (BraidClosure.mkR3 (z₂ t₁.2.1) (z₂ t₁.2.2.1) (z₂ t₁.2.2.2) -
         BraidClosure.mkR3 (z₀ t₁.2.1) (z₀ t₁.2.2.1) (z₀ t₁.2.2.2))
        (BraidClosure.mkR3 (z₃ t₁.2.1) (z₃ t₁.2.2.1) (z₃ t₁.2.2.2) -
         BraidClosure.mkR3 (z₀ t₁.2.1) (z₀ t₁.2.2.1) (z₀ t₁.2.2.2)) := hRef1.2
    rw [hDet3MkR3] at hPos
    simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hy1
    rcases hy1 with rfl | rfl | rfl | rfl
    · have e0 : z₀ t₁.2.1 = 1 - z₀ t₁.2.2.1 - z₀ t₁.2.2.2 := by linarith
      have e1 : z₁ t₁.2.1 = 1 - z₁ t₁.2.2.1 - z₁ t₁.2.2.2 := by linarith
      have e2 : z₂ t₁.2.1 = 1 - z₂ t₁.2.2.1 - z₂ t₁.2.2.2 := by linarith
      have e3 : z₃ t₁.2.1 = 1 - z₃ t₁.2.2.1 - z₃ t₁.2.2.2 := by linarith
      rw [e0, e1, e2, e3] at hPos
      exact absurd hPos (not_lt_of_ge (le_of_eq (by ring)))
    · rw [hy_z0, hy_z1, hy_z2, hy_z3] at hPos
      exact absurd hPos (not_lt_of_ge (le_of_eq (by ring)))
    · rw [hy_z0, hy_z1, hy_z2, hy_z3] at hPos
      exact absurd hPos (not_lt_of_ge (le_of_eq (by ring)))
    · rw [hy_z0, hy_z1, hy_z2, hy_z3] at hPos
      exact absurd hPos (not_lt_of_ge (le_of_eq (by ring)))

  have hFindSome : ∀ {α : Type} [DecidableEq α] (l : List α) (x : α) (r : Fin l.length),
      kstFindFin l x = some r → l[r.val]'r.isLt = x := by
    intro α _ l x r h
    dsimp [kstFindFin] at h
    have hs := List.find?_some h
    exact beq_iff_eq.mp hs

  
  
  
  intro M u c_star ε_star hε hNodup hCard4 _hAvoid
  dsimp only [pecsBandMan]
  let N_n := pecsBandNumVerts M u c_star ε_star
  let E := pecsBandCrossEdges M u c_star ε_star
  let C := pecsBandCutFin M u c_star ε_star
  let O := pecsBandOrigFin M u c_star ε_star

  have hProjSingleRaw : ∀ z : Fin N_n,
      (pecsBandProj M u c_star ε_star) (Pi.single z (1 : ℝ)) =
        pecsBandVertImg M u c_star ε_star z := by
    intro z
    change (Fintype.linearCombination ℝ (pecsBandVertImg M u c_star ε_star))
      (Pi.single z (1 : ℝ)) = pecsBandVertImg M u c_star ε_star z
    rw [Fintype.linearCombination_apply_single, one_smul]

  obtain ⟨π_sl, hπ_def⟩ :
      ∃ L : (Fin N_n → ℝ) →ₗ[ℝ] (Fin M.n → ℝ), pecsBandProj M u c_star ε_star = L := ⟨_, rfl⟩
  rw [hπ_def]
  have hProjSingle : ∀ z : Fin N_n,
      π_sl (Pi.single z (1 : ℝ)) = pecsBandVertImg M u c_star ε_star z := by
    intro z; rw [← hπ_def]; exact hProjSingleRaw z
  clear hπ_def hProjSingleRaw

  obtain ⟨cL, hcL_def⟩ :
      ∃ f : Fin 5 → ℝ, (fun m : Fin 5 => c_star + ((m.val : ℝ) - 2) * ε_star) = f := ⟨_, rfl⟩
  have hcL_apply : ∀ m : Fin 5, c_star + ((m.val : ℝ) - 2) * ε_star = cL m :=
    fun m => congr_fun hcL_def m

  have hπOrig : ∀ v : Fin M.n,
      π_sl (Pi.single (O v) (1 : ℝ)) = (Pi.single v (1 : ℝ) : Fin M.n → ℝ) := by
    intro v
    rw [hProjSingle]
    dsimp [pecsBandVertImg]
    have hnot : ¬ ((O v).val < 5 * (pecsBandCrossEdges M u c_star ε_star).length) := by
      dsimp [O, pecsBandOrigFin]; omega
    rw [dif_neg hnot]
    congr 1
    ext
    dsimp [O, pecsBandOrigFin]
    omega

  have hπCut : ∀ (r : Fin E.length) (m : Fin 5) (a b : Fin M.n),
      E[r.val]'r.isLt = (a, b) →
      π_sl (Pi.single (C r m) (1 : ℝ)) =
        ((u b - cL m) / (u b - u a)) • (Pi.single a (1 : ℝ) : Fin M.n → ℝ) +
        ((cL m - u a) / (u b - u a)) • (Pi.single b (1 : ℝ) : Fin M.n → ℝ) := by
    intro r m a b hr_eq
    rw [hProjSingle]
    dsimp [pecsBandVertImg]
    have hlt : (C r m).val < 5 * (pecsBandCrossEdges M u c_star ε_star).length := by
      have hr := r.isLt
      have hm := m.isLt
      dsimp [C, pecsBandCutFin, E] at hr ⊢
      omega
    rw [dif_pos hlt]
    have hdiv : (C r m).val / 5 = r.val := by
      have hm := m.isLt; dsimp [C, pecsBandCutFin]; omega
    have hmod : (C r m).val % 5 = m.val := by
      have hm := m.isLt; dsimp [C, pecsBandCutFin]; omega
    have hget : (pecsBandCrossEdges M u c_star ε_star)[(C r m).val / 5]'(by omega) = (a, b) := by
      simp only [hdiv]
      exact hr_eq
    simp only [hget, hmod, hcL_apply]

  clear hProjSingle

  have hcL0 : cL 0 = c_star - 2 * ε_star := by
    rw [← hcL_apply 0]; norm_num; ring

  have hcL4 : cL 4 = c_star + 2 * ε_star := by
    rw [← hcL_apply 4]; norm_num

  have hcLBounds : ∀ m : Fin 5,
      c_star - 2 * ε_star ≤ cL m ∧ cL m ≤ c_star + 2 * ε_star := by
    intro m
    rw [← hcL_apply m]
    have hm_le : (m.val : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ m.isLt
    have hm_ge : (0 : ℝ) ≤ (m.val : ℝ) := Nat.cast_nonneg m.val
    exact ⟨by nlinarith, by nlinarith⟩

  have hcLStep : ∀ m : Fin 4,
      cL ⟨m.val + 1, by omega⟩ = cL ⟨m.val, by omega⟩ + ε_star := by
    intro m
    rw [← hcL_apply ⟨m.val + 1, by omega⟩, ← hcL_apply ⟨m.val, by omega⟩]
    push_cast
    ring

  clear hcL_def hcL_apply

  have hCrossBounds : ∀ (r : Fin E.length) (a b : Fin M.n),
      E[r.val]'r.isLt = (a, b) →
      u a < c_star - 2 * ε_star ∧ c_star + 2 * ε_star < u b ∧ a ≠ b := by
    intro r a b hr_eq
    have hmem : (a, b) ∈ pecsBandCrossEdges M u c_star ε_star := by
      rw [← hr_eq]
      exact List.getElem_mem r.isLt
    dsimp [pecsBandCrossEdges] at hmem
    have hprop := @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hmem).2
    refine ⟨hprop.1, hprop.2.1, ?_⟩
    intro heq
    rw [heq] at hprop
    linarith [hprop.1, hprop.2.1]

  have hOrigSimp : ∀ {s : Finset (Fin M.n)} {v : Fin M.n},
      v ∈ s → π_sl (Pi.single (O v) 1) ∈ zhSimplexCarrier M.n s := by
    intro s v hv
    rw [hπOrig]
    exact hSingleInSimp hv

  have hCutSimp : ∀ {s : Finset (Fin M.n)} (r : Fin E.length) (m : Fin 5) (a b : Fin M.n),
      E[r.val]'r.isLt = (a, b) → a ∈ s → b ∈ s →
      π_sl (Pi.single (C r m) 1) ∈ zhSimplexCarrier M.n s := by
    intro s r m a b hr_eq ha hb
    rw [hπCut r m a b hr_eq]
    obtain ⟨hua, hub, _⟩ := hCrossBounds r a b hr_eq
    obtain ⟨hclo, hchi⟩ := hcLBounds m
    have hD : 0 < u b - u a := by linarith
    have hw1 : 0 ≤ (u b - cL m) / (u b - u a) := div_nonneg (by linarith) (le_of_lt hD)
    have hw2 : 0 ≤ (cL m - u a) / (u b - u a) := div_nonneg (by linarith) (le_of_lt hD)
    have hw_sum : (u b - cL m) / (u b - u a) + (cL m - u a) / (u b - u a) = 1 := by
      rw [← add_div, sub_add_sub_cancel, div_self (ne_of_gt hD)]
    have hsa := hSingleInSimp ha
    have hsb := hSingleInSimp hb
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg hw1 (hsa.1 i)) (mul_nonneg hw2 (hsb.1 i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hsa.2.1, hsb.2.1, mul_one, hw_sum]
    · intro i hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsa.2.2 i hi, hsb.2.2 i hi,
        mul_zero, add_zero]

  have hPrismSimp : ∀ {s : Finset (Fin M.n)} {B T : Fin N_n × Fin N_n × Fin N_n}
      {τ : Fin N_n × Fin N_n × Fin N_n × Fin N_n},
      τ ∈ rawPrism3 B T →
      π_sl (Pi.single B.1 1) ∈ zhSimplexCarrier M.n s →
      π_sl (Pi.single B.2.1 1) ∈ zhSimplexCarrier M.n s →
      π_sl (Pi.single B.2.2 1) ∈ zhSimplexCarrier M.n s →
      π_sl (Pi.single T.1 1) ∈ zhSimplexCarrier M.n s →
      π_sl (Pi.single T.2.1 1) ∈ zhSimplexCarrier M.n s →
      π_sl (Pi.single T.2.2 1) ∈ zhSimplexCarrier M.n s →
      π_sl (Pi.single τ.1 1) ∈ zhSimplexCarrier M.n s ∧
      π_sl (Pi.single τ.2.1 1) ∈ zhSimplexCarrier M.n s ∧
      π_sl (Pi.single τ.2.2.1 1) ∈ zhSimplexCarrier M.n s ∧
      π_sl (Pi.single τ.2.2.2 1) ∈ zhSimplexCarrier M.n s :=
    fun {s B T τ} hτ hB1 hB2 hB3 hT1 hT2 hT3 =>
      hRawPrismVerts (fun z => π_sl (Pi.single z 1) ∈ zhSimplexCarrier M.n s) B T
        hB1 hB2 hB3 hT1 hT2 hT3 τ hτ

  
  
  
  have hRefEmit : ∀ t ∈ M.tets, ∀ t' ∈ pecsBandEmitTets M u c_star ε_star t,
      pecsTetRefinesPos π_sl t' t := by
    intro t ht t' ht'
    have hCardT : (zhTetFinset t).card = 4 := hCard4 t ht
    dsimp only [pecsBandEmitTets] at ht'
    generalize hA_eq : (List.finRange M.n).filter
      (fun v => @decide (v ∈ zhTetFinset t ∧ u v < c_star - 2 * ε_star)
        (Classical.propDecidable _)) = A_list at ht'
    generalize hBp_eq : (List.finRange M.n).filter
      (fun v => @decide (v ∈ zhTetFinset t ∧ c_star + 2 * ε_star < u v)
        (Classical.propDecidable _)) = Bp_list at ht'
    have hANodup : A_list.Nodup := hA_eq ▸ (List.nodup_finRange M.n).filter _
    have hBpNodup : Bp_list.Nodup := hBp_eq ▸ (List.nodup_finRange M.n).filter _
    have hAMem : ∀ v ∈ A_list, v ∈ zhTetFinset t ∧ u v < c_star - 2 * ε_star := by
      intro v hv
      rw [← hA_eq] at hv
      exact @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hv).2
    have hBpMem : ∀ v ∈ Bp_list, v ∈ zhTetFinset t ∧ c_star + 2 * ε_star < u v := by
      intro v hv
      rw [← hBp_eq] at hv
      exact @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hv).2
    clear hA_eq hBp_eq

    
    have hUnsplitCase : pecsTetRefinesPos π_sl (O t.1, O t.2.1, O t.2.2.1, O t.2.2.2) t := by
      have hpar_eq : kstOrientFix (O t.1, O t.2.1, O t.2.2.1, O t.2.2.2)
          (decide (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2 =
                   kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2)) =
          (O t.1, O t.2.1, O t.2.2.1, O t.2.2.2) := by
        simp [kstOrientFix]
      rw [← hpar_eq]
      refine hRefinesPos π_sl t t (O t.1, O t.2.1, O t.2.2.1, O t.2.2.2) hCardT rfl
        ⟨hOrigSimp (by simp [zhTetFinset]), hOrigSimp (by simp [zhTetFinset]),
         hOrigSimp (by simp [zhTetFinset]), hOrigSimp (by simp [zhTetFinset])⟩ ?_
      obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hCard4Distinct t hCardT
      dsimp only
      rw [hπOrig, hπOrig, hπOrig, hπOrig]
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne h01.symm, Pi.single_eq_of_ne h02.symm,
        Pi.single_eq_of_ne h03.symm, Pi.single_eq_of_ne h12, Pi.single_eq_of_ne h12.symm,
        Pi.single_eq_of_ne h13, Pi.single_eq_of_ne h13.symm, Pi.single_eq_of_ne h23,
        Pi.single_eq_of_ne h23.symm]
      rw [hDet3MkR3]
      norm_num

    rcases A_list with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | ⟨a₄, A_rest⟩⟩⟩⟩⟩
    · 
      rcases Bp_list with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, _ | ⟨b₄, Bp_rest⟩⟩⟩⟩⟩
      · cases ht'
      · cases ht'
      · cases ht'
      · cases ht'
      · rcases List.mem_singleton.mp ht' with rfl
        exact hUnsplitCase
      · cases ht'
    · 
      rcases Bp_list with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, Bp_rest⟩⟩⟩⟩
      · cases ht'
      · cases ht'
      · cases ht'
      · 
        dsimp only at ht'
        cases hr₀ : kstFindFin (pecsBandCrossEdges M u c_star ε_star) (a₀, b₀) with
        | none => rw [hr₀] at ht'; dsimp only at ht'; cases ht'
        | some r₀ =>
        cases hr₁ : kstFindFin (pecsBandCrossEdges M u c_star ε_star) (a₀, b₁) with
        | none => rw [hr₀, hr₁] at ht'; dsimp only at ht'; cases ht'
        | some r₁ =>
        cases hr₂ : kstFindFin (pecsBandCrossEdges M u c_star ε_star) (a₀, b₂) with
        | none => rw [hr₀, hr₁, hr₂] at ht'; dsimp only at ht'; cases ht'
        | some r₂ =>
        rw [hr₀, hr₁, hr₂] at ht'
        dsimp only at ht'
        have hE₀ : E[r₀.val]'r₀.isLt = (a₀, b₀) := hFindSome E _ r₀ hr₀
        have hE₁ : E[r₁.val]'r₁.isLt = (a₀, b₁) := hFindSome E _ r₁ hr₁
        have hE₂ : E[r₂.val]'r₂.isLt = (a₀, b₂) := hFindSome E _ r₂ hr₂
        obtain ⟨ha₀_mem, ha₀_lt⟩ := hAMem a₀ (by simp)
        obtain ⟨hb₀_mem, hb₀_gt⟩ := hBpMem b₀ (by simp)
        obtain ⟨hb₁_mem, hb₁_gt⟩ := hBpMem b₁ (by simp)
        obtain ⟨hb₂_mem, hb₂_gt⟩ := hBpMem b₂ (by simp)
        obtain ⟨hb01, hb02, hb12⟩ := hNodup3Ne hBpNodup
        obtain ⟨_, _, hab₀⟩ := hCrossBounds r₀ a₀ b₀ hE₀
        obtain ⟨_, _, hab₁⟩ := hCrossBounds r₁ a₀ b₁ hE₁
        obtain ⟨_, _, hab₂⟩ := hCrossBounds r₂ a₀ b₂ hE₂
        let Q := (a₀, b₀, b₁, b₂)
        have hSetQ : zhTetFinset t = zhTetFinset Q := by
          symm
          refine Finset.eq_of_subset_of_card_le ?_
            (by rw [hCardT]; exact le_of_eq (hDistinctCard4 a₀ b₀ b₁ b₂ hab₀ hab₁ hab₂ hb01 hb02 hb12).symm)
          intro x hx
          simp only [zhTetFinset, Q, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
        let p_Q : (Fin M.n → ℝ) → R3 := fun w => BraidClosure.mkR3 (w b₀) (w b₁) (w b₂)
        let fQ : Fin N_n → R3 := fun z => p_Q (π_sl (Pi.single z 1))
        have hfOa₀ : fQ (O a₀) = BraidClosure.mkR3 0 0 0 := by
          dsimp only [fQ, p_Q]; rw [hπOrig]
          simp only [Pi.single_eq_of_ne hab₀.symm, Pi.single_eq_of_ne hab₁.symm, Pi.single_eq_of_ne hab₂.symm]
        have hfOb₀ : fQ (O b₀) = BraidClosure.mkR3 1 0 0 := by
          dsimp only [fQ, p_Q]; rw [hπOrig]
          simp only [Pi.single_eq_same, Pi.single_eq_of_ne hb01.symm, Pi.single_eq_of_ne hb02.symm]
        have hfOb₁ : fQ (O b₁) = BraidClosure.mkR3 0 1 0 := by
          dsimp only [fQ, p_Q]; rw [hπOrig]
          simp only [Pi.single_eq_same, Pi.single_eq_of_ne hb01, Pi.single_eq_of_ne hb12.symm]
        have hfOb₂ : fQ (O b₂) = BraidClosure.mkR3 0 0 1 := by
          dsimp only [fQ, p_Q]; rw [hπOrig]
          simp only [Pi.single_eq_same, Pi.single_eq_of_ne hb02, Pi.single_eq_of_ne hb12]
        have hfCr₀ : ∀ m : Fin 5,
            fQ (C r₀ m) = BraidClosure.mkR3 ((cL m - u a₀) / (u b₀ - u a₀)) 0 0 := by
          intro m; dsimp only [fQ, p_Q]; rw [hπCut r₀ m a₀ b₀ hE₀]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add,
            Pi.single_eq_same, Pi.single_eq_of_ne hab₀.symm, Pi.single_eq_of_ne hab₁.symm,
            Pi.single_eq_of_ne hab₂.symm, Pi.single_eq_of_ne hb01.symm, Pi.single_eq_of_ne hb02.symm]
        have hfCr₁ : ∀ m : Fin 5,
            fQ (C r₁ m) = BraidClosure.mkR3 0 ((cL m - u a₀) / (u b₁ - u a₀)) 0 := by
          intro m; dsimp only [fQ, p_Q]; rw [hπCut r₁ m a₀ b₁ hE₁]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add,
            Pi.single_eq_same, Pi.single_eq_of_ne hab₀.symm, Pi.single_eq_of_ne hab₁.symm,
            Pi.single_eq_of_ne hab₂.symm, Pi.single_eq_of_ne hb01, Pi.single_eq_of_ne hb12.symm]
        have hfCr₂ : ∀ m : Fin 5,
            fQ (C r₂ m) = BraidClosure.mkR3 0 0 ((cL m - u a₀) / (u b₂ - u a₀)) := by
          intro m; dsimp only [fQ, p_Q]; rw [hπCut r₂ m a₀ b₂ hE₂]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add,
            Pi.single_eq_same, Pi.single_eq_of_ne hab₀.symm, Pi.single_eq_of_ne hab₁.symm,
            Pi.single_eq_of_ne hab₂.symm, Pi.single_eq_of_ne hb02, Pi.single_eq_of_ne hb12]
        have hD₀ : 0 < u b₀ - u a₀ :=
          sub_pos.mpr (lt_trans (lt_of_lt_of_le ha₀_lt (hcLBounds 0).1) (lt_of_le_of_lt (hcLBounds 0).2 hb₀_gt))
        have hD₁ : 0 < u b₁ - u a₀ :=
          sub_pos.mpr (lt_trans (lt_of_lt_of_le ha₀_lt (hcLBounds 0).1) (lt_of_le_of_lt (hcLBounds 0).2 hb₁_gt))
        have hD₂ : 0 < u b₂ - u a₀ :=
          sub_pos.mpr (lt_trans (lt_of_lt_of_le ha₀_lt (hcLBounds 0).1) (lt_of_le_of_lt (hcLBounds 0).2 hb₂_gt))
        have hα_pos : ∀ m : Fin 5, 0 < cL m - u a₀ :=
          fun m => sub_pos.mpr (lt_of_lt_of_le ha₀_lt (hcLBounds m).1)
        rcases List.mem_append.mp ht' with ht'_left | ht'_top
        · rcases List.mem_append.mp ht'_left with ht'_bot | ht'_slabs
          · rcases List.mem_singleton.mp ht'_bot with rfl
            refine hRefinesPos π_sl t Q (O a₀, C r₀ 0, C r₁ 0, C r₂ 0) hCardT hSetQ
              ⟨hOrigSimp ha₀_mem, hCutSimp r₀ 0 a₀ b₀ hE₀ ha₀_mem hb₀_mem,
               hCutSimp r₁ 0 a₀ b₁ hE₁ ha₀_mem hb₁_mem, hCutSimp r₂ 0 a₀ b₂ hE₂ ha₀_mem hb₂_mem⟩ ?_
            change 0 < det3Vec (fQ (C r₀ 0) - fQ (O a₀)) (fQ (C r₁ 0) - fQ (O a₀)) (fQ (C r₂ 0) - fQ (O a₀))
            rw [hfOa₀, hfCr₀ 0, hfCr₁ 0, hfCr₂ 0, hDet3MkR3]
            have hα0 := hα_pos 0
            refine lt_of_lt_of_eq (b := ((cL 0 - u a₀) / (u b₀ - u a₀)) *
                ((cL 0 - u a₀) / (u b₁ - u a₀)) *
                ((cL 0 - u a₀) / (u b₂ - u a₀))) (by positivity) ?_
            ring
          · obtain ⟨m, _, hm_mem⟩ := List.mem_flatMap.mp ht'_slabs
            let m0 : Fin 5 := ⟨m.val, by omega⟩
            let m1 : Fin 5 := ⟨m.val + 1, by omega⟩
            rw [hKstPrismEqMap] at hm_mem
            obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hm_mem
            refine hRefinesPos π_sl t Q τ hCardT hSetQ
              (hPrismSimp hτ
                (hCutSimp r₀ m0 a₀ b₀ hE₀ ha₀_mem hb₀_mem)
                (hCutSimp r₁ m0 a₀ b₁ hE₁ ha₀_mem hb₁_mem)
                (hCutSimp r₂ m0 a₀ b₂ hE₂ ha₀_mem hb₂_mem)
                (hCutSimp r₀ m1 a₀ b₀ hE₀ ha₀_mem hb₀_mem)
                (hCutSimp r₁ m1 a₀ b₁ hE₁ ha₀_mem hb₁_mem)
                (hCutSimp r₂ m1 a₀ b₂ hE₂ ha₀_mem hb₂_mem)) ?_
            have hMap := hMapRawPrism3 fQ (C r₀ m0, C r₁ m0, C r₂ m0) (C r₀ m1, C r₁ m1, C r₂ m1) τ hτ
            rw [hfCr₀ m0, hfCr₁ m0, hfCr₂ m0, hfCr₀ m1, hfCr₁ m1, hfCr₂ m1] at hMap
            have hStepNum : cL m0 - u a₀ < cL m1 - u a₀ := by
              have hs : cL m1 = cL m0 + ε_star := hcLStep m
              linarith
            exact hDiagPrismPos _ _ _ _ _ _
              (div_pos (hα_pos m0) hD₀) (div_pos (hα_pos m0) hD₁) (div_pos (hα_pos m0) hD₂)
              (div_pos (hα_pos m1) hD₀) (div_pos (hα_pos m1) hD₁) (div_pos (hα_pos m1) hD₂)
              (hDivLt hStepNum hD₀) (hDivLt hStepNum hD₁) (hDivLt hStepNum hD₂)
              (fQ τ.1, fQ τ.2.1, fQ τ.2.2.1, fQ τ.2.2.2) hMap
        · rw [hKstPrismEqMap] at ht'_top
          obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp ht'_top
          refine hRefinesPos π_sl t Q τ hCardT hSetQ
            (hPrismSimp hτ
              (hCutSimp r₀ 4 a₀ b₀ hE₀ ha₀_mem hb₀_mem)
              (hCutSimp r₁ 4 a₀ b₁ hE₁ ha₀_mem hb₁_mem)
              (hCutSimp r₂ 4 a₀ b₂ hE₂ ha₀_mem hb₂_mem)
              (hOrigSimp hb₀_mem) (hOrigSimp hb₁_mem) (hOrigSimp hb₂_mem)) ?_
          have hMap := hMapRawPrism3 fQ (C r₀ 4, C r₁ 4, C r₂ 4) (O b₀, O b₁, O b₂) τ hτ
          rw [hfCr₀ 4, hfCr₁ 4, hfCr₂ 4, hfOb₀, hfOb₁, hfOb₂] at hMap
          have hlt0 : cL 4 - u a₀ < u b₀ - u a₀ := sub_lt_sub_right (hcL4.symm ▸ hb₀_gt) (u a₀)
          have hlt1 : cL 4 - u a₀ < u b₁ - u a₀ := sub_lt_sub_right (hcL4.symm ▸ hb₁_gt) (u a₀)
          have hlt2 : cL 4 - u a₀ < u b₂ - u a₀ := sub_lt_sub_right (hcL4.symm ▸ hb₂_gt) (u a₀)
          exact hDiagPrismPos _ _ _ _ _ _
            (div_pos (hα_pos 4) hD₀) (div_pos (hα_pos 4) hD₁) (div_pos (hα_pos 4) hD₂)
            zero_lt_one zero_lt_one zero_lt_one
            (hDivLtOne hlt0 hD₀) (hDivLtOne hlt1 hD₁) (hDivLtOne hlt2 hD₂)
            (fQ τ.1, fQ τ.2.1, fQ τ.2.2.1, fQ τ.2.2.2) hMap
      · cases ht'
    · 
      rcases Bp_list with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, Bp_rest⟩⟩⟩
      · cases ht'
      · cases ht'
      · 
        dsimp only at ht'
        cases hr₀₀ : kstFindFin (pecsBandCrossEdges M u c_star ε_star) (a₀, b₀) with
        | none => rw [hr₀₀] at ht'; dsimp only at ht'; cases ht'
        | some r₀₀ =>
        cases hr₀₁ : kstFindFin (pecsBandCrossEdges M u c_star ε_star) (a₀, b₁) with
        | none => rw [hr₀₀, hr₀₁] at ht'; dsimp only at ht'; cases ht'
        | some r₀₁ =>
        cases hr₁₀ : kstFindFin (pecsBandCrossEdges M u c_star ε_star) (a₁, b₀) with
        | none => rw [hr₀₀, hr₀₁, hr₁₀] at ht'; dsimp only at ht'; cases ht'
        | some r₁₀ =>
        cases hr₁₁ : kstFindFin (pecsBandCrossEdges M u c_star ε_star) (a₁, b₁) with
        | none => rw [hr₀₀, hr₀₁, hr₁₀, hr₁₁] at ht'; dsimp only at ht'; cases ht'
        | some r₁₁ =>
        rw [hr₀₀, hr₀₁, hr₁₀, hr₁₁] at ht'
        dsimp only at ht'
        have hE₀₀ : E[r₀₀.val]'r₀₀.isLt = (a₀, b₀) := hFindSome E _ r₀₀ hr₀₀
        have hE₀₁ : E[r₀₁.val]'r₀₁.isLt = (a₀, b₁) := hFindSome E _ r₀₁ hr₀₁
        have hE₁₀ : E[r₁₀.val]'r₁₀.isLt = (a₁, b₀) := hFindSome E _ r₁₀ hr₁₀
        have hE₁₁ : E[r₁₁.val]'r₁₁.isLt = (a₁, b₁) := hFindSome E _ r₁₁ hr₁₁
        obtain ⟨ha₀_mem, ha₀_lt⟩ := hAMem a₀ (by simp)
        obtain ⟨ha₁_mem, ha₁_lt⟩ := hAMem a₁ (by simp)
        obtain ⟨hb₀_mem, hb₀_gt⟩ := hBpMem b₀ (by simp)
        obtain ⟨hb₁_mem, hb₁_gt⟩ := hBpMem b₁ (by simp)
        simp only [List.nodup_cons, List.mem_singleton] at hANodup hBpNodup
        have ha01 : a₀ ≠ a₁ := hANodup.1
        have hb01 : b₀ ≠ b₁ := hBpNodup.1
        obtain ⟨_, _, hab₀₀⟩ := hCrossBounds r₀₀ a₀ b₀ hE₀₀
        obtain ⟨_, _, hab₀₁⟩ := hCrossBounds r₀₁ a₀ b₁ hE₀₁
        obtain ⟨_, _, hab₁₀⟩ := hCrossBounds r₁₀ a₁ b₀ hE₁₀
        obtain ⟨_, _, hab₁₁⟩ := hCrossBounds r₁₁ a₁ b₁ hE₁₁
        let Q := (a₀, a₁, b₀, b₁)
        have hSetQ : zhTetFinset t = zhTetFinset Q := by
          symm
          refine Finset.eq_of_subset_of_card_le ?_
            (by rw [hCardT]; exact le_of_eq (hDistinctCard4 a₀ a₁ b₀ b₁ ha01 hab₀₀ hab₀₁ hab₁₀ hab₁₁ hb01).symm)
          intro x hx
          simp only [zhTetFinset, Q, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
        let p_Q : (Fin M.n → ℝ) → R3 := fun w => BraidClosure.mkR3 (w a₁) (w b₀) (w b₁)
        let fQ : Fin N_n → R3 := fun z => p_Q (π_sl (Pi.single z 1))
        have hfOa₀ : fQ (O a₀) = BraidClosure.mkR3 0 0 0 := by
          dsimp only [fQ, p_Q]; rw [hπOrig]
          simp only [Pi.single_eq_of_ne ha01.symm, Pi.single_eq_of_ne hab₀₀.symm, Pi.single_eq_of_ne hab₀₁.symm]
        have hfOa₁ : fQ (O a₁) = BraidClosure.mkR3 1 0 0 := by
          dsimp only [fQ, p_Q]; rw [hπOrig]
          simp only [Pi.single_eq_same, Pi.single_eq_of_ne hab₁₀.symm, Pi.single_eq_of_ne hab₁₁.symm]
        have hfOb₀ : fQ (O b₀) = BraidClosure.mkR3 0 1 0 := by
          dsimp only [fQ, p_Q]; rw [hπOrig]
          simp only [Pi.single_eq_same, Pi.single_eq_of_ne hab₁₀, Pi.single_eq_of_ne hb01.symm]
        have hfOb₁ : fQ (O b₁) = BraidClosure.mkR3 0 0 1 := by
          dsimp only [fQ, p_Q]; rw [hπOrig]
          simp only [Pi.single_eq_same, Pi.single_eq_of_ne hab₁₁, Pi.single_eq_of_ne hb01]
        have hfC00 : ∀ m : Fin 5,
            fQ (C r₀₀ m) = BraidClosure.mkR3 0 ((cL m - u a₀) / (u b₀ - u a₀)) 0 := by
          intro m; dsimp only [fQ, p_Q]; rw [hπCut r₀₀ m a₀ b₀ hE₀₀]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add,
            Pi.single_eq_same, Pi.single_eq_of_ne ha01.symm, Pi.single_eq_of_ne hab₀₀.symm,
            Pi.single_eq_of_ne hab₀₁.symm, Pi.single_eq_of_ne hab₁₀, Pi.single_eq_of_ne hb01.symm]
        have hfC01 : ∀ m : Fin 5,
            fQ (C r₀₁ m) = BraidClosure.mkR3 0 0 ((cL m - u a₀) / (u b₁ - u a₀)) := by
          intro m; dsimp only [fQ, p_Q]; rw [hπCut r₀₁ m a₀ b₁ hE₀₁]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add,
            Pi.single_eq_same, Pi.single_eq_of_ne ha01.symm, Pi.single_eq_of_ne hab₀₀.symm,
            Pi.single_eq_of_ne hab₀₁.symm, Pi.single_eq_of_ne hab₁₁, Pi.single_eq_of_ne hb01]
        have hfC10 : ∀ m : Fin 5,
            fQ (C r₁₀ m) = BraidClosure.mkR3 ((u b₀ - cL m) / (u b₀ - u a₁))
              ((cL m - u a₁) / (u b₀ - u a₁)) 0 := by
          intro m; dsimp only [fQ, p_Q]; rw [hπCut r₁₀ m a₁ b₀ hE₁₀]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add,
            Pi.single_eq_same, Pi.single_eq_of_ne hab₁₀, Pi.single_eq_of_ne hab₁₀.symm,
            Pi.single_eq_of_ne hab₁₁.symm, Pi.single_eq_of_ne hb01.symm]
        have hfC11 : ∀ m : Fin 5,
            fQ (C r₁₁ m) = BraidClosure.mkR3 ((u b₁ - cL m) / (u b₁ - u a₁))
              0 ((cL m - u a₁) / (u b₁ - u a₁)) := by
          intro m; dsimp only [fQ, p_Q]; rw [hπCut r₁₁ m a₁ b₁ hE₁₁]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add,
            Pi.single_eq_same, Pi.single_eq_of_ne hab₁₁, Pi.single_eq_of_ne hab₁₀.symm,
            Pi.single_eq_of_ne hab₁₁.symm, Pi.single_eq_of_ne hb01]
        have hα₀_pos : ∀ m : Fin 5, 0 < cL m - u a₀ :=
          fun m => sub_pos.mpr (lt_of_lt_of_le ha₀_lt (hcLBounds m).1)
        have hα₁_pos : ∀ m : Fin 5, 0 < cL m - u a₁ :=
          fun m => sub_pos.mpr (lt_of_lt_of_le ha₁_lt (hcLBounds m).1)
        have hβ₀_pos : ∀ m : Fin 5, 0 < u b₀ - cL m :=
          fun m => sub_pos.mpr (lt_of_le_of_lt (hcLBounds m).2 hb₀_gt)
        have hβ₁_pos : ∀ m : Fin 5, 0 < u b₁ - cL m :=
          fun m => sub_pos.mpr (lt_of_le_of_lt (hcLBounds m).2 hb₁_gt)
        rcases List.mem_append.mp ht' with ht'_left | ht'_top
        · rcases List.mem_append.mp ht'_left with ht'_bot | ht'_slabs
          · rw [hKstPrismEqMap] at ht'_bot
            obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp ht'_bot
            refine hRefinesPos π_sl t Q τ hCardT hSetQ
              (hPrismSimp hτ
                (hCutSimp r₀₀ 0 a₀ b₀ hE₀₀ ha₀_mem hb₀_mem)
                (hCutSimp r₀₁ 0 a₀ b₁ hE₀₁ ha₀_mem hb₁_mem)
                (hOrigSimp ha₀_mem)
                (hCutSimp r₁₀ 0 a₁ b₀ hE₁₀ ha₁_mem hb₀_mem)
                (hCutSimp r₁₁ 0 a₁ b₁ hE₁₁ ha₁_mem hb₁_mem)
                (hOrigSimp ha₁_mem)) ?_
            have hMap := hMapRawPrism3 fQ (C r₀₀ 0, C r₀₁ 0, O a₀) (C r₁₀ 0, C r₁₁ 0, O a₁) τ hτ
            rw [hfC00 0, hfC01 0, hfOa₀, hfC10 0, hfC11 0, hfOa₁] at hMap
            have hd00 : u b₀ - u a₀ = (cL 0 - u a₀) + (u b₀ - cL 0) := by ring
            have hd01 : u b₁ - u a₀ = (cL 0 - u a₀) + (u b₁ - cL 0) := by ring
            have hd10 : u b₀ - u a₁ = (cL 0 - u a₁) + (u b₀ - cL 0) := by ring
            have hd11 : u b₁ - u a₁ = (cL 0 - u a₁) + (u b₁ - cL 0) := by ring
            rw [hd00, hd01, hd10, hd11] at hMap
            exact hTwoTwoBotPos (cL 0 - u a₀) (cL 0 - u a₁) (u b₀ - cL 0) (u b₁ - cL 0)
              (hα₀_pos 0) (hα₁_pos 0) (hβ₀_pos 0) (hβ₁_pos 0)
              (fQ τ.1, fQ τ.2.1, fQ τ.2.2.1, fQ τ.2.2.2) hMap
          · obtain ⟨m, _, hm_mem⟩ := List.mem_flatMap.mp ht'_slabs
            let m0 : Fin 5 := ⟨m.val, by omega⟩
            let m1 : Fin 5 := ⟨m.val + 1, by omega⟩
            have hcStep : cL m1 = cL m0 + ε_star := hcLStep m
            have ha0_1 : cL m1 - u a₀ = (cL m0 - u a₀) + ε_star := by rw [hcStep]; ring
            have ha1_1 : cL m1 - u a₁ = (cL m0 - u a₁) + ε_star := by rw [hcStep]; ring
            have hb0_0 : u b₀ - cL m0 = (u b₀ - cL m1) + ε_star := by rw [hcStep]; ring
            have hb1_0 : u b₁ - cL m0 = (u b₁ - cL m1) + ε_star := by rw [hcStep]; ring
            have hd00 : u b₀ - u a₀ = (cL m0 - u a₀) + (u b₀ - cL m1) + ε_star := by rw [hcStep]; ring
            have hd01 : u b₁ - u a₀ = (cL m0 - u a₀) + (u b₁ - cL m1) + ε_star := by rw [hcStep]; ring
            have hd10 : u b₀ - u a₁ = (cL m0 - u a₁) + (u b₀ - cL m1) + ε_star := by rw [hcStep]; ring
            have hd11 : u b₁ - u a₁ = (cL m0 - u a₁) + (u b₁ - cL m1) + ε_star := by rw [hcStep]; ring
            rcases List.mem_append.mp hm_mem with hT1 | hT2
            · rw [hKstPrismEqMap] at hT1
              obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hT1
              refine hRefinesPos π_sl t Q τ hCardT hSetQ
                (hPrismSimp hτ
                  (hCutSimp r₀₀ m0 a₀ b₀ hE₀₀ ha₀_mem hb₀_mem)
                  (hCutSimp r₀₁ m0 a₀ b₁ hE₀₁ ha₀_mem hb₁_mem)
                  (hCutSimp r₁₁ m0 a₁ b₁ hE₁₁ ha₁_mem hb₁_mem)
                  (hCutSimp r₀₀ m1 a₀ b₀ hE₀₀ ha₀_mem hb₀_mem)
                  (hCutSimp r₀₁ m1 a₀ b₁ hE₀₁ ha₀_mem hb₁_mem)
                  (hCutSimp r₁₁ m1 a₁ b₁ hE₁₁ ha₁_mem hb₁_mem)) ?_
              have hMap := hMapRawPrism3 fQ (C r₀₀ m0, C r₀₁ m0, C r₁₁ m0) (C r₀₀ m1, C r₀₁ m1, C r₁₁ m1) τ hτ
              rw [hfC00 m0, hfC01 m0, hfC11 m0, hfC00 m1, hfC01 m1, hfC11 m1] at hMap
              rw [ha0_1, ha1_1, hb1_0, hd00, hd01, hd11] at hMap
              exact hTwoTwoSlab1Pos (cL m0 - u a₀) (cL m0 - u a₁)
                (u b₀ - cL m1) (u b₁ - cL m1) ε_star
                (hα₀_pos m0) (hα₁_pos m0) (hβ₀_pos m1) (hβ₁_pos m1) hε
                (fQ τ.1, fQ τ.2.1, fQ τ.2.2.1, fQ τ.2.2.2) hMap
            · rw [hKstPrismEqMap] at hT2
              obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hT2
              refine hRefinesNeg π_sl t Q τ hCardT hSetQ
                (hPrismSimp hτ
                  (hCutSimp r₀₀ m0 a₀ b₀ hE₀₀ ha₀_mem hb₀_mem)
                  (hCutSimp r₁₀ m0 a₁ b₀ hE₁₀ ha₁_mem hb₀_mem)
                  (hCutSimp r₁₁ m0 a₁ b₁ hE₁₁ ha₁_mem hb₁_mem)
                  (hCutSimp r₀₀ m1 a₀ b₀ hE₀₀ ha₀_mem hb₀_mem)
                  (hCutSimp r₁₀ m1 a₁ b₀ hE₁₀ ha₁_mem hb₀_mem)
                  (hCutSimp r₁₁ m1 a₁ b₁ hE₁₁ ha₁_mem hb₁_mem)) ?_
              have hMap := hMapRawPrism3 fQ (C r₀₀ m0, C r₁₀ m0, C r₁₁ m0) (C r₀₀ m1, C r₁₀ m1, C r₁₁ m1) τ hτ
              rw [hfC00 m0, hfC10 m0, hfC11 m0, hfC00 m1, hfC10 m1, hfC11 m1] at hMap
              rw [ha0_1, ha1_1, hb0_0, hb1_0, hd00, hd10, hd11] at hMap
              exact hTwoTwoSlab2Neg (cL m0 - u a₀) (cL m0 - u a₁)
                (u b₀ - cL m1) (u b₁ - cL m1) ε_star
                (hα₀_pos m0) (hα₁_pos m0) (hβ₀_pos m1) (hβ₁_pos m1) hε
                (fQ τ.1, fQ τ.2.1, fQ τ.2.2.1, fQ τ.2.2.2) hMap
        · rw [hKstPrismEqMap] at ht'_top
          obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp ht'_top
          refine hRefinesPos π_sl t Q τ hCardT hSetQ
            (hPrismSimp hτ
              (hCutSimp r₀₀ 4 a₀ b₀ hE₀₀ ha₀_mem hb₀_mem)
              (hCutSimp r₁₀ 4 a₁ b₀ hE₁₀ ha₁_mem hb₀_mem)
              (hOrigSimp hb₀_mem)
              (hCutSimp r₀₁ 4 a₀ b₁ hE₀₁ ha₀_mem hb₁_mem)
              (hCutSimp r₁₁ 4 a₁ b₁ hE₁₁ ha₁_mem hb₁_mem)
              (hOrigSimp hb₁_mem)) ?_
          have hMap := hMapRawPrism3 fQ (C r₀₀ 4, C r₁₀ 4, O b₀) (C r₀₁ 4, C r₁₁ 4, O b₁) τ hτ
          rw [hfC00 4, hfC10 4, hfOb₀, hfC01 4, hfC11 4, hfOb₁] at hMap
          have hd00 : u b₀ - u a₀ = (cL 4 - u a₀) + (u b₀ - cL 4) := by ring
          have hd01 : u b₁ - u a₀ = (cL 4 - u a₀) + (u b₁ - cL 4) := by ring
          have hd10 : u b₀ - u a₁ = (cL 4 - u a₁) + (u b₀ - cL 4) := by ring
          have hd11 : u b₁ - u a₁ = (cL 4 - u a₁) + (u b₁ - cL 4) := by ring
          rw [hd00, hd01, hd10, hd11] at hMap
          exact hTwoTwoTopPos (cL 4 - u a₀) (cL 4 - u a₁) (u b₀ - cL 4) (u b₁ - cL 4)
            (hα₀_pos 4) (hα₁_pos 4) (hβ₀_pos 4) (hβ₁_pos 4)
            (fQ τ.1, fQ τ.2.1, fQ τ.2.2.1, fQ τ.2.2.2) hMap
      · cases ht'
    · 
      rcases Bp_list with _ | ⟨b₀, _ | ⟨b₁, Bp_rest⟩⟩
      · cases ht'
      · 
        dsimp only at ht'
        cases hr₀ : kstFindFin (pecsBandCrossEdges M u c_star ε_star) (a₀, b₀) with
        | none => rw [hr₀] at ht'; dsimp only at ht'; cases ht'
        | some r₀ =>
        cases hr₁ : kstFindFin (pecsBandCrossEdges M u c_star ε_star) (a₁, b₀) with
        | none => rw [hr₀, hr₁] at ht'; dsimp only at ht'; cases ht'
        | some r₁ =>
        cases hr₂ : kstFindFin (pecsBandCrossEdges M u c_star ε_star) (a₂, b₀) with
        | none => rw [hr₀, hr₁, hr₂] at ht'; dsimp only at ht'; cases ht'
        | some r₂ =>
        rw [hr₀, hr₁, hr₂] at ht'
        dsimp only at ht'
        have hE₀ : E[r₀.val]'r₀.isLt = (a₀, b₀) := hFindSome E _ r₀ hr₀
        have hE₁ : E[r₁.val]'r₁.isLt = (a₁, b₀) := hFindSome E _ r₁ hr₁
        have hE₂ : E[r₂.val]'r₂.isLt = (a₂, b₀) := hFindSome E _ r₂ hr₂
        obtain ⟨ha₀_mem, ha₀_lt⟩ := hAMem a₀ (by simp)
        obtain ⟨ha₁_mem, ha₁_lt⟩ := hAMem a₁ (by simp)
        obtain ⟨ha₂_mem, ha₂_lt⟩ := hAMem a₂ (by simp)
        obtain ⟨hb₀_mem, hb₀_gt⟩ := hBpMem b₀ (by simp)
        obtain ⟨ha01, ha02, ha12⟩ := hNodup3Ne hANodup
        obtain ⟨_, _, hab₀⟩ := hCrossBounds r₀ a₀ b₀ hE₀
        obtain ⟨_, _, hab₁⟩ := hCrossBounds r₁ a₁ b₀ hE₁
        obtain ⟨_, _, hab₂⟩ := hCrossBounds r₂ a₂ b₀ hE₂
        let Q := (a₀, a₁, a₂, b₀)
        have hCardQ : (zhTetFinset Q).card = 4 :=
          hDistinctCard4 a₀ a₁ a₂ b₀ ha01 ha02 hab₀ ha12 hab₁ hab₂
        have hSetQ : zhTetFinset t = zhTetFinset Q := by
          symm
          refine Finset.eq_of_subset_of_card_le ?_ (by rw [hCardT, hCardQ])
          intro x hx
          simp only [zhTetFinset, Q, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
        let p_Q : (Fin M.n → ℝ) → R3 := fun w => BraidClosure.mkR3 (w a₁) (w a₂) (w b₀)
        let p_Q' : (Fin M.n → ℝ) → R3 := fun w => BraidClosure.mkR3 (w a₀) (w a₁) (w a₂)
        let fQ : Fin N_n → R3 := fun z => p_Q (π_sl (Pi.single z 1))
        let fQ' : Fin N_n → R3 := fun z => p_Q' (π_sl (Pi.single z 1))
        have hFlip31 : ∀ τ : Fin N_n × Fin N_n × Fin N_n × Fin N_n,
            (π_sl (Pi.single τ.1 1) ∈ zhSimplexCarrier M.n (zhTetFinset t) ∧
             π_sl (Pi.single τ.2.1 1) ∈ zhSimplexCarrier M.n (zhTetFinset t) ∧
             π_sl (Pi.single τ.2.2.1 1) ∈ zhSimplexCarrier M.n (zhTetFinset t) ∧
             π_sl (Pi.single τ.2.2.2 1) ∈ zhSimplexCarrier M.n (zhTetFinset t)) →
            det3Vec (fQ τ.2.1 - fQ τ.1) (fQ τ.2.2.1 - fQ τ.1) (fQ τ.2.2.2 - fQ τ.1) =
              - det3Vec (fQ' τ.2.1 - fQ' τ.1) (fQ' τ.2.2.1 - fQ' τ.1) (fQ' τ.2.2.2 - fQ' τ.1) := by
          rintro τ ⟨hw₀_in, hw₁_in, hw₂_in, hw₃_in⟩
          let w₀ := π_sl (Pi.single τ.1 1)
          let w₁ := π_sl (Pi.single τ.2.1 1)
          let w₂ := π_sl (Pi.single τ.2.2.1 1)
          let w₃ := π_sl (Pi.single τ.2.2.2 1)
          have hs0 := hSimpSum4 Q w₀ hCardQ (hSetQ ▸ hw₀_in)
          have hs1 := hSimpSum4 Q w₁ hCardQ (hSetQ ▸ hw₁_in)
          have hs2 := hSimpSum4 Q w₂ hCardQ (hSetQ ▸ hw₂_in)
          have hs3 := hSimpSum4 Q w₃ hCardQ (hSetQ ▸ hw₃_in)
          dsimp only [fQ, fQ', p_Q, p_Q']
          change det3Vec
              (BraidClosure.mkR3 (w₁ a₁) (w₁ a₂) (w₁ b₀) - BraidClosure.mkR3 (w₀ a₁) (w₀ a₂) (w₀ b₀))
              (BraidClosure.mkR3 (w₂ a₁) (w₂ a₂) (w₂ b₀) - BraidClosure.mkR3 (w₀ a₁) (w₀ a₂) (w₀ b₀))
              (BraidClosure.mkR3 (w₃ a₁) (w₃ a₂) (w₃ b₀) - BraidClosure.mkR3 (w₀ a₁) (w₀ a₂) (w₀ b₀)) =
            - det3Vec
              (BraidClosure.mkR3 (w₁ a₀) (w₁ a₁) (w₁ a₂) - BraidClosure.mkR3 (w₀ a₀) (w₀ a₁) (w₀ a₂))
              (BraidClosure.mkR3 (w₂ a₀) (w₂ a₁) (w₂ a₂) - BraidClosure.mkR3 (w₀ a₀) (w₀ a₁) (w₀ a₂))
              (BraidClosure.mkR3 (w₃ a₀) (w₃ a₁) (w₃ a₂) - BraidClosure.mkR3 (w₀ a₀) (w₀ a₁) (w₀ a₂))
          rw [hDet3MkR3, hDet3MkR3]
          dsimp only [Q] at hs0 hs1 hs2 hs3
          have e0 : w₀ b₀ = 1 - w₀ a₀ - w₀ a₁ - w₀ a₂ := by linarith
          have e1 : w₁ b₀ = 1 - w₁ a₀ - w₁ a₁ - w₁ a₂ := by linarith
          have e2 : w₂ b₀ = 1 - w₂ a₀ - w₂ a₁ - w₂ a₂ := by linarith
          have e3 : w₃ b₀ = 1 - w₃ a₀ - w₃ a₁ - w₃ a₂ := by linarith
          rw [e0, e1, e2, e3]; ring
        have hf'Ob₀ : fQ' (O b₀) = BraidClosure.mkR3 0 0 0 := by
          dsimp only [fQ', p_Q']; rw [hπOrig]
          simp only [Pi.single_eq_of_ne hab₀, Pi.single_eq_of_ne hab₁, Pi.single_eq_of_ne hab₂]
        have hf'Oa₀ : fQ' (O a₀) = BraidClosure.mkR3 1 0 0 := by
          dsimp only [fQ', p_Q']; rw [hπOrig]
          simp only [Pi.single_eq_same, Pi.single_eq_of_ne ha01.symm, Pi.single_eq_of_ne ha02.symm]
        have hf'Oa₁ : fQ' (O a₁) = BraidClosure.mkR3 0 1 0 := by
          dsimp only [fQ', p_Q']; rw [hπOrig]
          simp only [Pi.single_eq_same, Pi.single_eq_of_ne ha01, Pi.single_eq_of_ne ha12.symm]
        have hf'Oa₂ : fQ' (O a₂) = BraidClosure.mkR3 0 0 1 := by
          dsimp only [fQ', p_Q']; rw [hπOrig]
          simp only [Pi.single_eq_same, Pi.single_eq_of_ne ha02, Pi.single_eq_of_ne ha12]
        have hf'Cr₀ : ∀ m : Fin 5,
            fQ' (C r₀ m) = BraidClosure.mkR3 ((u b₀ - cL m) / (u b₀ - u a₀)) 0 0 := by
          intro m; dsimp only [fQ', p_Q']; rw [hπCut r₀ m a₀ b₀ hE₀]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, mul_zero, add_zero,
            Pi.single_eq_same, Pi.single_eq_of_ne hab₀, Pi.single_eq_of_ne hab₁,
            Pi.single_eq_of_ne hab₂, Pi.single_eq_of_ne ha01.symm, Pi.single_eq_of_ne ha02.symm]
        have hf'Cr₁ : ∀ m : Fin 5,
            fQ' (C r₁ m) = BraidClosure.mkR3 0 ((u b₀ - cL m) / (u b₀ - u a₁)) 0 := by
          intro m; dsimp only [fQ', p_Q']; rw [hπCut r₁ m a₁ b₀ hE₁]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, mul_zero, add_zero,
            Pi.single_eq_same, Pi.single_eq_of_ne hab₀, Pi.single_eq_of_ne hab₁,
            Pi.single_eq_of_ne hab₂, Pi.single_eq_of_ne ha01, Pi.single_eq_of_ne ha12.symm]
        have hf'Cr₂ : ∀ m : Fin 5,
            fQ' (C r₂ m) = BraidClosure.mkR3 0 0 ((u b₀ - cL m) / (u b₀ - u a₂)) := by
          intro m; dsimp only [fQ', p_Q']; rw [hπCut r₂ m a₂ b₀ hE₂]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, mul_zero, add_zero,
            Pi.single_eq_same, Pi.single_eq_of_ne hab₀, Pi.single_eq_of_ne hab₁,
            Pi.single_eq_of_ne hab₂, Pi.single_eq_of_ne ha02, Pi.single_eq_of_ne ha12]
        have hD₀ : 0 < u b₀ - u a₀ :=
          sub_pos.mpr (lt_trans (lt_of_lt_of_le ha₀_lt (hcLBounds 0).1) (lt_of_le_of_lt (hcLBounds 0).2 hb₀_gt))
        have hD₁ : 0 < u b₀ - u a₁ :=
          sub_pos.mpr (lt_trans (lt_of_lt_of_le ha₁_lt (hcLBounds 0).1) (lt_of_le_of_lt (hcLBounds 0).2 hb₀_gt))
        have hD₂ : 0 < u b₀ - u a₂ :=
          sub_pos.mpr (lt_trans (lt_of_lt_of_le ha₂_lt (hcLBounds 0).1) (lt_of_le_of_lt (hcLBounds 0).2 hb₀_gt))
        have hβ_pos : ∀ m : Fin 5, 0 < u b₀ - cL m :=
          fun m => sub_pos.mpr (lt_of_le_of_lt (hcLBounds m).2 hb₀_gt)
        rcases List.mem_append.mp ht' with ht'_left | ht'_top
        · rcases List.mem_append.mp ht'_left with ht'_bot | ht'_slabs
          · rw [hKstPrismEqMap] at ht'_bot
            obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp ht'_bot
            have hτ_simp := hPrismSimp hτ
              (hCutSimp r₀ 0 a₀ b₀ hE₀ ha₀_mem hb₀_mem)
              (hCutSimp r₁ 0 a₁ b₀ hE₁ ha₁_mem hb₀_mem)
              (hCutSimp r₂ 0 a₂ b₀ hE₂ ha₂_mem hb₀_mem)
              (hOrigSimp ha₀_mem) (hOrigSimp ha₁_mem) (hOrigSimp ha₂_mem)
            refine hRefinesNeg π_sl t Q τ hCardT hSetQ hτ_simp ?_
            change det3Vec (fQ τ.2.1 - fQ τ.1) (fQ τ.2.2.1 - fQ τ.1) (fQ τ.2.2.2 - fQ τ.1) < 0
            rw [hFlip31 τ hτ_simp]
            have hMap := hMapRawPrism3 fQ' (C r₀ 0, C r₁ 0, C r₂ 0) (O a₀, O a₁, O a₂) τ hτ
            rw [hf'Cr₀ 0, hf'Cr₁ 0, hf'Cr₂ 0, hf'Oa₀, hf'Oa₁, hf'Oa₂] at hMap
            have hlt0 : u b₀ - cL 0 < u b₀ - u a₀ := sub_lt_sub_left (hcL0.symm ▸ ha₀_lt) (u b₀)
            have hlt1 : u b₀ - cL 0 < u b₀ - u a₁ := sub_lt_sub_left (hcL0.symm ▸ ha₁_lt) (u b₀)
            have hlt2 : u b₀ - cL 0 < u b₀ - u a₂ := sub_lt_sub_left (hcL0.symm ▸ ha₂_lt) (u b₀)
            exact neg_neg_of_pos (hDiagPrismPos _ _ _ _ _ _
              (div_pos (hβ_pos 0) hD₀) (div_pos (hβ_pos 0) hD₁) (div_pos (hβ_pos 0) hD₂)
              zero_lt_one zero_lt_one zero_lt_one
              (hDivLtOne hlt0 hD₀) (hDivLtOne hlt1 hD₁) (hDivLtOne hlt2 hD₂)
              (fQ' τ.1, fQ' τ.2.1, fQ' τ.2.2.1, fQ' τ.2.2.2) hMap)
          · obtain ⟨m, _, hm_mem⟩ := List.mem_flatMap.mp ht'_slabs
            let m0 : Fin 5 := ⟨m.val, by omega⟩
            let m1 : Fin 5 := ⟨m.val + 1, by omega⟩
            rw [hKstPrismEqMap] at hm_mem
            obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hm_mem
            have hτ_simp := hPrismSimp hτ
              (hCutSimp r₀ m0 a₀ b₀ hE₀ ha₀_mem hb₀_mem)
              (hCutSimp r₁ m0 a₁ b₀ hE₁ ha₁_mem hb₀_mem)
              (hCutSimp r₂ m0 a₂ b₀ hE₂ ha₂_mem hb₀_mem)
              (hCutSimp r₀ m1 a₀ b₀ hE₀ ha₀_mem hb₀_mem)
              (hCutSimp r₁ m1 a₁ b₀ hE₁ ha₁_mem hb₀_mem)
              (hCutSimp r₂ m1 a₂ b₀ hE₂ ha₂_mem hb₀_mem)
            refine hRefinesPos π_sl t Q τ hCardT hSetQ hτ_simp ?_
            change 0 < det3Vec (fQ τ.2.1 - fQ τ.1) (fQ τ.2.2.1 - fQ τ.1) (fQ τ.2.2.2 - fQ τ.1)
            rw [hFlip31 τ hτ_simp]
            have hMap := hMapRawPrism3 fQ' (C r₀ m0, C r₁ m0, C r₂ m0) (C r₀ m1, C r₁ m1, C r₂ m1) τ hτ
            rw [hf'Cr₀ m0, hf'Cr₁ m0, hf'Cr₂ m0, hf'Cr₀ m1, hf'Cr₁ m1, hf'Cr₂ m1] at hMap
            have hStepNum : u b₀ - cL m1 < u b₀ - cL m0 := by
              have hs : cL m1 = cL m0 + ε_star := hcLStep m
              linarith
            exact neg_pos.mpr (hDiagPrismNeg _ _ _ _ _ _
              (div_pos (hβ_pos m0) hD₀) (div_pos (hβ_pos m0) hD₁) (div_pos (hβ_pos m0) hD₂)
              (div_pos (hβ_pos m1) hD₀) (div_pos (hβ_pos m1) hD₁) (div_pos (hβ_pos m1) hD₂)
              (hDivLt hStepNum hD₀) (hDivLt hStepNum hD₁) (hDivLt hStepNum hD₂)
              (fQ' τ.1, fQ' τ.2.1, fQ' τ.2.2.1, fQ' τ.2.2.2) hMap)
        · rcases List.mem_singleton.mp ht'_top with rfl
          have hτ_simp :
              π_sl (Pi.single (C r₀ 4) 1) ∈ zhSimplexCarrier M.n (zhTetFinset t) ∧
              π_sl (Pi.single (C r₁ 4) 1) ∈ zhSimplexCarrier M.n (zhTetFinset t) ∧
              π_sl (Pi.single (C r₂ 4) 1) ∈ zhSimplexCarrier M.n (zhTetFinset t) ∧
              π_sl (Pi.single (O b₀) 1) ∈ zhSimplexCarrier M.n (zhTetFinset t) :=
            ⟨hCutSimp r₀ 4 a₀ b₀ hE₀ ha₀_mem hb₀_mem,
             hCutSimp r₁ 4 a₁ b₀ hE₁ ha₁_mem hb₀_mem,
             hCutSimp r₂ 4 a₂ b₀ hE₂ ha₂_mem hb₀_mem,
             hOrigSimp hb₀_mem⟩
          refine hRefinesPos π_sl t Q (C r₀ 4, C r₁ 4, C r₂ 4, O b₀) hCardT hSetQ hτ_simp ?_
          change 0 < det3Vec (fQ (C r₁ 4) - fQ (C r₀ 4)) (fQ (C r₂ 4) - fQ (C r₀ 4)) (fQ (O b₀) - fQ (C r₀ 4))
          rw [hFlip31 (C r₀ 4, C r₁ 4, C r₂ 4, O b₀) hτ_simp]
          rw [hf'Cr₀ 4, hf'Cr₁ 4, hf'Cr₂ 4, hf'Ob₀, hDet3MkR3]
          have hβ4 := hβ_pos 4
          refine lt_of_lt_of_eq (b := ((u b₀ - cL 4) / (u b₀ - u a₀)) *
              ((u b₀ - cL 4) / (u b₀ - u a₁)) *
              ((u b₀ - cL 4) / (u b₀ - u a₂))) (by positivity) ?_
          ring
      · cases ht'
    · 
      rcases Bp_list with _ | ⟨b₀, Bp_rest⟩
      · rcases List.mem_singleton.mp ht' with rfl
        exact hUnsplitCase
      · cases ht'
    · 
      cases ht'

  
  
  
  refine ⟨hRefEmit, ?_⟩
  intro hLocNodup
  let g : (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → List (Finset (Fin N_n)) :=
    fun t => (pecsBandEmitTets M u c_star ε_star t).map zhTetFinset
  rw [List.map_flatMap]
  change (M.tets.flatMap g).Nodup
  rw [List.nodup_flatMap]
  refine ⟨hLocNodup, ?_⟩
  have hPairNe : List.Pairwise (fun t₁ t₂ => zhTetFinset t₁ ≠ zhTetFinset t₂) M.tets :=
    List.pairwise_map.mp hNodup
  refine hPairNe.imp_of_mem (fun {t₁ t₂} ht₁ ht₂ hne => ?_)
  dsimp only [Function.onFun]
  rw [List.disjoint_left]
  intro S hS₁ hS₂
  obtain ⟨t₁', ht₁', rfl⟩ := List.mem_map.mp hS₁
  obtain ⟨t₂', ht₂', hEqS⟩ := List.mem_map.mp hS₂
  exact hDisjointRef π_sl t₁ t₂ t₁' t₂'
    (hCard4 t₁ ht₁) (hCard4 t₂ ht₂) hne
    (hRefEmit t₁ ht₁ t₁' ht₁') (hRefEmit t₂ ht₂ t₂' ht₂') hEqS.symm


theorem pecs_band_carrier_surj_via_sector_fan : ∀ (M : ZHCombMan3) (u : Fin M.n → ℝ) (c_star ε_star : ℝ),
      0 < ε_star →
      (∀ t ∈ M.tets, (zhTetFinset t).card = 4) →
      (∀ v : Fin M.n, u v ∉ Set.Icc (c_star - 2 * ε_star) (c_star + 2 * ε_star)) →
      let N_sl := pecsBandMan M u c_star ε_star
      let π_sl := pecsBandProj M u c_star ε_star
      (∀ t ∈ M.tets, ∀ t' ∈ pecsBandEmitTets M u c_star ε_star t,
        π_sl '' zhSimplexCarrier N_sl.n (zhTetFinset t') ⊆ zhSimplexCarrier M.n (zhTetFinset t)) →
      π_sl '' N_sl.carrier = M.carrier :=
by
  have hOrientFinset : ∀ {N : ℕ} (q : Fin N × Fin N × Fin N × Fin N) (posPar : Bool),
      zhTetFinset (kstOrientFix q posPar) = {q.1, q.2.1, q.2.2.1, q.2.2.2} := by
    intro N q posPar
    cases posPar <;> ext x <;> simp [kstOrientFix, zhTetFinset] <;> tauto

  have hPerm31 : ∀ {n : ℕ} (a₀ a₁ a₂ b₀ : Fin n),
      ({a₀, a₁, a₂, b₀} : Finset (Fin n)) = {b₀, a₀, a₁, a₂} := by
    intro n a₀ a₁ a₂ b₀; ext x; simp; tauto

  have hPerm22 : ∀ {n : ℕ} (a₀ a₁ b₀ b₁ : Fin n),
      ({a₀, a₁, b₀, b₁} : Finset (Fin n)) = {b₀, b₁, a₀, a₁} := by
    intro n a₀ a₁ b₀ b₁; ext x; simp; tauto

  have hPermCap31 : ∀ {N : ℕ} (x₀ x₁ x₂ y : Fin N),
      ({y, x₀, x₁, x₂} : Finset (Fin N)) = {x₀, x₁, x₂, y} := by
    intro N x₀ x₁ x₂ y; ext x; simp; tauto

  have hCard4_ne : ∀ {n : ℕ} {x₀ x₁ x₂ x₃ : Fin n},
      ({x₀, x₁, x₂, x₃} : Finset (Fin n)).card = 4 →
      x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₀ ≠ x₃ ∧ x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ := by
    intro n x₀ x₁ x₂ x₃ h4
    have h3 : ∀ (a b c : Fin n), ({a, b, c} : Finset (Fin n)).card ≤ 3 := fun a b c =>
      le_trans (Finset.card_insert_le _ _)
        (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq
    · have hs : ({x₀, x₂, x₃} : Finset (Fin n)) = {x₀, x₀, x₂, x₃} := by ext y; simp
      have hle := h3 x₀ x₂ x₃; rw [hs, h4] at hle; omega
    · have hs : ({x₀, x₁, x₃} : Finset (Fin n)) = {x₀, x₁, x₀, x₃} := by ext y; simp; tauto
      have hle := h3 x₀ x₁ x₃; rw [hs, h4] at hle; omega
    · have hs : ({x₀, x₁, x₂} : Finset (Fin n)) = {x₀, x₁, x₂, x₀} := by ext y; simp; tauto
      have hle := h3 x₀ x₁ x₂; rw [hs, h4] at hle; omega
    · have hs : ({x₀, x₁, x₃} : Finset (Fin n)) = {x₀, x₁, x₁, x₃} := by ext y; simp
      have hle := h3 x₀ x₁ x₃; rw [hs, h4] at hle; omega
    · have hs : ({x₀, x₁, x₂} : Finset (Fin n)) = {x₀, x₁, x₂, x₁} := by ext y; simp; tauto
      have hle := h3 x₀ x₁ x₂; rw [hs, h4] at hle; omega
    · have hs : ({x₀, x₁, x₂} : Finset (Fin n)) = {x₀, x₁, x₂, x₂} := by ext y; simp
      have hle := h3 x₀ x₁ x₂; rw [hs, h4] at hle; omega

  have hCoarseSum4 : ∀ {n : ℕ} {x₀ x₁ x₂ x₃ : Fin n} {w : Fin n → ℝ},
      ({x₀, x₁, x₂, x₃} : Finset (Fin n)).card = 4 →
      w ∈ zhSimplexCarrier n {x₀, x₁, x₂, x₃} →
      w x₀ + w x₁ + w x₂ + w x₃ = 1 := by
    intro n x₀ x₁ x₂ x₃ w h4 hw
    obtain ⟨hne01, hne02, hne03, hne12, hne13, hne23⟩ := hCard4_ne h4
    have hsub : ∑ i : Fin n, w i = ∑ i ∈ ({x₀, x₁, x₂, x₃} : Finset (Fin n)), w i :=
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hw.2.2 i hi)).symm
    rw [hw.2.1] at hsub
    have hm0 : x₀ ∉ ({x₁, x₂, x₃} : Finset (Fin n)) := by simp [hne01, hne02, hne03]
    have hm1 : x₁ ∉ ({x₂, x₃} : Finset (Fin n)) := by simp [hne12, hne13]
    have hm2 : x₂ ∉ ({x₃} : Finset (Fin n)) := by simp [hne23]
    rw [Finset.sum_insert hm0, Finset.sum_insert hm1, Finset.sum_insert hm2,
      Finset.sum_singleton] at hsub
    linarith

  have hMasterWitness :
      ∀ {N n : ℕ} (π : (Fin N → ℝ) →ₗ[ℝ] (Fin n → ℝ))
        {x₀ x₁ x₂ x₃ : Fin n} {w : Fin n → ℝ}
        (v₀ v₁ v₂ v₃ : Fin N) (lam₀ lam₁ lam₂ lam₃ c₀ c₁ c₂ c₃ : ℝ),
        ({x₀, x₁, x₂, x₃} : Finset (Fin n)).card = 4 →
        w ∈ zhSimplexCarrier n {x₀, x₁, x₂, x₃} →
        0 ≤ lam₀ → 0 ≤ lam₁ → 0 ≤ lam₂ → 0 ≤ lam₃ →
        lam₀ + lam₁ + lam₂ + lam₃ = 1 →
        lam₀ • π (Pi.single v₀ 1) + lam₁ • π (Pi.single v₁ 1) +
          lam₂ • π (Pi.single v₂ 1) + lam₃ • π (Pi.single v₃ 1) =
          c₀ • Pi.single x₀ 1 + c₁ • Pi.single x₁ 1 +
            c₂ • Pi.single x₂ 1 + c₃ • Pi.single x₃ 1 →
        c₀ + c₁ + c₂ + c₃ = lam₀ + lam₁ + lam₂ + lam₃ →
        c₁ = w x₁ → c₂ = w x₂ → c₃ = w x₃ →
        ∃ z ∈ zhSimplexCarrier N {v₀, v₁, v₂, v₃}, π z = w := by
    intro N n π x₀ x₁ x₂ x₃ w v₀ v₁ v₂ v₃ lam₀ lam₁ lam₂ lam₃ c₀ c₁ c₂ c₃
      h4 hw hlam0 hlam1 hlam2 hlam3 hlamsum hComb hcsum hc1 hc2 hc3
    have hw_sum := hCoarseSum4 h4 hw
    have hc0 : c₀ = w x₀ := by linarith
    have hSingle_nn : ∀ (v j : Fin N), (0 : ℝ) ≤ (Pi.single v (1 : ℝ) : Fin N → ℝ) j := by
      intro v j
      by_cases h : j = v
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    have hSingle_sum : ∀ (v : Fin N), ∑ j : Fin N, (Pi.single v (1 : ℝ) : Fin N → ℝ) j = 1 := by
      intro v
      rw [Finset.sum_eq_single v]
      · simp
      · intro j _ hjv; simp [Pi.single_eq_of_ne hjv]
      · intro hv; exact absurd (Finset.mem_univ v) hv
    let z : Fin N → ℝ :=
      lam₀ • Pi.single v₀ (1 : ℝ) + lam₁ • Pi.single v₁ (1 : ℝ) +
        lam₂ • Pi.single v₂ (1 : ℝ) + lam₃ • Pi.single v₃ (1 : ℝ)
    refine ⟨z, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro j
      dsimp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h0 := mul_nonneg hlam0 (hSingle_nn v₀ j)
      have h1 := mul_nonneg hlam1 (hSingle_nn v₁ j)
      have h2 := mul_nonneg hlam2 (hSingle_nn v₂ j)
      have h3 := mul_nonneg hlam3 (hSingle_nn v₃ j)
      linarith
    · dsimp only [z]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hSingle_sum, mul_one]
      exact hlamsum
    · intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rcases hj with ⟨hj0, hj1, hj2, hj3⟩
      dsimp only [z]
      simp [Pi.single_eq_of_ne hj0, Pi.single_eq_of_ne hj1,
        Pi.single_eq_of_ne hj2, Pi.single_eq_of_ne hj3]
    · have hπz : π z = lam₀ • π (Pi.single v₀ 1) + lam₁ • π (Pi.single v₁ 1) +
          lam₂ • π (Pi.single v₂ 1) + lam₃ • π (Pi.single v₃ 1) := by
        dsimp only [z]
        simp only [map_add, map_smul]
      rw [hπz, hComb, hc0, hc1, hc2, hc3]
      obtain ⟨hne01, hne02, hne03, hne12, hne13, hne23⟩ := hCard4_ne h4
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hi0 : i = x₀
      · subst hi0
        simp [Pi.single_eq_of_ne hne01, Pi.single_eq_of_ne hne02, Pi.single_eq_of_ne hne03]
      · by_cases hi1 : i = x₁
        · subst hi1
          simp [Pi.single_eq_of_ne hne01.symm, Pi.single_eq_of_ne hne12, Pi.single_eq_of_ne hne13]
        · by_cases hi2 : i = x₂
          · subst hi2
            simp [Pi.single_eq_of_ne hne02.symm, Pi.single_eq_of_ne hne12.symm,
              Pi.single_eq_of_ne hne23]
          · by_cases hi3 : i = x₃
            · subst hi3
              simp [Pi.single_eq_of_ne hne03.symm, Pi.single_eq_of_ne hne13.symm,
                Pi.single_eq_of_ne hne23.symm]
            · have hni : i ∉ ({x₀, x₁, x₂, x₃} : Finset (Fin n)) := by
                simp [hi0, hi1, hi2, hi3]
              rw [hw.2.2 i hni]
              simp [Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hi1,
                Pi.single_eq_of_ne hi2, Pi.single_eq_of_ne hi3]

  
  have hBlockA : ∀ {N n : ℕ} (π : (Fin N → ℝ) →ₗ[ℝ] (Fin n → ℝ))
      (p q₀ q₁ q₂ : Fin n) (v_p b₀ b₁ b₂ : Fin N) (γ D₀ D₁ D₂ : ℝ) (w : Fin n → ℝ),
      ({p, q₀, q₁, q₂} : Finset (Fin n)).card = 4 →
      0 < γ → 0 < D₀ → 0 < D₁ → 0 < D₂ →
      π (Pi.single v_p 1) = Pi.single p 1 →
      π (Pi.single b₀ 1) = ((D₀ - γ) / D₀) • Pi.single p 1 + (γ / D₀) • Pi.single q₀ 1 →
      π (Pi.single b₁ 1) = ((D₁ - γ) / D₁) • Pi.single p 1 + (γ / D₁) • Pi.single q₁ 1 →
      π (Pi.single b₂ 1) = ((D₂ - γ) / D₂) • Pi.single p 1 + (γ / D₂) • Pi.single q₂ 1 →
      w ∈ zhSimplexCarrier n {p, q₀, q₁, q₂} →
      D₀ * w q₀ + D₁ * w q₁ + D₂ * w q₂ ≤ γ →
      ∃ z ∈ zhSimplexCarrier N {v_p, b₀, b₁, b₂}, π z = w := by
    intro N n π p q₀ q₁ q₂ v_p b₀ b₁ b₂ γ D₀ D₁ D₂ w
      h4 hγ hD0 hD1 hD2 hvp hb0 hb1 hb2 hw hle
    obtain ⟨lam_p, hlp⟩ : ∃ x : ℝ, x = (γ - (D₀ * w q₀ + D₁ * w q₁ + D₂ * w q₂)) / γ := ⟨_, rfl⟩
    obtain ⟨lam₀, hl0⟩ : ∃ x : ℝ, x = (D₀ * w q₀) / γ := ⟨_, rfl⟩
    obtain ⟨lam₁, hl1⟩ : ∃ x : ℝ, x = (D₁ * w q₁) / γ := ⟨_, rfl⟩
    obtain ⟨lam₂, hl2⟩ : ∃ x : ℝ, x = (D₂ * w q₂) / γ := ⟨_, rfl⟩
    refine hMasterWitness π v_p b₀ b₁ b₂ lam_p lam₀ lam₁ lam₂
      (lam_p + lam₀ * ((D₀ - γ) / D₀) + lam₁ * ((D₁ - γ) / D₁) + lam₂ * ((D₂ - γ) / D₂))
      (lam₀ * (γ / D₀)) (lam₁ * (γ / D₁)) (lam₂ * (γ / D₂))
      h4 hw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hlp]; exact div_nonneg (by linarith) hγ.le
    · rw [hl0]; exact div_nonneg (mul_nonneg hD0.le (hw.1 q₀)) hγ.le
    · rw [hl1]; exact div_nonneg (mul_nonneg hD1.le (hw.1 q₁)) hγ.le
    · rw [hl2]; exact div_nonneg (mul_nonneg hD2.le (hw.1 q₂)) hγ.le
    · rw [hlp, hl0, hl1, hl2]; field_simp [ne_of_gt hγ]; ring
    · rw [hvp, hb0, hb1, hb2]
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · field_simp [ne_of_gt hD0, ne_of_gt hD1, ne_of_gt hD2]; ring
    · rw [hl0]; field_simp [ne_of_gt hγ, ne_of_gt hD0]
    · rw [hl1]; field_simp [ne_of_gt hγ, ne_of_gt hD1]
    · rw [hl2]; field_simp [ne_of_gt hγ, ne_of_gt hD2]

  
  have hBlockB : ∀ {N n : ℕ} (π : (Fin N → ℝ) →ₗ[ℝ] (Fin n → ℝ))
      (p q₀ q₁ q₂ : Fin n) (B₀ B₁ B₂ T₀ T₁ T₂ : Fin N) (posPar : Bool)
      (γ δ₀ δ₁ δ₂ : ℝ) (w : Fin n → ℝ),
      ({p, q₀, q₁, q₂} : Finset (Fin n)).card = 4 →
      0 < γ → 0 < δ₀ → 0 < δ₁ → 0 < δ₂ →
      π (Pi.single B₀ 1) = (δ₀ / (γ + δ₀)) • Pi.single p 1 + (γ / (γ + δ₀)) • Pi.single q₀ 1 →
      π (Pi.single B₁ 1) = (δ₁ / (γ + δ₁)) • Pi.single p 1 + (γ / (γ + δ₁)) • Pi.single q₁ 1 →
      π (Pi.single B₂ 1) = (δ₂ / (γ + δ₂)) • Pi.single p 1 + (γ / (γ + δ₂)) • Pi.single q₂ 1 →
      π (Pi.single T₀ 1) = Pi.single q₀ 1 →
      π (Pi.single T₁ 1) = Pi.single q₁ 1 →
      π (Pi.single T₂ 1) = Pi.single q₂ 1 →
      w ∈ zhSimplexCarrier n {p, q₀, q₁, q₂} →
      γ * w p ≤ δ₀ * w q₀ + δ₁ * w q₁ + δ₂ * w q₂ →
      ∃ tp ∈ kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar,
        ∃ z ∈ zhSimplexCarrier N (zhTetFinset tp), π z = w := by
    intro N n π p q₀ q₁ q₂ B₀ B₁ B₂ T₀ T₁ T₂ posPar γ δ₀ δ₁ δ₂ w
      h4 hγ hδ0 hδ1 hδ2 hB0 hB1 hB2 hT0 hT1 hT2 hw hle
    have hw_sum := hCoarseSum4 h4 hw
    obtain ⟨D₀, hD0_def⟩ : ∃ x : ℝ, x = γ + δ₀ := ⟨_, rfl⟩
    obtain ⟨D₁, hD1_def⟩ : ∃ x : ℝ, x = γ + δ₁ := ⟨_, rfl⟩
    obtain ⟨D₂, hD2_def⟩ : ∃ x : ℝ, x = γ + δ₂ := ⟨_, rfl⟩
    have hD0 : 0 < D₀ := by linarith
    have hD1 : 0 < D₁ := by linarith
    have hD2 : 0 < D₂ := by linarith
    rw [← hD0_def] at hB0
    rw [← hD1_def] at hB1
    rw [← hD2_def] at hB2
    rcases le_total (δ₀ * w q₀ + δ₁ * w q₁) (γ * w p) with h1 | h1
    · refine ⟨kstOrientFix (B₀, B₁, B₂, T₂) posPar, by simp [kstPrism3], ?_⟩
      rw [hOrientFinset]
      obtain ⟨lam₀, hl0⟩ : ∃ x : ℝ, x = D₀ * w q₀ / γ := ⟨_, rfl⟩
      obtain ⟨lam₁, hl1⟩ : ∃ x : ℝ, x = D₁ * w q₁ / γ := ⟨_, rfl⟩
      obtain ⟨lam₂, hl2⟩ : ∃ x : ℝ, x = D₂ * (γ * w p - δ₀ * w q₀ - δ₁ * w q₁) / (γ * δ₂) := ⟨_, rfl⟩
      obtain ⟨lam₃, hl3⟩ : ∃ x : ℝ, x = (δ₀ * w q₀ + δ₁ * w q₁ + δ₂ * w q₂ - γ * w p) / δ₂ := ⟨_, rfl⟩
      refine hMasterWitness π B₀ B₁ B₂ T₂ lam₀ lam₁ lam₂ lam₃
        (lam₀ * (δ₀ / D₀) + lam₁ * (δ₁ / D₁) + lam₂ * (δ₂ / D₂))
        (lam₀ * (γ / D₀)) (lam₁ * (γ / D₁)) (lam₂ * (γ / D₂) + lam₃)
        h4 hw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [hl0]; exact div_nonneg (mul_nonneg hD0.le (hw.1 q₀)) hγ.le
      · rw [hl1]; exact div_nonneg (mul_nonneg hD1.le (hw.1 q₁)) hγ.le
      · rw [hl2]; exact div_nonneg (mul_nonneg hD2.le (by linarith)) (mul_pos hγ hδ2).le
      · rw [hl3]; exact div_nonneg (by linarith) hδ2.le
      · rw [hl0, hl1, hl2, hl3, ← hw_sum]
        field_simp [ne_of_gt hγ, ne_of_gt hδ2]
        simp only [hD0_def, hD1_def, hD2_def]; ring
      · rw [hB0, hB1, hB2, hT2]
        ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      · field_simp [ne_of_gt hD0, ne_of_gt hD1, ne_of_gt hD2]
        simp only [hD0_def, hD1_def, hD2_def]; ring
      · rw [hl0]; field_simp [ne_of_gt hγ, ne_of_gt hD0]
      · rw [hl1]; field_simp [ne_of_gt hγ, ne_of_gt hD1]
      · rw [hl2, hl3]; field_simp [ne_of_gt hγ, ne_of_gt hδ2, ne_of_gt hD2]; ring
    · rcases le_total (δ₀ * w q₀) (γ * w p) with h2 | h2
      · refine ⟨kstOrientFix (B₀, B₁, T₂, T₁) posPar, by simp [kstPrism3], ?_⟩
        rw [hOrientFinset]
        obtain ⟨lam₀, hl0⟩ : ∃ x : ℝ, x = D₀ * w q₀ / γ := ⟨_, rfl⟩
        obtain ⟨lam₁, hl1⟩ : ∃ x : ℝ, x = D₁ * (γ * w p - δ₀ * w q₀) / (γ * δ₁) := ⟨_, rfl⟩
        obtain ⟨lam₂, hl2⟩ : ∃ x : ℝ, x = w q₂ := ⟨_, rfl⟩
        obtain ⟨lam₃, hl3⟩ : ∃ x : ℝ, x = (δ₀ * w q₀ + δ₁ * w q₁ - γ * w p) / δ₁ := ⟨_, rfl⟩
        refine hMasterWitness π B₀ B₁ T₂ T₁ lam₀ lam₁ lam₂ lam₃
          (lam₀ * (δ₀ / D₀) + lam₁ * (δ₁ / D₁))
          (lam₀ * (γ / D₀)) (lam₁ * (γ / D₁) + lam₃) lam₂
          h4 hw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · rw [hl0]; exact div_nonneg (mul_nonneg hD0.le (hw.1 q₀)) hγ.le
        · rw [hl1]; exact div_nonneg (mul_nonneg hD1.le (by linarith)) (mul_pos hγ hδ1).le
        · rw [hl2]; exact hw.1 q₂
        · rw [hl3]; exact div_nonneg (by linarith) hδ1.le
        · rw [hl0, hl1, hl2, hl3, ← hw_sum]
          field_simp [ne_of_gt hγ, ne_of_gt hδ1]
          simp only [hD0_def, hD1_def]; ring
        · rw [hB0, hB1, hT2, hT1]
          ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        · field_simp [ne_of_gt hD0, ne_of_gt hD1]
          simp only [hD0_def, hD1_def]; ring
        · rw [hl0]; field_simp [ne_of_gt hγ, ne_of_gt hD0]
        · rw [hl1, hl3]; field_simp [ne_of_gt hγ, ne_of_gt hδ1, ne_of_gt hD1]; ring
        · exact hl2
      · refine ⟨kstOrientFix (B₀, T₀, T₁, T₂) posPar, by simp [kstPrism3], ?_⟩
        rw [hOrientFinset]
        obtain ⟨lam₀, hl0⟩ : ∃ x : ℝ, x = D₀ * (γ * w p) / (γ * δ₀) := ⟨_, rfl⟩
        obtain ⟨lam₁, hl1⟩ : ∃ x : ℝ, x = (δ₀ * w q₀ - γ * w p) / δ₀ := ⟨_, rfl⟩
        obtain ⟨lam₂, hl2⟩ : ∃ x : ℝ, x = w q₁ := ⟨_, rfl⟩
        obtain ⟨lam₃, hl3⟩ : ∃ x : ℝ, x = w q₂ := ⟨_, rfl⟩
        refine hMasterWitness π B₀ T₀ T₁ T₂ lam₀ lam₁ lam₂ lam₃
          (lam₀ * (δ₀ / D₀)) (lam₀ * (γ / D₀) + lam₁) lam₂ lam₃
          h4 hw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · rw [hl0]; exact div_nonneg (mul_nonneg hD0.le (mul_nonneg hγ.le (hw.1 p))) (mul_pos hγ hδ0).le
        · rw [hl1]; exact div_nonneg (by linarith) hδ0.le
        · rw [hl2]; exact hw.1 q₁
        · rw [hl3]; exact hw.1 q₂
        · rw [hl0, hl1, hl2, hl3, ← hw_sum]
          field_simp [ne_of_gt hγ, ne_of_gt hδ0]
          simp only [hD0_def]; ring
        · rw [hB0, hT0, hT1, hT2]
          ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        · field_simp [ne_of_gt hD0]; simp only [hD0_def]; ring
        · rw [hl0, hl1]; field_simp [ne_of_gt hγ, ne_of_gt hδ0, ne_of_gt hD0]; ring
        · exact hl2
        · exact hl3

  
  have hBlockC : ∀ {N n : ℕ} (π : (Fin N → ℝ) →ₗ[ℝ] (Fin n → ℝ))
      (p q₀ q₁ q₂ : Fin n) (B₀ B₁ B₂ T₀ T₁ T₂ : Fin N) (posPar : Bool)
      (γ_B γ_T D₀ D₁ D₂ H : ℝ) (w : Fin n → ℝ),
      ({p, q₀, q₁, q₂} : Finset (Fin n)).card = 4 →
      0 < γ_B → 0 < γ_T → 0 < D₀ → 0 < D₁ → 0 < D₂ → 0 ≤ H → H ≤ 1 →
      π (Pi.single B₀ 1) = ((D₀ - γ_B) / D₀) • Pi.single p 1 + (γ_B / D₀) • Pi.single q₀ 1 →
      π (Pi.single B₁ 1) = ((D₁ - γ_B) / D₁) • Pi.single p 1 + (γ_B / D₁) • Pi.single q₁ 1 →
      π (Pi.single B₂ 1) = ((D₂ - γ_B) / D₂) • Pi.single p 1 + (γ_B / D₂) • Pi.single q₂ 1 →
      π (Pi.single T₀ 1) = ((D₀ - γ_T) / D₀) • Pi.single p 1 + (γ_T / D₀) • Pi.single q₀ 1 →
      π (Pi.single T₁ 1) = ((D₁ - γ_T) / D₁) • Pi.single p 1 + (γ_T / D₁) • Pi.single q₁ 1 →
      π (Pi.single T₂ 1) = ((D₂ - γ_T) / D₂) • Pi.single p 1 + (γ_T / D₂) • Pi.single q₂ 1 →
      w ∈ zhSimplexCarrier n {p, q₀, q₁, q₂} →
      D₀ * w q₀ + D₁ * w q₁ + D₂ * w q₂ = (1 - H) * γ_B + H * γ_T →
      ∃ tp ∈ kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar,
        ∃ z ∈ zhSimplexCarrier N (zhTetFinset tp), π z = w := by
    intro N n π p q₀ q₁ q₂ B₀ B₁ B₂ T₀ T₁ T₂ posPar γ_B γ_T D₀ D₁ D₂ H w
      h4 hγB hγT hD0 hD1 hD2 hH0 hH1 hB0 hB1 hB2 hT0 hT1 hT2 hw hEq
    let ρ₁ := D₁ * w q₁ / γ_T
    let ρ₂ := D₂ * w q₂ / γ_T
    have hρ1_nn : 0 ≤ ρ₁ := div_nonneg (mul_nonneg hD1.le (hw.1 q₁)) hγT.le
    have hρ2_nn : 0 ≤ ρ₂ := div_nonneg (mul_nonneg hD2.le (hw.1 q₂)) hγT.le
    rcases le_total H ρ₂ with h1 | h1
    · refine ⟨kstOrientFix (B₀, B₁, B₂, T₂) posPar, by simp [kstPrism3], ?_⟩
      rw [hOrientFinset]
      obtain ⟨lam₀, hl0⟩ : ∃ x : ℝ, x = D₀ * w q₀ / γ_B := ⟨_, rfl⟩
      obtain ⟨lam₁, hl1⟩ : ∃ x : ℝ, x = D₁ * w q₁ / γ_B := ⟨_, rfl⟩
      obtain ⟨lam₂, hl2⟩ : ∃ x : ℝ, x = (D₂ * w q₂ - γ_T * H) / γ_B := ⟨_, rfl⟩
      obtain ⟨lam₃, hl3⟩ : ∃ x : ℝ, x = H := ⟨_, rfl⟩
      have hnum2_nn : 0 ≤ D₂ * w q₂ - γ_T * H := by
        have hm := mul_le_mul_of_nonneg_left h1 hγT.le
        dsimp only [ρ₂] at hm
        rw [mul_div_cancel₀ _ (ne_of_gt hγT)] at hm
        linarith
      refine hMasterWitness π B₀ B₁ B₂ T₂ lam₀ lam₁ lam₂ lam₃
        (lam₀ * ((D₀ - γ_B) / D₀) + lam₁ * ((D₁ - γ_B) / D₁) +
          lam₂ * ((D₂ - γ_B) / D₂) + lam₃ * ((D₂ - γ_T) / D₂))
        (lam₀ * (γ_B / D₀)) (lam₁ * (γ_B / D₁))
        (lam₂ * (γ_B / D₂) + lam₃ * (γ_T / D₂))
        h4 hw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [hl0]; exact div_nonneg (mul_nonneg hD0.le (hw.1 q₀)) hγB.le
      · rw [hl1]; exact div_nonneg (mul_nonneg hD1.le (hw.1 q₁)) hγB.le
      · rw [hl2]; exact div_nonneg hnum2_nn hγB.le
      · rw [hl3]; exact hH0
      · rw [hl0, hl1, hl2, hl3]; field_simp [ne_of_gt hγB]; linarith
      · rw [hB0, hB1, hB2, hT2]
        ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      · field_simp [ne_of_gt hD0, ne_of_gt hD1, ne_of_gt hD2]; ring
      · rw [hl0]; field_simp [ne_of_gt hγB, ne_of_gt hD0]
      · rw [hl1]; field_simp [ne_of_gt hγB, ne_of_gt hD1]
      · rw [hl2, hl3]; field_simp [ne_of_gt hγB, ne_of_gt hD2]; ring
    · rcases le_total H (ρ₁ + ρ₂) with h2 | h2
      · refine ⟨kstOrientFix (B₀, B₁, T₂, T₁) posPar, by simp [kstPrism3], ?_⟩
        rw [hOrientFinset]
        obtain ⟨lam₀, hl0⟩ : ∃ x : ℝ, x = D₀ * w q₀ / γ_B := ⟨_, rfl⟩
        obtain ⟨lam₁, hl1⟩ : ∃ x : ℝ, x = (D₁ * w q₁ + D₂ * w q₂ - γ_T * H) / γ_B := ⟨_, rfl⟩
        obtain ⟨lam₂, hl2⟩ : ∃ x : ℝ, x = ρ₂ := ⟨_, rfl⟩
        obtain ⟨lam₃, hl3⟩ : ∃ x : ℝ, x = H - ρ₂ := ⟨_, rfl⟩
        have hnum1_nn : 0 ≤ D₁ * w q₁ + D₂ * w q₂ - γ_T * H := by
          have hm := mul_le_mul_of_nonneg_left h2 hγT.le
          have hsum_ρ : γ_T * (ρ₁ + ρ₂) = D₁ * w q₁ + D₂ * w q₂ := by
            dsimp only [ρ₁, ρ₂]; field_simp [ne_of_gt hγT]
          linarith
        refine hMasterWitness π B₀ B₁ T₂ T₁ lam₀ lam₁ lam₂ lam₃
          (lam₀ * ((D₀ - γ_B) / D₀) + lam₁ * ((D₁ - γ_B) / D₁) +
            lam₂ * ((D₂ - γ_T) / D₂) + lam₃ * ((D₁ - γ_T) / D₁))
          (lam₀ * (γ_B / D₀))
          (lam₁ * (γ_B / D₁) + lam₃ * (γ_T / D₁))
          (lam₂ * (γ_T / D₂))
          h4 hw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · rw [hl0]; exact div_nonneg (mul_nonneg hD0.le (hw.1 q₀)) hγB.le
        · rw [hl1]; exact div_nonneg hnum1_nn hγB.le
        · rw [hl2]; exact hρ2_nn
        · rw [hl3]; linarith
        · rw [hl0, hl1, hl2, hl3]; field_simp [ne_of_gt hγB]; linarith
        · rw [hB0, hB1, hT2, hT1]
          ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        · field_simp [ne_of_gt hD0, ne_of_gt hD1, ne_of_gt hD2]; ring
        · rw [hl0]; field_simp [ne_of_gt hγB, ne_of_gt hD0]
        · rw [hl1, hl3]; dsimp only [ρ₂]
          field_simp [ne_of_gt hγB, ne_of_gt hγT, ne_of_gt hD1]; ring
        · rw [hl2]; dsimp only [ρ₂]; field_simp [ne_of_gt hγT, ne_of_gt hD2]
      · refine ⟨kstOrientFix (B₀, T₀, T₁, T₂) posPar, by simp [kstPrism3], ?_⟩
        rw [hOrientFinset]
        obtain ⟨lam₀, hl0⟩ : ∃ x : ℝ, x = 1 - H := ⟨_, rfl⟩
        obtain ⟨lam₁, hl1⟩ : ∃ x : ℝ, x = H - ρ₁ - ρ₂ := ⟨_, rfl⟩
        obtain ⟨lam₂, hl2⟩ : ∃ x : ℝ, x = ρ₁ := ⟨_, rfl⟩
        obtain ⟨lam₃, hl3⟩ : ∃ x : ℝ, x = ρ₂ := ⟨_, rfl⟩
        refine hMasterWitness π B₀ T₀ T₁ T₂ lam₀ lam₁ lam₂ lam₃
          (lam₀ * ((D₀ - γ_B) / D₀) + lam₁ * ((D₀ - γ_T) / D₀) +
            lam₂ * ((D₁ - γ_T) / D₁) + lam₃ * ((D₂ - γ_T) / D₂))
          (lam₀ * (γ_B / D₀) + lam₁ * (γ_T / D₀))
          (lam₂ * (γ_T / D₁)) (lam₃ * (γ_T / D₂))
          h4 hw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · rw [hl0]; linarith
        · rw [hl1]; linarith
        · rw [hl2]; exact hρ1_nn
        · rw [hl3]; exact hρ2_nn
        · rw [hl0, hl1, hl2, hl3]; ring
        · rw [hB0, hT0, hT1, hT2]
          ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        · field_simp [ne_of_gt hD0, ne_of_gt hD1, ne_of_gt hD2]; ring
        · rw [hl0, hl1]; dsimp only [ρ₁, ρ₂]
          field_simp [ne_of_gt hγT, ne_of_gt hD0]; linarith [hEq]
        · rw [hl2]; dsimp only [ρ₁]; field_simp [ne_of_gt hγT, ne_of_gt hD1]
        · rw [hl3]; dsimp only [ρ₂]; field_simp [ne_of_gt hγT, ne_of_gt hD2]

  
  have hBlockD : ∀ {N n : ℕ} (π : (Fin N → ℝ) →ₗ[ℝ] (Fin n → ℝ))
      (p₀ p₁ q₀ q₁ : Fin n) (E₀₀ E₀₁ V₀ E₁₀ E₁₁ V₁ : Fin N) (posPar : Bool)
      (γ₀ γ₁ δ₀ δ₁ : ℝ) (w : Fin n → ℝ),
      ({p₀, p₁, q₀, q₁} : Finset (Fin n)).card = 4 →
      0 < γ₀ → 0 < γ₁ → 0 < δ₀ → 0 < δ₁ →
      π (Pi.single E₀₀ 1) = (δ₀ / (γ₀ + δ₀)) • Pi.single p₀ 1 + (γ₀ / (γ₀ + δ₀)) • Pi.single q₀ 1 →
      π (Pi.single E₀₁ 1) = (δ₁ / (γ₀ + δ₁)) • Pi.single p₀ 1 + (γ₀ / (γ₀ + δ₁)) • Pi.single q₁ 1 →
      π (Pi.single E₁₀ 1) = (δ₀ / (γ₁ + δ₀)) • Pi.single p₁ 1 + (γ₁ / (γ₁ + δ₀)) • Pi.single q₀ 1 →
      π (Pi.single E₁₁ 1) = (δ₁ / (γ₁ + δ₁)) • Pi.single p₁ 1 + (γ₁ / (γ₁ + δ₁)) • Pi.single q₁ 1 →
      π (Pi.single V₀ 1) = Pi.single p₀ 1 →
      π (Pi.single V₁ 1) = Pi.single p₁ 1 →
      w ∈ zhSimplexCarrier n {p₀, p₁, q₀, q₁} →
      δ₀ * w q₀ + δ₁ * w q₁ ≤ γ₀ * w p₀ + γ₁ * w p₁ →
      ∃ tp ∈ kstPrism3 (E₀₀, E₀₁, V₀) (E₁₀, E₁₁, V₁) posPar,
        ∃ z ∈ zhSimplexCarrier N (zhTetFinset tp), π z = w := by
    intro N n π p₀ p₁ q₀ q₁ E₀₀ E₀₁ V₀ E₁₀ E₁₁ V₁ posPar γ₀ γ₁ δ₀ δ₁ w
      h4 hγ0 hγ1 hδ0 hδ1 hE00 hE01 hE10 hE11 hV0 hV1 hw hle
    have hw_sum := hCoarseSum4 h4 hw
    obtain ⟨D₀₀, hD00_def⟩ : ∃ x : ℝ, x = γ₀ + δ₀ := ⟨_, rfl⟩
    obtain ⟨D₀₁, hD01_def⟩ : ∃ x : ℝ, x = γ₀ + δ₁ := ⟨_, rfl⟩
    obtain ⟨D₁₀, hD10_def⟩ : ∃ x : ℝ, x = γ₁ + δ₀ := ⟨_, rfl⟩
    obtain ⟨D₁₁, hD11_def⟩ : ∃ x : ℝ, x = γ₁ + δ₁ := ⟨_, rfl⟩
    have hD00 : 0 < D₀₀ := by linarith
    have hD01 : 0 < D₀₁ := by linarith
    have hD10 : 0 < D₁₀ := by linarith
    have hD11 : 0 < D₁₁ := by linarith
    rw [← hD00_def] at hE00
    rw [← hD01_def] at hE01
    rw [← hD10_def] at hE10
    rw [← hD11_def] at hE11
    rcases le_total (δ₀ * w q₀ + δ₁ * w q₁) (γ₀ * w p₀) with h1 | h1
    · refine ⟨kstOrientFix (E₀₀, E₀₁, V₀, V₁) posPar, by simp [kstPrism3], ?_⟩
      rw [hOrientFinset]
      obtain ⟨lam₀, hl0⟩ : ∃ x : ℝ, x = D₀₀ * w q₀ / γ₀ := ⟨_, rfl⟩
      obtain ⟨lam₁, hl1⟩ : ∃ x : ℝ, x = D₀₁ * w q₁ / γ₀ := ⟨_, rfl⟩
      obtain ⟨lam₂, hl2⟩ : ∃ x : ℝ, x = (γ₀ * w p₀ - δ₀ * w q₀ - δ₁ * w q₁) / γ₀ := ⟨_, rfl⟩
      obtain ⟨lam₃, hl3⟩ : ∃ x : ℝ, x = w p₁ := ⟨_, rfl⟩
      refine hMasterWitness π E₀₀ E₀₁ V₀ V₁ lam₀ lam₁ lam₂ lam₃
        (lam₀ * (δ₀ / D₀₀) + lam₁ * (δ₁ / D₀₁) + lam₂)
        lam₃ (lam₀ * (γ₀ / D₀₀)) (lam₁ * (γ₀ / D₀₁))
        h4 hw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [hl0]; exact div_nonneg (mul_nonneg hD00.le (hw.1 q₀)) hγ0.le
      · rw [hl1]; exact div_nonneg (mul_nonneg hD01.le (hw.1 q₁)) hγ0.le
      · rw [hl2]; exact div_nonneg (by linarith) hγ0.le
      · rw [hl3]; exact hw.1 p₁
      · rw [hl0, hl1, hl2, hl3, ← hw_sum]
        field_simp [ne_of_gt hγ0]; simp only [hD00_def, hD01_def]; ring
      · rw [hE00, hE01, hV0, hV1]
        ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      · field_simp [ne_of_gt hD00, ne_of_gt hD01]; simp only [hD00_def, hD01_def]; ring
      · exact hl3
      · rw [hl0]; field_simp [ne_of_gt hγ0, ne_of_gt hD00]
      · rw [hl1]; field_simp [ne_of_gt hγ0, ne_of_gt hD01]
    · rcases le_total (δ₀ * w q₀) (γ₀ * w p₀) with h2 | h2
      · refine ⟨kstOrientFix (E₀₀, E₀₁, V₁, E₁₁) posPar, by simp [kstPrism3], ?_⟩
        rw [hOrientFinset]
        obtain ⟨lam₀, hl0⟩ : ∃ x : ℝ, x = D₀₀ * w q₀ / γ₀ := ⟨_, rfl⟩
        obtain ⟨lam₁, hl1⟩ : ∃ x : ℝ, x = D₀₁ * (γ₀ * w p₀ - δ₀ * w q₀) / (γ₀ * δ₁) := ⟨_, rfl⟩
        obtain ⟨lam₂, hl2⟩ : ∃ x : ℝ, x = (γ₀ * w p₀ + γ₁ * w p₁ - δ₀ * w q₀ - δ₁ * w q₁) / γ₁ := ⟨_, rfl⟩
        obtain ⟨lam₃, hl3⟩ : ∃ x : ℝ, x = D₁₁ * (δ₀ * w q₀ + δ₁ * w q₁ - γ₀ * w p₀) / (γ₁ * δ₁) := ⟨_, rfl⟩
        refine hMasterWitness π E₀₀ E₀₁ V₁ E₁₁ lam₀ lam₁ lam₂ lam₃
          (lam₀ * (δ₀ / D₀₀) + lam₁ * (δ₁ / D₀₁))
          (lam₂ + lam₃ * (δ₁ / D₁₁))
          (lam₀ * (γ₀ / D₀₀))
          (lam₁ * (γ₀ / D₀₁) + lam₃ * (γ₁ / D₁₁))
          h4 hw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · rw [hl0]; exact div_nonneg (mul_nonneg hD00.le (hw.1 q₀)) hγ0.le
        · rw [hl1]; exact div_nonneg (mul_nonneg hD01.le (by linarith)) (mul_pos hγ0 hδ1).le
        · rw [hl2]; exact div_nonneg (by linarith) hγ1.le
        · rw [hl3]; exact div_nonneg (mul_nonneg hD11.le (by linarith)) (mul_pos hγ1 hδ1).le
        · rw [hl0, hl1, hl2, hl3, ← hw_sum]
          field_simp [ne_of_gt hγ0, ne_of_gt hγ1, ne_of_gt hδ1]
          simp only [hD00_def, hD01_def, hD11_def]; ring
        · rw [hE00, hE01, hV1, hE11]
          ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        · field_simp [ne_of_gt hD00, ne_of_gt hD01, ne_of_gt hD11]
          simp only [hD00_def, hD01_def, hD11_def]; ring
        · rw [hl2, hl3]; field_simp [ne_of_gt hγ1, ne_of_gt hδ1, ne_of_gt hD11]; ring
        · rw [hl0]; field_simp [ne_of_gt hγ0, ne_of_gt hD00]
        · rw [hl1, hl3]
          field_simp [ne_of_gt hγ0, ne_of_gt hγ1, ne_of_gt hδ1, ne_of_gt hD01, ne_of_gt hD11]
          ring
      · refine ⟨kstOrientFix (E₀₀, E₁₀, E₁₁, V₁) posPar, by simp [kstPrism3], ?_⟩
        rw [hOrientFinset]
        obtain ⟨lam₀, hl0⟩ : ∃ x : ℝ, x = D₀₀ * w p₀ / δ₀ := ⟨_, rfl⟩
        obtain ⟨lam₁, hl1⟩ : ∃ x : ℝ, x = D₁₀ * (δ₀ * w q₀ - γ₀ * w p₀) / (γ₁ * δ₀) := ⟨_, rfl⟩
        obtain ⟨lam₂, hl2⟩ : ∃ x : ℝ, x = D₁₁ * w q₁ / γ₁ := ⟨_, rfl⟩
        obtain ⟨lam₃, hl3⟩ : ∃ x : ℝ, x = (γ₀ * w p₀ + γ₁ * w p₁ - δ₀ * w q₀ - δ₁ * w q₁) / γ₁ := ⟨_, rfl⟩
        refine hMasterWitness π E₀₀ E₁₀ E₁₁ V₁ lam₀ lam₁ lam₂ lam₃
          (lam₀ * (δ₀ / D₀₀))
          (lam₁ * (δ₀ / D₁₀) + lam₂ * (δ₁ / D₁₁) + lam₃)
          (lam₀ * (γ₀ / D₀₀) + lam₁ * (γ₁ / D₁₀))
          (lam₂ * (γ₁ / D₁₁))
          h4 hw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · rw [hl0]; exact div_nonneg (mul_nonneg hD00.le (hw.1 p₀)) hδ0.le
        · rw [hl1]; exact div_nonneg (mul_nonneg hD10.le (by linarith)) (mul_pos hγ1 hδ0).le
        · rw [hl2]; exact div_nonneg (mul_nonneg hD11.le (hw.1 q₁)) hγ1.le
        · rw [hl3]; exact div_nonneg (by linarith) hγ1.le
        · rw [hl0, hl1, hl2, hl3, ← hw_sum]
          field_simp [ne_of_gt hγ1, ne_of_gt hδ0]
          simp only [hD00_def, hD10_def, hD11_def]; ring
        · rw [hE00, hE10, hE11, hV1]
          ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        · field_simp [ne_of_gt hD00, ne_of_gt hD10, ne_of_gt hD11]
          simp only [hD00_def, hD10_def, hD11_def]; ring
        · rw [hl1, hl2, hl3]
          field_simp [ne_of_gt hγ1, ne_of_gt hδ0, ne_of_gt hD10, ne_of_gt hD11]; ring
        · rw [hl0, hl1]
          field_simp [ne_of_gt hγ1, ne_of_gt hδ0, ne_of_gt hD00, ne_of_gt hD10]; ring
        · rw [hl2]; field_simp [ne_of_gt hγ1, ne_of_gt hD11]

  
  have hTwoTwoSlab : ∀ {N n : ℕ} (π : (Fin N → ℝ) →ₗ[ℝ] (Fin n → ℝ))
      (a₀ a₁ b₀ b₁ : Fin n) (v00_0 v01_0 v10_0 v11_0 v00_1 v01_1 v10_1 v11_1 : Fin N)
      (posPar : Bool) (u_a0 u_a1 u_b0 u_b1 c_m ε_star : ℝ) (w : Fin n → ℝ),
      ({a₀, a₁, b₀, b₁} : Finset (Fin n)).card = 4 →
      0 < ε_star →
      u_a0 < c_m → u_a1 < c_m → c_m + ε_star < u_b0 → c_m + ε_star < u_b1 →
      π (Pi.single v00_0 1) =
        ((u_b0 - c_m) / (u_b0 - u_a0)) • Pi.single a₀ 1 +
          ((c_m - u_a0) / (u_b0 - u_a0)) • Pi.single b₀ 1 →
      π (Pi.single v01_0 1) =
        ((u_b1 - c_m) / (u_b1 - u_a0)) • Pi.single a₀ 1 +
          ((c_m - u_a0) / (u_b1 - u_a0)) • Pi.single b₁ 1 →
      π (Pi.single v10_0 1) =
        ((u_b0 - c_m) / (u_b0 - u_a1)) • Pi.single a₁ 1 +
          ((c_m - u_a1) / (u_b0 - u_a1)) • Pi.single b₀ 1 →
      π (Pi.single v11_0 1) =
        ((u_b1 - c_m) / (u_b1 - u_a1)) • Pi.single a₁ 1 +
          ((c_m - u_a1) / (u_b1 - u_a1)) • Pi.single b₁ 1 →
      π (Pi.single v00_1 1) =
        ((u_b0 - (c_m + ε_star)) / (u_b0 - u_a0)) • Pi.single a₀ 1 +
          (((c_m + ε_star) - u_a0) / (u_b0 - u_a0)) • Pi.single b₀ 1 →
      π (Pi.single v01_1 1) =
        ((u_b1 - (c_m + ε_star)) / (u_b1 - u_a0)) • Pi.single a₀ 1 +
          (((c_m + ε_star) - u_a0) / (u_b1 - u_a0)) • Pi.single b₁ 1 →
      π (Pi.single v10_1 1) =
        ((u_b0 - (c_m + ε_star)) / (u_b0 - u_a1)) • Pi.single a₁ 1 +
          (((c_m + ε_star) - u_a1) / (u_b0 - u_a1)) • Pi.single b₀ 1 →
      π (Pi.single v11_1 1) =
        ((u_b1 - (c_m + ε_star)) / (u_b1 - u_a1)) • Pi.single a₁ 1 +
          (((c_m + ε_star) - u_a1) / (u_b1 - u_a1)) • Pi.single b₁ 1 →
      w ∈ zhSimplexCarrier n {a₀, a₁, b₀, b₁} →
      c_m ≤ u_a0 * w a₀ + u_a1 * w a₁ + u_b0 * w b₀ + u_b1 * w b₁ →
      u_a0 * w a₀ + u_a1 * w a₁ + u_b0 * w b₀ + u_b1 * w b₁ ≤ c_m + ε_star →
      ∃ tp ∈ kstPrism3 (v00_0, v01_0, v11_0) (v00_1, v01_1, v11_1) posPar ++
             kstPrism3 (v00_0, v10_0, v11_0) (v00_1, v10_1, v11_1) (!posPar),
        ∃ z ∈ zhSimplexCarrier N (zhTetFinset tp), π z = w := by
    intro N n π a₀ a₁ b₀ b₁ v00_0 v01_0 v10_0 v11_0 v00_1 v01_1 v10_1 v11_1
      posPar u_a0 u_a1 u_b0 u_b1 c_m ε_star w
      h4 hε hua0 hua1 hub0 hub1
      hv00_0 hv01_0 hv10_0 hv11_0 hv00_1 hv01_1 hv10_1 hv11_1
      hw hc_lo hc_hi
    have hw_sum := hCoarseSum4 h4 hw
    obtain ⟨α₀, hα0_def⟩ : ∃ x : ℝ, x = c_m - u_a0 := ⟨_, rfl⟩
    obtain ⟨α₁, hα1_def⟩ : ∃ x : ℝ, x = c_m - u_a1 := ⟨_, rfl⟩
    obtain ⟨α'₀, hα'0_def⟩ : ∃ x : ℝ, x = (c_m + ε_star) - u_a0 := ⟨_, rfl⟩
    obtain ⟨α'₁, hα'1_def⟩ : ∃ x : ℝ, x = (c_m + ε_star) - u_a1 := ⟨_, rfl⟩
    obtain ⟨β₀, hβ0_def⟩ : ∃ x : ℝ, x = u_b0 - c_m := ⟨_, rfl⟩
    obtain ⟨β₁, hβ1_def⟩ : ∃ x : ℝ, x = u_b1 - c_m := ⟨_, rfl⟩
    obtain ⟨β'₀, hβ'0_def⟩ : ∃ x : ℝ, x = u_b0 - (c_m + ε_star) := ⟨_, rfl⟩
    obtain ⟨β'₁, hβ'1_def⟩ : ∃ x : ℝ, x = u_b1 - (c_m + ε_star) := ⟨_, rfl⟩
    obtain ⟨D₀₀, hD00_def⟩ : ∃ x : ℝ, x = u_b0 - u_a0 := ⟨_, rfl⟩
    obtain ⟨D₀₁, hD01_def⟩ : ∃ x : ℝ, x = u_b1 - u_a0 := ⟨_, rfl⟩
    obtain ⟨D₁₀, hD10_def⟩ : ∃ x : ℝ, x = u_b0 - u_a1 := ⟨_, rfl⟩
    obtain ⟨D₁₁, hD11_def⟩ : ∃ x : ℝ, x = u_b1 - u_a1 := ⟨_, rfl⟩
    have hα0 : 0 < α₀ := by linarith
    have hα1 : 0 < α₁ := by linarith
    have hα'0 : 0 < α'₀ := by linarith
    have hα'1 : 0 < α'₁ := by linarith
    have hβ0 : 0 < β₀ := by linarith
    have hβ1 : 0 < β₁ := by linarith
    have hβ'0 : 0 < β'₀ := by linarith
    have hβ'1 : 0 < β'₁ := by linarith
    have hD00 : 0 < D₀₀ := by linarith
    have hD01 : 0 < D₀₁ := by linarith
    have hD10 : 0 < D₁₀ := by linarith
    have hD11 : 0 < D₁₁ := by linarith
    have hα'0_eq : α'₀ = α₀ + ε_star := by linarith
    have hα'1_eq : α'₁ = α₁ + ε_star := by linarith
    have hβ'0_eq : β'₀ = β₀ - ε_star := by linarith
    have hβ'1_eq : β'₁ = β₁ - ε_star := by linarith
    have hD00_eq : D₀₀ = α₀ + β₀ := by linarith
    have hD01_eq : D₀₁ = α₀ + β₁ := by linarith
    have hD10_eq : D₁₀ = α₁ + β₀ := by linarith
    have hD11_eq : D₁₁ = α₁ + β₁ := by linarith
    rw [← hβ0_def, ← hα0_def, ← hD00_def] at hv00_0
    rw [← hβ1_def, ← hα0_def, ← hD01_def] at hv01_0
    rw [← hβ0_def, ← hα1_def, ← hD10_def] at hv10_0
    rw [← hβ1_def, ← hα1_def, ← hD11_def] at hv11_0
    rw [← hβ'0_def, ← hα'0_def, ← hD00_def] at hv00_1
    rw [← hβ'1_def, ← hα'0_def, ← hD01_def] at hv01_1
    rw [← hβ'0_def, ← hα'1_def, ← hD10_def] at hv10_1
    rw [← hβ'1_def, ← hα'1_def, ← hD11_def] at hv11_1
    let H_m := (-α₀ * w a₀ - α₁ * w a₁ + β₀ * w b₀ + β₁ * w b₁) / ε_star
    let H'_m := (α'₀ * w a₀ + α'₁ * w a₁ - β'₀ * w b₀ - β'₁ * w b₁) / ε_star
    have hHm_nn : 0 ≤ H_m := by
      refine div_nonneg ?_ hε.le
      have hrew : -α₀ * w a₀ - α₁ * w a₁ + β₀ * w b₀ + β₁ * w b₁ =
          (u_a0 * w a₀ + u_a1 * w a₁ + u_b0 * w b₀ + u_b1 * w b₁) -
            c_m * (w a₀ + w a₁ + w b₀ + w b₁) := by
        rw [hα0_def, hα1_def, hβ0_def, hβ1_def]; ring
      rw [hrew, hw_sum, mul_one]
      linarith
    have hH'm_nn : 0 ≤ H'_m := by
      refine div_nonneg ?_ hε.le
      have hrew : α'₀ * w a₀ + α'₁ * w a₁ - β'₀ * w b₀ - β'₁ * w b₁ =
          (c_m + ε_star) * (w a₀ + w a₁ + w b₀ + w b₁) -
            (u_a0 * w a₀ + u_a1 * w a₁ + u_b0 * w b₀ + u_b1 * w b₁) := by
        rw [hα'0_def, hα'1_def, hβ'0_def, hβ'1_def]; ring
      rw [hrew, hw_sum, mul_one]
      linarith
    let L₁ := α₀ * w a₀ - β₀ * w b₀
    let L₂ := α'₁ * w a₁ - β'₁ * w b₁
    let F₁ := β'₁ * L₁ + β₁ * L₂
    let F₂ := α'₀ * L₁ + α₀ * L₂
    let F₅ := α'₁ * L₁ + α₁ * L₂
    let F₄ := β'₀ * L₁ + β₀ * L₂
    have hSector3 : F₂ ≤ 0 → L₂ ≤ 0 →
        ∃ tp ∈ kstPrism3 (v00_0, v01_0, v11_0) (v00_1, v01_1, v11_1) posPar ++
               kstPrism3 (v00_0, v10_0, v11_0) (v00_1, v10_1, v11_1) (!posPar),
          ∃ z ∈ zhSimplexCarrier N (zhTetFinset tp), π z = w := by
      intro hF2_le hL2_le
      refine ⟨kstOrientFix (v00_0, v00_1, v01_1, v11_1) posPar, by simp [kstPrism3], ?_⟩
      rw [hOrientFinset]
      obtain ⟨lam₀, hl0⟩ : ∃ x : ℝ, x = H'_m := ⟨_, rfl⟩
      obtain ⟨lam₁, hl1⟩ : ∃ x : ℝ, x = (-F₂) / (α'₀ * ε_star) := ⟨_, rfl⟩
      obtain ⟨lam₂, hl2⟩ : ∃ x : ℝ, x = (-D₀₁ * L₂) / (α'₀ * β'₁) := ⟨_, rfl⟩
      obtain ⟨lam₃, hl3⟩ : ∃ x : ℝ, x = (D₁₁ * w a₁) / β'₁ := ⟨_, rfl⟩
      refine hMasterWitness π v00_0 v00_1 v01_1 v11_1 lam₀ lam₁ lam₂ lam₃
        (lam₀ * (β₀ / D₀₀) + lam₁ * (β'₀ / D₀₀) + lam₂ * (β'₁ / D₀₁))
        (lam₃ * (β'₁ / D₁₁))
        (lam₀ * (α₀ / D₀₀) + lam₁ * (α'₀ / D₀₀))
        (lam₂ * (α'₀ / D₀₁) + lam₃ * (α'₁ / D₁₁))
        h4 hw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [hl0]; exact hH'm_nn
      · rw [hl1]; exact div_nonneg (by linarith) (mul_pos hα'0 hε).le
      · rw [hl2]; exact div_nonneg (by nlinarith [hD01, hL2_le]) (mul_pos hα'0 hβ'1).le
      · rw [hl3]; exact div_nonneg (mul_nonneg hD11.le (hw.1 a₁)) hβ'1.le
      · rw [hl0, hl1, hl2, hl3, ← hw_sum]
        dsimp only [H'_m, F₂, L₁, L₂]
        field_simp [ne_of_gt hε, ne_of_gt hα'0, ne_of_gt hβ'1]
        (try rw [hα'0_eq]); (try rw [hα'1_eq]); (try rw [hβ'0_eq]); (try rw [hβ'1_eq]); (try rw [hD00_eq]); (try rw [hD01_eq]); (try rw [hD10_eq]); (try rw [hD11_eq]); ring
      · rw [hv00_0, hv00_1, hv01_1, hv11_1]
        ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      · field_simp [ne_of_gt hD00, ne_of_gt hD01, ne_of_gt hD11]
        (try rw [hα'0_eq]); (try rw [hα'1_eq]); (try rw [hβ'0_eq]); (try rw [hβ'1_eq]); (try rw [hD00_eq]); (try rw [hD01_eq]); (try rw [hD10_eq]); (try rw [hD11_eq]); ring
      · rw [hl3]; field_simp [ne_of_gt hβ'1, ne_of_gt hD11]
      · rw [hl0, hl1]; dsimp only [H'_m, F₂, L₁, L₂]
        field_simp [ne_of_gt hε, ne_of_gt hα'0, ne_of_gt hD00]
        (try rw [hα'0_eq]); (try rw [hα'1_eq]); (try rw [hβ'0_eq]); (try rw [hβ'1_eq]); (try rw [hD00_eq]); (try rw [hD01_eq]); (try rw [hD10_eq]); (try rw [hD11_eq]); ring
      · rw [hl2, hl3]; dsimp only [L₂]
        field_simp [ne_of_gt hα'0, ne_of_gt hβ'1, ne_of_gt hD01, ne_of_gt hD11]; ring
    rcases le_total 0 L₁ with hL1 | hL1
    · rcases le_total 0 F₁ with hF1 | hF1
      · 
        refine ⟨kstOrientFix (v00_0, v01_0, v11_0, v11_1) posPar, by simp [kstPrism3], ?_⟩
        rw [hOrientFinset]
        obtain ⟨lam₀, hl0⟩ : ∃ x : ℝ, x = (D₀₀ * w b₀) / α₀ := ⟨_, rfl⟩
        obtain ⟨lam₁, hl1⟩ : ∃ x : ℝ, x = (D₀₁ * L₁) / (α₀ * β₁) := ⟨_, rfl⟩
        obtain ⟨lam₂, hl2⟩ : ∃ x : ℝ, x = F₁ / (β₁ * ε_star) := ⟨_, rfl⟩
        obtain ⟨lam₃, hl3⟩ : ∃ x : ℝ, x = H_m := ⟨_, rfl⟩
        refine hMasterWitness π v00_0 v01_0 v11_0 v11_1 lam₀ lam₁ lam₂ lam₃
          (lam₀ * (β₀ / D₀₀) + lam₁ * (β₁ / D₀₁))
          (lam₂ * (β₁ / D₁₁) + lam₃ * (β'₁ / D₁₁))
          (lam₀ * (α₀ / D₀₀))
          (lam₁ * (α₀ / D₀₁) + lam₂ * (α₁ / D₁₁) + lam₃ * (α'₁ / D₁₁))
          h4 hw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · rw [hl0]; exact div_nonneg (mul_nonneg hD00.le (hw.1 b₀)) hα0.le
        · rw [hl1]; exact div_nonneg (mul_nonneg hD01.le hL1) (mul_pos hα0 hβ1).le
        · rw [hl2]; exact div_nonneg hF1 (mul_pos hβ1 hε).le
        · rw [hl3]; exact hHm_nn
        · rw [hl0, hl1, hl2, hl3, ← hw_sum]
          dsimp only [H_m, F₁, L₁, L₂]
          field_simp [ne_of_gt hα0, ne_of_gt hβ1, ne_of_gt hε]
          (try rw [hα'0_eq]); (try rw [hα'1_eq]); (try rw [hβ'0_eq]); (try rw [hβ'1_eq]); (try rw [hD00_eq]); (try rw [hD01_eq]); (try rw [hD10_eq]); (try rw [hD11_eq]); ring
        · rw [hv00_0, hv01_0, hv11_0, hv11_1]
          ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        · field_simp [ne_of_gt hD00, ne_of_gt hD01, ne_of_gt hD11]
          (try rw [hα'0_eq]); (try rw [hα'1_eq]); (try rw [hβ'0_eq]); (try rw [hβ'1_eq]); (try rw [hD00_eq]); (try rw [hD01_eq]); (try rw [hD10_eq]); (try rw [hD11_eq]); ring
        · rw [hl2, hl3]; dsimp only [H_m, F₁, L₁, L₂]
          field_simp [ne_of_gt hβ1, ne_of_gt hε, ne_of_gt hD11]
          (try rw [hα'0_eq]); (try rw [hα'1_eq]); (try rw [hβ'0_eq]); (try rw [hβ'1_eq]); (try rw [hD00_eq]); (try rw [hD01_eq]); (try rw [hD10_eq]); (try rw [hD11_eq]); ring
        · rw [hl0]; field_simp [ne_of_gt hα0, ne_of_gt hD00]
        · rw [hl1, hl2, hl3]; dsimp only [H_m, F₁, L₁, L₂]
          field_simp [ne_of_gt hα0, ne_of_gt hβ1, ne_of_gt hε, ne_of_gt hD01, ne_of_gt hD11]
          (try rw [hα'0_eq]); (try rw [hα'1_eq]); (try rw [hβ'0_eq]); (try rw [hβ'1_eq]); (try rw [hD00_eq]); (try rw [hD01_eq]); (try rw [hD10_eq]); (try rw [hD11_eq]); ring
      · rcases le_total 0 F₂ with hF2 | hF2
        · 
          refine ⟨kstOrientFix (v00_0, v01_0, v11_1, v01_1) posPar, by simp [kstPrism3], ?_⟩
          rw [hOrientFinset]
          obtain ⟨lam₀, hl0⟩ : ∃ x : ℝ, x = (D₀₀ * w b₀) / α₀ := ⟨_, rfl⟩
          obtain ⟨lam₁, hl1⟩ : ∃ x : ℝ, x = F₂ / (α₀ * ε_star) := ⟨_, rfl⟩
          obtain ⟨lam₂, hl2⟩ : ∃ x : ℝ, x = (D₁₁ * w a₁) / β'₁ := ⟨_, rfl⟩
          obtain ⟨lam₃, hl3⟩ : ∃ x : ℝ, x = (-F₁) / (β'₁ * ε_star) := ⟨_, rfl⟩
          refine hMasterWitness π v00_0 v01_0 v11_1 v01_1 lam₀ lam₁ lam₂ lam₃
            (lam₀ * (β₀ / D₀₀) + lam₁ * (β₁ / D₀₁) + lam₃ * (β'₁ / D₀₁))
            (lam₂ * (β'₁ / D₁₁))
            (lam₀ * (α₀ / D₀₀))
            (lam₁ * (α₀ / D₀₁) + lam₂ * (α'₁ / D₁₁) + lam₃ * (α'₀ / D₀₁))
            h4 hw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · rw [hl0]; exact div_nonneg (mul_nonneg hD00.le (hw.1 b₀)) hα0.le
          · rw [hl1]; exact div_nonneg hF2 (mul_pos hα0 hε).le
          · rw [hl2]; exact div_nonneg (mul_nonneg hD11.le (hw.1 a₁)) hβ'1.le
          · rw [hl3]; exact div_nonneg (by linarith) (mul_pos hβ'1 hε).le
          · rw [hl0, hl1, hl2, hl3, ← hw_sum]
            dsimp only [F₁, F₂, L₁, L₂]
            field_simp [ne_of_gt hα0, ne_of_gt hβ'1, ne_of_gt hε]
            (try rw [hα'0_eq]); (try rw [hα'1_eq]); (try rw [hβ'0_eq]); (try rw [hβ'1_eq]); (try rw [hD00_eq]); (try rw [hD01_eq]); (try rw [hD10_eq]); (try rw [hD11_eq]); ring
          · rw [hv00_0, hv01_0, hv11_1, hv01_1]
            ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          · field_simp [ne_of_gt hD00, ne_of_gt hD01, ne_of_gt hD11]
            (try rw [hα'0_eq]); (try rw [hα'1_eq]); (try rw [hβ'0_eq]); (try rw [hβ'1_eq]); (try rw [hD00_eq]); (try rw [hD01_eq]); (try rw [hD10_eq]); (try rw [hD11_eq]); ring
          · rw [hl2]; field_simp [ne_of_gt hβ'1, ne_of_gt hD11]
          · rw [hl0]; field_simp [ne_of_gt hα0, ne_of_gt hD00]
          · rw [hl1, hl2, hl3]; dsimp only [F₁, F₂, L₁, L₂]
            field_simp [ne_of_gt hα0, ne_of_gt hβ'1, ne_of_gt hε, ne_of_gt hD01, ne_of_gt hD11]
            (try rw [hα'0_eq]); (try rw [hα'1_eq]); (try rw [hβ'0_eq]); (try rw [hβ'1_eq]); (try rw [hD00_eq]); (try rw [hD01_eq]); (try rw [hD10_eq]); (try rw [hD11_eq]); ring
        · 
          have hL2_le : L₂ ≤ 0 := by
            have hmul : α₀ * L₂ ≤ 0 := by dsimp only [F₂] at hF2; nlinarith [hα'0, hL1, hF2]
            nlinarith [hα0, hmul]
          exact hSector3 hF2 hL2_le
    · rcases le_total L₂ 0 with hL2 | hL2
      · 
        have hF2_le : F₂ ≤ 0 := by dsimp only [F₂]; nlinarith [hα'0, hα0, hL1, hL2]
        exact hSector3 hF2_le hL2
      · rcases le_total 0 F₅ with hF5 | hF5
        · 
          refine ⟨kstOrientFix (v00_0, v10_0, v11_0, v11_1) (!posPar), by simp [kstPrism3], ?_⟩
          rw [hOrientFinset]
          obtain ⟨lam₀, hl0⟩ : ∃ x : ℝ, x = (D₀₀ * w a₀) / β₀ := ⟨_, rfl⟩
          obtain ⟨lam₁, hl1⟩ : ∃ x : ℝ, x = (-D₁₀ * L₁) / (α₁ * β₀) := ⟨_, rfl⟩
          obtain ⟨lam₂, hl2⟩ : ∃ x : ℝ, x = F₅ / (α₁ * ε_star) := ⟨_, rfl⟩
          obtain ⟨lam₃, hl3⟩ : ∃ x : ℝ, x = H_m := ⟨_, rfl⟩
          refine hMasterWitness π v00_0 v10_0 v11_0 v11_1 lam₀ lam₁ lam₂ lam₃
            (lam₀ * (β₀ / D₀₀))
            (lam₁ * (β₀ / D₁₀) + lam₂ * (β₁ / D₁₁) + lam₃ * (β'₁ / D₁₁))
            (lam₀ * (α₀ / D₀₀) + lam₁ * (α₁ / D₁₀))
            (lam₂ * (α₁ / D₁₁) + lam₃ * (α'₁ / D₁₁))
            h4 hw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · rw [hl0]; exact div_nonneg (mul_nonneg hD00.le (hw.1 a₀)) hβ0.le
          · rw [hl1]; exact div_nonneg (by nlinarith [hD10, hL1]) (mul_pos hα1 hβ0).le
          · rw [hl2]; exact div_nonneg hF5 (mul_pos hα1 hε).le
          · rw [hl3]; exact hHm_nn
          · rw [hl0, hl1, hl2, hl3, ← hw_sum]
            dsimp only [H_m, F₅, L₁, L₂]
            field_simp [ne_of_gt hα1, ne_of_gt hβ0, ne_of_gt hε]
            (try rw [hα'0_eq]); (try rw [hα'1_eq]); (try rw [hβ'0_eq]); (try rw [hβ'1_eq]); (try rw [hD00_eq]); (try rw [hD01_eq]); (try rw [hD10_eq]); (try rw [hD11_eq]); ring
          · rw [hv00_0, hv10_0, hv11_0, hv11_1]
            ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          · field_simp [ne_of_gt hD00, ne_of_gt hD10, ne_of_gt hD11]
            (try rw [hα'0_eq]); (try rw [hα'1_eq]); (try rw [hβ'0_eq]); (try rw [hβ'1_eq]); (try rw [hD00_eq]); (try rw [hD01_eq]); (try rw [hD10_eq]); (try rw [hD11_eq]); ring
          · rw [hl1, hl2, hl3]; dsimp only [H_m, F₅, L₁, L₂]
            field_simp [ne_of_gt hα1, ne_of_gt hβ0, ne_of_gt hε, ne_of_gt hD10, ne_of_gt hD11]
            (try rw [hα'0_eq]); (try rw [hα'1_eq]); (try rw [hβ'0_eq]); (try rw [hβ'1_eq]); (try rw [hD00_eq]); (try rw [hD01_eq]); (try rw [hD10_eq]); (try rw [hD11_eq]); ring
          · rw [hl0, hl1]; dsimp only [L₁]
            field_simp [ne_of_gt hα1, ne_of_gt hβ0, ne_of_gt hD00, ne_of_gt hD10]; ring
          · rw [hl2, hl3]; dsimp only [H_m, F₅, L₁, L₂]
            field_simp [ne_of_gt hα1, ne_of_gt hε, ne_of_gt hD11]
            (try rw [hα'0_eq]); (try rw [hα'1_eq]); (try rw [hβ'0_eq]); (try rw [hβ'1_eq]); (try rw [hD00_eq]); (try rw [hD01_eq]); (try rw [hD10_eq]); (try rw [hD11_eq]); ring
        · rcases le_total 0 F₄ with hF4 | hF4
          · 
            refine ⟨kstOrientFix (v00_0, v10_0, v11_1, v10_1) (!posPar), by simp [kstPrism3], ?_⟩
            rw [hOrientFinset]
            obtain ⟨lam₀, hl0⟩ : ∃ x : ℝ, x = (D₀₀ * w a₀) / β₀ := ⟨_, rfl⟩
            obtain ⟨lam₁, hl1⟩ : ∃ x : ℝ, x = F₄ / (β₀ * ε_star) := ⟨_, rfl⟩
            obtain ⟨lam₂, hl2⟩ : ∃ x : ℝ, x = (D₁₁ * w b₁) / α'₁ := ⟨_, rfl⟩
            obtain ⟨lam₃, hl3⟩ : ∃ x : ℝ, x = (-F₅) / (α'₁ * ε_star) := ⟨_, rfl⟩
            refine hMasterWitness π v00_0 v10_0 v11_1 v10_1 lam₀ lam₁ lam₂ lam₃
              (lam₀ * (β₀ / D₀₀))
              (lam₁ * (β₀ / D₁₀) + lam₂ * (β'₁ / D₁₁) + lam₃ * (β'₀ / D₁₀))
              (lam₀ * (α₀ / D₀₀) + lam₁ * (α₁ / D₁₀) + lam₃ * (α'₁ / D₁₀))
              (lam₂ * (α'₁ / D₁₁))
              h4 hw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · rw [hl0]; exact div_nonneg (mul_nonneg hD00.le (hw.1 a₀)) hβ0.le
            · rw [hl1]; exact div_nonneg hF4 (mul_pos hβ0 hε).le
            · rw [hl2]; exact div_nonneg (mul_nonneg hD11.le (hw.1 b₁)) hα'1.le
            · rw [hl3]; exact div_nonneg (by linarith) (mul_pos hα'1 hε).le
            · rw [hl0, hl1, hl2, hl3, ← hw_sum]
              dsimp only [F₄, F₅, L₁, L₂]
              field_simp [ne_of_gt hβ0, ne_of_gt hα'1, ne_of_gt hε]
              (try rw [hα'0_eq]); (try rw [hα'1_eq]); (try rw [hβ'0_eq]); (try rw [hβ'1_eq]); (try rw [hD00_eq]); (try rw [hD01_eq]); (try rw [hD10_eq]); (try rw [hD11_eq]); ring
            · rw [hv00_0, hv10_0, hv11_1, hv10_1]
              ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
            · field_simp [ne_of_gt hD00, ne_of_gt hD10, ne_of_gt hD11]
              (try rw [hα'0_eq]); (try rw [hα'1_eq]); (try rw [hβ'0_eq]); (try rw [hβ'1_eq]); (try rw [hD00_eq]); (try rw [hD01_eq]); (try rw [hD10_eq]); (try rw [hD11_eq]); ring
            · rw [hl1, hl2, hl3]; dsimp only [F₄, F₅, L₁, L₂]
              field_simp [ne_of_gt hβ0, ne_of_gt hα'1, ne_of_gt hε, ne_of_gt hD10, ne_of_gt hD11]
              (try rw [hα'0_eq]); (try rw [hα'1_eq]); (try rw [hβ'0_eq]); (try rw [hβ'1_eq]); (try rw [hD00_eq]); (try rw [hD01_eq]); (try rw [hD10_eq]); (try rw [hD11_eq]); ring
            · rw [hl0, hl1, hl3]; dsimp only [F₄, F₅, L₁, L₂]
              field_simp [ne_of_gt hβ0, ne_of_gt hα'1, ne_of_gt hε, ne_of_gt hD00, ne_of_gt hD10]
              (try rw [hα'0_eq]); (try rw [hα'1_eq]); (try rw [hβ'0_eq]); (try rw [hβ'1_eq]); (try rw [hD00_eq]); (try rw [hD01_eq]); (try rw [hD10_eq]); (try rw [hD11_eq]); ring
            · rw [hl2]; field_simp [ne_of_gt hα'1, ne_of_gt hD11]
          · 
            refine ⟨kstOrientFix (v00_0, v00_1, v10_1, v11_1) (!posPar), by simp [kstPrism3], ?_⟩
            rw [hOrientFinset]
            obtain ⟨lam₀, hl0⟩ : ∃ x : ℝ, x = H'_m := ⟨_, rfl⟩
            obtain ⟨lam₁, hl1⟩ : ∃ x : ℝ, x = (-F₄) / (β'₀ * ε_star) := ⟨_, rfl⟩
            obtain ⟨lam₂, hl2⟩ : ∃ x : ℝ, x = (D₁₀ * L₂) / (α'₁ * β'₀) := ⟨_, rfl⟩
            obtain ⟨lam₃, hl3⟩ : ∃ x : ℝ, x = (D₁₁ * w b₁) / α'₁ := ⟨_, rfl⟩
            refine hMasterWitness π v00_0 v00_1 v10_1 v11_1 lam₀ lam₁ lam₂ lam₃
              (lam₀ * (β₀ / D₀₀) + lam₁ * (β'₀ / D₀₀))
              (lam₂ * (β'₀ / D₁₀) + lam₃ * (β'₁ / D₁₁))
              (lam₀ * (α₀ / D₀₀) + lam₁ * (α'₀ / D₀₀) + lam₂ * (α'₁ / D₁₀))
              (lam₃ * (α'₁ / D₁₁))
              h4 hw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · rw [hl0]; exact hH'm_nn
            · rw [hl1]; exact div_nonneg (by linarith) (mul_pos hβ'0 hε).le
            · rw [hl2]; exact div_nonneg (mul_nonneg hD10.le hL2) (mul_pos hα'1 hβ'0).le
            · rw [hl3]; exact div_nonneg (mul_nonneg hD11.le (hw.1 b₁)) hα'1.le
            · rw [hl0, hl1, hl2, hl3, ← hw_sum]
              dsimp only [H'_m, F₄, L₁, L₂]
              field_simp [ne_of_gt hε, ne_of_gt hβ'0, ne_of_gt hα'1]
              (try rw [hα'0_eq]); (try rw [hα'1_eq]); (try rw [hβ'0_eq]); (try rw [hβ'1_eq]); (try rw [hD00_eq]); (try rw [hD01_eq]); (try rw [hD10_eq]); (try rw [hD11_eq]); ring
            · rw [hv00_0, hv00_1, hv10_1, hv11_1]
              ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
            · field_simp [ne_of_gt hD00, ne_of_gt hD10, ne_of_gt hD11]
              (try rw [hα'0_eq]); (try rw [hα'1_eq]); (try rw [hβ'0_eq]); (try rw [hβ'1_eq]); (try rw [hD00_eq]); (try rw [hD01_eq]); (try rw [hD10_eq]); (try rw [hD11_eq]); ring
            · rw [hl2, hl3]; dsimp only [L₂]
              field_simp [ne_of_gt hα'1, ne_of_gt hβ'0, ne_of_gt hD10, ne_of_gt hD11]; ring
            · rw [hl0, hl1, hl2]; dsimp only [H'_m, F₄, L₁, L₂]
              field_simp [ne_of_gt hε, ne_of_gt hα'1, ne_of_gt hβ'0, ne_of_gt hD00, ne_of_gt hD10]
              (try rw [hα'0_eq]); (try rw [hα'1_eq]); (try rw [hβ'0_eq]); (try rw [hβ'1_eq]); (try rw [hD00_eq]); (try rw [hD01_eq]); (try rw [hD10_eq]); (try rw [hD11_eq]); ring
            · rw [hl3]; field_simp [ne_of_gt hα'1, ne_of_gt hD11]

  
  intro M u c_star ε_star hε hCard4 hAvoid N_sl π_sl hFwd
  refine Set.Subset.antisymm ?_ ?_
  · 
    rintro y ⟨z, ⟨t', ht'_sl, hz⟩, rfl⟩
    have ht'_fm : t' ∈ M.tets.flatMap (pecsBandEmitTets M u c_star ε_star) := ht'_sl
    obtain ⟨t, ht, ht'_emit⟩ := List.mem_flatMap.mp ht'_fm
    exact ⟨t, ht, hFwd t ht t' ht'_emit ⟨z, hz, rfl⟩⟩
  · 
    let E := pecsBandCrossEdges M u c_star ε_star
    let R := E.length
    let C := pecsBandCutFin M u c_star ε_star
    let O := pecsBandOrigFin M u c_star ε_star
    have hVertApply : ∀ z : Fin (pecsBandNumVerts M u c_star ε_star),
        π_sl (Pi.single z (1 : ℝ)) = pecsBandVertImg M u c_star ε_star z := by
      intro z
      change (Fintype.linearCombination ℝ (pecsBandVertImg M u c_star ε_star))
        (Pi.single z (1 : ℝ)) = pecsBandVertImg M u c_star ε_star z
      rw [Fintype.linearCombination_apply_single, one_smul]
    have hOrigImg : ∀ v : Fin M.n, π_sl (Pi.single (O v) (1 : ℝ)) = Pi.single v (1 : ℝ) := by
      intro v
      rw [hVertApply (O v)]
      dsimp only [pecsBandVertImg, O, pecsBandOrigFin]
      have hnot : ¬ (5 * E.length + v.val < 5 * E.length) := by omega
      split_ifs with hlt
      · exact absurd hlt hnot
      · congr 1
        ext
        dsimp
        omega
    have hCutImg : ∀ (r : Fin R) (a b : Fin M.n) (m : Fin 5),
        E[r.val]'r.isLt = (a, b) →
        let c_m : ℝ := c_star + ((m.val : ℝ) - 2) * ε_star
        π_sl (Pi.single (C r m) (1 : ℝ)) =
          ((u b - c_m) / (u b - u a)) • Pi.single a (1 : ℝ) +
            ((c_m - u a) / (u b - u a)) • Pi.single b (1 : ℝ) := by
      intro r a b m hr
      rw [hVertApply (C r m)]
      dsimp only [pecsBandVertImg, C, pecsBandCutFin]
      have hlt : 5 * r.val + m.val < 5 * (pecsBandCrossEdges M u c_star ε_star).length := by
        have := r.isLt; have := m.isLt; dsimp [R, E] at *; omega
      split_ifs with hlt'
      · have hdiv : (5 * r.val + m.val) / 5 = r.val := by have := m.isLt; omega
        have hmod : (5 * r.val + m.val) % 5 = m.val := by have := m.isLt; omega
        have hab : (pecsBandCrossEdges M u c_star ε_star)[(5 * r.val + m.val) / 5]'(by omega) = (a, b) := by
          generalize_proofs hp1
          revert hp1
          rw [hdiv]
          intro _
          exact hr
        rw [hab]
        simp only [hmod]
      · exact absurd hlt hlt'
    have hLookup : ∀ (a b : Fin M.n),
        u a < c_star - 2 * ε_star →
        c_star + 2 * ε_star < u b →
        (∃ t ∈ M.tets, a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) →
        ∃ r : Fin R,
          kstFindFin E (a, b) = some r ∧ E[r.val]'r.isLt = (a, b) := by
      intro a b hua hub htex
      have hab_mem : (a, b) ∈ E := by
        dsimp only [E, pecsBandCrossEdges]
        rw [List.mem_filter]
        refine ⟨List.mem_flatMap.mpr ⟨a, List.mem_finRange a,
          List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩⟩, ?_⟩
        exact @decide_eq_true _ (Classical.propDecidable _) ⟨hua, hub, htex⟩
      obtain ⟨k, hk, hk_eq⟩ := List.mem_iff_getElem.mp hab_mem
      cases hfind : kstFindFin E (a, b) with
      | none =>
        exfalso
        unfold kstFindFin at hfind
        have hnone := List.find?_eq_none.mp hfind ⟨k, hk⟩ (List.mem_finRange ⟨k, hk⟩)
        exact hnone (by simpa using hk_eq)
      | some r =>
        refine ⟨r, rfl, ?_⟩
        unfold kstFindFin at hfind
        have hsome := List.find?_some hfind
        simpa using hsome
    have hAvoid' : ∀ v : Fin M.n, u v < c_star - 2 * ε_star ∨ c_star + 2 * ε_star < u v := by
      intro v
      have hv := hAvoid v
      rw [Set.mem_Icc, not_and_or] at hv
      rcases hv with h1 | h2
      · exact Or.inl (lt_of_not_ge h1)
      · exact Or.inr (lt_of_not_ge h2)
    have hHeightSplit : ∀ (c : ℝ),
        c ≤ c_star - 2 * ε_star ∨
        (∃ m : Fin 4,
          c_star + ((m.val : ℝ) - 2) * ε_star ≤ c ∧
          c ≤ c_star + ((((m.val + 1 : ℕ) : ℝ) - 2) * ε_star)) ∨
        c_star + 2 * ε_star ≤ c := by
      intro c
      have hc0_eq : c_star - 2 * ε_star = c_star + (((0 : ℕ) : ℝ) - 2) * ε_star := by
        push_cast; ring
      have hc4_eq : c_star + 2 * ε_star = c_star + (((4 : ℕ) : ℝ) - 2) * ε_star := by
        push_cast; ring
      rcases le_total c (c_star + (((0 : ℕ) : ℝ) - 2) * ε_star) with h0 | h0
      · exact Or.inl (by linarith)
      · rcases le_total c (c_star + (((1 : ℕ) : ℝ) - 2) * ε_star) with h1 | h1
        · exact Or.inr (Or.inl ⟨⟨0, by omega⟩, h0, h1⟩)
        · rcases le_total c (c_star + (((2 : ℕ) : ℝ) - 2) * ε_star) with h2 | h2
          · exact Or.inr (Or.inl ⟨⟨1, by omega⟩, h1, h2⟩)
          · rcases le_total c (c_star + (((3 : ℕ) : ℝ) - 2) * ε_star) with h3 | h3
            · exact Or.inr (Or.inl ⟨⟨2, by omega⟩, h2, h3⟩)
            · rcases le_total c (c_star + (((4 : ℕ) : ℝ) - 2) * ε_star) with h4 | h4
              · exact Or.inr (Or.inl ⟨⟨3, by omega⟩, h3, h4⟩)
              · exact Or.inr (Or.inr (by linarith))

    rintro w ⟨t, ht, hw⟩
    suffices hLocal : ∃ tp ∈ pecsBandEmitTets M u c_star ε_star t,
        ∃ z ∈ zhSimplexCarrier (pecsBandNumVerts M u c_star ε_star) (zhTetFinset tp), π_sl z = w by
      obtain ⟨tp, htp_emit, z, hz_simp, hπz⟩ := hLocal
      have htp_sl : tp ∈ N_sl.tets := List.mem_flatMap.mpr ⟨t, ht, htp_emit⟩
      exact ⟨z, ⟨tp, htp_sl, hz_simp⟩, hπz⟩

    let s := zhTetFinset t
    have hs4 : s.card = 4 := hCard4 t ht
    let pA : Fin M.n → Bool :=
      fun v => @decide (v ∈ s ∧ u v < c_star - 2 * ε_star) (Classical.propDecidable _)
    let pB : Fin M.n → Bool :=
      fun v => @decide (v ∈ s ∧ c_star + 2 * ε_star < u v) (Classical.propDecidable _)
    let A := (List.finRange M.n).filter pA
    let Bp := (List.finRange M.n).filter pB
    have hMemA : ∀ v : Fin M.n, v ∈ A ↔ v ∈ s ∧ u v < c_star - 2 * ε_star := by
      intro v
      dsimp only [A, pA]
      rw [List.mem_filter]
      simp only [List.mem_finRange, true_and]
      exact @decide_eq_true_iff _ (Classical.propDecidable _)
    have hMemB : ∀ v : Fin M.n, v ∈ Bp ↔ v ∈ s ∧ c_star + 2 * ε_star < u v := by
      intro v
      dsimp only [Bp, pB]
      rw [List.mem_filter]
      simp only [List.mem_finRange, true_and]
      exact @decide_eq_true_iff _ (Classical.propDecidable _)
    have hNodupA : A.Nodup := (List.nodup_finRange M.n).filter pA
    have hNodupB : Bp.Nodup := (List.nodup_finRange M.n).filter pB
    have hUnionAB : A.toFinset ∪ Bp.toFinset = s := by
      ext v
      simp only [Finset.mem_union, List.mem_toFinset, hMemA, hMemB]
      constructor
      · rintro (⟨hvs, _⟩ | ⟨hvs, _⟩) <;> exact hvs
      · intro hvs
        rcases hAvoid' v with hlt | hgt
        · exact Or.inl ⟨hvs, hlt⟩
        · exact Or.inr ⟨hvs, hgt⟩
    have hDisjAB : Disjoint A.toFinset Bp.toFinset := by
      rw [Finset.disjoint_left]
      intro v hvA hvB
      rw [List.mem_toFinset, hMemA] at hvA
      rw [List.mem_toFinset, hMemB] at hvB
      linarith [hvA.2, hvB.2, hε]
    have hLenAB : A.length + Bp.length = 4 := by
      have hc := Finset.card_union_of_disjoint hDisjAB
      rw [hUnionAB, hs4, List.toFinset_card_of_nodup hNodupA,
        List.toFinset_card_of_nodup hNodupB] at hc
      exact hc.symm
    have hUncutWitness : (O t.1, O t.2.1, O t.2.2.1, O t.2.2.2) ∈
          pecsBandEmitTets M u c_star ε_star t →
        ∃ tp ∈ pecsBandEmitTets M u c_star ε_star t,
          ∃ z ∈ zhSimplexCarrier (pecsBandNumVerts M u c_star ε_star) (zhTetFinset tp), π_sl z = w := by
      intro hEmit
      refine ⟨(O t.1, O t.2.1, O t.2.2.1, O t.2.2.2), hEmit, ?_⟩
      change ∃ z ∈ zhSimplexCarrier (pecsBandNumVerts M u c_star ε_star)
        {O t.1, O t.2.1, O t.2.2.1, O t.2.2.2}, π_sl z = w
      have h4t : ({t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin M.n)).card = 4 := hs4
      have hwt : w ∈ zhSimplexCarrier M.n {t.1, t.2.1, t.2.2.1, t.2.2.2} := hw
      have hw_sum := hCoarseSum4 h4t hwt
      refine hMasterWitness π_sl (O t.1) (O t.2.1) (O t.2.2.1) (O t.2.2.2)
        (w t.1) (w t.2.1) (w t.2.2.1) (w t.2.2.2)
        (w t.1) (w t.2.1) (w t.2.2.1) (w t.2.2.2)
        h4t hwt (hw.1 t.1) (hw.1 t.2.1) (hw.1 t.2.2.1) (hw.1 t.2.2.2) hw_sum ?_ rfl rfl rfl rfl
      rw [hOrigImg t.1, hOrigImg t.2.1, hOrigImg t.2.2.1, hOrigImg t.2.2.2]

    rcases hA_eq : A with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | ⟨a₄, restA⟩⟩⟩⟩⟩
    · 
      rw [hA_eq] at hLenAB
      rcases hBp_eq : Bp with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, _ | ⟨b₄, restB⟩⟩⟩⟩⟩ <;>
        try (simp only [hBp_eq, List.length_cons, List.length_nil] at hLenAB; omega)
      apply hUncutWitness
      unfold pecsBandEmitTets
      change _ ∈ match A, Bp with
        | [_, _, _, _], [] => _
        | [], [_, _, _, _] => _
        | [a₀], [b₀, b₁, b₂] => _
        | [a₀, a₁, a₂], [b₀] => _
        | [a₀, a₁], [b₀, b₁] => _
        | _, _ => []
      rw [hA_eq, hBp_eq]
      exact List.mem_singleton.mpr rfl
    · 
      rw [hA_eq] at hLenAB
      rcases hBp_eq : Bp with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, restB⟩⟩⟩⟩ <;>
        try (simp only [hBp_eq, List.length_cons, List.length_nil] at hLenAB; omega)
      have ha0 : a₀ ∈ s ∧ u a₀ < c_star - 2 * ε_star := (hMemA a₀).mp (by rw [hA_eq]; simp)
      have hb0 : b₀ ∈ s ∧ c_star + 2 * ε_star < u b₀ := (hMemB b₀).mp (by rw [hBp_eq]; simp)
      have hb1 : b₁ ∈ s ∧ c_star + 2 * ε_star < u b₁ := (hMemB b₁).mp (by rw [hBp_eq]; simp)
      have hb2 : b₂ ∈ s ∧ c_star + 2 * ε_star < u b₂ := (hMemB b₂).mp (by rw [hBp_eq]; simp)
      obtain ⟨r₀, hr0_find, hr0_eq⟩ := hLookup a₀ b₀ ha0.2 hb0.2 ⟨t, ht, ha0.1, hb0.1⟩
      obtain ⟨r₁, hr1_find, hr1_eq⟩ := hLookup a₀ b₁ ha0.2 hb1.2 ⟨t, ht, ha0.1, hb1.1⟩
      obtain ⟨r₂, hr2_find, hr2_eq⟩ := hLookup a₀ b₂ ha0.2 hb2.2 ⟨t, ht, ha0.1, hb2.1⟩
      let posPar := decide (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2 =
        kstInvCount4 a₀.val b₀.val b₁.val b₂.val % 2)
      have hEmitEq : pecsBandEmitTets M u c_star ε_star t =
          [kstOrientFix (O a₀, C r₀ 0, C r₁ 0, C r₂ 0) posPar] ++
          (List.finRange 4).flatMap (fun m =>
            let m0 : Fin 5 := ⟨m.val, by omega⟩
            let m1 : Fin 5 := ⟨m.val + 1, by omega⟩
            kstPrism3 (C r₀ m0, C r₁ m0, C r₂ m0) (C r₀ m1, C r₁ m1, C r₂ m1) posPar) ++
          kstPrism3 (C r₀ 4, C r₁ 4, C r₂ 4) (O b₀, O b₁, O b₂) posPar := by
        unfold pecsBandEmitTets
        change (match A, Bp with
          | [_, _, _, _], [] => _
          | [], [_, _, _, _] => _
          | [a₀], [b₀, b₁, b₂] => _
          | [a₀, a₁, a₂], [b₀] => _
          | [a₀, a₁], [b₀, b₁] => _
          | _, _ => []) = _
        rw [hA_eq, hBp_eq]
        dsimp only
        rw [hr0_find, hr1_find, hr2_find]
      have hs_eq : s = {a₀, b₀, b₁, b₂} := by
        rw [← hUnionAB, hA_eq, hBp_eq]
        ext v; simp; tauto
      have h4 : ({a₀, b₀, b₁, b₂} : Finset (Fin M.n)).card = 4 := hs_eq ▸ hs4
      have hw' : w ∈ zhSimplexCarrier M.n {a₀, b₀, b₁, b₂} := hs_eq ▸ hw
      have hw_sum := hCoarseSum4 h4 hw'
      let c := u a₀ * w a₀ + u b₀ * w b₀ + u b₁ * w b₁ + u b₂ * w b₂
      have hc_diff : (u b₀ - u a₀) * w b₀ + (u b₁ - u a₀) * w b₁ + (u b₂ - u a₀) * w b₂ =
          c - u a₀ := by
        calc (u b₀ - u a₀) * w b₀ + (u b₁ - u a₀) * w b₁ + (u b₂ - u a₀) * w b₂
            = c - u a₀ * (w a₀ + w b₀ + w b₁ + w b₂) := by dsimp [c]; ring
          _ = c - u a₀ := by rw [hw_sum, mul_one]
      rcases hHeightSplit c with hc0 | ⟨m, hcm_lo, hcm_hi⟩ | hc4
      · 
        let c₀ := c_star + (((0 : Fin 5).val : ℝ) - 2) * ε_star
        have hc0_val : c₀ = c_star - 2 * ε_star := by dsimp [c₀]; norm_num; ring
        obtain ⟨z, hz, hπz⟩ := hBlockA π_sl a₀ b₀ b₁ b₂ (O a₀) (C r₀ 0) (C r₁ 0) (C r₂ 0)
          (c₀ - u a₀) (u b₀ - u a₀) (u b₁ - u a₀) (u b₂ - u a₀) w h4
          (by linarith [ha0.2, hc0_val])
          (by linarith [ha0.2, hb0.2, hε])
          (by linarith [ha0.2, hb1.2, hε])
          (by linarith [ha0.2, hb2.2, hε])
          (hOrigImg a₀)
          (by simpa [c₀, sub_sub_cancel] using hCutImg r₀ a₀ b₀ 0 hr0_eq)
          (by simpa [c₀, sub_sub_cancel] using hCutImg r₁ a₀ b₁ 0 hr1_eq)
          (by simpa [c₀, sub_sub_cancel] using hCutImg r₂ a₀ b₂ 0 hr2_eq)
          hw' (by linarith [hc_diff, hc0, hc0_val])
        refine ⟨kstOrientFix (O a₀, C r₀ 0, C r₁ 0, C r₂ 0) posPar, ?_, z, ?_, hπz⟩
        · rw [hEmitEq]; simp
        · rwa [hOrientFinset]
      · 
        let m0 : Fin 5 := ⟨m.val, by omega⟩
        let m1 : Fin 5 := ⟨m.val + 1, by omega⟩
        let c_B := c_star + ((m0.val : ℝ) - 2) * ε_star
        let c_T := c_star + ((m1.val : ℝ) - 2) * ε_star
        have hcB_ge : c_star - 2 * ε_star ≤ c_B := by
          dsimp [c_B, m0]
          have hm0 : (0 : ℝ) ≤ (m.val : ℝ) := Nat.cast_nonneg m.val
          nlinarith [hε, hm0]
        have hcT_eq : c_T = c_B + ε_star := by dsimp [c_B, c_T, m0, m1]; push_cast; ring
        let H := (c - c_B) / ε_star
        have hH0 : 0 ≤ H := div_nonneg (by dsimp [c_B, m0]; linarith) hε.le
        have hH1 : H ≤ 1 := (div_le_one hε).mpr (by
          have : c ≤ c_T := hcm_hi
          linarith [hcT_eq])
        obtain ⟨tp, htp_prism, z, hz, hπz⟩ := hBlockC π_sl a₀ b₀ b₁ b₂
          (C r₀ m0) (C r₁ m0) (C r₂ m0) (C r₀ m1) (C r₁ m1) (C r₂ m1) posPar
          (c_B - u a₀) (c_T - u a₀) (u b₀ - u a₀) (u b₁ - u a₀) (u b₂ - u a₀) H w h4
          (by linarith [ha0.2, hcB_ge])
          (by linarith [ha0.2, hcB_ge, hcT_eq, hε])
          (by linarith [ha0.2, hb0.2, hε])
          (by linarith [ha0.2, hb1.2, hε])
          (by linarith [ha0.2, hb2.2, hε])
          hH0 hH1
          (by simpa [c_B, sub_sub_cancel] using hCutImg r₀ a₀ b₀ m0 hr0_eq)
          (by simpa [c_B, sub_sub_cancel] using hCutImg r₁ a₀ b₁ m0 hr1_eq)
          (by simpa [c_B, sub_sub_cancel] using hCutImg r₂ a₀ b₂ m0 hr2_eq)
          (by simpa [c_T, sub_sub_cancel] using hCutImg r₀ a₀ b₀ m1 hr0_eq)
          (by simpa [c_T, sub_sub_cancel] using hCutImg r₁ a₀ b₁ m1 hr1_eq)
          (by simpa [c_T, sub_sub_cancel] using hCutImg r₂ a₀ b₂ m1 hr2_eq)
          hw'
          (by
            rw [hc_diff]
            dsimp [H]
            rw [hcT_eq]
            field_simp [ne_of_gt hε]; ring)
        refine ⟨tp, ?_, z, hz, hπz⟩
        rw [hEmitEq]
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨m, List.mem_finRange m, htp_prism⟩))
      · 
        let c₄ := c_star + (((4 : Fin 5).val : ℝ) - 2) * ε_star
        have hc4_val : c₄ = c_star + 2 * ε_star := by dsimp [c₄]; ring
        have hCapIneq : (c₄ - u a₀) * w a₀ ≤
            (u b₀ - c₄) * w b₀ + (u b₁ - c₄) * w b₁ + (u b₂ - c₄) * w b₂ := by
          have h1 : ((u b₀ - c₄) * w b₀ + (u b₁ - c₄) * w b₁ + (u b₂ - c₄) * w b₂) -
              (c₄ - u a₀) * w a₀ = c - c₄ * (w a₀ + w b₀ + w b₁ + w b₂) := by
            dsimp [c]; ring
          rw [hw_sum, mul_one] at h1
          linarith [hc4, hc4_val, h1]
        obtain ⟨tp, htp_prism, z, hz, hπz⟩ := hBlockB π_sl a₀ b₀ b₁ b₂
          (C r₀ 4) (C r₁ 4) (C r₂ 4) (O b₀) (O b₁) (O b₂) posPar
          (c₄ - u a₀) (u b₀ - c₄) (u b₁ - c₄) (u b₂ - c₄) w h4
          (by linarith [ha0.2, hc4_val, hε])
          (by linarith [hb0.2, hc4_val])
          (by linarith [hb1.2, hc4_val])
          (by linarith [hb2.2, hc4_val])
          (by
            have h := hCutImg r₀ a₀ b₀ 4 hr0_eq
            dsimp only at h
            rwa [show (c₄ - u a₀) + (u b₀ - c₄) = u b₀ - u a₀ by ring])
          (by
            have h := hCutImg r₁ a₀ b₁ 4 hr1_eq
            dsimp only at h
            rwa [show (c₄ - u a₀) + (u b₁ - c₄) = u b₁ - u a₀ by ring])
          (by
            have h := hCutImg r₂ a₀ b₂ 4 hr2_eq
            dsimp only at h
            rwa [show (c₄ - u a₀) + (u b₂ - c₄) = u b₂ - u a₀ by ring])
          (hOrigImg b₀) (hOrigImg b₁) (hOrigImg b₂) hw' hCapIneq
        exact ⟨tp, by rw [hEmitEq]; exact List.mem_append_right _ htp_prism, z, hz, hπz⟩

    · 
      rw [hA_eq] at hLenAB
      rcases hBp_eq : Bp with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, restB⟩⟩⟩ <;>
        try (simp only [hBp_eq, List.length_cons, List.length_nil] at hLenAB; omega)
      have ha0 : a₀ ∈ s ∧ u a₀ < c_star - 2 * ε_star := (hMemA a₀).mp (by rw [hA_eq]; simp)
      have ha1 : a₁ ∈ s ∧ u a₁ < c_star - 2 * ε_star := (hMemA a₁).mp (by rw [hA_eq]; simp)
      have hb0 : b₀ ∈ s ∧ c_star + 2 * ε_star < u b₀ := (hMemB b₀).mp (by rw [hBp_eq]; simp)
      have hb1 : b₁ ∈ s ∧ c_star + 2 * ε_star < u b₁ := (hMemB b₁).mp (by rw [hBp_eq]; simp)
      obtain ⟨r₀₀, hr00_find, hr00_eq⟩ := hLookup a₀ b₀ ha0.2 hb0.2 ⟨t, ht, ha0.1, hb0.1⟩
      obtain ⟨r₀₁, hr01_find, hr01_eq⟩ := hLookup a₀ b₁ ha0.2 hb1.2 ⟨t, ht, ha0.1, hb1.1⟩
      obtain ⟨r₁₀, hr10_find, hr10_eq⟩ := hLookup a₁ b₀ ha1.2 hb0.2 ⟨t, ht, ha1.1, hb0.1⟩
      obtain ⟨r₁₁, hr11_find, hr11_eq⟩ := hLookup a₁ b₁ ha1.2 hb1.2 ⟨t, ht, ha1.1, hb1.1⟩
      let posPar := decide (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2 =
        kstInvCount4 a₀.val a₁.val b₀.val b₁.val % 2)
      have hEmitEq : pecsBandEmitTets M u c_star ε_star t =
          kstPrism3 (C r₀₀ 0, C r₀₁ 0, O a₀) (C r₁₀ 0, C r₁₁ 0, O a₁) posPar ++
          (List.finRange 4).flatMap (fun m =>
            let m0 : Fin 5 := ⟨m.val, by omega⟩
            let m1 : Fin 5 := ⟨m.val + 1, by omega⟩
            kstPrism3 (C r₀₀ m0, C r₀₁ m0, C r₁₁ m0) (C r₀₀ m1, C r₀₁ m1, C r₁₁ m1) posPar ++
            kstPrism3 (C r₀₀ m0, C r₁₀ m0, C r₁₁ m0) (C r₀₀ m1, C r₁₀ m1, C r₁₁ m1) (!posPar)) ++
          kstPrism3 (C r₀₀ 4, C r₁₀ 4, O b₀) (C r₀₁ 4, C r₁₁ 4, O b₁) posPar := by
        unfold pecsBandEmitTets
        change (match A, Bp with
          | [_, _, _, _], [] => _
          | [], [_, _, _, _] => _
          | [a₀], [b₀, b₁, b₂] => _
          | [a₀, a₁, a₂], [b₀] => _
          | [a₀, a₁], [b₀, b₁] => _
          | _, _ => []) = _
        rw [hA_eq, hBp_eq]
        dsimp only
        rw [hr00_find, hr01_find, hr10_find, hr11_find]
      have hs_eq : s = {a₀, a₁, b₀, b₁} := by
        rw [← hUnionAB, hA_eq, hBp_eq]
        ext v; simp; tauto
      have h4 : ({a₀, a₁, b₀, b₁} : Finset (Fin M.n)).card = 4 := hs_eq ▸ hs4
      have hw' : w ∈ zhSimplexCarrier M.n {a₀, a₁, b₀, b₁} := hs_eq ▸ hw
      have hw_sum := hCoarseSum4 h4 hw'
      let c := u a₀ * w a₀ + u a₁ * w a₁ + u b₀ * w b₀ + u b₁ * w b₁
      rcases hHeightSplit c with hc0 | ⟨m, hcm_lo, hcm_hi⟩ | hc4
      · 
        let c₀ := c_star + (((0 : Fin 5).val : ℝ) - 2) * ε_star
        have hc0_val : c₀ = c_star - 2 * ε_star := by dsimp [c₀]; norm_num; ring
        have hBotIneq : (u b₀ - c₀) * w b₀ + (u b₁ - c₀) * w b₁ ≤
            (c₀ - u a₀) * w a₀ + (c₀ - u a₁) * w a₁ := by
          have h1 : ((c₀ - u a₀) * w a₀ + (c₀ - u a₁) * w a₁) -
              ((u b₀ - c₀) * w b₀ + (u b₁ - c₀) * w b₁) =
              c₀ * (w a₀ + w a₁ + w b₀ + w b₁) - c := by
            dsimp [c]; ring
          rw [hw_sum, mul_one] at h1
          linarith [hc0, hc0_val, h1]
        obtain ⟨tp, htp_prism, z, hz, hπz⟩ := hBlockD π_sl a₀ a₁ b₀ b₁
          (C r₀₀ 0) (C r₀₁ 0) (O a₀) (C r₁₀ 0) (C r₁₁ 0) (O a₁) posPar
          (c₀ - u a₀) (c₀ - u a₁) (u b₀ - c₀) (u b₁ - c₀) w h4
          (by linarith [ha0.2, hc0_val])
          (by linarith [ha1.2, hc0_val])
          (by linarith [hb0.2, hc0_val, hε])
          (by linarith [hb1.2, hc0_val, hε])
          (by
            have h := hCutImg r₀₀ a₀ b₀ 0 hr00_eq
            dsimp only at h
            rwa [show (c₀ - u a₀) + (u b₀ - c₀) = u b₀ - u a₀ by ring])
          (by
            have h := hCutImg r₀₁ a₀ b₁ 0 hr01_eq
            dsimp only at h
            rwa [show (c₀ - u a₀) + (u b₁ - c₀) = u b₁ - u a₀ by ring])
          (by
            have h := hCutImg r₁₀ a₁ b₀ 0 hr10_eq
            dsimp only at h
            rwa [show (c₀ - u a₁) + (u b₀ - c₀) = u b₀ - u a₁ by ring])
          (by
            have h := hCutImg r₁₁ a₁ b₁ 0 hr11_eq
            dsimp only at h
            rwa [show (c₀ - u a₁) + (u b₁ - c₀) = u b₁ - u a₁ by ring])
          (hOrigImg a₀) (hOrigImg a₁) hw' hBotIneq
        refine ⟨tp, ?_, z, hz, hπz⟩
        rw [hEmitEq]
        exact List.mem_append_left _ (List.mem_append_left _ htp_prism)
      · 
        let m0 : Fin 5 := ⟨m.val, by omega⟩
        let m1 : Fin 5 := ⟨m.val + 1, by omega⟩
        let c_m := c_star + ((m0.val : ℝ) - 2) * ε_star
        have hcm1_eq : c_star + ((m1.val : ℝ) - 2) * ε_star = c_m + ε_star := by
          dsimp [c_m, m0, m1]; push_cast; ring
        have hcm_ge : c_star - 2 * ε_star ≤ c_m := by
          dsimp [c_m, m0]
          have hm0 : (0 : ℝ) ≤ (m.val : ℝ) := Nat.cast_nonneg m.val
          nlinarith [hε, hm0]
        have hcm1_le : c_m + ε_star ≤ c_star + 2 * ε_star := by
          dsimp [c_m, m0]
          have hm3 : (m.val : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.mp m.isLt
          nlinarith [hε, hm3]
        obtain ⟨tp, htp_slab, z, hz, hπz⟩ := hTwoTwoSlab π_sl a₀ a₁ b₀ b₁
          (C r₀₀ m0) (C r₀₁ m0) (C r₁₀ m0) (C r₁₁ m0)
          (C r₀₀ m1) (C r₀₁ m1) (C r₁₀ m1) (C r₁₁ m1)
          posPar (u a₀) (u a₁) (u b₀) (u b₁) c_m ε_star w h4 hε
          (by linarith [ha0.2, hcm_ge])
          (by linarith [ha1.2, hcm_ge])
          (by linarith [hb0.2, hcm1_le])
          (by linarith [hb1.2, hcm1_le])
          (hCutImg r₀₀ a₀ b₀ m0 hr00_eq)
          (hCutImg r₀₁ a₀ b₁ m0 hr01_eq)
          (hCutImg r₁₀ a₁ b₀ m0 hr10_eq)
          (hCutImg r₁₁ a₁ b₁ m0 hr11_eq)
          (by
            have h := hCutImg r₀₀ a₀ b₀ m1 hr00_eq
            dsimp only at h; rwa [hcm1_eq] at h)
          (by
            have h := hCutImg r₀₁ a₀ b₁ m1 hr01_eq
            dsimp only at h; rwa [hcm1_eq] at h)
          (by
            have h := hCutImg r₁₀ a₁ b₀ m1 hr10_eq
            dsimp only at h; rwa [hcm1_eq] at h)
          (by
            have h := hCutImg r₁₁ a₁ b₁ m1 hr11_eq
            dsimp only at h; rwa [hcm1_eq] at h)
          hw' hcm_lo (by
            have hhi : c ≤ c_star + ((m1.val : ℝ) - 2) * ε_star := hcm_hi
            linarith [hcm1_eq, hhi])
        refine ⟨tp, ?_, z, hz, hπz⟩
        rw [hEmitEq]
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨m, List.mem_finRange m, htp_slab⟩))
      · 
        let c₄ := c_star + (((4 : Fin 5).val : ℝ) - 2) * ε_star
        have hc4_val : c₄ = c_star + 2 * ε_star := by dsimp [c₄]; ring
        have h4_swap : ({b₀, b₁, a₀, a₁} : Finset (Fin M.n)).card = 4 := hPerm22 a₀ a₁ b₀ b₁ ▸ h4
        have hw_swap : w ∈ zhSimplexCarrier M.n {b₀, b₁, a₀, a₁} := hPerm22 a₀ a₁ b₀ b₁ ▸ hw'
        have hTopIneq : (c₄ - u a₀) * w a₀ + (c₄ - u a₁) * w a₁ ≤
            (u b₀ - c₄) * w b₀ + (u b₁ - c₄) * w b₁ := by
          have h1 : ((u b₀ - c₄) * w b₀ + (u b₁ - c₄) * w b₁) -
              ((c₄ - u a₀) * w a₀ + (c₄ - u a₁) * w a₁) =
              c - c₄ * (w a₀ + w a₁ + w b₀ + w b₁) := by
            dsimp [c]; ring
          rw [hw_sum, mul_one] at h1
          linarith [hc4, hc4_val, h1]
        obtain ⟨tp, htp_prism, z, hz, hπz⟩ := hBlockD π_sl b₀ b₁ a₀ a₁
          (C r₀₀ 4) (C r₁₀ 4) (O b₀) (C r₀₁ 4) (C r₁₁ 4) (O b₁) posPar
          (u b₀ - c₄) (u b₁ - c₄) (c₄ - u a₀) (c₄ - u a₁) w h4_swap
          (by linarith [hb0.2, hc4_val])
          (by linarith [hb1.2, hc4_val])
          (by linarith [ha0.2, hc4_val, hε])
          (by linarith [ha1.2, hc4_val, hε])
          (by
            have h := hCutImg r₀₀ a₀ b₀ 4 hr00_eq
            dsimp only at h
            rw [add_comm] at h
            rwa [show (u b₀ - c₄) + (c₄ - u a₀) = u b₀ - u a₀ by ring])
          (by
            have h := hCutImg r₁₀ a₁ b₀ 4 hr10_eq
            dsimp only at h
            rw [add_comm] at h
            rwa [show (u b₀ - c₄) + (c₄ - u a₁) = u b₀ - u a₁ by ring])
          (by
            have h := hCutImg r₀₁ a₀ b₁ 4 hr01_eq
            dsimp only at h
            rw [add_comm] at h
            rwa [show (u b₁ - c₄) + (c₄ - u a₀) = u b₁ - u a₀ by ring])
          (by
            have h := hCutImg r₁₁ a₁ b₁ 4 hr11_eq
            dsimp only at h
            rw [add_comm] at h
            rwa [show (u b₁ - c₄) + (c₄ - u a₁) = u b₁ - u a₁ by ring])
          (hOrigImg b₀) (hOrigImg b₁) hw_swap hTopIneq
        exact ⟨tp, by rw [hEmitEq]; exact List.mem_append_right _ htp_prism, z, hz, hπz⟩

    · 
      rw [hA_eq] at hLenAB
      rcases hBp_eq : Bp with _ | ⟨b₀, _ | ⟨b₁, restB⟩⟩ <;>
        try (simp only [hBp_eq, List.length_cons, List.length_nil] at hLenAB; omega)
      have ha0 : a₀ ∈ s ∧ u a₀ < c_star - 2 * ε_star := (hMemA a₀).mp (by rw [hA_eq]; simp)
      have ha1 : a₁ ∈ s ∧ u a₁ < c_star - 2 * ε_star := (hMemA a₁).mp (by rw [hA_eq]; simp)
      have ha2 : a₂ ∈ s ∧ u a₂ < c_star - 2 * ε_star := (hMemA a₂).mp (by rw [hA_eq]; simp)
      have hb0 : b₀ ∈ s ∧ c_star + 2 * ε_star < u b₀ := (hMemB b₀).mp (by rw [hBp_eq]; simp)
      obtain ⟨r₀, hr0_find, hr0_eq⟩ := hLookup a₀ b₀ ha0.2 hb0.2 ⟨t, ht, ha0.1, hb0.1⟩
      obtain ⟨r₁, hr1_find, hr1_eq⟩ := hLookup a₁ b₀ ha1.2 hb0.2 ⟨t, ht, ha1.1, hb0.1⟩
      obtain ⟨r₂, hr2_find, hr2_eq⟩ := hLookup a₂ b₀ ha2.2 hb0.2 ⟨t, ht, ha2.1, hb0.1⟩
      let posPar := decide (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2 =
        kstInvCount4 a₀.val a₁.val a₂.val b₀.val % 2)
      have hEmitEq : pecsBandEmitTets M u c_star ε_star t =
          kstPrism3 (C r₀ 0, C r₁ 0, C r₂ 0) (O a₀, O a₁, O a₂) (!posPar) ++
          (List.finRange 4).flatMap (fun m =>
            let m0 : Fin 5 := ⟨m.val, by omega⟩
            let m1 : Fin 5 := ⟨m.val + 1, by omega⟩
            kstPrism3 (C r₀ m0, C r₁ m0, C r₂ m0) (C r₀ m1, C r₁ m1, C r₂ m1) posPar) ++
          [kstOrientFix (C r₀ 4, C r₁ 4, C r₂ 4, O b₀) posPar] := by
        unfold pecsBandEmitTets
        change (match A, Bp with
          | [_, _, _, _], [] => _
          | [], [_, _, _, _] => _
          | [a₀], [b₀, b₁, b₂] => _
          | [a₀, a₁, a₂], [b₀] => _
          | [a₀, a₁], [b₀, b₁] => _
          | _, _ => []) = _
        rw [hA_eq, hBp_eq]
        dsimp only
        rw [hr0_find, hr1_find, hr2_find]
      have hs_eq : s = {b₀, a₀, a₁, a₂} := by
        rw [← hPerm31 a₀ a₁ a₂ b₀, ← hUnionAB, hA_eq, hBp_eq]
        ext v; simp
      have h4 : ({b₀, a₀, a₁, a₂} : Finset (Fin M.n)).card = 4 := hs_eq ▸ hs4
      have hw' : w ∈ zhSimplexCarrier M.n {b₀, a₀, a₁, a₂} := hs_eq ▸ hw
      have hw_sum := hCoarseSum4 h4 hw'
      let c := u a₀ * w a₀ + u a₁ * w a₁ + u a₂ * w a₂ + u b₀ * w b₀
      have hc_diff : (u b₀ - u a₀) * w a₀ + (u b₀ - u a₁) * w a₁ + (u b₀ - u a₂) * w a₂ =
          u b₀ - c := by
        calc (u b₀ - u a₀) * w a₀ + (u b₀ - u a₁) * w a₁ + (u b₀ - u a₂) * w a₂
            = u b₀ * (w b₀ + w a₀ + w a₁ + w a₂) - c := by dsimp [c]; ring
          _ = u b₀ - c := by rw [hw_sum, mul_one]
      rcases hHeightSplit c with hc0 | ⟨m, hcm_lo, hcm_hi⟩ | hc4
      · 
        let c₀ := c_star + (((0 : Fin 5).val : ℝ) - 2) * ε_star
        have hc0_val : c₀ = c_star - 2 * ε_star := by dsimp [c₀]; norm_num; ring
        have hBotIneq : (u b₀ - c₀) * w b₀ ≤
            (c₀ - u a₀) * w a₀ + (c₀ - u a₁) * w a₁ + (c₀ - u a₂) * w a₂ := by
          have h1 : ((c₀ - u a₀) * w a₀ + (c₀ - u a₁) * w a₁ + (c₀ - u a₂) * w a₂) -
              (u b₀ - c₀) * w b₀ = c₀ * (w b₀ + w a₀ + w a₁ + w a₂) - c := by
            dsimp [c]; ring
          rw [hw_sum, mul_one] at h1
          linarith [hc0, hc0_val, h1]
        obtain ⟨tp, htp_prism, z, hz, hπz⟩ := hBlockB π_sl b₀ a₀ a₁ a₂
          (C r₀ 0) (C r₁ 0) (C r₂ 0) (O a₀) (O a₁) (O a₂) (!posPar)
          (u b₀ - c₀) (c₀ - u a₀) (c₀ - u a₁) (c₀ - u a₂) w h4
          (by linarith [hb0.2, hc0_val, hε])
          (by linarith [ha0.2, hc0_val])
          (by linarith [ha1.2, hc0_val])
          (by linarith [ha2.2, hc0_val])
          (by
            have h := hCutImg r₀ a₀ b₀ 0 hr0_eq
            dsimp only at h
            rw [add_comm] at h
            rwa [show (u b₀ - c₀) + (c₀ - u a₀) = u b₀ - u a₀ by ring])
          (by
            have h := hCutImg r₁ a₁ b₀ 0 hr1_eq
            dsimp only at h
            rw [add_comm] at h
            rwa [show (u b₀ - c₀) + (c₀ - u a₁) = u b₀ - u a₁ by ring])
          (by
            have h := hCutImg r₂ a₂ b₀ 0 hr2_eq
            dsimp only at h
            rw [add_comm] at h
            rwa [show (u b₀ - c₀) + (c₀ - u a₂) = u b₀ - u a₂ by ring])
          (hOrigImg a₀) (hOrigImg a₁) (hOrigImg a₂) hw' hBotIneq
        refine ⟨tp, ?_, z, hz, hπz⟩
        rw [hEmitEq]
        exact List.mem_append_left _ (List.mem_append_left _ htp_prism)
      · 
        let m0 : Fin 5 := ⟨m.val, by omega⟩
        let m1 : Fin 5 := ⟨m.val + 1, by omega⟩
        let c_B := c_star + ((m0.val : ℝ) - 2) * ε_star
        let c_T := c_star + ((m1.val : ℝ) - 2) * ε_star
        have hcT_le : c_T ≤ c_star + 2 * ε_star := by
          dsimp [c_T, m1]
          have hm3 : (m.val : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.mp m.isLt
          push_cast; nlinarith [hε, hm3]
        have hcT_eq : c_T = c_B + ε_star := by dsimp [c_B, c_T, m0, m1]; push_cast; ring
        let H := (c - c_B) / ε_star
        have hH0 : 0 ≤ H := div_nonneg (by dsimp [c_B, m0]; linarith) hε.le
        have hH1 : H ≤ 1 := (div_le_one hε).mpr (by
          have : c ≤ c_T := hcm_hi
          linarith [hcT_eq])
        obtain ⟨tp, htp_prism, z, hz, hπz⟩ := hBlockC π_sl b₀ a₀ a₁ a₂
          (C r₀ m0) (C r₁ m0) (C r₂ m0) (C r₀ m1) (C r₁ m1) (C r₂ m1) posPar
          (u b₀ - c_B) (u b₀ - c_T) (u b₀ - u a₀) (u b₀ - u a₁) (u b₀ - u a₂) H w h4
          (by linarith [hb0.2, hcT_le, hcT_eq, hε])
          (by linarith [hb0.2, hcT_le])
          (by linarith [ha0.2, hb0.2, hε])
          (by linarith [ha1.2, hb0.2, hε])
          (by linarith [ha2.2, hb0.2, hε])
          hH0 hH1
          (by
            have h := hCutImg r₀ a₀ b₀ m0 hr0_eq
            dsimp only at h; rw [add_comm] at h
            rwa [show (u b₀ - u a₀) - (u b₀ - c_B) = c_B - u a₀ by ring])
          (by
            have h := hCutImg r₁ a₁ b₀ m0 hr1_eq
            dsimp only at h; rw [add_comm] at h
            rwa [show (u b₀ - u a₁) - (u b₀ - c_B) = c_B - u a₁ by ring])
          (by
            have h := hCutImg r₂ a₂ b₀ m0 hr2_eq
            dsimp only at h; rw [add_comm] at h
            rwa [show (u b₀ - u a₂) - (u b₀ - c_B) = c_B - u a₂ by ring])
          (by
            have h := hCutImg r₀ a₀ b₀ m1 hr0_eq
            dsimp only at h; rw [add_comm] at h
            rwa [show (u b₀ - u a₀) - (u b₀ - c_T) = c_T - u a₀ by ring])
          (by
            have h := hCutImg r₁ a₁ b₀ m1 hr1_eq
            dsimp only at h; rw [add_comm] at h
            rwa [show (u b₀ - u a₁) - (u b₀ - c_T) = c_T - u a₁ by ring])
          (by
            have h := hCutImg r₂ a₂ b₀ m1 hr2_eq
            dsimp only at h; rw [add_comm] at h
            rwa [show (u b₀ - u a₂) - (u b₀ - c_T) = c_T - u a₂ by ring])
          hw'
          (by
            rw [hc_diff]
            dsimp [H]
            rw [hcT_eq]
            field_simp [ne_of_gt hε]; ring)
        refine ⟨tp, ?_, z, hz, hπz⟩
        rw [hEmitEq]
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨m, List.mem_finRange m, htp_prism⟩))
      · 
        let c₄ := c_star + (((4 : Fin 5).val : ℝ) - 2) * ε_star
        have hc4_val : c₄ = c_star + 2 * ε_star := by dsimp [c₄]; ring
        obtain ⟨z, hz, hπz⟩ := hBlockA π_sl b₀ a₀ a₁ a₂ (O b₀) (C r₀ 4) (C r₁ 4) (C r₂ 4)
          (u b₀ - c₄) (u b₀ - u a₀) (u b₀ - u a₁) (u b₀ - u a₂) w h4
          (by linarith [hb0.2, hc4_val])
          (by linarith [ha0.2, hb0.2, hε])
          (by linarith [ha1.2, hb0.2, hε])
          (by linarith [ha2.2, hb0.2, hε])
          (hOrigImg b₀)
          (by
            have h := hCutImg r₀ a₀ b₀ 4 hr0_eq
            dsimp only at h; rw [add_comm] at h
            rwa [show (u b₀ - u a₀) - (u b₀ - c₄) = c₄ - u a₀ by ring])
          (by
            have h := hCutImg r₁ a₁ b₀ 4 hr1_eq
            dsimp only at h; rw [add_comm] at h
            rwa [show (u b₀ - u a₁) - (u b₀ - c₄) = c₄ - u a₁ by ring])
          (by
            have h := hCutImg r₂ a₂ b₀ 4 hr2_eq
            dsimp only at h; rw [add_comm] at h
            rwa [show (u b₀ - u a₂) - (u b₀ - c₄) = c₄ - u a₂ by ring])
          hw' (by linarith [hc_diff, hc4, hc4_val])
        refine ⟨kstOrientFix (C r₀ 4, C r₁ 4, C r₂ 4, O b₀) posPar, ?_, z, ?_, hπz⟩
        · rw [hEmitEq]; simp
        · rw [hOrientFinset, ← hPermCap31]
          exact hz

    · 
      rw [hA_eq] at hLenAB
      rcases hBp_eq : Bp with _ | ⟨b₀, restB⟩ <;>
        try (simp only [hBp_eq, List.length_cons, List.length_nil] at hLenAB; omega)
      apply hUncutWitness
      unfold pecsBandEmitTets
      change _ ∈ match A, Bp with
        | [_, _, _, _], [] => _
        | [], [_, _, _, _] => _
        | [a₀], [b₀, b₁, b₂] => _
        | [a₀, a₁, a₂], [b₀] => _
        | [a₀, a₁], [b₀, b₁] => _
        | _, _ => []
      rw [hA_eq, hBp_eq]
      exact List.mem_singleton.mpr rfl

    · 
      simp only [hA_eq, List.length_cons] at hLenAB
      omega

