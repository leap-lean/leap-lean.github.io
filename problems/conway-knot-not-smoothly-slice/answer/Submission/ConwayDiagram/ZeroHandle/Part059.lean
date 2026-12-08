import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part058

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem pecs_band_emit_cross_tet_compat : ∀ (M : ZHCombMan3) (u : Fin M.n → ℝ) (c_star ε_star : ℝ),
      0 < ε_star →
      (∀ t ∈ M.tets, (zhTetFinset t).card = 4) →
      (∀ v : Fin M.n, u v ∉ Set.Icc (c_star - 2 * ε_star) (c_star + 2 * ε_star)) →
      let N_sl := pecsBandMan M u c_star ε_star
      let π_sl := pecsBandProj M u c_star ε_star
      let O := pecsBandOrigFin M u c_star ε_star
      (∀ t' ∈ N_sl.tets, ∀ m : Fin 5,
        let c_m := c_star + ((m.val : ℝ) - 2) * ε_star
        ((∀ v' ∈ zhTetFinset t', pecsLinEval u (π_sl (Pi.single v' 1)) ≤ c_m) ∨
         (∀ v' ∈ zhTetFinset t', c_m ≤ pecsLinEval u (π_sl (Pi.single v' 1)))) ∧
        ¬ (∀ v' ∈ zhTetFinset t', pecsLinEval u (π_sl (Pi.single v' 1)) = c_m)) →
      (∀ t' ∈ N_sl.tets, ∀ v : Fin M.n, O v ∈ zhTetFinset t' →
        (u v < c_star - 2 * ε_star ∧
          ∀ v' ∈ zhTetFinset t', pecsLinEval u (π_sl (Pi.single v' 1)) ≤ c_star - 2 * ε_star) ∨
        (c_star + 2 * ε_star < u v ∧
          ∀ v' ∈ zhTetFinset t', c_star + 2 * ε_star ≤ pecsLinEval u (π_sl (Pi.single v' 1)))) →
      ∀ t₁ ∈ M.tets, ∀ t₂ ∈ M.tets,
      ∀ t'₂ ∈ pecsBandEmitTets M u c_star ε_star t₂,
      ∀ z₂ ∈ zhSimplexCarrier N_sl.n (zhTetFinset t'₂),
        π_sl z₂ ∈ zhSimplexCarrier M.n (zhTetFinset t₁) →
        ∃ t''₁ ∈ pecsBandEmitTets M u c_star ε_star t₁,
          z₂ ∈ zhSimplexCarrier N_sl.n (zhTetFinset t''₁) :=
by
  have hOrientFinset : ∀ {N : ℕ} (q : Fin N × Fin N × Fin N × Fin N) (b : Bool),
      zhTetFinset (kstOrientFix q b) = zhTetFinset q := by
    intro N q b
    cases b <;> ext x <;> simp [kstOrientFix, zhTetFinset] <;> tauto
  have hPrismMapFinset : ∀ {N : ℕ} (B T : Fin N × Fin N × Fin N) (b : Bool),
      (kstPrism3 B T b).map zhTetFinset =
        [{B.1, B.2.1, B.2.2, T.2.2}, {B.1, B.2.1, T.2.2, T.2.1}, {B.1, T.1, T.2.1, T.2.2}] := by
    intro N B T b
    simp only [kstPrism3, List.map_cons, List.map_nil, hOrientFinset]
    rfl
  have hMapTetEqImage : ∀ {N₁ N₂ : ℕ} (g : Fin N₁ → Fin N₂)
      (q : Fin N₁ × Fin N₁ × Fin N₁ × Fin N₁),
      zhTetFinset (g q.1, g q.2.1, g q.2.2.1, g q.2.2.2) = (zhTetFinset q).image g := by
    intro N₁ N₂ g q
    ext x
    simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨q.1, by simp, rfl⟩
      · exact ⟨q.2.1, by simp, rfl⟩
      · exact ⟨q.2.2.1, by simp, rfl⟩
      · exact ⟨q.2.2.2, by simp, rfl⟩
    · rintro ⟨v, rfl | rfl | rfl | rfl, rfl⟩ <;> tauto
  have hPrismMem6 : ∀ {N : ℕ} (B₀ B₁ B₂ T₀ T₁ T₂ : Fin N) (b : Bool)
      {tp : Fin N × Fin N × Fin N × Fin N} {x : Fin N},
      tp ∈ kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) b → x ∈ zhTetFinset tp →
      x = B₀ ∨ x = B₁ ∨ x = B₂ ∨ x = T₀ ∨ x = T₁ ∨ x = T₂ := by
    intro N B₀ B₁ B₂ T₀ T₁ T₂ b tp x htp hx
    simp only [kstPrism3, List.mem_cons, List.not_mem_nil, or_false] at htp
    rcases htp with rfl | rfl | rfl <;>
      (rw [hOrientFinset] at hx; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx;
       rcases hx with rfl | rfl | rfl | rfl <;> tauto)
  have hPrismWall01 : ∀ {N : ℕ} (B₀ B₁ B₂ T₀ T₁ T₂ : Fin N) (b : Bool),
      (∀ tp ∈ kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) b, ∀ S : Finset (Fin N),
        S ⊆ zhTetFinset tp → B₂ ∉ S → T₂ ∉ S →
        S ⊆ ({B₀, B₁, T₁} : Finset (Fin N)) ∨ S ⊆ ({B₀, T₀, T₁} : Finset (Fin N))) ∧
      (∃ tp ∈ kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) b,
        ({B₀, B₁, T₁} : Finset (Fin N)) ⊆ zhTetFinset tp) ∧
      (∃ tp ∈ kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) b,
        ({B₀, T₀, T₁} : Finset (Fin N)) ⊆ zhTetFinset tp) := by
    intro N B₀ B₁ B₂ T₀ T₁ T₂ b
    refine ⟨?_, ⟨kstOrientFix (B₀, B₁, T₂, T₁) b, by simp [kstPrism3], ?_⟩,
      ⟨kstOrientFix (B₀, T₀, T₁, T₂) b, by simp [kstPrism3], ?_⟩⟩
    · intro tp htp S hsub hnB hnT
      simp only [kstPrism3, List.mem_cons, List.not_mem_nil, or_false] at htp
      rcases htp with rfl | rfl | rfl
      · left; rw [hOrientFinset] at hsub; intro x hx; have hx4 := hsub hx
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx4 ⊢
        rcases hx4 with rfl | rfl | rfl | rfl <;> tauto
      · left; rw [hOrientFinset] at hsub; intro x hx; have hx4 := hsub hx
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx4 ⊢
        rcases hx4 with rfl | rfl | rfl | rfl <;> tauto
      · right; rw [hOrientFinset] at hsub; intro x hx; have hx4 := hsub hx
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx4 ⊢
        rcases hx4 with rfl | rfl | rfl | rfl <;> tauto
    · rw [hOrientFinset]; intro x hx; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
    · rw [hOrientFinset]; intro x hx; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  have hPrismWall02 : ∀ {N : ℕ} (B₀ B₁ B₂ T₀ T₁ T₂ : Fin N) (b : Bool),
      (∀ tp ∈ kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) b, ∀ S : Finset (Fin N),
        S ⊆ zhTetFinset tp → B₁ ∉ S → T₁ ∉ S →
        S ⊆ ({B₀, B₂, T₂} : Finset (Fin N)) ∨ S ⊆ ({B₀, T₀, T₂} : Finset (Fin N))) ∧
      (∃ tp ∈ kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) b,
        ({B₀, B₂, T₂} : Finset (Fin N)) ⊆ zhTetFinset tp) ∧
      (∃ tp ∈ kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) b,
        ({B₀, T₀, T₂} : Finset (Fin N)) ⊆ zhTetFinset tp) := by
    intro N B₀ B₁ B₂ T₀ T₁ T₂ b
    refine ⟨?_, ⟨kstOrientFix (B₀, B₁, B₂, T₂) b, by simp [kstPrism3], ?_⟩,
      ⟨kstOrientFix (B₀, T₀, T₁, T₂) b, by simp [kstPrism3], ?_⟩⟩
    · intro tp htp S hsub hnB hnT
      simp only [kstPrism3, List.mem_cons, List.not_mem_nil, or_false] at htp
      rcases htp with rfl | rfl | rfl
      · left; rw [hOrientFinset] at hsub; intro x hx; have hx4 := hsub hx
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx4 ⊢
        rcases hx4 with rfl | rfl | rfl | rfl <;> tauto
      · left; rw [hOrientFinset] at hsub; intro x hx; have hx4 := hsub hx
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx4 ⊢
        rcases hx4 with rfl | rfl | rfl | rfl <;> tauto
      · right; rw [hOrientFinset] at hsub; intro x hx; have hx4 := hsub hx
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx4 ⊢
        rcases hx4 with rfl | rfl | rfl | rfl <;> tauto
    · rw [hOrientFinset]; intro x hx; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
    · rw [hOrientFinset]; intro x hx; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  have hPrismWall12 : ∀ {N : ℕ} (B₀ B₁ B₂ T₀ T₁ T₂ : Fin N) (b : Bool),
      (∀ tp ∈ kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) b, ∀ S : Finset (Fin N),
        S ⊆ zhTetFinset tp → B₀ ∉ S → T₀ ∉ S →
        S ⊆ ({B₁, B₂, T₂} : Finset (Fin N)) ∨ S ⊆ ({B₁, T₁, T₂} : Finset (Fin N))) ∧
      (∃ tp ∈ kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) b,
        ({B₁, B₂, T₂} : Finset (Fin N)) ⊆ zhTetFinset tp) ∧
      (∃ tp ∈ kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) b,
        ({B₁, T₁, T₂} : Finset (Fin N)) ⊆ zhTetFinset tp) := by
    intro N B₀ B₁ B₂ T₀ T₁ T₂ b
    refine ⟨?_, ⟨kstOrientFix (B₀, B₁, B₂, T₂) b, by simp [kstPrism3], ?_⟩,
      ⟨kstOrientFix (B₀, B₁, T₂, T₁) b, by simp [kstPrism3], ?_⟩⟩
    · intro tp htp S hsub hnB hnT
      simp only [kstPrism3, List.mem_cons, List.not_mem_nil, or_false] at htp
      rcases htp with rfl | rfl | rfl
      · left; rw [hOrientFinset] at hsub; intro x hx; have hx4 := hsub hx
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx4 ⊢
        rcases hx4 with rfl | rfl | rfl | rfl <;> tauto
      · right; rw [hOrientFinset] at hsub; intro x hx; have hx4 := hsub hx
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx4 ⊢
        rcases hx4 with rfl | rfl | rfl | rfl <;> tauto
      · right; rw [hOrientFinset] at hsub; intro x hx; have hx4 := hsub hx
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx4 ⊢
        rcases hx4 with rfl | rfl | rfl | rfl <;> tauto
    · rw [hOrientFinset]; intro x hx; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
    · rw [hOrientFinset]; intro x hx; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  have hPrismCol0 : ∀ {N : ℕ} (B₀ B₁ B₂ T₀ T₁ T₂ : Fin N) (b : Bool),
      (∀ tp ∈ kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) b, ∀ S : Finset (Fin N),
        S ⊆ zhTetFinset tp → B₁ ∉ S → B₂ ∉ S → T₁ ∉ S → T₂ ∉ S →
        S ⊆ ({B₀, T₀} : Finset (Fin N))) ∧
      (∃ tp ∈ kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) b,
        ({B₀, T₀} : Finset (Fin N)) ⊆ zhTetFinset tp) := by
    intro N B₀ B₁ B₂ T₀ T₁ T₂ b
    refine ⟨?_, kstOrientFix (B₀, T₀, T₁, T₂) b, by simp [kstPrism3], ?_⟩
    · intro tp htp S hsub hB1 hB2 hT1 hT2 x hx
      have hx6 := hPrismMem6 B₀ B₁ B₂ T₀ T₁ T₂ b htp (hsub hx)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hx6 with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
    · rw [hOrientFinset]; intro x hx; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  have hPrismCol1Real : ∀ {N : ℕ} (B₀ B₁ B₂ T₀ T₁ T₂ : Fin N) (b : Bool),
      ∃ tp ∈ kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) b,
        ({B₁, T₁} : Finset (Fin N)) ⊆ zhTetFinset tp := by
    intro N B₀ B₁ B₂ T₀ T₁ T₂ b
    refine ⟨kstOrientFix (B₀, B₁, T₂, T₁) b, by simp [kstPrism3], ?_⟩
    rw [hOrientFinset]; intro x hx; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  have hPrismCol2 : ∀ {N : ℕ} (B₀ B₁ B₂ T₀ T₁ T₂ : Fin N) (b : Bool),
      (∀ tp ∈ kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) b, ∀ S : Finset (Fin N),
        S ⊆ zhTetFinset tp → B₀ ∉ S → B₁ ∉ S → T₀ ∉ S → T₁ ∉ S →
        S ⊆ ({B₂, T₂} : Finset (Fin N))) ∧
      (∃ tp ∈ kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) b,
        ({B₂, T₂} : Finset (Fin N)) ⊆ zhTetFinset tp) := by
    intro N B₀ B₁ B₂ T₀ T₁ T₂ b
    refine ⟨?_, kstOrientFix (B₀, B₁, B₂, T₂) b, by simp [kstPrism3], ?_⟩
    · intro tp htp S hsub hB0 hB1 hT0 hT1 x hx
      have hx6 := hPrismMem6 B₀ B₁ B₂ T₀ T₁ T₂ b htp (hsub hx)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hx6 with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
    · rw [hOrientFinset]; intro x hx; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  have hPrismBaseCap : ∀ {N : ℕ} (B₀ B₁ B₂ T₀ T₁ T₂ : Fin N) (b : Bool),
      (∀ tp ∈ kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) b, ∀ S : Finset (Fin N),
        S ⊆ zhTetFinset tp → T₀ ∉ S → T₁ ∉ S → T₂ ∉ S →
        S ⊆ ({B₀, B₁, B₂} : Finset (Fin N))) ∧
      (∃ tp ∈ kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) b,
        ({B₀, B₁, B₂} : Finset (Fin N)) ⊆ zhTetFinset tp) := by
    intro N B₀ B₁ B₂ T₀ T₁ T₂ b
    refine ⟨?_, kstOrientFix (B₀, B₁, B₂, T₂) b, by simp [kstPrism3], ?_⟩
    · intro tp htp S hsub hT0 hT1 hT2 x hx
      have hx6 := hPrismMem6 B₀ B₁ B₂ T₀ T₁ T₂ b htp (hsub hx)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hx6 with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
    · rw [hOrientFinset]; intro x hx; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  have hPrismTopCap : ∀ {N : ℕ} (B₀ B₁ B₂ T₀ T₁ T₂ : Fin N) (b : Bool),
      (∀ tp ∈ kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) b, ∀ S : Finset (Fin N),
        S ⊆ zhTetFinset tp → B₀ ∉ S → B₁ ∉ S → B₂ ∉ S →
        S ⊆ ({T₀, T₁, T₂} : Finset (Fin N))) ∧
      (∃ tp ∈ kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) b,
        ({T₀, T₁, T₂} : Finset (Fin N)) ⊆ zhTetFinset tp) := by
    intro N B₀ B₁ B₂ T₀ T₁ T₂ b
    refine ⟨?_, kstOrientFix (B₀, T₀, T₁, T₂) b, by simp [kstPrism3], ?_⟩
    · intro tp htp S hsub hB0 hB1 hB2 x hx
      have hx6 := hPrismMem6 B₀ B₁ B₂ T₀ T₁ T₂ b htp (hsub hx)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hx6 with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
    · rw [hOrientFinset]; intro x hx; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  have hPairComm : ∀ {α : Type} [DecidableEq α] (a b : α), ({a, b} : Finset α) = {b, a} := by
    intro α _ a b; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hSub23_01 : ∀ {α : Type} [DecidableEq α] (a b c : α), ({a, b} : Finset α) ⊆ {a, b, c} := by
    intro α _ a b c x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  have hSub23_12 : ∀ {α : Type} [DecidableEq α] (a b c : α), ({b, c} : Finset α) ⊆ {a, b, c} := by
    intro α _ a b c x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  have hSub2_01 : ∀ {N : ℕ} (x₀ x₁ x₂ x₃ : Fin N) (b : Bool),
      ({x₀, x₁} : Finset (Fin N)) ⊆ zhTetFinset (kstOrientFix (x₀, x₁, x₂, x₃) b) := by
    intro N x₀ x₁ x₂ x₃ b; rw [hOrientFinset]; intro x hx
    simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  have hSub2_02 : ∀ {N : ℕ} (x₀ x₁ x₂ x₃ : Fin N) (b : Bool),
      ({x₀, x₂} : Finset (Fin N)) ⊆ zhTetFinset (kstOrientFix (x₀, x₁, x₂, x₃) b) := by
    intro N x₀ x₁ x₂ x₃ b; rw [hOrientFinset]; intro x hx
    simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  have hSub2_03 : ∀ {N : ℕ} (x₀ x₁ x₂ x₃ : Fin N) (b : Bool),
      ({x₀, x₃} : Finset (Fin N)) ⊆ zhTetFinset (kstOrientFix (x₀, x₁, x₂, x₃) b) := by
    intro N x₀ x₁ x₂ x₃ b; rw [hOrientFinset]; intro x hx
    simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  have hSub2_12 : ∀ {N : ℕ} (x₀ x₁ x₂ x₃ : Fin N) (b : Bool),
      ({x₁, x₂} : Finset (Fin N)) ⊆ zhTetFinset (kstOrientFix (x₀, x₁, x₂, x₃) b) := by
    intro N x₀ x₁ x₂ x₃ b; rw [hOrientFinset]; intro x hx
    simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  have hSub2_13 : ∀ {N : ℕ} (x₀ x₁ x₂ x₃ : Fin N) (b : Bool),
      ({x₁, x₃} : Finset (Fin N)) ⊆ zhTetFinset (kstOrientFix (x₀, x₁, x₂, x₃) b) := by
    intro N x₀ x₁ x₂ x₃ b; rw [hOrientFinset]; intro x hx
    simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  have hSub2_23 : ∀ {N : ℕ} (x₀ x₁ x₂ x₃ : Fin N) (b : Bool),
      ({x₂, x₃} : Finset (Fin N)) ⊆ zhTetFinset (kstOrientFix (x₀, x₁, x₂, x₃) b) := by
    intro N x₀ x₁ x₂ x₃ b; rw [hOrientFinset]; intro x hx
    simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  have hTopSingle01 : ∀ {N : ℕ} (x₀ x₁ x₂ q : Fin N) (b : Bool),
      (∀ S : Finset (Fin N),
        S ⊆ zhTetFinset (kstOrientFix (x₀, x₁, x₂, q) b) → x₂ ∉ S → S ⊆ {x₀, x₁, q}) ∧
      ({x₀, x₁, q} : Finset (Fin N)) ⊆ zhTetFinset (kstOrientFix (x₀, x₁, x₂, q) b) := by
    intro N x₀ x₁ x₂ q b; rw [hOrientFinset]; refine ⟨fun S hS hn x hx => ?_, fun x hx => ?_⟩
    · have hx4 := hS hx; have hne : x ≠ x₂ := fun h => hn (h ▸ hx)
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx4 ⊢; tauto
    · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  have hTopSingle02 : ∀ {N : ℕ} (x₀ x₁ x₂ q : Fin N) (b : Bool),
      (∀ S : Finset (Fin N),
        S ⊆ zhTetFinset (kstOrientFix (x₀, x₁, x₂, q) b) → x₁ ∉ S → S ⊆ {x₀, x₂, q}) ∧
      ({x₀, x₂, q} : Finset (Fin N)) ⊆ zhTetFinset (kstOrientFix (x₀, x₁, x₂, q) b) := by
    intro N x₀ x₁ x₂ q b; rw [hOrientFinset]; refine ⟨fun S hS hn x hx => ?_, fun x hx => ?_⟩
    · have hx4 := hS hx; have hne : x ≠ x₁ := fun h => hn (h ▸ hx)
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx4 ⊢; tauto
    · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  have hTopSingle12 : ∀ {N : ℕ} (x₀ x₁ x₂ q : Fin N) (b : Bool),
      (∀ S : Finset (Fin N),
        S ⊆ zhTetFinset (kstOrientFix (x₀, x₁, x₂, q) b) → x₀ ∉ S → S ⊆ {x₁, x₂, q}) ∧
      ({x₁, x₂, q} : Finset (Fin N)) ⊆ zhTetFinset (kstOrientFix (x₀, x₁, x₂, q) b) := by
    intro N x₀ x₁ x₂ q b; rw [hOrientFinset]; refine ⟨fun S hS hn x hx => ?_, fun x hx => ?_⟩
    · have hx4 := hS hx; have hne : x ≠ x₀ := fun h => hn (h ▸ hx)
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx4 ⊢; tauto
    · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  have hBotSingle01 : ∀ {N : ℕ} (p x₀ x₁ x₂ : Fin N) (b : Bool),
      (∀ S : Finset (Fin N),
        S ⊆ zhTetFinset (kstOrientFix (p, x₀, x₁, x₂) b) → x₂ ∉ S → S ⊆ {x₀, x₁, p}) ∧
      ({x₀, x₁, p} : Finset (Fin N)) ⊆ zhTetFinset (kstOrientFix (p, x₀, x₁, x₂) b) := by
    intro N p x₀ x₁ x₂ b; rw [hOrientFinset]; refine ⟨fun S hS hn x hx => ?_, fun x hx => ?_⟩
    · have hx4 := hS hx; have hne : x ≠ x₂ := fun h => hn (h ▸ hx)
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx4 ⊢; tauto
    · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  have hBotSingle02 : ∀ {N : ℕ} (p x₀ x₁ x₂ : Fin N) (b : Bool),
      (∀ S : Finset (Fin N),
        S ⊆ zhTetFinset (kstOrientFix (p, x₀, x₁, x₂) b) → x₁ ∉ S → S ⊆ {x₀, x₂, p}) ∧
      ({x₀, x₂, p} : Finset (Fin N)) ⊆ zhTetFinset (kstOrientFix (p, x₀, x₁, x₂) b) := by
    intro N p x₀ x₁ x₂ b; rw [hOrientFinset]; refine ⟨fun S hS hn x hx => ?_, fun x hx => ?_⟩
    · have hx4 := hS hx; have hne : x ≠ x₁ := fun h => hn (h ▸ hx)
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx4 ⊢; tauto
    · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  have hBotSingle12 : ∀ {N : ℕ} (p x₀ x₁ x₂ : Fin N) (b : Bool),
      (∀ S : Finset (Fin N),
        S ⊆ zhTetFinset (kstOrientFix (p, x₀, x₁, x₂) b) → x₀ ∉ S → S ⊆ {x₁, x₂, p}) ∧
      ({x₁, x₂, p} : Finset (Fin N)) ⊆ zhTetFinset (kstOrientFix (p, x₀, x₁, x₂) b) := by
    intro N p x₀ x₁ x₂ b; rw [hOrientFinset]; refine ⟨fun S hS hn x hx => ?_, fun x hx => ?_⟩
    · have hx4 := hS hx; have hne : x ≠ x₀ := fun h => hn (h ▸ hx)
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx4 ⊢; tauto
    · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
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
      exact List.find?_eq_none.mp hfind ⟨k, hk⟩ (List.mem_finRange ⟨k, hk⟩) (beq_iff_eq.mpr hget)
  have hGridLex : ∀ (n : ℕ),
      let lexLt (p q : Fin n × Fin n) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)
      List.Pairwise lexLt
        ((List.finRange n).flatMap fun a => (List.finRange n).map fun b => (a, b)) := by
    intro n lexLt
    rw [List.pairwise_flatMap]
    refine ⟨fun a _ => List.pairwise_map.mpr ((List.pairwise_lt_finRange n).imp (fun h => Or.inr ⟨rfl, h⟩)),
      (List.pairwise_lt_finRange n).imp (fun ha p hp q hq => ?_)⟩
    rcases List.mem_map.mp hp with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hq with ⟨_, _, rfl⟩
    exact Or.inl ha
  have hDecMem : ∀ (n : ℕ) (P : Fin n → Prop) (x : Fin n),
      x ∈ (List.finRange n).filter (fun v => @decide (P v) (Classical.propDecidable _)) ↔ P x := by
    intro n P x
    rw [List.mem_filter]
    simp only [List.mem_finRange, true_and]
    exact @decide_eq_true_iff (P x) (Classical.propDecidable _)
  have hClassifyInter : ∀ (n : ℕ) (s₁ s₂ : Finset (Fin n)) (P Q : Fin n → Prop),
      s₁.card = 4 → s₂.card = 4 →
      (∀ v ∈ s₁ ∩ s₂, P v ∨ Q v) →
      (∀ v ∈ s₁ ∩ s₂, ¬ (P v ∧ Q v)) →
      s₁ = s₂ ∨
      (∀ v ∈ s₁ ∩ s₂, P v) ∨
      (∀ v ∈ s₁ ∩ s₂, Q v) ∨
      (∃ a b : Fin n, s₁ ∩ s₂ = {a, b} ∧ P a ∧ Q b) ∨
      (∃ p₀ p₁ q₀ : Fin n, s₁ ∩ s₂ = {p₀, p₁, q₀} ∧ p₀ < p₁ ∧ P p₀ ∧ P p₁ ∧ Q q₀) ∨
      (∃ p₀ q₀ q₁ : Fin n, s₁ ∩ s₂ = {p₀, q₀, q₁} ∧ q₀ < q₁ ∧ P p₀ ∧ Q q₀ ∧ Q q₁) := by
    intro n s₁ s₂ P Q hc1 hc2 hPQ hDisjPQ
    by_cases hEq : s₁ = s₂
    · exact Or.inl hEq
    · right
      let F : Finset (Fin n) := s₁ ∩ s₂
      have hF_le3 : F.card ≤ 3 := by
        by_contra hgt
        have hge4 : 4 ≤ F.card := by omega
        have heq1 : F = s₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have heq2 : F = s₂ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        exact hEq (heq1.symm.trans heq2)
      let A_F : List (Fin n) :=
        (List.finRange n).filter (fun v => @decide (v ∈ F ∧ P v) (Classical.propDecidable _))
      let B_F : List (Fin n) :=
        (List.finRange n).filter (fun v => @decide (v ∈ F ∧ Q v) (Classical.propDecidable _))
      have hMemAF : ∀ v : Fin n, v ∈ A_F ↔ v ∈ F ∧ P v := fun v => hDecMem n _ v
      have hMemBF : ∀ v : Fin n, v ∈ B_F ↔ v ∈ F ∧ Q v := fun v => hDecMem n _ v
      have hNodAF : A_F.Nodup := (List.nodup_finRange n).filter _
      have hNodBF : B_F.Nodup := (List.nodup_finRange n).filter _
      have hPairAF : List.Pairwise (· < ·) A_F := (List.pairwise_lt_finRange n).filter _
      have hPairBF : List.Pairwise (· < ·) B_F := (List.pairwise_lt_finRange n).filter _
      have hDisjAB : Disjoint A_F.toFinset B_F.toFinset := by
        rw [Finset.disjoint_left]
        intro v hvA hvB
        rw [List.mem_toFinset, hMemAF] at hvA
        rw [List.mem_toFinset, hMemBF] at hvB
        exact hDisjPQ v hvA.1 ⟨hvA.2, hvB.2⟩
      have hUnionAB : A_F.toFinset ∪ B_F.toFinset = s₁ ∩ s₂ := by
        ext v
        simp only [Finset.mem_union, List.mem_toFinset, hMemAF, hMemBF]
        refine ⟨fun h => ?_, fun hv => ?_⟩
        · rcases h with ⟨hv, _⟩ | ⟨hv, _⟩ <;> exact hv
        · rcases hPQ v hv with hp | hq
          · exact Or.inl ⟨hv, hp⟩
          · exact Or.inr ⟨hv, hq⟩
      have hLenLE : A_F.length + B_F.length ≤ 3 := by
        have hcF : (A_F.toFinset ∪ B_F.toFinset).card = F.card := congrArg Finset.card hUnionAB
        rw [Finset.card_union_of_disjoint hDisjAB, List.toFinset_card_of_nodup hNodAF,
            List.toFinset_card_of_nodup hNodBF] at hcF
        omega
      rcases hAF : A_F with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, restA⟩⟩⟩⟩
      · right; left
        intro v hv
        rw [← hUnionAB, hAF] at hv
        simp only [List.toFinset_nil, Finset.empty_union, List.mem_toFinset] at hv
        exact ((hMemBF v).mp hv).2
      · rw [hAF] at hLenLE
        rcases hBF : B_F with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, restB⟩⟩⟩
        · left
          intro v hv
          rw [← hUnionAB, hBF] at hv
          simp only [List.toFinset_nil, Finset.union_empty, List.mem_toFinset] at hv
          exact ((hMemAF v).mp hv).2
        · right; right; left
          refine ⟨a₀, b₀, ?_, ((hMemAF a₀).mp (by rw [hAF]; simp)).2,
            ((hMemBF b₀).mp (by rw [hBF]; simp)).2⟩
          rw [← hUnionAB, hAF, hBF]
          ext v; simp
        · right; right; right; right
          rw [hBF] at hPairBF
          refine ⟨a₀, b₀, b₁, ?_, (List.pairwise_cons.mp hPairBF).1 b₁ (by simp),
            ((hMemAF a₀).mp (by rw [hAF]; simp)).2,
            ((hMemBF b₀).mp (by rw [hBF]; simp)).2,
            ((hMemBF b₁).mp (by rw [hBF]; simp)).2⟩
          rw [← hUnionAB, hAF, hBF]
          ext v; simp; tauto
        · rw [hBF] at hLenLE; simp only [List.length] at hLenLE; omega
      · rw [hAF] at hLenLE hPairAF
        rcases hBF : B_F with _ | ⟨b₀, _ | ⟨b₁, restB⟩⟩
        · left
          intro v hv
          rw [← hUnionAB, hBF] at hv
          simp only [List.toFinset_nil, Finset.union_empty, List.mem_toFinset] at hv
          exact ((hMemAF v).mp hv).2
        · right; right; right; left
          refine ⟨a₀, a₁, b₀, ?_, (List.pairwise_cons.mp hPairAF).1 a₁ (by simp),
            ((hMemAF a₀).mp (by rw [hAF]; simp)).2,
            ((hMemAF a₁).mp (by rw [hAF]; simp)).2,
            ((hMemBF b₀).mp (by rw [hBF]; simp)).2⟩
          rw [← hUnionAB, hAF, hBF]
          ext v; simp
        · rw [hBF] at hLenLE; simp only [List.length] at hLenLE; omega
      · rw [hAF] at hLenLE
        rcases hBF : B_F with _ | ⟨b₀, restB⟩
        · left
          intro v hv
          rw [← hUnionAB, hBF] at hv
          simp only [List.toFinset_nil, Finset.union_empty, List.mem_toFinset] at hv
          exact ((hMemAF v).mp hv).2
        · rw [hBF] at hLenLE; simp only [List.length] at hLenLE; omega
      · rw [hAF] at hLenLE; simp only [List.length] at hLenLE; omega
  intro M u c_star ε_star hε hCard4 hAvoid
  dsimp only [pecsBandMan, pecsBandProj]
  let E := pecsBandCrossEdges M u c_star ε_star
  let R := E.length
  let N_n := pecsBandNumVerts M u c_star ε_star
  obtain ⟨C, hC_def⟩ :
      ∃ f : Fin R → Fin 5 → Fin N_n, pecsBandCutFin M u c_star ε_star = f := ⟨_, rfl⟩
  obtain ⟨O, hO_def⟩ :
      ∃ g : Fin M.n → Fin N_n, pecsBandOrigFin M u c_star ε_star = g := ⟨_, rfl⟩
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
  obtain ⟨tets_sl, hTets_sl⟩ :
      ∃ l : List (Fin N_n × Fin N_n × Fin N_n × Fin N_n),
        M.tets.flatMap (pecsBandEmitTets M u c_star ε_star) = l := ⟨_, rfl⟩
  rw [hTets_sl]
  have hMemTetsSl : ∀ t', t' ∈ tets_sl ↔ ∃ t ∈ M.tets, t' ∈ pecsBandEmitTets M u c_star ε_star t := by
    intro t'; rw [← hTets_sl, List.mem_flatMap]
  clear hTets_sl

  
  have hC_val : ∀ (r : Fin R) (m : Fin 5), (C r m).val = 5 * r.val + m.val := by
    intro r m; rw [← hC_def]; rfl
  have hO_val : ∀ (v : Fin M.n), (O v).val = 5 * R + v.val := by
    intro v; rw [← hO_def]; rfl
  have hC_lt : ∀ (r : Fin R) (m : Fin 5), (C r m).val < 5 * R := by
    intro r m; rw [hC_val]; have := r.isLt; have := m.isLt; omega
  have hO_ge : ∀ (v : Fin M.n), 5 * R ≤ (O v).val := by
    intro v; rw [hO_val]; omega
  have hC_ne_O : ∀ (r : Fin R) (m : Fin 5) (v : Fin M.n), C r m ≠ O v := by
    intro r m v h; have h1 := hC_lt r m; have h2 := hO_ge v; rw [h] at h1; omega
  have hC_inj : ∀ {r₁ r₂ : Fin R} {m₁ m₂ : Fin 5},
      C r₁ m₁ = C r₂ m₂ → r₁ = r₂ ∧ m₁ = m₂ := by
    intro r₁ r₂ m₁ m₂ h
    have hv : 5 * r₁.val + m₁.val = 5 * r₂.val + m₂.val := by
      rw [← hC_val, ← hC_val, h]
    have := m₁.isLt; have := m₂.isLt
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  have hO_inj : ∀ {v₁ v₂ : Fin M.n}, O v₁ = O v₂ → v₁ = v₂ := by
    intro v₁ v₂ h
    have hv : 5 * R + v₁.val = 5 * R + v₂.val := by
      rw [← hO_val, ← hO_val, h]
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
  have hPairE : List.Pairwise lexLt E := (hGridLex M.n).filter _
  have hE_inj : ∀ {r₁ r₂ : Fin R},
      E[r₁.val]'r₁.isLt = E[r₂.val]'r₂.isLt → r₁ = r₂ := by
    intro r₁ r₂ heq
    by_cases h1 : r₁.val < r₂.val
    · exfalso
      have hlex := List.pairwise_iff_getElem.mp hPairE r₁.val r₂.val r₁.isLt r₂.isLt h1
      rw [heq] at hlex; exact hLexIrrefl _ hlex
    · by_cases h2 : r₁.val = r₂.val
      · exact Fin.ext h2
      · exfalso
        have hgt : r₂.val < r₁.val := by omega
        have hlex := List.pairwise_iff_getElem.mp hPairE r₂.val r₁.val r₂.isLt r₁.isLt hgt
        rw [heq] at hlex; exact hLexIrrefl _ hlex
  clear hGridLex lexLt hLexIrrefl hPairE

  
  let A_of (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n) : List (Fin M.n) :=
    (List.finRange M.n).filter
      (fun v => @decide (v ∈ zhTetFinset t ∧ u v < c_star - 2 * ε_star) (Classical.propDecidable _))
  let Bp_of (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n) : List (Fin M.n) :=
    (List.finRange M.n).filter
      (fun v => @decide (v ∈ zhTetFinset t ∧ c_star + 2 * ε_star < u v) (Classical.propDecidable _))
  have hEmitDef : ∀ t : Fin M.n × Fin M.n × Fin M.n × Fin M.n,
      pecsBandEmitTets M u c_star ε_star t =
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
        | _, _ => [] := by
    intro t; rw [← hC_def, ← hO_def]; rfl
  have hLenSum4 : ∀ t ∈ M.tets,
      (A_of t).Nodup ∧ (Bp_of t).Nodup ∧
      List.Pairwise (· < ·) (A_of t) ∧ List.Pairwise (· < ·) (Bp_of t) ∧
      (A_of t).toFinset ∪ (Bp_of t).toFinset = zhTetFinset t ∧
      (A_of t).length + (Bp_of t).length = 4 := by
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
      rw [Finset.disjoint_left]; intro v hvA hvB
      rw [List.mem_toFinset, hMemA] at hvA; rw [List.mem_toFinset, hMemBp] at hvB; linarith
    have hUnionAB : (A_of t).toFinset ∪ (Bp_of t).toFinset = zhTetFinset t := by
      ext v; simp only [Finset.mem_union, List.mem_toFinset, hMemA, hMemBp]
      refine ⟨fun h => ?_, fun hv => ?_⟩
      · rcases h with ⟨hv, _⟩ | ⟨hv, _⟩ <;> exact hv
      · rcases hAvoid' v with hlo | hhi
        · exact Or.inl ⟨hv, hlo⟩
        · exact Or.inr ⟨hv, hhi⟩
    have hLenSum : (A_of t).length + (Bp_of t).length = 4 := by
      have hcard := hCard4 t ht
      rw [← hUnionAB, Finset.card_union_of_disjoint hDisjAB,
          List.toFinset_card_of_nodup hNodA, List.toFinset_card_of_nodup hNodBp] at hcard
      exact hcard
    exact ⟨hNodA, hNodBp, hPairA, hPairBp, hUnionAB, hLenSum⟩

  have hEqSetMap : ∀ {t₁ t₂ : Fin M.n × Fin M.n × Fin M.n × Fin M.n},
      t₁ ∈ M.tets → zhTetFinset t₁ = zhTetFinset t₂ →
      (pecsBandEmitTets M u c_star ε_star t₁).map zhTetFinset =
        (pecsBandEmitTets M u c_star ε_star t₂).map zhTetFinset := by
    intro t₁ t₂ ht₁ hSetEq
    have hA_eq : A_of t₂ = A_of t₁ := by dsimp only [A_of]; rw [← hSetEq]
    have hBp_eq : Bp_of t₂ = Bp_of t₁ := by dsimp only [Bp_of]; rw [← hSetEq]
    have hLenSum := (hLenSum4 t₁ ht₁).2.2.2.2.2
    rw [hEmitDef t₁, hEmitDef t₂, hA_eq, hBp_eq]
    rcases hA : A_of t₁ with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | ⟨a₄, restA⟩⟩⟩⟩⟩
    · rw [hA] at hLenSum
      rcases hBp : Bp_of t₁ with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, _ | ⟨b₄, restB⟩⟩⟩⟩⟩ <;>
        (rw [hBp] at hLenSum; try (simp only [List.length] at hLenSum; omega))
      dsimp only
      simp only [List.map_cons, List.map_nil, hMapTetEqImage, hSetEq]
    · rw [hA] at hLenSum
      rcases hBp : Bp_of t₁ with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, restB⟩⟩⟩⟩ <;>
        (rw [hBp] at hLenSum; try (simp only [List.length] at hLenSum; omega))
      dsimp only
      cases kstFindFin E (a₀, b₀) <;> cases kstFindFin E (a₀, b₁) <;> cases kstFindFin E (a₀, b₂) <;>
        simp only [List.map_append, List.map_flatMap, List.map_cons, List.map_nil,
          hOrientFinset, hPrismMapFinset]
    · rw [hA] at hLenSum
      rcases hBp : Bp_of t₁ with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, restB⟩⟩⟩ <;>
        (rw [hBp] at hLenSum; try (simp only [List.length] at hLenSum; omega))
      dsimp only
      cases kstFindFin E (a₀, b₀) <;> cases kstFindFin E (a₀, b₁) <;>
        cases kstFindFin E (a₁, b₀) <;> cases kstFindFin E (a₁, b₁) <;>
        simp only [List.map_append, List.map_flatMap, List.map_cons, List.map_nil,
          hOrientFinset, hPrismMapFinset]
    · rw [hA] at hLenSum
      rcases hBp : Bp_of t₁ with _ | ⟨b₀, _ | ⟨b₁, restB⟩⟩ <;>
        (rw [hBp] at hLenSum; try (simp only [List.length] at hLenSum; omega))
      dsimp only
      cases kstFindFin E (a₀, b₀) <;> cases kstFindFin E (a₁, b₀) <;> cases kstFindFin E (a₂, b₀) <;>
        simp only [List.map_append, List.map_flatMap, List.map_cons, List.map_nil,
          hOrientFinset, hPrismMapFinset]
    · rw [hA] at hLenSum
      rcases hBp : Bp_of t₁ with _ | ⟨b₀, restB⟩ <;>
        (rw [hBp] at hLenSum; try (simp only [List.length] at hLenSum; omega))
      dsimp only
      simp only [List.map_cons, List.map_nil, hMapTetEqImage, hSetEq]
    · exfalso
      rw [hA] at hLenSum
      have hge5 : 5 ≤ (a₀ :: a₁ :: a₂ :: a₃ :: a₄ :: restA).length := by simp
      omega

  have hSplit5 : ∀ t ∈ M.tets,
      ((∀ v ∈ zhTetFinset t, u v < c_lo) ∧
        pecsBandEmitTets M u c_star ε_star t = [(O t.1, O t.2.1, O t.2.2.1, O t.2.2.2)]) ∨
      ((∀ v ∈ zhTetFinset t, c_hi < u v) ∧
        pecsBandEmitTets M u c_star ε_star t = [(O t.1, O t.2.1, O t.2.2.1, O t.2.2.2)]) ∨
      (∃ (a₀ b₀ b₁ b₂ : Fin M.n) (r₀ r₁ r₂ : Fin R) (posPar : Bool),
        b₀ < b₁ ∧ b₁ < b₂ ∧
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
        a₀ < a₁ ∧ a₁ < a₂ ∧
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
        a₀ < a₁ ∧ b₀ < b₁ ∧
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
    obtain ⟨_, _, hPairA, hPairBp, hUnionAB, hLenSum⟩ := hLenSum4 t ht
    rcases hA : A_of t with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | ⟨a₄, restA⟩⟩⟩⟩⟩
    · rw [hA] at hLenSum
      rcases hBp : Bp_of t with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, _ | ⟨b₄, restB⟩⟩⟩⟩⟩ <;>
        (rw [hBp] at hLenSum; try (simp only [List.length] at hLenSum; omega))
      refine Or.inr (Or.inl ⟨?_, ?_⟩)
      · intro v hv
        rw [← hUnionAB, hA] at hv
        simp only [List.toFinset_nil, Finset.empty_union, List.mem_toFinset] at hv
        exact ((hMemBp v).mp hv).2
      · rw [hEmitDef, hA, hBp]
    · rw [hA] at hLenSum
      rcases hBp : Bp_of t with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, restB⟩⟩⟩⟩ <;>
        (rw [hBp] at hLenSum; try (simp only [List.length] at hLenSum; omega))
      rw [hBp] at hPairBp
      have hb01 : b₀ < b₁ := (List.pairwise_cons.mp hPairBp).1 b₁ (by simp)
      have hb12 : b₁ < b₂ := (List.pairwise_cons.mp (List.pairwise_cons.mp hPairBp).2).1 b₂ (by simp)
      have ha₀_m := (hMemA a₀).mp (by rw [hA]; simp)
      have hb₀_m := (hMemBp b₀).mp (by rw [hBp]; simp)
      have hb₁_m := (hMemBp b₁).mp (by rw [hBp]; simp)
      have hb₂_m := (hMemBp b₂).mp (by rw [hBp]; simp)
      obtain ⟨r₀, hr₀, hEr₀⟩ := hFindMem E (a₀, b₀)
        ((hMemE (a₀, b₀)).mpr ⟨ha₀_m.2, hb₀_m.2, t, ht, ha₀_m.1, hb₀_m.1⟩)
      obtain ⟨r₁, hr₁, hEr₁⟩ := hFindMem E (a₀, b₁)
        ((hMemE (a₀, b₁)).mpr ⟨ha₀_m.2, hb₁_m.2, t, ht, ha₀_m.1, hb₁_m.1⟩)
      obtain ⟨r₂, hr₂, hEr₂⟩ := hFindMem E (a₀, b₂)
        ((hMemE (a₀, b₂)).mpr ⟨ha₀_m.2, hb₂_m.2, t, ht, ha₀_m.1, hb₂_m.1⟩)
      have hs_eq : zhTetFinset t = {a₀, b₀, b₁, b₂} := by
        rw [← hUnionAB, hA, hBp]; ext v; simp; tauto
      refine Or.inr (Or.inr (Or.inl ⟨a₀, b₀, b₁, b₂, r₀, r₁, r₂,
        decide (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2 =
          kstInvCount4 a₀.val b₀.val b₁.val b₂.val % 2),
        hb01, hb12, ha₀_m.2, hb₀_m.2, hb₁_m.2, hb₂_m.2, hs_eq, hEr₀, hEr₁, hEr₂, ?_⟩))
      rw [hEmitDef, hA, hBp]; dsimp only; rw [hr₀, hr₁, hr₂]
    · rw [hA] at hLenSum hPairA
      rcases hBp : Bp_of t with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, restB⟩⟩⟩ <;>
        (rw [hBp] at hLenSum; try (simp only [List.length] at hLenSum; omega))
      rw [hBp] at hPairBp
      have ha01 : a₀ < a₁ := (List.pairwise_cons.mp hPairA).1 a₁ (by simp)
      have hb01 : b₀ < b₁ := (List.pairwise_cons.mp hPairBp).1 b₁ (by simp)
      have ha₀_m := (hMemA a₀).mp (by rw [hA]; simp)
      have ha₁_m := (hMemA a₁).mp (by rw [hA]; simp)
      have hb₀_m := (hMemBp b₀).mp (by rw [hBp]; simp)
      have hb₁_m := (hMemBp b₁).mp (by rw [hBp]; simp)
      obtain ⟨r₀₀, hr₀₀, hEr₀₀⟩ := hFindMem E (a₀, b₀)
        ((hMemE (a₀, b₀)).mpr ⟨ha₀_m.2, hb₀_m.2, t, ht, ha₀_m.1, hb₀_m.1⟩)
      obtain ⟨r₀₁, hr₀₁, hEr₀₁⟩ := hFindMem E (a₀, b₁)
        ((hMemE (a₀, b₁)).mpr ⟨ha₀_m.2, hb₁_m.2, t, ht, ha₀_m.1, hb₁_m.1⟩)
      obtain ⟨r₁₀, hr₁₀, hEr₁₀⟩ := hFindMem E (a₁, b₀)
        ((hMemE (a₁, b₀)).mpr ⟨ha₁_m.2, hb₀_m.2, t, ht, ha₁_m.1, hb₀_m.1⟩)
      obtain ⟨r₁₁, hr₁₁, hEr₁₁⟩ := hFindMem E (a₁, b₁)
        ((hMemE (a₁, b₁)).mpr ⟨ha₁_m.2, hb₁_m.2, t, ht, ha₁_m.1, hb₁_m.1⟩)
      have hs_eq : zhTetFinset t = {a₀, a₁, b₀, b₁} := by
        rw [← hUnionAB, hA, hBp]; ext v; simp; tauto
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨a₀, a₁, b₀, b₁, r₀₀, r₀₁, r₁₀, r₁₁,
        decide (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2 =
          kstInvCount4 a₀.val a₁.val b₀.val b₁.val % 2),
        ha01, hb01, ha₀_m.2, ha₁_m.2, hb₀_m.2, hb₁_m.2, hs_eq, hEr₀₀, hEr₀₁, hEr₁₀, hEr₁₁, ?_⟩)))
      rw [hEmitDef, hA, hBp]; dsimp only; rw [hr₀₀, hr₀₁, hr₁₀, hr₁₁]
    · rw [hA] at hLenSum hPairA
      rcases hBp : Bp_of t with _ | ⟨b₀, _ | ⟨b₁, restB⟩⟩ <;>
        (rw [hBp] at hLenSum; try (simp only [List.length] at hLenSum; omega))
      have ha01 : a₀ < a₁ := (List.pairwise_cons.mp hPairA).1 a₁ (by simp)
      have ha12 : a₁ < a₂ := (List.pairwise_cons.mp (List.pairwise_cons.mp hPairA).2).1 a₂ (by simp)
      have ha₀_m := (hMemA a₀).mp (by rw [hA]; simp)
      have ha₁_m := (hMemA a₁).mp (by rw [hA]; simp)
      have ha₂_m := (hMemA a₂).mp (by rw [hA]; simp)
      have hb₀_m := (hMemBp b₀).mp (by rw [hBp]; simp)
      obtain ⟨r₀, hr₀, hEr₀⟩ := hFindMem E (a₀, b₀)
        ((hMemE (a₀, b₀)).mpr ⟨ha₀_m.2, hb₀_m.2, t, ht, ha₀_m.1, hb₀_m.1⟩)
      obtain ⟨r₁, hr₁, hEr₁⟩ := hFindMem E (a₁, b₀)
        ((hMemE (a₁, b₀)).mpr ⟨ha₁_m.2, hb₀_m.2, t, ht, ha₁_m.1, hb₀_m.1⟩)
      obtain ⟨r₂, hr₂, hEr₂⟩ := hFindMem E (a₂, b₀)
        ((hMemE (a₂, b₀)).mpr ⟨ha₂_m.2, hb₀_m.2, t, ht, ha₂_m.1, hb₀_m.1⟩)
      have hs_eq : zhTetFinset t = {a₀, a₁, a₂, b₀} := by
        rw [← hUnionAB, hA, hBp]; ext v; simp
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨a₀, a₁, a₂, b₀, r₀, r₁, r₂,
        decide (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2 =
          kstInvCount4 a₀.val a₁.val a₂.val b₀.val % 2),
        ha01, ha12, ha₀_m.2, ha₁_m.2, ha₂_m.2, hb₀_m.2, hs_eq, hEr₀, hEr₁, hEr₂, ?_⟩)))
      rw [hEmitDef, hA, hBp]; dsimp only; rw [hr₀, hr₁, hr₂]
    · rw [hA] at hLenSum
      rcases hBp : Bp_of t with _ | ⟨b₀, restB⟩ <;>
        (rw [hBp] at hLenSum; try (simp only [List.length] at hLenSum; omega))
      refine Or.inl ⟨?_, ?_⟩
      · intro v hv
        rw [← hUnionAB, hBp] at hv
        simp only [List.toFinset_nil, Finset.union_empty, List.mem_toFinset] at hv
        exact ((hMemA v).mp hv).2
      · rw [hEmitDef, hA, hBp]
    · rw [hA] at hLenSum; simp only [List.length] at hLenSum; omega
  clear A_of Bp_of hEmitDef hLenSum4 hFindSome hDecMem

  
  let okVert (s : Finset (Fin M.n)) (w' : Fin N_n) : Prop :=
    (∀ v : Fin M.n, w' = O v → v ∈ s) ∧
    (∀ (r : Fin R) (m : Fin 5), w' = C r m → (E[r.val]'r.isLt).1 ∈ s ∧ (E[r.val]'r.isLt).2 ∈ s)
  have hOkO : ∀ {s : Finset (Fin M.n)} {v : Fin M.n}, v ∈ s → okVert s (O v) := by
    intro s v hv
    refine ⟨fun v' h => (hO_inj h.symm) ▸ hv, fun r m h => absurd h.symm (hC_ne_O r m v)⟩
  have hOkC : ∀ {s : Finset (Fin M.n)} {r : Fin R} {a b : Fin M.n},
      E[r.val]'r.isLt = (a, b) → a ∈ s → b ∈ s → ∀ m : Fin 5, okVert s (C r m) := by
    intro s r a b hEr ha hb m
    refine ⟨fun v h => absurd h (hC_ne_O r m v), fun r' m' h => ?_⟩
    have hr_eq : r' = r := (hC_inj h.symm).1
    subst hr_eq; rw [hEr]; exact ⟨ha, hb⟩
  have hOkPrism : ∀ {s : Finset (Fin M.n)} {B₀ B₁ B₂ T₀ T₁ T₂ : Fin N_n} {b : Bool},
      okVert s B₀ → okVert s B₁ → okVert s B₂ → okVert s T₀ → okVert s T₁ → okVert s T₂ →
      ∀ tp ∈ kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) b, ∀ w' ∈ zhTetFinset tp, okVert s w' := by
    intro s B₀ B₁ B₂ T₀ T₁ T₂ b h0 h1 h2 h3 h4 h5 tp htp w' hw'
    rcases hPrismMem6 B₀ B₁ B₂ T₀ T₁ T₂ b htp hw' with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hEmitCoarseSupp : ∀ t ∈ M.tets, ∀ tp ∈ pecsBandEmitTets M u c_star ε_star t,
      ∀ w' ∈ zhTetFinset tp, okVert (zhTetFinset t) w' := by
    intro t ht tp htp w' hw'
    rcases hSplit5 t ht with ⟨_, hE0⟩ | ⟨_, hE0⟩ |
        ⟨a₀, b₀, b₁, b₂, r₀, r₁, r₂, posPar, _, _, _, _, _, _, hs_eq, hEr₀, hEr₁, hEr₂, hE0⟩ |
        ⟨a₀, a₁, a₂, b₀, r₀, r₁, r₂, posPar, _, _, _, _, _, _, hs_eq, hEr₀, hEr₁, hEr₂, hE0⟩ |
        ⟨a₀, a₁, b₀, b₁, r₀₀, r₀₁, r₁₀, r₁₁, posPar, _, _, _, _, _, _, hs_eq, hEr₀₀, hEr₀₁, hEr₁₀, hEr₁₁, hE0⟩
    · rw [hE0, List.mem_singleton] at htp; subst htp
      rw [hMapTetEqImage, Finset.mem_image] at hw'
      rcases hw' with ⟨v, hv, rfl⟩; exact hOkO hv
    · rw [hE0, List.mem_singleton] at htp; subst htp
      rw [hMapTetEqImage, Finset.mem_image] at hw'
      rcases hw' with ⟨v, hv, rfl⟩; exact hOkO hv
    · rw [hE0] at htp; rw [hs_eq]
      have ha0 : a₀ ∈ ({a₀, b₀, b₁, b₂} : Finset (Fin M.n)) := by simp
      have hb0 : b₀ ∈ ({a₀, b₀, b₁, b₂} : Finset (Fin M.n)) := by simp
      have hb1 : b₁ ∈ ({a₀, b₀, b₁, b₂} : Finset (Fin M.n)) := by simp
      have hb2 : b₂ ∈ ({a₀, b₀, b₁, b₂} : Finset (Fin M.n)) := by simp
      rcases List.mem_append.mp htp with htp12 | htp3
      · rcases List.mem_append.mp htp12 with htp1 | htp2
        · rw [List.mem_singleton] at htp1; subst htp1; rw [hOrientFinset] at hw'
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hw'
          rcases hw' with rfl | rfl | rfl | rfl
          · exact hOkO ha0
          · exact hOkC hEr₀ ha0 hb0 0
          · exact hOkC hEr₁ ha0 hb1 0
          · exact hOkC hEr₂ ha0 hb2 0
        · rcases List.mem_flatMap.mp htp2 with ⟨m, _, htp_m⟩
          exact hOkPrism (hOkC hEr₀ ha0 hb0 _) (hOkC hEr₁ ha0 hb1 _) (hOkC hEr₂ ha0 hb2 _)
            (hOkC hEr₀ ha0 hb0 _) (hOkC hEr₁ ha0 hb1 _) (hOkC hEr₂ ha0 hb2 _) tp htp_m w' hw'
      · exact hOkPrism (hOkC hEr₀ ha0 hb0 4) (hOkC hEr₁ ha0 hb1 4) (hOkC hEr₂ ha0 hb2 4)
          (hOkO hb0) (hOkO hb1) (hOkO hb2) tp htp3 w' hw'
    · rw [hE0] at htp; rw [hs_eq]
      have ha0 : a₀ ∈ ({a₀, a₁, a₂, b₀} : Finset (Fin M.n)) := by simp
      have ha1 : a₁ ∈ ({a₀, a₁, a₂, b₀} : Finset (Fin M.n)) := by simp
      have ha2 : a₂ ∈ ({a₀, a₁, a₂, b₀} : Finset (Fin M.n)) := by simp
      have hb0 : b₀ ∈ ({a₀, a₁, a₂, b₀} : Finset (Fin M.n)) := by simp
      rcases List.mem_append.mp htp with htp12 | htp3
      · rcases List.mem_append.mp htp12 with htp1 | htp2
        · exact hOkPrism (hOkC hEr₀ ha0 hb0 0) (hOkC hEr₁ ha1 hb0 0) (hOkC hEr₂ ha2 hb0 0)
            (hOkO ha0) (hOkO ha1) (hOkO ha2) tp htp1 w' hw'
        · rcases List.mem_flatMap.mp htp2 with ⟨m, _, htp_m⟩
          exact hOkPrism (hOkC hEr₀ ha0 hb0 _) (hOkC hEr₁ ha1 hb0 _) (hOkC hEr₂ ha2 hb0 _)
            (hOkC hEr₀ ha0 hb0 _) (hOkC hEr₁ ha1 hb0 _) (hOkC hEr₂ ha2 hb0 _) tp htp_m w' hw'
      · rw [List.mem_singleton] at htp3; subst htp3; rw [hOrientFinset] at hw'
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hw'
        rcases hw' with rfl | rfl | rfl | rfl
        · exact hOkC hEr₀ ha0 hb0 4
        · exact hOkC hEr₁ ha1 hb0 4
        · exact hOkC hEr₂ ha2 hb0 4
        · exact hOkO hb0
    · rw [hE0] at htp; rw [hs_eq]
      have ha0 : a₀ ∈ ({a₀, a₁, b₀, b₁} : Finset (Fin M.n)) := by simp
      have ha1 : a₁ ∈ ({a₀, a₁, b₀, b₁} : Finset (Fin M.n)) := by simp
      have hb0 : b₀ ∈ ({a₀, a₁, b₀, b₁} : Finset (Fin M.n)) := by simp
      have hb1 : b₁ ∈ ({a₀, a₁, b₀, b₁} : Finset (Fin M.n)) := by simp
      rcases List.mem_append.mp htp with htp12 | htp3
      · rcases List.mem_append.mp htp12 with htp1 | htp2
        · exact hOkPrism (hOkC hEr₀₀ ha0 hb0 0) (hOkC hEr₀₁ ha0 hb1 0) (hOkO ha0)
            (hOkC hEr₁₀ ha1 hb0 0) (hOkC hEr₁₁ ha1 hb1 0) (hOkO ha1) tp htp1 w' hw'
        · rcases List.mem_flatMap.mp htp2 with ⟨m, _, htp_m⟩
          rcases List.mem_append.mp htp_m with hm1 | hm2
          · exact hOkPrism (hOkC hEr₀₀ ha0 hb0 _) (hOkC hEr₀₁ ha0 hb1 _) (hOkC hEr₁₁ ha1 hb1 _)
              (hOkC hEr₀₀ ha0 hb0 _) (hOkC hEr₀₁ ha0 hb1 _) (hOkC hEr₁₁ ha1 hb1 _) tp hm1 w' hw'
          · exact hOkPrism (hOkC hEr₀₀ ha0 hb0 _) (hOkC hEr₁₀ ha1 hb0 _) (hOkC hEr₁₁ ha1 hb1 _)
              (hOkC hEr₀₀ ha0 hb0 _) (hOkC hEr₁₀ ha1 hb0 _) (hOkC hEr₁₁ ha1 hb1 _) tp hm2 w' hw'
      · exact hOkPrism (hOkC hEr₀₀ ha0 hb0 4) (hOkC hEr₁₀ ha1 hb0 4) (hOkO hb0)
          (hOkC hEr₀₁ ha0 hb1 4) (hOkC hEr₁₁ ha1 hb1 4) (hOkO hb1) tp htp3 w' hw'
  clear hOkO hOkC hOkPrism

  
  let V := pecsBandVertImg M u c_star ε_star
  let cOf (m : Fin 5) : ℝ := c_star + ((m.val : ℝ) - 2) * ε_star
  have hc0 : cOf 0 = c_lo := by dsimp only [cOf, c_lo]; norm_num; ring
  have hc4 : cOf 4 = c_hi := by dsimp only [cOf, c_hi]; norm_num
  have hc_strict : ∀ {m₁ m₂ : Fin 5}, m₁.val < m₂.val → cOf m₁ < cOf m₂ := by
    intro m₁ m₂ hlt
    have hlt_r : (m₁.val : ℝ) < (m₂.val : ℝ) := Nat.cast_lt.mpr hlt
    dsimp only [cOf]; nlinarith
  have hc_bounds : ∀ m : Fin 5, c_lo ≤ cOf m ∧ cOf m ≤ c_hi := by
    intro m
    have hm4 : m.val ≤ 4 := by have := m.isLt; omega
    have h0r : (0 : ℝ) ≤ (m.val : ℝ) := Nat.cast_nonneg m.val
    have h4r : (m.val : ℝ) ≤ 4 := by exact_mod_cast hm4
    dsimp only [cOf, c_lo, c_hi]
    exact ⟨by nlinarith, by nlinarith⟩
  have hVO : ∀ v : Fin M.n, V (O v) = Pi.single v (1 : ℝ) := by
    intro v
    rw [← hO_def]
    dsimp only [V, pecsBandVertImg]
    have hnot : ¬ ((pecsBandOrigFin M u c_star ε_star v).val < 5 * (pecsBandCrossEdges M u c_star ε_star).length) := by
      change ¬ (5 * R + v.val < 5 * R); omega
    rw [dif_neg hnot]
    congr 1; ext; change 5 * R + v.val - 5 * R = v.val; omega
  have hVC : ∀ (r : Fin R) (m : Fin 5),
      let ab := E[r.val]'r.isLt
      V (C r m) =
        ((u ab.2 - cOf m) / (u ab.2 - u ab.1)) • Pi.single ab.1 (1 : ℝ) +
        ((cOf m - u ab.1) / (u ab.2 - u ab.1)) • Pi.single ab.2 (1 : ℝ) := by
    intro r m
    have hlt := hC_lt r m
    rw [← hC_def] at hlt ⊢
    dsimp only [V, pecsBandVertImg]
    rw [dif_pos hlt]
    have hdiv : (pecsBandCutFin M u c_star ε_star r m).val / 5 = r.val := by
      have := m.isLt; change (5 * r.val + m.val) / 5 = r.val; omega
    have hmod : (pecsBandCutFin M u c_star ε_star r m).val % 5 = m.val := by
      have := m.isLt; change (5 * r.val + m.val) % 5 = m.val; omega
    have hab_eq : (pecsBandCrossEdges M u c_star ε_star)[(pecsBandCutFin M u c_star ε_star r m).val / 5]'(by
        have := r.isLt; have := m.isLt; change (5 * r.val + m.val) / 5 < R; omega) =
        E[r.val]'r.isLt := by
      congr 1
    dsimp only [cOf]
    rw [hab_eq, hmod]
  clear hC_def
  have hSingle_nn : ∀ (v i : Fin M.n), (0 : ℝ) ≤ (Pi.single v (1 : ℝ) : Fin M.n → ℝ) i := by
    intro v i; by_cases h : i = v
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  have hV_nn : ∀ (w' : Fin N_n) (i : Fin M.n), 0 ≤ V w' i := by
    intro w' i
    rcases hVertDich w' with ⟨r, m, rfl⟩ | ⟨v, rfl⟩
    · rw [hVC r m]
      let ab := E[r.val]'r.isLt
      obtain ⟨h1, h2, _⟩ := (hMemE ab).mp (List.getElem_mem r.isLt)
      obtain ⟨hcm_lo, hcm_hi⟩ := hc_bounds m
      have hpos1 : 0 < (u ab.2 - cOf m) / (u ab.2 - u ab.1) := div_pos (by linarith) (by linarith)
      have hpos2 : 0 < (cOf m - u ab.1) / (u ab.2 - u ab.1) := div_pos (by linarith) (by linarith)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg (le_of_lt hpos1) (hSingle_nn ab.1 i))
        (mul_nonneg (le_of_lt hpos2) (hSingle_nn ab.2 i))
    · rw [hVO v]; exact hSingle_nn v i
  have hHtO : ∀ v : Fin M.n,
      pecsLinEval u ((Fintype.linearCombination ℝ (pecsBandVertImg M u c_star ε_star))
        (Pi.single (O v) 1)) = u v := by
    intro v
    rw [Fintype.linearCombination_apply_single, one_smul]
    change pecsLinEval u (V (O v)) = u v
    rw [hVO v]
    dsimp only [pecsLinEval]
    rw [Finset.sum_eq_single v]
    · simp
    · intro i _ hne; simp [Pi.single_eq_of_ne hne]
    · intro hv; exact absurd (Finset.mem_univ v) hv
  have hHtC : ∀ (r : Fin R) (m : Fin 5),
      pecsLinEval u ((Fintype.linearCombination ℝ (pecsBandVertImg M u c_star ε_star))
        (Pi.single (C r m) 1)) = cOf m := by
    intro r m
    rw [Fintype.linearCombination_apply_single, one_smul]
    change pecsLinEval u (V (C r m)) = cOf m
    rw [hVC r m]
    let ab := E[r.val]'r.isLt
    obtain ⟨h1, h2, _⟩ := (hMemE ab).mp (List.getElem_mem r.isLt)
    have hne : u (E[r.val]'r.isLt).2 - u (E[r.val]'r.isLt).1 ≠ 0 := by
      dsimp only [ab] at h1 h2; linarith
    have hLinS : ∀ x : Fin M.n, pecsLinEval u (Pi.single x (1 : ℝ)) = u x := by
      intro x; dsimp only [pecsLinEval]; rw [Finset.sum_eq_single x]
      · simp
      · intro i _ hix; simp [Pi.single_eq_of_ne hix]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    have hLinAdd : ∀ (α β : ℝ) (x y : Fin M.n → ℝ),
        pecsLinEval u (α • x + β • y) = α * pecsLinEval u x + β * pecsLinEval u y := by
      intro α β x y; dsimp only [pecsLinEval]
      calc ∑ i : Fin M.n, u i * (α • x + β • y) i
          = ∑ i : Fin M.n, (α * (u i * x i) + β * (u i * y i)) :=
            Finset.sum_congr rfl (fun i _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
        _ = α * (∑ i : Fin M.n, u i * x i) + β * (∑ i : Fin M.n, u i * y i) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hLinAdd, hLinS, hLinS]
    field_simp [hne]; ring

  
  intro hSignDef hOrigIso t₁ ht₁ t₂ ht₂ t'₂ ht'₂ z₂ hz₂ hπ_z₂
  rw [hO_def] at hOrigIso
  clear hO_def
  by_cases hSetEq0 : zhTetFinset t₁ = zhTetFinset t₂
  · have hMemMap : zhTetFinset t'₂ ∈ (pecsBandEmitTets M u c_star ε_star t₁).map zhTetFinset := by
      rw [hEqSetMap ht₁ hSetEq0]
      exact List.mem_map.mpr ⟨t'₂, ht'₂, rfl⟩
    obtain ⟨t''₁, ht''₁, hFinEq⟩ := List.mem_map.mp hMemMap
    exact ⟨t''₁, ht''₁, hFinEq.symm ▸ hz₂⟩

  
  let F : Finset (Fin M.n) := zhTetFinset t₁ ∩ zhTetFinset t₂
  obtain ⟨σ', hσ'_def⟩ :
      ∃ s : Finset (Fin N_n),
        (zhTetFinset t'₂).filter (fun w' => @decide (z₂ w' ≠ 0) (Classical.propDecidable _)) = s :=
    ⟨_, rfl⟩
  have hσ'_mem : ∀ w' : Fin N_n, w' ∈ σ' ↔ w' ∈ zhTetFinset t'₂ ∧ z₂ w' ≠ 0 := by
    intro w'
    rw [← hσ'_def, Finset.mem_filter]
    exact and_congr_right (fun _ => @decide_eq_true_iff _ (Classical.propDecidable _))
  clear hσ'_def
  have hσ'_sub : σ' ⊆ zhTetFinset t'₂ := fun w' hw' => ((hσ'_mem w').mp hw').1
  have hσ'_pos : ∀ w' ∈ σ', 0 < z₂ w' := fun w' hw' =>
    lt_of_le_of_ne (hz₂.1 w') (Ne.symm ((hσ'_mem w').mp hw').2)
  have hσ'_ne : σ'.Nonempty := by
    have hsum1 : ∑ w' ∈ zhTetFinset t'₂, z₂ w' = 1 := by
      rw [← hz₂.2.1]
      exact Finset.sum_subset (Finset.subset_univ _) (fun w' _ hw' => hz₂.2.2 w' hw')
    have hsum_ne : ∑ w' ∈ zhTetFinset t'₂, z₂ w' ≠ 0 := by rw [hsum1]; norm_num
    obtain ⟨w'₀, hw'₀_in, hw'₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    exact ⟨w'₀, (hσ'_mem w'₀).mpr ⟨hw'₀_in, hw'₀_ne⟩⟩
  have hCarrierOfSub : ∀ t''₁ : Fin N_n × Fin N_n × Fin N_n × Fin N_n,
      σ' ⊆ zhTetFinset t''₁ → z₂ ∈ zhSimplexCarrier N_n (zhTetFinset t''₁) := by
    intro t''₁ hsub
    refine ⟨hz₂.1, hz₂.2.1, fun i hi => ?_⟩
    by_cases hi2 : i ∈ zhTetFinset t'₂
    · by_contra hne
      exact hi (hsub ((hσ'_mem i).mpr ⟨hi2, hne⟩))
    · exact hz₂.2.2 i hi2
  have hPosInT1 : ∀ (w' : Fin N_n) (i : Fin M.n), w' ∈ σ' → 0 < V w' i → i ∈ zhTetFinset t₁ := by
    intro w' i hw' hVi
    have hprod_pos : 0 < z₂ w' * V w' i := mul_pos (hσ'_pos w' hw') hVi
    have hsum_eq : ((Fintype.linearCombination ℝ V) z₂) i = ∑ y : Fin N_n, z₂ y * V y i := by
      rw [Fintype.linearCombination_apply]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rfl
    have hle : z₂ w' * V w' i ≤ ((Fintype.linearCombination ℝ V) z₂) i := by
      rw [hsum_eq]
      exact Finset.single_le_sum (fun y _ => mul_nonneg (hz₂.1 y) (hV_nn y i)) (Finset.mem_univ w')
    by_contra hi
    have hz0 : ((Fintype.linearCombination ℝ V) z₂) i = 0 := hπ_z₂.2.2 i hi
    linarith
  have hSuppO : ∀ v : Fin M.n, O v ∈ σ' → v ∈ F := by
    intro v hOv
    refine Finset.mem_inter.mpr ⟨?_, (hEmitCoarseSupp t₂ ht₂ t'₂ ht'₂ (O v) (hσ'_sub hOv)).1 v rfl⟩
    exact hPosInT1 (O v) v hOv (by rw [hVO v]; simp)
  have hSuppC : ∀ (r : Fin R) (m : Fin 5),
      C r m ∈ σ' → (E[r.val]'r.isLt).1 ∈ F ∧ (E[r.val]'r.isLt).2 ∈ F := by
    intro r m hCm
    have hIn2 := (hEmitCoarseSupp t₂ ht₂ t'₂ ht'₂ (C r m) (hσ'_sub hCm)).2 r m rfl
    let ab := E[r.val]'r.isLt
    obtain ⟨h1, h2, _⟩ := (hMemE ab).mp (List.getElem_mem r.isLt)
    obtain ⟨hcm_lo, hcm_hi⟩ := hc_bounds m
    have hpos1 : 0 < (u ab.2 - cOf m) / (u ab.2 - u ab.1) := div_pos (by linarith) (by linarith)
    have hpos2 : 0 < (cOf m - u ab.1) / (u ab.2 - u ab.1) := div_pos (by linarith) (by linarith)
    have hab_ne : ab.1 ≠ ab.2 := fun h => by rw [h] at h1; linarith
    have hIn1_1 : ab.1 ∈ zhTetFinset t₁ := by
      refine hPosInT1 (C r m) ab.1 hCm ?_
      rw [hVC r m]
      dsimp only [ab] at hab_ne hpos1 ⊢
      simp [Pi.single_eq_same, Pi.single_eq_of_ne hab_ne, hpos1]
    have hIn1_2 : ab.2 ∈ zhTetFinset t₁ := by
      refine hPosInT1 (C r m) ab.2 hCm ?_
      rw [hVC r m]
      dsimp only [ab] at hab_ne hpos2 ⊢
      simp [Pi.single_eq_same, Pi.single_eq_of_ne hab_ne.symm, hpos2]
    exact ⟨Finset.mem_inter.mpr ⟨hIn1_1, hIn2.1⟩, Finset.mem_inter.mpr ⟨hIn1_2, hIn2.2⟩⟩

  have ht'₂_sl : t'₂ ∈ tets_sl := (hMemTetsSl t'₂).mpr ⟨t₂, ht₂, ht'₂⟩
  have hClustNeg : ∀ a : Fin M.n, O a ∈ σ' → u a < c_lo →
      (∀ b : Fin M.n, c_hi < u b → O b ∉ σ') ∧
      (∀ (r : Fin R) (m : Fin 5), C r m ∈ σ' → m = 0) := by
    intro a hOa hua
    rcases hOrigIso t'₂ ht'₂_sl a (hσ'_sub hOa) with ⟨_, hAllLe⟩ | ⟨hgt, _⟩
    · refine ⟨fun b hub hOb => ?_, fun r m hCm => ?_⟩
      · have hle : u b ≤ c_star - 2 * ε_star :=
          le_trans (le_of_eq (hHtO b).symm) (hAllLe (O b) (hσ'_sub hOb))
        dsimp only [c_hi] at hub; linarith
      · have hle : cOf m ≤ c_star - 2 * ε_star :=
          le_trans (le_of_eq (hHtC r m).symm) (hAllLe (C r m) (hσ'_sub hCm))
        by_cases hm0 : m.val = 0
        · exact Fin.ext hm0
        · exfalso
          have hpos : (0 : Fin 5).val < m.val := by change 0 < m.val; omega
          have hlt := hc_strict hpos
          rw [hc0] at hlt; dsimp only [c_lo] at hlt; linarith
    · exfalso; dsimp only [c_lo, c_hi] at hua hgt; linarith
  have hClustPos : ∀ b : Fin M.n, O b ∈ σ' → c_hi < u b →
      (∀ a : Fin M.n, u a < c_lo → O a ∉ σ') ∧
      (∀ (r : Fin R) (m : Fin 5), C r m ∈ σ' → m = 4) := by
    intro b hOb hub
    rcases hOrigIso t'₂ ht'₂_sl b (hσ'_sub hOb) with ⟨hlt, _⟩ | ⟨_, hAllGe⟩
    · exfalso; dsimp only [c_lo, c_hi] at hub hlt; linarith
    · refine ⟨fun a hua hOa => ?_, fun r m hCm => ?_⟩
      · have hge : c_star + 2 * ε_star ≤ u a :=
          le_trans (hAllGe (O a) (hσ'_sub hOa)) (le_of_eq (hHtO a))
        dsimp only [c_lo] at hua; linarith
      · have hge : c_star + 2 * ε_star ≤ cOf m :=
          le_trans (hAllGe (C r m) (hσ'_sub hCm)) (le_of_eq (hHtC r m))
        by_cases hm4 : m.val = 4
        · exact Fin.ext hm4
        · exfalso
          have hlt4 : m.val < (4 : Fin 5).val := by have := m.isLt; change m.val < 4; omega
          have hlt := hc_strict hlt4
          rw [hc4] at hlt; dsimp only [c_hi] at hlt; linarith
  have hClustCut : ∀ (r₁ r₂ : Fin R) (m₁ m₂ : Fin 5),
      C r₁ m₁ ∈ σ' → C r₂ m₂ ∈ σ' → m₁.val ≤ m₂.val + 1 := by
    intro r₁ r₂ m₁ m₂ hC1 hC2
    by_contra hgt
    have hm1_lt : m₁.val < 5 := m₁.isLt
    let m_mid : Fin 5 := ⟨m₂.val + 1, by omega⟩
    have hlt_lo : cOf m₂ < cOf m_mid := hc_strict (show m₂.val < m_mid.val by dsimp [m_mid]; omega)
    have hlt_hi : cOf m_mid < cOf m₁ := hc_strict (show m_mid.val < m₁.val by dsimp [m_mid]; omega)
    rcases (hSignDef t'₂ ht'₂_sl m_mid).1 with hLe | hGe
    · have h1 : cOf m₁ ≤ cOf m_mid :=
        le_trans (le_of_eq (hHtC r₁ m₁).symm) (hLe (C r₁ m₁) (hσ'_sub hC1))
      linarith
    · have h2 : cOf m_mid ≤ cOf m₂ :=
        le_trans (hGe (C r₂ m₂) (hσ'_sub hC2)) (le_of_eq (hHtC r₂ m₂))
      linarith
  clear hSignDef hOrigIso hMemTetsSl ht'₂_sl V hc0 hc4 hc_strict hc_bounds
    hVO hVC hSingle_nn hV_nn hHtO hHtC hPosInT1 hσ'_mem hσ'_pos hπ_z₂ hEmitCoarseSupp okVert hEqSetMap
    hC_val hO_val hC_lt hO_ge hC_ne_O hC_inj hO_inj
  have hComb : ∃ t''₁ ∈ pecsBandEmitTets M u c_star ε_star t₁, σ' ⊆ zhTetFinset t''₁ := by
    clear z₂ hz₂ hCarrierOfSub cOf tets_sl
    obtain ⟨emit, hEmit_fn⟩ :
        ∃ em : (Fin M.n × Fin M.n × Fin M.n × Fin M.n) →
          List (Fin N_n × Fin N_n × Fin N_n × Fin N_n),
          pecsBandEmitTets M u c_star ε_star = em := ⟨_, rfl⟩
    rw [hEmit_fn] at ht'₂ hSplit5 ⊢
    clear hEmit_fn
    revert C O hc_lt hAvoid' hVertDich hMemE hE_inj t'₂ σ' hσ'_sub hσ'_ne hSuppO hSuppC hClustNeg hClustPos hClustCut emit hSplit5 ht'₂
    revert E R N_n c_lo c_hi
    dsimp only
    generalize pecsBandNumVerts M u c_star ε_star = N_n
    generalize pecsBandCrossEdges M u c_star ε_star = E
    generalize c_star - 2 * ε_star = c_lo
    generalize c_star + 2 * ε_star = c_hi
    clear c_star ε_star hε hAvoid
    let R := E.length
    intro C O hc_lt hAvoid' hVertDich hMemE hE_inj t'₂ σ' hσ'_sub hσ'_ne hSuppO hSuppC hClustNeg hClustPos hClustCut emit hSplit5 ht'₂
    rcases hClassifyInter M.n (zhTetFinset t₁) (zhTetFinset t₂)
        (fun v => u v < c_lo) (fun v => c_hi < u v)
        (hCard4 t₁ ht₁) (hCard4 t₂ ht₂)
        (fun v _ => hAvoid' v)
        (fun v _ ⟨h1, h2⟩ => by linarith) with
      hEq | hAllNeg | hAllPos | ⟨a, b, hF_eq, hua, hub⟩ |
      ⟨p₀, p₁, q₀, hF_eq, hp01, hup0, hup1, huq0⟩ |
      ⟨p₀, q₀, q₁, hF_eq, hq01, hup0, huq0, huq1⟩
    · exact absurd hEq hSetEq0
    · 
      have hOnlyO : ∀ w' ∈ σ', ∃ v ∈ F, w' = O v := by
        intro w' hw'
        rcases hVertDich w' with ⟨r, m, rfl⟩ | ⟨v, rfl⟩
        · exfalso
          have h2F := (hSuppC r m hw').2
          have hlt := hAllNeg _ h2F
          have hgt := ((hMemE (E[r.val]'r.isLt)).mp (List.getElem_mem r.isLt)).2.1
          linarith
        · exact ⟨v, hSuppO v hw', rfl⟩
      obtain ⟨w'₀, hw'₀⟩ := hσ'_ne
      obtain ⟨v₀, hv₀F, _⟩ := hOnlyO w'₀ hw'₀
      have hv₀_t1 : v₀ ∈ zhTetFinset t₁ := (Finset.mem_inter.mp hv₀F).1
      have huv₀ : u v₀ < c_lo := hAllNeg v₀ hv₀F
      rcases hSplit5 t₁ ht₁ with ⟨_, hE0⟩ | ⟨hPos4, _⟩ |
          ⟨a₀, b₀, b₁, b₂, r₀, r₁, r₂, posPar, _, _, hua₀, hub₀, hub₁, hub₂, hs_eq, _, _, _, hE0⟩ |
          ⟨a₀, a₁, a₂, b₀, r₀, r₁, r₂, posPar, _, _, hua₀, hua₁, hua₂, hub₀, hs_eq, _, _, _, hE0⟩ |
          ⟨a₀, a₁, b₀, b₁, r₀₀, r₀₁, r₁₀, r₁₁, posPar, _, _, hua₀, hua₁, hub₀, hub₁, hs_eq, _, _, _, _, hE0⟩
      · refine ⟨(O t₁.1, O t₁.2.1, O t₁.2.2.1, O t₁.2.2.2), by rw [hE0]; simp, ?_⟩
        intro w' hw'
        obtain ⟨v, hvF, rfl⟩ := hOnlyO w' hw'
        rw [hMapTetEqImage]
        exact Finset.mem_image_of_mem O (Finset.mem_inter.mp hvF).1
      · exfalso; have := hPos4 v₀ hv₀_t1; linarith
      · refine ⟨kstOrientFix (O a₀, C r₀ 0, C r₁ 0, C r₂ 0) posPar, by rw [hE0]; simp, ?_⟩
        rw [hOrientFinset]
        intro w' hw'
        obtain ⟨v, hvF, rfl⟩ := hOnlyO w' hw'
        have hv1 : v ∈ ({a₀, b₀, b₁, b₂} : Finset (Fin M.n)) := hs_eq ▸ (Finset.mem_inter.mp hvF).1
        have huv := hAllNeg v hvF
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
        rcases hv1 with rfl | rfl | rfl | rfl
        · simp [zhTetFinset]
        · linarith
        · linarith
        · linarith
      · refine ⟨kstOrientFix (C r₀ 0, O a₀, O a₁, O a₂) (!posPar),
          by rw [hE0]; exact List.mem_append_left _ (List.mem_append_left _ (by simp [kstPrism3])), ?_⟩
        rw [hOrientFinset]
        intro w' hw'
        obtain ⟨v, hvF, rfl⟩ := hOnlyO w' hw'
        have hv1 : v ∈ ({a₀, a₁, a₂, b₀} : Finset (Fin M.n)) := hs_eq ▸ (Finset.mem_inter.mp hvF).1
        have huv := hAllNeg v hvF
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
        rcases hv1 with rfl | rfl | rfl | rfl
        · simp [zhTetFinset]
        · simp [zhTetFinset]
        · simp [zhTetFinset]
        · linarith
      · refine ⟨kstOrientFix (C r₀₀ 0, C r₀₁ 0, O a₀, O a₁) posPar,
          by rw [hE0]; exact List.mem_append_left _ (List.mem_append_left _ (by simp [kstPrism3])), ?_⟩
        rw [hOrientFinset]
        intro w' hw'
        obtain ⟨v, hvF, rfl⟩ := hOnlyO w' hw'
        have hv1 : v ∈ ({a₀, a₁, b₀, b₁} : Finset (Fin M.n)) := hs_eq ▸ (Finset.mem_inter.mp hvF).1
        have huv := hAllNeg v hvF
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
        rcases hv1 with rfl | rfl | rfl | rfl
        · simp [zhTetFinset]
        · simp [zhTetFinset]
        · linarith
        · linarith
    · 
      have hOnlyO : ∀ w' ∈ σ', ∃ v ∈ F, w' = O v := by
        intro w' hw'
        rcases hVertDich w' with ⟨r, m, rfl⟩ | ⟨v, rfl⟩
        · exfalso
          have h1F := (hSuppC r m hw').1
          have hgt := hAllPos _ h1F
          have hlt := ((hMemE (E[r.val]'r.isLt)).mp (List.getElem_mem r.isLt)).1
          linarith
        · exact ⟨v, hSuppO v hw', rfl⟩
      obtain ⟨w'₀, hw'₀⟩ := hσ'_ne
      obtain ⟨v₀, hv₀F, _⟩ := hOnlyO w'₀ hw'₀
      have hv₀_t1 : v₀ ∈ zhTetFinset t₁ := (Finset.mem_inter.mp hv₀F).1
      have huv₀ : c_hi < u v₀ := hAllPos v₀ hv₀F
      rcases hSplit5 t₁ ht₁ with ⟨hNeg4, _⟩ | ⟨_, hE0⟩ |
          ⟨a₀, b₀, b₁, b₂, r₀, r₁, r₂, posPar, _, _, hua₀, hub₀, hub₁, hub₂, hs_eq, _, _, _, hE0⟩ |
          ⟨a₀, a₁, a₂, b₀, r₀, r₁, r₂, posPar, _, _, hua₀, hua₁, hua₂, hub₀, hs_eq, _, _, _, hE0⟩ |
          ⟨a₀, a₁, b₀, b₁, r₀₀, r₀₁, r₁₀, r₁₁, posPar, _, _, hua₀, hua₁, hub₀, hub₁, hs_eq, _, _, _, _, hE0⟩
      · exfalso; have := hNeg4 v₀ hv₀_t1; linarith
      · refine ⟨(O t₁.1, O t₁.2.1, O t₁.2.2.1, O t₁.2.2.2), by rw [hE0]; simp, ?_⟩
        intro w' hw'
        obtain ⟨v, hvF, rfl⟩ := hOnlyO w' hw'
        rw [hMapTetEqImage]
        exact Finset.mem_image_of_mem O (Finset.mem_inter.mp hvF).1
      · refine ⟨kstOrientFix (C r₀ 4, O b₀, O b₁, O b₂) posPar,
          by rw [hE0]; exact List.mem_append_right _ (by simp [kstPrism3]), ?_⟩
        rw [hOrientFinset]
        intro w' hw'
        obtain ⟨v, hvF, rfl⟩ := hOnlyO w' hw'
        have hv1 : v ∈ ({a₀, b₀, b₁, b₂} : Finset (Fin M.n)) := hs_eq ▸ (Finset.mem_inter.mp hvF).1
        have huv := hAllPos v hvF
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
        rcases hv1 with rfl | rfl | rfl | rfl
        · linarith
        · simp [zhTetFinset]
        · simp [zhTetFinset]
        · simp [zhTetFinset]
      · refine ⟨kstOrientFix (C r₀ 4, C r₁ 4, C r₂ 4, O b₀) posPar,
          by rw [hE0]; exact List.mem_append_right _ (by simp), ?_⟩
        rw [hOrientFinset]
        intro w' hw'
        obtain ⟨v, hvF, rfl⟩ := hOnlyO w' hw'
        have hv1 : v ∈ ({a₀, a₁, a₂, b₀} : Finset (Fin M.n)) := hs_eq ▸ (Finset.mem_inter.mp hvF).1
        have huv := hAllPos v hvF
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
        rcases hv1 with rfl | rfl | rfl | rfl
        · linarith
        · linarith
        · linarith
        · simp [zhTetFinset]
      · refine ⟨kstOrientFix (C r₀₀ 4, C r₁₀ 4, O b₀, O b₁) posPar,
          by rw [hE0]; exact List.mem_append_right _ (by simp [kstPrism3]), ?_⟩
        rw [hOrientFinset]
        intro w' hw'
        obtain ⟨v, hvF, rfl⟩ := hOnlyO w' hw'
        have hv1 : v ∈ ({a₀, a₁, b₀, b₁} : Finset (Fin M.n)) := hs_eq ▸ (Finset.mem_inter.mp hvF).1
        have huv := hAllPos v hvF
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
        rcases hv1 with rfl | rfl | rfl | rfl
        · linarith
        · linarith
        · simp [zhTetFinset]
        · simp [zhTetFinset]
    · 
      have hF_eq : F = {a, b} := hF_eq
      have ha_t1 : a ∈ zhTetFinset t₁ := Finset.inter_subset_left (show a ∈ F by rw [hF_eq]; simp)
      have hb_t1 : b ∈ zhTetFinset t₁ := Finset.inter_subset_left (show b ∈ F by rw [hF_eq]; simp)
      obtain ⟨r, _, hEr⟩ := hFindMem E (a, b) ((hMemE (a, b)).mpr ⟨hua, hub, t₁, ht₁, ha_t1, hb_t1⟩)
      have hVert11 : ∀ w' ∈ σ', w' = O a ∨ w' = O b ∨ ∃ m : Fin 5, w' = C r m := by
        intro w' hw'
        rcases hVertDich w' with ⟨r', m, rfl⟩ | ⟨v, rfl⟩
        · obtain ⟨h1, h2⟩ := hSuppC r' m hw'
          rw [hF_eq] at h1 h2
          obtain ⟨hu1, hu2, _⟩ := (hMemE (E[r'.val]'r'.isLt)).mp (List.getElem_mem r'.isLt)
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          have heq1 : (E[r'.val]'r'.isLt).1 = a := by rcases h1 with h | h; exact h; rw [h] at hu1; linarith
          have heq2 : (E[r'.val]'r'.isLt).2 = b := by rcases h2 with h | h; rw [h] at hu2; linarith; exact h
          have hr'_eq : r' = r := hE_inj (Prod.ext heq1 heq2 |>.trans hEr.symm)
          exact Or.inr (Or.inr ⟨m, by rw [hr'_eq]⟩)
        · have hvF : v ∈ F := hSuppO v hw'
          rw [hF_eq] at hvF; simp only [Finset.mem_insert, Finset.mem_singleton] at hvF
          rcases hvF with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
      have hSubEdge : σ' ⊆ ({O a, C r 0} : Finset (Fin N_n)) ∨
          σ' ⊆ ({C r 4, O b} : Finset (Fin N_n)) ∨
          ∃ k : Fin 4,
            σ' ⊆ ({C r ⟨k.val, by omega⟩, C r ⟨k.val + 1, by omega⟩} : Finset (Fin N_n)) := by
        by_cases hOa : O a ∈ σ'
        · left
          obtain ⟨hNoOb, hAll0⟩ := hClustNeg a hOa hua
          intro w' hw'
          rcases hVert11 w' hw' with rfl | rfl | ⟨m, rfl⟩
          · simp
          · exact absurd hw' (hNoOb b hub)
          · rw [hAll0 r m hw']; simp
        · by_cases hOb : O b ∈ σ'
          · right; left
            obtain ⟨_, hAll4⟩ := hClustPos b hOb hub
            intro w' hw'
            rcases hVert11 w' hw' with rfl | rfl | ⟨m, rfl⟩
            · exact absurd hw' hOa
            · simp
            · rw [hAll4 r m hw']; simp
          · right; right
            have hOnlyC : ∀ w' ∈ σ', ∃ m : Fin 5, w' = C r m := by
              intro w' hw'
              rcases hVert11 w' hw' with rfl | rfl | hm
              · exact absurd hw' hOa
              · exact absurd hw' hOb
              · exact hm
            by_cases hc0 : C r 0 ∈ σ'
            · refine ⟨0, fun w' hw' => ?_⟩
              obtain ⟨m, rfl⟩ := hOnlyC w' hw'
              have hle := hClustCut r r m 0 hw' hc0
              have hm_eq : m = (0 : Fin 5) ∨ m = (1 : Fin 5) := by
                change m.val ≤ 1 at hle
                rcases Nat.eq_zero_or_pos m.val with h0 | hpos
                · exact Or.inl (Fin.ext h0)
                · exact Or.inr (Fin.ext (by omega))
              rcases hm_eq with rfl | rfl <;> simp
            · by_cases hc1 : C r 1 ∈ σ'
              · refine ⟨1, fun w' hw' => ?_⟩
                obtain ⟨m, rfl⟩ := hOnlyC w' hw'
                have hle := hClustCut r r m 1 hw' hc1
                have hm0 : m.val ≠ 0 := fun h0 => hc0 (by have h : m = 0 := Fin.ext h0; rwa [← h])
                have hm_eq : m = (1 : Fin 5) ∨ m = (2 : Fin 5) := by
                  change m.val ≤ 2 at hle
                  by_cases h1 : m.val = 1
                  · exact Or.inl (Fin.ext h1)
                  · exact Or.inr (Fin.ext (by omega))
                rcases hm_eq with rfl | rfl <;> simp
              · by_cases hc2 : C r 2 ∈ σ'
                · refine ⟨2, fun w' hw' => ?_⟩
                  obtain ⟨m, rfl⟩ := hOnlyC w' hw'
                  have hle := hClustCut r r m 2 hw' hc2
                  have hm0 : m.val ≠ 0 := fun h0 => hc0 (by have h : m = 0 := Fin.ext h0; rwa [← h])
                  have hm1 : m.val ≠ 1 := fun h1 => hc1 (by have h : m = 1 := Fin.ext h1; rwa [← h])
                  have hm_eq : m = (2 : Fin 5) ∨ m = (3 : Fin 5) := by
                    change m.val ≤ 3 at hle
                    by_cases h2 : m.val = 2
                    · exact Or.inl (Fin.ext h2)
                    · exact Or.inr (Fin.ext (by omega))
                  rcases hm_eq with rfl | rfl <;> simp
                · refine ⟨3, fun w' hw' => ?_⟩
                  obtain ⟨m, rfl⟩ := hOnlyC w' hw'
                  have hm0 : m.val ≠ 0 := fun h0 => hc0 (by have h : m = 0 := Fin.ext h0; rwa [← h])
                  have hm1 : m.val ≠ 1 := fun h1 => hc1 (by have h : m = 1 := Fin.ext h1; rwa [← h])
                  have hm2 : m.val ≠ 2 := fun h2 => hc2 (by have h : m = 2 := Fin.ext h2; rwa [← h])
                  have hm5 := m.isLt
                  have hm_eq : m = (3 : Fin 5) ∨ m = (4 : Fin 5) := by
                    by_cases h3 : m.val = 3
                    · exact Or.inl (Fin.ext h3)
                    · exact Or.inr (Fin.ext (by omega))
                  rcases hm_eq with rfl | rfl <;> simp
      
      have hPrism3VertReal : ∀ (r₀ r₁ r₂ : Fin R) (m0 m1 : Fin 5) (par : Bool),
          (r = r₀ ∨ r = r₁ ∨ r = r₂) →
          ∃ tp ∈ kstPrism3 (C r₀ m0, C r₁ m0, C r₂ m0) (C r₀ m1, C r₁ m1, C r₂ m1) par,
            ({C r m0, C r m1} : Finset (Fin N_n)) ⊆ zhTetFinset tp := by
        intro r₀ r₁ r₂ m0 m1 par hr3
        rcases hr3 with rfl | rfl | rfl
        · exact (hPrismCol0 (C r m0) (C r₁ m0) (C r₂ m0) (C r m1) (C r₁ m1) (C r₂ m1) par).2
        · exact hPrismCol1Real (C r₀ m0) (C r m0) (C r₂ m0) (C r₀ m1) (C r m1) (C r₂ m1) par
        · exact (hPrismCol2 (C r₀ m0) (C r₁ m0) (C r m0) (C r₀ m1) (C r₁ m1) (C r m1) par).2
      rcases hSplit5 t₁ ht₁ with ⟨hNeg4, _⟩ | ⟨hPos4, _⟩ |
          ⟨a₀, b₀, b₁, b₂, r₀, r₁, r₂, posPar, _, _, hua₀, hub₀, hub₁, hub₂, hs_eq, hEr₀, hEr₁, hEr₂, hE0⟩ |
          ⟨a₀, a₁, a₂, b₀, r₀, r₁, r₂, posPar, _, _, hua₀, hua₁, hua₂, hub₀, hs_eq, hEr₀, hEr₁, hEr₂, hE0⟩ |
          ⟨a₀, a₁, b₀, b₁, r₀₀, r₀₁, r₁₀, r₁₁, posPar, _, _, hua₀, hua₁, hub₀, hub₁, hs_eq, hEr₀₀, hEr₀₁, hEr₁₀, hEr₁₁, hE0⟩
      · exfalso; have := hNeg4 b hb_t1; linarith
      · exfalso; have := hPos4 a ha_t1; linarith
      · 
        have ha_eq : a = a₀ := by
          have hm : a ∈ ({a₀, b₀, b₁, b₂} : Finset (Fin M.n)) := hs_eq ▸ ha_t1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h
          · exact h
          · rw [h] at hua; linarith
          · rw [h] at hua; linarith
          · rw [h] at hua; linarith
        have hb_3 : (b = b₀ ∧ r = r₀) ∨ (b = b₁ ∧ r = r₁) ∨ (b = b₂ ∧ r = r₂) := by
          have hm : b ∈ ({a₀, b₀, b₁, b₂} : Finset (Fin M.n)) := hs_eq ▸ hb_t1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h
          · rw [h] at hub; linarith
          · exact Or.inl ⟨h, hE_inj (by rw [hEr, hEr₀, ha_eq, h])⟩
          · exact Or.inr (Or.inl ⟨h, hE_inj (by rw [hEr, hEr₁, ha_eq, h])⟩)
          · exact Or.inr (Or.inr ⟨h, hE_inj (by rw [hEr, hEr₂, ha_eq, h])⟩)
        have hr_3 : r = r₀ ∨ r = r₁ ∨ r = r₂ := by rcases hb_3 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> tauto
        rcases hSubEdge with hBot | hTop | ⟨k, hMid⟩
        · refine ⟨kstOrientFix (O a₀, C r₀ 0, C r₁ 0, C r₂ 0) posPar, by rw [hE0]; simp,
            Finset.Subset.trans hBot ?_⟩
          rw [ha_eq]
          rcases hr_3 with hr | hr | hr
          · rw [hr]; exact hSub2_01 _ _ _ _ posPar
          · rw [hr]; exact hSub2_02 _ _ _ _ posPar
          · rw [hr]; exact hSub2_03 _ _ _ _ posPar
        · have hTopReal : ∃ tp ∈ kstPrism3 (C r₀ 4, C r₁ 4, C r₂ 4) (O b₀, O b₁, O b₂) posPar,
              ({C r 4, O b} : Finset (Fin N_n)) ⊆ zhTetFinset tp := by
            rcases hb_3 with ⟨hb_eq, hr_eq⟩ | ⟨hb_eq, hr_eq⟩ | ⟨hb_eq, hr_eq⟩
            · rw [hb_eq, hr_eq]; exact (hPrismCol0 _ _ _ _ _ _ posPar).2
            · rw [hb_eq, hr_eq]; exact hPrismCol1Real _ _ _ _ _ _ posPar
            · rw [hb_eq, hr_eq]; exact (hPrismCol2 _ _ _ _ _ _ posPar).2
          obtain ⟨tp, htp, htp_sub⟩ := hTopReal
          exact ⟨tp, by rw [hE0]; exact List.mem_append_right _ htp, Finset.Subset.trans hTop htp_sub⟩
        · obtain ⟨tp, htp, htp_sub⟩ :=
            hPrism3VertReal r₀ r₁ r₂ ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ posPar hr_3
          refine ⟨tp, ?_, Finset.Subset.trans hMid htp_sub⟩
          rw [hE0]
          exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, htp⟩))
      · 
        have hb_eq : b = b₀ := by
          have hm : b ∈ ({a₀, a₁, a₂, b₀} : Finset (Fin M.n)) := hs_eq ▸ hb_t1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h
          · rw [h] at hub; linarith
          · rw [h] at hub; linarith
          · rw [h] at hub; linarith
          · exact h
        have ha_3 : (a = a₀ ∧ r = r₀) ∨ (a = a₁ ∧ r = r₁) ∨ (a = a₂ ∧ r = r₂) := by
          have hm : a ∈ ({a₀, a₁, a₂, b₀} : Finset (Fin M.n)) := hs_eq ▸ ha_t1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h
          · exact Or.inl ⟨h, hE_inj (by rw [hEr, hEr₀, h, hb_eq])⟩
          · exact Or.inr (Or.inl ⟨h, hE_inj (by rw [hEr, hEr₁, h, hb_eq])⟩)
          · exact Or.inr (Or.inr ⟨h, hE_inj (by rw [hEr, hEr₂, h, hb_eq])⟩)
          · rw [h] at hua; linarith
        have hr_3 : r = r₀ ∨ r = r₁ ∨ r = r₂ := by rcases ha_3 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> tauto
        rcases hSubEdge with hBot | hTop | ⟨k, hMid⟩
        · have hBotReal : ∃ tp ∈ kstPrism3 (C r₀ 0, C r₁ 0, C r₂ 0) (O a₀, O a₁, O a₂) (!posPar),
              ({C r 0, O a} : Finset (Fin N_n)) ⊆ zhTetFinset tp := by
            rcases ha_3 with ⟨ha_eq, hr_eq⟩ | ⟨ha_eq, hr_eq⟩ | ⟨ha_eq, hr_eq⟩
            · rw [ha_eq, hr_eq]; exact (hPrismCol0 _ _ _ _ _ _ (!posPar)).2
            · rw [ha_eq, hr_eq]; exact hPrismCol1Real _ _ _ _ _ _ (!posPar)
            · rw [ha_eq, hr_eq]; exact (hPrismCol2 _ _ _ _ _ _ (!posPar)).2
          obtain ⟨tp, htp, htp_sub⟩ := hBotReal
          refine ⟨tp, by rw [hE0]; exact List.mem_append_left _ (List.mem_append_left _ htp), ?_⟩
          rw [hPairComm] at hBot
          exact Finset.Subset.trans hBot htp_sub
        · refine ⟨kstOrientFix (C r₀ 4, C r₁ 4, C r₂ 4, O b₀) posPar,
            by rw [hE0]; exact List.mem_append_right _ (by simp), Finset.Subset.trans hTop ?_⟩
          rw [hb_eq]
          rcases hr_3 with hr | hr | hr
          · rw [hr]; exact hSub2_03 _ _ _ _ posPar
          · rw [hr]; exact hSub2_13 _ _ _ _ posPar
          · rw [hr]; exact hSub2_23 _ _ _ _ posPar
        · obtain ⟨tp, htp, htp_sub⟩ :=
            hPrism3VertReal r₀ r₁ r₂ ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ posPar hr_3
          refine ⟨tp, ?_, Finset.Subset.trans hMid htp_sub⟩
          rw [hE0]
          exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, htp⟩))
      · 
        have ha_2 : a = a₀ ∨ a = a₁ := by
          have hm : a ∈ ({a₀, a₁, b₀, b₁} : Finset (Fin M.n)) := hs_eq ▸ ha_t1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · rw [h] at hua; linarith
          · rw [h] at hua; linarith
        have hb_2 : b = b₀ ∨ b = b₁ := by
          have hm : b ∈ ({a₀, a₁, b₀, b₁} : Finset (Fin M.n)) := hs_eq ▸ hb_t1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h
          · rw [h] at hub; linarith
          · rw [h] at hub; linarith
          · exact Or.inl h
          · exact Or.inr h
        have hab_4 : (a = a₀ ∧ b = b₀ ∧ r = r₀₀) ∨ (a = a₀ ∧ b = b₁ ∧ r = r₀₁) ∨
            (a = a₁ ∧ b = b₀ ∧ r = r₁₀) ∨ (a = a₁ ∧ b = b₁ ∧ r = r₁₁) := by
          rcases ha_2 with ha_eq | ha_eq <;> rcases hb_2 with hb_eq | hb_eq
          · exact Or.inl ⟨ha_eq, hb_eq, hE_inj (by rw [hEr, hEr₀₀, ha_eq, hb_eq])⟩
          · exact Or.inr (Or.inl ⟨ha_eq, hb_eq, hE_inj (by rw [hEr, hEr₀₁, ha_eq, hb_eq])⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨ha_eq, hb_eq, hE_inj (by rw [hEr, hEr₁₀, ha_eq, hb_eq])⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨ha_eq, hb_eq, hE_inj (by rw [hEr, hEr₁₁, ha_eq, hb_eq])⟩))
        rcases hSubEdge with hBot | hTop | ⟨k, hMid⟩
        · rw [hPairComm] at hBot
          rcases hab_4 with ⟨ha_eq, _, hr_eq⟩ | ⟨ha_eq, _, hr_eq⟩ | ⟨ha_eq, _, hr_eq⟩ | ⟨ha_eq, _, hr_eq⟩
          · refine ⟨kstOrientFix (C r₀₀ 0, C r₀₁ 0, O a₀, O a₁) posPar,
              by rw [hE0]; exact List.mem_append_left _ (List.mem_append_left _ (by simp [kstPrism3])),
              Finset.Subset.trans hBot ?_⟩
            rw [ha_eq, hr_eq]; exact hSub2_02 _ _ _ _ posPar
          · refine ⟨kstOrientFix (C r₀₀ 0, C r₀₁ 0, O a₀, O a₁) posPar,
              by rw [hE0]; exact List.mem_append_left _ (List.mem_append_left _ (by simp [kstPrism3])),
              Finset.Subset.trans hBot ?_⟩
            rw [ha_eq, hr_eq]; exact hSub2_12 _ _ _ _ posPar
          · refine ⟨kstOrientFix (C r₀₀ 0, C r₁₀ 0, C r₁₁ 0, O a₁) posPar,
              by rw [hE0]; exact List.mem_append_left _ (List.mem_append_left _ (by simp [kstPrism3])),
              Finset.Subset.trans hBot ?_⟩
            rw [ha_eq, hr_eq]; exact hSub2_13 _ _ _ _ posPar
          · refine ⟨kstOrientFix (C r₀₀ 0, C r₁₀ 0, C r₁₁ 0, O a₁) posPar,
              by rw [hE0]; exact List.mem_append_left _ (List.mem_append_left _ (by simp [kstPrism3])),
              Finset.Subset.trans hBot ?_⟩
            rw [ha_eq, hr_eq]; exact hSub2_23 _ _ _ _ posPar
        · rcases hab_4 with ⟨_, hb_eq, hr_eq⟩ | ⟨_, hb_eq, hr_eq⟩ | ⟨_, hb_eq, hr_eq⟩ | ⟨_, hb_eq, hr_eq⟩
          · refine ⟨kstOrientFix (C r₀₀ 4, C r₁₀ 4, O b₀, O b₁) posPar,
              by rw [hE0]; exact List.mem_append_right _ (by simp [kstPrism3]),
              Finset.Subset.trans hTop ?_⟩
            rw [hb_eq, hr_eq]; exact hSub2_02 _ _ _ _ posPar
          · refine ⟨kstOrientFix (C r₀₀ 4, C r₀₁ 4, C r₁₁ 4, O b₁) posPar,
              by rw [hE0]; exact List.mem_append_right _ (by simp [kstPrism3]),
              Finset.Subset.trans hTop ?_⟩
            rw [hb_eq, hr_eq]; exact hSub2_13 _ _ _ _ posPar
          · refine ⟨kstOrientFix (C r₀₀ 4, C r₁₀ 4, O b₀, O b₁) posPar,
              by rw [hE0]; exact List.mem_append_right _ (by simp [kstPrism3]),
              Finset.Subset.trans hTop ?_⟩
            rw [hb_eq, hr_eq]; exact hSub2_12 _ _ _ _ posPar
          · refine ⟨kstOrientFix (C r₀₀ 4, C r₀₁ 4, C r₁₁ 4, O b₁) posPar,
              by rw [hE0]; exact List.mem_append_right _ (by simp [kstPrism3]),
              Finset.Subset.trans hTop ?_⟩
            rw [hb_eq, hr_eq]; exact hSub2_23 _ _ _ _ posPar
        · let m0 : Fin 5 := ⟨k.val, by omega⟩
          let m1 : Fin 5 := ⟨k.val + 1, by omega⟩
          rcases hab_4 with ⟨_, _, hr_eq⟩ | ⟨_, _, hr_eq⟩ | ⟨_, _, hr_eq⟩ | ⟨_, _, hr_eq⟩
          · obtain ⟨tp, htp, htp_sub⟩ :=
              hPrism3VertReal r₀₀ r₀₁ r₁₁ m0 m1 posPar (Or.inl hr_eq)
            refine ⟨tp, ?_, Finset.Subset.trans hMid htp_sub⟩
            rw [hE0]
            exact List.mem_append_left _ (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, List.mem_append_left _ htp⟩))
          · obtain ⟨tp, htp, htp_sub⟩ :=
              hPrism3VertReal r₀₀ r₀₁ r₁₁ m0 m1 posPar (Or.inr (Or.inl hr_eq))
            refine ⟨tp, ?_, Finset.Subset.trans hMid htp_sub⟩
            rw [hE0]
            exact List.mem_append_left _ (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, List.mem_append_left _ htp⟩))
          · obtain ⟨tp, htp, htp_sub⟩ :=
              hPrism3VertReal r₀₀ r₁₀ r₁₁ m0 m1 (!posPar) (Or.inr (Or.inl hr_eq))
            refine ⟨tp, ?_, Finset.Subset.trans hMid htp_sub⟩
            rw [hE0]
            exact List.mem_append_left _ (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, List.mem_append_right _ htp⟩))
          · obtain ⟨tp, htp, htp_sub⟩ :=
              hPrism3VertReal r₀₀ r₀₁ r₁₁ m0 m1 posPar (Or.inr (Or.inr hr_eq))
            refine ⟨tp, ?_, Finset.Subset.trans hMid htp_sub⟩
            rw [hE0]
            exact List.mem_append_left _ (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, List.mem_append_left _ htp⟩))
    · 
      have hF_eq : F = {p₀, p₁, q₀} := hF_eq
      have hp0_t1 : p₀ ∈ zhTetFinset t₁ := Finset.inter_subset_left (show p₀ ∈ F by rw [hF_eq]; simp)
      have hp1_t1 : p₁ ∈ zhTetFinset t₁ := Finset.inter_subset_left (show p₁ ∈ F by rw [hF_eq]; simp)
      have hq0_t1 : q₀ ∈ zhTetFinset t₁ := Finset.inter_subset_left (show q₀ ∈ F by rw [hF_eq]; simp)
      obtain ⟨r_a, _, hEra⟩ := hFindMem E (p₀, q₀) ((hMemE (p₀, q₀)).mpr ⟨hup0, huq0, t₁, ht₁, hp0_t1, hq0_t1⟩)
      obtain ⟨r_b, _, hErb⟩ := hFindMem E (p₁, q₀) ((hMemE (p₁, q₀)).mpr ⟨hup1, huq0, t₁, ht₁, hp1_t1, hq0_t1⟩)
      let IsCanon21 (τ : Finset (Fin N_n)) : Prop :=
        τ = {C r_a 0, O p₀, O p₁} ∨
        τ = {C r_a 0, C r_b 0, O p₁} ∨
        τ = {C r_a 4, C r_b 4, O q₀} ∨
        ∃ m : Fin 4,
          τ = {C r_a ⟨m.val, by omega⟩, C r_b ⟨m.val, by omega⟩, C r_b ⟨m.val + 1, by omega⟩} ∨
          τ = {C r_a ⟨m.val, by omega⟩, C r_a ⟨m.val + 1, by omega⟩, C r_b ⟨m.val + 1, by omega⟩}
      have hTwoOneRegime : ∀ t ∈ M.tets, F ⊆ zhTetFinset t →
          (∀ tp ∈ emit t, ∀ S : Finset (Fin N_n),
            S ⊆ zhTetFinset tp →
            (∀ v : Fin M.n, O v ∈ S → v ∈ F) →
            (∀ (r : Fin R) (m : Fin 5), C r m ∈ S → (E[r.val]'r.isLt).1 ∈ F ∧ (E[r.val]'r.isLt).2 ∈ F) →
            ∃ τ, IsCanon21 τ ∧ S ⊆ τ) ∧
          (∀ τ, IsCanon21 τ → ∃ tp ∈ emit t, τ ⊆ zhTetFinset tp) := by
        intro t ht hF_sub
        have hp0_t : p₀ ∈ zhTetFinset t := hF_sub (by rw [hF_eq]; simp)
        have hp1_t : p₁ ∈ zhTetFinset t := hF_sub (by rw [hF_eq]; simp)
        have hq0_t : q₀ ∈ zhTetFinset t := hF_sub (by rw [hF_eq]; simp)
        rcases hSplit5 t ht with ⟨hNeg4, _⟩ | ⟨hPos4, _⟩ |
            ⟨a₀, b₀, b₁, b₂, r₀, r₁, r₂, posPar, _, _, hua₀, hub₀, hub₁, hub₂, hs_eq, _, _, _, _⟩ |
            ⟨a₀, a₁, a₂, b₀, r₀, r₁, r₂, posPar, ha01, ha12, hua₀, hua₁, hua₂, hub₀, hs_eq, hEr₀, hEr₁, hEr₂, hE0⟩ |
            ⟨a₀, a₁, b₀, b₁, r₀₀, r₀₁, r₁₀, r₁₁, posPar, ha01, hb01, hua₀, hua₁, hub₀, hub₁, hs_eq, hEr₀₀, hEr₀₁, hEr₁₀, hEr₁₁, hE0⟩
        · exfalso; have := hNeg4 q₀ hq0_t; linarith
        · exfalso; have := hPos4 p₀ hp0_t; linarith
        · exfalso
          have hm0 : p₀ ∈ ({a₀, b₀, b₁, b₂} : Finset (Fin M.n)) := hs_eq ▸ hp0_t
          have hm1 : p₁ ∈ ({a₀, b₀, b₁, b₂} : Finset (Fin M.n)) := hs_eq ▸ hp1_t
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
          have he0 : p₀ = a₀ := by
            rcases hm0 with h | h | h | h
            · exact h
            · rw [h] at hup0; linarith
            · rw [h] at hup0; linarith
            · rw [h] at hup0; linarith
          have he1 : p₁ = a₀ := by
            rcases hm1 with h | h | h | h
            · exact h
            · rw [h] at hup1; linarith
            · rw [h] at hup1; linarith
            · rw [h] at hup1; linarith
          rw [he0, he1] at hp01; exact lt_irrefl a₀ hp01
        · 
          have hq0_eq : q₀ = b₀ := by
            have hm : q₀ ∈ ({a₀, a₁, a₂, b₀} : Finset (Fin M.n)) := hs_eq ▸ hq0_t
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h | h | h
            · rw [h] at huq0; linarith
            · rw [h] at huq0; linarith
            · rw [h] at huq0; linarith
            · exact h
          have ha02 : a₀ < a₂ := lt_trans ha01 ha12
          have hp0_3 : p₀ = a₀ ∨ p₀ = a₁ ∨ p₀ = a₂ := by
            have hm : p₀ ∈ ({a₀, a₁, a₂, b₀} : Finset (Fin M.n)) := hs_eq ▸ hp0_t
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
            · rw [h] at hup0; linarith
          have hp1_3 : p₁ = a₀ ∨ p₁ = a₁ ∨ p₁ = a₂ := by
            have hm : p₁ ∈ ({a₀, a₁, a₂, b₀} : Finset (Fin M.n)) := hs_eq ▸ hp1_t
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
            · rw [h] at hup1; linarith
          have hWall3 : (p₀ = a₀ ∧ p₁ = a₁) ∨ (p₀ = a₀ ∧ p₁ = a₂) ∨ (p₀ = a₁ ∧ p₁ = a₂) := by
            rcases hp0_3 with h0 | h0 | h0 <;> rcases hp1_3 with h1 | h1 | h1
            · rw [h0, h1] at hp01; exact absurd hp01 (lt_irrefl _)
            · exact Or.inl ⟨h0, h1⟩
            · exact Or.inr (Or.inl ⟨h0, h1⟩)
            · rw [h0, h1] at hp01; exact absurd hp01 (lt_asymm ha01)
            · rw [h0, h1] at hp01; exact absurd hp01 (lt_irrefl _)
            · exact Or.inr (Or.inr ⟨h0, h1⟩)
            · rw [h0, h1] at hp01; exact absurd hp01 (lt_asymm ha02)
            · rw [h0, h1] at hp01; exact absurd hp01 (lt_asymm ha12)
            · rw [h0, h1] at hp01; exact absurd hp01 (lt_irrefl _)
          rcases hWall3 with ⟨hp0_eq, hp1_eq⟩ | ⟨hp0_eq, hp1_eq⟩ | ⟨hp0_eq, hp1_eq⟩
          · 
            have hr0_eq : r₀ = r_a := hE_inj (by rw [hEr₀, hEra, hp0_eq, hq0_eq])
            have hr1_eq : r₁ = r_b := hE_inj (by rw [hEr₁, hErb, hp1_eq, hq0_eq])
            have ha2_not : a₂ ∉ F := by
              rw [hF_eq, hp0_eq, hp1_eq, hq0_eq]
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨ne_of_gt ha02, ne_of_gt ha12, fun h => by rw [h] at hua₂; linarith⟩
            refine ⟨?_, ?_⟩
            · intro tp htp S hS hSO hSC
              have hnO2 : O a₂ ∉ S := fun h => ha2_not (hSO a₂ h)
              have hnC2 : ∀ m : Fin 5, C r₂ m ∉ S := fun m h =>
                ha2_not (by have hc := (hSC r₂ m h).1; rwa [hEr₂] at hc)
              rw [hE0] at htp
              rcases List.mem_append.mp htp with htp12 | htp3
              · rcases List.mem_append.mp htp12 with htp1 | htp2
                · rcases (hPrismWall01 _ _ _ _ _ _ (!posPar)).1 tp htp1 S hS (hnC2 0) hnO2 with hL | hR
                  · exact ⟨_, Or.inr (Or.inl rfl), by rw [← hr0_eq, ← hr1_eq, hp1_eq]; exact hL⟩
                  · exact ⟨_, Or.inl rfl, by rw [← hr0_eq, hp0_eq, hp1_eq]; exact hR⟩
                · rcases List.mem_flatMap.mp htp2 with ⟨m, _, htp_m⟩
                  rcases (hPrismWall01 _ _ _ _ _ _ posPar).1 tp htp_m S hS (hnC2 _) (hnC2 _) with hL | hR
                  · exact ⟨_, Or.inr (Or.inr (Or.inr ⟨m, Or.inl rfl⟩)), by rw [← hr0_eq, ← hr1_eq]; exact hL⟩
                  · exact ⟨_, Or.inr (Or.inr (Or.inr ⟨m, Or.inr rfl⟩)), by rw [← hr0_eq, ← hr1_eq]; exact hR⟩
              · rw [List.mem_singleton.mp htp3] at hS
                refine ⟨_, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
                rw [← hr0_eq, ← hr1_eq, hq0_eq]
                exact (hTopSingle01 _ _ _ _ posPar).1 S hS (hnC2 4)
            · intro τ hτ
              rcases hτ with hτ | hτ | hτ | ⟨m, hτ | hτ⟩
              · obtain ⟨tp, htp, hsub⟩ := (hPrismWall01 (C r₀ 0) (C r₁ 0) (C r₂ 0) (O a₀) (O a₁) (O a₂) (!posPar)).2.2
                exact ⟨tp, by rw [hE0]; exact List.mem_append_left _ (List.mem_append_left _ htp),
                  by rw [hτ, ← hr0_eq, hp0_eq, hp1_eq]; exact hsub⟩
              · obtain ⟨tp, htp, hsub⟩ := (hPrismWall01 (C r₀ 0) (C r₁ 0) (C r₂ 0) (O a₀) (O a₁) (O a₂) (!posPar)).2.1
                exact ⟨tp, by rw [hE0]; exact List.mem_append_left _ (List.mem_append_left _ htp),
                  by rw [hτ, ← hr0_eq, ← hr1_eq, hp1_eq]; exact hsub⟩
              · refine ⟨kstOrientFix (C r₀ 4, C r₁ 4, C r₂ 4, O b₀) posPar,
                  by rw [hE0]; exact List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
                rw [hτ, ← hr0_eq, ← hr1_eq, hq0_eq]
                exact (hTopSingle01 _ _ _ _ posPar).2
              · obtain ⟨tp, htp, hsub⟩ := (hPrismWall01 (C r₀ ⟨m.val, by omega⟩) (C r₁ ⟨m.val, by omega⟩)
                  (C r₂ ⟨m.val, by omega⟩) (C r₀ ⟨m.val + 1, by omega⟩) (C r₁ ⟨m.val + 1, by omega⟩)
                  (C r₂ ⟨m.val + 1, by omega⟩) posPar).2.1
                exact ⟨tp, by rw [hE0]; exact List.mem_append_left _ (List.mem_append_right _
                  (List.mem_flatMap.mpr ⟨m, List.mem_finRange m, htp⟩)),
                  by rw [hτ, ← hr0_eq, ← hr1_eq]; exact hsub⟩
              · obtain ⟨tp, htp, hsub⟩ := (hPrismWall01 (C r₀ ⟨m.val, by omega⟩) (C r₁ ⟨m.val, by omega⟩)
                  (C r₂ ⟨m.val, by omega⟩) (C r₀ ⟨m.val + 1, by omega⟩) (C r₁ ⟨m.val + 1, by omega⟩)
                  (C r₂ ⟨m.val + 1, by omega⟩) posPar).2.2
                exact ⟨tp, by rw [hE0]; exact List.mem_append_left _ (List.mem_append_right _
                  (List.mem_flatMap.mpr ⟨m, List.mem_finRange m, htp⟩)),
                  by rw [hτ, ← hr0_eq, ← hr1_eq]; exact hsub⟩
          · 
            have hr0_eq : r₀ = r_a := hE_inj (by rw [hEr₀, hEra, hp0_eq, hq0_eq])
            have hr2_eq : r₂ = r_b := hE_inj (by rw [hEr₂, hErb, hp1_eq, hq0_eq])
            have ha1_not : a₁ ∉ F := by
              rw [hF_eq, hp0_eq, hp1_eq, hq0_eq]
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨ne_of_gt ha01, ne_of_lt ha12, fun h => by rw [h] at hua₁; linarith⟩
            refine ⟨?_, ?_⟩
            · intro tp htp S hS hSO hSC
              have hnO1 : O a₁ ∉ S := fun h => ha1_not (hSO a₁ h)
              have hnC1 : ∀ m : Fin 5, C r₁ m ∉ S := fun m h =>
                ha1_not (by have hc := (hSC r₁ m h).1; rwa [hEr₁] at hc)
              rw [hE0] at htp
              rcases List.mem_append.mp htp with htp12 | htp3
              · rcases List.mem_append.mp htp12 with htp1 | htp2
                · rcases (hPrismWall02 _ _ _ _ _ _ (!posPar)).1 tp htp1 S hS (hnC1 0) hnO1 with hL | hR
                  · exact ⟨_, Or.inr (Or.inl rfl), by rw [← hr0_eq, ← hr2_eq, hp1_eq]; exact hL⟩
                  · exact ⟨_, Or.inl rfl, by rw [← hr0_eq, hp0_eq, hp1_eq]; exact hR⟩
                · rcases List.mem_flatMap.mp htp2 with ⟨m, _, htp_m⟩
                  rcases (hPrismWall02 _ _ _ _ _ _ posPar).1 tp htp_m S hS (hnC1 _) (hnC1 _) with hL | hR
                  · exact ⟨_, Or.inr (Or.inr (Or.inr ⟨m, Or.inl rfl⟩)), by rw [← hr0_eq, ← hr2_eq]; exact hL⟩
                  · exact ⟨_, Or.inr (Or.inr (Or.inr ⟨m, Or.inr rfl⟩)), by rw [← hr0_eq, ← hr2_eq]; exact hR⟩
              · rw [List.mem_singleton.mp htp3] at hS
                refine ⟨_, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
                rw [← hr0_eq, ← hr2_eq, hq0_eq]
                exact (hTopSingle02 _ _ _ _ posPar).1 S hS (hnC1 4)
            · intro τ hτ
              rcases hτ with hτ | hτ | hτ | ⟨m, hτ | hτ⟩
              · obtain ⟨tp, htp, hsub⟩ := (hPrismWall02 (C r₀ 0) (C r₁ 0) (C r₂ 0) (O a₀) (O a₁) (O a₂) (!posPar)).2.2
                exact ⟨tp, by rw [hE0]; exact List.mem_append_left _ (List.mem_append_left _ htp),
                  by rw [hτ, ← hr0_eq, hp0_eq, hp1_eq]; exact hsub⟩
              · obtain ⟨tp, htp, hsub⟩ := (hPrismWall02 (C r₀ 0) (C r₁ 0) (C r₂ 0) (O a₀) (O a₁) (O a₂) (!posPar)).2.1
                exact ⟨tp, by rw [hE0]; exact List.mem_append_left _ (List.mem_append_left _ htp),
                  by rw [hτ, ← hr0_eq, ← hr2_eq, hp1_eq]; exact hsub⟩
              · refine ⟨kstOrientFix (C r₀ 4, C r₁ 4, C r₂ 4, O b₀) posPar,
                  by rw [hE0]; exact List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
                rw [hτ, ← hr0_eq, ← hr2_eq, hq0_eq]
                exact (hTopSingle02 _ _ _ _ posPar).2
              · obtain ⟨tp, htp, hsub⟩ := (hPrismWall02 (C r₀ ⟨m.val, by omega⟩) (C r₁ ⟨m.val, by omega⟩)
                  (C r₂ ⟨m.val, by omega⟩) (C r₀ ⟨m.val + 1, by omega⟩) (C r₁ ⟨m.val + 1, by omega⟩)
                  (C r₂ ⟨m.val + 1, by omega⟩) posPar).2.1
                exact ⟨tp, by rw [hE0]; exact List.mem_append_left _ (List.mem_append_right _
                  (List.mem_flatMap.mpr ⟨m, List.mem_finRange m, htp⟩)),
                  by rw [hτ, ← hr0_eq, ← hr2_eq]; exact hsub⟩
              · obtain ⟨tp, htp, hsub⟩ := (hPrismWall02 (C r₀ ⟨m.val, by omega⟩) (C r₁ ⟨m.val, by omega⟩)
                  (C r₂ ⟨m.val, by omega⟩) (C r₀ ⟨m.val + 1, by omega⟩) (C r₁ ⟨m.val + 1, by omega⟩)
                  (C r₂ ⟨m.val + 1, by omega⟩) posPar).2.2
                exact ⟨tp, by rw [hE0]; exact List.mem_append_left _ (List.mem_append_right _
                  (List.mem_flatMap.mpr ⟨m, List.mem_finRange m, htp⟩)),
                  by rw [hτ, ← hr0_eq, ← hr2_eq]; exact hsub⟩
          · 
            have hr1_eq : r₁ = r_a := hE_inj (by rw [hEr₁, hEra, hp0_eq, hq0_eq])
            have hr2_eq : r₂ = r_b := hE_inj (by rw [hEr₂, hErb, hp1_eq, hq0_eq])
            have ha0_not : a₀ ∉ F := by
              rw [hF_eq, hp0_eq, hp1_eq, hq0_eq]
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨ne_of_lt ha01, ne_of_lt ha02, fun h => by rw [h] at hua₀; linarith⟩
            refine ⟨?_, ?_⟩
            · intro tp htp S hS hSO hSC
              have hnO0 : O a₀ ∉ S := fun h => ha0_not (hSO a₀ h)
              have hnC0 : ∀ m : Fin 5, C r₀ m ∉ S := fun m h =>
                ha0_not (by have hc := (hSC r₀ m h).1; rwa [hEr₀] at hc)
              rw [hE0] at htp
              rcases List.mem_append.mp htp with htp12 | htp3
              · rcases List.mem_append.mp htp12 with htp1 | htp2
                · rcases (hPrismWall12 _ _ _ _ _ _ (!posPar)).1 tp htp1 S hS (hnC0 0) hnO0 with hL | hR
                  · exact ⟨_, Or.inr (Or.inl rfl), by rw [← hr1_eq, ← hr2_eq, hp1_eq]; exact hL⟩
                  · exact ⟨_, Or.inl rfl, by rw [← hr1_eq, hp0_eq, hp1_eq]; exact hR⟩
                · rcases List.mem_flatMap.mp htp2 with ⟨m, _, htp_m⟩
                  rcases (hPrismWall12 _ _ _ _ _ _ posPar).1 tp htp_m S hS (hnC0 _) (hnC0 _) with hL | hR
                  · exact ⟨_, Or.inr (Or.inr (Or.inr ⟨m, Or.inl rfl⟩)), by rw [← hr1_eq, ← hr2_eq]; exact hL⟩
                  · exact ⟨_, Or.inr (Or.inr (Or.inr ⟨m, Or.inr rfl⟩)), by rw [← hr1_eq, ← hr2_eq]; exact hR⟩
              · rw [List.mem_singleton.mp htp3] at hS
                refine ⟨_, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
                rw [← hr1_eq, ← hr2_eq, hq0_eq]
                exact (hTopSingle12 _ _ _ _ posPar).1 S hS (hnC0 4)
            · intro τ hτ
              rcases hτ with hτ | hτ | hτ | ⟨m, hτ | hτ⟩
              · obtain ⟨tp, htp, hsub⟩ := (hPrismWall12 (C r₀ 0) (C r₁ 0) (C r₂ 0) (O a₀) (O a₁) (O a₂) (!posPar)).2.2
                exact ⟨tp, by rw [hE0]; exact List.mem_append_left _ (List.mem_append_left _ htp),
                  by rw [hτ, ← hr1_eq, hp0_eq, hp1_eq]; exact hsub⟩
              · obtain ⟨tp, htp, hsub⟩ := (hPrismWall12 (C r₀ 0) (C r₁ 0) (C r₂ 0) (O a₀) (O a₁) (O a₂) (!posPar)).2.1
                exact ⟨tp, by rw [hE0]; exact List.mem_append_left _ (List.mem_append_left _ htp),
                  by rw [hτ, ← hr1_eq, ← hr2_eq, hp1_eq]; exact hsub⟩
              · refine ⟨kstOrientFix (C r₀ 4, C r₁ 4, C r₂ 4, O b₀) posPar,
                  by rw [hE0]; exact List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
                rw [hτ, ← hr1_eq, ← hr2_eq, hq0_eq]
                exact (hTopSingle12 _ _ _ _ posPar).2
              · obtain ⟨tp, htp, hsub⟩ := (hPrismWall12 (C r₀ ⟨m.val, by omega⟩) (C r₁ ⟨m.val, by omega⟩)
                  (C r₂ ⟨m.val, by omega⟩) (C r₀ ⟨m.val + 1, by omega⟩) (C r₁ ⟨m.val + 1, by omega⟩)
                  (C r₂ ⟨m.val + 1, by omega⟩) posPar).2.1
                exact ⟨tp, by rw [hE0]; exact List.mem_append_left _ (List.mem_append_right _
                  (List.mem_flatMap.mpr ⟨m, List.mem_finRange m, htp⟩)),
                  by rw [hτ, ← hr1_eq, ← hr2_eq]; exact hsub⟩
              · obtain ⟨tp, htp, hsub⟩ := (hPrismWall12 (C r₀ ⟨m.val, by omega⟩) (C r₁ ⟨m.val, by omega⟩)
                  (C r₂ ⟨m.val, by omega⟩) (C r₀ ⟨m.val + 1, by omega⟩) (C r₁ ⟨m.val + 1, by omega⟩)
                  (C r₂ ⟨m.val + 1, by omega⟩) posPar).2.2
                exact ⟨tp, by rw [hE0]; exact List.mem_append_left _ (List.mem_append_right _
                  (List.mem_flatMap.mpr ⟨m, List.mem_finRange m, htp⟩)),
                  by rw [hτ, ← hr1_eq, ← hr2_eq]; exact hsub⟩
        · 
          have hp0_2 : p₀ = a₀ ∨ p₀ = a₁ := by
            have hm : p₀ ∈ ({a₀, a₁, b₀, b₁} : Finset (Fin M.n)) := hs_eq ▸ hp0_t
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · rw [h] at hup0; linarith
            · rw [h] at hup0; linarith
          have hp1_2 : p₁ = a₀ ∨ p₁ = a₁ := by
            have hm : p₁ ∈ ({a₀, a₁, b₀, b₁} : Finset (Fin M.n)) := hs_eq ▸ hp1_t
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · rw [h] at hup1; linarith
            · rw [h] at hup1; linarith
          have hp_eq : p₀ = a₀ ∧ p₁ = a₁ := by
            rcases hp0_2 with h0 | h0 <;> rcases hp1_2 with h1 | h1
            · rw [h0, h1] at hp01; exact absurd hp01 (lt_irrefl _)
            · exact ⟨h0, h1⟩
            · rw [h0, h1] at hp01; exact absurd hp01 (lt_asymm ha01)
            · rw [h0, h1] at hp01; exact absurd hp01 (lt_irrefl _)
          rcases hp_eq with ⟨hp0_eq, hp1_eq⟩
          have hq0_2 : q₀ = b₀ ∨ q₀ = b₁ := by
            have hm : q₀ ∈ ({a₀, a₁, b₀, b₁} : Finset (Fin M.n)) := hs_eq ▸ hq0_t
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h | h | h
            · rw [h] at huq0; linarith
            · rw [h] at huq0; linarith
            · exact Or.inl h
            · exact Or.inr h
          rcases hq0_2 with hq0_eq | hq0_eq
          · 
            have hr00_eq : r₀₀ = r_a := hE_inj (by rw [hEr₀₀, hEra, hp0_eq, hq0_eq])
            have hr10_eq : r₁₀ = r_b := hE_inj (by rw [hEr₁₀, hErb, hp1_eq, hq0_eq])
            have hb1_not : b₁ ∉ F := by
              rw [hF_eq, hp0_eq, hp1_eq, hq0_eq]
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => by rw [h] at hub₁; linarith,
                     fun h => by rw [h] at hub₁; linarith, ne_of_gt hb01⟩
            refine ⟨?_, ?_⟩
            · intro tp htp S hS hSO hSC
              have hnOb1 : O b₁ ∉ S := fun h => hb1_not (hSO b₁ h)
              have hnC01 : ∀ m : Fin 5, C r₀₁ m ∉ S := fun m h =>
                hb1_not (by have hc := (hSC r₀₁ m h).2; rwa [hEr₀₁] at hc)
              have hnC11 : ∀ m : Fin 5, C r₁₁ m ∉ S := fun m h =>
                hb1_not (by have hc := (hSC r₁₁ m h).2; rwa [hEr₁₁] at hc)
              rw [hE0] at htp
              rcases List.mem_append.mp htp with htp12 | htp3
              · rcases List.mem_append.mp htp12 with htp1 | htp2
                · rcases (hPrismWall02 _ _ _ _ _ _ posPar).1 tp htp1 S hS (hnC01 0) (hnC11 0) with hL | hR
                  · exact ⟨_, Or.inl rfl, by rw [← hr00_eq, hp0_eq, hp1_eq]; exact hL⟩
                  · exact ⟨_, Or.inr (Or.inl rfl), by rw [← hr00_eq, ← hr10_eq, hp1_eq]; exact hR⟩
                · rcases List.mem_flatMap.mp htp2 with ⟨m, _, htp_m⟩
                  rcases List.mem_append.mp htp_m with hm1 | hm2
                  · have hCol := (hPrismCol0 _ _ _ _ _ _ posPar).1 tp hm1 S hS
                      (hnC01 _) (hnC11 _) (hnC01 _) (hnC11 _)
                    rw [hr00_eq] at hCol
                    exact ⟨_, Or.inr (Or.inr (Or.inr ⟨m, Or.inr rfl⟩)), Finset.Subset.trans hCol (hSub23_01 _ _ _)⟩
                  · rcases (hPrismWall01 _ _ _ _ _ _ (!posPar)).1 tp hm2 S hS (hnC11 _) (hnC11 _) with hL | hR
                    · exact ⟨_, Or.inr (Or.inr (Or.inr ⟨m, Or.inl rfl⟩)), by rw [← hr00_eq, ← hr10_eq]; exact hL⟩
                    · exact ⟨_, Or.inr (Or.inr (Or.inr ⟨m, Or.inr rfl⟩)), by rw [← hr00_eq, ← hr10_eq]; exact hR⟩
              · have hBase := (hPrismBaseCap _ _ _ _ _ _ posPar).1 tp htp3 S hS (hnC01 4) (hnC11 4) hnOb1
                exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), by rw [← hr00_eq, ← hr10_eq, hq0_eq]; exact hBase⟩
            · intro τ hτ
              rcases hτ with hτ | hτ | hτ | ⟨m, hτ | hτ⟩
              · obtain ⟨tp, htp, hsub⟩ := (hPrismWall02 (C r₀₀ 0) (C r₀₁ 0) (O a₀) (C r₁₀ 0) (C r₁₁ 0) (O a₁) posPar).2.1
                exact ⟨tp, by rw [hE0]; exact List.mem_append_left _ (List.mem_append_left _ htp),
                  by rw [hτ, ← hr00_eq, hp0_eq, hp1_eq]; exact hsub⟩
              · obtain ⟨tp, htp, hsub⟩ := (hPrismWall02 (C r₀₀ 0) (C r₀₁ 0) (O a₀) (C r₁₀ 0) (C r₁₁ 0) (O a₁) posPar).2.2
                exact ⟨tp, by rw [hE0]; exact List.mem_append_left _ (List.mem_append_left _ htp),
                  by rw [hτ, ← hr00_eq, ← hr10_eq, hp1_eq]; exact hsub⟩
              · obtain ⟨tp, htp, hsub⟩ := (hPrismBaseCap (C r₀₀ 4) (C r₁₀ 4) (O b₀) (C r₀₁ 4) (C r₁₁ 4) (O b₁) posPar).2
                exact ⟨tp, by rw [hE0]; exact List.mem_append_right _ htp,
                  by rw [hτ, ← hr00_eq, ← hr10_eq, hq0_eq]; exact hsub⟩
              · obtain ⟨tp, htp, hsub⟩ := (hPrismWall01 (C r₀₀ ⟨m.val, by omega⟩) (C r₁₀ ⟨m.val, by omega⟩)
                  (C r₁₁ ⟨m.val, by omega⟩) (C r₀₀ ⟨m.val + 1, by omega⟩) (C r₁₀ ⟨m.val + 1, by omega⟩)
                  (C r₁₁ ⟨m.val + 1, by omega⟩) (!posPar)).2.1
                exact ⟨tp, by rw [hE0]; exact List.mem_append_left _ (List.mem_append_right _
                  (List.mem_flatMap.mpr ⟨m, List.mem_finRange m, List.mem_append_right _ htp⟩)),
                  by rw [hτ, ← hr00_eq, ← hr10_eq]; exact hsub⟩
              · obtain ⟨tp, htp, hsub⟩ := (hPrismWall01 (C r₀₀ ⟨m.val, by omega⟩) (C r₁₀ ⟨m.val, by omega⟩)
                  (C r₁₁ ⟨m.val, by omega⟩) (C r₀₀ ⟨m.val + 1, by omega⟩) (C r₁₀ ⟨m.val + 1, by omega⟩)
                  (C r₁₁ ⟨m.val + 1, by omega⟩) (!posPar)).2.2
                exact ⟨tp, by rw [hE0]; exact List.mem_append_left _ (List.mem_append_right _
                  (List.mem_flatMap.mpr ⟨m, List.mem_finRange m, List.mem_append_right _ htp⟩)),
                  by rw [hτ, ← hr00_eq, ← hr10_eq]; exact hsub⟩
          · 
            have hr01_eq : r₀₁ = r_a := hE_inj (by rw [hEr₀₁, hEra, hp0_eq, hq0_eq])
            have hr11_eq : r₁₁ = r_b := hE_inj (by rw [hEr₁₁, hErb, hp1_eq, hq0_eq])
            have hb0_not : b₀ ∉ F := by
              rw [hF_eq, hp0_eq, hp1_eq, hq0_eq]
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => by rw [h] at hub₀; linarith,
                     fun h => by rw [h] at hub₀; linarith, ne_of_lt hb01⟩
            refine ⟨?_, ?_⟩
            · intro tp htp S hS hSO hSC
              have hnOb0 : O b₀ ∉ S := fun h => hb0_not (hSO b₀ h)
              have hnC00 : ∀ m : Fin 5, C r₀₀ m ∉ S := fun m h =>
                hb0_not (by have hc := (hSC r₀₀ m h).2; rwa [hEr₀₀] at hc)
              have hnC10 : ∀ m : Fin 5, C r₁₀ m ∉ S := fun m h =>
                hb0_not (by have hc := (hSC r₁₀ m h).2; rwa [hEr₁₀] at hc)
              rw [hE0] at htp
              rcases List.mem_append.mp htp with htp12 | htp3
              · rcases List.mem_append.mp htp12 with htp1 | htp2
                · rcases (hPrismWall12 _ _ _ _ _ _ posPar).1 tp htp1 S hS (hnC00 0) (hnC10 0) with hL | hR
                  · exact ⟨_, Or.inl rfl, by rw [← hr01_eq, hp0_eq, hp1_eq]; exact hL⟩
                  · exact ⟨_, Or.inr (Or.inl rfl), by rw [← hr01_eq, ← hr11_eq, hp1_eq]; exact hR⟩
                · rcases List.mem_flatMap.mp htp2 with ⟨m, _, htp_m⟩
                  rcases List.mem_append.mp htp_m with hm1 | hm2
                  · rcases (hPrismWall12 _ _ _ _ _ _ posPar).1 tp hm1 S hS (hnC00 _) (hnC00 _) with hL | hR
                    · exact ⟨_, Or.inr (Or.inr (Or.inr ⟨m, Or.inl rfl⟩)), by rw [← hr01_eq, ← hr11_eq]; exact hL⟩
                    · exact ⟨_, Or.inr (Or.inr (Or.inr ⟨m, Or.inr rfl⟩)), by rw [← hr01_eq, ← hr11_eq]; exact hR⟩
                  · have hCol := (hPrismCol2 _ _ _ _ _ _ (!posPar)).1 tp hm2 S hS
                      (hnC00 _) (hnC10 _) (hnC00 _) (hnC10 _)
                    rw [hr11_eq] at hCol
                    exact ⟨_, Or.inr (Or.inr (Or.inr ⟨m, Or.inl rfl⟩)), Finset.Subset.trans hCol (hSub23_12 _ _ _)⟩
              · have hTop := (hPrismTopCap _ _ _ _ _ _ posPar).1 tp htp3 S hS (hnC00 4) (hnC10 4) hnOb0
                exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), by rw [← hr01_eq, ← hr11_eq, hq0_eq]; exact hTop⟩
            · intro τ hτ
              rcases hτ with hτ | hτ | hτ | ⟨m, hτ | hτ⟩
              · obtain ⟨tp, htp, hsub⟩ := (hPrismWall12 (C r₀₀ 0) (C r₀₁ 0) (O a₀) (C r₁₀ 0) (C r₁₁ 0) (O a₁) posPar).2.1
                exact ⟨tp, by rw [hE0]; exact List.mem_append_left _ (List.mem_append_left _ htp),
                  by rw [hτ, ← hr01_eq, hp0_eq, hp1_eq]; exact hsub⟩
              · obtain ⟨tp, htp, hsub⟩ := (hPrismWall12 (C r₀₀ 0) (C r₀₁ 0) (O a₀) (C r₁₀ 0) (C r₁₁ 0) (O a₁) posPar).2.2
                exact ⟨tp, by rw [hE0]; exact List.mem_append_left _ (List.mem_append_left _ htp),
                  by rw [hτ, ← hr01_eq, ← hr11_eq, hp1_eq]; exact hsub⟩
              · obtain ⟨tp, htp, hsub⟩ := (hPrismTopCap (C r₀₀ 4) (C r₁₀ 4) (O b₀) (C r₀₁ 4) (C r₁₁ 4) (O b₁) posPar).2
                exact ⟨tp, by rw [hE0]; exact List.mem_append_right _ htp,
                  by rw [hτ, ← hr01_eq, ← hr11_eq, hq0_eq]; exact hsub⟩
              · obtain ⟨tp, htp, hsub⟩ := (hPrismWall12 (C r₀₀ ⟨m.val, by omega⟩) (C r₀₁ ⟨m.val, by omega⟩)
                  (C r₁₁ ⟨m.val, by omega⟩) (C r₀₀ ⟨m.val + 1, by omega⟩) (C r₀₁ ⟨m.val + 1, by omega⟩)
                  (C r₁₁ ⟨m.val + 1, by omega⟩) posPar).2.1
                exact ⟨tp, by rw [hE0]; exact List.mem_append_left _ (List.mem_append_right _
                  (List.mem_flatMap.mpr ⟨m, List.mem_finRange m, List.mem_append_left _ htp⟩)),
                  by rw [hτ, ← hr01_eq, ← hr11_eq]; exact hsub⟩
              · obtain ⟨tp, htp, hsub⟩ := (hPrismWall12 (C r₀₀ ⟨m.val, by omega⟩) (C r₀₁ ⟨m.val, by omega⟩)
                  (C r₁₁ ⟨m.val, by omega⟩) (C r₀₀ ⟨m.val + 1, by omega⟩) (C r₀₁ ⟨m.val + 1, by omega⟩)
                  (C r₁₁ ⟨m.val + 1, by omega⟩) posPar).2.2
                exact ⟨tp, by rw [hE0]; exact List.mem_append_left _ (List.mem_append_right _
                  (List.mem_flatMap.mpr ⟨m, List.mem_finRange m, List.mem_append_left _ htp⟩)),
                  by rw [hτ, ← hr01_eq, ← hr11_eq]; exact hsub⟩
      obtain ⟨τ, hτ, hσ'_τ⟩ :=
        (hTwoOneRegime t₂ ht₂ Finset.inter_subset_right).1 t'₂ ht'₂ σ' hσ'_sub hSuppO hSuppC
      obtain ⟨t''₁, ht''₁, hτ_sub⟩ := (hTwoOneRegime t₁ ht₁ Finset.inter_subset_left).2 τ hτ
      exact ⟨t''₁, ht''₁, Finset.Subset.trans hσ'_τ hτ_sub⟩
    · 
      have hF_eq : F = {p₀, q₀, q₁} := hF_eq
      have hp0_t1 : p₀ ∈ zhTetFinset t₁ := Finset.inter_subset_left (show p₀ ∈ F by rw [hF_eq]; simp)
      have hq0_t1 : q₀ ∈ zhTetFinset t₁ := Finset.inter_subset_left (show q₀ ∈ F by rw [hF_eq]; simp)
      have hq1_t1 : q₁ ∈ zhTetFinset t₁ := Finset.inter_subset_left (show q₁ ∈ F by rw [hF_eq]; simp)
      obtain ⟨r_a, _, hEra⟩ := hFindMem E (p₀, q₀) ((hMemE (p₀, q₀)).mpr ⟨hup0, huq0, t₁, ht₁, hp0_t1, hq0_t1⟩)
      obtain ⟨r_b, _, hErb⟩ := hFindMem E (p₀, q₁) ((hMemE (p₀, q₁)).mpr ⟨hup0, huq1, t₁, ht₁, hp0_t1, hq1_t1⟩)
      let IsCanon12 (τ : Finset (Fin N_n)) : Prop :=
        τ = {C r_a 0, C r_b 0, O p₀} ∨
        τ = {C r_a 4, O q₀, O q₁} ∨
        τ = {C r_a 4, C r_b 4, O q₁} ∨
        ∃ m : Fin 4,
          τ = {C r_a ⟨m.val, by omega⟩, C r_b ⟨m.val, by omega⟩, C r_b ⟨m.val + 1, by omega⟩} ∨
          τ = {C r_a ⟨m.val, by omega⟩, C r_a ⟨m.val + 1, by omega⟩, C r_b ⟨m.val + 1, by omega⟩}
      have hOneTwoRegime : ∀ t ∈ M.tets, F ⊆ zhTetFinset t →
          (∀ tp ∈ emit t, ∀ S : Finset (Fin N_n),
            S ⊆ zhTetFinset tp →
            (∀ v : Fin M.n, O v ∈ S → v ∈ F) →
            (∀ (r : Fin R) (m : Fin 5), C r m ∈ S → (E[r.val]'r.isLt).1 ∈ F ∧ (E[r.val]'r.isLt).2 ∈ F) →
            ∃ τ, IsCanon12 τ ∧ S ⊆ τ) ∧
          (∀ τ, IsCanon12 τ → ∃ tp ∈ emit t, τ ⊆ zhTetFinset tp) := by
        intro t ht hF_sub
        have hp0_t : p₀ ∈ zhTetFinset t := hF_sub (by rw [hF_eq]; simp)
        have hq0_t : q₀ ∈ zhTetFinset t := hF_sub (by rw [hF_eq]; simp)
        have hq1_t : q₁ ∈ zhTetFinset t := hF_sub (by rw [hF_eq]; simp)
        rcases hSplit5 t ht with ⟨hNeg4, _⟩ | ⟨hPos4, _⟩ |
            ⟨a₀, b₀, b₁, b₂, r₀, r₁, r₂, posPar, hb01, hb12, hua₀, hub₀, hub₁, hub₂, hs_eq, hEr₀, hEr₁, hEr₂, hE0⟩ |
            ⟨a₀, a₁, a₂, b₀, r₀, r₁, r₂, posPar, _, _, hua₀, hua₁, hua₂, hub₀, hs_eq, _, _, _, _⟩ |
            ⟨a₀, a₁, b₀, b₁, r₀₀, r₀₁, r₁₀, r₁₁, posPar, ha01, hb01, hua₀, hua₁, hub₀, hub₁, hs_eq, hEr₀₀, hEr₀₁, hEr₁₀, hEr₁₁, hE0⟩
        · exfalso; have := hNeg4 q₀ hq0_t; linarith
        · exfalso; have := hPos4 p₀ hp0_t; linarith
        · 
          have hp0_eq : p₀ = a₀ := by
            have hm : p₀ ∈ ({a₀, b₀, b₁, b₂} : Finset (Fin M.n)) := hs_eq ▸ hp0_t
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h | h | h
            · exact h
            · rw [h] at hup0; linarith
            · rw [h] at hup0; linarith
            · rw [h] at hup0; linarith
          have hb02 : b₀ < b₂ := lt_trans hb01 hb12
          have hq0_3 : q₀ = b₀ ∨ q₀ = b₁ ∨ q₀ = b₂ := by
            have hm : q₀ ∈ ({a₀, b₀, b₁, b₂} : Finset (Fin M.n)) := hs_eq ▸ hq0_t
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h | h | h
            · rw [h] at huq0; linarith
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
          have hq1_3 : q₁ = b₀ ∨ q₁ = b₁ ∨ q₁ = b₂ := by
            have hm : q₁ ∈ ({a₀, b₀, b₁, b₂} : Finset (Fin M.n)) := hs_eq ▸ hq1_t
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h | h | h
            · rw [h] at huq1; linarith
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
          have hWall3 : (q₀ = b₀ ∧ q₁ = b₁) ∨ (q₀ = b₀ ∧ q₁ = b₂) ∨ (q₀ = b₁ ∧ q₁ = b₂) := by
            rcases hq0_3 with h0 | h0 | h0 <;> rcases hq1_3 with h1 | h1 | h1
            · rw [h0, h1] at hq01; exact absurd hq01 (lt_irrefl _)
            · exact Or.inl ⟨h0, h1⟩
            · exact Or.inr (Or.inl ⟨h0, h1⟩)
            · rw [h0, h1] at hq01; exact absurd hq01 (lt_asymm hb01)
            · rw [h0, h1] at hq01; exact absurd hq01 (lt_irrefl _)
            · exact Or.inr (Or.inr ⟨h0, h1⟩)
            · rw [h0, h1] at hq01; exact absurd hq01 (lt_asymm hb02)
            · rw [h0, h1] at hq01; exact absurd hq01 (lt_asymm hb12)
            · rw [h0, h1] at hq01; exact absurd hq01 (lt_irrefl _)
          rcases hWall3 with ⟨hq0_eq, hq1_eq⟩ | ⟨hq0_eq, hq1_eq⟩ | ⟨hq0_eq, hq1_eq⟩
          · 
            have hr0_eq : r₀ = r_a := hE_inj (by rw [hEr₀, hEra, hp0_eq, hq0_eq])
            have hr1_eq : r₁ = r_b := hE_inj (by rw [hEr₁, hErb, hp0_eq, hq1_eq])
            have hb2_not : b₂ ∉ F := by
              rw [hF_eq, hp0_eq, hq0_eq, hq1_eq]
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => by rw [h] at hub₂; linarith, ne_of_gt hb02, ne_of_gt hb12⟩
            refine ⟨?_, ?_⟩
            · intro tp htp S hS hSO hSC
              have hnO2 : O b₂ ∉ S := fun h => hb2_not (hSO b₂ h)
              have hnC2 : ∀ m : Fin 5, C r₂ m ∉ S := fun m h =>
                hb2_not (by have hc := (hSC r₂ m h).2; rwa [hEr₂] at hc)
              rw [hE0] at htp
              rcases List.mem_append.mp htp with htp12 | htp3
              · rcases List.mem_append.mp htp12 with htp1 | htp2
                · rw [List.mem_singleton.mp htp1] at hS
                  refine ⟨_, Or.inl rfl, ?_⟩
                  rw [← hr0_eq, ← hr1_eq, hp0_eq]
                  exact (hBotSingle01 _ _ _ _ posPar).1 S hS (hnC2 0)
                · rcases List.mem_flatMap.mp htp2 with ⟨m, _, htp_m⟩
                  rcases (hPrismWall01 _ _ _ _ _ _ posPar).1 tp htp_m S hS (hnC2 _) (hnC2 _) with hL | hR
                  · exact ⟨_, Or.inr (Or.inr (Or.inr ⟨m, Or.inl rfl⟩)), by rw [← hr0_eq, ← hr1_eq]; exact hL⟩
                  · exact ⟨_, Or.inr (Or.inr (Or.inr ⟨m, Or.inr rfl⟩)), by rw [← hr0_eq, ← hr1_eq]; exact hR⟩
              · rcases (hPrismWall01 _ _ _ _ _ _ posPar).1 tp htp3 S hS (hnC2 4) hnO2 with hL | hR
                · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), by rw [← hr0_eq, ← hr1_eq, hq1_eq]; exact hL⟩
                · exact ⟨_, Or.inr (Or.inl rfl), by rw [← hr0_eq, hq0_eq, hq1_eq]; exact hR⟩
            · intro τ hτ
              rcases hτ with hτ | hτ | hτ | ⟨m, hτ | hτ⟩
              · refine ⟨kstOrientFix (O a₀, C r₀ 0, C r₁ 0, C r₂ 0) posPar,
                  by rw [hE0]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _)), ?_⟩
                rw [hτ, ← hr0_eq, ← hr1_eq, hp0_eq]
                exact (hBotSingle01 _ _ _ _ posPar).2
              · obtain ⟨tp, htp, hsub⟩ := (hPrismWall01 (C r₀ 4) (C r₁ 4) (C r₂ 4) (O b₀) (O b₁) (O b₂) posPar).2.2
                exact ⟨tp, by rw [hE0]; exact List.mem_append_right _ htp,
                  by rw [hτ, ← hr0_eq, hq0_eq, hq1_eq]; exact hsub⟩
              · obtain ⟨tp, htp, hsub⟩ := (hPrismWall01 (C r₀ 4) (C r₁ 4) (C r₂ 4) (O b₀) (O b₁) (O b₂) posPar).2.1
                exact ⟨tp, by rw [hE0]; exact List.mem_append_right _ htp,
                  by rw [hτ, ← hr0_eq, ← hr1_eq, hq1_eq]; exact hsub⟩
              · obtain ⟨tp, htp, hsub⟩ := (hPrismWall01 (C r₀ ⟨m.val, by omega⟩) (C r₁ ⟨m.val, by omega⟩)
                  (C r₂ ⟨m.val, by omega⟩) (C r₀ ⟨m.val + 1, by omega⟩) (C r₁ ⟨m.val + 1, by omega⟩)
                  (C r₂ ⟨m.val + 1, by omega⟩) posPar).2.1
                exact ⟨tp, by rw [hE0]; exact List.mem_append_left _ (List.mem_append_right _
                  (List.mem_flatMap.mpr ⟨m, List.mem_finRange m, htp⟩)),
                  by rw [hτ, ← hr0_eq, ← hr1_eq]; exact hsub⟩
              · obtain ⟨tp, htp, hsub⟩ := (hPrismWall01 (C r₀ ⟨m.val, by omega⟩) (C r₁ ⟨m.val, by omega⟩)
                  (C r₂ ⟨m.val, by omega⟩) (C r₀ ⟨m.val + 1, by omega⟩) (C r₁ ⟨m.val + 1, by omega⟩)
                  (C r₂ ⟨m.val + 1, by omega⟩) posPar).2.2
                exact ⟨tp, by rw [hE0]; exact List.mem_append_left _ (List.mem_append_right _
                  (List.mem_flatMap.mpr ⟨m, List.mem_finRange m, htp⟩)),
                  by rw [hτ, ← hr0_eq, ← hr1_eq]; exact hsub⟩
          · 
            have hr0_eq : r₀ = r_a := hE_inj (by rw [hEr₀, hEra, hp0_eq, hq0_eq])
            have hr2_eq : r₂ = r_b := hE_inj (by rw [hEr₂, hErb, hp0_eq, hq1_eq])
            have hb1_not : b₁ ∉ F := by
              rw [hF_eq, hp0_eq, hq0_eq, hq1_eq]
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => by rw [h] at hub₁; linarith, ne_of_gt hb01, ne_of_lt hb12⟩
            refine ⟨?_, ?_⟩
            · intro tp htp S hS hSO hSC
              have hnO1 : O b₁ ∉ S := fun h => hb1_not (hSO b₁ h)
              have hnC1 : ∀ m : Fin 5, C r₁ m ∉ S := fun m h =>
                hb1_not (by have hc := (hSC r₁ m h).2; rwa [hEr₁] at hc)
              rw [hE0] at htp
              rcases List.mem_append.mp htp with htp12 | htp3
              · rcases List.mem_append.mp htp12 with htp1 | htp2
                · rw [List.mem_singleton.mp htp1] at hS
                  refine ⟨_, Or.inl rfl, ?_⟩
                  rw [← hr0_eq, ← hr2_eq, hp0_eq]
                  exact (hBotSingle02 _ _ _ _ posPar).1 S hS (hnC1 0)
                · rcases List.mem_flatMap.mp htp2 with ⟨m, _, htp_m⟩
                  rcases (hPrismWall02 _ _ _ _ _ _ posPar).1 tp htp_m S hS (hnC1 _) (hnC1 _) with hL | hR
                  · exact ⟨_, Or.inr (Or.inr (Or.inr ⟨m, Or.inl rfl⟩)), by rw [← hr0_eq, ← hr2_eq]; exact hL⟩
                  · exact ⟨_, Or.inr (Or.inr (Or.inr ⟨m, Or.inr rfl⟩)), by rw [← hr0_eq, ← hr2_eq]; exact hR⟩
              · rcases (hPrismWall02 _ _ _ _ _ _ posPar).1 tp htp3 S hS (hnC1 4) hnO1 with hL | hR
                · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), by rw [← hr0_eq, ← hr2_eq, hq1_eq]; exact hL⟩
                · exact ⟨_, Or.inr (Or.inl rfl), by rw [← hr0_eq, hq0_eq, hq1_eq]; exact hR⟩
            · intro τ hτ
              rcases hτ with hτ | hτ | hτ | ⟨m, hτ | hτ⟩
              · refine ⟨kstOrientFix (O a₀, C r₀ 0, C r₁ 0, C r₂ 0) posPar,
                  by rw [hE0]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _)), ?_⟩
                rw [hτ, ← hr0_eq, ← hr2_eq, hp0_eq]
                exact (hBotSingle02 _ _ _ _ posPar).2
              · obtain ⟨tp, htp, hsub⟩ := (hPrismWall02 (C r₀ 4) (C r₁ 4) (C r₂ 4) (O b₀) (O b₁) (O b₂) posPar).2.2
                exact ⟨tp, by rw [hE0]; exact List.mem_append_right _ htp,
                  by rw [hτ, ← hr0_eq, hq0_eq, hq1_eq]; exact hsub⟩
              · obtain ⟨tp, htp, hsub⟩ := (hPrismWall02 (C r₀ 4) (C r₁ 4) (C r₂ 4) (O b₀) (O b₁) (O b₂) posPar).2.1
                exact ⟨tp, by rw [hE0]; exact List.mem_append_right _ htp,
                  by rw [hτ, ← hr0_eq, ← hr2_eq, hq1_eq]; exact hsub⟩
              · obtain ⟨tp, htp, hsub⟩ := (hPrismWall02 (C r₀ ⟨m.val, by omega⟩) (C r₁ ⟨m.val, by omega⟩)
                  (C r₂ ⟨m.val, by omega⟩) (C r₀ ⟨m.val + 1, by omega⟩) (C r₁ ⟨m.val + 1, by omega⟩)
                  (C r₂ ⟨m.val + 1, by omega⟩) posPar).2.1
                exact ⟨tp, by rw [hE0]; exact List.mem_append_left _ (List.mem_append_right _
                  (List.mem_flatMap.mpr ⟨m, List.mem_finRange m, htp⟩)),
                  by rw [hτ, ← hr0_eq, ← hr2_eq]; exact hsub⟩
              · obtain ⟨tp, htp, hsub⟩ := (hPrismWall02 (C r₀ ⟨m.val, by omega⟩) (C r₁ ⟨m.val, by omega⟩)
                  (C r₂ ⟨m.val, by omega⟩) (C r₀ ⟨m.val + 1, by omega⟩) (C r₁ ⟨m.val + 1, by omega⟩)
                  (C r₂ ⟨m.val + 1, by omega⟩) posPar).2.2
                exact ⟨tp, by rw [hE0]; exact List.mem_append_left _ (List.mem_append_right _
                  (List.mem_flatMap.mpr ⟨m, List.mem_finRange m, htp⟩)),
                  by rw [hτ, ← hr0_eq, ← hr2_eq]; exact hsub⟩
          · 
            have hr1_eq : r₁ = r_a := hE_inj (by rw [hEr₁, hEra, hp0_eq, hq0_eq])
            have hr2_eq : r₂ = r_b := hE_inj (by rw [hEr₂, hErb, hp0_eq, hq1_eq])
            have hb0_not : b₀ ∉ F := by
              rw [hF_eq, hp0_eq, hq0_eq, hq1_eq]
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => by rw [h] at hub₀; linarith, ne_of_lt hb01, ne_of_lt hb02⟩
            refine ⟨?_, ?_⟩
            · intro tp htp S hS hSO hSC
              have hnO0 : O b₀ ∉ S := fun h => hb0_not (hSO b₀ h)
              have hnC0 : ∀ m : Fin 5, C r₀ m ∉ S := fun m h =>
                hb0_not (by have hc := (hSC r₀ m h).2; rwa [hEr₀] at hc)
              rw [hE0] at htp
              rcases List.mem_append.mp htp with htp12 | htp3
              · rcases List.mem_append.mp htp12 with htp1 | htp2
                · rw [List.mem_singleton.mp htp1] at hS
                  refine ⟨_, Or.inl rfl, ?_⟩
                  rw [← hr1_eq, ← hr2_eq, hp0_eq]
                  exact (hBotSingle12 _ _ _ _ posPar).1 S hS (hnC0 0)
                · rcases List.mem_flatMap.mp htp2 with ⟨m, _, htp_m⟩
                  rcases (hPrismWall12 _ _ _ _ _ _ posPar).1 tp htp_m S hS (hnC0 _) (hnC0 _) with hL | hR
                  · exact ⟨_, Or.inr (Or.inr (Or.inr ⟨m, Or.inl rfl⟩)), by rw [← hr1_eq, ← hr2_eq]; exact hL⟩
                  · exact ⟨_, Or.inr (Or.inr (Or.inr ⟨m, Or.inr rfl⟩)), by rw [← hr1_eq, ← hr2_eq]; exact hR⟩
              · rcases (hPrismWall12 _ _ _ _ _ _ posPar).1 tp htp3 S hS (hnC0 4) hnO0 with hL | hR
                · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), by rw [← hr1_eq, ← hr2_eq, hq1_eq]; exact hL⟩
                · exact ⟨_, Or.inr (Or.inl rfl), by rw [← hr1_eq, hq0_eq, hq1_eq]; exact hR⟩
            · intro τ hτ
              rcases hτ with hτ | hτ | hτ | ⟨m, hτ | hτ⟩
              · refine ⟨kstOrientFix (O a₀, C r₀ 0, C r₁ 0, C r₂ 0) posPar,
                  by rw [hE0]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _)), ?_⟩
                rw [hτ, ← hr1_eq, ← hr2_eq, hp0_eq]
                exact (hBotSingle12 _ _ _ _ posPar).2
              · obtain ⟨tp, htp, hsub⟩ := (hPrismWall12 (C r₀ 4) (C r₁ 4) (C r₂ 4) (O b₀) (O b₁) (O b₂) posPar).2.2
                exact ⟨tp, by rw [hE0]; exact List.mem_append_right _ htp,
                  by rw [hτ, ← hr1_eq, hq0_eq, hq1_eq]; exact hsub⟩
              · obtain ⟨tp, htp, hsub⟩ := (hPrismWall12 (C r₀ 4) (C r₁ 4) (C r₂ 4) (O b₀) (O b₁) (O b₂) posPar).2.1
                exact ⟨tp, by rw [hE0]; exact List.mem_append_right _ htp,
                  by rw [hτ, ← hr1_eq, ← hr2_eq, hq1_eq]; exact hsub⟩
              · obtain ⟨tp, htp, hsub⟩ := (hPrismWall12 (C r₀ ⟨m.val, by omega⟩) (C r₁ ⟨m.val, by omega⟩)
                  (C r₂ ⟨m.val, by omega⟩) (C r₀ ⟨m.val + 1, by omega⟩) (C r₁ ⟨m.val + 1, by omega⟩)
                  (C r₂ ⟨m.val + 1, by omega⟩) posPar).2.1
                exact ⟨tp, by rw [hE0]; exact List.mem_append_left _ (List.mem_append_right _
                  (List.mem_flatMap.mpr ⟨m, List.mem_finRange m, htp⟩)),
                  by rw [hτ, ← hr1_eq, ← hr2_eq]; exact hsub⟩
              · obtain ⟨tp, htp, hsub⟩ := (hPrismWall12 (C r₀ ⟨m.val, by omega⟩) (C r₁ ⟨m.val, by omega⟩)
                  (C r₂ ⟨m.val, by omega⟩) (C r₀ ⟨m.val + 1, by omega⟩) (C r₁ ⟨m.val + 1, by omega⟩)
                  (C r₂ ⟨m.val + 1, by omega⟩) posPar).2.2
                exact ⟨tp, by rw [hE0]; exact List.mem_append_left _ (List.mem_append_right _
                  (List.mem_flatMap.mpr ⟨m, List.mem_finRange m, htp⟩)),
                  by rw [hτ, ← hr1_eq, ← hr2_eq]; exact hsub⟩
        · exfalso
          have hm0 : q₀ ∈ ({a₀, a₁, a₂, b₀} : Finset (Fin M.n)) := hs_eq ▸ hq0_t
          have hm1 : q₁ ∈ ({a₀, a₁, a₂, b₀} : Finset (Fin M.n)) := hs_eq ▸ hq1_t
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
          have he0 : q₀ = b₀ := by
            rcases hm0 with h | h | h | h
            · rw [h] at huq0; linarith
            · rw [h] at huq0; linarith
            · rw [h] at huq0; linarith
            · exact h
          have he1 : q₁ = b₀ := by
            rcases hm1 with h | h | h | h
            · rw [h] at huq1; linarith
            · rw [h] at huq1; linarith
            · rw [h] at huq1; linarith
            · exact h
          rw [he0, he1] at hq01; exact lt_irrefl b₀ hq01
        · 
          have hq0_2 : q₀ = b₀ ∨ q₀ = b₁ := by
            have hm : q₀ ∈ ({a₀, a₁, b₀, b₁} : Finset (Fin M.n)) := hs_eq ▸ hq0_t
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h | h | h
            · rw [h] at huq0; linarith
            · rw [h] at huq0; linarith
            · exact Or.inl h
            · exact Or.inr h
          have hq1_2 : q₁ = b₀ ∨ q₁ = b₁ := by
            have hm : q₁ ∈ ({a₀, a₁, b₀, b₁} : Finset (Fin M.n)) := hs_eq ▸ hq1_t
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h | h | h
            · rw [h] at huq1; linarith
            · rw [h] at huq1; linarith
            · exact Or.inl h
            · exact Or.inr h
          have hq_eq : q₀ = b₀ ∧ q₁ = b₁ := by
            rcases hq0_2 with h0 | h0 <;> rcases hq1_2 with h1 | h1
            · rw [h0, h1] at hq01; exact absurd hq01 (lt_irrefl _)
            · exact ⟨h0, h1⟩
            · rw [h0, h1] at hq01; exact absurd hq01 (lt_asymm hb01)
            · rw [h0, h1] at hq01; exact absurd hq01 (lt_irrefl _)
          rcases hq_eq with ⟨hq0_eq, hq1_eq⟩
          have hp0_2 : p₀ = a₀ ∨ p₀ = a₁ := by
            have hm : p₀ ∈ ({a₀, a₁, b₀, b₁} : Finset (Fin M.n)) := hs_eq ▸ hp0_t
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · rw [h] at hup0; linarith
            · rw [h] at hup0; linarith
          rcases hp0_2 with hp0_eq | hp0_eq
          · 
            have hr00_eq : r₀₀ = r_a := hE_inj (by rw [hEr₀₀, hEra, hp0_eq, hq0_eq])
            have hr01_eq : r₀₁ = r_b := hE_inj (by rw [hEr₀₁, hErb, hp0_eq, hq1_eq])
            have ha1_not : a₁ ∉ F := by
              rw [hF_eq, hp0_eq, hq0_eq, hq1_eq]
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨ne_of_gt ha01, fun h => by rw [h] at hua₁; linarith,
                     fun h => by rw [h] at hua₁; linarith⟩
            refine ⟨?_, ?_⟩
            · intro tp htp S hS hSO hSC
              have hnOa1 : O a₁ ∉ S := fun h => ha1_not (hSO a₁ h)
              have hnC10 : ∀ m : Fin 5, C r₁₀ m ∉ S := fun m h =>
                ha1_not (by have hc := (hSC r₁₀ m h).1; rwa [hEr₁₀] at hc)
              have hnC11 : ∀ m : Fin 5, C r₁₁ m ∉ S := fun m h =>
                ha1_not (by have hc := (hSC r₁₁ m h).1; rwa [hEr₁₁] at hc)
              rw [hE0] at htp
              rcases List.mem_append.mp htp with htp12 | htp3
              · rcases List.mem_append.mp htp12 with htp1 | htp2
                · have hBase := (hPrismBaseCap _ _ _ _ _ _ posPar).1 tp htp1 S hS (hnC10 0) (hnC11 0) hnOa1
                  exact ⟨_, Or.inl rfl, by rw [← hr00_eq, ← hr01_eq, hp0_eq]; exact hBase⟩
                · rcases List.mem_flatMap.mp htp2 with ⟨m, _, htp_m⟩
                  rcases List.mem_append.mp htp_m with hm1 | hm2
                  · rcases (hPrismWall01 _ _ _ _ _ _ posPar).1 tp hm1 S hS (hnC11 _) (hnC11 _) with hL | hR
                    · exact ⟨_, Or.inr (Or.inr (Or.inr ⟨m, Or.inl rfl⟩)), by rw [← hr00_eq, ← hr01_eq]; exact hL⟩
                    · exact ⟨_, Or.inr (Or.inr (Or.inr ⟨m, Or.inr rfl⟩)), by rw [← hr00_eq, ← hr01_eq]; exact hR⟩
                  · have hCol := (hPrismCol0 _ _ _ _ _ _ (!posPar)).1 tp hm2 S hS
                      (hnC10 _) (hnC11 _) (hnC10 _) (hnC11 _)
                    rw [hr00_eq] at hCol
                    exact ⟨_, Or.inr (Or.inr (Or.inr ⟨m, Or.inr rfl⟩)), Finset.Subset.trans hCol (hSub23_01 _ _ _)⟩
              · rcases (hPrismWall02 _ _ _ _ _ _ posPar).1 tp htp3 S hS (hnC10 4) (hnC11 4) with hL | hR
                · exact ⟨_, Or.inr (Or.inl rfl), by rw [← hr00_eq, hq0_eq, hq1_eq]; exact hL⟩
                · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), by rw [← hr00_eq, ← hr01_eq, hq1_eq]; exact hR⟩
            · intro τ hτ
              rcases hτ with hτ | hτ | hτ | ⟨m, hτ | hτ⟩
              · obtain ⟨tp, htp, hsub⟩ := (hPrismBaseCap (C r₀₀ 0) (C r₀₁ 0) (O a₀) (C r₁₀ 0) (C r₁₁ 0) (O a₁) posPar).2
                exact ⟨tp, by rw [hE0]; exact List.mem_append_left _ (List.mem_append_left _ htp),
                  by rw [hτ, ← hr00_eq, ← hr01_eq, hp0_eq]; exact hsub⟩
              · obtain ⟨tp, htp, hsub⟩ := (hPrismWall02 (C r₀₀ 4) (C r₁₀ 4) (O b₀) (C r₀₁ 4) (C r₁₁ 4) (O b₁) posPar).2.1
                exact ⟨tp, by rw [hE0]; exact List.mem_append_right _ htp,
                  by rw [hτ, ← hr00_eq, hq0_eq, hq1_eq]; exact hsub⟩
              · obtain ⟨tp, htp, hsub⟩ := (hPrismWall02 (C r₀₀ 4) (C r₁₀ 4) (O b₀) (C r₀₁ 4) (C r₁₁ 4) (O b₁) posPar).2.2
                exact ⟨tp, by rw [hE0]; exact List.mem_append_right _ htp,
                  by rw [hτ, ← hr00_eq, ← hr01_eq, hq1_eq]; exact hsub⟩
              · obtain ⟨tp, htp, hsub⟩ := (hPrismWall01 (C r₀₀ ⟨m.val, by omega⟩) (C r₀₁ ⟨m.val, by omega⟩)
                  (C r₁₁ ⟨m.val, by omega⟩) (C r₀₀ ⟨m.val + 1, by omega⟩) (C r₀₁ ⟨m.val + 1, by omega⟩)
                  (C r₁₁ ⟨m.val + 1, by omega⟩) posPar).2.1
                exact ⟨tp, by rw [hE0]; exact List.mem_append_left _ (List.mem_append_right _
                  (List.mem_flatMap.mpr ⟨m, List.mem_finRange m, List.mem_append_left _ htp⟩)),
                  by rw [hτ, ← hr00_eq, ← hr01_eq]; exact hsub⟩
              · obtain ⟨tp, htp, hsub⟩ := (hPrismWall01 (C r₀₀ ⟨m.val, by omega⟩) (C r₀₁ ⟨m.val, by omega⟩)
                  (C r₁₁ ⟨m.val, by omega⟩) (C r₀₀ ⟨m.val + 1, by omega⟩) (C r₀₁ ⟨m.val + 1, by omega⟩)
                  (C r₁₁ ⟨m.val + 1, by omega⟩) posPar).2.2
                exact ⟨tp, by rw [hE0]; exact List.mem_append_left _ (List.mem_append_right _
                  (List.mem_flatMap.mpr ⟨m, List.mem_finRange m, List.mem_append_left _ htp⟩)),
                  by rw [hτ, ← hr00_eq, ← hr01_eq]; exact hsub⟩
          · 
            have hr10_eq : r₁₀ = r_a := hE_inj (by rw [hEr₁₀, hEra, hp0_eq, hq0_eq])
            have hr11_eq : r₁₁ = r_b := hE_inj (by rw [hEr₁₁, hErb, hp0_eq, hq1_eq])
            have ha0_not : a₀ ∉ F := by
              rw [hF_eq, hp0_eq, hq0_eq, hq1_eq]
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨ne_of_lt ha01, fun h => by rw [h] at hua₀; linarith,
                     fun h => by rw [h] at hua₀; linarith⟩
            refine ⟨?_, ?_⟩
            · intro tp htp S hS hSO hSC
              have hnOa0 : O a₀ ∉ S := fun h => ha0_not (hSO a₀ h)
              have hnC00 : ∀ m : Fin 5, C r₀₀ m ∉ S := fun m h =>
                ha0_not (by have hc := (hSC r₀₀ m h).1; rwa [hEr₀₀] at hc)
              have hnC01 : ∀ m : Fin 5, C r₀₁ m ∉ S := fun m h =>
                ha0_not (by have hc := (hSC r₀₁ m h).1; rwa [hEr₀₁] at hc)
              rw [hE0] at htp
              rcases List.mem_append.mp htp with htp12 | htp3
              · rcases List.mem_append.mp htp12 with htp1 | htp2
                · have hTop := (hPrismTopCap _ _ _ _ _ _ posPar).1 tp htp1 S hS (hnC00 0) (hnC01 0) hnOa0
                  exact ⟨_, Or.inl rfl, by rw [← hr10_eq, ← hr11_eq, hp0_eq]; exact hTop⟩
                · rcases List.mem_flatMap.mp htp2 with ⟨m, _, htp_m⟩
                  rcases List.mem_append.mp htp_m with hm1 | hm2
                  · have hCol := (hPrismCol2 _ _ _ _ _ _ posPar).1 tp hm1 S hS
                      (hnC00 _) (hnC01 _) (hnC00 _) (hnC01 _)
                    rw [hr11_eq] at hCol
                    exact ⟨_, Or.inr (Or.inr (Or.inr ⟨m, Or.inl rfl⟩)), Finset.Subset.trans hCol (hSub23_12 _ _ _)⟩
                  · rcases (hPrismWall12 _ _ _ _ _ _ (!posPar)).1 tp hm2 S hS (hnC00 _) (hnC00 _) with hL | hR
                    · exact ⟨_, Or.inr (Or.inr (Or.inr ⟨m, Or.inl rfl⟩)), by rw [← hr10_eq, ← hr11_eq]; exact hL⟩
                    · exact ⟨_, Or.inr (Or.inr (Or.inr ⟨m, Or.inr rfl⟩)), by rw [← hr10_eq, ← hr11_eq]; exact hR⟩
              · rcases (hPrismWall12 _ _ _ _ _ _ posPar).1 tp htp3 S hS (hnC00 4) (hnC01 4) with hL | hR
                · exact ⟨_, Or.inr (Or.inl rfl), by rw [← hr10_eq, hq0_eq, hq1_eq]; exact hL⟩
                · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), by rw [← hr10_eq, ← hr11_eq, hq1_eq]; exact hR⟩
            · intro τ hτ
              rcases hτ with hτ | hτ | hτ | ⟨m, hτ | hτ⟩
              · obtain ⟨tp, htp, hsub⟩ := (hPrismTopCap (C r₀₀ 0) (C r₀₁ 0) (O a₀) (C r₁₀ 0) (C r₁₁ 0) (O a₁) posPar).2
                exact ⟨tp, by rw [hE0]; exact List.mem_append_left _ (List.mem_append_left _ htp),
                  by rw [hτ, ← hr10_eq, ← hr11_eq, hp0_eq]; exact hsub⟩
              · obtain ⟨tp, htp, hsub⟩ := (hPrismWall12 (C r₀₀ 4) (C r₁₀ 4) (O b₀) (C r₀₁ 4) (C r₁₁ 4) (O b₁) posPar).2.1
                exact ⟨tp, by rw [hE0]; exact List.mem_append_right _ htp,
                  by rw [hτ, ← hr10_eq, hq0_eq, hq1_eq]; exact hsub⟩
              · obtain ⟨tp, htp, hsub⟩ := (hPrismWall12 (C r₀₀ 4) (C r₁₀ 4) (O b₀) (C r₀₁ 4) (C r₁₁ 4) (O b₁) posPar).2.2
                exact ⟨tp, by rw [hE0]; exact List.mem_append_right _ htp,
                  by rw [hτ, ← hr10_eq, ← hr11_eq, hq1_eq]; exact hsub⟩
              · obtain ⟨tp, htp, hsub⟩ := (hPrismWall12 (C r₀₀ ⟨m.val, by omega⟩) (C r₁₀ ⟨m.val, by omega⟩)
                  (C r₁₁ ⟨m.val, by omega⟩) (C r₀₀ ⟨m.val + 1, by omega⟩) (C r₁₀ ⟨m.val + 1, by omega⟩)
                  (C r₁₁ ⟨m.val + 1, by omega⟩) (!posPar)).2.1
                exact ⟨tp, by rw [hE0]; exact List.mem_append_left _ (List.mem_append_right _
                  (List.mem_flatMap.mpr ⟨m, List.mem_finRange m, List.mem_append_right _ htp⟩)),
                  by rw [hτ, ← hr10_eq, ← hr11_eq]; exact hsub⟩
              · obtain ⟨tp, htp, hsub⟩ := (hPrismWall12 (C r₀₀ ⟨m.val, by omega⟩) (C r₁₀ ⟨m.val, by omega⟩)
                  (C r₁₁ ⟨m.val, by omega⟩) (C r₀₀ ⟨m.val + 1, by omega⟩) (C r₁₀ ⟨m.val + 1, by omega⟩)
                  (C r₁₁ ⟨m.val + 1, by omega⟩) (!posPar)).2.2
                exact ⟨tp, by rw [hE0]; exact List.mem_append_left _ (List.mem_append_right _
                  (List.mem_flatMap.mpr ⟨m, List.mem_finRange m, List.mem_append_right _ htp⟩)),
                  by rw [hτ, ← hr10_eq, ← hr11_eq]; exact hsub⟩
      obtain ⟨τ, hτ, hσ'_τ⟩ :=
        (hOneTwoRegime t₂ ht₂ Finset.inter_subset_right).1 t'₂ ht'₂ σ' hσ'_sub hSuppO hSuppC
      obtain ⟨t''₁, ht''₁, hτ_sub⟩ := (hOneTwoRegime t₁ ht₁ Finset.inter_subset_left).2 τ hτ
      exact ⟨t''₁, ht''₁, Finset.Subset.trans hσ'_τ hτ_sub⟩
  obtain ⟨t''₁, ht''₁, hSub⟩ := hComb
  exact ⟨t''₁, ht''₁, hCarrierOfSub t''₁ hSub⟩


theorem pecs_band_emit_unbalanced_common_tet : ∀ (M : ZHCombMan3) (u : Fin M.n → ℝ) (c_star ε_star : ℝ),
      0 < ε_star →
      (∀ t ∈ M.tets, (zhTetFinset t).card = 4) →
      (∀ v : Fin M.n, u v ∉ Set.Icc (c_star - 2 * ε_star) (c_star + 2 * ε_star)) →
      let N_sl := pecsBandMan M u c_star ε_star
      let π_sl := pecsBandProj M u c_star ε_star
      ∀ t ∈ M.tets,
        ((∃ a₀ a₁ a₂ : Fin M.n,
            a₀ ∈ zhTetFinset t ∧ a₁ ∈ zhTetFinset t ∧ a₂ ∈ zhTetFinset t ∧
            a₀ < a₁ ∧ a₁ < a₂ ∧
            u a₀ < c_star - 2 * ε_star ∧
            u a₁ < c_star - 2 * ε_star ∧
            u a₂ < c_star - 2 * ε_star) ∨
         (∃ b₀ b₁ b₂ : Fin M.n,
            b₀ ∈ zhTetFinset t ∧ b₁ ∈ zhTetFinset t ∧ b₂ ∈ zhTetFinset t ∧
            b₀ < b₁ ∧ b₁ < b₂ ∧
            c_star + 2 * ε_star < u b₀ ∧
            c_star + 2 * ε_star < u b₁ ∧
            c_star + 2 * ε_star < u b₂)) →
        ∀ t'₁ ∈ pecsBandEmitTets M u c_star ε_star t,
        ∀ t'₂ ∈ pecsBandEmitTets M u c_star ε_star t,
        ∀ z₁ ∈ zhSimplexCarrier N_sl.n (zhTetFinset t'₁),
        ∀ z₂ ∈ zhSimplexCarrier N_sl.n (zhTetFinset t'₂),
          π_sl z₁ = π_sl z₂ →
          ∃ t_star ∈ pecsBandEmitTets M u c_star ε_star t,
            z₁ ∈ zhSimplexCarrier N_sl.n (zhTetFinset t_star) ∧
            z₂ ∈ zhSimplexCarrier N_sl.n (zhTetFinset t_star) :=
by
  have hSimpMono : ∀ {N : ℕ} {s₁ s₂ : Finset (Fin N)} {z : Fin N → ℝ},
      s₁ ⊆ s₂ → z ∈ zhSimplexCarrier N s₁ → z ∈ zhSimplexCarrier N s₂ := by
    intro N s₁ s₂ z hsub hz
    exact ⟨hz.1, hz.2.1, fun i hi => hz.2.2 i (fun h1 => hi (hsub h1))⟩

  have hOrientSet : ∀ {N : ℕ} (q : Fin N × Fin N × Fin N × Fin N) (b : Bool),
      zhTetFinset (kstOrientFix q b) = zhTetFinset q := by
    intro N q b
    cases b <;> {
      ext x
      simp only [kstOrientFix, zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
      tauto
    }

  have hFlat4 : ∀ {α : Type} (f : Fin 4 → List α),
      (List.finRange 4).flatMap f = f 0 ++ f 1 ++ f 2 ++ f 3 := by
    intro α f
    simp [List.finRange_succ, List.finRange_zero, List.append_assoc]

  have hBlocks6Mem : ∀ {α : Type} (b0 b1 b2 b3 b4 b5 : List α) (q : α),
      q ∈ b0 ++ (b1 ++ b2 ++ b3 ++ b4) ++ b5 ↔
        ∃ k : Fin 6, q ∈ (if k.val = 0 then b0 else if k.val = 1 then b1
          else if k.val = 2 then b2 else if k.val = 3 then b3
          else if k.val = 4 then b4 else b5) := by
    intro α b0 b1 b2 b3 b4 b5 q
    simp only [List.mem_append]
    constructor
    · rintro ((hq | (((hq | hq) | hq) | hq)) | hq)
      · exact ⟨0, hq⟩
      · exact ⟨1, hq⟩
      · exact ⟨2, hq⟩
      · exact ⟨3, hq⟩
      · exact ⟨4, hq⟩
      · exact ⟨5, hq⟩
    · rintro ⟨k, hk⟩
      fin_cases k <;> dsimp at hk <;> tauto

  have hEvalSingle : ∀ {n : ℕ} (φ : Fin n → ℝ) (x : Fin n),
      pecsLinEval φ (Pi.single x (1 : ℝ)) = φ x := by
    intro n φ x
    dsimp only [pecsLinEval]
    rw [Finset.sum_eq_single x]
    · simp
    · intro i _ hix; simp [Pi.single_eq_of_ne hix]
    · intro hx; exact absurd (Finset.mem_univ x) hx

  have hEvalComb : ∀ {n : ℕ} (φ : Fin n → ℝ) (x y : Fin n) (w₁ w₂ : ℝ),
      pecsLinEval φ (w₁ • Pi.single x (1 : ℝ) + w₂ • Pi.single y (1 : ℝ)) =
        w₁ * φ x + w₂ * φ y := by
    intro n φ x y w₁ w₂
    have hLin : ∀ (u₁ u₂ : Fin n → ℝ),
        pecsLinEval φ (w₁ • u₁ + w₂ • u₂) = w₁ * pecsLinEval φ u₁ + w₂ * pecsLinEval φ u₂ := by
      intro u₁ u₂
      dsimp only [pecsLinEval]
      calc ∑ i : Fin n, φ i * (w₁ • u₁ + w₂ • u₂) i
          = ∑ i : Fin n, (w₁ * (φ i * u₁ i) + w₂ * (φ i * u₂ i)) :=
            Finset.sum_congr rfl (fun i _ => by
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
        _ = w₁ * (∑ i : Fin n, φ i * u₁ i) + w₂ * (∑ i : Fin n, φ i * u₂ i) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hLin, hEvalSingle, hEvalSingle]

  have hSepZero : ∀ {N n : ℕ} (π : (Fin N → ℝ) →ₗ[ℝ] (Fin n → ℝ))
      (ℓ : Fin n → ℝ) (γ : ℝ) (s₁ s₂ s₀ : Finset (Fin N)) (z₁ z₂ : Fin N → ℝ),
      z₁ ∈ zhSimplexCarrier N s₁ →
      z₂ ∈ zhSimplexCarrier N s₂ →
      π z₁ = π z₂ →
      (∀ v ∈ s₁, pecsLinEval ℓ (π (Pi.single v (1 : ℝ))) ≤ γ ∧
        (pecsLinEval ℓ (π (Pi.single v (1 : ℝ))) = γ → v ∈ s₀)) →
      (∀ v ∈ s₂, γ ≤ pecsLinEval ℓ (π (Pi.single v (1 : ℝ))) ∧
        (pecsLinEval ℓ (π (Pi.single v (1 : ℝ))) = γ → v ∈ s₀)) →
      z₁ ∈ zhSimplexCarrier N s₀ ∧ z₂ ∈ zhSimplexCarrier N s₀ := by
    intro N n π ℓ γ s₁ s₂ s₀ z₁ z₂ hz₁ hz₂ hEq h₁ h₂
    have hDiffExpand : ∀ (s : Finset (Fin N)) (z : Fin N → ℝ),
        z ∈ zhSimplexCarrier N s →
        pecsLinEval ℓ (π z) - γ =
          ∑ v ∈ s, z v * (pecsLinEval ℓ (π (Pi.single v (1 : ℝ))) - γ) := by
      intro s z hz
      have hz_sum : z = ∑ v ∈ s, z v • Pi.single v (1 : ℝ) := by
        ext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hj : j ∈ s
        · rw [Finset.sum_eq_single j]
          · simp
          · intro v _ hvj; simp [Pi.single_eq_of_ne hvj.symm]
          · intro hns; exact absurd hj hns
        · rw [hz.2.2 j hj]
          symm
          refine Finset.sum_eq_zero (fun v hv => ?_)
          have hjv : j ≠ v := fun heq => hj (heq ▸ hv)
          simp [Pi.single_eq_of_ne hjv]
      have hπz : π z = ∑ v ∈ s, z v • π (Pi.single v (1 : ℝ)) := by
        conv_lhs => rw [hz_sum]
        rw [map_sum]
        exact Finset.sum_congr rfl (fun v _ => map_smul π (z v) _)
      have hEvalπz : pecsLinEval ℓ (π z) =
          ∑ v ∈ s, z v * pecsLinEval ℓ (π (Pi.single v (1 : ℝ))) := by
        dsimp only [pecsLinEval]
        rw [hπz]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        calc ∑ i : Fin n, ℓ i * ∑ v ∈ s, z v * (π (Pi.single v 1)) i
            = ∑ i : Fin n, ∑ v ∈ s, ℓ i * (z v * (π (Pi.single v 1)) i) :=
              Finset.sum_congr rfl (fun i _ => Finset.mul_sum _ _ _)
          _ = ∑ v ∈ s, ∑ i : Fin n, ℓ i * (z v * (π (Pi.single v 1)) i) := Finset.sum_comm
          _ = ∑ v ∈ s, z v * ∑ i : Fin n, ℓ i * (π (Pi.single v 1)) i :=
              Finset.sum_congr rfl (fun v _ => by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl (fun i _ => by ring))
      have hSum1 : ∑ v ∈ s, z v = 1 := by
        rw [← hz.2.1]
        exact Finset.sum_subset (Finset.subset_univ s) (fun v _ hv => hz.2.2 v hv)
      rw [hEvalπz]
      calc (∑ v ∈ s, z v * pecsLinEval ℓ (π (Pi.single v 1))) - γ
          = (∑ v ∈ s, z v * pecsLinEval ℓ (π (Pi.single v 1))) - (∑ v ∈ s, z v) * γ := by
              rw [hSum1, one_mul]
        _ = ∑ v ∈ s, z v * (pecsLinEval ℓ (π (Pi.single v 1)) - γ) := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl (fun v _ => by ring)
    have hS1_nn : ∀ v ∈ s₁, 0 ≤ z₁ v * (γ - pecsLinEval ℓ (π (Pi.single v (1 : ℝ)))) :=
      fun v hv => mul_nonneg (hz₁.1 v) (by linarith [(h₁ v hv).1])
    have hS2_nn : ∀ v ∈ s₂, 0 ≤ z₂ v * (pecsLinEval ℓ (π (Pi.single v (1 : ℝ))) - γ) :=
      fun v hv => mul_nonneg (hz₂.1 v) (by linarith [(h₂ v hv).1])
    have hS1_ge : 0 ≤ ∑ v ∈ s₁, z₁ v * (γ - pecsLinEval ℓ (π (Pi.single v (1 : ℝ)))) :=
      Finset.sum_nonneg hS1_nn
    have hS2_ge : 0 ≤ ∑ v ∈ s₂, z₂ v * (pecsLinEval ℓ (π (Pi.single v (1 : ℝ))) - γ) :=
      Finset.sum_nonneg hS2_nn
    have hNegS1 : ∑ v ∈ s₁, z₁ v * (γ - pecsLinEval ℓ (π (Pi.single v (1 : ℝ)))) =
        -(pecsLinEval ℓ (π z₁) - γ) := by
      rw [hDiffExpand s₁ z₁ hz₁, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun v _ => by ring)
    have hPosS2 : ∑ v ∈ s₂, z₂ v * (pecsLinEval ℓ (π (Pi.single v (1 : ℝ))) - γ) =
        pecsLinEval ℓ (π z₂) - γ := (hDiffExpand s₂ z₂ hz₂).symm
    have hSumZero1 : ∑ v ∈ s₁, z₁ v * (γ - pecsLinEval ℓ (π (Pi.single v (1 : ℝ)))) = 0 := by
      rw [hEq] at hNegS1
      linarith
    have hSumZero2 : ∑ v ∈ s₂, z₂ v * (pecsLinEval ℓ (π (Pi.single v (1 : ℝ))) - γ) = 0 := by
      rw [hEq] at hNegS1
      linarith
    have hZero1 := (Finset.sum_eq_zero_iff_of_nonneg hS1_nn).mp hSumZero1
    have hZero2 := (Finset.sum_eq_zero_iff_of_nonneg hS2_nn).mp hSumZero2
    refine ⟨⟨hz₁.1, hz₁.2.1, ?_⟩, ⟨hz₂.1, hz₂.2.1, ?_⟩⟩
    · intro i hi0
      by_cases hi1 : i ∈ s₁
      · rcases mul_eq_zero.mp (hZero1 i hi1) with hz0 | hg0
        · exact hz0
        · exfalso
          exact hi0 ((h₁ i hi1).2 (by linarith))
      · exact hz₁.2.2 i hi1
    · intro i hi0
      by_cases hi2 : i ∈ s₂
      · rcases mul_eq_zero.mp (hZero2 i hi2) with hz0 | hg0
        · exact hz0
        · exfalso
          exact hi0 ((h₂ i hi2).2 (by linarith))
      · exact hz₂.2.2 i hi2

  have hPrism3Common : ∀ {N n : ℕ} (π : (Fin N → ℝ) →ₗ[ℝ] (Fin n → ℝ))
      (p q₀ q₁ q₂ : Fin n) (B₀ B₁ B₂ T₀ T₁ T₂ : Fin N) (posPar : Bool)
      (lamB₀ lamB₁ lamB₂ lamT₀ lamT₁ lamT₂ : ℝ),
      p ≠ q₀ → p ≠ q₁ → p ≠ q₂ → q₀ ≠ q₁ → q₀ ≠ q₂ → q₁ ≠ q₂ →
      0 < lamB₀ → 0 < lamB₁ → 0 < lamB₂ → 0 < lamT₀ → 0 < lamT₁ → 0 < lamT₂ →
      ((lamB₀ < lamT₀ ∧ lamB₁ < lamT₁ ∧ lamB₂ < lamT₂) ∨
       (lamT₀ < lamB₀ ∧ lamT₁ < lamB₁ ∧ lamT₂ < lamB₂)) →
      π (Pi.single B₀ (1 : ℝ)) = (1 - lamB₀) • Pi.single p (1 : ℝ) + lamB₀ • Pi.single q₀ (1 : ℝ) →
      π (Pi.single B₁ (1 : ℝ)) = (1 - lamB₁) • Pi.single p (1 : ℝ) + lamB₁ • Pi.single q₁ (1 : ℝ) →
      π (Pi.single B₂ (1 : ℝ)) = (1 - lamB₂) • Pi.single p (1 : ℝ) + lamB₂ • Pi.single q₂ (1 : ℝ) →
      π (Pi.single T₀ (1 : ℝ)) = (1 - lamT₀) • Pi.single p (1 : ℝ) + lamT₀ • Pi.single q₀ (1 : ℝ) →
      π (Pi.single T₁ (1 : ℝ)) = (1 - lamT₁) • Pi.single p (1 : ℝ) + lamT₁ • Pi.single q₁ (1 : ℝ) →
      π (Pi.single T₂ (1 : ℝ)) = (1 - lamT₂) • Pi.single p (1 : ℝ) + lamT₂ • Pi.single q₂ (1 : ℝ) →
      ∀ t'₁ ∈ kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar,
      ∀ t'₂ ∈ kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar,
      ∀ z₁ ∈ zhSimplexCarrier N (zhTetFinset t'₁),
      ∀ z₂ ∈ zhSimplexCarrier N (zhTetFinset t'₂),
        π z₁ = π z₂ →
        ∃ t_star ∈ kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar,
          z₁ ∈ zhSimplexCarrier N (zhTetFinset t_star) ∧
          z₂ ∈ zhSimplexCarrier N (zhTetFinset t_star) := by
    intro N n π p q₀ q₁ q₂ B₀ B₁ B₂ T₀ T₁ T₂ posPar
      lamB₀ lamB₁ lamB₂ lamT₀ lamT₁ lamT₂
      hp0 hp1 hp2 hq01 hq02 hq12
      hlamB₀ hlamB₁ hlamB₂ hlamT₀ hlamT₁ hlamT₂ hOrd
      hB₀ hB₁ hB₂ hT₀ hT₁ hT₂
      t'₁ ht'₁ t'₂ ht'₂ z₁ hz₁ z₂ hz₂ hEq
    have hExSigma : ∃ σ : ℝ,
        0 < σ * (lamT₀ - lamB₀) ∧ 0 < σ * (lamT₁ - lamB₁) ∧ 0 < σ * (lamT₂ - lamB₂) := by
      rcases hOrd with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · exact ⟨1, by linarith, by linarith, by linarith⟩
      · exact ⟨-1, by linarith, by linarith, by linarith⟩
    obtain ⟨σ, hδ₀, hδ₁, hδ₂⟩ := hExSigma
    let mkFunc : ℝ → ℝ → ℝ → ℝ → (Fin n → ℝ) := fun cp c0 c1 c2 i =>
      if i = p then cp else if i = q₀ then c0 else if i = q₁ then c1 else if i = q₂ then c2 else 0
    have hMk_p : ∀ cp c0 c1 c2 : ℝ, mkFunc cp c0 c1 c2 p = cp := fun _ _ _ _ => by simp [mkFunc]
    have hMk_0 : ∀ cp c0 c1 c2 : ℝ, mkFunc cp c0 c1 c2 q₀ = c0 :=
      fun _ _ _ _ => by simp [mkFunc, hp0.symm]
    have hMk_1 : ∀ cp c0 c1 c2 : ℝ, mkFunc cp c0 c1 c2 q₁ = c1 :=
      fun _ _ _ _ => by simp [mkFunc, hp1.symm, hq01.symm]
    have hMk_2 : ∀ cp c0 c1 c2 : ℝ, mkFunc cp c0 c1 c2 q₂ = c2 :=
      fun _ _ _ _ => by simp [mkFunc, hp2.symm, hq02.symm, hq12.symm]
    let ψ₁ : Fin n → ℝ := mkFunc
      (-σ * lamB₀ * lamB₁ * lamT₂)
      (σ * (1 - lamB₀) * lamB₁ * lamT₂)
      (σ * lamB₀ * (1 - lamB₁) * lamT₂)
      (σ * lamB₀ * lamB₁ * (1 - lamT₂))
    have hg1_B0 : pecsLinEval ψ₁ (π (Pi.single B₀ (1 : ℝ))) = 0 := by
      rw [hB₀, hEvalComb]; dsimp only [ψ₁]; rw [hMk_p, hMk_0]; ring
    have hg1_B1 : pecsLinEval ψ₁ (π (Pi.single B₁ (1 : ℝ))) = 0 := by
      rw [hB₁, hEvalComb]; dsimp only [ψ₁]; rw [hMk_p, hMk_1]; ring
    have hg1_B2 : pecsLinEval ψ₁ (π (Pi.single B₂ (1 : ℝ))) < 0 := by
      have hval : pecsLinEval ψ₁ (π (Pi.single B₂ (1 : ℝ))) =
          -(lamB₀ * lamB₁ * (σ * (lamT₂ - lamB₂))) := by
        rw [hB₂, hEvalComb]; dsimp only [ψ₁]; rw [hMk_p, hMk_2]; ring
      rw [hval]
      linarith [mul_pos (mul_pos hlamB₀ hlamB₁) hδ₂]
    have hg1_T0 : 0 < pecsLinEval ψ₁ (π (Pi.single T₀ (1 : ℝ))) := by
      have hval : pecsLinEval ψ₁ (π (Pi.single T₀ (1 : ℝ))) =
          lamB₁ * lamT₂ * (σ * (lamT₀ - lamB₀)) := by
        rw [hT₀, hEvalComb]; dsimp only [ψ₁]; rw [hMk_p, hMk_0]; ring
      rw [hval]
      exact mul_pos (mul_pos hlamB₁ hlamT₂) hδ₀
    have hg1_T1 : 0 < pecsLinEval ψ₁ (π (Pi.single T₁ (1 : ℝ))) := by
      have hval : pecsLinEval ψ₁ (π (Pi.single T₁ (1 : ℝ))) =
          lamB₀ * lamT₂ * (σ * (lamT₁ - lamB₁)) := by
        rw [hT₁, hEvalComb]; dsimp only [ψ₁]; rw [hMk_p, hMk_1]; ring
      rw [hval]
      exact mul_pos (mul_pos hlamB₀ hlamT₂) hδ₁
    have hg1_T2 : pecsLinEval ψ₁ (π (Pi.single T₂ (1 : ℝ))) = 0 := by
      rw [hT₂, hEvalComb]; dsimp only [ψ₁]; rw [hMk_p, hMk_2]; ring
    let ψ₂ : Fin n → ℝ := mkFunc
      (-σ * lamB₀ * lamT₁ * lamT₂)
      (σ * (1 - lamB₀) * lamT₁ * lamT₂)
      (σ * lamB₀ * (1 - lamT₁) * lamT₂)
      (σ * lamB₀ * lamT₁ * (1 - lamT₂))
    have hg2_B0 : pecsLinEval ψ₂ (π (Pi.single B₀ (1 : ℝ))) = 0 := by
      rw [hB₀, hEvalComb]; dsimp only [ψ₂]; rw [hMk_p, hMk_0]; ring
    have hg2_B1 : pecsLinEval ψ₂ (π (Pi.single B₁ (1 : ℝ))) < 0 := by
      have hval : pecsLinEval ψ₂ (π (Pi.single B₁ (1 : ℝ))) =
          -(lamB₀ * lamT₂ * (σ * (lamT₁ - lamB₁))) := by
        rw [hB₁, hEvalComb]; dsimp only [ψ₂]; rw [hMk_p, hMk_1]; ring
      rw [hval]
      linarith [mul_pos (mul_pos hlamB₀ hlamT₂) hδ₁]
    have hg2_T0 : 0 < pecsLinEval ψ₂ (π (Pi.single T₀ (1 : ℝ))) := by
      have hval : pecsLinEval ψ₂ (π (Pi.single T₀ (1 : ℝ))) =
          lamT₁ * lamT₂ * (σ * (lamT₀ - lamB₀)) := by
        rw [hT₀, hEvalComb]; dsimp only [ψ₂]; rw [hMk_p, hMk_0]; ring
      rw [hval]
      exact mul_pos (mul_pos hlamT₁ hlamT₂) hδ₀
    have hg2_T1 : pecsLinEval ψ₂ (π (Pi.single T₁ (1 : ℝ))) = 0 := by
      rw [hT₁, hEvalComb]; dsimp only [ψ₂]; rw [hMk_p, hMk_1]; ring
    have hg2_T2 : pecsLinEval ψ₂ (π (Pi.single T₂ (1 : ℝ))) = 0 := by
      rw [hT₂, hEvalComb]; dsimp only [ψ₂]; rw [hMk_p, hMk_2]; ring
    let τ₁ := kstOrientFix (B₀, B₁, B₂, T₂) posPar
    let τ₂ := kstOrientFix (B₀, B₁, T₂, T₁) posPar
    let τ₃ := kstOrientFix (B₀, T₀, T₁, T₂) posPar
    have hτ₁_mem : τ₁ ∈ kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar := by simp [kstPrism3, τ₁]
    have hτ₂_mem : τ₂ ∈ kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar := by simp [kstPrism3, τ₂]
    have hτ₃_mem : τ₃ ∈ kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar := by simp [kstPrism3, τ₃]
    have hs₁ : zhTetFinset τ₁ = {B₀, B₁, B₂, T₂} := by rw [hOrientSet]; rfl
    have hs₂ : zhTetFinset τ₂ = {B₀, B₁, T₂, T₁} := by rw [hOrientSet]; rfl
    have hs₃ : zhTetFinset τ₃ = {B₀, T₀, T₁, T₂} := by rw [hOrientSet]; rfl
    have hΨ1_τ₁ : ∀ v ∈ zhTetFinset τ₁,
        pecsLinEval ψ₁ (π (Pi.single v (1 : ℝ))) ≤ 0 ∧
        (pecsLinEval ψ₁ (π (Pi.single v (1 : ℝ))) = 0 → v ∈ zhTetFinset τ₂) := by
      intro v hv
      rw [hs₁] at hv
      rw [hs₂]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl
      · exact ⟨by linarith [hg1_B0], fun _ => Or.inl rfl⟩
      · exact ⟨by linarith [hg1_B1], fun _ => Or.inr (Or.inl rfl)⟩
      · exact ⟨le_of_lt hg1_B2, fun h0 => absurd h0 (ne_of_lt hg1_B2)⟩
      · exact ⟨by linarith [hg1_T2], fun _ => Or.inr (Or.inr (Or.inl rfl))⟩
    have hΨ1_τ₂ : ∀ v ∈ zhTetFinset τ₂,
        0 ≤ pecsLinEval ψ₁ (π (Pi.single v (1 : ℝ))) ∧
        (pecsLinEval ψ₁ (π (Pi.single v (1 : ℝ))) = 0 → v ∈ zhTetFinset τ₂) := by
      intro v hv
      refine ⟨?_, fun _ => hv⟩
      rw [hs₂] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · linarith [hg1_B0]
      · linarith [hg1_B1]
      · linarith [hg1_T2]
      · exact le_of_lt hg1_T1
    have hΨ1_τ₃ : ∀ v ∈ zhTetFinset τ₃,
        0 ≤ pecsLinEval ψ₁ (π (Pi.single v (1 : ℝ))) ∧
        (pecsLinEval ψ₁ (π (Pi.single v (1 : ℝ))) = 0 → v ∈ zhTetFinset τ₂) := by
      intro v hv
      rw [hs₃] at hv
      rw [hs₂]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl
      · exact ⟨by linarith [hg1_B0], fun _ => Or.inl rfl⟩
      · exact ⟨le_of_lt hg1_T0, fun h0 => absurd h0 (ne_of_gt hg1_T0)⟩
      · exact ⟨le_of_lt hg1_T1, fun _ => Or.inr (Or.inr (Or.inr rfl))⟩
      · exact ⟨by linarith [hg1_T2], fun _ => Or.inr (Or.inr (Or.inl rfl))⟩
    have hΨ2_τ₂ : ∀ v ∈ zhTetFinset τ₂,
        pecsLinEval ψ₂ (π (Pi.single v (1 : ℝ))) ≤ 0 ∧
        (pecsLinEval ψ₂ (π (Pi.single v (1 : ℝ))) = 0 → v ∈ zhTetFinset τ₃) := by
      intro v hv
      rw [hs₂] at hv
      rw [hs₃]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl
      · exact ⟨by linarith [hg2_B0], fun _ => Or.inl rfl⟩
      · exact ⟨le_of_lt hg2_B1, fun h0 => absurd h0 (ne_of_lt hg2_B1)⟩
      · exact ⟨by linarith [hg2_T2], fun _ => Or.inr (Or.inr (Or.inr rfl))⟩
      · exact ⟨by linarith [hg2_T1], fun _ => Or.inr (Or.inr (Or.inl rfl))⟩
    have hΨ2_τ₃ : ∀ v ∈ zhTetFinset τ₃,
        0 ≤ pecsLinEval ψ₂ (π (Pi.single v (1 : ℝ))) ∧
        (pecsLinEval ψ₂ (π (Pi.single v (1 : ℝ))) = 0 → v ∈ zhTetFinset τ₃) := by
      intro v hv
      refine ⟨?_, fun _ => hv⟩
      rw [hs₃] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · linarith [hg2_B0]
      · exact le_of_lt hg2_T0
      · linarith [hg2_T1]
      · linarith [hg2_T2]
    change t'₁ ∈ [τ₁, τ₂, τ₃] at ht'₁
    change t'₂ ∈ [τ₁, τ₂, τ₃] at ht'₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'₁ ht'₂
    rcases ht'₁ with rfl | rfl | rfl <;> rcases ht'₂ with rfl | rfl | rfl
    · exact ⟨τ₁, hτ₁_mem, hz₁, hz₂⟩
    · exact ⟨τ₂, hτ₂_mem, hSepZero π ψ₁ 0 _ _ _ z₁ z₂ hz₁ hz₂ hEq hΨ1_τ₁ hΨ1_τ₂⟩
    · exact ⟨τ₂, hτ₂_mem, hSepZero π ψ₁ 0 _ _ _ z₁ z₂ hz₁ hz₂ hEq hΨ1_τ₁ hΨ1_τ₃⟩
    · exact ⟨τ₂, hτ₂_mem, (hSepZero π ψ₁ 0 _ _ _ z₂ z₁ hz₂ hz₁ hEq.symm hΨ1_τ₁ hΨ1_τ₂).symm⟩
    · exact ⟨τ₂, hτ₂_mem, hz₁, hz₂⟩
    · exact ⟨τ₃, hτ₃_mem, hSepZero π ψ₂ 0 _ _ _ z₁ z₂ hz₁ hz₂ hEq hΨ2_τ₂ hΨ2_τ₃⟩
    · exact ⟨τ₂, hτ₂_mem, (hSepZero π ψ₁ 0 _ _ _ z₂ z₁ hz₂ hz₁ hEq.symm hΨ1_τ₁ hΨ1_τ₃).symm⟩
    · exact ⟨τ₃, hτ₃_mem, (hSepZero π ψ₂ 0 _ _ _ z₂ z₁ hz₂ hz₁ hEq.symm hΨ2_τ₂ hΨ2_τ₃).symm⟩
    · exact ⟨τ₃, hτ₃_mem, hz₁, hz₂⟩

  have hCrossBlocks : ∀ {N n : ℕ} (π : (Fin N → ℝ) →ₗ[ℝ] (Fin n → ℝ))
      (u : Fin n → ℝ) (c : Fin 5 → ℝ)
      (blocks : Fin 6 → List (Fin N × Fin N × Fin N × Fin N))
      (S : Fin 5 → Finset (Fin N)),
      StrictMono c →
      (∀ (k : Fin 6) (hk : k.val < 5) (t' : Fin N × Fin N × Fin N × Fin N),
        t' ∈ blocks k → ∀ v' ∈ zhTetFinset t',
          pecsLinEval u (π (Pi.single v' (1 : ℝ))) ≤ c ⟨k.val, hk⟩ ∧
          (pecsLinEval u (π (Pi.single v' (1 : ℝ))) = c ⟨k.val, hk⟩ → v' ∈ S ⟨k.val, hk⟩)) →
      (∀ (k : Fin 6) (hk : 0 < k.val) (t' : Fin N × Fin N × Fin N × Fin N),
        t' ∈ blocks k → ∀ v' ∈ zhTetFinset t',
          c ⟨k.val - 1, by omega⟩ ≤ pecsLinEval u (π (Pi.single v' (1 : ℝ))) ∧
          (pecsLinEval u (π (Pi.single v' (1 : ℝ))) = c ⟨k.val - 1, by omega⟩ →
            v' ∈ S ⟨k.val - 1, by omega⟩)) →
      (∀ m : Fin 5, ∃ k₀ : Fin 6, ∃ t_star ∈ blocks k₀, S m ⊆ zhTetFinset t_star) →
      ∀ (k₁ k₂ : Fin 6), k₁ ≠ k₂ →
      ∀ t'₁ ∈ blocks k₁, ∀ t'₂ ∈ blocks k₂,
      ∀ z₁ ∈ zhSimplexCarrier N (zhTetFinset t'₁),
      ∀ z₂ ∈ zhSimplexCarrier N (zhTetFinset t'₂),
        π z₁ = π z₂ →
        ∃ k₀ : Fin 6, ∃ t_star ∈ blocks k₀,
          z₁ ∈ zhSimplexCarrier N (zhTetFinset t_star) ∧
          z₂ ∈ zhSimplexCarrier N (zhTetFinset t_star) := by
    intro N n π u c blocks S hc hHi hLo hSlice
    have hOrdCross : ∀ (k₁ k₂ : Fin 6), k₁ < k₂ →
        ∀ t'₁ ∈ blocks k₁, ∀ t'₂ ∈ blocks k₂,
        ∀ z₁ ∈ zhSimplexCarrier N (zhTetFinset t'₁),
        ∀ z₂ ∈ zhSimplexCarrier N (zhTetFinset t'₂),
          π z₁ = π z₂ →
          ∃ k₀ : Fin 6, ∃ t_star ∈ blocks k₀,
            z₁ ∈ zhSimplexCarrier N (zhTetFinset t_star) ∧
            z₂ ∈ zhSimplexCarrier N (zhTetFinset t_star) := by
      intro k₁ k₂ hk12 t'₁ ht'₁ t'₂ ht'₂ z₁ hz₁ z₂ hz₂ hEq
      have hk12_val : k₁.val < k₂.val := Fin.lt_def.mp hk12
      have hk2_lt6 : k₂.val < 6 := k₂.isLt
      have hk1 : k₁.val < 5 := by omega
      have hk2 : 0 < k₂.val := by omega
      let m₁ : Fin 5 := ⟨k₁.val, hk1⟩
      let m₂ : Fin 5 := ⟨k₂.val - 1, by omega⟩
      have hm12 : m₁ ≤ m₂ := Fin.le_def.mpr (by dsimp [m₁, m₂]; omega)
      have h1 : ∀ v' ∈ zhTetFinset t'₁,
          pecsLinEval u (π (Pi.single v' (1 : ℝ))) ≤ c m₁ ∧
          (pecsLinEval u (π (Pi.single v' (1 : ℝ))) = c m₁ → v' ∈ S m₁) :=
        hHi k₁ hk1 t'₁ ht'₁
      have h2 : ∀ v' ∈ zhTetFinset t'₂,
          c m₁ ≤ pecsLinEval u (π (Pi.single v' (1 : ℝ))) ∧
          (pecsLinEval u (π (Pi.single v' (1 : ℝ))) = c m₁ → v' ∈ S m₁) := by
        intro v' hv'
        have hlo2 := hLo k₂ hk2 t'₂ ht'₂ v' hv'
        have hcm12 : c m₁ ≤ c m₂ := hc.monotone hm12
        refine ⟨le_trans hcm12 hlo2.1, fun heq => ?_⟩
        rcases lt_or_eq_of_le hm12 with hlt | heq_m
        · exfalso
          have hstrict : c m₁ < c m₂ := hc hlt
          linarith [hlo2.1]
        · rw [heq_m] at heq ⊢
          exact hlo2.2 heq
      obtain ⟨hz₁_S, hz₂_S⟩ := hSepZero π u (c m₁) _ _ (S m₁) z₁ z₂ hz₁ hz₂ hEq h1 h2
      obtain ⟨k₀, t_star, ht_star, hSub⟩ := hSlice m₁
      exact ⟨k₀, t_star, ht_star, hSimpMono hSub hz₁_S, hSimpMono hSub hz₂_S⟩
    intro k₁ k₂ hne t'₁ ht'₁ t'₂ ht'₂ z₁ hz₁ z₂ hz₂ hEq
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hOrdCross k₁ k₂ hlt t'₁ ht'₁ t'₂ ht'₂ z₁ hz₁ z₂ hz₂ hEq
    · obtain ⟨k₀, t_star, ht_star, hz₂_star, hz₁_star⟩ :=
        hOrdCross k₂ k₁ hgt t'₂ ht'₂ t'₁ ht'₁ z₂ hz₂ z₁ hz₁ hEq.symm
      exact ⟨k₀, t_star, ht_star, hz₁_star, hz₂_star⟩

  have hFilterPart4 : ∀ {n : ℕ} (s : Finset (Fin n)) (P Q : Fin n → Prop),
      s.card = 4 →
      (∀ v ∈ s, P v ∨ Q v) →
      (∀ v ∈ s, ¬ (P v ∧ Q v)) →
      ((∃ a₀ a₁ a₂ : Fin n,
          a₀ ∈ s ∧ a₁ ∈ s ∧ a₂ ∈ s ∧ a₀ < a₁ ∧ a₁ < a₂ ∧ P a₀ ∧ P a₁ ∧ P a₂) ∨
       (∃ b₀ b₁ b₂ : Fin n,
          b₀ ∈ s ∧ b₁ ∈ s ∧ b₂ ∈ s ∧ b₀ < b₁ ∧ b₁ < b₂ ∧ Q b₀ ∧ Q b₁ ∧ Q b₂)) →
      let A := (List.finRange n).filter (fun v => @decide (v ∈ s ∧ P v) (Classical.propDecidable _))
      let Bp := (List.finRange n).filter (fun v => @decide (v ∈ s ∧ Q v) (Classical.propDecidable _))
      (∃ v₀ v₁ v₂ v₃ : Fin n, A = [v₀, v₁, v₂, v₃] ∧ Bp = []) ∨
      (∃ v₀ v₁ v₂ v₃ : Fin n, A = [] ∧ Bp = [v₀, v₁, v₂, v₃]) ∨
      (∃ a₀ b₀ b₁ b₂ : Fin n, A = [a₀] ∧ Bp = [b₀, b₁, b₂] ∧
        b₀ < b₁ ∧ b₁ < b₂ ∧ P a₀ ∧ Q b₀ ∧ Q b₁ ∧ Q b₂) ∨
      (∃ a₀ a₁ a₂ b₀ : Fin n, A = [a₀, a₁, a₂] ∧ Bp = [b₀] ∧
        a₀ < a₁ ∧ a₁ < a₂ ∧ P a₀ ∧ P a₁ ∧ P a₂ ∧ Q b₀) := by
    intro n s P Q hs hPQ hDisjPQ hUnbal A Bp
    have hMemA : ∀ v : Fin n, v ∈ A ↔ v ∈ s ∧ P v := by
      intro v
      simp only [A, List.mem_filter, List.mem_finRange, true_and]
      exact iff_of_eq (@decide_eq_true_eq (v ∈ s ∧ P v) (Classical.propDecidable _))
    have hMemBp : ∀ v : Fin n, v ∈ Bp ↔ v ∈ s ∧ Q v := by
      intro v
      simp only [Bp, List.mem_filter, List.mem_finRange, true_and]
      exact iff_of_eq (@decide_eq_true_eq (v ∈ s ∧ Q v) (Classical.propDecidable _))
    have hNodupA : A.Nodup := (List.nodup_finRange n).filter _
    have hNodupBp : Bp.Nodup := (List.nodup_finRange n).filter _
    have hSortA : List.Pairwise (· < ·) A := (List.pairwise_lt_finRange n).filter _
    have hSortBp : List.Pairwise (· < ·) Bp := (List.pairwise_lt_finRange n).filter _
    have hDisjFin : Disjoint A.toFinset Bp.toFinset := by
      rw [Finset.disjoint_left]
      intro v hvA hvBp
      rw [List.mem_toFinset, hMemA] at hvA
      rw [List.mem_toFinset, hMemBp] at hvBp
      exact hDisjPQ v hvA.1 ⟨hvA.2, hvBp.2⟩
    have hUnionEq : A.toFinset ∪ Bp.toFinset = s := by
      ext v
      simp only [Finset.mem_union, List.mem_toFinset, hMemA, hMemBp]
      exact ⟨fun h => h.elim And.left And.left,
        fun hvs => (hPQ v hvs).elim (fun hp => Or.inl ⟨hvs, hp⟩) (fun hq => Or.inr ⟨hvs, hq⟩)⟩
    have hLenSum : A.length + Bp.length = 4 := by
      rw [← List.toFinset_card_of_nodup hNodupA, ← List.toFinset_card_of_nodup hNodupBp,
          ← Finset.card_union_of_disjoint hDisjFin, hUnionEq, hs]
    have hCard3 : ∀ (x₀ x₁ x₂ : Fin n), x₀ < x₁ → x₁ < x₂ →
        ({x₀, x₁, x₂} : Finset (Fin n)).card = 3 := by
      intro x₀ x₁ x₂ h01 h12
      have h02 : x₀ < x₂ := lt_trans h01 h12
      have hm0 : x₀ ∉ ({x₁, x₂} : Finset (Fin n)) := by
        simp [ne_of_lt h01, ne_of_lt h02]
      have hm1 : x₁ ∉ ({x₂} : Finset (Fin n)) := by
        simp [ne_of_lt h12]
      rw [Finset.card_insert_of_notMem hm0, Finset.card_insert_of_notMem hm1, Finset.card_singleton]
    have hGe3 : 3 ≤ A.length ∨ 3 ≤ Bp.length := by
      rcases hUnbal with ⟨a₀, a₁, a₂, ha0s, ha1s, ha2s, h01, h12, hp0, hp1, hp2⟩ |
                         ⟨b₀, b₁, b₂, hb0s, hb1s, hb2s, h01, h12, hq0, hq1, hq2⟩
      · left
        rw [← List.toFinset_card_of_nodup hNodupA, ← hCard3 a₀ a₁ a₂ h01 h12]
        refine Finset.card_le_card (fun x hx => ?_)
        rw [List.mem_toFinset, hMemA]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨ha0s, hp0⟩
        · exact ⟨ha1s, hp1⟩
        · exact ⟨ha2s, hp2⟩
      · right
        rw [← List.toFinset_card_of_nodup hNodupBp, ← hCard3 b₀ b₁ b₂ h01 h12]
        refine Finset.card_le_card (fun x hx => ?_)
        rw [List.mem_toFinset, hMemBp]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨hb0s, hq0⟩
        · exact ⟨hb1s, hq1⟩
        · exact ⟨hb2s, hq2⟩
    have hCases : (A.length = 4 ∧ Bp.length = 0) ∨
        (A.length = 0 ∧ Bp.length = 4) ∨
        (A.length = 1 ∧ Bp.length = 3) ∨
        (A.length = 3 ∧ Bp.length = 1) := by omega
    rcases hCases with ⟨hLA, hLB⟩ | ⟨hLA, hLB⟩ | ⟨hLA, hLB⟩ | ⟨hLA, hLB⟩
    · rcases hA_eq : A with _ | ⟨v₀, _ | ⟨v₁, _ | ⟨v₂, _ | ⟨v₃, _ | _⟩⟩⟩⟩ <;>
        (rw [hA_eq] at hLA; try simp at hLA)
      rcases hBp_eq : Bp with _ | _ <;> (rw [hBp_eq] at hLB; try simp at hLB)
      exact Or.inl ⟨v₀, v₁, v₂, v₃, rfl, rfl⟩
    · rcases hA_eq : A with _ | _ <;> (rw [hA_eq] at hLA; try simp at hLA)
      rcases hBp_eq : Bp with _ | ⟨v₀, _ | ⟨v₁, _ | ⟨v₂, _ | ⟨v₃, _ | _⟩⟩⟩⟩ <;>
        (rw [hBp_eq] at hLB; try simp at hLB)
      exact Or.inr (Or.inl ⟨v₀, v₁, v₂, v₃, rfl, rfl⟩)
    · rcases hA_eq : A with _ | ⟨a₀, _ | _⟩ <;> (rw [hA_eq] at hLA; try simp at hLA)
      rcases hBp_eq : Bp with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | _⟩⟩⟩ <;>
        (rw [hBp_eq] at hLB; try simp at hLB)
      have ha₀ : a₀ ∈ A := by simp [hA_eq]
      have hb₀ : b₀ ∈ Bp := by simp [hBp_eq]
      have hb₁ : b₁ ∈ Bp := by simp [hBp_eq]
      have hb₂ : b₂ ∈ Bp := by simp [hBp_eq]
      rw [hBp_eq] at hSortBp
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hSortBp
      exact Or.inr (Or.inr (Or.inl ⟨a₀, b₀, b₁, b₂, rfl, rfl,
        hSortBp.1.1, hSortBp.2.1, (hMemA a₀).mp ha₀ |>.2,
        (hMemBp b₀).mp hb₀ |>.2, (hMemBp b₁).mp hb₁ |>.2, (hMemBp b₂).mp hb₂ |>.2⟩))
    · rcases hA_eq : A with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | _⟩⟩⟩ <;>
        (rw [hA_eq] at hLA; try simp at hLA)
      rcases hBp_eq : Bp with _ | ⟨b₀, _ | _⟩ <;> (rw [hBp_eq] at hLB; try simp at hLB)
      have ha₀ : a₀ ∈ A := by simp [hA_eq]
      have ha₁ : a₁ ∈ A := by simp [hA_eq]
      have ha₂ : a₂ ∈ A := by simp [hA_eq]
      have hb₀ : b₀ ∈ Bp := by simp [hBp_eq]
      rw [hA_eq] at hSortA
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hSortA
      exact Or.inr (Or.inr (Or.inr ⟨a₀, a₁, a₂, b₀, rfl, rfl,
        hSortA.1.1, hSortA.2.1, (hMemA a₀).mp ha₀ |>.2,
        (hMemA a₁).mp ha₁ |>.2, (hMemA a₂).mp ha₂ |>.2, (hMemBp b₀).mp hb₀ |>.2⟩))

  intro M u c_star ε_star hε hCard4 hAvoid N_sl π_sl t ht hUnbal t'₁ ht'₁ t'₂ ht'₂ z₁_raw hz₁_raw z₂_raw hz₂_raw hEq_raw
  let N₀ := pecsBandNumVerts M u c_star ε_star
  let E := pecsBandCrossEdges M u c_star ε_star
  let C := pecsBandCutFin M u c_star ε_star
  let O := pecsBandOrigFin M u c_star ε_star
  let z₁ : Fin N₀ → ℝ := z₁_raw
  let z₂ : Fin N₀ → ℝ := z₂_raw
  have hz₁ : z₁ ∈ zhSimplexCarrier N₀ (zhTetFinset t'₁) := hz₁_raw
  have hz₂ : z₂ ∈ zhSimplexCarrier N₀ (zhTetFinset t'₂) := hz₂_raw
  change ∃ t_star ∈ pecsBandEmitTets M u c_star ε_star t,
    z₁ ∈ zhSimplexCarrier N₀ (zhTetFinset t_star) ∧
    z₂ ∈ zhSimplexCarrier N₀ (zhTetFinset t_star)

  have hπ_vert : ∀ v' : Fin N₀,
      (id π_sl : (Fin N₀ → ℝ) →ₗ[ℝ] (Fin M.n → ℝ)) (Pi.single v' (1 : ℝ)) =
        pecsBandVertImg M u c_star ε_star v' := by
    intro v'
    change (Fintype.linearCombination ℝ (pecsBandVertImg M u c_star ε_star))
        (Pi.single v' (1 : ℝ)) = pecsBandVertImg M u c_star ε_star v'
    rw [Fintype.linearCombination_apply, Finset.sum_eq_single v']
    · simp
    · intro i _ hiv; simp [Pi.single_eq_of_ne hiv]
    · intro hv'; exact absurd (Finset.mem_univ v') hv'

  have hProj_O_raw : ∀ v : Fin M.n,
      (id π_sl : (Fin N₀ → ℝ) →ₗ[ℝ] (Fin M.n → ℝ)) (Pi.single (O v) (1 : ℝ)) =
        Pi.single v (1 : ℝ) := by
    intro v
    rw [hπ_vert (O v)]
    dsimp only [pecsBandVertImg]
    have hnot : ¬ (O v).val < 5 * (pecsBandCrossEdges M u c_star ε_star).length := by
      dsimp only [O, pecsBandOrigFin]; omega
    simp only [hnot, ↓reduceDIte]
    congr 1
    ext
    dsimp only [O, pecsBandOrigFin]
    omega

  let c : Fin 5 → ℝ := fun m => c_star + ((m.val : ℝ) - 2) * ε_star
  have hc_mono : StrictMono c := by
    intro m₁ m₂ hm
    have hm_val : (m₁.val : ℝ) < (m₂.val : ℝ) := Nat.cast_lt.mpr (Fin.lt_def.mp hm)
    dsimp only [c]
    nlinarith
  have hc0 : c 0 = c_star - 2 * ε_star := by
    dsimp [c]; norm_num; ring
  have hc4 : c 4 = c_star + 2 * ε_star := by
    dsimp [c]; norm_num
  have hc_lo : ∀ m : Fin 5, c 0 ≤ c m := fun m => hc_mono.monotone (Fin.le_def.mpr (Nat.zero_le _))
  have hc_hi : ∀ m : Fin 5, c m ≤ c 4 :=
    fun m => hc_mono.monotone (Fin.le_def.mpr (by have := m.isLt; omega))

  have hProj_C_raw : ∀ (a b : Fin M.n) (r : Fin E.length) (m : Fin 5),
      kstFindFin E (a, b) = some r →
      (id π_sl : (Fin N₀ → ℝ) →ₗ[ℝ] (Fin M.n → ℝ)) (Pi.single (C r m) (1 : ℝ)) =
        ((u b - c m) / (u b - u a)) • Pi.single a (1 : ℝ) +
        ((c m - u a) / (u b - u a)) • Pi.single b (1 : ℝ) := by
    intro a b r m hr_find
    dsimp only [kstFindFin] at hr_find
    have hbeq := List.find?_some hr_find
    have hab_eq : E[r.val]'r.isLt = (a, b) := beq_iff_eq.mp hbeq
    rw [hπ_vert (C r m)]
    dsimp only [pecsBandVertImg]
    have hr_lt : r.val < (pecsBandCrossEdges M u c_star ε_star).length := r.isLt
    have hm_lt : m.val < 5 := m.isLt
    have hlt : (C r m).val < 5 * (pecsBandCrossEdges M u c_star ε_star).length := by
      dsimp only [C, pecsBandCutFin]; omega
    simp only [hlt, ↓reduceDIte]
    have hdiv : (C r m).val / 5 = r.val := by
      dsimp only [C, pecsBandCutFin]; omega
    have hmod : (C r m).val % 5 = m.val := by
      dsimp only [C, pecsBandCutFin]; omega
    have hget : (pecsBandCrossEdges M u c_star ε_star)[(C r m).val / 5]'(by omega) = (a, b) := by
      dsimp only [E] at hab_eq
      simpa only [hdiv] using hab_eq
    rw [hget, hmod]

  generalize hπ_gen : (id π_sl : (Fin N₀ → ℝ) →ₗ[ℝ] (Fin M.n → ℝ)) = π
  have hEq : π z₁ = π z₂ := by rw [← hπ_gen]; exact hEq_raw
  have hProj_O : ∀ v : Fin M.n, π (Pi.single (O v) (1 : ℝ)) = Pi.single v (1 : ℝ) := by
    rw [← hπ_gen]; exact hProj_O_raw
  have hProj_C : ∀ (a b : Fin M.n) (r : Fin E.length) (m : Fin 5),
      kstFindFin E (a, b) = some r →
      π (Pi.single (C r m) (1 : ℝ)) =
        ((u b - c m) / (u b - u a)) • Pi.single a (1 : ℝ) +
        ((c m - u a) / (u b - u a)) • Pi.single b (1 : ℝ) := by
    rw [← hπ_gen]; exact hProj_C_raw
  clear hπ_vert hπ_gen hProj_O_raw hProj_C_raw hEq_raw hz₁_raw hz₂_raw π_sl

  have hEval_O : ∀ v : Fin M.n, pecsLinEval u (π (Pi.single (O v) (1 : ℝ))) = u v := by
    intro v
    rw [hProj_O v, hEvalSingle]

  have hEval_C : ∀ (a b : Fin M.n) (r : Fin E.length) (m : Fin 5),
      kstFindFin E (a, b) = some r → u b - u a ≠ 0 →
      pecsLinEval u (π (Pi.single (C r m) (1 : ℝ))) = c m := by
    intro a b r m hr hne
    rw [hProj_C a b r m hr, hEvalComb]
    field_simp [hne]
    ring

  have hPQ : ∀ v ∈ zhTetFinset t,
      u v < c_star - 2 * ε_star ∨ c_star + 2 * ε_star < u v := by
    intro v _
    have hv := hAvoid v
    rw [Set.mem_Icc, not_and_or] at hv
    rcases hv with hlt | hgt
    · exact Or.inl (not_le.mp hlt)
    · exact Or.inr (not_le.mp hgt)

  have hDisjPQ : ∀ v ∈ zhTetFinset t,
      ¬ (u v < c_star - 2 * ε_star ∧ c_star + 2 * ε_star < u v) := by
    intro v _ ⟨h1, h2⟩
    linarith

  have hEmitEq : pecsBandEmitTets M u c_star ε_star t =
      let rawPar := kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2
      match (List.finRange M.n).filter
              (fun v => @decide (v ∈ zhTetFinset t ∧ u v < c_star - 2 * ε_star) (Classical.propDecidable _)),
            (List.finRange M.n).filter
              (fun v => @decide (v ∈ zhTetFinset t ∧ c_star + 2 * ε_star < u v) (Classical.propDecidable _)) with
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

  rcases hFilterPart4 (zhTetFinset t)
      (fun v => u v < c_star - 2 * ε_star)
      (fun v => c_star + 2 * ε_star < u v)
      (hCard4 t ht) hPQ hDisjPQ hUnbal with
    ⟨v₀, v₁, v₂, v₃, hA_eq, hBp_eq⟩ |
    ⟨v₀, v₁, v₂, v₃, hA_eq, hBp_eq⟩ |
    ⟨a₀, b₀, b₁, b₂, hA_eq, hBp_eq, hb01, hb12, hua₀, hub₀, hub₁, hub₂⟩ |
    ⟨a₀, a₁, a₂, b₀, hA_eq, hBp_eq, ha01, ha12, hua₀, hua₁, hua₂, hub₀⟩
  · have hEmit : pecsBandEmitTets M u c_star ε_star t = [(O t.1, O t.2.1, O t.2.2.1, O t.2.2.2)] := by
      rw [hEmitEq, hA_eq, hBp_eq]
    rw [hEmit] at ht'₁ ht'₂ ⊢
    simp only [List.mem_singleton] at ht'₁ ht'₂
    subst ht'₁; subst ht'₂
    exact ⟨_, List.mem_singleton.mpr rfl, hz₁, hz₂⟩
  · have hEmit : pecsBandEmitTets M u c_star ε_star t = [(O t.1, O t.2.1, O t.2.2.1, O t.2.2.2)] := by
      rw [hEmitEq, hA_eq, hBp_eq]
    rw [hEmit] at ht'₁ ht'₂ ⊢
    simp only [List.mem_singleton] at ht'₁ ht'₂
    subst ht'₁; subst ht'₂
    exact ⟨_, List.mem_singleton.mpr rfl, hz₁, hz₂⟩
  · cases hr₀ : kstFindFin E (a₀, b₀) with
    | none =>
      rw [hEmitEq, hA_eq, hBp_eq] at ht'₁
      simp [hr₀] at ht'₁
    | some r₀ =>
      cases hr₁ : kstFindFin E (a₀, b₁) with
      | none =>
        rw [hEmitEq, hA_eq, hBp_eq] at ht'₁
        simp [hr₀, hr₁] at ht'₁
      | some r₁ =>
        cases hr₂ : kstFindFin E (a₀, b₂) with
        | none =>
          rw [hEmitEq, hA_eq, hBp_eq] at ht'₁
          simp [hr₀, hr₁, hr₂] at ht'₁
        | some r₂ =>
          let posPar := decide (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2 =
            kstInvCount4 a₀.val b₀.val b₁.val b₂.val % 2)
          let colP : Fin 4 → List (Fin N₀ × Fin N₀ × Fin N₀ × Fin N₀) := fun m =>
            let m0 : Fin 5 := ⟨m.val, by omega⟩
            let m1 : Fin 5 := ⟨m.val + 1, by omega⟩
            kstPrism3 (C r₀ m0, C r₁ m0, C r₂ m0) (C r₀ m1, C r₁ m1, C r₂ m1) posPar
          have hEmit : pecsBandEmitTets M u c_star ε_star t =
              [kstOrientFix (O a₀, C r₀ 0, C r₁ 0, C r₂ 0) posPar] ++
              (colP 0 ++ colP 1 ++ colP 2 ++ colP 3) ++
              kstPrism3 (C r₀ 4, C r₁ 4, C r₂ 4) (O b₀, O b₁, O b₂) posPar := by
            rw [hEmitEq, hA_eq, hBp_eq]
            dsimp only
            rw [hr₀, hr₁, hr₂]
            dsimp only
            rw [hFlat4]
          let blocks13 : Fin 6 → List (Fin N₀ × Fin N₀ × Fin N₀ × Fin N₀) := fun k =>
            if k.val = 0 then [kstOrientFix (O a₀, C r₀ 0, C r₁ 0, C r₂ 0) posPar]
            else if k.val = 1 then colP 0
            else if k.val = 2 then colP 1
            else if k.val = 3 then colP 2
            else if k.val = 4 then colP 3
            else kstPrism3 (C r₀ 4, C r₁ 4, C r₂ 4) (O b₀, O b₁, O b₂) posPar
          have hMemEmit13 : ∀ q : Fin N₀ × Fin N₀ × Fin N₀ × Fin N₀,
              q ∈ pecsBandEmitTets M u c_star ε_star t ↔ ∃ k : Fin 6, q ∈ blocks13 k := by
            intro q
            rw [hEmit]
            exact hBlocks6Mem _ _ _ _ _ _ q
          obtain ⟨k₁, hk₁_mem⟩ := (hMemEmit13 t'₁).mp ht'₁
          obtain ⟨k₂, hk₂_mem⟩ := (hMemEmit13 t'₂).mp ht'₂
          have hua₀_c0 : u a₀ < c 0 := by rwa [hc0]
          have hub₀_c4 : c 4 < u b₀ := by rwa [hc4]
          have hub₁_c4 : c 4 < u b₁ := by rwa [hc4]
          have hub₂_c4 : c 4 < u b₂ := by rwa [hc4]
          have hne_ab0 : u b₀ - u a₀ ≠ 0 := by linarith [hc_lo 4]
          have hne_ab1 : u b₁ - u a₀ ≠ 0 := by linarith [hc_lo 4]
          have hne_ab2 : u b₂ - u a₀ ≠ 0 := by linarith [hc_lo 4]
          have hp_ne0 : a₀ ≠ b₀ := fun h => by subst h; linarith [hc_lo 4]
          have hp_ne1 : a₀ ≠ b₁ := fun h => by subst h; linarith [hc_lo 4]
          have hp_ne2 : a₀ ≠ b₂ := fun h => by subst h; linarith [hc_lo 4]
          have hq01 : b₀ ≠ b₁ := ne_of_lt hb01
          have hq02 : b₀ ≠ b₂ := ne_of_lt (lt_trans hb01 hb12)
          have hq12 : b₁ ≠ b₂ := ne_of_lt hb12
          by_cases hk_eq : k₁ = k₂
          · subst hk_eq
            let lam13 : Fin M.n → Fin 5 → ℝ := fun b m => (c m - u a₀) / (u b - u a₀)
            have hRay13 : ∀ (b : Fin M.n) (r : Fin E.length) (m : Fin 5),
                kstFindFin E (a₀, b) = some r → c 4 < u b →
                0 < lam13 b m ∧ lam13 b m < 1 ∧
                π (Pi.single (C r m) (1 : ℝ)) =
                  (1 - lam13 b m) • Pi.single a₀ (1 : ℝ) + lam13 b m • Pi.single b (1 : ℝ) := by
              intro b r m hr hub
              have hposD : 0 < u b - u a₀ := by linarith [hc_lo m, hc_hi m]
              have hposN : 0 < c m - u a₀ := by linarith [hc_lo m]
              have hltN : c m - u a₀ < u b - u a₀ := by linarith [hc_hi m]
              refine ⟨div_pos hposN hposD, (div_lt_one hposD).mpr hltN, ?_⟩
              rw [hProj_C a₀ b r m hr]
              have hw1 : (u b - c m) / (u b - u a₀) = 1 - lam13 b m := by
                dsimp [lam13]
                field_simp [ne_of_gt hposD]
                ring
              rw [hw1]
            have hRay13_lt : ∀ (b : Fin M.n) (m₁ m₂ : Fin 5),
                c 4 < u b → m₁ < m₂ → lam13 b m₁ < lam13 b m₂ := by
              intro b m₁ m₂ hub hm
              exact div_lt_div_of_pos_right (by linarith [hc_mono hm])
                (by linarith [hc_lo 4])
            have hRayO13 : ∀ b : Fin M.n,
                π (Pi.single (O b) (1 : ℝ)) =
                  (1 - (1 : ℝ)) • Pi.single a₀ (1 : ℝ) + (1 : ℝ) • Pi.single b (1 : ℝ) := by
              intro b; rw [hProj_O b]; simp
            have hColSame : ∀ m : Fin 4, t'₁ ∈ colP m → t'₂ ∈ colP m →
                ∃ t_star ∈ colP m,
                  z₁ ∈ zhSimplexCarrier N₀ (zhTetFinset t_star) ∧
                  z₂ ∈ zhSimplexCarrier N₀ (zhTetFinset t_star) := by
              intro m hm₁ hm₂
              let m0 : Fin 5 := ⟨m.val, by omega⟩
              let m1 : Fin 5 := ⟨m.val + 1, by omega⟩
              have hm01 : m0 < m1 := Fin.lt_def.mpr (by dsimp [m0, m1]; omega)
              obtain ⟨hB0_pos, _, hB0_ray⟩ := hRay13 b₀ r₀ m0 hr₀ hub₀_c4
              obtain ⟨hB1_pos, _, hB1_ray⟩ := hRay13 b₁ r₁ m0 hr₁ hub₁_c4
              obtain ⟨hB2_pos, _, hB2_ray⟩ := hRay13 b₂ r₂ m0 hr₂ hub₂_c4
              obtain ⟨hT0_pos, _, hT0_ray⟩ := hRay13 b₀ r₀ m1 hr₀ hub₀_c4
              obtain ⟨hT1_pos, _, hT1_ray⟩ := hRay13 b₁ r₁ m1 hr₁ hub₁_c4
              obtain ⟨hT2_pos, _, hT2_ray⟩ := hRay13 b₂ r₂ m1 hr₂ hub₂_c4
              exact hPrism3Common π a₀ b₀ b₁ b₂
                (C r₀ m0) (C r₁ m0) (C r₂ m0) (C r₀ m1) (C r₁ m1) (C r₂ m1) posPar
                (lam13 b₀ m0) (lam13 b₁ m0) (lam13 b₂ m0)
                (lam13 b₀ m1) (lam13 b₁ m1) (lam13 b₂ m1)
                hp_ne0 hp_ne1 hp_ne2 hq01 hq02 hq12
                hB0_pos hB1_pos hB2_pos hT0_pos hT1_pos hT2_pos
                (Or.inl ⟨hRay13_lt b₀ m0 m1 hub₀_c4 hm01,
                         hRay13_lt b₁ m0 m1 hub₁_c4 hm01,
                         hRay13_lt b₂ m0 m1 hub₂_c4 hm01⟩)
                hB0_ray hB1_ray hB2_ray hT0_ray hT1_ray hT2_ray
                t'₁ hm₁ t'₂ hm₂ z₁ hz₁ z₂ hz₂ hEq
            fin_cases k₁
            · dsimp [blocks13] at hk₁_mem hk₂_mem
              simp only [List.mem_singleton] at hk₁_mem hk₂_mem
              subst hk₁_mem; subst hk₂_mem
              exact ⟨_, (hMemEmit13 _).mpr ⟨0, by simp [blocks13]⟩, hz₁, hz₂⟩
            · dsimp [blocks13] at hk₁_mem hk₂_mem
              obtain ⟨t_star, ht_s, hz1_s, hz2_s⟩ := hColSame 0 hk₁_mem hk₂_mem
              exact ⟨t_star, (hMemEmit13 t_star).mpr ⟨1, by simpa [blocks13] using ht_s⟩, hz1_s, hz2_s⟩
            · dsimp [blocks13] at hk₁_mem hk₂_mem
              obtain ⟨t_star, ht_s, hz1_s, hz2_s⟩ := hColSame 1 hk₁_mem hk₂_mem
              exact ⟨t_star, (hMemEmit13 t_star).mpr ⟨2, by simpa [blocks13] using ht_s⟩, hz1_s, hz2_s⟩
            · dsimp [blocks13] at hk₁_mem hk₂_mem
              obtain ⟨t_star, ht_s, hz1_s, hz2_s⟩ := hColSame 2 hk₁_mem hk₂_mem
              exact ⟨t_star, (hMemEmit13 t_star).mpr ⟨3, by simpa [blocks13] using ht_s⟩, hz1_s, hz2_s⟩
            · dsimp [blocks13] at hk₁_mem hk₂_mem
              obtain ⟨t_star, ht_s, hz1_s, hz2_s⟩ := hColSame 3 hk₁_mem hk₂_mem
              exact ⟨t_star, (hMemEmit13 t_star).mpr ⟨4, by simpa [blocks13] using ht_s⟩, hz1_s, hz2_s⟩
            · dsimp [blocks13] at hk₁_mem hk₂_mem
              obtain ⟨hB0_pos, hB0_lt1, hB0_ray⟩ := hRay13 b₀ r₀ 4 hr₀ hub₀_c4
              obtain ⟨hB1_pos, hB1_lt1, hB1_ray⟩ := hRay13 b₁ r₁ 4 hr₁ hub₁_c4
              obtain ⟨hB2_pos, hB2_lt1, hB2_ray⟩ := hRay13 b₂ r₂ 4 hr₂ hub₂_c4
              obtain ⟨t_star, ht_s, hz1_s, hz2_s⟩ := hPrism3Common π a₀ b₀ b₁ b₂
                (C r₀ 4) (C r₁ 4) (C r₂ 4) (O b₀) (O b₁) (O b₂) posPar
                (lam13 b₀ 4) (lam13 b₁ 4) (lam13 b₂ 4) 1 1 1
                hp_ne0 hp_ne1 hp_ne2 hq01 hq02 hq12
                hB0_pos hB1_pos hB2_pos zero_lt_one zero_lt_one zero_lt_one
                (Or.inl ⟨hB0_lt1, hB1_lt1, hB2_lt1⟩)
                hB0_ray hB1_ray hB2_ray (hRayO13 b₀) (hRayO13 b₁) (hRayO13 b₂)
                t'₁ hk₁_mem t'₂ hk₂_mem z₁ hz₁ z₂ hz₂ hEq
              exact ⟨t_star, (hMemEmit13 t_star).mpr ⟨5, by dsimp [blocks13]; exact ht_s⟩, hz1_s, hz2_s⟩
          · let S : Fin 5 → Finset (Fin N₀) := fun m => {C r₀ m, C r₁ m, C r₂ m}
            have hC_ht0 : ∀ m : Fin 5, pecsLinEval u (π (Pi.single (C r₀ m) (1 : ℝ))) = c m :=
              fun m => hEval_C a₀ b₀ r₀ m hr₀ hne_ab0
            have hC_ht1 : ∀ m : Fin 5, pecsLinEval u (π (Pi.single (C r₁ m) (1 : ℝ))) = c m :=
              fun m => hEval_C a₀ b₁ r₁ m hr₁ hne_ab1
            have hC_ht2 : ∀ m : Fin 5, pecsLinEval u (π (Pi.single (C r₂ m) (1 : ℝ))) = c m :=
              fun m => hEval_C a₀ b₂ r₂ m hr₂ hne_ab2
            have hPrismVerts : ∀ (B T : Fin N₀ × Fin N₀ × Fin N₀) (pB : Bool)
                (q : Fin N₀ × Fin N₀ × Fin N₀ × Fin N₀) (v' : Fin N₀),
                q ∈ kstPrism3 B T pB → v' ∈ zhTetFinset q →
                v' = B.1 ∨ v' = B.2.1 ∨ v' = B.2.2 ∨ v' = T.1 ∨ v' = T.2.1 ∨ v' = T.2.2 := by
              intro B T pB q v' hq hv'
              simp only [kstPrism3, List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with rfl | rfl | rfl <;> {
                rw [hOrientSet] at hv'
                simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv'
                tauto
              }
            have hColHi : ∀ (m : Fin 4) (q : Fin N₀ × Fin N₀ × Fin N₀ × Fin N₀),
                q ∈ colP m → ∀ v' ∈ zhTetFinset q,
                  pecsLinEval u (π (Pi.single v' (1 : ℝ))) ≤ c ⟨m.val + 1, by omega⟩ ∧
                  (pecsLinEval u (π (Pi.single v' (1 : ℝ))) = c ⟨m.val + 1, by omega⟩ →
                    v' ∈ S ⟨m.val + 1, by omega⟩) := by
              intro m q hq v' hv'
              let m0 : Fin 5 := ⟨m.val, by omega⟩
              let m1 : Fin 5 := ⟨m.val + 1, by omega⟩
              have hlt : c m0 < c m1 := hc_mono (Fin.lt_def.mpr (by dsimp [m0, m1]; omega))
              rcases hPrismVerts _ _ posPar q v' hq hv' with rfl | rfl | rfl | rfl | rfl | rfl
              · rw [hC_ht0 m0]; exact ⟨le_of_lt hlt, fun h => absurd h (ne_of_lt hlt)⟩
              · rw [hC_ht1 m0]; exact ⟨le_of_lt hlt, fun h => absurd h (ne_of_lt hlt)⟩
              · rw [hC_ht2 m0]; exact ⟨le_of_lt hlt, fun h => absurd h (ne_of_lt hlt)⟩
              · rw [hC_ht0 m1]; exact ⟨le_rfl, fun _ => by simp [S]⟩
              · rw [hC_ht1 m1]; exact ⟨le_rfl, fun _ => by simp [S]⟩
              · rw [hC_ht2 m1]; exact ⟨le_rfl, fun _ => by simp [S]⟩
            have hColLo : ∀ (m : Fin 4) (q : Fin N₀ × Fin N₀ × Fin N₀ × Fin N₀),
                q ∈ colP m → ∀ v' ∈ zhTetFinset q,
                  c ⟨m.val, by omega⟩ ≤ pecsLinEval u (π (Pi.single v' (1 : ℝ))) ∧
                  (pecsLinEval u (π (Pi.single v' (1 : ℝ))) = c ⟨m.val, by omega⟩ →
                    v' ∈ S ⟨m.val, by omega⟩) := by
              intro m q hq v' hv'
              let m0 : Fin 5 := ⟨m.val, by omega⟩
              let m1 : Fin 5 := ⟨m.val + 1, by omega⟩
              have hlt : c m0 < c m1 := hc_mono (Fin.lt_def.mpr (by dsimp [m0, m1]; omega))
              rcases hPrismVerts _ _ posPar q v' hq hv' with rfl | rfl | rfl | rfl | rfl | rfl
              · rw [hC_ht0 m0]; exact ⟨le_rfl, fun _ => by simp [S]⟩
              · rw [hC_ht1 m0]; exact ⟨le_rfl, fun _ => by simp [S]⟩
              · rw [hC_ht2 m0]; exact ⟨le_rfl, fun _ => by simp [S]⟩
              · rw [hC_ht0 m1]; exact ⟨le_of_lt hlt, fun h => absurd h (ne_of_gt hlt)⟩
              · rw [hC_ht1 m1]; exact ⟨le_of_lt hlt, fun h => absurd h (ne_of_gt hlt)⟩
              · rw [hC_ht2 m1]; exact ⟨le_of_lt hlt, fun h => absurd h (ne_of_gt hlt)⟩
            have hHi13 : ∀ (k : Fin 6) (hk : k.val < 5) (q : Fin N₀ × Fin N₀ × Fin N₀ × Fin N₀),
                q ∈ blocks13 k → ∀ v' ∈ zhTetFinset q,
                  pecsLinEval u (π (Pi.single v' (1 : ℝ))) ≤ c ⟨k.val, hk⟩ ∧
                  (pecsLinEval u (π (Pi.single v' (1 : ℝ))) = c ⟨k.val, hk⟩ →
                    v' ∈ S ⟨k.val, hk⟩) := by
              intro k hk q hq v' hv'
              fin_cases k
              · dsimp [blocks13] at hq
                simp only [List.mem_singleton] at hq
                subst hq
                rw [hOrientSet] at hv'
                simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv'
                rcases hv' with rfl | rfl | rfl | rfl
                · rw [hEval_O a₀]; exact ⟨le_of_lt hua₀_c0, fun h => absurd h (ne_of_lt hua₀_c0)⟩
                · rw [hC_ht0 0]; exact ⟨le_rfl, fun _ => by simp [S]⟩
                · rw [hC_ht1 0]; exact ⟨le_rfl, fun _ => by simp [S]⟩
                · rw [hC_ht2 0]; exact ⟨le_rfl, fun _ => by simp [S]⟩
              · exact hColHi 0 q (by simpa [blocks13] using hq) v' hv'
              · exact hColHi 1 q (by simpa [blocks13] using hq) v' hv'
              · exact hColHi 2 q (by simpa [blocks13] using hq) v' hv'
              · exact hColHi 3 q (by simpa [blocks13] using hq) v' hv'
              · dsimp at hk; omega
            have hLo13 : ∀ (k : Fin 6) (hk : 0 < k.val) (q : Fin N₀ × Fin N₀ × Fin N₀ × Fin N₀),
                q ∈ blocks13 k → ∀ v' ∈ zhTetFinset q,
                  c ⟨k.val - 1, by omega⟩ ≤ pecsLinEval u (π (Pi.single v' (1 : ℝ))) ∧
                  (pecsLinEval u (π (Pi.single v' (1 : ℝ))) = c ⟨k.val - 1, by omega⟩ →
                    v' ∈ S ⟨k.val - 1, by omega⟩) := by
              intro k hk q hq v' hv'
              fin_cases k
              · dsimp at hk; omega
              · exact hColLo 0 q (by simpa [blocks13] using hq) v' hv'
              · exact hColLo 1 q (by simpa [blocks13] using hq) v' hv'
              · exact hColLo 2 q (by simpa [blocks13] using hq) v' hv'
              · exact hColLo 3 q (by simpa [blocks13] using hq) v' hv'
              · dsimp [blocks13] at hq
                rcases hPrismVerts _ _ posPar q v' hq hv' with rfl | rfl | rfl | rfl | rfl | rfl
                · rw [hC_ht0 4]; exact ⟨le_rfl, fun _ => by simp [S]⟩
                · rw [hC_ht1 4]; exact ⟨le_rfl, fun _ => by simp [S]⟩
                · rw [hC_ht2 4]; exact ⟨le_rfl, fun _ => by simp [S]⟩
                · rw [hEval_O b₀]; exact ⟨le_of_lt hub₀_c4, fun h => absurd h (ne_of_gt hub₀_c4)⟩
                · rw [hEval_O b₁]; exact ⟨le_of_lt hub₁_c4, fun h => absurd h (ne_of_gt hub₁_c4)⟩
                · rw [hEval_O b₂]; exact ⟨le_of_lt hub₂_c4, fun h => absurd h (ne_of_gt hub₂_c4)⟩
            have hSlice13 : ∀ m : Fin 5, ∃ k₀ : Fin 6, ∃ t_star ∈ blocks13 k₀,
                S m ⊆ zhTetFinset t_star := by
              intro m
              fin_cases m
              · refine ⟨0, kstOrientFix (O a₀, C r₀ 0, C r₁ 0, C r₂ 0) posPar,
                  by simp [blocks13], ?_⟩
                rw [hOrientSet]
                intro x hx; simp only [S, zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                tauto
              · refine ⟨2, kstOrientFix (C r₀ 1, C r₁ 1, C r₂ 1, C r₂ 2) posPar,
                  by simp [blocks13, colP, kstPrism3], ?_⟩
                rw [hOrientSet]
                intro x hx; simp only [S, zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                tauto
              · refine ⟨3, kstOrientFix (C r₀ 2, C r₁ 2, C r₂ 2, C r₂ 3) posPar,
                  by simp [blocks13, colP, kstPrism3], ?_⟩
                rw [hOrientSet]
                intro x hx; simp only [S, zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                tauto
              · refine ⟨4, kstOrientFix (C r₀ 3, C r₁ 3, C r₂ 3, C r₂ 4) posPar,
                  by simp [blocks13, colP, kstPrism3], ?_⟩
                rw [hOrientSet]
                intro x hx; simp only [S, zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                tauto
              · refine ⟨5, kstOrientFix (C r₀ 4, C r₁ 4, C r₂ 4, O b₂) posPar,
                  by simp [blocks13, kstPrism3], ?_⟩
                rw [hOrientSet]
                intro x hx; simp only [S, zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                tauto
            obtain ⟨k₀, t_star, ht_star, hz1_s, hz2_s⟩ :=
              hCrossBlocks π u c blocks13 S hc_mono hHi13 hLo13 hSlice13
                k₁ k₂ hk_eq t'₁ hk₁_mem t'₂ hk₂_mem z₁ hz₁ z₂ hz₂ hEq
            exact ⟨t_star, (hMemEmit13 t_star).mpr ⟨k₀, ht_star⟩, hz1_s, hz2_s⟩
  · cases hr₀ : kstFindFin E (a₀, b₀) with
    | none =>
      rw [hEmitEq, hA_eq, hBp_eq] at ht'₁
      simp [hr₀] at ht'₁
    | some r₀ =>
      cases hr₁ : kstFindFin E (a₁, b₀) with
      | none =>
        rw [hEmitEq, hA_eq, hBp_eq] at ht'₁
        simp [hr₀, hr₁] at ht'₁
      | some r₁ =>
        cases hr₂ : kstFindFin E (a₂, b₀) with
        | none =>
          rw [hEmitEq, hA_eq, hBp_eq] at ht'₁
          simp [hr₀, hr₁, hr₂] at ht'₁
        | some r₂ =>
          let posPar := decide (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2 =
            kstInvCount4 a₀.val a₁.val a₂.val b₀.val % 2)
          let colP : Fin 4 → List (Fin N₀ × Fin N₀ × Fin N₀ × Fin N₀) := fun m =>
            let m0 : Fin 5 := ⟨m.val, by omega⟩
            let m1 : Fin 5 := ⟨m.val + 1, by omega⟩
            kstPrism3 (C r₀ m0, C r₁ m0, C r₂ m0) (C r₀ m1, C r₁ m1, C r₂ m1) posPar
          have hEmit : pecsBandEmitTets M u c_star ε_star t =
              kstPrism3 (C r₀ 0, C r₁ 0, C r₂ 0) (O a₀, O a₁, O a₂) (!posPar) ++
              (colP 0 ++ colP 1 ++ colP 2 ++ colP 3) ++
              [kstOrientFix (C r₀ 4, C r₁ 4, C r₂ 4, O b₀) posPar] := by
            rw [hEmitEq, hA_eq, hBp_eq]
            dsimp only
            rw [hr₀, hr₁, hr₂]
            dsimp only
            rw [hFlat4]
          let blocks31 : Fin 6 → List (Fin N₀ × Fin N₀ × Fin N₀ × Fin N₀) := fun k =>
            if k.val = 0 then kstPrism3 (C r₀ 0, C r₁ 0, C r₂ 0) (O a₀, O a₁, O a₂) (!posPar)
            else if k.val = 1 then colP 0
            else if k.val = 2 then colP 1
            else if k.val = 3 then colP 2
            else if k.val = 4 then colP 3
            else [kstOrientFix (C r₀ 4, C r₁ 4, C r₂ 4, O b₀) posPar]
          have hMemEmit31 : ∀ q : Fin N₀ × Fin N₀ × Fin N₀ × Fin N₀,
              q ∈ pecsBandEmitTets M u c_star ε_star t ↔ ∃ k : Fin 6, q ∈ blocks31 k := by
            intro q
            rw [hEmit]
            exact hBlocks6Mem _ _ _ _ _ _ q
          obtain ⟨k₁, hk₁_mem⟩ := (hMemEmit31 t'₁).mp ht'₁
          obtain ⟨k₂, hk₂_mem⟩ := (hMemEmit31 t'₂).mp ht'₂
          have hua₀_c0 : u a₀ < c 0 := by rwa [hc0]
          have hua₁_c0 : u a₁ < c 0 := by rwa [hc0]
          have hua₂_c0 : u a₂ < c 0 := by rwa [hc0]
          have hub₀_c4 : c 4 < u b₀ := by rwa [hc4]
          have hne_0b : u b₀ - u a₀ ≠ 0 := by linarith [hc_lo 4]
          have hne_1b : u b₀ - u a₁ ≠ 0 := by linarith [hc_lo 4]
          have hne_2b : u b₀ - u a₂ ≠ 0 := by linarith [hc_lo 4]
          have hp_ne0 : b₀ ≠ a₀ := fun h => by subst h; linarith [hc_lo 4]
          have hp_ne1 : b₀ ≠ a₁ := fun h => by subst h; linarith [hc_lo 4]
          have hp_ne2 : b₀ ≠ a₂ := fun h => by subst h; linarith [hc_lo 4]
          have hq01 : a₀ ≠ a₁ := ne_of_lt ha01
          have hq02 : a₀ ≠ a₂ := ne_of_lt (lt_trans ha01 ha12)
          have hq12 : a₁ ≠ a₂ := ne_of_lt ha12
          by_cases hk_eq : k₁ = k₂
          · subst hk_eq
            let lam31 : Fin M.n → Fin 5 → ℝ := fun a m => (u b₀ - c m) / (u b₀ - u a)
            have hRay31 : ∀ (a : Fin M.n) (r : Fin E.length) (m : Fin 5),
                kstFindFin E (a, b₀) = some r → u a < c 0 →
                0 < lam31 a m ∧ lam31 a m < 1 ∧
                π (Pi.single (C r m) (1 : ℝ)) =
                  (1 - lam31 a m) • Pi.single b₀ (1 : ℝ) + lam31 a m • Pi.single a (1 : ℝ) := by
              intro a r m hr hua
              have hposD : 0 < u b₀ - u a := by linarith [hc_lo m, hc_hi m]
              have hposN : 0 < u b₀ - c m := by linarith [hc_hi m]
              have hltN : u b₀ - c m < u b₀ - u a := by linarith [hc_lo m]
              refine ⟨div_pos hposN hposD, (div_lt_one hposD).mpr hltN, ?_⟩
              rw [hProj_C a b₀ r m hr, add_comm]
              have hw1 : (c m - u a) / (u b₀ - u a) = 1 - lam31 a m := by
                dsimp [lam31]
                field_simp [ne_of_gt hposD]
                ring
              rw [hw1]
            have hRay31_gt : ∀ (a : Fin M.n) (m₁ m₂ : Fin 5),
                u a < c 0 → m₁ < m₂ → lam31 a m₂ < lam31 a m₁ := by
              intro a m₁ m₂ hua hm
              exact div_lt_div_of_pos_right (by linarith [hc_mono hm])
                (by linarith [hc_lo 4])
            have hRayO31 : ∀ a : Fin M.n,
                π (Pi.single (O a) (1 : ℝ)) =
                  (1 - (1 : ℝ)) • Pi.single b₀ (1 : ℝ) + (1 : ℝ) • Pi.single a (1 : ℝ) := by
              intro a; rw [hProj_O a]; simp
            have hColSame31 : ∀ m : Fin 4, t'₁ ∈ colP m → t'₂ ∈ colP m →
                ∃ t_star ∈ colP m,
                  z₁ ∈ zhSimplexCarrier N₀ (zhTetFinset t_star) ∧
                  z₂ ∈ zhSimplexCarrier N₀ (zhTetFinset t_star) := by
              intro m hm₁ hm₂
              let m0 : Fin 5 := ⟨m.val, by omega⟩
              let m1 : Fin 5 := ⟨m.val + 1, by omega⟩
              have hm01 : m0 < m1 := Fin.lt_def.mpr (by dsimp [m0, m1]; omega)
              obtain ⟨hB0_pos, _, hB0_ray⟩ := hRay31 a₀ r₀ m0 hr₀ hua₀_c0
              obtain ⟨hB1_pos, _, hB1_ray⟩ := hRay31 a₁ r₁ m0 hr₁ hua₁_c0
              obtain ⟨hB2_pos, _, hB2_ray⟩ := hRay31 a₂ r₂ m0 hr₂ hua₂_c0
              obtain ⟨hT0_pos, _, hT0_ray⟩ := hRay31 a₀ r₀ m1 hr₀ hua₀_c0
              obtain ⟨hT1_pos, _, hT1_ray⟩ := hRay31 a₁ r₁ m1 hr₁ hua₁_c0
              obtain ⟨hT2_pos, _, hT2_ray⟩ := hRay31 a₂ r₂ m1 hr₂ hua₂_c0
              exact hPrism3Common π b₀ a₀ a₁ a₂
                (C r₀ m0) (C r₁ m0) (C r₂ m0) (C r₀ m1) (C r₁ m1) (C r₂ m1) posPar
                (lam31 a₀ m0) (lam31 a₁ m0) (lam31 a₂ m0)
                (lam31 a₀ m1) (lam31 a₁ m1) (lam31 a₂ m1)
                hp_ne0 hp_ne1 hp_ne2 hq01 hq02 hq12
                hB0_pos hB1_pos hB2_pos hT0_pos hT1_pos hT2_pos
                (Or.inr ⟨hRay31_gt a₀ m0 m1 hua₀_c0 hm01,
                         hRay31_gt a₁ m0 m1 hua₁_c0 hm01,
                         hRay31_gt a₂ m0 m1 hua₂_c0 hm01⟩)
                hB0_ray hB1_ray hB2_ray hT0_ray hT1_ray hT2_ray
                t'₁ hm₁ t'₂ hm₂ z₁ hz₁ z₂ hz₂ hEq
            fin_cases k₁
            · dsimp [blocks31] at hk₁_mem hk₂_mem
              obtain ⟨hB0_pos, hB0_lt1, hB0_ray⟩ := hRay31 a₀ r₀ 0 hr₀ hua₀_c0
              obtain ⟨hB1_pos, hB1_lt1, hB1_ray⟩ := hRay31 a₁ r₁ 0 hr₁ hua₁_c0
              obtain ⟨hB2_pos, hB2_lt1, hB2_ray⟩ := hRay31 a₂ r₂ 0 hr₂ hua₂_c0
              obtain ⟨t_star, ht_s, hz1_s, hz2_s⟩ := hPrism3Common π b₀ a₀ a₁ a₂
                (C r₀ 0) (C r₁ 0) (C r₂ 0) (O a₀) (O a₁) (O a₂) (!posPar)
                (lam31 a₀ 0) (lam31 a₁ 0) (lam31 a₂ 0) 1 1 1
                hp_ne0 hp_ne1 hp_ne2 hq01 hq02 hq12
                hB0_pos hB1_pos hB2_pos zero_lt_one zero_lt_one zero_lt_one
                (Or.inl ⟨hB0_lt1, hB1_lt1, hB2_lt1⟩)
                hB0_ray hB1_ray hB2_ray (hRayO31 a₀) (hRayO31 a₁) (hRayO31 a₂)
                t'₁ hk₁_mem t'₂ hk₂_mem z₁ hz₁ z₂ hz₂ hEq
              exact ⟨t_star, (hMemEmit31 t_star).mpr ⟨0, by dsimp [blocks31]; exact ht_s⟩, hz1_s, hz2_s⟩
            · dsimp [blocks31] at hk₁_mem hk₂_mem
              obtain ⟨t_star, ht_s, hz1_s, hz2_s⟩ := hColSame31 0 hk₁_mem hk₂_mem
              exact ⟨t_star, (hMemEmit31 t_star).mpr ⟨1, by simpa [blocks31] using ht_s⟩, hz1_s, hz2_s⟩
            · dsimp [blocks31] at hk₁_mem hk₂_mem
              obtain ⟨t_star, ht_s, hz1_s, hz2_s⟩ := hColSame31 1 hk₁_mem hk₂_mem
              exact ⟨t_star, (hMemEmit31 t_star).mpr ⟨2, by simpa [blocks31] using ht_s⟩, hz1_s, hz2_s⟩
            · dsimp [blocks31] at hk₁_mem hk₂_mem
              obtain ⟨t_star, ht_s, hz1_s, hz2_s⟩ := hColSame31 2 hk₁_mem hk₂_mem
              exact ⟨t_star, (hMemEmit31 t_star).mpr ⟨3, by simpa [blocks31] using ht_s⟩, hz1_s, hz2_s⟩
            · dsimp [blocks31] at hk₁_mem hk₂_mem
              obtain ⟨t_star, ht_s, hz1_s, hz2_s⟩ := hColSame31 3 hk₁_mem hk₂_mem
              exact ⟨t_star, (hMemEmit31 t_star).mpr ⟨4, by simpa [blocks31] using ht_s⟩, hz1_s, hz2_s⟩
            · dsimp [blocks31] at hk₁_mem hk₂_mem
              simp only [List.mem_singleton] at hk₁_mem hk₂_mem
              subst hk₁_mem; subst hk₂_mem
              exact ⟨_, (hMemEmit31 _).mpr ⟨5, by simp [blocks31]⟩, hz₁, hz₂⟩
          · let S : Fin 5 → Finset (Fin N₀) := fun m => {C r₀ m, C r₁ m, C r₂ m}
            have hC_ht0 : ∀ m : Fin 5, pecsLinEval u (π (Pi.single (C r₀ m) (1 : ℝ))) = c m :=
              fun m => hEval_C a₀ b₀ r₀ m hr₀ hne_0b
            have hC_ht1 : ∀ m : Fin 5, pecsLinEval u (π (Pi.single (C r₁ m) (1 : ℝ))) = c m :=
              fun m => hEval_C a₁ b₀ r₁ m hr₁ hne_1b
            have hC_ht2 : ∀ m : Fin 5, pecsLinEval u (π (Pi.single (C r₂ m) (1 : ℝ))) = c m :=
              fun m => hEval_C a₂ b₀ r₂ m hr₂ hne_2b
            have hPrismVerts : ∀ (B T : Fin N₀ × Fin N₀ × Fin N₀) (pB : Bool)
                (q : Fin N₀ × Fin N₀ × Fin N₀ × Fin N₀) (v' : Fin N₀),
                q ∈ kstPrism3 B T pB → v' ∈ zhTetFinset q →
                v' = B.1 ∨ v' = B.2.1 ∨ v' = B.2.2 ∨ v' = T.1 ∨ v' = T.2.1 ∨ v' = T.2.2 := by
              intro B T pB q v' hq hv'
              simp only [kstPrism3, List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with rfl | rfl | rfl <;> {
                rw [hOrientSet] at hv'
                simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv'
                tauto
              }
            have hColHi : ∀ (m : Fin 4) (q : Fin N₀ × Fin N₀ × Fin N₀ × Fin N₀),
                q ∈ colP m → ∀ v' ∈ zhTetFinset q,
                  pecsLinEval u (π (Pi.single v' (1 : ℝ))) ≤ c ⟨m.val + 1, by omega⟩ ∧
                  (pecsLinEval u (π (Pi.single v' (1 : ℝ))) = c ⟨m.val + 1, by omega⟩ →
                    v' ∈ S ⟨m.val + 1, by omega⟩) := by
              intro m q hq v' hv'
              let m0 : Fin 5 := ⟨m.val, by omega⟩
              let m1 : Fin 5 := ⟨m.val + 1, by omega⟩
              have hlt : c m0 < c m1 := hc_mono (Fin.lt_def.mpr (by dsimp [m0, m1]; omega))
              rcases hPrismVerts _ _ posPar q v' hq hv' with rfl | rfl | rfl | rfl | rfl | rfl
              · rw [hC_ht0 m0]; exact ⟨le_of_lt hlt, fun h => absurd h (ne_of_lt hlt)⟩
              · rw [hC_ht1 m0]; exact ⟨le_of_lt hlt, fun h => absurd h (ne_of_lt hlt)⟩
              · rw [hC_ht2 m0]; exact ⟨le_of_lt hlt, fun h => absurd h (ne_of_lt hlt)⟩
              · rw [hC_ht0 m1]; exact ⟨le_rfl, fun _ => by simp [S]⟩
              · rw [hC_ht1 m1]; exact ⟨le_rfl, fun _ => by simp [S]⟩
              · rw [hC_ht2 m1]; exact ⟨le_rfl, fun _ => by simp [S]⟩
            have hColLo : ∀ (m : Fin 4) (q : Fin N₀ × Fin N₀ × Fin N₀ × Fin N₀),
                q ∈ colP m → ∀ v' ∈ zhTetFinset q,
                  c ⟨m.val, by omega⟩ ≤ pecsLinEval u (π (Pi.single v' (1 : ℝ))) ∧
                  (pecsLinEval u (π (Pi.single v' (1 : ℝ))) = c ⟨m.val, by omega⟩ →
                    v' ∈ S ⟨m.val, by omega⟩) := by
              intro m q hq v' hv'
              let m0 : Fin 5 := ⟨m.val, by omega⟩
              let m1 : Fin 5 := ⟨m.val + 1, by omega⟩
              have hlt : c m0 < c m1 := hc_mono (Fin.lt_def.mpr (by dsimp [m0, m1]; omega))
              rcases hPrismVerts _ _ posPar q v' hq hv' with rfl | rfl | rfl | rfl | rfl | rfl
              · rw [hC_ht0 m0]; exact ⟨le_rfl, fun _ => by simp [S]⟩
              · rw [hC_ht1 m0]; exact ⟨le_rfl, fun _ => by simp [S]⟩
              · rw [hC_ht2 m0]; exact ⟨le_rfl, fun _ => by simp [S]⟩
              · rw [hC_ht0 m1]; exact ⟨le_of_lt hlt, fun h => absurd h (ne_of_gt hlt)⟩
              · rw [hC_ht1 m1]; exact ⟨le_of_lt hlt, fun h => absurd h (ne_of_gt hlt)⟩
              · rw [hC_ht2 m1]; exact ⟨le_of_lt hlt, fun h => absurd h (ne_of_gt hlt)⟩
            have hHi31 : ∀ (k : Fin 6) (hk : k.val < 5) (q : Fin N₀ × Fin N₀ × Fin N₀ × Fin N₀),
                q ∈ blocks31 k → ∀ v' ∈ zhTetFinset q,
                  pecsLinEval u (π (Pi.single v' (1 : ℝ))) ≤ c ⟨k.val, hk⟩ ∧
                  (pecsLinEval u (π (Pi.single v' (1 : ℝ))) = c ⟨k.val, hk⟩ →
                    v' ∈ S ⟨k.val, hk⟩) := by
              intro k hk q hq v' hv'
              fin_cases k
              · dsimp [blocks31] at hq
                rcases hPrismVerts _ _ (!posPar) q v' hq hv' with rfl | rfl | rfl | rfl | rfl | rfl
                · rw [hC_ht0 0]; exact ⟨le_rfl, fun _ => by simp [S]⟩
                · rw [hC_ht1 0]; exact ⟨le_rfl, fun _ => by simp [S]⟩
                · rw [hC_ht2 0]; exact ⟨le_rfl, fun _ => by simp [S]⟩
                · rw [hEval_O a₀]; exact ⟨le_of_lt hua₀_c0, fun h => absurd h (ne_of_lt hua₀_c0)⟩
                · rw [hEval_O a₁]; exact ⟨le_of_lt hua₁_c0, fun h => absurd h (ne_of_lt hua₁_c0)⟩
                · rw [hEval_O a₂]; exact ⟨le_of_lt hua₂_c0, fun h => absurd h (ne_of_lt hua₂_c0)⟩
              · exact hColHi 0 q (by simpa [blocks31] using hq) v' hv'
              · exact hColHi 1 q (by simpa [blocks31] using hq) v' hv'
              · exact hColHi 2 q (by simpa [blocks31] using hq) v' hv'
              · exact hColHi 3 q (by simpa [blocks31] using hq) v' hv'
              · dsimp at hk; omega
            have hLo31 : ∀ (k : Fin 6) (hk : 0 < k.val) (q : Fin N₀ × Fin N₀ × Fin N₀ × Fin N₀),
                q ∈ blocks31 k → ∀ v' ∈ zhTetFinset q,
                  c ⟨k.val - 1, by omega⟩ ≤ pecsLinEval u (π (Pi.single v' (1 : ℝ))) ∧
                  (pecsLinEval u (π (Pi.single v' (1 : ℝ))) = c ⟨k.val - 1, by omega⟩ →
                    v' ∈ S ⟨k.val - 1, by omega⟩) := by
              intro k hk q hq v' hv'
              fin_cases k
              · dsimp at hk; omega
              · exact hColLo 0 q (by simpa [blocks31] using hq) v' hv'
              · exact hColLo 1 q (by simpa [blocks31] using hq) v' hv'
              · exact hColLo 2 q (by simpa [blocks31] using hq) v' hv'
              · exact hColLo 3 q (by simpa [blocks31] using hq) v' hv'
              · dsimp [blocks31] at hq
                simp only [List.mem_singleton] at hq
                subst hq
                rw [hOrientSet] at hv'
                simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv'
                rcases hv' with rfl | rfl | rfl | rfl
                · rw [hC_ht0 4]; exact ⟨le_rfl, fun _ => by simp [S]⟩
                · rw [hC_ht1 4]; exact ⟨le_rfl, fun _ => by simp [S]⟩
                · rw [hC_ht2 4]; exact ⟨le_rfl, fun _ => by simp [S]⟩
                · rw [hEval_O b₀]; exact ⟨le_of_lt hub₀_c4, fun h => absurd h (ne_of_gt hub₀_c4)⟩
            have hSlice31 : ∀ m : Fin 5, ∃ k₀ : Fin 6, ∃ t_star ∈ blocks31 k₀,
                S m ⊆ zhTetFinset t_star := by
              intro m
              fin_cases m
              · refine ⟨0, kstOrientFix (C r₀ 0, C r₁ 0, C r₂ 0, O a₂) (!posPar),
                  by simp [blocks31, kstPrism3], ?_⟩
                rw [hOrientSet]
                intro x hx; simp only [S, zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                tauto
              · refine ⟨2, kstOrientFix (C r₀ 1, C r₁ 1, C r₂ 1, C r₂ 2) posPar,
                  by simp [blocks31, colP, kstPrism3], ?_⟩
                rw [hOrientSet]
                intro x hx; simp only [S, zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                tauto
              · refine ⟨3, kstOrientFix (C r₀ 2, C r₁ 2, C r₂ 2, C r₂ 3) posPar,
                  by simp [blocks31, colP, kstPrism3], ?_⟩
                rw [hOrientSet]
                intro x hx; simp only [S, zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                tauto
              · refine ⟨4, kstOrientFix (C r₀ 3, C r₁ 3, C r₂ 3, C r₂ 4) posPar,
                  by simp [blocks31, colP, kstPrism3], ?_⟩
                rw [hOrientSet]
                intro x hx; simp only [S, zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                tauto
              · refine ⟨5, kstOrientFix (C r₀ 4, C r₁ 4, C r₂ 4, O b₀) posPar,
                  by simp [blocks31], ?_⟩
                rw [hOrientSet]
                intro x hx; simp only [S, zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                tauto
            obtain ⟨k₀, t_star, ht_star, hz1_s, hz2_s⟩ :=
              hCrossBlocks π u c blocks31 S hc_mono hHi31 hLo31 hSlice31
                k₁ k₂ hk_eq t'₁ hk₁_mem t'₂ hk₂_mem z₁ hz₁ z₂ hz₂ hEq
            exact ⟨t_star, (hMemEmit31 t_star).mpr ⟨k₀, ht_star⟩, hz1_s, hz2_s⟩


theorem pecs_band_emit_balanced22_common_tet : ∀ (M : ZHCombMan3) (u : Fin M.n → ℝ) (c_star ε_star : ℝ),
      0 < ε_star →
      (∀ t ∈ M.tets, (zhTetFinset t).card = 4) →
      (∀ v : Fin M.n, u v ∉ Set.Icc (c_star - 2 * ε_star) (c_star + 2 * ε_star)) →
      let N_sl := pecsBandMan M u c_star ε_star
      let π_sl := pecsBandProj M u c_star ε_star
      ∀ t ∈ M.tets,
        (∃ a₀ a₁ b₀ b₁ : Fin M.n,
          a₀ ∈ zhTetFinset t ∧ a₁ ∈ zhTetFinset t ∧
          b₀ ∈ zhTetFinset t ∧ b₁ ∈ zhTetFinset t ∧
          a₀ < a₁ ∧ b₀ < b₁ ∧
          u a₀ < c_star - 2 * ε_star ∧ u a₁ < c_star - 2 * ε_star ∧
          c_star + 2 * ε_star < u b₀ ∧ c_star + 2 * ε_star < u b₁) →
        ∀ t'₁ ∈ pecsBandEmitTets M u c_star ε_star t,
        ∀ t'₂ ∈ pecsBandEmitTets M u c_star ε_star t,
        ∀ z₁ ∈ zhSimplexCarrier N_sl.n (zhTetFinset t'₁),
        ∀ z₂ ∈ zhSimplexCarrier N_sl.n (zhTetFinset t'₂),
          π_sl z₁ = π_sl z₂ →
          ∃ t_star ∈ pecsBandEmitTets M u c_star ε_star t,
            z₁ ∈ zhSimplexCarrier N_sl.n (zhTetFinset t_star) ∧
            z₂ ∈ zhSimplexCarrier N_sl.n (zhTetFinset t_star) :=
by
  
  
  
  have hCarrierMono : ∀ {N : ℕ} {S T : Finset (Fin N)} {z : Fin N → ℝ},
      S ⊆ T → z ∈ zhSimplexCarrier N S → z ∈ zhSimplexCarrier N T := by
    intro N S T z hST hz
    exact ⟨hz.1, hz.2.1, fun i hi => hz.2.2 i (fun hs => hi (hST hs))⟩

  have hOrientFinset : ∀ {N : ℕ} (q : Fin N × Fin N × Fin N × Fin N) (b : Bool),
      zhTetFinset (kstOrientFix q b) = zhTetFinset q := by
    intro N q b
    cases b <;> ext x <;> simp [kstOrientFix, zhTetFinset] <;> tauto

  have hOrientMem : ∀ {N : ℕ} (a b c d : Fin N) (p : Bool) (x : Fin N),
      x ∈ zhTetFinset (kstOrientFix (a, b, c, d) p) ↔ x = a ∨ x = b ∨ x = c ∨ x = d := by
    intro N a b c d p x
    rw [hOrientFinset]
    simp [zhTetFinset]

  have hLinSingle : ∀ {n : ℕ} (ℓ : Fin n → ℝ) (k : Fin n),
      pecsLinEval ℓ (Pi.single k (1 : ℝ)) = ℓ k := by
    intro n ℓ k
    dsimp only [pecsLinEval]
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik; simp [Pi.single_eq_of_ne hik]
    · intro hk; exact absurd (Finset.mem_univ k) hk

  have hLinAddSmul : ∀ {n : ℕ} (ℓ : Fin n → ℝ) (a b : ℝ) (x y : Fin n → ℝ),
      pecsLinEval ℓ (a • x + b • y) = a * pecsLinEval ℓ x + b * pecsLinEval ℓ y := by
    intro n ℓ a b x y
    dsimp only [pecsLinEval]
    calc ∑ i : Fin n, ℓ i * (a • x + b • y) i
        = ∑ i : Fin n, (a * (ℓ i * x i) + b * (ℓ i * y i)) :=
          Finset.sum_congr rfl (fun i _ => by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
      _ = a * (∑ i : Fin n, ℓ i * x i) + b * (∑ i : Fin n, ℓ i * y i) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

  have hLinNegLeft : ∀ {n : ℕ} (ℓ : Fin n → ℝ) (x : Fin n → ℝ),
      pecsLinEval (-ℓ) x = -pecsLinEval ℓ x := by
    intro n ℓ x
    dsimp only [pecsLinEval]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => by simp only [Pi.neg_apply, neg_mul])

  have hLinCombLeft : ∀ {n : ℕ} (c₁ c₂ : ℝ) (ℓ₁ ℓ₂ x : Fin n → ℝ),
      pecsLinEval (c₁ • ℓ₁ + c₂ • ℓ₂) x =
        c₁ * pecsLinEval ℓ₁ x + c₂ * pecsLinEval ℓ₂ x := by
    intro n c₁ c₂ ℓ₁ ℓ₂ x
    dsimp only [pecsLinEval]
    calc ∑ i : Fin n, (c₁ • ℓ₁ + c₂ • ℓ₂) i * x i
        = ∑ i : Fin n, (c₁ * (ℓ₁ i * x i) + c₂ * (ℓ₂ i * x i)) :=
          Finset.sum_congr rfl (fun i _ => by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
      _ = c₁ * (∑ i : Fin n, ℓ₁ i * x i) + c₂ * (∑ i : Fin n, ℓ₂ i * x i) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

  have hCard2Le : ∀ {α : Type} [DecidableEq α] (a b : α),
      ({a, b} : Finset α).card ≤ 2 := by
    intro α _ a b
    exact le_trans (Finset.card_insert_le a {b}) (by simp)

  have hCard3Le : ∀ {α : Type} [DecidableEq α] (a b c : α),
      ({a, b, c} : Finset α).card ≤ 3 := by
    intro α _ a b c
    exact le_trans (Finset.card_insert_le a {b, c}) (Nat.add_le_add_right (hCard2Le b c) 1)

  have hFourNe : ∀ {n : ℕ} {p₀ p₁ q₀ q₁ : Fin n},
      ({p₀, p₁, q₀, q₁} : Finset (Fin n)).card = 4 →
      p₀ ≠ p₁ ∧ q₀ ≠ q₁ ∧ p₀ ≠ q₀ ∧ p₀ ≠ q₁ ∧ p₁ ≠ q₀ ∧ p₁ ≠ q₁ := by
    intro n p₀ p₁ q₀ q₁ h4
    have hn0 : p₀ ∉ ({p₁, q₀, q₁} : Finset (Fin n)) := by
      intro hm; rw [Finset.insert_eq_of_mem hm] at h4
      have := hCard3Le p₁ q₀ q₁; omega
    rw [Finset.card_insert_of_notMem hn0] at h4
    have hn1 : p₁ ∉ ({q₀, q₁} : Finset (Fin n)) := by
      intro hm; rw [Finset.insert_eq_of_mem hm] at h4
      have := hCard2Le q₀ q₁; omega
    rw [Finset.card_insert_of_notMem hn1] at h4
    have hn2 : q₀ ∉ ({q₁} : Finset (Fin n)) := by
      intro hm; rw [Finset.insert_eq_of_mem hm] at h4; simp at h4
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn0 hn1 hn2
    exact ⟨hn0.1, hn2, hn0.2.1, hn0.2.2, hn1.1, hn1.2⟩

  
  
  
  have hSepZero :
      ∀ {N n : ℕ} (π : (Fin N → ℝ) →ₗ[ℝ] (Fin n → ℝ))
        (ℓ : Fin n → ℝ) (γ : ℝ)
        (S₁ S₂ T₁ T₂ : Finset (Fin N))
        (z₁ z₂ : Fin N → ℝ),
        z₁ ∈ zhSimplexCarrier N S₁ →
        z₂ ∈ zhSimplexCarrier N S₂ →
        π z₁ = π z₂ →
        (∀ v ∈ S₁, pecsLinEval ℓ (π (Pi.single v 1)) ≤ γ) →
        (∀ v ∈ S₁, pecsLinEval ℓ (π (Pi.single v 1)) = γ → v ∈ T₁) →
        (∀ v ∈ S₂, γ ≤ pecsLinEval ℓ (π (Pi.single v 1))) →
        (∀ v ∈ S₂, pecsLinEval ℓ (π (Pi.single v 1)) = γ → v ∈ T₂) →
        z₁ ∈ zhSimplexCarrier N T₁ ∧ z₂ ∈ zhSimplexCarrier N T₂ := by
    intro N n π ℓ γ S₁ S₂ T₁ T₂ z₁ z₂ hz₁ hz₂ hEq hLe₁ hZero₁ hGe₂ hZero₂
    let evalL : (Fin n → ℝ) →ₗ[ℝ] ℝ := {
      toFun := pecsLinEval ℓ
      map_add' := fun x y => by
        dsimp only [pecsLinEval]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => by simp only [Pi.add_apply]; ring)
      map_smul' := fun r x => by
        dsimp only [pecsLinEval, RingHom.id_apply, smul_eq_mul]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    }
    let gL : (Fin N → ℝ) →ₗ[ℝ] ℝ := evalL.comp π
    have hz_decomp : ∀ {S : Finset (Fin N)} {z : Fin N → ℝ},
        z ∈ zhSimplexCarrier N S →
        z = ∑ v ∈ S, z v • (Pi.single v (1 : ℝ) : Fin N → ℝ) := by
      intro S z hz
      ext i
      rw [Finset.sum_apply]
      by_cases hi : i ∈ S
      · rw [Finset.sum_eq_single i]
        · simp
        · intro v _ hvi; simp [Pi.single_eq_of_ne hvi.symm]
        · intro hni; exact absurd hi hni
      · rw [hz.2.2 i hi, Finset.sum_eq_zero]
        intro v hv
        have hne : i ≠ v := fun h => hi (h ▸ hv)
        simp [Pi.single_eq_of_ne hne]
    have hSum1 : ∑ v ∈ S₁, z₁ v = 1 := by
      rw [← hz₁.2.1]
      exact Finset.sum_subset (Finset.subset_univ S₁) (fun v _ hv => hz₁.2.2 v hv)
    have hSum2 : ∑ v ∈ S₂, z₂ v = 1 := by
      rw [← hz₂.2.1]
      exact Finset.sum_subset (Finset.subset_univ S₂) (fun v _ hv => hz₂.2.2 v hv)
    have hg1 : gL z₁ = ∑ v ∈ S₁, z₁ v * gL (Pi.single v 1) := by
      conv_lhs => rw [hz_decomp hz₁]
      simp only [map_sum, map_smul, smul_eq_mul]
    have hg2 : gL z₂ = ∑ v ∈ S₂, z₂ v * gL (Pi.single v 1) := by
      conv_lhs => rw [hz_decomp hz₂]
      simp only [map_sum, map_smul, smul_eq_mul]
    have hId1 : ∑ v ∈ S₁, z₁ v * (γ - pecsLinEval ℓ (π (Pi.single v 1))) =
        γ - pecsLinEval ℓ (π z₁) := by
      calc ∑ v ∈ S₁, z₁ v * (γ - pecsLinEval ℓ (π (Pi.single v 1)))
          = (∑ v ∈ S₁, z₁ v) * γ - ∑ v ∈ S₁, z₁ v * gL (Pi.single v 1) := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl (fun v _ => by dsimp only [gL, evalL, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]; ring)
        _ = γ - pecsLinEval ℓ (π z₁) := by
              rw [hSum1, one_mul, ← hg1]; rfl
    have hId2 : ∑ v ∈ S₂, z₂ v * (pecsLinEval ℓ (π (Pi.single v 1)) - γ) =
        pecsLinEval ℓ (π z₂) - γ := by
      calc ∑ v ∈ S₂, z₂ v * (pecsLinEval ℓ (π (Pi.single v 1)) - γ)
          = (∑ v ∈ S₂, z₂ v * gL (Pi.single v 1)) - (∑ v ∈ S₂, z₂ v) * γ := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl (fun v _ => by dsimp only [gL, evalL, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]; ring)
        _ = pecsLinEval ℓ (π z₂) - γ := by
              rw [hSum2, one_mul, ← hg2]; rfl
    have hnn1 : ∀ v ∈ S₁, 0 ≤ z₁ v * (γ - pecsLinEval ℓ (π (Pi.single v 1))) :=
      fun v hv => mul_nonneg (hz₁.1 v) (sub_nonneg.mpr (hLe₁ v hv))
    have hnn2 : ∀ v ∈ S₂, 0 ≤ z₂ v * (pecsLinEval ℓ (π (Pi.single v 1)) - γ) :=
      fun v hv => mul_nonneg (hz₂.1 v) (sub_nonneg.mpr (hGe₂ v hv))
    have hEqEval : pecsLinEval ℓ (π z₁) = pecsLinEval ℓ (π z₂) := by rw [hEq]
    have hS1_nn := Finset.sum_nonneg hnn1
    have hS2_nn := Finset.sum_nonneg hnn2
    have h0_1 : ∑ v ∈ S₁, z₁ v * (γ - pecsLinEval ℓ (π (Pi.single v 1))) = 0 := by linarith
    have h0_2 : ∑ v ∈ S₂, z₂ v * (pecsLinEval ℓ (π (Pi.single v 1)) - γ) = 0 := by linarith
    have hz1_all := (Finset.sum_eq_zero_iff_of_nonneg hnn1).mp h0_1
    have hz2_all := (Finset.sum_eq_zero_iff_of_nonneg hnn2).mp h0_2
    refine ⟨⟨hz₁.1, hz₁.2.1, fun i hi => ?_⟩, ⟨hz₂.1, hz₂.2.1, fun i hi => ?_⟩⟩
    · by_cases his : i ∈ S₁
      · rcases mul_eq_zero.mp (hz1_all i his) with hzi | hsub
        · exact hzi
        · exfalso; exact hi (hZero₁ i his (by linarith))
      · exact hz₁.2.2 i his
    · by_cases his : i ∈ S₂
      · rcases mul_eq_zero.mp (hz2_all i his) with hzi | hsub
        · exact hzi
        · exfalso; exact hi (hZero₂ i his (by linarith))
      · exact hz₂.2.2 i his

  
  
  
  have hPrismSep :
      ∀ {N n : ℕ} (π : (Fin N → ℝ) →ₗ[ℝ] (Fin n → ℝ))
        (B₀ B₁ B₂ T₀ T₁ T₂ : Fin N) (posPar : Bool)
        (φ₁ φ₂ : Fin n → ℝ),
        pecsLinEval φ₁ (π (Pi.single B₀ 1)) = 0 →
        pecsLinEval φ₁ (π (Pi.single B₁ 1)) = 0 →
        0 < pecsLinEval φ₁ (π (Pi.single B₂ 1)) →
        pecsLinEval φ₁ (π (Pi.single T₀ 1)) < 0 →
        pecsLinEval φ₁ (π (Pi.single T₁ 1)) < 0 →
        pecsLinEval φ₁ (π (Pi.single T₂ 1)) = 0 →
        pecsLinEval φ₂ (π (Pi.single B₀ 1)) = 0 →
        0 < pecsLinEval φ₂ (π (Pi.single B₁ 1)) →
        0 < pecsLinEval φ₂ (π (Pi.single B₂ 1)) →
        pecsLinEval φ₂ (π (Pi.single T₀ 1)) < 0 →
        pecsLinEval φ₂ (π (Pi.single T₁ 1)) = 0 →
        pecsLinEval φ₂ (π (Pi.single T₂ 1)) = 0 →
        ∀ t'₁ ∈ kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar,
        ∀ t'₂ ∈ kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar,
        ∀ z₁ ∈ zhSimplexCarrier N (zhTetFinset t'₁),
        ∀ z₂ ∈ zhSimplexCarrier N (zhTetFinset t'₂),
          π z₁ = π z₂ →
          ∃ t_star ∈ kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar,
            z₁ ∈ zhSimplexCarrier N (zhTetFinset t_star) ∧
            z₂ ∈ zhSimplexCarrier N (zhTetFinset t_star) := by
    intro N n π B₀ B₁ B₂ T₀ T₁ T₂ posPar φ₁ φ₂
      h1_B0 h1_B1 h1_B2 h1_T0 h1_T1 h1_T2
      h2_B0 h2_B1 _h2_B2 h2_T0 h2_T1 h2_T2
      t'₁ ht'₁ t'₂ ht'₂ z₁ hz₁ z₂ hz₂ hEq
    let τ₁ := kstOrientFix (B₀, B₁, B₂, T₂) posPar
    let τ₂ := kstOrientFix (B₀, B₁, T₂, T₁) posPar
    let τ₃ := kstOrientFix (B₀, T₀, T₁, T₂) posPar
    have h123 : ∀ {S₂ : Finset (Fin N)} {w₁ w₂ : Fin N → ℝ},
        (∀ v ∈ S₂, v = B₀ ∨ v = B₁ ∨ v = T₀ ∨ v = T₁ ∨ v = T₂) →
        w₁ ∈ zhSimplexCarrier N (zhTetFinset τ₁) →
        w₂ ∈ zhSimplexCarrier N S₂ →
        π w₁ = π w₂ →
        w₁ ∈ zhSimplexCarrier N (zhTetFinset τ₂) ∧
        w₂ ∈ zhSimplexCarrier N (zhTetFinset τ₂) := by
      intro S₂ w₁ w₂ hS2 hw₁ hw₂ hwEq
      refine hSepZero π (-φ₁) 0 (zhTetFinset τ₁) S₂
        (zhTetFinset τ₂) (zhTetFinset τ₂) w₁ w₂ hw₁ hw₂ hwEq ?_ ?_ ?_ ?_
      · intro v hv
        simp only [τ₁, hOrientMem] at hv
        rw [hLinNegLeft]
        rcases hv with rfl | rfl | rfl | rfl <;> linarith
      · intro v hv hv0
        simp only [τ₁, hOrientMem] at hv
        rw [hLinNegLeft] at hv0
        simp only [τ₂, hOrientMem]
        rcases hv with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exfalso; linarith
        · exact Or.inr (Or.inr (Or.inl rfl))
      · intro v hv
        rw [hLinNegLeft]
        rcases hS2 v hv with rfl | rfl | rfl | rfl | rfl <;> linarith
      · intro v hv hv0
        rw [hLinNegLeft] at hv0
        simp only [τ₂, hOrientMem]
        rcases hS2 v hv with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exfalso; linarith
        · exfalso; linarith
        · exact Or.inr (Or.inr (Or.inl rfl))
    have h23 : ∀ {w₁ w₂ : Fin N → ℝ},
        w₁ ∈ zhSimplexCarrier N (zhTetFinset τ₂) →
        w₂ ∈ zhSimplexCarrier N (zhTetFinset τ₃) →
        π w₁ = π w₂ →
        w₁ ∈ zhSimplexCarrier N (zhTetFinset τ₃) ∧
        w₂ ∈ zhSimplexCarrier N (zhTetFinset τ₃) := by
      intro w₁ w₂ hw₁ hw₂ hwEq
      refine hSepZero π (-φ₂) 0 (zhTetFinset τ₂) (zhTetFinset τ₃)
        (zhTetFinset τ₃) (zhTetFinset τ₃) w₁ w₂ hw₁ hw₂ hwEq ?_ ?_ ?_ ?_
      · intro v hv
        simp only [τ₂, hOrientMem] at hv
        rw [hLinNegLeft]
        rcases hv with rfl | rfl | rfl | rfl <;> linarith
      · intro v hv hv0
        simp only [τ₂, hOrientMem] at hv
        rw [hLinNegLeft] at hv0
        simp only [τ₃, hOrientMem]
        rcases hv with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exfalso; linarith
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inr (Or.inl rfl))
      · intro v hv
        simp only [τ₃, hOrientMem] at hv
        rw [hLinNegLeft]
        rcases hv with rfl | rfl | rfl | rfl <;> linarith
      · intro v hv hv0
        simp only [τ₃, hOrientMem] at hv ⊢
        rw [hLinNegLeft] at hv0
        rcases hv with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exfalso; linarith
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
    have hSub2 : ∀ v ∈ zhTetFinset τ₂, v = B₀ ∨ v = B₁ ∨ v = T₀ ∨ v = T₁ ∨ v = T₂ := by
      intro v hv
      simp only [τ₂, hOrientMem] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> tauto
    have hSub3 : ∀ v ∈ zhTetFinset τ₃, v = B₀ ∨ v = B₁ ∨ v = T₀ ∨ v = T₁ ∨ v = T₂ := by
      intro v hv
      simp only [τ₃, hOrientMem] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> tauto
    simp only [kstPrism3, List.mem_cons, List.not_mem_nil, or_false] at ht'₁ ht'₂
    rcases ht'₁ with rfl | rfl | rfl <;> rcases ht'₂ with rfl | rfl | rfl
    · exact ⟨τ₁, by simp [kstPrism3, τ₁], hz₁, hz₂⟩
    · exact ⟨τ₂, by simp [kstPrism3, τ₂], h123 hSub2 hz₁ hz₂ hEq⟩
    · exact ⟨τ₂, by simp [kstPrism3, τ₂], h123 hSub3 hz₁ hz₂ hEq⟩
    · exact ⟨τ₂, by simp [kstPrism3, τ₂], (h123 hSub2 hz₂ hz₁ hEq.symm).symm⟩
    · exact ⟨τ₂, by simp [kstPrism3, τ₂], hz₁, hz₂⟩
    · exact ⟨τ₃, by simp [kstPrism3, τ₃], h23 hz₁ hz₂ hEq⟩
    · exact ⟨τ₂, by simp [kstPrism3, τ₂], (h123 hSub3 hz₂ hz₁ hEq.symm).symm⟩
    · exact ⟨τ₃, by simp [kstPrism3, τ₃], (h23 hz₂ hz₁ hEq.symm).symm⟩
    · exact ⟨τ₃, by simp [kstPrism3, τ₃], hz₁, hz₂⟩

  
  
  
  have hCapSep :
      ∀ {N n : ℕ} (π : (Fin N → ℝ) →ₗ[ℝ] (Fin n → ℝ))
        (p₀ p₁ q₀ q₁ : Fin n)
        (w00 w01 w10 w11 op₀ op₁ : Fin N) (posPar : Bool)
        (μ00 lam00 μ01 lam01 μ10 lam10 μ11 lam11 : ℝ),
        ({p₀, p₁, q₀, q₁} : Finset (Fin n)).card = 4 →
        0 < μ00 → 0 < lam00 → 0 < μ01 → 0 < lam01 →
        0 < μ10 → 0 < lam10 → 0 < μ11 → 0 < lam11 →
        π (Pi.single op₀ 1) = Pi.single p₀ (1 : ℝ) →
        π (Pi.single op₁ 1) = Pi.single p₁ (1 : ℝ) →
        π (Pi.single w00 1) = μ00 • Pi.single p₀ (1 : ℝ) + lam00 • Pi.single q₀ (1 : ℝ) →
        π (Pi.single w01 1) = μ01 • Pi.single p₀ (1 : ℝ) + lam01 • Pi.single q₁ (1 : ℝ) →
        π (Pi.single w10 1) = μ10 • Pi.single p₁ (1 : ℝ) + lam10 • Pi.single q₀ (1 : ℝ) →
        π (Pi.single w11 1) = μ11 • Pi.single p₁ (1 : ℝ) + lam11 • Pi.single q₁ (1 : ℝ) →
        ∀ t'₁ ∈ kstPrism3 (w00, w01, op₀) (w10, w11, op₁) posPar,
        ∀ t'₂ ∈ kstPrism3 (w00, w01, op₀) (w10, w11, op₁) posPar,
        ∀ z₁ ∈ zhSimplexCarrier N (zhTetFinset t'₁),
        ∀ z₂ ∈ zhSimplexCarrier N (zhTetFinset t'₂),
          π z₁ = π z₂ →
          ∃ t_star ∈ kstPrism3 (w00, w01, op₀) (w10, w11, op₁) posPar,
            z₁ ∈ zhSimplexCarrier N (zhTetFinset t_star) ∧
            z₂ ∈ zhSimplexCarrier N (zhTetFinset t_star) := by
    intro N n π p₀ p₁ q₀ q₁ w00 w01 w10 w11 op₀ op₁ posPar
      μ00 lam00 μ01 lam01 μ10 lam10 μ11 lam11 hCard
      hμ00 hlam00 hμ01 hlam01 _hμ10 hlam10 _hμ11 hlam11
      hop0 hop1 hw00 hw01 hw10 hw11
    obtain ⟨hne_p01, hne_q01, hne_p0q0, hne_p0q1, hne_p1q0, hne_p1q1⟩ := hFourNe hCard
    let φ₁ : Fin n → ℝ :=
      (lam00 * lam01) • Pi.single p₀ (1 : ℝ) +
      (-(μ00 * lam01)) • Pi.single q₀ (1 : ℝ) +
      (-(lam00 * μ01)) • Pi.single q₁ (1 : ℝ)
    let φ₂ : Fin n → ℝ :=
      lam00 • Pi.single p₀ (1 : ℝ) + (-μ00) • Pi.single q₀ (1 : ℝ)
    have hφ1_p0 : φ₁ p₀ = lam00 * lam01 := by
      simp [φ₁, Pi.single_eq_same, Pi.single_eq_of_ne hne_p0q0, Pi.single_eq_of_ne hne_p0q1]
    have hφ1_p1 : φ₁ p₁ = 0 := by
      simp [φ₁, Pi.single_eq_of_ne hne_p01.symm, Pi.single_eq_of_ne hne_p1q0,
        Pi.single_eq_of_ne hne_p1q1]
    have hφ1_q0 : φ₁ q₀ = -(μ00 * lam01) := by
      simp [φ₁, Pi.single_eq_of_ne hne_p0q0.symm, Pi.single_eq_same, Pi.single_eq_of_ne hne_q01]
    have hφ1_q1 : φ₁ q₁ = -(lam00 * μ01) := by
      simp [φ₁, Pi.single_eq_of_ne hne_p0q1.symm, Pi.single_eq_of_ne hne_q01.symm,
        Pi.single_eq_same]
    have hφ2_p0 : φ₂ p₀ = lam00 := by
      simp [φ₂, Pi.single_eq_same, Pi.single_eq_of_ne hne_p0q0]
    have hφ2_p1 : φ₂ p₁ = 0 := by
      simp [φ₂, Pi.single_eq_of_ne hne_p01.symm, Pi.single_eq_of_ne hne_p1q0]
    have hφ2_q0 : φ₂ q₀ = -μ00 := by
      simp [φ₂, Pi.single_eq_of_ne hne_p0q0.symm, Pi.single_eq_same]
    have hφ2_q1 : φ₂ q₁ = 0 := by
      simp [φ₂, Pi.single_eq_of_ne hne_p0q1.symm, Pi.single_eq_of_ne hne_q01.symm]
    refine hPrismSep π w00 w01 op₀ w10 w11 op₁ posPar φ₁ φ₂
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hw00, hLinAddSmul, hLinSingle, hLinSingle, hφ1_p0, hφ1_q0]; ring
    · rw [hw01, hLinAddSmul, hLinSingle, hLinSingle, hφ1_p0, hφ1_q1]; ring
    · rw [hop0, hLinSingle, hφ1_p0]; positivity
    · rw [hw10, hLinAddSmul, hLinSingle, hLinSingle, hφ1_p1, hφ1_q0]
      have hp : 0 < lam10 * μ00 * lam01 := by positivity
      linarith
    · rw [hw11, hLinAddSmul, hLinSingle, hLinSingle, hφ1_p1, hφ1_q1]
      have hp : 0 < lam11 * lam00 * μ01 := by positivity
      linarith
    · rw [hop1, hLinSingle, hφ1_p1]
    · rw [hw00, hLinAddSmul, hLinSingle, hLinSingle, hφ2_p0, hφ2_q0]; ring
    · rw [hw01, hLinAddSmul, hLinSingle, hLinSingle, hφ2_p0, hφ2_q1]
      have hp : 0 < μ01 * lam00 := by positivity
      linarith
    · rw [hop0, hLinSingle, hφ2_p0]; exact hlam00
    · rw [hw10, hLinAddSmul, hLinSingle, hLinSingle, hφ2_p1, hφ2_q0]
      have hp : 0 < lam10 * μ00 := by positivity
      linarith
    · rw [hw11, hLinAddSmul, hLinSingle, hLinSingle, hφ2_p1, hφ2_q1]; ring
    · rw [hop1, hLinSingle, hφ2_p1]

  
  
  
  have hCollarSep :
      ∀ {N n : ℕ} (π : (Fin N → ℝ) →ₗ[ℝ] (Fin n → ℝ))
        (u : Fin n → ℝ) (c_lo c_hi : ℝ) (a₀ a₁ b₀ b₁ : Fin n)
        (w00_0 w01_0 w10_0 w11_0 w00_1 w01_1 w10_1 w11_1 : Fin N)
        (posPar : Bool),
        c_lo < c_hi →
        ({a₀, a₁, b₀, b₁} : Finset (Fin n)).card = 4 →
        u a₀ < c_lo → u a₁ < c_lo →
        c_hi < u b₀ → c_hi < u b₁ →
        π (Pi.single w00_0 1) = ((u b₀ - c_lo) / (u b₀ - u a₀)) • Pi.single a₀ (1 : ℝ) +
          ((c_lo - u a₀) / (u b₀ - u a₀)) • Pi.single b₀ (1 : ℝ) →
        π (Pi.single w01_0 1) = ((u b₁ - c_lo) / (u b₁ - u a₀)) • Pi.single a₀ (1 : ℝ) +
          ((c_lo - u a₀) / (u b₁ - u a₀)) • Pi.single b₁ (1 : ℝ) →
        π (Pi.single w10_0 1) = ((u b₀ - c_lo) / (u b₀ - u a₁)) • Pi.single a₁ (1 : ℝ) +
          ((c_lo - u a₁) / (u b₀ - u a₁)) • Pi.single b₀ (1 : ℝ) →
        π (Pi.single w11_0 1) = ((u b₁ - c_lo) / (u b₁ - u a₁)) • Pi.single a₁ (1 : ℝ) +
          ((c_lo - u a₁) / (u b₁ - u a₁)) • Pi.single b₁ (1 : ℝ) →
        π (Pi.single w00_1 1) = ((u b₀ - c_hi) / (u b₀ - u a₀)) • Pi.single a₀ (1 : ℝ) +
          ((c_hi - u a₀) / (u b₀ - u a₀)) • Pi.single b₀ (1 : ℝ) →
        π (Pi.single w01_1 1) = ((u b₁ - c_hi) / (u b₁ - u a₀)) • Pi.single a₀ (1 : ℝ) +
          ((c_hi - u a₀) / (u b₁ - u a₀)) • Pi.single b₁ (1 : ℝ) →
        π (Pi.single w10_1 1) = ((u b₀ - c_hi) / (u b₀ - u a₁)) • Pi.single a₁ (1 : ℝ) +
          ((c_hi - u a₁) / (u b₀ - u a₁)) • Pi.single b₀ (1 : ℝ) →
        π (Pi.single w11_1 1) = ((u b₁ - c_hi) / (u b₁ - u a₁)) • Pi.single a₁ (1 : ℝ) +
          ((c_hi - u a₁) / (u b₁ - u a₁)) • Pi.single b₁ (1 : ℝ) →
        let T1 := kstPrism3 (w00_0, w01_0, w11_0) (w00_1, w01_1, w11_1) posPar
        let T2 := kstPrism3 (w00_0, w10_0, w11_0) (w00_1, w10_1, w11_1) (!posPar)
        ∀ t'₁ ∈ T1 ++ T2,
        ∀ t'₂ ∈ T1 ++ T2,
        ∀ z₁ ∈ zhSimplexCarrier N (zhTetFinset t'₁),
        ∀ z₂ ∈ zhSimplexCarrier N (zhTetFinset t'₂),
          π z₁ = π z₂ →
          ∃ t_star ∈ T1 ++ T2,
            z₁ ∈ zhSimplexCarrier N (zhTetFinset t_star) ∧
            z₂ ∈ zhSimplexCarrier N (zhTetFinset t_star) := by
    intro N n π u c_lo c_hi a₀ a₁ b₀ b₁
      w00_0 w01_0 w10_0 w11_0 w00_1 w01_1 w10_1 w11_1 posPar
      hlo_hi hCard hua0 hua1 hub0 hub1
      hw00_0 hw01_0 hw10_0 hw11_0 hw00_1 hw01_1 hw10_1 hw11_1
      T1 T2 t'₁ ht'₁ t'₂ ht'₂ z₁ hz₁ z₂ hz₂ hEq
    obtain ⟨hne_a01, hne_b01, hne_a0b0, hne_a0b1, hne_a1b0, hne_a1b1⟩ := hFourNe hCard
    let ε : ℝ := c_hi - c_lo
    let α₀ : ℝ := c_lo - u a₀
    let α₁ : ℝ := c_lo - u a₁
    let β'₀ : ℝ := u b₀ - c_hi
    let β'₁ : ℝ := u b₁ - c_hi
    let α'₀ : ℝ := α₀ + ε
    let α'₁ : ℝ := α₁ + ε
    let β₀ : ℝ := β'₀ + ε
    let β₁ : ℝ := β'₁ + ε
    let D00 : ℝ := α₀ + β'₀ + ε
    let D01 : ℝ := α₀ + β'₁ + ε
    let D10 : ℝ := α₁ + β'₀ + ε
    let D11 : ℝ := α₁ + β'₁ + ε
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hα₀ : 0 < α₀ := by dsimp [α₀]; linarith
    have hα₁ : 0 < α₁ := by dsimp [α₁]; linarith
    have hβ'₀ : 0 < β'₀ := by dsimp [β'₀]; linarith
    have hβ'₁ : 0 < β'₁ := by dsimp [β'₁]; linarith
    have hα'₀ : 0 < α'₀ := by dsimp [α'₀]; linarith
    have hα'₁ : 0 < α'₁ := by dsimp [α'₁]; linarith
    have hβ₀ : 0 < β₀ := by dsimp [β₀]; linarith
    have hβ₁ : 0 < β₁ := by dsimp [β₁]; linarith
    have hD00 : 0 < D00 := by dsimp [D00]; linarith
    have hD01 : 0 < D01 := by dsimp [D01]; linarith
    have hD10 : 0 < D10 := by dsimp [D10]; linarith
    have hD11 : 0 < D11 := by dsimp [D11]; linarith
    have hD00_ne : D00 ≠ 0 := ne_of_gt hD00
    have hD01_ne : D01 ≠ 0 := ne_of_gt hD01
    have hD10_ne : D10 ≠ 0 := ne_of_gt hD10
    have hD11_ne : D11 ≠ 0 := ne_of_gt hD11
    have h_ub0_lo : u b₀ - c_lo = β₀ := by dsimp [β₀, β'₀, ε]; ring
    have h_ub1_lo : u b₁ - c_lo = β₁ := by dsimp [β₁, β'₁, ε]; ring
    have h_ca0_hi : c_hi - u a₀ = α'₀ := by dsimp [α'₀, α₀, ε]; ring
    have h_ca1_hi : c_hi - u a₁ = α'₁ := by dsimp [α'₁, α₁, ε]; ring
    have h_D00 : u b₀ - u a₀ = D00 := by dsimp [D00, α₀, β'₀, ε]; ring
    have h_D01 : u b₁ - u a₀ = D01 := by dsimp [D01, α₀, β'₁, ε]; ring
    have h_D10 : u b₀ - u a₁ = D10 := by dsimp [D10, α₁, β'₀, ε]; ring
    have h_D11 : u b₁ - u a₁ = D11 := by dsimp [D11, α₁, β'₁, ε]; ring
    change π (Pi.single w00_0 1) = ((u b₀ - c_lo) / (u b₀ - u a₀)) • Pi.single a₀ 1 +
      (α₀ / (u b₀ - u a₀)) • Pi.single b₀ 1 at hw00_0
    change π (Pi.single w01_0 1) = ((u b₁ - c_lo) / (u b₁ - u a₀)) • Pi.single a₀ 1 +
      (α₀ / (u b₁ - u a₀)) • Pi.single b₁ 1 at hw01_0
    change π (Pi.single w10_0 1) = ((u b₀ - c_lo) / (u b₀ - u a₁)) • Pi.single a₁ 1 +
      (α₁ / (u b₀ - u a₁)) • Pi.single b₀ 1 at hw10_0
    change π (Pi.single w11_0 1) = ((u b₁ - c_lo) / (u b₁ - u a₁)) • Pi.single a₁ 1 +
      (α₁ / (u b₁ - u a₁)) • Pi.single b₁ 1 at hw11_0
    change π (Pi.single w00_1 1) = (β'₀ / (u b₀ - u a₀)) • Pi.single a₀ 1 +
      ((c_hi - u a₀) / (u b₀ - u a₀)) • Pi.single b₀ 1 at hw00_1
    change π (Pi.single w01_1 1) = (β'₁ / (u b₁ - u a₀)) • Pi.single a₀ 1 +
      ((c_hi - u a₀) / (u b₁ - u a₀)) • Pi.single b₁ 1 at hw01_1
    change π (Pi.single w10_1 1) = (β'₀ / (u b₀ - u a₁)) • Pi.single a₁ 1 +
      ((c_hi - u a₁) / (u b₀ - u a₁)) • Pi.single b₀ 1 at hw10_1
    change π (Pi.single w11_1 1) = (β'₁ / (u b₁ - u a₁)) • Pi.single a₁ 1 +
      ((c_hi - u a₁) / (u b₁ - u a₁)) • Pi.single b₁ 1 at hw11_1
    rw [h_ub0_lo, h_D00] at hw00_0
    rw [h_ub1_lo, h_D01] at hw01_0
    rw [h_ub0_lo, h_D10] at hw10_0
    rw [h_ub1_lo, h_D11] at hw11_0
    rw [h_ca0_hi, h_D00] at hw00_1
    rw [h_ca0_hi, h_D01] at hw01_1
    rw [h_ca1_hi, h_D10] at hw10_1
    rw [h_ca1_hi, h_D11] at hw11_1
    let L₁ : Fin n → ℝ := α₀ • Pi.single a₀ (1 : ℝ) + (-β₀) • Pi.single b₀ (1 : ℝ)
    let L₂ : Fin n → ℝ := α'₁ • Pi.single a₁ (1 : ℝ) + (-β'₁) • Pi.single b₁ (1 : ℝ)
    have hL1_a0 : L₁ a₀ = α₀ := by simp [L₁, Pi.single_eq_same, Pi.single_eq_of_ne hne_a0b0]
    have hL1_a1 : L₁ a₁ = 0 := by
      simp [L₁, Pi.single_eq_of_ne hne_a01.symm, Pi.single_eq_of_ne hne_a1b0]
    have hL1_b0 : L₁ b₀ = -β₀ := by
      simp [L₁, Pi.single_eq_of_ne hne_a0b0.symm, Pi.single_eq_same]
    have hL1_b1 : L₁ b₁ = 0 := by
      simp [L₁, Pi.single_eq_of_ne hne_a0b1.symm, Pi.single_eq_of_ne hne_b01.symm]
    have hL2_a0 : L₂ a₀ = 0 := by simp [L₂, Pi.single_eq_of_ne hne_a01, Pi.single_eq_of_ne hne_a0b1]
    have hL2_a1 : L₂ a₁ = α'₁ := by simp [L₂, Pi.single_eq_same, Pi.single_eq_of_ne hne_a1b1]
    have hL2_b0 : L₂ b₀ = 0 := by
      simp [L₂, Pi.single_eq_of_ne hne_a1b0.symm, Pi.single_eq_of_ne hne_b01]
    have hL2_b1 : L₂ b₁ = -β'₁ := by
      simp [L₂, Pi.single_eq_of_ne hne_a1b1.symm, Pi.single_eq_same]
    
    have gL1_00_0 : pecsLinEval L₁ (π (Pi.single w00_0 1)) = 0 := by
      rw [hw00_0, hLinAddSmul, hLinSingle, hLinSingle, hL1_a0, hL1_b0]; ring
    have gL1_01_0 : pecsLinEval L₁ (π (Pi.single w01_0 1)) = α₀ * β₁ / D01 := by
      rw [hw01_0, hLinAddSmul, hLinSingle, hLinSingle, hL1_a0, hL1_b1]; ring
    have gL1_10_0 : pecsLinEval L₁ (π (Pi.single w10_0 1)) = -(α₁ * β₀ / D10) := by
      rw [hw10_0, hLinAddSmul, hLinSingle, hLinSingle, hL1_a1, hL1_b0]; ring
    have gL1_11_0 : pecsLinEval L₁ (π (Pi.single w11_0 1)) = 0 := by
      rw [hw11_0, hLinAddSmul, hLinSingle, hLinSingle, hL1_a1, hL1_b1]; ring
    have gL1_00_1 : pecsLinEval L₁ (π (Pi.single w00_1 1)) = -ε := by
      rw [hw00_1, hLinAddSmul, hLinSingle, hLinSingle, hL1_a0, hL1_b0]
      field_simp [hD00_ne]
      dsimp only [α'₀, β₀, D00]; ring
    have gL1_01_1 : pecsLinEval L₁ (π (Pi.single w01_1 1)) = α₀ * β'₁ / D01 := by
      rw [hw01_1, hLinAddSmul, hLinSingle, hLinSingle, hL1_a0, hL1_b1]; ring
    have gL1_10_1 : pecsLinEval L₁ (π (Pi.single w10_1 1)) = -(α'₁ * β₀ / D10) := by
      rw [hw10_1, hLinAddSmul, hLinSingle, hLinSingle, hL1_a1, hL1_b0]; ring
    have gL1_11_1 : pecsLinEval L₁ (π (Pi.single w11_1 1)) = 0 := by
      rw [hw11_1, hLinAddSmul, hLinSingle, hLinSingle, hL1_a1, hL1_b1]; ring
    
    have gL2_00_0 : pecsLinEval L₂ (π (Pi.single w00_0 1)) = 0 := by
      rw [hw00_0, hLinAddSmul, hLinSingle, hLinSingle, hL2_a0, hL2_b0]; ring
    have gL2_01_0 : pecsLinEval L₂ (π (Pi.single w01_0 1)) = -(α₀ * β'₁ / D01) := by
      rw [hw01_0, hLinAddSmul, hLinSingle, hLinSingle, hL2_a0, hL2_b1]; ring
    have gL2_10_0 : pecsLinEval L₂ (π (Pi.single w10_0 1)) = α'₁ * β₀ / D10 := by
      rw [hw10_0, hLinAddSmul, hLinSingle, hLinSingle, hL2_a1, hL2_b0]; ring
    have gL2_11_0 : pecsLinEval L₂ (π (Pi.single w11_0 1)) = ε := by
      rw [hw11_0, hLinAddSmul, hLinSingle, hLinSingle, hL2_a1, hL2_b1]
      field_simp [hD11_ne]
      dsimp only [α'₁, β₁, D11]; ring
    have gL2_00_1 : pecsLinEval L₂ (π (Pi.single w00_1 1)) = 0 := by
      rw [hw00_1, hLinAddSmul, hLinSingle, hLinSingle, hL2_a0, hL2_b0]; ring
    have gL2_01_1 : pecsLinEval L₂ (π (Pi.single w01_1 1)) = -(α'₀ * β'₁ / D01) := by
      rw [hw01_1, hLinAddSmul, hLinSingle, hLinSingle, hL2_a0, hL2_b1]; ring
    have gL2_10_1 : pecsLinEval L₂ (π (Pi.single w10_1 1)) = α'₁ * β'₀ / D10 := by
      rw [hw10_1, hLinAddSmul, hLinSingle, hLinSingle, hL2_a1, hL2_b0]; ring
    have gL2_11_1 : pecsLinEval L₂ (π (Pi.single w11_1 1)) = 0 := by
      rw [hw11_1, hLinAddSmul, hLinSingle, hLinSingle, hL2_a1, hL2_b1]; ring
    
    have hCross12 : ∀ {q₁ q₂ : Fin N × Fin N × Fin N × Fin N} {w₁ w₂ : Fin N → ℝ},
        q₁ ∈ T1 → q₂ ∈ T2 →
        w₁ ∈ zhSimplexCarrier N (zhTetFinset q₁) →
        w₂ ∈ zhSimplexCarrier N (zhTetFinset q₂) →
        π w₁ = π w₂ →
        ∃ t_star ∈ T1 ++ T2,
          w₁ ∈ zhSimplexCarrier N (zhTetFinset t_star) ∧
          w₂ ∈ zhSimplexCarrier N (zhTetFinset t_star) := by
      intro q₁ q₂ w₁ w₂ hq₁ hq₂ hw₁ hw₂ hwEq
      have hSubT2 : ∀ v ∈ zhTetFinset q₂,
          v = w00_0 ∨ v = w10_0 ∨ v = w11_0 ∨ v = w00_1 ∨ v = w10_1 ∨ v = w11_1 := by
        intro v hv
        simp only [T2, kstPrism3, List.mem_cons, List.not_mem_nil, or_false] at hq₂
        rcases hq₂ with rfl | rfl | rfl <;>
          simp only [hOrientMem] at hv <;>
          rcases hv with rfl | rfl | rfl | rfl <;> tauto
      let sec1 := kstOrientFix (w00_0, w01_0, w11_0, w11_1) posPar
      let sec2 := kstOrientFix (w00_0, w01_0, w11_1, w01_1) posPar
      let sec3 := kstOrientFix (w00_0, w00_1, w01_1, w11_1) posPar
      have hSec12 : ∀ {S₁ : Finset (Fin N)},
          (∀ v ∈ S₁, v = w00_0 ∨ v = w01_0 ∨ v = w01_1 ∨ v = w11_0 ∨ v = w11_1) →
          w₁ ∈ zhSimplexCarrier N S₁ →
          w₁ ∈ zhSimplexCarrier N (zhTetFinset sec1) ∧
          w₂ ∈ zhSimplexCarrier N (zhTetFinset sec1) := by
        intro S₁ hS1 hw1_S1
        refine hSepZero π (-L₁) 0 S₁ (zhTetFinset q₂)
          (zhTetFinset sec1) (zhTetFinset sec1) w₁ w₂ hw1_S1 hw₂ hwEq ?_ ?_ ?_ ?_
        · intro v hv
          rw [hLinNegLeft]
          have hp1 : 0 < α₀ * β₁ / D01 := by positivity
          have hp2 : 0 < α₀ * β'₁ / D01 := by positivity
          rcases hS1 v hv with rfl | rfl | rfl | rfl | rfl <;>
            simp only [gL1_00_0, gL1_01_0, gL1_01_1, gL1_11_0, gL1_11_1] <;> linarith
        · intro v hv hv0
          rw [hLinNegLeft] at hv0
          have hp1 : 0 < α₀ * β₁ / D01 := by positivity
          have hp2 : 0 < α₀ * β'₁ / D01 := by positivity
          simp only [sec1, hOrientMem]
          rcases hS1 v hv with rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exfalso; rw [gL1_01_0] at hv0; linarith
          · exfalso; rw [gL1_01_1] at hv0; linarith
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
        · intro v hv
          rw [hLinNegLeft]
          have hp1 : 0 < α₁ * β₀ / D10 := by positivity
          have hp2 : 0 < α'₁ * β₀ / D10 := by positivity
          rcases hSubT2 v hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp only [gL1_00_0, gL1_10_0, gL1_11_0, gL1_00_1, gL1_10_1, gL1_11_1] <;> linarith
        · intro v hv hv0
          rw [hLinNegLeft] at hv0
          have hp1 : 0 < α₁ * β₀ / D10 := by positivity
          have hp2 : 0 < α'₁ * β₀ / D10 := by positivity
          simp only [sec1, hOrientMem]
          rcases hSubT2 v hv with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exfalso; rw [gL1_10_0] at hv0; linarith
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exfalso; rw [gL1_00_1] at hv0; linarith
          · exfalso; rw [gL1_10_1] at hv0; linarith
          · exact Or.inr (Or.inr (Or.inr rfl))
      simp only [T1, kstPrism3, List.mem_cons, List.not_mem_nil, or_false] at hq₁
      rcases hq₁ with rfl | rfl | rfl
      · refine ⟨sec1, List.mem_append_left _ (by simp [T1, kstPrism3, sec1]), hSec12 ?_ hw₁⟩
        intro v hv
        simp only [hOrientMem] at hv
        rcases hv with rfl | rfl | rfl | rfl <;> tauto
      · refine ⟨sec1, List.mem_append_left _ (by simp [T1, kstPrism3, sec1]), hSec12 ?_ hw₁⟩
        intro v hv
        simp only [hOrientMem] at hv
        rcases hv with rfl | rfl | rfl | rfl <;> tauto
      · refine ⟨sec3, List.mem_append_left _ (by simp [T1, kstPrism3, sec3]), ?_⟩
        refine hSepZero π L₂ 0 (zhTetFinset sec3) (zhTetFinset q₂)
          (zhTetFinset sec3) (zhTetFinset sec3) w₁ w₂ hw₁ hw₂ hwEq ?_ ?_ ?_ ?_
        · intro v hv
          simp only [sec3, hOrientMem] at hv
          have hp : 0 < α'₀ * β'₁ / D01 := by positivity
          rcases hv with rfl | rfl | rfl | rfl <;>
            simp only [gL2_00_0, gL2_00_1, gL2_01_1, gL2_11_1] <;> linarith
        · intro v hv _hv0
          exact hv
        · intro v hv
          have hp1 : 0 < α'₁ * β₀ / D10 := by positivity
          have hp2 : 0 < α'₁ * β'₀ / D10 := by positivity
          rcases hSubT2 v hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp only [gL2_00_0, gL2_10_0, gL2_11_0, gL2_00_1, gL2_10_1, gL2_11_1] <;> linarith
        · intro v hv hv0
          have hp1 : 0 < α'₁ * β₀ / D10 := by positivity
          have hp2 : 0 < α'₁ * β'₀ / D10 := by positivity
          simp only [sec3, hOrientMem]
          rcases hSubT2 v hv with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exfalso; rw [gL2_10_0] at hv0; linarith
          · exfalso; rw [gL2_11_0] at hv0; linarith
          · exact Or.inr (Or.inl rfl)
          · exfalso; rw [gL2_10_1] at hv0; linarith
          · exact Or.inr (Or.inr (Or.inr rfl))
    
    rcases List.mem_append.mp ht'₁ with h1_T1 | h1_T2 <;>
      rcases List.mem_append.mp ht'₂ with h2_T1 | h2_T2
    · 
      let F₁ : Fin n → ℝ := β'₁ • L₁ + β₁ • L₂
      let F₂ : Fin n → ℝ := α'₀ • L₁ + α₀ • L₂
      obtain ⟨t_star, ht_star, hz1_s, hz2_s⟩ :=
        hPrismSep π w00_0 w01_0 w11_0 w00_1 w01_1 w11_1 posPar F₁ F₂
          (by rw [hLinCombLeft, gL1_00_0, gL2_00_0]; ring)
          (by rw [hLinCombLeft, gL1_01_0, gL2_01_0]; ring)
          (by rw [hLinCombLeft, gL1_11_0, gL2_11_0]; ring_nf; positivity)
          (by rw [hLinCombLeft, gL1_00_1, gL2_00_1]; have hp := mul_pos hβ'₁ hε; linarith)
          (by
            have hval : pecsLinEval F₁ (π (Pi.single w01_1 1)) = -(β'₁ * ε) := by
              rw [hLinCombLeft, gL1_01_1, gL2_01_1]
              field_simp [hD01_ne]
              dsimp only [α'₀, β₁, D01]; ring
            rw [hval]; have hp := mul_pos hβ'₁ hε; linarith)
          (by rw [hLinCombLeft, gL1_11_1, gL2_11_1]; ring)
          (by rw [hLinCombLeft, gL1_00_0, gL2_00_0]; ring)
          (by
            have hval : pecsLinEval F₂ (π (Pi.single w01_0 1)) = α₀ * ε := by
              rw [hLinCombLeft, gL1_01_0, gL2_01_0]
              field_simp [hD01_ne]
              dsimp only [α'₀, β₁, D01]; ring
            rw [hval]; positivity)
          (by rw [hLinCombLeft, gL1_11_0, gL2_11_0]; ring_nf; positivity)
          (by rw [hLinCombLeft, gL1_00_1, gL2_00_1]; have hp := mul_pos hα'₀ hε; linarith)
          (by rw [hLinCombLeft, gL1_01_1, gL2_01_1]; ring)
          (by rw [hLinCombLeft, gL1_11_1, gL2_11_1]; ring)
          t'₁ h1_T1 t'₂ h2_T1 z₁ hz₁ z₂ hz₂ hEq
      exact ⟨t_star, List.mem_append_left _ ht_star, hz1_s, hz2_s⟩
    · exact hCross12 h1_T1 h2_T2 hz₁ hz₂ hEq
    · obtain ⟨t_star, ht_star, hz2_s, hz1_s⟩ := hCross12 h2_T1 h1_T2 hz₂ hz₁ hEq.symm
      exact ⟨t_star, ht_star, hz1_s, hz2_s⟩
    · 
      let F₅ : Fin n → ℝ := α'₁ • L₁ + α₁ • L₂
      let F₄ : Fin n → ℝ := β'₀ • L₁ + β₀ • L₂
      obtain ⟨t_star, ht_star, hz1_s, hz2_s⟩ :=
        hPrismSep π w00_0 w10_0 w11_0 w00_1 w10_1 w11_1 (!posPar) F₅ F₄
          (by rw [hLinCombLeft, gL1_00_0, gL2_00_0]; ring)
          (by rw [hLinCombLeft, gL1_10_0, gL2_10_0]; ring)
          (by rw [hLinCombLeft, gL1_11_0, gL2_11_0]; ring_nf; positivity)
          (by rw [hLinCombLeft, gL1_00_1, gL2_00_1]; have hp := mul_pos hα'₁ hε; linarith)
          (by
            have hval : pecsLinEval F₅ (π (Pi.single w10_1 1)) = -(α'₁ * ε) := by
              rw [hLinCombLeft, gL1_10_1, gL2_10_1]
              field_simp [hD10_ne]
              dsimp only [α'₁, β₀, D10]; ring
            rw [hval]; have hp := mul_pos hα'₁ hε; linarith)
          (by rw [hLinCombLeft, gL1_11_1, gL2_11_1]; ring)
          (by rw [hLinCombLeft, gL1_00_0, gL2_00_0]; ring)
          (by
            have hval : pecsLinEval F₄ (π (Pi.single w10_0 1)) = β₀ * ε := by
              rw [hLinCombLeft, gL1_10_0, gL2_10_0]
              field_simp [hD10_ne]
              dsimp only [α'₁, β₀, D10]; ring
            rw [hval]; positivity)
          (by rw [hLinCombLeft, gL1_11_0, gL2_11_0]; ring_nf; positivity)
          (by rw [hLinCombLeft, gL1_00_1, gL2_00_1]; have hp := mul_pos hβ'₀ hε; linarith)
          (by rw [hLinCombLeft, gL1_10_1, gL2_10_1]; ring)
          (by rw [hLinCombLeft, gL1_11_1, gL2_11_1]; ring)
          t'₁ h1_T2 t'₂ h2_T2 z₁ hz₁ z₂ hz₂ hEq
      exact ⟨t_star, List.mem_append_right _ ht_star, hz1_s, hz2_s⟩

  
  
  
  have hCapAndCrossSep :
      ∀ {N n : ℕ} (π : (Fin N → ℝ) →ₗ[ℝ] (Fin n → ℝ))
        (u : Fin n → ℝ) (c_star ε_star : ℝ) (a₀ a₁ b₀ b₁ : Fin n)
        (v00 v01 v10 v11 : Fin 5 → Fin N)
        (oa₀ oa₁ ob₀ ob₁ : Fin N) (posPar : Bool),
        0 < ε_star →
        ({a₀, a₁, b₀, b₁} : Finset (Fin n)).card = 4 →
        u a₀ < c_star - 2 * ε_star → u a₁ < c_star - 2 * ε_star →
        c_star + 2 * ε_star < u b₀ → c_star + 2 * ε_star < u b₁ →
        π (Pi.single oa₀ 1) = Pi.single a₀ (1 : ℝ) →
        π (Pi.single oa₁ 1) = Pi.single a₁ (1 : ℝ) →
        π (Pi.single ob₀ 1) = Pi.single b₀ (1 : ℝ) →
        π (Pi.single ob₁ 1) = Pi.single b₁ (1 : ℝ) →
        (∀ m : Fin 5,
          let c_m := c_star + ((m.val : ℝ) - 2) * ε_star
          π (Pi.single (v00 m) 1) = ((u b₀ - c_m) / (u b₀ - u a₀)) • Pi.single a₀ (1 : ℝ) +
            ((c_m - u a₀) / (u b₀ - u a₀)) • Pi.single b₀ (1 : ℝ) ∧
          π (Pi.single (v01 m) 1) = ((u b₁ - c_m) / (u b₁ - u a₀)) • Pi.single a₀ (1 : ℝ) +
            ((c_m - u a₀) / (u b₁ - u a₀)) • Pi.single b₁ (1 : ℝ) ∧
          π (Pi.single (v10 m) 1) = ((u b₀ - c_m) / (u b₀ - u a₁)) • Pi.single a₁ (1 : ℝ) +
            ((c_m - u a₁) / (u b₀ - u a₁)) • Pi.single b₀ (1 : ℝ) ∧
          π (Pi.single (v11 m) 1) = ((u b₁ - c_m) / (u b₁ - u a₁)) • Pi.single a₁ (1 : ℝ) +
            ((c_m - u a₁) / (u b₁ - u a₁)) • Pi.single b₁ (1 : ℝ)) →
        let B_bot := kstPrism3 (v00 0, v01 0, oa₀) (v10 0, v11 0, oa₁) posPar
        let T1 := fun m : Fin 4 =>
          kstPrism3 (v00 ⟨m.val, by omega⟩, v01 ⟨m.val, by omega⟩, v11 ⟨m.val, by omega⟩)
                    (v00 ⟨m.val + 1, by omega⟩, v01 ⟨m.val + 1, by omega⟩, v11 ⟨m.val + 1, by omega⟩)
                    posPar
        let T2 := fun m : Fin 4 =>
          kstPrism3 (v00 ⟨m.val, by omega⟩, v10 ⟨m.val, by omega⟩, v11 ⟨m.val, by omega⟩)
                    (v00 ⟨m.val + 1, by omega⟩, v10 ⟨m.val + 1, by omega⟩, v11 ⟨m.val + 1, by omega⟩)
                    (!posPar)
        let B_top := kstPrism3 (v00 4, v10 4, ob₀) (v01 4, v11 4, ob₁) posPar
        let L_all := B_bot ++ (List.finRange 4).flatMap (fun m => T1 m ++ T2 m) ++ B_top
        let blk : Fin 6 → List (Fin N × Fin N × Fin N × Fin N) := fun k =>
          if k.val = 0 then B_bot
          else if h5 : k.val < 5 then T1 ⟨k.val - 1, by omega⟩ ++ T2 ⟨k.val - 1, by omega⟩
          else B_top
        (∀ t'₁ ∈ B_bot, ∀ t'₂ ∈ B_bot,
          ∀ z₁ ∈ zhSimplexCarrier N (zhTetFinset t'₁),
          ∀ z₂ ∈ zhSimplexCarrier N (zhTetFinset t'₂),
            π z₁ = π z₂ →
            ∃ t_star ∈ B_bot,
              z₁ ∈ zhSimplexCarrier N (zhTetFinset t_star) ∧
              z₂ ∈ zhSimplexCarrier N (zhTetFinset t_star)) ∧
        (∀ t'₁ ∈ B_top, ∀ t'₂ ∈ B_top,
          ∀ z₁ ∈ zhSimplexCarrier N (zhTetFinset t'₁),
          ∀ z₂ ∈ zhSimplexCarrier N (zhTetFinset t'₂),
            π z₁ = π z₂ →
            ∃ t_star ∈ B_top,
              z₁ ∈ zhSimplexCarrier N (zhTetFinset t_star) ∧
              z₂ ∈ zhSimplexCarrier N (zhTetFinset t_star)) ∧
        (∀ k₁ k₂ : Fin 6, k₁ < k₂ →
          ∀ t'₁ ∈ blk k₁, ∀ t'₂ ∈ blk k₂,
          ∀ z₁ ∈ zhSimplexCarrier N (zhTetFinset t'₁),
          ∀ z₂ ∈ zhSimplexCarrier N (zhTetFinset t'₂),
            π z₁ = π z₂ →
            ∃ t_star ∈ L_all,
              z₁ ∈ zhSimplexCarrier N (zhTetFinset t_star) ∧
              z₂ ∈ zhSimplexCarrier N (zhTetFinset t_star)) := by
    intro N n π u c_star ε_star a₀ a₁ b₀ b₁ v00 v01 v10 v11 oa₀ oa₁ ob₀ ob₁ posPar
      hε hCard hua0 hua1 hub0 hub1 hoa0 hoa1 hob0 hob1 hCut
      B_bot T1 T2 B_top L_all blk
    obtain ⟨hne_a01, hne_b01, hne_a0b0, hne_a0b1, hne_a1b0, hne_a1b1⟩ := hFourNe hCard
    let cOf (m : Fin 5) : ℝ := c_star + ((m.val : ℝ) - 2) * ε_star
    have hc0 : cOf 0 = c_star - 2 * ε_star := by dsimp [cOf]; norm_num; ring
    have hc4 : cOf 4 = c_star + 2 * ε_star := by dsimp [cOf]; norm_num
    have hc_le : ∀ {m₁ m₂ : Fin 5}, m₁.val ≤ m₂.val → cOf m₁ ≤ cOf m₂ := by
      intro m₁ m₂ hle
      have hr : (m₁.val : ℝ) ≤ (m₂.val : ℝ) := Nat.cast_le.mpr hle
      dsimp [cOf]; nlinarith
    have hc_lt : ∀ {m₁ m₂ : Fin 5}, m₁.val < m₂.val → cOf m₁ < cOf m₂ := by
      intro m₁ m₂ hlt
      have hr : (m₁.val : ℝ) < (m₂.val : ℝ) := Nat.cast_lt.mpr hlt
      dsimp [cOf]; nlinarith
    have hc_bounds : ∀ m : Fin 5, c_star - 2 * ε_star ≤ cOf m ∧ cOf m ≤ c_star + 2 * ε_star := by
      intro m
      refine ⟨?_, ?_⟩
      · rw [← hc0]; exact hc_le (Nat.zero_le _)
      · rw [← hc4]; exact hc_le (Nat.le_of_lt_succ m.isLt)
    have hD00_pos : 0 < u b₀ - u a₀ := by linarith
    have hD01_pos : 0 < u b₁ - u a₀ := by linarith
    have hD10_pos : 0 < u b₀ - u a₁ := by linarith
    have hD11_pos : 0 < u b₁ - u a₁ := by linarith
    refine ⟨?_, ?_, ?_⟩
    · 
      obtain ⟨h00, h01, h10, h11⟩ := hCut 0
      change π (Pi.single (v00 0) 1) =
        ((u b₀ - cOf 0) / (u b₀ - u a₀)) • Pi.single a₀ 1 +
        ((cOf 0 - u a₀) / (u b₀ - u a₀)) • Pi.single b₀ 1 at h00
      change π (Pi.single (v01 0) 1) =
        ((u b₁ - cOf 0) / (u b₁ - u a₀)) • Pi.single a₀ 1 +
        ((cOf 0 - u a₀) / (u b₁ - u a₀)) • Pi.single b₁ 1 at h01
      change π (Pi.single (v10 0) 1) =
        ((u b₀ - cOf 0) / (u b₀ - u a₁)) • Pi.single a₁ 1 +
        ((cOf 0 - u a₁) / (u b₀ - u a₁)) • Pi.single b₀ 1 at h10
      change π (Pi.single (v11 0) 1) =
        ((u b₁ - cOf 0) / (u b₁ - u a₁)) • Pi.single a₁ 1 +
        ((cOf 0 - u a₁) / (u b₁ - u a₁)) • Pi.single b₁ 1 at h11
      have h_ca0 : 0 < cOf 0 - u a₀ := by linarith [hc0]
      have h_ca1 : 0 < cOf 0 - u a₁ := by linarith [hc0]
      have h_ub0 : 0 < u b₀ - cOf 0 := by linarith [hc0]
      have h_ub1 : 0 < u b₁ - cOf 0 := by linarith [hc0]
      exact hCapSep π a₀ a₁ b₀ b₁ (v00 0) (v01 0) (v10 0) (v11 0) oa₀ oa₁ posPar
        ((u b₀ - cOf 0) / (u b₀ - u a₀)) ((cOf 0 - u a₀) / (u b₀ - u a₀))
        ((u b₁ - cOf 0) / (u b₁ - u a₀)) ((cOf 0 - u a₀) / (u b₁ - u a₀))
        ((u b₀ - cOf 0) / (u b₀ - u a₁)) ((cOf 0 - u a₁) / (u b₀ - u a₁))
        ((u b₁ - cOf 0) / (u b₁ - u a₁)) ((cOf 0 - u a₁) / (u b₁ - u a₁))
        hCard
        (by positivity) (by positivity) (by positivity) (by positivity)
        (by positivity) (by positivity) (by positivity) (by positivity)
        hoa0 hoa1 h00 h01 h10 h11
    · 
      have hCard_ba : ({b₀, b₁, a₀, a₁} : Finset (Fin n)).card = 4 := by
        have hSetEq : ({b₀, b₁, a₀, a₁} : Finset (Fin n)) = {a₀, a₁, b₀, b₁} := by
          ext x; simp; tauto
        rw [hSetEq]; exact hCard
      obtain ⟨h00, h01, h10, h11⟩ := hCut 4
      change π (Pi.single (v00 4) 1) =
        ((u b₀ - cOf 4) / (u b₀ - u a₀)) • Pi.single a₀ 1 +
        ((cOf 4 - u a₀) / (u b₀ - u a₀)) • Pi.single b₀ 1 at h00
      change π (Pi.single (v01 4) 1) =
        ((u b₁ - cOf 4) / (u b₁ - u a₀)) • Pi.single a₀ 1 +
        ((cOf 4 - u a₀) / (u b₁ - u a₀)) • Pi.single b₁ 1 at h01
      change π (Pi.single (v10 4) 1) =
        ((u b₀ - cOf 4) / (u b₀ - u a₁)) • Pi.single a₁ 1 +
        ((cOf 4 - u a₁) / (u b₀ - u a₁)) • Pi.single b₀ 1 at h10
      change π (Pi.single (v11 4) 1) =
        ((u b₁ - cOf 4) / (u b₁ - u a₁)) • Pi.single a₁ 1 +
        ((cOf 4 - u a₁) / (u b₁ - u a₁)) • Pi.single b₁ 1 at h11
      rw [add_comm] at h00 h01 h10 h11
      have h_ca0 : 0 < cOf 4 - u a₀ := by linarith [hc4]
      have h_ca1 : 0 < cOf 4 - u a₁ := by linarith [hc4]
      have h_ub0 : 0 < u b₀ - cOf 4 := by linarith [hc4]
      have h_ub1 : 0 < u b₁ - cOf 4 := by linarith [hc4]
      exact hCapSep π b₀ b₁ a₀ a₁ (v00 4) (v10 4) (v01 4) (v11 4) ob₀ ob₁ posPar
        ((cOf 4 - u a₀) / (u b₀ - u a₀)) ((u b₀ - cOf 4) / (u b₀ - u a₀))
        ((cOf 4 - u a₁) / (u b₀ - u a₁)) ((u b₀ - cOf 4) / (u b₀ - u a₁))
        ((cOf 4 - u a₀) / (u b₁ - u a₀)) ((u b₁ - cOf 4) / (u b₁ - u a₀))
        ((cOf 4 - u a₁) / (u b₁ - u a₁)) ((u b₁ - cOf 4) / (u b₁ - u a₁))
        hCard_ba
        (by positivity) (by positivity) (by positivity) (by positivity)
        (by positivity) (by positivity) (by positivity) (by positivity)
        hob0 hob1 h00 h10 h01 h11
    · 
      intro k₁ k₂ hlt t'₁ ht'₁ t'₂ ht'₂ z₁ hz₁ z₂ hz₂ hEq
      have hht_oa0 : pecsLinEval u (π (Pi.single oa₀ 1)) = u a₀ := by rw [hoa0, hLinSingle]
      have hht_oa1 : pecsLinEval u (π (Pi.single oa₁ 1)) = u a₁ := by rw [hoa1, hLinSingle]
      have hht_ob0 : pecsLinEval u (π (Pi.single ob₀ 1)) = u b₀ := by rw [hob0, hLinSingle]
      have hht_ob1 : pecsLinEval u (π (Pi.single ob₁ 1)) = u b₁ := by rw [hob1, hLinSingle]
      have hht_cut : ∀ l : Fin 5,
          pecsLinEval u (π (Pi.single (v00 l) 1)) = cOf l ∧
          pecsLinEval u (π (Pi.single (v01 l) 1)) = cOf l ∧
          pecsLinEval u (π (Pi.single (v10 l) 1)) = cOf l ∧
          pecsLinEval u (π (Pi.single (v11 l) 1)) = cOf l := by
        intro l
        obtain ⟨h00, h01, h10, h11⟩ := hCut l
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [h00, hLinAddSmul, hLinSingle, hLinSingle]
          change ((u b₀ - cOf l) / (u b₀ - u a₀)) * u a₀ +
            ((cOf l - u a₀) / (u b₀ - u a₀)) * u b₀ = cOf l
          field_simp [ne_of_gt hD00_pos]; ring
        · rw [h01, hLinAddSmul, hLinSingle, hLinSingle]
          change ((u b₁ - cOf l) / (u b₁ - u a₀)) * u a₀ +
            ((cOf l - u a₀) / (u b₁ - u a₀)) * u b₁ = cOf l
          field_simp [ne_of_gt hD01_pos]; ring
        · rw [h10, hLinAddSmul, hLinSingle, hLinSingle]
          change ((u b₀ - cOf l) / (u b₀ - u a₁)) * u a₁ +
            ((cOf l - u a₁) / (u b₀ - u a₁)) * u b₀ = cOf l
          field_simp [ne_of_gt hD10_pos]; ring
        · rw [h11, hLinAddSmul, hLinSingle, hLinSingle]
          change ((u b₁ - cOf l) / (u b₁ - u a₁)) * u a₁ +
            ((cOf l - u a₁) / (u b₁ - u a₁)) * u b₁ = cOf l
          field_simp [ne_of_gt hD11_pos]; ring
      have hk1_lt5 : k₁.val < 5 := by have := k₂.isLt; have : k₁.val < k₂.val := hlt; omega
      let m : Fin 5 := ⟨k₁.val, hk1_lt5⟩
      let Δ1 : Finset (Fin N) := {v00 m, v01 m, v11 m}
      let Δ2 : Finset (Fin N) := {v00 m, v10 m, v11 m}
      
      have hLo : ∃ S₁ : Finset (Fin N), (S₁ = Δ1 ∨ S₁ = Δ2) ∧
          (∀ w ∈ zhTetFinset t'₁, pecsLinEval u (π (Pi.single w 1)) ≤ cOf m) ∧
          (∀ w ∈ zhTetFinset t'₁, pecsLinEval u (π (Pi.single w 1)) = cOf m → w ∈ S₁) := by
        by_cases hk1_0 : k₁.val = 0
        · have hm0 : m = 0 := Fin.ext hk1_0
          dsimp only [blk] at ht'₁
          rw [if_pos hk1_0] at ht'₁
          simp only [B_bot, kstPrism3, List.mem_cons, List.not_mem_nil, or_false] at ht'₁
          obtain ⟨h00_0, h01_0, h10_0, h11_0⟩ := hht_cut 0
          rcases ht'₁ with rfl | rfl | rfl
          · refine ⟨Δ1, Or.inl rfl, ?_, ?_⟩
            · intro w hw
              simp only [hOrientMem] at hw
              rw [hm0]
              rcases hw with rfl | rfl | rfl | rfl <;>
                simp only [h00_0, h01_0, hht_oa0, hht_oa1, hc0] <;> linarith
            · intro w hw hwEq
              simp only [hOrientMem] at hw
              rw [hm0] at hwEq
              simp only [Δ1, hm0, Finset.mem_insert, Finset.mem_singleton]
              rcases hw with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exfalso; rw [hht_oa0, hc0] at hwEq; linarith
              · exfalso; rw [hht_oa1, hc0] at hwEq; linarith
          · refine ⟨Δ1, Or.inl rfl, ?_, ?_⟩
            · intro w hw
              simp only [hOrientMem] at hw
              rw [hm0]
              rcases hw with rfl | rfl | rfl | rfl <;>
                simp only [h00_0, h01_0, hht_oa1, h11_0, hc0] <;> linarith
            · intro w hw hwEq
              simp only [hOrientMem] at hw
              rw [hm0] at hwEq
              simp only [Δ1, hm0, Finset.mem_insert, Finset.mem_singleton]
              rcases hw with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exfalso; rw [hht_oa1, hc0] at hwEq; linarith
              · exact Or.inr (Or.inr rfl)
          · refine ⟨Δ2, Or.inr rfl, ?_, ?_⟩
            · intro w hw
              simp only [hOrientMem] at hw
              rw [hm0]
              rcases hw with rfl | rfl | rfl | rfl <;>
                simp only [h00_0, h10_0, h11_0, hht_oa1, hc0] <;> linarith
            · intro w hw hwEq
              simp only [hOrientMem] at hw
              rw [hm0] at hwEq
              simp only [Δ2, hm0, Finset.mem_insert, Finset.mem_singleton]
              rcases hw with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
              · exfalso; rw [hht_oa1, hc0] at hwEq; linarith
        · dsimp only [blk] at ht'₁
          rw [if_neg hk1_0, dif_pos hk1_lt5] at ht'₁
          let q : Fin 4 := ⟨k₁.val - 1, by omega⟩
          let q0 : Fin 5 := ⟨q.val, by omega⟩
          let q1 : Fin 5 := ⟨q.val + 1, by omega⟩
          have hq1_eq : q1 = m := Fin.ext (by dsimp [q1, q, m]; omega)
          have hq0_lt : cOf q0 < cOf m := hc_lt (by dsimp [q0, q, m]; omega)
          obtain ⟨hq0_00, hq0_01, hq0_10, hq0_11⟩ := hht_cut q0
          obtain ⟨hm_00, hm_01, hm_10, hm_11⟩ := hht_cut m
          rcases List.mem_append.mp ht'₁ with h_in_T1 | h_in_T2
          · have hSub : ∀ w ∈ zhTetFinset t'₁,
                w = v00 q0 ∨ w = v01 q0 ∨ w = v11 q0 ∨ w = v00 m ∨ w = v01 m ∨ w = v11 m := by
              intro w hw
              simp only [T1, kstPrism3, List.mem_cons, List.not_mem_nil, or_false] at h_in_T1
              change t'₁ = _ ∨ t'₁ = _ ∨ t'₁ = _ at h_in_T1
              rcases h_in_T1 with rfl | rfl | rfl <;>
                simp only [hOrientMem] at hw <;>
                rcases hw with rfl | rfl | rfl | rfl
              all_goals
                first
                | exact Or.inl rfl
                | exact Or.inr (Or.inl rfl)
                | exact Or.inr (Or.inr (Or.inl rfl))
                | exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg v00 hq1_eq))))
                | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (congrArg v01 hq1_eq)))))
                | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (congrArg v11 hq1_eq)))))
            refine ⟨Δ1, Or.inl rfl, ?_, ?_⟩
            · intro w hw
              rcases hSub w hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
                simp only [hq0_00, hq0_01, hq0_11, hm_00, hm_01, hm_11] <;> linarith
            · intro w hw hwEq
              simp only [Δ1, Finset.mem_insert, Finset.mem_singleton]
              rcases hSub w hw with rfl | rfl | rfl | rfl | rfl | rfl
              · exfalso; rw [hq0_00] at hwEq; linarith
              · exfalso; rw [hq0_01] at hwEq; linarith
              · exfalso; rw [hq0_11] at hwEq; linarith
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
          · have hSub : ∀ w ∈ zhTetFinset t'₁,
                w = v00 q0 ∨ w = v10 q0 ∨ w = v11 q0 ∨ w = v00 m ∨ w = v10 m ∨ w = v11 m := by
              intro w hw
              simp only [T2, kstPrism3, List.mem_cons, List.not_mem_nil, or_false] at h_in_T2
              rcases h_in_T2 with rfl | rfl | rfl <;>
                simp only [hOrientMem] at hw <;>
                rcases hw with rfl | rfl | rfl | rfl
              all_goals
                first
                | exact Or.inl rfl
                | exact Or.inr (Or.inl rfl)
                | exact Or.inr (Or.inr (Or.inl rfl))
                | exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg v00 hq1_eq))))
                | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (congrArg v10 hq1_eq)))))
                | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (congrArg v11 hq1_eq)))))
            refine ⟨Δ2, Or.inr rfl, ?_, ?_⟩
            · intro w hw
              rcases hSub w hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
                simp only [hq0_00, hq0_10, hq0_11, hm_00, hm_10, hm_11] <;> linarith
            · intro w hw hwEq
              simp only [Δ2, Finset.mem_insert, Finset.mem_singleton]
              rcases hSub w hw with rfl | rfl | rfl | rfl | rfl | rfl
              · exfalso; rw [hq0_00] at hwEq; linarith
              · exfalso; rw [hq0_10] at hwEq; linarith
              · exfalso; rw [hq0_11] at hwEq; linarith
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
      
      have hk2_ne0 : k₂.val ≠ 0 := by have : k₁.val < k₂.val := hlt; omega
      have hHi : ∃ S₂ : Finset (Fin N), (S₂ = Δ1 ∨ S₂ = Δ2) ∧
          (∀ w ∈ zhTetFinset t'₂, cOf m ≤ pecsLinEval u (π (Pi.single w 1))) ∧
          (∀ w ∈ zhTetFinset t'₂, pecsLinEval u (π (Pi.single w 1)) = cOf m → w ∈ S₂) := by
        by_cases hk2_lt5 : k₂.val < 5
        · dsimp only [blk] at ht'₂
          rw [if_neg hk2_ne0, dif_pos hk2_lt5] at ht'₂
          let q : Fin 4 := ⟨k₂.val - 1, by omega⟩
          let q0 : Fin 5 := ⟨q.val, by omega⟩
          let q1 : Fin 5 := ⟨q.val + 1, by omega⟩
          have hm_le_q0 : m.val ≤ q0.val := by
            have : k₁.val < k₂.val := hlt; dsimp [m, q0, q]; omega
          have hcm_le_q0 : cOf m ≤ cOf q0 := hc_le hm_le_q0
          have hcm_lt_q1 : cOf m < cOf q1 := hc_lt (by dsimp [m, q1, q]; omega)
          obtain ⟨hq0_00, hq0_01, hq0_10, hq0_11⟩ := hht_cut q0
          obtain ⟨hq1_00, hq1_01, hq1_10, hq1_11⟩ := hht_cut q1
          rcases List.mem_append.mp ht'₂ with h_in_T1 | h_in_T2
          · have hSub : ∀ w ∈ zhTetFinset t'₂,
                w = v00 q0 ∨ w = v01 q0 ∨ w = v11 q0 ∨ w = v00 q1 ∨ w = v01 q1 ∨ w = v11 q1 := by
              intro w hw
              simp only [T1, kstPrism3, List.mem_cons, List.not_mem_nil, or_false] at h_in_T1
              rcases h_in_T1 with rfl | rfl | rfl <;>
                simp only [hOrientMem] at hw <;>
                rcases hw with rfl | rfl | rfl | rfl <;> tauto
            refine ⟨Δ1, Or.inl rfl, ?_, ?_⟩
            · intro w hw
              rcases hSub w hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
                simp only [hq0_00, hq0_01, hq0_11, hq1_00, hq1_01, hq1_11] <;> linarith
            · intro w hw hwEq
              by_cases hmq : m.val = q0.val
              · have hq0_eq : q0 = m := Fin.ext hmq.symm
                simp only [Δ1, Finset.mem_insert, Finset.mem_singleton]
                rcases hSub w hw with rfl | rfl | rfl | rfl | rfl | rfl
                · exact Or.inl (congrArg v00 hq0_eq)
                · exact Or.inr (Or.inl (congrArg v01 hq0_eq))
                · exact Or.inr (Or.inr (congrArg v11 hq0_eq))
                · exfalso; rw [hq1_00] at hwEq; linarith
                · exfalso; rw [hq1_01] at hwEq; linarith
                · exfalso; rw [hq1_11] at hwEq; linarith
              · have hlt_q0 : cOf m < cOf q0 := hc_lt (by omega)
                exfalso
                rcases hSub w hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
                  simp only [hq0_00, hq0_01, hq0_11, hq1_00, hq1_01, hq1_11] at hwEq <;> linarith
          · have hSub : ∀ w ∈ zhTetFinset t'₂,
                w = v00 q0 ∨ w = v10 q0 ∨ w = v11 q0 ∨ w = v00 q1 ∨ w = v10 q1 ∨ w = v11 q1 := by
              intro w hw
              simp only [T2, kstPrism3, List.mem_cons, List.not_mem_nil, or_false] at h_in_T2
              rcases h_in_T2 with rfl | rfl | rfl <;>
                simp only [hOrientMem] at hw <;>
                rcases hw with rfl | rfl | rfl | rfl <;> tauto
            refine ⟨Δ2, Or.inr rfl, ?_, ?_⟩
            · intro w hw
              rcases hSub w hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
                simp only [hq0_00, hq0_10, hq0_11, hq1_00, hq1_10, hq1_11] <;> linarith
            · intro w hw hwEq
              by_cases hmq : m.val = q0.val
              · have hq0_eq : q0 = m := Fin.ext hmq.symm
                simp only [Δ2, Finset.mem_insert, Finset.mem_singleton]
                rcases hSub w hw with rfl | rfl | rfl | rfl | rfl | rfl
                · exact Or.inl (congrArg v00 hq0_eq)
                · exact Or.inr (Or.inl (congrArg v10 hq0_eq))
                · exact Or.inr (Or.inr (congrArg v11 hq0_eq))
                · exfalso; rw [hq1_00] at hwEq; linarith
                · exfalso; rw [hq1_10] at hwEq; linarith
                · exfalso; rw [hq1_11] at hwEq; linarith
              · have hlt_q0 : cOf m < cOf q0 := hc_lt (by omega)
                exfalso
                rcases hSub w hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
                  simp only [hq0_00, hq0_10, hq0_11, hq1_00, hq1_10, hq1_11] at hwEq <;> linarith
        · dsimp only [blk] at ht'₂
          rw [if_neg hk2_ne0, dif_neg hk2_lt5] at ht'₂
          simp only [B_top, kstPrism3, List.mem_cons, List.not_mem_nil, or_false] at ht'₂
          obtain ⟨h00_4, h01_4, h10_4, h11_4⟩ := hht_cut 4
          have hcm_le4 : cOf m ≤ cOf 4 := hc_le (by omega)
          rcases ht'₂ with rfl | rfl | rfl
          · refine ⟨Δ2, Or.inr rfl, ?_, ?_⟩
            · intro w hw
              simp only [hOrientMem] at hw
              rcases hw with rfl | rfl | rfl | rfl <;>
                simp only [h00_4, h10_4, hht_ob0, hht_ob1] <;> linarith [hc4]
            · intro w hw hwEq
              simp only [hOrientMem] at hw
              by_cases hm4 : m.val = 4
              · have hm_eq4 : m = 4 := Fin.ext hm4
                simp only [Δ2, hm_eq4, Finset.mem_insert, Finset.mem_singleton]
                rcases hw with rfl | rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exfalso; rw [hht_ob0, hm_eq4, hc4] at hwEq; linarith
                · exfalso; rw [hht_ob1, hm_eq4, hc4] at hwEq; linarith
              · have hcm_lt4 : cOf m < cOf 4 := hc_lt (by omega)
                exfalso
                rcases hw with rfl | rfl | rfl | rfl <;>
                  simp only [h00_4, h10_4, hht_ob0, hht_ob1] at hwEq <;> linarith [hc4]
          · refine ⟨Δ2, Or.inr rfl, ?_, ?_⟩
            · intro w hw
              simp only [hOrientMem] at hw
              rcases hw with rfl | rfl | rfl | rfl <;>
                simp only [h00_4, h10_4, hht_ob1, h11_4] <;> linarith [hc4]
            · intro w hw hwEq
              simp only [hOrientMem] at hw
              by_cases hm4 : m.val = 4
              · have hm_eq4 : m = 4 := Fin.ext hm4
                simp only [Δ2, hm_eq4, Finset.mem_insert, Finset.mem_singleton]
                rcases hw with rfl | rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exfalso; rw [hht_ob1, hm_eq4, hc4] at hwEq; linarith
                · exact Or.inr (Or.inr rfl)
              · have hcm_lt4 : cOf m < cOf 4 := hc_lt (by omega)
                exfalso
                rcases hw with rfl | rfl | rfl | rfl <;>
                  simp only [h00_4, h10_4, hht_ob1, h11_4] at hwEq <;> linarith [hc4]
          · refine ⟨Δ1, Or.inl rfl, ?_, ?_⟩
            · intro w hw
              simp only [hOrientMem] at hw
              rcases hw with rfl | rfl | rfl | rfl <;>
                simp only [h00_4, h01_4, h11_4, hht_ob1] <;> linarith [hc4]
            · intro w hw hwEq
              simp only [hOrientMem] at hw
              by_cases hm4 : m.val = 4
              · have hm_eq4 : m = 4 := Fin.ext hm4
                simp only [Δ1, hm_eq4, Finset.mem_insert, Finset.mem_singleton]
                rcases hw with rfl | rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr rfl)
                · exfalso; rw [hht_ob1, hm_eq4, hc4] at hwEq; linarith
              · have hcm_lt4 : cOf m < cOf 4 := hc_lt (by omega)
                exfalso
                rcases hw with rfl | rfl | rfl | rfl <;>
                  simp only [h00_4, h01_4, h11_4, hht_ob1] at hwEq <;> linarith [hc4]
      
      obtain ⟨S₁, hS1_choice, hLo_le, hLo_zero⟩ := hLo
      obtain ⟨S₂, hS2_choice, hHi_ge, hHi_zero⟩ := hHi
      obtain ⟨hz1_S1, hz2_S2⟩ :=
        hSepZero π u (cOf m) (zhTetFinset t'₁) (zhTetFinset t'₂) S₁ S₂
          z₁ z₂ hz₁ hz₂ hEq hLo_le hLo_zero hHi_ge hHi_zero
      
      have hDiag12 : ∀ {w₁ w₂ : Fin N → ℝ},
          w₁ ∈ zhSimplexCarrier N Δ1 →
          w₂ ∈ zhSimplexCarrier N Δ2 →
          π w₁ = π w₂ →
          w₁ ∈ zhSimplexCarrier N Δ1 ∧ w₂ ∈ zhSimplexCarrier N Δ1 := by
        intro w₁ w₂ hw₁ hw₂ hwEq
        let Lm : Fin n → ℝ :=
          (cOf m - u a₀) • Pi.single a₀ (1 : ℝ) + (-(u b₀ - cOf m)) • Pi.single b₀ (1 : ℝ)
        have hLm_a0 : Lm a₀ = cOf m - u a₀ := by
          simp [Lm, Pi.single_eq_same, Pi.single_eq_of_ne hne_a0b0]
        have hLm_a1 : Lm a₁ = 0 := by
          simp [Lm, Pi.single_eq_of_ne hne_a01.symm, Pi.single_eq_of_ne hne_a1b0]
        have hLm_b0 : Lm b₀ = -(u b₀ - cOf m) := by
          simp [Lm, Pi.single_eq_of_ne hne_a0b0.symm, Pi.single_eq_same]
        have hLm_b1 : Lm b₁ = 0 := by
          simp [Lm, Pi.single_eq_of_ne hne_a0b1.symm, Pi.single_eq_of_ne hne_b01.symm]
        obtain ⟨h00_m, h01_m, h10_m, h11_m⟩ := hCut m
        change π (Pi.single (v00 m) 1) =
          ((u b₀ - cOf m) / (u b₀ - u a₀)) • Pi.single a₀ 1 +
          ((cOf m - u a₀) / (u b₀ - u a₀)) • Pi.single b₀ 1 at h00_m
        change π (Pi.single (v01 m) 1) =
          ((u b₁ - cOf m) / (u b₁ - u a₀)) • Pi.single a₀ 1 +
          ((cOf m - u a₀) / (u b₁ - u a₀)) • Pi.single b₁ 1 at h01_m
        change π (Pi.single (v10 m) 1) =
          ((u b₀ - cOf m) / (u b₀ - u a₁)) • Pi.single a₁ 1 +
          ((cOf m - u a₁) / (u b₀ - u a₁)) • Pi.single b₀ 1 at h10_m
        change π (Pi.single (v11 m) 1) =
          ((u b₁ - cOf m) / (u b₁ - u a₁)) • Pi.single a₁ 1 +
          ((cOf m - u a₁) / (u b₁ - u a₁)) • Pi.single b₁ 1 at h11_m
        have g00 : pecsLinEval Lm (π (Pi.single (v00 m) 1)) = 0 := by
          rw [h00_m, hLinAddSmul, hLinSingle, hLinSingle, hLm_a0, hLm_b0]; ring
        have g01 : 0 < pecsLinEval Lm (π (Pi.single (v01 m) 1)) := by
          rw [h01_m, hLinAddSmul, hLinSingle, hLinSingle, hLm_a0, hLm_b1]
          have h1 : 0 < u b₁ - cOf m := by linarith [(hc_bounds m).2]
          have h2 : 0 < cOf m - u a₀ := by linarith [(hc_bounds m).1]
          have hp : 0 < ((u b₁ - cOf m) / (u b₁ - u a₀)) * (cOf m - u a₀) := by positivity
          linarith
        have g10 : pecsLinEval Lm (π (Pi.single (v10 m) 1)) < 0 := by
          rw [h10_m, hLinAddSmul, hLinSingle, hLinSingle, hLm_a1, hLm_b0]
          have h1 : 0 < cOf m - u a₁ := by linarith [(hc_bounds m).1]
          have h2 : 0 < u b₀ - cOf m := by linarith [(hc_bounds m).2]
          have hp : 0 < ((cOf m - u a₁) / (u b₀ - u a₁)) * (u b₀ - cOf m) := by positivity
          linarith
        have g11 : pecsLinEval Lm (π (Pi.single (v11 m) 1)) = 0 := by
          rw [h11_m, hLinAddSmul, hLinSingle, hLinSingle, hLm_a1, hLm_b1]; ring
        refine hSepZero π (-Lm) 0 Δ1 Δ2 Δ1 Δ1 w₁ w₂ hw₁ hw₂ hwEq ?_ ?_ ?_ ?_
        · intro w hw
          simp only [Δ1, Finset.mem_insert, Finset.mem_singleton] at hw
          rw [hLinNegLeft]
          rcases hw with rfl | rfl | rfl <;> linarith
        · intro w hw _
          exact hw
        · intro w hw
          simp only [Δ2, Finset.mem_insert, Finset.mem_singleton] at hw
          rw [hLinNegLeft]
          rcases hw with rfl | rfl | rfl <;> linarith
        · intro w hw hw0
          simp only [Δ2, Finset.mem_insert, Finset.mem_singleton] at hw
          rw [hLinNegLeft] at hw0
          simp only [Δ1, Finset.mem_insert, Finset.mem_singleton]
          rcases hw with rfl | rfl | rfl
          · exact Or.inl rfl
          · exfalso; linarith
          · exact Or.inr (Or.inr rfl)
      
      have hRealize1 : ∃ t_star ∈ L_all, Δ1 ⊆ zhTetFinset t_star := by
        by_cases hm4 : m.val < 4
        · let q : Fin 4 := ⟨m.val, hm4⟩
          let τ := kstOrientFix
            (v00 ⟨q.val, by omega⟩, v01 ⟨q.val, by omega⟩, v11 ⟨q.val, by omega⟩,
             v11 ⟨q.val + 1, by omega⟩) posPar
          have hmem_T1 : τ ∈ T1 q := by simp [T1, kstPrism3, τ]
          have hmem_fm : τ ∈ (List.finRange 4).flatMap (fun x => T1 x ++ T2 x) :=
            List.mem_flatMap.mpr ⟨q, List.mem_finRange q, List.mem_append_left _ hmem_T1⟩
          refine ⟨τ, List.mem_append_left _ (List.mem_append_right _ hmem_fm), ?_⟩
          intro x hx
          have hqm : (⟨q.val, by omega⟩ : Fin 5) = m := Fin.ext rfl
          simp only [Δ1, Finset.mem_insert, Finset.mem_singleton] at hx
          simp only [τ, hOrientMem, hqm]
          rcases hx with rfl | rfl | rfl <;> tauto
        · have hm_eq4 : m = 4 := Fin.ext (by omega)
          let τ := kstOrientFix (v00 4, v01 4, v11 4, ob₁) posPar
          have hmem_top : τ ∈ B_top := by simp [B_top, kstPrism3, τ]
          refine ⟨τ, List.mem_append_right _ hmem_top, ?_⟩
          intro x hx
          simp only [Δ1, hm_eq4, Finset.mem_insert, Finset.mem_singleton] at hx
          simp only [τ, hOrientMem]
          rcases hx with rfl | rfl | rfl <;> tauto
      have hRealize2 : ∃ t_star ∈ L_all, Δ2 ⊆ zhTetFinset t_star := by
        by_cases hm4 : m.val < 4
        · let q : Fin 4 := ⟨m.val, hm4⟩
          let τ := kstOrientFix
            (v00 ⟨q.val, by omega⟩, v10 ⟨q.val, by omega⟩, v11 ⟨q.val, by omega⟩,
             v11 ⟨q.val + 1, by omega⟩) (!posPar)
          have hmem_T2 : τ ∈ T2 q := by simp [T2, kstPrism3, τ]
          have hmem_fm : τ ∈ (List.finRange 4).flatMap (fun x => T1 x ++ T2 x) :=
            List.mem_flatMap.mpr ⟨q, List.mem_finRange q, List.mem_append_right _ hmem_T2⟩
          refine ⟨τ, List.mem_append_left _ (List.mem_append_right _ hmem_fm), ?_⟩
          intro x hx
          have hqm : (⟨q.val, by omega⟩ : Fin 5) = m := Fin.ext rfl
          simp only [Δ2, Finset.mem_insert, Finset.mem_singleton] at hx
          simp only [τ, hOrientMem, hqm]
          rcases hx with rfl | rfl | rfl <;> tauto
        · have hm_eq4 : m = 4 := Fin.ext (by omega)
          let τ := kstOrientFix (v00 4, v10 4, ob₁, v11 4) posPar
          have hmem_top : τ ∈ B_top := by simp [B_top, kstPrism3, τ]
          refine ⟨τ, List.mem_append_right _ hmem_top, ?_⟩
          intro x hx
          simp only [Δ2, hm_eq4, Finset.mem_insert, Finset.mem_singleton] at hx
          simp only [τ, hOrientMem]
          rcases hx with rfl | rfl | rfl <;> tauto
      rcases hS1_choice with rfl | rfl <;> rcases hS2_choice with rfl | rfl
      · obtain ⟨t_star, ht_star, hSub⟩ := hRealize1
        exact ⟨t_star, ht_star, hCarrierMono hSub hz1_S1, hCarrierMono hSub hz2_S2⟩
      · obtain ⟨hz1_1, hz2_1⟩ := hDiag12 hz1_S1 hz2_S2 hEq
        obtain ⟨t_star, ht_star, hSub⟩ := hRealize1
        exact ⟨t_star, ht_star, hCarrierMono hSub hz1_1, hCarrierMono hSub hz2_1⟩
      · obtain ⟨hz2_1, hz1_1⟩ := hDiag12 hz2_S2 hz1_S1 hEq.symm
        obtain ⟨t_star, ht_star, hSub⟩ := hRealize1
        exact ⟨t_star, ht_star, hCarrierMono hSub hz1_1, hCarrierMono hSub hz2_1⟩
      · obtain ⟨t_star, ht_star, hSub⟩ := hRealize2
        exact ⟨t_star, ht_star, hCarrierMono hSub hz1_S1, hCarrierMono hSub hz2_S2⟩

  
  
  
  have hFilter2 : ∀ (n : ℕ) (P : Fin n → Prop) (x₀ x₁ : Fin n),
      x₀ < x₁ →
      (∀ v : Fin n, P v ↔ v = x₀ ∨ v = x₁) →
      (List.finRange n).filter (fun v => @decide (P v) (Classical.propDecidable _)) = [x₀, x₁] := by
    intro n P x₀ x₁ hx01 hP
    let L := (List.finRange n).filter (fun v => @decide (P v) (Classical.propDecidable _))
    change L = [x₀, x₁]
    have hNod : L.Nodup := (List.nodup_finRange n).filter _
    have hSort : List.Pairwise (· < ·) L := (List.pairwise_lt_finRange n).filter _
    have hMemL : ∀ v : Fin n, v ∈ L ↔ v = x₀ ∨ v = x₁ := by
      intro v
      dsimp only [L]
      rw [List.mem_filter]
      simp only [List.mem_finRange, true_and]
      exact (@decide_eq_true_iff (P v) (Classical.propDecidable _)).trans (hP v)
    have hToFin : L.toFinset = ({x₀, x₁} : Finset (Fin n)) := by
      ext v; simp [hMemL]
    have hCard2 : ({x₀, x₁} : Finset (Fin n)).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [ne_of_lt hx01]), Finset.card_singleton]
    have hLen : L.length = 2 := by
      rw [← List.toFinset_card_of_nodup hNod, hToFin, hCard2]
    generalize hL_def : L = L₀ at hLen hSort hMemL ⊢
    rcases L₀ with _ | ⟨y₀, _ | ⟨y₁, _ | ⟨y₂, tl⟩⟩⟩
    · simp at hLen
    · simp at hLen
    · simp only [List.pairwise_cons, List.mem_singleton, forall_eq] at hSort
      have hy01 : y₀ < y₁ := hSort.1
      have hy0 : y₀ = x₀ ∨ y₀ = x₁ := (hMemL y₀).mp (by simp)
      have hy1 : y₁ = x₀ ∨ y₁ = x₁ := (hMemL y₁).mp (by simp)
      rcases hy0 with rfl | rfl <;> rcases hy1 with rfl | rfl
      · exfalso; exact lt_irrefl _ hy01
      · rfl
      · exfalso; exact lt_asymm hx01 hy01
      · exfalso; exact lt_irrefl _ hy01
    · simp at hLen

  have hFindMem : ∀ {α : Type} [DecidableEq α] (l : List α) (x : α),
      x ∈ l → ∃ r : Fin l.length, kstFindFin l x = some r ∧ l[r.val]'r.isLt = x := by
    intro α _ l x hx
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hx
    cases hfind : kstFindFin l x with
    | some r =>
      dsimp only [kstFindFin] at hfind
      have hs := List.find?_some hfind
      exact ⟨r, rfl, beq_iff_eq.mp hs⟩
    | none =>
      exfalso
      dsimp only [kstFindFin] at hfind
      have hnone := List.find?_eq_none.mp hfind ⟨k, hk⟩ (List.mem_finRange ⟨k, hk⟩)
      exact hnone (beq_iff_eq.mpr hget)

  
  
  
  intro M u c_star ε_star hε hCard4 _hAvoid
  dsimp only [pecsBandMan, pecsBandProj]
  let N_n := pecsBandNumVerts M u c_star ε_star
  intro t ht
    ⟨a₀, a₁, b₀, b₁, ha₀, ha₁, hb₀, hb₁, ha01, hb01, hua₀, hua₁, hub₀, hub₁⟩
    t'₁ ht'₁ t'₂ ht'₂ z₁ hz₁ z₂ hz₂ hEq
  obtain ⟨π_f, hπ_f⟩ :
      ∃ f : (Fin N_n → ℝ) →ₗ[ℝ] (Fin M.n → ℝ),
        Fintype.linearCombination ℝ (pecsBandVertImg M u c_star ε_star) = f := ⟨_, rfl⟩
  have hEq_f : π_f z₁ = π_f z₂ := by
    have hEq0 :
        (Fintype.linearCombination ℝ (pecsBandVertImg M u c_star ε_star) :
          (Fin N_n → ℝ) →ₗ[ℝ] (Fin M.n → ℝ)) z₁ =
        (Fintype.linearCombination ℝ (pecsBandVertImg M u c_star ε_star) :
          (Fin N_n → ℝ) →ₗ[ℝ] (Fin M.n → ℝ)) z₂ := hEq
    rwa [hπ_f] at hEq0
  have hπ_single : ∀ z : Fin N_n,
      π_f (Pi.single z 1) = pecsBandVertImg M u c_star ε_star z := by
    intro z
    rw [← hπ_f, Fintype.linearCombination_apply_single, one_smul]
  clear hEq hπ_f
  have hne_a01 : a₀ ≠ a₁ := ne_of_lt ha01
  have hne_b01 : b₀ ≠ b₁ := ne_of_lt hb01
  have hne_a0b0 : a₀ ≠ b₀ := fun h => by subst h; linarith
  have hne_a0b1 : a₀ ≠ b₁ := fun h => by subst h; linarith
  have hne_a1b0 : a₁ ≠ b₀ := fun h => by subst h; linarith
  have hne_a1b1 : a₁ ≠ b₁ := fun h => by subst h; linarith
  have hCard_abcd : ({a₀, a₁, b₀, b₁} : Finset (Fin M.n)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hne_a01, hne_a0b0, hne_a0b1]),
        Finset.card_insert_of_notMem (by simp [hne_a1b0, hne_a1b1]),
        Finset.card_insert_of_notMem (by simp [hne_b01]),
        Finset.card_singleton]
  have hSub_abcd : ({a₀, a₁, b₀, b₁} : Finset (Fin M.n)) ⊆ zhTetFinset t := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> assumption
  have hSetEq : zhTetFinset t = {a₀, a₁, b₀, b₁} :=
    (Finset.eq_of_subset_of_card_le hSub_abcd (by rw [hCard4 t ht, hCard_abcd])).symm
  have hA_eq : (List.finRange M.n).filter
      (fun v => @decide (v ∈ zhTetFinset t ∧ u v < c_star - 2 * ε_star)
        (Classical.propDecidable _)) = [a₀, a₁] := by
    refine hFilter2 M.n _ a₀ a₁ ha01 (fun v => ?_)
    rw [hSetEq]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, huv⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exfalso; linarith
      · exfalso; linarith
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hua₀⟩
      · exact ⟨Or.inr (Or.inl rfl), hua₁⟩
  have hBp_eq : (List.finRange M.n).filter
      (fun v => @decide (v ∈ zhTetFinset t ∧ c_star + 2 * ε_star < u v)
        (Classical.propDecidable _)) = [b₀, b₁] := by
    refine hFilter2 M.n _ b₀ b₁ hb01 (fun v => ?_)
    rw [hSetEq]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, huv⟩
      · exfalso; linarith
      · exfalso; linarith
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hub₀⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hub₁⟩
  let E := pecsBandCrossEdges M u c_star ε_star
  let R := E.length
  let C := pecsBandCutFin M u c_star ε_star
  let O := pecsBandOrigFin M u c_star ε_star
  have hMemCross : ∀ a b : Fin M.n,
      u a < c_star - 2 * ε_star → c_star + 2 * ε_star < u b →
      a ∈ zhTetFinset t → b ∈ zhTetFinset t → (a, b) ∈ E := by
    intro a b hua hub ha hb
    dsimp only [E, pecsBandCrossEdges]
    rw [List.mem_filter]
    refine ⟨List.mem_flatMap.mpr ⟨a, List.mem_finRange a,
      List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩⟩, ?_⟩
    exact @decide_eq_true _ (Classical.propDecidable _) ⟨hua, hub, t, ht, ha, hb⟩
  obtain ⟨r₀₀, hfind00, hget00⟩ := hFindMem E (a₀, b₀) (hMemCross a₀ b₀ hua₀ hub₀ ha₀ hb₀)
  obtain ⟨r₀₁, hfind01, hget01⟩ := hFindMem E (a₀, b₁) (hMemCross a₀ b₁ hua₀ hub₁ ha₀ hb₁)
  obtain ⟨r₁₀, hfind10, hget10⟩ := hFindMem E (a₁, b₀) (hMemCross a₁ b₀ hua₁ hub₀ ha₁ hb₀)
  obtain ⟨r₁₁, hfind11, hget11⟩ := hFindMem E (a₁, b₁) (hMemCross a₁ b₁ hua₁ hub₁ ha₁ hb₁)
  let rawPar := kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2
  let posPar := decide (rawPar = kstInvCount4 a₀.val a₁.val b₀.val b₁.val % 2)
  let v00 : Fin 5 → Fin N_n := C r₀₀
  let v01 : Fin 5 → Fin N_n := C r₀₁
  let v10 : Fin 5 → Fin N_n := C r₁₀
  let v11 : Fin 5 → Fin N_n := C r₁₁
  let B_bot := kstPrism3 (v00 0, v01 0, O a₀) (v10 0, v11 0, O a₁) posPar
  let T1 := fun m : Fin 4 =>
    kstPrism3 (v00 ⟨m.val, by omega⟩, v01 ⟨m.val, by omega⟩, v11 ⟨m.val, by omega⟩)
              (v00 ⟨m.val + 1, by omega⟩, v01 ⟨m.val + 1, by omega⟩, v11 ⟨m.val + 1, by omega⟩)
              posPar
  let T2 := fun m : Fin 4 =>
    kstPrism3 (v00 ⟨m.val, by omega⟩, v10 ⟨m.val, by omega⟩, v11 ⟨m.val, by omega⟩)
              (v00 ⟨m.val + 1, by omega⟩, v10 ⟨m.val + 1, by omega⟩, v11 ⟨m.val + 1, by omega⟩)
              (!posPar)
  let B_top := kstPrism3 (v00 4, v10 4, O b₀) (v01 4, v11 4, O b₁) posPar
  let L_all := B_bot ++ (List.finRange 4).flatMap (fun m => T1 m ++ T2 m) ++ B_top
  have hEmitEq : pecsBandEmitTets M u c_star ε_star t = L_all := by
    dsimp only [pecsBandEmitTets]
    change (match (List.finRange M.n).filter _, (List.finRange M.n).filter _ with
      | [_, _, _, _], [] => _
      | [], [_, _, _, _] => _
      | [a₀], [b₀, b₁, b₂] => _
      | [a₀, a₁, a₂], [b₀] => _
      | [a₀, a₁], [b₀, b₁] => _
      | _, _ => _) = L_all
    rw [hA_eq, hBp_eq]
    dsimp only
    change (match kstFindFin E (a₀, b₀), kstFindFin E (a₀, b₁),
          kstFindFin E (a₁, b₀), kstFindFin E (a₁, b₁) with
      | some r₀₀, some r₀₁, some r₁₀, some r₁₁ => _
      | _, _, _, _ => []) = L_all
    rw [hfind00, hfind01, hfind10, hfind11]
  
  have hOrigImg : ∀ v : Fin M.n,
      π_f (Pi.single (O v) 1) = Pi.single v (1 : ℝ) := by
    intro v
    rw [hπ_single]
    dsimp only [pecsBandVertImg]
    have hnot : ¬ ((O v).val < 5 * (pecsBandCrossEdges M u c_star ε_star).length) := by
      change ¬ (5 * R + v.val < 5 * R); omega
    rw [dif_neg hnot]
    congr 1
    ext
    change 5 * R + v.val - 5 * R = v.val
    omega
  have hCutOne : ∀ (r : Fin R) (a b : Fin M.n) (m : Fin 5),
      E[r.val]'r.isLt = (a, b) →
      let c_m := c_star + ((m.val : ℝ) - 2) * ε_star
      π_f (Pi.single (C r m) 1) =
        ((u b - c_m) / (u b - u a)) • Pi.single a (1 : ℝ) +
        ((c_m - u a) / (u b - u a)) • Pi.single b (1 : ℝ) := by
    intro r a b m hEr c_m
    rw [hπ_single]
    dsimp only [pecsBandVertImg]
    have hlt_c : (C r m).val < 5 * (pecsBandCrossEdges M u c_star ε_star).length := by
      have := r.isLt; have := m.isLt
      change 5 * r.val + m.val < 5 * R; omega
    rw [dif_pos hlt_c]
    have hdiv : (C r m).val / 5 = r.val := by
      have := m.isLt
      change (5 * r.val + m.val) / 5 = r.val; omega
    have hmod : (C r m).val % 5 = m.val := by
      have := m.isLt
      change (5 * r.val + m.val) % 5 = m.val; omega
    have hr_lt : (C r m).val / 5 < (pecsBandCrossEdges M u c_star ε_star).length := by
      rw [hdiv]; exact r.isLt
    have hab_eq : (pecsBandCrossEdges M u c_star ε_star)[(C r m).val / 5]'hr_lt = (a, b) := by
      have hfin : (⟨(C r m).val / 5, hr_lt⟩ : Fin R) = r := Fin.ext hdiv
      exact (congrArg (fun idx : Fin R => E[idx.val]'idx.isLt) hfin).trans hEr
    let ab := (pecsBandCrossEdges M u c_star ε_star)[(C r m).val / 5]'hr_lt
    let cm' : ℝ := c_star + ((((C r m).val % 5 : ℕ) : ℝ) - 2) * ε_star
    change ((u ab.2 - cm') / (u ab.2 - u ab.1)) • Pi.single ab.1 (1 : ℝ) +
      ((cm' - u ab.1) / (u ab.2 - u ab.1)) • Pi.single ab.2 (1 : ℝ) = _
    have hcm_eq : cm' = c_m := by dsimp only [cm', c_m]; rw [hmod]
    have hab1 : ab.1 = a := congrArg Prod.fst hab_eq
    have hab2 : ab.2 = b := congrArg Prod.snd hab_eq
    rw [hcm_eq, hab1, hab2]
  have hCutImg : ∀ m : Fin 5,
      let c_m := c_star + ((m.val : ℝ) - 2) * ε_star
      π_f (Pi.single (v00 m) 1) = ((u b₀ - c_m) / (u b₀ - u a₀)) • Pi.single a₀ (1 : ℝ) +
        ((c_m - u a₀) / (u b₀ - u a₀)) • Pi.single b₀ (1 : ℝ) ∧
      π_f (Pi.single (v01 m) 1) = ((u b₁ - c_m) / (u b₁ - u a₀)) • Pi.single a₀ (1 : ℝ) +
        ((c_m - u a₀) / (u b₁ - u a₀)) • Pi.single b₁ (1 : ℝ) ∧
      π_f (Pi.single (v10 m) 1) = ((u b₀ - c_m) / (u b₀ - u a₁)) • Pi.single a₁ (1 : ℝ) +
        ((c_m - u a₁) / (u b₀ - u a₁)) • Pi.single b₀ (1 : ℝ) ∧
      π_f (Pi.single (v11 m) 1) = ((u b₁ - c_m) / (u b₁ - u a₁)) • Pi.single a₁ (1 : ℝ) +
        ((c_m - u a₁) / (u b₁ - u a₁)) • Pi.single b₁ (1 : ℝ) :=
    fun m => ⟨hCutOne r₀₀ a₀ b₀ m hget00, hCutOne r₀₁ a₀ b₁ m hget01,
              hCutOne r₁₀ a₁ b₀ m hget10, hCutOne r₁₁ a₁ b₁ m hget11⟩
  
  rw [hEmitEq] at ht'₁ ht'₂ ⊢
  let blk : Fin 6 → List (Fin N_n × Fin N_n × Fin N_n × Fin N_n) := fun k =>
    if k.val = 0 then B_bot
    else if h5 : k.val < 5 then T1 ⟨k.val - 1, by omega⟩ ++ T2 ⟨k.val - 1, by omega⟩
    else B_top
  have hMemBlk : ∀ t' ∈ L_all, ∃ k : Fin 6, t' ∈ blk k := by
    intro t' ht'
    rcases List.mem_append.mp ht' with h_lo | h_top
    · rcases List.mem_append.mp h_lo with h_bot | h_mid
      · exact ⟨0, by dsimp [blk]; exact h_bot⟩
      · obtain ⟨m, _, hm_mem⟩ := List.mem_flatMap.mp h_mid
        refine ⟨⟨m.val + 1, by omega⟩, ?_⟩
        dsimp only [blk]
        have hne0 : m.val + 1 ≠ 0 := by omega
        have hlt5 : m.val + 1 < 5 := by omega
        rw [if_neg hne0, dif_pos hlt5]
        have hidx : (⟨m.val + 1 - 1, by omega⟩ : Fin 4) = m := Fin.ext (by dsimp only; omega)
        rwa [hidx]
    · exact ⟨5, by dsimp [blk]; exact h_top⟩
  obtain ⟨k₁, hk₁⟩ := hMemBlk t'₁ ht'₁
  obtain ⟨k₂, hk₂⟩ := hMemBlk t'₂ ht'₂
  obtain ⟨hBotSep, hTopSep, hCrossSep⟩ :=
    hCapAndCrossSep π_f u c_star ε_star a₀ a₁ b₀ b₁ v00 v01 v10 v11
      (O a₀) (O a₁) (O b₀) (O b₁) posPar hε hCard_abcd hua₀ hua₁ hub₀ hub₁
      (hOrigImg a₀) (hOrigImg a₁) (hOrigImg b₀) (hOrigImg b₁) hCutImg
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact hCrossSep k₁ k₂ hlt t'₁ hk₁ t'₂ hk₂ z₁ hz₁ z₂ hz₂ hEq_f
  · by_cases hk0 : k₁.val = 0
    · dsimp only [blk] at hk₁ hk₂
      rw [if_pos hk0] at hk₁ hk₂
      obtain ⟨t_star, ht_star, hz1_s, hz2_s⟩ := hBotSep t'₁ hk₁ t'₂ hk₂ z₁ hz₁ z₂ hz₂ hEq_f
      exact ⟨t_star, List.mem_append_left _ (List.mem_append_left _ ht_star), hz1_s, hz2_s⟩
    · by_cases hk5 : k₁.val < 5
      · dsimp only [blk] at hk₁ hk₂
        rw [if_neg hk0, dif_pos hk5] at hk₁ hk₂
        let m : Fin 4 := ⟨k₁.val - 1, by omega⟩
        let m0 : Fin 5 := ⟨m.val, by omega⟩
        let m1 : Fin 5 := ⟨m.val + 1, by omega⟩
        let c_lo := c_star + ((m0.val : ℝ) - 2) * ε_star
        let c_hi := c_star + ((m1.val : ℝ) - 2) * ε_star
        have hlo_hi : c_lo < c_hi := by
          have hr : (m1.val : ℝ) = (m0.val : ℝ) + 1 := by
            dsimp [m0, m1]; exact_mod_cast rfl
          dsimp [c_lo, c_hi]; rw [hr]; linarith
        have hc_lo_ge : c_star - 2 * ε_star ≤ c_lo := by
          have hr : (0 : ℝ) ≤ (m0.val : ℝ) := Nat.cast_nonneg _
          dsimp [c_lo]; nlinarith
        have hc_hi_le : c_hi ≤ c_star + 2 * ε_star := by
          have hle4 : m1.val ≤ 4 := by dsimp [m1]; omega
          have hr : (m1.val : ℝ) ≤ 4 := by exact_mod_cast hle4
          dsimp [c_hi]; nlinarith
        obtain ⟨h00_0, h01_0, h10_0, h11_0⟩ := hCutImg m0
        obtain ⟨h00_1, h01_1, h10_1, h11_1⟩ := hCutImg m1
        obtain ⟨t_star, ht_star, hz1_s, hz2_s⟩ :=
          hCollarSep π_f u c_lo c_hi a₀ a₁ b₀ b₁
            (v00 m0) (v01 m0) (v10 m0) (v11 m0)
            (v00 m1) (v01 m1) (v10 m1) (v11 m1) posPar
            hlo_hi hCard_abcd (by linarith) (by linarith) (by linarith) (by linarith)
            h00_0 h01_0 h10_0 h11_0 h00_1 h01_1 h10_1 h11_1
            t'₁ hk₁ t'₂ hk₂ z₁ hz₁ z₂ hz₂ hEq_f
        have hmem_fm : t_star ∈ (List.finRange 4).flatMap (fun x => T1 x ++ T2 x) :=
          List.mem_flatMap.mpr ⟨m, List.mem_finRange m, ht_star⟩
        exact ⟨t_star, List.mem_append_left _ (List.mem_append_right _ hmem_fm), hz1_s, hz2_s⟩
      · dsimp only [blk] at hk₁ hk₂
        rw [if_neg hk0, dif_neg hk5] at hk₁ hk₂
        obtain ⟨t_star, ht_star, hz1_s, hz2_s⟩ := hTopSep t'₁ hk₁ t'₂ hk₂ z₁ hz₁ z₂ hz₂ hEq_f
        exact ⟨t_star, List.mem_append_right _ ht_star, hz1_s, hz2_s⟩
  · obtain ⟨t_star, ht_star, hz2_s, hz1_s⟩ :=
      hCrossSep k₂ k₁ hgt t'₂ hk₂ t'₁ hk₁ z₂ hz₂ z₁ hz₁ hEq_f.symm
    exact ⟨t_star, ht_star, hz1_s, hz2_s⟩


theorem pecs_band_carrier_inj_via_sep_and_compat : ∀ (M : ZHCombMan3) (u : Fin M.n → ℝ) (c_star ε_star : ℝ),
      0 < ε_star →
      (∀ t ∈ M.tets, (zhTetFinset t).card = 4) →
      (∀ v : Fin M.n, u v ∉ Set.Icc (c_star - 2 * ε_star) (c_star + 2 * ε_star)) →
      let N_sl := pecsBandMan M u c_star ε_star
      let π_sl := pecsBandProj M u c_star ε_star
      let O := pecsBandOrigFin M u c_star ε_star
      (∀ t ∈ M.tets, ∀ t' ∈ pecsBandEmitTets M u c_star ε_star t, pecsTetRefinesPos π_sl t' t) →
      (∀ t' ∈ N_sl.tets, ∀ m : Fin 5,
        let c_m := c_star + ((m.val : ℝ) - 2) * ε_star
        ((∀ v' ∈ zhTetFinset t', pecsLinEval u (π_sl (Pi.single v' 1)) ≤ c_m) ∨
         (∀ v' ∈ zhTetFinset t', c_m ≤ pecsLinEval u (π_sl (Pi.single v' 1)))) ∧
        ¬ (∀ v' ∈ zhTetFinset t', pecsLinEval u (π_sl (Pi.single v' 1)) = c_m)) →
      (∀ t' ∈ N_sl.tets, ∀ v : Fin M.n, O v ∈ zhTetFinset t' →
        (u v < c_star - 2 * ε_star ∧
          ∀ v' ∈ zhTetFinset t', pecsLinEval u (π_sl (Pi.single v' 1)) ≤ c_star - 2 * ε_star) ∨
        (c_star + 2 * ε_star < u v ∧
          ∀ v' ∈ zhTetFinset t', c_star + 2 * ε_star ≤ pecsLinEval u (π_sl (Pi.single v' 1)))) →
      Set.InjOn π_sl N_sl.carrier :=
by
  have hSingleTetInj :
      ∀ (a b : ℕ) (π : (Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ))
        (t' : Fin a × Fin a × Fin a × Fin a)
        (t : Fin b × Fin b × Fin b × Fin b),
        pecsTetRefinesPos π t' t →
        ∀ z₁ ∈ zhSimplexCarrier a (zhTetFinset t'),
        ∀ z₂ ∈ zhSimplexCarrier a (zhTetFinset t'),
          π z₁ = π z₂ → z₁ = z₂ := by
    intro a b π t' t hRef z₁ hz₁ z₂ hz₂ hEq
    let pL : (Fin b → ℝ) →ₗ[ℝ] R3 :=
      { toFun := fun w => BraidClosure.mkR3 (w t.2.1) (w t.2.2.1) (w t.2.2.2)
        map_add' := fun x y => by
          ext i; fin_cases i <;> simp [BraidClosure.mkR3, PiLp.add_apply]
        map_smul' := fun r x => by
          ext i; fin_cases i <;> simp [BraidClosure.mkR3, PiLp.smul_apply, smul_eq_mul] }
    let q₀ : R3 := pL (π (Pi.single t'.1 1))
    let q₁ : R3 := pL (π (Pi.single t'.2.1 1))
    let q₂ : R3 := pL (π (Pi.single t'.2.2.1 1))
    let q₃ : R3 := pL (π (Pi.single t'.2.2.2 1))
    let d₁ : R3 := q₁ - q₀
    let d₂ : R3 := q₂ - q₀
    let d₃ : R3 := q₃ - q₀
    have hDetPos : 0 < det3Vec d₁ d₂ d₃ := hRef.2
    have hDetNe : det3Vec d₁ d₂ d₃ ≠ 0 := ne_of_gt hDetPos
    have hne01 : t'.1 ≠ t'.2.1 := by
      intro h
      apply hDetNe
      have hd : d₁ = 0 := by dsimp [d₁, q₁, q₀]; rw [h]; exact sub_self _
      rw [hd]
      simp [det3Vec]
    have hne02 : t'.1 ≠ t'.2.2.1 := by
      intro h
      apply hDetNe
      have hd : d₂ = 0 := by dsimp [d₂, q₂, q₀]; rw [h]; exact sub_self _
      rw [hd]
      simp [det3Vec]
    have hne03 : t'.1 ≠ t'.2.2.2 := by
      intro h
      apply hDetNe
      have hd : d₃ = 0 := by dsimp [d₃, q₃, q₀]; rw [h]; exact sub_self _
      rw [hd]
      simp [det3Vec]
    have hne12 : t'.2.1 ≠ t'.2.2.1 := by
      intro h
      apply hDetNe
      have hd : d₁ = d₂ := by dsimp [d₁, d₂, q₁, q₂]; rw [h]
      rw [hd]
      dsimp [det3Vec]
      ring
    have hne13 : t'.2.1 ≠ t'.2.2.2 := by
      intro h
      apply hDetNe
      have hd : d₁ = d₃ := by dsimp [d₁, d₃, q₁, q₃]; rw [h]
      rw [hd]
      dsimp [det3Vec]
      ring
    have hne23 : t'.2.2.1 ≠ t'.2.2.2 := by
      intro h
      apply hDetNe
      have hd : d₂ = d₃ := by dsimp [d₂, d₃, q₂, q₃]; rw [h]
      rw [hd]
      dsimp [det3Vec]
      ring
    have hSum4 : ∀ w : Fin a → ℝ, w ∈ zhSimplexCarrier a (zhTetFinset t') →
        w t'.1 + w t'.2.1 + w t'.2.2.1 + w t'.2.2.2 = 1 := by
      intro w hw
      have hsub : ∑ i ∈ zhTetFinset t', w i = 1 := by
        rw [← hw.2.1]
        exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hw.2.2 i hi)
      have hm0 : t'.1 ∉ ({t'.2.1, t'.2.2.1, t'.2.2.2} : Finset (Fin a)) := by
        simp [hne01, hne02, hne03]
      have hm1 : t'.2.1 ∉ ({t'.2.2.1, t'.2.2.2} : Finset (Fin a)) := by
        simp [hne12, hne13]
      have hm2 : t'.2.2.1 ∉ ({t'.2.2.2} : Finset (Fin a)) := by
        simp [hne23]
      change ∑ i ∈ ({t'.1, t'.2.1, t'.2.2.1, t'.2.2.2} : Finset (Fin a)), w i = 1 at hsub
      rw [Finset.sum_insert hm0, Finset.sum_insert hm1, Finset.sum_insert hm2,
          Finset.sum_singleton] at hsub
      linarith
    let δ₁ : ℝ := z₁ t'.2.1 - z₂ t'.2.1
    let δ₂ : ℝ := z₁ t'.2.2.1 - z₂ t'.2.2.1
    let δ₃ : ℝ := z₁ t'.2.2.2 - z₂ t'.2.2.2
    have hδ₀ : z₁ t'.1 - z₂ t'.1 = -(δ₁ + δ₂ + δ₃) := by
      have hs1 := hSum4 z₁ hz₁
      have hs2 := hSum4 z₂ hz₂
      dsimp [δ₁, δ₂, δ₃]
      linarith
    have hDiff : z₁ - z₂ =
        δ₁ • (Pi.single t'.2.1 (1 : ℝ) - Pi.single t'.1 (1 : ℝ)) +
        δ₂ • (Pi.single t'.2.2.1 (1 : ℝ) - Pi.single t'.1 (1 : ℝ)) +
        δ₃ • (Pi.single t'.2.2.2 (1 : ℝ) - Pi.single t'.1 (1 : ℝ)) := by
      ext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hi0 : i = t'.1
      · subst hi0
        simp [Pi.single_eq_same, Pi.single_eq_of_ne hne01, Pi.single_eq_of_ne hne02,
              Pi.single_eq_of_ne hne03, hδ₀]
        ring
      · by_cases hi1 : i = t'.2.1
        · subst hi1
          simp [Pi.single_eq_same, Pi.single_eq_of_ne hi0,
                Pi.single_eq_of_ne hne12, Pi.single_eq_of_ne hne13]
          dsimp [δ₁]
        · by_cases hi2 : i = t'.2.2.1
          · subst hi2
            simp [Pi.single_eq_same, Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hi1,
                  Pi.single_eq_of_ne hne23]
            dsimp [δ₂]
          · by_cases hi3 : i = t'.2.2.2
            · subst hi3
              simp [Pi.single_eq_same, Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hi1,
                    Pi.single_eq_of_ne hi2]
              dsimp [δ₃]
            · have hnot : i ∉ zhTetFinset t' := by
                change i ∉ ({t'.1, t'.2.1, t'.2.2.1, t'.2.2.2} : Finset (Fin a))
                simp [hi0, hi1, hi2, hi3]
              rw [hz₁.2.2 i hnot, hz₂.2.2 i hnot]
              simp [Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hi1,
                    Pi.single_eq_of_ne hi2, Pi.single_eq_of_ne hi3]
    have hV0 : δ₁ • d₁ + δ₂ • d₂ + δ₃ • d₃ = 0 := by
      have h0 : pL (π (z₁ - z₂)) = 0 := by rw [map_sub, hEq, sub_self, map_zero]
      rw [hDiff] at h0
      simpa only [map_add, map_sub, map_smul, d₁, d₂, d₃, q₀, q₁, q₂, q₃] using h0
    let V : R3 := δ₁ • d₁ + δ₂ • d₂ + δ₃ • d₃
    have hV_coord : ∀ j : Fin 3, V j = δ₁ * d₁ j + δ₂ * d₂ j + δ₃ * d₃ j := fun _ => rfl
    have hV_zero : ∀ j : Fin 3, V j = 0 := fun j => by
      change (δ₁ • d₁ + δ₂ • d₂ + δ₃ • d₃) j = 0
      rw [hV0]
      rfl
    have hCramer1 : δ₁ * det3Vec d₁ d₂ d₃ = 0 := by
      calc δ₁ * det3Vec d₁ d₂ d₃
          = det3Vec V d₂ d₃ := by
              dsimp [det3Vec]
              rw [hV_coord 0, hV_coord 1, hV_coord 2]
              ring
        _ = 0 := by
              dsimp [det3Vec]
              rw [hV_zero 0, hV_zero 1, hV_zero 2]
              ring
    have hCramer2 : δ₂ * det3Vec d₁ d₂ d₃ = 0 := by
      calc δ₂ * det3Vec d₁ d₂ d₃
          = det3Vec d₁ V d₃ := by
              dsimp [det3Vec]
              rw [hV_coord 0, hV_coord 1, hV_coord 2]
              ring
        _ = 0 := by
              dsimp [det3Vec]
              rw [hV_zero 0, hV_zero 1, hV_zero 2]
              ring
    have hCramer3 : δ₃ * det3Vec d₁ d₂ d₃ = 0 := by
      calc δ₃ * det3Vec d₁ d₂ d₃
          = det3Vec d₁ d₂ V := by
              dsimp [det3Vec]
              rw [hV_coord 0, hV_coord 1, hV_coord 2]
              ring
        _ = 0 := by
              dsimp [det3Vec]
              rw [hV_zero 0, hV_zero 1, hV_zero 2]
              ring
    have hδ1_0 : δ₁ = 0 := (mul_eq_zero.mp hCramer1).resolve_right hDetNe
    have hδ2_0 : δ₂ = 0 := (mul_eq_zero.mp hCramer2).resolve_right hDetNe
    have hδ3_0 : δ₃ = 0 := (mul_eq_zero.mp hCramer3).resolve_right hDetNe
    have hSub0 : z₁ - z₂ = 0 := by
      rw [hDiff, hδ1_0, hδ2_0, hδ3_0]
      simp
    exact sub_eq_zero.mp hSub0

  have hPartition4 :
      ∀ (n : ℕ) (s : Finset (Fin n)) (P Q : Fin n → Prop),
        s.card = 4 →
        (∀ v ∈ s, P v ∨ Q v) →
        (∃ a₀ a₁ a₂ : Fin n,
          a₀ ∈ s ∧ a₁ ∈ s ∧ a₂ ∈ s ∧ a₀ < a₁ ∧ a₁ < a₂ ∧ P a₀ ∧ P a₁ ∧ P a₂) ∨
        (∃ b₀ b₁ b₂ : Fin n,
          b₀ ∈ s ∧ b₁ ∈ s ∧ b₂ ∈ s ∧ b₀ < b₁ ∧ b₁ < b₂ ∧ Q b₀ ∧ Q b₁ ∧ Q b₂) ∨
        (∃ a₀ a₁ b₀ b₁ : Fin n,
          a₀ ∈ s ∧ a₁ ∈ s ∧ b₀ ∈ s ∧ b₁ ∈ s ∧
          a₀ < a₁ ∧ b₀ < b₁ ∧ P a₀ ∧ P a₁ ∧ Q b₀ ∧ Q b₁) := by
    intro n s P Q hs hPQ
    classical
    let L : List (Fin n) := (List.finRange n).filter (fun v => decide (v ∈ s))
    have hNodup : L.Nodup := (List.nodup_finRange n).filter _
    have hSort : List.Pairwise (· < ·) L := (List.pairwise_lt_finRange n).filter _
    have hToFin : L.toFinset = s := by
      ext v
      simp [L]
    have hLen : L.length = 4 := by
      rw [← List.toFinset_card_of_nodup hNodup, hToFin, hs]
    rcases L with _ | ⟨v₀, _ | ⟨v₁, _ | ⟨v₂, _ | ⟨v₃, _ | ⟨v₄, tl⟩⟩⟩⟩⟩
    · simp at hLen
    · simp at hLen
    · simp at hLen
    · simp at hLen
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hSort
      rcases hSort with ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23, _⟩
      have hv₀ : v₀ ∈ s := by rw [← hToFin]; simp
      have hv₁ : v₁ ∈ s := by rw [← hToFin]; simp
      have hv₂ : v₂ ∈ s := by rw [← hToFin]; simp
      have hv₃ : v₃ ∈ s := by rw [← hToFin]; simp
      rcases hPQ v₀ hv₀ with hp0 | hq0 <;>
      rcases hPQ v₁ hv₁ with hp1 | hq1 <;>
      rcases hPQ v₂ hv₂ with hp2 | hq2 <;>
      rcases hPQ v₃ hv₃ with hp3 | hq3
      · exact Or.inl ⟨v₀, v₁, v₂, hv₀, hv₁, hv₂, h01, h12, hp0, hp1, hp2⟩
      · exact Or.inl ⟨v₀, v₁, v₂, hv₀, hv₁, hv₂, h01, h12, hp0, hp1, hp2⟩
      · exact Or.inl ⟨v₀, v₁, v₃, hv₀, hv₁, hv₃, h01, h13, hp0, hp1, hp3⟩
      · exact Or.inr (Or.inr ⟨v₀, v₁, v₂, v₃, hv₀, hv₁, hv₂, hv₃, h01, h23, hp0, hp1, hq2, hq3⟩)
      · exact Or.inl ⟨v₀, v₂, v₃, hv₀, hv₂, hv₃, h02, h23, hp0, hp2, hp3⟩
      · exact Or.inr (Or.inr ⟨v₀, v₂, v₁, v₃, hv₀, hv₂, hv₁, hv₃, h02, h13, hp0, hp2, hq1, hq3⟩)
      · exact Or.inr (Or.inr ⟨v₀, v₃, v₁, v₂, hv₀, hv₃, hv₁, hv₂, h03, h12, hp0, hp3, hq1, hq2⟩)
      · exact Or.inr (Or.inl ⟨v₁, v₂, v₃, hv₁, hv₂, hv₃, h12, h23, hq1, hq2, hq3⟩)
      · exact Or.inl ⟨v₁, v₂, v₃, hv₁, hv₂, hv₃, h12, h23, hp1, hp2, hp3⟩
      · exact Or.inr (Or.inr ⟨v₁, v₂, v₀, v₃, hv₁, hv₂, hv₀, hv₃, h12, h03, hp1, hp2, hq0, hq3⟩)
      · exact Or.inr (Or.inr ⟨v₁, v₃, v₀, v₂, hv₁, hv₃, hv₀, hv₂, h13, h02, hp1, hp3, hq0, hq2⟩)
      · exact Or.inr (Or.inl ⟨v₀, v₂, v₃, hv₀, hv₂, hv₃, h02, h23, hq0, hq2, hq3⟩)
      · exact Or.inr (Or.inr ⟨v₂, v₃, v₀, v₁, hv₂, hv₃, hv₀, hv₁, h23, h01, hp2, hp3, hq0, hq1⟩)
      · exact Or.inr (Or.inl ⟨v₀, v₁, v₃, hv₀, hv₁, hv₃, h01, h13, hq0, hq1, hq3⟩)
      · exact Or.inr (Or.inl ⟨v₀, v₁, v₂, hv₀, hv₁, hv₂, h01, h12, hq0, hq1, hq2⟩)
      · exact Or.inr (Or.inl ⟨v₀, v₁, v₂, hv₀, hv₁, hv₂, h01, h12, hq0, hq1, hq2⟩)
    · simp at hLen

  intro M u c_star ε_star hε hCard4 hAvoid N_sl π_sl O hRef_emit hSignDef hOrigIso z₁ hz₁ z₂ hz₂ hEq
  rcases hz₁ with ⟨t'₁, ht'₁_mem, hz₁_simp⟩
  rcases hz₂ with ⟨t'₂, ht'₂_mem, hz₂_simp⟩
  have ht'₁_fm : t'₁ ∈ M.tets.flatMap (pecsBandEmitTets M u c_star ε_star) := ht'₁_mem
  have ht'₂_fm : t'₂ ∈ M.tets.flatMap (pecsBandEmitTets M u c_star ε_star) := ht'₂_mem
  obtain ⟨t₁, ht₁, ht'₁⟩ := List.mem_flatMap.mp ht'₁_fm
  obtain ⟨t₂, ht₂, ht'₂⟩ := List.mem_flatMap.mp ht'₂_fm
  have hπ_z₁ : π_sl z₁ ∈ zhSimplexCarrier M.n (zhTetFinset t₁) :=
    (hRef_emit t₁ ht₁ t'₁ ht'₁).1 ⟨z₁, hz₁_simp, rfl⟩
  have hπ_z₂ : π_sl z₂ ∈ zhSimplexCarrier M.n (zhTetFinset t₁) := by
    rwa [← hEq]
  obtain ⟨t''₁, ht''₁, hz₂_t1⟩ :=
    pecs_band_emit_cross_tet_compat M u c_star ε_star hε hCard4 hAvoid
      hSignDef hOrigIso t₁ ht₁ t₂ ht₂ t'₂ ht'₂ z₂ hz₂_simp hπ_z₂
  have hPQ : ∀ v ∈ zhTetFinset t₁,
      u v < c_star - 2 * ε_star ∨ c_star + 2 * ε_star < u v := by
    intro v _
    have hv := hAvoid v
    rw [Set.mem_Icc, not_and_or] at hv
    rcases hv with hlt | hgt
    · exact Or.inl (not_le.mp hlt)
    · exact Or.inr (not_le.mp hgt)
  have hCommon : ∃ t_star ∈ pecsBandEmitTets M u c_star ε_star t₁,
      z₁ ∈ zhSimplexCarrier N_sl.n (zhTetFinset t_star) ∧
      z₂ ∈ zhSimplexCarrier N_sl.n (zhTetFinset t_star) := by
    rcases hPartition4 M.n (zhTetFinset t₁)
        (fun v => u v < c_star - 2 * ε_star)
        (fun v => c_star + 2 * ε_star < u v)
        (hCard4 t₁ ht₁) hPQ with hNeg3 | hPos3 | hBal22
    · exact pecs_band_emit_unbalanced_common_tet M u c_star ε_star hε hCard4 hAvoid
        t₁ ht₁ (Or.inl hNeg3) t'₁ ht'₁ t''₁ ht''₁ z₁ hz₁_simp z₂ hz₂_t1 hEq
    · exact pecs_band_emit_unbalanced_common_tet M u c_star ε_star hε hCard4 hAvoid
        t₁ ht₁ (Or.inr hPos3) t'₁ ht'₁ t''₁ ht''₁ z₁ hz₁_simp z₂ hz₂_t1 hEq
    · exact pecs_band_emit_balanced22_common_tet M u c_star ε_star hε hCard4 hAvoid
        t₁ ht₁ hBal22 t'₁ ht'₁ t''₁ ht''₁ z₁ hz₁_simp z₂ hz₂_t1 hEq
  obtain ⟨t_star, ht_star, hz₁_star, hz₂_star⟩ := hCommon
  exact hSingleTetInj N_sl.n M.n π_sl t_star t₁
    (hRef_emit t₁ ht₁ t_star ht_star) z₁ hz₁_star z₂ hz₂_star hEq


theorem pecs_band_carrier_bij_and_pos_refinement : ∀ (M : ZHCombMan3) (u : Fin M.n → ℝ) (c_star ε_star : ℝ),
      0 < ε_star →
      M.tets ≠ [] →
      (M.tets.map zhTetFinset).Nodup →
      (∀ t ∈ M.tets, (zhTetFinset t).card = 4) →
      (∀ v : Fin M.n, ∃ t ∈ M.tets, v ∈ zhTetFinset t) →
      (∀ v : Fin M.n, u v ∉ Set.Icc (c_star - 2 * ε_star) (c_star + 2 * ε_star)) →
      let N_sl := pecsBandMan M u c_star ε_star
      let π_sl := pecsBandProj M u c_star ε_star
      let R := (pecsBandCrossEdges M u c_star ε_star).length
      let C := pecsBandCutFin M u c_star ε_star
      let O := pecsBandOrigFin M u c_star ε_star
      N_sl.tets ≠ [] ∧
      (N_sl.tets.map zhTetFinset).Nodup ∧
      (∀ t' ∈ N_sl.tets, (zhTetFinset t').card = 4) ∧
      (∀ v' : Fin N_sl.n, ∃ t' ∈ N_sl.tets, v' ∈ zhTetFinset t') ∧
      (∀ t' ∈ N_sl.tets, ∃ t ∈ M.tets, pecsTetRefinesPos π_sl t' t) ∧
      Set.InjOn π_sl N_sl.carrier ∧
      π_sl '' N_sl.carrier = M.carrier ∧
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
  intro M u c_star ε_star hε hNe hNodup hCard4 hNoOrph hAvoid N_sl π_sl R C O
  obtain ⟨hN_ne, hLocNodup, hN_card4, hN_no_orphan, hSignDef, hUnsplitFace, hOrigIso,
          hLink2, hTri2Prism, hCollarCover⟩ :=
    pecs_band_skeleton_sign_and_prism_anatomy M u c_star ε_star hε hNe hCard4 hNoOrph hAvoid
  obtain ⟨hRef_emit, hN_nodup_imp⟩ :=
    pecs_band_pos_refinement_and_global_nodup M u c_star ε_star hε hNodup hCard4 hAvoid
  have hN_nodup : (N_sl.tets.map zhTetFinset).Nodup := hN_nodup_imp hLocNodup
  have hRef : ∀ t' ∈ N_sl.tets, ∃ t ∈ M.tets, pecsTetRefinesPos π_sl t' t := by
    intro t' ht'
    have ht'_fm : t' ∈ M.tets.flatMap (pecsBandEmitTets M u c_star ε_star) := ht'
    obtain ⟨t, ht, ht'_emit⟩ := List.mem_flatMap.mp ht'_fm
    exact ⟨t, ht, hRef_emit t ht t' ht'_emit⟩
  have hImg : π_sl '' N_sl.carrier = M.carrier :=
    pecs_band_carrier_surj_via_sector_fan M u c_star ε_star hε hCard4 hAvoid
      (fun t ht t' ht' => (hRef_emit t ht t' ht').1)
  have hInj : Set.InjOn π_sl N_sl.carrier :=
    pecs_band_carrier_inj_via_sep_and_compat M u c_star ε_star hε hCard4 hAvoid
      hRef_emit hSignDef hOrigIso
  exact ⟨hN_ne, hN_nodup, hN_card4, hN_no_orphan, hRef, hInj, hImg,
    hSignDef, hUnsplitFace, hOrigIso, hLink2, hTri2Prism, hCollarCover⟩

