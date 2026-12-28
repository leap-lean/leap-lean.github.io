import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part04

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem fc1bw_vertex_stars_and_pseudo_disk2 : ∀ (M : ℕ), 6 ≤ M → FC1bwStarAndPseudoSpec M :=
by
  intro M _hM6
  let Nv : ℕ := fc1bwNumVerts M
  let dx : Fin 6 → ℕ := ![0, 1, 2, 2, 1, 0]
  let dy : Fin 6 → ℕ := ![0, 0, 0, 2, 2, 2]
  let stepXZ : Fin 6 → ℤ := ![-1, 1, 2, 1, -1, -2]
  let stepYZ : Fin 6 → ℤ := ![-2, -2, 0, 2, 2, 0]
  let cellX : Fin M × Fin M → ℤ := fun c => 2 * (c.1.val : ℤ) + ((c.2.val % 2 : ℕ) : ℤ)
  let cellY : Fin M × Fin M → ℤ := fun c => 2 * (c.2.val : ℤ)

  
  have hMkVert_inj : ∀ {hx₁ hy₁ hx₂ hy₂ : ℕ},
      hx₁ < 2 * M + 2 → hy₁ < 2 * M + 1 →
      hx₂ < 2 * M + 2 → hy₂ < 2 * M + 1 →
      fc1bwMkVert M hx₁ hy₁ = fc1bwMkVert M hx₂ hy₂ →
      hx₁ = hx₂ ∧ hy₁ = hy₂ := by
    intro hx₁ hy₁ hx₂ hy₂ h₁x h₁y h₂x h₂y hEq
    have hVal : hx₁ + (2 * M + 2) * hy₁ = hx₂ + (2 * M + 2) * hy₂ := by
      have hv := congrArg Fin.val hEq
      simp only [fc1bwMkVert, h₁x, h₁y, h₂x, h₂y, and_self, ↓reduceDIte] at hv
      exact hv
    have hyEq : hy₁ = hy₂ := by
      rcases lt_trichotomy hy₁ hy₂ with hlt | heq | hgt
      · exfalso
        have hle : (2 * M + 2) * (hy₁ + 1) ≤ (2 * M + 2) * hy₂ := Nat.mul_le_mul_left _ hlt
        nlinarith
      · exact heq
      · exfalso
        have hle : (2 * M + 2) * (hy₂ + 1) ≤ (2 * M + 2) * hy₁ := Nat.mul_le_mul_left _ hgt
        nlinarith
    subst hyEq
    exact ⟨by omega, rfl⟩

  have hDxLe : ∀ r : Fin 6, dx r ≤ 2 := by
    intro r; fin_cases r <;> simp [dx]
  have hDyEven : ∀ r : Fin 6, dy r = 0 ∨ dy r = 2 := by
    intro r; fin_cases r <;> simp [dy]

  have hPerimFormula : ∀ (c : Fin M × Fin M) (r : Fin 6),
      fc1bwPerimVert M c r =
        fc1bwMkVert M (2 * c.1.val + c.2.val % 2 + dx r) (2 * c.2.val + dy r) := by
    intro c r
    fin_cases r <;> simp [fc1bwPerimVert, dx, dy]

  have hCellInj : ∀ (c₁ c₂ : Fin M × Fin M),
      (cellX c₁ = cellX c₂ ∧ cellY c₁ = cellY c₂) ↔ c₁ = c₂ := by
    intro c₁ c₂
    constructor
    · rintro ⟨hx, hy⟩
      dsimp only [cellX, cellY] at hx hy
      have hc2 : c₁.2.val = c₂.2.val := by omega
      rw [hc2] at hx
      have hc1 : c₁.1.val = c₂.1.val := by omega
      exact Prod.ext (Fin.ext hc1) (Fin.ext hc2)
    · rintro rfl
      exact ⟨rfl, rfl⟩

  have hCellParity : ∀ c : Fin M × Fin M, (cellX c + (c.2.val : ℤ)) % 2 = 0 := by
    intro c
    dsimp only [cellX]
    omega

  have hCenInj : Function.Injective (fc1bwCenVert M) := by
    intro c₁ c₂ hEq
    have h1 := c₁.1.isLt; have h2 := c₁.2.isLt
    have h3 := c₂.1.isLt; have h4 := c₂.2.isLt
    obtain ⟨hx, hy⟩ := hMkVert_inj (by omega) (by omega) (by omega) (by omega) hEq
    have hc2 : c₁.2.val = c₂.2.val := by omega
    rw [hc2] at hx
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext hc2)

  have hCenNePerim : ∀ (c₁ c₂ : Fin M × Fin M) (r : Fin 6),
      fc1bwCenVert M c₁ ≠ fc1bwPerimVert M c₂ r := by
    intro c₁ c₂ r hEq
    rw [hPerimFormula] at hEq
    have h1 := c₁.1.isLt; have h2 := c₁.2.isLt
    have h3 := c₂.1.isLt; have h4 := c₂.2.isLt
    have hdx := hDxLe r
    rcases hDyEven r with hdy | hdy <;> {
      obtain ⟨_, hy⟩ := hMkVert_inj (by omega) (by omega) (by omega) (by omega) hEq
      omega
    }

  have hPerimEq_iff : ∀ (b₁ b₂ : Fin M × Fin M) (s₁ s₂ : Fin 6),
      fc1bwPerimVert M b₁ s₁ = fc1bwPerimVert M b₂ s₂ ↔
        (cellX b₁ + (dx s₁ : ℤ) = cellX b₂ + (dx s₂ : ℤ) ∧
         cellY b₁ + (dy s₁ : ℤ) = cellY b₂ + (dy s₂ : ℤ)) := by
    intro b₁ b₂ s₁ s₂
    rw [hPerimFormula, hPerimFormula]
    have h1 := b₁.1.isLt; have h2 := b₁.2.isLt
    have h3 := b₂.1.isLt; have h4 := b₂.2.isLt
    have hdx1 := hDxLe s₁; have hdx2 := hDxLe s₂
    have hdy1 : dy s₁ ≤ 2 := by rcases hDyEven s₁ with h | h <;> omega
    have hdy2 : dy s₂ ≤ 2 := by rcases hDyEven s₂ with h | h <;> omega
    constructor
    · intro hEq
      obtain ⟨hx, hy⟩ := hMkVert_inj (by omega) (by omega) (by omega) (by omega) hEq
      dsimp only [cellX, cellY]
      omega
    · rintro ⟨hx, hy⟩
      dsimp only [cellX, cellY] at hx hy
      have hxN : 2 * b₁.1.val + b₁.2.val % 2 + dx s₁ =
          2 * b₂.1.val + b₂.2.val % 2 + dx s₂ := by omega
      have hyN : 2 * b₁.2.val + dy s₁ = 2 * b₂.2.val + dy s₂ := by omega
      rw [hxN, hyN]

  have hPerimInj : ∀ c : Fin M × Fin M, Function.Injective (fc1bwPerimVert M c) := by
    intro c r₁ r₂ hEq
    rw [hPerimEq_iff] at hEq
    have h1 : (dx r₁ : ℤ) = (dx r₂ : ℤ) := by linarith [hEq.1]
    have h2 : (dy r₁ : ℤ) = (dy r₂ : ℤ) := by linarith [hEq.2]
    fin_cases r₁ <;> fin_cases r₂ <;> simp [dx, dy] at h1 h2 <;> rfl

  
  have hNext6_ne : ∀ r : Fin 6, fc1bwNext6 r ≠ r := by decide
  have hPrev6_ne : ∀ r : Fin 6, fc1bwPrev6 r ≠ r := by decide
  have hNextPrev6 : ∀ r : Fin 6, fc1bwNext6 (fc1bwPrev6 r) = r := by decide
  have hPrevNext6 : ∀ r : Fin 6, fc1bwPrev6 (fc1bwNext6 r) = r := by decide

  have hBrickTri_card : ∀ (c : Fin M × Fin M) (r : Fin 6),
      (fc1bwBrickTri M c r).card = 3 := by
    intro c r
    unfold fc1bwBrickTri
    have hne12 : fc1bwCenVert M c ≠ fc1bwPerimVert M c r := hCenNePerim c c r
    have hne13 : fc1bwCenVert M c ≠ fc1bwPerimVert M c (fc1bwNext6 r) :=
      hCenNePerim c c (fc1bwNext6 r)
    have hne23 : fc1bwPerimVert M c r ≠ fc1bwPerimVert M c (fc1bwNext6 r) :=
      fun h => hNext6_ne r (hPerimInj c h).symm
    have hnotMem : fc1bwCenVert M c ∉
        ({fc1bwPerimVert M c r, fc1bwPerimVert M c (fc1bwNext6 r)} : Finset (Fin Nv)) := by
      simp [hne12, hne13]
    rw [Finset.card_insert_of_notMem hnotMem, Finset.card_pair hne23]

  have hFinEdge_inj : ∀ r₁ r₂ : Fin 6,
      (r₁ = r₂ ∨ r₁ = fc1bwNext6 r₂) →
      (fc1bwNext6 r₁ = r₂ ∨ fc1bwNext6 r₁ = fc1bwNext6 r₂) →
      r₁ = r₂ := by decide

  have hBrickTri_inj : ∀ (c₁ c₂ : Fin M × Fin M) (r₁ r₂ : Fin 6),
      fc1bwBrickTri M c₁ r₁ = fc1bwBrickTri M c₂ r₂ ↔ c₁ = c₂ ∧ r₁ = r₂ := by
    intro c₁ c₂ r₁ r₂
    constructor
    · intro hEq
      have hMemCen : fc1bwCenVert M c₁ ∈ fc1bwBrickTri M c₂ r₂ := by
        rw [← hEq]; simp [fc1bwBrickTri]
      simp only [fc1bwBrickTri, Finset.mem_insert, Finset.mem_singleton] at hMemCen
      have hcEq : c₁ = c₂ := by
        rcases hMemCen with h | h | h
        · exact hCenInj h
        · exact False.elim (hCenNePerim c₁ c₂ r₂ h)
        · exact False.elim (hCenNePerim c₁ c₂ (fc1bwNext6 r₂) h)
      subst hcEq
      have hp1 : fc1bwPerimVert M c₁ r₁ ∈ fc1bwBrickTri M c₁ r₂ := by
        rw [← hEq]; simp [fc1bwBrickTri]
      have hp2 : fc1bwPerimVert M c₁ (fc1bwNext6 r₁) ∈ fc1bwBrickTri M c₁ r₂ := by
        rw [← hEq]; simp [fc1bwBrickTri]
      simp only [fc1bwBrickTri, Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
      have hr1 : r₁ = r₂ ∨ r₁ = fc1bwNext6 r₂ := by
        rcases hp1 with h | h | h
        · exact False.elim (hCenNePerim c₁ c₁ r₁ h.symm)
        · exact Or.inl (hPerimInj c₁ h)
        · exact Or.inr (hPerimInj c₁ h)
      have hr2 : fc1bwNext6 r₁ = r₂ ∨ fc1bwNext6 r₁ = fc1bwNext6 r₂ := by
        rcases hp2 with h | h | h
        · exact False.elim (hCenNePerim c₁ c₁ (fc1bwNext6 r₁) h.symm)
        · exact Or.inl (hPerimInj c₁ h)
        · exact Or.inr (hPerimInj c₁ h)
      exact ⟨rfl, hFinEdge_inj r₁ r₂ hr1 hr2⟩
    · rintro ⟨rfl, rfl⟩
      rfl

  have hSorted_mem : ∀ (S : Finset (Fin M × Fin M)) (c : Fin M × Fin M),
      c ∈ fc1bwSortedCells M S ↔ c ∈ S := by
    intro S c
    unfold fc1bwSortedCells
    rw [List.mem_filter, decide_eq_true_eq]
    refine ⟨fun h => h.2, fun hc => ⟨?_, hc⟩⟩
    rw [List.mem_flatMap]
    exact ⟨c.2, List.mem_finRange c.2, List.mem_map.mpr ⟨c.1, List.mem_finRange c.1, Prod.eta c⟩⟩

  have hSorted_nodup : ∀ S : Finset (Fin M × Fin M), (fc1bwSortedCells M S).Nodup := by
    intro S
    unfold fc1bwSortedCells
    refine List.Nodup.filter _ (List.nodup_flatMap.mpr ⟨?_, ?_⟩)
    · intro j _
      exact (List.nodup_finRange M).map (fun i₁ i₂ h => (Prod.mk.inj h).1)
    · refine (List.nodup_finRange M).pairwise_of_forall_ne ?_
      intro j₁ _ j₂ _ hjNe x hx₁ hx₂
      rcases List.mem_map.mp hx₁ with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hx₂ with ⟨_, _, hEq⟩
      exact hjNe (Prod.mk.inj hEq).2.symm

  have hTris_mem : ∀ (S : Finset (Fin M × Fin M)) (f : Finset (Fin Nv)),
      f ∈ fc1bwTris M S ↔ ∃ c ∈ S, ∃ r : Fin 6, f = fc1bwBrickTri M c r := by
    intro S f
    unfold fc1bwTris
    simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and, hSorted_mem]
    constructor
    · rintro ⟨c, hc, r, rfl⟩; exact ⟨c, hc, r, rfl⟩
    · rintro ⟨c, hc, r, rfl⟩; exact ⟨c, hc, r, rfl⟩

  have hTris_nodup : ∀ S : Finset (Fin M × Fin M), (fc1bwTris M S).Nodup := by
    intro S
    unfold fc1bwTris
    refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
    · intro c _
      exact (List.nodup_finRange 6).map (fun r₁ r₂ h => ((hBrickTri_inj c c r₁ r₂).mp h).2)
    · refine (hSorted_nodup S).pairwise_of_forall_ne ?_
      intro c₁ _ c₂ _ hcNe f hf₁ hf₂
      rcases List.mem_map.mp hf₁ with ⟨r₁, _, rfl⟩
      rcases List.mem_map.mp hf₂ with ⟨r₂, _, hEq⟩
      exact hcNe ((hBrickTri_inj c₁ c₂ r₁ r₂).mp hEq.symm).1

  have hVerts_mem : ∀ (S : Finset (Fin M × Fin M)) (v : Fin Nv),
      v ∈ surf2Verts Nv (fc1bwTris M S) ↔
        ∃ c ∈ S, v = fc1bwCenVert M c ∨ ∃ r : Fin 6, v = fc1bwPerimVert M c r := by
    intro S v
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and, hTris_mem]
    constructor
    · rintro ⟨f, ⟨c, hc, r, rfl⟩, hv⟩
      simp only [fc1bwBrickTri, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact ⟨c, hc, Or.inl rfl⟩
      · exact ⟨c, hc, Or.inr ⟨r, rfl⟩⟩
      · exact ⟨c, hc, Or.inr ⟨fc1bwNext6 r, rfl⟩⟩
    · rintro ⟨c, hc, rfl | ⟨r, rfl⟩⟩
      · exact ⟨fc1bwBrickTri M c 0, ⟨c, hc, 0, rfl⟩, by simp [fc1bwBrickTri]⟩
      · exact ⟨fc1bwBrickTri M c r, ⟨c, hc, r, rfl⟩, by simp [fc1bwBrickTri]⟩

  have hEdges_mem : ∀ (S : Finset (Fin M × Fin M)) (e : Finset (Fin Nv)),
      e ∈ surf2Edges Nv (fc1bwTris M S) ↔
        ∃ c ∈ S, ∃ r : Fin 6,
          e = {fc1bwCenVert M c, fc1bwPerimVert M c r} ∨ e = fc1bwPerimEdge M c r := by
    intro S e
    simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and, hTris_mem]
    constructor
    · rintro ⟨hcard, f, ⟨c, hc, r, rfl⟩, heSub⟩
      rcases Finset.card_eq_two.mp hcard with ⟨x, y, hxy, rfl⟩
      have hx : x ∈ fc1bwBrickTri M c r := heSub (by simp)
      have hy : y ∈ fc1bwBrickTri M c r := heSub (by simp)
      simp only [fc1bwBrickTri, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact False.elim (hxy rfl)
      · exact ⟨c, hc, r, Or.inl rfl⟩
      · exact ⟨c, hc, fc1bwNext6 r, Or.inl rfl⟩
      · exact ⟨c, hc, r, Or.inl (Finset.pair_comm _ _)⟩
      · exact False.elim (hxy rfl)
      · exact ⟨c, hc, r, Or.inr rfl⟩
      · exact ⟨c, hc, fc1bwNext6 r, Or.inl (Finset.pair_comm _ _)⟩
      · exact ⟨c, hc, r, Or.inr (Finset.pair_comm _ _)⟩
      · exact False.elim (hxy rfl)
    · rintro ⟨c, hc, r, rfl | rfl⟩
      · refine ⟨Finset.card_pair (hCenNePerim c c r),
          fc1bwBrickTri M c r, ⟨c, hc, r, rfl⟩, ?_⟩
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        simp only [fc1bwBrickTri, Finset.mem_insert, Finset.mem_singleton]
        rcases hu with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · have hne : fc1bwPerimVert M c r ≠ fc1bwPerimVert M c (fc1bwNext6 r) :=
          fun h => hNext6_ne r (hPerimInj c h).symm
        refine ⟨Finset.card_pair hne,
          fc1bwBrickTri M c r, ⟨c, hc, r, rfl⟩, ?_⟩
        intro u hu
        simp only [fc1bwPerimEdge, Finset.mem_insert, Finset.mem_singleton] at hu
        simp only [fc1bwBrickTri, Finset.mem_insert, Finset.mem_singleton]
        exact Or.inr hu

  
  have hAdjAt_iff : ∀ (c₁ c₂ : Fin M × Fin M) (r : Fin 6),
      fc1bwAdjAt M c₁ r c₂ ↔
        (cellX c₂ = cellX c₁ + stepXZ r ∧ cellY c₂ = cellY c₁ + stepYZ r) := by
    intro c₁ c₂ r
    rcases Nat.mod_two_eq_zero_or_one c₁.2.val with hev | hodd
    · have hb : (c₁.2.val % 2 == 1) = false := by simp [hev]
      fin_cases r <;> simp only [fc1bwAdjAt, fc1bwStep, hb, cellX, cellY, stepXZ, stepYZ] <;>
        simp <;> omega
    · have hb : (c₁.2.val % 2 == 1) = true := by simp [hodd]
      fin_cases r <;> simp only [fc1bwAdjAt, fc1bwStep, hb, cellX, cellY, stepXZ, stepYZ] <;>
        simp <;> omega

  have hStepOpp : ∀ r : Fin 6,
      stepXZ (fc1bwOpp6 r) = -stepXZ r ∧ stepYZ (fc1bwOpp6 r) = -stepYZ r := by
    dsimp only [stepXZ, stepYZ]
    decide

  have hAdjSymm : ∀ (c₁ c₂ : Fin M × Fin M) (r : Fin 6),
      fc1bwAdjAt M c₁ r c₂ ↔ fc1bwAdjAt M c₂ (fc1bwOpp6 r) c₁ := by
    intro c₁ c₂ r
    rw [hAdjAt_iff, hAdjAt_iff]
    obtain ⟨hox, hoy⟩ := hStepOpp r
    rw [hox, hoy]
    omega

  have hIntNbrOfAdj : ∀ (x y : Fin M × Fin M) (r : Fin 6),
      fc1bwAdjAt M x r y → fc1bwIntNbr M x r = y := by
    intro x y r hAdj
    rcases hAdj with ⟨h1, h2⟩
    have hy1 := y.1.isLt; have hy2 := y.2.isLt
    have hCond : 0 ≤ (x.1.val : ℤ) + (fc1bwStep (x.2.val % 2 == 1) r).1 ∧
        (x.1.val : ℤ) + (fc1bwStep (x.2.val % 2 == 1) r).1 < (M : ℤ) ∧
        0 ≤ (x.2.val : ℤ) + (fc1bwStep (x.2.val % 2 == 1) r).2 ∧
        (x.2.val : ℤ) + (fc1bwStep (x.2.val % 2 == 1) r).2 < (M : ℤ) := by omega
    unfold fc1bwIntNbr
    rw [dite_eq_left_of_eq_true (eq_true hCond)]
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))

  have hStepBound : ∀ (b : Bool) (r : Fin 6),
      -1 ≤ (fc1bwStep b r).1 ∧ (fc1bwStep b r).1 ≤ 1 ∧
      -1 ≤ (fc1bwStep b r).2 ∧ (fc1bwStep b r).2 ≤ 1 := by
    intro b r
    fin_cases r <;> cases b <;> simp [fc1bwStep]

  have hIntAdjNbr : ∀ c ∈ fc1bwIntCells M, ∀ r : Fin 6,
      fc1bwAdjAt M c r (fc1bwIntNbr M c r) := by
    intro c hc r
    simp only [fc1bwIntCells, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    obtain ⟨hd1a, hd1b, hd2a, hd2b⟩ := hStepBound (c.2.val % 2 == 1) r
    have hCond : 0 ≤ (c.1.val : ℤ) + (fc1bwStep (c.2.val % 2 == 1) r).1 ∧
        (c.1.val : ℤ) + (fc1bwStep (c.2.val % 2 == 1) r).1 < (M : ℤ) ∧
        0 ≤ (c.2.val : ℤ) + (fc1bwStep (c.2.val % 2 == 1) r).2 ∧
        (c.2.val : ℤ) + (fc1bwStep (c.2.val % 2 == 1) r).2 < (M : ℤ) := by omega
    unfold fc1bwAdjAt fc1bwIntNbr
    rw [dite_eq_left_of_eq_true (eq_true hCond)]
    dsimp
    exact ⟨by omega, by omega⟩

  have hIntAdjIff : ∀ c ∈ fc1bwIntCells M, ∀ (r : Fin 6) (c' : Fin M × Fin M),
      fc1bwAdjAt M c r c' ↔ c' = fc1bwIntNbr M c r := by
    intro c hc r c'
    constructor
    · intro h; exact (hIntNbrOfAdj c c' r h).symm
    · rintro rfl; exact hIntAdjNbr c hc r

  have hStepNonzero : ∀ r : Fin 6, ¬ (stepXZ r = 0 ∧ stepYZ r = 0) := by
    dsimp only [stepXZ, stepYZ]; decide

  have hStepInj : ∀ r₁ r₂ : Fin 6,
      stepXZ r₁ = stepXZ r₂ → stepYZ r₁ = stepYZ r₂ → r₁ = r₂ := by
    dsimp only [stepXZ, stepYZ]; decide

  have hIntNbr_ne : ∀ c ∈ fc1bwIntCells M, ∀ r : Fin 6, fc1bwIntNbr M c r ≠ c := by
    intro c hc r hEq
    have hAdj := hIntAdjNbr c hc r
    rw [hEq] at hAdj
    rw [hAdjAt_iff] at hAdj
    exact hStepNonzero r ⟨by linarith [hAdj.1], by linarith [hAdj.2]⟩

  have hIntNbr_inj : ∀ c ∈ fc1bwIntCells M, Function.Injective (fc1bwIntNbr M c) := by
    intro c hc r₁ r₂ hEq
    have h1 := (hAdjAt_iff c (fc1bwIntNbr M c r₁) r₁).mp (hIntAdjNbr c hc r₁)
    have h2 := (hAdjAt_iff c (fc1bwIntNbr M c r₂) r₂).mp (hIntAdjNbr c hc r₂)
    rw [hEq] at h1
    exact hStepInj r₁ r₂ (by linarith [h1.1, h2.1]) (by linarith [h1.2, h2.2])

  have hStepRing : ∀ r : Fin 6,
      stepXZ (fc1bwNext6 r) - stepXZ r = stepXZ (fc1bwNext6 (fc1bwNext6 r)) ∧
      stepYZ (fc1bwNext6 r) - stepYZ r = stepYZ (fc1bwNext6 (fc1bwNext6 r)) := by
    dsimp only [stepXZ, stepYZ]; decide

  have hIntNbr_ring : ∀ c ∈ fc1bwIntCells M, ∀ r : Fin 6,
      fc1bwAdj M (fc1bwIntNbr M c r) (fc1bwIntNbr M c (fc1bwNext6 r)) := by
    intro c hc r
    have h1 := (hAdjAt_iff c _ r).mp (hIntAdjNbr c hc r)
    have h2 := (hAdjAt_iff c _ (fc1bwNext6 r)).mp (hIntAdjNbr c hc (fc1bwNext6 r))
    obtain ⟨hsx, hsy⟩ := hStepRing r
    refine ⟨fc1bwNext6 (fc1bwNext6 r), (hAdjAt_iff _ _ _).mpr ⟨?_, ?_⟩⟩
    · linarith [h1.1, h2.1, hsx]
    · linarith [h1.2, h2.2, hsy]

  have hPerimFinIds : ∀ r : Fin 6,
      let s₁ := fc1bwRot4 r
      let s₂ := fc1bwRot4 (fc1bwRot4 r)
      (stepXZ r + (dx s₁ : ℤ) = (dx r : ℤ) ∧ stepYZ r + (dy s₁ : ℤ) = (dy r : ℤ)) ∧
      (stepXZ r + (dx (fc1bwOpp6 r) : ℤ) = (dx (fc1bwNext6 r) : ℤ) ∧
       stepYZ r + (dy (fc1bwOpp6 r) : ℤ) = (dy (fc1bwNext6 r) : ℤ)) ∧
      (stepXZ (fc1bwPrev6 r) + (dx s₂ : ℤ) = (dx r : ℤ) ∧
       stepYZ (fc1bwPrev6 r) + (dy s₂ : ℤ) = (dy r : ℤ)) ∧
      (stepXZ (fc1bwPrev6 r) + (dx (fc1bwNext6 s₂) : ℤ) = (dx (fc1bwPrev6 r) : ℤ) ∧
       stepYZ (fc1bwPrev6 r) + (dy (fc1bwNext6 s₂) : ℤ) = (dy (fc1bwPrev6 r) : ℤ)) ∧
      (stepXZ (fc1bwPrev6 r) + (dx (fc1bwPrev6 s₂) : ℤ) = stepXZ r + (dx (fc1bwNext6 s₁) : ℤ) ∧
       stepYZ (fc1bwPrev6 r) + (dy (fc1bwPrev6 s₂) : ℤ) = stepYZ r + (dy (fc1bwNext6 s₁) : ℤ)) ∧
      (stepXZ r + stepXZ s₁ = stepXZ (fc1bwPrev6 r) ∧
       stepYZ r + stepYZ s₁ = stepYZ (fc1bwPrev6 r)) := by
    dsimp only [dx, dy, stepXZ, stepYZ]
    decide

  have hPerimRot4 : ∀ c ∈ fc1bwIntCells M, ∀ r : Fin 6,
      fc1bwPerimVert M (fc1bwIntNbr M c r) (fc1bwRot4 r) = fc1bwPerimVert M c r := by
    intro c hc r
    have h1 := (hAdjAt_iff c _ r).mp (hIntAdjNbr c hc r)
    have hid := (hPerimFinIds r).1
    rw [hPerimEq_iff]
    exact ⟨by linarith [h1.1, hid.1], by linarith [h1.2, hid.2]⟩

  have hPerimOpp6 : ∀ c ∈ fc1bwIntCells M, ∀ r : Fin 6,
      fc1bwPerimVert M (fc1bwIntNbr M c r) (fc1bwOpp6 r) = fc1bwPerimVert M c (fc1bwNext6 r) := by
    intro c hc r
    have h1 := (hAdjAt_iff c _ r).mp (hIntAdjNbr c hc r)
    have hid := (hPerimFinIds r).2.1
    rw [hPerimEq_iff]
    exact ⟨by linarith [h1.1, hid.1], by linarith [h1.2, hid.2]⟩

  have hPerimB2Self : ∀ c ∈ fc1bwIntCells M, ∀ r : Fin 6,
      fc1bwPerimVert M (fc1bwIntNbr M c (fc1bwPrev6 r)) (fc1bwRot4 (fc1bwRot4 r)) =
        fc1bwPerimVert M c r := by
    intro c hc r
    have h2 := (hAdjAt_iff c _ (fc1bwPrev6 r)).mp (hIntAdjNbr c hc (fc1bwPrev6 r))
    have hid := (hPerimFinIds r).2.2.1
    rw [hPerimEq_iff]
    exact ⟨by linarith [h2.1, hid.1], by linarith [h2.2, hid.2]⟩

  have hFinTriad : ∀ r s : Fin 6,
      ((dx r : ℤ) - (dx s : ℤ) + ((dy r : ℤ) - (dy s : ℤ)) / 2) % 2 = 0 →
      (s = r ∧ (dx r : ℤ) - (dx s : ℤ) = 0 ∧ (dy r : ℤ) - (dy s : ℤ) = 0) ∨
      (s = fc1bwRot4 r ∧
        (dx r : ℤ) - (dx s : ℤ) = stepXZ r ∧ (dy r : ℤ) - (dy s : ℤ) = stepYZ r) ∨
      (s = fc1bwRot4 (fc1bwRot4 r) ∧
        (dx r : ℤ) - (dx s : ℤ) = stepXZ (fc1bwPrev6 r) ∧
        (dy r : ℤ) - (dy s : ℤ) = stepYZ (fc1bwPrev6 r)) := by
    dsimp only [dx, dy, stepXZ, stepYZ]
    decide

  have hStar3 : ∀ c ∈ fc1bwIntCells M, ∀ (r : Fin 6) (b : Fin M × Fin M) (s : Fin 6),
      fc1bwPerimVert M b s = fc1bwPerimVert M c r ↔
        (b = c ∧ s = r) ∨
        (b = fc1bwIntNbr M c r ∧ s = fc1bwRot4 r) ∨
        (b = fc1bwIntNbr M c (fc1bwPrev6 r) ∧ s = fc1bwRot4 (fc1bwRot4 r)) := by
    intro c hc r b s
    constructor
    · intro hEq
      obtain ⟨hx, hy⟩ := (hPerimEq_iff b c s r).mp hEq
      have hpb := hCellParity b
      have hpc := hCellParity c
      have hMod : ((dx r : ℤ) - (dx s : ℤ) + ((dy r : ℤ) - (dy s : ℤ)) / 2) % 2 = 0 := by
        dsimp only [cellY] at hy
        omega
      rcases hFinTriad r s hMod with ⟨rfl, hdx0, hdy0⟩ | ⟨rfl, hdx1, hdy1⟩ | ⟨rfl, hdx2, hdy2⟩
      · left
        refine ⟨(hCellInj b c).mp ⟨by linarith, by linarith⟩, rfl⟩
      · right; left
        have hAdj : fc1bwAdjAt M c r b :=
          (hAdjAt_iff c b r).mpr ⟨by linarith, by linarith⟩
        exact ⟨(hIntNbrOfAdj c b r hAdj).symm, rfl⟩
      · right; right
        have hAdj : fc1bwAdjAt M c (fc1bwPrev6 r) b :=
          (hAdjAt_iff c b (fc1bwPrev6 r)).mpr ⟨by linarith, by linarith⟩
        exact ⟨(hIntNbrOfAdj c b (fc1bwPrev6 r) hAdj).symm, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · exact hPerimRot4 c hc r
      · exact hPerimB2Self c hc r

  have hTriadNbrs : ∀ c ∈ fc1bwIntCells M, ∀ r : Fin 6,
      let B₁ := fc1bwIntNbr M c r
      let s₁ := fc1bwRot4 r
      let B₂ := fc1bwIntNbr M c (fc1bwPrev6 r)
      let s₂ := fc1bwRot4 (fc1bwRot4 r)
      fc1bwIntNbr M B₁ s₁ = B₂ ∧
      fc1bwIntNbr M B₁ (fc1bwPrev6 s₁) = c ∧
      fc1bwIntNbr M B₂ s₂ = c ∧
      fc1bwIntNbr M B₂ (fc1bwPrev6 s₂) = B₁ ∧
      fc1bwPerimVert M B₂ (fc1bwNext6 s₂) = fc1bwPerimVert M c (fc1bwPrev6 r) ∧
      fc1bwPerimVert M B₂ (fc1bwPrev6 s₂) = fc1bwPerimVert M B₁ (fc1bwNext6 s₁) := by
    intro c hc r
    dsimp only
    have h1 := hIntAdjNbr c hc r
    have h2 := hIntAdjNbr c hc (fc1bwPrev6 r)
    have h1c := (hAdjAt_iff c _ r).mp h1
    have h2c := (hAdjAt_iff c _ (fc1bwPrev6 r)).mp h2
    have hid := hPerimFinIds r
    have hAdj12 : fc1bwAdjAt M (fc1bwIntNbr M c r) (fc1bwRot4 r)
        (fc1bwIntNbr M c (fc1bwPrev6 r)) :=
      (hAdjAt_iff _ _ _).mpr
        ⟨by linarith [h1c.1, h2c.1, hid.2.2.2.2.2.1],
         by linarith [h1c.2, h2c.2, hid.2.2.2.2.2.2]⟩
    have hFinRotAll : ∀ t : Fin 6,
        fc1bwPrev6 (fc1bwRot4 t) = fc1bwOpp6 t ∧
        fc1bwRot4 (fc1bwRot4 t) = fc1bwOpp6 (fc1bwPrev6 t) ∧
        fc1bwPrev6 (fc1bwRot4 (fc1bwRot4 t)) = fc1bwOpp6 (fc1bwRot4 t) := by decide
    have hFinRot := hFinRotAll r
    refine ⟨hIntNbrOfAdj _ _ _ hAdj12, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hFinRot.1]
      exact hIntNbrOfAdj _ _ _ ((hAdjSymm c _ r).mp h1)
    · rw [hFinRot.2.1]
      exact hIntNbrOfAdj _ _ _ ((hAdjSymm c _ (fc1bwPrev6 r)).mp h2)
    · rw [hFinRot.2.2]
      exact hIntNbrOfAdj _ _ _ ((hAdjSymm _ _ (fc1bwRot4 r)).mp hAdj12)
    · rw [hPerimEq_iff]
      exact ⟨by linarith [h2c.1, hid.2.2.2.1.1], by linarith [h2c.2, hid.2.2.2.1.2]⟩
    · rw [hPerimEq_iff]
      exact ⟨by linarith [h1c.1, h2c.1, hid.2.2.2.2.1.1],
             by linarith [h1c.2, h2c.2, hid.2.2.2.2.1.2]⟩

  
  have hFilter1 : ∀ {α : Type} [DecidableEq α] (L : List α) (p : α → Bool) (a : α),
      L.Nodup →
      (∀ x : α, (x ∈ L ∧ p x = true) ↔ x = a) →
      (L.filter p).length = 1 := by
    intro α _ L p a hNodup hIff
    rw [← List.toFinset_card_of_nodup (hNodup.filter p)]
    have hSet : (L.filter p).toFinset = {a} := by
      ext x
      simp only [List.mem_toFinset, List.mem_filter, Finset.mem_singleton]
      exact hIff x
    rw [hSet, Finset.card_singleton]

  have hFilter2 : ∀ {α : Type} [DecidableEq α] (L : List α) (p : α → Bool) (a b : α),
      L.Nodup →
      a ≠ b →
      (∀ x : α, (x ∈ L ∧ p x = true) ↔ (x = a ∨ x = b)) →
      (L.filter p).length = 2 := by
    intro α _ L p a b hNodup hab hIff
    rw [← List.toFinset_card_of_nodup (hNodup.filter p)]
    have hSet : (L.filter p).toFinset = {a, b} := by
      ext x
      simp only [List.mem_toFinset, List.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact hIff x
    rw [hSet, Finset.card_pair hab]

  have hRelSymm : ∀ {α : Type} {R : α → α → Prop},
      (∀ x y, R x y → R y x) →
      ∀ x y, Relation.ReflTransGen R x y → Relation.ReflTransGen R y x := by
    intro α R hSym x y hRel
    induction hRel with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hxy ih => exact Relation.ReflTransGen.head (hSym _ _ hxy) ih

  have hPathLink : ∀ {m : ℕ} (_hm : 2 ≤ m) (lkEdges : List (Finset (Fin Nv)))
      (g : Fin (m + 1) → Fin Nv),
      lkEdges.Nodup →
      Function.Injective g →
      (∀ s : Finset (Fin Nv), s ∈ lkEdges ↔ ∃ i : Fin m, s = {g i.castSucc, g i.succ}) →
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      IsSimpleGraphConn lkVerts lkEdges ∧
      (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
      ∀ u ∈ lkVerts,
        (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
        (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
    intro m hm lkEdges g hNodup hg hEdges lkVerts
    have hVertMem : ∀ u : Fin Nv, u ∈ lkVerts ↔ ∃ k : Fin (m + 1), u = g k := by
      intro u
      simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨s, hs, hu⟩
        rcases (hEdges s).mp hs with ⟨i, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact ⟨i.castSucc, rfl⟩
        · exact ⟨i.succ, rfl⟩
      · rintro ⟨k, rfl⟩
        by_cases hk : k.val < m
        · let ik : Fin m := ⟨k.val, hk⟩
          refine ⟨{g ik.castSucc, g ik.succ}, (hEdges _).mpr ⟨ik, rfl⟩, ?_⟩
          have hik : ik.castSucc = k := Fin.ext rfl
          rw [hik]
          simp
        · have hkLt := k.isLt
          let im1 : Fin m := ⟨m - 1, by omega⟩
          have hkEq : k = im1.succ := Fin.ext (by dsimp [im1]; omega)
          rw [hkEq]
          exact ⟨{g im1.castSucc, g im1.succ}, (hEdges _).mpr ⟨im1, rfl⟩, by simp⟩
    have hWalkFrom0 : ∀ n : ℕ, ∀ hn : n < m + 1,
        Relation.ReflTransGen (fun a b => ∃ s ∈ lkEdges, a ∈ s ∧ b ∈ s)
          (g ⟨0, by omega⟩) (g ⟨n, hn⟩) := by
      intro n
      induction n with
      | zero =>
          intro _
          exact Relation.ReflTransGen.refl
      | succ n ih =>
          intro hn1
          have hn : n < m := by omega
          let idx : Fin m := ⟨n, hn⟩
          have hs : {g idx.castSucc, g idx.succ} ∈ lkEdges := (hEdges _).mpr ⟨idx, rfl⟩
          exact Relation.ReflTransGen.tail (ih (by omega))
            ⟨{g idx.castSucc, g idx.succ}, hs, by simp [idx, Fin.castSucc], by simp [idx, Fin.succ]⟩
    have hConn : IsSimpleGraphConn lkVerts lkEdges := by
      refine ⟨⟨g ⟨0, by omega⟩, (hVertMem _).mpr ⟨⟨0, by omega⟩, rfl⟩⟩, ?_⟩
      intro u hu v hv
      rcases (hVertMem u).mp hu with ⟨ku, rfl⟩
      rcases (hVertMem v).mp hv with ⟨kv, rfl⟩
      have h1 := hWalkFrom0 ku.val ku.isLt
      have h2 := hWalkFrom0 kv.val kv.isLt
      have hSymStep : ∀ a b : Fin Nv,
          (∃ s ∈ lkEdges, a ∈ s ∧ b ∈ s) → (∃ s ∈ lkEdges, b ∈ s ∧ a ∈ s) :=
        fun _ _ ⟨s, hs, ha, hb⟩ => ⟨s, hs, hb, ha⟩
      exact Relation.ReflTransGen.trans (hRelSymm hSymStep _ _ h1) h2
    have hDegAt : ∀ k : Fin (m + 1),
        ((k.val = 0 ∨ k.val = m) →
          (lkEdges.filter (fun s => decide (g k ∈ s))).length = 1) ∧
        ((0 < k.val ∧ k.val < m) →
          (lkEdges.filter (fun s => decide (g k ∈ s))).length = 2) := by
      intro k
      constructor
      · rintro (hk0 | hkm)
        · let i0 : Fin m := ⟨0, by omega⟩
          refine hFilter1 lkEdges _ {g i0.castSucc, g i0.succ} hNodup ?_
          intro s
          rw [decide_eq_true_eq]
          constructor
          · rintro ⟨hs, hmem⟩
            rcases (hEdges s).mp hs with ⟨i, rfl⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            have hi : i = i0 := by
              apply Fin.ext
              rcases hmem with h | h
              · have hv := congrArg Fin.val (hg h); simp at hv; dsimp [i0]; omega
              · have hv := congrArg Fin.val (hg h); simp at hv; omega
            rw [hi]
          · rintro rfl
            have hkEq : k = i0.castSucc := Fin.ext hk0
            exact ⟨(hEdges _).mpr ⟨i0, rfl⟩, by rw [hkEq]; simp⟩
        · let im1 : Fin m := ⟨m - 1, by omega⟩
          refine hFilter1 lkEdges _ {g im1.castSucc, g im1.succ} hNodup ?_
          intro s
          rw [decide_eq_true_eq]
          constructor
          · rintro ⟨hs, hmem⟩
            rcases (hEdges s).mp hs with ⟨i, rfl⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            have hi : i = im1 := by
              apply Fin.ext
              have hiLt := i.isLt
              rcases hmem with h | h
              · have hv := congrArg Fin.val (hg h); simp at hv; omega
              · have hv := congrArg Fin.val (hg h); simp at hv; dsimp [im1]; omega
            rw [hi]
          · rintro rfl
            have hkEq : k = im1.succ := Fin.ext (by dsimp [im1]; omega)
            exact ⟨(hEdges _).mpr ⟨im1, rfl⟩, by rw [hkEq]; simp⟩
      · rintro ⟨hk_pos, hk_lt⟩
        let i1 : Fin m := ⟨k.val - 1, by omega⟩
        let i2 : Fin m := ⟨k.val, hk_lt⟩
        have hsNe : ({g i1.castSucc, g i1.succ} : Finset (Fin Nv)) ≠
            {g i2.castSucc, g i2.succ} := by
          intro hEq
          have hmem : g i1.castSucc ∈ ({g i2.castSucc, g i2.succ} : Finset (Fin Nv)) := by
            rw [← hEq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h
          · have hv := congrArg Fin.val (hg h)
            simp only [Fin.val_castSucc, i1, i2] at hv
            omega
          · have hv := congrArg Fin.val (hg h)
            simp only [Fin.val_castSucc, Fin.val_succ, i1, i2] at hv
            omega
        refine hFilter2 lkEdges _ _ _ hNodup hsNe ?_
        intro s
        rw [decide_eq_true_eq]
        constructor
        · rintro ⟨hs, hmem⟩
          rcases (hEdges s).mp hs with ⟨i, rfl⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h
          · have hi : i = i2 := Fin.ext (by
              have hv := congrArg Fin.val (hg h); simp at hv; dsimp [i2]; omega)
            exact Or.inr (by rw [hi])
          · have hi : i = i1 := Fin.ext (by
              have hv := congrArg Fin.val (hg h); simp at hv; dsimp [i1]; omega)
            exact Or.inl (by rw [hi])
        · rintro (rfl | rfl)
          · have hkEq : k = i1.succ := Fin.ext (by dsimp [i1]; omega)
            exact ⟨(hEdges _).mpr ⟨i1, rfl⟩, by rw [hkEq]; simp⟩
          · have hkEq : k = i2.castSucc := Fin.ext rfl
            exact ⟨(hEdges _).mpr ⟨i2, rfl⟩, by rw [hkEq]; simp⟩
    have hEnds : lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) =
        {g ⟨0, by omega⟩, g ⟨m, by omega⟩} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hu, hdeg1⟩
        rcases (hVertMem u).mp hu with ⟨k, rfl⟩
        by_cases hkEnd : k.val = 0 ∨ k.val = m
        · rcases hkEnd with hk0 | hkm
          · exact Or.inl (congrArg g (Fin.ext hk0))
          · exact Or.inr (congrArg g (Fin.ext hkm))
        · have hkMid : 0 < k.val ∧ k.val < m := by have := k.isLt; omega
          have hdeg2 := (hDegAt k).2 hkMid
          omega
      · rintro (rfl | rfl)
        · exact ⟨(hVertMem _).mpr ⟨⟨0, by omega⟩, rfl⟩, (hDegAt ⟨0, by omega⟩).1 (Or.inl rfl)⟩
        · exact ⟨(hVertMem _).mpr ⟨⟨m, by omega⟩, rfl⟩, (hDegAt ⟨m, by omega⟩).1 (Or.inr rfl)⟩
    have hEndsNe : g ⟨0, by omega⟩ ≠ g ⟨m, by omega⟩ := by
      intro h
      have heq := Fin.ext_iff.mp (hg h)
      dsimp at heq
      omega
    refine ⟨hConn, by rw [hEnds, Finset.card_pair hEndsNe], ?_⟩
    intro u hu
    rcases (hVertMem u).mp hu with ⟨k, rfl⟩
    by_cases hkEnd : k.val = 0 ∨ k.val = m
    · exact Or.inl ((hDegAt k).1 hkEnd)
    · exact Or.inr ((hDegAt k).2 ⟨by omega, by have := k.isLt; omega⟩)

  have hCycle6Link : ∀ (lkEdges : List (Finset (Fin Nv))) (g : Fin 6 → Fin Nv),
      lkEdges.Nodup →
      Function.Injective g →
      (∀ s : Finset (Fin Nv), s ∈ lkEdges ↔ ∃ r : Fin 6, s = {g r, g (fc1bwNext6 r)}) →
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      IsSimpleGraphConn lkVerts lkEdges ∧
      ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
    intro lkEdges g hNodup hg hEdges lkVerts
    have hVertMem : ∀ u : Fin Nv, u ∈ lkVerts ↔ ∃ r : Fin 6, u = g r := by
      intro u
      simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨s, hs, hu⟩
        rcases (hEdges s).mp hs with ⟨r, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact ⟨r, rfl⟩
        · exact ⟨fc1bwNext6 r, rfl⟩
      · rintro ⟨r, rfl⟩
        exact ⟨{g r, g (fc1bwNext6 r)}, (hEdges _).mpr ⟨r, rfl⟩, by simp⟩
    have hWalk0 : ∀ n : ℕ, ∀ hn : n < 6,
        Relation.ReflTransGen (fun a b => ∃ s ∈ lkEdges, a ∈ s ∧ b ∈ s) (g 0) (g ⟨n, hn⟩) := by
      intro n
      induction n with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ n ih =>
          intro hn1
          let r : Fin 6 := ⟨n, by omega⟩
          have hrNext : fc1bwNext6 r = ⟨n + 1, hn1⟩ := Fin.ext (by dsimp [fc1bwNext6, r]; omega)
          have hs : {g r, g (fc1bwNext6 r)} ∈ lkEdges := (hEdges _).mpr ⟨r, rfl⟩
          exact Relation.ReflTransGen.tail (ih (by omega))
            ⟨{g r, g (fc1bwNext6 r)}, hs, by simp [r], by rw [hrNext]; simp⟩
    have hConn : IsSimpleGraphConn lkVerts lkEdges := by
      refine ⟨⟨g 0, (hVertMem _).mpr ⟨0, rfl⟩⟩, ?_⟩
      intro u hu v hv
      rcases (hVertMem u).mp hu with ⟨ru, rfl⟩
      rcases (hVertMem v).mp hv with ⟨rv, rfl⟩
      have hSymStep : ∀ a b : Fin Nv,
          (∃ s ∈ lkEdges, a ∈ s ∧ b ∈ s) → (∃ s ∈ lkEdges, b ∈ s ∧ a ∈ s) :=
        fun _ _ ⟨s, hs, ha, hb⟩ => ⟨s, hs, hb, ha⟩
      exact Relation.ReflTransGen.trans
        (hRelSymm hSymStep _ _ (hWalk0 ru.val ru.isLt)) (hWalk0 rv.val rv.isLt)
    refine ⟨hConn, ?_⟩
    intro u hu
    rcases (hVertMem u).mp hu with ⟨r, rfl⟩
    have hFinNe : ∀ t : Fin 6, fc1bwNext6 t ≠ fc1bwPrev6 t ∧ fc1bwNext6 t ≠ t := by decide
    have hsNe : ({g r, g (fc1bwNext6 r)} : Finset (Fin Nv)) ≠ {g (fc1bwPrev6 r), g r} := by
      intro hEq
      have hmem : g (fc1bwNext6 r) ∈ ({g (fc1bwPrev6 r), g r} : Finset (Fin Nv)) := by
        rw [← hEq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · exact (hFinNe r).1 (hg h)
      · exact (hFinNe r).2 (hg h)
    refine hFilter2 lkEdges _ _ _ hNodup hsNe ?_
    intro s
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨hs, hmem⟩
      rcases (hEdges s).mp hs with ⟨t, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · exact Or.inl (by rw [hg h])
      · have ht : t = fc1bwPrev6 r := by
          have := hg h
          subst this
          exact (hPrevNext6 t).symm
        rw [ht, hNextPrev6 r]
        exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨(hEdges _).mpr ⟨r, rfl⟩, by simp⟩
      · have hs' : {g (fc1bwPrev6 r), g r} ∈ lkEdges := by
          have := (hEdges {g (fc1bwPrev6 r), g (fc1bwNext6 (fc1bwPrev6 r))}).mpr ⟨fc1bwPrev6 r, rfl⟩
          rwa [hNextPrev6 r] at this
        exact ⟨hs', by simp⟩

  
  have hEdgeSubFin : ∀ t : Fin 6,
      fc1bwNext6 (fc1bwRot4 t) ≠ fc1bwRot4 (fc1bwRot4 (fc1bwNext6 t)) ∧
      fc1bwPrev6 t ≠ fc1bwNext6 t ∧
      fc1bwPrev6 t ≠ fc1bwPrev6 (fc1bwNext6 t) ∧
      fc1bwNext6 (fc1bwNext6 t) ≠ t ∧
      fc1bwNext6 t ≠ fc1bwPrev6 t ∧
      fc1bwRot4 (fc1bwRot4 (fc1bwNext6 t)) = fc1bwOpp6 t ∧
      fc1bwNext6 (fc1bwOpp6 t) = fc1bwRot4 t := by decide

  have hPerimEdgeSub : ∀ c ∈ fc1bwIntCells M, ∀ (r : Fin 6) (b : Fin M × Fin M) (s : Fin 6),
      fc1bwPerimEdge M c r ⊆ fc1bwBrickTri M b s ↔
        (b = c ∧ s = r) ∨ (b = fc1bwIntNbr M c r ∧ s = fc1bwOpp6 r) := by
    intro c hc r b s
    have hFin := hEdgeSubFin r
    constructor
    · intro hSub
      have hp1 : fc1bwPerimVert M c r ∈ fc1bwBrickTri M b s :=
        hSub (by simp [fc1bwPerimEdge])
      have hp2 : fc1bwPerimVert M c (fc1bwNext6 r) ∈ fc1bwBrickTri M b s :=
        hSub (by simp [fc1bwPerimEdge])
      simp only [fc1bwBrickTri, Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
      have hp1' : fc1bwPerimVert M b s = fc1bwPerimVert M c r ∨
          fc1bwPerimVert M b (fc1bwNext6 s) = fc1bwPerimVert M c r := by
        rcases hp1 with h | h | h
        · exact False.elim (hCenNePerim b c r h.symm)
        · exact Or.inl h.symm
        · exact Or.inr h.symm
      have hp2' : fc1bwPerimVert M b s = fc1bwPerimVert M c (fc1bwNext6 r) ∨
          fc1bwPerimVert M b (fc1bwNext6 s) = fc1bwPerimVert M c (fc1bwNext6 r) := by
        rcases hp2 with h | h | h
        · exact False.elim (hCenNePerim b c (fc1bwNext6 r) h.symm)
        · exact Or.inl h.symm
        · exact Or.inr h.symm
      have hcr_ne : fc1bwPerimVert M c r ≠ fc1bwPerimVert M c (fc1bwNext6 r) :=
        fun h => hNext6_ne r (hPerimInj c h).symm
      rcases hp1' with hA | hB <;> rcases hp2' with hC | hD
      · exact False.elim (hcr_ne (hA.symm.trans hC))
      · rcases (hStar3 c hc r b s).mp hA with ⟨hbEq, hsEq⟩ | ⟨hbEq, hsEq⟩ | ⟨hbEq, hsEq⟩
        · exact Or.inl ⟨hbEq, hsEq⟩
        · exfalso
          rw [hbEq, hsEq] at hD
          rcases (hStar3 c hc (fc1bwNext6 r) (fc1bwIntNbr M c r)
              (fc1bwNext6 (fc1bwRot4 r))).mp hD with ⟨hEq, _⟩ | ⟨hEq, _⟩ | ⟨_, hsEq'⟩
          · exact hIntNbr_ne c hc r hEq
          · exact hNext6_ne r (hIntNbr_inj c hc hEq).symm
          · exact hFin.1 hsEq'
        · exfalso
          rw [hbEq, hsEq] at hD
          rcases (hStar3 c hc (fc1bwNext6 r) (fc1bwIntNbr M c (fc1bwPrev6 r))
              (fc1bwNext6 (fc1bwRot4 (fc1bwRot4 r)))).mp hD with ⟨hEq, _⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩
          · exact hIntNbr_ne c hc (fc1bwPrev6 r) hEq
          · exact hFin.2.1 (hIntNbr_inj c hc hEq)
          · exact hFin.2.2.1 (hIntNbr_inj c hc hEq)
      · rcases (hStar3 c hc (fc1bwNext6 r) b s).mp hC with
          ⟨hbEq, hsEq⟩ | ⟨hbEq, hsEq⟩ | ⟨hbEq, hsEq⟩
        · exfalso
          rw [hbEq, hsEq] at hB
          rcases (hStar3 c hc r c (fc1bwNext6 (fc1bwNext6 r))).mp hB with
            ⟨_, hsEq'⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩
          · exact hFin.2.2.2.1 hsEq'
          · exact hIntNbr_ne c hc r hEq.symm
          · exact hIntNbr_ne c hc (fc1bwPrev6 r) hEq.symm
        · exfalso
          rw [hbEq, hsEq] at hB
          rcases (hStar3 c hc r (fc1bwIntNbr M c (fc1bwNext6 r))
              (fc1bwNext6 (fc1bwRot4 (fc1bwNext6 r)))).mp hB with ⟨hEq, _⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩
          · exact hIntNbr_ne c hc (fc1bwNext6 r) hEq
          · exact hNext6_ne r (hIntNbr_inj c hc hEq)
          · exact hFin.2.2.2.2.1 (hIntNbr_inj c hc hEq)
        · rw [hPrevNext6 r] at hbEq
          rw [hFin.2.2.2.2.2.1] at hsEq
          exact Or.inr ⟨hbEq, hsEq⟩
      · exact False.elim (hcr_ne (hB.symm.trans hD))
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · intro u hu
        simp only [fc1bwPerimEdge, Finset.mem_insert, Finset.mem_singleton] at hu
        simp only [fc1bwBrickTri, Finset.mem_insert, Finset.mem_singleton]
        exact Or.inr hu
      · intro u hu
        simp only [fc1bwPerimEdge, Finset.mem_insert, Finset.mem_singleton] at hu
        simp only [fc1bwBrickTri, Finset.mem_insert, Finset.mem_singleton, hFin.2.2.2.2.2.2,
          hPerimOpp6 c hc r, hPerimRot4 c hc r]
        rcases hu with rfl | rfl
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)

  
  refine ⟨hAdjSymm, ?_, ?_, ?_⟩
  · 
    intro c hc
    refine ⟨hIntNbr_inj c hc, fun r => ⟨hIntNbr_ne c hc r, hIntAdjIff c hc r,
      hIntNbr_ring c hc r, hPerimRot4 c hc r, hPerimOpp6 c hc r, ?_⟩⟩
    intro b
    constructor
    · rintro ⟨s, hs⟩
      rcases (hStar3 c hc r b s).mp hs with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨r, rfl⟩
      · exact ⟨fc1bwRot4 r, hPerimRot4 c hc r⟩
      · exact ⟨fc1bwRot4 (fc1bwRot4 r), hPerimB2Self c hc r⟩

  · 
    intro S hSub hConn
    let T := fc1bwTris M S
    have hTNodup : T.Nodup := hTris_nodup S
    have hTNonempty : T ≠ [] := by
      rcases hConn.1 with ⟨c₀, hc₀⟩
      intro hNil
      have hMem : fc1bwBrickTri M c₀ 0 ∈ T := (hTris_mem S _).mpr ⟨c₀, hc₀, 0, rfl⟩
      rw [hNil] at hMem
      exact List.not_mem_nil hMem
    have hTCard3 : ∀ f ∈ T, f.card = 3 := by
      intro f hf
      rcases (hTris_mem S f).mp hf with ⟨c, _, r, rfl⟩
      exact hBrickTri_card c r

    
    have hRadialMult : ∀ c ∈ S, ∀ r : Fin 6,
        (T.filter (fun f => decide ({fc1bwCenVert M c, fc1bwPerimVert M c r} ⊆ f))).length = 2 := by
      intro c hcS r
      have hfNe : fc1bwBrickTri M c r ≠ fc1bwBrickTri M c (fc1bwPrev6 r) :=
        fun h => hPrev6_ne r ((hBrickTri_inj c c r (fc1bwPrev6 r)).mp h).2.symm
      refine hFilter2 T _ (fc1bwBrickTri M c r) (fc1bwBrickTri M c (fc1bwPrev6 r)) hTNodup hfNe ?_
      intro f
      rw [decide_eq_true_eq]
      constructor
      · rintro ⟨hfT, heSub⟩
        rcases (hTris_mem S f).mp hfT with ⟨b, _, s, rfl⟩
        have hCenIn : fc1bwCenVert M c ∈ fc1bwBrickTri M b s := heSub (by simp)
        have hPerIn : fc1bwPerimVert M c r ∈ fc1bwBrickTri M b s := heSub (by simp)
        simp only [fc1bwBrickTri, Finset.mem_insert, Finset.mem_singleton] at hCenIn hPerIn
        have hbEq : b = c := by
          rcases hCenIn with h | h | h
          · exact (hCenInj h).symm
          · exact False.elim (hCenNePerim c b s h)
          · exact False.elim (hCenNePerim c b (fc1bwNext6 s) h)
        subst hbEq
        rcases hPerIn with h | h | h
        · exact False.elim (hCenNePerim b b r h.symm)
        · exact Or.inl (by rw [hPerimInj b h.symm])
        · have hsEq : s = fc1bwPrev6 r := by
            have hrEq := hPerimInj b h
            subst hrEq
            exact (hPrevNext6 s).symm
          exact Or.inr (by rw [hsEq])
      · rintro (rfl | rfl)
        · refine ⟨(hTris_mem S _).mpr ⟨c, hcS, r, rfl⟩, ?_⟩
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          simp only [fc1bwBrickTri, Finset.mem_insert, Finset.mem_singleton]
          rcases hu with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · refine ⟨(hTris_mem S _).mpr ⟨c, hcS, fc1bwPrev6 r, rfl⟩, ?_⟩
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          simp only [fc1bwBrickTri, hNextPrev6 r, Finset.mem_insert, Finset.mem_singleton]
          rcases hu with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr rfl)

    
    have hPerimMult : ∀ c ∈ S, ∀ r : Fin 6,
        (fc1bwIntNbr M c r ∈ S →
          (T.filter (fun f => decide (fc1bwPerimEdge M c r ⊆ f))).length = 2) ∧
        (fc1bwIntNbr M c r ∉ S →
          (T.filter (fun f => decide (fc1bwPerimEdge M c r ⊆ f))).length = 1) := by
      intro c hcS r
      have hcInt : c ∈ fc1bwIntCells M := hSub hcS
      let B₁ := fc1bwIntNbr M c r
      constructor
      · intro hB₁S
        have hfNe : fc1bwBrickTri M c r ≠ fc1bwBrickTri M B₁ (fc1bwOpp6 r) :=
          fun h => hIntNbr_ne c hcInt r ((hBrickTri_inj c B₁ r (fc1bwOpp6 r)).mp h).1.symm
        refine hFilter2 T _ (fc1bwBrickTri M c r) (fc1bwBrickTri M B₁ (fc1bwOpp6 r))
          hTNodup hfNe ?_
        intro f
        rw [decide_eq_true_eq]
        constructor
        · rintro ⟨hfT, heSub⟩
          rcases (hTris_mem S f).mp hfT with ⟨b, _, s, rfl⟩
          rcases (hPerimEdgeSub c hcInt r b s).mp heSub with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨(hTris_mem S _).mpr ⟨c, hcS, r, rfl⟩,
              (hPerimEdgeSub c hcInt r c r).mpr (Or.inl ⟨rfl, rfl⟩)⟩
          · exact ⟨(hTris_mem S _).mpr ⟨B₁, hB₁S, fc1bwOpp6 r, rfl⟩,
              (hPerimEdgeSub c hcInt r B₁ (fc1bwOpp6 r)).mpr (Or.inr ⟨rfl, rfl⟩)⟩
      · intro hB₁NotS
        refine hFilter1 T _ (fc1bwBrickTri M c r) hTNodup ?_
        intro f
        rw [decide_eq_true_eq]
        constructor
        · rintro ⟨hfT, heSub⟩
          rcases (hTris_mem S f).mp hfT with ⟨b, hbS, s, rfl⟩
          rcases (hPerimEdgeSub c hcInt r b s).mp heSub with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact False.elim (hB₁NotS hbS)
        · rintro rfl
          exact ⟨(hTris_mem S _).mpr ⟨c, hcS, r, rfl⟩,
            (hPerimEdgeSub c hcInt r c r).mpr (Or.inl ⟨rfl, rfl⟩)⟩

    have hEdgeMult12 : ∀ e ∈ surf2Edges Nv T,
        (T.filter (fun f => decide (e ⊆ f))).length = 1 ∨
        (T.filter (fun f => decide (e ⊆ f))).length = 2 := by
      intro e he
      rcases (hEdges_mem S e).mp he with ⟨c, hcS, r, rfl | rfl⟩
      · exact Or.inr (hRadialMult c hcS r)
      · by_cases hIn : fc1bwIntNbr M c r ∈ S
        · exact Or.inr ((hPerimMult c hcS r).1 hIn)
        · exact Or.inl ((hPerimMult c hcS r).2 hIn)

    have hBdryChar : ∀ e : Finset (Fin Nv),
        e ∈ surf2BdryEdges Nv T ↔
          ∃ c ∈ S, ∃ r : Fin 6, fc1bwIntNbr M c r ∉ S ∧ e = fc1bwPerimEdge M c r := by
      intro e
      simp only [surf2BdryEdges, Finset.mem_filter]
      constructor
      · rintro ⟨heEdge, hLen1⟩
        rcases (hEdges_mem S e).mp heEdge with ⟨c, hcS, r, rfl | rfl⟩
        · have h2 := hRadialMult c hcS r
          dsimp only [Nv] at hLen1
          omega
        · refine ⟨c, hcS, r, ?_, rfl⟩
          intro hIn
          have h2 := (hPerimMult c hcS r).1 hIn
          dsimp only [Nv] at hLen1
          omega
      · rintro ⟨c, hcS, r, hNotIn, rfl⟩
        exact ⟨(hEdges_mem S _).mpr ⟨c, hcS, r, Or.inr rfl⟩,
          (hPerimMult c hcS r).2 hNotIn⟩

    
    have hTriDiff1 : ∀ {a b d : Fin Nv}, a ≠ b → a ≠ d →
        ({a, b, d} : Finset (Fin Nv)) \ {a} = {b, d} := by
      intro a b d hab had
      rw [Finset.sdiff_singleton_eq_erase]
      exact Finset.erase_insert (by simp [hab, had])

    have hTriDiff2 : ∀ {a b d : Fin Nv}, b ≠ a → b ≠ d →
        ({a, b, d} : Finset (Fin Nv)) \ {b} = {a, d} := by
      intro a b d hba hbd
      have hSwap : ({a, b, d} : Finset (Fin Nv)) = {b, a, d} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [hSwap]
      exact hTriDiff1 hba hbd

    have hTriDiff3 : ∀ {a b d : Fin Nv}, d ≠ a → d ≠ b →
        ({a, b, d} : Finset (Fin Nv)) \ {d} = {b, a} := by
      intro a b d hda hdb
      have hSwap : ({a, b, d} : Finset (Fin Nv)) = {d, b, a} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [hSwap]
      exact hTriDiff1 hdb hda

    
    have hVertexLinks : ∀ v ∈ surf2Verts Nv T,
        let lkEdges := (T.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ e ∈ surf2BdryEdges Nv T, v ∈ e) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts,
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ e ∈ surf2BdryEdges Nv T, v ∈ e) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
      intro v hv lkEdges lkVerts
      have hLkNodup : lkEdges.Nodup := by
        refine List.Nodup.map_on ?_ (hTNodup.filter _)
        intro f₁ hf₁ f₂ hf₂ hEq
        have hv₁ : v ∈ f₁ := by simpa using (List.mem_filter.mp hf₁).2
        have hv₂ : v ∈ f₂ := by simpa using (List.mem_filter.mp hf₂).2
        rw [Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase] at hEq
        calc f₁ = insert v (f₁.erase v) := (Finset.insert_erase hv₁).symm
          _ = insert v (f₂.erase v) := by rw [hEq]
          _ = f₂ := Finset.insert_erase hv₂
      rcases (hVerts_mem S v).mp hv with ⟨c₀, hc₀S, rfl | ⟨r₀, rfl⟩⟩
      · 
        have hNoBdry : ¬ ∃ e ∈ surf2BdryEdges Nv T, fc1bwCenVert M c₀ ∈ e := by
          rintro ⟨e, heB, hvIn⟩
          rcases (hBdryChar e).mp heB with ⟨b, _, r, _, rfl⟩
          simp only [fc1bwPerimEdge, Finset.mem_insert, Finset.mem_singleton] at hvIn
          rcases hvIn with h | h
          · exact hCenNePerim c₀ b r h
          · exact hCenNePerim c₀ b (fc1bwNext6 r) h
        have hLkChar : ∀ s : Finset (Fin Nv),
            s ∈ lkEdges ↔ ∃ r : Fin 6,
              s = {fc1bwPerimVert M c₀ r, fc1bwPerimVert M c₀ (fc1bwNext6 r)} := by
          intro s
          simp only [lkEdges, List.mem_map, List.mem_filter, decide_eq_true_eq]
          constructor
          · rintro ⟨f, ⟨hfT, hvIn⟩, rfl⟩
            rcases (hTris_mem S f).mp hfT with ⟨b, _, r, rfl⟩
            simp only [fc1bwBrickTri, Finset.mem_insert, Finset.mem_singleton] at hvIn
            have hbEq : b = c₀ := by
              rcases hvIn with h | h | h
              · exact (hCenInj h).symm
              · exact False.elim (hCenNePerim c₀ b r h)
              · exact False.elim (hCenNePerim c₀ b (fc1bwNext6 r) h)
            subst hbEq
            exact ⟨r, show fc1bwBrickTri M b r \ {fc1bwCenVert M b} =
              {fc1bwPerimVert M b r, fc1bwPerimVert M b (fc1bwNext6 r)} from
              hTriDiff1 (hCenNePerim b b r) (hCenNePerim b b (fc1bwNext6 r))⟩
          · rintro ⟨r, rfl⟩
            refine ⟨fc1bwBrickTri M c₀ r, ⟨(hTris_mem S _).mpr ⟨c₀, hc₀S, r, rfl⟩, ?_⟩, ?_⟩
            · simp [fc1bwBrickTri]
            · exact hTriDiff1 (hCenNePerim c₀ c₀ r) (hCenNePerim c₀ c₀ (fc1bwNext6 r))
        obtain ⟨hC6Conn, hC6Deg⟩ := hCycle6Link lkEdges (fc1bwPerimVert M c₀)
          hLkNodup (hPerimInj c₀) hLkChar
        exact ⟨hC6Conn, fun hB => False.elim (hNoBdry hB), fun _ => hC6Deg⟩

      · 
        have hc₀Int : c₀ ∈ fc1bwIntCells M := hSub hc₀S
        let v := fc1bwPerimVert M c₀ r₀
        let B₀ := c₀
        let s₀ := r₀
        let B₁ := fc1bwIntNbr M c₀ r₀
        let s₁ := fc1bwRot4 r₀
        let B₂ := fc1bwIntNbr M c₀ (fc1bwPrev6 r₀)
        let s₂ := fc1bwRot4 (fc1bwRot4 r₀)
        obtain ⟨hNbr1_s1, hNbr1_p1, hNbr2_s2, hNbr2_p2, hPerB2_next, hPerB2_prev⟩ :=
          hTriadNbrs c₀ hc₀Int r₀
        have hvB₁ : fc1bwPerimVert M B₁ s₁ = v := hPerimRot4 c₀ hc₀Int r₀
        have hvB₂ : fc1bwPerimVert M B₂ s₂ = v := hPerimB2Self c₀ hc₀Int r₀
        have hPrevRot4All : ∀ t : Fin 6, fc1bwPrev6 (fc1bwRot4 t) = fc1bwOpp6 t := by decide
        have hPrevS₁EqOpp : fc1bwPrev6 s₁ = fc1bwOpp6 r₀ := hPrevRot4All r₀
        have hPerB1_prev : fc1bwPerimVert M B₁ (fc1bwPrev6 s₁) =
            fc1bwPerimVert M B₀ (fc1bwNext6 s₀) := by
          rw [hPrevS₁EqOpp]
          exact hPerimOpp6 c₀ hc₀Int r₀
        let w₀ := fc1bwCenVert M B₀
        let w₁ := fc1bwCenVert M B₁
        let w₂ := fc1bwCenVert M B₂
        let u₀₁ := fc1bwPerimVert M B₀ (fc1bwNext6 s₀)
        let u₁₂ := fc1bwPerimVert M B₁ (fc1bwNext6 s₁)
        let u₂₀ := fc1bwPerimVert M B₀ (fc1bwPrev6 s₀)

        
        have hB1_ne_B0 : B₁ ≠ B₀ := hIntNbr_ne c₀ hc₀Int r₀
        have hB2_ne_B0 : B₂ ≠ B₀ := hIntNbr_ne c₀ hc₀Int (fc1bwPrev6 r₀)
        have hB1_ne_B2 : B₁ ≠ B₂ :=
          fun h => (hPrev6_ne r₀) (hIntNbr_inj c₀ hc₀Int h).symm
        have hw01 : w₀ ≠ w₁ := fun h => hB1_ne_B0 (hCenInj h).symm
        have hw02 : w₀ ≠ w₂ := fun h => hB2_ne_B0 (hCenInj h).symm
        have hw12 : w₁ ≠ w₂ := fun h => hB1_ne_B2 (hCenInj h)
        have hPrevNeNext : ∀ t : Fin 6, fc1bwPrev6 t ≠ fc1bwNext6 t := by decide
        have hu20_01 : u₂₀ ≠ u₀₁ :=
          fun h => hPrevNeNext s₀ (hPerimInj B₀ h)
        have hu01_12 : u₀₁ ≠ u₁₂ := by
          intro h
          have h' : fc1bwPerimVert M B₁ (fc1bwPrev6 s₁) = u₁₂ := hPerB1_prev.trans h
          exact hPrevNeNext s₁ (hPerimInj B₁ h')
        have hu12_20 : u₁₂ ≠ u₂₀ := by
          intro h
          have h1' : fc1bwPerimVert M B₂ (fc1bwPrev6 s₂) = u₁₂ := hPerB2_prev
          have h2' : fc1bwPerimVert M B₂ (fc1bwNext6 s₂) = u₂₀ := hPerB2_next
          exact hPrevNeNext s₂ (hPerimInj B₂ ((h1'.trans h).trans h2'.symm))

        let cycG : Fin 6 → Fin Nv := ![u₂₀, w₀, u₀₁, w₁, u₁₂, w₂]
        have hCycG_inj : Function.Injective cycG := by
          intro i j hEq
          fin_cases i <;> fin_cases j <;> simp [cycG] at hEq
          all_goals first
            | rfl
            | exact False.elim (hw01 hEq)
            | exact False.elim (hw01 hEq.symm)
            | exact False.elim (hw02 hEq)
            | exact False.elim (hw02 hEq.symm)
            | exact False.elim (hw12 hEq)
            | exact False.elim (hw12 hEq.symm)
            | exact False.elim (hu20_01 hEq)
            | exact False.elim (hu20_01 hEq.symm)
            | exact False.elim (hu01_12 hEq)
            | exact False.elim (hu01_12 hEq.symm)
            | exact False.elim (hu12_20 hEq)
            | exact False.elim (hu12_20 hEq.symm)
            | exact False.elim (hCenNePerim _ _ _ hEq)
            | exact False.elim (hCenNePerim _ _ _ hEq.symm)

        
        have hvInPerimEdge : ∀ (b : Fin M × Fin M) (t : Fin 6),
            v ∈ fc1bwPerimEdge M b t ↔
              (b = B₀ ∧ t = s₀) ∨ (b = B₀ ∧ t = fc1bwPrev6 s₀) ∨
              (b = B₁ ∧ t = s₁) ∨ (b = B₁ ∧ t = fc1bwPrev6 s₁) ∨
              (b = B₂ ∧ t = s₂) ∨ (b = B₂ ∧ t = fc1bwPrev6 s₂) := by
          intro b t
          simp only [fc1bwPerimEdge, Finset.mem_insert, Finset.mem_singleton]
          have hNextEqIff : ∀ x y : Fin 6, fc1bwNext6 x = y ↔ x = fc1bwPrev6 y := by decide
          constructor
          · rintro (h | h)
            · rcases (hStar3 c₀ hc₀Int r₀ b t).mp h.symm with h0 | h1 | h2
              · exact Or.inl h0
              · exact Or.inr (Or.inr (Or.inl h1))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
            · rcases (hStar3 c₀ hc₀Int r₀ b (fc1bwNext6 t)).mp h.symm with
                ⟨hb, ht⟩ | ⟨hb, ht⟩ | ⟨hb, ht⟩
              · exact Or.inr (Or.inl ⟨hb, (hNextEqIff t s₀).mp ht⟩)
              · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, (hNextEqIff t s₁).mp ht⟩)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hb, (hNextEqIff t s₂).mp ht⟩))))
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact Or.inl rfl
            · rw [hNextPrev6]; exact Or.inr rfl
            · exact Or.inl hvB₁.symm
            · rw [hNextPrev6]; exact Or.inr hvB₁.symm
            · exact Or.inl hvB₂.symm
            · rw [hNextPrev6]; exact Or.inr hvB₂.symm

        
        have hvBdryIff : (∃ e ∈ surf2BdryEdges Nv T, v ∈ e) ↔ ¬ (B₁ ∈ S ∧ B₂ ∈ S) := by
          constructor
          · rintro ⟨e, heB, hvIn⟩ ⟨hB₁S, hB₂S⟩
            rcases (hBdryChar e).mp heB with ⟨b, _, t, hNbrNotS, rfl⟩
            rcases (hvInPerimEdge b t).mp hvIn with
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hNbrNotS hB₁S
            · exact hNbrNotS hB₂S
            · rw [hNbr1_s1] at hNbrNotS; exact hNbrNotS hB₂S
            · rw [hNbr1_p1] at hNbrNotS; exact hNbrNotS hc₀S
            · rw [hNbr2_s2] at hNbrNotS; exact hNbrNotS hc₀S
            · rw [hNbr2_p2] at hNbrNotS; exact hNbrNotS hB₁S
          · intro hNotBoth
            by_cases hB₁S : B₁ ∈ S
            · have hB₂NotS : B₂ ∉ S := fun hB₂S => hNotBoth ⟨hB₁S, hB₂S⟩
              refine ⟨fc1bwPerimEdge M B₀ (fc1bwPrev6 s₀),
                (hBdryChar _).mpr ⟨B₀, hc₀S, fc1bwPrev6 s₀, hB₂NotS, rfl⟩, ?_⟩
              exact (hvInPerimEdge B₀ (fc1bwPrev6 s₀)).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
            · refine ⟨fc1bwPerimEdge M B₀ s₀,
                (hBdryChar _).mpr ⟨B₀, hc₀S, s₀, hB₁S, rfl⟩, ?_⟩
              exact (hvInPerimEdge B₀ s₀).mpr (Or.inl ⟨rfl, rfl⟩)

        
        have hDiffB₀_s0 : fc1bwBrickTri M B₀ s₀ \ {v} = {w₀, u₀₁} :=
          hTriDiff2 (fun h => hCenNePerim B₀ B₀ s₀ h.symm)
            (fun h => hNext6_ne s₀ (hPerimInj B₀ h).symm)
        have hDiffB₀_p0 : fc1bwBrickTri M B₀ (fc1bwPrev6 s₀) \ {v} = {u₂₀, w₀} := by
          show {w₀, u₂₀, fc1bwPerimVert M B₀ (fc1bwNext6 (fc1bwPrev6 s₀))} \ {v} = {u₂₀, w₀}
          rw [hNextPrev6 s₀]
          exact hTriDiff3 (fun h => hCenNePerim B₀ B₀ s₀ h.symm)
            (fun h => hPrev6_ne s₀ (hPerimInj B₀ h).symm)
        have hDiffB₁_s1 : fc1bwBrickTri M B₁ s₁ \ {v} = {w₁, u₁₂} := by
          show {w₁, fc1bwPerimVert M B₁ s₁, u₁₂} \ {v} = {w₁, u₁₂}
          rw [hvB₁]
          exact hTriDiff2 (fun h => hCenNePerim B₁ B₀ s₀ h.symm)
            (fun h => by rw [← hvB₁] at h; exact hNext6_ne s₁ (hPerimInj B₁ h).symm)
        have hDiffB₁_p1 : fc1bwBrickTri M B₁ (fc1bwPrev6 s₁) \ {v} = {u₀₁, w₁} := by
          show {w₁, fc1bwPerimVert M B₁ (fc1bwPrev6 s₁),
                fc1bwPerimVert M B₁ (fc1bwNext6 (fc1bwPrev6 s₁))} \ {v} = {u₀₁, w₁}
          rw [hPerB1_prev, hNextPrev6 s₁, hvB₁]
          exact hTriDiff3 (fun h => hCenNePerim B₁ B₀ s₀ h.symm)
            (fun h => by
              rw [← hvB₁, ← hPerB1_prev] at h
              exact hPrev6_ne s₁ (hPerimInj B₁ h).symm)
        have hDiffB₂_s2 : fc1bwBrickTri M B₂ s₂ \ {v} = {w₂, u₂₀} := by
          show {w₂, fc1bwPerimVert M B₂ s₂, fc1bwPerimVert M B₂ (fc1bwNext6 s₂)} \ {v} = {w₂, u₂₀}
          rw [hvB₂, hPerB2_next]
          exact hTriDiff2 (fun h => hCenNePerim B₂ B₀ s₀ h.symm)
            (fun h => hPrev6_ne s₀ (hPerimInj B₀ h).symm)
        have hDiffB₂_p2 : fc1bwBrickTri M B₂ (fc1bwPrev6 s₂) \ {v} = {u₁₂, w₂} := by
          show {w₂, fc1bwPerimVert M B₂ (fc1bwPrev6 s₂),
                fc1bwPerimVert M B₂ (fc1bwNext6 (fc1bwPrev6 s₂))} \ {v} = {u₁₂, w₂}
          rw [hPerB2_prev, hNextPrev6 s₂, hvB₂]
          exact hTriDiff3 (fun h => hCenNePerim B₂ B₀ s₀ h.symm)
            (fun h => by
              rw [← hvB₂, ← hPerB2_prev] at h
              exact hPrev6_ne s₂ (hPerimInj B₂ h).symm)

        have hLkPerimChar : ∀ s : Finset (Fin Nv),
            s ∈ lkEdges ↔
              (s = {u₂₀, w₀} ∨ s = {w₀, u₀₁}) ∨
              (B₁ ∈ S ∧ (s = {u₀₁, w₁} ∨ s = {w₁, u₁₂})) ∨
              (B₂ ∈ S ∧ (s = {u₁₂, w₂} ∨ s = {w₂, u₂₀})) := by
          intro s
          simp only [lkEdges, List.mem_map, List.mem_filter, decide_eq_true_eq]
          constructor
          · rintro ⟨f, ⟨hfT, hvIn⟩, rfl⟩
            rcases (hTris_mem S f).mp hfT with ⟨b, hbS, t, rfl⟩
            have hvPE : v ∈ fc1bwPerimEdge M b t := by
              simp only [fc1bwBrickTri, Finset.mem_insert, Finset.mem_singleton] at hvIn
              simp only [fc1bwPerimEdge, Finset.mem_insert, Finset.mem_singleton]
              rcases hvIn with h | h | h
              · exact False.elim (hCenNePerim b B₀ s₀ h.symm)
              · exact Or.inl h
              · exact Or.inr h
            rcases (hvInPerimEdge b t).mp hvPE with
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl (Or.inr hDiffB₀_s0)
            · exact Or.inl (Or.inl hDiffB₀_p0)
            · exact Or.inr (Or.inl ⟨hbS, Or.inr hDiffB₁_s1⟩)
            · exact Or.inr (Or.inl ⟨hbS, Or.inl hDiffB₁_p1⟩)
            · exact Or.inr (Or.inr ⟨hbS, Or.inr hDiffB₂_s2⟩)
            · exact Or.inr (Or.inr ⟨hbS, Or.inl hDiffB₂_p2⟩)
          · rintro ((rfl | rfl) | ⟨hB₁S, rfl | rfl⟩ | ⟨hB₂S, rfl | rfl⟩)
            · refine ⟨fc1bwBrickTri M B₀ (fc1bwPrev6 s₀),
                ⟨(hTris_mem S _).mpr ⟨B₀, hc₀S, fc1bwPrev6 s₀, rfl⟩, ?_⟩, hDiffB₀_p0⟩
              simp [fc1bwBrickTri, hNextPrev6 s₀, B₀, s₀]
            · refine ⟨fc1bwBrickTri M B₀ s₀,
                ⟨(hTris_mem S _).mpr ⟨B₀, hc₀S, s₀, rfl⟩, by simp [fc1bwBrickTri, B₀, s₀]⟩,
                hDiffB₀_s0⟩
            · refine ⟨fc1bwBrickTri M B₁ (fc1bwPrev6 s₁),
                ⟨(hTris_mem S _).mpr ⟨B₁, hB₁S, fc1bwPrev6 s₁, rfl⟩, ?_⟩, hDiffB₁_p1⟩
              dsimp only [v] at hvB₁
              simp [fc1bwBrickTri, hNextPrev6 s₁, hvB₁]
            · refine ⟨fc1bwBrickTri M B₁ s₁,
                ⟨(hTris_mem S _).mpr ⟨B₁, hB₁S, s₁, rfl⟩, ?_⟩, hDiffB₁_s1⟩
              dsimp only [v] at hvB₁
              simp [fc1bwBrickTri, hvB₁]
            · refine ⟨fc1bwBrickTri M B₂ (fc1bwPrev6 s₂),
                ⟨(hTris_mem S _).mpr ⟨B₂, hB₂S, fc1bwPrev6 s₂, rfl⟩, ?_⟩, hDiffB₂_p2⟩
              dsimp only [v] at hvB₂
              simp [fc1bwBrickTri, hNextPrev6 s₂, hvB₂]
            · refine ⟨fc1bwBrickTri M B₂ s₂,
                ⟨(hTris_mem S _).mpr ⟨B₂, hB₂S, s₂, rfl⟩, ?_⟩, hDiffB₂_s2⟩
              dsimp only [v] at hvB₂
              simp [fc1bwBrickTri, hvB₂]

        
        by_cases hB₁S : B₁ ∈ S <;> by_cases hB₂S : B₂ ∈ S
        · 
          have hNoB : ¬ ∃ e ∈ surf2BdryEdges Nv T, v ∈ e :=
            fun hB => (hvBdryIff.mp hB) ⟨hB₁S, hB₂S⟩
          have hC6 : ∀ s : Finset (Fin Nv),
              s ∈ lkEdges ↔ ∃ r : Fin 6, s = {cycG r, cycG (fc1bwNext6 r)} := by
            intro s
            rw [hLkPerimChar]
            constructor
            · rintro ((rfl | rfl) | ⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩)
              · exact ⟨0, rfl⟩
              · exact ⟨1, rfl⟩
              · exact ⟨2, rfl⟩
              · exact ⟨3, rfl⟩
              · exact ⟨4, rfl⟩
              · exact ⟨5, rfl⟩
            · rintro ⟨r, rfl⟩
              fin_cases r
              · exact Or.inl (Or.inl rfl)
              · exact Or.inl (Or.inr rfl)
              · exact Or.inr (Or.inl ⟨hB₁S, Or.inl rfl⟩)
              · exact Or.inr (Or.inl ⟨hB₁S, Or.inr rfl⟩)
              · exact Or.inr (Or.inr ⟨hB₂S, Or.inl rfl⟩)
              · exact Or.inr (Or.inr ⟨hB₂S, Or.inr rfl⟩)
          obtain ⟨hConnC6, hDegC6⟩ := hCycle6Link lkEdges cycG hLkNodup hCycG_inj hC6
          exact ⟨hConnC6, fun hB => False.elim (hNoB hB), fun _ => hDegC6⟩
        · 
          have hYesB : ∃ e ∈ surf2BdryEdges Nv T, v ∈ e :=
            hvBdryIff.mpr (fun h => hB₂S h.2)
          let idx5a : Fin 5 → Fin 6 := fun i => ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩
          have hIdx5a_inj : Function.Injective idx5a :=
            fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) h)
          let g5a : Fin 5 → Fin Nv := cycG ∘ idx5a
          have hP5a : ∀ s : Finset (Fin Nv),
              s ∈ lkEdges ↔ ∃ i : Fin 4, s = {g5a i.castSucc, g5a i.succ} := by
            intro s
            rw [hLkPerimChar]
            constructor
            · rintro ((rfl | rfl) | ⟨_, rfl | rfl⟩ | ⟨hB₂, _⟩)
              · exact ⟨0, rfl⟩
              · exact ⟨1, rfl⟩
              · exact ⟨2, rfl⟩
              · exact ⟨3, rfl⟩
              · exact False.elim (hB₂S hB₂)
            · rintro ⟨i, rfl⟩
              fin_cases i
              · exact Or.inl (Or.inl rfl)
              · exact Or.inl (Or.inr rfl)
              · exact Or.inr (Or.inl ⟨hB₁S, Or.inl rfl⟩)
              · exact Or.inr (Or.inl ⟨hB₁S, Or.inr rfl⟩)
          obtain ⟨hConn5a, hCard5a, hDeg5a⟩ :=
            hPathLink (by decide : 2 ≤ 4) lkEdges g5a hLkNodup (hCycG_inj.comp hIdx5a_inj) hP5a
          exact ⟨hConn5a, fun _ => ⟨hCard5a, hDeg5a⟩, fun hNB => False.elim (hNB hYesB)⟩
        · 
          have hYesB : ∃ e ∈ surf2BdryEdges Nv T, v ∈ e :=
            hvBdryIff.mpr (fun h => hB₁S h.1)
          let idx5b : Fin 5 → Fin 6 := fun i => ⟨(i.val + 4) % 6, Nat.mod_lt _ (by decide)⟩
          have hIdx5b_inj : Function.Injective idx5b := by decide
          let g5b : Fin 5 → Fin Nv := cycG ∘ idx5b
          have hP5b : ∀ s : Finset (Fin Nv),
              s ∈ lkEdges ↔ ∃ i : Fin 4, s = {g5b i.castSucc, g5b i.succ} := by
            intro s
            rw [hLkPerimChar]
            constructor
            · rintro ((rfl | rfl) | ⟨hB₁, _⟩ | ⟨_, rfl | rfl⟩)
              · exact ⟨2, rfl⟩
              · exact ⟨3, rfl⟩
              · exact False.elim (hB₁S hB₁)
              · exact ⟨0, rfl⟩
              · exact ⟨1, rfl⟩
            · rintro ⟨i, rfl⟩
              fin_cases i
              · exact Or.inr (Or.inr ⟨hB₂S, Or.inl rfl⟩)
              · exact Or.inr (Or.inr ⟨hB₂S, Or.inr rfl⟩)
              · exact Or.inl (Or.inl rfl)
              · exact Or.inl (Or.inr rfl)
          obtain ⟨hConn5b, hCard5b, hDeg5b⟩ :=
            hPathLink (by decide : 2 ≤ 4) lkEdges g5b hLkNodup (hCycG_inj.comp hIdx5b_inj) hP5b
          exact ⟨hConn5b, fun _ => ⟨hCard5b, hDeg5b⟩, fun hNB => False.elim (hNB hYesB)⟩
        · 
          have hYesB : ∃ e ∈ surf2BdryEdges Nv T, v ∈ e :=
            hvBdryIff.mpr (fun h => hB₁S h.1)
          let idx3 : Fin 3 → Fin 6 := fun i => ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩
          have hIdx3_inj : Function.Injective idx3 :=
            fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) h)
          let g3 : Fin 3 → Fin Nv := cycG ∘ idx3
          have hP3 : ∀ s : Finset (Fin Nv),
              s ∈ lkEdges ↔ ∃ i : Fin 2, s = {g3 i.castSucc, g3 i.succ} := by
            intro s
            rw [hLkPerimChar]
            constructor
            · rintro ((rfl | rfl) | ⟨hB₁, _⟩ | ⟨hB₂, _⟩)
              · exact ⟨0, rfl⟩
              · exact ⟨1, rfl⟩
              · exact False.elim (hB₁S hB₁)
              · exact False.elim (hB₂S hB₂)
            · rintro ⟨i, rfl⟩
              fin_cases i
              · exact Or.inl (Or.inl rfl)
              · exact Or.inl (Or.inr rfl)
          obtain ⟨hConn3, hCard3, hDeg3⟩ :=
            hPathLink (by decide : 2 ≤ 2) lkEdges g3 hLkNodup (hCycG_inj.comp hIdx3_inj) hP3
          exact ⟨hConn3, fun _ => ⟨hCard3, hDeg3⟩, fun hNB => False.elim (hNB hYesB)⟩

    
    have hSkelConn : IsSimpleGraphConn (surf2Verts Nv T) T := by
      rcases hConn.1 with ⟨c₀, hc₀⟩
      refine ⟨⟨fc1bwCenVert M c₀, (hVerts_mem S _).mpr ⟨c₀, hc₀, Or.inl rfl⟩⟩, ?_⟩
      let rel1 : Fin Nv → Fin Nv → Prop := fun a b => ∃ f ∈ T, a ∈ f ∧ b ∈ f
      have hRel1Sym : ∀ a b, rel1 a b → rel1 b a :=
        fun _ _ ⟨f, hf, ha, hb⟩ => ⟨f, hf, hb, ha⟩
      have hToCen : ∀ c ∈ S, ∀ u : Fin Nv,
          (u = fc1bwCenVert M c ∨ ∃ r : Fin 6, u = fc1bwPerimVert M c r) →
          Relation.ReflTransGen rel1 u (fc1bwCenVert M c) := by
        intro c hcS u hu
        rcases hu with rfl | ⟨r, rfl⟩
        · exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single
            ⟨fc1bwBrickTri M c r, (hTris_mem S _).mpr ⟨c, hcS, r, rfl⟩,
             by simp [fc1bwBrickTri], by simp [fc1bwBrickTri]⟩
      have hCenAdj : ∀ a b : Fin M × Fin M,
          a ∈ S → b ∈ S → fc1bwAdj M a b →
          Relation.ReflTransGen rel1 (fc1bwCenVert M a) (fc1bwCenVert M b) := by
        rintro a b haS hbS ⟨r, hAdjAt⟩
        have haInt : a ∈ fc1bwIntCells M := hSub haS
        have hbEq : b = fc1bwIntNbr M a r := (hIntAdjIff a haInt r b).mp hAdjAt
        subst hbEq
        let p := fc1bwPerimVert M a r
        have hs1 : rel1 (fc1bwCenVert M a) p :=
          ⟨fc1bwBrickTri M a r, (hTris_mem S _).mpr ⟨a, haS, r, rfl⟩,
           by simp [fc1bwBrickTri], by simp [fc1bwBrickTri, p]⟩
        have hpEq : p = fc1bwPerimVert M (fc1bwIntNbr M a r) (fc1bwRot4 r) :=
          (hPerimRot4 a haInt r).symm
        have hs2 : rel1 p (fc1bwCenVert M (fc1bwIntNbr M a r)) :=
          ⟨fc1bwBrickTri M (fc1bwIntNbr M a r) (fc1bwRot4 r),
           (hTris_mem S _).mpr ⟨_, hbS, fc1bwRot4 r, rfl⟩,
           by rw [hpEq]; simp [fc1bwBrickTri], by simp [fc1bwBrickTri]⟩
        exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single hs1) hs2
      have hCenWalk : ∀ {a b : Fin M × Fin M},
          Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ fc1bwAdj M x y) a b →
          Relation.ReflTransGen rel1 (fc1bwCenVert M a) (fc1bwCenVert M b) := by
        intro a b hWalk
        induction hWalk with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih =>
            exact Relation.ReflTransGen.trans ih (hCenAdj _ _ hstep.1 hstep.2.1 hstep.2.2)
      intro u hu v hv
      rcases (hVerts_mem S u).mp hu with ⟨cu, hcuS, hu_form⟩
      rcases (hVerts_mem S v).mp hv with ⟨cv, hcvS, hv_form⟩
      have h1 := hToCen cu hcuS u hu_form
      have h2 := hCenWalk (hConn.2 cu hcuS cv hcvS)
      have h3 := hRelSymm hRel1Sym _ _ (hToCen cv hcvS v hv_form)
      exact Relation.ReflTransGen.trans (Relation.ReflTransGen.trans h1 h2) h3

    
    have hBdryNonempty : (surf2BdryEdges Nv T).Nonempty := by
      obtain ⟨c_min, hc_minS, hMin⟩ :=
        Finset.exists_min_image S (fun c : Fin M × Fin M => c.2.val) hConn.1
      have hc_minInt : c_min ∈ fc1bwIntCells M := hSub hc_minS
      have hAdj0 := (hAdjAt_iff c_min (fc1bwIntNbr M c_min 0) 0).mp (hIntAdjNbr c_min hc_minInt 0)
      have hLt : (fc1bwIntNbr M c_min 0).2.val < c_min.2.val := by
        have hy := hAdj0.2
        dsimp only [cellY, stepYZ] at hy
        simp at hy
        omega
      have hNotInS : fc1bwIntNbr M c_min 0 ∉ S := by
        intro hIn
        have hLe := hMin _ hIn
        omega
      exact ⟨fc1bwPerimEdge M c_min 0,
        (hBdryChar _).mpr ⟨c_min, hc_minS, 0, hNotInS, rfl⟩⟩

    exact ⟨hTNonempty, hTNodup, hTCard3, hEdgeMult12, hVertexLinks,
      hSkelConn, hBdryNonempty, hBdryChar⟩

  · 
    intro S₁ S₂ hSub₁ _hSub₂ hDisj hNoAdj
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨c₁, hc₁S, h₁⟩ := (hVerts_mem S₁ v).mp hv₁
    obtain ⟨c₂, hc₂S, h₂⟩ := (hVerts_mem S₂ v).mp hv₂
    rcases h₁ with hEq₁ | ⟨r₁, hEq₁⟩ <;> rcases h₂ with hEq₂ | ⟨r₂, hEq₂⟩
    · have hcEq := hCenInj (hEq₁.symm.trans hEq₂)
      subst hcEq
      exact Finset.disjoint_left.mp hDisj hc₁S hc₂S
    · exact hCenNePerim c₁ c₂ r₂ (hEq₁.symm.trans hEq₂)
    · exact hCenNePerim c₂ c₁ r₁ (hEq₂.symm.trans hEq₁)
    · have hc₁Int : c₁ ∈ fc1bwIntCells M := hSub₁ hc₁S
      rcases (hStar3 c₁ hc₁Int r₁ c₂ r₂).mp (hEq₂.symm.trans hEq₁) with
        ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Finset.disjoint_left.mp hDisj hc₁S hc₂S
      · exact hNoAdj c₁ hc₁S _ hc₂S ⟨r₁, hIntAdjNbr c₁ hc₁Int r₁⟩
      · exact hNoAdj c₁ hc₁S _ hc₂S ⟨fc1bwPrev6 r₁, hIntAdjNbr c₁ hc₁Int (fc1bwPrev6 r₁)⟩


theorem fc1bw_f2_euler_one_and_peel_step : ∀ (M : ℕ), 6 ≤ M → FC1bwStarAndPseudoSpec M →
      (∀ S : Finset (Fin M × Fin M),
        IsFC1bwPseudoDisk2 M S →
        fc1bwEuler M S ≤ 1 ∧
        (fc1bwEuler M S = 1 →
          IsCombDisk2 (fc1bwNumVerts M) (fc1bwTris M S) ∧
          ∃ cyc : List (Fin (fc1bwNumVerts M)),
            IsBdryCycleWalk2 (fc1bwNumVerts M) (fc1bwTris M S) cyc)) ∧
      fc1bwIsConn M (fc1bwIntCells M) ∧
      fc1bwEuler M (fc1bwIntCells M) = 1 ∧
      (∀ (D : Finset (Fin M × Fin M)) (u : Fin M × Fin M),
        D ⊆ fc1bwIntCells M →
        fc1bwIsConn M D →
        fc1bwEuler M D = 1 →
        u ∈ D →
        (∃ r : Fin 6, fc1bwIntNbr M u r ∉ D) →
        ∀ C' : Finset (Fin M × Fin M),
          (∃ b ∈ D.erase u, C' = fc1bwCompOf M (D.erase u) b) →
          fc1bwEuler M C' = 1) :=
by
  
  have hBdryDeg2 : ∀ (N : ℕ) (tris : List (Finset (Fin N))),
      (∀ v ∈ surf2Verts N tris,
        let lkEdges := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ e ∈ surf2BdryEdges N tris, v ∈ e) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts,
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ e ∈ surf2BdryEdges N tris, v ∈ e) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) →
      ∀ v : Fin N, (∃ e ∈ surf2BdryEdges N tris, v ∈ e) →
        (Finset.univ.filter (fun u : Fin N => ({v, u} : Finset (Fin N)) ∈ surf2BdryEdges N tris)).card = 2 := by
    intro N tris hVertLink v hOnBdry
    rcases hOnBdry with ⟨e₀, he₀_bdry, hv_e₀⟩
    rcases (Finset.mem_filter.mp (Finset.mem_filter.mp he₀_bdry).1).2 with ⟨_, f₀, hf₀, he₀_sub⟩
    have hv_S : v ∈ surf2Verts N tris :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₀, hf₀, he₀_sub hv_e₀⟩
    let lkEdges : List (Finset (Fin N)) :=
      (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
    let lkVerts : Finset (Fin N) :=
      Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
    have hLkLenEq : ∀ u : Fin N, u ≠ v →
        (lkEdges.filter (fun s => decide (u ∈ s))).length =
          (tris.filter (fun f => decide (({v, u} : Finset (Fin N)) ⊆ f))).length := by
      intro u huv
      dsimp only [lkEdges]
      rw [List.filter_map, List.length_map, List.filter_filter]
      congr 1
      refine List.filter_congr fun f _ => ?_
      rw [Bool.eq_iff_iff]
      simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · intro h
        have hu_f : u ∈ f := (Finset.mem_sdiff.mp h.1).1
        exact Finset.insert_subset_iff.mpr ⟨h.2, Finset.singleton_subset_iff.mpr hu_f⟩
      · intro hsub
        have hv_f : v ∈ f := hsub (Finset.mem_insert_self v {u})
        have hu_f : u ∈ f := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
        exact ⟨by simp [hu_f, huv], hv_f⟩
    have hFiltEq :
        lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) =
          Finset.univ.filter (fun u : Fin N => ({v, u} : Finset (Fin N)) ∈ surf2BdryEdges N tris) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hu_lk, hu_len1⟩
        rcases (Finset.mem_filter.mp hu_lk).2 with ⟨s, hs_lk, hu_s⟩
        rcases List.mem_map.mp hs_lk with ⟨f₁, hf₁_filt, rfl⟩
        rcases List.mem_filter.mp hf₁_filt with ⟨hf₁_mem, hvf₁_dec⟩
        have hv_f₁ : v ∈ f₁ := of_decide_eq_true hvf₁_dec
        have hu_f₁ : u ∈ f₁ := (Finset.mem_sdiff.mp hu_s).1
        have huv : u ≠ v := by simpa using (Finset.mem_sdiff.mp hu_s).2
        have he_sub : ({v, u} : Finset (Fin N)) ⊆ f₁ :=
          Finset.insert_subset_iff.mpr ⟨hv_f₁, Finset.singleton_subset_iff.mpr hu_f₁⟩
        have he_edge : ({v, u} : Finset (Fin N)) ∈ surf2Edges N tris :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair huv.symm, f₁, hf₁_mem, he_sub⟩
        rw [hLkLenEq u huv] at hu_len1
        exact Finset.mem_filter.mpr ⟨he_edge, hu_len1⟩
      · intro hvu_bdry
        rcases Finset.mem_filter.mp hvu_bdry with ⟨hvu_edge, hvu_len1⟩
        rcases (Finset.mem_filter.mp hvu_edge).2 with ⟨hvu_card, f₁, hf₁_mem, hvu_sub⟩
        have huv : u ≠ v := by
          intro hEq
          subst hEq
          simp at hvu_card
        have hv_f₁ : v ∈ f₁ := hvu_sub (Finset.mem_insert_self v {u})
        have hu_f₁ : u ∈ f₁ := hvu_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
        have hu_lk : u ∈ lkVerts :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₁ \ {v},
            List.mem_map.mpr ⟨f₁, List.mem_filter.mpr ⟨hf₁_mem, decide_eq_true hv_f₁⟩, rfl⟩,
            by simp [hu_f₁, huv]⟩
        rw [hLkLenEq u huv]
        exact ⟨hu_lk, hvu_len1⟩
    rw [← hFiltEq]
    exact ((hVertLink v hv_S).2.1 ⟨e₀, he₀_bdry, hv_e₀⟩).1

  
  have hPillar1 : ∀ (M : ℕ) (S : Finset (Fin M × Fin M)),
      IsFC1bwPseudoDisk2 M S →
      fc1bwEuler M S ≤ 1 ∧
      (fc1bwEuler M S = 1 → IsCombDisk2 (fc1bwNumVerts M) (fc1bwTris M S)) := by
    intro M S hPseudo
    let Nv := fc1bwNumVerts M
    let T := fc1bwTris M S
    let V_S : Finset (Fin Nv) := surf2Verts Nv T
    let E_S : Finset (Finset (Fin Nv)) := surf2Edges Nv T
    let B_S : Finset (Finset (Fin Nv)) := surf2BdryEdges Nv T
    let F_S : Finset (Finset (Fin Nv)) := T.toFinset
    have hNe : T ≠ [] := hPseudo.1
    have hNodup : T.Nodup := hPseudo.2.1
    have hCard3 : ∀ f ∈ T, f.card = 3 := hPseudo.2.2.1
    have hEdgeMult : ∀ e ∈ E_S,
        (T.filter (fun f => decide (e ⊆ f))).length = 1 ∨
        (T.filter (fun f => decide (e ⊆ f))).length = 2 := hPseudo.2.2.2.1
    have hVertLink := hPseudo.2.2.2.2.1
    have hSkelConn : IsSimpleGraphConn V_S T := hPseudo.2.2.2.2.2.1
    have hBdryNe : B_S.Nonempty := hPseudo.2.2.2.2.2.2.1
    have hZ2_self : ∀ x : ZMod 2, x + x = 0 := CharTwo.add_self_eq_zero
    have hZ2_eq : ∀ x y : ZMod 2, x + y = 0 → x = y := fun _ _ h => CharTwo.add_eq_zero.mp h
    have hZ2_cancel : ∀ a b c : ZMod 2, (a + b) + (b + c) = a + c := by
      intro a b c
      calc (a + b) + (b + c) = a + (b + b) + c := by ring
        _ = a + 0 + c := by rw [hZ2_self]
        _ = a + c := by ring
    have hFilterLen : ∀ e : Finset (Fin Nv),
        (T.filter (fun f => decide (e ⊆ f))).length = (F_S.filter (fun f => e ⊆ f)).card := by
      intro e
      rw [← List.toFinset_card_of_nodup (hNodup.filter _)]
      congr 1
      ext f
      simp [F_S]
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let eV : ↥V_S → (↥V_S → ZMod 2) := fun v u => if u = v then 1 else 0
    let d2 : (↥F_S → ZMod 2) →ₗ[ZMod 2] (↥E_S → ZMod 2) := {
      toFun := fun c e => ∑ f : ↥F_S, if e.1 ⊆ f.1 then c f else 0
      map_add' := fun c₁ c₂ => by
        funext e
        simp only [Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun f _ => ?_
        split_ifs <;> simp
      map_smul' := fun r c => by
        funext e
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        split_ifs <;> ring
    }
    let d1 : (↥E_S → ZMod 2) →ₗ[ZMod 2] (↥V_S → ZMod 2) := {
      toFun := fun w v => ∑ e : ↥E_S, if v.1 ∈ e.1 then w e else 0
      map_add' := fun w₁ w₂ => by
        funext v
        simp only [Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> simp
      map_smul' := fun r w => by
        funext v
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> ring
    }
    let aug : Module.Dual (ZMod 2) (↥V_S → ZMod 2) := {
      toFun := fun x => ∑ v : ↥V_S, x v
      map_add' := fun x₁ x₂ => by simp only [Pi.add_apply, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    }
    have hRange_le_ker : LinearMap.range d2 ≤ LinearMap.ker d1 := by
      rintro _ ⟨c, rfl⟩
      rw [LinearMap.mem_ker]
      funext v
      change (∑ e : ↥E_S, if v.1 ∈ e.1 then (∑ f : ↥F_S, if e.1 ⊆ f.1 then c f else 0) else 0) = 0
      have hPush : ∀ e : ↥E_S,
          (if v.1 ∈ e.1 then (∑ f : ↥F_S, if e.1 ⊆ f.1 then c f else 0) else 0) =
            ∑ f : ↥F_S, if v.1 ∈ e.1 ∧ e.1 ⊆ f.1 then c f else 0 := by
        intro e
        by_cases hve : v.1 ∈ e.1 <;> simp [hve]
      simp_rw [hPush]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun f _ => ?_
      have hf_mem : f.1 ∈ T := List.mem_toFinset.mp f.2
      have hf_card : f.1.card = 3 := hCard3 f.1 hf_mem
      by_cases hvf : v.1 ∈ f.1
      · have her_card : (f.1.erase v.1).card = 2 := by
          rw [Finset.card_erase_of_mem hvf, hf_card]
        obtain ⟨u₁, u₂, hu12, hf_er⟩ := Finset.card_eq_two.mp her_card
        have hu₁_er : u₁ ∈ f.1.erase v.1 := by rw [hf_er]; simp
        have hu₂_er : u₂ ∈ f.1.erase v.1 := by rw [hf_er]; simp
        rcases Finset.mem_erase.mp hu₁_er with ⟨hu₁_ne, hu₁_f⟩
        rcases Finset.mem_erase.mp hu₂_er with ⟨hu₂_ne, hu₂_f⟩
        let e₁ : Finset (Fin Nv) := {v.1, u₁}
        let e₂ : Finset (Fin Nv) := {v.1, u₂}
        have he₁_sub : e₁ ⊆ f.1 :=
          Finset.insert_subset_iff.mpr ⟨hvf, Finset.singleton_subset_iff.mpr hu₁_f⟩
        have he₂_sub : e₂ ⊆ f.1 :=
          Finset.insert_subset_iff.mpr ⟨hvf, Finset.singleton_subset_iff.mpr hu₂_f⟩
        have he₁ : e₁ ∈ E_S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hu₁_ne.symm, f.1, hf_mem, he₁_sub⟩
        have he₂ : e₂ ∈ E_S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hu₂_ne.symm, f.1, hf_mem, he₂_sub⟩
        have he12_ne : (⟨e₁, he₁⟩ : ↥E_S) ≠ ⟨e₂, he₂⟩ := by
          intro hEq
          have hSetEq : e₁ = e₂ := Subtype.ext_iff.mp hEq
          have hu₁_in_e₂ : u₁ ∈ e₂ := by
            rw [← hSetEq]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁)
          rcases Finset.mem_insert.mp hu₁_in_e₂ with h1 | h2
          · exact hu₁_ne h1
          · exact hu12 (Finset.mem_singleton.mp h2)
        have hFiltEq : (Finset.univ : Finset ↥E_S).filter (fun e => v.1 ∈ e.1 ∧ e.1 ⊆ f.1) =
            {⟨e₁, he₁⟩, ⟨e₂, he₂⟩} := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Subtype.ext_iff]
          constructor
          · rintro ⟨hve, hef⟩
            have he_card2 : e.1.card = 2 := (Finset.mem_filter.mp e.2).2.1
            have he_er_card : (e.1.erase v.1).card = 1 := by
              rw [Finset.card_erase_of_mem hve, he_card2]
            obtain ⟨u, he_er⟩ := Finset.card_eq_one.mp he_er_card
            have hu_er : u ∈ e.1.erase v.1 := by rw [he_er]; simp
            rcases Finset.mem_erase.mp hu_er with ⟨hu_ne, hu_e⟩
            have hu_fer : u ∈ f.1.erase v.1 := Finset.mem_erase.mpr ⟨hu_ne, hef hu_e⟩
            rw [hf_er] at hu_fer
            have he_ins : e.1 = {v.1, u} := by
              rw [← Finset.insert_erase hve, he_er]
            rcases Finset.mem_insert.mp hu_fer with rfl | hu2
            · exact Or.inl he_ins
            · rw [Finset.mem_singleton.mp hu2] at he_ins
              exact Or.inr he_ins
          · rintro (hEq1 | hEq2)
            · rw [hEq1]; exact ⟨Finset.mem_insert_self _ _, he₁_sub⟩
            · rw [hEq2]; exact ⟨Finset.mem_insert_self _ _, he₂_sub⟩
        rw [← Finset.sum_filter, hFiltEq, Finset.sum_pair he12_ne]
        exact hZ2_self (c f)
      · refine Finset.sum_eq_zero fun e _ => ?_
        have hnot : ¬ (v.1 ∈ e.1 ∧ e.1 ⊆ f.1) := fun h => hvf (h.2 h.1)
        simp [hnot]
    obtain ⟨v₀_skel, hv₀_skel⟩ := hSkelConn.1
    let vhat₀ : ↥V_S := ⟨v₀_skel, hv₀_skel⟩
    have hAugNe : aug ≠ 0 := by
      intro h0
      have hEval : aug (eV vhat₀) = 0 := by rw [h0]; rfl
      change (∑ v : ↥V_S, if v = vhat₀ then (1 : ZMod 2) else 0) = 0 at hEval
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hEval
      exact one_ne_zero hEval
    have hKerAugCard : Module.finrank (ZMod 2) (LinearMap.ker aug) + 1 = V_S.card := by
      have h := Module.Dual.finrank_ker_add_one_of_ne_zero hAugNe
      rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h
    have hRange_d1_le : LinearMap.range d1 ≤ LinearMap.ker aug := by
      rintro _ ⟨w, rfl⟩
      rw [LinearMap.mem_ker]
      change (∑ v : ↥V_S, ∑ e : ↥E_S, if v.1 ∈ e.1 then w e else 0) = 0
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun e _ => ?_
      rcases (Finset.mem_filter.mp e.2).2 with ⟨he_card, f, hf_mem, he_sub⟩
      obtain ⟨a, b, hab, he_eq⟩ := Finset.card_eq_two.mp he_card
      have ha_e : a ∈ e.1 := by rw [he_eq]; simp
      have hb_e : b ∈ e.1 := by rw [he_eq]; simp
      have ha_V : a ∈ V_S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf_mem, he_sub ha_e⟩
      have hb_V : b ∈ V_S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf_mem, he_sub hb_e⟩
      have hab_sub : (⟨a, ha_V⟩ : ↥V_S) ≠ ⟨b, hb_V⟩ := fun h => hab (Subtype.ext_iff.mp h)
      have hFiltV : (Finset.univ : Finset ↥V_S).filter (fun v => v.1 ∈ e.1) =
          {⟨a, ha_V⟩, ⟨b, hb_V⟩} := by
        ext v
        simp [he_eq, Subtype.ext_iff]
      rw [← Finset.sum_filter, hFiltV, Finset.sum_pair hab_sub]
      exact hZ2_self (w e)
    have hAdjPair : ∀ (a b : Fin Nv) (ha : a ∈ V_S) (hb : b ∈ V_S),
        a ≠ b → (∃ f ∈ T, a ∈ f ∧ b ∈ f) →
        eV ⟨a, ha⟩ + eV ⟨b, hb⟩ ∈ LinearMap.range d1 := by
      intro a b ha hb hab ⟨f, hf, haf, hbf⟩
      let e : Finset (Fin Nv) := {a, b}
      have he_sub : e ⊆ f :=
        Finset.insert_subset_iff.mpr ⟨haf, Finset.singleton_subset_iff.mpr hbf⟩
      have he : e ∈ E_S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hab, f, hf, he_sub⟩
      refine ⟨fun e' => if e' = ⟨e, he⟩ then 1 else 0, ?_⟩
      funext u
      change (∑ e' : ↥E_S, if u.1 ∈ e'.1 then (if e' = ⟨e, he⟩ then (1 : ZMod 2) else 0) else 0) =
        (if u = ⟨a, ha⟩ then (1 : ZMod 2) else 0) + (if u = ⟨b, hb⟩ then (1 : ZMod 2) else 0)
      rw [Finset.sum_eq_single ⟨e, he⟩
        (fun e' _ hne => by simp [hne])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte]
      change (if u.1 ∈ ({a, b} : Finset (Fin Nv)) then (1 : ZMod 2) else 0) = _
      by_cases hua : u.1 = a
      · have hu_eq : u = ⟨a, ha⟩ := Subtype.ext hua
        simp [hu_eq, hab]
      · have hu_nea : u ≠ ⟨a, ha⟩ := fun h => hua (Subtype.ext_iff.mp h)
        by_cases hub : u.1 = b
        · have hu_eq : u = ⟨b, hb⟩ := Subtype.ext hub
          simp [hu_eq, hab.symm]
        · have hu_neb : u ≠ ⟨b, hb⟩ := fun h => hub (Subtype.ext_iff.mp h)
          simp [hua, hub, hu_nea, hu_neb]
    have hDeltaMem : ∀ {u : Fin Nv},
        Relation.ReflTransGen (fun x y => ∃ f ∈ T, x ∈ f ∧ y ∈ f) v₀_skel u →
        ∀ hu : u ∈ V_S,
          eV vhat₀ + eV ⟨u, hu⟩ ∈ LinearMap.range d1 := by
      intro u hPath
      induction hPath with
      | refl =>
        intro hu
        have hEq : (⟨v₀_skel, hu⟩ : ↥V_S) = vhat₀ := rfl
        rw [hEq]
        have hZero : eV vhat₀ + eV vhat₀ = 0 := by
          funext w
          exact hZ2_self _
        rw [hZero]
        exact Submodule.zero_mem _
      | @tail m b _ hstep ih =>
        intro hb
        rcases hstep with ⟨f, hf, hmf, hbf⟩
        have hm : m ∈ V_S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, hmf⟩
        have hdm := ih hm
        by_cases hmb : m = b
        · subst hmb; exact hdm
        · have he_mb := hAdjPair m b hm hb hmb ⟨f, hf, hmf, hbf⟩
          have hSumMem := Submodule.add_mem _ hdm he_mb
          have hSumEq : (eV vhat₀ + eV ⟨m, hm⟩) + (eV ⟨m, hm⟩ + eV ⟨b, hb⟩) =
              eV vhat₀ + eV ⟨b, hb⟩ := by
            funext w
            exact hZ2_cancel _ _ _
          rwa [hSumEq] at hSumMem
    have hKer_le_range_d1 : LinearMap.ker aug ≤ LinearMap.range d1 := by
      intro x hx
      rw [LinearMap.mem_ker] at hx
      change (∑ v : ↥V_S, x v) = 0 at hx
      let S_sum : ↥V_S → ZMod 2 :=
        ∑ v : ↥V_S, x v • (eV vhat₀ + eV v)
      have hSMem : S_sum ∈ LinearMap.range d1 :=
        Submodule.sum_mem _ fun v _ =>
          Submodule.smul_mem _ (x v) (hDeltaMem (hSkelConn.2 v₀_skel hv₀_skel v.1 v.2) v.2)
      have hSEq : S_sum = x := by
        funext u
        simp only [S_sum, eV, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add,
          Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
        by_cases hu0 : u = vhat₀
        · simp only [hu0, ↓reduceIte, hx, zero_add]
        · simp only [hu0, ↓reduceIte, Finset.sum_const_zero, zero_add]
      rwa [hSEq] at hSMem
    have hRange_d1 : LinearMap.range d1 = LinearMap.ker aug :=
      le_antisymm hRange_d1_le hKer_le_range_d1
    have hKerD1Card :
        Module.finrank (ZMod 2) (LinearMap.ker d1) + V_S.card = E_S.card + 1 := by
      have hRN := LinearMap.finrank_range_add_finrank_ker d1
      rw [hRange_d1, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hRN
      omega
    have hGlobalConst : ∀ c₀ : ↥F_S → ZMod 2,
        (∀ (e : Finset (Fin Nv)) (he : e ∈ E_S), e ∉ B_S → (d2 c₀) ⟨e, he⟩ = 0) →
        ∀ f₁ f₂ : ↥F_S, c₀ f₁ = c₀ f₂ := by
      intro c₀ hIntZero
      let c_ext : Finset (Fin Nv) → ZMod 2 := fun f => if hf : f ∈ F_S then c₀ ⟨f, hf⟩ else 0
      have hc_ext_val : ∀ f : ↥F_S, c_ext f.1 = c₀ f := fun f => dif_pos f.2
      have hIntSum0 : ∀ e ∈ E_S, e ∉ B_S → (∑ f ∈ F_S, if e ⊆ f then c_ext f else 0) = 0 := by
        intro e he hnotB
        rw [← Finset.sum_coe_sort F_S (fun f => if e ⊆ f then c_ext f else 0)]
        have hCongr : (∑ f : ↥F_S, if e ⊆ f.1 then c_ext f.1 else 0) = (d2 c₀) ⟨e, he⟩ :=
          Finset.sum_congr rfl fun f _ => by rw [hc_ext_val f]
        rw [hCongr]
        exact hIntZero e he hnotB
      have hLinkConst : ∀ v ∈ V_S, ∀ g₁ ∈ T, ∀ g₂ ∈ T, v ∈ g₁ → v ∈ g₂ →
          c_ext g₁ = c_ext g₂ := by
        intro v hv
        have hShareEdge : ∀ (x : Fin Nv), x ≠ v →
            ∀ h₁ ∈ T, v ∈ h₁ → x ∈ h₁ →
            ∀ h₂ ∈ T, v ∈ h₂ → x ∈ h₂ → c_ext h₁ = c_ext h₂ := by
          intro x hxv h₁ hh₁ hv₁ hx₁ h₂ hh₂ hv₂ hx₂
          by_cases h12 : h₁ = h₂
          · rw [h12]
          · let e : Finset (Fin Nv) := {v, x}
            have he_card : e.card = 2 := Finset.card_pair hxv.symm
            have he_sub₁ : e ⊆ h₁ :=
              Finset.insert_subset_iff.mpr ⟨hv₁, Finset.singleton_subset_iff.mpr hx₁⟩
            have he_sub₂ : e ⊆ h₂ :=
              Finset.insert_subset_iff.mpr ⟨hv₂, Finset.singleton_subset_iff.mpr hx₂⟩
            have he_edge : e ∈ E_S :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_card, h₁, hh₁, he_sub₁⟩
            let S_e : Finset (Finset (Fin Nv)) := F_S.filter (fun f => e ⊆ f)
            have hh₁_S : h₁ ∈ S_e := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hh₁, he_sub₁⟩
            have hh₂_S : h₂ ∈ S_e := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hh₂, he_sub₂⟩
            have hPairSub : ({h₁, h₂} : Finset (Finset (Fin Nv))) ⊆ S_e :=
              Finset.insert_subset_iff.mpr ⟨hh₁_S, Finset.singleton_subset_iff.mpr hh₂_S⟩
            have hPairCard : ({h₁, h₂} : Finset (Finset (Fin Nv))).card = 2 := Finset.card_pair h12
            have hCardGe2 : 2 ≤ S_e.card := by
              have := Finset.card_le_card hPairSub
              omega
            have hLenEq : (T.filter (fun f => decide (e ⊆ f))).length = S_e.card := hFilterLen e
            have hNotBdry : e ∉ B_S := by
              intro hBdry
              have hLen1 : (T.filter (fun f => decide (e ⊆ f))).length = 1 :=
                (Finset.mem_filter.mp hBdry).2
              omega
            have hCardEq2 : S_e.card = 2 := by
              rcases hEdgeMult e he_edge with hL1 | hL2 <;> omega
            have hSe_eq : ({h₁, h₂} : Finset (Finset (Fin Nv))) = S_e :=
              (Finset.subset_iff_eq_of_card_le (by omega)).mp hPairSub
            have hSum0 := hIntSum0 e he_edge hNotBdry
            rw [← Finset.sum_filter] at hSum0
            change (∑ f ∈ S_e, c_ext f) = 0 at hSum0
            rw [← hSe_eq, Finset.sum_pair h12] at hSum0
            exact hZ2_eq _ _ hSum0
        let lkEdges : List (Finset (Fin Nv)) :=
          (T.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts : Finset (Fin Nv) := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        have hLkConn : IsSimpleGraphConn lkVerts lkEdges := (hVertLink v hv).1
        have hWalkEq : ∀ {a b : Fin Nv},
            Relation.ReflTransGen (fun x y => ∃ s ∈ lkEdges, x ∈ s ∧ y ∈ s) a b →
            ∀ h_a ∈ T, v ∈ h_a → a ∈ h_a \ {v} →
            ∀ h_b ∈ T, v ∈ h_b → b ∈ h_b \ {v} → c_ext h_a = c_ext h_b := by
          intro a b hab
          induction hab with
          | refl =>
            intro h_a hh_a hv_a ha_s h_b hh_b hv_b hb_s
            have ha_in : a ∈ h_a := (Finset.mem_sdiff.mp ha_s).1
            have ha_ne : a ≠ v := by simpa using (Finset.mem_sdiff.mp ha_s).2
            have hb_in : a ∈ h_b := (Finset.mem_sdiff.mp hb_s).1
            exact hShareEdge a ha_ne h_a hh_a hv_a ha_in h_b hh_b hv_b hb_in
          | @tail m b _ hstep ih =>
            intro h_a hh_a hv_a ha_s h_b hh_b hv_b hb_s
            rcases hstep with ⟨s, hs_lk, hm_s, hb_s'⟩
            rcases List.mem_map.mp hs_lk with ⟨g, hg_filt, rfl⟩
            rcases List.mem_filter.mp hg_filt with ⟨hg_mem, hvg_dec⟩
            have hv_g : v ∈ g := of_decide_eq_true hvg_dec
            have h1 : c_ext h_a = c_ext g := ih h_a hh_a hv_a ha_s g hg_mem hv_g hm_s
            have hb_g : b ∈ g := (Finset.mem_sdiff.mp hb_s').1
            have hb_ne : b ≠ v := by simpa using (Finset.mem_sdiff.mp hb_s').2
            have hb_in : b ∈ h_b := (Finset.mem_sdiff.mp hb_s).1
            have h2 : c_ext g = c_ext h_b :=
              hShareEdge b hb_ne g hg_mem hv_g hb_g h_b hh_b hv_b hb_in
            exact h1.trans h2
        intro g₁ hg₁ g₂ hg₂ hv₁ hv₂
        have hsdiff_ne : ∀ f ∈ T, v ∈ f → ∃ u, u ∈ f \ {v} := by
          intro f hf hvf
          have hpos : 0 < (f.erase v).card := by
            rw [Finset.card_erase_of_mem hvf, hCard3 f hf]; omega
          obtain ⟨u, hu_er⟩ := Finset.card_pos.mp hpos
          rcases Finset.mem_erase.mp hu_er with ⟨hu_ne, hu_f⟩
          exact ⟨u, by simp [hu_f, hu_ne]⟩
        obtain ⟨u₁, hu₁⟩ := hsdiff_ne g₁ hg₁ hv₁
        obtain ⟨u₂, hu₂⟩ := hsdiff_ne g₂ hg₂ hv₂
        have hu₁_lk : u₁ ∈ lkVerts :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, g₁ \ {v},
            List.mem_map.mpr ⟨g₁, List.mem_filter.mpr ⟨hg₁, decide_eq_true hv₁⟩, rfl⟩, hu₁⟩
        have hu₂_lk : u₂ ∈ lkVerts :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, g₂ \ {v},
            List.mem_map.mpr ⟨g₂, List.mem_filter.mpr ⟨hg₂, decide_eq_true hv₂⟩, rfl⟩, hu₂⟩
        exact hWalkEq (hLkConn.2 u₁ hu₁_lk u₂ hu₂_lk) g₁ hg₁ hv₁ hu₁ g₂ hg₂ hv₂ hu₂
      have hGlobalWalk : ∀ {a b : Fin Nv},
          Relation.ReflTransGen (fun x y => ∃ g ∈ T, x ∈ g ∧ y ∈ g) a b →
          ∀ h_a ∈ T, a ∈ h_a → ∀ h_b ∈ T, b ∈ h_b → c_ext h_a = c_ext h_b := by
        intro a b hab
        induction hab with
        | refl =>
          intro h_a hh_a ha_in h_b hh_b hb_in
          have ha_V : a ∈ V_S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_a, hh_a, ha_in⟩
          exact hLinkConst a ha_V h_a hh_a h_b hh_b ha_in hb_in
        | @tail m b _ hstep ih =>
          intro h_a hh_a ha_in h_b hh_b hb_in
          rcases hstep with ⟨g, hg, hmg, hbg⟩
          have hb_V : b ∈ V_S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hg, hbg⟩
          exact (ih h_a hh_a ha_in g hg hmg).trans (hLinkConst b hb_V g hg h_b hh_b hbg hb_in)
      intro f₁ f₂
      have hf₁_mem : f₁.1 ∈ T := List.mem_toFinset.mp f₁.2
      have hf₂_mem : f₂.1 ∈ T := List.mem_toFinset.mp f₂.2
      obtain ⟨a₁, ha₁_f₁⟩ := Finset.card_pos.mp (by rw [hCard3 f₁.1 hf₁_mem]; omega)
      obtain ⟨a₂, ha₂_f₂⟩ := Finset.card_pos.mp (by rw [hCard3 f₂.1 hf₂_mem]; omega)
      have ha₁_V : a₁ ∈ V_S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₁.1, hf₁_mem, ha₁_f₁⟩
      have ha₂_V : a₂ ∈ V_S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₂.1, hf₂_mem, ha₂_f₂⟩
      rw [← hc_ext_val f₁, ← hc_ext_val f₂]
      exact hGlobalWalk (hSkelConn.2 a₁ ha₁_V a₂ ha₂_V) f₁.1 hf₁_mem ha₁_f₁ f₂.1 hf₂_mem ha₂_f₂
    have hBdryEval : ∀ (e : Finset (Fin Nv)) (heB : e ∈ B_S),
        ∃ f₀ : ↥F_S, ∀ c₀ : ↥F_S → ZMod 2,
          (d2 c₀) ⟨e, (Finset.mem_filter.mp heB).1⟩ = c₀ f₀ := by
      intro e heB
      have he_len1 : (T.filter (fun f => decide (e ⊆ f))).length = 1 :=
        (Finset.mem_filter.mp heB).2
      have he_card1 : (F_S.filter (fun f => e ⊆ f)).card = 1 := by
        rw [← hFilterLen e]; exact he_len1
      obtain ⟨f₀, hf₀_sing⟩ := Finset.card_eq_one.mp he_card1
      have hf₀_filt : f₀ ∈ F_S.filter (fun f => e ⊆ f) := by rw [hf₀_sing]; simp
      rcases Finset.mem_filter.mp hf₀_filt with ⟨hf₀_F, he_sub_f₀⟩
      refine ⟨⟨f₀, hf₀_F⟩, fun c₀ => ?_⟩
      change (∑ f : ↥F_S, if e ⊆ f.1 then c₀ f else 0) = c₀ ⟨f₀, hf₀_F⟩
      rw [Finset.sum_eq_single ⟨f₀, hf₀_F⟩
        (fun f _ hne => by
          have hnsub : ¬ (e ⊆ f.1) := by
            intro hsub
            have hf_in : f.1 ∈ F_S.filter (fun g => e ⊆ g) := Finset.mem_filter.mpr ⟨f.2, hsub⟩
            rw [hf₀_sing, Finset.mem_singleton] at hf_in
            exact hne (Subtype.ext hf_in)
          simp [hnsub])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp [he_sub_f₀]
    have hInj_d2 : Function.Injective d2 := by
      intro c₁ c₂ hEq
      let c₀ : ↥F_S → ZMod 2 := c₁ - c₂
      have hc₀ : d2 c₀ = 0 := by
        dsimp only [c₀]; rw [map_sub, hEq, sub_self]
      have hConst := hGlobalConst c₀ (fun e he _ => by rw [hc₀]; rfl)
      obtain ⟨e₀, he₀_B⟩ := hBdryNe
      obtain ⟨f₀, hf₀_eval⟩ := hBdryEval e₀ he₀_B
      have hc₀_f₀ : c₀ f₀ = 0 := by
        rw [← hf₀_eval c₀, hc₀]; rfl
      have hc₀_zero : c₀ = 0 := by
        funext f
        rw [hConst f f₀, hc₀_f₀]
        rfl
      exact sub_eq_zero.mp hc₀_zero
    have hRangeD2Card : Module.finrank (ZMod 2) (LinearMap.range d2) = T.length := by
      rw [LinearMap.finrank_range_of_inj hInj_d2, Module.finrank_fintype_fun_eq_card,
        Fintype.card_coe]
      exact List.toFinset_card_of_nodup hNodup
    have hRankLe : T.length ≤ Module.finrank (ZMod 2) (LinearMap.ker d1) := by
      rw [← hRangeD2Card]
      exact Submodule.finrank_mono hRange_le_ker
    have hEulerLe1 : fc1bwEuler M S ≤ 1 := by
      change (V_S.card : ℤ) - (E_S.card : ℤ) + (T.length : ℤ) ≤ 1
      omega
    refine ⟨hEulerLe1, ?_⟩
    intro hEuler1
    have hEuler1' : (V_S.card : ℤ) - (E_S.card : ℤ) + (T.length : ℤ) = 1 := hEuler1
    have hRangeEqKer : LinearMap.range d2 = LinearMap.ker d1 :=
      Submodule.eq_of_le_of_finrank_eq hRange_le_ker (by omega)
    refine ⟨hNe, hNodup, hCard3, hEdgeMult, hVertLink, hSkelConn, hBdryNe, ?_, hEuler1⟩
    intro u₀ hu₀_bdry v₀ hv₀_bdry
    let R_B (a b : Fin Nv) : Prop := ∃ e ∈ B_S, a ∈ e ∧ b ∈ e
    by_contra hNotConn
    rcases hu₀_bdry with ⟨e_u₀, he_u₀_B, hu₀_in⟩
    rcases hv₀_bdry with ⟨e_v₀, he_v₀_B, hv₀_in⟩
    let P_reach (e : Finset (Fin Nv)) : Prop :=
      e ∈ B_S ∧ ∃ w ∈ e, Relation.ReflTransGen R_B u₀ w
    let instP : DecidablePred P_reach := Classical.decPred P_reach
    let z₀ : ↥E_S → ZMod 2 := fun e => @ite _ (P_reach e.1) (instP e.1) 1 0
    have hz₀_ker : z₀ ∈ LinearMap.ker d1 := by
      rw [LinearMap.mem_ker]
      funext v
      change (∑ e : ↥E_S, if v.1 ∈ e.1 then z₀ e else 0) = 0
      by_cases hvCase : (∃ e ∈ B_S, v.1 ∈ e) ∧ Relation.ReflTransGen R_B u₀ v.1
      · rcases hvCase with ⟨hOnB, hRv⟩
        have hCard2 := hBdryDeg2 Nv T hVertLink v.1 hOnB
        obtain ⟨u₁, u₂, hu12, hNbrEq⟩ := Finset.card_eq_two.mp hCard2
        have hu₁_mem : u₁ ∈ Finset.univ.filter (fun u : Fin Nv => ({v.1, u} : Finset (Fin Nv)) ∈ B_S) := by
          rw [hNbrEq]; simp
        have hu₂_mem : u₂ ∈ Finset.univ.filter (fun u : Fin Nv => ({v.1, u} : Finset (Fin Nv)) ∈ B_S) := by
          rw [hNbrEq]; simp
        have he₁_B : ({v.1, u₁} : Finset (Fin Nv)) ∈ B_S := (Finset.mem_filter.mp hu₁_mem).2
        have he₂_B : ({v.1, u₂} : Finset (Fin Nv)) ∈ B_S := (Finset.mem_filter.mp hu₂_mem).2
        let ehat₁ : ↥E_S := ⟨{v.1, u₁}, (Finset.mem_filter.mp he₁_B).1⟩
        let ehat₂ : ↥E_S := ⟨{v.1, u₂}, (Finset.mem_filter.mp he₂_B).1⟩
        have hu₁_ne_v : u₁ ≠ v.1 := by
          have hc2 : ({v.1, u₁} : Finset (Fin Nv)).card = 2 :=
            (Finset.mem_filter.mp ehat₁.2).2.1
          intro hEq; subst hEq; simp at hc2
        have hehat_ne : ehat₁ ≠ ehat₂ := by
          intro hEq
          have hSetEq : ({v.1, u₁} : Finset (Fin Nv)) = {v.1, u₂} := Subtype.ext_iff.mp hEq
          have hu₁_in : u₁ ∈ ({v.1, u₂} : Finset (Fin Nv)) := by
            rw [← hSetEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁)
          rcases Finset.mem_insert.mp hu₁_in with h1 | h2
          · exact hu₁_ne_v h1
          · exact hu12 (Finset.mem_singleton.mp h2)
        have hTermEq : ∀ e : ↥E_S,
            (if v.1 ∈ e.1 then z₀ e else 0) =
              (if e = ehat₁ then (1 : ZMod 2) else 0) + (if e = ehat₂ then (1 : ZMod 2) else 0) := by
          intro e
          by_cases h1 : e = ehat₁
          · subst h1
            have hP1 : P_reach ehat₁.1 := ⟨he₁_B, v.1, Finset.mem_insert_self _ _, hRv⟩
            have hv1 : v.1 ∈ ehat₁.1 := Finset.mem_insert_self _ _
            simp only [hv1, ↓reduceIte, hehat_ne, z₀, if_pos hP1, add_zero]
          · by_cases h2 : e = ehat₂
            · subst h2
              have hP2 : P_reach ehat₂.1 := ⟨he₂_B, v.1, Finset.mem_insert_self _ _, hRv⟩
              have hv2 : v.1 ∈ ehat₂.1 := Finset.mem_insert_self _ _
              simp only [hv2, ↓reduceIte, h1, z₀, if_pos hP2, zero_add]
            · simp only [h1, h2, ↓reduceIte, add_zero]
              by_cases hve : v.1 ∈ e.1
              · have hnP : ¬ P_reach e.1 := by
                  rintro ⟨heB, _⟩
                  have he_card2 : e.1.card = 2 := (Finset.mem_filter.mp e.2).2.1
                  have her_card1 : (e.1.erase v.1).card = 1 := by
                    rw [Finset.card_erase_of_mem hve, he_card2]
                  obtain ⟨u, he_er⟩ := Finset.card_eq_one.mp her_card1
                  have he_ins : e.1 = {v.1, u} := by
                    rw [← Finset.insert_erase hve, he_er]
                  have hu_filt : u ∈ Finset.univ.filter (fun x : Fin Nv => ({v.1, x} : Finset (Fin Nv)) ∈ B_S) := by
                    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                    rwa [← he_ins]
                  rw [hNbrEq] at hu_filt
                  rcases Finset.mem_insert.mp hu_filt with rfl | hu_eq2
                  · exact h1 (Subtype.ext he_ins)
                  · rw [Finset.mem_singleton.mp hu_eq2] at he_ins
                    exact h2 (Subtype.ext he_ins)
                simp only [hve, ↓reduceIte, z₀, if_neg hnP]
              · simp only [hve, ↓reduceIte]
        calc (∑ e : ↥E_S, if v.1 ∈ e.1 then z₀ e else 0)
            = ∑ e : ↥E_S, ((if e = ehat₁ then (1 : ZMod 2) else 0) +
                (if e = ehat₂ then (1 : ZMod 2) else 0)) :=
              Finset.sum_congr rfl fun e _ => hTermEq e
          _ = (∑ e : ↥E_S, if e = ehat₁ then (1 : ZMod 2) else 0) +
              (∑ e : ↥E_S, if e = ehat₂ then (1 : ZMod 2) else 0) :=
              Finset.sum_add_distrib
          _ = 1 + 1 := by simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          _ = 0 := hZ2_self 1
      · refine Finset.sum_eq_zero fun e _ => ?_
        by_cases hve : v.1 ∈ e.1
        · have hnP : ¬ P_reach e.1 := by
            rintro ⟨heB, w, hw_e, hRw⟩
            exact hvCase ⟨⟨e.1, heB, hve⟩, hRw.tail ⟨e.1, heB, hw_e, hve⟩⟩
          simp only [hve, ↓reduceIte, z₀, if_neg hnP]
        · simp only [hve, ↓reduceIte]
    rw [← hRangeEqKer] at hz₀_ker
    rcases hz₀_ker with ⟨c₀, hc₀⟩
    have hConst := hGlobalConst c₀ (fun e he hnotB => by
      rw [hc₀]
      have hnP : ¬ P_reach e := fun hP => hnotB hP.1
      exact if_neg hnP)
    obtain ⟨f_u₀, hf_u₀_eval⟩ := hBdryEval e_u₀ he_u₀_B
    obtain ⟨f_v₀, hf_v₀_eval⟩ := hBdryEval e_v₀ he_v₀_B
    have hc_u₀ : c₀ f_u₀ = 1 := by
      rw [← hf_u₀_eval c₀, hc₀]
      have hPu : P_reach e_u₀ := ⟨he_u₀_B, u₀, hu₀_in, Relation.ReflTransGen.refl⟩
      exact if_pos hPu
    have hc_v₀ : c₀ f_v₀ = 0 := by
      rw [← hf_v₀_eval c₀, hc₀]
      have hnPv : ¬ P_reach e_v₀ := by
        rintro ⟨_, w, hw_in, hRw⟩
        exact hNotConn (hRw.tail ⟨e_v₀, he_v₀_B, hw_in, hv₀_in⟩)
      exact if_neg hnPv
    have h10 : (1 : ZMod 2) = 0 := by
      rw [← hc_u₀, hConst f_u₀ f_v₀, hc_v₀]
    exact one_ne_zero h10

  
  have hPillar2 : ∀ (N : ℕ) (tris : List (Finset (Fin N))),
      IsCombDisk2 N tris →
      ∃ cyc : List (Fin N), IsBdryCycleWalk2 N tris cyc := by
    intro N tris hDisk
    let B := surf2BdryEdges N tris
    have hVertLink := hDisk.2.2.2.2.1
    have hBdryNe : B.Nonempty := hDisk.2.2.2.2.2.2.1
    have hBdryConn := hDisk.2.2.2.2.2.2.2.1
    let nbrs (v : Fin N) : Finset (Fin N) :=
      Finset.univ.filter (fun u => ({v, u} : Finset (Fin N)) ∈ B)
    have hNbrCard2 : ∀ v : Fin N, (∃ e ∈ B, v ∈ e) → (nbrs v).card = 2 :=
      hBdryDeg2 N tris hVertLink
    have hBdryNeSelf : ∀ {v u : Fin N}, ({v, u} : Finset (Fin N)) ∈ B → u ≠ v := by
      intro v u hvu hEq
      subst hEq
      have hc2 : ({u, u} : Finset (Fin N)).card = 2 :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hvu).1).2.1
      simp at hc2
    obtain ⟨e₀, he₀_B⟩ := hBdryNe
    have he₀_card2 : e₀.card = 2 :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp he₀_B).1).2.1
    obtain ⟨v₀, v₁, hv01, he₀_eq⟩ := Finset.card_eq_two.mp he₀_card2
    have hv01_B : ({v₀, v₁} : Finset (Fin N)) ∈ B := he₀_eq ▸ he₀_B
    let IsBdryPath (w : List (Fin N)) : Prop :=
      2 ≤ w.length ∧
      w.Nodup ∧
      (∀ h0 : 0 < w.length, w[0]'h0 = v₀) ∧
      ∀ (i : ℕ) (hi : i + 1 < w.length),
        ({w[i]'(Nat.lt_of_succ_lt hi), w[i + 1]'hi} : Finset (Fin N)) ∈ B
    have hw₀_path : IsBdryPath [v₀, v₁] := by
      refine ⟨by simp, by simp [hv01], fun _ => rfl, ?_⟩
      intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      exact hv01_B
    have hNodupLenLe : ∀ {w : List (Fin N)}, w.Nodup → w.length ≤ N := by
      intro w hw
      have h := hw.length_le_card
      rwa [Fintype.card_fin] at h
    let S_len : Finset ℕ :=
      @Finset.filter ℕ (fun L => ∃ w : List (Fin N), IsBdryPath w ∧ w.length = L)
        (Classical.decPred _) (Finset.range (N + 1))
    have h2_mem : 2 ∈ S_len := by
      refine (@Finset.mem_filter ℕ _ (Classical.decPred _) _ 2).mpr ⟨?_, ⟨[v₀, v₁], hw₀_path, rfl⟩⟩
      rw [Finset.mem_range]
      have h2le : ([v₀, v₁] : List (Fin N)).length ≤ N := hNodupLenLe hw₀_path.2.1
      simp at h2le
      omega
    obtain ⟨L, hL_mem, hL_max⟩ := Finset.exists_max_image S_len id ⟨2, h2_mem⟩
    rcases ((@Finset.mem_filter ℕ _ (Classical.decPred _) _ L).mp hL_mem).2 with ⟨cyc, hPath, hLen⟩
    have hL2 : 2 ≤ L := hLen ▸ hPath.1
    have hCycNodup : cyc.Nodup := hPath.2.1
    have hCyc0 : cyc[0]'(by omega) = v₀ := hPath.2.2.1 (by omega)
    let w_last : Fin N := cyc[L - 1]'(by omega)
    let w_prev : Fin N := cyc[L - 2]'(by omega)
    have hPrevLastB : ({w_prev, w_last} : Finset (Fin N)) ∈ B := by
      have hEdge := hPath.2.2.2 (L - 2) (by omega)
      have hIdx : L - 2 + 1 = L - 1 := by omega
      have hCongr : cyc[L - 2 + 1]'(by omega) = w_last := by
        dsimp only [w_last]; congr 1
      rwa [hCongr] at hEdge
    have hLastPrevB : ({w_last, w_prev} : Finset (Fin N)) ∈ B := by
      rwa [Finset.pair_comm]
    have hw_prev_nbr : w_prev ∈ nbrs w_last :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLastPrevB⟩
    have hCardLast : (nbrs w_last).card = 2 :=
      hNbrCard2 w_last ⟨{w_last, w_prev}, hLastPrevB, Finset.mem_insert_self _ _⟩
    obtain ⟨na, nb, hnab, hNbrLastEq⟩ := Finset.card_eq_two.mp hCardLast
    let u_next : Fin N := if w_prev = na then nb else na
    have hu_next_nbr : u_next ∈ nbrs w_last := by
      rw [hNbrLastEq]
      dsimp only [u_next]
      split_ifs <;> simp
    have hu_next_ne_prev : u_next ≠ w_prev := by
      have hw_in : w_prev ∈ ({na, nb} : Finset (Fin N)) := hNbrLastEq ▸ hw_prev_nbr
      dsimp only [u_next]
      rcases Finset.mem_insert.mp hw_in with rfl | hwb
      · simp [hnab.symm]
      · rw [Finset.mem_singleton.mp hwb]
        simp [hnab.symm, hnab]
    have hLastNextB : ({w_last, u_next} : Finset (Fin N)) ∈ B :=
      (Finset.mem_filter.mp hu_next_nbr).2
    have hu_next_ne_last : u_next ≠ w_last := hBdryNeSelf hLastNextB
    have hu_next_in_cyc : u_next ∈ cyc := by
      by_contra hu_not_cyc
      let cyc' : List (Fin N) := cyc ++ [u_next]
      have hLen' : cyc'.length = L + 1 := by simp [cyc', hLen]
      have hNodup' : cyc'.Nodup := by
        refine List.nodup_append.mpr ⟨hCycNodup, List.nodup_singleton u_next, ?_⟩
        intro x hx y hy hxy
        rw [List.mem_singleton.mp hy] at hxy
        exact hu_not_cyc (hxy ▸ hx)
      have hPath' : IsBdryPath cyc' := by
        refine ⟨by omega, hNodup', ?_, ?_⟩
        · intro h0
          rw [List.getElem_append_left (by omega : 0 < cyc.length)]
          exact hCyc0
        · intro i hi
          by_cases hiL : i + 1 < L
          · rw [List.getElem_append_left (by omega : i < cyc.length),
                List.getElem_append_left (by omega : i + 1 < cyc.length)]
            exact hPath.2.2.2 i (by omega)
          · have hi_eq : i = L - 1 := by omega
            subst hi_eq
            have hLeft : cyc'[L - 1]'(Nat.lt_of_succ_lt hi) = w_last :=
              List.getElem_append_left (by omega : L - 1 < cyc.length)
            have hRight : cyc'[L - 1 + 1]'hi = u_next := by
              rw [List.getElem_append_right (by omega : cyc.length ≤ L - 1 + 1)]
              have hSub0 : L - 1 + 1 - cyc.length = 0 := by omega
              simp [hSub0]
            rw [hLeft, hRight]
            exact hLastNextB
      have hLp1_mem : L + 1 ∈ S_len := by
        refine (@Finset.mem_filter ℕ _ (Classical.decPred _) _ (L + 1)).mpr
          ⟨Finset.mem_range.mpr ?_, ⟨cyc', hPath', hLen'⟩⟩
        have hLeN := hNodupLenLe hNodup'
        omega
      have hLeL : L + 1 ≤ L := hL_max (L + 1) hLp1_mem
      omega
    obtain ⟨idx, hIdx_lt, hIdx_eq⟩ := List.mem_iff_getElem.mp hu_next_in_cyc
    have hIdx_ne_last : idx ≠ L - 1 := by
      intro hEq
      apply hu_next_ne_last
      rw [← hIdx_eq]
      dsimp only [w_last]
      congr 1
    have hIdx_ne_prev : idx ≠ L - 2 := by
      intro hEq
      apply hu_next_ne_prev
      rw [← hIdx_eq]
      dsimp only [w_prev]
      congr 1
    have hIdx_lt2 : idx + 2 < L := by omega
    have hL3 : 3 ≤ cyc.length := by omega
    have hIdx0 : idx = 0 := by
      by_contra hIdx_pos
      let x₁ : Fin N := cyc[idx - 1]'(by omega)
      let x₂ : Fin N := cyc[idx + 1]'(by omega)
      let x₃ : Fin N := cyc[L - 1]'(by omega)
      have hx12 : x₁ ≠ x₂ := fun h => by
        have := (hCycNodup.getElem_inj_iff).mp h; omega
      have hx13 : x₁ ≠ x₃ := fun h => by
        have := (hCycNodup.getElem_inj_iff).mp h; omega
      have hx23 : x₂ ≠ x₃ := fun h => by
        have := (hCycNodup.getElem_inj_iff).mp h; omega
      have hCard3Sub : ({x₁, x₂, x₃} : Finset (Fin N)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hx12, hx13]), Finset.card_pair hx23]
      have hx₁_nbr : x₁ ∈ nbrs (cyc[idx]'hIdx_lt) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [Finset.pair_comm]
        have hEdge := hPath.2.2.2 (idx - 1) (by omega)
        have hCongr : cyc[idx - 1 + 1]'(by omega) = cyc[idx]'hIdx_lt := by congr 1; omega
        rwa [hCongr] at hEdge
      have hx₂_nbr : x₂ ∈ nbrs (cyc[idx]'hIdx_lt) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPath.2.2.2 idx (by omega)⟩
      have hx₃_nbr : x₃ ∈ nbrs (cyc[idx]'hIdx_lt) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hIdx_eq, Finset.pair_comm]
        exact hLastNextB
      have hSub3 : ({x₁, x₂, x₃} : Finset (Fin N)) ⊆ nbrs (cyc[idx]'hIdx_lt) :=
        Finset.insert_subset_iff.mpr ⟨hx₁_nbr,
          Finset.insert_subset_iff.mpr ⟨hx₂_nbr, Finset.singleton_subset_iff.mpr hx₃_nbr⟩⟩
      have hCardIdx2 : (nbrs (cyc[idx]'hIdx_lt)).card = 2 :=
        hNbrCard2 (cyc[idx]'hIdx_lt)
          ⟨{cyc[idx]'hIdx_lt, x₂}, hPath.2.2.2 idx (by omega), Finset.mem_insert_self _ _⟩
      have hLe := Finset.card_le_card hSub3
      omega
    have hCloseEdgeB : ({cyc[cyc.length - 1]'(by omega), cyc[0]'(by omega)} : Finset (Fin N)) ∈ B := by
      have h1 : cyc[cyc.length - 1]'(by omega) = w_last := by dsimp only [w_last]; congr 1; omega
      have h2 : cyc[0]'(by omega) = u_next := by rw [← hIdx_eq]; congr 1; omega
      rw [h1, h2]
      exact hLastNextB
    have hModEdges : ∀ k : Fin cyc.length,
        ({cyc[k.val]'k.isLt,
          cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
            Finset (Fin N)) ∈ B := by
      intro k
      by_cases hk : k.val + 1 < cyc.length
      · have hMod : (k.val + 1) % cyc.length = k.val + 1 := Nat.mod_eq_of_lt hk
        have hCongr : cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
            cyc[k.val + 1]'hk := by congr 1
        rw [hCongr]
        exact hPath.2.2.2 k.val hk
      · have hk_last : k.val = cyc.length - 1 := by omega
        have hk_mod0 : (k.val + 1) % cyc.length = 0 := by
          have hEq : k.val + 1 = cyc.length := by omega
          rw [hEq, Nat.mod_self]
        have hCongr1 : cyc[k.val]'k.isLt = cyc[cyc.length - 1]'(by omega) := by congr 1
        have hCongr2 : cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
            cyc[0]'(by omega) := by congr 1
        rw [hCongr1, hCongr2]
        exact hCloseEdgeB
    have hNbrInCyc : ∀ (k : Fin cyc.length) (u : Fin N),
        u ∈ nbrs (cyc[k.val]'k.isLt) → u ∈ cyc := by
      intro k u hu_nbr
      let M_c := cyc.length
      have hMc_pos : 0 < M_c := by omega
      let p : ℕ := (k.val + M_c - 1) % M_c
      let q : ℕ := (k.val + 1) % M_c
      have hp : p < M_c := Nat.mod_lt _ hMc_pos
      have hq : q < M_c := Nat.mod_lt _ hMc_pos
      have hp_succ : (p + 1) % M_c = k.val := by
        dsimp only [p]
        by_cases hk0 : k.val = 0
        · have hsub : k.val + M_c - 1 = M_c - 1 := by omega
          rw [hsub, Nat.mod_eq_of_lt (by omega : M_c - 1 < M_c)]
          have hadd : M_c - 1 + 1 = M_c := by omega
          rw [hadd, Nat.mod_self]; omega
        · have hsub : k.val + M_c - 1 = (k.val - 1) + M_c := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k.val - 1 < M_c)]
          have hadd : k.val - 1 + 1 = k.val := by omega
          rw [hadd, Nat.mod_eq_of_lt k.isLt]
      have hp_ne_q : p ≠ q := by
        dsimp only [p, q]
        by_cases hk0 : k.val = 0
        · have hsub : k.val + M_c - 1 = M_c - 1 := by omega
          have h1 : k.val + 1 = 1 := by omega
          rw [hsub, h1, Nat.mod_eq_of_lt (by omega : M_c - 1 < M_c),
            Nat.mod_eq_of_lt (by omega : 1 < M_c)]
          omega
        · have hsub : k.val + M_c - 1 = (k.val - 1) + M_c := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k.val - 1 < M_c)]
          by_cases hk1 : k.val + 1 < M_c
          · rw [Nat.mod_eq_of_lt hk1]; omega
          · have hkM : k.val + 1 = M_c := by omega
            rw [hkM, Nat.mod_self]; omega
      have hNePQ : cyc[p]'hp ≠ cyc[q]'hq := fun hEq =>
        hp_ne_q ((hCycNodup.getElem_inj_iff).mp hEq)
      have hp_nbr : cyc[p]'hp ∈ nbrs (cyc[k.val]'k.isLt) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [Finset.pair_comm]
        have hEdgeP := hModEdges ⟨p, hp⟩
        have hCongr : cyc[(p + 1) % M_c]'(Nat.mod_lt _ hMc_pos) = cyc[k.val]'k.isLt := by
          congr 1
        rwa [hCongr] at hEdgeP
      have hq_nbr : cyc[q]'hq ∈ nbrs (cyc[k.val]'k.isLt) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hModEdges k⟩
      have hSubPQ : ({cyc[p]'hp, cyc[q]'hq} : Finset (Fin N)) ⊆ nbrs (cyc[k.val]'k.isLt) :=
        Finset.insert_subset_iff.mpr ⟨hp_nbr, Finset.singleton_subset_iff.mpr hq_nbr⟩
      have hCardK2 : (nbrs (cyc[k.val]'k.isLt)).card = 2 :=
        hNbrCard2 (cyc[k.val]'k.isLt)
          ⟨{cyc[k.val]'k.isLt, cyc[q]'hq}, hModEdges k, Finset.mem_insert_self _ _⟩
      have hPairCard : ({cyc[p]'hp, cyc[q]'hq} : Finset (Fin N)).card = 2 := Finset.card_pair hNePQ
      have hEqPQ : ({cyc[p]'hp, cyc[q]'hq} : Finset (Fin N)) = nbrs (cyc[k.val]'k.isLt) :=
        (Finset.subset_iff_eq_of_card_le (by omega)).mp hSubPQ
      rw [← hEqPQ] at hu_nbr
      rcases Finset.mem_insert.mp hu_nbr with rfl | huq
      · exact List.getElem_mem hp
      · rw [Finset.mem_singleton.mp huq]
        exact List.getElem_mem hq
    refine ⟨cyc, hL3, hCycNodup, ?_, hModEdges⟩
    intro v
    constructor
    · intro hv_cyc
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv_cyc
      exact ⟨_, hModEdges ⟨k, hk⟩, Finset.mem_insert_self _ _⟩
    · intro hv_bdry
      have hv₀_bdry : ∃ e ∈ B, v₀ ∈ e :=
        ⟨{v₀, v₁}, hv01_B, Finset.mem_insert_self _ _⟩
      have hWalk := hBdryConn v₀ hv₀_bdry v hv_bdry
      have hLift : ∀ {z : Fin N},
          Relation.ReflTransGen (fun a b => ∃ e ∈ B, a ∈ e ∧ b ∈ e) v₀ z → z ∈ cyc := by
        intro z hRel
        induction hRel with
        | refl =>
          rw [← hCyc0]
          exact List.getElem_mem (by omega)
        | @tail a b _ hab ih =>
          by_cases hEq : b = a
          · subst hEq; exact ih
          · rcases hab with ⟨e, he_B, ha_e, hb_e⟩
            have he_card2 : e.card = 2 :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp he_B).1).2.1
            have hSub_ab : ({a, b} : Finset (Fin N)) ⊆ e :=
              Finset.insert_subset_iff.mpr ⟨ha_e, Finset.singleton_subset_iff.mpr hb_e⟩
            have hab_card2 : ({a, b} : Finset (Fin N)).card = 2 :=
              Finset.card_pair (Ne.symm hEq)
            have hab_eq : ({a, b} : Finset (Fin N)) = e :=
              (Finset.subset_iff_eq_of_card_le (by omega)).mp hSub_ab
            obtain ⟨k, hk, hak⟩ := List.mem_iff_getElem.mp ih
            refine hNbrInCyc ⟨k, hk⟩ b ?_
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rwa [hak, hab_eq]
      exact hLift hWalk

  
  have hPillar3 : ∀ (M : ℕ), 6 ≤ M → FC1bwStarAndPseudoSpec M →
      fc1bwEuler M ∅ = 0 ∧
      (∀ (S₁ S₂ : Finset (Fin M × Fin M)),
        S₁ ⊆ fc1bwIntCells M →
        S₂ ⊆ fc1bwIntCells M →
        Disjoint S₁ S₂ →
        (∀ c₁ ∈ S₁, ∀ c₂ ∈ S₂, ¬ fc1bwAdj M c₁ c₂) →
        fc1bwEuler M (S₁ ∪ S₂) = fc1bwEuler M S₁ + fc1bwEuler M S₂) ∧
      (∀ (A : Finset (Fin M × Fin M)) (u : Fin M × Fin M),
        A ⊆ fc1bwIntCells M →
        u ∈ A →
        ((∀ r : Fin 6, fc1bwIntNbr M u r ∉ A) →
          fc1bwEuler M (A.erase u) = fc1bwEuler M A - 1) ∧
        ((∃ r : Fin 6, fc1bwIntNbr M u r ∈ A) →
         (∃ r : Fin 6, fc1bwIntNbr M u r ∉ A) →
          let exits := (Finset.univ : Finset (Fin 6)).filter
            (fun r => fc1bwIntNbr M u r ∈ A ∧ fc1bwIntNbr M u (fc1bwNext6 r) ∉ A)
          fc1bwEuler M (A.erase u) = fc1bwEuler M A + (exits.card : ℤ) - 1 ∧
          ∀ r : Fin 6, fc1bwIntNbr M u r ∈ A →
            ∃ r_ex ∈ exits,
              Relation.ReflTransGen
                (fun a b => a ∈ A.erase u ∧ b ∈ A.erase u ∧ fc1bwAdj M a b)
                (fc1bwIntNbr M u r) (fc1bwIntNbr M u r_ex))) := by
    intro M hM6 hStar
    let Nv := fc1bwNumVerts M
    have hMkVertCoords : ∀ (hx hy : ℕ), hx < 2 * M + 2 → hy < 2 * M + 1 →
        (fc1bwMkVert M hx hy).val % (2 * M + 2) = hx ∧
        (fc1bwMkVert M hx hy).val / (2 * M + 2) = hy := by
      intro hx hy hhx hhy
      have hVal : (fc1bwMkVert M hx hy).val = hx + (2 * M + 2) * hy := by
        unfold fc1bwMkVert
        rw [dif_pos ⟨hhx, hhy⟩]
      rw [hVal]
      refine ⟨?_, ?_⟩
      · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hhx]
      · rw [Nat.add_mul_div_left hx hy (by omega : 0 < 2 * M + 2), Nat.div_eq_of_lt hhx, zero_add]
    have hCenCoords : ∀ c : Fin M × Fin M,
        (fc1bwCenVert M c).val % (2 * M + 2) = 2 * c.1.val + c.2.val % 2 + 1 ∧
        (fc1bwCenVert M c).val / (2 * M + 2) = 2 * c.2.val + 1 := by
      intro c
      have hc1 := c.1.isLt
      have hc2 := c.2.isLt
      exact hMkVertCoords (2 * c.1.val + c.2.val % 2 + 1) (2 * c.2.val + 1) (by omega) (by omega)
    have hCenInj : Function.Injective (fc1bwCenVert M) := by
      intro c₁ c₂ hEq
      have h1 := hCenCoords c₁
      have h2 := hCenCoords c₂
      have hMod : (fc1bwCenVert M c₁).val % (2 * M + 2) = (fc1bwCenVert M c₂).val % (2 * M + 2) := by
        rw [hEq]
      have hDiv : (fc1bwCenVert M c₁).val / (2 * M + 2) = (fc1bwCenVert M c₂).val / (2 * M + 2) := by
        rw [hEq]
      rw [h1.1, h2.1] at hMod
      rw [h1.2, h2.2] at hDiv
      have hj : c₁.2.val = c₂.2.val := by omega
      have hi : c₁.1.val = c₂.1.val := by omega
      exact Prod.ext (Fin.ext hi) (Fin.ext hj)
    have hPerimEven : ∀ (c : Fin M × Fin M) (r : Fin 6),
        ((fc1bwPerimVert M c r).val / (2 * M + 2)) % 2 = 0 := by
      intro c r
      have hc1 := c.1.isLt
      have hc2 := c.2.isLt
      let hx0 := 2 * c.1.val + c.2.val % 2
      let hy0 := 2 * c.2.val
      fin_cases r
      · change ((fc1bwMkVert M hx0 hy0).val / (2 * M + 2)) % 2 = 0
        rw [(hMkVertCoords hx0 hy0 (by omega) (by omega)).2]; omega
      · change ((fc1bwMkVert M (hx0 + 1) hy0).val / (2 * M + 2)) % 2 = 0
        rw [(hMkVertCoords (hx0 + 1) hy0 (by omega) (by omega)).2]; omega
      · change ((fc1bwMkVert M (hx0 + 2) hy0).val / (2 * M + 2)) % 2 = 0
        rw [(hMkVertCoords (hx0 + 2) hy0 (by omega) (by omega)).2]; omega
      · change ((fc1bwMkVert M (hx0 + 2) (hy0 + 2)).val / (2 * M + 2)) % 2 = 0
        rw [(hMkVertCoords (hx0 + 2) (hy0 + 2) (by omega) (by omega)).2]; omega
      · change ((fc1bwMkVert M (hx0 + 1) (hy0 + 2)).val / (2 * M + 2)) % 2 = 0
        rw [(hMkVertCoords (hx0 + 1) (hy0 + 2) (by omega) (by omega)).2]; omega
      · change ((fc1bwMkVert M hx0 (hy0 + 2)).val / (2 * M + 2)) % 2 = 0
        rw [(hMkVertCoords hx0 (hy0 + 2) (by omega) (by omega)).2]; omega
    have hCenNePerim : ∀ (c₁ c₂ : Fin M × Fin M) (r : Fin 6),
        fc1bwCenVert M c₁ ≠ fc1bwPerimVert M c₂ r := by
      intro c₁ c₂ r hEq
      have hOdd : ((fc1bwCenVert M c₁).val / (2 * M + 2)) % 2 = 1 := by
        rw [(hCenCoords c₁).2]; omega
      have hEv := hPerimEven c₂ r
      rw [← hEq] at hEv
      omega
    have hPerimInj : ∀ c : Fin M × Fin M, Function.Injective (fc1bwPerimVert M c) := by
      intro c r₁ r₂ hEq
      have hc1 := c.1.isLt
      have hc2 := c.2.isLt
      let hx0 := 2 * c.1.val + c.2.val % 2
      let hy0 := 2 * c.2.val
      have hMod : (fc1bwPerimVert M c r₁).val % (2 * M + 2) =
          (fc1bwPerimVert M c r₂).val % (2 * M + 2) := by rw [hEq]
      have hDiv : (fc1bwPerimVert M c r₁).val / (2 * M + 2) =
          (fc1bwPerimVert M c r₂).val / (2 * M + 2) := by rw [hEq]
      have hC0 := hMkVertCoords hx0 hy0 (by omega) (by omega)
      have hC1 := hMkVertCoords (hx0 + 1) hy0 (by omega) (by omega)
      have hC2 := hMkVertCoords (hx0 + 2) hy0 (by omega) (by omega)
      have hC3 := hMkVertCoords (hx0 + 2) (hy0 + 2) (by omega) (by omega)
      have hC4 := hMkVertCoords (hx0 + 1) (hy0 + 2) (by omega) (by omega)
      have hC5 := hMkVertCoords hx0 (hy0 + 2) (by omega) (by omega)
      dsimp only [hx0, hy0] at hC0 hC1 hC2 hC3 hC4 hC5
      fin_cases r₁ <;> fin_cases r₂ <;>
        first | rfl | (
          exfalso
          simp only [fc1bwPerimVert, hC0.1, hC1.1, hC2.1, hC3.1, hC4.1, hC5.1] at hMod
          simp only [fc1bwPerimVert, hC0.2, hC1.2, hC2.2, hC3.2, hC4.2, hC5.2] at hDiv
          omega)
    have hPair6Inj : ∀ r₁ r₂ : Fin 6,
        ({r₁, fc1bwNext6 r₁} : Finset (Fin 6)) = {r₂, fc1bwNext6 r₂} → r₁ = r₂ := by
      decide
    have hPerimEdgeInj : ∀ c : Fin M × Fin M, Function.Injective (fc1bwPerimEdge M c) := by
      intro c r₁ r₂ hEq
      have hImg : ∀ r : Fin 6,
          ({r, fc1bwNext6 r} : Finset (Fin 6)).image (fc1bwPerimVert M c) =
            fc1bwPerimEdge M c r := by
        intro r
        simp [fc1bwPerimEdge]
      rw [← hImg r₁, ← hImg r₂] at hEq
      exact hPair6Inj r₁ r₂ (Finset.image_injective (hPerimInj c) hEq)
    let allCells : List (Fin M × Fin M) :=
      (List.finRange M).flatMap (fun j => (List.finRange M).map (fun i => (i, j)))
    have hAllMem : ∀ c : Fin M × Fin M, c ∈ allCells := by
      intro c
      exact List.mem_flatMap.mpr ⟨c.2, List.mem_finRange c.2,
        List.mem_map.mpr ⟨c.1, List.mem_finRange c.1, rfl⟩⟩
    have hAllNodup : allCells.Nodup := by
      refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
      · intro j _
        exact (List.nodup_finRange M).map (fun i₁ i₂ h => (Prod.mk.inj h).1)
      · refine (List.nodup_finRange M).imp ?_
        intro j₁ j₂ hj
        rw [Function.onFun, List.disjoint_left]
        intro c hc₁ hc₂
        rcases List.mem_map.mp hc₁ with ⟨_, _, rfl⟩
        rcases List.mem_map.mp hc₂ with ⟨_, _, hEq⟩
        exact hj (Prod.mk.inj hEq).2.symm
    have hSortedSpec : ∀ B : Finset (Fin M × Fin M),
        (∀ c, c ∈ fc1bwSortedCells M B ↔ c ∈ B) ∧
        (fc1bwSortedCells M B).length = B.card := by
      intro B
      have hMem : ∀ c, c ∈ fc1bwSortedCells M B ↔ c ∈ B := by
        intro c
        change c ∈ allCells.filter (fun x => decide (x ∈ B)) ↔ c ∈ B
        simp [hAllMem c]
      have hNodupS : (fc1bwSortedCells M B).Nodup := hAllNodup.filter _
      have hToFin : (fc1bwSortedCells M B).toFinset = B := by
        ext c; simp [hMem c]
      refine ⟨hMem, ?_⟩
      rw [← List.toFinset_card_of_nodup hNodupS, hToFin]
    have hTrisSpec : ∀ B : Finset (Fin M × Fin M),
        (∀ f, f ∈ fc1bwTris M B ↔ ∃ b ∈ B, ∃ r : Fin 6, f = fc1bwBrickTri M b r) ∧
        (fc1bwTris M B).length = 6 * B.card := by
      intro B
      refine ⟨?_, ?_⟩
      · intro f
        unfold fc1bwTris
        simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and, (hSortedSpec B).1]
        constructor
        · rintro ⟨b, hb, r, rfl⟩; exact ⟨b, hb, r, rfl⟩
        · rintro ⟨b, hb, r, rfl⟩; exact ⟨b, hb, r, rfl⟩
      · unfold fc1bwTris
        rw [List.length_flatMap]
        have hSum6 : ∀ L : List (Fin M × Fin M),
            (L.map (fun c => ((List.finRange 6).map (fun r => fc1bwBrickTri M c r)).length)).sum =
              6 * L.length := by
          intro L
          induction L with
          | nil => simp
          | cons _ tl ih =>
            rw [List.map_cons, List.sum_cons, List.length_cons, ih]
            simp only [List.length_map, List.length_finRange]
            omega
        rw [hSum6, (hSortedSpec B).2]
    have hVertsChar : ∀ (B : Finset (Fin M × Fin M)) (v : Fin Nv),
        v ∈ surf2Verts Nv (fc1bwTris M B) ↔
          (∃ b ∈ B, v = fc1bwCenVert M b) ∨
          (∃ b ∈ B, ∃ r : Fin 6, v = fc1bwPerimVert M b r) := by
      intro B v
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and, (hTrisSpec B).1]
      constructor
      · rintro ⟨_, ⟨b, hb, r, rfl⟩, hv⟩
        simp only [fc1bwBrickTri, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact Or.inl ⟨b, hb, rfl⟩
        · exact Or.inr ⟨b, hb, r, rfl⟩
        · exact Or.inr ⟨b, hb, fc1bwNext6 r, rfl⟩
      · rintro (⟨b, hb, rfl⟩ | ⟨b, hb, r, rfl⟩)
        · exact ⟨fc1bwBrickTri M b 0, ⟨b, hb, 0, rfl⟩, Finset.mem_insert_self _ _⟩
        · exact ⟨fc1bwBrickTri M b r, ⟨b, hb, r, rfl⟩,
            Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
    have hNext6NeSelf : ∀ r : Fin 6, fc1bwNext6 r ≠ r := by decide
    have hEdgesChar : ∀ (B : Finset (Fin M × Fin M)) (e : Finset (Fin Nv)),
        e ∈ surf2Edges Nv (fc1bwTris M B) ↔
          (∃ b ∈ B, ∃ r : Fin 6, e = {fc1bwCenVert M b, fc1bwPerimVert M b r}) ∨
          (∃ b ∈ B, ∃ r : Fin 6, e = fc1bwPerimEdge M b r) := by
      intro B e
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and, (hTrisSpec B).1]
      constructor
      · rintro ⟨he_card, _, ⟨b, hb, r, rfl⟩, he_sub⟩
        by_cases hcen : fc1bwCenVert M b ∈ e
        · have her1 : (e.erase (fc1bwCenVert M b)).card = 1 := by
            rw [Finset.card_erase_of_mem hcen, he_card]
          obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp her1
          have hx_er : x ∈ e.erase (fc1bwCenVert M b) := by rw [hx_eq]; simp
          rcases Finset.mem_erase.mp hx_er with ⟨hx_ne, hx_e⟩
          have he_ins : e = {fc1bwCenVert M b, x} := by
            rw [← Finset.insert_erase hcen, hx_eq]
          have hx_tri := he_sub hx_e
          simp only [fc1bwBrickTri, Finset.mem_insert, Finset.mem_singleton] at hx_tri
          rcases hx_tri with hEqC | rfl | rfl
          · exact absurd hEqC hx_ne
          · exact Or.inl ⟨b, hb, r, he_ins⟩
          · exact Or.inl ⟨b, hb, fc1bwNext6 r, he_ins⟩
        · have he_sub_perim : e ⊆ fc1bwPerimEdge M b r := by
            intro z hz
            have hz_tri := he_sub hz
            simp only [fc1bwBrickTri, Finset.mem_insert, Finset.mem_singleton] at hz_tri
            rcases hz_tri with rfl | rfl | rfl
            · exact absurd hz hcen
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          have hPerimCard2 : (fc1bwPerimEdge M b r).card = 2 :=
            Finset.card_pair (fun hEq => hNext6NeSelf r ((hPerimInj b hEq).symm))
          have he_eq : e = fc1bwPerimEdge M b r :=
            (Finset.subset_iff_eq_of_card_le (by omega)).mp he_sub_perim
          exact Or.inr ⟨b, hb, r, he_eq⟩
      · rintro (⟨b, hb, r, rfl⟩ | ⟨b, hb, r, rfl⟩)
        · refine ⟨Finset.card_pair (hCenNePerim b b r), fc1bwBrickTri M b r, ⟨b, hb, r, rfl⟩, ?_⟩
          exact Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_self _ _,
            Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩
        · refine ⟨Finset.card_pair (fun hEq => hNext6NeSelf r ((hPerimInj b hEq).symm)),
            fc1bwBrickTri M b r, ⟨b, hb, r, rfl⟩, ?_⟩
          exact Finset.insert_subset_iff.mpr
            ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
             Finset.singleton_subset_iff.mpr
               (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩
    have hEulerEmpty : fc1bwEuler M ∅ = 0 := by
      have hTris0 : fc1bwTris M ∅ = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro f hf
        rcases (hTrisSpec ∅).1 f |>.mp hf with ⟨b, hb, _⟩
        simp at hb
      unfold fc1bwEuler
      dsimp only
      rw [hTris0]
      have hV0 : surf2Verts Nv [] = ∅ := by ext v; simp [surf2Verts]
      have hE0 : surf2Edges Nv [] = ∅ := by ext e; simp [surf2Edges]
      rw [hV0, hE0]
      simp
    have hEulerUnion : ∀ (S₁ S₂ : Finset (Fin M × Fin M)),
        S₁ ⊆ fc1bwIntCells M →
        S₂ ⊆ fc1bwIntCells M →
        Disjoint S₁ S₂ →
        (∀ c₁ ∈ S₁, ∀ c₂ ∈ S₂, ¬ fc1bwAdj M c₁ c₂) →
        fc1bwEuler M (S₁ ∪ S₂) = fc1bwEuler M S₁ + fc1bwEuler M S₂ := by
      intro S₁ S₂ hS₁ hS₂ hDisj hNoAdj
      have hDisjV : Disjoint (surf2Verts Nv (fc1bwTris M S₁)) (surf2Verts Nv (fc1bwTris M S₂)) :=
        hStar.2.2.2 S₁ S₂ hS₁ hS₂ hDisj hNoAdj
      have hTrisMemU : ∀ f, f ∈ fc1bwTris M (S₁ ∪ S₂) ↔
          f ∈ fc1bwTris M S₁ ∨ f ∈ fc1bwTris M S₂ := by
        intro f
        simp only [(hTrisSpec _).1, Finset.mem_union]
        constructor
        · rintro ⟨b, hb₁ | hb₂, r, rfl⟩
          · exact Or.inl ⟨b, hb₁, r, rfl⟩
          · exact Or.inr ⟨b, hb₂, r, rfl⟩
        · rintro (⟨b, hb₁, r, rfl⟩ | ⟨b, hb₂, r, rfl⟩)
          · exact ⟨b, Or.inl hb₁, r, rfl⟩
          · exact ⟨b, Or.inr hb₂, r, rfl⟩
      have hVertsU : surf2Verts Nv (fc1bwTris M (S₁ ∪ S₂)) =
          surf2Verts Nv (fc1bwTris M S₁) ∪ surf2Verts Nv (fc1bwTris M S₂) := by
        ext v
        simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          hTrisMemU]
        constructor
        · rintro ⟨f, hf₁ | hf₂, hvf⟩
          · exact Or.inl ⟨f, hf₁, hvf⟩
          · exact Or.inr ⟨f, hf₂, hvf⟩
        · rintro (⟨f, hf₁, hvf⟩ | ⟨f, hf₂, hvf⟩)
          · exact ⟨f, Or.inl hf₁, hvf⟩
          · exact ⟨f, Or.inr hf₂, hvf⟩
      have hEdgesU : surf2Edges Nv (fc1bwTris M (S₁ ∪ S₂)) =
          surf2Edges Nv (fc1bwTris M S₁) ∪ surf2Edges Nv (fc1bwTris M S₂) := by
        ext e
        simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          hTrisMemU]
        constructor
        · rintro ⟨hc2, f, hf₁ | hf₂, hef⟩
          · exact Or.inl ⟨hc2, f, hf₁, hef⟩
          · exact Or.inr ⟨hc2, f, hf₂, hef⟩
        · rintro (⟨hc2, f, hf₁, hef⟩ | ⟨hc2, f, hf₂, hef⟩)
          · exact ⟨hc2, f, Or.inl hf₁, hef⟩
          · exact ⟨hc2, f, Or.inr hf₂, hef⟩
      have hDisjE : Disjoint (surf2Edges Nv (fc1bwTris M S₁)) (surf2Edges Nv (fc1bwTris M S₂)) := by
        rw [Finset.disjoint_left]
        intro e he₁ he₂
        rcases (Finset.mem_filter.mp he₁).2 with ⟨he_card, f₁, hf₁, hef₁⟩
        rcases (Finset.mem_filter.mp he₂).2 with ⟨_, f₂, hf₂, hef₂⟩
        obtain ⟨v, hv_e⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
        have hv₁ : v ∈ surf2Verts Nv (fc1bwTris M S₁) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₁, hf₁, hef₁ hv_e⟩
        have hv₂ : v ∈ surf2Verts Nv (fc1bwTris M S₂) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₂, hf₂, hef₂ hv_e⟩
        exact Finset.disjoint_left.mp hDisjV hv₁ hv₂
      have hVC := Finset.card_union_of_disjoint hDisjV
      have hEC := Finset.card_union_of_disjoint hDisjE
      have hTC1 := (hTrisSpec (S₁ ∪ S₂)).2
      have hTC2 := (hTrisSpec S₁).2
      have hTC3 := (hTrisSpec S₂).2
      have hSC := Finset.card_union_of_disjoint hDisj
      unfold fc1bwEuler
      dsimp only
      dsimp only [Nv] at hVertsU hEdgesU hVC hEC
      rw [hVertsU, hEdgesU, hVC, hEC, hTC1, hTC2, hTC3, hSC]
      omega
    let vec6 (b₀ b₁ b₂ b₃ b₄ b₅ : Bool) (r : Fin 6) : Bool :=
      match r.val with
      | 0 => b₀
      | 1 => b₁
      | 2 => b₂
      | 3 => b₃
      | 4 => b₄
      | _ => b₅
    have hBoolAllFalse : ∀ b₀ b₁ b₂ b₃ b₄ b₅ : Bool,
        (∀ r : Fin 6, vec6 b₀ b₁ b₂ b₃ b₄ b₅ r = false) →
        ((Finset.univ : Finset (Fin 6)).filter (fun r =>
          vec6 b₀ b₁ b₂ b₃ b₄ b₅ r = false ∧
          vec6 b₀ b₁ b₂ b₃ b₄ b₅ (fc1bwPrev6 r) = false)).card = 6 ∧
        ((Finset.univ : Finset (Fin 6)).filter (fun r =>
          vec6 b₀ b₁ b₂ b₃ b₄ b₅ r = false)).card = 6 := by
      intro b₀ b₁ b₂ b₃ b₄ b₅
      cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> cases b₅ <;> decide
    have hBoolDelta : ∀ b₀ b₁ b₂ b₃ b₄ b₅ : Bool,
        (∃ r : Fin 6, vec6 b₀ b₁ b₂ b₃ b₄ b₅ r = true) →
        (∃ r : Fin 6, vec6 b₀ b₁ b₂ b₃ b₄ b₅ r = false) →
        ((Finset.univ : Finset (Fin 6)).filter (fun r =>
          vec6 b₀ b₁ b₂ b₃ b₄ b₅ r = false ∧
          vec6 b₀ b₁ b₂ b₃ b₄ b₅ (fc1bwPrev6 r) = false)).card +
        ((Finset.univ : Finset (Fin 6)).filter (fun r =>
          vec6 b₀ b₁ b₂ b₃ b₄ b₅ r = true ∧
          vec6 b₀ b₁ b₂ b₃ b₄ b₅ (fc1bwNext6 r) = false)).card =
        ((Finset.univ : Finset (Fin 6)).filter (fun r =>
          vec6 b₀ b₁ b₂ b₃ b₄ b₅ r = false)).card := by
      intro b₀ b₁ b₂ b₃ b₄ b₅
      cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> cases b₅ <;> decide
    have hBoolWalk : ∀ b₀ b₁ b₂ b₃ b₄ b₅ : Bool,
        (∃ r : Fin 6, vec6 b₀ b₁ b₂ b₃ b₄ b₅ r = false) →
        ∀ r : Fin 6, vec6 b₀ b₁ b₂ b₃ b₄ b₅ r = true →
          ∃ k : Fin 6,
            vec6 b₀ b₁ b₂ b₃ b₄ b₅ ((fc1bwNext6^[k.val]) r) = true ∧
            vec6 b₀ b₁ b₂ b₃ b₄ b₅ (fc1bwNext6 ((fc1bwNext6^[k.val]) r)) = false ∧
            ∀ t : Fin 6, t.val ≤ k.val →
              vec6 b₀ b₁ b₂ b₃ b₄ b₅ ((fc1bwNext6^[t.val]) r) = true := by
      intro b₀ b₁ b₂ b₃ b₄ b₅
      cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> cases b₅ <;> decide
    have hNextOppRot4 : ∀ r : Fin 6, fc1bwNext6 (fc1bwOpp6 r) = fc1bwRot4 r := by decide
    have hPrevNext6 : ∀ r : Fin 6, fc1bwPrev6 (fc1bwNext6 r) = r := by decide
    have hPrevNeNext6 : ∀ r : Fin 6, fc1bwPrev6 r ≠ fc1bwNext6 r := by decide
    refine ⟨hEulerEmpty, hEulerUnion, ?_⟩
    intro A u hA_sub hu_A
    have hu_int : u ∈ fc1bwIntCells M := hA_sub hu_A
    have hNbrInj : Function.Injective (fc1bwIntNbr M u) := (hStar.2.1 u hu_int).1
    have hNbrNe : ∀ r : Fin 6, fc1bwIntNbr M u r ≠ u :=
      fun r => ((hStar.2.1 u hu_int).2 r).1
    have hNbrAdjNext : ∀ r : Fin 6,
        fc1bwAdj M (fc1bwIntNbr M u r) (fc1bwIntNbr M u (fc1bwNext6 r)) :=
      fun r => ((hStar.2.1 u hu_int).2 r).2.2.1
    have hNbrRot4 : ∀ r : Fin 6,
        fc1bwPerimVert M (fc1bwIntNbr M u r) (fc1bwRot4 r) = fc1bwPerimVert M u r :=
      fun r => ((hStar.2.1 u hu_int).2 r).2.2.2.1
    have hNbrOpp6 : ∀ r : Fin 6,
        fc1bwPerimVert M (fc1bwIntNbr M u r) (fc1bwOpp6 r) = fc1bwPerimVert M u (fc1bwNext6 r) :=
      fun r => ((hStar.2.1 u hu_int).2 r).2.2.2.2.1
    have hNbrStar : ∀ (r : Fin 6) (b : Fin M × Fin M),
        (∃ s : Fin 6, fc1bwPerimVert M b s = fc1bwPerimVert M u r) ↔
          b = u ∨ b = fc1bwIntNbr M u r ∨ b = fc1bwIntNbr M u (fc1bwPrev6 r) :=
      fun r => ((hStar.2.1 u hu_int).2 r).2.2.2.2.2
    let A' := A.erase u
    let V_A := surf2Verts Nv (fc1bwTris M A)
    let V_A' := surf2Verts Nv (fc1bwTris M A')
    let E_A := surf2Edges Nv (fc1bwTris M A)
    let E_A' := surf2Edges Nv (fc1bwTris M A')
    let in_fn (r : Fin 6) : Bool := decide (fc1bwIntNbr M u r ∈ A)
    have hInVec : in_fn = vec6 (in_fn 0) (in_fn 1) (in_fn 2) (in_fn 3) (in_fn 4) (in_fn 5) := by
      funext r; fin_cases r <;> rfl
    have hNbrInEraseIff : ∀ r : Fin 6, fc1bwIntNbr M u r ∈ A' ↔ fc1bwIntNbr M u r ∈ A := by
      intro r
      simp [A', hNbrNe r]
    have hSubTris : ∀ f ∈ fc1bwTris M A', f ∈ fc1bwTris M A := by
      intro f hf
      rcases (hTrisSpec A').1 f |>.mp hf with ⟨b, hb, r, rfl⟩
      exact (hTrisSpec A).1 _ |>.mpr ⟨b, Finset.mem_of_mem_erase hb, r, rfl⟩
    have hSubV : V_A' ⊆ V_A := by
      intro v hv
      rcases (Finset.mem_filter.mp hv).2 with ⟨f, hf, hvf⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hSubTris f hf, hvf⟩
    have hSubE : E_A' ⊆ E_A := by
      intro e he
      rcases (Finset.mem_filter.mp he).2 with ⟨hc2, f, hf, hef⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2, f, hSubTris f hf, hef⟩
    have hCenNotVA' : fc1bwCenVert M u ∉ V_A' := by
      intro hMem
      rcases (hVertsChar A' _).mp hMem with ⟨b, hb, hEq⟩ | ⟨b, _, r, hEq⟩
      · exact (Finset.mem_erase.mp hb).1 (hCenInj hEq).symm
      · exact hCenNePerim u b r hEq
    have hPerimInVA' : ∀ r : Fin 6,
        fc1bwPerimVert M u r ∈ V_A' ↔
          fc1bwIntNbr M u r ∈ A ∨ fc1bwIntNbr M u (fc1bwPrev6 r) ∈ A := by
      intro r
      rw [hVertsChar A']
      constructor
      · rintro (⟨b, _, hEq⟩ | ⟨b, hb, s, hEq⟩)
        · exact False.elim (hCenNePerim b u r hEq.symm)
        · have hb_star := (hNbrStar r b).mp ⟨s, hEq.symm⟩
          rcases hb_star with rfl | rfl | rfl
          · exact False.elim ((Finset.mem_erase.mp hb).1 rfl)
          · exact Or.inl (Finset.mem_of_mem_erase hb)
          · exact Or.inr (Finset.mem_of_mem_erase hb)
      · rintro (hIn1 | hIn2)
        · have hb' : fc1bwIntNbr M u r ∈ A' := (hNbrInEraseIff r).mpr hIn1
          obtain ⟨s, hs⟩ := (hNbrStar r (fc1bwIntNbr M u r)).mpr (Or.inr (Or.inl rfl))
          exact Or.inr ⟨fc1bwIntNbr M u r, hb', s, hs.symm⟩
        · have hb' : fc1bwIntNbr M u (fc1bwPrev6 r) ∈ A' :=
            (hNbrInEraseIff (fc1bwPrev6 r)).mpr hIn2
          obtain ⟨s, hs⟩ :=
            (hNbrStar r (fc1bwIntNbr M u (fc1bwPrev6 r))).mpr (Or.inr (Or.inr rfl))
          exact Or.inr ⟨fc1bwIntNbr M u (fc1bwPrev6 r), hb', s, hs.symm⟩
    have hVDiffEq : V_A \ V_A' =
        insert (fc1bwCenVert M u)
          (((Finset.univ : Finset (Fin 6)).filter
            (fun r => in_fn r = false ∧ in_fn (fc1bwPrev6 r) = false)).image
            (fc1bwPerimVert M u)) := by
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hvA, hvNotA'⟩
        rcases (hVertsChar A v).mp hvA with ⟨b, hb, rfl⟩ | ⟨b, hb, r, rfl⟩
        · by_cases hbu : b = u
          · subst hbu; exact Or.inl rfl
          · exfalso
            exact hvNotA' ((hVertsChar A' _).mpr (Or.inl ⟨b, Finset.mem_erase.mpr ⟨hbu, hb⟩, rfl⟩))
        · by_cases hbu : b = u
          · subst hbu
            right
            refine ⟨r, ?_, rfl⟩
            rw [hPerimInVA' r, not_or] at hvNotA'
            exact ⟨decide_eq_false hvNotA'.1, decide_eq_false hvNotA'.2⟩
          · exfalso
            exact hvNotA' ((hVertsChar A' _).mpr (Or.inr ⟨b, Finset.mem_erase.mpr ⟨hbu, hb⟩, r, rfl⟩))
      · rintro (rfl | ⟨r, ⟨hf1, hf2⟩, rfl⟩)
        · exact ⟨(hVertsChar A _).mpr (Or.inl ⟨u, hu_A, rfl⟩), hCenNotVA'⟩
        · refine ⟨(hVertsChar A _).mpr (Or.inr ⟨u, hu_A, r, rfl⟩), ?_⟩
          rw [hPerimInVA' r, not_or]
          exact ⟨of_decide_eq_false hf1, of_decide_eq_false hf2⟩
    have hCenNotImg : fc1bwCenVert M u ∉
        (((Finset.univ : Finset (Fin 6)).filter
          (fun r => in_fn r = false ∧ in_fn (fc1bwPrev6 r) = false)).image
          (fc1bwPerimVert M u)) := by
      simp only [Finset.mem_image]
      rintro ⟨r, _, hEq⟩
      exact hCenNePerim u u r hEq.symm
    have hVDiffCard : (V_A \ V_A').card =
        1 + ((Finset.univ : Finset (Fin 6)).filter
          (fun r => in_fn r = false ∧ in_fn (fc1bwPrev6 r) = false)).card := by
      rw [hVDiffEq, Finset.card_insert_of_notMem hCenNotImg,
        Finset.card_image_of_injective _ (hPerimInj u)]
      omega
    let e_rad (r : Fin 6) : Finset (Fin Nv) := {fc1bwCenVert M u, fc1bwPerimVert M u r}
    have hRadInj : Function.Injective e_rad := by
      intro r₁ r₂ hEq
      have hMem : fc1bwPerimVert M u r₁ ∈ ({fc1bwCenVert M u, fc1bwPerimVert M u r₂} : Finset (Fin Nv)) := by
        change fc1bwPerimVert M u r₁ ∈ e_rad r₂
        rw [← hEq]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rcases Finset.mem_insert.mp hMem with hC | hP
      · exact False.elim (hCenNePerim u u r₁ hC.symm)
      · exact hPerimInj u (Finset.mem_singleton.mp hP)
    have hRadNotEA' : ∀ r : Fin 6, e_rad r ∉ E_A' := by
      intro r hMem
      rcases (Finset.mem_filter.mp hMem).2 with ⟨_, f, hf, hef⟩
      exact hCenNotVA' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf,
        hef (Finset.mem_insert_self _ _)⟩)
    have hPerimEdgeInEA' : ∀ r : Fin 6,
        fc1bwPerimEdge M u r ∈ E_A' ↔ fc1bwIntNbr M u r ∈ A := by
      intro r
      rw [hEdgesChar A']
      constructor
      · rintro (⟨b, _, s, hEq⟩ | ⟨b, hb, s, hEq⟩)
        · exfalso
          have hCenIn : fc1bwCenVert M b ∈ fc1bwPerimEdge M u r := by
            rw [hEq]; exact Finset.mem_insert_self _ _
          rcases Finset.mem_insert.mp hCenIn with h1 | h2
          · exact hCenNePerim b u r h1
          · exact hCenNePerim b u (fc1bwNext6 r) (Finset.mem_singleton.mp h2)
        · have hb_ne_u : b ≠ u := (Finset.mem_erase.mp hb).1
          have hp₁_in : fc1bwPerimVert M u r ∈ fc1bwPerimEdge M b s := by
            rw [← hEq]; exact Finset.mem_insert_self _ _
          have hp₂_in : fc1bwPerimVert M u (fc1bwNext6 r) ∈ fc1bwPerimEdge M b s := by
            rw [← hEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          have hex₁ : ∃ s₁ : Fin 6, fc1bwPerimVert M b s₁ = fc1bwPerimVert M u r := by
            rcases Finset.mem_insert.mp hp₁_in with hA | hB
            · exact ⟨s, hA.symm⟩
            · exact ⟨fc1bwNext6 s, (Finset.mem_singleton.mp hB).symm⟩
          have hex₂ : ∃ s₂ : Fin 6, fc1bwPerimVert M b s₂ = fc1bwPerimVert M u (fc1bwNext6 r) := by
            rcases Finset.mem_insert.mp hp₂_in with hA | hB
            · exact ⟨s, hA.symm⟩
            · exact ⟨fc1bwNext6 s, (Finset.mem_singleton.mp hB).symm⟩
          have hb₁ := (hNbrStar r b).mp hex₁
          have hb₂ := (hNbrStar (fc1bwNext6 r) b).mp hex₂
          rw [hPrevNext6 r] at hb₂
          have hb_eq : b = fc1bwIntNbr M u r := by
            rcases hb₁ with rfl | rfl | rfl
            · exact False.elim (hb_ne_u rfl)
            · rfl
            · rcases hb₂ with hEqU | hEqNext | hEqR
              · exact False.elim (hb_ne_u hEqU)
              · exact False.elim (hPrevNeNext6 r (hNbrInj hEqNext))
              · exact hEqR
          rw [← hb_eq]
          exact Finset.mem_of_mem_erase hb
      · intro hIn
        right
        refine ⟨fc1bwIntNbr M u r, (hNbrInEraseIff r).mpr hIn, fc1bwOpp6 r, ?_⟩
        unfold fc1bwPerimEdge
        rw [hNextOppRot4 r, hNbrOpp6 r, hNbrRot4 r, Finset.pair_comm]
    have hEDiffEq : E_A \ E_A' =
        (Finset.univ : Finset (Fin 6)).image e_rad ∪
        (((Finset.univ : Finset (Fin 6)).filter (fun r => in_fn r = false)).image
          (fc1bwPerimEdge M u)) := by
      ext e
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨heA, heNotA'⟩
        rcases (hEdgesChar A e).mp heA with ⟨b, hb, r, rfl⟩ | ⟨b, hb, r, rfl⟩
        · by_cases hbu : b = u
          · subst hbu; exact Or.inl ⟨r, rfl⟩
          · exfalso
            exact heNotA' ((hEdgesChar A' _).mpr
              (Or.inl ⟨b, Finset.mem_erase.mpr ⟨hbu, hb⟩, r, rfl⟩))
        · by_cases hbu : b = u
          · subst hbu
            right
            refine ⟨r, ?_, rfl⟩
            rw [hPerimEdgeInEA' r] at heNotA'
            exact decide_eq_false heNotA'
          · exfalso
            exact heNotA' ((hEdgesChar A' _).mpr
              (Or.inr ⟨b, Finset.mem_erase.mpr ⟨hbu, hb⟩, r, rfl⟩))
      · rintro (⟨r, rfl⟩ | ⟨r, hrf, rfl⟩)
        · exact ⟨(hEdgesChar A _).mpr (Or.inl ⟨u, hu_A, r, rfl⟩), hRadNotEA' r⟩
        · refine ⟨(hEdgesChar A _).mpr (Or.inr ⟨u, hu_A, r, rfl⟩), ?_⟩
          rw [hPerimEdgeInEA' r]
          exact of_decide_eq_false hrf
    have hDisjRadPerim : Disjoint
        ((Finset.univ : Finset (Fin 6)).image e_rad)
        (((Finset.univ : Finset (Fin 6)).filter (fun r => in_fn r = false)).image
          (fc1bwPerimEdge M u)) := by
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      rcases Finset.mem_image.mp he₁ with ⟨r₁, _, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨r₂, _, hEq⟩
      have hCenIn : fc1bwCenVert M u ∈ fc1bwPerimEdge M u r₂ := by
        rw [hEq]; exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hCenIn with h1 | h2
      · exact hCenNePerim u u r₂ h1
      · exact hCenNePerim u u (fc1bwNext6 r₂) (Finset.mem_singleton.mp h2)
    have hEDiffCard : (E_A \ E_A').card =
        6 + ((Finset.univ : Finset (Fin 6)).filter (fun r => in_fn r = false)).card := by
      rw [hEDiffEq, Finset.card_union_of_disjoint hDisjRadPerim,
        Finset.card_image_of_injective _ hRadInj,
        Finset.card_image_of_injective _ (hPerimEdgeInj u)]
      simp
    have hVSum := Finset.card_sdiff_add_card_eq_card hSubV
    have hESum := Finset.card_sdiff_add_card_eq_card hSubE
    have hCardA' : A'.card + 1 = A.card := Finset.card_erase_add_one hu_A
    have hTrisA := (hTrisSpec A).2
    have hTrisA' := (hTrisSpec A').2
    refine ⟨?_, ?_⟩
    · intro hAllOut
      have hAllFalse : ∀ r : Fin 6,
          vec6 (in_fn 0) (in_fn 1) (in_fn 2) (in_fn 3) (in_fn 4) (in_fn 5) r = false := by
        intro r
        rw [← hInVec]
        exact decide_eq_false (hAllOut r)
      obtain ⟨hRem6, hKout6⟩ := hBoolAllFalse _ _ _ _ _ _ hAllFalse
      rw [← hInVec] at hRem6 hKout6
      rw [hRem6] at hVDiffCard
      rw [hKout6] at hEDiffCard
      unfold fc1bwEuler
      dsimp only
      change (V_A'.card : ℤ) - (E_A'.card : ℤ) + ((fc1bwTris M A').length : ℤ) =
        ((V_A.card : ℤ) - (E_A.card : ℤ) + ((fc1bwTris M A).length : ℤ)) - 1
      omega
    · rintro ⟨r_in, hr_in⟩ ⟨r_out, hr_out⟩
      let exits := (Finset.univ : Finset (Fin 6)).filter
        (fun r => fc1bwIntNbr M u r ∈ A ∧ fc1bwIntNbr M u (fc1bwNext6 r) ∉ A)
      have hExTrue : ∃ r : Fin 6,
          vec6 (in_fn 0) (in_fn 1) (in_fn 2) (in_fn 3) (in_fn 4) (in_fn 5) r = true := by
        refine ⟨r_in, ?_⟩
        rw [← hInVec]
        exact decide_eq_true hr_in
      have hExFalse : ∃ r : Fin 6,
          vec6 (in_fn 0) (in_fn 1) (in_fn 2) (in_fn 3) (in_fn 4) (in_fn 5) r = false := by
        refine ⟨r_out, ?_⟩
        rw [← hInVec]
        exact decide_eq_false hr_out
      have hDelta := hBoolDelta _ _ _ _ _ _ hExTrue hExFalse
      rw [← hInVec] at hDelta
      have hExitsEq : exits = (Finset.univ : Finset (Fin 6)).filter
          (fun r => in_fn r = true ∧ in_fn (fc1bwNext6 r) = false) := by
        ext r
        simp [exits, in_fn]
      rw [← hExitsEq] at hDelta
      refine ⟨?_, ?_⟩
      · unfold fc1bwEuler
        dsimp only
        change (V_A'.card : ℤ) - (E_A'.card : ℤ) + ((fc1bwTris M A').length : ℤ) =
          ((V_A.card : ℤ) - (E_A.card : ℤ) + ((fc1bwTris M A).length : ℤ)) + (exits.card : ℤ) - 1
        omega
      · intro r hrA
        have hrTrue : vec6 (in_fn 0) (in_fn 1) (in_fn 2) (in_fn 3) (in_fn 4) (in_fn 5) r = true := by
          rw [← hInVec]; exact decide_eq_true hrA
        obtain ⟨k, hk_true, hk_next_false, hk_all⟩ :=
          hBoolWalk _ _ _ _ _ _ hExFalse r hrTrue
        rw [← hInVec] at hk_true hk_next_false
        let r_ex : Fin 6 := (fc1bwNext6^[k.val]) r
        have hr_ex_mem : r_ex ∈ exits := by
          rw [hExitsEq]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_true, hk_next_false⟩
        refine ⟨r_ex, hr_ex_mem, ?_⟩
        have hStepWalk : ∀ m : ℕ, m ≤ k.val →
            Relation.ReflTransGen
              (fun a b => a ∈ A' ∧ b ∈ A' ∧ fc1bwAdj M a b)
              (fc1bwIntNbr M u r) (fc1bwIntNbr M u ((fc1bwNext6^[m]) r)) := by
          intro m
          induction m with
          | zero =>
            intro _
            exact Relation.ReflTransGen.refl
          | succ m ih =>
            intro hm1
            have hm_le : m ≤ k.val := Nat.le_of_succ_le hm1
            have hm_lt6 : m < 6 := Nat.lt_of_le_of_lt hm_le k.isLt
            have hm1_lt6 : m + 1 < 6 := Nat.lt_of_le_of_lt hm1 k.isLt
            let s : Fin 6 := (fc1bwNext6^[m]) r
            have hs_true : in_fn s = true := by
              have h := hk_all ⟨m, hm_lt6⟩ hm_le
              rwa [← hInVec] at h
            have hs1_true : in_fn (fc1bwNext6 s) = true := by
              have h := hk_all ⟨m + 1, hm1_lt6⟩ hm1
              rw [← hInVec] at h
              rwa [Function.iterate_succ_apply' fc1bwNext6 m r] at h
            have hs_A' : fc1bwIntNbr M u s ∈ A' :=
              (hNbrInEraseIff s).mpr (of_decide_eq_true hs_true)
            have hs1_A' : fc1bwIntNbr M u (fc1bwNext6 s) ∈ A' :=
              (hNbrInEraseIff (fc1bwNext6 s)).mpr (of_decide_eq_true hs1_true)
            rw [Function.iterate_succ_apply' fc1bwNext6 m r]
            exact Relation.ReflTransGen.tail (ih hm_le) ⟨hs_A', hs1_A', hNbrAdjNext s⟩
        exact hStepWalk k.val le_rfl

  
  have hPillar4 : ∀ (M : ℕ), 6 ≤ M → FC1bwStarAndPseudoSpec M →
      fc1bwIsConn M (fc1bwIntCells M) ∧ fc1bwEuler M (fc1bwIntCells M) = 1 := by
    intro M hM6 hStar
    have hAdj_symm : ∀ {c₁ c₂ : Fin M × Fin M}, fc1bwAdj M c₁ c₂ → fc1bwAdj M c₂ c₁ := by
      rintro c₁ c₂ ⟨r, hr⟩
      exact ⟨fc1bwOpp6 r, (hStar.1 c₁ c₂ r).mp hr⟩
    let adjInt (a b : Fin M × Fin M) : Prop :=
      a ∈ fc1bwIntCells M ∧ b ∈ fc1bwIntCells M ∧ fc1bwAdj M a b
    have hRTG_int_symm : ∀ {a b : Fin M × Fin M},
        Relation.ReflTransGen adjInt a b → Relation.ReflTransGen adjInt b a := by
      intro a b hRel
      induction hRel with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hxy ih =>
        exact Relation.ReflTransGen.head ⟨hxy.2.1, hxy.1, hAdj_symm hxy.2.2⟩ ih
    let mkInt (x y : ℕ) (hx : 1 ≤ x ∧ x + 1 < M) (hy : 1 ≤ y ∧ y + 1 < M) : Fin M × Fin M :=
      (⟨x, by omega⟩, ⟨y, by omega⟩)
    have hMkIntMem : ∀ (x y : ℕ) (hx : 1 ≤ x ∧ x + 1 < M) (hy : 1 ≤ y ∧ y + 1 < M),
        mkInt x y hx hy ∈ fc1bwIntCells M := by
      intro x y hx hy
      simp [fc1bwIntCells, mkInt, hx.1, hx.2, hy.1, hy.2]
    have hHorizWalk : ∀ (d y : ℕ) (hdy : 1 + d + 1 < M) (hy : 1 ≤ y ∧ y + 1 < M),
        Relation.ReflTransGen adjInt
          (mkInt (1 + d) y ⟨by omega, hdy⟩ hy)
          (mkInt 1 y ⟨by omega, by omega⟩ hy) := by
      intro d
      induction d with
      | zero =>
        intro y _ _
        exact Relation.ReflTransGen.refl
      | succ d ih =>
        intro y hdy hy
        have hStep : adjInt
            (mkInt (1 + (d + 1)) y ⟨by omega, hdy⟩ hy)
            (mkInt (1 + d) y ⟨by omega, by omega⟩ hy) := by
          refine ⟨hMkIntMem _ _ ⟨by omega, hdy⟩ hy, hMkIntMem _ _ ⟨by omega, by omega⟩ hy, 5, ?_⟩
          have hd5 : fc1bwStep (y % 2 == 1) 5 = (-1, 0) := rfl
          unfold fc1bwAdjAt
          dsimp [mkInt]
          rw [hd5]
          dsimp only
          omega
        exact Relation.ReflTransGen.head hStep (ih y (by omega) hy)
    have hVertWalk : ∀ (d : ℕ) (hd : 1 + d + 1 < M),
        Relation.ReflTransGen adjInt
          (mkInt 1 (1 + d) ⟨by omega, by omega⟩ ⟨by omega, hd⟩)
          (mkInt 1 1 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩) := by
      intro d
      induction d with
      | zero =>
        intro _
        exact Relation.ReflTransGen.refl
      | succ d ih =>
        intro hd
        let y1 := 1 + (d + 1)
        have hStep : adjInt
            (mkInt 1 y1 ⟨by omega, by omega⟩ ⟨by omega, hd⟩)
            (mkInt 1 (1 + d) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩) := by
          refine ⟨hMkIntMem 1 y1 ⟨by omega, by omega⟩ ⟨by omega, hd⟩,
            hMkIntMem 1 (1 + d) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩,
            if y1 % 2 = 1 then 0 else 1, ?_⟩
          by_cases hpar : y1 % 2 = 1
          · simp only [hpar, ↓reduceIte]
            unfold fc1bwAdjAt fc1bwStep
            dsimp [mkInt]
            simp only [hpar, beq_self_eq_true, ↓reduceIte]
            omega
          · have hpar0 : (y1 % 2 == 1) = false := beq_false_of_ne hpar
            simp only [hpar, ↓reduceIte]
            unfold fc1bwAdjAt fc1bwStep
            dsimp [mkInt]
            rw [hpar0]
            simp only [Bool.false_eq_true, ↓reduceIte]
            omega
        exact Relation.ReflTransGen.head hStep (ih (by omega))
    let c_base := mkInt 1 1 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    have hToBase : ∀ c ∈ fc1bwIntCells M, Relation.ReflTransGen adjInt c c_base := by
      intro c hc
      rcases (Finset.mem_filter.mp hc).2 with ⟨hc1_lo, hc1_hi, hc2_lo, hc2_hi⟩
      have hc_eq : c = mkInt (1 + (c.1.val - 1)) (1 + (c.2.val - 1))
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ := by
        dsimp [mkInt]
        ext <;> dsimp <;> omega
      rw [hc_eq]
      have h1 := hHorizWalk (c.1.val - 1) (1 + (c.2.val - 1)) (by omega) ⟨by omega, by omega⟩
      have h2 := hVertWalk (c.2.val - 1) (by omega)
      exact Relation.ReflTransGen.trans h1 h2
    have hIntConn : fc1bwIsConn M (fc1bwIntCells M) := by
      refine ⟨⟨c_base, hMkIntMem 1 1 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩⟩, ?_⟩
      intro c₁ hc₁ c₂ hc₂
      exact Relation.ReflTransGen.trans (hToBase c₁ hc₁) (hRTG_int_symm (hToBase c₂ hc₂))
    let W := M - 2
    let K := W * W
    have hW4 : 4 ≤ W := by omega
    have hK16 : 16 ≤ K := by
      have : 4 * 4 ≤ W * W := Nat.mul_le_mul hW4 hW4
      omega
    let rk (c : Fin M × Fin M) : ℕ := (c.2.val - 1) * W + (c.1.val - 1)
    let S_lex (k : ℕ) : Finset (Fin M × Fin M) :=
      (fc1bwIntCells M).filter (fun c => k ≤ rk c)
    have hSlex0 : S_lex 0 = fc1bwIntCells M := by
      ext c; simp [S_lex]
    have hRkLtK : ∀ c ∈ fc1bwIntCells M, rk c < K := by
      intro c hc
      rcases (Finset.mem_filter.mp hc).2 with ⟨hc1_lo, hc1_hi, hc2_lo, hc2_hi⟩
      have hy_le : (c.2.val - 1) * W ≤ (W - 1) * W := Nat.mul_le_mul_right W (by omega)
      have hWsplit : (W - 1) * W + W = K := by
        have hW1 : W - 1 + 1 = W := by omega
        calc (W - 1) * W + W = (W - 1 + 1) * W := by ring
          _ = K := by dsimp only [K]; rw [hW1]
      dsimp only [rk]
      omega
    have hSlexK : S_lex K = ∅ := by
      ext c
      simp only [S_lex, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hc
      have hlt := hRkLtK c hc
      omega
    have hRkInj : ∀ c₁ ∈ fc1bwIntCells M, ∀ c₂ ∈ fc1bwIntCells M, rk c₁ = rk c₂ → c₁ = c₂ := by
      intro c₁ hc₁ c₂ hc₂ hEq
      rcases (Finset.mem_filter.mp hc₁).2 with ⟨h1a, h1b, h1c, h1d⟩
      rcases (Finset.mem_filter.mp hc₂).2 with ⟨h2a, h2b, h2c, h2d⟩
      have hNotLt12 : ¬ (c₁.2.val - 1 < c₂.2.val - 1) := by
        intro hlt
        have hmul : (c₁.2.val - 1 + 1) * W ≤ (c₂.2.val - 1) * W :=
          Nat.mul_le_mul_right W hlt
        rw [Nat.succ_mul] at hmul
        dsimp only [rk] at hEq
        omega
      have hNotLt21 : ¬ (c₂.2.val - 1 < c₁.2.val - 1) := by
        intro hlt
        have hmul : (c₂.2.val - 1 + 1) * W ≤ (c₁.2.val - 1) * W :=
          Nat.mul_le_mul_right W hlt
        rw [Nat.succ_mul] at hmul
        dsimp only [rk] at hEq
        omega
      have hyEq : c₁.2.val - 1 = c₂.2.val - 1 := by omega
      dsimp only [rk] at hEq
      rw [hyEq] at hEq
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    let vec6L (b₂ b₃ b₄ : Bool) (r : Fin 6) : Bool :=
      match r.val with
      | 2 => b₂
      | 3 => b₃
      | 4 => b₄
      | _ => false
    have hBoolLexExits : ∀ b₂ b₃ b₄ : Bool,
        (b₂ = true ∨ b₃ = true ∨ b₄ = true) →
        (b₂ = true ∧ b₄ = true → b₃ = true) →
        ((Finset.univ : Finset (Fin 6)).filter (fun r =>
          vec6L b₂ b₃ b₄ r = true ∧ vec6L b₂ b₃ b₄ (fc1bwNext6 r) = false)).card = 1 := by
      intro b₂ b₃ b₄
      cases b₂ <;> cases b₃ <;> cases b₄ <;> decide
    have hStepBounds : ∀ (b : Bool) (r : Fin 6),
        -1 ≤ (fc1bwStep b r).1 ∧ (fc1bwStep b r).1 ≤ 1 ∧
        -1 ≤ (fc1bwStep b r).2 ∧ (fc1bwStep b r).2 ≤ 1 := by
      intro b r
      cases b <;> fin_cases r <;> simp [fc1bwStep]
    have hIntNbrCoords : ∀ (c : Fin M × Fin M) (r : Fin 6),
        c ∈ fc1bwIntCells M →
        let d := fc1bwStep (c.2.val % 2 == 1) r
        (fc1bwIntNbr M c r).1.val = ((c.1.val : ℤ) + d.1).toNat ∧
        (fc1bwIntNbr M c r).2.val = ((c.2.val : ℤ) + d.2).toNat := by
      intro c r hc
      rcases (Finset.mem_filter.mp hc).2 with ⟨hc1_lo, hc1_hi, hc2_lo, hc2_hi⟩
      have hB := hStepBounds (c.2.val % 2 == 1) r
      let d := fc1bwStep (c.2.val % 2 == 1) r
      have hInGrid : 0 ≤ (c.1.val : ℤ) + d.1 ∧ (c.1.val : ℤ) + d.1 < (M : ℤ) ∧
          0 ≤ (c.2.val : ℤ) + d.2 ∧ (c.2.val : ℤ) + d.2 < (M : ℤ) := by
        dsimp only [d]; omega
      unfold fc1bwIntNbr
      dsimp only
      rw [dif_pos hInGrid]
      exact ⟨rfl, rfl⟩
    obtain ⟨hEulerEmpty, _, hEulerErase⟩ := hPillar3 M hM6 hStar
    have hLexStep : ∀ k : ℕ, k < K →
        ∃ u ∈ S_lex k,
          S_lex k ⊆ fc1bwIntCells M ∧
          (S_lex k).erase u = S_lex (k + 1) ∧
          (k + 1 < K →
            (∃ r : Fin 6, fc1bwIntNbr M u r ∈ S_lex k) ∧
            (∃ r : Fin 6, fc1bwIntNbr M u r ∉ S_lex k) ∧
            ((Finset.univ : Finset (Fin 6)).filter
              (fun r => fc1bwIntNbr M u r ∈ S_lex k ∧
                fc1bwIntNbr M u (fc1bwNext6 r) ∉ S_lex k)).card = 1) ∧
          (k + 1 = K → ∀ r : Fin 6, fc1bwIntNbr M u r ∉ S_lex k) := by
      intro k hkK
      obtain ⟨x_k, hx_def⟩ : ∃ x, k % W = x := ⟨k % W, rfl⟩
      obtain ⟨y_k, hy_def⟩ : ∃ y, k / W = y := ⟨k / W, rfl⟩
      have hxk_lt : x_k < W := hx_def ▸ Nat.mod_lt k (by omega)
      have hDivMod : W * y_k + x_k = k := by
        rw [← hx_def, ← hy_def]
        exact Nat.div_add_mod k W
      clear hx_def hy_def
      have hyk_lt : y_k < W := by
        by_contra hge
        have hmul : W * W ≤ W * y_k := Nat.mul_le_mul_left W (by omega)
        dsimp only [K] at hkK
        omega
      let u_k : Fin M × Fin M := (⟨x_k + 1, by omega⟩, ⟨y_k + 1, by omega⟩)
      have huk_coords : u_k.1.val = x_k + 1 ∧ u_k.2.val = y_k + 1 := ⟨rfl, rfl⟩
      have huk_int : u_k ∈ fc1bwIntCells M := by
        simp only [fc1bwIntCells, Finset.mem_filter, Finset.mem_univ, true_and,
          huk_coords.1, huk_coords.2]
        omega
      have hrk_uk : rk u_k = k := by
        dsimp only [rk]
        rw [huk_coords.1, huk_coords.2]
        have h1 : y_k + 1 - 1 = y_k := by omega
        have h2 : x_k + 1 - 1 = x_k := by omega
        rw [h1, h2, Nat.mul_comm]
        exact hDivMod
      have huk_S : u_k ∈ S_lex k :=
        Finset.mem_filter.mpr ⟨huk_int, by omega⟩
      have hSubInt : S_lex k ⊆ fc1bwIntCells M := Finset.filter_subset _ _
      have hEraseEq : (S_lex k).erase u_k = S_lex (k + 1) := by
        ext c
        simp only [S_lex, Finset.mem_erase, Finset.mem_filter]
        constructor
        · rintro ⟨hne, hc_int, hle⟩
          have hrk_ne : rk c ≠ k := fun hEq => hne (hRkInj c hc_int u_k huk_int (hEq.trans hrk_uk.symm))
          exact ⟨hc_int, by omega⟩
        · rintro ⟨hc_int, hle1⟩
          have hne : c ≠ u_k := fun hEq => by subst hEq; omega
          exact ⟨hne, hc_int, by omega⟩
      have hRowBelowOut : ∀ c : Fin M × Fin M, c.2.val = y_k → c ∉ S_lex k := by
        intro c hcy hcS
        rcases Finset.mem_filter.mp hcS with ⟨hc_int, hle⟩
        rcases (Finset.mem_filter.mp hc_int).2 with ⟨hc1_lo, hc1_hi, hc2_lo, _⟩
        rw [hcy] at hc2_lo
        dsimp only [rk] at hle
        rw [hcy] at hle
        have hmul : (y_k - 1) * W + W = y_k * W := by
          have hy1 : y_k - 1 + 1 = y_k := by omega
          calc (y_k - 1) * W + W = (y_k - 1 + 1) * W := by ring
            _ = y_k * W := by rw [hy1]
        have hyW : y_k * W = W * y_k := Nat.mul_comm _ _
        omega
      have hNbr0Out : fc1bwIntNbr M u_k 0 ∉ S_lex k := by
        refine hRowBelowOut _ ?_
        rw [(hIntNbrCoords u_k 0 huk_int).2]
        have hd2 : (fc1bwStep (u_k.2.val % 2 == 1) 0).2 = -1 := by
          cases (u_k.2.val % 2 == 1) <;> rfl
        rw [hd2, huk_coords.2]
        omega
      have hNbr1Out : fc1bwIntNbr M u_k 1 ∉ S_lex k := by
        refine hRowBelowOut _ ?_
        rw [(hIntNbrCoords u_k 1 huk_int).2]
        have hd2 : (fc1bwStep (u_k.2.val % 2 == 1) 1).2 = -1 := by
          cases (u_k.2.val % 2 == 1) <;> rfl
        rw [hd2, huk_coords.2]
        omega
      have hNbr5Out : fc1bwIntNbr M u_k 5 ∉ S_lex k := by
        intro hcS
        have hC := hIntNbrCoords u_k 5 huk_int
        have hd : fc1bwStep (u_k.2.val % 2 == 1) 5 = (-1, 0) := rfl
        rw [hd, huk_coords.1, huk_coords.2] at hC
        have hx1 : (fc1bwIntNbr M u_k 5).1.val = x_k := by
          have := hC.1; dsimp only at this; omega
        have hy1 : (fc1bwIntNbr M u_k 5).2.val = y_k + 1 := by
          have := hC.2; dsimp only at this; omega
        rcases Finset.mem_filter.mp hcS with ⟨hc_int, hle⟩
        rcases (Finset.mem_filter.mp hc_int).2 with ⟨hc1_lo, _, _, _⟩
        rw [hx1] at hc1_lo
        dsimp only [rk] at hle
        rw [hx1, hy1] at hle
        have hyW : (y_k + 1 - 1) * W = W * y_k := by
          have : y_k + 1 - 1 = y_k := by omega
          rw [this, Nat.mul_comm]
        omega
      have hNbr2Iff : fc1bwIntNbr M u_k 2 ∈ S_lex k ↔ x_k + 1 < W := by
        have hC := hIntNbrCoords u_k 2 huk_int
        have hd : fc1bwStep (u_k.2.val % 2 == 1) 2 = (1, 0) := rfl
        rw [hd, huk_coords.1, huk_coords.2] at hC
        have hx1 : (fc1bwIntNbr M u_k 2).1.val = x_k + 2 := by
          have := hC.1; dsimp only at this; omega
        have hy1 : (fc1bwIntNbr M u_k 2).2.val = y_k + 1 := by
          have := hC.2; dsimp only at this; omega
        simp only [S_lex, fc1bwIntCells, Finset.mem_filter, Finset.mem_univ, true_and, rk, hx1, hy1]
        have hyW : (y_k + 1 - 1) * W = W * y_k := by
          have : y_k + 1 - 1 = y_k := by omega
          rw [this, Nat.mul_comm]
        omega
      have hRowAboveRkGe : ∀ c : Fin M × Fin M, c.2.val = y_k + 2 → k ≤ rk c := by
        intro c hcy
        dsimp only [rk]
        rw [hcy]
        have h1 : (y_k + 2 - 1) * W = W * y_k + W := by
          have : y_k + 2 - 1 = y_k + 1 := by omega
          rw [this]; ring
        omega
      have hNbr3Iff : fc1bwIntNbr M u_k 3 ∈ S_lex k ↔
          y_k + 1 < W ∧ ((y_k + 1) % 2 = 0 ∨ x_k + 1 < W) := by
        have hC := hIntNbrCoords u_k 3 huk_int
        rw [huk_coords.1, huk_coords.2] at hC
        by_cases hpar : (y_k + 1) % 2 = 1
        · have hbeq : ((y_k + 1) % 2 == 1) = true := beq_iff_eq.mpr hpar
          have hd : fc1bwStep true 3 = (1, 1) := rfl
          rw [hbeq, hd] at hC
          have hx1 : (fc1bwIntNbr M u_k 3).1.val = x_k + 2 := by
            have := hC.1; dsimp only at this; omega
          have hy1 : (fc1bwIntNbr M u_k 3).2.val = y_k + 2 := by
            have := hC.2; dsimp only at this; omega
          have hrk_ge := hRowAboveRkGe _ hy1
          simp only [S_lex, fc1bwIntCells, Finset.mem_filter, Finset.mem_univ, true_and,
            hx1, hy1, hrk_ge, and_true]
          omega
        · have hbeq : ((y_k + 1) % 2 == 1) = false := beq_false_of_ne hpar
          have hd : fc1bwStep false 3 = (0, 1) := rfl
          rw [hbeq, hd] at hC
          have hx1 : (fc1bwIntNbr M u_k 3).1.val = x_k + 1 := by
            have := hC.1; dsimp only at this; omega
          have hy1 : (fc1bwIntNbr M u_k 3).2.val = y_k + 2 := by
            have := hC.2; dsimp only at this; omega
          have hrk_ge := hRowAboveRkGe _ hy1
          simp only [S_lex, fc1bwIntCells, Finset.mem_filter, Finset.mem_univ, true_and,
            hx1, hy1, hrk_ge, and_true]
          omega
      have hNbr4Iff : fc1bwIntNbr M u_k 4 ∈ S_lex k ↔
          y_k + 1 < W ∧ ((y_k + 1) % 2 = 1 ∨ 1 ≤ x_k) := by
        have hC := hIntNbrCoords u_k 4 huk_int
        rw [huk_coords.1, huk_coords.2] at hC
        by_cases hpar : (y_k + 1) % 2 = 1
        · have hbeq : ((y_k + 1) % 2 == 1) = true := beq_iff_eq.mpr hpar
          have hd : fc1bwStep true 4 = (0, 1) := rfl
          rw [hbeq, hd] at hC
          have hx1 : (fc1bwIntNbr M u_k 4).1.val = x_k + 1 := by
            have := hC.1; dsimp only at this; omega
          have hy1 : (fc1bwIntNbr M u_k 4).2.val = y_k + 2 := by
            have := hC.2; dsimp only at this; omega
          have hrk_ge := hRowAboveRkGe _ hy1
          simp only [S_lex, fc1bwIntCells, Finset.mem_filter, Finset.mem_univ, true_and,
            hx1, hy1, hrk_ge, and_true]
          omega
        · have hbeq : ((y_k + 1) % 2 == 1) = false := beq_false_of_ne hpar
          have hd : fc1bwStep false 4 = (-1, 1) := rfl
          rw [hbeq, hd] at hC
          have hx1 : (fc1bwIntNbr M u_k 4).1.val = x_k := by
            have := hC.1; dsimp only at this; omega
          have hy1 : (fc1bwIntNbr M u_k 4).2.val = y_k + 2 := by
            have := hC.2; dsimp only at this; omega
          have hrk_ge := hRowAboveRkGe _ hy1
          simp only [S_lex, fc1bwIntCells, Finset.mem_filter, Finset.mem_univ, true_and,
            hx1, hy1, hrk_ge, and_true]
          omega
      refine ⟨u_k, huk_S, hSubInt, hEraseEq, ?_, ?_⟩
      · intro hk1_lt
        have hNotTopCorner : x_k + 1 < W ∨ y_k + 1 < W := by
          by_contra hBoth
          have hx_eq : x_k + 1 = W := by omega
          have hy_eq : y_k + 1 = W := by omega
          have hK_eq : W * y_k + W = K := by
            calc W * y_k + W = W * (y_k + 1) := by ring
              _ = K := by dsimp only [K]; rw [hy_eq]
          omega
        have hHasIn : fc1bwIntNbr M u_k 2 ∈ S_lex k ∨
            fc1bwIntNbr M u_k 3 ∈ S_lex k ∨
            fc1bwIntNbr M u_k 4 ∈ S_lex k := by
          rcases hNotTopCorner with hx_lt | hy_lt
          · exact Or.inl (hNbr2Iff.mpr hx_lt)
          · by_cases hpar : (y_k + 1) % 2 = 1
            · exact Or.inr (Or.inr (hNbr4Iff.mpr ⟨hy_lt, Or.inl hpar⟩))
            · exact Or.inr (Or.inl (hNbr3Iff.mpr ⟨hy_lt, Or.inl (by omega)⟩))
        have hNoSplit : fc1bwIntNbr M u_k 2 ∈ S_lex k →
            fc1bwIntNbr M u_k 4 ∈ S_lex k →
            fc1bwIntNbr M u_k 3 ∈ S_lex k := by
          intro h2 h4
          exact hNbr3Iff.mpr ⟨(hNbr4Iff.mp h4).1, Or.inr (hNbr2Iff.mp h2)⟩
        have hExIn : ∃ r : Fin 6, fc1bwIntNbr M u_k r ∈ S_lex k := by
          rcases hHasIn with h2 | h3 | h4
          · exact ⟨2, h2⟩
          · exact ⟨3, h3⟩
          · exact ⟨4, h4⟩
        let b₂ := decide (fc1bwIntNbr M u_k 2 ∈ S_lex k)
        let b₃ := decide (fc1bwIntNbr M u_k 3 ∈ S_lex k)
        let b₄ := decide (fc1bwIntNbr M u_k 4 ∈ S_lex k)
        have hVecEq : ∀ r : Fin 6,
            decide (fc1bwIntNbr M u_k r ∈ S_lex k) = vec6L b₂ b₃ b₄ r := by
          intro r
          fin_cases r
          · exact decide_eq_false hNbr0Out
          · exact decide_eq_false hNbr1Out
          · rfl
          · rfl
          · rfl
          · exact decide_eq_false hNbr5Out
        have hFiltEq :
            (Finset.univ : Finset (Fin 6)).filter
              (fun r => fc1bwIntNbr M u_k r ∈ S_lex k ∧
                fc1bwIntNbr M u_k (fc1bwNext6 r) ∉ S_lex k) =
            (Finset.univ : Finset (Fin 6)).filter
              (fun r => vec6L b₂ b₃ b₄ r = true ∧ vec6L b₂ b₃ b₄ (fc1bwNext6 r) = false) := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hVecEq,
            decide_eq_true_eq, decide_eq_false_iff_not]
        refine ⟨hExIn, ⟨0, hNbr0Out⟩, ?_⟩
        rw [hFiltEq]
        refine hBoolLexExits b₂ b₃ b₄ ?_ ?_
        · rcases hHasIn with h2 | h3 | h4
          · exact Or.inl (decide_eq_true h2)
          · exact Or.inr (Or.inl (decide_eq_true h3))
          · exact Or.inr (Or.inr (decide_eq_true h4))
        · rintro ⟨hb₂, hb₄⟩
          exact decide_eq_true (hNoSplit (of_decide_eq_true hb₂) (of_decide_eq_true hb₄))
      · intro hk1_eq
        have hy_not_lt : ¬ (y_k + 1 < W) := by
          intro hylt
          have hmul : W * (y_k + 1) ≤ W * (W - 1) := Nat.mul_le_mul_left W (by omega)
          have hWsub : W * (W - 1) + W = K := by
            have hW1 : W - 1 + 1 = W := by omega
            calc W * (W - 1) + W = W * (W - 1 + 1) := by ring
              _ = K := by dsimp only [K]; rw [hW1]
          have hExpand : W * (y_k + 1) = W * y_k + W := by ring
          omega
        have hy_eq : y_k + 1 = W := by omega
        have hx_not_lt : ¬ (x_k + 1 < W) := by
          intro hxlt
          have hK_eq : W * y_k + W = K := by
            calc W * y_k + W = W * (y_k + 1) := by ring
              _ = K := by dsimp only [K]; rw [hy_eq]
          omega
        intro r
        fin_cases r
        · exact hNbr0Out
        · exact hNbr1Out
        · exact fun h => hx_not_lt (hNbr2Iff.mp h)
        · exact fun h => hy_not_lt (hNbr3Iff.mp h).1
        · exact fun h => hy_not_lt (hNbr4Iff.mp h).1
        · exact hNbr5Out
    have hEulerConst : ∀ k : ℕ, k ≤ K - 1 → fc1bwEuler M (S_lex k) = fc1bwEuler M (S_lex 0) := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk_le
        obtain ⟨u, hu, hSub, hErEq, hMid, _⟩ := hLexStep k (by omega)
        obtain ⟨hIn, hOut, hCard1⟩ := hMid (by omega)
        have hDelta := ((hEulerErase (S_lex k) u hSub hu).2 hIn hOut).1
        rw [hErEq, hCard1] at hDelta
        have hPrev := ih (by omega)
        omega
    obtain ⟨u_last, hu_last, hSub_last, hEr_last, _, hAllOut_last⟩ :=
      hLexStep (K - 1) (by omega)
    have hLastStep := (hEulerErase (S_lex (K - 1)) u_last hSub_last hu_last).1
      (hAllOut_last (by omega))
    have hK_idx : K - 1 + 1 = K := by omega
    rw [hEr_last, hK_idx, hSlexK, hEulerEmpty] at hLastStep
    have hEqKm1 := hEulerConst (K - 1) le_rfl
    rw [hSlex0] at hEqKm1
    exact ⟨hIntConn, by omega⟩

  
  intro M hM6 hStar
  obtain ⟨hEulerEmpty, hEulerUnion, hEulerErase⟩ := hPillar3 M hM6 hStar
  obtain ⟨hIntConn, hIntEuler1⟩ := hPillar4 M hM6 hStar
  refine ⟨?_, hIntConn, hIntEuler1, ?_⟩
  · intro S hPseudo
    obtain ⟨hLe1, hCombOf1⟩ := hPillar1 M S hPseudo
    refine ⟨hLe1, fun hEq1 => ?_⟩
    have hComb := hCombOf1 hEq1
    exact ⟨hComb, hPillar2 (fc1bwNumVerts M) (fc1bwTris M S) hComb⟩
  · intro D u hD_sub hD_conn hD_euler1 hu_D hNbrOut C' hC'
    rcases hC' with ⟨b₀, hb₀_er, rfl⟩
    have hAdj_symm : ∀ {c₁ c₂ : Fin M × Fin M}, fc1bwAdj M c₁ c₂ → fc1bwAdj M c₂ c₁ := by
      rintro c₁ c₂ ⟨r, hr⟩
      exact ⟨fc1bwOpp6 r, (hStar.1 c₁ c₂ r).mp hr⟩
    let adjIn (S : Finset (Fin M × Fin M)) (a b : Fin M × Fin M) : Prop :=
      a ∈ S ∧ b ∈ S ∧ fc1bwAdj M a b
    have hCompMem : ∀ (S : Finset (Fin M × Fin M)) (c d : Fin M × Fin M),
        d ∈ fc1bwCompOf M S c ↔ d ∈ S ∧ Relation.ReflTransGen (adjIn S) c d := by
      intro S c d
      unfold fc1bwCompOf
      exact @Finset.mem_filter _ _ (Classical.decPred _) S d
    have hRTG_symm : ∀ (S : Finset (Fin M × Fin M)) {a b : Fin M × Fin M},
        Relation.ReflTransGen (adjIn S) a b → Relation.ReflTransGen (adjIn S) b a := by
      intro S a b hRel
      induction hRel with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hxy ih =>
        exact Relation.ReflTransGen.head ⟨hxy.2.1, hxy.1, hAdj_symm hxy.2.2⟩ ih
    have hCompSub : ∀ (S : Finset (Fin M × Fin M)) (b : Fin M × Fin M),
        fc1bwCompOf M S b ⊆ S := fun S b d hd => ((hCompMem S b d).mp hd).1
    have hCompSelf : ∀ {S : Finset (Fin M × Fin M)} {b : Fin M × Fin M},
        b ∈ S → b ∈ fc1bwCompOf M S b :=
      fun hb => (hCompMem _ _ _).mpr ⟨hb, Relation.ReflTransGen.refl⟩
    have hCompWalkLift : ∀ {S : Finset (Fin M × Fin M)} {b d : Fin M × Fin M},
        Relation.ReflTransGen (adjIn S) b d →
        Relation.ReflTransGen (adjIn (fc1bwCompOf M S b)) b d := by
      intro S b d hRel
      induction hRel with
      | refl => exact Relation.ReflTransGen.refl
      | @tail x y hbx hxy ih =>
        have hxC : x ∈ fc1bwCompOf M S b := (hCompMem S b x).mpr ⟨hxy.1, hbx⟩
        have hyC : y ∈ fc1bwCompOf M S b :=
          (hCompMem S b y).mpr ⟨hxy.2.1, Relation.ReflTransGen.tail hbx hxy⟩
        exact Relation.ReflTransGen.tail ih ⟨hxC, hyC, hxy.2.2⟩
    have hCompConn : ∀ {S : Finset (Fin M × Fin M)} {b : Fin M × Fin M},
        b ∈ S → fc1bwIsConn M (fc1bwCompOf M S b) := by
      intro S b hb
      refine ⟨⟨b, hCompSelf hb⟩, ?_⟩
      intro c₁ hc₁ c₂ hc₂
      have h₁ := hCompWalkLift ((hCompMem S b c₁).mp hc₁).2
      have h₂ := hCompWalkLift ((hCompMem S b c₂).mp hc₂).2
      exact Relation.ReflTransGen.trans (hRTG_symm (fc1bwCompOf M S b) h₁) h₂
    have hCompEqOfMem : ∀ {S : Finset (Fin M × Fin M)} {b₁ b₂ : Fin M × Fin M},
        b₂ ∈ fc1bwCompOf M S b₁ → fc1bwCompOf M S b₁ = fc1bwCompOf M S b₂ := by
      intro S b₁ b₂ hb₂
      have h12 := ((hCompMem S b₁ b₂).mp hb₂).2
      have h21 := hRTG_symm S h12
      ext d
      rw [hCompMem, hCompMem]
      exact ⟨fun ⟨hd, h1d⟩ => ⟨hd, Relation.ReflTransGen.trans h21 h1d⟩,
             fun ⟨hd, h2d⟩ => ⟨hd, Relation.ReflTransGen.trans h12 h2d⟩⟩
    have hCompDisjNoAdj : ∀ {S : Finset (Fin M × Fin M)} {C₁ C₂ : Finset (Fin M × Fin M)},
        C₁ ∈ S.image (fc1bwCompOf M S) →
        C₂ ∈ S.image (fc1bwCompOf M S) →
        C₁ ≠ C₂ →
        Disjoint C₁ C₂ ∧ ∀ x₁ ∈ C₁, ∀ x₂ ∈ C₂, ¬ fc1bwAdj M x₁ x₂ := by
      intro S C₁ C₂ hC₁ hC₂ hNe
      rcases Finset.mem_image.mp hC₁ with ⟨b₁, hb₁, rfl⟩
      rcases Finset.mem_image.mp hC₂ with ⟨b₂, hb₂, rfl⟩
      refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
      · intro x hx₁ hx₂
        apply hNe
        rw [hCompEqOfMem hx₁, hCompEqOfMem hx₂]
      · intro x₁ hx₁ x₂ hx₂ hAdj
        apply hNe
        have hx₁' := (hCompMem S b₁ x₁).mp hx₁
        have hx₂' := (hCompMem S b₂ x₂).mp hx₂
        have hb₁_b₂ : b₂ ∈ fc1bwCompOf M S b₁ :=
          (hCompMem S b₁ b₂).mpr ⟨hb₂,
            Relation.ReflTransGen.trans
              (Relation.ReflTransGen.tail hx₁'.2 ⟨hx₁'.1, hx₂'.1, hAdj⟩)
              (hRTG_symm S hx₂'.2)⟩
        exact hCompEqOfMem hb₁_b₂
    have hu_int : u ∈ fc1bwIntCells M := hD_sub hu_D
    have hHitAux : ∀ {x z : Fin M × Fin M},
        x ∈ D.erase u →
        Relation.ReflTransGen (adjIn D) x z →
        (z ∈ D.erase u ∧ Relation.ReflTransGen (adjIn (D.erase u)) x z) ∨
        (∃ w ∈ D.erase u, Relation.ReflTransGen (adjIn (D.erase u)) x w ∧ fc1bwAdj M u w) := by
      intro x z hx_er hRel
      induction hRel with
      | refl => exact Or.inl ⟨hx_er, Relation.ReflTransGen.refl⟩
      | @tail p q _ hpq ih =>
        rcases ih with ⟨hp_er, hxp⟩ | hHit
        · by_cases hqu : q = u
          · subst hqu
            exact Or.inr ⟨p, hp_er, hxp, hAdj_symm hpq.2.2⟩
          · have hq_er : q ∈ D.erase u := Finset.mem_erase.mpr ⟨hqu, hpq.2.1⟩
            exact Or.inl ⟨hq_er, Relation.ReflTransGen.tail hxp ⟨hp_er, hq_er, hpq.2.2⟩⟩
        · exact Or.inr hHit
    have hHitNbr : ∀ x ∈ D.erase u,
        ∃ r_in : Fin 6, fc1bwIntNbr M u r_in ∈ fc1bwCompOf M (D.erase u) x := by
      intro x hx_er
      have hWalkU := hD_conn.2 x (Finset.mem_of_mem_erase hx_er) u hu_D
      rcases hHitAux hx_er hWalkU with ⟨hu_er, _⟩ | ⟨w, hw_er, hxw, r_in, hAdjAt⟩
      · exact False.elim ((Finset.mem_erase.mp hu_er).1 rfl)
      · have hw_eq : w = fc1bwIntNbr M u r_in :=
          ((hStar.2.1 u hu_int).2 r_in).2.1 w |>.mp hAdjAt
        subst hw_eq
        exact ⟨r_in, (hCompMem (D.erase u) x _).mpr ⟨hw_er, hxw⟩⟩
    obtain ⟨r₀_in, hr₀_mem⟩ := hHitNbr b₀ hb₀_er
    have hNbrIn : ∃ r : Fin 6, fc1bwIntNbr M u r ∈ D :=
      ⟨r₀_in, Finset.mem_of_mem_erase (hCompSub (D.erase u) b₀ hr₀_mem)⟩
    let exits := (Finset.univ : Finset (Fin 6)).filter
      (fun r => fc1bwIntNbr M u r ∈ D ∧ fc1bwIntNbr M u (fc1bwNext6 r) ∉ D)
    obtain ⟨hEraseEulerEq, hSectorWalk⟩ := (hEulerErase D u hD_sub hu_D).2 hNbrIn hNbrOut
    have hEraseEulerCard : fc1bwEuler M (D.erase u) = (exits.card : ℤ) := by
      dsimp only [exits] at hEraseEulerEq ⊢
      omega
    let compsSet : Finset (Finset (Fin M × Fin M)) :=
      (D.erase u).image (fc1bwCompOf M (D.erase u))
    let g_comp (r : Fin 6) : Finset (Fin M × Fin M) :=
      fc1bwCompOf M (D.erase u) (fc1bwIntNbr M u r)
    have hCompsSubImg : compsSet ⊆ exits.image g_comp := by
      intro C hC
      rcases Finset.mem_image.mp hC with ⟨x, hx_er, rfl⟩
      obtain ⟨r_in, hr_in_comp⟩ := hHitNbr x hx_er
      have hr_in_D : fc1bwIntNbr M u r_in ∈ D :=
        Finset.mem_of_mem_erase (hCompSub (D.erase u) x hr_in_comp)
      obtain ⟨r_ex, hr_ex_mem, hWalkEx⟩ := hSectorWalk r_in hr_in_D
      have hr_ex_D : fc1bwIntNbr M u r_ex ∈ D := (Finset.mem_filter.mp hr_ex_mem).2.1
      have hr_ex_er : fc1bwIntNbr M u r_ex ∈ D.erase u :=
        Finset.mem_erase.mpr ⟨((hStar.2.1 u hu_int).2 r_ex).1, hr_ex_D⟩
      have hWalk_x_in := ((hCompMem (D.erase u) x _).mp hr_in_comp).2
      have hr_ex_in_comp : fc1bwIntNbr M u r_ex ∈ fc1bwCompOf M (D.erase u) x :=
        (hCompMem (D.erase u) x _).mpr ⟨hr_ex_er, Relation.ReflTransGen.trans hWalk_x_in hWalkEx⟩
      refine Finset.mem_image.mpr ⟨r_ex, hr_ex_mem, ?_⟩
      exact (hCompEqOfMem hr_ex_in_comp).symm
    have hCompsCardLe : compsSet.card ≤ exits.card :=
      le_trans (Finset.card_le_card hCompsSubImg) Finset.card_image_le
    have hEulerBiUnion : ∀ 𝒜 : Finset (Finset (Fin M × Fin M)),
        𝒜 ⊆ compsSet →
        fc1bwEuler M (𝒜.biUnion id) = ∑ C ∈ 𝒜, fc1bwEuler M C := by
      intro 𝒜
      refine Finset.induction_on 𝒜 ?_ ?_
      · intro _
        rw [Finset.biUnion_empty, Finset.sum_empty]
        exact hEulerEmpty
      · intro C₁ 𝒜 hC₁_not ih hSub
        have hC₁_mem : C₁ ∈ compsSet := hSub (Finset.mem_insert_self C₁ 𝒜)
        have h𝒜_sub : 𝒜 ⊆ compsSet :=
          Finset.Subset.trans (Finset.subset_insert C₁ 𝒜) hSub
        have hSubIntC₁ : C₁ ⊆ fc1bwIntCells M := by
          rcases Finset.mem_image.mp hC₁_mem with ⟨x, _, rfl⟩
          exact Finset.Subset.trans (hCompSub _ x)
            (Finset.Subset.trans (Finset.erase_subset u D) hD_sub)
        have hSubInt𝒜 : 𝒜.biUnion id ⊆ fc1bwIntCells M := by
          intro z hz
          rcases Finset.mem_biUnion.mp hz with ⟨C₂, hC₂_𝒜, hz_C₂⟩
          rcases Finset.mem_image.mp (h𝒜_sub hC₂_𝒜) with ⟨x, _, rfl⟩
          exact hD_sub (Finset.mem_of_mem_erase (hCompSub _ x hz_C₂))
        have hDisjU : Disjoint C₁ (𝒜.biUnion id) := by
          rw [Finset.disjoint_left]
          intro z hz₁ hz₂
          rcases Finset.mem_biUnion.mp hz₂ with ⟨C₂, hC₂_𝒜, hz_C₂⟩
          have hNe : C₁ ≠ C₂ := fun hEq => hC₁_not (hEq ▸ hC₂_𝒜)
          exact Finset.disjoint_left.mp
            (hCompDisjNoAdj hC₁_mem (h𝒜_sub hC₂_𝒜) hNe).1 hz₁ hz_C₂
        have hNoAdjU : ∀ x₁ ∈ C₁, ∀ x₂ ∈ 𝒜.biUnion id, ¬ fc1bwAdj M x₁ x₂ := by
          intro x₁ hx₁ x₂ hx₂
          rcases Finset.mem_biUnion.mp hx₂ with ⟨C₂, hC₂_𝒜, hx₂_C₂⟩
          have hNe : C₁ ≠ C₂ := fun hEq => hC₁_not (hEq ▸ hC₂_𝒜)
          exact (hCompDisjNoAdj hC₁_mem (h𝒜_sub hC₂_𝒜) hNe).2 x₁ hx₁ x₂ hx₂_C₂
        rw [Finset.biUnion_insert, Finset.sum_insert hC₁_not]
        dsimp only [id_eq]
        rw [hEulerUnion C₁ (𝒜.biUnion id) hSubIntC₁ hSubInt𝒜 hDisjU hNoAdjU, ih h𝒜_sub]
    have hBiUnionAll : compsSet.biUnion id = D.erase u := by
      ext z
      simp only [Finset.mem_biUnion, id_eq]
      constructor
      · rintro ⟨C, hC, hzC⟩
        rcases Finset.mem_image.mp hC with ⟨x, _, rfl⟩
        exact hCompSub (D.erase u) x hzC
      · intro hz
        exact ⟨fc1bwCompOf M (D.erase u) z, Finset.mem_image_of_mem _ hz, hCompSelf hz⟩
    have hSumComps : (∑ C ∈ compsSet, fc1bwEuler M C) = (exits.card : ℤ) := by
      rw [← hEulerBiUnion compsSet Finset.Subset.rfl, hBiUnionAll]
      exact hEraseEulerCard
    have hEachLe1 : ∀ C ∈ compsSet, fc1bwEuler M C ≤ 1 := by
      intro C hC
      rcases Finset.mem_image.mp hC with ⟨x, hx_er, rfl⟩
      have hSubIntC : fc1bwCompOf M (D.erase u) x ⊆ fc1bwIntCells M :=
        Finset.Subset.trans (hCompSub _ x)
          (Finset.Subset.trans (Finset.erase_subset u D) hD_sub)
      have hConnC : fc1bwIsConn M (fc1bwCompOf M (D.erase u) x) := hCompConn hx_er
      exact (hPillar1 M _ (hStar.2.2.1 _ hSubIntC hConnC)).1
    let C₀ := fc1bwCompOf M (D.erase u) b₀
    have hC₀_mem : C₀ ∈ compsSet := Finset.mem_image_of_mem _ hb₀_er
    have hC₀_le1 : fc1bwEuler M C₀ ≤ 1 := hEachLe1 C₀ hC₀_mem
    by_contra hNe1
    have hC₀_lt1 : fc1bwEuler M C₀ < 1 := lt_of_le_of_ne hC₀_le1 hNe1
    have hStrictLt : (∑ C ∈ compsSet, fc1bwEuler M C) < ∑ _C ∈ compsSet, (1 : ℤ) :=
      Finset.sum_lt_sum hEachLe1 ⟨C₀, hC₀_mem, hC₀_lt1⟩
    have hSumOnes : (∑ _C ∈ compsSet, (1 : ℤ)) = (compsSet.card : ℤ) := by simp
    rw [hSumComps, hSumOnes] at hStrictLt
    omega


theorem fc1bw_geom_realization_and_box_inter : ∀ (N : ℕ), 4 ≤ N →
      let M := 2 * N - 2
      IsClosed (fc1bwFrame N) ∧
      fc1bwFrame N ⊆ closedSquare2 1 ∧
      {p ∈ closedSquare2 1 | max (|p.1|) (|p.2|) = 1} ⊆ fc1bwFrame N ∧
      (∀ c : Fin M × Fin M, IsCompact (fc1bwBox N c) ∧ fc1bwBox N c ⊆ closedSquare2 1) ∧
      closedSquare2 1 = fc1bwFrame N ∪ (⋃ c : Fin M × Fin M, fc1bwBox N c) ∧
      (∀ c ∈ fc1bwIntCells M, Disjoint (fc1bwBox N c) (fc1bwFrame N)) ∧
      (∀ p ∈ fc1bwFrame N,
        ∃ q ∈ closedSquare2 1, max (|q.1|) (|q.2|) = 1 ∧ dist p q ≤ 4 / (N : ℝ)) ∧
      (∀ c ∈ fc1bwBdryCells M, ∀ p ∈ fc1bwBox N c,
        ∃ q ∈ closedSquare2 1, max (|q.1|) (|q.2|) = 1 ∧ dist p q ≤ 4 / (N : ℝ)) ∧
      (∀ (c : Fin M × Fin M) (p₁ p₂ : ℝ × ℝ),
        p₁ ∈ fc1bwBox N c → p₂ ∈ fc1bwBox N c → dist p₁ p₂ ≤ 4 / (N : ℝ)) ∧
      (∀ c₁ c₂ : Fin M × Fin M, c₁ ≠ c₂ →
        ((fc1bwBox N c₁ ∩ fc1bwBox N c₂).Nonempty ↔ fc1bwAdj M c₁ c₂)) ∧
      (∀ c ∈ fc1bwIntCells M, ∀ r : Fin 6,
        fc1bwBox N c ∩ fc1bwBox N (fc1bwIntNbr M c r) =
          segment ℝ (fc1bwVertPos N (fc1bwPerimVert M c r))
                    (fc1bwVertPos N (fc1bwPerimVert M c (fc1bwNext6 r)))) ∧
      Continuous (fc1bwGeom N) ∧
      (∀ S : Finset (Fin M × Fin M), S ⊆ fc1bwIntCells M →
        Set.InjOn (fc1bwGeom N) (surf2Carrier (fc1bwNumVerts M) (fc1bwTris M S)) ∧
        fc1bwGeom N '' surf2Carrier (fc1bwNumVerts M) (fc1bwTris M S) =
          (⋃ c ∈ S, fc1bwBox N c) ∧
        ((∀ e : Finset (Fin (fc1bwNumVerts M)),
            e ∈ surf2BdryEdges (fc1bwNumVerts M) (fc1bwTris M S) ↔
              ∃ c ∈ S, ∃ r : Fin 6, fc1bwIntNbr M c r ∉ S ∧ e = fc1bwPerimEdge M c r) →
          fc1bwGeom N '' surf2BdryCarrier (fc1bwNumVerts M) (fc1bwTris M S) =
            ⋃ c ∈ S, ⋃ r ∈ (Finset.univ : Finset (Fin 6)).filter (fun r => fc1bwIntNbr M c r ∉ S),
              (fc1bwBox N c ∩ fc1bwBox N (fc1bwIntNbr M c r)))) :=
by
  intro N hN M
  have hM6 : 6 ≤ M := by dsimp only [M]; omega
  have hN_real : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by linarith
  have h2N_ne : 2 * (N : ℝ) ≠ 0 := ne_of_gt h2N_pos
  have hM_real : (M : ℝ) = 2 * (N : ℝ) - 2 := by
    dsimp only [M]
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl

  let coord1D : ℝ → ℝ := fun t => -1 + (t + 2) / (2 * (N : ℝ))
  let invCoord1D : ℝ → ℝ := fun x => 2 * (N : ℝ) * (x + 1) - 2
  have hInvCoord : ∀ t : ℝ, invCoord1D (coord1D t) = t := by
    intro t; dsimp only [coord1D, invCoord1D]; field_simp; ring
  have hCoordInv : ∀ x : ℝ, coord1D (invCoord1D x) = x := by
    intro x; dsimp only [coord1D, invCoord1D]; field_simp; ring
  have hCoordLe : ∀ t₁ t₂ : ℝ, coord1D t₁ ≤ coord1D t₂ ↔ t₁ ≤ t₂ := by
    intro t₁ t₂
    dsimp only [coord1D]
    constructor <;> intro h
    · have h' : (t₁ + 2) / (2 * (N : ℝ)) ≤ (t₂ + 2) / (2 * (N : ℝ)) := by linarith
      have h'' := (div_le_div_iff_of_pos_right h2N_pos).mp h'
      linarith
    · have h' : (t₁ + 2) / (2 * (N : ℝ)) ≤ (t₂ + 2) / (2 * (N : ℝ)) :=
        (div_le_div_iff_of_pos_right h2N_pos).mpr (by linarith)
      linarith
  have hCoordLt : ∀ t₁ t₂ : ℝ, coord1D t₁ < coord1D t₂ ↔ t₁ < t₂ := by
    intro t₁ t₂
    dsimp only [coord1D]
    constructor <;> intro h
    · have h' : (t₁ + 2) / (2 * (N : ℝ)) < (t₂ + 2) / (2 * (N : ℝ)) := by linarith
      have h'' := (div_lt_div_iff_of_pos_right h2N_pos).mp h'
      linarith
    · have h' : (t₁ + 2) / (2 * (N : ℝ)) < (t₂ + 2) / (2 * (N : ℝ)) :=
        (div_lt_div_iff_of_pos_right h2N_pos).mpr (by linarith)
      linarith
  have hCoord_neg2 : coord1D (-2) = -1 := by dsimp only [coord1D]; ring
  have hCoord_0 : coord1D 0 = -1 + 1 / (N : ℝ) := by dsimp only [coord1D]; field_simp; ring
  have hCoord_1 : coord1D 1 = -1 + 3 / (2 * (N : ℝ)) := by dsimp only [coord1D]; ring
  have hCoord_2M : coord1D (2 * (M : ℝ)) = 1 - 1 / (N : ℝ) := by
    dsimp only [coord1D]; rw [hM_real]; field_simp; ring
  have hCoord_2M2 : coord1D (2 * (M : ℝ) + 2) = 1 := by
    dsimp only [coord1D]; rw [hM_real]; field_simp; ring
  have hGridPt : ∀ hx hy : ℕ, fc1bwGridPt N hx hy = (coord1D (hx : ℝ), coord1D (hy : ℝ)) := by
    intro hx hy; unfold fc1bwGridPt; dsimp only [coord1D]; push_cast; rfl
  have hSqEq : closedSquare2 1 = Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
    ext ⟨x, y⟩
    simp only [closedSquare2, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, abs_le]
  have hOpenMidEq : fc1bwOpenMid N =
      Set.Ioo (coord1D 1) (coord1D (2 * (M : ℝ))) ×ˢ
      Set.Ioo (coord1D 0) (coord1D (2 * (M : ℝ))) := by
    unfold fc1bwOpenMid
    rw [hCoord_1, hCoord_0, hCoord_2M]
  have hBoxEq : ∀ c : Fin M × Fin M,
      fc1bwBox N c =
        Set.Icc (coord1D ((2 * c.1.val + c.2.val % 2 : ℕ) : ℝ))
                (coord1D ((2 * c.1.val + c.2.val % 2 + 2 : ℕ) : ℝ)) ×ˢ
        Set.Icc (coord1D ((2 * c.2.val : ℕ) : ℝ))
                (coord1D ((2 * c.2.val + 2 : ℕ) : ℝ)) := by
    intro c
    unfold fc1bwBox
    simp only [hGridPt]

  have hMkVertVal : ∀ hx hy : ℕ, hx < 2 * M + 2 → hy < 2 * M + 1 →
      (fc1bwMkVert M hx hy).val = hx + (2 * M + 2) * hy := by
    intro hx hy hhx hhy
    unfold fc1bwMkVert
    rw [dif_pos ⟨hhx, hhy⟩]
  have hMkVertModDiv : ∀ hx hy : ℕ, hx < 2 * M + 2 → hy < 2 * M + 1 →
      (fc1bwMkVert M hx hy).val % (2 * M + 2) = hx ∧
      (fc1bwMkVert M hx hy).val / (2 * M + 2) = hy := by
    intro hx hy hhx hhy
    rw [hMkVertVal hx hy hhx hhy]
    refine ⟨?_, ?_⟩
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hhx]
    · rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hhx, zero_add]
  have hMkVertPos : ∀ hx hy : ℕ, hx < 2 * M + 2 → hy < 2 * M + 1 →
      fc1bwVertPos N (fc1bwMkVert M hx hy) = (coord1D (hx : ℝ), coord1D (hy : ℝ)) := by
    intro hx hy hhx hhy
    unfold fc1bwVertPos
    obtain ⟨hmod, hdiv⟩ := hMkVertModDiv hx hy hhx hhy
    change fc1bwGridPt N ((fc1bwMkVert M hx hy).val % (2 * M + 2))
      ((fc1bwMkVert M hx hy).val / (2 * M + 2)) = _
    rw [hmod, hdiv, hGridPt]
  have hMkVertInj : ∀ hx₁ hy₁ hx₂ hy₂ : ℕ,
      hx₁ < 2 * M + 2 → hy₁ < 2 * M + 1 → hx₂ < 2 * M + 2 → hy₂ < 2 * M + 1 →
      (fc1bwMkVert M hx₁ hy₁ = fc1bwMkVert M hx₂ hy₂ ↔ hx₁ = hx₂ ∧ hy₁ = hy₂) := by
    intro hx₁ hy₁ hx₂ hy₂ hhx₁ hhy₁ hhx₂ hhy₂
    constructor
    · intro hEq
      have hval := congrArg Fin.val hEq
      obtain ⟨hm1, hd1⟩ := hMkVertModDiv hx₁ hy₁ hhx₁ hhy₁
      obtain ⟨hm2, hd2⟩ := hMkVertModDiv hx₂ hy₂ hhx₂ hhy₂
      exact ⟨by rw [← hm1, ← hm2, hval], by rw [← hd1, ← hd2, hval]⟩
    · rintro ⟨rfl, rfl⟩; rfl

  
  have h1 : IsClosed (fc1bwFrame N) := by
    unfold fc1bwFrame
    rw [hSqEq]
    exact (isClosed_Icc.prod isClosed_Icc).sdiff (isOpen_Ioo.prod isOpen_Ioo)

  
  have h2 : fc1bwFrame N ⊆ closedSquare2 1 := Set.sdiff_subset

  
  have h3 : {p ∈ closedSquare2 1 | max (|p.1|) (|p.2|) = 1} ⊆ fc1bwFrame N := by
    rintro ⟨x, y⟩ ⟨hp_sq, hp_rim⟩
    refine ⟨hp_sq, fun hp_mid => ?_⟩
    unfold fc1bwOpenMid at hp_mid
    rcases hp_mid with ⟨⟨hx_lo, hx_hi⟩, ⟨hy_lo, hy_hi⟩⟩
    have h1N_pos : (0 : ℝ) < 1 / (N : ℝ) := div_pos zero_lt_one hN_pos
    have h32N_pos : (0 : ℝ) < 3 / (2 * (N : ℝ)) := div_pos (by norm_num) h2N_pos
    have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hy_abs : |y| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hmax_lt : max (|x|) (|y|) < 1 := max_lt hx_abs hy_abs
    linarith [hp_rim]

  
  have h4 : ∀ c : Fin M × Fin M, IsCompact (fc1bwBox N c) ∧ fc1bwBox N c ⊆ closedSquare2 1 := by
    intro c
    rw [hBoxEq c]
    refine ⟨isCompact_Icc.prod isCompact_Icc, ?_⟩
    rw [hSqEq]
    rintro ⟨x, y⟩ ⟨⟨hx_lo, hx_hi⟩, ⟨hy_lo, hy_hi⟩⟩
    have hi := c.1.isLt
    have hj := c.2.isLt
    have hhx_hi_nat : 2 * c.1.val + c.2.val % 2 + 2 ≤ 2 * M + 2 := by omega
    have hhy_hi_nat : 2 * c.2.val + 2 ≤ 2 * M + 2 := by omega
    have hx_ge_neg1 : -1 ≤ coord1D ((2 * c.1.val + c.2.val % 2 : ℕ) : ℝ) := by
      rw [← hCoord_neg2, hCoordLe]
      have hnn : (0 : ℝ) ≤ ((2 * c.1.val + c.2.val % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have hx_le_1 : coord1D ((2 * c.1.val + c.2.val % 2 + 2 : ℕ) : ℝ) ≤ 1 := by
      rw [← hCoord_2M2, hCoordLe]
      exact_mod_cast hhx_hi_nat
    have hy_ge_neg1 : -1 ≤ coord1D ((2 * c.2.val : ℕ) : ℝ) := by
      rw [← hCoord_neg2, hCoordLe]
      have hnn : (0 : ℝ) ≤ ((2 * c.2.val : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have hy_le_1 : coord1D ((2 * c.2.val + 2 : ℕ) : ℝ) ≤ 1 := by
      rw [← hCoord_2M2, hCoordLe]
      exact_mod_cast hhy_hi_nat
    exact ⟨⟨le_trans hx_ge_neg1 hx_lo, le_trans hx_hi hx_le_1⟩,
           ⟨le_trans hy_ge_neg1 hy_lo, le_trans hy_hi hy_le_1⟩⟩

  
  have h5 : closedSquare2 1 = fc1bwFrame N ∪ (⋃ c : Fin M × Fin M, fc1bwBox N c) := by
    apply Set.Subset.antisymm
    · rintro ⟨x, y⟩ hp_sq
      by_cases hp_fr : (x, y) ∈ fc1bwFrame N
      · exact Or.inl hp_fr
      · right
        have hp_mid : (x, y) ∈ fc1bwOpenMid N := by
          by_contra hnot
          exact hp_fr ⟨hp_sq, hnot⟩
        rw [hOpenMidEq] at hp_mid
        rcases hp_mid with ⟨⟨hx_lo, hx_hi⟩, ⟨hy_lo, hy_hi⟩⟩
        let tx : ℝ := invCoord1D x
        let ty : ℝ := invCoord1D y
        have htx_lo : 1 < tx := (hCoordLt 1 tx).mp (by rwa [hCoordInv])
        have htx_hi : tx < 2 * (M : ℝ) := (hCoordLt tx (2 * (M : ℝ))).mp (by rwa [hCoordInv])
        have hty_lo : 0 < ty := (hCoordLt 0 ty).mp (by rwa [hCoordInv])
        have hty_hi : ty < 2 * (M : ℝ) := (hCoordLt ty (2 * (M : ℝ))).mp (by rwa [hCoordInv])
        let j_nat : ℕ := (Int.floor (ty / 2)).toNat
        have hfloor_ty_nn : 0 ≤ Int.floor (ty / 2) := Int.floor_nonneg.mpr (by linarith)
        have hj_int : (j_nat : ℤ) = Int.floor (ty / 2) := Int.toNat_of_nonneg hfloor_ty_nn
        have hj_real : (j_nat : ℝ) = (Int.floor (ty / 2) : ℝ) := by exact_mod_cast hj_int
        have hj_le : (j_nat : ℝ) ≤ ty / 2 := by rw [hj_real]; exact Int.floor_le (ty / 2)
        have hj_gt : ty / 2 < (j_nat : ℝ) + 1 := by rw [hj_real]; exact Int.lt_floor_add_one (ty / 2)
        have hj_lt_real : (j_nat : ℝ) < (M : ℝ) := by linarith
        have hj_lt : j_nat < M := by exact_mod_cast hj_lt_real
        let rem : ℕ := j_nat % 2
        have hrem_le : rem ≤ 1 := by dsimp only [rem]; omega
        have hrem_real_nn : (0 : ℝ) ≤ (rem : ℝ) := Nat.cast_nonneg rem
        have hrem_real_le : (rem : ℝ) ≤ 1 := by exact_mod_cast hrem_le
        let s : ℝ := (tx - (rem : ℝ)) / 2
        have hs_pos : 0 < s := by dsimp only [s]; linarith
        have hs_lt_M : s < (M : ℝ) := by dsimp only [s]; linarith
        let i_nat : ℕ := (Int.floor s).toNat
        have hfloor_s_nn : 0 ≤ Int.floor s := Int.floor_nonneg.mpr (le_of_lt hs_pos)
        have hi_int : (i_nat : ℤ) = Int.floor s := Int.toNat_of_nonneg hfloor_s_nn
        have hi_real : (i_nat : ℝ) = (Int.floor s : ℝ) := by exact_mod_cast hi_int
        have hi_le : (i_nat : ℝ) ≤ s := by rw [hi_real]; exact Int.floor_le s
        have hi_gt : s < (i_nat : ℝ) + 1 := by rw [hi_real]; exact Int.lt_floor_add_one s
        have hi_lt_real : (i_nat : ℝ) < (M : ℝ) := by linarith
        have hi_lt : i_nat < M := by exact_mod_cast hi_lt_real
        refine Set.mem_iUnion.mpr ⟨(⟨i_nat, hi_lt⟩, ⟨j_nat, hj_lt⟩), ?_⟩
        rw [hBoxEq]
        dsimp only [s, rem] at hi_le hi_gt ⊢
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · rw [← hCoordInv x, hCoordLe]; push_cast; linarith
        · rw [← hCoordInv x, hCoordLe]; push_cast; linarith
        · rw [← hCoordInv y, hCoordLe]; push_cast; linarith
        · rw [← hCoordInv y, hCoordLe]; push_cast; linarith
    · exact Set.union_subset h2 (Set.iUnion_subset fun c => (h4 c).2)

  
  have h6 : ∀ c ∈ fc1bwIntCells M, Disjoint (fc1bwBox N c) (fc1bwFrame N) := by
    intro c hc
    rcases Finset.mem_filter.mp hc with ⟨_, hi_lo, hi_hi, hj_lo, hj_hi⟩
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ hp_box hp_fr
    apply hp_fr.2
    rw [hOpenMidEq]
    rw [hBoxEq c] at hp_box
    rcases hp_box with ⟨⟨hx_lo, hx_hi⟩, ⟨hy_lo, hy_hi⟩⟩
    have hhx_hi : 2 * c.1.val + c.2.val % 2 + 2 < 2 * M := by omega
    have hhy_hi : 2 * c.2.val + 2 < 2 * M := by omega
    refine ⟨⟨lt_of_lt_of_le ?_ hx_lo, lt_of_le_of_lt hx_hi ?_⟩,
            ⟨lt_of_lt_of_le ?_ hy_lo, lt_of_le_of_lt hy_hi ?_⟩⟩
    · rw [hCoordLt]; exact_mod_cast (by omega : 1 < 2 * c.1.val + c.2.val % 2)
    · rw [hCoordLt]; exact_mod_cast hhx_hi
    · rw [hCoordLt]; exact_mod_cast (by omega : 0 < 2 * c.2.val)
    · rw [hCoordLt]; exact_mod_cast hhy_hi

  
  have h4N_nonneg : (0 : ℝ) ≤ 4 / (N : ℝ) := div_nonneg (by norm_num) (le_of_lt hN_pos)
  have hRimWitness : ∀ p ∈ closedSquare2 1,
      (p.1 + 1 ≤ 4 / (N : ℝ) ∨ 1 - p.1 ≤ 4 / (N : ℝ) ∨
       p.2 + 1 ≤ 4 / (N : ℝ) ∨ 1 - p.2 ≤ 4 / (N : ℝ)) →
      ∃ q ∈ closedSquare2 1, max (|q.1|) (|q.2|) = 1 ∧ dist p q ≤ 4 / (N : ℝ) := by
    rintro ⟨x, y⟩ ⟨hx_abs, hy_abs⟩ hcases
    rcases abs_le.mp hx_abs with ⟨hx_ge, hx_le⟩
    rcases abs_le.mp hy_abs with ⟨hy_ge, hy_le⟩
    rcases hcases with hW | hE | hS | hN_wall
    · refine ⟨(-1, y), ⟨by norm_num, hy_abs⟩, by rw [abs_neg, abs_one, max_eq_left hy_abs], ?_⟩
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      dsimp only
      exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (by rw [sub_self, abs_zero]; exact h4N_nonneg)
    · refine ⟨(1, y), ⟨by norm_num, hy_abs⟩, by rw [abs_one, max_eq_left hy_abs], ?_⟩
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      dsimp only
      exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (by rw [sub_self, abs_zero]; exact h4N_nonneg)
    · refine ⟨(x, -1), ⟨hx_abs, by norm_num⟩, by rw [abs_neg, abs_one, max_eq_right hx_abs], ?_⟩
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      dsimp only
      exact max_le (by rw [sub_self, abs_zero]; exact h4N_nonneg) (abs_le.mpr ⟨by linarith, by linarith⟩)
    · refine ⟨(x, 1), ⟨hx_abs, by norm_num⟩, by rw [abs_one, max_eq_right hx_abs], ?_⟩
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      dsimp only
      exact max_le (by rw [sub_self, abs_zero]; exact h4N_nonneg) (abs_le.mpr ⟨by linarith, by linarith⟩)

  have h1N_le_4N : 1 / (N : ℝ) ≤ 4 / (N : ℝ) :=
    div_le_div_of_nonneg_right (by norm_num) (le_of_lt hN_pos)
  have h2N_le_4N : 2 / (N : ℝ) ≤ 4 / (N : ℝ) :=
    div_le_div_of_nonneg_right (by norm_num) (le_of_lt hN_pos)
  have h52N_le_4N : 5 / (2 * (N : ℝ)) ≤ 4 / (N : ℝ) := by
    rw [div_le_div_iff₀ h2N_pos hN_pos]; linarith
  have h32N_le_4N : 3 / (2 * (N : ℝ)) ≤ 4 / (N : ℝ) := by
    rw [div_le_div_iff₀ h2N_pos hN_pos]; linarith

  
  have h7 : ∀ p ∈ fc1bwFrame N,
      ∃ q ∈ closedSquare2 1, max (|q.1|) (|q.2|) = 1 ∧ dist p q ≤ 4 / (N : ℝ) := by
    intro p ⟨hp_sq, hp_not_mid⟩
    apply hRimWitness p hp_sq
    unfold fc1bwOpenMid at hp_not_mid
    by_cases hx1 : p.1 ≤ -1 + 3 / (2 * (N : ℝ))
    · exact Or.inl (by linarith)
    · by_cases hx2 : 1 - 1 / (N : ℝ) ≤ p.1
      · exact Or.inr (Or.inl (by linarith))
      · by_cases hy1 : p.2 ≤ -1 + 1 / (N : ℝ)
        · exact Or.inr (Or.inr (Or.inl (by linarith)))
        · right; right; right
          have hy2 : 1 - 1 / (N : ℝ) ≤ p.2 := by
            by_contra hlt
            exact hp_not_mid ⟨⟨not_le.mp hx1, not_le.mp hx2⟩, ⟨not_le.mp hy1, not_le.mp hlt⟩⟩
          linarith

  
  have h8 : ∀ c ∈ fc1bwBdryCells M, ∀ p ∈ fc1bwBox N c,
      ∃ q ∈ closedSquare2 1, max (|q.1|) (|q.2|) = 1 ∧ dist p q ≤ 4 / (N : ℝ) := by
    intro c hc p hp_box
    have hp_sq : p ∈ closedSquare2 1 := (h4 c).2 hp_box
    apply hRimWitness p hp_sq
    rw [hBoxEq c] at hp_box
    rcases hp_box with ⟨⟨hx_lo, hx_hi⟩, ⟨hy_lo, hy_hi⟩⟩
    rcases (Finset.mem_filter.mp hc).2 with hi0 | hiM | hj0 | hjM
    · left
      have hhx_le3 : 2 * c.1.val + c.2.val % 2 + 2 ≤ 3 := by omega
      have hcoord3 : coord1D 3 = -1 + 5 / (2 * (N : ℝ)) := by dsimp only [coord1D]; ring
      have hx_le3 : p.1 ≤ coord1D 3 :=
        le_trans hx_hi ((hCoordLe _ 3).mpr (by exact_mod_cast hhx_le3))
      linarith
    · right; left
      have hhx_ge : 2 * M - 2 ≤ 2 * c.1.val + c.2.val % 2 := by omega
      have hcoord_hi : coord1D (2 * (M : ℝ) - 2) = 1 - 2 / (N : ℝ) := by
        dsimp only [coord1D]; rw [hM_real]; field_simp; ring
      have hcast_ge : 2 * (M : ℝ) - 2 ≤ ((2 * c.1.val + c.2.val % 2 : ℕ) : ℝ) := by
        have h' : ((2 * M - 2 : ℕ) : ℝ) ≤ ((2 * c.1.val + c.2.val % 2 : ℕ) : ℝ) := by
          exact_mod_cast hhx_ge
        rwa [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat] at h'
      have hx_ge_hi : coord1D (2 * (M : ℝ) - 2) ≤ p.1 :=
        le_trans ((hCoordLe _ _).mpr hcast_ge) hx_lo
      linarith
    · right; right; left
      have hhy_eq2 : 2 * c.2.val + 2 = 2 := by omega
      have hcoord2 : coord1D 2 = -1 + 2 / (N : ℝ) := by dsimp only [coord1D]; field_simp; ring
      have hy_le2 : p.2 ≤ coord1D 2 := by
        simpa only [hhy_eq2, Nat.cast_ofNat] using hy_hi
      linarith
    · right; right; right
      have hhy_ge : 2 * M - 2 ≤ 2 * c.2.val := by omega
      have hcoord_hi : coord1D (2 * (M : ℝ) - 2) = 1 - 2 / (N : ℝ) := by
        dsimp only [coord1D]; rw [hM_real]; field_simp; ring
      have hcast_ge : 2 * (M : ℝ) - 2 ≤ ((2 * c.2.val : ℕ) : ℝ) := by
        have h' : ((2 * M - 2 : ℕ) : ℝ) ≤ ((2 * c.2.val : ℕ) : ℝ) := by exact_mod_cast hhy_ge
        rwa [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat] at h'
      have hy_ge_hi : coord1D (2 * (M : ℝ) - 2) ≤ p.2 :=
        le_trans ((hCoordLe _ _).mpr hcast_ge) hy_lo
      linarith

  
  have hCoordWidth2 : ∀ k : ℕ, coord1D ((k + 2 : ℕ) : ℝ) - coord1D (k : ℝ) = 1 / (N : ℝ) := by
    intro k; dsimp only [coord1D]; push_cast; field_simp; ring
  have h9 : ∀ (c : Fin M × Fin M) (p₁ p₂ : ℝ × ℝ),
      p₁ ∈ fc1bwBox N c → p₂ ∈ fc1bwBox N c → dist p₁ p₂ ≤ 4 / (N : ℝ) := by
    intro c p₁ p₂ hp₁ hp₂
    rw [hBoxEq c] at hp₁ hp₂
    rcases hp₁ with ⟨⟨hx1_lo, hx1_hi⟩, ⟨hy1_lo, hy1_hi⟩⟩
    rcases hp₂ with ⟨⟨hx2_lo, hx2_hi⟩, ⟨hy2_lo, hy2_hi⟩⟩
    have hwx := hCoordWidth2 (2 * c.1.val + c.2.val % 2)
    have hwy := hCoordWidth2 (2 * c.2.val)
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)

  
  have hRectInter : ∀ a₁ b₁ d₁ e₁ a₂ b₂ d₂ e₂ : ℝ,
      (Set.Icc a₁ b₁ ×ˢ Set.Icc d₁ e₁) ∩ (Set.Icc a₂ b₂ ×ˢ Set.Icc d₂ e₂) =
        Set.Icc (max a₁ a₂) (min b₁ b₂) ×ˢ Set.Icc (max d₁ d₂) (min e₁ e₂) := by
    intro a₁ b₁ d₁ e₁ a₂ b₂ d₂ e₂
    ext ⟨x, y⟩
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Icc, max_le_iff, le_min_iff]
    tauto

  have hBoxInterIff : ∀ c₁ c₂ : Fin M × Fin M,
      (fc1bwBox N c₁ ∩ fc1bwBox N c₂).Nonempty ↔
        2 * c₁.1.val + c₁.2.val % 2 ≤ 2 * c₂.1.val + c₂.2.val % 2 + 2 ∧
        2 * c₂.1.val + c₂.2.val % 2 ≤ 2 * c₁.1.val + c₁.2.val % 2 + 2 ∧
        2 * c₁.2.val ≤ 2 * c₂.2.val + 2 ∧
        2 * c₂.2.val ≤ 2 * c₁.2.val + 2 := by
    intro c₁ c₂
    rw [hBoxEq c₁, hBoxEq c₂, hRectInter]
    let hx₁ := 2 * c₁.1.val + c₁.2.val % 2
    let hy₁ := 2 * c₁.2.val
    let hx₂ := 2 * c₂.1.val + c₂.2.val % 2
    let hy₂ := 2 * c₂.2.val
    have hx1_le : coord1D (hx₁ : ℝ) ≤ coord1D ((hx₁ + 2 : ℕ) : ℝ) :=
      (hCoordLe _ _).mpr (by exact_mod_cast (Nat.le_add_right hx₁ 2))
    have hx2_le : coord1D (hx₂ : ℝ) ≤ coord1D ((hx₂ + 2 : ℕ) : ℝ) :=
      (hCoordLe _ _).mpr (by exact_mod_cast (Nat.le_add_right hx₂ 2))
    have hy1_le : coord1D (hy₁ : ℝ) ≤ coord1D ((hy₁ + 2 : ℕ) : ℝ) :=
      (hCoordLe _ _).mpr (by exact_mod_cast (Nat.le_add_right hy₁ 2))
    have hy2_le : coord1D (hy₂ : ℝ) ≤ coord1D ((hy₂ + 2 : ℕ) : ℝ) :=
      (hCoordLe _ _).mpr (by exact_mod_cast (Nat.le_add_right hy₂ 2))
    constructor
    · rintro ⟨⟨x, y⟩, ⟨hx_lo, hx_hi⟩, ⟨hy_lo, hy_hi⟩⟩
      have hmx : max (coord1D (hx₁ : ℝ)) (coord1D (hx₂ : ℝ)) ≤
          min (coord1D ((hx₁ + 2 : ℕ) : ℝ)) (coord1D ((hx₂ + 2 : ℕ) : ℝ)) := le_trans hx_lo hx_hi
      have hmy : max (coord1D (hy₁ : ℝ)) (coord1D (hy₂ : ℝ)) ≤
          min (coord1D ((hy₁ + 2 : ℕ) : ℝ)) (coord1D ((hy₂ + 2 : ℕ) : ℝ)) := le_trans hy_lo hy_hi
      rw [max_le_iff, le_min_iff, le_min_iff] at hmx hmy
      exact ⟨by exact_mod_cast (hCoordLe _ _).mp hmx.1.2,
             by exact_mod_cast (hCoordLe _ _).mp hmx.2.1,
             by exact_mod_cast (hCoordLe _ _).mp hmy.1.2,
             by exact_mod_cast (hCoordLe _ _).mp hmy.2.1⟩
    · rintro ⟨h12x, h21x, h12y, h21y⟩
      have h12x' : coord1D (hx₁ : ℝ) ≤ coord1D ((hx₂ + 2 : ℕ) : ℝ) :=
        (hCoordLe _ _).mpr (by exact_mod_cast h12x)
      have h21x' : coord1D (hx₂ : ℝ) ≤ coord1D ((hx₁ + 2 : ℕ) : ℝ) :=
        (hCoordLe _ _).mpr (by exact_mod_cast h21x)
      have h12y' : coord1D (hy₁ : ℝ) ≤ coord1D ((hy₂ + 2 : ℕ) : ℝ) :=
        (hCoordLe _ _).mpr (by exact_mod_cast h12y)
      have h21y' : coord1D (hy₂ : ℝ) ≤ coord1D ((hy₁ + 2 : ℕ) : ℝ) :=
        (hCoordLe _ _).mpr (by exact_mod_cast h21y)
      refine ⟨(max (coord1D (hx₁ : ℝ)) (coord1D (hx₂ : ℝ)),
               max (coord1D (hy₁ : ℝ)) (coord1D (hy₂ : ℝ))),
              ⟨⟨le_rfl, ?_⟩, ⟨le_rfl, ?_⟩⟩⟩
      · rw [max_le_iff, le_min_iff, le_min_iff]
        exact ⟨⟨hx1_le, h12x'⟩, ⟨h21x', hx2_le⟩⟩
      · rw [max_le_iff, le_min_iff, le_min_iff]
        exact ⟨⟨hy1_le, h12y'⟩, ⟨h21y', hy2_le⟩⟩

  
  have h10 : ∀ c₁ c₂ : Fin M × Fin M, c₁ ≠ c₂ →
      ((fc1bwBox N c₁ ∩ fc1bwBox N c₂).Nonempty ↔ fc1bwAdj M c₁ c₂) := by
    intro c₁ c₂ hc_ne
    rw [hBoxInterIff]
    have hne_val : c₁.1.val ≠ c₂.1.val ∨ c₁.2.val ≠ c₂.2.val := by
      by_contra hnot
      push_neg at hnot
      exact hc_ne (Prod.ext (Fin.ext hnot.1) (Fin.ext hnot.2))
    constructor
    · rintro ⟨hhx12, hhx21, hhy12, hhy21⟩
      have hj_cases : c₂.2.val = c₁.2.val ∨ c₂.2.val + 1 = c₁.2.val ∨ c₂.2.val = c₁.2.val + 1 := by
        omega
      rcases hj_cases with hj_eq | hj_dn | hj_up
      · have hi_ne : c₁.1.val ≠ c₂.1.val := by omega
        have hi_cases : c₂.1.val = c₁.1.val + 1 ∨ c₁.1.val = c₂.1.val + 1 := by omega
        rcases hi_cases with hi_r | hi_l
        · refine ⟨⟨2, by decide⟩, ?_⟩
          simp only [fc1bwAdjAt, fc1bwStep]; omega
        · refine ⟨⟨5, by decide⟩, ?_⟩
          simp only [fc1bwAdjAt, fc1bwStep]; omega
      · rcases Nat.mod_two_eq_zero_or_one c₁.2.val with hj1_0 | hj1_1
        · have hi_cases : c₁.1.val = c₂.1.val + 1 ∨ c₂.1.val = c₁.1.val := by omega
          rcases hi_cases with hi_l | hi_eq
          · refine ⟨⟨0, by decide⟩, ?_⟩
            simp [fc1bwAdjAt, fc1bwStep, hj1_0]; omega
          · refine ⟨⟨1, by decide⟩, ?_⟩
            simp [fc1bwAdjAt, fc1bwStep, hj1_0]; omega
        · have hi_cases : c₂.1.val = c₁.1.val ∨ c₂.1.val = c₁.1.val + 1 := by omega
          rcases hi_cases with hi_eq | hi_r
          · refine ⟨⟨0, by decide⟩, ?_⟩
            simp [fc1bwAdjAt, fc1bwStep, hj1_1]; omega
          · refine ⟨⟨1, by decide⟩, ?_⟩
            simp [fc1bwAdjAt, fc1bwStep, hj1_1]; omega
      · rcases Nat.mod_two_eq_zero_or_one c₁.2.val with hj1_0 | hj1_1
        · have hi_cases : c₂.1.val = c₁.1.val ∨ c₁.1.val = c₂.1.val + 1 := by omega
          rcases hi_cases with hi_eq | hi_l
          · refine ⟨⟨3, by decide⟩, ?_⟩
            simp [fc1bwAdjAt, fc1bwStep, hj1_0]; omega
          · refine ⟨⟨4, by decide⟩, ?_⟩
            simp [fc1bwAdjAt, fc1bwStep, hj1_0]; omega
        · have hi_cases : c₂.1.val = c₁.1.val + 1 ∨ c₂.1.val = c₁.1.val := by omega
          rcases hi_cases with hi_r | hi_eq
          · refine ⟨⟨3, by decide⟩, ?_⟩
            simp [fc1bwAdjAt, fc1bwStep, hj1_1]; omega
          · refine ⟨⟨4, by decide⟩, ?_⟩
            simp [fc1bwAdjAt, fc1bwStep, hj1_1]; omega
    · rintro ⟨r, hAdjAt⟩
      rcases Nat.mod_two_eq_zero_or_one c₁.2.val with hj1_0 | hj1_1
      · fin_cases r <;> simp [fc1bwAdjAt, fc1bwStep, hj1_0] at hAdjAt <;> omega
      · fin_cases r <;> simp [fc1bwAdjAt, fc1bwStep, hj1_1] at hAdjAt <;> omega

  
  have hSegHoriz : ∀ x₁ x₂ y₀ : ℝ, x₁ < x₂ →
      segment ℝ (x₁, y₀) (x₂, y₀) = Set.Icc x₁ x₂ ×ˢ Set.Icc y₀ y₀ := by
    intro x₁ x₂ y₀ hlt
    rw [segment_eq_image]
    ext ⟨x, y⟩
    simp only [Set.mem_image, Set.mem_Icc, Set.mem_prod]
    constructor
    · rintro ⟨θ, ⟨hθ0, hθ1⟩, hpt⟩
      have hx_eq : (1 - θ) * x₁ + θ * x₂ = x := by
        simpa only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst hpt
      have hy_eq : (1 - θ) * y₀ + θ * y₀ = y := by
        simpa only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd hpt
      exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
      have hy : y = y₀ := le_antisymm hy2 hy1
      let θ : ℝ := (x - x₁) / (x₂ - x₁)
      have hpos : 0 < x₂ - x₁ := sub_pos.mpr hlt
      have hne : x₂ - x₁ ≠ 0 := ne_of_gt hpos
      refine ⟨θ, ⟨div_nonneg (by linarith) (le_of_lt hpos), (div_le_one hpos).mpr (by linarith)⟩, ?_⟩
      ext <;> simp only [θ, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      · field_simp; ring
      · rw [hy]; field_simp; ring

  have hSegVert : ∀ x₀ y₁ y₂ : ℝ, y₁ < y₂ →
      segment ℝ (x₀, y₁) (x₀, y₂) = Set.Icc x₀ x₀ ×ˢ Set.Icc y₁ y₂ := by
    intro x₀ y₁ y₂ hlt
    rw [segment_eq_image]
    ext ⟨x, y⟩
    simp only [Set.mem_image, Set.mem_Icc, Set.mem_prod]
    constructor
    · rintro ⟨θ, ⟨hθ0, hθ1⟩, hpt⟩
      have hx_eq : (1 - θ) * x₀ + θ * x₀ = x := by
        simpa only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst hpt
      have hy_eq : (1 - θ) * y₁ + θ * y₂ = y := by
        simpa only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd hpt
      exact ⟨⟨by linarith, by linarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
    · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
      have hx : x = x₀ := le_antisymm hx2 hx1
      let θ : ℝ := (y - y₁) / (y₂ - y₁)
      have hpos : 0 < y₂ - y₁ := sub_pos.mpr hlt
      have hne : y₂ - y₁ ≠ 0 := ne_of_gt hpos
      refine ⟨θ, ⟨div_nonneg (by linarith) (le_of_lt hpos), (div_le_one hpos).mpr (by linarith)⟩, ?_⟩
      ext <;> simp only [θ, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      · rw [hx]; field_simp; ring
      · field_simp; ring

  
  have hNbrOrigin : ∀ c ∈ fc1bwIntCells M, ∀ r : Fin 6,
      match r.val with
      | 0 => 2 * (fc1bwIntNbr M c r).1.val + (fc1bwIntNbr M c r).2.val % 2 + 1 =
               2 * c.1.val + c.2.val % 2 ∧
             2 * (fc1bwIntNbr M c r).2.val + 2 = 2 * c.2.val
      | 1 => 2 * (fc1bwIntNbr M c r).1.val + (fc1bwIntNbr M c r).2.val % 2 =
               2 * c.1.val + c.2.val % 2 + 1 ∧
             2 * (fc1bwIntNbr M c r).2.val + 2 = 2 * c.2.val
      | 2 => 2 * (fc1bwIntNbr M c r).1.val + (fc1bwIntNbr M c r).2.val % 2 =
               2 * c.1.val + c.2.val % 2 + 2 ∧
             2 * (fc1bwIntNbr M c r).2.val = 2 * c.2.val
      | 3 => 2 * (fc1bwIntNbr M c r).1.val + (fc1bwIntNbr M c r).2.val % 2 =
               2 * c.1.val + c.2.val % 2 + 1 ∧
             2 * (fc1bwIntNbr M c r).2.val = 2 * c.2.val + 2
      | 4 => 2 * (fc1bwIntNbr M c r).1.val + (fc1bwIntNbr M c r).2.val % 2 + 1 =
               2 * c.1.val + c.2.val % 2 ∧
             2 * (fc1bwIntNbr M c r).2.val = 2 * c.2.val + 2
      | _ => 2 * (fc1bwIntNbr M c r).1.val + (fc1bwIntNbr M c r).2.val % 2 + 2 =
               2 * c.1.val + c.2.val % 2 ∧
             2 * (fc1bwIntNbr M c r).2.val = 2 * c.2.val := by
    intro c hc r
    rcases Finset.mem_filter.mp hc with ⟨_, hi_lo, hi_hi, hj_lo, hj_hi⟩
    rcases Nat.mod_two_eq_zero_or_one c.2.val with hj0 | hj1
    · fin_cases r <;> simp [fc1bwIntNbr, fc1bwStep, hj0] <;>
        rw [dif_pos (by omega)] <;> dsimp only <;> omega
    · fin_cases r <;> simp [fc1bwIntNbr, fc1bwStep, hj1] <;>
        rw [dif_pos (by omega)] <;> dsimp only <;> omega

  
  have h11 : ∀ c ∈ fc1bwIntCells M, ∀ r : Fin 6,
      fc1bwBox N c ∩ fc1bwBox N (fc1bwIntNbr M c r) =
        segment ℝ (fc1bwVertPos N (fc1bwPerimVert M c r))
                  (fc1bwVertPos N (fc1bwPerimVert M c (fc1bwNext6 r))) := by
    intro c hc r
    rcases Finset.mem_filter.mp hc with ⟨_, hi_lo, hi_hi, hj_lo, hj_hi⟩
    set hx0 := 2 * c.1.val + c.2.val % 2
    set hy0 := 2 * c.2.val
    set c' := fc1bwIntNbr M c r
    set hx0' := 2 * c'.1.val + c'.2.val % 2
    set hy0' := 2 * c'.2.val
    have hOrig := hNbrOrigin c hc r
    change (match r.val with
      | 0 => hx0' + 1 = hx0 ∧ hy0' + 2 = hy0
      | 1 => hx0' = hx0 + 1 ∧ hy0' + 2 = hy0
      | 2 => hx0' = hx0 + 2 ∧ hy0' = hy0
      | 3 => hx0' = hx0 + 1 ∧ hy0' = hy0 + 2
      | 4 => hx0' + 1 = hx0 ∧ hy0' = hy0 + 2
      | _ => hx0' + 2 = hx0 ∧ hy0' = hy0) at hOrig
    have hhx_bound : hx0 + 2 < 2 * M + 2 := by omega
    have hhy_bound : hy0 + 2 < 2 * M + 1 := by omega
    have hp0 : fc1bwVertPos N (fc1bwPerimVert M c ⟨0, by decide⟩) = (coord1D (hx0 : ℝ), coord1D (hy0 : ℝ)) :=
      hMkVertPos hx0 hy0 (by omega) (by omega)
    have hp1 : fc1bwVertPos N (fc1bwPerimVert M c ⟨1, by decide⟩) = (coord1D ((hx0 + 1 : ℕ) : ℝ), coord1D (hy0 : ℝ)) :=
      hMkVertPos (hx0 + 1) hy0 (by omega) (by omega)
    have hp2 : fc1bwVertPos N (fc1bwPerimVert M c ⟨2, by decide⟩) = (coord1D ((hx0 + 2 : ℕ) : ℝ), coord1D (hy0 : ℝ)) :=
      hMkVertPos (hx0 + 2) hy0 hhx_bound (by omega)
    have hp3 : fc1bwVertPos N (fc1bwPerimVert M c ⟨3, by decide⟩) = (coord1D ((hx0 + 2 : ℕ) : ℝ), coord1D ((hy0 + 2 : ℕ) : ℝ)) :=
      hMkVertPos (hx0 + 2) (hy0 + 2) hhx_bound hhy_bound
    have hp4 : fc1bwVertPos N (fc1bwPerimVert M c ⟨4, by decide⟩) = (coord1D ((hx0 + 1 : ℕ) : ℝ), coord1D ((hy0 + 2 : ℕ) : ℝ)) :=
      hMkVertPos (hx0 + 1) (hy0 + 2) (by omega) hhy_bound
    have hp5 : fc1bwVertPos N (fc1bwPerimVert M c ⟨5, by decide⟩) = (coord1D (hx0 : ℝ), coord1D ((hy0 + 2 : ℕ) : ℝ)) :=
      hMkVertPos hx0 (hy0 + 2) (by omega) hhy_bound
    rw [hBoxEq c, hBoxEq c', hRectInter]
    change Set.Icc (max (coord1D (hx0 : ℝ)) (coord1D (hx0' : ℝ)))
                   (min (coord1D ((hx0 + 2 : ℕ) : ℝ)) (coord1D ((hx0' + 2 : ℕ) : ℝ))) ×ˢ
           Set.Icc (max (coord1D (hy0 : ℝ)) (coord1D (hy0' : ℝ)))
                   (min (coord1D ((hy0 + 2 : ℕ) : ℝ)) (coord1D ((hy0' + 2 : ℕ) : ℝ))) = _
    have hMaxCoord : ∀ a b : ℕ, max (coord1D (a : ℝ)) (coord1D (b : ℝ)) = coord1D ((max a b : ℕ) : ℝ) := by
      intro a b
      rcases le_total a b with hab | hba
      · rw [Nat.max_eq_right hab, max_eq_right ((hCoordLe _ _).mpr (by exact_mod_cast hab))]
      · rw [Nat.max_eq_left hba, max_eq_left ((hCoordLe _ _).mpr (by exact_mod_cast hba))]
    have hMinCoord : ∀ a b : ℕ, min (coord1D (a : ℝ)) (coord1D (b : ℝ)) = coord1D ((min a b : ℕ) : ℝ) := by
      intro a b
      rcases le_total a b with hab | hba
      · rw [Nat.min_eq_left hab, min_eq_left ((hCoordLe _ _).mpr (by exact_mod_cast hab))]
      · rw [Nat.min_eq_right hba, min_eq_right ((hCoordLe _ _).mpr (by exact_mod_cast hba))]
    rw [hMaxCoord, hMinCoord, hMaxCoord, hMinCoord]
    fin_cases r
    · change hx0' + 1 = hx0 ∧ hy0' + 2 = hy0 at hOrig
      change _ = segment ℝ (fc1bwVertPos N (fc1bwPerimVert M c ⟨0, by decide⟩))
                           (fc1bwVertPos N (fc1bwPerimVert M c ⟨1, by decide⟩))
      rw [Nat.max_eq_left (by omega : hx0' ≤ hx0),
          Nat.min_eq_right (by omega : hx0' + 2 ≤ hx0 + 2),
          show hx0' + 2 = hx0 + 1 by omega,
          Nat.max_eq_left (by omega : hy0' ≤ hy0),
          Nat.min_eq_right (by omega : hy0' + 2 ≤ hy0 + 2),
          hOrig.2, hp0, hp1]
      exact (hSegHoriz _ _ _ ((hCoordLt _ _).mpr (by exact_mod_cast (Nat.lt_succ_self hx0)))).symm
    · change hx0' = hx0 + 1 ∧ hy0' + 2 = hy0 at hOrig
      change _ = segment ℝ (fc1bwVertPos N (fc1bwPerimVert M c ⟨1, by decide⟩))
                           (fc1bwVertPos N (fc1bwPerimVert M c ⟨2, by decide⟩))
      rw [Nat.max_eq_right (by omega : hx0 ≤ hx0'),
          hOrig.1,
          Nat.min_eq_left (by omega : hx0 + 2 ≤ hx0 + 1 + 2),
          Nat.max_eq_left (by omega : hy0' ≤ hy0),
          Nat.min_eq_right (by omega : hy0' + 2 ≤ hy0 + 2),
          hOrig.2, hp1, hp2]
      exact (hSegHoriz _ _ _ ((hCoordLt _ _).mpr (by exact_mod_cast (Nat.lt_succ_self (hx0 + 1))))).symm
    · change hx0' = hx0 + 2 ∧ hy0' = hy0 at hOrig
      change _ = segment ℝ (fc1bwVertPos N (fc1bwPerimVert M c ⟨2, by decide⟩))
                           (fc1bwVertPos N (fc1bwPerimVert M c ⟨3, by decide⟩))
      rw [Nat.max_eq_right (by omega : hx0 ≤ hx0'),
          hOrig.1,
          Nat.min_eq_left (by omega : hx0 + 2 ≤ hx0 + 2 + 2),
          hOrig.2, max_self, min_self, hp2, hp3]
      exact (hSegVert _ _ _ ((hCoordLt _ _).mpr (by exact_mod_cast (by omega : hy0 < hy0 + 2)))).symm
    · change hx0' = hx0 + 1 ∧ hy0' = hy0 + 2 at hOrig
      change _ = segment ℝ (fc1bwVertPos N (fc1bwPerimVert M c ⟨3, by decide⟩))
                           (fc1bwVertPos N (fc1bwPerimVert M c ⟨4, by decide⟩))
      rw [Nat.max_eq_right (by omega : hx0 ≤ hx0'),
          hOrig.1,
          Nat.min_eq_left (by omega : hx0 + 2 ≤ hx0 + 1 + 2),
          Nat.max_eq_right (by omega : hy0 ≤ hy0'),
          hOrig.2,
          Nat.min_eq_left (by omega : hy0 + 2 ≤ hy0 + 2 + 2),
          segment_symm, hp4, hp3]
      exact (hSegHoriz _ _ _ ((hCoordLt _ _).mpr (by exact_mod_cast (Nat.lt_succ_self (hx0 + 1))))).symm
    · change hx0' + 1 = hx0 ∧ hy0' = hy0 + 2 at hOrig
      change _ = segment ℝ (fc1bwVertPos N (fc1bwPerimVert M c ⟨4, by decide⟩))
                           (fc1bwVertPos N (fc1bwPerimVert M c ⟨5, by decide⟩))
      rw [Nat.max_eq_left (by omega : hx0' ≤ hx0),
          Nat.min_eq_right (by omega : hx0' + 2 ≤ hx0 + 2),
          show hx0' + 2 = hx0 + 1 by omega,
          Nat.max_eq_right (by omega : hy0 ≤ hy0'),
          hOrig.2,
          Nat.min_eq_left (by omega : hy0 + 2 ≤ hy0 + 2 + 2),
          segment_symm, hp5, hp4]
      exact (hSegHoriz _ _ _ ((hCoordLt _ _).mpr (by exact_mod_cast (Nat.lt_succ_self hx0)))).symm
    · change hx0' + 2 = hx0 ∧ hy0' = hy0 at hOrig
      change _ = segment ℝ (fc1bwVertPos N (fc1bwPerimVert M c ⟨5, by decide⟩))
                           (fc1bwVertPos N (fc1bwPerimVert M c ⟨0, by decide⟩))
      rw [Nat.max_eq_left (by omega : hx0' ≤ hx0),
          Nat.min_eq_right (by omega : hx0' + 2 ≤ hx0 + 2),
          hOrig.1, hOrig.2, max_self, min_self, segment_symm, hp0, hp5]
      exact (hSegVert _ _ _ ((hCoordLt _ _).mpr (by exact_mod_cast (by omega : hy0 < hy0 + 2)))).symm

  
  have h12 : Continuous (fc1bwGeom N) := (fc1bwGeom N).continuous_of_finiteDimensional

  
  have hCenNePerim : ∀ (c : Fin M × Fin M) (r : Fin 6),
      fc1bwCenVert M c ≠ fc1bwPerimVert M c r := by
    intro c r
    have hi := c.1.isLt
    have hj := c.2.isLt
    fin_cases r <;> intro hEq <;> simp only [fc1bwCenVert, fc1bwPerimVert] at hEq <;>
      rw [hMkVertInj _ _ _ _ (by omega) (by omega) (by omega) (by omega)] at hEq <;> omega

  have hPerimInj : ∀ (c : Fin M × Fin M), Function.Injective (fc1bwPerimVert M c) := by
    intro c r₁ r₂ hEq
    have hi := c.1.isLt
    have hj := c.2.isLt
    fin_cases r₁ <;> fin_cases r₂ <;> first
      | rfl
      | (exfalso; simp only [fc1bwPerimVert] at hEq;
         rw [hMkVertInj _ _ _ _ (by omega) (by omega) (by omega) (by omega)] at hEq; omega)

  have hNext6Ne : ∀ r : Fin 6, r ≠ fc1bwNext6 r := by
    intro r; fin_cases r <;> decide

  have hSortedCellsMem : ∀ (S : Finset (Fin M × Fin M)) (c : Fin M × Fin M),
      c ∈ fc1bwSortedCells M S ↔ c ∈ S := by
    intro S ⟨i, j⟩
    unfold fc1bwSortedCells
    simp only [List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_finRange,
      true_and, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨⟨j, i, rfl⟩, h⟩⟩

  have hTrisMem : ∀ (S : Finset (Fin M × Fin M)) (f : Finset (Fin (fc1bwNumVerts M))),
      f ∈ fc1bwTris M S ↔ ∃ c ∈ S, ∃ r : Fin 6, f = fc1bwBrickTri M c r := by
    intro S f
    unfold fc1bwTris
    simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and, hSortedCellsMem]
    exact ⟨fun ⟨c, hc, r, hr⟩ => ⟨c, hc, r, hr.symm⟩,
           fun ⟨c, hc, r, hr⟩ => ⟨c, hc, r, hr.symm⟩⟩

  let Nv : ℕ := fc1bwNumVerts M
  have hGeomSingle : ∀ v : Fin Nv, fc1bwGeom N (Pi.single v 1) = fc1bwVertPos N v := by
    intro v
    change ∑ u : Fin Nv, ((Pi.single v (1 : ℝ) : Fin Nv → ℝ) u) • fc1bwVertPos N u = fc1bwVertPos N v
    rw [Finset.sum_eq_single v]
    · simp
    · intro u _ huv; simp [Pi.single_eq_of_ne huv]
    · intro hv; exact False.elim (hv (Finset.mem_univ v))

  have hTriUnpack : ∀ {v₀ v₁ v₂ : Fin Nv} {w : Fin Nv → ℝ},
      v₀ ≠ v₁ → v₀ ≠ v₂ → v₁ ≠ v₂ →
      w ∈ simplexCarrier Nv {v₀, v₁, v₂} →
      0 ≤ w v₀ ∧ 0 ≤ w v₁ ∧ 0 ≤ w v₂ ∧
      w v₀ + w v₁ + w v₂ = 1 ∧
      (∀ z : Fin Nv, z ≠ v₀ → z ≠ v₁ → z ≠ v₂ → w z = 0) ∧
      fc1bwGeom N w =
        w v₀ • fc1bwVertPos N v₀ + w v₁ • fc1bwVertPos N v₁ + w v₂ • fc1bwVertPos N v₂ := by
    intro v₀ v₁ v₂ w hv01 hv02 hv12 ⟨hw_nn, hw_sum, hw_supp⟩
    have hsub : ({v₀, v₁, v₂} : Finset (Fin Nv)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum3 : ∑ i ∈ ({v₀, v₁, v₂} : Finset (Fin Nv)), w i = ∑ i : Fin Nv, w i :=
      Finset.sum_subset hsub (fun x _ hx => hw_supp x hx)
    rw [Finset.sum_insert (by simp [hv01, hv02]), Finset.sum_pair hv12, hw_sum, ← add_assoc] at hsum3
    have hgeom3 : ∑ i ∈ ({v₀, v₁, v₂} : Finset (Fin Nv)), w i • fc1bwVertPos N i =
        ∑ i : Fin Nv, w i • fc1bwVertPos N i :=
      Finset.sum_subset hsub (fun x _ hx => by rw [hw_supp x hx, zero_smul])
    rw [Finset.sum_insert (by simp [hv01, hv02]), Finset.sum_pair hv12, ← add_assoc] at hgeom3
    exact ⟨hw_nn v₀, hw_nn v₁, hw_nn v₂, hsum3,
           fun z hz0 hz1 hz2 => hw_supp z (by simp [hz0, hz1, hz2]),
           hgeom3.symm⟩

  have hTriBuild : ∀ {v₀ v₁ v₂ : Fin Nv} {α β γ : ℝ},
      v₀ ≠ v₁ → v₀ ≠ v₂ → v₁ ≠ v₂ →
      0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      let w : Fin Nv → ℝ := α • Pi.single v₀ 1 + β • Pi.single v₁ 1 + γ • Pi.single v₂ 1
      w ∈ simplexCarrier Nv {v₀, v₁, v₂} ∧
      fc1bwGeom N w = α • fc1bwVertPos N v₀ + β • fc1bwVertPos N v₁ + γ • fc1bwVertPos N v₂ := by
    intro v₀ v₁ v₂ α β γ hv01 hv02 hv12 hα hβ hγ hsum
    dsimp only
    let w : Fin Nv → ℝ := α • Pi.single v₀ 1 + β • Pi.single v₁ 1 + γ • Pi.single v₂ 1
    have hw_v0 : w v₀ = α := by
      simp [w, Pi.single_eq_same, Pi.single_eq_of_ne hv01, Pi.single_eq_of_ne hv02]
    have hw_v1 : w v₁ = β := by
      simp [w, Pi.single_eq_same, Pi.single_eq_of_ne hv01.symm, Pi.single_eq_of_ne hv12]
    have hw_v2 : w v₂ = γ := by
      simp [w, Pi.single_eq_same, Pi.single_eq_of_ne hv02.symm, Pi.single_eq_of_ne hv12.symm]
    have hw_out : ∀ z : Fin Nv, z ∉ ({v₀, v₁, v₂} : Finset (Fin Nv)) → w z = 0 := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      simp [w, Pi.single_eq_of_ne hz.1, Pi.single_eq_of_ne hz.2.1, Pi.single_eq_of_ne hz.2.2]
    refine ⟨⟨?_, ?_, hw_out⟩, ?_⟩
    · intro z
      by_cases h0 : z = v₀
      · subst h0; linarith
      · by_cases h1 : z = v₁
        · subst h1; linarith
        · by_cases h2 : z = v₂
          · subst h2; linarith
          · exact le_of_eq (hw_out z (by simp [h0, h1, h2])).symm
    · have hsub : ({v₀, v₁, v₂} : Finset (Fin Nv)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub (fun x _ hx => hw_out x hx),
          Finset.sum_insert (by simp [hv01, hv02]), Finset.sum_pair hv12,
          hw_v0, hw_v1, hw_v2, ← add_assoc, hsum]
    · simp only [map_add, map_smul, hGeomSingle]

  have hEdgeImg : ∀ {a b : Fin Nv}, a ≠ b →
      fc1bwGeom N '' simplexCarrier Nv {a, b} = segment ℝ (fc1bwVertPos N a) (fc1bwVertPos N b) := by
    intro a b hab
    rw [segment_eq_image]
    ext p
    simp only [Set.mem_image]
    constructor
    · rintro ⟨w, ⟨hw_nn, hw_sum, hw_supp⟩, rfl⟩
      have hsub : ({a, b} : Finset (Fin Nv)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum2 : ∑ i ∈ ({a, b} : Finset (Fin Nv)), w i = ∑ i : Fin Nv, w i :=
        Finset.sum_subset hsub (fun x _ hx => hw_supp x hx)
      rw [Finset.sum_pair hab, hw_sum] at hsum2
      have hgeom2 : ∑ i ∈ ({a, b} : Finset (Fin Nv)), w i • fc1bwVertPos N i =
          ∑ i : Fin Nv, w i • fc1bwVertPos N i :=
        Finset.sum_subset hsub (fun x _ hx => by rw [hw_supp x hx, zero_smul])
      rw [Finset.sum_pair hab] at hgeom2
      refine ⟨w b, ⟨hw_nn b, by linarith [hw_nn a]⟩, ?_⟩
      change (1 - w b) • fc1bwVertPos N a + w b • fc1bwVertPos N b = ∑ i : Fin Nv, w i • fc1bwVertPos N i
      rw [← hgeom2, show 1 - w b = w a by linarith]
    · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      let w : Fin Nv → ℝ := (1 - θ) • Pi.single a 1 + θ • Pi.single b 1
      have hw_a : w a = 1 - θ := by simp [w, Pi.single_eq_same, Pi.single_eq_of_ne hab]
      have hw_b : w b = θ := by simp [w, Pi.single_eq_same, Pi.single_eq_of_ne hab.symm]
      have hw_out : ∀ z : Fin Nv, z ∉ ({a, b} : Finset (Fin Nv)) → w z = 0 := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        simp [w, Pi.single_eq_of_ne hz.1, Pi.single_eq_of_ne hz.2]
      refine ⟨w, ⟨?_, ?_, hw_out⟩, ?_⟩
      · intro z
        by_cases ha : z = a
        · subst ha; linarith
        · by_cases hb : z = b
          · subst hb; linarith
          · rw [hw_out z (by simp [ha, hb])]
      · have hsub : ({a, b} : Finset (Fin Nv)) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hsub (fun x _ hx => hw_out x hx), Finset.sum_pair hab, hw_a, hw_b]
        ring
      · simp only [w, map_add, map_smul, hGeomSingle]

  let P6 : Fin 6 → ℝ × ℝ := fun r =>
    match r.val with
    | 0 => (-1, -1)
    | 1 => (0, -1)
    | 2 => (1, -1)
    | 3 => (1, 1)
    | 4 => (0, 1)
    | _ => (-1, 1)
  let lamCen : ℝ × ℝ → ℝ := fun uv => 1 - max (|uv.1|) (|uv.2|)
  let lamPerim : Fin 6 → ℝ × ℝ → ℝ := fun s uv =>
    let u := uv.1
    let v := uv.2
    match s.val with
    | 0 => max 0 (min (-u) ((-u - v) / 2))
    | 1 => max 0 (-v - |u|)
    | 2 => max 0 (min u ((u - v) / 2))
    | 3 => max 0 (min u ((u + v) / 2))
    | 4 => max 0 (v - |u|)
    | _ => max 0 (min (-u) ((-u + v) / 2))

  have hLambdaRecover : ∀ (r : Fin 6) {α β γ : ℝ} (uv : ℝ × ℝ),
      0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      uv = β • P6 r + γ • P6 (fc1bwNext6 r) →
      (uv.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ uv.2 ∈ Set.Icc (-1 : ℝ) 1) ∧
      lamCen uv = α ∧
      ∀ s : Fin 6, lamPerim s uv =
        if s = r then β else if s = fc1bwNext6 r then γ else 0 := by
    intro r α β γ ⟨u, v⟩ hα hβ hγ hsum huv
    have hu_raw := congrArg Prod.fst huv
    have hv_raw := congrArg Prod.snd huv
    fin_cases r
    · have hu : u = -β := by
        have h' : u = β * (-1) + γ * 0 := by
          simpa only [P6, fc1bwNext6, Prod.fst_add, Prod.smul_fst, smul_eq_mul] using hu_raw
        linarith
      have hv : v = -β - γ := by
        have h' : v = β * (-1) + γ * (-1) := by
          simpa only [P6, fc1bwNext6, Prod.snd_add, Prod.smul_snd, smul_eq_mul] using hv_raw
        linarith
      have habs_u : |u| = β := by rw [hu, abs_of_nonpos (by linarith)]; ring
      have habs_v : |v| = β + γ := by rw [hv, abs_of_nonpos (by linarith)]; ring
      refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_, ?_⟩
      · dsimp only [lamCen]; rw [habs_u, habs_v, max_eq_right (by linarith)]; linarith
      · intro s; fin_cases s <;> dsimp only [lamPerim, fc1bwNext6]
        · simp only [↓reduceIte]
          rw [min_eq_left (by linarith), max_eq_right (by linarith)]; linarith
        · simp only [show (⟨1, by decide⟩ : Fin 6) ≠ ⟨0, by decide⟩ by decide, ↓reduceIte]
          rw [habs_u, max_eq_right (by linarith)]; linarith
        · simp only [show (⟨2, by decide⟩ : Fin 6) ≠ ⟨0, by decide⟩ by decide,
            show (⟨2, by decide⟩ : Fin 6) ≠ ⟨1, by decide⟩ by decide, ↓reduceIte]
          exact max_eq_left (le_trans (min_le_left _ _) (by linarith))
        · simp only [show (⟨3, by decide⟩ : Fin 6) ≠ ⟨0, by decide⟩ by decide,
            show (⟨3, by decide⟩ : Fin 6) ≠ ⟨1, by decide⟩ by decide, ↓reduceIte]
          exact max_eq_left (le_trans (min_le_left _ _) (by linarith))
        · simp only [show (⟨4, by decide⟩ : Fin 6) ≠ ⟨0, by decide⟩ by decide,
            show (⟨4, by decide⟩ : Fin 6) ≠ ⟨1, by decide⟩ by decide, ↓reduceIte]
          rw [habs_u]; exact max_eq_left (by linarith)
        · simp only [show (⟨5, by decide⟩ : Fin 6) ≠ ⟨0, by decide⟩ by decide,
            show (⟨5, by decide⟩ : Fin 6) ≠ ⟨1, by decide⟩ by decide, ↓reduceIte]
          exact max_eq_left (le_trans (min_le_right _ _) (by linarith))
    · have hu : u = γ := by
        have h' : u = β * 0 + γ * 1 := by
          simpa only [P6, fc1bwNext6, Prod.fst_add, Prod.smul_fst, smul_eq_mul] using hu_raw
        linarith
      have hv : v = -β - γ := by
        have h' : v = β * (-1) + γ * (-1) := by
          simpa only [P6, fc1bwNext6, Prod.snd_add, Prod.smul_snd, smul_eq_mul] using hv_raw
        linarith
      have habs_u : |u| = γ := by rw [hu, abs_of_nonneg hγ]
      have habs_v : |v| = β + γ := by rw [hv, abs_of_nonpos (by linarith)]; ring
      refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_, ?_⟩
      · dsimp only [lamCen]; rw [habs_u, habs_v, max_eq_right (by linarith)]; linarith
      · intro s; fin_cases s <;> dsimp only [lamPerim, fc1bwNext6]
        · simp only [show (⟨0, by decide⟩ : Fin 6) ≠ ⟨1, by decide⟩ by decide,
            show (⟨0, by decide⟩ : Fin 6) ≠ ⟨2, by decide⟩ by decide, ↓reduceIte]
          exact max_eq_left (le_trans (min_le_left _ _) (by linarith))
        · simp only [↓reduceIte]
          rw [habs_u, max_eq_right (by linarith)]; linarith
        · simp only [show (⟨2, by decide⟩ : Fin 6) ≠ ⟨1, by decide⟩ by decide, ↓reduceIte]
          rw [min_eq_left (by linarith), max_eq_right (by linarith)]; linarith
        · simp only [show (⟨3, by decide⟩ : Fin 6) ≠ ⟨1, by decide⟩ by decide,
            show (⟨3, by decide⟩ : Fin 6) ≠ ⟨2, by decide⟩ by decide, ↓reduceIte]
          exact max_eq_left (le_trans (min_le_right _ _) (by linarith))
        · simp only [show (⟨4, by decide⟩ : Fin 6) ≠ ⟨1, by decide⟩ by decide,
            show (⟨4, by decide⟩ : Fin 6) ≠ ⟨2, by decide⟩ by decide, ↓reduceIte]
          rw [habs_u]; exact max_eq_left (by linarith)
        · simp only [show (⟨5, by decide⟩ : Fin 6) ≠ ⟨1, by decide⟩ by decide,
            show (⟨5, by decide⟩ : Fin 6) ≠ ⟨2, by decide⟩ by decide, ↓reduceIte]
          exact max_eq_left (le_trans (min_le_left _ _) (by linarith))
    · have hu : u = β + γ := by
        have h' : u = β * 1 + γ * 1 := by
          simpa only [P6, fc1bwNext6, Prod.fst_add, Prod.smul_fst, smul_eq_mul] using hu_raw
        linarith
      have hv : v = -β + γ := by
        have h' : v = β * (-1) + γ * 1 := by
          simpa only [P6, fc1bwNext6, Prod.snd_add, Prod.smul_snd, smul_eq_mul] using hv_raw
        linarith
      have habs_u : |u| = β + γ := by rw [hu, abs_of_nonneg (by linarith)]
      have habs_v_le : |v| ≤ β + γ := abs_le.mpr ⟨by linarith, by linarith⟩
      refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_, ?_⟩
      · dsimp only [lamCen]; rw [habs_u, max_eq_left habs_v_le]; linarith
      · intro s; fin_cases s <;> dsimp only [lamPerim, fc1bwNext6]
        · simp only [show (⟨0, by decide⟩ : Fin 6) ≠ ⟨2, by decide⟩ by decide,
            show (⟨0, by decide⟩ : Fin 6) ≠ ⟨3, by decide⟩ by decide, ↓reduceIte]
          exact max_eq_left (le_trans (min_le_left _ _) (by linarith))
        · simp only [show (⟨1, by decide⟩ : Fin 6) ≠ ⟨2, by decide⟩ by decide,
            show (⟨1, by decide⟩ : Fin 6) ≠ ⟨3, by decide⟩ by decide, ↓reduceIte]
          rw [habs_u]; exact max_eq_left (by linarith)
        · simp only [↓reduceIte]
          rw [min_eq_right (by linarith), max_eq_right (by linarith)]; linarith
        · simp only [show (⟨3, by decide⟩ : Fin 6) ≠ ⟨2, by decide⟩ by decide, ↓reduceIte]
          rw [min_eq_right (by linarith), max_eq_right (by linarith)]; linarith
        · simp only [show (⟨4, by decide⟩ : Fin 6) ≠ ⟨2, by decide⟩ by decide,
            show (⟨4, by decide⟩ : Fin 6) ≠ ⟨3, by decide⟩ by decide, ↓reduceIte]
          rw [habs_u]; exact max_eq_left (by linarith)
        · simp only [show (⟨5, by decide⟩ : Fin 6) ≠ ⟨2, by decide⟩ by decide,
            show (⟨5, by decide⟩ : Fin 6) ≠ ⟨3, by decide⟩ by decide, ↓reduceIte]
          exact max_eq_left (le_trans (min_le_left _ _) (by linarith))
    · have hu : u = β := by
        have h' : u = β * 1 + γ * 0 := by
          simpa only [P6, fc1bwNext6, Prod.fst_add, Prod.smul_fst, smul_eq_mul] using hu_raw
        linarith
      have hv : v = β + γ := by
        have h' : v = β * 1 + γ * 1 := by
          simpa only [P6, fc1bwNext6, Prod.snd_add, Prod.smul_snd, smul_eq_mul] using hv_raw
        linarith
      have habs_u : |u| = β := by rw [hu, abs_of_nonneg hβ]
      have habs_v : |v| = β + γ := by rw [hv, abs_of_nonneg (by linarith)]
      refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_, ?_⟩
      · dsimp only [lamCen]; rw [habs_u, habs_v, max_eq_right (by linarith)]; linarith
      · intro s; fin_cases s <;> dsimp only [lamPerim, fc1bwNext6]
        · simp only [show (⟨0, by decide⟩ : Fin 6) ≠ ⟨3, by decide⟩ by decide,
            show (⟨0, by decide⟩ : Fin 6) ≠ ⟨4, by decide⟩ by decide, ↓reduceIte]
          exact max_eq_left (le_trans (min_le_left _ _) (by linarith))
        · simp only [show (⟨1, by decide⟩ : Fin 6) ≠ ⟨3, by decide⟩ by decide,
            show (⟨1, by decide⟩ : Fin 6) ≠ ⟨4, by decide⟩ by decide, ↓reduceIte]
          rw [habs_u]; exact max_eq_left (by linarith)
        · simp only [show (⟨2, by decide⟩ : Fin 6) ≠ ⟨3, by decide⟩ by decide,
            show (⟨2, by decide⟩ : Fin 6) ≠ ⟨4, by decide⟩ by decide, ↓reduceIte]
          exact max_eq_left (le_trans (min_le_right _ _) (by linarith))
        · simp only [↓reduceIte]
          rw [min_eq_left (by linarith), max_eq_right (by linarith)]; linarith
        · simp only [show (⟨4, by decide⟩ : Fin 6) ≠ ⟨3, by decide⟩ by decide, ↓reduceIte]
          rw [habs_u, max_eq_right (by linarith)]; linarith
        · simp only [show (⟨5, by decide⟩ : Fin 6) ≠ ⟨3, by decide⟩ by decide,
            show (⟨5, by decide⟩ : Fin 6) ≠ ⟨4, by decide⟩ by decide, ↓reduceIte]
          exact max_eq_left (le_trans (min_le_left _ _) (by linarith))
    · have hu : u = -γ := by
        have h' : u = β * 0 + γ * (-1) := by
          simpa only [P6, fc1bwNext6, Prod.fst_add, Prod.smul_fst, smul_eq_mul] using hu_raw
        linarith
      have hv : v = β + γ := by
        have h' : v = β * 1 + γ * 1 := by
          simpa only [P6, fc1bwNext6, Prod.snd_add, Prod.smul_snd, smul_eq_mul] using hv_raw
        linarith
      have habs_u : |u| = γ := by rw [hu, abs_of_nonpos (by linarith)]; ring
      have habs_v : |v| = β + γ := by rw [hv, abs_of_nonneg (by linarith)]
      refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_, ?_⟩
      · dsimp only [lamCen]; rw [habs_u, habs_v, max_eq_right (by linarith)]; linarith
      · intro s; fin_cases s <;> dsimp only [lamPerim, fc1bwNext6]
        · simp only [show (⟨0, by decide⟩ : Fin 6) ≠ ⟨4, by decide⟩ by decide,
            show (⟨0, by decide⟩ : Fin 6) ≠ ⟨5, by decide⟩ by decide, ↓reduceIte]
          exact max_eq_left (le_trans (min_le_right _ _) (by linarith))
        · simp only [show (⟨1, by decide⟩ : Fin 6) ≠ ⟨4, by decide⟩ by decide,
            show (⟨1, by decide⟩ : Fin 6) ≠ ⟨5, by decide⟩ by decide, ↓reduceIte]
          rw [habs_u]; exact max_eq_left (by linarith)
        · simp only [show (⟨2, by decide⟩ : Fin 6) ≠ ⟨4, by decide⟩ by decide,
            show (⟨2, by decide⟩ : Fin 6) ≠ ⟨5, by decide⟩ by decide, ↓reduceIte]
          exact max_eq_left (le_trans (min_le_left _ _) (by linarith))
        · simp only [show (⟨3, by decide⟩ : Fin 6) ≠ ⟨4, by decide⟩ by decide,
            show (⟨3, by decide⟩ : Fin 6) ≠ ⟨5, by decide⟩ by decide, ↓reduceIte]
          exact max_eq_left (le_trans (min_le_left _ _) (by linarith))
        · simp only [↓reduceIte]
          rw [habs_u, max_eq_right (by linarith)]; linarith
        · simp only [show (⟨5, by decide⟩ : Fin 6) ≠ ⟨4, by decide⟩ by decide, ↓reduceIte]
          rw [min_eq_left (by linarith), max_eq_right (by linarith)]; linarith
    · have hu : u = -β - γ := by
        have h' : u = β * (-1) + γ * (-1) := by
          simpa only [P6, fc1bwNext6, Prod.fst_add, Prod.smul_fst, smul_eq_mul] using hu_raw
        linarith
      have hv : v = β - γ := by
        have h' : v = β * 1 + γ * (-1) := by
          simpa only [P6, fc1bwNext6, Prod.snd_add, Prod.smul_snd, smul_eq_mul] using hv_raw
        linarith
      have habs_u : |u| = β + γ := by rw [hu, abs_of_nonpos (by linarith)]; ring
      have habs_v_le : |v| ≤ β + γ := abs_le.mpr ⟨by linarith, by linarith⟩
      refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_, ?_⟩
      · dsimp only [lamCen]; rw [habs_u, max_eq_left habs_v_le]; linarith
      · intro s; fin_cases s <;> dsimp only [lamPerim, fc1bwNext6]
        · simp only [show (⟨0, by decide⟩ : Fin 6) ≠ ⟨5, by decide⟩ by decide, ↓reduceIte]
          rw [min_eq_right (by linarith), max_eq_right (by linarith)]; linarith
        · simp only [show (⟨1, by decide⟩ : Fin 6) ≠ ⟨5, by decide⟩ by decide,
            show (⟨1, by decide⟩ : Fin 6) ≠ ⟨0, by decide⟩ by decide, ↓reduceIte]
          rw [habs_u]; exact max_eq_left (by linarith)
        · simp only [show (⟨2, by decide⟩ : Fin 6) ≠ ⟨5, by decide⟩ by decide,
            show (⟨2, by decide⟩ : Fin 6) ≠ ⟨0, by decide⟩ by decide, ↓reduceIte]
          exact max_eq_left (le_trans (min_le_left _ _) (by linarith))
        · simp only [show (⟨3, by decide⟩ : Fin 6) ≠ ⟨5, by decide⟩ by decide,
            show (⟨3, by decide⟩ : Fin 6) ≠ ⟨0, by decide⟩ by decide, ↓reduceIte]
          exact max_eq_left (le_trans (min_le_left _ _) (by linarith))
        · simp only [show (⟨4, by decide⟩ : Fin 6) ≠ ⟨5, by decide⟩ by decide,
            show (⟨4, by decide⟩ : Fin 6) ≠ ⟨0, by decide⟩ by decide, ↓reduceIte]
          rw [habs_u]; exact max_eq_left (by linarith)
        · simp only [↓reduceIte]
          rw [min_eq_right (by linarith), max_eq_right (by linarith)]; linarith

  let locCoord : (Fin M × Fin M) → ℝ × ℝ → ℝ × ℝ := fun c q =>
    let pc := fc1bwVertPos N (fc1bwCenVert M c)
    (2 * (N : ℝ) * (q.1 - pc.1), 2 * (N : ℝ) * (q.2 - pc.2))

  have hLocCoordInj : ∀ (c : Fin M × Fin M) {q₁ q₂ : ℝ × ℝ},
      locCoord c q₁ = locCoord c q₂ → q₁ = q₂ := by
    intro c q₁ q₂ hEq
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg Prod.snd hEq
    dsimp only [locCoord] at h1 h2
    ext
    · linarith [(mul_right_inj' h2N_ne).mp h1]
    · linarith [(mul_right_inj' h2N_ne).mp h2]

  have hLocCoordAff3 : ∀ (c : Fin M × Fin M) {q₀ q₁ q₂ : ℝ × ℝ} {α β γ : ℝ},
      α + β + γ = 1 →
      locCoord c (α • q₀ + β • q₁ + γ • q₂) =
        α • locCoord c q₀ + β • locCoord c q₁ + γ • locCoord c q₂ := by
    intro c q₀ q₁ q₂ α β γ hsum
    ext <;> simp only [locCoord, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · calc 2 * (N : ℝ) * (α * q₀.1 + β * q₁.1 + γ * q₂.1 - (fc1bwVertPos N (fc1bwCenVert M c)).1)
          = 2 * (N : ℝ) * (α * q₀.1 + β * q₁.1 + γ * q₂.1 -
              (α + β + γ) * (fc1bwVertPos N (fc1bwCenVert M c)).1) := by rw [hsum, one_mul]
        _ = _ := by ring
    · calc 2 * (N : ℝ) * (α * q₀.2 + β * q₁.2 + γ * q₂.2 - (fc1bwVertPos N (fc1bwCenVert M c)).2)
          = 2 * (N : ℝ) * (α * q₀.2 + β * q₁.2 + γ * q₂.2 -
              (α + β + γ) * (fc1bwVertPos N (fc1bwCenVert M c)).2) := by rw [hsum, one_mul]
        _ = _ := by ring

  have hLocCoordCen : ∀ c : Fin M × Fin M,
      locCoord c (fc1bwVertPos N (fc1bwCenVert M c)) = (0 : ℝ × ℝ) := by
    intro c; ext <;> simp [locCoord]

  have hLocCoordPerim : ∀ (c : Fin M × Fin M) (r : Fin 6),
      locCoord c (fc1bwVertPos N (fc1bwPerimVert M c r)) = P6 r := by
    intro c r
    have hi := c.1.isLt
    have hj := c.2.isLt
    have hcen : fc1bwVertPos N (fc1bwCenVert M c) =
        (coord1D ((2 * c.1.val + c.2.val % 2 + 1 : ℕ) : ℝ),
         coord1D ((2 * c.2.val + 1 : ℕ) : ℝ)) := by
      unfold fc1bwCenVert
      exact hMkVertPos _ _ (by omega) (by omega)
    dsimp only [locCoord]
    rw [hcen]
    fin_cases r <;> simp only [fc1bwPerimVert, P6] <;>
      rw [hMkVertPos _ _ (by omega) (by omega)] <;>
      ext <;> dsimp only [coord1D] <;> push_cast <;> field_simp <;> ring

  have hBoxIffLoc : ∀ (c : Fin M × Fin M) (q : ℝ × ℝ),
      q ∈ fc1bwBox N c ↔
        (locCoord c q).1 ∈ Set.Icc (-1 : ℝ) 1 ∧ (locCoord c q).2 ∈ Set.Icc (-1 : ℝ) 1 := by
    intro c q
    have hi := c.1.isLt
    have hj := c.2.isLt
    have hcen : fc1bwVertPos N (fc1bwCenVert M c) =
        (coord1D ((2 * c.1.val + c.2.val % 2 + 1 : ℕ) : ℝ),
         coord1D ((2 * c.2.val + 1 : ℕ) : ℝ)) := by
      unfold fc1bwCenVert
      exact hMkVertPos _ _ (by omega) (by omega)
    rw [hBoxEq c]
    dsimp only [locCoord, Set.mem_prod, Set.mem_Icc]
    rw [hcen]
    let hx0 : ℝ := ((2 * c.1.val + c.2.val % 2 : ℕ) : ℝ)
    let hy0 : ℝ := ((2 * c.2.val : ℕ) : ℝ)
    have hcx_lo : 2 * (N : ℝ) * (coord1D hx0 - coord1D (hx0 + 1)) = -1 := by
      dsimp only [coord1D]; field_simp; ring
    have hcx_hi : 2 * (N : ℝ) * (coord1D (hx0 + 2) - coord1D (hx0 + 1)) = 1 := by
      dsimp only [coord1D]; field_simp; ring
    have hcy_lo : 2 * (N : ℝ) * (coord1D hy0 - coord1D (hy0 + 1)) = -1 := by
      dsimp only [coord1D]; field_simp; ring
    have hcy_hi : 2 * (N : ℝ) * (coord1D (hy0 + 2) - coord1D (hy0 + 1)) = 1 := by
      dsimp only [coord1D]; field_simp; ring
    have hx_cast1 : ((2 * c.1.val + c.2.val % 2 + 1 : ℕ) : ℝ) = hx0 + 1 := by
      dsimp only [hx0]; push_cast; rfl
    have hx_cast2 : ((2 * c.1.val + c.2.val % 2 + 2 : ℕ) : ℝ) = hx0 + 2 := by
      dsimp only [hx0]; push_cast; rfl
    have hy_cast1 : ((2 * c.2.val + 1 : ℕ) : ℝ) = hy0 + 1 := by
      dsimp only [hy0]; push_cast; rfl
    have hy_cast2 : ((2 * c.2.val + 2 : ℕ) : ℝ) = hy0 + 2 := by
      dsimp only [hy0]; push_cast; rfl
    rw [hx_cast1, hx_cast2, hy_cast1, hy_cast2]
    dsimp only
    have hiff_x1 : coord1D hx0 ≤ q.1 ↔ -1 ≤ 2 * (N : ℝ) * (q.1 - coord1D (hx0 + 1)) := by
      constructor <;> intro h
      · linarith [mul_le_mul_of_nonneg_left (show coord1D hx0 - coord1D (hx0 + 1) ≤ q.1 - coord1D (hx0 + 1) by linarith) (le_of_lt h2N_pos)]
      · have h' : 2 * (N : ℝ) * (coord1D hx0 - coord1D (hx0 + 1)) ≤ 2 * (N : ℝ) * (q.1 - coord1D (hx0 + 1)) := by linarith
        linarith [(mul_le_mul_iff_of_pos_left h2N_pos).mp h']
    have hiff_x2 : q.1 ≤ coord1D (hx0 + 2) ↔ 2 * (N : ℝ) * (q.1 - coord1D (hx0 + 1)) ≤ 1 := by
      constructor <;> intro h
      · linarith [mul_le_mul_of_nonneg_left (show q.1 - coord1D (hx0 + 1) ≤ coord1D (hx0 + 2) - coord1D (hx0 + 1) by linarith) (le_of_lt h2N_pos)]
      · have h' : 2 * (N : ℝ) * (q.1 - coord1D (hx0 + 1)) ≤ 2 * (N : ℝ) * (coord1D (hx0 + 2) - coord1D (hx0 + 1)) := by linarith
        linarith [(mul_le_mul_iff_of_pos_left h2N_pos).mp h']
    have hiff_y1 : coord1D hy0 ≤ q.2 ↔ -1 ≤ 2 * (N : ℝ) * (q.2 - coord1D (hy0 + 1)) := by
      constructor <;> intro h
      · linarith [mul_le_mul_of_nonneg_left (show coord1D hy0 - coord1D (hy0 + 1) ≤ q.2 - coord1D (hy0 + 1) by linarith) (le_of_lt h2N_pos)]
      · have h' : 2 * (N : ℝ) * (coord1D hy0 - coord1D (hy0 + 1)) ≤ 2 * (N : ℝ) * (q.2 - coord1D (hy0 + 1)) := by linarith
        linarith [(mul_le_mul_iff_of_pos_left h2N_pos).mp h']
    have hiff_y2 : q.2 ≤ coord1D (hy0 + 2) ↔ 2 * (N : ℝ) * (q.2 - coord1D (hy0 + 1)) ≤ 1 := by
      constructor <;> intro h
      · linarith [mul_le_mul_of_nonneg_left (show q.2 - coord1D (hy0 + 1) ≤ coord1D (hy0 + 2) - coord1D (hy0 + 1) by linarith) (le_of_lt h2N_pos)]
      · have h' : 2 * (N : ℝ) * (q.2 - coord1D (hy0 + 1)) ≤ 2 * (N : ℝ) * (coord1D (hy0 + 2) - coord1D (hy0 + 1)) := by linarith
        linarith [(mul_le_mul_iff_of_pos_left h2N_pos).mp h']
    exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨⟨hiff_x1.mp h1, hiff_x2.mp h2⟩, ⟨hiff_y1.mp h3, hiff_y2.mp h4⟩⟩,
           fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨⟨hiff_x1.mpr h1, hiff_x2.mpr h2⟩, ⟨hiff_y1.mpr h3, hiff_y2.mpr h4⟩⟩⟩

  have hWeightFormula : ∀ (c : Fin M × Fin M) (r : Fin 6) {w : Fin Nv → ℝ},
      w ∈ simplexCarrier Nv (fc1bwBrickTri M c r) →
      let uv := locCoord c (fc1bwGeom N w)
      fc1bwGeom N w ∈ fc1bwBox N c ∧
      w (fc1bwCenVert M c) = lamCen uv ∧
      (∀ s : Fin 6, w (fc1bwPerimVert M c s) = lamPerim s uv) ∧
      (∀ z : Fin Nv, z ≠ fc1bwCenVert M c → (∀ s : Fin 6, z ≠ fc1bwPerimVert M c s) → w z = 0) := by
    intro c r w hw
    let vc := fc1bwCenVert M c
    let pr := fc1bwPerimVert M c r
    let pr1 := fc1bwPerimVert M c (fc1bwNext6 r)
    have h01 : vc ≠ pr := hCenNePerim c r
    have h02 : vc ≠ pr1 := hCenNePerim c (fc1bwNext6 r)
    have h12 : pr ≠ pr1 := fun hEq => hNext6Ne r (hPerimInj c hEq)
    obtain ⟨hα, hβ, hγ, hsum, hsupp, hgeom⟩ := hTriUnpack h01 h02 h12 hw
    have huv_eq : locCoord c (fc1bwGeom N w) = w pr • P6 r + w pr1 • P6 (fc1bwNext6 r) := by
      rw [hgeom, hLocCoordAff3 c hsum, hLocCoordCen c, hLocCoordPerim c r,
          hLocCoordPerim c (fc1bwNext6 r), smul_zero, zero_add]
    obtain ⟨huv_box, hcen_rec, hperim_rec⟩ :=
      hLambdaRecover r (locCoord c (fc1bwGeom N w)) hα hβ hγ hsum huv_eq
    dsimp only
    refine ⟨(hBoxIffLoc c (fc1bwGeom N w)).mpr huv_box, hcen_rec.symm, ?_, ?_⟩
    · intro s
      rw [hperim_rec s]
      by_cases hsr : s = r
      · subst hsr; simp only [↓reduceIte]; rfl
      · by_cases hsr1 : s = fc1bwNext6 r
        · subst hsr1; simp only [hsr, ↓reduceIte]; rfl
        · simp only [hsr, hsr1, ↓reduceIte]
          exact hsupp (fc1bwPerimVert M c s) (hCenNePerim c s).symm
            (fun h => hsr (hPerimInj c h)) (fun h => hsr1 (hPerimInj c h))
    · intro z hzc hzp
      exact hsupp z hzc (hzp r) (hzp (fc1bwNext6 r))

  
  have hNbrPerimSwap : ∀ c ∈ fc1bwIntCells M, ∀ r : Fin 6,
      let c' := fc1bwIntNbr M c r
      let s₀ := fc1bwOpp6 r
      fc1bwPerimVert M c' s₀ = fc1bwPerimVert M c (fc1bwNext6 r) ∧
      fc1bwPerimVert M c' (fc1bwNext6 s₀) = fc1bwPerimVert M c r := by
    intro c hc r
    set hx0 := 2 * c.1.val + c.2.val % 2
    set hy0 := 2 * c.2.val
    set c' := fc1bwIntNbr M c r
    set hx0' := 2 * c'.1.val + c'.2.val % 2
    set hy0' := 2 * c'.2.val
    have hOrig := hNbrOrigin c hc r
    change (match r.val with
      | 0 => hx0' + 1 = hx0 ∧ hy0' + 2 = hy0
      | 1 => hx0' = hx0 + 1 ∧ hy0' + 2 = hy0
      | 2 => hx0' = hx0 + 2 ∧ hy0' = hy0
      | 3 => hx0' = hx0 + 1 ∧ hy0' = hy0 + 2
      | 4 => hx0' + 1 = hx0 ∧ hy0' = hy0 + 2
      | _ => hx0' + 2 = hx0 ∧ hy0' = hy0) at hOrig
    have hi := c.1.isLt; have hj := c.2.isLt
    have hi' := c'.1.isLt; have hj' := c'.2.isLt
    have hhx : hx0 + 2 < 2 * M + 2 := by omega
    have hhy : hy0 + 2 < 2 * M + 1 := by omega
    have hhx' : hx0' + 2 < 2 * M + 2 := by omega
    have hhy' : hy0' + 2 < 2 * M + 1 := by omega
    fin_cases r
    · change hx0' + 1 = hx0 ∧ hy0' + 2 = hy0 at hOrig
      change fc1bwMkVert M (hx0' + 2) (hy0' + 2) = fc1bwMkVert M (hx0 + 1) hy0 ∧
             fc1bwMkVert M (hx0' + 1) (hy0' + 2) = fc1bwMkVert M hx0 hy0
      exact ⟨(hMkVertInj _ _ _ _ hhx' hhy' (by omega) (by omega)).mpr (by omega),
             (hMkVertInj _ _ _ _ (by omega) hhy' (by omega) (by omega)).mpr (by omega)⟩
    · change hx0' = hx0 + 1 ∧ hy0' + 2 = hy0 at hOrig
      change fc1bwMkVert M (hx0' + 1) (hy0' + 2) = fc1bwMkVert M (hx0 + 2) hy0 ∧
             fc1bwMkVert M hx0' (hy0' + 2) = fc1bwMkVert M (hx0 + 1) hy0
      exact ⟨(hMkVertInj _ _ _ _ (by omega) hhy' hhx (by omega)).mpr (by omega),
             (hMkVertInj _ _ _ _ (by omega) hhy' (by omega) (by omega)).mpr (by omega)⟩
    · change hx0' = hx0 + 2 ∧ hy0' = hy0 at hOrig
      change fc1bwMkVert M hx0' (hy0' + 2) = fc1bwMkVert M (hx0 + 2) (hy0 + 2) ∧
             fc1bwMkVert M hx0' hy0' = fc1bwMkVert M (hx0 + 2) hy0
      exact ⟨(hMkVertInj _ _ _ _ (by omega) hhy' hhx hhy).mpr (by omega),
             (hMkVertInj _ _ _ _ (by omega) (by omega) hhx (by omega)).mpr (by omega)⟩
    · change hx0' = hx0 + 1 ∧ hy0' = hy0 + 2 at hOrig
      change fc1bwMkVert M hx0' hy0' = fc1bwMkVert M (hx0 + 1) (hy0 + 2) ∧
             fc1bwMkVert M (hx0' + 1) hy0' = fc1bwMkVert M (hx0 + 2) (hy0 + 2)
      exact ⟨(hMkVertInj _ _ _ _ (by omega) (by omega) (by omega) hhy).mpr (by omega),
             (hMkVertInj _ _ _ _ (by omega) (by omega) hhx hhy).mpr (by omega)⟩
    · change hx0' + 1 = hx0 ∧ hy0' = hy0 + 2 at hOrig
      change fc1bwMkVert M (hx0' + 1) hy0' = fc1bwMkVert M hx0 (hy0 + 2) ∧
             fc1bwMkVert M (hx0' + 2) hy0' = fc1bwMkVert M (hx0 + 1) (hy0 + 2)
      exact ⟨(hMkVertInj _ _ _ _ (by omega) (by omega) (by omega) hhy).mpr (by omega),
             (hMkVertInj _ _ _ _ hhx' (by omega) (by omega) hhy).mpr (by omega)⟩
    · change hx0' + 2 = hx0 ∧ hy0' = hy0 at hOrig
      change fc1bwMkVert M (hx0' + 2) hy0' = fc1bwMkVert M hx0 hy0 ∧
             fc1bwMkVert M (hx0' + 2) (hy0' + 2) = fc1bwMkVert M hx0 (hy0 + 2)
      exact ⟨(hMkVertInj _ _ _ _ hhx' (by omega) (by omega) (by omega)).mpr (by omega),
             (hMkVertInj _ _ _ _ hhx' hhy' (by omega) hhy).mpr (by omega)⟩

  have h13 : ∀ S : Finset (Fin M × Fin M), S ⊆ fc1bwIntCells M →
      Set.InjOn (fc1bwGeom N) (surf2Carrier Nv (fc1bwTris M S)) ∧
      fc1bwGeom N '' surf2Carrier Nv (fc1bwTris M S) = (⋃ c ∈ S, fc1bwBox N c) ∧
      ((∀ e : Finset (Fin Nv),
          e ∈ surf2BdryEdges Nv (fc1bwTris M S) ↔
            ∃ c ∈ S, ∃ r : Fin 6, fc1bwIntNbr M c r ∉ S ∧ e = fc1bwPerimEdge M c r) →
        fc1bwGeom N '' surf2BdryCarrier Nv (fc1bwTris M S) =
          ⋃ c ∈ S, ⋃ r ∈ (Finset.univ : Finset (Fin 6)).filter (fun r => fc1bwIntNbr M c r ∉ S),
            (fc1bwBox N c ∩ fc1bwBox N (fc1bwIntNbr M c r))) := by
    intro S hS_int
    have hCarrierImg : fc1bwGeom N '' surf2Carrier Nv (fc1bwTris M S) = (⋃ c ∈ S, fc1bwBox N c) := by
      apply Set.Subset.antisymm
      · rintro p ⟨w, ⟨f, hf_mem, hw_f⟩, rfl⟩
        rcases (hTrisMem S f).mp hf_mem with ⟨c, hcS, r, rfl⟩
        exact Set.mem_iUnion₂.mpr ⟨c, hcS, (hWeightFormula c r hw_f).1⟩
      · intro q hq
        rcases Set.mem_iUnion₂.mp hq with ⟨c, hcS, hq_box⟩
        obtain ⟨⟨hu_lo, hu_hi⟩, ⟨hv_lo, hv_hi⟩⟩ := (hBoxIffLoc c q).mp hq_box
        let u := (locCoord c q).1
        let v := (locCoord c q).2
        change -1 ≤ u at hu_lo; change u ≤ 1 at hu_hi
        change -1 ≤ v at hv_lo; change v ≤ 1 at hv_hi
        have hSectorExist : ∃ (r : Fin 6) (α β γ : ℝ),
            0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
            β • P6 r + γ • P6 (fc1bwNext6 r) = (u, v) := by
          by_cases hu0 : 0 ≤ u
          · by_cases hvu_neg : v ≤ -u
            · refine ⟨⟨1, by decide⟩, 1 + v, -v - u, u, by linarith, by linarith, hu0, by ring, ?_⟩
              ext <;> simp only [P6, fc1bwNext6, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
            · by_cases hvu_pos : v ≤ u
              · refine ⟨⟨2, by decide⟩, 1 - u, (u - v) / 2, (u + v) / 2,
                  by linarith, by linarith, by linarith, by ring, ?_⟩
                ext <;> simp only [P6, fc1bwNext6, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
              · refine ⟨⟨3, by decide⟩, 1 - v, u, v - u,
                  by linarith, hu0, by linarith, by ring, ?_⟩
                ext <;> simp only [P6, fc1bwNext6, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
          · by_cases hvu_pos : v ≤ u
            · refine ⟨⟨0, by decide⟩, 1 + v, -u, u - v,
                by linarith, by linarith, by linarith, by ring, ?_⟩
              ext <;> simp only [P6, fc1bwNext6, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
            · by_cases hvu_neg : v ≤ -u
              · refine ⟨⟨5, by decide⟩, 1 + u, (-u + v) / 2, (-u - v) / 2,
                  by linarith, by linarith, by linarith, by ring, ?_⟩
                ext <;> simp only [P6, fc1bwNext6, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
              · refine ⟨⟨4, by decide⟩, 1 - v, v + u, -u,
                  by linarith, by linarith, by linarith, by ring, ?_⟩
                ext <;> simp only [P6, fc1bwNext6, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
        obtain ⟨r, α, β, γ, hα, hβ, hγ, hsum, hP_eq⟩ := hSectorExist
        have h01 : fc1bwCenVert M c ≠ fc1bwPerimVert M c r := hCenNePerim c r
        have h02 : fc1bwCenVert M c ≠ fc1bwPerimVert M c (fc1bwNext6 r) := hCenNePerim c (fc1bwNext6 r)
        have h12 : fc1bwPerimVert M c r ≠ fc1bwPerimVert M c (fc1bwNext6 r) :=
          fun hEq => hNext6Ne r (hPerimInj c hEq)
        obtain ⟨hw_carr, hgeom_w⟩ := hTriBuild h01 h02 h12 hα hβ hγ hsum
        let w : Fin Nv → ℝ :=
          α • Pi.single (fc1bwCenVert M c) 1 +
          β • Pi.single (fc1bwPerimVert M c r) 1 +
          γ • Pi.single (fc1bwPerimVert M c (fc1bwNext6 r)) 1
        refine ⟨w, ⟨fc1bwBrickTri M c r, (hTrisMem S _).mpr ⟨c, hcS, r, rfl⟩, hw_carr⟩, ?_⟩
        apply hLocCoordInj c
        rw [hgeom_w, hLocCoordAff3 c hsum, hLocCoordCen c, hLocCoordPerim c r,
            hLocCoordPerim c (fc1bwNext6 r), smul_zero, zero_add, hP_eq]

    have hInjOn : Set.InjOn (fc1bwGeom N) (surf2Carrier Nv (fc1bwTris M S)) := by
      rintro w₁ ⟨f₁, hf₁, hw₁⟩ w₂ ⟨f₂, hf₂, hw₂⟩ hGeomEq
      rcases (hTrisMem S f₁).mp hf₁ with ⟨c₁, hc₁S, r₁, rfl⟩
      rcases (hTrisMem S f₂).mp hf₂ with ⟨c₂, hc₂S, r₂, rfl⟩
      obtain ⟨hq_box₁, hw₁_cen, hw₁_perim, hw₁_out⟩ := hWeightFormula c₁ r₁ hw₁
      obtain ⟨hq_box₂, hw₂_cen, hw₂_perim, hw₂_out⟩ := hWeightFormula c₂ r₂ hw₂
      by_cases hc_eq : c₁ = c₂
      · subst hc_eq
        funext z
        by_cases hzc : z = fc1bwCenVert M c₁
        · subst hzc; rw [hw₁_cen, hw₂_cen, hGeomEq]
        · by_cases hzp : ∃ s : Fin 6, z = fc1bwPerimVert M c₁ s
          · rcases hzp with ⟨s, rfl⟩; rw [hw₁_perim s, hw₂_perim s, hGeomEq]
          · push_neg at hzp; rw [hw₁_out z hzc hzp, hw₂_out z hzc hzp]
      · have hq_inter : fc1bwGeom N w₁ ∈ fc1bwBox N c₁ ∩ fc1bwBox N c₂ :=
          ⟨hq_box₁, hGeomEq.symm ▸ hq_box₂⟩
        obtain ⟨r₀, hAdjAt⟩ := (h10 c₁ c₂ hc_eq).mp ⟨_, hq_inter⟩
        have hc₂_eq_nbr : c₂ = fc1bwIntNbr M c₁ r₀ := by
          unfold fc1bwAdjAt at hAdjAt
          unfold fc1bwIntNbr
          have hi2 := c₂.1.isLt
          have hj2 := c₂.2.isLt
          rw [dif_pos (by omega)]
          exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
        let a := fc1bwPerimVert M c₁ r₀
        let b := fc1bwPerimVert M c₁ (fc1bwNext6 r₀)
        have hq_seg : fc1bwGeom N w₁ ∈ segment ℝ (fc1bwVertPos N a) (fc1bwVertPos N b) := by
          rw [← h11 c₁ (hS_int hc₁S) r₀, ← hc₂_eq_nbr]
          exact hq_inter
        rw [segment_eq_image] at hq_seg
        rcases hq_seg with ⟨t, ⟨ht0, ht1⟩, hq_eq⟩
        have ht1_nn : 0 ≤ 1 - t := by linarith
        have hsum_t : (0 : ℝ) + (1 - t) + t = 1 := by ring
        have hloc₁ : locCoord c₁ (fc1bwGeom N w₁) =
            (1 - t) • P6 r₀ + t • P6 (fc1bwNext6 r₀) := by
          rw [← hq_eq]
          calc locCoord c₁ ((1 - t) • fc1bwVertPos N a + t • fc1bwVertPos N b)
              = locCoord c₁ ((0 : ℝ) • fc1bwVertPos N (fc1bwCenVert M c₁) +
                  (1 - t) • fc1bwVertPos N a + t • fc1bwVertPos N b) := by simp
            _ = (1 - t) • P6 r₀ + t • P6 (fc1bwNext6 r₀) := by
                rw [hLocCoordAff3 c₁ hsum_t, hLocCoordCen c₁,
                    hLocCoordPerim c₁ r₀, hLocCoordPerim c₁ (fc1bwNext6 r₀), smul_zero, zero_add]
        obtain ⟨_, hcen_t1, hperim_t1⟩ :=
          hLambdaRecover r₀ (locCoord c₁ (fc1bwGeom N w₁)) le_rfl ht1_nn ht0 hsum_t hloc₁
        have hw₁_all : ∀ z : Fin Nv, w₁ z = if z = a then 1 - t else if z = b then t else 0 := by
          intro z
          by_cases hza : z = a
          · subst hza; simp only [↓reduceIte]; rw [hw₁_perim r₀, hperim_t1 r₀]; simp
          · by_cases hzb : z = b
            · subst hzb; simp only [hza, ↓reduceIte]
              rw [hw₁_perim (fc1bwNext6 r₀), hperim_t1 (fc1bwNext6 r₀)]
              simp [(hNext6Ne r₀).symm]
            · simp only [hza, hzb, ↓reduceIte]
              by_cases hzc : z = fc1bwCenVert M c₁
              · subst hzc; rw [hw₁_cen, hcen_t1]
              · by_cases hzp : ∃ s : Fin 6, z = fc1bwPerimVert M c₁ s
                · rcases hzp with ⟨s, rfl⟩
                  have hsr0 : s ≠ r₀ := fun h => hza (congrArg _ h)
                  have hsr1 : s ≠ fc1bwNext6 r₀ := fun h => hzb (congrArg _ h)
                  rw [hw₁_perim s, hperim_t1 s]
                  simp [hsr0, hsr1]
                · push_neg at hzp; exact hw₁_out z hzc hzp
        let s₀ := fc1bwOpp6 r₀
        obtain ⟨hp_s0, hp_s01⟩ := hNbrPerimSwap c₁ (hS_int hc₁S) r₀
        rw [← hc₂_eq_nbr] at hp_s0 hp_s01
        change fc1bwPerimVert M c₂ s₀ = b at hp_s0
        change fc1bwPerimVert M c₂ (fc1bwNext6 s₀) = a at hp_s01
        have hsum_t' : (0 : ℝ) + t + (1 - t) = 1 := by ring
        have hloc₂ : locCoord c₂ (fc1bwGeom N w₂) =
            t • P6 s₀ + (1 - t) • P6 (fc1bwNext6 s₀) := by
          rw [← hGeomEq, ← hq_eq]
          calc locCoord c₂ ((1 - t) • fc1bwVertPos N a + t • fc1bwVertPos N b)
              = locCoord c₂ ((0 : ℝ) • fc1bwVertPos N (fc1bwCenVert M c₂) +
                  t • fc1bwVertPos N (fc1bwPerimVert M c₂ s₀) +
                  (1 - t) • fc1bwVertPos N (fc1bwPerimVert M c₂ (fc1bwNext6 s₀))) := by
                rw [hp_s0, hp_s01, zero_smul, zero_add, add_comm]
            _ = t • P6 s₀ + (1 - t) • P6 (fc1bwNext6 s₀) := by
                rw [hLocCoordAff3 c₂ hsum_t', hLocCoordCen c₂,
                    hLocCoordPerim c₂ s₀, hLocCoordPerim c₂ (fc1bwNext6 s₀), smul_zero, zero_add]
        obtain ⟨_, hcen_t2, hperim_t2⟩ :=
          hLambdaRecover s₀ (locCoord c₂ (fc1bwGeom N w₂)) le_rfl ht0 ht1_nn hsum_t' hloc₂
        have hw₂_all : ∀ z : Fin Nv, w₂ z = if z = a then 1 - t else if z = b then t else 0 := by
          intro z
          by_cases hza : z = a
          · subst hza; simp only [↓reduceIte]
            rw [← hp_s01, hw₂_perim (fc1bwNext6 s₀), hperim_t2 (fc1bwNext6 s₀)]
            simp [(hNext6Ne s₀).symm]
          · by_cases hzb : z = b
            · subst hzb; simp only [hza, ↓reduceIte]
              rw [← hp_s0, hw₂_perim s₀, hperim_t2 s₀]; simp
            · simp only [hza, hzb, ↓reduceIte]
              by_cases hzc : z = fc1bwCenVert M c₂
              · subst hzc; rw [hw₂_cen, hcen_t2]
              · by_cases hzp : ∃ s : Fin 6, z = fc1bwPerimVert M c₂ s
                · rcases hzp with ⟨s, rfl⟩
                  have hss0 : s ≠ s₀ := fun h => hzb (by rw [h, hp_s0])
                  have hss1 : s ≠ fc1bwNext6 s₀ := fun h => hza (by rw [h, hp_s01])
                  rw [hw₂_perim s, hperim_t2 s]
                  simp [hss0, hss1]
                · push_neg at hzp; exact hw₂_out z hzc hzp
        funext z
        rw [hw₁_all z, hw₂_all z]

    refine ⟨hInjOn, hCarrierImg, ?_⟩
    intro hBdryEdges
    ext p
    constructor
    · rintro ⟨w, ⟨e, he_bdry, hw_e⟩, rfl⟩
      rcases (hBdryEdges e).mp he_bdry with ⟨c, hcS, r, hr_notS, rfl⟩
      have hab : fc1bwPerimVert M c r ≠ fc1bwPerimVert M c (fc1bwNext6 r) :=
        fun hEq => hNext6Ne r (hPerimInj c hEq)
      have hp_seg : fc1bwGeom N w ∈
          segment ℝ (fc1bwVertPos N (fc1bwPerimVert M c r))
                    (fc1bwVertPos N (fc1bwPerimVert M c (fc1bwNext6 r))) := by
        rw [← hEdgeImg hab]
        exact ⟨w, hw_e, rfl⟩
      rw [← h11 c (hS_int hcS) r] at hp_seg
      exact Set.mem_iUnion₂.mpr ⟨c, hcS,
        Set.mem_iUnion₂.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr_notS⟩, hp_seg⟩⟩
    · intro hp_rhs
      rcases Set.mem_iUnion₂.mp hp_rhs with ⟨c, hcS, hp_r⟩
      rcases Set.mem_iUnion₂.mp hp_r with ⟨r, hr_filt, hp_inter⟩
      have hr_notS : fc1bwIntNbr M c r ∉ S := (Finset.mem_filter.mp hr_filt).2
      have hab : fc1bwPerimVert M c r ≠ fc1bwPerimVert M c (fc1bwNext6 r) :=
        fun hEq => hNext6Ne r (hPerimInj c hEq)
      rw [h11 c (hS_int hcS) r, ← hEdgeImg hab] at hp_inter
      rcases hp_inter with ⟨w, hw_e, rfl⟩
      exact ⟨w, ⟨fc1bwPerimEdge M c r,
        (hBdryEdges (fc1bwPerimEdge M c r)).mpr ⟨c, hcS, r, hr_notS, rfl⟩, hw_e⟩, rfl⟩

  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩


theorem fc1s_brickwork_outermost_disks : CombDisk2SquareParamProp → fc1sOutermostDiskProp :=
by
  intro hDiskParam δ_fn hCont hZero
  classical
  have hSqEq : closedSquare2 1 = Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
    ext ⟨x, y⟩
    simp only [closedSquare2, Set.mem_setOf_eq, Set.mem_prod, Set.mem_Icc, abs_le]
  have hCompSq : IsCompact (closedSquare2 1) := by
    rw [hSqEq]
    exact isCompact_Icc.prod isCompact_Icc
  have hUnif : UniformContinuousOn δ_fn (closedSquare2 1) :=
    hCompSq.uniformContinuousOn_of_continuous hCont
  obtain ⟨η₀, hη₀_pos, hη₀⟩ :=
    Metric.uniformContinuousOn_iff.mp hUnif (1 / 16 : ℝ) (by norm_num)
  obtain ⟨N₀, hN₀_gt⟩ := exists_nat_gt (5 / η₀)
  let N : ℕ := max 4 N₀
  have hN4 : 4 ≤ N := le_max_left 4 N₀
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact Nat.cast_pos.mpr this
  have h4N_lt_η₀ : 4 / (N : ℝ) < η₀ := by
    have hN₀_le : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_right 4 N₀)
    have h5_lt : 5 / η₀ < (N : ℝ) := lt_of_lt_of_le hN₀_gt hN₀_le
    have h5_mul : (5 : ℝ) < (N : ℝ) * η₀ := (div_lt_iff₀ hη₀_pos).mp h5_lt
    rw [div_lt_iff₀ hN_pos]
    linarith
  have hOsc : ∀ p ∈ closedSquare2 1, ∀ q ∈ closedSquare2 1,
      dist p q ≤ 4 / (N : ℝ) → |δ_fn p - δ_fn q| < 1 / 16 := by
    intro p hp q hq hdist
    have hd : dist (δ_fn p) (δ_fn q) < 1 / 16 :=
      hη₀ p hp q hq (lt_of_le_of_lt hdist h4N_lt_η₀)
    rwa [Real.dist_eq] at hd

  let M : ℕ := 2 * N - 2
  have hM6 : 6 ≤ M := by
    dsimp [M]
    omega
  let Nv : ℕ := fc1bwNumVerts M
  have hStar : FC1bwStarAndPseudoSpec M := fc1bw_vertex_stars_and_pseudo_disk2 M hM6
  obtain ⟨hDiskOfEuler1, hIntConn, hIntEuler1, hPeelStep⟩ :=
    fc1bw_f2_euler_one_and_peel_step M hM6 hStar
  obtain ⟨hFrameClosed, hFrameSub, hRimSubFrame, hBoxCompSub, hSqCover,
      hBoxDisjFrame, hFrameDist, hBdryCellDist, hBoxDiam, hBoxInterAdj,
      _hBoxInterSeg, hGeomCont, hGeomSurf⟩ :=
    fc1bw_geom_realization_and_box_inter N hN4

  have hIntIffNotBdry : ∀ c : Fin M × Fin M,
      c ∈ fc1bwIntCells M ↔ c ∉ fc1bwBdryCells M := by
    intro c
    simp only [fc1bwIntCells, fc1bwBdryCells, Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 := c.1.isLt
    have h2 := c.2.isLt
    omega

  have hAdj_symm : ∀ {c₁ c₂ : Fin M × Fin M}, fc1bwAdj M c₁ c₂ → fc1bwAdj M c₂ c₁ := by
    rintro c₁ c₂ ⟨r, hr⟩
    exact ⟨fc1bwOpp6 r, (hStar.1 c₁ c₂ r).mp hr⟩

  let B_bad : Finset (Fin M × Fin M) :=
    Finset.univ.filter (fun c => ∃ p ∈ fc1bwBox N c, (1 / 4 : ℝ) ≤ δ_fn p)
  have hBdryNotBad : ∀ c ∈ fc1bwBdryCells M, c ∉ B_bad := by
    intro c hc hBad
    rcases (Finset.mem_filter.mp hBad).2 with ⟨p, hp_box, hp_ge⟩
    obtain ⟨q, hq_sq, hq_rim, hpq_dist⟩ := hBdryCellDist c hc p hp_box
    have hp_sq : p ∈ closedSquare2 1 := (hBoxCompSub c).2 hp_box
    have hq_zero : δ_fn q = 0 := hZero q hq_sq hq_rim
    have hdiff : |δ_fn p - δ_fn q| < 1 / 16 := hOsc p hp_sq q hq_sq hpq_dist
    rw [hq_zero, sub_zero] at hdiff
    linarith [(abs_lt.mp hdiff).2]

  let extStep : (Fin M × Fin M) → (Fin M × Fin M) → Prop :=
    fun a b => a ∉ B_bad ∧ b ∉ B_bad ∧ fc1bwAdj M a b
  let E_cells : Finset (Fin M × Fin M) :=
    Finset.univ.filter (fun c =>
      c ∉ B_bad ∧ ∃ b₀ ∈ fc1bwBdryCells M, Relation.ReflTransGen extStep b₀ c)
  let F_cells : Finset (Fin M × Fin M) := Finset.univ \ E_cells

  have hBdrySubE : fc1bwBdryCells M ⊆ E_cells := by
    intro b₀ hb₀
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBdryNotBad b₀ hb₀,
      ⟨b₀, hb₀, Relation.ReflTransGen.refl⟩⟩
  have hF_sub_int : F_cells ⊆ fc1bwIntCells M := by
    intro c hc
    have hc_notE : c ∉ E_cells := (Finset.mem_sdiff.mp hc).2
    have hc_notBdry : c ∉ fc1bwBdryCells M := fun hb => hc_notE (hBdrySubE hb)
    exact (hIntIffNotBdry c).mpr hc_notBdry
  have hBdryDichotomy : ∀ {c c' : Fin M × Fin M},
      c ∈ F_cells → c' ∈ E_cells → fc1bwAdj M c c' → c ∈ B_bad := by
    intro c c' hcF hc'E hAdj
    by_contra hc_notBad
    have hc_notE : c ∉ E_cells := (Finset.mem_sdiff.mp hcF).2
    rcases (Finset.mem_filter.mp hc'E).2 with ⟨hc'_notBad, b₀, hb₀, hWalk⟩
    have hStep : extStep c' c := ⟨hc'_notBad, hc_notBad, hAdj_symm hAdj⟩
    exact hc_notE (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hc_notBad, ⟨b₀, hb₀, Relation.ReflTransGen.tail hWalk hStep⟩⟩)

  let adjIn (S : Finset (Fin M × Fin M)) (a b : Fin M × Fin M) : Prop :=
    a ∈ S ∧ b ∈ S ∧ fc1bwAdj M a b
  have hCompMem : ∀ (S : Finset (Fin M × Fin M)) (c d : Fin M × Fin M),
      d ∈ fc1bwCompOf M S c ↔ d ∈ S ∧ Relation.ReflTransGen (adjIn S) c d := by
    intro S c d
    unfold fc1bwCompOf
    exact Finset.mem_filter
  have hAdjIn_symm : ∀ (S : Finset (Fin M × Fin M)) {a b : Fin M × Fin M},
      adjIn S a b → adjIn S b a := by
    rintro S a b ⟨ha, hb, hab⟩
    exact ⟨hb, ha, hAdj_symm hab⟩
  have hRTG_symm : ∀ (S : Finset (Fin M × Fin M)) {a b : Fin M × Fin M},
      Relation.ReflTransGen (adjIn S) a b → Relation.ReflTransGen (adjIn S) b a := by
    intro S a b hRel
    induction hRel with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hxy ih => exact Relation.ReflTransGen.head (hAdjIn_symm S hxy) ih
  have hCompSub : ∀ (S : Finset (Fin M × Fin M)) (b : Fin M × Fin M),
      fc1bwCompOf M S b ⊆ S := by
    intro S b d hd
    exact ((hCompMem S b d).mp hd).1
  have hCompSelf : ∀ {S : Finset (Fin M × Fin M)} {b : Fin M × Fin M},
      b ∈ S → b ∈ fc1bwCompOf M S b := by
    intro S b hb
    exact (hCompMem S b b).mpr ⟨hb, Relation.ReflTransGen.refl⟩
  have hCompWalkLift : ∀ {S : Finset (Fin M × Fin M)} {b d : Fin M × Fin M},
      Relation.ReflTransGen (adjIn S) b d →
      Relation.ReflTransGen (adjIn (fc1bwCompOf M S b)) b d := by
    intro S b d hRel
    induction hRel with
    | refl => exact Relation.ReflTransGen.refl
    | @tail x y hbx hxy ih =>
        have hxC : x ∈ fc1bwCompOf M S b := (hCompMem S b x).mpr ⟨hxy.1, hbx⟩
        have hyC : y ∈ fc1bwCompOf M S b :=
          (hCompMem S b y).mpr ⟨hxy.2.1, Relation.ReflTransGen.tail hbx hxy⟩
        exact Relation.ReflTransGen.tail ih ⟨hxC, hyC, hxy.2.2⟩
  have hCompConn : ∀ {S : Finset (Fin M × Fin M)} {b : Fin M × Fin M},
      b ∈ S → fc1bwIsConn M (fc1bwCompOf M S b) := by
    intro S b hb
    refine ⟨⟨b, hCompSelf hb⟩, ?_⟩
    intro c₁ hc₁ c₂ hc₂
    have h₁ : Relation.ReflTransGen (adjIn (fc1bwCompOf M S b)) b c₁ :=
      hCompWalkLift ((hCompMem S b c₁).mp hc₁).2
    have h₂ : Relation.ReflTransGen (adjIn (fc1bwCompOf M S b)) b c₂ :=
      hCompWalkLift ((hCompMem S b c₂).mp hc₂).2
    exact Relation.ReflTransGen.trans (hRTG_symm (fc1bwCompOf M S b) h₁) h₂
  have hCompEqOfMem : ∀ {S : Finset (Fin M × Fin M)} {b₁ b₂ : Fin M × Fin M},
      b₂ ∈ fc1bwCompOf M S b₁ → fc1bwCompOf M S b₁ = fc1bwCompOf M S b₂ := by
    intro S b₁ b₂ hb₂
    have h12 : Relation.ReflTransGen (adjIn S) b₁ b₂ := ((hCompMem S b₁ b₂).mp hb₂).2
    have h21 : Relation.ReflTransGen (adjIn S) b₂ b₁ := hRTG_symm S h12
    ext d
    rw [hCompMem, hCompMem]
    exact ⟨fun ⟨hd, h1d⟩ => ⟨hd, Relation.ReflTransGen.trans h21 h1d⟩,
           fun ⟨hd, h2d⟩ => ⟨hd, Relation.ReflTransGen.trans h12 h2d⟩⟩
  have hCompDisjNoAdj : ∀ {S : Finset (Fin M × Fin M)} {C₁ C₂ : Finset (Fin M × Fin M)},
      C₁ ∈ S.image (fc1bwCompOf M S) →
      C₂ ∈ S.image (fc1bwCompOf M S) →
      C₁ ≠ C₂ →
      Disjoint C₁ C₂ ∧ ∀ x₁ ∈ C₁, ∀ x₂ ∈ C₂, ¬ fc1bwAdj M x₁ x₂ := by
    intro S C₁ C₂ hC₁ hC₂ hNe
    rcases Finset.mem_image.mp hC₁ with ⟨b₁, hb₁, rfl⟩
    rcases Finset.mem_image.mp hC₂ with ⟨b₂, hb₂, rfl⟩
    refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
    · intro x hx₁ hx₂
      apply hNe
      rw [hCompEqOfMem hx₁, hCompEqOfMem hx₂]
    · intro x₁ hx₁ x₂ hx₂ hAdj
      apply hNe
      have hx₁' := (hCompMem S b₁ x₁).mp hx₁
      have hx₂' := (hCompMem S b₂ x₂).mp hx₂
      have hStep : adjIn S x₁ x₂ := ⟨hx₁'.1, hx₂'.1, hAdj⟩
      have hb₁_b₂ : b₂ ∈ fc1bwCompOf M S b₁ :=
        (hCompMem S b₁ b₂).mpr ⟨hb₂,
          Relation.ReflTransGen.trans (Relation.ReflTransGen.tail hx₁'.2 hStep)
            (hRTG_symm S hx₂'.2)⟩
      exact hCompEqOfMem hb₁_b₂
  have hRTG_mono : ∀ {S₁ S₂ : Finset (Fin M × Fin M)} {a b : Fin M × Fin M},
      S₁ ⊆ S₂ →
      Relation.ReflTransGen (adjIn S₁) a b →
      Relation.ReflTransGen (adjIn S₂) a b := by
    intro S₁ S₂ a b hSub hRel
    induction hRel with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hxy ih => exact Relation.ReflTransGen.tail ih ⟨hSub hxy.1, hSub hxy.2.1, hxy.2.2⟩
  have hCompEraseOut : ∀ {S : Finset (Fin M × Fin M)} {u b : Fin M × Fin M},
      b ∈ S.erase u →
      b ∉ fc1bwCompOf M S u →
      fc1bwCompOf M (S.erase u) b = fc1bwCompOf M S b := by
    intro S u b hb hNotIn
    have hbS : b ∈ S := Finset.mem_of_mem_erase hb
    ext d
    rw [hCompMem, hCompMem]
    constructor
    · rintro ⟨hd, hRel⟩
      exact ⟨Finset.mem_of_mem_erase hd, hRTG_mono (Finset.erase_subset u S) hRel⟩
    · rintro ⟨hdS, hRel⟩
      have hNotU : ∀ z : Fin M × Fin M, Relation.ReflTransGen (adjIn S) b z → z ≠ u := by
        intro z hbz hEq
        rw [hEq] at hbz
        exact hNotIn ((hCompMem S u b).mpr ⟨hbS, hRTG_symm S hbz⟩)
      have hdErase : d ∈ S.erase u := Finset.mem_erase.mpr ⟨hNotU d hRel, hdS⟩
      refine ⟨hdErase, ?_⟩
      have hLift : ∀ {z : Fin M × Fin M},
          Relation.ReflTransGen (adjIn S) b z →
          Relation.ReflTransGen (adjIn (S.erase u)) b z := by
        intro z hbz
        induction hbz with
        | refl => exact Relation.ReflTransGen.refl
        | @tail x y hbx hxy ih =>
            have hxE : x ∈ S.erase u := Finset.mem_erase.mpr ⟨hNotU x hbx, hxy.1⟩
            have hyE : y ∈ S.erase u :=
              Finset.mem_erase.mpr ⟨hNotU y (Relation.ReflTransGen.tail hbx hxy), hxy.2.1⟩
            exact Relation.ReflTransGen.tail ih ⟨hxE, hyE, hxy.2.2⟩
      exact hLift hRel
  have hCompEraseIn : ∀ {S : Finset (Fin M × Fin M)} {u b : Fin M × Fin M},
      b ∈ S.erase u →
      b ∈ fc1bwCompOf M S u →
      fc1bwCompOf M (S.erase u) b = fc1bwCompOf M ((fc1bwCompOf M S u).erase u) b := by
    intro S u b hb hbD
    let D₀ := fc1bwCompOf M S u
    have hSub : D₀.erase u ⊆ S.erase u := Finset.erase_subset_erase u (hCompSub S u)
    ext d
    rw [hCompMem, hCompMem]
    constructor
    · rintro ⟨hdE, hRel⟩
      have hWalkS : Relation.ReflTransGen (adjIn S) b d :=
        hRTG_mono (Finset.erase_subset u S) hRel
      have hub : Relation.ReflTransGen (adjIn S) u b := ((hCompMem S u b).mp hbD).2
      have hdD : d ∈ D₀ :=
        (hCompMem S u d).mpr ⟨Finset.mem_of_mem_erase hdE, Relation.ReflTransGen.trans hub hWalkS⟩
      refine ⟨Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hdE).1, hdD⟩, ?_⟩
      have hLift : ∀ {z : Fin M × Fin M},
          Relation.ReflTransGen (adjIn (S.erase u)) b z →
          Relation.ReflTransGen (adjIn (D₀.erase u)) b z := by
        intro z hbz
        induction hbz with
        | refl => exact Relation.ReflTransGen.refl
        | @tail x y hbx hxy ih =>
            have hxD : x ∈ D₀ := (hCompMem S u x).mpr
              ⟨Finset.mem_of_mem_erase hxy.1,
               Relation.ReflTransGen.trans hub (hRTG_mono (Finset.erase_subset u S) hbx)⟩
            have hyD : y ∈ D₀ := (hCompMem S u y).mpr
              ⟨Finset.mem_of_mem_erase hxy.2.1,
               Relation.ReflTransGen.trans hub
                 (hRTG_mono (Finset.erase_subset u S) (Relation.ReflTransGen.tail hbx hxy))⟩
            have hxDE : x ∈ D₀.erase u := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hxy.1).1, hxD⟩
            have hyDE : y ∈ D₀.erase u := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hxy.2.1).1, hyD⟩
            exact Relation.ReflTransGen.tail ih ⟨hxDE, hyDE, hxy.2.2⟩
      exact hLift hRel
    · rintro ⟨hdDE, hRel⟩
      exact ⟨hSub hdDE, hRTG_mono hSub hRel⟩

  let S_rem : Finset (Fin M × Fin M) := E_cells ∩ fc1bwIntCells M
  have hPeelInd : ∀ k : ℕ, k ≤ S_rem.card →
      ∃ P_k : Finset (Fin M × Fin M),
        P_k ⊆ S_rem ∧
        P_k.card = k ∧
        ∀ b ∈ fc1bwIntCells M \ P_k,
          fc1bwEuler M (fc1bwCompOf M (fc1bwIntCells M \ P_k) b) = 1 := by
    intro k
    induction k with
    | zero =>
        intro _
        refine ⟨∅, Finset.empty_subset _, Finset.card_empty, ?_⟩
        intro b hb
        rw [Finset.sdiff_empty] at hb ⊢
        have hEqAll : fc1bwCompOf M (fc1bwIntCells M) b = fc1bwIntCells M := by
          ext d
          rw [hCompMem]
          exact ⟨fun h => h.1, fun hd => ⟨hd, hIntConn.2 b hb d hd⟩⟩
        rw [hEqAll]
        exact hIntEuler1
    | succ k ih =>
        intro hk1
        obtain ⟨P_k, hPk_sub, hPk_card, hPk_euler⟩ := ih (Nat.le_of_succ_le hk1)
        have hDiffNe : (S_rem \ P_k).Nonempty := by
          by_contra hEmpty
          have hSubRem : S_rem ⊆ P_k := by
            intro z hz
            by_contra hzP
            exact hEmpty ⟨z, Finset.mem_sdiff.mpr ⟨hz, hzP⟩⟩
          have hCardLe : S_rem.card ≤ P_k.card := Finset.card_le_card hSubRem
          omega
        obtain ⟨x, hx_diff⟩ := hDiffNe
        have hx_rem : x ∈ S_rem := (Finset.mem_sdiff.mp hx_diff).1
        have hx_notP : x ∉ P_k := (Finset.mem_sdiff.mp hx_diff).2
        have hx_E : x ∈ E_cells := (Finset.mem_inter.mp hx_rem).1
        have hx_int : x ∈ fc1bwIntCells M := (Finset.mem_inter.mp hx_rem).2
        rcases (Finset.mem_filter.mp hx_E).2 with ⟨_, b₀, hb₀, hWalk_x⟩
        let Out_k : Finset (Fin M × Fin M) := fc1bwBdryCells M ∪ P_k
        have hExitStep : ∀ {a c : Fin M × Fin M},
            a ∈ Out_k →
            Relation.ReflTransGen extStep a c →
            c ∉ Out_k →
            ∃ w u : Fin M × Fin M,
              Relation.ReflTransGen extStep a w ∧ extStep w u ∧ w ∈ Out_k ∧ u ∉ Out_k := by
          intro a c ha hRel
          induction hRel with
          | refl =>
              intro hc
              exact False.elim (hc ha)
          | @tail b y hab hby ihWalk =>
              intro hy
              by_cases hb : b ∈ Out_k
              · exact ⟨b, y, hab, hby, hb, hy⟩
              · exact ihWalk hb
        have hb₀_out : b₀ ∈ Out_k := Finset.mem_union_left _ hb₀
        have hx_notOut : x ∉ Out_k := by
          intro hxOut
          rcases Finset.mem_union.mp hxOut with hxB | hxP
          · exact ((hIntIffNotBdry x).mp hx_int) hxB
          · exact hx_notP hxP
        obtain ⟨w, u, hWalk_w, hStep_wu, hw_out, hu_notOut⟩ :=
          hExitStep hb₀_out hWalk_x hx_notOut
        have hu_notBdry : u ∉ fc1bwBdryCells M :=
          fun huB => hu_notOut (Finset.mem_union_left _ huB)
        have hu_notP : u ∉ P_k :=
          fun huP => hu_notOut (Finset.mem_union_right _ huP)
        have hu_int : u ∈ fc1bwIntCells M := (hIntIffNotBdry u).mpr hu_notBdry
        have hu_E : u ∈ E_cells := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hStep_wu.2.1, ⟨b₀, hb₀, Relation.ReflTransGen.tail hWalk_w hStep_wu⟩⟩
        have hu_rem : u ∈ S_rem := Finset.mem_inter.mpr ⟨hu_E, hu_int⟩
        let P_next : Finset (Fin M × Fin M) := insert u P_k
        have hPnext_sub : P_next ⊆ S_rem := Finset.insert_subset_iff.mpr ⟨hu_rem, hPk_sub⟩
        have hPnext_card : P_next.card = k + 1 := by
          rw [Finset.card_insert_of_notMem hu_notP, hPk_card]
        let S_k : Finset (Fin M × Fin M) := fc1bwIntCells M \ P_k
        have hu_Sk : u ∈ S_k := Finset.mem_sdiff.mpr ⟨hu_int, hu_notP⟩
        have hSnext_eq : fc1bwIntCells M \ P_next = S_k.erase u := by
          ext z
          simp only [P_next, S_k, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
          tauto
        refine ⟨P_next, hPnext_sub, hPnext_card, ?_⟩
        rw [hSnext_eq]
        let D₀ : Finset (Fin M × Fin M) := fc1bwCompOf M S_k u
        have hD₀_sub_int : D₀ ⊆ fc1bwIntCells M :=
          Finset.Subset.trans (hCompSub S_k u) Finset.sdiff_subset
        have hD₀_conn : fc1bwIsConn M D₀ := hCompConn hu_Sk
        have hD₀_euler1 : fc1bwEuler M D₀ = 1 := hPk_euler u hu_Sk
        have hu_D₀ : u ∈ D₀ := hCompSelf hu_Sk
        have hAdj_uw : fc1bwAdj M u w := hAdj_symm hStep_wu.2.2
        rcases hAdj_uw with ⟨r_u, hAdjAt_uw⟩
        have hw_eq_nbr : w = fc1bwIntNbr M u r_u :=
          ((hStar.2.1 u hu_int).2 r_u).2.1 w |>.mp hAdjAt_uw
        have hw_not_Sk : w ∉ S_k := by
          intro hwSk
          have hw_int : w ∈ fc1bwIntCells M := (Finset.mem_sdiff.mp hwSk).1
          have hw_notP : w ∉ P_k := (Finset.mem_sdiff.mp hwSk).2
          rcases Finset.mem_union.mp hw_out with hwB | hwP
          · exact ((hIntIffNotBdry w).mp hw_int) hwB
          · exact hw_notP hwP
        have hNbrOut_D₀ : ∃ r : Fin 6, fc1bwIntNbr M u r ∉ D₀ := by
          refine ⟨r_u, ?_⟩
          rw [← hw_eq_nbr]
          exact fun hwD => hw_not_Sk (hCompSub S_k u hwD)
        intro b hb_erase
        by_cases hbD₀ : b ∈ D₀
        · rw [hCompEraseIn hb_erase hbD₀]
          have hb_D₀_erase : b ∈ D₀.erase u :=
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hb_erase).1, hbD₀⟩
          exact hPeelStep D₀ u hD₀_sub_int hD₀_conn hD₀_euler1 hu_D₀ hNbrOut_D₀
            _ ⟨b, hb_D₀_erase, rfl⟩
        · rw [hCompEraseOut hb_erase hbD₀]
          exact hPk_euler b (Finset.mem_of_mem_erase hb_erase)

  obtain ⟨P_all, hPall_sub, hPall_card, hPall_euler⟩ := hPeelInd S_rem.card le_rfl
  have hPall_eq : P_all = S_rem :=
    Finset.eq_of_subset_of_card_le hPall_sub (le_of_eq hPall_card.symm)
  have hSdiff_eq_F : fc1bwIntCells M \ S_rem = F_cells := by
    ext c
    simp only [S_rem, F_cells, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hc_int, hc_not_inter⟩
      exact fun hcE => hc_not_inter ⟨hcE, hc_int⟩
    · intro hc_notE
      have hc_notB : c ∉ fc1bwBdryCells M := fun hb => hc_notE (hBdrySubE hb)
      exact ⟨(hIntIffNotBdry c).mpr hc_notB, fun h => hc_notE h.1⟩
  have hF_euler1 : ∀ b ∈ F_cells, fc1bwEuler M (fc1bwCompOf M F_cells b) = 1 := by
    rw [← hSdiff_eq_F, ← hPall_eq]
    exact hPall_euler

  let E_ext : Set (ℝ × ℝ) := fc1bwFrame N ∪ ⋃ c ∈ E_cells, fc1bwBox N c
  have hEext_closed : IsClosed E_ext :=
    hFrameClosed.union (isClosed_biUnion_finset fun c _ => (hBoxCompSub c).1.isClosed)
  have hEext_sub : E_ext ⊆ closedSquare2 1 :=
    Set.union_subset hFrameSub (Set.iUnion₂_subset fun c _ => (hBoxCompSub c).2)
  have hRim_sub_Eext : {p ∈ closedSquare2 1 | max (|p.1|) (|p.2|) = 1} ⊆ E_ext :=
    Set.Subset.trans hRimSubFrame Set.subset_union_left
  have hEext_lt14 : ∀ p ∈ E_ext, δ_fn p < 1 / 4 := by
    intro p hp
    rcases hp with hp_frame | hp_boxes
    · obtain ⟨q, hq_sq, hq_rim, hpq_dist⟩ := hFrameDist p hp_frame
      have hp_sq : p ∈ closedSquare2 1 := hFrameSub hp_frame
      have hq_zero : δ_fn q = 0 := hZero q hq_sq hq_rim
      have hdiff : |δ_fn p - δ_fn q| < 1 / 16 := hOsc p hp_sq q hq_sq hpq_dist
      rw [hq_zero, sub_zero] at hdiff
      linarith [(abs_lt.mp hdiff).2]
    · rcases Set.mem_iUnion₂.mp hp_boxes with ⟨c, hcE, hp_box⟩
      have hc_notBad : c ∉ B_bad := (Finset.mem_filter.mp hcE).2.1
      by_contra hge
      push_neg at hge
      exact hc_notBad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p, hp_box, hge⟩⟩)

  let compsSet : Finset (Finset (Fin M × Fin M)) := F_cells.image (fc1bwCompOf M F_cells)
  have hBdryCarrSubCarr : ∀ tris : List (Finset (Fin Nv)),
      surf2BdryCarrier Nv tris ⊆ surf2Carrier Nv tris := by
    rintro tris w ⟨e, he_bdry, hw_e⟩
    have he_edge : e ∈ surf2Edges Nv tris := (Finset.mem_filter.mp he_bdry).1
    rcases (Finset.mem_filter.mp he_edge).2.2 with ⟨f, hf_tris, hef⟩
    refine ⟨f, hf_tris, hw_e.1, hw_e.2.1, ?_⟩
    intro i hi_not_f
    exact hw_e.2.2 i (fun hi_e => hi_not_f (hef hi_e))

  have hExistsDiskFor : ∀ C ∈ compsSet,
      ∃ (d : (ℝ × ℝ → ℝ × ℝ) × (ℝ × ℝ → ℝ × ℝ)),
        d.1 '' closedSquare2 1 = (⋃ c ∈ C, fc1bwBox N c) ∧
        ContinuousOn d.1 (closedSquare2 1) ∧
        ContinuousOn d.2 (d.1 '' closedSquare2 1) ∧
        (∀ q ∈ closedSquare2 1, d.2 (d.1 q) = q) ∧
        (∀ p ∈ d.1 '' closedSquare2 1, d.1 (d.2 p) = p) ∧
        d.1 '' closedSquare2 1 ⊆ closedSquare2 1 ∧
        (d.1 '' closedSquare2 1) ∩ E_ext =
          d.1 '' {q ∈ closedSquare2 1 | max (|q.1|) (|q.2|) = 1} ∧
        (∀ q ∈ closedSquare2 1, max (|q.1|) (|q.2|) = 1 →
          1 / 8 < δ_fn (d.1 q) ∧ δ_fn (d.1 q) < 1 / 4) := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨b₀, hb₀, hC_eq⟩
    have hC_subF : C ⊆ F_cells := hC_eq ▸ hCompSub F_cells b₀
    have hC_int : C ⊆ fc1bwIntCells M := Set.Subset.trans hC_subF hF_sub_int
    have hC_conn : fc1bwIsConn M C := hC_eq ▸ hCompConn hb₀
    have hC_pseudo : IsFC1bwPseudoDisk2 M C := hStar.2.2.1 C hC_int hC_conn
    have hC_euler1 : fc1bwEuler M C = 1 := hC_eq ▸ hF_euler1 b₀ hb₀
    obtain ⟨hC_comb, cyc_C, hC_cyc⟩ := (hDiskOfEuler1 C hC_pseudo).2 hC_euler1
    obtain ⟨_sqTris_C, Φ_C, _θ_C, _, hCont_ΦC, hInj_ΦC, hImg_ΦC, _, hBdry_ΦC, _⟩ :=
      hDiskParam Nv (fc1bwTris M C) cyc_C hC_comb hC_cyc
    obtain ⟨hInj_geom, hImg_geom, hBdryImg_geom⟩ := hGeomSurf C hC_int
    let Φ_d : ℝ × ℝ → ℝ × ℝ := fun q => fc1bwGeom N (Φ_C q)
    have hCont_Φd : ContinuousOn Φ_d (closedSquare2 1) :=
      hGeomCont.comp_continuousOn hCont_ΦC
    have hMaps_ΦC : Set.MapsTo Φ_C (closedSquare2 1) (surf2Carrier Nv (fc1bwTris M C)) := by
      intro q hq
      rw [← hImg_ΦC]
      exact ⟨q, hq, rfl⟩
    have hInj_Φd : Set.InjOn Φ_d (closedSquare2 1) :=
      hInj_geom.comp hInj_ΦC hMaps_ΦC
    have hImg_Φd : Φ_d '' closedSquare2 1 = ⋃ c ∈ C, fc1bwBox N c := by
      change (fc1bwGeom N ∘ Φ_C) '' closedSquare2 1 = ⋃ c ∈ C, fc1bwBox N c
      rw [Set.image_comp, hImg_ΦC, hImg_geom]
    let img_d : Set (ℝ × ℝ) := Φ_d '' closedSquare2 1
    haveI : CompactSpace ↥(closedSquare2 1) := isCompact_iff_compactSpace.mp hCompSq
    let e_d : ↥(closedSquare2 1) ≃ ↥img_d :=
      Equiv.ofBijective
        (fun q => ⟨Φ_d q.1, ⟨q.1, q.2, rfl⟩⟩)
        ⟨fun q₁ q₂ h => Subtype.ext (hInj_Φd q₁.2 q₂.2 (Subtype.ext_iff.mp h)),
         fun ⟨_, q, hq, hqp⟩ => ⟨⟨q, hq⟩, Subtype.ext hqp⟩⟩
    have hCont_ed : Continuous ⇑e_d :=
      (continuousOn_iff_continuous_restrict.mp hCont_Φd).subtype_mk (fun q => ⟨q.1, q.2, rfl⟩)
    have hCont_ed_symm : Continuous ⇑e_d.symm :=
      hCont_ed.continuous_symm_of_equiv_compact_to_t2
    let Ψ_d : ℝ × ℝ → ℝ × ℝ := fun p =>
      if hp : p ∈ img_d then (e_d.symm ⟨p, hp⟩).1 else (0, 0)
    have hCont_Ψd : ContinuousOn Ψ_d img_d := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hEqDom : img_d.domRestrict Ψ_d = fun p : ↥img_d => (e_d.symm p).1 := by
        funext ⟨p, hp⟩
        change (if hp' : p ∈ img_d then (e_d.symm ⟨p, hp'⟩).1 else (0, 0)) = (e_d.symm ⟨p, hp⟩).1
        exact dif_pos hp
      rw [hEqDom]
      exact continuous_subtype_val.comp hCont_ed_symm
    have hLeft_d : ∀ q ∈ closedSquare2 1, Ψ_d (Φ_d q) = q := by
      intro q hq
      have hp : Φ_d q ∈ img_d := ⟨q, hq, rfl⟩
      dsimp [Ψ_d]
      rw [dif_pos hp]
      exact congrArg Subtype.val (e_d.symm_apply_apply ⟨q, hq⟩)
    have hRight_d : ∀ p ∈ img_d, Φ_d (Ψ_d p) = p := by
      intro p hp
      dsimp [Ψ_d]
      rw [dif_pos hp]
      exact Subtype.ext_iff.mp (e_d.apply_symm_apply ⟨p, hp⟩)
    have hSubSq_d : img_d ⊆ closedSquare2 1 := by
      dsimp [img_d]
      rw [hImg_Φd]
      exact Set.iUnion₂_subset fun c _ => (hBoxCompSub c).2
    have hΦC_rim : Φ_C '' {q ∈ closedSquare2 1 | max (|q.1|) (|q.2|) = 1} =
        surf2BdryCarrier Nv (fc1bwTris M C) := by
      ext w
      constructor
      · rintro ⟨q, ⟨hq_sq, hq_rim⟩, rfl⟩
        exact (hBdry_ΦC q hq_sq).mpr hq_rim
      · intro hw_bdry
        have hw_carr : w ∈ surf2Carrier Nv (fc1bwTris M C) :=
          hBdryCarrSubCarr (fc1bwTris M C) hw_bdry
        rw [← hImg_ΦC] at hw_carr
        rcases hw_carr with ⟨q, hq_sq, rfl⟩
        exact ⟨q, ⟨hq_sq, (hBdry_ΦC q hq_sq).mp hw_bdry⟩, rfl⟩
    have hRimImg_Φd : Φ_d '' {q ∈ closedSquare2 1 | max (|q.1|) (|q.2|) = 1} =
        ⋃ c ∈ C, ⋃ r ∈ (Finset.univ : Finset (Fin 6)).filter (fun r => fc1bwIntNbr M c r ∉ C),
          (fc1bwBox N c ∩ fc1bwBox N (fc1bwIntNbr M c r)) := by
      change (fc1bwGeom N ∘ Φ_C) '' {q ∈ closedSquare2 1 | max (|q.1|) (|q.2|) = 1} = _
      rw [Set.image_comp, hΦC_rim]
      exact hBdryImg_geom hC_pseudo.2.2.2.2.2.2.2
    have hNbrOutIffE : ∀ c ∈ C, ∀ r : Fin 6,
        fc1bwIntNbr M c r ∉ C ↔ fc1bwIntNbr M c r ∈ E_cells := by
      intro c hcC r
      constructor
      · intro hNotC
        by_contra hNotE
        have hInF : fc1bwIntNbr M c r ∈ F_cells :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hNotE⟩
        have hcF : c ∈ F_cells := hC_subF hcC
        have hAdjNbr : fc1bwAdj M c (fc1bwIntNbr M c r) :=
          ⟨r, ((hStar.2.1 c (hC_int hcC)).2 r).2.1 _ |>.mpr rfl⟩
        have hc_b₀ : c ∈ fc1bwCompOf M F_cells b₀ := hC_eq ▸ hcC
        have hWalk_b₀_c := ((hCompMem F_cells b₀ c).mp hc_b₀).2
        have hInComp : fc1bwIntNbr M c r ∈ fc1bwCompOf M F_cells b₀ :=
          (hCompMem F_cells b₀ _).mpr
            ⟨hInF, Relation.ReflTransGen.tail hWalk_b₀_c ⟨hcF, hInF, hAdjNbr⟩⟩
        exact hNotC (hC_eq.symm ▸ hInComp)
      · intro hInE hInC
        exact (Finset.mem_sdiff.mp (hC_subF hInC)).2 hInE
    have hInterEext : img_d ∩ E_ext =
        Φ_d '' {q ∈ closedSquare2 1 | max (|q.1|) (|q.2|) = 1} := by
      rw [hRimImg_Φd]
      change (Φ_d '' closedSquare2 1) ∩ E_ext = _
      rw [hImg_Φd]
      ext p
      constructor
      · rintro ⟨hp_C, hp_E⟩
        rcases Set.mem_iUnion₂.mp hp_C with ⟨c, hcC, hp_box_c⟩
        rcases hp_E with hp_frame | hp_Eboxes
        · exfalso
          exact Set.disjoint_left.mp (hBoxDisjFrame c (hC_int hcC)) hp_box_c hp_frame
        · rcases Set.mem_iUnion₂.mp hp_Eboxes with ⟨c', hc'E, hp_box_c'⟩
          have hc_ne : c ≠ c' := by
            intro hEq
            subst hEq
            exact (Finset.mem_sdiff.mp (hC_subF hcC)).2 hc'E
          have hAdj_cc' : fc1bwAdj M c c' :=
            (hBoxInterAdj c c' hc_ne).mp ⟨p, hp_box_c, hp_box_c'⟩
          rcases hAdj_cc' with ⟨r, hAdjAt⟩
          have hc'_eq : c' = fc1bwIntNbr M c r :=
            ((hStar.2.1 c (hC_int hcC)).2 r).2.1 c' |>.mp hAdjAt
          subst hc'_eq
          have hr_notC : fc1bwIntNbr M c r ∉ C := (hNbrOutIffE c hcC r).mpr hc'E
          exact Set.mem_iUnion₂.mpr ⟨c, hcC, Set.mem_iUnion₂.mpr
            ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_notC⟩, ⟨hp_box_c, hp_box_c'⟩⟩⟩
      · intro hp_rhs
        rcases Set.mem_iUnion₂.mp hp_rhs with ⟨c, hcC, hp_r⟩
        rcases Set.mem_iUnion₂.mp hp_r with ⟨r, hr_filt, hp_box_c, hp_box_nbr⟩
        have hr_notC : fc1bwIntNbr M c r ∉ C := (Finset.mem_filter.mp hr_filt).2
        have hr_inE : fc1bwIntNbr M c r ∈ E_cells := (hNbrOutIffE c hcC r).mp hr_notC
        exact ⟨Set.mem_iUnion₂.mpr ⟨c, hcC, hp_box_c⟩,
               Or.inr (Set.mem_iUnion₂.mpr ⟨fc1bwIntNbr M c r, hr_inE, hp_box_nbr⟩)⟩
    have hCollar_d : ∀ q ∈ closedSquare2 1, max (|q.1|) (|q.2|) = 1 →
        1 / 8 < δ_fn (Φ_d q) ∧ δ_fn (Φ_d q) < 1 / 4 := by
      intro q hq_sq hq_rim
      have hp_mem : Φ_d q ∈ Φ_d '' {q' ∈ closedSquare2 1 | max (|q'.1|) (|q'.2|) = 1} :=
        ⟨q, ⟨hq_sq, hq_rim⟩, rfl⟩
      rw [hRimImg_Φd] at hp_mem
      rcases Set.mem_iUnion₂.mp hp_mem with ⟨c, hcC, hp_r⟩
      rcases Set.mem_iUnion₂.mp hp_r with ⟨r, hr_filt, hp_box_c, hp_box_nbr⟩
      let c' := fc1bwIntNbr M c r
      have hr_notC : c' ∉ C := (Finset.mem_filter.mp hr_filt).2
      have hc'E : c' ∈ E_cells := (hNbrOutIffE c hcC r).mp hr_notC
      have hUpper : δ_fn (Φ_d q) < 1 / 4 := hEext_lt14 (Φ_d q)
        (Or.inr (Set.mem_iUnion₂.mpr ⟨c', hc'E, hp_box_nbr⟩))
      have hAdj_cc' : fc1bwAdj M c c' :=
        ⟨r, ((hStar.2.1 c (hC_int hcC)).2 r).2.1 c' |>.mpr rfl⟩
      have hc_bad : c ∈ B_bad := hBdryDichotomy (hC_subF hcC) hc'E hAdj_cc'
      rcases (Finset.mem_filter.mp hc_bad).2 with ⟨p₁, hp₁_box, hp₁_ge⟩
      have hdist_p₁ : dist (Φ_d q) p₁ ≤ 4 / (N : ℝ) :=
        hBoxDiam c (Φ_d q) p₁ hp_box_c hp₁_box
      have hp_sq : Φ_d q ∈ closedSquare2 1 := (hBoxCompSub c).2 hp_box_c
      have hp₁_sq : p₁ ∈ closedSquare2 1 := (hBoxCompSub c).2 hp₁_box
      have hdiff : |δ_fn (Φ_d q) - δ_fn p₁| < 1 / 16 :=
        hOsc (Φ_d q) hp_sq p₁ hp₁_sq hdist_p₁
      have hLower : 1 / 8 < δ_fn (Φ_d q) := by
        linarith [(abs_lt.mp hdiff).1]
      exact ⟨hLower, hUpper⟩
    exact ⟨(Φ_d, Ψ_d), hImg_Φd, hCont_Φd, hCont_Ψd, hLeft_d, hRight_d,
      hSubSq_d, hInterEext, hCollar_d⟩

  let diskOf : ∀ C : Finset (Fin M × Fin M), C ∈ compsSet →
      (ℝ × ℝ → ℝ × ℝ) × (ℝ × ℝ → ℝ × ℝ) :=
    fun C hC => Classical.choose (hExistsDiskFor C hC)
  have hDiskOf := fun (C : Finset (Fin M × Fin M)) (hC : C ∈ compsSet) =>
    Classical.choose_spec (hExistsDiskFor C hC)
  have hDiskImg : ∀ (C : Finset (Fin M × Fin M)) (hC : C ∈ compsSet),
      (diskOf C hC).1 '' closedSquare2 1 = ⋃ c ∈ C, fc1bwBox N c :=
    fun C hC => (hDiskOf C hC).1
  let comps : List (Finset (Fin M × Fin M)) := compsSet.toList
  have hCompsNodup : comps.Nodup := Finset.nodup_toList compsSet
  let disks : List ((ℝ × ℝ → ℝ × ℝ) × (ℝ × ℝ → ℝ × ℝ)) :=
    comps.attach.map (fun x => diskOf x.1 (Finset.mem_toList.mp x.2))

  refine ⟨E_ext, disks, hEext_closed, hEext_sub, hRim_sub_Eext, hEext_lt14, ?_, ?_, ?_⟩
  · intro i j hij
    have hLen : disks.length = comps.length := by
      simp [disks]
    have hi_c : i.val < comps.length := hLen ▸ i.isLt
    have hj_c : j.val < comps.length := hLen ▸ j.isLt
    have hMem_i : comps[i.val]'hi_c ∈ compsSet :=
      Finset.mem_toList.mp (List.getElem_mem hi_c)
    have hMem_j : comps[j.val]'hj_c ∈ compsSet :=
      Finset.mem_toList.mp (List.getElem_mem hj_c)
    have hGet_i : disks[i.val]'i.isLt = diskOf (comps[i.val]'hi_c) hMem_i := by
      simp [disks]
    have hGet_j : disks[j.val]'j.isLt = diskOf (comps[j.val]'hj_c) hMem_j := by
      simp [disks]
    rw [hGet_i, hGet_j,
      hDiskImg (comps[i.val]'hi_c) hMem_i,
      hDiskImg (comps[j.val]'hj_c) hMem_j]
    have hNeIdx : i.val ≠ j.val := fun hEq => hij (Fin.ext hEq)
    have hNeComp : comps[i.val]'hi_c ≠ comps[j.val]'hj_c :=
      fun hEq => hNeIdx ((hCompsNodup.getElem_inj_iff).mp hEq)
    obtain ⟨hDisj_ij, hNoAdj_ij⟩ := hCompDisjNoAdj hMem_i hMem_j hNeComp
    rw [Set.disjoint_left]
    intro p hp_i hp_j
    rcases Set.mem_iUnion₂.mp hp_i with ⟨c₁, hc₁, hp_c₁⟩
    rcases Set.mem_iUnion₂.mp hp_j with ⟨c₂, hc₂, hp_c₂⟩
    have hc_ne : c₁ ≠ c₂ := fun hEq =>
      Finset.disjoint_left.mp hDisj_ij hc₁ (hEq ▸ hc₂)
    have hAdj_12 : fc1bwAdj M c₁ c₂ :=
      (hBoxInterAdj c₁ c₂ hc_ne).mp ⟨p, hp_c₁, hp_c₂⟩
    exact hNoAdj_ij c₁ hc₁ c₂ hc₂ hAdj_12
  · intro d hd
    rcases List.mem_map.mp hd with ⟨⟨C, hC_list⟩, _, rfl⟩
    exact (hDiskOf C (Finset.mem_toList.mp hC_list)).2
  · ext p
    constructor
    · intro hp_sq
      rw [hSqCover] at hp_sq
      rcases hp_sq with hp_frame | hp_boxes
      · exact Or.inl (Or.inl hp_frame)
      · rcases Set.mem_iUnion.mp hp_boxes with ⟨c, hp_box⟩
        by_cases hcE : c ∈ E_cells
        · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨c, hcE, hp_box⟩))
        · right
          have hcF : c ∈ F_cells := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hcE⟩
          let C := fc1bwCompOf M F_cells c
          have hC_set : C ∈ compsSet := Finset.mem_image_of_mem _ hcF
          have hC_list : C ∈ comps := Finset.mem_toList.mpr hC_set
          have hd_mem : diskOf C hC_set ∈ disks :=
            List.mem_map.mpr ⟨⟨C, hC_list⟩, List.mem_attach _ _, rfl⟩
          refine ⟨diskOf C hC_set, hd_mem, ?_⟩
          rw [(hDiskOf C hC_set).1]
          exact Set.mem_iUnion₂.mpr ⟨c, hCompSelf hcF, hp_box⟩
    · rintro (hp_E | ⟨d, hd_mem, hp_d⟩)
      · exact hEext_sub hp_E
      · rcases List.mem_map.mp hd_mem with ⟨⟨C, hC_list⟩, _, rfl⟩
        exact (hDiskOf C (Finset.mem_toList.mp hC_list)).2.2.2.2.2.1 hp_d

