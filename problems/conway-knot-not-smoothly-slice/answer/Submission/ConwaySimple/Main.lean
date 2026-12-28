import ChallengeDeps
import Mathlib
import Submission.Defs.Shared.Part
import Submission.Defs.ConwayDiagram.Part01

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

-- BEGIN_CONWAY_SIMPLE
def conwayCovecs3D : List (ℤ × ℤ × ℤ) :=
  [(-2, 0, -1), (1, 1, 2), (2, -1, -2), (-1, 0, 1),
   (-1, 2, 0), (2, 0, -1), (1, -2, 1), (-1, 0, -1)]

def conwayLocal3DOk : Bool :=
  (List.range 78).all fun k =>
    let p := conwayQ4.getD k (0, 0, 0)
    let q := conwayQ4.getD ((k + 1) % 78) (0, 0, 0)
    let r := conwayQ4.getD ((k + 2) % 78) (0, 0, 0)
    let dx1 := q.1 - p.1
    let dy1 := q.2.1 - p.2.1
    let dz1 := q.2.2 - p.2.2
    let dx2 := r.1 - q.1
    let dy2 := r.2.1 - q.2.1
    let dz2 := r.2.2 - q.2.2
    let cx := dy1 * dz2 - dz1 * dy2
    let cy := dz1 * dx2 - dx1 * dz2
    let cz := dx1 * dy2 - dy1 * dx2
    decide (0 < dx1 * dx1 + dy1 * dy1 + dz1 * dz1) &&
    (decide (0 < cx * cx + cy * cy + cz * cz) ||
     decide (0 < dx1 * dx2 + dy1 * dy2 + dz1 * dz2))

def conwayEdges3D : List (ℕ × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) :=
  (List.range 78).map fun i =>
    (i, conwayQ4.getD i (0, 0, 0), conwayQ4.getD ((i + 1) % 78) (0, 0, 0))

def conwayNonAdj3DOk : Bool :=
  let E := conwayEdges3D
  E.all fun e1 => E.all fun e2 =>
    if decide (e1.1 < e2.1 ∧ (e1.1 + 1) % 78 ≠ e2.1 ∧ (e2.1 + 1) % 78 ≠ e1.1) then
      conwayCovecs3D.any fun L =>
        let u1 := L.1 * e1.2.1.1 + L.2.1 * e1.2.1.2.1 + L.2.2 * e1.2.1.2.2
        let u2 := L.1 * e1.2.2.1 + L.2.1 * e1.2.2.2.1 + L.2.2 * e1.2.2.2.2
        let v1 := L.1 * e2.2.1.1 + L.2.1 * e2.2.1.2.1 + L.2.2 * e2.2.1.2.2
        let v2 := L.1 * e2.2.2.1 + L.2.1 * e2.2.2.2.1 + L.2.2 * e2.2.2.2.2
        decide (max u1 u2 < min v1 v2)
    else true

theorem conwayLocal3DOk_true : conwayLocal3DOk = true := by decide

theorem conwayNonAdj3DOk_true : conwayNonAdj3DOk = true := by decide

theorem conwayKnot_isSimple_proof : conwayKnot.IsSimple := by
  have hmk_eq : ∀ x₁ y₁ z₁ x₂ y₂ z₂ : ℝ,
      x₁ = x₂ → y₁ = y₂ → z₁ = z₂ →
      BraidClosure.mkR3 x₁ y₁ z₁ = BraidClosure.mkR3 x₂ y₂ z₂ := by
    rintro _ _ _ _ _ _ rfl rfl rfl
    rfl
  let mapState : StateQ4 → BraidClosure.State := fun s =>
    { pos := s.pos, vertices := s.vertices.map q4ToR3 }
  have hCross : ∀ (s : StateQ4) (w : ℤ) (k : ℕ),
      BraidClosure.applyCrossing (mapState s) w (-(k : ℝ)) (-((k : ℝ) + 1)) =
        mapState (applyCrossingQ4 s w k) := by
    intro s w k
    dsimp only [BraidClosure.applyCrossing, applyCrossingQ4, mapState]
    generalize w.natAbs = i
    split_ifs <;>
      simp only [List.map_append, List.map_cons, List.map_nil, BraidClosure.State.mk.injEq,
        List.append_cancel_left_eq, List.cons.injEq, and_true, true_and, q4ToR3]
    · refine ⟨?_, ?_, ?_⟩ <;> (apply hmk_eq <;> (push_cast; ring))
    · apply hmk_eq <;> (push_cast; ring)
    · apply hmk_eq <;> (push_cast; ring)
    · refine ⟨?_, ?_, ?_⟩ <;> (apply hmk_eq <;> (push_cast; ring))
    · apply hmk_eq <;> (push_cast; ring)
  have hWord : ∀ (ws : List ℤ) (s : StateQ4) (k : ℕ),
      BraidClosure.applyWord (mapState s) ws k = mapState (applyWordQ4 s ws k) := by
    intro ws
    induction ws with
    | nil => intro s k; rfl
    | cons w ws ih =>
      intro s k
      simp only [BraidClosure.applyWord, applyWordQ4, hCross]
      exact ih (applyCrossingQ4 s w k) (k + 1)
  have hPass : ∀ (word : List ℤ) (s : StateQ4),
      BraidClosure.onePass word (mapState s) = mapState (onePassQ4 word s) := by
    intro word s
    dsimp only [BraidClosure.onePass, onePassQ4]
    rw [hWord]
    dsimp only [mapState]
    split_ifs <;>
      simp only [List.map_append, List.map_cons, List.map_nil, BraidClosure.State.mk.injEq,
        List.append_cancel_left_eq, List.cons.injEq, and_true, true_and, q4ToR3]
    · refine ⟨?_, ?_⟩ <;> (apply hmk_eq <;> (push_cast; ring))
    · refine ⟨?_, ?_, ?_⟩ <;> (apply hmk_eq <;> (push_cast; ring))
  have hIter : ∀ (word : List ℤ) (fuel : ℕ) (s : StateQ4),
      BraidClosure.iterate word fuel (mapState s) = mapState (iterateQ4 word fuel s) := by
    intro word fuel
    induction fuel with
    | zero => intro s; rfl
    | succ f ih =>
      intro s
      simp only [BraidClosure.iterate, iterateQ4, hPass]
      dsimp only [mapState]
      split_ifs
      · rfl
      · exact ih (onePassQ4 word s)
  have hConwayQ4 : conwayKnot.vertices = conwayQ4.map q4ToR3 := by
    dsimp only [conwayKnot, braidClosure, conwayQ4, braidClosureQ4]
    have hlen : conwayBraidWord.length ≠ 0 := by decide
    simp only [hlen, ↓reduceIte]
    have hinit : ({ pos := 1, vertices := [BraidClosure.mkR3 1 0 0] } : BraidClosure.State) =
        mapState { pos := 1, vertices := [(4, 0, 0)] } := by
      dsimp only [mapState, q4ToR3, List.map_cons, List.map_nil]
      congr 2
      apply hmk_eq <;> norm_num
    rw [hinit, hIter]

  let V := conwayQ4
  have hQlen : conwayQ4.length = 78 := by decide
  have hVlen : conwayKnot.vertices.length = 78 := by
    rw [hConwayQ4, List.length_map, hQlen]
  have hVne : conwayKnot.vertices.length ≠ 0 := by omega
  have hVget : ∀ (idx : ℕ) (hidx : idx < conwayKnot.vertices.length),
      conwayKnot.vertices[idx]'hidx = q4ToR3 (V.getD idx (0, 0, 0)) := by
    intro idx hidx
    have hidxQ : idx < conwayQ4.length := by omega
    dsimp only [V]
    rw [List.getD_eq_getElem conwayQ4 (0, 0, 0) hidxQ]
    revert hidx
    rw [hConwayQ4]
    intro hidx
    exact List.getElem_map q4ToR3
  have hLin : ∀ (a b : ℝ) (u v : R3) (c : Fin 3),
      (a • u + b • v) c = a * u c + b * v c := by
    intro a b u v c
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  have hq4_0 : ∀ q : ℤ × ℤ × ℤ, (q4ToR3 q) 0 = (q.1 : ℝ) / 4 := fun _ => rfl
  have hq4_1 : ∀ q : ℤ × ℤ × ℤ, (q4ToR3 q) 1 = (q.2.1 : ℝ) / 4 := fun _ => rfl
  have hq4_2 : ∀ q : ℤ × ℤ × ℤ, (q4ToR3 q) 2 = (q.2.2 : ℝ) / 4 := fun _ => rfl
  have hPlAt : ∀ (i : ℕ) (α : ℝ), i < 78 → 0 ≤ α → α < 1 →
      plCurve conwayKnot.vertices ((i : ℝ) + α) =
        (1 - α) • q4ToR3 (V.getD i (0, 0, 0)) +
          α • q4ToR3 (V.getD ((i + 1) % 78) (0, 0, 0)) := by
    intro i α hi hα0 hα1
    have hiR0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    have hiR77 : (i : ℝ) ≤ 77 := by exact_mod_cast (by omega : i ≤ 77)
    have hfl1 : Int.floor (((i : ℝ) + α) / (conwayKnot.vertices.length : ℝ)) = 0 := by
      rw [hVlen]; push_cast
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have hs : ((i : ℝ) + α) - (conwayKnot.vertices.length : ℝ) *
        (Int.floor (((i : ℝ) + α) / (conwayKnot.vertices.length : ℝ)) : ℝ) = (i : ℝ) + α := by
      rw [hfl1]; ring
    have hfl2 : Int.floor ((i : ℝ) + α) = (i : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    unfold plCurve
    simp only [hVne, ↓reduceDIte]
    rw [hVget, hVget, hs, hfl2, Int.toNat_natCast, add_sub_cancel_left, hVlen, Nat.mod_eq_of_lt hi]
  have hPlIco : ∀ s ∈ Set.Ico (0 : ℝ) (conwayKnot.vertices.length : ℝ),
      ∃ i : ℕ, ∃ α : ℝ, i < 78 ∧ 0 ≤ α ∧ α < 1 ∧ s = (i : ℝ) + α ∧
        plCurve conwayKnot.vertices s =
          (1 - α) • q4ToR3 (V.getD i (0, 0, 0)) +
            α • q4ToR3 (V.getD ((i + 1) % 78) (0, 0, 0)) := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hs78 : s < 78 := by have := hs.2; rw [hVlen] at this; exact_mod_cast this
    let m : ℤ := Int.floor s
    let i : ℕ := m.toNat
    have hm0 : 0 ≤ m := Int.floor_nonneg.mpr hs0
    have hm78 : m < 78 := Int.floor_lt.mpr (by push_cast; linarith)
    have him : (i : ℤ) = m := Int.toNat_of_nonneg hm0
    have hi78 : i < 78 := by omega
    have hiR : (i : ℝ) = (m : ℝ) := by exact_mod_cast him
    let α : ℝ := s - (i : ℝ)
    have hα0 : 0 ≤ α := by have := Int.floor_le s; dsimp only [α]; linarith
    have hα1 : α < 1 := by have := Int.lt_floor_add_one s; dsimp only [α]; linarith
    have hs_eq : s = (i : ℝ) + α := by dsimp only [α]; ring
    refine ⟨i, α, hi78, hα0, hα1, hs_eq, ?_⟩
    rw [hs_eq]
    exact hPlAt i α hi78 hα0 hα1

  have hAdjContra3D : ∀ (A B C : ℤ × ℤ × ℤ) (γ δ : ℝ),
      0 < (B.1 - A.1) * (B.1 - A.1) + (B.2.1 - A.2.1) * (B.2.1 - A.2.1) + (B.2.2 - A.2.2) * (B.2.2 - A.2.2) →
      (0 < ((B.2.1 - A.2.1) * (C.2.2 - B.2.2) - (B.2.2 - A.2.2) * (C.2.1 - B.2.1)) ^ 2 +
           ((B.2.2 - A.2.2) * (C.1 - B.1) - (B.1 - A.1) * (C.2.2 - B.2.2)) ^ 2 +
           ((B.1 - A.1) * (C.2.1 - B.2.1) - (B.2.1 - A.2.1) * (C.1 - B.1)) ^ 2 ∨
       0 < (B.1 - A.1) * (C.1 - B.1) + (B.2.1 - A.2.1) * (C.2.1 - B.2.1) + (B.2.2 - A.2.2) * (C.2.2 - B.2.2)) →
      γ < 1 → 0 ≤ δ →
      (1 - γ) * (A.1 : ℝ) + γ * (B.1 : ℝ) = (1 - δ) * (B.1 : ℝ) + δ * (C.1 : ℝ) →
      (1 - γ) * (A.2.1 : ℝ) + γ * (B.2.1 : ℝ) = (1 - δ) * (B.2.1 : ℝ) + δ * (C.2.1 : ℝ) →
      (1 - γ) * (A.2.2 : ℝ) + γ * (B.2.2 : ℝ) = (1 - δ) * (B.2.2 : ℝ) + δ * (C.2.2 : ℝ) →
      False := by
    intro A B C γ δ hlen2 hturn hγ1 hδ0 hx hy hz
    let dx1 : ℝ := (B.1 : ℝ) - (A.1 : ℝ)
    let dy1 : ℝ := (B.2.1 : ℝ) - (A.2.1 : ℝ)
    let dz1 : ℝ := (B.2.2 : ℝ) - (A.2.2 : ℝ)
    let dx2 : ℝ := (C.1 : ℝ) - (B.1 : ℝ)
    let dy2 : ℝ := (C.2.1 : ℝ) - (B.2.1 : ℝ)
    let dz2 : ℝ := (C.2.2 : ℝ) - (B.2.2 : ℝ)
    have hlenR : 0 < dx1 * dx1 + dy1 * dy1 + dz1 * dz1 := by
      dsimp only [dx1, dy1, dz1]; exact_mod_cast hlen2
    have hx' : (1 - γ) * dx1 + δ * dx2 = 0 := by dsimp only [dx1, dx2]; linarith
    have hy' : (1 - γ) * dy1 + δ * dy2 = 0 := by dsimp only [dy1, dy2]; linarith
    have hz' : (1 - γ) * dz1 + δ * dz2 = 0 := by dsimp only [dz1, dz2]; linarith
    by_cases hδz : δ = 0
    · subst hδz
      have hsq : (1 - γ) ^ 2 * (dx1 * dx1 + dy1 * dy1 + dz1 * dz1) = 0 := by
        have hx0 : (1 - γ) * dx1 = 0 := by linarith
        have hy0 : (1 - γ) * dy1 = 0 := by linarith
        have hz0 : (1 - γ) * dz1 = 0 := by linarith
        calc (1 - γ) ^ 2 * (dx1 * dx1 + dy1 * dy1 + dz1 * dz1)
            = ((1 - γ) * dx1) * ((1 - γ) * dx1) + ((1 - γ) * dy1) * ((1 - γ) * dy1) +
              ((1 - γ) * dz1) * ((1 - γ) * dz1) := by ring
          _ = 0 := by rw [hx0, hy0, hz0]; ring
      have h1γ : 0 < (1 - γ) ^ 2 := sq_pos_of_pos (by linarith)
      nlinarith
    · have hδpos : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hδz)
      rcases hturn with hcrossZ | hdotZ
      · have hcrossR : 0 < (dy1 * dz2 - dz1 * dy2) ^ 2 + (dz1 * dx2 - dx1 * dz2) ^ 2 + (dx1 * dy2 - dy1 * dx2) ^ 2 := by
          dsimp only [dx1, dy1, dz1, dx2, dy2, dz2]; exact_mod_cast hcrossZ
        have hc1 : ((1 - γ) * δ) * (dy1 * dz2 - dz1 * dy2) = 0 := by
          calc ((1 - γ) * δ) * (dy1 * dz2 - dz1 * dy2)
              = ((1 - γ) * dy1 + δ * dy2) * (δ * dz2) - ((1 - γ) * dz1 + δ * dz2) * (δ * dy2) := by ring
            _ = 0 := by rw [hy', hz']; ring
        have hc2 : ((1 - γ) * δ) * (dz1 * dx2 - dx1 * dz2) = 0 := by
          calc ((1 - γ) * δ) * (dz1 * dx2 - dx1 * dz2)
              = ((1 - γ) * dz1 + δ * dz2) * (δ * dx2) - ((1 - γ) * dx1 + δ * dx2) * (δ * dz2) := by ring
            _ = 0 := by rw [hz', hx']; ring
        have hc3 : ((1 - γ) * δ) * (dx1 * dy2 - dy1 * dx2) = 0 := by
          calc ((1 - γ) * δ) * (dx1 * dy2 - dy1 * dx2)
              = ((1 - γ) * dx1 + δ * dx2) * (δ * dy2) - ((1 - γ) * dy1 + δ * dy2) * (δ * dx2) := by ring
            _ = 0 := by rw [hx', hy']; ring
        have hpos2 : 0 < ((1 - γ) * δ) ^ 2 := sq_pos_of_pos (mul_pos (by linarith) hδpos)
        have hcsq : ((1 - γ) * δ) ^ 2 * ((dy1 * dz2 - dz1 * dy2) ^ 2 + (dz1 * dx2 - dx1 * dz2) ^ 2 + (dx1 * dy2 - dy1 * dx2) ^ 2) = 0 := by
          calc ((1 - γ) * δ) ^ 2 * ((dy1 * dz2 - dz1 * dy2) ^ 2 + (dz1 * dx2 - dx1 * dz2) ^ 2 + (dx1 * dy2 - dy1 * dx2) ^ 2)
              = (((1 - γ) * δ) * (dy1 * dz2 - dz1 * dy2)) ^ 2 +
                (((1 - γ) * δ) * (dz1 * dx2 - dx1 * dz2)) ^ 2 +
                (((1 - γ) * δ) * (dx1 * dy2 - dy1 * dx2)) ^ 2 := by ring
            _ = 0 := by rw [hc1, hc2, hc3]; ring
        nlinarith
      · have hdotR : 0 < dx1 * dx2 + dy1 * dy2 + dz1 * dz2 := by
          dsimp only [dx1, dy1, dz1, dx2, dy2, dz2]; exact_mod_cast hdotZ
        have hsum : δ * (dx1 * dx2 + dy1 * dy2 + dz1 * dz2) + (1 - γ) * (dx1 * dx1 + dy1 * dy1 + dz1 * dz1) = 0 := by
          calc δ * (dx1 * dx2 + dy1 * dy2 + dz1 * dz2) + (1 - γ) * (dx1 * dx1 + dy1 * dy1 + dz1 * dz1)
              = dx1 * ((1 - γ) * dx1 + δ * dx2) + dy1 * ((1 - γ) * dy1 + δ * dy2) +
                dz1 * ((1 - γ) * dz1 + δ * dz2) := by ring
            _ = 0 := by rw [hx', hy', hz']; ring
        have hp1 : 0 < δ * (dx1 * dx2 + dy1 * dy2 + dz1 * dz2) := mul_pos hδpos hdotR
        have hp2 : 0 < (1 - γ) * (dx1 * dx1 + dy1 * dy1 + dz1 * dz1) := mul_pos (by linarith) hlenR
        linarith

  let fEdge : ℕ → ℕ × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) := fun i =>
    (i, V.getD i (0, 0, 0), V.getD ((i + 1) % 78) (0, 0, 0))
  have hLocal := conwayLocal3DOk_true
  dsimp only [conwayLocal3DOk] at hLocal
  have hNonAdj := conwayNonAdj3DOk_true
  dsimp only [conwayNonAdj3DOk] at hNonAdj

  have hSimpleLe : ∀ (i j : ℕ) (α β : ℝ),
      i < 78 → j < 78 → i ≤ j →
      0 ≤ α → α < 1 → 0 ≤ β → β < 1 →
      (1 - α) • q4ToR3 (V.getD i (0, 0, 0)) +
          α • q4ToR3 (V.getD ((i + 1) % 78) (0, 0, 0)) =
        (1 - β) • q4ToR3 (V.getD j (0, 0, 0)) +
          β • q4ToR3 (V.getD ((j + 1) % 78) (0, 0, 0)) →
      i = j ∧ α = β := by
    intro i j α β hi hj hle hα0 hα1 hβ0 hβ1 hEq
    let Pi := V.getD i (0, 0, 0)
    let Qi := V.getD ((i + 1) % 78) (0, 0, 0)
    let Pj := V.getD j (0, 0, 0)
    let Qj := V.getD ((j + 1) % 78) (0, 0, 0)
    have hx : (1 - α) * (Pi.1 : ℝ) + α * (Qi.1 : ℝ) = (1 - β) * (Pj.1 : ℝ) + β * (Qj.1 : ℝ) := by
      have h0 := congrArg (fun v : R3 => v 0) hEq
      simp only [hLin, hq4_0] at h0; dsimp only [Pi, Qi, Pj, Qj]; linarith
    have hy : (1 - α) * (Pi.2.1 : ℝ) + α * (Qi.2.1 : ℝ) = (1 - β) * (Pj.2.1 : ℝ) + β * (Qj.2.1 : ℝ) := by
      have h1 := congrArg (fun v : R3 => v 1) hEq
      simp only [hLin, hq4_1] at h1; dsimp only [Pi, Qi, Pj, Qj]; linarith
    have hz : (1 - α) * (Pi.2.2 : ℝ) + α * (Qi.2.2 : ℝ) = (1 - β) * (Pj.2.2 : ℝ) + β * (Qj.2.2 : ℝ) := by
      have h2 := congrArg (fun v : R3 => v 2) hEq
      simp only [hLin, hq4_2] at h2; dsimp only [Pi, Qi, Pj, Qj]; linarith
    by_cases hij_eq : i = j
    · subst hij_eq
      refine ⟨rfl, ?_⟩
      have hloc_i := (List.all_eq_true.mp hLocal) i (List.mem_range.mpr hi)
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hloc_i
      have hlenR : 0 < ((Qi.1 : ℝ) - (Pi.1 : ℝ)) ^ 2 + ((Qi.2.1 : ℝ) - (Pi.2.1 : ℝ)) ^ 2 + ((Qi.2.2 : ℝ) - (Pi.2.2 : ℝ)) ^ 2 := by
        have hcast : (0 : ℝ) < (((Qi.1 - Pi.1) * (Qi.1 - Pi.1) + (Qi.2.1 - Pi.2.1) * (Qi.2.1 - Pi.2.1) + (Qi.2.2 - Pi.2.2) * (Qi.2.2 - Pi.2.2) : ℤ) : ℝ) := by
          dsimp only [Pi, Qi, V]; exact_mod_cast hloc_i.1
        push_cast at hcast; linarith
      have hdx : (α - β) * ((Qi.1 : ℝ) - (Pi.1 : ℝ)) = 0 := by dsimp only [Pi, Qi, Pj, Qj] at hx ⊢; linarith
      have hdy : (α - β) * ((Qi.2.1 : ℝ) - (Pi.2.1 : ℝ)) = 0 := by dsimp only [Pi, Qi, Pj, Qj] at hy ⊢; linarith
      have hdz : (α - β) * ((Qi.2.2 : ℝ) - (Pi.2.2 : ℝ)) = 0 := by dsimp only [Pi, Qi, Pj, Qj] at hz ⊢; linarith
      have hsq : (α - β) ^ 2 * (((Qi.1 : ℝ) - (Pi.1 : ℝ)) ^ 2 + ((Qi.2.1 : ℝ) - (Pi.2.1 : ℝ)) ^ 2 + ((Qi.2.2 : ℝ) - (Pi.2.2 : ℝ)) ^ 2) = 0 := by
        calc (α - β) ^ 2 * (((Qi.1 : ℝ) - (Pi.1 : ℝ)) ^ 2 + ((Qi.2.1 : ℝ) - (Pi.2.1 : ℝ)) ^ 2 + ((Qi.2.2 : ℝ) - (Pi.2.2 : ℝ)) ^ 2)
            = ((α - β) * ((Qi.1 : ℝ) - (Pi.1 : ℝ))) ^ 2 +
              ((α - β) * ((Qi.2.1 : ℝ) - (Pi.2.1 : ℝ))) ^ 2 +
              ((α - β) * ((Qi.2.2 : ℝ) - (Pi.2.2 : ℝ))) ^ 2 := by ring
          _ = 0 := by rw [hdx, hdy, hdz]; ring
      have hab0 : (α - β) ^ 2 ≤ 0 := by nlinarith
      have hab_sq : (α - β) ^ 2 = 0 := le_antisymm hab0 (sq_nonneg _)
      linarith [sq_eq_zero_iff.mp hab_sq]
    · exfalso
      have hij_lt : i < j := lt_of_le_of_ne hle hij_eq
      by_cases hj_succ : j = i + 1
      · subst hj_succ
        have hloc_i := (List.all_eq_true.mp hLocal) i (List.mem_range.mpr hi)
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hloc_i
        have hm1 : (i + 1) % 78 = i + 1 := Nat.mod_eq_of_lt hj
        have hQi : Qi = Pj := by dsimp only [Qi, Pj]; rw [hm1]
        have hQj : Qj = V.getD ((i + 2) % 78) (0, 0, 0) := rfl
        rw [← hQi] at hx hy hz
        have hturn' : 0 < ((Qi.2.1 - Pi.2.1) * (Qj.2.2 - Qi.2.2) - (Qi.2.2 - Pi.2.2) * (Qj.2.1 - Qi.2.1)) ^ 2 +
            ((Qi.2.2 - Pi.2.2) * (Qj.1 - Qi.1) - (Qi.1 - Pi.1) * (Qj.2.2 - Qi.2.2)) ^ 2 +
            ((Qi.1 - Pi.1) * (Qj.2.1 - Qi.2.1) - (Qi.2.1 - Pi.2.1) * (Qj.1 - Qi.1)) ^ 2 ∨
            0 < (Qi.1 - Pi.1) * (Qj.1 - Qi.1) + (Qi.2.1 - Pi.2.1) * (Qj.2.1 - Qi.2.1) + (Qi.2.2 - Pi.2.2) * (Qj.2.2 - Qi.2.2) := by
          rw [hQj]
          rcases hloc_i.2 with hc | hd
          · left; dsimp only [Pi, Qi, V]; simpa only [sq] using hc
          · right; dsimp only [Pi, Qi, V]; exact hd
        exact hAdjContra3D Pi Qi Qj α β hloc_i.1 hturn' hα1 hβ0 hx hy hz
      · by_cases hwrap : i = 0 ∧ j = 77
        · rcases hwrap with ⟨rfl, rfl⟩
          have h77 : 77 < 78 := by decide
          have hloc_77 := (List.all_eq_true.mp hLocal) 77 (List.mem_range.mpr h77)
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hloc_77
          have hturn' : 0 < ((Qj.2.1 - Pj.2.1) * (Qi.2.2 - Qj.2.2) - (Qj.2.2 - Pj.2.2) * (Qi.2.1 - Qj.2.1)) ^ 2 +
              ((Qj.2.2 - Pj.2.2) * (Qi.1 - Qj.1) - (Qj.1 - Pj.1) * (Qi.2.2 - Qj.2.2)) ^ 2 +
              ((Qj.1 - Pj.1) * (Qi.2.1 - Qj.2.1) - (Qj.2.1 - Pj.2.1) * (Qi.1 - Qj.1)) ^ 2 ∨
              0 < (Qj.1 - Pj.1) * (Qi.1 - Qj.1) + (Qj.2.1 - Pj.2.1) * (Qi.2.1 - Qj.2.1) + (Qj.2.2 - Pj.2.2) * (Qi.2.2 - Qj.2.2) := by
            rcases hloc_77.2 with hc | hd
            · left; dsimp only [Pj, Qj, Qi, V]; simpa only [sq] using hc
            · right; dsimp only [Pj, Qj, Qi, V]; exact hd
          exact hAdjContra3D Pj Qj Qi β α hloc_77.1 hturn' hβ1 hα0 hx.symm hy.symm hz.symm
        · have hmod1 : (i + 1) % 78 ≠ j := by omega
          have hmod2 : (j + 1) % 78 ≠ i := by omega
          have he1 : fEdge i ∈ conwayEdges3D := List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
          have he2 : fEdge j ∈ conwayEdges3D := List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
          have hpair := (List.all_eq_true.mp ((List.all_eq_true.mp hNonAdj) (fEdge i) he1)) (fEdge j) he2
          dsimp only [fEdge] at hpair
          have hcond : decide (i < j ∧ (i + 1) % 78 ≠ j ∧ (j + 1) % 78 ≠ i) = true :=
            decide_eq_true ⟨hij_lt, hmod1, hmod2⟩
          simp only [hcond, ↓reduceIte, List.any_eq_true, decide_eq_true_eq] at hpair
          rcases hpair with ⟨L, _, hL⟩
          let m : ℤ := max (L.1 * Pi.1 + L.2.1 * Pi.2.1 + L.2.2 * Pi.2.2)
                           (L.1 * Qi.1 + L.2.1 * Qi.2.1 + L.2.2 * Qi.2.2)
          have hu1Z : L.1 * Pi.1 + L.2.1 * Pi.2.1 + L.2.2 * Pi.2.2 ≤ m := le_max_left _ _
          have hu2Z : L.1 * Qi.1 + L.2.1 * Qi.2.1 + L.2.2 * Qi.2.2 ≤ m := le_max_right _ _
          have hL' : m < min (L.1 * Pj.1 + L.2.1 * Pj.2.1 + L.2.2 * Pj.2.2)
                             (L.1 * Qj.1 + L.2.1 * Qj.2.1 + L.2.2 * Qj.2.2) := hL
          have hv1Z : m + 1 ≤ L.1 * Pj.1 + L.2.1 * Pj.2.1 + L.2.2 * Pj.2.2 := by omega
          have hv2Z : m + 1 ≤ L.1 * Qj.1 + L.2.1 * Qj.2.1 + L.2.2 * Qj.2.2 := by omega
          have hu1 : (L.1 : ℝ) * (Pi.1 : ℝ) + (L.2.1 : ℝ) * (Pi.2.1 : ℝ) + (L.2.2 : ℝ) * (Pi.2.2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hu1Z
          have hu2 : (L.1 : ℝ) * (Qi.1 : ℝ) + (L.2.1 : ℝ) * (Qi.2.1 : ℝ) + (L.2.2 : ℝ) * (Qi.2.2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hu2Z
          have hv1 : (m : ℝ) + 1 ≤ (L.1 : ℝ) * (Pj.1 : ℝ) + (L.2.1 : ℝ) * (Pj.2.1 : ℝ) + (L.2.2 : ℝ) * (Pj.2.2 : ℝ) := by exact_mod_cast hv1Z
          have hv2 : (m : ℝ) + 1 ≤ (L.1 : ℝ) * (Qj.1 : ℝ) + (L.2.1 : ℝ) * (Qj.2.1 : ℝ) + (L.2.2 : ℝ) * (Qj.2.2 : ℝ) := by exact_mod_cast hv2Z
          have heqL :
              (1 - α) * ((L.1 : ℝ) * (Pi.1 : ℝ) + (L.2.1 : ℝ) * (Pi.2.1 : ℝ) + (L.2.2 : ℝ) * (Pi.2.2 : ℝ)) +
                α * ((L.1 : ℝ) * (Qi.1 : ℝ) + (L.2.1 : ℝ) * (Qi.2.1 : ℝ) + (L.2.2 : ℝ) * (Qi.2.2 : ℝ)) =
              (1 - β) * ((L.1 : ℝ) * (Pj.1 : ℝ) + (L.2.1 : ℝ) * (Pj.2.1 : ℝ) + (L.2.2 : ℝ) * (Pj.2.2 : ℝ)) +
                β * ((L.1 : ℝ) * (Qj.1 : ℝ) + (L.2.1 : ℝ) * (Qj.2.1 : ℝ) + (L.2.2 : ℝ) * (Qj.2.2 : ℝ)) := by
            calc (1 - α) * ((L.1 : ℝ) * (Pi.1 : ℝ) + (L.2.1 : ℝ) * (Pi.2.1 : ℝ) + (L.2.2 : ℝ) * (Pi.2.2 : ℝ)) +
                  α * ((L.1 : ℝ) * (Qi.1 : ℝ) + (L.2.1 : ℝ) * (Qi.2.1 : ℝ) + (L.2.2 : ℝ) * (Qi.2.2 : ℝ))
                = (L.1 : ℝ) * ((1 - α) * (Pi.1 : ℝ) + α * (Qi.1 : ℝ)) +
                  (L.2.1 : ℝ) * ((1 - α) * (Pi.2.1 : ℝ) + α * (Qi.2.1 : ℝ)) +
                  (L.2.2 : ℝ) * ((1 - α) * (Pi.2.2 : ℝ) + α * (Qi.2.2 : ℝ)) := by ring
              _ = (L.1 : ℝ) * ((1 - β) * (Pj.1 : ℝ) + β * (Qj.1 : ℝ)) +
                  (L.2.1 : ℝ) * ((1 - β) * (Pj.2.1 : ℝ) + β * (Qj.2.1 : ℝ)) +
                  (L.2.2 : ℝ) * ((1 - β) * (Pj.2.2 : ℝ) + β * (Qj.2.2 : ℝ)) := by rw [hx, hy, hz]
              _ = (1 - β) * ((L.1 : ℝ) * (Pj.1 : ℝ) + (L.2.1 : ℝ) * (Pj.2.1 : ℝ) + (L.2.2 : ℝ) * (Pj.2.2 : ℝ)) +
                  β * ((L.1 : ℝ) * (Qj.1 : ℝ) + (L.2.1 : ℝ) * (Qj.2.1 : ℝ) + (L.2.2 : ℝ) * (Qj.2.2 : ℝ)) := by ring
          have h1 := mul_le_mul_of_nonneg_left hu1 (by linarith : (0 : ℝ) ≤ 1 - α)
          have h2 := mul_le_mul_of_nonneg_left hu2 hα0
          have h3 := mul_le_mul_of_nonneg_left hv1 (by linarith : (0 : ℝ) ≤ 1 - β)
          have h4 := mul_le_mul_of_nonneg_left hv2 hβ0
          linarith

  intro s t hs ht hEq
  obtain ⟨i, α, hi, hα0, hα1, hs_eq, hps⟩ := hPlIco s hs
  obtain ⟨j, β, hj, hβ0, hβ1, ht_eq, hpt⟩ := hPlIco t ht
  rw [hps, hpt] at hEq
  rcases Nat.le_total i j with hle | hle
  · obtain ⟨rfl, rfl⟩ := hSimpleLe i j α β hi hj hle hα0 hα1 hβ0 hβ1 hEq
    rw [hs_eq, ht_eq]
  · obtain ⟨rfl, rfl⟩ := hSimpleLe j i β α hj hi hle hβ0 hβ1 hα0 hα1 hEq.symm
    rw [hs_eq, ht_eq]
