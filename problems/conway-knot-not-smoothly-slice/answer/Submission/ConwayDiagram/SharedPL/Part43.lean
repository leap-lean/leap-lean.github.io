import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part02

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem grid_disk_perim_graph_and_loop : ∀ (M O_B : Set R3) (m : ℕ) (V : CombMan3) (f_V : GridVert m → Fin V.n)
      (tris_bdry : List (Finset (Fin V.n))),
      IsValidCombMan3 M V →
      IsValidGridDiskMap M O_B m V f_V →
      (∀ f : Finset (Fin V.n), f ∈ tris_bdry ↔ V.isBdryFace f) →
      ∃ (Z₀ : Finset (Fin V.n)) (Z_edges : List (Finset (Fin V.n))),
        Z₀.Nonempty ∧
        Z₀ ⊆ surf2Verts V.n tris_bdry ∧
        IsSimpleGraphConn Z₀ Z_edges ∧
        (∀ e ∈ Z_edges, e.card = 2 ∧ e ⊆ Z₀ ∧ ∃ f ∈ tris_bdry, e ⊆ f) ∧
        (∀ f_b : Finset (Fin V.n), V.isBdryFace f_b → (f_b ∩ Z₀).Nonempty →
          f_b ∈ V.oldBdry ∧ V.geomMap '' (simplexCarrier V.n f_b) ⊆ O_B) ∧
        (∀ (N_K : ℕ) (emb : Fin V.n → Fin N_K),
          ContinuousOn
            (fun t : ℝ => gridDiskBary m (emb ∘ f_V) (sqPerimParam 1 (8 * t)))
            (Set.Icc (0 : ℝ) 1) ∧
          gridDiskBary m (emb ∘ f_V) (sqPerimParam 1 (8 * (0 : ℝ))) =
            gridDiskBary m (emb ∘ f_V) (sqPerimParam 1 (8 * (1 : ℝ))) ∧
          (∀ (ι_K : (Fin N_K → ℝ) →ₗ[ℝ] (Fin V.n → ℝ)),
            (∀ v : Fin V.n, ι_K (Pi.single (emb v) (1 : ℝ)) = Pi.single v (1 : ℝ)) →
            ∀ t : ℝ,
              ι_K (gridDiskBary m (emb ∘ f_V) (sqPerimParam 1 (8 * t))) =
                gridDiskBary m f_V (sqPerimParam 1 (8 * t))) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1,
            ∃ s : Finset (Fin V.n),
              s.Nonempty ∧ s.card ≤ 2 ∧ s ⊆ Z₀ ∧ (∃ f₀ ∈ tris_bdry, s ⊆ f₀) ∧
              gridDiskBary m (emb ∘ f_V) (sqPerimParam 1 (8 * t)) ∈
                simplexCarrier N_K (s.image emb))) :=
by
  intro M O_B m V f_V tris_bdry hValid_V hDisk_V hMem_V
  have hOldBdry_V : ∀ f ∈ V.oldBdry,
      V.isBdryFace f ∧ V.geomMap '' (simplexCarrier V.n f) ⊆ M \ interior M :=
    hValid_V.2.2.2.2.2.2.2.2.2.2
  rcases hDisk_V with ⟨hm, _, hVertOld, hHorizOld, hVertEdgeOld, hFaceOB, _⟩
  let bdryGridVerts : Finset (GridVert m) :=
    Finset.univ.filter (fun u : GridVert m =>
      u.1.val = 0 ∨ u.1.val = 2 * m ∨ u.2.val = 0 ∨ u.2.val = 2 * m)
  let Z₀ : Finset (Fin V.n) := bdryGridVerts.image f_V
  have hMemZ₀ : ∀ v : Fin V.n, v ∈ Z₀ ↔ ∃ u : GridVert m, isGridBdryVert m u ∧ f_V u = v := by
    intro v
    simp only [Z₀, bdryGridVerts, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, isGridBdryVert]
  have hInZ₀ : ∀ u : GridVert m, isGridBdryVert m u → f_V u ∈ Z₀ :=
    fun u hu => (hMemZ₀ (f_V u)).mpr ⟨u, hu, rfl⟩
  let u₀0 : GridVert m := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let γ_bot : Fin (2 * m + 1) → GridVert m := fun r => (r, ⟨0, by omega⟩)
  let γ_top : Fin (2 * m + 1) → GridVert m := fun r => (r, ⟨2 * m, by omega⟩)
  let γ_left : Fin (2 * m + 1) → GridVert m := fun r => (⟨0, by omega⟩, r)
  let γ_right : Fin (2 * m + 1) → GridVert m := fun r => (⟨2 * m, by omega⟩, r)
  have hBdry_bot : ∀ r : Fin (2 * m + 1), isGridBdryVert m (γ_bot r) :=
    fun _ => Or.inr (Or.inr (Or.inl rfl))
  have hBdry_top : ∀ r : Fin (2 * m + 1), isGridBdryVert m (γ_top r) :=
    fun _ => Or.inr (Or.inr (Or.inr rfl))
  have hBdry_left : ∀ r : Fin (2 * m + 1), isGridBdryVert m (γ_left r) :=
    fun _ => Or.inl rfl
  have hBdry_right : ∀ r : Fin (2 * m + 1), isGridBdryVert m (γ_right r) :=
    fun _ => Or.inr (Or.inl rfl)
  let sideStep : (Fin (2 * m + 1) → GridVert m) → Fin (2 * m) → Finset (Fin V.n) :=
    fun γ k => {f_V (γ ⟨k.val, by omega⟩), f_V (γ ⟨k.val + 1, by omega⟩)}
  let rawEdges : List (Finset (Fin V.n)) :=
    (List.finRange (2 * m)).map (sideStep γ_bot) ++
    (List.finRange (2 * m)).map (sideStep γ_top) ++
    (List.finRange (2 * m)).map (sideStep γ_left) ++
    (List.finRange (2 * m)).map (sideStep γ_right)
  let Z_edges : List (Finset (Fin V.n)) :=
    rawEdges.filter (fun e => decide (e.card = 2))
  have hPairSubZ₀ : ∀ (γ : Fin (2 * m + 1) → GridVert m),
      (∀ r : Fin (2 * m + 1), isGridBdryVert m (γ r)) →
      ∀ k : Fin (2 * m), sideStep γ k ⊆ Z₀ := by
    intro γ hγ k v hv
    rcases Finset.mem_insert.mp hv with rfl | hv1
    · exact hInZ₀ _ (hγ _)
    · rw [Finset.mem_singleton.mp hv1]
      exact hInZ₀ _ (hγ _)
  have hBotTri : ∀ k : Fin (2 * m),
      sideStep γ_bot k ⊆ Z₀ ∧ ∃ f ∈ tris_bdry, sideStep γ_bot k ⊆ f := by
    intro k
    refine ⟨hPairSubZ₀ γ_bot hBdry_bot k, ?_⟩
    obtain ⟨f_b, hf_old, hsub⟩ := (hHorizOld k.val (by omega)).1
    exact ⟨f_b, (hMem_V f_b).mpr (hOldBdry_V f_b hf_old).1, hsub⟩
  have hTopTri : ∀ k : Fin (2 * m),
      sideStep γ_top k ⊆ Z₀ ∧ ∃ f ∈ tris_bdry, sideStep γ_top k ⊆ f := by
    intro k
    refine ⟨hPairSubZ₀ γ_top hBdry_top k, ?_⟩
    obtain ⟨f_b, hf_old, hsub⟩ := (hHorizOld k.val (by omega)).2
    exact ⟨f_b, (hMem_V f_b).mpr (hOldBdry_V f_b hf_old).1, hsub⟩
  have hLeftTri : ∀ k : Fin (2 * m),
      sideStep γ_left k ⊆ Z₀ ∧ ∃ f ∈ tris_bdry, sideStep γ_left k ⊆ f := by
    intro k
    refine ⟨hPairSubZ₀ γ_left hBdry_left k, ?_⟩
    obtain ⟨f_b, hf_old, hsub⟩ := (hVertEdgeOld k.val (by omega)).1
    exact ⟨f_b, (hMem_V f_b).mpr (hOldBdry_V f_b hf_old).1, hsub⟩
  have hRightTri : ∀ k : Fin (2 * m),
      sideStep γ_right k ⊆ Z₀ ∧ ∃ f ∈ tris_bdry, sideStep γ_right k ⊆ f := by
    intro k
    refine ⟨hPairSubZ₀ γ_right hBdry_right k, ?_⟩
    obtain ⟨f_b, hf_old, hsub⟩ := (hVertEdgeOld k.val (by omega)).2
    exact ⟨f_b, (hMem_V f_b).mpr (hOldBdry_V f_b hf_old).1, hsub⟩
  have hZ₀_ne : Z₀.Nonempty := ⟨f_V u₀0, hInZ₀ u₀0 (Or.inl rfl)⟩
  have hZ₀_sub : Z₀ ⊆ surf2Verts V.n tris_bdry := by
    intro v hv
    rcases (hMemZ₀ v).mp hv with ⟨u, hb_u, rfl⟩
    obtain ⟨f_b, hf_old, hv_fb⟩ := hVertOld u hb_u
    rw [surf2Verts, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, f_b, (hMem_V f_b).mpr (hOldBdry_V f_b hf_old).1, hv_fb⟩
  have hZ_edges_props : ∀ e ∈ Z_edges, e.card = 2 ∧ e ⊆ Z₀ ∧ ∃ f ∈ tris_bdry, e ⊆ f := by
    intro e he
    rcases List.mem_filter.mp he with ⟨he_raw, hcard_dec⟩
    refine ⟨of_decide_eq_true hcard_dec, ?_⟩
    dsimp only [rawEdges] at he_raw
    rcases List.mem_append.mp he_raw with h123 | h4
    · rcases List.mem_append.mp h123 with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨k, _, rfl⟩
          exact hBotTri k
        · rcases List.mem_map.mp h2 with ⟨k, _, rfl⟩
          exact hTopTri k
      · rcases List.mem_map.mp h3 with ⟨k, _, rfl⟩
        exact hLeftTri k
    · rcases List.mem_map.mp h4 with ⟨k, _, rfl⟩
      exact hRightTri k
  have hZ_oldB : ∀ f_b : Finset (Fin V.n), V.isBdryFace f_b → (f_b ∩ Z₀).Nonempty →
      f_b ∈ V.oldBdry ∧ V.geomMap '' (simplexCarrier V.n f_b) ⊆ O_B := by
    rintro f_b hf_b ⟨v, hv⟩
    rcases Finset.mem_inter.mp hv with ⟨hv_fb, hv_Z₀⟩
    rcases (hMemZ₀ v).mp hv_Z₀ with ⟨u, hb_u, rfl⟩
    exact hFaceOB f_b hf_b ⟨u, hb_u, hv_fb⟩
  let R_conn : Fin V.n → Fin V.n → Prop :=
    Relation.ReflTransGen (fun a b => ∃ c ∈ Z_edges, a ∈ c ∧ b ∈ c)
  have hR_symm : ∀ {a b : Fin V.n}, R_conn a b → R_conn b a := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      rcases hstep with ⟨c, hc, hx, hy⟩
      exact Relation.ReflTransGen.trans
        (Relation.ReflTransGen.single ⟨c, hc, hy, hx⟩) ih
  have hRawStep : ∀ {a b : Fin V.n}, ({a, b} : Finset (Fin V.n)) ∈ rawEdges → R_conn a b := by
    intro a b hmem
    by_cases hab : a = b
    · subst hab
      exact Relation.ReflTransGen.refl
    · have hcard : ({a, b} : Finset (Fin V.n)).card = 2 := Finset.card_pair hab
      have hz : ({a, b} : Finset (Fin V.n)) ∈ Z_edges :=
        List.mem_filter.mpr ⟨hmem, decide_eq_true hcard⟩
      exact Relation.ReflTransGen.single ⟨{a, b}, hz, by simp, by simp⟩
  have hChain : ∀ (γ : Fin (2 * m + 1) → GridVert m),
      (∀ k : Fin (2 * m), sideStep γ k ∈ rawEdges) →
      ∀ (n : ℕ) (hn : n < 2 * m + 1),
        R_conn (f_V (γ ⟨0, by omega⟩)) (f_V (γ ⟨n, hn⟩)) := by
    intro γ hγ n
    induction n with
    | zero =>
      intro _
      exact Relation.ReflTransGen.refl
    | succ n ih =>
      intro hn1
      have hn0 : n < 2 * m := by omega
      exact Relation.ReflTransGen.trans (ih (by omega)) (hRawStep (hγ ⟨n, hn0⟩))
  have hBotRaw : ∀ k : Fin (2 * m), sideStep γ_bot k ∈ rawEdges := by
    intro k
    simp only [rawEdges, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (List.mem_map_of_mem (List.mem_finRange k))))
  have hTopRaw : ∀ k : Fin (2 * m), sideStep γ_top k ∈ rawEdges := by
    intro k
    simp only [rawEdges, List.mem_append]
    exact Or.inl (Or.inl (Or.inr (List.mem_map_of_mem (List.mem_finRange k))))
  have hLeftRaw : ∀ k : Fin (2 * m), sideStep γ_left k ∈ rawEdges := by
    intro k
    simp only [rawEdges, List.mem_append]
    exact Or.inl (Or.inr (List.mem_map_of_mem (List.mem_finRange k)))
  have hRightRaw : ∀ k : Fin (2 * m), sideStep γ_right k ∈ rawEdges := by
    intro k
    simp only [rawEdges, List.mem_append]
    exact Or.inr (List.mem_map_of_mem (List.mem_finRange k))
  have hConn_bot : ∀ r : Fin (2 * m + 1), R_conn (f_V u₀0) (f_V (γ_bot r)) :=
    fun r => hChain γ_bot hBotRaw r.val r.isLt
  have hConn_left : ∀ r : Fin (2 * m + 1), R_conn (f_V u₀0) (f_V (γ_left r)) :=
    fun r => hChain γ_left hLeftRaw r.val r.isLt
  have hConn_2m0 : R_conn (f_V u₀0) (f_V (⟨2 * m, by omega⟩, ⟨0, by omega⟩)) :=
    hConn_bot ⟨2 * m, by omega⟩
  have hConn_02m : R_conn (f_V u₀0) (f_V (⟨0, by omega⟩, ⟨2 * m, by omega⟩)) :=
    hConn_left ⟨2 * m, by omega⟩
  have hConn_top : ∀ r : Fin (2 * m + 1), R_conn (f_V u₀0) (f_V (γ_top r)) :=
    fun r => Relation.ReflTransGen.trans hConn_02m (hChain γ_top hTopRaw r.val r.isLt)
  have hConn_right : ∀ r : Fin (2 * m + 1), R_conn (f_V u₀0) (f_V (γ_right r)) :=
    fun r => Relation.ReflTransGen.trans hConn_2m0 (hChain γ_right hRightRaw r.val r.isLt)
  have hToBase : ∀ u : GridVert m, isGridBdryVert m u → R_conn (f_V u₀0) (f_V u) := by
    intro u hb
    rcases hb with hx0 | hx2m | hy0 | hy2m
    · have hu : u = γ_left u.2 := Prod.ext (Fin.ext hx0) rfl
      rw [hu]; exact hConn_left u.2
    · have hu : u = γ_right u.2 := Prod.ext (Fin.ext hx2m) rfl
      rw [hu]; exact hConn_right u.2
    · have hu : u = γ_bot u.1 := Prod.ext rfl (Fin.ext hy0)
      rw [hu]; exact hConn_bot u.1
    · have hu : u = γ_top u.1 := Prod.ext rfl (Fin.ext hy2m)
      rw [hu]; exact hConn_top u.1
  have hZ_conn : IsSimpleGraphConn Z₀ Z_edges := by
    refine ⟨hZ₀_ne, ?_⟩
    intro v₁ hv₁ v₂ hv₂
    rcases (hMemZ₀ v₁).mp hv₁ with ⟨u₁, hb₁, rfl⟩
    rcases (hMemZ₀ v₂).mp hv₂ with ⟨u₂, hb₂, rfl⟩
    exact Relation.ReflTransGen.trans (hR_symm (hToBase u₁ hb₁)) (hToBase u₂ hb₂)
  have hPerim01 : sqPerimParam 1 (8 * (0 : ℝ)) = sqPerimParam 1 (8 * (1 : ℝ)) := by
    unfold sqPerimParam
    norm_num
  have hPerim_u : ∀ t : ℝ, 0 ≤ t → t < 1 →
      (8 * t) - (8 * (1 : ℝ)) * (Int.floor ((8 * t) / (8 * (1 : ℝ))) : ℝ) = 8 * t := by
    intro t ht0 ht1
    have hdiv : (8 * t) / (8 * (1 : ℝ)) = t := by ring
    rw [hdiv]
    have hfl : Int.floor t = 0 := by
      rw [Int.floor_eq_iff]
      norm_num
      exact ⟨ht0, ht1⟩
    rw [hfl]
    ring
  have hPerim_q1 : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 4),
      sqPerimParam 1 (8 * t) = (1, -1 + 8 * t) := by
    rintro t ⟨ht0, ht14⟩
    unfold sqPerimParam
    have hr : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    simp only [hr, ↓reduceIte]
    rw [hPerim_u t ht0 (by linarith)]
    rcases lt_or_eq_of_le ht14 with hlt | rfl
    · have hu2 : 8 * t < 2 * (1 : ℝ) := by linarith
      simp only [hu2, ↓reduceIte]
    · norm_num
  have hPerim_q2 : ∀ t ∈ Set.Icc (1 / 4 : ℝ) (1 / 2),
      sqPerimParam 1 (8 * t) = (3 - 8 * t, 1) := by
    rintro t ⟨ht14, ht12⟩
    unfold sqPerimParam
    have hr : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    simp only [hr, ↓reduceIte]
    rw [hPerim_u t (by linarith) (by linarith)]
    have hnu2 : ¬ (8 * t < 2 * (1 : ℝ)) := by linarith
    rcases lt_or_eq_of_le ht12 with hlt | rfl
    · have hu4 : 8 * t < 4 * (1 : ℝ) := by linarith
      simp only [hnu2, hu4, ↓reduceIte]
      norm_num
    · norm_num
  have hPerim_q3 : ∀ t ∈ Set.Icc (1 / 2 : ℝ) (3 / 4),
      sqPerimParam 1 (8 * t) = (-1, 5 - 8 * t) := by
    rintro t ⟨ht12, ht34⟩
    unfold sqPerimParam
    have hr : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    simp only [hr, ↓reduceIte]
    rw [hPerim_u t (by linarith) (by linarith)]
    have hnu2 : ¬ (8 * t < 2 * (1 : ℝ)) := by linarith
    have hnu4 : ¬ (8 * t < 4 * (1 : ℝ)) := by linarith
    rcases lt_or_eq_of_le ht34 with hlt | rfl
    · have hu6 : 8 * t < 6 * (1 : ℝ) := by linarith
      simp only [hnu2, hnu4, hu6, ↓reduceIte]
      norm_num
    · norm_num
  have hPerim_q4 : ∀ t ∈ Set.Icc (3 / 4 : ℝ) 1,
      sqPerimParam 1 (8 * t) = (-7 + 8 * t, -1) := by
    rintro t ⟨ht34, ht1⟩
    rcases lt_or_eq_of_le ht1 with hlt | rfl
    · unfold sqPerimParam
      have hr : ¬ ((1 : ℝ) ≤ 0) := by norm_num
      simp only [hr, ↓reduceIte]
      rw [hPerim_u t (by linarith) hlt]
      have hnu2 : ¬ (8 * t < 2 * (1 : ℝ)) := by linarith
      have hnu4 : ¬ (8 * t < 4 * (1 : ℝ)) := by linarith
      have hnu6 : ¬ (8 * t < 6 * (1 : ℝ)) := by linarith
      simp only [hnu2, hnu4, hnu6, ↓reduceIte]
      norm_num
    · unfold sqPerimParam
      norm_num
  have hIccSplit : ∀ {a b c : ℝ}, a ≤ b → b ≤ c →
      Set.Icc a c = Set.Icc a b ∪ Set.Icc b c := by
    intro a b c hab hbc
    ext x
    simp only [Set.mem_Icc, Set.mem_union]
    constructor
    · rintro ⟨hxa, hxc⟩
      rcases le_total x b with hxb | hbx
      · exact Or.inl ⟨hxa, hxb⟩
      · exact Or.inr ⟨hbx, hxc⟩
    · rintro (⟨hxa, hxb⟩ | ⟨hbx, hxc⟩)
      · exact ⟨hxa, le_trans hxb hbc⟩
      · exact ⟨le_trans hab hbx, hxc⟩
  have hPerim_quarters : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t ∈ Set.Icc (0 : ℝ) (1 / 4) ∨ t ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) ∨
      t ∈ Set.Icc (1 / 2 : ℝ) (3 / 4) ∨ t ∈ Set.Icc (3 / 4 : ℝ) 1 := by
    rintro t ⟨ht0, ht1⟩
    rcases le_total t (1 / 4) with h1 | h1
    · exact Or.inl ⟨ht0, h1⟩
    · rcases le_total t (1 / 2) with h2 | h2
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · rcases le_total t (3 / 4) with h3 | h3
        · exact Or.inr (Or.inr (Or.inl ⟨h2, h3⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h3, ht1⟩))
  have hThreeSingle : ∀ {N : ℕ} (a b d : Fin N) (c₁ c₂ c₃ : ℝ),
      (fun k : Fin N =>
        (if k = a then c₁ else 0) + (if k = b then c₂ else 0) + (if k = d then c₃ else 0)) =
      c₁ • Pi.single a (1 : ℝ) + c₂ • Pi.single b (1 : ℝ) + c₃ • Pi.single d (1 : ℝ) := by
    intro N a b d c₁ c₂ c₃
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      mul_ite, mul_one, mul_zero]
  have hNat_all : ∀ (N_K : ℕ) (emb : Fin V.n → Fin N_K)
      (ι_K : (Fin N_K → ℝ) →ₗ[ℝ] (Fin V.n → ℝ)),
      (∀ v : Fin V.n, ι_K (Pi.single (emb v) (1 : ℝ)) = Pi.single v (1 : ℝ)) →
      ∀ p : ℝ × ℝ,
        ι_K (gridDiskBary m (emb ∘ f_V) p) = gridDiskBary m f_V p := by
    intro N_K emb ι_K hι_K p
    simp only [gridDiskBary, hm, ↓reduceDIte, Function.comp_apply]
    split_ifs with hle
    · rw [hThreeSingle, map_add, map_add, map_smul, map_smul, map_smul,
        hι_K, hι_K, hι_K, ← hThreeSingle]
    · rw [hThreeSingle, map_add, map_add, map_smul, map_smul, map_smul,
        hι_K, hι_K, hι_K, ← hThreeSingle]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  let twoPtBary : ∀ {N : ℕ}, Fin N → Fin N → ℝ → (Fin N → ℝ) :=
    fun a b α k => (if k = a then 1 - α else 0) + (if k = b then α else 0)
  have hTwoPtCarrier : ∀ {N : ℕ} (a b : Fin N) (α : ℝ) (S : Finset (Fin N)),
      0 ≤ α → α ≤ 1 → a ∈ S → b ∈ S → twoPtBary a b α ∈ simplexCarrier N S := by
    intro N a b α S hα0 hα1 ha hb
    refine ⟨?_, ?_, ?_⟩
    · intro k
      dsimp only [twoPtBary]
      refine add_nonneg ?_ ?_
      · split_ifs <;> linarith
      · split_ifs <;> linarith
    · dsimp only [twoPtBary]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      ring
    · intro k hk
      dsimp only [twoPtBary]
      have hka : k ≠ a := fun h => hk (h ▸ ha)
      have hkb : k ≠ b := fun h => hk (h ▸ hb)
      simp only [hka, hkb, ↓reduceIte, add_zero]
  have hm2_cast : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
    have h1 : (2 * m - 1) + 1 = 2 * m := by omega
    have h2 : (((2 * m - 1) + 1 : ℕ) : ℝ) = ((2 * m : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    linarith
  have hClampBounds : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      let u : ℝ := (m : ℝ) * (z + 1)
      let i : ℕ := min (2 * m - 1) (Int.floor u).toNat
      0 ≤ u - (i : ℝ) ∧ u - (i : ℝ) ≤ 1 := by
    rintro z ⟨hz_lo, hz_hi⟩
    dsimp only
    let u : ℝ := (m : ℝ) * (z + 1)
    have hu0 : 0 ≤ u := mul_nonneg (le_of_lt hm_pos) (by linarith)
    have hu2m : u ≤ 2 * (m : ℝ) := by
      calc u = (m : ℝ) * (z + 1) := rfl
        _ ≤ (m : ℝ) * 2 := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hm_pos)
        _ = 2 * (m : ℝ) := by ring
    have hfl0 : 0 ≤ Int.floor u := Int.floor_nonneg.mpr hu0
    have hfl_lt : Int.floor u < ((2 * m + 1 : ℕ) : ℤ) := by
      refine Int.floor_lt.mpr ?_
      push_cast
      linarith
    have htoNat_lt : (Int.floor u).toNat < 2 * m + 1 := by omega
    have htoNat_real : ((Int.floor u).toNat : ℝ) = (Int.floor u : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hfl0
    by_cases hle : (Int.floor u).toNat ≤ 2 * m - 1
    · have hmin : min (2 * m - 1) (Int.floor u).toNat = (Int.floor u).toNat := by omega
      rw [hmin, htoNat_real]
      exact ⟨by linarith [Int.floor_le u], by linarith [Int.lt_floor_add_one u]⟩
    · have htoNat_eq : (Int.floor u).toNat = 2 * m := by omega
      have hmin : min (2 * m - 1) (Int.floor u).toNat = 2 * m - 1 := by omega
      have hfl_eq : (Int.floor u : ℝ) = 2 * (m : ℝ) := by
        rw [← htoNat_real, htoNat_eq]
        push_cast
        ring
      have hu_eq : u = 2 * (m : ℝ) := le_antisymm hu2m (by linarith [Int.floor_le u])
      rw [hmin, hm2_cast]
      change 0 ≤ u - (2 * (m : ℝ) - 1) ∧ u - (2 * (m : ℝ) - 1) ≤ 1
      rw [hu_eq]
      constructor <;> linarith
  have hClampNeg1 :
      min (2 * m - 1) (Int.floor ((m : ℝ) * ((-1 : ℝ) + 1))).toNat = 0 ∧
      (m : ℝ) * ((-1 : ℝ) + 1) -
        ((min (2 * m - 1) (Int.floor ((m : ℝ) * ((-1 : ℝ) + 1))).toNat : ℕ) : ℝ) = 0 := by
    have hu : (m : ℝ) * ((-1 : ℝ) + 1) = 0 := by ring
    rw [hu, Int.floor_zero, Int.toNat_zero]
    have hmin : min (2 * m - 1) 0 = 0 := by omega
    rw [hmin]
    norm_num
  have hClampPos1 :
      min (2 * m - 1) (Int.floor ((m : ℝ) * ((1 : ℝ) + 1))).toNat = 2 * m - 1 ∧
      (m : ℝ) * ((1 : ℝ) + 1) -
        ((min (2 * m - 1) (Int.floor ((m : ℝ) * ((1 : ℝ) + 1))).toNat : ℕ) : ℝ) = 1 := by
    have hu : (m : ℝ) * ((1 : ℝ) + 1) = ((2 * m : ℕ) : ℝ) := by push_cast; ring
    have hfl : (Int.floor ((m : ℝ) * ((1 : ℝ) + 1))).toNat = 2 * m := by
      rw [hu, Int.floor_natCast, Int.toNat_natCast]
    have hmin : min (2 * m - 1) (Int.floor ((m : ℝ) * ((1 : ℝ) + 1))).toNat = 2 * m - 1 := by
      rw [hfl]; omega
    refine ⟨hmin, ?_⟩
    rw [hmin, hm2_cast, hu]
    push_cast
    ring
  let grid1DBary : ∀ {N : ℕ}, (Fin (2 * m + 1) → Fin N) → ℝ → (Fin N → ℝ) :=
    fun h z =>
      let u : ℝ := (m : ℝ) * (z + 1)
      let i : ℕ := min (2 * m - 1) (Int.floor u).toNat
      twoPtBary (h ⟨i, by omega⟩) (h ⟨i + 1, by omega⟩) (u - (i : ℝ))
  have hCont1D : ∀ {N : ℕ} (h : Fin (2 * m + 1) → Fin N),
      ContinuousOn (grid1DBary h) (Set.Icc (-1 : ℝ) 1) := by
    intro N h
    let L_seg : ∀ j : ℕ, j < 2 * m → ℝ → (Fin N → ℝ) := fun j _ z =>
      twoPtBary (h ⟨j, by omega⟩) (h ⟨j + 1, by omega⟩) ((m : ℝ) * (z + 1) - (j : ℝ))
    have hCont_seg : ∀ (j : ℕ) (hj : j < 2 * m), Continuous (L_seg j hj) := by
      intro j hj
      refine continuous_pi fun k => ?_
      dsimp only [L_seg, twoPtBary]
      refine Continuous.add ?_ ?_
      · by_cases h0 : k = h ⟨j, by omega⟩
        · simp only [h0, ↓reduceIte]
          exact continuous_const.sub
            ((continuous_const.mul (continuous_id.add continuous_const)).sub continuous_const)
        · simp only [h0, ↓reduceIte]
          exact continuous_const
      · by_cases h1 : k = h ⟨j + 1, by omega⟩
        · simp only [h1, ↓reduceIte]
          exact (continuous_const.mul (continuous_id.add continuous_const)).sub continuous_const
        · simp only [h1, ↓reduceIte]
          exact continuous_const
    have hEq_seg : ∀ (j : ℕ) (hj : j < 2 * m),
        Set.EqOn (grid1DBary h) (L_seg j hj)
          (Set.Icc (-1 + (j : ℝ) / (m : ℝ)) (-1 + ((j + 1 : ℕ) : ℝ) / (m : ℝ))) := by
      intro j hj z ⟨hz_lo, hz_hi⟩
      let u : ℝ := (m : ℝ) * (z + 1)
      let i : ℕ := min (2 * m - 1) (Int.floor u).toNat
      have hz1_lo : (j : ℝ) / (m : ℝ) ≤ z + 1 := by linarith
      have hz1_hi : z + 1 ≤ ((j + 1 : ℕ) : ℝ) / (m : ℝ) := by linarith
      have hu_lo : (j : ℝ) ≤ u := by
        have h1 : (j : ℝ) ≤ (z + 1) * (m : ℝ) := (div_le_iff₀ hm_pos).mp hz1_lo
        dsimp only [u]; linarith
      have hu_hi : u ≤ ((j + 1 : ℕ) : ℝ) := by
        have h1 : (z + 1) * (m : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := (le_div_iff₀ hm_pos).mp hz1_hi
        dsimp only [u]; linarith
      have hj1_cast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
      rcases lt_or_eq_of_le hu_hi with hu_lt | hu_eq
      · have hfl : Int.floor u = (j : ℤ) := by
          rw [Int.floor_eq_iff]
          refine ⟨by exact_mod_cast hu_lo, ?_⟩
          have hlt' : u < (j : ℝ) + 1 := by linarith
          exact_mod_cast hlt'
        have hi_eq : i = j := by
          dsimp only [i]; rw [hfl, Int.toNat_natCast]; omega
        have hf0 : (⟨i, by omega⟩ : Fin (2 * m + 1)) = ⟨j, by omega⟩ := Fin.ext hi_eq
        have hf1 : (⟨i + 1, by omega⟩ : Fin (2 * m + 1)) = ⟨j + 1, by omega⟩ :=
          Fin.ext (congrArg (· + 1) hi_eq)
        change twoPtBary (h ⟨i, _⟩) (h ⟨i + 1, _⟩) (u - (i : ℝ)) =
          twoPtBary (h ⟨j, _⟩) (h ⟨j + 1, _⟩) (u - (j : ℝ))
        rw [hf0, hf1, hi_eq]
      · have hfl : (Int.floor u).toNat = j + 1 := by
          rw [hu_eq, Int.floor_natCast, Int.toNat_natCast]
        by_cases hj1 : j + 1 < 2 * m
        · have hi_eq : i = j + 1 := by dsimp only [i]; rw [hfl]; omega
          have hf0 : (⟨i, by omega⟩ : Fin (2 * m + 1)) = ⟨j + 1, by omega⟩ := Fin.ext hi_eq
          have hα0 : u - (i : ℝ) = 0 := by rw [hu_eq, hi_eq]; ring
          have hα1 : u - (j : ℝ) = 1 := by linarith
          change twoPtBary (h ⟨i, _⟩) (h ⟨i + 1, _⟩) (u - (i : ℝ)) =
            twoPtBary (h ⟨j, _⟩) (h ⟨j + 1, _⟩) (u - (j : ℝ))
          rw [hf0, hα0, hα1]
          funext k
          dsimp only [twoPtBary]
          simp only [sub_zero, sub_self, ite_self, add_zero, zero_add]
        · have hi_eq : i = j := by dsimp only [i]; rw [hfl]; omega
          have hf0 : (⟨i, by omega⟩ : Fin (2 * m + 1)) = ⟨j, by omega⟩ := Fin.ext hi_eq
          have hf1 : (⟨i + 1, by omega⟩ : Fin (2 * m + 1)) = ⟨j + 1, by omega⟩ :=
            Fin.ext (congrArg (· + 1) hi_eq)
          change twoPtBary (h ⟨i, _⟩) (h ⟨i + 1, _⟩) (u - (i : ℝ)) =
            twoPtBary (h ⟨j, _⟩) (h ⟨j + 1, _⟩) (u - (j : ℝ))
          rw [hf0, hf1, hi_eq]
    have hPrefix : ∀ r : ℕ, r ≤ 2 * m →
        ContinuousOn (grid1DBary h) (Set.Icc (-1 : ℝ) (-1 + (r : ℝ) / (m : ℝ))) := by
      intro r
      induction r with
      | zero =>
        intro _
        have h0 : (-1 : ℝ) + ((0 : ℕ) : ℝ) / (m : ℝ) = -1 := by norm_num
        rw [h0, Set.Icc_self]
        exact continuousOn_singleton _ _
      | succ r ih =>
        intro hr1
        have hr : r < 2 * m := Nat.lt_of_succ_le hr1
        have hlo : (-1 : ℝ) ≤ -1 + (r : ℝ) / (m : ℝ) := by
          have : (0 : ℝ) ≤ (r : ℝ) / (m : ℝ) := div_nonneg (Nat.cast_nonneg r) (le_of_lt hm_pos)
          linarith
        have hhi : -1 + (r : ℝ) / (m : ℝ) ≤ -1 + ((r + 1 : ℕ) : ℝ) / (m : ℝ) := by
          have : (r : ℝ) / (m : ℝ) ≤ ((r + 1 : ℕ) : ℝ) / (m : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ (le_of_lt hm_pos)
            exact_mod_cast Nat.le_succ r
          linarith
        rw [hIccSplit hlo hhi]
        exact (ih (Nat.le_of_lt hr)).union_of_isClosed
          ((hCont_seg r hr).continuousOn.congr (hEq_seg r hr))
          isClosed_Icc isClosed_Icc
    have hFull := hPrefix (2 * m) le_rfl
    have hEnd : (-1 : ℝ) + ((2 * m : ℕ) : ℝ) / (m : ℝ) = 1 := by
      have hdiv : ((2 * m : ℕ) : ℝ) / (m : ℝ) = 2 := by
        push_cast
        exact mul_div_cancel_right₀ 2 hm_ne
      linarith
    rwa [hEnd] at hFull
  have hSide_east : ∀ {N : ℕ} (g : GridVert m → Fin N) (z : ℝ),
      z ∈ Set.Icc (-1 : ℝ) 1 →
      gridDiskBary m g (1, z) = grid1DBary (g ∘ γ_right) z := by
    intro N g z hz
    let uy : ℝ := (m : ℝ) * (z + 1)
    let iy : ℕ := min (2 * m - 1) (Int.floor uy).toNat
    let ty : ℝ := uy - (iy : ℝ)
    let ux : ℝ := (m : ℝ) * ((1 : ℝ) + 1)
    let ix : ℕ := min (2 * m - 1) (Int.floor ux).toNat
    let tx : ℝ := ux - (ix : ℝ)
    obtain ⟨hty0, hty1⟩ := hClampBounds z hz
    have hix : ix = 2 * m - 1 := hClampPos1.1
    have htx : tx = 1 := hClampPos1.2
    have hix1 : ix + 1 = 2 * m := by omega
    have hv10 : ((⟨ix + 1, by omega⟩, ⟨iy, by omega⟩) : GridVert m) = γ_right ⟨iy, by omega⟩ :=
      Prod.ext (Fin.ext hix1) rfl
    have hv11 : ((⟨ix + 1, by omega⟩, ⟨iy + 1, by omega⟩) : GridVert m) =
        γ_right ⟨iy + 1, by omega⟩ :=
      Prod.ext (Fin.ext hix1) rfl
    have hle : ty ≤ tx := by rw [htx]; exact hty1
    simp only [gridDiskBary, hm, ↓reduceDIte]
    change (if ty ≤ tx then _ else _) =
      twoPtBary (g (γ_right ⟨iy, _⟩)) (g (γ_right ⟨iy + 1, _⟩)) ty
    simp only [hle, ↓reduceIte]
    funext k
    dsimp only [twoPtBary, ux, uy, ix, iy, tx, ty] at *
    rw [htx, hv10, hv11]
    simp only [sub_self, ite_self, zero_add]
  have hSide_north : ∀ {N : ℕ} (g : GridVert m → Fin N) (z : ℝ),
      z ∈ Set.Icc (-1 : ℝ) 1 →
      gridDiskBary m g (z, 1) = grid1DBary (g ∘ γ_top) z := by
    intro N g z hz
    let ux : ℝ := (m : ℝ) * (z + 1)
    let ix : ℕ := min (2 * m - 1) (Int.floor ux).toNat
    let tx : ℝ := ux - (ix : ℝ)
    let uy : ℝ := (m : ℝ) * ((1 : ℝ) + 1)
    let iy : ℕ := min (2 * m - 1) (Int.floor uy).toNat
    let ty : ℝ := uy - (iy : ℝ)
    obtain ⟨htx0, htx1⟩ := hClampBounds z hz
    have hiy : iy = 2 * m - 1 := hClampPos1.1
    have hty : ty = 1 := hClampPos1.2
    have hiy1 : iy + 1 = 2 * m := by omega
    have hv01 : ((⟨ix, by omega⟩, ⟨iy + 1, by omega⟩) : GridVert m) = γ_top ⟨ix, by omega⟩ :=
      Prod.ext rfl (Fin.ext hiy1)
    have hv11 : ((⟨ix + 1, by omega⟩, ⟨iy + 1, by omega⟩) : GridVert m) =
        γ_top ⟨ix + 1, by omega⟩ :=
      Prod.ext rfl (Fin.ext hiy1)
    simp only [gridDiskBary, hm, ↓reduceDIte]
    change (if ty ≤ tx then _ else _) =
      twoPtBary (g (γ_top ⟨ix, _⟩)) (g (γ_top ⟨ix + 1, _⟩)) tx
    by_cases hle : ty ≤ tx
    · have htx_eq : tx = 1 := by linarith
      simp only [hle, ↓reduceIte]
      funext k
      dsimp only [twoPtBary, ux, uy, ix, iy, tx, ty] at *
      rw [hty, htx_eq, hv11]
      simp only [sub_self, ite_self, zero_add]
    · simp only [hle, ↓reduceIte]
      funext k
      dsimp only [twoPtBary, ux, uy, ix, iy, tx, ty] at *
      rw [hty, hv01, hv11]
      simp only [sub_self, ite_self, zero_add]
  have hSide_west : ∀ {N : ℕ} (g : GridVert m → Fin N) (z : ℝ),
      z ∈ Set.Icc (-1 : ℝ) 1 →
      gridDiskBary m g (-1, z) = grid1DBary (g ∘ γ_left) z := by
    intro N g z hz
    let ux : ℝ := (m : ℝ) * ((-1 : ℝ) + 1)
    let ix : ℕ := min (2 * m - 1) (Int.floor ux).toNat
    let tx : ℝ := ux - (ix : ℝ)
    let uy : ℝ := (m : ℝ) * (z + 1)
    let iy : ℕ := min (2 * m - 1) (Int.floor uy).toNat
    let ty : ℝ := uy - (iy : ℝ)
    obtain ⟨hty0, hty1⟩ := hClampBounds z hz
    have hix : ix = 0 := hClampNeg1.1
    have htx : tx = 0 := hClampNeg1.2
    have hv00 : ((⟨ix, by omega⟩, ⟨iy, by omega⟩) : GridVert m) = γ_left ⟨iy, by omega⟩ :=
      Prod.ext (Fin.ext hix) rfl
    have hv01 : ((⟨ix, by omega⟩, ⟨iy + 1, by omega⟩) : GridVert m) =
        γ_left ⟨iy + 1, by omega⟩ :=
      Prod.ext (Fin.ext hix) rfl
    simp only [gridDiskBary, hm, ↓reduceDIte]
    change (if ty ≤ tx then _ else _) =
      twoPtBary (g (γ_left ⟨iy, _⟩)) (g (γ_left ⟨iy + 1, _⟩)) ty
    by_cases hle : ty ≤ tx
    · have hty_eq : ty = 0 := by linarith
      simp only [hle, ↓reduceIte]
      funext k
      dsimp only [twoPtBary, ux, uy, ix, iy, tx, ty] at *
      rw [htx, hty_eq, hv00]
      simp only [sub_zero, sub_self, ite_self, add_zero]
    · simp only [hle, ↓reduceIte]
      funext k
      dsimp only [twoPtBary, ux, uy, ix, iy, tx, ty] at *
      rw [htx, hv00, hv01]
      simp only [sub_zero, ite_self, add_zero]
  have hSide_south : ∀ {N : ℕ} (g : GridVert m → Fin N) (z : ℝ),
      z ∈ Set.Icc (-1 : ℝ) 1 →
      gridDiskBary m g (z, -1) = grid1DBary (g ∘ γ_bot) z := by
    intro N g z hz
    let ux : ℝ := (m : ℝ) * (z + 1)
    let ix : ℕ := min (2 * m - 1) (Int.floor ux).toNat
    let tx : ℝ := ux - (ix : ℝ)
    let uy : ℝ := (m : ℝ) * ((-1 : ℝ) + 1)
    let iy : ℕ := min (2 * m - 1) (Int.floor uy).toNat
    let ty : ℝ := uy - (iy : ℝ)
    obtain ⟨htx0, htx1⟩ := hClampBounds z hz
    have hiy : iy = 0 := hClampNeg1.1
    have hty : ty = 0 := hClampNeg1.2
    have hv00 : ((⟨ix, by omega⟩, ⟨iy, by omega⟩) : GridVert m) = γ_bot ⟨ix, by omega⟩ :=
      Prod.ext rfl (Fin.ext hiy)
    have hv10 : ((⟨ix + 1, by omega⟩, ⟨iy, by omega⟩) : GridVert m) =
        γ_bot ⟨ix + 1, by omega⟩ :=
      Prod.ext rfl (Fin.ext hiy)
    have hle : ty ≤ tx := by rw [hty]; exact htx0
    simp only [gridDiskBary, hm, ↓reduceDIte]
    change (if ty ≤ tx then _ else _) =
      twoPtBary (g (γ_bot ⟨ix, _⟩)) (g (γ_bot ⟨ix + 1, _⟩)) tx
    simp only [hle, ↓reduceIte]
    funext k
    dsimp only [twoPtBary, ux, uy, ix, iy, tx, ty] at *
    rw [hty, hv00, hv10]
    simp only [sub_zero, ite_self, add_zero]
  refine ⟨Z₀, Z_edges, hZ₀_ne, hZ₀_sub, hZ_conn, hZ_edges_props, hZ_oldB, ?_⟩
  intro N_K emb
  let ℓ_K : ℝ → (Fin N_K → ℝ) :=
    fun t => gridDiskBary m (emb ∘ f_V) (sqPerimParam 1 (8 * t))
  have hMaps_q1 : Set.MapsTo (fun t : ℝ => -1 + 8 * t)
      (Set.Icc (0 : ℝ) (1 / 4)) (Set.Icc (-1 : ℝ) 1) :=
    fun _ ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hMaps_q2 : Set.MapsTo (fun t : ℝ => 3 - 8 * t)
      (Set.Icc (1 / 4 : ℝ) (1 / 2)) (Set.Icc (-1 : ℝ) 1) :=
    fun _ ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hMaps_q3 : Set.MapsTo (fun t : ℝ => 5 - 8 * t)
      (Set.Icc (1 / 2 : ℝ) (3 / 4)) (Set.Icc (-1 : ℝ) 1) :=
    fun _ ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hMaps_q4 : Set.MapsTo (fun t : ℝ => -7 + 8 * t)
      (Set.Icc (3 / 4 : ℝ) 1) (Set.Icc (-1 : ℝ) 1) :=
    fun _ ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hEq_q1 : Set.EqOn ℓ_K
      (fun t : ℝ => grid1DBary ((emb ∘ f_V) ∘ γ_right) (-1 + 8 * t))
      (Set.Icc (0 : ℝ) (1 / 4)) := by
    intro t ht
    dsimp only [ℓ_K]
    rw [hPerim_q1 t ht, hSide_east (emb ∘ f_V) (-1 + 8 * t) (hMaps_q1 ht)]
  have hEq_q2 : Set.EqOn ℓ_K
      (fun t : ℝ => grid1DBary ((emb ∘ f_V) ∘ γ_top) (3 - 8 * t))
      (Set.Icc (1 / 4 : ℝ) (1 / 2)) := by
    intro t ht
    dsimp only [ℓ_K]
    rw [hPerim_q2 t ht, hSide_north (emb ∘ f_V) (3 - 8 * t) (hMaps_q2 ht)]
  have hEq_q3 : Set.EqOn ℓ_K
      (fun t : ℝ => grid1DBary ((emb ∘ f_V) ∘ γ_left) (5 - 8 * t))
      (Set.Icc (1 / 2 : ℝ) (3 / 4)) := by
    intro t ht
    dsimp only [ℓ_K]
    rw [hPerim_q3 t ht, hSide_west (emb ∘ f_V) (5 - 8 * t) (hMaps_q3 ht)]
  have hEq_q4 : Set.EqOn ℓ_K
      (fun t : ℝ => grid1DBary ((emb ∘ f_V) ∘ γ_bot) (-7 + 8 * t))
      (Set.Icc (3 / 4 : ℝ) 1) := by
    intro t ht
    dsimp only [ℓ_K]
    rw [hPerim_q4 t ht, hSide_south (emb ∘ f_V) (-7 + 8 * t) (hMaps_q4 ht)]
  have hCont_ℓ : ContinuousOn ℓ_K (Set.Icc (0 : ℝ) 1) := by
    have hc1 : ContinuousOn ℓ_K (Set.Icc (0 : ℝ) (1 / 4)) :=
      ((hCont1D ((emb ∘ f_V) ∘ γ_right)).comp
        (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
        hMaps_q1).congr hEq_q1
    have hc2 : ContinuousOn ℓ_K (Set.Icc (1 / 4 : ℝ) (1 / 2)) :=
      ((hCont1D ((emb ∘ f_V) ∘ γ_top)).comp
        (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
        hMaps_q2).congr hEq_q2
    have hc3 : ContinuousOn ℓ_K (Set.Icc (1 / 2 : ℝ) (3 / 4)) :=
      ((hCont1D ((emb ∘ f_V) ∘ γ_left)).comp
        (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
        hMaps_q3).congr hEq_q3
    have hc4 : ContinuousOn ℓ_K (Set.Icc (3 / 4 : ℝ) 1) :=
      ((hCont1D ((emb ∘ f_V) ∘ γ_bot)).comp
        (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
        hMaps_q4).congr hEq_q4
    have hc12 : ContinuousOn ℓ_K (Set.Icc (0 : ℝ) (1 / 2)) := by
      rw [hIccSplit (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)]
      exact hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc
    have hc34 : ContinuousOn ℓ_K (Set.Icc (1 / 2 : ℝ) 1) := by
      rw [hIccSplit (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) ≤ 1)]
      exact hc3.union_of_isClosed hc4 isClosed_Icc isClosed_Icc
    rw [hIccSplit (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    exact hc12.union_of_isClosed hc34 isClosed_Icc isClosed_Icc
  have hSideSupp : ∀ (γ : Fin (2 * m + 1) → GridVert m),
      (∀ k : Fin (2 * m), sideStep γ k ⊆ Z₀ ∧ ∃ f₀ ∈ tris_bdry, sideStep γ k ⊆ f₀) →
      ∀ z ∈ Set.Icc (-1 : ℝ) 1,
        ∃ s : Finset (Fin V.n),
          s.Nonempty ∧ s.card ≤ 2 ∧ s ⊆ Z₀ ∧ (∃ f₀ ∈ tris_bdry, s ⊆ f₀) ∧
          grid1DBary ((emb ∘ f_V) ∘ γ) z ∈ simplexCarrier N_K (s.image emb) := by
    intro γ hγ_tri z hz
    let u : ℝ := (m : ℝ) * (z + 1)
    let k : Fin (2 * m) := ⟨min (2 * m - 1) (Int.floor u).toNat, by omega⟩
    let s : Finset (Fin V.n) := sideStep γ k
    obtain ⟨hsubZ, htri⟩ := hγ_tri k
    obtain ⟨hα0, hα1⟩ := hClampBounds z hz
    refine ⟨s, Finset.insert_nonempty _ _, Finset.card_le_two, hsubZ, htri, ?_⟩
    exact hTwoPtCarrier
      (emb (f_V (γ ⟨k.val, by omega⟩)))
      (emb (f_V (γ ⟨k.val + 1, by omega⟩)))
      (u - (k.val : ℝ))
      (s.image emb)
      hα0 hα1
      (Finset.mem_image_of_mem emb (by simp [s, sideStep]))
      (Finset.mem_image_of_mem emb (by simp [s, sideStep]))
  refine ⟨hCont_ℓ, congrArg (gridDiskBary m (emb ∘ f_V)) hPerim01,
    fun ι_K hι_K t => hNat_all N_K emb ι_K hι_K (sqPerimParam 1 (8 * t)), ?_⟩
  intro t ht
  rcases hPerim_quarters t ht with hq | hq | hq | hq
  · change ∃ s : Finset (Fin V.n),
      s.Nonempty ∧ s.card ≤ 2 ∧ s ⊆ Z₀ ∧ (∃ f₀ ∈ tris_bdry, s ⊆ f₀) ∧
      ℓ_K t ∈ simplexCarrier N_K (s.image emb)
    rw [hEq_q1 hq]
    exact hSideSupp γ_right hRightTri (-1 + 8 * t) (hMaps_q1 hq)
  · change ∃ s : Finset (Fin V.n),
      s.Nonempty ∧ s.card ≤ 2 ∧ s ⊆ Z₀ ∧ (∃ f₀ ∈ tris_bdry, s ⊆ f₀) ∧
      ℓ_K t ∈ simplexCarrier N_K (s.image emb)
    rw [hEq_q2 hq]
    exact hSideSupp γ_top hTopTri (3 - 8 * t) (hMaps_q2 hq)
  · change ∃ s : Finset (Fin V.n),
      s.Nonempty ∧ s.card ≤ 2 ∧ s ⊆ Z₀ ∧ (∃ f₀ ∈ tris_bdry, s ⊆ f₀) ∧
      ℓ_K t ∈ simplexCarrier N_K (s.image emb)
    rw [hEq_q3 hq]
    exact hSideSupp γ_left hLeftTri (5 - 8 * t) (hMaps_q3 hq)
  · change ∃ s : Finset (Fin V.n),
      s.Nonempty ∧ s.card ≤ 2 ∧ s ⊆ Z₀ ∧ (∃ f₀ ∈ tris_bdry, s ⊆ f₀) ∧
      ℓ_K t ∈ simplexCarrier N_K (s.image emb)
    rw [hEq_q4 hq]
    exact hSideSupp γ_bot hBotTri (-7 + 8 * t) (hMaps_q4 hq)


theorem rim_subdiv_geom_bdry_and_inclusion : ∀ (M : Set R3) (W : CombMan3) (tris_W : List (Finset (Fin W.n))) (σ : Finset (Fin W.n)),
      IsValidCombMan3 M W →
      (∀ f : Finset (Fin W.n), f ∈ tris_W ↔ W.isBdryFace f) →
      (σ.card = 2 ∨ σ.card = 3) →
      (∃ f₀ ∈ tris_W, σ ⊆ f₀) →
      let W' := rimSubdivMan W σ
      let ι := rimSubdivIncl W.n σ
      let tris_W' := rimSubdivTris W.n tris_W σ
      W'.tets ≠ [] ∧
      (W'.tets.map tetFinset).Nodup ∧
      (∀ v' : Fin W'.n, ∃ t' ∈ W'.tets, v' ∈ tetFinset t') ∧
      (∀ t' ∈ W'.tets,
        0 < det3Vec (W'.pos t'.2.1 - W'.pos t'.1)
          (W'.pos t'.2.2.1 - W'.pos t'.1) (W'.pos t'.2.2.2 - W'.pos t'.1)) ∧
      (∀ v' : Fin W'.n, Set.InjOn W'.geomMap (W'.closedStar v')) ∧
      (∀ f' : Finset (Fin W'.n), f'.card = 3 → W'.isSimplexOf f' →
        (W'.tets.filter (fun t => decide (f' ⊆ tetFinset t))).length = 1 ∨
        (W'.tets.filter (fun t => decide (f' ⊆ tetFinset t))).length = 2) ∧
      IsPreconnected W'.carrier ∧
      Set.MapsTo W'.geomMap W'.carrier M ∧
      (∀ f' ∈ W'.oldBdry, W'.isBdryFace f' ∧ W'.geomMap '' (simplexCarrier W'.n f') ⊆ M \ interior M) ∧
      IsSubmanifoldInclusion W' W ι ∧
      (∀ v : Fin W.n, ι (Pi.single (Fin.castSucc v) (1 : ℝ)) = Pi.single v (1 : ℝ)) ∧
      (∀ f' : Finset (Fin W'.n), f' ∈ tris_W' ↔ W'.isBdryFace f') ∧
      (∀ f' ∈ tris_W',
        (∃ f ∈ tris_W, ¬ (σ ⊆ f) ∧ f' = f.image Fin.castSucc ∧
          W'.geomMap '' (simplexCarrier W'.n f') ⊆ W.geomMap '' (simplexCarrier W.n f)) ∨
        (∃ f ∈ tris_W, ∃ c ∈ σ, σ ⊆ f ∧ f' = f.image (rimSubst W.n c) ∧
          W'.geomMap '' (simplexCarrier W'.n f') ⊆ W.geomMap '' (simplexCarrier W.n f))) :=
by
  intro M W tris_W σ hValid hMem hCard hInTri W' ι tris_W'
  obtain ⟨_hTetsNe, hNodupMap, hNoIso, hDetPos, hStarInj, hFaceCntW, _, _, hPreconnW, hMapsW,
    hOldBdryW⟩ := hValid
  have hCardPos : 0 < σ.card := by rcases hCard with h | h <;> omega
  have hne : σ.Nonempty := Finset.card_pos.mp hCardPos
  have hCardRPos : (0 : ℝ) < (σ.card : ℝ) := Nat.cast_pos.mpr hCardPos
  have hCardRNe : (σ.card : ℝ) ≠ 0 := ne_of_gt hCardRPos

  have hTet₀ : ∃ t₀ ∈ W.tets, σ ⊆ tetFinset t₀ := by
    obtain ⟨f₀, hf₀_mem, hσ_f₀⟩ := hInTri
    have hf₀_bdry : W.isBdryFace f₀ := (hMem f₀).mp hf₀_mem
    have hlen : (W.tets.filter (fun t => decide (f₀ ⊆ tetFinset t))).length = 1 := hf₀_bdry.2
    cases hL : W.tets.filter (fun t => decide (f₀ ⊆ tetFinset t)) with
    | nil =>
      rw [hL] at hlen
      simp at hlen
    | cons t₀ _ =>
      have ht₀_filt : t₀ ∈ W.tets.filter (fun t => decide (f₀ ⊆ tetFinset t)) := by
        rw [hL]
        exact List.mem_cons_self
      rcases List.mem_filter.mp ht₀_filt with ⟨ht₀_mem, hf₀_sub⟩
      exact ⟨t₀, ht₀_mem, hσ_f₀.trans (of_decide_eq_true hf₀_sub)⟩
  obtain ⟨t₀, ht₀_mem, hσ_t₀⟩ := hTet₀

  have hSubstInj : ∀ c : Fin W.n, Function.Injective (rimSubst W.n c) := by
    intro c u v huv
    unfold rimSubst at huv
    by_cases hu : u = c <;> by_cases hv : v = c
    · exact hu.trans hv.symm
    · simp only [hu, hv, ↓reduceIte] at huv
      exact absurd huv.symm (Fin.castSucc_ne_last v)
    · simp only [hu, hv, ↓reduceIte] at huv
      exact absurd huv (Fin.castSucc_ne_last u)
    · simp only [hu, hv, ↓reduceIte] at huv
      exact Fin.castSucc_injective W.n huv

  have hTetMap : ∀ {m : ℕ} (φ : Fin W.n → Fin m)
      (t : Fin W.n × Fin W.n × Fin W.n × Fin W.n),
      tetFinset (rimMapTet φ t) = (tetFinset t).image φ := by
    intro m φ t
    simp only [tetFinset, rimMapTet, Finset.image_insert, Finset.image_singleton]

  have hLastNotCast : ∀ s : Finset (Fin W.n), Fin.last W.n ∉ s.image Fin.castSucc := by
    intro s h
    rcases Finset.mem_image.mp h with ⟨u, _, hu⟩
    exact Fin.castSucc_ne_last u hu

  have hCastMemCast : ∀ (s : Finset (Fin W.n)) (u : Fin W.n),
      Fin.castSucc u ∈ s.image Fin.castSucc ↔ u ∈ s := by
    intro s u
    constructor
    · intro h
      rcases Finset.mem_image.mp h with ⟨v, hv, hvu⟩
      exact (Fin.castSucc_injective W.n hvu) ▸ hv
    · exact Finset.mem_image_of_mem Fin.castSucc

  have hLastMemSubst : ∀ (s : Finset (Fin W.n)) (c : Fin W.n),
      Fin.last W.n ∈ s.image (rimSubst W.n c) ↔ c ∈ s := by
    intro s c
    constructor
    · intro h
      rcases Finset.mem_image.mp h with ⟨u, hu, heq⟩
      by_cases huc : u = c
      · exact huc ▸ hu
      · simp only [rimSubst, huc, ↓reduceIte] at heq
        exact absurd heq (Fin.castSucc_ne_last u)
    · intro hc
      refine Finset.mem_image.mpr ⟨c, hc, ?_⟩
      simp [rimSubst]

  have hCastMemSubst : ∀ (s : Finset (Fin W.n)) (c u : Fin W.n),
      Fin.castSucc u ∈ s.image (rimSubst W.n c) ↔ u ≠ c ∧ u ∈ s := by
    intro s c u
    constructor
    · intro h
      rcases Finset.mem_image.mp h with ⟨v, hv, heq⟩
      by_cases hvc : v = c
      · simp only [rimSubst, hvc, ↓reduceIte] at heq
        exact absurd heq.symm (Fin.castSucc_ne_last u)
      · simp only [rimSubst, hvc, ↓reduceIte] at heq
        have hvu : v = u := Fin.castSucc_injective W.n heq
        exact ⟨hvu ▸ hvc, hvu ▸ hv⟩
    · rintro ⟨huc, hu⟩
      refine Finset.mem_image.mpr ⟨u, hu, ?_⟩
      simp [rimSubst, huc]

  have hSubstEqInsert : ∀ (s : Finset (Fin W.n)) (c : Fin W.n), c ∈ s →
      s.image (rimSubst W.n c) = insert (Fin.last W.n) ((s \ {c}).image Fin.castSucc) := by
    intro s c hc
    ext x
    refine Fin.lastCases ?_ ?_ x
    · simp only [Finset.mem_insert_self, iff_true]
      exact (hLastMemSubst s c).mpr hc
    · intro u
      rw [hCastMemSubst, Finset.mem_insert]
      simp only [Fin.castSucc_ne_last u, false_or, hCastMemCast, Finset.mem_sdiff,
        Finset.mem_singleton]
      exact and_comm

  have hSdiffUnion : ∀ (s : Finset (Fin W.n)) (c : Fin W.n),
      c ∈ σ → σ ⊆ s → (s \ {c}) ∪ σ = s := by
    intro s c hc hσ
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro (⟨hxs, _⟩ | hxσ)
      · exact hxs
      · exact hσ hxσ
    · intro hxs
      by_cases hxc : x = c
      · exact Or.inr (hxc ▸ hc)
      · exact Or.inl ⟨hxs, hxc⟩

  
  have hC1 : W'.tets ≠ [] := by
    obtain ⟨c₀, hc₀⟩ := hne
    intro hNil
    have hmem : rimMapTet (rimSubst W.n c₀) t₀ ∈ W'.tets := by
      change rimMapTet (rimSubst W.n c₀) t₀ ∈ rimSubdivTets W.n W.tets σ
      rw [rimSubdivTets, List.mem_flatMap]
      refine ⟨t₀, ht₀_mem, ?_⟩
      simp only [hσ_t₀, ↓reduceIte, List.mem_map]
      exact ⟨c₀, (Finset.mem_sort (· ≤ ·)).mpr hc₀, rfl⟩
    rw [hNil] at hmem
    nomatch hmem

  
  have hC2 : (W'.tets.map tetFinset).Nodup := by
    let emitTet : (Fin W.n × Fin W.n × Fin W.n × Fin W.n) →
        List (Fin (W.n + 1) × Fin (W.n + 1) × Fin (W.n + 1) × Fin (W.n + 1)) :=
      fun t =>
        if σ ⊆ tetFinset t then
          (σ.sort (· ≤ ·)).map (fun c => rimMapTet (rimSubst W.n c) t)
        else
          [rimMapTet Fin.castSucc t]
    let recParent : Finset (Fin (W.n + 1)) → Finset (Fin W.n) := fun S =>
      if Fin.last W.n ∈ S then
        (Finset.univ.filter (fun u => Fin.castSucc u ∈ S)) ∪ σ
      else
        Finset.univ.filter (fun u => Fin.castSucc u ∈ S)
    have hRec : ∀ (t : Fin W.n × Fin W.n × Fin W.n × Fin W.n)
        (S : Finset (Fin (W.n + 1))),
        S ∈ (emitTet t).map tetFinset → recParent S = tetFinset t := by
      intro t S hS
      dsimp only [emitTet] at hS
      by_cases hσ : σ ⊆ tetFinset t
      · simp only [hσ, ↓reduceIte, List.map_map, List.mem_map] at hS
        rcases hS with ⟨c, hc_sort, rfl⟩
        have hc : c ∈ σ := (Finset.mem_sort (· ≤ ·)).mp hc_sort
        change recParent (tetFinset (rimMapTet (rimSubst W.n c) t)) = tetFinset t
        rw [hTetMap]
        have hLast : Fin.last W.n ∈ (tetFinset t).image (rimSubst W.n c) :=
          (hLastMemSubst (tetFinset t) c).mpr (hσ hc)
        dsimp only [recParent]
        rw [if_pos hLast]
        have hFilt : Finset.univ.filter
            (fun u => Fin.castSucc u ∈ (tetFinset t).image (rimSubst W.n c)) =
            tetFinset t \ {c} := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hCastMemSubst,
            Finset.mem_sdiff, Finset.mem_singleton]
          exact and_comm
        rw [hFilt]
        exact hSdiffUnion (tetFinset t) c hc hσ
      · simp only [hσ, ↓reduceIte, List.map_cons, List.map_nil, List.mem_singleton] at hS
        rw [hS, hTetMap]
        have hLast : Fin.last W.n ∉ (tetFinset t).image Fin.castSucc :=
          hLastNotCast (tetFinset t)
        dsimp only [recParent]
        rw [if_neg hLast]
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hCastMemCast]
    have hMapNodupOfInjOn : ∀ {α β : Type} (l : List α) (g : α → β),
        l.Nodup → (∀ x ∈ l, ∀ y ∈ l, g x = g y → x = y) → (l.map g).Nodup := by
      intro α β l g
      induction l with
      | nil => intros; simp
      | cons x xs ih =>
        intro hln hinj
        rcases List.nodup_cons.mp hln with ⟨hx_not, hxs_nodup⟩
        simp only [List.map_cons, List.nodup_cons, List.mem_map]
        refine ⟨?_, ih hxs_nodup (fun a ha b hb =>
          hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))⟩
        rintro ⟨y, hy, hyx⟩
        have hxy : x = y := hinj x List.mem_cons_self y (List.mem_cons_of_mem x hy) hyx.symm
        exact hx_not (hxy ▸ hy)
    have hEmitNodup : ∀ t : Fin W.n × Fin W.n × Fin W.n × Fin W.n,
        ((emitTet t).map tetFinset).Nodup := by
      intro t
      dsimp only [emitTet]
      by_cases hσ : σ ⊆ tetFinset t
      · simp only [hσ, ↓reduceIte, List.map_map]
        refine hMapNodupOfInjOn (σ.sort (· ≤ ·)) _ (σ.sort_nodup (· ≤ ·)) ?_
        intro c₁ hc₁_s c₂ _hc₂_s heq
        have hc₁ : c₁ ∈ σ := (Finset.mem_sort (· ≤ ·)).mp hc₁_s
        dsimp only [Function.comp_apply] at heq
        rw [hTetMap, hTetMap] at heq
        by_contra hne_c
        have hmem₂ : Fin.castSucc c₁ ∈ (tetFinset t).image (rimSubst W.n c₂) :=
          (hCastMemSubst (tetFinset t) c₂ c₁).mpr ⟨hne_c, hσ hc₁⟩
        rw [← heq] at hmem₂
        exact ((hCastMemSubst (tetFinset t) c₁ c₁).mp hmem₂).1 rfl
      · simp only [hσ, ↓reduceIte, List.map_cons, List.map_nil]
        exact List.nodup_singleton _
    have hFlatNodup : ∀ L : List (Fin W.n × Fin W.n × Fin W.n × Fin W.n),
        (L.map tetFinset).Nodup → ((L.flatMap emitTet).map tetFinset).Nodup := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons t ts ih =>
        intro hLNodup
        simp only [List.map_cons, List.nodup_cons] at hLNodup
        rcases hLNodup with ⟨ht_not_ts, hts_nodup⟩
        rw [List.flatMap_cons, List.map_append, List.nodup_append]
        refine ⟨hEmitNodup t, ih hts_nodup, ?_⟩
        rintro S hS₁ _ hS₂ rfl
        rw [List.map_flatMap, List.mem_flatMap] at hS₂
        rcases hS₂ with ⟨t₂, ht₂_ts, hS_t₂⟩
        have heq_t : tetFinset t = tetFinset t₂ := by
          rw [← hRec t S hS₁, hRec t₂ S hS_t₂]
        exact ht_not_ts (heq_t ▸ List.mem_map_of_mem ht₂_ts)
    exact hFlatNodup W.tets hNodupMap

  
  have hC3 : ∀ v' : Fin W'.n, ∃ t' ∈ W'.tets, v' ∈ tetFinset t' := by
    intro v'
    refine Fin.lastCases ?_ ?_ v'
    · obtain ⟨c₀, hc₀⟩ := hne
      refine ⟨rimMapTet (rimSubst W.n c₀) t₀, ?_, ?_⟩
      · change rimMapTet (rimSubst W.n c₀) t₀ ∈ rimSubdivTets W.n W.tets σ
        rw [rimSubdivTets, List.mem_flatMap]
        refine ⟨t₀, ht₀_mem, ?_⟩
        simp only [hσ_t₀, ↓reduceIte, List.mem_map]
        exact ⟨c₀, (Finset.mem_sort (· ≤ ·)).mpr hc₀, rfl⟩
      · rw [hTetMap]
        exact (hLastMemSubst (tetFinset t₀) c₀).mpr (hσ_t₀ hc₀)
    · intro v
      obtain ⟨t, ht, hv_t⟩ := hNoIso v
      by_cases hσ : σ ⊆ tetFinset t
      · have hex_c : ∃ c ∈ σ, v ≠ c := by
          by_contra hAll
          push_neg at hAll
          have hsub_v : σ ⊆ ({v} : Finset (Fin W.n)) := by
            intro c hc
            exact Finset.mem_singleton.mpr (hAll c hc).symm
          have hle1 : σ.card ≤ ({v} : Finset (Fin W.n)).card := Finset.card_le_card hsub_v
          rw [Finset.card_singleton] at hle1
          rcases hCard with h2 | h3 <;> omega
        obtain ⟨c, hc, hvc⟩ := hex_c
        refine ⟨rimMapTet (rimSubst W.n c) t, ?_, ?_⟩
        · change rimMapTet (rimSubst W.n c) t ∈ rimSubdivTets W.n W.tets σ
          rw [rimSubdivTets, List.mem_flatMap]
          refine ⟨t, ht, ?_⟩
          simp only [hσ, ↓reduceIte, List.mem_map]
          exact ⟨c, (Finset.mem_sort (· ≤ ·)).mpr hc, rfl⟩
        · rw [hTetMap]
          exact (hCastMemSubst (tetFinset t) c v).mpr ⟨hvc, hv_t⟩
      · refine ⟨rimMapTet Fin.castSucc t, ?_, ?_⟩
        · change rimMapTet Fin.castSucc t ∈ rimSubdivTets W.n W.tets σ
          rw [rimSubdivTets, List.mem_flatMap]
          exact ⟨t, ht, by simp [hσ]⟩
        · rw [hTetMap]
          exact Finset.mem_image_of_mem Fin.castSucc hv_t

  
  let vol4 : R3 → R3 → R3 → R3 → ℝ :=
    fun q₀ q₁ q₂ q₃ => det3Vec (q₁ - q₀) (q₂ - q₀) (q₃ - q₀)
  have hVolZero : ∀ q₀ q₁ q₂ q₃ : R3,
      (q₀ = q₁ ∨ q₀ = q₂ ∨ q₀ = q₃ ∨ q₁ = q₂ ∨ q₁ = q₃ ∨ q₂ = q₃) →
      vol4 q₀ q₁ q₂ q₃ = 0 := by
    intro q₀ q₁ q₂ q₃ hEq
    rcases hEq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [vol4, det3Vec, PiLp.sub_apply] <;> ring

  have hTetDist : ∀ t ∈ W.tets,
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by
    intro t ht
    have hne0 : vol4 (W.pos t.1) (W.pos t.2.1) (W.pos t.2.2.1) (W.pos t.2.2.2) ≠ 0 :=
      ne_of_gt (hDetPos t ht)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; exact hne0 (hVolZero _ _ _ _ (Or.inl (congrArg W.pos h)))
    · intro h; exact hne0 (hVolZero _ _ _ _ (Or.inr (Or.inl (congrArg W.pos h))))
    · intro h; exact hne0 (hVolZero _ _ _ _ (Or.inr (Or.inr (Or.inl (congrArg W.pos h)))))
    · intro h; exact hne0 (hVolZero _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl (congrArg W.pos h))))))
    · intro h; exact hne0 (hVolZero _ _ _ _
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (congrArg W.pos h)))))))
    · intro h; exact hne0 (hVolZero _ _ _ _
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (congrArg W.pos h)))))))

  have hTetCard4 : ∀ t ∈ W.tets, (tetFinset t).card = 4 := by
    intro t ht
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hTetDist t ht
    unfold tetFinset
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h23]
    · simp [h12, h13]
    · simp [h01, h02, h03]

  let r_σ : ℝ := (1 : ℝ) / (σ.card : ℝ)
  have hr_pos : 0 < r_σ := one_div_pos.mpr hCardRPos
  have hr_sum : ∑ _u ∈ σ, r_σ = 1 := by
    simp only [Finset.sum_const, nsmul_eq_mul, r_σ]
    exact mul_one_div_cancel hCardRNe
  let p_new : R3 := W'.pos (Fin.last W.n)
  have hp_new_eq : p_new = ∑ u ∈ σ, r_σ • W.pos u := by
    dsimp only [p_new, W', rimSubdivMan]
    rw [Fin.lastCases_last]
    unfold CombMan3.geomMap simpBarycenter
    simp only [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter, r_σ]
  have hp_new_sub : ∀ q : R3, p_new - q = ∑ u ∈ σ, r_σ • (W.pos u - q) := by
    intro q
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hr_sum, one_smul, hp_new_eq]
  have hDetSum1 : ∀ (S : Finset (Fin W.n)) (g : Fin W.n → R3) (v w : R3),
      det3Vec (∑ u ∈ S, r_σ • g u) v w = ∑ u ∈ S, r_σ * det3Vec (g u) v w := by
    intro S g v w
    refine Finset.induction_on S ?_ ?_
    · simp [det3Vec]
    · intro a s ha ih
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      simp only [det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
  have hDetSum2 : ∀ (S : Finset (Fin W.n)) (u₀ : R3) (g : Fin W.n → R3) (w : R3),
      det3Vec u₀ (∑ u ∈ S, r_σ • g u) w = ∑ u ∈ S, r_σ * det3Vec u₀ (g u) w := by
    intro S u₀ g w
    refine Finset.induction_on S ?_ ?_
    · simp [det3Vec]
    · intro a s ha ih
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      simp only [det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
  have hDetSum3 : ∀ (S : Finset (Fin W.n)) (u₀ v : R3) (g : Fin W.n → R3),
      det3Vec u₀ v (∑ u ∈ S, r_σ • g u) = ∑ u ∈ S, r_σ * det3Vec u₀ v (g u) := by
    intro S u₀ v g
    refine Finset.induction_on S ?_ ?_
    · simp [det3Vec]
    · intro a s ha ih
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      simp only [det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
  have hDetShift : ∀ d₁ d₂ d₃ x : R3,
      det3Vec (d₁ - x) (d₂ - x) (d₃ - x) =
        det3Vec d₁ d₂ d₃ - det3Vec x d₂ d₃ - det3Vec d₁ x d₃ - det3Vec d₁ d₂ x := by
    intro d₁ d₂ d₃ x
    simp only [det3Vec, PiLp.sub_apply]
    ring
  have hVolSlot1 : ∀ q₀ q₂ q₃ : R3,
      vol4 q₀ p_new q₂ q₃ = ∑ u ∈ σ, r_σ * vol4 q₀ (W.pos u) q₂ q₃ := by
    intro q₀ q₂ q₃
    dsimp only [vol4]
    rw [hp_new_sub q₀, hDetSum1]
  have hVolSlot2 : ∀ q₀ q₁ q₃ : R3,
      vol4 q₀ q₁ p_new q₃ = ∑ u ∈ σ, r_σ * vol4 q₀ q₁ (W.pos u) q₃ := by
    intro q₀ q₁ q₃
    dsimp only [vol4]
    rw [hp_new_sub q₀, hDetSum2]
  have hVolSlot3 : ∀ q₀ q₁ q₂ : R3,
      vol4 q₀ q₁ q₂ p_new = ∑ u ∈ σ, r_σ * vol4 q₀ q₁ q₂ (W.pos u) := by
    intro q₀ q₁ q₂
    dsimp only [vol4]
    rw [hp_new_sub q₀, hDetSum3]
  have hVolSlot0 : ∀ q₁ q₂ q₃ : R3,
      vol4 p_new q₁ q₂ q₃ = ∑ u ∈ σ, r_σ * vol4 (W.pos u) q₁ q₂ q₃ := by
    intro q₁ q₂ q₃
    dsimp only [vol4]
    rw [hDetShift q₁ q₂ q₃ p_new, hp_new_eq, hDetSum1, hDetSum2, hDetSum3]
    have hBase : det3Vec q₁ q₂ q₃ = ∑ _u ∈ σ, r_σ * det3Vec q₁ q₂ q₃ := by
      rw [← Finset.sum_mul, hr_sum, one_mul]
    rw [hBase, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [hDetShift q₁ q₂ q₃ (W.pos u)]
    ring

  have hPosCast : ∀ u : Fin W.n, W'.pos (Fin.castSucc u) = W.pos u := by
    intro u
    dsimp only [W', rimSubdivMan]
    exact Fin.lastCases_castSucc u
  have hPosSubst : ∀ c v : Fin W.n,
      W'.pos (rimSubst W.n c v) = if v = c then p_new else W.pos v := by
    intro c v
    unfold rimSubst
    by_cases hvc : v = c
    · simp only [hvc, ↓reduceIte]; rfl
    · simp only [hvc, ↓reduceIte, hPosCast]

  have hC4 : ∀ t' ∈ W'.tets,
      0 < det3Vec (W'.pos t'.2.1 - W'.pos t'.1)
        (W'.pos t'.2.2.1 - W'.pos t'.1) (W'.pos t'.2.2.2 - W'.pos t'.1) := by
    intro t' ht'
    change 0 < vol4 (W'.pos t'.1) (W'.pos t'.2.1) (W'.pos t'.2.2.1) (W'.pos t'.2.2.2)
    change t' ∈ rimSubdivTets W.n W.tets σ at ht'
    rw [rimSubdivTets, List.mem_flatMap] at ht'
    rcases ht' with ⟨t, ht, ht'_in⟩
    by_cases hσ : σ ⊆ tetFinset t
    · simp only [hσ, ↓reduceIte, List.mem_map] at ht'_in
      rcases ht'_in with ⟨c, hc_sort, rfl⟩
      have hc : c ∈ σ := (Finset.mem_sort (· ≤ ·)).mp hc_sort
      have hc_t : c ∈ tetFinset t := hσ hc
      obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hTetDist t ht
      dsimp only [rimMapTet]
      rw [hPosSubst, hPosSubst, hPosSubst, hPosSubst]
      have hOldPos : 0 < vol4 (W.pos t.1) (W.pos t.2.1) (W.pos t.2.2.1) (W.pos t.2.2.2) :=
        hDetPos t ht
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hc_t
      rcases hc_t with rfl | rfl | rfl | rfl
      · simp only [↓reduceIte, h01.symm, h02.symm, h03.symm]
        rw [hVolSlot0, Finset.sum_eq_single t.1]
        · exact mul_pos hr_pos hOldPos
        · intro u hu huc
          have hu_t : u ∈ tetFinset t := hσ hu
          simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton, huc, false_or] at hu_t
          rcases hu_t with rfl | rfl | rfl
          · rw [hVolZero _ _ _ _ (Or.inl rfl), mul_zero]
          · rw [hVolZero _ _ _ _ (Or.inr (Or.inl rfl)), mul_zero]
          · rw [hVolZero _ _ _ _ (Or.inr (Or.inr (Or.inl rfl))), mul_zero]
        · intro hnc; exact absurd hc hnc
      · simp only [↓reduceIte, h01, h12.symm, h13.symm]
        rw [hVolSlot1, Finset.sum_eq_single t.2.1]
        · exact mul_pos hr_pos hOldPos
        · intro u hu huc
          have hu_t : u ∈ tetFinset t := hσ hu
          simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton, huc, false_or] at hu_t
          rcases hu_t with rfl | rfl | rfl
          · rw [hVolZero _ _ _ _ (Or.inl rfl), mul_zero]
          · rw [hVolZero _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), mul_zero]
          · rw [hVolZero _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), mul_zero]
        · intro hnc; exact absurd hc hnc
      · simp only [↓reduceIte, h02, h12, h23.symm]
        rw [hVolSlot2, Finset.sum_eq_single t.2.2.1]
        · exact mul_pos hr_pos hOldPos
        · intro u hu huc
          have hu_t : u ∈ tetFinset t := hσ hu
          simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton, huc, false_or] at hu_t
          rcases hu_t with rfl | rfl | rfl
          · rw [hVolZero _ _ _ _ (Or.inr (Or.inl rfl)), mul_zero]
          · rw [hVolZero _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), mul_zero]
          · rw [hVolZero _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), mul_zero]
        · intro hnc; exact absurd hc hnc
      · simp only [↓reduceIte, h03, h13, h23]
        rw [hVolSlot3, Finset.sum_eq_single t.2.2.2]
        · exact mul_pos hr_pos hOldPos
        · intro u hu huc
          have hu_t : u ∈ tetFinset t := hσ hu
          simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton, huc, false_or, or_false] at hu_t
          rcases hu_t with rfl | rfl | rfl
          · rw [hVolZero _ _ _ _ (Or.inr (Or.inr (Or.inl rfl))), mul_zero]
          · rw [hVolZero _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), mul_zero]
          · rw [hVolZero _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), mul_zero]
        · intro hnc; exact absurd hc hnc
    · simp only [hσ, ↓reduceIte, List.mem_singleton] at ht'_in
      rw [ht'_in]
      dsimp only [rimMapTet]
      rw [hPosCast, hPosCast, hPosCast, hPosCast]
      exact hDetPos t ht

  
  have hNodupFilterCard : ∀ (L : List (Fin W.n)) (P : Fin W.n → Prop) [DecidablePred P],
      L.Nodup → (L.filter (fun c => decide (P c))).length = (L.toFinset.filter P).card := by
    intro L P _
    induction L with
    | nil => intro _; simp
    | cons a as ih =>
      intro hNodup
      rcases List.nodup_cons.mp hNodup with ⟨ha_not, has_nodup⟩
      have ha_not_fin : a ∉ as.toFinset.filter P := by
        intro hmem
        exact ha_not (List.mem_toFinset.mp (Finset.mem_of_mem_filter a hmem))
      by_cases hPa : P a
      · simp only [List.filter_cons, hPa, decide_true, ↓reduceIte, List.length_cons,
          List.toFinset_cons, Finset.filter_insert]
        rw [ih has_nodup, Finset.card_insert_of_notMem ha_not_fin]
      · simp only [List.filter_cons, hPa, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.toFinset_cons, Finset.filter_insert]
        exact ih has_nodup

  have hSortToFinset : (σ.sort (· ≤ ·)).toFinset = σ := by
    ext x
    simp [Finset.mem_sort]

  have hSortFilterLen : ∀ (P : Fin W.n → Prop) [DecidablePred P],
      ((σ.sort (· ≤ ·)).filter (fun c => decide (P c))).length = (σ.filter P).card := by
    intro P _
    rw [hNodupFilterCard (σ.sort (· ≤ ·)) P (σ.sort_nodup (· ≤ ·)), hSortToFinset]

  have hFormulaT1 : ∀ (f : Finset (Fin W.n)), f.card = 3 →
      ∀ (L : List (Fin W.n × Fin W.n × Fin W.n × Fin W.n)),
      (∀ t ∈ L, (tetFinset t).card = 4) →
      ((rimSubdivTets W.n L σ).filter
        (fun t' => decide (f.image Fin.castSucc ⊆ tetFinset t'))).length =
      if σ ⊆ f then 0 else (L.filter (fun t => decide (f ⊆ tetFinset t))).length := by
    intro f hf_card L
    induction L with
    | nil =>
      intro _
      simp [rimSubdivTets]
    | cons t ts ih =>
      intro hCards
      have ht_card : (tetFinset t).card = 4 := hCards t List.mem_cons_self
      have hts_cards : ∀ t₁ ∈ ts, (tetFinset t₁).card = 4 :=
        fun t₁ ht₁ => hCards t₁ (List.mem_cons_of_mem t ht₁)
      have hrec := ih hts_cards
      simp only [rimSubdivTets, List.flatMap_cons, List.filter_append, List.length_append]
      change _ + ((rimSubdivTets W.n ts σ).filter
        (fun t' => decide (f.image Fin.castSucc ⊆ tetFinset t'))).length = _
      rw [hrec]
      by_cases hσt : σ ⊆ tetFinset t
      · simp only [hσt, ↓reduceIte, List.filter_map, List.length_map]
        have hPredEq : ∀ c : Fin W.n,
            decide (f.image Fin.castSucc ⊆ tetFinset (rimMapTet (rimSubst W.n c) t)) =
              decide (f ⊆ tetFinset t ∧ c ∉ f) := by
          intro c
          refine decide_eq_decide.mpr ?_
          rw [hTetMap]
          constructor
          · intro hsub
            refine ⟨fun u hu => ?_, fun hcf => ?_⟩
            · exact ((hCastMemSubst (tetFinset t) c u).mp
                (hsub (Finset.mem_image_of_mem Fin.castSucc hu))).2
            · exact ((hCastMemSubst (tetFinset t) c c).mp
                (hsub (Finset.mem_image_of_mem Fin.castSucc hcf))).1 rfl
          · rintro ⟨hft, hcf⟩ x hx
            rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
            exact (hCastMemSubst (tetFinset t) c u).mpr ⟨fun huc => hcf (huc ▸ hu), hft hu⟩
        have hFiltEq : (σ.sort (· ≤ ·)).filter
            ((fun t' => decide (f.image Fin.castSucc ⊆ tetFinset t')) ∘
              (fun c => rimMapTet (rimSubst W.n c) t)) =
            (σ.sort (· ≤ ·)).filter (fun c => decide (f ⊆ tetFinset t ∧ c ∉ f)) := by
          exact List.filter_congr (fun c _ => hPredEq c)
        rw [hFiltEq, hSortFilterLen (fun c => f ⊆ tetFinset t ∧ c ∉ f)]
        by_cases hft : f ⊆ tetFinset t
        · have hFiltSdiff : σ.filter (fun c => f ⊆ tetFinset t ∧ c ∉ f) = σ \ f := by
            ext c; simp [hft]
          rw [hFiltSdiff]
          by_cases hσf : σ ⊆ f
          · have hempty : σ \ f = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hσf
            simp [hσf, hempty]
          · have hsub_sd : σ \ f ⊆ tetFinset t \ f :=
              Finset.sdiff_subset_sdiff hσt Finset.Subset.rfl
            have hcard_tf : (tetFinset t \ f).card + f.card = (tetFinset t).card :=
              Finset.card_sdiff_add_card_eq_card hft
            obtain ⟨x, hxσ, hxf⟩ := Finset.not_subset.mp hσf
            have hpos_sd : 0 < (σ \ f).card :=
              Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxσ, hxf⟩⟩
            have hle_sd : (σ \ f).card ≤ (tetFinset t \ f).card := Finset.card_le_card hsub_sd
            have hsd1 : (σ \ f).card = 1 := by omega
            simp only [hσf, ↓reduceIte, hsd1, List.filter_cons, decide_eq_true hft,
              List.length_cons]
            omega
        · have hFiltEmpty : σ.filter (fun c => f ⊆ tetFinset t ∧ c ∉ f) = ∅ := by
            ext c; simp [hft]
          rw [hFiltEmpty, Finset.card_empty]
          by_cases hσf : σ ⊆ f
          · simp [hσf]
          · simp [hσf, List.filter_cons, decide_eq_false hft]
      · simp only [hσt, ↓reduceIte]
        have hPredCast : decide (f.image Fin.castSucc ⊆ tetFinset (rimMapTet Fin.castSucc t)) =
            decide (f ⊆ tetFinset t) := by
          refine decide_eq_decide.mpr ?_
          rw [hTetMap]
          exact Finset.image_subset_image_iff (Fin.castSucc_injective W.n)
        by_cases hσf : σ ⊆ f
        · have hnot_ft : ¬ (f ⊆ tetFinset t) := fun hft => hσt (hσf.trans hft)
          simp [hσf, hPredCast, decide_eq_false hnot_ft]
        · by_cases hft : f ⊆ tetFinset t
          · simp only [hσf, ↓reduceIte, List.filter_cons, List.filter_nil,
              hPredCast, decide_eq_true hft, List.length_cons, List.length_nil]
            omega
          · simp [hσf, List.filter_cons, hPredCast, decide_eq_false hft]

  have hFormulaT2 : ∀ (g : Finset (Fin W.n))
      (L : List (Fin W.n × Fin W.n × Fin W.n × Fin W.n)),
      ((rimSubdivTets W.n L σ).filter
        (fun t' => decide (insert (Fin.last W.n) (g.image Fin.castSucc) ⊆ tetFinset t'))).length =
      (σ \ g).card * (L.filter (fun t => decide (σ ∪ g ⊆ tetFinset t))).length := by
    intro g L
    let f' : Finset (Fin (W.n + 1)) := insert (Fin.last W.n) (g.image Fin.castSucc)
    change ((rimSubdivTets W.n L σ).filter (fun t' => decide (f' ⊆ tetFinset t'))).length = _
    induction L with
    | nil =>
      simp [rimSubdivTets]
    | cons t ts ih =>
      simp only [rimSubdivTets, List.flatMap_cons, List.filter_append, List.length_append]
      change _ + ((rimSubdivTets W.n ts σ).filter (fun t' => decide (f' ⊆ tetFinset t'))).length = _
      rw [ih]
      by_cases hσt : σ ⊆ tetFinset t
      · simp only [hσt, ↓reduceIte, List.filter_map, List.length_map]
        have hFiltEq : (σ.sort (· ≤ ·)).filter
            ((fun t' => decide (f' ⊆ tetFinset t')) ∘
              (fun c => rimMapTet (rimSubst W.n c) t)) =
            (σ.sort (· ≤ ·)).filter (fun c => decide (g ⊆ tetFinset t ∧ c ∉ g)) := by
          refine List.filter_congr (fun c hc_sort => ?_)
          have hc : c ∈ σ := (Finset.mem_sort (· ≤ ·)).mp hc_sort
          refine decide_eq_decide.mpr ?_
          dsimp only [Function.comp_apply, f']
          rw [hTetMap, Finset.insert_subset_iff]
          have hLast : Fin.last W.n ∈ (tetFinset t).image (rimSubst W.n c) :=
            (hLastMemSubst (tetFinset t) c).mpr (hσt hc)
          constructor
          · rintro ⟨_, hgsub⟩
            refine ⟨fun u hu => ?_, fun hcg => ?_⟩
            · exact ((hCastMemSubst (tetFinset t) c u).mp
                (hgsub (Finset.mem_image_of_mem Fin.castSucc hu))).2
            · exact ((hCastMemSubst (tetFinset t) c c).mp
                (hgsub (Finset.mem_image_of_mem Fin.castSucc hcg))).1 rfl
          · rintro ⟨hgt, hcg⟩
            refine ⟨hLast, fun x hx => ?_⟩
            rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
            exact (hCastMemSubst (tetFinset t) c u).mpr ⟨fun huc => hcg (huc ▸ hu), hgt hu⟩
        rw [hFiltEq, hSortFilterLen (fun c => g ⊆ tetFinset t ∧ c ∉ g)]
        by_cases hgt : g ⊆ tetFinset t
        · have hUG : σ ∪ g ⊆ tetFinset t := Finset.union_subset hσt hgt
          have hFiltSdiff : σ.filter (fun c => g ⊆ tetFinset t ∧ c ∉ g) = σ \ g := by
            ext c; simp [hgt]
          rw [hFiltSdiff]
          simp only [List.filter_cons, decide_eq_true hUG, ↓reduceIte, List.length_cons]
          ring
        · have hnot_UG : ¬ (σ ∪ g ⊆ tetFinset t) :=
            fun hUG => hgt (Finset.subset_union_right.trans hUG)
          have hFiltEmpty : σ.filter (fun c => g ⊆ tetFinset t ∧ c ∉ g) = ∅ := by
            ext c; simp [hgt]
          rw [hFiltEmpty, Finset.card_empty]
          simp [List.filter_cons, decide_eq_false hnot_UG]
      · have hnot_UG : ¬ (σ ∪ g ⊆ tetFinset t) :=
          fun hUG => hσt (Finset.subset_union_left.trans hUG)
        have hnot_f' : ¬ (f' ⊆ tetFinset (rimMapTet Fin.castSucc t)) := by
          rw [hTetMap]
          intro hsub
          exact hLastNotCast (tetFinset t) (hsub (Finset.mem_insert_self _ _))
        simp [hσt, List.filter_cons, decide_eq_false hnot_f', decide_eq_false hnot_UG]

  have hUnionCardEq : ∀ g : Finset (Fin W.n), (σ ∪ g).card = (σ \ g).card + g.card := by
    intro g
    rw [← Finset.sdiff_union_self_eq_union, Finset.card_union_of_disjoint Finset.sdiff_disjoint]

  have hCard4UniqueCnt : ∀ (Q : Finset (Fin W.n)), Q.card = 4 →
      ∀ (L : List (Fin W.n × Fin W.n × Fin W.n × Fin W.n)),
      (L.map tetFinset).Nodup →
      (∀ t ∈ L, (tetFinset t).card = 4) →
      (∃ t₁ ∈ L, Q ⊆ tetFinset t₁) →
      (L.filter (fun t => decide (Q ⊆ tetFinset t))).length = 1 := by
    intro Q hQ4 L
    induction L with
    | nil =>
      rintro _ _ ⟨t₁, ht₁, _⟩
      nomatch ht₁
    | cons a as ih =>
      rintro hLNodup hCards ⟨t₁, ht₁_in, hQ_t₁⟩
      simp only [List.map_cons, List.nodup_cons] at hLNodup
      rcases hLNodup with ⟨ha_not_as, has_nodup⟩
      have ht₁_eq : tetFinset t₁ = Q :=
        (Finset.eq_of_subset_of_card_le hQ_t₁ (by rw [hCards t₁ ht₁_in, hQ4])).symm
      rcases List.mem_cons.mp ht₁_in with rfl | ht₁_as
      · have has_nil : as.filter (fun t => decide (Q ⊆ tetFinset t)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro b hb hQb_dec
          have hQb : Q ⊆ tetFinset b := of_decide_eq_true hQb_dec
          have hb_eq : tetFinset b = Q :=
            (Finset.eq_of_subset_of_card_le hQb
              (by rw [hCards b (List.mem_cons_of_mem t₁ hb), hQ4])).symm
          exact ha_not_as ((ht₁_eq.trans hb_eq.symm) ▸ List.mem_map_of_mem hb)
        simp [List.filter_cons, decide_eq_true hQ_t₁, has_nil]
      · have hnot_Qa : ¬ (Q ⊆ tetFinset a) := by
          intro hQa
          have ha_eq : tetFinset a = Q :=
            (Finset.eq_of_subset_of_card_le hQa
              (by rw [hCards a List.mem_cons_self, hQ4])).symm
          exact ha_not_as ((ha_eq.trans ht₁_eq.symm) ▸ List.mem_map_of_mem ht₁_as)
        simp only [List.filter_cons, decide_eq_false hnot_Qa, Bool.false_eq_true, ↓reduceIte]
        exact ih has_nodup (fun b hb => hCards b (List.mem_cons_of_mem a hb)) ⟨t₁, ht₁_as, hQ_t₁⟩

  have hFace3Split : ∀ f' : Finset (Fin (W.n + 1)), f'.card = 3 →
      (∃ f : Finset (Fin W.n), f.card = 3 ∧ f' = f.image Fin.castSucc) ∨
      (∃ g : Finset (Fin W.n), g.card = 2 ∧ f' = insert (Fin.last W.n) (g.image Fin.castSucc)) := by
    intro f' hf'_card
    let S₀ : Finset (Fin W.n) := Finset.univ.filter (fun u => Fin.castSucc u ∈ f')
    by_cases hLast : Fin.last W.n ∈ f'
    · right
      have hf'_eq : f' = insert (Fin.last W.n) (S₀.image Fin.castSucc) := by
        ext x
        refine Fin.lastCases ?_ ?_ x
        · simp [hLast]
        · intro u
          rw [Finset.mem_insert]
          simp only [Fin.castSucc_ne_last u, false_or, hCastMemCast, S₀,
            Finset.mem_filter, Finset.mem_univ, true_and]
      have hS₀_card : S₀.card = 2 := by
        have h1 : f'.card = (insert (Fin.last W.n) (S₀.image Fin.castSucc)).card :=
          congrArg Finset.card hf'_eq
        rw [Finset.card_insert_of_notMem (hLastNotCast S₀),
            Finset.card_image_of_injective S₀ (Fin.castSucc_injective W.n), hf'_card] at h1
        omega
      exact ⟨S₀, hS₀_card, hf'_eq⟩
    · left
      have hf'_eq : f' = S₀.image Fin.castSucc := by
        ext x
        refine Fin.lastCases ?_ ?_ x
        · simp [hLast, hLastNotCast S₀]
        · intro u
          simp only [hCastMemCast, S₀, Finset.mem_filter, Finset.mem_univ, true_and]
      have hS₀_card : S₀.card = 3 := by
        have h1 : f'.card = (S₀.image Fin.castSucc).card := congrArg Finset.card hf'_eq
        rw [Finset.card_image_of_injective S₀ (Fin.castSucc_injective W.n), hf'_card] at h1
        exact h1.symm
      exact ⟨S₀, hS₀_card, hf'_eq⟩

  
  have hC6 : ∀ f' : Finset (Fin W'.n), f'.card = 3 → W'.isSimplexOf f' →
      (W'.tets.filter (fun t => decide (f' ⊆ tetFinset t))).length = 1 ∨
      (W'.tets.filter (fun t => decide (f' ⊆ tetFinset t))).length = 2 := by
    intro f' hf'_card ⟨_, t', ht'_mem, hf'_sub⟩
    have hPosLen : 0 < (W'.tets.filter (fun t => decide (f' ⊆ tetFinset t))).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨ht'_mem, decide_eq_true hf'_sub⟩)
    rcases hFace3Split f' hf'_card with ⟨f, hf_card, rfl⟩ | ⟨g, hg_card, rfl⟩
    · have hCnt := hFormulaT1 f hf_card W.tets hTetCard4
      change ((rimSubdivTets W.n W.tets σ).filter _).length = 1 ∨
        ((rimSubdivTets W.n W.tets σ).filter _).length = 2
      change 0 < ((rimSubdivTets W.n W.tets σ).filter _).length at hPosLen
      rw [hCnt] at hPosLen ⊢
      by_cases hσf : σ ⊆ f
      · simp [hσf] at hPosLen
      · simp only [hσf, ↓reduceIte] at hPosLen ⊢
        cases hLw : W.tets.filter (fun t => decide (f ⊆ tetFinset t)) with
        | nil => rw [hLw] at hPosLen; simp at hPosLen
        | cons tw _ =>
          have htw_in : tw ∈ W.tets.filter (fun t => decide (f ⊆ tetFinset t)) := by
            rw [hLw]; exact List.mem_cons_self
          rcases List.mem_filter.mp htw_in with ⟨htw_mem, hfw⟩
          have hf_simp : W.isSimplexOf f :=
            ⟨Finset.card_pos.mp (by omega), tw, htw_mem, of_decide_eq_true hfw⟩
          rw [← hLw]
          exact hFaceCntW f hf_card hf_simp
    · have hCnt := hFormulaT2 g W.tets
      change ((rimSubdivTets W.n W.tets σ).filter _).length = 1 ∨
        ((rimSubdivTets W.n W.tets σ).filter _).length = 2
      change 0 < ((rimSubdivTets W.n W.tets σ).filter _).length at hPosLen
      rw [hCnt] at hPosLen ⊢
      have hsd_pos : 0 < (σ \ g).card := Nat.pos_of_mul_pos_right hPosLen
      have hcnt_pos : 0 < (W.tets.filter (fun t => decide (σ ∪ g ⊆ tetFinset t))).length :=
        Nat.pos_of_mul_pos_left hPosLen
      cases hLw : W.tets.filter (fun t => decide (σ ∪ g ⊆ tetFinset t)) with
      | nil => rw [hLw] at hcnt_pos; simp at hcnt_pos
      | cons tw _ =>
        have htw_in : tw ∈ W.tets.filter (fun t => decide (σ ∪ g ⊆ tetFinset t)) := by
          rw [hLw]; exact List.mem_cons_self
        rcases List.mem_filter.mp htw_in with ⟨htw_mem, hUG_tw_dec⟩
        have hUG_tw : σ ∪ g ⊆ tetFinset tw := of_decide_eq_true hUG_tw_dec
        have hUG_le4 : (σ ∪ g).card ≤ 4 := by
          rw [← hTetCard4 tw htw_mem]
          exact Finset.card_le_card hUG_tw
        have hUG_eq := hUnionCardEq g
        have hsd_cases : (σ \ g).card = 1 ∨ (σ \ g).card = 2 := by omega
        rw [← hLw]
        rcases hsd_cases with hsd1 | hsd2
        · have hUG3 : (σ ∪ g).card = 3 := by omega
          have hUG_simp : W.isSimplexOf (σ ∪ g) :=
            ⟨Finset.card_pos.mp (by omega), tw, htw_mem, hUG_tw⟩
          rw [hsd1, one_mul]
          exact hFaceCntW (σ ∪ g) hUG3 hUG_simp
        · have hUG4 : (σ ∪ g).card = 4 := by omega
          have hCnt1 := hCard4UniqueCnt (σ ∪ g) hUG4 W.tets hNodupMap hTetCard4
            ⟨tw, htw_mem, hUG_tw⟩
          rw [hsd2, hCnt1]
          exact Or.inr rfl

  
  have hBdryIff : ∀ f' : Finset (Fin W'.n),
      W'.isBdryFace f' ↔
        (∃ f : Finset (Fin W.n), W.isBdryFace f ∧ ¬ (σ ⊆ f) ∧ f' = f.image Fin.castSucc) ∨
        (∃ f : Finset (Fin W.n), ∃ c ∈ σ,
          W.isBdryFace f ∧ σ ⊆ f ∧ f' = f.image (rimSubst W.n c)) := by
    intro f'
    constructor
    · rintro ⟨hf'_card, hCnt1⟩
      rcases hFace3Split f' hf'_card with ⟨f, hf_card, rfl⟩ | ⟨g, hg_card, rfl⟩
      · change ((rimSubdivTets W.n W.tets σ).filter _).length = 1 at hCnt1
        rw [hFormulaT1 f hf_card W.tets hTetCard4] at hCnt1
        by_cases hσf : σ ⊆ f
        · simp [hσf] at hCnt1
        · simp only [hσf, ↓reduceIte] at hCnt1
          exact Or.inl ⟨f, ⟨hf_card, hCnt1⟩, hσf, rfl⟩
      · change ((rimSubdivTets W.n W.tets σ).filter _).length = 1 at hCnt1
        rw [hFormulaT2 g W.tets] at hCnt1
        rcases mul_eq_one.mp hCnt1 with ⟨hsd1, hcntW1⟩
        let f : Finset (Fin W.n) := σ ∪ g
        have hf_card : f.card = 3 := by
          have hUG := hUnionCardEq g
          dsimp only [f]
          omega
        obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hsd1
        have hc_mem_sd : c ∈ σ \ g := hc_eq ▸ Finset.mem_singleton_self c
        rcases Finset.mem_sdiff.mp hc_mem_sd with ⟨hc_σ, hc_not_g⟩
        have hc_f : c ∈ f := Finset.mem_union_left g hc_σ
        have hf_sdiff : f \ {c} = g := by
          ext x
          simp only [f, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
          constructor
          · rintro ⟨hxσ | hxg, hxc⟩
            · by_cases hxg' : x ∈ g
              · exact hxg'
              · have hx_sd : x ∈ σ \ g := Finset.mem_sdiff.mpr ⟨hxσ, hxg'⟩
                rw [hc_eq, Finset.mem_singleton] at hx_sd
                exact absurd hx_sd hxc
            · exact hxg
          · intro hxg
            exact ⟨Or.inr hxg, fun hxc => hc_not_g (hxc ▸ hxg)⟩
        have hImgEq : insert (Fin.last W.n) (g.image Fin.castSucc) =
            f.image (rimSubst W.n c) := by
          rw [hSubstEqInsert f c hc_f, hf_sdiff]
        exact Or.inr ⟨f, c, hc_σ, ⟨hf_card, hcntW1⟩, Finset.subset_union_left, hImgEq⟩
    · rintro (⟨f, ⟨hf_card, hf_cnt⟩, hnot_σ, rfl⟩ | ⟨f, c, hc_σ, ⟨hf_card, hf_cnt⟩, hσ_f, rfl⟩)
      · refine ⟨?_, ?_⟩
        · rw [Finset.card_image_of_injective f (Fin.castSucc_injective W.n)]
          exact hf_card
        · change ((rimSubdivTets W.n W.tets σ).filter _).length = 1
          rw [hFormulaT1 f hf_card W.tets hTetCard4, if_neg hnot_σ]
          exact hf_cnt
      · refine ⟨?_, ?_⟩
        · rw [Finset.card_image_of_injective f (hSubstInj c)]
          exact hf_card
        · have hc_f : c ∈ f := hσ_f hc_σ
          let g : Finset (Fin W.n) := f \ {c}
          change ((rimSubdivTets W.n W.tets σ).filter
            (fun t' => decide (f.image (rimSubst W.n c) ⊆ tetFinset t'))).length = 1
          rw [hSubstEqInsert f c hc_f, hFormulaT2 g W.tets]
          have hUG_eq : σ ∪ g = f := by
            rw [Finset.union_comm]
            exact hSdiffUnion f c hc_σ hσ_f
          have hSD_eq : σ \ g = {c} := by
            ext x
            simp only [g, Finset.mem_sdiff, Finset.mem_singleton]
            constructor
            · rintro ⟨hxσ, hnot⟩
              by_contra hxc
              exact hnot ⟨hσ_f hxσ, hxc⟩
            · rintro rfl
              exact ⟨hc_σ, fun h => h.2 rfl⟩
          rw [hSD_eq, Finset.card_singleton, one_mul, hUG_eq]
          exact hf_cnt

  
  have hMem' : ∀ f' : Finset (Fin W'.n), f' ∈ tris_W' ↔ W'.isBdryFace f' := by
    intro f'
    rw [hBdryIff]
    change f' ∈ rimSubdivTris W.n tris_W σ ↔ _
    rw [rimSubdivTris, List.mem_flatMap]
    constructor
    · rintro ⟨f, hf_mem, hf'_in⟩
      have hf_bdry : W.isBdryFace f := (hMem f).mp hf_mem
      by_cases hσ : σ ⊆ f
      · simp only [hσ, ↓reduceIte, List.mem_map] at hf'_in
        rcases hf'_in with ⟨c, hc_sort, rfl⟩
        exact Or.inr ⟨f, c, (Finset.mem_sort (· ≤ ·)).mp hc_sort, hf_bdry, hσ, rfl⟩
      · simp only [hσ, ↓reduceIte, List.mem_singleton] at hf'_in
        exact Or.inl ⟨f, hf_bdry, hσ, hf'_in⟩
    · rintro (⟨f, hf_bdry, hnot_σ, rfl⟩ | ⟨f, c, hc_σ, hf_bdry, hσ_f, rfl⟩)
      · exact ⟨f, (hMem f).mpr hf_bdry, by simp [hnot_σ]⟩
      · refine ⟨f, (hMem f).mpr hf_bdry, ?_⟩
        simp only [hσ_f, ↓reduceIte, List.mem_map]
        exact ⟨c, (Finset.mem_sort (· ≤ ·)).mpr hc_σ, rfl⟩

  
  have hOldInvCast : ∀ f : Finset (Fin W.n), ¬ (σ ⊆ f) →
      f.image Fin.castSucc ∈ W'.oldBdry → f ∈ W.oldBdry := by
    intro f _hnot_σ hf'
    change f.image Fin.castSucc ∈ rimSubdivTris W.n W.oldBdry σ at hf'
    rw [rimSubdivTris, List.mem_flatMap] at hf'
    rcases hf' with ⟨g, hg_old, hg_in⟩
    by_cases hσg : σ ⊆ g
    · simp only [hσg, ↓reduceIte, List.mem_map] at hg_in
      rcases hg_in with ⟨c', hc'_sort, heq⟩
      have hc' : c' ∈ σ := (Finset.mem_sort (· ≤ ·)).mp hc'_sort
      have hLast : Fin.last W.n ∈ g.image (rimSubst W.n c') :=
        (hLastMemSubst g c').mpr (hσg hc')
      rw [heq] at hLast
      exact absurd hLast (hLastNotCast f)
    · simp only [hσg, ↓reduceIte, List.mem_singleton] at hg_in
      have hfg : f = g := Finset.image_injective (Fin.castSucc_injective W.n) hg_in
      exact hfg ▸ hg_old

  have hOldInvSubst : ∀ f : Finset (Fin W.n), ∀ c ∈ σ, σ ⊆ f →
      f.image (rimSubst W.n c) ∈ W'.oldBdry → f ∈ W.oldBdry := by
    intro f c hc hσf hf'
    change f.image (rimSubst W.n c) ∈ rimSubdivTris W.n W.oldBdry σ at hf'
    rw [rimSubdivTris, List.mem_flatMap] at hf'
    rcases hf' with ⟨g, hg_old, hg_in⟩
    by_cases hσg : σ ⊆ g
    · simp only [hσg, ↓reduceIte, List.mem_map] at hg_in
      rcases hg_in with ⟨c', hc'_sort, heq⟩
      have hc' : c' ∈ σ := (Finset.mem_sort (· ≤ ·)).mp hc'_sort
      have hSdiffEq : f \ {c} = g \ {c'} := by
        ext u
        simp only [Finset.mem_sdiff, Finset.mem_singleton]
        rw [and_comm (a := u ∈ f), and_comm (a := u ∈ g),
            ← hCastMemSubst f c u, ← hCastMemSubst g c' u, heq]
      have hfg : f = g := by
        rw [← hSdiffUnion f c hc hσf, hSdiffEq, hSdiffUnion g c' hc' hσg]
      exact hfg ▸ hg_old
    · simp only [hσg, ↓reduceIte, List.mem_singleton] at hg_in
      have hLast : Fin.last W.n ∈ f.image (rimSubst W.n c) :=
        (hLastMemSubst f c).mpr (hσf hc)
      rw [hg_in] at hLast
      exact absurd hLast (hLastNotCast g)

  
  have hSingle : ∀ v : Fin W.n, ι (Pi.single (Fin.castSucc v) (1 : ℝ)) = Pi.single v (1 : ℝ) := by
    intro v
    ext i
    change (Pi.single (Fin.castSucc v) (1 : ℝ) : Fin (W.n + 1) → ℝ) (Fin.castSucc i) +
      (Pi.single (Fin.castSucc v) (1 : ℝ) : Fin (W.n + 1) → ℝ) (Fin.last W.n) *
        simpBarycenter W.n σ i =
      (Pi.single v (1 : ℝ) : Fin W.n → ℝ) i
    rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last v).symm, zero_mul, add_zero]
    by_cases hiv : i = v
    · subst hiv
      simp only [Pi.single_eq_same]
    · have hne_cast : Fin.castSucc i ≠ Fin.castSucc v :=
        fun h => hiv (Fin.castSucc_injective W.n h)
      rw [Pi.single_eq_of_ne hne_cast, Pi.single_eq_of_ne hiv]

  have hBaryNonneg : ∀ i : Fin W.n, 0 ≤ simpBarycenter W.n σ i := by
    intro i
    unfold simpBarycenter
    split_ifs
    · exact le_of_lt hr_pos
    · exact le_rfl

  have hBarySum : ∑ i : Fin W.n, simpBarycenter W.n σ i = 1 := by
    unfold simpBarycenter
    simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    exact mul_one_div_cancel hCardRNe

  have hInclSum : ∀ w : Fin (W.n + 1) → ℝ, ∑ i : Fin W.n, ι w i = ∑ k : Fin (W.n + 1), w k := by
    intro w
    change ∑ i : Fin W.n, (w (Fin.castSucc i) + w (Fin.last W.n) * simpBarycenter W.n σ i) = _
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hBarySum, mul_one, ← Fin.sum_univ_castSucc]

  have hGeomEq : ∀ w : Fin W'.n → ℝ, W.geomMap (ι w) = W'.geomMap w := by
    intro w
    change ∑ i : Fin W.n,
        (w (Fin.castSucc i) + w (Fin.last W.n) * simpBarycenter W.n σ i) • W.pos i =
      ∑ k : Fin (W.n + 1), w k • W'.pos k
    simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
    rw [Fin.sum_univ_castSucc]
    have hp_last : W'.pos (Fin.last W.n) = ∑ i : Fin W.n, simpBarycenter W.n σ i • W.pos i := by
      dsimp only [W', rimSubdivMan, CombMan3.geomMap]
      exact Fin.lastCases_last
    rw [hp_last]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hPosCast i]

  have hSimpCast : ∀ s : Finset (Fin W.n),
      ι '' (simplexCarrier W'.n (s.image Fin.castSucc)) ⊆ simplexCarrier W.n s := by
    rintro s _ ⟨w, ⟨hw_nn, hw_sum, hw_supp⟩, rfl⟩
    have hw_last : w (Fin.last W.n) = 0 := hw_supp _ (hLastNotCast s)
    refine ⟨?_, ?_, ?_⟩
    · intro i
      change 0 ≤ w (Fin.castSucc i) + w (Fin.last W.n) * simpBarycenter W.n σ i
      rw [hw_last, zero_mul, add_zero]
      exact hw_nn _
    · rw [hInclSum w, hw_sum]
    · intro i his
      change w (Fin.castSucc i) + w (Fin.last W.n) * simpBarycenter W.n σ i = 0
      rw [hw_last, zero_mul, add_zero]
      exact hw_supp _ (fun hm => his ((hCastMemCast s i).mp hm))

  have hSimpSubst : ∀ (s : Finset (Fin W.n)) (c : Fin W.n), σ ⊆ s →
      ι '' (simplexCarrier W'.n (s.image (rimSubst W.n c))) ⊆ simplexCarrier W.n s := by
    rintro s c hσ _ ⟨w, ⟨hw_nn, hw_sum, hw_supp⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      exact add_nonneg (hw_nn _) (mul_nonneg (hw_nn _) (hBaryNonneg i))
    · rw [hInclSum w, hw_sum]
    · intro i his
      have hiσ : i ∉ σ := fun h => his (hσ h)
      have hicast : Fin.castSucc i ∉ s.image (rimSubst W.n c) :=
        fun hm => his ((hCastMemSubst s c i).mp hm).2
      change w (Fin.castSucc i) + w (Fin.last W.n) * simpBarycenter W.n σ i = 0
      rw [hw_supp _ hicast]
      simp [simpBarycenter, hiσ]

  have hS4 : ∀ t' ∈ W'.tets, ∃ t ∈ W.tets,
      ι '' (simplexCarrier W'.n (tetFinset t')) ⊆ simplexCarrier W.n (tetFinset t) := by
    intro t' ht'
    change t' ∈ rimSubdivTets W.n W.tets σ at ht'
    rw [rimSubdivTets, List.mem_flatMap] at ht'
    rcases ht' with ⟨t, ht, ht'_in⟩
    by_cases hσ : σ ⊆ tetFinset t
    · simp only [hσ, ↓reduceIte, List.mem_map] at ht'_in
      rcases ht'_in with ⟨c, _, rfl⟩
      refine ⟨t, ht, ?_⟩
      rw [hTetMap]
      exact hSimpSubst (tetFinset t) c hσ
    · simp only [hσ, ↓reduceIte, List.mem_singleton] at ht'_in
      rw [ht'_in]
      refine ⟨t, ht, ?_⟩
      rw [hTetMap]
      exact hSimpCast (tetFinset t)

  have hS1 : Set.MapsTo ι W'.carrier W.carrier := by
    rintro w ⟨t', ht', hw⟩
    obtain ⟨t, ht, hsub⟩ := hS4 t' ht'
    exact ⟨t, ht, hsub (Set.mem_image_of_mem _ hw)⟩

  have hC10 : Set.MapsTo W'.geomMap W'.carrier M := by
    intro w hw
    rw [← hGeomEq w]
    exact hMapsW (hS1 hw)

  let ψ : (Fin W.n → ℝ) → (Fin (W.n + 1) → ℝ) := fun z =>
    Fin.lastCases ((σ.card : ℝ) * σ.inf' hne z)
      (fun i => z i - if i ∈ σ then σ.inf' hne z else 0)

  have hRightInv : ∀ z : Fin W.n → ℝ, ι (ψ z) = z := by
    intro z
    ext i
    change ψ z (Fin.castSucc i) + ψ z (Fin.last W.n) * simpBarycenter W.n σ i = z i
    dsimp only [ψ]
    rw [Fin.lastCases_castSucc, Fin.lastCases_last]
    unfold simpBarycenter
    by_cases hi : i ∈ σ
    · simp only [hi, ↓reduceIte]
      have hmul : ((σ.card : ℝ) * σ.inf' hne z) * ((1 : ℝ) / (σ.card : ℝ)) = σ.inf' hne z := by
        calc ((σ.card : ℝ) * σ.inf' hne z) * ((1 : ℝ) / (σ.card : ℝ))
            = σ.inf' hne z * ((σ.card : ℝ) * ((1 : ℝ) / (σ.card : ℝ))) := by ring
          _ = σ.inf' hne z * 1 := by rw [mul_one_div_cancel hCardRNe]
          _ = σ.inf' hne z := mul_one _
      rw [hmul]
      ring
    · simp only [hi, ↓reduceIte]
      ring

  have hNoFullSigma : ∀ t' ∈ W'.tets, ¬ (σ.image Fin.castSucc ⊆ tetFinset t') := by
    intro t' ht' hsub
    change t' ∈ rimSubdivTets W.n W.tets σ at ht'
    rw [rimSubdivTets, List.mem_flatMap] at ht'
    rcases ht' with ⟨t, _, ht'_in⟩
    by_cases hσ : σ ⊆ tetFinset t
    · simp only [hσ, ↓reduceIte, List.mem_map] at ht'_in
      rcases ht'_in with ⟨c, hc_sort, rfl⟩
      have hc : c ∈ σ := (Finset.mem_sort (· ≤ ·)).mp hc_sort
      rw [hTetMap] at hsub
      exact ((hCastMemSubst (tetFinset t) c c).mp
        (hsub (Finset.mem_image_of_mem Fin.castSucc hc))).1 rfl
    · simp only [hσ, ↓reduceIte, List.mem_singleton] at ht'_in
      rw [ht'_in, hTetMap] at hsub
      exact hσ ((Finset.image_subset_image_iff (Fin.castSucc_injective W.n)).mp hsub)

  have hLeftInv : ∀ w ∈ W'.carrier, ψ (ι w) = w := by
    rintro w ⟨t', ht', hw_nn, _, hw_supp⟩
    obtain ⟨x, hx_img, hx_not_t'⟩ := Finset.not_subset.mp (hNoFullSigma t' ht')
    rcases Finset.mem_image.mp hx_img with ⟨c₀, hc₀, rfl⟩
    have hw_c0 : w (Fin.castSucc c₀) = 0 := hw_supp _ hx_not_t'
    have hInfEq : σ.inf' hne (ι w) = w (Fin.last W.n) * ((1 : ℝ) / (σ.card : ℝ)) := by
      refine le_antisymm ?_ ?_
      · refine le_trans (Finset.inf'_le (ι w) hc₀) ?_
        change w (Fin.castSucc c₀) + w (Fin.last W.n) * simpBarycenter W.n σ c₀ ≤ _
        simp only [hw_c0, zero_add, simpBarycenter, hc₀, ↓reduceIte, le_rfl]
      · refine Finset.le_inf' hne (ι w) (fun u hu => ?_)
        change _ ≤ w (Fin.castSucc u) + w (Fin.last W.n) * simpBarycenter W.n σ u
        simp only [simpBarycenter, hu, ↓reduceIte]
        linarith [hw_nn (Fin.castSucc u)]
    ext k
    refine Fin.lastCases ?_ ?_ k
    · dsimp only [ψ]
      rw [Fin.lastCases_last, hInfEq]
      calc (σ.card : ℝ) * (w (Fin.last W.n) * ((1 : ℝ) / (σ.card : ℝ)))
          = w (Fin.last W.n) * ((σ.card : ℝ) * ((1 : ℝ) / (σ.card : ℝ))) := by ring
        _ = w (Fin.last W.n) * 1 := by rw [mul_one_div_cancel hCardRNe]
        _ = w (Fin.last W.n) := mul_one _
    · intro i
      dsimp only [ψ]
      rw [Fin.lastCases_castSucc, hInfEq]
      change (w (Fin.castSucc i) + w (Fin.last W.n) * simpBarycenter W.n σ i) -
        (if i ∈ σ then w (Fin.last W.n) * ((1 : ℝ) / (σ.card : ℝ)) else 0) = w (Fin.castSucc i)
      unfold simpBarycenter
      by_cases hi : i ∈ σ <;> simp only [hi, ↓reduceIte] <;> ring

  have hS2 : Set.InjOn ι W'.carrier := by
    intro w₁ hw₁ w₂ hw₂ heq
    rw [← hLeftInv w₁ hw₁, ← hLeftInv w₂ hw₂, heq]

  have hPsiSimplex : ∀ (s : Finset (Fin W.n)) (z : Fin W.n → ℝ),
      z ∈ simplexCarrier W.n s →
      (¬ (σ ⊆ s) → ψ z ∈ simplexCarrier W'.n (s.image Fin.castSucc)) ∧
      (σ ⊆ s → ∃ c ∈ σ, ψ z ∈ simplexCarrier W'.n (s.image (rimSubst W.n c))) := by
    rintro s z ⟨hz_nn, hz_sum, hz_supp⟩
    have hm_nn : 0 ≤ σ.inf' hne z :=
      Finset.le_inf' hne z (fun u _ => hz_nn u)
    have hψ_nn : ∀ k : Fin (W.n + 1), 0 ≤ ψ z k := by
      intro k
      refine Fin.lastCases ?_ ?_ k
      · dsimp only [ψ]
        rw [Fin.lastCases_last]
        exact mul_nonneg (le_of_lt hCardRPos) hm_nn
      · intro i
        dsimp only [ψ]
        rw [Fin.lastCases_castSucc]
        by_cases hi : i ∈ σ
        · simp only [hi, ↓reduceIte]
          exact sub_nonneg.mpr (Finset.inf'_le z hi)
        · simp only [hi, ↓reduceIte, sub_zero]
          exact hz_nn i
    have hψ_sum : ∑ k : Fin (W.n + 1), ψ z k = 1 := by
      rw [← hInclSum (ψ z), hRightInv z, hz_sum]
    refine ⟨?_, ?_⟩
    · intro hnot_σ
      obtain ⟨u₀, hu₀_σ, hu₀_not_s⟩ := Finset.not_subset.mp hnot_σ
      have hm_le0 : σ.inf' hne z ≤ 0 := by
        calc σ.inf' hne z ≤ z u₀ := Finset.inf'_le z hu₀_σ
          _ = 0 := hz_supp u₀ hu₀_not_s
      have hm0 : σ.inf' hne z = 0 := le_antisymm hm_le0 hm_nn
      refine ⟨hψ_nn, hψ_sum, ?_⟩
      intro k
      refine Fin.lastCases ?_ ?_ k
      · intro _
        dsimp only [ψ]
        rw [Fin.lastCases_last, hm0, mul_zero]
      · intro i hi_not_img
        have hi_not_s : i ∉ s := fun his => hi_not_img (Finset.mem_image_of_mem Fin.castSucc his)
        dsimp only [ψ]
        rw [Fin.lastCases_castSucc, hm0, ite_self, sub_zero]
        exact hz_supp i hi_not_s
    · intro hσ
      obtain ⟨c, hc_σ, hmc⟩ := Finset.exists_mem_eq_inf' hne z
      refine ⟨c, hc_σ, hψ_nn, hψ_sum, ?_⟩
      intro k
      refine Fin.lastCases ?_ ?_ k
      · intro hlast_not
        exact absurd ((hLastMemSubst s c).mpr (hσ hc_σ)) hlast_not
      · intro i hi_not_img
        dsimp only [ψ]
        rw [Fin.lastCases_castSucc]
        by_cases hic : i = c
        · subst hic
          simp only [hc_σ, ↓reduceIte, hmc, sub_self]
        · have hi_not_s : i ∉ s := fun his =>
            hi_not_img ((hCastMemSubst s c i).mpr ⟨hic, his⟩)
          have hi_not_σ : i ∉ σ := fun hiσ => hi_not_s (hσ hiσ)
          simp only [hi_not_σ, ↓reduceIte, sub_zero]
          exact hz_supp i hi_not_s

  have hPullSimp : ∀ w ∈ W'.carrier, ∀ s : Finset (Fin W.n),
      ι w ∈ simplexCarrier W.n s →
      (¬ (σ ⊆ s) → w ∈ simplexCarrier W'.n (s.image Fin.castSucc)) ∧
      (σ ⊆ s → ∃ c ∈ σ, w ∈ simplexCarrier W'.n (s.image (rimSubst W.n c))) := by
    intro w hw s hιw
    have hw_eq := hLeftInv w hw
    obtain ⟨h1, h2⟩ := hPsiSimplex s (ι w) hιw
    rw [hw_eq] at h1 h2
    exact ⟨h1, h2⟩

  
  have hContInf : ∀ (S : Finset (Fin W.n)) (hS : S.Nonempty),
      Continuous (fun z : Fin W.n → ℝ => S.inf' hS z) := by
    intro S hS
    induction hS using Finset.Nonempty.cons_induction with
    | singleton a =>
      simp only [Finset.inf'_singleton]
      exact continuous_apply a
    | cons a s ha hs ih =>
      simp only [Finset.inf'_cons hs]
      exact (continuous_apply a).inf ih

  have hContPsi : Continuous ψ := by
    refine continuous_pi (fun k => Fin.lastCases ?_ ?_ k)
    · dsimp only [ψ]
      simp only [Fin.lastCases_last]
      exact continuous_const.mul (hContInf σ hne)
    · intro i
      dsimp only [ψ]
      simp only [Fin.lastCases_castSucc]
      by_cases hi : i ∈ σ
      · simp only [hi, ↓reduceIte]
        exact (continuous_apply i).sub (hContInf σ hne)
      · simp only [hi, ↓reduceIte, sub_zero]
        exact continuous_apply i

  have hCarrierEq : W'.carrier = ψ '' W.carrier := by
    ext w
    constructor
    · intro hw
      exact ⟨ι w, hS1 hw, hLeftInv w hw⟩
    · rintro ⟨z, ⟨t, ht, hz⟩, rfl⟩
      by_cases hσ : σ ⊆ tetFinset t
      · obtain ⟨c, hc_σ, hψz⟩ := (hPsiSimplex (tetFinset t) z hz).2 hσ
        refine ⟨rimMapTet (rimSubst W.n c) t, ?_, ?_⟩
        · change rimMapTet (rimSubst W.n c) t ∈ rimSubdivTets W.n W.tets σ
          rw [rimSubdivTets, List.mem_flatMap]
          refine ⟨t, ht, ?_⟩
          simp only [hσ, ↓reduceIte, List.mem_map]
          exact ⟨c, (Finset.mem_sort (· ≤ ·)).mpr hc_σ, rfl⟩
        · rw [hTetMap]
          exact hψz
      · have hψz := (hPsiSimplex (tetFinset t) z hz).1 hσ
        refine ⟨rimMapTet Fin.castSucc t, ?_, ?_⟩
        · change rimMapTet Fin.castSucc t ∈ rimSubdivTets W.n W.tets σ
          rw [rimSubdivTets, List.mem_flatMap]
          exact ⟨t, ht, by simp [hσ]⟩
        · rw [hTetMap]
          exact hψz

  have hC9 : IsPreconnected W'.carrier := by
    rw [hCarrierEq]
    exact hPreconnW.image ψ hContPsi.continuousOn

  
  have hStarSubCar : ∀ v' : Fin W'.n, W'.closedStar v' ⊆ W'.carrier := by
    rintro v' w ⟨t', ht', _, hw⟩
    exact ⟨t', ht', hw⟩

  have hStarMaps : ∀ v' : Fin W'.n, ∃ u₀ : Fin W.n,
      Set.MapsTo ι (W'.closedStar v') (W.closedStar u₀) := by
    intro v'
    refine Fin.lastCases ?_ ?_ v'
    · obtain ⟨u₀, hu₀⟩ := hne
      refine ⟨u₀, ?_⟩
      rintro w ⟨t', ht', hlast_in, hw⟩
      change t' ∈ rimSubdivTets W.n W.tets σ at ht'
      rw [rimSubdivTets, List.mem_flatMap] at ht'
      rcases ht' with ⟨t, ht, ht'_in⟩
      by_cases hσ : σ ⊆ tetFinset t
      · simp only [hσ, ↓reduceIte, List.mem_map] at ht'_in
        rcases ht'_in with ⟨c, _, rfl⟩
        rw [hTetMap] at hw
        exact ⟨t, ht, hσ hu₀, hSimpSubst (tetFinset t) c hσ (Set.mem_image_of_mem _ hw)⟩
      · simp only [hσ, ↓reduceIte, List.mem_singleton] at ht'_in
        rw [ht'_in, hTetMap] at hlast_in
        exact absurd hlast_in (hLastNotCast (tetFinset t))
    · intro u₀
      refine ⟨u₀, ?_⟩
      rintro w ⟨t', ht', hu₀_in, hw⟩
      change t' ∈ rimSubdivTets W.n W.tets σ at ht'
      rw [rimSubdivTets, List.mem_flatMap] at ht'
      rcases ht' with ⟨t, ht, ht'_in⟩
      by_cases hσ : σ ⊆ tetFinset t
      · simp only [hσ, ↓reduceIte, List.mem_map] at ht'_in
        rcases ht'_in with ⟨c, _, rfl⟩
        rw [hTetMap] at hu₀_in hw
        have hu₀_t : u₀ ∈ tetFinset t := ((hCastMemSubst (tetFinset t) c u₀).mp hu₀_in).2
        exact ⟨t, ht, hu₀_t, hSimpSubst (tetFinset t) c hσ (Set.mem_image_of_mem _ hw)⟩
      · simp only [hσ, ↓reduceIte, List.mem_singleton] at ht'_in
        rw [ht'_in, hTetMap] at hu₀_in hw
        have hu₀_t : u₀ ∈ tetFinset t := (hCastMemCast (tetFinset t) u₀).mp hu₀_in
        exact ⟨t, ht, hu₀_t, hSimpCast (tetFinset t) (Set.mem_image_of_mem _ hw)⟩

  have hC5 : ∀ v' : Fin W'.n, Set.InjOn W'.geomMap (W'.closedStar v') := by
    intro v'
    obtain ⟨u₀, hMapsStar⟩ := hStarMaps v'
    intro w₁ hw₁ w₂ hw₂ hgeq
    have hgeq' : W.geomMap (ι w₁) = W.geomMap (ι w₂) := by
      rw [hGeomEq, hGeomEq, hgeq]
    have hιeq : ι w₁ = ι w₂ := hStarInj u₀ (hMapsStar hw₁) (hMapsStar hw₂) hgeq'
    exact hS2 (hStarSubCar v' hw₁) (hStarSubCar v' hw₂) hιeq

  
  have hC11 : ∀ f' ∈ W'.oldBdry,
      W'.isBdryFace f' ∧ W'.geomMap '' (simplexCarrier W'.n f') ⊆ M \ interior M := by
    intro f' hf'
    change f' ∈ rimSubdivTris W.n W.oldBdry σ at hf'
    rw [rimSubdivTris, List.mem_flatMap] at hf'
    rcases hf' with ⟨f, hf_old, hf'_in⟩
    obtain ⟨hf_bdry, hf_geom⟩ := hOldBdryW f hf_old
    by_cases hσ : σ ⊆ f
    · simp only [hσ, ↓reduceIte, List.mem_map] at hf'_in
      rcases hf'_in with ⟨c, hc_sort, rfl⟩
      have hc : c ∈ σ := (Finset.mem_sort (· ≤ ·)).mp hc_sort
      refine ⟨(hBdryIff _).mpr (Or.inr ⟨f, c, hc, hf_bdry, hσ, rfl⟩), ?_⟩
      rintro y ⟨w, hw, rfl⟩
      rw [← hGeomEq w]
      exact hf_geom (Set.mem_image_of_mem _ (hSimpSubst f c hσ (Set.mem_image_of_mem _ hw)))
    · simp only [hσ, ↓reduceIte, List.mem_singleton] at hf'_in
      rw [hf'_in]
      refine ⟨(hBdryIff _).mpr (Or.inl ⟨f, hf_bdry, hσ, rfl⟩), ?_⟩
      rintro y ⟨w, hw, rfl⟩
      rw [← hGeomEq w]
      exact hf_geom (Set.mem_image_of_mem _ (hSimpCast f (Set.mem_image_of_mem _ hw)))

  have hS5 : ∀ w ∈ W'.carrier, ι w ∈ W.bdryCarrier → w ∈ W'.bdryCarrier := by
    rintro w hw ⟨f, hf_bdry, hιw_f⟩
    obtain ⟨hPCast, hPSubst⟩ := hPullSimp w hw f hιw_f
    by_cases hσ : σ ⊆ f
    · obtain ⟨c, hc, hw_f'⟩ := hPSubst hσ
      exact ⟨f.image (rimSubst W.n c), (hBdryIff _).mpr (Or.inr ⟨f, c, hc, hf_bdry, hσ, rfl⟩),
        hw_f'⟩
    · exact ⟨f.image Fin.castSucc, (hBdryIff _).mpr (Or.inl ⟨f, hf_bdry, hσ, rfl⟩), hPCast hσ⟩

  have hBdrySubCar : W'.bdryCarrier ⊆ W'.carrier := by
    rintro w ⟨f', ⟨_, hlen⟩, hw_f'⟩
    cases hL : W'.tets.filter (fun t => decide (f' ⊆ tetFinset t)) with
    | nil =>
      rw [hL] at hlen
      simp at hlen
    | cons t' _ =>
      have ht'_mem : t' ∈ W'.tets.filter (fun t => decide (f' ⊆ tetFinset t)) := by
        rw [hL]
        exact List.mem_cons_self
      rcases List.mem_filter.mp ht'_mem with ⟨ht'_in, hf'_sub_dec⟩
      have hf'_sub : f' ⊆ tetFinset t' := of_decide_eq_true hf'_sub_dec
      refine ⟨t', ht'_in, hw_f'.1, hw_f'.2.1, ?_⟩
      intro k hk_not
      exact hw_f'.2.2 k (fun hk_f' => hk_not (hf'_sub hk_f'))

  have hS6 : ∀ w ∈ W'.bdryCarrier, w ∉ W'.newBdryCarrier →
      ι w ∈ W.bdryCarrier ∧ ι w ∉ W.newBdryCarrier := by
    intro w hw_bdry hw_not_new
    refine ⟨?_, ?_⟩
    · rcases hw_bdry with ⟨f', hf'_bdry, hw_f'⟩
      rcases (hBdryIff f').mp hf'_bdry with
        ⟨f, hf_bdry, _, rfl⟩ | ⟨f, c, _, hf_bdry, hσ, rfl⟩
      · exact ⟨f, hf_bdry, hSimpCast f (Set.mem_image_of_mem _ hw_f')⟩
      · exact ⟨f, hf_bdry, hSimpSubst f c hσ (Set.mem_image_of_mem _ hw_f')⟩
    · rintro ⟨f, hf_bdry, hf_not_old, hιw_f⟩
      have hw_car : w ∈ W'.carrier := hBdrySubCar hw_bdry
      obtain ⟨hPCast, hPSubst⟩ := hPullSimp w hw_car f hιw_f
      by_cases hσ : σ ⊆ f
      · obtain ⟨c, hc, hw_f'⟩ := hPSubst hσ
        refine hw_not_new ⟨f.image (rimSubst W.n c),
          (hBdryIff _).mpr (Or.inr ⟨f, c, hc, hf_bdry, hσ, rfl⟩), ?_, hw_f'⟩
        exact fun hOld => hf_not_old (hOldInvSubst f c hc hσ hOld)
      · refine hw_not_new ⟨f.image Fin.castSucc,
          (hBdryIff _).mpr (Or.inl ⟨f, hf_bdry, hσ, rfl⟩), ?_, hPCast hσ⟩
        exact fun hOld => hf_not_old (hOldInvCast f hσ hOld)

  have hParent : ∀ f' ∈ tris_W',
      (∃ f ∈ tris_W, ¬ (σ ⊆ f) ∧ f' = f.image Fin.castSucc ∧
        W'.geomMap '' (simplexCarrier W'.n f') ⊆ W.geomMap '' (simplexCarrier W.n f)) ∨
      (∃ f ∈ tris_W, ∃ c ∈ σ, σ ⊆ f ∧ f' = f.image (rimSubst W.n c) ∧
        W'.geomMap '' (simplexCarrier W'.n f') ⊆ W.geomMap '' (simplexCarrier W.n f)) := by
    intro f' hf'
    change f' ∈ rimSubdivTris W.n tris_W σ at hf'
    rw [rimSubdivTris, List.mem_flatMap] at hf'
    rcases hf' with ⟨f, hf_mem, hf'_in⟩
    by_cases hσ : σ ⊆ f
    · simp only [hσ, ↓reduceIte, List.mem_map] at hf'_in
      rcases hf'_in with ⟨c, hc_sort, rfl⟩
      refine Or.inr ⟨f, hf_mem, c, (Finset.mem_sort (· ≤ ·)).mp hc_sort, hσ, rfl, ?_⟩
      rintro y ⟨w, hw, rfl⟩
      rw [← hGeomEq w]
      exact Set.mem_image_of_mem _ (hSimpSubst f c hσ (Set.mem_image_of_mem _ hw))
    · simp only [hσ, ↓reduceIte, List.mem_singleton] at hf'_in
      rw [hf'_in]
      refine Or.inl ⟨f, hf_mem, hσ, rfl, ?_⟩
      rintro y ⟨w, hw, rfl⟩
      rw [← hGeomEq w]
      exact Set.mem_image_of_mem _ (hSimpCast f (Set.mem_image_of_mem _ hw))

  exact ⟨hC1, hC2, hC3, hC4, hC5, hC6, hC9, hC10, hC11,
    ⟨hS1, hS2, hGeomEq, hS4, hS5, hS6⟩, hSingle, hMem', hParent⟩


theorem rim_subdiv_preserves_3d_edge_links : ∀ (M : Set R3) (W : CombMan3) (σ : Finset (Fin W.n)),
      IsValidCombMan3 M W →
      (σ.card = 2 ∨ σ.card = 3) →
      (∃ f₀ : Finset (Fin W.n), W.isBdryFace f₀ ∧ σ ⊆ f₀) →
      ∀ e : Finset (Fin (rimSubdivMan W σ).n),
        e.card = 2 →
        (rimSubdivMan W σ).isSimplexOf e →
        let lkEdges := ((rimSubdivMan W σ).tets.filter (fun t => decide (e ⊆ tetFinset t))).map
          (fun t => tetFinset t \ e)
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ f : Finset (Fin (rimSubdivMan W σ).n), (rimSubdivMan W σ).isBdryFace f ∧ e ⊆ f) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts,
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ f : Finset (Fin (rimSubdivMan W σ).n), (rimSubdivMan W σ).isBdryFace f ∧ e ⊆ f) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) :=
by
  intro M W σ hValid hσ_card hσ_bdry e he_card he_simp
  let rimEdgeLinkSpec : ∀ {N : ℕ}, Prop → List (Finset (Fin N)) → Prop :=
    fun {N} isBdry lkEdges =>
      let lkVerts := Finset.univ.filter (fun u : Fin N => ∃ s ∈ lkEdges, u ∈ s)
      IsSimpleGraphConn lkVerts lkEdges ∧
      (isBdry →
        (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ lkVerts,
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
      (¬ isBdry →
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)

  
  
  
  have hSymmRTG : ∀ {α : Type} {R : α → α → Prop},
      (∀ a b, R a b → R b a) → ∀ {u v : α},
      Relation.ReflTransGen R u v → Relation.ReflTransGen R v u := by
    intro α R hsym u v huv
    induction huv with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact (Relation.ReflTransGen.single (hsym _ _ hbc)).trans ih

  have hFilterLenSum : ∀ {α : Type} (l : List α) (p : α → Bool),
      (l.filter p).length = (l.map (fun x => if p x then 1 else 0)).sum := by
    intro α l p
    induction l with
    | nil => rfl
    | cons a as ih =>
      cases hp : p a <;> simp [hp, ih]
      omega

  have hSumMapMul : ∀ {α : Type} (l : List α) (k : ℕ) (f : α → ℕ),
      (l.map (fun x => k * f x)).sum = k * (l.map f).sum := by
    intro α l k f
    induction l with
    | nil => simp
    | cons a as ih => simp [List.map_cons, List.sum_cons, ih, Nat.mul_add]

  have hNodupSumSingle : ∀ {α : Type} [DecidableEq α] (l : List α) (x₀ : α) (v : ℕ),
      l.Nodup → x₀ ∈ l → (l.map (fun x => if x = x₀ then v else 0)).sum = v := by
    intro α _ l x₀ v hnod hmem
    induction l with
    | nil => nomatch hmem
    | cons a as ih =>
      rcases List.nodup_cons.mp hnod with ⟨ha_not, has_nod⟩
      by_cases hax : a = x₀
      · subst hax
        have hzero : (as.map (fun x => if x = a then v else 0)).sum = 0 := by
          refine List.sum_eq_zero ?_
          intro y hy
          rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
          have hza : z ≠ a := fun h => ha_not (h ▸ hz)
          simp [hza]
        simp [hzero]
      · have hx_as : x₀ ∈ as := (List.mem_cons.mp hmem).resolve_left (Ne.symm hax)
        simp [hax, ih has_nod hx_as]

  have hFlatMapFilter : ∀ {α β : Type} (l : List α) (p : α → Bool) (f : α → List β),
      (∀ x ∈ l, p x = false → f x = []) →
      l.flatMap f = (l.filter p).flatMap f := by
    intro α β l p f hzero
    induction l with
    | nil => rfl
    | cons a as ih =>
      have ih' := ih (fun x hx => hzero x (List.mem_cons_of_mem _ hx))
      cases hpa : p a
      · simp [List.flatMap_cons, hpa, hzero a List.mem_cons_self hpa, ih']
      · simp [List.flatMap_cons, hpa, ih']

  have hPermFlatMap : ∀ {α β : Type} (l : List α) (f g : α → List β),
      (∀ x ∈ l, List.Perm (f x) (g x)) →
      List.Perm (l.flatMap f) (l.flatMap g) := by
    intro α β l f g hfg
    induction l with
    | nil => exact List.Perm.nil
    | cons a as ih =>
      simp only [List.flatMap_cons]
      exact (hfg a List.mem_cons_self).append
        (ih (fun x hx => hfg x (List.mem_cons_of_mem _ hx)))

  have hSortFilterToFinset : ∀ {N : ℕ} (s : Finset (Fin N)) (p : Fin N → Bool),
      ((s.sort (· ≤ ·)).filter p).Nodup ∧
      ((s.sort (· ≤ ·)).filter p).toFinset = s.filter (fun x => p x = true) := by
    intro N s p
    refine ⟨(s.sort_nodup (· ≤ ·)).filter p, ?_⟩
    ext x
    simp

  have hSortFilterLen : ∀ {N : ℕ} (s : Finset (Fin N)) (p : Fin N → Bool),
      ((s.sort (· ≤ ·)).filter p).length = (s.filter (fun x => p x = true)).card := by
    intro N s p
    obtain ⟨hnod, htf⟩ := hSortFilterToFinset s p
    rw [← List.toFinset_card_of_nodup hnod, htf]

  have hSortFilterSingleton : ∀ {N : ℕ} (s : Finset (Fin N)) (p : Fin N → Bool) (c₀ : Fin N),
      s.filter (fun x => p x = true) = {c₀} →
      (s.sort (· ≤ ·)).filter p = [c₀] := by
    intro N s p c₀ hEq
    have hlen : ((s.sort (· ≤ ·)).filter p).length = 1 := by
      rw [hSortFilterLen, hEq, Finset.card_singleton]
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen
    have hx_mem : x ∈ ((s.sort (· ≤ ·)).filter p).toFinset := by
      rw [hx]
      simp
    rw [(hSortFilterToFinset s p).2, hEq, Finset.mem_singleton] at hx_mem
    rw [hx, hx_mem]

  have hSortFilterPerm2 : ∀ {N : ℕ} (s : Finset (Fin N)) (p : Fin N → Bool) (a b : Fin N),
      a ≠ b → s.filter (fun x => p x = true) = {a, b} →
      List.Perm ((s.sort (· ≤ ·)).filter p) [a, b] := by
    intro N s p a b hab hEq
    obtain ⟨hnod, htf⟩ := hSortFilterToFinset s p
    refine List.perm_of_nodup_nodup_toFinset_eq hnod (by simp [hab]) ?_
    rw [htf, hEq]
    ext x
    simp

  have hSortFilterPerm3 : ∀ {N : ℕ} (s : Finset (Fin N)) (p : Fin N → Bool) (a b c : Fin N),
      a ≠ b → a ≠ c → b ≠ c →
      s.filter (fun x => p x = true) = {a, b, c} →
      List.Perm ((s.sort (· ≤ ·)).filter p) [a, b, c] := by
    intro N s p a b c hab hac hbc hEq
    obtain ⟨hnod, htf⟩ := hSortFilterToFinset s p
    refine List.perm_of_nodup_nodup_toFinset_eq hnod (by simp [hab, hac, hbc]) ?_
    rw [htf, hEq]
    ext x
    simp

  
  
  
  have hPermSpec : ∀ {N : ℕ} {isBdry₁ isBdry₂ : Prop}
      {lk₁ lk₂ : List (Finset (Fin N))},
      (isBdry₂ ↔ isBdry₁) →
      List.Perm lk₂ lk₁ →
      rimEdgeLinkSpec isBdry₁ lk₁ →
      rimEdgeLinkSpec isBdry₂ lk₂ := by
    intro N isBdry₁ isBdry₂ lk₁ lk₂ hB hP ⟨hConn₁, hBdry₁, hInt₁⟩
    have hV : Finset.univ.filter (fun u : Fin N => ∃ s ∈ lk₂, u ∈ s) =
        Finset.univ.filter (fun u : Fin N => ∃ s ∈ lk₁, u ∈ s) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨s, hs, hu⟩ => ⟨s, hP.mem_iff.mp hs, hu⟩,
        fun ⟨s, hs, hu⟩ => ⟨s, hP.mem_iff.mpr hs, hu⟩⟩
    have hDeg : ∀ u : Fin N,
        (lk₂.filter (fun s => decide (u ∈ s))).length =
          (lk₁.filter (fun s => decide (u ∈ s))).length :=
      fun u => (hP.filter (fun s => decide (u ∈ s))).length_eq
    have hStepEq : (fun a b : Fin N => ∃ c ∈ lk₂, a ∈ c ∧ b ∈ c) =
        (fun a b : Fin N => ∃ c ∈ lk₁, a ∈ c ∧ b ∈ c) := by
      funext a b
      exact propext ⟨fun ⟨c, hc, ha, hb⟩ => ⟨c, hP.mem_iff.mp hc, ha, hb⟩,
        fun ⟨c, hc, ha, hb⟩ => ⟨c, hP.mem_iff.mpr hc, ha, hb⟩⟩
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨by rw [hV]; exact hConn₁.1, ?_⟩
      intro u hu v hv
      rw [hV] at hu hv
      rw [hStepEq]
      exact hConn₁.2 u hu v hv
    · intro hb₂
      obtain ⟨hCard2, hDegs12⟩ := hBdry₁ (hB.mp hb₂)
      refine ⟨?_, ?_⟩
      · have hFiltEq :
            (Finset.univ.filter (fun u : Fin N => ∃ s ∈ lk₂, u ∈ s)).filter
              (fun u => (lk₂.filter (fun s => decide (u ∈ s))).length = 1) =
              (Finset.univ.filter (fun u : Fin N => ∃ s ∈ lk₁, u ∈ s)).filter
                (fun u => (lk₁.filter (fun s => decide (u ∈ s))).length = 1) := by
          rw [hV]
          refine Finset.filter_congr ?_
          intro u _
          rw [hDeg u]
        rw [hFiltEq]
        exact hCard2
      · intro u hu
        rw [hV] at hu
        rw [hDeg u]
        exact hDegs12 u hu
    · intro hnb₂ u hu
      rw [hV] at hu
      rw [hDeg u]
      exact hInt₁ (fun hb₁ => hnb₂ (hB.mpr hb₁)) u hu

  have hMapSpec : ∀ {N₁ N₂ : ℕ} (φ : Fin N₁ → Fin N₂) (isBdry : Prop)
      (lk₁ : List (Finset (Fin N₁))),
      Function.Injective φ →
      rimEdgeLinkSpec isBdry lk₁ →
      rimEdgeLinkSpec isBdry (lk₁.map (Finset.image φ)) := by
    intro N₁ N₂ φ isBdry lk₁ hφ ⟨hConn₁, hBdry₁, hInt₁⟩
    let lkVerts₁ := Finset.univ.filter (fun u : Fin N₁ => ∃ s ∈ lk₁, u ∈ s)
    have hVerts : Finset.univ.filter (fun w : Fin N₂ => ∃ s ∈ lk₁.map (Finset.image φ), w ∈ s) =
        lkVerts₁.image φ := by
      ext w
      simp only [lkVerts₁, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_map, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨s, hs, rfl⟩, hw_img⟩
        rcases Finset.mem_image.mp hw_img with ⟨u, hu, rfl⟩
        exact ⟨u, ⟨s, hs, hu⟩, rfl⟩
      · rintro ⟨u, ⟨s, hs, hu⟩, rfl⟩
        exact ⟨s.image φ, ⟨s, hs, rfl⟩, Finset.mem_image_of_mem φ hu⟩
    have hDeg : ∀ u : Fin N₁,
        ((lk₁.map (Finset.image φ)).filter (fun s' => decide (φ u ∈ s'))).length =
          (lk₁.filter (fun s => decide (u ∈ s))).length := by
      intro u
      rw [List.filter_map, List.length_map]
      congr 1
      refine List.filter_congr ?_
      intro s _
      simp only [Function.comp_apply, Finset.mem_image, hφ.eq_iff, exists_eq_right]
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨by rw [hVerts]; exact hConn₁.1.image φ, ?_⟩
      intro w₁ hw₁ w₂ hw₂
      rw [hVerts] at hw₁ hw₂
      rcases Finset.mem_image.mp hw₁ with ⟨u₁, hu₁, rfl⟩
      rcases Finset.mem_image.mp hw₂ with ⟨u₂, hu₂, rfl⟩
      have hwalk₁ := hConn₁.2 u₁ hu₁ u₂ hu₂
      clear hw₁ hw₂ hu₁ hu₂
      induction hwalk₁ with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih =>
        rcases hbc with ⟨s, hs, ha, hb⟩
        exact ih.tail ⟨s.image φ, List.mem_map_of_mem hs,
          Finset.mem_image_of_mem φ ha, Finset.mem_image_of_mem φ hb⟩
    · intro hb
      obtain ⟨hCard2, hDegs12⟩ := hBdry₁ hb
      refine ⟨?_, ?_⟩
      · have hFiltImg :
            (Finset.univ.filter (fun w : Fin N₂ => ∃ s ∈ lk₁.map (Finset.image φ), w ∈ s)).filter
              (fun w => ((lk₁.map (Finset.image φ)).filter (fun s' => decide (w ∈ s'))).length = 1) =
              (lkVerts₁.filter (fun u => (lk₁.filter (fun s => decide (u ∈ s))).length = 1)).image φ := by
          rw [hVerts]
          ext w
          simp only [Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨u, hu, rfl⟩, hdeg1⟩
            rw [hDeg u] at hdeg1
            exact ⟨u, ⟨hu, hdeg1⟩, rfl⟩
          · rintro ⟨u, ⟨hu, hdeg1⟩, rfl⟩
            rw [hDeg u]
            exact ⟨⟨u, hu, rfl⟩, hdeg1⟩
        rw [hFiltImg, Finset.card_image_of_injective _ hφ]
        exact hCard2
      · intro w hw
        rw [hVerts] at hw
        rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
        rw [hDeg u]
        exact hDegs12 u hu
    · intro hnb w hw
      rw [hVerts] at hw
      rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
      rw [hDeg u]
      exact hInt₁ hnb u hu

  have hBisectSpec : ∀ {N : ℕ} (isBdry : Prop) (lk₁ : List (Finset (Fin N)))
      (p q : Fin N),
      p ≠ q →
      lk₁.Nodup →
      ({p, q} : Finset (Fin N)) ∈ lk₁ →
      rimEdgeLinkSpec isBdry lk₁ →
      rimEdgeLinkSpec isBdry
        (lk₁.flatMap (fun s =>
          if s = ({p, q} : Finset (Fin N)) then
            [({Fin.castSucc p, Fin.last N} : Finset (Fin (N + 1))),
             ({Fin.last N, Fin.castSucc q} : Finset (Fin (N + 1)))]
          else
            [s.image Fin.castSucc])) := by
    intro N isBdry lk₁ p q hpq hNodup hMem_pq ⟨hConn₁, hBdry₁, hInt₁⟩
    let step : Finset (Fin N) → List (Finset (Fin (N + 1))) := fun s =>
      if s = ({p, q} : Finset (Fin N)) then
        [({Fin.castSucc p, Fin.last N} : Finset (Fin (N + 1))),
         ({Fin.last N, Fin.castSucc q} : Finset (Fin (N + 1)))]
      else
        [s.image Fin.castSucc]
    let lk₂ := lk₁.flatMap step
    let lkVerts₁ := Finset.univ.filter (fun u : Fin N => ∃ s ∈ lk₁, u ∈ s)
    let lkVerts₂ := Finset.univ.filter (fun w : Fin (N + 1) => ∃ s' ∈ lk₂, w ∈ s')
    have hMem_pl : ({Fin.castSucc p, Fin.last N} : Finset (Fin (N + 1))) ∈ lk₂ := by
      refine List.mem_flatMap.mpr ⟨{p, q}, hMem_pq, ?_⟩
      simp [step]
    have hMem_lq : ({Fin.last N, Fin.castSucc q} : Finset (Fin (N + 1))) ∈ lk₂ := by
      refine List.mem_flatMap.mpr ⟨{p, q}, hMem_pq, ?_⟩
      simp [step]
    have hp_v1 : p ∈ lkVerts₁ := by
      simp only [lkVerts₁, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨{p, q}, hMem_pq, by simp⟩
    have hq_v1 : q ∈ lkVerts₁ := by
      simp only [lkVerts₁, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨{p, q}, hMem_pq, by simp⟩
    have hVerts₂ : lkVerts₂ = insert (Fin.last N) (lkVerts₁.image Fin.castSucc) := by
      ext w
      refine Fin.lastCases ?_ ?_ w
      · simp only [lkVerts₂, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert_self, iff_true]
        exact ⟨{Fin.castSucc p, Fin.last N}, hMem_pl, by simp⟩
      · intro u
        have hu_ne_last : Fin.castSucc u ≠ Fin.last N := Fin.castSucc_ne_last u
        simp only [lkVerts₂, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, hu_ne_last, false_or, Finset.mem_image,
          (Fin.castSucc_injective N).eq_iff, exists_eq_right]
        constructor
        · rintro ⟨s', hs', hu'⟩
          rcases List.mem_flatMap.mp hs' with ⟨s, hs, hs'_step⟩
          dsimp only [step] at hs'_step
          split_ifs at hs'_step with hspq
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'_step
            rcases hs'_step with rfl | rfl
            · simp only [Finset.mem_insert, Finset.mem_singleton, hu_ne_last, or_false,
                (Fin.castSucc_injective N).eq_iff] at hu'
              exact hu' ▸ hp_v1
            · simp only [Finset.mem_insert, Finset.mem_singleton, hu_ne_last, false_or,
                (Fin.castSucc_injective N).eq_iff] at hu'
              exact hu' ▸ hq_v1
          · simp only [List.mem_singleton] at hs'_step
            subst hs'_step
            rcases Finset.mem_image.mp hu' with ⟨z, hz, hzu⟩
            have hzu' : z = u := Fin.castSucc_injective N hzu
            simp only [lkVerts₁, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨s, hs, hzu' ▸ hz⟩
        · intro hu₁
          simp only [lkVerts₁, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁
          rcases hu₁ with ⟨s, hs, hu_s⟩
          by_cases hspq : s = {p, q}
          · subst hspq
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu_s
            rcases hu_s with rfl | rfl
            · exact ⟨{Fin.castSucc u, Fin.last N}, hMem_pl, by simp⟩
            · exact ⟨{Fin.last N, Fin.castSucc u}, hMem_lq, by simp⟩
          · refine ⟨s.image Fin.castSucc, ?_, Finset.mem_image_of_mem _ hu_s⟩
            refine List.mem_flatMap.mpr ⟨s, hs, ?_⟩
            simp [step, hspq]
    let R₂ : Fin (N + 1) → Fin (N + 1) → Prop :=
      fun a b => ∃ s' ∈ lk₂, a ∈ s' ∧ b ∈ s'
    have hSym₂ : ∀ {a b}, Relation.ReflTransGen R₂ a b → Relation.ReflTransGen R₂ b a :=
      @hSymmRTG (Fin (N + 1)) R₂ (fun _ _ ⟨s', hs', ha, hb⟩ => ⟨s', hs', hb, ha⟩)
    have hStep_pl : R₂ (Fin.castSucc p) (Fin.last N) :=
      ⟨{Fin.castSucc p, Fin.last N}, hMem_pl, by simp, by simp⟩
    have hStep_lq : R₂ (Fin.last N) (Fin.castSucc q) :=
      ⟨{Fin.last N, Fin.castSucc q}, hMem_lq, by simp, by simp⟩
    have hLiftStep : ∀ a b : Fin N, (∃ s ∈ lk₁, a ∈ s ∧ b ∈ s) →
        Relation.ReflTransGen R₂ (Fin.castSucc a) (Fin.castSucc b) := by
      rintro a b ⟨s, hs, ha, hb⟩
      by_cases hspq : s = {p, q}
      · subst hspq
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact Relation.ReflTransGen.refl
        · exact (Relation.ReflTransGen.single hStep_pl).tail hStep_lq
        · exact hSym₂ ((Relation.ReflTransGen.single hStep_pl).tail hStep_lq)
        · exact Relation.ReflTransGen.refl
      · refine Relation.ReflTransGen.single ⟨s.image Fin.castSucc, ?_,
          Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ hb⟩
        refine List.mem_flatMap.mpr ⟨s, hs, ?_⟩
        simp [step, hspq]
    have hLiftWalk : ∀ {u v : Fin N},
        Relation.ReflTransGen (fun a b => ∃ s ∈ lk₁, a ∈ s ∧ b ∈ s) u v →
        Relation.ReflTransGen R₂ (Fin.castSucc u) (Fin.castSucc v) := by
      intro u v huv
      induction huv with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih => exact ih.trans (hLiftStep _ _ hbc)
    have hToLast : ∀ w ∈ lkVerts₂, Relation.ReflTransGen R₂ w (Fin.last N) := by
      intro w hw
      rw [hVerts₂] at hw
      rcases Finset.mem_insert.mp hw with rfl | hw_img
      · exact Relation.ReflTransGen.refl
      · rcases Finset.mem_image.mp hw_img with ⟨u, hu, rfl⟩
        exact (hLiftWalk (hConn₁.2 u hu p hp_v1)).tail hStep_pl
    have hDegLast : (lk₂.filter (fun s' => decide (Fin.last N ∈ s'))).length = 2 := by
      dsimp only [lk₂]
      rw [List.filter_flatMap, List.length_flatMap]
      have hMapEq : lk₁.map (fun s => ((step s).filter (fun s' => decide (Fin.last N ∈ s'))).length) =
          lk₁.map (fun s => if s = ({p, q} : Finset (Fin N)) then 2 else 0) := by
        refine List.map_congr_left ?_
        intro s _
        dsimp only [step]
        split_ifs with hspq
        · simp
        · have hnot : Fin.last N ∉ s.image Fin.castSucc := by
            intro hm
            rcases Finset.mem_image.mp hm with ⟨z, _, hz⟩
            exact Fin.castSucc_ne_last z hz
          simp [hnot]
      rw [hMapEq]
      exact hNodupSumSingle lk₁ {p, q} 2 hNodup hMem_pq
    have hDegCast : ∀ u : Fin N,
        (lk₂.filter (fun s' => decide (Fin.castSucc u ∈ s'))).length =
          (lk₁.filter (fun s => decide (u ∈ s))).length := by
      intro u
      dsimp only [lk₂]
      rw [List.filter_flatMap, List.length_flatMap, hFilterLenSum lk₁ (fun s => decide (u ∈ s))]
      congr 1
      refine List.map_congr_left ?_
      intro s _
      have hu_ne_last : Fin.castSucc u ≠ Fin.last N := Fin.castSucc_ne_last u
      dsimp only [step]
      by_cases hspq : s = {p, q}
      · subst hspq
        simp only [↓reduceIte]
        by_cases hup : u = p
        · subst hup
          simp [hu_ne_last, (Fin.castSucc_injective N).eq_iff, hpq]
        · by_cases huq : u = q
          · subst huq
            simp [hu_ne_last, (Fin.castSucc_injective N).eq_iff, hup]
          · simp [hu_ne_last, (Fin.castSucc_injective N).eq_iff, hup, huq]
      · simp only [hspq, ↓reduceIte]
        by_cases hus : u ∈ s
        · simp [(Fin.castSucc_injective N).eq_iff, hus]
        · simp [(Fin.castSucc_injective N).eq_iff, hus]
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨⟨Fin.last N, ?_⟩, ?_⟩
      · change Fin.last N ∈ lkVerts₂
        rw [hVerts₂]; exact Finset.mem_insert_self _ _
      · intro w₁ hw₁ w₂ hw₂
        exact (hToLast w₁ hw₁).trans (hSym₂ (hToLast w₂ hw₂))
    · intro hb
      obtain ⟨hCard2, hDegs12⟩ := hBdry₁ hb
      refine ⟨?_, ?_⟩
      · have hFiltEq :
            lkVerts₂.filter (fun w => (lk₂.filter (fun s' => decide (w ∈ s'))).length = 1) =
              (lkVerts₁.filter (fun u => (lk₁.filter (fun s => decide (u ∈ s))).length = 1)).image
                Fin.castSucc := by
          rw [hVerts₂]
          ext w
          refine Fin.lastCases ?_ ?_ w
          · simp [hDegLast, Fin.castSucc_ne_last]
          · intro u
            simp [Fin.castSucc_ne_last, (Fin.castSucc_injective N).eq_iff, hDegCast u]
        change (lkVerts₂.filter (fun w => (lk₂.filter (fun s' => decide (w ∈ s'))).length = 1)).card = 2
        rw [hFiltEq, Finset.card_image_of_injective _ (Fin.castSucc_injective N)]
        exact hCard2
      · intro w hw
        change w ∈ lkVerts₂ at hw
        rw [hVerts₂] at hw
        rcases Finset.mem_insert.mp hw with rfl | hw_img
        · right; exact hDegLast
        · rcases Finset.mem_image.mp hw_img with ⟨u, hu, rfl⟩
          change (lk₂.filter (fun s' => decide (Fin.castSucc u ∈ s'))).length = 1 ∨
            (lk₂.filter (fun s' => decide (Fin.castSucc u ∈ s'))).length = 2
          rw [hDegCast u]
          exact hDegs12 u hu
    · intro hnb w hw
      change w ∈ lkVerts₂ at hw
      rw [hVerts₂] at hw
      rcases Finset.mem_insert.mp hw with rfl | hw_img
      · exact hDegLast
      · rcases Finset.mem_image.mp hw_img with ⟨u, hu, rfl⟩
        change (lk₂.filter (fun s' => decide (Fin.castSucc u ∈ s'))).length = 2
        rw [hDegCast u]
        exact hInt₁ hnb u hu

  have hPath2Spec : ∀ {N : ℕ} (isBdry : Prop) (a b w : Fin N),
      a ≠ b → a ≠ w → b ≠ w → isBdry →
      rimEdgeLinkSpec isBdry [({a, w} : Finset (Fin N)), ({b, w} : Finset (Fin N))] := by
    intro N isBdry a b w hab haw hbw hb
    let L : List (Finset (Fin N)) := [{a, w}, {b, w}]
    let V := Finset.univ.filter (fun u : Fin N => ∃ s ∈ L, u ∈ s)
    have hV : V = ({a, b, w} : Finset (Fin N)) := by
      ext z
      simp only [V, L, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons,
        List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨s, rfl | rfl, hz⟩ <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hz <;> tauto
      · rintro (hz | hz | hz)
        · rw [hz]; exact ⟨{a, w}, Or.inl rfl, by simp⟩
        · rw [hz]; exact ⟨{b, w}, Or.inr rfl, by simp⟩
        · rw [hz]; exact ⟨{a, w}, Or.inl rfl, by simp⟩
    let R : Fin N → Fin N → Prop := fun x y => ∃ s ∈ L, x ∈ s ∧ y ∈ s
    have hSym : ∀ {x y}, Relation.ReflTransGen R x y → Relation.ReflTransGen R y x :=
      @hSymmRTG (Fin N) R (fun _ _ ⟨s, hs, hx, hy⟩ => ⟨s, hs, hy, hx⟩)
    have hToW : ∀ z ∈ V, Relation.ReflTransGen R z w := by
      intro z hz
      rw [hV] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact Relation.ReflTransGen.single ⟨{z, w}, by simp [L], by simp, by simp⟩
      · exact Relation.ReflTransGen.single ⟨{z, w}, by simp [L], by simp, by simp⟩
      · exact Relation.ReflTransGen.refl
    have hDegA : (L.filter (fun s => decide (a ∈ s))).length = 1 := by
      simp [L, hab, haw]
    have hDegB : (L.filter (fun s => decide (b ∈ s))).length = 1 := by
      simp [L, Ne.symm hab, hbw]
    have hDegW : (L.filter (fun s => decide (w ∈ s))).length = 2 := by
      simp [L]
    refine ⟨⟨⟨w, by change w ∈ V; rw [hV]; simp⟩, fun x hx y hy => (hToW x hx).trans (hSym (hToW y hy))⟩,
      ?_, fun hnb => absurd hb hnb⟩
    intro _
    refine ⟨?_, ?_⟩
    · have hFilt : V.filter (fun u => (L.filter (fun s => decide (u ∈ s))).length = 1) = {a, b} := by
        rw [hV]
        ext z
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hz | hz | hz, h1⟩
          · exact Or.inl hz
          · exact Or.inr hz
          · rw [hz, hDegW] at h1; omega
        · rintro (hz | hz)
          · rw [hz]; exact ⟨Or.inl rfl, hDegA⟩
          · rw [hz]; exact ⟨Or.inr (Or.inl rfl), hDegB⟩
      change (V.filter (fun u => (L.filter (fun s => decide (u ∈ s))).length = 1)).card = 2
      rw [hFilt, Finset.card_pair hab]
    · intro u hu
      change u ∈ V at hu
      rw [hV] at hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with hu | hu | hu
      · rw [hu]; left; exact hDegA
      · rw [hu]; left; exact hDegB
      · rw [hu]; right; exact hDegW

  have hCycle3Spec : ∀ {N : ℕ} (isBdry : Prop) (a b c : Fin N),
      a ≠ b → a ≠ c → b ≠ c → ¬ isBdry →
      rimEdgeLinkSpec isBdry
        [({a, b} : Finset (Fin N)), ({b, c} : Finset (Fin N)), ({a, c} : Finset (Fin N))] := by
    intro N isBdry a b c hab hac hbc hnb
    let L : List (Finset (Fin N)) := [{a, b}, {b, c}, {a, c}]
    let V := Finset.univ.filter (fun u : Fin N => ∃ s ∈ L, u ∈ s)
    have hV : V = ({a, b, c} : Finset (Fin N)) := by
      ext z
      simp only [V, L, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons,
        List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨s, rfl | rfl | rfl, hz⟩ <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hz <;> tauto
      · rintro (hz | hz | hz)
        · rw [hz]; exact ⟨{a, b}, Or.inl rfl, by simp⟩
        · rw [hz]; exact ⟨{a, b}, Or.inl rfl, by simp⟩
        · rw [hz]; exact ⟨{b, c}, Or.inr (Or.inl rfl), by simp⟩
    let R : Fin N → Fin N → Prop := fun x y => ∃ s ∈ L, x ∈ s ∧ y ∈ s
    have hSym : ∀ {x y}, Relation.ReflTransGen R x y → Relation.ReflTransGen R y x :=
      @hSymmRTG (Fin N) R (fun _ _ ⟨s, hs, hx, hy⟩ => ⟨s, hs, hy, hx⟩)
    have hToA : ∀ z ∈ V, Relation.ReflTransGen R z a := by
      intro z hz
      rw [hV] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨{a, z}, by simp [L], by simp, by simp⟩
      · exact Relation.ReflTransGen.single ⟨{a, z}, by simp [L], by simp, by simp⟩
    refine ⟨⟨⟨a, by change a ∈ V; rw [hV]; simp⟩, fun x hx y hy => (hToA x hx).trans (hSym (hToA y hy))⟩,
      fun hb => absurd hb hnb, ?_⟩
    intro _ u hu
    change u ∈ V at hu
    rw [hV] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with hu | hu | hu
    · rw [hu]; simp [hab, hac]
    · rw [hu]; simp [Ne.symm hab, hbc]
    · rw [hu]; simp [Ne.symm hac, Ne.symm hbc]

  have hCycle4Spec : ∀ {N : ℕ} (isBdry : Prop) (a b x y : Fin N),
      a ≠ b → a ≠ x → a ≠ y → b ≠ x → b ≠ y → x ≠ y → ¬ isBdry →
      rimEdgeLinkSpec isBdry
        [({a, x} : Finset (Fin N)), ({b, x} : Finset (Fin N)),
         ({a, y} : Finset (Fin N)), ({b, y} : Finset (Fin N))] := by
    intro N isBdry a b x y hab hax hay hbx hby hxy hnb
    let L : List (Finset (Fin N)) := [{a, x}, {b, x}, {a, y}, {b, y}]
    let V := Finset.univ.filter (fun u : Fin N => ∃ s ∈ L, u ∈ s)
    have hV : V = ({a, b, x, y} : Finset (Fin N)) := by
      ext z
      simp only [V, L, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons,
        List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨s, rfl | rfl | rfl | rfl, hz⟩ <;>
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz <;> tauto
      · rintro (hz | hz | hz | hz)
        · rw [hz]; exact ⟨{a, x}, Or.inl rfl, by simp⟩
        · rw [hz]; exact ⟨{b, x}, Or.inr (Or.inl rfl), by simp⟩
        · rw [hz]; exact ⟨{a, x}, Or.inl rfl, by simp⟩
        · rw [hz]; exact ⟨{a, y}, Or.inr (Or.inr (Or.inl rfl)), by simp⟩
    let R : Fin N → Fin N → Prop := fun u v => ∃ s ∈ L, u ∈ s ∧ v ∈ s
    have hSym : ∀ {u v}, Relation.ReflTransGen R u v → Relation.ReflTransGen R v u :=
      @hSymmRTG (Fin N) R (fun _ _ ⟨s, hs, hu, hv⟩ => ⟨s, hs, hv, hu⟩)
    have hXA : R x a := ⟨{a, x}, by simp [L], by simp, by simp⟩
    have hYA : R y a := ⟨{a, y}, by simp [L], by simp, by simp⟩
    have hBX : R b x := ⟨{b, x}, by simp [L], by simp, by simp⟩
    have hToA : ∀ z ∈ V, Relation.ReflTransGen R z a := by
      intro z hz
      rw [hV] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz | hz | hz
      · rw [hz]
      · rw [hz]; exact (Relation.ReflTransGen.single hBX).tail hXA
      · rw [hz]; exact Relation.ReflTransGen.single hXA
      · rw [hz]; exact Relation.ReflTransGen.single hYA
    refine ⟨⟨⟨a, by change a ∈ V; rw [hV]; simp⟩, fun u hu v hv => (hToA u hu).trans (hSym (hToA v hv))⟩,
      fun hb => absurd hb hnb, ?_⟩
    intro _ u hu
    change u ∈ V at hu
    rw [hV] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with hu | hu | hu | hu
    · rw [hu]; simp [hab, hax, hay]
    · rw [hu]; simp [Ne.symm hab, hbx, hby]
    · rw [hu]; simp [Ne.symm hax, Ne.symm hbx, hxy]
    · rw [hu]; simp [Ne.symm hay, Ne.symm hby, Ne.symm hxy]

  
  
  
  have hTetsNodup : W.tets.Nodup := List.Nodup.of_map tetFinset hValid.2.1
  have hTetInj : ∀ {t₁ t₂}, t₁ ∈ W.tets → t₂ ∈ W.tets →
      tetFinset t₁ = tetFinset t₂ → t₁ = t₂ :=
    fun ht₁ ht₂ hEq => List.inj_on_of_nodup_map hValid.2.1 ht₁ ht₂ hEq

  have hTetCard4 : ∀ t ∈ W.tets, (tetFinset t).card = 4 := by
    rintro ⟨v₀, v₁, v₂, v₃⟩ ht
    have hdet : 0 < det3Vec (W.pos v₁ - W.pos v₀) (W.pos v₂ - W.pos v₀) (W.pos v₃ - W.pos v₀) :=
      hValid.2.2.2.1 (v₀, v₁, v₂, v₃) ht
    have h01 : v₀ ≠ v₁ := by
      rintro rfl; rw [sub_self] at hdet; simp [det3Vec] at hdet
    have h02 : v₀ ≠ v₂ := by
      rintro rfl; rw [sub_self] at hdet; simp [det3Vec] at hdet
    have h03 : v₀ ≠ v₃ := by
      rintro rfl; rw [sub_self] at hdet; simp [det3Vec] at hdet
    have h12 : v₁ ≠ v₂ := by
      rintro rfl
      have h0 : det3Vec (W.pos v₁ - W.pos v₀) (W.pos v₁ - W.pos v₀) (W.pos v₃ - W.pos v₀) = 0 := by
        dsimp [det3Vec]; ring
      linarith
    have h13 : v₁ ≠ v₃ := by
      rintro rfl
      have h0 : det3Vec (W.pos v₁ - W.pos v₀) (W.pos v₂ - W.pos v₀) (W.pos v₁ - W.pos v₀) = 0 := by
        dsimp [det3Vec]; ring
      linarith
    have h23 : v₂ ≠ v₃ := by
      rintro rfl
      have h0 : det3Vec (W.pos v₁ - W.pos v₀) (W.pos v₂ - W.pos v₀) (W.pos v₂ - W.pos v₀) = 0 := by
        dsimp [det3Vec]; ring
      linarith
    simp [tetFinset, h01, h02, h03, h12, h13, h23]

  have hTetMap : ∀ {n₁ n₂ : ℕ} (φ : Fin n₁ → Fin n₂)
      (t : Fin n₁ × Fin n₁ × Fin n₁ × Fin n₁),
      tetFinset (rimMapTet φ t) = (tetFinset t).image φ := by
    rintro n₁ n₂ φ ⟨v₀, v₁, v₂, v₃⟩
    ext x
    simp [tetFinset, rimMapTet]

  have hRimSubstInj : ∀ c : Fin W.n, Function.Injective (rimSubst W.n c) := by
    intro c u₁ u₂ hEq
    dsimp only [rimSubst] at hEq
    by_cases h1 : u₁ = c <;> by_cases h2 : u₂ = c
    · rw [h1, h2]
    · simp only [h1, h2, ↓reduceIte] at hEq
      exact absurd hEq.symm (Fin.castSucc_ne_last u₂)
    · simp only [h1, h2, ↓reduceIte] at hEq
      exact absurd hEq (Fin.castSucc_ne_last u₁)
    · simp only [h1, h2, ↓reduceIte] at hEq
      exact Fin.castSucc_injective W.n hEq

  have hImgSubst_notMem : ∀ (s : Finset (Fin W.n)) (c : Fin W.n),
      c ∉ s → s.image (rimSubst W.n c) = s.image Fin.castSucc := by
    intro s c hc
    refine Finset.image_congr ?_
    intro x hx
    have hxc : x ≠ c := fun h => hc (h ▸ hx)
    simp [rimSubst, hxc]

  have hSubCastCast : ∀ (A B : Finset (Fin W.n)),
      A.image Fin.castSucc ⊆ B.image Fin.castSucc ↔ A ⊆ B :=
    fun A B => Finset.image_subset_image_iff (Fin.castSucc_injective W.n)

  have hSubCastSubst : ∀ (A B : Finset (Fin W.n)) (c : Fin W.n),
      A.image Fin.castSucc ⊆ B.image (rimSubst W.n c) ↔ A ⊆ B ∧ c ∉ A := by
    intro A B c
    constructor
    · intro hsub
      refine ⟨fun a ha => ?_, fun hcA => ?_⟩
      · rcases Finset.mem_image.mp (hsub (Finset.mem_image_of_mem _ ha)) with ⟨b, hb, hba⟩
        dsimp only [rimSubst] at hba
        by_cases hbc : b = c
        · simp only [hbc, ↓reduceIte] at hba
          exact absurd hba.symm (Fin.castSucc_ne_last a)
        · simp only [hbc, ↓reduceIte] at hba
          exact (Fin.castSucc_injective W.n hba) ▸ hb
      · rcases Finset.mem_image.mp (hsub (Finset.mem_image_of_mem _ hcA)) with ⟨b, _, hbc_eq⟩
        dsimp only [rimSubst] at hbc_eq
        by_cases hbc : b = c
        · simp only [hbc, ↓reduceIte] at hbc_eq
          exact Fin.castSucc_ne_last c hbc_eq.symm
        · simp only [hbc, ↓reduceIte] at hbc_eq
          exact hbc (Fin.castSucc_injective W.n hbc_eq)
    · rintro ⟨hAB, hcA⟩ x hx
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      have hac : a ≠ c := fun h => hcA (h ▸ ha)
      refine Finset.mem_image.mpr ⟨a, hAB ha, ?_⟩
      simp [rimSubst, hac]

  have hLastNotMemCast : ∀ (B : Finset (Fin W.n)), Fin.last W.n ∉ B.image Fin.castSucc := by
    intro B hm
    rcases Finset.mem_image.mp hm with ⟨b, _, hb⟩
    exact Fin.castSucc_ne_last b hb

  have hLastMemSubst : ∀ (B : Finset (Fin W.n)) (c : Fin W.n),
      Fin.last W.n ∈ B.image (rimSubst W.n c) ↔ c ∈ B := by
    intro B c
    simp only [Finset.mem_image, rimSubst]
    constructor
    · rintro ⟨b, hb, hEq⟩
      by_cases hbc : b = c
      · exact hbc ▸ hb
      · simp only [hbc, ↓reduceIte] at hEq
        exact absurd hEq (Fin.castSucc_ne_last b)
    · intro hc
      exact ⟨c, hc, by simp⟩

  let oldPart : Finset (Fin (W.n + 1)) → Finset (Fin W.n) :=
    fun s' => Finset.univ.filter (fun u : Fin W.n => Fin.castSucc u ∈ s')

  have hOldPart_notMem : ∀ (s' : Finset (Fin (W.n + 1))),
      Fin.last W.n ∉ s' →
      s' = (oldPart s').image Fin.castSucc ∧ (oldPart s').card = s'.card := by
    intro s' hnot
    have hEq : s' = (oldPart s').image Fin.castSucc := by
      ext x
      refine Fin.lastCases ?_ ?_ x
      · simp [hnot, hLastNotMemCast]
      · intro u
        simp [oldPart, (Fin.castSucc_injective W.n).eq_iff]
    refine ⟨hEq, ?_⟩
    conv_rhs => rw [hEq]
    exact (Finset.card_image_of_injective _ (Fin.castSucc_injective W.n)).symm

  have hOldPart_mem : ∀ (s' : Finset (Fin (W.n + 1))),
      Fin.last W.n ∈ s' →
      s' = insert (Fin.last W.n) ((oldPart s').image Fin.castSucc) ∧
      (oldPart s').card + 1 = s'.card := by
    intro s' hmem
    have hEq : s' = insert (Fin.last W.n) ((oldPart s').image Fin.castSucc) := by
      ext x
      refine Fin.lastCases ?_ ?_ x
      · simp [hmem]
      · intro u
        simp [oldPart, Fin.castSucc_ne_last, (Fin.castSucc_injective W.n).eq_iff]
    refine ⟨hEq, ?_⟩
    conv_rhs => rw [hEq]
    rw [Finset.card_insert_of_notMem (hLastNotMemCast _),
      Finset.card_image_of_injective _ (Fin.castSucc_injective W.n)]

  
  
  
  let W' := rimSubdivMan W σ

  have hBdryFaceType1 : ∀ (f : Finset (Fin W.n)), f.card = 3 →
      (W'.isBdryFace (f.image Fin.castSucc) ↔ ¬ (σ ⊆ f) ∧ W.isBdryFace f) := by
    intro f hf_card
    have hf'_card : (f.image Fin.castSucc).card = 3 := by
      rw [Finset.card_image_of_injective _ (Fin.castSucc_injective W.n)]
      exact hf_card
    dsimp only [CombMan3.isBdryFace, W', rimSubdivMan, rimSubdivTets]
    rw [List.filter_flatMap, List.length_flatMap]
    by_cases hσf : σ ⊆ f
    · have hZero : (W.tets.map (fun t =>
          ((if σ ⊆ tetFinset t then
              (σ.sort (· ≤ ·)).map (fun c => rimMapTet (rimSubst W.n c) t)
            else
              [rimMapTet Fin.castSucc t]).filter
            (fun t' => decide (f.image Fin.castSucc ⊆ tetFinset t'))).length)).sum = 0 := by
        refine List.sum_eq_zero ?_
        intro m hm
        rcases List.mem_map.mp hm with ⟨t, _, rfl⟩
        split_ifs with hσt
        · rw [List.filter_map, List.length_map]
          have hEmpty : (σ.sort (· ≤ ·)).filter
              ((fun t' => decide (f.image Fin.castSucc ⊆ tetFinset t')) ∘
                fun c => rimMapTet (rimSubst W.n c) t) = [] := by
            refine List.filter_eq_nil_iff.mpr ?_
            intro c hc
            have hc_σ : c ∈ σ := (Finset.mem_sort (· ≤ ·)).mp hc
            have hc_f : c ∈ f := hσf hc_σ
            simp [Function.comp_apply, hTetMap, hSubCastSubst, hc_f]
          rw [hEmpty]; rfl
        · have hnot_ft : ¬ (f ⊆ tetFinset t) := fun hft => hσt (hσf.trans hft)
          simp [hTetMap, hSubCastCast, hnot_ft]
      rw [hZero]
      simp [hσf]
    · have hMapEq : W.tets.map (fun t =>
          ((if σ ⊆ tetFinset t then
              (σ.sort (· ≤ ·)).map (fun c => rimMapTet (rimSubst W.n c) t)
            else
              [rimMapTet Fin.castSucc t]).filter
            (fun t' => decide (f.image Fin.castSucc ⊆ tetFinset t'))).length) =
          W.tets.map (fun t => if decide (f ⊆ tetFinset t) then 1 else 0) := by
        refine List.map_congr_left ?_
        intro t ht
        by_cases hσt : σ ⊆ tetFinset t
        · simp only [hσt, ↓reduceIte]
          rw [List.filter_map, List.length_map]
          have hFiltCongr : (σ.sort (· ≤ ·)).filter
              ((fun t' => decide (f.image Fin.castSucc ⊆ tetFinset t')) ∘
                fun c => rimMapTet (rimSubst W.n c) t) =
              (σ.sort (· ≤ ·)).filter (fun c => decide (f ⊆ tetFinset t ∧ c ∉ f)) := by
            refine List.filter_congr ?_
            intro c _
            simp [Function.comp_apply, hTetMap, hSubCastSubst]
          rw [hFiltCongr]
          by_cases hft : f ⊆ tetFinset t
          · have hCardDiff : (tetFinset t \ f).card = 1 := by
              have h1 := Finset.card_sdiff_add_card_eq_card hft
              have h4 := hTetCard4 t ht
              omega
            obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hCardDiff
            obtain ⟨z, hz_σ, hz_nf⟩ := Finset.not_subset.mp hσf
            have hz_d : z = d := by
              have hz_sdiff : z ∈ tetFinset t \ f := Finset.mem_sdiff.mpr ⟨hσt hz_σ, hz_nf⟩
              rw [hd_eq, Finset.mem_singleton] at hz_sdiff
              exact hz_sdiff
            subst hz_d
            have hFilterSet : σ.filter (fun c => decide (f ⊆ tetFinset t ∧ c ∉ f) = true) = {z} := by
              ext c
              simp only [Finset.mem_filter, decide_eq_true_eq, hft, true_and, Finset.mem_singleton]
              constructor
              · intro ⟨hc_σ, hc_nf⟩
                have hc_sdiff : c ∈ tetFinset t \ f := Finset.mem_sdiff.mpr ⟨hσt hc_σ, hc_nf⟩
                rwa [hd_eq, Finset.mem_singleton] at hc_sdiff
              · rintro rfl
                exact ⟨hz_σ, hz_nf⟩
            rw [hSortFilterLen, hFilterSet, Finset.card_singleton, decide_eq_true hft]
            rfl
          · have hEmpty : (σ.sort (· ≤ ·)).filter (fun c => decide (f ⊆ tetFinset t ∧ c ∉ f)) = [] := by
              refine List.filter_eq_nil_iff.mpr ?_
              intro c _
              simp [hft]
            rw [hEmpty, decide_eq_false hft]
            rfl
        · simp only [hσt, ↓reduceIte]
          by_cases hft : f ⊆ tetFinset t
          · have hsub' : f.image Fin.castSucc ⊆ tetFinset (rimMapTet Fin.castSucc t) := by
              rw [hTetMap, hSubCastCast]; exact hft
            simp [hsub', hft]
          · have hnsub' : ¬ (f.image Fin.castSucc ⊆ tetFinset (rimMapTet Fin.castSucc t)) := by
              rw [hTetMap, hSubCastCast]; exact hft
            simp [hnsub', hft]
      rw [hMapEq, ← hFilterLenSum W.tets (fun t => decide (f ⊆ tetFinset t))]
      simp [hf'_card, hf_card, hσf]

  have hBdryFaceType2 : ∀ (g : Finset (Fin W.n)), g.card = 2 →
      (W'.isBdryFace (insert (Fin.last W.n) (g.image Fin.castSucc)) ↔
        (σ \ g).card = 1 ∧ W.isBdryFace (σ ∪ g)) := by
    intro g hg_card
    let f' := insert (Fin.last W.n) (g.image Fin.castSucc)
    have hf'_card : f'.card = 3 := by
      dsimp only [f']
      rw [Finset.card_insert_of_notMem (hLastNotMemCast g),
        Finset.card_image_of_injective _ (Fin.castSucc_injective W.n), hg_card]
    have hCountFormula :
        (W'.tets.filter (fun t' => decide (f' ⊆ tetFinset t'))).length =
          (σ \ g).card * (W.tets.filter (fun t => decide (σ ∪ g ⊆ tetFinset t))).length := by
      dsimp only [W', rimSubdivMan, rimSubdivTets]
      rw [List.filter_flatMap, List.length_flatMap]
      have hMapEq : W.tets.map (fun t =>
          ((if σ ⊆ tetFinset t then
              (σ.sort (· ≤ ·)).map (fun c => rimMapTet (rimSubst W.n c) t)
            else
              [rimMapTet Fin.castSucc t]).filter
            (fun t' => decide (f' ⊆ tetFinset t'))).length) =
          W.tets.map (fun t => (σ \ g).card * (if decide (σ ∪ g ⊆ tetFinset t) then 1 else 0)) := by
        refine List.map_congr_left ?_
        intro t _
        by_cases hσt : σ ⊆ tetFinset t
        · simp only [hσt, ↓reduceIte]
          rw [List.filter_map, List.length_map]
          have hFiltCongr : (σ.sort (· ≤ ·)).filter
              ((fun t' => decide (f' ⊆ tetFinset t')) ∘
                fun c => rimMapTet (rimSubst W.n c) t) =
              (σ.sort (· ≤ ·)).filter (fun c => decide (g ⊆ tetFinset t ∧ c ∉ g)) := by
            refine List.filter_congr ?_
            intro c hc
            have hc_t : c ∈ tetFinset t := hσt ((Finset.mem_sort (· ≤ ·)).mp hc)
            simp only [Function.comp_apply, f', hTetMap, Finset.insert_subset_iff,
              hLastMemSubst, hc_t, true_and, hSubCastSubst]
          rw [hFiltCongr]
          have hug_iff : (σ ∪ g ⊆ tetFinset t) ↔ g ⊆ tetFinset t := by
            rw [Finset.union_subset_iff]
            exact ⟨fun h => h.2, fun hg => ⟨hσt, hg⟩⟩
          by_cases hgt : g ⊆ tetFinset t
          · have hug : σ ∪ g ⊆ tetFinset t := hug_iff.mpr hgt
            have hFilterEq : σ.filter (fun c => decide (g ⊆ tetFinset t ∧ c ∉ g) = true) = σ \ g := by
              ext c
              simp [hgt]
            rw [hSortFilterLen, hFilterEq, decide_eq_true hug]
            simp
          · have hnug : ¬ (σ ∪ g ⊆ tetFinset t) := fun h => hgt (hug_iff.mp h)
            have hEmpty : (σ.sort (· ≤ ·)).filter (fun c => decide (g ⊆ tetFinset t ∧ c ∉ g)) = [] := by
              refine List.filter_eq_nil_iff.mpr ?_
              intro c _
              simp [hgt]
            rw [hEmpty, decide_eq_false hnug]
            simp
        · simp only [hσt, ↓reduceIte]
          have hnug : ¬ (σ ∪ g ⊆ tetFinset t) :=
            fun h => hσt ((Finset.subset_union_left).trans h)
          have hnf' : ¬ (f' ⊆ (tetFinset t).image Fin.castSucc) :=
            fun h => hLastNotMemCast (tetFinset t) (h (Finset.mem_insert_self _ _))
          simp [hTetMap, hnf', hnug]
      rw [hMapEq, hSumMapMul, ← hFilterLenSum W.tets (fun t => decide (σ ∪ g ⊆ tetFinset t))]
    have hUnionCard : (σ ∪ g).card = 2 + (σ \ g).card := by
      have hEqU : g ∪ (σ \ g) = σ ∪ g := by
        rw [Finset.union_sdiff_self_eq_union, Finset.union_comm]
      rw [← hEqU, Finset.card_union_of_disjoint Finset.disjoint_sdiff, hg_card]
    dsimp only [CombMan3.isBdryFace]
    change (f'.card = 3 ∧ (W'.tets.filter (fun t' => decide (f' ⊆ tetFinset t'))).length = 1) ↔ _
    rw [hCountFormula, mul_eq_one]
    constructor
    · rintro ⟨_, hc1, hcnt1⟩
      exact ⟨hc1, by omega, hcnt1⟩
    · rintro ⟨hc1, _, hcnt1⟩
      exact ⟨hf'_card, hc1, hcnt1⟩

  
  
  
  change rimEdgeLinkSpec
    (∃ f : Finset (Fin W'.n), W'.isBdryFace f ∧ e ⊆ f)
    ((W'.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e))
  let lk_W' := (W'.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)

  by_cases hLastInE : Fin.last W.n ∈ e
  · 
    
    
    obtain ⟨he_eq_ins, he_old_card⟩ := hOldPart_mem e hLastInE
    have hCardOld1 : (oldPart e).card = 1 := by omega
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hCardOld1
    have he_eq : e = ({Fin.castSucc u, Fin.last W.n} : Finset (Fin (W.n + 1))) := by
      rw [he_eq_ins, hu_eq, Finset.image_singleton, Finset.pair_comm]
    have hApexBdryIff :
        (∃ f' : Finset (Fin W'.n), W'.isBdryFace f' ∧ e ⊆ f') ↔
          ∃ g : Finset (Fin W.n), g.card = 2 ∧ u ∈ g ∧ (σ \ g).card = 1 ∧ W.isBdryFace (σ ∪ g) := by
      constructor
      · rintro ⟨f', hf'_bdry, he_f'⟩
        have hLastF' : Fin.last W.n ∈ f' := he_f' hLastInE
        obtain ⟨hf'_eq, hg_card_add⟩ := hOldPart_mem f' hLastF'
        have hg_card : (oldPart f').card = 2 := by
          have hf'3 : f'.card = 3 := hf'_bdry.1
          omega
        have hu_g : u ∈ oldPart f' := by
          simp only [oldPart, Finset.mem_filter, Finset.mem_univ, true_and]
          refine he_f' ?_
          rw [he_eq]; simp
        rw [hf'_eq] at hf'_bdry
        obtain ⟨hsg1, hBdryUG⟩ := (hBdryFaceType2 (oldPart f') hg_card).mp hf'_bdry
        exact ⟨oldPart f', hg_card, hu_g, hsg1, hBdryUG⟩
      · rintro ⟨g, hg_card, hu_g, hsg1, hBdryUG⟩
        refine ⟨insert (Fin.last W.n) (g.image Fin.castSucc),
          (hBdryFaceType2 g hg_card).mpr ⟨hsg1, hBdryUG⟩, ?_⟩
        rw [he_eq]
        refine Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu_g), ?_⟩
        simp
    let τ : Finset (Fin W.n) := insert u σ
    let L_τ := W.tets.filter (fun t => decide (τ ⊆ tetFinset t))
    have hτ_wit : ∃ t_wit ∈ W.tets, τ ⊆ tetFinset t_wit := by
      rcases he_simp.2 with ⟨t', ht', he_t'⟩
      dsimp only [W', rimSubdivMan, rimSubdivTets] at ht'
      rcases List.mem_flatMap.mp ht' with ⟨t_wit, ht_wit, ht'_in⟩
      split_ifs at ht'_in with hσt
      · rcases List.mem_map.mp ht'_in with ⟨c, _, rfl⟩
        rw [he_eq, hTetMap, Finset.insert_subset_iff, Finset.singleton_subset_iff] at he_t'
        rcases Finset.mem_image.mp he_t'.1 with ⟨z, hz_t, hzu⟩
        dsimp only [rimSubst] at hzu
        by_cases hzc : z = c
        · simp only [hzc, ↓reduceIte] at hzu
          exact absurd hzu.symm (Fin.castSucc_ne_last u)
        · simp only [hzc, ↓reduceIte] at hzu
          have hzu' : z = u := Fin.castSucc_injective W.n hzu
          exact ⟨t_wit, ht_wit, Finset.insert_subset_iff.mpr ⟨hzu' ▸ hz_t, hσt⟩⟩
      · simp only [List.mem_singleton] at ht'_in
        subst ht'_in
        exact absurd (he_t' hLastInE) (by rw [hTetMap]; exact hLastNotMemCast _)
    let l_ne := (σ.sort (· ≤ ·)).filter (fun c => decide (c ≠ u))
    have hApexSubIff : ∀ (t : Fin W.n × Fin W.n × Fin W.n × Fin W.n) (c : Fin W.n),
        σ ⊆ tetFinset t → c ∈ σ →
        (e ⊆ tetFinset (rimMapTet (rimSubst W.n c) t) ↔ u ∈ tetFinset t ∧ c ≠ u) := by
      intro t c hσt hc_σ
      have hc_t : c ∈ tetFinset t := hσt hc_σ
      rw [he_eq, hTetMap, Finset.insert_subset_iff, Finset.singleton_subset_iff,
        hLastMemSubst _ c, and_iff_left hc_t]
      have h1 := hSubCastSubst {u} (tetFinset t) c
      simp only [Finset.image_singleton, Finset.singleton_subset_iff, Finset.mem_singleton] at h1
      rw [h1]
    have hApexDiff : ∀ (t : Fin W.n × Fin W.n × Fin W.n × Fin W.n) (c : Fin W.n),
        c ≠ u →
        tetFinset (rimMapTet (rimSubst W.n c) t) \ e =
          (tetFinset t \ {c, u}).image Fin.castSucc := by
      intro t c hcu
      rw [he_eq, hTetMap]
      ext x
      refine Fin.lastCases ?_ ?_ x
      · simp [hLastNotMemCast]
      · intro z
        simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton,
          Fin.castSucc_ne_last, or_false, (Fin.castSucc_injective W.n).eq_iff, exists_eq_right,
          rimSubst]
        constructor
        · rintro ⟨⟨w, hw_t, hwz⟩, hzu⟩
          by_cases hwc : w = c
          · simp only [hwc, ↓reduceIte] at hwz
            exact absurd hwz (Fin.castSucc_ne_last z).symm
          · simp only [hwc, ↓reduceIte, (Fin.castSucc_injective W.n).eq_iff] at hwz
            subst hwz
            exact ⟨hw_t, not_or.mpr ⟨hwc, hzu⟩⟩
        · rintro ⟨hz_t, hnot⟩
          rcases not_or.mp hnot with ⟨hzc, hzu⟩
          exact ⟨⟨z, hz_t, by simp [hzc]⟩, hzu⟩
    have hLkApexEq : lk_W' = L_τ.flatMap (fun t =>
        l_ne.map (fun c => (tetFinset t \ {c, u}).image Fin.castSucc)) := by
      dsimp only [lk_W', W', rimSubdivMan, rimSubdivTets]
      rw [List.filter_flatMap, List.map_flatMap]
      let rawF : (Fin W.n × Fin W.n × Fin W.n × Fin W.n) → List (Finset (Fin (W.n + 1))) :=
        fun t =>
          ((if σ ⊆ tetFinset t then
              (σ.sort (· ≤ ·)).map (fun c => rimMapTet (rimSubst W.n c) t)
            else
              [rimMapTet Fin.castSucc t]).filter
            (fun t' => decide (e ⊆ tetFinset t'))).map (fun t' => tetFinset t' \ e)
      change W.tets.flatMap rawF = _
      rw [hFlatMapFilter W.tets (fun t => decide (τ ⊆ tetFinset t)) rawF]
      · refine List.flatMap_congr ?_
        intro t ht_L
        have hτt : τ ⊆ tetFinset t := of_decide_eq_true (List.mem_filter.mp ht_L).2
        rcases Finset.insert_subset_iff.mp hτt with ⟨hut, hσt⟩
        dsimp only [rawF]
        simp only [hσt, ↓reduceIte, List.filter_map, List.map_map]
        have hFiltEq : (σ.sort (· ≤ ·)).filter
            ((fun t' => decide (e ⊆ tetFinset t')) ∘ fun c => rimMapTet (rimSubst W.n c) t) = l_ne := by
          refine List.filter_congr ?_
          intro c hc
          have hc_σ : c ∈ σ := (Finset.mem_sort (· ≤ ·)).mp hc
          simp [Function.comp_apply, hApexSubIff t c hσt hc_σ, hut]
        rw [hFiltEq]
        refine List.map_congr_left ?_
        intro c hc_l
        have hcu : c ≠ u := of_decide_eq_true (List.mem_filter.mp hc_l).2
        exact hApexDiff t c hcu
      · intro t _ hdec_false
        have hnτt : ¬ (τ ⊆ tetFinset t) := of_decide_eq_false hdec_false
        dsimp only [rawF]
        split_ifs with hσt
        · have hnut : u ∉ tetFinset t := fun hut => hnτt (Finset.insert_subset_iff.mpr ⟨hut, hσt⟩)
          have hEmpty : ((σ.sort (· ≤ ·)).map (fun c => rimMapTet (rimSubst W.n c) t)).filter
              (fun t' => decide (e ⊆ tetFinset t')) = [] := by
            refine List.filter_eq_nil_iff.mpr ?_
            intro t' ht'
            rcases List.mem_map.mp ht' with ⟨c, hc, rfl⟩
            have hc_σ : c ∈ σ := (Finset.mem_sort (· ≤ ·)).mp hc
            simp [hApexSubIff t c hσt hc_σ, hnut]
          rw [hEmpty]; rfl
        · have hne_cast : ¬ (e ⊆ tetFinset (rimMapTet Fin.castSucc t)) :=
            fun hsub => hLastNotMemCast (tetFinset t) (by rw [← hTetMap]; exact hsub hLastInE)
          simp [hne_cast]

    by_cases hu_σ : u ∈ σ
    · have hτ_eq_σ : τ = σ := Finset.insert_eq_of_mem hu_σ
      rcases hσ_card with hσ2 | hσ3
      · 
        have hDiffCard1 : (σ \ {u}).card = 1 := by
          have h1 := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hu_σ)
          rw [Finset.card_singleton] at h1
          omega
        obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hDiffCard1
        have hb_mem_sdiff : b ∈ σ \ {u} := by rw [hb_eq]; simp
        rcases Finset.mem_sdiff.mp hb_mem_sdiff with ⟨hb_σ, hbu_sing⟩
        have hbu : b ≠ u := Finset.notMem_singleton.mp hbu_sing
        have hσ_pair : ({b, u} : Finset (Fin W.n)) = σ := by
          refine Finset.eq_of_subset_of_card_le
            (Finset.insert_subset_iff.mpr ⟨hb_σ, Finset.singleton_subset_iff.mpr hu_σ⟩) ?_
          rw [Finset.card_pair hbu, hσ2]
        have hl_ne_eq : l_ne = [b] := by
          refine hSortFilterSingleton σ (fun c => decide (c ≠ u)) b ?_
          rw [← hb_eq]
          ext c
          simp
        obtain ⟨t_wit, ht_wit, hτ_sub_wit⟩ := hτ_wit
        rw [hτ_eq_σ] at hτ_sub_wit
        have hσ_simp : W.isSimplexOf σ := ⟨⟨u, hu_σ⟩, t_wit, ht_wit, hτ_sub_wit⟩
        have hSpec_σ : rimEdgeLinkSpec (∃ f : Finset (Fin W.n), W.isBdryFace f ∧ σ ⊆ f)
            ((W.tets.filter (fun t => decide (σ ⊆ tetFinset t))).map (fun t => tetFinset t \ σ)) :=
          hValid.2.2.2.2.2.2.1 σ hσ2 hσ_simp
        have hBdryE : ∃ f' : Finset (Fin W'.n), W'.isBdryFace f' ∧ e ⊆ f' := by
          rw [hApexBdryIff]
          rcases hσ_bdry with ⟨f₀, hf₀_bdry, hσ_f₀⟩
          have hf₀_diff_card : (f₀ \ σ).card = 1 := by
            have h1 := Finset.card_sdiff_add_card_eq_card hσ_f₀
            have hf₀3 : f₀.card = 3 := hf₀_bdry.1
            omega
          obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hf₀_diff_card
          have hv_sdiff : v ∈ f₀ \ σ := by rw [hv_eq]; simp
          rcases Finset.mem_sdiff.mp hv_sdiff with ⟨hv_f₀, hv_nσ⟩
          have huv : u ≠ v := fun h => hv_nσ (h ▸ hu_σ)
          have hbv : b ≠ v := fun h => hv_nσ (h ▸ hb_σ)
          refine ⟨{u, v}, Finset.card_pair huv, by simp, ?_, ?_⟩
          · have hsg_eq : σ \ {u, v} = {b} := by
              rw [← hσ_pair]
              ext x
              simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hnot⟩
                · rfl
                · exact absurd (Or.inl rfl) hnot
              · rintro rfl
                exact ⟨Or.inl rfl, not_or.mpr ⟨hbu, hbv⟩⟩
            rw [hsg_eq, Finset.card_singleton]
          · have hug_eq : σ ∪ {u, v} = f₀ := by
              refine Finset.eq_of_subset_of_card_le ?_ ?_
              · exact Finset.union_subset hσ_f₀
                  (Finset.insert_subset_iff.mpr ⟨ hσ_f₀ hu_σ, Finset.singleton_subset_iff.mpr hv_f₀⟩)
              · have hsub_ubv : ({b, u, v} : Finset (Fin W.n)) ⊆ σ ∪ {u, v} := by
                  rw [← hσ_pair]
                  intro x hx
                  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hx ⊢
                  tauto
                have hcard3 : ({b, u, v} : Finset (Fin W.n)).card = 3 := by
                  simp [hbu, hbv, huv]
                have hle3 := Finset.card_le_card hsub_ubv
                have hf₀3 : f₀.card = 3 := hf₀_bdry.1
                omega
            rwa [hug_eq]
        have hLkEqMap : lk_W' =
            (((W.tets.filter (fun t => decide (σ ⊆ tetFinset t))).map
              (fun t => tetFinset t \ σ)).map (Finset.image Fin.castSucc)) := by
          rw [hLkApexEq]
          dsimp only [L_τ]
          simp only [hτ_eq_σ, hl_ne_eq, hσ_pair, List.map_singleton, List.map_map]
          induction (W.tets.filter (fun t => decide (σ ⊆ tetFinset t))) with
          | nil => rfl
          | cons t ts ih => simp [List.flatMap_cons, ih]
        refine hPermSpec ⟨fun _ => hσ_bdry, fun _ => hBdryE⟩ (List.Perm.of_eq hLkEqMap) ?_
        exact hMapSpec Fin.castSucc _ _ (Fin.castSucc_injective W.n) hSpec_σ

      · 
        rcases hσ_bdry with ⟨f₀, hf₀_bdry, hσ_f₀⟩
        have hσ_eq_f₀ : σ = f₀ :=
          Finset.eq_of_subset_of_card_le hσ_f₀ (by rw [hf₀_bdry.1, hσ3])
        subst hσ_eq_f₀
        have hLτ_len1 : L_τ.length = 1 := by
          dsimp only [L_τ]
          rw [hτ_eq_σ]
          exact hf₀_bdry.2
        obtain ⟨t₀, ht₀_eq⟩ := List.length_eq_one_iff.mp hLτ_len1
        have ht₀_mem_filt : t₀ ∈ L_τ := by rw [ht₀_eq]; simp
        rcases List.mem_filter.mp ht₀_mem_filt with ⟨ht₀_W, hτ_t₀_dec⟩
        have hσ_t₀ : σ ⊆ tetFinset t₀ := by
          have h := of_decide_eq_true hτ_t₀_dec
          rwa [hτ_eq_σ] at h
        have hDiffTet1 : (tetFinset t₀ \ σ).card = 1 := by
          have h1 := Finset.card_sdiff_add_card_eq_card hσ_t₀
          have h4 := hTetCard4 t₀ ht₀_W
          omega
        obtain ⟨d₀, hd₀_eq⟩ := Finset.card_eq_one.mp hDiffTet1
        have hd₀_sdiff : d₀ ∈ tetFinset t₀ \ σ := by rw [hd₀_eq]; simp
        rcases Finset.mem_sdiff.mp hd₀_sdiff with ⟨hd₀_t₀, hd₀_nσ⟩
        have hDiffSig2 : (σ \ {u}).card = 2 := by
          have h1 := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hu_σ)
          rw [Finset.card_singleton] at h1
          omega
        obtain ⟨p, q, hpq, hpq_eq⟩ := Finset.card_eq_two.mp hDiffSig2
        have hp_sdiff : p ∈ σ \ {u} := by rw [hpq_eq]; simp
        have hq_sdiff : q ∈ σ \ {u} := by rw [hpq_eq]; simp
        rcases Finset.mem_sdiff.mp hp_sdiff with ⟨hp_σ, hpu_s⟩
        rcases Finset.mem_sdiff.mp hq_sdiff with ⟨hq_σ, hqu_s⟩
        have hpu : p ≠ u := Finset.notMem_singleton.mp hpu_s
        have hqu : q ≠ u := Finset.notMem_singleton.mp hqu_s
        have hpd : p ≠ d₀ := fun h => hd₀_nσ (h ▸ hp_σ)
        have hqd : q ≠ d₀ := fun h => hd₀_nσ (h ▸ hq_σ)
        have hσ_upq : σ = {u, p, q} := by
          have h1 := Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.mpr hu_σ)
          rw [hpq_eq] at h1
          ext x
          have hx := Finset.ext_iff.mp h1 x
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          tauto
        have hTet_eq : tetFinset t₀ = {d₀, u, p, q} := by
          have h1 := Finset.sdiff_union_of_subset hσ_t₀
          rw [hd₀_eq, hσ_upq] at h1
          ext x
          have hx := Finset.ext_iff.mp h1 x
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          tauto
        have hl_perm : List.Perm l_ne [p, q] := by
          refine hSortFilterPerm2 σ (fun c => decide (c ≠ u)) p q hpq ?_
          rw [← hpq_eq]
          ext c
          simp
        have hSubP : (tetFinset t₀ \ {p, u}).image Fin.castSucc =
            {Fin.castSucc q, Fin.castSucc d₀} := by
          have h1 : tetFinset t₀ \ {p, u} = {q, d₀} := by
            rw [hTet_eq]
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩
              · exact Or.inr rfl
              · exact absurd (Or.inr rfl) hnot
              · exact absurd (Or.inl rfl) hnot
              · exact Or.inl rfl
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inr (Or.inr rfl)), not_or.mpr ⟨Ne.symm hpq, hqu⟩⟩
              · exact ⟨Or.inl rfl, not_or.mpr ⟨Ne.symm hpd, fun h => hd₀_nσ (h ▸ hu_σ)⟩⟩
          rw [h1]
          ext y; simp
        have hSubQ : (tetFinset t₀ \ {q, u}).image Fin.castSucc =
            {Fin.castSucc p, Fin.castSucc d₀} := by
          have h1 : tetFinset t₀ \ {q, u} = {p, d₀} := by
            rw [hTet_eq]
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩
              · exact Or.inr rfl
              · exact absurd (Or.inr rfl) hnot
              · exact Or.inl rfl
              · exact absurd (Or.inl rfl) hnot
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), not_or.mpr ⟨hpq, hpu⟩⟩
              · exact ⟨Or.inl rfl, not_or.mpr ⟨Ne.symm hqd, fun h => hd₀_nσ (h ▸ hu_σ)⟩⟩
          rw [h1]
          ext y; simp
        have hPermLk : List.Perm lk_W'
            [{Fin.castSucc p, Fin.castSucc d₀}, {Fin.castSucc q, Fin.castSucc d₀}] := by
          rw [hLkApexEq, ht₀_eq, List.flatMap_singleton]
          have hmap := hl_perm.map (fun c => (tetFinset t₀ \ {c, u}).image Fin.castSucc)
          simp only [List.map_cons, List.map_nil, hSubP, hSubQ] at hmap
          exact hmap.trans (List.Perm.swap _ _ [])
        have hBdryE : ∃ f' : Finset (Fin W'.n), W'.isBdryFace f' ∧ e ⊆ f' := by
          rw [hApexBdryIff]
          refine ⟨{u, p}, Finset.card_pair (Ne.symm hpu), by simp, ?_, ?_⟩
          · have hsg : σ \ {u, p} = {q} := by
              rw [hσ_upq]
              ext x
              simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl | rfl, hnot⟩
                · exact absurd (Or.inl rfl) hnot
                · exact absurd (Or.inr rfl) hnot
                · rfl
              · rintro rfl
                exact ⟨Or.inr (Or.inr rfl), not_or.mpr ⟨hqu, Ne.symm hpq⟩⟩
            rw [hsg, Finset.card_singleton]
          · have hug : σ ∪ {u, p} = σ :=
              Finset.union_eq_left.mpr
                (Finset.insert_subset_iff.mpr ⟨hu_σ, Finset.singleton_subset_iff.mpr hp_σ⟩)
            rwa [hug]
        exact hPermSpec Iff.rfl hPermLk
          (hPath2Spec _ (Fin.castSucc p) (Fin.castSucc q) (Fin.castSucc d₀)
            (fun h => hpq (Fin.castSucc_injective W.n h))
            (fun h => hpd (Fin.castSucc_injective W.n h))
            (fun h => hqd (Fin.castSucc_injective W.n h))
            hBdryE)

    · 
      have hFilterAll : σ.filter (fun c => decide (c ≠ u) = true) = σ := by
        ext c
        simp only [Finset.mem_filter, decide_eq_true_eq, and_iff_left_iff_imp]
        exact fun hc hcu => hu_σ (hcu ▸ hc)
      rcases hσ_card with hσ2 | hσ3
      · 
        have hτ_card3 : τ.card = 3 := by
          dsimp only [τ]
          rw [Finset.card_insert_of_notMem hu_σ, hσ2]
        obtain ⟨t_wit, ht_wit, hτ_sub_wit⟩ := hτ_wit
        have hτ_simp : W.isSimplexOf τ := ⟨⟨u, Finset.mem_insert_self u σ⟩, t_wit, ht_wit, hτ_sub_wit⟩
        obtain ⟨p, q, hpq, hσ_pq⟩ := Finset.card_eq_two.mp hσ2
        have hup : u ≠ p := fun h => hu_σ (h ▸ by rw [hσ_pq]; simp)
        have huq : u ≠ q := fun h => hu_σ (h ▸ by rw [hσ_pq]; simp)
        have hl_perm : List.Perm l_ne [p, q] :=
          hSortFilterPerm2 σ (fun c => decide (c ≠ u)) p q hpq (hFilterAll.trans hσ_pq)
        have hTetEmitPair : ∀ t ∈ L_τ, ∃ y : Fin W.n,
            y ∉ τ ∧ tetFinset t = insert y τ ∧
            List.Perm (l_ne.map (fun c => (tetFinset t \ {c, u}).image Fin.castSucc))
              [{Fin.castSucc q, Fin.castSucc y}, {Fin.castSucc p, Fin.castSucc y}] := by
          intro t ht_L
          rcases List.mem_filter.mp ht_L with ⟨ht_W, hτt_dec⟩
          have hτt : τ ⊆ tetFinset t := of_decide_eq_true hτt_dec
          have hDiff1 : (tetFinset t \ τ).card = 1 := by
            have h1 := Finset.card_sdiff_add_card_eq_card hτt
            have h4 := hTetCard4 t ht_W
            omega
          obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hDiff1
          have hy_sdiff : y ∈ tetFinset t \ τ := by rw [hy_eq]; simp
          rcases Finset.mem_sdiff.mp hy_sdiff with ⟨hy_t, hy_nτ⟩
          have hTet_ins : tetFinset t = insert y τ := by
            have h1 := Finset.sdiff_union_of_subset hτt
            rw [hy_eq] at h1
            ext z
            have hz := Finset.ext_iff.mp h1 z
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
            tauto
          have hyp : y ≠ p := fun h => hy_nτ (h ▸ Finset.mem_insert_of_mem (by rw [hσ_pq]; simp))
          have hyq : y ≠ q := fun h => hy_nτ (h ▸ Finset.mem_insert_of_mem (by rw [hσ_pq]; simp))
          have hyu : y ≠ u := fun h => hy_nτ (h ▸ Finset.mem_insert_self u σ)
          have hSubP : (tetFinset t \ {p, u}).image Fin.castSucc =
              {Fin.castSucc q, Fin.castSucc y} := by
            have h1 : tetFinset t \ {p, u} = {q, y} := by
              rw [hTet_ins]
              dsimp only [τ]
              rw [hσ_pq]
              ext z
              simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩
                · exact Or.inr rfl
                · exact absurd (Or.inr rfl) hnot
                · exact absurd (Or.inl rfl) hnot
                · exact Or.inl rfl
              · rintro (rfl | rfl)
                · exact ⟨Or.inr (Or.inr (Or.inr rfl)), not_or.mpr ⟨Ne.symm hpq, Ne.symm huq⟩⟩
                · exact ⟨Or.inl rfl, not_or.mpr ⟨hyp, hyu⟩⟩
            rw [h1]; ext w; simp
          have hSubQ : (tetFinset t \ {q, u}).image Fin.castSucc =
              {Fin.castSucc p, Fin.castSucc y} := by
            have h1 : tetFinset t \ {q, u} = {p, y} := by
              rw [hTet_ins]
              dsimp only [τ]
              rw [hσ_pq]
              ext z
              simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩
                · exact Or.inr rfl
                · exact absurd (Or.inr rfl) hnot
                · exact Or.inl rfl
                · exact absurd (Or.inl rfl) hnot
              · rintro (rfl | rfl)
                · exact ⟨Or.inr (Or.inr (Or.inl rfl)), not_or.mpr ⟨hpq, Ne.symm hup⟩⟩
                · exact ⟨Or.inl rfl, not_or.mpr ⟨hyq, hyu⟩⟩
            rw [h1]; ext w; simp
          refine ⟨y, hy_nτ, hTet_ins, ?_⟩
          have hmap := hl_perm.map (fun c => (tetFinset t \ {c, u}).image Fin.castSucc)
          simpa only [List.map_cons, List.map_nil, hSubP, hSubQ] using hmap
        have hC6_τ : L_τ.length = 1 ∨ L_τ.length = 2 :=
          hValid.2.2.2.2.2.1 τ hτ_card3 hτ_simp
        rcases hC6_τ with hLen1 | hLen2
        · 
          obtain ⟨t₁, ht₁_eq⟩ := List.length_eq_one_iff.mp hLen1
          have ht₁_mem : t₁ ∈ L_τ := by rw [ht₁_eq]; simp
          obtain ⟨y₁, hy₁_nτ, _, hPerm₁⟩ := hTetEmitPair t₁ ht₁_mem
          have hpy₁ : p ≠ y₁ := fun h => hy₁_nτ (h ▸ Finset.mem_insert_of_mem (by rw [hσ_pq]; simp))
          have hqy₁ : q ≠ y₁ := fun h => hy₁_nτ (h ▸ Finset.mem_insert_of_mem (by rw [hσ_pq]; simp))
          have hPermLk : List.Perm lk_W'
              [{Fin.castSucc p, Fin.castSucc y₁}, {Fin.castSucc q, Fin.castSucc y₁}] := by
            rw [hLkApexEq, ht₁_eq, List.flatMap_singleton]
            exact hPerm₁.trans (List.Perm.swap _ _ [])
          have hBdryE : ∃ f' : Finset (Fin W'.n), W'.isBdryFace f' ∧ e ⊆ f' := by
            rw [hApexBdryIff]
            refine ⟨{u, p}, Finset.card_pair hup, by simp, ?_, ?_⟩
            · have hsg : σ \ {u, p} = {q} := by
                rw [hσ_pq]
                ext z
                simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | rfl, hnot⟩
                  · exact absurd (Or.inr rfl) hnot
                  · rfl
                · rintro rfl
                  exact ⟨Or.inr rfl, not_or.mpr ⟨Ne.symm huq, Ne.symm hpq⟩⟩
              rw [hsg, Finset.card_singleton]
            · have hug : σ ∪ {u, p} = τ := by
                dsimp only [τ]; rw [hσ_pq]
                ext z; simp; tauto
              rw [hug]
              exact ⟨hτ_card3, hLen1⟩
          exact hPermSpec Iff.rfl hPermLk
            (hPath2Spec _ (Fin.castSucc p) (Fin.castSucc q) (Fin.castSucc y₁)
              (fun h => hpq (Fin.castSucc_injective W.n h))
              (fun h => hpy₁ (Fin.castSucc_injective W.n h))
              (fun h => hqy₁ (Fin.castSucc_injective W.n h))
              hBdryE)

        · 
          obtain ⟨t₁, t₂, ht₁₂_eq⟩ := List.length_eq_two.mp hLen2
          have hNodupLτ : L_τ.Nodup := hTetsNodup.filter _
          rw [ht₁₂_eq] at hNodupLτ
          have ht₁₂_ne : t₁ ≠ t₂ := by
            rcases List.nodup_cons.mp hNodupLτ with ⟨hnot, _⟩
            exact fun h => hnot (h ▸ List.mem_cons_self)
          have ht₁_mem : t₁ ∈ L_τ := by rw [ht₁₂_eq]; simp
          have ht₂_mem : t₂ ∈ L_τ := by rw [ht₁₂_eq]; simp
          obtain ⟨y₁, hy₁_nτ, hTet₁, hPerm₁⟩ := hTetEmitPair t₁ ht₁_mem
          obtain ⟨y₂, hy₂_nτ, hTet₂, hPerm₂⟩ := hTetEmitPair t₂ ht₂_mem
          have hy₁₂ : y₁ ≠ y₂ := by
            intro hEq
            have ht₁_W : t₁ ∈ W.tets := (List.mem_filter.mp ht₁_mem).1
            have ht₂_W : t₂ ∈ W.tets := (List.mem_filter.mp ht₂_mem).1
            refine ht₁₂_ne (hTetInj ht₁_W ht₂_W ?_)
            rw [hTet₁, hTet₂, hEq]
          have hpy₁ : p ≠ y₁ := fun h => hy₁_nτ (h ▸ Finset.mem_insert_of_mem (by rw [hσ_pq]; simp))
          have hqy₁ : q ≠ y₁ := fun h => hy₁_nτ (h ▸ Finset.mem_insert_of_mem (by rw [hσ_pq]; simp))
          have hpy₂ : p ≠ y₂ := fun h => hy₂_nτ (h ▸ Finset.mem_insert_of_mem (by rw [hσ_pq]; simp))
          have hqy₂ : q ≠ y₂ := fun h => hy₂_nτ (h ▸ Finset.mem_insert_of_mem (by rw [hσ_pq]; simp))
          have hPermLk : List.Perm lk_W'
              [{Fin.castSucc p, Fin.castSucc y₁}, {Fin.castSucc q, Fin.castSucc y₁},
               {Fin.castSucc p, Fin.castSucc y₂}, {Fin.castSucc q, Fin.castSucc y₂}] := by
            rw [hLkApexEq, ht₁₂_eq, List.flatMap_cons, List.flatMap_singleton]
            exact (hPerm₁.trans (List.Perm.swap _ _ [])).append
              (hPerm₂.trans (List.Perm.swap _ _ []))
          have hNotBdryE : ¬ ∃ f' : Finset (Fin W'.n), W'.isBdryFace f' ∧ e ⊆ f' := by
            rw [hApexBdryIff]
            rintro ⟨g, _, hu_g, _, hug_card3, hug_cnt1⟩
            have hτ_sub_ug : τ ⊆ σ ∪ g :=
              Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ hu_g, Finset.subset_union_left⟩
            have hτ_eq_ug : τ = σ ∪ g :=
              Finset.eq_of_subset_of_card_le hτ_sub_ug (by omega)
            rw [← hτ_eq_ug] at hug_cnt1
            change L_τ.length = 1 at hug_cnt1
            omega
          exact hPermSpec Iff.rfl hPermLk
            (hCycle4Spec _ (Fin.castSucc p) (Fin.castSucc q) (Fin.castSucc y₁) (Fin.castSucc y₂)
              (fun h => hpq (Fin.castSucc_injective W.n h))
              (fun h => hpy₁ (Fin.castSucc_injective W.n h))
              (fun h => hpy₂ (Fin.castSucc_injective W.n h))
              (fun h => hqy₁ (Fin.castSucc_injective W.n h))
              (fun h => hqy₂ (Fin.castSucc_injective W.n h))
              (fun h => hy₁₂ (Fin.castSucc_injective W.n h))
              hNotBdryE)

      · 
        have hτ_card4 : τ.card = 4 := by
          dsimp only [τ]
          rw [Finset.card_insert_of_notMem hu_σ, hσ3]
        obtain ⟨t_wit, ht_wit, hτ_sub_wit⟩ := hτ_wit
        have hTetWitEq : tetFinset t_wit = τ :=
          (Finset.eq_of_subset_of_card_le hτ_sub_wit (by rw [hTetCard4 t_wit ht_wit, hτ_card4])).symm
        have hLτ_eq : L_τ = [t_wit] := by
          have hNod : L_τ.Nodup := hTetsNodup.filter _
          have hMem : t_wit ∈ L_τ := List.mem_filter.mpr ⟨ht_wit, decide_eq_true hτ_sub_wit⟩
          have hAll : ∀ t ∈ L_τ, t = t_wit := by
            intro t ht_L
            rcases List.mem_filter.mp ht_L with ⟨ht_W, hτt_dec⟩
            have hτt : τ ⊆ tetFinset t := of_decide_eq_true hτt_dec
            have hEqT : tetFinset t = τ :=
              (Finset.eq_of_subset_of_card_le hτt (by rw [hTetCard4 t ht_W, hτ_card4])).symm
            exact hTetInj ht_W ht_wit (hEqT.trans hTetWitEq.symm)
          have htf : L_τ.toFinset = ({t_wit} : Finset _) := by
            ext t
            simp only [List.mem_toFinset, Finset.mem_singleton]
            exact ⟨fun h => hAll t h, fun h => h ▸ hMem⟩
          have hlen1 : L_τ.length = 1 := by
            rw [← List.toFinset_card_of_nodup hNod, htf, Finset.card_singleton]
          obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen1
          have hx_eq : x = t_wit := hAll x (by rw [hx]; simp)
          rw [hx, hx_eq]
        obtain ⟨p, q, r, hpq, hpr, hqr, hσ_pqr⟩ := Finset.card_eq_three.mp hσ3
        have hup : u ≠ p := fun h => hu_σ (h ▸ by rw [hσ_pqr]; simp)
        have huq : u ≠ q := fun h => hu_σ (h ▸ by rw [hσ_pqr]; simp)
        have hur : u ≠ r := fun h => hu_σ (h ▸ by rw [hσ_pqr]; simp)
        have hl_perm : List.Perm l_ne [p, q, r] :=
          hSortFilterPerm3 σ (fun c => decide (c ≠ u)) p q r hpq hpr hqr (hFilterAll.trans hσ_pqr)
        have hSubP : (tetFinset t_wit \ {p, u}).image Fin.castSucc =
            {Fin.castSucc q, Fin.castSucc r} := by
          have h1 : tetFinset t_wit \ {p, u} = {q, r} := by
            rw [hTetWitEq]; dsimp only [τ]; rw [hσ_pqr]
            ext z
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩
              · exact absurd (Or.inr rfl) hnot
              · exact absurd (Or.inl rfl) hnot
              · exact Or.inl rfl
              · exact Or.inr rfl
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), not_or.mpr ⟨Ne.symm hpq, Ne.symm huq⟩⟩
              · exact ⟨Or.inr (Or.inr (Or.inr rfl)), not_or.mpr ⟨Ne.symm hpr, Ne.symm hur⟩⟩
          rw [h1]; ext w; simp
        have hSubQ : (tetFinset t_wit \ {q, u}).image Fin.castSucc =
            {Fin.castSucc p, Fin.castSucc r} := by
          have h1 : tetFinset t_wit \ {q, u} = {p, r} := by
            rw [hTetWitEq]; dsimp only [τ]; rw [hσ_pqr]
            ext z
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩
              · exact absurd (Or.inr rfl) hnot
              · exact Or.inl rfl
              · exact absurd (Or.inl rfl) hnot
              · exact Or.inr rfl
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inl rfl), not_or.mpr ⟨hpq, Ne.symm hup⟩⟩
              · exact ⟨Or.inr (Or.inr (Or.inr rfl)), not_or.mpr ⟨Ne.symm hqr, Ne.symm hur⟩⟩
          rw [h1]; ext w; simp
        have hSubR : (tetFinset t_wit \ {r, u}).image Fin.castSucc =
            {Fin.castSucc p, Fin.castSucc q} := by
          have h1 : tetFinset t_wit \ {r, u} = {p, q} := by
            rw [hTetWitEq]; dsimp only [τ]; rw [hσ_pqr]
            ext z
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩
              · exact absurd (Or.inr rfl) hnot
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact absurd (Or.inl rfl) hnot
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inl rfl), not_or.mpr ⟨hpr, Ne.symm hup⟩⟩
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), not_or.mpr ⟨hqr, Ne.symm huq⟩⟩
          rw [h1]; ext w; simp
        have hPermLk : List.Perm lk_W'
            [{Fin.castSucc p, Fin.castSucc q}, {Fin.castSucc q, Fin.castSucc r},
             {Fin.castSucc p, Fin.castSucc r}] := by
          rw [hLkApexEq, hLτ_eq, List.flatMap_singleton]
          have hmap := hl_perm.map (fun c => (tetFinset t_wit \ {c, u}).image Fin.castSucc)
          simp only [List.map_cons, List.map_nil, hSubP, hSubQ, hSubR] at hmap
          refine hmap.trans ?_
          exact (List.Perm.cons _ (List.Perm.swap _ _ [])).trans (List.Perm.swap _ _ _)
        have hNotBdryE : ¬ ∃ f' : Finset (Fin W'.n), W'.isBdryFace f' ∧ e ⊆ f' := by
          rw [hApexBdryIff]
          rintro ⟨g, _, hu_g, _, hug_card3, _⟩
          have hτ_sub_ug : τ ⊆ σ ∪ g :=
            Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ hu_g, Finset.subset_union_left⟩
          have hle := Finset.card_le_card hτ_sub_ug
          omega
        exact hPermSpec Iff.rfl hPermLk
          (hCycle3Spec _ (Fin.castSucc p) (Fin.castSucc q) (Fin.castSucc r)
            (fun h => hpq (Fin.castSucc_injective W.n h))
            (fun h => hpr (Fin.castSucc_injective W.n h))
            (fun h => hqr (Fin.castSucc_injective W.n h))
            hNotBdryE)

  · 
    
    
    obtain ⟨he_eq, he₀_card⟩ := hOldPart_notMem e hLastInE
    let e₀ : Finset (Fin W.n) := oldPart e
    change e = e₀.image Fin.castSucc at he_eq
    change e₀.card = e.card at he₀_card
    rw [he_card] at he₀_card

    have he₀_wit_and_notsub : (∃ t_wit ∈ W.tets, e₀ ⊆ tetFinset t_wit) ∧ ¬ (σ ⊆ e₀) := by
      rcases he_simp.2 with ⟨t', ht', he_t'⟩
      rw [he_eq] at he_t'
      dsimp only [W', rimSubdivMan, rimSubdivTets] at ht'
      rcases List.mem_flatMap.mp ht' with ⟨t_wit, ht_wit, ht'_in⟩
      split_ifs at ht'_in with hσt
      · rcases List.mem_map.mp ht'_in with ⟨c, hc, rfl⟩
        have hc_σ : c ∈ σ := (Finset.mem_sort (· ≤ ·)).mp hc
        rw [hTetMap, hSubCastSubst] at he_t'
        exact ⟨⟨t_wit, ht_wit, he_t'.1⟩, fun hsub => he_t'.2 (hsub hc_σ)⟩
      · simp only [List.mem_singleton] at ht'_in
        subst ht'_in
        rw [hTetMap, hSubCastCast] at he_t'
        exact ⟨⟨t_wit, ht_wit, he_t'⟩, fun hsub => hσt (hsub.trans he_t')⟩
    obtain ⟨⟨t_wit, ht_wit, he₀_sub_wit⟩, hnσ_e₀⟩ := he₀_wit_and_notsub
    have he₀_ne : e₀.Nonempty := Finset.card_pos.mp (by omega)
    have he₀_simp : W.isSimplexOf e₀ := ⟨he₀_ne, t_wit, ht_wit, he₀_sub_wit⟩
    have hSpec_W : rimEdgeLinkSpec (∃ f : Finset (Fin W.n), W.isBdryFace f ∧ e₀ ⊆ f)
        ((W.tets.filter (fun t => decide (e₀ ⊆ tetFinset t))).map (fun t => tetFinset t \ e₀)) :=
      hValid.2.2.2.2.2.2.1 e₀ he₀_card he₀_simp
    have hSdiffPos : 1 ≤ (σ \ e₀).card := by
      obtain ⟨z, hz_σ, hz_ne₀⟩ := Finset.not_subset.mp hnσ_e₀
      exact Finset.card_pos.mpr ⟨z, Finset.mem_sdiff.mpr ⟨hz_σ, hz_ne₀⟩⟩

    let L_e0 := W.tets.filter (fun t => decide (e₀ ⊆ tetFinset t))
    let lk_W := L_e0.map (fun t => tetFinset t \ e₀)
    have hNodup_lkW : lk_W.Nodup := by
      refine (hTetsNodup.filter _).map_on ?_
      intro t₁ ht₁ t₂ ht₂ hEqDiff
      have he₁ : e₀ ⊆ tetFinset t₁ := of_decide_eq_true (List.mem_filter.mp ht₁).2
      have he₂ : e₀ ⊆ tetFinset t₂ := of_decide_eq_true (List.mem_filter.mp ht₂).2
      have hTetEq : tetFinset t₁ = tetFinset t₂ := by
        rw [← Finset.sdiff_union_of_subset he₁, ← Finset.sdiff_union_of_subset he₂, hEqDiff]
      exact hTetInj (List.mem_filter.mp ht₁).1 (List.mem_filter.mp ht₂).1 hTetEq

    have hBdryIff :
        (∃ f' : Finset (Fin W'.n), W'.isBdryFace f' ∧ e ⊆ f') ↔
          (∃ f : Finset (Fin W.n), W.isBdryFace f ∧ e₀ ⊆ f) := by
      constructor
      · rintro ⟨f', hf'_bdry, he_f'⟩
        by_cases hLastF' : Fin.last W.n ∈ f'
        · obtain ⟨hf'_eq, hg_card_add⟩ := hOldPart_mem f' hLastF'
          have hg_card : (oldPart f').card = 2 := by
            have hf'3 : f'.card = 3 := hf'_bdry.1
            omega
          rw [hf'_eq] at hf'_bdry he_f'
          obtain ⟨_, hBdryUG⟩ := (hBdryFaceType2 (oldPart f') hg_card).mp hf'_bdry
          refine ⟨σ ∪ oldPart f', hBdryUG, fun x hx => Finset.mem_union_right _ ?_⟩
          have hx' : Fin.castSucc x ∈ insert (Fin.last W.n) ((oldPart f').image Fin.castSucc) :=
            he_f' (by rw [he_eq]; exact Finset.mem_image_of_mem _ hx)
          rcases Finset.mem_insert.mp hx' with hlast | hx_img
          · exact absurd hlast (Fin.castSucc_ne_last x)
          · rcases Finset.mem_image.mp hx_img with ⟨y, hy, hyx⟩
            exact (Fin.castSucc_injective W.n hyx) ▸ hy
        · obtain ⟨hf'_eq, hf_card⟩ := hOldPart_notMem f' hLastF'
          rw [hf'_bdry.1] at hf_card
          rw [hf'_eq] at hf'_bdry he_f'
          rw [he_eq, hSubCastCast] at he_f'
          exact ⟨oldPart f', ((hBdryFaceType1 (oldPart f') hf_card).mp hf'_bdry).2, he_f'⟩
      · rintro ⟨f, hf_bdry, he₀_f⟩
        by_cases hσf : σ ⊆ f
        · have hSubDiff : σ \ e₀ ⊆ f \ e₀ := Finset.sdiff_subset_sdiff hσf Finset.Subset.rfl
          have hf_diff1 : (f \ e₀).card = 1 := by
            have h1 := Finset.card_sdiff_add_card_eq_card he₀_f
            have hf3 : f.card = 3 := hf_bdry.1
            omega
          have hse_le : (σ \ e₀).card ≤ 1 := by
            have hle := Finset.card_le_card hSubDiff
            omega
          have hse_eq1 : (σ \ e₀).card = 1 := by omega
          have hug_eq_f : σ ∪ e₀ = f := by
            refine Finset.eq_of_subset_of_card_le (Finset.union_subset hσf he₀_f) ?_
            have hEqU : e₀ ∪ (σ \ e₀) = σ ∪ e₀ := by
              rw [Finset.union_sdiff_self_eq_union, Finset.union_comm]
            have hCardU : (σ ∪ e₀).card = 3 := by
              rw [← hEqU, Finset.card_union_of_disjoint Finset.disjoint_sdiff, he₀_card, hse_eq1]
            rw [hCardU, hf_bdry.1]
          refine ⟨insert (Fin.last W.n) (e₀.image Fin.castSucc),
            (hBdryFaceType2 e₀ he₀_card).mpr ⟨hse_eq1, hug_eq_f.symm ▸ hf_bdry⟩, ?_⟩
          rw [he_eq]
          exact Finset.subset_insert _ _
        · refine ⟨f.image Fin.castSucc,
            (hBdryFaceType1 f hf_bdry.1).mpr ⟨hσf, hf_bdry⟩, ?_⟩
          rw [he_eq, hSubCastCast]
          exact he₀_f

    let l_diff := (σ.sort (· ≤ ·)).filter (fun c => decide (c ∉ e₀))
    have hLkOldEq : lk_W' = L_e0.flatMap (fun t =>
        if σ ⊆ tetFinset t then
          l_diff.map (fun c => (tetFinset t \ e₀).image (rimSubst W.n c))
        else
          [(tetFinset t \ e₀).image Fin.castSucc]) := by
      dsimp only [lk_W', W', rimSubdivMan, rimSubdivTets]
      rw [List.filter_flatMap, List.map_flatMap]
      let rawG : (Fin W.n × Fin W.n × Fin W.n × Fin W.n) → List (Finset (Fin (W.n + 1))) :=
        fun t =>
          ((if σ ⊆ tetFinset t then
              (σ.sort (· ≤ ·)).map (fun c => rimMapTet (rimSubst W.n c) t)
            else
              [rimMapTet Fin.castSucc t]).filter
            (fun t' => decide (e ⊆ tetFinset t'))).map (fun t' => tetFinset t' \ e)
      change W.tets.flatMap rawG = _
      rw [hFlatMapFilter W.tets (fun t => decide (e₀ ⊆ tetFinset t)) rawG]
      · refine List.flatMap_congr ?_
        intro t ht_L
        have he₀_t : e₀ ⊆ tetFinset t := of_decide_eq_true (List.mem_filter.mp ht_L).2
        dsimp only [rawG]
        split_ifs with hσt
        · simp only [List.filter_map, List.map_map]
          have hFiltEq : (σ.sort (· ≤ ·)).filter
              ((fun t' => decide (e ⊆ tetFinset t')) ∘ fun c => rimMapTet (rimSubst W.n c) t) =
              l_diff := by
            refine List.filter_congr ?_
            intro c _
            simp [Function.comp_apply, he_eq, hTetMap, hSubCastSubst, he₀_t]
          rw [hFiltEq]
          refine List.map_congr_left ?_
          intro c hc_l
          have hc_ne₀ : c ∉ e₀ := of_decide_eq_true (List.mem_filter.mp hc_l).2
          dsimp only [Function.comp_apply]
          rw [he_eq, hTetMap, ← hImgSubst_notMem e₀ c hc_ne₀,
            ← Finset.image_sdiff _ _ (hRimSubstInj c)]
        · have hFiltSingle : ([rimMapTet Fin.castSucc t]).filter
              (fun t' => decide (e ⊆ tetFinset t')) = [rimMapTet Fin.castSucc t] := by
            rw [List.filter_cons_of_pos, List.filter_nil]
            dsimp only
            rw [he_eq, hTetMap, decide_eq_true_eq, hSubCastCast]
            exact he₀_t
          rw [hFiltSingle, List.map_singleton, he_eq, hTetMap,
            Finset.image_sdiff _ _ (Fin.castSucc_injective W.n)]
      · intro t _ hdec_false
        have hne₀_t : ¬ (e₀ ⊆ tetFinset t) := of_decide_eq_false hdec_false
        dsimp only [rawG]
        split_ifs with hσt
        · have hEmpty : ((σ.sort (· ≤ ·)).map (fun c => rimMapTet (rimSubst W.n c) t)).filter
              (fun t' => decide (e ⊆ tetFinset t')) = [] := by
            refine List.filter_eq_nil_iff.mpr ?_
            intro t' ht'
            rcases List.mem_map.mp ht' with ⟨c, _, rfl⟩
            simp [he_eq, hTetMap, hSubCastSubst, hne₀_t]
          rw [hEmpty]; rfl
        · simp [he_eq, hTetMap, hSubCastCast, hne₀_t]

    by_cases hSdiff1 : (σ \ e₀).card = 1
    · 
      obtain ⟨c₀, hc₀_eq⟩ := Finset.card_eq_one.mp hSdiff1
      have hl_diff_eq : l_diff = [c₀] := by
        refine hSortFilterSingleton σ (fun c => decide (c ∉ e₀)) c₀ ?_
        rw [← hc₀_eq]
        ext c
        simp
      have hLkMapSubst : lk_W' = lk_W.map (Finset.image (rimSubst W.n c₀)) := by
        rw [hLkOldEq]
        dsimp only [lk_W]
        rw [List.map_map]
        have hPointwise : ∀ t ∈ L_e0,
            (if σ ⊆ tetFinset t then
              l_diff.map (fun c => (tetFinset t \ e₀).image (rimSubst W.n c))
            else
              [(tetFinset t \ e₀).image Fin.castSucc]) =
              [(tetFinset t \ e₀).image (rimSubst W.n c₀)] := by
          intro t ht_L
          have he₀_t : e₀ ⊆ tetFinset t := of_decide_eq_true (List.mem_filter.mp ht_L).2
          split_ifs with hσt
          · rw [hl_diff_eq, List.map_singleton]
          · have hc₀_nt : c₀ ∉ tetFinset t := by
              intro hc₀_t
              refine hσt (fun z hz => ?_)
              by_cases hze : z ∈ e₀
              · exact he₀_t hze
              · have hz_sdiff : z ∈ σ \ e₀ := Finset.mem_sdiff.mpr ⟨hz, hze⟩
                rw [hc₀_eq, Finset.mem_singleton] at hz_sdiff
                exact hz_sdiff ▸ hc₀_t
            have hc₀_ns : c₀ ∉ tetFinset t \ e₀ := fun h => hc₀_nt (Finset.mem_sdiff.mp h).1
            rw [hImgSubst_notMem (tetFinset t \ e₀) c₀ hc₀_ns]
        have hCongr := List.flatMap_congr hPointwise
        rw [hCongr]
        induction L_e0 with
        | nil => rfl
        | cons t ts ih => simp [List.flatMap_cons, ih]
      exact hPermSpec hBdryIff (List.Perm.of_eq hLkMapSubst)
        (hMapSpec (rimSubst W.n c₀) _ _ (hRimSubstInj c₀) hSpec_W)

    · 
      have hSdiff2 : 2 ≤ (σ \ e₀).card := by omega
      by_cases hExSub : ∃ t₀ ∈ L_e0, σ ⊆ tetFinset t₀
      · 
        obtain ⟨t₀, ht₀_L, hσ_t₀⟩ := hExSub
        rcases List.mem_filter.mp ht₀_L with ⟨ht₀_W, he₀_t₀_dec⟩
        have he₀_t₀ : e₀ ⊆ tetFinset t₀ := of_decide_eq_true he₀_t₀_dec
        have hCardUnion : (σ ∪ e₀).card = 2 + (σ \ e₀).card := by
          have hEqU : e₀ ∪ (σ \ e₀) = σ ∪ e₀ := by
            rw [Finset.union_sdiff_self_eq_union, Finset.union_comm]
          rw [← hEqU, Finset.card_union_of_disjoint Finset.disjoint_sdiff, he₀_card]
        have hUnionSub : σ ∪ e₀ ⊆ tetFinset t₀ := Finset.union_subset hσ_t₀ he₀_t₀
        have hUnionLe4 : (σ ∪ e₀).card ≤ 4 := by
          have hle := Finset.card_le_card hUnionSub
          rw [hTetCard4 t₀ ht₀_W] at hle
          exact hle
        have hSdiffEq2 : (σ \ e₀).card = 2 := by omega
        obtain ⟨p, q, hpq, hpq_eq⟩ := Finset.card_eq_two.mp hSdiffEq2
        have hTet0Diff : tetFinset t₀ \ e₀ = {p, q} := by
          have hTet0Eq : σ ∪ e₀ = tetFinset t₀ :=
            Finset.eq_of_subset_of_card_le hUnionSub (by rw [hTetCard4 t₀ ht₀_W]; omega)
          rw [← hTet0Eq, ← hpq_eq]
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_union]
          tauto
        have hpq_mem_lkW : ({p, q} : Finset (Fin W.n)) ∈ lk_W := by
          dsimp only [lk_W]
          rw [← hTet0Diff]
          exact List.mem_map_of_mem ht₀_L
        have hl_perm : List.Perm l_diff [p, q] := by
          refine hSortFilterPerm2 σ (fun c => decide (c ∉ e₀)) p q hpq ?_
          rw [← hpq_eq]
          ext c
          simp
        let bisectStep : Finset (Fin W.n) → List (Finset (Fin (W.n + 1))) := fun s =>
          if s = ({p, q} : Finset (Fin W.n)) then
            [({Fin.castSucc p, Fin.last W.n} : Finset (Fin (W.n + 1))),
             ({Fin.last W.n, Fin.castSucc q} : Finset (Fin (W.n + 1)))]
          else
            [s.image Fin.castSucc]
        have hPermBisect : List.Perm lk_W' (lk_W.flatMap bisectStep) := by
          rw [hLkOldEq]
          dsimp only [lk_W]
          rw [List.flatMap_map]
          refine hPermFlatMap L_e0 _ _ ?_
          intro t ht_L
          rcases List.mem_filter.mp ht_L with ⟨ht_W, he₀_t_dec⟩
          have he₀_t : e₀ ⊆ tetFinset t := of_decide_eq_true he₀_t_dec
          have hs_card2 : (tetFinset t \ e₀).card = 2 := by
            have h1 := Finset.card_sdiff_add_card_eq_card he₀_t
            have h4 := hTetCard4 t ht_W
            omega
          have hSubIffEq : (σ ⊆ tetFinset t) ↔ tetFinset t \ e₀ = {p, q} := by
            constructor
            · intro hσt
              have hsub_pq : {p, q} ⊆ tetFinset t \ e₀ := by
                rw [← hpq_eq]
                exact Finset.sdiff_subset_sdiff hσt Finset.Subset.rfl
              exact (Finset.eq_of_subset_of_card_le hsub_pq (by rw [hs_card2, Finset.card_pair hpq])).symm
            · intro hs_eq z hz_σ
              by_cases hze : z ∈ e₀
              · exact he₀_t hze
              · have hz_pq : z ∈ ({p, q} : Finset (Fin W.n)) := by
                  rw [← hpq_eq]; exact Finset.mem_sdiff.mpr ⟨hz_σ, hze⟩
                rw [← hs_eq] at hz_pq
                exact (Finset.mem_sdiff.mp hz_pq).1
          dsimp only [bisectStep]
          by_cases hs_pq : tetFinset t \ e₀ = {p, q}
          · have hσt : σ ⊆ tetFinset t := hSubIffEq.mpr hs_pq
            simp only [hσt, hs_pq, ↓reduceIte]
            have hmap := hl_perm.map (fun c => ({p, q} : Finset (Fin W.n)).image (rimSubst W.n c))
            have hImgP : ({p, q} : Finset (Fin W.n)).image (rimSubst W.n p) =
                {Fin.last W.n, Fin.castSucc q} := by
              ext w
              simp [rimSubst, Ne.symm hpq]
            have hImgQ : ({p, q} : Finset (Fin W.n)).image (rimSubst W.n q) =
                {Fin.castSucc p, Fin.last W.n} := by
              ext w
              simp [rimSubst, hpq]
            simp only [List.map_cons, List.map_nil, hImgP, hImgQ] at hmap
            exact hmap.trans (List.Perm.swap _ _ [])
          · have hnσt : ¬ (σ ⊆ tetFinset t) := fun h => hs_pq (hSubIffEq.mp h)
            simp only [hnσt, hs_pq, ↓reduceIte]
            exact List.Perm.refl _
        exact hPermSpec hBdryIff hPermBisect
          (hBisectSpec _ lk_W p q hpq hNodup_lkW hpq_mem_lkW hSpec_W)

      · 
        have hLkMapCast : lk_W' = lk_W.map (Finset.image Fin.castSucc) := by
          rw [hLkOldEq]
          dsimp only [lk_W]
          rw [List.map_map]
          have hPointwise : ∀ t ∈ L_e0,
              (if σ ⊆ tetFinset t then
                l_diff.map (fun c => (tetFinset t \ e₀).image (rimSubst W.n c))
              else
                [(tetFinset t \ e₀).image Fin.castSucc]) =
                [(tetFinset t \ e₀).image Fin.castSucc] := by
            intro t ht_L
            have hnσt : ¬ (σ ⊆ tetFinset t) := fun hσt => hExSub ⟨t, ht_L, hσt⟩
            simp [hnσt]
          rw [List.flatMap_congr hPointwise]
          induction L_e0 with
          | nil => rfl
          | cons t ts ih => simp [List.flatMap_cons, ih]
        exact hPermSpec hBdryIff (List.Perm.of_eq hLkMapCast)
          (hMapSpec Fin.castSucc _ _ (Fin.castSucc_injective W.n) hSpec_W)


theorem rim_subdiv_preserves_3d_vertex_links : ∀ (M : Set R3) (W : CombMan3) (σ : Finset (Fin W.n)),
      IsValidCombMan3 M W →
      (σ.card = 2 ∨ σ.card = 3) →
      (∃ f₀ : Finset (Fin W.n), W.isBdryFace f₀ ∧ σ ⊆ f₀) →
      ∀ v : Fin (rimSubdivMan W σ).n,
        let lkTris := ((rimSubdivMan W σ).tets.filter (fun t => decide (v ∈ tetFinset t))).map
          (fun t => tetFinset t \ {v})
        let lkEdgesSet := (Finset.univ : Finset (Finset (Fin (rimSubdivMan W σ).n))).filter
          (fun s => s.card = 2 ∧ ∃ f ∈ lkTris, s ⊆ f)
        let lkVerts := Finset.univ.filter (fun u => ∃ f ∈ lkTris, u ∈ f)
        IsSimpleGraphConn lkVerts lkTris ∧
        ((∃ f : Finset (Fin (rimSubdivMan W σ).n), (rimSubdivMan W σ).isBdryFace f ∧ v ∈ f) →
          (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 1) ∧
        ((¬ ∃ f : Finset (Fin (rimSubdivMan W σ).n), (rimSubdivMan W σ).isBdryFace f ∧ v ∈ f) →
          (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 2) :=
by
  intro M W σ hValid hCard hBdry
  let W' : CombMan3 := rimSubdivMan W σ

  
  have hDet0a : ∀ v w : R3, det3Vec 0 v w = 0 := fun _ _ => by unfold det3Vec; simp
  have hDet0b : ∀ u w : R3, det3Vec u 0 w = 0 := fun _ _ => by unfold det3Vec; simp
  have hDet0c : ∀ u v : R3, det3Vec u v 0 = 0 := fun _ _ => by unfold det3Vec; simp
  have hDetEq12 : ∀ u w : R3, det3Vec u u w = 0 := fun _ _ => by unfold det3Vec; ring
  have hDetEq13 : ∀ u v : R3, det3Vec u v u = 0 := fun _ _ => by unfold det3Vec; ring
  have hDetEq23 : ∀ u v : R3, det3Vec u v v = 0 := fun _ _ => by unfold det3Vec; ring

  have hTetCard4 : ∀ t ∈ W.tets, (tetFinset t).card = 4 := by
    rintro ⟨v₀, v₁, v₂, v₃⟩ ht
    have hdet : 0 < det3Vec (W.pos v₁ - W.pos v₀) (W.pos v₂ - W.pos v₀) (W.pos v₃ - W.pos v₀) :=
      hValid.2.2.2.1 (v₀, v₁, v₂, v₃) ht
    have hv01 : v₀ ≠ v₁ := by
      intro h; subst h; rw [sub_self, hDet0a] at hdet; exact lt_irrefl 0 hdet
    have hv02 : v₀ ≠ v₂ := by
      intro h; subst h; rw [sub_self, hDet0b] at hdet; exact lt_irrefl 0 hdet
    have hv03 : v₀ ≠ v₃ := by
      intro h; subst h; rw [sub_self, hDet0c] at hdet; exact lt_irrefl 0 hdet
    have hv12 : v₁ ≠ v₂ := by
      intro h; subst h; rw [hDetEq12] at hdet; exact lt_irrefl 0 hdet
    have hv13 : v₁ ≠ v₃ := by
      intro h; subst h; rw [hDetEq13] at hdet; exact lt_irrefl 0 hdet
    have hv23 : v₂ ≠ v₃ := by
      intro h; subst h; rw [hDetEq23] at hdet; exact lt_irrefl 0 hdet
    change ({v₀, v₁, v₂, v₃} : Finset (Fin W.n)).card = 4
    rw [Finset.card_insert_of_notMem (by simp [hv01, hv02, hv03]),
        Finset.card_insert_of_notMem (by simp [hv12, hv13]),
        Finset.card_insert_of_notMem (by simp [hv23]),
        Finset.card_singleton]

  have hTetsNodup : W.tets.Nodup := List.Nodup.of_map tetFinset hValid.2.1

  have hSubstInj : ∀ c : Fin W.n, Function.Injective (rimSubst W.n c) := by
    intro c x y hxy
    dsimp only [rimSubst] at hxy
    split_ifs at hxy with hxc hyc
    · exact hxc.trans hyc.symm
    · exact absurd hxy.symm (Fin.castSucc_ne_last y)
    · exact absurd hxy (Fin.castSucc_ne_last x)
    · exact Fin.castSucc_injective W.n hxy

  have hTetMap : ∀ {m : ℕ} (φ : Fin W.n → Fin m) (t : Fin W.n × Fin W.n × Fin W.n × Fin W.n),
      tetFinset (rimMapTet φ t) = (tetFinset t).image φ := by
    intro m φ ⟨a, b, c, d⟩
    ext x
    simp [tetFinset, rimMapTet]

  have hImgSdiffSingleton : ∀ {α β : Type} [DecidableEq α] [DecidableEq β] (φ : α → β),
      Function.Injective φ →
      ∀ (s : Finset α) (x : α), (s.image φ) \ {φ x} = (s \ {x}).image φ := by
    intro α β _ _ φ hφ s x
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hne⟩
      exact ⟨a, ⟨ha, fun hax => hne (congrArg φ hax)⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hax⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, fun hEq => hax (hφ hEq)⟩

  have hInsertSdiffSelf : ∀ {α : Type} [DecidableEq α] (a : α) (s : Finset α),
      a ∉ s → (insert a s) \ {a} = s := by
    intro α _ a s ha
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | hxs, hne⟩
      · exact absurd rfl hne
      · exact hxs
    · intro hxs
      exact ⟨Or.inr hxs, fun hxa => ha (hxa ▸ hxs)⟩

  have hNotLastInCastImg : ∀ s : Finset (Fin W.n), Fin.last W.n ∉ s.image Fin.castSucc := by
    intro s
    simp only [Finset.mem_image, not_exists, not_and]
    intro x _
    exact Fin.castSucc_ne_last x

  have hImgSubstMem : ∀ (c : Fin W.n) (s : Finset (Fin W.n)), c ∈ s →
      s.image (rimSubst W.n c) = insert (Fin.last W.n) ((s \ {c}).image Fin.castSucc) := by
    intro c s hc
    ext y
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxc : x = c
      · subst hxc; left; simp [rimSubst]
      · right; exact ⟨x, ⟨hx, hxc⟩, by simp [rimSubst, hxc]⟩
    · rintro (rfl | ⟨x, ⟨hx, hxc⟩, rfl⟩)
      · exact ⟨c, hc, by simp [rimSubst]⟩
      · exact ⟨x, hx, by simp [rimSubst, hxc]⟩

  have hImgSubstNotMem : ∀ (c : Fin W.n) (s : Finset (Fin W.n)), c ∉ s →
      s.image (rimSubst W.n c) = s.image Fin.castSucc := by
    intro c s hc
    ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxc : x ≠ c := fun h => hc (h ▸ hx)
      exact ⟨x, hx, by simp [rimSubst, hxc]⟩
    · rintro ⟨x, hx, rfl⟩
      have hxc : x ≠ c := fun h => hc (h ▸ hx)
      exact ⟨x, hx, by simp [rimSubst, hxc]⟩

  have hNodupFilterEq : ∀ {α : Type} [DecidableEq α] (l : List α) (a : α),
      l.Nodup → a ∈ l → l.filter (fun x => decide (x = a)) = [a] := by
    intro α _ l a
    induction l with
    | nil => intro _ ha; nomatch ha
    | cons x xs ih =>
      intro hnd ha
      rcases List.nodup_cons.mp hnd with ⟨hx_not, hxs_nd⟩
      by_cases hxa : x = a
      · subst hxa
        have hnil : xs.filter (fun y => decide (y = x)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy
          simp [show y ≠ x from fun h => hx_not (h ▸ hy)]
        simp [hnil]
      · have ha_xs : a ∈ xs := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
        simp [hxa, ih hxs_nd ha_xs]

  have hFlatFilterMap : ∀ {α β γ : Type} (L : List α) (emit : α → List β)
      (p : β → Bool) (F : β → γ),
      ((L.flatMap emit).filter p).map F =
        L.flatMap (fun x => ((emit x).filter p).map F) := by
    intro α β γ L emit p F
    induction L with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.filter_append, List.map_append, ih]

  have hFlatMapUnique : ∀ {α β : Type} [DecidableEq α] (L : List α) (t₀ : α)
      (P : α → Prop) [DecidablePred P] (G : α → List β),
      L.Nodup → t₀ ∈ L → (∀ t ∈ L, P t ↔ t = t₀) →
      L.flatMap (fun t => if P t then G t else []) = G t₀ := by
    intro α β _ L t₀ P _ G
    induction L with
    | nil => intro _ ht₀; nomatch ht₀
    | cons x xs ih =>
      intro hnd ht₀ hiff
      rcases List.nodup_cons.mp hnd with ⟨hx_not, hxs_nd⟩
      by_cases hxt : x = t₀
      · subst hxt
        have hPx : P x := (hiff x List.mem_cons_self).mpr rfl
        have htail : xs.flatMap (fun t => if P t then G t else []) = [] := by
          rw [List.flatMap_eq_nil_iff]
          intro y hy
          have hne : y ≠ x := fun h => hx_not (h ▸ hy)
          have hnP : ¬ P y := fun hPy => hne ((hiff y (List.mem_cons_of_mem _ hy)).mp hPy)
          simp [hnP]
        simp [hPx, htail]
      · have hnP : ¬ P x := fun hPx => hxt ((hiff x List.mem_cons_self).mp hPx)
        have ht₀_xs : t₀ ∈ xs := (List.mem_cons.mp ht₀).resolve_left (Ne.symm hxt)
        simp [hnP, ih hxs_nd ht₀_xs (fun t ht => hiff t (List.mem_cons_of_mem _ ht))]

  have hSpokeInj : Function.Injective
      (fun z : Fin W.n => ({Fin.castSucc z, Fin.last W.n} : Finset (Fin (W.n + 1)))) := by
    intro z₁ z₂ hEq
    dsimp only at hEq
    have hmem : Fin.castSucc z₁ ∈ ({Fin.castSucc z₂, Fin.last W.n} : Finset (Fin (W.n + 1))) := by
      rw [← hEq]; simp
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · exact Fin.castSucc_injective W.n h1
    · exact absurd (Finset.mem_singleton.mp h2) (Fin.castSucc_ne_last z₁)

  have hPreCastNotLast : ∀ (f' : Finset (Fin (W.n + 1))), Fin.last W.n ∉ f' →
      f' = (Finset.univ.filter (fun x : Fin W.n => Fin.castSucc x ∈ f')).image Fin.castSucc := by
    intro f' hnot
    ext y
    refine Fin.lastCases ?_ ?_ y
    · simp only [hnot, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, false_iff]
      rintro ⟨x, _, hx⟩
      exact Fin.castSucc_ne_last x hx
    · intro x
      simp [Fin.castSucc_inj]

  have hPreCastMemLast : ∀ (f' : Finset (Fin (W.n + 1))), Fin.last W.n ∈ f' →
      f' = insert (Fin.last W.n)
        ((Finset.univ.filter (fun x : Fin W.n => Fin.castSucc x ∈ f')).image Fin.castSucc) := by
    intro f' hmem
    ext y
    refine Fin.lastCases ?_ ?_ y
    · simp [hmem]
    · intro x
      simp [Fin.castSucc_ne_last x, Fin.castSucc_inj]

  
  have hCountType1Sub : ∀ (f : Finset (Fin W.n)), σ ⊆ f →
      ∀ L : List (Fin W.n × Fin W.n × Fin W.n × Fin W.n),
        ((rimSubdivTets W.n L σ).filter
          (fun t' => decide (f.image Fin.castSucc ⊆ tetFinset t'))).length = 0 := by
    intro f hσf L
    induction L with
    | nil => rfl
    | cons t ts ih =>
      simp only [rimSubdivTets, List.flatMap_cons, List.filter_append, List.length_append]
      have hhead : ((if σ ⊆ tetFinset t then
            (σ.sort (· ≤ ·)).map (fun c => rimMapTet (rimSubst W.n c) t)
          else [rimMapTet Fin.castSucc t]).filter
            (fun t' => decide (f.image Fin.castSucc ⊆ tetFinset t'))).length = 0 := by
        split_ifs with hσt
        · rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro t' ht'
          rcases List.mem_map.mp ht' with ⟨c, hc_sort, rfl⟩
          have hc_σ : c ∈ σ := (Finset.mem_sort (· ≤ ·)).mp hc_sort
          have hc_f : c ∈ f := hσf hc_σ
          simp only [decide_eq_true_eq]
          intro hsub
          rw [hTetMap] at hsub
          have hc_in : Fin.castSucc c ∈ (tetFinset t).image (rimSubst W.n c) :=
            hsub (Finset.mem_image_of_mem _ hc_f)
          rcases Finset.mem_image.mp hc_in with ⟨x, _, hxc⟩
          by_cases hEq : x = c
          · subst hEq; simp only [rimSubst, ↓reduceIte] at hxc
            exact Fin.castSucc_ne_last x hxc.symm
          · simp only [rimSubst, hEq, ↓reduceIte] at hxc
            exact hEq (Fin.castSucc_injective W.n hxc)
        · have hnot_ft : ¬ (f.image Fin.castSucc ⊆ tetFinset (rimMapTet Fin.castSucc t)) := by
            rw [hTetMap]
            intro hsub
            refine hσt (fun x hx => ?_)
            have hx' : Fin.castSucc x ∈ (tetFinset t).image Fin.castSucc :=
              hsub (Finset.mem_image_of_mem _ (hσf hx))
            rcases Finset.mem_image.mp hx' with ⟨y, hy, hyx⟩
            exact (Fin.castSucc_injective W.n hyx) ▸ hy
          simp [hnot_ft]
      change _ + ((rimSubdivTets W.n ts σ).filter _).length = 0
      rw [hhead, ih]

  have hCountType1NotSub : ∀ (f : Finset (Fin W.n)), f.card = 3 → ¬ (σ ⊆ f) →
      ∀ L : List (Fin W.n × Fin W.n × Fin W.n × Fin W.n),
        (∀ t ∈ L, (tetFinset t).card = 4) →
        ((rimSubdivTets W.n L σ).filter
          (fun t' => decide (f.image Fin.castSucc ⊆ tetFinset t'))).length =
          (L.filter (fun t => decide (f ⊆ tetFinset t))).length := by
    intro f hf3 hnot_σf L
    induction L with
    | nil => intros; rfl
    | cons t ts ih =>
      intro hCards
      have ht4 : (tetFinset t).card = 4 := hCards t List.mem_cons_self
      have hrec := ih (fun s hs => hCards s (List.mem_cons_of_mem _ hs))
      simp only [rimSubdivTets, List.flatMap_cons, List.filter_append, List.length_append]
      have hCastSubIff : f.image Fin.castSucc ⊆ tetFinset (rimMapTet Fin.castSucc t) ↔
          f ⊆ tetFinset t := by
        rw [hTetMap]
        constructor
        · intro hsub x hx
          rcases Finset.mem_image.mp (hsub (Finset.mem_image_of_mem _ hx)) with ⟨y, hy, hyx⟩
          exact (Fin.castSucc_injective W.n hyx) ▸ hy
        · exact Finset.image_subset_image
      by_cases hft : f ⊆ tetFinset t
      · have hhead : ((if σ ⊆ tetFinset t then
              (σ.sort (· ≤ ·)).map (fun c => rimMapTet (rimSubst W.n c) t)
            else [rimMapTet Fin.castSucc t]).filter
              (fun t' => decide (f.image Fin.castSucc ⊆ tetFinset t'))).length = 1 := by
          split_ifs with hσt
          · have hsdiff_card : (tetFinset t \ f).card = 1 := by
              have hadd := Finset.card_sdiff_add_card_eq_card hft
              omega
            rcases Finset.card_eq_one.mp hsdiff_card with ⟨d_t, hd_eq⟩
            have hd_in_σ : d_t ∈ σ := by
              by_contra hd_not
              refine hnot_σf (fun x hx => ?_)
              by_contra hxf
              have hx_sd : x ∈ tetFinset t \ f := Finset.mem_sdiff.mpr ⟨hσt hx, hxf⟩
              rw [hd_eq, Finset.mem_singleton] at hx_sd
              exact hd_not (hx_sd ▸ hx)
            have hSubC : ∀ c ∈ σ,
                (f.image Fin.castSucc ⊆ tetFinset (rimMapTet (rimSubst W.n c) t)) ↔ c = d_t := by
              intro c hc_σ
              rw [hTetMap, hImgSubstMem c (tetFinset t) (hσt hc_σ)]
              constructor
              · intro hsub
                have hc_not_f : c ∉ f := by
                  intro hcf
                  have hmem := hsub (Finset.mem_image_of_mem _ hcf)
                  rcases Finset.mem_insert.mp hmem with hlast | hrest
                  · exact Fin.castSucc_ne_last c hlast
                  · rcases Finset.mem_image.mp hrest with ⟨y, hy_sd, hyc⟩
                    have hy_eq : y = c := Fin.castSucc_injective W.n hyc
                    exact (Finset.mem_sdiff.mp hy_sd).2 (Finset.mem_singleton.mpr hy_eq)
                have hc_sd : c ∈ tetFinset t \ f := Finset.mem_sdiff.mpr ⟨hσt hc_σ, hc_not_f⟩
                rwa [hd_eq, Finset.mem_singleton] at hc_sd
              · intro hc_eq
                subst hc_eq
                have hc_not_f : c ∉ f := by
                  have hc_sd : c ∈ tetFinset t \ f := by rw [hd_eq]; simp
                  exact (Finset.mem_sdiff.mp hc_sd).2
                intro y hy
                rcases Finset.mem_image.mp hy with ⟨x, hxf, rfl⟩
                have hxc : x ≠ c := fun h => hc_not_f (h ▸ hxf)
                exact Finset.mem_insert_of_mem
                  (Finset.mem_image_of_mem _
                    (Finset.mem_sdiff.mpr ⟨hft hxf, by simp [hxc]⟩))
            rw [List.filter_map]
            have hCongr : List.filter
                ((fun t' => decide (f.image Fin.castSucc ⊆ tetFinset t')) ∘
                  fun c => rimMapTet (rimSubst W.n c) t) (σ.sort (· ≤ ·)) =
                (σ.sort (· ≤ ·)).filter (fun c => decide (c = d_t)) := by
              refine List.filter_congr ?_
              intro c hc_sort
              have hc_σ : c ∈ σ := (Finset.mem_sort (· ≤ ·)).mp hc_sort
              simp only [Function.comp_apply, decide_eq_decide]
              exact hSubC c hc_σ
            rw [hCongr, hNodupFilterEq (σ.sort (· ≤ ·)) d_t (Finset.sort_nodup _ _)
              ((Finset.mem_sort (· ≤ ·)).mpr hd_in_σ)]
            rfl
          · simp [hCastSubIff.mpr hft]
        change _ + ((rimSubdivTets W.n ts σ).filter _).length = _
        simp [hhead, hft, hrec]
        omega
      · have hhead : ((if σ ⊆ tetFinset t then
              (σ.sort (· ≤ ·)).map (fun c => rimMapTet (rimSubst W.n c) t)
            else [rimMapTet Fin.castSucc t]).filter
              (fun t' => decide (f.image Fin.castSucc ⊆ tetFinset t'))).length = 0 := by
          split_ifs with hσt
          · rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro t' ht'
            rcases List.mem_map.mp ht' with ⟨c, _, rfl⟩
            simp only [decide_eq_true_eq]
            intro hsub
            rw [hTetMap] at hsub
            refine hft (fun x hxf => ?_)
            rcases Finset.mem_image.mp (hsub (Finset.mem_image_of_mem _ hxf)) with ⟨y, hyt, hyx⟩
            by_cases hyc : y = c
            · subst hyc; simp only [rimSubst, ↓reduceIte] at hyx
              exact absurd hyx.symm (Fin.castSucc_ne_last x)
            · simp only [rimSubst, hyc, ↓reduceIte] at hyx
              exact (Fin.castSucc_injective W.n hyx) ▸ hyt
          · simp [mt hCastSubIff.mp hft]
        change _ + ((rimSubdivTets W.n ts σ).filter _).length = _
        simp [hhead, hft, hrec]

  have hCountType2 : ∀ (g : Finset (Fin W.n)),
      let f' : Finset (Fin (W.n + 1)) := insert (Fin.last W.n) (g.image Fin.castSucc)
      ∀ L : List (Fin W.n × Fin W.n × Fin W.n × Fin W.n),
        ((rimSubdivTets W.n L σ).filter (fun t' => decide (f' ⊆ tetFinset t'))).length =
          (σ \ g).card * (L.filter (fun t => decide (σ ∪ g ⊆ tetFinset t))).length := by
    intro g f' L
    induction L with
    | nil => simp [rimSubdivTets]
    | cons t ts ih =>
      simp only [rimSubdivTets, List.flatMap_cons, List.filter_append, List.length_append]
      by_cases hσgt : σ ∪ g ⊆ tetFinset t
      · have hσt : σ ⊆ tetFinset t := (Finset.union_subset_iff.mp hσgt).1
        have hgt : g ⊆ tetFinset t := (Finset.union_subset_iff.mp hσgt).2
        have hhead : ((if σ ⊆ tetFinset t then
              (σ.sort (· ≤ ·)).map (fun c => rimMapTet (rimSubst W.n c) t)
            else [rimMapTet Fin.castSucc t]).filter
              (fun t' => decide (f' ⊆ tetFinset t'))).length = (σ \ g).card := by
          simp only [hσt, ↓reduceIte, List.filter_map]
          have hCongr : List.filter
              ((fun t' => decide (f' ⊆ tetFinset t')) ∘ fun c => rimMapTet (rimSubst W.n c) t)
              (σ.sort (· ≤ ·)) =
              (σ.sort (· ≤ ·)).filter (fun c => decide (c ∉ g)) := by
            refine List.filter_congr ?_
            intro c hc_sort
            have hc_σ : c ∈ σ := (Finset.mem_sort (· ≤ ·)).mp hc_sort
            simp only [Function.comp_apply, decide_eq_decide, f']
            rw [hTetMap, hImgSubstMem c (tetFinset t) (hσt hc_σ)]
            constructor
            · intro hsub hcg
              have hmem := hsub (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hcg))
              rcases Finset.mem_insert.mp hmem with hlast | hrest
              · exact Fin.castSucc_ne_last c hlast
              · rcases Finset.mem_image.mp hrest with ⟨y, hy_sd, hyc⟩
                have hy_eq : y = c := Fin.castSucc_injective W.n hyc
                exact (Finset.mem_sdiff.mp hy_sd).2 (Finset.mem_singleton.mpr hy_eq)
            · intro hc_ng y hy
              rcases Finset.mem_insert.mp hy with rfl | hy_img
              · exact Finset.mem_insert_self _ _
              · rcases Finset.mem_image.mp hy_img with ⟨x, hxg, rfl⟩
                have hxc : x ≠ c := fun h => hc_ng (h ▸ hxg)
                exact Finset.mem_insert_of_mem
                  (Finset.mem_image_of_mem _
                    (Finset.mem_sdiff.mpr ⟨hgt hxg, by simp [hxc]⟩))
          rw [hCongr, List.length_map]
          let lf := (σ.sort (· ≤ ·)).filter (fun c => decide (c ∉ g))
          have hlf_nd : lf.Nodup := (Finset.sort_nodup _ _).filter _
          have hlf_fin : lf.toFinset = σ \ g := by
            ext x
            simp [lf]
          change lf.length = (σ \ g).card
          rw [← List.toFinset_card_of_nodup hlf_nd, hlf_fin]
        change _ + ((rimSubdivTets W.n ts σ).filter _).length = _
        simp only [hhead, ih, List.filter_cons, decide_eq_true hσgt, ↓reduceIte, List.length_cons]
        ring
      · have hhead : ((if σ ⊆ tetFinset t then
              (σ.sort (· ≤ ·)).map (fun c => rimMapTet (rimSubst W.n c) t)
            else [rimMapTet Fin.castSucc t]).filter
              (fun t' => decide (f' ⊆ tetFinset t'))).length = 0 := by
          split_ifs with hσt
          · have hnot_gt : ¬ (g ⊆ tetFinset t) := fun hgt =>
              hσgt (Finset.union_subset hσt hgt)
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro t' ht'
            rcases List.mem_map.mp ht' with ⟨c, hc_sort, rfl⟩
            have hc_σ : c ∈ σ := (Finset.mem_sort (· ≤ ·)).mp hc_sort
            simp only [decide_eq_true_eq, f']
            rw [hTetMap, hImgSubstMem c (tetFinset t) (hσt hc_σ)]
            intro hsub
            refine hnot_gt (fun x hxg => ?_)
            have hmem := hsub (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hxg))
            rcases Finset.mem_insert.mp hmem with hlast | hrest
            · exact absurd hlast (Fin.castSucc_ne_last x)
            · rcases Finset.mem_image.mp hrest with ⟨y, hy_sd, hyx⟩
              exact (Fin.castSucc_injective W.n hyx) ▸ (Finset.mem_sdiff.mp hy_sd).1
          · have hnot_sub : ¬ (f' ⊆ tetFinset (rimMapTet Fin.castSucc t)) := by
              rw [hTetMap]
              intro hsub
              rcases Finset.mem_image.mp (hsub (Finset.mem_insert_self _ _)) with ⟨y, _, hy⟩
              exact Fin.castSucc_ne_last y hy
            simp [hnot_sub]
        change _ + ((rimSubdivTets W.n ts σ).filter _).length = _
        simp [hhead, ih, hσgt]

  have hMulEqOne : ∀ {a b : ℕ}, a * b = 1 ↔ a = 1 ∧ b = 1 := by
    rintro (_ | _ | a) (_ | _ | b) <;> simp [Nat.succ_mul, Nat.mul_succ]
    omega

  have hType1BdryIff : ∀ (f : Finset (Fin W.n)),
      W'.isBdryFace (f.image Fin.castSucc) ↔ ¬ (σ ⊆ f) ∧ W.isBdryFace f := by
    intro f
    simp only [CombMan3.isBdryFace, W', rimSubdivMan,
      Finset.card_image_of_injective f (Fin.castSucc_injective W.n)]
    by_cases hσf : σ ⊆ f
    · simp [hσf, hCountType1Sub f hσf W.tets]
    · constructor
      · rintro ⟨hf3, hlen⟩
        rw [hCountType1NotSub f hf3 hσf W.tets hTetCard4] at hlen
        exact ⟨hσf, hf3, hlen⟩
      · rintro ⟨_, hf3, hlen⟩
        rw [hCountType1NotSub f hf3 hσf W.tets hTetCard4]
        exact ⟨hf3, hlen⟩

  have hType2BdryIff : ∀ (g : Finset (Fin W.n)),
      W'.isBdryFace (insert (Fin.last W.n) (g.image Fin.castSucc)) ↔
        g.card = 2 ∧ W.isBdryFace (σ ∪ g) := by
    intro g
    simp only [CombMan3.isBdryFace, W', rimSubdivMan,
      Finset.card_insert_of_notMem (hNotLastInCastImg g),
      Finset.card_image_of_injective g (Fin.castSucc_injective W.n),
      hCountType2 g W.tets, hMulEqOne]
    have hCardRel : (σ \ g).card + g.card = (σ ∪ g).card := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_union_right (s₁ := σ) (s₂ := g))
      rwa [Finset.union_sdiff_right] at h1
    omega

  have hLastBdry : ∃ f' : Finset (Fin W'.n), W'.isBdryFace f' ∧ Fin.last W.n ∈ f' := by
    rcases hBdry with ⟨f₀, hf₀_bdry, hσ_f₀⟩
    have hσ_ne : σ.Nonempty := Finset.card_pos.mp (by omega)
    rcases hσ_ne with ⟨c₀, hc₀_σ⟩
    have hc₀_f₀ : c₀ ∈ f₀ := hσ_f₀ hc₀_σ
    let g₀ : Finset (Fin W.n) := f₀.erase c₀
    have hg₀_card : g₀.card = 2 := by
      dsimp only [g₀]
      rw [Finset.card_erase_of_mem hc₀_f₀, hf₀_bdry.1]
    have hUnion : σ ∪ g₀ = f₀ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_erase, g₀]
      constructor
      · rintro (hxσ | ⟨_, hxf₀⟩)
        · exact hσ_f₀ hxσ
        · exact hxf₀
      · intro hxf₀
        by_cases hxc : x = c₀
        · left; exact hxc ▸ hc₀_σ
        · right; exact ⟨hxc, hxf₀⟩
    refine ⟨insert (Fin.last W.n) (g₀.image Fin.castSucc), ?_, Finset.mem_insert_self _ _⟩
    rw [hType2BdryIff g₀, hUnion]
    exact ⟨hg₀_card, hf₀_bdry⟩

  have hCastBdryIff : ∀ u : Fin W.n,
      (∃ f' : Finset (Fin W'.n), W'.isBdryFace f' ∧ Fin.castSucc u ∈ f') ↔
      (∃ f : Finset (Fin W.n), W.isBdryFace f ∧ u ∈ f) := by
    intro u
    constructor
    · rintro ⟨f', hf'_bdry, hu_f'⟩
      by_cases hlast : Fin.last W.n ∈ f'
      · let g := Finset.univ.filter (fun x : Fin W.n => Fin.castSucc x ∈ f')
        have hf'_eq : f' = insert (Fin.last W.n) (g.image Fin.castSucc) :=
          hPreCastMemLast f' hlast
        rw [hf'_eq, hType2BdryIff g] at hf'_bdry
        have hu_g : u ∈ g := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, hu_f']
        exact ⟨σ ∪ g, hf'_bdry.2, Finset.mem_union_right σ hu_g⟩
      · let f := Finset.univ.filter (fun x : Fin W.n => Fin.castSucc x ∈ f')
        have hf'_eq : f' = f.image Fin.castSucc := hPreCastNotLast f' hlast
        rw [hf'_eq, hType1BdryIff f] at hf'_bdry
        have hu_f : u ∈ f := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, hu_f']
        exact ⟨f, hf'_bdry.2, hu_f⟩
    · rintro ⟨f, hf_bdry, hu_f⟩
      by_cases hσf : σ ⊆ f
      · have hNotSubU : ¬ (σ ⊆ {u}) := by
          intro hsub
          have hle := Finset.card_le_card hsub
          rw [Finset.card_singleton] at hle
          omega
        rcases Finset.not_subset.mp hNotSubU with ⟨c, hc_σ, hc_nu⟩
        have hcu : c ≠ u := by simp only [Finset.mem_singleton] at hc_nu; exact hc_nu
        have hc_f : c ∈ f := hσf hc_σ
        let g : Finset (Fin W.n) := f.erase c
        have hg_card : g.card = 2 := by
          dsimp only [g]
          rw [Finset.card_erase_of_mem hc_f, hf_bdry.1]
        have hUnion : σ ∪ g = f := by
          ext x
          simp only [Finset.mem_union, Finset.mem_erase, g]
          constructor
          · rintro (hxσ | ⟨_, hxf⟩)
            · exact hσf hxσ
            · exact hxf
          · intro hxf
            by_cases hxc : x = c
            · left; exact hxc ▸ hc_σ
            · right; exact ⟨hxc, hxf⟩
        have hu_g : u ∈ g := Finset.mem_erase.mpr ⟨hcu.symm, hu_f⟩
        refine ⟨insert (Fin.last W.n) (g.image Fin.castSucc), ?_,
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu_g)⟩
        rw [hType2BdryIff g, hUnion]
        exact ⟨hg_card, hf_bdry⟩
      · refine ⟨f.image Fin.castSucc, ?_, Finset.mem_image_of_mem _ hu_f⟩
        rw [hType1BdryIff f]
        exact ⟨hσf, hf_bdry⟩

  
  have hInjLink2Transport : ∀ (φ : Fin W.n → Fin (W.n + 1)),
      Function.Injective φ →
      ∀ (tris₁ : List (Finset (Fin W.n))) (tris₂ : List (Finset (Fin (W.n + 1)))),
        tris₂ = tris₁.map (Finset.image φ) →
        let edges₁ := (Finset.univ : Finset (Finset (Fin W.n))).filter
          (fun s => s.card = 2 ∧ ∃ f ∈ tris₁, s ⊆ f)
        let verts₁ := Finset.univ.filter (fun x : Fin W.n => ∃ f ∈ tris₁, x ∈ f)
        let edges₂ := (Finset.univ : Finset (Finset (Fin (W.n + 1)))).filter
          (fun s => s.card = 2 ∧ ∃ f ∈ tris₂, s ⊆ f)
        let verts₂ := Finset.univ.filter (fun x : Fin (W.n + 1) => ∃ f ∈ tris₂, x ∈ f)
        IsSimpleGraphConn verts₁ tris₁ →
        IsSimpleGraphConn verts₂ tris₂ ∧
        (verts₂.card : ℤ) - (edges₂.card : ℤ) + (tris₂.length : ℤ) =
          (verts₁.card : ℤ) - (edges₁.card : ℤ) + (tris₁.length : ℤ) := by
    intro φ hφ tris₁ tris₂ hTris edges₁ verts₁ edges₂ verts₂ hConn₁
    have hVertsEq : verts₂ = verts₁.image φ := by
      ext y
      simp only [verts₂, verts₁, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, hTris, List.mem_map]
      constructor
      · rintro ⟨_, ⟨f, hf, rfl⟩, hy⟩
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        exact ⟨x, ⟨f, hf, hx⟩, rfl⟩
      · rintro ⟨x, ⟨f, hf, hx⟩, rfl⟩
        exact ⟨f.image φ, ⟨f, hf, rfl⟩, Finset.mem_image_of_mem φ hx⟩
    have hEdgesEq : edges₂ = edges₁.image (Finset.image φ) := by
      ext s₂
      simp only [edges₂, edges₁, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, hTris, List.mem_map]
      constructor
      · rintro ⟨hs₂_card, _, ⟨f₁, hf₁, rfl⟩, hs₂_sub⟩
        let s₁ : Finset (Fin W.n) := f₁.filter (fun x => φ x ∈ s₂)
        have hs₂_eq : s₁.image φ = s₂ := by
          ext y
          simp only [Finset.mem_image, Finset.mem_filter, s₁]
          constructor
          · rintro ⟨x, ⟨_, hy⟩, rfl⟩; exact hy
          · intro hy
            rcases Finset.mem_image.mp (hs₂_sub hy) with ⟨x, hxf, rfl⟩
            exact ⟨x, ⟨hxf, hy⟩, rfl⟩
        have hs₁_card : s₁.card = 2 := by
          have h := Finset.card_image_of_injective s₁ hφ
          rw [hs₂_eq] at h
          exact h.symm.trans hs₂_card
        exact ⟨s₁, ⟨hs₁_card, f₁, hf₁, Finset.filter_subset _ _⟩, hs₂_eq⟩
      · rintro ⟨s₁, ⟨hs₁_card, f₁, hf₁, hs₁_sub⟩, rfl⟩
        exact ⟨(Finset.card_image_of_injective s₁ hφ).trans hs₁_card,
          f₁.image φ, ⟨f₁, hf₁, rfl⟩, Finset.image_subset_image hs₁_sub⟩
    have hMapWalk : ∀ {a b : Fin W.n},
        Relation.ReflTransGen (fun x y => ∃ f ∈ tris₁, x ∈ f ∧ y ∈ f) a b →
        Relation.ReflTransGen (fun x y => ∃ f ∈ tris₂, x ∈ f ∧ y ∈ f) (φ a) (φ b) := by
      intro a b hRel
      induction hRel with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        rcases hstep with ⟨f, hf, hx, hy⟩
        refine Relation.ReflTransGen.tail ih ⟨f.image φ, ?_,
          Finset.mem_image_of_mem φ hx, Finset.mem_image_of_mem φ hy⟩
        rw [hTris]
        exact List.mem_map_of_mem hf
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hVertsEq]; exact hConn₁.1.image φ
    · intro u₂ hu₂ v₂ hv₂
      rw [hVertsEq] at hu₂ hv₂
      rcases Finset.mem_image.mp hu₂ with ⟨u₁, hu₁, rfl⟩
      rcases Finset.mem_image.mp hv₂ with ⟨v₁, hv₁, rfl⟩
      exact hMapWalk (hConn₁.2 u₁ hu₁ v₁ hv₁)
    · rw [hVertsEq, Finset.card_image_of_injective verts₁ hφ,
          hEdgesEq, Finset.card_image_of_injective edges₁ (Finset.image_injective hφ),
          hTris, List.length_map]

  
  have hLastLink :
      let lkTris := (W'.tets.filter (fun t => decide (Fin.last W.n ∈ tetFinset t))).map
        (fun t => tetFinset t \ {Fin.last W.n})
      let lkEdgesSet := (Finset.univ : Finset (Finset (Fin W'.n))).filter
        (fun s => s.card = 2 ∧ ∃ f ∈ lkTris, s ⊆ f)
      let lkVerts := Finset.univ.filter (fun u => ∃ f ∈ lkTris, u ∈ f)
      IsSimpleGraphConn lkVerts lkTris ∧
      (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 1 := by
    intro lkTris lkEdgesSet lkVerts
    have hLkTrisLastEq : lkTris = W.tets.flatMap (fun t =>
        if σ ⊆ tetFinset t then
          (σ.sort (· ≤ ·)).map (fun c => (tetFinset t \ {c}).image Fin.castSucc)
        else []) := by
      dsimp only [lkTris, W', rimSubdivMan, rimSubdivTets]
      rw [hFlatFilterMap]
      refine List.flatMap_congr fun t _ => ?_
      split_ifs with hσt
      · have hAllTrue : List.filter
            (fun t' => decide (Fin.last W.n ∈ tetFinset t'))
            ((σ.sort (· ≤ ·)).map (fun c => rimMapTet (rimSubst W.n c) t)) =
            (σ.sort (· ≤ ·)).map (fun c => rimMapTet (rimSubst W.n c) t) := by
          rw [List.filter_eq_self]
          intro t' ht'
          rcases List.mem_map.mp ht' with ⟨c, hc_sort, rfl⟩
          have hc_t : c ∈ tetFinset t := hσt ((Finset.mem_sort (· ≤ ·)).mp hc_sort)
          rw [hTetMap, hImgSubstMem c (tetFinset t) hc_t]
          simp
        rw [hAllTrue, List.map_map]
        refine List.map_congr_left fun c hc_sort => ?_
        have hc_t : c ∈ tetFinset t := hσt ((Finset.mem_sort (· ≤ ·)).mp hc_sort)
        simp only [Function.comp_apply, hTetMap, hImgSubstMem c (tetFinset t) hc_t]
        exact hInsertSdiffSelf (Fin.last W.n) ((tetFinset t \ {c}).image Fin.castSucc)
          (hNotLastInCastImg _)
      · have hNot : Fin.last W.n ∉ tetFinset (rimMapTet Fin.castSucc t) := by
          rw [hTetMap]
          exact hNotLastInCastImg _
        simp [hNot]

    rcases hCard with hCard2 | hCard3
    · 
      rcases Finset.card_eq_two.mp hCard2 with ⟨a, b, hab, hσ_ab⟩
      rcases hBdry with ⟨f₀, hf₀_bdry, hσ_f₀⟩
      have hf₀_ne : (W.tets.filter (fun t => decide (f₀ ⊆ tetFinset t))) ≠ [] := by
        intro hnil
        have hlen := hf₀_bdry.2
        rw [hnil] at hlen
        contradiction
      rcases List.exists_mem_of_ne_nil _ hf₀_ne with ⟨t₀, ht₀_filt⟩
      rcases List.mem_filter.mp ht₀_filt with ⟨ht₀_mem, hf₀_t₀_dec⟩
      have hσ_t₀ : σ ⊆ tetFinset t₀ := hσ_f₀.trans (of_decide_eq_true hf₀_t₀_dec)
      have hσ_simp : W.isSimplexOf σ :=
        ⟨⟨a, by rw [hσ_ab]; simp⟩, t₀, ht₀_mem, hσ_t₀⟩
      let L_σ := W.tets.filter (fun t => decide (σ ⊆ tetFinset t))
      let E_e := L_σ.map (fun t => tetFinset t \ σ)
      let V_e := Finset.univ.filter (fun x : Fin W.n => ∃ s ∈ E_e, x ∈ s)
      have hC7 := hValid.2.2.2.2.2.2.1 σ hCard2 hσ_simp
      obtain ⟨hConn_e, hBdry_e, _⟩ := hC7
      obtain ⟨hDeg1_card, hDeg12⟩ := hBdry_e ⟨f₀, hf₀_bdry, hσ_f₀⟩

      have hFlatFilterL : ∀ L : List (Fin W.n × Fin W.n × Fin W.n × Fin W.n),
          L.flatMap (fun t => if σ ⊆ tetFinset t then
              (σ.sort (· ≤ ·)).map (fun c => (tetFinset t \ {c}).image Fin.castSucc)
            else []) =
            (L.filter (fun t => decide (σ ⊆ tetFinset t))).flatMap
              (fun t => (σ.sort (· ≤ ·)).map (fun c => (tetFinset t \ {c}).image Fin.castSucc)) := by
        intro L
        induction L with
        | nil => rfl
        | cons t ts ih =>
          by_cases hσt : σ ⊆ tetFinset t
          · simp [hσt, ih]
          · simp [hσt, ih]

      have hLkTrisLen : lkTris.length = 2 * E_e.length := by
        rw [hLkTrisLastEq, hFlatFilterL]
        dsimp only [E_e]
        rw [List.length_map]
        change (L_σ.flatMap _).length = 2 * L_σ.length
        have hAux : ∀ L : List (Fin W.n × Fin W.n × Fin W.n × Fin W.n),
            (L.flatMap (fun t => (σ.sort (· ≤ ·)).map
              (fun c => (tetFinset t \ {c}).image Fin.castSucc))).length = 2 * L.length := by
          intro L
          induction L with
          | nil => rfl
          | cons t ts ih =>
            simp only [List.flatMap_cons, List.length_append, List.length_map,
              Finset.length_sort, hCard2, ih, List.length_cons]
            ring
        exact hAux L_σ

      have hEeProps : ∀ s ∈ E_e, s.card = 2 ∧ s ⊆ V_e ∧ Disjoint s σ := by
        intro s hs
        rcases List.mem_map.mp hs with ⟨t, ht_L, rfl⟩
        rcases List.mem_filter.mp ht_L with ⟨ht_W, hσt_dec⟩
        have hσt : σ ⊆ tetFinset t := of_decide_eq_true hσt_dec
        have hscard : (tetFinset t \ σ).card = 2 := by
          have h1 := Finset.card_sdiff_add_card_eq_card hσt
          have h4 := hTetCard4 t ht_W
          omega
        refine ⟨hscard, ?_, Finset.sdiff_disjoint⟩
        intro x hx
        simp only [V_e, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨tetFinset t \ σ, hs, hx⟩

      have ha_not_Ve : a ∉ V_e := by
        simp only [V_e, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
        intro s hs hxs
        exact Finset.disjoint_right.mp (hEeProps s hs).2.2 (by rw [hσ_ab]; simp) hxs

      have hb_not_Ve : b ∉ V_e := by
        simp only [V_e, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
        intro s hs hxs
        exact Finset.disjoint_right.mp (hEeProps s hs).2.2 (by rw [hσ_ab]; simp) hxs

      have hDisj_σ_Ve : Disjoint σ V_e := by
        rw [hσ_ab, Finset.disjoint_left]
        intro x hx hxv
        rcases Finset.mem_insert.mp hx with rfl | hxb
        · exact ha_not_Ve hxv
        · rw [Finset.mem_singleton] at hxb
          exact hb_not_Ve (hxb ▸ hxv)

      have hEeNodup : E_e.Nodup := by
        have hSub : (L_σ.map tetFinset).Sublist (W.tets.map tetFinset) :=
          (List.filter_sublist).map tetFinset
        have hNdT : (L_σ.map tetFinset).Nodup := hValid.2.1.sublist hSub
        have hEqMap : E_e = (L_σ.map tetFinset).map (fun T => T \ σ) := by
          dsimp only [E_e]
          rw [List.map_map]
          rfl
        rw [hEqMap]
        refine List.Nodup.map_on ?_ hNdT
        intro T₁ hT₁ T₂ hT₂ hEqSd
        rcases List.mem_map.mp hT₁ with ⟨t₁, ht₁, rfl⟩
        rcases List.mem_map.mp hT₂ with ⟨t₂, ht₂, rfl⟩
        have hσ1 : σ ⊆ tetFinset t₁ := of_decide_eq_true (List.mem_filter.mp ht₁).2
        have hσ2 : σ ⊆ tetFinset t₂ := of_decide_eq_true (List.mem_filter.mp ht₂).2
        calc tetFinset t₁ = (tetFinset t₁ \ σ) ∪ σ := (Finset.sdiff_union_of_subset hσ1).symm
          _ = (tetFinset t₂ \ σ) ∪ σ := by rw [hEqSd]
          _ = tetFinset t₂ := Finset.sdiff_union_of_subset hσ2

      have hMemLkTris : ∀ f' : Finset (Fin W'.n),
          f' ∈ lkTris ↔ ∃ s ∈ E_e,
            f' = (insert b s).image Fin.castSucc ∨ f' = (insert a s).image Fin.castSucc := by
        intro f'
        rw [hLkTrisLastEq, hFlatFilterL, List.mem_flatMap]
        constructor
        · rintro ⟨t, ht_L, hf'_map⟩
          have hσt : σ ⊆ tetFinset t := of_decide_eq_true (List.mem_filter.mp ht_L).2
          rcases List.mem_map.mp hf'_map with ⟨c, hc_sort, rfl⟩
          have hc_σ : c ∈ σ := (Finset.mem_sort (· ≤ ·)).mp hc_sort
          rw [hσ_ab] at hc_σ
          have hs_mem : tetFinset t \ σ ∈ E_e := List.mem_map_of_mem ht_L
          rcases Finset.mem_insert.mp hc_σ with rfl | hcb
          · refine ⟨tetFinset t \ σ, hs_mem, Or.inl ?_⟩
            congr 1
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert, hσ_ab]
            constructor
            · rintro ⟨hxt, hxa⟩
              by_cases hxb : x = b
              · exact Or.inl hxb
              · exact Or.inr ⟨hxt, by simp [hxa, hxb]⟩
            · rintro (rfl | ⟨hxt, hxab⟩)
              · exact ⟨hσt (by rw [hσ_ab]; simp), hab.symm⟩
              · exact ⟨hxt, fun hxa => hxab (by simp [hxa])⟩
          · rw [Finset.mem_singleton] at hcb
            subst hcb
            refine ⟨tetFinset t \ σ, hs_mem, Or.inr ?_⟩
            congr 1
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert, hσ_ab]
            constructor
            · rintro ⟨hxt, hxb⟩
              by_cases hxa : x = a
              · exact Or.inl hxa
              · exact Or.inr ⟨hxt, by simp [hxa, hxb]⟩
            · rintro (rfl | ⟨hxt, hxab⟩)
              · exact ⟨hσt (by rw [hσ_ab]; simp), hab⟩
              · exact ⟨hxt, fun hxb => hxab (by simp [hxb])⟩
        · rintro ⟨s, hs_mem, hOr⟩
          rcases List.mem_map.mp hs_mem with ⟨t, ht_L, rfl⟩
          have hσt : σ ⊆ tetFinset t := of_decide_eq_true (List.mem_filter.mp ht_L).2
          refine ⟨t, ht_L, List.mem_map.mpr ?_⟩
          rcases hOr with rfl | rfl
          · refine ⟨a, (Finset.mem_sort (· ≤ ·)).mpr (by rw [hσ_ab]; simp), ?_⟩
            congr 1
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert, hσ_ab]
            constructor
            · rintro ⟨hxt, hxa⟩
              by_cases hxb : x = b
              · exact Or.inl hxb
              · exact Or.inr ⟨hxt, by simp [hxa, hxb]⟩
            · rintro (rfl | ⟨hxt, hxab⟩)
              · exact ⟨hσt (by rw [hσ_ab]; simp), hab.symm⟩
              · exact ⟨hxt, fun hxa => hxab (by simp [hxa])⟩
          · refine ⟨b, (Finset.mem_sort (· ≤ ·)).mpr (by rw [hσ_ab]; simp), ?_⟩
            congr 1
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert, hσ_ab]
            constructor
            · rintro ⟨hxt, hxb⟩
              by_cases hxa : x = a
              · exact Or.inl hxa
              · exact Or.inr ⟨hxt, by simp [hxa, hxb]⟩
            · rintro (rfl | ⟨hxt, hxab⟩)
              · exact ⟨hσt (by rw [hσ_ab]; simp), hab⟩
              · exact ⟨hxt, fun hxb => hxab (by simp [hxb])⟩

      have hs₀_mem : tetFinset t₀ \ σ ∈ E_e :=
        List.mem_map_of_mem (List.mem_filter.mpr ⟨ht₀_mem, decide_eq_true hσ_t₀⟩)

      have hVertsEq : lkVerts = (σ ∪ V_e).image Fin.castSucc := by
        ext y
        simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨f', hf', hy⟩
          rcases (hMemLkTris f').mp hf' with ⟨s, hs_mem, rfl | rfl⟩
          · rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
            refine ⟨x, ?_, rfl⟩
            rcases Finset.mem_insert.mp hx with rfl | hxs
            · exact Finset.mem_union_left _ (by rw [hσ_ab]; simp)
            · exact Finset.mem_union_right _ ((hEeProps s hs_mem).2.1 hxs)
          · rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
            refine ⟨x, ?_, rfl⟩
            rcases Finset.mem_insert.mp hx with rfl | hxs
            · exact Finset.mem_union_left _ (by rw [hσ_ab]; simp)
            · exact Finset.mem_union_right _ ((hEeProps s hs_mem).2.1 hxs)
        · rintro ⟨x, hx_u, rfl⟩
          rcases Finset.mem_union.mp hx_u with hx_σ | hx_Ve
          · rw [hσ_ab] at hx_σ
            rcases Finset.mem_insert.mp hx_σ with hxa | hxb
            · rw [hxa]
              exact ⟨(insert a (tetFinset t₀ \ σ)).image Fin.castSucc,
                (hMemLkTris _).mpr ⟨_, hs₀_mem, Or.inr rfl⟩,
                Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)⟩
            · rw [Finset.mem_singleton.mp hxb]
              exact ⟨(insert b (tetFinset t₀ \ σ)).image Fin.castSucc,
                (hMemLkTris _).mpr ⟨_, hs₀_mem, Or.inl rfl⟩,
                Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)⟩
          · simp only [V_e, Finset.mem_filter, Finset.mem_univ, true_and] at hx_Ve
            rcases hx_Ve with ⟨s, hs_mem, hxs⟩
            exact ⟨(insert a s).image Fin.castSucc,
              (hMemLkTris _).mpr ⟨s, hs_mem, Or.inr rfl⟩,
              Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hxs)⟩

      have hVertsCard : lkVerts.card = 2 + V_e.card := by
        rw [hVertsEq, Finset.card_image_of_injective _ (Fin.castSucc_injective W.n),
          Finset.card_union_of_disjoint hDisj_σ_Ve, hCard2]

      let A₀ : Finset (Finset (Fin W.n)) := E_e.toFinset
      let A_a : Finset (Finset (Fin W.n)) := V_e.image (fun x => ({a, x} : Finset (Fin W.n)))
      let A_b : Finset (Finset (Fin W.n)) := V_e.image (fun x => ({b, x} : Finset (Fin W.n)))

      have hEdgesEq : lkEdgesSet = (A₀ ∪ (A_a ∪ A_b)).image (Finset.image Fin.castSucc) := by
        ext e'
        simp only [lkEdgesSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨he'_card, f', hf', he'_sub⟩
          have hnot_last : Fin.last W.n ∉ e' := by
            intro hl
            rcases (hMemLkTris f').mp hf' with ⟨s, _, rfl | rfl⟩
            · exact hNotLastInCastImg _ (he'_sub hl)
            · exact hNotLastInCastImg _ (he'_sub hl)
          let e := Finset.univ.filter (fun x : Fin W.n => Fin.castSucc x ∈ e')
          have he'_eq : e.image Fin.castSucc = e' := (hPreCastNotLast e' hnot_last).symm
          have he_card : e.card = 2 := by
            have h := Finset.card_image_of_injective e (Fin.castSucc_injective W.n)
            rw [he'_eq] at h
            exact h.symm.trans he'_card
          refine ⟨e, ?_, he'_eq⟩
          rw [← he'_eq] at he'_sub
          rcases (hMemLkTris f').mp hf' with ⟨s, hs_mem, rfl | rfl⟩
          · have he_sub : e ⊆ insert b s := by
              intro x hx
              rcases Finset.mem_image.mp (he'_sub (Finset.mem_image_of_mem _ hx)) with ⟨y, hy, hyx⟩
              exact (Fin.castSucc_injective W.n hyx) ▸ hy
            by_cases hbe : b ∈ e
            · have hsdiff1 : (e \ {b}).card = 1 := by
                have h := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hbe)
                rw [Finset.card_singleton] at h; omega
              rcases Finset.card_eq_one.mp hsdiff1 with ⟨x, hx_eq⟩
              have hxe : x ∈ e \ {b} := by rw [hx_eq]; simp
              have hxb : x ≠ b := by simp only [Finset.mem_sdiff, Finset.mem_singleton] at hxe; exact hxe.2
              have hxs : x ∈ s := by
                rcases Finset.mem_insert.mp (he_sub (Finset.mem_sdiff.mp hxe).1) with rfl | hxs
                · exact absurd rfl hxb
                · exact hxs
              have he_pair : e = {b, x} := by
                ext z
                simp only [Finset.mem_insert, Finset.mem_singleton]
                constructor
                · intro hz
                  by_cases hzb : z = b
                  · exact Or.inl hzb
                  · have hz_sd : z ∈ e \ {b} := Finset.mem_sdiff.mpr ⟨hz, by simp [hzb]⟩
                    rw [hx_eq, Finset.mem_singleton] at hz_sd
                    exact Or.inr hz_sd
                · rintro (rfl | rfl)
                  · exact hbe
                  · exact (Finset.mem_sdiff.mp hxe).1
              refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
              refine Finset.mem_image.mpr ⟨x, (hEeProps s hs_mem).2.1 hxs, he_pair.symm⟩
            · have he_s : e ⊆ s := by
                intro x hx
                rcases Finset.mem_insert.mp (he_sub hx) with rfl | hxs
                · exact absurd hx hbe
                · exact hxs
              have he_eq_s : e = s :=
                Finset.eq_of_subset_of_card_le he_s (by rw [(hEeProps s hs_mem).1, he_card])
              exact Finset.mem_union_left _ (List.mem_toFinset.mpr (he_eq_s ▸ hs_mem))
          · have he_sub : e ⊆ insert a s := by
              intro x hx
              rcases Finset.mem_image.mp (he'_sub (Finset.mem_image_of_mem _ hx)) with ⟨y, hy, hyx⟩
              exact (Fin.castSucc_injective W.n hyx) ▸ hy
            by_cases hae : a ∈ e
            · have hsdiff1 : (e \ {a}).card = 1 := by
                have h := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hae)
                rw [Finset.card_singleton] at h; omega
              rcases Finset.card_eq_one.mp hsdiff1 with ⟨x, hx_eq⟩
              have hxe : x ∈ e \ {a} := by rw [hx_eq]; simp
              have hxa : x ≠ a := by simp only [Finset.mem_sdiff, Finset.mem_singleton] at hxe; exact hxe.2
              have hxs : x ∈ s := by
                rcases Finset.mem_insert.mp (he_sub (Finset.mem_sdiff.mp hxe).1) with rfl | hxs
                · exact absurd rfl hxa
                · exact hxs
              have he_pair : e = {a, x} := by
                ext z
                simp only [Finset.mem_insert, Finset.mem_singleton]
                constructor
                · intro hz
                  by_cases hza : z = a
                  · exact Or.inl hza
                  · have hz_sd : z ∈ e \ {a} := Finset.mem_sdiff.mpr ⟨hz, by simp [hza]⟩
                    rw [hx_eq, Finset.mem_singleton] at hz_sd
                    exact Or.inr hz_sd
                · rintro (rfl | rfl)
                  · exact hae
                  · exact (Finset.mem_sdiff.mp hxe).1
              refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
              refine Finset.mem_image.mpr ⟨x, (hEeProps s hs_mem).2.1 hxs, he_pair.symm⟩
            · have he_s : e ⊆ s := by
                intro x hx
                rcases Finset.mem_insert.mp (he_sub hx) with rfl | hxs
                · exact absurd hx hae
                · exact hxs
              have he_eq_s : e = s :=
                Finset.eq_of_subset_of_card_le he_s (by rw [(hEeProps s hs_mem).1, he_card])
              exact Finset.mem_union_left _ (List.mem_toFinset.mpr (he_eq_s ▸ hs_mem))
        · rintro ⟨e, he_mem, rfl⟩
          rcases Finset.mem_union.mp he_mem with he0 | he_ab
          · have hs_mem : e ∈ E_e := List.mem_toFinset.mp he0
            refine ⟨(Finset.card_image_of_injective e (Fin.castSucc_injective W.n)).trans
              (hEeProps e hs_mem).1,
              (insert a e).image Fin.castSucc,
              (hMemLkTris _).mpr ⟨e, hs_mem, Or.inr rfl⟩,
              Finset.image_subset_image (Finset.subset_insert a e)⟩
          · rcases Finset.mem_union.mp he_ab with hea | heb
            · rcases Finset.mem_image.mp hea with ⟨x, hx_Ve, rfl⟩
              have hax : a ≠ x := fun h => ha_not_Ve (h ▸ hx_Ve)
              simp only [V_e, Finset.mem_filter, Finset.mem_univ, true_and] at hx_Ve
              rcases hx_Ve with ⟨s, hs_mem, hxs⟩
              refine ⟨(Finset.card_image_of_injective _ (Fin.castSucc_injective W.n)).trans
                (Finset.card_pair hax),
                (insert a s).image Fin.castSucc,
                (hMemLkTris _).mpr ⟨s, hs_mem, Or.inr rfl⟩,
                Finset.image_subset_image ?_⟩
              exact Finset.insert_subset_iff.mpr
                ⟨Finset.mem_insert_self a s,
                 Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem hxs)⟩
            · rcases Finset.mem_image.mp heb with ⟨x, hx_Ve, rfl⟩
              have hbx : b ≠ x := fun h => hb_not_Ve (h ▸ hx_Ve)
              simp only [V_e, Finset.mem_filter, Finset.mem_univ, true_and] at hx_Ve
              rcases hx_Ve with ⟨s, hs_mem, hxs⟩
              refine ⟨(Finset.card_image_of_injective _ (Fin.castSucc_injective W.n)).trans
                (Finset.card_pair hbx),
                (insert b s).image Fin.castSucc,
                (hMemLkTris _).mpr ⟨s, hs_mem, Or.inl rfl⟩,
                Finset.image_subset_image ?_⟩
              exact Finset.insert_subset_iff.mpr
                ⟨Finset.mem_insert_self b s,
                 Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem hxs)⟩

      have hDisj_Aa_Ab : Disjoint A_a A_b := by
        rw [Finset.disjoint_left]
        intro e hea heb
        rcases Finset.mem_image.mp hea with ⟨x, hx_Ve, rfl⟩
        rcases Finset.mem_image.mp heb with ⟨y, _, hEq⟩
        have hb_in : b ∈ ({a, x} : Finset (Fin W.n)) := by rw [← hEq]; simp
        rcases Finset.mem_insert.mp hb_in with hba | hbx
        · exact hab hba.symm
        · rw [Finset.mem_singleton] at hbx
          exact hb_not_Ve (hbx ▸ hx_Ve)

      have hDisj_A0_ab : Disjoint A₀ (A_a ∪ A_b) := by
        rw [Finset.disjoint_left]
        intro s hs0 hsab
        have hs_mem : s ∈ E_e := List.mem_toFinset.mp hs0
        have hs_sub : s ⊆ V_e := (hEeProps s hs_mem).2.1
        rcases Finset.mem_union.mp hsab with hea | heb
        · rcases Finset.mem_image.mp hea with ⟨x, _, hEq⟩
          exact ha_not_Ve (hs_sub (by rw [← hEq]; simp))
        · rcases Finset.mem_image.mp heb with ⟨x, _, hEq⟩
          exact hb_not_Ve (hs_sub (by rw [← hEq]; simp))

      have hCard_Aa : A_a.card = V_e.card := by
        refine Finset.card_image_of_injOn ?_
        intro x hx y _ hEq
        dsimp only at hEq
        have hx_mem : x ∈ ({a, y} : Finset (Fin W.n)) := by rw [← hEq]; simp
        rcases Finset.mem_insert.mp hx_mem with hxa | hxy
        · exact absurd (hxa ▸ hx) ha_not_Ve
        · exact Finset.mem_singleton.mp hxy

      have hCard_Ab : A_b.card = V_e.card := by
        refine Finset.card_image_of_injOn ?_
        intro x hx y _ hEq
        dsimp only at hEq
        have hx_mem : x ∈ ({b, y} : Finset (Fin W.n)) := by rw [← hEq]; simp
        rcases Finset.mem_insert.mp hx_mem with hxb | hxy
        · exact absurd (hxb ▸ hx) hb_not_Ve
        · exact Finset.mem_singleton.mp hxy

      have hEdgesCard : lkEdgesSet.card = E_e.length + 2 * V_e.card := by
        rw [hEdgesEq,
          Finset.card_image_of_injective _ (Finset.image_injective (Fin.castSucc_injective W.n)),
          Finset.card_union_of_disjoint hDisj_A0_ab,
          Finset.card_union_of_disjoint hDisj_Aa_Ab,
          List.toFinset_card_of_nodup hEeNodup,
          hCard_Aa, hCard_Ab]
        ring

      
      have hHandshake : ∀ L : List (Finset (Fin W.n)),
          (∀ s ∈ L, s ⊆ V_e ∧ s.card = 2) →
          ∑ x ∈ V_e, (L.filter (fun s => decide (x ∈ s))).length = 2 * L.length := by
        intro L
        induction L with
        | nil => intros; simp
        | cons s ss ih =>
          intro hL
          obtain ⟨hs_sub, hs_card⟩ := hL s List.mem_cons_self
          have hrec := ih (fun t ht => hL t (List.mem_cons_of_mem _ ht))
          have hStep : ∀ x ∈ V_e,
              ((s :: ss).filter (fun t => decide (x ∈ t))).length =
                (if x ∈ s then 1 else 0) + (ss.filter (fun t => decide (x ∈ t))).length := by
            intro x _
            by_cases hxs : x ∈ s <;> simp [hxs, Nat.add_comm]
          rw [Finset.sum_congr rfl hStep, Finset.sum_add_distrib, hrec, Finset.sum_boole]
          have hFiltEq : V_e.filter (fun x => x ∈ s) = s := by
            ext x
            simp only [Finset.mem_filter]
            exact ⟨fun h => h.2, fun h => ⟨hs_sub h, h⟩⟩
          simp only [Nat.cast_id, hFiltEq, hs_card, List.length_cons]
          ring

      let deg : Fin W.n → ℕ := fun x => (E_e.filter (fun s => decide (x ∈ s))).length
      have hSumDeg : ∑ x ∈ V_e, deg x = 2 * E_e.length :=
        hHandshake E_e (fun s hs => ⟨(hEeProps s hs).2.1, (hEeProps s hs).1⟩)
      have hSumSplit := Finset.sum_filter_add_sum_filter_not V_e (fun x => deg x = 1) deg
      have hCardSplit := Finset.card_filter_add_card_filter_not (p := fun x => deg x = 1) (s := V_e)
      have hSum1 : ∑ x ∈ V_e.filter (fun x => deg x = 1), deg x = 2 := by
        have h1 : ∑ x ∈ V_e.filter (fun x => deg x = 1), deg x =
            ∑ _x ∈ V_e.filter (fun x => deg x = 1), 1 :=
          Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2)
        rw [h1, Finset.sum_const_nat (fun _ _ => rfl)]
        dsimp only [deg]
        rw [hDeg1_card]
      have hSum2 : ∑ x ∈ V_e.filter (fun x => ¬ (deg x = 1)), deg x =
          (V_e.filter (fun x => ¬ (deg x = 1))).card * 2 := by
        have h2 : ∑ x ∈ V_e.filter (fun x => ¬ (deg x = 1)), deg x =
            ∑ _x ∈ V_e.filter (fun x => ¬ (deg x = 1)), 2 := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rcases Finset.mem_filter.mp hx with ⟨hx_Ve, hx_not1⟩
          exact (hDeg12 x hx_Ve).resolve_left hx_not1
        rw [h2, Finset.sum_const_nat (fun _ _ => rfl)]
      have hVeEq : V_e.card = E_e.length + 1 := by
        have hd1 : (V_e.filter (fun x => deg x = 1)).card = 2 := hDeg1_card
        rw [hSum1, hSum2, hSumDeg] at hSumSplit
        rw [hd1] at hCardSplit
        omega

      
      have hToA : ∀ w ∈ lkVerts,
          Relation.ReflTransGen (fun x y => ∃ f' ∈ lkTris, x ∈ f' ∧ y ∈ f')
            w (Fin.castSucc a) := by
        intro w hw
        rw [hVertsEq] at hw
        rcases Finset.mem_image.mp hw with ⟨x, hx_u, rfl⟩
        rcases Finset.mem_union.mp hx_u with hx_σ | hx_Ve
        · rw [hσ_ab] at hx_σ
          rcases Finset.mem_insert.mp hx_σ with rfl | hxb
          · exact Relation.ReflTransGen.refl
          · rw [Finset.mem_singleton] at hxb; subst hxb
            rcases hConn_e.1 with ⟨x₀, hx₀_Ve⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₀_Ve
            rcases hx₀_Ve with ⟨s₀, hs₀, hx₀_s⟩
            have hstep1 : ∃ f' ∈ lkTris, Fin.castSucc x ∈ f' ∧ Fin.castSucc x₀ ∈ f' :=
              ⟨(insert x s₀).image Fin.castSucc,
               (hMemLkTris _).mpr ⟨s₀, hs₀, Or.inl rfl⟩,
               Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _),
               Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hx₀_s)⟩
            have hstep2 : ∃ f' ∈ lkTris, Fin.castSucc x₀ ∈ f' ∧ Fin.castSucc a ∈ f' :=
              ⟨(insert a s₀).image Fin.castSucc,
               (hMemLkTris _).mpr ⟨s₀, hs₀, Or.inr rfl⟩,
               Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hx₀_s),
               Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)⟩
            exact (Relation.ReflTransGen.single hstep1).trans (Relation.ReflTransGen.single hstep2)
        · simp only [V_e, Finset.mem_filter, Finset.mem_univ, true_and] at hx_Ve
          rcases hx_Ve with ⟨s, hs_mem, hxs⟩
          exact Relation.ReflTransGen.single
            ⟨(insert a s).image Fin.castSucc,
             (hMemLkTris _).mpr ⟨s, hs_mem, Or.inr rfl⟩,
             Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hxs),
             Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)⟩

      have hSymmWalk : ∀ {p q : Fin W'.n},
          Relation.ReflTransGen (fun x y => ∃ f' ∈ lkTris, x ∈ f' ∧ y ∈ f') p q →
          Relation.ReflTransGen (fun x y => ∃ f' ∈ lkTris, x ∈ f' ∧ y ∈ f') q p := by
        intro p q hRel
        induction hRel with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih =>
          rcases hstep with ⟨f', hf', hx, hy⟩
          exact (Relation.ReflTransGen.single ⟨f', hf', hy, hx⟩).trans ih

      refine ⟨⟨?_, ?_⟩, ?_⟩
      · exact Finset.card_pos.mp (by rw [hVertsCard]; omega)
      · intro u' hu' v' hv'
        exact (hToA u' hu').trans (hSymmWalk (hToA v' hv'))
      · rw [hVertsCard, hEdgesCard, hLkTrisLen, hVeEq]
        omega

    · 
      rcases hBdry with ⟨f₀, hf₀_bdry, hσ_f₀⟩
      have hσ_eq_f₀ : σ = f₀ :=
        Finset.eq_of_subset_of_card_le hσ_f₀ (by rw [hf₀_bdry.1, hCard3])
      have hσ_bdry : W.isBdryFace σ := hσ_eq_f₀.symm ▸ hf₀_bdry
      rcases List.length_eq_one_iff.mp hσ_bdry.2 with ⟨t₀, ht₀_singleton⟩
      have ht₀_filt : t₀ ∈ W.tets.filter (fun t => decide (σ ⊆ tetFinset t)) := by
        rw [ht₀_singleton]; simp
      have ht₀_mem : t₀ ∈ W.tets := (List.mem_filter.mp ht₀_filt).1
      have hσ_t₀ : σ ⊆ tetFinset t₀ := of_decide_eq_true (List.mem_filter.mp ht₀_filt).2
      have hUnique_t₀ : ∀ t ∈ W.tets, σ ⊆ tetFinset t ↔ t = t₀ := by
        intro t ht
        constructor
        · intro hsub
          have hmem : t ∈ W.tets.filter (fun s => decide (σ ⊆ tetFinset s)) :=
            List.mem_filter.mpr ⟨ht, decide_eq_true hsub⟩
          rw [ht₀_singleton, List.mem_singleton] at hmem
          exact hmem
        · rintro rfl; exact hσ_t₀

      have hTrisEq : lkTris =
          (σ.sort (· ≤ ·)).map (fun c => (tetFinset t₀ \ {c}).image Fin.castSucc) := by
        rw [hLkTrisLastEq]
        exact hFlatMapUnique W.tets t₀ (fun t => σ ⊆ tetFinset t)
          (fun t => (σ.sort (· ≤ ·)).map (fun c => (tetFinset t \ {c}).image Fin.castSucc))
          hTetsNodup ht₀_mem hUnique_t₀

      have hTrisLen : lkTris.length = 3 := by
        rw [hTrisEq, List.length_map, Finset.length_sort, hCard3]

      let T₀ := tetFinset t₀
      have hT₀_card : T₀.card = 4 := hTetCard4 t₀ ht₀_mem

      have hMissesC : ∀ s : Finset (Fin W.n), s.card ≤ 2 → ∃ c ∈ σ, c ∉ s := by
        intro s hs
        have hnot : ¬ (σ ⊆ s) := by
          intro hsub
          have hle := Finset.card_le_card hsub
          omega
        exact Finset.not_subset.mp hnot

      have hVertsEq : lkVerts = T₀.image Fin.castSucc := by
        ext y
        simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨f', hf', hy⟩
          rw [hTrisEq, List.mem_map] at hf'
          rcases hf' with ⟨c, _, rfl⟩
          rcases Finset.mem_image.mp hy with ⟨x, hx_sd, rfl⟩
          exact Finset.mem_image.mpr ⟨x, (Finset.mem_sdiff.mp hx_sd).1, rfl⟩
        · intro hy
          rcases Finset.mem_image.mp hy with ⟨x, hx_T, rfl⟩
          obtain ⟨c, hc_σ, hc_nx⟩ := hMissesC {x} (by simp)
          have hcx : x ≠ c := fun h => hc_nx (by simp [h])
          refine ⟨(T₀ \ {c}).image Fin.castSucc, ?_,
            Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hx_T, by simp [hcx]⟩)⟩
          rw [hTrisEq]
          exact List.mem_map.mpr ⟨c, (Finset.mem_sort (· ≤ ·)).mpr hc_σ, rfl⟩

      have hEdgesEq : lkEdgesSet = (T₀.powersetCard 2).image (Finset.image Fin.castSucc) := by
        ext e'
        simp only [lkEdgesSet, Finset.mem_filter, Finset.mem_univ, true_and,
          hTrisEq, List.mem_map, Finset.mem_sort, Finset.mem_image, Finset.mem_powersetCard]
        constructor
        · rintro ⟨he'_card, _, ⟨c, _, rfl⟩, he'_sub⟩
          have hnot_last : Fin.last W.n ∉ e' := fun hl =>
            hNotLastInCastImg _ (he'_sub hl)
          let e := Finset.univ.filter (fun x : Fin W.n => Fin.castSucc x ∈ e')
          have he'_eq : e.image Fin.castSucc = e' := (hPreCastNotLast e' hnot_last).symm
          have he_card : e.card = 2 := by
            have h := Finset.card_image_of_injective e (Fin.castSucc_injective W.n)
            rw [he'_eq] at h
            exact h.symm.trans he'_card
          have he_sub : e ⊆ T₀ := by
            rw [← he'_eq] at he'_sub
            intro x hx
            rcases Finset.mem_image.mp (he'_sub (Finset.mem_image_of_mem _ hx)) with ⟨y, hy_sd, hyx⟩
            exact (Fin.castSucc_injective W.n hyx) ▸ (Finset.mem_sdiff.mp hy_sd).1
          exact ⟨e, ⟨he_sub, he_card⟩, he'_eq⟩
        · rintro ⟨e, ⟨he_sub, he_card⟩, rfl⟩
          obtain ⟨c, hc_σ, hc_ne⟩ := hMissesC e (by omega)
          refine ⟨(Finset.card_image_of_injective e (Fin.castSucc_injective W.n)).trans he_card,
            (T₀ \ {c}).image Fin.castSucc, ⟨c, hc_σ, rfl⟩,
            Finset.image_subset_image ?_⟩
          intro x hxe
          have hxc : x ≠ c := fun h => hc_ne (h ▸ hxe)
          exact Finset.mem_sdiff.mpr ⟨he_sub hxe, by simp [hxc]⟩

      have hVertsCard : lkVerts.card = 4 := by
        rw [hVertsEq, Finset.card_image_of_injective T₀ (Fin.castSucc_injective W.n), hT₀_card]

      have hEdgesCard : lkEdgesSet.card = 6 := by
        rw [hEdgesEq,
          Finset.card_image_of_injective _ (Finset.image_injective (Fin.castSucc_injective W.n)),
          Finset.card_powersetCard, hT₀_card]
        decide

      refine ⟨⟨?_, ?_⟩, ?_⟩
      · exact Finset.card_pos.mp (by rw [hVertsCard]; decide)
      · intro u' hu' v' hv'
        rw [hVertsEq] at hu' hv'
        rcases Finset.mem_image.mp hu' with ⟨x, hx_T, rfl⟩
        rcases Finset.mem_image.mp hv' with ⟨y, hy_T, rfl⟩
        have hpair_le : ({x, y} : Finset (Fin W.n)).card ≤ 2 :=
          le_trans (Finset.card_insert_le x {y}) (by simp)
        obtain ⟨c, hc_σ, hc_nxy⟩ := hMissesC {x, y} hpair_le
        have hxc : x ≠ c := fun h => hc_nxy (by simp [h])
        have hyc : y ≠ c := fun h => hc_nxy (by simp [h])
        refine Relation.ReflTransGen.single
          ⟨(T₀ \ {c}).image Fin.castSucc, ?_,
           Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hx_T, by simp [hxc]⟩),
           Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hy_T, by simp [hyc]⟩)⟩
        rw [hTrisEq]
        exact List.mem_map.mpr ⟨c, (Finset.mem_sort (· ≤ ·)).mpr hc_σ, rfl⟩
      · rw [hVertsCard, hEdgesCard, hTrisLen]
        decide

  
  have hCastLink : ∀ u : Fin W.n,
      let lkTris' := (W'.tets.filter (fun t => decide (Fin.castSucc u ∈ tetFinset t))).map
        (fun t => tetFinset t \ {Fin.castSucc u})
      let lkEdgesSet' := (Finset.univ : Finset (Finset (Fin W'.n))).filter
        (fun s => s.card = 2 ∧ ∃ f ∈ lkTris', s ⊆ f)
      let lkVerts' := Finset.univ.filter (fun x => ∃ f ∈ lkTris', x ∈ f)
      let lkTris_u := (W.tets.filter (fun t => decide (u ∈ tetFinset t))).map
        (fun t => tetFinset t \ {u})
      let lkEdgesSet_u := (Finset.univ : Finset (Finset (Fin W.n))).filter
        (fun s => s.card = 2 ∧ ∃ f ∈ lkTris_u, s ⊆ f)
      let lkVerts_u := Finset.univ.filter (fun x => ∃ f ∈ lkTris_u, x ∈ f)
      IsSimpleGraphConn lkVerts' lkTris' ∧
      (lkVerts'.card : ℤ) - (lkEdgesSet'.card : ℤ) + (lkTris'.length : ℤ) =
        (lkVerts_u.card : ℤ) - (lkEdgesSet_u.card : ℤ) + (lkTris_u.length : ℤ) := by
    intro u lkTris' lkEdgesSet' lkVerts' lkTris_u lkEdgesSet_u lkVerts_u
    have hConn_u : IsSimpleGraphConn lkVerts_u lkTris_u := (hValid.2.2.2.2.2.2.2.1 u).1
    let τ : Finset (Fin W.n) := σ \ {u}
    let h : Finset (Fin W.n) := insert u τ
    let l_τ : List (Fin W.n) := (σ.sort (· ≤ ·)).filter (fun c => decide (c ≠ u))

    have hu_not_τ : u ∉ τ := by simp [τ]
    have hSubIffH : ∀ S : Finset (Fin W.n), u ∈ S → (σ ⊆ S ↔ h ⊆ S) := by
      intro S huS
      constructor
      · intro hσS
        exact Finset.insert_subset_iff.mpr ⟨huS, Finset.sdiff_subset.trans hσS⟩
      · intro hhS x hxσ
        by_cases hxu : x = u
        · exact hxu ▸ huS
        · exact hhS (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hxσ, by simp [hxu]⟩))

    have hl_τ_nd : l_τ.Nodup := (Finset.sort_nodup _ _).filter _
    have hl_τ_mem : ∀ c : Fin W.n, c ∈ l_τ ↔ c ∈ τ := by
      intro c
      simp [l_τ, τ]
    have hl_τ_fin : l_τ.toFinset = τ := by
      ext c; simp [hl_τ_mem]
    have hl_τ_len : l_τ.length = τ.card := by
      rw [← List.toFinset_card_of_nodup hl_τ_nd, hl_τ_fin]

    have hLkTrisCastEq : lkTris' = W.tets.flatMap (fun t =>
        if u ∈ tetFinset t then
          if h ⊆ tetFinset t then
            l_τ.map (fun c => (tetFinset t \ {u}).image (rimSubst W.n c))
          else
            [(tetFinset t \ {u}).image Fin.castSucc]
        else []) := by
      dsimp only [lkTris', W', rimSubdivMan, rimSubdivTets]
      rw [hFlatFilterMap]
      refine List.flatMap_congr fun t _ => ?_
      by_cases hut : u ∈ tetFinset t
      · simp only [hut, ↓reduceIte]
        by_cases hht : h ⊆ tetFinset t
        · have hσt : σ ⊆ tetFinset t := (hSubIffH (tetFinset t) hut).mpr hht
          simp only [hht, hσt, ↓reduceIte, List.filter_map, List.map_map]
          have hFiltEq : List.filter
              ((fun t' => decide (Fin.castSucc u ∈ tetFinset t')) ∘
                fun c => rimMapTet (rimSubst W.n c) t) (σ.sort (· ≤ ·)) = l_τ := by
            refine List.filter_congr fun c hc_sort => ?_
            have hc_t : c ∈ tetFinset t := hσt ((Finset.mem_sort (· ≤ ·)).mp hc_sort)
            simp only [Function.comp_apply, decide_eq_decide, hTetMap,
              hImgSubstMem c (tetFinset t) hc_t]
            constructor
            · intro hmem hcu
              subst hcu
              rcases Finset.mem_insert.mp hmem with hlast | hrest
              · exact Fin.castSucc_ne_last c hlast
              · rcases Finset.mem_image.mp hrest with ⟨y, hy_sd, hyc⟩
                have hy_eq : y = c := Fin.castSucc_injective W.n hyc
                exact (Finset.mem_sdiff.mp hy_sd).2 (Finset.mem_singleton.mpr hy_eq)
            · intro hcu
              exact Finset.mem_insert_of_mem
                (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hut, by simp [hcu.symm]⟩))
          rw [hFiltEq]
          refine List.map_congr_left fun c hc_l => ?_
          have hcu : c ≠ u := by
            have hc_τ := (hl_τ_mem c).mp hc_l
            simp only [τ, Finset.mem_sdiff, Finset.mem_singleton] at hc_τ
            exact hc_τ.2
          have hSubstU : rimSubst W.n c u = Fin.castSucc u := by simp [rimSubst, hcu.symm]
          simp only [Function.comp_apply, hTetMap, ← hSubstU]
          exact hImgSdiffSingleton (rimSubst W.n c) (hSubstInj c) (tetFinset t) u
        · have hnot_σt : ¬ (σ ⊆ tetFinset t) := mt (hSubIffH (tetFinset t) hut).mp hht
          have hCastMem : Fin.castSucc u ∈ tetFinset (rimMapTet Fin.castSucc t) := by
            rw [hTetMap]; exact Finset.mem_image_of_mem _ hut
          simp only [hht, hnot_σt, ↓reduceIte, List.filter_cons, decide_eq_true hCastMem,
            List.filter_nil]
          simp only [List.map_cons, List.map_nil, hTetMap,
            hImgSdiffSingleton Fin.castSucc (Fin.castSucc_injective W.n) (tetFinset t) u]
      · simp only [hut, ↓reduceIte]
        split_ifs with hσt
        · have hnil : List.filter (fun t' => decide (Fin.castSucc u ∈ tetFinset t'))
              ((σ.sort (· ≤ ·)).map (fun c => rimMapTet (rimSubst W.n c) t)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro t' ht'
            rcases List.mem_map.mp ht' with ⟨c, _, rfl⟩
            simp only [decide_eq_true_eq, hTetMap]
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨x, hxt, hxu⟩
            by_cases hxc : x = c
            · subst hxc; simp only [rimSubst, ↓reduceIte] at hxu
              exact Fin.castSucc_ne_last u hxu.symm
            · simp only [rimSubst, hxc, ↓reduceIte] at hxu
              exact hut ((Fin.castSucc_injective W.n hxu) ▸ hxt)
          simp [hnil]
        · have hnot : Fin.castSucc u ∉ tetFinset (rimMapTet Fin.castSucc t) := by
            rw [hTetMap]
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨x, hxt, hxu⟩
            exact hut ((Fin.castSucc_injective W.n hxu) ▸ hxt)
          simp [hnot]

    have hSymmWalk' : ∀ {p' q' : Fin W'.n},
        Relation.ReflTransGen (fun x y => ∃ f' ∈ lkTris', x ∈ f' ∧ y ∈ f') p' q' →
        Relation.ReflTransGen (fun x y => ∃ f' ∈ lkTris', x ∈ f' ∧ y ∈ f') q' p' := by
      intro p' q' hRel
      induction hRel with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        rcases hstep with ⟨f', hf', hx, hy⟩
        exact (Relation.ReflTransGen.single ⟨f', hf', hy, hx⟩).trans ih

    by_cases hh_simp : W.isSimplexOf h
    · have hτ_cases : τ.card = 1 ∨ τ.card = 2 ∨ τ.card = 3 := by
        by_cases huσ : u ∈ σ
        · have h1 := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr huσ)
          rw [Finset.card_singleton] at h1
          change τ.card + 1 = σ.card at h1
          omega
        · have hEq : τ = σ := by
            dsimp only [τ]
            rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem huσ]
          rw [hEq]
          omega

      rcases hτ_cases with hτ1 | hτ2 | hτ3
      · 
        rcases Finset.card_eq_one.mp hτ1 with ⟨d, hd_eq⟩
        have hd_l : d ∈ l_τ := (hl_τ_mem d).mpr (by rw [hd_eq]; simp)
        have hl_eq_d : l_τ = [d] := by
          have hfilt : l_τ.filter (fun c => decide (c = d)) = l_τ := by
            rw [List.filter_eq_self]
            intro c hc
            have hc_τ := (hl_τ_mem c).mp hc
            rw [hd_eq, Finset.mem_singleton] at hc_τ
            simp [hc_τ]
          rw [← hfilt]
          exact hNodupFilterEq l_τ d hl_τ_nd hd_l
        have hTrisMap : lkTris' = lkTris_u.map (Finset.image (rimSubst W.n d)) := by
          rw [hLkTrisCastEq, hl_eq_d]
          dsimp only [lkTris_u]
          have hAux : ∀ L : List (Fin W.n × Fin W.n × Fin W.n × Fin W.n),
              L.flatMap (fun t =>
                if u ∈ tetFinset t then
                  if h ⊆ tetFinset t then
                    ([d] : List (Fin W.n)).map (fun c => (tetFinset t \ {u}).image (rimSubst W.n c))
                  else [(tetFinset t \ {u}).image Fin.castSucc]
                else []) =
              ((L.filter (fun t => decide (u ∈ tetFinset t))).map
                (fun t => tetFinset t \ {u})).map (Finset.image (rimSubst W.n d)) := by
            intro L
            induction L with
            | nil => rfl
            | cons t ts ih =>
              rw [List.flatMap_cons, ih]
              by_cases hut : u ∈ tetFinset t
              · by_cases hht : h ⊆ tetFinset t
                · simp only [hut, hht, ↓reduceIte,
                    List.map_cons, List.map_nil, List.singleton_append,
                    List.filter_cons, decide_true]
                · have hd_not : d ∉ tetFinset t \ {u} := by
                    intro hdm
                    refine hht ?_
                    dsimp only [h]
                    rw [hd_eq]
                    exact Finset.insert_subset_iff.mpr
                      ⟨hut, Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hdm).1⟩
                  simp only [hut, hht, ↓reduceIte, List.singleton_append,
                    List.filter_cons, decide_true, List.map_cons,
                    hImgSubstNotMem d (tetFinset t \ {u}) hd_not]
              · simp only [hut, ↓reduceIte, List.nil_append,
                  List.filter_cons, decide_false, Bool.false_eq_true]
          exact hAux W.tets
        exact hInjLink2Transport (rimSubst W.n d) (hSubstInj d) lkTris_u lkTris' hTrisMap hConn_u

      · 
        rcases Finset.card_eq_two.mp hτ2 with ⟨p, q, hpq, hτ_pq⟩
        let L_h := W.tets.filter (fun t => decide (h ⊆ tetFinset t))
        rcases hh_simp with ⟨_, t₁, ht₁_W, hh_t₁⟩
        have ht₁_Lh : t₁ ∈ L_h := List.mem_filter.mpr ⟨ht₁_W, decide_eq_true hh_t₁⟩
        have hh_card : h.card = 3 := by
          dsimp only [h]
          rw [Finset.card_insert_of_notMem hu_not_τ, hτ2]

        have hSubSub : ∀ (t : Fin W.n × Fin W.n × Fin W.n × Fin W.n) (c : Fin W.n),
            h ⊆ tetFinset t → c ∈ τ →
            (tetFinset t \ {u}).image (rimSubst W.n c) =
              insert (Fin.last W.n) (((tetFinset t \ {u}) \ {c}).image Fin.castSucc) := by
          intro t c hht hc_τ
          have hcu : c ≠ u := fun hEq => hu_not_τ (hEq ▸ hc_τ)
          have hc_sd : c ∈ tetFinset t \ {u} :=
            Finset.mem_sdiff.mpr ⟨hht (Finset.mem_insert_of_mem hc_τ), by simp [hcu]⟩
          exact hImgSubstMem c (tetFinset t \ {u}) hc_sd

        have hMemTris' : ∀ f' : Finset (Fin W'.n),
            f' ∈ lkTris' ↔
              (∃ t ∈ W.tets, u ∈ tetFinset t ∧ ¬ (h ⊆ tetFinset t) ∧
                f' = (tetFinset t \ {u}).image Fin.castSucc) ∨
              (∃ t ∈ L_h, ∃ c ∈ τ,
                f' = insert (Fin.last W.n) (((tetFinset t \ {u}) \ {c}).image Fin.castSucc)) := by
          intro f'
          rw [hLkTrisCastEq, List.mem_flatMap]
          constructor
          · rintro ⟨t, ht_W, hf'⟩
            by_cases hut : u ∈ tetFinset t
            · simp only [hut, ↓reduceIte] at hf'
              by_cases hht : h ⊆ tetFinset t
              · simp only [hht, ↓reduceIte, List.mem_map] at hf'
                rcases hf' with ⟨c, hc_l, rfl⟩
                have hc_τ : c ∈ τ := (hl_τ_mem c).mp hc_l
                exact Or.inr ⟨t, List.mem_filter.mpr ⟨ht_W, decide_eq_true hht⟩,
                  c, hc_τ, hSubSub t c hht hc_τ⟩
              · simp only [hht, ↓reduceIte, List.mem_singleton] at hf'
                exact Or.inl ⟨t, ht_W, hut, hht, hf'⟩
            · simp [hut] at hf'
          · rintro (⟨t, ht_W, hut, hht, rfl⟩ | ⟨t, ht_Lh, c, hc_τ, rfl⟩)
            · exact ⟨t, ht_W, by simp [hut, hht]⟩
            · rcases List.mem_filter.mp ht_Lh with ⟨ht_W, hht_dec⟩
              have hht : h ⊆ tetFinset t := of_decide_eq_true hht_dec
              have hut : u ∈ tetFinset t := hht (Finset.mem_insert_self u τ)
              refine ⟨t, ht_W, ?_⟩
              simp only [hut, hht, ↓reduceIte, List.mem_map]
              exact ⟨c, (hl_τ_mem c).mpr hc_τ, hSubSub t c hht hc_τ⟩

        have hTrisLen : lkTris'.length = lkTris_u.length + L_h.length := by
          rw [hLkTrisCastEq]
          dsimp only [lkTris_u, L_h]
          rw [List.length_map]
          have hAux : ∀ L : List (Fin W.n × Fin W.n × Fin W.n × Fin W.n),
              (L.flatMap (fun t =>
                if u ∈ tetFinset t then
                  if h ⊆ tetFinset t then
                    l_τ.map (fun c => (tetFinset t \ {u}).image (rimSubst W.n c))
                  else [(tetFinset t \ {u}).image Fin.castSucc]
                else [])).length =
              (L.filter (fun t => decide (u ∈ tetFinset t))).length +
                (L.filter (fun t => decide (h ⊆ tetFinset t))).length := by
            intro L
            induction L with
            | nil => rfl
            | cons t ts ih =>
              by_cases hut : u ∈ tetFinset t
              · by_cases hht : h ⊆ tetFinset t
                · simp only [List.flatMap_cons, hut, hht, ↓reduceIte, List.length_append,
                    List.length_map, hl_τ_len, hτ2, ih, List.filter_cons,
                    decide_true, List.length_cons]
                  omega
                · simp only [List.flatMap_cons, hut, hht, ↓reduceIte, List.length_append,
                    ih, List.filter_cons, decide_true, decide_false, Bool.false_eq_true,
                    List.length_cons, List.length_nil]
                  omega
              · have hnot_h : ¬ (h ⊆ tetFinset t) := fun hh => hut (hh (Finset.mem_insert_self u τ))
                simp only [List.flatMap_cons, hut, ↓reduceIte, List.nil_append,
                  List.filter_cons, hnot_h, decide_false, Bool.false_eq_true, ih]
          exact hAux W.tets

        have hPickOther : ∀ x : Fin W.n, ∃ c ∈ τ, c ≠ x := by
          intro x
          by_cases hxp : x = p
          · subst hxp; exact ⟨q, by rw [hτ_pq]; simp, hpq.symm⟩
          · exact ⟨p, by rw [hτ_pq]; simp, Ne.symm hxp⟩

        have hVertsEq : lkVerts' = insert (Fin.last W.n) (lkVerts_u.image Fin.castSucc) := by
          ext w
          simp only [lkVerts', lkVerts_u, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_image]
          constructor
          · rintro ⟨f', hf', hw⟩
            rcases (hMemTris' f').mp hf' with
              ⟨t, ht_W, hut, _, rfl⟩ | ⟨t, ht_Lh, c, _, rfl⟩
            · rcases Finset.mem_image.mp hw with ⟨x, hxsd, rfl⟩
              refine Or.inr ⟨x, ⟨tetFinset t \ {u}, ?_, hxsd⟩, rfl⟩
              exact List.mem_map_of_mem (List.mem_filter.mpr ⟨ht_W, decide_eq_true hut⟩)
            · rcases Finset.mem_insert.mp hw with rfl | hw_img
              · exact Or.inl rfl
              · rcases Finset.mem_image.mp hw_img with ⟨x, hxsd, rfl⟩
                rcases List.mem_filter.mp ht_Lh with ⟨ht_W, hht_dec⟩
                have hut : u ∈ tetFinset t :=
                  (of_decide_eq_true hht_dec) (Finset.mem_insert_self u τ)
                refine Or.inr ⟨x, ⟨tetFinset t \ {u}, ?_, (Finset.mem_sdiff.mp hxsd).1⟩, rfl⟩
                exact List.mem_map_of_mem (List.mem_filter.mpr ⟨ht_W, decide_eq_true hut⟩)
          · rintro (rfl | ⟨x, ⟨f, hf_u, hxf⟩, rfl⟩)
            · refine ⟨insert (Fin.last W.n) (((tetFinset t₁ \ {u}) \ {p}).image Fin.castSucc),
                (hMemTris' _).mpr (Or.inr ⟨t₁, ht₁_Lh, p, by rw [hτ_pq]; simp, rfl⟩),
                Finset.mem_insert_self _ _⟩
            · rcases List.mem_map.mp hf_u with ⟨t, ht_filt, rfl⟩
              rcases List.mem_filter.mp ht_filt with ⟨ht_W, hut_dec⟩
              have hut : u ∈ tetFinset t := of_decide_eq_true hut_dec
              by_cases hht : h ⊆ tetFinset t
              · obtain ⟨c, hc_τ, hcx⟩ := hPickOther x
                refine ⟨insert (Fin.last W.n) (((tetFinset t \ {u}) \ {c}).image Fin.castSucc),
                  (hMemTris' _).mpr (Or.inr
                    ⟨t, List.mem_filter.mpr ⟨ht_W, decide_eq_true hht⟩, c, hc_τ, rfl⟩),
                  Finset.mem_insert_of_mem
                    (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hxf, by simp [hcx.symm]⟩))⟩
              · exact ⟨(tetFinset t \ {u}).image Fin.castSucc,
                  (hMemTris' _).mpr (Or.inl ⟨t, ht_W, hut, hht, rfl⟩),
                  Finset.mem_image_of_mem _ hxf⟩

        have hVertsCard : lkVerts'.card = lkVerts_u.card + 1 := by
          rw [hVertsEq, Finset.card_insert_of_notMem (hNotLastInCastImg _),
            Finset.card_image_of_injective _ (Fin.castSucc_injective W.n)]

        let Y : Finset (Fin W.n) :=
          Finset.univ.filter (fun y : Fin W.n => y ∉ h ∧ ∃ t ∈ L_h, y ∈ tetFinset t)

        have hY_card : Y.card = L_h.length := by
          let M_sd := L_h.map (fun t => tetFinset t \ h)
          have hSub : (L_h.map tetFinset).Sublist (W.tets.map tetFinset) :=
            List.filter_sublist.map tetFinset
          have hNdT : (L_h.map tetFinset).Nodup := hValid.2.1.sublist hSub
          have hM_eq : M_sd = (L_h.map tetFinset).map (fun T => T \ h) := by
            dsimp only [M_sd]; rw [List.map_map]; rfl
          have hM_nd : M_sd.Nodup := by
            rw [hM_eq]
            refine List.Nodup.map_on ?_ hNdT
            intro T₁ hT₁ T₂ hT₂ hEqSd
            rcases List.mem_map.mp hT₁ with ⟨s₁, hs₁, rfl⟩
            rcases List.mem_map.mp hT₂ with ⟨s₂, hs₂, rfl⟩
            have hh1 : h ⊆ tetFinset s₁ := of_decide_eq_true (List.mem_filter.mp hs₁).2
            have hh2 : h ⊆ tetFinset s₂ := of_decide_eq_true (List.mem_filter.mp hs₂).2
            calc tetFinset s₁ = (tetFinset s₁ \ h) ∪ h := (Finset.sdiff_union_of_subset hh1).symm
              _ = (tetFinset s₂ \ h) ∪ h := by rw [hEqSd]
              _ = tetFinset s₂ := Finset.sdiff_union_of_subset hh2
          have hImgSing : Y.image (fun y : Fin W.n => ({y} : Finset (Fin W.n))) = M_sd.toFinset := by
            ext s
            simp only [Finset.mem_image, Y, Finset.mem_filter, Finset.mem_univ, true_and,
              List.mem_toFinset, M_sd, List.mem_map]
            constructor
            · rintro ⟨y, ⟨hy_nh, t, ht_Lh, hyt⟩, rfl⟩
              rcases List.mem_filter.mp ht_Lh with ⟨ht_W, hht_dec⟩
              have hht : h ⊆ tetFinset t := of_decide_eq_true hht_dec
              have hsd1 : (tetFinset t \ h).card = 1 := by
                have h1 := Finset.card_sdiff_add_card_eq_card hht
                have h4 := hTetCard4 t ht_W
                omega
              have hsub : ({y} : Finset (Fin W.n)) ⊆ tetFinset t \ h :=
                Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hyt, hy_nh⟩)
              exact ⟨t, ht_Lh,
                (Finset.eq_of_subset_of_card_le hsub (by rw [hsd1, Finset.card_singleton])).symm⟩
            · rintro ⟨t, ht_Lh, rfl⟩
              rcases List.mem_filter.mp ht_Lh with ⟨ht_W, hht_dec⟩
              have hht : h ⊆ tetFinset t := of_decide_eq_true hht_dec
              have hsd1 : (tetFinset t \ h).card = 1 := by
                have h1 := Finset.card_sdiff_add_card_eq_card hht
                have h4 := hTetCard4 t ht_W
                omega
              rcases Finset.card_eq_one.mp hsd1 with ⟨y, hy_eq⟩
              have hy_sd : y ∈ tetFinset t \ h := by rw [hy_eq]; simp
              rcases Finset.mem_sdiff.mp hy_sd with ⟨hyt, hy_nh⟩
              exact ⟨y, ⟨hy_nh, t, ht_Lh, hyt⟩, hy_eq.symm⟩
          have h1 := Finset.card_image_of_injective Y Finset.singleton_injective
          rw [hImgSing, List.toFinset_card_of_nodup hM_nd] at h1
          dsimp only [M_sd] at h1
          rw [List.length_map] at h1
          exact h1.symm

        have hτ_in_edges : τ ∈ lkEdgesSet_u := by
          simp only [lkEdgesSet_u, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hτ2, tetFinset t₁ \ {u}, ?_, ?_⟩
          · exact List.mem_map_of_mem
              (List.mem_filter.mpr ⟨ht₁_W, decide_eq_true (hh_t₁ (Finset.mem_insert_self u τ))⟩)
          · intro x hxτ
            have hxu : x ≠ u := fun hEq => hu_not_τ (hEq ▸ hxτ)
            exact Finset.mem_sdiff.mpr ⟨hh_t₁ (Finset.mem_insert_of_mem hxτ), by simp [hxu]⟩

        let E_old' := (lkEdgesSet_u.erase τ).image (Finset.image Fin.castSucc)
        let E_new' := (τ ∪ Y).image
          (fun z : Fin W.n => ({Fin.castSucc z, Fin.last W.n} : Finset (Fin (W.n + 1))))

        have hEdgesEq : lkEdgesSet' = E_old' ∪ E_new' := by
          ext e'
          simp only [lkEdgesSet', E_old', E_new', Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_union, Finset.mem_image]
          constructor
          · rintro ⟨he'_card, f', hf', he'_sub⟩
            by_cases hlast : Fin.last W.n ∈ e'
            · refine Or.inr ?_
              have hsd1 : (e' \ {Fin.last W.n}).card = 1 := by
                have h1 := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hlast)
                rw [Finset.card_singleton] at h1; omega
              rcases Finset.card_eq_one.mp hsd1 with ⟨w', hw'_eq⟩
              have hw'_sd : w' ∈ e' \ {Fin.last W.n} := by rw [hw'_eq]; simp
              have hw'_ne : w' ≠ Fin.last W.n := by
                simp only [Finset.mem_sdiff, Finset.mem_singleton] at hw'_sd; exact hw'_sd.2
              have hw'_cases : ∃ z : Fin W.n, w' = Fin.castSucc z :=
                (Fin.lastCases
                  (motive := fun v => v ≠ Fin.last W.n → ∃ z : Fin W.n, v = Fin.castSucc z)
                  (fun hne => absurd rfl hne) (fun z _ => ⟨z, rfl⟩) w') hw'_ne
              rcases hw'_cases with ⟨z, rfl⟩
              have he'_pair : ({Fin.castSucc z, Fin.last W.n} : Finset (Fin W'.n)) = e' := by
                ext v'
                simp only [Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro (rfl | rfl)
                  · exact (Finset.mem_sdiff.mp hw'_sd).1
                  · exact hlast
                · intro hv'
                  by_cases hvl : v' = Fin.last W.n
                  · exact Or.inr hvl
                  · have hvsd : v' ∈ e' \ {Fin.last W.n} :=
                      Finset.mem_sdiff.mpr ⟨hv', by simp [hvl]⟩
                    rw [hw'_eq, Finset.mem_singleton] at hvsd
                    exact Or.inl hvsd
              rcases (hMemTris' f').mp hf' with
                ⟨t, _, _, _, rfl⟩ | ⟨t, ht_Lh, c, _, rfl⟩
              · exact absurd (he'_sub hlast) (hNotLastInCastImg _)
              · have hz_mem := he'_sub (Finset.mem_sdiff.mp hw'_sd).1
                rcases Finset.mem_insert.mp hz_mem with hzl | hz_img
                · exact absurd hzl (Fin.castSucc_ne_last z)
                · rcases Finset.mem_image.mp hz_img with ⟨x, hxsd, hxz⟩
                  have hxz_eq : x = z := Fin.castSucc_injective W.n hxz
                  subst hxz_eq
                  have hx_tu : x ∈ tetFinset t \ {u} := (Finset.mem_sdiff.mp hxsd).1
                  refine ⟨x, ?_, he'_pair⟩
                  by_cases hxτ : x ∈ τ
                  · exact Or.inl hxτ
                  · refine Or.inr ?_
                    simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and]
                    have hxu : x ≠ u := by
                      simp only [Finset.mem_sdiff, Finset.mem_singleton] at hx_tu; exact hx_tu.2
                    refine ⟨?_, t, ht_Lh, (Finset.mem_sdiff.mp hx_tu).1⟩
                    intro hxh
                    rcases Finset.mem_insert.mp hxh with rfl | hx_in_τ
                    · exact hxu rfl
                    · exact hxτ hx_in_τ
            · refine Or.inl ?_
              let e := Finset.univ.filter (fun x : Fin W.n => Fin.castSucc x ∈ e')
              have he'_eq : e.image Fin.castSucc = e' := (hPreCastNotLast e' hlast).symm
              have he_card : e.card = 2 := by
                have h := Finset.card_image_of_injective e (Fin.castSucc_injective W.n)
                rw [he'_eq] at h
                exact h.symm.trans he'_card
              refine ⟨e, Finset.mem_erase.mpr ?_, he'_eq⟩
              rw [← he'_eq] at he'_sub
              rcases (hMemTris' f').mp hf' with
                ⟨t, ht_W, hut, hht, rfl⟩ | ⟨t, ht_Lh, c, hc_τ, rfl⟩
              · have he_sub : e ⊆ tetFinset t \ {u} := by
                  intro x hx
                  rcases Finset.mem_image.mp (he'_sub (Finset.mem_image_of_mem _ hx)) with ⟨y, hy, hyx⟩
                  exact (Fin.castSucc_injective W.n hyx) ▸ hy
                have he_ne_τ : e ≠ τ := by
                  intro hEq
                  rw [hEq] at he_sub
                  refine hht (Finset.insert_subset_iff.mpr ⟨hut, ?_⟩)
                  intro x hx; exact (Finset.mem_sdiff.mp (he_sub hx)).1
                refine ⟨he_ne_τ, ?_⟩
                simp only [lkEdgesSet_u, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨he_card, tetFinset t \ {u},
                  List.mem_map_of_mem (List.mem_filter.mpr ⟨ht_W, decide_eq_true hut⟩), he_sub⟩
              · have he_sub : e ⊆ (tetFinset t \ {u}) \ {c} := by
                  intro x hx
                  have hmem := he'_sub (Finset.mem_image_of_mem _ hx)
                  rcases Finset.mem_insert.mp hmem with hl | hrest
                  · exact absurd hl (Fin.castSucc_ne_last x)
                  · rcases Finset.mem_image.mp hrest with ⟨y, hy, hyx⟩
                    exact (Fin.castSucc_injective W.n hyx) ▸ hy
                have he_ne_τ : e ≠ τ := by
                  intro hEq
                  rw [hEq] at he_sub
                  have hcsd := he_sub hc_τ
                  simp at hcsd
                rcases List.mem_filter.mp ht_Lh with ⟨ht_W, hht_dec⟩
                have hut : u ∈ tetFinset t :=
                  (of_decide_eq_true hht_dec) (Finset.mem_insert_self u τ)
                refine ⟨he_ne_τ, ?_⟩
                simp only [lkEdgesSet_u, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨he_card, tetFinset t \ {u},
                  List.mem_map_of_mem (List.mem_filter.mpr ⟨ht_W, decide_eq_true hut⟩),
                  he_sub.trans Finset.sdiff_subset⟩
          · rintro (⟨e, he_er, rfl⟩ | ⟨z, hz_u, rfl⟩)
            · rcases Finset.mem_erase.mp he_er with ⟨he_ne_τ, he_in⟩
              simp only [lkEdgesSet_u, Finset.mem_filter, Finset.mem_univ, true_and] at he_in
              rcases he_in with ⟨he_card, f, hf_u, he_sub⟩
              rcases List.mem_map.mp hf_u with ⟨t, ht_filt, rfl⟩
              rcases List.mem_filter.mp ht_filt with ⟨ht_W, hut_dec⟩
              have hut : u ∈ tetFinset t := of_decide_eq_true hut_dec
              refine ⟨(Finset.card_image_of_injective e (Fin.castSucc_injective W.n)).trans he_card, ?_⟩
              by_cases hht : h ⊆ tetFinset t
              · have hnot_τe : ¬ (τ ⊆ e) := fun hsub =>
                  he_ne_τ (Finset.eq_of_subset_of_card_le hsub (by rw [he_card, hτ2])).symm
                rcases Finset.not_subset.mp hnot_τe with ⟨c, hc_τ, hc_ne⟩
                refine ⟨insert (Fin.last W.n) (((tetFinset t \ {u}) \ {c}).image Fin.castSucc),
                  (hMemTris' _).mpr (Or.inr
                    ⟨t, List.mem_filter.mpr ⟨ht_W, decide_eq_true hht⟩, c, hc_τ, rfl⟩), ?_⟩
                intro w hw
                rcases Finset.mem_image.mp hw with ⟨x, hxe, rfl⟩
                have hxc : x ≠ c := fun hEq => hc_ne (hEq ▸ hxe)
                exact Finset.mem_insert_of_mem
                  (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨he_sub hxe, by simp [hxc]⟩))
              · exact ⟨(tetFinset t \ {u}).image Fin.castSucc,
                  (hMemTris' _).mpr (Or.inl ⟨t, ht_W, hut, hht, rfl⟩),
                  Finset.image_subset_image he_sub⟩
            · refine ⟨Finset.card_pair (Fin.castSucc_ne_last z), ?_⟩
              rcases hz_u with hz_τ | hz_Y
              · obtain ⟨c, hc_τ, hcz⟩ := hPickOther z
                have hzu : z ≠ u := fun hEq => hu_not_τ (hEq ▸ hz_τ)
                have hz_sd : z ∈ (tetFinset t₁ \ {u}) \ {c} :=
                  Finset.mem_sdiff.mpr
                    ⟨Finset.mem_sdiff.mpr ⟨hh_t₁ (Finset.mem_insert_of_mem hz_τ), by simp [hzu]⟩,
                     by simp [hcz.symm]⟩
                refine ⟨insert (Fin.last W.n) (((tetFinset t₁ \ {u}) \ {c}).image Fin.castSucc),
                  (hMemTris' _).mpr (Or.inr ⟨t₁, ht₁_Lh, c, hc_τ, rfl⟩), ?_⟩
                exact Finset.insert_subset_iff.mpr
                  ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hz_sd),
                   Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)⟩
              · simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and] at hz_Y
                rcases hz_Y with ⟨hz_nh, t, ht_Lh, hzt⟩
                have hzu : z ≠ u := fun hEq => hz_nh (hEq ▸ Finset.mem_insert_self u τ)
                have hp_τ : p ∈ τ := by rw [hτ_pq]; simp
                have hzp : z ≠ p := fun hEq => hz_nh (hEq ▸ Finset.mem_insert_of_mem hp_τ)
                have hz_sd : z ∈ (tetFinset t \ {u}) \ {p} :=
                  Finset.mem_sdiff.mpr
                    ⟨Finset.mem_sdiff.mpr ⟨hzt, by simp [hzu]⟩, by simp [hzp]⟩
                refine ⟨insert (Fin.last W.n) (((tetFinset t \ {u}) \ {p}).image Fin.castSucc),
                  (hMemTris' _).mpr (Or.inr ⟨t, ht_Lh, p, hp_τ, rfl⟩), ?_⟩
                exact Finset.insert_subset_iff.mpr
                  ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hz_sd),
                   Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)⟩

        have hDisj_Old_New : Disjoint E_old' E_new' := by
          rw [Finset.disjoint_left]
          intro e' he_old he_new
          rcases Finset.mem_image.mp he_old with ⟨e, _, rfl⟩
          rcases Finset.mem_image.mp he_new with ⟨z, _, hEq⟩
          refine hNotLastInCastImg e ?_
          rw [← hEq]; simp

        have hDisj_τ_Y : Disjoint τ Y := by
          rw [Finset.disjoint_left]
          intro x hxτ hxY
          simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and] at hxY
          exact hxY.1 (Finset.mem_insert_of_mem hxτ)

        have hEdgesPos : 1 ≤ lkEdgesSet_u.card := Finset.card_pos.mpr ⟨τ, hτ_in_edges⟩

        have hEdgesCard : lkEdgesSet'.card = (lkEdgesSet_u.card - 1) + (2 + L_h.length) := by
          rw [hEdgesEq, Finset.card_union_of_disjoint hDisj_Old_New]
          dsimp only [E_old', E_new']
          rw [Finset.card_image_of_injective _ (Finset.image_injective (Fin.castSucc_injective W.n)),
              Finset.card_erase_of_mem hτ_in_edges,
              Finset.card_image_of_injective _ hSpokeInj,
              Finset.card_union_of_disjoint hDisj_τ_Y,
              hτ2, hY_card]

        
        have hStepLift : ∀ {x y : Fin W.n},
            (∃ f ∈ lkTris_u, x ∈ f ∧ y ∈ f) →
            Relation.ReflTransGen (fun a' b' => ∃ f' ∈ lkTris', a' ∈ f' ∧ b' ∈ f')
              (Fin.castSucc x) (Fin.castSucc y) := by
          rintro x y ⟨f, hf_u, hxf, hyf⟩
          rcases List.mem_map.mp hf_u with ⟨t, ht_filt, rfl⟩
          rcases List.mem_filter.mp ht_filt with ⟨ht_W, hut_dec⟩
          have hut : u ∈ tetFinset t := of_decide_eq_true hut_dec
          by_cases hht : h ⊆ tetFinset t
          · obtain ⟨c_x, hcx_τ, hcx_ne⟩ := hPickOther x
            obtain ⟨c_y, hcy_τ, hcy_ne⟩ := hPickOther y
            have ht_Lh : t ∈ L_h := List.mem_filter.mpr ⟨ht_W, decide_eq_true hht⟩
            have hs1 : ∃ f' ∈ lkTris', Fin.castSucc x ∈ f' ∧ Fin.last W.n ∈ f' :=
              ⟨insert (Fin.last W.n) (((tetFinset t \ {u}) \ {c_x}).image Fin.castSucc),
               (hMemTris' _).mpr (Or.inr ⟨t, ht_Lh, c_x, hcx_τ, rfl⟩),
               Finset.mem_insert_of_mem
                 (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hxf, by simp [hcx_ne.symm]⟩)),
               Finset.mem_insert_self _ _⟩
            have hs2 : ∃ f' ∈ lkTris', Fin.last W.n ∈ f' ∧ Fin.castSucc y ∈ f' :=
              ⟨insert (Fin.last W.n) (((tetFinset t \ {u}) \ {c_y}).image Fin.castSucc),
               (hMemTris' _).mpr (Or.inr ⟨t, ht_Lh, c_y, hcy_τ, rfl⟩),
               Finset.mem_insert_self _ _,
               Finset.mem_insert_of_mem
                 (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hyf, by simp [hcy_ne.symm]⟩))⟩
            exact (Relation.ReflTransGen.single hs1).trans (Relation.ReflTransGen.single hs2)
          · exact Relation.ReflTransGen.single
              ⟨(tetFinset t \ {u}).image Fin.castSucc,
               (hMemTris' _).mpr (Or.inl ⟨t, ht_W, hut, hht, rfl⟩),
               Finset.mem_image_of_mem _ hxf,
               Finset.mem_image_of_mem _ hyf⟩

        have hWalkLift : ∀ {x y : Fin W.n},
            Relation.ReflTransGen (fun a b => ∃ f ∈ lkTris_u, a ∈ f ∧ b ∈ f) x y →
            Relation.ReflTransGen (fun a' b' => ∃ f' ∈ lkTris', a' ∈ f' ∧ b' ∈ f')
              (Fin.castSucc x) (Fin.castSucc y) := by
          intro x y hRel
          induction hRel with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hstep ih => exact ih.trans (hStepLift hstep)

        have hp_in_u : p ∈ lkVerts_u := by
          simp only [lkVerts_u, Finset.mem_filter, Finset.mem_univ, true_and]
          have hp_τ : p ∈ τ := by rw [hτ_pq]; simp
          have hpu : p ≠ u := fun hEq => hu_not_τ (hEq ▸ hp_τ)
          exact ⟨tetFinset t₁ \ {u},
            List.mem_map_of_mem
              (List.mem_filter.mpr ⟨ht₁_W, decide_eq_true (hh_t₁ (Finset.mem_insert_self u τ))⟩),
            Finset.mem_sdiff.mpr ⟨hh_t₁ (Finset.mem_insert_of_mem hp_τ), by simp [hpu]⟩⟩

        have hLastToP : Relation.ReflTransGen (fun a' b' => ∃ f' ∈ lkTris', a' ∈ f' ∧ b' ∈ f')
            (Fin.last W.n) (Fin.castSucc p) := by
          have hp_τ : p ∈ τ := by rw [hτ_pq]; simp
          have hq_τ : q ∈ τ := by rw [hτ_pq]; simp
          have hpu : p ≠ u := fun hEq => hu_not_τ (hEq ▸ hp_τ)
          exact Relation.ReflTransGen.single
            ⟨insert (Fin.last W.n) (((tetFinset t₁ \ {u}) \ {q}).image Fin.castSucc),
             (hMemTris' _).mpr (Or.inr ⟨t₁, ht₁_Lh, q, hq_τ, rfl⟩),
             Finset.mem_insert_self _ _,
             Finset.mem_insert_of_mem
               (Finset.mem_image_of_mem _
                 (Finset.mem_sdiff.mpr
                   ⟨Finset.mem_sdiff.mpr ⟨hh_t₁ (Finset.mem_insert_of_mem hp_τ), by simp [hpu]⟩,
                    by simp [hpq]⟩))⟩

        have hToP : ∀ w' ∈ lkVerts',
            Relation.ReflTransGen (fun a' b' => ∃ f' ∈ lkTris', a' ∈ f' ∧ b' ∈ f')
              w' (Fin.castSucc p) := by
          intro w' hw'
          rw [hVertsEq] at hw'
          rcases Finset.mem_insert.mp hw' with rfl | hw_img
          · exact hLastToP
          · rcases Finset.mem_image.mp hw_img with ⟨x, hx_u, rfl⟩
            exact hWalkLift (hConn_u.2 x hx_u p hp_in_u)

        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [hVertsEq]; exact Finset.insert_nonempty _ _
        · intro x' hx' y' hy'
          exact (hToP x' hx').trans (hSymmWalk' (hToP y' hy'))
        · rw [hVertsCard, hEdgesCard, hTrisLen]
          omega

      · 
        have hτ_eq_σ : τ = σ :=
          Finset.eq_of_subset_of_card_le Finset.sdiff_subset (by omega)
        have hCard3 : σ.card = 3 := hτ_eq_σ ▸ hτ3
        have hu_not_σ : u ∉ σ := by rw [← hτ_eq_σ]; exact hu_not_τ
        rcases hBdry with ⟨f₀, hf₀_bdry, hσ_f₀⟩
        have hσ_eq_f₀ : σ = f₀ :=
          Finset.eq_of_subset_of_card_le hσ_f₀ (by rw [hf₀_bdry.1, hCard3])
        have hσ_bdry : W.isBdryFace σ := hσ_eq_f₀.symm ▸ hf₀_bdry
        rcases List.length_eq_one_iff.mp hσ_bdry.2 with ⟨t₀, ht₀_singleton⟩
        have ht₀_filt : t₀ ∈ W.tets.filter (fun t => decide (σ ⊆ tetFinset t)) := by
          rw [ht₀_singleton]; simp
        have ht₀_W : t₀ ∈ W.tets := (List.mem_filter.mp ht₀_filt).1
        have hσ_t₀ : σ ⊆ tetFinset t₀ := of_decide_eq_true (List.mem_filter.mp ht₀_filt).2
        have hUnique_t₀ : ∀ t ∈ W.tets, σ ⊆ tetFinset t ↔ t = t₀ := by
          intro t ht
          constructor
          · intro hsub
            have hmem : t ∈ W.tets.filter (fun s => decide (σ ⊆ tetFinset s)) :=
              List.mem_filter.mpr ⟨ht, decide_eq_true hsub⟩
            rw [ht₀_singleton, List.mem_singleton] at hmem
            exact hmem
          · rintro rfl; exact hσ_t₀

        rcases hh_simp with ⟨_, t₁, ht₁_W, hh_t₁⟩
        have ht₁_eq_t₀ : t₁ = t₀ :=
          (hUnique_t₀ t₁ ht₁_W).mp (by rw [← hτ_eq_σ]; exact (Finset.subset_insert u τ).trans hh_t₁)
        rw [ht₁_eq_t₀] at hh_t₁
        have hu_t₀ : u ∈ tetFinset t₀ := hh_t₁ (Finset.mem_insert_self u τ)
        have ht₀_sdiff_eq : tetFinset t₀ \ {u} = σ := by
          have hsub : σ ⊆ tetFinset t₀ \ {u} := by
            intro x hx
            have hxu : x ≠ u := fun hEq => hu_not_σ (hEq ▸ hx)
            exact Finset.mem_sdiff.mpr ⟨hσ_t₀ hx, by simp [hxu]⟩
          have hcard_sd : (tetFinset t₀ \ {u}).card = 3 := by
            have h1 := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hu_t₀)
            have h4 := hTetCard4 t₀ ht₀_W
            rw [Finset.card_singleton] at h1
            omega
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard_sd, hCard3])).symm

        have hh_iff_t₀ : ∀ t ∈ W.tets, h ⊆ tetFinset t ↔ t = t₀ := by
          intro t ht
          constructor
          · intro hht
            exact (hUnique_t₀ t ht).mp (by rw [← hτ_eq_σ]; exact (Finset.subset_insert u τ).trans hht)
          · rintro rfl; exact hh_t₁

        have hSubSub₀ : ∀ c ∈ σ,
            (tetFinset t₀ \ {u}).image (rimSubst W.n c) =
              insert (Fin.last W.n) ((σ \ {c}).image Fin.castSucc) := by
          intro c hc_σ
          rw [ht₀_sdiff_eq]
          exact hImgSubstMem c σ hc_σ

        have hMemTris' : ∀ f' : Finset (Fin W'.n),
            f' ∈ lkTris' ↔
              (∃ t ∈ W.tets, u ∈ tetFinset t ∧ t ≠ t₀ ∧
                f' = (tetFinset t \ {u}).image Fin.castSucc) ∨
              (∃ c ∈ σ, f' = insert (Fin.last W.n) ((σ \ {c}).image Fin.castSucc)) := by
          intro f'
          rw [hLkTrisCastEq, List.mem_flatMap]
          constructor
          · rintro ⟨t, ht_W, hf'⟩
            by_cases hut : u ∈ tetFinset t
            · simp only [hut, ↓reduceIte] at hf'
              by_cases hht : h ⊆ tetFinset t
              · have ht_eq : t = t₀ := (hh_iff_t₀ t ht_W).mp hht
                simp only [hht, ↓reduceIte, List.mem_map] at hf'
                rcases hf' with ⟨c, hc_l, rfl⟩
                rw [ht_eq]
                have hc_σ : c ∈ σ := hτ_eq_σ ▸ (hl_τ_mem c).mp hc_l
                exact Or.inr ⟨c, hc_σ, hSubSub₀ c hc_σ⟩
              · simp only [hht, ↓reduceIte, List.mem_singleton] at hf'
                have hne : t ≠ t₀ := fun hEq => hht ((hh_iff_t₀ t ht_W).mpr hEq)
                exact Or.inl ⟨t, ht_W, hut, hne, hf'⟩
            · simp [hut] at hf'
          · rintro (⟨t, ht_W, hut, hne, rfl⟩ | ⟨c, hc_σ, rfl⟩)
            · have hnht : ¬ (h ⊆ tetFinset t) := fun hht => hne ((hh_iff_t₀ t ht_W).mp hht)
              exact ⟨t, ht_W, by simp [hut, hnht]⟩
            · refine ⟨t₀, ht₀_W, ?_⟩
              simp only [hu_t₀, hh_t₁, ↓reduceIte, List.mem_map]
              exact ⟨c, (hl_τ_mem c).mpr (hτ_eq_σ.symm ▸ hc_σ), hSubSub₀ c hc_σ⟩

        have hTrisLen : lkTris'.length = lkTris_u.length + 2 := by
          rw [hLkTrisCastEq]
          dsimp only [lkTris_u]
          rw [List.length_map]
          have hAux : ∀ L : List (Fin W.n × Fin W.n × Fin W.n × Fin W.n),
              (∀ t ∈ L, h ⊆ tetFinset t ↔ t = t₀) →
              (L.flatMap (fun t =>
                if u ∈ tetFinset t then
                  if h ⊆ tetFinset t then
                    l_τ.map (fun c => (tetFinset t \ {u}).image (rimSubst W.n c))
                  else [(tetFinset t \ {u}).image Fin.castSucc]
                else [])).length =
              (L.filter (fun t => decide (u ∈ tetFinset t))).length +
                2 * (L.filter (fun t => decide (t = t₀))).length := by
            intro L
            induction L with
            | nil => intros; rfl
            | cons t ts ih =>
              intro hiff
              have hrec := ih (fun s hs => hiff s (List.mem_cons_of_mem _ hs))
              by_cases hteq : t = t₀
              · rw [hteq]
                simp only [List.flatMap_cons, hu_t₀, hh_t₁, ↓reduceIte, List.length_append,
                  List.length_map, hl_τ_len, hτ3, hrec, List.filter_cons,
                  decide_true, List.length_cons]
                omega
              · have hnht : ¬ (h ⊆ tetFinset t) :=
                  fun hht => hteq ((hiff t List.mem_cons_self).mp hht)
                by_cases hut : u ∈ tetFinset t
                · simp only [List.flatMap_cons, hut, hnht, ↓reduceIte, List.length_append,
                    hrec, List.filter_cons, decide_true, decide_eq_false hteq,
                    Bool.false_eq_true, List.length_cons, List.length_nil]
                  omega
                · simp only [List.flatMap_cons, hut, ↓reduceIte, List.nil_append,
                    List.filter_cons, decide_false, decide_eq_false hteq,
                    Bool.false_eq_true, hrec]
          rw [hAux W.tets hh_iff_t₀,
              hNodupFilterEq W.tets t₀ hTetsNodup ht₀_W]
          rfl

        have hMissesσ : ∀ s : Finset (Fin W.n), s.card ≤ 2 → ∃ c ∈ σ, c ∉ s := by
          intro s hs
          have hnot : ¬ (σ ⊆ s) := by
            intro hsub
            have hle := Finset.card_le_card hsub
            omega
          exact Finset.not_subset.mp hnot

        obtain ⟨a₀, ha₀_σ, _⟩ := hMissesσ ∅ (by simp)
        have hσ_in_tris_u : σ ∈ lkTris_u := by
          rw [← ht₀_sdiff_eq]
          exact List.mem_map_of_mem (List.mem_filter.mpr ⟨ht₀_W, decide_eq_true hu_t₀⟩)

        have hVertsEq : lkVerts' = insert (Fin.last W.n) (lkVerts_u.image Fin.castSucc) := by
          ext w
          simp only [lkVerts', lkVerts_u, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_image]
          constructor
          · rintro ⟨f', hf', hw⟩
            rcases (hMemTris' f').mp hf' with
              ⟨t, ht_W, hut, _, rfl⟩ | ⟨c, _, rfl⟩
            · rcases Finset.mem_image.mp hw with ⟨x, hxsd, rfl⟩
              refine Or.inr ⟨x, ⟨tetFinset t \ {u}, ?_, hxsd⟩, rfl⟩
              exact List.mem_map_of_mem (List.mem_filter.mpr ⟨ht_W, decide_eq_true hut⟩)
            · rcases Finset.mem_insert.mp hw with rfl | hw_img
              · exact Or.inl rfl
              · rcases Finset.mem_image.mp hw_img with ⟨x, hxsd, rfl⟩
                exact Or.inr ⟨x, ⟨σ, hσ_in_tris_u, (Finset.mem_sdiff.mp hxsd).1⟩, rfl⟩
          · rintro (rfl | ⟨x, ⟨f, hf_u, hxf⟩, rfl⟩)
            · exact ⟨insert (Fin.last W.n) ((σ \ {a₀}).image Fin.castSucc),
                (hMemTris' _).mpr (Or.inr ⟨a₀, ha₀_σ, rfl⟩),
                Finset.mem_insert_self _ _⟩
            · rcases List.mem_map.mp hf_u with ⟨t, ht_filt, rfl⟩
              rcases List.mem_filter.mp ht_filt with ⟨ht_W, hut_dec⟩
              have hut : u ∈ tetFinset t := of_decide_eq_true hut_dec
              by_cases hteq : t = t₀
              · rw [hteq, ht₀_sdiff_eq] at hxf
                obtain ⟨c, hc_σ, hcx⟩ := hMissesσ {x} (by simp)
                have hne_xc : x ≠ c := fun hEq => hcx (by simp [hEq])
                exact ⟨insert (Fin.last W.n) ((σ \ {c}).image Fin.castSucc),
                  (hMemTris' _).mpr (Or.inr ⟨c, hc_σ, rfl⟩),
                  Finset.mem_insert_of_mem
                    (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hxf, by simp [hne_xc]⟩))⟩
              · exact ⟨(tetFinset t \ {u}).image Fin.castSucc,
                  (hMemTris' _).mpr (Or.inl ⟨t, ht_W, hut, hteq, rfl⟩),
                  Finset.mem_image_of_mem _ hxf⟩

        have hVertsCard : lkVerts'.card = lkVerts_u.card + 1 := by
          rw [hVertsEq, Finset.card_insert_of_notMem (hNotLastInCastImg _),
            Finset.card_image_of_injective _ (Fin.castSucc_injective W.n)]

        let E_old' := lkEdgesSet_u.image (Finset.image Fin.castSucc)
        let E_new' := σ.image
          (fun z : Fin W.n => ({Fin.castSucc z, Fin.last W.n} : Finset (Fin (W.n + 1))))

        have hEdgesEq : lkEdgesSet' = E_old' ∪ E_new' := by
          ext e'
          simp only [lkEdgesSet', E_old', E_new', Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_union, Finset.mem_image]
          constructor
          · rintro ⟨he'_card, f', hf', he'_sub⟩
            by_cases hlast : Fin.last W.n ∈ e'
            · refine Or.inr ?_
              have hsd1 : (e' \ {Fin.last W.n}).card = 1 := by
                have h1 := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hlast)
                rw [Finset.card_singleton] at h1; omega
              rcases Finset.card_eq_one.mp hsd1 with ⟨w', hw'_eq⟩
              have hw'_sd : w' ∈ e' \ {Fin.last W.n} := by rw [hw'_eq]; simp
              have hw'_ne : w' ≠ Fin.last W.n := by
                simp only [Finset.mem_sdiff, Finset.mem_singleton] at hw'_sd; exact hw'_sd.2
              have hw'_cases : ∃ z : Fin W.n, w' = Fin.castSucc z :=
                (Fin.lastCases
                  (motive := fun v => v ≠ Fin.last W.n → ∃ z : Fin W.n, v = Fin.castSucc z)
                  (fun hne => absurd rfl hne) (fun z _ => ⟨z, rfl⟩) w') hw'_ne
              rcases hw'_cases with ⟨z, rfl⟩
              have he'_pair : ({Fin.castSucc z, Fin.last W.n} : Finset (Fin W'.n)) = e' := by
                ext v'
                simp only [Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro (rfl | rfl)
                  · exact (Finset.mem_sdiff.mp hw'_sd).1
                  · exact hlast
                · intro hv'
                  by_cases hvl : v' = Fin.last W.n
                  · exact Or.inr hvl
                  · have hvsd : v' ∈ e' \ {Fin.last W.n} :=
                      Finset.mem_sdiff.mpr ⟨hv', by simp [hvl]⟩
                    rw [hw'_eq, Finset.mem_singleton] at hvsd
                    exact Or.inl hvsd
              rcases (hMemTris' f').mp hf' with
                ⟨t, _, _, _, rfl⟩ | ⟨c, _, rfl⟩
              · exact absurd (he'_sub hlast) (hNotLastInCastImg _)
              · have hz_mem := he'_sub (Finset.mem_sdiff.mp hw'_sd).1
                rcases Finset.mem_insert.mp hz_mem with hzl | hz_img
                · exact absurd hzl (Fin.castSucc_ne_last z)
                · rcases Finset.mem_image.mp hz_img with ⟨x, hxsd, hxz⟩
                  have hxz_eq : x = z := Fin.castSucc_injective W.n hxz
                  exact ⟨z, hxz_eq ▸ (Finset.mem_sdiff.mp hxsd).1, he'_pair⟩
            · refine Or.inl ?_
              let e := Finset.univ.filter (fun x : Fin W.n => Fin.castSucc x ∈ e')
              have he'_eq : e.image Fin.castSucc = e' := (hPreCastNotLast e' hlast).symm
              have he_card : e.card = 2 := by
                have h := Finset.card_image_of_injective e (Fin.castSucc_injective W.n)
                rw [he'_eq] at h
                exact h.symm.trans he'_card
              refine ⟨e, ?_, he'_eq⟩
              simp only [lkEdgesSet_u, Finset.mem_filter, Finset.mem_univ, true_and]
              rw [← he'_eq] at he'_sub
              rcases (hMemTris' f').mp hf' with
                ⟨t, ht_W, hut, _, rfl⟩ | ⟨c, _, rfl⟩
              · refine ⟨he_card, tetFinset t \ {u},
                  List.mem_map_of_mem (List.mem_filter.mpr ⟨ht_W, decide_eq_true hut⟩), ?_⟩
                intro x hx
                rcases Finset.mem_image.mp (he'_sub (Finset.mem_image_of_mem _ hx)) with ⟨y, hy, hyx⟩
                exact (Fin.castSucc_injective W.n hyx) ▸ hy
              · refine ⟨he_card, σ, hσ_in_tris_u, ?_⟩
                intro x hx
                have hmem := he'_sub (Finset.mem_image_of_mem _ hx)
                rcases Finset.mem_insert.mp hmem with hl | hrest
                · exact absurd hl (Fin.castSucc_ne_last x)
                · rcases Finset.mem_image.mp hrest with ⟨y, hysd, hyx⟩
                  exact (Fin.castSucc_injective W.n hyx) ▸ (Finset.mem_sdiff.mp hysd).1
          · rintro (⟨e, he_in, rfl⟩ | ⟨z, hz_σ, rfl⟩)
            · simp only [lkEdgesSet_u, Finset.mem_filter, Finset.mem_univ, true_and] at he_in
              rcases he_in with ⟨he_card, f, hf_u, he_sub⟩
              rcases List.mem_map.mp hf_u with ⟨t, ht_filt, rfl⟩
              rcases List.mem_filter.mp ht_filt with ⟨ht_W, hut_dec⟩
              have hut : u ∈ tetFinset t := of_decide_eq_true hut_dec
              refine ⟨(Finset.card_image_of_injective e (Fin.castSucc_injective W.n)).trans he_card, ?_⟩
              by_cases hteq : t = t₀
              · rw [hteq, ht₀_sdiff_eq] at he_sub
                obtain ⟨c, hc_σ, hc_ne⟩ := hMissesσ e (by omega)
                refine ⟨insert (Fin.last W.n) ((σ \ {c}).image Fin.castSucc),
                  (hMemTris' _).mpr (Or.inr ⟨c, hc_σ, rfl⟩), ?_⟩
                intro w hw
                rcases Finset.mem_image.mp hw with ⟨x, hxe, rfl⟩
                have hxc : x ≠ c := fun hEq => hc_ne (hEq ▸ hxe)
                exact Finset.mem_insert_of_mem
                  (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨he_sub hxe, by simp [hxc]⟩))
              · exact ⟨(tetFinset t \ {u}).image Fin.castSucc,
                  (hMemTris' _).mpr (Or.inl ⟨t, ht_W, hut, hteq, rfl⟩),
                  Finset.image_subset_image he_sub⟩
            · obtain ⟨c, hc_σ, hcz⟩ := hMissesσ {z} (by simp)
              have hne_zc : z ≠ c := fun hEq => hcz (by simp [hEq])
              refine ⟨Finset.card_pair (Fin.castSucc_ne_last z),
                insert (Fin.last W.n) ((σ \ {c}).image Fin.castSucc),
                (hMemTris' _).mpr (Or.inr ⟨c, hc_σ, rfl⟩), ?_⟩
              exact Finset.insert_subset_iff.mpr
                ⟨Finset.mem_insert_of_mem
                  (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hz_σ, by simp [hne_zc]⟩)),
                 Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)⟩

        have hDisj_Old_New : Disjoint E_old' E_new' := by
          rw [Finset.disjoint_left]
          intro e' he_old he_new
          rcases Finset.mem_image.mp he_old with ⟨e, _, rfl⟩
          rcases Finset.mem_image.mp he_new with ⟨z, _, hEq⟩
          refine hNotLastInCastImg e ?_
          rw [← hEq]; simp

        have hEdgesCard : lkEdgesSet'.card = lkEdgesSet_u.card + 3 := by
          rw [hEdgesEq, Finset.card_union_of_disjoint hDisj_Old_New]
          dsimp only [E_old', E_new']
          rw [Finset.card_image_of_injective _ (Finset.image_injective (Fin.castSucc_injective W.n)),
              Finset.card_image_of_injective _ hSpokeInj, hCard3]

        
        have hStepLift : ∀ {x y : Fin W.n},
            (∃ f ∈ lkTris_u, x ∈ f ∧ y ∈ f) →
            Relation.ReflTransGen (fun a' b' => ∃ f' ∈ lkTris', a' ∈ f' ∧ b' ∈ f')
              (Fin.castSucc x) (Fin.castSucc y) := by
          rintro x y ⟨f, hf_u, hxf, hyf⟩
          rcases List.mem_map.mp hf_u with ⟨t, ht_filt, rfl⟩
          rcases List.mem_filter.mp ht_filt with ⟨ht_W, hut_dec⟩
          have hut : u ∈ tetFinset t := of_decide_eq_true hut_dec
          by_cases hteq : t = t₀
          · rw [hteq, ht₀_sdiff_eq] at hxf hyf
            obtain ⟨c_x, hcx_σ, hcx_nx⟩ := hMissesσ {x} (by simp)
            obtain ⟨c_y, hcy_σ, hcy_ny⟩ := hMissesσ {y} (by simp)
            have hne_x : x ≠ c_x := fun hEq => hcx_nx (by simp [hEq])
            have hne_y : y ≠ c_y := fun hEq => hcy_ny (by simp [hEq])
            have hs1 : ∃ f' ∈ lkTris', Fin.castSucc x ∈ f' ∧ Fin.last W.n ∈ f' :=
              ⟨insert (Fin.last W.n) ((σ \ {c_x}).image Fin.castSucc),
               (hMemTris' _).mpr (Or.inr ⟨c_x, hcx_σ, rfl⟩),
               Finset.mem_insert_of_mem
                 (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hxf, by simp [hne_x]⟩)),
               Finset.mem_insert_self _ _⟩
            have hs2 : ∃ f' ∈ lkTris', Fin.last W.n ∈ f' ∧ Fin.castSucc y ∈ f' :=
              ⟨insert (Fin.last W.n) ((σ \ {c_y}).image Fin.castSucc),
               (hMemTris' _).mpr (Or.inr ⟨c_y, hcy_σ, rfl⟩),
               Finset.mem_insert_self _ _,
               Finset.mem_insert_of_mem
                 (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hyf, by simp [hne_y]⟩))⟩
            exact (Relation.ReflTransGen.single hs1).trans (Relation.ReflTransGen.single hs2)
          · exact Relation.ReflTransGen.single
              ⟨(tetFinset t \ {u}).image Fin.castSucc,
               (hMemTris' _).mpr (Or.inl ⟨t, ht_W, hut, hteq, rfl⟩),
               Finset.mem_image_of_mem _ hxf,
               Finset.mem_image_of_mem _ hyf⟩

        have hWalkLift : ∀ {x y : Fin W.n},
            Relation.ReflTransGen (fun a b => ∃ f ∈ lkTris_u, a ∈ f ∧ b ∈ f) x y →
            Relation.ReflTransGen (fun a' b' => ∃ f' ∈ lkTris', a' ∈ f' ∧ b' ∈ f')
              (Fin.castSucc x) (Fin.castSucc y) := by
          intro x y hRel
          induction hRel with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hstep ih => exact ih.trans (hStepLift hstep)

        have ha₀_in_u : a₀ ∈ lkVerts_u := by
          simp only [lkVerts_u, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨σ, hσ_in_tris_u, ha₀_σ⟩

        have hLastToA0 : Relation.ReflTransGen (fun a' b' => ∃ f' ∈ lkTris', a' ∈ f' ∧ b' ∈ f')
            (Fin.last W.n) (Fin.castSucc a₀) := by
          obtain ⟨c₀, hc₀_σ, hc₀_na⟩ := hMissesσ {a₀} (by simp)
          have hne_a0 : a₀ ≠ c₀ := fun hEq => hc₀_na (by simp [hEq])
          exact Relation.ReflTransGen.single
            ⟨insert (Fin.last W.n) ((σ \ {c₀}).image Fin.castSucc),
             (hMemTris' _).mpr (Or.inr ⟨c₀, hc₀_σ, rfl⟩),
             Finset.mem_insert_self _ _,
             Finset.mem_insert_of_mem
               (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨ha₀_σ, by simp [hne_a0]⟩))⟩

        have hToA0 : ∀ w' ∈ lkVerts',
            Relation.ReflTransGen (fun a' b' => ∃ f' ∈ lkTris', a' ∈ f' ∧ b' ∈ f')
              w' (Fin.castSucc a₀) := by
          intro w' hw'
          rw [hVertsEq] at hw'
          rcases Finset.mem_insert.mp hw' with rfl | hw_img
          · exact hLastToA0
          · rcases Finset.mem_image.mp hw_img with ⟨x, hx_u, rfl⟩
            exact hWalkLift (hConn_u.2 x hx_u a₀ ha₀_in_u)

        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [hVertsEq]; exact Finset.insert_nonempty _ _
        · intro x' hx' y' hy'
          exact (hToA0 x' hx').trans (hSymmWalk' (hToA0 y' hy'))
        · rw [hVertsCard, hEdgesCard, hTrisLen]
          omega

    · 
      have hNoTetH : ∀ t ∈ W.tets, ¬ (h ⊆ tetFinset t) := fun t ht hsub =>
        hh_simp ⟨⟨u, Finset.mem_insert_self u τ⟩, t, ht, hsub⟩
      have hTrisMap : lkTris' = lkTris_u.map (Finset.image Fin.castSucc) := by
        rw [hLkTrisCastEq]
        dsimp only [lkTris_u]
        have hAux : ∀ L : List (Fin W.n × Fin W.n × Fin W.n × Fin W.n),
            (∀ t ∈ L, ¬ (h ⊆ tetFinset t)) →
            L.flatMap (fun t =>
              if u ∈ tetFinset t then
                if h ⊆ tetFinset t then
                  l_τ.map (fun c => (tetFinset t \ {u}).image (rimSubst W.n c))
                else [(tetFinset t \ {u}).image Fin.castSucc]
              else []) =
            ((L.filter (fun t => decide (u ∈ tetFinset t))).map
              (fun t => tetFinset t \ {u})).map (Finset.image Fin.castSucc) := by
          intro L
          induction L with
          | nil => intros; rfl
          | cons t ts ih =>
            intro hno
            have hnht : ¬ (h ⊆ tetFinset t) := hno t List.mem_cons_self
            have hrec := ih (fun s hs => hno s (List.mem_cons_of_mem _ hs))
            by_cases hut : u ∈ tetFinset t <;> simp [hut, hnht, hrec]
        exact hAux W.tets hNoTetH
      exact hInjLink2Transport Fin.castSucc (Fin.castSucc_injective W.n) lkTris_u lkTris' hTrisMap hConn_u

  
  intro v
  refine Fin.lastCases ?_ ?_ v
  · obtain ⟨hConnLast, hChiLast⟩ := hLastLink
    exact ⟨hConnLast, fun _ => hChiLast, fun hNot => absurd hLastBdry hNot⟩
  · intro u
    obtain ⟨hConnCast, hChiEq⟩ := hCastLink u
    obtain ⟨_, hBdry_u, hInt_u⟩ := hValid.2.2.2.2.2.2.2.1 u
    exact ⟨hConnCast,
      fun hBdry' => hChiEq.trans (hBdry_u ((hCastBdryIff u).mp hBdry')),
      fun hNotBdry' => hChiEq.trans (hInt_u (fun hB => hNotBdry' ((hCastBdryIff u).mpr hB)))⟩

