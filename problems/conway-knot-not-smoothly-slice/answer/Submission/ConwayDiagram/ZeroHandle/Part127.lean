import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part126

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cut2ea_bary_sd_vertex_links : ∀ (V : ℕ) (S : List (CombTri V)) (c_m c_p : List (Fin V)),
      IsCut2EOriAnnulus2 V S c_m c_p →
      Cut2EASdLinkSpec V S c_m c_p :=
by
  intro V S c_m c_p hAnn
  rcases hAnn with ⟨_, _, _, hTri_ne, _, _, _, _, _, _, _,
    hDir_nd, hBdry_in, hInt_iff, _, hLinks₀, _⟩

  
  have hNotMemPair : ∀ {α : Type} [DecidableEq α] {u p q : α},
      u ≠ p → u ≠ q → u ∉ ({p, q} : Finset α) := by
    intro α _ u p q hup huq hmem
    rcases Finset.mem_insert.mp hmem with rfl | hq
    · exact hup rfl
    · exact huq (Finset.mem_singleton.mp hq)

  have hFiltPos : ∀ {α : Type} [DecidableEq α] (u : α) (s : Finset α) (tl : List (Finset α)),
      u ∈ s →
      (s :: tl).filter (fun c => decide (u ∈ c)) = s :: tl.filter (fun c => decide (u ∈ c)) := by
    intro α _ u s tl hu
    exact List.filter_cons_of_pos (decide_eq_true hu)

  have hFiltNeg : ∀ {α : Type} [DecidableEq α] (u : α) (s : Finset α) (tl : List (Finset α)),
      u ∉ s →
      (s :: tl).filter (fun c => decide (u ∈ c)) = tl.filter (fun c => decide (u ∈ c)) := by
    intro α _ u s tl hu
    exact List.filter_cons_of_neg (by simpa only [decide_eq_true_eq] using hu)

  have hSdiff1 : ∀ {α : Type} [DecidableEq α] {w x y : α},
      w ≠ x → w ≠ y → ({w, x, y} : Finset α) \ {w} = {x, y} := by
    intro α _ w x y hwx hwy
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨ rfl | rfl | rfl, hzw ⟩
      · exact False.elim (hzw rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), hwx.symm⟩
      · exact ⟨Or.inr (Or.inr rfl), hwy.symm⟩

  have hSdiff2 : ∀ {α : Type} [DecidableEq α] {x w y : α},
      w ≠ x → w ≠ y → ({x, w, y} : Finset α) \ {w} = {x, y} := by
    intro α _ x w y hwx hwy
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨ rfl | rfl | rfl, hzw ⟩
      · exact Or.inl rfl
      · exact False.elim (hzw rfl)
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hwx.symm⟩
      · exact ⟨Or.inr (Or.inr rfl), hwy.symm⟩

  have hSdiff3 : ∀ {α : Type} [DecidableEq α] {x y w : α},
      w ≠ x → w ≠ y → ({x, y, w} : Finset α) \ {w} = {x, y} := by
    intro α _ x y w hwx hwy
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨ rfl | rfl | rfl, hzw ⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact False.elim (hzw rfl)
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hwx.symm⟩
      · exact ⟨Or.inr (Or.inl rfl), hwy.symm⟩

  have hPairEqIff : ∀ {α : Type} [DecidableEq α] {a b u v : α},
      a ≠ b → (({a, b} : Finset α) = {u, v} ↔ (a, b) = (u, v) ∨ (b, a) = (u, v)) := by
    intro α _ a b u v hab_ne
    constructor
    · intro heq
      have ha_mem : a ∈ ({u, v} : Finset α) := by
        rw [← heq]; exact Finset.mem_insert_self a {b}
      have hb_mem : b ∈ ({u, v} : Finset α) := by
        rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      rcases Finset.mem_insert.mp ha_mem with rfl | ha_v
      · rcases Finset.mem_insert.mp hb_mem with rfl | hb_v
        · exact False.elim (hab_ne rfl)
        · exact Or.inl (Prod.ext rfl (Finset.mem_singleton.mp hb_v))
      · have ha_eq : a = v := Finset.mem_singleton.mp ha_v
        rcases Finset.mem_insert.mp hb_mem with rfl | hb_v
        · exact Or.inr (Prod.ext rfl ha_eq)
        · exact False.elim (hab_ne (ha_eq.trans (Finset.mem_singleton.mp hb_v).symm))
    · rintro (h | h)
      · rw [Prod.mk.injEq] at h; rw [h.1, h.2]
      · rw [Prod.mk.injEq] at h; rw [← h.1, ← h.2, Finset.pair_comm]

  have hStepMiss : ∀ {n : ℕ} (w a b c : Fin n) (tl : List (CombTri n)),
      w ≠ a → w ≠ b → w ≠ c →
      (((a, b, c) :: tl).filter (fun t => decide (w ∈ dTriFinset t))).map
        (fun t => dTriFinset t \ {w}) =
      (tl.filter (fun t => decide (w ∈ dTriFinset t))).map (fun t => dTriFinset t \ {w}) := by
    intro n w a b c tl h1 h2 h3
    have hnot : w ∉ dTriFinset (a, b, c) := by
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h1, h2, h3⟩
    rw [@List.filter_cons_of_neg _ (fun t : CombTri n => decide (w ∈ dTriFinset t)) (a, b, c) tl
      (by simpa only [decide_eq_true_eq] using hnot)]

  have hStepHit1 : ∀ {n : ℕ} (w a b c : Fin n) (tl : List (CombTri n)),
      w = a → w ≠ b → w ≠ c →
      (((a, b, c) :: tl).filter (fun t => decide (w ∈ dTriFinset t))).map
        (fun t => dTriFinset t \ {w}) =
      ({b, c} : Finset (Fin n)) ::
        (tl.filter (fun t => decide (w ∈ dTriFinset t))).map (fun t => dTriFinset t \ {w}) := by
    intro n w a b c tl hw1 h2 h3
    have hmem : w ∈ dTriFinset (a, b, c) := by
      rw [hw1]; exact Finset.mem_insert_self _ _
    rw [@List.filter_cons_of_pos _ (fun t : CombTri n => decide (w ∈ dTriFinset t)) (a, b, c) tl
      (decide_eq_true hmem), List.map_cons]
    have hs : dTriFinset (a, b, c) \ {w} = {b, c} := by
      dsimp only [dTriFinset]
      rw [← hw1]
      exact hSdiff1 h2 h3
    rw [hs]

  have hStepHit2 : ∀ {n : ℕ} (w a b c : Fin n) (tl : List (CombTri n)),
      w ≠ a → w = b → w ≠ c →
      (((a, b, c) :: tl).filter (fun t => decide (w ∈ dTriFinset t))).map
        (fun t => dTriFinset t \ {w}) =
      ({a, c} : Finset (Fin n)) ::
        (tl.filter (fun t => decide (w ∈ dTriFinset t))).map (fun t => dTriFinset t \ {w}) := by
    intro n w a b c tl h1 hw2 h3
    have hmem : w ∈ dTriFinset (a, b, c) := by
      rw [hw2]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    rw [@List.filter_cons_of_pos _ (fun t : CombTri n => decide (w ∈ dTriFinset t)) (a, b, c) tl
      (decide_eq_true hmem), List.map_cons]
    have hs : dTriFinset (a, b, c) \ {w} = {a, c} := by
      dsimp only [dTriFinset]
      rw [← hw2]
      exact hSdiff2 h1 h3
    rw [hs]

  have hStepHit3 : ∀ {n : ℕ} (w a b c : Fin n) (tl : List (CombTri n)),
      w ≠ a → w ≠ b → w = c →
      (((a, b, c) :: tl).filter (fun t => decide (w ∈ dTriFinset t))).map
        (fun t => dTriFinset t \ {w}) =
      ({a, b} : Finset (Fin n)) ::
        (tl.filter (fun t => decide (w ∈ dTriFinset t))).map (fun t => dTriFinset t \ {w}) := by
    intro n w a b c tl h1 h2 hw3
    have hmem : w ∈ dTriFinset (a, b, c) := by
      rw [hw3]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rw [@List.filter_cons_of_pos _ (fun t : CombTri n => decide (w ∈ dTriFinset t)) (a, b, c) tl
      (decide_eq_true hmem), List.map_cons]
    have hs : dTriFinset (a, b, c) \ {w} = {a, b} := by
      dsimp only [dTriFinset]
      rw [← hw3]
      exact hSdiff3 h1 h2
    rw [hs]

  have hFlatMapSingle : ∀ {α β : Type} (l : List α) (g : α → List β) (x : α),
      l.Nodup → x ∈ l → (∀ y ∈ l, y ≠ x → g y = []) → l.flatMap g = g x := by
    intro α β l g x hl hx hzero
    induction l with
    | nil => cases hx
    | cons a tl ih =>
      obtain ⟨ha_not, htl_nd⟩ := List.nodup_cons.mp hl
      rw [List.flatMap_cons]
      by_cases hax : a = x
      · subst hax
        have htl_nil : tl.flatMap g = [] :=
          List.flatMap_eq_nil_iff.mpr fun y hy =>
            hzero y (List.mem_cons_of_mem a hy) (fun h => ha_not (h ▸ hy))
        rw [htl_nil, List.append_nil]
      · have hx_tl : x ∈ tl := by
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact False.elim (hax rfl)
          · exact hmem
        rw [hzero a (List.mem_cons_self ..) hax, List.nil_append]
        exact ih htl_nd hx_tl (fun y hy => hzero y (List.mem_cons_of_mem a hy))

  have hFlatMapTwo : ∀ {α β : Type} (l : List α) (g : α → List β) (x₁ x₂ : α),
      l.Nodup → x₁ ∈ l → x₂ ∈ l → x₁ ≠ x₂ →
      (∀ y ∈ l, y ≠ x₁ → y ≠ x₂ → g y = []) →
      (l.flatMap g).Perm (g x₁ ++ g x₂) := by
    intro α β l g x₁ x₂ hl hx₁ hx₂ hne hzero
    induction l with
    | nil => cases hx₁
    | cons a tl ih =>
      obtain ⟨ha_not, htl_nd⟩ := List.nodup_cons.mp hl
      rw [List.flatMap_cons]
      by_cases ha1 : a = x₁
      · subst ha1
        have hx2_tl : x₂ ∈ tl := by
          rcases List.mem_cons.mp hx₂ with rfl | hm
          · exact False.elim (hne rfl)
          · exact hm
        have htl_eq : tl.flatMap g = g x₂ :=
          hFlatMapSingle tl g x₂ htl_nd hx2_tl fun y hy hy2 =>
            hzero y (List.mem_cons_of_mem a hy) (fun h => ha_not (h ▸ hy)) hy2
        rw [htl_eq]
      · by_cases ha2 : a = x₂
        · subst ha2
          have hx1_tl : x₁ ∈ tl := by
            rcases List.mem_cons.mp hx₁ with rfl | hm
            · exact False.elim (hne.symm rfl)
            · exact hm
          have htl_eq : tl.flatMap g = g x₁ :=
            hFlatMapSingle tl g x₁ htl_nd hx1_tl fun y hy hy1 =>
              hzero y (List.mem_cons_of_mem a hy) hy1 (fun h => ha_not (h ▸ hy))
          rw [htl_eq]
          exact List.perm_append_comm
        · have hx1_tl : x₁ ∈ tl := by
            rcases List.mem_cons.mp hx₁ with rfl | hm
            · exact False.elim (ha1 rfl)
            · exact hm
          have hx2_tl : x₂ ∈ tl := by
            rcases List.mem_cons.mp hx₂ with rfl | hm
            · exact False.elim (ha2 rfl)
            · exact hm
          rw [hzero a (List.mem_cons_self ..) ha1 ha2, List.nil_append]
          exact ih htl_nd hx1_tl hx2_tl (fun y hy => hzero y (List.mem_cons_of_mem a hy))

  have hFlatMapFilter : ∀ {α β : Type} (l : List α) (p : α → Bool) (g : α → List β),
      (∀ x ∈ l, p x = false → g x = []) →
      (l.filter p).flatMap g = l.flatMap g := by
    intro α β l p g hzero
    induction l with
    | nil => rfl
    | cons a tl ih =>
      rw [List.flatMap_cons]
      cases hp : p a
      · rw [List.filter_cons_of_neg (by simp [hp]),
            hzero a (List.mem_cons_self ..) hp, List.nil_append]
        exact ih (fun x hx => hzero x (List.mem_cons_of_mem a hx))
      · rw [List.filter_cons_of_pos hp, List.flatMap_cons,
            ih (fun x hx => hzero x (List.mem_cons_of_mem a hx))]

  have hLenFlatMap01 : ∀ {α β : Type} (l : List α) (p : α → Bool) (g : α → List β),
      (∀ x ∈ l, p x = true → (g x).length = 1) →
      (∀ x ∈ l, p x = false → g x = []) →
      (l.flatMap g).length = (l.filter p).length := by
    intro α β l p g h1 h0
    induction l with
    | nil => rfl
    | cons a tl ih =>
      rw [List.flatMap_cons, List.length_append]
      cases hp : p a
      · rw [List.filter_cons_of_neg (by simp [hp]),
            h0 a (List.mem_cons_self ..) hp, List.length_nil, Nat.zero_add]
        exact ih (fun x hx => h1 x (List.mem_cons_of_mem a hx))
          (fun x hx => h0 x (List.mem_cons_of_mem a hx))
      · rw [List.filter_cons_of_pos hp, List.length_cons,
            h1 a (List.mem_cons_self ..) hp,
            ih (fun x hx => h1 x (List.mem_cons_of_mem a hx))
               (fun x hx => h0 x (List.mem_cons_of_mem a hx))]
        omega

  have hUniqueNodupFlatMap : ∀ {α β : Type} (l : List α) (f : α → List β) (d : β) (x y : α),
      l.Nodup → (l.flatMap f).Nodup → x ∈ l → y ∈ l → d ∈ f x → d ∈ f y → x = y := by
    intro α β l f d x y hl hfl hx hy hdx hdy
    induction l with
    | nil => cases hx
    | cons a tl ih =>
      obtain ⟨ha_not, htl_nd⟩ := List.nodup_cons.mp hl
      rw [List.flatMap_cons] at hfl
      obtain ⟨_, htl_fl, hdisj⟩ := List.nodup_append.mp hfl
      rcases List.mem_cons.mp hx with rfl | hx_tl
      · rcases List.mem_cons.mp hy with rfl | hy_tl
        · rfl
        · exact False.elim (hdisj d hdx d (List.mem_flatMap.mpr ⟨y, hy_tl, hdy⟩) rfl)
      · rcases List.mem_cons.mp hy with rfl | hy_tl
        · exact False.elim (hdisj d hdy d (List.mem_flatMap.mpr ⟨x, hx_tl, hdx⟩) rfl)
        · exact ih htl_nd htl_fl hx_tl hy_tl

  have hConnOfRoot : ∀ {n : ℕ} (verts : Finset (Fin n)) (cells : List (Finset (Fin n)))
      (u₀ : Fin n),
      u₀ ∈ verts →
      (∀ v ∈ verts, Relation.ReflTransGen (fun x y => ∃ c ∈ cells, x ∈ c ∧ y ∈ c) u₀ v) →
      IsSimpleGraphConn verts cells := by
    intro n verts cells u₀ hu₀ hreach
    have : Std.Symm (fun x y : Fin n => ∃ c ∈ cells, x ∈ c ∧ y ∈ c) :=
      ⟨fun _ _ ⟨c, hc, hx, hy⟩ => ⟨c, hc, hy, hx⟩⟩
    refine ⟨⟨u₀, hu₀⟩, fun u hu v hv => ?_⟩
    have hu_sym : Relation.ReflTransGen (fun x y => ∃ c ∈ cells, x ∈ c ∧ y ∈ c) u u₀ :=
      (@Relation.ReflTransGen.stdSymm (Fin n) _ _).symm u₀ u (hreach u hu)
    exact hu_sym.trans (hreach v hv)

  have hEdgeStep : ∀ {n : ℕ} (cells : List (Finset (Fin n))) (a b : Fin n) (s : Finset (Fin n)),
      s ∈ cells → a ∈ s → b ∈ s →
      Relation.ReflTransGen (fun x y => ∃ c ∈ cells, x ∈ c ∧ y ∈ c) a b := by
    intro n cells a b s hs ha hb
    exact Relation.ReflTransGen.single ⟨s, hs, ha, hb⟩

  
  let E_L := cut2eabUndirEdgeList S
  let V' := cut2eabSdNumVerts V S
  let S' := cut2eabSdTris S
  let F'_std := S'.map dTriFinset
  let c_m' := cut2eabLiftCycle S c_m
  let c_p' := cut2eabLiftCycle S c_p
  let bdryDir := cut2eCycleDirEdges c_p ++ (cut2eCycleDirEdges c_m).map Prod.swap
  let triDir : CombTri V → List (Fin V × Fin V) :=
    fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]

  have hEL_nd : E_L.Nodup := List.nodup_dedup _

  have hS_eq_finRange : (List.finRange S.length).map (fun j => S[j.val]'j.isLt) = S := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_finRange]
    · intro n hn1 hn2
      simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]

  have hCombDir_eq : combDirEdges S =
      (List.finRange S.length).flatMap (fun j => triDir (S[j.val]'j.isLt)) := by
    change S.flatMap triDir = _
    conv_lhs => rw [← hS_eq_finRange]
    rw [List.flatMap_map]

  have hDir_ne : ∀ d ∈ combDirEdges S, d.1 ≠ d.2 := by
    intro d hd
    rcases List.mem_flatMap.mp hd with ⟨τ, hτ, hd_τ⟩
    obtain ⟨h12, h23, h31⟩ := hTri_ne τ hτ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_τ
    rcases hd_τ with rfl | rfl | rfl
    · exact h12
    · exact h23
    · exact h31

  have hUndir_ne : ∀ a b : Fin V, cut2eabHasUndirEdge S a b → a ≠ b := by
    intro a b hab
    rcases hab with h | h
    · exact hDir_ne (a, b) h
    · exact (hDir_ne (b, a) h).symm

  have hMinMax_symm : ∀ x y : Fin V, fc1tpbMinMaxPair x y = fc1tpbMinMaxPair y x := by
    intro x y
    unfold fc1tpbMinMaxPair
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · have hnot : ¬ (y < x) := lt_asymm hlt
      simp only [hlt, hnot, ↓reduceIte]
    · simp only [lt_irrefl, ↓reduceIte]
    · have hnot : ¬ (x < y) := lt_asymm hgt
      simp only [hgt, hnot, ↓reduceIte]

  have hEdge_symm : ∀ x y : Fin V, cut2eabEdgeVert S x y = cut2eabEdgeVert S y x := by
    intro x y
    simp only [cut2eabEdgeVert, hMinMax_symm x y]

  have hEdge_lt_all : ∀ x y : Fin V, (cut2eabEdgeVert S x y).val < V + E_L.length := by
    intro x y
    unfold cut2eabEdgeVert
    dsimp only
    split_ifs with h
    · change V + (cut2eabUndirEdgeList S).idxOf (fc1tpbMinMaxPair x y) < V + E_L.length
      dsimp only [E_L]
      omega
    · have hp : (fc1tpbMinMaxPair x y).1.val < V := (fc1tpbMinMaxPair x y).1.isLt
      change (fc1tpbMinMaxPair x y).1.val < V + E_L.length
      omega

  have hOrig_inj : ∀ x y : Fin V, cut2eabOrigVert S x = cut2eabOrigVert S y ↔ x = y := by
    intro x y
    simp only [cut2eabOrigVert, Fin.ext_iff]

  have hFace_inj : ∀ i j : Fin S.length,
      cut2eabFaceVert S i = cut2eabFaceVert S j ↔ i = j := by
    intro i j
    simp only [cut2eabFaceVert, Fin.ext_iff]
    omega

  have hOrig_ne_face : ∀ (x : Fin V) (i : Fin S.length),
      cut2eabOrigVert S x ≠ cut2eabFaceVert S i := by
    intro x i hEq
    have hv : (cut2eabOrigVert S x).val = (cut2eabFaceVert S i).val := congrArg Fin.val hEq
    have hx := x.isLt
    dsimp only [cut2eabOrigVert, cut2eabFaceVert] at hv
    omega

  have hEdge_ne_face : ∀ (x y : Fin V) (i : Fin S.length),
      cut2eabEdgeVert S x y ≠ cut2eabFaceVert S i := by
    intro x y i hEq
    have hv : (cut2eabEdgeVert S x y).val = (cut2eabFaceVert S i).val := congrArg Fin.val hEq
    have hlt := hEdge_lt_all x y
    dsimp only [cut2eabFaceVert, E_L] at hv hlt
    omega

  have hMinMax_mem : ∀ a b : Fin V, cut2eabHasUndirEdge S a b →
      (fc1tpbMinMaxPair a b).1 < (fc1tpbMinMaxPair a b).2 ∧
      ({(fc1tpbMinMaxPair a b).1, (fc1tpbMinMaxPair a b).2} : Finset (Fin V)) = {a, b} ∧
      fc1tpbMinMaxPair a b ∈ E_L := by
    intro a b hab
    have hne : a ≠ b := hUndir_ne a b hab
    have hmem : fc1tpbMinMaxPair a b ∈ E_L := by
      refine List.mem_dedup.mpr (List.mem_map.mpr ?_)
      rcases hab with h | h
      · exact ⟨(a, b), h, rfl⟩
      · exact ⟨(b, a), h, hMinMax_symm b a⟩
    unfold fc1tpbMinMaxPair at hmem ⊢
    by_cases hlt : a < b
    · have hpair : (if a < b then (a, b) else (b, a)) = (a, b) := by
        simp only [hlt, ↓reduceIte]
      rw [hpair] at hmem ⊢
      exact ⟨hlt, rfl, hmem⟩
    · have hgt : b < a := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      have hpair : (if a < b then (a, b) else (b, a)) = (b, a) := by
        simp only [hlt, ↓reduceIte]
      rw [hpair] at hmem ⊢
      exact ⟨hgt, Finset.pair_comm b a, hmem⟩

  have hEdge_tier : ∀ a b : Fin V, cut2eabHasUndirEdge S a b →
      (cut2eabEdgeVert S a b).val = V + E_L.idxOf (fc1tpbMinMaxPair a b) ∧
      V ≤ (cut2eabEdgeVert S a b).val ∧
      (cut2eabEdgeVert S a b).val < V + E_L.length := by
    intro a b hab
    obtain ⟨_, _, hmem⟩ := hMinMax_mem a b hab
    have hidx : E_L.idxOf (fc1tpbMinMaxPair a b) < E_L.length :=
      List.idxOf_lt_length_of_mem hmem
    have hval : (cut2eabEdgeVert S a b).val = V + E_L.idxOf (fc1tpbMinMaxPair a b) := by
      have hidx' : (cut2eabUndirEdgeList S).idxOf (fc1tpbMinMaxPair a b) <
          (cut2eabUndirEdgeList S).length := hidx
      unfold cut2eabEdgeVert
      simp only [hidx', ↓reduceDIte]
      rfl
    exact ⟨hval, by omega, by omega⟩

  have hOrig_ne_edge : ∀ (x a b : Fin V), cut2eabHasUndirEdge S a b →
      cut2eabOrigVert S x ≠ cut2eabEdgeVert S a b := by
    intro x a b hab hEq
    have hv : (cut2eabOrigVert S x).val = (cut2eabEdgeVert S a b).val := congrArg Fin.val hEq
    have hx := x.isLt
    have hge := (hEdge_tier a b hab).2.1
    dsimp only [cut2eabOrigVert] at hv
    omega

  have hEdge_inj : ∀ a₁ b₁ a₂ b₂ : Fin V,
      cut2eabHasUndirEdge S a₁ b₁ → cut2eabHasUndirEdge S a₂ b₂ →
      (cut2eabEdgeVert S a₁ b₁ = cut2eabEdgeVert S a₂ b₂ ↔
        ({a₁, b₁} : Finset (Fin V)) = {a₂, b₂}) := by
    intro a₁ b₁ a₂ b₂ hab₁ hab₂
    obtain ⟨hlt₁, hset₁, hmem₁⟩ := hMinMax_mem a₁ b₁ hab₁
    obtain ⟨hlt₂, hset₂, hmem₂⟩ := hMinMax_mem a₂ b₂ hab₂
    obtain ⟨hval₁, _, _⟩ := hEdge_tier a₁ b₁ hab₁
    obtain ⟨hval₂, _, _⟩ := hEdge_tier a₂ b₂ hab₂
    have hidx₁ : E_L.idxOf (fc1tpbMinMaxPair a₁ b₁) < E_L.length :=
      List.idxOf_lt_length_of_mem hmem₁
    have hidx₂ : E_L.idxOf (fc1tpbMinMaxPair a₂ b₂) < E_L.length :=
      List.idxOf_lt_length_of_mem hmem₂
    constructor
    · intro hEq
      have hv : (cut2eabEdgeVert S a₁ b₁).val = (cut2eabEdgeVert S a₂ b₂).val :=
        congrArg Fin.val hEq
      have hidx_eq : E_L.idxOf (fc1tpbMinMaxPair a₁ b₁) = E_L.idxOf (fc1tpbMinMaxPair a₂ b₂) := by
        omega
      have hp_eq : fc1tpbMinMaxPair a₁ b₁ = fc1tpbMinMaxPair a₂ b₂ := by
        calc fc1tpbMinMaxPair a₁ b₁
            = E_L[E_L.idxOf (fc1tpbMinMaxPair a₁ b₁)]'hidx₁ := (List.getElem_idxOf hidx₁).symm
          _ = E_L[E_L.idxOf (fc1tpbMinMaxPair a₂ b₂)]'hidx₂ := by simp only [hidx_eq]
          _ = fc1tpbMinMaxPair a₂ b₂ := List.getElem_idxOf hidx₂
      rw [← hset₁, ← hset₂, hp_eq]
    · intro hset_eq
      let p₁ := fc1tpbMinMaxPair a₁ b₁
      let p₂ := fc1tpbMinMaxPair a₂ b₂
      have hp_set : ({p₁.1, p₁.2} : Finset (Fin V)) = {p₂.1, p₂.2} :=
        hset₁.trans (hset_eq.trans hset₂.symm)
      have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin V)) := by
        rw [← hp_set]; exact Finset.mem_insert_self _ _
      have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin V)) := by
        rw [← hp_set]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hm3 : p₂.1 ∈ ({p₁.1, p₁.2} : Finset (Fin V)) := by
        rw [hp_set]; exact Finset.mem_insert_self _ _
      have hm4 : p₂.2 ∈ ({p₁.1, p₁.2} : Finset (Fin V)) := by
        rw [hp_set]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hm3 hm4
      have hlt1_v : p₁.1.val < p₁.2.val := hlt₁
      have hlt2_v : p₂.1.val < p₂.2.val := hlt₂
      have hc1 : p₁.1.val = p₂.1.val ∨ p₁.1.val = p₂.2.val :=
        hm1.imp (congrArg Fin.val) (congrArg Fin.val)
      have hc2 : p₁.2.val = p₂.1.val ∨ p₁.2.val = p₂.2.val :=
        hm2.imp (congrArg Fin.val) (congrArg Fin.val)
      have hc3 : p₂.1.val = p₁.1.val ∨ p₂.1.val = p₁.2.val :=
        hm3.imp (congrArg Fin.val) (congrArg Fin.val)
      have hc4 : p₂.2.val = p₁.1.val ∨ p₂.2.val = p₁.2.val :=
        hm4.imp (congrArg Fin.val) (congrArg Fin.val)
      have hp_eq : p₁ = p₂ :=
        Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      apply Fin.ext
      rw [hval₁, hval₂]
      change V + E_L.idxOf p₁ = V + E_L.idxOf p₂
      rw [hp_eq]

  
  have hLiftCyc_iff : ∀ (C : List (Fin V)) (w : Fin V'),
      w ∈ cut2eabLiftCycle S C ↔
        ∃ k : Fin C.length,
          w = cut2eabOrigVert S (C[k.val]'k.isLt) ∨
          w = cut2eabEdgeVert S (C[k.val]'k.isLt)
                (C[(k.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) := by
    intro C w
    unfold cut2eabLiftCycle
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false]

  have hCm_edges : ∀ k : Fin c_m.length,
      cut2eabHasUndirEdge S (c_m[k.val]'k.isLt)
        (c_m[(k.val + 1) % c_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) := by
    intro k
    let u := c_m[k.val]'k.isLt
    let z := c_m[(k.val + 1) % c_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    have hmem_cyc : (u, z) ∈ cut2eCycleDirEdges c_m :=
      List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩
    have hmem_swap : (z, u) ∈ (cut2eCycleDirEdges c_m).map Prod.swap :=
      List.mem_map.mpr ⟨(u, z), hmem_cyc, rfl⟩
    exact Or.inr (hBdry_in (z, u) (List.mem_append_right _ hmem_swap)).1

  have hCp_edges : ∀ k : Fin c_p.length,
      cut2eabHasUndirEdge S (c_p[k.val]'k.isLt)
        (c_p[(k.val + 1) % c_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) := by
    intro k
    let u := c_p[k.val]'k.isLt
    let z := c_p[(k.val + 1) % c_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    have hmem_cyc : (u, z) ∈ cut2eCycleDirEdges c_p :=
      List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩
    exact Or.inl (hBdry_in (u, z) (List.mem_append_left _ hmem_cyc)).1

  have hFace_not_lift : ∀ (C : List (Fin V)) (i : Fin S.length),
      cut2eabFaceVert S i ∉ cut2eabLiftCycle S C := by
    intro C i hmem
    rcases (hLiftCyc_iff C (cut2eabFaceVert S i)).mp hmem with ⟨k, h1 | h2⟩
    · exact hOrig_ne_face _ i h1.symm
    · exact hEdge_ne_face _ _ i h2.symm

  have hOrig_mem_lift : ∀ (C : List (Fin V))
      (hC_edges : ∀ k : Fin C.length,
        cut2eabHasUndirEdge S (C[k.val]'k.isLt)
          (C[(k.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))))
      (v₀ : Fin V),
      cut2eabOrigVert S v₀ ∈ cut2eabLiftCycle S C ↔ v₀ ∈ C := by
    intro C hC_edges v₀
    rw [hLiftCyc_iff, List.mem_iff_getElem]
    constructor
    · rintro ⟨k, h1 | h2⟩
      · exact ⟨k.val, k.isLt, ((hOrig_inj v₀ _).mp h1).symm⟩
      · exact False.elim (hOrig_ne_edge v₀ _ _ (hC_edges k) h2)
    · rintro ⟨n, hn, hEq⟩
      exact ⟨⟨n, hn⟩, Or.inl (congrArg (cut2eabOrigVert S) hEq.symm)⟩

  have hEdge_mem_bdry_iff : ∀ a b : Fin V, cut2eabHasUndirEdge S a b →
      ((cut2eabEdgeVert S a b ∈ c_m' ∨ cut2eabEdgeVert S a b ∈ c_p') ↔
        ((a, b) ∈ bdryDir ∨ (b, a) ∈ bdryDir)) := by
    intro a b hab
    have hab_ne : a ≠ b := hUndir_ne a b hab
    have hCp_iff : cut2eabEdgeVert S a b ∈ c_p' ↔
        ((a, b) ∈ cut2eCycleDirEdges c_p ∨ (b, a) ∈ cut2eCycleDirEdges c_p) := by
      rw [hLiftCyc_iff]
      constructor
      · rintro ⟨k, h1 | h2⟩
        · exact False.elim (hOrig_ne_edge _ a b hab h1.symm)
        · have hpair := (hEdge_inj a b _ _ hab (hCp_edges k)).mp h2
          rcases (hPairEqIff hab_ne).mp hpair with heq | heq
          · exact Or.inl (heq ▸ List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
          · exact Or.inr (heq ▸ List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
      · rintro (hmem | hmem)
        · rcases List.mem_map.mp hmem with ⟨k, _, heq⟩
          refine ⟨k, Or.inr ((hEdge_inj a b _ _ hab (hCp_edges k)).mpr ?_)⟩
          exact (hPairEqIff hab_ne).mpr (Or.inl heq.symm)
        · rcases List.mem_map.mp hmem with ⟨k, _, heq⟩
          refine ⟨k, Or.inr ((hEdge_inj a b _ _ hab (hCp_edges k)).mpr ?_)⟩
          exact (hPairEqIff hab_ne).mpr (Or.inr heq.symm)
    have hCm_iff : cut2eabEdgeVert S a b ∈ c_m' ↔
        ((a, b) ∈ (cut2eCycleDirEdges c_m).map Prod.swap ∨
         (b, a) ∈ (cut2eCycleDirEdges c_m).map Prod.swap) := by
      rw [hLiftCyc_iff]
      constructor
      · rintro ⟨k, h1 | h2⟩
        · exact False.elim (hOrig_ne_edge _ a b hab h1.symm)
        · have hpair := (hEdge_inj a b _ _ hab (hCm_edges k)).mp h2
          rcases (hPairEqIff hab_ne).mp hpair with heq | heq
          · right
            refine List.mem_map.mpr ⟨(a, b), ?_, rfl⟩
            exact heq ▸ List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩
          · left
            refine List.mem_map.mpr ⟨(b, a), ?_, rfl⟩
            exact heq ▸ List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩
      · rintro (hmem | hmem)
        · rcases List.mem_map.mp hmem with ⟨p, hp, hswap⟩
          rcases List.mem_map.mp hp with ⟨k, _, hk⟩
          have heq : (b, a) = (c_m[k.val]'k.isLt,
              c_m[(k.val + 1) % c_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) := by
            have hp_eq : p = (b, a) := by
              rcases p with ⟨p1, p2⟩
              simp only [Prod.swap, Prod.mk.injEq] at hswap
              exact Prod.ext hswap.2 hswap.1
            exact hp_eq ▸ hk.symm
          refine ⟨k, Or.inr ((hEdge_inj a b _ _ hab (hCm_edges k)).mpr ?_)⟩
          exact (hPairEqIff hab_ne).mpr (Or.inr heq)
        · rcases List.mem_map.mp hmem with ⟨p, hp, hswap⟩
          rcases List.mem_map.mp hp with ⟨k, _, hk⟩
          have heq : (a, b) = (c_m[k.val]'k.isLt,
              c_m[(k.val + 1) % c_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) := by
            have hp_eq : p = (a, b) := by
              rcases p with ⟨p1, p2⟩
              simp only [Prod.swap, Prod.mk.injEq] at hswap
              exact Prod.ext hswap.2 hswap.1
            exact hp_eq ▸ hk.symm
          refine ⟨k, Or.inr ((hEdge_inj a b _ _ hab (hCm_edges k)).mpr ?_)⟩
          exact (hPairEqIff hab_ne).mpr (Or.inl heq)
    dsimp only [bdryDir]
    simp only [hCm_iff, hCp_iff, List.mem_append]
    tauto

  
  let blockTris : Fin S.length → List (CombTri V') := fun j =>
    let t := S[j.val]'j.isLt
    let va := cut2eabOrigVert S t.1
    let vb := cut2eabOrigVert S t.2.1
    let vc := cut2eabOrigVert S t.2.2
    let eab := cut2eabEdgeVert S t.1 t.2.1
    let ebc := cut2eabEdgeVert S t.2.1 t.2.2
    let eca := cut2eabEdgeVert S t.2.2 t.1
    let fj := cut2eabFaceVert S j
    [(va, eab, fj), (eab, vb, fj), (vb, ebc, fj),
     (ebc, vc, fj), (vc, eca, fj), (eca, va, fj)]

  let blockLk : Fin V' → Fin S.length → List (Finset (Fin V')) := fun w j =>
    ((blockTris j).filter (fun τ => decide (w ∈ dTriFinset τ))).map (fun τ => dTriFinset τ \ {w})

  have hLkEdges_eq : ∀ w : Fin V',
      ((F'_std.filter (fun f => decide (w ∈ f))).map (fun f => f \ {w})) =
        (List.finRange S.length).flatMap (blockLk w) := by
    intro w
    change (((S'.map dTriFinset).filter (fun f => decide (w ∈ f))).map (fun f => f \ {w})) = _
    rw [List.filter_map, List.map_map]
    change ((S'.filter (fun τ => decide (w ∈ dTriFinset τ))).map
      (fun τ => dTriFinset τ \ {w})) = _
    change ((((List.finRange S.length).flatMap blockTris).filter
      (fun τ => decide (w ∈ dTriFinset τ))).map (fun τ => dTriFinset τ \ {w})) = _
    rw [List.filter_flatMap, List.map_flatMap]

  have hBlockEdges : ∀ j : Fin S.length,
      let t := S[j.val]'j.isLt
      cut2eabHasUndirEdge S t.1 t.2.1 ∧
      cut2eabHasUndirEdge S t.2.1 t.2.2 ∧
      cut2eabHasUndirEdge S t.2.2 t.1 := by
    intro j
    dsimp only
    have ht : S[j.val]'j.isLt ∈ S := List.getElem_mem j.isLt
    exact ⟨Or.inl (List.mem_flatMap.mpr ⟨S[j.val]'j.isLt, ht, by simp⟩),
           Or.inl (List.mem_flatMap.mpr ⟨S[j.val]'j.isLt, ht, by simp⟩),
           Or.inl (List.mem_flatMap.mpr ⟨S[j.val]'j.isLt, ht, by simp⟩)⟩

  have hBlockEdgeNe : ∀ j : Fin S.length,
      let t := S[j.val]'j.isLt
      cut2eabEdgeVert S t.1 t.2.1 ≠ cut2eabEdgeVert S t.2.1 t.2.2 ∧
      cut2eabEdgeVert S t.2.1 t.2.2 ≠ cut2eabEdgeVert S t.2.2 t.1 ∧
      cut2eabEdgeVert S t.2.2 t.1 ≠ cut2eabEdgeVert S t.1 t.2.1 := by
    intro j
    dsimp only
    let t := S[j.val]'j.isLt
    obtain ⟨hab, hbc, hca⟩ := hTri_ne t (List.getElem_mem j.isLt)
    obtain ⟨hu_ab, hu_bc, hu_ca⟩ := hBlockEdges j
    refine ⟨?_, ?_, ?_⟩
    · intro hEq
      have hp := (hEdge_inj t.1 t.2.1 t.2.1 t.2.2 hu_ab hu_bc).mp hEq
      rcases (hPairEqIff hab).mp hp with h | h
      · rw [Prod.mk.injEq] at h; exact hab h.1
      · rw [Prod.mk.injEq] at h; exact hca h.2.symm
    · intro hEq
      have hp := (hEdge_inj t.2.1 t.2.2 t.2.2 t.1 hu_bc hu_ca).mp hEq
      rcases (hPairEqIff hbc).mp hp with h | h
      · rw [Prod.mk.injEq] at h; exact hbc h.1
      · rw [Prod.mk.injEq] at h; exact hab h.2.symm
    · intro hEq
      have hp := (hEdge_inj t.2.2 t.1 t.1 t.2.1 hu_ca hu_ab).mp hEq
      rcases (hPairEqIff hca).mp hp with h | h
      · rw [Prod.mk.injEq] at h; exact hca h.1
      · rw [Prod.mk.injEq] at h; exact hbc h.2.symm

  
  
  
  have hFaceLink : ∀ i : Fin S.length,
      let w := cut2eabFaceVert S i
      let lkEdges := (F'_std.filter (fun f => decide (w ∈ f))).map (fun f => f \ {w})
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      IsSimpleGraphConn lkVerts lkEdges ∧
      ((w ∈ c_m' ∨ w ∈ c_p') →
        (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ lkVerts,
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
      ((w ∉ c_m' ∧ w ∉ c_p') →
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
    intro i
    dsimp only
    let w := cut2eabFaceVert S i
    let lkEdges := (F'_std.filter (fun f => decide (w ∈ f))).map (fun f => f \ {w})
    let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
    let t := S[i.val]'i.isLt
    let va := cut2eabOrigVert S t.1
    let vb := cut2eabOrigVert S t.2.1
    let vc := cut2eabOrigVert S t.2.2
    let eab := cut2eabEdgeVert S t.1 t.2.1
    let ebc := cut2eabEdgeVert S t.2.1 t.2.2
    let eca := cut2eabEdgeVert S t.2.2 t.1
    obtain ⟨hab, hbc, hca⟩ := hTri_ne t (List.getElem_mem i.isLt)
    obtain ⟨hu_ab, hu_bc, hu_ca⟩ := hBlockEdges i
    obtain ⟨he_ab_bc, he_bc_ca, he_ca_ab⟩ := hBlockEdgeNe i
    have hva_vb : va ≠ vb := fun h => hab ((hOrig_inj _ _).mp h)
    have hvb_vc : vb ≠ vc := fun h => hbc ((hOrig_inj _ _).mp h)
    have hvc_va : vc ≠ va := fun h => hca ((hOrig_inj _ _).mp h)
    have hBlock_other : ∀ j ∈ List.finRange S.length, j ≠ i → blockLk w j = [] := by
      intro j _ hji
      have hwfj : w ≠ cut2eabFaceVert S j := fun h => hji ((hFace_inj i j).mp h).symm
      dsimp only [blockLk, blockTris]
      rw [hStepMiss w _ _ _ _ (hOrig_ne_face _ i).symm (hEdge_ne_face _ _ i).symm hwfj,
          hStepMiss w _ _ _ _ (hEdge_ne_face _ _ i).symm (hOrig_ne_face _ i).symm hwfj,
          hStepMiss w _ _ _ _ (hOrig_ne_face _ i).symm (hEdge_ne_face _ _ i).symm hwfj,
          hStepMiss w _ _ _ _ (hEdge_ne_face _ _ i).symm (hOrig_ne_face _ i).symm hwfj,
          hStepMiss w _ _ _ _ (hOrig_ne_face _ i).symm (hEdge_ne_face _ _ i).symm hwfj,
          hStepMiss w _ _ _ _ (hEdge_ne_face _ _ i).symm (hOrig_ne_face _ i).symm hwfj,
          List.filter_nil, List.map_nil]
    have hBlock_self : blockLk w i =
        [{va, eab}, {eab, vb}, {vb, ebc}, {ebc, vc}, {vc, eca}, {eca, va}] := by
      dsimp only [blockLk, blockTris]
      rw [hStepHit3 w _ _ _ _ (hOrig_ne_face _ i).symm (hEdge_ne_face _ _ i).symm rfl,
          hStepHit3 w _ _ _ _ (hEdge_ne_face _ _ i).symm (hOrig_ne_face _ i).symm rfl,
          hStepHit3 w _ _ _ _ (hOrig_ne_face _ i).symm (hEdge_ne_face _ _ i).symm rfl,
          hStepHit3 w _ _ _ _ (hEdge_ne_face _ _ i).symm (hOrig_ne_face _ i).symm rfl,
          hStepHit3 w _ _ _ _ (hOrig_ne_face _ i).symm (hEdge_ne_face _ _ i).symm rfl,
          hStepHit3 w _ _ _ _ (hEdge_ne_face _ _ i).symm (hOrig_ne_face _ i).symm rfl,
          List.filter_nil, List.map_nil]
    have hLk_list : lkEdges =
        [{va, eab}, {eab, vb}, {vb, ebc}, {ebc, vc}, {vc, eca}, {eca, va}] := by
      dsimp only [lkEdges]
      rw [hLkEdges_eq w,
          hFlatMapSingle (List.finRange S.length) (blockLk w) i
            (List.nodup_finRange _) (List.mem_finRange i) hBlock_other,
          hBlock_self]
    have hVerts_iff : ∀ u : Fin V',
        u ∈ lkVerts ↔ (u = va ∨ u = eab ∨ u = vb ∨ u = ebc ∨ u = vc ∨ u = eca) := by
      intro u
      simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨s, hs, hu_s⟩
        rw [hLk_list] at hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
        · rcases Finset.mem_insert.mp hu_s with rfl | h
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (Finset.mem_singleton.mp h))
        · rcases Finset.mem_insert.mp hu_s with rfl | h
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl (Finset.mem_singleton.mp h)))
        · rcases Finset.mem_insert.mp hu_s with rfl | h
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_singleton.mp h))))
        · rcases Finset.mem_insert.mp hu_s with rfl | h
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_singleton.mp h)))))
        · rcases Finset.mem_insert.mp hu_s with rfl | h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp h)))))
        · rcases Finset.mem_insert.mp hu_s with rfl | h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
          · exact Or.inl (Finset.mem_singleton.mp h)
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact ⟨{va, eab}, by rw [hLk_list]; simp, Finset.mem_insert_self _ _⟩
        · exact ⟨{eab, vb}, by rw [hLk_list]; simp, Finset.mem_insert_self _ _⟩
        · exact ⟨{vb, ebc}, by rw [hLk_list]; simp, Finset.mem_insert_self _ _⟩
        · exact ⟨{ebc, vc}, by rw [hLk_list]; simp, Finset.mem_insert_self _ _⟩
        · exact ⟨{vc, eca}, by rw [hLk_list]; simp, Finset.mem_insert_self _ _⟩
        · exact ⟨{eca, va}, by rw [hLk_list]; simp, Finset.mem_insert_self _ _⟩
    have hConn : IsSimpleGraphConn lkVerts lkEdges := by
      refine hConnOfRoot lkVerts lkEdges va ((hVerts_iff va).mpr (Or.inl rfl)) ?_
      intro u hu
      have s1 : Relation.ReflTransGen (fun x y => ∃ c ∈ lkEdges, x ∈ c ∧ y ∈ c) va eab :=
        hEdgeStep lkEdges va eab {va, eab} (by rw [hLk_list]; simp)
          (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have s2 : Relation.ReflTransGen (fun x y => ∃ c ∈ lkEdges, x ∈ c ∧ y ∈ c) eab vb :=
        hEdgeStep lkEdges eab vb {eab, vb} (by rw [hLk_list]; simp)
          (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have s3 : Relation.ReflTransGen (fun x y => ∃ c ∈ lkEdges, x ∈ c ∧ y ∈ c) vb ebc :=
        hEdgeStep lkEdges vb ebc {vb, ebc} (by rw [hLk_list]; simp)
          (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have s4 : Relation.ReflTransGen (fun x y => ∃ c ∈ lkEdges, x ∈ c ∧ y ∈ c) ebc vc :=
        hEdgeStep lkEdges ebc vc {ebc, vc} (by rw [hLk_list]; simp)
          (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have s5 : Relation.ReflTransGen (fun x y => ∃ c ∈ lkEdges, x ∈ c ∧ y ∈ c) vc eca :=
        hEdgeStep lkEdges vc eca {vc, eca} (by rw [hLk_list]; simp)
          (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      rcases (hVerts_iff u).mp hu with rfl | rfl | rfl | rfl | rfl | rfl
      · exact .refl
      · exact s1
      · exact s1.trans s2
      · exact (s1.trans s2).trans s3
      · exact ((s1.trans s2).trans s3).trans s4
      · exact (((s1.trans s2).trans s3).trans s4).trans s5
    have hNotBdry : w ∉ c_m' ∧ w ∉ c_p' :=
      ⟨hFace_not_lift c_m i, hFace_not_lift c_p i⟩
    refine ⟨hConn, fun hb => False.elim (hb.elim hNotBdry.1 hNotBdry.2), fun _ u hu => ?_⟩
    change (lkEdges.filter (fun s => decide (u ∈ s))).length = 2
    rw [hLk_list]
    rcases (hVerts_iff u).mp hu with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hFiltPos va _ _ (Finset.mem_insert_self _ _),
          hFiltNeg va _ _ (hNotMemPair (hOrig_ne_edge _ _ _ hu_ab) hva_vb),
          hFiltNeg va _ _ (hNotMemPair hva_vb (hOrig_ne_edge _ _ _ hu_bc)),
          hFiltNeg va _ _ (hNotMemPair (hOrig_ne_edge _ _ _ hu_bc) hvc_va.symm),
          hFiltNeg va _ _ (hNotMemPair hvc_va.symm (hOrig_ne_edge _ _ _ hu_ca)),
          hFiltPos va _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
          List.filter_nil]
      rfl
    · rw [hFiltPos eab _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
          hFiltPos eab _ _ (Finset.mem_insert_self _ _),
          hFiltNeg eab _ _ (hNotMemPair (hOrig_ne_edge _ _ _ hu_ab).symm he_ab_bc),
          hFiltNeg eab _ _ (hNotMemPair he_ab_bc (hOrig_ne_edge _ _ _ hu_ab).symm),
          hFiltNeg eab _ _ (hNotMemPair (hOrig_ne_edge _ _ _ hu_ab).symm he_ca_ab.symm),
          hFiltNeg eab _ _ (hNotMemPair he_ca_ab.symm (hOrig_ne_edge _ _ _ hu_ab).symm),
          List.filter_nil]
      rfl
    · rw [hFiltNeg vb _ _ (hNotMemPair hva_vb.symm (hOrig_ne_edge _ _ _ hu_ab)),
          hFiltPos vb _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
          hFiltPos vb _ _ (Finset.mem_insert_self _ _),
          hFiltNeg vb _ _ (hNotMemPair (hOrig_ne_edge _ _ _ hu_bc) hvb_vc),
          hFiltNeg vb _ _ (hNotMemPair hvb_vc (hOrig_ne_edge _ _ _ hu_ca)),
          hFiltNeg vb _ _ (hNotMemPair (hOrig_ne_edge _ _ _ hu_ca) hva_vb.symm),
          List.filter_nil]
      rfl
    · rw [hFiltNeg ebc _ _ (hNotMemPair (hOrig_ne_edge _ _ _ hu_bc).symm he_ab_bc.symm),
          hFiltNeg ebc _ _ (hNotMemPair he_ab_bc.symm (hOrig_ne_edge _ _ _ hu_bc).symm),
          hFiltPos ebc _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
          hFiltPos ebc _ _ (Finset.mem_insert_self _ _),
          hFiltNeg ebc _ _ (hNotMemPair (hOrig_ne_edge _ _ _ hu_bc).symm he_bc_ca),
          hFiltNeg ebc _ _ (hNotMemPair he_bc_ca (hOrig_ne_edge _ _ _ hu_bc).symm),
          List.filter_nil]
      rfl
    · rw [hFiltNeg vc _ _ (hNotMemPair hvc_va (hOrig_ne_edge _ _ _ hu_ab)),
          hFiltNeg vc _ _ (hNotMemPair (hOrig_ne_edge _ _ _ hu_ab) hvb_vc.symm),
          hFiltNeg vc _ _ (hNotMemPair hvb_vc.symm (hOrig_ne_edge _ _ _ hu_bc)),
          hFiltPos vc _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
          hFiltPos vc _ _ (Finset.mem_insert_self _ _),
          hFiltNeg vc _ _ (hNotMemPair (hOrig_ne_edge _ _ _ hu_ca) hvc_va),
          List.filter_nil]
      rfl
    · rw [hFiltNeg eca _ _ (hNotMemPair (hOrig_ne_edge _ _ _ hu_ca).symm he_ca_ab),
          hFiltNeg eca _ _ (hNotMemPair he_ca_ab (hOrig_ne_edge _ _ _ hu_ca).symm),
          hFiltNeg eca _ _ (hNotMemPair (hOrig_ne_edge _ _ _ hu_ca).symm he_bc_ca.symm),
          hFiltNeg eca _ _ (hNotMemPair he_bc_ca.symm (hOrig_ne_edge _ _ _ hu_ca).symm),
          hFiltPos eca _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
          hFiltPos eca _ _ (Finset.mem_insert_self _ _),
          List.filter_nil]
      rfl

  
  
  
  have hBlockEdgeHit : ∀ (w : Fin V') (j : Fin S.length) (p q : Fin V),
      (p, q) ∈ triDir (S[j.val]'j.isLt) →
      w = cut2eabEdgeVert S p q →
      blockLk w j =
        [{cut2eabOrigVert S p, cut2eabFaceVert S j},
         {cut2eabOrigVert S q, cut2eabFaceVert S j}] := by
    intro w j p q hpq hw
    obtain ⟨hu_ab, hu_bc, hu_ca⟩ := hBlockEdges j
    obtain ⟨he_ab_bc, he_bc_ca, he_ca_ab⟩ := hBlockEdgeNe j
    dsimp only [triDir] at hpq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
    dsimp only [blockLk, blockTris]
    rcases hpq with h | h | h
    · rw [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      subst hw
      rw [hStepHit2 _ _ _ _ _ (hOrig_ne_edge _ _ _ hu_ab).symm rfl (hEdge_ne_face _ _ j),
          hStepHit1 _ _ _ _ _ rfl (hOrig_ne_edge _ _ _ hu_ab).symm (hEdge_ne_face _ _ j),
          hStepMiss _ _ _ _ _ (hOrig_ne_edge _ _ _ hu_ab).symm he_ab_bc (hEdge_ne_face _ _ j),
          hStepMiss _ _ _ _ _ he_ab_bc (hOrig_ne_edge _ _ _ hu_ab).symm (hEdge_ne_face _ _ j),
          hStepMiss _ _ _ _ _ (hOrig_ne_edge _ _ _ hu_ab).symm he_ca_ab.symm (hEdge_ne_face _ _ j),
          hStepMiss _ _ _ _ _ he_ca_ab.symm (hOrig_ne_edge _ _ _ hu_ab).symm (hEdge_ne_face _ _ j),
          List.filter_nil, List.map_nil]
    · rw [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      subst hw
      rw [hStepMiss _ _ _ _ _ (hOrig_ne_edge _ _ _ hu_bc).symm he_ab_bc.symm (hEdge_ne_face _ _ j),
          hStepMiss _ _ _ _ _ he_ab_bc.symm (hOrig_ne_edge _ _ _ hu_bc).symm (hEdge_ne_face _ _ j),
          hStepHit2 _ _ _ _ _ (hOrig_ne_edge _ _ _ hu_bc).symm rfl (hEdge_ne_face _ _ j),
          hStepHit1 _ _ _ _ _ rfl (hOrig_ne_edge _ _ _ hu_bc).symm (hEdge_ne_face _ _ j),
          hStepMiss _ _ _ _ _ (hOrig_ne_edge _ _ _ hu_bc).symm he_bc_ca (hEdge_ne_face _ _ j),
          hStepMiss _ _ _ _ _ he_bc_ca (hOrig_ne_edge _ _ _ hu_bc).symm (hEdge_ne_face _ _ j),
          List.filter_nil, List.map_nil]
    · rw [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      subst hw
      rw [hStepMiss _ _ _ _ _ (hOrig_ne_edge _ _ _ hu_ca).symm he_ca_ab (hEdge_ne_face _ _ j),
          hStepMiss _ _ _ _ _ he_ca_ab (hOrig_ne_edge _ _ _ hu_ca).symm (hEdge_ne_face _ _ j),
          hStepMiss _ _ _ _ _ (hOrig_ne_edge _ _ _ hu_ca).symm he_bc_ca.symm (hEdge_ne_face _ _ j),
          hStepMiss _ _ _ _ _ he_bc_ca.symm (hOrig_ne_edge _ _ _ hu_ca).symm (hEdge_ne_face _ _ j),
          hStepHit2 _ _ _ _ _ (hOrig_ne_edge _ _ _ hu_ca).symm rfl (hEdge_ne_face _ _ j),
          hStepHit1 _ _ _ _ _ rfl (hOrig_ne_edge _ _ _ hu_ca).symm (hEdge_ne_face _ _ j),
          List.filter_nil, List.map_nil]

  have hBlockEdgeMiss : ∀ (a b : Fin V) (j : Fin S.length),
      cut2eabHasUndirEdge S a b →
      (a, b) ∉ triDir (S[j.val]'j.isLt) →
      (b, a) ∉ triDir (S[j.val]'j.isLt) →
      blockLk (cut2eabEdgeVert S a b) j = [] := by
    intro a b j hab hab_not hba_not
    have hab_ne : a ≠ b := hUndir_ne a b hab
    obtain ⟨hu_ab, hu_bc, hu_ca⟩ := hBlockEdges j
    let t := S[j.val]'j.isLt
    have hne1 : cut2eabEdgeVert S a b ≠ cut2eabEdgeVert S t.1 t.2.1 := by
      intro hEq
      rcases (hPairEqIff hab_ne).mp ((hEdge_inj a b t.1 t.2.1 hab hu_ab).mp hEq) with h | h
      · exact hab_not (by rw [h]; simp [triDir, t])
      · exact hba_not (by rw [h]; simp [triDir, t])
    have hne2 : cut2eabEdgeVert S a b ≠ cut2eabEdgeVert S t.2.1 t.2.2 := by
      intro hEq
      rcases (hPairEqIff hab_ne).mp ((hEdge_inj a b t.2.1 t.2.2 hab hu_bc).mp hEq) with h | h
      · exact hab_not (by rw [h]; simp [triDir, t])
      · exact hba_not (by rw [h]; simp [triDir, t])
    have hne3 : cut2eabEdgeVert S a b ≠ cut2eabEdgeVert S t.2.2 t.1 := by
      intro hEq
      rcases (hPairEqIff hab_ne).mp ((hEdge_inj a b t.2.2 t.1 hab hu_ca).mp hEq) with h | h
      · exact hab_not (by rw [h]; simp [triDir, t])
      · exact hba_not (by rw [h]; simp [triDir, t])
    dsimp only [blockLk, blockTris]
    rw [hStepMiss _ _ _ _ _ (hOrig_ne_edge _ a b hab).symm hne1 (hEdge_ne_face _ _ j),
        hStepMiss _ _ _ _ _ hne1 (hOrig_ne_edge _ a b hab).symm (hEdge_ne_face _ _ j),
        hStepMiss _ _ _ _ _ (hOrig_ne_edge _ a b hab).symm hne2 (hEdge_ne_face _ _ j),
        hStepMiss _ _ _ _ _ hne2 (hOrig_ne_edge _ a b hab).symm (hEdge_ne_face _ _ j),
        hStepMiss _ _ _ _ _ (hOrig_ne_edge _ a b hab).symm hne3 (hEdge_ne_face _ _ j),
        hStepMiss _ _ _ _ _ hne3 (hOrig_ne_edge _ a b hab).symm (hEdge_ne_face _ _ j),
        List.filter_nil, List.map_nil]

  have hEdgeLink : ∀ a b : Fin V, cut2eabHasUndirEdge S a b →
      let w := cut2eabEdgeVert S a b
      let lkEdges := (F'_std.filter (fun f => decide (w ∈ f))).map (fun f => f \ {w})
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      IsSimpleGraphConn lkVerts lkEdges ∧
      ((w ∈ c_m' ∨ w ∈ c_p') →
        (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ lkVerts,
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
      ((w ∉ c_m' ∧ w ∉ c_p') →
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
    intro a b hab
    dsimp only
    let w := cut2eabEdgeVert S a b
    let lkEdges := (F'_std.filter (fun f => decide (w ∈ f))).map (fun f => f \ {w})
    let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
    have hDir_nd_fr : ((List.finRange S.length).flatMap
        (fun j => triDir (S[j.val]'j.isLt))).Nodup := by
      rwa [← hCombDir_eq]
    by_cases hBdry_w : w ∈ c_m' ∨ w ∈ c_p'
    · 
      have hBdry_ab : (a, b) ∈ bdryDir ∨ (b, a) ∈ bdryDir :=
        (hEdge_mem_bdry_iff a b hab).mp hBdry_w
      have hOriented : ∃ p q : Fin V,
          (p, q) ∈ bdryDir ∧
          (({p, q} : Finset (Fin V)) = {a, b}) ∧
          w = cut2eabEdgeVert S p q := by
        rcases hBdry_ab with h | h
        · exact ⟨a, b, h, rfl, rfl⟩
        · exact ⟨b, a, h, Finset.pair_comm b a, hEdge_symm a b⟩
      obtain ⟨p, q, hpq_bdry, hpq_set, hw_pq⟩ := hOriented
      obtain ⟨hpq_in, hqp_notin⟩ := hBdry_in (p, q) hpq_bdry
      have hpq_ne : p ≠ q := hDir_ne (p, q) hpq_in
      have hpq_undir : cut2eabHasUndirEdge S p q := Or.inl hpq_in
      have hex_i0 : ∃ i₀ ∈ List.finRange S.length, (p, q) ∈ triDir (S[i₀.val]'i₀.isLt) := by
        rw [hCombDir_eq] at hpq_in
        exact List.mem_flatMap.mp hpq_in
      obtain ⟨i₀, hi₀_mem, hpq_tri⟩ := hex_i0
      let vp := cut2eabOrigVert S p
      let vq := cut2eabOrigVert S q
      let fi₀ := cut2eabFaceVert S i₀
      have hvp_vq : vp ≠ vq := fun h => hpq_ne ((hOrig_inj p q).mp h)
      have hOther_nil : ∀ j ∈ List.finRange S.length, j ≠ i₀ → blockLk w j = [] := by
        intro j hj hji
        have hpq_not_j : (p, q) ∉ triDir (S[j.val]'j.isLt) := fun hpq_j =>
          hji (hUniqueNodupFlatMap (List.finRange S.length)
            (fun r => triDir (S[r.val]'r.isLt)) (p, q) j i₀
            (List.nodup_finRange _) hDir_nd_fr hj hi₀_mem hpq_j hpq_tri)
        have hqp_not_j : (q, p) ∉ triDir (S[j.val]'j.isLt) := fun hqp_j =>
          hqp_notin (by rw [hCombDir_eq]; exact List.mem_flatMap.mpr ⟨j, hj, hqp_j⟩)
        rw [hw_pq]
        exact hBlockEdgeMiss p q j hpq_undir hpq_not_j hqp_not_j
      have hLk_list : lkEdges = [{vp, fi₀}, {vq, fi₀}] := by
        dsimp only [lkEdges]
        rw [hLkEdges_eq w,
            hFlatMapSingle (List.finRange S.length) (blockLk w) i₀
              (List.nodup_finRange _) hi₀_mem hOther_nil,
            hBlockEdgeHit w i₀ p q hpq_tri hw_pq]
      have hVerts_iff : ∀ u : Fin V', u ∈ lkVerts ↔ (u = vp ∨ u = fi₀ ∨ u = vq) := by
        intro u
        simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨s, hs, hu_s⟩
          rw [hLk_list] at hs
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl
          · rcases Finset.mem_insert.mp hu_s with rfl | h
            · exact Or.inl rfl
            · exact Or.inr (Or.inl (Finset.mem_singleton.mp h))
          · rcases Finset.mem_insert.mp hu_s with rfl | h
            · exact Or.inr (Or.inr rfl)
            · exact Or.inr (Or.inl (Finset.mem_singleton.mp h))
        · rintro (rfl | rfl | rfl)
          · exact ⟨{vp, fi₀}, by rw [hLk_list]; simp, Finset.mem_insert_self _ _⟩
          · exact ⟨{vp, fi₀}, by rw [hLk_list]; simp,
              Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
          · exact ⟨{vq, fi₀}, by rw [hLk_list]; simp, Finset.mem_insert_self _ _⟩
      have hConn : IsSimpleGraphConn lkVerts lkEdges := by
        refine hConnOfRoot lkVerts lkEdges fi₀ ((hVerts_iff fi₀).mpr (Or.inr (Or.inl rfl))) ?_
        intro u hu
        rcases (hVerts_iff u).mp hu with rfl | rfl | rfl
        · exact hEdgeStep lkEdges fi₀ vp {vp, fi₀} (by rw [hLk_list]; simp)
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (Finset.mem_insert_self _ _)
        · exact .refl
        · exact hEdgeStep lkEdges fi₀ vq {vq, fi₀} (by rw [hLk_list]; simp)
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (Finset.mem_insert_self _ _)
      have hDeg_vp : (lkEdges.filter (fun s => decide (vp ∈ s))).length = 1 := by
        rw [hLk_list,
            hFiltPos vp _ _ (Finset.mem_insert_self _ _),
            hFiltNeg vp _ _ (hNotMemPair hvp_vq (hOrig_ne_face p i₀)),
            List.filter_nil]
        rfl
      have hDeg_vq : (lkEdges.filter (fun s => decide (vq ∈ s))).length = 1 := by
        rw [hLk_list,
            hFiltNeg vq _ _ (hNotMemPair hvp_vq.symm (hOrig_ne_face q i₀)),
            hFiltPos vq _ _ (Finset.mem_insert_self _ _),
            List.filter_nil]
        rfl
      have hDeg_fi0 : (lkEdges.filter (fun s => decide (fi₀ ∈ s))).length = 2 := by
        rw [hLk_list,
            hFiltPos fi₀ _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
            hFiltPos fi₀ _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
            List.filter_nil]
        rfl
      have hDeg1_set : lkVerts.filter (fun u =>
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) = ({vp, vq} : Finset (Fin V')) := by
        ext u
        simp only [Finset.mem_filter, hVerts_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hd1⟩
          · exact Or.inl rfl
          · rw [hDeg_fi0] at hd1; omega
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, hDeg_vp⟩
          · exact ⟨Or.inr (Or.inr rfl), hDeg_vq⟩
      refine ⟨hConn, fun _ => ⟨?_, ?_⟩, fun hnb =>
        False.elim (hBdry_w.elim hnb.1 hnb.2)⟩
      · rw [hDeg1_set]
        exact Finset.card_pair hvp_vq
      · intro u hu
        rcases (hVerts_iff u).mp hu with rfl | rfl | rfl
        · exact Or.inl hDeg_vp
        · exact Or.inr hDeg_fi0
        · exact Or.inl hDeg_vq
    · 
      have hNotBdry_ab : ¬ ((a, b) ∈ bdryDir ∨ (b, a) ∈ bdryDir) :=
        fun h => hBdry_w ((hEdge_mem_bdry_iff a b hab).mpr h)
      have hab_not_bdry : (a, b) ∉ bdryDir := fun h => hNotBdry_ab (Or.inl h)
      have hba_not_bdry : (b, a) ∉ bdryDir := fun h => hNotBdry_ab (Or.inr h)
      have hBoth_dir : (a, b) ∈ combDirEdges S ∧ (b, a) ∈ combDirEdges S := by
        rcases hab with h | h
        · exact ⟨h, (hInt_iff (a, b) h).mpr hab_not_bdry⟩
        · exact ⟨(hInt_iff (b, a) h).mpr hba_not_bdry, h⟩
      obtain ⟨hab_in, hba_in⟩ := hBoth_dir
      have hab_ne : a ≠ b := hUndir_ne a b hab
      have hex_ip : ∃ ip ∈ List.finRange S.length, (a, b) ∈ triDir (S[ip.val]'ip.isLt) := by
        rw [hCombDir_eq] at hab_in; exact List.mem_flatMap.mp hab_in
      have hex_im : ∃ im ∈ List.finRange S.length, (b, a) ∈ triDir (S[im.val]'im.isLt) := by
        rw [hCombDir_eq] at hba_in; exact List.mem_flatMap.mp hba_in
      obtain ⟨ip, hip_mem, hab_tri⟩ := hex_ip
      obtain ⟨im, him_mem, hba_tri⟩ := hex_im
      have hip_ne_im : ip ≠ im := by
        intro hEq
        subst hEq
        obtain ⟨h12, h23, h31⟩ := hTri_ne (S[ip.val]'ip.isLt) (List.getElem_mem ip.isLt)
        dsimp only [triDir] at hab_tri hba_tri
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab_tri hba_tri
        rcases hab_tri with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        rcases hba_tri with ⟨hb', ha'⟩ | ⟨hb', ha'⟩ | ⟨hb', ha'⟩
        · exact h12 (ha.symm.trans ha')
        · exact h31 (ha'.symm.trans ha)
        · exact h23 (hb.symm.trans hb')
        · exact h31 (hb.symm.trans hb')
        · exact h23 (ha.symm.trans ha')
        · exact h12 (ha'.symm.trans ha)
        · exact h23 (ha'.symm.trans ha)
        · exact h12 (hb.symm.trans hb')
        · exact h31 (ha.symm.trans ha')
      let va := cut2eabOrigVert S a
      let vb := cut2eabOrigVert S b
      let fip := cut2eabFaceVert S ip
      let fim := cut2eabFaceVert S im
      have hva_vb : va ≠ vb := fun h => hab_ne ((hOrig_inj a b).mp h)
      have hfip_fim : fip ≠ fim := fun h => hip_ne_im ((hFace_inj ip im).mp h)
      have hOther_nil : ∀ j ∈ List.finRange S.length, j ≠ ip → j ≠ im → blockLk w j = [] := by
        intro j hj hj_ip hj_im
        have hab_not_j : (a, b) ∉ triDir (S[j.val]'j.isLt) := fun h =>
          hj_ip (hUniqueNodupFlatMap (List.finRange S.length)
            (fun r => triDir (S[r.val]'r.isLt)) (a, b) j ip
            (List.nodup_finRange _) hDir_nd_fr hj hip_mem h hab_tri)
        have hba_not_j : (b, a) ∉ triDir (S[j.val]'j.isLt) := fun h =>
          hj_im (hUniqueNodupFlatMap (List.finRange S.length)
            (fun r => triDir (S[r.val]'r.isLt)) (b, a) j im
            (List.nodup_finRange _) hDir_nd_fr hj him_mem h hba_tri)
        exact hBlockEdgeMiss a b j hab hab_not_j hba_not_j
      have hPerm : lkEdges.Perm [{va, fip}, {vb, fip}, {vb, fim}, {va, fim}] := by
        dsimp only [lkEdges]
        rw [hLkEdges_eq w]
        have hp := hFlatMapTwo (List.finRange S.length) (blockLk w) ip im
          (List.nodup_finRange _) hip_mem him_mem hip_ne_im hOther_nil
        rw [hBlockEdgeHit w ip a b hab_tri rfl,
            hBlockEdgeHit w im b a hba_tri (hEdge_symm a b)] at hp
        exact hp
      have hVerts_iff : ∀ u : Fin V',
          u ∈ lkVerts ↔ (u = va ∨ u = fip ∨ u = vb ∨ u = fim) := by
        intro u
        simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨s, hs, hu_s⟩
          have hs' : s ∈ ([{va, fip}, {vb, fip}, {vb, fim}, {va, fim}] : List (Finset (Fin V'))) :=
            hPerm.mem_iff.mp hs
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
          rcases hs' with rfl | rfl | rfl | rfl
          · rcases Finset.mem_insert.mp hu_s with rfl | h
            · exact Or.inl rfl
            · exact Or.inr (Or.inl (Finset.mem_singleton.mp h))
          · rcases Finset.mem_insert.mp hu_s with rfl | h
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inl (Finset.mem_singleton.mp h))
          · rcases Finset.mem_insert.mp hu_s with rfl | h
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp h)))
          · rcases Finset.mem_insert.mp hu_s with rfl | h
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp h)))
        · intro hu_or
          rcases hu_or with rfl | rfl | rfl | rfl
          · exact ⟨{va, fip}, hPerm.mem_iff.mpr (by simp), Finset.mem_insert_self _ _⟩
          · exact ⟨{va, fip}, hPerm.mem_iff.mpr (by simp),
              Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
          · exact ⟨{vb, fip}, hPerm.mem_iff.mpr (by simp), Finset.mem_insert_self _ _⟩
          · exact ⟨{vb, fim}, hPerm.mem_iff.mpr (by simp),
              Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      have hConn : IsSimpleGraphConn lkVerts lkEdges := by
        refine hConnOfRoot lkVerts lkEdges va ((hVerts_iff va).mpr (Or.inl rfl)) ?_
        intro u hu
        have s1 : Relation.ReflTransGen (fun x y => ∃ c ∈ lkEdges, x ∈ c ∧ y ∈ c) va fip :=
          hEdgeStep lkEdges va fip {va, fip} (hPerm.mem_iff.mpr (by simp))
            (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have s2 : Relation.ReflTransGen (fun x y => ∃ c ∈ lkEdges, x ∈ c ∧ y ∈ c) fip vb :=
          hEdgeStep lkEdges fip vb {vb, fip} (hPerm.mem_iff.mpr (by simp))
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (Finset.mem_insert_self _ _)
        have s3 : Relation.ReflTransGen (fun x y => ∃ c ∈ lkEdges, x ∈ c ∧ y ∈ c) va fim :=
          hEdgeStep lkEdges va fim {va, fim} (hPerm.mem_iff.mpr (by simp))
            (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        rcases (hVerts_iff u).mp hu with rfl | rfl | rfl | rfl
        · exact .refl
        · exact s1
        · exact s1.trans s2
        · exact s3
      refine ⟨hConn, fun hb => False.elim (hBdry_w hb), fun _ u hu => ?_⟩
      rw [(hPerm.filter (fun s => decide (u ∈ s))).length_eq]
      rcases (hVerts_iff u).mp hu with rfl | rfl | rfl | rfl
      · rw [hFiltPos va _ _ (Finset.mem_insert_self _ _),
            hFiltNeg va _ _ (hNotMemPair hva_vb (hOrig_ne_face a ip)),
            hFiltNeg va _ _ (hNotMemPair hva_vb (hOrig_ne_face a im)),
            hFiltPos va _ _ (Finset.mem_insert_self _ _),
            List.filter_nil]
        rfl
      · rw [hFiltPos fip _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
            hFiltPos fip _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
            hFiltNeg fip _ _ (hNotMemPair (hOrig_ne_face b ip).symm hfip_fim),
            hFiltNeg fip _ _ (hNotMemPair (hOrig_ne_face a ip).symm hfip_fim),
            List.filter_nil]
        rfl
      · rw [hFiltNeg vb _ _ (hNotMemPair hva_vb.symm (hOrig_ne_face b ip)),
            hFiltPos vb _ _ (Finset.mem_insert_self _ _),
            hFiltPos vb _ _ (Finset.mem_insert_self _ _),
            hFiltNeg vb _ _ (hNotMemPair hva_vb.symm (hOrig_ne_face b im)),
            List.filter_nil]
        rfl
      · rw [hFiltNeg fim _ _ (hNotMemPair (hOrig_ne_face a im).symm hfip_fim.symm),
            hFiltNeg fim _ _ (hNotMemPair (hOrig_ne_face b im).symm hfip_fim.symm),
            hFiltPos fim _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
            hFiltPos fim _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
            List.filter_nil]
        rfl

  
  
  
  have hOrigLink : ∀ v₀ : Fin V,
      let w := cut2eabOrigVert S v₀
      let lkEdges := (F'_std.filter (fun f => decide (w ∈ f))).map (fun f => f \ {w})
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      IsSimpleGraphConn lkVerts lkEdges ∧
      ((w ∈ c_m' ∨ w ∈ c_p') →
        (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ lkVerts,
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
      ((w ∉ c_m' ∧ w ∉ c_p') →
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
    intro v₀
    dsimp only
    let w := cut2eabOrigVert S v₀
    let lkEdges := (F'_std.filter (fun f => decide (w ∈ f))).map (fun f => f \ {w})
    let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
    let F_std := S.map dTriFinset
    let lkEdges₀ := (F_std.filter (fun f => decide (v₀ ∈ f))).map (fun f => f \ {v₀})
    let lkVerts₀ : Finset (Fin V) := Finset.univ.filter (fun u => ∃ s ∈ lkEdges₀, u ∈ s)
    obtain ⟨hConn₀, hBdry₀, hInt₀⟩ := hLinks₀ v₀
    let φ : Fin V → Fin V' := fun u => cut2eabEdgeVert S v₀ u
    let I_v : List (Fin S.length) :=
      (List.finRange S.length).filter (fun j => decide (v₀ ∈ dTriFinset (S[j.val]'j.isLt)))
    have hIv_nd : I_v.Nodup := (List.nodup_finRange S.length).filter _
    have hLk0_eq : lkEdges₀ = I_v.map (fun j => dTriFinset (S[j.val]'j.isLt) \ {v₀}) := by
      dsimp only [lkEdges₀, F_std, I_v]
      conv_lhs => rw [← hS_eq_finRange]
      rw [List.map_map, List.filter_map, List.map_map]
      rfl
    have hLk0_undir : ∀ u ∈ lkVerts₀, u ≠ v₀ ∧ cut2eabHasUndirEdge S v₀ u := by
      intro u hu
      rcases (Finset.mem_filter.mp hu).2 with ⟨s, hs, hu_s⟩
      rw [hLk0_eq] at hs
      rcases List.mem_map.mp hs with ⟨j, hj_iv, rfl⟩
      have hv0_in : v₀ ∈ dTriFinset (S[j.val]'j.isLt) :=
        of_decide_eq_true (List.mem_filter.mp hj_iv).2
      obtain ⟨hu_in, hu_ne_s⟩ := Finset.mem_sdiff.mp hu_s
      have hu_ne : u ≠ v₀ := fun h => hu_ne_s (h ▸ Finset.mem_singleton_self v₀)
      refine ⟨hu_ne, ?_⟩
      let t := S[j.val]'j.isLt
      have ht : t ∈ S := List.getElem_mem j.isLt
      have he1 : (t.1, t.2.1) ∈ combDirEdges S := List.mem_flatMap.mpr ⟨t, ht, by simp⟩
      have he2 : (t.2.1, t.2.2) ∈ combDirEdges S := List.mem_flatMap.mpr ⟨t, ht, by simp⟩
      have he3 : (t.2.2, t.1) ∈ combDirEdges S := List.mem_flatMap.mpr ⟨t, ht, by simp⟩
      change v₀ ∈ ({t.1, t.2.1, t.2.2} : Finset (Fin V)) at hv0_in
      change u ∈ ({t.1, t.2.1, t.2.2} : Finset (Fin V)) at hu_in
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv0_in hu_in
      rcases hv0_in with rfl | rfl | rfl <;> rcases hu_in with rfl | rfl | rfl
      · exact False.elim (hu_ne rfl)
      · exact Or.inl he1
      · exact Or.inr he3
      · exact Or.inr he1
      · exact False.elim (hu_ne rfl)
      · exact Or.inl he2
      · exact Or.inl he3
      · exact Or.inr he2
      · exact False.elim (hu_ne rfl)
    have hPhi_inj : ∀ u₁ ∈ lkVerts₀, ∀ u₂ ∈ lkVerts₀, φ u₁ = φ u₂ → u₁ = u₂ := by
      intro u₁ hu₁ u₂ hu₂ hEq
      obtain ⟨hu1_ne, hu1_ed⟩ := hLk0_undir u₁ hu₁
      obtain ⟨_, hu2_ed⟩ := hLk0_undir u₂ hu₂
      have hpair := (hEdge_inj v₀ u₁ v₀ u₂ hu1_ed hu2_ed).mp hEq
      have hm : u₁ ∈ ({v₀, u₂} : Finset (Fin V)) := by
        rw [← hpair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rcases Finset.mem_insert.mp hm with rfl | h2
      · exact False.elim (hu1_ne rfl)
      · exact Finset.mem_singleton.mp h2
    have hBlockOrigMiss : ∀ j ∈ List.finRange S.length,
        decide (v₀ ∈ dTriFinset (S[j.val]'j.isLt)) = false → blockLk w j = [] := by
      intro j _ hdec
      have hv_not : v₀ ∉ dTriFinset (S[j.val]'j.isLt) := by
        simpa only [decide_eq_false_iff_not] using hdec
      obtain ⟨hu_ab, hu_bc, hu_ca⟩ := hBlockEdges j
      have hna : w ≠ cut2eabOrigVert S (S[j.val]'j.isLt).1 := fun h =>
        hv_not (by rw [(hOrig_inj v₀ _).mp h]; exact Finset.mem_insert_self _ _)
      have hnb : w ≠ cut2eabOrigVert S (S[j.val]'j.isLt).2.1 := fun h =>
        hv_not (by rw [(hOrig_inj v₀ _).mp h];
                   exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have hnc : w ≠ cut2eabOrigVert S (S[j.val]'j.isLt).2.2 := fun h =>
        hv_not (by rw [(hOrig_inj v₀ _).mp h];
                   exact Finset.mem_insert_of_mem
                     (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      dsimp only [blockLk, blockTris]
      rw [hStepMiss w _ _ _ _ hna (hOrig_ne_edge v₀ _ _ hu_ab) (hOrig_ne_face v₀ j),
          hStepMiss w _ _ _ _ (hOrig_ne_edge v₀ _ _ hu_ab) hnb (hOrig_ne_face v₀ j),
          hStepMiss w _ _ _ _ hnb (hOrig_ne_edge v₀ _ _ hu_bc) (hOrig_ne_face v₀ j),
          hStepMiss w _ _ _ _ (hOrig_ne_edge v₀ _ _ hu_bc) hnc (hOrig_ne_face v₀ j),
          hStepMiss w _ _ _ _ hnc (hOrig_ne_edge v₀ _ _ hu_ca) (hOrig_ne_face v₀ j),
          hStepMiss w _ _ _ _ (hOrig_ne_edge v₀ _ _ hu_ca) hna (hOrig_ne_face v₀ j),
          List.filter_nil, List.map_nil]
    have hLk_iv : lkEdges = I_v.flatMap (blockLk w) := by
      dsimp only [lkEdges]
      rw [hLkEdges_eq w, ← hFlatMapFilter (List.finRange S.length) _ (blockLk w) hBlockOrigMiss]
    have hIvBlock : ∀ j ∈ I_v,
        ∃ x y : Fin V,
          x ∈ lkVerts₀ ∧ y ∈ lkVerts₀ ∧ x ≠ y ∧
          dTriFinset (S[j.val]'j.isLt) \ {v₀} = {x, y} ∧
          blockLk w j = [{φ x, cut2eabFaceVert S j}, {φ y, cut2eabFaceVert S j}] := by
      intro j hj
      have hv_in : v₀ ∈ dTriFinset (S[j.val]'j.isLt) :=
        of_decide_eq_true (List.mem_filter.mp hj).2
      let t := S[j.val]'j.isLt
      obtain ⟨hab, hbc, hca⟩ := hTri_ne t (List.getElem_mem j.isLt)
      obtain ⟨hu_ab, hu_bc, hu_ca⟩ := hBlockEdges j
      have hs_in_lk0 : dTriFinset t \ {v₀} ∈ lkEdges₀ := by
        rw [hLk0_eq]; exact List.mem_map_of_mem hj
      have hMemLk0 : ∀ u ∈ dTriFinset t \ {v₀}, u ∈ lkVerts₀ := fun u hu =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨dTriFinset t \ {v₀}, hs_in_lk0, hu⟩⟩
      change v₀ ∈ ({t.1, t.2.1, t.2.2} : Finset (Fin V)) at hv_in
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
      rcases hv_in with hv_eq | hv_eq | hv_eq
      · have hsdiff : dTriFinset t \ {v₀} = {t.2.1, t.2.2} := by
          dsimp only [dTriFinset]; rw [hv_eq]; exact hSdiff1 hab hca.symm
        have hvb : w ≠ cut2eabOrigVert S t.2.1 := fun h => hab (hv_eq ▸ (hOrig_inj _ _).mp h)
        have hvc : w ≠ cut2eabOrigVert S t.2.2 := fun h => hca.symm (hv_eq ▸ (hOrig_inj _ _).mp h)
        have hw_va : w = cut2eabOrigVert S t.1 := congrArg (cut2eabOrigVert S) hv_eq
        refine ⟨t.2.1, t.2.2,
          hMemLk0 t.2.1 (by rw [hsdiff]; exact Finset.mem_insert_self _ _),
          hMemLk0 t.2.2 (by rw [hsdiff]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
          hbc, hsdiff, ?_⟩
        dsimp only [blockLk, blockTris, φ]
        rw [hStepHit1 w _ _ _ _ hw_va (hOrig_ne_edge v₀ _ _ hu_ab) (hOrig_ne_face v₀ j),
            hStepMiss w _ _ _ _ (hOrig_ne_edge v₀ _ _ hu_ab) hvb (hOrig_ne_face v₀ j),
            hStepMiss w _ _ _ _ hvb (hOrig_ne_edge v₀ _ _ hu_bc) (hOrig_ne_face v₀ j),
            hStepMiss w _ _ _ _ (hOrig_ne_edge v₀ _ _ hu_bc) hvc (hOrig_ne_face v₀ j),
            hStepMiss w _ _ _ _ hvc (hOrig_ne_edge v₀ _ _ hu_ca) (hOrig_ne_face v₀ j),
            hStepHit2 w _ _ _ _ (hOrig_ne_edge v₀ _ _ hu_ca) hw_va (hOrig_ne_face v₀ j),
            List.filter_nil, List.map_nil, hv_eq, hEdge_symm t.2.2 t.1]
      · have hsdiff : dTriFinset t \ {v₀} = {t.1, t.2.2} := by
          dsimp only [dTriFinset]; rw [hv_eq]; exact hSdiff2 hab.symm hbc
        have hva : w ≠ cut2eabOrigVert S t.1 := fun h => hab.symm (hv_eq ▸ (hOrig_inj _ _).mp h)
        have hvc : w ≠ cut2eabOrigVert S t.2.2 := fun h => hbc (hv_eq ▸ (hOrig_inj _ _).mp h)
        have hw_vb : w = cut2eabOrigVert S t.2.1 := congrArg (cut2eabOrigVert S) hv_eq
        refine ⟨t.1, t.2.2,
          hMemLk0 t.1 (by rw [hsdiff]; exact Finset.mem_insert_self _ _),
          hMemLk0 t.2.2 (by rw [hsdiff]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
          hca.symm, hsdiff, ?_⟩
        dsimp only [blockLk, blockTris, φ]
        rw [hStepMiss w _ _ _ _ hva (hOrig_ne_edge v₀ _ _ hu_ab) (hOrig_ne_face v₀ j),
            hStepHit2 w _ _ _ _ (hOrig_ne_edge v₀ _ _ hu_ab) hw_vb (hOrig_ne_face v₀ j),
            hStepHit1 w _ _ _ _ hw_vb (hOrig_ne_edge v₀ _ _ hu_bc) (hOrig_ne_face v₀ j),
            hStepMiss w _ _ _ _ (hOrig_ne_edge v₀ _ _ hu_bc) hvc (hOrig_ne_face v₀ j),
            hStepMiss w _ _ _ _ hvc (hOrig_ne_edge v₀ _ _ hu_ca) (hOrig_ne_face v₀ j),
            hStepMiss w _ _ _ _ (hOrig_ne_edge v₀ _ _ hu_ca) hva (hOrig_ne_face v₀ j),
            List.filter_nil, List.map_nil, hv_eq, hEdge_symm t.1 t.2.1]
      · have hsdiff : dTriFinset t \ {v₀} = {t.2.1, t.1} := by
          dsimp only [dTriFinset]; rw [hv_eq]; rw [hSdiff3 hca hbc.symm, Finset.pair_comm]
        have hva : w ≠ cut2eabOrigVert S t.1 := fun h => hca (hv_eq ▸ (hOrig_inj _ _).mp h)
        have hvb : w ≠ cut2eabOrigVert S t.2.1 := fun h => hbc.symm (hv_eq ▸ (hOrig_inj _ _).mp h)
        have hw_vc : w = cut2eabOrigVert S t.2.2 := congrArg (cut2eabOrigVert S) hv_eq
        refine ⟨t.2.1, t.1,
          hMemLk0 t.2.1 (by rw [hsdiff]; exact Finset.mem_insert_self _ _),
          hMemLk0 t.1 (by rw [hsdiff]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
          hab.symm, hsdiff, ?_⟩
        dsimp only [blockLk, blockTris, φ]
        rw [hStepMiss w _ _ _ _ hva (hOrig_ne_edge v₀ _ _ hu_ab) (hOrig_ne_face v₀ j),
            hStepMiss w _ _ _ _ (hOrig_ne_edge v₀ _ _ hu_ab) hvb (hOrig_ne_face v₀ j),
            hStepMiss w _ _ _ _ hvb (hOrig_ne_edge v₀ _ _ hu_bc) (hOrig_ne_face v₀ j),
            hStepHit2 w _ _ _ _ (hOrig_ne_edge v₀ _ _ hu_bc) hw_vc (hOrig_ne_face v₀ j),
            hStepHit1 w _ _ _ _ hw_vc (hOrig_ne_edge v₀ _ _ hu_ca) (hOrig_ne_face v₀ j),
            hStepMiss w _ _ _ _ (hOrig_ne_edge v₀ _ _ hu_ca) hva (hOrig_ne_face v₀ j),
            List.filter_nil, List.map_nil, hv_eq, hEdge_symm t.2.1 t.2.2]
    have hVerts_iff : ∀ z : Fin V',
        z ∈ lkVerts ↔ (∃ u ∈ lkVerts₀, z = φ u) ∨ (∃ j ∈ I_v, z = cut2eabFaceVert S j) := by
      intro z
      simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨s', hs', hz_s'⟩
        rw [hLk_iv] at hs'
        rcases List.mem_flatMap.mp hs' with ⟨j, hj, hs'_blk⟩
        obtain ⟨x, y, hx, hy, _, _, hblk⟩ := hIvBlock j hj
        rw [hblk] at hs'_blk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'_blk
        rcases hs'_blk with rfl | rfl
        · rcases Finset.mem_insert.mp hz_s' with rfl | hfj
          · exact Or.inl ⟨x, hx, rfl⟩
          · exact Or.inr ⟨j, hj, Finset.mem_singleton.mp hfj⟩
        · rcases Finset.mem_insert.mp hz_s' with rfl | hfj
          · exact Or.inl ⟨y, hy, rfl⟩
          · exact Or.inr ⟨j, hj, Finset.mem_singleton.mp hfj⟩
      · rintro (⟨u, hu, rfl⟩ | ⟨j, hj, rfl⟩)
        · rcases (Finset.mem_filter.mp hu).2 with ⟨s, hs, hu_s⟩
          rw [hLk0_eq] at hs
          rcases List.mem_map.mp hs with ⟨j, hj, rfl⟩
          obtain ⟨x, y, _, _, _, hsdiff, hblk⟩ := hIvBlock j hj
          rw [hsdiff] at hu_s
          rcases Finset.mem_insert.mp hu_s with rfl | huy
          · refine ⟨{φ u, cut2eabFaceVert S j}, ?_, Finset.mem_insert_self _ _⟩
            rw [hLk_iv]; exact List.mem_flatMap.mpr ⟨j, hj, by rw [hblk]; simp⟩
          · have rfl_uy : u = y := Finset.mem_singleton.mp huy
            subst rfl_uy
            refine ⟨{φ u, cut2eabFaceVert S j}, ?_, Finset.mem_insert_self _ _⟩
            rw [hLk_iv]; exact List.mem_flatMap.mpr ⟨j, hj, by rw [hblk]; simp⟩
        · obtain ⟨x, _, _, _, _, _, hblk⟩ := hIvBlock j hj
          refine ⟨{φ x, cut2eabFaceVert S j}, ?_,
            Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
          rw [hLk_iv]; exact List.mem_flatMap.mpr ⟨j, hj, by rw [hblk]; simp⟩
    
    have hLiftStep : ∀ a b : Fin V,
        (∃ s ∈ lkEdges₀, a ∈ s ∧ b ∈ s) →
        Relation.ReflTransGen (fun z₁ z₂ => ∃ s' ∈ lkEdges, z₁ ∈ s' ∧ z₂ ∈ s') (φ a) (φ b) := by
      rintro a b ⟨s, hs, ha_s, hb_s⟩
      rw [hLk0_eq] at hs
      rcases List.mem_map.mp hs with ⟨j, hj, rfl⟩
      obtain ⟨x, y, _, _, _, hsdiff, hblk⟩ := hIvBlock j hj
      rw [hsdiff] at ha_s hb_s
      have ha_edge : {φ a, cut2eabFaceVert S j} ∈ lkEdges := by
        rw [hLk_iv]
        refine List.mem_flatMap.mpr ⟨j, hj, ?_⟩
        rw [hblk]
        rcases Finset.mem_insert.mp ha_s with rfl | hay
        · simp
        · rw [Finset.mem_singleton.mp hay]; simp
      have hb_edge : {φ b, cut2eabFaceVert S j} ∈ lkEdges := by
        rw [hLk_iv]
        refine List.mem_flatMap.mpr ⟨j, hj, ?_⟩
        rw [hblk]
        rcases Finset.mem_insert.mp hb_s with rfl | hby
        · simp
        · rw [Finset.mem_singleton.mp hby]; simp
      exact (hEdgeStep lkEdges (φ a) (cut2eabFaceVert S j) _ ha_edge
        (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).trans
        (hEdgeStep lkEdges (cut2eabFaceVert S j) (φ b) _ hb_edge
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          (Finset.mem_insert_self _ _))
    have hLiftWalk : ∀ a b : Fin V,
        Relation.ReflTransGen (fun x y => ∃ s ∈ lkEdges₀, x ∈ s ∧ y ∈ s) a b →
        Relation.ReflTransGen (fun z₁ z₂ => ∃ s' ∈ lkEdges, z₁ ∈ s' ∧ z₂ ∈ s') (φ a) (φ b) := by
      intro a b hab
      induction hab with
      | refl => exact .refl
      | tail _ hbc ih => exact ih.trans (hLiftStep _ _ hbc)
    have hConn : IsSimpleGraphConn lkVerts lkEdges := by
      obtain ⟨u₀, hu₀⟩ := hConn₀.1
      refine hConnOfRoot lkVerts lkEdges (φ u₀) ((hVerts_iff (φ u₀)).mpr (Or.inl ⟨u₀, hu₀, rfl⟩)) ?_
      intro z hz
      rcases (hVerts_iff z).mp hz with ⟨u, hu, rfl⟩ | ⟨j, hj, rfl⟩
      · exact hLiftWalk u₀ u (hConn₀.2 u₀ hu₀ u hu)
      · obtain ⟨x, _, hx, _, _, _, hblk⟩ := hIvBlock j hj
        have hx_edge : {φ x, cut2eabFaceVert S j} ∈ lkEdges := by
          rw [hLk_iv]; exact List.mem_flatMap.mpr ⟨j, hj, by rw [hblk]; simp⟩
        exact (hLiftWalk u₀ x (hConn₀.2 u₀ hu₀ x hx)).trans
          (hEdgeStep lkEdges (φ x) (cut2eabFaceVert S j) _ hx_edge
            (Finset.mem_insert_self _ _)
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    
    have hDeg_face : ∀ j₀ ∈ I_v,
        (lkEdges.filter (fun s' => decide (cut2eabFaceVert S j₀ ∈ s'))).length = 2 := by
      intro j₀ hj₀
      rw [hLk_iv, List.filter_flatMap]
      have hOther : ∀ j ∈ I_v, j ≠ j₀ →
          (blockLk w j).filter (fun s' => decide (cut2eabFaceVert S j₀ ∈ s')) = [] := by
        intro j hj hjj₀
        obtain ⟨x, y, _, _, _, _, hblk⟩ := hIvBlock j hj
        have hf_ne : cut2eabFaceVert S j₀ ≠ cut2eabFaceVert S j :=
          fun h => hjj₀ ((hFace_inj j₀ j).mp h).symm
        rw [hblk,
            hFiltNeg _ _ _ (hNotMemPair (hEdge_ne_face v₀ x j₀).symm hf_ne),
            hFiltNeg _ _ _ (hNotMemPair (hEdge_ne_face v₀ y j₀).symm hf_ne),
            List.filter_nil]
      rw [hFlatMapSingle I_v _ j₀ hIv_nd hj₀ hOther]
      obtain ⟨x, y, _, _, _, _, hblk⟩ := hIvBlock j₀ hj₀
      rw [hblk,
          hFiltPos _ _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
          hFiltPos _ _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
          List.filter_nil]
      rfl
    have hDeg_phi : ∀ u ∈ lkVerts₀,
        (lkEdges.filter (fun s' => decide (φ u ∈ s'))).length =
          (lkEdges₀.filter (fun s => decide (u ∈ s))).length := by
      intro u hu
      rw [hLk_iv, List.filter_flatMap]
      let p : Fin S.length → Bool :=
        fun j => decide (u ∈ dTriFinset (S[j.val]'j.isLt) \ {v₀})
      have hLk0_len : (lkEdges₀.filter (fun s => decide (u ∈ s))).length =
          (I_v.filter p).length := by
        rw [hLk0_eq, List.filter_map, List.length_map]
        rfl
      rw [hLk0_len]
      refine hLenFlatMap01 I_v p
        (fun j => (blockLk w j).filter (fun s' => decide (φ u ∈ s'))) ?_ ?_
      · intro j hj hp_true
        obtain ⟨x, y, hx, hy, hxy_ne, hsdiff, hblk⟩ := hIvBlock j hj
        have hu_mem : u ∈ ({x, y} : Finset (Fin V)) := by
          rw [← hsdiff]; exact of_decide_eq_true hp_true
        rw [hblk]
        rcases Finset.mem_insert.mp hu_mem with rfl | huy
        · have hphi_ne : φ u ≠ φ y := fun h => hxy_ne (hPhi_inj u hu y hy h)
          rw [hFiltPos _ _ _ (Finset.mem_insert_self _ _),
              hFiltNeg _ _ _ (hNotMemPair hphi_ne (hEdge_ne_face v₀ u j)),
              List.filter_nil]
          rfl
        · have rfl_uy : u = y := Finset.mem_singleton.mp huy
          subst rfl_uy
          have hphi_ne : φ u ≠ φ x := fun h => hxy_ne.symm (hPhi_inj u hu x hx h)
          rw [hFiltNeg _ _ _ (hNotMemPair hphi_ne (hEdge_ne_face v₀ u j)),
              hFiltPos _ _ _ (Finset.mem_insert_self _ _),
              List.filter_nil]
          rfl
      · intro j hj hp_false
        obtain ⟨x, y, hx, hy, _, hsdiff, hblk⟩ := hIvBlock j hj
        have hu_not : u ∉ ({x, y} : Finset (Fin V)) := by
          rw [← hsdiff]; simpa only [p, decide_eq_false_iff_not] using hp_false
        have hux : u ≠ x := fun h => hu_not (h ▸ Finset.mem_insert_self _ _)
        have huy : u ≠ y := fun h =>
          hu_not (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hpx : φ u ≠ φ x := fun h => hux (hPhi_inj u hu x hx h)
        have hpy : φ u ≠ φ y := fun h => huy (hPhi_inj u hu y hy h)
        rw [hblk,
            hFiltNeg _ _ _ (hNotMemPair hpx (hEdge_ne_face v₀ u j)),
            hFiltNeg _ _ _ (hNotMemPair hpy (hEdge_ne_face v₀ u j)),
            List.filter_nil]
    have hBdry_equiv : (w ∈ c_m' ∨ w ∈ c_p') ↔ (v₀ ∈ c_m ∨ v₀ ∈ c_p) :=
      or_congr (hOrig_mem_lift c_m hCm_edges v₀) (hOrig_mem_lift c_p hCp_edges v₀)
    refine ⟨hConn, fun hb' => ?_, fun hnb' => ?_⟩
    · obtain ⟨hCard₀, hDegs₀⟩ := hBdry₀ (hBdry_equiv.mp hb')
      refine ⟨?_, ?_⟩
      · let S₀_1 := lkVerts₀.filter (fun u =>
          (lkEdges₀.filter (fun s => decide (u ∈ s))).length = 1)
        have hSetEq : lkVerts.filter (fun z =>
            (lkEdges.filter (fun s' => decide (z ∈ s'))).length = 1) = S₀_1.image φ := by
          ext z
          simp only [Finset.mem_filter, hVerts_iff, Finset.mem_image, S₀_1]
          constructor
          · rintro ⟨⟨u, hu, rfl⟩ | ⟨j, hj, rfl⟩, hdeg1⟩
            · exact ⟨u, ⟨hu, by rwa [← hDeg_phi u hu]⟩, rfl⟩
            · rw [hDeg_face j hj] at hdeg1; omega
          · rintro ⟨u, ⟨hu, hdeg0⟩, rfl⟩
            exact ⟨Or.inl ⟨u, hu, rfl⟩, by rwa [hDeg_phi u hu]⟩
        have hInjS0 : Set.InjOn φ (S₀_1 : Set (Fin V)) := by
          intro u₁ hu₁ u₂ hu₂ hEq
          exact hPhi_inj u₁ (Finset.mem_of_mem_filter u₁ hu₁)
            u₂ (Finset.mem_of_mem_filter u₂ hu₂) hEq
        rw [hSetEq, Finset.card_image_of_injOn hInjS0, hCard₀]
      · intro z hz
        rcases (hVerts_iff z).mp hz with ⟨u, hu, rfl⟩ | ⟨j, hj, rfl⟩
        · rw [hDeg_phi u hu]; exact hDegs₀ u hu
        · exact Or.inr (hDeg_face j hj)
    · have hv_int : v₀ ∉ c_m ∧ v₀ ∉ c_p :=
        ⟨fun hm => hnb'.1 ((hOrig_mem_lift c_m hCm_edges v₀).mpr hm),
         fun hp => hnb'.2 ((hOrig_mem_lift c_p hCp_edges v₀).mpr hp)⟩
      have hDegs₀ := hInt₀ hv_int
      intro z hz
      rcases (hVerts_iff z).mp hz with ⟨u, hu, rfl⟩ | ⟨j, hj, rfl⟩
      · rw [hDeg_phi u hu]; exact hDegs₀ u hu
      · exact hDeg_face j hj

  
  
  
  intro v
  by_cases h0 : v.val < V
  · have hv_eq : v = cut2eabOrigVert S ⟨v.val, h0⟩ := Fin.ext rfl
    rw [hv_eq]
    exact hOrigLink ⟨v.val, h0⟩
  · by_cases h1 : v.val < V + E_L.length
    · let k : Fin E_L.length := ⟨v.val - V, by omega⟩
      let e : Fin V × Fin V := E_L.get k
      have he_mem : e ∈ E_L := List.get_mem E_L k
      rcases List.mem_map.mp (List.mem_dedup.mp he_mem) with ⟨d, hd, hde⟩
      have hd_ne : d.1 ≠ d.2 := hDir_ne d hd
      have he_spec : e.1 < e.2 ∧ cut2eabHasUndirEdge S e.1 e.2 := by
        unfold fc1tpbMinMaxPair at hde
        by_cases hlt : d.1 < d.2
        · simp only [hlt, ↓reduceIte] at hde
          rw [← hde]
          exact ⟨hlt, Or.inl hd⟩
        · have hgt : d.2 < d.1 := lt_of_le_of_ne (not_lt.mp hlt) hd_ne.symm
          simp only [hlt, ↓reduceIte] at hde
          rw [← hde]
          exact ⟨hgt, Or.inr hd⟩
      have hmm_e : fc1tpbMinMaxPair e.1 e.2 = e := by
        unfold fc1tpbMinMaxPair
        simp only [he_spec.1, ↓reduceIte]
      have hidx_e : E_L.idxOf (fc1tpbMinMaxPair e.1 e.2) = k.val := by
        rw [hmm_e]
        exact List.get_idxOf hEL_nd k
      have hv_eq : v = cut2eabEdgeVert S e.1 e.2 := by
        apply Fin.ext
        rw [(hEdge_tier e.1 e.2 he_spec.2).1, hidx_e]
        dsimp only [k]
        omega
      rw [hv_eq]
      exact hEdgeLink e.1 e.2 he_spec.2
    · have hv_lt : v.val < V + E_L.length + S.length := v.isLt
      let i : Fin S.length := ⟨v.val - V - E_L.length, by omega⟩
      have hv_eq : v = cut2eabFaceVert S i := by
        apply Fin.ext
        change v.val = V + E_L.length + i.val
        dsimp only [i]
        omega
      rw [hv_eq]
      exact hFaceLink i


theorem cut2ea_bary_sd_carrier_det_and_bdry_z : ∀ (V : ℕ) (S : List (CombTri V)) (c_m c_p : List (Fin V)),
      IsCut2EOriAnnulus2 V S c_m c_p →
      Cut2EASdGeomAndZSpec V S :=
by
  intro V S c_m c_p hAnn
  have hNodup : (S.map dTriFinset).Nodup := hAnn.2.2.1
  have hTriNe : ∀ t ∈ S, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := hAnn.2.2.2.1
  let E_L : List (Fin V × Fin V) := cut2eabUndirEdgeList S
  let V' : ℕ := cut2eabSdNumVerts V S
  let S' : List (CombTri V') := cut2eabSdTris S
  let ι : (Fin V' → ℝ) →ₗ[ℝ] (Fin V → ℝ) := cut2eabSdIota S

  have hIotaSingle : ∀ u : Fin V',
      ι (Pi.single u (1 : ℝ)) = cut2eabSdVertBary S u := by
    intro u
    change ∑ x : Fin V', (Pi.single u (1 : ℝ) : Fin V' → ℝ) x • cut2eabSdVertBary S x =
      cut2eabSdVertBary S u
    rw [Finset.sum_eq_single u]
    · simp only [Pi.single_eq_same, one_smul]
    · intro x _ hxu
      simp only [Pi.single_eq_of_ne hxu, zero_smul]
    · intro hu
      exact absurd (Finset.mem_univ u) hu

  have hOrigHit : ∀ v : Fin V,
      ι (Pi.single (cut2eabOrigVert S v) (1 : ℝ)) = Pi.single v (1 : ℝ) := by
    intro v
    rw [hIotaSingle]
    unfold cut2eabSdVertBary
    dsimp only
    have hv : (cut2eabOrigVert S v).val < V := v.isLt
    rw [dif_pos hv]
    have hfin : (⟨(cut2eabOrigVert S v).val, hv⟩ : Fin V) = v := Fin.ext rfl
    rw [hfin]

  have hMinMaxComm : ∀ a b : Fin V, fc1tpbMinMaxPair a b = fc1tpbMinMaxPair b a := by
    intro a b
    unfold fc1tpbMinMaxPair
    rcases lt_trichotomy a b with hab | rfl | hba
    · have hnba : ¬ b < a := lt_asymm hab
      simp only [hab, hnba, ↓reduceIte]
    · rfl
    · have hnab : ¬ a < b := lt_asymm hba
      simp only [hba, hnab, ↓reduceIte]

  have hEdgeComm : ∀ a b : Fin V, cut2eabEdgeVert S a b = cut2eabEdgeVert S b a := by
    intro a b
    simp only [cut2eabEdgeVert, hMinMaxComm a b]

  have hEdgeProps : ∀ a b : Fin V, cut2eabHasUndirEdge S a b →
      V ≤ (cut2eabEdgeVert S a b).val ∧
      (cut2eabEdgeVert S a b).val < V + E_L.length ∧
      ι (Pi.single (cut2eabEdgeVert S a b) (1 : ℝ)) =
        (1 / 2 : ℝ) • ((Pi.single a (1 : ℝ) : Fin V → ℝ) +
          (Pi.single b (1 : ℝ) : Fin V → ℝ)) := by
    intro a b hab
    let p : Fin V × Fin V := fc1tpbMinMaxPair a b
    have hp_mem : p ∈ E_L := by
      dsimp only [E_L, cut2eabUndirEdgeList]
      rw [List.mem_dedup]
      rcases hab with hdir | hrev
      · exact List.mem_map_of_mem (f := fun e : Fin V × Fin V => fc1tpbMinMaxPair e.1 e.2) hdir
      · have hp_eq : p = (fun e : Fin V × Fin V => fc1tpbMinMaxPair e.1 e.2) (b, a) :=
          hMinMaxComm a b
        rw [hp_eq]
        exact List.mem_map_of_mem (f := fun e : Fin V × Fin V => fc1tpbMinMaxPair e.1 e.2) hrev
    let idx : ℕ := E_L.idxOf p
    have hidx : idx < E_L.length := List.idxOf_lt_length_of_mem hp_mem
    have hget : E_L[idx]'hidx = p := List.getElem_idxOf hidx
    have hev : cut2eabEdgeVert S a b =
        ⟨V + idx, by unfold cut2eabSdNumVerts; dsimp only [E_L] at hidx; omega⟩ := by
      unfold cut2eabEdgeVert
      dsimp only
      exact dif_pos hidx
    have hval : (cut2eabEdgeVert S a b).val = V + idx := congrArg Fin.val hev
    refine ⟨by omega, by omega, ?_⟩
    rw [hIotaSingle]
    unfold cut2eabSdVertBary
    dsimp only
    have hn1 : ¬ (cut2eabEdgeVert S a b).val < V := by omega
    have h2 : (cut2eabEdgeVert S a b).val < V + (cut2eabUndirEdgeList S).length := by
      change (cut2eabEdgeVert S a b).val < V + E_L.length
      omega
    rw [dif_neg hn1, dif_pos h2]
    have hsub : (cut2eabEdgeVert S a b).val - V = idx := by omega
    have helem : ∀ (k : ℕ) (hk : k < (cut2eabUndirEdgeList S).length),
        k = idx → (cut2eabUndirEdgeList S)[k]'hk = p := by
      rintro k hk rfl
      exact hget
    rw [helem _ _ hsub]
    dsimp only [p, fc1tpbMinMaxPair]
    by_cases hlt : a < b
    · simp only [hlt, ↓reduceIte]
    · simp only [hlt, ↓reduceIte, add_comm]

  have hFaceProps : ∀ i : Fin S.length,
      V + E_L.length ≤ (cut2eabFaceVert S i).val ∧
      ι (Pi.single (cut2eabFaceVert S i) (1 : ℝ)) =
        let t := S[i.val]'i.isLt
        (1 / 3 : ℝ) • ((Pi.single t.1 (1 : ℝ) : Fin V → ℝ) +
          (Pi.single t.2.1 (1 : ℝ) : Fin V → ℝ) +
          (Pi.single t.2.2 (1 : ℝ) : Fin V → ℝ)) := by
    intro i
    have hfval : (cut2eabFaceVert S i).val = V + E_L.length + i.val := rfl
    refine ⟨by omega, ?_⟩
    dsimp only
    rw [hIotaSingle]
    unfold cut2eabSdVertBary
    dsimp only
    have hn1 : ¬ (cut2eabFaceVert S i).val < V := by omega
    have hn2 : ¬ (cut2eabFaceVert S i).val < V + (cut2eabUndirEdgeList S).length := by
      change ¬ (cut2eabFaceVert S i).val < V + E_L.length
      omega
    rw [dif_neg hn1, dif_neg hn2]
    have hsub : (cut2eabFaceVert S i).val - V - (cut2eabUndirEdgeList S).length = i.val := by
      change (cut2eabFaceVert S i).val - V - E_L.length = i.val
      omega
    have helem : ∀ (k : ℕ) (hk : k < S.length), k = i.val → S[k]'hk = S[i.val]'i.isLt := by
      rintro k hk rfl
      rfl
    rw [helem _ _ hsub]

  have hSingleMem : ∀ {n : ℕ} (s : Finset (Fin n)) (u : Fin n),
      u ∈ s → (Pi.single u (1 : ℝ) : Fin n → ℝ) ∈ simplexCarrier n s := by
    intro n s u hu
    refine ⟨?_, ?_, ?_⟩
    · intro j
      by_cases hju : j = u
      · subst hju; simp only [Pi.single_eq_same]; norm_num
      · simp only [Pi.single_eq_of_ne hju, le_refl]
    · exact Fintype.sum_pi_single' u (1 : ℝ)
    · intro j hj
      have hju : j ≠ u := fun h => hj (h ▸ hu)
      simp only [Pi.single_eq_of_ne hju]

  have hComb3 : ∀ {n : ℕ} {s : Finset (Fin n)} {p0 p1 p2 : Fin n → ℝ} {c0 c1 c2 : ℝ},
      p0 ∈ simplexCarrier n s →
      p1 ∈ simplexCarrier n s →
      p2 ∈ simplexCarrier n s →
      0 ≤ c0 → 0 ≤ c1 → 0 ≤ c2 → c0 + c1 + c2 = 1 →
      c0 • p0 + c1 • p1 + c2 • p2 ∈ simplexCarrier n s := by
    intro n s p0 p1 p2 c0 c1 c2 hp0 hp1 hp2 hc0 hc1 hc2 hcsum
    refine ⟨?_, ?_, ?_⟩
    · intro j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (add_nonneg (mul_nonneg hc0 (hp0.1 j)) (mul_nonneg hc1 (hp1.1 j)))
        (mul_nonneg hc2 (hp2.1 j))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      rw [hp0.2.1, hp1.2.1, hp2.2.1]
      linarith
    · intro j hj
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hp0.2.2 j hj, hp1.2.2 j hj, hp2.2.2 j hj]
      ring

  have hBary3 : ∀ {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
      {q : Fin n → ℝ},
      q ∈ simplexCarrier n ({a, b, c} : Finset (Fin n)) →
      0 ≤ q a ∧ 0 ≤ q b ∧ 0 ≤ q c ∧
      q a + q b + q c = 1 ∧
      q = q a • (Pi.single a (1 : ℝ) : Fin n → ℝ) +
          q b • (Pi.single b (1 : ℝ) : Fin n → ℝ) +
          q c • (Pi.single c (1 : ℝ) : Fin n → ℝ) := by
    intro n a b c hab hbc hca q hq
    rcases hq with ⟨hq_nn, hq_sum, hq_supp⟩
    have hsum_abc : q a + q b + q c = 1 := by
      have hsub : ∑ j ∈ ({a, b, c} : Finset (Fin n)), q j = ∑ j : Fin n, q j :=
        Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hq_supp j hj)
      have ha_not : a ∉ ({b, c} : Finset (Fin n)) := by simp [hab, hca.symm]
      have hb_not : b ∉ ({c} : Finset (Fin n)) := by simp [hbc]
      have hcard_sum : ∑ j ∈ ({a, b, c} : Finset (Fin n)), q j = q a + (q b + q c) := by
        change ∑ j ∈ insert a ({b, c} : Finset (Fin n)), q j = _
        rw [Finset.sum_insert ha_not, Finset.sum_insert hb_not, Finset.sum_singleton]
      linarith
    refine ⟨hq_nn a, hq_nn b, hq_nn c, hsum_abc, ?_⟩
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hja : j = a
    · subst hja
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne hab, Pi.single_eq_of_ne hca.symm]
      ring
    · by_cases hjb : j = b
      · subst hjb
        simp only [Pi.single_eq_of_ne hab.symm, Pi.single_eq_same, Pi.single_eq_of_ne hbc]
        ring
      · by_cases hjc : j = c
        · subst hjc
          simp only [Pi.single_eq_of_ne hca, Pi.single_eq_of_ne hbc.symm, Pi.single_eq_same]
          ring
        · have hj_not : j ∉ ({a, b, c} : Finset (Fin n)) := by simp [hja, hjb, hjc]
          rw [hq_supp j hj_not]
          simp only [Pi.single_eq_of_ne hja, Pi.single_eq_of_ne hjb, Pi.single_eq_of_ne hjc]
          ring

  have hSumSet3 : ∀ {x₁ x₂ x₃ : Fin V}, x₁ ≠ x₂ → x₂ ≠ x₃ → x₃ ≠ x₁ →
      (Pi.single x₁ (1 : ℝ) : Fin V → ℝ) + Pi.single x₂ (1 : ℝ) + Pi.single x₃ (1 : ℝ) =
        fun q => if q ∈ ({x₁, x₂, x₃} : Finset (Fin V)) then (1 : ℝ) else 0 := by
    intro x₁ x₂ x₃ h12 h23 h31
    funext q
    simp only [Pi.add_apply, Finset.mem_insert, Finset.mem_singleton]
    by_cases hq1 : q = x₁
    · subst hq1
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne h12, Pi.single_eq_of_ne h31.symm,
        true_or, ↓reduceIte]
      ring
    · by_cases hq2 : q = x₂
      · subst hq2
        simp only [Pi.single_eq_of_ne h12.symm, Pi.single_eq_same, Pi.single_eq_of_ne h23,
          true_or, or_true, ↓reduceIte]
        ring
      · by_cases hq3 : q = x₃
        · subst hq3
          simp only [Pi.single_eq_of_ne h31, Pi.single_eq_of_ne h23.symm, Pi.single_eq_same,
            or_true, ↓reduceIte]
          ring
        · simp only [Pi.single_eq_of_ne hq1, Pi.single_eq_of_ne hq2, Pi.single_eq_of_ne hq3,
            hq1, hq2, hq3, or_self, ↓reduceIte]
          ring

  have hSubFlags : ∀ τ ∈ S', ∃ σ ∈ S,
      (∀ u ∈ dTriFinset τ, ι (Pi.single u (1 : ℝ)) ∈ zhSimplexCarrier V (dTriFinset σ)) ∧
      let p0 := ι (Pi.single τ.1 (1 : ℝ))
      let p1 := ι (Pi.single τ.2.1 (1 : ℝ))
      let p2 := ι (Pi.single τ.2.2 (1 : ℝ))
      0 < det2D (p1 σ.2.1 - p0 σ.2.1, p1 σ.2.2 - p0 σ.2.2)
                (p2 σ.2.1 - p0 σ.2.1, p2 σ.2.2 - p0 σ.2.2) := by
    intro τ hτ
    dsimp only [S', cut2eabSdTris] at hτ
    rcases List.mem_flatMap.mp hτ with ⟨i, _, hτ_in⟩
    let σ : CombTri V := S[i.val]'i.isLt
    have hσ_mem : σ ∈ S := List.getElem_mem i.isLt
    obtain ⟨hab, hbc, hca⟩ := hTriNe σ hσ_mem
    let a : Fin V := σ.1
    let b : Fin V := σ.2.1
    let c : Fin V := σ.2.2
    have hab_dir : (a, b) ∈ combDirEdges S := List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp [a, b]⟩
    have hbc_dir : (b, c) ∈ combDirEdges S := List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp [b, c]⟩
    have hca_dir : (c, a) ∈ combDirEdges S := List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp [c, a]⟩
    let ea : Fin V → ℝ := Pi.single a (1 : ℝ)
    let eb : Fin V → ℝ := Pi.single b (1 : ℝ)
    let ec : Fin V → ℝ := Pi.single c (1 : ℝ)
    have hea_mem : ea ∈ simplexCarrier V (dTriFinset σ) :=
      hSingleMem (dTriFinset σ) a (by simp [dTriFinset, a])
    have heb_mem : eb ∈ simplexCarrier V (dTriFinset σ) :=
      hSingleMem (dTriFinset σ) b (by simp [dTriFinset, b])
    have hec_mem : ec ∈ simplexCarrier V (dTriFinset σ) :=
      hSingleMem (dTriFinset σ) c (by simp [dTriFinset, c])
    let va : Fin V' := cut2eabOrigVert S a
    let vb : Fin V' := cut2eabOrigVert S b
    let vc : Fin V' := cut2eabOrigVert S c
    let eab : Fin V' := cut2eabEdgeVert S a b
    let ebc : Fin V' := cut2eabEdgeVert S b c
    let eca : Fin V' := cut2eabEdgeVert S c a
    let fi : Fin V' := cut2eabFaceVert S i
    have h_va : ι (Pi.single va (1 : ℝ)) = ea := hOrigHit a
    have h_vb : ι (Pi.single vb (1 : ℝ)) = eb := hOrigHit b
    have h_vc : ι (Pi.single vc (1 : ℝ)) = ec := hOrigHit c
    have h_eab : ι (Pi.single eab (1 : ℝ)) = (1 / 2 : ℝ) • (ea + eb) :=
      (hEdgeProps a b (Or.inl hab_dir)).2.2
    have h_ebc : ι (Pi.single ebc (1 : ℝ)) = (1 / 2 : ℝ) • (eb + ec) :=
      (hEdgeProps b c (Or.inl hbc_dir)).2.2
    have h_eca : ι (Pi.single eca (1 : ℝ)) = (1 / 2 : ℝ) • (ec + ea) :=
      (hEdgeProps c a (Or.inl hca_dir)).2.2
    have h_fi : ι (Pi.single fi (1 : ℝ)) = (1 / 3 : ℝ) • (ea + eb + ec) :=
      (hFaceProps i).2
    have h_va_mem : ι (Pi.single va (1 : ℝ)) ∈ zhSimplexCarrier V (dTriFinset σ) := by
      change ι (Pi.single va (1 : ℝ)) ∈ simplexCarrier V (dTriFinset σ)
      rwa [h_va]
    have h_vb_mem : ι (Pi.single vb (1 : ℝ)) ∈ zhSimplexCarrier V (dTriFinset σ) := by
      change ι (Pi.single vb (1 : ℝ)) ∈ simplexCarrier V (dTriFinset σ)
      rwa [h_vb]
    have h_vc_mem : ι (Pi.single vc (1 : ℝ)) ∈ zhSimplexCarrier V (dTriFinset σ) := by
      change ι (Pi.single vc (1 : ℝ)) ∈ simplexCarrier V (dTriFinset σ)
      rwa [h_vc]
    have h_eab_mem : ι (Pi.single eab (1 : ℝ)) ∈ zhSimplexCarrier V (dTriFinset σ) := by
      change ι (Pi.single eab (1 : ℝ)) ∈ simplexCarrier V (dTriFinset σ)
      have heq : ι (Pi.single eab (1 : ℝ)) =
          (1 / 2 : ℝ) • ea + (1 / 2 : ℝ) • eb + (0 : ℝ) • ec := by
        rw [h_eab]; funext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [heq]
      exact hComb3 hea_mem heb_mem hec_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h_ebc_mem : ι (Pi.single ebc (1 : ℝ)) ∈ zhSimplexCarrier V (dTriFinset σ) := by
      change ι (Pi.single ebc (1 : ℝ)) ∈ simplexCarrier V (dTriFinset σ)
      have heq : ι (Pi.single ebc (1 : ℝ)) =
          (0 : ℝ) • ea + (1 / 2 : ℝ) • eb + (1 / 2 : ℝ) • ec := by
        rw [h_ebc]; funext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [heq]
      exact hComb3 hea_mem heb_mem hec_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h_eca_mem : ι (Pi.single eca (1 : ℝ)) ∈ zhSimplexCarrier V (dTriFinset σ) := by
      change ι (Pi.single eca (1 : ℝ)) ∈ simplexCarrier V (dTriFinset σ)
      have heq : ι (Pi.single eca (1 : ℝ)) =
          (1 / 2 : ℝ) • ea + (0 : ℝ) • eb + (1 / 2 : ℝ) • ec := by
        rw [h_eca]; funext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [heq]
      exact hComb3 hea_mem heb_mem hec_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h_fi_mem : ι (Pi.single fi (1 : ℝ)) ∈ zhSimplexCarrier V (dTriFinset σ) := by
      change ι (Pi.single fi (1 : ℝ)) ∈ simplexCarrier V (dTriFinset σ)
      have heq : ι (Pi.single fi (1 : ℝ)) =
          (1 / 3 : ℝ) • ea + (1 / 3 : ℝ) • eb + (1 / 3 : ℝ) • ec := by
        rw [h_fi]; funext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [heq]
      exact hComb3 hea_mem heb_mem hec_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h_ea_b : ea σ.2.1 = 0 := by dsimp only [ea, a]; simp only [Pi.single_eq_of_ne hab.symm]
    have h_ea_c : ea σ.2.2 = 0 := by dsimp only [ea, a]; simp only [Pi.single_eq_of_ne hca]
    have h_eb_b : eb σ.2.1 = 1 := by dsimp only [eb, b]; simp only [Pi.single_eq_same]
    have h_eb_c : eb σ.2.2 = 0 := by dsimp only [eb, b]; simp only [Pi.single_eq_of_ne hbc.symm]
    have h_ec_b : ec σ.2.1 = 0 := by dsimp only [ec, c]; simp only [Pi.single_eq_of_ne hbc]
    have h_ec_c : ec σ.2.2 = 1 := by dsimp only [ec, c]; simp only [Pi.single_eq_same]
    change τ ∈ [(va, eab, fi), (eab, vb, fi), (vb, ebc, fi),
                (ebc, vc, fi), (vc, eca, fi), (eca, va, fi)] at hτ_in
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ_in
    refine ⟨σ, hσ_mem, ?_, ?_⟩
    · intro u hu
      rcases hτ_in with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu;
         rcases hu with rfl | rfl | rfl)
      · exact h_va_mem
      · exact h_eab_mem
      · exact h_fi_mem
      · exact h_eab_mem
      · exact h_vb_mem
      · exact h_fi_mem
      · exact h_vb_mem
      · exact h_ebc_mem
      · exact h_fi_mem
      · exact h_ebc_mem
      · exact h_vc_mem
      · exact h_fi_mem
      · exact h_vc_mem
      · exact h_eca_mem
      · exact h_fi_mem
      · exact h_eca_mem
      · exact h_va_mem
      · exact h_fi_mem
    · rcases hτ_in with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only;
         simp only [h_va, h_vb, h_vc, h_eab, h_ebc, h_eca, h_fi,
           Pi.add_apply, Pi.smul_apply, smul_eq_mul,
           h_ea_b, h_ea_c, h_eb_b, h_eb_c, h_ec_b, h_ec_c, det2D];
         norm_num)

  have hFlagRep : ∀ z ∈ surf2Carrier V' (S'.map dTriFinset),
      ∃ (i : Fin S.length) (x y u : Fin V) (lv le lf : ℝ),
        let σ := S[i.val]'i.isLt
        dTriFinset σ = ({x, y, u} : Finset (Fin V)) ∧
        x ≠ y ∧ y ≠ u ∧ u ≠ x ∧
        cut2eabHasUndirEdge S x y ∧
        0 ≤ lv ∧ 0 ≤ le ∧ 0 ≤ lf ∧
        lv + le + lf = 1 ∧
        z = lv • (Pi.single (cut2eabOrigVert S x) (1 : ℝ) : Fin V' → ℝ) +
            le • (Pi.single (cut2eabEdgeVert S x y) (1 : ℝ) : Fin V' → ℝ) +
            lf • (Pi.single (cut2eabFaceVert S i) (1 : ℝ) : Fin V' → ℝ) ∧
        ι z = (lv + le / 2 + lf / 3) • (Pi.single x (1 : ℝ) : Fin V → ℝ) +
              (le / 2 + lf / 3) • (Pi.single y (1 : ℝ) : Fin V → ℝ) +
              (lf / 3) • (Pi.single u (1 : ℝ) : Fin V → ℝ) ∧
        (ι z) x = lv + le / 2 + lf / 3 ∧
        (ι z) y = le / 2 + lf / 3 ∧
        (ι z) u = lf / 3 ∧
        (∀ q : Fin V, q ∉ ({x, y, u} : Finset (Fin V)) → (ι z) q = 0) ∧
        (∀ q : Fin V, (ι z) q ≤ (ι z) x) := by
    intro z hz
    rcases hz with ⟨f, hf_mem, hz_simp⟩
    rcases List.mem_map.mp hf_mem with ⟨τ, hτ_mem, rfl⟩
    dsimp only [S', cut2eabSdTris] at hτ_mem
    rcases List.mem_flatMap.mp hτ_mem with ⟨i, _, hτ_in⟩
    let σ : CombTri V := S[i.val]'i.isLt
    have hσ_mem : σ ∈ S := List.getElem_mem i.isLt
    obtain ⟨hab, hbc, hca⟩ := hTriNe σ hσ_mem
    let a : Fin V := σ.1
    let b : Fin V := σ.2.1
    let c : Fin V := σ.2.2
    have hab_dir : (a, b) ∈ combDirEdges S := List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp [a, b]⟩
    have hbc_dir : (b, c) ∈ combDirEdges S := List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp [b, c]⟩
    have hca_dir : (c, a) ∈ combDirEdges S := List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp [c, a]⟩
    let va : Fin V' := cut2eabOrigVert S a
    let vb : Fin V' := cut2eabOrigVert S b
    let vc : Fin V' := cut2eabOrigVert S c
    let eab : Fin V' := cut2eabEdgeVert S a b
    let ebc : Fin V' := cut2eabEdgeVert S b c
    let eca : Fin V' := cut2eabEdgeVert S c a
    let fi : Fin V' := cut2eabFaceVert S i
    change τ ∈ [(va, eab, fi), (eab, vb, fi), (vb, ebc, fi),
                (ebc, vc, fi), (vc, eca, fi), (eca, va, fi)] at hτ_in
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ_in
    have hPerm6 : ∃ x y u : Fin V,
        dTriFinset σ = ({x, y, u} : Finset (Fin V)) ∧
        x ≠ y ∧ y ≠ u ∧ u ≠ x ∧
        cut2eabHasUndirEdge S x y ∧
        dTriFinset τ = {cut2eabOrigVert S x, cut2eabEdgeVert S x y, fi} := by
      rcases hτ_in with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨a, b, c, rfl, hab, hbc, hca, Or.inl hab_dir, rfl⟩
      · refine ⟨b, a, c, ?_, hab.symm, hca.symm, hbc.symm, Or.inr hab_dir, ?_⟩
        · ext q; simp only [dTriFinset, a, b, c, Finset.mem_insert, Finset.mem_singleton]; tauto
        · dsimp only [dTriFinset, vb, eab]
          rw [← hEdgeComm a b]
          ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · refine ⟨b, c, a, ?_, hbc, hca, hab, Or.inl hbc_dir, rfl⟩
        ext q; simp only [dTriFinset, a, b, c, Finset.mem_insert, Finset.mem_singleton]; tauto
      · refine ⟨c, b, a, ?_, hbc.symm, hab.symm, hca.symm, Or.inr hbc_dir, ?_⟩
        · ext q; simp only [dTriFinset, a, b, c, Finset.mem_insert, Finset.mem_singleton]; tauto
        · dsimp only [dTriFinset, vc, ebc]
          rw [← hEdgeComm b c]
          ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · refine ⟨c, a, b, ?_, hca, hab, hbc, Or.inl hca_dir, rfl⟩
        ext q; simp only [dTriFinset, a, b, c, Finset.mem_insert, Finset.mem_singleton]; tauto
      · refine ⟨a, c, b, ?_, hca.symm, hbc.symm, hab.symm, Or.inr hca_dir, ?_⟩
        · ext q; simp only [dTriFinset, a, b, c, Finset.mem_insert, Finset.mem_singleton]; tauto
        · dsimp only [dTriFinset, va, eca]
          rw [← hEdgeComm c a]
          ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    obtain ⟨x, y, u, hσ_set, hxy, hyu, hux, hxy_undir, hτ_set⟩ := hPerm6
    let vx : Fin V' := cut2eabOrigVert S x
    let exy : Fin V' := cut2eabEdgeVert S x y
    have hvx_lt : vx.val < V := x.isLt
    obtain ⟨hexy_lo, hexy_hi, hexy_img⟩ := hEdgeProps x y hxy_undir
    obtain ⟨hfi_lo, hfi_img⟩ := hFaceProps i
    have hne_ve : vx ≠ exy := fun h => by have := congrArg Fin.val h; omega
    have hne_ef : exy ≠ fi := fun h => by have := congrArg Fin.val h; omega
    have hne_fv : fi ≠ vx := fun h => by have := congrArg Fin.val h; omega
    rw [hτ_set] at hz_simp
    obtain ⟨hlv, hle, hlf, hl_sum, hz_eq⟩ := hBary3 hne_ve hne_ef hne_fv hz_simp
    let lv : ℝ := z vx
    let le : ℝ := z exy
    let lf : ℝ := z fi
    have hSumEq : (Pi.single a (1 : ℝ) : Fin V → ℝ) + Pi.single b (1 : ℝ) + Pi.single c (1 : ℝ) =
        (Pi.single x (1 : ℝ) : Fin V → ℝ) + Pi.single y (1 : ℝ) + Pi.single u (1 : ℝ) := by
      rw [hSumSet3 hab hbc hca, hSumSet3 hxy hyu hux]
      have hset : ({a, b, c} : Finset (Fin V)) = {x, y, u} := hσ_set
      rw [hset]
    have hfi_xyu : ι (Pi.single fi (1 : ℝ)) =
        (1 / 3 : ℝ) • ((Pi.single x (1 : ℝ) : Fin V → ℝ) +
          Pi.single y (1 : ℝ) + Pi.single u (1 : ℝ)) := by
      dsimp only at hfi_img
      change ι (Pi.single fi (1 : ℝ)) =
        (1 / 3 : ℝ) • ((Pi.single a (1 : ℝ) : Fin V → ℝ) +
          Pi.single b (1 : ℝ) + Pi.single c (1 : ℝ)) at hfi_img
      rw [hfi_img, hSumEq]
    have hιz : ι z =
        (lv + le / 2 + lf / 3) • (Pi.single x (1 : ℝ) : Fin V → ℝ) +
        (le / 2 + lf / 3) • (Pi.single y (1 : ℝ) : Fin V → ℝ) +
        (lf / 3) • (Pi.single u (1 : ℝ) : Fin V → ℝ) := by
      conv_lhs => rw [hz_eq]
      simp only [map_add, map_smul]
      change lv • ι (Pi.single vx (1 : ℝ)) +
        le • ι (Pi.single exy (1 : ℝ)) +
        lf • ι (Pi.single fi (1 : ℝ)) = _
      rw [hOrigHit x, hexy_img, hfi_xyu]
      funext q
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hιx : (ι z) x = lv + le / 2 + lf / 3 := by
      rw [hιz]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
        Pi.single_eq_of_ne hxy, Pi.single_eq_of_ne hux.symm]
      ring
    have hιy : (ι z) y = le / 2 + lf / 3 := by
      rw [hιz]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hxy.symm,
        Pi.single_eq_same, Pi.single_eq_of_ne hyu]
      ring
    have hιu : (ι z) u = lf / 3 := by
      rw [hιz]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hux,
        Pi.single_eq_of_ne hyu.symm, Pi.single_eq_same]
      ring
    have hιout : ∀ q : Fin V, q ∉ ({x, y, u} : Finset (Fin V)) → (ι z) q = 0 := by
      intro q hq
      have hqx : q ≠ x := fun h => hq (by simp [h])
      have hqy : q ≠ y := fun h => hq (by simp [h])
      have hqu : q ≠ u := fun h => hq (by simp [h])
      rw [hιz]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne hqx, Pi.single_eq_of_ne hqy, Pi.single_eq_of_ne hqu]
      ring
    have hιmax : ∀ q : Fin V, (ι z) q ≤ (ι z) x := by
      intro q
      by_cases hqx : q = x
      · subst hqx; exact le_rfl
      · by_cases hqy : q = y
        · subst hqy; linarith
        · by_cases hqu : q = u
          · subst hqu; linarith
          · have hq_not : q ∉ ({x, y, u} : Finset (Fin V)) := by simp [hqx, hqy, hqu]
            have h0 := hιout q hq_not
            linarith
    exact ⟨i, x, y, u, lv, le, lf, hσ_set, hxy, hyu, hux, hxy_undir,
      hlv, hle, hlf, hl_sum, hz_eq, hιz, hιx, hιy, hιu, hιout, hιmax⟩

  have hImgEq :
      ι '' (surf2Carrier V' (S'.map dTriFinset)) = surf2Carrier V (S.map dTriFinset) := by
    apply Set.Subset.antisymm
    · rintro w ⟨z, hz, rfl⟩
      obtain ⟨i, x, y, u, lv, le, lf, hσ_set, _, _, _, _, hlv, hle, hlf, hl_sum,
        _, hιz, _, _, _, _, _⟩ := hFlagRep z hz
      let σ : CombTri V := S[i.val]'i.isLt
      have hσ_mem : σ ∈ S := List.getElem_mem i.isLt
      refine ⟨dTriFinset σ, List.mem_map_of_mem hσ_mem, ?_⟩
      rw [hσ_set, hιz]
      exact hComb3
        (hSingleMem ({x, y, u} : Finset (Fin V)) x (by simp))
        (hSingleMem ({x, y, u} : Finset (Fin V)) y (by simp))
        (hSingleMem ({x, y, u} : Finset (Fin V)) u (by simp))
        (by linarith) (by linarith) (by linarith) (by linarith)
    · intro w hw
      rcases hw with ⟨f, hf_mem, hw_simp⟩
      rcases List.mem_map.mp hf_mem with ⟨σ₀, hσ₀_mem, rfl⟩
      rcases List.mem_iff_getElem.mp hσ₀_mem with ⟨idx_σ, hidx_σ, hσ₀_eq⟩
      let i : Fin S.length := ⟨idx_σ, hidx_σ⟩
      let σ : CombTri V := S[i.val]'i.isLt
      have hσ_eq : σ = σ₀ := hσ₀_eq
      rw [← hσ_eq] at hw_simp
      have hσ_mem : σ ∈ S := List.getElem_mem i.isLt
      obtain ⟨hab, hbc, hca⟩ := hTriNe σ hσ_mem
      let a : Fin V := σ.1
      let b : Fin V := σ.2.1
      let c : Fin V := σ.2.2
      have hab_dir : (a, b) ∈ combDirEdges S := List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp [a, b]⟩
      have hbc_dir : (b, c) ∈ combDirEdges S := List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp [b, c]⟩
      have hca_dir : (c, a) ∈ combDirEdges S := List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp [c, a]⟩
      let va : Fin V' := cut2eabOrigVert S a
      let vb : Fin V' := cut2eabOrigVert S b
      let vc : Fin V' := cut2eabOrigVert S c
      let eab : Fin V' := cut2eabEdgeVert S a b
      let ebc : Fin V' := cut2eabEdgeVert S b c
      let eca : Fin V' := cut2eabEdgeVert S c a
      let fi : Fin V' := cut2eabFaceVert S i
      have hBlockMem : ∀ τ ∈ ([(va, eab, fi), (eab, vb, fi), (vb, ebc, fi),
          (ebc, vc, fi), (vc, eca, fi), (eca, va, fi)] : List (CombTri V')), τ ∈ S' := by
        intro τ hτ_b
        dsimp only [S', cut2eabSdTris]
        exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hτ_b⟩
      have hLiftPerm : ∀ (x y u : Fin V) (τ : CombTri V'),
          dTriFinset σ = ({x, y, u} : Finset (Fin V)) →
          x ≠ y → y ≠ u → u ≠ x →
          cut2eabHasUndirEdge S x y →
          τ ∈ S' →
          dTriFinset τ = {cut2eabOrigVert S x, cut2eabEdgeVert S x y, fi} →
          w u ≤ w y → w y ≤ w x →
          w ∈ ι '' (surf2Carrier V' (S'.map dTriFinset)) := by
        intro x y u τ hσ_set hxy hyu hux hxy_undir hτ_S' hτ_set h_uy h_yx
        have hw_xyu : w ∈ simplexCarrier V ({x, y, u} : Finset (Fin V)) := by
          rwa [← hσ_set]
        obtain ⟨_, _, hwu_nn, hw_sum, hw_eq⟩ := hBary3 hxy hyu hux hw_xyu
        let lv : ℝ := w x - w y
        let le : ℝ := 2 * (w y - w u)
        let lf : ℝ := 3 * w u
        let vx : Fin V' := cut2eabOrigVert S x
        let exy : Fin V' := cut2eabEdgeVert S x y
        let z : Fin V' → ℝ :=
          lv • (Pi.single vx (1 : ℝ) : Fin V' → ℝ) +
          le • (Pi.single exy (1 : ℝ) : Fin V' → ℝ) +
          lf • (Pi.single fi (1 : ℝ) : Fin V' → ℝ)
        have hz_simp : z ∈ simplexCarrier V' (dTriFinset τ) := by
          rw [hτ_set]
          exact hComb3
            (hSingleMem ({vx, exy, fi} : Finset (Fin V')) vx (by simp))
            (hSingleMem ({vx, exy, fi} : Finset (Fin V')) exy (by simp))
            (hSingleMem ({vx, exy, fi} : Finset (Fin V')) fi (by simp))
            (by dsimp only [lv]; linarith)
            (by dsimp only [le]; linarith)
            (by dsimp only [lf]; linarith)
            (by dsimp only [lv, le, lf]; linarith)
        have hz_carr : z ∈ surf2Carrier V' (S'.map dTriFinset) :=
          ⟨dTriFinset τ, List.mem_map_of_mem hτ_S', hz_simp⟩
        have hSumEq : (Pi.single a (1 : ℝ) : Fin V → ℝ) + Pi.single b (1 : ℝ) + Pi.single c (1 : ℝ) =
            (Pi.single x (1 : ℝ) : Fin V → ℝ) + Pi.single y (1 : ℝ) + Pi.single u (1 : ℝ) := by
          rw [hSumSet3 hab hbc hca, hSumSet3 hxy hyu hux]
          have hset : ({a, b, c} : Finset (Fin V)) = {x, y, u} := hσ_set
          rw [hset]
        have hfi_xyu : ι (Pi.single fi (1 : ℝ)) =
            (1 / 3 : ℝ) • ((Pi.single x (1 : ℝ) : Fin V → ℝ) +
              Pi.single y (1 : ℝ) + Pi.single u (1 : ℝ)) := by
          have hfi_img := (hFaceProps i).2
          dsimp only at hfi_img
          change ι (Pi.single fi (1 : ℝ)) =
            (1 / 3 : ℝ) • ((Pi.single a (1 : ℝ) : Fin V → ℝ) +
              Pi.single b (1 : ℝ) + Pi.single c (1 : ℝ)) at hfi_img
          rw [hfi_img, hSumEq]
        refine ⟨z, hz_carr, ?_⟩
        dsimp only [z]
        simp only [map_add, map_smul]
        rw [hOrigHit x, (hEdgeProps x y hxy_undir).2.2, hfi_xyu]
        conv_rhs => rw [hw_eq]
        dsimp only [lv, le, lf]
        funext q
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rcases le_total (w a) (w b) with hab_w | hba_w
      · rcases le_total (w b) (w c) with hbc_w | hcb_w
        · refine hLiftPerm c b a (ebc, vc, fi) ?_ hbc.symm hab.symm hca.symm
            (Or.inr hbc_dir) (hBlockMem _ (by simp)) ?_ hab_w hbc_w
          · ext q; simp only [dTriFinset, a, b, c, Finset.mem_insert, Finset.mem_singleton]; tauto
          · dsimp only [dTriFinset, vc, ebc]; rw [← hEdgeComm b c]
            ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        · rcases le_total (w a) (w c) with hac_w | hca_w
          · refine hLiftPerm b c a (vb, ebc, fi) ?_ hbc hca hab
              (Or.inl hbc_dir) (hBlockMem _ (by simp)) rfl hac_w hcb_w
            ext q; simp only [dTriFinset, a, b, c, Finset.mem_insert, Finset.mem_singleton]; tauto
          · refine hLiftPerm b a c (eab, vb, fi) ?_ hab.symm hca.symm hbc.symm
              (Or.inr hab_dir) (hBlockMem _ (by simp)) ?_ hca_w hab_w
            · ext q; simp only [dTriFinset, a, b, c, Finset.mem_insert, Finset.mem_singleton]; tauto
            · dsimp only [dTriFinset, vb, eab]; rw [← hEdgeComm a b]
              ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · rcases le_total (w a) (w c) with hac_w | hca_w
        · refine hLiftPerm c a b (vc, eca, fi) ?_ hca hab hbc
            (Or.inl hca_dir) (hBlockMem _ (by simp)) rfl hba_w hac_w
          ext q; simp only [dTriFinset, a, b, c, Finset.mem_insert, Finset.mem_singleton]; tauto
        · rcases le_total (w b) (w c) with hbc_w | hcb_w
          · refine hLiftPerm a c b (eca, va, fi) ?_ hca.symm hbc.symm hab.symm
              (Or.inr hca_dir) (hBlockMem _ (by simp)) ?_ hbc_w hca_w
            · ext q; simp only [dTriFinset, a, b, c, Finset.mem_insert, Finset.mem_singleton]; tauto
            · dsimp only [dTriFinset, va, eca]; rw [← hEdgeComm c a]
              ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          · exact hLiftPerm a b c (va, eab, fi) rfl hab hbc hca
              (Or.inl hab_dir) (hBlockMem _ (by simp)) rfl hcb_w hba_w

  have hInjOn : Set.InjOn ι (surf2Carrier V' (S'.map dTriFinset)) := by
    intro z₁ hz₁ z₂ hz₂ hι_eq
    let w : Fin V → ℝ := ι z₁
    have hw₁ : ι z₁ = w := rfl
    have hw₂ : ι z₂ = w := hι_eq.symm
    obtain ⟨i₁, x₁, y₁, u₁, lv₁, le₁, lf₁, hset₁, hxy₁, hyu₁, hux₁, _,
      hlv₁, hle₁, hlf₁, hsum₁, hz₁_eq, _, hwx₁, hwy₁, hwu₁, hsupp₁, hmax₁⟩ := hFlagRep z₁ hz₁
    obtain ⟨i₂, x₂, y₂, u₂, lv₂, le₂, lf₂, hset₂, hxy₂, hyu₂, hux₂, _,
      hlv₂, hle₂, hlf₂, hsum₂, hz₂_eq, _, hwx₂, hwy₂, hwu₂, hsupp₂, hmax₂⟩ := hFlagRep z₂ hz₂
    rw [hw₁] at hwx₁ hwy₁ hwu₁ hsupp₁ hmax₁
    rw [hw₂] at hwx₂ hwy₂ hwu₂ hsupp₂ hmax₂
    have hFacePos : ∀ (ia ib : Fin S.length) (xa ya ua xb yb ub : Fin V)
        (lva lea lfa lvb leb lfb : ℝ),
        dTriFinset (S[ia.val]'ia.isLt) = ({xa, ya, ua} : Finset (Fin V)) →
        dTriFinset (S[ib.val]'ib.isLt) = ({xb, yb, ub} : Finset (Fin V)) →
        xa ≠ ya → ya ≠ ua → ua ≠ xa →
        xb ≠ yb → yb ≠ ub → ub ≠ xb →
        0 ≤ lva → 0 ≤ lea → 0 < lfa →
        0 ≤ lvb → 0 ≤ leb → 0 ≤ lfb →
        w xa = lva + lea / 2 + lfa / 3 →
        w ya = lea / 2 + lfa / 3 →
        w ua = lfa / 3 →
        w xb = lvb + leb / 2 + lfb / 3 →
        w yb = leb / 2 + lfb / 3 →
        w ub = lfb / 3 →
        (∀ q : Fin V, q ∉ ({xb, yb, ub} : Finset (Fin V)) → w q = 0) →
        ia = ib ∧ w ua = w ub := by
      intro ia ib xa ya ua xb yb ub lva lea lfa lvb leb lfb
        hs_a hs_b hxy_a hyu_a hux_a hxy_b hyu_b hux_b
        hlva hlea hlfa_pos hlvb hleb hlfb
        hw_xa hw_ya hw_ua hw_xb hw_yb hw_ub hsupp_b
      have hsub : ({xa, ya, ua} : Finset (Fin V)) ⊆ {xb, yb, ub} := by
        intro q hq
        by_contra hnot
        have h0 := hsupp_b q hnot
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl <;> linarith
      have hcard_a : ({xa, ya, ua} : Finset (Fin V)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hxy_a, hux_a.symm]),
            Finset.card_insert_of_notMem (by simp [hyu_a]), Finset.card_singleton]
      have hcard_b : ({xb, yb, ub} : Finset (Fin V)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hxy_b, hux_b.symm]),
            Finset.card_insert_of_notMem (by simp [hyu_b]), Finset.card_singleton]
      have hset_eq : ({xa, ya, ua} : Finset (Fin V)) = {xb, yb, ub} :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      have hd_eq : dTriFinset (S[ia.val]'ia.isLt) = dTriFinset (S[ib.val]'ib.isLt) :=
        hs_a.trans (hset_eq.trans hs_b.symm)
      have hmap_ia : (S.map dTriFinset)[ia.val]'(by simp) = dTriFinset (S[ia.val]'ia.isLt) :=
        List.getElem_map _
      have hmap_ib : (S.map dTriFinset)[ib.val]'(by simp) = dTriFinset (S[ib.val]'ib.isLt) :=
        List.getElem_map _
      have hia_ib : ia = ib :=
        Fin.ext ((hNodup.getElem_inj_iff).mp (hmap_ia.trans (hd_eq.trans hmap_ib.symm)))
      have hua_in : ua ∈ ({xb, yb, ub} : Finset (Fin V)) := by rw [← hset_eq]; simp
      have hub_in : ub ∈ ({xa, ya, ua} : Finset (Fin V)) := by rw [hset_eq]; simp
      have hle1 : w ub ≤ w ua := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hua_in
        rcases hua_in with rfl | rfl | rfl <;> linarith
      have hle2 : w ua ≤ w ub := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hub_in
        rcases hub_in with rfl | rfl | rfl <;> linarith
      exact ⟨hia_ib, le_antisymm hle2 hle1⟩
    have hwx_eq : w x₁ = w x₂ := le_antisymm (hmax₂ x₁) (hmax₁ x₂)
    have hwu_eq : w u₁ = w u₂ := by
      rcases lt_or_eq_of_le hlf₁ with hlf₁_pos | hlf₁_zero
      · exact (hFacePos i₁ i₂ x₁ y₁ u₁ x₂ y₂ u₂ lv₁ le₁ lf₁ lv₂ le₂ lf₂
          hset₁ hset₂ hxy₁ hyu₁ hux₁ hxy₂ hyu₂ hux₂
          hlv₁ hle₁ hlf₁_pos hlv₂ hle₂ hlf₂
          hwx₁ hwy₁ hwu₁ hwx₂ hwy₂ hwu₂ hsupp₂).2
      · rcases lt_or_eq_of_le hlf₂ with hlf₂_pos | hlf₂_zero
        · exfalso
          have hrev := (hFacePos i₂ i₁ x₂ y₂ u₂ x₁ y₁ u₁ lv₂ le₂ lf₂ lv₁ le₁ lf₁
            hset₂ hset₁ hxy₂ hyu₂ hux₂ hxy₁ hyu₁ hux₁
            hlv₂ hle₂ hlf₂_pos hlv₁ hle₁ hlf₁
            hwx₂ hwy₂ hwu₂ hwx₁ hwy₁ hwu₁ hsupp₁).2
          linarith
        · linarith
    have hwy_eq : w y₁ = w y₂ := by linarith
    have hlf_eq : lf₁ = lf₂ := by linarith
    have hle_eq : le₁ = le₂ := by linarith
    have hlv_eq : lv₁ = lv₂ := by linarith
    have hTerm1 : lv₁ • (Pi.single (cut2eabOrigVert S x₁) (1 : ℝ) : Fin V' → ℝ) =
        lv₂ • (Pi.single (cut2eabOrigVert S x₂) (1 : ℝ) : Fin V' → ℝ) := by
      rcases eq_or_lt_of_le hlv₁ with h0 | hpos
      · rw [← h0, ← hlv_eq, ← h0, zero_smul, zero_smul]
      · have hx_eq : x₁ = x₂ := by
          by_contra hne
          by_cases hxy' : x₁ = y₂
          · subst hxy'; linarith
          · by_cases hxu' : x₁ = u₂
            · subst hxu'; linarith
            · have hnot : x₁ ∉ ({x₂, y₂, u₂} : Finset (Fin V)) := by simp [hne, hxy', hxu']
              have h0 := hsupp₂ x₁ hnot
              linarith
        rw [hlv_eq, hx_eq]
    have hTerm2 : le₁ • (Pi.single (cut2eabEdgeVert S x₁ y₁) (1 : ℝ) : Fin V' → ℝ) =
        le₂ • (Pi.single (cut2eabEdgeVert S x₂ y₂) (1 : ℝ) : Fin V' → ℝ) := by
      rcases eq_or_lt_of_le hle₁ with h0 | hpos
      · rw [← h0, ← hle_eq, ← h0, zero_smul, zero_smul]
      · have hx₁_mem : x₁ ∈ ({x₂, y₂} : Finset (Fin V)) := by
          by_contra hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          by_cases hxu' : x₁ = u₂
          · subst hxu'; linarith
          · have hnot3 : x₁ ∉ ({x₂, y₂, u₂} : Finset (Fin V)) := by
              simp [hnot.1, hnot.2, hxu']
            have h0 := hsupp₂ x₁ hnot3
            linarith
        have hy₁_mem : y₁ ∈ ({x₂, y₂} : Finset (Fin V)) := by
          by_contra hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          by_cases hyu' : y₁ = u₂
          · subst hyu'; linarith
          · have hnot3 : y₁ ∉ ({x₂, y₂, u₂} : Finset (Fin V)) := by
              simp [hnot.1, hnot.2, hyu']
            have h0 := hsupp₂ y₁ hnot3
            linarith
        have he_eq : cut2eabEdgeVert S x₁ y₁ = cut2eabEdgeVert S x₂ y₂ := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁_mem hy₁_mem
          rcases hx₁_mem with rfl | rfl <;> rcases hy₁_mem with rfl | rfl
          · exact absurd rfl hxy₁
          · rfl
          · exact hEdgeComm x₁ y₁
          · exact absurd rfl hxy₁
        rw [hle_eq, he_eq]
    have hTerm3 : lf₁ • (Pi.single (cut2eabFaceVert S i₁) (1 : ℝ) : Fin V' → ℝ) =
        lf₂ • (Pi.single (cut2eabFaceVert S i₂) (1 : ℝ) : Fin V' → ℝ) := by
      rcases eq_or_lt_of_le hlf₁ with h0 | hpos
      · rw [← h0, ← hlf_eq, ← h0, zero_smul, zero_smul]
      · have hi_eq : i₁ = i₂ := (hFacePos i₁ i₂ x₁ y₁ u₁ x₂ y₂ u₂ lv₁ le₁ lf₁ lv₂ le₂ lf₂
          hset₁ hset₂ hxy₁ hyu₁ hux₁ hxy₂ hyu₂ hux₂
          hlv₁ hle₁ hpos hlv₂ hle₂ hlf₂
          hwx₁ hwy₁ hwu₁ hwx₂ hwy₂ hwu₂ hsupp₂).1
        rw [hlf_eq, hi_eq]
    rw [hz₁_eq, hz₂_eq, hTerm1, hTerm2, hTerm3]

  have hFlatMapPair : ∀ {α β : Type} (g₁ g₂ : α → β) (l : List α),
      let fl := l.flatMap (fun x => [g₁ x, g₂ x])
      fl.length = 2 * l.length ∧
      ∀ (k : ℕ) (hk : k < l.length) (h0 : 2 * k < fl.length) (h1 : 2 * k + 1 < fl.length),
        fl[2 * k]'h0 = g₁ (l[k]'hk) ∧ fl[2 * k + 1]'h1 = g₂ (l[k]'hk) := by
    intro α β g₁ g₂ l
    induction l with
    | nil =>
      refine ⟨rfl, ?_⟩
      intro k hk
      exact absurd hk (Nat.not_lt_zero k)
    | cons a as ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons] at ih ⊢
      refine ⟨by omega, ?_⟩
      intro k hk h0 h1
      cases k with
      | zero => exact ⟨rfl, rfl⟩
      | succ k' =>
        have hk' : k' < as.length := by omega
        have h0' : 2 * k' < (as.flatMap (fun x => [g₁ x, g₂ x])).length := by omega
        have h1' : 2 * k' + 1 < (as.flatMap (fun x => [g₁ x, g₂ x])).length := by omega
        exact ih.2 k' hk' h0' h1'

  have hBdryZ : ∀ (C : List (Fin V)) (z : Fin (C.length + 1) → ℝ),
      0 < C.length →
      (∀ i : Fin C.length,
        cut2eabHasUndirEdge S (C[i.val]'i.isLt)
          (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) →
      z (Fin.last C.length) = z 0 + 1 →
      (∀ i : Fin C.length, z i.castSucc < z i.succ) →
      let C' := cut2eabLiftCycle S C
      let z' : Fin (C'.length + 1) → ℝ := cut2eabSubdivZ z
      z' (Fin.last C'.length) = z' 0 + 1 ∧
      (∀ s : Fin C'.length, z' s.castSucc < z' s.succ) ∧
      (∀ s : Fin C'.length, ∃ (i : Fin C.length) (α₀ α₁ : ℝ),
        0 ≤ α₀ ∧ α₀ < α₁ ∧ α₁ ≤ 1 ∧
        ∀ β ∈ Set.Icc (0 : ℝ) 1,
          let α := (1 - β) * α₀ + β * α₁
          ι ((1 - β) • (Pi.single (C'[s.val]'s.isLt) (1 : ℝ) : Fin V' → ℝ) +
             β • (Pi.single (C'[(s.val + 1) % C'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt))) (1 : ℝ) : Fin V' → ℝ)) =
            (1 - α) • (Pi.single (C[i.val]'i.isLt) (1 : ℝ) : Fin V → ℝ) +
            α • (Pi.single (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) (1 : ℝ) : Fin V → ℝ) ∧
          (1 - β) * z' s.castSucc + β * z' s.succ = (1 - α) * z i.castSucc + α * z i.succ) := by
    intro C z hL_pos hEdges hz_per hz_mono
    dsimp only
    let L : ℕ := C.length
    let C' : List (Fin V') := cut2eabLiftCycle S C
    let g₁ : Fin L → Fin V' := fun k => cut2eabOrigVert S (C[k.val]'k.isLt)
    let g₂ : Fin L → Fin V' := fun k =>
      cut2eabEdgeVert S (C[k.val]'k.isLt) (C[(k.val + 1) % L]'(Nat.mod_lt _ hL_pos))
    have hPair := hFlatMapPair g₁ g₂ (List.finRange L)
    have hC'_def : C' = (List.finRange L).flatMap (fun x => [g₁ x, g₂ x]) := rfl
    have hC'_len : (cut2eabLiftCycle S C).length = 2 * L := by
      change C'.length = 2 * L
      rw [hC'_def, hPair.1, List.length_finRange]
    have hFinRangeGet : ∀ (i : Fin L) (hi : i.val < (List.finRange L).length),
        (List.finRange L)[i.val]'hi = i := by
      intro i hi
      apply Fin.ext
      simp [List.getElem_finRange]
    have hC'_even : ∀ (i : Fin L) (h0 : 2 * i.val < C'.length),
        C'[2 * i.val]'h0 = cut2eabOrigVert S (C[i.val]'i.isLt) := by
      intro i h0
      have hi : i.val < (List.finRange L).length := by rw [List.length_finRange]; exact i.isLt
      have h0' : 2 * i.val < ((List.finRange L).flatMap (fun x => [g₁ x, g₂ x])).length := h0
      have h1' : 2 * i.val + 1 < ((List.finRange L).flatMap (fun x => [g₁ x, g₂ x])).length := by
        change 2 * i.val + 1 < (cut2eabLiftCycle S C).length; omega
      have hev := (hPair.2 i.val hi h0' h1').1
      change ((List.finRange L).flatMap (fun x => [g₁ x, g₂ x]))[2 * i.val]'h0' = _
      rw [hev, hFinRangeGet i hi]
    have hC'_odd : ∀ (i : Fin L) (h1 : 2 * i.val + 1 < C'.length),
        C'[2 * i.val + 1]'h1 =
          cut2eabEdgeVert S (C[i.val]'i.isLt) (C[(i.val + 1) % L]'(Nat.mod_lt _ hL_pos)) := by
      intro i h1
      have hi : i.val < (List.finRange L).length := by rw [List.length_finRange]; exact i.isLt
      have h0' : 2 * i.val < ((List.finRange L).flatMap (fun x => [g₁ x, g₂ x])).length := by
        change 2 * i.val < (cut2eabLiftCycle S C).length; omega
      have h1' : 2 * i.val + 1 < ((List.finRange L).flatMap (fun x => [g₁ x, g₂ x])).length := h1
      have hod := (hPair.2 i.val hi h0' h1').2
      change ((List.finRange L).flatMap (fun x => [g₁ x, g₂ x]))[2 * i.val + 1]'h1' = _
      rw [hod, hFinRangeGet i hi]
    have hz'_2i : ∀ (i : Fin L) (q : Fin ((cut2eabLiftCycle S C).length + 1)),
        q.val = 2 * i.val → cut2eabSubdivZ z q = z i.castSucc := by
      intro i q hq
      unfold cut2eabSubdivZ
      have hlt : q.val < 2 * L := by have := i.isLt; omega
      rw [dif_pos hlt]
      have hmod : q.val % 2 = 0 := by omega
      rw [if_pos hmod]
      have hfin : (⟨q.val / 2, by omega⟩ : Fin L).castSucc = i.castSucc := by
        apply Fin.ext
        change q.val / 2 = i.val
        omega
      rw [hfin]
    have hz'_2i1 : ∀ (i : Fin L) (q : Fin ((cut2eabLiftCycle S C).length + 1)),
        q.val = 2 * i.val + 1 → cut2eabSubdivZ z q = (1 / 2 : ℝ) * (z i.castSucc + z i.succ) := by
      intro i q hq
      unfold cut2eabSubdivZ
      have hlt : q.val < 2 * L := by have := i.isLt; omega
      rw [dif_pos hlt]
      have hmod : ¬ q.val % 2 = 0 := by omega
      rw [if_neg hmod]
      have hfin : (⟨q.val / 2, by omega⟩ : Fin L) = i := by
        apply Fin.ext
        change q.val / 2 = i.val
        omega
      rw [hfin]
    have hz'_2i2 : ∀ (i : Fin L) (q : Fin ((cut2eabLiftCycle S C).length + 1)),
        q.val = 2 * i.val + 2 → cut2eabSubdivZ z q = z i.succ := by
      intro i q hq
      unfold cut2eabSubdivZ
      by_cases hi1 : i.val + 1 < L
      · have hlt : q.val < 2 * L := by omega
        rw [dif_pos hlt]
        have hmod : q.val % 2 = 0 := by omega
        rw [if_pos hmod]
        have hfin : (⟨q.val / 2, by omega⟩ : Fin L).castSucc = i.succ := by
          apply Fin.ext
          change q.val / 2 = i.val + 1
          omega
        rw [hfin]
      · have hi_eq : i.val + 1 = L := by have := i.isLt; omega
        have hnlt : ¬ q.val < 2 * L := by omega
        rw [dif_neg hnlt]
        have hfin : Fin.last L = i.succ := by
          apply Fin.ext
          change L = i.val + 1
          omega
        rw [hfin]
    have hz'_0 : cut2eabSubdivZ z (0 : Fin ((cut2eabLiftCycle S C).length + 1)) = z 0 := by
      have h := hz'_2i ⟨0, hL_pos⟩ 0 (by simp)
      have h0_eq : (⟨0, hL_pos⟩ : Fin L).castSucc = 0 := Fin.ext rfl
      rwa [h0_eq] at h
    have hz'_last : cut2eabSubdivZ z (Fin.last (cut2eabLiftCycle S C).length) =
        cut2eabSubdivZ z (0 : Fin ((cut2eabLiftCycle S C).length + 1)) + 1 := by
      conv_lhs => unfold cut2eabSubdivZ
      have hnlt : ¬ (Fin.last (cut2eabLiftCycle S C).length).val < 2 * L := by
        change ¬ (cut2eabLiftCycle S C).length < 2 * L
        omega
      rw [dif_neg hnlt, hz_per, ← hz'_0]
    refine ⟨hz'_last, ?_, ?_⟩
    · intro s
      have hs_lt : s.val < 2 * L := by have := s.isLt; omega
      let i : Fin L := ⟨s.val / 2, by omega⟩
      by_cases hpar : s.val % 2 = 0
      · have hs_ev : s.castSucc.val = 2 * i.val := by
          change s.val = 2 * (s.val / 2); omega
        have hs_nx : s.succ.val = 2 * i.val + 1 := by
          change s.val + 1 = 2 * (s.val / 2) + 1; omega
        rw [hz'_2i i s.castSucc hs_ev, hz'_2i1 i s.succ hs_nx]
        linarith [hz_mono i]
      · have hs_od : s.castSucc.val = 2 * i.val + 1 := by
          change s.val = 2 * (s.val / 2) + 1; omega
        have hs_nx : s.succ.val = 2 * i.val + 2 := by
          change s.val + 1 = 2 * (s.val / 2) + 2; omega
        rw [hz'_2i1 i s.castSucc hs_od, hz'_2i2 i s.succ hs_nx]
        linarith [hz_mono i]
    · intro s
      have hs_lt : s.val < 2 * L := by have := s.isLt; omega
      let i : Fin L := ⟨s.val / 2, by omega⟩
      let u_i : Fin V := C[i.val]'i.isLt
      let w_i : Fin V := C[(i.val + 1) % L]'(Nat.mod_lt _ hL_pos)
      have he_img : ι (Pi.single (cut2eabEdgeVert S u_i w_i) (1 : ℝ)) =
          (1 / 2 : ℝ) • ((Pi.single u_i (1 : ℝ) : Fin V → ℝ) + Pi.single w_i (1 : ℝ)) :=
        (hEdgeProps u_i w_i (hEdges i)).2.2
      by_cases hpar : s.val % 2 = 0
      · have hs_val : s.val = 2 * i.val := by change s.val = 2 * (s.val / 2); omega
        have hs1_mod : (s.val + 1) % (cut2eabLiftCycle S C).length = 2 * i.val + 1 := by
          rw [hs_val, Nat.mod_eq_of_lt (by omega)]
        have hCs0 : (cut2eabLiftCycle S C)[s.val]'s.isLt = cut2eabOrigVert S u_i := by
          have helem : ∀ (k : ℕ) (hk : k < (cut2eabLiftCycle S C).length),
              k = 2 * i.val → (cut2eabLiftCycle S C)[k]'hk = cut2eabOrigVert S u_i := by
            rintro k hk rfl
            exact hC'_even i hk
          exact helem s.val s.isLt hs_val
        have hCs1 : (cut2eabLiftCycle S C)[(s.val + 1) % (cut2eabLiftCycle S C).length]'
              (Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt)) =
            cut2eabEdgeVert S u_i w_i := by
          have helem : ∀ (k : ℕ) (hk : k < (cut2eabLiftCycle S C).length),
              k = 2 * i.val + 1 → (cut2eabLiftCycle S C)[k]'hk = cut2eabEdgeVert S u_i w_i := by
            rintro k hk rfl
            exact hC'_odd i hk
          exact helem _ _ hs1_mod
        have hs_cs : cut2eabSubdivZ z s.castSucc = z i.castSucc :=
          hz'_2i i s.castSucc (by change s.val = 2 * i.val; exact hs_val)
        have hs_su : cut2eabSubdivZ z s.succ = (1 / 2 : ℝ) * (z i.castSucc + z i.succ) :=
          hz'_2i1 i s.succ (by change s.val + 1 = 2 * i.val + 1; omega)
        refine ⟨i, 0, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
        intro β _
        refine ⟨?_, ?_⟩
        · rw [hCs0, hCs1, map_add, map_smul, map_smul, hOrigHit u_i, he_img]
          funext q
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        · rw [hs_cs, hs_su]
          ring
      · have hs_val : s.val = 2 * i.val + 1 := by change s.val = 2 * (s.val / 2) + 1; omega
        let j : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ hL_pos⟩
        have hs1_mod : (s.val + 1) % (cut2eabLiftCycle S C).length = 2 * j.val := by
          have hs1_eq : s.val + 1 = 2 * (i.val + 1) := by omega
          rw [hs1_eq, hC'_len]
          exact Nat.mul_mod_mul_left 2 (i.val + 1) L
        have hCs0 : (cut2eabLiftCycle S C)[s.val]'s.isLt = cut2eabEdgeVert S u_i w_i := by
          have helem : ∀ (k : ℕ) (hk : k < (cut2eabLiftCycle S C).length),
              k = 2 * i.val + 1 → (cut2eabLiftCycle S C)[k]'hk = cut2eabEdgeVert S u_i w_i := by
            rintro k hk rfl
            exact hC'_odd i hk
          exact helem s.val s.isLt hs_val
        have hCs1 : (cut2eabLiftCycle S C)[(s.val + 1) % (cut2eabLiftCycle S C).length]'
              (Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt)) =
            cut2eabOrigVert S w_i := by
          have helem : ∀ (k : ℕ) (hk : k < (cut2eabLiftCycle S C).length),
              k = 2 * j.val → (cut2eabLiftCycle S C)[k]'hk = cut2eabOrigVert S (C[j.val]'j.isLt) := by
            rintro k hk rfl
            exact hC'_even j hk
          exact helem _ _ hs1_mod
        have hs_cs : cut2eabSubdivZ z s.castSucc = (1 / 2 : ℝ) * (z i.castSucc + z i.succ) :=
          hz'_2i1 i s.castSucc (by change s.val = 2 * i.val + 1; exact hs_val)
        have hs_su : cut2eabSubdivZ z s.succ = z i.succ :=
          hz'_2i2 i s.succ (by change s.val + 1 = 2 * i.val + 2; omega)
        refine ⟨i, 1 / 2, 1, by norm_num, by norm_num, by norm_num, ?_⟩
        intro β _
        refine ⟨?_, ?_⟩
        · rw [hCs0, hCs1, map_add, map_smul, map_smul, he_img, hOrigHit w_i]
          funext q
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        · rw [hs_cs, hs_su]
          ring

  exact ⟨hInjOn, hImgEq, hOrigHit, hSubFlags, hBdryZ⟩


theorem cut2ea_sd1_shortest_seam_and_sd2_rot_lift : ∀ (V₁ : ℕ) (S₁ : List (CombTri V₁)) (c_m1 c_p1 : List (Fin V₁))
      (z_m2_raw : Fin ((cut2eabLiftCycle S₁ c_m1).length + 1) → ℝ)
      (z_p2_raw : Fin ((cut2eabLiftCycle S₁ c_p1).length + 1) → ℝ),
      IsCut2EOriAnnulus2 V₁ S₁ c_m1 c_p1 →
      (∀ x ∈ c_m1, ∀ y ∈ c_p1, ¬ cut2eabHasUndirEdge S₁ x y) →
      Cut2EASdCombSpec V₁ S₁ c_m1 c_p1 →
      Cut2EASdLinkSpec V₁ S₁ c_m1 c_p1 →
      z_m2_raw (Fin.last (cut2eabLiftCycle S₁ c_m1).length) = z_m2_raw 0 + 1 →
      z_p2_raw (Fin.last (cut2eabLiftCycle S₁ c_p1).length) = z_p2_raw 0 + 1 →
      (∀ s : Fin (cut2eabLiftCycle S₁ c_m1).length, z_m2_raw s.castSucc < z_m2_raw s.succ) →
      (∀ j : Fin (cut2eabLiftCycle S₁ c_p1).length, z_p2_raw j.castSucc < z_p2_raw j.succ) →
      let N_sd := cut2eabSdNumVerts V₁ S₁
      let tris_sd := cut2eabSdTris S₁
      let c_m2_raw := cut2eabLiftCycle S₁ c_m1
      let c_p2_raw := cut2eabLiftCycle S₁ c_p1
      ∃ (cyc_m_sd cyc_p_sd : List (Fin N_sd))
        (z_m_sd : Fin (cyc_m_sd.length + 1) → ℝ)
        (z_p_sd : Fin (cyc_p_sd.length + 1) → ℝ)
        (γ_seam : List (Fin N_sd)),
        IsCut2EOriAnnulus2 N_sd tris_sd cyc_m_sd cyc_p_sd ∧
        z_m_sd (Fin.last cyc_m_sd.length) = z_m_sd 0 + 1 ∧
        z_p_sd (Fin.last cyc_p_sd.length) = z_p_sd 0 + 1 ∧
        (∀ s : Fin cyc_m_sd.length, z_m_sd s.castSucc < z_m_sd s.succ) ∧
        (∀ j : Fin cyc_p_sd.length, z_p_sd j.castSucc < z_p_sd j.succ) ∧
        (∀ s : Fin cyc_m_sd.length, ∃ t : Fin c_m2_raw.length,
          cyc_m_sd[s.val]'s.isLt = c_m2_raw[t.val]'t.isLt ∧
          cyc_m_sd[(s.val + 1) % cyc_m_sd.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt)) =
            c_m2_raw[(t.val + 1) % c_m2_raw.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt t.isLt)) ∧
          ∀ β : ℝ,
            (QuotientAddGroup.mk ((1 - β) * z_m_sd s.castSucc + β * z_m_sd s.succ) : AddCircle (1 : ℝ)) =
              QuotientAddGroup.mk ((1 - β) * z_m2_raw t.castSucc + β * z_m2_raw t.succ)) ∧
        (∀ j : Fin cyc_p_sd.length, ∃ t : Fin c_p2_raw.length,
          cyc_p_sd[j.val]'j.isLt = c_p2_raw[t.val]'t.isLt ∧
          cyc_p_sd[(j.val + 1) % cyc_p_sd.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
            c_p2_raw[(t.val + 1) % c_p2_raw.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt t.isLt)) ∧
          ∀ β : ℝ,
            (QuotientAddGroup.mk ((1 - β) * z_p_sd j.castSucc + β * z_p_sd j.succ) : AddCircle (1 : ℝ)) =
              QuotientAddGroup.mk ((1 - β) * z_p2_raw t.castSucc + β * z_p2_raw t.succ)) ∧
        5 ≤ γ_seam.length ∧
        γ_seam.Nodup ∧
        (∀ h0g : 0 < γ_seam.length, ∀ h0m : 0 < cyc_m_sd.length,
          γ_seam[0]'h0g = cyc_m_sd[0]'h0m) ∧
        (∀ hLg : γ_seam.length - 1 < γ_seam.length, ∀ h0p : 0 < cyc_p_sd.length,
          γ_seam[γ_seam.length - 1]'hLg = cyc_p_sd[0]'h0p) ∧
        (∀ r : ℕ, ∀ hr : r + 1 < γ_seam.length,
          (0 < r → γ_seam[r]'(Nat.lt_of_succ_lt hr) ∉ cyc_m_sd ∧
                   γ_seam[r]'(Nat.lt_of_succ_lt hr) ∉ cyc_p_sd) ∧
          (γ_seam[r]'(Nat.lt_of_succ_lt hr), γ_seam[r + 1]'hr) ∈ combDirEdges tris_sd ∧
          (γ_seam[r + 1]'hr, γ_seam[r]'(Nat.lt_of_succ_lt hr)) ∈ combDirEdges tris_sd) ∧
        (∀ t ∈ tris_sd, ∃ z ∈ dTriFinset t, z ∉ cyc_m_sd ∧ z ∉ cyc_p_sd ∧ z ∉ γ_seam) ∧
        (∀ x y : Fin N_sd, (x, y) ∈ combDirEdges tris_sd →
          (x ∈ cyc_m_sd ∨ x ∈ cyc_p_sd ∨ x ∈ γ_seam) →
          (y ∈ cyc_m_sd ∨ y ∈ cyc_p_sd ∨ y ∈ γ_seam) →
          (∃ d ∈ cut2eCycleDirEdges cyc_m_sd, ({x, y} : Finset (Fin N_sd)) = {d.1, d.2}) ∨
          (∃ d ∈ cut2eCycleDirEdges cyc_p_sd, ({x, y} : Finset (Fin N_sd)) = {d.1, d.2}) ∨
          (∃ (r : ℕ) (hr : r + 1 < γ_seam.length),
            ({x, y} : Finset (Fin N_sd)) = {γ_seam[r]'(Nat.lt_of_succ_lt hr), γ_seam[r + 1]'hr})) :=
by
  intro V₁ S₁ c_m1 c_p1 z_m2_raw z_p2_raw
    hAnn1 hNoDirect1 hComb2 hLink2
    hzm2_per hzp2_per hzm2_mono hzp2_mono
    N_sd tris_sd c_m2_raw c_p2_raw
  have getElem_of_eq : ∀ {α : Type} {l₁ l₂ : List α} (h : l₁ = l₂) (i : ℕ)
      (h₁ : i < l₁.length) (h₂ : i < l₂.length), l₁[i]'h₁ = l₂[i]'h₂ := by
    rintro α l₁ _ rfl i h₁ h₂
    rfl

  
  
  
  rcases hAnn1 with ⟨hV1_pos, hS1_ne, hF1_nd, hTri1_ne, hVerts1, hConn1,
    hcm1_len, hcp1_len, hcm1_nd, hcp1_nd, hDisj1, hDir1_nd,
    hBdry1_in, hInt1_iff, hBdry1_iff, hLink1, hEuler1⟩

  have hCellEdge : ∀ a b : Fin V₁, (∃ c ∈ S₁.map dTriFinset, a ∈ c ∧ b ∈ c) → a ≠ b →
      cut2eabHasUndirEdge S₁ a b := by
    rintro a b ⟨c, hc_mem, ha_c, hb_c⟩ hab
    rcases List.mem_map.mp hc_mem with ⟨τ, hτ, rfl⟩
    have h12 : (τ.1, τ.2.1) ∈ combDirEdges S₁ :=
      List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩
    have h23 : (τ.2.1, τ.2.2) ∈ combDirEdges S₁ :=
      List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩
    have h31 : (τ.2.2, τ.1) ∈ combDirEdges S₁ :=
      List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩
    simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at ha_c hb_c
    rcases ha_c with rfl | rfl | rfl <;> rcases hb_c with rfl | rfl | rfl
    · exact absurd rfl hab
    · exact Or.inl h12
    · exact Or.inr h31
    · exact Or.inr h12
    · exact absurd rfl hab
    · exact Or.inl h23
    · exact Or.inl h31
    · exact Or.inr h23
    · exact absurd rfl hab

  let IsSd1Walk : List (Fin V₁) → Prop := fun γ =>
    ∃ hne : 0 < γ.length,
      γ[0]'hne ∈ c_m1 ∧
      γ[γ.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one) ∈ c_p1 ∧
      ∀ r : ℕ, ∀ hr : r + 1 < γ.length,
        cut2eabHasUndirEdge S₁ (γ[r]'(Nat.lt_of_succ_lt hr)) (γ[r + 1]'hr)

  have hExWalk : ∃ n : ℕ, ∃ γ : List (Fin V₁), γ.length = n ∧ IsSd1Walk γ := by
    let u₀ : Fin V₁ := c_m1[0]'(by omega)
    let w₀ : Fin V₁ := c_p1[0]'(by omega)
    have hu₀ : u₀ ∈ c_m1 := List.getElem_mem _
    have hw₀ : w₀ ∈ c_p1 := List.getElem_mem _
    have hRT : Relation.ReflTransGen (fun a b => ∃ c ∈ S₁.map dTriFinset, a ∈ c ∧ b ∈ c) u₀ w₀ :=
      hConn1.2 u₀ (Finset.mem_univ _) w₀ (Finset.mem_univ _)
    have hBuild : ∀ y : Fin V₁,
        Relation.ReflTransGen (fun a b => ∃ c ∈ S₁.map dTriFinset, a ∈ c ∧ b ∈ c) u₀ y →
        ∃ γ : List (Fin V₁), ∃ hne : 0 < γ.length,
          γ[0]'hne = u₀ ∧
          γ[γ.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one) = y ∧
          ∀ r : ℕ, ∀ hr : r + 1 < γ.length,
            cut2eabHasUndirEdge S₁ (γ[r]'(Nat.lt_of_succ_lt hr)) (γ[r + 1]'hr) := by
      intro y hRel
      induction hRel with
      | refl =>
        exact ⟨[u₀], by simp, rfl, rfl, fun r hr => by simp at hr⟩
      | @tail x z _ hxz ih =>
        rcases ih with ⟨γ, hne, h0, hlast, hsteps⟩
        by_cases hEq : x = z
        · subst hEq
          exact ⟨γ, hne, h0, hlast, hsteps⟩
        · refine ⟨γ ++ [z], by simp, ?_, ?_, ?_⟩
          · rw [List.getElem_append_left hne]
            exact h0
          · simp [List.getElem_append_right]
          · intro r hr
            have hr_len : r + 1 < γ.length + 1 := by simpa using hr
            have hr_lt : r < γ.length := by omega
            by_cases hr1 : r + 1 < γ.length
            · rw [List.getElem_append_left hr_lt, List.getElem_append_left hr1]
              exact hsteps r hr1
            · have hr1_ge : γ.length ≤ r + 1 := by omega
              rw [List.getElem_append_left hr_lt, List.getElem_append_right hr1_ge]
              have hleft : γ[r]'hr_lt = x := by
                have : γ[r]'hr_lt = γ[γ.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one) := by
                  congr 1; omega
                exact this.trans hlast
              have hright : [z][r + 1 - γ.length]'(by simp; omega) = z := by
                have hzero : r + 1 - γ.length = 0 := by omega
                simp [hzero]
              rw [hleft, hright]
              exact hCellEdge x z hxz hEq
    obtain ⟨γ₀, hne₀, h0₀, hlast₀, hsteps₀⟩ := hBuild w₀ hRT
    exact ⟨γ₀.length, γ₀, rfl, hne₀, h0₀.symm ▸ hu₀, hlast₀.symm ▸ hw₀, hsteps₀⟩

  let P_len : ℕ → Prop := fun n => ∃ γ : List (Fin V₁), γ.length = n ∧ IsSd1Walk γ
  let n_min : ℕ := @Nat.find P_len (Classical.decPred P_len) hExWalk
  obtain ⟨γ₁, hLen_min, hne₁, hStart₁, hEnd₁, hStep₁⟩ :=
    @Nat.find_spec P_len (Classical.decPred P_len) hExWalk
  have hMin : ∀ γ' : List (Fin V₁), IsSd1Walk γ' → γ₁.length ≤ γ'.length := by
    intro γ' hW'
    by_contra hlt
    have hlt' : γ'.length < n_min := by omega
    exact @Nat.find_min P_len (Classical.decPred P_len) hExWalk γ'.length hlt' ⟨γ', rfl, hW'⟩

  have hLen₁ : 3 ≤ γ₁.length := by
    by_contra hlt3
    have h12 : γ₁.length = 1 ∨ γ₁.length = 2 := by omega
    rcases h12 with h1 | h2
    · have hSame : γ₁[0]'hne₁ = γ₁[γ₁.length - 1]'(Nat.sub_lt hne₁ Nat.zero_lt_one) := by
        congr 1; omega
      exact hDisj1 (γ₁[0]'hne₁) hStart₁ (hSame ▸ hEnd₁)
    · have h1_eq : γ₁[1]'(by omega) = γ₁[γ₁.length - 1]'(Nat.sub_lt hne₁ Nat.zero_lt_one) := by
        congr 1; omega
      have hp1 : γ₁[1]'(by omega) ∈ c_p1 := h1_eq ▸ hEnd₁
      exact hNoDirect1 _ hStart₁ _ hp1 (hStep₁ 0 (by omega))

  have hAvoid_m : ∀ r : ℕ, ∀ hr : r < γ₁.length, 0 < r → γ₁[r]'hr ∉ c_m1 := by
    intro r hr hr_pos hmem
    let γ' := γ₁.drop r
    have hlen' : γ'.length = γ₁.length - r := List.length_drop
    have hne' : 0 < γ'.length := by omega
    have hW' : IsSd1Walk γ' := by
      refine ⟨hne', ?_, ?_, ?_⟩
      · have h0 : γ'[0]'hne' = γ₁[r]'hr := by
          dsimp [γ']
          rw [List.getElem_drop]
          congr 1
        exact h0 ▸ hmem
      · have hL : γ'[γ'.length - 1]'(Nat.sub_lt hne' Nat.zero_lt_one) =
            γ₁[γ₁.length - 1]'(Nat.sub_lt hne₁ Nat.zero_lt_one) := by
          dsimp [γ']
          rw [List.getElem_drop]
          congr 1
          simp only [List.length_drop]
          omega
        exact hL ▸ hEnd₁
      · intro q hq
        have hq0 : γ'[q]'(Nat.lt_of_succ_lt hq) = γ₁[r + q]'(by omega) := by
          dsimp [γ']; rw [List.getElem_drop]
        have hq1 : γ'[q + 1]'hq = γ₁[(r + q) + 1]'(by omega) := by
          dsimp [γ']; rw [List.getElem_drop]; congr 1
        rw [hq0, hq1]
        exact hStep₁ (r + q) (by omega)
    have hle := hMin γ' hW'
    omega

  have hAvoid_p : ∀ r : ℕ, ∀ hr : r + 1 < γ₁.length, γ₁[r]'(Nat.lt_of_succ_lt hr) ∉ c_p1 := by
    intro r hr hmem
    let γ' := γ₁.take (r + 1)
    have hlen' : γ'.length = r + 1 := by
      dsimp [γ']; rw [List.length_take]; omega
    have hne' : 0 < γ'.length := by omega
    have hW' : IsSd1Walk γ' := by
      refine ⟨hne', ?_, ?_, ?_⟩
      · have h0 : γ'[0]'hne' = γ₁[0]'hne₁ := by
          dsimp [γ']; rw [List.getElem_take]
        exact h0 ▸ hStart₁
      · have hL : γ'[γ'.length - 1]'(Nat.sub_lt hne' Nat.zero_lt_one) =
            γ₁[r]'(Nat.lt_of_succ_lt hr) := by
          dsimp [γ']
          rw [List.getElem_take]
          congr 1
          simp only [List.length_take]
          omega
        exact hL ▸ hmem
      · intro q hq
        have hq0 : γ'[q]'(Nat.lt_of_succ_lt hq) = γ₁[q]'(by omega) := by
          dsimp [γ']; rw [List.getElem_take]
        have hq1 : γ'[q + 1]'hq = γ₁[q + 1]'(by omega) := by
          dsimp [γ']; rw [List.getElem_take]
        rw [hq0, hq1]
        exact hStep₁ q (by omega)
    have hle := hMin γ' hW'
    omega

  have hNd₁ : γ₁.Nodup := by
    rw [List.Nodup, List.pairwise_iff_getElem]
    intro a b ha hb hab hEq
    let γ' := γ₁.take a ++ γ₁.drop b
    have hlen_ta : (γ₁.take a).length = a := by rw [List.length_take]; omega
    have hlen_db : (γ₁.drop b).length = γ₁.length - b := List.length_drop
    have hlen' : γ'.length = a + (γ₁.length - b) := by
      dsimp [γ']; rw [List.length_append, hlen_ta, hlen_db]
    have hne' : 0 < γ'.length := by omega
    have hGet' : ∀ (q : ℕ) (hq : q < γ'.length),
        γ'[q]'hq = if hqa : q < a then γ₁[q]'(by omega) else γ₁[b + (q - a)]'(by omega) := by
      intro q hq
      by_cases hqa : q < a
      · rw [dif_pos hqa]
        dsimp [γ']
        rw [List.getElem_append_left (by omega), List.getElem_take]
      · rw [dif_neg hqa]
        dsimp [γ']
        rw [List.getElem_append_right (by omega), List.getElem_drop]
        congr 1; omega
    have hW' : IsSd1Walk γ' := by
      refine ⟨hne', ?_, ?_, ?_⟩
      · rw [hGet' 0 hne']
        split_ifs with h0a
        · exact hStart₁
        · have hb_eq : γ₁[b + (0 - a)]'(by omega) = γ₁[0]'hne₁ := by
            have : γ₁[b + (0 - a)]'(by omega) = γ₁[b]'hb := by congr 1; omega
            rw [this, ← hEq]
            congr 1; omega
          exact hb_eq ▸ hStart₁
      · rw [hGet' (γ'.length - 1) (Nat.sub_lt hne' Nat.zero_lt_one)]
        have hnot : ¬ (γ'.length - 1 < a) := by omega
        rw [dif_neg hnot]
        have hidx : γ₁[b + (γ'.length - 1 - a)]'(by omega) =
            γ₁[γ₁.length - 1]'(Nat.sub_lt hne₁ Nat.zero_lt_one) := by
          congr 1; omega
        exact hidx ▸ hEnd₁
      · intro q hq
        rw [hGet' q (Nat.lt_of_succ_lt hq), hGet' (q + 1) hq]
        by_cases hq1a : q + 1 < a
        · rw [dif_pos (by omega : q < a), dif_pos hq1a]
          exact hStep₁ q (by omega)
        · by_cases hqa : q < a
          · rw [dif_pos hqa, dif_neg hq1a]
            have hright : γ₁[b + (q + 1 - a)]'(by omega) = γ₁[q + 1]'(by omega) := by
              have : γ₁[b + (q + 1 - a)]'(by omega) = γ₁[b]'hb := by congr 1; omega
              rw [this, ← hEq]
              congr 1; omega
            rw [hright]
            exact hStep₁ q (by omega)
          · rw [dif_neg hqa, dif_neg hq1a]
            have hright : γ₁[b + (q + 1 - a)]'(by omega) = γ₁[(b + (q - a)) + 1]'(by omega) := by
              congr 1; omega
            rw [hright]
            exact hStep₁ (b + (q - a)) (by omega)
    have hle := hMin γ' hW'
    omega

  have hBdryMem₁ : ∀ x y : Fin V₁,
      (x, y) ∈ cut2eCycleDirEdges c_p1 ++ (cut2eCycleDirEdges c_m1).map Prod.swap →
      (x ∈ c_p1 ∧ y ∈ c_p1) ∨ (x ∈ c_m1 ∧ y ∈ c_m1) := by
    intro x y hmem
    rcases List.mem_append.mp hmem with hp | hm
    · rcases List.mem_map.mp hp with ⟨k, _, hk⟩
      injection hk with hx hy
      exact Or.inl ⟨hx ▸ List.getElem_mem _, hy ▸ List.getElem_mem _⟩
    · rcases List.mem_map.mp hm with ⟨⟨u, w⟩, huw, hswap⟩
      dsimp [Prod.swap] at hswap
      injection hswap with hx hy
      rcases List.mem_map.mp huw with ⟨k, _, hk⟩
      injection hk with hu hw
      exact Or.inr ⟨hx ▸ hw ▸ List.getElem_mem _, hy ▸ hu ▸ List.getElem_mem _⟩

  have hBi₁ : ∀ r : ℕ, ∀ hr : r + 1 < γ₁.length,
      (γ₁[r]'(Nat.lt_of_succ_lt hr), γ₁[r + 1]'hr) ∈ combDirEdges S₁ ∧
      (γ₁[r + 1]'hr, γ₁[r]'(Nat.lt_of_succ_lt hr)) ∈ combDirEdges S₁ := by
    intro r hr
    let u := γ₁[r]'(Nat.lt_of_succ_lt hr)
    let w := γ₁[r + 1]'hr
    have hu_np : u ∉ c_p1 := hAvoid_p r hr
    have hw_nm : w ∉ c_m1 := hAvoid_m (r + 1) hr (by omega)
    have h_uw_nb : (u, w) ∉ cut2eCycleDirEdges c_p1 ++ (cut2eCycleDirEdges c_m1).map Prod.swap := by
      intro hb
      rcases hBdryMem₁ u w hb with ⟨hu_p, _⟩ | ⟨_, hw_m⟩
      · exact hu_np hu_p
      · exact hw_nm hw_m
    have h_wu_nb : (w, u) ∉ cut2eCycleDirEdges c_p1 ++ (cut2eCycleDirEdges c_m1).map Prod.swap := by
      intro hb
      rcases hBdryMem₁ w u hb with ⟨_, hu_p⟩ | ⟨hw_m, _⟩
      · exact hu_np hu_p
      · exact hw_nm hw_m
    rcases hStep₁ r hr with huw | hwu
    · exact ⟨huw, (hInt1_iff (u, w) huw).mpr h_uw_nb⟩
    · exact ⟨(hInt1_iff (w, u) hwu).mpr h_wu_nb, hwu⟩

  
  
  
  rcases hComb2 with ⟨hNsd_pos, hTris_ne, hFsd_nd, hTris_ne3, hVerts_sd, hConn_sd,
    hcm2_len, hcp2_len, hcm2_nd, hcp2_nd, hDisj2_raw, hDir_sd_nd,
    hBdry2_in_raw, hInt2_iff_raw, hBdry2_iff_raw, hEuler_sd,
    hEdgeSym, hEdgeTier, hEdgeInj, hSubdivDir, hTriFace, hNonFaceEdge, hLiftCyc⟩

  have hcm1_edges : ∀ k : Fin c_m1.length,
      cut2eabHasUndirEdge S₁ (c_m1[k.val]'k.isLt)
        (c_m1[(k.val + 1) % c_m1.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) := by
    intro k
    let u := c_m1[k.val]'k.isLt
    let w := c_m1[(k.val + 1) % c_m1.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    have hmem_cyc : (u, w) ∈ cut2eCycleDirEdges c_m1 :=
      List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩
    have hmem_swap : (w, u) ∈ (cut2eCycleDirEdges c_m1).map Prod.swap :=
      List.mem_map.mpr ⟨(u, w), hmem_cyc, rfl⟩
    exact Or.inr (hBdry1_in (w, u) (List.mem_append_right _ hmem_swap)).1

  have hcp1_edges : ∀ k : Fin c_p1.length,
      cut2eabHasUndirEdge S₁ (c_p1[k.val]'k.isLt)
        (c_p1[(k.val + 1) % c_p1.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) := by
    intro k
    let u := c_p1[k.val]'k.isLt
    let w := c_p1[(k.val + 1) % c_p1.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    have hmem_cyc : (u, w) ∈ cut2eCycleDirEdges c_p1 :=
      List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩
    exact Or.inl (hBdry1_in (u, w) (List.mem_append_left _ hmem_cyc)).1

  obtain ⟨hcm2_len_eq, _, hcm2_slots, hcm2_mem⟩ := hLiftCyc c_m1 hcm1_len hcm1_nd hcm1_edges
  obtain ⟨hcp2_len_eq, _, hcp2_slots, hcp2_mem⟩ := hLiftCyc c_p1 hcp1_len hcp1_nd hcp1_edges

  have hPairFlat : ∀ {α β : Type} (l : List α) (g₁ g₂ : α → β),
      (l.flatMap (fun x => [g₁ x, g₂ x])).length = 2 * l.length ∧
      ∀ (r : ℕ) (hr : r < l.length)
        (h0 : 2 * r < (l.flatMap (fun x => [g₁ x, g₂ x])).length)
        (h1 : 2 * r + 1 < (l.flatMap (fun x => [g₁ x, g₂ x])).length),
        (l.flatMap (fun x => [g₁ x, g₂ x]))[2 * r]'h0 = g₁ (l[r]'hr) ∧
        (l.flatMap (fun x => [g₁ x, g₂ x]))[2 * r + 1]'h1 = g₂ (l[r]'hr) := by
    intro α β l g₁ g₂
    induction l with
    | nil =>
      refine ⟨by simp, ?_⟩
      intro r hr; simp at hr
    | cons x xs ih =>
      rcases ih with ⟨hlen_xs, hget_xs⟩
      have hlen_cons : ((x :: xs).flatMap (fun y => [g₁ y, g₂ y])).length = 2 * (x :: xs).length := by
        simp [List.flatMap_cons, hlen_xs]; omega
      refine ⟨hlen_cons, ?_⟩
      intro r hr h0 h1
      cases r with
      | zero =>
        simp [List.flatMap_cons]
      | succ r' =>
        have hr' : r' < xs.length := by simp at hr; omega
        obtain ⟨hi0, hi1⟩ := hget_xs r' hr' (by omega) (by omega)
        refine ⟨?_, ?_⟩
        · simp only [List.flatMap_cons]
          have hge0 : [g₁ x, g₂ x].length ≤ 2 * (r' + 1) := by simp
          rw [List.getElem_append_right hge0]
          exact hi0
        · simp only [List.flatMap_cons]
          have hge1 : [g₁ x, g₂ x].length ≤ 2 * (r' + 1) + 1 := by simp; omega
          rw [List.getElem_append_right hge1]
          exact hi1

  let γ_seam : List (Fin N_sd) := cut2eabLiftPath S₁ γ₁
  let k : ℕ := γ₁.length - 1
  have hk2 : 2 ≤ k := by omega
  have hγ1_ne : γ₁ ≠ [] := List.ne_nil_of_length_pos hne₁
  let g₁_fn : Fin k → Fin N_sd := fun r => cut2eabOrigVert S₁ (γ₁[r.val]'(by omega))
  let g₂_fn : Fin k → Fin N_sd := fun r =>
    cut2eabEdgeVert S₁ (γ₁[r.val]'(by omega)) (γ₁[r.val + 1]'(by omega))
  let pre_seam : List (Fin N_sd) := (List.finRange k).flatMap (fun r => [g₁_fn r, g₂_fn r])
  obtain ⟨hPreLen_raw, hPreGet⟩ := hPairFlat (List.finRange k) g₁_fn g₂_fn
  have hPreLen : pre_seam.length = 2 * k := by
    simpa [pre_seam, List.length_finRange] using hPreLen_raw
  have hSeamEq : γ_seam = pre_seam ++ [cut2eabOrigVert S₁ (γ₁[k]'(by omega))] := by
    dsimp [γ_seam, cut2eabLiftPath, pre_seam, k, g₁_fn, g₂_fn]
    rw [dif_neg hγ1_ne]
  have hSeamLen : γ_seam.length = 2 * k + 1 := by
    rw [hSeamEq, List.length_append, hPreLen, List.length_singleton]
  have hSeam_len5 : 5 ≤ γ_seam.length := by omega

  have hOrigInj : ∀ u w : Fin V₁, cut2eabOrigVert S₁ u = cut2eabOrigVert S₁ w → u = w :=
    fun u w h => Fin.ext (congrArg (Fin.val : Fin (cut2eabSdNumVerts V₁ S₁) → ℕ) h)

  have hSeamEven : ∀ (r : ℕ) (hr : r < γ₁.length) (h2r : 2 * r < γ_seam.length),
      γ_seam[2 * r]'h2r = cut2eabOrigVert S₁ (γ₁[r]'hr) := by
    intro r hr h2r
    have h2r' : 2 * r < (pre_seam ++ [cut2eabOrigVert S₁ (γ₁[k]'(by omega))]).length := by
      rw [List.length_append, hPreLen, List.length_singleton]; omega
    refine (getElem_of_eq hSeamEq (2 * r) h2r h2r').trans ?_
    by_cases hrk : r < k
    · rw [List.getElem_append_left (by omega)]
      have hfg := (hPreGet r (by simp [hrk])
        (by rw [hPreLen_raw, List.length_finRange]; omega)
        (by rw [hPreLen_raw, List.length_finRange]; omega)).1
      simpa [pre_seam, g₁_fn] using hfg
    · have hr_eq : r = k := by omega
      subst hr_eq
      rw [List.getElem_append_right (by omega)]
      simp [hPreLen]

  have hSeamOdd : ∀ (r : ℕ) (hr : r + 1 < γ₁.length) (h2r1 : 2 * r + 1 < γ_seam.length),
      γ_seam[2 * r + 1]'h2r1 =
        cut2eabEdgeVert S₁ (γ₁[r]'(Nat.lt_of_succ_lt hr)) (γ₁[r + 1]'hr) := by
    intro r hr h2r1
    have h2r1' : 2 * r + 1 < (pre_seam ++ [cut2eabOrigVert S₁ (γ₁[k]'(by omega))]).length := by
      rw [List.length_append, hPreLen, List.length_singleton]; omega
    refine (getElem_of_eq hSeamEq (2 * r + 1) h2r1 h2r1').trans ?_
    rw [List.getElem_append_left (by omega)]
    have hfg := (hPreGet r (by simp; omega)
      (by rw [hPreLen_raw, List.length_finRange]; omega)
      (by rw [hPreLen_raw, List.length_finRange]; omega)).2
    simpa [pre_seam, g₂_fn] using hfg

  have hSeamMem : ∀ u : Fin N_sd, u ∈ γ_seam →
      (∃ (r : ℕ) (hr : r < γ₁.length), u = cut2eabOrigVert S₁ (γ₁[r]'hr)) ∨
      (∃ (r : ℕ) (hr : r + 1 < γ₁.length),
        u = cut2eabEdgeVert S₁ (γ₁[r]'(Nat.lt_of_succ_lt hr)) (γ₁[r + 1]'hr)) := by
    intro u hu
    rcases List.mem_iff_getElem.mp hu with ⟨m, hm, rfl⟩
    by_cases hpar : m % 2 = 0
    · left
      refine ⟨m / 2, by omega, ?_⟩
      have hm_eq : γ_seam[m]'hm = γ_seam[2 * (m / 2)]'(by omega) := by congr 1; omega
      exact hm_eq.trans (hSeamEven (m / 2) (by omega) (by omega))
    · right
      refine ⟨m / 2, by omega, ?_⟩
      have hm_eq : γ_seam[m]'hm = γ_seam[2 * (m / 2) + 1]'(by omega) := by congr 1; omega
      exact hm_eq.trans (hSeamOdd (m / 2) (by omega) (by omega))

  have hSeam_nd : γ_seam.Nodup := by
    rw [List.Nodup, List.pairwise_iff_getElem]
    intro m₁ m₂ hm₁ hm₂ hlt hEq
    by_cases hp1 : m₁ % 2 = 0
    · have hv1 : γ_seam[m₁]'hm₁ = cut2eabOrigVert S₁ (γ₁[m₁ / 2]'(by omega)) := by
        have : γ_seam[m₁]'hm₁ = γ_seam[2 * (m₁ / 2)]'(by omega) := by congr 1; omega
        exact this.trans (hSeamEven (m₁ / 2) (by omega) (by omega))
      by_cases hp2 : m₂ % 2 = 0
      · have hv2 : γ_seam[m₂]'hm₂ = cut2eabOrigVert S₁ (γ₁[m₂ / 2]'(by omega)) := by
          have : γ_seam[m₂]'hm₂ = γ_seam[2 * (m₂ / 2)]'(by omega) := by congr 1; omega
          exact this.trans (hSeamEven (m₂ / 2) (by omega) (by omega))
        rw [hv1, hv2] at hEq
        have hfin : γ₁[m₁ / 2]'(by omega) = γ₁[m₂ / 2]'(by omega) := hOrigInj _ _ hEq
        have hinj := (hNd₁.getElem_inj_iff).mp hfin
        omega
      · have hv2 : γ_seam[m₂]'hm₂ =
            cut2eabEdgeVert S₁ (γ₁[m₂ / 2]'(by omega)) (γ₁[m₂ / 2 + 1]'(by omega)) := by
          have : γ_seam[m₂]'hm₂ = γ_seam[2 * (m₂ / 2) + 1]'(by omega) := by congr 1; omega
          exact this.trans (hSeamOdd (m₂ / 2) (by omega) (by omega))
        have htier := (hEdgeTier _ _ (Or.inl (hBi₁ (m₂ / 2) (by omega)).1)).1
        have hlt_v : (cut2eabOrigVert S₁ (γ₁[m₁ / 2]'(by omega))).val < V₁ := (γ₁[m₁ / 2]'(by omega)).isLt
        rw [hv1, hv2] at hEq
        have hval := congrArg Fin.val hEq
        omega
    · have hv1 : γ_seam[m₁]'hm₁ =
          cut2eabEdgeVert S₁ (γ₁[m₁ / 2]'(by omega)) (γ₁[m₁ / 2 + 1]'(by omega)) := by
        have : γ_seam[m₁]'hm₁ = γ_seam[2 * (m₁ / 2) + 1]'(by omega) := by congr 1; omega
        exact this.trans (hSeamOdd (m₁ / 2) (by omega) (by omega))
      have htier1 := (hEdgeTier _ _ (Or.inl (hBi₁ (m₁ / 2) (by omega)).1)).1
      by_cases hp2 : m₂ % 2 = 0
      · have hv2 : γ_seam[m₂]'hm₂ = cut2eabOrigVert S₁ (γ₁[m₂ / 2]'(by omega)) := by
          have : γ_seam[m₂]'hm₂ = γ_seam[2 * (m₂ / 2)]'(by omega) := by congr 1; omega
          exact this.trans (hSeamEven (m₂ / 2) (by omega) (by omega))
        have hlt_v : (cut2eabOrigVert S₁ (γ₁[m₂ / 2]'(by omega))).val < V₁ := (γ₁[m₂ / 2]'(by omega)).isLt
        rw [hv1, hv2] at hEq
        have hval := congrArg Fin.val hEq
        omega
      · have hv2 : γ_seam[m₂]'hm₂ =
            cut2eabEdgeVert S₁ (γ₁[m₂ / 2]'(by omega)) (γ₁[m₂ / 2 + 1]'(by omega)) := by
          have : γ_seam[m₂]'hm₂ = γ_seam[2 * (m₂ / 2) + 1]'(by omega) := by congr 1; omega
          exact this.trans (hSeamOdd (m₂ / 2) (by omega) (by omega))
        rw [hv1, hv2] at hEq
        have hpair := (hEdgeInj _ _ _ _
          (Or.inl (hBi₁ (m₁ / 2) (by omega)).1)
          (Or.inl (hBi₁ (m₂ / 2) (by omega)).1)).mp hEq
        have hmem_pair : γ₁[m₁ / 2]'(by omega) ∈
            ({γ₁[m₂ / 2]'(by omega), γ₁[m₂ / 2 + 1]'(by omega)} : Finset (Fin V₁)) := by
          rw [← hpair]
          exact Finset.mem_insert_self _ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_pair
        rcases hmem_pair with hc1 | hc2
        · have := (hNd₁.getElem_inj_iff).mp hc1; omega
        · have := (hNd₁.getElem_inj_iff).mp hc2; omega

  have hSeam0_mem : ∀ h0g : 0 < γ_seam.length, γ_seam[0]'h0g ∈ c_m2_raw := by
    intro h0g
    have h0eq : γ_seam[0]'h0g = cut2eabOrigVert S₁ (γ₁[0]'hne₁) :=
      hSeamEven 0 hne₁ h0g
    rw [h0eq]
    exact (hcm2_mem _).mpr (Or.inl ⟨γ₁[0]'hne₁, hStart₁, rfl⟩)

  have hSeamL_mem : ∀ hLg : γ_seam.length - 1 < γ_seam.length,
      γ_seam[γ_seam.length - 1]'hLg ∈ c_p2_raw := by
    intro hLg
    have hLeq : γ_seam[γ_seam.length - 1]'hLg =
        cut2eabOrigVert S₁ (γ₁[γ₁.length - 1]'(Nat.sub_lt hne₁ Nat.zero_lt_one)) := by
      have hidx : γ_seam[γ_seam.length - 1]'hLg = γ_seam[2 * k]'(by omega) := by
        congr 1; omega
      exact hidx.trans (hSeamEven k (by omega) (by omega))
    rw [hLeq]
    exact (hcp2_mem _).mpr (Or.inl ⟨_, hEnd₁, rfl⟩)

  have hSeamSteps_raw : ∀ r : ℕ, ∀ hr : r + 1 < γ_seam.length,
      (0 < r → γ_seam[r]'(Nat.lt_of_succ_lt hr) ∉ c_m2_raw ∧
               γ_seam[r]'(Nat.lt_of_succ_lt hr) ∉ c_p2_raw) ∧
      (γ_seam[r]'(Nat.lt_of_succ_lt hr), γ_seam[r + 1]'hr) ∈ combDirEdges tris_sd ∧
      (γ_seam[r + 1]'hr, γ_seam[r]'(Nat.lt_of_succ_lt hr)) ∈ combDirEdges tris_sd := by
    intro m hm
    by_cases hpar : m % 2 = 0
    · let r := m / 2
      have hm_eq : m = 2 * r := by omega
      have hr_lt : r + 1 < γ₁.length := by omega
      have hgm : γ_seam[m]'(Nat.lt_of_succ_lt hm) = cut2eabOrigVert S₁ (γ₁[r]'(by omega)) := by
        have : γ_seam[m]'(Nat.lt_of_succ_lt hm) = γ_seam[2 * r]'(by omega) := by congr 1
        exact this.trans (hSeamEven r (by omega) (by omega))
      have hgm1 : γ_seam[m + 1]'hm =
          cut2eabEdgeVert S₁ (γ₁[r]'(Nat.lt_of_succ_lt hr_lt)) (γ₁[r + 1]'hr_lt) := by
        have : γ_seam[m + 1]'hm = γ_seam[2 * r + 1]'(by omega) := by congr 1; omega
        exact this.trans (hSeamOdd r hr_lt (by omega))
      refine ⟨?_, ?_, ?_⟩
      · intro hm_pos
        have hr_pos : 0 < r := by omega
        rw [hgm]
        refine ⟨?_, ?_⟩
        · intro hin
          rcases (hcm2_mem _).mp hin with ⟨v, hv, heq⟩ | ⟨s, heq⟩
          · have hv_eq : γ₁[r]'(by omega) = v := hOrigInj _ _ heq
            exact hAvoid_m r (by omega) hr_pos (hv_eq ▸ hv)
          · have hlt_v : (cut2eabOrigVert S₁ (γ₁[r]'(by omega))).val < V₁ := (γ₁[r]'(by omega)).isLt
            have hge_v := (hEdgeTier _ _ (hcm1_edges s)).1
            have hval := congrArg Fin.val heq
            omega
        · intro hin
          rcases (hcp2_mem _).mp hin with ⟨v, hv, heq⟩ | ⟨s, heq⟩
          · have hv_eq : γ₁[r]'(by omega) = v := hOrigInj _ _ heq
            exact hAvoid_p r hr_lt (hv_eq ▸ hv)
          · have hlt_v : (cut2eabOrigVert S₁ (γ₁[r]'(by omega))).val < V₁ := (γ₁[r]'(by omega)).isLt
            have hge_v := (hEdgeTier _ _ (hcp1_edges s)).1
            have hval := congrArg Fin.val heq
            omega
      · rw [hgm, hgm1]
        exact (hSubdivDir _ _ (hBi₁ r hr_lt).1).1
      · rw [hgm, hgm1, ← hEdgeSym (γ₁[r + 1]'hr_lt) (γ₁[r]'(Nat.lt_of_succ_lt hr_lt))]
        exact (hSubdivDir _ _ (hBi₁ r hr_lt).2).2
    · let r := m / 2
      have hm_eq : m = 2 * r + 1 := by omega
      have hr_lt : r + 1 < γ₁.length := by omega
      have hgm : γ_seam[m]'(Nat.lt_of_succ_lt hm) =
          cut2eabEdgeVert S₁ (γ₁[r]'(Nat.lt_of_succ_lt hr_lt)) (γ₁[r + 1]'hr_lt) := by
        have : γ_seam[m]'(Nat.lt_of_succ_lt hm) = γ_seam[2 * r + 1]'(by omega) := by congr 1
        exact this.trans (hSeamOdd r hr_lt (by omega))
      have hgm1 : γ_seam[m + 1]'hm = cut2eabOrigVert S₁ (γ₁[r + 1]'hr_lt) := by
        have : γ_seam[m + 1]'hm = γ_seam[2 * (r + 1)]'(by omega) := by congr 1; omega
        exact this.trans (hSeamEven (r + 1) hr_lt (by omega))
      have hge_e := (hEdgeTier _ _ (Or.inl (hBi₁ r hr_lt).1)).1
      refine ⟨?_, ?_, ?_⟩
      · intro _
        rw [hgm]
        refine ⟨?_, ?_⟩
        · intro hin
          rcases (hcm2_mem _).mp hin with ⟨v, _, heq⟩ | ⟨s, heq⟩
          · have hv_lt : (cut2eabOrigVert S₁ v).val < V₁ := v.isLt
            have hval := congrArg Fin.val heq
            omega
          · have hpair := (hEdgeInj _ _ _ _ (Or.inl (hBi₁ r hr_lt).1) (hcm1_edges s)).mp heq
            have hw_in : γ₁[r + 1]'hr_lt ∈
                ({c_m1[s.val]'s.isLt,
                  c_m1[(s.val + 1) % c_m1.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt))} :
                  Finset (Fin V₁)) := by
              rw [← hpair]
              exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
            rcases hw_in with hw0 | hw1
            · exact hAvoid_m (r + 1) hr_lt (by omega) (hw0 ▸ List.getElem_mem _)
            · exact hAvoid_m (r + 1) hr_lt (by omega) (hw1 ▸ List.getElem_mem _)
        · intro hin
          rcases (hcp2_mem _).mp hin with ⟨v, _, heq⟩ | ⟨s, heq⟩
          · have hv_lt : (cut2eabOrigVert S₁ v).val < V₁ := v.isLt
            have hval := congrArg Fin.val heq
            omega
          · have hpair := (hEdgeInj _ _ _ _ (Or.inl (hBi₁ r hr_lt).1) (hcp1_edges s)).mp heq
            have hu_in : γ₁[r]'(Nat.lt_of_succ_lt hr_lt) ∈
                ({c_p1[s.val]'s.isLt,
                  c_p1[(s.val + 1) % c_p1.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt))} :
                  Finset (Fin V₁)) := by
              rw [← hpair]
              exact Finset.mem_insert_self _ _
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
            rcases hu_in with hu0 | hu1
            · exact hAvoid_p r hr_lt (hu0 ▸ List.getElem_mem _)
            · exact hAvoid_p r hr_lt (hu1 ▸ List.getElem_mem _)
      · rw [hgm, hgm1]
        exact (hSubdivDir _ _ (hBi₁ r hr_lt).1).2
      · rw [hgm, hgm1, ← hEdgeSym (γ₁[r + 1]'hr_lt) (γ₁[r]'(Nat.lt_of_succ_lt hr_lt))]
        exact (hSubdivDir _ _ (hBi₁ r hr_lt).2).1

  have hValLt : ∀ w : Fin N_sd,
      (w ∈ c_m2_raw ∨ w ∈ c_p2_raw ∨ w ∈ γ_seam) →
      w.val < V₁ + (cut2eabUndirEdgeList S₁).length := by
    intro w hw
    rcases hw with hm | hp | hg
    · rcases (hcm2_mem w).mp hm with ⟨v, _, rfl⟩ | ⟨s, rfl⟩
      · exact Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right _ _)
      · exact (hEdgeTier _ _ (hcm1_edges s)).2
    · rcases (hcp2_mem w).mp hp with ⟨v, _, rfl⟩ | ⟨s, rfl⟩
      · exact Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right _ _)
      · exact (hEdgeTier _ _ (hcp1_edges s)).2
    · rcases hSeamMem w hg with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
      · exact Nat.lt_of_lt_of_le (γ₁[r]'hr).isLt (Nat.le_add_right _ _)
      · exact (hEdgeTier _ _ (Or.inl (hBi₁ r hr).1)).2

  have hBuf_raw : ∀ t ∈ tris_sd,
      ∃ z ∈ dTriFinset t, z ∉ c_m2_raw ∧ z ∉ c_p2_raw ∧ z ∉ γ_seam := by
    intro t ht
    obtain ⟨i, hi_eq⟩ := hTriFace t ht
    refine ⟨t.2.2, by simp [dTriFinset], ?_, ?_, ?_⟩
    · intro hm
      have hlt := hValLt t.2.2 (Or.inl hm)
      rw [hi_eq] at hlt
      dsimp [cut2eabFaceVert] at hlt
      omega
    · intro hp
      have hlt := hValLt t.2.2 (Or.inr (Or.inl hp))
      rw [hi_eq] at hlt
      dsimp [cut2eabFaceVert] at hlt
      omega
    · intro hg
      have hlt := hValLt t.2.2 (Or.inr (Or.inr hg))
      rw [hi_eq] at hlt
      dsimp [cut2eabFaceVert] at hlt
      omega

  have hCycChord : ∀ (C : List (Fin V₁)),
      3 ≤ C.length → C.Nodup →
      (∀ s : Fin C.length,
        cut2eabHasUndirEdge S₁ (C[s.val]'s.isLt)
          (C[(s.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt)))) →
      ∀ a b : Fin V₁, cut2eabHasUndirEdge S₁ a b →
        cut2eabEdgeVert S₁ a b ∈ cut2eabLiftCycle S₁ C →
        ∃ d ∈ cut2eCycleDirEdges (cut2eabLiftCycle S₁ C),
          ({cut2eabOrigVert S₁ a, cut2eabEdgeVert S₁ a b} : Finset (Fin N_sd)) = {d.1, d.2} := by
    intro C hClen hCnd hCedges a b hab he_mem
    let C' := cut2eabLiftCycle S₁ C
    obtain ⟨hC'len, _, hC'slots, hC'mem⟩ := hLiftCyc C hClen hCnd hCedges
    have hC'len' : C'.length = 2 * C.length := hC'len
    have hge_e : V₁ ≤ (cut2eabEdgeVert S₁ a b).val := (hEdgeTier a b hab).1
    rcases (hC'mem (cut2eabEdgeVert S₁ a b)).mp he_mem with ⟨v, _, heq⟩ | ⟨s, heq⟩
    · exfalso
      have hv_lt : (cut2eabOrigVert S₁ v).val < V₁ := v.isLt
      have hval := congrArg Fin.val heq
      omega
    · have hpair := (hEdgeInj a b _ _ hab (hCedges s)).mp heq
      have ha_in : a ∈ ({C[s.val]'s.isLt,
          C[(s.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt))} :
          Finset (Fin V₁)) := by
        rw [← hpair]; exact Finset.mem_insert_self _ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
      obtain ⟨hslot0, hslot1⟩ := hC'slots s (by omega) (by omega)
      rcases ha_in with ha0 | ha1
      · let idx : Fin C'.length := ⟨2 * s.val, by omega⟩
        have hmod : (idx.val + 1) % C'.length = 2 * s.val + 1 :=
          Nat.mod_eq_of_lt (by dsimp [idx]; omega)
        refine ⟨(C'[idx.val]'idx.isLt,
                 C'[(idx.val + 1) % C'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))),
          List.mem_map.mpr ⟨idx, List.mem_finRange idx, rfl⟩, ?_⟩
        dsimp only
        have hd1 : C'[idx.val]'idx.isLt = cut2eabOrigVert S₁ a := by
          dsimp [idx]; rw [hslot0, ha0]
        have hd2 : C'[(idx.val + 1) % C'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt)) =
            cut2eabEdgeVert S₁ a b := by
          have : C'[(idx.val + 1) % C'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt)) =
              C'[2 * s.val + 1]'(by omega) := by congr 1
          rw [this, hslot1, ← heq]
        rw [hd1, hd2]
      · let idx : Fin C'.length := ⟨2 * s.val + 1, by omega⟩
        let s_next : Fin C.length := ⟨(s.val + 1) % C.length, Nat.mod_lt _ (by omega)⟩
        have hmod : (idx.val + 1) % C'.length = 2 * s_next.val := by
          dsimp [idx, s_next]
          rw [hC'len]
          by_cases hs1 : s.val + 1 < C.length
          · rw [Nat.mod_eq_of_lt hs1, Nat.mod_eq_of_lt (by omega)]
            omega
          · have hs_eq : s.val + 1 = C.length := by omega
            have h2s : 2 * s.val + 1 + 1 = 2 * C.length := by omega
            rw [hs_eq, h2s, Nat.mod_self, Nat.mod_self]
        obtain ⟨hnext0, _⟩ := hC'slots s_next (by omega) (by omega)
        refine ⟨(C'[idx.val]'idx.isLt,
                 C'[(idx.val + 1) % C'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))),
          List.mem_map.mpr ⟨idx, List.mem_finRange idx, rfl⟩, ?_⟩
        dsimp only
        have hd1 : C'[idx.val]'idx.isLt = cut2eabEdgeVert S₁ a b := by
          dsimp [idx]; rw [hslot1, ← heq]
        have hd2 : C'[(idx.val + 1) % C'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt)) =
            cut2eabOrigVert S₁ a := by
          have : C'[(idx.val + 1) % C'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt)) =
              C'[2 * s_next.val]'(by omega) := by congr 1
          rw [this, hnext0]
          dsimp [s_next]
          rw [← ha1]
        rw [hd1, hd2, Finset.pair_comm]

  have hChord_raw : ∀ x y : Fin N_sd, (x, y) ∈ combDirEdges tris_sd →
      (x ∈ c_m2_raw ∨ x ∈ c_p2_raw ∨ x ∈ γ_seam) →
      (y ∈ c_m2_raw ∨ y ∈ c_p2_raw ∨ y ∈ γ_seam) →
      (∃ d ∈ cut2eCycleDirEdges c_m2_raw, ({x, y} : Finset (Fin N_sd)) = {d.1, d.2}) ∨
      (∃ d ∈ cut2eCycleDirEdges c_p2_raw, ({x, y} : Finset (Fin N_sd)) = {d.1, d.2}) ∨
      (∃ (r : ℕ) (hr : r + 1 < γ_seam.length),
        ({x, y} : Finset (Fin N_sd)) = {γ_seam[r]'(Nat.lt_of_succ_lt hr), γ_seam[r + 1]'hr}) := by
    intro x y hxy hx hy
    have hNotFace : ∀ i : Fin S₁.length, x ≠ cut2eabFaceVert S₁ i ∧ y ≠ cut2eabFaceVert S₁ i := by
      intro i
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have hlt := hValLt x hx
        rw [h] at hlt; dsimp [cut2eabFaceVert] at hlt; omega
      · have hlt := hValLt y hy
        rw [h] at hlt; dsimp [cut2eabFaceVert] at hlt; omega
    obtain ⟨a, b, hab, hpair_xy⟩ := hNonFaceEdge x y hxy hNotFace
    have he_xy : cut2eabEdgeVert S₁ a b ∈ ({x, y} : Finset (Fin N_sd)) := by
      rw [hpair_xy]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have he_W : cut2eabEdgeVert S₁ a b ∈ c_m2_raw ∨
                cut2eabEdgeVert S₁ a b ∈ c_p2_raw ∨
                cut2eabEdgeVert S₁ a b ∈ γ_seam := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he_xy
      rcases he_xy with hex | hey
      · exact hex.symm ▸ hx
      · exact hey.symm ▸ hy
    rcases he_W with hem | hep | heg
    · left
      rw [hpair_xy]
      exact hCycChord c_m1 hcm1_len hcm1_nd hcm1_edges a b hab hem
    · right; left
      rw [hpair_xy]
      exact hCycChord c_p1 hcp1_len hcp1_nd hcp1_edges a b hab hep
    · right; right
      rw [hpair_xy]
      have hge_e : V₁ ≤ (cut2eabEdgeVert S₁ a b).val := (hEdgeTier a b hab).1
      rcases hSeamMem _ heg with ⟨r, hr, heq⟩ | ⟨r, hr, heq⟩
      · exfalso
        have hlt_v : (cut2eabOrigVert S₁ (γ₁[r]'hr)).val < V₁ := (γ₁[r]'hr).isLt
        have hval := congrArg Fin.val heq
        omega
      · have hpair := (hEdgeInj a b _ _ hab (Or.inl (hBi₁ r hr).1)).mp heq
        have ha_in : a ∈ ({γ₁[r]'(Nat.lt_of_succ_lt hr), γ₁[r + 1]'hr} : Finset (Fin V₁)) := by
          rw [← hpair]; exact Finset.mem_insert_self _ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
        rcases ha_in with ha0 | ha1
        · refine ⟨2 * r, by omega, ?_⟩
          rw [hSeamEven r (Nat.lt_of_succ_lt hr) (by omega),
              hSeamOdd r hr (by omega), ← heq, ← ha0]
        · refine ⟨2 * r + 1, by omega, ?_⟩
          have h2r2 : γ_seam[2 * r + 1 + 1]'(by omega) = cut2eabOrigVert S₁ a := by
            have : γ_seam[2 * r + 1 + 1]'(by omega) = γ_seam[2 * (r + 1)]'(by omega) := by
              congr 1
            rw [this, hSeamEven (r + 1) hr (by omega), ← ha1]
          rw [hSeamOdd r hr (by omega), h2r2, ← heq, Finset.pair_comm]

  
  
  
  have hRotOne : ∀ (C : List (Fin N_sd)) (z : Fin (C.length + 1) → ℝ) (v : Fin N_sd),
      3 ≤ C.length → C.Nodup → v ∈ C →
      z (Fin.last C.length) = z 0 + 1 →
      (∀ t : Fin C.length, z t.castSucc < z t.succ) →
      let r₀ := C.idxOf v
      let C_rot := C.drop r₀ ++ C.take r₀
      let z_rot : Fin (C_rot.length + 1) → ℝ := cut2eabRotZ z r₀
      C_rot.Perm C ∧
      (cut2eCycleDirEdges C_rot).Perm (cut2eCycleDirEdges C) ∧
      (∀ h0 : 0 < C_rot.length, C_rot[0]'h0 = v) ∧
      z_rot (Fin.last C_rot.length) = z_rot 0 + 1 ∧
      (∀ s : Fin C_rot.length, z_rot s.castSucc < z_rot s.succ) ∧
      (∀ s : Fin C_rot.length, ∃ t : Fin C.length,
        C_rot[s.val]'s.isLt = C[t.val]'t.isLt ∧
        C_rot[(s.val + 1) % C_rot.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt)) =
          C[(t.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt t.isLt)) ∧
        ∀ β : ℝ,
          (QuotientAddGroup.mk ((1 - β) * z_rot s.castSucc + β * z_rot s.succ) : AddCircle (1 : ℝ)) =
            QuotientAddGroup.mk ((1 - β) * z t.castSucc + β * z t.succ)) := by
    intro C z v hClen hCnd hv hz_per hz_mono
    let L := C.length
    let r₀ := C.idxOf v
    let C_rot := C.drop r₀ ++ C.take r₀
    let z_rot : Fin (C_rot.length + 1) → ℝ := cut2eabRotZ z r₀
    have hr₀ : r₀ < L := List.idxOf_lt_length_of_mem hv
    have hv_idx : C[r₀]'hr₀ = v := List.getElem_idxOf hr₀
    have hRotEq : C.rotate r₀ = C_rot := List.rotate_eq_drop_append_take (Nat.le_of_lt hr₀)
    have hPerm : C_rot.Perm C := hRotEq ▸ List.rotate_perm C r₀
    have hLen : C_rot.length = L := hPerm.length_eq
    have hGetRot : ∀ (s : ℕ) (hs : s < C_rot.length),
        C_rot[s]'hs = C[(r₀ + s) % L]'(Nat.mod_lt _ (by omega)) := by
      intro s hs
      have hs_rot : s < (C.rotate r₀).length := by rw [List.length_rotate]; omega
      refine (getElem_of_eq hRotEq.symm s hs hs_rot).trans ?_
      rw [List.getElem_rotate]
      congr 1
      dsimp [L]
      rw [Nat.add_comm]
    have hGetRot0 : ∀ h0 : 0 < C_rot.length, C_rot[0]'h0 = v := by
      intro h0
      rw [hGetRot 0 h0]
      have : C[(r₀ + 0) % L]'(Nat.mod_lt _ (by omega)) = C[r₀]'hr₀ := by
        congr 1
        rw [Nat.add_zero, Nat.mod_eq_of_lt hr₀]
      exact this.trans hv_idx
    have hStepMod : ∀ s : ℕ, (r₀ + (s + 1) % L) % L = ((r₀ + s) % L + 1) % L := by
      intro s
      calc (r₀ + (s + 1) % L) % L
          = (r₀ % L + ((s + 1) % L) % L) % L := Nat.add_mod _ _ _
        _ = (r₀ % L + (s + 1) % L) % L := by rw [Nat.mod_mod]
        _ = (r₀ + (s + 1)) % L := (Nat.add_mod _ _ _).symm
        _ = ((r₀ + s) + 1) % L := rfl
        _ = ((r₀ + s) % L + 1 % L) % L := Nat.add_mod _ _ _
        _ = (((r₀ + s) % L) % L + 1 % L) % L := by rw [Nat.mod_mod]
        _ = ((r₀ + s) % L + 1) % L := (Nat.add_mod _ _ _).symm
    let φ : Fin C_rot.length → Fin L := fun s => ⟨(r₀ + s.val) % L, Nat.mod_lt _ (by omega)⟩
    let ψ : Fin L → Fin C_rot.length := fun t =>
      ⟨(t.val + (L - r₀)) % L, by rw [hLen]; exact Nat.mod_lt _ (by omega)⟩
    have hψφ : ∀ s : Fin C_rot.length, ψ (φ s) = s := by
      intro s
      apply Fin.ext
      dsimp [φ, ψ]
      calc ((r₀ + s.val) % L + (L - r₀)) % L
          = (((r₀ + s.val) % L) % L + (L - r₀) % L) % L := Nat.add_mod _ _ _
        _ = ((r₀ + s.val) % L + (L - r₀) % L) % L := by rw [Nat.mod_mod]
        _ = ((r₀ + s.val) + (L - r₀)) % L := (Nat.add_mod _ _ _).symm
        _ = (s.val + L) % L := by congr 1; omega
        _ = s.val % L := Nat.add_mod_right _ _
        _ = s.val := Nat.mod_eq_of_lt (by omega)
    have hφψ : ∀ t : Fin L, φ (ψ t) = t := by
      intro t
      apply Fin.ext
      dsimp [φ, ψ]
      calc (r₀ + (t.val + (L - r₀)) % L) % L
          = (r₀ % L + ((t.val + (L - r₀)) % L) % L) % L := Nat.add_mod _ _ _
        _ = (r₀ % L + (t.val + (L - r₀)) % L) % L := by rw [Nat.mod_mod]
        _ = (r₀ + (t.val + (L - r₀))) % L := (Nat.add_mod _ _ _).symm
        _ = (t.val + L) % L := by congr 1; omega
        _ = t.val % L := Nat.add_mod_right _ _
        _ = t.val := Nat.mod_eq_of_lt t.isLt
    have hφ_inj : Function.Injective φ := fun s₁ s₂ h => by
      simpa [hψφ] using congrArg ψ h
    have hFinPerm : ((List.finRange C_rot.length).map φ).Perm (List.finRange L) := by
      rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map hφ_inj) (List.nodup_finRange L)]
      intro t
      exact ⟨fun _ => List.mem_finRange t,
             fun _ => List.mem_map.mpr ⟨ψ t, List.mem_finRange _, hφψ t⟩⟩
    have hEdgePerm : (cut2eCycleDirEdges C_rot).Perm (cut2eCycleDirEdges C) := by
      let edgeAt : Fin L → Fin N_sd × Fin N_sd := fun t =>
        (C[t.val]'t.isLt, C[(t.val + 1) % L]'(Nat.mod_lt _ (by omega)))
      have hMapEq : ((List.finRange C_rot.length).map φ).map edgeAt = cut2eCycleDirEdges C_rot := by
        rw [List.map_map]
        unfold cut2eCycleDirEdges
        refine List.map_congr_left fun s _ => ?_
        dsimp [Function.comp, edgeAt, φ]
        have hc1 : C[(r₀ + s.val) % L]'(Nat.mod_lt _ (by omega)) = C_rot[s.val]'s.isLt :=
          (hGetRot s.val s.isLt).symm
        have hc2 : C[((r₀ + s.val) % L + 1) % L]'(Nat.mod_lt _ (by omega)) =
            C_rot[(s.val + 1) % C_rot.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt)) := by
          rw [hGetRot ((s.val + 1) % C_rot.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt))]
          congr 1
          have hmod_len : (s.val + 1) % C_rot.length = (s.val + 1) % L :=
            congrArg ((s.val + 1) % ·) hLen
          rw [hmod_len]
          exact (hStepMod s.val).symm
        rw [hc1, hc2]
      simpa [hMapEq, cut2eCycleDirEdges, edgeAt, L] using hFinPerm.map edgeAt
    have hz_rot_per : z_rot (Fin.last C_rot.length) = z_rot 0 + 1 := by
      have hz0 : z_rot 0 = z ⟨r₀, by omega⟩ := by
        have hcond0 : r₀ + (0 : Fin (C_rot.length + 1)).val < C.length := by
          change r₀ + 0 < L; omega
        change cut2eabRotZ z r₀ 0 = z ⟨r₀, by omega⟩
        unfold cut2eabRotZ
        rw [dif_pos hcond0]
        congr 1
      have hzL : z_rot (Fin.last C_rot.length) = z ⟨r₀, by omega⟩ + 1 := by
        have hcond1 : ¬ (r₀ + (Fin.last C_rot.length).val < C.length) := by
          change ¬ (r₀ + C_rot.length < L); omega
        have hcond2 : r₀ + (Fin.last C_rot.length).val - C.length ≤ C.length := by
          change r₀ + C_rot.length - L ≤ L; omega
        change cut2eabRotZ z r₀ (Fin.last C_rot.length) = z ⟨r₀, by omega⟩ + 1
        unfold cut2eabRotZ
        rw [dif_neg hcond1, dif_pos hcond2]
        congr 1; congr 1
        exact Fin.ext (by dsimp [L] at hLen; simp [hLen])
      rw [hzL, hz0]
    have hStepAll : ∀ s : Fin C_rot.length,
        z_rot s.castSucc < z_rot s.succ ∧
        ∃ t : Fin C.length,
          C_rot[s.val]'s.isLt = C[t.val]'t.isLt ∧
          C_rot[(s.val + 1) % C_rot.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt)) =
            C[(t.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt t.isLt)) ∧
          ∀ β : ℝ,
            (QuotientAddGroup.mk ((1 - β) * z_rot s.castSucc + β * z_rot s.succ) : AddCircle (1 : ℝ)) =
              QuotientAddGroup.mk ((1 - β) * z t.castSucc + β * z t.succ) := by
      intro s
      let t : Fin C.length := φ s
      have ht_c0 : C_rot[s.val]'s.isLt = C[t.val]'t.isLt := hGetRot s.val s.isLt
      have ht_c1 : C_rot[(s.val + 1) % C_rot.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt)) =
          C[(t.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt t.isLt)) := by
        rw [hGetRot ((s.val + 1) % C_rot.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt))]
        congr 1
        have hmod_len : (s.val + 1) % C_rot.length = (s.val + 1) % L :=
          congrArg ((s.val + 1) % ·) hLen
        rw [hmod_len]
        exact hStepMod s.val
      by_cases hlt1 : r₀ + s.val + 1 < L
      · have ht_val : t.val = r₀ + s.val := by
          dsimp [t, φ]; exact Nat.mod_eq_of_lt (by omega)
        have hzs0 : z_rot s.castSucc = z t.castSucc := by
          change cut2eabRotZ z r₀ s.castSucc = z t.castSucc
          unfold cut2eabRotZ
          rw [dif_pos (by dsimp [L] at hlt1; simp; omega)]
          congr 1; exact Fin.ext (by simp [ht_val])
        have hzs1 : z_rot s.succ = z t.succ := by
          change cut2eabRotZ z r₀ s.succ = z t.succ
          unfold cut2eabRotZ
          rw [dif_pos (by dsimp [L] at hlt1; simp; omega)]
          congr 1; exact Fin.ext (by simp [ht_val]; omega)
        refine ⟨by rw [hzs0, hzs1]; exact hz_mono t, t, ht_c0, ht_c1, fun β => ?_⟩
        rw [hzs0, hzs1]
      · by_cases heq1 : r₀ + s.val + 1 = L
        · have ht_val : t.val = L - 1 := by
            dsimp [t, φ]
            have : r₀ + s.val = L - 1 := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          have hzs0 : z_rot s.castSucc = z t.castSucc := by
            change cut2eabRotZ z r₀ s.castSucc = z t.castSucc
            unfold cut2eabRotZ
            rw [dif_pos (by dsimp [L] at heq1; simp; omega)]
            congr 1; exact Fin.ext (by simp [ht_val]; omega)
          have hzs1 : z_rot s.succ = z t.succ := by
            change cut2eabRotZ z r₀ s.succ = z t.succ
            unfold cut2eabRotZ
            rw [dif_neg (by dsimp [L] at heq1; simp; omega),
                dif_pos (by dsimp [L] at heq1; simp; omega)]
            have hz_zero : z ⟨r₀ + (s.succ).val - C.length, by dsimp [L] at heq1; simp; omega⟩ = z 0 := by
              congr 1; exact Fin.ext (by dsimp [L] at heq1; simp; omega)
            have ht_last : Fin.last C.length = t.succ :=
              Fin.ext (by dsimp [L] at ht_val hClen; simp [ht_val]; omega)
            rw [hz_zero, ← hz_per, ht_last]
          refine ⟨by rw [hzs0, hzs1]; exact hz_mono t, t, ht_c0, ht_c1, fun β => ?_⟩
          rw [hzs0, hzs1]
        · have hgeL : L ≤ r₀ + s.val := by omega
          have hs_lt : s.val < L := by omega
          have ht_val : t.val = r₀ + s.val - L := by
            dsimp [t, φ]
            have hsplit : r₀ + s.val = (r₀ + s.val - L) + L := by omega
            rw [hsplit, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            omega
          have hzs0 : z_rot s.castSucc = z t.castSucc + 1 := by
            change cut2eabRotZ z r₀ s.castSucc = z t.castSucc + 1
            unfold cut2eabRotZ
            rw [dif_neg (by dsimp [L] at hgeL; simp; omega),
                dif_pos (by dsimp [L] at hgeL hr₀ hs_lt; simp; omega)]
            congr 1; congr 1
            exact Fin.ext (by simp [ht_val, L])
          have hzs1 : z_rot s.succ = z t.succ + 1 := by
            change cut2eabRotZ z r₀ s.succ = z t.succ + 1
            unfold cut2eabRotZ
            rw [dif_neg (by dsimp [L] at hgeL; simp; omega),
                dif_pos (by dsimp [L] at hgeL hr₀ hs_lt; simp; omega)]
            congr 1; congr 1
            exact Fin.ext (by dsimp [L] at ht_val hgeL; simp [ht_val]; omega)
          refine ⟨by rw [hzs0, hzs1]; linarith [hz_mono t], t, ht_c0, ht_c1, fun β => ?_⟩
          rw [hzs0, hzs1]
          have hlin : (1 - β) * (z t.castSucc + 1) + β * (z t.succ + 1) =
              ((1 - β) * z t.castSucc + β * z t.succ) + (1 : ℝ) := by ring
          rw [hlin]
          exact AddCircle.coe_add_period (1 : ℝ) _
    exact ⟨hPerm, hEdgePerm, hGetRot0, hz_rot_per,
      fun s => (hStepAll s).1, fun s => (hStepAll s).2⟩

  have h0g_pos : 0 < γ_seam.length := by omega
  have hLg_lt : γ_seam.length - 1 < γ_seam.length := by omega
  let v_m : Fin N_sd := γ_seam[0]'h0g_pos
  let v_p : Fin N_sd := γ_seam[γ_seam.length - 1]'hLg_lt
  have hv_m : v_m ∈ c_m2_raw := hSeam0_mem h0g_pos
  have hv_p : v_p ∈ c_p2_raw := hSeamL_mem hLg_lt

  let r_m := c_m2_raw.idxOf v_m
  let r_p := c_p2_raw.idxOf v_p
  let cyc_m_sd : List (Fin N_sd) := c_m2_raw.drop r_m ++ c_m2_raw.take r_m
  let cyc_p_sd : List (Fin N_sd) := c_p2_raw.drop r_p ++ c_p2_raw.take r_p
  let z_m_sd : Fin (cyc_m_sd.length + 1) → ℝ := cut2eabRotZ z_m2_raw r_m
  let z_p_sd : Fin (cyc_p_sd.length + 1) → ℝ := cut2eabRotZ z_p2_raw r_p

  obtain ⟨hPerm_m, hPerm_em, h0_m, hzm_sd_per, hzm_sd_mono, hRot_m⟩ :=
    hRotOne c_m2_raw z_m2_raw v_m hcm2_len hcm2_nd hv_m hzm2_per hzm2_mono
  obtain ⟨hPerm_p, hPerm_ep, h0_p, hzp_sd_per, hzp_sd_mono, hRot_p⟩ :=
    hRotOne c_p2_raw z_p2_raw v_p hcp2_len hcp2_nd hv_p hzp2_per hzp2_mono

  have hBdryPerm :
      (cut2eCycleDirEdges cyc_p_sd ++ (cut2eCycleDirEdges cyc_m_sd).map Prod.swap).Perm
      (cut2eCycleDirEdges c_p2_raw ++ (cut2eCycleDirEdges c_m2_raw).map Prod.swap) :=
    hPerm_ep.append (hPerm_em.map Prod.swap)

  have hAnn_sd : IsCut2EOriAnnulus2 N_sd tris_sd cyc_m_sd cyc_p_sd := by
    refine ⟨hNsd_pos, hTris_ne, hFsd_nd, hTris_ne3, hVerts_sd, hConn_sd,
      hPerm_m.length_eq.symm ▸ hcm2_len,
      hPerm_p.length_eq.symm ▸ hcp2_len,
      hPerm_m.nodup_iff.mpr hcm2_nd,
      hPerm_p.nodup_iff.mpr hcp2_nd,
      fun u hu hp => hDisj2_raw u (hPerm_m.mem_iff.mp hu) (hPerm_p.mem_iff.mp hp),
      hDir_sd_nd,
      fun e he => hBdry2_in_raw e (hBdryPerm.mem_iff.mp he),
      fun e he => by rw [hInt2_iff_raw e he, hBdryPerm.mem_iff],
      fun e => by
        rw [hBdry2_iff_raw e]
        exact ⟨fun ⟨d, hd, hde⟩ => ⟨d, hBdryPerm.mem_iff.mpr hd, hde⟩,
               fun ⟨d, hd, hde⟩ => ⟨d, hBdryPerm.mem_iff.mp hd, hde⟩⟩,
      fun v => by
        obtain ⟨hlk1, hlk2, hlk3⟩ := hLink2 v
        refine ⟨hlk1, fun hv_mp => hlk2 ?_, fun ⟨hnm, hnp⟩ => hlk3 ⟨?_, ?_⟩⟩
        · rcases hv_mp with hvm | hvp
          · exact Or.inl (hPerm_m.mem_iff.mp hvm)
          · exact Or.inr (hPerm_p.mem_iff.mp hvp)
        · exact fun hm => hnm (hPerm_m.mem_iff.mpr hm)
        · exact fun hp => hnp (hPerm_p.mem_iff.mpr hp),
      hEuler_sd⟩

  refine ⟨cyc_m_sd, cyc_p_sd, z_m_sd, z_p_sd, γ_seam,
    hAnn_sd, hzm_sd_per, hzp_sd_per, hzm_sd_mono, hzp_sd_mono,
    hRot_m, hRot_p, hSeam_len5, hSeam_nd,
    fun h0g h0m => (h0_m h0m).symm,
    fun hLg h0p => (h0_p h0p).symm,
    ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨hAv, hD1, hD2⟩ := hSeamSteps_raw r hr
    refine ⟨fun hr0 => ?_, hD1, hD2⟩
    obtain ⟨hnm, hnp⟩ := hAv hr0
    exact ⟨fun hm => hnm (hPerm_m.mem_iff.mp hm),
           fun hp => hnp (hPerm_p.mem_iff.mp hp)⟩
  · intro t ht
    obtain ⟨z, hz_in, hzm, hzp, hzg⟩ := hBuf_raw t ht
    exact ⟨z, hz_in,
      fun hm => hzm (hPerm_m.mem_iff.mp hm),
      fun hp => hzp (hPerm_p.mem_iff.mp hp),
      hzg⟩
  · intro x y hxy hx hy
    have hx_raw : x ∈ c_m2_raw ∨ x ∈ c_p2_raw ∨ x ∈ γ_seam := by
      rcases hx with hm | hp | hg
      · exact Or.inl (hPerm_m.mem_iff.mp hm)
      · exact Or.inr (Or.inl (hPerm_p.mem_iff.mp hp))
      · exact Or.inr (Or.inr hg)
    have hy_raw : y ∈ c_m2_raw ∨ y ∈ c_p2_raw ∨ y ∈ γ_seam := by
      rcases hy with hm | hp | hg
      · exact Or.inl (hPerm_m.mem_iff.mp hm)
      · exact Or.inr (Or.inl (hPerm_p.mem_iff.mp hp))
      · exact Or.inr (Or.inr hg)
    rcases hChord_raw x y hxy hx_raw hy_raw with ⟨d, hd, hde⟩ | ⟨d, hd, hde⟩ | hseam
    · exact Or.inl ⟨d, hPerm_em.mem_iff.mpr hd, hde⟩
    · exact Or.inr (Or.inl ⟨d, hPerm_ep.mem_iff.mpr hd, hde⟩)
    · exact Or.inr (Or.inr hseam)


theorem cut2ea_bary_subdiv_and_shortest_seam : ∀ (N₁ : ℕ) (tris_ann : List (CombTri N₁)) (cyc_m cyc_p : List (Fin N₁))
      (z_m : Fin (cyc_m.length + 1) → ℝ) (z_p : Fin (cyc_p.length + 1) → ℝ),
      IsCut2EOriAnnulus2 N₁ tris_ann cyc_m cyc_p →
      z_m (Fin.last cyc_m.length) = z_m 0 + 1 →
      z_p (Fin.last cyc_p.length) = z_p 0 + 1 →
      (∀ i : Fin cyc_m.length, z_m i.castSucc < z_m i.succ) →
      (∀ i : Fin cyc_p.length, z_p i.castSucc < z_p i.succ) →
      ∃ (N_sd : ℕ) (tris_sd : List (CombTri N_sd))
        (cyc_m_sd cyc_p_sd : List (Fin N_sd))
        (z_m_sd : Fin (cyc_m_sd.length + 1) → ℝ)
        (z_p_sd : Fin (cyc_p_sd.length + 1) → ℝ)
        (ι_sd : (Fin N_sd → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ))
        (γ_seam : List (Fin N_sd)),
        IsCut2EASeamPreparedAnnulus tris_ann cyc_m cyc_p z_m z_p
          N_sd tris_sd cyc_m_sd cyc_p_sd z_m_sd z_p_sd ι_sd γ_seam :=
by
  intro N₁ tris_ann cyc_m cyc_p z_m z_p hAnn hzm_per hzp_per hzm_mono hzp_mono
  let V₁ : ℕ := cut2eabSdNumVerts N₁ tris_ann
  let S₁ : List (CombTri V₁) := cut2eabSdTris tris_ann
  let c_m1 : List (Fin V₁) := cut2eabLiftCycle tris_ann cyc_m
  let c_p1 : List (Fin V₁) := cut2eabLiftCycle tris_ann cyc_p
  let N_sd : ℕ := cut2eabSdNumVerts V₁ S₁
  let tris_sd : List (CombTri N_sd) := cut2eabSdTris S₁
  let c_m2_raw : List (Fin N_sd) := cut2eabLiftCycle S₁ c_m1
  let c_p2_raw : List (Fin N_sd) := cut2eabLiftCycle S₁ c_p1
  let ι_1 : (Fin V₁ → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ) := cut2eabSdIota tris_ann
  let ι_2 : (Fin N_sd → ℝ) →ₗ[ℝ] (Fin V₁ → ℝ) := cut2eabSdIota S₁
  let ι_sd : (Fin N_sd → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ) := ι_1.comp ι_2

  have hCycEdges : ∀ {V : ℕ} (S : List (CombTri V)) (cm cp : List (Fin V)),
      IsCut2EOriAnnulus2 V S cm cp →
      (∀ k : Fin cm.length,
        cut2eabHasUndirEdge S (cm[k.val]'k.isLt)
          (cm[(k.val + 1) % cm.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) ∧
      (∀ k : Fin cp.length,
        cut2eabHasUndirEdge S (cp[k.val]'k.isLt)
          (cp[(k.val + 1) % cp.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) := by
    intro V S cm cp hA
    rcases hA with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hBdry_in, _, _, _, _⟩
    refine ⟨fun k => ?_, fun k => ?_⟩
    · let u := cm[k.val]'k.isLt
      let w := cm[(k.val + 1) % cm.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
      have hmem_cyc : (u, w) ∈ cut2eCycleDirEdges cm :=
        List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩
      have hmem_swap : (w, u) ∈ (cut2eCycleDirEdges cm).map Prod.swap :=
        List.mem_map.mpr ⟨(u, w), hmem_cyc, rfl⟩
      have hmem_bdry : (w, u) ∈ cut2eCycleDirEdges cp ++ (cut2eCycleDirEdges cm).map Prod.swap :=
        List.mem_append_right _ hmem_swap
      exact Or.inr (hBdry_in (w, u) hmem_bdry).1
    · let u := cp[k.val]'k.isLt
      let w := cp[(k.val + 1) % cp.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
      have hmem_cyc : (u, w) ∈ cut2eCycleDirEdges cp :=
        List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩
      have hmem_bdry : (u, w) ∈ cut2eCycleDirEdges cp ++ (cut2eCycleDirEdges cm).map Prod.swap :=
        List.mem_append_left _ hmem_cyc
      exact Or.inl (hBdry_in (u, w) hmem_bdry).1

  obtain ⟨hcm0_edges, hcp0_edges⟩ := hCycEdges tris_ann cyc_m cyc_p hAnn
  have ⟨_, _, _, _, _, _, hcm0_len, hcp0_len, hcm0_nd, hcp0_nd, hcm0_cp0_disj,
    _, _, _, _, _, _⟩ := hAnn

  have hComb1 : Cut2EASdCombSpec N₁ tris_ann cyc_m cyc_p :=
    cut2ea_bary_sd_comb_and_euler N₁ tris_ann cyc_m cyc_p hAnn
  have hLink1 : Cut2EASdLinkSpec N₁ tris_ann cyc_m cyc_p :=
    cut2ea_bary_sd_vertex_links N₁ tris_ann cyc_m cyc_p hAnn
  have hGeom1 : Cut2EASdGeomAndZSpec N₁ tris_ann :=
    cut2ea_bary_sd_carrier_det_and_bdry_z N₁ tris_ann cyc_m cyc_p hAnn

  rcases hComb1 with ⟨hV1_pos, hS1_ne, hF1_nd, hTri1_ne, hVerts1, hConn1,
    hcm1_len, hcp1_len, hcm1_nd, hcp1_nd, hcm1_cp1_disj, hDir1_nd,
    hBdry1_in, hInt1_iff, hBdry1_iff, hEuler1,
    _, hEdge1_tier, hEdge1_inj, _, _, hNonFace1_edge, hLiftCyc1⟩

  have hAnn1 : IsCut2EOriAnnulus2 V₁ S₁ c_m1 c_p1 :=
    ⟨hV1_pos, hS1_ne, hF1_nd, hTri1_ne, hVerts1, hConn1,
     hcm1_len, hcp1_len, hcm1_nd, hcp1_nd, hcm1_cp1_disj, hDir1_nd,
     hBdry1_in, hInt1_iff, hBdry1_iff, hLink1, hEuler1⟩

  have hNoDirect1 : ∀ x ∈ c_m1, ∀ y ∈ c_p1, ¬ cut2eabHasUndirEdge S₁ x y := by
    intro x hx y hy hxy_undir
    have hx_iff := (hLiftCyc1 cyc_m hcm0_len hcm0_nd hcm0_edges).2.2.2 x
    have hy_iff := (hLiftCyc1 cyc_p hcp0_len hcp0_nd hcp0_edges).2.2.2 y
    have hx_decomp := hx_iff.mp hx
    have hy_decomp := hy_iff.mp hy
    have hNotFace : ∀ i : Fin tris_ann.length,
        x ≠ cut2eabFaceVert tris_ann i ∧ y ≠ cut2eabFaceVert tris_ann i := by
      intro i
      refine ⟨?_, ?_⟩
      · rcases hx_decomp with ⟨v, _, rfl⟩ | ⟨k, rfl⟩
        · intro hEq
          have hval : (cut2eabOrigVert tris_ann v).val = (cut2eabFaceVert tris_ann i).val :=
            congrArg Fin.val hEq
          dsimp [cut2eabOrigVert, cut2eabFaceVert] at hval
          omega
        · intro hEq
          have htier := (hEdge1_tier _ _ (hcm0_edges k)).2
          have hval : (cut2eabEdgeVert tris_ann (cyc_m[k.val]'k.isLt)
              (cyc_m[(k.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))).val =
            (cut2eabFaceVert tris_ann i).val := congrArg Fin.val hEq
          dsimp [cut2eabFaceVert] at hval
          omega
      · rcases hy_decomp with ⟨v, _, rfl⟩ | ⟨k, rfl⟩
        · intro hEq
          have hval : (cut2eabOrigVert tris_ann v).val = (cut2eabFaceVert tris_ann i).val :=
            congrArg Fin.val hEq
          dsimp [cut2eabOrigVert, cut2eabFaceVert] at hval
          omega
        · intro hEq
          have htier := (hEdge1_tier _ _ (hcp0_edges k)).2
          have hval : (cut2eabEdgeVert tris_ann (cyc_p[k.val]'k.isLt)
              (cyc_p[(k.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))).val =
            (cut2eabFaceVert tris_ann i).val := congrArg Fin.val hEq
          dsimp [cut2eabFaceVert] at hval
          omega
    have hPair : ∃ a b : Fin N₁, cut2eabHasUndirEdge tris_ann a b ∧
        ({x, y} : Finset (Fin V₁)) = {cut2eabOrigVert tris_ann a, cut2eabEdgeVert tris_ann a b} := by
      rcases hxy_undir with hxy | hyx
      · exact hNonFace1_edge x y hxy hNotFace
      · obtain ⟨a, b, hab, hp⟩ := hNonFace1_edge y x hyx (fun i => ⟨(hNotFace i).2, (hNotFace i).1⟩)
        rw [Finset.pair_comm y x] at hp
        exact ⟨a, b, hab, hp⟩
    obtain ⟨a, b, hab, hpair_eq⟩ := hPair
    have ha_lt : (cut2eabOrigVert tris_ann a).val < N₁ := a.isLt
    have heb_ge : N₁ ≤ (cut2eabEdgeVert tris_ann a b).val := (hEdge1_tier a b hab).1
    have horig_mem : cut2eabOrigVert tris_ann a ∈ ({x, y} : Finset (Fin V₁)) := by
      rw [hpair_eq]
      exact Finset.mem_insert_self _ _
    have hedge_mem : cut2eabEdgeVert tris_ann a b ∈ ({x, y} : Finset (Fin V₁)) := by
      rw [hpair_eq]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rcases Finset.mem_insert.mp horig_mem with horig_x | horig_y'
    · have hy_edge : y = cut2eabEdgeVert tris_ann a b := by
        rcases Finset.mem_insert.mp hedge_mem with hedge_x | hedge_y'
        · exfalso
          rw [horig_x] at ha_lt
          rw [hedge_x] at heb_ge
          omega
        · exact (Finset.mem_singleton.mp hedge_y').symm
      have ha_in_m : a ∈ cyc_m := by
        rcases hx_decomp with ⟨v, hv_m, hx_v⟩ | ⟨k, hx_k⟩
        · have hv_eq : a = v := by
            apply Fin.ext
            have h1 : (cut2eabOrigVert tris_ann a).val = x.val := congrArg Fin.val horig_x
            have h2 : x.val = (cut2eabOrigVert tris_ann v).val := congrArg Fin.val hx_v
            exact h1.trans h2
          rwa [hv_eq]
        · exfalso
          have hk_ge := (hEdge1_tier _ _ (hcm0_edges k)).1
          rw [← hx_k] at hk_ge
          rw [horig_x] at ha_lt
          omega
      have ha_in_p : a ∈ cyc_p := by
        rcases hy_decomp with ⟨v, _, hy_v⟩ | ⟨k, hy_k⟩
        · exfalso
          have hv_lt : (cut2eabOrigVert tris_ann v).val < N₁ := v.isLt
          rw [← hy_v] at hv_lt
          rw [← hy_edge] at heb_ge
          omega
        · have he_eq : cut2eabEdgeVert tris_ann a b =
              cut2eabEdgeVert tris_ann (cyc_p[k.val]'k.isLt)
                (cyc_p[(k.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) :=
            hy_edge.symm.trans hy_k
          have hfin_eq := (hEdge1_inj a b _ _ hab (hcp0_edges k)).mp he_eq
          have ha_mem : a ∈ ({cyc_p[k.val]'k.isLt,
              cyc_p[(k.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
              Finset (Fin N₁)) := by
            rw [← hfin_eq]
            exact Finset.mem_insert_self _ _
          rcases Finset.mem_insert.mp ha_mem with rfl | ha_next
          · exact List.getElem_mem k.isLt
          · rw [Finset.mem_singleton.mp ha_next]
            exact List.getElem_mem _
      exact hcm0_cp0_disj a ha_in_m ha_in_p
    · have horig_y : cut2eabOrigVert tris_ann a = y := Finset.mem_singleton.mp horig_y'
      have hx_edge : x = cut2eabEdgeVert tris_ann a b := by
        rcases Finset.mem_insert.mp hedge_mem with hedge_x | hedge_y
        · exact hedge_x.symm
        · exfalso
          have hy_eq : cut2eabEdgeVert tris_ann a b = y := Finset.mem_singleton.mp hedge_y
          rw [horig_y] at ha_lt
          rw [hy_eq] at heb_ge
          omega
      have ha_in_p : a ∈ cyc_p := by
        rcases hy_decomp with ⟨v, hv_p, hy_v⟩ | ⟨k, hy_k⟩
        · have hv_eq : a = v := by
            apply Fin.ext
            have h1 : (cut2eabOrigVert tris_ann a).val = y.val := congrArg Fin.val horig_y
            have h2 : y.val = (cut2eabOrigVert tris_ann v).val := congrArg Fin.val hy_v
            exact h1.trans h2
          rwa [hv_eq]
        · exfalso
          have hk_ge := (hEdge1_tier _ _ (hcp0_edges k)).1
          rw [← hy_k] at hk_ge
          rw [horig_y] at ha_lt
          omega
      have ha_in_m : a ∈ cyc_m := by
        rcases hx_decomp with ⟨v, _, hx_v⟩ | ⟨k, hx_k⟩
        · exfalso
          have hv_lt : (cut2eabOrigVert tris_ann v).val < N₁ := v.isLt
          rw [← hx_v] at hv_lt
          rw [← hx_edge] at heb_ge
          omega
        · have he_eq : cut2eabEdgeVert tris_ann a b =
              cut2eabEdgeVert tris_ann (cyc_m[k.val]'k.isLt)
                (cyc_m[(k.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) :=
            hx_edge.symm.trans hx_k
          have hfin_eq := (hEdge1_inj a b _ _ hab (hcm0_edges k)).mp he_eq
          have ha_mem : a ∈ ({cyc_m[k.val]'k.isLt,
              cyc_m[(k.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
              Finset (Fin N₁)) := by
            rw [← hfin_eq]
            exact Finset.mem_insert_self _ _
          rcases Finset.mem_insert.mp ha_mem with rfl | ha_next
          · exact List.getElem_mem k.isLt
          · rw [Finset.mem_singleton.mp ha_next]
            exact List.getElem_mem _
      exact hcm0_cp0_disj a ha_in_m ha_in_p

  have hComb2 : Cut2EASdCombSpec V₁ S₁ c_m1 c_p1 :=
    cut2ea_bary_sd_comb_and_euler V₁ S₁ c_m1 c_p1 hAnn1
  have hLink2 : Cut2EASdLinkSpec V₁ S₁ c_m1 c_p1 :=
    cut2ea_bary_sd_vertex_links V₁ S₁ c_m1 c_p1 hAnn1
  have hGeom2 : Cut2EASdGeomAndZSpec V₁ S₁ :=
    cut2ea_bary_sd_carrier_det_and_bdry_z V₁ S₁ c_m1 c_p1 hAnn1

  obtain ⟨hcm1_edges, hcp1_edges⟩ := hCycEdges S₁ c_m1 c_p1 hAnn1

  let z_m1 : Fin (c_m1.length + 1) → ℝ := cut2eabSubdivZ z_m
  let z_p1 : Fin (c_p1.length + 1) → ℝ := cut2eabSubdivZ z_p
  obtain ⟨hzm1_per, hzm1_mono, hzm1_interp⟩ :=
    hGeom1.2.2.2.2 cyc_m z_m (by omega) hcm0_edges hzm_per hzm_mono
  obtain ⟨hzp1_per, hzp1_mono, hzp1_interp⟩ :=
    hGeom1.2.2.2.2 cyc_p z_p (by omega) hcp0_edges hzp_per hzp_mono

  let z_m2_raw : Fin (c_m2_raw.length + 1) → ℝ := cut2eabSubdivZ z_m1
  let z_p2_raw : Fin (c_p2_raw.length + 1) → ℝ := cut2eabSubdivZ z_p1
  obtain ⟨hzm2_per, hzm2_mono, hzm2_interp⟩ :=
    hGeom2.2.2.2.2 c_m1 z_m1 (Nat.lt_of_lt_of_le (by decide : 0 < 3) hcm1_len)
      hcm1_edges hzm1_per hzm1_mono
  obtain ⟨hzp2_per, hzp2_mono, hzp2_interp⟩ :=
    hGeom2.2.2.2.2 c_p1 z_p1 (Nat.lt_of_lt_of_le (by decide : 0 < 3) hcp1_len)
      hcp1_edges hzp1_per hzp1_mono

  obtain ⟨cyc_m_sd, cyc_p_sd, z_m_sd, z_p_sd, γ_seam,
    hAnn_sd, hzm_sd_per, hzp_sd_per, hzm_sd_mono, hzp_sd_mono,
    hRot_m, hRot_p,
    hSeam_len, hSeam_nd, hSeam_0, hSeam_last, hSeam_steps, hSeam_buf, hSeam_chord⟩ :=
    cut2ea_sd1_shortest_seam_and_sd2_rot_lift V₁ S₁ c_m1 c_p1 z_m2_raw z_p2_raw
      hAnn1 hNoDirect1 hComb2 hLink2 hzm2_per hzp2_per hzm2_mono hzp2_mono

  have hMaps2 : Set.MapsTo ι_2
      (surf2Carrier N_sd (tris_sd.map dTriFinset))
      (surf2Carrier V₁ (S₁.map dTriFinset)) := by
    rw [Set.mapsTo_iff_image_subset, hGeom2.2.1]
  have hInj_sd : Set.InjOn ι_sd (surf2Carrier N_sd (tris_sd.map dTriFinset)) := by
    dsimp only [ι_sd]
    rw [LinearMap.coe_comp]
    exact hGeom1.1.comp hGeom2.1 hMaps2
  have hImg_sd :
      ι_sd '' (surf2Carrier N_sd (tris_sd.map dTriFinset)) =
        surf2Carrier N₁ (tris_ann.map dTriFinset) := by
    dsimp only [ι_sd]
    rw [LinearMap.coe_comp, Set.image_comp, hGeom2.2.1, hGeom1.2.1]
  have hHit_sd : ∀ v : Fin N₁, ∃ u : Fin N_sd,
      ι_sd (Pi.single u (1 : ℝ)) = Pi.single v (1 : ℝ) := by
    intro v
    refine ⟨cut2eabOrigVert S₁ (cut2eabOrigVert tris_ann v), ?_⟩
    dsimp only [ι_sd]
    rw [LinearMap.comp_apply]
    exact (congrArg ι_1 (hGeom2.2.2.1 (cut2eabOrigVert tris_ann v))).trans (hGeom1.2.2.1 v)

  have hTri_sd : ∀ t ∈ tris_sd, ∃ σ ∈ tris_ann,
      (∀ u ∈ dTriFinset t, ι_sd (Pi.single u (1 : ℝ)) ∈ zhSimplexCarrier N₁ (dTriFinset σ)) ∧
      let p0 := ι_sd (Pi.single t.1 (1 : ℝ))
      let p1 := ι_sd (Pi.single t.2.1 (1 : ℝ))
      let p2 := ι_sd (Pi.single t.2.2 (1 : ℝ))
      0 < det2D (p1 σ.2.1 - p0 σ.2.1, p1 σ.2.2 - p0 σ.2.2)
                (p2 σ.2.1 - p0 σ.2.1, p2 σ.2.2 - p0 σ.2.2) := by
    intro t ht
    obtain ⟨τ, hτ_mem, hτ_inc, hτ_det⟩ := hGeom2.2.2.2.1 t ht
    obtain ⟨σ, hσ_mem, hσ_inc, hσ_det⟩ := hGeom1.2.2.2.1 τ hτ_mem
    obtain ⟨hab, hbc, hca⟩ := hTri1_ne τ hτ_mem
    have hBary : ∀ q ∈ zhSimplexCarrier V₁ (dTriFinset τ),
        0 ≤ q τ.1 ∧ 0 ≤ q τ.2.1 ∧ 0 ≤ q τ.2.2 ∧
        q τ.1 + q τ.2.1 + q τ.2.2 = 1 ∧
        ι_1 q = q τ.1 • ι_1 (Pi.single τ.1 (1 : ℝ)) +
                q τ.2.1 • ι_1 (Pi.single τ.2.1 (1 : ℝ)) +
                q τ.2.2 • ι_1 (Pi.single τ.2.2 (1 : ℝ)) := by
      intro q hq
      rcases hq with ⟨hq_nn, hq_sum, hq_supp⟩
      have hq_eq : q = q τ.1 • Pi.single τ.1 (1 : ℝ) +
                       q τ.2.1 • Pi.single τ.2.1 (1 : ℝ) +
                       q τ.2.2 • Pi.single τ.2.2 (1 : ℝ) := by
        funext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hia : i = τ.1
        · subst hia
          rw [Pi.single_eq_same, Pi.single_eq_of_ne hab, Pi.single_eq_of_ne hca.symm]
          ring
        · by_cases hib : i = τ.2.1
          · subst hib
            rw [Pi.single_eq_of_ne hab.symm, Pi.single_eq_same, Pi.single_eq_of_ne hbc]
            ring
          · by_cases hic : i = τ.2.2
            · subst hic
              rw [Pi.single_eq_of_ne hca, Pi.single_eq_of_ne hbc.symm, Pi.single_eq_same]
              ring
            · have hi_not : i ∉ dTriFinset τ := by
                simp [dTriFinset, hia, hib, hic]
              rw [hq_supp i hi_not,
                  Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hib, Pi.single_eq_of_ne hic]
              ring
      have hsum_tri : q τ.1 + q τ.2.1 + q τ.2.2 = 1 := by
        have hsub : ∑ i ∈ dTriFinset τ, q i = ∑ i : Fin V₁, q i :=
          Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hq_supp i hi)
        have ha_not : τ.1 ∉ ({τ.2.1, τ.2.2} : Finset (Fin V₁)) := by
          simp [hab, hca.symm]
        have hb_not : τ.2.1 ∉ ({τ.2.2} : Finset (Fin V₁)) := by
          simp [hbc]
        have hcard_sum : ∑ i ∈ dTriFinset τ, q i = q τ.1 + (q τ.2.1 + q τ.2.2) := by
          change ∑ i ∈ insert τ.1 ({τ.2.1, τ.2.2} : Finset (Fin V₁)), q i = _
          rw [Finset.sum_insert ha_not, Finset.sum_insert hb_not, Finset.sum_singleton]
        linarith
      refine ⟨hq_nn τ.1, hq_nn τ.2.1, hq_nn τ.2.2, hsum_tri, ?_⟩
      conv_lhs => rw [hq_eq]
      simp only [map_add, map_smul]
    let r0 : Fin N₁ → ℝ := ι_1 (Pi.single τ.1 (1 : ℝ))
    let r1 : Fin N₁ → ℝ := ι_1 (Pi.single τ.2.1 (1 : ℝ))
    let r2 : Fin N₁ → ℝ := ι_1 (Pi.single τ.2.2 (1 : ℝ))
    have hr0 : r0 ∈ zhSimplexCarrier N₁ (dTriFinset σ) :=
      hσ_inc τ.1 (by simp [dTriFinset])
    have hr1 : r1 ∈ zhSimplexCarrier N₁ (dTriFinset σ) :=
      hσ_inc τ.2.1 (by simp [dTriFinset])
    have hr2 : r2 ∈ zhSimplexCarrier N₁ (dTriFinset σ) :=
      hσ_inc τ.2.2 (by simp [dTriFinset])
    refine ⟨σ, hσ_mem, ?_, ?_⟩
    · intro u hu
      obtain ⟨hqa, hqb, hqc, hq1, hιq⟩ := hBary (ι_2 (Pi.single u (1 : ℝ))) (hτ_inc u hu)
      change ι_1 (ι_2 (Pi.single u (1 : ℝ))) ∈ zhSimplexCarrier N₁ (dTriFinset σ)
      rw [hιq]
      refine ⟨?_, ?_, ?_⟩
      · intro j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (add_nonneg (mul_nonneg hqa (hr0.1 j)) (mul_nonneg hqb (hr1.1 j)))
          (mul_nonneg hqc (hr2.1 j))
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum]
        rw [hr0.2.1, hr1.2.1, hr2.2.1]
        linarith
      · intro j hj
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hz0 : ι_1 (Pi.single τ.1 (1 : ℝ)) j = 0 := hr0.2.2 j hj
        have hz1 : ι_1 (Pi.single τ.2.1 (1 : ℝ)) j = 0 := hr1.2.2 j hj
        have hz2 : ι_1 (Pi.single τ.2.2 (1 : ℝ)) j = 0 := hr2.2.2 j hj
        rw [hz0, hz1, hz2]
        ring
    · let q0 : Fin V₁ → ℝ := ι_2 (Pi.single t.1 (1 : ℝ))
      let q1 : Fin V₁ → ℝ := ι_2 (Pi.single t.2.1 (1 : ℝ))
      let q2 : Fin V₁ → ℝ := ι_2 (Pi.single t.2.2 (1 : ℝ))
      obtain ⟨_, _, _, hq0_sum, hq0_eq⟩ := hBary q0 (hτ_inc t.1 (by simp [dTriFinset]))
      obtain ⟨_, _, _, hq1_sum, hq1_eq⟩ := hBary q1 (hτ_inc t.2.1 (by simp [dTriFinset]))
      obtain ⟨_, _, _, hq2_sum, hq2_eq⟩ := hBary q2 (hτ_inc t.2.2 (by simp [dTriFinset]))
      have hq0a : q0 τ.1 = 1 - q0 τ.2.1 - q0 τ.2.2 := by linarith
      have hq1a : q1 τ.1 = 1 - q1 τ.2.1 - q1 τ.2.2 := by linarith
      have hq2a : q2 τ.1 = 1 - q2 τ.2.1 - q2 τ.2.2 := by linarith
      have hp0 : ∀ k : Fin N₁,
          ι_sd (Pi.single t.1 (1 : ℝ)) k =
            r0 k + q0 τ.2.1 * (r1 k - r0 k) + q0 τ.2.2 * (r2 k - r0 k) := by
        intro k
        change ι_1 q0 k = r0 k + q0 τ.2.1 * (r1 k - r0 k) + q0 τ.2.2 * (r2 k - r0 k)
        rw [hq0_eq]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        change q0 τ.1 * r0 k + q0 τ.2.1 * r1 k + q0 τ.2.2 * r2 k = _
        rw [hq0a]
        ring
      have hp1 : ∀ k : Fin N₁,
          ι_sd (Pi.single t.2.1 (1 : ℝ)) k =
            r0 k + q1 τ.2.1 * (r1 k - r0 k) + q1 τ.2.2 * (r2 k - r0 k) := by
        intro k
        change ι_1 q1 k = r0 k + q1 τ.2.1 * (r1 k - r0 k) + q1 τ.2.2 * (r2 k - r0 k)
        rw [hq1_eq]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        change q1 τ.1 * r0 k + q1 τ.2.1 * r1 k + q1 τ.2.2 * r2 k = _
        rw [hq1a]
        ring
      have hp2 : ∀ k : Fin N₁,
          ι_sd (Pi.single t.2.2 (1 : ℝ)) k =
            r0 k + q2 τ.2.1 * (r1 k - r0 k) + q2 τ.2.2 * (r2 k - r0 k) := by
        intro k
        change ι_1 q2 k = r0 k + q2 τ.2.1 * (r1 k - r0 k) + q2 τ.2.2 * (r2 k - r0 k)
        rw [hq2_eq]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        change q2 τ.1 * r0 k + q2 τ.2.1 * r1 k + q2 τ.2.2 * r2 k = _
        rw [hq2a]
        ring
      have hDetProd :
          det2D (ι_sd (Pi.single t.2.1 (1 : ℝ)) σ.2.1 - ι_sd (Pi.single t.1 (1 : ℝ)) σ.2.1,
                 ι_sd (Pi.single t.2.1 (1 : ℝ)) σ.2.2 - ι_sd (Pi.single t.1 (1 : ℝ)) σ.2.2)
                (ι_sd (Pi.single t.2.2 (1 : ℝ)) σ.2.1 - ι_sd (Pi.single t.1 (1 : ℝ)) σ.2.1,
                 ι_sd (Pi.single t.2.2 (1 : ℝ)) σ.2.2 - ι_sd (Pi.single t.1 (1 : ℝ)) σ.2.2) =
          det2D (q1 τ.2.1 - q0 τ.2.1, q1 τ.2.2 - q0 τ.2.2)
                (q2 τ.2.1 - q0 τ.2.1, q2 τ.2.2 - q0 τ.2.2) *
          det2D (r1 σ.2.1 - r0 σ.2.1, r1 σ.2.2 - r0 σ.2.2)
                (r2 σ.2.1 - r0 σ.2.1, r2 σ.2.2 - r0 σ.2.2) := by
        rw [hp0 σ.2.1, hp0 σ.2.2, hp1 σ.2.1, hp1 σ.2.2, hp2 σ.2.1, hp2 σ.2.2]
        unfold det2D
        dsimp only
        ring
      dsimp only
      rw [hDetProd]
      exact mul_pos hτ_det hσ_det

  have hChainBdry :
      ∀ (C₀ : List (Fin N₁)) (z₀ : Fin (C₀.length + 1) → ℝ)
        (C₁ : List (Fin V₁)) (z₁ : Fin (C₁.length + 1) → ℝ)
        (C₂_raw C_sd : List (Fin N_sd))
        (z₂_raw : Fin (C₂_raw.length + 1) → ℝ)
        (z_sd : Fin (C_sd.length + 1) → ℝ),
        (∀ t₁ : Fin C₁.length, ∃ (i : Fin C₀.length) (α₀ α₁ : ℝ),
          0 ≤ α₀ ∧ α₀ < α₁ ∧ α₁ ≤ 1 ∧
          ∀ γ ∈ Set.Icc (0 : ℝ) 1,
            let α := (1 - γ) * α₀ + γ * α₁
            ι_1 ((1 - γ) • (Pi.single (C₁[t₁.val]'t₁.isLt) (1 : ℝ) : Fin V₁ → ℝ) +
                 γ • (Pi.single (C₁[(t₁.val + 1) % C₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt t₁.isLt))) (1 : ℝ) : Fin V₁ → ℝ)) =
              (1 - α) • (Pi.single (C₀[i.val]'i.isLt) (1 : ℝ) : Fin N₁ → ℝ) +
              α • (Pi.single (C₀[(i.val + 1) % C₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) (1 : ℝ) : Fin N₁ → ℝ) ∧
            (1 - γ) * z₁ t₁.castSucc + γ * z₁ t₁.succ = (1 - α) * z₀ i.castSucc + α * z₀ i.succ) →
        (∀ t₂ : Fin C₂_raw.length, ∃ (t₁ : Fin C₁.length) (γ₀ γ₁ : ℝ),
          0 ≤ γ₀ ∧ γ₀ < γ₁ ∧ γ₁ ≤ 1 ∧
          ∀ β ∈ Set.Icc (0 : ℝ) 1,
            let γ := (1 - β) * γ₀ + β * γ₁
            ι_2 ((1 - β) • (Pi.single (C₂_raw[t₂.val]'t₂.isLt) (1 : ℝ) : Fin N_sd → ℝ) +
                 β • (Pi.single (C₂_raw[(t₂.val + 1) % C₂_raw.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt t₂.isLt))) (1 : ℝ) : Fin N_sd → ℝ)) =
              (1 - γ) • (Pi.single (C₁[t₁.val]'t₁.isLt) (1 : ℝ) : Fin V₁ → ℝ) +
              γ • (Pi.single (C₁[(t₁.val + 1) % C₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt t₁.isLt))) (1 : ℝ) : Fin V₁ → ℝ) ∧
            (1 - β) * z₂_raw t₂.castSucc + β * z₂_raw t₂.succ =
              (1 - γ) * z₁ t₁.castSucc + γ * z₁ t₁.succ) →
        (∀ s : Fin C_sd.length, ∃ t₂ : Fin C₂_raw.length,
          C_sd[s.val]'s.isLt = C₂_raw[t₂.val]'t₂.isLt ∧
          C_sd[(s.val + 1) % C_sd.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt)) =
            C₂_raw[(t₂.val + 1) % C₂_raw.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt t₂.isLt)) ∧
          ∀ β : ℝ,
            (QuotientAddGroup.mk ((1 - β) * z_sd s.castSucc + β * z_sd s.succ) : AddCircle (1 : ℝ)) =
              QuotientAddGroup.mk ((1 - β) * z₂_raw t₂.castSucc + β * z₂_raw t₂.succ)) →
        ∀ s : Fin C_sd.length, ∃ (i : Fin C₀.length) (α₀ α₁ : ℝ),
          0 ≤ α₀ ∧ α₀ < α₁ ∧ α₁ ≤ 1 ∧
          ∀ β ∈ Set.Icc (0 : ℝ) 1,
            let α := (1 - β) * α₀ + β * α₁
            ι_sd ((1 - β) • (Pi.single (C_sd[s.val]'s.isLt) (1 : ℝ) : Fin N_sd → ℝ) +
                  β • (Pi.single (C_sd[(s.val + 1) % C_sd.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt))) (1 : ℝ) : Fin N_sd → ℝ)) =
              (1 - α) • (Pi.single (C₀[i.val]'i.isLt) (1 : ℝ) : Fin N₁ → ℝ) +
              α • (Pi.single (C₀[(i.val + 1) % C₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) (1 : ℝ) : Fin N₁ → ℝ) ∧
            (QuotientAddGroup.mk ((1 - β) * z_sd s.castSucc + β * z_sd s.succ) : AddCircle (1 : ℝ)) =
              QuotientAddGroup.mk ((1 - α) * z₀ i.castSucc + α * z₀ i.succ) := by
    intro C₀ z₀ C₁ z₁ C₂_raw C_sd z₂_raw z_sd hS1 hS2 hRot s
    obtain ⟨t₂, hC0, hC1, hZrot⟩ := hRot s
    obtain ⟨t₁, γ₀, γ₁, hγ₀, hγ_lt, hγ₁, hStep2⟩ := hS2 t₂
    obtain ⟨i, α₀, α₁, hα₀, hα_lt, hα₁, hStep1⟩ := hS1 t₁
    let α₀' : ℝ := (1 - γ₀) * α₀ + γ₀ * α₁
    let α₁' : ℝ := (1 - γ₁) * α₀ + γ₁ * α₁
    have hα0'_nn : 0 ≤ α₀' := by
      dsimp only [α₀']
      nlinarith
    have hα'_lt : α₀' < α₁' := by
      have hdiff : α₁' - α₀' = (γ₁ - γ₀) * (α₁ - α₀) := by
        dsimp only [α₀', α₁']
        ring
      have hpos : 0 < (γ₁ - γ₀) * (α₁ - α₀) :=
        mul_pos (sub_pos.mpr hγ_lt) (sub_pos.mpr hα_lt)
      linarith
    have hα1'_le : α₁' ≤ 1 := by
      dsimp only [α₁']
      nlinarith
    refine ⟨i, α₀', α₁', hα0'_nn, hα'_lt, hα1'_le, ?_⟩
    intro β hβ
    rcases hβ with ⟨hβ0, hβ1⟩
    let γ : ℝ := (1 - β) * γ₀ + β * γ₁
    have hγ_mem : γ ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨?_, ?_⟩ <;> dsimp only [γ] <;> nlinarith
    obtain ⟨hι2, hz2⟩ := hStep2 β ⟨hβ0, hβ1⟩
    obtain ⟨hι1, hz1⟩ := hStep1 γ hγ_mem
    have hα_eq : (1 - β) * α₀' + β * α₁' = (1 - γ) * α₀ + γ * α₁ := by
      dsimp only [α₀', α₁', γ]
      ring
    refine ⟨?_, ?_⟩
    · dsimp only [ι_sd]
      rw [LinearMap.comp_apply, hC0, hC1, hι2, hι1, hα_eq]
    · rw [hZrot β, hz2, hz1, hα_eq]

  have hBdry_m :=
    hChainBdry cyc_m z_m c_m1 z_m1 c_m2_raw cyc_m_sd z_m2_raw z_m_sd
      hzm1_interp hzm2_interp hRot_m
  have hBdry_p :=
    hChainBdry cyc_p z_p c_p1 z_p1 c_p2_raw cyc_p_sd z_p2_raw z_p_sd
      hzp1_interp hzp2_interp hRot_p

  exact ⟨N_sd, tris_sd, cyc_m_sd, cyc_p_sd, z_m_sd, z_p_sd, ι_sd, γ_seam,
    hAnn_sd, hInj_sd, hImg_sd, hHit_sd, hTri_sd,
    hzm_sd_per, hzp_sd_per, hzm_sd_mono, hzp_sd_mono,
    hBdry_m, hBdry_p,
    hSeam_len, hSeam_nd, hSeam_0, hSeam_last, hSeam_steps, hSeam_buf, hSeam_chord⟩


theorem cut2eas_link_walk_and_off_cut_constancy : ∀ (N_sd : ℕ) (tris_sd : List (CombTri N_sd)) (cyc_m_sd cyc_p_sd γ_seam : List (Fin N_sd)),
      IsCut2EASCombSeamCut N_sd tris_sd cyc_m_sd cyc_p_sd γ_seam →
      IsCut2EASLinkAndSlotSpec tris_sd cyc_m_sd cyc_p_sd γ_seam :=
by
  classical
  intro N_sd tris_sd cyc_m_sd cyc_p_sd γ_seam hCut
  rcases hCut with ⟨hAnn, hG5, hGNodup, hG0, hGM, hGEdges, hOffCut, hChordless⟩
  rcases hAnn with ⟨_hNpos, _hTrisNe, hNodupF, hDistinct, hVertsUniv, _hConnSurf,
    hLm3, hLp3, hNodupM, hNodupP, hDisjMP, hNodupDir, hBdryIn, hSymmIff,
    _hBdryUndir, hLinkProp, _hEuler⟩
  set M := γ_seam.length - 1
  set L_m := cyc_m_sd.length
  set L_p := cyc_p_sd.length
  set K := 2 * M + L_p + L_m
  have hLen : 5 ≤ γ_seam.length ∧ 3 ≤ L_m ∧ 3 ≤ L_p := ⟨hG5, hLm3, hLp3⟩
  have h0g : 0 < γ_seam.length := by omega

  
  have hBdrySeam : ∀ (w : Fin K) (r : ℕ) (hr : r ≤ M),
      (w.val = r ∨ w.val = 2 * M + L_p - r) →
      cut2easBdryOrig cyc_m_sd cyc_p_sd γ_seam w = γ_seam[r]'(by omega) := by
    intro w r hr hw
    unfold cut2easBdryOrig
    rw [dite_eq_left_of_eq_true (eq_true h0g)]
    rcases hw with hw | hw
    · split_ifs
      · simp only [hw]
      all_goals omega
    · split_ifs
      · omega
      · omega
      · have h_idx : 2 * (γ_seam.length - 1) + cyc_p_sd.length - w.val = r := by omega
        simp only [h_idx]
      · omega

  have hBdryP : ∀ (w : Fin K) (j : ℕ) (hj : j < L_p),
      0 < j → w.val = M + j →
      cut2easBdryOrig cyc_m_sd cyc_p_sd γ_seam w = cyc_p_sd[j]'hj := by
    intro w j hj hj_pos hw
    unfold cut2easBdryOrig
    rw [dite_eq_left_of_eq_true (eq_true h0g)]
    split_ifs
    · omega
    · have h_idx : w.val - (γ_seam.length - 1) = j := by omega
      simp only [h_idx]
    all_goals omega

  have hBdryM : ∀ (w : Fin K) (s : ℕ) (hs : s < L_m),
      0 < s → w.val = 2 * M + L_p + (L_m - s) →
      cut2easBdryOrig cyc_m_sd cyc_p_sd γ_seam w = cyc_m_sd[s]'hs := by
    intro w s hs hs_pos hw
    unfold cut2easBdryOrig
    rw [dite_eq_left_of_eq_true (eq_true h0g)]
    split_ifs
    · omega
    · omega
    · omega
    · have h_idx : 2 * (γ_seam.length - 1) + cyc_p_sd.length + cyc_m_sd.length - w.val = s := by
        omega
      simp only [h_idx]

  have hOrig : ∀ v x : Fin N_sd,
      cut2easOrig cyc_m_sd cyc_p_sd γ_seam
        (cut2easLiftCorner tris_sd cyc_m_sd cyc_p_sd γ_seam v x) = v := by
    intro v x
    unfold cut2easLiftCorner
    rw [dite_eq_left_of_eq_true (eq_true hLen)]
    by_cases hv0 : v = γ_seam[0]'(by omega)
    · rw [dite_eq_left_of_eq_true (eq_true hv0)]
      dsimp only [cut2easOrig]
      rw [Fin.addCases_right]
      refine (hBdrySeam _ 0 (by omega) ?_).trans hv0.symm
      dsimp only
      split_ifs <;> omega
    · rw [dite_eq_right_of_eq_false (eq_false hv0)]
      by_cases hvM : v = γ_seam[M]'(by omega)
      · rw [dite_eq_left_of_eq_true (eq_true hvM)]
        dsimp only [cut2easOrig]
        rw [Fin.addCases_right]
        refine (hBdrySeam _ M le_rfl ?_).trans hvM.symm
        dsimp only
        split_ifs <;> omega
      · rw [dite_eq_right_of_eq_false (eq_false hvM)]
        by_cases hvg : v ∈ γ_seam
        · rw [dite_eq_left_of_eq_true (eq_true hvg)]
          set r := List.idxOf v γ_seam
          by_cases hr : 0 < r ∧ r < M
          · rw [dite_eq_left_of_eq_true (eq_true hr)]
            dsimp only [cut2easOrig]
            rw [Fin.addCases_right]
            have hr_lt : r < γ_seam.length := List.idxOf_lt_length_of_mem hvg
            have hv_eq : γ_seam[r]'hr_lt = v := List.getElem_idxOf hr_lt
            refine (hBdrySeam _ r (by omega) ?_).trans hv_eq
            dsimp only
            split_ifs <;> omega
          · rw [dite_eq_right_of_eq_false (eq_false hr)]
            dsimp only [cut2easOrig]
            rw [Fin.addCases_left]
            rfl
        · rw [dite_eq_right_of_eq_false (eq_false hvg)]
          by_cases hvp : v ∈ cyc_p_sd
          · rw [dite_eq_left_of_eq_true (eq_true hvp)]
            set j := List.idxOf v cyc_p_sd
            by_cases hj : 0 < j ∧ j < L_p
            · rw [dite_eq_left_of_eq_true (eq_true hj)]
              dsimp only [cut2easOrig]
              rw [Fin.addCases_right]
              have hj_lt : j < cyc_p_sd.length := List.idxOf_lt_length_of_mem hvp
              have hv_eq : cyc_p_sd[j]'hj_lt = v := List.getElem_idxOf hj_lt
              exact (hBdryP _ j hj_lt hj.1 rfl).trans hv_eq
            · rw [dite_eq_right_of_eq_false (eq_false hj)]
              dsimp only [cut2easOrig]
              rw [Fin.addCases_left]
              rfl
          · rw [dite_eq_right_of_eq_false (eq_false hvp)]
            by_cases hvm : v ∈ cyc_m_sd
            · rw [dite_eq_left_of_eq_true (eq_true hvm)]
              set s := List.idxOf v cyc_m_sd
              by_cases hs : 0 < s ∧ s < L_m
              · rw [dite_eq_left_of_eq_true (eq_true hs)]
                dsimp only [cut2easOrig]
                rw [Fin.addCases_right]
                have hs_lt : s < cyc_m_sd.length := List.idxOf_lt_length_of_mem hvm
                have hv_eq : cyc_m_sd[s]'hs_lt = v := List.getElem_idxOf hs_lt
                exact (hBdryM _ s hs_lt hs.1 rfl).trans hv_eq
              · rw [dite_eq_right_of_eq_false (eq_false hs)]
                dsimp only [cut2easOrig]
                rw [Fin.addCases_left]
                rfl
            · rw [dite_eq_right_of_eq_false (eq_false hvm)]
              dsimp only [cut2easOrig]
              rw [Fin.addCases_left]
              rfl

  have hSlit : ∀ t ∈ tris_sd,
      (cut2easSlitTri tris_sd cyc_m_sd cyc_p_sd γ_seam t).card = 3 ∧
      (cut2easSlitTri tris_sd cyc_m_sd cyc_p_sd γ_seam t).image
        (cut2easOrig cyc_m_sd cyc_p_sd γ_seam) = dTriFinset t := by
    intro t ht
    obtain ⟨h12, h23, h31⟩ := hDistinct t ht
    have hImg : (cut2easSlitTri tris_sd cyc_m_sd cyc_p_sd γ_seam t).image
        (cut2easOrig cyc_m_sd cyc_p_sd γ_seam) = dTriFinset t := by
      unfold cut2easSlitTri dTriFinset
      simp only [Finset.image_insert, Finset.image_singleton, hOrig]
    refine ⟨?_, hImg⟩
    have hCardOrig : (dTriFinset t).card = 3 := by
      unfold dTriFinset
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h23]
      · simp [h12, h31.symm]
    have hGe : 3 ≤ (cut2easSlitTri tris_sd cyc_m_sd cyc_p_sd γ_seam t).card := by
      have hle := Finset.card_image_le
        (s := cut2easSlitTri tris_sd cyc_m_sd cyc_p_sd γ_seam t)
        (f := cut2easOrig cyc_m_sd cyc_p_sd γ_seam)
      rw [hImg, hCardOrig] at hle
      exact hle
    have hLe : (cut2easSlitTri tris_sd cyc_m_sd cyc_p_sd γ_seam t).card ≤ 3 := by
      unfold cut2easSlitTri
      exact le_trans (Finset.card_insert_le _ _)
        (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_of_eq (Finset.card_singleton _)))))
    omega

  have hNodupD : (cut2easTrisD tris_sd cyc_m_sd cyc_p_sd γ_seam).Nodup := by
    have hMapEq : (cut2easTrisD tris_sd cyc_m_sd cyc_p_sd γ_seam).map
        (Finset.image (cut2easOrig cyc_m_sd cyc_p_sd γ_seam)) = tris_sd.map dTriFinset := by
      unfold cut2easTrisD
      rw [List.map_map]
      exact List.map_congr_left (fun t ht => (hSlit t ht).2)
    exact List.Nodup.of_map (Finset.image (cut2easOrig cyc_m_sd cyc_p_sd γ_seam))
      (hMapEq.symm ▸ hNodupF)

  
  have hListIdentities : ∀ (S : List (CombTri N_sd)),
      (∀ τ ∈ S, τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1) →
      ∀ v : Fin N_sd,
        (combLinkArrows S v).map Prod.fst =
          ((combDirEdges S).filter (fun e => decide (e.1 = v))).map Prod.snd ∧
        (combLinkArrows S v).map Prod.snd =
          ((combDirEdges S).filter (fun e => decide (e.2 = v))).map Prod.fst ∧
        ((S.map dTriFinset).filter (fun f => decide (v ∈ f))).map (fun f => f \ {v}) =
          (combLinkArrows S v).map (fun p => ({p.1, p.2} : Finset (Fin N_sd))) := by
    intro S hDistS v
    induction S with
    | nil =>
      simp [combLinkArrows, combDirEdges]
    | cons τ S' ih =>
      obtain ⟨h12, h23, h31⟩ := hDistS τ List.mem_cons_self
      obtain ⟨ih1, ih2, ih3⟩ := ih (fun t ht => hDistS t (List.mem_cons_of_mem _ ht))
      have hcLA : combLinkArrows (τ :: S') v =
          (if v = τ.1 then [(τ.2.1, τ.2.2)]
           else if v = τ.2.1 then [(τ.2.2, τ.1)]
           else if v = τ.2.2 then [(τ.1, τ.2.1)]
           else []) ++ combLinkArrows S' v := by
        unfold combLinkArrows
        rw [List.filterMap_cons]
        split_ifs <;> rfl
      have hcDE : combDirEdges (τ :: S') =
          [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)] ++ combDirEdges S' := rfl
      rw [hcLA, hcDE, List.map_cons]
      by_cases hv1 : v = τ.1
      · subst hv1
        have hne21 : τ.2.1 ≠ τ.1 := h12.symm
        have hne31 : τ.2.2 ≠ τ.1 := h31
        have hmem_f : decide (τ.1 ∈ dTriFinset τ) = true := by simp [dTriFinset]
        have hsdiff : dTriFinset τ \ {τ.1} = {τ.2.1, τ.2.2} := by
          ext z
          simp only [dTriFinset, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · tauto
          · rintro (rfl | rfl) <;> simp [hne21, hne31]
        simp only [ite_true, List.map_append, List.filter_append, List.filter_cons,
          hmem_f, List.map_cons, ih1, ih2, ih3]
        simp [hne21, hne31, hsdiff]
      · by_cases hv2 : v = τ.2.1
        · subst hv2
          have hne12 : τ.1 ≠ τ.2.1 := h12
          have hne32 : τ.2.2 ≠ τ.2.1 := h23.symm
          have hmem_f : decide (τ.2.1 ∈ dTriFinset τ) = true := by simp [dTriFinset]
          have hsdiff : dTriFinset τ \ {τ.2.1} = {τ.2.2, τ.1} := by
            ext z
            simp only [dTriFinset, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · tauto
            · rintro (rfl | rfl) <;> simp [hne32, hne12]
          simp only [hv1, ite_false, ite_true, List.map_append, List.filter_append,
            List.filter_cons, hmem_f, List.map_cons, ih1, ih2, ih3]
          simp [hne12, hne32, hsdiff]
        · by_cases hv3 : v = τ.2.2
          · subst hv3
            have hne13 : τ.1 ≠ τ.2.2 := h31.symm
            have hne23 : τ.2.1 ≠ τ.2.2 := h23
            have hmem_f : decide (τ.2.2 ∈ dTriFinset τ) = true := by simp [dTriFinset]
            have hsdiff : dTriFinset τ \ {τ.2.2} = {τ.1, τ.2.1} := by
              ext z
              simp only [dTriFinset, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · tauto
              · rintro (rfl | rfl) <;> simp [hne13, hne23]
            simp only [hv1, hv2, ite_false, ite_true, List.map_append, List.filter_append,
              List.filter_cons, hmem_f, List.map_cons, ih1, ih2, ih3]
            simp [hne13, hne23, hsdiff]
          · have hne1 : τ.1 ≠ v := fun h => hv1 h.symm
            have hne2 : τ.2.1 ≠ v := fun h => hv2 h.symm
            have hne3 : τ.2.2 ≠ v := fun h => hv3 h.symm
            have hmem_f : decide (v ∈ dTriFinset τ) = false := by
              simp [dTriFinset, hv1, hv2, hv3]
            simp only [hv1, hv2, hv3, ite_false, List.map_append, List.filter_append,
              List.filter_cons, hmem_f, ih1, ih2]
            simp [hne1, hne2, hne3, ih3]

  have hFstSpec : ∀ v : Fin N_sd,
      ((combLinkArrows tris_sd v).map Prod.fst).Nodup ∧
      ∀ u : Fin N_sd, u ∈ (combLinkArrows tris_sd v).map Prod.fst ↔ (v, u) ∈ combDirEdges tris_sd := by
    intro v
    have hEq := (hListIdentities tris_sd hDistinct v).1
    rw [hEq]
    refine ⟨?_, ?_⟩
    · refine List.Nodup.map_on ?_ (hNodupDir.filter _)
      intro e₁ he₁ e₂ he₂ hsnd
      have h1 : e₁.1 = v := of_decide_eq_true (List.mem_filter.mp he₁).2
      have h2 : e₂.1 = v := of_decide_eq_true (List.mem_filter.mp he₂).2
      exact Prod.ext (h1.trans h2.symm) hsnd
    · intro u
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun ⟨⟨_, _⟩, ⟨hmem, rfl⟩, rfl⟩ => hmem, fun hmem => ⟨(v, u), ⟨hmem, rfl⟩, rfl⟩⟩

  have hSndSpec : ∀ v : Fin N_sd,
      ((combLinkArrows tris_sd v).map Prod.snd).Nodup ∧
      ∀ u : Fin N_sd, u ∈ (combLinkArrows tris_sd v).map Prod.snd ↔ (u, v) ∈ combDirEdges tris_sd := by
    intro v
    have hEq := (hListIdentities tris_sd hDistinct v).2.1
    rw [hEq]
    refine ⟨?_, ?_⟩
    · refine List.Nodup.map_on ?_ (hNodupDir.filter _)
      intro e₁ he₁ e₂ he₂ hfst
      have h1 : e₁.2 = v := of_decide_eq_true (List.mem_filter.mp he₁).2
      have h2 : e₂.2 = v := of_decide_eq_true (List.mem_filter.mp he₂).2
      exact Prod.ext hfst (h1.trans h2.symm)
    · intro u
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun ⟨⟨_, _⟩, ⟨hmem, rfl⟩, rfl⟩ => hmem, fun hmem => ⟨(u, v), ⟨hmem, rfl⟩, rfl⟩⟩

  have hArrowTri : ∀ v x y : Fin N_sd, (x, y) ∈ combLinkArrows tris_sd v →
      v ≠ x ∧ x ≠ y ∧ y ≠ v ∧
      ∃ t ∈ tris_sd, ({v, x, y} : Finset (Fin N_sd)) = dTriFinset t := by
    intro v x y hmem
    unfold combLinkArrows at hmem
    rcases List.mem_filterMap.mp hmem with ⟨t, ht, hopt⟩
    obtain ⟨h12, h23, h31⟩ := hDistinct t ht
    split_ifs at hopt with hv1 hv2 hv3
    · injection hopt with hpair
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      refine ⟨hv1 ▸ h12, h23, hv1 ▸ h31, t, ht, ?_⟩
      ext z; simp [dTriFinset, hv1]
    · injection hopt with hpair
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      refine ⟨hv2 ▸ h23, h31, hv2 ▸ h12, t, ht, ?_⟩
      ext z; simp [dTriFinset, hv2]; tauto
    · injection hopt with hpair
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      refine ⟨hv3 ▸ h31, h12, hv3 ▸ h23, t, ht, ?_⟩
      ext z; simp [dTriFinset, hv3]; tauto

  have hNoTwoCycle : ∀ v a b : Fin N_sd,
      (a, b) ∈ combLinkArrows tris_sd v → (b, a) ∈ combLinkArrows tris_sd v → False := by
    intro v a b hab hba
    have hne : a ≠ b := (hArrowTri v a b hab).2.1
    unfold combLinkArrows at hab hba
    rcases List.mem_filterMap.mp hab with ⟨t₁, ht₁, hopt₁⟩
    rcases List.mem_filterMap.mp hba with ⟨t₂, ht₂, hopt₂⟩
    have hSet1 : dTriFinset t₁ = {v, a, b} := by
      have h1 := hopt₁
      split_ifs at h1 with hv1 hv2 hv3
      · injection h1 with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
        ext z; simp [dTriFinset, hv1]
      · injection h1 with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
        ext z; simp [dTriFinset, hv2]; tauto
      · injection h1 with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
        ext z; simp [dTriFinset, hv3]; tauto
    have hSet2 : dTriFinset t₂ = {v, a, b} := by
      have h2 := hopt₂
      split_ifs at h2 with hv1 hv2 hv3
      · injection h2 with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
        ext z; simp [dTriFinset, hv1]; tauto
      · injection h2 with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
        ext z; simp [dTriFinset, hv2]; tauto
      · injection h2 with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
        ext z; simp [dTriFinset, hv3]; tauto
    rcases List.mem_iff_getElem.mp ht₁ with ⟨i₁, hi₁, rfl⟩
    rcases List.mem_iff_getElem.mp ht₂ with ⟨i₂, hi₂, rfl⟩
    have hi_eq : i₁ = i₂ := by
      have hm1 : (tris_sd.map dTriFinset)[i₁]'(by simpa using hi₁) = dTriFinset tris_sd[i₁] :=
        List.getElem_map _
      have hm2 : (tris_sd.map dTriFinset)[i₂]'(by simpa using hi₂) = dTriFinset tris_sd[i₂] :=
        List.getElem_map _
      exact (List.Nodup.getElem_inj_iff hNodupF).mp (hm1.trans (hSet1.trans (hSet2.symm.trans hm2.symm)))
    subst hi_eq
    have hEqSome : some (a, b) = some (b, a) := hopt₁.symm.trans hopt₂
    injection hEqSome with hp
    exact hne (congrArg Prod.fst hp)

  have hUniqueNext : ∀ v x y : Fin N_sd,
      (x, y) ∈ combLinkArrows tris_sd v → cut2easLinkNext tris_sd v x = y := by
    intro v x y hxy
    unfold cut2easLinkNext
    cases hfind : (combLinkArrows tris_sd v).find? (fun p => p.1 == x) with
    | none =>
      exfalso
      have hnone := (List.find?_eq_none.mp hfind) (x, y) hxy
      simp at hnone
    | some p =>
      have hp_mem : p ∈ combLinkArrows tris_sd v := List.mem_of_find?_eq_some hfind
      have hp_true := @List.find?_some _ (fun q : Fin N_sd × Fin N_sd => q.1 == x) _ _ hfind
      have hp1 : p.1 = x := beq_iff_eq.mp hp_true
      rcases List.mem_iff_getElem.mp hp_mem with ⟨i₁, hi₁, hp_eq⟩
      rcases List.mem_iff_getElem.mp hxy with ⟨i₂, hi₂, hxy_eq⟩
      have hi_eq : i₁ = i₂ := by
        have hm1 : ((combLinkArrows tris_sd v).map Prod.fst)[i₁]'(by simpa using hi₁) =
            ((combLinkArrows tris_sd v)[i₁]'hi₁).1 := List.getElem_map _
        have hm2 : ((combLinkArrows tris_sd v).map Prod.fst)[i₂]'(by simpa using hi₂) =
            ((combLinkArrows tris_sd v)[i₂]'hi₂).1 := List.getElem_map _
        rw [hp_eq] at hm1
        rw [hxy_eq] at hm2
        exact (List.Nodup.getElem_inj_iff (hFstSpec v).1).mp (hm1.trans (hp1.trans hm2.symm))
      subst hi_eq
      have hp_xy : p = (x, y) := hp_eq.symm.trans hxy_eq
      exact congrArg Prod.snd hp_xy

  have hNextOnFst : ∀ v x : Fin N_sd,
      (v, x) ∈ combDirEdges tris_sd →
      (x, cut2easLinkNext tris_sd v x) ∈ combLinkArrows tris_sd v ∧
      (cut2easLinkNext tris_sd v x, v) ∈ combDirEdges tris_sd := by
    intro v x hx
    have hmem_fst : x ∈ (combLinkArrows tris_sd v).map Prod.fst := (hFstSpec v).2 x |>.mpr hx
    rcases List.mem_map.mp hmem_fst with ⟨⟨x', y⟩, hxy, rfl⟩
    have hny : cut2easLinkNext tris_sd v x' = y := hUniqueNext v x' y hxy
    rw [hny]
    exact ⟨hxy, (hSndSpec v).2 y |>.mp (List.mem_map.mpr ⟨(x', y), hxy, rfl⟩)⟩

  have hNextInj : ∀ v x₁ x₂ : Fin N_sd,
      (v, x₁) ∈ combDirEdges tris_sd →
      (v, x₂) ∈ combDirEdges tris_sd →
      cut2easLinkNext tris_sd v x₁ = cut2easLinkNext tris_sd v x₂ → x₁ = x₂ := by
    intro v x₁ x₂ hx₁ hx₂ hEq
    have ha₁ := (hNextOnFst v x₁ hx₁).1
    have ha₂ := (hNextOnFst v x₂ hx₂).1
    rcases List.mem_iff_getElem.mp ha₁ with ⟨i₁, hi₁, he₁⟩
    rcases List.mem_iff_getElem.mp ha₂ with ⟨i₂, hi₂, he₂⟩
    have hi_eq : i₁ = i₂ := by
      have hm1 : ((combLinkArrows tris_sd v).map Prod.snd)[i₁]'(by simpa using hi₁) =
          ((combLinkArrows tris_sd v)[i₁]'hi₁).2 := List.getElem_map _
      have hm2 : ((combLinkArrows tris_sd v).map Prod.snd)[i₂]'(by simpa using hi₂) =
          ((combLinkArrows tris_sd v)[i₂]'hi₂).2 := List.getElem_map _
      rw [he₁] at hm1
      rw [he₂] at hm2
      exact (List.Nodup.getElem_inj_iff (hSndSpec v).1).mp (hm1.trans (hEq.trans hm2.symm))
    subst hi_eq
    exact congrArg Prod.fst (he₁.symm.trans he₂)

  have hWalkIter : ∀ (v : Fin N_sd) (m : ℕ) (cur : Fin N_sd),
      cut2easLinkWalk tris_sd v m cur =
        (List.range m).map (fun q => (cut2easLinkNext tris_sd v)^[q] cur) := by
    intro v m
    induction m with
    | zero => intro cur; rfl
    | succ m ih =>
      intro cur
      simp only [cut2easLinkWalk, ih, List.range_succ_eq_map, List.map_cons,
        Function.iterate_zero_apply, List.map_map]
      rfl

  have hPermOfSubLen : ∀ {α : Type} [DecidableEq α] {L₁ L₂ : List α},
      L₁.Nodup → L₂.Nodup → L₁.length = L₂.length → (∀ x ∈ L₁, x ∈ L₂) → L₂.Perm L₁ := by
    intro α _ L₁ L₂ hN₁ hN₂ hLenEq hSub
    have hSubF : L₁.toFinset ⊆ L₂.toFinset := fun x hx =>
      List.mem_toFinset.mpr (hSub x (List.mem_toFinset.mp hx))
    have hCardEq : L₂.toFinset.card ≤ L₁.toFinset.card := by
      rw [List.toFinset_card_of_nodup hN₁, List.toFinset_card_of_nodup hN₂, hLenEq]
    have hFEq : L₁.toFinset = L₂.toFinset := Finset.eq_of_subset_of_card_le hSubF hCardEq
    exact List.perm_of_nodup_nodup_toFinset_eq hN₂ hN₁ hFEq.symm

  have hConnClosed : ∀ (v u_init : Fin N_sd) (O : Finset (Fin N_sd)),
      let S_fst := ((combLinkArrows tris_sd v).map Prod.fst).toFinset
      let S_snd := ((combLinkArrows tris_sd v).map Prod.snd).toFinset
      u_init ∈ O →
      u_init ∈ S_fst ∪ S_snd →
      (∀ p ∈ combLinkArrows tris_sd v, p.1 ∈ O ↔ p.2 ∈ O) →
      S_fst ∪ S_snd ⊆ O := by
    intro v u_init O S_fst S_snd hu_O hu_in hInv
    set lkEdges := ((tris_sd.map dTriFinset).filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
    set lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
    have hLkEq : lkEdges = (combLinkArrows tris_sd v).map (fun p => ({p.1, p.2} : Finset (Fin N_sd))) :=
      (hListIdentities tris_sd hDistinct v).2.2
    have hVertsEq : ∀ u : Fin N_sd, u ∈ lkVerts ↔ u ∈ S_fst ∪ S_snd := by
      intro u
      simp only [lkVerts, S_fst, S_snd, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, List.mem_toFinset]
      rw [hLkEq]
      constructor
      · rintro ⟨s, hs, hu_s⟩
        rcases List.mem_map.mp hs with ⟨p, hp, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_s
        rcases hu_s with rfl | rfl
        · exact Or.inl (List.mem_map.mpr ⟨p, hp, rfl⟩)
        · exact Or.inr (List.mem_map.mpr ⟨p, hp, rfl⟩)
      · rintro (hf | hs)
        · rcases List.mem_map.mp hf with ⟨p, hp, rfl⟩
          exact ⟨{p.1, p.2}, List.mem_map.mpr ⟨p, hp, rfl⟩, by simp⟩
        · rcases List.mem_map.mp hs with ⟨p, hp, rfl⟩
          exact ⟨{p.1, p.2}, List.mem_map.mpr ⟨p, hp, rfl⟩, by simp⟩
    have hConn := (hLinkProp v).1.2 u_init ((hVertsEq u_init).mpr hu_in)
    intro u hu
    have hRel := hConn u ((hVertsEq u).mpr hu)
    clear hu
    induction hRel with
    | refl => exact hu_O
    | tail _ hstep ih =>
      rcases hstep with ⟨c, hc, ha, hb⟩
      change c ∈ lkEdges at hc
      rw [hLkEq] at hc
      rcases List.mem_map.mp hc with ⟨p, hp, rfl⟩
      have hp_iff := hInv p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact ih
      · exact hp_iff.mp ih
      · exact hp_iff.mpr ih
      · exact ih

  
  have hIntWalk : ∀ v : Fin N_sd, v ∉ cyc_m_sd → v ∉ cyc_p_sd →
      (∃ u₀ : Fin N_sd, (v, u₀) ∈ combDirEdges tris_sd) ∧
      ∀ u₀ : Fin N_sd, (v, u₀) ∈ combDirEdges tris_sd →
        let d := (combLinkArrows tris_sd v).length
        let us := cut2easLinkWalk tris_sd v d u₀
        us.length = d ∧ us.Nodup ∧ v ∉ us ∧ 3 ≤ d ∧
        (∀ h0 : 0 < us.length, us[0]'h0 = u₀) ∧
        (combLinkArrows tris_sd v).Perm ((List.finRange us.length).map fun i =>
          (us[i.val]'i.isLt,
           us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) := by
    intro v hvm hvp
    have hExEdge : ∃ u₀ : Fin N_sd, (v, u₀) ∈ combDirEdges tris_sd := by
      have hv_surf : v ∈ surf2Verts N_sd (tris_sd.map dTriFinset) := by
        rw [hVertsUniv]; exact Finset.mem_univ v
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map] at hv_surf
      rcases hv_surf with ⟨_, ⟨τ, hτ, rfl⟩, hv_τ⟩
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hv_τ
      rcases hv_τ with rfl | rfl | rfl
      · exact ⟨τ.2.1, List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩⟩
      · exact ⟨τ.2.2, List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩⟩
      · exact ⟨τ.1, List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩⟩
    refine ⟨hExEdge, ?_⟩
    intro u₀ hu₀
    set A_v := combLinkArrows tris_sd v
    set d := A_v.length
    set next := cut2easLinkNext tris_sd v
    set S_fst := (A_v.map Prod.fst).toFinset
    have hNotBdry : ∀ e : Fin N_sd × Fin N_sd, (e.1 = v ∨ e.2 = v) →
        e ∉ cut2eCycleDirEdges cyc_p_sd ++ (cut2eCycleDirEdges cyc_m_sd).map Prod.swap := by
      intro e he hmem
      rcases List.mem_append.mp hmem with hp | hm
      · unfold cut2eCycleDirEdges at hp
        rcases List.mem_map.mp hp with ⟨i, _, hi_eq⟩
        rcases he with h1 | h2
        · exact hvp (h1 ▸ (congrArg Prod.fst hi_eq) ▸ List.getElem_mem i.isLt)
        · exact hvp (h2 ▸ (congrArg Prod.snd hi_eq) ▸ List.getElem_mem _)
      · rcases List.mem_map.mp hm with ⟨⟨a, b⟩, hp, rfl⟩
        unfold cut2eCycleDirEdges at hp
        rcases List.mem_map.mp hp with ⟨i, _, hi_eq⟩
        rcases Prod.mk.inj hi_eq with ⟨ha, hb⟩
        rcases he with h1 | h2
        · dsimp only [Prod.swap] at h1
          exact hvm (h1 ▸ hb ▸ List.getElem_mem _)
        · dsimp only [Prod.swap] at h2
          exact hvm (h2 ▸ ha ▸ List.getElem_mem i.isLt)
    have hSymmV : ∀ u : Fin N_sd,
        (v, u) ∈ combDirEdges tris_sd ↔ (u, v) ∈ combDirEdges tris_sd := by
      intro u
      exact ⟨fun hvu => (hSymmIff (v, u) hvu).mpr (hNotBdry (v, u) (Or.inl rfl)),
        fun huv => (hSymmIff (u, v) huv).mpr (hNotBdry (u, v) (Or.inr rfl))⟩
    have hMemS : ∀ u : Fin N_sd, u ∈ S_fst ↔ (v, u) ∈ combDirEdges tris_sd := fun u =>
      List.mem_toFinset.trans ((hFstSpec v).2 u)
    have hCardS : S_fst.card = d := by
      rw [List.toFinset_card_of_nodup (hFstSpec v).1, List.length_map]
    have hNextMemS : ∀ x ∈ S_fst, next x ∈ S_fst := by
      intro x hx
      have hsnd := (hNextOnFst v x ((hMemS x).mp hx)).2
      exact (hMemS (next x)).mpr ((hSymmV (next x)).mpr hsnd)
    have hIterMem : ∀ (n : ℕ) {x : Fin N_sd}, x ∈ S_fst → next^[n] x ∈ S_fst := by
      intro n
      induction n with
      | zero => intro x hx; exact hx
      | succ n ih =>
        intro x hx
        rw [Function.iterate_succ_apply']
        exact hNextMemS _ (ih hx)
    have hIterInj : ∀ (n : ℕ) {x₁ x₂ : Fin N_sd},
        x₁ ∈ S_fst → x₂ ∈ S_fst → next^[n] x₁ = next^[n] x₂ → x₁ = x₂ := by
      intro n
      induction n with
      | zero => intro x₁ x₂ _ _ h; exact h
      | succ n ih =>
        intro x₁ x₂ hx₁ hx₂ h
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at h
        have hnEq := ih (hNextMemS x₁ hx₁) (hNextMemS x₂ hx₂) h
        exact hNextInj v x₁ x₂ ((hMemS x₁).mp hx₁) ((hMemS x₂).mp hx₂) hnEq
    have hu₀_S : u₀ ∈ S_fst := (hMemS u₀).mpr hu₀
    have hExPer : ∃ k : ℕ, 1 ≤ k ∧ next^[k] u₀ = u₀ := by
      have hCardLt : S_fst.card < (Finset.range (d + 1)).card := by
        rw [hCardS, Finset.card_range]; omega
      have hMaps : Set.MapsTo (fun q => next^[q] u₀) ↑(Finset.range (d + 1)) ↑S_fst :=
        fun q _ => hIterMem q hu₀_S
      obtain ⟨a, _, b, _, hab_ne, hab_eq⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to hCardLt hMaps
      rcases Nat.lt_or_gt_of_ne hab_ne with hlt | hgt
      · refine ⟨b - a, by omega, ?_⟩
        have hb_split : next^[b] u₀ = next^[a] (next^[b - a] u₀) := by
          rw [← Function.iterate_add_apply, show a + (b - a) = b by omega]
        rw [hb_split] at hab_eq
        exact (hIterInj a hu₀_S (hIterMem (b - a) hu₀_S) hab_eq).symm
      · refine ⟨a - b, by omega, ?_⟩
        have ha_split : next^[a] u₀ = next^[b] (next^[a - b] u₀) := by
          rw [← Function.iterate_add_apply, show b + (a - b) = a by omega]
        rw [ha_split] at hab_eq
        exact hIterInj b (hIterMem (a - b) hu₀_S) hu₀_S hab_eq
    set k₀ := Nat.find hExPer
    have hk₀_pos : 1 ≤ k₀ := (Nat.find_spec hExPer).1
    have hk₀_per : next^[k₀] u₀ = u₀ := (Nat.find_spec hExPer).2
    have hk₀_inj : ∀ i j : ℕ, i < j → j < k₀ → next^[i] u₀ ≠ next^[j] u₀ := by
      intro i j hij hjk hEq
      have hj_split : next^[j] u₀ = next^[i] (next^[j - i] u₀) := by
        rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]
      rw [hj_split] at hEq
      have hPerSub : next^[j - i] u₀ = u₀ :=
        (hIterInj i hu₀_S (hIterMem (j - i) hu₀_S) hEq).symm
      exact Nat.find_min hExPer (show j - i < k₀ by omega) ⟨by omega, hPerSub⟩
    set us_k := (List.range k₀).map (fun q => next^[q] u₀)
    have hus_k_nodup : us_k.Nodup := by
      refine List.Nodup.map_on ?_ List.nodup_range
      intro a ha b hb hEq
      have ha_lt : a < k₀ := List.mem_range.mp ha
      have hb_lt : b < k₀ := List.mem_range.mp hb
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact absurd hEq (hk₀_inj a b hlt hb_lt)
      · rfl
      · exact absurd hEq.symm (hk₀_inj b a hgt ha_lt)
    set O := us_k.toFinset
    have hu₀_O : u₀ ∈ O :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨0, List.mem_range.mpr hk₀_pos, rfl⟩)
    have hO_sub : O ⊆ S_fst := by
      intro x hx
      rcases List.mem_map.mp (List.mem_toFinset.mp hx) with ⟨q, _, rfl⟩
      exact hIterMem q hu₀_S
    have hO_inv : ∀ p ∈ A_v, p.1 ∈ O ↔ p.2 ∈ O := by
      intro p hp
      have hp1_edge : (v, p.1) ∈ combDirEdges tris_sd :=
        (hFstSpec v).2 p.1 |>.mp (List.mem_map.mpr ⟨p, hp, rfl⟩)
      have hp2_eq : p.2 = next p.1 := (hUniqueNext v p.1 p.2 hp).symm
      rw [hp2_eq]
      constructor
      · intro hp1_O
        rcases List.mem_map.mp (List.mem_toFinset.mp hp1_O) with ⟨q, hq, hq_eq⟩
        have hq_lt : q < k₀ := List.mem_range.mp hq
        rw [← hq_eq, (Function.iterate_succ_apply' next q u₀).symm]
        by_cases hq1 : q + 1 < k₀
        · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨q + 1, List.mem_range.mpr hq1, rfl⟩)
        · have hqk : q.succ = k₀ := by omega
          rw [hqk, hk₀_per]
          exact hu₀_O
      · intro hnp_O
        rcases List.mem_map.mp (List.mem_toFinset.mp hnp_O) with ⟨r, hr, hr_eq⟩
        have hr_lt : r < k₀ := List.mem_range.mp hr
        let q : ℕ := if r = 0 then k₀ - 1 else r - 1
        have hq_lt : q < k₀ := by dsimp only [q]; split_ifs <;> omega
        have hnext_q : next (next^[q] u₀) = next^[r] u₀ := by
          rw [(Function.iterate_succ_apply' next q u₀).symm]
          by_cases hr0 : r = 0
          · have hq1 : q.succ = k₀ := by
              dsimp only [q]; simp only [hr0, ↓reduceIte]; omega
            rw [hq1, hr0, Function.iterate_zero_apply, hk₀_per]
          · have hq1 : q.succ = r := by
              dsimp only [q]; simp only [hr0, ↓reduceIte]; omega
            rw [hq1]
        have hp1_eq : p.1 = next^[q] u₀ :=
          hNextInj v p.1 (next^[q] u₀) hp1_edge ((hMemS _).mp (hIterMem q hu₀_S))
            (hr_eq.symm.trans hnext_q.symm)
        rw [hp1_eq]
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨q, List.mem_range.mpr hq_lt, rfl⟩)
    have hS_sub_O : S_fst ⊆ O := by
      have hSubUnion := hConnClosed v u₀ O hu₀_O (Finset.mem_union_left _ hu₀_S) hO_inv
      exact fun x hx => hSubUnion (Finset.mem_union_left _ hx)
    have hO_eq_S : O = S_fst := Finset.Subset.antisymm hO_sub hS_sub_O
    have hk₀_eq_d : k₀ = d := by
      have hc := congrArg Finset.card hO_eq_S
      rwa [List.toFinset_card_of_nodup hus_k_nodup, List.length_map, List.length_range, hCardS] at hc
    set us := cut2easLinkWalk tris_sd v d u₀
    have hus_eq : us = us_k := by
      dsimp only [us, us_k]
      rw [hWalkIter, hk₀_eq_d]
    have hus_len : us.length = d := by rw [hus_eq, List.length_map, List.length_range, hk₀_eq_d]
    have hus_nodup : us.Nodup := hus_eq ▸ hus_k_nodup
    have hv_not_us : v ∉ us := by
      intro hv_in
      have hv_S : v ∈ S_fst := hO_sub (List.mem_toFinset.mpr (hus_eq ▸ hv_in))
      have hvv := (hNextOnFst v v ((hMemS v).mp hv_S)).1
      exact (hArrowTri v v _ hvv).1 rfl
    have hus_get : ∀ (q : ℕ) (hq : q < us.length), us[q]'hq = next^[q] u₀ := by
      intro q hq
      have hqk : q < us_k.length := hus_eq ▸ hq
      have heq : us[q]'hq = us_k[q]'hqk := by simp only [hus_eq]
      rw [heq, List.getElem_map, List.getElem_range]
    have hus0 : ∀ h0 : 0 < us.length, us[0]'h0 = u₀ := fun h0 => by
      rw [hus_get 0 h0, Function.iterate_zero_apply]
    have hd_ge3 : 3 ≤ d := by
      by_contra hlt3
      have hd12 : d = 1 ∨ d = 2 := by omega
      rcases hd12 with hd1 | hd2
      · have hper1 : next u₀ = u₀ := by
          have hp : next^[k₀] u₀ = u₀ := hk₀_per
          rw [hk₀_eq_d, hd1, Function.iterate_one] at hp
          exact hp
        have harr1 : (u₀, next u₀) ∈ A_v := (hNextOnFst v u₀ hu₀).1
        rw [hper1] at harr1
        exact (hArrowTri v u₀ u₀ harr1).2.1 rfl
      · have hper2 : next (next u₀) = u₀ := by
          have hp : next^[k₀] u₀ = u₀ := hk₀_per
          rw [hk₀_eq_d, hd2] at hp
          exact hp
        have harr1 : (u₀, next u₀) ∈ A_v := (hNextOnFst v u₀ hu₀).1
        have harr2 : (next u₀, next (next u₀)) ∈ A_v :=
          (hNextOnFst v (next u₀) ((hMemS _).mp (hNextMemS u₀ hu₀_S))).1
        rw [hper2] at harr2
        exact hNoTwoCycle v u₀ (next u₀) harr1 harr2
    set C_pairs := (List.finRange us.length).map fun i =>
      (us[i.val]'i.isLt, us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
    have hCPairsNodup : C_pairs.Nodup := by
      refine List.Nodup.map_on ?_ (List.nodup_finRange _)
      intro i₁ _ i₂ _ hEq
      exact Fin.ext ((List.Nodup.getElem_inj_iff hus_nodup).mp (congrArg Prod.fst hEq))
    have hCPairsSub : ∀ p ∈ C_pairs, p ∈ A_v := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
      rw [hus_get i.val i.isLt, hus_get ((i.val + 1) % us.length) _]
      set q_i := i.val
      have hq_i : q_i < d := hus_len ▸ i.isLt
      have hmod_eq : (q_i + 1) % us.length = (q_i + 1) % d := by rw [hus_len]
      have hNextStep : next^[(q_i + 1) % d] u₀ = next (next^[q_i] u₀) := by
        by_cases hi1 : q_i + 1 < d
        · rw [Nat.mod_eq_of_lt hi1, Function.iterate_succ_apply']
        · have hi_end : q_i + 1 = d := by omega
          rw [hi_end, Nat.mod_self, Function.iterate_zero_apply]
          have hp : next^[k₀] u₀ = u₀ := hk₀_per
          rw [hk₀_eq_d, ← hi_end, Function.iterate_succ_apply'] at hp
          exact hp.symm
      rw [hmod_eq, hNextStep]
      exact (hNextOnFst v _ ((hMemS _).mp (hIterMem q_i hu₀_S))).1
    have hANodup : A_v.Nodup := List.Nodup.of_map Prod.fst (hFstSpec v).1
    have hCPairsLen : C_pairs.length = A_v.length := by
      simp [C_pairs, hus_len, d]
    exact ⟨hus_len, hus_nodup, hv_not_us, hd_ge3, hus0,
      hPermOfSubLen hCPairsNodup hANodup hCPairsLen hCPairsSub⟩

  
  have hBdryPathGen : ∀ (v u_start u_end : Fin N_sd),
      (v, u_start) ∈ combDirEdges tris_sd →
      (u_start, v) ∉ combDirEdges tris_sd →
      (u_end, v) ∈ combDirEdges tris_sd →
      (v, u_end) ∉ combDirEdges tris_sd →
      (∀ u : Fin N_sd, u ≠ u_end → (u, v) ∈ combDirEdges tris_sd → (v, u) ∈ combDirEdges tris_sd) →
      let d := (combLinkArrows tris_sd v).length
      let us := cut2easLinkWalk tris_sd v (d + 1) u_start
      us.length = d + 1 ∧ us.Nodup ∧ v ∉ us ∧ 1 ≤ d ∧
      (∀ h0 : 0 < us.length, us[0]'h0 = u_start) ∧
      (∀ hd : d < us.length, us[d]'hd = u_end) ∧
      (combLinkArrows tris_sd v).Perm ((List.finRange (us.length - 1)).map fun i =>
        (us[i.val]'(by have := i.isLt; omega),
         us[i.val + 1]'(by have := i.isLt; omega))) := by
    intro v u_start u_end hStartIn hStartNotIn hEndIn hEndNotIn hOtherBack
    set A_v := combLinkArrows tris_sd v
    set d := A_v.length
    set next := cut2easLinkNext tris_sd v
    set S_fst := (A_v.map Prod.fst).toFinset
    set S_snd := (A_v.map Prod.snd).toFinset
    have hMemFst : ∀ u : Fin N_sd, u ∈ S_fst ↔ (v, u) ∈ combDirEdges tris_sd := fun u =>
      List.mem_toFinset.trans ((hFstSpec v).2 u)
    have hMemSnd : ∀ u : Fin N_sd, u ∈ S_snd ↔ (u, v) ∈ combDirEdges tris_sd := fun u =>
      List.mem_toFinset.trans ((hSndSpec v).2 u)
    have hCardFst : S_fst.card = d := by
      rw [List.toFinset_card_of_nodup (hFstSpec v).1, List.length_map]
    have hu_start_fst : u_start ∈ S_fst := (hMemFst u_start).mpr hStartIn
    have hu_start_not_snd : u_start ∉ S_snd := fun h => hStartNotIn ((hMemSnd u_start).mp h)
    have hu_end_snd : u_end ∈ S_snd := (hMemSnd u_end).mpr hEndIn
    have hu_end_not_fst : u_end ∉ S_fst := fun h => hEndNotIn ((hMemFst u_end).mp h)
    have hd_pos : 1 ≤ d := by
      rw [← hCardFst]; exact Finset.card_pos.mpr ⟨u_start, hu_start_fst⟩
    have hSndDiff : ∀ u ∈ S_snd, u ∉ S_fst → u = u_end := by
      intro u hu_snd hu_nfst
      by_contra hne
      exact hu_nfst ((hMemFst u).mpr (hOtherBack u hne ((hMemSnd u).mp hu_snd)))
    have hUnionEq : S_fst ∪ S_snd = insert u_end S_fst := by
      ext u
      simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro (hf | hs)
        · exact Or.inr hf
        · by_cases hf : u ∈ S_fst
          · exact Or.inr hf
          · exact Or.inl (hSndDiff u hs hf)
      · rintro (rfl | hf)
        · exact Or.inr hu_end_snd
        · exact Or.inl hf
    have hCardUnion : (S_fst ∪ S_snd).card = d + 1 := by
      rw [hUnionEq, Finset.card_insert_of_notMem hu_end_not_fst, hCardFst]
    have hNoRepeat : ∀ (m : ℕ), (∀ r < m, next^[r] u_start ∈ S_fst) →
        ∀ i j : ℕ, i < j → j ≤ m → next^[i] u_start ≠ next^[j] u_start := by
      intro m hInFst i
      induction i with
      | zero =>
        intro j hij hjm hEq
        have hj1_lt : j - 1 < m := by omega
        have hx_fst : next^[j - 1] u_start ∈ S_fst := hInFst (j - 1) hj1_lt
        have hj_snd : next^[j] u_start ∈ S_snd := by
          rw [show j = (j - 1) + 1 by omega, Function.iterate_succ_apply']
          exact (hMemSnd _).mpr (hNextOnFst v _ ((hMemFst _).mp hx_fst)).2
        rw [Function.iterate_zero_apply] at hEq
        exact hu_start_not_snd (hEq ▸ hj_snd)
      | succ i ih =>
        intro j hij hjm hEq
        cases j with
        | zero => omega
        | succ j' =>
          have hi_fst : next^[i] u_start ∈ S_fst := hInFst i (by omega)
          have hj_fst : next^[j'] u_start ∈ S_fst := hInFst j' (by omega)
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at hEq
          have hPrevEq : next^[i] u_start = next^[j'] u_start :=
            hNextInj v _ _ ((hMemFst _).mp hi_fst) ((hMemFst _).mp hj_fst) hEq
          exact ih j' (by omega) (by omega) hPrevEq
    have hExExit : ∃ k : ℕ, next^[k] u_start ∉ S_fst := by
      by_contra hAllIn
      have hAllIn' : ∀ k : ℕ, next^[k] u_start ∈ S_fst := fun k =>
        Decidable.byContradiction (fun hk => hAllIn ⟨k, hk⟩)
      set L_all := (List.range (d + 1)).map (fun q => next^[q] u_start)
      have hLNodup : L_all.Nodup := by
        refine List.Nodup.map_on ?_ List.nodup_range
        intro a ha b hb hEq
        have ha_le : a ≤ d := by have := List.mem_range.mp ha; omega
        have hb_le : b ≤ d := by have := List.mem_range.mp hb; omega
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · exact absurd hEq (hNoRepeat d (fun r _ => hAllIn' r) a b hlt hb_le)
        · rfl
        · exact absurd hEq.symm (hNoRepeat d (fun r _ => hAllIn' r) b a hgt ha_le)
      have hSubFst : L_all.toFinset ⊆ S_fst := by
        intro x hx
        rcases List.mem_map.mp (List.mem_toFinset.mp hx) with ⟨q, _, rfl⟩
        exact hAllIn' q
      have hCardLe := Finset.card_le_card hSubFst
      rw [List.toFinset_card_of_nodup hLNodup, List.length_map, List.length_range, hCardFst] at hCardLe
      omega
    set k₀ := Nat.find hExExit
    have hk₀_not_fst : next^[k₀] u_start ∉ S_fst := Nat.find_spec hExExit
    have hk₀_in_lt : ∀ r < k₀, next^[r] u_start ∈ S_fst := fun r hr =>
      Decidable.byContradiction (fun h => Nat.find_min hExExit hr h)
    have hk₀_pos : 1 ≤ k₀ := by
      by_contra h0
      have hz : k₀ = 0 := by omega
      exact hk₀_not_fst (hz ▸ hu_start_fst)
    have hk₀_snd : next^[k₀] u_start ∈ S_snd := by
      have hprev_fst : next^[k₀ - 1] u_start ∈ S_fst := hk₀_in_lt (k₀ - 1) (by omega)
      rw [show k₀ = (k₀ - 1) + 1 by omega, Function.iterate_succ_apply']
      exact (hMemSnd _).mpr (hNextOnFst v _ ((hMemFst _).mp hprev_fst)).2
    have hk₀_end : next^[k₀] u_start = u_end := hSndDiff _ hk₀_snd hk₀_not_fst
    set us_k := (List.range (k₀ + 1)).map (fun q => next^[q] u_start)
    have hus_k_nodup : us_k.Nodup := by
      refine List.Nodup.map_on ?_ List.nodup_range
      intro a ha b hb hEq
      have ha_le : a ≤ k₀ := by have := List.mem_range.mp ha; omega
      have hb_le : b ≤ k₀ := by have := List.mem_range.mp hb; omega
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact absurd hEq (hNoRepeat k₀ hk₀_in_lt a b hlt hb_le)
      · rfl
      · exact absurd hEq.symm (hNoRepeat k₀ hk₀_in_lt b a hgt ha_le)
    set O := us_k.toFinset
    have hu_start_O : u_start ∈ O :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩)
    have hO_sub : O ⊆ S_fst ∪ S_snd := by
      intro x hx
      rcases List.mem_map.mp (List.mem_toFinset.mp hx) with ⟨q, hq, rfl⟩
      have hq_le : q ≤ k₀ := by have := List.mem_range.mp hq; omega
      rcases lt_or_eq_of_le hq_le with hlt | rfl
      · exact Finset.mem_union_left _ (hk₀_in_lt q hlt)
      · exact Finset.mem_union_right _ hk₀_snd
    have hO_inv : ∀ p ∈ A_v, p.1 ∈ O ↔ p.2 ∈ O := by
      intro p hp
      have hp1_fst : p.1 ∈ S_fst := List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
      have hp2_snd : p.2 ∈ S_snd := List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
      have hp2_eq : p.2 = next p.1 := (hUniqueNext v p.1 p.2 hp).symm
      constructor
      · intro hp1_O
        rcases List.mem_map.mp (List.mem_toFinset.mp hp1_O) with ⟨q, hq, hq_eq⟩
        have hq_lt : q < k₀ := by
          have hq_le : q ≤ k₀ := by have := List.mem_range.mp hq; omega
          rcases lt_or_eq_of_le hq_le with hlt | rfl
          · exact hlt
          · exact absurd (hq_eq ▸ hp1_fst) hk₀_not_fst
        rw [hp2_eq, ← hq_eq, (Function.iterate_succ_apply' next q u_start).symm]
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨q + 1, List.mem_range.mpr (by omega), rfl⟩)
      · intro hp2_O
        rcases List.mem_map.mp (List.mem_toFinset.mp hp2_O) with ⟨r, hr, hr_eq⟩
        have hr_le : r ≤ k₀ := by have := List.mem_range.mp hr; omega
        have hr_pos : 1 ≤ r := by
          by_contra hr0
          have hz : r = 0 := by omega
          rw [hz, Function.iterate_zero_apply] at hr_eq
          exact hu_start_not_snd (hr_eq ▸ hp2_snd)
        have hr1_lt : r - 1 < k₀ := by omega
        have hnext_r1 : next (next^[r - 1] u_start) = p.2 := by
          have hr_succ : (r - 1).succ = r := by omega
          rw [(Function.iterate_succ_apply' next (r - 1) u_start).symm, hr_succ]
          exact hr_eq
        have hp1_eq : p.1 = next^[r - 1] u_start :=
          hNextInj v p.1 (next^[r - 1] u_start) ((hMemFst _).mp hp1_fst)
            ((hMemFst _).mp (hk₀_in_lt _ hr1_lt)) (hp2_eq.symm.trans hnext_r1.symm)
        rw [hp1_eq]
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨r - 1, List.mem_range.mpr (by omega), rfl⟩)
    have hUnion_sub_O : S_fst ∪ S_snd ⊆ O :=
      hConnClosed v u_start O hu_start_O (Finset.mem_union_left _ hu_start_fst) hO_inv
    have hO_eq_Union : O = S_fst ∪ S_snd := Finset.Subset.antisymm hO_sub hUnion_sub_O
    have hk₀_eq_d : k₀ = d := by
      have hc := congrArg Finset.card hO_eq_Union
      rw [List.toFinset_card_of_nodup hus_k_nodup, List.length_map, List.length_range, hCardUnion] at hc
      omega
    set us := cut2easLinkWalk tris_sd v (d + 1) u_start
    have hus_eq : us = us_k := by
      dsimp only [us, us_k]
      rw [hWalkIter, hk₀_eq_d]
    have hus_len : us.length = d + 1 := by
      rw [hus_eq, List.length_map, List.length_range, hk₀_eq_d]
    have hus_nodup : us.Nodup := hus_eq ▸ hus_k_nodup
    have hv_not_us : v ∉ us := by
      intro hv_in
      have hv_U : v ∈ S_fst ∪ S_snd := hO_sub (List.mem_toFinset.mpr (hus_eq ▸ hv_in))
      rcases Finset.mem_union.mp hv_U with hvf | hvs
      · rcases List.mem_map.mp (List.mem_toFinset.mp hvf) with ⟨p, hp, hpeq⟩
        exact (hArrowTri v p.1 p.2 hp).1 hpeq.symm
      · rcases List.mem_map.mp (List.mem_toFinset.mp hvs) with ⟨p, hp, hpeq⟩
        exact (hArrowTri v p.1 p.2 hp).2.2.1 hpeq
    have hus_get : ∀ (q : ℕ) (hq : q < us.length), us[q]'hq = next^[q] u_start := by
      intro q hq
      have hqk : q < us_k.length := hus_eq ▸ hq
      have heq : us[q]'hq = us_k[q]'hqk := by simp only [hus_eq]
      rw [heq, List.getElem_map, List.getElem_range]
    have hus0 : ∀ h0 : 0 < us.length, us[0]'h0 = u_start := fun h0 => by
      rw [hus_get 0 h0, Function.iterate_zero_apply]
    have husd : ∀ hd : d < us.length, us[d]'hd = u_end := fun hd => by
      rw [hus_get d hd, ← hk₀_eq_d, hk₀_end]
    set P_pairs := (List.finRange (us.length - 1)).map fun i =>
      (us[i.val]'(by have := i.isLt; omega), us[i.val + 1]'(by have := i.isLt; omega))
    have hPPairsNodup : P_pairs.Nodup := by
      refine List.Nodup.map_on ?_ (List.nodup_finRange _)
      intro i₁ _ i₂ _ hEq
      exact Fin.ext ((List.Nodup.getElem_inj_iff hus_nodup).mp (congrArg Prod.fst hEq))
    have hPPairsSub : ∀ p ∈ P_pairs, p ∈ A_v := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
      have hi_lt_d : i.val < d := by have := i.isLt; omega
      rw [hus_get i.val _, hus_get (i.val + 1) _, Function.iterate_succ_apply']
      exact (hNextOnFst v _ ((hMemFst _).mp (hk₀_in_lt i.val (hk₀_eq_d.symm ▸ hi_lt_d)))).1
    have hANodup : A_v.Nodup := List.Nodup.of_map Prod.fst (hFstSpec v).1
    have hPPairsLen : P_pairs.length = A_v.length := by
      simp [P_pairs, hus_len, d]
    exact ⟨hus_len, hus_nodup, hv_not_us, hd_pos, hus0, husd,
      hPermOfSubLen hPPairsNodup hANodup hPPairsLen hPPairsSub⟩

  
  have hCycleDirMem : ∀ (C : List (Fin N_sd)), 3 ≤ C.length → C.Nodup →
      ∀ (k : ℕ) (hk : k < C.length) (u : Fin N_sd),
        ((C[k]'hk, u) ∈ cut2eCycleDirEdges C ↔
          u = C[(k + 1) % C.length]'(Nat.mod_lt _ (by omega))) ∧
        ((u, C[k]'hk) ∈ cut2eCycleDirEdges C ↔
          u = C[(k + C.length - 1) % C.length]'(Nat.mod_lt _ (by omega))) := by
    intro C hC3 hCNodup k hk u
    have hCpos : 0 < C.length := by omega
    constructor
    · unfold cut2eCycleDirEdges
      simp only [List.mem_map, List.mem_finRange, true_and]
      constructor
      · rintro ⟨i, hi_eq⟩
        have hik : i.val = k := (List.Nodup.getElem_inj_iff hCNodup).mp (congrArg Prod.fst hi_eq)
        have hu_eq : C[(i.val + 1) % C.length]'(Nat.mod_lt _ hCpos) = u := congrArg Prod.snd hi_eq
        rw [← hu_eq]; simp only [hik]
      · rintro rfl
        exact ⟨⟨k, hk⟩, rfl⟩
    · unfold cut2eCycleDirEdges
      simp only [List.mem_map, List.mem_finRange, true_and]
      constructor
      · rintro ⟨i, hi_eq⟩
        have hik : (i.val + 1) % C.length = k :=
          (List.Nodup.getElem_inj_iff hCNodup).mp (congrArg Prod.snd hi_eq)
        have hi_prev : i.val = (k + C.length - 1) % C.length := by
          by_cases hi1 : i.val + 1 < C.length
          · rw [Nat.mod_eq_of_lt hi1] at hik
            have h1 : k + C.length - 1 = i.val + C.length := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
          · have hi_end : i.val + 1 = C.length := by have := i.isLt; omega
            rw [hi_end, Nat.mod_self] at hik
            have h1 : k + C.length - 1 = i.val := by omega
            rw [h1, Nat.mod_eq_of_lt i.isLt]
        have hu_eq : C[i.val]'i.isLt = u := congrArg Prod.fst hi_eq
        rw [← hu_eq]; simp only [hi_prev]
      · rintro rfl
        let i₀ : ℕ := (k + C.length - 1) % C.length
        have hi₀_lt : i₀ < C.length := Nat.mod_lt _ hCpos
        refine ⟨⟨i₀, hi₀_lt⟩, Prod.ext rfl ?_⟩
        have hmod : (i₀ + 1) % C.length = k := by
          dsimp only [i₀]
          rw [Nat.mod_add_mod, show k + C.length - 1 + 1 = k + C.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hk]
        simp only [hmod]

  have hEastWalk : ∀ (j : ℕ) (hj : j < L_p) (v u_start u_end : Fin N_sd),
      v = cyc_p_sd[j]'hj →
      u_start = cyc_p_sd[(j + 1) % L_p]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hj)) →
      u_end = cyc_p_sd[(j + L_p - 1) % L_p]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hj)) →
      let d := (combLinkArrows tris_sd v).length
      let us := cut2easLinkWalk tris_sd v (d + 1) u_start
      us.length = d + 1 ∧ us.Nodup ∧ v ∉ us ∧ 1 ≤ d ∧
      (∀ h0 : 0 < us.length, us[0]'h0 = u_start) ∧
      (∀ hd : d < us.length, us[d]'hd = u_end) ∧
      (combLinkArrows tris_sd v).Perm ((List.finRange (us.length - 1)).map fun i =>
        (us[i.val]'(by have := i.isLt; omega),
         us[i.val + 1]'(by have := i.isLt; omega))) := by
    intro j hj v u_start u_end hv hust huen
    subst hv hust huen
    have hv_not_m : cyc_p_sd[j]'hj ∉ cyc_m_sd := fun hm => hDisjMP _ hm (List.getElem_mem hj)
    have hNotSwapM : ∀ e : Fin N_sd × Fin N_sd, (e.1 = cyc_p_sd[j]'hj ∨ e.2 = cyc_p_sd[j]'hj) →
        e ∉ (cut2eCycleDirEdges cyc_m_sd).map Prod.swap := by
      intro e he hm
      rcases List.mem_map.mp hm with ⟨⟨a, b⟩, hp, rfl⟩
      unfold cut2eCycleDirEdges at hp
      rcases List.mem_map.mp hp with ⟨i, _, hi_eq⟩
      rcases Prod.mk.inj hi_eq with ⟨ha, hb⟩
      rcases he with h1 | h2
      · dsimp only [Prod.swap] at h1
        exact hv_not_m (h1 ▸ hb ▸ List.getElem_mem _)
      · dsimp only [Prod.swap] at h2
        exact hv_not_m (h2 ▸ ha ▸ List.getElem_mem i.isLt)
    have hBdryFwd : ∀ u : Fin N_sd,
        (cyc_p_sd[j]'hj, u) ∈
          cut2eCycleDirEdges cyc_p_sd ++ (cut2eCycleDirEdges cyc_m_sd).map Prod.swap ↔
          u = cyc_p_sd[(j + 1) % L_p]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hj)) := by
      intro u
      rw [List.mem_append]
      exact ⟨fun h => (hCycleDirMem cyc_p_sd hLp3 hNodupP j hj u).1.mp
        (h.resolve_right (hNotSwapM _ (Or.inl rfl))),
        fun h => Or.inl ((hCycleDirMem cyc_p_sd hLp3 hNodupP j hj u).1.mpr h)⟩
    have hBdryBwd : ∀ u : Fin N_sd,
        (u, cyc_p_sd[j]'hj) ∈
          cut2eCycleDirEdges cyc_p_sd ++ (cut2eCycleDirEdges cyc_m_sd).map Prod.swap ↔
          u = cyc_p_sd[(j + L_p - 1) % L_p]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hj)) := by
      intro u
      rw [List.mem_append]
      exact ⟨fun h => (hCycleDirMem cyc_p_sd hLp3 hNodupP j hj u).2.mp
        (h.resolve_right (hNotSwapM _ (Or.inr rfl))),
        fun h => Or.inl ((hCycleDirMem cyc_p_sd hLp3 hNodupP j hj u).2.mpr h)⟩
    have hStartB := hBdryIn _ ((hBdryFwd _).mpr rfl)
    have hEndB := hBdryIn _ ((hBdryBwd _).mpr rfl)
    refine hBdryPathGen _ _ _ hStartB.1 hStartB.2 hEndB.1 hEndB.2 ?_
    intro u hne huv
    exact (hSymmIff _ huv).mpr (fun hb => hne ((hBdryBwd u).mp hb))

  have hWestWalk : ∀ (s : ℕ) (hs : s < L_m) (v u_start u_end : Fin N_sd),
      v = cyc_m_sd[s]'hs →
      u_start = cyc_m_sd[(s + L_m - 1) % L_m]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hs)) →
      u_end = cyc_m_sd[(s + 1) % L_m]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hs)) →
      let d := (combLinkArrows tris_sd v).length
      let us := cut2easLinkWalk tris_sd v (d + 1) u_start
      us.length = d + 1 ∧ us.Nodup ∧ v ∉ us ∧ 1 ≤ d ∧
      (∀ h0 : 0 < us.length, us[0]'h0 = u_start) ∧
      (∀ hd : d < us.length, us[d]'hd = u_end) ∧
      (combLinkArrows tris_sd v).Perm ((List.finRange (us.length - 1)).map fun i =>
        (us[i.val]'(by have := i.isLt; omega),
         us[i.val + 1]'(by have := i.isLt; omega))) := by
    intro s hs v u_start u_end hv hust huen
    subst hv hust huen
    have hv_not_p : cyc_m_sd[s]'hs ∉ cyc_p_sd := hDisjMP _ (List.getElem_mem hs)
    have hNotP : ∀ e : Fin N_sd × Fin N_sd, (e.1 = cyc_m_sd[s]'hs ∨ e.2 = cyc_m_sd[s]'hs) →
        e ∉ cut2eCycleDirEdges cyc_p_sd := by
      intro e he hp
      unfold cut2eCycleDirEdges at hp
      rcases List.mem_map.mp hp with ⟨i, _, hi_eq⟩
      rcases he with h1 | h2
      · exact hv_not_p (h1 ▸ (congrArg Prod.fst hi_eq) ▸ List.getElem_mem i.isLt)
      · exact hv_not_p (h2 ▸ (congrArg Prod.snd hi_eq) ▸ List.getElem_mem _)
    have hSwapMem : ∀ a b : Fin N_sd,
        (a, b) ∈ (cut2eCycleDirEdges cyc_m_sd).map Prod.swap ↔
          (b, a) ∈ cut2eCycleDirEdges cyc_m_sd := by
      intro a b
      simp only [List.mem_map]
      exact ⟨fun ⟨⟨x, y⟩, hxy, heq⟩ => by cases heq; exact hxy,
        fun hba => ⟨(b, a), hba, rfl⟩⟩
    have hBdryFwd : ∀ u : Fin N_sd,
        (cyc_m_sd[s]'hs, u) ∈
          cut2eCycleDirEdges cyc_p_sd ++ (cut2eCycleDirEdges cyc_m_sd).map Prod.swap ↔
          u = cyc_m_sd[(s + L_m - 1) % L_m]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hs)) := by
      intro u
      rw [List.mem_append, hSwapMem]
      exact ⟨fun h => (hCycleDirMem cyc_m_sd hLm3 hNodupM s hs u).2.mp
        (h.resolve_left (hNotP _ (Or.inl rfl))),
        fun h => Or.inr ((hCycleDirMem cyc_m_sd hLm3 hNodupM s hs u).2.mpr h)⟩
    have hBdryBwd : ∀ u : Fin N_sd,
        (u, cyc_m_sd[s]'hs) ∈
          cut2eCycleDirEdges cyc_p_sd ++ (cut2eCycleDirEdges cyc_m_sd).map Prod.swap ↔
          u = cyc_m_sd[(s + 1) % L_m]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hs)) := by
      intro u
      rw [List.mem_append, hSwapMem]
      exact ⟨fun h => (hCycleDirMem cyc_m_sd hLm3 hNodupM s hs u).1.mp
        (h.resolve_left (hNotP _ (Or.inr rfl))),
        fun h => Or.inr ((hCycleDirMem cyc_m_sd hLm3 hNodupM s hs u).1.mpr h)⟩
    have hStartB := hBdryIn _ ((hBdryFwd _).mpr rfl)
    have hEndB := hBdryIn _ ((hBdryBwd _).mpr rfl)
    refine hBdryPathGen _ _ _ hStartB.1 hStartB.2 hEndB.1 hEndB.2 ?_
    intro u hne huv
    exact (hSymmIff _ huv).mpr (fun hb => hne ((hBdryBwd u).mp hb))

  
  have hOffLink : ∀ u : Fin N_sd, u ∉ cyc_m_sd → u ∉ cyc_p_sd → u ∉ γ_seam →
      ∃ us : List (Fin N_sd),
        us.Nodup ∧ u ∉ us ∧ 3 ≤ us.length ∧
        (combLinkArrows tris_sd u).Perm ((List.finRange us.length).map fun i =>
          (us[i.val]'i.isLt,
           us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) := by
    intro u hum hup _hug
    obtain ⟨⟨u₀, hu₀⟩, hSpec⟩ := hIntWalk u hum hup
    obtain ⟨hus_len, hus_nodup, hu_not, hd3, _, hPerm⟩ := hSpec u₀ hu₀
    have hus3 : 3 ≤ (cut2easLinkWalk tris_sd u (combLinkArrows tris_sd u).length u₀).length := by
      omega
    exact ⟨_, hus_nodup, hu_not, hus3, hPerm⟩

  let W : Fin N_sd → Prop := fun z => z ∈ cyc_m_sd ∨ z ∈ cyc_p_sd ∨ z ∈ γ_seam

  have hPairEq : ∀ {a b c d : Fin N_sd},
      ({a, b} : Finset (Fin N_sd)) = {c, d} → a ≠ b →
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
    intro a b c d hEq hne
    have ha : a ∈ ({c, d} : Finset (Fin N_sd)) := hEq ▸ by simp
    have hb : b ∈ ({c, d} : Finset (Fin N_sd)) := hEq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl
    · rcases hb with rfl | rfl
      · exact absurd rfl hne
      · exact Or.inl ⟨rfl, rfl⟩
    · rcases hb with rfl | rfl
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl hne

  have hNoAdjW : ∀ v x y : Fin N_sd,
      (x, y) ∈ combLinkArrows tris_sd v → W v → W x → W y → False := by
    intro v x y harr hvW hxW hyW
    obtain ⟨_, _, _, t, ht, hTriEq⟩ := hArrowTri v x y harr
    obtain ⟨z, hz_mem, hznm, hznp, hzng⟩ := hOffCut t ht
    have hz_notW : ¬ W z := fun hz => by
      rcases hz with hm | hp | hg
      · exact hznm hm
      · exact hznp hp
      · exact hzng hg
    rw [← hTriEq] at hz_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mem
    rcases hz_mem with rfl | rfl | rfl
    · exact hz_notW hvW
    · exact hz_notW hxW
    · exact hz_notW hyW

  have hCycleChord : ∀ (C : List (Fin N_sd)), 3 ≤ C.length → C.Nodup →
      ∀ (k : ℕ) (hk : k < C.length) (u : Fin N_sd),
        C[k]'hk ≠ u →
        (∃ d ∈ cut2eCycleDirEdges C, ({C[k]'hk, u} : Finset (Fin N_sd)) = {d.1, d.2}) →
        u = C[(k + 1) % C.length]'(Nat.mod_lt _ (by omega)) ∨
        u = C[(k + C.length - 1) % C.length]'(Nat.mod_lt _ (by omega)) := by
    intro C hC3 hCNodup k hk u hne ⟨d, hd_mem, hEq⟩
    unfold cut2eCycleDirEdges at hd_mem
    rcases List.mem_map.mp hd_mem with ⟨i, _, rfl⟩
    rcases hPairEq hEq hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hki : k = i.val := (List.Nodup.getElem_inj_iff hCNodup).mp h1
      left
      rw [h2]; simp only [hki]
    · have hki : k = (i.val + 1) % C.length := (List.Nodup.getElem_inj_iff hCNodup).mp h1
      have hi_eq : i.val = (k + C.length - 1) % C.length := by
        by_cases hi1 : i.val + 1 < C.length
        · rw [Nat.mod_eq_of_lt hi1] at hki
          have ha : k + C.length - 1 = i.val + C.length := by omega
          rw [ha, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        · have hi_end : i.val + 1 = C.length := by have := i.isLt; omega
          rw [hi_end, Nat.mod_self] at hki
          have ha : k + C.length - 1 = i.val := by omega
          rw [ha, Nat.mod_eq_of_lt i.isLt]
      right
      rw [h2]; simp only [hi_eq]

  have hSeamChord : ∀ (k : ℕ) (hk : k < γ_seam.length) (u : Fin N_sd),
      γ_seam[k]'hk ≠ u →
      (∃ (r : ℕ) (hr : r + 1 < γ_seam.length),
        ({γ_seam[k]'hk, u} : Finset (Fin N_sd)) =
          {γ_seam[r]'(Nat.lt_of_succ_lt hr), γ_seam[r + 1]'hr}) →
      (∃ hk1 : k + 1 < γ_seam.length, u = γ_seam[k + 1]'hk1) ∨
      (0 < k ∧ u = γ_seam[k - 1]'(by omega)) := by
    intro k hk u hne ⟨r, hr, hEq⟩
    rcases hPairEq hEq hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hkr : k = r := (List.Nodup.getElem_inj_iff hGNodup).mp h1
      left
      refine ⟨hkr ▸ hr, ?_⟩
      rw [h2]; simp only [hkr]
    · have hkr : k = r + 1 := (List.Nodup.getElem_inj_iff hGNodup).mp h1
      right
      refine ⟨by omega, ?_⟩
      have hsub : k - 1 = r := by omega
      rw [h2]; simp only [hsub]

  have hBdryPNotSeam : ∀ (j : ℕ) (hj : j < L_p), 0 < j → cyc_p_sd[j]'hj ∉ γ_seam := by
    intro j hj hj_pos hmem
    rcases List.mem_iff_getElem.mp hmem with ⟨r, hr_lt, hr_eq⟩
    by_cases hr0 : r = 0
    · have hg0 : γ_seam[r]'hr_lt = cyc_m_sd[0]'(by omega) := by
        simpa only [hr0] using hG0 (by omega) (by omega)
      exact hDisjMP (cyc_p_sd[j]'hj)
        ((hr_eq.symm.trans hg0) ▸ List.getElem_mem (by omega)) (List.getElem_mem hj)
    · by_cases hrM : r = M
      · have hgM : γ_seam[r]'hr_lt = cyc_p_sd[0]'(by omega) := by
          simpa only [hrM, M] using hGM (by omega) (by omega)
        have hj0 : j = 0 := (List.Nodup.getElem_inj_iff hNodupP).mp (hr_eq.symm.trans hgM)
        omega
      · have hr1 : r + 1 < γ_seam.length := by omega
        exact ((hGEdges r hr1).1 (by omega)).2 (hr_eq ▸ List.getElem_mem hj)

  have hBdryMNotSeam : ∀ (s : ℕ) (hs : s < L_m), 0 < s → cyc_m_sd[s]'hs ∉ γ_seam := by
    intro s hs hs_pos hmem
    rcases List.mem_iff_getElem.mp hmem with ⟨r, hr_lt, hr_eq⟩
    by_cases hr0 : r = 0
    · have hg0 : γ_seam[r]'hr_lt = cyc_m_sd[0]'(by omega) := by
        simpa only [hr0] using hG0 (by omega) (by omega)
      have hs0 : s = 0 := (List.Nodup.getElem_inj_iff hNodupM).mp (hr_eq.symm.trans hg0)
      omega
    · by_cases hrM : r = M
      · have hgM : γ_seam[r]'hr_lt = cyc_p_sd[0]'(by omega) := by
          simpa only [hrM, M] using hGM (by omega) (by omega)
        exact hDisjMP (cyc_m_sd[s]'hs) (List.getElem_mem hs)
          ((hr_eq.symm.trans hgM) ▸ List.getElem_mem (by omega))
      · have hr1 : r + 1 < γ_seam.length := by omega
        exact ((hGEdges r hr1).1 (by omega)).1 (hr_eq ▸ List.getElem_mem hs)

  
  have hV0 : ∀ (hG : 5 ≤ γ_seam.length) (hM : 3 ≤ L_m) (hP : 3 ≤ L_p),
      let v₀ := γ_seam[0]'(by omega)
      let d := (combLinkArrows tris_sd v₀).length
      let us := cut2easLinkWalk tris_sd v₀ (d + 1) (cyc_m_sd[L_m - 1]'(by omega))
      let i_seam := List.idxOf (γ_seam[1]'(by omega)) us
      us.length = d + 1 ∧ us.Nodup ∧ v₀ ∉ us ∧
      2 ≤ i_seam ∧ i_seam + 2 ≤ d ∧
      (∀ h0 : 0 < us.length, us[0]'h0 = cyc_m_sd[L_m - 1]'(by omega)) ∧
      (∀ hs : i_seam < us.length, us[i_seam]'hs = γ_seam[1]'(by omega)) ∧
      (∀ hd : d < us.length, us[d]'hd = cyc_m_sd[1]'(by omega)) ∧
      (combLinkArrows tris_sd v₀).Perm ((List.finRange (us.length - 1)).map fun i =>
        (us[i.val]'(by have := i.isLt; omega),
         us[i.val + 1]'(by have := i.isLt; omega))) ∧
      (∀ q : Fin us.length,
        (us[q.val]'q.isLt ∈ cyc_m_sd ∨ us[q.val]'q.isLt ∈ cyc_p_sd ∨ us[q.val]'q.isLt ∈ γ_seam) ↔
          (q.val = 0 ∨ q.val = i_seam ∨ q.val = d)) := by
    intro hG hM hP v₀ d us i_seam
    have hv0_eq : cyc_m_sd[0]'(by omega) = v₀ := (hG0 (by omega) (by omega)).symm
    have hStartEq : cyc_m_sd[(0 + L_m - 1) % L_m]'(Nat.mod_lt _ (by omega)) =
        cyc_m_sd[L_m - 1]'(by omega) := by
      have hlt : L_m - 1 < L_m := by omega
      have hm : (0 + L_m - 1) % L_m = L_m - 1 := by
        rw [show 0 + L_m - 1 = L_m - 1 by omega]
        exact Nat.mod_eq_of_lt hlt
      simp only [hm]
    have hEndEq : cyc_m_sd[(0 + 1) % L_m]'(Nat.mod_lt _ (by omega)) =
        cyc_m_sd[1]'(by omega) := by
      have hlt : 1 < L_m := by omega
      have hm : (0 + 1) % L_m = 1 := by
        rw [Nat.zero_add]
        exact Nat.mod_eq_of_lt hlt
      simp only [hm]
    have hW0 := hWestWalk 0 (by omega) v₀ (cyc_m_sd[L_m - 1]'(by omega))
      (cyc_m_sd[1]'(by omega)) hv0_eq.symm hStartEq.symm hEndEq.symm
    obtain ⟨hus_len, hus_nodup, hv0_not, hd1, hus0, husd, hPerm⟩ := hW0
    have hus_len' : us.length = d + 1 := hus_len
    have hd1' : 1 ≤ d := hd1
    set g1 := γ_seam[1]'(by omega)
    have hEdgeG1 : (v₀, g1) ∈ combDirEdges tris_sd := (hGEdges 0 (by omega)).2.1
    have hArrG1 := (hNextOnFst v₀ g1 hEdgeG1).1
    rcases List.mem_map.mp (hPerm.mem_iff.mp hArrG1) with ⟨i₀, _, hi₀_eq⟩
    have hi₀_lt : i₀.val < us.length - 1 := i₀.isLt
    have hi₀_lt_d : i₀.val < d := by omega
    have hg1_eq : us[i₀.val]'(by omega) = g1 := congrArg Prod.fst hi₀_eq
    have hi_seam_eq : i_seam = i₀.val := by
      change List.idxOf g1 us = i₀.val
      rw [← hg1_eq]
      exact List.Nodup.idxOf_getElem hus_nodup i₀.val (by omega)
    have hi_seam_lt_d : i_seam < d := hi_seam_eq ▸ hi₀_lt_d
    have hus_seam : ∀ hs : i_seam < us.length, us[i_seam]'hs = g1 := fun hs => by
      simpa only [hi_seam_eq] using hg1_eq
    have hg1_not_m : g1 ∉ cyc_m_sd := ((hGEdges 1 (by omega)).1 (by omega)).1
    have hi_seam_ne0 : i_seam ≠ 0 := by
      intro hz
      have h0_eq : us[0]'(by omega) = g1 := by simpa only [hz] using hus_seam (by omega)
      exact hg1_not_m ((h0_eq.symm.trans (hus0 (by omega))) ▸ List.getElem_mem (by omega))
    have hv0_W : W v₀ := Or.inr (Or.inr (List.getElem_mem (by omega)))
    have h0_W : W (us[0]'(by omega)) := by
      rw [hus0 (by omega)]; exact Or.inl (List.getElem_mem (by omega))
    have hs_W : W (us[i_seam]'(by omega)) := by
      rw [hus_seam (by omega)]; exact Or.inr (Or.inr (List.getElem_mem (by omega)))
    have hd_W : W (us[d]'(by omega)) := by
      rw [husd (by omega)]; exact Or.inl (List.getElem_mem (by omega))
    have hi_seam_ne1 : i_seam ≠ 1 := by
      intro heq1
      have harr : (us[0]'(by omega), us[1]'(by omega)) ∈ combLinkArrows tris_sd v₀ :=
        hPerm.mem_iff.mpr (List.mem_map.mpr ⟨⟨0, by omega⟩, List.mem_finRange _, rfl⟩)
      exact hNoAdjW v₀ _ _ harr hv0_W h0_W (by simpa only [heq1] using hs_W)
    have hi_seam_ne_d1 : i_seam + 1 ≠ d := by
      intro heqd
      have harr : (us[i_seam]'(by omega), us[i_seam + 1]'(by omega)) ∈ combLinkArrows tris_sd v₀ :=
        hPerm.mem_iff.mpr (List.mem_map.mpr ⟨⟨i_seam, by omega⟩, List.mem_finRange _, rfl⟩)
      exact hNoAdjW v₀ _ _ harr hv0_W hs_W (by simpa only [heqd] using hd_W)
    refine ⟨hus_len, hus_nodup, hv0_not, by omega, by omega, hus0, hus_seam, husd, hPerm, ?_⟩
    intro q
    constructor
    · intro hqW
      by_cases hqd : q.val = d
      · exact Or.inr (Or.inr hqd)
      · have hq_lt_u : q.val < us.length := q.isLt
        have hq_lt_d : q.val < d := by omega
        have harr : (us[q.val]'q.isLt, us[q.val + 1]'(by omega)) ∈ combLinkArrows tris_sd v₀ :=
          hPerm.mem_iff.mpr (List.mem_map.mpr ⟨⟨q.val, by omega⟩, List.mem_finRange _, rfl⟩)
        have hedge : (v₀, us[q.val]'q.isLt) ∈ combDirEdges tris_sd :=
          (hFstSpec v₀).2 _ |>.mp (List.mem_map.mpr ⟨_, harr, rfl⟩)
        have hne : v₀ ≠ us[q.val]'q.isLt := (hArrowTri v₀ _ _ harr).1
        rcases hChordless v₀ (us[q.val]'q.isLt) hedge hv0_W hqW with hcm | hcp | hcg
        · have hcm' : ∃ d_e ∈ cut2eCycleDirEdges cyc_m_sd,
              ({cyc_m_sd[0]'(by omega), us[q.val]'q.isLt} : Finset (Fin N_sd)) = {d_e.1, d_e.2} := by
            rw [hv0_eq]; exact hcm
          rcases hCycleChord cyc_m_sd hM hNodupM 0 (by omega) (us[q.val]'q.isLt)
            (hv0_eq.symm ▸ hne) hcm' with hu1 | huL
          · rw [hEndEq, ← husd (by omega)] at hu1
            exact Or.inr (Or.inr ((List.Nodup.getElem_inj_iff hus_nodup).mp hu1))
          · rw [hStartEq, ← hus0 (by omega)] at huL
            exact Or.inl ((List.Nodup.getElem_inj_iff hus_nodup).mp huL)
        · exfalso
          rcases hcp with ⟨d_e, hd_e, hEq⟩
          unfold cut2eCycleDirEdges at hd_e
          rcases List.mem_map.mp hd_e with ⟨i, _, rfl⟩
          have hv0_in : v₀ ∈ ({cyc_p_sd[i.val]'i.isLt,
              cyc_p_sd[(i.val + 1) % L_p]'(Nat.mod_lt _ (by omega))} : Finset (Fin N_sd)) :=
            hEq ▸ by simp
          have hv0_p : v₀ ∈ cyc_p_sd := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv0_in
            rcases hv0_in with hveq | hveq
            · rw [hveq]; exact List.getElem_mem _
            · rw [hveq]; exact List.getElem_mem _
          exact hDisjMP v₀ (hv0_eq ▸ List.getElem_mem (by omega)) hv0_p
        · rcases hSeamChord 0 (by omega) (us[q.val]'q.isLt) hne hcg with ⟨_, hu1⟩ | ⟨h0pos, _⟩
          · have hu1' : us[q.val]'q.isLt = us[i_seam]'(by omega) :=
              hu1.trans (hus_seam (by omega)).symm
            exact Or.inr (Or.inl ((List.Nodup.getElem_inj_iff hus_nodup).mp hu1'))
          · omega
    · rintro (hq0 | hqs | hqd)
      · simp only [hq0]; exact h0_W
      · simp only [hqs]; exact hs_W
      · simp only [hqd]; exact hd_W

  
  have hVM : ∀ (hG : 5 ≤ γ_seam.length) (hM : 3 ≤ L_m) (hP : 3 ≤ L_p),
      let v_M := γ_seam[M]'(by omega)
      let d := (combLinkArrows tris_sd v_M).length
      let us := cut2easLinkWalk tris_sd v_M (d + 1) (cyc_p_sd[1]'(by omega))
      let i_seam := List.idxOf (γ_seam[M - 1]'(by omega)) us
      us.length = d + 1 ∧ us.Nodup ∧ v_M ∉ us ∧
      2 ≤ i_seam ∧ i_seam + 2 ≤ d ∧
      (∀ h0 : 0 < us.length, us[0]'h0 = cyc_p_sd[1]'(by omega)) ∧
      (∀ hs : i_seam < us.length, us[i_seam]'hs = γ_seam[M - 1]'(by omega)) ∧
      (∀ hd : d < us.length, us[d]'hd = cyc_p_sd[L_p - 1]'(by omega)) ∧
      (combLinkArrows tris_sd v_M).Perm ((List.finRange (us.length - 1)).map fun i =>
        (us[i.val]'(by have := i.isLt; omega),
         us[i.val + 1]'(by have := i.isLt; omega))) ∧
      (∀ q : Fin us.length,
        (us[q.val]'q.isLt ∈ cyc_m_sd ∨ us[q.val]'q.isLt ∈ cyc_p_sd ∨ us[q.val]'q.isLt ∈ γ_seam) ↔
          (q.val = 0 ∨ q.val = i_seam ∨ q.val = d)) := by
    intro hG hM hP v_M d us i_seam
    have hvM_eq : cyc_p_sd[0]'(by omega) = v_M := (hGM (by omega) (by omega)).symm
    have hStartEq : cyc_p_sd[(0 + 1) % L_p]'(Nat.mod_lt _ (by omega)) =
        cyc_p_sd[1]'(by omega) := by
      have hlt : 1 < L_p := by omega
      have hm : (0 + 1) % L_p = 1 := by
        rw [Nat.zero_add]
        exact Nat.mod_eq_of_lt hlt
      simp only [hm]
    have hEndEq : cyc_p_sd[(0 + L_p - 1) % L_p]'(Nat.mod_lt _ (by omega)) =
        cyc_p_sd[L_p - 1]'(by omega) := by
      have hlt : L_p - 1 < L_p := by omega
      have hm : (0 + L_p - 1) % L_p = L_p - 1 := by
        rw [show 0 + L_p - 1 = L_p - 1 by omega]
        exact Nat.mod_eq_of_lt hlt
      simp only [hm]
    have hE0 := hEastWalk 0 (by omega) v_M (cyc_p_sd[1]'(by omega))
      (cyc_p_sd[L_p - 1]'(by omega)) hvM_eq.symm hStartEq.symm hEndEq.symm
    obtain ⟨hus_len, hus_nodup, hvM_not, hd1, hus0, husd, hPerm⟩ := hE0
    have hus_len' : us.length = d + 1 := hus_len
    have hd1' : 1 ≤ d := hd1
    set gM1 := γ_seam[M - 1]'(by omega)
    have hEdgeGM1 : (v_M, gM1) ∈ combDirEdges tris_sd := by
      have he := (hGEdges (M - 1) (by omega)).2.2
      have hsub : M - 1 + 1 = M := by omega
      simpa only [hsub] using he
    have hArrGM1 := (hNextOnFst v_M gM1 hEdgeGM1).1
    rcases List.mem_map.mp (hPerm.mem_iff.mp hArrGM1) with ⟨i₀, _, hi₀_eq⟩
    have hi₀_lt : i₀.val < us.length - 1 := i₀.isLt
    have hi₀_lt_d : i₀.val < d := by omega
    have hgM1_eq : us[i₀.val]'(by omega) = gM1 := congrArg Prod.fst hi₀_eq
    have hi_seam_eq : i_seam = i₀.val := by
      change List.idxOf gM1 us = i₀.val
      rw [← hgM1_eq]
      exact List.Nodup.idxOf_getElem hus_nodup i₀.val (by omega)
    have hi_seam_lt_d : i_seam < d := hi_seam_eq ▸ hi₀_lt_d
    have hus_seam : ∀ hs : i_seam < us.length, us[i_seam]'hs = gM1 := fun hs => by
      simpa only [hi_seam_eq] using hgM1_eq
    have hgM1_not_p : gM1 ∉ cyc_p_sd := ((hGEdges (M - 1) (by omega)).1 (by omega)).2
    have hi_seam_ne0 : i_seam ≠ 0 := by
      intro hz
      have h0_eq : us[0]'(by omega) = gM1 := by simpa only [hz] using hus_seam (by omega)
      exact hgM1_not_p ((h0_eq.symm.trans (hus0 (by omega))) ▸ List.getElem_mem (by omega))
    have hvM_W : W v_M := Or.inr (Or.inr (List.getElem_mem (by omega)))
    have h0_W : W (us[0]'(by omega)) := by
      rw [hus0 (by omega)]; exact Or.inr (Or.inl (List.getElem_mem (by omega)))
    have hs_W : W (us[i_seam]'(by omega)) := by
      rw [hus_seam (by omega)]; exact Or.inr (Or.inr (List.getElem_mem (by omega)))
    have hd_W : W (us[d]'(by omega)) := by
      rw [husd (by omega)]; exact Or.inr (Or.inl (List.getElem_mem (by omega)))
    have hi_seam_ne1 : i_seam ≠ 1 := by
      intro heq1
      have harr : (us[0]'(by omega), us[1]'(by omega)) ∈ combLinkArrows tris_sd v_M :=
        hPerm.mem_iff.mpr (List.mem_map.mpr ⟨⟨0, by omega⟩, List.mem_finRange _, rfl⟩)
      exact hNoAdjW v_M _ _ harr hvM_W h0_W (by simpa only [heq1] using hs_W)
    have hi_seam_ne_d1 : i_seam + 1 ≠ d := by
      intro heqd
      have harr : (us[i_seam]'(by omega), us[i_seam + 1]'(by omega)) ∈ combLinkArrows tris_sd v_M :=
        hPerm.mem_iff.mpr (List.mem_map.mpr ⟨⟨i_seam, by omega⟩, List.mem_finRange _, rfl⟩)
      exact hNoAdjW v_M _ _ harr hvM_W hs_W (by simpa only [heqd] using hd_W)
    refine ⟨hus_len, hus_nodup, hvM_not, by omega, by omega, hus0, hus_seam, husd, hPerm, ?_⟩
    intro q
    constructor
    · intro hqW
      by_cases hqd : q.val = d
      · exact Or.inr (Or.inr hqd)
      · have hq_lt_u : q.val < us.length := q.isLt
        have hq_lt_d : q.val < d := by omega
        have harr : (us[q.val]'q.isLt, us[q.val + 1]'(by omega)) ∈ combLinkArrows tris_sd v_M :=
          hPerm.mem_iff.mpr (List.mem_map.mpr ⟨⟨q.val, by omega⟩, List.mem_finRange _, rfl⟩)
        have hedge : (v_M, us[q.val]'q.isLt) ∈ combDirEdges tris_sd :=
          (hFstSpec v_M).2 _ |>.mp (List.mem_map.mpr ⟨_, harr, rfl⟩)
        have hne : v_M ≠ us[q.val]'q.isLt := (hArrowTri v_M _ _ harr).1
        rcases hChordless v_M (us[q.val]'q.isLt) hedge hvM_W hqW with hcm | hcp | hcg
        · exfalso
          rcases hcm with ⟨d_e, hd_e, hEq⟩
          unfold cut2eCycleDirEdges at hd_e
          rcases List.mem_map.mp hd_e with ⟨i, _, rfl⟩
          have hvM_in : v_M ∈ ({cyc_m_sd[i.val]'i.isLt,
              cyc_m_sd[(i.val + 1) % L_m]'(Nat.mod_lt _ (by omega))} : Finset (Fin N_sd)) :=
            hEq ▸ by simp
          have hvM_m : v_M ∈ cyc_m_sd := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hvM_in
            rcases hvM_in with hveq | hveq
            · rw [hveq]; exact List.getElem_mem _
            · rw [hveq]; exact List.getElem_mem _
          exact hDisjMP v_M hvM_m (hvM_eq ▸ List.getElem_mem (by omega))
        · have hcp' : ∃ d_e ∈ cut2eCycleDirEdges cyc_p_sd,
              ({cyc_p_sd[0]'(by omega), us[q.val]'q.isLt} : Finset (Fin N_sd)) = {d_e.1, d_e.2} := by
            rw [hvM_eq]; exact hcp
          rcases hCycleChord cyc_p_sd hP hNodupP 0 (by omega) (us[q.val]'q.isLt)
            (hvM_eq.symm ▸ hne) hcp' with hu1 | huL
          · rw [hStartEq, ← hus0 (by omega)] at hu1
            exact Or.inl ((List.Nodup.getElem_inj_iff hus_nodup).mp hu1)
          · rw [hEndEq, ← husd (by omega)] at huL
            exact Or.inr (Or.inr ((List.Nodup.getElem_inj_iff hus_nodup).mp huL))
        · rcases hSeamChord M (by omega) (us[q.val]'q.isLt) hne hcg with ⟨hM1_lt, _⟩ | ⟨_, huM1⟩
          · omega
          · have huM1' : us[q.val]'q.isLt = us[i_seam]'(by omega) :=
              huM1.trans (hus_seam (by omega)).symm
            exact Or.inr (Or.inl ((List.Nodup.getElem_inj_iff hus_nodup).mp huM1'))
    · rintro (hq0 | hqs | hqd)
      · simp only [hq0]; exact h0_W
      · simp only [hqs]; exact hs_W
      · simp only [hqd]; exact hd_W

  
  have hVint : ∀ (hG : 5 ≤ γ_seam.length) (hM : 3 ≤ L_m) (hP : 3 ≤ L_p)
      (r : ℕ) (hr : r < M), 0 < r →
      let v := γ_seam[r]'(by omega)
      let d := (combLinkArrows tris_sd v).length
      let us := cut2easLinkWalk tris_sd v d (γ_seam[r + 1]'(by omega))
      let i_prev := List.idxOf (γ_seam[r - 1]'(by omega)) us
      us.length = d ∧ us.Nodup ∧ v ∉ us ∧
      2 ≤ i_prev ∧ i_prev + 2 ≤ d ∧
      (∀ h0 : 0 < us.length, us[0]'h0 = γ_seam[r + 1]'(by omega)) ∧
      (∀ hp : i_prev < us.length, us[i_prev]'hp = γ_seam[r - 1]'(by omega)) ∧
      (combLinkArrows tris_sd v).Perm ((List.finRange us.length).map fun i =>
        (us[i.val]'i.isLt,
         us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) ∧
      (∀ q : Fin us.length,
        (us[q.val]'q.isLt ∈ cyc_m_sd ∨ us[q.val]'q.isLt ∈ cyc_p_sd ∨ us[q.val]'q.isLt ∈ γ_seam) ↔
          (q.val = 0 ∨ q.val = i_prev)) := by
    intro hG _hM _hP r hr hr_pos v d us i_prev
    obtain ⟨hNotMP, hEdgeNext, _⟩ := hGEdges r (by omega)
    obtain ⟨hv_not_m', hv_not_p'⟩ := hNotMP hr_pos
    change v ∉ cyc_m_sd at hv_not_m'
    change v ∉ cyc_p_sd at hv_not_p'
    obtain ⟨hus_len, hus_nodup, hv_not, hd3, hus0, hPerm⟩ :=
      (hIntWalk v hv_not_m' hv_not_p').2 (γ_seam[r + 1]'(by omega)) hEdgeNext
    have hus_len' : us.length = d := hus_len
    have hd3' : 3 ≤ d := hd3
    set u_prev := γ_seam[r - 1]'(by omega)
    have hEdgePrev : (v, u_prev) ∈ combDirEdges tris_sd := by
      have he := (hGEdges (r - 1) (by omega)).2.2
      have hsub : r - 1 + 1 = r := by omega
      simpa only [hsub] using he
    have hArrPrev := (hNextOnFst v u_prev hEdgePrev).1
    rcases List.mem_map.mp (hPerm.mem_iff.mp hArrPrev) with ⟨i₀, _, hi₀_eq⟩
    have hu_prev_eq : us[i₀.val]'i₀.isLt = u_prev := congrArg Prod.fst hi₀_eq
    have hi_prev_eq : i_prev = i₀.val := by
      change List.idxOf u_prev us = i₀.val
      rw [← hu_prev_eq]
      exact List.Nodup.idxOf_getElem hus_nodup i₀.val i₀.isLt
    have hi_prev_lt : i_prev < us.length := hi_prev_eq ▸ i₀.isLt
    have hus_prev : ∀ hp : i_prev < us.length, us[i_prev]'hp = u_prev := fun hp => by
      simpa only [hi_prev_eq] using hu_prev_eq
    have hi_prev_ne0 : i_prev ≠ 0 := by
      intro hz
      have h0_eq : us[0]'(by omega) = u_prev := by simpa only [hz] using hus_prev (by omega)
      have hidx : r + 1 = r - 1 :=
        (List.Nodup.getElem_inj_iff hGNodup).mp ((hus0 (by omega)).symm.trans h0_eq)
      omega
    have hv_W : W v := Or.inr (Or.inr (List.getElem_mem (by omega)))
    have h0_W : W (us[0]'(by omega)) := by
      rw [hus0 (by omega)]; exact Or.inr (Or.inr (List.getElem_mem (by omega)))
    have hp_W : W (us[i_prev]'hi_prev_lt) := by
      rw [hus_prev hi_prev_lt]; exact Or.inr (Or.inr (List.getElem_mem (by omega)))
    have hi_prev_ne1 : i_prev ≠ 1 := by
      intro heq1
      have harr : (us[0]'(by omega), us[(0 + 1) % us.length]'(Nat.mod_lt _ (by omega))) ∈
          combLinkArrows tris_sd v :=
        hPerm.mem_iff.mpr (List.mem_map.mpr ⟨⟨0, by omega⟩, List.mem_finRange _, rfl⟩)
      have hm1 : (0 + 1) % us.length = i_prev := by
        rw [heq1, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      exact hNoAdjW v _ _ harr hv_W h0_W (by simpa only [hm1] using hp_W)
    have hi_prev_ne_d1 : i_prev + 1 ≠ d := by
      intro heqd
      have harr : (us[i_prev]'hi_prev_lt, us[(i_prev + 1) % us.length]'(Nat.mod_lt _ (by omega))) ∈
          combLinkArrows tris_sd v :=
        hPerm.mem_iff.mpr (List.mem_map.mpr ⟨⟨i_prev, hi_prev_lt⟩, List.mem_finRange _, rfl⟩)
      have hm0 : (i_prev + 1) % us.length = 0 := by rw [hus_len', heqd, Nat.mod_self]
      exact hNoAdjW v _ _ harr hv_W hp_W (by simpa only [hm0] using h0_W)
    refine ⟨hus_len, hus_nodup, hv_not, by omega, by omega, hus0, hus_prev, hPerm, ?_⟩
    intro q
    constructor
    · intro hqW
      have harr : (us[q.val]'q.isLt, us[(q.val + 1) % us.length]'(Nat.mod_lt _ (by omega))) ∈
          combLinkArrows tris_sd v :=
        hPerm.mem_iff.mpr (List.mem_map.mpr ⟨q, List.mem_finRange _, rfl⟩)
      have hedge : (v, us[q.val]'q.isLt) ∈ combDirEdges tris_sd :=
        (hFstSpec v).2 _ |>.mp (List.mem_map.mpr ⟨_, harr, rfl⟩)
      have hne : v ≠ us[q.val]'q.isLt := (hArrowTri v _ _ harr).1
      rcases hChordless v (us[q.val]'q.isLt) hedge hv_W hqW with hcm | hcp | hcg
      · exfalso
        rcases hcm with ⟨d_e, hd_e, hEq⟩
        unfold cut2eCycleDirEdges at hd_e
        rcases List.mem_map.mp hd_e with ⟨i, _, rfl⟩
        have hv_in : v ∈ ({cyc_m_sd[i.val]'i.isLt,
            cyc_m_sd[(i.val + 1) % L_m]'(Nat.mod_lt _ (by omega))} : Finset (Fin N_sd)) :=
          hEq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
        rcases hv_in with hveq | hveq
        · exact hv_not_m' (by rw [hveq]; exact List.getElem_mem _)
        · exact hv_not_m' (by rw [hveq]; exact List.getElem_mem _)
      · exfalso
        rcases hcp with ⟨d_e, hd_e, hEq⟩
        unfold cut2eCycleDirEdges at hd_e
        rcases List.mem_map.mp hd_e with ⟨i, _, rfl⟩
        have hv_in : v ∈ ({cyc_p_sd[i.val]'i.isLt,
            cyc_p_sd[(i.val + 1) % L_p]'(Nat.mod_lt _ (by omega))} : Finset (Fin N_sd)) :=
          hEq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
        rcases hv_in with hveq | hveq
        · exact hv_not_p' (by rw [hveq]; exact List.getElem_mem _)
        · exact hv_not_p' (by rw [hveq]; exact List.getElem_mem _)
      · rcases hSeamChord r (by omega) (us[q.val]'q.isLt) hne hcg with ⟨_, hu_n⟩ | ⟨_, hu_p⟩
        · rw [← hus0 (by omega)] at hu_n
          exact Or.inl ((List.Nodup.getElem_inj_iff hus_nodup).mp hu_n)
        · have hup' : us[q.val]'q.isLt = us[i_prev]'hi_prev_lt :=
            hu_p.trans (hus_prev hi_prev_lt).symm
          exact Or.inr ((List.Nodup.getElem_inj_iff hus_nodup).mp hup')
    · rintro (hq0 | hqp)
      · simp only [hq0]; exact h0_W
      · simp only [hqp]; exact hp_W

  
  have hEastSpec : ∀ (hG : 5 ≤ γ_seam.length) (hM : 3 ≤ L_m) (hP : 3 ≤ L_p)
      (j : ℕ) (hj : j < L_p), 0 < j →
      let v := cyc_p_sd[j]'hj
      let d := (combLinkArrows tris_sd v).length
      let us := cut2easLinkWalk tris_sd v (d + 1)
        (cyc_p_sd[(j + 1) % L_p]'(Nat.mod_lt _ (by omega)))
      us.length = d + 1 ∧ us.Nodup ∧ v ∉ us ∧ 2 ≤ d ∧
      (∀ h0 : 0 < us.length,
        us[0]'h0 = cyc_p_sd[(j + 1) % L_p]'(Nat.mod_lt _ (by omega))) ∧
      (∀ hd : d < us.length,
        us[d]'hd = cyc_p_sd[(j + L_p - 1) % L_p]'(Nat.mod_lt _ (by omega))) ∧
      (combLinkArrows tris_sd v).Perm ((List.finRange (us.length - 1)).map fun i =>
        (us[i.val]'(by have := i.isLt; omega),
         us[i.val + 1]'(by have := i.isLt; omega))) ∧
      (∀ q : Fin us.length,
        (us[q.val]'q.isLt ∈ cyc_m_sd ∨ us[q.val]'q.isLt ∈ cyc_p_sd ∨ us[q.val]'q.isLt ∈ γ_seam) ↔
          (q.val = 0 ∨ q.val = d)) := by
    intro _hG _hM hP j hj hj_pos v d us
    obtain ⟨hus_len, hus_nodup, hv_not, hd1, hus0, husd, hPerm⟩ :=
      hEastWalk j hj v _ _ rfl rfl rfl
    have hus_len' : us.length = d + 1 := hus_len
    have hd1' : 1 ≤ d := hd1
    have hv_W : W v := Or.inr (Or.inl (List.getElem_mem hj))
    have h0_W : W (us[0]'(by omega)) := by
      rw [hus0 (by omega)]; exact Or.inr (Or.inl (List.getElem_mem _))
    have hd_W : W (us[d]'(by omega)) := by
      rw [husd (by omega)]; exact Or.inr (Or.inl (List.getElem_mem _))
    have hd_ne1 : d ≠ 1 := by
      intro hd_eq1
      have harr : (us[0]'(by omega), us[1]'(by omega)) ∈ combLinkArrows tris_sd v :=
        hPerm.mem_iff.mpr (List.mem_map.mpr ⟨⟨0, by omega⟩, List.mem_finRange _, rfl⟩)
      exact hNoAdjW v _ _ harr hv_W h0_W (by simpa only [hd_eq1] using hd_W)
    have hv_not_m : v ∉ cyc_m_sd := fun hm => hDisjMP v hm (List.getElem_mem hj)
    have hv_not_g : v ∉ γ_seam := hBdryPNotSeam j hj hj_pos
    refine ⟨hus_len, hus_nodup, hv_not, by omega, hus0, husd, hPerm, ?_⟩
    intro q
    constructor
    · intro hqW
      by_cases hqd : q.val = d
      · exact Or.inr hqd
      · have hq_lt_u : q.val < us.length := q.isLt
        have hq_lt_d : q.val < d := by omega
        have harr : (us[q.val]'q.isLt, us[q.val + 1]'(by omega)) ∈ combLinkArrows tris_sd v :=
          hPerm.mem_iff.mpr (List.mem_map.mpr ⟨⟨q.val, by omega⟩, List.mem_finRange _, rfl⟩)
        have hedge : (v, us[q.val]'q.isLt) ∈ combDirEdges tris_sd :=
          (hFstSpec v).2 _ |>.mp (List.mem_map.mpr ⟨_, harr, rfl⟩)
        have hne : v ≠ us[q.val]'q.isLt := (hArrowTri v _ _ harr).1
        rcases hChordless v (us[q.val]'q.isLt) hedge hv_W hqW with hcm | hcp | hcg
        · exfalso
          rcases hcm with ⟨d_e, hd_e, hEq⟩
          unfold cut2eCycleDirEdges at hd_e
          rcases List.mem_map.mp hd_e with ⟨i, _, rfl⟩
          have hv_in : v ∈ ({cyc_m_sd[i.val]'i.isLt,
              cyc_m_sd[(i.val + 1) % L_m]'(Nat.mod_lt _ (by omega))} : Finset (Fin N_sd)) :=
            hEq ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
          rcases hv_in with hveq | hveq <;> exact hv_not_m (hveq ▸ List.getElem_mem _)
        · rcases hCycleChord cyc_p_sd hP hNodupP j hj (us[q.val]'q.isLt) hne hcp with hu1 | huL
          · rw [← hus0 (by omega)] at hu1
            exact Or.inl ((List.Nodup.getElem_inj_iff hus_nodup).mp hu1)
          · rw [← husd (by omega)] at huL
            exact Or.inr ((List.Nodup.getElem_inj_iff hus_nodup).mp huL)
        · exfalso
          rcases hcg with ⟨r, hr, hEq⟩
          have hv_in : v ∈ ({γ_seam[r]'(Nat.lt_of_succ_lt hr), γ_seam[r + 1]'hr} : Finset (Fin N_sd)) :=
            hEq ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
          rcases hv_in with hveq | hveq <;> exact hv_not_g (hveq ▸ List.getElem_mem _)
    · rintro (hq0 | hqd)
      · simp only [hq0]; exact h0_W
      · simp only [hqd]; exact hd_W

  
  have hWestSpec : ∀ (hG : 5 ≤ γ_seam.length) (hM : 3 ≤ L_m) (hP : 3 ≤ L_p)
      (s : ℕ) (hs : s < L_m), 0 < s →
      let v := cyc_m_sd[s]'hs
      let d := (combLinkArrows tris_sd v).length
      let us := cut2easLinkWalk tris_sd v (d + 1)
        (cyc_m_sd[(s + L_m - 1) % L_m]'(Nat.mod_lt _ (by omega)))
      us.length = d + 1 ∧ us.Nodup ∧ v ∉ us ∧ 2 ≤ d ∧
      (∀ h0 : 0 < us.length,
        us[0]'h0 = cyc_m_sd[(s + L_m - 1) % L_m]'(Nat.mod_lt _ (by omega))) ∧
      (∀ hd : d < us.length,
        us[d]'hd = cyc_m_sd[(s + 1) % L_m]'(Nat.mod_lt _ (by omega))) ∧
      (combLinkArrows tris_sd v).Perm ((List.finRange (us.length - 1)).map fun i =>
        (us[i.val]'(by have := i.isLt; omega),
         us[i.val + 1]'(by have := i.isLt; omega))) ∧
      (∀ q : Fin us.length,
        (us[q.val]'q.isLt ∈ cyc_m_sd ∨ us[q.val]'q.isLt ∈ cyc_p_sd ∨ us[q.val]'q.isLt ∈ γ_seam) ↔
          (q.val = 0 ∨ q.val = d)) := by
    intro _hG hM _hP s hs hs_pos v d us
    obtain ⟨hus_len, hus_nodup, hv_not, hd1, hus0, husd, hPerm⟩ :=
      hWestWalk s hs v _ _ rfl rfl rfl
    have hus_len' : us.length = d + 1 := hus_len
    have hd1' : 1 ≤ d := hd1
    have hv_W : W v := Or.inl (List.getElem_mem hs)
    have h0_W : W (us[0]'(by omega)) := by
      rw [hus0 (by omega)]; exact Or.inl (List.getElem_mem _)
    have hd_W : W (us[d]'(by omega)) := by
      rw [husd (by omega)]; exact Or.inl (List.getElem_mem _)
    have hd_ne1 : d ≠ 1 := by
      intro hd_eq1
      have harr : (us[0]'(by omega), us[1]'(by omega)) ∈ combLinkArrows tris_sd v :=
        hPerm.mem_iff.mpr (List.mem_map.mpr ⟨⟨0, by omega⟩, List.mem_finRange _, rfl⟩)
      exact hNoAdjW v _ _ harr hv_W h0_W (by simpa only [hd_eq1] using hd_W)
    have hv_not_p : v ∉ cyc_p_sd := hDisjMP v (List.getElem_mem hs)
    have hv_not_g : v ∉ γ_seam := hBdryMNotSeam s hs hs_pos
    refine ⟨hus_len, hus_nodup, hv_not, by omega, hus0, husd, hPerm, ?_⟩
    intro q
    constructor
    · intro hqW
      by_cases hqd : q.val = d
      · exact Or.inr hqd
      · have hq_lt_u : q.val < us.length := q.isLt
        have hq_lt_d : q.val < d := by omega
        have harr : (us[q.val]'q.isLt, us[q.val + 1]'(by omega)) ∈ combLinkArrows tris_sd v :=
          hPerm.mem_iff.mpr (List.mem_map.mpr ⟨⟨q.val, by omega⟩, List.mem_finRange _, rfl⟩)
        have hedge : (v, us[q.val]'q.isLt) ∈ combDirEdges tris_sd :=
          (hFstSpec v).2 _ |>.mp (List.mem_map.mpr ⟨_, harr, rfl⟩)
        have hne : v ≠ us[q.val]'q.isLt := (hArrowTri v _ _ harr).1
        rcases hChordless v (us[q.val]'q.isLt) hedge hv_W hqW with hcm | hcp | hcg
        · rcases hCycleChord cyc_m_sd hM hNodupM s hs (us[q.val]'q.isLt) hne hcm with hu1 | huL
          · rw [← husd (by omega)] at hu1
            exact Or.inr ((List.Nodup.getElem_inj_iff hus_nodup).mp hu1)
          · rw [← hus0 (by omega)] at huL
            exact Or.inl ((List.Nodup.getElem_inj_iff hus_nodup).mp huL)
        · exfalso
          rcases hcp with ⟨d_e, hd_e, hEq⟩
          unfold cut2eCycleDirEdges at hd_e
          rcases List.mem_map.mp hd_e with ⟨i, _, rfl⟩
          have hv_in : v ∈ ({cyc_p_sd[i.val]'i.isLt,
              cyc_p_sd[(i.val + 1) % L_p]'(Nat.mod_lt _ (by omega))} : Finset (Fin N_sd)) :=
            hEq ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
          rcases hv_in with hveq | hveq <;> exact hv_not_p (hveq ▸ List.getElem_mem _)
        · exfalso
          rcases hcg with ⟨r, hr, hEq⟩
          have hv_in : v ∈ ({γ_seam[r]'(Nat.lt_of_succ_lt hr), γ_seam[r + 1]'hr} : Finset (Fin N_sd)) :=
            hEq ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
          rcases hv_in with hveq | hveq <;> exact hv_not_g (hveq ▸ List.getElem_mem _)
    · rintro (hq0 | hqd)
      · simp only [hq0]; exact h0_W
      · simp only [hqd]; exact hd_W

  
  have hConst : ∀ x y u : Fin N_sd,
      (y, u) ∈ combLinkArrows tris_sd x → u ∉ cyc_m_sd → u ∉ cyc_p_sd → u ∉ γ_seam →
      cut2easLiftCorner tris_sd cyc_m_sd cyc_p_sd γ_seam x y =
        cut2easLiftCorner tris_sd cyc_m_sd cyc_p_sd γ_seam x u := by
    intro x y u hyu hum hup hug
    have hu_notW : ¬ W u := fun h => by
      rcases h with hm | hp | hg
      · exact hum hm
      · exact hup hp
      · exact hug hg
    unfold cut2easLiftCorner
    rw [dite_eq_left_of_eq_true (eq_true hLen), dite_eq_left_of_eq_true (eq_true hLen)]
    by_cases hx0 : x = γ_seam[0]'(by omega)
    · rw [dite_eq_left_of_eq_true (eq_true hx0), dite_eq_left_of_eq_true (eq_true hx0)]
      subst hx0
      set v₀ := γ_seam[0]'(by omega)
      set d := (combLinkArrows tris_sd v₀).length
      set us := cut2easLinkWalk tris_sd v₀ (d + 1) (cyc_m_sd[L_m - 1]'(by omega))
      set i_seam := List.idxOf (γ_seam[1]'(by omega)) us
      have hSpec := hV0 hG5 hLm3 hLp3
      change us.length = d + 1 ∧ us.Nodup ∧ v₀ ∉ us ∧
        2 ≤ i_seam ∧ i_seam + 2 ≤ d ∧
        (∀ h0 : 0 < us.length, us[0]'h0 = cyc_m_sd[L_m - 1]'(by omega)) ∧
        (∀ hs : i_seam < us.length, us[i_seam]'hs = γ_seam[1]'(by omega)) ∧
        (∀ hd : d < us.length, us[d]'hd = cyc_m_sd[1]'(by omega)) ∧
        (combLinkArrows tris_sd v₀).Perm ((List.finRange (us.length - 1)).map fun i =>
          (us[i.val]'(by have := i.isLt; omega),
           us[i.val + 1]'(by have := i.isLt; omega))) ∧
        (∀ q : Fin us.length,
          (us[q.val]'q.isLt ∈ cyc_m_sd ∨ us[q.val]'q.isLt ∈ cyc_p_sd ∨ us[q.val]'q.isLt ∈ γ_seam) ↔
            (q.val = 0 ∨ q.val = i_seam ∨ q.val = d)) at hSpec
      obtain ⟨hus_len, hus_nodup, _, _, _, _, _, _, hPerm, hWIff⟩ := hSpec
      rcases List.mem_map.mp (hPerm.mem_iff.mp hyu) with ⟨i, _, hi_eq⟩
      set q := i.val
      have hi_lt : q < us.length - 1 := i.isLt
      have hq1_lt : q + 1 < us.length := by omega
      rcases Prod.mk.inj hi_eq with ⟨hy_eq, hu_eq⟩
      have hy_idx : List.idxOf y us = q := by
        rw [← hy_eq]
        exact List.Nodup.idxOf_getElem hus_nodup q (by omega)
      have hu_idx : List.idxOf u us = q + 1 := by
        rw [← hu_eq]
        exact List.Nodup.idxOf_getElem hus_nodup (q + 1) hq1_lt
      have hne_seam : q + 1 ≠ i_seam := by
        intro heq
        have hc := (hWIff ⟨q + 1, hq1_lt⟩).mpr (Or.inr (Or.inl heq))
        dsimp only at hc
        rw [hu_eq] at hc
        exact hu_notW hc
      refine congrArg (Fin.natAdd N_sd) (Fin.ext ?_)
      dsimp only
      change (if List.idxOf y us < i_seam then 2 * M + L_p else 0) =
        (if List.idxOf u us < i_seam then 2 * M + L_p else 0)
      rw [hy_idx, hu_idx]
      split_ifs <;> omega
    · rw [dite_eq_right_of_eq_false (eq_false hx0), dite_eq_right_of_eq_false (eq_false hx0)]
      by_cases hxM : x = γ_seam[M]'(by omega)
      · rw [dite_eq_left_of_eq_true (eq_true hxM), dite_eq_left_of_eq_true (eq_true hxM)]
        subst hxM
        set v_M := γ_seam[M]'(by omega)
        set d := (combLinkArrows tris_sd v_M).length
        set us := cut2easLinkWalk tris_sd v_M (d + 1) (cyc_p_sd[1]'(by omega))
        set i_seam := List.idxOf (γ_seam[M - 1]'(by omega)) us
        have hSpec := hVM hG5 hLm3 hLp3
        change us.length = d + 1 ∧ us.Nodup ∧ v_M ∉ us ∧
          2 ≤ i_seam ∧ i_seam + 2 ≤ d ∧
          (∀ h0 : 0 < us.length, us[0]'h0 = cyc_p_sd[1]'(by omega)) ∧
          (∀ hs : i_seam < us.length, us[i_seam]'hs = γ_seam[M - 1]'(by omega)) ∧
          (∀ hd : d < us.length, us[d]'hd = cyc_p_sd[L_p - 1]'(by omega)) ∧
          (combLinkArrows tris_sd v_M).Perm ((List.finRange (us.length - 1)).map fun i =>
            (us[i.val]'(by have := i.isLt; omega),
             us[i.val + 1]'(by have := i.isLt; omega))) ∧
          (∀ q : Fin us.length,
            (us[q.val]'q.isLt ∈ cyc_m_sd ∨ us[q.val]'q.isLt ∈ cyc_p_sd ∨ us[q.val]'q.isLt ∈ γ_seam) ↔
              (q.val = 0 ∨ q.val = i_seam ∨ q.val = d)) at hSpec
        obtain ⟨hus_len, hus_nodup, _, _, _, _, _, _, hPerm, hWIff⟩ := hSpec
        rcases List.mem_map.mp (hPerm.mem_iff.mp hyu) with ⟨i, _, hi_eq⟩
        set q := i.val
        have hi_lt : q < us.length - 1 := i.isLt
        have hq1_lt : q + 1 < us.length := by omega
        rcases Prod.mk.inj hi_eq with ⟨hy_eq, hu_eq⟩
        have hy_idx : List.idxOf y us = q := by
          rw [← hy_eq]
          exact List.Nodup.idxOf_getElem hus_nodup q (by omega)
        have hu_idx : List.idxOf u us = q + 1 := by
          rw [← hu_eq]
          exact List.Nodup.idxOf_getElem hus_nodup (q + 1) hq1_lt
        have hne_seam : q + 1 ≠ i_seam := by
          intro heq
          have hc := (hWIff ⟨q + 1, hq1_lt⟩).mpr (Or.inr (Or.inl heq))
          dsimp only at hc
          rw [hu_eq] at hc
          exact hu_notW hc
        refine congrArg (Fin.natAdd N_sd) (Fin.ext ?_)
        dsimp only
        change (if List.idxOf y us < i_seam then M else M + L_p) =
          (if List.idxOf u us < i_seam then M else M + L_p)
        rw [hy_idx, hu_idx]
        split_ifs <;> omega
      · rw [dite_eq_right_of_eq_false (eq_false hxM), dite_eq_right_of_eq_false (eq_false hxM)]
        by_cases hxg : x ∈ γ_seam
        · rw [dite_eq_left_of_eq_true (eq_true hxg), dite_eq_left_of_eq_true (eq_true hxg)]
          set r := List.idxOf x γ_seam
          by_cases hr : 0 < r ∧ r < M
          · rw [dite_eq_left_of_eq_true (eq_true hr), dite_eq_left_of_eq_true (eq_true hr)]
            have hr_lt : r < γ_seam.length := List.idxOf_lt_length_of_mem hxg
            have hx_eq : γ_seam[r]'hr_lt = x := List.getElem_idxOf hr_lt
            have hSpec := hVint hG5 hLm3 hLp3 r hr.2 hr.1
            dsimp only at hSpec
            rw [hx_eq] at hSpec
            set d := (combLinkArrows tris_sd x).length
            set us := cut2easLinkWalk tris_sd x d (γ_seam[r + 1]'(by omega))
            set i_prev := List.idxOf (γ_seam[r - 1]'(by omega)) us
            change us.length = d ∧ us.Nodup ∧ x ∉ us ∧ 2 ≤ i_prev ∧ i_prev + 2 ≤ d ∧
              (∀ h0 : 0 < us.length, us[0]'h0 = γ_seam[r + 1]'(by omega)) ∧
              (∀ hp : i_prev < us.length, us[i_prev]'hp = γ_seam[r - 1]'(by omega)) ∧
              (combLinkArrows tris_sd x).Perm ((List.finRange us.length).map fun i =>
                (us[i.val]'i.isLt,
                 us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) ∧
              (∀ q : Fin us.length,
                (us[q.val]'q.isLt ∈ cyc_m_sd ∨ us[q.val]'q.isLt ∈ cyc_p_sd ∨ us[q.val]'q.isLt ∈ γ_seam) ↔
                  (q.val = 0 ∨ q.val = i_prev)) at hSpec
            obtain ⟨hus_len, hus_nodup, _, hi2, hid2, _, _, hPerm, hWIff⟩ := hSpec
            rcases List.mem_map.mp (hPerm.mem_iff.mp hyu) with ⟨i, _, hi_eq⟩
            set q := i.val
            have hq_lt : q < us.length := i.isLt
            have hqn_lt : (q + 1) % us.length < us.length := Nat.mod_lt _ (by omega)
            rcases Prod.mk.inj hi_eq with ⟨hy_eq, hu_eq⟩
            have hy_idx : List.idxOf y us = q := by
              rw [← hy_eq]
              exact List.Nodup.idxOf_getElem hus_nodup q hq_lt
            have hu_idx : List.idxOf u us = (q + 1) % us.length := by
              rw [← hu_eq]
              exact List.Nodup.idxOf_getElem hus_nodup ((q + 1) % us.length) hqn_lt
            have hnot_idx : ¬ ((q + 1) % us.length = 0 ∨ (q + 1) % us.length = i_prev) := by
              intro h_in
              have hc := (hWIff ⟨(q + 1) % us.length, hqn_lt⟩).mpr h_in
              dsimp only at hc
              rw [hu_eq] at hc
              exact hu_notW hc
            have hq1_lt : q + 1 < us.length := by
              by_contra hge
              have heq_len : q + 1 = us.length := by omega
              exact hnot_idx (Or.inl (by rw [heq_len, Nat.mod_self]))
            have hmod_eq : (q + 1) % us.length = q + 1 := Nat.mod_eq_of_lt hq1_lt
            rw [hmod_eq] at hu_idx hnot_idx
            refine congrArg (Fin.natAdd N_sd) (Fin.ext ?_)
            dsimp only
            change (if List.idxOf y us < i_prev then r else 2 * M + L_p - r) =
              (if List.idxOf u us < i_prev then r else 2 * M + L_p - r)
            rw [hy_idx, hu_idx]
            split_ifs <;> omega
          · rw [dite_eq_right_of_eq_false (eq_false hr), dite_eq_right_of_eq_false (eq_false hr)]
        · rw [dite_eq_right_of_eq_false (eq_false hxg), dite_eq_right_of_eq_false (eq_false hxg)]

  exact ⟨hOrig, hNodupD, hSlit, hConst, hOffLink, hV0, hVM, hVint, hEastSpec, hWestSpec⟩

